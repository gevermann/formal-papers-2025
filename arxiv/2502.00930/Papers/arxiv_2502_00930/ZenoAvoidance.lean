/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstic, Paulo Tabuada, "Event-Triggered Newton-Based Extremum Seeking
   Control", arXiv:2502.00930, https://arxiv.org/abs/2502.00930v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00930.AveragedStability
public import Papers.arxiv_2502_00930.EventTriggeredControl
public import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Avoidance of Zeno Behavior and Minimum Dwell-Time Analysis

Formalizes Appendix A Part B ("Avoidance of Zeno Behavior", `arXiv:2502.00930v1`) under standard
Lean axioms: Peter–Paul trigger bound, quotient `triggerRatio`, exact averaged error derivatives,
Riccati differential inequality and exact solution, division-free dwell-time and Zeno-exclusion
theorems, perturbed dwell-time soundness, source discrepancy witnesses, and the `t = 0` Zeno
witness.

## Main declarations

- `Papers.arxiv_2502_00930.peterPaulQ`, `peterPaulP`, `peterPaul_trigger_bound`,
  `peterPaul_sqrt_ratio`, `triggerRatio`, `triggerRatio_le_one_iff`, `triggerRatio_lt_one_iff`:
  Peter–Paul quadratic lower bound and normalized trigger quotient `φ_av`.
- `Papers.arxiv_2502_00930.errorAvgNonlinearDeriv`, `errorAvgLinearDeriv`,
  `hasDerivWithinAt_epochError_nonlinear`, `hasDerivWithinAt_epochError_linear`,
  `isLinearizedAveragedSolOn_affine_witness`, `exists_isLinearizedAveragedSolOn_for_epoch`,
  `hasDerivWithinAt_triggerRatio_of_ne_zero`, `hessianScaleBound`,
  `hasDerivWithinAt_triggerRatio_le`: exact averaged error derivatives, linearized trajectory
  witnesses, and Riccati inequality.
- `Papers.arxiv_2502_00930.phiTildeExact`, `hasDerivAt_phiTildeExact`, `tauDwellExact`,
  `tauDwellPerturbed`, `triggerRatio_le_phiTildeExact`,
  `triggerFunction_pos_of_lt_tauDwellExact_linearized`, `step_dwellTime_ge_of_linearized`,
  `linearized_hasDwellTime_and_not_isZenoSchedule`, `abs_epochError_lt_of_nonlinear_dwell`,
  `tauDwellPerturbed_sound`: exact Riccati comparison, uniform dwell times, and Zeno exclusion.
- `Papers.arxiv_2502_00930.paperPrintedPhiTilde`, `paperPrintedTauStar`,
  `paperPrintedPhiTilde_not_solves_dotTildePhi`, `tauDwellExact_lt_paperPrintedTauStar`,
  `zero_dwell_time_at_origin_of_grad_zero`, `carrier_zero_zeno_of_staticTrigger`,
  `closedLoop_carrier_zero_zeno`, `benchmark_tauDwellExact_pos`: source discrepancy witnesses and
  benchmark dwell-time positivity.

## Source correspondence

- Compiled source: `alcos2025.tex` (`arXiv:2502.00930v1`),
  Appendix `\label{goldenglobe}` Part B:
  - `(ineq:interEvents_2_dynamic_pf4)`–`(eq:dotPhi_1_static_pf2)`: `peterPaulQ`, `peterPaulP`,
    `peterPaul_trigger_bound`, `triggerRatio`, `hasDerivWithinAt_triggerRatio_of_ne_zero`.
  - `(eq:dotEav_1)`–`(eq:dotTildePhi_v2)`: `errorAvgNonlinearDeriv`, `errorAvgLinearDeriv`,
    `hasDerivWithinAt_epochError_nonlinear`, `hasDerivWithinAt_epochError_linear`,
    `hessianScaleBound`, `hasDerivWithinAt_triggerRatio_le`, `phiTildeExact`,
    `hasDerivAt_phiTildeExact`, `triggerRatio_le_phiTildeExact`.
  - `(eq:phi-bart_v2)`–`(cataflan_novalgina)`: `tauDwellExact`, `tauDwellPerturbed`,
    `linearized_hasDwellTime_and_not_isZenoSchedule`, `abs_epochError_lt_of_nonlinear_dwell`,
    `tauDwellPerturbed_sound`, `paperPrintedPhiTilde`, `paperPrintedTauStar`,
    `carrier_zero_zeno_of_staticTrigger`, `closedLoop_carrier_zero_zeno`.

## Formalization Notes

- `(eq:phi-bart_v2)` (`alcos2025.tex` line 873) prints an extra `q / p = σ^2 / β^2` factor in
  the denominator, failing `(eq:dotTildePhi_v2)` (`paperPrintedPhiTilde_not_solves_dotTildePhi`),
  and propagates `β^2 / σ^2` into `(cataflan_novalgina)` (`tauDwellExact_lt_paperPrintedTauStar`).
- `(eq:dotEav_1)` (`alcos2025.tex` line 842) term 6 prints `\tilde{\Gamma}_{\rm{av}}(t)` for
  `\tilde{\Gamma}_{\rm{av}}(\bar{t})`.
- At `t = 0`, `Ĝ(0) = 0`; when `|Γ(0)| > σ / β` and `y(0) ≠ 0`, `sInf {t > 0 | Ξ < 0} = 0`
  (`zero_dwell_time_at_origin_of_grad_zero`). More generally, at every carrier zero `t_* = n π / ω`
  of `Ĝ(t) = a sin(ω t) y(t)`, `φ(t) = √(p/q) |e(t)| / |Ĝ(t)| → +∞` rather than satisfying
  `|φ(t) - φtilde_av(t)| ≤ O(1 / ω)` (`alcos2025.tex` line 876), trapping any zero-deadband static
  schedule strictly before `t_*` (`carrier_zero_zeno_of_staticTrigger`,
  `closedLoop_carrier_zero_zeno`).
-/

public section

open Filter Set Topology
open scoped Real

namespace Papers.arxiv_2502_00930

/-! ### 1. Peter–Paul Trigger Inequality and Normalized Quotient -/

/-- Peter–Paul gradient coefficient `q = σ / 2` (`(ineq:interEvents_3_dynamic_pf4)`). -/
noncomputable def peterPaulQ (sigma : ℝ) : ℝ := sigma / 2

/-- Definitional equation for `peterPaulQ`. -/
theorem peterPaulQ_def : peterPaulQ = fun sigma : ℝ ↦ sigma / 2 := (rfl)

/-- Pointwise evaluation formula for `peterPaulQ`. -/
@[simp, grind =] theorem peterPaulQ_apply (sigma : ℝ) : peterPaulQ sigma = sigma / 2 := (rfl)

/-- Positivity of `peterPaulQ sigma` for `0 < σ`. -/
theorem peterPaulQ_pos {sigma : ℝ} (hσ : 0 < sigma) : 0 < peterPaulQ sigma := half_pos hσ

/-- Peter–Paul error coefficient `p = β^2 / (2 * σ)` (`(ineq:interEvents_3_dynamic_pf4)`). -/
noncomputable def peterPaulP (sigma beta : ℝ) : ℝ := beta ^ 2 / (2 * sigma)

/-- Definitional equation for `peterPaulP`. -/
theorem peterPaulP_def : peterPaulP = fun sigma beta : ℝ ↦ beta ^ 2 / (2 * sigma) := (rfl)

/-- Pointwise evaluation formula for `peterPaulP`. -/
@[simp, grind =] theorem peterPaulP_apply (sigma beta : ℝ) :
    peterPaulP sigma beta = beta ^ 2 / (2 * sigma) := (rfl)

/-- Positivity of `peterPaulP sigma beta` for `0 < σ` and `0 < β`. -/
theorem peterPaulP_pos {sigma beta : ℝ} (hσ : 0 < sigma) (hβ : 0 < beta) :
    0 < peterPaulP sigma beta := div_pos (sq_pos_of_pos hβ) (by positivity)

/-- Peter–Paul quadratic lower bound `q * |Ĝ|^2 - p * |e|^2 ≤ σ * |Ĝ|^2 - β * |e| * |Ĝ|`. -/
theorem peterPaul_trigger_bound {sigma beta gHat e : ℝ} (hσ : 0 < sigma) :
    peterPaulQ sigma * |gHat| ^ 2 - peterPaulP sigma beta * |e| ^ 2 ≤
      sigma * |gHat| ^ 2 - beta * |e| * |gHat| := by
  have hsq : 0 ≤ (sigma * |gHat| - beta * |e|) ^ 2 / (2 * sigma) := by positivity
  have hdiff : sigma * |gHat| ^ 2 - beta * |e| * |gHat| -
      (peterPaulQ sigma * |gHat| ^ 2 - peterPaulP sigma beta * |e| ^ 2) =
      (sigma * |gHat| - beta * |e|) ^ 2 / (2 * sigma) := by
    simp only [peterPaulQ_apply, peterPaulP_apply]; field_simp [hσ.ne']; ring
  linarith

/-- Square-root ratio identities `sqrt (p / q) = β / σ` and `sqrt (q / p) = σ / β`. -/
theorem peterPaul_sqrt_ratio {sigma beta : ℝ} (hσ : 0 < sigma) (hβ : 0 < beta) :
    Real.sqrt (peterPaulP sigma beta / peterPaulQ sigma) = beta / sigma ∧
      Real.sqrt (peterPaulQ sigma / peterPaulP sigma beta) = sigma / beta := by
  have hpq : peterPaulP sigma beta / peterPaulQ sigma = (beta / sigma) ^ 2 := by
    simp only [peterPaulP_apply, peterPaulQ_apply]; field_simp [hσ.ne']
  have hqp : peterPaulQ sigma / peterPaulP sigma beta = (sigma / beta) ^ 2 := by
    simp only [peterPaulP_apply, peterPaulQ_apply]; field_simp [hσ.ne', hβ.ne']
  exact ⟨hpq ▸ Real.sqrt_sq (div_pos hβ hσ).le, hqp ▸ Real.sqrt_sq (div_pos hσ hβ).le⟩

/-- Trigger quotient `φ = sqrt (p / q) * |e| / |Ĝ|` (`(eq:phi_1_dynamic_pf4)`). -/
noncomputable def triggerRatio (sigma beta gHat e : ℝ) : ℝ :=
  Real.sqrt (peterPaulP sigma beta / peterPaulQ sigma) * |e| / |gHat|

/-- Definitional equation for `triggerRatio`. -/
theorem triggerRatio_def : triggerRatio = fun sigma beta gHat e : ℝ ↦
    Real.sqrt (peterPaulP sigma beta / peterPaulQ sigma) * |e| / |gHat| := (rfl)

/-- Pointwise evaluation formula for `triggerRatio`. -/
@[simp, grind =] theorem triggerRatio_apply (sigma beta gHat e : ℝ) :
    triggerRatio sigma beta gHat e =
      Real.sqrt (peterPaulP sigma beta / peterPaulQ sigma) * |e| / |gHat| := (rfl)

/-- Simplified ratio formula `triggerRatio σ β Ĝ e = (β / σ) * |e| / |Ĝ|` for `σ, β > 0`. -/
theorem triggerRatio_eq_div {sigma beta : ℝ} (hσ : 0 < sigma) (hβ : 0 < beta) (gHat e : ℝ) :
    triggerRatio sigma beta gHat e = (beta / sigma) * |e| / |gHat| := by
  rw [triggerRatio_apply, (peterPaul_sqrt_ratio hσ hβ).1]

/-- At zero error `e = 0`, `triggerRatio σ β Ĝ 0 = 0`. -/
theorem triggerRatio_zero_right (sigma beta gHat : ℝ) :
    triggerRatio sigma beta gHat 0 = 0 := by simp [triggerRatio_apply]

/-- Nonnegativity of `triggerRatio`. -/
theorem triggerRatio_nonneg (sigma beta gHat e : ℝ) : 0 ≤ triggerRatio sigma beta gHat e := by
  rw [triggerRatio_apply]; positivity

/-- When `Ĝ ≠ 0`, `σ > 0`, and `β > 0`, `triggerRatio σ β Ĝ e ≤ 1 ↔ 0 ≤ Ξ(Ĝ, e)`. -/
theorem triggerRatio_le_one_iff {sigma beta gHat e : ℝ} (hσ : 0 < sigma) (hβ : 0 < beta)
    (hg : gHat ≠ 0) :
    triggerRatio sigma beta gHat e ≤ 1 ↔ 0 ≤ triggerFunction sigma beta gHat e := by
  rw [triggerRatio_eq_div hσ hβ, triggerFunction_apply, div_le_one (abs_pos.mpr hg),
    div_mul_eq_mul_div, div_le_iff₀ hσ, mul_comm |gHat| sigma, sub_nonneg]

/-- When `Ĝ ≠ 0`, `σ > 0`, and `β > 0`, `triggerRatio σ β Ĝ e < 1 ↔ 0 < Ξ(Ĝ, e)`. -/
theorem triggerRatio_lt_one_iff {sigma beta gHat e : ℝ} (hσ : 0 < sigma) (hβ : 0 < beta)
    (hg : gHat ≠ 0) :
    triggerRatio sigma beta gHat e < 1 ↔ 0 < triggerFunction sigma beta gHat e := by
  rw [triggerRatio_eq_div hσ hβ, triggerFunction_apply, div_lt_one (abs_pos.mpr hg),
    div_mul_eq_mul_div, div_lt_iff₀ hσ, mul_comm |gHat| sigma, sub_pos]

/-! ### 2. Averaged Error Derivatives and Quotient Derivative -/

/-- Exact eight-term nonlinear averaged error derivative `de_av / dtBar` (`(eq:dotEav_1)`). -/
noncomputable def errorAvgNonlinearDeriv (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (gHat gammaTilde e : ℝ) : ℝ :=
  (d.amp ^ 2 * c.gain / (2 * d.omega * m.hStar)) * gHat +
    (d.amp ^ 2 * c.gain / (2 * d.omega)) * e +
    (d.amp ^ 2 * m.hStar * c.gain / (2 * d.omega * m.hStar)) * gammaTilde * gHat +
    (c.omegaR / d.omega) * gammaTilde * gHat +
    (c.omegaR / d.omega) * m.hStar * gammaTilde ^ 2 * gHat +
    (d.amp ^ 2 / (2 * d.omega)) * c.gain * gammaTilde * gHat +
    (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * gammaTilde * e +
    (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * gammaTilde ^ 2 * gHat

/-- Definitional equation for `errorAvgNonlinearDeriv`. -/
theorem errorAvgNonlinearDeriv_def (m : ExtremumMap) (d : DitherSignal) (c : NewtonController) :
    errorAvgNonlinearDeriv m d c = fun gHat gammaTilde e : ℝ ↦
      (d.amp ^ 2 * c.gain / (2 * d.omega * m.hStar)) * gHat +
        (d.amp ^ 2 * c.gain / (2 * d.omega)) * e +
        (d.amp ^ 2 * m.hStar * c.gain / (2 * d.omega * m.hStar)) * gammaTilde * gHat +
        (c.omegaR / d.omega) * gammaTilde * gHat +
        (c.omegaR / d.omega) * m.hStar * gammaTilde ^ 2 * gHat +
        (d.amp ^ 2 / (2 * d.omega)) * c.gain * gammaTilde * gHat +
        (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * gammaTilde * e +
        (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * gammaTilde ^ 2 * gHat := (rfl)

/-- Pointwise evaluation formula for `errorAvgNonlinearDeriv`. -/
@[simp, grind =] theorem errorAvgNonlinearDeriv_apply (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (gHat gammaTilde e : ℝ) :
    errorAvgNonlinearDeriv m d c gHat gammaTilde e =
      (d.amp ^ 2 * c.gain / (2 * d.omega * m.hStar)) * gHat +
        (d.amp ^ 2 * c.gain / (2 * d.omega)) * e +
        (d.amp ^ 2 * m.hStar * c.gain / (2 * d.omega * m.hStar)) * gammaTilde * gHat +
        (c.omegaR / d.omega) * gammaTilde * gHat +
        (c.omegaR / d.omega) * m.hStar * gammaTilde ^ 2 * gHat +
        (d.amp ^ 2 / (2 * d.omega)) * c.gain * gammaTilde * gHat +
        (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * gammaTilde * e +
        (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * gammaTilde ^ 2 * gHat := (rfl)

/-- Linearized averaged error derivative `de_av / dtBar` (`(eq:dotEav_2)`). -/
noncomputable def errorAvgLinearDeriv (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (gHat e : ℝ) : ℝ :=
  (d.amp ^ 2 * c.gain / (2 * d.omega * m.hStar)) * gHat + (d.amp ^ 2 * c.gain / (2 * d.omega)) * e

/-- Definitional equation for `errorAvgLinearDeriv`. -/
theorem errorAvgLinearDeriv_def (m : ExtremumMap) (d : DitherSignal) (c : NewtonController) :
    errorAvgLinearDeriv m d c = fun gHat e : ℝ ↦
      (d.amp ^ 2 * c.gain / (2 * d.omega * m.hStar)) * gHat +
        (d.amp ^ 2 * c.gain / (2 * d.omega)) * e := (rfl)

/-- Pointwise evaluation formula for `errorAvgLinearDeriv`. -/
@[simp, grind =] theorem errorAvgLinearDeriv_apply (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (gHat e : ℝ) : errorAvgLinearDeriv m d c gHat e =
      (d.amp ^ 2 * c.gain / (2 * d.omega * m.hStar)) * gHat +
        (d.amp ^ 2 * c.gain / (2 * d.omega)) * e := (rfl)

/-- Exact within-set derivative `(eq:dotEav_1)` of `e_av` along nonlinear averaged solutions. -/
theorem hasDerivWithinAt_epochError_nonlinear {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv γtildeAv eAv : ℝ → ℝ} {tBar : ℕ → ℝ} {k : ℕ}
    {S : Set ℝ} (hsol : IsNonlinearAveragedSolOn m d c gHatAv θtildeAv γtildeAv eAv S)
    (he : ∀ u ∈ S, eAv u = epochError tBar (fun r ↦ γtildeAv r + 1 / m.hStar) gHatAv k u)
    {s : ℝ} (hs : s ∈ S) :
    HasDerivWithinAt eAv (errorAvgNonlinearDeriv m d c (gHatAv s) (γtildeAv s) (eAv s)) S s := by
  have ⟨hg, _, hγ⟩ := (isNonlinearAveragedSolOn_iff ..).mp hsol s hs
  have herr :=
    (hasDerivWithinAt_const s S ((γtildeAv (tBar k) + 1 / m.hStar) * gHatAv (tBar k))).sub
      ((hγ.add_const (1 / m.hStar)).mul hg)
  refine (herr.congr he (he s hs)).congr_deriv ?_
  simp only [errorAvgNonlinearDeriv_apply]; field_simp [m.hStar_ne, d.omega_pos.ne']; ring

/-- Exact within-set derivative `(eq:dotEav_2)` of `e_av` along linearized averaged solutions. -/
theorem hasDerivWithinAt_epochError_linear {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv gammaTildeAv eAv : ℝ → ℝ} {tBar : ℕ → ℝ} {k : ℕ}
    {S : Set ℝ} (hsol : IsLinearizedAveragedSolOn m d c gHatAv θtildeAv gammaTildeAv eAv S)
    (he : ∀ u ∈ S, eAv u = epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv k u)
    {s : ℝ} (hs : s ∈ S) :
    HasDerivWithinAt eAv (errorAvgLinearDeriv m d c (gHatAv s) (eAv s)) S s := by
  have hg := ((isLinearizedAveragedSolOn_iff ..).mp hsol s hs).1
  have herr := (hasDerivWithinAt_const s S ((1 / m.hStar) * gHatAv (tBar k))).sub
    (hg.const_mul (1 / m.hStar))
  refine (herr.congr he (he s hs)).congr_deriv ?_
  simp only [errorAvgLinearDeriv_apply]; field_simp [m.hStar_ne, d.omega_pos.ne']; ring

/-- Explicit global affine-exponential trajectory witnessing `IsLinearizedAveragedSolOn` on
`Set.univ`, together with initial gradient value `gHatAv t₀ = g₀` and error identity. -/
theorem isLinearizedAveragedSolOn_affine_witness (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (t₀ g₀ γ₀ : ℝ) :
    let gHatAv : ℝ → ℝ := fun u ↦ g₀ * (1 - (d.amp ^ 2 * c.gain / (2 * d.omega)) * (u - t₀))
    let θtildeAv : ℝ → ℝ := fun u ↦ (2 / (d.amp ^ 2 * m.hStar)) * gHatAv u
    let gammaTildeAv : ℝ → ℝ := fun u ↦ γ₀ * Real.exp (-(c.omegaR / d.omega) * u)
    let eAv : ℝ → ℝ := fun u ↦ (1 / m.hStar) * (g₀ - gHatAv u)
    IsLinearizedAveragedSolOn m d c gHatAv θtildeAv gammaTildeAv eAv Set.univ ∧
      gHatAv t₀ = g₀ ∧ (∀ u : ℝ, eAv u = (1 / m.hStar) * (g₀ - gHatAv u)) := by
  intro gHatAv θtildeAv gammaTildeAv eAv
  have hg_deriv : ∀ u : ℝ,
      HasDerivAt gHatAv (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * g₀) u := fun u ↦
    ((((hasDerivAt_id' u).sub_const t₀).const_mul (d.amp ^ 2 * c.gain / (2 * d.omega))
      |>.const_sub 1 |>.const_mul g₀)).congr_deriv (by ring)
  refine ⟨fun u _ ↦ ⟨?_, ?_, ?_⟩, ?_, fun _ ↦ rfl⟩
  · refine (hg_deriv u).hasDerivWithinAt.congr_deriv ?_
    dsimp [eAv]; field_simp [m.hStar_ne]; ring
  · refine ((hg_deriv u).const_mul (2 / (d.amp ^ 2 * m.hStar))).hasDerivWithinAt.congr_deriv ?_
    dsimp [θtildeAv, eAv]; field_simp [d.amp_pos.ne', d.omega_pos.ne', m.hStar_ne]; ring
  · refine (((hasDerivAt_id' u).const_mul
      (-(c.omegaR / d.omega))).exp.const_mul γ₀).hasDerivWithinAt.congr_deriv ?_
    dsimp [gammaTildeAv]; ring
  · dsimp [gHatAv]; ring

/-- Non-vacuous global trajectory witness for `IsLinearizedAveragedSolOn` on `Set.univ`
with nonvanishing initial gradient at epoch `tBar k` and exact `epochError` identity. -/
theorem exists_isLinearizedAveragedSolOn_for_epoch (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (tBar : ℕ → ℝ) (k : ℕ) {g₀ : ℝ} (hg₀ : g₀ ≠ 0) (γ₀ : ℝ) :
    ∃ gHatAv θtildeAv gammaTildeAv eAv : ℝ → ℝ,
      gHatAv (tBar k) ≠ 0 ∧ Continuous gHatAv ∧
        IsLinearizedAveragedSolOn m d c gHatAv θtildeAv gammaTildeAv eAv Set.univ ∧
        (∀ u : ℝ, eAv u = epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv k u) := by
  let gHatAv : ℝ → ℝ := fun u ↦ g₀ * (1 - (d.amp ^ 2 * c.gain / (2 * d.omega)) * (u - tBar k))
  let θtildeAv : ℝ → ℝ := fun u ↦ (2 / (d.amp ^ 2 * m.hStar)) * gHatAv u
  let gammaTildeAv : ℝ → ℝ := fun u ↦ γ₀ * Real.exp (-(c.omegaR / d.omega) * u)
  let eAv : ℝ → ℝ := fun u ↦ (1 / m.hStar) * (g₀ - gHatAv u)
  obtain ⟨hsol, hg_init, he_eq⟩ := isLinearizedAveragedSolOn_affine_witness m d c (tBar k) g₀ γ₀
  change gHatAv (tBar k) = g₀ at hg_init
  change ∀ u : ℝ, eAv u = (1 / m.hStar) * (g₀ - gHatAv u) at he_eq
  refine ⟨gHatAv, θtildeAv, gammaTildeAv, eAv, ?_, ?_, hsol, fun u ↦ ?_⟩
  · rwa [hg_init]
  · exact continuous_const.mul
      (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))
  · rw [he_eq u, epochError_apply, hg_init]; ring

private lemma hasDerivAt_abs_of_ne_zero {x : ℝ} (hx : x ≠ 0) : HasDerivAt abs (x / |x|) x := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · rw [abs_of_neg hn, div_neg_eq_neg_div, div_self hn.ne]
    exact (hasDerivAt_id' x).neg.congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hn) fun _ hy ↦ abs_of_neg hy)
  · rw [abs_of_pos hp, div_self hp.ne']
    exact (hasDerivAt_id' x).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hp) fun _ hy ↦ abs_of_pos hy)

/-- Exact quotient derivative `(eq:dotPhi_1_static_pf2)` wherever `e_av s ≠ 0`, `Ĝ_av s ≠ 0`. -/
theorem hasDerivWithinAt_triggerRatio_of_ne_zero {sigma beta : ℝ} {eAv gHatAv : ℝ → ℝ}
    {e' g' s : ℝ} {S : Set ℝ} (he : HasDerivWithinAt eAv e' S s)
    (hg : HasDerivWithinAt gHatAv g' S s) (he0 : eAv s ≠ 0) (hg0 : gHatAv s ≠ 0) :
    HasDerivWithinAt (fun u ↦ triggerRatio sigma beta (gHatAv u) (eAv u))
      (Real.sqrt (peterPaulP sigma beta / peterPaulQ sigma) * (1 / (|eAv s| * |gHatAv s|)) *
        (eAv s * e' - gHatAv s * g' * (|eAv s| / |gHatAv s|) ^ 2)) S s := by
  have hq := (((hasDerivAt_abs_of_ne_zero he0).comp_hasDerivWithinAt s he).div
    ((hasDerivAt_abs_of_ne_zero hg0).comp_hasDerivWithinAt s hg)
    (abs_ne_zero.mpr hg0)).const_mul (Real.sqrt (peterPaulP sigma beta / peterPaulQ sigma))
  refine (hq.congr (fun _ _ ↦ by simp [triggerRatio_apply, mul_div_assoc])
    (by simp [triggerRatio_apply, mul_div_assoc])).congr_deriv ?_
  simp only [Function.comp_def]; field_simp [abs_ne_zero.mpr he0, abs_ne_zero.mpr hg0]

/-! ### 3. Riccati Differential Inequality, Exact Solution, and Dwell Times -/

/-- Hessian scaling bound `M_H = max {|H^*|⁻¹, 1, |H^*|}`. -/
noncomputable def hessianScaleBound (hStar : ℝ) : ℝ := max |hStar|⁻¹ (max 1 |hStar|)

/-- Definitional equation for `hessianScaleBound`. -/
theorem hessianScaleBound_def :
    hessianScaleBound = fun hStar : ℝ ↦ max |hStar|⁻¹ (max 1 |hStar|) := (rfl)

/-- Pointwise evaluation formula for `hessianScaleBound`. -/
@[simp, grind =] theorem hessianScaleBound_apply (hStar : ℝ) :
    hessianScaleBound hStar = max |hStar|⁻¹ (max 1 |hStar|) := (rfl)

/-- Lower bound `1 ≤ hessianScaleBound H^*`. -/
theorem one_le_hessianScaleBound (hStar : ℝ) : 1 ≤ hessianScaleBound hStar :=
  (le_max_left 1 |hStar|).trans (le_max_right _ _)

/-- Strict positivity `0 < hessianScaleBound H^*`. -/
theorem hessianScaleBound_pos (hStar : ℝ) : 0 < hessianScaleBound hStar :=
  zero_lt_one.trans_le (one_le_hessianScaleBound hStar)

/-- Reciprocal bound `|H^*|⁻¹ ≤ hessianScaleBound H^*`. -/
theorem inv_abs_le_hessianScaleBound (hStar : ℝ) : |hStar|⁻¹ ≤ hessianScaleBound hStar :=
  le_max_left _ _

/-- Magnitude bound `|H^*| ≤ hessianScaleBound H^*`. -/
theorem abs_le_hessianScaleBound (hStar : ℝ) : |hStar| ≤ hessianScaleBound hStar :=
  (le_max_right 1 |hStar|).trans (le_max_right _ _)

/-- Differential inequality `(eq:dotPhi_1_1_static_pf2)` for the linearized averaged system. -/
theorem hasDerivWithinAt_triggerRatio_le {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv eAv : ℝ → ℝ} {S : Set ℝ} {s : ℝ} (hg : HasDerivWithinAt gHatAv
      (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv s -
        (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv s) S s)
    (he : HasDerivWithinAt eAv (errorAvgLinearDeriv m d c (gHatAv s) (eAv s)) S s)
    (he0 : eAv s ≠ 0) (hg0 : gHatAv s ≠ 0) :
    ∃ φ' : ℝ, HasDerivWithinAt (fun u ↦ triggerRatio c.sigma c.beta (gHatAv u) (eAv u)) φ' S s ∧
        φ' ≤ (d.amp ^ 2 * c.gain / (2 * d.omega)) * hessianScaleBound m.hStar *
          (c.sigma / c.beta) *
          (c.beta / c.sigma + triggerRatio c.sigma c.beta (gHatAv s) (eAv s)) ^ 2 := by
  have hσ := c.sigma_pos; have hβ := c.beta_pos; have ha := d.amp_pos; have hK := c.gain_pos
  have hω := d.omega_pos; have hH := m.hStar_ne
  have he_pos : 0 < |eAv s| := abs_pos.mpr he0; have hg_pos : 0 < |gHatAv s| := abs_pos.mpr hg0
  refine ⟨_, hasDerivWithinAt_triggerRatio_of_ne_zero he hg he0 hg0, ?_⟩
  let x := |eAv s| / |gHatAv s|
  have h1 : eAv s * errorAvgLinearDeriv m d c (gHatAv s) (eAv s) -
      gHatAv s * (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv s -
        (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv s) * (|eAv s| / |gHatAv s|) ^ 2 =
      (d.amp ^ 2 * c.gain / (2 * d.omega)) *
        ((eAv s * gHatAv s) / m.hStar + 2 * eAv s ^ 2 + m.hStar * gHatAv s * eAv s * x ^ 2) := by
    rw [errorAvgLinearDeriv_apply, div_pow, sq_abs, sq_abs]; field_simp [hH, hω.ne', hg0]; ring
  have hb1 : (eAv s * gHatAv s) / m.hStar ≤ |eAv s| * |gHatAv s| * |m.hStar|⁻¹ :=
    (le_abs_self _).trans_eq (by rw [abs_div, abs_mul, div_eq_mul_inv])
  have hb2 : m.hStar * gHatAv s * eAv s * x ^ 2 ≤ |eAv s| * |gHatAv s| * (|m.hStar| * x ^ 2) :=
    (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul, abs_mul, abs_sq]; ring)
  have hmid : 2 * eAv s ^ 2 = (|eAv s| * |gHatAv s|) * (2 * x) := by
    dsimp [x]; rw [← sq_abs (eAv s)]; field_simp [hg_pos.ne']
  have hpoly : |m.hStar|⁻¹ + 2 * x + |m.hStar| * x ^ 2 ≤
      hessianScaleBound m.hStar * (1 + x) ^ 2 := by
    have hx_nn : 0 ≤ x := by positivity
    nlinarith [inv_abs_le_hessianScaleBound m.hStar, one_le_hessianScaleBound m.hStar,
      abs_le_hessianScaleBound m.hStar, sq_nonneg x]
  have hsum : (eAv s * gHatAv s) / m.hStar + 2 * eAv s ^ 2 + m.hStar * gHatAv s * eAv s * x ^ 2 ≤
      (|eAv s| * |gHatAv s|) * (hessianScaleBound m.hStar * (1 + x) ^ 2) :=
    (by linarith [hb1, hb2, hmid] : _ ≤ (|eAv s| * |gHatAv s|) *
      (|m.hStar|⁻¹ + 2 * x + |m.hStar| * x ^ 2)).trans
      (mul_le_mul_of_nonneg_left hpoly (by positivity))
  refine (mul_le_mul_of_nonneg_left (h1 ▸ mul_le_mul_of_nonneg_left hsum (by positivity))
    (by positivity)).trans_eq ?_
  rw [(peterPaul_sqrt_ratio hσ hβ).1, triggerRatio_eq_div hσ hβ, mul_div_assoc]
  dsimp [x]; field_simp [hσ.ne', hβ.ne', he_pos.ne', hg_pos.ne']

/-- Exact closed-form solution of `(eq:dotTildePhi_v2)` with `phiTildeExact 0 = 0`. -/
noncomputable def phiTildeExact (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (tBar : ℝ) : ℝ :=
  (c.beta / c.sigma) /
    (1 - (d.amp ^ 2 * c.gain / (2 * d.omega)) * hessianScaleBound m.hStar * tBar) -
    c.beta / c.sigma

/-- Definitional equation for `phiTildeExact`. -/
theorem phiTildeExact_def (m : ExtremumMap) (d : DitherSignal) (c : NewtonController) :
    phiTildeExact m d c = fun tBar : ℝ ↦ (c.beta / c.sigma) /
      (1 - (d.amp ^ 2 * c.gain / (2 * d.omega)) * hessianScaleBound m.hStar * tBar) -
      c.beta / c.sigma := (rfl)

/-- Pointwise evaluation formula for `phiTildeExact`. -/
@[simp, grind =] theorem phiTildeExact_apply (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (tBar : ℝ) : phiTildeExact m d c tBar = (c.beta / c.sigma) /
      (1 - (d.amp ^ 2 * c.gain / (2 * d.omega)) * hessianScaleBound m.hStar * tBar) -
      c.beta / c.sigma := (rfl)

/-- Initial value `phiTildeExact m d c 0 = 0`. -/
theorem phiTildeExact_zero (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) : phiTildeExact m d c 0 = 0 := by simp [phiTildeExact_apply]

/-- Exact derivative verification: `phiTildeExact` solves `(eq:dotTildePhi_v2)`. -/
theorem hasDerivAt_phiTildeExact (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    {tBar : ℝ}
    (hden : 1 - (d.amp ^ 2 * c.gain / (2 * d.omega)) * hessianScaleBound m.hStar * tBar ≠ 0) :
    HasDerivAt (phiTildeExact m d c)
      ((d.amp ^ 2 * c.gain / (2 * d.omega)) * hessianScaleBound m.hStar *
        (c.sigma / c.beta) * (c.beta / c.sigma + phiTildeExact m d c tBar) ^ 2) tBar := by
  let C := (d.amp ^ 2 * c.gain / (2 * d.omega)) * hessianScaleBound m.hStar
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - C * s) (-C) tBar :=
    ((hasDerivAt_id' tBar).const_mul C).const_sub 1 |>.congr_deriv (by simp)
  have hphi : phiTildeExact m d c tBar =
      (c.beta / c.sigma) / (1 - C * tBar) - c.beta / c.sigma := rfl
  refine (((hasDerivAt_const tBar (c.beta / c.sigma)).div hlin hden).sub_const
    (c.beta / c.sigma)).congr_deriv ?_
  change _ = C * (c.sigma / c.beta) * (c.beta / c.sigma + phiTildeExact m d c tBar) ^ 2
  rw [hphi]; field_simp [hden, c.sigma_pos.ne', c.beta_pos.ne']; ring; rw [inv_pow]; congr 2; ring

/-- Exact original-time guaranteed dwell time `τ_d = (2 / (a^2 * K * M_H)) * (σ / (σ + β))`. -/
noncomputable def tauDwellExact (m : ExtremumMap) (d : DitherSignal) (c : NewtonController) : ℝ :=
  (2 / (d.amp ^ 2 * c.gain * hessianScaleBound m.hStar)) * (c.sigma / (c.sigma + c.beta))

/-- Definitional equation for `tauDwellExact`. -/
theorem tauDwellExact_def (m : ExtremumMap) (d : DitherSignal) (c : NewtonController) :
    tauDwellExact m d c =
      (2 / (d.amp ^ 2 * c.gain * hessianScaleBound m.hStar)) * (c.sigma / (c.sigma + c.beta)) :=
  (rfl)

/-- Strict positivity `0 < tauDwellExact m d c`. -/
theorem tauDwellExact_pos (m : ExtremumMap) (d : DitherSignal) (c : NewtonController) :
    0 < tauDwellExact m d c := by
  rw [tauDwellExact_def]; have ha := d.amp_pos; have hK := c.gain_pos
  have hM := hessianScaleBound_pos m.hStar; have hσ := c.sigma_pos; have hβ := c.beta_pos
  positivity

/-- Perturbed original-time guaranteed dwell time `τ_d(r)` for `r < 1`. -/
noncomputable def tauDwellPerturbed (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (r : ℝ) : ℝ :=
  (2 / (d.amp ^ 2 * c.gain * hessianScaleBound m.hStar)) * ((1 - r) / (1 + c.beta / c.sigma - r))

/-- Definitional equation for `tauDwellPerturbed`. -/
theorem tauDwellPerturbed_def (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (r : ℝ) : tauDwellPerturbed m d c r =
      (2 / (d.amp ^ 2 * c.gain * hessianScaleBound m.hStar)) *
        ((1 - r) / (1 + c.beta / c.sigma - r)) := (rfl)

/-- At `r = 0`, `tauDwellPerturbed m d c 0 = tauDwellExact m d c`. -/
@[simp, grind =] theorem tauDwellPerturbed_zero (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) : tauDwellPerturbed m d c 0 = tauDwellExact m d c := by
  simp only [tauDwellPerturbed_def, tauDwellExact_def, sub_zero]; field_simp [c.sigma_pos.ne']

/-- Strict positivity `0 < tauDwellPerturbed m d c r` for `r < 1`. -/
theorem tauDwellPerturbed_pos (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    {r : ℝ} (hr1 : r < 1) : 0 < tauDwellPerturbed m d c r := by
  rw [tauDwellPerturbed_def]; have ha := d.amp_pos; have hK := c.gain_pos
  have hM := hessianScaleBound_pos m.hStar; have hσ := c.sigma_pos; have hβ := c.beta_pos
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  have h2 : 0 < 1 + c.beta / c.sigma - r := by linarith [div_pos hβ hσ]
  positivity

private lemma phiTildeExact_rate_mul_lt {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {tBar : ℝ} (ht : tBar < d.omega * tauDwellExact m d c) :
    (d.amp ^ 2 * c.gain / (2 * d.omega)) * hessianScaleBound m.hStar * tBar <
      c.sigma / (c.sigma + c.beta) := by
  have ha := d.amp_pos; have hK := c.gain_pos; have hω := d.omega_pos
  have hM := hessianScaleBound_pos m.hStar
  calc _ < (d.amp ^ 2 * c.gain / (2 * d.omega)) * hessianScaleBound m.hStar *
        (d.omega * tauDwellExact m d c) := mul_lt_mul_of_pos_left ht (by positivity)
    _ = c.sigma / (c.sigma + c.beta) := by
        rw [tauDwellExact_def]; field_simp [ha.ne', hK.ne', hω.ne', hM.ne']

/-- Denominator positivity for `phiTildeExact` when `tBar < d.omega * tauDwellExact m d c`. -/
theorem phiTildeExact_denom_pos_of_lt {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {tBar : ℝ} (ht : tBar < d.omega * tauDwellExact m d c) :
    0 < 1 - (d.amp ^ 2 * c.gain / (2 * d.omega)) * hessianScaleBound m.hStar * tBar := by
  have hσ := c.sigma_pos; have hβ := c.beta_pos; have hlt := phiTildeExact_rate_mul_lt ht
  have hfrac : c.sigma / (c.sigma + c.beta) < 1 := by rw [div_lt_one (by positivity)]; linarith
  linarith

/-- Strict bound `phiTildeExact m d c tBar < 1` for `tBar < d.omega * tauDwellExact m d c`. -/
theorem phiTildeExact_lt_one_of_lt {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {tBar : ℝ} (ht : tBar < d.omega * tauDwellExact m d c) :
    phiTildeExact m d c tBar < 1 := by
  have hσ := c.sigma_pos; have hβ := c.beta_pos
  have hden := phiTildeExact_denom_pos_of_lt ht; have hlt := phiTildeExact_rate_mul_lt ht
  have hden_gt : c.beta / (c.sigma + c.beta) <
      1 - (d.amp ^ 2 * c.gain / (2 * d.omega)) * hessianScaleBound m.hStar * tBar := by
    have : c.beta / (c.sigma + c.beta) = 1 - c.sigma / (c.sigma + c.beta) := by
      field_simp [(by positivity : 0 < c.sigma + c.beta).ne']; ring
    linarith
  rw [phiTildeExact_apply, sub_lt_iff_lt_add, div_lt_iff₀ hden]
  have hprod : c.beta / c.sigma = (1 + c.beta / c.sigma) * (c.beta / (c.sigma + c.beta)) := by
    field_simp [hσ.ne', (by positivity : 0 < c.sigma + c.beta).ne']
  exact hprod.trans_lt (mul_lt_mul_of_pos_left hden_gt (by positivity))

/-! ### 4. Division-Free Riccati Comparison and Zeno Avoidance -/

private lemma abs_ratio_le_of_linear_growth_Icc {g e g' e' : ℝ → ℝ} {b t₀ Δ : ℝ}
    (hb : 0 < b) (hbΔ : b * Δ < 1)
    (hg : ContinuousOn g (Icc t₀ (t₀ + Δ))) (he : ContinuousOn e (Icc t₀ (t₀ + Δ)))
    (hg' : ∀ s ∈ Ico t₀ (t₀ + Δ), HasDerivWithinAt g (g' s) (Ici s) s)
    (he' : ∀ s ∈ Ico t₀ (t₀ + Δ), HasDerivWithinAt e (e' s) (Ici s) s) (he₀ : e t₀ = 0)
    (hg_le : ∀ s ∈ Ico t₀ (t₀ + Δ), |g' s| ≤ b * (|g s| + |e s|))
    (he_le : ∀ s ∈ Ico t₀ (t₀ + Δ), |e' s| ≤ b * (|g s| + |e s|)) :
    (∀ t ∈ Icc t₀ (t₀ + Δ), |e t| ≤ (b * (t - t₀) / (1 - b * (t - t₀))) * |g t|) ∧
      (g t₀ ≠ 0 → ∀ t ∈ Icc t₀ (t₀ + Δ), g t ≠ 0) := by
  have hrat : ∀ t ∈ Icc t₀ (t₀ + Δ),
      |e t| ≤ (b * (t - t₀) / (1 - b * (t - t₀))) * |g t| := fun t ht ↦ by
    have hη : ∀ η > 0, |e t| ≤ (b * (t - t₀) / (1 - b * (t - t₀))) * (|g t| + η) := fun η hη ↦ by
      let P : ℝ → ℝ := fun s ↦ Real.sqrt (g s ^ 2 + η ^ 2); let w : ℝ → ℝ := fun s ↦ |e s| / P s
      have hP_pos : ∀ s, 0 < P s := fun s ↦ hη.trans_le <| (Real.sqrt_sq hη.le).symm.trans_le
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (g s)]))
      have hP_abs : ∀ s, |g s| ≤ P s := fun s ↦ (Real.sqrt_sq (abs_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)))
      have hw_cont : ContinuousOn w (Icc t₀ (t₀ + Δ)) :=
        he.abs.div (((hg.pow 2).add continuousOn_const).sqrt) (fun s _ ↦ (hP_pos s).ne')
      let w' : ℝ → ℝ := fun s ↦
        (NormedSpace.normTangentPos (e s) (e' s) * P s - |e s| * (g s * g' s / P s)) / P s ^ 2
      have hw_deriv : ∀ s ∈ Ico t₀ (t₀ + Δ), HasDerivWithinAt w (w' s) (Ici s) s := fun s hs ↦ by
        have hP_d : HasDerivWithinAt P (g s * g' s / P s) (Ici s) s :=
          ((((hg' s hs).pow 2).add_const (η ^ 2)).sqrt
            (by positivity : 0 < g s ^ 2 + η ^ 2).ne').congr_deriv
            (by dsimp [P]; field_simp [(hP_pos s).ne'])
        exact (by simpa only [Real.norm_eq_abs] using ODE.hasDerivWithinAt_norm (he' s hs) :
          HasDerivWithinAt (fun u ↦ |e u|) _ (Ici s) s).div hP_d (hP_pos s).ne'
      have hw_le : ∀ s ∈ Ico t₀ (t₀ + Δ), w' s ≤ b * (1 + w s) ^ 2 := fun s hs ↦ by
        have hPs := hP_pos s
        have he_t : NormedSpace.normTangentPos (e s) (e' s) ≤ |e' s| := by
          simpa only [Real.norm_eq_abs] using NormedSpace.normTangentPos_le_norm (e s) (e' s)
        have hge : -(g s * g' s / P s) ≤ b * (P s + |e s|) := by
          have h1 : |g s * g' s / P s| ≤ |g' s| := by
            rw [abs_div, abs_mul, abs_of_pos hPs, mul_div_right_comm]
            exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hPs).mpr (hP_abs s))
          exact (neg_le_abs _).trans (h1.trans ((hg_le s hs).trans
            (mul_le_mul_of_nonneg_left (add_le_add (hP_abs s) le_rfl) hb.le)))
        have hb_e := (he_le s hs).trans
          (mul_le_mul_of_nonneg_left (add_le_add (hP_abs s) le_rfl) hb.le)
        have hnum : NormedSpace.normTangentPos (e s) (e' s) * P s - |e s| * (g s * g' s / P s) ≤
            b * (P s + |e s|) * P s + |e s| * (b * (P s + |e s|)) := by
          nlinarith [he_t.trans hb_e, hge, hPs, abs_nonneg (e s)]
        exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans_eq
          (by dsimp [w]; field_simp [hPs.ne'])
      have hw_nn : ∀ s, 0 ≤ w s := fun s ↦ div_nonneg (abs_nonneg _) (hP_pos s).le
      let V : ℝ → ℝ := fun s ↦ 1 - b * (s - t₀) - (1 + w s)⁻¹
      have hV_cont : ContinuousOn V (Icc t₀ (t₀ + Δ)) :=
        (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.sub
          continuousOn_const))).sub (((continuousOn_const (c := (1 : ℝ))).add hw_cont).inv₀
          fun s _ ↦ by dsimp; linarith [hw_nn s])
      have hV_d : ∀ s ∈ Ico t₀ (t₀ + Δ), HasDerivWithinAt V
          (-b - -(w' s / (1 + w s) ^ 2)) (Ici s) s := fun s hs ↦
        ((((hasDerivAt_id' s).sub_const t₀).const_mul b).const_sub
          1).hasDerivWithinAt.congr_deriv (by simp) |>.sub
          ((((hw_deriv s hs).const_add 1).inv (by linarith [hw_nn s])).congr_deriv (by ring))
      have hV_bd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hV_cont hV_d
        (fun s hs ↦ by
          have hd := (div_le_iff₀ (sq_pos_of_pos (by linarith [hw_nn s]))).mpr (hw_le s hs)
          simpa using sub_nonpos.mpr hd) ht
      have hV0 : V t₀ = 0 := by simp [V, w, he₀]
      simp only [V, hV0, zero_mul, neg_zero, Real.exp_zero, mul_one] at hV_bd
      have hden_pos : 0 < 1 - b * (t - t₀) := by nlinarith [ht.1, ht.2]
      have hinv : 1 + w t ≤ (1 - b * (t - t₀))⁻¹ :=
        (inv_inv (1 + w t)).symm ▸ inv_anti₀ hden_pos (by linarith)
      have hsub : (1 - b * (t - t₀))⁻¹ - 1 = b * (t - t₀) / (1 - b * (t - t₀)) := by
        field_simp [hden_pos.ne']; ring
      have hP_up : P t ≤ |g t| + η := le_of_sq_le_sq
        (by rw [Real.sq_sqrt (by positivity)]; nlinarith [abs_nonneg (g t), sq_abs (g t)])
        (by positivity)
      calc |e t| = w t * P t := by dsimp [w]; field_simp [(hP_pos t).ne']
        _ ≤ (b * (t - t₀) / (1 - b * (t - t₀))) * P t :=
            mul_le_mul_of_nonneg_right (by linarith) (hP_pos t).le
        _ ≤ (b * (t - t₀) / (1 - b * (t - t₀))) * (|g t| + η) :=
            mul_le_mul_of_nonneg_left hP_up
              (div_nonneg (mul_nonneg hb.le (sub_nonneg.mpr ht.1)) hden_pos.le)
    have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    exact ge_of_tendsto (by simpa using tendsto_const_nhds.mul (tendsto_const_nhds.add hid))
      (eventually_nhdsWithin_of_forall hη)
  refine ⟨hrat, fun hg₀ t ht ↦ ?_⟩
  let B := b * Δ / (1 - b * Δ); have hdenΔ : 0 < 1 - b * Δ := sub_pos.mpr hbΔ
  let C := b * (1 + B)
  have hneg_sq := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun s ↦ -(g s ^ 2)) (V' := fun s ↦ -(2 * g s * g' s)) (a := t₀) (b := t₀ + Δ)
    (lam := 2 * C) ((hg.pow 2).neg) (fun s hs ↦ ((hg' s hs).pow 2).neg.congr_deriv (by ring))
    (fun s hs ↦ by
      have hψ_le : b * (s - t₀) / (1 - b * (s - t₀)) ≤ B := by
        have hdens : 0 < 1 - b * (s - t₀) := by nlinarith [hs.1, hs.2]
        dsimp [B]; rw [div_le_div_iff₀ hdens hdenΔ]; nlinarith [hs.1, hs.2]
      have hes := (hrat s (Ico_subset_Icc_self hs)).trans
        (mul_le_mul_of_nonneg_right hψ_le (abs_nonneg _))
      have hg's : |g' s| ≤ C * |g s| := (hg_le s hs).trans (by dsimp [C]; nlinarith)
      have hsq : |2 * g s * g' s| ≤ 2 * C * g s ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, ← sq_abs (g s)]
        nlinarith [abs_nonneg (g s)]
      linarith [(abs_le.mp hsq).1]) ht
  have hpos : 0 < g t₀ ^ 2 * Real.exp (-(2 * C * (t - t₀))) :=
    mul_pos (sq_pos_of_ne_zero hg₀) (Real.exp_pos _)
  exact sq_pos_iff.mp (by linarith)

private lemma mem_nhdsWithin_Ici_of_Ico {a b s : ℝ} (hs : s ∈ Ico a b) : Ico a b ∈ 𝓝[≥] s :=
  mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio b, IsOpen.mem_nhds isOpen_Iio hs.2, fun _ hy ↦ ⟨hs.1.trans hy.2, hy.1⟩⟩

private lemma hasDerivWithinAt_Ici_of_Ico {f : ℝ → ℝ} {f' a b s : ℝ}
    (hs : s ∈ Ico a b) (hf : HasDerivWithinAt f f' (Ico a b) s) :
    HasDerivWithinAt f f' (Ici s) s :=
  (hf.mono_of_mem_nhdsWithin (mem_nhdsWithin_Ici_of_Ico hs)).mono (fun _ hy ↦ hy)

private lemma linearized_abs_ratio_and_ne_zero {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv eAv : ℝ → ℝ} {tBar : ℕ → ℝ} {k : ℕ} {Δ : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ < d.omega * tauDwellExact m d c)
    (hcont : ContinuousOn gHatAv (Icc (tBar k) (tBar k + Δ)))
    (hg_d : ∀ s ∈ Ico (tBar k) (tBar k + Δ), HasDerivWithinAt gHatAv
      (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv s -
        (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv s) (Ici s) s)
    (he : ∀ s ∈ Icc (tBar k) (tBar k + Δ),
      eAv s = epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv k s) :
    (∀ s ∈ Icc (tBar k) (tBar k + Δ),
      |eAv s| ≤ ((d.amp ^ 2 * c.gain / (2 * d.omega)) * hessianScaleBound m.hStar * (s - tBar k) /
        (1 - (d.amp ^ 2 * c.gain / (2 * d.omega)) * hessianScaleBound m.hStar * (s - tBar k))) *
        |gHatAv s|) ∧
      (gHatAv (tBar k) ≠ 0 → ∀ s ∈ Icc (tBar k) (tBar k + Δ), gHatAv s ≠ 0) := by
  let b := (d.amp ^ 2 * c.gain / (2 * d.omega)) * hessianScaleBound m.hStar
  have ha := d.amp_pos; have hK := c.gain_pos; have hω := d.omega_pos
  have hM := hessianScaleBound_pos m.hStar; have hσ := c.sigma_pos; have hβ := c.beta_pos
  have hα_nn : 0 ≤ d.amp ^ 2 * c.gain / (2 * d.omega) := by positivity
  have he_d : ∀ s ∈ Ico (tBar k) (tBar k + Δ),
      HasDerivWithinAt eAv (errorAvgLinearDeriv m d c (gHatAv s) (eAv s)) (Ici s) s :=
    fun s hs ↦ by
      have h1 : HasDerivWithinAt (epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv k) _ (Ici s) s :=
        (hasDerivWithinAt_const s (Ici s) ((1 / m.hStar) * gHatAv (tBar k))).sub
          ((hg_d s hs).const_mul (1 / m.hStar))
      refine (HasDerivWithinAt.congr_of_eventuallyEq h1
        (Filter.Eventually.mono (mem_nhdsWithin_Ici_of_Ico hs)
          fun u hu ↦ he u (Ico_subset_Icc_self hu))
        (he s (Ico_subset_Icc_self hs))).congr_deriv ?_
      simp only [errorAvgLinearDeriv_apply]; field_simp [m.hStar_ne, hω.ne']; ring
  refine abs_ratio_le_of_linear_growth_Icc (by positivity)
    ((phiTildeExact_rate_mul_lt hΔ).trans (by rw [div_lt_one (by positivity)]; linarith)) hcont
    (((continuousOn_const (c := (1 / m.hStar) * gHatAv (tBar k))).sub
      ((continuousOn_const (c := 1 / m.hStar)).mul hcont)).congr
      fun s hs ↦ by rw [he s hs, epochError_apply]; rfl)
    hg_d he_d (by rw [he (tBar k) ⟨le_rfl, by linarith⟩, epochError_self]) (fun s _ ↦ by
      rw [show -(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv s -
          (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv s =
          -(d.amp ^ 2 * c.gain / (2 * d.omega)) * (gHatAv s + m.hStar * eAv s) by ring,
        abs_mul, abs_neg, abs_of_nonneg hα_nn]
      refine (mul_le_mul_of_nonneg_left
        ((abs_add_le (gHatAv s) (m.hStar * eAv s)).trans_eq (by rw [abs_mul])) hα_nn).trans ?_
      rw [mul_assoc]; gcongr
      nlinarith [one_le_hessianScaleBound m.hStar, abs_le_hessianScaleBound m.hStar,
        abs_nonneg (gHatAv s), abs_nonneg (eAv s)]) (fun s _ ↦ by
      rw [errorAvgLinearDeriv_apply, show (d.amp ^ 2 * c.gain / (2 * d.omega * m.hStar)) *
          gHatAv s + (d.amp ^ 2 * c.gain / (2 * d.omega)) * eAv s =
          (d.amp ^ 2 * c.gain / (2 * d.omega)) * (m.hStar⁻¹ * gHatAv s + eAv s) by
        field_simp [m.hStar_ne, hω.ne'], abs_mul, abs_of_nonneg hα_nn]
      refine (mul_le_mul_of_nonneg_left
        ((abs_add_le (m.hStar⁻¹ * gHatAv s) (eAv s)).trans_eq (by rw [abs_mul, abs_inv]))
        hα_nn).trans ?_
      rw [mul_assoc]; gcongr
      nlinarith [one_le_hessianScaleBound m.hStar, inv_abs_le_hessianScaleBound m.hStar,
        abs_nonneg (gHatAv s), abs_nonneg (eAv s)])

private lemma triggerRatio_le_phiTildeExact_Ici {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv eAv : ℝ → ℝ} {tBar : ℕ → ℝ} {k : ℕ} {Δ : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ < d.omega * tauDwellExact m d c)
    (hcont : ContinuousOn gHatAv (Icc (tBar k) (tBar k + Δ)))
    (hg_d : ∀ s ∈ Ico (tBar k) (tBar k + Δ), HasDerivWithinAt gHatAv
      (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv s -
        (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv s) (Ici s) s)
    (he : ∀ s ∈ Icc (tBar k) (tBar k + Δ),
      eAv s = epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv k s)
    (hg₀ : gHatAv (tBar k) ≠ 0) {s : ℝ} (hs : s ∈ Icc (tBar k) (tBar k + Δ)) :
    gHatAv s ≠ 0 ∧
      triggerRatio c.sigma c.beta (gHatAv s) (eAv s) ≤ phiTildeExact m d c (s - tBar k) := by
  have hlin := linearized_abs_ratio_and_ne_zero hΔ0 hΔ hcont hg_d he
  have hrat := hlin.1 s hs
  have hg_ne := hlin.2 hg₀ s hs
  have hden_pos := phiTildeExact_denom_pos_of_lt (m := m) (d := d) (c := c)
    (tBar := s - tBar k) (by linarith [hs.2])
  let u := (d.amp ^ 2 * c.gain / (2 * d.omega)) * hessianScaleBound m.hStar * (s - tBar k)
  have hu : 1 - u ≠ 0 := hden_pos.ne'
  have hphi_eq : (c.beta / c.sigma) * (u / (1 - u)) = phiTildeExact m d c (s - tBar k) := by
    rw [phiTildeExact_apply]
    change (c.beta / c.sigma) * (u / (1 - u)) = (c.beta / c.sigma) / (1 - u) - c.beta / c.sigma
    field_simp [hu, c.sigma_pos.ne']; ring
  refine ⟨hg_ne, ?_⟩
  rw [triggerRatio_eq_div c.sigma_pos c.beta_pos, ← hphi_eq, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (abs_pos.mpr hg_ne)).mpr hrat)
    (div_pos c.beta_pos c.sigma_pos).le

/-- Division-free Riccati comparison bound (`(eq:tildePhi_v2)`) on `[tBar k, tBar k + Δ]`. -/
theorem triggerRatio_le_phiTildeExact {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv γtildeAv eAv : ℝ → ℝ} {tBar : ℕ → ℝ} {k : ℕ}
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ < d.omega * tauDwellExact m d c)
    (hcont : ContinuousOn gHatAv (Icc (tBar k) (tBar k + Δ)))
    (hsol : IsLinearizedAveragedSolOn m d c gHatAv θtildeAv γtildeAv eAv
      (Ico (tBar k) (tBar k + Δ))) (he : ∀ s ∈ Icc (tBar k) (tBar k + Δ),
      eAv s = epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv k s)
    (hg₀ : gHatAv (tBar k) ≠ 0) {s : ℝ} (hs : s ∈ Icc (tBar k) (tBar k + Δ)) :
    gHatAv s ≠ 0 ∧
      triggerRatio c.sigma c.beta (gHatAv s) (eAv s) ≤ phiTildeExact m d c (s - tBar k) :=
  triggerRatio_le_phiTildeExact_Ici hΔ0 hΔ hcont (fun r hr ↦
    hasDerivWithinAt_Ici_of_Ico hr ((isLinearizedAveragedSolOn_iff ..).mp hsol r hr).1) he hg₀ hs

private lemma triggerFunction_pos_Ici {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv eAv : ℝ → ℝ} {tBar : ℕ → ℝ} {k : ℕ} {Δ : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ < d.omega * tauDwellExact m d c)
    (hcont : ContinuousOn gHatAv (Icc (tBar k) (tBar k + Δ)))
    (hg_d : ∀ s ∈ Ico (tBar k) (tBar k + Δ), HasDerivWithinAt gHatAv
      (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv s -
        (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv s) (Ici s) s)
    (he : ∀ s ∈ Icc (tBar k) (tBar k + Δ),
      eAv s = epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv k s)
    (hg₀ : gHatAv (tBar k) ≠ 0) {s : ℝ} (hs : s ∈ Icc (tBar k) (tBar k + Δ)) :
    gHatAv s ≠ 0 ∧ 0 < triggerFunction c.sigma c.beta (gHatAv s) (eAv s) := by
  have ⟨hg_ne, hle⟩ := triggerRatio_le_phiTildeExact_Ici hΔ0 hΔ hcont hg_d he hg₀ hs
  exact ⟨hg_ne, (triggerRatio_lt_one_iff c.sigma_pos c.beta_pos hg_ne).mp
    (hle.trans_lt (phiTildeExact_lt_one_of_lt (by linarith [hs.2])))⟩

/-- Division-free strict trigger positivity on `[tBar k, tBar k + Δ]` for `0 ≤ Δ < ω * τ_d`. -/
theorem triggerFunction_pos_of_lt_tauDwellExact_linearized {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv γtildeAv eAv : ℝ → ℝ} {tBar : ℕ → ℝ} {k : ℕ}
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ < d.omega * tauDwellExact m d c)
    (hcont : ContinuousOn gHatAv (Icc (tBar k) (tBar k + Δ)))
    (hsol : IsLinearizedAveragedSolOn m d c gHatAv θtildeAv γtildeAv eAv
      (Ico (tBar k) (tBar k + Δ))) (he : ∀ s ∈ Icc (tBar k) (tBar k + Δ),
      eAv s = epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv k s)
    (hg₀ : gHatAv (tBar k) ≠ 0) {s : ℝ} (hs : s ∈ Icc (tBar k) (tBar k + Δ)) :
    gHatAv s ≠ 0 ∧ 0 < triggerFunction c.sigma c.beta (gHatAv s) (eAv s) :=
  triggerFunction_pos_Ici hΔ0 hΔ hcont (fun r hr ↦
    hasDerivWithinAt_Ici_of_Ico hr ((isLinearizedAveragedSolOn_iff ..).mp hsol r hr).1)
    he hg₀ hs

private lemma continuousWithinAt_trigger_epoch {m : ExtremumMap} (c : NewtonController)
    {gHatAv : ℝ → ℝ} {tBar : ℕ → ℝ} {k : ℕ} {S : Set ℝ} {x : ℝ}
    (hg : ContinuousWithinAt gHatAv S x) :
    ContinuousWithinAt (fun t ↦ triggerFunction c.sigma c.beta (gHatAv t)
      (epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv k t)) S x := by
  have he : ContinuousWithinAt (epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv k) S x :=
    continuousWithinAt_const.sub (continuousWithinAt_const.mul hg)
  exact ((continuousWithinAt_const.mul hg.abs).sub (continuousWithinAt_const.mul he.abs)).congr
    (fun _ _ ↦ (triggerFunction_apply _ _ _ _).symm) (triggerFunction_apply _ _ _ _).symm

private lemma step_dwellTime_ge_of_linearized_Ici {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv : ℝ → ℝ} {tBar : ℕ → ℝ} {k : ℕ}
    (hsched : IsStaticEventTriggeredSchedule c.sigma c.beta gHatAv
      (epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv) tBar)
    (hcont : ContinuousOn gHatAv (Ici (tBar k)))
    (hg_d : ∀ s ∈ Ico (tBar k) (tBar (k + 1)), HasDerivWithinAt gHatAv
      (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv s -
        (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain *
          epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv k s) (Ici s) s)
    (hne : {t : ℝ | tBar k < t ∧ triggerFunction c.sigma c.beta (gHatAv t)
      (epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv k t) < 0}.Nonempty)
    (hg_k : gHatAv (tBar k) ≠ 0) :
    d.omega * tauDwellExact m d c ≤ tBar (k + 1) - tBar k := by
  by_contra hlt; push Not at hlt
  obtain ⟨hk_lt, hinf⟩ := hsched.step_of_nonempty hne
  have hpos := (triggerFunction_pos_Ici (m := m) (d := d) (c := c) (k := k) (tBar := tBar)
    (sub_nonneg.mpr hk_lt.le) hlt (hcont.mono fun s hs ↦ hs.1)
    (fun s hs ↦ hg_d s (by simpa only [add_sub_cancel] using hs)) (fun _ _ ↦ rfl) hg_k
    (s := tBar (k + 1)) ⟨hk_lt.le, by linarith⟩).2
  let φ : ℝ → ℝ := fun t ↦
    triggerFunction c.sigma c.beta (gHatAv t) (epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv k t)
  have hφ_cont := continuousWithinAt_trigger_epoch (m := m) (tBar := tBar) (k := k) c
    (ContinuousWithinAt.mono (s := Ici (tBar (k + 1))) (hcont (tBar (k + 1)) hk_lt.le)
      (fun _ ht ↦ hk_lt.le.trans ht))
  obtain ⟨δ, hδ, hBall⟩ :=
    Metric.continuousWithinAt_iff.mp hφ_cont (φ (tBar (k + 1)) / 2) (half_pos hpos)
  have hlb : tBar (k + 1) + δ ≤ tBar (k + 1) := by
    rw [hinf]; refine le_csInf hne fun t ht ↦ ?_; by_contra hnot
    rcases lt_or_ge t (tBar (k + 1)) with htl | htr
    · exact absurd ht.2 (not_lt_of_ge (hsched.trigger_nonneg_on_Ico k ⟨ht.1.le, htl⟩))
    · have hφd := hBall htr (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htr)]; linarith [not_le.mp hnot])
      rw [Real.dist_eq] at hφd; linarith [(abs_lt.mp hφd).1, ht.2]
  linarith

/-- Single-step uniform dwell-time lower bound `tBar (k + 1) - tBar k ≥ ω * τ_d`. -/
theorem step_dwellTime_ge_of_linearized {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv γtildeAv : ℝ → ℝ} {tBar : ℕ → ℝ} {k : ℕ}
    (hsched : IsStaticEventTriggeredSchedule c.sigma c.beta gHatAv
      (epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv) tBar)
    (hcont : ContinuousOn gHatAv (Ici (tBar k)))
    (hsol : IsLinearizedAveragedSolOn m d c gHatAv θtildeAv γtildeAv
      (epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv k) (Ico (tBar k) (tBar (k + 1))))
    (hne : {t : ℝ | tBar k < t ∧ triggerFunction c.sigma c.beta (gHatAv t)
      (epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv k t) < 0}.Nonempty)
    (hg_k : gHatAv (tBar k) ≠ 0) :
    d.omega * tauDwellExact m d c ≤ tBar (k + 1) - tBar k :=
  step_dwellTime_ge_of_linearized_Ici hsched hcont (fun s hs ↦
    hasDerivWithinAt_Ici_of_Ico hs ((isLinearizedAveragedSolOn_iff ..).mp hsol s hs).1) hne hg_k

private lemma linearized_epoch_nonempty_and_next_ne_zero {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv : ℝ → ℝ} {tBar : ℕ → ℝ} {k : ℕ}
    (hsched : IsStaticEventTriggeredSchedule c.sigma c.beta gHatAv
      (epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv) tBar) (hcont : ContinuousOn gHatAv (Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt gHatAv (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv t -
        (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain *
          samplingError tBar (fun _ ↦ 1 / m.hStar) gHatAv t) (Ici t) t)
    (hg_k : gHatAv (tBar k) ≠ 0) : {t : ℝ | tBar k < t ∧ triggerFunction c.sigma c.beta (gHatAv t)
      (epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv k t) < 0}.Nonempty ∧
      gHatAv (tBar (k + 1)) ≠ 0 := by
  let α : ℝ := d.amp ^ 2 * c.gain / (2 * d.omega)
  have ha := d.amp_pos; have hK := c.gain_pos; have hω := d.omega_pos
  have hα : 0 < α := by positivity
  let e_k : ℝ → ℝ := epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv k
  have htrig0 : ∀ {T : ℝ}, gHatAv T = 0 →
      triggerFunction c.sigma c.beta (gHatAv T) (e_k T) < 0 := fun hgz ↦ by
    rw [triggerFunction_apply, hgz, abs_zero, mul_zero, zero_sub]
    simp only [e_k, epochError_apply, hgz, mul_zero, sub_zero]
    exact neg_neg_iff_pos.mpr
      (mul_pos c.beta_pos (abs_pos.mpr (mul_ne_zero (one_div_ne_zero m.hStar_ne) hg_k)))
  have haffine_on : ∀ {b : ℝ}, tBar k ≤ b →
      (∀ s ∈ Ico (tBar k) b, samplingError tBar (fun _ ↦ 1 / m.hStar) gHatAv s = e_k s) →
      ∀ s ∈ Icc (tBar k) b, gHatAv s = gHatAv (tBar k) * (1 - α * (s - tBar k)) := by
    intro b _ he_eq s hs
    let F : ℝ → ℝ := fun u ↦ gHatAv u - gHatAv (tBar k) * (1 - α * (u - tBar k))
    have hF_cont : ContinuousOn F (Icc (tBar k) b) :=
      (hcont.mono fun _ (hu : _ ∈ Icc (tBar k) b) ↦
        (hsched.isEventSchedule.nonneg k).trans hu.1).sub (Continuous.continuousOn (by fun_prop))
    have hF_d : ∀ u ∈ Ico (tBar k) b, HasDerivWithinAt F 0 (Ici u) u := fun u hu ↦ by
      have hgu : HasDerivWithinAt gHatAv (-α * gHatAv (tBar k)) (Ici u) u := by
        refine (hderiv u ((hsched.isEventSchedule.nonneg k).trans hu.1)).congr_deriv ?_
        rw [he_eq u hu]; dsimp [e_k, α]; field_simp [m.hStar_ne, hω.ne']; ring
      have hlin : HasDerivWithinAt (fun x ↦ gHatAv (tBar k) * (1 - α * (x - tBar k)))
          (-α * gHatAv (tBar k)) (Ici u) u :=
        (((((hasDerivAt_id' u).sub_const (tBar k)).const_mul α).const_sub 1).const_mul
          (gHatAv (tBar k))).hasDerivWithinAt.congr_deriv (by simp; ring)
      exact (hgu.sub hlin).congr_deriv (sub_self _)
    have hup := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := F) (V' := fun _ ↦ 0)
      (lam := 0) hF_cont hF_d (fun _ _ ↦ by norm_num) hs
    have hlow := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun u ↦ -F u)
      (V' := fun _ ↦ 0) (lam := 0) hF_cont.neg
      (fun u hu ↦ (hF_d u hu).neg.congr_deriv (by simp)) (fun _ _ ↦ by norm_num) hs
    have hF0 : F (tBar k) = 0 := by simp [F]
    simp only [F, hF0, neg_zero, zero_mul, Real.exp_zero, mul_one] at hup hlow; linarith
  have hne : {t : ℝ | tBar k < t ∧
      triggerFunction c.sigma c.beta (gHatAv t) (e_k t) < 0}.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hterm := hsched.terminal_of_step_eq (hsched.step_of_empty hempty)
    let T0 := tBar k + α⁻¹
    have hT0_gt : tBar k < T0 := lt_add_of_pos_right _ (inv_pos.mpr hα)
    have haff := haffine_on hT0_gt.le
      (fun s hs ↦ samplingError_eq_of_terminal hsched.monotone _ _ hterm hs.1)
      T0 ⟨hT0_gt.le, le_rfl⟩
    exact Set.eq_empty_iff_forall_notMem.mp hempty T0
      ⟨hT0_gt, htrig0 (by rw [haff]; simp [T0, mul_inv_cancel₀ hα.ne'])⟩
  refine ⟨hne, ?_⟩
  obtain ⟨hk_lt, _⟩ := hsched.step_of_nonempty hne
  have haff_k := haffine_on hk_lt.le
    (fun s hs ↦ samplingError_eq_of_mem_Ico hsched.monotone _ _ hs)
  rcases lt_or_ge (tBar (k + 1) - tBar k) α⁻¹ with hlt_inv | hge_inv
  · rw [haff_k (tBar (k + 1)) ⟨hk_lt.le, le_rfl⟩]
    exact mul_ne_zero hg_k
      (by nlinarith [mul_lt_mul_of_pos_left hlt_inv hα, mul_inv_cancel₀ hα.ne'])
  · exfalso
    rcases lt_or_eq_of_le (by linarith : tBar k + α⁻¹ ≤ tBar (k + 1)) with hlt | heq
    · have hgz : gHatAv (tBar k + α⁻¹) = 0 := by
        rw [haff_k (tBar k + α⁻¹) ⟨by linarith [inv_pos.mpr hα], hlt.le⟩]
        simp [mul_inv_cancel₀ hα.ne']
      exact absurd (htrig0 hgz)
        (not_lt_of_ge (hsched.trigger_nonneg_on_Ico k ⟨by linarith [inv_pos.mpr hα], hlt⟩))
    · have hgz : gHatAv (tBar (k + 1)) = 0 := by
        rw [haff_k (tBar (k + 1)) ⟨hk_lt.le, le_rfl⟩, ← heq]; simp [mul_inv_cancel₀ hα.ne']
      have htr := htrig0 hgz
      have hφ_cont := continuousWithinAt_trigger_epoch (m := m) (tBar := tBar) (k := k) c
        (ContinuousWithinAt.mono (s := Icc (tBar k) (tBar (k + 1)))
          (hcont (tBar (k + 1)) (hsched.isEventSchedule.nonneg (k + 1)))
          (fun _ ht ↦ (hsched.isEventSchedule.nonneg k).trans ht.1))
      obtain ⟨δ, hδ, hBall⟩ := Metric.continuousWithinAt_iff.mp hφ_cont
        (-(triggerFunction c.sigma c.beta (gHatAv (tBar (k + 1))) (e_k (tBar (k + 1)))) / 2)
        (by linarith)
      let s := max (tBar k) (tBar (k + 1) - min (δ / 2) ((tBar (k + 1) - tBar k) / 2))
      have hsm : s ∈ Ico (tBar k) (tBar (k + 1)) := ⟨le_max_left _ _,
        max_lt hk_lt (by linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hk_lt))])⟩
      have hφ_s := hBall (Ico_subset_Icc_self hsm) (by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsm.2.le)]
        linarith [le_max_right (tBar k)
          (tBar (k + 1) - min (δ / 2) ((tBar (k + 1) - tBar k) / 2)),
          min_le_left (δ / 2) ((tBar (k + 1) - tBar k) / 2)])
      rw [Real.dist_eq] at hφ_s; linarith [(abs_lt.mp hφ_s).2, hsched.trigger_nonneg_on_Ico k hsm]

/-- Global uniform dwell time `HasDwellTime` and Zeno exclusion `¬ IsZenoSchedule` in both
stretched fast time `tBar` and original time `tBar / ω` for any linearized averaged ZOH
trajectory with `Ĝ_av(0) ≠ 0`. -/
theorem linearized_hasDwellTime_and_not_isZenoSchedule {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv : ℝ → ℝ} {tBar : ℕ → ℝ}
    (hsched : IsStaticEventTriggeredSchedule c.sigma c.beta gHatAv
      (epochError tBar (fun _ ↦ 1 / m.hStar) gHatAv) tBar) (hcont : ContinuousOn gHatAv (Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt gHatAv (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv t -
        (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain *
          samplingError tBar (fun _ ↦ 1 / m.hStar) gHatAv t) (Ici t) t) (hg0 : gHatAv 0 ≠ 0) :
    Dynamics.HasDwellTime tBar (d.omega * tauDwellExact m d c) ∧
      Dynamics.HasDwellTime (fun k ↦ tBar k / d.omega) (tauDwellExact m d c) ∧
      Tendsto tBar atTop atTop ∧ ¬ Dynamics.IsZenoSchedule tBar ∧
      ¬ Dynamics.IsZenoSchedule (fun k ↦ tBar k / d.omega) := by
  have hg_all : ∀ k : ℕ, gHatAv (tBar k) ≠ 0 := fun k ↦ by
    induction k with
    | zero => rwa [hsched.zero_eq]
    | succ k ih => exact (linearized_epoch_nonempty_and_next_ne_zero hsched hcont hderiv ih).2
  have hdwell_tBar : Dynamics.HasDwellTime tBar (d.omega * tauDwellExact m d c) := by
    refine Dynamics.hasDwellTime_iff.mpr ⟨hsched.isEventSchedule,
      mul_pos d.omega_pos (tauDwellExact_pos m d c), fun k ↦ ?_⟩
    have hne := (linearized_epoch_nonempty_and_next_ne_zero hsched hcont hderiv (hg_all k)).1
    refine step_dwellTime_ge_of_linearized_Ici hsched
      (hcont.mono fun _ hu ↦ (hsched.isEventSchedule.nonneg k).trans hu) (fun s hs ↦ ?_)
      hne (hg_all k)
    refine (hderiv s ((hsched.isEventSchedule.nonneg k).trans hs.1)).congr_deriv ?_
    rw [samplingError_eq_of_mem_Ico hsched.monotone _ _ hs, epochError_apply]
  have hdwell_orig : Dynamics.HasDwellTime (fun k ↦ tBar k / d.omega) (tauDwellExact m d c) := by
    refine Dynamics.hasDwellTime_iff.mpr ⟨Dynamics.isEventSchedule_iff.mpr
      ⟨by simp [hsched.zero_eq], fun _ _ hij ↦ div_le_div_of_nonneg_right (hsched.monotone hij)
        d.omega_pos.le⟩, tauDwellExact_pos m d c, fun k ↦ ?_⟩
    rw [← sub_div, le_div_iff₀ d.omega_pos, mul_comm]; exact hdwell_tBar.step_ge k
  exact ⟨hdwell_tBar, hdwell_orig, hdwell_tBar.tendsto_atTop, hdwell_tBar.not_isZenoSchedule,
    hdwell_orig.not_isZenoSchedule⟩

/-- Nonlinear Riccati dwell-time rate `C_nl(δ)`. -/
noncomputable def nonlinearRiccatiRate (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (δ : ℝ) : ℝ :=
  (d.amp ^ 2 * c.gain / 2) * hessianScaleBound m.hStar * (1 + δ) ^ 2 +
    c.omegaR * δ * (1 + δ) * |m.hStar|⁻¹

/-- Definitional equation for `nonlinearRiccatiRate`. -/
theorem nonlinearRiccatiRate_def (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (δ : ℝ) : nonlinearRiccatiRate m d c δ =
      (d.amp ^ 2 * c.gain / 2) * hessianScaleBound m.hStar * (1 + δ) ^ 2 +
        c.omegaR * δ * (1 + δ) * |m.hStar|⁻¹ := (rfl)

/-- Nonlinear averaged dwell time `τ_nl(δ) = (1 / C_nl(δ)) * (σ / (σ + β))`. -/
noncomputable def tauDwellNonlinear (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (δ : ℝ) : ℝ :=
  (1 / nonlinearRiccatiRate m d c δ) * (c.sigma / (c.sigma + c.beta))

/-- Definitional equation for `tauDwellNonlinear`. -/
theorem tauDwellNonlinear_def (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (δ : ℝ) : tauDwellNonlinear m d c δ =
      (1 / nonlinearRiccatiRate m d c δ) * (c.sigma / (c.sigma + c.beta)) := (rfl)

/-- At `δ = 0`, `tauDwellNonlinear m d c 0 = tauDwellExact m d c`. -/
@[simp, grind =] theorem tauDwellNonlinear_zero (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) : tauDwellNonlinear m d c 0 = tauDwellExact m d c := by
  simp only [tauDwellNonlinear_def, nonlinearRiccatiRate_def, tauDwellExact_def]
  have ha := d.amp_pos.ne'; have hK := c.gain_pos.ne'
  have hM := (hessianScaleBound_pos m.hStar).ne'; have hσ := c.sigma_pos; have hβ := c.beta_pos
  field_simp [ha, hK, hM, (by positivity : 0 < c.sigma + c.beta).ne']; ring

/-- Strict positivity `0 < tauDwellNonlinear m d c δ` for `0 ≤ δ`. -/
theorem tauDwellNonlinear_pos (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    {δ : ℝ} (hδ : 0 ≤ δ) : 0 < tauDwellNonlinear m d c δ := by
  rw [tauDwellNonlinear_def, nonlinearRiccatiRate_def]
  have ha := d.amp_pos; have hK := c.gain_pos; have hM := hessianScaleBound_pos m.hStar
  have hωr := c.omegaR_pos; have hσ := c.sigma_pos; have hβ := c.beta_pos; positivity

/-- Division-free nonlinear averaged dwell-time bound on `[tBar k, tBar k + Δ]` for
`0 ≤ Δ < ω * τ_nl(δ)`. -/
theorem abs_epochError_lt_of_nonlinear_dwell {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv γtildeAv eAv : ℝ → ℝ} {tBar : ℕ → ℝ} {k : ℕ}
    {δ Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ < d.omega * tauDwellNonlinear m d c δ)
    (hcont : ContinuousOn gHatAv (Icc (tBar k) (tBar k + Δ)))
    (hγ_cont : ContinuousOn γtildeAv (Icc (tBar k) (tBar k + Δ)))
    (hsol : IsNonlinearAveragedSolOn m d c gHatAv θtildeAv γtildeAv eAv
      (Ico (tBar k) (tBar k + Δ))) (he : ∀ s ∈ Icc (tBar k) (tBar k + Δ),
      eAv s = epochError tBar (fun r ↦ γtildeAv r + 1 / m.hStar) gHatAv k s)
    (hδ : ∀ s ∈ Icc (tBar k) (tBar k + Δ), |m.hStar * γtildeAv s| ≤ δ)
    (hg₀ : gHatAv (tBar k) ≠ 0) {s : ℝ} (hs : s ∈ Icc (tBar k) (tBar k + Δ)) :
    gHatAv s ≠ 0 ∧ |eAv s| < (c.sigma / c.beta) * |gHatAv s| ∧
      0 < triggerFunction c.sigma c.beta (gHatAv s) (eAv s) := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ (tBar k) ⟨le_rfl, by linarith⟩)
  let b := nonlinearRiccatiRate m d c δ / d.omega
  have ha := d.amp_pos; have hK := c.gain_pos; have hω := d.omega_pos; have hωr := c.omegaR_pos
  have hM := hessianScaleBound_pos m.hStar; have hσ := c.sigma_pos; have hβ := c.beta_pos
  have hrate_pos : 0 < nonlinearRiccatiRate m d c δ := by
    rw [nonlinearRiccatiRate_def]; positivity
  have hb : 0 < b := div_pos hrate_pos hω
  have hb_eq : b * (d.omega * tauDwellNonlinear m d c δ) = c.sigma / (c.sigma + c.beta) := by
    dsimp [b]; rw [tauDwellNonlinear_def]; field_simp [hω.ne', hrate_pos.ne']
  have hbΔ_lt : b * Δ < c.sigma / (c.sigma + c.beta) :=
    (mul_lt_mul_of_pos_left hΔ hb).trans_eq hb_eq
  have hbΔ : b * Δ < 1 := hbΔ_lt.trans (by rw [div_lt_one (by positivity)]; linarith)
  have he_cont : ContinuousOn eAv (Icc (tBar k) (tBar k + Δ)) :=
    ((continuousOn_const (c := (γtildeAv (tBar k) + 1 / m.hStar) * gHatAv (tBar k))).sub
      ((hγ_cont.add (continuousOn_const (c := 1 / m.hStar))).mul hcont)).congr
      fun u hu ↦ by rw [he u hu, epochError_apply]; rfl
  have hα_nn : 0 ≤ d.amp ^ 2 * c.gain / (2 * d.omega) := by positivity
  have hω_nn : 0 ≤ c.omegaR / d.omega := by positivity
  have hM_abs := abs_le_hessianScaleBound m.hStar
  have hM_inv := inv_abs_le_hessianScaleBound m.hStar
  have hM_one := one_le_hessianScaleBound m.hStar
  have hsq1 : 1 + δ ≤ (1 + δ) ^ 2 := by nlinarith
  have hsq2 : 1 ≤ (1 + δ) ^ 2 := by nlinarith
  have hM_sq1 : 1 + δ ≤ hessianScaleBound m.hStar * (1 + δ) ^ 2 := by
    nlinarith [mul_le_mul hM_one hsq1 (by positivity) hM.le]
  have hM_sq2 : |m.hStar| ≤ hessianScaleBound m.hStar * (1 + δ) ^ 2 := by
    nlinarith [mul_le_mul hM_abs hsq2 zero_le_one hM.le]
  have hM_sq3 : |m.hStar|⁻¹ * (1 + δ) ^ 2 ≤ hessianScaleBound m.hStar * (1 + δ) ^ 2 :=
    mul_le_mul_of_nonneg_right hM_inv (sq_nonneg _)
  have hcomp := abs_ratio_le_of_linear_growth_Icc hb hbΔ hcont he_cont
    (fun u hu ↦ hasDerivWithinAt_Ici_of_Ico hu ((isNonlinearAveragedSolOn_iff ..).mp hsol u hu).1)
    (fun u hu ↦ hasDerivWithinAt_Ici_of_Ico hu
      (hasDerivWithinAt_epochError_nonlinear hsol (fun r hr ↦ he r (Ico_subset_Icc_self hr)) hu))
    (by rw [he (tBar k) ⟨le_rfl, by linarith⟩, epochError_self]) (fun u hu ↦ by
      have h1δ : |1 + m.hStar * γtildeAv u| ≤ 1 + δ :=
        (abs_add_le _ _).trans (by rw [abs_one]; linarith [hδ u (Ico_subset_Icc_self hu)])
      rw [show -(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv u -
          (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv u -
          (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * γtildeAv u * gHatAv u =
          -(d.amp ^ 2 * c.gain / (2 * d.omega)) *
            ((1 + m.hStar * γtildeAv u) * gHatAv u + m.hStar * eAv u) by ring,
        abs_mul, abs_neg, abs_of_nonneg hα_nn]
      have h1 : |(1 + m.hStar * γtildeAv u) * gHatAv u + m.hStar * eAv u| ≤
          hessianScaleBound m.hStar * (1 + δ) ^ 2 * (|gHatAv u| + |eAv u|) :=
        (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul]; nlinarith [abs_nonneg (gHatAv u), abs_nonneg (eAv u)])
      have h2 := mul_le_mul_of_nonneg_left h1 hα_nn
      have hx : 0 ≤ (c.omegaR * δ * (1 + δ) * |m.hStar|⁻¹ / d.omega) *
          (|gHatAv u| + |eAv u|) := by positivity
      dsimp [b]; rw [nonlinearRiccatiRate_def, add_div, add_mul]
      have heq : d.amp ^ 2 * c.gain / (2 * d.omega) *
          (hessianScaleBound m.hStar * (1 + δ) ^ 2 * (|gHatAv u| + |eAv u|)) =
          d.amp ^ 2 * c.gain / 2 * hessianScaleBound m.hStar * (1 + δ) ^ 2 / d.omega *
            (|gHatAv u| + |eAv u|) := by ring
      have hfac : |(1 + m.hStar * γtildeAv u) * gHatAv u + m.hStar * eAv u| =
          |1 * gHatAv u + m.hStar * γtildeAv u * gHatAv u + m.hStar * eAv u| := by ring_nf
      have h2' := hfac ▸ h2
      linarith) (fun u hu ↦ by
      have hγ_abs : |γtildeAv u| ≤ δ * |m.hStar|⁻¹ := by
        rw [le_mul_inv_iff₀ (abs_pos.mpr m.hStar_ne), mul_comm, ← abs_mul]
        exact hδ u (Ico_subset_Icc_self hu)
      have h1δ : |1 + m.hStar * γtildeAv u| ≤ 1 + δ :=
        (abs_add_le _ _).trans (by rw [abs_one]; linarith [hδ u (Ico_subset_Icc_self hu)])
      rw [show errorAvgNonlinearDeriv m d c (gHatAv u) (γtildeAv u) (eAv u) =
          (c.omegaR / d.omega) * γtildeAv u * (1 + m.hStar * γtildeAv u) * gHatAv u +
          (d.amp ^ 2 * c.gain / (2 * d.omega)) * (1 + m.hStar * γtildeAv u) *
            (m.hStar⁻¹ * (1 + m.hStar * γtildeAv u) * gHatAv u + eAv u) from by
        simp only [errorAvgNonlinearDeriv_apply]; field_simp [m.hStar_ne, hω.ne']; ring]
      have ht1 : |(c.omegaR / d.omega) * γtildeAv u * (1 + m.hStar * γtildeAv u) * gHatAv u| ≤
          (c.omegaR * δ * (1 + δ) * |m.hStar|⁻¹ / d.omega) * (|gHatAv u| + |eAv u|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hω_nn]
        calc _ = (c.omegaR / d.omega) * (|γtildeAv u| * |1 + m.hStar * γtildeAv u|) *
              |gHatAv u| := by ring
          _ ≤ (c.omegaR / d.omega) * (δ * |m.hStar|⁻¹ * (1 + δ)) * |gHatAv u| := by gcongr
          _ ≤ (c.omegaR * δ * (1 + δ) * |m.hStar|⁻¹ / d.omega) * (|gHatAv u| + |eAv u|) := by
              rw [show (c.omegaR / d.omega) * (δ * |m.hStar|⁻¹ * (1 + δ)) =
                c.omegaR * δ * (1 + δ) * |m.hStar|⁻¹ / d.omega by ring]
              exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _))
                (by positivity)
      have ht2 : |(d.amp ^ 2 * c.gain / (2 * d.omega)) * (1 + m.hStar * γtildeAv u) *
          (m.hStar⁻¹ * (1 + m.hStar * γtildeAv u) * gHatAv u + eAv u)| ≤
          ((d.amp ^ 2 * c.gain / 2) * hessianScaleBound m.hStar * (1 + δ) ^ 2 / d.omega) *
            (|gHatAv u| + |eAv u|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hα_nn]
        have hinner : |m.hStar⁻¹ * (1 + m.hStar * γtildeAv u) * gHatAv u + eAv u| ≤
            |m.hStar|⁻¹ * (1 + δ) * |gHatAv u| + |eAv u| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_inv]; gcongr)
        calc _ ≤ (d.amp ^ 2 * c.gain / (2 * d.omega)) *
              (|m.hStar|⁻¹ * (1 + δ) ^ 2 * |gHatAv u| + (1 + δ) * |eAv u|) :=
              (mul_le_mul (mul_le_mul_of_nonneg_left h1δ hα_nn) hinner (abs_nonneg _)
                (by positivity)).trans_eq (by ring)
          _ ≤ (d.amp ^ 2 * c.gain / (2 * d.omega)) *
              (hessianScaleBound m.hStar * (1 + δ) ^ 2 * (|gHatAv u| + |eAv u|)) :=
              mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (gHatAv u), abs_nonneg (eAv u)])
                hα_nn
          _ = _ := by ring
      refine (abs_add_le _ _).trans ?_
      dsimp [b]; rw [nonlinearRiccatiRate_def, add_div, add_mul]; linarith)
  have hg_ne := hcomp.2 hg₀ s hs
  have hψ_lt : b * (s - tBar k) / (1 - b * (s - tBar k)) < c.sigma / c.beta := by
    have hdens : 0 < 1 - b * (s - tBar k) := by nlinarith [hs.1, hs.2]
    have hlt_frac : b * (s - tBar k) < c.sigma / (c.sigma + c.beta) :=
      (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hb.le).trans_lt hbΔ_lt
    have h1 : b * (s - tBar k) * (c.sigma + c.beta) < c.sigma := by
      rwa [← lt_div_iff₀ (by positivity : 0 < c.sigma + c.beta)]
    have h2 : b * (s - tBar k) * c.beta < c.sigma * (1 - b * (s - tBar k)) := by linarith
    calc b * (s - tBar k) / (1 - b * (s - tBar k))
        = (b * (s - tBar k) * c.beta) / (c.beta * (1 - b * (s - tBar k))) := by
          rw [mul_comm c.beta, mul_div_mul_right _ _ hβ.ne']
      _ < (c.sigma * (1 - b * (s - tBar k))) / (c.beta * (1 - b * (s - tBar k))) :=
          div_lt_div_of_pos_right h2 (mul_pos hβ hdens)
      _ = c.sigma / c.beta := mul_div_mul_right _ _ hdens.ne'
  have he_lt : |eAv s| < (c.sigma / c.beta) * |gHatAv s| :=
    (hcomp.1 s hs).trans_lt (mul_lt_mul_of_pos_right hψ_lt (abs_pos.mpr hg_ne))
  refine ⟨hg_ne, he_lt, ?_⟩
  rw [triggerFunction_apply]
  have : c.beta * |eAv s| < c.sigma * |gHatAv s| := by
    rwa [div_mul_eq_mul_div, lt_div_iff₀ hβ, mul_comm] at he_lt
  linarith

/-- Perturbed quotient dwell-time soundness: whenever `φ t ≤ phiTildeExact m d c (ω * t) + r`
with `r < 1`, `φ t < 1` holds for all `t < tauDwellPerturbed m d c r`. -/
theorem tauDwellPerturbed_sound (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    {φ : ℝ → ℝ} {r t : ℝ} (hr1 : r < 1)
    (hφ : φ t ≤ phiTildeExact m d c (d.omega * t) + r)
    (ht : t < tauDwellPerturbed m d c r) : φ t < 1 := by
  have ha := d.amp_pos; have hK := c.gain_pos; have hω := d.omega_pos
  have hM := hessianScaleBound_pos m.hStar; have hσ := c.sigma_pos; have hβ := c.beta_pos
  let C₀ := (d.amp ^ 2 * c.gain / 2) * hessianScaleBound m.hStar
  have hC₀ : 0 < C₀ := by positivity
  have hden_r : 0 < 1 + c.beta / c.sigma - r := by linarith [div_pos hβ hσ]
  have hC₀t_lt : C₀ * t < (1 - r) / (1 + c.beta / c.sigma - r) :=
    (mul_lt_mul_of_pos_left ht hC₀).trans_eq
      (by dsimp [C₀]; rw [tauDwellPerturbed_def]; field_simp [ha.ne', hK.ne', hM.ne'])
  have hden_pos : 0 < 1 - C₀ * t := by
    have : (1 - r) / (1 + c.beta / c.sigma - r) < 1 := by
      rw [div_lt_one hden_r]; linarith [div_pos hβ hσ]
    linarith
  have hmul_lt : C₀ * t * (1 + c.beta / c.sigma - r) < 1 - r := (lt_div_iff₀ hden_r).mp hC₀t_lt
  have hphi_eq : phiTildeExact m d c (d.omega * t) =
      (c.beta / c.sigma) / (1 - C₀ * t) - c.beta / c.sigma := by
    rw [phiTildeExact_apply]; dsimp [C₀]
    rw [show (d.amp ^ 2 * c.gain / (2 * d.omega)) * hessianScaleBound m.hStar * (d.omega * t) =
      (d.amp ^ 2 * c.gain / 2) * hessianScaleBound m.hStar * t by field_simp [hω.ne']]
  have hlt : (c.beta / c.sigma) / (1 - C₀ * t) < 1 + c.beta / c.sigma - r := by
    rw [div_lt_iff₀ hden_pos]; nlinarith
  linarith [hφ, hphi_eq]

/-! ### 5. Source Discrepancy Witnesses and Benchmark Instantiation -/

/-- Printed candidate Riccati upper bound from `(eq:phi-bart_v2)` (`alcos2025.tex` line 873),
carrying an extraneous `q / p` factor inside the denominator. -/
noncomputable def paperPrintedPhiTilde (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) (tBar : ℝ) : ℝ :=
  Real.sqrt (peterPaulP c.sigma c.beta / peterPaulQ c.sigma) /
    (1 - (d.amp ^ 2 * c.gain / (2 * d.omega)) * hessianScaleBound m.hStar *
      (peterPaulQ c.sigma / peterPaulP c.sigma c.beta) * tBar) -
    Real.sqrt (peterPaulP c.sigma c.beta / peterPaulQ c.sigma)

/-- Definitional equation for `paperPrintedPhiTilde`. -/
theorem paperPrintedPhiTilde_def (m : ExtremumMap) (d : DitherSignal) (c : NewtonController) :
    paperPrintedPhiTilde m d c = fun tBar : ℝ ↦
      Real.sqrt (peterPaulP c.sigma c.beta / peterPaulQ c.sigma) /
        (1 - (d.amp ^ 2 * c.gain / (2 * d.omega)) * hessianScaleBound m.hStar *
          (peterPaulQ c.sigma / peterPaulP c.sigma c.beta) * tBar) -
        Real.sqrt (peterPaulP c.sigma c.beta / peterPaulQ c.sigma) := (rfl)

/-- Pointwise evaluation formula for `paperPrintedPhiTilde`. -/
@[simp, grind =]
theorem paperPrintedPhiTilde_apply (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
    (tBar : ℝ) : paperPrintedPhiTilde m d c tBar =
      Real.sqrt (peterPaulP c.sigma c.beta / peterPaulQ c.sigma) /
        (1 - (d.amp ^ 2 * c.gain / (2 * d.omega)) * hessianScaleBound m.hStar *
          (peterPaulQ c.sigma / peterPaulP c.sigma c.beta) * tBar) -
        Real.sqrt (peterPaulP c.sigma c.beta / peterPaulQ c.sigma) := (rfl)

/-- Printed leading-order dwell-time formula from `(cataflan_novalgina)` (`alcos2025.tex`
line 889), carrying an inverted `β^2 / σ^2` pre-factor instead of `1`. -/
noncomputable def paperPrintedTauStar (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) : ℝ :=
  (2 / (d.amp ^ 2 * c.gain * hessianScaleBound m.hStar)) * (c.beta ^ 2 / c.sigma ^ 2) *
    (1 / (1 + c.beta / c.sigma))

/-- Definitional equation for `paperPrintedTauStar`. -/
theorem paperPrintedTauStar_def (m : ExtremumMap) (d : DitherSignal) (c : NewtonController) :
    paperPrintedTauStar m d c =
      (2 / (d.amp ^ 2 * c.gain * hessianScaleBound m.hStar)) * (c.beta ^ 2 / c.sigma ^ 2) *
        (1 / (1 + c.beta / c.sigma)) := (rfl)

/-- Strict positivity of `tauDwellExact` on the paper's benchmark parameters (`τ_d = 15 / 19`). -/
theorem benchmark_tauDwellExact_pos :
    0 < tauDwellExact benchmarkExtremumMap benchmarkDitherSignal benchmarkNewtonController :=
  tauDwellExact_pos benchmarkExtremumMap benchmarkDitherSignal benchmarkNewtonController

private lemma benchmark_hessianScaleBound_eq : hessianScaleBound (-3 / 20) = 20 / 3 := by
  simp only [hessianScaleBound_apply]; norm_num

/-- Counterexample on benchmark parameters showing `paperPrintedPhiTilde` fails to solve
`(eq:dotTildePhi_v2)` at `tBar = 0` (`9 / 50 ≠ 2 / 9`). -/
theorem paperPrintedPhiTilde_not_solves_dotTildePhi : ¬ HasDerivAt
      (paperPrintedPhiTilde benchmarkExtremumMap benchmarkDitherSignal benchmarkNewtonController)
      ((benchmarkDitherSignal.amp ^ 2 * benchmarkNewtonController.gain /
        (2 * benchmarkDitherSignal.omega)) * hessianScaleBound benchmarkExtremumMap.hStar *
        (benchmarkNewtonController.sigma / benchmarkNewtonController.beta) *
        (benchmarkNewtonController.beta / benchmarkNewtonController.sigma +
          paperPrintedPhiTilde benchmarkExtremumMap benchmarkDitherSignal
            benchmarkNewtonController 0) ^ 2) 0 := by
  let m := benchmarkExtremumMap
  let d := benchmarkDitherSignal; let c := benchmarkNewtonController
  let K₁ := (d.amp ^ 2 * c.gain / (2 * d.omega)) * hessianScaleBound m.hStar *
    (peterPaulQ c.sigma / peterPaulP c.sigma c.beta)
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - K₁ * s) (-K₁) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_mul K₁).const_sub 1 |>.congr_deriv (by simp)
  have hd_actual : HasDerivAt (paperPrintedPhiTilde m d c)
      (Real.sqrt (peterPaulP c.sigma c.beta / peterPaulQ c.sigma) * K₁) 0 :=
    (((hasDerivAt_const (0 : ℝ) (Real.sqrt (peterPaulP c.sigma c.beta / peterPaulQ c.sigma))).div
      hlin (by norm_num)).sub_const _).congr_deriv (by simp [K₁])
  intro hbad
  have heq := hd_actual.unique hbad
  rw [(peterPaul_sqrt_ratio c.sigma_pos c.beta_pos).1] at heq
  have hK₁ : K₁ = 81 / 500 := by
    dsimp [K₁, m, d, c]; simp only [peterPaulQ_apply, peterPaulP_apply]
    rw [benchmark_hessianScaleBound_eq]; norm_num
  have hzero : paperPrintedPhiTilde m d c 0 = 0 := by simp [paperPrintedPhiTilde_apply]
  rw [hzero, hK₁] at heq; dsimp [m, d, c] at heq
  rw [benchmark_hessianScaleBound_eq] at heq; norm_num at heq

/-- Counterexample on benchmark parameters showing `tauDwellExact < paperPrintedTauStar`
(`15 / 19 < 500 / 513`). -/
theorem tauDwellExact_lt_paperPrintedTauStar :
    tauDwellExact benchmarkExtremumMap benchmarkDitherSignal benchmarkNewtonController <
      paperPrintedTauStar
        benchmarkExtremumMap benchmarkDitherSignal benchmarkNewtonController := by
  rw [tauDwellExact_def, paperPrintedTauStar_def]
  simp only [benchmarkExtremumMap_hStar, benchmarkDitherSignal_amp,
    benchmarkNewtonController_gain, benchmarkNewtonController_sigma,
    benchmarkNewtonController_beta]
  rw [benchmark_hessianScaleBound_eq]; norm_num

/-- Unaveraged `t₀ = 0` Zeno crossing witness: since `Ĝ(0) = a * sin(0) * y(0) = 0`, whenever
`θhat` and `Γ` are continuous, `y(0) ≠ 0`, and `|Γ(0)| > σ / β`, the trigger function
`Ξ(Ĝ(t), e_0(t))` is strictly negative on `(0, δ)` for some `δ > 0`, giving
`sInf {t > 0 | Ξ(Ĝ(t), e_0(t)) < 0} = 0`. -/
theorem zero_dwell_time_at_origin_of_grad_zero (m : ExtremumMap) (d : DitherSignal)
    (c : NewtonController) {θhat gamma : ℝ → ℝ} {ts : ℕ → ℝ} (hts0 : ts 0 = 0)
    (hθ : Continuous θhat) (hγ : Continuous gamma)
    (hy0 : plantOutput m (inputFromError m d (θhat 0 - m.thetaStar) 0) ≠ 0)
    (hΓ0 : c.sigma / c.beta < |gamma 0|) :
    let gHat : ℝ → ℝ := fun t ↦
      gradEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t
    gHat 0 = 0 ∧ {t : ℝ | 0 < t ∧
        triggerFunction c.sigma c.beta (gHat t) (epochError ts gamma gHat 0 t) < 0}.Nonempty ∧
      sInf {t : ℝ | 0 < t ∧
        triggerFunction c.sigma c.beta (gHat t) (epochError ts gamma gHat 0 t) < 0} = 0 := by
  dsimp only
  let y : ℝ → ℝ := fun t ↦ plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)
  let gHat : ℝ → ℝ := fun t ↦ gradEstimate d (y t) t
  have hg0 : gHat 0 = 0 := by simp [gHat, gradEstimate_apply]
  have hy_cont : Continuous y := by
    simp only [y, plantOutput_apply, inputFromError_apply]; fun_prop
  have hcont_γ : Continuous (fun t ↦ c.beta * |gamma t| - c.sigma) := by fun_prop
  have hmargin : 0 < c.beta * |gamma 0| - c.sigma := by
    rwa [div_lt_iff₀ c.beta_pos, mul_comm, ← sub_pos] at hΓ0
  obtain ⟨δ₁, hδ₁, hBall₁⟩ := Metric.continuousAt_iff.mp hcont_γ.continuousAt
    ((c.beta * |gamma 0| - c.sigma) / 2) (half_pos hmargin)
  obtain ⟨δ₂, hδ₂, hBall₂⟩ := Metric.continuousAt_iff.mp hy_cont.continuousAt
    (|y 0| / 2) (half_pos (abs_pos.mpr hy0))
  let δ := min δ₁ (min δ₂ (Real.pi / d.omega))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (div_pos Real.pi_pos d.omega_pos))
  have hneg_Ioo : ∀ t ∈ Ioo 0 δ,
      triggerFunction c.sigma c.beta (gHat t) (epochError ts gamma gHat 0 t) < 0 := fun t ht ↦ by
    have hdt : dist t 0 = t := by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    have hγ_t : 0 < c.beta * |gamma t| - c.sigma := by
      have h := hBall₁ (hdt.symm ▸ ht.2.trans_le (min_le_left _ _))
      rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).1]
    have hy_t : y t ≠ 0 := fun hyz ↦ by
      have h := hBall₂ (hdt.symm ▸ ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      rw [Real.dist_eq, hyz, zero_sub, abs_neg] at h; linarith [abs_pos.mpr hy0]
    have hωt_lt : d.omega * t < Real.pi := by
      have ht_pi := ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rwa [lt_div_iff₀ d.omega_pos, mul_comm] at ht_pi
    have hsin : 0 < Real.sin (d.omega * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos d.omega_pos ht.1) hωt_lt
    have hg_ne : gHat t ≠ 0 := by
      simp only [gHat, gradEstimate_apply]
      exact mul_ne_zero (mul_ne_zero d.amp_pos.ne' hsin.ne') hy_t
    have he_eq : epochError ts gamma gHat 0 t = -(gamma t * gHat t) := by
      rw [epochError_apply, hts0, hg0, mul_zero, zero_sub]
    rw [triggerFunction_apply, he_eq, abs_neg, abs_mul, show c.sigma * |gHat t| -
      c.beta * (|gamma t| * |gHat t|) = -(c.beta * |gamma t| - c.sigma) * |gHat t| by ring]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hγ_t) (abs_pos.mpr hg_ne)
  let S := {t : ℝ | 0 < t ∧
    triggerFunction c.sigma c.beta (gHat t) (epochError ts gamma gHat 0 t) < 0}
  have hne : S.Nonempty := ⟨δ / 2, half_pos hδ, hneg_Ioo (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩⟩
  have hbdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.le⟩
  refine ⟨hg0, hne, le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_csInf hne fun _ ht ↦ ht.1.le)⟩
  let r := min (δ / 2) ε
  exact (csInf_le hbdd ⟨lt_min (half_pos hδ) hε, hneg_Ioo r ⟨lt_min (half_pos hδ) hε,
    (min_le_left (δ / 2) ε).trans_lt (half_lt_self hδ)⟩⟩).trans
    (by linarith [min_le_right (δ / 2) ε])

/-- **Carrier-zero Zeno accumulation for zero-deadband static event triggering**: along any
signals `gamma, gHat : ℝ → ℝ` continuous on `[0, ∞)` with `IsStaticEventTriggeredSchedule sigma
beta gHat (epochError ts gamma gHat) ts` (`0 < beta`), if at some epoch `k` we have
`gHat (ts k) ≠ 0`, `ts k < tStar`, `gHat tStar = 0`, and `∀ t ∈ Icc (ts k) tStar, gamma t ≠ 0`,
then every subsequent event instant satisfies `ts m < ts (m + 1) < tStar` (`m ≥ k`), so `ts`
undergoes infinitely many distinct triggers trapped strictly before `tStar`
(`Dynamics.IsZenoSchedule ts`, `Dynamics.zenoTime ts ≤ tStar`, and `(Set.range ts).Infinite`). -/
theorem carrier_zero_zeno_of_staticTrigger {sigma beta tStar : ℝ} {gamma gHat : ℝ → ℝ}
    {ts : ℕ → ℝ} {k : ℕ}
    (hsched : IsStaticEventTriggeredSchedule sigma beta gHat (epochError ts gamma gHat) ts)
    (hβ : 0 < beta) (hγ_cont : ContinuousOn gamma (Ici 0)) (hg_cont : ContinuousOn gHat (Ici 0))
    (hgtk : gHat (ts k) ≠ 0) (htk : ts k < tStar) (hgtStar : gHat tStar = 0)
    (hγ_ne : ∀ t ∈ Icc (ts k) tStar, gamma t ≠ 0) :
    (∀ m ≥ k, ts m < ts (m + 1) ∧ ts (m + 1) < tStar ∧ gHat (ts m) ≠ 0) ∧
      Dynamics.IsZenoSchedule ts ∧ Dynamics.zenoTime ts ≤ tStar ∧ (Set.range ts).Infinite := by
  have htk0 : 0 ≤ ts k := hsched.isEventSchedule.nonneg k
  have htStar_pos : 0 < tStar := htk0.trans_lt htk
  have hstep_aux : ∀ m ≥ k, ts m < tStar → gHat (ts m) ≠ 0 →
      ts m < ts (m + 1) ∧ ts (m + 1) < tStar ∧ gHat (ts (m + 1)) ≠ 0 := by
    intro m hm hmt hgm
    have htsm_ge : ts k ≤ ts m := hsched.monotone hm
    have htsm0 : 0 ≤ ts m := htk0.trans htsm_ge
    have hγm : gamma (ts m) ≠ 0 := hγ_ne (ts m) ⟨htsm_ge, hmt.le⟩
    let φ : ℝ → ℝ := fun t ↦ triggerFunction sigma beta (gHat t) (epochError ts gamma gHat m t)
    have hφ_cont : ContinuousOn φ (Ici 0) :=
      (continuousOn_const.mul hg_cont.abs).sub
        (continuousOn_const.mul (continuousOn_const.sub (hγ_cont.mul hg_cont)).abs)
    have hφ_tStar : φ tStar < 0 := by
      simp only [φ, triggerFunction_apply, epochError_apply, hgtStar, abs_zero, mul_zero,
        zero_sub, sub_zero]
      exact neg_lt_zero.mpr (mul_pos hβ (abs_pos.mpr (mul_ne_zero hγm hgm)))
    let S := {t : ℝ | ts m < t ∧ φ t < 0}
    have hne : S.Nonempty := ⟨tStar, hmt, hφ_tStar⟩
    obtain ⟨hlt_succ, heq_succ⟩ := hsched.step_of_nonempty hne
    have hφ_at : ContinuousAt φ tStar :=
      (hφ_cont tStar htStar_pos.le).continuousAt (Ici_mem_nhds htStar_pos)
    obtain ⟨δ, hδ, hBall⟩ := Metric.continuousAt_iff.mp hφ_at (-φ tStar / 2)
      (half_pos (neg_pos.mpr hφ_tStar))
    let r := max ((ts m + tStar) / 2) (tStar - δ / 2)
    have hr_gt : ts m < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hr_lt : r < tStar := max_lt (by linarith) (by linarith)
    have hr_neg : φ r < 0 := by
      have hdist : dist r tStar < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)]
        linarith [le_max_right ((ts m + tStar) / 2) (tStar - δ / 2)]
      have hb := hBall hdist
      rw [Real.dist_eq] at hb
      linarith [(abs_lt.mp hb).2]
    have hbd : BddBelow S := ⟨ts m, fun _ ht ↦ ht.1.le⟩
    have hrmem : r ∈ S := ⟨hr_gt, hr_neg⟩
    have hsucc_lt : ts (m + 1) < tStar := by
      rw [heq_succ]
      exact (csInf_le hbd hrmem).trans_lt hr_lt
    have hφ_succ_nn : 0 ≤ φ (ts (m + 1)) := by
      have hne_bot : (𝓝[Ico (ts m) (ts (m + 1))] (ts (m + 1))).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hlt_succ]; infer_instance
      have hcw : ContinuousWithinAt φ (Ico (ts m) (ts (m + 1))) (ts (m + 1)) :=
        (hφ_cont (ts (m + 1)) (htsm0.trans hlt_succ.le)).mono fun s hs ↦ htsm0.trans hs.1
      exact ge_of_tendsto hcw (eventually_nhdsWithin_of_forall fun s hs ↦
        hsched.trigger_nonneg_on_Ico m hs)
    have hg_succ : gHat (ts (m + 1)) ≠ 0 := fun hzero ↦ by
      simp only [φ, triggerFunction_apply, epochError_apply, hzero, abs_zero, mul_zero,
        zero_sub, sub_zero] at hφ_succ_nn
      linarith [mul_pos hβ (abs_pos.mpr (mul_ne_zero hγm hgm))]
    exact ⟨hlt_succ, hsucc_lt, hg_succ⟩
  have hind : ∀ j : ℕ, ts (k + j) < tStar ∧ gHat (ts (k + j)) ≠ 0 := fun j ↦ by
    induction j with
    | zero => simpa using And.intro htk hgtk
    | succ j ih =>
      obtain ⟨_, hlt_tStar, hg_next⟩ := hstep_aux (k + j) (Nat.le_add_right k j) ih.1 ih.2
      simpa [Nat.add_assoc] using And.intro hlt_tStar hg_next
  have hmain : ∀ m ≥ k, ts m < ts (m + 1) ∧ ts (m + 1) < tStar ∧ gHat (ts m) ≠ 0 := by
    intro m hm
    obtain ⟨h1, h2, _⟩ := hstep_aux m hm
      (by simpa [Nat.add_sub_of_le hm] using (hind (m - k)).1)
      (by simpa [Nat.add_sub_of_le hm] using (hind (m - k)).2)
    exact ⟨h1, h2, by simpa [Nat.add_sub_of_le hm] using (hind (m - k)).2⟩
  have hle_all : ∀ j : ℕ, ts j ≤ tStar := fun j ↦ by
    rcases le_or_gt k j with hge | hlt
    · exact (hmain j hge).1.le.trans (hmain j hge).2.1.le
    · exact (hsched.monotone hlt.le).trans htk.le
  have hzeno : Dynamics.IsZenoSchedule ts :=
    ⟨hsched.isEventSchedule, tStar, by rintro _ ⟨j, rfl⟩; exact hle_all j⟩
  have hstrict_tail : StrictMono (fun j : ℕ ↦ ts (k + j)) :=
    strictMono_nat_of_lt_succ fun j ↦ by
      simpa [Nat.add_assoc] using (hmain (k + j) (Nat.le_add_right k j)).1
  have hinf : (Set.range ts).Infinite :=
    (Set.infinite_range_of_injective hstrict_tail.injective).mono
      (by rintro _ ⟨j, rfl⟩; exact ⟨k + j, rfl⟩)
  exact ⟨hmain, hzeno, hzeno.zenoTime_le_iff.mpr hle_all, hinf⟩

/-- **Closed-loop carrier-zero Zeno accumulation** (`alcos2025.tex` lines 876–891 counterexample):
along any zero-deadband closed-loop trajectory `IsClosedLoopSETNewtonESSol m d c θhat gamma ts`,
whenever `gHat (ts k) ≠ 0`, `ts k < (n : ℝ) * π / ω` (`n : ℕ`), and `gamma` is nonvanishing on
`[ts k, (n : ℝ) * π / ω]`, the carrier zero `sin (ω * (n * π / ω)) = sin (n * π) = 0` forces
`gHat ((n : ℝ) * π / ω) = 0`, trapping `ts` into Zeno accumulation before `(n : ℝ) * π / ω`. -/
theorem closedLoop_carrier_zero_zeno {m : ExtremumMap} {d : DitherSignal} {c : NewtonController}
    {θhat gamma : ℝ → ℝ} {ts : ℕ → ℝ} {k n : ℕ}
    (hsol : IsClosedLoopSETNewtonESSol m d c θhat gamma ts)
    (hgtk : gradEstimate d (plantOutput m (inputFromError m d (θhat (ts k) - m.thetaStar) (ts k)))
      (ts k) ≠ 0)
    (htk : ts k < (n : ℝ) * Real.pi / d.omega)
    (hγ_ne : ∀ t ∈ Icc (ts k) ((n : ℝ) * Real.pi / d.omega), gamma t ≠ 0) :
    Dynamics.IsZenoSchedule ts ∧
      Dynamics.zenoTime ts ≤ (n : ℝ) * Real.pi / d.omega ∧
      (Set.range ts).Infinite := by
  let gHat : ℝ → ℝ := fun t ↦
    gradEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t
  have hg_cont : ContinuousOn gHat (Ici 0) := hsol.continuousOn_gradEstimate
  have hgtStar : gHat ((n : ℝ) * Real.pi / d.omega) = 0 := by
    simp only [gHat, gradEstimate_apply]
    rw [show d.omega * ((n : ℝ) * Real.pi / d.omega) = (n : ℝ) * Real.pi by
      field_simp [d.omega_pos.ne'], Real.sin_nat_mul_pi, mul_zero, zero_mul]
  obtain ⟨_, hzeno, hle, hinf⟩ := carrier_zero_zeno_of_staticTrigger
    hsol.isStaticEventTriggeredSchedule c.beta_pos hsol.continuousOn_gamma hg_cont hgtk htk
    hgtStar hγ_ne
  exact ⟨hzeno, hle, hinf⟩

end Papers.arxiv_2502_00930
