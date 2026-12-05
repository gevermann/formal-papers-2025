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

public import Papers.arxiv_2502_00930.TheoremMain

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Theorem 1 Statement-Discrepancy Counterexamples

Establishes compiling counterexamples on canonical closed-loop carriers in
`namespace Papers.arxiv_2502_00930` for three mathematical discrepancies in Section 5 and
Appendix A of `arXiv:2502.00930v1`:

1. **Zero-deadband (`ν = 0`) startup incompatibility** (`zero_deadband_origin_gamma_bound`,
   `zero_deadband_setNewtonES_impossibility`): because `Ĝ(0) = a * sin(0) * y(0) = 0`, any
   zero-deadband trajectory `IsClosedLoopSETNewtonESSol` with `y(0) ≠ 0` must satisfy
   `|Γ(0)| ≤ σ / β`, which forces `R < 4 * theorem1WindowResidual m d c R δ M_e (L * M_e)` whenever
   `Γ(0)` starts within `R / 2` of `1 / H^*` (`R * |H^*| ≤ δ < 1`). This motivates the positive
   practical deadband `0 < ν` (`IsPracticalClosedLoopSETNewtonESSol`) proved in `TheoremMain.lean`.
2. **Unit output transient prefactor vs. linear-in-`a` cross-term**
   (`thm1_unit_output_prefactor_fails`): squaring `(eq:theta_3_event_siso)` produces a cross-term
   `|H^*| * a * exp(-r * t) * |θtilde(0)| * |sin(ω * t)|` scaling as `Ω(a)`, falsifying the printed
   unit prefactor `exp(-r * t) * |y(0) - Q^*| + O(a^2 + 1 / ω^2)` in `(eq:normY_thm1_siso)`.
3. **Nonzero-`Q^*` sampling-error drift under large `σ`** (`nonzero_qStar_error_drift_witness`): at
   `θtilde = 0` on `benchmarkExtremumMap` (`Q^* = 7 ≠ 0`), `Ĝ_0(t)` has `O(a * |Q^*|)` amplitude,
   so an admissible static-trigger error `e_adv(t) = -(σ / β) * |Ĝ_0(t)|` produces a nonzero
   `O(σ / β)` single-period parameter drift.
-/

public section

open MeasureTheory Set
open scoped Real intervalIntegral

namespace Papers.arxiv_2502_00930

/-- Along any zero-deadband closed-loop trajectory `IsClosedLoopSETNewtonESSol` (`ν = 0`), if the
initial plant output is nonzero (`y(0) ≠ 0`), then `|Γ(0)| ≤ σ / β` (otherwise the vanishing
initial carrier `Ĝ(0) = 0` causes an immediate infimum trigger at `t = 0`, contradicting
`0 = ts 0 < ts 1 = sInf S_0 = 0`). -/
theorem zero_deadband_origin_gamma_bound {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {θhat gamma : ℝ → ℝ} {ts : ℕ → ℝ}
    (hsol : IsClosedLoopSETNewtonESSol m d c θhat gamma ts)
    (hy0 : plantOutput m (inputFromError m d (θhat 0 - m.thetaStar) 0) ≠ 0) :
    |gamma 0| ≤ c.sigma / c.beta := by
  by_contra hgt
  replace hgt : c.sigma / c.beta < |gamma 0| := not_le.mp hgt
  let θ_ext : ℝ → ℝ := fun t ↦ θhat (max t 0)
  let γ_ext : ℝ → ℝ := fun t ↦ gamma (max t 0)
  have hθ_cont : Continuous θ_ext :=
    hsol.continuousOn_thetaHat.comp_continuous (continuous_id.max continuous_const)
      fun t ↦ le_max_right t 0
  have hγ_cont : Continuous γ_ext :=
    hsol.continuousOn_gamma.comp_continuous (continuous_id.max continuous_const)
      fun t ↦ le_max_right t 0
  have hsched := hsol.isStaticEventTriggeredSchedule
  have hts0 : ts 0 = 0 := hsched.zero_eq
  obtain ⟨_, hne_ext, hinf_ext⟩ := zero_dwell_time_at_origin_of_grad_zero m d c hts0 hθ_cont
    hγ_cont (by simpa [θ_ext] using hy0) (by simpa [γ_ext] using hgt)
  let gHat : ℝ → ℝ := fun t ↦
    gradEstimate d (plantOutput m (inputFromError m d (θhat t - m.thetaStar) t)) t
  let gHat_ext : ℝ → ℝ := fun t ↦
    gradEstimate d (plantOutput m (inputFromError m d (θ_ext t - m.thetaStar) t)) t
  have hS_eq : {t : ℝ | 0 < t ∧
        triggerFunction c.sigma c.beta (gHat_ext t) (epochError ts γ_ext gHat_ext 0 t) < 0} =
      {t : ℝ | ts 0 < t ∧
        triggerFunction c.sigma c.beta (gHat t) (epochError ts gamma gHat 0 t) < 0} := by
    ext t
    simp only [Set.mem_ofPred_eq, hts0]
    refine and_congr_right fun ht ↦ ?_
    have hmax : max t 0 = t := max_eq_left ht.le
    simp only [epochError_apply, hts0, θ_ext, γ_ext, gHat, gHat_ext, hmax, max_self]
  rw [hS_eq] at hne_ext hinf_ext
  obtain ⟨hlt_ts1, heq_ts1⟩ := hsched.step_of_nonempty hne_ext
  linarith

/-- **Zero-deadband (`ν = 0`) startup vs. small-gain incompatibility**: for any `0 < R`, `δ < 1`
with `R * |H^*| ≤ δ` and any zero-deadband trajectory `IsClosedLoopSETNewtonESSol` satisfying
`y(0) ≠ 0` and starting within `R / 2` of `(0, 1 / H^*)`, `|Γ(0)| ≤ σ / β` forces
`1 / (2 * |H^*|) < σ / β`, which in turn forces
`R < 4 * theorem1WindowResidual m d c R δ M_e (L * M_e)` (`M_e = samplingBallErrorBound m d c R`).
Hence positive deadband `0 < ν` (`IsPracticalClosedLoopSETNewtonESSol`) is necessary to achieve
small sampling-error gain near `(0, 1 / H^*)` when `y(0) ≠ 0`. -/
theorem zero_deadband_setNewtonES_impossibility {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {R δ : ℝ} {θhat gamma : ℝ → ℝ} {ts : ℕ → ℝ}
    (hR : 0 < R) (hδ1 : δ < 1) (hRh : R * |m.hStar| ≤ δ)
    (hsol : IsClosedLoopSETNewtonESSol m d c θhat gamma ts)
    (hy0 : plantOutput m (inputFromError m d (θhat 0 - m.thetaStar) 0) ≠ 0)
    (hx₀ : ‖reducedFastState (θhat 0 - m.thetaStar) (gamma 0) -
        reducedFastState 0 (1 / m.hStar)‖ ≤ R / 2) :
    let L := Real.log 2 / theorem1DecayRate d c δ
    let M_e := samplingBallErrorBound m d c R
    R < 4 * theorem1WindowResidual m d c R δ M_e (L * M_e) := by
  intro L M_e
  have hH_pos : 0 < |m.hStar| := abs_pos.mpr m.hStar_ne
  have hδ_nn : 0 ≤ δ := (mul_nonneg hR.le hH_pos.le).trans hRh
  have hγ0_le : |gamma 0| ≤ c.sigma / c.beta := zero_deadband_origin_gamma_bound hsol hy0
  have hγ_dist : |gamma 0 - 1 / m.hStar| ≤ R / 2 := by
    have h1 := PiLp.norm_apply_le
      (reducedFastState (θhat 0 - m.thetaStar) (gamma 0) - reducedFastState 0 (1 / m.hStar)) 1
    simpa only [PiLp.sub_apply, reducedFastState_one, Real.norm_eq_abs] using h1.trans hx₀
  have hinv_le : 1 / |m.hStar| ≤ |gamma 0| + R / 2 := by
    have htri := abs_sub_le (1 / m.hStar) (gamma 0) 0
    rw [sub_zero (1 / m.hStar), sub_zero (gamma 0), abs_sub_comm, abs_one_div] at htri
    linarith
  have hR_lt_inv : R < 1 / |m.hStar| := (lt_div_iff₀ hH_pos).mpr (hRh.trans_lt hδ1)
  have hratio_gt : 1 / (2 * |m.hStar|) < c.sigma / c.beta := by
    have hhalf : 1 / |m.hStar| - R / 2 > 1 / (2 * |m.hStar|) := by
      have : 1 / |m.hStar| = 2 * (1 / (2 * |m.hStar|)) := by field_simp [hH_pos.ne']
      linarith
    linarith
  have hMe_gt : R * d.amp ^ 2 < M_e := by
    have hsq : 4 * R * d.amp ≤ (max R 0 + d.amp) ^ 2 := by
      rw [max_eq_left hR.le]
      nlinarith [sq_nonneg (R - d.amp)]
    have hG_ge : 2 * |m.hStar| * R * d.amp ^ 2 ≤
        d.amp * (|m.qStar| + (|m.hStar| / 2) * (max R 0 + d.amp) ^ 2) := by
      have h1 : (|m.hStar| / 2) * (4 * R * d.amp) ≤
          |m.qStar| + (|m.hStar| / 2) * (max R 0 + d.amp) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hsq
          (div_nonneg hH_pos.le (by norm_num : (0 : ℝ) ≤ 2))
        linarith [abs_nonneg m.qStar]
      exact (mul_le_mul_of_nonneg_left h1 d.amp_pos.le).trans_eq' (by ring)
    have hpos_lhs : 0 < 2 * |m.hStar| * R * d.amp ^ 2 := by
      have := d.amp_pos; positivity
    calc R * d.amp ^ 2
        = (1 / (2 * |m.hStar|)) * (2 * |m.hStar| * R * d.amp ^ 2) := by
            field_simp [hH_pos.ne']
      _ < (c.sigma / c.beta) * (2 * |m.hStar| * R * d.amp ^ 2) :=
            mul_lt_mul_of_pos_right hratio_gt hpos_lhs
      _ ≤ M_e := by
            dsimp only [M_e]
            rw [samplingBallErrorBound_apply]
            exact mul_le_mul_of_nonneg_left hG_ge (div_pos c.sigma_pos c.beta_pos).le
  have hlog2_gt : (1 / 4 : ℝ) < Real.log 2 := by
    have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 4 : ℝ))
      linarith
    rw [Real.exp_neg] at h1
    have hexp_pos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
    have h2 : (3 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 hexp_pos.le
      rwa [inv_mul_cancel₀ hexp_pos.ne'] at this
    have h3 : Real.exp (1 / 4 : ℝ) < Real.exp (Real.log 2) := by
      rw [Real.exp_log zero_lt_two]
      linarith
    exact Real.exp_lt_exp.mp h3
  have hlam_pos : 0 < theorem1DecayRate d c δ := theorem1DecayRate_pos d c hδ1
  have hlam_le : theorem1DecayRate d c δ ≤ d.amp ^ 2 * c.gain / 2 := by
    have h1 : theorem1DecayRate d c δ ≤ (1 - δ) * d.amp ^ 2 * c.gain / 2 := by
      rw [theorem1DecayRate_apply]; exact min_le_left _ _
    have h2 : (1 - δ) * d.amp ^ 2 * c.gain / 2 ≤ 1 * d.amp ^ 2 * c.gain / 2 := by
      have := d.amp_pos.le; have := c.gain_pos.le
      gcongr; linarith
    linarith
  have hL_ge : 2 * Real.log 2 / (d.amp ^ 2 * c.gain) ≤ L := by
    dsimp only [L]
    rw [show 2 * Real.log 2 / (d.amp ^ 2 * c.gain) = Real.log 2 / (d.amp ^ 2 * c.gain / 2) by
      field_simp [d.amp_pos.ne', c.gain_pos.ne']]
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le hlam_pos hlam_le
  have hL_pos : 0 < L := div_pos (Real.log_pos (by norm_num)) hlam_pos
  have hMe_pos : 0 < M_e := (mul_pos hR (pow_pos d.amp_pos 2)).trans hMe_gt
  have hexp_ge1 : 1 ≤ Real.exp (reducedLipZ m d c R * L) :=
    Real.one_le_exp (mul_nonneg (reducedLipZ_nonneg m d c R) hL_pos.le)
  have hCe_nn : 0 ≤ theorem1ErrorWindowConst m d c R δ M_e / d.omega :=
    div_nonneg (theorem1ErrorWindowConst_nonneg m d c R hδ1 hMe_pos.le) d.omega_pos.le
  rw [theorem1WindowResidual_apply]
  have hprod_ge : 4 * c.gain * (L * M_e) ≤
      4 * (c.gain * (L * M_e) * Real.exp (reducedLipZ m d c R * L) +
        theorem1ErrorWindowConst m d c R δ M_e / d.omega) := by
    have hcL_pos : 0 < c.gain * (L * M_e) := mul_pos c.gain_pos (mul_pos hL_pos hMe_pos)
    have hmul1 : c.gain * (L * M_e) * 1 ≤
        c.gain * (L * M_e) * Real.exp (reducedLipZ m d c R * L) :=
      mul_le_mul_of_nonneg_left hexp_ge1 hcL_pos.le
    linarith
  have hchain : 8 * Real.log 2 * R < 4 * c.gain * (L * M_e) := by
    have ha_ne := d.amp_pos.ne'; have hc_ne := c.gain_pos.ne'
    calc 8 * Real.log 2 * R
        = 4 * c.gain * ((2 * Real.log 2 / (d.amp ^ 2 * c.gain)) * (R * d.amp ^ 2)) := by
            field_simp [ha_ne, hc_ne]; ring
      _ < 4 * c.gain * (L * M_e) := by
            refine mul_lt_mul_of_pos_left ?_ (mul_pos (by norm_num) c.gain_pos)
            exact mul_lt_mul' hL_ge hMe_gt (by positivity) hL_pos
  nlinarith

/-- **Counterexample to the unit output transient prefactor with `O(a^2 + 1 / ω^2)` residual**:
on `benchmarkExtremumMap` (`H^* = -0.15`, `θ^* = 5`, `Q^* = 7`) and `benchmarkNewtonController`
(`K = 18`, `σ = 0.9`), for *every* candidate big-O constant `C ≥ 0`, there exist `a ∈ (0, 1)` and
`ω > 0` such that along the exact exponentially decaying estimation-error trajectory
`θtilde(t) = 3 * exp (-((1 - σ) * a^2 * K / 2) * t)` (satisfying `θ(0) - θ^* = θtilde(0)`), at
`t = π / (2 * ω) > 0` the plant output error strictly violates
`|y(t) - Q^*| ≤ exp (-((1 - σ) * a^2 * K / 2) * t) * |y(0) - Q^*| + C * (a^2 + 1 / ω^2)` because
the omitted cross-term `|H^*| * a * |θtilde(t)|` scales linearly in `a` (`Ω(a)`). -/
theorem thm1_unit_output_prefactor_fails (C : ℝ) (hC : 0 ≤ C) :
    let m := benchmarkExtremumMap
    let c := benchmarkNewtonController
    ∃ (d : DitherSignal) (t : ℝ),
      d.amp < 1 ∧ 0 < t ∧
      let r := (1 - c.sigma) * d.amp ^ 2 * c.gain / 2
      let θtilde : ℝ → ℝ := fun s ↦ 3 * Real.exp (-r * s)
      Real.exp (-r * t) * |plantOutput m (inputFromError m d (θtilde 0) 0) - m.qStar| +
        C * (d.amp ^ 2 + 1 / d.omega ^ 2) <
        |plantOutput m (inputFromError m d (θtilde t) t) - m.qStar| := by
  intro m c
  let a := min (1 / 2 : ℝ) (1 / (10 * (C + 1)))
  have ha_pos : 0 < a := lt_min (by norm_num) (by positivity)
  have ha_half : a ≤ 1 / 2 := min_le_left _ _
  have ha_C : a ≤ 1 / (10 * (C + 1)) := min_le_right _ _
  let ω := max (1 / a) (100 * Real.pi)
  have hω_pos : 0 < ω := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let d : DitherSignal := ⟨a, ω, ha_pos, hω_pos⟩
  let t := Real.pi / (2 * ω)
  have ht_pos : 0 < t := div_pos Real.pi_pos (by positivity)
  refine ⟨d, t, ha_half.trans_lt (by norm_num), ht_pos, ?_⟩
  let r := (1 - c.sigma) * d.amp ^ 2 * c.gain / 2
  have hr_eq : r = (9 / 10 : ℝ) * a ^ 2 := by
    change (1 - benchmarkNewtonController.sigma) * a ^ 2 * benchmarkNewtonController.gain / 2 =
      (9 / 10 : ℝ) * a ^ 2
    rw [benchmarkNewtonController_sigma, benchmarkNewtonController_gain]
    ring
  have ht_le : t ≤ 1 / 200 := by
    dsimp [t]
    rw [div_le_iff₀ (by positivity)]
    have hω_pi : 100 * Real.pi ≤ ω := le_max_right _ _
    linarith
  have hrt_nn : 0 ≤ r * t := by rw [hr_eq]; positivity
  have hrt_le : r * t ≤ (9 / 2000 : ℝ) * a ^ 2 := by
    rw [hr_eq]
    nlinarith [sq_nonneg a]
  set E := Real.exp (-r * t)
  have hE_le1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hE_ge : 1 - r * t ≤ E := by
    have h := Real.add_one_le_exp (-r * t)
    linarith
  have hE_half : 1 / 2 ≤ E := by
    have ha2 : a ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  have hE_sq_sub : -(9 / 2000 : ℝ) * a ^ 2 ≤ E ^ 2 - E := by
    have h1 : E * (E - 1) ≥ 1 * (E - 1) := by nlinarith [Real.exp_pos (-r * t)]
    nlinarith
  have hy0 : |plantOutput m (inputFromError m d (3 * Real.exp (-r * 0)) 0) - m.qStar| =
      27 / 40 := by
    simp [m, d, plantOutput_apply, inputFromError_apply, benchmarkExtremumMap_hStar]
    norm_num
  have hsin_t : Real.sin (d.omega * t) = 1 := by
    dsimp [d, t]
    rw [show ω * (Real.pi / (2 * ω)) = Real.pi / 2 by field_simp [hω_pos.ne'], Real.sin_pi_div_two]
  have hyt : |plantOutput m (inputFromError m d (3 * E) t) - m.qStar| =
      (27 / 40 : ℝ) * E ^ 2 + (9 / 20 : ℝ) * E * a + (3 / 40 : ℝ) * a ^ 2 := by
    rw [plantOutput_apply, inputFromError_apply, add_sub_cancel_right, add_sub_cancel_left,
      hsin_t, mul_one, show d.amp = a from rfl, show m.hStar = -3 / 20 from rfl,
      show (-3 / 20 : ℝ) / 2 * (3 * E + a) ^ 2 = -((3 / 40 : ℝ) * (3 * E + a) ^ 2) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
    ring
  have hinv_ω : 1 / d.omega ^ 2 ≤ a ^ 2 := by
    have h1 : 1 / a ≤ ω := le_max_left _ _
    have h2 : 1 / ω ≤ a := (div_le_iff₀ hω_pos).mpr
      ((div_le_iff₀ ha_pos).mp h1 |>.trans_eq (mul_comm ω a))
    simpa only [one_div_pow] using pow_le_pow_left₀ (by positivity) h2 2
  have hCa_lt : 2 * C * a ^ 2 < (9 / 40 : ℝ) * a := by
    have h1 : a * (10 * (C + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp ha_C
    have h2 : 2 * C * a < 9 / 40 := by nlinarith
    exact (mul_lt_mul_of_pos_right h2 ha_pos).trans_eq' (by ring)
  dsimp only
  change E * |plantOutput m (inputFromError m d (3 * Real.exp (-r * 0)) 0) - m.qStar| +
      C * (a ^ 2 + 1 / d.omega ^ 2) <
      |plantOutput m (inputFromError m d (3 * E) t) - m.qStar|
  rw [hy0, hyt]
  nlinarith

/-- **Nonzero-`Q^*` adversarial sampling-error drift witness**: on `benchmarkExtremumMap`
(`Q^* = 7 ≠ 0`, `H^* = -0.15`), `benchmarkDitherSignal` (`a = 0.1`, `ω = 3`), and
`benchmarkNewtonController` (`K = 18`, `σ = 0.9`, `β = 1`), the worst-case error signal
`e_adv(t) = -(σ / β) * |Ĝ_0(t)|` at parameter equilibrium `θtilde = 0` satisfies the static
event-triggering inequality `0 ≤ Ξ(Ĝ_0(t), e_adv(t))` for *all* `t ∈ ℝ`, yet has strictly positive
single-period integral (`2 < ∫_0^{2π} |Ĝ_0(tBar / ω)| dtBar`) and induces a strictly positive
single-period averaged parameter drift (`5 < (2π)⁻¹ * ∫_0^{2π} (-K * e_adv(tBar / ω)) dtBar`). -/
theorem nonzero_qStar_error_drift_witness :
    let m := benchmarkExtremumMap
    let d := benchmarkDitherSignal
    let c := benchmarkNewtonController
    let gHat₀ : ℝ → ℝ := fun t ↦ gradEstimate d (plantOutput m (inputFromError m d 0 t)) t
    let e_adv : ℝ → ℝ := fun t ↦ -(c.sigma / c.beta) * |gHat₀ t|
    (∀ t : ℝ, 0 ≤ triggerFunction c.sigma c.beta (gHat₀ t) (e_adv t)) ∧
    2 < ∫ tBar in (0 : ℝ)..(2 * Real.pi), |gHat₀ (tBar / d.omega)| ∧
    5 < (2 * Real.pi)⁻¹ * ∫ tBar in (0 : ℝ)..(2 * Real.pi), (-c.gain * e_adv (tBar / d.omega)) := by
  intro m d c gHat₀ e_adv
  have htrig : ∀ t : ℝ, 0 ≤ triggerFunction c.sigma c.beta (gHat₀ t) (e_adv t) := fun t ↦ by
    rw [triggerFunction_apply, show e_adv t = -(c.sigma / c.beta) * |gHat₀ t| from rfl,
      abs_mul, abs_neg, abs_abs, abs_of_pos (div_pos c.sigma_pos c.beta_pos)]
    have hmul : c.beta * (c.sigma / c.beta * |gHat₀ t|) = c.sigma * |gHat₀ t| := by
      field_simp [c.beta_pos.ne']
    linarith
  have hg_cont : Continuous (fun tBar ↦ |gHat₀ (tBar / d.omega)|) := by
    simp only [gHat₀, gradEstimate_apply, plantOutput_apply, inputFromError_apply]
    fun_prop
  have hpt_ge : ∀ tBar : ℝ, (3 / 5 : ℝ) * |Real.sin tBar| ≤ |gHat₀ (tBar / d.omega)| :=
    fun tBar ↦ by
      rw [show gHat₀ (tBar / d.omega) = d.amp * Real.sin (d.omega * (tBar / d.omega)) *
          (m.qStar + m.hStar / 2 *
            (0 + d.amp * Real.sin (d.omega * (tBar / d.omega)) + m.thetaStar - m.thetaStar) ^ 2)
        from rfl, zero_add, add_sub_cancel_right, mul_div_cancel₀ tBar d.omega_pos.ne']
      simp only [m, d, benchmarkDitherSignal_amp, benchmarkExtremumMap_qStar,
        benchmarkExtremumMap_hStar]
      have hsin2 : Real.sin tBar ^ 2 ≤ 1 := Real.sin_sq_le_one tBar
      have hy_ge : (6 : ℝ) ≤ 7 + -3 / 20 / 2 * (1 / 10 * Real.sin tBar) ^ 2 := by
        rw [mul_pow]; nlinarith
      have habs_y : |7 + -3 / 20 / 2 * (1 / 10 * Real.sin tBar) ^ 2| =
          7 + -3 / 20 / 2 * (1 / 10 * Real.sin tBar) ^ 2 := abs_of_nonneg (by linarith)
      rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10), habs_y]
      nlinarith [abs_nonneg (Real.sin tBar)]
  have hint_sin_2pi : ∫ tBar in (0 : ℝ)..(2 * Real.pi), |Real.sin tBar| = 4 := by
    have h1 : IntervalIntegrable (fun u ↦ |Real.sin u|) volume 0 Real.pi :=
      (continuous_abs.comp Real.continuous_sin).intervalIntegrable 0 Real.pi
    have h2 : IntervalIntegrable (fun u ↦ |Real.sin u|) volume Real.pi (2 * Real.pi) :=
      (continuous_abs.comp Real.continuous_sin).intervalIntegrable Real.pi (2 * Real.pi)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hi1 : ∫ u in (0 : ℝ)..Real.pi, |Real.sin u| = 2 := by
      rw [intervalIntegral.integral_congr (g := Real.sin) fun u hu ↦ by
        rw [Set.uIcc_of_le Real.pi_pos.le] at hu
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)]
      rw [integral_sin, Real.cos_zero, Real.cos_pi]; norm_num
    have hi2 : ∫ u in Real.pi..(2 * Real.pi), |Real.sin u| = 2 := by
      have hcomp := intervalIntegral.integral_comp_add_left (fun u ↦ |Real.sin u|) Real.pi
        (a := 0) (b := Real.pi)
      rw [add_zero, show Real.pi + Real.pi = 2 * Real.pi by ring] at hcomp
      rw [← hcomp, intervalIntegral.integral_congr (g := Real.sin) fun u hu ↦ by
        rw [Set.uIcc_of_le Real.pi_pos.le] at hu
        rw [add_comm, Real.sin_add_pi, abs_neg]
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)]
      rw [integral_sin, Real.cos_zero, Real.cos_pi]; norm_num
    linarith
  have hint_gt2 : 2 < ∫ tBar in (0 : ℝ)..(2 * Real.pi), |gHat₀ (tBar / d.omega)| := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
      ((Real.continuous_sin.abs.const_mul (3 / 5 : ℝ)).intervalIntegrable 0 (2 * Real.pi))
      (hg_cont.intervalIntegrable 0 (2 * Real.pi)) fun tBar _ ↦ hpt_ge tBar
    rw [intervalIntegral.integral_const_mul, hint_sin_2pi] at hmono
    linarith
  refine ⟨htrig, hint_gt2, ?_⟩
  have heq : (fun tBar ↦ -c.gain * e_adv (tBar / d.omega)) =
      fun tBar ↦ (81 / 5 : ℝ) * |gHat₀ (tBar / d.omega)| := by
    ext tBar
    change -benchmarkNewtonController.gain *
        (-(benchmarkNewtonController.sigma / benchmarkNewtonController.beta) *
          |gHat₀ (tBar / d.omega)|) =
      (81 / 5 : ℝ) * |gHat₀ (tBar / d.omega)|
    rw [benchmarkNewtonController_gain, benchmarkNewtonController_sigma,
      benchmarkNewtonController_beta]
    ring
  rw [heq, intervalIntegral.integral_const_mul]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hdiv : 5 < (2 * Real.pi)⁻¹ * ((81 / 5 : ℝ) * 2) := by
    rw [inv_mul_eq_div, lt_div_iff₀ Real.two_pi_pos]
    linarith
  exact hdiv.trans (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left hint_gt2 (by norm_num)) (inv_pos.mpr Real.two_pi_pos))

end Papers.arxiv_2502_00930
