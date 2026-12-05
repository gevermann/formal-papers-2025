module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumit Roy, "A mathematical model to predict
   growth and treatment for UPS cancer", arXiv:2512.21620 (v3),
   https://arxiv.org/abs/2512.21620. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2512_21620.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Optimal Radiation Fractionation Control (`arXiv:2512.21620v3`, Section 4.4)

This module formalizes the radiation fractionation optimal control analysis (both sufficiency and
almost-everywhere bang-bang necessity) from Section 4.4 of Sumit Roy, *A mathematical model to
predict growth and treatment for UPS cancer* (`arXiv:2512.21620v3`), under standard Lean axioms.

## Main declarations

* `periodicRadiosensitivity_periodic`, `radiationVolume_eq_exp_integral`,
  `radiationVolume_eq_exp_integral_of_continuousOn`, `radiationAdjoint_mul_volume_hasDerivAt`,
  `radiationAdjoint_mul_volume_eq`, `radiationAdjoint_pos`, `IsBangBangSchedule`,
  `bangBang_pointwise_switching_nonneg`, `bangBang_integral_ge`, `bangBang_finalVolume_le`,
  `exists_periodic_bangBangSchedule_halfPeriod`:
  periodicity of the circadian radiosensitivity function, exact exponential volume decay under
  time-varying dose schedules, conservation of the Pontryagin adjoint-state product `p_V V`, and
  sufficiency of bang-bang schedules under total dose and box constraints.
* `IsAdmissibleDose`, `IsBangBangScheduleAE`, `IsBangBangSchedule.toAE`,
  `bangBang_of_integral_isMax`, `radiation_optimal_isBangBangAE`,
  `radiation_periodic_optimal_isBangBangAE`, `radiation_optimal_eq_Dmax_of_budget_ge`,
  `exists_optimal_periodic_bangBang_witness`:
  necessary bang-bang optimality of any volume-minimizing admissible dose schedule on `[0, T]`,
  specialization to periodic radiosensitivity, inactive-budget saturation `D* = D_max` a.e., and
  a concrete optimal periodic witness.

## Source correspondence

* Section 4.4: Theorem 4.4 (Optimal Radiation Timing) in
  `FINAL_afterreview2_unmarked_.tex` (`arXiv:2512.21620v3`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_21620

/-! ### 1. Optimal Radiation Fractionation Schedule -/

section RadiationOptimization

/-- The circadian radiosensitivity function `Ψ(t) = α + β sin(2π t / τ)` is periodic with
period `τ` whenever `τ ≠ 0`. -/
theorem periodicRadiosensitivity_periodic (alpha beta : ℝ) {tau : ℝ} (htau : tau ≠ 0) :
    Function.Periodic (periodicRadiosensitivity alpha beta tau) tau := by
  intro t
  simp only [periodicRadiosensitivity_apply]
  congr 2
  have harg : 2 * Real.pi * (t + tau) / tau = 2 * Real.pi * t / tau + 2 * Real.pi := by
    field_simp [htau]
  rw [harg, Real.sin_add_two_pi]

/-- Exact exponential volume decay `V(T) = V₀ exp(-∫₀ᵀ Ψ(t) D(t) dt)` for any positive trajectory
solving `dV/dt = -Ψ(t) D(t) V(t)` on `[0, T]` with integrable rate `Ψ(t) D(t)`. -/
theorem radiationVolume_eq_exp_integral {Ψ D V : ℝ → ℝ} {V0 T : ℝ}
    (hT : 0 ≤ T) (hV0_pos : 0 < V0) (hV0 : V 0 = V0)
    (hint : IntervalIntegrable (fun t ↦ Ψ t * D t) MeasureTheory.volume 0 T)
    (hV_pos : ∀ t ∈ Set.Icc 0 T, 0 < V t)
    (hV_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt V (-Ψ t * D t * V t) t) :
    V T = V0 * Real.exp (-∫ t in (0 : ℝ)..T, Ψ t * D t) := by
  have huIcc : Set.uIcc (0 : ℝ) T = Set.Icc 0 T := Set.uIcc_of_le hT
  have hlog_deriv :
      ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt (fun s ↦ Real.log (V s)) (-(Ψ t * D t)) t := by
    intro t ht
    rw [huIcc] at ht
    have hVt := hV_pos t ht
    convert (hV_deriv t ht).log hVt.ne' using 1
    field_simp [hVt.ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hint.neg
  rw [intervalIntegral.integral_neg, hV0] at hftc
  have hexp := congrArg Real.exp hftc
  have hVT_pos : 0 < V T := hV_pos T ⟨hT, le_rfl⟩
  rw [Real.exp_sub, Real.exp_log hVT_pos, Real.exp_log hV0_pos] at hexp
  exact ((div_eq_iff hV0_pos.ne').mp hexp.symm).trans (mul_comm _ _)

/-- Exact exponential volume decay `V(T) = V₀ exp(-∫₀ᵀ Ψ(t) D(t) dt)` when `Ψ` and `D` are
continuous on `[0, T]`, deduced via the integrating-factor identity for linear ODEs. -/
theorem radiationVolume_eq_exp_integral_of_continuousOn {Ψ D V : ℝ → ℝ} {V0 T : ℝ}
    (hT : 0 ≤ T) (hV0 : V 0 = V0)
    (hΨ : ContinuousOn Ψ (Set.Icc 0 T)) (hD : ContinuousOn D (Set.Icc 0 T))
    (hV_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt V (-Ψ t * D t * V t) t) :
    V T = V0 * Real.exp (-∫ t in (0 : ℝ)..T, Ψ t * D t) := by
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
    (J := Set.Icc 0 T) Set.ordConnected_Icc (g := fun t ↦ -(Ψ t * D t)) (hΨ.mul hD).neg
    (P := V) (fun t ht ↦ ((hV_deriv t ht).hasDerivWithinAt).congr_deriv
      (by simp only [smul_eq_mul]; ring))
    ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
  simpa only [smul_eq_mul, intervalIntegral.integral_neg, hV0, mul_comm] using hsol

/-- Along coupled state-adjoint trajectories `dV/dt = -Ψ(t) D(t) V(t)` and
`dp_V/dt = p_V(t) Ψ(t) D(t)`, the product `p_V(t) V(t)` has zero derivative on `[0, T]`. -/
theorem radiationAdjoint_mul_volume_hasDerivAt {Ψ D V pV : ℝ → ℝ} {T : ℝ}
    (hV_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt V (-Ψ t * D t * V t) t)
    (hpV_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt pV (pV t * Ψ t * D t) t) :
    ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ pV s * V s) 0 t := by
  intro t ht
  convert (hpV_deriv t ht).mul (hV_deriv t ht) using 1
  ring

/-- Conservation of the Pontryagin adjoint-state product `p_V(t) V(t) = V(T)` on `[0, T]` under
the transversality condition `p_V(T) = 1`. -/
theorem radiationAdjoint_mul_volume_eq {Ψ D V pV : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hpVT : pV T = 1)
    (hV_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt V (-Ψ t * D t * V t) t)
    (hpV_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt pV (pV t * Ψ t * D t) t) :
    ∀ t ∈ Set.Icc 0 T, pV t * V t = V T := by
  have hzero := radiationAdjoint_mul_volume_hasDerivAt hV_deriv hpV_deriv
  intro t ht
  have hconst := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hzero s hs).hasDerivWithinAt) (fun _ _ ↦ norm_zero.le)
    (convex_Icc 0 T) ht ⟨hT, le_rfl⟩
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  simpa only [hpVT, one_mul] using hconst.symm

/-- Positivity of the costate `p_V(t) > 0` for all `t ∈ [0, T]` when `V(t) > 0` on `[0, T]` and
`p_V(T) = 1`. -/
theorem radiationAdjoint_pos {Ψ D V pV : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hpVT : pV T = 1)
    (hV_pos : ∀ t ∈ Set.Icc 0 T, 0 < V t)
    (hV_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt V (-Ψ t * D t * V t) t)
    (hpV_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt pV (pV t * Ψ t * D t) t) :
    ∀ t ∈ Set.Icc 0 T, 0 < pV t := by
  have hprod := radiationAdjoint_mul_volume_eq hT hpVT hV_deriv hpV_deriv
  have hVT_pos : 0 < V T := hV_pos T ⟨hT, le_rfl⟩
  intro t ht
  have hVt_pos : 0 < V t := hV_pos t ht
  have hpV_mul_pos : 0 < pV t * V t := (hprod t ht).symm ▸ hVT_pos
  exact pos_of_mul_pos_left hpV_mul_pos hVt_pos.le

/-- A dose schedule `Dstar` on `[0, T]` is bang-bang with maximum dose rate `Dmax` and switching
threshold `lam` relative to radiosensitivity `Psi` if `0 ≤ Dstar t ≤ Dmax` on `[0, T]`,
`Dstar t = Dmax` whenever `lam < Psi t`, and `Dstar t = 0` whenever `Psi t < lam`. -/
def IsBangBangSchedule (Psi Dstar : ℝ → ℝ) (Dmax lam T : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T,
    0 ≤ Dstar t ∧ Dstar t ≤ Dmax ∧ (lam < Psi t → Dstar t = Dmax) ∧ (Psi t < lam → Dstar t = 0)

/-- Definitional unfolding of `IsBangBangSchedule`. -/
lemma isBangBangSchedule_def (Psi Dstar : ℝ → ℝ) (Dmax lam T : ℝ) :
    IsBangBangSchedule Psi Dstar Dmax lam T =
      (∀ t ∈ Set.Icc 0 T, 0 ≤ Dstar t ∧ Dstar t ≤ Dmax ∧
        (lam < Psi t → Dstar t = Dmax) ∧ (Psi t < lam → Dstar t = 0)) := by
  rw [IsBangBangSchedule]

/-- Characterization of `IsBangBangSchedule`. -/
@[simp]
lemma isBangBangSchedule_iff {Psi Dstar : ℝ → ℝ} {Dmax lam T : ℝ} :
    IsBangBangSchedule Psi Dstar Dmax lam T ↔
      ∀ t ∈ Set.Icc 0 T, 0 ≤ Dstar t ∧ Dstar t ≤ Dmax ∧
        (lam < Psi t → Dstar t = Dmax) ∧ (Psi t < lam → Dstar t = 0) := by
  rw [IsBangBangSchedule]

/-- Pointwise switching inequality `(D*(t) - D(t)) (Ψ(t) - λ) ≥ 0` for any bang-bang schedule `D*`
and any admissible dose schedule `0 ≤ D(t) ≤ D_max`. -/
theorem bangBang_pointwise_switching_nonneg {Psi Dstar D : ℝ → ℝ} {Dmax lam T t : ℝ}
    (hbb : IsBangBangSchedule Psi Dstar Dmax lam T) (ht : t ∈ Set.Icc 0 T)
    (hD_nonneg : 0 ≤ D t) (hD_le : D t ≤ Dmax) :
    0 ≤ (Dstar t - D t) * (Psi t - lam) := by
  obtain ⟨_, _, hhi, hlo⟩ := (isBangBangSchedule_iff.mp hbb) t ht
  rcases lt_trichotomy (Psi t) lam with hlt | heq | hgt
  · rw [hlo hlt]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hD_nonneg) (sub_nonpos.mpr hlt.le)
  · simp [heq]
  · rw [hhi hgt]
    exact mul_nonneg (sub_nonneg.mpr hD_le) (sub_nonneg.mpr hgt.le)

/-- Integral effectiveness optimality: among all integrable schedules `0 ≤ D(t) ≤ D_max` satisfying
`∫₀ᵀ D(t) dt ≤ D_total`, a bang-bang schedule `D*` with `λ ≥ 0` and `∫₀ᵀ D*(t) dt = D_total`
maximizes `∫₀ᵀ Ψ(t) D(t) dt`. -/
theorem bangBang_integral_ge {Psi Dstar D : ℝ → ℝ} {Dmax lam Dtotal T : ℝ}
    (hT : 0 ≤ T) (hlam : 0 ≤ lam)
    (hbb : IsBangBangSchedule Psi Dstar Dmax lam T)
    (hD : ∀ t ∈ Set.Icc 0 T, 0 ≤ D t ∧ D t ≤ Dmax)
    (hDstar_int : IntervalIntegrable Dstar MeasureTheory.volume 0 T)
    (hD_int : IntervalIntegrable D MeasureTheory.volume 0 T)
    (hPsiDstar_int : IntervalIntegrable (fun t ↦ Psi t * Dstar t) MeasureTheory.volume 0 T)
    (hPsiD_int : IntervalIntegrable (fun t ↦ Psi t * D t) MeasureTheory.volume 0 T)
    (hDstar_tot : ∫ t in (0 : ℝ)..T, Dstar t = Dtotal)
    (hD_tot : ∫ t in (0 : ℝ)..T, D t ≤ Dtotal) :
    ∫ t in (0 : ℝ)..T, Psi t * D t ≤ ∫ t in (0 : ℝ)..T, Psi t * Dstar t := by
  have hdiff_int : IntervalIntegrable
      (fun t ↦ (Psi t * Dstar t - Psi t * D t) - lam * (Dstar t - D t))
      MeasureTheory.volume 0 T :=
    (hPsiDstar_int.sub hPsiD_int).sub ((hDstar_int.sub hD_int).const_mul lam)
  have hmono := intervalIntegral.integral_mono_on hT
    (intervalIntegrable_const (c := (0 : ℝ))) hdiff_int
    (fun t ht ↦ by
      have hsw := bangBang_pointwise_switching_nonneg hbb ht (hD t ht).1 (hD t ht).2
      calc
        (0 : ℝ) ≤ (Dstar t - D t) * (Psi t - lam) := hsw
        _ = (Psi t * Dstar t - Psi t * D t) - lam * (Dstar t - D t) := by ring)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero,
    intervalIntegral.integral_sub (hPsiDstar_int.sub hPsiD_int)
      ((hDstar_int.sub hD_int).const_mul lam),
    intervalIntegral.integral_sub hPsiDstar_int hPsiD_int,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hDstar_int hD_int,
    hDstar_tot] at hmono
  have hlam_term : 0 ≤ lam * (Dtotal - ∫ t in (0 : ℝ)..T, D t) :=
    mul_nonneg hlam (sub_nonneg.mpr hD_tot)
  linarith

/-- Global optimality of bang-bang radiation fractionation: for positive trajectories `V*` and `V`
starting from `V*(0) = V(0) = V₀ > 0`, the bang-bang schedule `D*` achieves `V*(T) ≤ V(T)` against
every admissible schedule `D`. -/
theorem bangBang_finalVolume_le {Psi Dstar D Vstar V : ℝ → ℝ} {V0 Dmax lam Dtotal T : ℝ}
    (hT : 0 ≤ T) (hV0_pos : 0 < V0) (hlam : 0 ≤ lam)
    (hbb : IsBangBangSchedule Psi Dstar Dmax lam T)
    (hD : ∀ t ∈ Set.Icc 0 T, 0 ≤ D t ∧ D t ≤ Dmax)
    (hDstar_int : IntervalIntegrable Dstar MeasureTheory.volume 0 T)
    (hD_int : IntervalIntegrable D MeasureTheory.volume 0 T)
    (hPsiDstar_int : IntervalIntegrable (fun t ↦ Psi t * Dstar t) MeasureTheory.volume 0 T)
    (hPsiD_int : IntervalIntegrable (fun t ↦ Psi t * D t) MeasureTheory.volume 0 T)
    (hDstar_tot : ∫ t in (0 : ℝ)..T, Dstar t = Dtotal)
    (hD_tot : ∫ t in (0 : ℝ)..T, D t ≤ Dtotal)
    (hVstar0 : Vstar 0 = V0) (hV0 : V 0 = V0)
    (hVstar_pos : ∀ t ∈ Set.Icc 0 T, 0 < Vstar t)
    (hV_pos : ∀ t ∈ Set.Icc 0 T, 0 < V t)
    (hVstar_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt Vstar (-Psi t * Dstar t * Vstar t) t)
    (hV_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt V (-Psi t * D t * V t) t) :
    Vstar T ≤ V T := by
  have hVstarT :=
    radiationVolume_eq_exp_integral hT hV0_pos hVstar0 hPsiDstar_int hVstar_pos hVstar_deriv
  have hVT := radiationVolume_eq_exp_integral hT hV0_pos hV0 hPsiD_int hV_pos hV_deriv
  have hint_le := bangBang_integral_ge hT hlam hbb hD hDstar_int hD_int hPsiDstar_int hPsiD_int
    hDstar_tot hD_tot
  rw [hVstarT, hVT]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hint_le)) hV0_pos.le

/-- For the circadian radiosensitivity `Ψ(t) = α + β sin(2π t / τ)` (`α ≥ 0`, `β > 0`, `τ > 0`),
the half-period bang-bang dose schedule `D*(t) = D_max` on `[0, τ/2)` and `0` on `[τ/2, τ]`
satisfies the switching threshold condition with `λ = α` and total dose `D_max τ / 2`. -/
theorem exists_periodic_bangBangSchedule_halfPeriod {alpha beta tau Dmax : ℝ}
    (halpha : 0 ≤ alpha) (hbeta : 0 < beta) (htau : 0 < tau) (hDmax : 0 < Dmax) :
    let Dstar : ℝ → ℝ := fun t ↦ if t < tau / 2 then Dmax else 0
    IsBangBangSchedule (periodicRadiosensitivity alpha beta tau) Dstar Dmax alpha tau ∧
      IntervalIntegrable Dstar MeasureTheory.volume 0 tau ∧
      (∫ t in (0 : ℝ)..tau, Dstar t) = Dmax * (tau / 2) := by
  dsimp only
  set Dstar : ℝ → ℝ := fun t ↦ if t < tau / 2 then Dmax else 0
  have hbb : IsBangBangSchedule (periodicRadiosensitivity alpha beta tau) Dstar Dmax alpha tau := by
    rw [isBangBangSchedule_iff]
    intro t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [Dstar]
      split_ifs <;> linarith
    · dsimp only [Dstar]
      split_ifs <;> linarith
    · intro hlt
      have hpsi_pos : 0 < periodicRadiosensitivity alpha beta tau t := lt_of_le_of_lt halpha hlt
      rw [periodicRadiosensitivity_apply] at hlt hpsi_pos
      have hmul : 0 < beta * Real.sin (2 * Real.pi * t / tau) := by linarith
      have hsin : 0 < Real.sin (2 * Real.pi * t / tau) := pos_of_mul_pos_right hmul hbeta.le
      have ht_lt : t < tau / 2 := by
        by_contra hge
        push Not at hge
        have hpi_le : Real.pi ≤ 2 * Real.pi * t / tau :=
          (le_div_iff₀ htau).mpr (by nlinarith [Real.pi_pos])
        have hle_two_pi : 2 * Real.pi * t / tau ≤ 2 * Real.pi :=
          (div_le_iff₀ htau).mpr (by nlinarith [Real.pi_pos, ht.2])
        have hsin_sub : 0 ≤ Real.sin (2 * Real.pi * t / tau - Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at hsin_sub
        linarith
      exact ite_eq_left_iff.mpr fun hge ↦ absurd ht_lt hge
    · intro hgt
      rw [periodicRadiosensitivity_apply] at hgt
      have hmul : beta * Real.sin (2 * Real.pi * t / tau) < 0 := by linarith
      have hsin : Real.sin (2 * Real.pi * t / tau) < 0 := neg_of_mul_neg_right hmul hbeta.le
      have ht_ge : ¬ (t < tau / 2) := by
        intro hlt2
        have hnonneg : 0 ≤ 2 * Real.pi * t / tau := by
          have := ht.1
          positivity
        have hle_pi : 2 * Real.pi * t / tau ≤ Real.pi :=
          (div_le_iff₀ htau).mpr (by nlinarith [Real.pi_pos])
        have hsin_nonneg : 0 ≤ Real.sin (2 * Real.pi * t / tau) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hnonneg hle_pi
        linarith
      exact ite_eq_right_iff.mpr fun hlt2 ↦ absurd hlt2 ht_ge
  have hhalf_nonneg : 0 ≤ tau / 2 := by linarith
  have hhalf_le : tau / 2 ≤ tau := by linarith
  have hae1 : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Set.uIoc (0 : ℝ) (tau / 2) → Dstar t = Dmax := by
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (tau / 2))]
      with t hne ht
    rw [Set.uIoc_of_le hhalf_nonneg, Set.mem_Ioc] at ht
    exact ite_eq_left_iff.mpr fun hge ↦ absurd (lt_of_le_of_ne ht.2 hne) hge
  have hae1_restrict :
      (fun _ : ℝ ↦ Dmax) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc 0 (tau / 2))] Dstar := by
    change ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.uIoc 0 (tau / 2)), Dmax = Dstar t
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae1] with t ht hmem
    exact (ht hmem).symm
  have heq2_Ioc : ∀ t ∈ Set.uIoc (tau / 2) tau, (0 : ℝ) = Dstar t := by
    intro t ht
    rw [Set.uIoc_of_le hhalf_le, Set.mem_Ioc] at ht
    exact (ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt_of_gt ht.1)).symm
  have heq2_Icc : ∀ t ∈ Set.uIcc (tau / 2) tau, Dstar t = 0 := by
    intro t ht
    rw [Set.uIcc_of_le hhalf_le, Set.mem_Icc] at ht
    exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt_of_ge ht.1)
  have hint1 : IntervalIntegrable Dstar MeasureTheory.volume 0 (tau / 2) :=
    (intervalIntegrable_const (c := Dmax)).congr_ae hae1_restrict
  have hint2 : IntervalIntegrable Dstar MeasureTheory.volume (tau / 2) tau :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr heq2_Ioc
  have hval1 : (∫ t in (0 : ℝ)..(tau / 2), Dstar t) = Dmax * (tau / 2) := by
    rw [intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_comm]
  have hval2 : (∫ t in (tau / 2)..tau, Dstar t) = 0 := by
    rw [intervalIntegral.integral_congr heq2_Icc, intervalIntegral.integral_const, smul_eq_mul,
      mul_zero]
  refine ⟨hbb, hint1.trans hint2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hval1, hval2, add_zero]

/-- A dose schedule `D` is admissible on `[0, T]` with maximum dose rate `Dmax` and total dose
budget `Dtotal` if `D` is measurable, satisfies `0 ≤ D(t) ≤ D_max` on `[0, T]`, and satisfies
`∫₀ᵀ D(t) dt ≤ D_total`. -/
def IsAdmissibleDose (D : ℝ → ℝ) (Dmax Dtotal T : ℝ) : Prop :=
  Measurable D ∧ (∀ t ∈ Set.Icc 0 T, 0 ≤ D t ∧ D t ≤ Dmax) ∧
    (∫ t in (0 : ℝ)..T, D t) ≤ Dtotal

/-- Definitional unfolding of `IsAdmissibleDose`. -/
lemma isAdmissibleDose_def (D : ℝ → ℝ) (Dmax Dtotal T : ℝ) :
    IsAdmissibleDose D Dmax Dtotal T =
      (Measurable D ∧ (∀ t ∈ Set.Icc 0 T, 0 ≤ D t ∧ D t ≤ Dmax) ∧
        (∫ t in (0 : ℝ)..T, D t) ≤ Dtotal) := by
  rw [IsAdmissibleDose]

/-- Characterization of `IsAdmissibleDose`. -/
@[simp]
lemma isAdmissibleDose_iff {D : ℝ → ℝ} {Dmax Dtotal T : ℝ} :
    IsAdmissibleDose D Dmax Dtotal T ↔
      Measurable D ∧ (∀ t ∈ Set.Icc 0 T, 0 ≤ D t ∧ D t ≤ Dmax) ∧
        (∫ t in (0 : ℝ)..T, D t) ≤ Dtotal := by
  rw [IsAdmissibleDose]

/-- A dose schedule `Dstar` is bang-bang almost everywhere on `[0, T]` with maximum dose rate
`Dmax` and switching threshold `lam` relative to `Psi` if `0 ≤ D*(t) ≤ D_max`, `D*(t) = D_max`
when `λ < Ψ(t)`, and `D*(t) = 0` when `Ψ(t) < λ` hold `volume`-almost everywhere on `[0, T]`. -/
def IsBangBangScheduleAE (Psi Dstar : ℝ → ℝ) (Dmax lam T : ℝ) : Prop :=
  ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
    0 ≤ Dstar t ∧ Dstar t ≤ Dmax ∧
      (lam < Psi t → Dstar t = Dmax) ∧ (Psi t < lam → Dstar t = 0)

/-- Definitional unfolding of `IsBangBangScheduleAE`. -/
lemma isBangBangScheduleAE_def (Psi Dstar : ℝ → ℝ) (Dmax lam T : ℝ) :
    IsBangBangScheduleAE Psi Dstar Dmax lam T =
      (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
        0 ≤ Dstar t ∧ Dstar t ≤ Dmax ∧
          (lam < Psi t → Dstar t = Dmax) ∧ (Psi t < lam → Dstar t = 0)) := by
  rw [IsBangBangScheduleAE]

/-- Characterization of `IsBangBangScheduleAE`. -/
@[simp]
lemma isBangBangScheduleAE_iff {Psi Dstar : ℝ → ℝ} {Dmax lam T : ℝ} :
    IsBangBangScheduleAE Psi Dstar Dmax lam T ↔
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
        0 ≤ Dstar t ∧ Dstar t ≤ Dmax ∧
          (lam < Psi t → Dstar t = Dmax) ∧ (Psi t < lam → Dstar t = 0) := by
  rw [IsBangBangScheduleAE]

/-- Every pointwise bang-bang schedule on `[0, T]` is almost-everywhere bang-bang on `[0, T]`. -/
theorem IsBangBangSchedule.toAE {Psi Dstar : ℝ → ℝ} {Dmax lam T : ℝ}
    (h : IsBangBangSchedule Psi Dstar Dmax lam T) :
    IsBangBangScheduleAE Psi Dstar Dmax lam T := by
  rw [isBangBangScheduleAE_iff, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun t ht ↦ (isBangBangSchedule_iff.mp h) t ht

private lemma measurableSet_inter_preimage_of_continuousOn_isOpen {Ψ : ℝ → ℝ} {s u : Set ℝ}
    (hs : MeasurableSet s) (hΨ : ContinuousOn Ψ s) (hu : IsOpen u) :
    MeasurableSet (s ∩ Ψ ⁻¹' u) := by
  obtain ⟨U, hU_open, hU_eq⟩ := (continuousOn_iff'.mp hΨ) u hu
  rw [Set.inter_comm, hU_eq, Set.inter_comm]
  exact hs.inter hU_open.measurableSet

private lemma measurableSet_Icc_inter_lt_le {Ψ Dstar : ℝ → ℝ} {T a u : ℝ}
    (hΨ : ContinuousOn Ψ (Set.Icc 0 T)) (hDstar : Measurable Dstar) :
    MeasurableSet (Set.Icc 0 T ∩ {t | a < Ψ t ∧ Dstar t ≤ u}) := by
  have heq : Set.Icc 0 T ∩ {t | a < Ψ t ∧ Dstar t ≤ u} =
      (Set.Icc 0 T ∩ Ψ ⁻¹' Set.Ioi a) ∩ Dstar ⁻¹' Set.Iic u := by
    ext t
    simp [and_assoc]
  rw [heq]
  exact (measurableSet_inter_preimage_of_continuousOn_isOpen measurableSet_Icc hΨ isOpen_Ioi).inter
    (measurableSet_Iic.preimage hDstar)

private lemma measurableSet_Icc_inter_gt_ge {Ψ Dstar : ℝ → ℝ} {T b l : ℝ}
    (hΨ : ContinuousOn Ψ (Set.Icc 0 T)) (hDstar : Measurable Dstar) :
    MeasurableSet (Set.Icc 0 T ∩ {t | Ψ t < b ∧ l ≤ Dstar t}) := by
  have heq : Set.Icc 0 T ∩ {t | Ψ t < b ∧ l ≤ Dstar t} =
      (Set.Icc 0 T ∩ Ψ ⁻¹' Set.Iio b) ∩ Dstar ⁻¹' Set.Ici l := by
    ext t
    simp [and_assoc]
  rw [heq]
  exact (measurableSet_inter_preimage_of_continuousOn_isOpen measurableSet_Icc hΨ isOpen_Iio).inter
    (measurableSet_Ici.preimage hDstar)

private lemma integrableOn_of_admissible {D : ℝ → ℝ} {Dmax Dtotal T : ℝ}
    (_hDmax : 0 < Dmax) (hD : IsAdmissibleDose D Dmax Dtotal T) :
    MeasureTheory.IntegrableOn D (Set.Icc 0 T) MeasureTheory.volume := by
  obtain ⟨hmeas, hbdd, _⟩ := isAdmissibleDose_iff.mp hD
  have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ Dmax) (Set.Icc 0 T)
      MeasureTheory.volume :=
    MeasureTheory.integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  refine hconst.mono' hmeas.aestronglyMeasurable ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun t ht ↦ ?_
  obtain ⟨h0, hle⟩ := hbdd t ht
  rw [Real.norm_of_nonneg h0]
  exact hle

private lemma intervalIntegrable_of_admissible {D : ℝ → ℝ} {Dmax Dtotal T : ℝ}
    (hT : 0 ≤ T) (hDmax : 0 < Dmax) (hD : IsAdmissibleDose D Dmax Dtotal T) :
    IntervalIntegrable D MeasureTheory.volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (integrableOn_of_admissible hDmax hD)

private lemma integrableOn_mul_of_continuousOn_admissible {Ψ D : ℝ → ℝ} {Dmax Dtotal T : ℝ}
    (_hDmax : 0 < Dmax) (hΨ : ContinuousOn Ψ (Set.Icc 0 T))
    (hD : IsAdmissibleDose D Dmax Dtotal T) :
    MeasureTheory.IntegrableOn (fun t ↦ Ψ t * D t) (Set.Icc 0 T) MeasureTheory.volume := by
  by_cases hne : (Set.Icc 0 T).Nonempty
  · obtain ⟨hmeas, hbdd, _⟩ := isAdmissibleDose_iff.mp hD
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn hne hΨ.abs
    have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ |Ψ t₀| * Dmax) (Set.Icc 0 T)
        MeasureTheory.volume :=
      MeasureTheory.integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    have haesm : MeasureTheory.AEStronglyMeasurable (fun t ↦ Ψ t * D t)
        (MeasureTheory.volume.restrict (Set.Icc 0 T)) :=
      (hΨ.aestronglyMeasurable measurableSet_Icc).mul hmeas.aestronglyMeasurable
    refine hconst.mono' haesm ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    obtain ⟨h0, hle⟩ := hbdd t ht
    have hM' : ‖Ψ t‖ ≤ |Ψ t₀| := by
      rw [Real.norm_eq_abs]
      exact ht₀ ht
    have hD' : ‖D t‖ ≤ Dmax := by rw [Real.norm_of_nonneg h0]; exact hle
    calc
      ‖Ψ t * D t‖ = ‖Ψ t‖ * ‖D t‖ := norm_mul _ _
      _ ≤ |Ψ t₀| * Dmax := mul_le_mul hM' hD' (norm_nonneg _) (abs_nonneg _)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact MeasureTheory.integrableOn_empty

private lemma intervalIntegrable_mul_of_admissible {Ψ D : ℝ → ℝ} {Dmax Dtotal T : ℝ}
    (hT : 0 ≤ T) (hDmax : 0 < Dmax) (hΨ : ContinuousOn Ψ (Set.Icc 0 T))
    (hD : IsAdmissibleDose D Dmax Dtotal T) :
    IntervalIntegrable (fun t ↦ Ψ t * D t) MeasureTheory.volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    (integrableOn_mul_of_continuousOn_admissible hDmax hΨ hD)

private lemma intervalIntegral_indicator_const_of_subset_Icc {A : Set ℝ} {T c : ℝ}
    (hT : 0 ≤ T) (hA : MeasurableSet A) (hA_sub : A ⊆ Set.Icc 0 T) :
    IntervalIntegrable (A.indicator fun _ ↦ c) MeasureTheory.volume 0 T ∧
      (∫ t in (0 : ℝ)..T, A.indicator (fun _ ↦ c) t) =
        (MeasureTheory.volume A).toReal * c := by
  have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ |c|) (Set.Icc 0 T)
      MeasureTheory.volume :=
    MeasureTheory.integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have hmeas : Measurable (A.indicator fun _ ↦ c) := measurable_const.indicator hA
  have hint_on : MeasureTheory.IntegrableOn (A.indicator fun _ ↦ c) (Set.Icc 0 T)
      MeasureTheory.volume := by
    refine hconst.mono' hmeas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun t ↦ ?_
    by_cases htA : t ∈ A
    · simp [htA, Real.norm_eq_abs]
    · simp [htA]
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hint_on, ?_⟩
  rw [intervalIntegral.integral_of_le hT, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.setIntegral_indicator hA, Set.inter_eq_right.mpr hA_sub,
    MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def]

private lemma intervalIntegral_indicator_mul_of_subset_Icc {Ψ : ℝ → ℝ} {A : Set ℝ} {T c : ℝ}
    (hT : 0 ≤ T) (hΨ : ContinuousOn Ψ (Set.Icc 0 T))
    (hA : MeasurableSet A) (hA_sub : A ⊆ Set.Icc 0 T) :
    IntervalIntegrable (A.indicator fun t ↦ c * Ψ t) MeasureTheory.volume 0 T ∧
      (∫ t in (0 : ℝ)..T, A.indicator (fun t ↦ c * Ψ t) t) = c * ∫ t in A, Ψ t := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ hΨ.abs
  have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ |c| * |Ψ t₀|) (Set.Icc 0 T)
      MeasureTheory.volume :=
    MeasureTheory.integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have haesm : MeasureTheory.AEStronglyMeasurable (A.indicator fun t ↦ c * Ψ t)
      (MeasureTheory.volume.restrict (Set.Icc 0 T)) :=
    ((hΨ.aestronglyMeasurable measurableSet_Icc).const_mul c).indicator hA
  have hint_on : MeasureTheory.IntegrableOn (A.indicator fun t ↦ c * Ψ t) (Set.Icc 0 T)
      MeasureTheory.volume := by
    refine hconst.mono' haesm ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    by_cases htA : t ∈ A
    · simp only [Set.indicator_of_mem htA]
      calc
        ‖c * Ψ t‖ = |c| * |Ψ t| := by rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |c| * |Ψ t₀| := mul_le_mul_of_nonneg_left (ht₀ ht) (abs_nonneg c)
    · simp only [Set.indicator_of_notMem htA, norm_zero]
      positivity
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hint_on, ?_⟩
  rw [intervalIntegral.integral_of_le hT, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.setIntegral_indicator hA, Set.inter_eq_right.mpr hA_sub,
    MeasureTheory.integral_const_mul]

private lemma exists_subset_volume_Icc_eq {s : Set ℝ} {T r : ℝ}
    (hT : 0 ≤ T) (hs : MeasurableSet s) (hs_sub : s ⊆ Set.Icc 0 T)
    (hr0 : 0 ≤ r) (hr_le : r ≤ (MeasureTheory.volume s).toReal) :
    ∃ B, MeasurableSet B ∧ B ⊆ s ∧ MeasureTheory.volume B = ENNReal.ofReal r := by
  let F : ℝ → ℝ := fun x ↦ (MeasureTheory.volume (s ∩ Set.Iic x)).toReal
  have hfin : ∀ x : ℝ, MeasureTheory.volume (s ∩ Set.Iic x) ≠ ⊤ := fun x ↦
    ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne
      (MeasureTheory.measure_mono (Set.inter_subset_left.trans hs_sub))
  have hmono : Monotone F := fun x y hxy ↦
    ENNReal.toReal_mono (hfin y)
      (MeasureTheory.measure_mono (Set.inter_subset_inter_right s (Set.Iic_subset_Iic.mpr hxy)))
  have hdiff : ∀ {x y : ℝ}, x ≤ y → F y - F x ≤ y - x := by
    intro x y hxy
    have hsub : s ∩ Set.Iic y ⊆ (s ∩ Set.Iic x) ∪ Set.Ioc x y := by
      rintro t ⟨hts, hty⟩
      rcases le_or_gt t x with htx | hxt
      · exact Or.inl ⟨hts, htx⟩
      · exact Or.inr ⟨hxt, hty⟩
    have hm : MeasureTheory.volume (s ∩ Set.Iic y) ≤
        MeasureTheory.volume (s ∩ Set.Iic x) + MeasureTheory.volume (Set.Ioc x y) :=
      (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
    have hIoc : MeasureTheory.volume (Set.Ioc x y) = ENNReal.ofReal (y - x) := Real.volume_Ioc
    have htoReal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hfin x, by rw [hIoc]; exact ENNReal.ofReal_ne_top⟩) hm
    rw [ENNReal.toReal_add (hfin x) (by rw [hIoc]; exact ENNReal.ofReal_ne_top),
      hIoc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] at htoReal
    exact sub_le_iff_le_add'.mpr htoReal
  have hcont : Continuous F := by
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun {y} hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hxy_abs := abs_lt.mp hy
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hxy))]
      linarith [hdiff hxy, hxy_abs.2]
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono hyx))]
      linarith [hdiff hyx, hxy_abs.1]
  have hF0 : F 0 = 0 := by
    have hsub0 : s ∩ Set.Iic 0 ⊆ {(0 : ℝ)} := fun t ⟨hts, ht0⟩ ↦
      Set.mem_singleton_iff.mpr (le_antisymm ht0 (hs_sub hts).1)
    simp [F, MeasureTheory.measure_mono_null hsub0 (MeasureTheory.measure_singleton (0 : ℝ))]
  have hFT : F T = (MeasureTheory.volume s).toReal := by
    simp [F, Set.inter_eq_left.mpr (fun t ht ↦ Set.mem_Iic.mpr (hs_sub ht).2)]
  obtain ⟨x, _, hx⟩ :=
    intermediate_value_Icc hT hcont.continuousOn (by rw [hF0, hFT]; exact ⟨hr0, hr_le⟩)
  refine ⟨s ∩ Set.Iic x, hs.inter measurableSet_Iic, Set.inter_subset_left, ?_⟩
  rw [← hx]
  exact (ENNReal.ofReal_toReal (hfin x)).symm

private lemma exists_nat_pos_volume_iUnion {E : ℕ → Set ℝ}
    (hpos : 0 < MeasureTheory.volume (⋃ n, E n)) :
    ∃ n : ℕ, 0 < MeasureTheory.volume (E n) := by
  by_contra hnone
  push Not at hnone
  exact hpos.ne' (MeasureTheory.measure_iUnion_null_iff.mpr fun n ↦ nonpos_iff_eq_zero.mp (hnone n))

private lemma exists_pos_volume_inter_le_of_lt {Ψ Dstar : ℝ → ℝ} {Dmax T c : ℝ}
    (hpos : 0 < MeasureTheory.volume (Set.Icc 0 T ∩ {t | c < Ψ t ∧ Dstar t < Dmax})) :
    ∃ n : ℕ, 0 < MeasureTheory.volume
      (Set.Icc 0 T ∩ {t | c < Ψ t ∧ Dstar t ≤ Dmax - 1 / ((n : ℝ) + 1)}) := by
  refine exists_nat_pos_volume_iUnion ?_
  have hunion : Set.Icc 0 T ∩ {t | c < Ψ t ∧ Dstar t < Dmax} =
      ⋃ n : ℕ, Set.Icc 0 T ∩ {t | c < Ψ t ∧ Dstar t ≤ Dmax - 1 / ((n : ℝ) + 1)} := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨ht, hc, hlt⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact ⟨n, ht, hc, by linarith⟩
    · rintro ⟨n, ht, hc, hle⟩
      have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨ht, hc, by linarith⟩
  rwa [← hunion]

private lemma exists_pos_volume_inter_ge_of_gt {Dstar Ψ : ℝ → ℝ} {T b : ℝ}
    (hpos : 0 < MeasureTheory.volume (Set.Icc 0 T ∩ {t | Ψ t < b ∧ 0 < Dstar t})) :
    ∃ m : ℕ, 0 < MeasureTheory.volume
      (Set.Icc 0 T ∩ {t | Ψ t < b ∧ 1 / ((m : ℝ) + 1) ≤ Dstar t}) := by
  refine exists_nat_pos_volume_iUnion ?_
  have hunion : Set.Icc 0 T ∩ {t | Ψ t < b ∧ 0 < Dstar t} =
      ⋃ m : ℕ, Set.Icc 0 T ∩ {t | Ψ t < b ∧ 1 / ((m : ℝ) + 1) ≤ Dstar t} := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨ht, hb, h0⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt h0
      exact ⟨m, ht, hb, hm.le⟩
    · rintro ⟨m, ht, hb, hle⟩
      have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact ⟨ht, hb, lt_of_lt_of_le hm_pos hle⟩
  rwa [← hunion]

private lemma volume_Icc_inter_neg_eq_zero {Ψ Dstar : ℝ → ℝ} {T : ℝ}
    (hΨ_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ Ψ t) :
    MeasureTheory.volume (Set.Icc 0 T ∩ {t | Ψ t < 0 ∧ 0 < Dstar t}) = 0 := by
  have hempty : Set.Icc 0 T ∩ {t | Ψ t < 0 ∧ 0 < Dstar t} = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ht ⟨hneg, _⟩
    exact absurd (hΨ_nonneg t ht) (not_le_of_gt hneg)
  simp [hempty]

private lemma bangBang_of_null_sets {Ψ Dstar : ℝ → ℝ} {Dmax lam T : ℝ}
    (hbdd : ∀ t ∈ Set.Icc 0 T, 0 ≤ Dstar t ∧ Dstar t ≤ Dmax)
    (hvolA : MeasureTheory.volume (Set.Icc 0 T ∩ {t | lam < Ψ t ∧ Dstar t < Dmax}) = 0)
    (hvolB : MeasureTheory.volume (Set.Icc 0 T ∩ {t | Ψ t < lam ∧ 0 < Dstar t}) = 0) :
    IsBangBangScheduleAE Ψ Dstar Dmax lam T := by
  rw [isBangBangScheduleAE_iff, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  have hnullA :
      ∀ᵐ t ∂MeasureTheory.volume, t ∉ Set.Icc 0 T ∩ {t | lam < Ψ t ∧ Dstar t < Dmax} :=
    MeasureTheory.ae_iff.mpr (by convert hvolA using 2; ext t; simp [and_assoc])
  have hnullB :
      ∀ᵐ t ∂MeasureTheory.volume, t ∉ Set.Icc 0 T ∩ {t | Ψ t < lam ∧ 0 < Dstar t} :=
    MeasureTheory.ae_iff.mpr (by convert hvolB using 2; ext t; simp [and_assoc])
  filter_upwards [hnullA, hnullB] with t htA htB ht_mem
  obtain ⟨h0, hle⟩ := hbdd t ht_mem
  refine ⟨h0, hle, fun hgt ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hne
    exact htA ⟨ht_mem, hgt, lt_of_le_of_ne hle hne⟩
  · by_contra hne
    exact htB ⟨ht_mem, hlt, lt_of_le_of_ne h0 (Ne.symm hne)⟩

private lemma bangBang_of_integral_isMax_slack {Ψ Dstar : ℝ → ℝ} {Dmax Dtotal T : ℝ}
    (hT : 0 ≤ T) (hDmax : 0 < Dmax)
    (hΨ_cont : ContinuousOn Ψ (Set.Icc 0 T))
    (hΨ_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ Ψ t)
    (hDstar_adm : IsAdmissibleDose Dstar Dmax Dtotal T)
    (hmax : ∀ D, IsAdmissibleDose D Dmax Dtotal T →
      (∫ t in (0 : ℝ)..T, Ψ t * D t) ≤ ∫ t in (0 : ℝ)..T, Ψ t * Dstar t)
    (hslack : (∫ t in (0 : ℝ)..T, Dstar t) < Dtotal) :
    IsBangBangScheduleAE Ψ Dstar Dmax 0 T := by
  obtain ⟨hmeas, hbdd, _⟩ := isAdmissibleDose_iff.mp hDstar_adm
  have hvol0 : MeasureTheory.volume (Set.Icc 0 T ∩ {t | 0 < Ψ t ∧ Dstar t < Dmax}) = 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ := exists_pos_volume_inter_le_of_lt (pos_iff_ne_zero.mpr hne)
    set A : Set ℝ := Set.Icc 0 T ∩ {t | 0 < Ψ t ∧ Dstar t ≤ Dmax - 1 / ((n : ℝ) + 1)}
    have hA_sub : A ⊆ Set.Icc 0 T := Set.inter_subset_left
    have hA_meas : MeasurableSet A := measurableSet_Icc_inter_lt_le hΨ_cont hmeas
    have hA_real_pos : 0 < (MeasureTheory.volume A).toReal := ENNReal.toReal_pos hn.ne'
      (ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (MeasureTheory.measure_mono hA_sub))
    set Δ : ℝ := Dtotal - ∫ t in (0 : ℝ)..T, Dstar t
    set eps : ℝ := min (1 / ((n : ℝ) + 1)) (Δ / (MeasureTheory.volume A).toReal)
    have heps_pos : 0 < eps := lt_min (by positivity) (div_pos (sub_pos.mpr hslack) hA_real_pos)
    have heps_le2 : eps * (MeasureTheory.volume A).toReal ≤ Δ := by
      calc
        eps * (MeasureTheory.volume A).toReal
            ≤ (Δ / (MeasureTheory.volume A).toReal) * (MeasureTheory.volume A).toReal :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hA_real_pos.le
        _ = Δ := div_mul_cancel₀ Δ hA_real_pos.ne'
    set Dtilde : ℝ → ℝ := fun t ↦ Dstar t + A.indicator (fun _ ↦ eps) t
    have hDstar_int := intervalIntegrable_of_admissible hT hDmax hDstar_adm
    obtain ⟨hInd_int, hInd_val⟩ :=
      intervalIntegral_indicator_const_of_subset_Icc hT hA_meas hA_sub (c := eps)
    have hDtilde_adm : IsAdmissibleDose Dtilde Dmax Dtotal T := by
      rw [isAdmissibleDose_iff]
      refine ⟨hmeas.add (measurable_const.indicator hA_meas), fun t ht ↦ ?_, ?_⟩
      · obtain ⟨h0, hle⟩ := hbdd t ht
        by_cases htA : t ∈ A
        · simp only [Dtilde, Set.indicator_of_mem htA]
          have heps_le1 : eps ≤ 1 / ((n : ℝ) + 1) := min_le_left _ _
          exact ⟨by linarith, by linarith [htA.2.2, heps_le1]⟩
        · simp only [Dtilde, Set.indicator_of_notMem htA, add_zero]
          exact ⟨h0, hle⟩
      · simp only [Dtilde]
        rw [intervalIntegral.integral_add hDstar_int hInd_int, hInd_val]
        linarith
    have hPsiDstar_int := intervalIntegrable_mul_of_admissible hT hDmax hΨ_cont hDstar_adm
    obtain ⟨hIndPsi_int, hIndPsi_val⟩ :=
      intervalIntegral_indicator_mul_of_subset_Icc hT hΨ_cont hA_meas hA_sub (c := eps)
    have hPsiDtilde_eq : (fun t ↦ Ψ t * Dtilde t) =
        fun t ↦ Ψ t * Dstar t + A.indicator (fun s ↦ eps * Ψ s) t := by
      ext t; by_cases htA : t ∈ A <;> simp [Dtilde, htA]; ring
    have hPsi_A_pos : 0 < ∫ t in A, Ψ t := by
      have hPsi_nonneg_A : 0 ≤ᵐ[MeasureTheory.volume.restrict A] Ψ := by
        rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' hA_meas]
        exact Filter.Eventually.of_forall fun t htA ↦ hΨ_nonneg t (hA_sub htA)
      have hPsi_Icc : MeasureTheory.IntegrableOn Ψ (Set.Icc 0 T) MeasureTheory.volume :=
        hΨ_cont.integrableOn_Icc
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hPsi_nonneg_A
        (hPsi_Icc.mono_set hA_sub)]
      exact lt_of_lt_of_le hn (MeasureTheory.measure_mono fun t htA ↦
        ⟨Function.mem_support.mpr htA.2.1.ne', htA⟩)
    have hgain : (∫ t in (0 : ℝ)..T, Ψ t * Dstar t) <
        ∫ t in (0 : ℝ)..T, Ψ t * Dtilde t := by
      rw [hPsiDtilde_eq, intervalIntegral.integral_add hPsiDstar_int hIndPsi_int, hIndPsi_val]
      linarith [mul_pos heps_pos hPsi_A_pos]
    exact absurd (hmax Dtilde hDtilde_adm) (not_le_of_gt hgain)
  exact bangBang_of_null_sets hbdd hvol0 (volume_Icc_inter_neg_eq_zero hΨ_nonneg)

private lemma bangBang_separation {Ψ Dstar : ℝ → ℝ} {Dmax Dtotal T a b : ℝ}
    (hT : 0 ≤ T) (hDmax : 0 < Dmax)
    (hΨ_cont : ContinuousOn Ψ (Set.Icc 0 T))
    (hDstar_adm : IsAdmissibleDose Dstar Dmax Dtotal T)
    (hmax : ∀ D, IsAdmissibleDose D Dmax Dtotal T →
      (∫ t in (0 : ℝ)..T, Ψ t * D t) ≤ ∫ t in (0 : ℝ)..T, Ψ t * Dstar t)
    (ha : 0 < MeasureTheory.volume (Set.Icc 0 T ∩ {t | a < Ψ t ∧ Dstar t < Dmax}))
    (hb : 0 < MeasureTheory.volume (Set.Icc 0 T ∩ {t | Ψ t < b ∧ 0 < Dstar t})) :
    a < b := by
  by_contra hba
  push Not at hba
  obtain ⟨hmeas, hbdd, _⟩ := isAdmissibleDose_iff.mp hDstar_adm
  obtain ⟨n, hn⟩ := exists_pos_volume_inter_le_of_lt ha
  obtain ⟨m, hm⟩ := exists_pos_volume_inter_ge_of_gt hb
  set A₀ : Set ℝ := Set.Icc 0 T ∩ {t | a < Ψ t ∧ Dstar t ≤ Dmax - 1 / ((n : ℝ) + 1)}
  set B₀ : Set ℝ := Set.Icc 0 T ∩ {t | Ψ t < b ∧ 1 / ((m : ℝ) + 1) ≤ Dstar t}
  have hA₀_sub : A₀ ⊆ Set.Icc 0 T := Set.inter_subset_left
  have hB₀_sub : B₀ ⊆ Set.Icc 0 T := Set.inter_subset_left
  have hA₀_pos : 0 < (MeasureTheory.volume A₀).toReal := ENNReal.toReal_pos hn.ne'
    (ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (MeasureTheory.measure_mono hA₀_sub))
  have hB₀_pos : 0 < (MeasureTheory.volume B₀).toReal := ENNReal.toReal_pos hm.ne'
    (ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (MeasureTheory.measure_mono hB₀_sub))
  set r : ℝ := min (MeasureTheory.volume A₀).toReal (MeasureTheory.volume B₀).toReal
  have hr_pos : 0 < r := lt_min hA₀_pos hB₀_pos
  obtain ⟨A, hA_meas, hA_sub0, hA_vol⟩ := exists_subset_volume_Icc_eq hT
    (measurableSet_Icc_inter_lt_le hΨ_cont hmeas) hA₀_sub hr_pos.le (min_le_left _ _)
  obtain ⟨B, hB_meas, hB_sub0, hB_vol⟩ := exists_subset_volume_Icc_eq hT
    (measurableSet_Icc_inter_gt_ge hΨ_cont hmeas) hB₀_sub hr_pos.le (min_le_right _ _)
  have hA_sub : A ⊆ Set.Icc 0 T := hA_sub0.trans hA₀_sub
  have hB_sub : B ⊆ Set.Icc 0 T := hB_sub0.trans hB₀_sub
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun t htA htB ↦
    by linarith [(hA_sub0 htA).2.1, (hB_sub0 htB).2.1]
  set eps : ℝ := min (1 / ((n : ℝ) + 1)) (1 / ((m : ℝ) + 1))
  have heps_pos : 0 < eps := lt_min (by positivity) (by positivity)
  set Dtilde : ℝ → ℝ :=
    fun t ↦ Dstar t + A.indicator (fun _ ↦ eps) t - B.indicator (fun _ ↦ eps) t
  have hDstar_int := intervalIntegrable_of_admissible hT hDmax hDstar_adm
  obtain ⟨hIndA_int, hIndA_val⟩ :=
    intervalIntegral_indicator_const_of_subset_Icc hT hA_meas hA_sub (c := eps)
  obtain ⟨hIndB_int, hIndB_val⟩ :=
    intervalIntegral_indicator_const_of_subset_Icc hT hB_meas hB_sub (c := eps)
  have hDtilde_adm : IsAdmissibleDose Dtilde Dmax Dtotal T := by
    rw [isAdmissibleDose_iff]
    refine ⟨(hmeas.add (measurable_const.indicator hA_meas)).sub
      (measurable_const.indicator hB_meas), fun t ht ↦ ?_, ?_⟩
    · obtain ⟨h0, hle⟩ := hbdd t ht
      by_cases htA : t ∈ A
      · have htB : t ∉ B := Set.disjoint_left.mp hAB_disj htA
        simp only [Dtilde, Set.indicator_of_mem htA, Set.indicator_of_notMem htB, sub_zero]
        have heps_le1 : eps ≤ 1 / ((n : ℝ) + 1) := min_le_left _ _
        exact ⟨by linarith, by linarith [(hA_sub0 htA).2.2, heps_le1]⟩
      · by_cases htB : t ∈ B
        · simp only [Dtilde, Set.indicator_of_notMem htA, add_zero, Set.indicator_of_mem htB]
          have heps_le2 : eps ≤ 1 / ((m : ℝ) + 1) := min_le_right _ _
          exact ⟨by linarith [(hB_sub0 htB).2.2, heps_le2], by linarith⟩
        · simp only [Dtilde, Set.indicator_of_notMem htA, add_zero, Set.indicator_of_notMem htB,
            sub_zero]
          exact ⟨h0, hle⟩
    · simp only [Dtilde]
      rw [intervalIntegral.integral_sub (hDstar_int.add hIndA_int) hIndB_int,
        intervalIntegral.integral_add hDstar_int hIndA_int, hIndA_val, hIndB_val, hA_vol, hB_vol]
      linarith [(isAdmissibleDose_iff.mp hDstar_adm).2.2]
  have hPsiDstar_int := intervalIntegrable_mul_of_admissible hT hDmax hΨ_cont hDstar_adm
  obtain ⟨hIndAPsi_int, hIndAPsi_val⟩ :=
    intervalIntegral_indicator_mul_of_subset_Icc hT hΨ_cont hA_meas hA_sub (c := eps)
  obtain ⟨hIndBPsi_int, hIndBPsi_val⟩ :=
    intervalIntegral_indicator_mul_of_subset_Icc hT hΨ_cont hB_meas hB_sub (c := eps)
  have hPsiDtilde_eq : (fun t ↦ Ψ t * Dtilde t) =
      fun t ↦ Ψ t * Dstar t + A.indicator (fun s ↦ eps * Ψ s) t -
        B.indicator (fun s ↦ eps * Ψ s) t := by
    ext t
    by_cases htA : t ∈ A <;> by_cases htB : t ∈ B <;> simp [Dtilde, htA, htB] <;> ring
  have hPsi_Icc : MeasureTheory.IntegrableOn Ψ (Set.Icc 0 T) MeasureTheory.volume :=
    hΨ_cont.integrableOn_Icc
  have hA_gt : a * r < ∫ t in A, Ψ t := by
    have hPsi_A_on : MeasureTheory.IntegrableOn Ψ A MeasureTheory.volume :=
      hPsi_Icc.mono_set hA_sub
    have hconst_A_on : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ a) A MeasureTheory.volume :=
      MeasureTheory.integrableOn_const (hs := by rw [hA_vol]; exact ENNReal.ofReal_lt_top.ne)
    have hnonneg_A : 0 ≤ᵐ[MeasureTheory.volume.restrict A] (fun t ↦ Ψ t - a) := by
      rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' hA_meas]
      exact Filter.Eventually.of_forall fun t htA ↦ sub_nonneg.mpr (hA_sub0 htA).2.1.le
    have hpos_int : 0 < ∫ t in A, (Ψ t - a) := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnonneg_A
        (hPsi_A_on.sub hconst_A_on)]
      exact lt_of_lt_of_le (by rw [hA_vol]; exact ENNReal.ofReal_pos.mpr hr_pos)
        (MeasureTheory.measure_mono fun t htA ↦
          ⟨Function.mem_support.mpr (sub_ne_zero.mpr (hA_sub0 htA).2.1.ne'), htA⟩)
    rw [MeasureTheory.integral_sub hPsi_A_on hconst_A_on, MeasureTheory.setIntegral_const,
      smul_eq_mul, MeasureTheory.measureReal_def, hA_vol,
      ENNReal.toReal_ofReal hr_pos.le] at hpos_int
    linarith
  have hB_le : (∫ t in B, Ψ t) ≤ a * r := by
    have hPsi_B_on : MeasureTheory.IntegrableOn Ψ B MeasureTheory.volume :=
      hPsi_Icc.mono_set hB_sub
    have hmono := MeasureTheory.setIntegral_mono_on hPsi_B_on
      (MeasureTheory.integrableOn_const (hs := by rw [hB_vol]; exact ENNReal.ofReal_lt_top.ne))
      hB_meas fun t htB ↦ (hB_sub0 htB).2.1.le.trans hba
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, hB_vol,
      ENNReal.toReal_ofReal hr_pos.le] at hmono
    linarith
  have hgain : (∫ t in (0 : ℝ)..T, Ψ t * Dstar t) <
      ∫ t in (0 : ℝ)..T, Ψ t * Dtilde t := by
    rw [hPsiDtilde_eq, intervalIntegral.integral_sub (hPsiDstar_int.add hIndAPsi_int) hIndBPsi_int,
      intervalIntegral.integral_add hPsiDstar_int hIndAPsi_int, hIndAPsi_val, hIndBPsi_val]
    linarith [mul_pos heps_pos (sub_pos.mpr (lt_of_le_of_lt hB_le hA_gt))]
  exact absurd (hmax Dtilde hDtilde_adm) (not_le_of_gt hgain)

/-- Necessity of bang-bang structure for maximizing the radiation integral objective
`∫₀ᵀ Ψ(t) D(t) dt`: any admissible schedule `D*` attaining the global maximum of `∫₀ᵀ Ψ D`
for a continuous nonnegative radiosensitivity `Ψ` on `[0, T]` satisfies `IsBangBangScheduleAE`
with some switching threshold `λ ≥ 0`. -/
theorem bangBang_of_integral_isMax {Ψ Dstar : ℝ → ℝ} {Dmax Dtotal T : ℝ}
    (hT : 0 ≤ T) (hDmax : 0 < Dmax)
    (hΨ_cont : ContinuousOn Ψ (Set.Icc 0 T))
    (hΨ_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ Ψ t)
    (hDstar_adm : IsAdmissibleDose Dstar Dmax Dtotal T)
    (hmax : ∀ D, IsAdmissibleDose D Dmax Dtotal T →
      (∫ t in (0 : ℝ)..T, Ψ t * D t) ≤ ∫ t in (0 : ℝ)..T, Ψ t * Dstar t) :
    ∃ lam ≥ 0, IsBangBangScheduleAE Ψ Dstar Dmax lam T := by
  by_cases hslack : (∫ t in (0 : ℝ)..T, Dstar t) < Dtotal
  · exact ⟨0, le_rfl,
      bangBang_of_integral_isMax_slack hT hDmax hΨ_cont hΨ_nonneg hDstar_adm hmax hslack⟩
  obtain ⟨_, hbdd, _⟩ := isAdmissibleDose_iff.mp hDstar_adm
  let S_A : Set ℝ :=
    {c | 0 < MeasureTheory.volume (Set.Icc 0 T ∩ {t | c < Ψ t ∧ Dstar t < Dmax})}
  let S_B : Set ℝ :=
    {c | 0 < MeasureTheory.volume (Set.Icc 0 T ∩ {t | Ψ t < c ∧ 0 < Dstar t})}
  by_cases hSA : S_A.Nonempty
  · obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ hΨ_cont.abs
    have hbdd_SA : BddAbove S_A := by
      refine ⟨|Ψ t₀|, fun c hc ↦ ?_⟩
      have hne : (Set.Icc 0 T ∩ {t | c < Ψ t ∧ Dstar t < Dmax}).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        simp [S_A, hempty] at hc
      obtain ⟨t, ht, hlt, _⟩ := hne
      exact hlt.le.trans ((le_abs_self (Ψ t)).trans (ht₀ ht))
    set lam₀ : ℝ := sSup S_A
    set lam : ℝ := max 0 lam₀
    have hlam_not_SA : lam ∉ S_A := by
      intro hmem
      have hunion : Set.Icc 0 T ∩ {t | lam < Ψ t ∧ Dstar t < Dmax} =
          ⋃ n : ℕ, Set.Icc 0 T ∩ {t | lam + 1 / ((n : ℝ) + 1) < Ψ t ∧ Dstar t < Dmax} := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_iUnion]
        constructor
        · rintro ⟨ht, hc, hlt⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hc)
          exact ⟨n, ht, by linarith, hlt⟩
        · rintro ⟨n, ht, hc, hlt⟩
          have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact ⟨ht, by linarith, hlt⟩
      obtain ⟨n, hn⟩ := exists_nat_pos_volume_iUnion (by rwa [← hunion])
      have hle_lam : lam + 1 / ((n : ℝ) + 1) ≤ lam :=
        (le_csSup hbdd_SA hn).trans (le_max_right 0 lam₀)
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hlam_not_SB : lam ∉ S_B := by
      rcases le_or_gt lam₀ 0 with hle0 | hpos0
      · intro hmem
        dsimp only [S_B, lam] at hmem
        rw [max_eq_left hle0] at hmem
        change 0 < MeasureTheory.volume (Set.Icc 0 T ∩ {t | Ψ t < 0 ∧ 0 < Dstar t}) at hmem
        rw [volume_Icc_inter_neg_eq_zero hΨ_nonneg] at hmem
        exact lt_irrefl _ hmem
      · have hlam_eq : lam = lam₀ := max_eq_right hpos0.le
        intro hmem
        have hunion : Set.Icc 0 T ∩ {t | Ψ t < lam ∧ 0 < Dstar t} =
            ⋃ n : ℕ, Set.Icc 0 T ∩ {t | Ψ t < lam - 1 / ((n : ℝ) + 1) ∧ 0 < Dstar t} := by
          ext t
          simp only [Set.mem_inter_iff, Set.mem_iUnion]
          constructor
          · rintro ⟨ht, hlt, h0⟩
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
            exact ⟨n, ht, by linarith, h0⟩
          · rintro ⟨n, ht, hlt, h0⟩
            have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            exact ⟨ht, by linarith, h0⟩
        obtain ⟨n, hn⟩ := exists_nat_pos_volume_iUnion (by rwa [← hunion])
        have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨a, ha_mem, hab⟩ := exists_lt_of_lt_csSup hSA (by linarith [hlam_eq] :
          lam - 1 / ((n : ℝ) + 1) < sSup S_A)
        linarith [bangBang_separation hT hDmax hΨ_cont hDstar_adm hmax ha_mem hn]
    refine ⟨lam, le_max_left 0 lam₀, bangBang_of_null_sets hbdd
      (by by_contra hne; exact hlam_not_SA (pos_iff_ne_zero.mpr hne))
      (by by_contra hne; exact hlam_not_SB (pos_iff_ne_zero.mpr hne))⟩
  · exact ⟨0, le_rfl, bangBang_of_null_sets hbdd
      (by by_contra hne; exact hSA ⟨0, pos_iff_ne_zero.mpr hne⟩)
      (volume_Icc_inter_neg_eq_zero hΨ_nonneg)⟩

/-- Theorem 4.4 (necessity direction): for continuous nonnegative radiosensitivity `Ψ(t) ≥ 0`
on `[0, T]`, any admissible dose schedule `D*(t)` minimizing the terminal tumor volume
`V(T) = V₀ exp(-∫₀ᵀ Ψ(t) D(t) dt)` over all admissible schedules is of bang-bang type
almost everywhere on `[0, T]` with some threshold `λ ≥ 0`. -/
theorem radiation_optimal_isBangBangAE {Ψ Dstar : ℝ → ℝ} {V0 Dmax Dtotal T : ℝ}
    (hT : 0 ≤ T) (hV0 : 0 < V0) (hDmax : 0 < Dmax)
    (hΨ_cont : ContinuousOn Ψ (Set.Icc 0 T))
    (hΨ_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ Ψ t)
    (hDstar_adm : IsAdmissibleDose Dstar Dmax Dtotal T)
    (hmin : ∀ D, IsAdmissibleDose D Dmax Dtotal T →
      V0 * Real.exp (-∫ t in (0 : ℝ)..T, Ψ t * Dstar t) ≤
        V0 * Real.exp (-∫ t in (0 : ℝ)..T, Ψ t * D t)) :
    ∃ lam ≥ 0, IsBangBangScheduleAE Ψ Dstar Dmax lam T := by
  refine bangBang_of_integral_isMax hT hDmax hΨ_cont hΨ_nonneg hDstar_adm fun D hD ↦ ?_
  have hexp := le_of_mul_le_mul_left (hmin D hD) hV0
  have hneg := Real.exp_le_exp.mp hexp
  linarith

/-- Specialization of Theorem 4.4 necessity to the periodic circadian radiosensitivity
`Ψ(t) = α + β sin(2π t / τ)` (`τ ≠ 0`), also recording `τ`-periodicity of `Ψ`. -/
theorem radiation_periodic_optimal_isBangBangAE {alpha beta tau : ℝ}
    {Dstar : ℝ → ℝ} {V0 Dmax Dtotal T : ℝ}
    (htau : tau ≠ 0) (hT : 0 ≤ T) (hV0 : 0 < V0) (hDmax : 0 < Dmax)
    (hΨ_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ periodicRadiosensitivity alpha beta tau t)
    (hDstar_adm : IsAdmissibleDose Dstar Dmax Dtotal T)
    (hmin : ∀ D, IsAdmissibleDose D Dmax Dtotal T →
      V0 * Real.exp (-∫ t in (0 : ℝ)..T, periodicRadiosensitivity alpha beta tau t * Dstar t) ≤
        V0 * Real.exp (-∫ t in (0 : ℝ)..T, periodicRadiosensitivity alpha beta tau t * D t)) :
    Function.Periodic (periodicRadiosensitivity alpha beta tau) tau ∧
      ∃ lam ≥ 0,
        IsBangBangScheduleAE (periodicRadiosensitivity alpha beta tau) Dstar Dmax lam T := by
  have hΨ_cont : ContinuousOn (periodicRadiosensitivity alpha beta tau) (Set.Icc 0 T) := by
    rw [periodicRadiosensitivity_def]
    fun_prop
  exact ⟨periodicRadiosensitivity_periodic alpha beta htau,
    radiation_optimal_isBangBangAE hT hV0 hDmax hΨ_cont hΨ_nonneg hDstar_adm hmin⟩

/-- Inactive-budget saturation: when the total dose budget satisfies `T D_max ≤ D_total` and
`Ψ(t) > 0` on `[0, T]`, any optimal admissible dose schedule satisfies `D*(t) = D_max`
almost everywhere on `[0, T]`. -/
theorem radiation_optimal_eq_Dmax_of_budget_ge {Ψ Dstar : ℝ → ℝ} {V0 Dmax Dtotal T : ℝ}
    (hT : 0 ≤ T) (hV0 : 0 < V0) (hDmax : 0 < Dmax) (hbudget : T * Dmax ≤ Dtotal)
    (hΨ_cont : ContinuousOn Ψ (Set.Icc 0 T))
    (hΨ_pos : ∀ t ∈ Set.Icc 0 T, 0 < Ψ t)
    (hDstar_adm : IsAdmissibleDose Dstar Dmax Dtotal T)
    (hmin : ∀ D, IsAdmissibleDose D Dmax Dtotal T →
      V0 * Real.exp (-∫ t in (0 : ℝ)..T, Ψ t * Dstar t) ≤
        V0 * Real.exp (-∫ t in (0 : ℝ)..T, Ψ t * D t)) :
    Dstar =ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 T)] fun _ ↦ Dmax := by
  let Dconst : ℝ → ℝ := fun _ ↦ Dmax
  have hDconst_adm : IsAdmissibleDose Dconst Dmax Dtotal T := by
    rw [isAdmissibleDose_iff]
    refine ⟨measurable_const, fun _ _ ↦ ⟨hDmax.le, le_rfl⟩, ?_⟩
    simpa [Dconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hbudget
  have hint_le : (∫ t in (0 : ℝ)..T, Ψ t * Dconst t) ≤ ∫ t in (0 : ℝ)..T, Ψ t * Dstar t := by
    linarith [Real.exp_le_exp.mp (le_of_mul_le_mul_left (hmin Dconst hDconst_adm) hV0)]
  have hPsiDconst_on := integrableOn_mul_of_continuousOn_admissible hDmax hΨ_cont hDconst_adm
  have hPsiDstar_on := integrableOn_mul_of_continuousOn_admissible hDmax hΨ_cont hDstar_adm
  have heq : (fun t ↦ Ψ t * (Dmax - Dstar t)) = fun t ↦ Ψ t * Dconst t - Ψ t * Dstar t := by
    ext t; simp [Dconst]; ring
  have hdiff_on : MeasureTheory.IntegrableOn (fun t ↦ Ψ t * (Dmax - Dstar t)) (Set.Icc 0 T)
      MeasureTheory.volume := heq ▸ hPsiDconst_on.sub hPsiDstar_on
  have hdiff_nonneg :
      0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 T)] fun t ↦ Ψ t * (Dmax - Dstar t) := by
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun t ht ↦
      mul_nonneg (hΨ_pos t ht).le (sub_nonneg.mpr ((isAdmissibleDose_iff.mp hDstar_adm).2.1 t ht).2)
  have hdiff_int_eq : (∫ t in Set.Icc 0 T, Ψ t * (Dmax - Dstar t)) =
      (∫ t in (0 : ℝ)..T, Ψ t * Dconst t) - ∫ t in (0 : ℝ)..T, Ψ t * Dstar t := by
    rw [heq, MeasureTheory.integral_sub hPsiDconst_on hPsiDstar_on,
      MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT]
  have hint_diff_zero : (∫ t in Set.Icc 0 T, Ψ t * (Dmax - Dstar t)) = 0 :=
    le_antisymm (by rw [hdiff_int_eq]; linarith)
      (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun t ht ↦
        mul_nonneg (hΨ_pos t ht).le
          (sub_nonneg.mpr ((isAdmissibleDose_iff.mp hDstar_adm).2.1 t ht).2))
  have hae_zero :
      (fun t ↦ Ψ t * (Dmax - Dstar t)) =ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 T)] 0 :=
    (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_on).mp hint_diff_zero
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Icc] at hae_zero ⊢
  filter_upwards [hae_zero] with t ht_eq ht_mem
  rcases mul_eq_zero.mp (ht_eq ht_mem) with hpsi0 | hsub0
  · exact absurd hpsi0 (hΨ_pos t ht_mem).ne'
  · linarith

/-- Non-vacuity witness for Theorem 4.4: for `(α, β, τ, T, D_max, D_total) = (1, 1, 1, 1, 1, 1/2)`,
the half-period bang-bang schedule `D*(t) = 1` for `t < 1/2` and `0` otherwise is admissible,
minimizes `V(T) = V₀ exp(-∫₀¹ Ψ(t) D(t) dt)` over all admissible schedules for every `V₀ > 0`, and
satisfies `IsBangBangScheduleAE` with `λ = 1`. -/
theorem exists_optimal_periodic_bangBang_witness :
    let Ψ := periodicRadiosensitivity 1 1 1
    let Dstar : ℝ → ℝ := fun t ↦ if t < (1 : ℝ) / 2 then 1 else 0
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Ψ t) ∧
      IsAdmissibleDose Dstar 1 (1 / 2) 1 ∧
      (∀ V0 : ℝ, 0 < V0 → ∀ D, IsAdmissibleDose D 1 (1 / 2) 1 →
        V0 * Real.exp (-∫ t in (0 : ℝ)..1, Ψ t * Dstar t) ≤
          V0 * Real.exp (-∫ t in (0 : ℝ)..1, Ψ t * D t)) ∧
      IsBangBangScheduleAE Ψ Dstar 1 1 1 := by
  dsimp only
  set Ψ := periodicRadiosensitivity 1 1 1
  set Dstar : ℝ → ℝ := fun t ↦ if t < (1 : ℝ) / 2 then 1 else 0
  obtain ⟨hbb, hDstar_int, hDstar_tot⟩ :=
    exists_periodic_bangBangSchedule_halfPeriod (alpha := 1) (beta := 1) (tau := 1) (Dmax := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hDstar_tot' : (∫ t in (0 : ℝ)..1, Dstar t) = 1 / 2 := by
    simpa only [one_mul] using hDstar_tot
  have hPsi_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Ψ t := by
    intro t _
    dsimp only [Ψ]
    rw [periodicRadiosensitivity_apply, one_mul]
    linarith [Real.neg_one_le_sin (2 * Real.pi * t / 1)]
  have hDstar_adm : IsAdmissibleDose Dstar 1 (1 / 2) 1 := by
    rw [isAdmissibleDose_iff]
    refine ⟨measurable_const.ite measurableSet_Iio measurable_const, fun t _ ↦ ?_, ?_⟩
    · dsimp only [Dstar]
      split_ifs <;> norm_num
    · linarith [hDstar_tot']
  have hPsi_cont : ContinuousOn Ψ (Set.Icc 0 1) := by
    dsimp only [Ψ]
    rw [periodicRadiosensitivity_def]
    fun_prop
  refine ⟨hPsi_nonneg, hDstar_adm, fun V0 hV0 D hD ↦ ?_, hbb.toAE⟩
  have hD_int := intervalIntegrable_of_admissible (by norm_num) (by norm_num) hD
  have hPsiDstar_int :=
    intervalIntegrable_mul_of_admissible (by norm_num) (by norm_num) hPsi_cont hDstar_adm
  have hPsiD_int :=
    intervalIntegrable_mul_of_admissible (by norm_num) (by norm_num) hPsi_cont hD
  obtain ⟨_, hD_bdd, hD_tot⟩ := isAdmissibleDose_iff.mp hD
  have hint_le := bangBang_integral_ge (Psi := Ψ) (Dstar := Dstar) (D := D)
    (Dmax := 1) (lam := 1) (Dtotal := 1 / 2) (T := 1)
    (by norm_num) (by norm_num) hbb hD_bdd hDstar_int hD_int hPsiDstar_int hPsiD_int
    hDstar_tot' hD_tot
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hint_le)) hV0.le

end RadiationOptimization

end Papers.arxiv_2512_21620
