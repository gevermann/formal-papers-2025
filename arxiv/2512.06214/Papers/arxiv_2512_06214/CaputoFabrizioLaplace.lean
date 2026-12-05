module

/- Source paper attribution (adapted work):
   Title: A Front Fixing Crank-Nicolson Finite Deference for the American Put Options Model
   Creators: Z. I. Ali, M. A. Abebe
   Source: arXiv:2512.06214 (2025-12-05), https://arxiv.org/abs/2512.06214
   Copyright: Copyright © 2025 Z. I. Ali, M. A. Abebe
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Papers.arxiv_2512_06214.CaputoFabrizio
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Laplace Transform of the Caputo–Fabrizio Fractional Derivative

Formalization of the Laplace transform identity for the Caputo–Fabrizio derivative (Section 2.2,
line 207) of Z. I. Ali and M. A. Abebe,
*A Front Fixing Crank-Nicolson Finite Deference for the American Put Options Model*
(`arXiv:2512.06214`).
-/

namespace Papers.arxiv_2512_06214

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

private lemma hasDerivAt_cf_exp_antideriv (c s : ℝ) (hcs : 0 < s + c) (u : ℝ) :
    HasDerivAt (fun t ↦ -(Real.exp (-(s + c) * t) / (s + c))) (Real.exp (-(s + c) * u)) u := by
  have h1 : HasDerivAt (fun t ↦ -(s + c) * t) (-(s + c)) u := by
    simpa using (hasDerivAt_id u).const_mul (-(s + c))
  convert ((h1.exp).div_const (s + c)).neg using 1
  field_simp [hcs.ne']

private lemma inner_laplace_cf_integral {c s u : ℝ} (hcs : 0 < s + c) :
    ∫ t in Ioi u, Real.exp (-(s + c) * t) = Real.exp (-(s + c) * u) / (s + c) := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hcs)]
  field_simp [hcs.ne']

private lemma integrability_laplace_cf_prod {α s M γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hM : 0 ≤ M) (hγ : max γ 0 < s) {f' : ℝ → ℝ} (hf'_cont : ContinuousOn f' (Ici 0))
    (hf'_bound : ∀ u ≥ 0, |f' u| ≤ M * Real.exp (γ * u)) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      Real.exp (-s * p.1) * (caputoFabrizioKernel α p.1 p.2 * f' p.2))
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < p.1} := by
  set c := α / (1 - α)
  have hc : 0 < c := div_pos hα0 (sub_pos.mpr hα1)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hs_pos : 0 < s := (le_max_right γ 0).trans_lt hγ
  have hγs : γ < s := (le_max_left γ 0).trans_lt hγ
  have hcs : 0 < s + c := by linarith
  have hsγ : 0 < s - γ := sub_pos.mpr hγs
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < p.1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst))
  have hmeas_f' : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f' p.2) (volume.restrict S) := by
    have hsub : S ⊆ univ ×ˢ Ici (0 : ℝ) := fun p hp ↦ ⟨trivial, hp.2.1.le⟩
    have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦ f' p.2) (univ ×ˢ Ici (0 : ℝ)) :=
      hf'_cont.comp continuous_snd.continuousOn (fun p hp ↦ hp.2)
    exact (hcomp.mono hsub).aestronglyMeasurable hS_meas
  have hmeas_g : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      Real.exp (-s * p.1) * (caputoFabrizioKernel α p.1 p.2 * f' p.2)) (volume.restrict S) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        Real.exp (-s * p.1) * caputoFabrizioKernel α p.1 p.2) := by
      simp only [caputoFabrizioKernel_def]
      fun_prop
    refine (hcont.aestronglyMeasurable.mul hmeas_f').congr ?_
    filter_upwards with p; simp [mul_assoc]
  set B : ℝ × ℝ → ℝ := fun p ↦ (M / (1 - α)) * Real.exp (-(s + c) * p.1) * Real.exp ((γ + c) * p.2)
  have hB_int : IntegrableOn B S := by
    have hB_int_half : IntegrableOn (fun u : ℝ ↦
        (M / ((1 - α) * (s + c))) * Real.exp (-(s - γ) * u)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hsγ) 0).const_mul _
    have hB_prod :
        Integrable (fun p : ℝ × ℝ ↦ if p ∈ S then B p else (0 : ℝ)) (volume.prod volume) := by
      refine (MeasureTheory.integrable_prod_iff' ?_).mpr ⟨?_, ?_⟩
      · have hB_ind : AEStronglyMeasurable (S.indicator B) (volume.prod volume) :=
          AEStronglyMeasurable.indicator (by dsimp only [B]; fun_prop) hS_meas
        refine hB_ind.congr ?_
        filter_upwards with p; simp [Set.indicator_apply]
      · filter_upwards with u
        by_cases hu : 0 < u
        · have hsub_eq : (fun t : ℝ ↦ if (t, u) ∈ S then B (t, u) else (0 : ℝ)) =
              Set.indicator (Ioi u) (fun t ↦ ((M / (1 - α)) * Real.exp ((γ + c) * u)) *
                Real.exp (-(s + c) * t)) := by
            ext t
            simp only [S, Set.mem_ofPred_eq, Set.indicator_apply, Set.mem_Ioi]
            split_ifs with h1 h2 h2
            · dsimp only [B]; ring
            · exfalso; exact h2 h1.2.2
            · exfalso; exact h1 ⟨hu.trans h2, hu, h2⟩
            · rfl
          rw [hsub_eq, integrable_indicator_iff measurableSet_Ioi]
          exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hcs) u).const_mul _
        · have hzero : (fun t : ℝ ↦ if (t, u) ∈ S then B (t, u) else (0 : ℝ)) = 0 := by
            ext t; simp [S, hu]
          rw [hzero]; exact integrable_zero ℝ ℝ volume
      · have hnorm_bound : ∀ u : ℝ,
            ∫ t : ℝ, ‖if (t, u) ∈ S then B (t, u) else (0 : ℝ)‖ =
              if 0 < u then (M / ((1 - α) * (s + c))) * Real.exp (-(s - γ) * u) else 0 := by
          intro u
          by_cases hu : 0 < u
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hu)]
            have heq : (fun t : ℝ ↦ ‖if (t, u) ∈ S then B (t, u) else (0 : ℝ)‖) =
                Set.indicator (Ioi u) (fun t ↦ ((M / (1 - α)) * Real.exp ((γ + c) * u)) *
                  Real.exp (-(s + c) * t)) := by
              ext t
              simp only [S, Set.mem_ofPred_eq, Set.indicator_apply, Set.mem_Ioi]
              split_ifs with h1 h2 h2
              · rw [Real.norm_of_nonneg (by dsimp only [B]; positivity)]; dsimp only [B]; ring
              · exfalso; exact h2 h1.2.2
              · exfalso; exact h1 ⟨hu.trans h2, hu, h2⟩
              · simp
            rw [heq, integral_indicator measurableSet_Ioi, integral_const_mul,
              inner_laplace_cf_integral hcs]
            have hexp : Real.exp ((γ + c) * u) * Real.exp (-(s + c) * u) =
                Real.exp (-(s - γ) * u) := by
              rw [← Real.exp_add]; congr 1; ring
            calc (M / (1 - α)) * Real.exp ((γ + c) * u) * (Real.exp (-(s + c) * u) / (s + c))
                = (M / ((1 - α) * (s + c))) *
                    (Real.exp ((γ + c) * u) * Real.exp (-(s + c) * u)) := by
                  field_simp [h1α.ne', hcs.ne']
              _ = (M / ((1 - α) * (s + c))) * Real.exp (-(s - γ) * u) := by rw [hexp]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hu)]
            have hzero : ∀ t : ℝ, ‖if (t, u) ∈ S then B (t, u) else (0 : ℝ)‖ = 0 := fun t ↦ by
              simp [S, hu]
            simp_rw [hzero]; simp
        simp_rw [hnorm_bound]
        have heq_ind : (fun u : ℝ ↦
            if 0 < u then (M / ((1 - α) * (s + c))) * Real.exp (-(s - γ) * u) else 0) =
            Set.indicator (Ioi 0)
              (fun u ↦ (M / ((1 - α) * (s + c))) * Real.exp (-(s - γ) * u)) := by
          ext u; simp [Set.indicator_apply]
        rw [heq_ind, integrable_indicator_iff measurableSet_Ioi]
        exact hB_int_half
    have hB_ind : Integrable (S.indicator B) volume := by
      rw [Measure.volume_eq_prod]
      convert hB_prod using 1
      ext p; simp [Set.indicator_apply]
    exact (integrable_indicator_iff hS_meas).mp hB_ind
  refine Integrable.mono' hB_int hmeas_g ?_
  filter_upwards [ae_restrict_mem hS_meas] with p hp
  rcases hp with ⟨_, hu_pos, _⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (caputoFabrizioKernel_nonneg hα1 p.1 p.2)]
  calc Real.exp (-s * p.1) * (caputoFabrizioKernel α p.1 p.2 * |f' p.2|)
      ≤ Real.exp (-s * p.1) * (caputoFabrizioKernel α p.1 p.2 * (M * Real.exp (γ * p.2))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hf'_bound p.2 hu_pos.le) (caputoFabrizioKernel_nonneg hα1 p.1 p.2))
          (Real.exp_pos _).le
    _ = B p := by
        dsimp only [B, caputoFabrizioKernel_def]
        have hexp : Real.exp (-s * p.1) * Real.exp (-c * (p.1 - p.2)) * Real.exp (γ * p.2) =
            Real.exp (-(s + c) * p.1) * Real.exp ((γ + c) * p.2) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc Real.exp (-s * p.1) * ((1 / (1 - α)) * Real.exp (-c * (p.1 - p.2)) *
              (M * Real.exp (γ * p.2)))
            = (M / (1 - α)) * (Real.exp (-s * p.1) * Real.exp (-c * (p.1 - p.2)) *
                Real.exp (γ * p.2)) := by ring
          _ = (M / (1 - α)) * (Real.exp (-(s + c) * p.1) * Real.exp ((γ + c) * p.2)) := by
                rw [hexp]
          _ = (M / (1 - α)) * Real.exp (-(s + c) * p.1) * Real.exp ((γ + c) * p.2) := by ring

private lemma integral_laplace_deriv_eq {s M γ : ℝ} (hγ : max γ 0 < s)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn (deriv f) (Ici 0))
    (hf_diff : ∀ u ≥ 0, DifferentiableAt ℝ f u)
    (hf_bound : ∀ u ≥ 0, |f u| ≤ M * Real.exp (γ * u) ∧ |deriv f u| ≤ M * Real.exp (γ * u)) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * deriv f u =
      s * (∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * f u) - f 0 := by
  have hsγ : 0 < s - γ := sub_pos.mpr ((le_max_left γ 0).trans_lt hγ)
  have hint_deriv : IntegrableOn (fun u ↦ Real.exp (-s * u) * deriv f u) (Ioi 0) := by
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hsγ) 0).const_mul M) ?_ ?_
    · refine ((by fun_prop : Continuous fun u ↦ Real.exp (-s * u)).aestronglyMeasurable.mul
        ((hf_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-s * u) * |deriv f u|
          ≤ Real.exp (-s * u) * (M * Real.exp (γ * u)) :=
            mul_le_mul_of_nonneg_left (hf_bound u hu.le).2 (Real.exp_pos _).le
        _ = M * Real.exp (-(s - γ) * u) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hint_f : IntegrableOn (fun u ↦ Real.exp (-s * u) * f u) (Ioi 0) := by
    have hf_cont0 : ContinuousOn f (Ici 0) := fun x hx ↦
      (hf_diff x hx).continuousAt.continuousWithinAt
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hsγ) 0).const_mul M) ?_ ?_
    · refine ((by fun_prop : Continuous fun u ↦ Real.exp (-s * u)).aestronglyMeasurable.mul
        ((hf_cont0.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-s * u) * |f u|
          ≤ Real.exp (-s * u) * (M * Real.exp (γ * u)) :=
            mul_le_mul_of_nonneg_left (hf_bound u hu.le).1 (Real.exp_pos _).le
        _ = M * Real.exp (-(s - γ) * u) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have h_tendsto_lhs : Tendsto (fun T : ℝ ↦ ∫ u in (0 : ℝ)..T, Real.exp (-s * u) * deriv f u)
      atTop (𝓝 (∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * deriv f u)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint_deriv tendsto_id
  have h_tendsto_f : Tendsto (fun T : ℝ ↦ ∫ u in (0 : ℝ)..T, Real.exp (-s * u) * f u)
      atTop (𝓝 (∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * f u)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint_f tendsto_id
  have h_tendsto_bdry : Tendsto (fun T : ℝ ↦ Real.exp (-s * T) * f T) atTop (𝓝 0) := by
    have h0 : Tendsto (fun T : ℝ ↦ M * Real.exp (-(s - γ) * T)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hsγ))).const_mul M
      simpa using this
    have hexp : ∀ T : ℝ, Real.exp (-s * T) * (M * Real.exp (γ * T)) =
        M * Real.exp (-(s - γ) * T) := fun T ↦ by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h0.neg) h0 ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have hb := (abs_le.mp (hf_bound T hT).1).1
      rw [show -(M * Real.exp ((γ - s) * T)) = Real.exp (-s * T) * (-(M * Real.exp (γ * T))) from
        by rw [mul_neg, hexp]; congr 3; ring]
      exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      rw [← hexp T]
      exact mul_le_mul_of_nonneg_left (abs_le.mp (hf_bound T hT).1).2 (Real.exp_pos _).le
  have h_ibp : ∀ T ≥ (0 : ℝ), ∫ u in (0 : ℝ)..T, Real.exp (-s * u) * deriv f u =
      (Real.exp (-s * T) * f T - f 0) + s * ∫ u in (0 : ℝ)..T, Real.exp (-s * u) * f u := by
    intro T hT
    have heq_f : ∀ u ∈ uIcc 0 T,
        HasDerivAt (fun x ↦ Real.exp (-s * x) * f x)
          ((-s * Real.exp (-s * u)) * f u + Real.exp (-s * u) * deriv f u) u := by
      intro u hu
      rw [uIcc_of_le hT] at hu
      have h1 : HasDerivAt (fun x ↦ Real.exp (-s * x)) (-s * Real.exp (-s * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-s)).exp
      exact h1.mul (hf_diff u hu.1).hasDerivAt
    have hif1 : IntervalIntegrable (fun u ↦ Real.exp (-s * u) * f u) volume 0 T := by
      have hf_cont0 : ContinuousOn f (Ici 0) := fun x hx ↦
        (hf_diff x hx).continuousAt.continuousWithinAt
      exact ((by fun_prop : Continuous fun u ↦ Real.exp (-s * u)).continuousOn.mul
        (hf_cont0.mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self))).intervalIntegrable
    have hif2 : IntervalIntegrable (fun u ↦ (-s * Real.exp (-s * u)) * f u) volume 0 T := by
      simpa only [mul_assoc] using hif1.const_mul (-s)
    have hif3 : IntervalIntegrable (fun u ↦ Real.exp (-s * u) * deriv f u) volume 0 T :=
      ((by fun_prop : Continuous fun u ↦ Real.exp (-s * u)).continuousOn.mul
        (hf_cont.mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self))).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt heq_f (hif2.add hif3)
    simp only [mul_zero, Real.exp_zero, one_mul] at hftc
    rw [intervalIntegral.integral_add hif2 hif3] at hftc
    have hif2' : ∫ u in (0 : ℝ)..T, (-s * Real.exp (-s * u)) * f u =
        -s * ∫ u in (0 : ℝ)..T, Real.exp (-s * u) * f u := by
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    rw [hif2'] at hftc
    linarith
  have h_tendsto_rhs : Tendsto (fun T : ℝ ↦
      (Real.exp (-s * T) * f T - f 0) + s * ∫ u in (0 : ℝ)..T, Real.exp (-s * u) * f u)
      atTop (𝓝 ((0 - f 0) + s * ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * f u)) :=
    (h_tendsto_bdry.sub_const _).add (h_tendsto_f.const_mul s)
  have h_eq : Tendsto (fun T : ℝ ↦ ∫ u in (0 : ℝ)..T, Real.exp (-s * u) * deriv f u)
      atTop (𝓝 ((0 - f 0) + s * ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * f u)) :=
    h_tendsto_rhs.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      exact (h_ibp T hT).symm)
  have hlim := tendsto_nhds_unique h_tendsto_lhs h_eq
  linarith

/-- **Laplace transform of the Caputo–Fabrizio derivative** (Section 2.2, line 207):
for `0 < α < 1`, a $C^1$ function `f` on `[0, ∞)` with exponential growth bound `M * exp (γ * t)`
on `f` and `deriv f`, and `max γ 0 < s`:
`∫ t in Ioi 0, exp (-s * t) * caputoFabrizioDeriv α f t =
  (s * ∫ t in Ioi 0, exp (-s * t) * f t - f 0) / ((1 - α) * s + α)`. -/
theorem laplace_caputoFabrizioDeriv {α s M γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hM : 0 ≤ M) (hγ : max γ 0 < s) {f : ℝ → ℝ}
    (hf_diff : ∀ u ≥ 0, DifferentiableAt ℝ f u)
    (hf_cont : ContinuousOn (deriv f) (Ici 0))
    (hf_bound : ∀ u ≥ 0, |f u| ≤ M * Real.exp (γ * u) ∧ |deriv f u| ≤ M * Real.exp (γ * u)) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * caputoFabrizioDeriv α f t =
      (s * (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t) - f 0) / ((1 - α) * s + α) := by
  set c := α / (1 - α)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hc : 0 < c := div_pos hα0 h1α
  have hs_pos : 0 < s := (le_max_right γ 0).trans_lt hγ
  have hcs : 0 < s + c := by linarith
  have hden : (1 - α) * s + α ≠ 0 := by
    have : (1 - α) * s + α = (1 - α) * (s + c) := by dsimp only [c]; field_simp
    rw [this]; exact mul_ne_zero h1α.ne' hcs.ne'
  have hint_prod := integrability_laplace_cf_prod hα0 hα1 hM hγ hf_cont
    (fun u hu ↦ (hf_bound u hu).2)
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < p.1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst))
  set F : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (-s * p.1) * (caputoFabrizioKernel α p.1 p.2 * deriv f p.2)
  have hF_int : Integrable (fun p : ℝ × ℝ ↦ if p ∈ S then F p else 0) (volume.prod volume) := by
    have hF_ind : Integrable (S.indicator F) volume :=
      (integrable_indicator_iff hS_meas).mpr hint_prod
    rw [← Measure.volume_eq_prod]
    convert hF_ind using 1
    ext p; simp [Set.indicator_apply]
  have h_swap :
      (∫ t : ℝ, ∫ u : ℝ, if (t, u) ∈ S then F (t, u) else 0) =
        ∫ u : ℝ, ∫ t : ℝ, if (t, u) ∈ S then F (t, u) else 0 := by
    rw [← MeasureTheory.integral_prod _ hF_int, ← MeasureTheory.integral_prod_symm _ hF_int]
  have h_lhs :
      (∫ t : ℝ, ∫ u : ℝ, if (t, u) ∈ S then F (t, u) else 0) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * caputoFabrizioDeriv α f t := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [Set.indicator_apply, Set.mem_Ioi]
    by_cases ht : 0 < t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
      have heq_u : (fun u : ℝ ↦ if (t, u) ∈ S then F (t, u) else 0) =
          Set.indicator (Ioo 0 t) (fun u ↦ F (t, u)) := by
        ext u; simp [S, Set.indicator_apply, ht]
      rw [heq_u, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.le, caputoFabrizioDeriv_eq_intervalIntegral ht.le,
        ← intervalIntegral.integral_const_mul]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
      have hzero : ∀ u : ℝ, (if (t, u) ∈ S then F (t, u) else 0) = 0 := fun u ↦ by simp [S, ht]
      simp_rw [hzero]; simp
  have h_rhs :
      (∫ u : ℝ, ∫ t : ℝ, if (t, u) ∈ S then F (t, u) else 0) =
        (1 / ((1 - α) * s + α)) * ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * deriv f u := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [Set.indicator_apply, Set.mem_Ioi]
    by_cases hu : 0 < u
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hu)]
      have heq_t : (fun t : ℝ ↦ if (t, u) ∈ S then F (t, u) else 0) =
          Set.indicator (Ioi u) (fun t ↦
            ((1 / (1 - α)) * Real.exp (c * u) * deriv f u) * Real.exp (-(s + c) * t)) := by
        ext t
        simp only [S, Set.mem_ofPred_eq, Set.indicator_apply, Set.mem_Ioi]
        split_ifs with h1 h2 h2
        · dsimp only [F, caputoFabrizioKernel_def]
          have hexp : Real.exp (-s * t) * Real.exp (-c * (t - u)) =
              Real.exp (c * u) * Real.exp (-(s + c) * t) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc Real.exp (-s * t) * ((1 / (1 - α)) * Real.exp (-c * (t - u)) * deriv f u)
              = (1 / (1 - α)) * deriv f u * (Real.exp (-s * t) * Real.exp (-c * (t - u))) := by ring
            _ = (1 / (1 - α)) * deriv f u * (Real.exp (c * u) * Real.exp (-(s + c) * t)) := by
                  rw [hexp]
            _ = (1 / (1 - α)) * Real.exp (c * u) * deriv f u * Real.exp (-(s + c) * t) := by ring
        · exfalso; exact h2 h1.2.2
        · exfalso; exact h1 ⟨hu.trans h2, hu, h2⟩
        · rfl
      rw [heq_t, integral_indicator measurableSet_Ioi, integral_const_mul,
        inner_laplace_cf_integral hcs]
      have hexp2 : Real.exp (c * u) * Real.exp (-(s + c) * u) = Real.exp (-s * u) := by
        rw [← Real.exp_add]; congr 1; ring
      have hden_eq : (1 - α) * (s + c) = (1 - α) * s + α := by
        dsimp only [c]; field_simp
      calc (1 / (1 - α)) * Real.exp (c * u) * deriv f u * (Real.exp (-(s + c) * u) / (s + c))
          = (1 / ((1 - α) * (s + c))) *
              ((Real.exp (c * u) * Real.exp (-(s + c) * u)) * deriv f u) := by
                field_simp [h1α.ne', hcs.ne']
        _ = (1 / ((1 - α) * s + α)) * (Real.exp (-s * u) * deriv f u) := by
              rw [hexp2, hden_eq]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hu)]
      have hzero : ∀ t : ℝ, (if (t, u) ∈ S then F (t, u) else 0) = 0 := fun t ↦ by simp [S, hu]
      simp_rw [hzero]; simp
  rw [← h_lhs, h_swap, h_rhs, integral_laplace_deriv_eq hγ hf_cont hf_diff hf_bound]
  ring

/-- Unconditional non-degenerate witness instantiating `laplace_caputoFabrizioDeriv` on
`f(t) = Real.exp (-t)` with `α = 1 / 2`, `M = 1`, `γ = 0`, and `s = 1`, where
`deriv f ≠ 0` and `f 0 = 1`. -/
theorem laplace_caputoFabrizioDeriv_witness :
    ∫ t in Ioi (0 : ℝ),
      Real.exp (-(1 : ℝ) * t) * caputoFabrizioDeriv (1 / 2) (fun u ↦ Real.exp (-u)) t =
      -(1 / 2) := by
  have hd : deriv (fun u : ℝ ↦ Real.exp (-u)) = fun u ↦ -Real.exp (-u) := by
    ext u; simpa using ((hasDerivAt_id u).neg.exp).deriv
  have hf_cont : ContinuousOn (deriv (fun u : ℝ ↦ Real.exp (-u))) (Ici 0) := by
    rw [hd]; fun_prop
  have hf_bound : ∀ u ≥ (0 : ℝ),
      |Real.exp (-u)| ≤ 1 * Real.exp (0 * u) ∧
        |deriv (fun x : ℝ ↦ Real.exp (-x)) u| ≤ 1 * Real.exp (0 * u) := by
    intro u hu
    have hle : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [hd, abs_neg, abs_of_pos (Real.exp_pos _)]
    simp [hle]
  have h := laplace_caputoFabrizioDeriv (α := 1 / 2) (s := 1) (M := 1) (γ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun u _ ↦ by fun_prop) hf_cont hf_bound
  have hexp : (fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t) * Real.exp (-t)) =
      fun t ↦ Real.exp ((-2 : ℝ) * t) := by
    ext t; rw [← Real.exp_add]; congr 1; ring
  rw [h, hexp, integral_exp_mul_Ioi (by norm_num)]
  norm_num

/-- **Laplace transform of the Caputo–Fabrizio derivative** (Section 2.2, line 207) expressed
directly in terms of `LaplaceTransform.realLaplaceTransform`:
for `0 < α < 1`, a $C^1$ function `f` on `[0, ∞)` with exponential growth bound `M * exp (γ * t)`
on `f` and `deriv f`, and `max γ 0 < s`:
`LaplaceTransform.realLaplaceTransform (caputoFabrizioDeriv α f) s =
  (s * LaplaceTransform.realLaplaceTransform f s - f 0) / ((1 - α) * s + α)`. -/
theorem realLaplaceTransform_caputoFabrizioDeriv {α s M γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hM : 0 ≤ M) (hγ : max γ 0 < s) {f : ℝ → ℝ}
    (hf_diff : ∀ u ≥ 0, DifferentiableAt ℝ f u)
    (hf_cont : ContinuousOn (deriv f) (Ici 0))
    (hf_bound : ∀ u ≥ 0, |f u| ≤ M * Real.exp (γ * u) ∧ |deriv f u| ≤ M * Real.exp (γ * u)) :
    LaplaceTransform.realLaplaceTransform (caputoFabrizioDeriv α f) s =
      (s * LaplaceTransform.realLaplaceTransform f s - f 0) / ((1 - α) * s + α) := by
  simp only [LaplaceTransform.realLaplaceTransform_def]
  exact laplace_caputoFabrizioDeriv hα0 hα1 hM hγ hf_diff hf_cont hf_bound

/-- Unconditional non-degenerate witness instantiating `realLaplaceTransform_caputoFabrizioDeriv`
on `f(t) = Real.exp (-t)` with `α = 1 / 2`, `M = 1`, `γ = 0`, and `s = 1`, where
`deriv f ≠ 0` and `f 0 = 1`. -/
theorem realLaplaceTransform_caputoFabrizioDeriv_witness :
    LaplaceTransform.realLaplaceTransform
        (caputoFabrizioDeriv (1 / 2) (fun u ↦ Real.exp (-u))) 1 = -(1 / 2) := by
  have hd : deriv (fun u : ℝ ↦ Real.exp (-u)) = fun u ↦ -Real.exp (-u) := by
    ext u; simpa using ((hasDerivAt_id u).neg.exp).deriv
  have hf_cont : ContinuousOn (deriv (fun u : ℝ ↦ Real.exp (-u))) (Ici 0) := by
    rw [hd]; fun_prop
  have hf_bound : ∀ u ≥ (0 : ℝ),
      |Real.exp (-u)| ≤ 1 * Real.exp (0 * u) ∧
        |deriv (fun x : ℝ ↦ Real.exp (-x)) u| ≤ 1 * Real.exp (0 * u) := by
    intro u hu
    have hle : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [hd, abs_neg, abs_of_pos (Real.exp_pos _)]
    simp [hle]
  have h := realLaplaceTransform_caputoFabrizioDeriv (α := 1 / 2) (s := 1) (M := 1) (γ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun u _ ↦ by fun_prop) hf_cont hf_bound
  have hexp : (fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t) * Real.exp (-t)) =
      fun t ↦ Real.exp ((-2 : ℝ) * t) := by
    ext t; rw [← Real.exp_add]; congr 1; ring
  rw [h, LaplaceTransform.realLaplaceTransform_def, hexp, integral_exp_mul_Ioi (by norm_num)]
  norm_num

end

end

end Papers.arxiv_2512_06214
