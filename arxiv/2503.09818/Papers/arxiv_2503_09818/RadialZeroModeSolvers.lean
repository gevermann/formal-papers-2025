module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, "Positive singular
   solutions of a certain elliptic PDE", arXiv:2503.09818, https://arxiv.org/abs/2503.09818,
   DOI: https://doi.org/10.1016/j.jmaa.2025.130033. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09818.RadialZeroModePos

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial (`k = 0`) ODE Solvers for $L_t^-$

This helper module establishes the `t`-uniform weighted `C¹` estimates (`exists_radialZeroMode_neg`,
`exists_radialZeroMode_neg_one`) and the bounded linear right-inverse `radialZeroSolverNeg` for the
`k = 0` radial mode of `L_t^-`, backing `Papers.arxiv-2503.09818.RadialModes` while re-exporting
`Papers.arxiv-2503.09818.RadialZeroModePos`.

## Main declarations

- `Papers.arxiv_2503_09818.exists_radialZeroMode_neg`,
  `Papers.arxiv_2503_09818.exists_radialZeroMode_neg_one`: `t`-uniform weighted `C¹` ODE
  estimates for `radialZeroModeNeg`.
- `Papers.arxiv_2503_09818.radialZeroSolverNeg`,
  `Papers.arxiv_2503_09818.solvesLt_radialZeroSolverNeg`,
  `Papers.arxiv_2503_09818.norm_radialZeroSolverNeg_le`: bounded linear right-inverse for
  `L_t^-` on radial spherical means (`radialMeanC0 f`).

## Source correspondence

Corresponds to Lemma 2.9 in `main.tex`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff ENNReal Gradient Interval RealInnerProductSpace

namespace Papers.arxiv_2503_09818

/-! ### Lemma 2.9 (`k=0 mode lemma`): $k = 0$ Mode for $L_t^-$ -/

private lemma negWeight_exponent_sub_sigma {N : ℕ} {p : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) :
    ((N : ℝ) - 1 + p / betaParam N p) - (sigmaParam p + 2) = (p + 1) / betaParam N p - 1 := by
  have h1 : (N : ℝ) - 2 - sigmaParam p = 1 / betaParam N p := dim_sub_two_sub_sigmaParam hN hp_lo
  linarith [show (p + 1) / betaParam N p = p / betaParam N p + 1 / betaParam N p by ring]

private lemma intervalIntegrable_negWeight_zero {N : ℕ} {p t M : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (b : ℝ → ℝ) (hb_cont : ContinuousOn b (Ioo 0 1))
    (hb_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b r| ≤ M)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    IntervalIntegrable (fun τ ↦ negWeight N p t τ * b τ) volume 0 s ∧
    IntervalIntegrable (fun τ ↦ negWeight N p t τ * |b τ|) volume 0 s := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have h_env_exp : -1 < (p + 1) / betaParam N p - 1 := by
    linarith [div_pos (by linarith : 0 < p + 1) hβ]
  have hint_env : IntervalIntegrable
      (fun τ : ℝ ↦ M * betaParam N p ^ (-(p / (p - 1))) * τ ^ ((p + 1) / betaParam N p - 1))
      volume 0 s := (intervalIntegral.intervalIntegrable_rpow' h_env_exp).const_mul _
  have h_meas : AEStronglyMeasurable (fun τ ↦ negWeight N p t τ * b τ)
      (volume.restrict (Ι 0 s)) := by
    rw [uIoc_of_le hs.1.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hw_cont : ContinuousOn (negWeight N p t) (Ioo 0 1) := by
      have hw' : ContinuousOn (radialWeight N p (-p) t) (Ioo 0 1) := fun τ hτ ↦
        (contDiffAt_radialWeight hN hp_lo ht hτ.1).continuousAt.continuousWithinAt
      exact hw'.congr fun τ _ ↦ negWeight_eq_radialWeight N p t τ
    exact ((hw_cont.mul hb_cont).mono (Ioo_subset_Ioo_right hs.2)).aestronglyMeasurable
      measurableSet_Ioo
  have h_le_ae : ∀ᵐ τ ∂(volume.restrict (Ι 0 s)), ‖negWeight N p t τ * b τ‖ ≤
      ‖M * betaParam N p ^ (-(p / (p - 1))) * τ ^ ((p + 1) / betaParam N p - 1)‖ := by
    rw [uIoc_of_le hs.1.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hτ_mem : τ ∈ Ioo (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans_le hs.2⟩
    have hb_le : |b τ| ≤ M * τ ^ (-(sigmaParam p + 2)) := by
      rw [Real.rpow_neg hτ.1.le, ← div_eq_mul_inv]
      exact (le_div_iff₀' (Real.rpow_pos_of_pos hτ.1 _)).mpr (hb_bdd τ hτ_mem)
    have hbase_le : (t * τ ^ (xiParam N p - 1) + betaParam N p) ^ (-(p / (p - 1))) ≤
        betaParam N p ^ (-(p / (p - 1))) :=
      Real.rpow_le_rpow_of_nonpos hβ
        (by linarith [mul_nonneg ht (Real.rpow_nonneg hτ.1.le (xiParam N p - 1))])
        (neg_nonpos.mpr (div_nonneg (by linarith) (by linarith)))
    have hw_pos : 0 < negWeight N p t τ := by
      rw [negWeight_eq_radialWeight]; exact radialWeight_pos hN hp_lo ht hτ.1
    have h_env_nonneg : 0 ≤ M * betaParam N p ^ (-(p / (p - 1))) *
        τ ^ ((p + 1) / betaParam N p - 1) :=
      mul_nonneg (mul_nonneg hM (Real.rpow_nonneg hβ.le _)) (Real.rpow_nonneg hτ.1.le _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos, abs_of_nonneg h_env_nonneg]
    calc negWeight N p t τ * |b τ|
        ≤ negWeight N p t τ * (M * τ ^ (-(sigmaParam p + 2))) :=
          mul_le_mul_of_nonneg_left hb_le hw_pos.le
      _ = M * (τ ^ ((N : ℝ) - 1 + p / betaParam N p) * τ ^ (-(sigmaParam p + 2))) *
            (t * τ ^ (xiParam N p - 1) + betaParam N p) ^ (-(p / (p - 1))) := by
          rw [negWeight_def]; ring
      _ ≤ M * (τ ^ ((p + 1) / betaParam N p - 1)) * betaParam N p ^ (-(p / (p - 1))) := by
          rw [← Real.rpow_add hτ.1, ← sub_eq_add_neg, negWeight_exponent_sub_sigma hN hp_lo]
          exact mul_le_mul_of_nonneg_left hbase_le (mul_nonneg hM (Real.rpow_nonneg hτ.1.le _))
      _ = M * betaParam N p ^ (-(p / (p - 1))) * τ ^ ((p + 1) / betaParam N p - 1) := by ring
  have hint_main := hint_env.mono_fun h_meas h_le_ae
  have hint_abs : IntervalIntegrable (fun τ ↦ negWeight N p t τ * |b τ|) volume 0 s := by
    refine hint_main.abs.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
    rw [uIoc_of_le hs.1.le] at hτ
    have hw_pos : 0 < negWeight N p t τ := by
      rw [negWeight_eq_radialWeight]; exact radialWeight_pos hN hp_lo ht hτ.1
    rw [abs_mul, abs_of_pos hw_pos]
  exact ⟨hint_main, hint_abs⟩

private lemma radialZeroModeNeg_deriv_bound {N : ℕ} {p t M : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (b : ℝ → ℝ) (hb_cont : ContinuousOn b (Ioo 0 1))
    (hb_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b r| ≤ M) :
    ∀ r ∈ Ioo (0 : ℝ) 1,
      r ^ (sigmaParam p + 1) *
        |(negWeight N p t r)⁻¹ * (∫ τ in (0 : ℝ)..r, negWeight N p t τ * b τ)| ≤
        betaParam N p * M := fun r hr ↦ by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hxi1 : 0 < xiParam N p - 1 := xiParam_sub_one_pos hN hp_lo
  have h_pow_exp : p / (p - 1) * (xiParam N p - 1) = p / betaParam N p := by
    rw [← mul_xiParam_sub_one_div_sub_one hN hp_lo]; ring
  have hw_pos : 0 < negWeight N p t r := by
    rw [negWeight_eq_radialWeight]; exact radialWeight_pos hN hp_lo ht hr.1
  have hint_pair :=
      intervalIntegrable_negWeight_zero hN hp_lo ht hM b hb_cont hb_bdd ⟨hr.1, hr.2.le⟩
  set Ar : ℝ := t * r ^ (xiParam N p - 1) + betaParam N p
  have hAr_pos : 0 < Ar := by linarith [mul_nonneg ht (Real.rpow_nonneg hr.1.le (xiParam N p - 1))]
  have hpref : r ^ (sigmaParam p + 1) * (negWeight N p t r)⁻¹ =
      r ^ (-((p + 1) / betaParam N p)) * Ar ^ (p / (p - 1)) := by
    have h_exp : -((N : ℝ) - 1 + p / betaParam N p) + (sigmaParam p + 1) =
        -((p + 1) / betaParam N p) := by
      have h1 : (N : ℝ) - 2 - sigmaParam p = 1 / betaParam N p :=
        dim_sub_two_sub_sigmaParam hN hp_lo
      linarith [show (p + 1) / betaParam N p = p / betaParam N p + 1 / betaParam N p by ring]
    rw [negWeight_def, mul_inv, ← Real.rpow_neg hr.1.le, ← Real.rpow_neg hAr_pos.le, neg_neg,
      mul_left_comm, ← mul_assoc, ← Real.rpow_add hr.1, h_exp]
  have h_pow_pos : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  have hβ_inv_pos : 0 < 1 / betaParam N p := one_div_pos.mpr hβ
  have h_env_int : IntervalIntegrable (fun τ : ℝ ↦
      M * (Ar ^ (-(p / (p - 1))) * r ^ (p / betaParam N p) * τ ^ (1 / betaParam N p - 1)))
      volume 0 r := by
    have h1 : IntervalIntegrable (fun τ : ℝ ↦ τ ^ (1 / betaParam N p - 1)) volume 0 r :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith [hβ_inv_pos])
    simpa only [mul_assoc] using
      (h1.const_mul (M * (Ar ^ (-(p / (p - 1))) * r ^ (p / betaParam N p))))
  have h_abs : |∫ τ in (0 : ℝ)..r, negWeight N p t τ * b τ| ≤
      ∫ τ in (0 : ℝ)..r, M * (Ar ^ (-(p / (p - 1))) * r ^ (p / betaParam N p) *
        τ ^ (1 / betaParam N p - 1)) := by
    have h1 : |∫ τ in (0 : ℝ)..r, negWeight N p t τ * b τ| ≤
        ∫ τ in (0 : ℝ)..r, negWeight N p t τ * |b τ| := by
      refine (intervalIntegral.abs_integral_le_integral_abs hr.1.le).trans_eq ?_
      rw [intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le hr.1.le,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      have hτ_w : 0 < negWeight N p t τ := by
        rw [negWeight_eq_radialWeight]; exact radialWeight_pos hN hp_lo ht hτ.1
      rw [abs_mul, abs_of_pos hτ_w]
    refine h1.trans (intervalIntegral.integral_mono_on_of_le_Ioo hr.1.le hint_pair.2 h_env_int ?_)
    intro τ hτ
    have hb_le : |b τ| ≤ M * τ ^ (-(sigmaParam p + 2)) := by
      rw [Real.rpow_neg hτ.1.le, ← div_eq_mul_inv]
      exact (le_div_iff₀' (Real.rpow_pos_of_pos hτ.1 _)).mpr (hb_bdd τ ⟨hτ.1, hτ.2.trans hr.2⟩)
    have h_ratio_le : Ar * (τ / r) ^ (xiParam N p - 1) ≤
        t * τ ^ (xiParam N p - 1) + betaParam N p := by
      have hτr_pow : (τ / r) ^ (xiParam N p - 1) ≤ 1 :=
        Real.rpow_le_one (div_nonneg hτ.1.le hr.1.le) ((div_le_one hr.1).mpr hτ.2.le) hxi1.le
      have h_mul :
          (τ / r) ^ (xiParam N p - 1) * r ^ (xiParam N p - 1) = τ ^ (xiParam N p - 1) := by
        rw [Real.div_rpow hτ.1.le hr.1.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr.1 _).ne']
      calc Ar * (τ / r) ^ (xiParam N p - 1)
          = t * (r ^ (xiParam N p - 1) * (τ / r) ^ (xiParam N p - 1)) +
              betaParam N p * (τ / r) ^ (xiParam N p - 1) := by dsimp only [Ar]; ring
        _ = t * τ ^ (xiParam N p - 1) + betaParam N p * (τ / r) ^ (xiParam N p - 1) := by
            rw [mul_comm (r ^ _), h_mul]
        _ ≤ t * τ ^ (xiParam N p - 1) + betaParam N p := by nlinarith
    have h_base_neg : (t * τ ^ (xiParam N p - 1) + betaParam N p) ^ (-(p / (p - 1))) ≤
        Ar ^ (-(p / (p - 1))) * r ^ (p / betaParam N p) * τ ^ (-(p / betaParam N p)) := by
      have hAr_mul_pos : 0 < Ar * (τ / r) ^ (xiParam N p - 1) :=
        mul_pos hAr_pos (Real.rpow_pos_of_pos (div_pos hτ.1 hr.1) _)
      calc (t * τ ^ (xiParam N p - 1) + betaParam N p) ^ (-(p / (p - 1)))
          ≤ (Ar * (τ / r) ^ (xiParam N p - 1)) ^ (-(p / (p - 1))) :=
            Real.rpow_le_rpow_of_nonpos hAr_mul_pos h_ratio_le (neg_nonpos.mpr h_pow_pos.le)
        _ = Ar ^ (-(p / (p - 1))) * ((τ / r) ^ (xiParam N p - 1)) ^ (-(p / (p - 1))) :=
            Real.mul_rpow hAr_pos.le (Real.rpow_nonneg (div_nonneg hτ.1.le hr.1.le) _)
        _ = Ar ^ (-(p / (p - 1))) * (τ / r) ^ (-(p / betaParam N p)) := by
            rw [← Real.rpow_mul (div_nonneg hτ.1.le hr.1.le), mul_neg, mul_comm (xiParam N p - 1),
              h_pow_exp]
        _ = Ar ^ (-(p / (p - 1))) * (r ^ (p / betaParam N p) * τ ^ (-(p / betaParam N p))) := by
            rw [Real.rpow_neg (div_nonneg hτ.1.le hr.1.le), Real.div_rpow hτ.1.le hr.1.le,
              inv_div, div_eq_mul_inv, Real.rpow_neg hτ.1.le, mul_comm (r ^ _)]; ring
        _ = Ar ^ (-(p / (p - 1))) * r ^ (p / betaParam N p) *
            τ ^ (-(p / betaParam N p)) := by ring
    have hτ_w : 0 < negWeight N p t τ := by
      rw [negWeight_eq_radialWeight]; exact radialWeight_pos hN hp_lo ht hτ.1
    calc negWeight N p t τ * |b τ|
        ≤ negWeight N p t τ * (M * τ ^ (-(sigmaParam p + 2))) :=
          mul_le_mul_of_nonneg_left hb_le hτ_w.le
      _ = M * (τ ^ ((N : ℝ) - 1 + p / betaParam N p) * τ ^ (-(sigmaParam p + 2))) *
            (t * τ ^ (xiParam N p - 1) + betaParam N p) ^ (-(p / (p - 1))) := by
          rw [negWeight_def]; ring
      _ ≤ M * (τ ^ ((p + 1) / betaParam N p - 1)) *
            (Ar ^ (-(p / (p - 1))) * r ^ (p / betaParam N p) * τ ^ (-(p / betaParam N p))) := by
          rw [← Real.rpow_add hτ.1, ← sub_eq_add_neg, negWeight_exponent_sub_sigma hN hp_lo]
          exact mul_le_mul_of_nonneg_left h_base_neg (mul_nonneg hM (Real.rpow_nonneg hτ.1.le _))
      _ = M * (Ar ^ (-(p / (p - 1))) * r ^ (p / betaParam N p) *
            (τ ^ ((p + 1) / betaParam N p - 1) * τ ^ (-(p / betaParam N p)))) := by ring
      _ = M * (Ar ^ (-(p / (p - 1))) * r ^ (p / betaParam N p) *
            τ ^ (1 / betaParam N p - 1)) := by
          rw [← Real.rpow_add hτ.1, ← sub_eq_add_neg]; congr 3; ring
  have hint_eval : ∫ τ in (0 : ℝ)..r, τ ^ (1 / betaParam N p - 1) =
      betaParam N p * r ^ (1 / betaParam N p) := by
    rw [integral_rpow (Or.inl (by linarith [hβ_inv_pos]))]
    have h_e1 : 1 / betaParam N p - 1 + 1 = 1 / betaParam N p := by ring
    rw [h_e1, Real.zero_rpow hβ_inv_pos.ne', sub_zero, div_eq_mul_one_div,
      one_div_one_div, mul_comm]
  rw [abs_mul, abs_of_pos (inv_pos.mpr hw_pos), ← mul_assoc, hpref]
  have h_pref_nonneg : 0 ≤ r ^ (-((p + 1) / betaParam N p)) * Ar ^ (p / (p - 1)) :=
    mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.rpow_nonneg hAr_pos.le _)
  calc r ^ (-((p + 1) / betaParam N p)) * Ar ^ (p / (p - 1)) *
        |∫ τ in (0 : ℝ)..r, negWeight N p t τ * b τ|
      ≤ r ^ (-((p + 1) / betaParam N p)) * Ar ^ (p / (p - 1)) *
          (M * (Ar ^ (-(p / (p - 1))) * r ^ (p / betaParam N p) *
            (betaParam N p * r ^ (1 / betaParam N p)))) := by
        refine mul_le_mul_of_nonneg_left (h_abs.trans_eq ?_) h_pref_nonneg
        simp_rw [intervalIntegral.integral_const_mul, hint_eval]
    _ = betaParam N p * M *
          (Ar ^ (p / (p - 1)) * Ar ^ (-(p / (p - 1)))) *
          (r ^ (-((p + 1) / betaParam N p)) * r ^ (p / betaParam N p) * r ^ (1 / betaParam N p)) :=
        by ring
    _ = betaParam N p * M := by
        have hAr_cancel : Ar ^ (p / (p - 1)) * Ar ^ (-(p / (p - 1))) = 1 := by
          rw [← Real.rpow_add hAr_pos, add_neg_cancel, Real.rpow_zero]
        have hr_cancel : r ^ (-((p + 1) / betaParam N p)) * r ^ (p / betaParam N p) *
            r ^ (1 / betaParam N p) = 1 := by
          rw [← Real.rpow_add hr.1, ← Real.rpow_add hr.1]
          have h_zero : -((p + 1) / betaParam N p) + p / betaParam N p + 1 / betaParam N p = 0 :=
            by ring
          rw [h_zero, Real.rpow_zero]
        rw [hAr_cancel, hr_cancel, mul_one, mul_one]

/-- **Weighted radial (`k = 0`) mode solver and uniform `C¹` estimate for `L_t^-`.** -/
theorem exists_radialZeroMode_neg {N : ℕ} {p : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) :
    ∃ C > 0, ∀ {t M : ℝ}, 0 ≤ t → 0 ≤ M → ∀ b : ℝ → ℝ, ContinuousOn b (Ioo 0 1) →
      (∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b r| ≤ M) →
      let a := radialZeroModeNeg N p t b
      ContDiffOn ℝ 2 a (Ioo 0 1) ∧ ContinuousOn a (Ioc 0 1) ∧ a 1 = 0 ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        -deriv (deriv a) r - ((N : ℝ) - 1) * deriv a r / r -
          p * deriv a r / (betaParam N p * r + t * r ^ xiParam N p) = b r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        r ^ sigmaParam p * |a r| + r ^ (sigmaParam p + 1) * |deriv a r| ≤ C * M) := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  refine ⟨(1 + 1 / sigmaParam p) * betaParam N p, by positivity, ?_⟩
  intro t M ht hM b hb_cont hb_bdd
  have hcore := radialMode_core_of_integrating_factor (c := -p) (R₀ := 0) (K := betaParam N p)
    hN hp_lo hp_hi ht hβ hM b hb_cont
    (fun s hs ↦ by
      simpa only [negWeight_eq_radialWeight] using
        (intervalIntegrable_negWeight_zero hN hp_lo ht hM b hb_cont hb_bdd hs).1)
    (fun r hr ↦ by
      simpa only [negWeight_eq_radialWeight] using
        radialZeroModeNeg_deriv_bound hN hp_lo ht hM b hb_cont hb_bdd r hr)
  have h_eq_fn : (fun r ↦ ∫ s in r..1, (radialWeight N p (-p) t s)⁻¹ *
      (∫ τ in (0 : ℝ)..s, radialWeight N p (-p) t τ * b τ)) = radialZeroModeNeg N p t b := by
    ext r; simp_rw [radialZeroModeNeg_def, negWeight_eq_radialWeight]
  rw [h_eq_fn] at hcore
  refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, fun r hr ↦ ?_, hcore.2.2.2.2⟩
  linarith [hcore.2.2.2.1 r hr, show (-p) * deriv (radialZeroModeNeg N p t b) r /
    (betaParam N p * r + t * r ^ xiParam N p) =
    -(p * deriv (radialZeroModeNeg N p t b) r / (betaParam N p * r + t * r ^ xiParam N p)) by ring]

/-- **Normalized `$k = 0$` mode estimate for `L_t^-` (`M = 1` specialization).** -/
theorem exists_radialZeroMode_neg_one {N : ℕ} {p : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ b : ℝ → ℝ, ContinuousOn b (Ioo 0 1) →
      (∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b r| ≤ 1) →
      let a := radialZeroModeNeg N p t b
      ContDiffOn ℝ 2 a (Ioo 0 1) ∧ ContinuousOn a (Ioc 0 1) ∧ a 1 = 0 ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        -deriv (deriv a) r - ((N : ℝ) - 1) * deriv a r / r -
          p * deriv a r / (betaParam N p * r + t * r ^ xiParam N p) = b r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        r ^ sigmaParam p * |a r| + r ^ (sigmaParam p + 1) * |deriv a r| ≤ C) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_radialZeroMode_neg hN hp_lo hp_hi
  exact ⟨C, hC_pos, fun ht b hb_cont hb_bdd ↦ by
    simpa only [mul_one] using hC ht zero_le_one b hb_cont hb_bdd⟩

private lemma radialZeroModeNeg_integrable_outer {N : ℕ} {p t M : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (b : ℝ → ℝ) (hb_cont : ContinuousOn b (Ioo 0 1))
    (hb_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b r| ≤ M)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    IntervalIntegrable (fun s ↦ (negWeight N p t s)⁻¹ *
      (∫ τ in (0 : ℝ)..s, negWeight N p t τ * b τ)) volume r 1 := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have h_deriv_bd := radialZeroModeNeg_deriv_bound hN hp_lo ht hM b hb_cont hb_bdd
  set f : ℝ → ℝ := fun s ↦ (negWeight N p t s)⁻¹ * (∫ τ in (0 : ℝ)..s, negWeight N p t τ * b τ)
  have hw_cont : ContinuousOn (negWeight N p t) (Ioo 0 1) := by
    have hw' : ContinuousOn (radialWeight N p (-p) t) (Ioo 0 1) := fun τ hτ ↦
      (contDiffAt_radialWeight hN hp_lo ht hτ.1).continuousAt.continuousWithinAt
    exact hw'.congr fun τ _ ↦ negWeight_eq_radialWeight N p t τ
  have hG_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt
      (fun u ↦ ∫ τ in (0 : ℝ)..u, negWeight N p t τ * b τ) (negWeight N p t s * b s) s :=
    fun s hs ↦ intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_negWeight_zero hN hp_lo ht hM b hb_cont hb_bdd ⟨hs.1, hs.2.le⟩).1
      ⟨Ioo 0 1, isOpen_Ioo.mem_nhds hs,
        (hw_cont.mul hb_cont).aestronglyMeasurable measurableSet_Ioo⟩
      ((hw_cont.continuousAt (isOpen_Ioo.mem_nhds hs)).mul
        (hb_cont.continuousAt (isOpen_Ioo.mem_nhds hs)))
  have hf_cont : ContinuousOn f (Ioo 0 1) := by
    have hw_inv : ContinuousOn (fun s ↦ (negWeight N p t s)⁻¹) (Ioo 0 1) := by
      have hw' : ContinuousOn (fun s ↦ (radialWeight N p (-p) t s)⁻¹) (Ioo 0 1) := fun s hs ↦
        ((contDiffAt_radialWeight hN hp_lo ht hs.1).continuousAt.inv₀
          (radialWeight_pos hN hp_lo ht hs.1).ne').continuousWithinAt
      exact hw'.congr fun s _ ↦ by rw [negWeight_eq_radialWeight]
    exact hw_inv.mul (fun s hs ↦ (hG_deriv s hs).continuousAt.continuousWithinAt)
  refine (intervalIntegrable_of_continuousOn_Ioo_bounded
    (C := betaParam N p * M * r ^ (-(sigmaParam p + 1))) hr.1 hr.2 le_rfl hf_cont
    fun s hs hrs _ ↦ ?_).1
  have hσ1 : 0 ≤ sigmaParam p + 1 := by
    rw [sigmaParam_add_one_eq hp1.ne']; exact one_div_nonneg.mpr (sub_pos.mpr hp1).le
  have h1 : |f s| ≤ betaParam N p * M / s ^ (sigmaParam p + 1) :=
    (le_div_iff₀' (Real.rpow_pos_of_pos hs.1 _)).mpr (h_deriv_bd s hs)
  calc |f s| ≤ betaParam N p * M / s ^ (sigmaParam p + 1) := h1
    _ ≤ betaParam N p * M / r ^ (sigmaParam p + 1) := div_le_div_of_nonneg_left
        (mul_nonneg hβ.le hM) (Real.rpow_pos_of_pos hr.1 _) (Real.rpow_le_rpow hr.1.le hrs hσ1)
    _ = betaParam N p * M * r ^ (-(sigmaParam p + 1)) := by
        rw [div_eq_mul_inv, Real.rpow_neg hr.1.le]

private noncomputable def radialZeroSolverNegAux (N : ℕ) (p t : ℝ)
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t) :
    WeightedC0Space N p →L[ℝ] WeightedC1ZeroSpace N p := by
  classical
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  let C : ℝ := (1 + 1 / sigmaParam p) * betaParam N p
  let bOf : WeightedC0Space N p → ℝ → ℝ := fun f r ↦
    TauCeti.sphericalMean (f : EuclideanSpace ℝ (Fin N) → ℝ) r 0
  let mapFn : WeightedC0Space N p → WeightedC1ZeroSpace N p := fun f ↦
    let hb := radialMeanC0_radial_profile hN f
    let hcore := radialMode_core_of_integrating_factor (c := -p) (R₀ := 0) (K := betaParam N p)
      hN hp_lo hp_hi ht hβ (norm_nonneg (radialMeanC0 f)) (bOf f) hb.1
      (fun s hs ↦ by
        simpa only [negWeight_eq_radialWeight] using (intervalIntegrable_negWeight_zero hN hp_lo ht
          (norm_nonneg (radialMeanC0 f)) (bOf f) hb.1 hb.2.1 hs).1)
      (fun r hr ↦ by
        simpa only [negWeight_eq_radialWeight] using radialZeroModeNeg_deriv_bound hN hp_lo ht
          (norm_nonneg (radialMeanC0 f)) (bOf f) hb.1 hb.2.1 r hr)
    have h_eq_fn : (fun r ↦ ∫ s in r..1, (radialWeight N p (-p) t s)⁻¹ *
        (∫ τ in (0 : ℝ)..s, radialWeight N p (-p) t τ * bOf f τ)) =
        radialZeroModeNeg N p t (bOf f) := by
      ext r; simp_rw [radialZeroModeNeg_def, negWeight_eq_radialWeight]
    have hc : ContDiffOn ℝ 2 (radialZeroModeNeg N p t (bOf f)) (Ioo 0 1) ∧
        ContinuousOn (radialZeroModeNeg N p t (bOf f)) (Ioc 0 1) ∧
        radialZeroModeNeg N p t (bOf f) 1 = 0 ∧
        (∀ r ∈ Ioo (0 : ℝ) 1,
          -deriv (deriv (radialZeroModeNeg N p t (bOf f))) r -
            ((N : ℝ) - 1) * deriv (radialZeroModeNeg N p t (bOf f)) r / r +
            (-p) * deriv (radialZeroModeNeg N p t (bOf f)) r /
              (betaParam N p * r + t * r ^ xiParam N p) = bOf f r) ∧
        (∀ r ∈ Ioo (0 : ℝ) 1,
          r ^ sigmaParam p * |radialZeroModeNeg N p t (bOf f) r| +
            r ^ (sigmaParam p + 1) * |deriv (radialZeroModeNeg N p t (bOf f)) r| ≤
            C * ‖radialMeanC0 f‖) := by
      rw [← h_eq_fn]; exact hcore
    let hl := radial_weighted_C1_of_ODE hN hp_lo ht (radialZeroModeNeg N p t (bOf f)) (bOf f)
      hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hb.1
    WeightedC1ZeroSpace.ofBoundaryZero (fun x ↦ radialZeroModeNeg N p t (bOf f) ‖x‖)
      hl.2.1 hl.1 hl.2.2.1 (mul_nonneg (by positivity) (norm_nonneg (radialMeanC0 f))) hl.2.2.2.1
  have h_congr : ∀ (g₁ g₂ : ℝ → ℝ) (r : ℝ), r ∈ Ioo (0 : ℝ) 1 →
      (∀ τ ∈ Ioo (0 : ℝ) 1, g₁ τ = g₂ τ) →
      radialZeroModeNeg N p t g₁ r = radialZeroModeNeg N p t g₂ r := fun g₁ g₂ r hr h_eq ↦ by
    rw [radialZeroModeNeg_def, radialZeroModeNeg_def]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne (1 : ℝ)] with s hs1 hs_uIoc
    rw [uIoc_of_le hr.2.le] at hs_uIoc
    have hs_mem : s ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans hs_uIoc.1, lt_of_le_of_ne hs_uIoc.2 hs1⟩
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with τ hτ_uIoc
    rw [uIoc_of_le hs_mem.1.le] at hτ_uIoc
    rw [h_eq τ ⟨hτ_uIoc.1, hτ_uIoc.2.trans_lt hs_mem.2⟩]
  refine LinearMap.mkContinuous
    { toFun := mapFn
      map_add' := fun f₁ f₂ ↦ WeightedC1ZeroSpace.ext_puncturedBall fun x hx ↦ by
        obtain ⟨hx1, hx0⟩ := mem_puncturedBall_iff.mp hx
        have hrx : ‖x‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.mpr hx0, hx1⟩
        have hb₁ := radialMeanC0_radial_profile hN f₁
        have hb₂ := radialMeanC0_radial_profile hN f₂
        have h1_int := radialZeroModeNeg_integrable_outer hN hp_lo ht
          (norm_nonneg (radialMeanC0 f₁)) (bOf f₁) hb₁.1 hb₁.2.1 ⟨hrx.1, hrx.2.le⟩
        have h2_int := radialZeroModeNeg_integrable_outer hN hp_lo ht
          (norm_nonneg (radialMeanC0 f₂)) (bOf f₂) hb₂.1 hb₂.2.1 ⟨hrx.1, hrx.2.le⟩
        have h_add : radialZeroModeNeg N p t (bOf f₁ + bOf f₂) ‖x‖ =
            radialZeroModeNeg N p t (bOf f₁) ‖x‖ + radialZeroModeNeg N p t (bOf f₂) ‖x‖ := by
          rw [radialZeroModeNeg_def, radialZeroModeNeg_def, radialZeroModeNeg_def,
            ← intervalIntegral.integral_add h1_int h2_int]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le hrx.2.le] at hs
          have hs_mem : s ∈ Ioc (0 : ℝ) 1 := ⟨hrx.1.trans_le hs.1, hs.2⟩
          have hi₁ := (intervalIntegrable_negWeight_zero hN hp_lo ht
            (norm_nonneg (radialMeanC0 f₁)) (bOf f₁) hb₁.1 hb₁.2.1 hs_mem).1
          have hi₂ := (intervalIntegrable_negWeight_zero hN hp_lo ht
            (norm_nonneg (radialMeanC0 f₂)) (bOf f₂) hb₂.1 hb₂.2.1 hs_mem).1
          have h_in : ∫ τ in (0 : ℝ)..s, negWeight N p t τ * (bOf f₁ + bOf f₂) τ =
              (∫ τ in (0 : ℝ)..s, negWeight N p t τ * bOf f₁ τ) +
              (∫ τ in (0 : ℝ)..s, negWeight N p t τ * bOf f₂ τ) := by
            simp_rw [Pi.add_apply, mul_add]; exact intervalIntegral.integral_add hi₁ hi₂
          rw [h_in, mul_add]
        dsimp only [mapFn]
        rw [WeightedC1ZeroSpace.add_apply,
          WeightedC1ZeroSpace.ofBoundaryZero_apply_of_mem_puncturedBall _ _ _ _ _ _ hx,
          WeightedC1ZeroSpace.ofBoundaryZero_apply_of_mem_puncturedBall _ _ _ _ _ _ hx,
          WeightedC1ZeroSpace.ofBoundaryZero_apply_of_mem_puncturedBall _ _ _ _ _ _ hx,
          h_congr (bOf (f₁ + f₂)) (bOf f₁ + bOf f₂) ‖x‖ hrx
            (fun _ hτ ↦ radialMeanC0_add_profile hN f₁ f₂ hτ), h_add]
      map_smul' := fun c f ↦ WeightedC1ZeroSpace.ext_puncturedBall fun x hx ↦ by
        obtain ⟨hx1, hx0⟩ := mem_puncturedBall_iff.mp hx
        have hrx : ‖x‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.mpr hx0, hx1⟩
        have h_smul : radialZeroModeNeg N p t (c • bOf f) ‖x‖ =
            c * radialZeroModeNeg N p t (bOf f) ‖x‖ := by
          rw [radialZeroModeNeg_def, radialZeroModeNeg_def, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          have heq : (fun τ ↦ negWeight N p t τ * (c • bOf f) τ) =
              fun τ ↦ c * (negWeight N p t τ * bOf f τ) :=
            funext fun τ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
          rw [heq, intervalIntegral.integral_const_mul]; ring
        dsimp only [mapFn, RingHom.id_apply]
        rw [WeightedC1ZeroSpace.smul_apply,
          WeightedC1ZeroSpace.ofBoundaryZero_apply_of_mem_puncturedBall _ _ _ _ _ _ hx,
          WeightedC1ZeroSpace.ofBoundaryZero_apply_of_mem_puncturedBall _ _ _ _ _ _ hx,
          h_congr (bOf (c • f)) (c • bOf f) ‖x‖ hrx
            (fun _ hτ ↦ radialMeanC0_smul_profile hN c f hτ), h_smul] } C fun f ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, mapFn]
    exact (WeightedC1ZeroSpace.norm_ofBoundaryZero_le _ _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (norm_radialMeanC0_le f) (by positivity))

/-- Bounded linear right-inverse for the radial (`k = 0`) mode of `L_t^-` mapping `f` to the
radial solution of `L_t^- u = radialMeanC0 f` in `WeightedC1ZeroSpace N p` (extended by `0` outside
the admissible parameter range). -/
noncomputable def radialZeroSolverNeg (N : ℕ) (p t : ℝ) :
    WeightedC0Space N p →L[ℝ] WeightedC1ZeroSpace N p := by
  classical
  exact if h : 3 ≤ N ∧ (N : ℝ) / ((N : ℝ) - 1) < p ∧ p < 2 ∧ 0 ≤ t then
    radialZeroSolverNegAux N p t h.1 h.2.1 h.2.2.1 h.2.2.2
  else 0

private lemma radialZeroSolverNeg_eq_aux {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t) :
    radialZeroSolverNeg N p t = radialZeroSolverNegAux N p t hN hp_lo hp_hi ht := by
  classical
  rw [radialZeroSolverNeg]
  split_ifs with h
  · rfl
  · exfalso; exact h ⟨hN, hp_lo, hp_hi, ht⟩

/-- For `3 ≤ N`, `N / (N - 1) < p < 2`, and `0 ≤ t`, `radialZeroSolverNeg N p t f` solves
`L_t^- u = radialMeanC0 f` on `puncturedBallOpens N 1`. -/
theorem solvesLt_radialZeroSolverNeg {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t)
    (f : WeightedC0Space N p) :
    solvesLt N p t (-p) (radialZeroSolverNeg N p t f) (radialMeanC0 f) := by
  rw [radialZeroSolverNeg_eq_aux hN hp_lo hp_hi ht]
  let b : ℝ → ℝ := fun r ↦ TauCeti.sphericalMean (f : EuclideanSpace ℝ (Fin N) → ℝ) r 0
  have hb := radialMeanC0_radial_profile hN f
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hcore := radialMode_core_of_integrating_factor (c := -p) (R₀ := 0) (K := betaParam N p)
    hN hp_lo hp_hi ht hβ (norm_nonneg (radialMeanC0 f)) b hb.1
    (fun s hs ↦ by
      simpa only [negWeight_eq_radialWeight] using
        (intervalIntegrable_negWeight_zero hN hp_lo ht (norm_nonneg (radialMeanC0 f))
          b hb.1 hb.2.1 hs).1)
    (fun r hr ↦ by
      simpa only [negWeight_eq_radialWeight] using
        radialZeroModeNeg_deriv_bound hN hp_lo ht (norm_nonneg (radialMeanC0 f))
          b hb.1 hb.2.1 r hr)
  have h_eq_fn : (fun r ↦ ∫ s in r..1, (radialWeight N p (-p) t s)⁻¹ *
      (∫ τ in (0 : ℝ)..s, radialWeight N p (-p) t τ * b τ)) = radialZeroModeNeg N p t b := by
    ext r; simp_rw [radialZeroModeNeg_def, negWeight_eq_radialWeight]
  rw [h_eq_fn] at hcore
  have hl := radial_weighted_C1_of_ODE hN hp_lo ht (radialZeroModeNeg N p t b) b
    hcore.1 hcore.2.1 hcore.2.2.1 hcore.2.2.2.1 hcore.2.2.2.2 hb.1
  have h_eq_u : Set.EqOn (fun x ↦ radialZeroModeNeg N p t b ‖x‖)
      (radialZeroSolverNegAux N p t hN hp_lo hp_hi ht f : EuclideanSpace ℝ (Fin N) → ℝ)
      (puncturedBallOpens N 1) := fun x hx ↦ by
    dsimp only [radialZeroSolverNegAux, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [WeightedC1ZeroSpace.ofBoundaryZero_apply_of_mem_puncturedBall _ _ _ _ _ _
      (mem_puncturedBall_iff.mpr (mem_puncturedBallOpens_iff.mp hx))]
  have hsol_lt := hl.2.2.2.2
  rw [solvesLt_def] at hsol_lt ⊢
  refine (solvesNegLaplacianOn_congr h_eq_u fun x hx ↦ ?_).mp hsol_lt
  have h_grad : ∇ (fun y : EuclideanSpace ℝ (Fin N) ↦ radialZeroModeNeg N p t b ‖y‖) x =
      ∇ (radialZeroSolverNegAux N p t hN hp_lo hp_hi ht f : EuclideanSpace ℝ (Fin N) → ℝ) x :=
    Filter.EventuallyEq.gradient_eq (by
      filter_upwards [(puncturedBallOpens N 1).isOpen.mem_nhds hx] with y hy; exact h_eq_u hy)
  have hb_eq : b ‖x‖ = (radialMeanC0 f) x :=
    hb.2.2 x (mem_puncturedBall_iff.mpr (mem_puncturedBallOpens_iff.mp hx))
  rw [hb_eq, h_grad]

/-- Uniform (`t`-independent) boundedness of `radialZeroSolverNeg N p t` in terms of
`‖radialMeanC0 f‖` and operator norm `‖radialZeroSolverNeg N p t‖`. -/
theorem norm_radialZeroSolverNeg_le {N : ℕ} {p : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t →
      ‖radialZeroSolverNeg N p t‖ ≤ C ∧
      ∀ f : WeightedC0Space N p, ‖radialZeroSolverNeg N p t f‖ ≤ C * ‖radialMeanC0 f‖ := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  set C : ℝ := (1 + 1 / sigmaParam p) * betaParam N p
  refine ⟨C, by positivity, fun {t} ht ↦ ⟨?_, fun f ↦ ?_⟩⟩
  · rw [radialZeroSolverNeg_eq_aux hN hp_lo hp_hi ht]
    refine LinearMap.mkContinuous_norm_le _ (by positivity) fun f ↦ ?_
    exact (WeightedC1ZeroSpace.norm_ofBoundaryZero_le _ _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (norm_radialMeanC0_le f) (by positivity))
  · rw [radialZeroSolverNeg_eq_aux hN hp_lo hp_hi ht]
    exact (WeightedC1ZeroSpace.norm_ofBoundaryZero_le _ _ _ _ _ _).trans_eq rfl

end Papers.arxiv_2503_09818
