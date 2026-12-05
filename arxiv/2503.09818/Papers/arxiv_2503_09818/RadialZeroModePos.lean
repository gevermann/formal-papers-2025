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

public import Papers.arxiv_2503_09818.RadialModesCore

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial (`k = 0`) ODE Solvers for $L_t^+$

This helper module establishes the `t`-uniform weighted `C¹` estimates (`exists_radialZeroMode_pos`,
`exists_radialZeroMode_pos_one`) and the bounded linear right-inverse `radialZeroSolverPos` for the
`k = 0` radial mode of `L_t^+`, backing `Papers.arxiv-2503.09818.RadialModes`.

## Main declarations

- `Papers.arxiv_2503_09818.exists_radialZeroMode_pos`,
  `Papers.arxiv_2503_09818.exists_radialZeroMode_pos_one`: `t`-uniform weighted `C¹` ODE
  estimates for `radialZeroModePos`.
- `Papers.arxiv_2503_09818.radialZeroSolverPos`,
  `Papers.arxiv_2503_09818.solvesLt_radialZeroSolverPos`,
  `Papers.arxiv_2503_09818.norm_radialZeroSolverPos_le`: bounded linear right-inverse for
  `L_t^+` on radial spherical means (`radialMeanC0 f`).

## Source correspondence

Corresponds to Lemma 2.7 in `main.tex`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff ENNReal Gradient Interval RealInnerProductSpace

namespace Papers.arxiv_2503_09818

/-! ### Lemma 2.7 (`zeromode_lemma`): $k = 0$ Mode for $L_t^+$ -/

private lemma transitionRadius_mem_Ioc {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) :
    transitionRadius N p t ∈ Ioc (0 : ℝ) 1 := by
  rw [transitionRadius_def]
  split_ifs with ht1
  · exact ⟨zero_lt_one, le_rfl⟩
  · have ht_gt : 1 < t := lt_of_not_ge ht1
    have hxi1 : 0 < xiParam N p - 1 := xiParam_sub_one_pos hN hp_lo
    exact ⟨Real.rpow_pos_of_pos (by linarith) _,
      Real.rpow_le_one_of_one_le_of_nonpos ht_gt.le (neg_nonpos.mpr (one_div_nonneg.mpr hxi1.le))⟩

private lemma mul_transitionRadius_rpow {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 1 < t) :
    t * (transitionRadius N p t) ^ (xiParam N p - 1) = 1 := by
  have hxi1 : xiParam N p - 1 ≠ 0 := (xiParam_sub_one_pos hN hp_lo).ne'
  have h_rt : transitionRadius N p t = t ^ (-(1 / (xiParam N p - 1))) := by
    rw [transitionRadius_def]
    split_ifs with hle
    · linarith
    · rfl
  rw [h_rt, ← Real.rpow_mul (by linarith)]
  have hexp : -(1 / (xiParam N p - 1)) * (xiParam N p - 1) = -1 := by field_simp [hxi1]
  rw [hexp, Real.rpow_neg (by linarith), Real.rpow_one, mul_inv_cancel₀ (by linarith)]

private lemma posWeight_exponent_sub_sigma {N : ℕ} {p : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) :
    ((N : ℝ) - 1 - p / betaParam N p) - (sigmaParam p + 2) = -xiParam N p := by
  have h1 : (N : ℝ) - 2 - sigmaParam p = 1 / betaParam N p := dim_sub_two_sub_sigmaParam hN hp_lo
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr (one_lt_p_of_div_lt hN hp_lo)).ne'
  have hxi1 : xiParam N p - 1 ≠ 0 := (xiParam_sub_one_pos hN hp_lo).ne'
  calc ((N : ℝ) - 1 - p / betaParam N p) - (sigmaParam p + 2)
      = 1 / betaParam N p - 1 - p / betaParam N p := by linarith
    _ = -xiParam N p := by rw [betaParam_def]; field_simp [hp1, hxi1]; ring

private lemma posWeight_outer_exponent {N : ℕ} {p : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) :
    (xiParam N p - 1) * (p / (p - 1)) - xiParam N p = 1 / betaParam N p - 1 := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr (one_lt_p_of_div_lt hN hp_lo)).ne'
  have hxi1 : xiParam N p - 1 ≠ 0 := (xiParam_sub_one_pos hN hp_lo).ne'
  rw [betaParam_def]; field_simp [hp1, hxi1]; ring

private lemma intervalIntegrable_posWeight_mul {N : ℕ} {p t M : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (b : ℝ → ℝ) (hb_cont : ContinuousOn b (Ioo 0 1))
    (hb_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b r| ≤ M)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    IntervalIntegrable (fun τ ↦ posWeight N p t τ * b τ) volume (transitionRadius N p t) s ∧
    IntervalIntegrable (fun τ ↦ posWeight N p t τ * |b τ|) volume (transitionRadius N p t) s := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hxi1 : 0 < xiParam N p - 1 := xiParam_sub_one_pos hN hp_lo
  set Rt : ℝ := transitionRadius N p t
  have hRt_mem : Rt ∈ Ioc (0 : ℝ) 1 := transitionRadius_mem_Ioc hN hp_lo
  set lo : ℝ := min Rt s
  set hi : ℝ := max Rt s
  have hlo_pos : 0 < lo := lt_min hRt_mem.1 hs.1
  have hhi_le : hi ≤ 1 := max_le hRt_mem.2 hs.2
  set C_env : ℝ := M * (lo ^ (-(sigmaParam p + 2)) *
    (max (lo ^ ((N : ℝ) - 1 - p / betaParam N p)) (1 ^ ((N : ℝ) - 1 - p / betaParam N p)) *
      (t + betaParam N p) ^ (p / (p - 1))))
  have hcont_w : ContinuousOn (posWeight N p t) (Ioo 0 1) := fun τ hτ ↦
    (contDiffAt_posWeight hN hp_lo ht hτ.1).continuousAt.continuousWithinAt
  have hbdd_on : ∀ τ ∈ Ioo (0 : ℝ) 1, lo ≤ τ → τ ≤ hi → |posWeight N p t τ * b τ| ≤ C_env := by
    intro τ hτ hlo_τ _
    have hb_le : |b τ| ≤ M * lo ^ (-(sigmaParam p + 2)) := by
      have h1 : |b τ| ≤ M / τ ^ (sigmaParam p + 2) :=
        (le_div_iff₀' (Real.rpow_pos_of_pos hτ.1 _)).mpr (hb_bdd τ hτ)
      have hσ_pos : 0 ≤ sigmaParam p + 2 := by
        have hσ2 : sigmaParam p + 2 = (sigmaParam p + 1) + 1 := by ring
        rw [hσ2, sigmaParam_add_one_eq hp1.ne']
        linarith [one_div_pos.mpr (sub_pos.mpr hp1)]
      calc |b τ| ≤ M / τ ^ (sigmaParam p + 2) := h1
        _ ≤ M / lo ^ (sigmaParam p + 2) := div_le_div_of_nonneg_left hM
            (Real.rpow_pos_of_pos hlo_pos _) (Real.rpow_le_rpow hlo_pos.le hlo_τ hσ_pos)
        _ = M * lo ^ (-(sigmaParam p + 2)) := by rw [div_eq_mul_inv, Real.rpow_neg hlo_pos.le]
    have hw_pow : τ ^ ((N : ℝ) - 1 - p / betaParam N p) ≤
        max (lo ^ ((N : ℝ) - 1 - p / betaParam N p)) (1 ^ ((N : ℝ) - 1 - p / betaParam N p)) := by
      rcases le_total 0 ((N : ℝ) - 1 - p / betaParam N p) with hexp | hexp
      · exact (Real.rpow_le_rpow hτ.1.le hτ.2.le hexp).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hlo_pos hlo_τ hexp).trans (le_max_left _ _)
    have hw_base : (t * τ ^ (xiParam N p - 1) + betaParam N p) ^ (p / (p - 1)) ≤
        (t + betaParam N p) ^ (p / (p - 1)) := by
      have hτ_rpow : τ ^ (xiParam N p - 1) ≤ 1 := Real.rpow_le_one hτ.1.le hτ.2.le hxi1.le
      exact Real.rpow_le_rpow (add_nonneg (mul_nonneg ht (Real.rpow_nonneg hτ.1.le _)) hβ.le)
        (by nlinarith) (div_nonneg (by linarith) (by linarith))
    have hw_le : posWeight N p t τ ≤
        max (lo ^ ((N : ℝ) - 1 - p / betaParam N p)) (1 ^ ((N : ℝ) - 1 - p / betaParam N p)) *
          (t + betaParam N p) ^ (p / (p - 1)) := by
      rw [posWeight_def]
      exact mul_le_mul hw_pow hw_base (Real.rpow_nonneg
        (add_nonneg (mul_nonneg ht (Real.rpow_nonneg hτ.1.le _)) hβ.le) _)
        (le_trans (Real.rpow_nonneg hlo_pos.le _) (le_max_left _ _))
    have h_pos_w : 0 < posWeight N p t τ := by
      rw [posWeight_eq_radialWeight]; exact radialWeight_pos hN hp_lo ht hτ.1
    rw [abs_mul, abs_of_pos h_pos_w]
    calc posWeight N p t τ * |b τ|
        ≤ _ * (M * lo ^ (-(sigmaParam p + 2))) := mul_le_mul hw_le hb_le (abs_nonneg _)
            (mul_nonneg (le_trans (Real.rpow_nonneg hlo_pos.le _) (le_max_left _ _))
              (Real.rpow_nonneg (by linarith) _))
      _ = C_env := by dsimp only [C_env]; ring
  have h_main := intervalIntegrable_of_continuousOn_Ioo_bounded
    (f := fun τ ↦ posWeight N p t τ * b τ) hlo_pos (min_le_max : lo ≤ hi) hhi_le
    (fun τ hτ ↦ (hcont_w τ hτ).mul (hb_cont τ hτ)) hbdd_on
  have h_abs_eq : IntervalIntegrable (fun τ ↦ posWeight N p t τ * |b τ|) volume lo hi := by
    refine h_main.2.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun τ hτ ↦ ?_)
    rw [uIoc_of_le (min_le_max : lo ≤ hi)] at hτ
    change |posWeight N p t τ * b τ| = posWeight N p t τ * |b τ|
    have h_pos_w : 0 < posWeight N p t τ := by
      rw [posWeight_eq_radialWeight]; exact radialWeight_pos hN hp_lo ht (hlo_pos.trans hτ.1)
    rw [abs_mul, abs_of_pos h_pos_w]
  rcases le_total Rt s with hle | hle
  · have hm1 : IntervalIntegrable (fun τ ↦ posWeight N p t τ * b τ) volume Rt s := by
      simpa only [lo, hi, min_eq_left hle, max_eq_right hle] using h_main.1
    have hm2 : IntervalIntegrable (fun τ ↦ posWeight N p t τ * |b τ|) volume Rt s := by
      simpa only [lo, hi, min_eq_left hle, max_eq_right hle] using h_abs_eq
    exact ⟨hm1, hm2⟩
  · have hm1 : IntervalIntegrable (fun τ ↦ posWeight N p t τ * b τ) volume s Rt := by
      simpa only [lo, hi, min_eq_right hle, max_eq_left hle] using h_main.1
    have hm2 : IntervalIntegrable (fun τ ↦ posWeight N p t τ * |b τ|) volume s Rt := by
      simpa only [lo, hi, min_eq_right hle, max_eq_left hle] using h_abs_eq
    exact ⟨hm1.symm, hm2.symm⟩

private lemma radialZeroModePos_deriv_bound {N : ℕ} {p t M : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (ht : 0 ≤ t) (hM : 0 ≤ M) (b : ℝ → ℝ) (hb_cont : ContinuousOn b (Ioo 0 1))
    (hb_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b r| ≤ M) :
    let K : ℝ := (1 + betaParam N p) ^ (p / (p - 1)) *
      (betaParam N p ^ (-(p / (p - 1))) / (xiParam N p - 1) + betaParam N p)
    0 < K ∧ ∀ r ∈ Ioo (0 : ℝ) 1,
      r ^ (sigmaParam p + 1) *
        |(posWeight N p t r)⁻¹ *
          (∫ τ in transitionRadius N p t..r, posWeight N p t τ * b τ)| ≤ K * M := by
  intro K
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hxi1 : 0 < xiParam N p - 1 := xiParam_sub_one_pos hN hp_lo
  have hxi : 1 < xiParam N p := one_lt_xiParam hN hp_lo
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hK_pos : 0 < K := by positivity
  refine ⟨hK_pos, fun r hr ↦ ?_⟩
  set Rt : ℝ := transitionRadius N p t
  have hRt_mem : Rt ∈ Ioc (0 : ℝ) 1 := transitionRadius_mem_Ioc hN hp_lo
  have hw_pos : 0 < posWeight N p t r := posWeight_pos hN hp_lo ht hr.1
  have hint_pair := intervalIntegrable_posWeight_mul hN hp_lo ht hM b hb_cont hb_bdd ⟨hr.1, hr.2.le⟩
  have hpref : r ^ (sigmaParam p + 1) * (posWeight N p t r)⁻¹ =
      r ^ (xiParam N p - 1) * (t * r ^ (xiParam N p - 1) + betaParam N p) ^ (-(p / (p - 1))) := by
    rw [posWeight_def, mul_inv, ← Real.rpow_neg hr.1.le,
      ← Real.rpow_neg (by linarith [mul_nonneg ht (Real.rpow_nonneg hr.1.le (xiParam N p - 1))]),
      mul_left_comm, ← mul_assoc, ← Real.rpow_add hr.1]
    congr 2; linarith [posWeight_exponent_sub_sigma hN hp_lo]
  have htau_bdd : ∀ τ ∈ Ioo (0 : ℝ) 1, posWeight N p t τ * |b τ| ≤
      M * (τ ^ (-xiParam N p) * (t * τ ^ (xiParam N p - 1) + betaParam N p) ^ (p / (p - 1))) := by
    intro τ hτ
    have hb_le : |b τ| ≤ M * τ ^ (-(sigmaParam p + 2)) := by
      rw [Real.rpow_neg hτ.1.le, ← div_eq_mul_inv]
      exact (le_div_iff₀' (Real.rpow_pos_of_pos hτ.1 _)).mpr (hb_bdd τ hτ)
    calc posWeight N p t τ * |b τ|
        ≤ posWeight N p t τ * (M * τ ^ (-(sigmaParam p + 2))) :=
          mul_le_mul_of_nonneg_left hb_le (posWeight_pos hN hp_lo ht hτ.1).le
      _ = M * (τ ^ ((N : ℝ) - 1 - p / betaParam N p) * τ ^ (-(sigmaParam p + 2)) *
            (t * τ ^ (xiParam N p - 1) + betaParam N p) ^ (p / (p - 1))) := by
          rw [posWeight_def]; ring
      _ = M * (τ ^ (-xiParam N p) *
            (t * τ ^ (xiParam N p - 1) + betaParam N p) ^ (p / (p - 1))) := by
          rw [← Real.rpow_add hτ.1, ← sub_eq_add_neg, posWeight_exponent_sub_sigma hN hp_lo]
  rw [abs_mul, abs_of_pos (inv_pos.mpr hw_pos), ← mul_assoc, hpref]
  have hpow_pos : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  rcases le_or_gt r Rt with hrRt | hRtr
  · have h_tτ_le_one : ∀ τ ∈ Ioo r Rt, t * τ ^ (xiParam N p - 1) ≤ 1 := fun τ hτ ↦ by
      by_cases ht1 : t ≤ 1
      · have hRt1 : Rt = 1 := by simp [Rt, transitionRadius_def, ht1]
        rw [hRt1] at hτ
        have hτ1 : τ ^ (xiParam N p - 1) ≤ 1 :=
          Real.rpow_le_one (hr.1.trans hτ.1).le hτ.2.le hxi1.le
        nlinarith
      · have hτ_le : τ ^ (xiParam N p - 1) ≤ Rt ^ (xiParam N p - 1) :=
          Real.rpow_le_rpow (hr.1.trans hτ.1).le hτ.2.le hxi1.le
        calc t * τ ^ (xiParam N p - 1) ≤ t * Rt ^ (xiParam N p - 1) :=
              mul_le_mul_of_nonneg_left hτ_le ht
          _ = 1 := mul_transitionRadius_rpow hN hp_lo (lt_of_not_ge ht1)
    have h_not_mem : (0 : ℝ) ∉ [[r, Rt]] := by
      rw [uIcc_of_le hrRt]; exact fun h0 ↦ by linarith [hr.1, h0.1]
    have hint_pow : IntervalIntegrable (fun τ : ℝ ↦
        M * ((1 + betaParam N p) ^ (p / (p - 1)) * τ ^ (-xiParam N p))) volume r Rt :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr h_not_mem)).const_mul _ |>.const_mul _
    have h_abs : |∫ τ in Rt..r, posWeight N p t τ * b τ| ≤
        ∫ τ in r..Rt, M * ((1 + betaParam N p) ^ (p / (p - 1)) * τ ^ (-xiParam N p)) := by
      rw [intervalIntegral.integral_symm r Rt, abs_neg]
      have h1 :
          |∫ τ in r..Rt, posWeight N p t τ * b τ| ≤ ∫ τ in r..Rt, posWeight N p t τ * |b τ| := by
        refine (intervalIntegral.abs_integral_le_integral_abs hrRt).trans_eq ?_
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le hrRt] at hτ
        by_cases hτ_eq : τ = r
        · subst hτ_eq
          have hw' : 0 < posWeight N p t τ := by
            rw [posWeight_eq_radialWeight]; exact radialWeight_pos hN hp_lo ht hr.1
          rw [abs_mul, abs_of_pos hw']
        · have hτ_pos : 0 < τ := hr.1.trans (lt_of_le_of_ne hτ.1 (Ne.symm hτ_eq))
          have hw' : 0 < posWeight N p t τ := by
            rw [posWeight_eq_radialWeight]; exact radialWeight_pos hN hp_lo ht hτ_pos
          rw [abs_mul, abs_of_pos hw']
      refine h1.trans
        (intervalIntegral.integral_mono_on_of_le_Ioo hrRt hint_pair.2.symm hint_pow ?_)
      intro τ hτ
      have hτ_mem : τ ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans hτ.1, hτ.2.trans_le hRt_mem.2⟩
      have hbase_le : (t * τ ^ (xiParam N p - 1) + betaParam N p) ^ (p / (p - 1)) ≤
          (1 + betaParam N p) ^ (p / (p - 1)) :=
        Real.rpow_le_rpow (add_nonneg (mul_nonneg ht (Real.rpow_nonneg hτ_mem.1.le _)) hβ.le)
          (by linarith [h_tτ_le_one τ hτ]) hpow_pos.le
      calc posWeight N p t τ * |b τ|
          ≤ M * (τ ^ (-xiParam N p) *
              (t * τ ^ (xiParam N p - 1) + betaParam N p) ^ (p / (p - 1))) := htau_bdd τ hτ_mem
        _ ≤ M * (τ ^ (-xiParam N p) * (1 + betaParam N p) ^ (p / (p - 1))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hbase_le (Real.rpow_nonneg hτ_mem.1.le _)) hM
        _ = M * ((1 + betaParam N p) ^ (p / (p - 1)) * τ ^ (-xiParam N p)) := by ring
    have hint_upper : ∫ τ in r..Rt,
          M * ((1 + betaParam N p) ^ (p / (p - 1)) * τ ^ (-xiParam N p)) ≤
        M * ((1 + betaParam N p) ^ (p / (p - 1)) *
          (r ^ (1 - xiParam N p) / (xiParam N p - 1))) := by
      have hint_eval : ∫ τ in r..Rt, τ ^ (-xiParam N p) =
          (r ^ (1 - xiParam N p) - Rt ^ (1 - xiParam N p)) / (xiParam N p - 1) := by
        rw [integral_rpow (Or.inr ⟨by linarith, h_not_mem⟩)]
        have h_e1 : -xiParam N p + 1 = 1 - xiParam N p := by ring
        have h_e2 : 1 - xiParam N p = -(xiParam N p - 1) := by ring
        rw [h_e1, h_e2, div_neg]; ring
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hint_eval]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg hRt_mem.1.le _)) hxi1.le)
        (Real.rpow_nonneg (by linarith) _)) hM
    have hbase_r : (t * r ^ (xiParam N p - 1) + betaParam N p) ^ (-(p / (p - 1))) ≤
        betaParam N p ^ (-(p / (p - 1))) :=
      Real.rpow_le_rpow_of_nonpos hβ
        (by linarith [mul_nonneg ht (Real.rpow_nonneg hr.1.le (xiParam N p - 1))])
        (neg_nonpos.mpr hpow_pos.le)
    have h_cancel : r ^ (xiParam N p - 1) * r ^ (1 - xiParam N p) = 1 := by
      rw [← Real.rpow_add hr.1]; simp
    have h_pos_rem : 0 ≤ (1 + betaParam N p) ^ (p / (p - 1)) * betaParam N p * M :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) hβ.le) hM
    calc r ^ (xiParam N p - 1) * (t * r ^ (xiParam N p - 1) + betaParam N p) ^ (-(p / (p - 1))) *
          |∫ τ in Rt..r, posWeight N p t τ * b τ|
        ≤ r ^ (xiParam N p - 1) * betaParam N p ^ (-(p / (p - 1))) *
            (M * ((1 + betaParam N p) ^ (p / (p - 1)) *
              (r ^ (1 - xiParam N p) / (xiParam N p - 1)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbase_r (Real.rpow_nonneg hr.1.le _))
            (h_abs.trans hint_upper) (abs_nonneg _)
            (mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.rpow_nonneg hβ.le _))
      _ = M * ((1 + betaParam N p) ^ (p / (p - 1)) *
            (betaParam N p ^ (-(p / (p - 1))) / (xiParam N p - 1))) *
            (r ^ (xiParam N p - 1) * r ^ (1 - xiParam N p)) := by ring
      _ = M * ((1 + betaParam N p) ^ (p / (p - 1)) *
            (betaParam N p ^ (-(p / (p - 1))) / (xiParam N p - 1))) := by rw [h_cancel, mul_one]
      _ ≤ K * M := by dsimp only [K]; linarith
  · have ht_gt : 1 < t := by
      by_contra hle
      have hRt1 : Rt = 1 := by simp [Rt, transitionRadius_def, not_lt.mp hle]
      linarith [hr.2, hRt1]
    have h_one_le_tτ : ∀ τ ∈ Ioo Rt r, 1 ≤ t * τ ^ (xiParam N p - 1) := fun τ hτ ↦ by
      have hRt_le : Rt ^ (xiParam N p - 1) ≤ τ ^ (xiParam N p - 1) :=
        Real.rpow_le_rpow hRt_mem.1.le hτ.1.le hxi1.le
      calc (1 : ℝ) = t * Rt ^ (xiParam N p - 1) := (mul_transitionRadius_rpow hN hp_lo ht_gt).symm
        _ ≤ t * τ ^ (xiParam N p - 1) := mul_le_mul_of_nonneg_left hRt_le ht
    have hβ_inv_pos : 0 < 1 / betaParam N p := one_div_pos.mpr hβ
    have hint_pow : IntervalIntegrable (fun τ : ℝ ↦
        M * (((1 + betaParam N p) * t) ^ (p / (p - 1)) * τ ^ (1 / betaParam N p - 1)))
        volume Rt r :=
      (intervalIntegral.intervalIntegrable_rpow'
        (by linarith [hβ_inv_pos])).const_mul _ |>.const_mul _
    have h_abs : |∫ τ in Rt..r, posWeight N p t τ * b τ| ≤
        ∫ τ in Rt..r, M * (((1 + betaParam N p) * t) ^ (p / (p - 1)) *
          τ ^ (1 / betaParam N p - 1)) := by
      have h1 : |∫ τ in Rt..r, posWeight N p t τ * b τ| ≤
          ∫ τ in Rt..r, posWeight N p t τ * |b τ| := by
        refine (intervalIntegral.abs_integral_le_integral_abs hRtr.le).trans_eq ?_
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le hRtr.le] at hτ
        have hw' : 0 < posWeight N p t τ := by
          rw [posWeight_eq_radialWeight]
          exact radialWeight_pos hN hp_lo ht (hRt_mem.1.trans_le hτ.1)
        rw [abs_mul, abs_of_pos hw']
      refine h1.trans (intervalIntegral.integral_mono_on_of_le_Ioo hRtr.le hint_pair.2 hint_pow ?_)
      intro τ hτ
      have hτ_mem : τ ∈ Ioo (0 : ℝ) 1 := ⟨hRt_mem.1.trans hτ.1, hτ.2.trans hr.2⟩
      have hbase_le : t * τ ^ (xiParam N p - 1) + betaParam N p ≤
          (1 + betaParam N p) * (t * τ ^ (xiParam N p - 1)) := by
        have h_one := h_one_le_tτ τ hτ; nlinarith
      have hpow_le : (t * τ ^ (xiParam N p - 1) + betaParam N p) ^ (p / (p - 1)) ≤
          ((1 + betaParam N p) * t) ^ (p / (p - 1)) *
            τ ^ ((xiParam N p - 1) * (p / (p - 1))) := by
        calc (t * τ ^ (xiParam N p - 1) + betaParam N p) ^ (p / (p - 1))
            ≤ ((1 + betaParam N p) * (t * τ ^ (xiParam N p - 1))) ^ (p / (p - 1)) :=
              Real.rpow_le_rpow (add_nonneg (mul_nonneg ht (Real.rpow_nonneg hτ_mem.1.le _)) hβ.le)
                hbase_le hpow_pos.le
          _ = (((1 + betaParam N p) * t) * τ ^ (xiParam N p - 1)) ^ (p / (p - 1)) := by
              rw [mul_assoc]
          _ = ((1 + betaParam N p) * t) ^ (p / (p - 1)) *
                (τ ^ (xiParam N p - 1)) ^ (p / (p - 1)) :=
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hτ_mem.1.le _)
          _ = ((1 + betaParam N p) * t) ^ (p / (p - 1)) *
                τ ^ ((xiParam N p - 1) * (p / (p - 1))) := by rw [← Real.rpow_mul hτ_mem.1.le]
      calc posWeight N p t τ * |b τ|
          ≤ M * (τ ^ (-xiParam N p) *
              (t * τ ^ (xiParam N p - 1) + betaParam N p) ^ (p / (p - 1))) := htau_bdd τ hτ_mem
        _ ≤ M * (τ ^ (-xiParam N p) * (((1 + betaParam N p) * t) ^ (p / (p - 1)) *
              τ ^ ((xiParam N p - 1) * (p / (p - 1))))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hτ_mem.1.le _)) hM
        _ = M * (((1 + betaParam N p) * t) ^ (p / (p - 1)) *
              (τ ^ ((xiParam N p - 1) * (p / (p - 1))) * τ ^ (-xiParam N p))) := by ring
        _ = M * (((1 + betaParam N p) * t) ^ (p / (p - 1)) *
              τ ^ (1 / betaParam N p - 1)) := by
            rw [← Real.rpow_add hτ_mem.1, ← sub_eq_add_neg, posWeight_outer_exponent hN hp_lo]
    have hint_upper : ∫ τ in Rt..r, M * (((1 + betaParam N p) * t) ^ (p / (p - 1)) *
          τ ^ (1 / betaParam N p - 1)) ≤
        M * (((1 + betaParam N p) * t) ^ (p / (p - 1)) *
          (betaParam N p * r ^ (1 / betaParam N p))) := by
      have hint_eval : ∫ τ in Rt..r, τ ^ (1 / betaParam N p - 1) =
          (r ^ (1 / betaParam N p) - Rt ^ (1 / betaParam N p)) / (1 / betaParam N p) := by
        rw [integral_rpow (Or.inl (by linarith [hβ_inv_pos]))]
        have h_e1 : 1 / betaParam N p - 1 + 1 = 1 / betaParam N p := by ring
        rw [h_e1]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hint_eval]
      have h_sub_le : (r ^ (1 / betaParam N p) - Rt ^ (1 / betaParam N p)) / (1 / betaParam N p) ≤
          betaParam N p * r ^ (1 / betaParam N p) := by
        rw [div_eq_mul_one_div, one_div_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg hRt_mem.1.le _)) hβ.le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_sub_le
        (Real.rpow_nonneg (by positivity) _)) hM
    have hbase_r_le : (t * r ^ (xiParam N p - 1) + betaParam N p) ^ (-(p / (p - 1))) ≤
        t ^ (-(p / (p - 1))) * r ^ (-((xiParam N p - 1) * (p / (p - 1)))) := by
      calc (t * r ^ (xiParam N p - 1) + betaParam N p) ^ (-(p / (p - 1)))
          ≤ (t * r ^ (xiParam N p - 1)) ^ (-(p / (p - 1))) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos (by linarith) (Real.rpow_pos_of_pos hr.1 _))
              (le_add_of_nonneg_right hβ.le) (neg_nonpos.mpr hpow_pos.le)
        _ = t ^ (-(p / (p - 1))) * (r ^ (xiParam N p - 1)) ^ (-(p / (p - 1))) :=
            Real.mul_rpow (by linarith) (Real.rpow_nonneg hr.1.le _)
        _ = t ^ (-(p / (p - 1))) * r ^ (-((xiParam N p - 1) * (p / (p - 1)))) := by
            rw [← Real.rpow_mul hr.1.le, mul_neg]
    have ht_cancel : t ^ (-(p / (p - 1))) * ((1 + betaParam N p) * t) ^ (p / (p - 1)) =
        (1 + betaParam N p) ^ (p / (p - 1)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), mul_left_comm,
        Real.rpow_neg (by positivity), inv_mul_cancel₀ (Real.rpow_pos_of_pos (by linarith) _).ne',
        mul_one]
    have hr_cancel : r ^ (xiParam N p - 1) * r ^ (-((xiParam N p - 1) * (p / (p - 1)))) *
        r ^ (1 / betaParam N p) = 1 := by
      rw [← Real.rpow_add hr.1, ← Real.rpow_add hr.1]
      have hexp : xiParam N p - 1 + -((xiParam N p - 1) * (p / (p - 1))) +
          1 / betaParam N p = 0 := by linarith [posWeight_outer_exponent hN hp_lo]
      rw [hexp, Real.rpow_zero]
    have h_pos_rem : 0 ≤ (1 + betaParam N p) ^ (p / (p - 1)) *
        (betaParam N p ^ (-(p / (p - 1))) / (xiParam N p - 1)) * M :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (div_nonneg (Real.rpow_nonneg hβ.le _) hxi1.le)) hM
    calc r ^ (xiParam N p - 1) * (t * r ^ (xiParam N p - 1) + betaParam N p) ^ (-(p / (p - 1))) *
          |∫ τ in Rt..r, posWeight N p t τ * b τ|
        ≤ r ^ (xiParam N p - 1) *
            (t ^ (-(p / (p - 1))) * r ^ (-((xiParam N p - 1) * (p / (p - 1))))) *
            (M * (((1 + betaParam N p) * t) ^ (p / (p - 1)) *
              (betaParam N p * r ^ (1 / betaParam N p)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbase_r_le (Real.rpow_nonneg hr.1.le _))
            (h_abs.trans hint_upper) (abs_nonneg _)
            (mul_nonneg (Real.rpow_nonneg hr.1.le _)
              (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hr.1.le _)))
      _ = M * betaParam N p *
            (t ^ (-(p / (p - 1))) * ((1 + betaParam N p) * t) ^ (p / (p - 1))) *
            (r ^ (xiParam N p - 1) * r ^ (-((xiParam N p - 1) * (p / (p - 1)))) *
              r ^ (1 / betaParam N p)) := by ring
      _ = M * ((1 + betaParam N p) ^ (p / (p - 1)) * betaParam N p) := by
          rw [ht_cancel, hr_cancel, mul_one]; ring
      _ ≤ K * M := by dsimp only [K]; linarith

private lemma radialZeroModePos_core {N : ℕ} {p t M : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (b : ℝ → ℝ) (hb_cont : ContinuousOn b (Ioo 0 1))
    (hb_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b r| ≤ M) :
    ContDiffOn ℝ 2 (radialZeroModePos N p t b) (Ioo 0 1) ∧
    ContinuousOn (radialZeroModePos N p t b) (Ioc 0 1) ∧
    radialZeroModePos N p t b 1 = 0 ∧
    (∀ r ∈ Ioo (0 : ℝ) 1,
      -deriv (deriv (radialZeroModePos N p t b)) r -
        ((N : ℝ) - 1) * deriv (radialZeroModePos N p t b) r / r +
        p * deriv (radialZeroModePos N p t b) r / (betaParam N p * r + t * r ^ xiParam N p) = b r) ∧
    (∀ r ∈ Ioo (0 : ℝ) 1,
      r ^ sigmaParam p * |radialZeroModePos N p t b r| +
        r ^ (sigmaParam p + 1) * |deriv (radialZeroModePos N p t b) r| ≤
        ((1 + 1 / sigmaParam p) * ((1 + betaParam N p) ^ (p / (p - 1)) *
          (betaParam N p ^ (-(p / (p - 1))) / (xiParam N p - 1) + betaParam N p))) * M) := by
  have h_bd := radialZeroModePos_deriv_bound hN hp_lo ht hM b hb_cont hb_bdd
  have hcore := radialMode_core_of_integrating_factor (c := p) (R₀ := transitionRadius N p t)
    hN hp_lo hp_hi ht h_bd.1 hM b hb_cont
    (fun s hs ↦ by
      simpa only [posWeight_eq_radialWeight] using
        (intervalIntegrable_posWeight_mul hN hp_lo ht hM b hb_cont hb_bdd hs).1)
    (fun r hr ↦ by
      simpa only [posWeight_eq_radialWeight] using h_bd.2 r hr)
  have h_eq : (fun r ↦ ∫ s in r..1, (radialWeight N p p t s)⁻¹ *
      (∫ τ in transitionRadius N p t..s, radialWeight N p p t τ * b τ)) =
      radialZeroModePos N p t b := by
    ext r; simp_rw [radialZeroModePos_def, posWeight_eq_radialWeight]
  rwa [h_eq] at hcore

/-- **Weighted radial (`k = 0`) mode solver and uniform `C¹` estimate for `L_t^+`.** -/
theorem exists_radialZeroMode_pos {N : ℕ} {p : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) :
    ∃ C > 0, ∀ {t M : ℝ}, 0 ≤ t → 0 ≤ M → ∀ b : ℝ → ℝ, ContinuousOn b (Ioo 0 1) →
      (∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b r| ≤ M) →
      let a := radialZeroModePos N p t b
      ContDiffOn ℝ 2 a (Ioo 0 1) ∧ ContinuousOn a (Ioc 0 1) ∧ a 1 = 0 ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        -deriv (deriv a) r - ((N : ℝ) - 1) * deriv a r / r +
          p * deriv a r / (betaParam N p * r + t * r ^ xiParam N p) = b r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        r ^ sigmaParam p * |a r| + r ^ (sigmaParam p + 1) * |deriv a r| ≤ C * M) := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
  have hxi1 : 0 < xiParam N p - 1 := xiParam_sub_one_pos hN hp_lo
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  set K : ℝ := (1 + betaParam N p) ^ (p / (p - 1)) *
    (betaParam N p ^ (-(p / (p - 1))) / (xiParam N p - 1) + betaParam N p)
  refine ⟨(1 + 1 / sigmaParam p) * K, by positivity, ?_⟩
  intro t M ht hM b hb_cont hb_bdd
  exact radialZeroModePos_core hN hp_lo hp_hi ht hM b hb_cont hb_bdd

/-- **Normalized `$k = 0$` mode estimate for `L_t^+` (`M = 1` specialization).** -/
theorem exists_radialZeroMode_pos_one {N : ℕ} {p : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ b : ℝ → ℝ, ContinuousOn b (Ioo 0 1) →
      (∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b r| ≤ 1) →
      let a := radialZeroModePos N p t b
      ContDiffOn ℝ 2 a (Ioo 0 1) ∧ ContinuousOn a (Ioc 0 1) ∧ a 1 = 0 ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        -deriv (deriv a) r - ((N : ℝ) - 1) * deriv a r / r +
          p * deriv a r / (betaParam N p * r + t * r ^ xiParam N p) = b r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        r ^ sigmaParam p * |a r| + r ^ (sigmaParam p + 1) * |deriv a r| ≤ C) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_radialZeroMode_pos hN hp_lo hp_hi
  exact ⟨C, hC_pos, fun ht b hb_cont hb_bdd ↦ by
    simpa only [mul_one] using hC ht zero_le_one b hb_cont hb_bdd⟩

private lemma radialZeroModePos_integrable_outer {N : ℕ} {p t M : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (b : ℝ → ℝ) (hb_cont : ContinuousOn b (Ioo 0 1))
    (hb_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b r| ≤ M)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    IntervalIntegrable (fun s ↦ (posWeight N p t s)⁻¹ *
      (∫ τ in transitionRadius N p t..s, posWeight N p t τ * b τ)) volume r 1 := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have h_deriv_bd := radialZeroModePos_deriv_bound hN hp_lo ht hM b hb_cont hb_bdd
  set K : ℝ := (1 + betaParam N p) ^ (p / (p - 1)) *
    (betaParam N p ^ (-(p / (p - 1))) / (xiParam N p - 1) + betaParam N p)
  set Rt : ℝ := transitionRadius N p t
  set f : ℝ → ℝ := fun s ↦ (posWeight N p t s)⁻¹ * (∫ τ in Rt..s, posWeight N p t τ * b τ)
  have hw_cont : ContinuousOn (posWeight N p t) (Ioo 0 1) := fun τ hτ ↦
    (contDiffAt_posWeight hN hp_lo ht hτ.1).continuousAt.continuousWithinAt
  have hG_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt
      (fun u ↦ ∫ τ in Rt..u, posWeight N p t τ * b τ) (posWeight N p t s * b s) s := fun s hs ↦
    intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_posWeight_mul hN hp_lo ht hM b hb_cont hb_bdd ⟨hs.1, hs.2.le⟩).1
      ⟨Ioo 0 1, isOpen_Ioo.mem_nhds hs,
        (hw_cont.mul hb_cont).aestronglyMeasurable measurableSet_Ioo⟩
      (((contDiffAt_posWeight hN hp_lo ht hs.1).continuousAt).mul
        (hb_cont.continuousAt (isOpen_Ioo.mem_nhds hs)))
  have hf_cont : ContinuousOn f (Ioo 0 1) := by
    have hw_inv : ContinuousOn (fun s ↦ (posWeight N p t s)⁻¹) (Ioo 0 1) := fun s hs ↦
      ((contDiffAt_posWeight hN hp_lo ht hs.1).continuousAt.inv₀
        (posWeight_pos hN hp_lo ht hs.1).ne').continuousWithinAt
    exact hw_inv.mul (fun s hs ↦ (hG_deriv s hs).continuousAt.continuousWithinAt)
  refine (intervalIntegrable_of_continuousOn_Ioo_bounded
    (C := K * M * r ^ (-(sigmaParam p + 1))) hr.1 hr.2 le_rfl hf_cont fun s hs hrs _ ↦ ?_).1
  have hσ1 : 0 ≤ sigmaParam p + 1 := by
    rw [sigmaParam_add_one_eq hp1.ne']; exact one_div_nonneg.mpr (sub_pos.mpr hp1).le
  have h1 : |f s| ≤ K * M / s ^ (sigmaParam p + 1) :=
    (le_div_iff₀' (Real.rpow_pos_of_pos hs.1 _)).mpr (h_deriv_bd.2 s hs)
  calc |f s| ≤ K * M / s ^ (sigmaParam p + 1) := h1
    _ ≤ K * M / r ^ (sigmaParam p + 1) := div_le_div_of_nonneg_left
        (mul_nonneg h_deriv_bd.1.le hM) (Real.rpow_pos_of_pos hr.1 _)
        (Real.rpow_le_rpow hr.1.le hrs hσ1)
    _ = K * M * r ^ (-(sigmaParam p + 1)) := by rw [div_eq_mul_inv, Real.rpow_neg hr.1.le]

private noncomputable def radialZeroSolverPosAux (N : ℕ) (p t : ℝ)
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t) :
    WeightedC0Space N p →L[ℝ] WeightedC1ZeroSpace N p := by
  classical
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
  have hxi1 : 0 < xiParam N p - 1 := xiParam_sub_one_pos hN hp_lo
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  let K : ℝ := (1 + betaParam N p) ^ (p / (p - 1)) *
    (betaParam N p ^ (-(p / (p - 1))) / (xiParam N p - 1) + betaParam N p)
  let C : ℝ := (1 + 1 / sigmaParam p) * K
  let bOf : WeightedC0Space N p → ℝ → ℝ := fun f r ↦
    TauCeti.sphericalMean (f : EuclideanSpace ℝ (Fin N) → ℝ) r 0
  let mapFn : WeightedC0Space N p → WeightedC1ZeroSpace N p := fun f ↦
    let hb := radialMeanC0_radial_profile hN f
    let hc := radialZeroModePos_core hN hp_lo hp_hi ht (norm_nonneg (radialMeanC0 f)) (bOf f)
      hb.1 hb.2.1
    let hl := radial_weighted_C1_of_ODE hN hp_lo ht (radialZeroModePos N p t (bOf f)) (bOf f)
      hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hb.1
    WeightedC1ZeroSpace.ofBoundaryZero (fun x ↦ radialZeroModePos N p t (bOf f) ‖x‖)
      hl.2.1 hl.1 hl.2.2.1 (mul_nonneg (by positivity) (norm_nonneg (radialMeanC0 f))) hl.2.2.2.1
  have h_congr : ∀ (g₁ g₂ : ℝ → ℝ) (r : ℝ), r ∈ Ioo (0 : ℝ) 1 →
      (∀ τ ∈ Ioo (0 : ℝ) 1, g₁ τ = g₂ τ) →
      radialZeroModePos N p t g₁ r = radialZeroModePos N p t g₂ r := fun g₁ g₂ r hr h_eq ↦ by
    have hRt := transitionRadius_mem_Ioc (t := t) hN hp_lo
    rw [radialZeroModePos_def, radialZeroModePos_def]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne (1 : ℝ)] with s hs1 hs_uIoc
    rw [uIoc_of_le hr.2.le] at hs_uIoc
    have hs_mem : s ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans hs_uIoc.1, lt_of_le_of_ne hs_uIoc.2 hs1⟩
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne (1 : ℝ)] with τ hτ1 hτ_uIoc
    have hτ_mem : τ ∈ Ioo (0 : ℝ) 1 := by
      rcases le_total (transitionRadius N p t) s with hle | hle
      · rw [uIoc_of_le hle] at hτ_uIoc; exact ⟨hRt.1.trans hτ_uIoc.1, hτ_uIoc.2.trans_lt hs_mem.2⟩
      · rw [uIoc_of_ge hle] at hτ_uIoc
        exact ⟨hs_mem.1.trans hτ_uIoc.1, lt_of_le_of_ne (hτ_uIoc.2.trans hRt.2) hτ1⟩
    rw [h_eq τ hτ_mem]
  refine LinearMap.mkContinuous
    { toFun := mapFn
      map_add' := fun f₁ f₂ ↦ WeightedC1ZeroSpace.ext_puncturedBall fun x hx ↦ by
        obtain ⟨hx1, hx0⟩ := mem_puncturedBall_iff.mp hx
        have hrx : ‖x‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.mpr hx0, hx1⟩
        have hb₁ := radialMeanC0_radial_profile hN f₁
        have hb₂ := radialMeanC0_radial_profile hN f₂
        have h1_int := radialZeroModePos_integrable_outer hN hp_lo ht
          (norm_nonneg (radialMeanC0 f₁)) (bOf f₁) hb₁.1 hb₁.2.1 ⟨hrx.1, hrx.2.le⟩
        have h2_int := radialZeroModePos_integrable_outer hN hp_lo ht
          (norm_nonneg (radialMeanC0 f₂)) (bOf f₂) hb₂.1 hb₂.2.1 ⟨hrx.1, hrx.2.le⟩
        have h_add : radialZeroModePos N p t (bOf f₁ + bOf f₂) ‖x‖ =
            radialZeroModePos N p t (bOf f₁) ‖x‖ + radialZeroModePos N p t (bOf f₂) ‖x‖ := by
          rw [radialZeroModePos_def, radialZeroModePos_def, radialZeroModePos_def,
            ← intervalIntegral.integral_add h1_int h2_int]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le hrx.2.le] at hs
          have hs_mem : s ∈ Ioc (0 : ℝ) 1 := ⟨hrx.1.trans_le hs.1, hs.2⟩
          have hi₁ := (intervalIntegrable_posWeight_mul hN hp_lo ht
            (norm_nonneg (radialMeanC0 f₁)) (bOf f₁) hb₁.1 hb₁.2.1 hs_mem).1
          have hi₂ := (intervalIntegrable_posWeight_mul hN hp_lo ht
            (norm_nonneg (radialMeanC0 f₂)) (bOf f₂) hb₂.1 hb₂.2.1 hs_mem).1
          have h_in : ∫ τ in transitionRadius N p t..s, posWeight N p t τ * (bOf f₁ + bOf f₂) τ =
              (∫ τ in transitionRadius N p t..s, posWeight N p t τ * bOf f₁ τ) +
              (∫ τ in transitionRadius N p t..s, posWeight N p t τ * bOf f₂ τ) := by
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
        have h_smul : radialZeroModePos N p t (c • bOf f) ‖x‖ =
            c * radialZeroModePos N p t (bOf f) ‖x‖ := by
          rw [radialZeroModePos_def, radialZeroModePos_def, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          have heq : (fun τ ↦ posWeight N p t τ * (c • bOf f) τ) =
              fun τ ↦ c * (posWeight N p t τ * bOf f τ) :=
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

/-- Bounded linear right-inverse for the radial (`k = 0`) mode of `L_t^+` mapping `f` to the
radial solution of `L_t^+ u = radialMeanC0 f` in `WeightedC1ZeroSpace N p` (extended by `0` outside
the admissible parameter range). -/
noncomputable def radialZeroSolverPos (N : ℕ) (p t : ℝ) :
    WeightedC0Space N p →L[ℝ] WeightedC1ZeroSpace N p := by
  classical
  exact if h : 3 ≤ N ∧ (N : ℝ) / ((N : ℝ) - 1) < p ∧ p < 2 ∧ 0 ≤ t then
    radialZeroSolverPosAux N p t h.1 h.2.1 h.2.2.1 h.2.2.2
  else 0

private lemma radialZeroSolverPos_eq_aux {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t) :
    radialZeroSolverPos N p t = radialZeroSolverPosAux N p t hN hp_lo hp_hi ht := by
  classical
  rw [radialZeroSolverPos]
  split_ifs with h
  · rfl
  · exfalso; exact h ⟨hN, hp_lo, hp_hi, ht⟩

/-- For `3 ≤ N`, `N / (N - 1) < p < 2`, and `0 ≤ t`, `radialZeroSolverPos N p t f` solves
`L_t^+ u = radialMeanC0 f` on `puncturedBallOpens N 1`. -/
theorem solvesLt_radialZeroSolverPos {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t)
    (f : WeightedC0Space N p) :
    solvesLt N p t p (radialZeroSolverPos N p t f) (radialMeanC0 f) := by
  rw [radialZeroSolverPos_eq_aux hN hp_lo hp_hi ht]
  let b : ℝ → ℝ := fun r ↦ TauCeti.sphericalMean (f : EuclideanSpace ℝ (Fin N) → ℝ) r 0
  have hb := radialMeanC0_radial_profile hN f
  have hc := radialZeroModePos_core hN hp_lo hp_hi ht (norm_nonneg (radialMeanC0 f)) b hb.1 hb.2.1
  have hl := radial_weighted_C1_of_ODE hN hp_lo ht (radialZeroModePos N p t b) b
    hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hb.1
  have h_eq_u : Set.EqOn (fun x ↦ radialZeroModePos N p t b ‖x‖)
      (radialZeroSolverPosAux N p t hN hp_lo hp_hi ht f : EuclideanSpace ℝ (Fin N) → ℝ)
      (puncturedBallOpens N 1) := fun x hx ↦ by
    dsimp only [radialZeroSolverPosAux, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [WeightedC1ZeroSpace.ofBoundaryZero_apply_of_mem_puncturedBall _ _ _ _ _ _
      (mem_puncturedBall_iff.mpr (mem_puncturedBallOpens_iff.mp hx))]
  have hsol_lt := hl.2.2.2.2
  rw [solvesLt_def] at hsol_lt ⊢
  refine (solvesNegLaplacianOn_congr h_eq_u fun x hx ↦ ?_).mp hsol_lt
  have h_grad : ∇ (fun y : EuclideanSpace ℝ (Fin N) ↦ radialZeroModePos N p t b ‖y‖) x =
      ∇ (radialZeroSolverPosAux N p t hN hp_lo hp_hi ht f : EuclideanSpace ℝ (Fin N) → ℝ) x :=
    Filter.EventuallyEq.gradient_eq (by
      filter_upwards [(puncturedBallOpens N 1).isOpen.mem_nhds hx] with y hy; exact h_eq_u hy)
  have hb_eq : b ‖x‖ = (radialMeanC0 f) x :=
    hb.2.2 x (mem_puncturedBall_iff.mpr (mem_puncturedBallOpens_iff.mp hx))
  rw [hb_eq, h_grad]

/-- Uniform (`t`-independent) boundedness of `radialZeroSolverPos N p t` in terms of
`‖radialMeanC0 f‖` and operator norm `‖radialZeroSolverPos N p t‖`. -/
theorem norm_radialZeroSolverPos_le {N : ℕ} {p : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t →
      ‖radialZeroSolverPos N p t‖ ≤ C ∧
      ∀ f : WeightedC0Space N p, ‖radialZeroSolverPos N p t f‖ ≤ C * ‖radialMeanC0 f‖ := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
  have hxi1 : 0 < xiParam N p - 1 := xiParam_sub_one_pos hN hp_lo
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  set K : ℝ := (1 + betaParam N p) ^ (p / (p - 1)) *
    (betaParam N p ^ (-(p / (p - 1))) / (xiParam N p - 1) + betaParam N p)
  set C : ℝ := (1 + 1 / sigmaParam p) * K
  refine ⟨C, by positivity, fun {t} ht ↦ ⟨?_, fun f ↦ ?_⟩⟩
  · rw [radialZeroSolverPos_eq_aux hN hp_lo hp_hi ht]
    refine LinearMap.mkContinuous_norm_le _ (by positivity) fun f ↦ ?_
    exact (WeightedC1ZeroSpace.norm_ofBoundaryZero_le _ _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (norm_radialMeanC0_le f) (by positivity))
  · rw [radialZeroSolverPos_eq_aux hN hp_lo hp_hi ht]
    refine (WeightedC1ZeroSpace.norm_ofBoundaryZero_le _ _ _ _ _ _).trans_eq rfl

end Papers.arxiv_2503_09818
