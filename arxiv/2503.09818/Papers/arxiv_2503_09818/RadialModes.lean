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

public import Papers.arxiv_2503_09818.RadialZeroModeSolvers

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial ODE Solvers (`k = 0`) and Zero-`t` Euler Mode Theory

This module establishes the explicit integrating-factor radial (`k = 0`) ODE solvers for `L_t^+`
and `L_t^-` with `t`-uniform weighted `C¹` estimates, constructs the corresponding bounded linear
right-inverse operators `radialZeroSolverPos` and `radialZeroSolverNeg` from `WeightedC0Space N p`
to `WeightedC1ZeroSpace N p`, and develops the variation-of-parameters Euler mode solver at `t = 0`
for all angular eigenvalue parameters `μ ≥ N - 1` (in particular all spherical harmonic modes
`k ≥ 0`).

## Main declarations

- `Papers.arxiv_2503_09818.posWeight`, `Papers.arxiv_2503_09818.transitionRadius`,
  `Papers.arxiv_2503_09818.radialZeroModePos`,
  `Papers.arxiv_2503_09818.exists_radialZeroMode_pos`,
  `Papers.arxiv_2503_09818.exists_radialZeroMode_pos_one`: explicit integrating factor and
  radial (`k = 0`) ODE solution for `L_t^+` with `t`-uniform weighted bounds (via
  `Papers.arxiv-2503.09818.RadialModesCore` and `Papers.arxiv-2503.09818.RadialZeroModeSolvers`).
- `Papers.arxiv_2503_09818.radialZeroSolverPos`: bounded linear right-inverse for `L_t^+` on
  radial spherical means (`radialMeanC0 f`).
- `Papers.arxiv_2503_09818.negWeight`, `Papers.arxiv_2503_09818.radialZeroModeNeg`,
  `Papers.arxiv_2503_09818.exists_radialZeroMode_neg`,
  `Papers.arxiv_2503_09818.exists_radialZeroMode_neg_one`: explicit integrating factor and
  radial (`k = 0`) ODE solution for `L_t^-` with `t`-uniform weighted bounds.
- `Papers.arxiv_2503_09818.radialZeroSolverNeg`: bounded linear right-inverse for `L_t^-` on
  radial spherical means (`radialMeanC0 f`).
- `Papers.arxiv_2503_09818.eulerRootPos`, `Papers.arxiv_2503_09818.eulerRootNeg`,
  `Papers.arxiv_2503_09818.eulerModeZeroT`, `Papers.arxiv_2503_09818.eulerModeZeroT_add`,
  `Papers.arxiv_2503_09818.eulerModeZeroT_smul`,
  `Papers.arxiv_2503_09818.exists_eulerModeZeroT_solution`,
  `Papers.arxiv_2503_09818.exists_t_zero_mode_solution`: characteristic Euler roots and linear
  variation-of-parameters solver at `t = 0` for all `μ ≥ N - 1` and all spherical modes `k ≥ 0`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{zeromode_lemma}`: `Papers.arxiv_2503_09818.posWeight`,
  `Papers.arxiv_2503_09818.transitionRadius`,
  `Papers.arxiv_2503_09818.radialZeroModePos`,
  `Papers.arxiv_2503_09818.exists_radialZeroMode_pos`,
  `Papers.arxiv_2503_09818.exists_radialZeroMode_pos_one`,
  `Papers.arxiv_2503_09818.radialZeroSolverPos`.
- `\label{t=0 k nonzero mode}`: `Papers.arxiv_2503_09818.eulerRootPos`,
  `Papers.arxiv_2503_09818.eulerRootNeg`,
  `Papers.arxiv_2503_09818.eulerModeZeroT`,
  `Papers.arxiv_2503_09818.exists_eulerModeZeroT_solution`,
  `Papers.arxiv_2503_09818.exists_t_zero_mode_solution`.
- `\label{k=0 mode lemma}`: `Papers.arxiv_2503_09818.negWeight`,
  `Papers.arxiv_2503_09818.radialZeroModeNeg`,
  `Papers.arxiv_2503_09818.exists_radialZeroMode_neg`,
  `Papers.arxiv_2503_09818.exists_radialZeroMode_neg_one`,
  `Papers.arxiv_2503_09818.radialZeroSolverNeg`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff ENNReal Gradient Interval RealInnerProductSpace

namespace Papers.arxiv_2503_09818

/-! ### Lemma 2.8 (`t=0 k nonzero mode`): Zero-`t` Euler Mode Solver -/

private lemma eulerRoots_sq {N : ℕ} {p κ μ : ℝ} (hN : 3 ≤ N) (hμ : (N : ℝ) - 1 ≤ μ) :
    let gp := eulerRootPos N p κ μ
    let gm := eulerRootNeg N p κ μ
    gp ^ 2 + ((N : ℝ) - 2 - κ / betaParam N p) * gp - μ = 0 ∧
    gm ^ 2 + ((N : ℝ) - 2 - κ / betaParam N p) * gm - μ = 0 ∧
    gp + gm = -(((N : ℝ) - 2) - κ / betaParam N p) ∧ gp * gm = -μ := by
  have hN_real : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have h_disc : 0 ≤ (((N : ℝ) - 2) - κ / betaParam N p) ^ 2 + 4 * μ := by
    have h1 : 0 ≤ (((N : ℝ) - 2) - κ / betaParam N p) ^ 2 := sq_nonneg _
    linarith
  have hsq : Real.sqrt ((((N : ℝ) - 2) - κ / betaParam N p) ^ 2 + 4 * μ) ^ 2 =
      (((N : ℝ) - 2) - κ / betaParam N p) ^ 2 + 4 * μ := Real.sq_sqrt h_disc
  rw [eulerRootPos_def, eulerRootNeg_def]
  exact ⟨by linear_combination (1 / 4 : ℝ) * hsq, by linear_combination (1 / 4 : ℝ) * hsq,
    by ring, by linear_combination -(1 / 4 : ℝ) * hsq⟩

/-- For `3 ≤ N`, `N / (N - 1) < p < 2`, `κ ∈ {p, -p}`, and `N - 1 ≤ μ`, the lower Euler root
obeys `eulerRootNeg N p κ μ + sigmaParam p ≤ -1`, the upper root satisfies
`0 < eulerRootPos N p κ μ`, and the roots are separated with
`eulerRootNeg N p κ μ < eulerRootPos N p κ μ`. -/
theorem eulerRoots_bounds {N : ℕ} {p κ μ : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ : κ = p ∨ κ = -p) (hμ : (N : ℝ) - 1 ≤ μ) :
    eulerRootNeg N p κ μ + sigmaParam p ≤ -1 ∧ 0 < eulerRootPos N p κ μ ∧
    0 < eulerRootPos N p κ μ + sigmaParam p ∧ eulerRootNeg N p κ μ < eulerRootPos N p κ μ := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
  have hxi1 : 0 < xiParam N p - 1 := xiParam_sub_one_pos hN hp_lo
  have hN_real : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hμ_pos : 0 < μ := by linarith
  have h_disc_gt : |((N : ℝ) - 2) - κ / betaParam N p| <
      Real.sqrt ((((N : ℝ) - 2) - κ / betaParam N p) ^ 2 + 4 * μ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))
  have h_gp_pos : 0 < eulerRootPos N p κ μ := by
    rw [eulerRootPos_def]
    linarith [abs_le.mp (le_refl |((N : ℝ) - 2) - κ / betaParam N p|)]
  have h_gm_lt_gp : eulerRootNeg N p κ μ < eulerRootPos N p κ μ := by
    rw [eulerRootNeg_def, eulerRootPos_def]
    linarith [Real.sqrt_pos.mpr (by positivity :
      0 < (((N : ℝ) - 2) - κ / betaParam N p) ^ 2 + 4 * μ)]
  have h_poly_val : (-sigmaParam p - 1) ^ 2 + ((N : ℝ) - 2 - κ / betaParam N p) *
      (-sigmaParam p - 1) - μ ≤ 0 := by
    have h_sig_1 : sigmaParam p + 1 = 1 / (p - 1) := sigmaParam_add_one_eq hp1.ne'
    have hp1_ne : p - 1 ≠ 0 := (sub_pos.mpr hp1).ne'
    have hxi1_ne : xiParam N p - 1 ≠ 0 := hxi1.ne'
    have h_calc : (-sigmaParam p - 1) ^ 2 + ((N : ℝ) - 2 - κ / betaParam N p) *
        (-sigmaParam p - 1) - ((N : ℝ) - 1) =
        ((κ - p) * (xiParam N p - 1)) / (p - 1) ^ 2 := by
      have h_id1 : -sigmaParam p - 1 = -(1 / (p - 1)) := by linarith
      rw [h_id1, betaParam_def]; field_simp [hp1_ne, hxi1_ne]; rw [xiParam_def]; ring
    have hκ_le : κ - p ≤ 0 := by rcases hκ with rfl | rfl <;> linarith
    have h_nonpos : ((κ - p) * (xiParam N p - 1)) / (p - 1) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hκ_le hxi1.le) (sq_nonneg _)
    linarith
  have h_factor : (-sigmaParam p - 1) ^ 2 + ((N : ℝ) - 2 - κ / betaParam N p) *
      (-sigmaParam p - 1) - μ =
      (-sigmaParam p - 1 - eulerRootNeg N p κ μ) * (-sigmaParam p - 1 - eulerRootPos N p κ μ) := by
    have hs := eulerRoots_sq (p := p) (κ := κ) hN hμ
    have h1 : eulerRootPos N p κ μ + eulerRootNeg N p κ μ =
        -(((N : ℝ) - 2) - κ / betaParam N p) := hs.2.2.1
    have h2 : eulerRootPos N p κ μ * eulerRootNeg N p κ μ = -μ := hs.2.2.2
    calc (-sigmaParam p - 1) ^ 2 + ((N : ℝ) - 2 - κ / betaParam N p) * (-sigmaParam p - 1) - μ
        = (-sigmaParam p - 1) ^ 2 -
            (eulerRootPos N p κ μ + eulerRootNeg N p κ μ) * (-sigmaParam p - 1) +
            eulerRootPos N p κ μ * eulerRootNeg N p κ μ := by rw [h1, h2]; ring
      _ = (-sigmaParam p - 1 - eulerRootNeg N p κ μ) *
            (-sigmaParam p - 1 - eulerRootPos N p κ μ) := by ring
  have h_gm_le : eulerRootNeg N p κ μ ≤ -sigmaParam p - 1 := by
    have h_fac_neg : -sigmaParam p - 1 - eulerRootPos N p κ μ < 0 := by linarith
    by_contra hlt
    have h_pos_prod : 0 < (-sigmaParam p - 1 - eulerRootNeg N p κ μ) *
        (-sigmaParam p - 1 - eulerRootPos N p κ μ) :=
      mul_pos_of_neg_of_neg (by linarith) h_fac_neg
    linarith
  exact ⟨by linarith, h_gp_pos, by linarith, h_gm_lt_gp⟩

private lemma intervalIntegrable_euler_neg {N : ℕ} {p κ μ M : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ : κ = p ∨ κ = -p) (hμ : (N : ℝ) - 1 ≤ μ) (hM : 0 ≤ M)
    (b : ℝ → ℝ) (hb_cont : ContinuousOn b (Ioo 0 1))
    (hb_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b r| ≤ M)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    IntervalIntegrable (fun τ ↦ τ ^ (1 - eulerRootNeg N p κ μ) * b τ) volume 0 s ∧
    IntervalIntegrable (fun τ ↦ τ ^ (1 - eulerRootNeg N p κ μ) * |b τ|) volume 0 s := by
  set gm := eulerRootNeg N p κ μ
  have h_bounds := eulerRoots_bounds hN hp_lo hp_hi hκ hμ
  have hint_env : IntervalIntegrable
      (fun τ : ℝ ↦ M * τ ^ (1 - gm - (sigmaParam p + 2))) volume 0 s :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith [h_bounds.1])).const_mul M
  have h_meas : AEStronglyMeasurable (fun τ ↦ τ ^ (1 - gm) * b τ) (volume.restrict (Ι 0 s)) := by
    rw [uIoc_of_le hs.1.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hpow_c : ContinuousOn (fun τ : ℝ ↦ τ ^ (1 - gm)) (Ioo 0 1) := fun τ hτ ↦
      (Real.continuousAt_rpow_const τ _ (Or.inl hτ.1.ne')).continuousWithinAt
    exact ((hpow_c.mul hb_cont).mono (Ioo_subset_Ioo_right hs.2)).aestronglyMeasurable
      measurableSet_Ioo
  have h_le_ae : ∀ᵐ τ ∂(volume.restrict (Ι 0 s)),
      ‖τ ^ (1 - gm) * b τ‖ ≤ ‖M * τ ^ (1 - gm - (sigmaParam p + 2))‖ := by
    rw [uIoc_of_le hs.1.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hb_le : |b τ| ≤ M * τ ^ (-(sigmaParam p + 2)) := by
      rw [Real.rpow_neg hτ.1.le, ← div_eq_mul_inv]
      exact (le_div_iff₀' (Real.rpow_pos_of_pos hτ.1 _)).mpr (hb_bdd τ ⟨hτ.1, hτ.2.trans_le hs.2⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ.1 _),
      abs_of_nonneg (mul_nonneg hM (Real.rpow_nonneg hτ.1.le _))]
    calc τ ^ (1 - gm) * |b τ| ≤ τ ^ (1 - gm) * (M * τ ^ (-(sigmaParam p + 2))) :=
          mul_le_mul_of_nonneg_left hb_le (Real.rpow_nonneg hτ.1.le _)
      _ = M * (τ ^ (1 - gm) * τ ^ (-(sigmaParam p + 2))) := by ring
      _ = M * τ ^ (1 - gm - (sigmaParam p + 2)) := by
          rw [← Real.rpow_add hτ.1, ← sub_eq_add_neg]
  have hint_main : IntervalIntegrable (fun τ ↦ τ ^ (1 - gm) * b τ) volume 0 s :=
    hint_env.mono_fun h_meas h_le_ae
  have hint_abs : IntervalIntegrable (fun τ ↦ τ ^ (1 - gm) * |b τ|) volume 0 s := by
    refine hint_main.abs.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
    rw [uIoc_of_le hs.1.le] at hτ
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ.1 _)]
  exact ⟨hint_main, hint_abs⟩

private lemma intervalIntegrable_euler_pos {N : ℕ} {p κ μ M : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hM : 0 ≤ M)
    (b : ℝ → ℝ) (hb_cont : ContinuousOn b (Ioo 0 1))
    (hb_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b r| ≤ M)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    IntervalIntegrable (fun τ ↦ τ ^ (1 - eulerRootPos N p κ μ) * b τ) volume 1 s ∧
    IntervalIntegrable (fun τ ↦ τ ^ (1 - eulerRootPos N p κ μ) * |b τ|) volume 1 s := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  set gp := eulerRootPos N p κ μ
  have hpow_c : ContinuousOn (fun τ : ℝ ↦ τ ^ (1 - gp)) (Ioo 0 1) := fun τ hτ ↦
    (Real.continuousAt_rpow_const τ _ (Or.inl hτ.1.ne')).continuousWithinAt
  have hcont : ContinuousOn (fun τ ↦ τ ^ (1 - gp) * b τ) (Ioo 0 1) := hpow_c.mul hb_cont
  set C_env : ℝ := M * (s ^ (-(sigmaParam p + 2)) * max (s ^ (1 - gp)) (1 ^ (1 - gp)))
  have hbdd_on : ∀ τ ∈ Ioo (0 : ℝ) 1, s ≤ τ → τ ≤ 1 → |τ ^ (1 - gp) * b τ| ≤ C_env := by
    intro τ hτ hsτ _
    have hb_le : |b τ| ≤ M * s ^ (-(sigmaParam p + 2)) := by
      have h1 : |b τ| ≤ M / τ ^ (sigmaParam p + 2) :=
        (le_div_iff₀' (Real.rpow_pos_of_pos hτ.1 _)).mpr (hb_bdd τ hτ)
      have hσ_pos : 0 ≤ sigmaParam p + 2 := by
        have hσ2 : sigmaParam p + 2 = (sigmaParam p + 1) + 1 := by ring
        rw [hσ2, sigmaParam_add_one_eq hp1.ne']
        linarith [one_div_pos.mpr (sub_pos.mpr hp1)]
      calc |b τ| ≤ M / τ ^ (sigmaParam p + 2) := h1
        _ ≤ M / s ^ (sigmaParam p + 2) := div_le_div_of_nonneg_left hM
            (Real.rpow_pos_of_pos hs.1 _) (Real.rpow_le_rpow hs.1.le hsτ hσ_pos)
        _ = M * s ^ (-(sigmaParam p + 2)) := by rw [div_eq_mul_inv, Real.rpow_neg hs.1.le]
    have hpow_le : τ ^ (1 - gp) ≤ max (s ^ (1 - gp)) (1 ^ (1 - gp)) := by
      rcases le_total 0 (1 - gp) with hexp | hexp
      · exact (Real.rpow_le_rpow hτ.1.le hτ.2.le hexp).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hs.1 hsτ hexp).trans (le_max_left _ _)
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ.1 _)]
    calc τ ^ (1 - gp) * |b τ|
        ≤ max (s ^ (1 - gp)) (1 ^ (1 - gp)) * (M * s ^ (-(sigmaParam p + 2))) :=
          mul_le_mul hpow_le hb_le (abs_nonneg _)
            (le_trans (Real.rpow_nonneg hs.1.le _) (le_max_left _ _))
      _ = C_env := by dsimp only [C_env]; ring
  have h_main := intervalIntegrable_of_continuousOn_Ioo_bounded hs.1 hs.2 le_rfl hcont hbdd_on
  have h_abs_eq : IntervalIntegrable (fun τ ↦ τ ^ (1 - gp) * |b τ|) volume s 1 := by
    refine h_main.2.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun τ hτ ↦ ?_)
    rw [uIoc_of_le hs.2] at hτ
    change |τ ^ (1 - gp) * b τ| = τ ^ (1 - gp) * |b τ|
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hs.1.trans hτ.1) _)]
  exact ⟨h_main.1.symm, h_abs_eq.symm⟩

private lemma eulerModeZeroT_core {N : ℕ} {p κ μ M : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ : κ = p ∨ κ = -p) (hμ : (N : ℝ) - 1 ≤ μ) (hM : 0 ≤ M)
    (b : ℝ → ℝ) (hb_cont : ContinuousOn b (Ioo 0 1))
    (hb_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b r| ≤ M) :
    let a := eulerModeZeroT N p κ μ b
    let gp := eulerRootPos N p κ μ
    let gm := eulerRootNeg N p κ μ
    let C : ℝ := ((1 + |gp|) * (1 / (gp + sigmaParam p) + 1 / (-(gm + sigmaParam p))) +
      (1 + |gm|) / (-(gm + sigmaParam p))) / (gp - gm)
    0 < C ∧ ContDiffOn ℝ 2 a (Ioo 0 1) ∧ ContinuousOn a (Ioc 0 1) ∧ a 1 = 0 ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        -deriv (deriv a) r - ((N : ℝ) - 1) * deriv a r / r +
          μ * a r / r ^ 2 + κ * deriv a r / (betaParam N p * r) = b r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        r ^ sigmaParam p * |a r| + r ^ (sigmaParam p + 1) * |deriv a r| ≤ C * M) := by
  intro a gp gm C
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have h_bounds := eulerRoots_bounds hN hp_lo hp_hi hκ hμ
  have h_gm_sig : 0 < -(gm + sigmaParam p) := by linarith [h_bounds.1]
  have h_gp_sig : 0 < gp + sigmaParam p := h_bounds.2.2.1
  have h_gap : 0 < gp - gm := sub_pos.mpr h_bounds.2.2.2
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  set C1 : ℝ := (∫ τ in (0 : ℝ)..1, τ ^ (1 - gm) * b τ) / (gm - gp)
  set U1 : ℝ → ℝ := fun r ↦ C1 + (∫ τ in (1 : ℝ)..r, τ ^ (1 - gp) * b τ) / (gm - gp)
  set U2 : ℝ → ℝ := fun r ↦ -(∫ τ in (0 : ℝ)..r, τ ^ (1 - gm) * b τ) / (gm - gp)
  have h_a_eq : ∀ r : ℝ, a r = r ^ gp * U1 r + r ^ gm * U2 r := fun r ↦ by
    dsimp only [a, U1, U2, C1, gp, gm]
    rw [eulerModeZeroT_def]
    ring
  have hpow_gp_c : ContinuousOn (fun τ : ℝ ↦ τ ^ (1 - gp)) (Ioo 0 1) := fun τ hτ ↦
    (Real.continuousAt_rpow_const τ _ (Or.inl hτ.1.ne')).continuousWithinAt
  have hpow_gm_c : ContinuousOn (fun τ : ℝ ↦ τ ^ (1 - gm)) (Ioo 0 1) := fun τ hτ ↦
    (Real.continuousAt_rpow_const τ _ (Or.inl hτ.1.ne')).continuousWithinAt
  have hU1_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt U1 (r ^ (1 - gp) * b r / (gm - gp)) r :=
    fun r hr ↦ ((intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_euler_pos (κ := κ) (μ := μ) hN hp_lo hM b hb_cont hb_bdd
        ⟨hr.1, hr.2.le⟩).1
      ⟨Ioo 0 1, isOpen_Ioo.mem_nhds hr,
        (hpow_gp_c.mul hb_cont).aestronglyMeasurable measurableSet_Ioo⟩
      ((Real.continuousAt_rpow_const r _ (Or.inl hr.1.ne')).mul
        (hb_cont.continuousAt (isOpen_Ioo.mem_nhds hr)))).div_const (gm - gp)).const_add C1
  have hU2_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt U2 (-(r ^ (1 - gm) * b r) / (gm - gp)) r :=
    fun r hr ↦ ((intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_euler_neg hN hp_lo hp_hi hκ hμ hM b hb_cont hb_bdd ⟨hr.1, hr.2.le⟩).1
      ⟨Ioo 0 1, isOpen_Ioo.mem_nhds hr,
        (hpow_gm_c.mul hb_cont).aestronglyMeasurable measurableSet_Ioo⟩
      ((Real.continuousAt_rpow_const r _ (Or.inl hr.1.ne')).mul
        (hb_cont.continuousAt (isOpen_Ioo.mem_nhds hr)))).neg.div_const (gm - gp))
  have ha_deriv_formula : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt a (gp * r ^ (gp - 1) * U1 r + gm * r ^ (gm - 1) * U2 r) r := fun r hr ↦ by
    have hd_gp : HasDerivAt (fun s : ℝ ↦ s ^ gp) (gp * r ^ (gp - 1)) r := by
      simpa using Real.hasDerivAt_rpow_const (p := gp) (Or.inl hr.1.ne')
    have hd_gm : HasDerivAt (fun s : ℝ ↦ s ^ gm) (gm * r ^ (gm - 1)) r := by
      simpa using Real.hasDerivAt_rpow_const (p := gm) (Or.inl hr.1.ne')
    have h1 : r ^ gp * r ^ (1 - gp) = r := by rw [← Real.rpow_add hr.1]; simp
    have h2 : r ^ gm * r ^ (1 - gm) = r := by rw [← Real.rpow_add hr.1]; simp
    have hz : r ^ gp * (r ^ (1 - gp) * b r / (gm - gp)) +
        r ^ gm * (-(r ^ (1 - gm) * b r) / (gm - gp)) = 0 := by
      calc r ^ gp * (r ^ (1 - gp) * b r / (gm - gp)) +
            r ^ gm * (-(r ^ (1 - gm) * b r) / (gm - gp))
          = (r ^ gp * r ^ (1 - gp) - r ^ gm * r ^ (1 - gm)) * b r / (gm - gp) := by ring
        _ = 0 := by rw [h1, h2, sub_self, zero_mul, zero_div]
    exact (((hd_gp.mul (hU1_deriv r hr)).add (hd_gm.mul (hU2_deriv r hr))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ h_a_eq s)).congr_deriv (by linear_combination hz)
  set ap : ℝ → ℝ := fun r ↦ gp * r ^ (gp - 1) * U1 r + gm * r ^ (gm - 1) * U2 r
  have hap_c1 : ContDiffOn ℝ 1 ap (Ioo 0 1) := by
    have h_u1_c1 := contDiffOn_one_of_hasDerivAt_continuous hU1_deriv
      ((hpow_gp_c.mul hb_cont).div_const _)
    have h_u2_c1 := contDiffOn_one_of_hasDerivAt_continuous hU2_deriv
      ((hpow_gm_c.mul hb_cont).neg.div_const _)
    have h_rgp_c1 : ContDiffOn ℝ 1 (fun r : ℝ ↦ gp * r ^ (gp - 1)) (Ioo 0 1) := fun r hr ↦
      (contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hr.1.ne')).contDiffWithinAt
    have h_rgm_c1 : ContDiffOn ℝ 1 (fun r : ℝ ↦ gm * r ^ (gm - 1)) (Ioo 0 1) := fun r hr ↦
      (contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hr.1.ne')).contDiffWithinAt
    exact (h_rgp_c1.mul h_u1_c1).add (h_rgm_c1.mul h_u2_c1)
  have ha_c2 : ContDiffOn ℝ 2 a (Ioo 0 1) := contDiffOn_two_of_deriv_eqOn ha_deriv_formula hap_c1
  have ha_cont : ContinuousOn a (Ioc 0 1) := by
    have h_int1_cont : ContinuousOn (fun r ↦ ∫ τ in (1 : ℝ)..r, τ ^ (1 - gp) * b τ) (Ioc 0 1) := by
      have h_sym : (fun r ↦ ∫ τ in (1 : ℝ)..r, τ ^ (1 - gp) * b τ) =
          fun r ↦ -(∫ τ in r..1, τ ^ (1 - gp) * b τ) := funext fun r ↦ by
        rw [intervalIntegral.integral_symm r 1]
      rw [h_sym]
      exact (continuousOn_radial_integral_from_right fun r hr ↦
        (intervalIntegrable_euler_pos (κ := κ) (μ := μ) hN hp_lo hM b hb_cont hb_bdd hr).1.symm).neg
    have h_int2_cont : ContinuousOn (fun r ↦ ∫ τ in (0 : ℝ)..r, τ ^ (1 - gm) * b τ) (Ioc 0 1) := by
      have h_sub : IntegrableOn (fun τ ↦ τ ^ (1 - gm) * b τ) (uIcc (0 : ℝ) 1) volume := by
        rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (intervalIntegrable_euler_neg hN hp_lo hp_hi hκ hμ hM b hb_cont hb_bdd
            ⟨zero_lt_one, le_rfl⟩).1
      exact (intervalIntegral.continuousOn_primitive_interval h_sub).mono fun r hr ↦ by
        rw [uIcc_of_le zero_le_one]; exact ⟨hr.1.le, hr.2⟩
    have h_rgp_c : ContinuousOn (fun r : ℝ ↦ r ^ gp) (Ioc 0 1) := fun r hr ↦
      (Real.continuousAt_rpow_const r _ (Or.inl hr.1.ne')).continuousWithinAt
    have h_rgm_c : ContinuousOn (fun r : ℝ ↦ r ^ gm) (Ioc 0 1) := fun r hr ↦
      (Real.continuousAt_rpow_const r _ (Or.inl hr.1.ne')).continuousWithinAt
    exact ((h_rgp_c.mul (continuousOn_const.add (h_int1_cont.div_const _))).add
      (h_rgm_c.mul (h_int2_cont.neg.div_const _))).congr fun r _ ↦ h_a_eq r
  have ha1 : a 1 = 0 := eulerModeZeroT_one N p κ μ b
  have hode : ∀ r ∈ Ioo (0 : ℝ) 1,
      -deriv (deriv a) r - ((N : ℝ) - 1) * deriv a r / r +
        μ * a r / r ^ 2 + κ * deriv a r / (betaParam N p * r) = b r := fun r hr ↦ by
    have h_ev : deriv a =ᶠ[𝓝 r] ap := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs; exact (ha_deriv_formula s hs).deriv
    have hd_gp1 : HasDerivAt (fun s : ℝ ↦ gp * s ^ (gp - 1))
        (gp * (gp - 1) * r ^ (gp - 2)) r :=
      ((Real.hasDerivAt_rpow_const (p := gp - 1) (Or.inl hr.1.ne')).const_mul gp).congr_deriv
        (by rw [show gp - 1 - 1 = gp - 2 by ring]; ring)
    have hd_gm1 : HasDerivAt (fun s : ℝ ↦ gm * s ^ (gm - 1))
        (gm * (gm - 1) * r ^ (gm - 2)) r :=
      ((Real.hasDerivAt_rpow_const (p := gm - 1) (Or.inl hr.1.ne')).const_mul gm).congr_deriv
        (by rw [show gm - 1 - 1 = gm - 2 by ring]; ring)
    have hap_deriv : HasDerivAt ap
        (gp * (gp - 1) * r ^ (gp - 2) * U1 r +
          gp * r ^ (gp - 1) * (r ^ (1 - gp) * b r / (gm - gp)) +
          (gm * (gm - 1) * r ^ (gm - 2) * U2 r +
            gm * r ^ (gm - 1) * (-(r ^ (1 - gm) * b r) / (gm - gp)))) r :=
      (hd_gp1.mul (hU1_deriv r hr)).add (hd_gm1.mul (hU2_deriv r hr))
    have ha''_eq : deriv (deriv a) r = gp * (gp - 1) * r ^ (gp - 2) * U1 r +
        gp * r ^ (gp - 1) * (r ^ (1 - gp) * b r / (gm - gp)) +
        (gm * (gm - 1) * r ^ (gm - 2) * U2 r +
          gm * r ^ (gm - 1) * (-(r ^ (1 - gm) * b r) / (gm - gp))) := by
      rw [h_ev.deriv_eq, hap_deriv.deriv]
    have ha'_eq : deriv a r = gp * r ^ (gp - 1) * U1 r + gm * r ^ (gm - 1) * U2 r :=
      (ha_deriv_formula r hr).deriv
    have hgp_cancel : r ^ (gp - 1) * r ^ (1 - gp) = 1 := by rw [← Real.rpow_add hr.1]; simp
    have hgm_cancel : r ^ (gm - 1) * r ^ (1 - gm) = 1 := by rw [← Real.rpow_add hr.1]; simp
    have hgp_2 : r ^ (gp - 1) / r = r ^ (gp - 2) := by
      rw [← Real.rpow_sub_one hr.1.ne', show gp - 1 - 1 = gp - 2 by ring]
    have hgm_2 : r ^ (gm - 1) / r = r ^ (gm - 2) := by
      rw [← Real.rpow_sub_one hr.1.ne', show gm - 1 - 1 = gm - 2 by ring]
    have hgp_0 : r ^ gp / r ^ 2 = r ^ (gp - 2) := by rw [← Real.rpow_two r, ← Real.rpow_sub hr.1]
    have hgm_0 : r ^ gm / r ^ 2 = r ^ (gm - 2) := by rw [← Real.rpow_two r, ← Real.rpow_sub hr.1]
    have hs := eulerRoots_sq (p := p) (κ := κ) hN hμ
    have h_b_term : gp * r ^ (gp - 1) * (r ^ (1 - gp) * b r / (gm - gp)) +
        gm * r ^ (gm - 1) * (-(r ^ (1 - gm) * b r) / (gm - gp)) = -b r := by
      calc gp * r ^ (gp - 1) * (r ^ (1 - gp) * b r / (gm - gp)) +
            gm * r ^ (gm - 1) * (-(r ^ (1 - gm) * b r) / (gm - gp))
          = (gp * (r ^ (gp - 1) * r ^ (1 - gp)) - gm * (r ^ (gm - 1) * r ^ (1 - gm))) *
              b r / (gm - gp) := by ring
        _ = (gp - gm) * b r / (gm - gp) := by rw [hgp_cancel, hgm_cancel]; ring
        _ = -b r := by
          have hne : gm - gp ≠ 0 := by linarith
          field_simp [hne]; ring
    have hr_ne : r ≠ 0 := hr.1.ne'
    have hβ_ne : betaParam N p ≠ 0 := hβ.ne'
    rw [ha''_eq, ha'_eq, h_a_eq r]
    calc -(gp * (gp - 1) * r ^ (gp - 2) * U1 r +
            gp * r ^ (gp - 1) * (r ^ (1 - gp) * b r / (gm - gp)) +
            (gm * (gm - 1) * r ^ (gm - 2) * U2 r +
              gm * r ^ (gm - 1) * (-(r ^ (1 - gm) * b r) / (gm - gp)))) -
          ((N : ℝ) - 1) * (gp * r ^ (gp - 1) * U1 r + gm * r ^ (gm - 1) * U2 r) / r +
          μ * (r ^ gp * U1 r + r ^ gm * U2 r) / r ^ 2 +
          κ * (gp * r ^ (gp - 1) * U1 r + gm * r ^ (gm - 1) * U2 r) / (betaParam N p * r)
        = -(gp * r ^ (gp - 1) * (r ^ (1 - gp) * b r / (gm - gp)) +
            gm * r ^ (gm - 1) * (-(r ^ (1 - gm) * b r) / (gm - gp))) -
          U1 r * (gp * (gp - 1) * r ^ (gp - 2) + ((N : ℝ) - 1) * gp * (r ^ (gp - 1) / r) -
            μ * (r ^ gp / r ^ 2) - (κ / betaParam N p) * gp * (r ^ (gp - 1) / r)) -
          U2 r * (gm * (gm - 1) * r ^ (gm - 2) + ((N : ℝ) - 1) * gm * (r ^ (gm - 1) / r) -
            μ * (r ^ gm / r ^ 2) - (κ / betaParam N p) * gm * (r ^ (gm - 1) / r)) := by
          field_simp [hr_ne, hβ_ne]; ring
      _ = b r - U1 r * r ^ (gp - 2) * (gp ^ 2 + ((N : ℝ) - 2 - κ / betaParam N p) * gp - μ) -
            U2 r * r ^ (gm - 2) * (gm ^ 2 + ((N : ℝ) - 2 - κ / betaParam N p) * gm - μ) := by
          rw [h_b_term, hgp_2, hgm_2, hgp_0, hgm_0]; ring
      _ = b r := by rw [hs.1, hs.2.1]; ring
  have h_gm_int : ∀ z ∈ Ioc (0 : ℝ) 1,
      |∫ τ in (0 : ℝ)..z, τ ^ (1 - gm) * b τ| ≤
        M * z ^ (-(gm + sigmaParam p)) / (-(gm + sigmaParam p)) := fun z hz ↦ by
    have hint_z := (intervalIntegrable_euler_neg hN hp_lo hp_hi hκ hμ hM b hb_cont hb_bdd hz).2
    have h_pow_int : IntervalIntegrable (fun τ : ℝ ↦ M * τ ^ (-(gm + sigmaParam p) - 1))
        volume 0 z := (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul M
    have h_abs : |∫ τ in (0 : ℝ)..z, τ ^ (1 - gm) * b τ| ≤
        ∫ τ in (0 : ℝ)..z, τ ^ (1 - gm) * |b τ| := by
      refine (intervalIntegral.abs_integral_le_integral_abs hz.1.le).trans_eq ?_
      rw [intervalIntegral.integral_of_le hz.1.le, intervalIntegral.integral_of_le hz.1.le,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ.1 _)]
    have h_mono :=
        intervalIntegral.integral_mono_on_of_le_Ioo hz.1.le hint_z h_pow_int fun τ hτ ↦ by
      have hb_le : |b τ| ≤ M * τ ^ (-(sigmaParam p + 2)) := by
        rw [Real.rpow_neg hτ.1.le, ← div_eq_mul_inv]
        exact (le_div_iff₀' (Real.rpow_pos_of_pos hτ.1 _)).mpr (hb_bdd τ ⟨hτ.1, hτ.2.trans_le hz.2⟩)
      calc τ ^ (1 - gm) * |b τ| ≤ τ ^ (1 - gm) * (M * τ ^ (-(sigmaParam p + 2))) :=
            mul_le_mul_of_nonneg_left hb_le (Real.rpow_nonneg hτ.1.le _)
        _ = M * (τ ^ (1 - gm) * τ ^ (-(sigmaParam p + 2))) := by ring
        _ = M * τ ^ (-(gm + sigmaParam p) - 1) := by
            rw [← Real.rpow_add hτ.1, ← sub_eq_add_neg]; congr 2; ring
    have h_eval : ∫ τ in (0 : ℝ)..z, M * τ ^ (-(gm + sigmaParam p) - 1) =
        M * z ^ (-(gm + sigmaParam p)) / (-(gm + sigmaParam p)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
      have h_e1 : -(gm + sigmaParam p) - 1 + 1 = -(gm + sigmaParam p) := by ring
      rw [h_e1, Real.zero_rpow h_gm_sig.ne', sub_zero]; ring
    exact h_abs.trans (h_mono.trans_eq h_eval)
  have h_tot : ∀ r ∈ Ioo (0 : ℝ) 1,
      r ^ sigmaParam p * |a r| + r ^ (sigmaParam p + 1) * |deriv a r| ≤ C * M := fun r hr ↦ by
    have h_bd1 := h_gm_int 1 ⟨zero_lt_one, le_rfl⟩
    rw [Real.one_rpow, mul_one] at h_bd1
    have ht1 : r ^ (gp + sigmaParam p) * |∫ τ in (0 : ℝ)..1, τ ^ (1 - gm) * b τ| ≤
        M / (-(gm + sigmaParam p)) :=
      (mul_le_mul (Real.rpow_le_one hr.1.le hr.2.le h_gp_sig.le) h_bd1
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have ht3 : r ^ (gm + sigmaParam p) * |∫ τ in (0 : ℝ)..r, τ ^ (1 - gm) * b τ| ≤
        M / (-(gm + sigmaParam p)) := by
      calc r ^ (gm + sigmaParam p) * |∫ τ in (0 : ℝ)..r, τ ^ (1 - gm) * b τ|
          ≤ r ^ (gm + sigmaParam p) * (M * r ^ (-(gm + sigmaParam p)) / (-(gm + sigmaParam p))) :=
            mul_le_mul_of_nonneg_left (h_gm_int r ⟨hr.1, hr.2.le⟩) (Real.rpow_nonneg hr.1.le _)
        _ = (M / (-(gm + sigmaParam p))) * (r ^ (gm + sigmaParam p) * r ^ (-(gm + sigmaParam p))) :=
            by ring
        _ = M / (-(gm + sigmaParam p)) := by
            rw [← Real.rpow_add hr.1, add_neg_cancel, Real.rpow_zero, mul_one]
    have ht2 : r ^ (gp + sigmaParam p) * |∫ τ in (1 : ℝ)..r, τ ^ (1 - gp) * b τ| ≤
        M / (gp + sigmaParam p) := by
      have hint_r := (intervalIntegrable_euler_pos (κ := κ) (μ := μ) hN hp_lo hM b hb_cont hb_bdd
        ⟨hr.1, hr.2.le⟩).2.symm
      have h_not_mem : (0 : ℝ) ∉ [[r, 1]] := by
        rw [uIcc_of_le hr.2.le]; exact fun h0 ↦ by linarith [hr.1, h0.1]
      have h_pow_int : IntervalIntegrable (fun τ : ℝ ↦ M * τ ^ (-(gp + sigmaParam p) - 1))
          volume r 1 :=
        (intervalIntegral.intervalIntegrable_rpow (Or.inr h_not_mem)).const_mul M
      have h_abs : |∫ τ in (1 : ℝ)..r, τ ^ (1 - gp) * b τ| ≤
          ∫ τ in r..1, τ ^ (1 - gp) * |b τ| := by
        rw [intervalIntegral.integral_symm r 1, abs_neg]
        refine (intervalIntegral.abs_integral_le_integral_abs hr.2.le).trans_eq ?_
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le hr.2.le] at hτ
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hr.1.trans_le hτ.1) _)]
      have h_mono :=
          intervalIntegral.integral_mono_on_of_le_Ioo hr.2.le hint_r h_pow_int fun τ hτ ↦ by
        have hb_le : |b τ| ≤ M * τ ^ (-(sigmaParam p + 2)) := by
          rw [Real.rpow_neg (hr.1.trans hτ.1).le, ← div_eq_mul_inv]
          exact (le_div_iff₀' (Real.rpow_pos_of_pos (hr.1.trans hτ.1) _)).mpr
            (hb_bdd τ ⟨hr.1.trans hτ.1, hτ.2⟩)
        calc τ ^ (1 - gp) * |b τ| ≤ τ ^ (1 - gp) * (M * τ ^ (-(sigmaParam p + 2))) :=
              mul_le_mul_of_nonneg_left hb_le (Real.rpow_nonneg (hr.1.trans hτ.1).le _)
          _ = M * (τ ^ (1 - gp) * τ ^ (-(sigmaParam p + 2))) := by ring
          _ = M * τ ^ (-(gp + sigmaParam p) - 1) := by
              rw [← Real.rpow_add (hr.1.trans hτ.1), ← sub_eq_add_neg]; congr 2; ring
      have h_eval : ∫ τ in r..1, M * τ ^ (-(gp + sigmaParam p) - 1) =
          M * (r ^ (-(gp + sigmaParam p)) - 1) / (gp + sigmaParam p) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, h_not_mem⟩)]
        have h_e1 : -(gp + sigmaParam p) - 1 + 1 = -(gp + sigmaParam p) := by ring
        rw [h_e1, Real.one_rpow]
        have h_ne : gp + sigmaParam p ≠ 0 := h_gp_sig.ne'
        field_simp [h_ne]; ring
      have h_sub_le : M * (r ^ (-(gp + sigmaParam p)) - 1) / (gp + sigmaParam p) ≤
          M * r ^ (-(gp + sigmaParam p)) / (gp + sigmaParam p) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hM)
          h_gp_sig.le
      calc r ^ (gp + sigmaParam p) * |∫ τ in (1 : ℝ)..r, τ ^ (1 - gp) * b τ|
          ≤ r ^ (gp + sigmaParam p) * (M * r ^ (-(gp + sigmaParam p)) / (gp + sigmaParam p)) :=
            mul_le_mul_of_nonneg_left ((h_abs.trans h_mono).trans (h_eval ▸ h_sub_le))
              (Real.rpow_nonneg hr.1.le _)
        _ = (M / (gp + sigmaParam p)) * (r ^ (gp + sigmaParam p) * r ^ (-(gp + sigmaParam p))) :=
            by ring
        _ = M / (gp + sigmaParam p) := by
            rw [← Real.rpow_add hr.1, add_neg_cancel, Real.rpow_zero, mul_one]
    have h_gap_abs : |gm - gp| = gp - gm := by rw [abs_of_neg (sub_neg.mpr h_bounds.2.2.2)]; ring
    have h_abs_U1 : r ^ (gp + sigmaParam p) * |U1 r| ≤
        M * (1 / (gp + sigmaParam p) + 1 / (-(gm + sigmaParam p))) / (gp - gm) := by
      dsimp only [U1, C1]
      calc r ^ (gp + sigmaParam p) *
            |(∫ τ in (0 : ℝ)..1, τ ^ (1 - gm) * b τ) / (gm - gp) +
              (∫ τ in (1 : ℝ)..r, τ ^ (1 - gp) * b τ) / (gm - gp)|
          ≤ r ^ (gp + sigmaParam p) *
              (|(∫ τ in (0 : ℝ)..1, τ ^ (1 - gm) * b τ) / (gm - gp)| +
                |(∫ τ in (1 : ℝ)..r, τ ^ (1 - gp) * b τ) / (gm - gp)|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.rpow_nonneg hr.1.le _)
        _ = (r ^ (gp + sigmaParam p) * |∫ τ in (0 : ℝ)..1, τ ^ (1 - gm) * b τ| +
              r ^ (gp + sigmaParam p) * |∫ τ in (1 : ℝ)..r, τ ^ (1 - gp) * b τ|) / (gp - gm) := by
            simp only [abs_div, h_gap_abs]; ring
        _ ≤ (M / (-(gm + sigmaParam p)) + M / (gp + sigmaParam p)) / (gp - gm) :=
            div_le_div_of_nonneg_right (add_le_add ht1 ht2) h_gap.le
        _ = M * (1 / (gp + sigmaParam p) + 1 / (-(gm + sigmaParam p))) / (gp - gm) := by ring
    have h_abs_U2 : r ^ (gm + sigmaParam p) * |U2 r| ≤
        M * (1 / (-(gm + sigmaParam p))) / (gp - gm) := by
      dsimp only [U2]
      calc r ^ (gm + sigmaParam p) * |-(∫ τ in (0 : ℝ)..r, τ ^ (1 - gm) * b τ) / (gm - gp)|
          = (r ^ (gm + sigmaParam p) * |∫ τ in (0 : ℝ)..r, τ ^ (1 - gm) * b τ|) / (gp - gm) := by
            rw [abs_div, abs_neg, h_gap_abs]; ring
        _ ≤ (M / (-(gm + sigmaParam p))) / (gp - gm) := div_le_div_of_nonneg_right ht3 h_gap.le
        _ = M * (1 / (-(gm + sigmaParam p))) / (gp - gm) := by ring
    have h_a_bd : r ^ sigmaParam p * |a r| ≤
        (r ^ (gp + sigmaParam p) * |U1 r|) + (r ^ (gm + sigmaParam p) * |U2 r|) := by
      rw [h_a_eq r]
      have hp_sp : r ^ sigmaParam p * r ^ gp = r ^ (gp + sigmaParam p) := by
        rw [← Real.rpow_add hr.1, add_comm]
      have hm_sp : r ^ sigmaParam p * r ^ gm = r ^ (gm + sigmaParam p) := by
        rw [← Real.rpow_add hr.1, add_comm]
      calc r ^ sigmaParam p * |r ^ gp * U1 r + r ^ gm * U2 r|
          ≤ r ^ sigmaParam p * (|r ^ gp * U1 r| + |r ^ gm * U2 r|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.rpow_nonneg hr.1.le _)
        _ = (r ^ sigmaParam p * r ^ gp) * |U1 r| + (r ^ sigmaParam p * r ^ gm) * |U2 r| := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr.1 _),
              abs_of_pos (Real.rpow_pos_of_pos hr.1 _)]; ring
        _ = r ^ (gp + sigmaParam p) * |U1 r| + r ^ (gm + sigmaParam p) * |U2 r| := by
            rw [hp_sp, hm_sp]
    have h_ap_bd : r ^ (sigmaParam p + 1) * |deriv a r| ≤
        |gp| * (r ^ (gp + sigmaParam p) * |U1 r|) + |gm| * (r ^ (gm + sigmaParam p) * |U2 r|) := by
      rw [(ha_deriv_formula r hr).deriv]
      have hp_sp : r ^ (sigmaParam p + 1) * r ^ (gp - 1) = r ^ (gp + sigmaParam p) := by
        rw [← Real.rpow_add hr.1]; congr 1; ring
      have hm_sp : r ^ (sigmaParam p + 1) * r ^ (gm - 1) = r ^ (gm + sigmaParam p) := by
        rw [← Real.rpow_add hr.1]; congr 1; ring
      calc r ^ (sigmaParam p + 1) * |gp * r ^ (gp - 1) * U1 r + gm * r ^ (gm - 1) * U2 r|
          ≤ r ^ (sigmaParam p + 1) *
              (|gp * r ^ (gp - 1) * U1 r| + |gm * r ^ (gm - 1) * U2 r|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.rpow_nonneg hr.1.le _)
        _ = |gp| * ((r ^ (sigmaParam p + 1) * r ^ (gp - 1)) * |U1 r|) +
              |gm| * ((r ^ (sigmaParam p + 1) * r ^ (gm - 1)) * |U2 r|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr.1 _),
              abs_of_pos (Real.rpow_pos_of_pos hr.1 _)]; ring
        _ = |gp| * (r ^ (gp + sigmaParam p) * |U1 r|) +
              |gm| * (r ^ (gm + sigmaParam p) * |U2 r|) := by rw [hp_sp, hm_sp]
    calc r ^ sigmaParam p * |a r| + r ^ (sigmaParam p + 1) * |deriv a r|
        ≤ (1 + |gp|) * (r ^ (gp + sigmaParam p) * |U1 r|) +
            (1 + |gm|) * (r ^ (gm + sigmaParam p) * |U2 r|) := by linarith
      _ ≤ (1 + |gp|) * (M * (1 / (gp + sigmaParam p) + 1 / (-(gm + sigmaParam p))) / (gp - gm)) +
            (1 + |gm|) * (M * (1 / (-(gm + sigmaParam p))) / (gp - gm)) :=
          add_le_add (mul_le_mul_of_nonneg_left h_abs_U1 (by positivity))
            (mul_le_mul_of_nonneg_left h_abs_U2 (by positivity))
      _ = C * M := by dsimp only [C]; ring
  exact ⟨hC_pos, ha_c2, ha_cont, ha1, hode, h_tot⟩

/-- Additivity of the `t = 0` Euler mode operator `eulerModeZeroT N p κ μ` on weighted
continuous functions. -/
theorem eulerModeZeroT_add {N : ℕ} {p κ μ M₁ M₂ : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ : κ = p ∨ κ = -p) (hμ : (N : ℝ) - 1 ≤ μ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (b₁ b₂ : ℝ → ℝ) (hb₁_cont : ContinuousOn b₁ (Ioo 0 1)) (hb₂_cont : ContinuousOn b₂ (Ioo 0 1))
    (hb₁_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b₁ r| ≤ M₁)
    (hb₂_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b₂ r| ≤ M₂)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    eulerModeZeroT N p κ μ (b₁ + b₂) r =
      eulerModeZeroT N p κ μ b₁ r + eulerModeZeroT N p κ μ b₂ r := by
  set gp := eulerRootPos N p κ μ
  set gm := eulerRootNeg N p κ μ
  have hi1 : ∫ τ in (0 : ℝ)..1, τ ^ (1 - gm) * (b₁ + b₂) τ =
      (∫ τ in (0 : ℝ)..1, τ ^ (1 - gm) * b₁ τ) +
      (∫ τ in (0 : ℝ)..1, τ ^ (1 - gm) * b₂ τ) := by
    simp_rw [Pi.add_apply, mul_add]
    exact intervalIntegral.integral_add
      (intervalIntegrable_euler_neg hN hp_lo hp_hi hκ hμ hM₁ b₁ hb₁_cont hb₁_bdd
        ⟨zero_lt_one, le_rfl⟩).1
      (intervalIntegrable_euler_neg hN hp_lo hp_hi hκ hμ hM₂ b₂ hb₂_cont hb₂_bdd
        ⟨zero_lt_one, le_rfl⟩).1
  have hi2 : ∫ τ in (1 : ℝ)..r, τ ^ (1 - gp) * (b₁ + b₂) τ =
      (∫ τ in (1 : ℝ)..r, τ ^ (1 - gp) * b₁ τ) +
      (∫ τ in (1 : ℝ)..r, τ ^ (1 - gp) * b₂ τ) := by
    simp_rw [Pi.add_apply, mul_add]
    exact intervalIntegral.integral_add
      (intervalIntegrable_euler_pos (κ := κ) (μ := μ) hN hp_lo hM₁ b₁ hb₁_cont hb₁_bdd hr).1
      (intervalIntegrable_euler_pos (κ := κ) (μ := μ) hN hp_lo hM₂ b₂ hb₂_cont hb₂_bdd hr).1
  have hi3 : ∫ τ in (0 : ℝ)..r, τ ^ (1 - gm) * (b₁ + b₂) τ =
      (∫ τ in (0 : ℝ)..r, τ ^ (1 - gm) * b₁ τ) +
      (∫ τ in (0 : ℝ)..r, τ ^ (1 - gm) * b₂ τ) := by
    simp_rw [Pi.add_apply, mul_add]
    exact intervalIntegral.integral_add
      (intervalIntegrable_euler_neg hN hp_lo hp_hi hκ hμ hM₁ b₁ hb₁_cont hb₁_bdd hr).1
      (intervalIntegrable_euler_neg hN hp_lo hp_hi hκ hμ hM₂ b₂ hb₂_cont hb₂_bdd hr).1
  simp_rw [eulerModeZeroT_def]
  change (r ^ gp / (gm - gp)) * (∫ τ in (0 : ℝ)..1, τ ^ (1 - gm) * (b₁ + b₂) τ) +
      (r ^ gp / (gm - gp)) * (∫ τ in (1 : ℝ)..r, τ ^ (1 - gp) * (b₁ + b₂) τ) -
      (r ^ gm / (gm - gp)) * (∫ τ in (0 : ℝ)..r, τ ^ (1 - gm) * (b₁ + b₂) τ) =
    ((r ^ gp / (gm - gp)) * (∫ τ in (0 : ℝ)..1, τ ^ (1 - gm) * b₁ τ) +
      (r ^ gp / (gm - gp)) * (∫ τ in (1 : ℝ)..r, τ ^ (1 - gp) * b₁ τ) -
      (r ^ gm / (gm - gp)) * (∫ τ in (0 : ℝ)..r, τ ^ (1 - gm) * b₁ τ)) +
    ((r ^ gp / (gm - gp)) * (∫ τ in (0 : ℝ)..1, τ ^ (1 - gm) * b₂ τ) +
      (r ^ gp / (gm - gp)) * (∫ τ in (1 : ℝ)..r, τ ^ (1 - gp) * b₂ τ) -
      (r ^ gm / (gm - gp)) * (∫ τ in (0 : ℝ)..r, τ ^ (1 - gm) * b₂ τ))
  rw [hi1, hi2, hi3]; ring

/-- Scalar homogeneity of the `t = 0` Euler mode operator `eulerModeZeroT N p κ μ`. -/
theorem eulerModeZeroT_smul (N : ℕ) (p κ μ c : ℝ) (b : ℝ → ℝ) (r : ℝ) :
    eulerModeZeroT N p κ μ (c • b) r = c * eulerModeZeroT N p κ μ b r := by
  set gp := eulerRootPos N p κ μ
  set gm := eulerRootNeg N p κ μ
  have h1 : (fun τ ↦ τ ^ (1 - gm) * (c • b) τ) = fun τ ↦ c * (τ ^ (1 - gm) * b τ) :=
    funext fun τ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h2 : (fun τ ↦ τ ^ (1 - gp) * (c • b) τ) = fun τ ↦ c * (τ ^ (1 - gp) * b τ) :=
    funext fun τ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [eulerModeZeroT_def]
  change (r ^ gp / (gm - gp)) * (∫ τ in (0 : ℝ)..1, τ ^ (1 - gm) * (c • b) τ) +
      (r ^ gp / (gm - gp)) * (∫ τ in (1 : ℝ)..r, τ ^ (1 - gp) * (c • b) τ) -
      (r ^ gm / (gm - gp)) * (∫ τ in (0 : ℝ)..r, τ ^ (1 - gm) * (c • b) τ) =
    c * ((r ^ gp / (gm - gp)) * (∫ τ in (0 : ℝ)..1, τ ^ (1 - gm) * b τ) +
      (r ^ gp / (gm - gp)) * (∫ τ in (1 : ℝ)..r, τ ^ (1 - gp) * b τ) -
      (r ^ gm / (gm - gp)) * (∫ τ in (0 : ℝ)..r, τ ^ (1 - gm) * b τ))
  rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]; ring

/-- **General `t = 0` Euler mode existence and weighted `C¹` estimate for all `μ ≥ N - 1`.**
For `3 ≤ N`, `(N : ℝ) / ((N : ℝ) - 1) < p < 2`, `κ = p ∨ κ = -p`, `N - 1 ≤ μ`, and `0 ≤ M`,
there exists `C > 0` depending only on `N, p, κ, μ` such that for every continuous `b` on `(0, 1)`
with `r ^ (sigmaParam p + 2) * |b r| ≤ M`, `a := eulerModeZeroT N p κ μ b` is `C²` on `(0, 1)`,
continuous on `(0, 1]`, satisfies `a 1 = 0`, solves the `t = 0` Euler mode ODE pointwise on
`(0, 1)`, and obeys `r ^ sigmaParam p * |a r| + r ^ (sigmaParam p + 1) * |deriv a r| ≤ C * M`. -/
theorem exists_eulerModeZeroT_solution {N : ℕ} {p κ μ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ : κ = p ∨ κ = -p) (hμ : (N : ℝ) - 1 ≤ μ) :
    ∃ C > 0, ∀ {M : ℝ}, 0 ≤ M → ∀ b : ℝ → ℝ, ContinuousOn b (Ioo 0 1) →
      (∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b r| ≤ M) →
      let a := eulerModeZeroT N p κ μ b
      ContDiffOn ℝ 2 a (Ioo 0 1) ∧ ContinuousOn a (Ioc 0 1) ∧ a 1 = 0 ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        -deriv (deriv a) r - ((N : ℝ) - 1) * deriv a r / r +
          μ * a r / r ^ 2 + κ * deriv a r / (betaParam N p * r) = b r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        r ^ sigmaParam p * |a r| + r ^ (sigmaParam p + 1) * |deriv a r| ≤ C * M) := by
  set gp := eulerRootPos N p κ μ
  set gm := eulerRootNeg N p κ μ
  have h_bounds := eulerRoots_bounds hN hp_lo hp_hi hκ hμ
  have h_gm_sig : 0 < -(gm + sigmaParam p) := by linarith [h_bounds.1]
  have h_gp_sig : 0 < gp + sigmaParam p := h_bounds.2.2.1
  have h_gap : 0 < gp - gm := sub_pos.mpr h_bounds.2.2.2
  refine ⟨((1 + |gp|) * (1 / (gp + sigmaParam p) + 1 / (-(gm + sigmaParam p))) +
    (1 + |gm|) / (-(gm + sigmaParam p))) / (gp - gm), by positivity, ?_⟩
  intro M hM b hb_cont hb_bdd
  have hcore := eulerModeZeroT_core hN hp_lo hp_hi hκ hμ hM b hb_cont hb_bdd
  exact ⟨hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1, hcore.2.2.2.2.2⟩

/-- **Zero-`t` spherical mode solver for all degrees `k ≥ 0`.**
For `3 ≤ N`, `(N : ℝ) / ((N : ℝ) - 1) < p < 2`, `κ = p ∨ κ = -p`, and every spherical harmonic
degree `k : ℕ`, there exists `C_k > 0` depending only on `N, p, κ, k` such that for every
continuous `b : ℝ → ℝ` on `(0, 1)` with `r ^ (sigmaParam p + 2) * |b r| ≤ 1`, there exists `a`
that is `C²` on `(0, 1)`, continuous on `(0, 1]`, vanishes at `r = 1`, solves
`-a''(r) - (N - 1) * a'(r) / r + k * (k + N - 2) * a(r) / r^2 + κ * a'(r) / (β * r) = b(r)`
pointwise on `(0, 1)`, and satisfies
`r ^ sigmaParam p * |a r| + r ^ (sigmaParam p + 1) * |deriv a r| ≤ C_k`. -/
theorem exists_t_zero_mode_solution {N : ℕ} {p κ : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (hκ : κ = p ∨ κ = -p) (k : ℕ) :
    ∃ C > 0, ∀ b : ℝ → ℝ, ContinuousOn b (Ioo 0 1) →
      (∀ r ∈ Ioo (0 : ℝ) 1, r ^ (sigmaParam p + 2) * |b r| ≤ 1) →
      ∃ a : ℝ → ℝ, ContDiffOn ℝ 2 a (Ioo 0 1) ∧ ContinuousOn a (Ioc 0 1) ∧ a 1 = 0 ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        -deriv (deriv a) r - ((N : ℝ) - 1) * deriv a r / r +
          ((k : ℝ) * ((k : ℝ) + (N : ℝ) - 2)) * a r / r ^ 2 +
            κ * deriv a r / (betaParam N p * r) = b r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        r ^ sigmaParam p * |a r| + r ^ (sigmaParam p + 1) * |deriv a r| ≤ C) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rcases hκ with hκp | hκn
    · obtain ⟨C, hC_pos, hC⟩ := exists_radialZeroMode_pos_one hN hp_lo hp_hi
      refine ⟨C, hC_pos, fun b hb_cont hb_bdd ↦ ?_⟩
      obtain ⟨hc2, hcont, ha1, hode, hbdd⟩ := hC le_rfl b hb_cont hb_bdd
      refine ⟨radialZeroModePos N p 0 b, hc2, hcont, ha1, fun r hr ↦ ?_, hbdd⟩
      have hode_r := hode r hr
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, zero_add] at hode_r ⊢
      rw [hκp]; exact hode_r
    · obtain ⟨C, hC_pos, hC⟩ := exists_radialZeroMode_neg_one hN hp_lo hp_hi
      refine ⟨C, hC_pos, fun b hb_cont hb_bdd ↦ ?_⟩
      obtain ⟨hc2, hcont, ha1, hode, hbdd⟩ := hC le_rfl b hb_cont hb_bdd
      refine ⟨radialZeroModeNeg N p 0 b, hc2, hcont, ha1, fun r hr ↦ ?_, hbdd⟩
      have hode_r := hode r hr
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, zero_add] at hode_r ⊢
      rw [hκn]
      linarith [show (-p) * deriv (radialZeroModeNeg N p 0 b) r / (betaParam N p * r) =
        -(p * deriv (radialZeroModeNeg N p 0 b) r / (betaParam N p * r)) by ring]
  · have hμ : (N : ℝ) - 1 ≤ (k : ℝ) * ((k : ℝ) + (N : ℝ) - 2) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_pos
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
      nlinarith
    obtain ⟨C, hC_pos, hC⟩ := exists_eulerModeZeroT_solution hN hp_lo hp_hi hκ hμ
    refine ⟨C, hC_pos, fun b hb_cont hb_bdd ↦ ?_⟩
    obtain ⟨hc2, hcont, ha1, hode, hbdd⟩ := hC zero_le_one b hb_cont hb_bdd
    exact ⟨eulerModeZeroT N p κ ((k : ℝ) * ((k : ℝ) + (N : ℝ) - 2)) b,
      hc2, hcont, ha1, hode, fun r hr ↦ by simpa only [mul_one] using hbdd r hr⟩

end Papers.arxiv_2503_09818
