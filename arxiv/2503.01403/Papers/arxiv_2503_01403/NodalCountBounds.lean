module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2503_01403.NodalAsymptotics
public import Papers.arxiv_2503_01403.NodalBranchCounting
public import Papers.arxiv_2503_01403.NodalBranchApprox
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Phase-Branch Approximation and Endpoint Bounds for Nodal Counting

Provides the uniform left and right $C^1$ trigonometric approximation bounds, phase monotonicity,
and endpoint/midpoint nonvanishing estimates for `nodal_count_and_ordering` (Lemma 1 of Keskin,
`arXiv:2503.01403v1`, Section 3).

## Source correspondence

- Lemma 1 (zero-counting approximations on $(0, \pi/2)$ and $(\pi/2, \pi)$):
  `main.tex`, lines 495–613.
-/

open Complex MeasureTheory Set Filter

namespace Papers.arxiv_2503_01403

public section

private lemma nodalR_le (L : DiscontinuousDiracProblem) (n : ℕ) :
    Real.sqrt (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2) ≤
      sigmaPlus L.σ + |sigmaMinus L.σ| := by
  set sp : ℝ := sigmaPlus L.σ
  set sm : ℝ := sigmaMinus L.σ
  set A : ℝ := L.β - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2)
  have hsp_nn : 0 ≤ sp := (sigmaPlus_pos L.hσ).le
  have hsum : nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2 =
      sp ^ 2 + sm ^ 2 + 2 * sp * sm * (-1 : ℝ) ^ n * Real.cos (L.θ + A) := by
    rw [nodalT1Star_def, nodalC1Star_def]
    change (sp * Real.sin L.θ - sm * (-1 : ℝ) ^ n * Real.sin A) ^ 2 +
        (-sp * Real.cos L.θ - sm * (-1 : ℝ) ^ n * Real.cos A) ^ 2 = _
    have hpow2 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul]; norm_num
    have hsc1 := Real.sin_sq_add_cos_sq L.θ
    have hsc2 := Real.sin_sq_add_cos_sq A
    rw [Real.cos_add L.θ A]
    calc (sp * Real.sin L.θ - sm * (-1 : ℝ) ^ n * Real.sin A) ^ 2 +
          (-sp * Real.cos L.θ - sm * (-1 : ℝ) ^ n * Real.cos A) ^ 2
        = sp ^ 2 * (Real.sin L.θ ^ 2 + Real.cos L.θ ^ 2) +
            sm ^ 2 * ((-1 : ℝ) ^ n) ^ 2 * (Real.sin A ^ 2 + Real.cos A ^ 2) +
            2 * sp * sm * (-1 : ℝ) ^ n *
              (Real.cos L.θ * Real.cos A - Real.sin L.θ * Real.sin A) := by ring
      _ = sp ^ 2 * 1 + sm ^ 2 * 1 * 1 +
            2 * sp * sm * (-1 : ℝ) ^ n *
              (Real.cos L.θ * Real.cos A - Real.sin L.θ * Real.sin A) := by
          rw [hsc1, hsc2, hpow2]
      _ = _ := by ring
  have hcross : 2 * sp * sm * (-1 : ℝ) ^ n * Real.cos (L.θ + A) ≤ 2 * sp * |sm| := by
    have h1 := le_abs_self (2 * sp * sm * (-1 : ℝ) ^ n * Real.cos (L.θ + A))
    have h2 : |2 * sp * sm * (-1 : ℝ) ^ n * Real.cos (L.θ + A)| ≤ 2 * sp * |sm| := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hsp_nn,
        abs_pow, abs_neg, abs_one, one_pow, mul_one]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    exact h1.trans h2
  have hsq_le : nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2 ≤ (sp + |sm|) ^ 2 := by
    rw [hsum]
    have hsm_sq : sm ^ 2 = |sm| ^ 2 := (sq_abs sm).symm
    linarith only [hcross, hsm_sq]
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, hsq_le⟩

private lemma round_pi_dist_lt_of_abs_sin_lt {x : ℝ} (h : |Real.sin x| < 1 / 48) :
    |x - (round (x / Real.pi) : ℝ) * Real.pi| < Real.pi / 96 := by
  let k : ℤ := round (x / Real.pi)
  have hk_le : |x - (k : ℝ) * Real.pi| ≤ Real.pi / 2 := by
    have h1 := abs_sub_round (x / Real.pi)
    have heq : x - (k : ℝ) * Real.pi = (x / Real.pi - (k : ℝ)) * Real.pi := by
      field_simp [Real.pi_ne_zero]
    rw [heq, abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_mul_of_nonneg_right h1 Real.pi_pos.le).trans_eq (by ring)
  have hs_eq : |Real.sin (x - (k : ℝ) * Real.pi)| = |Real.sin x| := by
    have heq : x = (x - (k : ℝ) * Real.pi) + (k : ℝ) * Real.pi := by ring
    conv_rhs => rw [heq, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one,
      one_zpow, one_mul]
  have hsin_mul : (2 / Real.pi) * |x - (k : ℝ) * Real.pi| ≤
      |Real.sin (x - (k : ℝ) * Real.pi)| := by
    set v := x - (k : ℝ) * Real.pi
    rcases le_total 0 v with h0 | h0
    · rw [abs_of_nonneg h0] at hk_le ⊢
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))]
      exact Real.mul_le_sin h0 hk_le
    · have hv' : 0 ≤ -v := neg_nonneg.mpr h0
      rw [abs_of_nonpos h0] at hk_le ⊢
      rw [← abs_neg (Real.sin v), ← Real.sin_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hv' (by linarith [Real.pi_pos]))]
      exact Real.mul_le_sin hv' hk_le
  rw [hs_eq] at hsin_mul
  have h2d : (2 / Real.pi) * |x - (k : ℝ) * Real.pi| < 1 / 48 := hsin_mul.trans_lt h
  have hmul := mul_lt_mul_of_pos_left h2d (div_pos Real.pi_pos two_pos)
  have hL : (Real.pi / 2) * ((2 / Real.pi) * |x - (k : ℝ) * Real.pi|) =
      |x - (k : ℝ) * Real.pi| := by
    field_simp [Real.pi_ne_zero]
  have hR : (Real.pi / 2) * (1 / 48 : ℝ) = Real.pi / 96 := by ring
  linarith [hL, hR]

private lemma mid_left_near_data {c_split B_L1 μ_n : ℝ} {gL gL' φL φ' : ℝ → ℝ}
    {x_L : ℝ} (hc_split : c_split = 1 / 48)
    (hxL_pos : 0 < x_L) (hxL_lt : x_L < Real.pi / 2)
    (hφL_mono : StrictMonoOn φL (Icc (0 : ℝ) (Real.pi / 2)))
    (hφ'_pos : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < φ' x)
    (hgL_approx : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2),
      |gL x - 1 * Real.sin (φL x)| ≤ (B_L1 + 1) / μ_n)
    (hgL'_approx : ∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2),
      |gL' x - φ' x * 1 * Real.cos (φL x)| < φ' x * 1 / 2)
    (hB_L1_le_half : (B_L1 + 1) / μ_n ≤ (1 / 4) * c_split)
    (hgapL_lo : Real.pi / 32 ≤ φL (Real.pi / 2) - φL x_L)
    (hgapL_hi : φL (Real.pi / 2) - φL x_L ≤ 3 * Real.pi / 16)
    (hlt_c : |Real.sin (φL (Real.pi / 2))| < c_split) :
    ∃ k_L : ℤ,
      |φL (Real.pi / 2) - (k_L : ℝ) * Real.pi| < Real.pi / 48 ∧
      φL x_L ≤ (k_L : ℝ) * Real.pi - Real.pi / 96 ∧
      c_split ≤ |Real.sin (φL x_L)| ∧
      (-1 : ℝ) ^ k_L * gL x_L < 0 ∧
      (∀ x ∈ Ioo x_L (Real.pi / 2), 0 < (-1 : ℝ) ^ k_L * gL' x) ∧
      (∀ x ∈ Icc x_L (Real.pi / 2), |φL x - (k_L : ℝ) * Real.pi| ≤ Real.pi / 4) := by
  have hmid_lt : |Real.sin (φL (Real.pi / 2))| < 1 / 48 := hc_split ▸ hlt_c
  let k_L : ℤ := round (φL (Real.pi / 2) / Real.pi)
  have hkl_96 : |φL (Real.pi / 2) - (k_L : ℝ) * Real.pi| < Real.pi / 96 :=
    round_pi_dist_lt_of_abs_sin_lt hmid_lt
  have hkl_close : |φL (Real.pi / 2) - (k_L : ℝ) * Real.pi| < Real.pi / 48 := by
    linarith only [hkl_96, Real.pi_pos]
  have hxL_le : φL x_L ≤ (k_L : ℝ) * Real.pi - Real.pi / 96 := by
    linarith only [(abs_lt.mp hkl_96).2, hgapL_lo, Real.pi_pos]
  have hwin_abs : ∀ x ∈ Icc x_L (Real.pi / 2),
      |φL x - (k_L : ℝ) * Real.pi| ≤ Real.pi / 4 := by
    intro x hx
    have hmono1 : φL x_L ≤ φL x := hφL_mono.monotoneOn
      ⟨hxL_pos.le, hxL_lt.le⟩ ⟨le_trans hxL_pos.le hx.1, hx.2⟩ hx.1
    have hmono2 : φL x ≤ φL (Real.pi / 2) := hφL_mono.monotoneOn
      ⟨le_trans hxL_pos.le hx.1, hx.2⟩ ⟨(hxL_pos.trans hxL_lt).le, le_rfl⟩ hx.2
    rw [abs_le]
    constructor <;> linarith only [(abs_lt.mp hkl_96).1, (abs_lt.mp hkl_96).2,
      hgapL_hi, hmono1, hmono2, Real.pi_pos]
  have hdist_xL : ∀ j : ℤ, Real.pi / 96 ≤ |φL x_L - (j : ℝ) * Real.pi| := by
    intro j
    by_cases hj : j = k_L
    · subst hj
      rw [abs_of_neg (by linarith only [hxL_le, Real.pi_pos])]
      linarith only [hxL_le]
    · have hj_dist : Real.pi ≤ |(j : ℝ) * Real.pi - (k_L : ℝ) * Real.pi| := by
        have hne : (1 : ℤ) ≤ |j - k_L| := Int.one_le_abs (sub_ne_zero.mpr hj)
        have hid : (j : ℝ) * Real.pi - (k_L : ℝ) * Real.pi =
            ((j - k_L : ℤ) : ℝ) * Real.pi := by push_cast; ring
        rw [hid, abs_mul, abs_of_pos Real.pi_pos, ← Int.cast_abs]
        have hcast : (1 : ℝ) ≤ ((|j - k_L| : ℤ) : ℝ) := by exact_mod_cast hne
        calc Real.pi = 1 * Real.pi := (one_mul _).symm
          _ ≤ ((|j - k_L| : ℤ) : ℝ) * Real.pi := mul_le_mul_of_nonneg_right hcast Real.pi_pos.le
      have htri : |(j : ℝ) * Real.pi - (k_L : ℝ) * Real.pi| ≤
          |φL x_L - (j : ℝ) * Real.pi| + |φL x_L - (k_L : ℝ) * Real.pi| := by
        have hid : (j : ℝ) * Real.pi - (k_L : ℝ) * Real.pi =
            ((j : ℝ) * Real.pi - φL x_L) + (φL x_L - (k_L : ℝ) * Real.pi) := by ring
        rw [hid]
        calc _ ≤ |(j : ℝ) * Real.pi - φL x_L| + |φL x_L - (k_L : ℝ) * Real.pi| := abs_add_le _ _
          _ = |φL x_L - (j : ℝ) * Real.pi| + |φL x_L - (k_L : ℝ) * Real.pi| := by
              rw [abs_sub_comm]
      have hxL_pi4 := hwin_abs x_L ⟨le_rfl, hxL_lt.le⟩
      linarith only [hj_dist, htri, hxL_pi4, Real.pi_pos]
  have hsin_xL : c_split ≤ |Real.sin (φL x_L)| := by
    have h1 := abs_sin_ge_of_dist_int_pi (by positivity : (0 : ℝ) ≤ Real.pi / 96)
      (by linarith only [Real.pi_pos]) hdist_xL
    have h2 : (2 / Real.pi) * (Real.pi / 96) = 1 / 48 := by
      field_simp [Real.pi_ne_zero]; ring
    linarith only [h1, h2, hc_split]
  have hgL_xL_neg : (-1 : ℝ) ^ k_L * gL x_L < 0 := by
    have hsin_xL_sgn : (-1 : ℝ) ^ k_L * Real.sin (φL x_L) ≤ -c_split := by
      have hlo : (k_L : ℝ) * Real.pi - Real.pi / 4 ≤ φL x_L := by
        linarith only [(abs_le.mp (hwin_abs x_L ⟨le_rfl, hxL_lt.le⟩)).1]
      have heq : φL x_L = (φL x_L - (k_L : ℝ) * Real.pi) + (k_L : ℝ) * Real.pi := by ring
      have hs : (-1 : ℝ) ^ k_L * Real.sin (φL x_L) =
          Real.sin (φL x_L - (k_L : ℝ) * Real.pi) := by
        conv_lhs => rw [heq, Real.sin_add_int_mul_pi, ← mul_assoc, ← mul_zpow, neg_one_mul,
          neg_neg, one_zpow, one_mul]
      have hv_neg : φL x_L - (k_L : ℝ) * Real.pi ≤ -(Real.pi / 96) := by
        linarith only [hxL_le]
      have hmul : c_split ≤ Real.sin (-(φL x_L - (k_L : ℝ) * Real.pi)) := by
        have h1 := Real.mul_le_sin (by linarith only [hv_neg, Real.pi_pos] :
          0 ≤ -(φL x_L - (k_L : ℝ) * Real.pi))
          (by linarith only [hlo, Real.pi_pos] : -(φL x_L - (k_L : ℝ) * Real.pi) ≤ Real.pi / 2)
        have h2 : (2 / Real.pi) * (Real.pi / 96) = c_split := by
          rw [hc_split]; field_simp [Real.pi_ne_zero]; ring
        have h3 : (2 / Real.pi) * (Real.pi / 96) ≤
            (2 / Real.pi) * -(φL x_L - (k_L : ℝ) * Real.pi) :=
          mul_le_mul_of_nonneg_left (by linarith only [hv_neg]) (by positivity)
        linarith only [h1, h2, h3]
      rw [Real.sin_neg] at hmul
      linarith only [hs, hmul]
    have ha := hgL_approx x_L ⟨hxL_pos.le, hxL_lt.le⟩
    rw [one_mul] at ha
    have hmul_b : |(-1 : ℝ) ^ k_L * gL x_L - (-1 : ℝ) ^ k_L * Real.sin (φL x_L)| ≤
        (B_L1 + 1) / μ_n := by
      rw [← mul_sub, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      exact ha
    have hc_pos : 0 < c_split := by rw [hc_split]; norm_num
    linarith only [(abs_le.mp hmul_b).2, hsin_xL_sgn, hB_L1_le_half, hc_pos]
  have hgL'_pos : ∀ x ∈ Ioo x_L (Real.pi / 2), 0 < (-1 : ℝ) ^ k_L * gL' x := by
    intro x hx
    have hx_ioo : x ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨lt_trans hxL_pos hx.1, hx.2⟩
    have hx_icc : x ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨hx_ioo.1.le, hx_ioo.2.le⟩
    have hcos_ge : 1 / 2 ≤ (-1 : ℝ) ^ k_L * Real.cos (φL x) := by
      have heq : φL x = (φL x - (k_L : ℝ) * Real.pi) + (k_L : ℝ) * Real.pi := by ring
      have hc_eq : (-1 : ℝ) ^ k_L * Real.cos (φL x) = Real.cos (φL x - (k_L : ℝ) * Real.pi) := by
        conv_lhs => rw [heq, Real.cos_add_int_mul_pi, ← mul_assoc, ← mul_zpow, neg_one_mul,
          neg_neg, one_zpow, one_mul]
      rw [hc_eq, ← Real.cos_abs]
      have habs : |φL x - (k_L : ℝ) * Real.pi| ≤ Real.pi / 3 :=
        (hwin_abs x ⟨hx.1.le, hx.2.le⟩).trans (by linarith only [Real.pi_pos])
      calc 1 / 2 = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
        _ ≤ Real.cos |φL x - (k_L : ℝ) * Real.pi| :=
            Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [Real.pi_pos]) habs
    have hφ'x : 0 < φ' x := hφ'_pos x hx_icc
    have hdiff := hgL'_approx x hx_ioo
    have hmul_b : |(-1 : ℝ) ^ k_L * gL' x - φ' x * ((-1 : ℝ) ^ k_L * Real.cos (φL x))| <
        φ' x / 2 := by
      have heq : (-1 : ℝ) ^ k_L * gL' x - φ' x * ((-1 : ℝ) ^ k_L * Real.cos (φL x)) =
          (-1 : ℝ) ^ k_L * (gL' x - φ' x * 1 * Real.cos (φL x)) := by ring
      rw [heq, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      simpa [mul_one] using hdiff
    have hprod := mul_le_mul_of_nonneg_left hcos_ge hφ'x.le
    linarith only [(abs_lt.mp hmul_b).1, hprod]
  exact ⟨k_L, hkl_close, hxL_le, hsin_xL, hgL_xL_neg, hgL'_pos, hwin_abs⟩

private lemma mid_right_near_data {c_split c_Rmid R_min R B_R1 μ_n : ℝ}
    {gR gR' φR φ' : ℝ → ℝ} {x_R : ℝ} (hc_split : c_split = 1 / 48)
    (hc_Rmid_le : c_Rmid ≤ c_split) (hc_split_pos : 0 < c_split)
    (hR_min : 0 < R_min) (hR_low : R_min ≤ R) (hR_pos : 0 < R)
    (hxR_gt : Real.pi / 2 < x_R) (hxR_lt : x_R < Real.pi)
    (hφR_mono : StrictMonoOn φR (Icc (Real.pi / 2) Real.pi))
    (hφ'_pos : ∀ x ∈ Icc (Real.pi / 2) Real.pi, 0 < φ' x)
    (hgR_approx : ∀ x ∈ Icc (Real.pi / 2) Real.pi,
      |gR x - R * Real.sin (φR x)| ≤ (B_R1 + 1) / μ_n)
    (hgR'_approx : ∀ x ∈ Ioo (Real.pi / 2) Real.pi,
      |gR' x - φ' x * R * Real.cos (φR x)| < φ' x * R / 2)
    (hB_R1_le_half : (B_R1 + 1) / μ_n ≤ (R_min / 4) * c_split)
    (hgapR_lo : Real.pi / 32 ≤ φR x_R - φR (Real.pi / 2))
    (hgapR_hi : φR x_R - φR (Real.pi / 2) ≤ 3 * Real.pi / 16)
    (hlt_c : |Real.sin (φR (Real.pi / 2))| < c_Rmid) :
    ∃ k_R : ℤ,
      |φR (Real.pi / 2) - (k_R : ℝ) * Real.pi| < Real.pi / 48 ∧
      (k_R : ℝ) * Real.pi + Real.pi / 96 ≤ φR x_R ∧
      c_Rmid ≤ |Real.sin (φR x_R)| ∧
      0 < (-1 : ℝ) ^ k_R * gR x_R ∧
      (∀ x ∈ Ioo (Real.pi / 2) x_R, 0 < (-1 : ℝ) ^ k_R * gR' x) ∧
      (∀ x ∈ Icc (Real.pi / 2) x_R, |φR x - (k_R : ℝ) * Real.pi| ≤ Real.pi / 4) := by
  have hmid_lt : |Real.sin (φR (Real.pi / 2))| < 1 / 48 := by
    linarith only [hlt_c, hc_Rmid_le, hc_split]
  let k_R : ℤ := round (φR (Real.pi / 2) / Real.pi)
  have hkr_96 : |φR (Real.pi / 2) - (k_R : ℝ) * Real.pi| < Real.pi / 96 :=
    round_pi_dist_lt_of_abs_sin_lt hmid_lt
  have hkr_48 : |φR (Real.pi / 2) - (k_R : ℝ) * Real.pi| < Real.pi / 48 := by
    linarith only [hkr_96, Real.pi_pos]
  have hxR_ge : (k_R : ℝ) * Real.pi + Real.pi / 96 ≤ φR x_R := by
    linarith only [(abs_lt.mp hkr_96).1, hgapR_lo, Real.pi_pos]
  have hwin_abs : ∀ x ∈ Icc (Real.pi / 2) x_R,
      |φR x - (k_R : ℝ) * Real.pi| ≤ Real.pi / 4 := by
    intro x hx
    have hmono1 : φR (Real.pi / 2) ≤ φR x := hφR_mono.monotoneOn
      ⟨le_rfl, (hxR_gt.trans hxR_lt).le⟩ ⟨hx.1, hx.2.trans hxR_lt.le⟩ hx.1
    have hmono2 : φR x ≤ φR x_R := hφR_mono.monotoneOn
      ⟨hx.1, hx.2.trans hxR_lt.le⟩ ⟨hxR_gt.le, hxR_lt.le⟩ hx.2
    rw [abs_le]
    constructor <;> linarith only [(abs_lt.mp hkr_96).1, (abs_lt.mp hkr_96).2,
      hgapR_hi, hmono1, hmono2, Real.pi_pos]
  have hdist_xR : ∀ j : ℤ, Real.pi / 96 ≤ |φR x_R - (j : ℝ) * Real.pi| := by
    intro j
    by_cases hj : j = k_R
    · subst hj
      rw [abs_of_nonneg (by linarith only [hxR_ge, Real.pi_pos])]
      linarith only [hxR_ge]
    · have hj_dist : Real.pi ≤ |(j : ℝ) * Real.pi - (k_R : ℝ) * Real.pi| := by
        have hne : (1 : ℤ) ≤ |j - k_R| := Int.one_le_abs (sub_ne_zero.mpr hj)
        have hid : (j : ℝ) * Real.pi - (k_R : ℝ) * Real.pi =
            ((j - k_R : ℤ) : ℝ) * Real.pi := by push_cast; ring
        rw [hid, abs_mul, abs_of_pos Real.pi_pos, ← Int.cast_abs]
        have hcast : (1 : ℝ) ≤ ((|j - k_R| : ℤ) : ℝ) := by exact_mod_cast hne
        calc Real.pi = 1 * Real.pi := (one_mul _).symm
          _ ≤ ((|j - k_R| : ℤ) : ℝ) * Real.pi := mul_le_mul_of_nonneg_right hcast Real.pi_pos.le
      have htri : |(j : ℝ) * Real.pi - (k_R : ℝ) * Real.pi| ≤
          |φR x_R - (j : ℝ) * Real.pi| + |φR x_R - (k_R : ℝ) * Real.pi| := by
        have hid : (j : ℝ) * Real.pi - (k_R : ℝ) * Real.pi =
            ((j : ℝ) * Real.pi - φR x_R) + (φR x_R - (k_R : ℝ) * Real.pi) := by ring
        rw [hid]
        calc _ ≤ |(j : ℝ) * Real.pi - φR x_R| + |φR x_R - (k_R : ℝ) * Real.pi| := abs_add_le _ _
          _ = |φR x_R - (j : ℝ) * Real.pi| + |φR x_R - (k_R : ℝ) * Real.pi| := by
              rw [abs_sub_comm]
      have hxR_pi4 := hwin_abs x_R ⟨hxR_gt.le, le_rfl⟩
      linarith only [hj_dist, htri, hxR_pi4, Real.pi_pos]
  have hsin_xR : c_Rmid ≤ |Real.sin (φR x_R)| := by
    have h1 := abs_sin_ge_of_dist_int_pi (by positivity : (0 : ℝ) ≤ Real.pi / 96)
      (by linarith only [Real.pi_pos]) hdist_xR
    have h2 : (2 / Real.pi) * (Real.pi / 96) = c_split := by
      rw [hc_split]; field_simp [Real.pi_ne_zero]; ring
    linarith only [h1, h2, hc_Rmid_le]
  have hgR_xR_pos : 0 < (-1 : ℝ) ^ k_R * gR x_R := by
    have hsin_xR_sgn : c_split ≤ (-1 : ℝ) ^ k_R * Real.sin (φR x_R) := by
      have heq : φR x_R = (φR x_R - (k_R : ℝ) * Real.pi) + (k_R : ℝ) * Real.pi := by ring
      have hs : (-1 : ℝ) ^ k_R * Real.sin (φR x_R) =
          Real.sin (φR x_R - (k_R : ℝ) * Real.pi) := by
        conv_lhs => rw [heq, Real.sin_add_int_mul_pi, ← mul_assoc, ← mul_zpow, neg_one_mul,
          neg_neg, one_zpow, one_mul]
      have hv_ge : Real.pi / 96 ≤ φR x_R - (k_R : ℝ) * Real.pi := by linarith only [hxR_ge]
      have hv_hi : φR x_R - (k_R : ℝ) * Real.pi ≤ Real.pi / 4 :=
        (abs_le.mp (hwin_abs x_R ⟨hxR_gt.le, le_rfl⟩)).2
      have h1 := Real.mul_le_sin (by linarith only [hv_ge, Real.pi_pos] :
        0 ≤ φR x_R - (k_R : ℝ) * Real.pi)
        (by linarith only [hv_hi, Real.pi_pos] : φR x_R - (k_R : ℝ) * Real.pi ≤ Real.pi / 2)
      have h2 : (2 / Real.pi) * (Real.pi / 96) = c_split := by
        rw [hc_split]; field_simp [Real.pi_ne_zero]; ring
      have h3 : (2 / Real.pi) * (Real.pi / 96) ≤ (2 / Real.pi) * (φR x_R - (k_R : ℝ) * Real.pi) :=
        mul_le_mul_of_nonneg_left hv_ge (by positivity)
      rw [hs]; linarith only [h1, h2, h3]
    have ha := hgR_approx x_R ⟨hxR_gt.le, hxR_lt.le⟩
    have hmul_b : |(-1 : ℝ) ^ k_R * gR x_R - R * ((-1 : ℝ) ^ k_R * Real.sin (φR x_R))| ≤
        (B_R1 + 1) / μ_n := by
      have heq : (-1 : ℝ) ^ k_R * gR x_R - R * ((-1 : ℝ) ^ k_R * Real.sin (φR x_R)) =
          (-1 : ℝ) ^ k_R * (gR x_R - R * Real.sin (φR x_R)) := by ring
      rw [heq, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      exact ha
    have hRc : R_min * c_split ≤ R * ((-1 : ℝ) ^ k_R * Real.sin (φR x_R)) :=
      mul_le_mul hR_low hsin_xR_sgn hc_split_pos.le hR_pos.le
    have hBR_lt : (B_R1 + 1) / μ_n < R_min * c_split := by
      have : 0 < R_min * c_split := mul_pos hR_min hc_split_pos
      linarith only [hB_R1_le_half, this]
    linarith only [(abs_le.mp hmul_b).1, hRc, hBR_lt]
  have hgR'_pos : ∀ x ∈ Ioo (Real.pi / 2) x_R, 0 < (-1 : ℝ) ^ k_R * gR' x := by
    intro x hx
    have hx_ioo : x ∈ Ioo (Real.pi / 2) Real.pi := ⟨hx.1, lt_trans hx.2 hxR_lt⟩
    have hx_icc : x ∈ Icc (Real.pi / 2) Real.pi := ⟨hx_ioo.1.le, hx_ioo.2.le⟩
    have hcos_ge : 1 / 2 ≤ (-1 : ℝ) ^ k_R * Real.cos (φR x) := by
      have heq : φR x = (φR x - (k_R : ℝ) * Real.pi) + (k_R : ℝ) * Real.pi := by ring
      have hc_eq : (-1 : ℝ) ^ k_R * Real.cos (φR x) = Real.cos (φR x - (k_R : ℝ) * Real.pi) := by
        conv_lhs => rw [heq, Real.cos_add_int_mul_pi, ← mul_assoc, ← mul_zpow, neg_one_mul,
          neg_neg, one_zpow, one_mul]
      rw [hc_eq, ← Real.cos_abs]
      have habs : |φR x - (k_R : ℝ) * Real.pi| ≤ Real.pi / 3 :=
        (hwin_abs x ⟨hx.1.le, hx.2.le⟩).trans (by linarith only [Real.pi_pos])
      calc 1 / 2 = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
        _ ≤ Real.cos |φR x - (k_R : ℝ) * Real.pi| :=
            Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [Real.pi_pos]) habs
    have hφ'x : 0 < φ' x := hφ'_pos x hx_icc
    have hdiff := hgR'_approx x hx_ioo
    have hmul_b : |(-1 : ℝ) ^ k_R * gR' x - φ' x * R * ((-1 : ℝ) ^ k_R * Real.cos (φR x))| <
        φ' x * R / 2 := by
      have heq : (-1 : ℝ) ^ k_R * gR' x - φ' x * R * ((-1 : ℝ) ^ k_R * Real.cos (φR x)) =
          (-1 : ℝ) ^ k_R * (gR' x - φ' x * R * Real.cos (φR x)) := by ring
      rw [heq, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      exact hdiff
    have hφR_pos : 0 < φ' x * R := mul_pos hφ'x hR_pos
    have hprod := mul_le_mul_of_nonneg_left hcos_ge hφR_pos.le
    linarith only [(abs_lt.mp hmul_b).1, hprod]
  exact ⟨k_R, hkr_48, hxR_ge, hsin_xR, hgR_xR_pos, hgR'_pos, hwin_abs⟩

/-- Uniform $C^1$ approximation, phase monotonicity, and symmetric endpoint/midpoint window bounds
on $[0, \pi/2]$ and $[\pi/2, \pi]$ (with fallback inner windows $[0, x_L]$ and $[x_R, \pi]$ when
$\varphi_L(\pi/2)$ or $\varphi_R(\pi/2)$ approaches $\pi\mathbb{Z}$) for `nodal_count_and_ordering`.
-/
lemma nodal_count_branch_data (L : DiscontinuousDiracProblem) (μ : ℕ → ℝ)
    {N₀ : ℕ} {C_eig : ℝ} (hC_eig : 0 ≤ C_eig)
    (hμ_asymp : ∀ n ≥ N₀, IsEigenvalue L (μ n : ℂ) ∧
      |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ))
    (hquad : (L.θ < Real.pi / 2 ∧ L.β < Real.pi / 2) ∨
      (Real.pi / 2 < L.θ ∧ Real.pi / 2 < L.β)) :
    ∃ (N : ℕ) (MV c_θ c_split c_Rmid B_L1 B_R1 : ℝ),
      0 < MV ∧ 0 < c_θ ∧ 0 < c_split ∧ 0 < c_Rmid ∧ 0 < B_L1 ∧ 0 < B_R1 ∧
      c_θ ≤ |Real.cos L.β| ∧
      c_Rmid ≤ c_split ∧ c_Rmid ≤ Real.pi / 4 ∧
      (∀ x ∈ Icc (0 : ℝ) Real.pi, |L.V x| ≤ MV) ∧
      ∀ n ≥ N,
        let gL : ℝ → ℝ := fun x ↦ (psi₁Left L (μ n : ℂ) x).re
        let gL' : ℝ → ℝ := fun x ↦
          -(μ n - L.V x) * (psi₂Left L (μ n : ℂ) x).re - L.m * (psi₂Left L (μ n : ℂ) x).re
        let gR : ℝ → ℝ := fun x ↦ (psi₁Right L (μ n : ℂ) x).re
        let gR' : ℝ → ℝ := fun x ↦
          -(μ n - L.V x) * (psi₂Right L (μ n : ℂ) x).re - L.m * (psi₂Right L (μ n : ℂ) x).re
        let φL : ℝ → ℝ := fun x ↦ μ n * x - rho L.V x - L.θ + Real.pi / 2
        let φ' : ℝ → ℝ := fun x ↦ μ n - L.V x
        let δ_half : ℝ := -(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)
        let φR : ℝ → ℝ := fun x ↦ φL x + δ_half
        let R : ℝ := Real.sqrt (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2)
        let η_L : ℝ := min (min c_θ c_split) (Real.pi / 4)
        let η_R : ℝ := min c_Rmid (Real.pi / 4)
        let h_step : ℝ := Real.pi / (10 * (n : ℝ))
        let x_L : ℝ := Real.pi / 2 - h_step
        let x_R : ℝ := Real.pi / 2 + h_step
        0 < μ n ∧ (n : ℝ) / 2 ≤ μ n ∧ 16 * MV + 4 ≤ (n : ℝ) ∧
        0 < x_L ∧ x_L < Real.pi / 2 ∧ Real.pi / 2 < x_R ∧ x_R < Real.pi ∧
        0 < R ∧ (B_R1 + 1) / μ n ≤ R ∧
        |(μ n - unperturbedEigenvalue L n) * Real.pi| ≤ c_θ / 4 ∧
        StrictMonoOn φL (Icc (0 : ℝ) (Real.pi / 2)) ∧
        StrictMonoOn φR (Icc (Real.pi / 2) Real.pi) ∧
        (∀ x ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < φ' x) ∧
        (∀ x ∈ Icc (Real.pi / 2) Real.pi, 0 < φ' x) ∧
        (∀ x ∈ Icc (0 : ℝ) (Real.pi / 2), |gL x - 1 * Real.sin (φL x)| ≤ (B_L1 + 1) / μ n) ∧
        (∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2), |gL' x - φ' x * 1 * Real.cos (φL x)| < φ' x * 1 / 2) ∧
        (∀ x ∈ Icc (Real.pi / 2) Real.pi, |gR x - R * Real.sin (φR x)| ≤ (B_R1 + 1) / μ n) ∧
        (∀ x ∈ Ioo (Real.pi / 2) Real.pi, |gR' x - φ' x * R * Real.cos (φR x)| < φ' x * R / 2) ∧
        min c_θ c_split ≤ |Real.sin (φL 0)| ∧
        c_Rmid ≤ |Real.sin (φR Real.pi)| ∧
        (B_L1 + 1) / μ n < 1 * ((2 / Real.pi) * η_L) ∧
        (B_R1 + 1) / μ n < R * ((2 / Real.pi) * η_R) ∧
        Real.pi / 32 ≤ φL (Real.pi / 2) - φL x_L ∧
        φL (Real.pi / 2) - φL x_L ≤ 3 * Real.pi / 16 ∧
        Real.pi / 32 ≤ φR x_R - φR (Real.pi / 2) ∧
        φR x_R - φR (Real.pi / 2) ≤ 3 * Real.pi / 16 ∧
        (c_split ≤ |Real.sin (φL (Real.pi / 2))| → gL (Real.pi / 2) ≠ 0 ∧
          0 < gL (Real.pi / 2) * Real.sin (φL (Real.pi / 2))) ∧
        (c_Rmid ≤ |Real.sin (φR (Real.pi / 2))| → gR (Real.pi / 2) ≠ 0 ∧
          0 < gR (Real.pi / 2) * (R * Real.sin (φR (Real.pi / 2)))) ∧
        (|Real.sin (φL (Real.pi / 2))| < c_split →
          ∃ k_L : ℤ,
            |φL (Real.pi / 2) - (k_L : ℝ) * Real.pi| < Real.pi / 48 ∧
            φL x_L ≤ (k_L : ℝ) * Real.pi - Real.pi / 96 ∧
            c_split ≤ |Real.sin (φL x_L)| ∧
            (-1 : ℝ) ^ k_L * gL x_L < 0 ∧
            (∀ x ∈ Ioo x_L (Real.pi / 2), 0 < (-1 : ℝ) ^ k_L * gL' x) ∧
            (∀ x ∈ Icc x_L (Real.pi / 2), |φL x - (k_L : ℝ) * Real.pi| ≤ Real.pi / 4)) ∧
        (|Real.sin (φR (Real.pi / 2))| < c_Rmid →
          ∃ k_R : ℤ,
            |φR (Real.pi / 2) - (k_R : ℝ) * Real.pi| < Real.pi / 48 ∧
            (k_R : ℝ) * Real.pi + Real.pi / 96 ≤ φR x_R ∧
            c_Rmid ≤ |Real.sin (φR x_R)| ∧
            0 < (-1 : ℝ) ^ k_R * gR x_R ∧
            (∀ x ∈ Ioo (Real.pi / 2) x_R, 0 < (-1 : ℝ) ^ k_R * gR' x) ∧
            (∀ x ∈ Icc (Real.pi / 2) x_R, |φR x - (k_R : ℝ) * Real.pi| ≤ Real.pi / 4)) := by
  obtain ⟨xV, _, hxV⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr Real.pi_pos.le⟩ : (Icc (0 : ℝ) Real.pi).Nonempty)
    L.hV_cont.norm.continuousOn
  let MV : ℝ := max ‖L.V xV‖ 1
  have hMV_pos : 0 < MV := by dsimp only [MV]; positivity
  have hMV_b : ∀ x ∈ Icc (0 : ℝ) Real.pi, |L.V x| ≤ MV := fun x hx ↦
    le_trans (hxV hx) (le_max_left _ _)
  let R_min : ℝ := sigmaPlus L.σ - |sigmaMinus L.σ|
  have hR_min : 0 < R_min := sub_pos.mpr (abs_sigmaMinus_lt_sigmaPlus L.hσ)
  let R_max : ℝ := sigmaPlus L.σ + |sigmaMinus L.σ|
  have hR_max : 0 < R_max := by
    dsimp only [R_max]; linarith only [sigmaPlus_pos L.hσ, abs_nonneg (sigmaMinus L.σ)]
  let c_θ : ℝ := min |Real.cos L.θ| |Real.cos L.β|
  have hc_θ : 0 < c_θ := by
    rcases hquad with ⟨hθ1, hβ1⟩ | ⟨hθ2, hβ2⟩
    · refine lt_min (abs_pos.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith [L.hθ.1], hθ1⟩).ne')
        (abs_pos.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith [L.hβ.1], hβ1⟩).ne')
    · refine lt_min
        (abs_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt hθ2 (by linarith [L.hθ.2])).ne)
        (abs_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt hβ2 (by linarith [L.hβ.2])).ne)
  let c_split : ℝ := 1 / 48
  have hc_split : 0 < c_split := by norm_num
  let c_Rmid : ℝ := min (c_θ / 2) c_split
  have hc_Rmid : 0 < c_Rmid := lt_min (half_pos hc_θ) hc_split
  let M_γ : ℝ := |L.β| + |L.θ| + Real.pi / 2 + 1
  let C_μ : ℝ := C_eig + M_γ / Real.pi + 1
  let B_L1 : ℝ := 2 * |L.m| + L.m ^ 2 * Real.pi / 2 + 1
  let B_R1 : ℝ := R_max * |L.m| + R_max * L.m ^ 2 * Real.pi / 2 +
    |sigmaMinus L.σ| * 2 * C_eig * Real.pi + 1
  have hBL1_pos : 0 < B_L1 := by dsimp only [B_L1]; positivity
  have hBR1_pos : 0 < B_R1 := by dsimp only [B_R1]; positivity
  let B_dL : ℝ := MV + |L.m| + 1
  let B_dR : ℝ := R_max * MV + |L.m| * R_max + 1
  let η_L : ℝ := min (min c_θ c_split) (Real.pi / 4)
  let η_R : ℝ := min c_Rmid (Real.pi / 4)
  have hηL_pos : 0 < η_L := lt_min (lt_min hc_θ hc_split) (by positivity)
  have hηR_pos : 0 < η_R := lt_min hc_Rmid (by positivity)
  obtain ⟨R₁L, hR₁L, hthm1L⟩ := theorem1_left L 1 zero_lt_one
  obtain ⟨R₁R, hR₁R, hthm1R⟩ := theorem1_right L 1 zero_lt_one
  let ε_μ1 : ℝ := min (c_θ / (4 * Real.pi)) (min (c_split / Real.pi) (1 / 4))
  have hε_μ1 : 0 < ε_μ1 :=
    lt_min (div_pos hc_θ (by positivity))
      (lt_min (div_pos hc_split (by positivity)) (by norm_num))
  let N_bound : ℝ := max (max (2 * R₁L) (2 * R₁R))
    (max (max (8 * C_μ) (16 * MV + 4))
      (max (max (128 * (B_L1 + 1) / c_split) (128 * (B_L1 + 1) / ((2 / Real.pi) * η_L)))
        (max (max (128 * (B_R1 + 1) / (R_min * c_split))
          (max (128 * (B_R1 + 1) / R_min) (128 * (B_R1 + 1) / (R_min * ((2 / Real.pi) * η_R)))))
          (max (32 * (B_dL + 2)) (max (32 * (B_dR + 2) / R_min)
            (max (16 * (|L.θ| + Real.pi + 1)) (C_eig / ε_μ1 + 1)))))))
  have hN_bound_pos : 0 < N_bound :=
    lt_of_lt_of_le (mul_pos two_pos hR₁L) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨N_arch, hN_arch⟩ := exists_nat_gt N_bound
  refine ⟨max N₀ N_arch + 1, MV, c_θ, c_split, c_Rmid, B_L1, B_R1,
    hMV_pos, hc_θ, hc_split, hc_Rmid, hBL1_pos, hBR1_pos, min_le_right _ _,
    (min_le_right _ _ : c_Rmid ≤ c_split),
    le_trans (min_le_right _ _) (by dsimp only [c_split]; linarith only [Real.two_le_pi]),
    hMV_b, fun n hn ↦ ?_⟩
  have hn_Nμ0 : N₀ ≤ n :=
    le_trans (le_max_left N₀ N_arch) (Nat.le_of_lt (by omega))
  have hn_Narch : N_arch < n :=
    lt_of_le_of_lt (le_max_right N₀ N_arch) (by omega)
  have hn_gt : N_bound < (n : ℝ) := lt_trans hN_arch (Nat.cast_lt.mpr hn_Narch)
  have hnb_L : max (2 * R₁L) (2 * R₁R) ≤ N_bound := le_max_left _ _
  have hnb_R : max (max (8 * C_μ) (16 * MV + 4))
      (max (max (128 * (B_L1 + 1) / c_split) (128 * (B_L1 + 1) / ((2 / Real.pi) * η_L)))
        (max (max (128 * (B_R1 + 1) / (R_min * c_split))
          (max (128 * (B_R1 + 1) / R_min) (128 * (B_R1 + 1) / (R_min * ((2 / Real.pi) * η_R)))))
          (max (32 * (B_dL + 2)) (max (32 * (B_dR + 2) / R_min)
            (max (16 * (|L.θ| + Real.pi + 1)) (C_eig / ε_μ1 + 1)))))) ≤ N_bound :=
    le_max_right _ _
  have hnb_A : max (8 * C_μ) (16 * MV + 4) ≤ N_bound := (le_max_left _ _).trans hnb_R
  have hnb_B : max (max (128 * (B_L1 + 1) / c_split) (128 * (B_L1 + 1) / ((2 / Real.pi) * η_L)))
      (max (max (128 * (B_R1 + 1) / (R_min * c_split))
        (max (128 * (B_R1 + 1) / R_min) (128 * (B_R1 + 1) / (R_min * ((2 / Real.pi) * η_R)))))
        (max (32 * (B_dL + 2)) (max (32 * (B_dR + 2) / R_min)
          (max (16 * (|L.θ| + Real.pi + 1)) (C_eig / ε_μ1 + 1))))) ≤ N_bound :=
    (le_max_right _ _).trans hnb_R
  have hnb_B1 : max (128 * (B_L1 + 1) / c_split)
      (128 * (B_L1 + 1) / ((2 / Real.pi) * η_L)) ≤ N_bound :=
    (le_max_left _ _).trans hnb_B
  have hnb_B2 : max (max (128 * (B_R1 + 1) / (R_min * c_split))
      (max (128 * (B_R1 + 1) / R_min) (128 * (B_R1 + 1) / (R_min * ((2 / Real.pi) * η_R)))))
      (max (32 * (B_dL + 2)) (max (32 * (B_dR + 2) / R_min)
        (max (16 * (|L.θ| + Real.pi + 1)) (C_eig / ε_μ1 + 1)))) ≤ N_bound :=
    (le_max_right _ _).trans hnb_B
  have hnb_B21 : max (128 * (B_R1 + 1) / (R_min * c_split))
      (max (128 * (B_R1 + 1) / R_min) (128 * (B_R1 + 1) / (R_min * ((2 / Real.pi) * η_R)))) ≤
      N_bound :=
    (le_max_left _ _).trans hnb_B2
  have hnb_B22 : max (32 * (B_dL + 2)) (max (32 * (B_dR + 2) / R_min)
      (max (16 * (|L.θ| + Real.pi + 1)) (C_eig / ε_μ1 + 1))) ≤ N_bound :=
    (le_max_right _ _).trans hnb_B2
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans hN_bound_pos hn_gt
  have h16MV : 16 * MV + 4 ≤ (n : ℝ) := ((le_max_right _ _).trans hnb_A).trans hn_gt.le
  have h4MV : 4 * MV + 4 ≤ (n : ℝ) := by linarith only [h16MV, hMV_pos]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith only [h16MV, hMV_pos]
  have h8C : 8 * C_μ ≤ (n : ℝ) := ((le_max_left _ _).trans hnb_A).trans hn_gt.le
  have hμ_diff0 : |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ) :=
    (hμ_asymp n hn_Nμ0).2
  have hμ_diff1 : |μ n - unperturbedEigenvalue L n| ≤ ε_μ1 := by
    have hC_n : C_eig / ε_μ1 + 1 ≤ (n : ℝ) :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hnb_B22))).trans
        hn_gt.le
    have hC_le : C_eig ≤ ε_μ1 * (n : ℝ) := by
      have h1 : C_eig / ε_μ1 ≤ (n : ℝ) := by linarith only [hC_n]
      rw [div_le_iff₀ hε_μ1] at h1
      linarith only [h1]
    have hdiv_le : C_eig / (n : ℝ) ≤ ε_μ1 := (div_le_iff₀ hn_pos).mpr (by linarith only [hC_le])
    exact hμ_diff0.trans hdiv_le
  have hγ_b : |gammaShift L n| ≤ M_γ := by
    dsimp only [M_γ]
    rw [gammaShift_def]
    calc |L.β - L.θ - (-1 : ℝ) ^ n * Real.arcsin (gammaParam L)|
        ≤ |L.β - L.θ| + |(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)| := abs_sub _ _
      _ ≤ (|L.β| + |L.θ|) + 1 * (Real.pi / 2) := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have harc : |Real.arcsin (gammaParam L)| ≤ Real.pi / 2 :=
            abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
          have hadd := add_le_add (abs_sub L.β L.θ) harc
          linarith
      _ ≤ |L.β| + |L.θ| + Real.pi / 2 + 1 := by linarith
  have hμ_sub_n : |μ n - (n : ℝ)| ≤ C_μ := by
    have hμ₀ : unperturbedEigenvalue L n - (n : ℝ) = -gammaShift L n / Real.pi := by
      rw [unperturbedEigenvalue_def, gammaShift_def]; norm_cast; ring
    calc |μ n - (n : ℝ)|
        ≤ |μ n - unperturbedEigenvalue L n| + |unperturbedEigenvalue L n - (n : ℝ)| :=
          abs_sub_le _ _ _
      _ ≤ C_eig + M_γ / Real.pi := by
          rw [hμ₀, abs_div, abs_neg, abs_of_pos Real.pi_pos]
          have h1 : C_eig / (n : ℝ) ≤ C_eig := div_le_self hC_eig hn1
          exact add_le_add (le_trans hμ_diff0 h1) (div_le_div_of_nonneg_right hγ_b Real.pi_pos.le)
      _ ≤ C_μ := by dsimp only [C_μ]; linarith
  have hμ_half : (n : ℝ) / 2 ≤ μ n := by linarith [(abs_le.mp hμ_sub_n).1]
  have hμ_le_32n : μ n ≤ 3 * (n : ℝ) / 2 := by
    have hCμ_pos : 0 ≤ C_μ := by dsimp only [C_μ]; positivity
    linarith [(abs_le.mp hμ_sub_n).2]
  have hμ_le_98n : μ n ≤ 9 * (n : ℝ) / 8 := by
    have hC8 : C_μ ≤ (n : ℝ) / 8 := by linarith only [h8C]
    linarith [(abs_le.mp hμ_sub_n).2]
  have hμ_le_2n : μ n ≤ 2 * (n : ℝ) := by linarith
  have hμ_pos : 0 < μ n := by linarith
  have hμ_abs : |μ n| = μ n := abs_of_pos hμ_pos
  let h_step : ℝ := Real.pi / (10 * (n : ℝ))
  let x_L : ℝ := Real.pi / 2 - h_step
  let x_R : ℝ := Real.pi / 2 + h_step
  have hh_step_pos : 0 < h_step := by dsimp only [h_step]; positivity
  have hh_step_le : h_step ≤ Real.pi / 20 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by linarith only [h16MV, hMV_pos]
    dsimp only [h_step]; gcongr; linarith
  have hxL_pos : 0 < x_L := by dsimp only [x_L]; linarith [Real.pi_pos]
  have hxL_lt : x_L < Real.pi / 2 := by dsimp only [x_L]; linarith
  have hxR_gt : Real.pi / 2 < x_R := by dsimp only [x_R]; linarith
  have hxR_lt : x_R < Real.pi := by dsimp only [x_R]; linarith [Real.pi_pos]
  let gL : ℝ → ℝ := fun x ↦ (psi₁Left L (μ n : ℂ) x).re
  let gL' : ℝ → ℝ := fun x ↦
    -(μ n - L.V x) * (psi₂Left L (μ n : ℂ) x).re - L.m * (psi₂Left L (μ n : ℂ) x).re
  let gR : ℝ → ℝ := fun x ↦ (psi₁Right L (μ n : ℂ) x).re
  let gR' : ℝ → ℝ := fun x ↦
    -(μ n - L.V x) * (psi₂Right L (μ n : ℂ) x).re - L.m * (psi₂Right L (μ n : ℂ) x).re
  let φL : ℝ → ℝ := fun x ↦ μ n * x - rho L.V x - L.θ + Real.pi / 2
  let φ' : ℝ → ℝ := fun x ↦ μ n - L.V x
  let δ_half : ℝ := -(-1 : ℝ) ^ n * Real.arcsin (gammaParam L)
  let φR : ℝ → ℝ := fun x ↦ φL x + δ_half
  let R : ℝ := Real.sqrt (nodalT1Star L n ^ 2 + nodalC1Star L n ^ 2)
  obtain ⟨hR_low, hR_pos, _, _⟩ := right_polar_identity L n
  have hR_le_max : R ≤ R_max := nodalR_le L n
  have hμ_ge_R₁L : R₁L ≤ ‖(μ n : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, hμ_abs]
    have : 2 * R₁L ≤ (n : ℝ) := ((le_max_left _ _).trans hnb_L).trans hn_gt.le
    linarith only [this, hμ_half]
  have hμ_ge_R₁R : R₁R ≤ ‖(μ n : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, hμ_abs]
    have : 2 * R₁R ≤ (n : ℝ) := ((le_max_right _ _).trans hnb_L).trans hn_gt.le
    linarith only [this, hμ_half]
  have hhalf_pi_L : (0 : ℝ) < Real.pi / 2 := by positivity
  have hhalf_pi_R : Real.pi / 2 < Real.pi := by linarith only [Real.pi_pos]
  have hφ'_pos : ∀ x ∈ Icc (0 : ℝ) Real.pi, (n : ℝ) / 4 ≤ φ' x ∧ 0 < φ' x := by
    intro x hx
    have hVx := (abs_le.mp (hMV_b x hx)).2
    dsimp only [φ']
    exact ⟨by linarith only [hμ_half, hVx, h4MV], by linarith only [hμ_half, hVx, h4MV, hn_pos]⟩
  have hφL_deriv : ∀ x : ℝ, HasDerivAt φL (φ' x) x := by
    intro x
    have hd1 : HasDerivAt (fun t : ℝ ↦ μ n * t) (μ n) x := by
      simpa using ((hasDerivAt_id x).const_mul (μ n) : HasDerivAt (fun t : ℝ ↦ μ n * t) (μ n * 1) x)
    have hd2 := hd1.sub (hasDerivAt_rho L.hV_cont x)
    convert (hd2.sub_const L.θ).add_const (Real.pi / 2) using 1
  have hφL_mono : StrictMonoOn φL (Icc (0 : ℝ) Real.pi) := by
    intro x hx y hy hxy
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope φL φ' hxy
      (by
        change ContinuousOn (fun t ↦ μ n * t - rho L.V t - L.θ + Real.pi / 2) (Icc x y)
        exact ((((continuous_const.mul continuous_id).sub L.continuous_rho).sub
          continuous_const).add continuous_const).continuousOn)
      (fun z _ ↦ hφL_deriv z)
    have hc_mem : c ∈ Icc (0 : ℝ) Real.pi := ⟨le_trans hx.1 hc.1.le, le_trans hc.2.le hy.2⟩
    have hcp := (hφ'_pos c hc_mem).2
    have hpos_slope : 0 < (φL y - φL x) / (y - x) := by rw [← hc_eq]; exact hcp
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hpos_slope)
  have hφR_mono : StrictMonoOn φR (Icc (0 : ℝ) Real.pi) := by
    intro x hx y hy hxy
    have hlt := hφL_mono hx hy hxy
    dsimp only [φR]; linarith only [hlt]
  have hIccL : Icc (0 : ℝ) (Real.pi / 2) ⊆ Icc (0 : ℝ) Real.pi :=
    Icc_subset_Icc_right (by linarith only [Real.pi_pos])
  have hIccR : Icc (Real.pi / 2) Real.pi ⊆ Icc (0 : ℝ) Real.pi :=
    Icc_subset_Icc_left (by linarith only [Real.pi_pos])
  have hc1 : c_split ≤ 1 := by dsimp only [c_split]; norm_num
  have hB_L1_le : (B_L1 + 1) / μ n ≤ (1 / 4) * ((2 / Real.pi) * η_L) := by
    have h8 : 128 * (B_L1 + 1) / ((2 / Real.pi) * η_L) ≤ (n : ℝ) :=
      ((le_max_right _ _).trans hnb_B1).trans hn_gt.le
    have hpos : 0 < (2 / Real.pi) * η_L := mul_pos (div_pos two_pos Real.pi_pos) hηL_pos
    have hmul : 128 * (B_L1 + 1) ≤ (n : ℝ) * ((2 / Real.pi) * η_L) :=
      (div_le_iff₀ hpos).mp h8
    have hmul2 : B_L1 + 1 ≤ (1 / 4) * ((2 / Real.pi) * η_L) * μ n := by
      calc B_L1 + 1 ≤ ((n : ℝ) * ((2 / Real.pi) * η_L)) / 128 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 128)]
            linarith only [hmul]
        _ = ((2 / Real.pi) * η_L / 64) * ((n : ℝ) / 2) := by ring
        _ ≤ ((2 / Real.pi) * η_L / 64) * μ n :=
            mul_le_mul_of_nonneg_left hμ_half (div_nonneg hpos.le (by norm_num))
        _ ≤ (1 / 4) * ((2 / Real.pi) * η_L) * μ n := by
            have hle : (2 / Real.pi) * η_L / 64 ≤ (1 / 4) * ((2 / Real.pi) * η_L) := by
              linarith only [hpos]
            exact mul_le_mul_of_nonneg_right hle hμ_pos.le
    exact (div_le_iff₀ hμ_pos).mpr hmul2
  have hB_L1_le_half : (B_L1 + 1) / μ n ≤ (1 / 4) * c_split := by
    have h128 : 128 * (B_L1 + 1) / c_split ≤ (n : ℝ) :=
      ((le_max_left _ _).trans hnb_B1).trans hn_gt.le
    have hmul : 128 * (B_L1 + 1) ≤ (n : ℝ) * c_split := (div_le_iff₀ hc_split).mp h128
    have hmul2 : B_L1 + 1 ≤ ((1 / 4) * c_split) * μ n := by
      calc B_L1 + 1 ≤ ((n : ℝ) * c_split) / 128 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 128)]
            linarith only [hmul]
        _ = (c_split / 64) * ((n : ℝ) / 2) := by ring
        _ ≤ (c_split / 64) * μ n :=
            mul_le_mul_of_nonneg_left hμ_half (div_nonneg hc_split.le (by norm_num))
        _ ≤ ((1 / 4) * c_split) * μ n := by
            have hle : c_split / 64 ≤ (1 / 4) * c_split := by linarith only [hc_split]
            exact mul_le_mul_of_nonneg_right hle hμ_pos.le
    exact (div_le_iff₀ hμ_pos).mpr hmul2
  have hB_L1_le1 : (B_L1 + 1) / μ n ≤ 1 := by
    refine le_trans hB_L1_le_half ?_
    dsimp only [c_split]; norm_num
  have hB_R1_le : (B_R1 + 1) / μ n ≤ (R_min / 4) * ((2 / Real.pi) * η_R) := by
    have h8 : 128 * (B_R1 + 1) / (R_min * ((2 / Real.pi) * η_R)) ≤ (n : ℝ) :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans hnb_B21)).trans hn_gt.le
    have hpiη : 0 < (2 / Real.pi) * η_R := mul_pos (div_pos two_pos Real.pi_pos) hηR_pos
    have hpos : 0 < R_min * ((2 / Real.pi) * η_R) := mul_pos hR_min hpiη
    have hmul : 128 * (B_R1 + 1) ≤ (n : ℝ) * (R_min * ((2 / Real.pi) * η_R)) :=
      (div_le_iff₀ hpos).mp h8
    have hmul2 : B_R1 + 1 ≤ (R_min / 4) * ((2 / Real.pi) * η_R) * μ n := by
      calc B_R1 + 1 ≤ ((n : ℝ) * (R_min * ((2 / Real.pi) * η_R))) / 128 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 128)]
            linarith only [hmul]
        _ = (R_min * ((2 / Real.pi) * η_R) / 64) * ((n : ℝ) / 2) := by ring
        _ ≤ (R_min * ((2 / Real.pi) * η_R) / 64) * μ n :=
            mul_le_mul_of_nonneg_left hμ_half (div_nonneg hpos.le (by norm_num))
        _ ≤ (R_min / 4) * ((2 / Real.pi) * η_R) * μ n := by
            have hle : R_min * ((2 / Real.pi) * η_R) / 64 ≤
                (R_min / 4) * ((2 / Real.pi) * η_R) := by
              have h1 : (1 / 64 : ℝ) * (R_min * ((2 / Real.pi) * η_R)) ≤
                  (1 / 4 : ℝ) * (R_min * ((2 / Real.pi) * η_R)) :=
                mul_le_mul_of_nonneg_right (by norm_num) hpos.le
              linarith only [h1]
            exact mul_le_mul_of_nonneg_right hle hμ_pos.le
    exact (div_le_iff₀ hμ_pos).mpr hmul2
  have hB_R1_le_half : (B_R1 + 1) / μ n ≤ (R_min / 4) * c_split := by
    have h128 : 128 * (B_R1 + 1) / (R_min * c_split) ≤ (n : ℝ) :=
      ((le_max_left _ _).trans hnb_B21).trans hn_gt.le
    have hpos : 0 < R_min * c_split := mul_pos hR_min hc_split
    have hmul : 128 * (B_R1 + 1) ≤ (n : ℝ) * (R_min * c_split) := (div_le_iff₀ hpos).mp h128
    have hmul2 : B_R1 + 1 ≤ ((R_min / 4) * c_split) * μ n := by
      calc B_R1 + 1 ≤ ((n : ℝ) * (R_min * c_split)) / 128 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 128)]
            linarith only [hmul]
        _ = (R_min * c_split / 64) * ((n : ℝ) / 2) := by ring
        _ ≤ (R_min * c_split / 64) * μ n :=
            mul_le_mul_of_nonneg_left hμ_half (div_nonneg hpos.le (by norm_num))
        _ ≤ ((R_min / 4) * c_split) * μ n := by
            have hle : R_min * c_split / 64 ≤ (R_min / 4) * c_split := by
              have h1 : (1 / 64 : ℝ) * (R_min * c_split) ≤ (1 / 4 : ℝ) * (R_min * c_split) :=
                mul_le_mul_of_nonneg_right (by norm_num) hpos.le
              linarith only [h1]
            exact mul_le_mul_of_nonneg_right hle hμ_pos.le
    exact (div_le_iff₀ hμ_pos).mpr hmul2
  have hB_R1_leR : (B_R1 + 1) / μ n ≤ R := by
    refine le_trans hB_R1_le_half ?_
    calc (R_min / 4) * c_split ≤ (R_min / 4) * 1 :=
          mul_le_mul_of_nonneg_left hc1 (div_nonneg hR_min.le (by norm_num))
      _ ≤ R_min := by linarith only [hR_min]
      _ ≤ R := hR_low
  obtain ⟨hgL_approx_raw, hgL'_approx_raw⟩ := left_branch_c1_approx L n hMV_pos hMV_b hμ_pos hμ_half
    hμ_le_32n h4MV hc_split hc1 rfl hB_L1_le1
    (by
      have h128 : 128 * (B_L1 + 1) / c_split ≤ (n : ℝ) :=
        ((le_max_left _ _).trans hnb_B1).trans hn_gt.le
      have hpos : 0 < (B_L1 + 1) / c_split := div_pos (by positivity) hc_split
      have hmul : 64 * ((B_L1 + 1) / c_split) ≤ 128 * ((B_L1 + 1) / c_split) := by
        linarith only [hpos]
      have h1 : 64 * (B_L1 + 1) / c_split ≤ (n : ℝ) := by
        calc 64 * (B_L1 + 1) / c_split = 64 * ((B_L1 + 1) / c_split) := by ring
          _ ≤ 128 * ((B_L1 + 1) / c_split) := hmul
          _ = 128 * (B_L1 + 1) / c_split := by ring
          _ ≤ (n : ℝ) := h128
      simpa only [B_L1] using h1)
    (((le_max_left _ _).trans hnb_B22).trans hn_gt.le)
    (fun x hx ↦ hthm1L (μ n : ℂ) hμ_ge_R₁L x hx)
  have hgL_approx : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2),
      |gL x - 1 * Real.sin (φL x)| ≤ (B_L1 + 1) / μ n := fun x hx ↦ hgL_approx_raw x hx
  have hgL'_approx : ∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2),
      |gL' x - φ' x * 1 * Real.cos (φL x)| < φ' x * 1 / 2 := fun x hx ↦ hgL'_approx_raw x hx
  have hgR_approx : ∀ x ∈ Icc (Real.pi / 2) Real.pi,
      |gR x - R * Real.sin (φR x)| ≤ (B_R1 + 1) / μ n :=
    right_branch_c0_approx L n hn_pos hμ_pos hμ_le_2n hC_eig hμ_diff0 rfl rfl
      (fun x hx ↦ (hthm1R (μ n : ℂ) hμ_ge_R₁R x hx).1)
  have hgR'_approx : ∀ x ∈ Ioo (Real.pi / 2) Real.pi,
      |gR' x - φ' x * R * Real.cos (φR x)| < φ' x * R / 2 :=
    right_branch_c1_approx L n hMV_pos hMV_b hμ_pos hμ_half hμ_le_32n h4MV hC_eig hμ_diff0
      hR_min rfl hR_max rfl rfl hB_R1_leR
      (by
        have h128 : 128 * (B_R1 + 1) / R_min ≤ (n : ℝ) :=
          ((le_max_left _ _).trans ((le_max_right _ _).trans hnb_B21)).trans hn_gt.le
        simpa only [B_R1] using h128)
      (((le_max_left _ _).trans ((le_max_right _ _).trans hnb_B22)).trans hn_gt.le)
      (fun x hx ↦ (hthm1R (μ n : ℂ) hμ_ge_R₁R x hx).2)
  have hΔμ_pi_b : |(μ n - unperturbedEigenvalue L n) * Real.pi| ≤
      min (c_θ / 4) (min c_split (Real.pi / 4)) := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have hle1 : |μ n - unperturbedEigenvalue L n| ≤ ε_μ1 := hμ_diff1
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hb1 : |μ n - unperturbedEigenvalue L n| * Real.pi ≤ c_θ / 4 := by
      have h1 : |μ n - unperturbedEigenvalue L n| ≤ c_θ / (4 * Real.pi) :=
        le_trans hle1 (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 Real.pi_pos.le
      have h3 : c_θ / (4 * Real.pi) * Real.pi = c_θ / 4 := by
        rw [← div_div, div_mul_cancel₀ _ hpi_ne]
      exact h2.trans_eq h3
    have hb2 : |μ n - unperturbedEigenvalue L n| * Real.pi ≤ c_split := by
      have h1 : |μ n - unperturbedEigenvalue L n| ≤ c_split / Real.pi :=
        le_trans hle1 (le_trans (min_le_right _ _) (min_le_left _ _))
      have h2 := mul_le_mul_of_nonneg_right h1 Real.pi_pos.le
      exact h2.trans_eq (div_mul_cancel₀ _ hpi_ne)
    have hb4 : |μ n - unperturbedEigenvalue L n| * Real.pi ≤ Real.pi / 4 := by
      have h1 : |μ n - unperturbedEigenvalue L n| ≤ 1 / 4 :=
        le_trans hle1 (le_trans (min_le_right _ _) (min_le_right _ _))
      have h2 := mul_le_mul_of_nonneg_right h1 Real.pi_pos.le
      exact h2.trans_eq (one_div_mul_eq_div 4 Real.pi)
    exact le_min hb1 (le_min hb2 hb4)
  have hφL0 : φL 0 = Real.pi / 2 - L.θ := by
    dsimp only [φL]; rw [mul_zero, rho_zero, sub_zero, zero_sub]; ring
  have hφR_pi : φR Real.pi =
      (n : ℝ) * Real.pi + (Real.pi / 2 - L.β) + (μ n - unperturbedEigenvalue L n) * Real.pi := by
    dsimp only [φR, φL, δ_half]
    have hpow : (-1 : ℝ) ^ (n : ℤ) = (-1 : ℝ) ^ n := zpow_natCast _ _
    rw [unperturbedEigenvalue_def, hpow, L.rho_pi]
    have hnz : ((n : ℤ) : ℝ) = (n : ℝ) := Int.cast_natCast n
    rw [hnz]
    field_simp [Real.pi_ne_zero]; ring
  have hsin_φL0 : min c_θ c_split ≤ |Real.sin (φL 0)| := by
    rw [hφL0, Real.sin_pi_div_two_sub]
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hsin_φR_pi : c_Rmid ≤ |Real.sin (φR Real.pi)| := by
    refine le_trans (min_le_left _ _) ?_
    have hφR_pi' : φR Real.pi =
        (Real.pi / 2 - L.β + (μ n - unperturbedEigenvalue L n) * Real.pi) + (n : ℝ) * Real.pi := by
      linarith only [hφR_pi]
    rw [hφR_pi', Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h1 := Real.abs_sin_sub_sin_le ((Real.pi / 2 - L.β) +
        (μ n - unperturbedEigenvalue L n) * Real.pi) (Real.pi / 2 - L.β)
    have h2 : |Real.sin (Real.pi / 2 - L.β)| = |Real.cos L.β| := by rw [Real.sin_pi_div_two_sub]
    have h3 : c_θ ≤ |Real.cos L.β| := min_le_right _ _
    have h4 : |(μ n - unperturbedEigenvalue L n) * Real.pi| ≤ c_θ / 4 :=
      le_trans hΔμ_pi_b (min_le_left _ _)
    have h5 : |Real.sin (Real.pi / 2 - L.β)| -
        |Real.sin (Real.pi / 2 - L.β + (μ n - unperturbedEigenvalue L n) * Real.pi)| ≤
        |(μ n - unperturbedEigenvalue L n) * Real.pi| := by
      have := abs_sub_abs_le_abs_sub (Real.sin (Real.pi / 2 - L.β))
        (Real.sin ((Real.pi / 2 - L.β) + (μ n - unperturbedEigenvalue L n) * Real.pi))
      rw [abs_sub_comm, add_sub_cancel_left] at h1
      exact le_trans this h1
    linarith only [hc_θ, h2, h3, h4, h5]
  have hδL : (B_L1 + 1) / μ n < 1 * ((2 / Real.pi) * η_L) := by
    have hpos : 0 < (2 / Real.pi) * η_L := mul_pos (div_pos two_pos Real.pi_pos) hηL_pos
    linarith only [hB_L1_le, hpos]
  have hδR : (B_R1 + 1) / μ n < R * ((2 / Real.pi) * η_R) := by
    have hpos : 0 < R_min * ((2 / Real.pi) * η_R) :=
      mul_pos hR_min (mul_pos (div_pos two_pos Real.pi_pos) hηR_pos)
    have hpiη : 0 ≤ (2 / Real.pi) * η_R :=
      mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) hηR_pos.le
    have hle : R_min * ((2 / Real.pi) * η_R) ≤ R * ((2 / Real.pi) * η_R) :=
      mul_le_mul_of_nonneg_right hR_low hpiη
    linarith only [hB_R1_le, hpos, hle]
  have hΔμ_β : |(μ n - unperturbedEigenvalue L n) * Real.pi| ≤ c_θ / 4 :=
    le_trans hΔμ_pi_b (min_le_left _ _)
  have hgapL_lo_hi : Real.pi / 32 ≤ φL (Real.pi / 2) - φL x_L ∧
      φL (Real.pi / 2) - φL x_L ≤ 3 * Real.pi / 16 := by
    have hid : φL (Real.pi / 2) - φL x_L =
        μ n * h_step - ∫ t in x_L..(Real.pi / 2), L.V t := by
      have hid0 : φL (Real.pi / 2) - φL x_L =
          μ n * (Real.pi / 2 - x_L) - (rho L.V (Real.pi / 2) - rho L.V x_L) := by
        dsimp only [φL]; ring
      have hsub_x : Real.pi / 2 - x_L = h_step := by dsimp only [x_L]; ring
      have hρ_sub : rho L.V (Real.pi / 2) - rho L.V x_L = ∫ t in x_L..(Real.pi / 2), L.V t := by
        dsimp only [rho]
        have h1 := L.hV_cont.intervalIntegrable (μ := volume) 0 x_L
        have h2 := L.hV_cont.intervalIntegrable (μ := volume) x_L (Real.pi / 2)
        linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
      rw [hid0, hsub_x, hρ_sub]
    have hρ_b : |∫ t in x_L..(Real.pi / 2), L.V t| ≤ MV * h_step := by
      rw [← Real.norm_eq_abs]
      have h1 : ‖∫ t in x_L..(Real.pi / 2), L.V t‖ ≤ MV * |Real.pi / 2 - x_L| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rw [uIoc_of_le hxL_lt.le] at ht
        exact hMV_b t ⟨le_trans hxL_pos.le ht.1.le, le_trans ht.2 hhalf_pi_R.le⟩
      have hsub_x : |Real.pi / 2 - x_L| = h_step := by
        rw [show Real.pi / 2 - x_L = h_step by dsimp only [x_L]; ring, abs_of_pos hh_step_pos]
      rwa [hsub_x] at h1
    have hMV16 : MV * h_step ≤ Real.pi / 160 := by
      have hMV16' : 16 * MV ≤ (n : ℝ) := by linarith only [h16MV]
      dsimp only [h_step]
      calc MV * (Real.pi / (10 * (n : ℝ))) = (16 * MV) * Real.pi / (160 * (n : ℝ)) := by ring
        _ ≤ (n : ℝ) * Real.pi / (160 * (n : ℝ)) := by gcongr
        _ = Real.pi / 160 := by field_simp [hn_pos.ne']
    have hμ_lo : Real.pi / 20 ≤ μ n * h_step := by
      have h1 : ((n : ℝ) / 2) * (Real.pi / (10 * (n : ℝ))) = Real.pi / 20 := by
        field_simp [hn_pos.ne']; ring
      have h2 := mul_le_mul_of_nonneg_right hμ_half hh_step_pos.le
      dsimp only [h_step] at h2 ⊢; linarith only [h1, h2]
    have hμ_hi : μ n * h_step ≤ 9 * Real.pi / 80 := by
      have h1 : (9 * (n : ℝ) / 8) * (Real.pi / (10 * (n : ℝ))) = 9 * Real.pi / 80 := by
        field_simp [hn_pos.ne']; ring
      have h2 := mul_le_mul_of_nonneg_right hμ_le_98n hh_step_pos.le
      dsimp only [h_step] at h2 ⊢; linarith only [h1, h2]
    constructor <;> linarith [(abs_le.mp hρ_b).1, (abs_le.mp hρ_b).2, Real.pi_pos]
  have hgapR_lo_hi : Real.pi / 32 ≤ φR x_R - φR (Real.pi / 2) ∧
      φR x_R - φR (Real.pi / 2) ≤ 3 * Real.pi / 16 := by
    have hid : φR x_R - φR (Real.pi / 2) =
        μ n * h_step - ∫ t in (Real.pi / 2)..x_R, L.V t := by
      have hid0 : φR x_R - φR (Real.pi / 2) =
          μ n * (x_R - Real.pi / 2) - (rho L.V x_R - rho L.V (Real.pi / 2)) := by
        dsimp only [φR, φL]; ring
      have hsub_x : x_R - Real.pi / 2 = h_step := by dsimp only [x_R]; ring
      have hρ_sub : rho L.V x_R - rho L.V (Real.pi / 2) = ∫ t in (Real.pi / 2)..x_R, L.V t := by
        dsimp only [rho]
        have h1 := L.hV_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2)
        have h2 := L.hV_cont.intervalIntegrable (μ := volume) (Real.pi / 2) x_R
        linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
      rw [hid0, hsub_x, hρ_sub]
    have hρ_b : |∫ t in (Real.pi / 2)..x_R, L.V t| ≤ MV * h_step := by
      rw [← Real.norm_eq_abs]
      have h1 : ‖∫ t in (Real.pi / 2)..x_R, L.V t‖ ≤ MV * |x_R - Real.pi / 2| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rw [uIoc_of_le hxR_gt.le] at ht
        exact hMV_b t ⟨le_trans hhalf_pi_L.le ht.1.le, le_trans ht.2 hxR_lt.le⟩
      have hsub_x : |x_R - Real.pi / 2| = h_step := by
        rw [show x_R - Real.pi / 2 = h_step by dsimp only [x_R]; ring, abs_of_pos hh_step_pos]
      rwa [hsub_x] at h1
    have hMV16 : MV * h_step ≤ Real.pi / 160 := by
      have hMV16' : 16 * MV ≤ (n : ℝ) := by linarith only [h16MV]
      dsimp only [h_step]
      calc MV * (Real.pi / (10 * (n : ℝ))) = (16 * MV) * Real.pi / (160 * (n : ℝ)) := by ring
        _ ≤ (n : ℝ) * Real.pi / (160 * (n : ℝ)) := by gcongr
        _ = Real.pi / 160 := by field_simp [hn_pos.ne']
    have hμ_lo : Real.pi / 20 ≤ μ n * h_step := by
      have h1 : ((n : ℝ) / 2) * (Real.pi / (10 * (n : ℝ))) = Real.pi / 20 := by
        field_simp [hn_pos.ne']; ring
      have h2 := mul_le_mul_of_nonneg_right hμ_half hh_step_pos.le
      dsimp only [h_step] at h2 ⊢; linarith only [h1, h2]
    have hμ_hi : μ n * h_step ≤ 9 * Real.pi / 80 := by
      have h1 : (9 * (n : ℝ) / 8) * (Real.pi / (10 * (n : ℝ))) = 9 * Real.pi / 80 := by
        field_simp [hn_pos.ne']; ring
      have h2 := mul_le_mul_of_nonneg_right hμ_le_98n hh_step_pos.le
      dsimp only [h_step] at h2 ⊢; linarith only [h1, h2]
    constructor <;> linarith [(abs_le.mp hρ_b).1, (abs_le.mp hρ_b).2, Real.pi_pos]
  have hmidL_far : c_split ≤ |Real.sin (φL (Real.pi / 2))| →
      gL (Real.pi / 2) ≠ 0 ∧ 0 < gL (Real.pi / 2) * Real.sin (φL (Real.pi / 2)) := by
    intro hsinL
    have hsin_low : 2 * ((B_L1 + 1) / μ n) < |Real.sin (φL (Real.pi / 2))| := by
      have hc0 : 0 < c_split := hc_split
      linarith only [hB_L1_le_half, hsinL, hc0]
    have h1 := hgL_approx (Real.pi / 2) (right_mem_Icc.mpr hhalf_pi_L.le)
    rw [one_mul] at h1
    have hBL_nn : 0 ≤ (B_L1 + 1) / μ n := div_nonneg (by positivity) hμ_pos.le
    have hsin_ne : Real.sin (φL (Real.pi / 2)) ≠ 0 := by
      intro hs; rw [hs, abs_zero] at hsin_low; linarith only [hsin_low, hBL_nn]
    rcases lt_or_gt_of_ne hsin_ne with hneg | hpos
    · have hgL_neg : gL (Real.pi / 2) < 0 := by
        linarith only [(abs_le.mp h1).2, abs_of_neg hneg, hsin_low, hBL_nn]
      exact ⟨hgL_neg.ne, mul_pos_of_neg_of_neg hgL_neg hneg⟩
    · have hgL_pos : 0 < gL (Real.pi / 2) := by
        linarith only [(abs_le.mp h1).1, abs_of_pos hpos, hsin_low, hBL_nn]
      exact ⟨hgL_pos.ne', mul_pos hgL_pos hpos⟩
  have hmidR_far : c_Rmid ≤ |Real.sin (φR (Real.pi / 2))| →
      gR (Real.pi / 2) ≠ 0 ∧ 0 < gR (Real.pi / 2) * (R * Real.sin (φR (Real.pi / 2))) := by
    intro hsinR
    have hsin_low : 2 * ((B_R1 + 1) / μ n) < R * |Real.sin (φR (Real.pi / 2))| := by
      have hsin_η : (2 / Real.pi) * η_R ≤ |Real.sin (φR (Real.pi / 2))| := by
        refine abs_sin_ge_of_dist_int_pi hηR_pos.le
          (by linarith only [min_le_right c_Rmid (Real.pi / 4), Real.pi_pos]) fun j ↦ ?_
        have heq : φR (Real.pi / 2) =
            (φR (Real.pi / 2) - (j : ℝ) * Real.pi) + (j : ℝ) * Real.pi := by ring
        have hs : |Real.sin (φR (Real.pi / 2))| ≤ |φR (Real.pi / 2) - (j : ℝ) * Real.pi| := by
          conv_lhs => rw [heq, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one,
            one_zpow, one_mul]
          exact Real.abs_sin_le_abs
        exact le_trans (le_trans (min_le_left _ _) hsinR) hs
      have hRmul : R_min * ((2 / Real.pi) * η_R) ≤ R * |Real.sin (φR (Real.pi / 2))| :=
        mul_le_mul hR_low hsin_η (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) hηR_pos.le)
          hR_pos.le
      have hpos : 0 < R_min * ((2 / Real.pi) * η_R) :=
        mul_pos hR_min (mul_pos (div_pos two_pos Real.pi_pos) hηR_pos)
      linarith only [hB_R1_le, hRmul, hpos]
    have h1 := hgR_approx (Real.pi / 2) (left_mem_Icc.mpr hhalf_pi_R.le)
    have hBR_nn : 0 ≤ (B_R1 + 1) / μ n := div_nonneg (by positivity) hμ_pos.le
    have hsin_ne : Real.sin (φR (Real.pi / 2)) ≠ 0 := by
      intro hs; rw [hs, abs_zero, mul_zero] at hsin_low; linarith only [hsin_low, hBR_nn]
    rcases lt_or_gt_of_ne hsin_ne with hneg | hpos
    · have hab : R * |Real.sin (φR (Real.pi / 2))| = -(R * Real.sin (φR (Real.pi / 2))) := by
        rw [abs_of_neg hneg]; ring
      have hgR_neg : gR (Real.pi / 2) < 0 := by
        linarith only [(abs_le.mp h1).2, hsin_low, hab, hBR_nn]
      exact ⟨hgR_neg.ne, mul_pos_of_neg_of_neg hgR_neg (mul_neg_of_pos_of_neg hR_pos hneg)⟩
    · have hab : R * |Real.sin (φR (Real.pi / 2))| = R * Real.sin (φR (Real.pi / 2)) := by
        rw [abs_of_pos hpos]
      have hgR_pos : 0 < gR (Real.pi / 2) := by
        linarith only [(abs_le.mp h1).1, hsin_low, hab, hBR_nn]
      exact ⟨hgR_pos.ne', mul_pos hgR_pos (mul_pos hR_pos hpos)⟩
  have hmidL_near : |Real.sin (φL (Real.pi / 2))| < c_split →
      ∃ k_L : ℤ,
        |φL (Real.pi / 2) - (k_L : ℝ) * Real.pi| < Real.pi / 48 ∧
        φL x_L ≤ (k_L : ℝ) * Real.pi - Real.pi / 96 ∧
        c_split ≤ |Real.sin (φL x_L)| ∧
        (-1 : ℝ) ^ k_L * gL x_L < 0 ∧
        (∀ x ∈ Ioo x_L (Real.pi / 2), 0 < (-1 : ℝ) ^ k_L * gL' x) ∧
        (∀ x ∈ Icc x_L (Real.pi / 2), |φL x - (k_L : ℝ) * Real.pi| ≤ Real.pi / 4) :=
    fun hlt_c ↦ mid_left_near_data rfl hxL_pos hxL_lt (hφL_mono.mono hIccL)
      (fun x hx ↦ (hφ'_pos x (hIccL hx)).2) hgL_approx hgL'_approx hB_L1_le_half
      hgapL_lo_hi.1 hgapL_lo_hi.2 hlt_c
  have hmidR_near : |Real.sin (φR (Real.pi / 2))| < c_Rmid →
      ∃ k_R : ℤ,
        |φR (Real.pi / 2) - (k_R : ℝ) * Real.pi| < Real.pi / 48 ∧
        (k_R : ℝ) * Real.pi + Real.pi / 96 ≤ φR x_R ∧
        c_Rmid ≤ |Real.sin (φR x_R)| ∧
        0 < (-1 : ℝ) ^ k_R * gR x_R ∧
        (∀ x ∈ Ioo (Real.pi / 2) x_R, 0 < (-1 : ℝ) ^ k_R * gR' x) ∧
        (∀ x ∈ Icc (Real.pi / 2) x_R, |φR x - (k_R : ℝ) * Real.pi| ≤ Real.pi / 4) :=
    fun hlt_c ↦ mid_right_near_data rfl (min_le_right _ _) hc_split hR_min hR_low hR_pos
      hxR_gt hxR_lt (hφR_mono.mono hIccR) (fun x hx ↦ (hφ'_pos x (hIccR hx)).2)
      hgR_approx hgR'_approx hB_R1_le_half hgapR_lo_hi.1 hgapR_lo_hi.2 hlt_c
  exact ⟨hμ_pos, hμ_half, h16MV, hxL_pos, hxL_lt, hxR_gt, hxR_lt, hR_pos, hB_R1_leR, hΔμ_β,
    hφL_mono.mono hIccL, hφR_mono.mono hIccR,
    fun x hx ↦ (hφ'_pos x (hIccL hx)).2, fun x hx ↦ (hφ'_pos x (hIccR hx)).2,
    hgL_approx, hgL'_approx, hgR_approx, hgR'_approx,
    hsin_φL0, hsin_φR_pi, hδL, hδR,
    hgapL_lo_hi.1, hgapL_lo_hi.2, hgapR_lo_hi.1, hgapR_lo_hi.2,
    hmidL_far, hmidR_far, hmidL_near, hmidR_near⟩

end

end Papers.arxiv_2503_01403
