module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuli Chen, Junyong Eom, Gen Nakamura, Goro
   Nishimura, "Direct inversion scheme of time-domain fluorescence diffuse optical tomography by
   asymptotic analysis of peak time", arXiv:2502.01037, https://arxiv.org/abs/2502.01037.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01037.LargeLifetimeInvAsymp

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples to the Paper Large-Lifetime Distance Inversion Formula

This module formalizes exact counterexamples in Lean with standard axioms showing that the paper's
large-lifetime distance inversion formula `\eqref{lambda_expan2}` (`largeLifetimeInvDistPaper`,
Sections 1 and 4 of `arXiv:2502.01037`, CC BY 4.0) fails to achieve `O(t^{-1/2})` error both when
`\alpha_\lambda \to \infty` and when `\alpha_\lambda` is bounded away from `0` and `\infty`.

## Main declarations

- `Papers.«arxiv-2502.01037».largeLifetimeInvDistPaper_counterexample_unbounded_alpha`:
  counterexample with `v = D = k = \beta = 1` and `x_{c3} = \ell = \lambda \to \infty`
  (`\alpha_\lambda, \tilde\alpha_t \to \infty`), where
  `|\lambda - \lambda_{\mathrm{paper}}(t)| \gtrsim \tilde\alpha_t^2 / 4 \to \infty`.
- `Papers.«arxiv-2502.01037».largeLifetimeInvDistPaper_counterexample_bounded_alpha`:
  counterexample with `v = D = k = \beta = 1`, `x_{c3} = \lambda`, and
  `\ell = 4 \sqrt{\pi} \lambda^{1/2}` (`\alpha_\lambda \in [4/5, 6/5]`,
  `\tilde\alpha_t \in [1/2, 6/5]`), where
  `|\lambda - \lambda_{\mathrm{paper}}(t)| > 1 / 8 > C t^{-1/2}`.

## Source correspondence & errata (`arXiv.tex`)

- Section 1 (`\eqref{expanforlambda}`, lines 216–233) & Section 4 (`\eqref{lambda_expan2}`,
  `\eqref{lambdaexpansion}`, lines 764–805):
  `largeLifetimeInvDistPaper_counterexample_unbounded_alpha` and
  `largeLifetimeInvDistPaper_counterexample_bounded_alpha`.
- Erratum: by `largeLifetimeInvDistSharp_asymp`, `largeLifetimeInvDistPaper k ℓ t` differs from
  `largeLifetimeInvDistSharp k ℓ t cR` by
  `(k - \ell^{-1})^{-1/2} (\tilde\alpha_t^2 / 2 - (c_R / 2 - 1 / 4))`. For `k = 1`,
  `x_{c3} = \lambda` gives `c_R / 2 - 1 / 4 \in (1, 3 / 2]`, so `\eqref{lambda_expan2}` diverges
  like `\tilde\alpha_t^2 / 2` when `\ell = \lambda` and retains an `O(1)` gap `> 1 - \log 2 > 3/10`
  when `\ell = 4 \sqrt{\pi} \lambda^{1/2}`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2502_01037

private lemma rpow_half_sq_ce {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx]; norm_num

private lemma rpow_neg_half_sq_ce {x : ℝ} (hx : 0 < x) :
    (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
  rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx.le]; norm_num [Real.rpow_neg_one]

private lemma rpow_neg_three_quarters_le_two_ce {x : ℝ} (hx : 1 / 2 ≤ x) :
    x ^ (-(3 / 4 : ℝ)) ≤ 2 := by
  have h1 : x ^ (-(3 / 4 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by norm_num)
  have h2 : ((1 / 2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 ≤ 2 ^ 4 := by
    rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hsq : ((1 / 2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (((1 / 2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2)]
  nlinarith

private lemma inv_half_rpow_neg_half_lt_two :
    ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 2 := by
  have hsq : ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 2 := by
    rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  nlinarith only [hsq, hnn]

private lemma cR_mem_Ioc_of_lam_lt_t0 {lam t₀ : ℝ} (hlam : 0 < lam) (ht₀ : lam < t₀) :
    let cR := 3 / 2 + 2 * 1 * 1 * 1 * t₀ / (lam + 1 * 1 * 1 * t₀)
    (5 / 2 : ℝ) < cR ∧ cR ≤ 7 / 2 := by
  intro cR
  have hden : 0 < lam + 1 * 1 * 1 * t₀ := by linarith
  have hgt : 5 / 2 < cR := by
    dsimp [cR]
    have hfrac : 1 / 2 < t₀ / (lam + t₀) := by rw [lt_div_iff₀ (by linarith)]; linarith
    have hrew : 2 * 1 * 1 * 1 * t₀ / (lam + 1 * 1 * 1 * t₀) = 2 * (t₀ / (lam + t₀)) := by ring
    linarith
  have hle : cR ≤ 7 / 2 := by
    dsimp [cR]
    have hfrac : t₀ / (lam + t₀) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hrew : 2 * 1 * 1 * 1 * t₀ / (lam + 1 * 1 * 1 * t₀) = 2 * (t₀ / (lam + t₀)) := by ring
    linarith
  exact ⟨hgt, hle⟩

private lemma paper_sub_sharp_eq (k ℓ t cR : ℝ) :
    largeLifetimeInvDistPaper k ℓ t - largeLifetimeInvDistSharp k ℓ t cR =
      (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) *
        ((largeLifetimeAlphaTilde k ℓ t) ^ 2 / 2 - (cR / 2 - 1 / 4)) := by
  rw [largeLifetimeInvDistPaper_apply, largeLifetimeInvDistSharp_apply]; ring

/-- Counterexample showing that `\eqref{lambda_expan2}` fails to achieve `O(t^{-1/2})` error when
`\alpha_\lambda \to \infty`: taking `v = D = k = \beta = 1` and `x_{c3} = \ell = \lambda \to \infty`
gives `\tilde\alpha_t^2 \ge \frac{1}{4}\log \lambda - \frac{1}{2}\log 4 \to \infty`, while
`|\lambda - \lambda_{\mathrm{paper}}(t)| \gtrsim \tilde\alpha_t^2 / 4 > C t^{-1/2}`. -/
theorem largeLifetimeInvDistPaper_counterexample_unbounded_alpha :
    ∀ C Λ₀ : ℝ, ∃ lam : ℝ, 0 < lam ∧ Λ₀ ≤ lam ∧ LargeLifetimeCondition 1 lam lam ∧
      let t := largeLifetimeApproxPeakTime 1 1 1 1 lam lam lam
      0 < t ∧ Real.sqrt Real.pi * (1 - lam⁻¹) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) < lam ∧
        C * t ^ (-(1 / 2 : ℝ)) < |lam - largeLifetimeInvDistPaper 1 lam t| := by
  intro C Λ₀
  obtain ⟨Cₛ, Λₛ, hCₛ, hΛₛ, hasymp⟩ :=
    largeLifetimeInvDistSharp_asymp (k₀ := 1 / 2) (k₁ := 1) (α₀ := 1)
      (by norm_num) (by norm_num) (by norm_num)
  let K : ℝ := 2 * Cₛ + max C 0 + 1
  have hK : 0 < K := by positivity
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp (Filter.tendsto_atTop.mp Real.tendsto_log_atTop
    (2 * (12 + Real.log 4)))
  let lam : ℝ := max (max (max Λ₀ Λₛ) (max 100 L₁)) ((128 * K ^ 2) ^ 2 + 1)
  have hlam100 : 100 ≤ lam :=
    le_trans (le_max_left 100 L₁) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hlam_Λ₀ : Λ₀ ≤ lam :=
    le_trans (le_max_left Λ₀ Λₛ) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hlam_Λₛ : Λₛ ≤ lam :=
    le_trans (le_max_right Λ₀ Λₛ) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hlam_L₁ : L₁ ≤ lam :=
    le_trans (le_max_right 100 L₁) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hlam_K : (128 * K ^ 2) ^ 2 < lam := by
    have h1 := le_max_right (max (max Λ₀ Λₛ) (max 100 L₁)) ((128 * K ^ 2) ^ 2 + 1)
    dsimp [lam]; linarith
  have hlam_pos : 0 < lam := by linarith
  have hlam_bd :
      max (2 * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) (4 * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) / 1 ^ 2) ≤
        lam := by
    have h2 : 2 * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 4 := by
      linarith [inv_half_rpow_neg_half_lt_two]
    have h4 : 4 * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) / 1 ^ 2 ≤ 8 := by
      linarith [inv_half_rpow_neg_half_lt_two]
    exact max_le (by linarith) (by linarith)
  set κ : ℝ := 1 - lam⁻¹
  have hκ_ge : (1 / 2 : ℝ) ≤ κ := by
    have : lam⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hlam100
    dsimp [κ]; linarith
  have hκ_pos : 0 < κ := by linarith
  have hκ_le1 : κ ≤ 1 := by dsimp [κ]; linarith [inv_nonneg.mpr hlam_pos.le]
  have hκ_lt1 : κ < 1 := by dsimp [κ]; linarith [inv_pos.mpr hlam_pos]
  have hκ_rpow_le : κ ^ (-(3 / 4 : ℝ)) ≤ 2 := rpow_neg_three_quarters_le_two_ce hκ_ge
  have hpi_lt4 : Real.sqrt Real.pi < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
  have hlam_neg12 : lam ^ (-(1 / 2 : ℝ)) ≤ 1 / 10 := by
    have h1 : lam ^ (-(1 / 2 : ℝ)) ≤ (100 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hlam100 (by norm_num)
    have h2 : ((100 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 / 10 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast ((100 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
    have h100_nn : 0 ≤ (100 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 100) (-(1 / 2 : ℝ))
    nlinarith only [h1, h2, h100_nn]
  have hq_eq : Real.sqrt Real.pi * lam⁻¹ * κ ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) =
      Real.sqrt Real.pi * κ ^ (-(3 / 4 : ℝ)) * lam ^ (-(1 / 2 : ℝ)) := by
    have hlam_pow : lam⁻¹ * lam ^ (1 / 2 : ℝ) = lam ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hlam_pos]; norm_num
    calc Real.sqrt Real.pi * lam⁻¹ * κ ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ)
        = Real.sqrt Real.pi * κ ^ (-(3 / 4 : ℝ)) * (lam⁻¹ * lam ^ (1 / 2 : ℝ)) := by ring
      _ = Real.sqrt Real.pi * κ ^ (-(3 / 4 : ℝ)) * lam ^ (-(1 / 2 : ℝ)) := by rw [hlam_pow]
  have hprod_lt4 : Real.sqrt Real.pi * κ ^ (-(3 / 4 : ℝ)) < 4 := by
    nlinarith only [hpi_lt4, hκ_rpow_le, Real.sqrt_nonneg Real.pi,
      Real.rpow_nonneg hκ_pos.le (-(3 / 4 : ℝ))]
  have hq_lt : Real.sqrt Real.pi * κ ^ (-(3 / 4 : ℝ)) * lam ^ (-(1 / 2 : ℝ)) <
      4 * lam ^ (-(1 / 2 : ℝ)) := mul_lt_mul_of_pos_right hprod_lt4 (by positivity)
  have hcond : LargeLifetimeCondition 1 lam lam := by
    rw [largeLifetimeCondition_iff]
    refine ⟨by norm_num; linarith only [hlam100], ?_⟩
    have h1 : Real.sqrt Real.pi * κ ^ (-(3 / 4 : ℝ)) * lam ^ (-(1 / 2 : ℝ)) ≤ 4 * (1 / 10 : ℝ) := by
      have hnn : 0 ≤ lam ^ (-(1 / 2 : ℝ)) := by positivity
      nlinarith only [hlam_neg12, hq_lt, hnn]
    have h2 : (Real.sqrt Real.pi * κ ^ (-(3 / 4 : ℝ)) * lam ^ (-(1 / 2 : ℝ))) * lam ≤
        (2 / 5 : ℝ) * lam := mul_le_mul_of_nonneg_right (by linarith only [h1]) hlam_pos.le
    have h3 : Real.sqrt Real.pi * κ ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) =
        (Real.sqrt Real.pi * κ ^ (-(3 / 4 : ℝ)) * lam ^ (-(1 / 2 : ℝ))) * lam := by
      rw [← hq_eq]; field_simp [hlam_pos.ne']
    dsimp [κ] at h2 h3; linarith only [h2, h3, hlam_pos]
  have hα_sq_ge : (1 / 2 : ℝ) * Real.log lam - Real.log 4 ≤ (largeLifetimeAlpha 1 lam lam) ^ 2 := by
    have hlog_lt := Real.log_lt_log (by positivity) hq_lt
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hκ_rpow_ne : κ ^ (-(3 / 4 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hκ_pos _).ne'
    have hlam_rpow_ne : lam ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hlam_pos _).ne'
    rw [Real.log_mul (mul_ne_zero hpi_ne hκ_rpow_ne) hlam_rpow_ne,
      Real.log_mul hpi_ne hκ_rpow_ne, Real.log_rpow hlam_pos,
      Real.log_mul (by norm_num) hlam_rpow_ne, Real.log_rpow hlam_pos] at hlog_lt
    have hsq := sq_largeLifetimeAlpha one_pos hlam_pos hcond
    change (largeLifetimeAlpha 1 lam lam) ^ 2 =
        -Real.log (Real.sqrt Real.pi * lam⁻¹ * κ ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ)) at hsq
    rw [hq_eq, Real.log_mul (mul_ne_zero hpi_ne hκ_rpow_ne) hlam_rpow_ne,
      Real.log_mul hpi_ne hκ_rpow_ne, Real.log_rpow hlam_pos] at hsq
    linarith only [hlog_lt, hsq]
  have hα_sq_12 : 12 ≤ (largeLifetimeAlpha 1 lam lam) ^ 2 := by
    linarith only [hα_sq_ge, hL₁ lam hlam_L₁]
  have hα_pos : 0 < largeLifetimeAlpha 1 lam lam := largeLifetimeAlpha_pos one_pos hlam_pos hcond
  have hα_ge1 : 1 ≤ largeLifetimeAlpha 1 lam lam := by nlinarith only [hα_sq_12, hα_pos]
  obtain ⟨ht, hℓ_gt, hαt_pos, herr⟩ :=
    hasymp one_pos one_pos one_pos zero_le_one hlam_Λₛ hlam_pos hκ_ge hκ_le1 hα_ge1 hcond
  obtain ⟨_, _, hαt_half, hαt_sq_le⟩ :=
    largeLifetimeAlphaTilde_bounds (k₀ := 1 / 2) (α₀ := 1) (by norm_num) (by norm_num)
      one_pos one_pos one_pos zero_le_one hlam_bd hlam_pos hκ_ge hα_ge1 hcond
  set t := largeLifetimeApproxPeakTime 1 1 1 1 lam lam lam
  set αtilde := largeLifetimeAlphaTilde 1 lam t
  set t₀ := lam * κ ^ (-(1 / 2 : ℝ))
  set cR := 3 / 2 + 2 * 1 * 1 * 1 * t₀ / (lam + 1 * 1 * 1 * t₀)
  have hαt_sq_ge6 : 6 ≤ αtilde ^ 2 := by linarith only [hα_sq_12, hαt_half]
  have hαt_ge1 : 1 ≤ αtilde := by nlinarith only [hαt_sq_ge6, hαt_pos]
  have hα_upper : (largeLifetimeAlpha 1 lam lam) ^ 2 ≤ Real.log lam := by
    have hq_ge : lam⁻¹ ≤
        Real.sqrt Real.pi * lam⁻¹ * κ ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) := by
      have hpi1 : 1 ≤ Real.sqrt Real.pi := by
        rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith only [Real.pi_gt_three]
      have hκ1 : 1 ≤ κ ^ (-(3 / 4 : ℝ)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hκ_pos hκ_le1 (by norm_num)
      have hlam1 : 1 ≤ lam ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by linarith only [hlam100]) (by norm_num)
      have hprod : 1 ≤ Real.sqrt Real.pi * κ ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hpi1 hκ1) hlam1
      calc lam⁻¹ = 1 * lam⁻¹ := (one_mul _).symm
        _ ≤ Real.sqrt Real.pi * κ ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) * lam⁻¹ :=
          mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hlam_pos.le)
        _ = Real.sqrt Real.pi * lam⁻¹ * κ ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) := by ring
    rw [sq_largeLifetimeAlpha one_pos hlam_pos hcond]
    have hlog_le := Real.log_le_log (inv_pos.mpr hlam_pos) hq_ge
    rw [Real.log_inv] at hlog_le; linarith only [hlog_le]
  have hlog_half : Real.log lam ≤ 2 * lam ^ (1 / 2 : ℝ) := by
    set s := lam ^ (1 / 2 : ℝ)
    have hs_pos : 0 < s := Real.rpow_pos_of_pos hlam_pos _
    have hs_sq : s ^ 2 = lam := rpow_half_sq_ce hlam_pos.le
    have hlog_s : Real.log lam = 2 * Real.log s := by
      rw [← hs_sq, Real.log_pow]; push_cast; ring
    have hlog_le_s := Real.log_le_sub_one_of_pos hs_pos
    linarith only [hlog_s, hlog_le_s]
  have hlam12_gt : 128 * K ^ 2 < lam ^ (1 / 2 : ℝ) := by
    have hsq : (128 * K ^ 2) ^ 2 < (lam ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [rpow_half_sq_ce hlam_pos.le]; exact hlam_K
    nlinarith only [hsq, Real.rpow_nonneg hlam_pos.le (1 / 2 : ℝ)]
  have hαt_mul_lt : αtilde * lam ^ (-(1 / 2 : ℝ)) < 1 / (8 * K) := by
    have hsq : (αtilde * lam ^ (-(1 / 2 : ℝ))) ^ 2 < (1 / (8 * K)) ^ 2 := by
      rw [mul_pow, rpow_neg_half_sq_ce hlam_pos]
      have h1 : αtilde ^ 2 * lam⁻¹ ≤ 2 * lam ^ (1 / 2 : ℝ) * lam⁻¹ :=
        mul_le_mul_of_nonneg_right (hαt_sq_le.trans (hα_upper.trans hlog_half))
          (inv_nonneg.mpr hlam_pos.le)
      have h2 : 2 * lam ^ (1 / 2 : ℝ) * lam⁻¹ = 2 * lam ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hlam_pos]; norm_num
      have h3 : 2 * lam ^ (-(1 / 2 : ℝ)) < 2 * (128 * K ^ 2)⁻¹ := by
        have hinv : lam ^ (-(1 / 2 : ℝ)) < (128 * K ^ 2)⁻¹ := by
          rw [Real.rpow_neg hlam_pos.le]
          exact inv_strictAnti₀ (by positivity) hlam12_gt
        linarith only [hinv]
      have h4 : 2 * (128 * K ^ 2)⁻¹ = (1 / (8 * K)) ^ 2 := by field_simp [hK.ne']; ring
      linarith only [h1, h2, h3, h4]
    have h8K : 0 ≤ 1 / (8 * K) := by positivity
    nlinarith only [hsq, hαt_pos, Real.rpow_nonneg hlam_pos.le (-(1 / 2 : ℝ)), h8K]
  have ht₀_gt_lam : lam < t₀ := by
    have hκ1 : 1 < κ ^ (-(1 / 2 : ℝ)) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hκ_pos hκ_lt1 (by norm_num)
    exact (lt_mul_iff_one_lt_right hlam_pos).mpr hκ1
  have ht_gt_lam : lam < t := by
    have ht_gt_t₀ : t₀ < t := largeLifetimeApproxPeakTime_gt one_pos one_pos one_pos
      zero_le_one hlam_pos hlam_pos hcond
    exact lt_trans ht₀_gt_lam ht_gt_t₀
  have ht_neg12_lt : t ^ (-(1 / 2 : ℝ)) ≤ lam ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hlam_pos ht_gt_lam.le (by norm_num)
  have herr_sum_lt : Cₛ * (1 + αtilde ^ 3) * t ^ (-(1 / 2 : ℝ)) +
      max C 0 * t ^ (-(1 / 2 : ℝ)) < αtilde ^ 2 / 4 := by
    have hcube : 1 ≤ αtilde ^ 3 := one_le_pow₀ hαt_ge1
    have hcoeff : Cₛ * (1 + αtilde ^ 3) + max C 0 ≤ K * αtilde ^ 3 := by
      dsimp [K]
      have h1 : Cₛ * (1 + αtilde ^ 3) ≤ 2 * Cₛ * αtilde ^ 3 := by nlinarith only [hCₛ, hcube]
      have h2 : max C 0 ≤ max C 0 * αtilde ^ 3 := le_mul_of_one_le_right (le_max_right _ _) hcube
      nlinarith only [h1, h2, hcube]
    calc Cₛ * (1 + αtilde ^ 3) * t ^ (-(1 / 2 : ℝ)) + max C 0 * t ^ (-(1 / 2 : ℝ))
        = (Cₛ * (1 + αtilde ^ 3) + max C 0) * t ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ (K * αtilde ^ 3) * lam ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul hcoeff ht_neg12_lt (by positivity) (by positivity)
      _ = K * αtilde ^ 2 * (αtilde * lam ^ (-(1 / 2 : ℝ))) := by ring
      _ < K * αtilde ^ 2 * (1 / (8 * K)) :=
          mul_lt_mul_of_pos_left hαt_mul_lt (by positivity)
      _ = αtilde ^ 2 / 8 := by field_simp [hK.ne']
      _ < αtilde ^ 2 / 4 := by linarith only [sq_pos_of_pos hαt_pos]
  have hgap : αtilde ^ 2 / 4 ≤
      |largeLifetimeInvDistPaper 1 lam t - largeLifetimeInvDistSharp 1 lam t cR| := by
    rw [paper_sub_sharp_eq]
    have hcR_bd : (5 / 2 : ℝ) < cR ∧ cR ≤ 7 / 2 := cR_mem_Ioc_of_lam_lt_t0 hlam_pos ht₀_gt_lam
    have hdiff_ge : αtilde ^ 2 / 4 ≤ αtilde ^ 2 / 2 - (cR / 2 - 1 / 4) := by
      linarith only [hcR_bd.2, hαt_sq_ge6]
    have hκ_rpow_gt1 : 1 < κ ^ (-(1 / 2 : ℝ)) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hκ_pos hκ_lt1 (by norm_num)
    have hprod_ge : αtilde ^ 2 / 4 ≤
        κ ^ (-(1 / 2 : ℝ)) * (αtilde ^ 2 / 2 - (cR / 2 - 1 / 4)) := by
      have hpos : 0 ≤ αtilde ^ 2 / 4 := by positivity
      calc αtilde ^ 2 / 4 = 1 * (αtilde ^ 2 / 4) := (one_mul _).symm
        _ ≤ κ ^ (-(1 / 2 : ℝ)) * (αtilde ^ 2 / 2 - (cR / 2 - 1 / 4)) :=
            mul_le_mul hκ_rpow_gt1.le hdiff_ge hpos (by positivity)
    exact hprod_ge.trans (le_abs_self _)
  have htri : |largeLifetimeInvDistPaper 1 lam t - largeLifetimeInvDistSharp 1 lam t cR| ≤
      |lam - largeLifetimeInvDistSharp 1 lam t cR| + |lam - largeLifetimeInvDistPaper 1 lam t| := by
    have heq : largeLifetimeInvDistPaper 1 lam t - largeLifetimeInvDistSharp 1 lam t cR =
        (lam - largeLifetimeInvDistSharp 1 lam t cR) -
          (lam - largeLifetimeInvDistPaper 1 lam t) := by ring
    rw [heq]; exact abs_sub _ _
  have hC_le : C * t ^ (-(1 / 2 : ℝ)) ≤ max C 0 * t ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
  refine ⟨lam, hlam_pos, hlam_Λ₀, hcond, ht, hℓ_gt, ?_⟩
  linarith only [herr, herr_sum_lt, hgap, htri, hC_le]

/-- Counterexample showing that `\eqref{lambda_expan2}` fails even when `\alpha_\lambda` and
`\tilde\alpha_t` are bounded away from `0` and `\infty`: taking `\ell = 4 \sqrt{\pi} \lambda^{1/2}`
and `v = D = k = \beta = 1, x_{c3} = \lambda`, we have `\alpha_\lambda \in [4/5, 6/5]` and
`\tilde\alpha_t \in [1/2, 6/5]`, while
`|\lambda - \lambda_{\mathrm{paper}}(t)| > 1 / 8 > C t^{-1/2}` for large `\lambda`. -/
theorem largeLifetimeInvDistPaper_counterexample_bounded_alpha :
    ∀ C Λ₀ : ℝ, ∃ lam : ℝ,
      let ℓ := 4 * Real.sqrt Real.pi * lam ^ (1 / 2 : ℝ)
      0 < lam ∧ Λ₀ ≤ lam ∧ LargeLifetimeCondition 1 lam ℓ ∧
        (4 / 5 : ℝ) ≤ largeLifetimeAlpha 1 lam ℓ ∧
        largeLifetimeAlpha 1 lam ℓ ≤ (6 / 5 : ℝ) ∧
        let t := largeLifetimeApproxPeakTime 1 1 1 1 lam lam ℓ
        0 < t ∧ Real.sqrt Real.pi * (1 - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) < ℓ ∧
          (1 / 2 : ℝ) ≤ largeLifetimeAlphaTilde 1 ℓ t ∧
          largeLifetimeAlphaTilde 1 ℓ t ≤ (6 / 5 : ℝ) ∧
          C * t ^ (-(1 / 2 : ℝ)) < |lam - largeLifetimeInvDistPaper 1 ℓ t| := by
  intro C Λ₀
  obtain ⟨Cₛ, Λₛ, hCₛ, hΛₛ, hasymp⟩ :=
    largeLifetimeInvDistSharp_asymp (k₀ := 1 / 2) (k₁ := 1) (α₀ := 4 / 5)
      (by norm_num) (by norm_num) (by norm_num)
  let K : ℝ := 8 * Cₛ * (1 + (6 / 5 : ℝ) ^ 3) + 8 * max C 0
  have hK : 0 < K := by positivity
  let lam : ℝ := max (max Λ₀ Λₛ) (max 100 (K ^ 2 + 1))
  have hlam100 : 100 ≤ lam := le_trans (le_max_left 100 _) (le_max_right _ _)
  have hlam_Λ₀ : Λ₀ ≤ lam := le_trans (le_max_left Λ₀ Λₛ) (le_max_left _ _)
  have hlam_Λₛ : Λₛ ≤ lam := le_trans (le_max_right Λ₀ Λₛ) (le_max_left _ _)
  have hlam_K : K ^ 2 < lam := by
    have h1 := le_trans (le_max_right 100 (K ^ 2 + 1)) (le_max_right (max Λ₀ Λₛ) _)
    dsimp [lam]; linarith
  have hlam_pos : 0 < lam := by linarith
  let ℓ : ℝ := 4 * Real.sqrt Real.pi * lam ^ (1 / 2 : ℝ)
  have hpi_gt1 : 1 < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_three]
  have hlam12_ge10 : (10 : ℝ) ≤ lam ^ (1 / 2 : ℝ) := by
    have h1 : (100 : ℝ) ^ (1 / 2 : ℝ) ≤ lam ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hlam100 (by norm_num)
    have h2 : ((100 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 10 ^ 2 := by
      rw [← Real.rpow_natCast ((100 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
    have h100_nn : 0 ≤ (100 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 100) (1 / 2 : ℝ)
    nlinarith only [h1, h2, h100_nn]
  have hℓ_gt40 : (40 : ℝ) < ℓ := by
    dsimp [ℓ]; nlinarith only [hpi_gt1, hlam12_ge10]
  have hℓ_pos : 0 < ℓ := by linarith only [hℓ_gt40]
  have hℓ_inv_lt : ℓ⁻¹ < 1 / 40 := inv_lt_of_inv_lt₀ (by norm_num) (by linarith only [hℓ_gt40])
  set κ : ℝ := 1 - ℓ⁻¹
  have hκ_ge : (1 / 2 : ℝ) ≤ κ := by dsimp [κ]; linarith only [hℓ_inv_lt]
  have hκ_pos : 0 < κ := by linarith only [hκ_ge]
  have hκ_le1 : κ ≤ 1 := by dsimp [κ]; linarith only [inv_pos.mpr hℓ_pos]
  have hκ_lt1 : κ < 1 := by dsimp [κ]; linarith only [inv_pos.mpr hℓ_pos]
  have hκ_rpow_gt1 : 1 < κ ^ (-(3 / 4 : ℝ)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hκ_pos hκ_lt1 (by norm_num)
  have hκ_rpow_le2 : κ ^ (-(3 / 4 : ℝ)) ≤ 2 := rpow_neg_three_quarters_le_two_ce hκ_ge
  have hq_eq : Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) =
      (1 / 4 : ℝ) * κ ^ (-(3 / 4 : ℝ)) := by
    dsimp [ℓ]
    field_simp [(by positivity : Real.sqrt Real.pi ≠ 0), (by positivity : lam ^ (1 / 2 : ℝ) ≠ 0)]
  have hcond : LargeLifetimeCondition 1 lam ℓ := by
    rw [largeLifetimeCondition_iff]
    refine ⟨by norm_num; linarith only [hℓ_gt40], ?_⟩
    have hmul := mul_lt_mul_of_pos_right
      (show (1 / 4 : ℝ) * κ ^ (-(3 / 4 : ℝ)) < 1 by linarith only [hκ_rpow_le2]) hℓ_pos
    rw [one_mul, ← hq_eq] at hmul
    calc Real.sqrt Real.pi * (1 - ℓ⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ)
        = (Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ)) * ℓ := by
            dsimp [κ]; field_simp [hℓ_pos.ne']
      _ < ℓ := hmul
  have hα_sq_eq :
      (largeLifetimeAlpha 1 lam ℓ) ^ 2 = -Real.log ((1 / 4 : ℝ) * κ ^ (-(3 / 4 : ℝ))) := by
    rw [sq_largeLifetimeAlpha one_pos hlam_pos hcond, hq_eq]
  have hα_sq_lo : Real.log 2 ≤ (largeLifetimeAlpha 1 lam ℓ) ^ 2 := by
    rw [hα_sq_eq]
    have hlog := Real.log_le_log (by positivity)
      (show (1 / 4 : ℝ) * κ ^ (-(3 / 4 : ℝ)) ≤ 2⁻¹ by
        norm_num; linarith only [hκ_rpow_le2])
    rw [Real.log_inv] at hlog; linarith only [hlog]
  have hα_sq_hi : (largeLifetimeAlpha 1 lam ℓ) ^ 2 < 2 * Real.log 2 := by
    rw [hα_sq_eq]
    have hlog := Real.log_lt_log (by norm_num)
      (show (4 : ℝ)⁻¹ < (1 / 4 : ℝ) * κ ^ (-(3 / 4 : ℝ)) by linarith only [hκ_rpow_gt1])
    rw [Real.log_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at hlog
    push_cast at hlog; linarith only [hlog]
  have hα_pos : 0 < largeLifetimeAlpha 1 lam ℓ := largeLifetimeAlpha_pos one_pos hlam_pos hcond
  have hα_lo : (4 / 5 : ℝ) ≤ largeLifetimeAlpha 1 lam ℓ := by
    have hlt : (4 / 5 : ℝ) ^ 2 < (largeLifetimeAlpha 1 lam ℓ) ^ 2 := by
      linarith only [hα_sq_lo, Real.log_two_gt_d9]
    nlinarith only [hlt, hα_pos]
  have hα_hi : largeLifetimeAlpha 1 lam ℓ ≤ (6 / 5 : ℝ) := by
    have hlt : (largeLifetimeAlpha 1 lam ℓ) ^ 2 < (6 / 5 : ℝ) ^ 2 := by
      linarith only [hα_sq_hi, Real.log_two_lt_d9]
    nlinarith only [hlt, hα_pos]
  have hlam_bd :
      max (2 * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)))
          (4 * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) / (4 / 5 : ℝ) ^ 2) ≤
        lam := by
    have h2 : 2 * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 4 := by
      linarith only [inv_half_rpow_neg_half_lt_two]
    have h4 : 4 * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) / (4 / 5 : ℝ) ^ 2 ≤ 25 / 2 := by
      have hrew :
          4 * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) / (4 / 5 : ℝ) ^ 2 =
            (25 / 4 : ℝ) * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
      rw [hrew]
      linarith only [inv_half_rpow_neg_half_lt_two]
    exact max_le (by linarith only [h2, hlam100]) (by linarith only [h4, hlam100])
  obtain ⟨ht, hℓ_gt, hαt_pos, herr⟩ :=
    hasymp one_pos one_pos one_pos zero_le_one hlam_Λₛ hlam_pos hκ_ge hκ_le1 hα_lo hcond
  obtain ⟨_, _, hαt_half, hαt_sq_le⟩ :=
    largeLifetimeAlphaTilde_bounds (k₀ := 1 / 2) (α₀ := 4 / 5) (by norm_num) (by norm_num)
      one_pos one_pos one_pos zero_le_one hlam_bd hlam_pos hκ_ge hα_lo hcond
  set t := largeLifetimeApproxPeakTime 1 1 1 1 lam lam ℓ
  set αtilde := largeLifetimeAlphaTilde 1 ℓ t
  set t₀ := lam * κ ^ (-(1 / 2 : ℝ))
  set cR := 3 / 2 + 2 * 1 * 1 * 1 * t₀ / (lam + 1 * 1 * 1 * t₀)
  have hαt_lo : (1 / 2 : ℝ) ≤ αtilde := by
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ αtilde ^ 2 := by
      have : (1 / 2 : ℝ) * (4 / 5 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (largeLifetimeAlpha 1 lam ℓ) ^ 2 := by
        nlinarith only [hα_lo]
      linarith only [this, hαt_half]
    nlinarith only [hsq, hαt_pos]
  have hαt_hi : αtilde ≤ (6 / 5 : ℝ) := by
    have hsq : αtilde ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by nlinarith only [hαt_sq_le, hα_hi, hα_pos]
    nlinarith only [hsq, hαt_pos]
  have ht₀_gt_lam : lam < t₀ := by
    have hκ1 : 1 < κ ^ (-(1 / 2 : ℝ)) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hκ_pos hκ_lt1 (by norm_num)
    exact (lt_mul_iff_one_lt_right hlam_pos).mpr hκ1
  have ht_gt_lam : lam < t := by
    have ht_gt_t₀ : t₀ < t := largeLifetimeApproxPeakTime_gt one_pos one_pos one_pos
      zero_le_one hlam_pos hlam_pos hcond
    exact lt_trans ht₀_gt_lam ht_gt_t₀
  have hlam_rpow_lt : lam ^ (-(1 / 2 : ℝ)) < K⁻¹ := by
    have hsq : (lam ^ (-(1 / 2 : ℝ))) ^ 2 < K⁻¹ ^ 2 := by
      rw [rpow_neg_half_sq_ce hlam_pos, inv_pow]
      exact inv_strictAnti₀ (by positivity) hlam_K
    nlinarith only [hsq, Real.rpow_nonneg hlam_pos.le (-(1 / 2 : ℝ)), inv_nonneg.mpr hK.le]
  have ht_rpow_lt : t ^ (-(1 / 2 : ℝ)) < K⁻¹ :=
    lt_of_le_of_lt (Real.rpow_le_rpow_of_nonpos hlam_pos ht_gt_lam.le (by norm_num)) hlam_rpow_lt
  have hrem_lt : Cₛ * (1 + αtilde ^ 3) * t ^ (-(1 / 2 : ℝ)) < 1 / 8 := by
    have hcube : 1 + αtilde ^ 3 ≤ 1 + (6 / 5 : ℝ) ^ 3 := by
      linarith only [pow_le_pow_left₀ hαt_pos.le hαt_hi 3]
    have h1 : Cₛ * (1 + αtilde ^ 3) * t ^ (-(1 / 2 : ℝ)) <
        Cₛ * (1 + (6 / 5 : ℝ) ^ 3) * K⁻¹ :=
      mul_lt_mul_of_pos_of_nonneg (mul_le_mul_of_nonneg_left hcube hCₛ.le) ht_rpow_lt
        (by positivity) (by positivity)
    have h2 : Cₛ * (1 + (6 / 5 : ℝ) ^ 3) * K⁻¹ ≤ 1 / 8 := by
      rw [mul_inv_le_iff₀ hK, show (1 / 8 : ℝ) * K =
        Cₛ * (1 + (6 / 5 : ℝ) ^ 3) + max C 0 by dsimp [K]; ring]
      linarith only [le_max_right C 0]
    linarith only [h1, h2]
  have hC_lt : C * t ^ (-(1 / 2 : ℝ)) < 1 / 8 := by
    have h1 : C * t ^ (-(1 / 2 : ℝ)) ≤ max C 0 * t ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    by_cases hM0 : max C 0 = 0
    · rw [hM0, zero_mul] at h1; linarith only [h1]
    · have hMpos : 0 < max C 0 := lt_of_le_of_ne (le_max_right C 0) (Ne.symm hM0)
      have h2' : max C 0 * t ^ (-(1 / 2 : ℝ)) < max C 0 * K⁻¹ :=
        mul_lt_mul_of_pos_left ht_rpow_lt hMpos
      have h3 : max C 0 * K⁻¹ ≤ 1 / 8 := by
        rw [mul_inv_le_iff₀ hK, show (1 / 8 : ℝ) * K =
          Cₛ * (1 + (6 / 5 : ℝ) ^ 3) + max C 0 by dsimp [K]; ring]
        linarith only [show 0 ≤ Cₛ * (1 + (6 / 5 : ℝ) ^ 3) by positivity]
      linarith only [h1, h2', h3]
  have hgap : (3 / 10 : ℝ) <
      |largeLifetimeInvDistPaper 1 ℓ t - largeLifetimeInvDistSharp 1 ℓ t cR| := by
    rw [paper_sub_sharp_eq]
    change (3 / 10 : ℝ) < |κ ^ (-(1 / 2 : ℝ)) * (αtilde ^ 2 / 2 - (cR / 2 - 1 / 4))|
    have hcR_bd : (5 / 2 : ℝ) < cR ∧ cR ≤ 7 / 2 := cR_mem_Ioc_of_lam_lt_t0 hlam_pos ht₀_gt_lam
    have hαt_sq_lt : αtilde ^ 2 < 2 * Real.log 2 := lt_of_le_of_lt hαt_sq_le hα_sq_hi
    have hdiff_gt : (3 / 10 : ℝ) < (cR / 2 - 1 / 4) - αtilde ^ 2 / 2 := by
      have : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
      linarith only [hcR_bd.1, hαt_sq_lt, this]
    have hκ_rpow_gt1 : 1 < κ ^ (-(1 / 2 : ℝ)) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hκ_pos hκ_lt1 (by norm_num)
    have hneg_eq : κ ^ (-(1 / 2 : ℝ)) * (αtilde ^ 2 / 2 - (cR / 2 - 1 / 4)) =
        -(κ ^ (-(1 / 2 : ℝ)) * ((cR / 2 - 1 / 4) - αtilde ^ 2 / 2)) := by ring
    have habs_eq :
        |-(κ ^ (-(1 / 2 : ℝ)) * ((cR / 2 - 1 / 4) - αtilde ^ 2 / 2))| =
          κ ^ (-(1 / 2 : ℝ)) * ((cR / 2 - 1 / 4) - αtilde ^ 2 / 2) := by
      rw [abs_neg,
        abs_of_pos (mul_pos (Real.rpow_pos_of_pos hκ_pos _) (by linarith only [hdiff_gt]))]
    have hprod_gt : (3 / 10 : ℝ) < κ ^ (-(1 / 2 : ℝ)) * ((cR / 2 - 1 / 4) - αtilde ^ 2 / 2) := by
      calc (3 / 10 : ℝ) = 1 * (3 / 10 : ℝ) := (one_mul _).symm
        _ < κ ^ (-(1 / 2 : ℝ)) * ((cR / 2 - 1 / 4) - αtilde ^ 2 / 2) :=
            mul_lt_mul' hκ_rpow_gt1.le hdiff_gt (by positivity)
              (Real.rpow_pos_of_pos hκ_pos _)
    rw [hneg_eq, habs_eq]
    exact hprod_gt
  have htri : |largeLifetimeInvDistPaper 1 ℓ t - largeLifetimeInvDistSharp 1 ℓ t cR| ≤
      |lam - largeLifetimeInvDistSharp 1 ℓ t cR| + |lam - largeLifetimeInvDistPaper 1 ℓ t| := by
    have heq : largeLifetimeInvDistPaper 1 ℓ t - largeLifetimeInvDistSharp 1 ℓ t cR =
        (lam - largeLifetimeInvDistSharp 1 ℓ t cR) -
          (lam - largeLifetimeInvDistPaper 1 ℓ t) := by ring
    rw [heq]; exact abs_sub _ _
  refine ⟨lam, hlam_pos, hlam_Λ₀, hcond, hα_lo, hα_hi, ht, hℓ_gt, hαt_lo, hαt_hi, ?_⟩
  linarith only [herr, hrem_lt, hC_lt, hgap, htri]

end Papers.arxiv_2502_01037
