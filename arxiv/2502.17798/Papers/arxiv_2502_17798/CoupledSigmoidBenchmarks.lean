/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Ghosh, Hammed Olawale Fatoyinbo,
   "Fractional order induced bifurcations in Caputo-type denatured Morris-Lecar neurons",
   arXiv:2502.17798, https://arxiv.org/abs/2502.17798. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17798.CoupledSigmoid

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Numerical Hopf Benchmarks for the Sigmoidally Coupled 4D Morris–Lecar Dimer

Formalizes the numerical verification at the end of Section 5 of `arXiv:2502.17798`
(`main.tex:692-758`, Figures 10–14): at `DMLParams.paperDefault`, `I = 0.019`, `v_s = 2`, `λ = 10`,
`q = -0.25`, proves existence of symmetric equilibria and sharp Hopf intervals for both
`σ = 0.001` (`x* ∈ (0.4126, 0.4130)`, `betaStar4DSigmoid ∈ (0.985, 0.990)`) and `σ = 0.0001`
(`x* ∈ (0.4081, 0.4084)`, `betaStar4DSigmoid ∈ (0.98, 0.985)`).

## Main results

- `paperDefault_dimer_sigmoid_hopf_at_I_0019`: numerical equilibrium and fractional Hopf
  threshold verification for the sigmoidally coupled dimer at `σ ∈ {0.001, 0.0001}`.

## Source correspondence

* `main.tex` (`arXiv:2502.17798`, Section 5):
  - Numerical parameter verification (`main.tex:692-758`, Figures 10–14).
-/

public section

namespace Papers.arxiv_2502_17798

open Matrix Set

/-! ### Numerical Sigmoidal Verification at `I = 0.019`, `v_s = 2`, `λ = 10`, `q = -0.25` -/

section SigmoidNumericalVerification

private lemma sigmoidal_value_041 :
    (0.998 : ℝ) < sigmoidCoupling 10 (-0.25) 0.4126 := by
  rw [sigmoidCoupling_eq]
  have harg : -10 * (0.4126 - -0.25 : ℝ) ≤ -6.626 := by norm_num
  have hexp : Real.exp (-10 * (0.4126 - -0.25 : ℝ)) < 0.002 := by
    have h1 : Real.exp (-6.626 : ℝ) = (Real.exp (6.626 : ℝ))⁻¹ := Real.exp_neg 6.626
    have h2 : (500 : ℝ) < Real.exp (6.626 : ℝ) := by
      have hpow : Real.exp (6.626 : ℝ) = (Real.exp (6.626 / 8 : ℝ)) ^ 8 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hterm := Real.sum_le_exp_of_nonneg (x := (6.626 / 8 : ℝ)) (by norm_num) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at hterm
      have hp8 : (2.285 : ℝ) ^ 8 ≤ (Real.exp (6.626 / 8 : ℝ)) ^ 8 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 8
      rw [← hpow] at hp8
      nlinarith
    have hinv : (Real.exp (6.626 : ℝ))⁻¹ < 1 / 500 := by
      rw [one_div]
      exact (inv_lt_inv₀ (by linarith) (by norm_num)).mpr h2
    have hle := Real.exp_le_exp.mpr harg
    rw [h1] at hle
    linarith
  have hpos : 0 < 1 + Real.exp (-10 * (0.4126 - -0.25 : ℝ)) := by positivity
  rw [lt_div_iff₀ hpos]
  nlinarith

private lemma sigmoidal_value_lt_one (lam q x : ℝ) :
    sigmoidCoupling lam q x < 1 := by
  rw [sigmoidCoupling_eq]
  have : 0 < Real.exp (-lam * (x - q)) := Real.exp_pos _
  rw [div_lt_one (by linarith)]
  linarith

private lemma exp_bounds_sigmoidal_001 :
    Real.exp (5.276 * 0.4126) < 8.8195 ∧ (8.835 : ℝ) < Real.exp (5.276 * 0.4130) := by
  have h1 : 5.276 * (0.4126 : ℝ) ≤ 2.1769 := by norm_num
  have h2 : (2.1789 : ℝ) ≤ 5.276 * 0.4130 := by norm_num
  have hhi : Real.exp 2.1769 < (8.8195 : ℝ) := by
    have h4 := Real.exp_bound (x := (2.1769 / 4 : ℝ)) (n := 7) (by norm_num) (by norm_num)
    have hpow : Real.exp (2.1769 : ℝ) = (Real.exp (2.1769 / 4 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [abs_le] at h4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h4
    have hp4 : (Real.exp (2.1769 / 4 : ℝ)) ^ 4 ≤ (1.7233 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 4
    rw [← hpow] at hp4
    nlinarith
  have hlo : (8.835 : ℝ) < Real.exp 2.1789 := by
    have hpow : Real.exp (2.1789 : ℝ) = (Real.exp (2.1789 / 4 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hterm := Real.sum_le_exp_of_nonneg (x := (2.1789 / 4 : ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hterm
    have hp4 : (1.72408 : ℝ) ^ 4 ≤ (Real.exp (2.1789 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    rw [← hpow] at hp4
    nlinarith
  exact ⟨(Real.exp_le_exp.mpr h1).trans_lt hhi, hlo.trans_le (Real.exp_le_exp.mpr h2)⟩

private lemma exp_bounds_sigmoidal_001_wide :
    (8.817 : ℝ) < Real.exp (5.276 * 0.4126) ∧ Real.exp (5.276 * 0.4130) < 8.840 := by
  have h1 : (2.1768 : ℝ) ≤ 5.276 * 0.4126 := by norm_num
  have h2 : 5.276 * (0.4130 : ℝ) ≤ 2.1790 := by norm_num
  have hlo : (8.817 : ℝ) < Real.exp 2.1768 := by
    have hpow : Real.exp (2.1768 : ℝ) = (Real.exp (2.1768 / 4 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hterm := Real.sum_le_exp_of_nonneg (x := (2.1768 / 4 : ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hterm
    have hp4 : (1.72318 : ℝ) ^ 4 ≤ (Real.exp (2.1768 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    rw [← hpow] at hp4
    nlinarith
  have hhi : Real.exp 2.1790 < (8.840 : ℝ) := by
    have h4 := Real.exp_bound (x := (2.1790 / 4 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    have hpow : Real.exp (2.1790 : ℝ) = (Real.exp (2.1790 / 4 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [abs_le] at h4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h4
    have hp4 : (Real.exp (2.1790 / 4 : ℝ)) ^ 4 ≤ (1.72427 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 4
    rw [← hpow] at hp4
    nlinarith
  exact ⟨hlo.trans_le (Real.exp_le_exp.mpr h1), (Real.exp_le_exp.mpr h2).trans_lt hhi⟩

private lemma exp_bounds_sigmoidal_0001 :
    Real.exp (5.276 * 0.4081) < 8.613 ∧ (8.622 : ℝ) < Real.exp (5.276 * 0.4084) := by
  have h1 : 5.276 * (0.4081 : ℝ) ≤ 2.1532 := by norm_num
  have h2 : (2.1547 : ℝ) ≤ 5.276 * 0.4084 := by norm_num
  have hhi : Real.exp 2.1532 < (8.613 : ℝ) := by
    have h4 := Real.exp_bound (x := (2.1532 / 4 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    have hpow : Real.exp (2.1532 : ℝ) = (Real.exp (2.1532 / 4 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [abs_le] at h4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h4
    have hp4 : (Real.exp (2.1532 / 4 : ℝ)) ^ 4 ≤ (1.7131 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 4
    rw [← hpow] at hp4
    nlinarith
  have hlo : (8.622 : ℝ) < Real.exp 2.1547 := by
    have hpow : Real.exp (2.1547 : ℝ) = (Real.exp (2.1547 / 4 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hterm := Real.sum_le_exp_of_nonneg (x := (2.1547 / 4 : ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hterm
    have hp4 : (1.71365 : ℝ) ^ 4 ≤ (Real.exp (2.1547 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    rw [← hpow] at hp4
    nlinarith
  exact ⟨(Real.exp_le_exp.mpr h1).trans_lt hhi, hlo.trans_le (Real.exp_le_exp.mpr h2)⟩

private lemma exp_bounds_sigmoidal_0001_lo :
    (8.610 : ℝ) < Real.exp (5.276 * 0.4081) := by
  have h1 : (2.1531 : ℝ) ≤ 5.276 * 0.4081 := by norm_num
  have hlo : (8.610 : ℝ) < Real.exp 2.1531 := by
    have hpow : Real.exp (2.1531 : ℝ) = (Real.exp (2.1531 / 4 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hterm := Real.sum_le_exp_of_nonneg (x := (2.1531 / 4 : ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hterm
    have hp4 : (1.71301 : ℝ) ^ 4 ≤ (Real.exp (2.1531 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    rw [← hpow] at hp4
    nlinarith
  exact hlo.trans_le (Real.exp_le_exp.mpr h1)

private lemma exp_bounds_sigmoidal_0001_hi :
    Real.exp (5.276 * 0.4084) < 8.629 := by
  have h1 : 5.276 * (0.4084 : ℝ) ≤ 2.1548 := by norm_num
  have hhi : Real.exp 2.1548 < (8.629 : ℝ) := by
    have h4 := Real.exp_bound (x := (2.1548 / 4 : ℝ)) (n := 7) (by norm_num) (by norm_num)
    have hpow : Real.exp (2.1548 : ℝ) = (Real.exp (2.1548 / 4 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [abs_le] at h4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h4
    have hp4 : (Real.exp (2.1548 / 4 : ℝ)) ^ 4 ≤ (1.7139 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 4
    rw [← hpow] at hp4
    nlinarith
  exact (Real.exp_le_exp.mpr h1).trans_lt hhi

private lemma exp_neg_6581_lt : Real.exp (-6.581 : ℝ) < 0.002 := by
  have h1 : Real.exp (-6.581 : ℝ) = (Real.exp (6.581 : ℝ))⁻¹ := Real.exp_neg 6.581
  have h2 : (500 : ℝ) < Real.exp (6.581 : ℝ) := by
    have hpow : Real.exp (6.581 : ℝ) = (Real.exp (6.581 / 8 : ℝ)) ^ 8 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hterm := Real.sum_le_exp_of_nonneg (x := (6.581 / 8 : ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hterm
    have hp8 : (2.275 : ℝ) ^ 8 ≤ (Real.exp (6.581 / 8 : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 8
    rw [← hpow] at hp8
    nlinarith
  have hinv : (Real.exp (6.581 : ℝ))⁻¹ < 1 / 500 := by
    rw [one_div]
    exact (inv_lt_inv₀ (by linarith) (by norm_num)).mpr h2
  linarith

private lemma sigmoidal_deriv_ub_041 :
    ∀ x ∈ Ioo (0.4126 : ℝ) 0.4130, sigmoidDerivR 10 (-0.25) x < 0.015 := by
  intro x hx
  have hx_lo : (0.4126 : ℝ) < x := hx.1
  rw [sigmoidDerivR_def]
  have hexp : Real.exp (-10 * (x - -0.25)) < 0.0014 := by
    have harg : -10 * (x - -0.25) ≤ -6.626 := by linarith
    have h1 : Real.exp (-6.626 : ℝ) = (Real.exp (6.626 : ℝ))⁻¹ := Real.exp_neg 6.626
    have h2 : (720 : ℝ) < Real.exp (6.626 : ℝ) := by
      have hpow : Real.exp (6.626 : ℝ) = (Real.exp (6.626 / 8 : ℝ)) ^ 8 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hterm := Real.sum_le_exp_of_nonneg (x := (6.626 / 8 : ℝ)) (by norm_num) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at hterm
      have hp8 : (2.288 : ℝ) ^ 8 ≤ (Real.exp (6.626 / 8 : ℝ)) ^ 8 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 8
      rw [← hpow] at hp8
      nlinarith
    have hinv : (Real.exp (6.626 : ℝ))⁻¹ < 1 / 720 := by
      rw [one_div]
      exact (inv_lt_inv₀ (by linarith) (by norm_num)).mpr h2
    have hle := Real.exp_le_exp.mpr harg
    rw [h1] at hle
    linarith
  have hden : (1 : ℝ) ≤ (1 + Real.exp (-10 * (x - -0.25))) ^ 2 := by
    have : 0 ≤ Real.exp (-10 * (x - -0.25)) := (Real.exp_pos _).le
    nlinarith
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

private lemma cos_049pi_gt_sig :
    (0.030 : ℝ) < Real.cos (0.98 * Real.pi / 2) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  rw [show 0.98 * Real.pi / 2 = Real.pi / 2 - 0.01 * Real.pi by ring, Real.cos_pi_div_two_sub]
  have hx_pos : 0 < (0.01 : ℝ) * Real.pi := by positivity
  have hle : (0.01 : ℝ) * Real.pi - ((0.01 : ℝ) * Real.pi) ^ 3 / 6 <
      Real.sin ((0.01 : ℝ) * Real.pi) :=
    Real.sin_gt_sub_cube hx_pos
  have hpi_ub3 : ((0.01 : ℝ) * Real.pi) ^ 3 < (0.032 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ (by nlinarith [hpi_hi]) hx_pos.le (by norm_num)
  linarith

private lemma cos_04925pi_gt :
    (0.023 : ℝ) < Real.cos (0.985 * Real.pi / 2) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  rw [show 0.985 * Real.pi / 2 = Real.pi / 2 - 0.0075 * Real.pi by ring, Real.cos_pi_div_two_sub]
  have hx_pos : 0 < (0.0075 : ℝ) * Real.pi := by positivity
  have hle : (0.0075 : ℝ) * Real.pi - ((0.0075 : ℝ) * Real.pi) ^ 3 / 6 <
      Real.sin ((0.0075 : ℝ) * Real.pi) :=
    Real.sin_gt_sub_cube hx_pos
  have hpi_ub3 : ((0.0075 : ℝ) * Real.pi) ^ 3 < (0.024 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ (by nlinarith [hpi_hi]) hx_pos.le (by norm_num)
  linarith

private lemma cos_04925pi_lt :
    Real.cos (0.985 * Real.pi / 2) < (0.024 : ℝ) := by
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  rw [show 0.985 * Real.pi / 2 = Real.pi / 2 - 0.0075 * Real.pi by ring, Real.cos_pi_div_two_sub]
  have hx_nn : 0 ≤ (0.0075 : ℝ) * Real.pi := by positivity
  have hle := Real.sin_le hx_nn
  linarith

private lemma cos_04925pi_nonneg :
    0 ≤ Real.cos (0.985 * Real.pi / 2) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma cos_0495pi_lt_sig :
    Real.cos (0.99 * Real.pi / 2) < (0.016 : ℝ) := by
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  rw [show 0.99 * Real.pi / 2 = Real.pi / 2 - 0.005 * Real.pi by ring, Real.cos_pi_div_two_sub]
  have hx_nn : 0 ≤ (0.005 : ℝ) * Real.pi := by positivity
  have hle := Real.sin_le hx_nn
  linarith

private lemma cos_0495pi_nonneg :
    0 ≤ Real.cos (0.99 * Real.pi / 2) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma cos_lt_of_criticalOrder_eq {β₀ τ δ : ℝ} (hδ : 0 < δ) (hτ_nn : 0 ≤ τ)
    (hr_lt : τ / (2 * Real.sqrt δ) < 1) (heq : matignonCriticalOrder τ δ = β₀) :
    Real.cos (β₀ * Real.pi / 2) = τ / (2 * Real.sqrt δ) := by
  have hr_nn : -1 ≤ τ / (2 * Real.sqrt δ) := by
    have : 0 ≤ τ / (2 * Real.sqrt δ) := div_nonneg hτ_nn (by positivity)
    linarith
  rw [← heq, matignonCriticalOrder_def, min_eq_right hr_lt.le]
  have hang : (2 / Real.pi * Real.arccos (τ / (2 * Real.sqrt δ))) * Real.pi / 2 =
      Real.arccos (τ / (2 * Real.sqrt δ)) := by
    field_simp [Real.pi_ne_zero]
  rw [hang, Real.cos_arccos hr_nn hr_lt.le]

private lemma criticalOrder_ne_of_bounds {β₀ τ δ c : ℝ} (hδ_pos : 0 < δ)
    (hτ_nn : 0 ≤ τ) (hcos : Real.cos (β₀ * Real.pi / 2) < c)
    (hlt2 : τ < 2 * Real.sqrt δ) (hlt : 2 * Real.sqrt δ * c < τ)
    (heq : matignonCriticalOrder τ δ = β₀) : False := by
  have hr_lt : τ / (2 * Real.sqrt δ) < 1 := (div_lt_one (by positivity)).mpr hlt2
  have hce := cos_lt_of_criticalOrder_eq hδ_pos hτ_nn hr_lt heq
  have hdiv : τ / (2 * Real.sqrt δ) < c := by linarith
  rw [div_lt_iff₀ (by positivity)] at hdiv
  linarith

private lemma continuous_IInfSigmoid (p : DMLParams) (σ lam q vs : ℝ) :
    Continuous (IInfSigmoid p σ lam q vs) := by
  have hfun : IInfSigmoid p σ lam q vs =
      fun x ↦ IInf p x - σ * (vs - x) * sigmoidCoupling lam q x := rfl
  rw [hfun]
  have hc : Continuous (IInf p) := continuous_IInf p
  have hsig : Continuous (sigmoidCoupling lam q) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_sigmoidCoupling lam q x).continuousAt
  exact hc.sub ((continuous_const.mul (continuous_const.sub continuous_id)).mul hsig)

private lemma paperDefault_sigmoid_001_root :
    ∃ x₁ : ℝ, x₁ ∈ Ioo 0.4126 0.4130 ∧
      IInfSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ = 0.019 := by
  have hcont := continuous_IInfSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2
  have hb1 := exp_bounds_sigmoidal_001
  have hsig_lo : (0.998 : ℝ) < sigmoidCoupling 10 (-0.25) 0.4126 := sigmoidal_value_041
  have hlo : IInfSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 0.4126 < 0.019 := by
    have hhi_exp : Real.exp (5.276 * 0.4126) < 8.8195 := hb1.1
    have hsc_val : (0.0015842 : ℝ) <
        0.001 * (2 - 0.4126) * sigmoidCoupling 10 (-0.25) 0.4126 := by
      nlinarith only [hsig_lo]
    have hdiv_hi : 0.0041 * Real.exp (5.276 * 0.4126) / 0.3 < 0.12054 := by
      rw [div_lt_iff₀ (by norm_num)]
      linarith only [hhi_exp]
    simp only [IInfSigmoid_def, IInf_def, DMLParams.paperDefault_def]
    linarith only [hdiv_hi, hsc_val]
  have hhi : 0.019 < IInfSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 0.4130 := by
    have hlo_exp : (8.835 : ℝ) < Real.exp (5.276 * 0.4130) := hb1.2
    have hsig_hi : sigmoidCoupling 10 (-0.25) 0.4130 < 1 := sigmoidal_value_lt_one _ _ _
    have hsc_val : 0.001 * (2 - 0.4130) * sigmoidCoupling 10 (-0.25) 0.4130 < 0.001587 := by
      nlinarith only [hsig_hi]
    have hdiv_lo : (0.12074 : ℝ) < 0.0041 * Real.exp (5.276 * 0.4130) / 0.3 := by
      rw [lt_div_iff₀ (by norm_num)]
      linarith only [hlo_exp]
    simp only [IInfSigmoid_def, IInf_def, DMLParams.paperDefault_def]
    linarith only [hdiv_lo, hsc_val]
  obtain ⟨x₁, hx₁Icc, hx₁eq⟩ := intermediate_value_Icc (by norm_num : (0.4126 : ℝ) ≤ 0.4130)
    (hcont.continuousOn.mono (subset_univ _)) ⟨hlo.le, hhi.le⟩
  have hx₁_Ioo : x₁ ∈ Ioo 0.4126 0.4130 :=
    ⟨lt_of_le_of_ne hx₁Icc.1 fun h ↦ by
        have hx := congrArg (IInfSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2) h
        linarith only [hlo, hx, hx₁eq],
     lt_of_le_of_ne hx₁Icc.2 fun h ↦ by
        have hx := congrArg (IInfSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2) h
        linarith only [hhi, hx, hx₁eq]⟩
  exact ⟨x₁, hx₁_Ioo, hx₁eq⟩

private lemma paperDefault_sigmoid_001_bounds {x₁ : ℝ} (hx₁_Ioo : x₁ ∈ Ioo 0.4126 0.4130) :
    sigmoidS 0.001 10 (-0.25) 2 x₁ 1 ∈ Ioo 0.313 0.314 ∧
      sigmoidS 0.001 10 (-0.25) 2 x₁ (-1) ∈ Ioo 0.313 0.314 ∧
      delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ 1 ∈ Ioo 0.096 0.098 ∧
      delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ (-1) ∈ Ioo 0.096 0.098 ∧
      tau4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ 1 ∈ Ioo 0.013 0.014 ∧
      tau4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ (-1) ∈ Ioo 0.013 0.014 := by
  have hbw1 := exp_bounds_sigmoidal_001_wide
  have hsig_lo : (0.998 : ℝ) < sigmoidCoupling 10 (-0.25) 0.4126 := sigmoidal_value_041
  have hx₁_gt : (0.4126 : ℝ) < x₁ := hx₁_Ioo.1
  have hx₁_lt : x₁ < 0.4130 := hx₁_Ioo.2
  have hexp_x1_lo : (8.817 : ℝ) < Real.exp (5.276 * x₁) :=
    hbw1.1.trans_le (Real.exp_le_exp.mpr (by linarith only [hx₁_gt]))
  have hexp_x1_hi : Real.exp (5.276 * x₁) < 8.840 :=
    (Real.exp_le_exp.mpr (by linarith only [hx₁_lt])).trans_lt hbw1.2
  have hsig_x1_lo : (0.998 : ℝ) < sigmoidCoupling 10 (-0.25) x₁ := by
    rw [sigmoidCoupling_eq] at hsig_lo ⊢
    have hmono : Real.exp (-10 * (x₁ - -0.25)) ≤ Real.exp (-10 * (0.4126 - -0.25)) :=
      Real.exp_le_exp.mpr (by linarith only [hx₁_gt])
    have hpos1 : 0 < 1 + Real.exp (-10 * (x₁ - -0.25)) := by positivity
    have hpos2 : 0 < 1 + Real.exp (-10 * (0.4126 - -0.25)) := by positivity
    rw [lt_div_iff₀ hpos1]
    rw [lt_div_iff₀ hpos2] at hsig_lo
    nlinarith only [hmono, hsig_lo]
  have hsig_x1_hi : sigmoidCoupling 10 (-0.25) x₁ < 1 := sigmoidal_value_lt_one _ _ _
  have hder_nn : 0 ≤ sigmoidDerivR 10 (-0.25) x₁ := sigmoidDerivR_nonneg (by norm_num) _ _
  have hder_ub : sigmoidDerivR 10 (-0.25) x₁ < 0.015 := sigmoidal_deriv_ub_041 x₁ hx₁_Ioo
  have hxquad_lo : (0.31429 : ℝ) < x₁ * (2 - 3 * x₁) := by
    have : 0 < (0.4130 - x₁) * (x₁ + 0.4130 - 2 / 3) :=
      mul_pos (by linarith only [hx₁_lt]) (by linarith only [hx₁_gt])
    nlinarith only [this]
  have hxquad_hi : x₁ * (2 - 3 * x₁) < 0.31449 := by
    have : 0 < (x₁ - 0.4126) * (x₁ + 0.4126 - 2 / 3) :=
      mul_pos (by linarith only [hx₁_gt]) (by linarith only [hx₁_gt])
    nlinarith only [this]
  have hvs_nn : 0 ≤ 2 - x₁ := by linarith only [hx₁_lt]
  have hdiff_nn : 0 ≤ 0.001 * (2 - x₁) * sigmoidDerivR 10 (-0.25) x₁ := by positivity
  have hdiff_ub : 0.001 * (2 - x₁) * sigmoidDerivR 10 (-0.25) x₁ < (0.000024 : ℝ) := by
    have h1 : 0.001 * (2 - x₁) * sigmoidDerivR 10 (-0.25) x₁ <
        0.001 * (2 - x₁) * 0.015 := mul_lt_mul_of_pos_left hder_ub (by linarith only [hx₁_lt])
    linarith only [h1, hx₁_gt]
  have hSp_lo : (0.313 : ℝ) < sigmoidS 0.001 10 (-0.25) 2 x₁ 1 := by
    rw [sigmoidS_def, one_mul]; linarith only [hxquad_lo, hsig_x1_hi, hdiff_nn]
  have hSp_hi : sigmoidS 0.001 10 (-0.25) 2 x₁ 1 < 0.314 := by
    rw [sigmoidS_def, one_mul]; linarith only [hxquad_hi, hsig_x1_lo, hdiff_ub]
  have hSm_lo : (0.313 : ℝ) < sigmoidS 0.001 10 (-0.25) 2 x₁ (-1) := by
    rw [sigmoidS_def]; linarith only [hxquad_lo, hsig_x1_hi, hdiff_ub]
  have hSm_hi : sigmoidS 0.001 10 (-0.25) 2 x₁ (-1) < 0.314 := by
    rw [sigmoidS_def]; linarith only [hxquad_hi, hsig_x1_lo, hdiff_nn]
  have hδp_lo : (0.096 : ℝ) < delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ 1 := by
    simp only [delta4DSigmoid_def, DMLParams.paperDefault_def]
    linarith only [hexp_x1_lo, hSp_hi]
  have hδp_hi : delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ 1 < 0.098 := by
    simp only [delta4DSigmoid_def, DMLParams.paperDefault_def]
    linarith only [hexp_x1_hi, hSp_lo]
  have hδm_lo :
      (0.096 : ℝ) < delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ (-1) := by
    simp only [delta4DSigmoid_def, DMLParams.paperDefault_def]
    linarith only [hexp_x1_lo, hSm_hi]
  have hδm_hi : delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ (-1) < 0.098 := by
    simp only [delta4DSigmoid_def, DMLParams.paperDefault_def]
    linarith only [hexp_x1_hi, hSm_lo]
  have hτp_lo : (0.013 : ℝ) < tau4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ 1 := by
    simp only [tau4DSigmoid_def, DMLParams.paperDefault_def]; linarith only [hSp_lo]
  have hτp_hi : tau4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ 1 < 0.014 := by
    simp only [tau4DSigmoid_def, DMLParams.paperDefault_def]; linarith only [hSp_hi]
  have hτm_lo :
      (0.013 : ℝ) < tau4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ (-1) := by
    simp only [tau4DSigmoid_def, DMLParams.paperDefault_def]; linarith only [hSm_lo]
  have hτm_hi : tau4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ (-1) < 0.014 := by
    simp only [tau4DSigmoid_def, DMLParams.paperDefault_def]; linarith only [hSm_hi]
  exact ⟨⟨hSp_lo, hSp_hi⟩, ⟨hSm_lo, hSm_hi⟩, ⟨hδp_lo, hδp_hi⟩, ⟨hδm_lo, hδm_hi⟩,
    ⟨hτp_lo, hτp_hi⟩, ⟨hτm_lo, hτm_hi⟩⟩

private lemma paperDefault_sigmoid_001_witness :
    ∃ x₁ : ℝ, x₁ ∈ Ioo 0.4126 0.4130 ∧
      IsSymmEq4DSigmoid DMLParams.paperDefault 0.019 0.001 10 (-0.25) 2 x₁
        (yInf DMLParams.paperDefault x₁) ∧
      (dml4DSigmoidJacobian DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁).IsMatignonStable
        0.985 ∧
      ¬ (dml4DSigmoidJacobian DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁).IsMatignonStable
        0.99 ∧
      ¬ (dml4DSigmoidJacobian DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁).IsMatignonStable 1 ∧
      betaStar4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ ∈ Ioo 0.985 0.99 := by
  have hp := DMLParams.paperDefault_positive
  have hγ : 0 < DMLParams.paperDefault.γ := hp.2.2
  obtain ⟨x₁, hx₁_Ioo, hx₁eq⟩ := paperDefault_sigmoid_001_root
  obtain ⟨_, _, ⟨hδp_lo, hδp_hi⟩, ⟨hδm_lo, hδm_hi⟩, ⟨hτp_lo, hτp_hi⟩, ⟨hτm_lo, hτm_hi⟩⟩ :=
    paperDefault_sigmoid_001_bounds hx₁_Ioo
  have hsqrt_p_lo :
      (0.309 : ℝ) < Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ 1) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hδp_lo]
  have hsqrt_p_hi :
      Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ 1) < (0.314 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hδp_hi]
  have hsqrt_m_lo :
      (0.309 : ℝ) <
        Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ (-1)) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hδm_lo]
  have hsqrt_m_hi :
      Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ (-1)) <
        (0.314 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hδm_hi]
  have heq1 : IsSymmEq4DSigmoid DMLParams.paperDefault 0.019 0.001 10 (-0.25) 2 x₁
      (yInf DMLParams.paperDefault x₁) :=
    (isSymmEq4DSigmoid_iff_IInfSigmoid hγ.ne' _ _ _ _ _ _ _).mpr ⟨rfl, hx₁eq⟩
  have h1p : sigmoidS 0.001 10 (-0.25) 2 x₁ 1 <
      DMLParams.paperDefault.α * DMLParams.paperDefault.A *
        Real.exp (DMLParams.paperDefault.α * x₁) / DMLParams.paperDefault.γ :=
    (delta4DSigmoid_pos_iff hγ _ _ _ _ _ _).mp (by linarith only [hδp_lo])
  have h1m : sigmoidS 0.001 10 (-0.25) 2 x₁ (-1) <
      DMLParams.paperDefault.α * DMLParams.paperDefault.A *
        Real.exp (DMLParams.paperDefault.α * x₁) / DMLParams.paperDefault.γ :=
    (delta4DSigmoid_pos_iff hγ _ _ _ _ _ _).mp (by linarith only [hδm_lo])
  have h2p : DMLParams.paperDefault.γ ≤ sigmoidS 0.001 10 (-0.25) 2 x₁ 1 := by
    have h := hτp_lo
    rw [tau4DSigmoid_def] at h
    linarith only [h]
  have h2m : DMLParams.paperDefault.γ ≤ sigmoidS 0.001 10 (-0.25) 2 x₁ (-1) := by
    have h := hτm_lo
    rw [tau4DSigmoid_def] at h
    linarith only [h]
  have hstab_985 :
      (dml4DSigmoidJacobian DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁).IsMatignonStable
        0.985 := by
    rw [isMatignonStable_dml4DSigmoidJacobian_iff,
      Matrix.isMatignonStable_fin_two_iff _ ⟨by norm_num, by norm_num⟩,
      Matrix.isMatignonStable_fin_two_iff _ ⟨by norm_num, by norm_num⟩,
      trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock,
      trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock]
    have hcos := cos_04925pi_gt
    have hp_rhs :
        (0.014 : ℝ) <
          2 * Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ 1) *
            Real.cos (0.985 * Real.pi / 2) := by
      have h1 : (0.014 : ℝ) < 2 * 0.309 * 0.023 := by norm_num
      have h2 :
          (2 : ℝ) * 0.309 * 0.023 <
            2 * Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ 1) *
              Real.cos (0.985 * Real.pi / 2) := by
        gcongr
      exact h1.trans h2
    have hm_rhs :
        (0.014 : ℝ) <
          2 * Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ (-1)) *
            Real.cos (0.985 * Real.pi / 2) := by
      have h1 : (0.014 : ℝ) < 2 * 0.309 * 0.023 := by norm_num
      have h2 :
          (2 : ℝ) * 0.309 * 0.023 <
            2 * Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ (-1)) *
              Real.cos (0.985 * Real.pi / 2) := by
        gcongr
      exact h1.trans h2
    exact ⟨⟨by linarith only [hδp_lo], hτp_hi.trans hp_rhs⟩,
      ⟨by linarith only [hδm_lo], hτm_hi.trans hm_rhs⟩⟩
  have hnot_99 :
      ¬ (dml4DSigmoidJacobian DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁).IsMatignonStable
          0.99 := by
    rw [isMatignonStable_dml4DSigmoidJacobian_iff,
      Matrix.isMatignonStable_fin_two_iff _ ⟨by norm_num, by norm_num⟩,
      trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock]
    rintro ⟨⟨_, hlt⟩, _⟩
    have hcos := cos_0495pi_lt_sig
    have hcos_nn : 0 ≤ Real.cos (0.99 * Real.pi / 2) := cos_0495pi_nonneg
    have h1 :
        2 * Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ 1) *
            Real.cos (0.99 * Real.pi / 2) ≤ 2 * 0.314 * 0.016 := by
      gcongr
    have h2 : (2 : ℝ) * 0.314 * 0.016 < 0.013 := by norm_num
    linarith only [hτp_lo, hlt, h1, h2]
  have hnot_1 :
      ¬ (dml4DSigmoidJacobian DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁).IsMatignonStable 1 := by
    rw [isMatignonStable_dml4DSigmoidJacobian_iff,
      Matrix.isMatignonStable_fin_two_iff _ ⟨by norm_num, by norm_num⟩,
      trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock]
    rintro ⟨⟨_, hlt⟩, _⟩
    have hpi2 : Real.cos (1 * Real.pi / 2) = 0 := by simp [Real.cos_pi_div_two]
    rw [hpi2, mul_zero] at hlt
    linarith only [hτp_lo, hlt]
  have hβ_lo : (0.985 : ℝ) < betaStar4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ := by
    rw [← (betaStar4DSigmoid_iff hγ _ _ _ _ _ h1p h1m h2p h2m).2 0.985
      ⟨by norm_num, by norm_num⟩]
    exact hstab_985
  have hβ_le : betaStar4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ ≤ 0.99 := by
    by_contra hlt
    exact hnot_99
      (((betaStar4DSigmoid_iff hγ _ _ _ _ _ h1p h1m h2p h2m).2 0.99
        ⟨by norm_num, by norm_num⟩).mpr (not_le.mp hlt))
  have hβ_lt : betaStar4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ < 0.99 := by
    rcases eq_or_lt_of_le hβ_le with heq | hlt
    · exfalso
      have hmin := min_choice
        (matignonCriticalOrder
          (tau4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ (-1))
          (delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ (-1)))
        (matignonCriticalOrder
          (tau4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ 1)
          (delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ 1))
      rw [← betaStar4DSigmoid_def] at hmin
      rcases hmin with hm | hp
      · have hmul : (2 : ℝ) *
            Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ (-1)) *
            0.016 < tau4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ (-1) := by
          linarith only [hτm_lo, hsqrt_m_hi]
        have hlt2 : tau4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ (-1) <
            2 * Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ (-1)) := by
          linarith only [hτm_hi, hsqrt_m_lo]
        exact criticalOrder_ne_of_bounds (by linarith only [hδm_lo]) (by linarith only [hτm_lo])
          cos_0495pi_lt_sig hlt2 hmul (hm.symm.trans heq)
      · have hmul : (2 : ℝ) *
            Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ 1) *
            0.016 < tau4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ 1 := by
          linarith only [hτp_lo, hsqrt_p_hi]
        have hlt2 : tau4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ 1 <
            2 * Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ 1) := by
          linarith only [hτp_hi, hsqrt_p_lo]
        exact criticalOrder_ne_of_bounds (by linarith only [hδp_lo]) (by linarith only [hτp_lo])
          cos_0495pi_lt_sig hlt2 hmul (hp.symm.trans heq)
    · exact hlt
  exact ⟨x₁, hx₁_Ioo, heq1, hstab_985, hnot_99, hnot_1, ⟨hβ_lo, hβ_lt⟩⟩

private lemma paperDefault_sigmoid_0001_root :
    ∃ x₂ : ℝ, x₂ ∈ Ioo 0.4081 0.4084 ∧
      IInfSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ = 0.019 := by
  have hcont := continuous_IInfSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2
  have hb2 := exp_bounds_sigmoidal_0001
  have hsig_4081_gt : (0.99 : ℝ) < sigmoidCoupling 10 (-0.25) 0.4081 := by
    rw [sigmoidCoupling_eq]
    have harg : -10 * (0.4081 - -0.25 : ℝ) ≤ -6.581 := by norm_num
    have hexp : Real.exp (-10 * (0.4081 - -0.25 : ℝ)) < 0.002 :=
      (Real.exp_le_exp.mpr harg).trans_lt exp_neg_6581_lt
    have hpos : 0 < 1 + Real.exp (-10 * (0.4081 - -0.25 : ℝ)) := by positivity
    rw [lt_div_iff₀ hpos]
    linarith only [hexp]
  have hlo : IInfSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 0.4081 < 0.019 := by
    have hexp_hi : Real.exp (5.276 * 0.4081) < 8.613 := hb2.1
    have hsc_val : (0.00015759 : ℝ) <
        0.0001 * (2 - 0.4081) * sigmoidCoupling 10 (-0.25) 0.4081 := by
      nlinarith only [hsig_4081_gt]
    have hdiv_hi : 0.0041 * Real.exp (5.276 * 0.4081) / 0.3 < 0.117715 := by
      rw [div_lt_iff₀ (by norm_num)]
      linarith only [hexp_hi]
    simp only [IInfSigmoid_def, IInf_def, DMLParams.paperDefault_def]
    linarith only [hdiv_hi, hsc_val]
  have hhi : 0.019 < IInfSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 0.4084 := by
    have hexp_lo : (8.622 : ℝ) < Real.exp (5.276 * 0.4084) := hb2.2
    have hs := sigmoidal_value_lt_one 10 (-0.25) 0.4084
    have hsc_val : 0.0001 * (2 - 0.4084) * sigmoidCoupling 10 (-0.25) 0.4084 < 0.0001592 := by
      nlinarith only [hs]
    have hdiv_lo : (0.117833 : ℝ) < 0.0041 * Real.exp (5.276 * 0.4084) / 0.3 := by
      rw [lt_div_iff₀ (by norm_num)]
      linarith only [hexp_lo]
    simp only [IInfSigmoid_def, IInf_def, DMLParams.paperDefault_def]
    linarith only [hdiv_lo, hsc_val]
  obtain ⟨x₂, hx₂Icc, hx₂eq⟩ := intermediate_value_Icc (by norm_num : (0.4081 : ℝ) ≤ 0.4084)
    (hcont.continuousOn.mono (subset_univ _)) ⟨hlo.le, hhi.le⟩
  have hx₂_Ioo : x₂ ∈ Ioo 0.4081 0.4084 :=
    ⟨lt_of_le_of_ne hx₂Icc.1 fun h ↦ by
        have hx := congrArg (IInfSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2) h
        linarith only [hlo, hx, hx₂eq],
     lt_of_le_of_ne hx₂Icc.2 fun h ↦ by
        have hx := congrArg (IInfSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2) h
        linarith only [hhi, hx, hx₂eq]⟩
  exact ⟨x₂, hx₂_Ioo, hx₂eq⟩

private lemma paperDefault_sigmoid_0001_bounds {x₂ : ℝ} (hx₂_Ioo : x₂ ∈ Ioo 0.4081 0.4084) :
    sigmoidS 0.0001 10 (-0.25) 2 x₂ 1 ∈ Ioo 0.3163 0.3165 ∧
      sigmoidS 0.0001 10 (-0.25) 2 x₂ (-1) ∈ Ioo 0.3163 0.3165 ∧
      delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ 1 ∈ Ioo 0.091 0.092 ∧
      delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ (-1) ∈ Ioo 0.091 0.092 ∧
      tau4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ 1 ∈ Ioo 0.0163 0.0165 ∧
      tau4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ (-1) ∈ Ioo 0.0163 0.0165 := by
  have hx₂_gt : (0.4081 : ℝ) < x₂ := hx₂_Ioo.1
  have hx₂_lt : x₂ < 0.4084 := hx₂_Ioo.2
  have hexp_x2_lo : (8.610 : ℝ) < Real.exp (5.276 * x₂) :=
    exp_bounds_sigmoidal_0001_lo.trans_le (Real.exp_le_exp.mpr (by linarith only [hx₂_gt]))
  have hexp_x2_hi : Real.exp (5.276 * x₂) < 8.629 :=
    (Real.exp_le_exp.mpr (by linarith only [hx₂_lt])).trans_lt exp_bounds_sigmoidal_0001_hi
  have hder_nn : 0 ≤ sigmoidDerivR 10 (-0.25) x₂ := sigmoidDerivR_nonneg (by norm_num) _ _
  have hder_ub : sigmoidDerivR 10 (-0.25) x₂ < 0.02 := by
    rw [sigmoidDerivR_def]
    have hexp : Real.exp (-10 * (x₂ - -0.25)) < 0.002 :=
      (Real.exp_le_exp.mpr (by linarith only [hx₂_gt])).trans_lt exp_neg_6581_lt
    have hden : (1 : ℝ) ≤ (1 + Real.exp (-10 * (x₂ - -0.25))) ^ 2 := by
      have : 0 ≤ Real.exp (-10 * (x₂ - -0.25)) := (Real.exp_pos _).le
      nlinarith only [this]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [hexp, hden]
  have hsig_x2_lt : sigmoidCoupling 10 (-0.25) x₂ < 1 := sigmoidal_value_lt_one 10 (-0.25) x₂
  have hsig_x2_gt : (0.99 : ℝ) < sigmoidCoupling 10 (-0.25) x₂ := by
    have hsig_4081_gt : (0.99 : ℝ) < sigmoidCoupling 10 (-0.25) 0.4081 := by
      rw [sigmoidCoupling_eq]
      have harg : -10 * (0.4081 - -0.25 : ℝ) ≤ -6.581 := by norm_num
      have hexp : Real.exp (-10 * (0.4081 - -0.25 : ℝ)) < 0.002 :=
        (Real.exp_le_exp.mpr harg).trans_lt exp_neg_6581_lt
      have hpos : 0 < 1 + Real.exp (-10 * (0.4081 - -0.25 : ℝ)) := by positivity
      rw [lt_div_iff₀ hpos]
      linarith only [hexp]
    rw [sigmoidCoupling_eq] at hsig_4081_gt ⊢
    have hmono : Real.exp (-10 * (x₂ - -0.25)) ≤ Real.exp (-10 * (0.4081 - -0.25)) :=
      Real.exp_le_exp.mpr (by linarith only [hx₂_gt])
    have hpos1 : 0 < 1 + Real.exp (-10 * (x₂ - -0.25)) := by positivity
    have hpos2 : 0 < 1 + Real.exp (-10 * (0.4081 - -0.25)) := by positivity
    rw [lt_div_iff₀ hpos1]
    rw [lt_div_iff₀ hpos2] at hsig_4081_gt
    nlinarith only [hmono, hsig_4081_gt]
  have hxquad_lo : (0.31642 : ℝ) < x₂ * (2 - 3 * x₂) := by
    have : 0 < (0.4084 - x₂) * (x₂ + 0.4084 - 2 / 3) :=
      mul_pos (by linarith only [hx₂_lt]) (by linarith only [hx₂_gt])
    nlinarith only [this]
  have hxquad_hi : x₂ * (2 - 3 * x₂) < 0.31657 := by
    have : 0 < (x₂ - 0.4081) * (x₂ + 0.4081 - 2 / 3) :=
      mul_pos (by linarith only [hx₂_gt]) (by linarith only [hx₂_gt])
    nlinarith only [this]
  have hvs_nn : 0 ≤ 2 - x₂ := by linarith only [hx₂_lt]
  have hdiff_nn : 0 ≤ 0.0001 * (2 - x₂) * sigmoidDerivR 10 (-0.25) x₂ := by positivity
  have hdiff_ub : 0.0001 * (2 - x₂) * sigmoidDerivR 10 (-0.25) x₂ < 0.0000032 := by
    have h1 : 0.0001 * (2 - x₂) * sigmoidDerivR 10 (-0.25) x₂ <
        0.0001 * (2 - x₂) * 0.02 := mul_lt_mul_of_pos_left hder_ub (by linarith only [hx₂_lt])
    linarith only [h1, hx₂_gt]
  have hSp_lo : (0.3163 : ℝ) < sigmoidS 0.0001 10 (-0.25) 2 x₂ 1 := by
    rw [sigmoidS_def, one_mul]; linarith only [hxquad_lo, hsig_x2_lt, hdiff_nn]
  have hSp_hi : sigmoidS 0.0001 10 (-0.25) 2 x₂ 1 < 0.3165 := by
    rw [sigmoidS_def, one_mul]; linarith only [hxquad_hi, hsig_x2_gt, hdiff_ub]
  have hSm_lo : (0.3163 : ℝ) < sigmoidS 0.0001 10 (-0.25) 2 x₂ (-1) := by
    rw [sigmoidS_def]; linarith only [hxquad_lo, hsig_x2_lt, hdiff_ub]
  have hSm_hi : sigmoidS 0.0001 10 (-0.25) 2 x₂ (-1) < 0.3165 := by
    rw [sigmoidS_def]; linarith only [hxquad_hi, hsig_x2_gt, hdiff_nn]
  have hδp_lo : (0.091 : ℝ) < delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ 1 := by
    simp only [delta4DSigmoid_def, DMLParams.paperDefault_def]
    linarith only [hexp_x2_lo, hSp_hi]
  have hδp_hi : delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ 1 < 0.092 := by
    simp only [delta4DSigmoid_def, DMLParams.paperDefault_def]
    linarith only [hexp_x2_hi, hSp_lo]
  have hδm_lo :
      (0.091 : ℝ) < delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ (-1) := by
    simp only [delta4DSigmoid_def, DMLParams.paperDefault_def]
    linarith only [hexp_x2_lo, hSm_hi]
  have hδm_hi : delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ (-1) < 0.092 := by
    simp only [delta4DSigmoid_def, DMLParams.paperDefault_def]
    linarith only [hexp_x2_hi, hSm_lo]
  have hτp_lo : (0.0163 : ℝ) < tau4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ 1 := by
    simp only [tau4DSigmoid_def, DMLParams.paperDefault_def]; linarith only [hSp_lo]
  have hτp_hi : tau4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ 1 < 0.0165 := by
    simp only [tau4DSigmoid_def, DMLParams.paperDefault_def]; linarith only [hSp_hi]
  have hτm_lo :
      (0.0163 : ℝ) < tau4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ (-1) := by
    simp only [tau4DSigmoid_def, DMLParams.paperDefault_def]; linarith only [hSm_lo]
  have hτm_hi : tau4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ (-1) < 0.0165 := by
    simp only [tau4DSigmoid_def, DMLParams.paperDefault_def]; linarith only [hSm_hi]
  exact ⟨⟨hSp_lo, hSp_hi⟩, ⟨hSm_lo, hSm_hi⟩, ⟨hδp_lo, hδp_hi⟩, ⟨hδm_lo, hδm_hi⟩,
    ⟨hτp_lo, hτp_hi⟩, ⟨hτm_lo, hτm_hi⟩⟩

private lemma paperDefault_sigmoid_0001_witness :
    ∃ x₂ : ℝ, x₂ ∈ Ioo 0.4081 0.4084 ∧
      IsSymmEq4DSigmoid DMLParams.paperDefault 0.019 0.0001 10 (-0.25) 2 x₂
        (yInf DMLParams.paperDefault x₂) ∧
      (dml4DSigmoidJacobian DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂).IsMatignonStable
        0.98 ∧
      ¬ (dml4DSigmoidJacobian DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂).IsMatignonStable
        0.985 ∧
      ¬ (dml4DSigmoidJacobian DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂).IsMatignonStable 1 ∧
      betaStar4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ ∈ Ioo 0.98 0.985 := by
  have hp := DMLParams.paperDefault_positive
  have hγ : 0 < DMLParams.paperDefault.γ := hp.2.2
  obtain ⟨x₂, hx₂_Ioo, hx₂eq⟩ := paperDefault_sigmoid_0001_root
  obtain ⟨_, _, ⟨hδp_lo, hδp_hi⟩, ⟨hδm_lo, hδm_hi⟩, ⟨hτp_lo, hτp_hi⟩, ⟨hτm_lo, hτm_hi⟩⟩ :=
    paperDefault_sigmoid_0001_bounds hx₂_Ioo
  have hsqrt_p_lo :
      (0.301 : ℝ) < Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ 1) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hδp_lo]
  have hsqrt_p_hi :
      Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ 1) < (0.304 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hδp_hi]
  have hsqrt_m_lo :
      (0.301 : ℝ) <
        Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ (-1)) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith only [hδm_lo]
  have hsqrt_m_hi :
      Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ (-1)) <
        (0.304 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [hδm_hi]
  have heq2 : IsSymmEq4DSigmoid DMLParams.paperDefault 0.019 0.0001 10 (-0.25) 2 x₂
      (yInf DMLParams.paperDefault x₂) :=
    (isSymmEq4DSigmoid_iff_IInfSigmoid hγ.ne' _ _ _ _ _ _ _).mpr ⟨rfl, hx₂eq⟩
  have h1p : sigmoidS 0.0001 10 (-0.25) 2 x₂ 1 <
      DMLParams.paperDefault.α * DMLParams.paperDefault.A *
        Real.exp (DMLParams.paperDefault.α * x₂) / DMLParams.paperDefault.γ :=
    (delta4DSigmoid_pos_iff hγ _ _ _ _ _ _).mp (by linarith only [hδp_lo])
  have h1m : sigmoidS 0.0001 10 (-0.25) 2 x₂ (-1) <
      DMLParams.paperDefault.α * DMLParams.paperDefault.A *
        Real.exp (DMLParams.paperDefault.α * x₂) / DMLParams.paperDefault.γ :=
    (delta4DSigmoid_pos_iff hγ _ _ _ _ _ _).mp (by linarith only [hδm_lo])
  have h2p : DMLParams.paperDefault.γ ≤ sigmoidS 0.0001 10 (-0.25) 2 x₂ 1 := by
    have h := hτp_lo
    rw [tau4DSigmoid_def] at h
    linarith only [h]
  have h2m : DMLParams.paperDefault.γ ≤ sigmoidS 0.0001 10 (-0.25) 2 x₂ (-1) := by
    have h := hτm_lo
    rw [tau4DSigmoid_def] at h
    linarith only [h]
  have hstab_98 :
      (dml4DSigmoidJacobian DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂).IsMatignonStable
        0.98 := by
    rw [isMatignonStable_dml4DSigmoidJacobian_iff,
      Matrix.isMatignonStable_fin_two_iff _ ⟨by norm_num, by norm_num⟩,
      Matrix.isMatignonStable_fin_two_iff _ ⟨by norm_num, by norm_num⟩,
      trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock,
      trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock]
    have hcos := cos_049pi_gt_sig
    have hp_rhs :
        (0.0165 : ℝ) <
          2 * Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ 1) *
            Real.cos (0.98 * Real.pi / 2) := by
      have h1 : (0.0165 : ℝ) < 2 * 0.301 * 0.030 := by norm_num
      have h2 :
          (2 : ℝ) * 0.301 * 0.030 <
            2 * Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ 1) *
              Real.cos (0.98 * Real.pi / 2) := by
        gcongr
      exact h1.trans h2
    have hm_rhs :
        (0.0165 : ℝ) <
          2 * Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ (-1)) *
            Real.cos (0.98 * Real.pi / 2) := by
      have h1 : (0.0165 : ℝ) < 2 * 0.301 * 0.030 := by norm_num
      have h2 :
          (2 : ℝ) * 0.301 * 0.030 <
            2 * Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ (-1)) *
              Real.cos (0.98 * Real.pi / 2) := by
        gcongr
      exact h1.trans h2
    exact ⟨⟨by linarith only [hδp_lo], hτp_hi.trans hp_rhs⟩,
      ⟨by linarith only [hδm_lo], hτm_hi.trans hm_rhs⟩⟩
  have hnot_985 :
      ¬ (dml4DSigmoidJacobian DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂).IsMatignonStable
          0.985 := by
    rw [isMatignonStable_dml4DSigmoidJacobian_iff,
      Matrix.isMatignonStable_fin_two_iff _ ⟨by norm_num, by norm_num⟩,
      trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock]
    rintro ⟨⟨_, hlt⟩, _⟩
    have hcos := cos_04925pi_lt
    have hcos_nn : 0 ≤ Real.cos (0.985 * Real.pi / 2) := cos_04925pi_nonneg
    have h1 :
        2 * Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ 1) *
            Real.cos (0.985 * Real.pi / 2) ≤ 2 * 0.304 * 0.024 := by
      gcongr
    have h2 : (2 : ℝ) * 0.304 * 0.024 < 0.0163 := by norm_num
    linarith only [hτp_lo, hlt, h1, h2]
  have hnot_1 :
      ¬ (dml4DSigmoidJacobian DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂).IsMatignonStable
          1 := by
    rw [isMatignonStable_dml4DSigmoidJacobian_iff,
      Matrix.isMatignonStable_fin_two_iff _ ⟨by norm_num, by norm_num⟩,
      trace_dml4DSigmoidReducedBlock, det_dml4DSigmoidReducedBlock]
    rintro ⟨⟨_, hlt⟩, _⟩
    have hpi2 : Real.cos (1 * Real.pi / 2) = 0 := by simp [Real.cos_pi_div_two]
    rw [hpi2, mul_zero] at hlt
    linarith only [hτp_lo, hlt]
  have hβ_lo :
      (0.98 : ℝ) < betaStar4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ := by
    rw [← (betaStar4DSigmoid_iff hγ _ _ _ _ _ h1p h1m h2p h2m).2 0.98
      ⟨by norm_num, by norm_num⟩]
    exact hstab_98
  have hβ_le :
      betaStar4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ ≤ 0.985 := by
    by_contra hlt
    exact hnot_985
      (((betaStar4DSigmoid_iff hγ _ _ _ _ _ h1p h1m h2p h2m).2 0.985
        ⟨by norm_num, by norm_num⟩).mpr (not_le.mp hlt))
  have hβ_lt :
      betaStar4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ < 0.985 := by
    rcases eq_or_lt_of_le hβ_le with heq | hlt
    · exfalso
      have hmin := min_choice
        (matignonCriticalOrder
          (tau4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ (-1))
          (delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ (-1)))
        (matignonCriticalOrder
          (tau4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ 1)
          (delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ 1))
      rw [← betaStar4DSigmoid_def] at hmin
      rcases hmin with hm | hp
      · have hmul : (2 : ℝ) *
            Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ (-1)) *
            0.024 < tau4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ (-1) := by
          linarith only [hτm_lo, hsqrt_m_hi]
        have hlt2 : tau4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ (-1) <
            2 * Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ (-1)) := by
          linarith only [hτm_hi, hsqrt_m_lo]
        exact criticalOrder_ne_of_bounds (by linarith only [hδm_lo]) (by linarith only [hτm_lo])
          cos_04925pi_lt hlt2 hmul (hm.symm.trans heq)
      · have hmul : (2 : ℝ) *
            Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ 1) *
            0.024 < tau4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ 1 := by
          linarith only [hτp_lo, hsqrt_p_hi]
        have hlt2 : tau4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ 1 <
            2 * Real.sqrt (delta4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ 1) := by
          linarith only [hτp_hi, hsqrt_p_lo]
        exact criticalOrder_ne_of_bounds (by linarith only [hδp_lo]) (by linarith only [hτp_lo])
          cos_04925pi_lt hlt2 hmul (hp.symm.trans heq)
    · exact hlt
  exact ⟨x₂, hx₂_Ioo, heq2, hstab_98, hnot_985, hnot_1, ⟨hβ_lo, hβ_lt⟩⟩

/-- Numerical sigmoidal dimer verification (`main.tex:692-758`, Figures 10–14): under
`\eqref{eq:param}`, `I = 0.019`, `v_s = 2`, `λ = 10`, `q = -0.25`:
- For `σ = 0.001`, there exists a symmetric equilibrium `(x₁, yInf x₁, x₁, yInf x₁)` with
  `x₁ ∈ (0.4126, 0.4130)` satisfying `betaStar4DSigmoid ∈ (0.985, 0.990)` (Matignon-stable at
  `β = 0.985`, unstable at `β = 0.99` and `β = 1`).
- For `σ = 0.0001`, there exists a symmetric equilibrium `(x₂, yInf x₂, x₂, yInf x₂)` with
  `x₂ ∈ (0.4081, 0.4084)` satisfying `betaStar4DSigmoid ∈ (0.980, 0.985)` (Matignon-stable at
  `β = 0.98`, unstable at `β = 0.985` and `β = 1`). -/
theorem paperDefault_dimer_sigmoid_hopf_at_I_0019 :
    (∃ x₁ : ℝ, x₁ ∈ Ioo 0.4126 0.4130 ∧
      IsSymmEq4DSigmoid DMLParams.paperDefault 0.019 0.001 10 (-0.25) 2 x₁
        (yInf DMLParams.paperDefault x₁) ∧
      (dml4DSigmoidJacobian DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁).IsMatignonStable
        0.985 ∧
      ¬ (dml4DSigmoidJacobian DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁).IsMatignonStable
        0.99 ∧
      ¬ (dml4DSigmoidJacobian DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁).IsMatignonStable 1 ∧
      betaStar4DSigmoid DMLParams.paperDefault 0.001 10 (-0.25) 2 x₁ ∈ Ioo 0.985 0.99) ∧
    (∃ x₂ : ℝ, x₂ ∈ Ioo 0.4081 0.4084 ∧
      IsSymmEq4DSigmoid DMLParams.paperDefault 0.019 0.0001 10 (-0.25) 2 x₂
        (yInf DMLParams.paperDefault x₂) ∧
      (dml4DSigmoidJacobian DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂).IsMatignonStable
        0.98 ∧
      ¬ (dml4DSigmoidJacobian DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂).IsMatignonStable
        0.985 ∧
      ¬ (dml4DSigmoidJacobian DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂).IsMatignonStable 1 ∧
      betaStar4DSigmoid DMLParams.paperDefault 0.0001 10 (-0.25) 2 x₂ ∈ Ioo 0.98 0.985) :=
  ⟨paperDefault_sigmoid_001_witness, paperDefault_sigmoid_0001_witness⟩

end SigmoidNumericalVerification

end Papers.arxiv_2502_17798
