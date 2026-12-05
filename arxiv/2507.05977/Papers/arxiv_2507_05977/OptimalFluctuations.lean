module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, Pavel V. Sasorov,
   "Fractional Brownian Motion with Negative Hurst Exponent", arXiv:2507.05977 (v1),
   https://arxiv.org/abs/2507.05977. Original paper copyright (c) 2025-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2507_05977.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Optimal Fluctuations of the Gaussian-Smoothed Extended Fractional Brownian Motion

This module formalizes Section 3 (`\label{OFM}`, "Optimal fluctuations of the smoothed extended
fBm") of Meerson and Sasorov (`arXiv:2507.05977v1`), establishing the exact optimal fluctuation
method (OFM) paths, Lagrange multiplier, short- and long-time asymptotics, Gaussian action,
reproducing-kernel Hilbert space (RKHS) variational optimality, and smoothed optimal trajectory
for Hurst exponent `-1 / 2 < H < 0`.

## Main declarations

* `integral_gaussianFilter_mul_bareFbmKernel`: exact Gaussian-filter convolution identity
  `\lambda \int_{-\infty}^\infty g_\Delta(t') \kappa(t - t')\,dt' = x_\lambda(t)`
  (Eq. (33), `\label{xlambdadirect}`).
* `integral_gaussianFilter_mul_bareOptimalPathOfMultiplier_eq_sin`,
  `integral_gaussianFilter_mul_bareOptimalPathOfMultiplier_eq_gamma`,
  `integral_gaussianFilter_mul_bareOptimalPathOfMultiplier`: both exact closed forms of
  `\int_{-\infty}^\infty g_\Delta(t) x_\lambda(t)\,dt` (Eq. (34), `\label{intX}`).
* `bareOptimalPathOfMultiplier_optimalLagrangeMultiplier`,
  `integral_gaussianFilter_mul_bareOptimalPath`: specialization at `\lambda = \lambda(X)`
  giving `x(t)` and verification of the conditioning constraint
  `\int_{-\infty}^\infty g_\Delta(t) x(t)\,dt = X` (Eqs. (29), (35)–(36), `\label{X}`,
  `\label{lambdavsX}`, `\label{xopt}`).
* `rkhs_action_minimizer`, `rkhs_optimalAction_eq`: Hilbert-space / RKHS orthogonal
  decomposition and strict variational minimality of
  `x_0 = (X / \langle\varphi,\varphi\rangle) \varphi`
  for the Gaussian action `(1 / 2) \langle x, x \rangle` under `\langle x, \varphi \rangle = X`
  (Eqs. (26)–(32), (39)–(41)).
* `bareOptimalPath_zero`, `bareOptimalPath_even`, `hasDerivAt_bareOptimalPath_zero`,
  `deriv_bareOptimalPath_zero`, `bareOptimalPath_sub_quadratic_isBigO`, `bareOptimalPath_le_zero`,
  `tendsto_bareOptimalPath_div_asymp_atTop`, `tendsto_bareOptimalPath_div_asymp_atBot`,
  `tendsto_bareOptimalPath_atTop`, `tendsto_bareOptimalPath_atBot`: short-time quadratic
  expansion, `\Delta`-independent peak maximum at `t = 0`, and algebraic `(|t|/\Delta)^{2H}`
  long-time tails verifying `x(t \to \pm\infty) = 0` (Eqs. (28), (37), `\label{BCs}`,
  `\label{asympx}`).
* `hasDerivAt_optimalAction`, `deriv_optimalAction`, `integral_optimalLagrangeMultiplier`,
  `optimalAction_eq_sq_div_two_variance`: conjugate derivative shortcut `dS/dX = \lambda(X)`,
  integral evaluation `S = \int_0^X \lambda(x)\,dx`, and exact variance consistency
  `S(X, H, \Delta) = X^2 / (2 \mathrm{Var}(H, \Delta))` (Eqs. (31), (38), `\label{shortcut}`,
  `\label{actionm=2}`).
* `integral_gaussianFilter_mul_bareOptimalPath_eq_smoothedOptimalPath`,
  `smoothedOptimalPath_zero`, `smoothedOptimalPath_even`,
  `smoothedOptimalPath_div_zero_eq_smoothedFbmAutocorr_div_zero`: convolution formula for the
  smoothed optimal path `x_\Delta(t)` and exact coincidence of `x_\Delta(t) / x_\Delta(0)` with
  the normalized autocorrelation `\kappa_\Delta(t) / \kappa_\Delta(0)` (Eq. (42),
  `\label{xdeltaopt}`).

## Source correspondence

* `MS_JSTAT_revision2.tex` (`arXiv:2507.05977v1`, Section 3):
  - Eqs. (26)–(30) (`\label{gaussactiondirect}`, `\label{inversekerneldef}`, `\label{BCs}`,
    `\label{X}`, `\label{modified}`): `rkhs_action_minimizer`,
    `integral_gaussianFilter_mul_bareOptimalPath`, `tendsto_bareOptimalPath_atTop`,
    `tendsto_bareOptimalPath_atBot`.
  - Eqs. (33)–(36) (`\label{xlambdadirect}`, `\label{intX}`, `\label{lambdavsX}`, `\label{xopt}`):
    `integral_gaussianFilter_mul_bareFbmKernel`,
    `integral_gaussianFilter_mul_bareOptimalPathOfMultiplier`,
    `bareOptimalPathOfMultiplier_optimalLagrangeMultiplier`.
  - Eq. (37) (`\label{asympx}`): `bareOptimalPath_zero`, `hasDerivAt_bareOptimalPath_zero`,
    `bareOptimalPath_sub_quadratic_isBigO`, `bareOptimalPath_le_zero`,
    `tendsto_bareOptimalPath_div_asymp_atTop`, `tendsto_bareOptimalPath_div_asymp_atBot`.
  - Eqs. (31), (38) (`\label{shortcut}`, `\label{actionm=2}`): `hasDerivAt_optimalAction`,
    `integral_optimalLagrangeMultiplier`, `optimalAction_eq_sq_div_two_variance`,
    `rkhs_optimalAction_eq`.
  - Eqs. (39)–(42) (`\label{regcondition}`, `\label{ELdirect2}`, `\label{xlambdadirect1}`,
    `\label{xdeltaopt}`): `integral_gaussianFilter_mul_bareOptimalPath_eq_smoothedOptimalPath`,
    `smoothedOptimalPath_zero`, `smoothedOptimalPath_div_zero_eq_smoothedFbmAutocorr_div_zero`.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Polynomial Real Set Topology
open scoped ContDiff InnerProductSpace Interval Nat

namespace Papers.arxiv_2507_05977

/-! ### Private Special-Function and Gaussian Convolution Helpers -/

private lemma half_add_natCast_ne_zero (n : ℕ) : (1 / 2 : ℝ) + n ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma hasSum_real_kummerM (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    HasSum (fun n : ℕ ↦
      (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n)
      (Real.kummerM a b x) := by
  have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hb n
  have hC := Complex.hasSum_kummerM (a : ℂ) hbC (x : ℂ)
  rw [Real.complex_kummerM_ofReal] at hC
  have hre := Complex.reCLM.hasSum hC
  refine hre.congr_fun fun n ↦ ?_
  have hap : ∀ (c : ℝ) (k : ℕ), (ascPochhammer ℂ k).eval (c : ℂ) =
      (((ascPochhammer ℝ k).eval c : ℝ) : ℂ) := by
    intro c k
    induction k with
    | zero => simp
    | succ m ih => simp [ascPochhammer_succ_eval, ih]
  simp only [Complex.reCLM_apply, hap]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma ascPochhammer_half_mul_two_pow (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * n) * (n ! : ℝ) = ((2 * n)! : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk1 : (1 / 2 : ℝ) + (k : ℝ) = ((2 * k + 1 : ℕ) : ℝ) / 2 := by
      push_cast; ring
    have hk2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [ascPochhammer_succ_eval, hk1, hk2, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    have hpow : (2 : ℝ) ^ (2 * k + 1 + 1) = (2 : ℝ) ^ (2 * k) * 4 := by
      rw [pow_add, pow_add]; ring
    rw [hpow]
    calc (ascPochhammer ℝ k).eval (1 / 2 : ℝ) * (((2 * (k : ℝ) + 1) / 2)) *
          ((2 : ℝ) ^ (2 * k) * 4) * (((k : ℝ) + 1) * (k ! : ℝ))
        = ((ascPochhammer ℝ k).eval (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * k) * (k ! : ℝ)) *
            (2 * (2 * (k : ℝ) + 1) * ((k : ℝ) + 1)) := by ring
      _ = ((2 * k)! : ℝ) * (2 * (2 * (k : ℝ) + 1) * ((k : ℝ) + 1)) := by rw [ih]
      _ = (2 * (k : ℝ) + 1 + 1) * ((2 * (k : ℝ) + 1) * ((2 * k)! : ℝ)) := by ring

private lemma hasSum_real_exp (y : ℝ) :
    HasSum (fun k : ℕ ↦ y ^ k / (k ! : ℝ)) (Real.exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp y

private lemma hasSum_cosh_even (y : ℝ) :
    HasSum (fun n : ℕ ↦ y ^ (2 * n) / ((2 * n)! : ℝ)) (Real.cosh y) := by
  have hsum : HasSum (fun k : ℕ ↦ (y ^ k + (-y) ^ k) / (2 * (k ! : ℝ))) (Real.cosh y) := by
    rw [Real.cosh_eq]
    simpa [add_div, div_div, mul_comm] using
      ((hasSum_real_exp y).div_const 2).add ((hasSum_real_exp (-y)).div_const 2)
  rw [hasSum_iff_tendsto_nat_of_nonneg] at hsum ⊢
  · have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
      Filter.tendsto_atTop_atTop_of_monotone (fun _ _ hab ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
    have hsub : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N),
        (y ^ k + (-y) ^ k) / (2 * (k ! : ℝ))) atTop (𝓝 (Real.cosh y)) :=
      hsum.comp h2N
    refine hsub.congr fun N ↦ ?_
    induction N with
    | zero => simp
    | succ m ih =>
      have hr : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [hr, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have heven : (-y) ^ (2 * m) = y ^ (2 * m) := Even.neg_pow ⟨m, two_mul m⟩ y
      have hodd : (-y) ^ (2 * m + 1) = -(y ^ (2 * m + 1)) := Odd.neg_pow ⟨m, rfl⟩ y
      rw [heven, hodd]
      have hfact : ((2 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfact]
      ring
  · intro n
    exact div_nonneg (Even.pow_nonneg ⟨n, two_mul n⟩ y) (Nat.cast_nonneg _)
  · intro k
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [Even.neg_pow ⟨m, rfl⟩]
      have hnn : 0 ≤ y ^ (m + m) := Even.pow_nonneg ⟨m, rfl⟩ y
      exact div_nonneg (add_nonneg hnn hnn) (mul_nonneg zero_le_two (Nat.cast_nonneg _))
    · rw [Odd.neg_pow ⟨m, rfl⟩]
      simp

private lemma integral_rpow_mul_gaussian_Ioi {α Δ : ℝ} (hα : -1 < α) (hΔ : 0 < Δ) :
    ∫ s : ℝ in Ioi (0 : ℝ), s ^ α * Real.exp (-s ^ 2 / (2 * Δ ^ 2)) =
      (1 / 2 : ℝ) * (2 * Δ ^ 2) ^ ((α + 1) / 2) * Real.Gamma ((α + 1) / 2) := by
  have hb : 0 < 1 / (2 * Δ ^ 2) := by positivity
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := α) (b := 1 / (2 * Δ ^ 2))
    zero_lt_two hα hb
  have hfun : (fun s : ℝ ↦ s ^ α * Real.exp (-s ^ 2 / (2 * Δ ^ 2))) =
      fun s : ℝ ↦ s ^ α * Real.exp (-(1 / (2 * Δ ^ 2)) * s ^ (2 : ℝ)) := by
    ext s
    rw [Real.rpow_two]
    ring_nf
  rw [hfun, h]
  have hbase : (1 / (2 * Δ ^ 2)) ^ (-(α + 1) / 2) = (2 * Δ ^ 2) ^ ((α + 1) / 2) := by
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    congr 1; ring
  rw [hbase]
  ring

private lemma integral_rpow_mul_gaussian_mul_cosh {H Δ t : ℝ} (hH₁ : -1 / 2 < H) (hΔ : 0 < Δ) :
    ∫ s : ℝ in Ioi (0 : ℝ), s ^ (2 * H) * Real.exp (-s ^ 2 / (2 * Δ ^ 2)) *
        Real.cosh (t * s / Δ ^ 2) =
      (1 / 2 : ℝ) * (2 * Δ ^ 2) ^ (H + 1 / 2) * Real.Gamma (H + 1 / 2) *
        Real.kummerM (H + 1 / 2) (1 / 2) (t ^ 2 / (2 * Δ ^ 2)) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun n s ↦
    (t / Δ ^ 2) ^ (2 * n) / ((2 * n)! : ℝ) *
      (s ^ (2 * H + 2 * (n : ℝ)) * Real.exp (-s ^ 2 / (2 * Δ ^ 2)))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n ↦ by
    dsimp only [F]
    exact (((measurable_id.pow_const _).mul
      (Real.measurable_exp.comp ((measurable_id.pow_const 2).neg.div_const _))).const_mul
        _).aestronglyMeasurable
  have hF_nonneg : ∀ n : ℕ, ∀ s ∈ Ioi (0 : ℝ), 0 ≤ F n s := fun n s hs ↦ by
    dsimp only [F]
    have hc : 0 ≤ (t / Δ ^ 2) ^ (2 * n) / ((2 * n)! : ℝ) :=
      div_nonneg (Even.pow_nonneg ⟨n, two_mul n⟩ _) (Nat.cast_nonneg _)
    exact mul_nonneg hc (mul_nonneg (Real.rpow_nonneg hs.out.le _) (Real.exp_pos _).le)
  have hF_int_eq : ∀ n : ℕ, ∫ s : ℝ in Ioi (0 : ℝ), F n s =
      ((1 / 2 : ℝ) * (2 * Δ ^ 2) ^ (H + 1 / 2) * Real.Gamma (H + 1 / 2)) *
        ((ascPochhammer ℝ n).eval (H + 1 / 2) /
          ((ascPochhammer ℝ n).eval (1 / 2) * (n ! : ℝ)) *
          (t ^ 2 / (2 * Δ ^ 2)) ^ n) := by
    intro n
    dsimp only [F]
    rw [integral_const_mul,
      integral_rpow_mul_gaussian_Ioi (by linarith [Nat.cast_nonneg (α := ℝ) n]) hΔ]
    have hpow_exp : (2 * H + 2 * (n : ℝ) + 1) / 2 = (H + 1 / 2) + (n : ℝ) := by ring
    rw [hpow_exp, Real.rpow_add (by positivity), Real.rpow_natCast]
    have hG_ratio : Real.Gamma ((H + 1 / 2) + n) =
        (ascPochhammer ℝ n).eval (H + 1 / 2) * Real.Gamma (H + 1 / 2) := by
      have hG0 : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hdiv := Real.Gamma_add_nat_div_Gamma_eq (n := n) (H + 1 / 2)
        (fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact (div_eq_iff hG0).mp hdiv
    rw [hG_ratio]
    have hpoch2 := ascPochhammer_half_mul_two_pow n
    have hpoch_ne : (ascPochhammer ℝ n).eval (1 / 2 : ℝ) ≠ 0 :=
      (ascPochhammer_pos n (1 / 2) (by norm_num)).ne'
    have hnfact_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2pow_ne : (2 : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hΔ_ne : Δ ≠ 0 := hΔ.ne'
    have hnum : (t / Δ ^ 2) ^ (2 * n) * (2 * Δ ^ 2) ^ n =
        (2 : ℝ) ^ (2 * n) * (t ^ 2 / (2 * Δ ^ 2)) ^ n := by
      rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
      congr 1
      field_simp [hΔ_ne]
    calc (t / Δ ^ 2) ^ (2 * n) / ((2 * n)! : ℝ) *
          ((1 / 2 : ℝ) * ((2 * Δ ^ 2) ^ (H + 1 / 2) * (2 * Δ ^ 2) ^ n) *
            ((ascPochhammer ℝ n).eval (H + 1 / 2) * Real.Gamma (H + 1 / 2)))
        = (1 / 2 : ℝ) * (2 * Δ ^ 2) ^ (H + 1 / 2) * Real.Gamma (H + 1 / 2) *
            (ascPochhammer ℝ n).eval (H + 1 / 2) *
            ((t / Δ ^ 2) ^ (2 * n) * (2 * Δ ^ 2) ^ n) / ((2 * n)! : ℝ) := by ring
      _ = (1 / 2 : ℝ) * (2 * Δ ^ 2) ^ (H + 1 / 2) * Real.Gamma (H + 1 / 2) *
            (ascPochhammer ℝ n).eval (H + 1 / 2) *
            ((2 : ℝ) ^ (2 * n) * (t ^ 2 / (2 * Δ ^ 2)) ^ n) /
            ((ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * n) * (n ! : ℝ)) := by
          rw [hnum, ← hpoch2]
      _ = (1 / 2 : ℝ) * (2 * Δ ^ 2) ^ (H + 1 / 2) * Real.Gamma (H + 1 / 2) *
            ((ascPochhammer ℝ n).eval (H + 1 / 2) /
              ((ascPochhammer ℝ n).eval (1 / 2) * (n ! : ℝ)) *
              (t ^ 2 / (2 * Δ ^ 2)) ^ n) := by
          field_simp [hpoch_ne, hnfact_ne, h2pow_ne]
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦ by
    change Integrable (fun s : ℝ ↦
      (t / Δ ^ 2) ^ (2 * n) / ((2 * n)! : ℝ) *
        (s ^ (2 * H + 2 * (n : ℝ)) * Real.exp (-s ^ 2 / (2 * Δ ^ 2)))) μ
    have hpow : ∀ s : ℝ, s ^ (2 * H + 2 * (n : ℝ)) * Real.exp (-s ^ 2 / (2 * Δ ^ 2)) =
        s ^ (2 * H + 2 * (n : ℝ)) * Real.exp (-(1 / (2 * Δ ^ 2)) * s ^ 2) := fun s ↦ by
      ring_nf
    simp_rw [hpow]
    exact (integrableOn_rpow_mul_exp_neg_mul_sq (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])).const_mul _
  have hK_sum := hasSum_real_kummerM (H + 1 / 2) half_add_natCast_ne_zero (t ^ 2 / (2 * Δ ^ 2))
  have hsum_int : HasSum (fun n : ℕ ↦ ∫ s : ℝ in Ioi (0 : ℝ), F n s)
      ((1 / 2 : ℝ) * (2 * Δ ^ 2) ^ (H + 1 / 2) * Real.Gamma (H + 1 / 2) *
        Real.kummerM (H + 1 / 2) (1 / 2) (t ^ 2 / (2 * Δ ^ 2))) :=
    (hK_sum.mul_left _).congr_fun fun n ↦ hF_int_eq n
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ s, ‖F n s‖ ∂μ) := by
    refine hsum_int.summable.congr fun n ↦ ?_
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (Real.norm_of_nonneg (hF_nonneg n s hs)).symm
  have htsum_eq : ∀ s ∈ Ioi (0 : ℝ), ∑' n : ℕ, F n s =
      s ^ (2 * H) * Real.exp (-s ^ 2 / (2 * Δ ^ 2)) * Real.cosh (t * s / Δ ^ 2) := by
    intro s hs
    have hcosh := (hasSum_cosh_even (t * s / Δ ^ 2)).mul_right
      (s ^ (2 * H) * Real.exp (-s ^ 2 / (2 * Δ ^ 2)))
    have hterm : HasSum (fun n : ℕ ↦ F n s)
        (Real.cosh (t * s / Δ ^ 2) * (s ^ (2 * H) * Real.exp (-s ^ 2 / (2 * Δ ^ 2)))) := by
      refine hcosh.congr_fun fun n ↦ ?_
      dsimp only [F]
      have hspow : s ^ (2 * H + 2 * (n : ℝ)) = s ^ (2 * H) * s ^ (2 * n) := by
        rw [Real.rpow_add hs.out, ← Real.rpow_natCast s (2 * n), Nat.cast_mul, Nat.cast_ofNat]
      have hmul : (t * s / Δ ^ 2) ^ (2 * n) = (t / Δ ^ 2) ^ (2 * n) * s ^ (2 * n) := by
        rw [show t * s / Δ ^ 2 = (t / Δ ^ 2) * s by ring, mul_pow]
      rw [hspow, hmul]
      ring
    rw [hterm.tsum_eq]
    ring
  have h_all := integral_tsum_of_summable_integral_norm hF_int hsum_norm
  have hcongr : (fun s : ℝ ↦ ∑' n : ℕ, F n s) =ᵐ[μ]
      fun s : ℝ ↦ s ^ (2 * H) * Real.exp (-s ^ 2 / (2 * Δ ^ 2)) * Real.cosh (t * s / Δ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact htsum_eq s hs
  rw [← integral_congr_ae hcongr, ← h_all]
  exact hsum_int.tsum_eq

private lemma integral_gaussian_shift_scale {Δ t u : ℝ} (hΔ : 0 < Δ) (hu : 0 ≤ u) :
    ∫ τ : ℝ, gaussianFilter Δ (t - τ) * Real.exp (-u * τ ^ 2 / (2 * Δ ^ 2)) =
      (1 / Real.sqrt (1 + u)) * Real.exp (-u / (1 + u) * (t ^ 2 / (2 * Δ ^ 2))) := by
  let a : ℝ := (1 + u) / (2 * Δ ^ 2)
  have ha : 0 < a := by positivity
  have h1u : 0 < 1 + u := by linarith
  have h1u_ne : 1 + u ≠ 0 := h1u.ne'
  have hΔ_ne : Δ ≠ 0 := hΔ.ne'
  let shift : ℝ := t / (1 + u)
  let c : ℝ := 1 / Real.sqrt (2 * Real.pi * Δ ^ 2) *
    Real.exp (-u / (1 + u) * (t ^ 2 / (2 * Δ ^ 2)))
  have hquad : ∀ τ : ℝ,
      gaussianFilter Δ (t - τ) * Real.exp (-u * τ ^ 2 / (2 * Δ ^ 2)) =
        c * Real.exp (-a * (τ - shift) ^ 2) := by
    intro τ
    rw [gaussianFilter_apply]
    dsimp only [c, a, shift]
    have hexp_arg : -(t - τ) ^ 2 / (2 * Δ ^ 2) + -u * τ ^ 2 / (2 * Δ ^ 2) =
        -u / (1 + u) * (t ^ 2 / (2 * Δ ^ 2)) +
          -((1 + u) / (2 * Δ ^ 2)) * (τ - t / (1 + u)) ^ 2 := by
      field_simp [hΔ_ne, h1u_ne]
      ring
    calc Real.exp (-(t - τ) ^ 2 / (2 * Δ ^ 2)) / Real.sqrt (2 * Real.pi * Δ ^ 2) *
          Real.exp (-u * τ ^ 2 / (2 * Δ ^ 2))
        = (1 / Real.sqrt (2 * Real.pi * Δ ^ 2)) *
            (Real.exp (-(t - τ) ^ 2 / (2 * Δ ^ 2)) * Real.exp (-u * τ ^ 2 / (2 * Δ ^ 2))) := by ring
      _ = (1 / Real.sqrt (2 * Real.pi * Δ ^ 2)) *
            Real.exp (-(t - τ) ^ 2 / (2 * Δ ^ 2) + -u * τ ^ 2 / (2 * Δ ^ 2)) := by
          rw [← Real.exp_add]
      _ = (1 / Real.sqrt (2 * Real.pi * Δ ^ 2)) *
            Real.exp (-u / (1 + u) * (t ^ 2 / (2 * Δ ^ 2)) +
              -((1 + u) / (2 * Δ ^ 2)) * (τ - t / (1 + u)) ^ 2) := by rw [hexp_arg]
      _ = (1 / Real.sqrt (2 * Real.pi * Δ ^ 2) *
            Real.exp (-u / (1 + u) * (t ^ 2 / (2 * Δ ^ 2)))) *
            Real.exp (-((1 + u) / (2 * Δ ^ 2)) * (τ - t / (1 + u)) ^ 2) := by
          rw [Real.exp_add]; ring
  have hfun : (fun τ : ℝ ↦ gaussianFilter Δ (t - τ) * Real.exp (-u * τ ^ 2 / (2 * Δ ^ 2))) =
      fun τ : ℝ ↦ c * Real.exp (-a * (τ - shift) ^ 2) := funext hquad
  rw [hfun, integral_const_mul, integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-a * y ^ 2)),
    integral_gaussian a]
  have hpi : Real.pi / a = 2 * Real.pi * Δ ^ 2 / (1 + u) := by
    dsimp only [a]; field_simp [hΔ_ne, h1u_ne]
  rw [hpi, Real.sqrt_div (by positivity)]
  have hsqrt_ne : Real.sqrt (2 * Real.pi * Δ ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  dsimp only [c]
  field_simp [hsqrt_ne]

private lemma integrable_gaussian_shift_scale {Δ t u : ℝ} (hΔ : 0 < Δ) (hu : 0 ≤ u) :
    Integrable (fun τ : ℝ ↦ gaussianFilter Δ (t - τ) * Real.exp (-u * τ ^ 2 / (2 * Δ ^ 2))) := by
  let a : ℝ := (1 + u) / (2 * Δ ^ 2)
  have ha : 0 < a := by positivity
  have h1u_ne : 1 + u ≠ 0 := by linarith
  have hΔ_ne : Δ ≠ 0 := hΔ.ne'
  let shift : ℝ := t / (1 + u)
  let c : ℝ := 1 / Real.sqrt (2 * Real.pi * Δ ^ 2) *
    Real.exp (-u / (1 + u) * (t ^ 2 / (2 * Δ ^ 2)))
  have hfun : (fun τ : ℝ ↦ gaussianFilter Δ (t - τ) * Real.exp (-u * τ ^ 2 / (2 * Δ ^ 2))) =
      fun τ : ℝ ↦ c * Real.exp (-a * (τ - shift) ^ 2) := by
    ext τ
    rw [gaussianFilter_apply]
    dsimp only [c, a, shift]
    have hexp_arg : -(t - τ) ^ 2 / (2 * Δ ^ 2) + -u * τ ^ 2 / (2 * Δ ^ 2) =
        -u / (1 + u) * (t ^ 2 / (2 * Δ ^ 2)) +
          -((1 + u) / (2 * Δ ^ 2)) * (τ - t / (1 + u)) ^ 2 := by
      field_simp [hΔ_ne, h1u_ne]
      ring
    calc Real.exp (-(t - τ) ^ 2 / (2 * Δ ^ 2)) / Real.sqrt (2 * Real.pi * Δ ^ 2) *
          Real.exp (-u * τ ^ 2 / (2 * Δ ^ 2))
        = (1 / Real.sqrt (2 * Real.pi * Δ ^ 2)) *
            (Real.exp (-(t - τ) ^ 2 / (2 * Δ ^ 2)) * Real.exp (-u * τ ^ 2 / (2 * Δ ^ 2))) := by ring
      _ = (1 / Real.sqrt (2 * Real.pi * Δ ^ 2)) *
            Real.exp (-(t - τ) ^ 2 / (2 * Δ ^ 2) + -u * τ ^ 2 / (2 * Δ ^ 2)) := by
          rw [← Real.exp_add]
      _ = c * Real.exp (-a * (τ - shift) ^ 2) := by
          dsimp only [c, a, shift]; rw [hexp_arg, Real.exp_add]; ring
  rw [hfun]
  exact ((integrable_exp_neg_mul_sq ha).comp_sub_right shift).const_mul c

private lemma integral_gaussianFilter_mul_kummerM {H Δ : ℝ} (hH₁ : -1 / 2 < H) (hH₀ : H < 0)
    (hΔ : 0 < Δ) (t : ℝ) :
    ∫ τ : ℝ, gaussianFilter Δ (t - τ) * Real.kummerM (-H) (1 / 2) (-τ ^ 2 / (2 * Δ ^ 2)) =
      (2 : ℝ) ^ H * Real.kummerM (-H) (1 / 2) (-t ^ 2 / (4 * Δ ^ 2)) := by
  have ha : 0 < -H := by linarith
  have hab : -H < 1 / 2 := by linarith
  have hba : 0 < H + 1 / 2 := by linarith
  let C_B : ℝ := Real.Gamma (1 / 2) / (Real.Gamma (-H) * Real.Gamma (H + 1 / 2))
  let F : ℝ → ℝ → ℝ := fun u τ ↦
    gaussianFilter Δ (t - τ) *
      (Real.exp (-u * τ ^ 2 / (2 * Δ ^ 2)) * u ^ (-H - 1) * (1 - u) ^ (H + 1 / 2 - 1))
  have hF_meas :
      AEStronglyMeasurable F.uncurry ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
    have hm : Measurable F.uncurry := by
      simp only [F, Function.uncurry_def, gaussianFilter_apply]
      fun_prop
    exact hm.aestronglyMeasurable
  have hF_prod : Integrable F.uncurry ((volume.restrict (uIoc (0 : ℝ) 1)).prod volume) := by
    rw [uIoc_of_le zero_le_one, integrable_prod_iff hF_meas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have heq : (fun τ : ℝ ↦ Function.uncurry F (u, τ)) =
          fun τ : ℝ ↦ (u ^ (-H - 1) * (1 - u) ^ (H + 1 / 2 - 1)) *
            (gaussianFilter Δ (t - τ) * Real.exp (-u * τ ^ 2 / (2 * Δ ^ 2))) := by
        ext τ; dsimp only [F, Function.uncurry_def]; ring
      rw [heq]
      exact (integrable_gaussian_shift_scale hΔ hu.1.le).const_mul _
    · have hdom_int : IntegrableOn (fun u : ℝ ↦ u ^ (-H - 1) * (1 - u) ^ (H + 1 / 2 - 1))
          (Ioc (0 : ℝ) 1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hba
          ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      refine hdom_int.mono' hF_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 ≤ u := hu.1.le
      have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
      have hF_nn : ∀ τ : ℝ, 0 ≤ F u τ := fun τ ↦ by
        dsimp only [F]
        exact mul_nonneg (gaussianFilter_pos hΔ _).le
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu0 _))
            (Real.rpow_nonneg hu1 _))
      have hnorm_eq : ∫ τ : ℝ, ‖F u τ‖ =
          (u ^ (-H - 1) * (1 - u) ^ (H + 1 / 2 - 1)) *
            ((1 / Real.sqrt (1 + u)) * Real.exp (-u / (1 + u) * (t ^ 2 / (2 * Δ ^ 2)))) := by
        have heq : (fun τ : ℝ ↦ ‖F u τ‖) = fun τ : ℝ ↦
            (u ^ (-H - 1) * (1 - u) ^ (H + 1 / 2 - 1)) *
              (gaussianFilter Δ (t - τ) * Real.exp (-u * τ ^ 2 / (2 * Δ ^ 2))) := by
          ext τ
          rw [Real.norm_of_nonneg (hF_nn τ)]
          dsimp only [F]; ring
        rw [heq, integral_const_mul, integral_gaussian_shift_scale hΔ hu0]
      dsimp only [Function.uncurry_def]
      rw [Real.norm_of_nonneg (integral_nonneg fun τ ↦ norm_nonneg _), hnorm_eq]
      have hsqrt_le : 1 / Real.sqrt (1 + u) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (by linarith))]
        exact Real.one_le_sqrt.mpr (by linarith)
      have hexp_le : Real.exp (-u / (1 + u) * (t ^ 2 / (2 * Δ ^ 2))) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_div, neg_mul, Left.neg_nonpos_iff]
        exact mul_nonneg (div_nonneg hu0 (by linarith)) (by positivity)
      have hprod_le : (1 / Real.sqrt (1 + u)) *
          Real.exp (-u / (1 + u) * (t ^ 2 / (2 * Δ ^ 2))) ≤ 1 := by
        calc (1 / Real.sqrt (1 + u)) * Real.exp (-u / (1 + u) * (t ^ 2 / (2 * Δ ^ 2)))
            ≤ 1 * Real.exp (-u / (1 + u) * (t ^ 2 / (2 * Δ ^ 2))) :=
              mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos _).le
          _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hexp_le zero_le_one
          _ = 1 := one_mul 1
      exact mul_le_of_le_one_right
        (mul_nonneg (Real.rpow_nonneg hu0 _) (Real.rpow_nonneg hu1 _)) hprod_le
  have hrewrite :
      (fun τ : ℝ ↦ gaussianFilter Δ (t - τ) * Real.kummerM (-H) (1 / 2) (-τ ^ 2 / (2 * Δ ^ 2))) =
        fun τ : ℝ ↦ C_B * ∫ u in (0 : ℝ)..1, F u τ := by
    ext τ
    rw [Real.kummerM_eq_euler_integral ha hab (-τ ^ 2 / (2 * Δ ^ 2)),
      show (1 / 2 : ℝ) - (-H) = H + 1 / 2 by ring, ← mul_assoc, mul_comm (gaussianFilter _ _),
      mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [F]
    have harg : -τ ^ 2 / (2 * Δ ^ 2) * u = -u * τ ^ 2 / (2 * Δ ^ 2) := by ring
    rw [harg]
  rw [hrewrite, integral_const_mul, ← intervalIntegral_integral_swap hF_prod]
  have hinner : ∀ u ∈ Ioc (0 : ℝ) 1,
      ∫ τ : ℝ, F u τ =
        (1 / Real.sqrt (1 + u)) * Real.exp (-u / (1 + u) * (t ^ 2 / (2 * Δ ^ 2))) *
          u ^ (-H - 1) * (1 - u) ^ (H + 1 / 2 - 1) := by
    intro u hu
    have heq : F u = fun τ : ℝ ↦ (u ^ (-H - 1) * (1 - u) ^ (H + 1 / 2 - 1)) *
        (gaussianFilter Δ (t - τ) * Real.exp (-u * τ ^ 2 / (2 * Δ ^ 2))) := by
      ext τ; dsimp only [F]; ring
    rw [heq, integral_const_mul, integral_gaussian_shift_scale hΔ hu.1.le]
    ring
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc hinner, integral_Ioc_eq_integral_Ioo]
  let psi : ℝ → ℝ := fun v ↦ v / (2 - v)
  let psi' : ℝ → ℝ := fun v ↦ 2 / (2 - v) ^ 2
  have himg : psi '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u
    simp only [mem_image, mem_Ioo, psi]
    constructor
    · rintro ⟨v, ⟨hv0, hv1⟩, rfl⟩
      exact ⟨div_pos hv0 (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    · rintro ⟨hu0, hu1⟩
      have hden_lt : 2 * u / (1 + u) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      refine ⟨2 * u / (1 + u), ⟨div_pos (by linarith) (by linarith), hden_lt⟩, ?_⟩
      have h1u : 1 + u ≠ 0 := by linarith
      have hden : 2 - 2 * u / (1 + u) ≠ 0 := by
        intro h; field_simp [h1u] at h; linarith
      field_simp [h1u, hden]
      ring
  have hderiv : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt psi (psi' v) (Ioo 0 1) v := by
    intro v hv
    have hd : HasDerivAt psi (psi' v) v := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 v := hasDerivAt_id v
      have h2 : HasDerivAt (fun x : ℝ ↦ 2 - x) (-1) v := (hasDerivAt_id v).const_sub 2
      refine (h1.div h2 (by linarith [hv.2])).congr_deriv ?_
      dsimp only [psi']
      have h2v_ne : 2 - v ≠ 0 := by linarith [hv.2]
      field_simp [h2v_ne]
      ring
    exact hd.hasDerivWithinAt
  have hinj : InjOn psi (Ioo (0 : ℝ) 1) := by
    intro v₁ hv₁ v₂ hv₂ hEq
    dsimp only [psi] at hEq
    have hd1 : 2 - v₁ ≠ 0 := by linarith [hv₁.2]
    have hd2 : 2 - v₂ ≠ 0 := by linarith [hv₂.2]
    rw [div_eq_div_iff hd1 hd2] at hEq
    linarith
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  have hcov : Set.EqOn
      (fun v : ℝ ↦ |psi' v| •
        ((1 / Real.sqrt (1 + psi v)) * Real.exp (-psi v / (1 + psi v) * (t ^ 2 / (2 * Δ ^ 2))) *
          (psi v) ^ (-H - 1) * (1 - psi v) ^ (H + 1 / 2 - 1)))
      (fun v : ℝ ↦ (2 : ℝ) ^ H *
        (Real.exp (-t ^ 2 / (4 * Δ ^ 2) * v) * v ^ (-H - 1) * (1 - v) ^ (H + 1 / 2 - 1)))
      (Ioo (0 : ℝ) 1) := by
    intro v hv
    dsimp only
    have hv0 : 0 < v := hv.1
    have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
    have h2v : 0 < 2 - v := by linarith [hv.2]
    have hpsi'_abs : |psi' v| = 2 * (2 - v) ^ (-2 : ℝ) := by
      dsimp only [psi']
      rw [abs_of_pos (by positivity), div_eq_mul_inv, ← Real.rpow_natCast (2 - v) 2,
        ← Real.rpow_neg h2v.le]
      norm_num
    have h1psi : 1 + psi v = 2 / (2 - v) := by
      dsimp only [psi]; field_simp [h2v.ne']; ring
    have hsqrt_psi : 1 / Real.sqrt (1 + psi v) =
        (2 : ℝ) ^ (-1 / 2 : ℝ) * (2 - v) ^ (1 / 2 : ℝ) := by
      rw [h1psi, Real.sqrt_div zero_le_two, one_div_div, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        div_eq_mul_inv, ← Real.rpow_neg zero_le_two, mul_comm]
      congr 1; norm_num
    have hexp_psi : -psi v / (1 + psi v) * (t ^ 2 / (2 * Δ ^ 2)) = -t ^ 2 / (4 * Δ ^ 2) * v := by
      dsimp only [psi]
      have hΔ_ne : Δ ≠ 0 := hΔ.ne'
      field_simp [h2v.ne', hΔ_ne]
      ring
    have hpow1 : (psi v) ^ (-H - 1) = v ^ (-H - 1) * (2 - v) ^ (H + 1) := by
      dsimp only [psi]
      rw [Real.div_rpow hv0.le h2v.le, div_eq_mul_inv, ← Real.rpow_neg h2v.le]
      congr 2; ring
    have h1sub : 1 - psi v = 2 * (1 - v) / (2 - v) := by
      dsimp only [psi]; field_simp [h2v.ne']; ring
    have hpow2 : (1 - psi v) ^ (H + 1 / 2 - 1) =
        (2 : ℝ) ^ (H - 1 / 2) * (1 - v) ^ (H + 1 / 2 - 1) * (2 - v) ^ (-H + 1 / 2) := by
      rw [h1sub, Real.div_rpow (by positivity) h2v.le, Real.mul_rpow zero_le_two hv1.le,
        div_eq_mul_inv, ← Real.rpow_neg h2v.le]
      have he1 : H + 1 / 2 - 1 = H - 1 / 2 := by ring
      have he2 : -(H + 1 / 2 - 1) = -H + 1 / 2 := by ring
      rw [he2]
      congr 2
      rw [he1]
    have h2_comb : (2 : ℝ) * ((2 : ℝ) ^ (-1 / 2 : ℝ) * (2 : ℝ) ^ (H - 1 / 2)) = (2 : ℝ) ^ H := by
      rw [← Real.rpow_add zero_lt_two,
        ← Real.rpow_one_add' zero_le_two (by linarith : 1 + (-1 / 2 + (H - 1 / 2)) ≠ 0)]
      congr 1; ring
    have h2v_comb : (2 - v) ^ (-2 : ℝ) * (2 - v) ^ (1 / 2 : ℝ) *
        (2 - v) ^ (H + 1) * (2 - v) ^ (-H + 1 / 2) = 1 := by
      rw [← Real.rpow_add h2v, ← Real.rpow_add h2v, ← Real.rpow_add h2v]
      have hexp0 : (-2 : ℝ) + 1 / 2 + (H + 1) + (-H + 1 / 2) = 0 := by ring
      rw [hexp0, Real.rpow_zero]
    rw [smul_eq_mul, hpsi'_abs, hsqrt_psi, hexp_psi, hpow1, hpow2]
    calc (2 * (2 - v) ^ (-2 : ℝ)) *
          ((2 : ℝ) ^ (-1 / 2 : ℝ) * (2 - v) ^ (1 / 2 : ℝ) *
            Real.exp (-t ^ 2 / (4 * Δ ^ 2) * v) *
            (v ^ (-H - 1) * (2 - v) ^ (H + 1)) *
            ((2 : ℝ) ^ (H - 1 / 2) * (1 - v) ^ (H + 1 / 2 - 1) * (2 - v) ^ (-H + 1 / 2)))
        = ((2 : ℝ) * ((2 : ℝ) ^ (-1 / 2 : ℝ) * (2 : ℝ) ^ (H - 1 / 2))) *
            ((2 - v) ^ (-2 : ℝ) * (2 - v) ^ (1 / 2 : ℝ) *
              (2 - v) ^ (H + 1) * (2 - v) ^ (-H + 1 / 2)) *
            (Real.exp (-t ^ 2 / (4 * Δ ^ 2) * v) * v ^ (-H - 1) * (1 - v) ^ (H + 1 / 2 - 1)) := by
          ring
      _ = (2 : ℝ) ^ H *
            (Real.exp (-t ^ 2 / (4 * Δ ^ 2) * v) * v ^ (-H - 1) * (1 - v) ^ (H + 1 / 2 - 1)) := by
          rw [h2_comb, h2v_comb, mul_one]
  rw [setIntegral_congr_fun measurableSet_Ioo hcov, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
  have heuler := Real.kummerM_eq_euler_integral ha hab (-t ^ 2 / (4 * Δ ^ 2))
  rw [show (1 / 2 : ℝ) - (-H) = H + 1 / 2 by ring] at heuler
  calc C_B * ((2 : ℝ) ^ H *
        ∫ v in (0 : ℝ)..1,
          Real.exp (-t ^ 2 / (4 * Δ ^ 2) * v) * v ^ (-H - 1) * (1 - v) ^ (H + 1 / 2 - 1))
      = (2 : ℝ) ^ H * (C_B *
          ∫ v in (0 : ℝ)..1,
            Real.exp (-t ^ 2 / (4 * Δ ^ 2) * v) * v ^ (-H - 1) * (1 - v) ^ (H + 1 / 2 - 1)) := by
        ring
    _ = (2 : ℝ) ^ H * Real.kummerM (-H) (1 / 2) (-t ^ 2 / (4 * Δ ^ 2)) := by
        dsimp only [C_B]; rw [← heuler]

/-! ### Section 3.1: Bare Optimal Path and Conditioning Constraint (Eqs. (33)–(36)) -/

/-- Exact Gaussian-filter convolution identity for the bare extended fBm kernel (Eq. (33),
`\label{xlambdadirect}`):
`\lambda \int_{-\infty}^\infty g_\Delta(t') \kappa(t - t')\,dt' = x_\lambda(t)`
for `-1 / 2 < H < 0`, `0 < D`, and `0 < \Delta`. -/
theorem integral_gaussianFilter_mul_bareFbmKernel {D H Δ : ℝ} (_hD : 0 < D) (hH₁ : -1 / 2 < H)
    (_hH₀ : H < 0) (hΔ : 0 < Δ) (lam t : ℝ) :
    lam * ∫ t' : ℝ, gaussianFilter Δ t' * bareFbmKernel D H (t - t') =
      bareOptimalPathOfMultiplier D H Δ lam t := by
  have hshift :
      ∫ t' : ℝ, gaussianFilter Δ t' * bareFbmKernel D H (t - t') =
        ∫ s : ℝ, gaussianFilter Δ (t - s) * bareFbmKernel D H s := by
    simpa using integral_sub_left_eq_self
      (fun s : ℝ ↦ gaussianFilter Δ (t - s) * bareFbmKernel D H s) volume t
  let c₀ : ℝ := D * Real.exp (-t ^ 2 / (2 * Δ ^ 2)) / Real.sqrt (2 * Real.pi * Δ ^ 2)
  have hdecomp :
      (fun s : ℝ ↦ gaussianFilter Δ (t - s) * bareFbmKernel D H s) =
        fun s : ℝ ↦ c₀ * (|s| ^ (2 * H) * Real.exp (-s ^ 2 / (2 * Δ ^ 2)) *
          Real.exp (t * s / Δ ^ 2)) := by
    ext s
    rw [gaussianFilter_apply, bareFbmKernel_apply]
    dsimp only [c₀]
    have hexp : -(t - s) ^ 2 / (2 * Δ ^ 2) = -t ^ 2 / (2 * Δ ^ 2) + -s ^ 2 / (2 * Δ ^ 2) +
        t * s / Δ ^ 2 := by
      field_simp [hΔ.ne']
      ring
    rw [hexp, Real.exp_add, Real.exp_add]
    ring
  let g_pos : ℝ → ℝ := fun s ↦ s ^ (2 * H) * Real.exp (-s ^ 2 / (2 * Δ ^ 2)) *
    Real.exp (t * s / Δ ^ 2)
  let g_neg : ℝ → ℝ := fun s ↦ s ^ (2 * H) * Real.exp (-s ^ 2 / (2 * Δ ^ 2)) *
    Real.exp (-t * s / Δ ^ 2)
  have hint_pos : IntegrableOn g_pos (Ioi (0 : ℝ)) := by
    let b : ℝ := 1 / (4 * Δ ^ 2)
    have hb : 0 < b := by positivity
    have hdom_int : IntegrableOn
        (fun s : ℝ ↦ Real.exp (t ^ 2 / Δ ^ 2) * (s ^ (2 * H) * Real.exp (-b * s ^ 2)))
        (Ioi (0 : ℝ)) :=
      (integrableOn_rpow_mul_exp_neg_mul_sq hb (by linarith)).const_mul _
    refine hdom_int.mono' ?_ ?_
    · exact (((measurable_id.pow_const _).mul
        (Real.measurable_exp.comp ((measurable_id.pow_const 2).neg.div_const _))).mul
        (Real.measurable_exp.comp ((measurable_const.mul measurable_id).div_const
          _))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hnn : 0 ≤ g_pos s :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.out.le _) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn]
      dsimp only [g_pos, b]
      have hsq_le : -s ^ 2 / (2 * Δ ^ 2) + t * s / Δ ^ 2 ≤
          t ^ 2 / Δ ^ 2 + -(1 / (4 * Δ ^ 2)) * s ^ 2 := by
        have hcomp : t ^ 2 / Δ ^ 2 + -(1 / (4 * Δ ^ 2)) * s ^ 2 -
            (-s ^ 2 / (2 * Δ ^ 2) + t * s / Δ ^ 2) =
            (s - 2 * t) ^ 2 / (4 * Δ ^ 2) := by
          field_simp [hΔ.ne']; ring
        linarith [div_nonneg (sq_nonneg (s - 2 * t)) (by positivity : 0 ≤ 4 * Δ ^ 2)]
      calc s ^ (2 * H) * Real.exp (-s ^ 2 / (2 * Δ ^ 2)) * Real.exp (t * s / Δ ^ 2)
          = s ^ (2 * H) * Real.exp (-s ^ 2 / (2 * Δ ^ 2) + t * s / Δ ^ 2) := by
            rw [Real.exp_add]; ring
        _ ≤ s ^ (2 * H) * Real.exp (t ^ 2 / Δ ^ 2 + -(1 / (4 * Δ ^ 2)) * s ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq_le) (Real.rpow_nonneg hs.out.le _)
        _ = Real.exp (t ^ 2 / Δ ^ 2) * (s ^ (2 * H) * Real.exp (-(1 / (4 * Δ ^ 2)) * s ^ 2)) := by
            rw [Real.exp_add]; ring
  have hint_neg : IntegrableOn g_neg (Ioi (0 : ℝ)) := by
    let b : ℝ := 1 / (4 * Δ ^ 2)
    have hb : 0 < b := by positivity
    have hdom_int : IntegrableOn
        (fun s : ℝ ↦ Real.exp (t ^ 2 / Δ ^ 2) * (s ^ (2 * H) * Real.exp (-b * s ^ 2)))
        (Ioi (0 : ℝ)) :=
      (integrableOn_rpow_mul_exp_neg_mul_sq hb (by linarith)).const_mul _
    refine hdom_int.mono' ?_ ?_
    · exact (((measurable_id.pow_const _).mul
        (Real.measurable_exp.comp ((measurable_id.pow_const 2).neg.div_const _))).mul
        (Real.measurable_exp.comp ((measurable_const.mul measurable_id).div_const
          _))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hnn : 0 ≤ g_neg s :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.out.le _) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn]
      dsimp only [g_neg, b]
      have hsq_le : -s ^ 2 / (2 * Δ ^ 2) + -t * s / Δ ^ 2 ≤
          t ^ 2 / Δ ^ 2 + -(1 / (4 * Δ ^ 2)) * s ^ 2 := by
        have hcomp : t ^ 2 / Δ ^ 2 + -(1 / (4 * Δ ^ 2)) * s ^ 2 -
            (-s ^ 2 / (2 * Δ ^ 2) + -t * s / Δ ^ 2) =
            (s + 2 * t) ^ 2 / (4 * Δ ^ 2) := by
          field_simp [hΔ.ne']; ring
        linarith [div_nonneg (sq_nonneg (s + 2 * t)) (by positivity : 0 ≤ 4 * Δ ^ 2)]
      calc s ^ (2 * H) * Real.exp (-s ^ 2 / (2 * Δ ^ 2)) * Real.exp (-t * s / Δ ^ 2)
          = s ^ (2 * H) * Real.exp (-s ^ 2 / (2 * Δ ^ 2) + -t * s / Δ ^ 2) := by
            rw [Real.exp_add]; ring
        _ ≤ s ^ (2 * H) * Real.exp (t ^ 2 / Δ ^ 2 + -(1 / (4 * Δ ^ 2)) * s ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq_le) (Real.rpow_nonneg hs.out.le _)
        _ = Real.exp (t ^ 2 / Δ ^ 2) * (s ^ (2 * H) * Real.exp (-(1 / (4 * Δ ^ 2)) * s ^ 2)) := by
            rw [Real.exp_add]; ring
  have hsplit :
      ∫ s : ℝ, |s| ^ (2 * H) * Real.exp (-s ^ 2 / (2 * Δ ^ 2)) * Real.exp (t * s / Δ ^ 2) =
        2 * ∫ s : ℝ in Ioi (0 : ℝ), s ^ (2 * H) * Real.exp (-s ^ 2 / (2 * Δ ^ 2)) *
          Real.cosh (t * s / Δ ^ 2) := by
    let f_sym : ℝ → ℝ := fun s ↦
      |s| ^ (2 * H) * Real.exp (-s ^ 2 / (2 * Δ ^ 2)) * Real.exp (t * s / Δ ^ 2)
    have hIic : IntegrableOn f_sym (Iic (0 : ℝ)) := by
      have hneg_map :
          IntegrableOn ((f_sym ∘ Neg.neg) ∘ Neg.neg) (Neg.neg ⁻¹' Ioi (0 : ℝ)) ↔
            IntegrableOn (f_sym ∘ Neg.neg) (Ioi (0 : ℝ)) :=
        (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (MeasurableEquiv.neg ℝ).measurableEmbedding
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
      have hcomp_id : (f_sym ∘ Neg.neg) ∘ Neg.neg = f_sym := by
        ext s; simp [Function.comp_def]
      rw [hpre, hcomp_id] at hneg_map
      have hcongr_ioi : IntegrableOn (f_sym ∘ Neg.neg) (Ioi (0 : ℝ)) := by
        refine hint_neg.congr_fun ?_ measurableSet_Ioi
        intro s hs
        simp [f_sym, g_neg, abs_of_pos hs.out, neg_div]
      have hioi := hneg_map.mpr hcongr_ioi
      exact hioi.congr_set_ae Iio_ae_eq_Iic.symm
    have hIoi : IntegrableOn f_sym (Ioi (0 : ℝ)) := by
      refine hint_pos.congr_fun ?_ measurableSet_Ioi
      intro s hs; simp [f_sym, g_pos, abs_of_pos hs.out]
    change ∫ s : ℝ, f_sym s = _
    rw [← setIntegral_univ, ← Iic_union_Ioi,
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic hIoi]
    have hIic_eq : ∫ s : ℝ in Iic (0 : ℝ), f_sym s = ∫ s : ℝ in Ioi (0 : ℝ), g_neg s := by
      rw [← setIntegral_congr_set Iio_ae_eq_Iic]
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
      have hcomp_id : ∀ s : ℝ, (f_sym ∘ Neg.neg) (-s) = f_sym s := fun s ↦ by
        simp
      calc ∫ s : ℝ in Iio (0 : ℝ), f_sym s
          = ∫ s : ℝ in Neg.neg ⁻¹' Ioi (0 : ℝ), (f_sym ∘ Neg.neg) (-s) := by
            rw [hpre]
            refine setIntegral_congr_fun measurableSet_Iio fun s _ ↦ (hcomp_id s).symm
        _ = ∫ s : ℝ in Ioi (0 : ℝ), (f_sym ∘ Neg.neg) s :=
            (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
              (MeasurableEquiv.neg ℝ).measurableEmbedding (f_sym ∘ Neg.neg) (Ioi (0 : ℝ))
        _ = ∫ s : ℝ in Ioi (0 : ℝ), g_neg s := by
            refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
            simp [f_sym, g_neg, abs_of_pos hs.out, neg_div]
    have hIoi_eq : ∫ s : ℝ in Ioi (0 : ℝ), f_sym s = ∫ s : ℝ in Ioi (0 : ℝ), g_pos s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      simp [f_sym, g_pos, abs_of_pos hs.out]
    rw [hIic_eq, hIoi_eq, ← integral_add hint_neg hint_pos, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    dsimp only [g_neg, g_pos]
    rw [Real.cosh_eq]
    ring
  rw [hshift, hdecomp, integral_const_mul, hsplit,
    integral_rpow_mul_gaussian_mul_cosh hH₁ hΔ]
  have hkummer := Real.kummerM_kummer_transform (H + 1 / 2) half_add_natCast_ne_zero
    (t ^ 2 / (2 * Δ ^ 2))
  have hsub : (1 / 2 : ℝ) - (H + 1 / 2) = -H := by ring
  have hneg_arg : -(t ^ 2 / (2 * Δ ^ 2)) = -t ^ 2 / (2 * Δ ^ 2) := by ring
  rw [hsub, hneg_arg] at hkummer
  have hpow2Δ : (2 * Δ ^ 2) ^ (H + 1 / 2) =
      (2 : ℝ) ^ (H + 1 / 2) * Δ ^ (2 * H + 1) := by
    rw [Real.mul_rpow (by norm_num) (sq_nonneg Δ), ← Real.rpow_natCast Δ 2,
      ← Real.rpow_mul hΔ.le]
    congr 1; push_cast; ring
  have hsqrt : Real.sqrt (2 * Real.pi * Δ ^ 2) =
      Real.sqrt 2 * Real.sqrt Real.pi * Δ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hΔ.le]
  have h2_rel : (2 : ℝ) ^ (H + 1 / 2) / Real.sqrt 2 = (2 : ℝ) ^ H := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub zero_lt_two]
    congr 1; ring
  have hΔ_rel : Δ ^ (2 * H + 1) / Δ = Δ ^ (2 * H) := by
    rw [Real.rpow_add hΔ, Real.rpow_one, mul_div_cancel_right₀ _ hΔ.ne']
  have h2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hΔ_ne : Δ ≠ 0 := hΔ.ne'
  rw [bareOptimalPathOfMultiplier_apply]
  dsimp only [c₀]
  calc lam * ((D * Real.exp (-t ^ 2 / (2 * Δ ^ 2)) / Real.sqrt (2 * Real.pi * Δ ^ 2)) *
        (2 * ((1 / 2 : ℝ) * (2 * Δ ^ 2) ^ (H + 1 / 2) * Real.Gamma (H + 1 / 2) *
          Real.kummerM (H + 1 / 2) (1 / 2) (t ^ 2 / (2 * Δ ^ 2)))))
      = ((2 : ℝ) ^ (H + 1 / 2) / Real.sqrt 2) * (Δ ^ (2 * H + 1) / Δ) *
          D * lam * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi *
          (Real.exp (-t ^ 2 / (2 * Δ ^ 2)) *
            Real.kummerM (H + 1 / 2) (1 / 2) (t ^ 2 / (2 * Δ ^ 2))) := by
          rw [hpow2Δ, hsqrt]
          field_simp [h2_ne, hpi_ne, hΔ_ne]
    _ = (2 : ℝ) ^ H * D * lam * Δ ^ (2 * H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi *
          Real.kummerM (-H) (1 / 2) (-t ^ 2 / (2 * Δ ^ 2)) := by
          rw [h2_rel, hΔ_rel, hkummer, ← mul_assoc (Real.exp _), ← Real.exp_add]
          have hexp0 : -t ^ 2 / (2 * Δ ^ 2) + t ^ 2 / (2 * Δ ^ 2) = 0 := by ring
          rw [hexp0, Real.exp_zero, one_mul]
          ring

/-- Gamma-function form of the Gaussian-filtered optimal path integral (Eq. (34), `\label{intX}`):
`\int_{-\infty}^\infty g_\Delta(t) x_\lambda(t)\,dt =`
`D \lambda (2\Delta)^{2H} \Gamma(H + 1/2) / \sqrt{\pi}`. -/
theorem integral_gaussianFilter_mul_bareOptimalPathOfMultiplier_eq_gamma {D H Δ : ℝ}
    (_hD : 0 < D) (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (hΔ : 0 < Δ) (lam : ℝ) :
    ∫ t : ℝ, gaussianFilter Δ t * bareOptimalPathOfMultiplier D H Δ lam t =
      D * lam * (2 * Δ) ^ (2 * H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi := by
  have heq :
      (fun t : ℝ ↦ gaussianFilter Δ t * bareOptimalPathOfMultiplier D H Δ lam t) =
        fun t : ℝ ↦
          ((2 : ℝ) ^ H * D * lam * Δ ^ (2 * H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi) *
            (gaussianFilter Δ (0 - t) * Real.kummerM (-H) (1 / 2) (-t ^ 2 / (2 * Δ ^ 2))) := by
    ext t
    rw [bareOptimalPathOfMultiplier_apply, zero_sub, gaussianFilter_even]
    ring
  rw [heq, integral_const_mul, integral_gaussianFilter_mul_kummerM hH₁ hH₀ hΔ 0]
  have hzero : -(0 : ℝ) ^ 2 / (4 * Δ ^ 2) = 0 := by norm_num
  rw [hzero, Real.kummerM_zero_right, mul_one]
  have h2pow : (2 : ℝ) ^ H * (2 : ℝ) ^ H = (2 : ℝ) ^ (2 * H) := by
    rw [← Real.rpow_add zero_lt_two]
    congr 1; ring
  have h2Δ : (2 * Δ) ^ (2 * H) = (2 : ℝ) ^ (2 * H) * Δ ^ (2 * H) :=
    Real.mul_rpow zero_le_two hΔ.le
  rw [h2Δ, ← h2pow]
  ring

/-- Trigonometric/Gamma-reflection form of the Gaussian-filtered optimal path integral
(Eq. (34), `\label{intX}`):
`\int_{-\infty}^\infty g_\Delta(t) x_\lambda(t)\,dt =`
`-D \lambda \Delta^{2H} \sin(\pi H) \Gamma(-H) \Gamma(2H + 1) / \pi`. -/
theorem integral_gaussianFilter_mul_bareOptimalPathOfMultiplier_eq_sin {D H Δ : ℝ}
    (hD : 0 < D) (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (hΔ : 0 < Δ) (lam : ℝ) :
    ∫ t : ℝ, gaussianFilter Δ t * bareOptimalPathOfMultiplier D H Δ lam t =
      -D * lam * Δ ^ (2 * H) * Real.sin (Real.pi * H) *
        Real.Gamma (-H) * Real.Gamma (2 * H + 1) / Real.pi := by
  rw [integral_gaussianFilter_mul_bareOptimalPathOfMultiplier_eq_gamma hD hH₁ hH₀ hΔ lam]
  have hbridge := gamma_reflection_duplication_bridge hH₁ hH₀
  have h2Δ : (2 * Δ) ^ (2 * H) = (2 : ℝ) ^ (2 * H) * Δ ^ (2 * H) :=
    Real.mul_rpow zero_le_two hΔ.le
  rw [h2Δ]
  calc D * lam * ((2 : ℝ) ^ (2 * H) * Δ ^ (2 * H)) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi
      = D * lam * Δ ^ (2 * H) *
          ((2 : ℝ) ^ (2 * H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi) := by ring
    _ = D * lam * Δ ^ (2 * H) *
          (-2 * Real.sin (Real.pi * H) * Real.Gamma (2 * H + 1) * Real.Gamma (-H) /
            (2 * Real.pi)) := by rw [← hbridge]
    _ = -D * lam * Δ ^ (2 * H) * Real.sin (Real.pi * H) *
          Real.Gamma (-H) * Real.Gamma (2 * H + 1) / Real.pi := by ring

/-- Combined evaluation of both equivalent forms in Eq. (34) (`\label{intX}`) for
`\int_{-\infty}^\infty g_\Delta(t) x_\lambda(t)\,dt`. -/
theorem integral_gaussianFilter_mul_bareOptimalPathOfMultiplier {D H Δ : ℝ}
    (hD : 0 < D) (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (hΔ : 0 < Δ) (lam : ℝ) :
    (∫ t : ℝ, gaussianFilter Δ t * bareOptimalPathOfMultiplier D H Δ lam t =
      -D * lam * Δ ^ (2 * H) * Real.sin (Real.pi * H) *
        Real.Gamma (-H) * Real.Gamma (2 * H + 1) / Real.pi) ∧
    (∫ t : ℝ, gaussianFilter Δ t * bareOptimalPathOfMultiplier D H Δ lam t =
      D * lam * (2 * Δ) ^ (2 * H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi) :=
  ⟨integral_gaussianFilter_mul_bareOptimalPathOfMultiplier_eq_sin hD hH₁ hH₀ hΔ lam,
   integral_gaussianFilter_mul_bareOptimalPathOfMultiplier_eq_gamma hD hH₁ hH₀ hΔ lam⟩

/-- Substituting `\lambda = \lambda(X)` into `x_\lambda(t)` yields the conditioned bare optimal
path `x(t)` (Eq. (36), `\label{xopt}`). -/
theorem bareOptimalPathOfMultiplier_optimalLagrangeMultiplier {D H Δ : ℝ} (hD : 0 < D)
    (hH₁ : -1 / 2 < H) (hΔ : 0 < Δ) (X t : ℝ) :
    bareOptimalPathOfMultiplier D H Δ (optimalLagrangeMultiplier D H Δ X) t =
      bareOptimalPath H Δ X t := by
  rw [bareOptimalPathOfMultiplier_apply, optimalLagrangeMultiplier_apply, bareOptimalPath_apply]
  have h2Δ : (2 * Δ) ^ (-2 * H) = (2 : ℝ) ^ (-2 * H) * Δ ^ (-2 * H) :=
    Real.mul_rpow zero_le_two hΔ.le
  have h2_comb : (2 : ℝ) ^ H * (2 : ℝ) ^ (-2 * H) = (2 : ℝ) ^ (-H) := by
    rw [← Real.rpow_add zero_lt_two]
    congr 1; ring
  have hΔ_comb : Δ ^ (2 * H) * Δ ^ (-2 * H) = 1 := by
    rw [← Real.rpow_add hΔ]
    simp
  have hD_ne : D ≠ 0 := hD.ne'
  have hG_ne : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [h2Δ]
  calc (2 : ℝ) ^ H * D * (Real.sqrt Real.pi * ((2 : ℝ) ^ (-2 * H) * Δ ^ (-2 * H)) * X /
          (D * Real.Gamma (H + 1 / 2))) * Δ ^ (2 * H) * Real.Gamma (H + 1 / 2) /
          Real.sqrt Real.pi *
        Real.kummerM (-H) (1 / 2) (-t ^ 2 / (2 * Δ ^ 2))
      = X * ((2 : ℝ) ^ H * (2 : ℝ) ^ (-2 * H)) * (Δ ^ (2 * H) * Δ ^ (-2 * H)) *
          Real.kummerM (-H) (1 / 2) (-t ^ 2 / (2 * Δ ^ 2)) := by
        field_simp [hD_ne, hG_ne, hpi_ne]
        rw [show (2 * H + 1) / 2 = H + 1 / 2 by ring,
          mul_right_comm X (Real.Gamma (H + 1 / 2)), mul_div_cancel_right₀ _ hG_ne]
    _ = X * (2 : ℝ) ^ (-H) * Real.kummerM (-H) (1 / 2) (-t ^ 2 / (2 * Δ ^ 2)) := by
        rw [h2_comb, hΔ_comb, mul_one]

/-- Verification of the conditioning constraint `\int_{-\infty}^\infty g_\Delta(t) x(t)\,dt = X`
(Eq. (29), `\label{X}`). -/
theorem integral_gaussianFilter_mul_bareOptimalPath {H Δ : ℝ} (hH₁ : -1 / 2 < H) (hH₀ : H < 0)
    (hΔ : 0 < Δ) (X : ℝ) :
    ∫ t : ℝ, gaussianFilter Δ t * bareOptimalPath H Δ X t = X := by
  have heq : (fun t : ℝ ↦ gaussianFilter Δ t * bareOptimalPath H Δ X t) =
      fun t : ℝ ↦ gaussianFilter Δ t *
        bareOptimalPathOfMultiplier 1 H Δ (optimalLagrangeMultiplier 1 H Δ X) t := by
    ext t
    rw [bareOptimalPathOfMultiplier_optimalLagrangeMultiplier zero_lt_one hH₁ hΔ X t]
  rw [heq, integral_gaussianFilter_mul_bareOptimalPathOfMultiplier_eq_gamma zero_lt_one hH₁ hH₀
    hΔ (optimalLagrangeMultiplier 1 H Δ X), optimalLagrangeMultiplier_apply]
  have h2Δ_inv : (2 * Δ) ^ (-2 * H) * (2 * Δ) ^ (2 * H) = 1 := by
    rw [← Real.rpow_add (by positivity : 0 < 2 * Δ)]
    simp
  have hG_ne : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  calc 1 * (Real.sqrt Real.pi * (2 * Δ) ^ (-2 * H) * X / (1 * Real.Gamma (H + 1 / 2))) *
        (2 * Δ) ^ (2 * H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi
      = X * ((2 * Δ) ^ (-2 * H) * (2 * Δ) ^ (2 * H)) := by
        field_simp [hG_ne, hpi_ne]
        rw [show (2 * H + 1) / 2 = H + 1 / 2 by ring]
        exact mul_div_cancel_right₀ _ hG_ne
    _ = X := by rw [h2Δ_inv, mul_one]

/-! ### Section 3.2: RKHS / Gaussian Action Variational Optimality (Eqs. (26)–(32), (39)–(41)) -/

/-- Hilbert-space / RKHS variational optimality of the conditioned Gaussian optimal state
`x_0 = (X / \langle \varphi, \varphi \rangle) \varphi` (Eqs. (26)–(32), (39)–(41)):
for any nonzero constraint generator `\varphi` in a real inner-product space `E` and any target
`X \in \mathbb{R}`, `x_0` satisfies `\langle x_0, \varphi \rangle = X`, achieves action
`(1 / 2) \langle x_0, x_0 \rangle = X^2 / (2 \langle \varphi, \varphi \rangle)`, and strictly
minimizes `(1 / 2) \langle x, x \rangle` over all admissible states `x_0 + h` with
`\langle h, \varphi \rangle = 0`. -/
theorem rkhs_action_minimizer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {phi : E} (hphi : phi ≠ 0) (X : ℝ) :
    let lam : ℝ := X / ⟪phi, phi⟫_ℝ
    let x₀ : E := lam • phi
    ⟪x₀, phi⟫_ℝ = X ∧
      (1 / 2 : ℝ) * ⟪x₀, x₀⟫_ℝ = X ^ 2 / (2 * ⟪phi, phi⟫_ℝ) ∧
      ∀ h : E, ⟪h, phi⟫_ℝ = 0 →
        (1 / 2 : ℝ) * ⟪x₀ + h, x₀ + h⟫_ℝ =
          (1 / 2 : ℝ) * ⟪x₀, x₀⟫_ℝ + (1 / 2 : ℝ) * ⟪h, h⟫_ℝ ∧
        (1 / 2 : ℝ) * ⟪x₀, x₀⟫_ℝ ≤ (1 / 2 : ℝ) * ⟪x₀ + h, x₀ + h⟫_ℝ ∧
        ((1 / 2 : ℝ) * ⟪x₀ + h, x₀ + h⟫_ℝ = (1 / 2 : ℝ) * ⟪x₀, x₀⟫_ℝ ↔ h = 0) := by
  intro lam x₀
  have hphi_norm_ne : ⟪phi, phi⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hphi
  have hx₀_phi : ⟪x₀, phi⟫_ℝ = X := by
    dsimp only [x₀, lam]
    rw [real_inner_smul_left, div_mul_cancel₀ _ hphi_norm_ne]
  have hx₀_norm : (1 / 2 : ℝ) * ⟪x₀, x₀⟫_ℝ = X ^ 2 / (2 * ⟪phi, phi⟫_ℝ) := by
    dsimp only [x₀, lam]
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp [hphi_norm_ne]
  refine ⟨hx₀_phi, hx₀_norm, fun h hh ↦ ?_⟩
  have hx₀_h : ⟪x₀, h⟫_ℝ = 0 := by
    dsimp only [x₀]
    rw [real_inner_smul_left, real_inner_comm, hh, mul_zero]
  have hh_x₀ : ⟪h, x₀⟫_ℝ = 0 := by
    rw [real_inner_comm, hx₀_h]
  have hpyth : (1 / 2 : ℝ) * ⟪x₀ + h, x₀ + h⟫_ℝ =
      (1 / 2 : ℝ) * ⟪x₀, x₀⟫_ℝ + (1 / 2 : ℝ) * ⟪h, h⟫_ℝ := by
    rw [inner_add_left, inner_add_right, inner_add_right, hx₀_h, hh_x₀]
    ring
  have hh_nonneg : 0 ≤ (1 / 2 : ℝ) * ⟪h, h⟫_ℝ :=
    mul_nonneg (by norm_num) (real_inner_self_nonneg)
  refine ⟨hpyth, by linarith, ?_⟩
  rw [hpyth]
  constructor
  · intro heq
    have hhh0 : ⟪h, h⟫_ℝ = 0 := by linarith
    exact inner_self_eq_zero.mp hhh0
  · rintro rfl
    simp

/-- Action shortcut and variance consistency (Eqs. (31), (38), `\label{shortcut}`,
`\label{actionm=2}`):
`S(X, H, \Delta) = X^2 / (2 \mathrm{Var}(H, \Delta))` for `-1 / 2 < H`, `0 < D`, and
`0 < \Delta`. -/
theorem optimalAction_eq_sq_div_two_variance {D H Δ : ℝ} (hD : 0 < D) (hH₁ : -1 / 2 < H)
    (hΔ : 0 < Δ) (X : ℝ) :
    optimalAction D H Δ X = X ^ 2 / (2 * smoothedFbmVariance D H Δ) := by
  rw [optimalAction_apply, smoothedFbmVariance_apply]
  have h2Δ : (2 * Δ) ^ (2 * H) = (2 : ℝ) ^ (2 * H) * Δ ^ (2 * H) :=
    Real.mul_rpow zero_le_two hΔ.le
  have h2_rel : (2 : ℝ) ^ (-2 * H - 1) * (2 : ℝ) ^ (2 * H) * 2 = 1 := by
    rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add_one two_ne_zero]
    have hexp0 : -2 * H - 1 + 2 * H + 1 = 0 := by ring
    rw [hexp0, Real.rpow_zero]
  have hΔ_rel : Δ ^ (-2 * H) * Δ ^ (2 * H) = 1 := by
    rw [← Real.rpow_add hΔ]
    simp
  have hD_ne : D ≠ 0 := hD.ne'
  have hG_ne : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2_ne : (2 : ℝ) ^ (2 * H) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hΔ_ne : Δ ^ (2 * H) ≠ 0 := (Real.rpow_pos_of_pos hΔ _).ne'
  rw [h2Δ]
  calc (2 : ℝ) ^ (-2 * H - 1) * Real.sqrt Real.pi * Δ ^ (-2 * H) * X ^ 2 /
        (D * Real.Gamma (H + 1 / 2))
      = ((2 : ℝ) ^ (-2 * H - 1) * (2 : ℝ) ^ (2 * H) * 2) * (Δ ^ (-2 * H) * Δ ^ (2 * H)) *
          (X ^ 2 / (2 * (D * ((2 : ℝ) ^ (2 * H) * Δ ^ (2 * H)) * Real.Gamma (H + 1 / 2) /
            Real.sqrt Real.pi))) := by
        field_simp [hD_ne, hG_ne, hpi_ne, h2_ne, hΔ_ne]
    _ = X ^ 2 / (2 * (D * ((2 : ℝ) ^ (2 * H) * Δ ^ (2 * H)) * Real.Gamma (H + 1 / 2) /
          Real.sqrt Real.pi)) := by
        rw [h2_rel, hΔ_rel, one_mul, one_mul]

/-- Direct identification between the RKHS minimal action `(1 / 2) \langle x_0, x_0 \rangle`
when `\langle \varphi, \varphi \rangle = \mathrm{Var}(H, \Delta)` and `optimalAction D H Δ X`. -/
theorem rkhs_optimalAction_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D H Δ : ℝ} (hD : 0 < D) (hH₁ : -1 / 2 < H) (hΔ : 0 < Δ)
    {phi : E} (hphi_norm : ⟪phi, phi⟫_ℝ = smoothedFbmVariance D H Δ) (X : ℝ) :
    (1 / 2 : ℝ) * ⟪(X / ⟪phi, phi⟫_ℝ) • phi, (X / ⟪phi, phi⟫_ℝ) • phi⟫_ℝ =
      optimalAction D H Δ X := by
  have hvar_pos : 0 < smoothedFbmVariance D H Δ := smoothedFbmVariance_pos hD hH₁ hΔ
  have hphi_ne : phi ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hphi_norm
    linarith
  obtain ⟨_, hact, _⟩ := rkhs_action_minimizer hphi_ne X
  rw [hact, hphi_norm, ← optimalAction_eq_sq_div_two_variance hD hH₁ hΔ X]

/-! ### Section 3.3: Short- and Long-Time Asymptotics and Peak Maximum (Eq. (37)) -/

/-- Peak value `x(0) = X \cdot 2^{-H}` of the bare optimal path at `t = 0`, independent of the
smoothing scale `\Delta` (Eq. (37), `\label{asympx}`). -/
theorem bareOptimalPath_zero (H Δ X : ℝ) :
    bareOptimalPath H Δ X 0 = X * (2 : ℝ) ^ (-H) := by
  simp [bareOptimalPath_apply, Real.kummerM_zero_right]

/-- Even symmetry `x(-t) = x(t)` of the bare optimal path. -/
theorem bareOptimalPath_even (H Δ X t : ℝ) :
    bareOptimalPath H Δ X (-t) = bareOptimalPath H Δ X t := by
  simp [bareOptimalPath_apply]

/-- Zero first derivative `HasDerivAt (bareOptimalPath H Δ X) 0 0` at the peak `t = 0`. -/
theorem hasDerivAt_bareOptimalPath_zero (H : ℝ) {Δ : ℝ} (_hΔ : 0 < Δ) (X : ℝ) :
    HasDerivAt (bareOptimalPath H Δ X) 0 0 := by
  have harg : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (2 * Δ ^ 2)) 0 0 := by
    have hsq : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-(2 * (0 : ℝ))) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).fun_neg
    convert hsq.div_const (2 * Δ ^ 2) using 1
    simp
  have hM : HasDerivAt (fun t : ℝ ↦ Real.kummerM (-H) (1 / 2) (-t ^ 2 / (2 * Δ ^ 2)))
      ((-H) / (1 / 2) * Real.kummerM (-H + 1) (1 / 2 + 1) (-0 ^ 2 / (2 * Δ ^ 2)) * 0) 0 :=
    (Real.hasDerivAt_kummerM (-H) half_add_natCast_ne_zero _).comp 0 harg
  have heq : bareOptimalPath H Δ X =
      fun t : ℝ ↦ (X * (2 : ℝ) ^ (-H)) *
        Real.kummerM (-H) (1 / 2) (-t ^ 2 / (2 * Δ ^ 2)) :=
    funext fun t ↦ bareOptimalPath_apply H Δ X t
  rw [heq]
  simpa using hM.const_mul (X * (2 : ℝ) ^ (-H))

/-- Zero derivative `deriv (bareOptimalPath H Δ X) 0 = 0` at `t = 0`. -/
theorem deriv_bareOptimalPath_zero (H : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (X : ℝ) :
    deriv (bareOptimalPath H Δ X) 0 = 0 :=
  (hasDerivAt_bareOptimalPath_zero H hΔ X).deriv

/-- Short-time asymptotic expansion of the bare optimal path as `t \to 0` (Eq. (37),
`\label{asympx}`):
`x(t) - X \cdot 2^{-H}(1 + H t^2 / \Delta^2) = O(t^4)` as `t \to 0`. -/
theorem bareOptimalPath_sub_quadratic_isBigO {H Δ : ℝ} (_hH₁ : -1 / 2 < H) (_hH₀ : H < 0)
    (hΔ : 0 < Δ) (X : ℝ) :
    (fun t : ℝ ↦ bareOptimalPath H Δ X t -
      X * (2 : ℝ) ^ (-H) * (1 + H * t ^ 2 / Δ ^ 2)) =O[nhds 0] (fun t : ℝ ↦ t ^ 4) := by
  let f : ℝ → ℝ := Real.kummerM (-H) (1 / 2)
  let g : ℝ → ℝ := fun z ↦ f z - (1 + (-2 * H) * z)
  let g' : ℝ → ℝ := fun z ↦ deriv f z - (-2 * H)
  let g'' : ℝ → ℝ := fun z ↦ deriv (deriv f) z
  have hg'_deriv : ∀ z : ℝ, HasDerivAt g (g' z) z := fun z ↦ by
    have hf := Real.hasDerivAt_kummerM (-H) half_add_natCast_ne_zero z
    rw [← hf.deriv] at hf
    have hlin : HasDerivAt (fun w : ℝ ↦ 1 + (-2 * H) * w) (-2 * H) z := by
      simpa using ((hasDerivAt_id z).const_mul (-2 * H)).const_add 1
    exact hf.sub hlin
  have hg''_deriv : ∀ z : ℝ, HasDerivAt g' (g'' z) z := fun z ↦ by
    have h1 : deriv f = fun w : ℝ ↦ (-2 * H) * Real.kummerM (-H + 1) (3 / 2) w := by
      ext w
      rw [Real.deriv_kummerM (-H) half_add_natCast_ne_zero w]
      have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
      field_simp [hhalf]
      ring
    have hb1 : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun n ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd2 : HasDerivAt (deriv f) (g'' z) z := by
      have hd := (Real.hasDerivAt_kummerM (-H + 1) hb1 z).const_mul (-2 * H)
      have h32 : (3 / 2 : ℝ) ≠ 0 := by norm_num
      have hg''_eq : g'' z = -2 * H * (-H + 1) / (3 / 2) *
          Real.kummerM (-H + 1 + 1) (3 / 2 + 1) z := by
        dsimp only [g'']
        rw [h1, deriv_const_mul _ (Real.hasDerivAt_kummerM (-H + 1) hb1 z).differentiableAt,
          Real.deriv_kummerM (-H + 1) hb1 z]
        field_simp [h32]
      rw [h1, hg''_eq]
      refine hd.congr_deriv ?_
      field_simp [h32]
    exact hd2.sub_const (-2 * H)
  have hg''_cont : Continuous g'' := by
    have hb1 : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun n ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hb2 : ∀ n : ℕ, (3 / 2 + 1 : ℝ) + n ≠ 0 := fun n ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : deriv f = fun w : ℝ ↦ (-2 * H) * Real.kummerM (-H + 1) (3 / 2) w := by
      ext w
      rw [Real.deriv_kummerM (-H) half_add_natCast_ne_zero w]
      have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
      field_simp [hhalf]
      ring
    have hg''_fun : g'' = fun z : ℝ ↦ (-2 * H * (-H + 1) / (3 / 2)) *
        Real.kummerM (-H + 1 + 1) (3 / 2 + 1) z := by
      ext z
      dsimp only [g'']
      rw [h1, deriv_const_mul _ (Real.hasDerivAt_kummerM (-H + 1) hb1 z).differentiableAt,
        Real.deriv_kummerM (-H + 1) hb1 z]
      have h32 : (3 / 2 : ℝ) ≠ 0 := by norm_num
      field_simp [h32]
    rw [hg''_fun]
    exact continuous_const.mul (Real.continuous_kummerM (-H + 1 + 1) hb2)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg''_cont.continuousOn (s := Icc (-1 : ℝ) 1))
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hg'_bound : ∀ y ∈ Icc (-1 : ℝ) 1, |g' y| ≤ M * |y| := by
    intro y hy
    have hg'0 : g' 0 = 0 := by
      dsimp only [g', f]
      rw [Real.deriv_kummerM (-H) half_add_natCast_ne_zero 0, Real.kummerM_zero_right]
      ring
    rcases le_or_gt 0 y with hy0 | hy0
    · have hsub_Icc : Icc (0 : ℝ) y ⊆ Icc (-1 : ℝ) 1 :=
        Icc_subset_Icc (by linarith) hy.2
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g') (f' := g'') (s := Icc (0 : ℝ) y) (C := M)
        (fun w _ ↦ (hg''_deriv w).hasDerivWithinAt)
        (fun w hw ↦ (hM₀ w (hsub_Icc hw)).trans (le_max_left _ _))
        (convex_Icc 0 y) (left_mem_Icc.mpr hy0) (right_mem_Icc.mpr hy0)
      rw [hg'0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmv
      exact hmv
    · have hsub_Icc : Icc y (0 : ℝ) ⊆ Icc (-1 : ℝ) 1 :=
        Icc_subset_Icc hy.1 (by linarith)
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g') (f' := g'') (s := Icc y (0 : ℝ)) (C := M)
        (fun w _ ↦ (hg''_deriv w).hasDerivWithinAt)
        (fun w hw ↦ (hM₀ w (hsub_Icc hw)).trans (le_max_left _ _))
        (convex_Icc y 0) (right_mem_Icc.mpr hy0.le) (left_mem_Icc.mpr hy0.le)
      rw [hg'0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      simpa using hmv
  have hg_bound : ∀ z ∈ Icc (-1 : ℝ) 1, |g z| ≤ M * z ^ 2 := by
    intro z hz
    have hg0 : g 0 = 0 := by
      dsimp only [g, f]; simp [Real.kummerM_zero_right]
    have habs_le : |z| ≤ 1 := abs_le.mpr hz
    have hsub_Icc : Icc (-|z|) |z| ⊆ Icc (-1 : ℝ) 1 :=
      Icc_subset_Icc (neg_le_neg habs_le) habs_le
    have hz_mem : z ∈ Icc (-|z|) |z| := ⟨neg_abs_le z, le_abs_self z⟩
    have h0_mem : (0 : ℝ) ∈ Icc (-|z|) |z| := ⟨by linarith [abs_nonneg z], abs_nonneg z⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := g') (s := Icc (-|z|) |z|) (C := M * |z|)
      (fun y _ ↦ (hg'_deriv y).hasDerivWithinAt)
      (fun y hy ↦ by
        rw [Real.norm_eq_abs]
        exact (hg'_bound y (hsub_Icc hy)).trans
          (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hy.1, hy.2⟩) hM_nn))
      (convex_Icc (-|z|) |z|) h0_mem hz_mem
    rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, mul_assoc, ← sq, sq_abs] at hmv
    exact hmv
  rw [Asymptotics.isBigO_iff]
  refine ⟨|X * (2 : ℝ) ^ (-H)| * (M / (4 * Δ ^ 4)), ?_⟩
  have hnhds : ∀ᶠ t : ℝ in nhds 0, |t| < Δ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hΔ] with t ht
    simpa [Real.dist_eq] using ht
  filter_upwards [hnhds] with t ht
  let z : ℝ := -t ^ 2 / (2 * Δ ^ 2)
  have hz_mem : z ∈ Icc (-1 : ℝ) 1 := by
    have ht_sq : t ^ 2 ≤ Δ ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hΔ]; exact ht.le)
    constructor
    · dsimp only [z]
      rw [neg_div, neg_le]
      have hdiv : t ^ 2 / (2 * Δ ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [sq_nonneg Δ]
      linarith
    · dsimp only [z]
      have hnonpos : -t ^ 2 / (2 * Δ ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg t]) (by positivity)
      linarith
  have hdiff : bareOptimalPath H Δ X t - X * (2 : ℝ) ^ (-H) * (1 + H * t ^ 2 / Δ ^ 2) =
      (X * (2 : ℝ) ^ (-H)) * g z := by
    rw [bareOptimalPath_apply]
    dsimp only [g, f, z]
    have hlin : 1 + (-2 * H) * (-t ^ 2 / (2 * Δ ^ 2)) = 1 + H * t ^ 2 / Δ ^ 2 := by
      field_simp [hΔ.ne']
    rw [hlin]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff, abs_mul,
    abs_of_nonneg (Even.pow_nonneg ⟨2, rfl⟩ t)]
  have hgz := hg_bound z hz_mem
  have hz_sq : z ^ 2 = t ^ 4 / (4 * Δ ^ 4) := by
    dsimp only [z]
    field_simp [hΔ.ne']
    ring
  rw [hz_sq] at hgz
  have hstep : |g z| ≤ M / (4 * Δ ^ 4) * t ^ 4 := by
    calc |g z| ≤ M * (t ^ 4 / (4 * Δ ^ 4)) := hgz
      _ = M / (4 * Δ ^ 4) * t ^ 4 := by ring
  calc |X * (2 : ℝ) ^ (-H)| * |g z|
      ≤ |X * (2 : ℝ) ^ (-H)| * (M / (4 * Δ ^ 4) * t ^ 4) :=
        mul_le_mul_of_nonneg_left hstep (abs_nonneg _)
    _ = |X * (2 : ℝ) ^ (-H)| * (M / (4 * Δ ^ 4)) * t ^ 4 := by ring

/-- Global peak bound: for `-1 / 2 < H < 0`, `0 < \Delta`, and `0 \le X`, the bare optimal path
attains its global maximum at `t = 0` (`x(t) \le x(0)` for all `t \in \mathbb{R}`). -/
theorem bareOptimalPath_le_zero {H Δ X : ℝ} (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (hΔ : 0 < Δ)
    (hX : 0 ≤ X) (t : ℝ) :
    bareOptimalPath H Δ X t ≤ bareOptimalPath H Δ X 0 := by
  rw [bareOptimalPath_apply, bareOptimalPath_zero]
  have hM_le : Real.kummerM (-H) (1 / 2) (-t ^ 2 / (2 * Δ ^ 2)) ≤ 1 := by
    refine Real.kummerM_le_one (by linarith) (by linarith) ?_
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg t]) (by positivity)
  have hpref_nn : 0 ≤ X * (2 : ℝ) ^ (-H) :=
    mul_nonneg hX (Real.rpow_nonneg zero_le_two _)
  exact mul_le_of_le_one_right hpref_nn hM_le

/-- Long-time algebraic tail ratio as `t \to +\infty` (Eq. (37), `\label{asympx}`):
`x(t) / (X (2^{-2H} \sqrt{\pi} / \Gamma(H + 1/2)) (|t| / \Delta)^{2H}) \to 1`. -/
theorem tendsto_bareOptimalPath_div_asymp_atTop {H Δ X : ℝ} (hH₁ : -1 / 2 < H) (hH₀ : H < 0)
    (hΔ : 0 < Δ) (hX : X ≠ 0) :
    Tendsto
      (fun t : ℝ ↦ bareOptimalPath H Δ X t /
        (X * ((2 : ℝ) ^ (-2 * H) * Real.sqrt Real.pi / Real.Gamma (H + 1 / 2)) *
          (|t| / Δ) ^ (2 * H)))
      atTop (𝓝 1) := by
  have ha : 0 < -H := by linarith
  have hab : -H < 1 / 2 := by linarith
  have hlim_u := Real.tendsto_rpow_mul_kummerM_neg ha hab
  rw [show (1 / 2 : ℝ) - (-H) = H + 1 / 2 by ring, Real.Gamma_one_half_eq] at hlim_u
  have hu_tendsto : Tendsto (fun t : ℝ ↦ t ^ 2 / (2 * Δ ^ 2)) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity : 0 < 2 * Δ ^ 2))
  have hcomp := (hlim_u.comp hu_tendsto).const_mul (Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi)
  have hG_ne : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hlim_one : Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi *
      (Real.sqrt Real.pi / Real.Gamma (H + 1 / 2)) = 1 := by
    field_simp [hG_ne, hpi_ne]
    rw [show (H * 2 + 1) / 2 = H + 1 / 2 by ring]
    exact div_self hG_ne
  rw [hlim_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_def]
  rw [bareOptimalPath_apply, abs_of_pos ht]
  have htΔ_pos : 0 < t / Δ := div_pos ht hΔ
  have hu_eq : t ^ 2 / (2 * Δ ^ 2) = (1 / 2 : ℝ) * (t / Δ) ^ 2 := by
    field_simp [hΔ.ne']
  have hu_rpow : (t ^ 2 / (2 * Δ ^ 2)) ^ (-H) = (2 : ℝ) ^ H * ((t / Δ) ^ (2 * H))⁻¹ := by
    rw [hu_eq, Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_two (t / Δ),
      ← Real.rpow_mul htΔ_pos.le, one_div, Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two, neg_neg, ← Real.rpow_neg htΔ_pos.le]
    congr 2; ring
  have h2_rel : (2 : ℝ) ^ (-H) / (2 : ℝ) ^ (-2 * H) = (2 : ℝ) ^ H := by
    rw [← Real.rpow_sub zero_lt_two]
    congr 1; ring
  have hpow_ne : (t / Δ) ^ (2 * H) ≠ 0 := (Real.rpow_pos_of_pos htΔ_pos _).ne'
  have h2m_ne : (2 : ℝ) ^ (-2 * H) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  rw [hu_rpow, show -(t ^ 2 / (2 * Δ ^ 2)) = -t ^ 2 / (2 * Δ ^ 2) by ring]
  calc Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi *
        ((2 : ℝ) ^ H * ((t / Δ) ^ (2 * H))⁻¹ *
          Real.kummerM (-H) (1 / 2) (-t ^ 2 / (2 * Δ ^ 2)))
      = ((2 : ℝ) ^ (-H) / (2 : ℝ) ^ (-2 * H)) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi *
          ((t / Δ) ^ (2 * H))⁻¹ * Real.kummerM (-H) (1 / 2) (-t ^ 2 / (2 * Δ ^ 2)) := by
        rw [h2_rel]
        ring
    _ = X * (2 : ℝ) ^ (-H) * Real.kummerM (-H) (1 / 2) (-t ^ 2 / (2 * Δ ^ 2)) /
          (X * ((2 : ℝ) ^ (-2 * H) * Real.sqrt Real.pi / Real.Gamma (H + 1 / 2)) *
            (t / Δ) ^ (2 * H)) := by
        field_simp [hX, hG_ne, hpi_ne, h2m_ne, hpow_ne]

/-- Long-time algebraic tail ratio as `t \to -\infty` (Eq. (37), `\label{asympx}`):
`x(t) / (X (2^{-2H} \sqrt{\pi} / \Gamma(H + 1/2)) (|t| / \Delta)^{2H}) \to 1`. -/
theorem tendsto_bareOptimalPath_div_asymp_atBot {H Δ X : ℝ} (hH₁ : -1 / 2 < H) (hH₀ : H < 0)
    (hΔ : 0 < Δ) (hX : X ≠ 0) :
    Tendsto
      (fun t : ℝ ↦ bareOptimalPath H Δ X t /
        (X * ((2 : ℝ) ^ (-2 * H) * Real.sqrt Real.pi / Real.Gamma (H + 1 / 2)) *
          (|t| / Δ) ^ (2 * H)))
      atBot (𝓝 1) := by
  have htop := (tendsto_bareOptimalPath_div_asymp_atTop hH₁ hH₀ hΔ hX).comp tendsto_neg_atBot_atTop
  refine htop.congr fun t ↦ ?_
  simp

/-- Boundary condition `x(t) \to 0` as `t \to +\infty` (Eq. (28), `\label{BCs}`). -/
theorem tendsto_bareOptimalPath_atTop {H Δ : ℝ} (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (hΔ : 0 < Δ)
    (X : ℝ) :
    Tendsto (bareOptimalPath H Δ X) atTop (𝓝 0) := by
  by_cases hX : X = 0
  · subst hX
    have heq : bareOptimalPath H Δ 0 = fun _ : ℝ ↦ (0 : ℝ) := by
      ext t; simp [bareOptimalPath_apply]
    rw [heq]
    exact tendsto_const_nhds
  · let C : ℝ := X * ((2 : ℝ) ^ (-2 * H) * Real.sqrt Real.pi / Real.Gamma (H + 1 / 2))
    have hratio := tendsto_bareOptimalPath_div_asymp_atTop hH₁ hH₀ hΔ hX
    have hpow0 : Tendsto (fun t : ℝ ↦ C * (|t| / Δ) ^ (2 * H)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun t : ℝ ↦ |t| / Δ) atTop atTop :=
        tendsto_abs_atTop_atTop.atTop_div_const hΔ
      have hrpow : Tendsto (fun t : ℝ ↦ (|t| / Δ) ^ (2 * H)) atTop (𝓝 0) := by
        have h1 := (tendsto_rpow_neg_atTop (by linarith : 0 < -(2 * H))).comp hdiv
        refine h1.congr fun t ↦ ?_
        dsimp only [Function.comp_def]
        rw [neg_neg]
      simpa using hrpow.const_mul C
    have hprod : Tendsto
        (fun t : ℝ ↦ (bareOptimalPath H Δ X t / (C * (|t| / Δ) ^ (2 * H))) *
          (C * (|t| / Δ) ^ (2 * H)))
        atTop (𝓝 (1 * 0)) :=
      hratio.mul hpow0
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hC_ne : C ≠ 0 := by
      dsimp only [C]
      have h2_ne : (2 : ℝ) ^ (-2 * H) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
      have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
      have hG_ne : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      positivity
    have hpow_ne : (|t| / Δ) ^ (2 * H) ≠ 0 :=
      (Real.rpow_pos_of_pos (div_pos (abs_pos.mpr ht.ne') hΔ) _).ne'
    exact div_mul_cancel₀ _ (mul_ne_zero hC_ne hpow_ne)

/-- Boundary condition `x(t) \to 0` as `t \to -\infty` (Eq. (28), `\label{BCs}`). -/
theorem tendsto_bareOptimalPath_atBot {H Δ : ℝ} (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (hΔ : 0 < Δ)
    (X : ℝ) :
    Tendsto (bareOptimalPath H Δ X) atBot (𝓝 0) := by
  have htop := (tendsto_bareOptimalPath_atTop hH₁ hH₀ hΔ X).comp tendsto_neg_atBot_atTop
  refine htop.congr fun t ↦ ?_
  exact bareOptimalPath_even H Δ X t

/-! ### Section 3.4: Action Derivative Shortcut (Eqs. (31), (38)) -/

/-- Conjugate variable derivative relation `dS / dX = \lambda(X)` (Eq. (31), `\label{shortcut}`). -/
theorem hasDerivAt_optimalAction (D H : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (X : ℝ) :
    HasDerivAt (optimalAction D H Δ) (optimalLagrangeMultiplier D H Δ X) X := by
  let c : ℝ := (2 : ℝ) ^ (-2 * H - 1) * Real.sqrt Real.pi * Δ ^ (-2 * H) /
    (D * Real.Gamma (H + 1 / 2))
  have heq : optimalAction D H Δ = fun x : ℝ ↦ c * x ^ 2 := by
    ext x
    rw [optimalAction_apply]
    dsimp only [c]
    ring
  have hd : HasDerivAt (fun x : ℝ ↦ c * x ^ 2) (c * (2 * X)) X := by
    simpa using ((hasDerivAt_pow 2 X).const_mul c)
  rw [heq]
  refine hd.congr_deriv ?_
  rw [optimalLagrangeMultiplier_apply]
  dsimp only [c]
  have h2Δ : (2 * Δ) ^ (-2 * H) = (2 : ℝ) ^ (-2 * H) * Δ ^ (-2 * H) :=
    Real.mul_rpow zero_le_two hΔ.le
  have h2_rel : (2 : ℝ) ^ (-2 * H - 1) * 2 = (2 : ℝ) ^ (-2 * H) := by
    rw [← Real.rpow_add_one two_ne_zero]
    congr 1; ring
  rw [h2Δ]
  calc (2 : ℝ) ^ (-2 * H - 1) * Real.sqrt Real.pi * Δ ^ (-2 * H) /
        (D * Real.Gamma (H + 1 / 2)) * (2 * X)
      = ((2 : ℝ) ^ (-2 * H - 1) * 2) * Real.sqrt Real.pi * Δ ^ (-2 * H) * X /
          (D * Real.Gamma (H + 1 / 2)) := by ring
    _ = Real.sqrt Real.pi * ((2 : ℝ) ^ (-2 * H) * Δ ^ (-2 * H)) * X /
          (D * Real.Gamma (H + 1 / 2)) := by rw [h2_rel]; ring

/-- Derivative formula `deriv (optimalAction D H Δ) X = optimalLagrangeMultiplier D H Δ X`. -/
theorem deriv_optimalAction (D H : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (X : ℝ) :
    deriv (optimalAction D H Δ) X = optimalLagrangeMultiplier D H Δ X :=
  (hasDerivAt_optimalAction D H hΔ X).deriv

/-- Action integral evaluation `S(X, H, \Delta) = \int_0^X \lambda(x)\,dx` (Eq. (38),
`\label{actionm=2}`). -/
theorem integral_optimalLagrangeMultiplier (D H : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (X : ℝ) :
    ∫ x in (0 : ℝ)..X, optimalLagrangeMultiplier D H Δ x = optimalAction D H Δ X := by
  have hint : IntervalIntegrable (optimalLagrangeMultiplier D H Δ) volume 0 X := by
    have hlin : optimalLagrangeMultiplier D H Δ =
        fun x : ℝ ↦ (Real.sqrt Real.pi * (2 * Δ) ^ (-2 * H) /
          (D * Real.Gamma (H + 1 / 2))) * x := by
      ext x; rw [optimalLagrangeMultiplier_apply]; ring
    rw [hlin]
    exact (continuous_const.mul continuous_id).intervalIntegrable 0 X
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_optimalAction D H hΔ x) hint
  have h0 : optimalAction D H Δ 0 = 0 := by simp [optimalAction_apply]
  rw [hftc, h0, sub_zero]

/-! ### Section 3.5: Optimal Path of the Smoothed Process (Eq. (42)) -/

/-- Exact Gaussian-filter convolution formula for the smoothed optimal path (Eq. (42),
`\label{xdeltaopt}`):
`\int_{-\infty}^\infty g_\Delta(t - \tau) x(\tau)\,d\tau = x_\Delta(t)`
for `-1 / 2 < H < 0` and `0 < \Delta`. -/
theorem integral_gaussianFilter_mul_bareOptimalPath_eq_smoothedOptimalPath {H Δ : ℝ}
    (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (hΔ : 0 < Δ) (X t : ℝ) :
    ∫ τ : ℝ, gaussianFilter Δ (t - τ) * bareOptimalPath H Δ X τ =
      smoothedOptimalPath H Δ X t := by
  have heq :
      (fun τ : ℝ ↦ gaussianFilter Δ (t - τ) * bareOptimalPath H Δ X τ) =
        fun τ : ℝ ↦ (X * (2 : ℝ) ^ (-H)) *
          (gaussianFilter Δ (t - τ) * Real.kummerM (-H) (1 / 2) (-τ ^ 2 / (2 * Δ ^ 2))) := by
    ext τ
    rw [bareOptimalPath_apply]
    ring
  rw [heq, integral_const_mul, integral_gaussianFilter_mul_kummerM hH₁ hH₀ hΔ t,
    smoothedOptimalPath_apply]
  have h2_cancel : (2 : ℝ) ^ (-H) * (2 : ℝ) ^ H = 1 := by
    rw [← Real.rpow_add zero_lt_two]
    simp
  calc X * (2 : ℝ) ^ (-H) * ((2 : ℝ) ^ H * Real.kummerM (-H) (1 / 2) (-t ^ 2 / (4 * Δ ^ 2)))
      = X * ((2 : ℝ) ^ (-H) * (2 : ℝ) ^ H) *
          Real.kummerM (-H) (1 / 2) (-t ^ 2 / (4 * Δ ^ 2)) := by ring
    _ = X * Real.kummerM (-H) (1 / 2) (-t ^ 2 / (4 * Δ ^ 2)) := by rw [h2_cancel, mul_one]

/-- Origin conditioning identity `x_\Delta(0) = X` for the smoothed optimal path. -/
theorem smoothedOptimalPath_zero (H Δ X : ℝ) :
    smoothedOptimalPath H Δ X 0 = X := by
  simp [smoothedOptimalPath_apply, Real.kummerM_zero_right]

/-- Even symmetry `x_\Delta(-t) = x_\Delta(t)` of the smoothed optimal path. -/
theorem smoothedOptimalPath_even (H Δ X t : ℝ) :
    smoothedOptimalPath H Δ X (-t) = smoothedOptimalPath H Δ X t := by
  simp [smoothedOptimalPath_apply]

/-- Normalized smoothed optimal path equals the normalized autocorrelation function (Eq. (42)):
`x_\Delta(t) / x_\Delta(0) = \kappa_\Delta(t) / \kappa_\Delta(0)`. -/
theorem smoothedOptimalPath_div_zero_eq_smoothedFbmAutocorr_div_zero {D H Δ X : ℝ}
    (hX : X ≠ 0) (hD : D ≠ 0) (hH₁ : -1 / 2 < H) (hΔ : 0 < Δ) (t : ℝ) :
    smoothedOptimalPath H Δ X t / smoothedOptimalPath H Δ X 0 =
      smoothedFbmAutocorr D H Δ t / smoothedFbmAutocorr D H Δ 0 := by
  rw [smoothedOptimalPath_zero, smoothedOptimalPath_apply, smoothedFbmAutocorr_zero,
    smoothedFbmAutocorr_apply, smoothedFbmVariance_apply]
  have hvar_ne : D * (2 * Δ) ^ (2 * H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi ≠ 0 := by
    have h2Δ_ne : (2 * Δ) ^ (2 * H) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hG_ne : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    positivity
  rw [mul_div_cancel_left₀ _ hX, mul_div_cancel_left₀ _ hvar_ne]

end Papers.arxiv_2507_05977
