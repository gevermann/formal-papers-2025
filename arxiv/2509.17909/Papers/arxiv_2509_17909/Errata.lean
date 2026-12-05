module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snježana Maksimović, "Asymptotic results
   for the distributional fractional Stockwell and fractional wavelet transforms",
   arXiv:2509.17909v1, https://arxiv.org/abs/2509.17909. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_17909/README.md.
-/

public import Papers.arxiv_2509_17909.FractionalFourier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import PaperLib.MeasureTheory.Function.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Errata Witnesses and Core Counterexamples for `arXiv:2509.17909v1`

This module defines genuine Schwartz, Lizorkin, and half-plane witnesses on `𝓢(ℝ, ℂ)`, `𝓢'(ℝ, ℂ)`,
`SchwartzMap.lizorkinSubmodule ℝ`, and `SchwartzHalfPlane`, and formalizes the Section 3.1
`α = 0` counterexample together with Counterexamples 1–3 for Snježana Maksimović, *Asymptotic
results for the distributional fractional Stockwell and fractional wavelet transforms*
(`arXiv:2509.17909v1`), under standard Lean axioms. Wavelet-domain counterexamples (4, 5, 6, 11)
live in `Papers.arxiv_2509_17909.ErrataWavelet`, and asymptotic counterexamples (7, 8, 9, 10)
live in `Papers.arxiv_2509_17909.ErrataAsymptotics`.

## Main declarations

* Witnesses: `gaussianOne`, `oddGaussianSchwartz`, `halfPlaneGaussianExp`, `bumpCenterPos`,
  `psiCenterPos`, `lizorkinBumpCenterPos`, `lizorkinOscCsc`.
* **Section 3.1 remark (`α = 0`, lines 211–212)**: `erratum_frst_alpha_zero_nonzero` shows that
  under `\eqref{kernel}` (`K_0(t, ξ) = δ(t - ξ)`), the FRST at `α = 0` does not vanish on
  `gaussianOne` at `(x, ξ) = (0, 1)`, whereas `frstSynthFun 0` vanishes identically due to
  `|sin α|`.
* **Counterexample 1 (Eq. `\eqref{talasic1}`, line 342)**: `erratum_talasic1_rhs_eq_zero`,
  `erratum_talasic1_counterexample` — for `α = π / 2` and `oddGaussianSchwartz`, the RHS vanishes
  identically while `frwtFun (π / 2) g g 0 1 ≠ 0`.
* **Counterexample 2 (Theorem 4.1 `\label{wte1}`, lines 355–357)**:
  `frwtFun_pi_div_two_gaussian_zero`, `erratum_wte1_unbounded_deriv_frwtFun`,
  `erratum_wte1_not_mem_schwartzHalfPlane` — `W_g^{π/2} g ∉ SchwartzHalfPlane` for
  `g = gaussianOne`.
* **Counterexample 3 (Theorem 4.2 `\label{wte2}`, lines 362–364)**:
  `erratum_wte2_synth_not_integrable`, `erratum_wte2_gaussian_counterexample`,
  `erratum_wte2_lizorkin_counterexample` — for `Real.sin α ≠ 0`, `F = halfPlaneGaussianExp`, and
  any continuous `g` with `g 0 ≠ 0`, the synthesis integrand of `(W_g^α)^* F (0)` is not
  integrable.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17909

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Genuine Schwartz, Lizorkin, and Half-Plane Witnesses -/

/-- Standard real-exponent Gaussian `t ↦ exp (-t²)` in `𝓢(ℝ, ℂ)`. -/
def gaussianOne : 𝓢(ℝ, ℂ) :=
  SchwartzMap.gaussian (by norm_num : (0 : ℂ).re < (1 : ℂ).re)

@[simp]
theorem gaussianOne_apply (x : ℝ) : gaussianOne x = Complex.exp (-(x : ℂ) ^ 2) := by
  rw [gaussianOne, SchwartzMap.gaussian_apply]
  congr 1
  simp only [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
  push_cast; ring

/-- Odd zero-mean Schwartz wavelet `t ↦ t * exp (-t²)` in `𝓢(ℝ, ℂ)`. -/
def oddGaussianSchwartz : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ (t : ℂ)) gaussianOne

@[simp]
theorem oddGaussianSchwartz_apply (t : ℝ) :
    oddGaussianSchwartz t = (t : ℂ) * Complex.exp (-(t : ℂ) ^ 2) := by
  have htg : (fun s : ℝ ↦ (s : ℂ)).HasTemperateGrowth := by fun_prop
  rw [oddGaussianSchwartz, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul,
    gaussianOne_apply]

theorem integral_oddGaussianSchwartz : ∫ t : ℝ, oddGaussianSchwartz t = 0 := by
  have hneg := Measure.integral_comp_mul_left (fun t : ℝ ↦ (oddGaussianSchwartz t : ℂ)) (-1)
  have hodd : (fun t : ℝ ↦ oddGaussianSchwartz (-1 * t)) =
      fun t : ℝ ↦ -oddGaussianSchwartz t := by
    ext t; simp [oddGaussianSchwartz_apply]
  rw [hodd, integral_neg, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hneg
  have h2 : (2 : ℂ) * ∫ t : ℝ, oddGaussianSchwartz t = 0 := by
    calc (2 : ℂ) * ∫ t : ℝ, oddGaussianSchwartz t
        = (∫ t : ℝ, oddGaussianSchwartz t) + ∫ t : ℝ, oddGaussianSchwartz t := two_mul _
      _ = -(∫ t : ℝ, oddGaussianSchwartz t) + ∫ t : ℝ, oddGaussianSchwartz t := by
          nth_rw 1 [← hneg]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

theorem oddGaussianSchwartz_ne_zero : oddGaussianSchwartz ≠ 0 := by
  intro h0
  have h1 := congrFun (congrArg DFunLike.coe h0) 1
  simp only [oddGaussianSchwartz_apply, zero_apply, Complex.ofReal_one, one_mul, one_pow] at h1
  exact Complex.exp_ne_zero (-1) h1

/-- Genuine nonzero test function `F (x, ξ) = exp (-x²) * exp (-ξ)` in `SchwartzHalfPlane`. -/
def halfPlaneGaussianExp : SchwartzHalfPlane where
  toFun p := Complex.exp (-(p.1 : ℂ) ^ 2) * Complex.exp (-(p.2 : ℂ))
  smoothOn_halfPlane := by
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Complex.exp (-(p.1 : ℂ) ^ 2)) :=
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).pow 2).neg.cexp
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Complex.exp (-(p.2 : ℂ))) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_snd).neg.cexp
    exact (h1.mul h2).contDiffOn
  decay m l s r := by
    refine ⟨(Nat.factorial s : ℝ) * SchwartzMap.seminorm ℂ r m gaussianOne, fun x ξ hξ ↦ ?_⟩
    have hdm (η : ℝ) : iteratedDeriv m (fun y : ℝ ↦
        Complex.exp (-(y : ℂ) ^ 2) * Complex.exp (-(η : ℂ))) x =
        Complex.exp (-(η : ℂ)) * iteratedDeriv m gaussianOne x := by
      have heq : (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2) * Complex.exp (-(η : ℂ))) =
          fun y : ℝ ↦ Complex.exp (-(η : ℂ)) * gaussianOne y := by
        ext y; rw [gaussianOne_apply, mul_comm]
      rw [heq, iteratedDeriv_const_mul_field]
    have hcexp : ∀ n : ℕ, ∀ z : ℝ,
        iteratedDeriv n (fun η : ℝ ↦ Complex.exp (-(η : ℂ))) z =
          (-1 : ℂ) ^ n * Complex.exp (-(z : ℂ)) := by
      intro n; induction n with
      | zero => intro z; simp
      | succ n ihn =>
        intro z; rw [iteratedDeriv_succ, funext ihn]
        have hz1 : HasDerivAt (fun η : ℝ ↦ -(η : ℂ)) (-1) z :=
          ((hasDerivAt_id (z : ℂ)).comp_ofReal).neg
        rw [(hz1.cexp.const_mul _).deriv, pow_succ]; ring
    have hdl : iteratedDeriv l (fun η : ℝ ↦ iteratedDeriv m (fun y : ℝ ↦
        Complex.exp (-(y : ℂ) ^ 2) * Complex.exp (-(η : ℂ))) x) ξ =
        iteratedDeriv m gaussianOne x * ((-1 : ℂ) ^ l * Complex.exp (-(ξ : ℂ))) := by
      simp_rw [hdm]
      rw [show (fun η : ℝ ↦ Complex.exp (-(η : ℂ)) * iteratedDeriv m gaussianOne x) =
        fun η : ℝ ↦ iteratedDeriv m gaussianOne x * Complex.exp (-(η : ℂ)) by
          ext η; ring]
      rw [iteratedDeriv_const_mul_field, hcexp l ξ]
    rw [hdl, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      show -(ξ : ℂ) = ((-ξ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_exp, Complex.ofReal_re]
    have hx_bound : |x| ^ r * ‖iteratedDeriv m gaussianOne x‖ ≤
        SchwartzMap.seminorm ℂ r m gaussianOne := gaussianOne.le_seminorm' ℂ r m x
    have hξ_bound : ξ ^ s * Real.exp (-ξ) ≤ (Nat.factorial s : ℝ) := by
      have hpow : ξ ^ s / (Nat.factorial s : ℝ) ≤ Real.exp ξ :=
        Real.pow_div_factorial_le_exp (x := ξ) hξ.le s
      have hfac : (0 : ℝ) < (Nat.factorial s : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
      have h1 : ξ ^ s ≤ Real.exp ξ * (Nat.factorial s : ℝ) := (div_le_iff₀ hfac).mp hpow
      calc ξ ^ s * Real.exp (-ξ)
          ≤ (Real.exp ξ * (Nat.factorial s : ℝ)) * Real.exp (-ξ) := by gcongr
        _ = (Nat.factorial s : ℝ) := by
          rw [mul_comm (Real.exp ξ) _, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            mul_one]
    calc ξ ^ s * |x| ^ r * (‖iteratedDeriv m gaussianOne x‖ * Real.exp (-ξ))
        = (ξ ^ s * Real.exp (-ξ)) * (|x| ^ r * ‖iteratedDeriv m gaussianOne x‖) := by ring
      _ ≤ (Nat.factorial s : ℝ) * SchwartzMap.seminorm ℂ r m gaussianOne := by gcongr

@[simp]
theorem halfPlaneGaussianExp_apply (p : ℝ × ℝ) :
    halfPlaneGaussianExp p = Complex.exp (-(p.1 : ℂ) ^ 2) * Complex.exp (-(p.2 : ℂ)) := by
  rfl

theorem halfPlaneGaussianExp_ne_zero : ∃ p ∈ halfPlane, halfPlaneGaussianExp p ≠ 0 := by
  refine ⟨(0, 1), by simp [mem_halfPlane_iff], ?_⟩
  simp [halfPlaneGaussianExp_apply]

/-- Smooth nonnegative bump supported in `[5/4, 7/4]`, yielding a Lizorkin wavelet nonzero at
both `0` and `-1`. -/
def bumpCenterPos : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- Complex-valued Schwartz bump supported in `[5/4, 7/4]` (`∈ SchwartzMap.psiSubmodule ℝ`). -/
def psiCenterPos : 𝓢(ℝ, ℂ) :=
  (bumpCenterPos.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bumpCenterPos.contDiff)

@[simp]
theorem psiCenterPos_apply (w : ℝ) : psiCenterPos w = (bumpCenterPos w : ℂ) := by
  rfl

theorem psiCenterPos_mem_psiSubmodule :
    psiCenterPos ∈ SchwartzMap.psiSubmodule ℝ := by
  rw [SchwartzMap.psiSubmodule_def]
  refine SchwartzMap.mem_flatSubmodule_of_disjoint_tsupport
    (Set.disjoint_singleton_right.mpr fun h0 ↦ ?_)
  have hsupp : tsupport (psiCenterPos : ℝ → ℂ) ⊆ Metric.closedBall (3 / 2 : ℝ) (1 / 4) :=
    bumpCenterPos.tsupport_eq ▸ closure_minimal
      ((Function.support_comp_subset Complex.ofReal_zero bumpCenterPos).trans subset_closure)
      (isClosed_tsupport _)
  have hmem := hsupp h0
  rw [Metric.mem_closedBall, Real.dist_eq] at hmem
  linarith [neg_abs_le (0 - (3 / 2 : ℝ)), abs_le.mp hmem]

theorem psiCenterPos_eq_zero_of_nonpos {w : ℝ} (hw : w ≤ 0) : psiCenterPos w = 0 := by
  rw [psiCenterPos_apply]
  by_contra hb
  have hmem : w ∈ Metric.closedBall (3 / 2 : ℝ) (1 / 4) := by
    have hts : w ∈ tsupport (bumpCenterPos : ℝ → ℝ) :=
      subset_closure (Function.mem_support.mpr (Complex.ofReal_ne_zero.mp hb))
    rwa [bumpCenterPos.tsupport_eq] at hts
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hmem
  linarith

theorem star_psiCenterPos (w : ℝ) : star (psiCenterPos w) = psiCenterPos w := by
  rw [psiCenterPos_apply, Complex.star_def, Complex.conj_ofReal]

/-- Explicit Lizorkin test function `lizorkinBumpCenterPos ∈ 𝓢₀(ℝ)` whose values at `0` and `-1`
are both nonzero. -/
def lizorkinBumpCenterPos : SchwartzMap.lizorkinSubmodule ℝ :=
  (SchwartzMap.lizorkinFourierPhysCLE ℝ).symm ⟨psiCenterPos, psiCenterPos_mem_psiSubmodule⟩

theorem lizorkinBumpCenterPos_eq_fourierPhysInvCLM :
    (lizorkinBumpCenterPos : 𝓢(ℝ, ℂ)) = SchwartzMap.fourierPhysInvCLM ℝ ℂ psiCenterPos :=
  SchwartzMap.lizorkinFourierPhysCLE_symm_apply_coe
    ⟨psiCenterPos, psiCenterPos_mem_psiSubmodule⟩

theorem lizorkinBumpCenterPos_apply_zero_ne_zero :
    (lizorkinBumpCenterPos : 𝓢(ℝ, ℂ)) 0 ≠ 0 := by
  rw [lizorkinBumpCenterPos_eq_fourierPhysInvCLM, SchwartzMap.fourierPhysInvCLM_apply_eq_integral]
  simp only [Module.finrank_self, pow_one, RCLike.inner_apply, conj_trivial, mul_zero,
    Complex.ofReal_zero, Complex.exp_zero, one_smul, Complex.real_smul]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero
    Real.pi_ne_zero))) ?_
  have hint_pos : 0 < ∫ ξ : ℝ, bumpCenterPos ξ := by
    have hint_b : Integrable (bumpCenterPos : ℝ → ℝ) volume :=
      bumpCenterPos.continuous.integrable_of_hasCompactSupport bumpCenterPos.hasCompactSupport
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun _ ↦ bumpCenterPos.nonneg) hint_b]
    refine lt_of_lt_of_le
      (Metric.measure_ball_pos volume (3 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)) ?_
    refine measure_mono fun ξ hξ ↦ ?_
    rw [Function.mem_support]
    have h1 : bumpCenterPos ξ = 1 :=
      bumpCenterPos.one_of_mem_closedBall (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by dsimp [bumpCenterPos]; norm_num) hξ))
    linarith
  have hre : (∫ ξ : ℝ, psiCenterPos ξ).re = ∫ ξ : ℝ, bumpCenterPos ξ := by
    have hcomm := Complex.reCLM.integral_comp_comm (psiCenterPos.integrable (μ := volume))
    have hpt : (fun ξ : ℝ ↦ (psiCenterPos ξ).re) = (bumpCenterPos : ℝ → ℝ) := rfl
    rw [← hpt]
    exact hcomm.symm
  intro h0
  rw [h0, Complex.zero_re] at hre
  exact hint_pos.ne' hre.symm

theorem lizorkinBumpCenterPos_apply_neg_one_ne_zero :
    (lizorkinBumpCenterPos : 𝓢(ℝ, ℂ)) (-1) ≠ 0 := by
  rw [lizorkinBumpCenterPos_eq_fourierPhysInvCLM, SchwartzMap.fourierPhysInvCLM_apply_eq_integral]
  simp only [Module.finrank_self, pow_one, RCLike.inner_apply, conj_trivial, smul_eq_mul,
    Complex.real_smul, Complex.ofReal_inv]
  have hre_neg : (∫ ξ : ℝ, Complex.exp (Complex.I * ((-1 * ξ : ℝ) : ℂ)) * psiCenterPos ξ).im =
      -∫ ξ : ℝ, Real.sin ξ * bumpCenterPos ξ := by
    have hint : Integrable
        (fun ξ : ℝ ↦ Complex.exp (Complex.I * ((-1 * ξ : ℝ) : ℂ)) * psiCenterPos ξ) volume := by
      refine (psiCenterPos.integrable (μ := volume)).norm.mono' ?_ (.of_forall fun ξ ↦ ?_)
      · exact ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).mul
          psiCenterPos.continuous).aestronglyMeasurable
      · rw [norm_mul, show Complex.I * ((-1 * ξ : ℝ) : ℂ) = Complex.I * ((-ξ : ℝ) : ℂ) by
            push_cast; ring, Complex.norm_exp_I_mul_ofReal, one_mul]
    have hcomm := Complex.imCLM.integral_comp_comm hint
    have him : (fun ξ : ℝ ↦
        (Complex.exp (Complex.I * ((-1 * ξ : ℝ) : ℂ)) * psiCenterPos ξ).im) =
        fun ξ : ℝ ↦ -(Real.sin ξ * bumpCenterPos ξ) := by
      ext ξ
      have hexp : Complex.exp (Complex.I * ((-1 * ξ : ℝ) : ℂ)) =
          Complex.cos ((-ξ : ℝ) : ℂ) + Complex.sin ((-ξ : ℝ) : ℂ) * Complex.I := by
        simpa [mul_comm] using Complex.exp_mul_I ((-ξ : ℝ) : ℂ)
      rw [hexp]
      change ((Complex.cos ((-ξ : ℝ) : ℂ) + Complex.sin ((-ξ : ℝ) : ℂ) * Complex.I) *
        (bumpCenterPos ξ : ℂ)).im = _
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_im]
    rw [← Complex.imCLM_apply]
    change Complex.imCLM (∫ ξ : ℝ, _) = _
    rw [← hcomm]
    change ∫ ξ : ℝ, (Complex.exp (Complex.I * ((-1 * ξ : ℝ) : ℂ)) * psiCenterPos ξ).im = _
    rw [him, integral_neg]
  have hint_sin_pos : 0 < ∫ ξ : ℝ, Real.sin ξ * bumpCenterPos ξ := by
    have hts : tsupport (bumpCenterPos : ℝ → ℝ) = Metric.closedBall (3 / 2 : ℝ) (1 / 4) :=
      bumpCenterPos.tsupport_eq
    have hnonneg : (0 : ℝ → ℝ) ≤ fun ξ : ℝ ↦ Real.sin ξ * bumpCenterPos ξ := fun ξ ↦ by
      by_cases hsupp : ξ ∈ Function.support (bumpCenterPos : ℝ → ℝ)
      · have hcb : ξ ∈ Metric.closedBall (3 / 2 : ℝ) (1 / 4) := hts ▸ subset_closure hsupp
        rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff] at hcb
        exact mul_nonneg (Real.sin_pos_of_pos_of_lt_pi (by linarith)
          (by linarith [Real.pi_gt_three])).le (bumpCenterPos.nonneg' ξ)
      · dsimp only [Pi.zero_apply]
        rw [Function.notMem_support.mp hsupp, mul_zero]
    have hint_s : Integrable (fun ξ : ℝ ↦ Real.sin ξ * bumpCenterPos ξ) volume :=
      (Real.continuous_sin.mul bumpCenterPos.continuous).integrable_of_hasCompactSupport
        bumpCenterPos.hasCompactSupport.mul_left
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnonneg hint_s]
    refine lt_of_lt_of_le
      (Metric.measure_ball_pos volume (3 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)) ?_
    refine measure_mono fun ξ hξ ↦ ?_
    rw [Function.mem_support]
    have hball : dist ξ (3 / 2 : ℝ) < 1 / 8 := hξ
    rw [Real.dist_eq, abs_sub_lt_iff] at hball
    have hsin_pos : 0 < Real.sin ξ :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
    have hb1 : bumpCenterPos ξ = 1 :=
      bumpCenterPos.one_of_mem_closedBall (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by dsimp [bumpCenterPos]; norm_num) hξ))
    rw [hb1, mul_one]; exact hsin_pos.ne'
  intro h0
  have him0 := congrArg Complex.im h0
  rw [Complex.zero_im, ← Complex.ofReal_inv, Complex.im_ofReal_mul] at him0
  simp only [mul_comm _ (-1 : ℝ)] at him0
  rw [hre_neg] at him0
  have hpi_pos : (0 : ℝ) < (2 * Real.pi)⁻¹ := inv_pos.mpr (by positivity)
  nlinarith

theorem lizorkinBumpCenterPos_ne_zero : (lizorkinBumpCenterPos : 𝓢(ℝ, ℂ)) ≠ 0 := by
  intro h0; apply lizorkinBumpCenterPos_apply_zero_ne_zero; simp [h0]

/-- Frequency-shifted Lizorkin bump centered at `-frftCsc α` for `Real.sin α ≠ 0`. -/
private def bumpOscAt (a : ℝ) : ContDiffBump (-a) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def psiOscAt (a : ℝ) : 𝓢(ℝ, ℂ) :=
  ((bumpOscAt a).hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (bumpOscAt a).contDiff)

private theorem psiOscAt_mem_psiSubmodule {a : ℝ} (ha : 1 ≤ |a|) :
    psiOscAt a ∈ SchwartzMap.psiSubmodule ℝ := by
  rw [SchwartzMap.psiSubmodule_def]
  refine SchwartzMap.mem_flatSubmodule_of_disjoint_tsupport
    (Set.disjoint_singleton_right.mpr fun h0 ↦ ?_)
  have hsupp : tsupport (psiOscAt a : ℝ → ℂ) ⊆ Metric.closedBall (-a) (1 / 2) :=
    (bumpOscAt a).tsupport_eq ▸ closure_minimal
      ((Function.support_comp_subset Complex.ofReal_zero (bumpOscAt a)).trans subset_closure)
      (isClosed_tsupport _)
  have hmem := hsupp h0
  rw [Metric.mem_closedBall, Real.dist_eq, sub_neg_eq_add, zero_add] at hmem
  linarith

/-- Explicit nonzero Lizorkin function `g ∈ 𝓢₀(ℝ)` (for `Real.sin α ≠ 0`) with
`∫ M_{frftCsc α} g = 1`. -/
def lizorkinOscCsc {α : ℝ} (hsin : Real.sin α ≠ 0) : SchwartzMap.lizorkinSubmodule ℝ :=
  have ha : 1 ≤ |frftCsc α| := by
    rw [frftCsc_def, abs_inv]
    exact (one_le_inv₀ (abs_pos.mpr hsin)).mpr (Real.abs_sin_le_one α)
  (SchwartzMap.lizorkinFourierPhysCLE ℝ).symm ⟨psiOscAt (frftCsc α), psiOscAt_mem_psiSubmodule ha⟩

theorem integral_modulateCLM_lizorkinOscCsc {α : ℝ} (hsin : Real.sin α ≠ 0) :
    ∫ t : ℝ, modulateCLM (frftCsc α) (lizorkinOscCsc hsin : 𝓢(ℝ, ℂ)) t = 1 := by
  have ha : 1 ≤ |frftCsc α| := by
    rw [frftCsc_def, abs_inv]
    exact (one_le_inv₀ (abs_pos.mpr hsin)).mpr (Real.abs_sin_le_one α)
  have hcoe : (lizorkinOscCsc hsin : 𝓢(ℝ, ℂ)) =
      SchwartzMap.fourierPhysInvCLM ℝ ℂ (psiOscAt (frftCsc α)) :=
    SchwartzMap.lizorkinFourierPhysCLE_symm_apply_coe
      ⟨psiOscAt (frftCsc α), psiOscAt_mem_psiSubmodule ha⟩
  have heq : (fun t : ℝ ↦ modulateCLM (frftCsc α) (lizorkinOscCsc hsin : 𝓢(ℝ, ℂ)) t) =
      fun t : ℝ ↦ Complex.exp (-Complex.I * ⟪t, -frftCsc α⟫) •
        (lizorkinOscCsc hsin : 𝓢(ℝ, ℂ)) t := by
    ext t
    rw [modulateCLM_apply, modulateFun_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    congr 2; push_cast; ring
  rw [heq, ← SchwartzMap.fourierPhysCLM_apply_eq_integral, hcoe,
    SchwartzMap.fourierPhysCLM_fourierPhysInvCLM]
  change (bumpOscAt (frftCsc α) (-frftCsc α) : ℂ) = 1
  have hb1 : bumpOscAt (frftCsc α) (-frftCsc α) = 1 :=
    (bumpOscAt (frftCsc α)).one_of_mem_closedBall (Metric.mem_closedBall_self (by
      dsimp [bumpOscAt]; norm_num))
  rw [hb1, Complex.ofReal_one]

theorem integral_conj_exp_lizorkinOscCsc {α : ℝ} (hsin : Real.sin α ≠ 0) :
    ∫ t : ℝ, star ((lizorkinOscCsc hsin : 𝓢(ℝ, ℂ)) t) *
      Complex.exp (-Complex.I * (frftCsc α : ℂ) * (t : ℂ)) = 1 := by
  have hint : Integrable (fun t : ℝ ↦ (lizorkinOscCsc hsin : 𝓢(ℝ, ℂ)) t *
      Complex.exp (Complex.I * (frftCsc α : ℂ) * (t : ℂ))) volume :=
    (modulateCLM (frftCsc α) (lizorkinOscCsc hsin : 𝓢(ℝ, ℂ))).integrable.congr
      (.of_forall fun t ↦ by rw [modulateCLM_apply, modulateFun_apply, mul_comm])
  have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
  have hfun : (fun t : ℝ ↦ star ((lizorkinOscCsc hsin : 𝓢(ℝ, ℂ)) t) *
      Complex.exp (-Complex.I * (frftCsc α : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ Complex.conjCLE ((lizorkinOscCsc hsin : 𝓢(ℝ, ℂ)) t *
        Complex.exp (Complex.I * (frftCsc α : ℂ) * (t : ℂ))) := by
    ext t
    simp only [Complex.conjCLE_apply, starRingEnd_apply, star_mul']
    have hexp : star (Complex.exp (Complex.I * (frftCsc α : ℂ) * (t : ℂ))) =
        Complex.exp (-Complex.I * (frftCsc α : ℂ) * (t : ℂ)) := by
      rw [← starRingEnd_apply, ← Complex.exp_conj]
      congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hexp, mul_comm]
  have hint1 : ∫ t : ℝ, (lizorkinOscCsc hsin : 𝓢(ℝ, ℂ)) t *
      Complex.exp (Complex.I * (frftCsc α : ℂ) * (t : ℂ)) = 1 := by
    have heq : (fun t : ℝ ↦ (lizorkinOscCsc hsin : 𝓢(ℝ, ℂ)) t *
        Complex.exp (Complex.I * (frftCsc α : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ modulateCLM (frftCsc α) (lizorkinOscCsc hsin : 𝓢(ℝ, ℂ)) t := by
      ext t; rw [modulateCLM_apply, modulateFun_apply, mul_comm]
    rw [heq]; exact integral_modulateCLM_lizorkinOscCsc hsin
  change ∫ t : ℝ, star ((lizorkinOscCsc hsin : 𝓢(ℝ, ℂ)) t) *
    Complex.exp (-Complex.I * (frftCsc α : ℂ) * (t : ℂ)) = 1
  rw [hfun]
  change ∫ t : ℝ, (Complex.conjCLE : ℂ →L[ℝ] ℂ) _ = 1
  rw [hconj, hint1]
  simp

/-! ### 2. Section 3.1 remark at `α = 0` (lines 211–212) -/

/-- **Refutation of the Section 3.1 remark at `α = 0` (lines 211–212)**: the paper claims that
the FRST with `α = 0` is the zero operator, whereas under `\eqref{kernel}`
(`K_0(t, ξ) = δ(t - ξ)`) on `f = g = gaussianOne` at `(x, ξ) = (0, 1)` the pairing evaluates to
`|1| * gaussianOne 1 * star (gaussianOne (1 * (1 - 0))) ≠ 0`, contrasting with `frstSynthFun 0`
which vanishes because of `|sin α|`. -/
theorem erratum_frst_alpha_zero_nonzero :
    ((|(1 : ℝ)| : ℝ) : ℂ) * gaussianOne 1 * star (gaussianOne (1 * (1 - 0))) ≠ 0 ∧
      ∀ (F : ℝ × ℝ → ℂ) (t : ℝ), frstSynthFun 0 gaussianOne F t = 0 := by
  refine ⟨?_, fun F t ↦ by simp [frstSynthFun_def]⟩
  simp [gaussianOne_apply]

/-! ### 3. Counterexample 1: Eq. `\eqref{talasic1}` (line 342) -/

/-- For `α = π / 2` and any `g : 𝓢(ℝ, ℂ)` with `∫ g = 0`, the literal RHS of Eq. (4.1)
(`\eqref{talasic1}`, line 342) vanishes identically because `frftCot (π / 2) = 0`. -/
theorem erratum_talasic1_rhs_eq_zero (g : 𝓢(ℝ, ℂ)) (hg : ∫ t : ℝ, g t = 0) (x ξ : ℝ) :
    ((Real.sqrt (2 * Real.pi * ξ) : ℝ) : ℂ) *
      ∫ t : ℝ, frftFun (Real.pi / 2) g t *
        fourierSymm g (frftCot (Real.pi / 2) * t * ξ) *
        frftKernel (-(Real.pi / 2)) t x = 0 := by
  have hcot : frftCot (Real.pi / 2) = 0 := by simp [frftCot_def, Real.cos_pi_div_two]
  have hfour0 : fourierSymm g 0 = 0 := by simp [fourierSymm_def, hg]
  simp [hcot, hfour0]

/-- **Refutation of Eq. `\eqref{talasic1}` (line 342)**: for the zero-mean Schwartz wavelet
`oddGaussianSchwartz`, the literal RHS of Eq. `\eqref{talasic1}` vanishes at `(0, 1)` for
`α = π/2` whereas the LHS `frwtFun (π / 2) g g 0 1` is nonzero. -/
theorem erratum_talasic1_counterexample :
    (∫ t : ℝ, oddGaussianSchwartz t = 0) ∧
      frwtFun (Real.pi / 2) oddGaussianSchwartz oddGaussianSchwartz 0 1 ≠
        ((Real.sqrt (2 * Real.pi * 1) : ℝ) : ℂ) *
          ∫ t : ℝ, frftFun (Real.pi / 2) oddGaussianSchwartz t *
            fourierSymm oddGaussianSchwartz (frftCot (Real.pi / 2) * t * 1) *
            frftKernel (-(Real.pi / 2)) t 0 := by
  rw [erratum_talasic1_rhs_eq_zero oddGaussianSchwartz integral_oddGaussianSchwartz 0 1]
  refine ⟨integral_oddGaussianSchwartz, ?_⟩
  have hcot : frftCot (Real.pi / 2) = 0 := by simp [frftCot_def, Real.cos_pi_div_two]
  rw [frwtFun_def, hcot, neg_zero]
  simp only [Real.sqrt_one, inv_one, Complex.ofReal_one, one_mul, sub_zero, div_one,
    chirpFun_zero, mul_one]
  have hsq : (fun t : ℝ ↦ oddGaussianSchwartz t * star (oddGaussianSchwartz t)) =
      fun t : ℝ ↦ ((‖oddGaussianSchwartz t‖ ^ 2 : ℝ) : ℂ) := by
    ext t
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hsq, integral_complex_ofReal]
  have hint : Integrable (fun t : ℝ ↦ ‖oddGaussianSchwartz t‖ ^ 2) volume := by
    have hbdd : ∀ t : ℝ, ‖oddGaussianSchwartz t‖ ≤
        SchwartzMap.seminorm ℂ 0 0 oddGaussianSchwartz := fun t ↦ by
      simpa using oddGaussianSchwartz.le_seminorm' ℂ 0 0 t
    refine (oddGaussianSchwartz.integrable.norm.const_mul
      (SchwartzMap.seminorm ℂ 0 0 oddGaussianSchwartz)).mono'
      (oddGaussianSchwartz.continuous.norm.pow 2).aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbdd t) (norm_nonneg _)
  have hpos : 0 < ∫ t : ℝ, ‖oddGaussianSchwartz t‖ ^ 2 := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hint]
    refine (oddGaussianSchwartz.continuous.norm.pow 2).isOpen_support.measure_pos volume ⟨1, ?_⟩
    rw [Function.mem_support, ne_eq, Pi.pow_apply, sq_eq_zero_iff, norm_eq_zero,
      oddGaussianSchwartz_apply, Complex.ofReal_one, one_mul, one_pow]
    exact Complex.exp_ne_zero (-1)
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-! ### 4. Counterexample 2: Theorem 4.1 (`\label{wte1}`, lines 355–357) -/

/-- Exact closed form `W_g^{π/2} g (0, ξ) = √π * √ξ / √(ξ² + 1)` for `g = gaussianOne` and
`ξ > 0`. -/
theorem frwtFun_pi_div_two_gaussian_zero {ξ : ℝ} (hξ : 0 < ξ) :
    frwtFun (Real.pi / 2) gaussianOne gaussianOne 0 ξ =
      ((Real.sqrt Real.pi * Real.sqrt ξ / Real.sqrt (ξ ^ 2 + 1) : ℝ) : ℂ) := by
  have hcot : frftCot (Real.pi / 2) = 0 := by simp [frftCot_def, Real.cos_pi_div_two]
  rw [frwtFun_def, hcot, neg_zero]
  simp only [chirpFun_zero, mul_one, sub_zero]
  let b : ℂ := ((1 + ξ⁻¹ ^ 2 : ℝ) : ℂ)
  have hb : 0 < b.re := by simp only [b, Complex.ofReal_re]; positivity
  have hint_eq : (fun t : ℝ ↦ gaussianOne t * star (gaussianOne (t / ξ))) =
      fun t : ℝ ↦ Complex.exp (-b * (t : ℂ) ^ 2) := by
    ext t
    simp only [gaussianOne_apply, b]
    have hconj : star (Complex.exp (-((t / ξ : ℝ) : ℂ) ^ 2)) =
        Complex.exp (-((t / ξ : ℝ) : ℂ) ^ 2) := by
      rw [← starRingEnd_apply, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
    rw [hconj, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hint_eq, integral_gaussian_complex hb]
  have hpi_nonneg : 0 ≤ Real.pi / (1 + ξ⁻¹ ^ 2) := by positivity
  have hcpow : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (Real.pi / (1 + ξ⁻¹ ^ 2)) : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) / b = ((Real.pi / (1 + ξ⁻¹ ^ 2) : ℝ) : ℂ) by push_cast [b]; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hpi_nonneg, Real.sqrt_eq_rpow]
  rw [hcpow, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  have hsqrt_alg : Real.sqrt (Real.pi / (1 + ξ⁻¹ ^ 2)) =
      Real.sqrt Real.pi * ξ / Real.sqrt (ξ ^ 2 + 1) := by
    have h1 : Real.pi / (1 + ξ⁻¹ ^ 2) = Real.pi * ξ ^ 2 / (ξ ^ 2 + 1) := by
      field_simp [hξ.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hξ.le]
  rw [hsqrt_alg]
  have hsξ : Real.sqrt ξ ≠ 0 := (Real.sqrt_pos.mpr hξ).ne'
  calc (Real.sqrt ξ)⁻¹ * (Real.sqrt Real.pi * ξ / Real.sqrt (ξ ^ 2 + 1))
      = (Real.sqrt ξ)⁻¹ * (Real.sqrt Real.pi * (Real.sqrt ξ * Real.sqrt ξ) /
          Real.sqrt (ξ ^ 2 + 1)) := by rw [Real.mul_self_sqrt hξ.le]
    _ = Real.sqrt Real.pi * Real.sqrt ξ / Real.sqrt (ξ ^ 2 + 1) := by field_simp [hsξ]

/-- `ξ ↦ frwtFun (π / 2) gaussianOne gaussianOne 0 ξ` has unbounded `∂_ξ` derivative as
`ξ → 0⁺`. -/
theorem erratum_wte1_unbounded_deriv_frwtFun :
    ∀ C : ℝ, ∃ ξ > 0,
      C < ‖deriv (fun η : ℝ ↦ frwtFun (Real.pi / 2) gaussianOne gaussianOne 0 η) ξ‖ := by
  let φ : ℝ → ℝ := fun η ↦ Real.sqrt Real.pi * Real.sqrt η / Real.sqrt (η ^ 2 + 1)
  have hderiv_φ : ∀ ξ > 0, HasDerivAt φ
      (Real.sqrt Real.pi * (1 - ξ ^ 2) /
        (2 * Real.sqrt ξ * (ξ ^ 2 + 1) * Real.sqrt (ξ ^ 2 + 1))) ξ := by
    intro ξ hξ
    have hd_num : HasDerivAt (fun η : ℝ ↦ Real.sqrt Real.pi * Real.sqrt η)
        (Real.sqrt Real.pi * (1 / (2 * Real.sqrt ξ))) ξ :=
      (Real.hasDerivAt_sqrt hξ.ne').const_mul (Real.sqrt Real.pi)
    have hden_pos : 0 < ξ ^ 2 + 1 := by positivity
    have hd_den : HasDerivAt (fun η : ℝ ↦ Real.sqrt (η ^ 2 + 1))
        ((2 * Real.sqrt (ξ ^ 2 + 1))⁻¹ * (2 * ξ)) ξ := by
      have hp : HasDerivAt (fun η : ℝ ↦ η ^ 2 + 1) (2 * ξ) ξ := by
        simpa using (hasDerivAt_pow 2 ξ).add_const 1
      convert hp.sqrt hden_pos.ne' using 1
      ring
    have hq := hd_num.div hd_den (Real.sqrt_pos.mpr hden_pos).ne'
    have heq_d : (Real.sqrt Real.pi * (1 / (2 * Real.sqrt ξ)) * Real.sqrt (ξ ^ 2 + 1) -
        Real.sqrt Real.pi * Real.sqrt ξ * ((2 * Real.sqrt (ξ ^ 2 + 1))⁻¹ * (2 * ξ))) /
        Real.sqrt (ξ ^ 2 + 1) ^ 2 =
        Real.sqrt Real.pi * (1 - ξ ^ 2) /
          (2 * Real.sqrt ξ * (ξ ^ 2 + 1) * Real.sqrt (ξ ^ 2 + 1)) := by
      have hsq : Real.sqrt (ξ ^ 2 + 1) ^ 2 = ξ ^ 2 + 1 := Real.sq_sqrt hden_pos.le
      have hsqξ : Real.sqrt ξ ^ 2 = ξ := Real.sq_sqrt hξ.le
      field_simp [(Real.sqrt_pos.mpr hξ).ne', (Real.sqrt_pos.mpr hden_pos).ne']
      rw [hsq, hsqξ]
      ring
    exact heq_d ▸ hq
  have hderiv_frwt : ∀ ξ > 0,
      deriv (fun η : ℝ ↦ frwtFun (Real.pi / 2) gaussianOne gaussianOne 0 η) ξ =
        ((Real.sqrt Real.pi * (1 - ξ ^ 2) /
          (2 * Real.sqrt ξ * (ξ ^ 2 + 1) * Real.sqrt (ξ ^ 2 + 1)) : ℝ) : ℂ) := by
    intro ξ hξ
    have hev : (fun η : ℝ ↦ frwtFun (Real.pi / 2) gaussianOne gaussianOne 0 η) =ᶠ[𝓝 ξ]
        fun η : ℝ ↦ (φ η : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hξ] with η hη
      exact frwtFun_pi_div_two_gaussian_zero hη
    rw [hev.deriv_eq]
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ (hderiv_φ ξ hξ)).deriv
  intro C
  let c₀ : ℝ := 3 * Real.sqrt Real.pi / 32
  have hc₀_pos : 0 < c₀ := by positivity
  let M : ℝ := max C 1 + 1
  have hM_pos : 0 < M := by positivity
  let ξ : ℝ := min (1 / 2) ((c₀ / M) ^ 2)
  have hξ_pos : 0 < ξ := lt_min (by norm_num) (sq_pos_of_pos (div_pos hc₀_pos hM_pos))
  have hξ_le_half : ξ ≤ 1 / 2 := min_le_left _ _
  have hsqrt_le : Real.sqrt ξ ≤ c₀ / M :=
    (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (div_pos hc₀_pos hM_pos).le)
  refine ⟨ξ, hξ_pos, ?_⟩
  rw [hderiv_frwt ξ hξ_pos, Complex.norm_real, Real.norm_eq_abs]
  have hnum : 3 / 4 ≤ 1 - ξ ^ 2 := by nlinarith
  have hden1 : ξ ^ 2 + 1 ≤ 2 := by nlinarith
  have hden2 : Real.sqrt (ξ ^ 2 + 1) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hval_pos : 0 < Real.sqrt Real.pi * (1 - ξ ^ 2) /
      (2 * Real.sqrt ξ * (ξ ^ 2 + 1) * Real.sqrt (ξ ^ 2 + 1)) :=
    div_pos (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (by linarith)) (by positivity)
  rw [abs_of_pos hval_pos]
  have hlow : c₀ / Real.sqrt ξ ≤ Real.sqrt Real.pi * (1 - ξ ^ 2) /
      (2 * Real.sqrt ξ * (ξ ^ 2 + 1) * Real.sqrt (ξ ^ 2 + 1)) := by
    have hden_le : 2 * Real.sqrt ξ * (ξ ^ 2 + 1) * Real.sqrt (ξ ^ 2 + 1) ≤ 8 * Real.sqrt ξ := by
      calc 2 * Real.sqrt ξ * (ξ ^ 2 + 1) * Real.sqrt (ξ ^ 2 + 1)
          ≤ 2 * Real.sqrt ξ * 2 * 2 := by gcongr
        _ = 8 * Real.sqrt ξ := by ring
    have hnum_pi : 3 * Real.sqrt Real.pi / 4 ≤ Real.sqrt Real.pi * (1 - ξ ^ 2) := by
      nlinarith [Real.sqrt_nonneg Real.pi, hnum]
    calc c₀ / Real.sqrt ξ = (3 * Real.sqrt Real.pi / 4) / (8 * Real.sqrt ξ) := by
          dsimp [c₀]; ring
      _ ≤ (Real.sqrt Real.pi * (1 - ξ ^ 2)) / (8 * Real.sqrt ξ) := by gcongr
      _ ≤ (Real.sqrt Real.pi * (1 - ξ ^ 2)) /
            (2 * Real.sqrt ξ * (ξ ^ 2 + 1) * Real.sqrt (ξ ^ 2 + 1)) := by gcongr
  have hM_le : M ≤ c₀ / Real.sqrt ξ := (le_div_iff₀ (Real.sqrt_pos.mpr hξ_pos)).mpr
    (by calc M * Real.sqrt ξ ≤ M * (c₀ / M) := by gcongr
      _ = c₀ := by field_simp [hM_pos.ne'])
  linarith [le_max_left C 1]

/-- **Refutation of Theorem 4.1 (`\label{wte1}`, lines 355–357)**: for `g = f = gaussianOne`,
`W_g^{π/2} f` does not belong to `SchwartzHalfPlane` (`𝓢(ℝ × ℝ⁺)`). -/
theorem erratum_wte1_not_mem_schwartzHalfPlane :
    ¬ ∃ F : SchwartzHalfPlane, ∀ x ξ : ℝ, 0 < ξ →
      F (x, ξ) = frwtFun (Real.pi / 2) gaussianOne gaussianOne x ξ := by
  rintro ⟨F, hF⟩
  obtain ⟨C, hC⟩ := F.decay 0 1 0 0
  obtain ⟨ξ, hξ_pos, hξ_gt⟩ := erratum_wte1_unbounded_deriv_frwtFun C
  have hbound := hC 0 ξ hξ_pos
  simp only [pow_zero, abs_zero, one_mul, iteratedDeriv_zero, iteratedDeriv_one] at hbound
  have hev : (fun η : ℝ ↦ F.toFun (0, η)) =ᶠ[𝓝 ξ]
      fun η : ℝ ↦ frwtFun (Real.pi / 2) gaussianOne gaussianOne 0 η := by
    filter_upwards [isOpen_Ioi.mem_nhds hξ_pos] with η hη
    exact hF 0 η hη
  rw [hev.deriv_eq] at hbound
  linarith

/-! ### 5. Counterexample 3: Theorem 4.2 (`\label{wte2}`, lines 362–364) -/

/-- **Refutation of Theorem 4.2 (`\label{wte2}`, lines 362–364)**: for `F = halfPlaneGaussianExp`
(`∈ SchwartzHalfPlane`), every `α : ℝ` with `Real.sin α ≠ 0`, and every continuous `g : ℝ → ℂ`
with `g 0 ≠ 0`, the synthesis integrand of `(W_g^α)^* F (0)` is not integrable on `ℝ × ℝ`. -/
theorem erratum_wte2_synth_not_integrable {α : ℝ} (_hsin : Real.sin α ≠ 0) {g : ℝ → ℂ}
    (hg_cont : Continuous g) (hg0 : g 0 ≠ 0) :
    ¬ Integrable (fun p : ℝ × ℝ ↦
      if 0 < p.2 then
        halfPlaneGaussianExp p * g ((0 - p.1) / p.2) *
          chirpFun (-frftCot α) 0 * chirpFun (frftCot α) p.1 * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ)
      else 0) (volume : Measure (ℝ × ℝ)) := by
  intro hint
  have hnorm_pos : 0 < ‖g 0‖ / 2 := half_pos (norm_pos_iff.mpr hg0)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt
    (‖g 0‖ / 2) hnorm_pos
  let δ : ℝ := min 1 δ₀
  have hδ_pos : 0 < δ := lt_min zero_lt_one hδ₀_pos
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le0 : δ ≤ δ₀ := min_le_right _ _
  let c : ℝ := Real.exp (-2) * (‖g 0‖ / 2)
  have hc_pos : 0 < c := by positivity
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ∈ Ioo (0 : ℝ) (δ * p.2)}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
      (isOpen_lt continuous_const continuous_snd).measurableSet
    have h2 : MeasurableSet {p : ℝ × ℝ | p.2 < 1} :=
      (isOpen_lt continuous_snd continuous_const).measurableSet
    have h3 : MeasurableSet {p : ℝ × ℝ | 0 < p.1} :=
      (isOpen_lt continuous_const continuous_fst).measurableSet
    have h4 : MeasurableSet {p : ℝ × ℝ | p.1 < δ * p.2} :=
      (isOpen_lt continuous_fst (continuous_const.mul continuous_snd)).measurableSet
    simpa [S, Set.mem_Ioo, Set.ofPred_and] using (h1.inter h2).inter (h3.inter h4)
  let I : ℝ × ℝ → ℂ := fun p ↦
    if 0 < p.2 then
      halfPlaneGaussianExp p * g ((0 - p.1) / p.2) *
        chirpFun (-frftCot α) 0 * chirpFun (frftCot α) p.1 * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ)
    else 0
  have hle : S.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (c * (p.2 ^ 2)⁻¹)) ≤
      fun p : ℝ × ℝ ↦ ‖I p‖ₑ := fun p ↦ by
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]
      rcases hp with ⟨⟨hp2_pos, hp2_lt1⟩, ⟨hp1_pos, hp1_lt⟩⟩
      simp only [I, hp2_pos, ↓reduceIte]
      rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      apply ENNReal.ofReal_le_ofReal
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_chirpFun, norm_chirpFun, mul_one, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg p.2)),
        halfPlaneGaussianExp_apply, norm_mul]
      have hexp1 : Real.exp (-1) ≤ ‖Complex.exp (-(p.1 : ℂ) ^ 2)‖ := by
        rw [show -(p.1 : ℂ) ^ 2 = ((-p.1 ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp,
          Complex.ofReal_re, Real.exp_le_exp]
        have hp1_lt1 : p.1 < 1 := lt_of_lt_of_le hp1_lt (by nlinarith)
        nlinarith
      have hexp2 : Real.exp (-1) ≤ ‖Complex.exp (-(p.2 : ℂ))‖ := by
        rw [show -(p.2 : ℂ) = ((-p.2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_exp,
          Complex.ofReal_re, Real.exp_le_exp]; linarith
      have hg_low : ‖g 0‖ / 2 ≤ ‖g ((0 - p.1) / p.2)‖ := by
        have hdist : dist ((0 - p.1) / p.2) 0 < δ₀ := by
          rw [Real.dist_eq, sub_zero, zero_sub, abs_div, abs_neg, abs_of_pos hp1_pos,
            abs_of_pos hp2_pos, div_lt_iff₀ hp2_pos]
          exact hp1_lt.trans_le (mul_le_mul_of_nonneg_right hδ_le0 hp2_pos.le)
        have hclose := hδ₀ hdist
        rw [dist_eq_norm] at hclose
        linarith [norm_sub_norm_le (g 0) (g ((0 - p.1) / p.2)),
          norm_sub_rev (g 0) (g ((0 - p.1) / p.2))]
      calc c * (p.2 ^ 2)⁻¹
          = (Real.exp (-1) * Real.exp (-1)) * (‖g 0‖ / 2) * (p.2 ^ 2)⁻¹ := by
            dsimp [c]; rw [← Real.exp_add]; ring_nf
        _ ≤ (‖Complex.exp (-(p.1 : ℂ) ^ 2)‖ * ‖Complex.exp (-(p.2 : ℂ))‖) *
              ‖g ((0 - p.1) / p.2)‖ * (p.2 ^ 2)⁻¹ := by gcongr
    · rw [Set.indicator_of_notMem hp]; exact bot_le
  have htop_lt :
      ∫⁻ p : ℝ × ℝ, S.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (c * (p.2 ^ 2)⁻¹)) p < ⊤ :=
    (lintegral_mono hle).trans_lt hint.2
  have hprod :
      ∫⁻ p : ℝ × ℝ, S.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (c * (p.2 ^ 2)⁻¹)) p = ⊤ := by
    have hm : AEMeasurable
        (S.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (c * (p.2 ^ 2)⁻¹)))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (Measurable.indicator (ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((measurable_snd.pow_const 2).inv))) hS_meas).aemeasurable
    rw [Measure.volume_eq_prod, MeasureTheory.lintegral_prod_symm _ hm]
    have hinner : ∀ ξ : ℝ,
        (∫⁻ x : ℝ, S.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (c * (p.2 ^ 2)⁻¹)) (x, ξ)) =
          if ξ ∈ Ioo (0 : ℝ) 1 then ENNReal.ofReal (c * δ) * (ENNReal.ofReal ξ)⁻¹ else 0 := by
      intro ξ
      by_cases hξ : ξ ∈ Ioo (0 : ℝ) 1
      · simp only [hξ, ↓reduceIte]
        have hind : (fun x : ℝ ↦
            S.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (c * (p.2 ^ 2)⁻¹)) (x, ξ)) =
            (Ioo (0 : ℝ) (δ * ξ)).indicator (fun _ ↦ ENNReal.ofReal (c * (ξ ^ 2)⁻¹)) := by
          ext x
          by_cases hx : x ∈ Ioo (0 : ℝ) (δ * ξ)
          · have hxS : (x, ξ) ∈ S := ⟨hξ, hx⟩
            rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hx]
          · have hxS : (x, ξ) ∉ S := fun h ↦ hx h.2
            rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hx]
        rw [hind, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
          sub_zero, ← ENNReal.ofReal_mul (by positivity)]
        have hr1 : c * (ξ ^ 2)⁻¹ * (δ * ξ) = c * δ * ξ⁻¹ := by field_simp [hξ.1.ne']
        rw [hr1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hξ.1]
      · simp only [hξ, ↓reduceIte]
        have h0 : (fun x : ℝ ↦
            S.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (c * (p.2 ^ 2)⁻¹)) (x, ξ)) = 0 := by
          ext x; simp [show (x, ξ) ∉ S from fun h ↦ hξ h.1]
        rw [h0, Pi.zero_def, lintegral_zero]
    simp_rw [hinner]
    have hset : (fun ξ : ℝ ↦
        if ξ ∈ Ioo (0 : ℝ) 1 then ENNReal.ofReal (c * δ) * (ENNReal.ofReal ξ)⁻¹ else 0) =
        (Ioo (0 : ℝ) 1).indicator (fun ξ ↦ ENNReal.ofReal (c * δ) * (ENNReal.ofReal ξ)⁻¹) := by
      ext ξ; by_cases hξ : ξ ∈ Ioo (0 : ℝ) 1 <;> simp [hξ]
    rw [hset, lintegral_indicator measurableSet_Ioo,
      lintegral_const_mul _ (by fun_prop),
      MeasureTheory.lintegral_Ioo_ofReal_inv_eq_top one_pos,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hc_pos hδ_pos)).ne']
  rw [hprod] at htop_lt
  exact lt_irrefl ⊤ htop_lt

/-- Instantiation of `erratum_wte2_synth_not_integrable` for `g = gaussianOne` when
`Real.sin α ≠ 0`. -/
theorem erratum_wte2_gaussian_counterexample {α : ℝ} (hsin : Real.sin α ≠ 0) :
    ¬ Integrable (fun p : ℝ × ℝ ↦
      if 0 < p.2 then
        halfPlaneGaussianExp p * gaussianOne ((0 - p.1) / p.2) *
          chirpFun (-frftCot α) 0 * chirpFun (frftCot α) p.1 * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ)
      else 0) (volume : Measure (ℝ × ℝ)) := by
  refine erratum_wte2_synth_not_integrable hsin gaussianOne.continuous ?_
  simp [gaussianOne_apply]

/-- Instantiation of `erratum_wte2_synth_not_integrable` even for the Lizorkin wavelet
`lizorkinBumpCenterPos ∈ 𝓢₀(ℝ)` when `Real.sin α ≠ 0`. -/
theorem erratum_wte2_lizorkin_counterexample {α : ℝ} (hsin : Real.sin α ≠ 0) :
    ¬ Integrable (fun p : ℝ × ℝ ↦
      if 0 < p.2 then
        halfPlaneGaussianExp p * (lizorkinBumpCenterPos : 𝓢(ℝ, ℂ)) ((0 - p.1) / p.2) *
          chirpFun (-frftCot α) 0 * chirpFun (frftCot α) p.1 * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ)
      else 0) (volume : Measure (ℝ × ℝ)) :=
  erratum_wte2_synth_not_integrable hsin
    (lizorkinBumpCenterPos : 𝓢(ℝ, ℂ)).continuous lizorkinBumpCenterPos_apply_zero_ne_zero

end Papers.arxiv_2509_17909
