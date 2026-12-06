module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, "Spectral
   parameter power series for Zakharov-Shabat direct and inverse scattering problems",
   arXiv:2505.02169 (v1), https://arxiv.org/abs/2505.02169, DOI:
   https://doi.org/10.1002/mma.11205. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Papers.arxiv_2505_02169.SolitonExamples

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Section 6 Example 2: Pöschl–Teller Soliton Family `q(x) = μ sech x`

This module formalizes Example 2 of Section 6 of Vladislav V. Kravchenko, *Spectral parameter
power series for Zakharov-Shabat direct and inverse scattering problems* (`arXiv:2505.02169v1`),
proved under standard Lean axioms:

1. Piecewise-`C¹` regularity, `L¹(ℝ)` integrability, and `L_{1,1}(ℝ)` moments of `qEx2 μ`.
2. Hypergeometric Jost solution `zsJostPhi_qEx2` via Gauss's `₂F₁` ODE.
3. Closed-form scattering coefficients `scatteringA_qEx2` (ratio of Gamma functions) and
   `scatteringB_qEx2` (`-sin(π μ) / cosh(π r)`), using Euler's transformation and reflection.
4. Discrete eigenvalue classification `isZSEigenvalue_qEx2_iff` (`ρ_m = i (μ - m + 1/2)`),
   half-integer boundary zero `scatteringA_qEx2_half_int_zero`, `μ = 5 + π / 7` count (`5`), and
   rational closed forms at `μ = 2` (`zsJostPhi_qEx2_two`, `scatteringA_qEx2_two`).
-/

public section

namespace Papers.arxiv_2505_02169

open MeasureTheory Filter Set Complex Finset Polynomial
open scoped Nat Topology

/-- Section 6 Example 2 potential `q(x) = μ sech x`. -/
@[nolint defsWithUnderscore]
noncomputable def qEx2 (μ x : ℝ) : ℝ := μ / Real.cosh x
theorem qEx2_def : qEx2 = fun μ x ↦ μ / Real.cosh x := by rfl
@[simp] theorem qEx2_apply (μ x : ℝ) : qEx2 μ x = μ / Real.cosh x := by rfl

private theorem qEx2_eq_smul (μ : ℝ) : qEx2 μ = fun x ↦ μ * qEx1 1 x := funext fun x ↦ by
  simp [qEx2_apply, qEx1_apply, div_eq_mul_inv]

theorem isPiecewiseC1Real_qEx2 (μ : ℝ) : IsPiecewiseC1Real (qEx2 μ) := by
  rw [qEx2_def]
  exact IsPiecewiseC1Real.of_contDiff
    (contDiff_const.div Real.contDiff_cosh fun _ ↦ (Real.cosh_pos _).ne')

theorem integrable_qEx2 {μ : ℝ} (_hμ : 0 < μ) : Integrable (qEx2 μ) volume := by
  rw [qEx2_eq_smul]; exact (integrable_qEx1 zero_lt_one).const_mul μ

theorem integrable_moment_sq_qEx2 {μ : ℝ} (_hμ : 0 < μ) :
    Integrable (fun x : ℝ ↦ (1 + |x|) * (qEx2 μ x) ^ 2) volume := by
  refine ((integrable_moment_sq_qEx1 zero_lt_one).const_mul (μ ^ 2)).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [qEx2_apply, qEx1_apply, div_eq_mul_inv]; ring

theorem integrable_moment_deriv_qEx2 {μ : ℝ} (_hμ : 0 < μ) :
    Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv (qEx2 μ) x|) volume := by
  have hd : deriv (qEx2 μ) = fun x ↦ μ * deriv (qEx1 1) x := funext fun x ↦ by
    rw [qEx2_eq_smul]; exact deriv_const_mul μ (hasDerivAt_qEx1 1 x).differentiableAt
  rw [hd]
  refine ((integrable_moment_deriv_qEx1 zero_lt_one).const_mul |μ|).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [abs_mul]; ring

private noncomputable def hypArg (x : ℝ) : ℝ := (1 + Real.tanh x) / 2

private theorem hypArg_pos (x : ℝ) : 0 < hypArg x := by
  dsimp [hypArg]; linarith [(abs_lt.mp (Real.abs_tanh_lt_one x)).1]

private theorem hypArg_lt_one (x : ℝ) : hypArg x < 1 := by
  dsimp [hypArg]; linarith [(abs_lt.mp (Real.abs_tanh_lt_one x)).2]

private theorem norm_ofReal_hypArg_lt_one (x : ℝ) : ‖(hypArg x : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hypArg_pos x)]; exact hypArg_lt_one x

private theorem hypArg_mul_one_sub (x : ℝ) :
    hypArg x * (1 - hypArg x) = 1 / (4 * Real.cosh x ^ 2) := by
  dsimp [hypArg]
  calc ((1 + Real.tanh x) / 2) * (1 - (1 + Real.tanh x) / 2)
      = (1 - Real.tanh x ^ 2) / 4 := by ring
    _ = 1 / (4 * Real.cosh x ^ 2) := by rw [Real.one_sub_tanh_sq]; ring

private theorem hasDerivAt_hypArg (x : ℝ) :
    HasDerivAt hypArg (1 / (2 * Real.cosh x ^ 2)) x := by
  have h : HasDerivAt (fun t : ℝ ↦ (1 + Real.tanh t) / 2)
      ((0 + 1 / Real.cosh x ^ 2) / 2) x :=
    ((hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_tanh x)).div_const 2
  have h' : HasDerivAt hypArg ((0 + 1 / Real.cosh x ^ 2) / 2) x := h
  exact h'.congr_deriv (by ring)

private theorem tendsto_hypArg_atTop : Tendsto hypArg atTop (𝓝 1) := by
  change Tendsto (fun t : ℝ ↦ (1 + Real.tanh t) / 2) atTop (𝓝 1)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add Real.tendsto_tanh_atTop).div_const 2

private theorem tendsto_hypArg_atBot : Tendsto hypArg atBot (𝓝 0) := by
  change Tendsto (fun t : ℝ ↦ (1 + Real.tanh t) / 2) atBot (𝓝 0)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add Real.tendsto_tanh_atBot).div_const 2

private theorem c_re_pos {ρ : ℂ} (hρ : 0 ≤ ρ.im) (k : ℕ) :
    1 / 2 - I * ρ + (k : ℂ) ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp only [add_re, sub_re, div_ofNat_re, one_re, mul_re, I_re, zero_mul, I_im, one_mul,
    zero_sub, natCast_re, zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem c32_re_pos {ρ : ℂ} (hρ : 0 ≤ ρ.im) (k : ℕ) :
    3 / 2 - I * ρ + (k : ℂ) ≠ 0 := by
  rw [show (3 / 2 : ℂ) - I * ρ + k = 1 / 2 - I * ρ + ((k + 1 : ℕ) : ℂ) by push_cast; ring]
  exact c_re_pos hρ (k + 1)

private theorem tendsto_ordinaryHypergeometric_atTop {a b c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < (c - a - b).re) {v : ℝ → ℝ}
    (hv_lim : Tendsto v atTop (𝓝 1)) (hv_mem : ∀ x : ℝ, 0 ≤ v x ∧ v x < 1) :
    Tendsto (fun x : ℝ ↦ ordinaryHypergeometric a b c (v x : ℂ)) atTop
      (𝓝 (Complex.Gamma c * Complex.Gamma (c - a - b) /
        (Complex.Gamma (c - a) * Complex.Gamma (c - b)))) := by
  rw [← Complex.tsum_ordinaryHypergeometricCoefficient hc hcab]
  have heq : (fun x : ℝ ↦ ordinaryHypergeometric a b c (v x : ℂ)) =
      fun x : ℝ ↦ ∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n * (v x : ℂ) ^ n := by
    ext x
    have hvz : ‖(v x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hv_mem x).1]; exact (hv_mem x).2
    exact (hasSum_ordinaryHypergeometric a b c hvz).tsum_eq.symm
  rw [heq]
  refine tendsto_tsum_of_dominated_convergence
    (Complex.summable_norm_ordinaryHypergeometricCoefficient hc hcab) (fun n ↦ ?_)
    (Filter.Eventually.of_forall fun x n ↦ ?_)
  · simpa using tendsto_const_nhds.mul ((continuous_ofReal.continuousAt.tendsto.comp hv_lim).pow n)
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hv_mem x).1]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (hv_mem x).1 (hv_mem x).2.le)

theorem zsJostPhi_qEx2 {μ : ℝ} (hμ : 0 < μ) {ρ : ℂ} (hρ : 0 ≤ ρ.im) (x : ℝ) :
    zsJostPhi (qEx2 μ) ρ x = Complex.exp (-I * ρ * (x : ℂ)) •
      (ordinaryHypergeometric (-(μ : ℂ)) (μ : ℂ) (1 / 2 - I * ρ)
         (((1 + Real.tanh x) / 2 : ℝ) : ℂ),
       -((μ : ℂ) / (1 - 2 * I * ρ)) / (Real.cosh x : ℂ) *
         ordinaryHypergeometric (1 - (μ : ℂ)) (1 + (μ : ℂ)) (3 / 2 - I * ρ)
           (((1 + Real.tanh x) / 2 : ℝ) : ℂ)) := by
  let c : ℂ := 1 / 2 - I * ρ
  have hc : ∀ k : ℕ, c + k ≠ 0 := c_re_pos hρ
  have hc1 : ∀ k : ℕ, (c + 1) + k ≠ 0 := fun k ↦ by
    simpa [c, add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hc (k + 1)
  have hc0 : c ≠ 0 := by simpa using hc 0
  have h12 : (1 : ℂ) - 2 * I * ρ = 2 * c := by dsimp [c]; ring
  have hc32 : c + 1 = 3 / 2 - I * ρ := by dsimp [c]; ring
  let F₁ : ℂ → ℂ := ordinaryHypergeometric (-(μ : ℂ)) (μ : ℂ) c
  let F₂ : ℂ → ℂ := ordinaryHypergeometric (1 - (μ : ℂ)) (1 + (μ : ℂ)) (c + 1)
  let n : ℝ → ℂ × ℂ := fun t ↦ Complex.exp (-I * ρ * (t : ℂ)) •
    (F₁ (hypArg t : ℂ), -((μ : ℂ) / (1 - 2 * I * ρ)) / (Real.cosh t : ℂ) * F₂ (hypArg t : ℂ))
  suffices h : n = zsJostPhi (qEx2 μ) ρ by
    have h0 := (congr_fun h x).symm; dsimp [n, F₁, F₂, c, hypArg] at h0; rwa [← hc32]
  refine eq_zsJostPhi_of_isZSSolution (isPiecewiseC1Real_qEx2 μ).continuous
    (integrable_qEx2 hμ) hρ (isZSSolution_iff.mpr fun t ↦ ?_) ?_
  · have hz : ‖(hypArg t : ℂ)‖ < 1 := norm_ofReal_hypArg_lt_one t
    have hF₁ := hasDerivAt_ordinaryHypergeometric (-(μ : ℂ)) (μ : ℂ) hc hz
    have hF₂ := hasDerivAt_ordinaryHypergeometric (1 - (μ : ℂ)) (1 + (μ : ℂ)) hc1 hz
    have hu : HasDerivAt (fun s : ℝ ↦ (hypArg s : ℂ)) (((1 / (2 * Real.cosh t ^ 2) : ℝ) : ℂ)) t :=
      (Complex.ofRealCLM.hasDerivAt.scomp t (hasDerivAt_hypArg t)).congr_deriv
        (by simp [Complex.real_smul])
    have hf1_comp : HasDerivAt (fun s : ℝ ↦ F₁ (hypArg s : ℂ))
        (((1 / (2 * Real.cosh t ^ 2) : ℝ) : ℂ) * ((-(μ : ℂ) ^ 2 / c) * F₂ (hypArg t : ℂ))) t := by
      have hs : HasDerivAt (fun s : ℝ ↦ F₁ (hypArg s : ℂ)) _ t := hF₁.scomp t hu
      refine hs.congr_deriv ?_
      dsimp only [F₁, F₂]
      rw [smul_eq_mul, show -(μ : ℂ) + 1 = 1 - (μ : ℂ) by ring,
        show (μ : ℂ) + 1 = 1 + (μ : ℂ) by ring]
      ring
    have hF₂_comp := hF₂.scomp t hu
    have hinv_c : HasDerivAt (fun s : ℝ ↦ (((Real.cosh s)⁻¹ : ℝ) : ℂ))
        (((-Real.tanh t * (Real.cosh t)⁻¹ : ℝ) : ℂ)) t :=
      (Complex.ofRealCLM.hasDerivAt.scomp t (Real.hasDerivAt_inv_cosh t)).congr_deriv
        (by simp [Complex.real_smul])
    let F₂' := (1 - (μ : ℂ)) * (1 + (μ : ℂ)) / (c + 1) *
      ordinaryHypergeometric (1 - (μ : ℂ) + 1) (1 + (μ : ℂ) + 1) (c + 1 + 1) (hypArg t : ℂ)
    have hf2_comp : HasDerivAt
        (fun s : ℝ ↦ -((μ : ℂ) / (1 - 2 * I * ρ)) / (Real.cosh s : ℂ) * F₂ (hypArg s : ℂ))
        (-((μ : ℂ) / (1 - 2 * I * ρ)) *
          (((-Real.tanh t * (Real.cosh t)⁻¹ : ℝ) : ℂ) * F₂ (hypArg t : ℂ) +
            (Real.cosh t : ℂ)⁻¹ * (((1 / (2 * Real.cosh t ^ 2) : ℝ) : ℂ) * F₂'))) t := by
      have hm := (hinv_c.mul hF₂_comp).const_mul (-((μ : ℂ) / (1 - 2 * I * ρ)))
      have hm' : HasDerivAt
          (fun s : ℝ ↦ -((μ : ℂ) / (1 - 2 * I * ρ)) / (Real.cosh s : ℂ) * F₂ (hypArg s : ℂ))
          (-((μ : ℂ) / (1 - 2 * I * ρ)) *
            (((-Real.tanh t * (Real.cosh t)⁻¹ : ℝ) : ℂ) * (F₂ ∘ fun s ↦ (hypArg s : ℂ)) t +
              (((Real.cosh t)⁻¹ : ℝ) : ℂ) *
                (((1 / (2 * Real.cosh t ^ 2) : ℝ) : ℂ) • F₂'))) t := by
        convert hm using 1
        ext s; simp only [Function.comp_apply, Pi.mul_apply, ofReal_inv, div_eq_mul_inv]; ring
      exact hm'.congr_deriv (by
        simp only [Function.comp_apply, F₂', F₂, smul_eq_mul, ofReal_inv])
    have hlin_c : HasDerivAt (fun s : ℝ ↦ -I * ρ * (s : ℂ)) (-I * ρ) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-I * ρ)
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-I * ρ * (s : ℂ)))
        (-I * ρ * Complex.exp (-I * ρ * (t : ℂ))) t := by
      simpa [mul_comm] using hlin_c.cexp
    have hcosh_ne : (Real.cosh t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.cosh_pos t).ne'
    have hμc : (μ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hμ.ne'
    have hode := ordinaryHypergeometric_ode (-(μ : ℂ)) (μ : ℂ) hc hz
    have hd1 : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        deriv F₁ w = (-(μ : ℂ) ^ 2 / c) * F₂ w := fun w hw ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [deriv_ordinaryHypergeometric _ _ hc hw]; simp only [F₂]; ring
    have hd1_nhd : deriv F₁ =ᶠ[𝓝 (hypArg t : ℂ)] fun w ↦ (-(μ : ℂ) ^ 2 / c) * F₂ w :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using hz)) hd1
    have hd2_eq : deriv (deriv F₁) (hypArg t : ℂ) = (-(μ : ℂ) ^ 2 / c) * F₂' := by
      rw [Filter.EventuallyEq.deriv_eq hd1_nhd, (hF₂.const_mul (-(μ : ℂ) ^ 2 / c)).deriv]
    have hd1_val := hd1 (hypArg t : ℂ) (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    have hode_F₂ : (hypArg t : ℂ) * (1 - (hypArg t : ℂ)) * F₂' +
        (c - (hypArg t : ℂ)) * F₂ (hypArg t : ℂ) = c * F₁ (hypArg t : ℂ) := by
      rw [hd2_eq, hd1_val, show (-(μ : ℂ) + (μ : ℂ) + 1) = 1 by ring, one_mul] at hode
      have h1 : (hypArg t : ℂ) * (1 - (hypArg t : ℂ)) * ((-(μ : ℂ) ^ 2 / c) * F₂') +
          (c - (hypArg t : ℂ)) * ((-(μ : ℂ) ^ 2 / c) * F₂ (hypArg t : ℂ)) =
          (-(μ : ℂ) ^ 2 / c) * ((hypArg t : ℂ) * (1 - (hypArg t : ℂ)) * F₂' +
            (c - (hypArg t : ℂ)) * F₂ (hypArg t : ℂ)) := by ring
      have h2 : (-(μ : ℂ) * (μ : ℂ)) * F₁ (hypArg t : ℂ) =
          (-(μ : ℂ) ^ 2 / c) * (c * F₁ (hypArg t : ℂ)) := by field_simp [hc0]
      have hmul : (-(μ : ℂ) ^ 2 / c) * ((hypArg t : ℂ) * (1 - (hypArg t : ℂ)) * F₂' +
          (c - (hypArg t : ℂ)) * F₂ (hypArg t : ℂ)) =
          (-(μ : ℂ) ^ 2 / c) * (c * F₁ (hypArg t : ℂ)) := by
        linear_combination hode + h1 + h2
      exact mul_left_cancel₀ (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hμc)) hc0) hmul
    have harg_tanh : (Real.tanh t : ℂ) = 2 * (hypArg t : ℂ) - 1 := by
      dsimp [hypArg]; simp only [ofReal_div, ofReal_add, ofReal_one, ofReal_ofNat]; ring
    have harg_cosh : (1 / (2 * (Real.cosh t : ℂ) ^ 2)) =
        2 * (hypArg t : ℂ) * (1 - (hypArg t : ℂ)) := by
      have hh := congr_arg (fun r : ℝ ↦ (r : ℂ)) (hypArg_mul_one_sub t)
      simp only [ofReal_mul, ofReal_sub, ofReal_one, ofReal_div, ofReal_ofNat, ofReal_pow] at hh
      linear_combination -2 * hh
    refine ⟨?_, ?_⟩
    · convert hexp.mul hf1_comp using 1
      simp only [n, qEx2_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ofReal_div,
        ofReal_one, ofReal_mul, ofReal_pow, ofReal_ofNat, h12, F₁, F₂]
      field_simp [hc0, hcosh_ne]
    · convert hexp.mul hf2_comp using 1
      simp only [n, qEx2_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ofReal_div,
        ofReal_one, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_inv, ofReal_ofNat, h12, F₁, F₂]
      rw [harg_tanh, harg_cosh]
      field_simp [hc0, hcosh_ne]
      have hdiff := hode_F₂
      dsimp only [F₁, F₂, c] at hdiff ⊢
      linear_combination 2 * hdiff
  · have hcancel : (fun t : ℝ ↦ Complex.exp (I * ρ * (t : ℂ)) • n t) = fun t : ℝ ↦
        (F₁ (hypArg t : ℂ),
         -((μ : ℂ) / (1 - 2 * I * ρ)) / (Real.cosh t : ℂ) * F₂ (hypArg t : ℂ)) := by
      ext t <;> simp only [n, smul_smul, ← Complex.exp_add,
        show I * ρ * (t : ℂ) + -I * ρ * (t : ℂ) = 0 by ring, Complex.exp_zero, one_smul]
    rw [hcancel]
    have hF₁_c : ContinuousAt F₁ 0 :=
      (hasDerivAt_ordinaryHypergeometric (-(μ : ℂ)) (μ : ℂ) hc
        (z := (0 : ℂ)) (by simp)).continuousAt
    have hF₂_c : ContinuousAt F₂ 0 :=
      (hasDerivAt_ordinaryHypergeometric (1 - (μ : ℂ)) (1 + (μ : ℂ)) hc1
        (z := (0 : ℂ)) (by simp)).continuousAt
    have hF₁_lim : Tendsto (fun t : ℝ ↦ F₁ (hypArg t : ℂ)) atBot (𝓝 1) := by
      have h1 :=
        hF₁_c.tendsto.comp (continuous_ofReal.continuousAt.tendsto.comp tendsto_hypArg_atBot)
      change Tendsto (fun t : ℝ ↦ F₁ (hypArg t : ℂ)) atBot (𝓝 (F₁ 0)) at h1
      have h0 : F₁ 0 = 1 := ordinaryHypergeometric_zero _ _ _
      rwa [h0] at h1
    have hF₂_lim : Tendsto (fun t : ℝ ↦ F₂ (hypArg t : ℂ)) atBot (𝓝 1) := by
      have h1 :=
        hF₂_c.tendsto.comp (continuous_ofReal.continuousAt.tendsto.comp tendsto_hypArg_atBot)
      change Tendsto (fun t : ℝ ↦ F₂ (hypArg t : ℂ)) atBot (𝓝 (F₂ 0)) at h1
      have h0 : F₂ 0 = 1 := ordinaryHypergeometric_zero _ _ _
      rwa [h0] at h1
    have hcosh : Tendsto (fun t : ℝ ↦ (((Real.cosh t)⁻¹ : ℝ) : ℂ)) atBot (𝓝 0) := by
      rw [← ofReal_zero]
      exact continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp Real.tendsto_cosh_atBot)
    refine Tendsto.prodMk_nhds hF₁_lim ?_
    simpa only [div_eq_mul_inv, mul_zero, zero_mul, ofReal_inv] using
      ((tendsto_const_nhds.mul hcosh).mul hF₂_lim)

theorem zsJostPsi_qEx2 {μ : ℝ} (_hμ : 0 < μ) {ρ : ℂ} (_hρ : 0 ≤ ρ.im) (x : ℝ) :
    zsJostPsi (qEx2 μ) ρ x = ((zsJostPhi (qEx2 μ) ρ (-x)).2, (zsJostPhi (qEx2 μ) ρ (-x)).1) := by
  have heven : (fun s : ℝ ↦ qEx2 μ (-s)) = qEx2 μ := funext fun s ↦ by
    simp [qEx2_apply, Real.cosh_neg]
  rw [zsJostPsi_apply, heven]

private theorem coeff_hypergeom_decay {μ : ℝ} (_hμ : 0 < μ) {ρ : ℂ} (hρ : 1 / 2 ≤ ρ.im) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ((n : ℝ) + 1) *
      ‖ordinaryHypergeometricCoefficient (1 - (μ : ℂ)) (1 + (μ : ℂ)) (3 / 2 - I * ρ) n‖ ≤ C := by
  let a' : ℂ := 1 - (μ : ℂ); let b' : ℂ := 1 + (μ : ℂ); let c' : ℂ := 3 / 2 - I * ρ
  let u : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) * ‖ordinaryHypergeometricCoefficient a' b' c' n‖
  obtain ⟨N, hN⟩ := exists_nat_ge μ
  have hdec : ∀ n : ℕ, N ≤ n → u (n + 1) ≤ u n := fun n hn ↦ by
    have hcn : c' + (n : ℂ) ≠ 0 := c32_re_pos (by linarith) n
    have hrec : ordinaryHypergeometricCoefficient a' b' c' (n + 1) =
        (a' + n) * (b' + n) / (((n : ℂ) + 1) * (c' + n)) *
          ordinaryHypergeometricCoefficient a' b' c' n := by
      simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp [hn1, hcn]
    have hnorm_a : ‖a' + (n : ℂ)‖ = (n : ℝ) + 1 - μ := by
      have hcast : a' + (n : ℂ) = (((n : ℝ) + 1 - μ : ℝ) : ℂ) := by dsimp [a']; push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [(Nat.cast_le (α := ℝ)).mpr hn])]
    have hnorm_b : ‖b' + (n : ℂ)‖ = (n : ℝ) + 1 + μ := by
      have hcast : b' + (n : ℂ) = (((n : ℝ) + 1 + μ : ℝ) : ℂ) := by dsimp [b']; push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hnorm_c : (n : ℝ) + 2 ≤ ‖c' + (n : ℂ)‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      simp only [c', add_re, sub_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, natCast_re]
      norm_num; linarith
    have hprod_le : ‖a' + (n : ℂ)‖ * ‖b' + (n : ℂ)‖ ≤ ((n : ℝ) + 1) ^ 2 := by
      rw [hnorm_a, hnorm_b]; nlinarith [sq_nonneg μ]
    have hratio : ((n : ℝ) + 2) * (‖a' + (n : ℂ)‖ * ‖b' + (n : ℂ)‖) ≤
        ((n : ℝ) + 1) ^ 2 * ‖c' + (n : ℂ)‖ :=
      (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans
        ((mul_le_mul_of_nonneg_right hnorm_c (sq_nonneg _)).trans_eq (mul_comm _ _))
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcn_pos : 0 < ‖c' + (n : ℂ)‖ := norm_pos_iff.mpr hcn
    have hn1_norm : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn1_pos]
    have hnorm_u : u (n + 1) = (((n : ℝ) + 2) * (‖a' + (n : ℂ)‖ * ‖b' + (n : ℂ)‖) /
        (((n : ℝ) + 1) ^ 2 * ‖c' + (n : ℂ)‖)) * u n := by
      dsimp [u]; rw [hrec, norm_mul, norm_div, norm_mul, norm_mul, Nat.cast_succ, hn1_norm]
      field_simp [hn1_pos.ne', hcn_pos.ne']; ring
    rw [hnorm_u]
    exact mul_le_of_le_one_left (by positivity)
      ((div_le_one (by positivity : 0 < ((n : ℝ) + 1) ^ 2 * ‖c' + (n : ℂ)‖)).mpr hratio)
  refine ⟨∑ j ∈ range (N + 1), u j, sum_nonneg fun j _ ↦ by positivity, fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · exact single_le_sum (f := u) (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  · push Not at hn
    have hmono : ∀ k : ℕ, u (N + k) ≤ u N := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => exact (hdec (N + k) (Nat.le_add_right N k)).trans ih
    rw [show n = N + (n - N) from (Nat.add_sub_cancel' hn.le).symm]
    exact (hmono (n - N)).trans (single_le_sum (f := u) (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self N)))

private theorem qEx2_second_term_tendsto_zero {μ : ℝ} (hμ : 0 < μ) {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    Tendsto (fun x : ℝ ↦ (Real.cosh x : ℂ)⁻¹ ^ 2 *
      ordinaryHypergeometric (1 - (μ : ℂ)) (1 + (μ : ℂ)) (3 / 2 - I * ρ) (hypArg x : ℂ))
      atTop (𝓝 0) := by
  let a' : ℂ := 1 - (μ : ℂ); let b' : ℂ := 1 + (μ : ℂ); let c' : ℂ := 3 / 2 - I * ρ
  have hc' : ∀ n : ℕ, c' + n ≠ 0 := c32_re_pos hρ
  have hcosh_eq : ∀ x : ℝ, (Real.cosh x : ℂ)⁻¹ ^ 2 =
      ((4 * hypArg x * (1 - hypArg x) : ℝ) : ℂ) := fun x ↦ by
    have hh : (Real.cosh x)⁻¹ ^ 2 = 4 * hypArg x * (1 - hypArg x) := by
      rw [mul_assoc, hypArg_mul_one_sub x]; field_simp [(Real.cosh_pos x).ne']
    rw [← hh]; simp only [ofReal_pow, ofReal_inv]
  by_cases hρ_lt : ρ.im < 1 / 2
  · have hcab : 0 < (c' - (c' - a') - (c' - b')).re := by simp [c', a', b']; linarith
    have hF_lim := tendsto_ordinaryHypergeometric_atTop hc' hcab tendsto_hypArg_atTop
      fun x ↦ ⟨(hypArg_pos x).le, hypArg_lt_one x⟩
    have hpow_lim : Tendsto (fun x : ℝ ↦ ((1 - hypArg x : ℝ) : ℂ) *
        (1 - (hypArg x : ℂ)) ^ (-1 / 2 - I * ρ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1sub : Tendsto (fun x : ℝ ↦ 1 - hypArg x) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_hypArg_atTop
      have hr : Tendsto (fun x : ℝ ↦ (1 - hypArg x) ^ (1 / 2 + ρ.im)) atTop (𝓝 0) := by
        rw [← Real.zero_rpow (by linarith : (1 / 2 + ρ.im : ℝ) ≠ 0)]
        exact (Real.continuousAt_rpow_const 0 (1 / 2 + ρ.im) (Or.inr (by linarith))).tendsto.comp
          h1sub
      refine hr.congr fun x ↦ ?_
      have hpos : 0 < 1 - hypArg x := sub_pos.mpr (hypArg_lt_one x)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
        show (1 - (hypArg x : ℂ)) = ((1 - hypArg x : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos,
        show (-1 / 2 - I * ρ).re = -1 / 2 + ρ.im by simp,
        ← Real.rpow_one_add' hpos.le (by linarith)]
      congr 1; ring
    have heq : (fun x : ℝ ↦ (Real.cosh x : ℂ)⁻¹ ^ 2 *
          ordinaryHypergeometric a' b' c' (hypArg x : ℂ)) =
        fun x : ℝ ↦ (4 * (hypArg x : ℂ)) *
          (((1 - hypArg x : ℝ) : ℂ) * (1 - (hypArg x : ℂ)) ^ (-1 / 2 - I * ρ)) *
          ordinaryHypergeometric (c' - a') (c' - b') c' (hypArg x : ℂ) := by
      ext x
      rw [hcosh_eq, complex_ordinaryHypergeometric_euler_transform a' b' hc'
          (norm_ofReal_hypArg_lt_one x),
        show c' - a' - b' = -1 / 2 - I * ρ by dsimp [c', a', b']; ring]
      push_cast; ring
    rw [heq]
    have h4 : Tendsto (fun x : ℝ ↦ 4 * (hypArg x : ℂ)) atTop (𝓝 4) := by
      simpa using tendsto_const_nhds.mul (continuous_ofReal.continuousAt.tendsto.comp
        tendsto_hypArg_atTop)
    simpa using (h4.mul hpow_lim).mul hF_lim
  · push Not at hρ_lt
    obtain ⟨C, hC_nn, hC_bd⟩ := coeff_hypergeom_decay hμ hρ_lt
    have h1sub : Tendsto (fun x : ℝ ↦ 1 - hypArg x) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_hypArg_atTop,
         Filter.Eventually.of_forall fun x ↦ sub_pos.mpr (hypArg_lt_one x)⟩
    have hlog_lim : Tendsto (fun x : ℝ ↦
        4 * C * -(Real.log (1 - hypArg x) * (1 - hypArg x))) atTop (𝓝 0) := by
      have hl := ((tendsto_log_mul_rpow_nhdsGT_zero one_pos).comp h1sub).neg.const_mul (4 * C)
      simpa using hl
    refine squeeze_zero_norm (fun x ↦ ?_) hlog_lim
    have hu0 : 0 < hypArg x := hypArg_pos x
    have hu1 : hypArg x < 1 := hypArg_lt_one x
    have h1u : 0 < 1 - hypArg x := sub_pos.mpr hu1
    have hF_sum : HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a' b' c' n *
        (hypArg x : ℂ) ^ n) (ordinaryHypergeometric a' b' c' (hypArg x : ℂ)) :=
      hasSum_ordinaryHypergeometric a' b' c' (norm_ofReal_hypArg_lt_one x)
    have hlog_sum : HasSum (fun n : ℕ ↦ (C * ((hypArg x) ^ (n + 1) / ((n : ℝ) + 1))))
        (C * (-Real.log (1 - hypArg x))) :=
      (Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hu1⟩)).mul_left C
    have hnorm_F : hypArg x * ‖ordinaryHypergeometric a' b' c' (hypArg x : ℂ)‖ ≤
        C * (-Real.log (1 - hypArg x)) := by
      rw [← hF_sum.tsum_eq, ← hlog_sum.tsum_eq]
      refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hF_sum.summable.norm) hu0.le).trans
        ?_
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) (hF_sum.summable.norm.mul_left _) hlog_sum.summable
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
      calc hypArg x * (‖ordinaryHypergeometricCoefficient a' b' c' n‖ * hypArg x ^ n)
          = ‖ordinaryHypergeometricCoefficient a' b' c' n‖ * (hypArg x ^ (n + 1)) := by
            rw [pow_succ']; ring
        _ ≤ (C / ((n : ℝ) + 1)) * (hypArg x ^ (n + 1)) := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hu0.le _)
            exact (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
              (by simpa [mul_comm, a', b', c'] using hC_bd n)
        _ = C * (hypArg x ^ (n + 1) / ((n : ℝ) + 1)) := by ring
    rw [hcosh_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (mul_pos (by norm_num) hu0) h1u)]
    calc 4 * hypArg x * (1 - hypArg x) * ‖ordinaryHypergeometric a' b' c' (hypArg x : ℂ)‖
        = 4 * (1 - hypArg x) * (hypArg x * ‖ordinaryHypergeometric a' b' c' (hypArg x : ℂ)‖) := by
          ring
      _ ≤ 4 * (1 - hypArg x) * (C * (-Real.log (1 - hypArg x))) :=
          mul_le_mul_of_nonneg_left hnorm_F (by positivity)
      _ = 4 * C * -(Real.log (1 - hypArg x) * (1 - hypArg x)) := by ring

theorem scatteringA_qEx2 {μ : ℝ} (hμ : 0 < μ) {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    scatteringA (qEx2 μ) ρ = Complex.Gamma (1 / 2 - I * ρ) ^ 2 /
      (Complex.Gamma (1 / 2 - I * ρ + (μ : ℂ)) * Complex.Gamma (1 / 2 - I * ρ - (μ : ℂ))) := by
  let c : ℂ := 1 / 2 - I * ρ
  have hc : ∀ n : ℕ, c + n ≠ 0 := c_re_pos hρ
  have hcab : 0 < (c - (-(μ : ℂ)) - (μ : ℂ)).re := by
    simp only [c, sub_neg_eq_add, add_sub_cancel_right, sub_re, div_ofNat_re, one_re, mul_re,
      I_re, zero_mul, I_im, one_mul, zero_sub]; linarith
  have hF₁_top := tendsto_ordinaryHypergeometric_atTop hc hcab tendsto_hypArg_atTop
    fun x ↦ ⟨(hypArg_pos x).le, hypArg_lt_one x⟩
  have hF₁_zero : Tendsto (fun x : ℝ ↦ ordinaryHypergeometric (-(μ : ℂ)) (μ : ℂ) c
      (hypArg (-x) : ℂ)) atTop (𝓝 1) := by
    have hF₁_c : ContinuousAt (ordinaryHypergeometric (-(μ : ℂ)) (μ : ℂ) c) (0 : ℂ) :=
      (hasDerivAt_ordinaryHypergeometric (-(μ : ℂ)) (μ : ℂ) hc
        (z := (0 : ℂ)) (by simp)).continuousAt
    have h1 := hF₁_c.tendsto.comp
      ((continuous_ofReal.continuousAt.tendsto.comp tendsto_hypArg_atBot).comp
        tendsto_neg_atTop_atBot)
    change Tendsto (fun x : ℝ ↦ ordinaryHypergeometric (-(μ : ℂ)) (μ : ℂ) c (hypArg (-x) : ℂ))
      atTop (𝓝 (ordinaryHypergeometric (-(μ : ℂ)) (μ : ℂ) c 0)) at h1
    rwa [ordinaryHypergeometric_zero] at h1
  have hF₂_zero : Tendsto (fun x : ℝ ↦ ordinaryHypergeometric (1 - (μ : ℂ)) (1 + (μ : ℂ))
      (3 / 2 - I * ρ) (hypArg (-x) : ℂ)) atTop (𝓝 1) := by
    have hF₂_c : ContinuousAt
        (ordinaryHypergeometric (1 - (μ : ℂ)) (1 + (μ : ℂ)) (3 / 2 - I * ρ)) (0 : ℂ) :=
      (hasDerivAt_ordinaryHypergeometric (1 - (μ : ℂ)) (1 + (μ : ℂ)) (c32_re_pos hρ)
        (z := (0 : ℂ)) (by simp)).continuousAt
    have h1 := hF₂_c.tendsto.comp
      ((continuous_ofReal.continuousAt.tendsto.comp tendsto_hypArg_atBot).comp
        tendsto_neg_atTop_atBot)
    change Tendsto (fun x : ℝ ↦ ordinaryHypergeometric (1 - (μ : ℂ)) (1 + (μ : ℂ))
      (3 / 2 - I * ρ) (hypArg (-x) : ℂ)) atTop
      (𝓝 (ordinaryHypergeometric (1 - (μ : ℂ)) (1 + (μ : ℂ)) (3 / 2 - I * ρ) 0)) at h1
    rwa [ordinaryHypergeometric_zero] at h1
  have hlim : Tendsto (fun x : ℝ ↦ zsWronskian (zsJostPhi (qEx2 μ) ρ x) (zsJostPsi (qEx2 μ) ρ x))
      atTop (𝓝 (Complex.Gamma c * Complex.Gamma c /
        (Complex.Gamma (c + (μ : ℂ)) * Complex.Gamma (c - (μ : ℂ))))) := by
    have hmain : (fun x : ℝ ↦ zsWronskian (zsJostPhi (qEx2 μ) ρ x) (zsJostPsi (qEx2 μ) ρ x)) =
        fun x : ℝ ↦ ordinaryHypergeometric (-(μ : ℂ)) (μ : ℂ) c (hypArg x : ℂ) *
          ordinaryHypergeometric (-(μ : ℂ)) (μ : ℂ) c (hypArg (-x) : ℂ) -
          ((μ : ℂ) / (1 - 2 * I * ρ)) ^ 2 *
            ((Real.cosh x : ℂ)⁻¹ ^ 2 *
              ordinaryHypergeometric (1 - (μ : ℂ)) (1 + (μ : ℂ)) (3 / 2 - I * ρ) (hypArg x : ℂ)) *
            ordinaryHypergeometric (1 - (μ : ℂ)) (1 + (μ : ℂ)) (3 / 2 - I * ρ)
              (hypArg (-x) : ℂ) := by
      ext x
      rw [zsJostPsi_qEx2 hμ hρ, zsJostPhi_qEx2 hμ hρ x, zsJostPhi_qEx2 hμ hρ (-x),
        zsWronskian_apply]
      have hexp : Complex.exp (-I * ρ * (x : ℂ)) * Complex.exp (-I * ρ * -(x : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ofReal_neg, Real.cosh_neg]
      dsimp [c, hypArg]
      linear_combination (ordinaryHypergeometric (-(μ : ℂ)) (μ : ℂ) (1 / 2 - I * ρ)
          (((1 + Real.tanh x) / 2 : ℝ) : ℂ) *
        ordinaryHypergeometric (-(μ : ℂ)) (μ : ℂ) (1 / 2 - I * ρ)
          (((1 + Real.tanh (-x)) / 2 : ℝ) : ℂ) -
        ((μ : ℂ) / (1 - 2 * I * ρ)) ^ 2 *
          ((Real.cosh x : ℂ)⁻¹ ^ 2 *
            ordinaryHypergeometric (1 - (μ : ℂ)) (1 + (μ : ℂ)) (3 / 2 - I * ρ)
              (((1 + Real.tanh x) / 2 : ℝ) : ℂ)) *
          ordinaryHypergeometric (1 - (μ : ℂ)) (1 + (μ : ℂ)) (3 / 2 - I * ρ)
            (((1 + Real.tanh (-x)) / 2 : ℝ) : ℂ)) * hexp
    rw [hmain]
    simpa [c, sub_neg_eq_add] using (hF₁_top.mul hF₁_zero).sub
      ((tendsto_const_nhds.mul (qEx2_second_term_tendsto_zero hμ hρ)).mul hF₂_zero)
  have hconst : (fun x : ℝ ↦ zsWronskian (zsJostPhi (qEx2 μ) ρ x) (zsJostPsi (qEx2 μ) ρ x)) =
      fun _ ↦ scatteringA (qEx2 μ) ρ :=
    funext fun x ↦ zsWronskian_zsJostPhi_zsJostPsi (isPiecewiseC1Real_qEx2 μ).continuous
      (integrable_qEx2 hμ) hρ x
  rw [hconst] at hlim
  simpa [c, sq] using tendsto_nhds_unique tendsto_const_nhds hlim

theorem scatteringB_qEx2 {μ : ℝ} (hμ : 0 < μ) (r : ℝ) :
    scatteringB (qEx2 μ) r = -(Real.sin (Real.pi * μ) : ℂ) / (Real.cosh (Real.pi * r) : ℂ) := by
  have hcont := (isPiecewiseC1Real_qEx2 μ).continuous
  have hint := integrable_qEx2 hμ
  have hψ := tendsto_zsJostPsi_atTop hcont hint (by simp : 0 ≤ (r : ℂ).im)
  have hψ_neg := tendsto_zsJostPsi_atTop hcont hint (by simp : 0 ≤ (-(r : ℂ)).im)
  have hcomb_lim : Tendsto (fun x : ℝ ↦
      Complex.exp (-I * (r : ℂ) * (x : ℂ)) * (zsJostPhi (qEx2 μ) r x).2)
      atTop (𝓝 (scatteringB (qEx2 μ) r)) := by
    have heq : (fun x : ℝ ↦ Complex.exp (-I * (r : ℂ) * (x : ℂ)) * (zsJostPhi (qEx2 μ) r x).2) =
        fun x : ℝ ↦ scatteringB (qEx2 μ) r *
          (Complex.exp (-I * (r : ℂ) * (x : ℂ)) * (zsJostPsi (qEx2 μ) r x).2) +
          scatteringA (qEx2 μ) r * (-(Complex.exp (-2 * I * (r : ℂ) * (x : ℂ)) *
            (Complex.exp (-I * -(r : ℂ) * (x : ℂ)) * (zsJostPsi (qEx2 μ) (-(r : ℂ)) x).1))) := by
      ext x; rw [zsJostPhi_eq_scattering_comb hcont hint r x]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, zsTilde_apply]
      have hexp : Complex.exp (-I * (r : ℂ) * (x : ℂ)) =
          Complex.exp (-2 * I * (r : ℂ) * (x : ℂ)) *
            Complex.exp (-I * -(r : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination scatteringA (qEx2 μ) r * -(zsJostPsi (qEx2 μ) (-(r : ℂ)) x).1 * hexp
    rw [heq]
    have ht1 := continuous_snd.continuousAt.tendsto.comp hψ
    have ht2 : Tendsto (fun x : ℝ ↦ Complex.exp (-2 * I * (r : ℂ) * (x : ℂ)) *
        (Complex.exp (-I * -(r : ℂ) * (x : ℂ)) * (zsJostPsi (qEx2 μ) (-(r : ℂ)) x).1))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun x : ℝ ↦
          ‖Complex.exp (-I * -(r : ℂ) * (x : ℂ)) * (zsJostPsi (qEx2 μ) (-(r : ℂ)) x).1‖)
          atTop (𝓝 0) := by simpa using (continuous_fst.continuousAt.tendsto.comp hψ_neg).norm
      refine h0.congr fun x ↦ ?_
      have hnorm1 : ‖Complex.exp (-2 * I * (r : ℂ) * (x : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [mul_assoc, Complex.mul_re]
      rw [norm_mul (Complex.exp (-2 * I * (r : ℂ) * (x : ℂ))), hnorm1, one_mul]
    simpa using (tendsto_const_nhds.mul ht1).add (tendsto_const_nhds.mul ht2.neg)
  let c' : ℂ := 3 / 2 - I * (r : ℂ)
  have hc' : ∀ n : ℕ, c' + n ≠ 0 := c32_re_pos (by simp : 0 ≤ (r : ℂ).im)
  have hcab : 0 < (c' - (1 / 2 - I * (r : ℂ) + (μ : ℂ)) -
      (1 / 2 - I * (r : ℂ) - (μ : ℂ))).re := by simp [c']; linarith
  have hF_lim := tendsto_ordinaryHypergeometric_atTop hc' hcab tendsto_hypArg_atTop
    fun x ↦ ⟨(hypArg_pos x).le, hypArg_lt_one x⟩
  have hpow_fac : ∀ x : ℝ, (Complex.exp (-2 * I * (r : ℂ) * (x : ℂ)) / (Real.cosh x : ℂ)) *
      (1 - (hypArg x : ℂ)) ^ (-1 / 2 - I * (r : ℂ)) =
      ((2 / (1 + Real.exp (-2 * x)) : ℝ) : ℂ) *
        ((1 + Real.exp (-2 * x) : ℝ) : ℂ) ^ (1 / 2 + I * (r : ℂ)) := fun x ↦ by
    have h1u : 1 - hypArg x = Real.exp (-2 * x) / (1 + Real.exp (-2 * x)) := by
      dsimp [hypArg]; rw [show 1 - (1 + Real.tanh x) / 2 = (1 - Real.tanh x) / 2 by ring,
        Real.one_sub_tanh, Real.cosh_eq]
      have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
      rw [show -2 * x = (-x) + (-x) by ring, Real.exp_add]
      field_simp [hexp, (by positivity : Real.exp x + Real.exp (-x) ≠ 0)]
      rw [mul_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, sq]
    have ha_pos : 0 < Real.exp (-2 * x) := Real.exp_pos _
    have hb_pos : 0 < 1 + Real.exp (-2 * x) := by positivity
    have hcpow : (1 - (hypArg x : ℂ)) ^ (-1 / 2 - I * (r : ℂ)) =
        Complex.exp (x : ℂ) * Complex.exp (2 * I * (r : ℂ) * (x : ℂ)) *
          ((1 + Real.exp (-2 * x) : ℝ) : ℂ) ^ (1 / 2 + I * (r : ℂ)) := by
      rw [show (1 - (hypArg x : ℂ)) = ((1 - hypArg x : ℝ) : ℂ) by push_cast; rfl, h1u]
      have hne : ((Real.exp (-2 * x) / (1 + Real.exp (-2 * x)) : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (div_pos ha_pos hb_pos).ne'
      rw [cpow_def_of_ne_zero hne, ← Complex.ofReal_log (div_pos ha_pos hb_pos).le,
        Real.log_div ha_pos.ne' hb_pos.ne', Real.log_exp]
      have hexp_eq : ((-2 * x - Real.log (1 + Real.exp (-2 * x)) : ℝ) : ℂ) *
          (-1 / 2 - I * (r : ℂ)) = ((x : ℂ) + 2 * I * (r : ℂ) * (x : ℂ)) +
            ((Real.log (1 + Real.exp (-2 * x)) : ℝ) : ℂ) * (1 / 2 + I * (r : ℂ)) := by
        push_cast; ring
      rw [hexp_eq, Complex.exp_add, Complex.exp_add, Complex.ofReal_log hb_pos.le,
        ← cpow_def_of_ne_zero (ofReal_ne_zero.mpr hb_pos.ne')]
    have hcosh_eq : (Real.cosh x : ℂ) = Complex.exp (x : ℂ) *
        ((1 + Real.exp (-2 * x) : ℝ) : ℂ) / 2 := by
      have hr : Real.cosh x = Real.exp x * (1 + Real.exp (-2 * x)) / 2 := by
        rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add, show x + -2 * x = -x by ring]
      exact_mod_cast hr
    have hexp_cancel : Complex.exp (-2 * I * (r : ℂ) * (x : ℂ)) *
        Complex.exp (2 * I * (r : ℂ) * (x : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
    rw [hcpow, hcosh_eq]
    have hc1 : Complex.exp (x : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hc2 : ((1 + Real.exp (-2 * x) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb_pos.ne'
    calc Complex.exp (-2 * I * (r : ℂ) * (x : ℂ)) / (Complex.exp (x : ℂ) *
            ((1 + Real.exp (-2 * x) : ℝ) : ℂ) / 2) *
          (Complex.exp (x : ℂ) * Complex.exp (2 * I * (r : ℂ) * (x : ℂ)) *
            ((1 + Real.exp (-2 * x) : ℝ) : ℂ) ^ (1 / 2 + I * (r : ℂ)))
        = (Complex.exp (-2 * I * (r : ℂ) * (x : ℂ)) * Complex.exp (2 * I * (r : ℂ) * (x : ℂ))) *
            (((2 / (1 + Real.exp (-2 * x)) : ℝ) : ℂ) *
              ((1 + Real.exp (-2 * x) : ℝ) : ℂ) ^ (1 / 2 + I * (r : ℂ))) := by
          simp only [ofReal_div, ofReal_ofNat]
          field_simp [hc1, hc2]
      _ = _ := by rw [hexp_cancel, one_mul]
  have harg_lim : Tendsto (fun x : ℝ ↦
      Complex.exp (-I * (r : ℂ) * (x : ℂ)) * (zsJostPhi (qEx2 μ) r x).2) atTop
      (𝓝 (-((μ : ℂ) / (1 - 2 * I * (r : ℂ))) * (2 * 1) *
        (Complex.Gamma c' * Complex.Gamma (1 / 2 + I * (r : ℂ)) /
          (Complex.Gamma (1 - (μ : ℂ)) * Complex.Gamma (1 + (μ : ℂ)))))) := by
    have heq : (fun x : ℝ ↦
          Complex.exp (-I * (r : ℂ) * (x : ℂ)) * (zsJostPhi (qEx2 μ) r x).2) =
        fun x : ℝ ↦ -((μ : ℂ) / (1 - 2 * I * (r : ℂ))) *
          (((2 / (1 + Real.exp (-2 * x)) : ℝ) : ℂ) *
            ((1 + Real.exp (-2 * x) : ℝ) : ℂ) ^ (1 / 2 + I * (r : ℂ))) *
          ordinaryHypergeometric (1 / 2 - I * (r : ℂ) + (μ : ℂ))
            (1 / 2 - I * (r : ℂ) - (μ : ℂ)) c' (hypArg x : ℂ) := by
      ext x
      rw [zsJostPhi_qEx2 hμ (by simp : 0 ≤ (r : ℂ).im) x, Prod.smul_snd, smul_eq_mul]
      change Complex.exp (-I * (r : ℂ) * (x : ℂ)) * (Complex.exp (-I * (r : ℂ) * (x : ℂ)) *
        (-((μ : ℂ) / (1 - 2 * I * (r : ℂ))) / (Real.cosh x : ℂ) *
          ordinaryHypergeometric (1 - (μ : ℂ)) (1 + (μ : ℂ)) c' (hypArg x : ℂ))) = _
      rw [complex_ordinaryHypergeometric_euler_transform (1 - (μ : ℂ)) (1 + (μ : ℂ)) hc'
        (norm_ofReal_hypArg_lt_one x)]
      have hexp1 : c' - (1 - (μ : ℂ)) - (1 + (μ : ℂ)) = -1 / 2 - I * (r : ℂ) := by
        dsimp [c']; ring
      have hexp2 : c' - (1 - (μ : ℂ)) = 1 / 2 - I * (r : ℂ) + (μ : ℂ) := by dsimp [c']; ring
      have hexp3 : c' - (1 + (μ : ℂ)) = 1 / 2 - I * (r : ℂ) - (μ : ℂ) := by dsimp [c']; ring
      rw [hexp1, hexp2, hexp3, ← hpow_fac x]
      have hexp2r : Complex.exp (-I * (r : ℂ) * (x : ℂ)) * Complex.exp (-I * (r : ℂ) * (x : ℂ)) =
          Complex.exp (-2 * I * (r : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination -(μ : ℂ) / (1 - 2 * I * (r : ℂ)) / (Real.cosh x : ℂ) *
        (1 - (hypArg x : ℂ)) ^ (-1 / 2 - I * (r : ℂ)) *
        ordinaryHypergeometric (1 / 2 - I * (r : ℂ) + (μ : ℂ))
          (1 / 2 - I * (r : ℂ) - (μ : ℂ)) c' (hypArg x : ℂ) * hexp2r
    rw [heq]
    have h0 : Tendsto (fun x : ℝ ↦ Real.exp (-2 * x)) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop zero_lt_two)).congr
        fun x ↦ by simp [neg_mul]
    have h2 : Tendsto (fun x : ℝ ↦ ((2 / (1 + Real.exp (-2 * x)) : ℝ) : ℂ)) atTop (𝓝 2) := by
      have h2r : Tendsto (fun x : ℝ ↦ 2 / (1 + Real.exp (-2 * x))) atTop (𝓝 2) := by
        convert (tendsto_const_nhds (x := (2 : ℝ))).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add h0) (by norm_num) using 1
        norm_num
      rw [← ofReal_ofNat]
      exact continuous_ofReal.continuousAt.tendsto.comp h2r
    have hcp : Tendsto (fun x : ℝ ↦ ((1 + Real.exp (-2 * x) : ℝ) : ℂ) ^ (1 / 2 + I * (r : ℂ)))
        atTop (𝓝 1) := by
      have hc1 : ContinuousAt (fun z : ℂ ↦ z ^ (1 / 2 + I * (r : ℂ))) 1 :=
        continuousAt_cpow_const Complex.one_mem_slitPlane
      have h1r : Tendsto (fun x : ℝ ↦ ((1 + Real.exp (-2 * x) : ℝ) : ℂ)) atTop (𝓝 1) := by
        have h1r' : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-2 * x)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
        rw [← ofReal_one]
        exact continuous_ofReal.continuousAt.tendsto.comp h1r'
      have h := hc1.tendsto.comp h1r
      rwa [Complex.one_cpow] at h
    have hgamma_simp : Complex.Gamma c' * Complex.Gamma (c' - (1 / 2 - I * (r : ℂ) + (μ : ℂ)) -
        (1 / 2 - I * (r : ℂ) - (μ : ℂ))) / (Complex.Gamma (c' - (1 / 2 - I * (r : ℂ) + (μ : ℂ))) *
        Complex.Gamma (c' - (1 / 2 - I * (r : ℂ) - (μ : ℂ)))) =
        Complex.Gamma c' * Complex.Gamma (1 / 2 + I * (r : ℂ)) /
          (Complex.Gamma (1 - (μ : ℂ)) * Complex.Gamma (1 + (μ : ℂ))) := by
      congr 2 <;> congr 1 <;> ring
    rw [← hgamma_simp]
    exact (tendsto_const_nhds.mul (h2.mul hcp)).mul hF_lim
  rw [tendsto_nhds_unique hcomb_lim harg_lim]
  have hc_ne : (1 / 2 - I * (r : ℂ)) ≠ 0 := by
    intro h; have hre := congr_arg Complex.re h; simp at hre
  have hGc' : Complex.Gamma c' = (1 / 2 - I * (r : ℂ)) * Complex.Gamma (1 / 2 - I * (r : ℂ)) := by
    rw [show c' = (1 / 2 - I * (r : ℂ)) + 1 by dsimp [c']; ring, Complex.Gamma_add_one _ hc_ne]
  have hGmu : Complex.Gamma (1 + (μ : ℂ)) = (μ : ℂ) * Complex.Gamma (μ : ℂ) := by
    rw [add_comm, Complex.Gamma_add_one _ (ofReal_ne_zero.mpr hμ.ne')]
  have href_r : Complex.Gamma (1 / 2 + I * (r : ℂ)) * Complex.Gamma (1 / 2 - I * (r : ℂ)) =
      (Real.pi : ℂ) / (Real.cosh (Real.pi * r) : ℂ) := by
    have hr := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + I * (r : ℂ))
    rw [show 1 - (1 / 2 + I * (r : ℂ)) = 1 / 2 - I * (r : ℂ) by ring] at hr
    rw [hr]; congr 1
    rw [show (Real.pi : ℂ) * (1 / 2 + I * (r : ℂ)) =
        (((Real.pi * r : ℝ) : ℂ) * I) + (Real.pi : ℂ) / 2 by push_cast; ring,
      Complex.sin_add_pi_div_two, Complex.cos_mul_I]
    push_cast; rfl
  have href_mu : Complex.Gamma (μ : ℂ) * Complex.Gamma (1 - (μ : ℂ)) =
      (Real.pi : ℂ) / (Real.sin (Real.pi * μ) : ℂ) := by
    simpa [mul_comm] using Complex.Gamma_mul_Gamma_one_sub (μ : ℂ)
  have hden : (1 : ℂ) - 2 * I * (r : ℂ) ≠ 0 := by
    intro h; have hre := congr_arg Complex.re h; simp at hre
  have hμc : (μ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hμ.ne'
  have hcosh_ne : (Real.cosh (Real.pi * r) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  rw [hGc', hGmu]
  have hnum : -((μ : ℂ) / (1 - 2 * I * (r : ℂ))) * (2 * 1) *
      ((1 / 2 - I * (r : ℂ)) * Complex.Gamma (1 / 2 - I * (r : ℂ)) *
        Complex.Gamma (1 / 2 + I * (r : ℂ)) /
        (Complex.Gamma (1 - (μ : ℂ)) * ((μ : ℂ) * Complex.Gamma (μ : ℂ)))) =
      -(Complex.Gamma (1 / 2 + I * (r : ℂ)) * Complex.Gamma (1 / 2 - I * (r : ℂ))) /
        (Complex.Gamma (μ : ℂ) * Complex.Gamma (1 - (μ : ℂ))) := by
    by_cases hG0 : Complex.Gamma (μ : ℂ) * Complex.Gamma (1 - (μ : ℂ)) = 0
    · have hG1 : Complex.Gamma (1 - (μ : ℂ)) * ((μ : ℂ) * Complex.Gamma (μ : ℂ)) = 0 := by
        linear_combination (μ : ℂ) * hG0
      rw [hG0, hG1, div_zero, mul_zero, div_zero]
    · field_simp [hden, hμc, hG0]
  rw [hnum, href_r, href_mu]
  by_cases hsin : (Real.sin (Real.pi * μ) : ℂ) = 0
  · simp [hsin]
  · have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hcosh_ne, hsin, hpi]

theorem isZSEigenvalue_qEx2_iff {μ : ℝ} (hμ : 0 < μ) {ρ : ℂ} :
    IsZSEigenvalue (qEx2 μ) ρ ↔
      ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) < μ + 1 / 2 ∧ ρ = I * ((μ : ℂ) - m + 1 / 2) := by
  rw [isZSEigenvalue_iff]
  constructor
  · rintro ⟨hρ, ha⟩
    rw [scatteringA_qEx2 hμ hρ.le, div_eq_zero_iff] at ha
    have hGc : Complex.Gamma (1 / 2 - I * ρ) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hGmu : Complex.Gamma (1 / 2 - I * ρ + (μ : ℂ)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hGzero : Complex.Gamma (1 / 2 - I * ρ - (μ : ℂ)) = 0 := by
      rcases ha with h | h
      · exact absurd (sq_eq_zero_iff.mp h) hGc
      · exact (mul_eq_zero.mp h).resolve_left hGmu
    obtain ⟨k, hk⟩ := (Complex.Gamma_eq_zero_iff _).mp hGzero
    refine ⟨k + 1, Nat.le_add_left 1 k, ?_, ?_⟩
    · have hre := congr_arg Complex.re hk
      simp only [sub_re, div_ofNat_re, one_re, mul_re, I_re, zero_mul, I_im, one_mul,
        zero_sub, ofReal_re, neg_re, natCast_re] at hre
      push_cast; linarith
    · have hI : I * ρ = 1 / 2 - (μ : ℂ) + (k : ℂ) := by linear_combination -hk
      calc ρ = (-I) * (I * ρ) := by simp [← mul_assoc]
        _ = (-I) * (1 / 2 - (μ : ℂ) + (k : ℂ)) := by rw [hI]
        _ = I * ((μ : ℂ) - ((k + 1 : ℕ) : ℂ) + 1 / 2) := by push_cast; ring
  · rintro ⟨m, hm1, hm_lt, rfl⟩
    have hρ : 0 < (I * ((μ : ℂ) - m + 1 / 2)).im := by simp; linarith
    refine ⟨hρ, ?_⟩
    rw [scatteringA_qEx2 hμ hρ.le]
    have hneg : 1 / 2 - I * (I * ((μ : ℂ) - m + 1 / 2)) - (μ : ℂ) = -((m - 1 : ℕ) : ℂ) := by
      rw [Nat.cast_sub hm1]; push_cast; ring_nf; simp [I_sq]; ring
    rw [hneg, Complex.Gamma_neg_nat_eq_zero, mul_zero, div_zero]

theorem scatteringA_qEx2_half_int_zero (k : ℕ) :
    scatteringA (qEx2 ((k : ℝ) + 1 / 2)) 0 = 0 ∧
      ¬ IsZSEigenvalue (qEx2 ((k : ℝ) + 1 / 2)) 0 := by
  have hμ : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
  refine ⟨?_, fun h ↦ by simp at h⟩
  rw [scatteringA_qEx2 hμ le_rfl]
  have hneg : 1 / 2 - I * 0 - (((k : ℝ) + 1 / 2 : ℝ) : ℂ) = -(k : ℂ) := by push_cast; ring
  rw [hneg, Complex.Gamma_neg_nat_eq_zero]; simp

theorem isZSEigenvalue_qEx2_five_add_pi_div_seven_iff {ρ : ℂ} :
    IsZSEigenvalue (qEx2 (5 + Real.pi / 7)) ρ ↔
      ∃ m ∈ Finset.Icc (1 : ℕ) 5, ρ = I * (((5 + Real.pi / 7 : ℝ) : ℂ) - m + 1 / 2) := by
  have hμ : (0 : ℝ) < 5 + Real.pi / 7 := by positivity [Real.pi_pos]
  rw [isZSEigenvalue_qEx2_iff hμ]
  have hpi1 : 3 < Real.pi := Real.pi_gt_three
  have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
  constructor
  · rintro ⟨m, hm1, hm_lt, rfl⟩
    have hm6 : m ≤ 5 := Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (m : ℝ) < 6))
    exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm6⟩, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨hm1, hm5⟩ := Finset.mem_Icc.mp hm
    have hm_r : (m : ℝ) ≤ 5 := by exact_mod_cast hm5
    exact ⟨m, hm1, by linarith, rfl⟩

theorem card_eigenvalues_qEx2_five_add_pi_div_seven :
    ((Finset.Icc 1 5).image (fun m : ℕ ↦
      I * (((5 + Real.pi / 7 : ℝ) : ℂ) - m + 1 / 2))).card = 5 := by
  rw [Finset.card_image_of_injective]
  · simp
  · intro m n hmn
    have him := congr_arg Complex.im hmn
    simp only [mul_im, I_re, I_im, one_mul, zero_mul, sub_re, add_re,
      ofReal_re, natCast_re, div_ofNat_re, one_re] at him
    exact Nat.cast_injective (by linarith : (m : ℝ) = n)

private theorem ordinaryHypergeometric_neg_one (b : ℂ) {c : ℂ} (_hc : c ≠ 0) (z : ℂ) :
    ordinaryHypergeometric (-1 : ℂ) b c z = 1 - b / c * z := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := range 2)]
  · simp only [sum_range_succ, range_one, sum_singleton, Nat.factorial_zero, Nat.cast_one,
      inv_one, ascPochhammer_zero, eval_one, mul_one, pow_zero, smul_eq_mul, Nat.factorial_one,
      ascPochhammer_one, eval_X, pow_one]
    ring
  · intro n hn
    have h0 : (ascPochhammer ℂ n).eval (-1 : ℂ) = 0 := by
      rw [show (-1 : ℂ) = -((1 : ℕ) : ℂ) by norm_num]
      exact ascPochhammer_eval_neg_natCast_of_lt (by rw [Finset.mem_range, not_lt] at hn; omega)
    simp [h0]

private theorem ordinaryHypergeometric_neg_two (b : ℂ) {c : ℂ} (hc0 : c ≠ 0) (hc1 : c + 1 ≠ 0)
    (z : ℂ) :
    ordinaryHypergeometric (-2 : ℂ) b c z =
      1 - 2 * b / c * z + b * (b + 1) / (c * (c + 1)) * z ^ 2 := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := range 3)]
  · simp only [sum_range_succ, range_one, sum_singleton, Nat.factorial_zero, Nat.cast_one,
      inv_one, ascPochhammer_zero, eval_one, mul_one, pow_zero, smul_eq_mul, Nat.factorial_one,
      ascPochhammer_one, eval_X, pow_one, ascPochhammer_succ_eval, Nat.factorial_two,
      Nat.cast_ofNat]
    field_simp [hc0, hc1]; ring
  · intro n hn
    have h0 : (ascPochhammer ℂ n).eval (-2 : ℂ) = 0 := by
      rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num]
      exact ascPochhammer_eval_neg_natCast_of_lt (by rw [Finset.mem_range, not_lt] at hn; omega)
    simp [h0]

theorem zsJostPhi_qEx2_two {ρ : ℂ} (hρ : 0 ≤ ρ.im) (x : ℝ) :
    zsJostPhi (qEx2 2) ρ x = Complex.exp (-I * ρ * (x : ℂ)) •
      (1 - 4 * (((1 + Real.tanh x) / 2 : ℝ) : ℂ) / (1 / 2 - I * ρ) +
         6 * (((1 + Real.tanh x) / 2 : ℝ) : ℂ) ^ 2 / ((1 / 2 - I * ρ) * (3 / 2 - I * ρ)),
       -(2 / (1 - 2 * I * ρ)) / (Real.cosh x : ℂ) *
         (1 - 3 * (((1 + Real.tanh x) / 2 : ℝ) : ℂ) / (3 / 2 - I * ρ))) := by
  rw [zsJostPhi_qEx2 zero_lt_two hρ x]
  have hc0 : 1 / 2 - I * ρ ≠ 0 := by simpa using c_re_pos hρ 0
  have hc1 : 1 / 2 - I * ρ + 1 ≠ 0 := by simpa [add_assoc] using c_re_pos hρ 1
  have hc32 : (3 / 2 : ℂ) - I * ρ = 1 / 2 - I * ρ + 1 := by ring
  rw [show -((2 : ℝ) : ℂ) = (-2 : ℂ) by norm_num, show ((2 : ℝ) : ℂ) = 2 by norm_num,
    show 1 - (2 : ℂ) = (-1 : ℂ) by norm_num, show 1 + (2 : ℂ) = 3 by norm_num,
    ordinaryHypergeometric_neg_two 2 hc0 hc1,
    ordinaryHypergeometric_neg_one 3 (by rwa [hc32]), ← hc32]
  congr 2 <;> ring

theorem zsJostPhi_qEx2_two_I (x : ℝ) :
    zsJostPhi (qEx2 2) I x = Complex.exp (x : ℂ) •
      (1 - 8 / 3 * (((1 + Real.tanh x) / 2 : ℝ) : ℂ) +
         8 / 5 * (((1 + Real.tanh x) / 2 : ℝ) : ℂ) ^ 2,
       -(2 / 3) / (Real.cosh x : ℂ) * (1 - 6 / 5 * (((1 + Real.tanh x) / 2 : ℝ) : ℂ))) := by
  rw [zsJostPhi_qEx2_two (by simp) x]
  have hexp : -I * I * (x : ℂ) = (x : ℂ) := by ring_nf; simp [I_sq]
  have h1 : 1 / 2 - I * I = (3 / 2 : ℂ) := by ring_nf; simp [I_sq]; norm_num
  have h2 : 3 / 2 - I * I = (5 / 2 : ℂ) := by ring_nf; simp [I_sq]; norm_num
  have h3 : 1 - 2 * I * I = (3 : ℂ) := by ring_nf; simp [I_sq]; norm_num
  rw [hexp, h1, h2, h3]; congr 1; ext <;> ring

theorem zsJostPhi_qEx2_two_half_I (x : ℝ) :
    zsJostPhi (qEx2 2) (I / 2) x = Complex.exp ((x / 2 : ℝ) : ℂ) •
      (1 - 4 * (((1 + Real.tanh x) / 2 : ℝ) : ℂ) +
         3 * (((1 + Real.tanh x) / 2 : ℝ) : ℂ) ^ 2,
       -(Real.cosh x : ℂ)⁻¹ * (1 - 3 / 2 * (((1 + Real.tanh x) / 2 : ℝ) : ℂ))) := by
  rw [zsJostPhi_qEx2_two (by simp) x]
  have hexp : -I * (I / 2) * (x : ℂ) = ((x / 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; simp [I_sq]; ring
  have h1 : 1 / 2 - I * (I / 2) = (1 : ℂ) := by ring_nf; simp [I_sq]; norm_num
  have h2 : 3 / 2 - I * (I / 2) = (2 : ℂ) := by ring_nf; simp [I_sq]; norm_num
  have h3 : 1 - 2 * I * (I / 2) = (2 : ℂ) := by ring_nf; simp [I_sq]; norm_num
  rw [hexp, h1, h2, h3]; congr 1; ext <;> ring

theorem zsJostPhi_qEx2_two_I_zero :
    zsJostPhi (qEx2 2) I 0 = ((1 / 15 : ℂ), -(4 / 15 : ℂ)) := by
  rw [zsJostPhi_qEx2_two_I]; simp; norm_num

theorem zsJostPhi_qEx2_two_half_I_zero :
    zsJostPhi (qEx2 2) (I / 2) 0 = (-(1 / 4 : ℂ), -(1 / 4 : ℂ)) := by
  rw [zsJostPhi_qEx2_two_half_I]; simp; norm_num

theorem scatteringA_qEx2_two {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    scatteringA (qEx2 2) ρ =
      ((ρ - I / 2) * (ρ - 3 * I / 2)) / ((ρ + I / 2) * (ρ + 3 * I / 2)) := by
  rw [scatteringA_qEx2 zero_lt_two hρ]
  let c : ℂ := 1 / 2 - I * ρ
  by_cases h1 : ρ = I / 2
  · subst h1
    have hc : 1 / 2 - I * (I / 2) - ((2 : ℝ) : ℂ) = -((1 : ℕ) : ℂ) := by
      push_cast; ring_nf; simp [I_sq]; norm_num
    rw [hc, Complex.Gamma_neg_nat_eq_zero]; simp
  by_cases h2 : ρ = 3 * I / 2
  · subst h2
    have hc : 1 / 2 - I * (3 * I / 2) - ((2 : ℝ) : ℂ) = 0 := by
      push_cast; ring_nf; simp [I_sq]
    rw [hc, Complex.Gamma_zero]; simp
  have hc1_ne : c - 1 ≠ 0 := fun h ↦ h1 (by
    have hc1 : c = 1 := sub_eq_zero.mp h
    calc ρ = (-I) * (1 / 2 - c) := by dsimp [c]; ring_nf; simp [I_sq]
      _ = (-I) * (1 / 2 - 1) := by rw [hc1]
      _ = I / 2 := by ring)
  have hc2_ne : c - 2 ≠ 0 := fun h ↦ h2 (by
    have hc2 : c = 2 := sub_eq_zero.mp h
    calc ρ = (-I) * (1 / 2 - c) := by dsimp [c]; ring_nf; simp [I_sq]
      _ = (-I) * (1 / 2 - 2) := by rw [hc2]
      _ = 3 * I / 2 := by ring)
  have hc0 : c ≠ 0 := by simpa [c] using c_re_pos hρ 0
  have hc1 : c + 1 ≠ 0 := by simpa [c, add_assoc] using c_re_pos hρ 1
  have hGc2 : Complex.Gamma (c + 2) = c * (c + 1) * Complex.Gamma c := by
    rw [show c + 2 = (c + 1) + 1 by ring, Complex.Gamma_add_one _ hc1,
      Complex.Gamma_add_one _ hc0]; ring
  have hGcm2 : Complex.Gamma c = (c - 1) * (c - 2) * Complex.Gamma (c - 2) := by
    rw [show c = (c - 1) + 1 by ring, Complex.Gamma_add_one _ hc1_ne,
      show c - 1 = (c - 2) + 1 by ring, Complex.Gamma_add_one _ hc2_ne]; ring
  have hGc2_ne : Complex.Gamma (c - 2) ≠ 0 := by
    intro h; obtain ⟨k, hk⟩ := (Complex.Gamma_eq_zero_iff _).mp h
    have hre := congr_arg Complex.re hk
    simp only [c, sub_re, div_ofNat_re, one_re, mul_re, I_re, zero_mul, I_im, one_mul,
      zero_sub, neg_re, natCast_re, re_ofNat] at hre
    have hk_lt : (k : ℝ) < 2 := by linarith
    have hk_le : k ≤ 1 := Nat.lt_succ_iff.mp (by exact_mod_cast hk_lt)
    interval_cases k
    · exact hc2_ne (by simpa using hk)
    · exact hc1_ne (by linear_combination hk)
  have hG_ratio : Complex.Gamma c ^ 2 / (Complex.Gamma (c + 2) * Complex.Gamma (c - 2)) =
      ((c - 1) * (c - 2)) / (c * (c + 1)) := by
    rw [hGc2, hGcm2]
    field_simp [hGc2_ne, hc0, hc1, hc1_ne, hc2_ne]
  have hc_prod : c * (c + 1) = -((ρ + I / 2) * (ρ + 3 * I / 2)) := by
    dsimp [c]; ring_nf; simp [I_sq]; ring
  have hcm_prod : (c - 1) * (c - 2) = -((ρ - I / 2) * (ρ - 3 * I / 2)) := by
    dsimp [c]; ring_nf; simp [I_sq]; ring
  rw [show 1 / 2 - I * ρ + ((2 : ℝ) : ℂ) = c + 2 by simp [c],
    show 1 / 2 - I * ρ - ((2 : ℝ) : ℂ) = c - 2 by simp [c],
    show (1 / 2 - I * ρ : ℂ) = c from rfl, hG_ratio, hcm_prod, hc_prod, neg_div_neg_eq]

end Papers.arxiv_2505_02169
