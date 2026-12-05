module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "On algebraic structures
   underlying the rational Kashiwara-Miwa-type models", arXiv:2508.12537 (v1),
   https://arxiv.org/abs/2508.12537v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12537.FaddeevWeights
public import PaperLib.Analysis.EllipticGamma.HyperbolicGamma
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PaperLib.Analysis.EllipticGamma.HyperbolicBetaIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Faddeev Modular Summation Formula `M-sum` (Section 6.4, eq. 6.27)

Formalization of the modular summation formula (Section 6.4, eq. 6.27) of
Sergey Sergeev, *On algebraic structures underlying the rational Kashiwara-Miwa-type models*
(`arXiv:2508.12537v1`):
$$\int_{-\infty}^{\infty} V_{\mu_1}(x, y)\, S(y)\, V_{\mu_2}(y, z)\, dy
  = V_{\mu_1 + \mu_2}(x, z).$$

## Contents

- Exact algebraic bridges (under standard Lean axioms) expressing `faddeevDilog`, `modPhi`,
  `modS`, and `modV` in terms of Ruijsenaars' `EllipticGamma.hyperbolicGamma` and
  `EllipticGamma.hyperbolicGammaPM` at periods $(\omega_1, \omega_2) = (b, b^{-1})$:
  `faddeevDilog_eq_hyperbolicGamma`, `modPhi_eq_hyperbolicGamma`, `modS_mul_hyperbolicGammaPM`,
  `modS_eq_inv_two_mul_hyperbolicGammaPM`, and `modV_eq_hyperbolicGamma`.
- Proof of the modular summation formula `modV_summation` (and real-argument specialization
  `modV_summation_real`) via the allowlisted hyperbolic Askey–Wilson beta integral
  `EllipticGamma.hyperbolicAskeyWilson_integral`.
- Unconditional joint non-vacuity witness `modV_summation_nonvacuous` (under standard Lean axioms)
  at $b = 1 + i$, $\mu_1 = \mu_2 = \eta / 4$, $x = 1/8$, $z = -1/8$, verifying all hypotheses of
  `modV_summation` together with $V_{\mu_1 + \mu_2}(x, z) \neq 0$.

## Axioms

Only `modV_summation` and `modV_summation_real` depend on the allowlisted megatheorem
`EllipticGamma.hyperbolicAskeyWilson_integral`. All bridge theorems and
`modV_summation_nonvacuous` use strictly standard Lean axioms.
-/

public section

namespace Papers.arxiv_2508_12537

open Complex EllipticGamma PaperLib.EllipticGamma MeasureTheory TauCeti
open scoped Real

/-! ### Bridge to Ruijsenaars' Hyperbolic Gamma Function -/

section HyperbolicGammaBridge

private lemma div_inv_im_pos {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) :
    0 < (b / b⁻¹).im := by
  rw [div_inv_eq_mul, mul_im]; nlinarith

private lemma inv_re_pos {b : ℂ} (hbre : 0 < b.re) : 0 < (b⁻¹).re := by
  rw [inv_re]; exact div_pos hbre (Complex.normSq_pos.mpr (mod_b_ne_zero_of_pos hbre))

private lemma modEta_im_eq (b : ℂ) : (modEta b).im = (b.re + (b⁻¹).re) / 2 := by
  rw [modEta_def, show I * (b + b⁻¹) / 2 = ((1 / 2 : ℝ) : ℂ) * ((b + b⁻¹) * I) by
      push_cast; ring,
    Complex.im_ofReal_mul, Complex.mul_I_im, Complex.add_re]
  ring

private lemma bernoulliTwoTwo_faddeev {b : ℂ} (hb0 : b ≠ 0) (w : ℂ) :
    bernoulliTwoTwo (I * (w - modEta b)) b b⁻¹ = -w ^ 2 - (b ^ 2 + b⁻¹ ^ 2) / 12 := by
  rw [bernoulliTwoTwo_def, modEta_def, mul_inv_cancel₀ hb0]
  field_simp [hb0]; ring_nf; simp only [I_sq, I_pow_three, I_pow_four]; ring

private lemma exp_q_period_eq {b : ℂ} (hb0 : b ≠ 0) :
    exp (2 * Real.pi * I * b / b⁻¹) = modQ b ^ 2 := by
  rw [modQ_def, ← exp_nat_mul]; congr 1; push_cast; field_simp [hb0]

private lemma exp_qt_period_eq {b : ℂ} (hb0 : b ≠ 0) :
    exp (-2 * Real.pi * I * b⁻¹ / b) = modQBar b ^ 2 := by
  rw [modQBar_def, ← exp_nat_mul]; congr 1; push_cast; field_simp [hb0]

private lemma exp_num_arg_eq {b : ℂ} (hb0 : b ≠ 0) (w : ℂ) :
    exp (-2 * Real.pi * I * (I * (w - modEta b)) / b⁻¹) * exp (2 * Real.pi * I * b / b⁻¹) =
      exp (2 * Real.pi * (w + modEta b) * b) := by
  rw [← exp_add, show -2 * Real.pi * I * (I * (w - modEta b)) / b⁻¹ +
      2 * Real.pi * I * b / b⁻¹ = 2 * Real.pi * (w + modEta b) * b + -(2 * Real.pi * I) by
    rw [modEta_def]; field_simp [hb0]; ring_nf; simp only [I_sq, I_pow_three]; ring,
    exp_add, exp_neg, exp_two_pi_mul_I, inv_one, mul_one]

private lemma exp_den_arg_eq {b : ℂ} (hb0 : b ≠ 0) (w : ℂ) :
    exp (-2 * Real.pi * I * (I * (w - modEta b)) / b) =
      exp (2 * Real.pi * (w - modEta b) / b) := by
  congr 1; field_simp [hb0]; ring_nf; simp only [I_sq]; ring

/-- Exact bridge expressing Faddeev's quantum dilogarithm $\varphi(w)$ in terms of Ruijsenaars'
hyperbolic gamma function $G(i(w - \eta) \mid b, b^{-1})$. -/
theorem faddeevDilog_eq_hyperbolicGamma {b : ℂ} (hb0 : b ≠ 0) (w : ℂ) :
    faddeevDilog b w =
      exp (I * Real.pi * w ^ 2 / 2 + I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 24) *
        hyperbolicGamma (I * (w - modEta b)) b b⁻¹ := by
  rw [hyperbolicGamma_def, bernoulliTwoTwo_faddeev hb0 w, exp_num_arg_eq hb0 w,
    exp_q_period_eq hb0, exp_qt_period_eq hb0, exp_den_arg_eq hb0 w,
    ← faddeevDilogNum_def, ← faddeevDilogDen_def, ← mul_div_assoc, ← mul_assoc, ← exp_add,
    show I * Real.pi * w ^ 2 / 2 + I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 24 +
      Real.pi * I / 2 * (-w ^ 2 - (b ^ 2 + b⁻¹ ^ 2) / 12) = 0 by ring,
    exp_zero, one_mul, faddeevDilog_def]

/-- Exact bridge expressing the normalizing scalar $\Phi(\mu)$ (eq. 6.23) in terms of
$G(-2 i \mu \mid b, b^{-1})$: the quadratic phase and constant phase cancel identically, leaving
the multiplicative linear factor $\exp(\pi(b^{-1} - b)\mu)$. -/
theorem modPhi_eq_hyperbolicGamma {b : ℂ} (hb0 : b ≠ 0) (μ : ℂ) :
    modPhi b μ =
      2 * exp (Real.pi * (b⁻¹ - b) * μ) * hyperbolicGamma (-2 * I * μ) b b⁻¹ := by
  rw [modPhi_def, modGamma_def, modPhiZeroSq_def, faddeevDilog_eq_hyperbolicGamma hb0,
    show I * (modEta b - 2 * μ - modEta b) = -2 * I * μ by ring]
  have hexp :
      exp (I * Real.pi / 4) * exp (I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 12) *
          exp (-2 * I * Real.pi * μ ^ 2 - 2 * Real.pi * b * μ) *
          exp (I * Real.pi * (modEta b - 2 * μ) ^ 2 / 2 + I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 24) =
        exp (Real.pi * (b⁻¹ - b) * μ) := by
    rw [← exp_add, ← exp_add, ← exp_add]; congr 1
    rw [modEta_def]; field_simp [hb0]; ring_nf; simp only [I_sq, I_pow_three]; ring
  rw [← hexp]; ring

/-- Product identity relating the modular measure $S(y) = 2 \sinh(\pi b y)\sinh(\pi b^{-1} y)$
to the hyperbolic gamma denominator $G_\pm(i y \mid b, b^{-1})$:
$2 S(y) G_\pm(i y \mid b, b^{-1}) = 1$. -/
theorem modS_mul_hyperbolicGammaPM {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (y : ℂ)
    (hy : exp (2 * Real.pi * b⁻¹ * y) ≠ 1)
    (hd1 : qPochhammerInf (exp (-2 * Real.pi * b⁻¹ * y)) (modQBar b ^ 2) ≠ 0)
    (hd2 : qPochhammerInf (exp (2 * Real.pi * b⁻¹ * y) * modQBar b ^ 2) (modQBar b ^ 2) ≠ 0) :
    2 * modS b y * hyperbolicGammaPM (I * y) b b⁻¹ = 1 := by
  have hb0 := mod_b_ne_zero_of_pos hbre
  have hω := div_inv_im_pos hbre hbim
  have hz2 : exp (-2 * Real.pi * I * (I * y + b) / b) ≠ 1 := by
    rw [show -2 * Real.pi * I * (I * y + b) / b = 2 * Real.pi * b⁻¹ * y + -(2 * Real.pi * I) by
        field_simp [hb0]; ring_nf; simp only [I_sq]; ring,
      exp_add, exp_neg, exp_two_pi_mul_I, inv_one, mul_one]
    exact hy
  have hshift : hyperbolicGamma (b + b⁻¹ - -(I * y)) b b⁻¹ =
      2 * modS b y * hyperbolicGamma (I * y) b b⁻¹ := by
    rw [show b + b⁻¹ - -(I * y) = I * y + b + b⁻¹ by ring,
      hyperbolicGamma_add_omega₂ hω hz2, hyperbolicGamma_add_omega₁ (I * y) hω]
    have hsin1 : Complex.sin (Real.pi * (I * y + b) / b) = -I * sinh (Real.pi * b⁻¹ * y) := by
      rw [show (Real.pi : ℂ) * (I * y + b) / b = (Real.pi * b⁻¹ * y) * I + Real.pi by
          field_simp [hb0], Complex.sin_add_pi, Complex.sin_mul_I]; ring
    have hsin2 : Complex.sin (Real.pi * (I * y) / b⁻¹) = I * sinh (Real.pi * b * y) := by
      rw [show (Real.pi : ℂ) * (I * y) / b⁻¹ = (Real.pi * b * y) * I by field_simp [hb0],
        Complex.sin_mul_I]; ring
    rw [hsin1, hsin2, modS_def]; ring_nf; simp only [I_sq]; ring
  have hrefl : hyperbolicGamma (b + b⁻¹ - -(I * y)) b b⁻¹ *
      hyperbolicGamma (-(I * y)) b b⁻¹ = 1 := by
    refine hyperbolicGamma_reflection hω ?_ ?_
    · rw [exp_qt_period_eq hb0]; convert hd1 using 2
      field_simp [hb0]; ring_nf; simp only [I_sq]; ring
    · rw [exp_qt_period_eq hb0, show exp (-2 * Real.pi * I * (b + b⁻¹ - -(I * y)) / b) =
          exp (2 * Real.pi * b⁻¹ * y) * modQBar b ^ 2 by
        rw [modQBar_def, ← exp_nat_mul, ← exp_add,
          show -2 * Real.pi * I * (b + b⁻¹ - -(I * y)) / b =
            (2 * Real.pi * b⁻¹ * y + (2 : ℕ) * (-I * Real.pi * b⁻¹ ^ 2)) + -(2 * Real.pi * I) by
            push_cast; field_simp [hb0]; ring_nf; simp only [I_sq]; ring,
          exp_add, exp_neg, exp_two_pi_mul_I, inv_one, mul_one]]
      exact hd2
  rw [hyperbolicGammaPM_def, ← mul_assoc, ← hshift]; exact hrefl

/-- Reciprocal form of the measure bridge: $S(y) = (2 G_\pm(i y \mid b, b^{-1}))^{-1}$. -/
theorem modS_eq_inv_two_mul_hyperbolicGammaPM {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (y : ℂ)
    (hy : exp (2 * Real.pi * b⁻¹ * y) ≠ 1)
    (hd1 : qPochhammerInf (exp (-2 * Real.pi * b⁻¹ * y)) (modQBar b ^ 2) ≠ 0)
    (hd2 : qPochhammerInf (exp (2 * Real.pi * b⁻¹ * y) * modQBar b ^ 2) (modQBar b ^ 2) ≠ 0) :
    modS b y = (2 * hyperbolicGammaPM (I * y) b b⁻¹)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    linear_combination modS_mul_hyperbolicGammaPM hbre hbim y hy hd1 hd2)

private lemma faddeevDilog_ratio_eq_hyperbolicGamma {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    (μ w : ℂ)
    (hd1 : faddeevDilogDen b (w + μ - modEta b) ≠ 0)
    (hd2 : faddeevDilogDen b (-w - μ + modEta b) ≠ 0) :
    faddeevDilog b (w - μ + modEta b) / faddeevDilog b (w + μ - modEta b) =
      exp (-2 * Real.pi * I * (μ - modEta b) * w) *
        (hyperbolicGamma (-I * μ + I * w) b b⁻¹ * hyperbolicGamma (-I * μ - I * w) b b⁻¹) := by
  have hb0 := mod_b_ne_zero_of_pos hbre
  have hω := div_inv_im_pos hbre hbim
  rw [faddeevDilog_eq_hyperbolicGamma hb0 (w - μ + modEta b),
    faddeevDilog_eq_hyperbolicGamma hb0 (w + μ - modEta b)]
  have harg1 : I * (w - μ + modEta b - modEta b) = -I * μ + I * w := by ring
  have harg2 : I * (w + μ - modEta b - modEta b) = b + b⁻¹ - (-I * μ - I * w) := by
    rw [modEta_def]; ring_nf; simp only [I_sq]; ring
  rw [harg1, harg2]
  have hrefl : hyperbolicGamma (b + b⁻¹ - (-I * μ - I * w)) b b⁻¹ *
      hyperbolicGamma (-I * μ - I * w) b b⁻¹ = 1 := by
    refine hyperbolicGamma_reflection hω ?_ ?_
    · rw [exp_qt_period_eq hb0]; rw [faddeevDilogDen_def] at hd2
      convert hd2 using 2; field_simp [hb0]; ring_nf; simp only [I_sq]; ring
    · rw [exp_qt_period_eq hb0, ← harg2, exp_den_arg_eq hb0 (w + μ - modEta b)]
      simpa only [faddeevDilogDen_def] using hd1
  have hginv : (hyperbolicGamma (b + b⁻¹ - (-I * μ - I * w)) b b⁻¹)⁻¹ =
      hyperbolicGamma (-I * μ - I * w) b b⁻¹ := by
    rw [inv_eq_iff_eq_inv]; exact eq_inv_of_mul_eq_one_left hrefl
  have hexp :
      exp (I * Real.pi * (w - μ + modEta b) ^ 2 / 2 + I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 24) /
        exp (I * Real.pi * (w + μ - modEta b) ^ 2 / 2 + I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 24) =
        exp (-2 * Real.pi * I * (μ - modEta b) * w) := by
    rw [← exp_sub]; congr 1; ring
  rw [mul_div_mul_comm, hexp, div_eq_mul_inv, hginv]

/-- Exact representation of the Boltzmann weight $V_\mu(x, y)$ (eq. 6.21) in terms of
`EllipticGamma.hyperbolicGamma`: the asymmetric exponential $\exp(2\pi i (\mu - \eta) x)$ cancels
identically against the two Faddeev dilogarithm ratios. -/
theorem modV_eq_hyperbolicGamma {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (μ x y : ℂ)
    (hm1 : faddeevDilogDen b ((x - y) / 2 + μ - modEta b) ≠ 0)
    (hm2 : faddeevDilogDen b (-((x - y) / 2) - μ + modEta b) ≠ 0)
    (hp1 : faddeevDilogDen b ((x + y) / 2 + μ - modEta b) ≠ 0)
    (hp2 : faddeevDilogDen b (-((x + y) / 2) - μ + modEta b) ≠ 0) :
    modV b μ x y =
      (2 * exp (Real.pi * (b⁻¹ - b) * μ) * hyperbolicGamma (-2 * I * μ) b b⁻¹)⁻¹ *
        hyperbolicGamma (-I * μ + I * (x - y) / 2) b b⁻¹ *
        hyperbolicGamma (-I * μ - I * (x - y) / 2) b b⁻¹ *
        hyperbolicGamma (-I * μ + I * (x + y) / 2) b b⁻¹ *
        hyperbolicGamma (-I * μ - I * (x + y) / 2) b b⁻¹ := by
  have hb0 := mod_b_ne_zero_of_pos hbre
  rw [modV_def, modPhi_eq_hyperbolicGamma hb0 μ,
    faddeevDilog_ratio_eq_hyperbolicGamma hbre hbim μ ((x - y) / 2) hm1 hm2,
    faddeevDilog_ratio_eq_hyperbolicGamma hbre hbim μ ((x + y) / 2) hp1 hp2]
  have hcancel : exp (2 * Real.pi * I * (μ - modEta b) * x) *
      exp (-2 * Real.pi * I * (μ - modEta b) * ((x - y) / 2)) *
      exp (-2 * Real.pi * I * (μ - modEta b) * ((x + y) / 2)) = 1 := by
    rw [← exp_add, ← exp_add,
      show 2 * Real.pi * I * (μ - modEta b) * x +
        -2 * Real.pi * I * (μ - modEta b) * ((x - y) / 2) +
        -2 * Real.pi * I * (μ - modEta b) * ((x + y) / 2) = 0 by ring, exp_zero]
  rw [show -I * μ + I * ((x - y) / 2) = -I * μ + I * (x - y) / 2 by ring,
    show -I * μ - I * ((x - y) / 2) = -I * μ - I * (x - y) / 2 by ring,
    show -I * μ + I * ((x + y) / 2) = -I * μ + I * (x + y) / 2 by ring,
    show -I * μ - I * ((x + y) / 2) = -I * μ - I * (x + y) / 2 by ring]
  linear_combination ((2 * exp (Real.pi * (b⁻¹ - b) * μ) * hyperbolicGamma (-2 * I * μ) b b⁻¹)⁻¹ *
    hyperbolicGamma (-I * μ + I * (x - y) / 2) b b⁻¹ *
    hyperbolicGamma (-I * μ - I * (x - y) / 2) b b⁻¹ *
    hyperbolicGamma (-I * μ + I * (x + y) / 2) b b⁻¹ *
    hyperbolicGamma (-I * μ - I * (x + y) / 2) b b⁻¹) * hcancel

end HyperbolicGammaBridge

/-! ### Almost-Everywhere Pole Avoidance and Modular Summation Formula (`M-sum`) -/

section ModularSummation

private lemma ae_qPochhammerInf_exp_linear_ne_zero {c β γ : ℂ} (hc : c ≠ 0)
    (hq : ‖exp γ‖ < 1) :
    ∀ᵐ t : ℝ, qPochhammerInf (exp (c * (t : ℂ) + β)) (exp γ) ≠ 0 := by
  let S : Set ℝ := {t : ℝ | qPochhammerInf (exp (c * (t : ℂ) + β)) (exp γ) = 0}
  have hsub : S ⊆ ⋃ p : ℕ × ℤ,
      {t : ℝ | c * (t : ℂ) + β + (p.1 : ℂ) * γ = (p.2 : ℂ) * (2 * Real.pi * I)} := by
    intro t ht
    by_contra hnot
    apply qPochhammerInf_ne_zero hq _ ht
    intro k hk
    rw [← exp_nat_mul, ← exp_add, exp_eq_one_iff] at hk
    obtain ⟨m, hm⟩ := hk
    exact hnot (Set.mem_iUnion.mpr ⟨(k, m), by simpa [add_assoc] using hm⟩)
  have hcount : S.Countable := by
    refine (Set.countable_iUnion fun p : ℕ × ℤ => Set.Subsingleton.countable ?_).mono hsub
    intro t₁ ht₁ t₂ ht₂
    have hdiff : c * ((t₁ : ℂ) - (t₂ : ℂ)) = 0 := by
      have h1 : c * (t₁ : ℂ) + β + (p.1 : ℂ) * γ = (p.2 : ℂ) * (2 * Real.pi * I) := ht₁
      have h2 : c * (t₂ : ℂ) + β + (p.1 : ℂ) * γ = (p.2 : ℂ) * (2 * Real.pi * I) := ht₂
      linear_combination h1 - h2
    exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hc))
  rw [ae_iff]; simpa [S] using hcount.measure_zero (volume : Measure ℝ)

private lemma ae_faddeevDilogDen_affine_ne_zero {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    {s : ℂ} (hs : s ≠ 0) (w₀ : ℂ) :
    ∀ᵐ t : ℝ, faddeevDilogDen b (s * (t : ℂ) + w₀) ≠ 0 := by
  have hb0 := mod_b_ne_zero_of_pos hbre
  have hc : 2 * Real.pi * s / b ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) hs) hb0
  have hγ : exp (-2 * I * Real.pi * b⁻¹ ^ 2) = modQBar b ^ 2 := by
    rw [modQBar_def, ← exp_nat_mul]; congr 1; push_cast; ring
  have hq : ‖exp (-2 * I * Real.pi * b⁻¹ ^ 2)‖ < 1 := by
    rw [hγ]; exact norm_modQBar_sq_lt_one hbre hbim
  filter_upwards [ae_qPochhammerInf_exp_linear_ne_zero
    (β := 2 * Real.pi * (w₀ - modEta b) / b) hc hq] with t ht
  rw [faddeevDilogDen_def, ← hγ]; convert ht using 2; ring

private lemma ae_exp_two_pi_bInv_ne_one {b : ℂ} (hbre : 0 < b.re) :
    ∀ᵐ t : ℝ, exp (2 * Real.pi * b⁻¹ * (2 * (t : ℂ))) ≠ 1 := by
  have hae : ∀ᵐ t : ℝ, t ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hae] with t ht h1
  have hnorm := congrArg norm h1
  rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at hnorm
  have hre : (2 * (Real.pi : ℂ) * b⁻¹ * (2 * (t : ℂ))).re = 4 * Real.pi * (b⁻¹).re * t := by
    rw [show 2 * (Real.pi : ℂ) * b⁻¹ * (2 * (t : ℂ)) = ((4 * Real.pi * t : ℝ) : ℂ) * b⁻¹ by
      push_cast; ring, Complex.re_ofReal_mul]; ring
  rw [hre] at hnorm
  have hpos : 0 < 4 * Real.pi * (b⁻¹).re := by
    have := inv_re_pos hbre; have := Real.pi_pos; positivity
  exact ht ((mul_eq_zero.mp hnorm).resolve_left hpos.ne')

private lemma hyperbolicGamma_neg_two_I_mul_ne_zero {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    {μ : ℂ} (hμ0 : 0 < μ.im) (hμ1 : μ.im < (modEta b).im)
    (hden : faddeevDilogDen b (modEta b - 2 * μ) ≠ 0) :
    hyperbolicGamma (-2 * I * μ) b b⁻¹ ≠ 0 := by
  have hb0 := mod_b_ne_zero_of_pos hbre
  have hstrip : |(modEta b - 2 * μ).im| < (modEta b).im := by
    rw [sub_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, abs_lt]
    constructor <;> linarith
  have hnum : faddeevDilogNum b (modEta b - 2 * μ) ≠ 0 := fun h0 =>
    hden ((faddeevDilogNum_eq_zero_iff_den_eq_zero_in_strip hbre hbim hstrip).mp h0)
  have hfne : faddeevDilog b (modEta b - 2 * μ) ≠ 0 := by
    rw [faddeevDilog_def]; exact div_ne_zero hnum hden
  rw [faddeevDilog_eq_hyperbolicGamma hb0 (modEta b - 2 * μ),
    show I * (modEta b - 2 * μ - modEta b) = -2 * I * μ by ring] at hfne
  exact right_ne_zero_of_mul hfne

/-- **Faddeev modular summation formula** (Section 6.4, eq. 6.27):
for $\mathrm{Re}(b) > 0$, $\mathrm{Im}(b) > 0$, strip bounds $|\mathrm{Im}(x)|/2 <
\mathrm{Im}(\mu_1)$,
$|\mathrm{Im}(z)|/2 < \mathrm{Im}(\mu_2)$, $\mathrm{Im}(\mu_1 + \mu_2) < \mathrm{Im}(\eta)$, and
away from denominator zeros of the right-hand side,
$$\int_{-\infty}^{\infty} V_{\mu_1}(x, y)\, S(y)\, V_{\mu_2}(y, z)\, dy
  = V_{\mu_1 + \mu_2}(x, z).$$
Proved via the allowlisted hyperbolic Askey–Wilson beta integral
`EllipticGamma.hyperbolicAskeyWilson_integral`. -/
theorem modV_summation {b μ₁ μ₂ x z : ℂ}
    (hbre : 0 < b.re) (hbim : 0 < b.im)
    (hx : |x.im| / 2 < μ₁.im) (hz : |z.im| / 2 < μ₂.im)
    (hbal : (μ₁ + μ₂).im < (modEta b).im)
    (hd_mu1 : faddeevDilogDen b (modEta b - 2 * μ₁) ≠ 0)
    (hd_mu2 : faddeevDilogDen b (modEta b - 2 * μ₂) ≠ 0)
    (hd_sum : faddeevDilogDen b (modEta b - 2 * (μ₁ + μ₂)) ≠ 0)
    (hd_pp : faddeevDilogDen b ((x + z) / 2 - (μ₁ + μ₂) + modEta b) ≠ 0)
    (hd_pm : faddeevDilogDen b ((x - z) / 2 - (μ₁ + μ₂) + modEta b) ≠ 0)
    (hd_mp : faddeevDilogDen b (-((x - z) / 2) - (μ₁ + μ₂) + modEta b) ≠ 0)
    (hd_mm : faddeevDilogDen b (-((x + z) / 2) - (μ₁ + μ₂) + modEta b) ≠ 0)
    (hd_rp : faddeevDilogDen b ((x + z) / 2 + (μ₁ + μ₂) - modEta b) ≠ 0)
    (hd_rm : faddeevDilogDen b ((x - z) / 2 + (μ₁ + μ₂) - modEta b) ≠ 0) :
    (∫ y : ℝ, modV b μ₁ x y * modS b y * modV b μ₂ y z) =
      modV b (μ₁ + μ₂) x z := by
  have hb0 := mod_b_ne_zero_of_pos hbre
  have hω := div_inv_im_pos hbre hbim
  have hμ1_pos : 0 < μ₁.im := by linarith [abs_nonneg x.im]
  have hμ2_pos : 0 < μ₂.im := by linarith [abs_nonneg z.im]
  have hμ1_lt : μ₁.im < (modEta b).im := by rw [add_im] at hbal; linarith
  have hμ2_lt : μ₂.im < (modEta b).im := by rw [add_im] at hbal; linarith
  have hμ12_pos : 0 < (μ₁ + μ₂).im := by rw [add_im]; linarith
  let a : Fin 4 → ℂ := fun j => match j with
    | 0 => -I * μ₁ + I * x / 2
    | 1 => -I * μ₁ - I * x / 2
    | 2 => -I * μ₂ + I * z / 2
    | 3 => -I * μ₂ - I * z / 2
  have ha_re : ∀ j : Fin 4, 0 < (a j).re := by
    intro j
    fin_cases j <;>
      simp only [a, add_re, sub_re, neg_re, neg_im, mul_re, I_re, I_im, div_ofNat_re,
        zero_mul, one_mul, zero_sub]
    · linarith [(abs_lt.mp (by linarith : |x.im| < 2 * μ₁.im)).2]
    · linarith [(abs_lt.mp (by linarith : |x.im| < 2 * μ₁.im)).1]
    · linarith [(abs_lt.mp (by linarith : |z.im| < 2 * μ₂.im)).2]
    · linarith [(abs_lt.mp (by linarith : |z.im| < 2 * μ₂.im)).1]
  have hsum_a : ∑ j : Fin 4, a j = -2 * I * (μ₁ + μ₂) := by
    rw [Fin.sum_univ_four]; dsimp only [a]; ring
  have hbal_aw : ((∑ j : Fin 4, a j - (b + b⁻¹)) / (b * b⁻¹)).re < 0 := by
    rw [hsum_a, mul_inv_cancel₀ hb0, div_one,
      show (-2 * I * (μ₁ + μ₂) - (b + b⁻¹)).re = 2 * ((μ₁ + μ₂).im - (modEta b).im) by
        rw [modEta_im_eq]; simp [sub_eq_add_neg]; ring]
    linarith
  have hden_bridge : ∀ w : ℂ, faddeevDilogDen b w ≠ 0 →
      qPochhammerInf (exp (-2 * Real.pi * I * (I * (w - modEta b)) / b))
        (exp (-2 * Real.pi * I * b⁻¹ / b)) ≠ 0 := by
    intro w hw; rw [exp_den_arg_eq hb0 w, exp_qt_period_eq hb0]
    simpa only [faddeevDilogDen_def] using hw
  have hden_pair : ∀ j k : Fin 4, j < k →
      qPochhammerInf (exp (-2 * Real.pi * I * (a j + a k) / b))
        (exp (-2 * Real.pi * I * b⁻¹ / b)) ≠ 0 := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;> try exact absurd hjk (by decide)
    all_goals dsimp only [a]
    · convert hden_bridge (modEta b - 2 * μ₁) hd_mu1 using 3; ring
    · convert hden_bridge ((x + z) / 2 - (μ₁ + μ₂) + modEta b) hd_pp using 3; ring
    · convert hden_bridge ((x - z) / 2 - (μ₁ + μ₂) + modEta b) hd_pm using 3; ring
    · convert hden_bridge (-((x - z) / 2) - (μ₁ + μ₂) + modEta b) hd_mp using 3; ring
    · convert hden_bridge (-((x + z) / 2) - (μ₁ + μ₂) + modEta b) hd_mm using 3; ring
    · convert hden_bridge (modEta b - 2 * μ₂) hd_mu2 using 3; ring
  have hden_sum₁ : qPochhammerInf (exp (-2 * Real.pi * I * (∑ j : Fin 4, a j) / b))
      (exp (-2 * Real.pi * I * b⁻¹ / b)) ≠ 0 := by
    rw [hsum_a]; convert hden_bridge (modEta b - 2 * (μ₁ + μ₂)) hd_sum using 3; ring
  have hden_sum₂ : qPochhammerInf
      (exp (-2 * Real.pi * I * (∑ j : Fin 4, a j) / b⁻¹) * exp (2 * Real.pi * I * b / b⁻¹))
      (exp (2 * Real.pi * I * b / b⁻¹)) ≠ 0 := by
    have hstrip : |(modEta b - 2 * (μ₁ + μ₂)).im| < (modEta b).im := by
      rw [sub_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, abs_lt]
      constructor <;> linarith
    have hnum : faddeevDilogNum b (modEta b - 2 * (μ₁ + μ₂)) ≠ 0 := fun h0 =>
      hd_sum ((faddeevDilogNum_eq_zero_iff_den_eq_zero_in_strip hbre hbim hstrip).mp h0)
    rw [hsum_a, show -2 * I * (μ₁ + μ₂) = I * (modEta b - 2 * (μ₁ + μ₂) - modEta b) by ring,
      exp_num_arg_eq hb0, exp_q_period_eq hb0]
    simpa only [faddeevDilogNum_def] using hnum
  have hbeta := hyperbolicAskeyWilson_integral hω hbre (inv_re_pos hbre) ha_re hbal_aw
    hden_pair hden_sum₁ hden_sum₂
  have hγ : exp (-2 * I * Real.pi * b⁻¹ ^ 2) = modQBar b ^ 2 := by
    rw [modQBar_def, ← exp_nat_mul]; congr 1; push_cast; ring
  have hq : ‖exp (-2 * I * Real.pi * b⁻¹ ^ 2)‖ < 1 := by
    rw [hγ]; exact norm_modQBar_sq_lt_one hbre hbim
  have hpi_b : 4 * Real.pi * b⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) (inv_ne_zero hb0)
  let C : ℂ :=
    (4 * exp (Real.pi * (b⁻¹ - b) * (μ₁ + μ₂)) *
      hyperbolicGamma (-2 * I * μ₁) b b⁻¹ * hyperbolicGamma (-2 * I * μ₂) b b⁻¹)⁻¹
  have hae_eq : ∀ᵐ t : ℝ,
      modV b μ₁ x (2 * (t : ℂ)) * modS b (2 * (t : ℂ)) * modV b μ₂ (2 * (t : ℂ)) z =
        C * hyperbolicAskeyWilsonIntegrand b b⁻¹ a t := by
    filter_upwards
      [ae_faddeevDilogDen_affine_ne_zero hbre hbim (s := -1) (by norm_num) (x / 2 + μ₁ - modEta b),
       ae_faddeevDilogDen_affine_ne_zero hbre hbim (s := 1) one_ne_zero (-(x / 2) - μ₁ + modEta b),
       ae_faddeevDilogDen_affine_ne_zero hbre hbim (s := 1) one_ne_zero (x / 2 + μ₁ - modEta b),
       ae_faddeevDilogDen_affine_ne_zero hbre hbim (s := -1) (by norm_num)
        (-(x / 2) - μ₁ + modEta b),
       ae_faddeevDilogDen_affine_ne_zero hbre hbim (s := 1) one_ne_zero (-(z / 2) + μ₂ - modEta b),
       ae_faddeevDilogDen_affine_ne_zero hbre hbim (s := -1) (by norm_num) (z / 2 - μ₂ + modEta b),
       ae_faddeevDilogDen_affine_ne_zero hbre hbim (s := 1) one_ne_zero (z / 2 + μ₂ - modEta b),
       ae_faddeevDilogDen_affine_ne_zero hbre hbim (s := -1) (by norm_num)
        (-(z / 2) - μ₂ + modEta b),
       ae_exp_two_pi_bInv_ne_one hbre,
       ae_qPochhammerInf_exp_linear_ne_zero (c := -(4 * Real.pi * b⁻¹)) (β := 0)
        (neg_ne_zero.mpr hpi_b) hq,
       ae_qPochhammerInf_exp_linear_ne_zero (c := 4 * Real.pi * b⁻¹)
        (β := -2 * I * Real.pi * b⁻¹ ^ 2) hpi_b hq]
      with t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    have hv1 := modV_eq_hyperbolicGamma hbre hbim μ₁ x (2 * (t : ℂ))
      (by convert h1 using 2; ring) (by convert h2 using 2; ring)
      (by convert h3 using 2; ring) (by convert h4 using 2; ring)
    have hv2 := modV_eq_hyperbolicGamma hbre hbim μ₂ (2 * (t : ℂ)) z
      (by convert h5 using 2; ring) (by convert h6 using 2; ring)
      (by convert h7 using 2; ring) (by convert h8 using 2; ring)
    have hs := modS_eq_inv_two_mul_hyperbolicGammaPM hbre hbim (2 * (t : ℂ)) h9
      (by rw [← hγ]; convert h10 using 2; ring)
      (by rw [← hγ, ← exp_add]; convert h11 using 2; ring)
    rw [hv1, hv2, hs, hyperbolicAskeyWilsonIntegrand_apply, Fin.prod_univ_four,
      mul_inv_cancel₀ hb0, Complex.one_cpow, mul_one]
    dsimp only [a, C]
    rw [show I * (2 * (t : ℂ)) = 2 * (I * (t : ℂ)) by ring,
      show -I * μ₁ + I * (x - 2 * (t : ℂ)) / 2 = (-I * μ₁ + I * x / 2) - I * (t : ℂ) by ring,
      show -I * μ₁ - I * (x - 2 * (t : ℂ)) / 2 = (-I * μ₁ - I * x / 2) + I * (t : ℂ) by ring,
      show -I * μ₁ + I * (x + 2 * (t : ℂ)) / 2 = (-I * μ₁ + I * x / 2) + I * (t : ℂ) by ring,
      show -I * μ₁ - I * (x + 2 * (t : ℂ)) / 2 = (-I * μ₁ - I * x / 2) - I * (t : ℂ) by ring,
      show -I * μ₂ + I * (2 * (t : ℂ) - z) / 2 = (-I * μ₂ - I * z / 2) + I * (t : ℂ) by ring,
      show -I * μ₂ - I * (2 * (t : ℂ) - z) / 2 = (-I * μ₂ + I * z / 2) - I * (t : ℂ) by ring,
      show -I * μ₂ + I * (2 * (t : ℂ) + z) / 2 = (-I * μ₂ + I * z / 2) + I * (t : ℂ) by ring,
      show -I * μ₂ - I * (2 * (t : ℂ) + z) / 2 = (-I * μ₂ - I * z / 2) - I * (t : ℂ) by ring,
      show Real.pi * (b⁻¹ - b) * (μ₁ + μ₂) =
        Real.pi * (b⁻¹ - b) * μ₁ + Real.pi * (b⁻¹ - b) * μ₂ by ring, exp_add]
    simp only [mul_inv, div_eq_mul_inv]; ring
  have hcomp :
      (∫ y : ℝ, modV b μ₁ x y * modS b y * modV b μ₂ y z) =
        2 * ∫ t : ℝ, modV b μ₁ x (2 * (t : ℂ)) * modS b (2 * (t : ℂ)) *
          modV b μ₂ (2 * (t : ℂ)) z := by
    have hscale := MeasureTheory.Measure.integral_comp_mul_left
      (fun y : ℝ => modV b μ₁ x (y : ℂ) * modS b (y : ℂ) * modV b μ₂ (y : ℂ) z) (2 : ℝ)
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hscale
    rw [hscale, abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2), real_smul]; push_cast; ring
  rw [hcomp, MeasureTheory.integral_congr_ae hae_eq, MeasureTheory.integral_const_mul, hbeta,
    hyperbolicAskeyWilsonRHS_def, hsum_a,
    modV_eq_hyperbolicGamma hbre hbim (μ₁ + μ₂) x z hd_rm hd_mp hd_rp hd_mm]
  have hprod_rhs :
      (∏ j : Fin 4, ∏ k ∈ Finset.Ioi j, hyperbolicGamma (a j + a k) b b⁻¹) =
        hyperbolicGamma (-2 * I * μ₁) b b⁻¹ * hyperbolicGamma (-2 * I * μ₂) b b⁻¹ *
          hyperbolicGamma (-I * (μ₁ + μ₂) + I * (x - z) / 2) b b⁻¹ *
          hyperbolicGamma (-I * (μ₁ + μ₂) - I * (x - z) / 2) b b⁻¹ *
          hyperbolicGamma (-I * (μ₁ + μ₂) + I * (x + z) / 2) b b⁻¹ *
          hyperbolicGamma (-I * (μ₁ + μ₂) - I * (x + z) / 2) b b⁻¹ := by
    simp only [Fin.prod_univ_four, Finset.Ioi_eq_Ioc]
    have hI0 : Finset.Ioc (0 : Fin 4) ⊤ = {1, 2, 3} := by decide
    have hI1 : Finset.Ioc (1 : Fin 4) ⊤ = {2, 3} := by decide
    have hI2 : Finset.Ioc (2 : Fin 4) ⊤ = {3} := by decide
    have hI3 : Finset.Ioc (3 : Fin 4) ⊤ = ∅ := by decide
    simp only [hI0, hI1, hI2, hI3, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, Finset.prod_singleton, Finset.prod_empty, mul_one]
    dsimp only [a]
    rw [show (-I * μ₁ + I * x / 2) + (-I * μ₁ - I * x / 2) = -2 * I * μ₁ by ring,
      show (-I * μ₂ + I * z / 2) + (-I * μ₂ - I * z / 2) = -2 * I * μ₂ by ring,
      show (-I * μ₁ + I * x / 2) + (-I * μ₂ + I * z / 2) =
        -I * (μ₁ + μ₂) + I * (x + z) / 2 by ring,
      show (-I * μ₁ + I * x / 2) + (-I * μ₂ - I * z / 2) =
        -I * (μ₁ + μ₂) + I * (x - z) / 2 by ring,
      show (-I * μ₁ - I * x / 2) + (-I * μ₂ + I * z / 2) =
        -I * (μ₁ + μ₂) - I * (x - z) / 2 by ring,
      show (-I * μ₁ - I * x / 2) + (-I * μ₂ - I * z / 2) =
        -I * (μ₁ + μ₂) - I * (x + z) / 2 by ring]
    ring
  rw [hprod_rhs]
  have hg1 := hyperbolicGamma_neg_two_I_mul_ne_zero hbre hbim hμ1_pos hμ1_lt hd_mu1
  have hg2 := hyperbolicGamma_neg_two_I_mul_ne_zero hbre hbim hμ2_pos hμ2_lt hd_mu2
  dsimp only [C]
  set G1 := hyperbolicGamma (-2 * I * μ₁) b b⁻¹
  set G2 := hyperbolicGamma (-2 * I * μ₂) b b⁻¹
  set Gs := hyperbolicGamma (-2 * I * (μ₁ + μ₂)) b b⁻¹
  set E := exp (Real.pi * (b⁻¹ - b) * (μ₁ + μ₂))
  simp only [mul_inv, div_eq_mul_inv]
  calc 2 * (((4 : ℂ)⁻¹ * E⁻¹ * G1⁻¹ * G2⁻¹) *
        (G1 * G2 * hyperbolicGamma (-I * (μ₁ + μ₂) + I * (x - z) / 2) b b⁻¹ *
          hyperbolicGamma (-I * (μ₁ + μ₂) - I * (x - z) / 2) b b⁻¹ *
          hyperbolicGamma (-I * (μ₁ + μ₂) + I * (x + z) / 2) b b⁻¹ *
          hyperbolicGamma (-I * (μ₁ + μ₂) - I * (x + z) / 2) b b⁻¹ * Gs⁻¹))
      = (G1 * G1⁻¹) * (G2 * G2⁻¹) *
        ((2 : ℂ)⁻¹ * E⁻¹ * Gs⁻¹ *
          hyperbolicGamma (-I * (μ₁ + μ₂) + I * (x - z) / 2) b b⁻¹ *
          hyperbolicGamma (-I * (μ₁ + μ₂) - I * (x - z) / 2) b b⁻¹ *
          hyperbolicGamma (-I * (μ₁ + μ₂) + I * (x + z) / 2) b b⁻¹ *
          hyperbolicGamma (-I * (μ₁ + μ₂) - I * (x + z) / 2) b b⁻¹) := by ring
    _ = _ := by
        rw [mul_inv_cancel₀ hg1, mul_inv_cancel₀ hg2, one_mul, one_mul]
        simp only [div_eq_mul_inv]

/-- Real-argument specialization of the Faddeev modular summation formula (`M-sum`, eq. 6.27):
for real $x, z \in \mathbb{R}$, the strip bounds simplify to $0 < \mathrm{Im}(\mu_1)$,
$0 < \mathrm{Im}(\mu_2)$, and $\mathrm{Im}(\mu_1 + \mu_2) < \mathrm{Im}(\eta)$. -/
theorem modV_summation_real {b μ₁ μ₂ : ℂ} (x z : ℝ)
    (hbre : 0 < b.re) (hbim : 0 < b.im)
    (hμ1 : 0 < μ₁.im) (hμ2 : 0 < μ₂.im)
    (hbal : (μ₁ + μ₂).im < (modEta b).im)
    (hd_mu1 : faddeevDilogDen b (modEta b - 2 * μ₁) ≠ 0)
    (hd_mu2 : faddeevDilogDen b (modEta b - 2 * μ₂) ≠ 0)
    (hd_sum : faddeevDilogDen b (modEta b - 2 * (μ₁ + μ₂)) ≠ 0)
    (hd_pp : faddeevDilogDen b (((x : ℂ) + z) / 2 - (μ₁ + μ₂) + modEta b) ≠ 0)
    (hd_pm : faddeevDilogDen b (((x : ℂ) - z) / 2 - (μ₁ + μ₂) + modEta b) ≠ 0)
    (hd_mp : faddeevDilogDen b (-(((x : ℂ) - z) / 2) - (μ₁ + μ₂) + modEta b) ≠ 0)
    (hd_mm : faddeevDilogDen b (-(((x : ℂ) + z) / 2) - (μ₁ + μ₂) + modEta b) ≠ 0)
    (hd_rp : faddeevDilogDen b (((x : ℂ) + z) / 2 + (μ₁ + μ₂) - modEta b) ≠ 0)
    (hd_rm : faddeevDilogDen b (((x : ℂ) - z) / 2 + (μ₁ + μ₂) - modEta b) ≠ 0) :
    (∫ y : ℝ, modV b μ₁ x y * modS b y * modV b μ₂ y z) =
      modV b (μ₁ + μ₂) x z :=
  modV_summation hbre hbim (by simpa using hμ1) (by simpa using hμ2) hbal
    hd_mu1 hd_mu2 hd_sum hd_pp hd_pm hd_mp hd_mm hd_rp hd_rm

end ModularSummation

/-! ### Unconditional Non-Vacuity Witness for `modV_summation` -/

section NonVacuity

private lemma one_add_I_inv : (1 + I : ℂ)⁻¹ = (1 - I) / 2 := by
  have hb : (1 + I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  rw [inv_eq_one_div, div_eq_div_iff hb two_ne_zero]; linear_combination I_sq

private lemma modEta_one_add_I : modEta (1 + I) = (-1 + 3 * I) / 4 := by
  rw [modEta_def, one_add_I_inv]; ring_nf; simp only [I_sq]; ring

private lemma faddeevDilogDen_one_add_I_ne_zero (r s : ℝ) (hr : r + (s - 2) / 4 < 0) :
    faddeevDilogDen (1 + I) ((r : ℂ) + (s : ℂ) * modEta (1 + I) / 2) ≠ 0 := by
  have hbre : (0 : ℝ) < (1 + I : ℂ).re := by simp
  have hbim : (0 : ℝ) < (1 + I : ℂ).im := by simp
  rw [faddeevDilogDen_def]
  refine qPochhammerInf_ne_zero_of_norm_lt_one (norm_modQBar_sq_lt_one hbre hbim) ?_
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have hre : (2 * Real.pi * ((r : ℂ) + (s : ℂ) * modEta (1 + I) / 2 - modEta (1 + I)) /
      (1 + I)).re = Real.pi * (r + (s - 2) / 4) := by
    rw [div_eq_mul_inv, one_add_I_inv, modEta_one_add_I]
    have hsplit : 2 * (Real.pi : ℂ) *
          ((r : ℂ) + (s : ℂ) * ((-1 + 3 * I) / 4) / 2 - (-1 + 3 * I) / 4) * ((1 - I) / 2) =
        ((Real.pi * (r + (s - 2) / 4) : ℝ) : ℂ) +
          ((Real.pi * (-r + (s - 2) / 2) : ℝ) : ℂ) * I := by
      push_cast; ring_nf; simp only [I_sq]; ring
    simp [hsplit]
  rw [hre]; exact mul_neg_of_pos_of_neg Real.pi_pos hr

private lemma faddeevDilogNum_one_add_I_ne_zero (r s : ℝ) (hr : 2 * r - (s + 2) < 0) :
    faddeevDilogNum (1 + I) ((r : ℂ) + (s : ℂ) * modEta (1 + I) / 2) ≠ 0 := by
  have hbre : (0 : ℝ) < (1 + I : ℂ).re := by simp
  have hbim : (0 : ℝ) < (1 + I : ℂ).im := by simp
  rw [faddeevDilogNum_def]
  refine qPochhammerInf_ne_zero_of_norm_lt_one (norm_modQ_sq_lt_one hbre hbim) ?_
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have hre : (2 * Real.pi * ((r : ℂ) + (s : ℂ) * modEta (1 + I) / 2 + modEta (1 + I)) *
      (1 + I)).re = Real.pi * (2 * r - (s + 2)) := by
    rw [modEta_one_add_I]
    have hsplit : 2 * (Real.pi : ℂ) *
          ((r : ℂ) + (s : ℂ) * ((-1 + 3 * I) / 4) / 2 + (-1 + 3 * I) / 4) * (1 + I) =
        ((Real.pi * (2 * r - (s + 2)) : ℝ) : ℂ) +
          ((Real.pi * (2 * r + (s + 2) / 2) : ℝ) : ℂ) * I := by
      push_cast; ring_nf; simp only [I_sq]; ring
    simp [hsplit]
  rw [hre]; exact mul_neg_of_pos_of_neg Real.pi_pos hr

private lemma faddeevDilog_one_add_I_ne_zero (r s : ℝ)
    (hd : r + (s - 2) / 4 < 0) (hn : 2 * r - (s + 2) < 0) :
    faddeevDilog (1 + I) ((r : ℂ) + (s : ℂ) * modEta (1 + I) / 2) ≠ 0 := by
  rw [faddeevDilog_def]
  exact div_ne_zero (faddeevDilogNum_one_add_I_ne_zero r s hn)
    (faddeevDilogDen_one_add_I_ne_zero r s hd)

/-- Unconditional joint non-vacuity witness for `modV_summation` (proved strictly under standard
Lean axioms): at $b = 1 + i$, $\mu_1 = \mu_2 = \eta / 4$, $x = 1/8$, $z = -1/8$, every hypothesis
of `modV_summation` holds simultaneously and the right-hand side $V_{\mu_1 + \mu_2}(x, z)$ is
nonzero. -/
theorem modV_summation_nonvacuous :
    let b : ℂ := 1 + I
    let μ₁ : ℂ := modEta b / 4
    let μ₂ : ℂ := modEta b / 4
    let x : ℂ := 1 / 8
    let z : ℂ := -1 / 8
    0 < b.re ∧ 0 < b.im ∧
      |x.im| / 2 < μ₁.im ∧ |z.im| / 2 < μ₂.im ∧
      (μ₁ + μ₂).im < (modEta b).im ∧
      faddeevDilogDen b (modEta b - 2 * μ₁) ≠ 0 ∧
      faddeevDilogDen b (modEta b - 2 * μ₂) ≠ 0 ∧
      faddeevDilogDen b (modEta b - 2 * (μ₁ + μ₂)) ≠ 0 ∧
      faddeevDilogDen b ((x + z) / 2 - (μ₁ + μ₂) + modEta b) ≠ 0 ∧
      faddeevDilogDen b ((x - z) / 2 - (μ₁ + μ₂) + modEta b) ≠ 0 ∧
      faddeevDilogDen b (-((x - z) / 2) - (μ₁ + μ₂) + modEta b) ≠ 0 ∧
      faddeevDilogDen b (-((x + z) / 2) - (μ₁ + μ₂) + modEta b) ≠ 0 ∧
      faddeevDilogDen b ((x + z) / 2 + (μ₁ + μ₂) - modEta b) ≠ 0 ∧
      faddeevDilogDen b ((x - z) / 2 + (μ₁ + μ₂) - modEta b) ≠ 0 ∧
      modV b (μ₁ + μ₂) x z ≠ 0 := by
  intro b μ₁ μ₂ x z
  have hbre : 0 < b.re := by simp [b]
  have hbim : 0 < b.im := by simp [b]
  have hη_im : (modEta b).im = 3 / 4 := by dsimp only [b]; rw [modEta_one_add_I]; norm_num
  have hμ1_im : μ₁.im = 3 / 16 := by dsimp only [μ₁]; rw [div_ofNat_im, hη_im]; norm_num
  have hx_im : x.im = 0 := by dsimp only [x]; norm_num
  have hz_im : z.im = 0 := by dsimp only [z]; norm_num
  have hd_mu1 : faddeevDilogDen b (modEta b - 2 * μ₁) ≠ 0 := by
    have h := faddeevDilogDen_one_add_I_ne_zero 0 1 (by norm_num)
    convert h using 2; dsimp only [b, μ₁]; push_cast; ring
  have hd_sum : faddeevDilogDen b (modEta b - 2 * (μ₁ + μ₂)) ≠ 0 := by
    rw [show modEta b - 2 * (μ₁ + μ₂) = 0 by dsimp only [μ₁, μ₂]; ring]
    exact faddeevDilogDen_zero_ne_zero hbre hbim
  have hd_pp : faddeevDilogDen b ((x + z) / 2 - (μ₁ + μ₂) + modEta b) ≠ 0 := by
    have h := faddeevDilogDen_one_add_I_ne_zero 0 1 (by norm_num)
    convert h using 2; dsimp only [b, μ₁, μ₂, x, z]; push_cast; ring
  have hd_pm : faddeevDilogDen b ((x - z) / 2 - (μ₁ + μ₂) + modEta b) ≠ 0 := by
    have h := faddeevDilogDen_one_add_I_ne_zero (1 / 8) 1 (by norm_num)
    convert h using 2; dsimp only [b, μ₁, μ₂, x, z]; push_cast; ring
  have hd_mp : faddeevDilogDen b (-((x - z) / 2) - (μ₁ + μ₂) + modEta b) ≠ 0 := by
    have h := faddeevDilogDen_one_add_I_ne_zero (-1 / 8) 1 (by norm_num)
    convert h using 2; dsimp only [b, μ₁, μ₂, x, z]; push_cast; ring
  have hd_rp : faddeevDilogDen b ((x + z) / 2 + (μ₁ + μ₂) - modEta b) ≠ 0 := by
    have h := faddeevDilogDen_one_add_I_ne_zero 0 (-1) (by norm_num)
    convert h using 2; dsimp only [b, μ₁, μ₂, x, z]; push_cast; ring
  have hd_rm : faddeevDilogDen b ((x - z) / 2 + (μ₁ + μ₂) - modEta b) ≠ 0 := by
    have h := faddeevDilogDen_one_add_I_ne_zero (1 / 8) (-1) (by norm_num)
    convert h using 2; dsimp only [b, μ₁, μ₂, x, z]; push_cast; ring
  have hphi_ne : modPhi b (μ₁ + μ₂) ≠ 0 := by
    rw [modPhi_def, show modEta b - 2 * (μ₁ + μ₂) = 0 by dsimp only [μ₁, μ₂]; ring]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero modGamma_ne_zero) (modPhiZeroSq_ne_zero b))
        (exp_ne_zero _))
      (faddeevDilog_zero_ne_zero hbre hbim)
  have hv_ne : modV b (μ₁ + μ₂) x z ≠ 0 := by
    rw [modV_def]
    have hf1 : faddeevDilog b ((x - z) / 2 - (μ₁ + μ₂) + modEta b) ≠ 0 := by
      have h := faddeevDilog_one_add_I_ne_zero (1 / 8) 1 (by norm_num) (by norm_num)
      convert h using 2; dsimp only [b, μ₁, μ₂, x, z]; push_cast; ring
    have hf2 : faddeevDilog b ((x - z) / 2 + (μ₁ + μ₂) - modEta b) ≠ 0 := by
      have h := faddeevDilog_one_add_I_ne_zero (1 / 8) (-1) (by norm_num) (by norm_num)
      convert h using 2; dsimp only [b, μ₁, μ₂, x, z]; push_cast; ring
    have hf3 : faddeevDilog b ((x + z) / 2 - (μ₁ + μ₂) + modEta b) ≠ 0 := by
      have h := faddeevDilog_one_add_I_ne_zero 0 1 (by norm_num) (by norm_num)
      convert h using 2; dsimp only [b, μ₁, μ₂, x, z]; push_cast; ring
    have hf4 : faddeevDilog b ((x + z) / 2 + (μ₁ + μ₂) - modEta b) ≠ 0 := by
      have h := faddeevDilog_one_add_I_ne_zero 0 (-1) (by norm_num) (by norm_num)
      convert h using 2; dsimp only [b, μ₁, μ₂, x, z]; push_cast; ring
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hphi_ne) (exp_ne_zero _))
      (div_ne_zero hf1 hf2)) (div_ne_zero hf3 hf4)
  refine ⟨hbre, hbim, ?_, ?_, ?_, hd_mu1, hd_mu1, hd_sum, hd_pp, hd_pm, hd_mp, ?_, hd_rp, hd_rm,
    hv_ne⟩
  · rw [hx_im, hμ1_im]; norm_num
  · rw [hz_im, hμ1_im]; norm_num
  · rw [add_im, hμ1_im, hη_im]; norm_num
  · convert hd_pp using 2; dsimp only [x, z]; ring

end NonVacuity

end Papers.arxiv_2508_12537
