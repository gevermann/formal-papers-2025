module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong, "A
   Unifying Integral Representation of the Gamma Function and Its Reciprocal", arXiv:2506.12112,
   https://arxiv.org/abs/2506.12112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12112.Basic
public import Papers.arxiv_2506_12112.Contour
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2506_12112.GaussianMoments
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Formal Counterexamples to Source Discrepancies

This module constructs self-contained Lean 4 counterexamples, each satisfying all standing
hypotheses of the paper ($\sigma > 0$, $T > 0$, and $\mathrm{Re}(y) > 0$ or
$\mathrm{Re}(y) \le 0$ as applicable), for the mathematical discrepancies in `RecipGamma.tex`
(`arXiv:2506.12112`).

## Main declarations

* `Papers.arxiv_2506_12112.erratum_gamma_mul_sin_at_neg_nat`,
  `Papers.arxiv_2506_12112.erratum_gamma_mul_sin_at_zero`: poles of $\Gamma$ at
  $z = -m$ ($m \in \mathbb{N}$, including $z = 0$) and nonvanishing of $G_\sigma(1 - (-m))$.
* `Papers.arxiv_2506_12112.erratum_Gtilde_cos_gamma_at_odd_pos`: poles of
  $\Gamma((1 - y) / 2)$ at odd positive integers $y = 2k + 1$ ($k \in \mathbb{N}$) and
  nonvanishing of $\tilde{G}_\sigma(2k + 1)$.
* `Papers.arxiv_2506_12112.erratum_gaussian_moment_half_exponent`: refutation at $y = 2$ of the
  Gaussian-moment scaling display retaining $e^{w^2 / 2}$ alongside $2^{(1 - y) / 2}$.
* `Papers.arxiv_2506_12112.pieceBC_eq_polar_integral`,
  `Papers.arxiv_2506_12112.erratum_pieceBC_polar_missing_two`,
  `Papers.arxiv_2506_12112.erratum_arc_estimate_BC`: exact polar form of `pieceBC`,
  counterexample to the polar integrand omitting the factor $2$ in
  $\mathrm{Im}(w^2) = 2 R^2 \cos\theta \sin\theta$, and counterexample at $\sigma = T = 1/10$,
  $y = 4i$ to the $|e^{-i \theta y}| \le 1$ arc norm bound.
* `Papers.arxiv_2506_12112.erratum_pieceCD_upper_limit`,
  `Papers.arxiv_2506_12112.erratum_pieceDE_half_factor`: counterexamples at $\sigma = T = 1$,
  $y = 0$ to the upper limit $R$ (instead of $R^2$) in $I_{CD}$ after $v = r^2$ and to the
  extra $1/2$ factor inside the un-substituted $r$-integral for $I_{DE}$.

## Source correspondence

* `RecipGamma.tex`:
  - Abstract and `\label{eq:gamma2II(1-z)}` in `\label{Theorem:NewRecipGammaIntegralExp}`:
    `erratum_gamma_mul_sin_at_neg_nat`, `erratum_gamma_mul_sin_at_zero`.
  - Restated $\tilde{G}(y)$ formula in Section 2: `erratum_Gtilde_cos_gamma_at_odd_pos`.
  - Line 183 Gaussian-moment scaling equality: `erratum_gaussian_moment_half_exponent`.
  - Lines 311--312 arc integral and norm estimate for $I_{BC}$: `pieceBC_eq_polar_integral`,
    `erratum_pieceBC_polar_missing_two`, `erratum_arc_estimate_BC`.
  - Lines 324--325 ($I_{CD}$) and Line 333 ($I_{DE}$): `erratum_pieceCD_upper_limit`,
    `erratum_pieceDE_half_factor`.

## Formalization Notes

* `\label{eq:gamma2II(1-z)}` (and the Abstract) states $\Gamma(z)\sin(\pi z) = G(1 - z)$ for all
  $z \in \mathbb{C}$, and the restated $\tilde{G}(y)$ equation asserts
  $\tilde{G}(y) = \cos(\frac{\pi}{2}y)\Gamma(\frac{1 - y}{2})$ for all $y \in \mathbb{C}$. At
  $z = -m$ ($m \in \mathbb{N}$), respectively $y = 2k + 1$ ($k \in \mathbb{N}$), $\Gamma$ has a
  simple pole while the trigonometric factor vanishes, whereas $G_\sigma(1 + m) = \pi / m! \ne 0$
  and $\tilde{G}_\sigma(2k + 1) = \pi / k! \ne 0$; both identities hold away from those poles and
  extend across them only in the removable-singularity limit.
* Line 183 writes
  $\frac{\Gamma(y)}{\pi}\int_{-\infty}^{+\infty}\frac{e^{w^2/2}}{w^y}\,\mathrm{d}t =
  \frac{\Gamma(y)}{\pi} 2^{\frac{1-y}{2}} \int_{-\infty}^{+\infty}
  \frac{e^{w^2/2}}{w^y}\,\mathrm{d}t$, keeping $e^{w^2 / 2}$ instead of scaling to $e^{w^2}$.
* Line 311 writes $R^2 \cos(2\theta) + i(R^2 \cos\theta \sin\theta)$ for $(R e^{i\theta})^2$
  instead of $R^2 \cos(2\theta) + i(2 R^2 \cos\theta \sin\theta)$, and line 312 bounds
  $|I_{BC}(y)|$ by $|R^{1 - y}| |\int_\Theta^{\pi/2} e^{R^2 \cos(2\theta)}\,\mathrm{d}\theta|$
  as if $|e^{-i\theta y}| \le 1$ for arbitrary $y \in \mathbb{C}$ (omitting
  $e^{\theta\,\mathrm{Im}(y)}$ when $\mathrm{Im}(y) \ne 0$).
* Lines 324--325 retain upper limit $R$ instead of $R^2 = \sigma^2 + T^2$ after substituting
  $v = r^2$ in $I_{CD}$, and line 333 inserts a factor of $1/2$ inside the $r$-integral
  $\int_0^R r^{-y} e^{-r^2}\,\tfrac{1}{2}\,\mathrm{d}r$ for $I_{DE}$ prior to substituting
  $v = r^2$.
-/

public section

namespace Papers.arxiv_2506_12112

open Complex Filter MeasureTheory Set
open scoped Real Nat

/-! ### Discrepancy 1: Pointwise reflection identities at Gamma poles -/

/-- For every $\sigma > 0$ and $m \in \mathbb{N}$, $\Gamma$ has a pole (is not continuous) at
$-m$, while $G_\sigma(1 - (-m)) = \pi / m! \ne 0$, so the literal pointwise identity
$\Gamma(z)\sin(\pi z) = G_\sigma(1 - z)$ fails at $z = -m$. -/
theorem erratum_gamma_mul_sin_at_neg_nat {σ : ℝ} (hσ : 0 < σ) (m : ℕ) :
    ¬ ContinuousAt Complex.Gamma (-(m : ℂ)) ∧
      G σ (1 - (-(m : ℂ))) = (Real.pi : ℂ) / (m ! : ℂ) ∧
      G σ (1 - (-(m : ℂ))) ≠ 0 ∧
      Complex.Gamma (-(m : ℂ)) * Complex.sin ((Real.pi : ℂ) * (-(m : ℂ))) ≠
        G σ (1 - (-(m : ℂ))) := by
  have hnotcont : ¬ ContinuousAt Complex.Gamma (-(m : ℂ)) :=
    Complex.not_continuousAt_Gamma_neg_nat m
  have hre : (1 / 2 : ℝ) < (1 - (-(m : ℂ))).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hinv := inv_Gamma_eq_G_div_pi_of_half_lt_re hσ hre
  have hsub : 1 - (-(m : ℂ)) = (m : ℂ) + 1 := by ring
  have hGamma : Complex.Gamma (1 - (-(m : ℂ))) = (m ! : ℂ) := by
    rw [hsub, Complex.Gamma_nat_eq_factorial m]
  have hfac_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hG : G σ (1 - (-(m : ℂ))) = (Real.pi : ℂ) / (m ! : ℂ) := by
    rw [hGamma] at hinv
    exact ((div_eq_iff hpi_ne).mp hinv.symm).trans (by ring)
  have hG_ne : G σ (1 - (-(m : ℂ))) ≠ 0 := by
    rw [hG]
    exact div_ne_zero hpi_ne hfac_ne
  have hlhs : Complex.Gamma (-(m : ℂ)) * Complex.sin ((Real.pi : ℂ) * (-(m : ℂ))) = 0 := by
    rw [Complex.Gamma_neg_nat_eq_zero m, zero_mul]
  exact ⟨hnotcont, hG, hG_ne, by rw [hlhs]; exact hG_ne.symm⟩

/-- For every $\sigma > 0$, $\Gamma$ has a pole at $0$ while $G_\sigma(1 - 0) = \pi \ne 0$, so
the literal pointwise equality $\Gamma(0)\sin(\pi \cdot 0) = G_\sigma(1 - 0)$ fails. -/
theorem erratum_gamma_mul_sin_at_zero {σ : ℝ} (hσ : 0 < σ) :
    ¬ ContinuousAt Complex.Gamma 0 ∧
      G σ (1 - 0) = (Real.pi : ℂ) ∧
      G σ (1 - 0) ≠ 0 ∧
      Complex.Gamma 0 * Complex.sin ((Real.pi : ℂ) * 0) ≠ G σ (1 - 0) := by
  simpa using erratum_gamma_mul_sin_at_neg_nat hσ 0

/-- For every $\sigma > 0$ and $k \in \mathbb{N}$, at $y = 2k + 1$ the Gamma factor
$\Gamma((1 - y) / 2) = \Gamma(-k)$ has a pole, while $\tilde{G}_\sigma(2k + 1) = \pi / k! \ne 0$,
so $\cos(\frac{\pi}{2}y)\Gamma(\frac{1 - y}{2}) \ne \tilde{G}_\sigma(y)$. -/
theorem erratum_Gtilde_cos_gamma_at_odd_pos {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ¬ ContinuousAt Complex.Gamma ((1 - ((2 * k + 1 : ℕ) : ℂ)) / 2) ∧
      Gtilde σ ((2 * k + 1 : ℕ) : ℂ) = (Real.pi : ℂ) / (k ! : ℂ) ∧
      Gtilde σ ((2 * k + 1 : ℕ) : ℂ) ≠ 0 ∧
      Complex.cos ((Real.pi : ℂ) / 2 * ((2 * k + 1 : ℕ) : ℂ)) *
          Complex.Gamma ((1 - ((2 * k + 1 : ℕ) : ℂ)) / 2) ≠
        Gtilde σ ((2 * k + 1 : ℕ) : ℂ) := by
  let y : ℂ := ((2 * k + 1 : ℕ) : ℂ)
  have harg : (1 - y) / 2 = -(k : ℂ) := by
    dsimp only [y]
    push_cast
    ring
  have hnotcont : ¬ ContinuousAt Complex.Gamma ((1 - y) / 2) := by
    rw [harg]
    exact Complex.not_continuousAt_Gamma_neg_nat k
  have hy_re : 0 < y.re := by
    dsimp only [y]
    simp only [Complex.natCast_re]
    positivity
  have hGt := Gtilde_eq_pi_div_Gamma_of_re_pos hσ hy_re
  have hplus : (y + 1) / 2 = (k : ℂ) + 1 := by
    dsimp only [y]
    push_cast
    ring
  have hGamma : Complex.Gamma ((y + 1) / 2) = (k ! : ℂ) := by
    rw [hplus, Complex.Gamma_nat_eq_factorial k]
  have hfac_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hG : Gtilde σ y = (Real.pi : ℂ) / (k ! : ℂ) := by
    rw [hGamma] at hGt
    exact ((div_eq_iff hpi_ne).mp hGt).trans (by ring)
  have hG_ne : Gtilde σ y ≠ 0 := by
    rw [hG]
    exact div_ne_zero hpi_ne hfac_ne
  have hlhs :
      Complex.cos ((Real.pi : ℂ) / 2 * y) * Complex.Gamma ((1 - y) / 2) = 0 := by
    rw [harg, Complex.Gamma_neg_nat_eq_zero k, mul_zero]
  exact ⟨hnotcont, hG, hG_ne, by rw [hlhs]; exact hG_ne.symm⟩

/-! ### Discrepancy 2: Unrescaled half-variance Gaussian-moment integral -/

/-- For every $\sigma > 0$, at $y = 2$ (satisfying $\mathrm{Re}(y) > 0$), the Gaussian-moment
contour integral $\int_{-\infty}^{\infty} (\sigma + i t)^{-2} e^{(\sigma + i t)^2 / 2}\,\mathrm{d}t$
is nonzero, whereas $2^{(1 - 2) / 2} = 2^{-1/2} \ne 1$, refuting the scaling equality that keeps
$e^{w^2 / 2}$ alongside $2^{(1 - y)/2}$. -/
theorem erratum_gaussian_moment_half_exponent {σ : ℝ} (hσ : 0 < σ) :
    let Ihalf :=
      ∫ t : ℝ,
        ((σ : ℂ) + t * Complex.I) ^ (-(2 : ℂ)) *
          Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2)
    (Complex.Gamma 2 / (Real.pi : ℂ)) * Ihalf ≠
      (Complex.Gamma 2 / (Real.pi : ℂ)) * (2 : ℂ) ^ ((1 - (2 : ℂ)) / 2) * Ihalf := by
  intro Ihalf
  have hy : (0 : ℝ) < (2 : ℂ).re := by norm_num
  have h1 := stdGaussian_abs_moment_eq_contour hσ hy
  have h2 := stdGaussian_abs_moment_eq_gamma hy
  have hEq :
      (Complex.Gamma 2 / (Real.pi : ℂ)) * Ihalf =
        (2 : ℂ) ^ (((2 : ℂ) - 1) / 2) / (Real.sqrt Real.pi : ℂ) * Complex.Gamma ((2 : ℂ) / 2) :=
    h1.symm.trans h2
  have hGamma1 : Complex.Gamma ((2 : ℂ) / 2) = 1 := by
    rw [div_self (by norm_num : (2 : ℂ) ≠ 0), Complex.Gamma_one]
  have hpow_ne : (2 : ℂ) ^ (((2 : ℂ) - 1) / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
    exact Complex.exp_ne_zero _
  have hsqrtpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hlhs_ne : (Complex.Gamma 2 / (Real.pi : ℂ)) * Ihalf ≠ 0 := by
    rw [hEq, hGamma1, mul_one]
    exact div_ne_zero hpow_ne hsqrtpi_ne
  have hscale_ne : (2 : ℂ) ^ ((1 - (2 : ℂ)) / 2) ≠ 1 := by
    intro h
    have hsq :
        (2 : ℂ) ^ ((1 - (2 : ℂ)) / 2) * (2 : ℂ) ^ ((1 - (2 : ℂ)) / 2) = (1 : ℂ) * 1 := by
      rw [h]
    rw [← Complex.cpow_add _ _ (by norm_num)] at hsq
    have hexp : (1 - (2 : ℂ)) / 2 + (1 - (2 : ℂ)) / 2 = (-1 : ℂ) := by ring
    rw [hexp, Complex.cpow_neg_one, mul_one] at hsq
    norm_num at hsq
  intro heq
  have heq' :
      1 * ((Complex.Gamma 2 / (Real.pi : ℂ)) * Ihalf) =
        (2 : ℂ) ^ ((1 - (2 : ℂ)) / 2) * ((Complex.Gamma 2 / (Real.pi : ℂ)) * Ihalf) := by
    calc
      1 * ((Complex.Gamma 2 / (Real.pi : ℂ)) * Ihalf)
          = (Complex.Gamma 2 / (Real.pi : ℂ)) * Ihalf := one_mul _
      _ = (Complex.Gamma 2 / (Real.pi : ℂ)) * (2 : ℂ) ^ ((1 - (2 : ℂ)) / 2) * Ihalf := heq
      _ = (2 : ℂ) ^ ((1 - (2 : ℂ)) / 2) * ((Complex.Gamma 2 / (Real.pi : ℂ)) * Ihalf) := by ring
  exact hscale_ne (mul_right_cancel₀ hlhs_ne heq').symm

/-! ### Discrepancy 3: Polar expansion and norm bound on the circular arc $BC$ -/

private lemma arccos_tenth_div_sqrt_eq :
    Real.arccos ((1 / 10 : ℝ) / Real.sqrt ((1 / 10 : ℝ) ^ 2 + (1 / 10 : ℝ) ^ 2)) =
      Real.pi / 4 := by
  have hsq : (1 / 10 : ℝ) ^ 2 + (1 / 10 : ℝ) ^ 2 = 2 * (1 / 10 : ℝ) ^ 2 := by ring
  have hrt :
      Real.sqrt ((1 / 10 : ℝ) ^ 2 + (1 / 10 : ℝ) ^ 2) = Real.sqrt 2 * (1 / 10 : ℝ) := by
    rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hdiv :
      (1 / 10 : ℝ) / Real.sqrt ((1 / 10 : ℝ) ^ 2 + (1 / 10 : ℝ) ^ 2) = Real.cos (Real.pi / 4) := by
    rw [hrt, Real.cos_pi_div_four]
    have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hrt2]
    rw [Real.sq_sqrt (by norm_num)]
  rw [hdiv, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

private lemma circleMap_cpow_neg {R θ : ℝ} (hR : 0 < R) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi)
    (y : ℂ) :
    circleMap 0 R θ ^ (-y) = (R : ℂ) ^ (-y) * Complex.exp (-Complex.I * θ * y) := by
  have hcm_ne : circleMap 0 R θ ≠ 0 := circleMap_ne_center hR.ne'
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hlog :
      Complex.log (circleMap 0 R θ) = Complex.log (R : ℂ) + (θ : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.log_re, norm_circleMap_zero, abs_of_pos hR, Complex.add_re, Complex.log_re,
        Complex.norm_real, Real.norm_of_nonneg hR.le]
      simp
    · have harg : (circleMap 0 R θ).arg = θ := by
        rw [circleMap_zero, Complex.exp_mul_I]
        exact Complex.arg_mul_cos_add_sin_mul_I hR hθ
      rw [Complex.log_im, harg, Complex.add_im, Complex.log_im,
        Complex.arg_ofReal_of_nonneg hR.le]
      simp
  rw [Complex.cpow_def_of_ne_zero hcm_ne, Complex.cpow_def_of_ne_zero hR_ne, hlog, add_mul,
    Complex.exp_add]
  congr 2
  ring

private lemma circleMap_sq_eq (R θ : ℝ) :
    circleMap 0 R θ ^ 2 =
      ((R ^ 2 * Real.cos (2 * θ) : ℝ) : ℂ) +
        Complex.I * ((2 * R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ) := by
  have hunit :
      ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ 2 =
        ((Real.cos (2 * θ) : ℝ) : ℂ) + Complex.I * ((2 * Real.cos θ * Real.sin θ : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero, mul_one, Real.cos_two_mul']
      ring
    · simp only [sq, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, mul_one, one_mul]
      ring
  rw [circleMap_zero, Complex.exp_mul_I, mul_pow, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    hunit]
  push_cast
  ring

/-- Polar parameterization of `pieceBC` for $\sigma > 0$, $T > 0$, and any $y \in \mathbb{C}$,
carrying the exact factor $2 R^2 \cos\theta \sin\theta$ in the imaginary part of
$(R e^{i\theta})^2$. -/
theorem pieceBC_eq_polar_integral {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (y : ℂ) :
    let R : ℝ := Real.sqrt (σ ^ 2 + T ^ 2)
    let Θ : ℝ := Real.arccos (σ / R)
    pieceBC σ T y =
      ∫ θ in Θ..(Real.pi / 2),
        (R : ℂ) ^ (-y) * Complex.exp (-Complex.I * θ * y) *
          Complex.exp
            (((R ^ 2 * Real.cos (2 * θ) : ℝ) : ℂ) +
              Complex.I * ((2 * R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ)) *
          (Complex.I * (R : ℂ) * Complex.exp (Complex.I * θ)) := by
  intro R Θ
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hΘ_nonneg : 0 ≤ Θ := Real.arccos_nonneg _
  have hΘ_lt : Θ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (div_pos hσ hR_pos)
  rw [pieceBC_def]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le hΘ_lt.le] at hθ
  have hθ_Ioc : θ ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos, hΘ_nonneg, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
  rw [circleMap_cpow_neg hR_pos hθ_Ioc y, circleMap_sq_eq R θ, circleMap_zero]
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (Complex.I * (θ : ℂ)) := by
    ring_nf
  rw [hexp]
  ring

/-- Counterexample showing that omitting the factor of $2$ in
$i(2 R^2 \cos\theta \sin\theta)$ yields an integral strictly different from `pieceBC` at
$\sigma = T = 1/10$ and $y = 0$. -/
theorem erratum_pieceBC_polar_missing_two :
    let σ : ℝ := 1 / 10
    let T : ℝ := 1 / 10
    let R : ℝ := Real.sqrt (σ ^ 2 + T ^ 2)
    let Θ : ℝ := Real.arccos (σ / R)
    pieceBC σ T 0 ≠
      ∫ θ in Θ..(Real.pi / 2),
        (R : ℂ) ^ (-(0 : ℂ)) * Complex.exp (-Complex.I * θ * (0 : ℂ)) *
          Complex.exp
            (((R ^ 2 * Real.cos (2 * θ) : ℝ) : ℂ) +
              Complex.I * ((R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ)) *
          (Complex.I * (R : ℂ) * Complex.exp (Complex.I * θ)) := by
  intro σ T R Θ
  have hσ : 0 < σ := by norm_num [σ]
  have hT : 0 < T := by norm_num [T]
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 1 / 50 := by
    dsimp only [R, σ, T]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hΘ_eq : Θ = Real.pi / 4 := arccos_tenth_div_sqrt_eq
  let f₁ : ℝ → ℂ := fun θ ↦
    (R : ℂ) ^ (-(0 : ℂ)) * Complex.exp (-Complex.I * θ * (0 : ℂ)) *
      Complex.exp
        (((R ^ 2 * Real.cos (2 * θ) : ℝ) : ℂ) +
          Complex.I * ((2 * R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ)) *
      (Complex.I * (R : ℂ) * Complex.exp (Complex.I * θ))
  let f₂ : ℝ → ℂ := fun θ ↦
    (R : ℂ) ^ (-(0 : ℂ)) * Complex.exp (-Complex.I * θ * (0 : ℂ)) *
      Complex.exp
        (((R ^ 2 * Real.cos (2 * θ) : ℝ) : ℂ) +
          Complex.I * ((R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ)) *
      (Complex.I * (R : ℂ) * Complex.exp (Complex.I * θ))
  have hf₁_eq : ∀ θ : ℝ,
      f₁ θ =
        ((R * Real.exp (R ^ 2 * Real.cos (2 * θ)) : ℝ) : ℂ) *
          (Complex.I * Complex.exp (((θ + 2 * R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ) *
            Complex.I)) := by
    intro θ
    dsimp only [f₁]
    rw [neg_zero, Complex.cpow_zero, mul_zero, Complex.exp_zero, one_mul, one_mul,
      Complex.exp_add, ← Complex.ofReal_exp]
    have h1 :
        Complex.exp (Complex.I * ((2 * R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (θ : ℂ)) =
          Complex.exp (((θ + 2 * R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      ((Real.exp (R ^ 2 * Real.cos (2 * θ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((2 * R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ)) *
            (Complex.I * (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
          = ((R : ℂ) * (Real.exp (R ^ 2 * Real.cos (2 * θ)) : ℂ)) *
              (Complex.I * (Complex.exp (Complex.I *
                  ((2 * R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (θ : ℂ)))) := by ring
      _ = ((R * Real.exp (R ^ 2 * Real.cos (2 * θ)) : ℝ) : ℂ) *
            (Complex.I * Complex.exp (((θ + 2 * R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ) *
              Complex.I)) := by rw [h1, Complex.ofReal_mul]
  have hf₂_eq : ∀ θ : ℝ,
      f₂ θ =
        ((R * Real.exp (R ^ 2 * Real.cos (2 * θ)) : ℝ) : ℂ) *
          (Complex.I * Complex.exp (((θ + R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ) *
            Complex.I)) := by
    intro θ
    dsimp only [f₂]
    rw [neg_zero, Complex.cpow_zero, mul_zero, Complex.exp_zero, one_mul, one_mul,
      Complex.exp_add, ← Complex.ofReal_exp]
    have h1 :
        Complex.exp (Complex.I * ((R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (θ : ℂ)) =
          Complex.exp (((θ + R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      ((Real.exp (R ^ 2 * Real.cos (2 * θ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ)) *
            (Complex.I * (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
          = ((R : ℂ) * (Real.exp (R ^ 2 * Real.cos (2 * θ)) : ℂ)) *
              (Complex.I * (Complex.exp (Complex.I * ((R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (θ : ℂ)))) := by ring
      _ = ((R * Real.exp (R ^ 2 * Real.cos (2 * θ)) : ℝ) : ℂ) *
            (Complex.I * Complex.exp (((θ + R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ) *
              Complex.I)) := by rw [h1, Complex.ofReal_mul]
  have him_form : ∀ (c α : ℝ),
      (((c : ℝ) : ℂ) * (Complex.I * Complex.exp ((α : ℂ) * Complex.I))).im =
        c * Real.cos α := by
    intro c α
    rw [Complex.exp_mul_I]
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    ring
  have hf₁_im : ∀ θ : ℝ,
      (f₁ θ).im =
        R * Real.exp (R ^ 2 * Real.cos (2 * θ)) *
          Real.cos (θ + 2 * R ^ 2 * Real.cos θ * Real.sin θ) := fun θ ↦ by
    rw [hf₁_eq θ, him_form]
  have hf₂_im : ∀ θ : ℝ,
      (f₂ θ).im =
        R * Real.exp (R ^ 2 * Real.cos (2 * θ)) *
          Real.cos (θ + R ^ 2 * Real.cos θ * Real.sin θ) := fun θ ↦ by
    rw [hf₂_eq θ, him_form]
  have hf₁_cont : Continuous f₁ := by
    have hfun :
        f₁ = fun θ ↦
          ((R * Real.exp (R ^ 2 * Real.cos (2 * θ)) : ℝ) : ℂ) *
            (Complex.I * Complex.exp (((θ + 2 * R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ) *
              Complex.I)) := funext hf₁_eq
    rw [hfun]
    fun_prop
  have hf₂_cont : Continuous f₂ := by
    have hfun :
        f₂ = fun θ ↦
          ((R * Real.exp (R ^ 2 * Real.cos (2 * θ)) : ℝ) : ℂ) *
            (Complex.I * Complex.exp (((θ + R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ) *
              Complex.I)) := funext hf₂_eq
    rw [hfun]
    fun_prop
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hle : ∀ θ ∈ Set.Ioc (Real.pi / 4) (Real.pi / 2), (f₁ θ).im ≤ (f₂ θ).im := by
    intro θ hθ
    rw [hf₁_im, hf₂_im]
    have hθ_nonneg : 0 ≤ θ := by linarith [Real.pi_pos, hθ.1]
    have hθ_le : θ ≤ Real.pi / 2 := hθ.2
    have hcos_nonneg : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_le⟩
    have hsin_nonneg : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ_nonneg (by linarith [Real.pi_pos])
    have hcs_nonneg : 0 ≤ R ^ 2 * Real.cos θ * Real.sin θ :=
      mul_nonneg (mul_nonneg (sq_nonneg R) hcos_nonneg) hsin_nonneg
    have hcs1 : Real.cos θ * Real.sin θ ≤ 1 := by
      nlinarith [Real.cos_le_one θ, Real.sin_le_one θ, hcos_nonneg, hsin_nonneg]
    have hcs_le : R ^ 2 * Real.cos θ * Real.sin θ ≤ 1 / 50 := by
      rw [mul_assoc, hR_sq]
      nlinarith
    have hle_arg :
        θ + R ^ 2 * Real.cos θ * Real.sin θ ≤ θ + 2 * R ^ 2 * Real.cos θ * Real.sin θ := by
      linarith
    have hhi_arg : θ + 2 * R ^ 2 * Real.cos θ * Real.sin θ ≤ Real.pi := by linarith
    have hcos_le :
        Real.cos (θ + 2 * R ^ 2 * Real.cos θ * Real.sin θ) ≤
          Real.cos (θ + R ^ 2 * Real.cos θ * Real.sin θ) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hhi_arg hle_arg
    exact mul_le_mul_of_nonneg_left hcos_le (mul_nonneg hR_pos.le (Real.exp_pos _).le)
  have hlt : ∃ c ∈ Set.Icc (Real.pi / 4) (Real.pi / 2), (f₁ c).im < (f₂ c).im := by
    refine ⟨Real.pi / 4, ⟨le_rfl, by linarith [Real.pi_pos]⟩, ?_⟩
    rw [hf₁_im, hf₂_im]
    have hcs : R ^ 2 * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 / 100 := by
      rw [hR_sq, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hrt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      calc
        (1 / 50 : ℝ) * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)
            = (1 / 200 : ℝ) * (Real.sqrt 2 * Real.sqrt 2) := by ring
        _ = (1 / 200 : ℝ) * 2 := by rw [hrt]
        _ = 1 / 100 := by norm_num
    have hcs2 : 2 * R ^ 2 * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 / 50 := by
      have hmul :
          2 * R ^ 2 * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) =
            2 * (R ^ 2 * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4)) := by ring
      rw [hmul, hcs]
      norm_num
    have hlt_arg :
        Real.pi / 4 + R ^ 2 * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) <
          Real.pi / 4 + 2 * R ^ 2 * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) := by
      rw [hcs, hcs2]
      norm_num
    have hhi_arg :
        Real.pi / 4 + 2 * R ^ 2 * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) ≤ Real.pi := by
      rw [hcs2]
      linarith
    have hcos_lt :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos, hcs]) hhi_arg hlt_arg
    exact mul_lt_mul_of_pos_left hcos_lt (mul_pos hR_pos (Real.exp_pos _))
  have him_lt :
      ∫ θ in (Real.pi / 4)..(Real.pi / 2), (f₁ θ).im <
        ∫ θ in (Real.pi / 4)..(Real.pi / 2), (f₂ θ).im :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by linarith [Real.pi_pos]) (Complex.continuous_im.comp hf₁_cont).continuousOn
      (Complex.continuous_im.comp hf₂_cont).continuousOn hle hlt
  have him1 :
      (∫ θ in (Real.pi / 4)..(Real.pi / 2), f₁ θ).im =
        ∫ θ in (Real.pi / 4)..(Real.pi / 2), (f₁ θ).im := by
    exact (intervalIntegral.intervalIntegral_im (f := f₁)
      (hf₁_cont.intervalIntegrable _ _)).symm
  have him2 :
      (∫ θ in (Real.pi / 4)..(Real.pi / 2), f₂ θ).im =
        ∫ θ in (Real.pi / 4)..(Real.pi / 2), (f₂ θ).im := by
    exact (intervalIntegral.intervalIntegral_im (f := f₂)
      (hf₂_cont.intervalIntegrable _ _)).symm
  intro heq
  have hp := pieceBC_eq_polar_integral hσ hT 0
  have h1 : pieceBC σ T 0 = ∫ θ in (Real.pi / 4)..(Real.pi / 2), f₁ θ := by
    simpa [R, Θ, hΘ_eq, f₁] using hp
  have h2 :
      (∫ θ in Θ..(Real.pi / 2), f₂ θ) = ∫ θ in (Real.pi / 4)..(Real.pi / 2), f₂ θ := by
    rw [hΘ_eq]
  rw [h1, h2] at heq
  have him_eq := congr_arg Complex.im heq
  rw [him1, him2] at him_eq
  exact him_lt.ne him_eq

/-- Counterexample at $\sigma = 1/10$, $T = 1/10$, $y = 4i$ (satisfying $\sigma > 0$, $T > 0$,
$\mathrm{Re}(y) \le 0$) showing that $\|R^{1 - y}\| \cdot
\left|\int_{\Theta}^{\pi/2} e^{R^2 \cos(2\theta)}\,\mathrm{d}\theta\right| < \|I_{BC}(y)\|$. -/
theorem erratum_arc_estimate_BC :
    let σ : ℝ := 1 / 10
    let T : ℝ := 1 / 10
    let y : ℂ := 4 * Complex.I
    ‖(Real.sqrt (σ ^ 2 + T ^ 2) : ℂ) ^ (1 - y)‖ *
        |∫ θ in Real.arccos (σ / Real.sqrt (σ ^ 2 + T ^ 2))..(Real.pi / 2),
          Real.exp (Real.sqrt (σ ^ 2 + T ^ 2) ^ 2 * Real.cos (2 * θ))| <
      ‖pieceBC σ T y‖ := by
  intro σ T y
  let R : ℝ := Real.sqrt (σ ^ 2 + T ^ 2)
  let Θ : ℝ := Real.arccos (σ / R)
  have hσ : 0 < σ := by norm_num [σ]
  have hT : 0 < T := by norm_num [T]
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hR_sq : R ^ 2 = 1 / 50 := by
    dsimp only [R, σ, T]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hΘ_eq : Θ = Real.pi / 4 := arccos_tenth_div_sqrt_eq
  let g : ℝ → ℂ := fun θ ↦
    Complex.exp (-Complex.I * θ * y) *
      Complex.exp
        (((R ^ 2 * Real.cos (2 * θ) : ℝ) : ℂ) +
          Complex.I * ((2 * R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ)) *
      Complex.exp (Complex.I * θ)
  have hpiece : pieceBC σ T y = (Complex.I * (R : ℂ) ^ (1 - y)) * ∫ θ in Θ..(Real.pi / 2), g θ := by
    rw [pieceBC_eq_polar_integral hσ hT y, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hpow : (R : ℂ) ^ (-y) * (R : ℂ) = (R : ℂ) ^ (1 - y) := by
      nth_rewrite 2 [← Complex.cpow_one (R : ℂ)]
      rw [← Complex.cpow_add _ _ hR_ne, neg_add_eq_sub]
    dsimp only [g]
    calc
      (R : ℂ) ^ (-y) * Complex.exp (-Complex.I * θ * y) *
            Complex.exp
              (((R ^ 2 * Real.cos (2 * θ) : ℝ) : ℂ) +
                Complex.I * ((2 * R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ)) *
            (Complex.I * (R : ℂ) * Complex.exp (Complex.I * θ))
          = (Complex.I * ((R : ℂ) ^ (-y) * (R : ℂ))) *
              (Complex.exp (-Complex.I * θ * y) *
                Complex.exp
                  (((R ^ 2 * Real.cos (2 * θ) : ℝ) : ℂ) +
                    Complex.I * ((2 * R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ)) *
                Complex.exp (Complex.I * θ)) := by ring
      _ = (Complex.I * (R : ℂ) ^ (1 - y)) * _ := by rw [hpow]
  have hnorm_pref : ‖Complex.I * (R : ℂ) ^ (1 - y)‖ = ‖(R : ℂ) ^ (1 - y)‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
  have hnorm_pref_pos : 0 < ‖(R : ℂ) ^ (1 - y)‖ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hR_pos]
    exact Real.rpow_pos_of_pos hR_pos _
  have hg_eq : ∀ θ : ℝ,
      g θ =
        ((Real.exp (4 * θ) * Real.exp (R ^ 2 * Real.cos (2 * θ)) : ℝ) : ℂ) *
          Complex.exp (((θ + 2 * R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ) * Complex.I) := by
    intro θ
    dsimp only [g, y]
    have hiy : -Complex.I * (θ : ℂ) * (4 * Complex.I) = ((4 * θ : ℝ) : ℂ) := by
      calc
        -Complex.I * (θ : ℂ) * (4 * Complex.I) = -(Complex.I ^ 2) * (4 * (θ : ℂ)) := by ring
        _ = -(-1) * (4 * (θ : ℂ)) := by rw [Complex.I_sq]
        _ = ((4 * θ : ℝ) : ℂ) := by push_cast; ring
    have hre_exp :
        Complex.exp (-Complex.I * (θ : ℂ) * (4 * Complex.I)) *
            Complex.exp ((R ^ 2 * Real.cos (2 * θ) : ℝ) : ℂ) =
          ((Real.exp (4 * θ) * Real.exp (R ^ 2 * Real.cos (2 * θ)) : ℝ) : ℂ) := by
      rw [hiy, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    have him_exp :
        Complex.exp (Complex.I * ((2 * R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (θ : ℂ)) =
          Complex.exp (((θ + 2 * R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [Complex.exp_add]
    calc
      Complex.exp (-Complex.I * (θ : ℂ) * (4 * Complex.I)) *
            (Complex.exp ((R ^ 2 * Real.cos (2 * θ) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((2 * R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ))) *
            Complex.exp (Complex.I * (θ : ℂ))
          = (Complex.exp (-Complex.I * (θ : ℂ) * (4 * Complex.I)) *
              Complex.exp ((R ^ 2 * Real.cos (2 * θ) : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * ((2 * R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (θ : ℂ))) := by ring
      _ = ((Real.exp (4 * θ) * Real.exp (R ^ 2 * Real.cos (2 * θ)) : ℝ) : ℂ) *
            Complex.exp (((θ + 2 * R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ) * Complex.I) := by
          rw [hre_exp, him_exp]
  have hg_im : ∀ θ : ℝ,
      (g θ).im =
        Real.exp (4 * θ) * Real.exp (R ^ 2 * Real.cos (2 * θ)) *
          Real.sin (θ + 2 * R ^ 2 * Real.cos θ * Real.sin θ) := fun θ ↦ by
    rw [hg_eq θ, Complex.exp_mul_I]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    ring
  have hg_cont : Continuous g := by
    have hfun :
        g = fun θ ↦
          ((Real.exp (4 * θ) * Real.exp (R ^ 2 * Real.cos (2 * θ)) : ℝ) : ℂ) *
            Complex.exp (((θ + 2 * R ^ 2 * Real.cos θ * Real.sin θ : ℝ) : ℂ) * Complex.I) :=
      funext hg_eq
    rw [hfun]
    fun_prop
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hstrict : ∀ θ ∈ Set.Icc (Real.pi / 4) (Real.pi / 2),
      Real.exp (R ^ 2 * Real.cos (2 * θ)) < (g θ).im := by
    intro θ hθ
    rw [hg_im]
    have hθ_nonneg : 0 ≤ θ := by linarith [Real.pi_pos, hθ.1]
    have hcos_nonneg : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ.2⟩
    have hsin_nonneg : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ_nonneg (by linarith [Real.pi_pos, hθ.2])
    have hcs_nonneg : 0 ≤ 2 * R ^ 2 * Real.cos θ * Real.sin θ :=
      mul_nonneg (mul_nonneg (by positivity) hcos_nonneg) hsin_nonneg
    have hcs1 : Real.cos θ * Real.sin θ ≤ 1 := by
      nlinarith [Real.cos_le_one θ, Real.sin_le_one θ, hcos_nonneg, hsin_nonneg]
    have hcs_le : 2 * R ^ 2 * Real.cos θ * Real.sin θ ≤ 1 / 25 := by
      rw [mul_assoc (2 * R ^ 2), hR_sq]
      nlinarith
    let α : ℝ := θ + 2 * R ^ 2 * Real.cos θ * Real.sin θ
    have hα_lo : Real.pi / 4 ≤ α := by dsimp [α]; linarith [hθ.1]
    have hα_hi : α ≤ 3 * Real.pi / 4 := by dsimp [α]; linarith [hθ.2]
    have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin α := by
      rcases le_total α (Real.pi / 2) with hα_mid | hα_mid
      · calc
          Real.sqrt 2 / 2 = Real.sin (Real.pi / 4) := Real.sin_pi_div_four.symm
          _ ≤ Real.sin α :=
            Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hα_mid hα_lo
      · calc
          Real.sqrt 2 / 2 = Real.sin (Real.pi / 4) := Real.sin_pi_div_four.symm
          _ ≤ Real.sin (Real.pi - α) :=
            Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
              (by linarith) (by linarith)
          _ = Real.sin α := Real.sin_pi_sub α
    have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hsin_gt : (1 / 2 : ℝ) < Real.sin α := by linarith
    have hexp4_gt : (4 : ℝ) < Real.exp (4 * θ) := by
      have h1 : (4 : ℝ) < Real.pi + 1 := by linarith
      have h2 : Real.pi + 1 ≤ Real.exp Real.pi := Real.add_one_le_exp Real.pi
      have h3 : Real.exp Real.pi ≤ Real.exp (4 * θ) := Real.exp_le_exp.mpr (by linarith [hθ.1])
      linarith
    have hprod_gt : (1 : ℝ) < Real.exp (4 * θ) * Real.sin α := by nlinarith
    calc
      Real.exp (R ^ 2 * Real.cos (2 * θ))
          = 1 * Real.exp (R ^ 2 * Real.cos (2 * θ)) := (one_mul _).symm
      _ < (Real.exp (4 * θ) * Real.sin α) * Real.exp (R ^ 2 * Real.cos (2 * θ)) :=
          mul_lt_mul_of_pos_right hprod_gt (Real.exp_pos _)
      _ = Real.exp (4 * θ) * Real.exp (R ^ 2 * Real.cos (2 * θ)) * Real.sin α := by ring
  have hreal_cont : Continuous fun θ : ℝ ↦ Real.exp (R ^ 2 * Real.cos (2 * θ)) := by fun_prop
  have him_lt :
      ∫ θ in (Real.pi / 4)..(Real.pi / 2), Real.exp (R ^ 2 * Real.cos (2 * θ)) <
        ∫ θ in (Real.pi / 4)..(Real.pi / 2), (g θ).im :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by linarith [Real.pi_pos]) hreal_cont.continuousOn
      (Complex.continuous_im.comp hg_cont).continuousOn
      (fun θ hθ ↦ (hstrict θ ⟨hθ.1.le, hθ.2⟩).le)
      ⟨Real.pi / 4, ⟨le_rfl, by linarith [Real.pi_pos]⟩,
        hstrict (Real.pi / 4) ⟨le_rfl, by linarith [Real.pi_pos]⟩⟩
  have hint_nonneg :
      0 ≤ ∫ θ in (Real.pi / 4)..(Real.pi / 2), Real.exp (R ^ 2 * Real.cos (2 * θ)) :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
      fun θ _ ↦ (Real.exp_pos _).le
  have habs_lt_norm :
      |∫ θ in Θ..(Real.pi / 2), Real.exp (R ^ 2 * Real.cos (2 * θ))| <
        ‖∫ θ in Θ..(Real.pi / 2), g θ‖ := by
    rw [hΘ_eq, abs_of_nonneg hint_nonneg]
    have him_eq :
        ∫ θ in (Real.pi / 4)..(Real.pi / 2), (g θ).im =
          (∫ θ in (Real.pi / 4)..(Real.pi / 2), g θ).im :=
      intervalIntegral.intervalIntegral_im (f := g) (hg_cont.intervalIntegrable _ _)
    exact him_lt.trans_le (him_eq ▸ Complex.im_le_norm _)
  calc
    ‖(R : ℂ) ^ (1 - y)‖ * |∫ θ in Θ..(Real.pi / 2), Real.exp (R ^ 2 * Real.cos (2 * θ))|
        < ‖(R : ℂ) ^ (1 - y)‖ * ‖∫ θ in Θ..(Real.pi / 2), g θ‖ :=
          mul_lt_mul_of_pos_left habs_lt_norm hnorm_pref_pos
    _ = ‖Complex.I * (R : ℂ) ^ (1 - y)‖ * ‖∫ θ in Θ..(Real.pi / 2), g θ‖ := by
          rw [hnorm_pref]
    _ = ‖pieceBC σ T y‖ := by
          rw [← norm_mul, hpiece]

/-! ### Discrepancy 4: Limits and scaling factors on the imaginary-axis pieces $CD$ and $DE$ -/

/-- Counterexample at $\sigma = 1$, $T = 1$, $y = 0$ showing that `pieceCD` does not equal the
substituted $v$-integral stopping at $R = \sqrt{2}$ instead of $R^2 = 2$. -/
theorem erratum_pieceCD_upper_limit :
    pieceCD 1 1 0 ≠
      -Complex.I * Complex.exp (-(Real.pi / 2 * Complex.I * 0)) *
        ((1 / 2 : ℂ) *
          ∫ v in (0 : ℝ)..(Real.sqrt (1 ^ 2 + 1 ^ 2)),
            (v : ℂ) ^ ((1 - (0 : ℂ)) / 2 - 1) * Complex.exp (-(v : ℂ))) := by
  have hCD := pieceCD_eq (σ := 1) (T := 1) one_pos one_pos (y := 0) (by simp)
  rw [hCD]
  let f : ℝ → ℂ := fun v ↦ (v : ℂ) ^ ((1 - (0 : ℂ)) / 2 - 1) * Complex.exp (-(v : ℂ))
  have hpref_ne :
      -Complex.I * Complex.exp (-(Real.pi / 2 * Complex.I * 0)) * (1 / 2 : ℂ) ≠ 0 := by
    simp only [mul_zero, neg_zero, Complex.exp_zero, mul_one]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num)
  have hf_int_Ioi : IntegrableOn f (Set.Ioi (0 : ℝ)) := by
    refine (Complex.GammaIntegral_convergent (s := (1 : ℂ) / 2) (by norm_num)).congr_fun
      (fun v _ ↦ ?_) measurableSet_Ioi
    simp only [f, sub_zero, Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt (1 ^ 2 + 1 ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lt : Real.sqrt (1 ^ 2 + 1 ^ 2) < 1 ^ 2 + 1 ^ 2 := by
    have h : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    simpa only [one_pow, one_add_one_eq_two] using h
  have hf_int1 : IntervalIntegrable f volume 0 (Real.sqrt (1 ^ 2 + 1 ^ 2)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hsqrt2_pos.le).mpr
      (hf_int_Ioi.mono_set Set.Ioc_subset_Ioi_self)
  have hf_int2 : IntervalIntegrable f volume (Real.sqrt (1 ^ 2 + 1 ^ 2)) (1 ^ 2 + 1 ^ 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hsqrt2_lt.le).mpr
      (hf_int_Ioi.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hsqrt2_pos.le)))
  have htail_pos :
      0 < ∫ v in (Real.sqrt (1 ^ 2 + 1 ^ 2))..(1 ^ 2 + 1 ^ 2),
        v ^ (-(1 / 2 : ℝ)) * Real.exp (-v) := by
    refine intervalIntegral.integral_pos hsqrt2_lt ?_ ?_ ?_
    · refine ContinuousOn.mul ?_ (Real.continuous_exp.comp continuous_neg).continuousOn
      exact continuousOn_id.rpow_const fun v hv ↦ Or.inl (lt_of_lt_of_le hsqrt2_pos hv.1).ne'
    · intro v hv
      exact mul_nonneg (Real.rpow_nonneg (lt_trans hsqrt2_pos hv.1).le _) (Real.exp_pos _).le
    · refine ⟨1 ^ 2 + 1 ^ 2, ⟨hsqrt2_lt.le, le_rfl⟩, ?_⟩
      exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.exp_pos _)
  have htail_eq :
      ∫ v in (Real.sqrt (1 ^ 2 + 1 ^ 2))..(1 ^ 2 + 1 ^ 2), f v =
        ((∫ v in (Real.sqrt (1 ^ 2 + 1 ^ 2))..(1 ^ 2 + 1 ^ 2),
          v ^ (-(1 / 2 : ℝ)) * Real.exp (-v) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le hsqrt2_lt.le] at hv
    have hv_pos : 0 < v := lt_of_lt_of_le hsqrt2_pos hv.1
    dsimp only [f]
    simp only [Complex.ofReal_mul, Complex.ofReal_cpow hv_pos.le, Complex.ofReal_exp,
      Complex.ofReal_neg]
    congr 2
    norm_num
  intro heq
  have heq_int :
      ∫ v in (0 : ℝ)..(1 ^ 2 + 1 ^ 2), f v =
        ∫ v in (0 : ℝ)..(Real.sqrt (1 ^ 2 + 1 ^ 2)), f v := by
    apply mul_left_cancel₀ hpref_ne
    calc
      (-Complex.I * Complex.exp (-(Real.pi / 2 * Complex.I * 0)) * (1 / 2 : ℂ)) *
          ∫ v in (0 : ℝ)..(1 ^ 2 + 1 ^ 2), f v
          = -Complex.I * Complex.exp (-(Real.pi / 2 * Complex.I * 0)) *
              ((1 / 2 : ℂ) * ∫ v in (0 : ℝ)..(1 ^ 2 + 1 ^ 2), f v) := by ring
      _ = -Complex.I * Complex.exp (-(Real.pi / 2 * Complex.I * 0)) *
            ((1 / 2 : ℂ) * ∫ v in (0 : ℝ)..(Real.sqrt (1 ^ 2 + 1 ^ 2)), f v) := heq
      _ = (-Complex.I * Complex.exp (-(Real.pi / 2 * Complex.I * 0)) * (1 / 2 : ℂ)) *
            ∫ v in (0 : ℝ)..(Real.sqrt (1 ^ 2 + 1 ^ 2)), f v := by ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hf_int1 hf_int2
  have htail_zero : ∫ v in (Real.sqrt (1 ^ 2 + 1 ^ 2))..(1 ^ 2 + 1 ^ 2), f v = 0 := by
    rw [heq_int] at hsplit
    exact add_eq_left.mp hsplit
  rw [htail_eq] at htail_zero
  exact htail_pos.ne' (Complex.ofReal_eq_zero.mp htail_zero)

/-- Counterexample at $\sigma = 1$, $T = 1$, $y = 0$ showing that `pieceDE` does not equal the
un-substituted $r$-integral containing an extra factor of $1/2$. -/
theorem erratum_pieceDE_half_factor :
    pieceDE 1 1 0 ≠
      -Complex.I * Complex.exp (Real.pi / 2 * Complex.I * 0) *
        ∫ r in (0 : ℝ)..(Real.sqrt (1 ^ 2 + 1 ^ 2)),
          (Complex.exp (-((r : ℂ) ^ 2)) / (r : ℂ) ^ (0 : ℂ)) * (1 / 2 : ℂ) := by
  let R : ℝ := Real.sqrt (1 ^ 2 + 1 ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by norm_num)
  let I : ℂ := ∫ r in (0 : ℝ)..R, Complex.exp (-((r : ℂ) ^ 2))
  have hlhs : pieceDE 1 1 0 = (-Complex.I) * I := by
    rw [pieceDE_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hpow : ((-(r : ℂ)) * Complex.I) ^ (-(0 : ℂ)) = 1 := by
      rw [neg_zero, Complex.cpow_zero]
    have hsq : ((-(r : ℂ)) * Complex.I) ^ 2 = -((r : ℂ) ^ 2) := by
      calc
        ((-(r : ℂ)) * Complex.I) ^ 2 = (r : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = (r : ℂ) ^ 2 * (-1) := by rw [Complex.I_sq]
        _ = -((r : ℂ) ^ 2) := by ring
    rw [hpow, one_mul, hsq]
  have hrhs :
      (-Complex.I * Complex.exp (Real.pi / 2 * Complex.I * 0) *
          ∫ r in (0 : ℝ)..R, (Complex.exp (-((r : ℂ) ^ 2)) / (r : ℂ) ^ (0 : ℂ)) * (1 / 2 : ℂ)) =
        (-Complex.I) * ((1 / 2 : ℂ) * I) := by
    have hexp0 : Complex.exp (Real.pi / 2 * Complex.I * 0) = 1 := by simp
    have hint :
        ∫ r in (0 : ℝ)..R, (Complex.exp (-((r : ℂ) ^ 2)) / (r : ℂ) ^ (0 : ℂ)) * (1 / 2 : ℂ) =
          (1 / 2 : ℂ) * I := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [Complex.cpow_zero, div_one, mul_comm]
    rw [hexp0, mul_one, hint]
  have hI_pos : 0 < ∫ r in (0 : ℝ)..R, Real.exp (-(r ^ 2)) := by
    refine intervalIntegral.integral_pos hR_pos (by fun_prop) (fun r _ ↦ (Real.exp_pos _).le) ?_
    exact ⟨0, ⟨le_rfl, hR_pos.le⟩, Real.exp_pos _⟩
  have hI_eq : I = ((∫ r in (0 : ℝ)..R, Real.exp (-(r ^ 2)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]
  have hI_ne : I ≠ 0 := by
    intro h
    rw [hI_eq, Complex.ofReal_eq_zero] at h
    exact hI_pos.ne' h
  intro heq
  rw [hlhs, hrhs] at heq
  have hhalf := mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) heq
  have h1 : 1 * I = (1 / 2 : ℂ) * I := by rwa [one_mul]
  have hcontra : (1 : ℂ) = 1 / 2 := mul_right_cancel₀ hI_ne h1
  norm_num at hcontra

end Papers.arxiv_2506_12112
