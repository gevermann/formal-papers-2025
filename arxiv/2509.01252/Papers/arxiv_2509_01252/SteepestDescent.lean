module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, "Short-time blowup
   statistics of a Brownian particle in repulsive potentials", arXiv:2509.01252 (v1),
   https://arxiv.org/abs/2509.01252v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2509_01252.Constants

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Complex Generating Function and Steepest-Descent Asymptotic

This module formalizes the complex analytic continuation of the matched large-$s$ generating
function $\Pi_0(s, n)$ on the right half-plane $\mathrm{Re}(s) > 0$, the Bromwich
inverse Laplace contour integral, Cauchy contour deformation to the steepest-descent line
$\mathrm{Re}(s) = s_*(T)$, and the short-time ($T \to 0^+$) asymptotic tail of the
blowup-time probability distribution $\mathcal{P}(T, n)$.

## Main declarations

- `complexMatchedZeroGenerating`: analytic continuation of the matched large-$s$ generating
  function $\Pi_0(s, n) = \frac{\mu_n}{\sqrt{2}} \exp(-A_n s^{(n+1)/(2n)})$ on
  $\mathrm{Re}(s) > 0$ using the principal branch of $s^{(n+1)/(2n)}$.
- `bromwichInverseLaplace`: real part of the Bromwich inverse Laplace transform along
  $\mathrm{Re}(s) = \gamma$.
- `saddlePoint`: positive saddle point $s_*(T) = (p A_n / T)^{1/(1 - p)}$ of
  $s T - A_n s^p$.
- `integrable_bromwich_complexMatchedZeroGenerating`: absolute integrability along every
  vertical contour $\mathrm{Re}(s) = \gamma > 0$.
- `bromwich_complexMatchedZeroGenerating_eq_saddle`: contour deformation invariance from
  $\mathrm{Re}(s) = \gamma > 0$ to $\mathrm{Re}(s) = s_*(T)$ via Cauchy's theorem.
- `tendsto_blowupPDF_shortTime`: rigorous steepest-descent asymptotic formula for
  $\mathcal{P}(T, n)$ as $T \to 0^+$ via Gaussian rescaling and dominated convergence.

## Source correspondence

- `M2025_resub.tex` (`arXiv:2509.01252v1`), Section 2 and Section 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_01252

open Filter MeasureTheory Real
open scoped Asymptotics Interval Topology

/-! ### Public Definitions -/

/-- Complex analytic continuation of the matched large-$s$ generating function
$\Pi_0(s, n) = \frac{\mu_n}{\sqrt{2}} \exp(-A_n s^{(n + 1)/(2n)})$ on the right half-plane
$\mathrm{Re}(s) > 0$, using the principal branch of $s^{(n + 1)/(2n)}$. -/
noncomputable def complexMatchedZeroGenerating (n : ℕ) (s : ℂ) : ℂ :=
  ((multiplicityConst n / Real.sqrt 2 : ℝ) : ℂ) *
    Complex.exp (-(actionConst n : ℂ) * s ^ ((((n : ℝ) + 1) / (2 * (n : ℝ)) : ℝ) : ℂ))

/-- Real part of the Bromwich inverse Laplace contour integral
$\frac{1}{2\pi i} \int_{\gamma - i\infty}^{\gamma + i\infty} e^{s T} f(s)\,ds$. -/
noncomputable def bromwichInverseLaplace (f : ℂ → ℂ) (γ T : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ y : ℝ, (Complex.exp (((γ : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
      f ((γ : ℂ) + (y : ℂ) * Complex.I)).re

/-- Positive saddle point $s_*(T) = (p A_n / T)^{1 / (1 - p)}$ of $s T - A_n s^p$ for
$p = (n + 1)/(2n)$. -/
noncomputable def saddlePoint (n : ℕ) (T : ℝ) : ℝ :=
  ((((n : ℝ) + 1) / (2 * (n : ℝ))) * actionConst n / T) ^ ((2 * (n : ℝ)) / ((n : ℝ) - 1))

/-! ### Exponent and Right-Half-Plane Complex Power Bounds -/

private noncomputable def matchedExponent (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) / (2 * (n : ℝ))

private lemma matchedExponent_gt_half {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / 2 < matchedExponent n := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  simp only [matchedExponent]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma matchedExponent_le_three_quarters {n : ℕ} (hn : 2 ≤ n) :
    matchedExponent n ≤ 3 / 4 := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  simp only [matchedExponent]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma matchedExponent_lt_one {n : ℕ} (hn : 2 ≤ n) :
    matchedExponent n < 1 := by
  linarith [matchedExponent_le_three_quarters hn]

private lemma re_cpow_of_re_pos {s : ℂ} (hs : 0 < s.re) (p : ℝ) :
    (s ^ (p : ℂ)).re = ‖s‖ ^ p * Real.cos (p * s.arg) := by
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    exact lt_irrefl 0 hs
  have hnorm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  rw [Complex.cpow_def_of_ne_zero hs_ne, Complex.exp_re, Real.rpow_def_of_pos hnorm_pos]
  have hre : (Complex.log s * (p : ℂ)).re = Real.log ‖s‖ * p := by
    simp [Complex.log_re]
  have him : (Complex.log s * (p : ℂ)).im = p * s.arg := by
    simp [Complex.log_im, mul_comm]
  rw [hre, him]

private lemma cos_three_pi_div_eight_pos : 0 < Real.cos (3 * Real.pi / 8) := by
  apply Real.cos_pos_of_mem_Ioo
  refine ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma cos_mul_arg_ge_of_re_pos {s : ℂ} (hs : 0 < s.re) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 3 / 4) :
    Real.cos (3 * Real.pi / 8) ≤ Real.cos (p * s.arg) := by
  have harg : |s.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs)
  have habs : |p * s.arg| ≤ 3 * Real.pi / 8 := by
    rw [abs_mul, abs_of_nonneg hp0]
    calc
      p * |s.arg| ≤ (3 / 4) * (Real.pi / 2) :=
        mul_le_mul hp harg.le (abs_nonneg _) (by norm_num)
      _ = 3 * Real.pi / 8 := by ring
  rw [← Real.cos_abs (p * s.arg)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith [Real.pi_pos]) habs

private lemma re_cpow_ge_of_re_pos {n : ℕ} (hn : 2 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    Real.cos (3 * Real.pi / 8) * ‖s‖ ^ matchedExponent n ≤
      (s ^ (matchedExponent n : ℂ)).re := by
  have hp0 : 0 ≤ matchedExponent n := by linarith [matchedExponent_gt_half hn]
  rw [re_cpow_of_re_pos hs]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (cos_mul_arg_ge_of_re_pos hs hp0 (matchedExponent_le_three_quarters hn))
    (Real.rpow_nonneg (norm_nonneg s) _)

private lemma norm_bromwichIntegrand_le {n : ℕ} (hn : 2 ≤ n) {x y T : ℝ} (hx : 0 < x) :
    ‖Complex.exp (((x : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
        complexMatchedZeroGenerating n ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      |multiplicityConst n / Real.sqrt 2| * Real.exp (x * T) *
        Real.exp (-actionConst n * Real.cos (3 * Real.pi / 8) * |y| ^ matchedExponent n) := by
  set s : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hs_re : s.re = x := by simp [s]
  have hs_im : s.im = y := by simp [s]
  have hs_pos : 0 < s.re := hs_re ▸ hx
  have hp0 : 0 ≤ matchedExponent n := by linarith [matchedExponent_gt_half hn]
  have hA : 0 < actionConst n := actionConst_pos hn
  have hcos : 0 < Real.cos (3 * Real.pi / 8) := cos_three_pi_div_eight_pos
  have hy_norm : |y| ^ matchedExponent n ≤ ‖s‖ ^ matchedExponent n := by
    apply Real.rpow_le_rpow (abs_nonneg y) _ hp0
    rw [← hs_im]
    exact Complex.abs_im_le_norm s
  have hre_cpow : Real.cos (3 * Real.pi / 8) * |y| ^ matchedExponent n ≤
      (s ^ (matchedExponent n : ℂ)).re := by
    calc
      Real.cos (3 * Real.pi / 8) * |y| ^ matchedExponent n
        ≤ Real.cos (3 * Real.pi / 8) * ‖s‖ ^ matchedExponent n :=
          mul_le_mul_of_nonneg_left hy_norm hcos.le
      _ ≤ (s ^ (matchedExponent n : ℂ)).re := re_cpow_ge_of_re_pos hn hs_pos
  have hexp_re : ((s * (T : ℂ)).re) = x * T := by
    simp [s]
  have hgen_re : (-(actionConst n : ℂ) * s ^ (matchedExponent n : ℂ)).re ≤
      -actionConst n * Real.cos (3 * Real.pi / 8) * |y| ^ matchedExponent n := by
    have h1 : (-(actionConst n : ℂ) * s ^ (matchedExponent n : ℂ)).re =
        -actionConst n * (s ^ (matchedExponent n : ℂ)).re := by simp
    rw [h1]
    nlinarith
  rw [norm_mul, Complex.norm_exp, hexp_re]
  simp only [complexMatchedZeroGenerating, matchedExponent] at hgen_re ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  calc
    Real.exp (x * T) * (|multiplicityConst n / Real.sqrt 2| *
        Real.exp ((-(actionConst n : ℂ) * s ^ ((((n : ℝ) + 1) / (2 * (n : ℝ)) : ℝ) : ℂ)).re))
      = |multiplicityConst n / Real.sqrt 2| * Real.exp (x * T) *
          Real.exp ((-(actionConst n : ℂ) * s ^ ((((n : ℝ) + 1) / (2 * (n : ℝ)) : ℝ) : ℂ)).re) := by
        ring
    _ ≤ |multiplicityConst n / Real.sqrt 2| * Real.exp (x * T) *
          Real.exp (-actionConst n * Real.cos (3 * Real.pi / 8) *
            |y| ^ (((n : ℝ) + 1) / (2 * (n : ℝ)))) := by
        gcongr

private lemma integrable_exp_neg_mul_abs_rpow {c p : ℝ} (hc : 0 < c) (hp : 1 / 2 ≤ p) :
    Integrable (fun y : ℝ ↦ Real.exp (-c * |y| ^ p)) := by
  let M : ℝ := max 2 (48 / c ^ 4)
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
  refine (integrable_inv_one_add_sq.const_mul M).mono' ?_ ?_
  · exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_abs.rpow_const
        (fun _ ↦ Or.inr (by linarith))))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    set t : ℝ := c * |y| ^ p
    have ht : 0 ≤ t := mul_nonneg hc.le (Real.rpow_nonneg (abs_nonneg y) _)
    have hsum := Real.sum_le_exp_of_nonneg ht 5
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at hsum
    simp only [Nat.factorial, Nat.cast_one, pow_zero, pow_one, div_one] at hsum
    have hexp_ge : 1 + t ^ 4 / 24 ≤ Real.exp t := by
      have ht2 : 0 ≤ t ^ 2 / 2 := by positivity
      have ht3 : 0 ≤ t ^ 3 / 6 := by positivity
      linarith
    have ht4 : t ^ 4 = c ^ 4 * |y| ^ (4 * p) := by
      simp only [t, mul_pow]
      congr 1
      rw [← Real.rpow_natCast (|y| ^ p) 4, ← Real.rpow_mul (abs_nonneg y)]
      congr 1
      push_cast
      ring
    have hpoly : 1 + y ^ 2 ≤ M * Real.exp t := by
      by_cases hy : |y| ≤ 1
      · have hy2 : y ^ 2 ≤ 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg y]
        calc
          1 + y ^ 2 ≤ 2 := by linarith
          _ ≤ M * 1 := by
            rw [mul_one]
            exact le_max_left 2 _
          _ ≤ M * Real.exp t := by
            apply mul_le_mul_of_nonneg_left _ hM_pos.le
            have : 0 ≤ t ^ 4 / 24 := by positivity
            linarith
      · push Not at hy
        have hy2 : y ^ 2 ≤ |y| ^ (4 * p) := by
          have h2eq : y ^ 2 = |y| ^ (2 : ℝ) := by
            rw [← sq_abs, Real.rpow_two]
          rw [h2eq]
          exact Real.rpow_le_rpow_of_exponent_le hy.le (by linarith)
        have hc4 : c ^ 4 ≠ 0 := by positivity
        calc
          1 + y ^ 2 ≤ 2 * |y| ^ (4 * p) := by
            have hy1 : 1 ≤ y ^ 2 := by
              rw [← sq_abs]
              nlinarith
            linarith
          _ = (48 / c ^ 4) * (t ^ 4 / 24) := by
            rw [ht4]
            field_simp [hc4]
            ring
          _ ≤ M * (1 + t ^ 4 / 24) := by
            apply mul_le_mul (le_max_right 2 _) _ (by positivity) hM_pos.le
            linarith
          _ ≤ M * Real.exp t := mul_le_mul_of_nonneg_left hexp_ge hM_pos.le
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have h1y_pos : 0 < 1 + y ^ 2 := by positivity
    have hneg : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
    have h_eq : -c * |y| ^ p = -t := by simp [t]
    rw [h_eq, hneg, ← div_eq_mul_inv, inv_le_comm₀ hexp_pos (div_pos hM_pos h1y_pos), inv_div,
      div_le_iff₀ hM_pos, mul_comm]
    exact hpoly

/-! ### Bromwich Integrability and Contour Deformation -/

/-- Absolute integrability of the Bromwich inverse Laplace integrand along every vertical line
$\mathrm{Re}(s) = \gamma > 0$ for every integer $n \ge 2$ and real $T$. -/
theorem integrable_bromwich_complexMatchedZeroGenerating {n : ℕ} (hn : 2 ≤ n) {γ : ℝ}
    (hγ : 0 < γ) (T : ℝ) :
    Integrable (fun y : ℝ ↦
      (Complex.exp (((γ : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
        complexMatchedZeroGenerating n ((γ : ℂ) + (y : ℂ) * Complex.I)).re) := by
  let c : ℝ := actionConst n * Real.cos (3 * Real.pi / 8)
  have hc : 0 < c := mul_pos (actionConst_pos hn) cos_three_pi_div_eight_pos
  let K : ℝ := |multiplicityConst n / Real.sqrt 2| * Real.exp (γ * T)
  have hdom : Integrable (fun y : ℝ ↦ K * Real.exp (-c * |y| ^ matchedExponent n)) :=
    (integrable_exp_neg_mul_abs_rpow hc (matchedExponent_gt_half hn).le).const_mul K
  refine hdom.mono' ?_ ?_
  · have hline : Continuous (fun y : ℝ ↦ (γ : ℂ) + (y : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hslit : ∀ y : ℝ, (γ : ℂ) + (y : ℂ) * Complex.I ∈ Complex.slitPlane := by
      intro y
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hγ]))
    have hcpow : Continuous (fun y : ℝ ↦
        ((γ : ℂ) + (y : ℂ) * Complex.I) ^ (matchedExponent n : ℂ)) :=
      hline.cpow continuous_const hslit
    have hgen : Continuous (fun y : ℝ ↦
        complexMatchedZeroGenerating n ((γ : ℂ) + (y : ℂ) * Complex.I)) := by
      simp only [complexMatchedZeroGenerating, matchedExponent] at hcpow ⊢
      exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul hcpow))
    have hexp : Continuous (fun y : ℝ ↦
        Complex.exp (((γ : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ))) :=
      Complex.continuous_exp.comp (hline.mul continuous_const)
    exact (Complex.continuous_re.comp (hexp.mul hgen)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs]
    simpa [K, c] using (Complex.abs_re_le_norm _).trans (norm_bromwichIntegrand_le hn hγ (T := T))

private lemma saddlePoint_pos {n : ℕ} (hn : 2 ≤ n) {T : ℝ} (hT : 0 < T) :
    0 < saddlePoint n T := by
  have hp : 0 < ((n : ℝ) + 1) / (2 * (n : ℝ)) := by positivity
  exact Real.rpow_pos_of_pos (div_pos (mul_pos hp (actionConst_pos hn)) hT) _

private lemma differentiableOn_bromwichCore (n : ℕ) (T : ℝ) :
    DifferentiableOn ℂ (fun s : ℂ ↦
      Complex.exp (s * (T : ℂ)) * complexMatchedZeroGenerating n s) {s : ℂ | 0 < s.re} := by
  have hexp1 : DifferentiableOn ℂ (fun s : ℂ ↦ Complex.exp (s * (T : ℂ))) {s : ℂ | 0 < s.re} :=
    (Complex.differentiable_exp.comp (differentiable_id.mul_const (T : ℂ))).differentiableOn
  have hcpow : DifferentiableOn ℂ
      (fun s : ℂ ↦ s ^ ((((n : ℝ) + 1) / (2 * (n : ℝ)) : ℝ) : ℂ)) {s : ℂ | 0 < s.re} :=
    differentiableOn_id.cpow (differentiableOn_const _)
      (fun _ hs ↦ Complex.mem_slitPlane_iff.mpr (Or.inl hs))
  have hgen : DifferentiableOn ℂ (complexMatchedZeroGenerating n) {s : ℂ | 0 < s.re} := by
    change DifferentiableOn ℂ (fun s : ℂ ↦ ((multiplicityConst n / Real.sqrt 2 : ℝ) : ℂ) *
      Complex.exp (-(actionConst n : ℂ) * s ^ ((((n : ℝ) + 1) / (2 * (n : ℝ)) : ℝ) : ℂ)))
      {s : ℂ | 0 < s.re}
    exact (Complex.differentiable_exp.comp_differentiableOn
      (hcpow.const_mul (-(actionConst n : ℂ)))).const_mul _
  exact hexp1.mul hgen

private lemma tendsto_horizontal_rect_integral {n : ℕ} (hn : 2 ≤ n) (a b T : ℝ) (ha : 0 < a)
    (hb : 0 < b) (sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto (fun R : ℝ ↦ ∫ x in a..b,
      Complex.exp (((x : ℂ) + (sgn * R : ℝ) * Complex.I) * (T : ℂ)) *
        complexMatchedZeroGenerating n ((x : ℂ) + (sgn * R : ℝ) * Complex.I)) atTop (𝓝 0) := by
  let x₀ : ℝ := min a b
  let x₁ : ℝ := max a b
  have hx₀ : 0 < x₀ := lt_min ha hb
  let c : ℝ := actionConst n * Real.cos (3 * Real.pi / 8)
  have hc : 0 < c := mul_pos (actionConst_pos hn) cos_three_pi_div_eight_pos
  let C₀ : ℝ := |multiplicityConst n / Real.sqrt 2| * Real.exp (x₁ * |T|) * |b - a|
  have hC₀ : 0 ≤ C₀ := by positivity
  have hlim : Tendsto (fun R : ℝ ↦ C₀ * Real.exp (-c * R ^ matchedExponent n)) atTop (𝓝 0) := by
    have hp : 0 < matchedExponent n := by linarith [matchedExponent_gt_half hn]
    have h1 : Tendsto (fun R : ℝ ↦ R ^ matchedExponent n) atTop atTop :=
      tendsto_rpow_atTop hp
    have h2 : Tendsto (fun R : ℝ ↦ -c * R ^ matchedExponent n) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) h1
    have h3 : Tendsto (fun R : ℝ ↦ Real.exp (-c * R ^ matchedExponent n)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h2
    simpa using h3.const_mul C₀
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [norm_norm]
  have hbound : ∀ x ∈ Ι a b,
      ‖Complex.exp (((x : ℂ) + (sgn * R : ℝ) * Complex.I) * (T : ℂ)) *
        complexMatchedZeroGenerating n ((x : ℂ) + (sgn * R : ℝ) * Complex.I)‖ ≤
      |multiplicityConst n / Real.sqrt 2| * Real.exp (x₁ * |T|) *
        Real.exp (-c * R ^ matchedExponent n) := by
    intro x hx
    have hx_mem : x ∈ Set.Icc x₀ x₁ := Set.uIoc_subset_uIcc hx
    have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx_mem.1
    have hxT : x * T ≤ x₁ * |T| := by
      calc
        x * T ≤ x * |T| := mul_le_mul_of_nonneg_left (le_abs_self T) hx_pos.le
        _ ≤ x₁ * |T| := mul_le_mul_of_nonneg_right hx_mem.2 (abs_nonneg T)
    have habs_y : |sgn * R| = R := by
      rw [abs_mul, hsgn, one_mul, abs_of_pos hR]
    calc
      ‖Complex.exp (((x : ℂ) + (sgn * R : ℝ) * Complex.I) * (T : ℂ)) *
          complexMatchedZeroGenerating n ((x : ℂ) + (sgn * R : ℝ) * Complex.I)‖
        ≤ |multiplicityConst n / Real.sqrt 2| * Real.exp (x * T) *
            Real.exp (-c * |sgn * R| ^ matchedExponent n) := by
          simpa [c] using norm_bromwichIntegrand_le hn hx_pos (y := sgn * R) (T := T)
      _ = |multiplicityConst n / Real.sqrt 2| * Real.exp (x * T) *
            Real.exp (-c * R ^ matchedExponent n) := by
          rw [habs_y]
      _ ≤ |multiplicityConst n / Real.sqrt 2| * Real.exp (x₁ * |T|) *
            Real.exp (-c * R ^ matchedExponent n) := by
          gcongr
  calc
    ‖∫ x in a..b, Complex.exp (((x : ℂ) + (sgn * R : ℝ) * Complex.I) * (T : ℂ)) *
        complexMatchedZeroGenerating n ((x : ℂ) + (sgn * R : ℝ) * Complex.I)‖
      ≤ (|multiplicityConst n / Real.sqrt 2| * Real.exp (x₁ * |T|) *
          Real.exp (-c * R ^ matchedExponent n)) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = C₀ * Real.exp (-c * R ^ matchedExponent n) := by
        simp only [C₀]
        ring

/-- Contour deformation invariance: for every $n \ge 2$, $\gamma > 0$, and $T > 0$, the Bromwich
inverse Laplace integral along $\mathrm{Re}(s) = \gamma$ equals the integral along the
steepest-descent contour $\mathrm{Re}(s) = s_*(T)$. -/
theorem bromwich_complexMatchedZeroGenerating_eq_saddle {n : ℕ} (hn : 2 ≤ n) {γ T : ℝ}
    (hγ : 0 < γ) (hT : 0 < T) :
    bromwichInverseLaplace (complexMatchedZeroGenerating n) γ T =
      bromwichInverseLaplace (complexMatchedZeroGenerating n) (saddlePoint n T) T := by
  let sStar : ℝ := saddlePoint n T
  have hsStar : 0 < sStar := saddlePoint_pos hn hT
  let g : ℂ → ℂ := fun s ↦ Complex.exp (s * (T : ℂ)) * complexMatchedZeroGenerating n s
  have hdiff : DifferentiableOn ℂ g {s : ℂ | 0 < s.re} := differentiableOn_bromwichCore n T
  have hrect : ∀ R : ℝ, 0 < R →
      (∫ y in (-R)..R, (g ((sStar : ℂ) + (y : ℂ) * Complex.I)).re) -
        (∫ y in (-R)..R, (g ((γ : ℂ) + (y : ℂ) * Complex.I)).re) =
      (∫ x in γ..sStar, g ((x : ℂ) + (R : ℂ) * Complex.I)).im -
        (∫ x in γ..sStar, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)).im := by
    intro R _
    let z : ℂ := (γ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I
    let w : ℂ := (sStar : ℂ) + (R : ℂ) * Complex.I
    have hz_re : z.re = γ := by simp [z]
    have hw_re : w.re = sStar := by simp [w]
    have hz_im : z.im = -R := by simp [z]
    have hw_im : w.im = R := by simp [w]
    have hrect_sub : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ {s : ℂ | 0 < s.re} := by
      intro ζ hζ
      rw [hz_re, hw_re] at hζ
      have hre_mem : ζ.re ∈ Set.Icc (min γ sStar) (max γ sStar) := hζ.1
      exact lt_of_lt_of_le (lt_min hγ hsStar) hre_mem.1
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z w
      (hdiff.mono hrect_sub)
    rw [hz_re, hw_re, hz_im, hw_im] at hcauchy
    have hint_γ : IntervalIntegrable (fun y : ℝ ↦ g ((γ : ℂ) + (y : ℂ) * Complex.I))
        volume (-R) R := by
      refine Continuous.intervalIntegrable ?_ (-R) R
      have hcont_on : ContinuousOn g {s : ℂ | 0 < s.re} := hdiff.continuousOn
      exact hcont_on.comp_continuous
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        (fun y ↦ by simp [hγ])
    have hint_s : IntervalIntegrable (fun y : ℝ ↦ g ((sStar : ℂ) + (y : ℂ) * Complex.I))
        volume (-R) R := by
      refine Continuous.intervalIntegrable ?_ (-R) R
      have hcont_on : ContinuousOn g {s : ℂ | 0 < s.re} := hdiff.continuousOn
      exact hcont_on.comp_continuous
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        (fun y ↦ by simp [hsStar])
    have hre_comm_γ : (∫ y in (-R)..R, (g ((γ : ℂ) + (y : ℂ) * Complex.I)).re) =
        (∫ y in (-R)..R, g ((γ : ℂ) + (y : ℂ) * Complex.I)).re :=
      Complex.reCLM.intervalIntegral_comp_comm hint_γ
    have hre_comm_s : (∫ y in (-R)..R, (g ((sStar : ℂ) + (y : ℂ) * Complex.I)).re) =
        (∫ y in (-R)..R, g ((sStar : ℂ) + (y : ℂ) * Complex.I)).re :=
      Complex.reCLM.intervalIntegral_comp_comm hint_s
    have him := congrArg Complex.im hcauchy
    simp only [smul_eq_mul, Complex.zero_im, Complex.sub_im, Complex.add_im,
      Complex.I_mul_im] at him
    rw [hre_comm_γ, hre_comm_s]
    linarith
  have hlim_γ : Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, (g ((γ : ℂ) + (y : ℂ) * Complex.I)).re)
      atTop (𝓝 (∫ y : ℝ, (g ((γ : ℂ) + (y : ℂ) * Complex.I)).re)) :=
    MeasureTheory.intervalIntegral_tendsto_integral
      (integrable_bromwich_complexMatchedZeroGenerating hn hγ T)
      tendsto_neg_atTop_atBot tendsto_id
  have hlim_s : Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, (g ((sStar : ℂ) + (y : ℂ) * Complex.I)).re)
      atTop (𝓝 (∫ y : ℝ, (g ((sStar : ℂ) + (y : ℂ) * Complex.I)).re)) :=
    MeasureTheory.intervalIntegral_tendsto_integral
      (integrable_bromwich_complexMatchedZeroGenerating hn hsStar T)
      tendsto_neg_atTop_atBot tendsto_id
  have hhor_pos : Tendsto (fun R : ℝ ↦
      (∫ x in γ..sStar, g ((x : ℂ) + (R : ℂ) * Complex.I)).im) atTop (𝓝 0) := by
    have h := tendsto_horizontal_rect_integral hn γ sStar T hγ hsStar 1 (by norm_num)
    simpa [g, Function.comp_def, Complex.zero_im] using
      Complex.continuous_im.continuousAt.tendsto.comp h
  have hhor_neg : Tendsto (fun R : ℝ ↦
      (∫ x in γ..sStar, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)).im) atTop (𝓝 0) := by
    have h := tendsto_horizontal_rect_integral hn γ sStar T hγ hsStar (-1) (by norm_num)
    simpa [g, Function.comp_def, Complex.zero_im] using
      Complex.continuous_im.continuousAt.tendsto.comp h
  have hdiff_lim : Tendsto (fun R : ℝ ↦
      (∫ y in (-R)..R, (g ((sStar : ℂ) + (y : ℂ) * Complex.I)).re) -
        (∫ y in (-R)..R, (g ((γ : ℂ) + (y : ℂ) * Complex.I)).re))
      atTop (𝓝 ((∫ y : ℝ, (g ((sStar : ℂ) + (y : ℂ) * Complex.I)).re) -
        (∫ y : ℝ, (g ((γ : ℂ) + (y : ℂ) * Complex.I)).re))) :=
    hlim_s.sub hlim_γ
  have hdiff_zero : Tendsto (fun R : ℝ ↦
      (∫ y in (-R)..R, (g ((sStar : ℂ) + (y : ℂ) * Complex.I)).re) -
        (∫ y in (-R)..R, (g ((γ : ℂ) + (y : ℂ) * Complex.I)).re)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℝ ↦
        (∫ x in γ..sStar, g ((x : ℂ) + (R : ℂ) * Complex.I)).im -
          (∫ x in γ..sStar, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)).im) atTop (𝓝 0) := by
      simpa using hhor_pos.sub hhor_neg
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (hrect R hR).symm
  have heq_int : (∫ y : ℝ, (g ((sStar : ℂ) + (y : ℂ) * Complex.I)).re) =
      (∫ y : ℝ, (g ((γ : ℂ) + (y : ℂ) * Complex.I)).re) :=
    sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hdiff_zero)
  simp only [bromwichInverseLaplace, g, sStar] at heq_int ⊢
  rw [heq_int]

/-! ### Steepest-Descent Rescaling and Short-Time Asymptotic -/

private noncomputable def saddleWidth (n : ℕ) (T : ℝ) : ℝ :=
  (matchedExponent n * (1 - matchedExponent n) * actionConst n *
    (saddlePoint n T) ^ (matchedExponent n - 2)) ^ (-(1 : ℝ) / 2)

private noncomputable def saddleRatio (n : ℕ) (T : ℝ) : ℝ :=
  saddleWidth n T / saddlePoint n T

private noncomputable def phaseRemainder (p δ u : ℝ) : ℂ :=
  (((1 : ℂ) + ((δ * u : ℝ) : ℂ) * Complex.I) ^ (p : ℂ) -
    1 - (p : ℂ) * ((δ * u : ℝ) : ℂ) * Complex.I) / ((p * (1 - p) * δ ^ 2 : ℝ) : ℂ)

private lemma saddleWidth_pos {n : ℕ} (hn : 2 ≤ n) {T : ℝ} (hT : 0 < T) :
    0 < saddleWidth n T := by
  have hp : 0 < matchedExponent n := by linarith [matchedExponent_gt_half hn]
  have h1mp : 0 < 1 - matchedExponent n := sub_pos.mpr (matchedExponent_lt_one hn)
  have hA : 0 < actionConst n := actionConst_pos hn
  have hs : 0 < saddlePoint n T := saddlePoint_pos hn hT
  exact Real.rpow_pos_of_pos (mul_pos (mul_pos (mul_pos hp h1mp) hA) (Real.rpow_pos_of_pos hs _)) _

private lemma one_sub_matchedExponent {n : ℕ} (hn : 2 ≤ n) :
    1 - matchedExponent n = ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  simp only [matchedExponent]
  field_simp [hn_ne]
  ring

private lemma saddlePoint_rpow_one_sub {n : ℕ} (hn : 2 ≤ n) {T : ℝ} (hT : 0 < T) :
    (saddlePoint n T) ^ (1 - matchedExponent n) = matchedExponent n * actionConst n / T := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hnm1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hp : 0 < matchedExponent n := by linarith [matchedExponent_gt_half hn]
  have h1mp_cast : 1 - ((n : ℝ) + 1) / (2 * (n : ℝ)) = ((n : ℝ) - 1) / (2 * (n : ℝ)) :=
    one_sub_matchedExponent hn
  have hbase : 0 ≤ ((n : ℝ) + 1) / (2 * (n : ℝ)) * actionConst n / T :=
    div_nonneg (mul_nonneg hp.le (actionConst_pos hn).le) hT.le
  simp only [saddlePoint, matchedExponent]
  rw [h1mp_cast, ← Real.rpow_mul hbase]
  have hexp : ((2 * (n : ℝ)) / ((n : ℝ) - 1)) * (((n : ℝ) - 1) / (2 * (n : ℝ))) = 1 := by
    field_simp [hn_ne, hnm1_ne]
  rw [hexp, Real.rpow_one]

private lemma nat_cast_ne_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ≠ 0 ∧ (n : ℝ) - 1 ≠ 0 := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  exact ⟨by linarith, by linarith⟩

private lemma saddlePhase_eq_neg_beta {n : ℕ} (hn : 2 ≤ n) {T : ℝ} (hT : 0 < T) :
    saddlePoint n T * T - actionConst n * (saddlePoint n T) ^ matchedExponent n =
      -betaConst n * T ^ (-(((n : ℝ) + 1) / ((n : ℝ) - 1))) := by
  obtain ⟨hn_ne, hnm1_ne⟩ := nat_cast_ne_of_two_le hn
  set p : ℝ := matchedExponent n
  have hp : 0 < p := by linarith [matchedExponent_gt_half hn]
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr (matchedExponent_lt_one hn)
  have h1mp_cast : 1 - p = ((n : ℝ) - 1) / (2 * (n : ℝ)) := one_sub_matchedExponent hn
  have hA : 0 < actionConst n := actionConst_pos hn
  have hs : 0 < saddlePoint n T := saddlePoint_pos hn hT
  have hs_rel : (saddlePoint n T) ^ (1 - p) = p * actionConst n / T :=
    saddlePoint_rpow_one_sub hn hT
  have hsT : saddlePoint n T * T = p * actionConst n * (saddlePoint n T) ^ p := by
    have hsplit : saddlePoint n T = (saddlePoint n T) ^ (1 - p) * (saddlePoint n T) ^ p := by
      rw [← Real.rpow_add hs, sub_add_cancel, Real.rpow_one]
    calc
      saddlePoint n T * T = ((saddlePoint n T) ^ (1 - p) * (saddlePoint n T) ^ p) * T := by
        nth_rw 1 [hsplit]
      _ = (p * actionConst n / T) * T * (saddlePoint n T) ^ p := by
        rw [hs_rel]; ring
      _ = p * actionConst n * (saddlePoint n T) ^ p := by
        rw [div_mul_cancel₀ _ hT.ne']
  have hs_p : (saddlePoint n T) ^ p =
      (p * actionConst n) ^ (p / (1 - p)) * T ^ (-(((n : ℝ) + 1) / ((n : ℝ) - 1))) := by
    have hexp1 : ((2 * (n : ℝ)) / ((n : ℝ) - 1)) * p = p / (1 - p) := by
      rw [h1mp_cast]
      simp only [p, matchedExponent]
      field_simp [hn_ne, hnm1_ne]
    have hexp2 : p / (1 - p) = ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
      rw [h1mp_cast]
      simp only [p, matchedExponent]
      field_simp [hn_ne, hnm1_ne]
    have hbase : 0 ≤ ((n : ℝ) + 1) / (2 * (n : ℝ)) * actionConst n / T :=
      div_nonneg (mul_nonneg hp.le hA.le) hT.le
    calc
      (saddlePoint n T) ^ p
        = (((n : ℝ) + 1) / (2 * (n : ℝ)) * actionConst n / T) ^
            (((2 * (n : ℝ)) / ((n : ℝ) - 1)) * p) := by
          simp only [saddlePoint]
          rw [← Real.rpow_mul hbase]
      _ = (p * actionConst n / T) ^ (p / (1 - p)) := by
          rw [hexp1]
          rfl
      _ = (p * actionConst n) ^ (p / (1 - p)) / T ^ (p / (1 - p)) :=
          Real.div_rpow (mul_nonneg hp.le hA.le) hT.le (p / (1 - p))
      _ = (p * actionConst n) ^ (p / (1 - p)) * T ^ (-(((n : ℝ) + 1) / ((n : ℝ) - 1))) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hT.le, hexp2]
  have hbeta := saddle_value_eq_beta hn
  dsimp only at hbeta
  change (1 - p) * p ^ (p / (1 - p)) * (actionConst n) ^ (1 / (1 - p)) = betaConst n at hbeta
  have hexp_A : 1 + p / (1 - p) = 1 / (1 - p) := by
    field_simp [h1mp_pos.ne']
    ring
  calc
    saddlePoint n T * T - actionConst n * (saddlePoint n T) ^ p
      = -(1 - p) * actionConst n * (saddlePoint n T) ^ p := by
        rw [hsT]; ring
    _ = -((1 - p) * (p ^ (p / (1 - p)) * (actionConst n) ^ (1 + p / (1 - p)))) *
          T ^ (-(((n : ℝ) + 1) / ((n : ℝ) - 1))) := by
        rw [hs_p, Real.mul_rpow hp.le hA.le, Real.rpow_add hA, Real.rpow_one]
        ring
    _ = -((1 - p) * p ^ (p / (1 - p)) * (actionConst n) ^ (1 / (1 - p))) *
          T ^ (-(((n : ℝ) + 1) / ((n : ℝ) - 1))) := by
        rw [hexp_A]; ring
    _ = -betaConst n * T ^ (-(((n : ℝ) + 1) / ((n : ℝ) - 1))) := by
        rw [hbeta]

private lemma saddlePrefactor_eq_mul_kappa {n : ℕ} (hn : 2 ≤ n) {T : ℝ} (hT : 0 < T) :
    (multiplicityConst n / Real.sqrt 2) * saddleWidth n T / (2 * Real.pi) *
        Real.sqrt (2 * Real.pi) =
      multiplicityConst n * kappaConst n * T ^ (-((3 * (n : ℝ) - 1) / (2 * ((n : ℝ) - 1)))) := by
  obtain ⟨hn_ne, hnm1_ne⟩ := nat_cast_ne_of_two_le hn
  set p : ℝ := matchedExponent n
  have hp : 0 < p := by linarith [matchedExponent_gt_half hn]
  have h1mp : 0 < 1 - p := sub_pos.mpr (matchedExponent_lt_one hn)
  have hA : 0 < actionConst n := actionConst_pos hn
  have hs : 0 < saddlePoint n T := saddlePoint_pos hn hT
  have h1mp_eq : 1 - p = ((n : ℝ) - 1) / (2 * (n : ℝ)) := one_sub_matchedExponent hn
  have hsigma : saddleWidth n T =
      (1 - p) ^ (-(1 : ℝ) / 2) * (p * actionConst n) ^ (1 / (2 * (1 - p))) *
        T ^ (-((3 * (n : ℝ) - 1) / (2 * ((n : ℝ) - 1)))) := by
    have hs_pow : (saddlePoint n T) ^ (p - 2) =
        (p * actionConst n) ^ (((2 * (n : ℝ)) / ((n : ℝ) - 1)) * (p - 2)) *
          T ^ (-(((2 * (n : ℝ)) / ((n : ℝ) - 1)) * (p - 2))) := by
      have hbase : 0 ≤ ((n : ℝ) + 1) / (2 * (n : ℝ)) * actionConst n / T :=
        div_nonneg (mul_nonneg hp.le hA.le) hT.le
      calc
        (saddlePoint n T) ^ (p - 2)
          = (((n : ℝ) + 1) / (2 * (n : ℝ)) * actionConst n / T) ^
              (((2 * (n : ℝ)) / ((n : ℝ) - 1)) * (p - 2)) := by
            simp only [saddlePoint]
            rw [← Real.rpow_mul hbase]
        _ = (p * actionConst n) ^ (((2 * (n : ℝ)) / ((n : ℝ) - 1)) * (p - 2)) /
              T ^ (((2 * (n : ℝ)) / ((n : ℝ) - 1)) * (p - 2)) :=
            Real.div_rpow (mul_nonneg hp.le hA.le) hT.le _
        _ = (p * actionConst n) ^ (((2 * (n : ℝ)) / ((n : ℝ) - 1)) * (p - 2)) *
              T ^ (-(((2 * (n : ℝ)) / ((n : ℝ) - 1)) * (p - 2))) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hT.le]
    have hexp_pA : 1 + ((2 * (n : ℝ)) / ((n : ℝ) - 1)) * (p - 2) = -(1 / (1 - p)) := by
      rw [h1mp_eq]
      simp only [p, matchedExponent]
      field_simp [hn_ne, hnm1_ne]
      ring
    have hexp_T : -(((2 * (n : ℝ)) / ((n : ℝ) - 1)) * (p - 2)) * (-(1 : ℝ) / 2) =
        -((3 * (n : ℝ) - 1) / (2 * ((n : ℝ) - 1))) := by
      simp only [p, matchedExponent]
      field_simp [hn_ne, hnm1_ne]
      ring
    have hexp_pA2 : (-(1 / (1 - p))) * (-(1 : ℝ) / 2) = 1 / (2 * (1 - p)) := by
      field_simp [h1mp.ne']
    simp only [saddleWidth]
    change (p * (1 - p) * actionConst n * (saddlePoint n T) ^ (p - 2)) ^ (-(1 : ℝ) / 2) = _
    rw [hs_pow]
    have hrearr : p * (1 - p) * actionConst n *
        ((p * actionConst n) ^ (((2 * (n : ℝ)) / ((n : ℝ) - 1)) * (p - 2)) *
          T ^ (-(((2 * (n : ℝ)) / ((n : ℝ) - 1)) * (p - 2)))) =
        (1 - p) * ((p * actionConst n) ^ (1 + ((2 * (n : ℝ)) / ((n : ℝ) - 1)) * (p - 2))) *
          T ^ (-(((2 * (n : ℝ)) / ((n : ℝ) - 1)) * (p - 2))) := by
      rw [Real.rpow_add (mul_pos hp hA), Real.rpow_one]
      ring
    rw [hrearr, hexp_pA]
    rw [Real.mul_rpow (mul_nonneg h1mp.le (Real.rpow_nonneg (mul_pos hp hA).le _))
        (Real.rpow_nonneg hT.le _),
      Real.mul_rpow h1mp.le (Real.rpow_nonneg (mul_pos hp hA).le _),
      ← Real.rpow_mul (mul_pos hp hA).le, ← Real.rpow_mul hT.le, hexp_pA2, hexp_T]
  have hsqrt_rel : Real.sqrt (2 * Real.pi) / (Real.sqrt 2 * (2 * Real.pi)) *
      (1 - p) ^ (-(1 : ℝ) / 2) = (2 * Real.sqrt (Real.pi * (1 - p)))⁻¹ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow (1 - p)]
    have h1mp_half : (1 - p) ^ (-(1 : ℝ) / 2) = ((1 - p) ^ ((1 : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_neg h1mp.le]
      congr 1
      ring
    rw [h1mp_half]
    have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h1mp_ne : (1 - p) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1mp _).ne'
    have hpi_sq : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
      (Real.mul_self_sqrt Real.pi_pos.le).symm
    calc
      Real.sqrt 2 * Real.sqrt Real.pi / (Real.sqrt 2 * (2 * Real.pi)) *
          ((1 - p) ^ ((1 : ℝ) / 2))⁻¹
        = Real.sqrt 2 * Real.sqrt Real.pi /
            (Real.sqrt 2 * (2 * (Real.sqrt Real.pi * Real.sqrt Real.pi))) *
            ((1 - p) ^ ((1 : ℝ) / 2))⁻¹ := by nth_rw 2 [hpi_sq]
      _ = (2 * (Real.sqrt Real.pi * (1 - p) ^ ((1 : ℝ) / 2)))⁻¹ := by
            field_simp [h2_ne, hspi_ne, h1mp_ne]
  have hkappa := saddle_prefactor_eq_kappa hn
  dsimp only at hkappa
  change (p * actionConst n) ^ (1 / (2 * (1 - p))) / (2 * Real.sqrt (Real.pi * (1 - p))) =
    kappaConst n at hkappa
  calc
    (multiplicityConst n / Real.sqrt 2) * saddleWidth n T / (2 * Real.pi) *
        Real.sqrt (2 * Real.pi)
      = multiplicityConst n * (Real.sqrt (2 * Real.pi) / (Real.sqrt 2 * (2 * Real.pi)) *
          (1 - p) ^ (-(1 : ℝ) / 2)) * (p * actionConst n) ^ (1 / (2 * (1 - p))) *
          T ^ (-((3 * (n : ℝ) - 1) / (2 * ((n : ℝ) - 1)))) := by
        rw [hsigma]; ring
    _ = multiplicityConst n * ((p * actionConst n) ^ (1 / (2 * (1 - p))) /
          (2 * Real.sqrt (Real.pi * (1 - p)))) *
          T ^ (-((3 * (n : ℝ) - 1) / (2 * ((n : ℝ) - 1)))) := by
        rw [hsqrt_rel, div_eq_mul_inv]; ring
    _ = multiplicityConst n * kappaConst n * T ^ (-((3 * (n : ℝ) - 1) / (2 * ((n : ℝ) - 1)))) := by
        rw [hkappa]

private lemma tendsto_saddleRatio_zero {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (saddleRatio n) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  obtain ⟨hn_ne, hnm1_ne⟩ := nat_cast_ne_of_two_le hn
  set p : ℝ := matchedExponent n
  have hp : 0 < p := by linarith [matchedExponent_gt_half hn]
  have h1mp : 0 < 1 - p := sub_pos.mpr (matchedExponent_lt_one hn)
  have hA : 0 < actionConst n := actionConst_pos hn
  let C : ℝ := (p * (1 - p) * actionConst n) ^ (-(1 : ℝ) / 2) *
    (p * actionConst n) ^ (-(((n : ℝ) + 1) / (2 * ((n : ℝ) - 1))))
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by positivity) _)
  have heq : ∀ T : ℝ, 0 < T →
      saddleRatio n T = C * T ^ (((n : ℝ) + 1) / (2 * ((n : ℝ) - 1))) := by
    intro T hT
    have hs : 0 < saddlePoint n T := saddlePoint_pos hn hT
    have hsplit : (saddlePoint n T) ^ (p - 2) =
        (saddlePoint n T) ^ p * (saddlePoint n T) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hs]
      congr 1
    have h_s_half : ((saddlePoint n T) ^ (-(2 : ℝ))) ^ (-(1 : ℝ) / 2) = saddlePoint n T := by
      rw [← Real.rpow_mul hs.le]
      have : (-(2 : ℝ)) * (-(1 : ℝ) / 2) = (1 : ℝ) := by ring
      rw [this, Real.rpow_one]
    have h_sp : ((saddlePoint n T) ^ p) ^ (-(1 : ℝ) / 2) =
        (p * actionConst n) ^ (-(((n : ℝ) + 1) / (2 * ((n : ℝ) - 1)))) *
          T ^ (((n : ℝ) + 1) / (2 * ((n : ℝ) - 1))) := by
      rw [← Real.rpow_mul hs.le]
      have hexp1 : p * (-(1 : ℝ) / 2) = -(p / 2) := by ring
      have hexp2 : ((2 * (n : ℝ)) / ((n : ℝ) - 1)) * (-(p / 2)) =
          -(((n : ℝ) + 1) / (2 * ((n : ℝ) - 1))) := by
        simp only [p, matchedExponent]
        field_simp [hn_ne, hnm1_ne]
      have hbase : 0 ≤ ((n : ℝ) + 1) / (2 * (n : ℝ)) * actionConst n / T :=
        div_nonneg (mul_nonneg hp.le hA.le) hT.le
      rw [hexp1]
      simp only [saddlePoint]
      rw [← Real.rpow_mul hbase]
      change (p * actionConst n / T) ^ (((2 * (n : ℝ)) / ((n : ℝ) - 1)) * (-(p / 2))) = _
      rw [hexp2, Real.div_rpow (mul_nonneg hp.le hA.le) hT.le _,
        div_eq_mul_inv, ← Real.rpow_neg hT.le, neg_neg]
    simp only [saddleRatio, saddleWidth]
    change (p * (1 - p) * actionConst n * (saddlePoint n T) ^ (p - 2)) ^ (-(1 : ℝ) / 2) /
      saddlePoint n T = _
    rw [hsplit, ← mul_assoc (p * (1 - p) * actionConst n),
      Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hs.le _))
        (Real.rpow_nonneg hs.le _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hs.le _),
      h_sp, h_s_half, mul_div_cancel_right₀ _ hs.ne']
    simp only [C]
    ring
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hexp_pos : 0 < ((n : ℝ) + 1) / (2 * ((n : ℝ) - 1)) := by
      have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      apply div_pos <;> linarith
    have hcont : ContinuousAt (fun T : ℝ ↦ C * T ^ (((n : ℝ) + 1) / (2 * ((n : ℝ) - 1)))) 0 :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hexp_pos.le))
    have ht0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rw [Real.zero_rpow hexp_pos.ne', mul_zero] at ht0
    refine ht0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    exact (heq T hT).symm
  · filter_upwards [self_mem_nhdsWithin] with T hT
    exact div_pos (saddleWidth_pos hn hT) (saddlePoint_pos hn hT)

private lemma bromwich_saddle_eq_scaled_integral {n : ℕ} (hn : 2 ≤ n) {T : ℝ} (hT : 0 < T) :
    bromwichInverseLaplace (complexMatchedZeroGenerating n) (saddlePoint n T) T =
      ((multiplicityConst n / Real.sqrt 2) * saddleWidth n T / (2 * Real.pi) *
        Real.exp (-betaConst n * T ^ (-(((n : ℝ) + 1) / ((n : ℝ) - 1))))) *
        ∫ u : ℝ, (Complex.exp (-phaseRemainder (matchedExponent n) (saddleRatio n T) u)).re := by
  set p : ℝ := matchedExponent n
  set sStar : ℝ := saddlePoint n T
  set σ : ℝ := saddleWidth n T
  set δ : ℝ := saddleRatio n T
  have hp : 0 < p := by linarith [matchedExponent_gt_half hn]
  have h1mp : 0 < 1 - p := sub_pos.mpr (matchedExponent_lt_one hn)
  have hA : 0 < actionConst n := actionConst_pos hn
  have hs : 0 < sStar := saddlePoint_pos hn hT
  have hσ : 0 < σ := saddleWidth_pos hn hT
  have hδ : 0 < δ := div_pos hσ hs
  have hσ_eq : σ = sStar * δ := by
    simp only [δ, saddleRatio]
    rw [mul_div_cancel₀ _ hs.ne']
  have hA_δ2 : actionConst n * sStar ^ p * δ ^ 2 = (p * (1 - p))⁻¹ := by
    have hσ2 : σ ^ 2 = (p * (1 - p) * actionConst n * sStar ^ (p - 2))⁻¹ := by
      simp only [σ, saddleWidth]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have : (-(1 : ℝ) / 2) * (2 : ℕ) = (-1 : ℝ) := by push_cast; ring
      rw [this, Real.rpow_neg_one]
    have hs_split : sStar ^ p = sStar ^ (p - 2) * sStar ^ 2 := by
      rw [← Real.rpow_two sStar, ← Real.rpow_add hs]
      congr 1
      ring
    have hδ_sq : δ ^ 2 = σ ^ 2 / sStar ^ 2 := div_pow σ sStar 2
    rw [hδ_sq, hσ2, hs_split]
    have hp_ne : p ≠ 0 := hp.ne'
    have h1mp_ne : 1 - p ≠ 0 := h1mp.ne'
    have hA_ne : actionConst n ≠ 0 := hA.ne'
    have hsp2_ne : sStar ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    have hs2_ne : sStar ^ 2 ≠ 0 := (pow_pos hs 2).ne'
    field_simp [hp_ne, h1mp_ne, hA_ne, hsp2_ne, hs2_ne]
  have hsT : sStar * T = p * actionConst n * sStar ^ p := by
    have hsplit : sStar = sStar ^ (1 - p) * sStar ^ p := by
      rw [← Real.rpow_add hs, sub_add_cancel, Real.rpow_one]
    calc
      sStar * T = (sStar ^ (1 - p) * sStar ^ p) * T := by nth_rw 1 [hsplit]
      _ = (p * actionConst n / T) * T * sStar ^ p := by
        rw [saddlePoint_rpow_one_sub hn hT]; ring
      _ = p * actionConst n * sStar ^ p := by
        rw [div_mul_cancel₀ _ hT.ne']
  have hpoint : ∀ u : ℝ,
      (Complex.exp (((sStar : ℂ) + ((σ * u : ℝ) : ℂ) * Complex.I) * (T : ℂ)) *
        complexMatchedZeroGenerating n ((sStar : ℂ) + ((σ * u : ℝ) : ℂ) * Complex.I)).re =
      ((multiplicityConst n / Real.sqrt 2) *
        Real.exp (-betaConst n * T ^ (-(((n : ℝ) + 1) / ((n : ℝ) - 1))))) *
        (Complex.exp (-phaseRemainder p δ u)).re := by
    intro u
    set w : ℂ := (1 : ℂ) + ((δ * u : ℝ) : ℂ) * Complex.I
    have hw_re : 0 < w.re := by simp [w]
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hw_re
      exact lt_irrefl 0 hw_re
    have hline : (sStar : ℂ) + ((σ * u : ℝ) : ℂ) * Complex.I = (sStar : ℂ) * w := by
      rw [hσ_eq]
      simp only [w, Complex.ofReal_mul]
      ring
    have hcpow_mul : ((sStar : ℂ) * w) ^ (p : ℂ) = (sStar : ℂ) ^ (p : ℂ) * w ^ (p : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') hw_ne),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne'),
        Complex.cpow_def_of_ne_zero hw_ne, ← Complex.exp_add, ← add_mul]
      congr 2
      have harg_le : (sStar : ℂ).arg + w.arg ≤ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hs.le, zero_add]
        exact Complex.arg_le_pi w
      have harg_gt : -Real.pi < (sStar : ℂ).arg + w.arg := by
        rw [Complex.arg_ofReal_of_nonneg hs.le, zero_add]
        exact Complex.neg_pi_lt_arg w
      exact Complex.log_mul (Complex.ofReal_ne_zero.mpr hs.ne') hw_ne ⟨harg_gt, harg_le⟩
    have hs_cpow : (sStar : ℂ) ^ (p : ℂ) = ((sStar ^ p : ℝ) : ℂ) :=
      (Complex.ofReal_cpow hs.le p).symm
    have hexp_ident : ((sStar : ℂ) * w) * (T : ℂ) -
        (actionConst n : ℂ) * ((sStar : ℂ) * w) ^ (p : ℂ) =
        ((sStar * T - actionConst n * sStar ^ p : ℝ) : ℂ) - phaseRemainder p δ u := by
      rw [hcpow_mul, hs_cpow]
      have h1 : ((sStar : ℂ) * w) * (T : ℂ) =
          ((sStar * T : ℝ) : ℂ) + ((sStar * T : ℝ) : ℂ) * ((δ * u : ℝ) : ℂ) * Complex.I := by
        simp only [w, Complex.ofReal_mul]
        ring
      have h2 : (actionConst n : ℂ) * (((sStar ^ p : ℝ) : ℂ) * w ^ (p : ℂ)) =
          ((actionConst n * sStar ^ p : ℝ) : ℂ) +
            ((actionConst n * sStar ^ p : ℝ) : ℂ) * (w ^ (p : ℂ) - 1) := by
        simp only [Complex.ofReal_mul]
        ring
      have h3 : ((sStar * T : ℝ) : ℂ) * ((δ * u : ℝ) : ℂ) * Complex.I -
          ((actionConst n * sStar ^ p : ℝ) : ℂ) * (w ^ (p : ℂ) - 1) =
          -((actionConst n * sStar ^ p : ℝ) : ℂ) *
            (w ^ (p : ℂ) - 1 - (p : ℂ) * ((δ * u : ℝ) : ℂ) * Complex.I) := by
        rw [hsT]
        simp only [Complex.ofReal_mul]
        ring
      have h4 : -((actionConst n * sStar ^ p : ℝ) : ℂ) *
          (w ^ (p : ℂ) - 1 - (p : ℂ) * ((δ * u : ℝ) : ℂ) * Complex.I) =
          -phaseRemainder p δ u := by
        simp only [phaseRemainder, w]
        have hδ2_ne : ((δ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hδ 2).ne'
        have hA_δ2_c : ((actionConst n * sStar ^ p : ℝ) : ℂ) * ((δ ^ 2 : ℝ) : ℂ) =
            (((p * (1 - p) : ℝ) : ℂ))⁻¹ := by
          rw [← Complex.ofReal_mul, hA_δ2, Complex.ofReal_inv]
        have hdiv : ((w ^ (p : ℂ) - 1 - (p : ℂ) * ((δ * u : ℝ) : ℂ) * Complex.I) /
            ((δ ^ 2 : ℝ) : ℂ)) * ((δ ^ 2 : ℝ) : ℂ) =
            w ^ (p : ℂ) - 1 - (p : ℂ) * ((δ * u : ℝ) : ℂ) * Complex.I :=
          div_mul_cancel₀ _ hδ2_ne
        calc
          -((actionConst n * sStar ^ p : ℝ) : ℂ) *
              (w ^ (p : ℂ) - 1 - (p : ℂ) * ((δ * u : ℝ) : ℂ) * Complex.I)
            = -((actionConst n * sStar ^ p : ℝ) : ℂ) *
                (((w ^ (p : ℂ) - 1 - (p : ℂ) * ((δ * u : ℝ) : ℂ) * Complex.I) /
                  ((δ ^ 2 : ℝ) : ℂ)) * ((δ ^ 2 : ℝ) : ℂ)) := by
              rw [hdiv]
          _ = -(((actionConst n * sStar ^ p : ℝ) : ℂ) * ((δ ^ 2 : ℝ) : ℂ)) *
                ((w ^ (p : ℂ) - 1 - (p : ℂ) * ((δ * u : ℝ) : ℂ) * Complex.I) /
                  ((δ ^ 2 : ℝ) : ℂ)) := by ring
          _ = -((w ^ (p : ℂ) - 1 - (p : ℂ) * ((δ * u : ℝ) : ℂ) * Complex.I) /
                ((p * (1 - p) * δ ^ 2 : ℝ) : ℂ)) := by
              rw [hA_δ2_c]
              simp only [Complex.ofReal_mul]
              ring
      rw [h1, h2]
      calc
        ((sStar * T : ℝ) : ℂ) + ((sStar * T : ℝ) : ℂ) * ((δ * u : ℝ) : ℂ) * Complex.I -
            (((actionConst n * sStar ^ p : ℝ) : ℂ) +
              ((actionConst n * sStar ^ p : ℝ) : ℂ) * (w ^ (p : ℂ) - 1))
          = ((sStar * T - actionConst n * sStar ^ p : ℝ) : ℂ) +
              (((sStar * T : ℝ) : ℂ) * ((δ * u : ℝ) : ℂ) * Complex.I -
                ((actionConst n * sStar ^ p : ℝ) : ℂ) * (w ^ (p : ℂ) - 1)) := by
            simp only [Complex.ofReal_sub]; ring
        _ = ((sStar * T - actionConst n * sStar ^ p : ℝ) : ℂ) - phaseRemainder p δ u := by
            rw [h3, h4]; ring
    simp only [complexMatchedZeroGenerating, p] at hexp_ident ⊢
    rw [hline]
    have hprod : Complex.exp (((sStar : ℂ) * w) * (T : ℂ)) *
        (((multiplicityConst n / Real.sqrt 2 : ℝ) : ℂ) *
          Complex.exp (-(actionConst n : ℂ) *
            ((sStar : ℂ) * w) ^ ((((n : ℝ) + 1) / (2 * (n : ℝ)) : ℝ) : ℂ))) =
        (((multiplicityConst n / Real.sqrt 2) *
          Real.exp (-betaConst n * T ^ (-(((n : ℝ) + 1) / ((n : ℝ) - 1)))) : ℝ) : ℂ) *
          Complex.exp (-phaseRemainder (matchedExponent n) δ u) := by
      have hcomb : Complex.exp (((sStar : ℂ) * w) * (T : ℂ)) *
          Complex.exp (-(actionConst n : ℂ) *
            ((sStar : ℂ) * w) ^ ((((n : ℝ) + 1) / (2 * (n : ℝ)) : ℝ) : ℂ)) =
          Complex.exp (((sStar * T - actionConst n * sStar ^ matchedExponent n : ℝ) : ℂ) -
            phaseRemainder (matchedExponent n) δ u) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [matchedExponent] at hexp_ident ⊢
        calc
          (sStar : ℂ) * w * (T : ℂ) + -(actionConst n : ℂ) *
              ((sStar : ℂ) * w) ^ ((((n : ℝ) + 1) / (2 * (n : ℝ)) : ℝ) : ℂ)
            = (sStar : ℂ) * w * (T : ℂ) - (actionConst n : ℂ) *
                ((sStar : ℂ) * w) ^ ((((n : ℝ) + 1) / (2 * (n : ℝ)) : ℝ) : ℂ) := by ring
          _ = ((sStar * T - actionConst n * sStar ^ (((n : ℝ) + 1) / (2 * (n : ℝ))) : ℝ) : ℂ) -
                phaseRemainder (((n : ℝ) + 1) / (2 * (n : ℝ))) δ u := hexp_ident
      have hmul_real : ((multiplicityConst n / Real.sqrt 2 : ℝ) : ℂ) *
          ((Real.exp (-betaConst n * T ^ (-(((n : ℝ) + 1) / ((n : ℝ) - 1)))) : ℝ) : ℂ) =
          (((multiplicityConst n / Real.sqrt 2) *
            Real.exp (-betaConst n * T ^ (-(((n : ℝ) + 1) / ((n : ℝ) - 1)))) : ℝ) : ℂ) :=
        (Complex.ofReal_mul _ _).symm
      rw [mul_left_comm, hcomb, saddlePhase_eq_neg_beta hn hT, sub_eq_add_neg, Complex.exp_add,
        ← Complex.ofReal_exp, ← mul_assoc, hmul_real]
    rw [hprod, Complex.re_ofReal_mul]
  have hchange := MeasureTheory.Measure.integral_comp_mul_left
    (fun y : ℝ ↦ (Complex.exp (((sStar : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
      complexMatchedZeroGenerating n ((sStar : ℂ) + (y : ℂ) * Complex.I)).re) σ
  simp only [bromwichInverseLaplace, sStar, σ, δ] at hchange hpoint ⊢
  rw [abs_of_pos (inv_pos.mpr hσ), smul_eq_mul] at hchange
  have hint_eq : (∫ y : ℝ, (Complex.exp (((saddlePoint n T : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
      complexMatchedZeroGenerating n ((saddlePoint n T : ℂ) + (y : ℂ) * Complex.I)).re) =
      saddleWidth n T * ∫ x : ℝ,
        (Complex.exp (((saddlePoint n T : ℂ) + ((saddleWidth n T * x : ℝ) : ℂ) * Complex.I) *
          (T : ℂ)) * complexMatchedZeroGenerating n
            ((saddlePoint n T : ℂ) + ((saddleWidth n T * x : ℝ) : ℂ) * Complex.I)).re := by
    rw [hchange, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]
  rw [hint_eq]
  simp_rw [hpoint]
  rw [MeasureTheory.integral_const_mul]
  ring

private lemma tendsto_phaseRemainder_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (u : ℝ) :
    Tendsto (fun δ : ℝ ↦ phaseRemainder p δ u) (𝓝[>] 0) (𝓝 ((u ^ 2 / 2 : ℝ) : ℂ)) := by
  let h : ℝ → ℂ := fun t ↦ ((1 : ℂ) + ((t * u : ℝ) : ℂ) * Complex.I) ^ (p : ℂ)
  let h' : ℝ → ℂ := fun t ↦
    (p : ℂ) * ((1 : ℂ) + ((t * u : ℝ) : ℂ) * Complex.I) ^ ((p - 1 : ℝ) : ℂ) *
      ((u : ℂ) * Complex.I)
  let h''0 : ℂ := ((p * (1 - p) * u ^ 2 : ℝ) : ℂ)
  let w : ℝ → ℂ := fun τ ↦ (1 : ℂ) + ((τ * u : ℝ) : ℂ) * Complex.I
  have hslit : ∀ t : ℝ, w t ∈ Complex.slitPlane := fun t ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [w]))
  have hline_deriv : ∀ t : ℝ, HasDerivAt w ((u : ℂ) * Complex.I) t := by
    intro t
    have h1 : HasDerivAt (fun τ : ℝ ↦ ((τ * u : ℝ) : ℂ)) (u : ℂ) t := by
      simpa using ((hasDerivAt_id t).mul_const u).ofReal_comp
    simpa [w] using (h1.mul_const Complex.I).const_add (1 : ℂ)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := by
    intro t
    have hcp : HasDerivAt (fun z : ℂ ↦ z ^ (p : ℂ))
        ((p : ℂ) * (w t) ^ ((p : ℂ) - 1)) (w t) := by
      simpa using (hasDerivAt_id (w t)).cpow_const (hslit t)
    have hcp' : HasDerivAt h (((u : ℂ) * Complex.I) • ((p : ℂ) * (w t) ^ ((p : ℂ) - 1))) t :=
      hcp.scomp t (hline_deriv t)
    convert hcp' using 1
    simp only [h', w, Complex.ofReal_sub, Complex.ofReal_one, smul_eq_mul]
    ring
  have hh'_deriv : HasDerivAt h' h''0 0 := by
    have hcp : HasDerivAt (fun z : ℂ ↦ z ^ ((p - 1 : ℝ) : ℂ))
        (((p - 1 : ℝ) : ℂ) * (w 0) ^ (((p - 1 : ℝ) : ℂ) - 1)) (w 0) := by
      simpa using (hasDerivAt_id (w 0)).cpow_const (hslit 0)
    have hcp' : HasDerivAt (fun τ : ℝ ↦ (w τ) ^ ((p - 1 : ℝ) : ℂ))
        (((u : ℂ) * Complex.I) • (((p - 1 : ℝ) : ℂ) * (w 0) ^ (((p - 1 : ℝ) : ℂ) - 1))) 0 :=
      hcp.scomp 0 (hline_deriv 0)
    have hmul := (hcp'.const_mul (p : ℂ)).mul_const ((u : ℂ) * Complex.I)
    convert hmul using 1
    simp only [h''0, w, Complex.ofReal_zero, zero_mul, Complex.ofReal_mul, add_zero,
      Complex.one_cpow, Complex.ofReal_sub, Complex.ofReal_one, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    push_cast
    ring
  have h_quad : Tendsto (fun t : ℝ ↦
      (h t - 1 - (p : ℂ) * ((t * u : ℝ) : ℂ) * Complex.I) / ((t ^ 2 : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (h''0 / 2)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hh'_lim := hasDerivAt_iff_tendsto_slope_zero.mp hh'_deriv
    rw [Metric.tendsto_nhdsWithin_nhds] at hh'_lim
    obtain ⟨r, hr_pos, hr⟩ := hh'_lim (ε / 2) hε2
    filter_upwards [Ioo_mem_nhdsGT hr_pos] with t ht
    have ht_pos : 0 < t := ht.1
    let g : ℝ → ℂ := fun τ ↦
      h τ - 1 - (p : ℂ) * ((τ * u : ℝ) : ℂ) * Complex.I -
        (1 / 2 : ℂ) * h''0 * ((τ ^ 2 : ℝ) : ℂ)
    have hg_deriv : ∀ τ : ℝ,
        HasDerivAt g (h' τ - (p : ℂ) * ((u : ℂ) * Complex.I) - h''0 * (τ : ℂ)) τ := by
      intro τ
      have hlin : HasDerivAt (fun s : ℝ ↦ (p : ℂ) * ((s * u : ℝ) : ℂ) * Complex.I)
          ((p : ℂ) * ((u : ℂ) * Complex.I)) τ := by
        have h1 : HasDerivAt (fun s : ℝ ↦ ((s * u : ℝ) : ℂ)) (u : ℂ) τ := by
          simpa using ((hasDerivAt_id τ).mul_const u).ofReal_comp
        convert (h1.mul_const Complex.I).const_mul (p : ℂ) using 1
        · ext s; push_cast; ring
      have hsq : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℂ) * h''0 * ((s ^ 2 : ℝ) : ℂ))
          (h''0 * (τ : ℂ)) τ := by
        have h1 : HasDerivAt (fun s : ℝ ↦ ((s ^ 2 : ℝ) : ℂ)) (((2 * τ : ℝ) : ℂ)) τ := by
          simpa using ((hasDerivAt_pow 2 τ).ofReal_comp)
        convert h1.const_mul ((1 / 2 : ℂ) * h''0) using 1
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
      exact (((hh_deriv τ).sub_const 1).sub hlin).sub hsq
    have h_bound_g' : ∀ τ ∈ Set.Icc (0 : ℝ) t, ‖deriv g τ‖ ≤ (ε / 2) * t := by
      intro τ hτ
      rw [(hg_deriv τ).deriv]
      by_cases hτ0 : τ = 0
      · simp [hτ0, h', h''0, mul_nonneg hε2.le ht_pos.le]
      · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
        have hdist : dist τ 0 < r := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
          exact lt_of_le_of_lt hτ.2 ht.2
        have hslope := hr hτ0 hdist
        rw [dist_eq_norm, zero_add, Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div] at hslope
        have h_eq_num : h' τ - (p : ℂ) * ((u : ℂ) * Complex.I) - h''0 * (τ : ℂ) =
            (τ : ℂ) * ((h' τ - h' 0) / (τ : ℂ) - h''0) := by
          have hτ_c : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ0
          have hh'0 : h' 0 = (p : ℂ) * ((u : ℂ) * Complex.I) := by simp [h']
          rw [hh'0]; field_simp [hτ_c]
        rw [h_eq_num, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
        have hle1 : τ * ‖(h' τ - h' 0) / (τ : ℂ) - h''0‖ ≤ τ * (ε / 2) :=
          mul_le_mul_of_nonneg_left hslope.le hτ.1
        have hle2 : τ * (ε / 2) ≤ t * (ε / 2) :=
          mul_le_mul_of_nonneg_right hτ.2 hε2.le
        linarith
    have hmvt := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_deriv_le
      (fun τ _ ↦ (hg_deriv τ).differentiableAt) h_bound_g'
      (Set.left_mem_Icc.mpr ht_pos.le) (Set.right_mem_Icc.mpr ht_pos.le)
    have hg0 : g 0 = 0 := by simp [g, h]
    rw [hg0, sub_zero, Real.norm_of_nonneg (sub_nonneg.mpr ht_pos.le), sub_zero] at hmvt
    have hquot_eq : (h t - 1 - (p : ℂ) * ((t * u : ℝ) : ℂ) * Complex.I) / ((t ^ 2 : ℝ) : ℂ) -
        h''0 / 2 = g t / ((t ^ 2 : ℝ) : ℂ) := by
      have ht2_c : ((t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos ht_pos 2).ne'
      simp only [g]; field_simp [ht2_c]
    rw [dist_eq_norm, hquot_eq, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg ht_pos.le 2), div_lt_iff₀ (pow_pos ht_pos 2)]
    calc
      ‖g t‖ ≤ (ε / 2) * t * t := hmvt
      _ = (ε / 2) * t ^ 2 := by ring
      _ < ε * t ^ 2 := mul_lt_mul_of_pos_right (by linarith) (pow_pos ht_pos 2)
  have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have h1mp_ne : ((1 - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hp1).ne'
  have hlim_div := h_quad.div_const ((p * (1 - p) : ℝ) : ℂ)
  have hlim_eq : (h''0 / 2) / ((p * (1 - p) : ℝ) : ℂ) = ((u ^ 2 / 2 : ℝ) : ℂ) := by
    simp only [h''0, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    field_simp [hp_ne, h1mp_ne]
  have hlim_div' : Tendsto (fun t : ℝ ↦
      (h t - 1 - (p : ℂ) * ((t * u : ℝ) : ℂ) * Complex.I) / ((t ^ 2 : ℝ) : ℂ) /
        ((p * (1 - p) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 ((u ^ 2 / 2 : ℝ) : ℂ)) :=
    (hlim_eq ▸ hlim_div)
  refine hlim_div'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ _
  simp only [phaseRemainder, h, Complex.ofReal_mul]
  ring

private lemma re_cpow_one_add_mul_I_sub_one_ge {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 3 / 4) (w : ℝ) :
    (1 / Real.pi) * p * (1 - p) * (Complex.arg ((1 : ℂ) + (w : ℂ) * Complex.I)) ^ 2 ≤
      (((1 : ℂ) + (w : ℂ) * Complex.I) ^ (p : ℂ)).re - 1 := by
  set z : ℂ := (1 : ℂ) + (w : ℂ) * Complex.I
  set θ : ℝ := z.arg
  have hz_pos : 0 < z.re := by simp [z]
  have hθ_abs : |θ| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_pos)
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp hθ_abs], (abs_lt.mp hθ_abs).2⟩
  have hnorm_cos : ‖z‖ * Real.cos θ = 1 := by
    have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz_pos; exact lt_irrefl 0 hz_pos
    rw [Complex.cos_arg hz_ne]
    have hre : z.re = 1 := by simp [z]
    rw [hre]
    exact mul_div_cancel₀ 1 (norm_ne_zero_iff.mpr hz_ne)
  have hre_cpow : (z ^ (p : ℂ)).re = Real.cos (p * θ) / (Real.cos θ) ^ p := by
    rw [re_cpow_of_re_pos hz_pos, eq_inv_of_mul_eq_one_left hnorm_cos,
      Real.inv_rpow hcos_pos.le, div_eq_mul_inv, mul_comm]
  let φ : ℝ → ℝ := fun t ↦
    Real.cos (p * t) / (Real.cos t) ^ p - 1 - (1 / Real.pi) * p * (1 - p) * t ^ 2
  have hφ_deriv : ∀ t ∈ Set.Ico (0 : ℝ) (Real.pi / 2),
      HasDerivAt φ (p * Real.sin ((1 - p) * t) / (Real.cos t) ^ (p + 1) -
        (2 / Real.pi) * p * (1 - p) * t) t := by
    intro t ht
    have hct : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.cos (p * s)) (-Real.sin (p * t) * p) t := by
      simpa using ((hasDerivAt_id t).const_mul p).cos
    have h2 : HasDerivAt (fun s : ℝ ↦ (Real.cos s) ^ p)
        (p * (Real.cos t) ^ (p - 1) * (-Real.sin t)) t := by
      convert (Real.hasDerivAt_cos t).rpow_const (Or.inl hct.ne') using 1; ring
    have h4 : HasDerivAt (fun s : ℝ ↦ (1 / Real.pi) * p * (1 - p) * s ^ 2)
        ((2 / Real.pi) * p * (1 - p) * t) t := by
      convert ((hasDerivAt_pow 2 t).const_mul ((1 / Real.pi) * p * (1 - p))) using 1; ring
    convert ((h1.div h2 (Real.rpow_pos_of_pos hct p).ne').sub_const 1).sub h4 using 1
    congr 1
    have hsin_diff : Real.sin ((1 - p) * t) =
        Real.sin t * Real.cos (p * t) - Real.cos t * Real.sin (p * t) := by
      have : (1 - p) * t = t - p * t := by ring
      rw [this, Real.sin_sub]
    have hpow_pm1 : (Real.cos t) ^ (p - 1) * Real.cos t = (Real.cos t) ^ p := by
      nth_rw 2 [← Real.rpow_one (Real.cos t)]
      rw [← Real.rpow_add hct]
      congr 1; ring
    have hpow_2p : ((Real.cos t) ^ p) ^ 2 = (Real.cos t) ^ (p + 1) * (Real.cos t) ^ (p - 1) := by
      rw [← Real.rpow_two ((Real.cos t) ^ p), ← Real.rpow_mul hct.le, ← Real.rpow_add hct]
      congr 1; ring
    rw [hsin_diff, hpow_2p,
      ← mul_div_mul_right _ _ (Real.rpow_pos_of_pos hct (p - 1)).ne']
    congr 1
    nth_rw 1 [← hpow_pm1]
    ring
  have hφ_mono : MonotoneOn φ (Set.Ico (0 : ℝ) (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 (Real.pi / 2))
    · exact fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ico] at ht
      exact (hφ_deriv t ⟨ht.1.le, ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ico] at ht
      rw [(hφ_deriv t ⟨ht.1.le, ht.2⟩).deriv]
      have h1mp : 0 < 1 - p := by linarith
      have hsin : (2 / Real.pi) * ((1 - p) * t) ≤ Real.sin ((1 - p) * t) :=
        Real.mul_le_sin (mul_nonneg h1mp.le ht.1.le) (by nlinarith [ht.1, ht.2, Real.pi_pos])
      have hct_pos : 0 < Real.cos t :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
      have hpow_le : (Real.cos t) ^ (p + 1) ≤ 1 :=
        Real.rpow_le_one hct_pos.le (Real.cos_le_one t) (by linarith)
      have hpow_pos : 0 < (Real.cos t) ^ (p + 1) := Real.rpow_pos_of_pos hct_pos (p + 1)
      have hsin_nonneg : 0 ≤ p * Real.sin ((1 - p) * t) :=
        mul_nonneg hp0.le (le_trans (mul_nonneg (by positivity) (mul_nonneg h1mp.le ht.1.le)) hsin)
      have hfrac : p * Real.sin ((1 - p) * t) ≤
          p * Real.sin ((1 - p) * t) / (Real.cos t) ^ (p + 1) :=
        (le_div_iff₀ hpow_pos).mpr
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow_le hsin_nonneg)
      nlinarith
  have hφ_nonneg : 0 ≤ φ |θ| := by
    have h0 : φ 0 = 0 := by simp [φ]
    rw [← h0]
    exact hφ_mono ⟨le_rfl, half_pos Real.pi_pos⟩ ⟨abs_nonneg θ, hθ_abs⟩ (abs_nonneg θ)
  have hφ_even : φ |θ| = φ θ := by
    have hcos_p : Real.cos (p * |θ|) = Real.cos (p * θ) := by
      rcases le_total 0 θ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
    simp only [φ, hcos_p, Real.cos_abs, sq_abs]
  rw [hφ_even] at hφ_nonneg
  rw [hre_cpow]
  simp only [φ] at hφ_nonneg
  linarith

private lemma re_phaseRemainder_ge {p : ℝ} (hp12 : 1 / 2 < p) (hp34 : p ≤ 3 / 4) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (u : ℝ) :
    min (u ^ 2 / (2 * Real.pi))
      (min (Real.cos (3 * Real.pi / 8) / (4 * Real.pi))
        (Real.cos (3 * Real.pi / 8) / (2 * p * (1 - p))) * |u| ^ p) ≤
      (phaseRemainder p δ u).re := by
  have hp0 : 0 < p := by linarith
  have h1mp : 0 < 1 - p := by linarith
  have hden : 0 < p * (1 - p) * δ ^ 2 := by positivity
  have hre_eq : (phaseRemainder p δ u).re =
      ((((1 : ℂ) + ((δ * u : ℝ) : ℂ) * Complex.I) ^ (p : ℂ)).re - 1) / (p * (1 - p) * δ ^ 2) := by
    simp only [phaseRemainder, Complex.div_ofReal_re, Complex.sub_re, Complex.one_re,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hre_eq]
  set w : ℝ := δ * u
  set z : ℂ := (1 : ℂ) + (w : ℂ) * Complex.I
  have hz_pos : 0 < z.re := by simp [z]
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz_pos; exact lt_irrefl 0 hz_pos
  have harg_ge_sin : |w| / ‖z‖ ≤ |z.arg| := by
    have h1 : |Real.sin z.arg| ≤ |z.arg| := Real.abs_sin_le_abs
    rw [Complex.sin_arg z, show z.im = w by simp [z], abs_div, abs_norm] at h1
    exact h1
  have hnorm_le : ‖z‖ ≤ Real.sqrt (1 + w ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply]
    have : z.re * z.re + z.im * z.im = 1 + w ^ 2 := by simp [z]; ring
    rw [this]
  have hnum : (1 / Real.pi) * p * (1 - p) * z.arg ^ 2 ≤ (z ^ (p : ℂ)).re - 1 :=
    re_cpow_one_add_mul_I_sub_one_ge hp0 hp34 w
  by_cases hw : |w| ≤ 1
  · refine min_le_of_left_le ?_
    have hnorm_sqrt2 : ‖z‖ ≤ Real.sqrt 2 :=
      hnorm_le.trans (Real.sqrt_le_sqrt (by rw [← sq_abs]; nlinarith [abs_nonneg w]))
    have harg_sq : w ^ 2 / 2 ≤ z.arg ^ 2 := by
      have h1 : |(|w| / Real.sqrt 2)| ≤ |z.arg| := by
        rw [abs_of_nonneg (div_nonneg (abs_nonneg w) (Real.sqrt_nonneg 2))]
        exact (div_le_div_of_nonneg_left (abs_nonneg w) (norm_pos_iff.mpr hz_ne) hnorm_sqrt2).trans
          harg_ge_sin
      have hsq := sq_le_sq.mpr h1
      rwa [div_pow, sq_abs, Real.sq_sqrt (by positivity)] at hsq
    have hnum2 : (1 / Real.pi) * p * (1 - p) * (δ ^ 2 * u ^ 2 / 2) ≤ (z ^ (p : ℂ)).re - 1 := by
      have hw_eq : w ^ 2 = δ ^ 2 * u ^ 2 := by simp [w, mul_pow]
      rw [← hw_eq]
      exact (mul_le_mul_of_nonneg_left harg_sq (by positivity)).trans hnum
    rw [div_le_div_iff₀ (by positivity) hden]
    have hpi_mul : (1 / Real.pi * p * (1 - p) * (δ ^ 2 * u ^ 2 / 2)) * (2 * Real.pi) =
        u ^ 2 * (p * (1 - p) * δ ^ 2) := by
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi_ne]
    nlinarith [Real.pi_pos]
  · push Not at hw
    refine min_le_of_right_le ?_
    have hcos_pos : 0 < Real.cos (3 * Real.pi / 8) := cos_three_pi_div_eight_pos
    let c₁ : ℝ := min (Real.cos (3 * Real.pi / 8) / (4 * Real.pi))
      (Real.cos (3 * Real.pi / 8) / (2 * p * (1 - p)))
    have hnum_ge : c₁ * (p * (1 - p)) * |w| ^ p ≤ (z ^ (p : ℂ)).re - 1 := by
      by_cases hbig : 2 ≤ Real.cos (3 * Real.pi / 8) * |w| ^ p
      · have hre_ge : Real.cos (3 * Real.pi / 8) * |w| ^ p ≤ (z ^ (p : ℂ)).re := by
          have hw_norm : |w| ^ p ≤ ‖z‖ ^ p := by
            apply Real.rpow_le_rpow (abs_nonneg w) _ hp0.le
            have hw_im : w = z.im := by simp [z]
            rw [hw_im]
            exact Complex.abs_im_le_norm z
          calc
            Real.cos (3 * Real.pi / 8) * |w| ^ p ≤ Real.cos (3 * Real.pi / 8) * ‖z‖ ^ p :=
              mul_le_mul_of_nonneg_left hw_norm hcos_pos.le
            _ ≤ ‖z‖ ^ p * Real.cos (p * z.arg) := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left
                (cos_mul_arg_ge_of_re_pos hz_pos hp0.le hp34) (Real.rpow_nonneg (norm_nonneg z) _)
            _ = (z ^ (p : ℂ)).re := (re_cpow_of_re_pos hz_pos p).symm
        have hc1_le : c₁ * (p * (1 - p)) ≤ Real.cos (3 * Real.pi / 8) / 2 := by
          have h2 : c₁ * (p * (1 - p)) ≤
              (Real.cos (3 * Real.pi / 8) / (2 * p * (1 - p))) * (p * (1 - p)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          have h3 : (Real.cos (3 * Real.pi / 8) / (2 * p * (1 - p))) * (p * (1 - p)) =
              Real.cos (3 * Real.pi / 8) / 2 := by field_simp [hp0.ne', h1mp.ne']
          linarith
        have hmul_le : c₁ * (p * (1 - p)) * |w| ^ p ≤ (Real.cos (3 * Real.pi / 8) / 2) * |w| ^ p :=
          mul_le_mul_of_nonneg_right hc1_le (Real.rpow_nonneg (abs_nonneg w) _)
        linarith
      · push Not at hbig
        have harg_sq : (1 : ℝ) / 2 ≤ z.arg ^ 2 := by
          have hnorm_le_w : ‖z‖ ≤ Real.sqrt 2 * |w| := by
            calc
              ‖z‖ ≤ Real.sqrt (1 + w ^ 2) := hnorm_le
              _ ≤ Real.sqrt (2 * w ^ 2) :=
                Real.sqrt_le_sqrt (by rw [← sq_abs]; nlinarith)
              _ = Real.sqrt 2 * |w| := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
          have h1 : |1 / Real.sqrt 2| ≤ |z.arg| := by
            rw [abs_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg 2))]
            calc
              1 / Real.sqrt 2 = |w| / (Real.sqrt 2 * |w|) := by
                field_simp [(by linarith : |w| ≠ 0)]
              _ ≤ |w| / ‖z‖ :=
                div_le_div_of_nonneg_left (abs_nonneg w) (norm_pos_iff.mpr hz_ne) hnorm_le_w
              _ ≤ |z.arg| := harg_ge_sin
          have hsq := sq_le_sq.mpr h1
          rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at hsq
        have hnum2 : p * (1 - p) / (2 * Real.pi) ≤ (z ^ (p : ℂ)).re - 1 := by
          have hrew : p * (1 - p) / (2 * Real.pi) =
              (1 / Real.pi) * p * (1 - p) * ((1 : ℝ) / 2) := by ring
          rw [hrew]
          exact (mul_le_mul_of_nonneg_left harg_sq (by positivity)).trans hnum
        calc
          c₁ * (p * (1 - p)) * |w| ^ p
            ≤ (Real.cos (3 * Real.pi / 8) / (4 * Real.pi)) * (p * (1 - p)) * |w| ^ p :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
                (Real.rpow_nonneg (abs_nonneg w) _)
          _ = (p * (1 - p) / (4 * Real.pi)) * (Real.cos (3 * Real.pi / 8) * |w| ^ p) := by ring
          _ ≤ (p * (1 - p) / (4 * Real.pi)) * 2 :=
              mul_le_mul_of_nonneg_left hbig.le (by positivity)
          _ = p * (1 - p) / (2 * Real.pi) := by ring
          _ ≤ (z ^ (p : ℂ)).re - 1 := hnum2
    have hw_rpow : |w| ^ p = δ ^ p * |u| ^ p := by
      simp only [w, abs_mul, abs_of_pos hδ0]; exact Real.mul_rpow hδ0.le (abs_nonneg u)
    have hδ_pow : 1 ≤ δ ^ (p - 2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1 (by linarith)
    have hδ_split : δ ^ p / δ ^ 2 = δ ^ (p - 2) := by
      rw [← Real.rpow_two δ, ← Real.rpow_sub hδ0]
    rw [le_div_iff₀ hden]
    calc
      c₁ * |u| ^ p * (p * (1 - p) * δ ^ 2)
        = (c₁ * |u| ^ p * (p * (1 - p)) * δ ^ 2) * 1 := by ring
      _ ≤ (c₁ * |u| ^ p * (p * (1 - p)) * δ ^ 2) * δ ^ (p - 2) :=
          mul_le_mul_of_nonneg_left hδ_pow
            (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
              (Real.rpow_nonneg (abs_nonneg u) _)) (by positivity)) (pow_nonneg hδ0.le 2))
      _ = c₁ * (p * (1 - p)) * |w| ^ p := by
          rw [hw_rpow, ← hδ_split]
          have hδ2_ne : δ ^ 2 ≠ 0 := (pow_pos hδ0 2).ne'
          field_simp [hδ2_ne]
      _ ≤ (z ^ (p : ℂ)).re - 1 := hnum_ge

private lemma tendsto_scaled_gaussian_integral {p : ℝ} (hp12 : 1 / 2 < p) (hp34 : p ≤ 3 / 4) :
    Tendsto (fun δ : ℝ ↦ ∫ u : ℝ, (Complex.exp (-phaseRemainder p δ u)).re)
      (𝓝[>] 0) (𝓝 (Real.sqrt (2 * Real.pi))) := by
  let c₂ : ℝ := min (Real.cos (3 * Real.pi / 8) / (4 * Real.pi))
    (Real.cos (3 * Real.pi / 8) / (2 * p * (1 - p)))
  have hc₂ : 0 < c₂ := lt_min
    (div_pos cos_three_pi_div_eight_pos (by positivity))
    (div_pos cos_three_pi_div_eight_pos (by nlinarith))
  let bound : ℝ → ℝ := fun u ↦ Real.exp (-u ^ 2 / (2 * Real.pi)) + Real.exp (-c₂ * |u| ^ p)
  have hbound_int : Integrable bound := by
    have h1 : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2 / (2 * Real.pi))) := by
      convert integrable_exp_neg_mul_sq (show 0 < 1 / (2 * Real.pi) by positivity) using 2
      ring_nf
    exact h1.add (integrable_exp_neg_mul_abs_rpow hc₂ hp12.le)
  have hgauss : (∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * u ^ 2)) = Real.sqrt (2 * Real.pi) := by
    rw [integral_gaussian (1 / 2 : ℝ)]; congr 1; field_simp
  rw [← hgauss]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ _
    have hline : Continuous (fun u : ℝ ↦ (1 : ℂ) + ((δ * u : ℝ) : ℂ) * Complex.I) :=
      continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
    have hcpow : Continuous (fun u : ℝ ↦
        ((1 : ℂ) + ((δ * u : ℝ) : ℂ) * Complex.I) ^ (p : ℂ)) :=
      hline.cpow continuous_const
        (fun u ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))
    have hlin : Continuous (fun u : ℝ ↦ (p : ℂ) * ((δ * u : ℝ) : ℂ) * Complex.I) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id))).mul continuous_const
    have hrem : Continuous (fun u : ℝ ↦ phaseRemainder p δ u) := by
      simp only [phaseRemainder]; exact ((hcpow.sub continuous_const).sub hlin).div_const _
    exact (Complex.continuous_re.comp (Complex.continuous_exp.comp hrem.neg)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
    refine Filter.Eventually.of_forall fun u ↦ ?_
    rw [Real.norm_eq_abs]
    have hle1 : |(Complex.exp (-phaseRemainder p δ u)).re| ≤
        Real.exp (-(phaseRemainder p δ u).re) :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [Complex.norm_exp, Complex.neg_re])
    have hmin := re_phaseRemainder_ge hp12 hp34 hδ.1 hδ.2.le u
    calc
      |(Complex.exp (-phaseRemainder p δ u)).re| ≤ Real.exp (-(phaseRemainder p δ u).re) := hle1
      _ ≤ Real.exp (-min (u ^ 2 / (2 * Real.pi)) (c₂ * |u| ^ p)) :=
        Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp (-u ^ 2 / (2 * Real.pi)) + Real.exp (-c₂ * |u| ^ p) := by
        rcases le_total (u ^ 2 / (2 * Real.pi)) (c₂ * |u| ^ p) with h | h
        · rw [min_eq_left h, show -(u ^ 2 / (2 * Real.pi)) = -u ^ 2 / (2 * Real.pi) by ring]
          linarith [Real.exp_pos (-c₂ * |u| ^ p)]
        · rw [min_eq_right h, show -(c₂ * |u| ^ p) = -c₂ * |u| ^ p by ring]
          linarith [Real.exp_pos (-u ^ 2 / (2 * Real.pi))]
  · refine Filter.Eventually.of_forall fun u ↦ ?_
    have hlim := tendsto_phaseRemainder_zero (by linarith : 0 < p) (by linarith : p < 1) u
    have hcont : Continuous (fun z : ℂ ↦ (Complex.exp (-z)).re) :=
      Complex.continuous_re.comp (Complex.continuous_exp.comp continuous_neg)
    have hres := hcont.continuousAt.tendsto.comp hlim
    have hval : (Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ))).re = Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]; congr 1; ring
    rwa [hval] at hres

/-- Short-time ($T \to 0^+$) asymptotic tail of the blowup-time probability distribution
$\mathcal{P}(T, n) \simeq \mu_n \kappa_n T^{-(3n - 1)/(2(n - 1))}
\exp(-\beta_n T^{-(n + 1)/(n - 1)})$ for every integer $n \ge 2$ and every Bromwich abscissa
$\gamma > 0$. -/
theorem tendsto_blowupPDF_shortTime {n : ℕ} (hn : 2 ≤ n) {γ : ℝ} (hγ : 0 < γ) :
    Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ))
      (fun T ↦ bromwichInverseLaplace (complexMatchedZeroGenerating n) γ T)
      (fun T ↦ multiplicityConst n * kappaConst n *
        T ^ (-((3 * (n : ℝ) - 1) / (2 * ((n : ℝ) - 1)))) *
        Real.exp (-betaConst n * T ^ (-(((n : ℝ) + 1) / ((n : ℝ) - 1))))) := by
  have hμ : multiplicityConst n ≠ 0 := (multiplicityConst_pos n).ne'
  let rhs : ℝ → ℝ := fun T ↦ multiplicityConst n * kappaConst n *
    T ^ (-((3 * (n : ℝ) - 1) / (2 * ((n : ℝ) - 1)))) *
    Real.exp (-betaConst n * T ^ (-(((n : ℝ) + 1) / ((n : ℝ) - 1))))
  have hrhs_ne : ∀ᶠ T in 𝓝[>] (0 : ℝ), rhs T ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with T hT
    have hκ : multiplicityConst n * kappaConst n ≠ 0 := mul_ne_zero hμ (kappaConst_pos hn).ne'
    exact mul_ne_zero (mul_ne_zero hκ (Real.rpow_pos_of_pos hT _).ne') (Real.exp_pos _).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hrhs_ne]
  have h_int_lim : Tendsto (fun T : ℝ ↦
      ∫ u : ℝ, (Complex.exp (-phaseRemainder (matchedExponent n) (saddleRatio n T) u)).re)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (2 * Real.pi))) :=
    (tendsto_scaled_gaussian_integral (matchedExponent_gt_half hn)
      (matchedExponent_le_three_quarters hn)).comp (tendsto_saddleRatio_zero hn)
  have h_quot_lim : Tendsto (fun T : ℝ ↦
      (∫ u : ℝ, (Complex.exp (-phaseRemainder (matchedExponent n) (saddleRatio n T) u)).re) /
        Real.sqrt (2 * Real.pi)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hne : Real.sqrt 2 * Real.sqrt Real.pi ≠ 0 := by positivity
    simpa [div_self hne] using h_int_lim.div_const (Real.sqrt (2 * Real.pi))
  refine h_quot_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  simp only [Pi.div_apply, rhs]
  rw [bromwich_complexMatchedZeroGenerating_eq_saddle hn hγ hT,
    bromwich_saddle_eq_scaled_integral hn hT, ← saddlePrefactor_eq_mul_kappa hn hT]
  have hσ : saddleWidth n T ≠ 0 := (saddleWidth_pos hn hT).ne'
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp : Real.exp (-betaConst n * T ^ (-(((n : ℝ) + 1) / ((n : ℝ) - 1)))) ≠ 0 :=
    (Real.exp_pos _).ne'
  field_simp [hμ, hσ, h2, hpi, h2pi, hexp]

end Papers.arxiv_2509_01252
