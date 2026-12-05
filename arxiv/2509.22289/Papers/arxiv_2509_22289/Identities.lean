module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Nagai, "Beyond the Euler--Mascheroni
   Constant: A Family of Functionals", arXiv:2509.22289 (v1), https://arxiv.org/abs/2509.22289.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22289.Defs
public import Papers.arxiv_2509_22289.TrigSeries

import PaperLib.Analysis.SpecialFunctions.TangentSeries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integral Representation, Differential Form, and Ladder Relation

This module formalizes the three core Section 2 identities of `arXiv:2509.22289v1` on $(0, 1)$:

1. **Proposition 2.1 (Integral representation, sign-corrected)**: for $n \ge 1$ and $0 < x < 1$,
   $$g_n(x) = -H_n + \log(2\pi x) - n \int_0^1 (1 - u)^{n-1} \log(2\sin(\pi x u))\,du.$$
2. **Proposition 2.3 (Differential form, sign-corrected)**: for $n \ge 1$ and $0 < x < 1$,
   $$x\,g_n'(x) = 2 n! \sum_{m=1}^{\infty} \frac{(2m)!}{(2m+n)!} \mathrm{Re}\,\zeta(2m)\,x^{2m}
     = 1 - n \int_0^1 (1 - u)^{n-1} \pi x u \cot(\pi x u)\,du.$$
3. **Proposition 2.4 (Ladder in $n$, sign-corrected)**: for $n \ge 1$ and $0 < x < 1$,
   $$g_{n+1}(x) - g_n(x) = -\frac{1}{n+1}
     - \int_0^1 \bigl[(n+1)(1 - u)^n - n(1 - u)^{n-1}\bigr] \log(2\sin(\pi x u))\,du.$$

## Main declarations

* `Papers.arxiv_2509_22289.intervalIntegrable_one_sub_pow_mul_log_two_sin`,
  `Papers.arxiv_2509_22289.g_eq_integral`, `Papers.arxiv_2509_22289.gPaperIntegral_eq`:
  integrability and sign-corrected Proposition 2.1.
* `Papers.arxiv_2509_22289.hasDerivAt_g`, `Papers.arxiv_2509_22289.deriv_g_eq`,
  `Papers.arxiv_2509_22289.x_mul_deriv_g_eq_series`,
  `Papers.arxiv_2509_22289.x_mul_deriv_g_eq_integral`: termwise differentiability and
  sign-corrected Proposition 2.3.
* `Papers.arxiv_2509_22289.g_succ_sub_g_series`,
  `Papers.arxiv_2509_22289.g_succ_sub_g_integral`: series and integral ladder relations
  (sign-corrected Proposition 2.4).

## Source correspondence

* `backup00_beyond_gamma_v1.0.tex` (`arXiv:2509.22289v1`):
  - Proposition 2.1 (Integral representation): `g_eq_integral`, `gPaperIntegral_eq`.
  - Proposition 2.3 (Differential form): `hasDerivAt_g`, `deriv_g_eq`,
    `x_mul_deriv_g_eq_series`, `x_mul_deriv_g_eq_integral`.
  - Proposition 2.4 (Ladder in $n$): `g_succ_sub_g_series`, `g_succ_sub_g_integral`.

## Formalization Notes

* In `arXiv:2509.22289v1`, Propositions 2.1 and 2.4 have a reversed sign on the leading
  $-H_n + \log(2\pi x)$ and $-1/(n+1)$ terms (writing $+H_n - \log(2\pi x)$ and $+1/(n+1)$) and
  omit the domain condition $0 < x < 1$, while Proposition 2.3 carries an extraneous $-1$ term on
  both right-hand expressions. Counterexamples are formalized in `Papers.arxiv-2509.22289.Errata`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Asymptotics Nat Topology

namespace Papers.arxiv_2509_22289

/-! ### Proposition 2.1: Integral representation -/

private lemma continuousOn_log_sinc_mul {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ContinuousOn (fun u : ℝ ↦ Real.log (Real.sinc (Real.pi * x * u))) (Set.Icc 0 1) := by
  refine ContinuousOn.log
    ((Real.continuous_sinc.comp
      (by fun_prop : Continuous fun u : ℝ ↦ Real.pi * x * u)).continuousOn)
    fun u hu ↦ ?_
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
    have hpixu_pos : 0 < Real.pi * x * u := mul_pos (mul_pos Real.pi_pos hx0) hu_pos
    have hpixu_lt : Real.pi * x * u < Real.pi := by
      calc Real.pi * x * u ≤ Real.pi * x * 1 :=
            mul_le_mul_of_nonneg_left hu.2 (mul_pos Real.pi_pos hx0).le
        _ = Real.pi * x := mul_one _
        _ < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hx1
    rw [Real.sinc_of_ne_zero hpixu_pos.ne']
    exact (div_pos (Real.sin_pos_of_pos_of_lt_pi hpixu_pos hpixu_lt) hpixu_pos).ne'

/-- Interval integrability of $u \mapsto (1 - u)^{n-1} \log(2\sin(\pi x u))$ on $[0, 1]$ for
$0 < x < 1$. -/
theorem intervalIntegrable_one_sub_pow_mul_log_two_sin (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) ^ (n - 1) * Real.log (2 * Real.sin (Real.pi * x * u)))
      volume 0 1 := by
  have hint1 : IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) ^ (n - 1) * Real.log (2 * Real.pi * x)) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦
      (1 - u) ^ (n - 1) * Real.log (2 * Real.pi * x)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) ^ (n - 1) * Real.log u) volume 0 1 :=
    intervalIntegrable_one_sub_pow_mul_log n
  have hint3 : IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) ^ (n - 1) * Real.log (Real.sinc (Real.pi * x * u))) volume 0 1 := by
    have hcont3 : ContinuousOn
        (fun u : ℝ ↦ (1 - u) ^ (n - 1) * Real.log (Real.sinc (Real.pi * x * u))) (Set.Icc 0 1) :=
      (by fun_prop : Continuous fun u : ℝ ↦ (1 - u) ^ (n - 1)).continuousOn.mul
        (continuousOn_log_sinc_mul hx0 hx1)
    exact (Set.uIcc_of_le (zero_le_one (α := ℝ)) ▸ hcont3).intervalIntegrable
  refine ((hint1.add hint2).add hint3).congr_ae ?_
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc,
    uIoc_of_le zero_le_one]
  refine ae_of_all _ fun u hu ↦ ?_
  have hpix_pos : 0 < Real.pi * x := mul_pos Real.pi_pos hx0
  have hpixu_pos : 0 < Real.pi * x * u := mul_pos hpix_pos hu.1
  have hpixu_lt : Real.pi * x * u < Real.pi := by
    calc Real.pi * x * u ≤ Real.pi * x * 1 := mul_le_mul_of_nonneg_left hu.2 hpix_pos.le
      _ = Real.pi * x := mul_one _
      _ < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hx1
  have hsin_pos : 0 < Real.sin (Real.pi * x * u) :=
    Real.sin_pos_of_pos_of_lt_pi hpixu_pos hpixu_lt
  rw [Real.sinc_of_ne_zero hpixu_pos.ne',
    Real.log_div hsin_pos.ne' hpixu_pos.ne',
    Real.log_mul two_ne_zero hsin_pos.ne',
    Real.log_mul (by positivity : (2 * Real.pi) ≠ 0) hx0.ne',
    Real.log_mul two_ne_zero Real.pi_ne_zero,
    Real.log_mul hpix_pos.ne' hu.1.ne',
    Real.log_mul Real.pi_ne_zero hx0.ne']
  ring

private lemma riemannZeta_two_mul_add_one_nonneg (m : ℕ) :
    0 ≤ (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re :=
  (Real.riemannZeta_re_pos_of_one_lt
    (by exact_mod_cast (by omega : 1 < 2 * (m + 1)) :
      (1 : ℝ) < ((2 * (m + 1) : ℕ) : ℝ))).le

private lemma riemannZeta_two_mul_add_one_le (m : ℕ) :
    (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re ≤ Real.pi ^ 2 / 6 :=
  Real.riemannZeta_two_mul_nat_le_two (by omega)

private lemma integral_one_sub_pow_mul_log_sinc {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    (n : ℝ) * ∫ u in (0 : ℝ)..1, (1 - u) ^ (n - 1) * Real.log (Real.sinc (Real.pi * x * u)) =
      -g n x := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let F : ℕ → ℝ → ℝ := fun m u ↦
    -(1 - u) ^ (n - 1) *
      ((riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re / ((m : ℝ) + 1) *
        (x * u) ^ (2 * (m + 1)))
  have hF_int : ∀ m : ℕ, Integrable (F m) μ := fun m ↦
    (by fun_prop : Continuous (F m)).integrableOn_Ioc
  have hF_bound : ∀ m : ℕ, ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      ‖F m u‖ ≤ (Real.pi ^ 2 / 6) * (x ^ 2) ^ (m + 1) := by
    intro m u hu
    have h1u_nn : 0 ≤ 1 - u := by linarith [hu.2]
    have h1u_le : (1 - u) ^ (n - 1) ≤ 1 := pow_le_one₀ h1u_nn (by linarith [hu.1])
    have hz_nn : 0 ≤ (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re :=
      riemannZeta_two_mul_add_one_nonneg m
    have hz_le : (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re ≤ Real.pi ^ 2 / 6 :=
      riemannZeta_two_mul_add_one_le m
    have hm1_ge : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hxu_nn : 0 ≤ x * u := mul_nonneg hx0.le hu.1.le
    have hxu_pow : (x * u) ^ (2 * (m + 1)) ≤ (x ^ 2) ^ (m + 1) := by
      rw [mul_pow, pow_mul]
      have hu_pow : u ^ (2 * (m + 1)) ≤ 1 := pow_le_one₀ hu.1.le hu.2
      exact mul_le_of_le_one_right (pow_nonneg (sq_nonneg x) _) hu_pow
    have hdiv_nn : 0 ≤ (riemannZeta ↑(2 * (m + 1))).re / ((m : ℝ) + 1) :=
      div_nonneg hz_nn (by positivity)
    dsimp [F]
    rw [abs_mul, abs_neg, abs_of_nonneg (pow_nonneg h1u_nn _),
      abs_mul, abs_of_nonneg hdiv_nn,
      abs_of_nonneg (pow_nonneg hxu_nn _)]
    have hdiv_le : (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re / ((m : ℝ) + 1) ≤ Real.pi ^ 2 / 6 :=
      (div_le_self hz_nn hm1_ge).trans hz_le
    have hprod_le :
        (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re / ((m : ℝ) + 1) * (x * u) ^ (2 * (m + 1)) ≤
          (Real.pi ^ 2 / 6) * (x ^ 2) ^ (m + 1) :=
      mul_le_mul hdiv_le hxu_pow (pow_nonneg hxu_nn _) (by positivity)
    calc (1 - u) ^ (n - 1) *
          ((riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re / ((m : ℝ) + 1) *
            (x * u) ^ (2 * (m + 1)))
        ≤ 1 * ((Real.pi ^ 2 / 6) * (x ^ 2) ^ (m + 1)) :=
          mul_le_mul h1u_le hprod_le
            (mul_nonneg (div_nonneg hz_nn (by positivity)) (pow_nonneg hxu_nn _)) zero_le_one
      _ = (Real.pi ^ 2 / 6) * (x ^ 2) ^ (m + 1) := one_mul _
  have hF_sum : Summable fun m : ℕ ↦ ∫ u, ‖F m u‖ ∂μ := by
    have hgeom : Summable fun m : ℕ ↦ (Real.pi ^ 2 / 6) * (x ^ 2) ^ (m + 1) := by
      refine ((summable_geometric_of_lt_one (sq_nonneg x) (by nlinarith)).comp_injective
        (add_left_injective 1)).mul_left _
    refine hgeom.of_nonneg_of_le (fun m ↦ integral_nonneg fun u ↦ norm_nonneg _) fun m ↦ ?_
    have hle := setIntegral_mono_on (hF_int m).norm (integrableOn_const (hs := by simp))
      measurableSet_Ioc (hF_bound m)
    simpa [μ] using hle
  have htsum_eq : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (∑' m : ℕ, F m u) = (1 - u) ^ (n - 1) * Real.log (Real.sinc (Real.pi * x * u)) := by
    intro u hu
    have hxu0 : 0 < x * u := mul_pos hx0 hu.1
    have hxu1 : x * u < 1 := by nlinarith [hu.2]
    have hpixu0 : 0 < Real.pi * x * u := mul_pos (mul_pos Real.pi_pos hx0) hu.1
    have hsinc : Real.sinc (Real.pi * x * u) =
        Real.sin (Real.pi * (x * u)) / (Real.pi * (x * u)) := by
      rw [Real.sinc_of_ne_zero hpixu0.ne', mul_assoc]
    have hs := (hasSum_zeta_div_mul_pow_log_sin hxu0 hxu1).neg.mul_left ((1 - u) ^ (n - 1))
    rw [hsinc, ← neg_neg (Real.log _), ← hs.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    dsimp [F]; ring
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hint_congr : (∫ u in Set.Ioc (0 : ℝ) 1,
      (1 - u) ^ (n - 1) * Real.log (Real.sinc (Real.pi * x * u))) =
      ∫ u, (∑' m : ℕ, F m u) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ (htsum_eq u hu).symm
  rw [hint_congr, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum,
    g_def, ← tsum_mul_left, ← tsum_mul_left, ← tsum_neg]
  refine tsum_congr fun m ↦ ?_
  have hint_m : (∫ u, F m u ∂μ) =
      -((riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re / ((m : ℝ) + 1) * x ^ (2 * (m + 1))) *
        ∫ u in (0 : ℝ)..1, (1 - u) ^ (n - 1) * u ^ (2 * (m + 1)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp [F]; rw [mul_pow]; ring
  rw [hint_m, integral_one_sub_pow_mul_pow hn (2 * (m + 1))]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hfac_ne : ((2 * (m + 1) + n).factorial : ℝ) ≠ 0 := by positivity
  have hn_fac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.factorial_succ, Nat.succ_sub_one, Nat.cast_mul]
  rw [hn_fac, Nat.cast_mul]
  push_cast
  field_simp [hn_ne, hm1_ne, hfac_ne]

/-- Proposition 2.1 of `arXiv:2509.22289v1` (sign-corrected): for every $n \ge 1$ and
$0 < x < 1$,
$$g_n(x) = -H_n + \log(2\pi x) - n \int_0^1 (1 - u)^{n-1} \log(2\sin(\pi x u))\,du.$$ -/
theorem g_eq_integral {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    g n x = -(harmonic n : ℝ) + Real.log (2 * Real.pi * x) -
      (n : ℝ) * ∫ u in (0 : ℝ)..1,
        (1 - u) ^ (n - 1) * Real.log (2 * Real.sin (Real.pi * x * u)) := by
  have hint1 : IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) ^ (n - 1) * Real.log (2 * Real.pi * x)) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦
      (1 - u) ^ (n - 1) * Real.log (2 * Real.pi * x)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) ^ (n - 1) * Real.log u) volume 0 1 :=
    intervalIntegrable_one_sub_pow_mul_log n
  have hint3 : IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) ^ (n - 1) * Real.log (Real.sinc (Real.pi * x * u))) volume 0 1 := by
    have hcont3 : ContinuousOn
        (fun u : ℝ ↦ (1 - u) ^ (n - 1) * Real.log (Real.sinc (Real.pi * x * u))) (Set.Icc 0 1) :=
      (by fun_prop : Continuous fun u : ℝ ↦ (1 - u) ^ (n - 1)).continuousOn.mul
        (continuousOn_log_sinc_mul hx0 hx1)
    exact (Set.uIcc_of_le (zero_le_one (α := ℝ)) ▸ hcont3).intervalIntegrable
  have hcongr :
      (∫ u in (0 : ℝ)..1, (1 - u) ^ (n - 1) * Real.log (2 * Real.sin (Real.pi * x * u))) =
        ∫ u in (0 : ℝ)..1,
          ((1 - u) ^ (n - 1) * Real.log (2 * Real.pi * x) +
            (1 - u) ^ (n - 1) * Real.log u) +
            (1 - u) ^ (n - 1) * Real.log (Real.sinc (Real.pi * x * u)) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    refine ae_of_all _ fun u hu ↦ ?_
    have hpix_pos : 0 < Real.pi * x := mul_pos Real.pi_pos hx0
    have hpixu_pos : 0 < Real.pi * x * u := mul_pos hpix_pos hu.1
    have hpixu_lt : Real.pi * x * u < Real.pi := by
      calc Real.pi * x * u ≤ Real.pi * x * 1 := mul_le_mul_of_nonneg_left hu.2 hpix_pos.le
        _ = Real.pi * x := mul_one _
        _ < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hx1
    have hsin_pos : 0 < Real.sin (Real.pi * x * u) :=
      Real.sin_pos_of_pos_of_lt_pi hpixu_pos hpixu_lt
    rw [Real.sinc_of_ne_zero hpixu_pos.ne',
      Real.log_div hsin_pos.ne' hpixu_pos.ne',
      Real.log_mul two_ne_zero hsin_pos.ne',
      Real.log_mul (by positivity : (2 * Real.pi) ≠ 0) hx0.ne',
      Real.log_mul two_ne_zero Real.pi_ne_zero,
      Real.log_mul hpix_pos.ne' hu.1.ne',
      Real.log_mul Real.pi_ne_zero hx0.ne']
    ring
  have h1 : (n : ℝ) * ∫ u in (0 : ℝ)..1, (1 - u) ^ (n - 1) * Real.log (2 * Real.pi * x) =
      Real.log (2 * Real.pi * x) := by
    have hbeta := integral_one_sub_pow_mul_pow hn 0
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.zero_add] at hbeta
    rw [intervalIntegral.integral_mul_const, hbeta]
    have hn_fac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Nat.factorial_succ, Nat.succ_sub_one, Nat.cast_mul]
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [hn_fac]
    field_simp [hfac_ne]
  rw [hcongr,
    intervalIntegral.integral_add (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2,
    mul_add, mul_add, h1,
    integral_one_sub_pow_mul_log hn,
    integral_one_sub_pow_mul_log_sinc hn hx0 hx1]
  ring

/-- Comparison with the expression `gPaperIntegral` written in Proposition 2.1 of
`arXiv:2509.22289v1`: for $n \ge 1$ and $0 < x < 1$,
`gPaperIntegral n x = g n x + 2 * (H_n - log(2π x))`. -/
theorem gPaperIntegral_eq {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    gPaperIntegral n x = g n x + 2 * ((harmonic n : ℝ) - Real.log (2 * Real.pi * x)) := by
  rw [gPaperIntegral_def, g_eq_integral hn hx0 hx1]
  ring

/-! ### Proposition 2.3: Differential form -/

/-- For every $n \in \mathbb{N}$ and $|x| < 1$, `g n` is differentiable at `x` with derivative
`gDeriv n x`. -/
theorem hasDerivAt_g (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (g n) (gDeriv n x) x := by
  obtain ⟨r, hxr, hr1⟩ := exists_between hx
  have hr_pos : 0 < r := (abs_nonneg x).trans_lt hxr
  have hmajor : Summable fun k : ℕ ↦ 2 * (Real.pi ^ 2 / 6) * r ^ (2 * k + 1) := by
    have hg : Summable fun k : ℕ ↦ (r ^ 2) ^ k :=
      summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)
    refine (hg.mul_left (2 * (Real.pi ^ 2 / 6) * r)).congr fun k ↦ ?_
    rw [pow_succ r (2 * k), pow_mul r 2 k]; ring
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun k (t : ℝ) ↦
      (((2 * (k + 1)).factorial : ℝ) /
        (((k + 1 : ℝ) * ((2 * (k + 1) + n).factorial : ℝ)))) *
        (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * t ^ (2 * (k + 1)))
    (g' := fun k (t : ℝ) ↦
      2 * ((((2 * (k + 1)).factorial : ℝ) / ((2 * (k + 1) + n).factorial : ℝ)) *
        (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * t ^ (2 * k + 1)))
    (u := fun k : ℕ ↦ 2 * (Real.pi ^ 2 / 6) * r ^ (2 * k + 1))
    hmajor (isOpen_Ioo (a := -r) (b := r)) (convex_Ioo (-r) r).isPreconnected
    (fun k t _ ↦ ?_) (fun k t ht ↦ ?_) (Set.mem_Ioo.mpr ⟨by linarith, hr_pos⟩)
    (by simp) (abs_lt.mp hxr)
  · have hmul := hd.const_mul (n.factorial : ℝ)
    refine hmul.congr_deriv ?_
    rw [gDeriv_def, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k ↦ by ring
  · have hp : HasDerivAt (fun t : ℝ ↦ t ^ (2 * (k + 1)))
        (((2 * (k + 1) : ℕ) : ℝ) * t ^ (2 * k + 1)) t := by
      simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using hasDerivAt_pow (2 * (k + 1)) t
    refine (hp.const_mul _).congr_deriv ?_
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hfac : ((2 * (k + 1) + n).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hk1, hfac]
  · have hz_nn : 0 ≤ (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re :=
      (Real.riemannZeta_re_pos_of_one_lt
        (by exact_mod_cast (by omega : 1 < 2 * (k + 1)) :
          (1 : ℝ) < ((2 * (k + 1) : ℕ) : ℝ))).le
    have hz_le : (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re ≤ Real.pi ^ 2 / 6 :=
      Real.riemannZeta_two_mul_nat_le_two (by omega)
    have hfac_le : (((2 * (k + 1)).factorial : ℝ) / ((2 * (k + 1) + n).factorial : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.factorial_le (Nat.le_add_right _ _)
    have ht_abs : |t| ≤ r := (abs_lt.mpr ht).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, abs_mul, abs_mul,
      abs_of_nonneg (by positivity), abs_of_nonneg hz_nn, abs_pow]
    have h1 : (((2 * (k + 1)).factorial : ℝ) / ((2 * (k + 1) + n).factorial : ℝ)) *
        (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re ≤ Real.pi ^ 2 / 6 := by
      simpa only [one_mul] using mul_le_mul hfac_le hz_le hz_nn zero_le_one
    rw [mul_assoc (2 : ℝ) (Real.pi ^ 2 / 6)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg t) ht_abs _)
        (pow_nonneg (abs_nonneg t) _) (by positivity)) zero_le_two

/-- Derivative value `deriv (g n) x = gDeriv n x` for $|x| < 1$. -/
theorem deriv_g_eq (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    deriv (g n) x = gDeriv n x :=
  (hasDerivAt_g n hx).deriv

/-- Series identity in Proposition 2.3 of `arXiv:2509.22289v1` (without the extraneous $-1$):
for every $n \in \mathbb{N}$ and $|x| < 1$,
$$x\,g_n'(x) = 2 n! \sum_{m=1}^{\infty} \frac{(2m)!}{(2m+n)!} \mathrm{Re}\,\zeta(2m)\,x^{2m}.$$ -/
theorem x_mul_deriv_g_eq_series (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    x * deriv (g n) x =
      2 * (n.factorial : ℝ) * ∑' k : ℕ,
        (((2 * (k + 1)).factorial : ℝ) / ((2 * (k + 1) + n).factorial : ℝ)) *
          (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * (k + 1)) := by
  rw [deriv_g_eq n hx, gDeriv_def]
  have hmul : x * (2 * (n.factorial : ℝ) * ∑' k : ℕ,
        (((2 * (k + 1)).factorial : ℝ) / ((2 * (k + 1) + n).factorial : ℝ)) *
          (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * k + 1)) =
      (2 * (n.factorial : ℝ) * x) * ∑' k : ℕ,
        (((2 * (k + 1)).factorial : ℝ) / ((2 * (k + 1) + n).factorial : ℝ)) *
          (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * k + 1) := by ring
  have h1 : (2 * (n.factorial : ℝ) * x) *
      (∑' k : ℕ, (((2 * (k + 1)).factorial : ℝ) / ((2 * (k + 1) + n).factorial : ℝ)) *
        (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * k + 1)) =
      ∑' k : ℕ, (2 * (n.factorial : ℝ) * x) *
        ((((2 * (k + 1)).factorial : ℝ) / ((2 * (k + 1) + n).factorial : ℝ)) *
          (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * k + 1)) := tsum_mul_left.symm
  have h2 : (2 * (n.factorial : ℝ)) *
      (∑' k : ℕ, (((2 * (k + 1)).factorial : ℝ) / ((2 * (k + 1) + n).factorial : ℝ)) *
        (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * (k + 1))) =
      ∑' k : ℕ, (2 * (n.factorial : ℝ)) *
        ((((2 * (k + 1)).factorial : ℝ) / ((2 * (k + 1) + n).factorial : ℝ)) *
          (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * (k + 1))) := tsum_mul_left.symm
  rw [hmul, h1, h2]
  refine tsum_congr fun k ↦ ?_
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ x (2 * k + 1)]
  ring

private noncomputable def cotSeriesClamped (x u : ℝ) : ℝ :=
  ∑' m : ℕ,
    2 * (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re * (x * max 0 (min 1 u)) ^ (2 * (m + 1))

private lemma continuous_cotSeriesClamped {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Continuous (cotSeriesClamped x) := by
  refine continuous_tsum (fun m ↦ by fun_prop)
    (u := fun m : ℕ ↦ 2 * (Real.pi ^ 2 / 6) * (x ^ 2) ^ (m + 1))
    (((summable_geometric_of_lt_one (sq_nonneg x) (by nlinarith)).comp_injective
      (add_left_injective 1)).mul_left _) fun m u ↦ ?_
  have hclamp0 : 0 ≤ max 0 (min 1 u) := le_max_left 0 _
  have hclamp1 : max 0 (min 1 u) ≤ 1 := max_le zero_le_one (min_le_left 1 u)
  have hz_nn : 0 ≤ (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re :=
    riemannZeta_two_mul_add_one_nonneg m
  have hz_le : (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re ≤ Real.pi ^ 2 / 6 :=
    riemannZeta_two_mul_add_one_le m
  have hpow : (x * max 0 (min 1 u)) ^ (2 * (m + 1)) ≤ (x ^ 2) ^ (m + 1) := by
    rw [mul_pow, pow_mul]
    exact mul_le_of_le_one_right (pow_nonneg (sq_nonneg x) _) (pow_le_one₀ hclamp0 hclamp1)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hz_nn,
    abs_of_nonneg (pow_nonneg (mul_nonneg hx0.le hclamp0) _)]
  gcongr

/-- Integral identity in Proposition 2.3 of `arXiv:2509.22289v1` (with corrected constant term):
for every $n \ge 1$ and $0 < x < 1$,
$$x\,g_n'(x) = 1 - n \int_0^1 (1 - u)^{n-1} \pi x u \cot(\pi x u)\,du.$$ -/
theorem x_mul_deriv_g_eq_integral {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x * deriv (g n) x =
      1 - (n : ℝ) * ∫ u in (0 : ℝ)..1,
        (1 - u) ^ (n - 1) * (Real.pi * x * u * Real.cot (Real.pi * x * u)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let F : ℕ → ℝ → ℝ := fun m u ↦
    (1 - u) ^ (n - 1) *
      (2 * (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re * (x * u) ^ (2 * (m + 1)))
  have hF_int : ∀ m : ℕ, Integrable (F m) μ := fun m ↦
    (by fun_prop : Continuous (F m)).integrableOn_Ioc
  have hF_bound : ∀ m : ℕ, ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      ‖F m u‖ ≤ 2 * (Real.pi ^ 2 / 6) * (x ^ 2) ^ (m + 1) := by
    intro m u hu
    have h1u_nn : 0 ≤ 1 - u := by linarith [hu.2]
    have h1u_le : (1 - u) ^ (n - 1) ≤ 1 := pow_le_one₀ h1u_nn (by linarith [hu.1])
    have hz_nn : 0 ≤ (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re :=
      riemannZeta_two_mul_add_one_nonneg m
    have hz_le : (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re ≤ Real.pi ^ 2 / 6 :=
      riemannZeta_two_mul_add_one_le m
    have hxu_nn : 0 ≤ x * u := mul_nonneg hx0.le hu.1.le
    have hxu_pow : (x * u) ^ (2 * (m + 1)) ≤ (x ^ 2) ^ (m + 1) := by
      rw [mul_pow, pow_mul]
      have hu_pow : u ^ (2 * (m + 1)) ≤ 1 := pow_le_one₀ hu.1.le hu.2
      exact mul_le_of_le_one_right (pow_nonneg (sq_nonneg x) _) hu_pow
    have hz_nn' : 0 ≤ (riemannZeta ↑(2 * (m + 1))).re := hz_nn
    dsimp [F]
    rw [abs_mul, abs_of_nonneg (pow_nonneg h1u_nn _),
      abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hz_nn',
      abs_of_nonneg (pow_nonneg hxu_nn _)]
    calc (1 - u) ^ (n - 1) *
          (2 * (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re * (x * u) ^ (2 * (m + 1)))
        ≤ 1 * (2 * (Real.pi ^ 2 / 6) * (x ^ 2) ^ (m + 1)) := by gcongr
      _ = 2 * (Real.pi ^ 2 / 6) * (x ^ 2) ^ (m + 1) := one_mul _
  have hF_sum : Summable fun m : ℕ ↦ ∫ u, ‖F m u‖ ∂μ := by
    have hgeom : Summable fun m : ℕ ↦ 2 * (Real.pi ^ 2 / 6) * (x ^ 2) ^ (m + 1) := by
      refine ((summable_geometric_of_lt_one (sq_nonneg x) (by nlinarith)).comp_injective
        (add_left_injective 1)).mul_left _
    refine hgeom.of_nonneg_of_le (fun m ↦ integral_nonneg fun u ↦ norm_nonneg _) fun m ↦ ?_
    have hle := setIntegral_mono_on (hF_int m).norm (integrableOn_const (hs := by simp))
      measurableSet_Ioc (hF_bound m)
    simpa [μ] using hle
  have htsum_eq : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (∑' m : ℕ, F m u) =
        (1 - u) ^ (n - 1) * (1 - Real.pi * x * u * Real.cot (Real.pi * x * u)) := by
    intro u hu
    have hxu0 : 0 < x * u := mul_pos hx0 hu.1
    have hxu1 : x * u < 1 := by nlinarith [hu.2]
    have hs := (hasSum_one_sub_pi_mul_cot hxu0 hxu1).mul_left ((1 - u) ^ (n - 1))
    rw [mul_assoc Real.pi x u, ← hs.tsum_eq]
  have hint_cot_sub :
      (n : ℝ) * ∫ u in (0 : ℝ)..1,
        (1 - u) ^ (n - 1) * (1 - Real.pi * x * u * Real.cot (Real.pi * x * u)) =
      x * deriv (g n) x := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hint_congr : (∫ u in Set.Ioc (0 : ℝ) 1,
        (1 - u) ^ (n - 1) * (1 - Real.pi * x * u * Real.cot (Real.pi * x * u))) =
        ∫ u, (∑' m : ℕ, F m u) ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ (htsum_eq u hu).symm
    have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
    rw [hint_congr, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum,
      x_mul_deriv_g_eq_series n hx_abs, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hint_m : (∫ u, F m u ∂μ) =
        (2 * (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re * x ^ (2 * (m + 1))) *
          ∫ u in (0 : ℝ)..1, (1 - u) ^ (n - 1) * u ^ (2 * (m + 1)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp [F]; rw [mul_pow]; ring
    rw [hint_m, integral_one_sub_pow_mul_pow hn (2 * (m + 1))]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hfac_ne : ((2 * (m + 1) + n).factorial : ℝ) ≠ 0 := by positivity
    have hn_fac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Nat.factorial_succ, Nat.succ_sub_one, Nat.cast_mul]
    rw [hn_fac, Nat.cast_mul]
    push_cast
    field_simp [hn_ne, hfac_ne]
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (n - 1)) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦ (1 - u) ^ (n - 1)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) ^ (n - 1) * (1 - Real.pi * x * u * Real.cot (Real.pi * x * u)))
      volume 0 1 := by
    have hcont : IntervalIntegrable
        (fun u : ℝ ↦ (1 - u) ^ (n - 1) * cotSeriesClamped x u) volume 0 1 :=
      ((by fun_prop : Continuous fun u : ℝ ↦ (1 - u) ^ (n - 1)).mul
        (continuous_cotSeriesClamped hx0 hx1)).intervalIntegrable 0 1
    refine hcont.congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_
    have hxu0 : 0 < x * u := mul_pos hx0 hu.1
    have hxu1 : x * u < 1 := by nlinarith [hu.2]
    have hclamp : max 0 (min 1 u) = u := by
      rw [min_eq_right hu.2, max_eq_right hu.1.le]
    dsimp [cotSeriesClamped]
    rw [hclamp, mul_assoc Real.pi x u, ← (hasSum_one_sub_pi_mul_cot hxu0 hxu1).tsum_eq]
    rfl
  have hint_cot : IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) ^ (n - 1) * (Real.pi * x * u * Real.cot (Real.pi * x * u)))
      volume 0 1 := by
    refine (hint1.sub hint2).congr fun u _ ↦ by ring
  have h1 : (n : ℝ) * ∫ u in (0 : ℝ)..1, (1 - u) ^ (n - 1) = 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hbeta := integral_one_sub_pow_mul_pow (by omega : 1 ≤ k + 1) 0
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_zero, mul_one,
      Nat.factorial_zero, Nat.zero_add] at hbeta ⊢
    rw [hbeta, Nat.factorial_succ k, Nat.cast_mul]
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hfac_ne, hk1_ne]
  have hsplit :
      (∫ u in (0 : ℝ)..1,
        (1 - u) ^ (n - 1) * (1 - Real.pi * x * u * Real.cot (Real.pi * x * u))) =
      (∫ u in (0 : ℝ)..1, (1 - u) ^ (n - 1)) -
        (∫ u in (0 : ℝ)..1,
          (1 - u) ^ (n - 1) * (Real.pi * x * u * Real.cot (Real.pi * x * u))) := by
    rw [← intervalIntegral.integral_sub hint1 hint_cot]
    refine intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [← hint_cot_sub, hsplit, mul_sub, h1]

/-! ### Proposition 2.4: Ladder in $n$ -/

/-- Series ladder identity relating $g_{n+1}(x) - g_n(x)$ to $g_{n+1}'(x)$ for $|x| < 1$:
$$g_{n+1}(x) - g_n(x) = -\frac{x}{n + 1} g_{n+1}'(x).$$ -/
theorem g_succ_sub_g_series (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    g (n + 1) x - g n x = -(x / ((n : ℝ) + 1)) * gDeriv (n + 1) x := by
  have hs1 := (summable_g_term (n + 1) hx).mul_left ((n + 1).factorial : ℝ)
  have hs0 := (summable_g_term n hx).mul_left (n.factorial : ℝ)
  rw [g_def (n + 1) x, g_def n x, gDeriv_def (n + 1) x,
    ← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_sub hs0,
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hfac_n : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hfac_m : ((2 * (k + 1) + (n + 1)).factorial : ℝ) =
      ((2 * (k + 1) + n + 1 : ℕ) : ℝ) * ((2 * (k + 1) + n).factorial : ℝ) := by
    rw [show 2 * (k + 1) + (n + 1) = (2 * (k + 1) + n) + 1 by omega,
      Nat.factorial_succ, Nat.cast_mul]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hden1 : ((2 * (k + 1) + n).factorial : ℝ) ≠ 0 := by positivity
  have hden2 : ((2 * (k + 1) + (n + 1)).factorial : ℝ) ≠ 0 := by positivity
  rw [hfac_n, hfac_m, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ x (2 * k + 1)]
  push_cast
  field_simp [hk1, hn1, hden1, hden2]
  ring

/-- Proposition 2.4 of `arXiv:2509.22289v1` (sign-corrected): for every $n \ge 1$ and
$0 < x < 1$,
$$g_{n+1}(x) - g_n(x) = -\frac{1}{n+1}
  - \int_0^1 \bigl[(n+1)(1 - u)^n - n(1 - u)^{n-1}\bigr] \log(2\sin(\pi x u))\,du.$$ -/
theorem g_succ_sub_g_integral {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    g (n + 1) x - g n x =
      -(1 / ((n : ℝ) + 1)) -
        ∫ u in (0 : ℝ)..1,
          (((n + 1 : ℕ) : ℝ) * (1 - u) ^ n - (n : ℝ) * (1 - u) ^ (n - 1)) *
            Real.log (2 * Real.sin (Real.pi * x * u)) := by
  have hint1 : IntervalIntegrable
      (fun u : ℝ ↦ ((n + 1 : ℕ) : ℝ) * ((1 - u) ^ n * Real.log (2 * Real.sin (Real.pi * x * u))))
      volume 0 1 :=
    (intervalIntegrable_one_sub_pow_mul_log_two_sin (n + 1) hx0 hx1).const_mul _
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ (n : ℝ) * ((1 - u) ^ (n - 1) * Real.log (2 * Real.sin (Real.pi * x * u))))
      volume 0 1 :=
    (intervalIntegrable_one_sub_pow_mul_log_two_sin n hx0 hx1).const_mul _
  have hsplit :
      (∫ u in (0 : ℝ)..1,
        (((n + 1 : ℕ) : ℝ) * (1 - u) ^ n - (n : ℝ) * (1 - u) ^ (n - 1)) *
          Real.log (2 * Real.sin (Real.pi * x * u))) =
      ((n + 1 : ℕ) : ℝ) *
          (∫ u in (0 : ℝ)..1, (1 - u) ^ n * Real.log (2 * Real.sin (Real.pi * x * u))) -
        (n : ℝ) *
          (∫ u in (0 : ℝ)..1, (1 - u) ^ (n - 1) * Real.log (2 * Real.sin (Real.pi * x * u))) := by
    have hcongr :
        (∫ u in (0 : ℝ)..1,
          (((n + 1 : ℕ) : ℝ) * (1 - u) ^ n - (n : ℝ) * (1 - u) ^ (n - 1)) *
            Real.log (2 * Real.sin (Real.pi * x * u))) =
        ∫ u in (0 : ℝ)..1,
          ((n + 1 : ℕ) : ℝ) * ((1 - u) ^ n * Real.log (2 * Real.sin (Real.pi * x * u))) -
          (n : ℝ) * ((1 - u) ^ (n - 1) * Real.log (2 * Real.sin (Real.pi * x * u))) :=
      intervalIntegral.integral_congr fun u _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [g_eq_integral (by omega : 1 ≤ n + 1) hx0 hx1,
    g_eq_integral hn hx0 hx1,
    hsplit, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
    show (1 : ℝ) / ((n : ℝ) + 1) = ((n : ℝ) + 1)⁻¹ by ring]
  simp only [Nat.add_sub_cancel]
  push_cast
  linarith

end Papers.arxiv_2509_22289
