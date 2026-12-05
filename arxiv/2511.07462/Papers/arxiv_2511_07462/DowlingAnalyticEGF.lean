module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahid M. Mangontarum, Norlailah M. Madid,
   and Asnawi A. Campong, "Integral Formulas for the Noncentral Tanny-Dowling Polynomials",
   arXiv:2511.07462, https://arxiv.org/abs/2511.07462
   (DOI: https://doi.org/10.29020/nybg.ejpam.v18i4.6743).
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2511_07462.NoncentralWhitney
public import TauCeti.Analysis.Analytic.TaylorSeries

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Laplace–Gamma Integrals and Analytic EGF for Noncentral Dowling Polynomials

This module establishes the Gamma factorial integral $\int_0^{\infty} x^k e^{-x}\, \mathrm{d}x =
k!$,
the Laplace–Gamma integral formula expressing the noncentral Tanny–Dowling polynomials
$\widetilde{F}_{m, a}(n; x)$ in terms of the noncentral Dowling polynomials
$\widetilde{D}_{m, a}(n; x \lambda)$, the Boyadzhiev specialization relating `Polynomial.fubini` and
`Polynomial.touchardPoly`, Taylor-series convergence helpers on open balls in $\mathbb{C}$, the
entire complex and real exponential generating functions of $\widetilde{D}_{m, a}(n; x)$, and a
concrete counterexample refuting both literal readings of the misprinted exponent in Eq. (21).

## Main declarations

- `Papers.arxiv_2511_07462.integrableOn_pow_mul_exp_neg`,
  `Papers.arxiv_2511_07462.integral_pow_mul_exp_neg`: Gamma factorial integral
  $\int_0^{\infty} x^k e^{-x}\, \mathrm{d}x = k!$.
- `Papers.arxiv_2511_07462.integrableOn_noncentralDowlingPoly_mul_exp_neg`,
  `Papers.arxiv_2511_07462.integral_noncentralDowlingPoly_mul_exp_neg`: Boyadzhiev-type
  polynomial integral
  $\widetilde{F}_{m, a}(n; x) = \int_0^{\infty} \widetilde{D}_{m, a}(n; x \lambda) e^{-\lambda}\,
    \mathrm{d}\lambda$ for all $m, a, x \in \mathbb{R}$ and $n \in \mathbb{N}$.
- `Papers.arxiv_2511_07462.integral_touchardPoly_mul_exp_neg`: Boyadzhiev's specialization
  $F_n(x) = \int_0^{\infty} P_n(x \lambda) e^{-\lambda}\, \mathrm{d}\lambda$ for
  `Polynomial.fubini` and `Polynomial.touchardPoly`.
- `Papers.arxiv_2511_07462.taylorSeries_complex_exp_const_mul_zero`,
  `Papers.arxiv_2511_07462.hasSum_of_taylorSeries_on_eball`: Taylor-series helpers for complex
  exponentials and holomorphic functions on open balls `Metric.eball (0 : ℂ) r`.
- `Papers.arxiv_2511_07462.hasSum_eval_noncentralDowlingPoly_div_factorial_complex`,
  `Papers.arxiv_2511_07462.hasSum_eval_noncentralDowlingPoly_div_factorial`: entire exponential
  generating series $\sum_{n=0}^{\infty} \widetilde{D}_{m, a}(n; x) \frac{z^n}{n!}
    = \exp(-a z + (e^{m z} - 1)(x / m))$ for $m \ne 0$.
- `Papers.arxiv_2511_07462.dowlingExp_misprint_ne_eval_zero`: concrete counterexample at
  $(m, a, x, z) = (1, 2, 1, 0)$ refuting both literal readings of the misprinted exponent
  `-az + (emz - a)(x/m)` in `\label{DowlingExp}`.

## Source correspondence

Formalizes Eq. (11), Lemma, Eq. (21), Theorem 5, and Remark 6 of
`Integral_Formulas_for_the_Noncentral_Tanny-Dowling_polynomials.tex`
(`arXiv:2511.07462`):
- `\label{eq:geoexpo-rel}` (line 121) and Remark 6 (lines 236–242):
  `Papers.arxiv_2511_07462.integral_touchardPoly_mul_exp_neg`.
- `\label{lemma}` (line 203): `Papers.arxiv_2511_07462.integrableOn_pow_mul_exp_neg`,
  `Papers.arxiv_2511_07462.integral_pow_mul_exp_neg`.
- `\label{DowlingExp}` (line 211):
  `Papers.arxiv_2511_07462.hasSum_eval_noncentralDowlingPoly_div_factorial_complex`,
  `Papers.arxiv_2511_07462.hasSum_eval_noncentralDowlingPoly_div_factorial`, and
  `Papers.arxiv_2511_07462.dowlingExp_misprint_ne_eval_zero`.
- `\label{Result3}`, `\label{eq:result3}` (lines 215–220):
  `Papers.arxiv_2511_07462.integrableOn_noncentralDowlingPoly_mul_exp_neg`,
  `Papers.arxiv_2511_07462.integral_noncentralDowlingPoly_mul_exp_neg`.

## Formalization Notes

- In `\label{DowlingExp}` (line 211), the exponent is misprinted as `-az + (emz - a)(x/m)` instead
  of `-az + (e^{mz} - 1)(x/m)` (the proof of `\label{result4}` on line 259 uses the correct
  `e^{mz} - 1`). Both literal readings of the misprinted formula are refuted at
  $(m, a, x, z) = (1, 2, 1, 0)$ by `Papers.arxiv_2511_07462.dowlingExp_misprint_ne_eval_zero`.
- See `README.md#formalization-notes` for full details.
-/

public section

namespace Papers.arxiv_2511_07462

open Finset MeasureTheory Set Polynomial

/-! ### Gamma factorial integral and Boyadzhiev polynomial integral -/

section GammaAndDowlingIntegral

/-- Integrability of $x \mapsto x^k e^{-x}$ on $(0, \infty)$ for every $k \in \mathbb{N}$. -/
theorem integrableOn_pow_mul_exp_neg (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-x)) (Ioi 0) := by
  have hgam : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ (((k + 1 : ℕ) : ℝ) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by positivity)
  refine hgam.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 ≤ x := le_of_lt hx
  have hexp : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
  change Real.exp (-x) * x ^ (((k + 1 : ℕ) : ℝ) - 1) = x ^ k * Real.exp (-x)
  rw [hexp, Real.rpow_natCast, mul_comm]

/-- Gamma factorial integral on $(0, \infty)$:
$\int_0^{\infty} x^k e^{-x}\, \mathrm{d}x = k!$ for every $k \in \mathbb{N}$. -/
theorem integral_pow_mul_exp_neg (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-x) = (k.factorial : ℝ) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := (1 : ℝ)) (q := (k : ℝ)) zero_lt_one
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hcongr :
      ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-x) =
        ∫ x in Ioi (0 : ℝ), x ^ (k : ℝ) * Real.exp (-x ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Real.rpow_natCast, Real.rpow_one]
  rw [hcongr, h, div_one, div_one, one_mul, Real.Gamma_nat_eq_factorial]

/-- Integrability of $\lambda \mapsto \widetilde{D}_{m, a}(n; x \lambda) e^{-\lambda}$ on
$(0, \infty)$ for all $m, a, x \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem integrableOn_noncentralDowlingPoly_mul_exp_neg (m a x : ℝ) (n : ℕ) :
    IntegrableOn
      (fun l : ℝ ↦ (noncentralDowlingPoly m a n).eval (x * l) * Real.exp (-l)) (Ioi 0) := by
  have heq :
      (fun l : ℝ ↦ (noncentralDowlingPoly m a n).eval (x * l) * Real.exp (-l)) =
        fun l : ℝ ↦
          ∑ k ∈ Finset.range (n + 1),
            (noncentralWhitneySecond m a n k * x ^ k) * (l ^ k * Real.exp (-l)) := by
    ext l
    rw [eval_noncentralDowlingPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]
    ring
  rw [heq]
  exact integrable_finsetSum _ fun k _ ↦ (integrableOn_pow_mul_exp_neg k).const_mul _

/-- **Boyadzhiev-type integral formula** for the noncentral Tanny–Dowling polynomials:
for all $m, a, x \in \mathbb{R}$ and $n \in \mathbb{N}$,
$\widetilde{F}_{m, a}(n; x)
  = \int_0^{\infty} \widetilde{D}_{m, a}(n; x \lambda) e^{-\lambda}\, \mathrm{d}\lambda$. -/
theorem integral_noncentralDowlingPoly_mul_exp_neg (m a x : ℝ) (n : ℕ) :
    (noncentralTannyDowlingPoly m a n).eval x =
      ∫ l in Ioi (0 : ℝ), (noncentralDowlingPoly m a n).eval (x * l) * Real.exp (-l) := by
  have heq :
      (fun l : ℝ ↦ (noncentralDowlingPoly m a n).eval (x * l) * Real.exp (-l)) =
        fun l : ℝ ↦
          ∑ k ∈ Finset.range (n + 1),
            (noncentralWhitneySecond m a n k * x ^ k) * (l ^ k * Real.exp (-l)) := by
    ext l
    rw [eval_noncentralDowlingPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]
    ring
  rw [heq, integral_finsetSum _ (fun k _ ↦ (integrableOn_pow_mul_exp_neg k).const_mul _)]
  simp_rw [integral_const_mul, integral_pow_mul_exp_neg]
  rw [eval_noncentralTannyDowlingPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **Boyadzhiev's polynomial integral identity** relating the canonical Fubini polynomials
`Polynomial.fubini` and Touchard polynomials `Polynomial.touchardPoly`:
for all $x \in \mathbb{R}$ and $n \in \mathbb{N}$,
$F_n(x) = \int_0^{\infty} P_n(x \lambda) e^{-\lambda}\, \mathrm{d}\lambda$. -/
theorem integral_touchardPoly_mul_exp_neg (x : ℝ) (n : ℕ) :
    (Polynomial.fubini ℝ n).eval x =
      ∫ l in Ioi (0 : ℝ), (Polynomial.touchardPoly ℝ n).eval (x * l) * Real.exp (-l) := by
  simpa [noncentralTannyDowlingPoly_one_zero, noncentralDowlingPoly_one_zero] using
    integral_noncentralDowlingPoly_mul_exp_neg (1 : ℝ) 0 x n

end GammaAndDowlingIntegral

/-! ### Taylor-series helpers and complex/real Dowling exponential generating function -/

section AnalyticEGF

/-- Taylor series at $0$ of $w \mapsto \exp(c w)$ on $\mathbb{C}$ equals
`PowerSeries.rescale c (PowerSeries.exp ℂ)`. -/
theorem taylorSeries_complex_exp_const_mul_zero (c : ℂ) :
    TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp (c * w)) 0 =
      PowerSeries.rescale c (PowerSeries.exp ℂ) := by
  ext n
  have hd : Differentiable ℂ (fun w : ℂ ↦ Complex.exp (c * w)) :=
    (differentiable_id.const_mul c).cexp
  have ha : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (c * w)) 0 := hd.analyticAt 0
  have hideriv :
      ∀ k : ℕ, iteratedDeriv k (fun w : ℂ ↦ Complex.exp (c * w)) =
        fun w : ℂ ↦ c ^ k * Complex.exp (c * w) := by
    intro k
    induction k with
    | zero => ext w; simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      ext w
      have h1 : HasDerivAt (fun z : ℂ ↦ c ^ k * Complex.exp (c * z))
          (c ^ k * (Complex.exp (c * w) * c)) w := by
        simpa [mul_one] using (((hasDerivAt_id' w).const_mul c).cexp).const_mul (c ^ k)
      refine (h1.congr_deriv ?_).deriv
      rw [pow_succ]
      ring
  rw [ha.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    hideriv n]
  dsimp only
  rw [mul_zero, Complex.exp_zero, mul_one, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    eq_ratCast]
  push_cast
  ring

/-- Convergence of the exponential Taylor series $\sum_{n=0}^{\infty} g(n) \frac{z^n}{n!} = f(z)$
on an open ball `Metric.eball (0 : ℂ) r` from holomorphic differentiability and matching formal
Taylor coefficients at $0$. -/
theorem hasSum_of_taylorSeries_on_eball {f : ℂ → ℂ} {g : ℕ → ℂ} {r : ENNReal}
    (hdiff : DifferentiableOn ℂ f (Metric.eball (0 : ℂ) r))
    (hr : 0 < r)
    (hts : TauCeti.taylorSeries f 0 =
      PowerSeries.mk fun n ↦ g n * algebraMap ℚ ℂ (1 / (n.factorial : ℚ)))
    {z : ℂ} (hz : z ∈ Metric.eball (0 : ℂ) r) :
    HasSum (fun n : ℕ ↦ g n * z ^ n / (n.factorial : ℂ)) (f z) := by
  have ha : AnalyticAt ℂ f 0 :=
    (hdiff.analyticOnNhd Metric.isOpen_eball) 0 (Metric.mem_eball_self hr)
  have hsum := Complex.hasSum_taylorSeries_on_eball hdiff hz
  refine hsum.congr_fun fun n ↦ ?_
  have hcoeff : (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 =
      PowerSeries.coeff n (TauCeti.taylorSeries f 0) := by
    rw [ha.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
      div_eq_inv_mul]
  rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hcoeff, hts, PowerSeries.coeff_mk,
    eq_ratCast]
  push_cast
  ring

private lemma hasSum_of_taylorSeries_entire {f : ℂ → ℂ} {g : ℕ → ℂ}
    (hdiff : Differentiable ℂ f)
    (hts : TauCeti.taylorSeries f 0 =
      PowerSeries.mk fun n ↦ g n * algebraMap ℚ ℂ (1 / (n.factorial : ℚ)))
    (z : ℂ) :
    HasSum (fun n : ℕ ↦ g n * z ^ n / (n.factorial : ℂ)) (f z) := by
  have hball : DifferentiableOn ℂ f (Metric.eball (0 : ℂ) ⊤) := hdiff.differentiableOn
  exact hasSum_of_taylorSeries_on_eball hball ENNReal.zero_lt_top hts
    (Metric.mem_eball.mpr (by simp))

private lemma taylorSeries_noncentralDowling_zero {m : ℂ} (hm : m ≠ 0) (a x : ℂ) :
    TauCeti.taylorSeries
        (fun z : ℂ ↦ Complex.exp (-a * z + (Complex.exp (m * z) - 1) * (x / m))) 0 =
      PowerSeries.mk fun n ↦
        (noncentralDowlingPoly m a n).eval x * algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (-a * z + (Complex.exp (m * z) - 1) * (x / m))
  let D : PowerSeries ℂ :=
    PowerSeries.mk fun n ↦
      (noncentralDowlingPoly m a n).eval x * algebraMap ℚ ℂ (1 / (n.factorial : ℚ))
  have hf_diff : Differentiable ℂ f := by
    refine Differentiable.cexp ?_
    exact (differentiable_id.const_mul (-a)).add
      (((differentiable_id.const_mul m).cexp.sub (differentiable_const 1)).mul_const (x / m))
  have hf_deriv : ∀ z : ℂ, deriv f z = (-a + x * Complex.exp (m * z)) * f z := by
    intro z
    have h1 : HasDerivAt (fun w : ℂ ↦ -a * w) (-a) z := by
      simpa using (hasDerivAt_id' z).const_mul (-a)
    have h2 : HasDerivAt (fun w : ℂ ↦ (Complex.exp (m * w) - 1) * (x / m))
        (Complex.exp (m * z) * m * (x / m)) z := by
      have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (m * w) - 1) (Complex.exp (m * z) * m) z := by
        simpa [mul_one] using (((hasDerivAt_id' z).const_mul m).cexp).sub_const 1
      exact hexp.mul_const (x / m)
    have h3 : HasDerivAt f (f z * (-a + Complex.exp (m * z) * m * (x / m))) z :=
      (h1.add h2).cexp
    refine (h3.congr_deriv ?_).deriv
    field_simp [hm]
  have hD_deriv : PowerSeries.derivative D =
      (PowerSeries.C (-a) + PowerSeries.C x * PowerSeries.rescale m (PowerSeries.exp ℂ)) * D := by
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hstep :
        ∀ t ∈ Finset.range (n + 1),
          PowerSeries.coeff t
              (PowerSeries.C (-a) + PowerSeries.C x * PowerSeries.rescale m (PowerSeries.exp ℂ)) *
              PowerSeries.coeff (n - t) D =
            ((if t = 0 then (-a) * (noncentralDowlingPoly m a n).eval x else 0) +
              (n.choose t : ℂ) * x * m ^ t * (noncentralDowlingPoly m a (n - t)).eval x) *
              algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) := by
      intro t ht
      have hle : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      simp only [map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
        PowerSeries.coeff_exp, D, PowerSeries.coeff_mk]
      have hq :
          (1 / (t.factorial : ℚ)) * (1 / ((n - t).factorial : ℚ)) =
            (n.choose t : ℚ) * (1 / (n.factorial : ℚ)) := by
        have hch : (n.choose t : ℚ) * (t.factorial : ℚ) * ((n - t).factorial : ℚ) =
            (n.factorial : ℚ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
        have ht' : (t.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
        have hnt' : ((n - t).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - t))
        have hn' : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp
        linarith
      have hqC := congrArg (algebraMap ℚ ℂ) hq
      simp only [map_mul, map_natCast] at hqC
      by_cases ht0 : t = 0
      · subst ht0
        simp only [↓reduceIte, Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          map_one, mul_one, Nat.choose_zero_right]
        ring
      · simp only [ht0, ↓reduceIte, zero_add]
        calc
          x * (m ^ t * algebraMap ℚ ℂ (1 / (t.factorial : ℚ))) *
              ((noncentralDowlingPoly m a (n - t)).eval x *
                algebraMap ℚ ℂ (1 / ((n - t).factorial : ℚ)))
              = x * m ^ t * (noncentralDowlingPoly m a (n - t)).eval x *
                  (algebraMap ℚ ℂ (1 / (t.factorial : ℚ)) *
                    algebraMap ℚ ℂ (1 / ((n - t).factorial : ℚ))) := by ring
          _ = x * m ^ t * (noncentralDowlingPoly m a (n - t)).eval x *
                ((n.choose t : ℂ) * algebraMap ℚ ℂ (1 / (n.factorial : ℚ))) := by rw [hqC]
          _ = (n.choose t : ℂ) * x * m ^ t * (noncentralDowlingPoly m a (n - t)).eval x *
                algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) := by ring
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, Finset.sum_add_distrib]
    have h0term :
        ∑ t ∈ Finset.range (n + 1),
            (if t = 0 then (-a) * (noncentralDowlingPoly m a n).eval x else 0) =
          (-a) * (noncentralDowlingPoly m a n).eval x := by
      rw [Finset.sum_ite_eq']
      simp
    rw [h0term]
    have hfac :
        (noncentralDowlingPoly m a (n + 1)).eval x *
            algebraMap ℚ ℂ (1 / ((n + 1).factorial : ℚ)) * ((n : ℂ) + 1) =
          (noncentralDowlingPoly m a (n + 1)).eval x *
            algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) := by
      have hq : (1 / ((n + 1).factorial : ℚ)) * ((n : ℚ) + 1) = 1 / (n.factorial : ℚ) := by
        rw [Nat.factorial_succ]
        push_cast
        have hn' : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp
      have hqC := congrArg (algebraMap ℚ ℂ) hq
      simp only [map_mul, map_add, map_natCast, map_one] at hqC
      rw [mul_assoc, hqC]
    rw [hfac]
    congr 1
    have hbin :
        ∀ k : ℕ,
          ∑ t ∈ Finset.range (n + 1),
              (n.choose t : ℂ) * m ^ t * noncentralWhitneySecond m a (n - t) k =
            noncentralWhitneySecond m a n k +
              ((k + 1 : ℕ) : ℂ) * m * noncentralWhitneySecond m a n (k + 1) := by
      intro k
      have hfac_n : algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) ≠ 0 := by
        rw [_root_.map_ne_zero]
        exact one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      have hser :
          PowerSeries.rescale m (PowerSeries.exp ℂ) * noncentralWhitneySecondSeries m a k =
            noncentralWhitneySecondSeries m a k +
              PowerSeries.C (((k + 1 : ℕ) : ℂ) * m) *
                noncentralWhitneySecondSeries m a (k + 1) := by
        have h1 := factorial_mul_pow_mul_noncentralWhitneySecondSeries m a k
        have h2 := factorial_mul_pow_mul_noncentralWhitneySecondSeries m a (k + 1)
        have hmul :
            PowerSeries.C ((k.factorial : ℂ) * m ^ k) *
                ((PowerSeries.rescale m (PowerSeries.exp ℂ) - 1) *
                  noncentralWhitneySecondSeries m a k) =
              PowerSeries.C ((k.factorial : ℂ) * m ^ k) *
                (PowerSeries.C (((k + 1 : ℕ) : ℂ) * m) *
                  noncentralWhitneySecondSeries m a (k + 1)) := by
          have hpow :
              (PowerSeries.rescale m (PowerSeries.exp ℂ) - 1) ^ (k + 1) =
                (PowerSeries.rescale m (PowerSeries.exp ℂ) - 1) *
                  (PowerSeries.rescale m (PowerSeries.exp ℂ) - 1) ^ k := pow_succ' _ k
          have hfac' :
              PowerSeries.C (((k + 1).factorial : ℂ) * m ^ (k + 1)) =
                PowerSeries.C ((k.factorial : ℂ) * m ^ k) *
                  PowerSeries.C (((k + 1 : ℕ) : ℂ) * m) := by
            rw [← map_mul, Nat.factorial_succ, pow_succ]
            congr 1
            push_cast
            ring
          calc
            PowerSeries.C ((k.factorial : ℂ) * m ^ k) *
                ((PowerSeries.rescale m (PowerSeries.exp ℂ) - 1) *
                  noncentralWhitneySecondSeries m a k)
                = (PowerSeries.rescale m (PowerSeries.exp ℂ) - 1) *
                    (PowerSeries.C ((k.factorial : ℂ) * m ^ k) *
                      noncentralWhitneySecondSeries m a k) := by ring
            _ = PowerSeries.rescale (-a) (PowerSeries.exp ℂ) *
                  (PowerSeries.rescale m (PowerSeries.exp ℂ) - 1) ^ (k + 1) := by
                  rw [h1, hpow]; ring
            _ = PowerSeries.C (((k + 1).factorial : ℂ) * m ^ (k + 1)) *
                  noncentralWhitneySecondSeries m a (k + 1) := h2.symm
            _ = PowerSeries.C ((k.factorial : ℂ) * m ^ k) *
                  (PowerSeries.C (((k + 1 : ℕ) : ℂ) * m) *
                    noncentralWhitneySecondSeries m a (k + 1)) := by rw [hfac', mul_assoc]
        have hCne : PowerSeries.C ((k.factorial : ℂ) * m ^ k) ≠ 0 := by
          rw [_root_.map_ne_zero]
          exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) (pow_ne_zero k hm)
        have hsub := mul_left_cancel₀ hCne hmul
        linear_combination hsub
      have hcoeff := congrArg (PowerSeries.coeff n) hser
      rw [map_add, PowerSeries.coeff_C_mul, coeff_noncentralWhitneySecondSeries,
        coeff_noncentralWhitneySecondSeries, PowerSeries.coeff_mul,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
      have hterm :
          ∀ t ∈ Finset.range (n + 1),
            PowerSeries.coeff t (PowerSeries.rescale m (PowerSeries.exp ℂ)) *
                PowerSeries.coeff (n - t) (noncentralWhitneySecondSeries m a k) =
              ((n.choose t : ℂ) * m ^ t * noncentralWhitneySecond m a (n - t) k) *
                algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) := by
        intro t ht
        have hle : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, coeff_noncentralWhitneySecondSeries]
        have hq :
            (1 / (t.factorial : ℚ)) * (1 / ((n - t).factorial : ℚ)) =
              (n.choose t : ℚ) * (1 / (n.factorial : ℚ)) := by
          have hch : (n.choose t : ℚ) * (t.factorial : ℚ) * ((n - t).factorial : ℚ) =
              (n.factorial : ℚ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
          have ht' : (t.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
          have hnt' : ((n - t).factorial : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - t))
          have hn' : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          field_simp
          linarith
        have hqC := congrArg (algebraMap ℚ ℂ) hq
        simp only [map_mul, map_natCast] at hqC
        calc
          m ^ t * algebraMap ℚ ℂ (1 / (t.factorial : ℚ)) *
              (noncentralWhitneySecond m a (n - t) k *
                algebraMap ℚ ℂ (1 / ((n - t).factorial : ℚ)))
              = m ^ t * noncentralWhitneySecond m a (n - t) k *
                  (algebraMap ℚ ℂ (1 / (t.factorial : ℚ)) *
                    algebraMap ℚ ℂ (1 / ((n - t).factorial : ℚ))) := by ring
          _ = m ^ t * noncentralWhitneySecond m a (n - t) k *
                ((n.choose t : ℂ) * algebraMap ℚ ℂ (1 / (n.factorial : ℚ))) := by rw [hqC]
          _ = (n.choose t : ℂ) * m ^ t * noncentralWhitneySecond m a (n - t) k *
                algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← mul_assoc, ← add_mul] at hcoeff
      exact mul_right_cancel₀ hfac_n hcoeff
    have hsum_eval :
        ∑ t ∈ Finset.range (n + 1),
            (n.choose t : ℂ) * x * m ^ t * (noncentralDowlingPoly m a (n - t)).eval x =
          ∑ k ∈ Finset.range (n + 1),
            (noncentralWhitneySecond m a n k +
              ((k + 1 : ℕ) : ℂ) * m * noncentralWhitneySecond m a n (k + 1)) * x ^ (k + 1) := by
      have hswap :
          ∀ t ∈ Finset.range (n + 1),
            (n.choose t : ℂ) * x * m ^ t * (noncentralDowlingPoly m a (n - t)).eval x =
              ∑ k ∈ Finset.range (n + 1),
                ((n.choose t : ℂ) * m ^ t * noncentralWhitneySecond m a (n - t) k) *
                  x ^ (k + 1) := by
        intro t ht
        rw [eval_noncentralDowlingPoly]
        have hsub :
            ∑ k ∈ Finset.range (n - t + 1), noncentralWhitneySecond m a (n - t) k * x ^ k =
              ∑ k ∈ Finset.range (n + 1), noncentralWhitneySecond m a (n - t) k * x ^ k := by
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
          have hlt : n - t < k := by simp only [Finset.mem_range, not_lt] at hnot; omega
          rw [noncentralWhitneySecond_eq_zero_of_lt m a hlt, zero_mul]
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ]
        ring
      rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_mul, hbin k]
    rw [hsum_eval, eval_noncentralDowlingPoly, eval_noncentralDowlingPoly]
    conv_lhs => rw [Finset.sum_range_succ' _ (n + 1)]
    conv_rhs =>
      rw [Finset.mul_sum]
      arg 1
      rw [Finset.sum_range_succ' _ n]
    rw [noncentralWhitneySecond_zero_right, noncentralWhitneySecond_zero_right, pow_zero, mul_one,
      mul_one]
    have hzero :
        noncentralWhitneySecond m a n (n + 1) = 0 :=
      noncentralWhitneySecond_eq_zero_of_lt m a (Nat.lt_succ_self n)
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
            (noncentralWhitneySecond m a n k +
              ((k + 1 : ℕ) : ℂ) * m * noncentralWhitneySecond m a n (k + 1)) * x ^ (k + 1) =
          (∑ k ∈ Finset.range (n + 1), noncentralWhitneySecond m a n k * x ^ (k + 1)) +
            ∑ k ∈ Finset.range n,
              ((k + 1 : ℕ) : ℂ) * m * noncentralWhitneySecond m a n (k + 1) * x ^ (k + 1) := by
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
      conv_lhs =>
        arg 2
        rw [Finset.sum_range_succ _ n]
      rw [hzero, mul_zero, zero_mul, add_zero]
    rw [hsplit]
    have hcomb :
        (∑ k ∈ Finset.range (n + 1),
            noncentralWhitneySecond m a (n + 1) (k + 1) * x ^ (k + 1)) =
          (∑ k ∈ Finset.range (n + 1), noncentralWhitneySecond m a n k * x ^ (k + 1)) +
            ∑ k ∈ Finset.range n,
              (m * ((k + 1 : ℕ) : ℂ) - a) * noncentralWhitneySecond m a n (k + 1) *
                x ^ (k + 1) := by
      simp_rw [noncentralWhitneySecond_succ_succ, add_mul]
      rw [Finset.sum_add_distrib]
      conv_lhs =>
        arg 2
        rw [Finset.sum_range_succ _ n]
      rw [hzero, mul_zero, zero_mul, add_zero]
    rw [hcomb]
    have htail :
        (∑ k ∈ Finset.range n, -a * (noncentralWhitneySecond m a n (k + 1) * x ^ (k + 1))) +
            ∑ k ∈ Finset.range n,
              ((k + 1 : ℕ) : ℂ) * m * noncentralWhitneySecond m a n (k + 1) * x ^ (k + 1) =
          ∑ k ∈ Finset.range n,
            (m * ((k + 1 : ℕ) : ℂ) - a) * noncentralWhitneySecond m a n (k + 1) * x ^ (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [pow_succ']
    linear_combination -htail
  have hts_deriv :
      PowerSeries.derivative (TauCeti.taylorSeries f 0) =
        (PowerSeries.C (-a) + PowerSeries.C x * PowerSeries.rescale m (PowerSeries.exp ℂ)) *
          TauCeti.taylorSeries f 0 := by
    have hts_eq :
        TauCeti.taylorSeries (deriv f) 0 =
          TauCeti.taylorSeries (fun z : ℂ ↦ (-a + x * Complex.exp (m * z)) * f z) 0 := by
      congr 1
      ext z
      exact hf_deriv z
    have hts_lhs : PowerSeries.derivative (TauCeti.taylorSeries f 0) =
        TauCeti.taylorSeries (deriv f) 0 := by
      ext n
      have ha_f : AnalyticAt ℂ f 0 := hf_diff.analyticAt 0
      have ha_df : AnalyticAt ℂ (deriv f) 0 := hf_diff.deriv.analyticAt 0
      rw [PowerSeries.coeff_derivative, ha_f.hasFPowerSeriesAt.coeff_taylorSeries,
        ha_df.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
        FormalMultilinearSeries.coeff_ofScalars, iteratedDeriv_succ', Nat.factorial_succ]
      push_cast
      have hn' : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp [hn', hn1]
    have ha_mexp : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (m * z)) 0 :=
      (analyticAt_const.mul analyticAt_id).cexp
    have ha_coeff : AnalyticAt ℂ (fun z : ℂ ↦ -a + x * Complex.exp (m * z)) 0 :=
      analyticAt_const.add (analyticAt_const.mul ha_mexp)
    have hts_coeff :
        TauCeti.taylorSeries (fun z : ℂ ↦ -a + x * Complex.exp (m * z)) 0 =
          PowerSeries.C (-a) + PowerSeries.C x * PowerSeries.rescale m (PowerSeries.exp ℂ) := by
      change TauCeti.taylorSeries
          ((fun _ : ℂ ↦ -a) + ((fun _ : ℂ ↦ x) * fun z : ℂ ↦ Complex.exp (m * z))) 0 = _
      rw [TauCeti.taylorSeries_add analyticAt_const (analyticAt_const.mul ha_mexp),
        TauCeti.taylorSeries_mul analyticAt_const ha_mexp,
        TauCeti.taylorSeries_const, TauCeti.taylorSeries_const,
        taylorSeries_complex_exp_const_mul_zero]
    rw [hts_lhs, hts_eq]
    change TauCeti.taylorSeries ((fun z : ℂ ↦ -a + x * Complex.exp (m * z)) * f) 0 = _
    rw [TauCeti.taylorSeries_mul ha_coeff (hf_diff.analyticAt 0), hts_coeff]
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [TauCeti.coeff_taylorSeries]
      dsimp [f, D]
      simp
    | succ n =>
      have h1 := congrArg (PowerSeries.coeff n) hts_deriv
      have h2 := congrArg (PowerSeries.coeff n) hD_deriv
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at h1 h2
      have hsum :
          ∑ p ∈ Finset.antidiagonal n,
              PowerSeries.coeff p.1
                (PowerSeries.C (-a) +
                  PowerSeries.C x * PowerSeries.rescale m (PowerSeries.exp ℂ)) *
                PowerSeries.coeff p.2 (TauCeti.taylorSeries f 0) =
            ∑ p ∈ Finset.antidiagonal n,
              PowerSeries.coeff p.1
                (PowerSeries.C (-a) +
                  PowerSeries.C x * PowerSeries.rescale m (PowerSeries.exp ℂ)) *
                PowerSeries.coeff p.2 D := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hlt : p.2 < n + 1 := by
          have := Finset.mem_antidiagonal.mp hp
          omega
        rw [ih p.2 hlt]
      have heq :
          PowerSeries.coeff (n + 1) (TauCeti.taylorSeries f 0) * ((n : ℂ) + 1) =
            PowerSeries.coeff (n + 1) D * ((n : ℂ) + 1) := by
        rw [h1, h2, hsum]
      have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact mul_right_cancel₀ hn1 heq

/-- Entire complex exponential generating function for the noncentral Dowling polynomials:
for all $m, a, x, z \in \mathbb{C}$ with $m \ne 0$,
$\sum_{n=0}^{\infty} \widetilde{D}_{m, a}(n; x) \frac{z^n}{n!}
  = \exp\!\left(-a z + (e^{m z} - 1) \frac{x}{m}\right)$. -/
theorem hasSum_eval_noncentralDowlingPoly_div_factorial_complex {m : ℂ} (hm : m ≠ 0)
    (a x z : ℂ) :
    HasSum
      (fun n : ℕ ↦ (noncentralDowlingPoly m a n).eval x * z ^ n / (n.factorial : ℂ))
      (Complex.exp (-a * z + (Complex.exp (m * z) - 1) * (x / m))) := by
  have hdiff :
      Differentiable ℂ
        (fun w : ℂ ↦ Complex.exp (-a * w + (Complex.exp (m * w) - 1) * (x / m))) := by
    refine Differentiable.cexp ?_
    exact (differentiable_id.const_mul (-a)).add
      (((differentiable_id.const_mul m).cexp.sub (differentiable_const 1)).mul_const (x / m))
  exact hasSum_of_taylorSeries_entire hdiff (taylorSeries_noncentralDowling_zero hm a x) z

/-- Entire real exponential generating function for the noncentral Dowling polynomials:
for all $m, a, x, z \in \mathbb{R}$ with $m \ne 0$,
$\sum_{n=0}^{\infty} \widetilde{D}_{m, a}(n; x) \frac{z^n}{n!}
  = \exp\!\left(-a z + (e^{m z} - 1) \frac{x}{m}\right)$. -/
theorem hasSum_eval_noncentralDowlingPoly_div_factorial {m : ℝ} (hm : m ≠ 0) (a x z : ℝ) :
    HasSum
      (fun n : ℕ ↦ (noncentralDowlingPoly m a n).eval x * z ^ n / (n.factorial : ℝ))
      (Real.exp (-a * z + (Real.exp (m * z) - 1) * (x / m))) := by
  have hC := hasSum_eval_noncentralDowlingPoly_div_factorial_complex
    (Complex.ofReal_ne_zero.mpr hm) (a : ℂ) (x : ℂ) (z : ℂ)
  have hRe := Complex.hasSum_re hC
  refine (hRe.congr_fun fun n ↦ ?_).trans_eq ?_
  · have heval :
        (noncentralDowlingPoly (m : ℂ) (a : ℂ) n).eval (x : ℂ) =
          (((noncentralDowlingPoly m a n).eval x : ℝ) : ℂ) := by
      rw [eval_noncentralDowlingPoly, eval_noncentralDowlingPoly, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.coe_algebraMap,
        ← map_noncentralWhitneySecond (algebraMap ℝ ℂ)]
    rw [heval, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, Complex.ofReal_re]
  · rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- Concrete counterexample witness refuting both literal readings of the misprinted exponent
`-az + (emz - a)(x/m)` in Eq. (21) at $(m, a, x, z) = (1, 2, 1, 0)$:
the actual exponential generating series evaluates to $1$, whereas both
$\exp(-2 \cdot 0 + (e^{1 \cdot 0} - 2)(1 / 1)) = e^{-1} \ne 1$ and
$\exp(-2 \cdot 0 + (e^1 \cdot 1 \cdot 0 - 2)(1 / 1)) = e^{-2} \ne 1$. -/
theorem dowlingExp_misprint_ne_eval_zero :
    (∑' n : ℕ, (noncentralDowlingPoly (1 : ℝ) 2 n).eval 1 * (0 : ℝ) ^ n / (n.factorial : ℝ)) = 1 ∧
      Real.exp (-(2 : ℝ) * 0 + (Real.exp (1 * 0) - 2) * (1 / 1)) ≠ 1 ∧
      Real.exp (-(2 : ℝ) * 0 + (Real.exp 1 * 1 * 0 - 2) * (1 / 1)) ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (hasSum_eval_noncentralDowlingPoly_div_factorial one_ne_zero (2 : ℝ) 1 0).tsum_eq
    simpa [Real.exp_zero] using h
  · rw [ne_eq, Real.exp_eq_one_iff]
    norm_num
  · rw [ne_eq, Real.exp_eq_one_iff]
    norm_num

end AnalyticEGF

end Papers.arxiv_2511_07462
