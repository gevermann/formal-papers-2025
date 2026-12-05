module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tillmann Bühler, Daniel Hug, Christoph
   Thäle, "High-dimensional limits arising from hyperbolic Poisson k-plane processes",
   arXiv:2511.20519, https://arxiv.org/abs/2511.20519, DOI: https://doi.org/10.1214/26-ecp794.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20519.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Infinitely Divisible Central Limit Criterion and Corollary

Formalizes the exponential Taylor remainder bound (`eq:bound_taylor`), the convergence criterion
for infinitely divisible laws with Kolmogorov representation and unit Lévy second moment
(`lem:condition_CLT_alternative`), and its application to normalized hyperbolic Poisson $k$-plane
intersection volumes (`cor:CLT`) from `arXiv:2511.20519`.

## Main declarations

* `Papers.arxiv_2511_20519.norm_cexp_mul_I_sub_sum_le`: Taylor bound for $\exp(ix)$.
* `Papers.arxiv_2511_20519.norm_cexp_mul_I_sub_one_sub_le`,
  `Papers.arxiv_2511_20519.norm_cexp_mul_I_sub_one_sub_le_sq`,
  `Papers.arxiv_2511_20519.norm_cexp_mul_I_sub_one_sub_sub_sq_le`: specialized $n=1,2$ bounds.
* `Papers.arxiv_2511_20519.integrable_sq_of_integral_sq_eq_one`,
  `Papers.arxiv_2511_20519.integrable_cexp_sub_one_sub_mul_I_of_integrable_sq`:
  integrability of the Kolmogorov kernel from finite second moment.
* `Papers.arxiv_2511_20519.tendsto_levy_exponent_neg_half_sq`,
  `Papers.arxiv_2511_20519.tendsto_levy_exponent_zero`: characteristic exponent limits.
* `Papers.arxiv_2511_20519.tendsto_gaussianReal_of_levy_tail_sq_tendsto_zero`,
  `Papers.arxiv_2511_20519.tendsto_dirac_zero_of_levy_body_sq_tendsto_zero`,
  `Papers.arxiv_2511_20519.tendstoInDistribution_gaussianReal_of_levy_tail_sq_tendsto_zero`,
  `Papers.arxiv_2511_20519.tendstoInDistribution_zero_of_levy_body_sq_tendsto_zero`:
  law-level and random-variable versions of `lem:condition_CLT_alternative`.
* `Papers.arxiv_2511_20519.cor_CLT_gaussian`,
  `Papers.arxiv_2511_20519.cor_CLT_zero`,
  `Papers.arxiv_2511_20519.cor_CLT_gaussian_tendstoInDistribution`,
  `Papers.arxiv_2511_20519.cor_CLT_zero_tendstoInDistribution`:
  law-level and random-variable versions of `cor:CLT`.

## Source correspondence

* `main.tex`:
  * Section 2 (`lem:condition_CLT_alternative`, `eq:lem_CLT_condition_1`,
    `eq:lem_CLT_condition_2`, `eq:lem_CLT_condition_3`, `eq:bound_taylor`).
  * Section 4 (`cor:CLT`).

## Formalization Notes

None for the results formalized in this file.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_20519

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Exponential Taylor remainder bounds (`eq:bound_taylor`) -/

private lemma norm_integral_zero_to_le {f : ℝ → ℂ} (m : ℕ)
    (hm : ∀ t : ℝ, ‖f t‖ ≤ |t| ^ m / (m.factorial : ℝ)) (x : ℝ) :
    ‖∫ t in (0 : ℝ)..x, f t‖ ≤ |x| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hfac : ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hm1_ne : (m + 1 : ℝ) ≠ 0 := by positivity
  rcases le_total 0 x with hx | hx
  · have hnorm : ‖∫ t in (0 : ℝ)..x, f t‖ ≤
        ∫ t in (0 : ℝ)..x, |t| ^ m / (m.factorial : ℝ) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hx ?_ ?_
      · exact ae_of_all _ fun t _ ↦ hm t
      · exact (continuous_abs.pow m |>.div_const _).intervalIntegrable 0 x
    have hcongr : ∫ t in (0 : ℝ)..x, |t| ^ m / (m.factorial : ℝ) =
        ∫ t in (0 : ℝ)..x, t ^ m / (m.factorial : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hx] at ht
      rw [abs_of_nonneg ht.1]
    have hint : ∫ t in (0 : ℝ)..x, t ^ m / (m.factorial : ℝ) =
        |x| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero m),
        sub_zero, abs_of_nonneg hx, hfac]
      field_simp [hm1_ne, hfac_ne]
    exact hnorm.trans_eq (hcongr.trans hint)
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hnorm : ‖∫ t in x..(0 : ℝ), f t‖ ≤
        ∫ t in x..(0 : ℝ), |t| ^ m / (m.factorial : ℝ) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hx ?_ ?_
      · exact ae_of_all _ fun t _ ↦ hm t
      · exact (continuous_abs.pow m |>.div_const _).intervalIntegrable x 0
    have hcongr : ∫ t in x..(0 : ℝ), |t| ^ m / (m.factorial : ℝ) =
        ∫ t in x..(0 : ℝ), (-t) ^ m / (m.factorial : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hx] at ht
      rw [abs_of_nonpos ht.2]
    have hderiv : ∀ t ∈ Set.uIcc x (0 : ℝ),
        HasDerivAt (fun s : ℝ ↦ -((-s) ^ (m + 1)) / ((m + 1).factorial : ℝ))
          ((-t) ^ m / (m.factorial : ℝ)) t := by
      intro t _
      have hs : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
      have hp : HasDerivAt (fun s : ℝ ↦ (-s) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (-t) ^ m * (-1)) t := hs.pow (m + 1)
      have hdiv := (hp.neg).div_const ((m + 1).factorial : ℝ)
      convert hdiv using 1
      rw [hfac]
      push_cast
      field_simp [hm1_ne]
    have hint : ∫ t in x..(0 : ℝ), (-t) ^ m / (m.factorial : ℝ) =
        |x| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((continuous_neg.pow m).div_const _).intervalIntegrable x 0)]
      simp only [neg_zero, zero_pow (Nat.succ_ne_zero m), zero_div, zero_sub, neg_div]
      rw [neg_neg, abs_of_nonpos hx]
    exact hnorm.trans_eq (hcongr.trans hint)

private lemma hasDerivAt_cexp_mul_I_sub_sum (n : ℕ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I) -
        ∑ k ∈ Finset.range (n + 2), ((s : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))
      (Complex.I * (Complex.exp ((t : ℂ) * Complex.I) -
        ∑ k ∈ Finset.range (n + 1), ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
    simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
      (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := hs.cexp
  have hterm : ∀ k ∈ Finset.range (n + 1),
      HasDerivAt (fun s : ℝ ↦ ((s : ℂ) * Complex.I) ^ (k + 1) / ((k + 1).factorial : ℂ))
        (Complex.I * (((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))) t := by
    intro k _
    have hp := (hs.pow (k + 1)).div_const ((k + 1).factorial : ℂ)
    convert hp using 1
    rw [Nat.factorial_succ]
    push_cast
    have hk1 : ((k : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (Nat.succ_ne_zero k)
    field_simp [hk1]
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ k ∈ Finset.range (n + 2),
        ((s : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))
      (Complex.I * ∑ k ∈ Finset.range (n + 1),
        ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) t := by
    have hsplit : (fun s : ℝ ↦ ∑ k ∈ Finset.range (n + 2),
        ((s : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) =
        fun s : ℝ ↦ (∑ k ∈ Finset.range (n + 1), fun s : ℝ ↦
          ((s : ℂ) * Complex.I) ^ (k + 1) / ((k + 1).factorial : ℂ)) s + 1 := by
      ext s
      rw [Finset.sum_range_succ']
      simp
    rw [hsplit]
    have hs' := (HasDerivAt.sum hterm).add_const (1 : ℂ)
    convert hs' using 1
    rw [Finset.mul_sum]
  convert hexp.sub hsum using 1
  ring

private lemma cexp_mul_I_sub_sum_zero (n : ℕ) :
    Complex.exp (((0 : ℝ) : ℂ) * Complex.I) -
      ∑ k ∈ Finset.range (n + 1), (((0 : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih, zero_sub]
    simp

/-- Exponential Taylor remainder bound (`eq:bound_taylor`):
`‖exp(ix) - ∑_{k=0}^n (ix)^k / k!‖ ≤ min (2 |x|^n / n!) (|x|^{n+1} / (n+1)!)`. -/
theorem norm_cexp_mul_I_sub_sum_le (x : ℝ) (n : ℕ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) -
        ∑ k ∈ Finset.range (n + 1), ((x : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)‖ ≤
      min (2 * |x| ^ n / (n.factorial : ℝ)) (|x| ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  induction n generalizing x with
  | zero =>
    have h1 : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_exp_ofReal_mul_I, norm_one]
      norm_num
    have h2 : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I) - 1)
            (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
        intro t _
        have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
          simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
        convert hs.cexp.sub_const (1 : ℂ) using 1
        ring
      have hcont : Continuous (fun t : ℝ ↦ Complex.I * Complex.exp ((t : ℂ) * Complex.I)) := by
        fun_prop
      have hint : Complex.exp ((x : ℂ) * Complex.I) - 1 =
          ∫ t in (0 : ℝ)..x, Complex.I * Complex.exp ((t : ℂ) * Complex.I) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)]
        simp
      rw [hint]
      refine (norm_integral_zero_to_le 0 (fun t ↦ ?_) x).trans_eq (by simp)
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
      simp
    simpa using le_min h1 h2
  | succ n ih =>
    have h1 : ‖Complex.exp ((x : ℂ) * Complex.I) -
        ∑ k ∈ Finset.range (n + 2), ((x : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)‖ ≤
        2 * |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      rw [Finset.sum_range_succ, ← sub_sub]
      refine (norm_sub_le _ _).trans ?_
      have hih := (ih x).trans (min_le_right _ _)
      have hterm : ‖((x : ℂ) * Complex.I) ^ (n + 1) / ((n + 1).factorial : ℂ)‖ =
          |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one, Complex.norm_natCast]
      rw [hterm, mul_div_assoc]
      linarith
    have h2 : ‖Complex.exp ((x : ℂ) * Complex.I) -
        ∑ k ∈ Finset.range (n + 2), ((x : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)‖ ≤
        |x| ^ (n + 2) / ((n + 2).factorial : ℝ) := by
      have hcont : Continuous (fun t : ℝ ↦ Complex.I *
          (Complex.exp ((t : ℂ) * Complex.I) -
            ∑ k ∈ Finset.range (n + 1), ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))) := by
        fun_prop
      have hint : Complex.exp ((x : ℂ) * Complex.I) -
          ∑ k ∈ Finset.range (n + 2), ((x : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) =
          ∫ t in (0 : ℝ)..x, Complex.I * (Complex.exp ((t : ℂ) * Complex.I) -
            ∑ k ∈ Finset.range (n + 1), ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ hasDerivAt_cexp_mul_I_sub_sum n t) (hcont.intervalIntegrable 0 x),
          cexp_mul_I_sub_sum_zero (n + 1), sub_zero]
      rw [hint]
      refine norm_integral_zero_to_le (n + 1) (fun t ↦ ?_) x
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (ih t).trans (min_le_right _ _)
    exact le_min h1 h2

/-- Order-1 exponential Taylor bound (`eq:bound_taylor`, `n = 1`):
`‖exp(ix) - 1 - ix‖ ≤ min (2 |x|) (x^2 / 2)`. -/
theorem norm_cexp_mul_I_sub_one_sub_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I‖ ≤
      min (2 * |x|) (x ^ 2 / 2) := by
  have h := norm_cexp_mul_I_sub_sum_le x 1
  have hsum : ∑ k ∈ Finset.range 2, ((x : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) =
      1 + (x : ℂ) * Complex.I := by
    simp [Finset.sum_range_succ]
  rw [hsum, ← sub_sub] at h
  simpa [sq_abs] using h

/-- Quadratic upper bound for `exp(ix) - 1 - ix`: `‖exp(ix) - 1 - ix‖ ≤ x^2`. -/
theorem norm_cexp_mul_I_sub_one_sub_le_sq (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I‖ ≤ x ^ 2 := by
  exact (norm_cexp_mul_I_sub_one_sub_le x).trans
    ((min_le_right _ _).trans (half_le_self (sq_nonneg x)))

/-- Order-2 exponential Taylor bound (`eq:bound_taylor`, `n = 2`):
`‖exp(ix) - 1 - ix - (ix)^2 / 2‖ ≤ min (x^2) (|x|^3 / 6)`. -/
theorem norm_cexp_mul_I_sub_one_sub_sub_sq_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I -
        ((x : ℂ) * Complex.I) ^ 2 / 2‖ ≤ min (x ^ 2) (|x| ^ 3 / 6) := by
  have h := norm_cexp_mul_I_sub_sum_le x 2
  have hsum : ∑ k ∈ Finset.range 3, ((x : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) =
      1 + (x : ℂ) * Complex.I + ((x : ℂ) * Complex.I) ^ 2 / 2 := by
    simp [Finset.sum_range_succ]
  rw [hsum, ← sub_sub, ← sub_sub] at h
  have hnorm : min (2 * |x| ^ 2 / ((2 : ℕ).factorial : ℝ))
      (|x| ^ 3 / ((3 : ℕ).factorial : ℝ)) = min (x ^ 2) (|x| ^ 3 / 6) := by
    norm_num [Nat.factorial, sq_abs]
  rwa [hnorm] at h

/-! ### Integrability from second moment (`eq:lem_CLT_condition_1`) -/

/-- If `∫ x^2 ∂ν = 1`, then `x ↦ x^2` is `ν`-integrable. -/
theorem integrable_sq_of_integral_sq_eq_one {ν : Measure ℝ} (h : ∫ x, x ^ 2 ∂ν = 1) :
    Integrable (fun x : ℝ ↦ x ^ 2) ν := by
  by_contra hnot
  have hz := MeasureTheory.integral_undef hnot
  linarith

/-- If `x ↦ x^2` is `ν`-integrable, then the Kolmogorov integrand `x ↦ exp(itx) - 1 - itx` is
`ν`-integrable for every `t : ℝ`. -/
theorem integrable_cexp_sub_one_sub_mul_I_of_integrable_sq {ν : Measure ℝ}
    (hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν) (t : ℝ) :
    Integrable (fun x : ℝ ↦
      Complex.exp ((t * x : ℝ) * Complex.I) - 1 - ((t * x : ℝ) : ℂ) * Complex.I) ν := by
  refine (hsq.const_mul (t ^ 2 / 2)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp ((t * x : ℝ) * Complex.I) - 1 -
        ((t * x : ℝ) : ℂ) * Complex.I).aestronglyMeasurable
  · have hbd := (norm_cexp_mul_I_sub_one_sub_le (t * x)).trans (min_le_right _ _)
    have heq : (t * x) ^ 2 / 2 = t ^ 2 / 2 * x ^ 2 := by ring
    rwa [heq] at hbd

/-! ### Characteristic exponent convergence helpers -/

/-- Convergence of the Kolmogorov exponent to `-t^2 / 2` under the tail condition
(`eq:lem_CLT_condition_2`). -/
theorem tendsto_levy_exponent_neg_half_sq {ν : ℕ → Measure ℝ}
    (hν1 : ∀ n, ∫ x, x ^ 2 ∂ν n = 1)
    (hε : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ ∫ x in {y : ℝ | ε < |y|}, x ^ 2 ∂ν n) atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun n ↦ ∫ x,
        (Complex.exp ((t * x : ℝ) * Complex.I) - 1 - ((t * x : ℝ) : ℂ) * Complex.I) ∂ν n)
      atTop (𝓝 (-((t ^ 2 / 2 : ℝ) : ℂ))) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := δ / (|t| ^ 3 + 1)
  have hε_pos : 0 < ε := div_pos hδ (by positivity)
  have hε_bound : ε * |t| ^ 3 / 6 < δ / 2 := by
    have hlt : |t| ^ 3 < 3 * (|t| ^ 3 + 1) := by linarith [pow_nonneg (abs_nonneg t) 3]
    have hmul : δ * |t| ^ 3 < 3 * δ * (|t| ^ 3 + 1) := by nlinarith
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have ht_lim : Tendsto (fun n ↦ t ^ 2 * ∫ x in {y : ℝ | ε < |y|}, x ^ 2 ∂ν n)
      atTop (𝓝 0) := by
    simpa using (hε ε hε_pos).const_mul (t ^ 2)
  rw [Metric.tendsto_atTop] at ht_lim
  rcases ht_lim (δ / 2) (half_pos hδ) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  let g : ℝ → ℂ := fun x ↦
    Complex.exp ((t * x : ℝ) * Complex.I) - 1 - ((t * x : ℝ) : ℂ) * Complex.I -
      (((t * x : ℝ) : ℂ) * Complex.I) ^ 2 / 2
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (ν n) :=
    integrable_sq_of_integral_sq_eq_one (hν1 n)
  have hint1 : Integrable (fun x : ℝ ↦
      Complex.exp ((t * x : ℝ) * Complex.I) - 1 - ((t * x : ℝ) : ℂ) * Complex.I) (ν n) :=
    integrable_cexp_sub_one_sub_mul_I_of_integrable_sq hsq t
  have hfun2 : (fun x : ℝ ↦ (((t * x : ℝ) : ℂ) * Complex.I) ^ 2 / 2) =
      fun x : ℝ ↦ (-((t ^ 2 / 2 : ℝ) : ℂ)) * ((x ^ 2 : ℝ) : ℂ) := by
    ext x; push_cast; rw [mul_pow, Complex.I_sq]; ring
  have hint2 : Integrable (fun x : ℝ ↦ (((t * x : ℝ) : ℂ) * Complex.I) ^ 2 / 2) (ν n) :=
    hfun2 ▸ hsq.ofReal.const_mul _
  have hhalf : ∫ x : ℝ, (((t * x : ℝ) : ℂ) * Complex.I) ^ 2 / 2 ∂ν n =
      -((t ^ 2 / 2 : ℝ) : ℂ) := by
    rw [hfun2, integral_const_mul, integral_complex_ofReal, hν1 n]; simp
  rw [dist_eq_norm, ← hhalf, ← integral_sub hint1 hint2]
  change ‖∫ x : ℝ, g x ∂ν n‖ < δ
  have hnorm_le : ‖∫ x : ℝ, g x ∂ν n‖ ≤ ∫ x : ℝ, ‖g x‖ ∂ν n :=
    norm_integral_le_integral_norm _
  have hs1 : MeasurableSet {y : ℝ | |y| ≤ ε} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hcompl : {y : ℝ | |y| ≤ ε}ᶜ = {y : ℝ | ε < |y|} := by ext y; simp [not_le]
  have hs2 : MeasurableSet {y : ℝ | ε < |y|} := hcompl ▸ hs1.compl
  have hg_int : Integrable g (ν n) := hint1.sub hint2
  have hsplit : ∫ x : ℝ, ‖g x‖ ∂ν n =
      (∫ x in {y : ℝ | |y| ≤ ε}, ‖g x‖ ∂ν n) + (∫ x in {y : ℝ | ε < |y|}, ‖g x‖ ∂ν n) := by
    rw [← hcompl]; exact (integral_add_compl hs1 hg_int.norm).symm
  have hle1 : ∫ x in {y : ℝ | |y| ≤ ε}, ‖g x‖ ∂ν n ≤ ε * |t| ^ 3 / 6 := by
    have hpt : ∫ x in {y : ℝ | |y| ≤ ε}, ‖g x‖ ∂ν n ≤
        ∫ x in {y : ℝ | |y| ≤ ε}, (ε * |t| ^ 3 / 6) * x ^ 2 ∂ν n := by
      refine setIntegral_mono_on hg_int.norm.integrableOn
        (hsq.integrableOn.const_mul _) hs1 fun x (hx : |x| ≤ ε) ↦ ?_
      have hbd := (norm_cexp_mul_I_sub_one_sub_sub_sq_le (t * x)).trans (min_le_right _ _)
      have hcub : |t * x| ^ 3 / 6 ≤ (ε * |t| ^ 3 / 6) * x ^ 2 := by
        rw [abs_mul, mul_pow, show |x| ^ 3 = |x| * x ^ 2 by rw [← sq_abs x]; ring]
        have : |t| ^ 3 * (|x| * x ^ 2) ≤ |t| ^ 3 * (ε * x ^ 2) := by gcongr
        linarith
      exact hbd.trans hcub
    rw [integral_const_mul] at hpt
    have hset : ∫ x in {y : ℝ | |y| ≤ ε}, x ^ 2 ∂ν n ≤ 1 := by
      rw [← hν1 n]; exact setIntegral_le_integral hsq (ae_of_all _ fun _ ↦ sq_nonneg _)
    calc ∫ x in {y : ℝ | |y| ≤ ε}, ‖g x‖ ∂ν n
        ≤ (ε * |t| ^ 3 / 6) * ∫ x in {y : ℝ | |y| ≤ ε}, x ^ 2 ∂ν n := hpt
      _ ≤ (ε * |t| ^ 3 / 6) * 1 := by gcongr
      _ = ε * |t| ^ 3 / 6 := mul_one _
  have hle2 : ∫ x in {y : ℝ | ε < |y|}, ‖g x‖ ∂ν n ≤
      t ^ 2 * ∫ x in {y : ℝ | ε < |y|}, x ^ 2 ∂ν n := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hg_int.norm.integrableOn
      (hsq.integrableOn.const_mul _) hs2 fun x _ ↦ ?_
    have hbd := (norm_cexp_mul_I_sub_one_sub_sub_sq_le (t * x)).trans (min_le_left _ _)
    linarith [show (t * x) ^ 2 = t ^ 2 * x ^ 2 by ring]
  have htail_lt : t ^ 2 * ∫ x in {y : ℝ | ε < |y|}, x ^ 2 ∂ν n < δ / 2 := by
    have hN' := hN n hn
    rw [Real.dist_eq, sub_zero] at hN'
    exact (le_abs_self _).trans_lt hN'
  linarith

/-- Convergence of the Kolmogorov exponent to `0` under the body condition
(`eq:lem_CLT_condition_3`). -/
theorem tendsto_levy_exponent_zero {ν : ℕ → Measure ℝ}
    (hν1 : ∀ n, ∫ x, x ^ 2 ∂ν n = 1)
    (hε : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ ∫ x in {y : ℝ | |y| ≤ ε}, x ^ 2 ∂ν n) atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun n ↦ ∫ x,
        (Complex.exp ((t * x : ℝ) * Complex.I) - 1 - ((t * x : ℝ) : ℂ) * Complex.I) ∂ν n)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := (4 * |t| + 1) / δ
  have hε_pos : 0 < ε := div_pos (by positivity) hδ
  have hε_bound : 2 * |t| / ε < δ / 2 := by
    dsimp [ε]
    rw [div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_nonneg t]
  have ht_lim : Tendsto (fun n ↦ (t ^ 2 / 2) * ∫ x in {y : ℝ | |y| ≤ ε}, x ^ 2 ∂ν n)
      atTop (𝓝 0) := by
    simpa using (hε ε hε_pos).const_mul (t ^ 2 / 2)
  rw [Metric.tendsto_atTop] at ht_lim
  rcases ht_lim (δ / 2) (half_pos hδ) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  let g : ℝ → ℂ := fun x ↦
    Complex.exp ((t * x : ℝ) * Complex.I) - 1 - ((t * x : ℝ) : ℂ) * Complex.I
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (ν n) :=
    integrable_sq_of_integral_sq_eq_one (hν1 n)
  have hint1 : Integrable g (ν n) :=
    integrable_cexp_sub_one_sub_mul_I_of_integrable_sq hsq t
  rw [dist_zero_right]
  change ‖∫ x : ℝ, g x ∂ν n‖ < δ
  have hnorm_le : ‖∫ x : ℝ, g x ∂ν n‖ ≤ ∫ x : ℝ, ‖g x‖ ∂ν n :=
    norm_integral_le_integral_norm _
  have hs1 : MeasurableSet {y : ℝ | |y| ≤ ε} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hcompl : {y : ℝ | |y| ≤ ε}ᶜ = {y : ℝ | ε < |y|} := by ext y; simp [not_le]
  have hs2 : MeasurableSet {y : ℝ | ε < |y|} := hcompl ▸ hs1.compl
  have hsplit : ∫ x : ℝ, ‖g x‖ ∂ν n =
      (∫ x in {y : ℝ | |y| ≤ ε}, ‖g x‖ ∂ν n) + (∫ x in {y : ℝ | ε < |y|}, ‖g x‖ ∂ν n) := by
    rw [← hcompl]; exact (integral_add_compl hs1 hint1.norm).symm
  have hle1 : ∫ x in {y : ℝ | |y| ≤ ε}, ‖g x‖ ∂ν n ≤
      (t ^ 2 / 2) * ∫ x in {y : ℝ | |y| ≤ ε}, x ^ 2 ∂ν n := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint1.norm.integrableOn
      (hsq.integrableOn.const_mul _) hs1 fun x _ ↦ ?_
    have hbd := (norm_cexp_mul_I_sub_one_sub_le (t * x)).trans (min_le_right _ _)
    linarith [show (t * x) ^ 2 / 2 = t ^ 2 / 2 * x ^ 2 by ring]
  have hle2 : ∫ x in {y : ℝ | ε < |y|}, ‖g x‖ ∂ν n ≤ 2 * |t| / ε := by
    have hpt : ∫ x in {y : ℝ | ε < |y|}, ‖g x‖ ∂ν n ≤
        ∫ x in {y : ℝ | ε < |y|}, (2 * |t| / ε) * x ^ 2 ∂ν n := by
      refine setIntegral_mono_on hint1.norm.integrableOn
        (hsq.integrableOn.const_mul _) hs2 fun x (hx : ε < |x|) ↦ ?_
      have hbd := (norm_cexp_mul_I_sub_one_sub_le (t * x)).trans (min_le_left _ _)
      have hlin : 2 * |t * x| ≤ (2 * |t| / ε) * x ^ 2 := by
        rw [abs_mul, div_mul_eq_mul_div, le_div_iff₀ hε_pos, ← sq_abs x]
        calc 2 * (|t| * |x|) * ε ≤ 2 * (|t| * |x|) * |x| := by gcongr
          _ = 2 * |t| * |x| ^ 2 := by ring
      exact hbd.trans hlin
    rw [integral_const_mul] at hpt
    have hset : ∫ x in {y : ℝ | ε < |y|}, x ^ 2 ∂ν n ≤ 1 := by
      rw [← hν1 n]; exact setIntegral_le_integral hsq (ae_of_all _ fun _ ↦ sq_nonneg _)
    calc ∫ x in {y : ℝ | ε < |y|}, ‖g x‖ ∂ν n
        ≤ (2 * |t| / ε) * ∫ x in {y : ℝ | ε < |y|}, x ^ 2 ∂ν n := hpt
      _ ≤ (2 * |t| / ε) * 1 := by gcongr
      _ = 2 * |t| / ε := mul_one _
  have hbody_lt : (t ^ 2 / 2) * ∫ x in {y : ℝ | |y| ≤ ε}, x ^ 2 ∂ν n < δ / 2 := by
    have hN' := hN n hn
    rw [Real.dist_eq, sub_zero] at hN'
    exact (le_abs_self _).trans_lt hN'
  linarith

/-! ### Lemma `lem:condition_CLT_alternative` -/

private lemma tendsto_cexp_levy_gaussian {ν : ℕ → Measure ℝ}
    (hν1 : ∀ n, ∫ x, x ^ 2 ∂ν n = 1)
    (hε : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ ∫ x in {y : ℝ | ε < |y|}, x ^ 2 ∂ν n) atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun n ↦ Complex.exp (∫ x, (Complex.exp ((t * x : ℝ) * Complex.I) - 1 -
        ((t * x : ℝ) : ℂ) * Complex.I) ∂ν n))
      atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
  rw [ProbabilityTheory.charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one,
    Complex.ofReal_one, one_mul, zero_sub]
  have hlim : Tendsto (fun n ↦ Complex.exp (∫ x,
      (Complex.exp ((t * x : ℝ) * Complex.I) - 1 - ((t * x : ℝ) : ℂ) * Complex.I) ∂ν n))
      atTop (𝓝 (Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)))) :=
    (Complex.continuous_exp.tendsto _).comp (tendsto_levy_exponent_neg_half_sq hν1 hε t)
  rwa [show -((t ^ 2 / 2 : ℝ) : ℂ) = -((t : ℂ) ^ 2 / 2) by push_cast; ring] at hlim

private lemma tendsto_cexp_levy_dirac {ν : ℕ → Measure ℝ}
    (hν1 : ∀ n, ∫ x, x ^ 2 ∂ν n = 1)
    (hε : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ ∫ x in {y : ℝ | |y| ≤ ε}, x ^ 2 ∂ν n) atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun n ↦ Complex.exp (∫ x, (Complex.exp ((t * x : ℝ) * Complex.I) - 1 -
        ((t * x : ℝ) : ℂ) * Complex.I) ∂ν n))
      atTop (𝓝 (charFun (Measure.dirac (0 : ℝ)) t)) := by
  rw [MeasureTheory.charFun_dirac]
  have hlim : Tendsto (fun n ↦ Complex.exp (∫ x,
      (Complex.exp ((t * x : ℝ) * Complex.I) - 1 - ((t * x : ℝ) : ℂ) * Complex.I) ∂ν n))
      atTop (𝓝 (Complex.exp 0)) :=
    (Complex.continuous_exp.tendsto 0).comp (tendsto_levy_exponent_zero hν1 hε t)
  rwa [show (0 : ℂ) = ((inner ℝ (0 : ℝ) t : ℝ) : ℂ) * Complex.I by simp] at hlim

/-- Law-level version of `lem:condition_CLT_alternative`(a): convergence to the standard
Gaussian law `𝒩(0, 1)`. -/
theorem tendsto_gaussianReal_of_levy_tail_sq_tendsto_zero
    {μ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μ n)] {ν : ℕ → Measure ℝ}
    (hcf : ∀ n (t : ℝ), charFun (μ n) t =
      Complex.exp (∫ x, (Complex.exp ((t * x : ℝ) * Complex.I) - 1 -
        ((t * x : ℝ) : ℂ) * Complex.I) ∂ν n))
    (hν1 : ∀ n, ∫ x, x ^ 2 ∂ν n = 1)
    (hε : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ ∫ x in {y : ℝ | ε < |y|}, x ^ 2 ∂ν n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ n).toProbabilityMeasure) atTop
      (𝓝 ((gaussianReal 0 1).toProbabilityMeasure)) := by
  refine MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
  simp_rw [Measure.coe_toProbabilityMeasure, hcf]
  exact tendsto_cexp_levy_gaussian hν1 hε t

/-- Law-level version of `lem:condition_CLT_alternative`(b): convergence to `δ_0`. -/
theorem tendsto_dirac_zero_of_levy_body_sq_tendsto_zero
    {μ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μ n)] {ν : ℕ → Measure ℝ}
    (hcf : ∀ n (t : ℝ), charFun (μ n) t =
      Complex.exp (∫ x, (Complex.exp ((t * x : ℝ) * Complex.I) - 1 -
        ((t * x : ℝ) : ℂ) * Complex.I) ∂ν n))
    (hν1 : ∀ n, ∫ x, x ^ 2 ∂ν n = 1)
    (hε : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ ∫ x in {y : ℝ | |y| ≤ ε}, x ^ 2 ∂ν n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ n).toProbabilityMeasure) atTop
      (𝓝 ((Measure.dirac (0 : ℝ)).toProbabilityMeasure)) := by
  refine MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
  simp_rw [Measure.coe_toProbabilityMeasure, hcf]
  exact tendsto_cexp_levy_dirac hν1 hε t

/-- Random-variable version of `lem:condition_CLT_alternative`(a): convergence in distribution to
a standard Gaussian random variable. -/
theorem tendstoInDistribution_gaussianReal_of_levy_tail_sq_tendsto_zero
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → ℝ} (hX : ∀ n, AEMeasurable (X n) (P n))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P')
    {ν : ℕ → Measure ℝ}
    (hcf : ∀ n (t : ℝ), charFun ((P n).map (X n)) t =
      Complex.exp (∫ x, (Complex.exp ((t * x : ℝ) * Complex.I) - 1 -
        ((t * x : ℝ) : ℂ) * Complex.I) ∂ν n))
    (hν1 : ∀ n, ∫ x, x ^ 2 ∂ν n = 1)
    (hε : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ ∫ x in {y : ℝ | ε < |y|}, x ^ 2 ∂ν n) atTop (𝓝 0)) :
    TendstoInDistribution X atTop Z P P' := by
  refine MeasureTheory.TendstoInDistribution.of_tendsto_charFun hX hZ.aemeasurable fun t ↦ ?_
  rw [hZ.map_eq]
  simp_rw [hcf]
  exact tendsto_cexp_levy_gaussian hν1 hε t

/-- Random-variable version of `lem:condition_CLT_alternative`(b): convergence in distribution to
`0`. -/
theorem tendstoInDistribution_zero_of_levy_body_sq_tendsto_zero
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → ℝ} (hX : ∀ n, AEMeasurable (X n) (P n))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (Measure.dirac (0 : ℝ)) P')
    {ν : ℕ → Measure ℝ}
    (hcf : ∀ n (t : ℝ), charFun ((P n).map (X n)) t =
      Complex.exp (∫ x, (Complex.exp ((t * x : ℝ) * Complex.I) - 1 -
        ((t * x : ℝ) : ℂ) * Complex.I) ∂ν n))
    (hν1 : ∀ n, ∫ x, x ^ 2 ∂ν n = 1)
    (hε : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ ∫ x in {y : ℝ | |y| ≤ ε}, x ^ 2 ∂ν n) atTop (𝓝 0)) :
    TendstoInDistribution X atTop Z P P' := by
  refine MeasureTheory.TendstoInDistribution.of_tendsto_charFun hX hZ.aemeasurable fun t ↦ ?_
  rw [hZ.map_eq]
  simp_rw [hcf]
  exact tendsto_cexp_levy_dirac hν1 hε t

/-! ### Corollary `cor:CLT` -/

/-- If `Z` has law `zLaw d k h`, then `Z / σ_{d,k}` has law `zStarLaw d k h`. -/
theorem hasLaw_div_sigma {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {d k : ℕ} (h : IsAdmissible d k) {Z : Ω → ℝ} (hZ : HasLaw Z (zLaw d k h) P) :
    HasLaw (fun ω ↦ Z ω / sigma d k) (zStarLaw d k h) P := by
  have hm : Measurable (fun x : ℝ ↦ x / sigma d k) := by fun_prop
  refine ⟨hm.comp_aemeasurable hZ.aemeasurable, ?_⟩
  rw [← Function.comp_def (fun x : ℝ ↦ x / sigma d k) Z,
    ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hZ.aemeasurable,
    hZ.map_eq, zStarLaw_def]

private lemma tendsto_integral_body_sq_nuStar_zero {d k : ℕ → ℕ}
    (hadm : ∀ n, IsAdmissible (d n) (k n))
    (htail : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ tailSecondMoment (d n) (k n) ε) atTop (𝓝 1))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ ∫ x in {y : ℝ | |y| ≤ ε}, x ^ 2 ∂nuStar (d n) (k n)) atTop (𝓝 0) := by
  have hs1 : MeasurableSet {y : ℝ | |y| ≤ ε} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hcompl : {y : ℝ | |y| ≤ ε}ᶜ = {y : ℝ | ε < |y|} := by
    ext y; simp [not_le]
  have heq : (fun n ↦ ∫ x in {y : ℝ | |y| ≤ ε}, x ^ 2 ∂nuStar (d n) (k n)) =
      fun n ↦ 1 - tailSecondMoment (d n) (k n) ε := by
    ext n
    have hsplit := integral_add_compl hs1 (integrable_sq_nuStar (hadm n))
    rw [hcompl, ← tailSecondMoment_def, integral_sq_nuStar (hadm n)] at hsplit
    linarith
  rw [heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (htail ε hε)

/-- Law-level Gaussian convergence (`cor:CLT`, part 1): if `J(d_n, k_n, ε) → 0` for all
`ε > 0`, then `Z^*_{d_n, k_n} → 𝒩(0, 1)` in law. -/
theorem cor_CLT_gaussian {d k : ℕ → ℕ} (hadm : ∀ n, IsAdmissible (d n) (k n))
    (htail : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ tailSecondMoment (d n) (k n) ε) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (zStarLaw (d n) (k n) (hadm n)).toProbabilityMeasure) atTop
      (𝓝 ((gaussianReal 0 1).toProbabilityMeasure)) :=
  tendsto_gaussianReal_of_levy_tail_sq_tendsto_zero
    (fun n t ↦ charFun_zStarLaw (hadm n) t)
    (fun n ↦ integral_sq_nuStar (hadm n))
    (fun ε hε ↦ by simpa only [tailSecondMoment_def] using htail ε hε)

/-- Law-level degenerate convergence (`cor:CLT`, part 2): if `J(d_n, k_n, ε) → 1` for all
`ε > 0`, then `Z^*_{d_n, k_n} → 0` in law. -/
theorem cor_CLT_zero {d k : ℕ → ℕ} (hadm : ∀ n, IsAdmissible (d n) (k n))
    (htail : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ tailSecondMoment (d n) (k n) ε) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (zStarLaw (d n) (k n) (hadm n)).toProbabilityMeasure) atTop
      (𝓝 ((Measure.dirac (0 : ℝ)).toProbabilityMeasure)) :=
  tendsto_dirac_zero_of_levy_body_sq_tendsto_zero
    (fun n t ↦ charFun_zStarLaw (hadm n) t)
    (fun n ↦ integral_sq_nuStar (hadm n))
    (tendsto_integral_body_sq_nuStar_zero hadm htail)

/-- Random-variable Gaussian convergence (`cor:CLT`, part 1) for any sequence of random variables
`Z n` with laws `zLaw (d n) (k n) (hadm n)`. -/
theorem cor_CLT_gaussian_tendstoInDistribution {d k : ℕ → ℕ}
    (hadm : ∀ n, IsAdmissible (d n) (k n))
    (htail : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ tailSecondMoment (d n) (k n) ε) atTop (𝓝 0))
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : ∀ n, Ω n → ℝ} (hZ : ∀ n, HasLaw (Z n) (zLaw (d n) (k n) (hadm n)) (P n))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ Z n ω / sigma (d n) (k n)) atTop W P P' := by
  have hlaw := fun n ↦ hasLaw_div_sigma (hadm n) (hZ n)
  exact tendstoInDistribution_gaussianReal_of_levy_tail_sq_tendsto_zero
    (fun n ↦ (hlaw n).aemeasurable) hW
    (fun n t ↦ by rw [(hlaw n).map_eq, charFun_zStarLaw (hadm n) t])
    (fun n ↦ integral_sq_nuStar (hadm n))
    (fun ε hε ↦ by simpa only [tailSecondMoment_def] using htail ε hε)

/-- Random-variable degenerate convergence (`cor:CLT`, part 2) for any sequence of random
variables `Z n` with laws `zLaw (d n) (k n) (hadm n)`. -/
theorem cor_CLT_zero_tendstoInDistribution {d k : ℕ → ℕ}
    (hadm : ∀ n, IsAdmissible (d n) (k n))
    (htail : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ tailSecondMoment (d n) (k n) ε) atTop (𝓝 1))
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : ∀ n, Ω n → ℝ} (hZ : ∀ n, HasLaw (Z n) (zLaw (d n) (k n) (hadm n)) (P n))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (Measure.dirac (0 : ℝ)) P') :
    TendstoInDistribution (fun n ω ↦ Z n ω / sigma (d n) (k n)) atTop W P P' := by
  have hlaw := fun n ↦ hasLaw_div_sigma (hadm n) (hZ n)
  exact tendstoInDistribution_zero_of_levy_body_sq_tendsto_zero
    (fun n ↦ (hlaw n).aemeasurable) hW
    (fun n t ↦ by rw [(hlaw n).map_eq, charFun_zStarLaw (hadm n) t])
    (fun n ↦ integral_sq_nuStar (hadm n))
    (tendsto_integral_body_sq_nuStar_zero hadm htail)

end Papers.arxiv_2511_20519
