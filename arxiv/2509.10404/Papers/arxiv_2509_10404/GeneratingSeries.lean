module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, Jongkyum Kwon,
   Kyo-Shin Hwang, "Recurrence relations for harmonic and derangement numbers",
   arXiv:2509.10404, https://arxiv.org/abs/2509.10404. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10404.DegenerateHyperharmonic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Real-Analytic Generating Functions and $\lambda \to 0$ Classical Limits

This module formalizes the real-analytic generating function expansions (`HasSum` on $|t| < 1$)
and $\lambda \to 0$ limiting identities in Section 1 of Kim, Kim, Kwon, and Hwang
(`arXiv:2509.10404`).

## Main declarations

- `Papers.arxiv_2509_10404.hasSum_numDerangements_div_factorial`: Equation `(2)` real
  exponential generating function for `numDerangements`.
- `Papers.arxiv_2509_10404.hasSum_harmonic_mul_pow`,
  `Papers.arxiv_2509_10404.hasSum_hyperharmonic_mul_pow`: Equations `(4)` and `(11)` real
  ordinary generating functions for `harmonic` and `Harmonic.hyperharmonic`.
- `Papers.arxiv_2509_10404.tendsto_degenerateLog_zero`,
  `Papers.arxiv_2509_10404.hasSum_degenerateLog_one_add`,
  `Papers.arxiv_2509_10404.hasSum_degenerateLog_one_add_factorial`: classical limit
  $\lim_{\lambda \to 0} \log_\lambda(t) = \log(t)$ and Taylor expansions of $\log_\lambda(1+t)$.
- `Papers.arxiv_2509_10404.tendsto_degenerateHarmonic_zero`,
  `Papers.arxiv_2509_10404.hasSum_degenerateHarmonic_mul_pow`: classical limit
  $\lim_{\lambda \to 0} H_{n,\lambda} = H_n$ and Equation `(8)` real generating function.
- `Papers.arxiv_2509_10404.tendsto_degenerateHyperharmonic_zero`,
  `Papers.arxiv_2509_10404.hasSum_degenerateHyperharmonic_mul_pow`: classical limit
  $\lim_{\lambda \to 0} H_{n,\lambda}^{(r)} = H_n^{(r)}$ and real generating function for
  $H_{n,\lambda}^{(r)}$.

## Source correspondence

- `recurrences_for_harmonic_and_derangement_numbers.tex` (Section 1):
  - Equation `(2)` (analytic): `hasSum_numDerangements_div_factorial`.
  - Equations `(4)` and `(11)` (analytic): `hasSum_harmonic_mul_pow`,
    `hasSum_hyperharmonic_mul_pow`.
  - Equation `(5)` limit and Equation `(6)` series: `tendsto_degenerateLog_zero`,
    `hasSum_degenerateLog_one_add`, `hasSum_degenerateLog_one_add_factorial`.
  - Equation `(7)` limit and Equation `(8)` (analytic): `tendsto_degenerateHarmonic_zero`,
    `hasSum_degenerateHarmonic_mul_pow`.
  - Unnumbered hyperharmonic generating function and limit:
    `hasSum_degenerateHyperharmonic_mul_pow`, `tendsto_degenerateHyperharmonic_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset PaperLib
open scoped Topology PowerSeries

namespace Papers.arxiv_2509_10404

/-! ### Private analytic helpers -/

private lemma mem_eball_zero_one_of_abs_lt_one {t : ℝ} (ht : |t| < 1) :
    t ∈ Metric.eball (0 : ℝ) 1 := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, ENNReal.ofReal_lt_one]
  exact ht

private lemma ring_choose_neg_one_real (n : ℕ) :
    Ring.choose (-1 : ℝ) n = (-1 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Ring.choose_succ_succ (-1 : ℝ) n
    rw [neg_add_cancel, Ring.choose_zero_succ] at h
    calc
      Ring.choose (-1 : ℝ) (n + 1) = -Ring.choose (-1 : ℝ) n := by linear_combination -h
      _ = -(-1 : ℝ) ^ n := by rw [ih]
      _ = (-1 : ℝ) ^ (n + 1) := by rw [pow_succ', neg_one_mul]

private lemma succ_mul_choose_real (lam : ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * Ring.choose lam (k + 1) = lam * Ring.choose (lam - 1) k := by
  have h := Ring.choose_add_smul_choose (r := lam - 1) (n := k) (k := 1)
  rw [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul] at h
  have h1 : lam - 1 + (1 : ℕ) = lam := by push_cast; ring
  rwa [h1] at h

private lemma succ_mul_choose_sub_one_real (r : ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * Ring.choose r (k + 1) = (r - (k : ℝ)) * Ring.choose r k := by
  have h := Ring.choose_smul_choose r (Nat.le_succ k)
  rw [Nat.choose_succ_self_right, show k.succ - k = 1 by omega, Ring.choose_one_right,
    nsmul_eq_mul, mul_comm (Ring.choose r k)] at h
  exact h

private lemma continuous_ring_choose_sub_one (m : ℕ) :
    Continuous (fun lam : ℝ ↦ Ring.choose (lam - 1) m) := by
  induction m with
  | zero =>
    simpa using (continuous_const : Continuous (fun _ : ℝ ↦ (1 : ℝ)))
  | succ k ih =>
    have hm1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hfun : (fun lam : ℝ ↦ Ring.choose (lam - 1) (k + 1)) =
        fun lam : ℝ ↦ (((k + 1 : ℕ) : ℝ)⁻¹ * (lam - 1 - (k : ℝ))) * Ring.choose (lam - 1) k := by
      ext lam
      have h := succ_mul_choose_sub_one_real (lam - 1) k
      calc
        Ring.choose (lam - 1) (k + 1)
            = (((k + 1 : ℕ) : ℝ)⁻¹) * (((k + 1 : ℕ) : ℝ) * Ring.choose (lam - 1) (k + 1)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hm1, one_mul]
        _ = (((k + 1 : ℕ) : ℝ)⁻¹ * (lam - 1 - (k : ℝ))) * Ring.choose (lam - 1) k := by
              rw [h]; ring
    rw [hfun]
    exact (continuous_const.mul ((continuous_id.sub continuous_const).sub continuous_const)).mul ih

/-! ### 1. Real-analytic generating functions for derangement and harmonic numbers -/

section RealGeneratingSeries

/-- Real-analytic exponential generating function
$\sum_{n=0}^{\infty} D_n \frac{t^n}{n!} = \frac{1}{1 - t} e^{-t}$ for $|t| < 1$. -/
theorem hasSum_numDerangements_div_factorial {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (numDerangements n : ℝ) * (t ^ n / (n.factorial : ℝ)))
      ((1 - t)⁻¹ * Real.exp (-t)) := by
  have hgeom : HasSum (fun n : ℕ ↦ t ^ n) (1 - t)⁻¹ :=
    hasSum_geometric_of_abs_lt_one ht
  have hexp : HasSum (fun n : ℕ ↦ (-t) ^ n / (n.factorial : ℝ)) (Real.exp (-t)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (-t)
    rwa [← Real.exp_eq_exp_ℝ] at h
  have hcauchy := hasSum_sum_range_mul_of_summable_norm
    (summable_geometric_of_abs_lt_one ht).norm
    (NormedSpace.expSeries_div_summable (-t)).norm
  rw [hgeom.tsum_eq, hexp.tsum_eq] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  rw [numDerangements_eq_factorial_mul_altSum (R := ℝ), Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [← Finset.sum_range_reflect]
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hnk : n + 1 - 1 - k = n - k := by omega
  have hnn : n - (n - k) = k := Nat.sub_sub_self hkn
  rw [hnk, hnn]
  simp only [eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
  rw [show t ^ n = t ^ (n - k) * t ^ k by rw [← pow_add, Nat.sub_add_cancel hkn],
    neg_eq_neg_one_mul, mul_pow]
  field_simp [hn0]
  ring

/-- Real-analytic ordinary generating function
$\sum_{n=0}^{\infty} H_n t^n = \frac{1}{1 - t} \log\left(\frac{1}{1 - t}\right)$
for $|t| < 1$. -/
theorem hasSum_harmonic_mul_pow {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * t ^ n) ((1 - t)⁻¹ * Real.log ((1 - t)⁻¹)) := by
  have h1t : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  have hz : ‖(t : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using ht
  have hc := Complex.hasSum_hyperharmonic 1 hz
  have hre := Complex.reCLM.hasSum hc
  have hlog : (Complex.log ((1 - t : ℝ) : ℂ)).re = Real.log (1 - t) := by
    rw [← Complex.ofReal_log h1t.le, Complex.ofReal_re]
  have hmul : (-Complex.log (1 - (t : ℂ)) / (1 - (t : ℂ)) ^ (1 : ℕ)).re =
      (1 - t)⁻¹ * Real.log ((1 - t)⁻¹) := by
    rw [div_eq_mul_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv, Complex.mul_re, Complex.neg_re, Complex.neg_im, hlog,
      Complex.ofReal_re, Complex.ofReal_im, Real.log_inv]
    ring
  rw [Complex.reCLM_apply, hmul] at hre
  refine hre.congr_fun fun n ↦ ?_
  have h1 : Harmonic.hyperharmonic 1 n = harmonic n := by
    simp [Harmonic.hyperharmonic_succ_left_eq_choose_mul_sub 0 n]
  simp [h1, ← Complex.ofReal_pow]

/-- Real-analytic ordinary generating function
$\sum_{n=0}^{\infty} H_n^{(r)} t^n = \frac{1}{(1 - t)^r} \log\left(\frac{1}{1 - t}\right)$
for all $r \ge 0$ and $|t| < 1$. -/
theorem hasSum_hyperharmonic_mul_pow (r : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (Harmonic.hyperharmonic r n : ℝ) * t ^ n)
      (((1 - t)⁻¹) ^ r * Real.log ((1 - t)⁻¹)) := by
  have h1t : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  have hz : ‖(t : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using ht
  have hc := Complex.hasSum_hyperharmonic r hz
  have hre := Complex.reCLM.hasSum hc
  have hlog : (Complex.log ((1 - t : ℝ) : ℂ)).re = Real.log (1 - t) := by
    rw [← Complex.ofReal_log h1t.le, Complex.ofReal_re]
  have hmul : (-Complex.log (1 - (t : ℂ)) / (1 - (t : ℂ)) ^ r).re =
      ((1 - t)⁻¹) ^ r * Real.log ((1 - t)⁻¹) := by
    rw [div_eq_mul_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv, Complex.mul_re, Complex.neg_re, Complex.neg_im, hlog,
      Complex.ofReal_re, Complex.ofReal_im, Real.log_inv]
    ring
  rw [Complex.reCLM_apply, hmul] at hre
  refine hre.congr_fun fun n ↦ ?_
  simp [← Complex.ofReal_pow]

end RealGeneratingSeries

/-! ### 2. Degenerate logarithm limit and Taylor expansions -/

section DegenerateLogAnalytic

/-- Classical limit $\lim_{\lambda \to 0} \log_\lambda(t) = \log(t)$ for every $t > 0$. -/
theorem tendsto_degenerateLog_zero {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateLog lam t) (𝓝 0) (𝓝 (Real.log t)) := by
  have hderiv : HasDerivAt (fun lam : ℝ ↦ t ^ lam) (Real.log t) 0 := by
    have h1 : HasDerivAt (fun lam : ℝ ↦ Real.exp (Real.log t * lam)) (Real.log t) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (Real.log t)).exp
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun lam ↦ ?_)
    dsimp only
    rw [Real.rpow_def_of_pos ht]
  have hslope : Filter.Tendsto (fun lam : ℝ ↦ (t ^ lam - 1) / lam) (𝓝[≠] 0) (𝓝 (Real.log t)) := by
    simpa [Real.rpow_zero, div_eq_inv_mul] using hderiv.tendsto_slope_zero
  have hwithin : Filter.Tendsto (fun lam : ℝ ↦ degenerateLog lam t) (𝓝[≠] 0) (𝓝 (Real.log t)) := by
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hne
    exact (degenerateLog_of_ne_zero hne t).symm
  rw [← nhdsNE_sup_pure (0 : ℝ)]
  refine hwithin.sup ?_
  simpa [degenerateLog_zero_left] using tendsto_pure_nhds (fun lam : ℝ ↦ degenerateLog lam t) 0

/-- Taylor expansion
$\log_\lambda(1 + t) = \sum_{n=1}^{\infty} \binom{\lambda - 1}{n - 1} \frac{t^n}{n}$
for $|t| < 1$. -/
theorem hasSum_degenerateLog_one_add (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦
        if n = 0 then (0 : ℝ) else Ring.choose (lam - 1) (n - 1) * (t ^ n / (n : ℝ)))
      (degenerateLog lam (1 + t)) := by
  have ht_ball := mem_eball_zero_one_of_abs_lt_one ht
  by_cases hlam : lam = 0
  · subst hlam
    rw [degenerateLog_zero_left]
    have hneg_t : |-t| < 1 := by simpa using ht
    let f : ℕ → ℝ := fun n ↦
      if n = 0 then 0 else Ring.choose ((0 : ℝ) - 1) (n - 1) * (t ^ n / (n : ℝ))
    have hf0 : ∑ i ∈ Finset.range 1, f i = 0 := by simp [f]
    have hlog2 := (Real.hasSum_pow_div_log_of_abs_lt_one hneg_t).neg
    rw [neg_neg, sub_neg_eq_add] at hlog2
    have hshift : HasSum (fun n ↦ f (n + 1)) (Real.log (1 + t) - ∑ i ∈ Finset.range 1, f i) := by
      rw [hf0, sub_zero]
      refine hlog2.congr_fun fun n ↦ ?_
      have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
      dsimp only [f]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Nat.add_sub_cancel, zero_sub,
        ring_choose_neg_one_real, neg_eq_neg_one_mul t, mul_pow, pow_succ]
      push_cast
      ring
    simpa [f, sub_add_cancel] using (hasSum_nat_add_iff 1).mp hshift
  · rw [degenerateLog_of_ne_zero hlam]
    have hbin : HasSum (fun n : ℕ ↦ Ring.choose lam n * t ^ n) ((1 + t) ^ lam) := by
      have h0 := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := lam)).hasSum ht_ball
      rw [zero_add] at h0
      refine h0.congr_fun fun n ↦ ?_
      rw [_root_.binomialSeries_apply]
      simp [mul_comm]
    have hsub := hbin.sub
      (hasSum_single (0 : ℕ) (f := fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0)
        fun n hn ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hn))
    simp only [↓reduceIte] at hsub
    have hdiv := hsub.div_const lam
    refine hdiv.congr_fun fun n ↦ ?_
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one]
      have hsucc := succ_mul_choose_real lam m
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      calc
        Ring.choose (lam - 1) m * (t ^ (m + 1) / ((m : ℝ) + 1))
            = (lam * Ring.choose (lam - 1) m) * t ^ (m + 1) / (lam * ((m : ℝ) + 1)) := by
              field_simp [hlam, hm1]
        _ = (((m : ℝ) + 1) * Ring.choose lam (m + 1)) * t ^ (m + 1) / (lam * ((m : ℝ) + 1)) := by
              rw [← Nat.cast_add_one, hsucc]
        _ = (Ring.choose lam (m + 1) * t ^ (m + 1) - 0) / lam := by
              field_simp [hlam, hm1]; ring

private lemma degenerateDescFactorial_succ_one_real (lam : ℝ) (m : ℕ) :
    degenerateDescFactorial lam 1 (m + 1) = degenerateDescFactorial lam (1 - lam) m := by
  rw [degenerateDescFactorial_def, Finset.prod_range_succ', Nat.cast_zero, zero_mul, sub_zero,
    mul_one, degenerateDescFactorial_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  push_cast
  ring

private lemma factorial_mul_choose_eq_degenerateDescFactorial_real (a : ℝ) (m : ℕ) :
    (m.factorial : ℝ) * Ring.choose a m = degenerateDescFactorial 1 a m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hfac : ((k + 1).factorial : ℝ) = (k.factorial : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have hn : (k + 1).factorial = k.factorial * (k + 1) := by rw [Nat.factorial_succ, mul_comm]
      simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ℝ) hn
    rw [hfac, mul_assoc, succ_mul_choose_sub_one_real, mul_left_comm, ih,
      degenerateDescFactorial_succ, mul_one, mul_comm]

/-- Factorial form of the $\log_\lambda(1+t)$ expansion for $\lambda \neq 0$ and $|t| < 1$:
$\log_\lambda(1 + t) = \sum_{n=1}^{\infty} \lambda^{n-1} (1)_{n, 1/\lambda} \frac{t^n}{n!}$. -/
theorem hasSum_degenerateLog_one_add_factorial {lam : ℝ} (hlam : lam ≠ 0) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦
        if n = 0 then (0 : ℝ)
        else lam ^ (n - 1) * degenerateDescFactorial lam⁻¹ 1 n * (t ^ n / (n.factorial : ℝ)))
      (degenerateLog lam (1 + t)) := by
  refine (hasSum_degenerateLog_one_add lam ht).congr_fun fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hch := factorial_mul_choose_eq_degenerateDescFactorial_real (lam - 1) m
    have hscale : lam ^ m * degenerateDescFactorial lam⁻¹ 1 (m + 1) =
        degenerateDescFactorial 1 (lam - 1) m := by
      rw [degenerateDescFactorial_succ_one_real, pow_mul_degenerateDescFactorial,
        mul_sub, mul_one, mul_inv_cancel₀ hlam]
    rw [← hscale] at hch
    calc
      lam ^ m * degenerateDescFactorial lam⁻¹ 1 (m + 1) *
            (t ^ (m + 1) / ((m + 1).factorial : ℝ))
          = ((m.factorial : ℝ) * Ring.choose (lam - 1) m) *
              (t ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))) := by
            rw [hch, hfac]
      _ = Ring.choose (lam - 1) m * (t ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
            field_simp [hm0, hm1]

end DegenerateLogAnalytic

/-! ### 3. Degenerate harmonic and hyperharmonic real generating functions & limits -/

section DegenerateHarmonicAnalytic

/-- Classical limit $\lim_{\lambda \to 0} H_{n,\lambda} = H_n$ on $\mathbb{R}$. -/
theorem tendsto_degenerateHarmonic_zero (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateHarmonic lam n) (𝓝 0) (𝓝 (harmonic n : ℝ)) := by
  have hcont : Continuous (fun lam : ℝ ↦ degenerateHarmonic lam n) := by
    simp_rw [degenerateHarmonic_def]
    refine Finset.induction_on (Finset.Icc 1 n) (by simpa using continuous_const)
      fun k s hks ihs ↦ ?_
    simp only [Finset.sum_insert hks]
    exact (((continuous_ring_choose_sub_one (k - 1)).mul continuous_const).mul
      continuous_const).add ihs
  simpa using hcont.tendsto 0

/-- Real-analytic generating function
$\frac{1}{1 - t} \log_{-\lambda}\left(\frac{1}{1 - t}\right)
= \sum_{n=1}^{\infty} H_{n,\lambda} t^n$ for $|t| < 1$. -/
theorem hasSum_degenerateHarmonic_mul_pow (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ degenerateHarmonic lam n * t ^ n)
      ((1 - t)⁻¹ * degenerateLog (-lam) ((1 - t)⁻¹)) := by
  have h1t : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  have hneg_t : |-t| < 1 := by simpa using ht
  have hlog_eq : degenerateLog (-lam) ((1 - t)⁻¹) = -degenerateLog lam (1 + (-t)) := by
    by_cases hlam : lam = 0
    · subst hlam
      simp [sub_eq_add_neg, Real.log_inv]
    · have hne : -lam ≠ 0 := neg_ne_zero.mpr hlam
      rw [degenerateLog_of_ne_zero hne, degenerateLog_of_ne_zero hlam,
        Real.inv_rpow h1t.le, Real.rpow_neg h1t.le, inv_inv, div_neg,
        show 1 - t = 1 + -t by ring]
  have hlog_sum := (hasSum_degenerateLog_one_add lam hneg_t).neg
  rw [← hlog_eq] at hlog_sum
  have hgeom : HasSum (fun n : ℕ ↦ t ^ n) (1 - t)⁻¹ := hasSum_geometric_of_abs_lt_one ht
  have hcauchy := hasSum_sum_range_mul_of_summable_norm
    (summable_geometric_of_abs_lt_one ht).norm
    hlog_sum.summable.norm
  rw [hgeom.tsum_eq, hlog_sum.tsum_eq] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  rw [degenerateHarmonic_def, Finset.sum_mul, Finset.sum_range_succ, Nat.sub_self,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), neg_zero, mul_zero, add_zero]
  refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ h
    have h₁ := Finset.mem_Icc.mp hk₁
    have h₂ := Finset.mem_Icc.mp hk₂
    omega
  · intro m hm
    have hmn : m < n := Finset.mem_range.mp hm
    exact ⟨n - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk'.1
    have hnk : n - (n - (m + 1)) = m + 1 := by omega
    rw [hnk, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), Nat.add_sub_cancel]
    simp only [eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
    rw [neg_eq_neg_one_mul t, mul_pow,
      show t ^ (n - (m + 1)) * -(Ring.choose (lam - 1) m * ((-1 : ℝ) ^ (m + 1) * t ^ (m + 1) /
        ((m + 1 : ℕ) : ℝ))) =
        Ring.choose (lam - 1) m * (-1 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ)⁻¹ *
          (t ^ (n - (m + 1)) * t ^ (m + 1)) by
        rw [pow_succ]; ring,
      ← pow_add, Nat.sub_add_cancel hk'.2]

/-- Real-analytic generating function
$\frac{1}{(1 - t)^r} \log_{-\lambda}\left(\frac{1}{1 - t}\right)
= \sum_{n=1}^{\infty} H_{n,\lambda}^{(r)} t^n$ for all $r \ge 0$ and $|t| < 1$. -/
theorem hasSum_degenerateHyperharmonic_mul_pow (lam : ℝ) (r : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ degenerateHyperharmonic lam r n * t ^ n)
      (((1 - t)⁻¹) ^ r * degenerateLog (-lam) ((1 - t)⁻¹)) := by
  have hneg_t : |-t| < 1 := by simpa using ht
  have hneg_ball := mem_eball_zero_one_of_abs_lt_one hneg_t
  induction r with
  | zero =>
    simp only [pow_zero, one_mul]
    have h1t : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
    have hlog_eq : degenerateLog (-lam) ((1 - t)⁻¹) = -degenerateLog lam (1 + (-t)) := by
      by_cases hlam : lam = 0
      · subst hlam; simp [sub_eq_add_neg, Real.log_inv]
      · rw [degenerateLog_of_ne_zero (neg_ne_zero.mpr hlam), degenerateLog_of_ne_zero hlam,
          Real.inv_rpow h1t.le, Real.rpow_neg h1t.le, inv_inv, div_neg,
          show 1 - t = 1 + -t by ring]
    rw [hlog_eq]
    refine (hasSum_degenerateLog_one_add lam hneg_t).neg.congr_fun fun n ↦ ?_
    cases n with
    | zero => simp
    | succ m =>
      simp only [degenerateHyperharmonic_zero_left, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, Nat.add_sub_cancel, eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
      rw [neg_eq_neg_one_mul t, mul_pow, pow_succ']
      ring
  | succ r ih =>
    have hgeom : HasSum (fun n : ℕ ↦ t ^ n) (1 - t)⁻¹ := hasSum_geometric_of_abs_lt_one ht
    have hsumm_r : Summable (fun n : ℕ ↦ ‖degenerateHyperharmonic lam r n * t ^ n‖) := by
      have hbin : Summable (fun n : ℕ ↦
          ‖(PowerSeries.invOneSubPow ℝ r).val.coeff n * t ^ n‖) := by
        cases r with
        | zero =>
          refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
          simp [PowerSeries.invOneSubPow, Finset.mem_singleton.not.mp hn]
        | succ d =>
          have hbin_d : Summable fun n : ℕ ↦
              ‖Ring.choose (-((d + 1 : ℕ) : ℝ)) n * (-t) ^ n‖ := by
            have h0 := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero
              (a := -((d + 1 : ℕ) : ℝ))).hasSum hneg_ball
            rw [zero_add] at h0
            have h1 : HasSum
                (fun n : ℕ ↦ Ring.choose (-((d + 1 : ℕ) : ℝ)) n * (-t) ^ n)
                ((1 + -t) ^ (-((d + 1 : ℕ) : ℝ))) := by
              refine h0.congr_fun fun n ↦ ?_
              rw [_root_.binomialSeries_apply]
              simp [mul_comm]
            exact h1.summable.norm
          refine hbin_d.congr fun n ↦ ?_
          simp only [PowerSeries.invOneSubPow, PowerSeries.coeff_mk, norm_mul, norm_pow,
            Real.norm_eq_abs, abs_neg]
          rw [Ring.choose_neg,
            show ((d + 1 : ℕ) : ℝ) + (n : ℝ) - 1 = ((d + n : ℕ) : ℝ) by push_cast; ring,
            Ring.choose_natCast, Nat.choose_symm_add, Units.smul_def, zsmul_eq_mul,
            Int.cast_negOnePow_natCast, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hlog_summ : Summable (fun n : ℕ ↦
          ‖(degLogNegInvSeries lam).coeff n * t ^ n‖) := by
        have h1 : (fun n : ℕ ↦ ‖(degLogNegInvSeries lam).coeff n * t ^ n‖) =
            fun n : ℕ ↦ ‖if n = 0 then (0 : ℝ)
              else Ring.choose (lam - 1) (n - 1) * ((-t) ^ n / (n : ℝ))‖ := by
          ext n
          cases n with
          | zero => simp
          | succ m =>
            simp only [coeff_degLogNegInvSeries, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              ↓reduceIte, Nat.add_sub_cancel, eq_ratCast, Rat.cast_inv, Rat.cast_natCast,
              norm_mul, norm_div, norm_pow, Real.norm_eq_abs, abs_neg, abs_one, one_pow, abs_inv]
            ring
        rw [h1]
        exact (hasSum_degenerateLog_one_add lam hneg_t).summable.norm
      have hcauchy_n := summable_norm_sum_mul_range_of_summable_norm hbin hlog_summ
      refine hcauchy_n.congr fun n ↦ congrArg norm ?_
      symm
      rw [← coeff_degenerateHyperharmonicSeries lam r n,
        ← invOneSubPow_mul_degLogNegInvSeries_eq_degenerateHyperharmonicSeries lam r,
        PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show t ^ n = t ^ k * t ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn]]
      ring
    have hcauchy := hasSum_sum_range_mul_of_summable_norm
      (summable_geometric_of_abs_lt_one ht).norm hsumm_r
    rw [hgeom.tsum_eq, ih.tsum_eq, ← mul_assoc, ← pow_succ'] at hcauchy
    refine hcauchy.congr_fun fun n ↦ ?_
    rw [Finset.sum_range_succ, Nat.sub_self, degenerateHyperharmonic_zero_right, zero_mul,
      mul_zero, add_zero, degenerateHyperharmonic_succ_left, Finset.sum_mul]
    refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ h
      have h₁ := Finset.mem_Icc.mp hk₁
      have h₂ := Finset.mem_Icc.mp hk₂
      omega
    · intro m hm
      have hmn : m < n := Finset.mem_range.mp hm
      exact ⟨n - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      rw [show n - (n - k) = k by omega,
        show t ^ (n - k) * (degenerateHyperharmonic lam r k * t ^ k) =
          degenerateHyperharmonic lam r k * (t ^ (n - k) * t ^ k) by ring,
        ← pow_add, Nat.sub_add_cancel hk'.2]

/-- Classical limit $\lim_{\lambda \to 0} H_{n,\lambda}^{(r)} = H_n^{(r)}$ on $\mathbb{R}$. -/
theorem tendsto_degenerateHyperharmonic_zero (r n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateHyperharmonic lam r n) (𝓝 0)
      (𝓝 (Harmonic.hyperharmonic r n : ℝ)) := by
  have hcont : Continuous (fun lam : ℝ ↦ degenerateHyperharmonic lam r n) := by
    induction r generalizing n with
    | zero =>
      cases n with
      | zero =>
        simpa using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℝ)))
      | succ m =>
        simp only [degenerateHyperharmonic_zero_left, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.add_sub_cancel]
        exact ((continuous_ring_choose_sub_one m).mul continuous_const).mul continuous_const
    | succ r ih =>
      simp only [degenerateHyperharmonic_succ_left]
      refine Finset.induction_on (Finset.Icc 1 n) (by fun_prop) fun k s hks ihs ↦ ?_
      simp only [Finset.sum_insert hks]
      exact (ih k).add ihs
  simpa using hcont.tendsto 0

end DegenerateHarmonicAnalytic

end Papers.arxiv_2509_10404
