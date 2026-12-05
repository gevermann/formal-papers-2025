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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Papers.arxiv_2511_07462.NoncentralWhitney

import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.PowerSeries.Log

/-!
# Generalized Kellner Integral and Worpitzky Identities for Noncentral Tanny–Dowling Polynomials

This module proves the generalized Kellner integral formula relating the noncentral Tanny–Dowling
polynomials $\widetilde{F}_{m, a}(n; m x)$ over $[-1, 0]$ to the Bernoulli polynomials
$B_n(-a / m)$, together with Kellner's classical specialization, the noncentral Whitney explicit
formula for $B_n(-a / m)$, the generalized and classical Worpitzky identities, the analytic
generating-function integral identity underlying the proof, and a concrete counterexample witness
showing that the $k = 1$ lower summation limit in the classical Stirling–Bernoulli identity fails
at $n = 0$.

## Main declarations

- `Papers.arxiv_2511_07462.intervalIntegral_noncentralTannyDowlingPoly`: for all
  $a \in \mathbb{R}$, $m \in \mathbb{R}$ with $m \ne 0$, and $n \in \mathbb{N}$,
  $\int_{-1}^{0} \widetilde{F}_{m, a}(n; m x)\, \mathrm{d}x = m^n B_n(-a / m)$.
- `Papers.arxiv_2511_07462.intervalIntegral_noncentralTannyDowlingPoly_nat`: specialization to
  positive integers $m \in \mathbb{N}$ ($0 < m$).
- `Papers.arxiv_2511_07462.intervalIntegral_fubini`: Kellner's identity
  $\int_{-1}^{0} F_n(x)\, \mathrm{d}x = B_n$ for the canonical Fubini polynomials
  `Polynomial.fubini`.
- `Papers.arxiv_2511_07462.aeval_bernoulli_eq_sum_noncentralWhitneySecond`: explicit formula
  $B_n(-a / m) = \sum_{k=0}^{n} k!\, \widetilde{W}_{m, a}(n, k) \frac{(-1)^k}{m^{n - k} (k + 1)}$
  over any characteristic-zero field $K$ with $m \ne 0$.
- `Papers.arxiv_2511_07462.aeval_bernoulli_eq_double_sum`: generalized Worpitzky identity
  $B_n(-a / m) = \sum_{k=0}^{n} \sum_{j=0}^{k} \binom{k}{j} (m j - a)^n \frac{(-1)^j}{m^n (k + 1)}$.
- `Papers.arxiv_2511_07462.bernoulli_eq_double_sum_worpitzky`: classical Worpitzky identity
  $B_n = \sum_{k=0}^{n} \sum_{j=0}^{k} (-1)^j \binom{k}{j} \frac{j^n}{k + 1}$.
- `Papers.arxiv_2511_07462.bernoulli_eq_sum_stirlingSecond`,
  `Papers.arxiv_2511_07462.bernoulli_eq_sum_Icc_one_stirlingSecond`: classical Stirling–Bernoulli
  explicit formula from $k = 0$ (all $n \in \mathbb{N}$) and from $k = 1$ (for $1 \le n$).
- `Papers.arxiv_2511_07462.intervalIntegral_exp_div_one_sub_mul_exp_sub_one`: analytic proof-step
  integral $\int_{-1}^{0} \frac{e^{-a z}}{1 - x(e^{m z} - 1)}\, \mathrm{d}x
    = \frac{m z e^{-a z}}{e^{m z} - 1}$ for $m \ne 0, z \ne 0$, and its convergent exponential
  generating series match
  `Papers.arxiv_2511_07462.hasSum_intervalIntegral_noncentralTannyDowlingPoly` for all
  $|m z| < 2 \pi$.
- `Papers.arxiv_2511_07462.bernoulli_zero_ne_sum_Icc_one`: counterexample witness at $n = 0$
  showing $B_0 = 1 \ne 0 = \sum_{k=1}^{0} (-1)^k \frac{k!}{k+1} \genfrac{\{}{\}}{0pt}{}{0}{k}$.

## Source correspondence

Formalizes Section 2 (first half) and the corresponding Introduction identities of
`Integral_Formulas_for_the_Noncentral_Tanny-Dowling_polynomials.tex`
(`arXiv:2511.07462`):
- `\label{eq:Kellner'sid}` (line 101) and `\label{rema1}` (lines 166–172):
  `Papers.arxiv_2511_07462.intervalIntegral_fubini`.
- `\label{eq:bernoulli-exp}` (line 109):
  `Papers.arxiv_2511_07462.bernoulli_eq_double_sum_worpitzky`.
- `\label{eq:bernoulli-exp2}` (line 113):
  `Papers.arxiv_2511_07462.bernoulli_eq_sum_stirlingSecond`,
  `Papers.arxiv_2511_07462.bernoulli_eq_sum_Icc_one_stirlingSecond`, and
  `Papers.arxiv_2511_07462.bernoulli_zero_ne_sum_Icc_one`.
- `\label{Result1}`, `\label{eq:Tanny-dowling1}` (lines 143–149):
  `Papers.arxiv_2511_07462.intervalIntegral_noncentralTannyDowlingPoly`,
  `Papers.arxiv_2511_07462.intervalIntegral_noncentralTannyDowlingPoly_nat`.
- `\label{eq:laila}` (lines 154–162):
  `Papers.arxiv_2511_07462.intervalIntegral_exp_div_one_sub_mul_exp_sub_one`,
  `Papers.arxiv_2511_07462.hasSum_intervalIntegral_noncentralTannyDowlingPoly`.
- `\label{Result2}`, `\label{result2}` (lines 182–187):
  `Papers.arxiv_2511_07462.aeval_bernoulli_eq_sum_noncentralWhitneySecond`,
  `Papers.arxiv_2511_07462.aeval_bernoulli_eq_sum_noncentralWhitneySecond_real`.
- Remark 4 / Eq. (19) (lines 189–199):
  `Papers.arxiv_2511_07462.aeval_bernoulli_eq_double_sum`.

## Formalization Notes

- In Eq. (9) (`\label{eq:bernoulli-exp2}`, line 113), the lower summation index is written as
  $k = 1$, which gives $0$ at $n = 0$ whereas $B_0 = 1$ (witnessed by
  `Papers.arxiv_2511_07462.bernoulli_zero_ne_sum_Icc_one`); starting at $k = 0$ or assuming
  $n \ge 1$ repairs the statement.
- See `README.md#formalization-notes` for details and minor typographical notes.
-/

public section

namespace Papers.arxiv_2511_07462

open Finset Polynomial MeasureTheory

/-! ### Algebraic Bernoulli–Whitney and Worpitzky identities via formal power series -/

section FormalProof

variable {K : Type*} [Field K] [CharZero K]

private lemma sum_noncentralWhitneySecond_neg_one_div_succ_eq_bernoulli (m : K) (hm : m ≠ 0)
    (a : K) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (k.factorial : K) * m ^ k * noncentralWhitneySecond m a n k *
          ((-1 : K) ^ k / ((k + 1 : ℕ) : K)) =
      m ^ n * Polynomial.aeval (-a / m) (Polynomial.bernoulli n) := by
  let S : PowerSeries K :=
    PowerSeries.mk fun r ↦
      (∑ k ∈ Finset.range (r + 1),
          (k.factorial : K) * m ^ k * noncentralWhitneySecond m a r k *
            ((-1 : K) ^ k / ((k + 1 : ℕ) : K))) *
        algebraMap ℚ K (1 / (r.factorial : ℚ))
  let B : PowerSeries K :=
    PowerSeries.rescale m
      (PowerSeries.mk fun r ↦
        Polynomial.aeval (-a / m) ((1 / (r.factorial : ℚ)) • Polynomial.bernoulli r))
  have hS_eq :
      S * (PowerSeries.rescale m (PowerSeries.exp K) - 1) =
        PowerSeries.rescale (-a) (PowerSeries.exp K) *
          ((PowerSeries.log K).subst (PowerSeries.rescale m (PowerSeries.exp K) - 1)) := by
    -- Wait: let's expand both sides cleanly via `PowerSeries.coeff`!
    -- For every `r`, the coefficient of `Z^r` in `S * (e^{mZ} - 1)` is:
    -- `∑ k ∈ range (r + 1), ((-1)^k / (k+1)) * coeff r (e^{-aZ} * (e^{mZ} - 1)^{k+1})`
    -- since `k! m^k * W_{m,a}(r,k) / r! = coeff r (e^{-aZ} * (e^{mZ} - 1)^k)`.
    ext r
    have hS_sum :
        ∀ t ≤ r,
          PowerSeries.coeff t S =
            ∑ k ∈ Finset.range (r + 1),
              ((-1 : K) ^ k / ((k + 1 : ℕ) : K)) *
                PowerSeries.coeff t
                  (PowerSeries.rescale (-a) (PowerSeries.exp K) *
                    (PowerSeries.rescale m (PowerSeries.exp K) - 1) ^ k) := by
      intro t ht
      rw [PowerSeries.coeff_mk, Finset.sum_mul]
      have hsub :
          ∑ k ∈ Finset.range (t + 1),
              (k.factorial : K) * m ^ k * noncentralWhitneySecond m a t k *
                ((-1 : K) ^ k / ((k + 1 : ℕ) : K)) *
                algebraMap ℚ K (1 / (t.factorial : ℚ)) =
            ∑ k ∈ Finset.range (r + 1),
              (k.factorial : K) * m ^ k * noncentralWhitneySecond m a t k *
                ((-1 : K) ^ k / ((k + 1 : ℕ) : K)) *
                algebraMap ℚ K (1 / (t.factorial : ℚ)) := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
        have hlt : t < k := by simp only [Finset.mem_range, not_lt] at hnot; omega
        rw [noncentralWhitneySecond_eq_zero_of_lt m a hlt, mul_zero, zero_mul, zero_mul]
      rw [hsub]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← factorial_mul_pow_mul_noncentralWhitneySecondSeries, PowerSeries.coeff_C_mul,
        coeff_noncentralWhitneySecondSeries]
      ring
    have hlhs :
        PowerSeries.coeff r (S * (PowerSeries.rescale m (PowerSeries.exp K) - 1)) =
          ∑ k ∈ Finset.range (r + 1),
            ((-1 : K) ^ k / ((k + 1 : ℕ) : K)) *
              PowerSeries.coeff r
                (PowerSeries.rescale (-a) (PowerSeries.exp K) *
                  (PowerSeries.rescale m (PowerSeries.exp K) - 1) ^ (k + 1)) := by
      rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hswap :
          ∀ t ∈ Finset.range (r + 1),
            PowerSeries.coeff t S *
                PowerSeries.coeff (r - t) (PowerSeries.rescale m (PowerSeries.exp K) - 1) =
              ∑ k ∈ Finset.range (r + 1),
                ((-1 : K) ^ k / ((k + 1 : ℕ) : K)) *
                  (PowerSeries.coeff t
                      (PowerSeries.rescale (-a) (PowerSeries.exp K) *
                        (PowerSeries.rescale m (PowerSeries.exp K) - 1) ^ k) *
                    PowerSeries.coeff (r - t) (PowerSeries.rescale m (PowerSeries.exp K) - 1)) := by
        intro t ht
        rw [hS_sum t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)), Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      symm
      rw [pow_succ, ← mul_assoc, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hlog_coeff :
        ∀ t ≤ r,
          PowerSeries.coeff t
              ((PowerSeries.log K).subst (PowerSeries.rescale m (PowerSeries.exp K) - 1)) =
            ∑ k ∈ Finset.range (r + 1),
              ((-1 : K) ^ k / ((k + 1 : ℕ) : K)) *
                PowerSeries.coeff t
                  ((PowerSeries.rescale m (PowerSeries.exp K) - 1) ^ (k + 1)) := by
      intro t ht
      have h0_const :
          PowerSeries.constantCoeff (PowerSeries.rescale m (PowerSeries.exp K) - 1) = 0 := by
        rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale,
          pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff,
          PowerSeries.constantCoeff_exp, map_one, sub_self]
      have hsubm : PowerSeries.HasSubst (PowerSeries.rescale m (PowerSeries.exp K) - 1) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' h0_const
      rw [PowerSeries.coeff_subst' hsubm]
      have hfin :
          finsum (fun d : ℕ ↦
              PowerSeries.coeff d (PowerSeries.log K) •
                PowerSeries.coeff t
                  ((PowerSeries.rescale m (PowerSeries.exp K) - 1) ^ d)) =
            ∑ d ∈ Finset.range (r + 2),
              PowerSeries.coeff d (PowerSeries.log K) *
                PowerSeries.coeff t ((PowerSeries.rescale m (PowerSeries.exp K) - 1) ^ d) := by
        rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (r + 2))]
        · refine Finset.sum_congr rfl fun d _ ↦ by rw [smul_eq_mul]
        · intro d hd
          simp only [Function.mem_support, ne_eq, smul_eq_mul] at hd
          rw [Finset.mem_coe, Finset.mem_range]
          by_contra hge
          have hlt : t < d := by omega
          have hzero :
              PowerSeries.coeff t ((PowerSeries.rescale m (PowerSeries.exp K) - 1) ^ d) = 0 := by
            have hord : (d : ENat) ≤
                ((PowerSeries.rescale m (PowerSeries.exp K) - 1) ^ d).order :=
              PowerSeries.le_order_pow_of_constantCoeff_eq_zero d h0_const
            exact PowerSeries.coeff_of_lt_order t (lt_of_lt_of_le (by exact_mod_cast hlt) hord)
          exact hd (by rw [hzero, mul_zero])
      rw [hfin, Finset.sum_range_succ']
      simp only [PowerSeries.coeff_log, ↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpow : (-1 : ℚ) ^ (k + 1 + 1) = (-1 : ℚ) ^ k := by
        rw [add_assoc, pow_add]
        norm_num
      rw [hpow, map_div₀, map_pow, map_neg, map_one, map_natCast]
    rw [hlhs, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hswap2 :
        ∀ t ∈ Finset.range (r + 1),
          PowerSeries.coeff t (PowerSeries.rescale (-a) (PowerSeries.exp K)) *
              PowerSeries.coeff (r - t)
                ((PowerSeries.log K).subst (PowerSeries.rescale m (PowerSeries.exp K) - 1)) =
            ∑ k ∈ Finset.range (r + 1),
              ((-1 : K) ^ k / ((k + 1 : ℕ) : K)) *
                (PowerSeries.coeff t (PowerSeries.rescale (-a) (PowerSeries.exp K)) *
                  PowerSeries.coeff (r - t)
                    ((PowerSeries.rescale m (PowerSeries.exp K) - 1) ^ (k + 1))) := by
      intro t ht
      rw [hlog_coeff (r - t) (by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl hswap2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    symm
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hB_eq :
      B * (PowerSeries.rescale m (PowerSeries.exp K) - 1) =
        PowerSeries.rescale (-a) (PowerSeries.exp K) * PowerSeries.rescale m PowerSeries.X := by
    have hbg := congrArg (PowerSeries.rescale m) (Polynomial.bernoulli_generating_function (-a / m))
    simp only [map_mul, map_sub, map_one, PowerSeries.rescale_rescale] at hbg
    have harg : -a / m * m = -a := div_mul_cancel₀ (-a) hm
    rw [harg, mul_comm (PowerSeries.rescale m PowerSeries.X)] at hbg
    exact hbg
  have hlog_eq :
      (PowerSeries.log K).subst (PowerSeries.rescale m (PowerSeries.exp K) - 1) =
        PowerSeries.rescale m PowerSeries.X := by
    have hmap := congrArg (PowerSeries.rescale m) (PowerSeries.subst_log_exp_sub_one K)
    have hcomp :
        PowerSeries.rescale m ((PowerSeries.log K).subst (PowerSeries.exp K - 1)) =
          (PowerSeries.log K).subst (PowerSeries.rescale m (PowerSeries.exp K - 1)) := by
      rw [PowerSeries.rescale_eq_subst, PowerSeries.rescale_eq_subst,
        PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one
          (PowerSeries.HasSubst.smul_X' m)]
    rw [hcomp, map_sub, map_one] at hmap
    exact hmap
  have hmul_eq :
      S * (PowerSeries.rescale m (PowerSeries.exp K) - 1) =
        B * (PowerSeries.rescale m (PowerSeries.exp K) - 1) := by
    rw [hS_eq, hlog_eq, hB_eq]
  have hne : PowerSeries.rescale m (PowerSeries.exp K) - 1 ≠ 0 := by
    intro hzero
    have h1 := congrArg (PowerSeries.coeff 1) hzero
    simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, hm] at h1
  have hSB : S = B := mul_right_cancel₀ hne hmul_eq
  have hcoeff := congrArg (PowerSeries.coeff n) hSB
  simp only [S, B, PowerSeries.coeff_mk, PowerSeries.coeff_rescale, Algebra.smul_def] at hcoeff
  have hfac : algebraMap ℚ K (1 / (n.factorial : ℚ)) ≠ 0 := by
    rw [_root_.map_ne_zero]
    exact one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hcoeff' :
      (∑ k ∈ Finset.range (n + 1),
          (k.factorial : K) * m ^ k * noncentralWhitneySecond m a n k *
            ((-1 : K) ^ k / ((k + 1 : ℕ) : K))) *
          algebraMap ℚ K (1 / (n.factorial : ℚ)) =
        (m ^ n * Polynomial.aeval (-a / m) (Polynomial.bernoulli n)) *
          algebraMap ℚ K (1 / (n.factorial : ℚ)) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hcoeff
  exact mul_right_cancel₀ hfac hcoeff'

/-- Explicit noncentral Whitney formula for the Bernoulli polynomial $B_n(-a / m)$ over any
characteristic-zero field $K$ with $m \ne 0$:
$B_n\!\left(\frac{-a}{m}\right)
  = \sum_{k=0}^{n} k!\, \widetilde{W}_{m, a}(n, k)\, \frac{(-1)^k}{m^{n - k} (k + 1)}$. -/
theorem aeval_bernoulli_eq_sum_noncentralWhitneySecond {m : K} (hm : m ≠ 0) (a : K) (n : ℕ) :
    Polynomial.aeval (-a / m) (Polynomial.bernoulli n) =
      ∑ k ∈ Finset.range (n + 1),
        (k.factorial : K) * noncentralWhitneySecond m a n k *
          ((-1 : K) ^ k / (m ^ (n - k) * ((k + 1 : ℕ) : K))) := by
  have h := sum_noncentralWhitneySecond_neg_one_div_succ_eq_bernoulli m hm a n
  have hmn : m ^ n ≠ 0 := pow_ne_zero n hm
  rw [eq_comm, ← mul_right_inj' hmn, ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : m ^ n = m ^ k * m ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
  have hmk' : m ^ (n - k) ≠ 0 := pow_ne_zero (n - k) hm
  have hk1 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [hpow]
  field_simp [hmk', hk1]

/-- Generalized Worpitzky identity for the Bernoulli polynomial $B_n(-a / m)$ over any
characteristic-zero field $K$ with $m \ne 0$:
$B_n\!\left(\frac{-a}{m}\right)
  = \sum_{k=0}^{n} \sum_{j=0}^{k} \binom{k}{j} (m j - a)^n \frac{(-1)^j}{m^n (k + 1)}$. -/
theorem aeval_bernoulli_eq_double_sum {m : K} (hm : m ≠ 0) (a : K) (n : ℕ) :
    Polynomial.aeval (-a / m) (Polynomial.bernoulli n) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : K) * (m * (j : K) - a) ^ n *
            ((-1 : K) ^ j / (m ^ n * ((k + 1 : ℕ) : K))) := by
  have h := sum_noncentralWhitneySecond_neg_one_div_succ_eq_bernoulli m hm a n
  have hmn : m ^ n ≠ 0 := pow_ne_zero n hm
  rw [eq_comm, ← mul_right_inj' hmn, ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [factorial_mul_pow_mul_noncentralWhitneySecond, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hk1 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hsign : (-1 : K) ^ (k - j) * (-1 : K) ^ k = (-1 : K) ^ j := by
    have hadd : k - j + k = j + 2 * (k - j) := by omega
    rw [← pow_add, hadd, pow_add, pow_mul]
    norm_num
  have hlhs :
      (k.choose j : K) * (-1 : K) ^ (k - j) * (m * (j : K) - a) ^ n *
          ((-1 : K) ^ k / ((k + 1 : ℕ) : K)) =
        (k.choose j : K) * (m * (j : K) - a) ^ n *
          (((-1 : K) ^ (k - j) * (-1 : K) ^ k) / ((k + 1 : ℕ) : K)) := by ring
  rw [hlhs, hsign]
  field_simp [hmn, hk1]

private lemma aeval_bernoulli_zero (n : ℕ) :
    Polynomial.aeval (0 : K) (Polynomial.bernoulli n) = ((_root_.bernoulli n : ℚ) : K) := by
  have h1 : Polynomial.aeval (0 : K) (Polynomial.bernoulli n) =
      algebraMap ℚ K ((Polynomial.bernoulli n).eval 0) := by
    rw [Polynomial.aeval_def, Polynomial.eval, Polynomial.hom_eval₂, map_zero]
    rfl
  rw [h1, Polynomial.bernoulli_eval_zero, eq_ratCast]

/-- Classical Worpitzky explicit formula for the $n$-th Bernoulli number over any
characteristic-zero field $K$:
$B_n = \sum_{k=0}^{n} \sum_{j=0}^{k} (-1)^j \binom{k}{j} \frac{j^n}{k + 1}$. -/
theorem bernoulli_eq_double_sum_worpitzky (n : ℕ) :
    ((_root_.bernoulli n : ℚ) : K) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (k + 1),
          (-1 : K) ^ j * (k.choose j : K) * ((j : K) ^ n / ((k + 1 : ℕ) : K)) := by
  have h := aeval_bernoulli_eq_double_sum (K := K) (m := 1) one_ne_zero 0 n
  rw [neg_zero, zero_div, aeval_bernoulli_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [one_mul, sub_zero, one_pow]
  ring

/-- Classical Stirling–Bernoulli explicit formula starting at $k = 0$ (valid for all
$n \in \mathbb{N}$) over any characteristic-zero field $K$:
$B_n = \sum_{k=0}^{n} (-1)^k \frac{k!}{k + 1} \genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
theorem bernoulli_eq_sum_stirlingSecond (n : ℕ) :
    ((_root_.bernoulli n : ℚ) : K) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * ((k.factorial : K) / ((k + 1 : ℕ) : K)) * (Nat.stirlingSecond n k : K) := by
  have h := aeval_bernoulli_eq_sum_noncentralWhitneySecond (K := K) (m := 1) one_ne_zero 0 n
  rw [neg_zero, zero_div, aeval_bernoulli_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [noncentralWhitneySecond_one_zero, one_pow, one_mul]
  ring

/-- Classical Stirling–Bernoulli explicit formula starting at $k = 1$, valid for all $n \ge 1$ over
any characteristic-zero field $K$:
$B_n = \sum_{k=1}^{n} (-1)^k \frac{k!}{k + 1} \genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
theorem bernoulli_eq_sum_Icc_one_stirlingSecond {n : ℕ} (hn : 1 ≤ n) :
    ((_root_.bernoulli n : ℚ) : K) =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : K) ^ k * ((k.factorial : K) / ((k + 1 : ℕ) : K)) * (Nat.stirlingSecond n k : K) := by
  rw [bernoulli_eq_sum_stirlingSecond]
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hsplit, Finset.sum_insert h0not, Nat.stirlingSecond_succ_zero, Nat.cast_zero, mul_zero,
    zero_add]

/-- Counterexample witness at $n = 0$: the $k = 1$ lower summation limit gives $0$ whereas
$B_0 = 1$. -/
theorem bernoulli_zero_ne_sum_Icc_one :
    (_root_.bernoulli 0 : ℚ) ≠
      ∑ k ∈ Finset.Icc 1 0,
        (-1 : ℚ) ^ k * ((k.factorial : ℚ) / ((k + 1 : ℕ) : ℚ)) * (Nat.stirlingSecond 0 k : ℚ) := by
  simp [_root_.bernoulli_zero]

end FormalProof

/-! ### Generalized Kellner integral over `[-1, 0]` -/

section KellnerIntegral

/-- Real specialization of the noncentral Whitney formula for $B_n(-a / m)$. -/
theorem aeval_bernoulli_eq_sum_noncentralWhitneySecond_real {m : ℝ} (hm : m ≠ 0) (a : ℝ) (n : ℕ) :
    Polynomial.aeval (-a / m) (Polynomial.bernoulli n) =
      ∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℝ) * noncentralWhitneySecond m a n k *
          ((-1 : ℝ) ^ k / (m ^ (n - k) * ((k + 1 : ℕ) : ℝ))) :=
  aeval_bernoulli_eq_sum_noncentralWhitneySecond hm a n

/-- Elementary power integral over $[-1, 0]$:
$\int_{-1}^{0} x^k\, \mathrm{d}x = \frac{(-1)^k}{k + 1}$. -/
theorem intervalIntegral_pow_neg_one_zero (k : ℕ) :
    ∫ x in (-1 : ℝ)..0, x ^ k = (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) := by
  rw [integral_pow, zero_pow (Nat.succ_ne_zero k), zero_sub, pow_succ, neg_div]
  push_cast
  ring

/-- **Generalized Kellner integral formula** for the noncentral Tanny–Dowling polynomials:
for all $a \in \mathbb{R}$, $m \in \mathbb{R}$ with $m \ne 0$, and $n \in \mathbb{N}$,
$\int_{-1}^{0} \widetilde{F}_{m, a}(n; m x)\, \mathrm{d}x = m^n B_n(-a / m)$. -/
theorem intervalIntegral_noncentralTannyDowlingPoly {m : ℝ} (hm : m ≠ 0) (a : ℝ) (n : ℕ) :
    ∫ x in (-1 : ℝ)..0, (noncentralTannyDowlingPoly m a n).eval (m * x) =
      m ^ n * Polynomial.aeval (-a / m) (Polynomial.bernoulli n) := by
  have hexpand :
      (fun x : ℝ ↦ (noncentralTannyDowlingPoly m a n).eval (m * x)) =
        fun x : ℝ ↦
          ∑ k ∈ Finset.range (n + 1),
            ((k.factorial : ℝ) * m ^ k * noncentralWhitneySecond m a n k) * x ^ k := by
    ext x
    rw [eval_noncentralTannyDowlingPoly]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]
    ring
  rw [hexpand, intervalIntegral.integral_finsetSum
    (fun k _ ↦ ((continuous_pow k).const_mul _).intervalIntegrable (-1) 0)]
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral_pow_neg_one_zero]
  exact sum_noncentralWhitneySecond_neg_one_div_succ_eq_bernoulli m hm a n

/-- Positive-integer specialization of the generalized Kellner integral formula:
for any real $a$, positive integer $m$, and $n \in \mathbb{N}$,
$\int_{-1}^{0} \widetilde{F}_{m, a}(n; m x)\, \mathrm{d}x = m^n B_n(-a / m)$. -/
theorem intervalIntegral_noncentralTannyDowlingPoly_nat {m : ℕ} (hm : 0 < m) (a : ℝ) (n : ℕ) :
    ∫ x in (-1 : ℝ)..0, (noncentralTannyDowlingPoly (m : ℝ) a n).eval ((m : ℝ) * x) =
      (m : ℝ) ^ n * Polynomial.aeval (-a / (m : ℝ)) (Polynomial.bernoulli n) :=
  intervalIntegral_noncentralTannyDowlingPoly (Nat.cast_ne_zero.mpr hm.ne') a n

/-- **Kellner's integral identity** for the classical Fubini (geometric) polynomials:
$\int_{-1}^{0} F_n(x)\, \mathrm{d}x = B_n$ for every $n \in \mathbb{N}$. -/
theorem intervalIntegral_fubini (n : ℕ) :
    ∫ x in (-1 : ℝ)..0, (Polynomial.fubini ℝ n).eval x = ((_root_.bernoulli n : ℚ) : ℝ) := by
  have h := intervalIntegral_noncentralTannyDowlingPoly (m := 1) one_ne_zero 0 n
  rw [neg_zero, zero_div, aeval_bernoulli_zero, one_pow, one_mul,
    noncentralTannyDowlingPoly_one_zero] at h
  simpa using h

/-! ### Analytic generating-function integral step on `[-1, 0]` -/

/-- Exact logarithmic evaluation of the generating-function integral over $[-1, 0]$:
for all $a \in \mathbb{R}$, $m \ne 0$, and $z \ne 0$,
$\int_{-1}^{0} \frac{e^{-a z}}{1 - x (e^{m z} - 1)}\, \mathrm{d}x
  = \frac{m z e^{-a z}}{e^{m z} - 1}$. -/
theorem intervalIntegral_exp_div_one_sub_mul_exp_sub_one {m : ℝ} (hm : m ≠ 0) (a : ℝ) {z : ℝ}
    (hz : z ≠ 0) :
    ∫ x in (-1 : ℝ)..0, Real.exp (-a * z) / (1 - x * (Real.exp (m * z) - 1)) =
      (m * z * Real.exp (-a * z)) / (Real.exp (m * z) - 1) := by
  set c : ℝ := Real.exp (m * z) - 1
  have hmz : m * z ≠ 0 := mul_ne_zero hm hz
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hexp1 : Real.exp (m * z) = Real.exp 0 := by
      rw [Real.exp_zero]
      exact sub_eq_zero.mp hc0
    exact hmz (Real.exp_injective hexp1)
  have hpos : ∀ x ∈ Set.uIcc (-1 : ℝ) 0, 0 < 1 - x * c := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
    rcases hx with ⟨hx1, hx0⟩
    have hexp_pos : 0 < Real.exp (m * z) := Real.exp_pos (m * z)
    have hrew : 1 - x * c = (1 + x) * 1 + (-x) * Real.exp (m * z) := by
      dsimp [c]
      ring
    rw [hrew]
    rcases lt_or_eq_of_le hx1 with hgt | rfl
    · have h1 : 0 < (1 + x) * 1 := by linarith
      have h2 : 0 ≤ (-x) * Real.exp (m * z) := mul_nonneg (by linarith) hexp_pos.le
      linarith
    · simpa using hexp_pos
  have hderiv :
      ∀ x ∈ Set.uIcc (-1 : ℝ) 0,
        HasDerivAt (fun t : ℝ ↦ -(Real.exp (-a * z) / c) * Real.log (1 - t * c))
          (Real.exp (-a * z) / (1 - x * c)) x := by
    intro x hx
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t * c) (-c) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).mul_const c)
    have hlog := hinner.log (hpos x hx).ne'
    have hmul := hlog.const_mul (-(Real.exp (-a * z) / c))
    refine hmul.congr_deriv ?_
    have hden : 1 - x * c ≠ 0 := (hpos x hx).ne'
    field_simp [hc_ne, hden]
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp (-a * z) / (1 - x * c)) (Set.uIcc (-1) 0) :=
    continuousOn_const.div
      (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
      fun x hx ↦ (hpos x hx).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable)]
  have hval : 1 - (-1 : ℝ) * c = Real.exp (m * z) := by dsimp [c]; ring
  rw [zero_mul, sub_zero, Real.log_one, mul_zero, zero_sub, hval, Real.log_exp]
  ring

/-- Convergent exponential generating series for the $[-1, 0]$ integrals of the noncentral
Tanny–Dowling polynomials on $|m z| < 2 \pi$:
for $m \ne 0$, $a \in \mathbb{R}$, and $z \in \mathbb{R}$ with $|m z| < 2 \pi$,
$\sum_{n=0}^{\infty} \left(\int_{-1}^{0} \widetilde{F}_{m, a}(n; m x)\, \mathrm{d}x\right)
  \frac{z^n}{n!}
  = \int_{-1}^{0} \frac{e^{-a z}}{1 - x (e^{m z} - 1)}\, \mathrm{d}x$. -/
theorem hasSum_intervalIntegral_noncentralTannyDowlingPoly {m : ℝ} (hm : m ≠ 0) (a : ℝ) {z : ℝ}
    (hbound : |m * z| < 2 * Real.pi) :
    HasSum
      (fun n : ℕ ↦
        (∫ x in (-1 : ℝ)..0, (noncentralTannyDowlingPoly m a n).eval (m * x)) *
          z ^ n / (n.factorial : ℝ))
      (∫ x in (-1 : ℝ)..0, Real.exp (-a * z) / (1 - x * (Real.exp (m * z) - 1))) := by
  have hnorm : ‖((m * z : ℝ) : ℂ)‖ < 2 * Real.pi := by
    simpa [Real.norm_eq_abs] using hbound
  have hC := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial (((-a / m : ℝ) : ℂ)) hnorm
  have hRe := Complex.hasSum_re hC
  have hrhs :
      (Bernoulli.bernoulliGenKernel ((-a / m : ℝ) : ℂ) ((m * z : ℝ) : ℂ)).re =
        ∫ x in (-1 : ℝ)..0, Real.exp (-a * z) / (1 - x * (Real.exp (m * z) - 1)) := by
    by_cases hz : z = 0
    · subst hz
      simp [Bernoulli.bernoulliGenKernel_zero]
    · have hmz_ne : ((m * z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hm hz)
      rw [Bernoulli.bernoulliGenKernel_of_ne_zero _ hmz_ne,
        intervalIntegral_exp_div_one_sub_mul_exp_sub_one hm a hz]
      have hprod : ((-a / m : ℝ) : ℂ) * ((m * z : ℝ) : ℂ) = ((-a * z : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        field_simp [hm]
      rw [hprod, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [← hrhs]
  refine hRe.congr_fun fun n ↦ ?_
  rw [intervalIntegral_noncentralTannyDowlingPoly hm a n]
  have haeval :
      Polynomial.aeval ((-a / m : ℝ) : ℂ) (Polynomial.bernoulli n) =
        ((Polynomial.aeval (-a / m) (Polynomial.bernoulli n) : ℝ) : ℂ) := by
    have hhom : Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ :=
      RingHom.ext fun q ↦ by simp
    change (Polynomial.bernoulli n).eval₂ (algebraMap ℚ ℂ) (Complex.ofRealHom (-a / m)) =
      Complex.ofRealHom ((Polynomial.bernoulli n).eval₂ (algebraMap ℚ ℝ) (-a / m))
    rw [Polynomial.hom_eval₂, hhom]
  rw [haeval, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div, Complex.ofReal_re, mul_pow]
  ring

/-- Concrete intended-domain non-vacuity benchmark for the generalized Kellner integral and
noncentral Whitney Bernoulli formulas at $(m, a, n) = (2, 3, 2)$: verifies
$\int_{-1}^{0} \widetilde{F}_{2, 3}(2; 2 x)\, \mathrm{d}x = 2^2 B_2(-3 / 2) = 47 / 3$. -/
theorem kellner_worpitzky_benchmark_two_three_two :
    ∫ x in (-1 : ℝ)..0, (noncentralTannyDowlingPoly (2 : ℝ) 3 2).eval (2 * x) = 47 / 3 ∧
      (2 : ℝ) ^ 2 * Polynomial.aeval (-(3 : ℝ) / 2) (Polynomial.bernoulli 2) = 47 / 3 := by
  have h1 := intervalIntegral_noncentralTannyDowlingPoly (m := 2) (by norm_num) 3 2
  have hB2 :
      Polynomial.aeval (-(3 : ℝ) / 2) (Polynomial.bernoulli 2) = 47 / 12 := by
    rw [aeval_bernoulli_eq_sum_noncentralWhitneySecond_real (by norm_num) 3 2,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : noncentralWhitneySecond (2 : ℝ) 3 2 0 = 9 := by
      rw [noncentralWhitneySecond_zero_right]
      norm_num
    have h1 : noncentralWhitneySecond (2 : ℝ) 3 2 1 = -4 := by
      rw [noncentralWhitneySecond_succ_succ, noncentralWhitneySecond_zero_right,
        noncentralWhitneySecond_succ_succ, noncentralWhitneySecond_zero_right,
        noncentralWhitneySecond_zero_succ]
      norm_num
    have h2 : noncentralWhitneySecond (2 : ℝ) 3 2 2 = 1 := noncentralWhitneySecond_self 2 3 2
    rw [h0, h1, h2]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [h1, hB2]
    norm_num
  · rw [hB2]
    norm_num

end KellnerIntegral

end Papers.arxiv_2511_07462
