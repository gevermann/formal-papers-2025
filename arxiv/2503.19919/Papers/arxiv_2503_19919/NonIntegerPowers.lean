module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Treeby, Edward Wang, "An Extension of
   the Prouhet-Tarry-Escott Problem to Nonnegative, Noninteger Powers", arXiv:2503.19919 (v1),
   https://arxiv.org/abs/2503.19919v1, DOI: https://doi.org/10.1080/00029890.2024.2419799.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2503_19919.IntegerPowers

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotic Vanishing of Thue–Morse Signed Sums for Non-Integer Powers

This module formalizes Section 3 of David Treeby and Edward Wang's paper
*An Extension of the Prouhet-Tarry-Escott Problem to Nonnegative, Noninteger Powers*
(`arXiv:2503.19919v1`).

We define the real-exponent Thue–Morse signed sum
$f_n^j(x) = \sum_{k=1}^{2^n} s_k (x + k)^j$, verify its agreement with `diffPoly` at nonnegative
integer exponents, establish Newton's generalized binomial theorem and its $O(x^{n+1})$ truncation
estimate from Mathlib's `Real.one_add_rpow_hasFPowerSeriesOnBall_zero`, reproduce the paper's
series-rearrangement proof showing $f_n^j(x) = O(x^{j - n})$ as $x \to \infty$, and deduce
$f_n^j(x) \to 0$ for all $j \in [0, n)$ together with the consecutive-integer
$\varepsilon$-closeness corollary.

## Main declarations

- `Papers.arxiv_2503_19919.signedPowerSum`: real-exponent signed power sum $f_n^j(x)$.
- `Papers.arxiv_2503_19919.signedPowerSum_natCast_eq_eval`: agreement with `diffPoly` at
  $j \in \mathbb{N}$.
- `Papers.arxiv_2503_19919.hasSum_binomial_one_add_rpow`,
  `Papers.arxiv_2503_19919.tsum_binomial_one_add_rpow`: Newton's generalized binomial theorem.
- `Papers.arxiv_2503_19919.one_add_rpow_sub_partialSum_eq_tsum`,
  `Papers.arxiv_2503_19919.one_add_rpow_sub_partialSum_isBigO`,
  `Papers.arxiv_2503_19919.binomialTail_isBigO`: tail formula and $O(x^{n+1})$ estimate.
- `Papers.arxiv_2503_19919.signedPowerSum_eq_rpow_mul_sum_tsum`,
  `Papers.arxiv_2503_19919.signedPowerSum_eq_rpow_mul_tsum_eval_zero`,
  `Papers.arxiv_2503_19919.signedPowerSum_eq_rpow_mul_sum_tail`,
  `Papers.arxiv_2503_19919.signedPowerSum_isBigO`: series rearrangement and $O(x^{j-n})$ bound.
- `Papers.arxiv_2503_19919.tendsto_signedPowerSum_atTop`,
  `Papers.arxiv_2503_19919.tendsto_signedPowerSum_nat_atTop`,
  `Papers.arxiv_2503_19919.exists_nat_abs_signedPowerSum_lt`: convergence $f_n^j(x) \to 0$ and
  arbitrarily small signed sums of consecutive integers.

## Source correspondence

- `monthly.tex` (lines 89–91, Newton's generalized binomial
  theorem): `hasSum_binomial_one_add_rpow`, `tsum_binomial_one_add_rpow`.
- `monthly.tex` (`\label{interestingequation}`, lines 93–95):
  `one_add_rpow_sub_partialSum_hasSum`, `one_add_rpow_sub_partialSum_eq_tsum`,
  `one_add_rpow_sub_partialSum_isBigO`, `binomialTail_isBigO`.
- `monthly.tex` (`\label{thm3}`, lines 96–121):
  `signedPowerSum_eq_rpow_mul_sum_tsum`, `signedPowerSum_eq_rpow_mul_tsum_eval_zero`,
  `signedPowerSum_eq_rpow_mul_sum_tail`, `signedPowerSum_isBigO`,
  `tendsto_signedPowerSum_atTop`.
- `monthly.tex` (lines 28, 55–61, 123–141, applications & Figure 1):
  `tendsto_signedPowerSum_nat_atTop`, `exists_nat_abs_signedPowerSum_lt`,
  `tendsto_signedPowerSum_three_half`, `tendsto_signedPowerSum_four_half`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_19919

open Filter Asymptotics
open scoped Topology

section SignedPowerSum

/-- The Thue–Morse signed sum of real powers
$f_n^j(x) = \sum_{r=0}^{2^n - 1} \varepsilon_{\mathrm{TM}}(r) (x + r + 1)^j$. -/
noncomputable def signedPowerSum (n : ℕ) (j x : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (2 ^ n), (TauCeti.thueMorseSign r : ℝ) * (x + ((r + 1 : ℕ) : ℝ)) ^ j

/-- Unfolding formula for `signedPowerSum`. -/
theorem signedPowerSum_def (n : ℕ) (j x : ℝ) :
    signedPowerSum n j x =
      ∑ r ∈ Finset.range (2 ^ n), (TauCeti.thueMorseSign r : ℝ) * (x + ((r + 1 : ℕ) : ℝ)) ^ j :=
  by rfl

/-- `1`-indexed sum representation of `signedPowerSum`:
$f_n^j(x) = \sum_{k=1}^{2^n} \varepsilon_{\mathrm{TM}}(k - 1) (x + k)^j$. -/
theorem signedPowerSum_eq_sum_Icc (n : ℕ) (j x : ℝ) :
    signedPowerSum n j x =
      ∑ k ∈ Finset.Icc 1 (2 ^ n), (TauCeti.thueMorseSign (k - 1) : ℝ) * (x + (k : ℝ)) ^ j := by
  rw [signedPowerSum_def]
  symm
  refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    refine ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Nat.sub_add_cancel hk.1]

/-- Base case $n = 0$ of `signedPowerSum`: $f_0^j(x) = (x + 1)^j$. -/
@[simp]
theorem signedPowerSum_zero (j x : ℝ) : signedPowerSum 0 j x = (x + 1) ^ j := by
  simp [signedPowerSum_def, TauCeti.thueMorseSign_zero]

/-- Recurrence relation for `signedPowerSum`: $f_{n+1}^j(x) = f_n^j(x) - f_n^j(x + 2^n)$. -/
theorem signedPowerSum_succ (n : ℕ) (j x : ℝ) :
    signedPowerSum (n + 1) j x =
      signedPowerSum n j x - signedPowerSum n j (x + (2 : ℝ) ^ n) := by
  simp only [signedPowerSum_def, pow_succ', two_mul, Finset.sum_range_add, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr' : r < 2 ^ n := Finset.mem_range.mp hr
  rw [TauCeti.thueMorseSign_two_pow_add hr', Int.cast_neg, neg_mul]
  congr 3
  push_cast
  ring

/-- At any nonnegative integer exponent `m : ℕ`, `signedPowerSum n m x` agrees with the polynomial
evaluation `(diffPoly (R := ℝ) m n).eval x`. -/
theorem signedPowerSum_natCast_eq_eval (n m : ℕ) (x : ℝ) :
    signedPowerSum n (m : ℝ) x = (diffPoly (R := ℝ) m n).eval x := by
  rw [signedPowerSum_def, eval_diffPoly_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Real.rpow_natCast]

/-- For every nonnegative integer `i < n`, `signedPowerSum n (i : ℝ) x = 0`. -/
theorem signedPowerSum_natCast_eq_zero {i n : ℕ} (hi : i < n) (x : ℝ) :
    signedPowerSum n (i : ℝ) x = 0 := by
  rw [signedPowerSum_natCast_eq_eval, eval_diffPoly_eq_zero_of_lt hi x]

end SignedPowerSum

section GeneralizedBinomial

/-- **Newton's generalized binomial theorem** (`HasSum` form): for any real exponent `j` and any
`-1 < x < 1`, the binomial series $\sum_{i=0}^\infty \binom{j}{i} x^i$ converges unconditionally to
$(1 + x)^j$. -/
theorem hasSum_binomial_one_add_rpow {j x : ℝ} (hx₁ : -1 < x) (hx₂ : x < 1) :
    HasSum (fun i : ℕ ↦ Ring.choose j i * x ^ i) ((1 + x) ^ j) := by
  have hmem : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one]
    exact abs_lt.mpr ⟨hx₁, hx₂⟩
  simpa [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using
    (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := j)).hasSum_sub hmem

/-- **Newton's generalized binomial theorem** (`tsum` form): for any real exponent `j` and any
`-1 < x < 1`, $(1 + x)^j = \sum_{i=0}^\infty \binom{j}{i} x^i$. -/
theorem tsum_binomial_one_add_rpow {j x : ℝ} (hx₁ : -1 < x) (hx₂ : x < 1) :
    (1 + x) ^ j = ∑' i : ℕ, Ring.choose j i * x ^ i :=
  (hasSum_binomial_one_add_rpow hx₁ hx₂).tsum_eq.symm

/-- Tail `HasSum` identity for Newton's binomial series starting at index `m`. -/
theorem one_add_rpow_sub_sum_range_hasSum (j : ℝ) (m : ℕ) {x : ℝ} (hx₁ : -1 < x) (hx₂ : x < 1) :
    HasSum (fun i : ℕ ↦ Ring.choose j (i + m) * x ^ (i + m))
      ((1 + x) ^ j - ∑ i ∈ Finset.range m, Ring.choose j i * x ^ i) :=
  (hasSum_nat_add_iff' m).mpr (hasSum_binomial_one_add_rpow hx₁ hx₂)

/-- Tail `tsum` identity for $(1 + x)^j - \sum_{i < m} \binom{j}{i} x^i$ when `-1 < x < 1`. -/
theorem one_add_rpow_sub_sum_range_eq_tsum (j : ℝ) (m : ℕ) {x : ℝ} (hx₁ : -1 < x) (hx₂ : x < 1) :
    (1 + x) ^ j - ∑ i ∈ Finset.range m, Ring.choose j i * x ^ i =
      ∑' i : ℕ, Ring.choose j (i + m) * x ^ (i + m) :=
  (one_add_rpow_sub_sum_range_hasSum j m hx₁ hx₂).tsum_eq.symm

/-- Remainder `HasSum` identity up to degree `n`:
$(1 + x)^j - \sum_{i=0}^n \binom{j}{i} x^i = \sum_{i=n+1}^\infty \binom{j}{i} x^i$. -/
theorem one_add_rpow_sub_partialSum_hasSum (j : ℝ) (n : ℕ) {x : ℝ} (hx₁ : -1 < x) (hx₂ : x < 1) :
    HasSum (fun i : ℕ ↦ Ring.choose j (i + (n + 1)) * x ^ (i + (n + 1)))
      ((1 + x) ^ j - ∑ i ∈ Finset.range (n + 1), Ring.choose j i * x ^ i) :=
  one_add_rpow_sub_sum_range_hasSum j (n + 1) hx₁ hx₂

/-- Remainder `tsum` identity up to degree `n`:
$(1 + x)^j - \sum_{i=0}^n \binom{j}{i} x^i = \sum_{i=n+1}^\infty \binom{j}{i} x^i$. -/
theorem one_add_rpow_sub_partialSum_eq_tsum (j : ℝ) (n : ℕ) {x : ℝ} (hx₁ : -1 < x) (hx₂ : x < 1) :
    (1 + x) ^ j - ∑ i ∈ Finset.range (n + 1), Ring.choose j i * x ^ i =
      ∑' i : ℕ, Ring.choose j (i + (n + 1)) * x ^ (i + (n + 1)) :=
  one_add_rpow_sub_sum_range_eq_tsum j (n + 1) hx₁ hx₂

/-- Asymptotic remainder estimate for Newton's generalized binomial series as $x \to 0$:
$(1 + x)^j - \sum_{i=0}^n \binom{j}{i} x^i = O(x^{n+1})$. -/
theorem one_add_rpow_sub_partialSum_isBigO (j : ℝ) (n : ℕ) :
    (fun x : ℝ ↦ (1 + x) ^ j - ∑ i ∈ Finset.range (n + 1), Ring.choose j i * x ^ i) =O[𝓝 0]
      fun x : ℝ ↦ x ^ (n + 1) := by
  have h := (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := j)).isBigO_sub_partialSum_pow (n + 1)
  have heq :
      (fun x : ℝ ↦ (1 + x) ^ j - ∑ i ∈ Finset.range (n + 1), Ring.choose j i * x ^ i) =
        fun x : ℝ ↦ (1 + (0 + x)) ^ j - (binomialSeries ℝ j).partialSum (n + 1) x := by
    ext x
    simp [FormalMultilinearSeries.partialSum, binomialSeries, mul_comm]
  rw [heq]
  refine h.trans (IsBigO.of_norm_right ?_)
  refine (isBigO_refl (fun x : ℝ ↦ ‖x‖ ^ (n + 1)) (𝓝 0)).congr' .rfl ?_
  filter_upwards with x
  simp [norm_pow]

/-- Asymptotic $O(x^{n+1})$ bound on the shifted infinite tail
$\sum_{i=n+1}^\infty \binom{j}{i} x^i$ as $x \to 0$. -/
theorem binomialTail_isBigO (j : ℝ) (n : ℕ) :
    (fun x : ℝ ↦ ∑' i : ℕ, Ring.choose j (i + (n + 1)) * x ^ (i + (n + 1))) =O[𝓝 0]
      fun x : ℝ ↦ x ^ (n + 1) := by
  refine (one_add_rpow_sub_partialSum_isBigO j n).congr' ?_ .rfl
  have hball : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hball] with x hx
  exact one_add_rpow_sub_partialSum_eq_tsum j n hx.1 hx.2

end GeneralizedBinomial

section Convergence

private lemma div_bounds_of_mem_range {n r : ℕ} (hr : r ∈ Finset.range (2 ^ n))
    {x : ℝ} (hx : (2 ^ n : ℝ) < x) :
    -1 < ((r + 1 : ℕ) : ℝ) / x ∧ ((r + 1 : ℕ) : ℝ) / x < 1 := by
  have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx
  have hr' : r < 2 ^ n := Finset.mem_range.mp hr
  have hk_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hk_le : ((r + 1 : ℕ) : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hr'
  have hdiv_lt : ((r + 1 : ℕ) : ℝ) / x < 1 := (div_lt_one hx0).mpr (lt_of_le_of_lt hk_le hx)
  have hdiv_pos : 0 < ((r + 1 : ℕ) : ℝ) / x := div_pos hk_pos hx0
  exact ⟨by linarith, hdiv_lt⟩

/-- Factoring out $x^j$ for $x > 2^n$ and expanding each $(1 + k/x)^j$ by Newton's generalized
binomial theorem expresses $f_n^j(x)$ as a finite Thue–Morse combination of binomial series. -/
theorem signedPowerSum_eq_rpow_mul_sum_tsum (n : ℕ) (j : ℝ) {x : ℝ} (hx : (2 ^ n : ℝ) < x) :
    signedPowerSum n j x =
      x ^ j * ∑ r ∈ Finset.range (2 ^ n),
        (TauCeti.thueMorseSign r : ℝ) *
          ∑' i : ℕ, Ring.choose j i * (((r + 1 : ℕ) : ℝ) / x) ^ i := by
  have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx
  rw [signedPowerSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  obtain ⟨hdiv_neg, hdiv_lt⟩ := div_bounds_of_mem_range hr hx
  have hfac : x + ((r + 1 : ℕ) : ℝ) = x * (1 + ((r + 1 : ℕ) : ℝ) / x) := by
    field_simp
  rw [hfac, Real.mul_rpow hx0.le (by positivity),
    tsum_binomial_one_add_rpow hdiv_neg hdiv_lt]
  ring

/-- Reversing the finite sum over $k$ and the infinite binomial series over $i$ expresses
$f_n^j(x)$ in terms of $f_n^i(0)$ for $x > 2^n$. -/
theorem signedPowerSum_eq_rpow_mul_tsum_eval_zero (n : ℕ) (j : ℝ) {x : ℝ}
    (hx : (2 ^ n : ℝ) < x) :
    signedPowerSum n j x =
      x ^ j * ∑' i : ℕ, (1 / x ^ i) * Ring.choose j i * signedPowerSum n (i : ℝ) 0 := by
  rw [signedPowerSum_eq_rpow_mul_sum_tsum n j hx]
  congr 1
  have hsumm :
      ∀ r ∈ Finset.range (2 ^ n),
        Summable fun i : ℕ ↦
          (TauCeti.thueMorseSign r : ℝ) *
            (Ring.choose j i * (((r + 1 : ℕ) : ℝ) / x) ^ i) := by
    intro r hr
    obtain ⟨hdiv_neg, hdiv_lt⟩ := div_bounds_of_mem_range hr hx
    exact (hasSum_binomial_one_add_rpow (j := j) hdiv_neg hdiv_lt).summable.mul_left _
  calc
    ∑ r ∈ Finset.range (2 ^ n),
        (TauCeti.thueMorseSign r : ℝ) *
          ∑' i : ℕ, Ring.choose j i * (((r + 1 : ℕ) : ℝ) / x) ^ i
      = ∑ r ∈ Finset.range (2 ^ n),
          ∑' i : ℕ, (TauCeti.thueMorseSign r : ℝ) *
            (Ring.choose j i * (((r + 1 : ℕ) : ℝ) / x) ^ i) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← tsum_mul_left]
    _ = ∑' i : ℕ, ∑ r ∈ Finset.range (2 ^ n),
          (TauCeti.thueMorseSign r : ℝ) *
            (Ring.choose j i * (((r + 1 : ℕ) : ℝ) / x) ^ i) := (Summable.tsum_finsetSum hsumm).symm
    _ = ∑' i : ℕ, (1 / x ^ i) * Ring.choose j i * signedPowerSum n (i : ℝ) 0 := by
          refine tsum_congr fun i ↦ ?_
          rw [signedPowerSum_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [div_pow, zero_add, Real.rpow_natCast]
          ring

/-- Canceling the terms $i < n$ via $f_n^i(0) = 0$ and reversing the order of summation once more
restricts the tail series to indices $i \ge n$ for $x > 2^n$. -/
theorem signedPowerSum_eq_rpow_mul_sum_tail (n : ℕ) (j : ℝ) {x : ℝ} (hx : (2 ^ n : ℝ) < x) :
    signedPowerSum n j x =
      x ^ j * ∑ r ∈ Finset.range (2 ^ n),
        (TauCeti.thueMorseSign r : ℝ) *
          ∑' m : ℕ, Ring.choose j (m + n) * (((r + 1 : ℕ) : ℝ) / x) ^ (m + n) := by
  have hterm :
      ∀ r ∈ Finset.range (2 ^ n),
        Summable fun m : ℕ ↦
          (TauCeti.thueMorseSign r : ℝ) *
            (Ring.choose j (m + n) * (((r + 1 : ℕ) : ℝ) / x) ^ (m + n)) := by
    intro r hr
    obtain ⟨hdiv_neg, hdiv_lt⟩ := div_bounds_of_mem_range hr hx
    exact (one_add_rpow_sub_sum_range_hasSum j n hdiv_neg hdiv_lt).summable.mul_left _
  have hsum_tail :
      Summable fun i : ℕ ↦ (1 / x ^ i) * Ring.choose j i * signedPowerSum n (i : ℝ) 0 := by
    have hs :
        Summable fun i : ℕ ↦
          ∑ r ∈ Finset.range (2 ^ n),
            (TauCeti.thueMorseSign r : ℝ) *
              (Ring.choose j i * (((r + 1 : ℕ) : ℝ) / x) ^ i) := by
      refine summable_sum fun r hr ↦ ?_
      obtain ⟨hdiv_neg, hdiv_lt⟩ := div_bounds_of_mem_range hr hx
      exact (hasSum_binomial_one_add_rpow (j := j) hdiv_neg hdiv_lt).summable.mul_left _
    refine hs.congr fun i ↦ ?_
    rw [signedPowerSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [div_pow, zero_add, Real.rpow_natCast]
    ring
  rw [signedPowerSum_eq_rpow_mul_tsum_eval_zero n j hx]
  congr 1
  rw [← hsum_tail.sum_add_tsum_nat_add n]
  have hhead :
      ∑ i ∈ Finset.range n, (1 / x ^ i) * Ring.choose j i * signedPowerSum n (i : ℝ) 0 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [signedPowerSum_natCast_eq_zero (Finset.mem_range.mp hi) 0, mul_zero]
  rw [hhead, zero_add]
  have hswap :
      (∑' m : ℕ, (1 / x ^ (m + n)) * Ring.choose j (m + n) * signedPowerSum n ((m + n : ℕ) : ℝ) 0) =
        ∑' m : ℕ, ∑ r ∈ Finset.range (2 ^ n),
          (TauCeti.thueMorseSign r : ℝ) *
            (Ring.choose j (m + n) * (((r + 1 : ℕ) : ℝ) / x) ^ (m + n)) := by
    refine tsum_congr fun m ↦ ?_
    rw [signedPowerSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [div_pow, zero_add, Real.rpow_natCast]
    ring
  rw [hswap, Summable.tsum_finsetSum hterm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← tsum_mul_left]

/-- Asymptotic estimate for $f_n^j(x)$: for every $n : \mathbb{N}$ and $j : \mathbb{R}$,
$f_n^j(x) = O(x^{j - n})$ as $x \to \infty$. -/
theorem signedPowerSum_isBigO (n : ℕ) (j : ℝ) :
    signedPowerSum n j =O[atTop] fun x : ℝ ↦ x ^ (j - (n : ℝ)) := by
  cases n with
  | zero =>
    have hpow :
        (fun x : ℝ ↦ signedPowerSum 0 j x) =ᶠ[atTop] fun x : ℝ ↦ x ^ j * (1 + 1 / x) ^ j := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      rw [signedPowerSum_zero]
      have hfac : x + 1 = x * (1 + 1 / x) := by field_simp
      rw [hfac, Real.mul_rpow hx0.le (by positivity)]
    have htend : Tendsto (fun x : ℝ ↦ (1 + 1 / x) ^ j) atTop (𝓝 ((1 + 0 : ℝ) ^ j)) := by
      refine Tendsto.rpow ?_ tendsto_const_nhds (by norm_num)
      exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have hO1 : (fun x : ℝ ↦ (1 + 1 / x) ^ j) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
      htend.isBigO_one ℝ
    have hO : (fun x : ℝ ↦ x ^ j * (1 + 1 / x) ^ j) =O[atTop] fun x : ℝ ↦ x ^ j := by
      simpa using (isBigO_refl (fun x : ℝ ↦ x ^ j) atTop).mul hO1
    refine (hO.congr' hpow.symm .rfl).congr' .rfl ?_
    filter_upwards with x
    simp
  | succ m =>
    have htail_r :
        ∀ r ∈ Finset.range (2 ^ (m + 1)),
          (fun x : ℝ ↦
              (TauCeti.thueMorseSign r : ℝ) *
                ∑' k : ℕ, Ring.choose j (k + (m + 1)) * (((r + 1 : ℕ) : ℝ) / x) ^ (k + (m + 1)))
            =O[atTop] fun x : ℝ ↦ x ^ (-((m + 1 : ℕ) : ℝ)) := by
      intro r _
      have htend : Tendsto (fun x : ℝ ↦ ((r + 1 : ℕ) : ℝ) / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hcomp := (binomialTail_isBigO j m).comp_tendsto htend
      have hpow :
          (fun x : ℝ ↦ (((r + 1 : ℕ) : ℝ) / x) ^ (m + 1)) =O[atTop]
            fun x : ℝ ↦ x ^ (-((m + 1 : ℕ) : ℝ)) := by
        refine (isBigO_const_mul_self (((r + 1 : ℕ) : ℝ) ^ (m + 1))
          (fun x : ℝ ↦ x ^ (-((m + 1 : ℕ) : ℝ))) atTop).congr' ?_ .rfl
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [div_pow, Real.rpow_neg hx.le, Real.rpow_natCast, div_eq_mul_inv]
      exact (hcomp.trans hpow).const_mul_left _
    have hsum :
        (fun x : ℝ ↦ ∑ r ∈ Finset.range (2 ^ (m + 1)),
            (TauCeti.thueMorseSign r : ℝ) *
              ∑' k : ℕ, Ring.choose j (k + (m + 1)) * (((r + 1 : ℕ) : ℝ) / x) ^ (k + (m + 1)))
          =O[atTop] fun x : ℝ ↦ x ^ (-((m + 1 : ℕ) : ℝ)) := by
      refine (IsBigO.sum htail_r).congr_left fun x ↦ ?_
      rw [Finset.sum_apply]
    have hmul := (isBigO_refl (fun x : ℝ ↦ x ^ j) atTop).mul hsum
    have hleft :
        signedPowerSum (m + 1) j =ᶠ[atTop] fun x : ℝ ↦
          x ^ j * ∑ r ∈ Finset.range (2 ^ (m + 1)),
            (TauCeti.thueMorseSign r : ℝ) *
              ∑' k : ℕ, Ring.choose j (k + (m + 1)) * (((r + 1 : ℕ) : ℝ) / x) ^ (k + (m + 1)) := by
      filter_upwards [eventually_gt_atTop (2 ^ (m + 1) : ℝ)] with x hx
      exact signedPowerSum_eq_rpow_mul_sum_tail (m + 1) j hx
    have hright :
        (fun x : ℝ ↦ x ^ j * x ^ (-((m + 1 : ℕ) : ℝ))) =ᶠ[atTop]
          fun x : ℝ ↦ x ^ (j - ((m + 1 : ℕ) : ℝ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← Real.rpow_add hx, ← sub_eq_add_neg]
    exact hmul.congr' hleft.symm hright

/-- Asymptotic convergence for exponents `j < n`: $f_n^j(x) \to 0$ as $x \to \infty$. -/
theorem tendsto_signedPowerSum_atTop_of_lt (n : ℕ) {j : ℝ} (hj : j < n) :
    Tendsto (signedPowerSum n j) atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (j - (n : ℝ))) atTop (𝓝 0) := by
    have hneg : 0 < (n : ℝ) - j := by linarith
    simpa [neg_sub] using tendsto_rpow_neg_atTop hneg
  exact (signedPowerSum_isBigO n j).trans_tendsto hpow

/-- For any nonnegative integer `n` and `j ∈ [0, n)`, $f_n^j(x) \to 0$ as $x \to \infty$. -/
theorem tendsto_signedPowerSum_atTop (n : ℕ) {j : ℝ} (hj : j ∈ Set.Ico (0 : ℝ) n) :
    Tendsto (signedPowerSum n j) atTop (𝓝 0) :=
  tendsto_signedPowerSum_atTop_of_lt n hj.2

/-- Consecutive-integer specialization: for $n \in \mathbb{N}$ and $j \in [0, n)$, the signed sum
of $j$-th powers over `m + 1, …, m + 2^n` tends to `0` as `m : ℕ → ∞`. -/
theorem tendsto_signedPowerSum_nat_atTop (n : ℕ) {j : ℝ} (hj : j ∈ Set.Ico (0 : ℝ) n) :
    Tendsto (fun m : ℕ ↦ signedPowerSum n j m) atTop (𝓝 0) :=
  (tendsto_signedPowerSum_atTop n hj).comp tendsto_natCast_atTop_atTop

/-- Arbitrarily close approximation to zero: for any $n \in \mathbb{N}$, $j \in [0, n)$, and
$\varepsilon > 0$, there exists $N : \mathbb{N}$ such that for all integers $m \ge N$, the signed
sum of $j$-th powers of the $2^n$ consecutive integers $m + 1, \dots, m + 2^n$ has absolute value
strictly less than $\varepsilon$. -/
theorem exists_nat_abs_signedPowerSum_lt (n : ℕ) {j : ℝ} (hj : j ∈ Set.Ico (0 : ℝ) n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, |signedPowerSum n j m| < ε := by
  have ht := (tendsto_signedPowerSum_nat_atTop n hj).eventually (Metric.ball_mem_nhds 0 hε)
  simpa [Real.dist_eq, sub_zero, eventually_atTop] using ht

end Convergence

section ConcreteExamples

/-- Square-root specialization on eight terms ($n = 3$, $j = 1/2$):
$f_3^{1/2}(x) \to 0$ as $x \to \infty$. -/
theorem tendsto_signedPowerSum_three_half :
    Tendsto (signedPowerSum 3 (1 / 2 : ℝ)) atTop (𝓝 0) :=
  tendsto_signedPowerSum_atTop 3 ⟨by norm_num, by norm_num⟩

/-- Square-root specialization on sixteen consecutive terms ($n = 4$, $j = 1/2$):
$f_4^{1/2}(x) \to 0$ as $x \to \infty$. -/
theorem tendsto_signedPowerSum_four_half :
    Tendsto (signedPowerSum 4 (1 / 2 : ℝ)) atTop (𝓝 0) :=
  tendsto_signedPowerSum_atTop 4 ⟨by norm_num, by norm_num⟩

end ConcreteExamples

end Papers.arxiv_2503_19919
