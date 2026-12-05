module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "On Some Series Involving the Central Binomial Coefficients", arXiv:2505.11575 (v1),
   https://arxiv.org/abs/2505.11575. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2505_11575.MainSeries

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Additional Central-Binomial, Lucas–Fibonacci, and Harmonic Series

This module formalizes Section 4 ("Some additional series") of Adegoke, Frontczak, and Goy
(`arXiv:2505.11575v1`) under standard Lean axioms:

* Parity bisection identities for arbitrary real or complex sequences weighted by
  $(-1)^{\lceil n/2 \rceil} \pm (-1)^{\lfloor n/2 \rfloor}$ (`RCLike`), proved unconditionally
  in both `HasSum` and `tsum` form without summability hypotheses.
* Four-step central-binomial power series involving $\binom{4n}{2n} / 2^{4n}$ and
  $\binom{4n+2}{2n+1} / 2^{4n+2}$ on $(-1, 1)$ (in verbatim real form on $[0, 1)$, unified
  principal-branch complex form across $(-1, 1)$, and unified real `Real.sign` form across
  $(-1, 1)$), together with the quadratic substitution on $(0, 1)$.
* Even-indexed Lucas and Fibonacci evaluations of $\binom{4n}{2n}$ series, including the special
  evaluation $\sum_{n=0}^\infty \binom{4n}{2n} / 20^n = \sqrt{\varphi \sqrt{5}}$.
* Logarithmic beta-type and algebraic-logarithmic integrals on $[0, 1]$ and the closed-form
  harmonic central-binomial series
  $\sum_{n=0}^\infty \frac{\binom{4n}{2n}}{2^{4n}} \frac{H_{n+1}}{n+1}
  = \frac{80}{9} - \frac{32\sqrt{2}}{9} - \frac{8\sqrt{2}}{3} \ln\frac{1 + \sqrt{2}}{2}$.

## Main declarations

* `hasSum_ceil_add_floor_mul_iff`, `tsum_ceil_add_floor_mul`, `hasSum_ceil_sub_floor_mul_iff`,
  `tsum_ceil_sub_floor_mul`, `tsum_ceil_sub_floor_mul_single_one_ne`.
* `sqrt_sub_div_add_sqrt_add_div`, `hasSum_alt_choose_four_mul_pow`,
  `tsum_alt_choose_four_mul_pow`, `hasSum_choose_four_mul_pow`, `tsum_choose_four_mul_pow`,
  `hasSum_choose_four_mul_one_sub_sq`, `tsum_choose_four_mul_one_sub_sq`,
  `hasSum_alt_choose_four_mul_add_two_pow_of_nonneg`, `hasSum_alt_choose_four_mul_add_two_pow`,
  `hasSum_choose_four_mul_add_two_pow_of_nonneg`, `hasSum_choose_four_mul_add_two_pow`,
  `hasSum_ofReal_alt_choose_four_mul_add_two_pow`, `tsum_ofReal_alt_choose_four_mul_add_two_pow`,
  `hasSum_ofReal_choose_four_mul_add_two_pow`, `tsum_ofReal_choose_four_mul_add_two_pow`,
  `tsum_alt_choose_four_mul_add_two_neg_half_pos`, `tsum_choose_four_mul_add_two_neg_half_neg`.
* `goldenRatio_zpow_half_add_abs_goldenConj_zpow_half`, `hasSum_choose_four_mul_intLucas_div`,
  `hasSum_choose_four_mul_intLucas_div_of_four_dvd`, `tsum_choose_four_mul_intLucas_div_two_ne`,
  `hasSum_choose_four_mul_div_intLucas_sq`, `hasSum_choose_four_mul_div_intLucas_sq_of_pos`,
  `tsum_choose_four_mul_div_intLucas_sq_neg_two_ne`, `hasSum_choose_four_mul_div_twenty_pow`,
  `tsum_choose_four_mul_div_twenty_pow`.
* `coe_harmonic_eq_sum_Icc`, `integral_one_sub_pow_mul_log`,
  `integral_mul_one_sub_sq_pow_mul_log`, `hasDerivAt_primitive_sqrt_one_add_mul_log`,
  `integral_sqrt_one_add_mul_log`, `hasSum_choose_four_mul_harmonic_succ`,
  `tsum_choose_four_mul_harmonic_succ`.

## Source correspondence

* Section 4, p. 9, Lemma 14 (`\label{lem.ao89abl}`): `hasSum_ceil_add_floor_mul_iff` through
  `tsum_ceil_sub_floor_mul_single_one_ne`.
* Section 4, p. 10, Theorem 15 (`\label{thm.xeo97nr}`), Eq. `(4.1)` (`\label{eq.ecfsok7}`), and
  Eq. `(4.5)` (`\label{eq.r84jsze}`): `sqrt_sub_div_add_sqrt_add_div` through
  `tsum_ofReal_choose_four_mul_add_two_pow`.
* Section 4, p. 10, Theorem 16 (`\label{KA_1}`), Eqs. `(4.2)` (`\label{eq.fw15prg}`), `(4.3)`
  (`\label{eq.b3tts0w}`), and `(4.4)` (`\label{eq.wo12uea}`):
  `goldenRatio_zpow_half_add_abs_goldenConj_zpow_half` through
  `tsum_choose_four_mul_div_twenty_pow`.
* Section 4, p. 10, Theorem 17 (`\label{KA_2}`) and Eq. `(4.6)` (`\label{eq.i5qptp9}`):
  `coe_harmonic_eq_sum_Icc` through `tsum_choose_four_mul_harmonic_succ`.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped Topology Real

namespace Papers.arxiv_2505_11575

/-! ### Ceiling–floor parity bisection identities -/

section ParityBisection

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma neg_one_zpow_ceil_half_rcLike (n : ℕ) :
    (-1 : 𝕜) ^ (⌈(n : ℝ) / 2⌉ : ℤ) = (-1 : 𝕜) ^ ((n + 1) / 2) := by
  have h := congr_arg (algebraMap ℝ 𝕜) (neg_one_zpow_ceil_half n)
  simpa only [map_zpow₀, map_pow, map_neg, map_one] using h

private lemma neg_one_zpow_floor_half_rcLike (n : ℕ) :
    (-1 : 𝕜) ^ (⌊(n : ℝ) / 2⌋ : ℤ) = (-1 : 𝕜) ^ (n / 2) := by
  have h := congr_arg (algebraMap ℝ 𝕜) (neg_one_zpow_floor_half n)
  simpa only [map_zpow₀, map_pow, map_neg, map_one] using h

private lemma ceil_add_floor_even (k : ℕ) :
    (-1 : 𝕜) ^ (⌈((2 * k : ℕ) : ℝ) / 2⌉ : ℤ) + (-1 : 𝕜) ^ (⌊((2 * k : ℕ) : ℝ) / 2⌋ : ℤ) =
      2 * (-1 : 𝕜) ^ k := by
  rw [neg_one_zpow_ceil_half_rcLike, neg_one_zpow_floor_half_rcLike,
    show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega]; ring

private lemma ceil_add_floor_odd (k : ℕ) :
    (-1 : 𝕜) ^ (⌈((2 * k + 1 : ℕ) : ℝ) / 2⌉ : ℤ) +
      (-1 : 𝕜) ^ (⌊((2 * k + 1 : ℕ) : ℝ) / 2⌋ : ℤ) = 0 := by
  rw [neg_one_zpow_ceil_half_rcLike, neg_one_zpow_floor_half_rcLike,
    show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega, pow_succ]; ring

private lemma ceil_sub_floor_even (k : ℕ) :
    (-1 : 𝕜) ^ (⌈((2 * k : ℕ) : ℝ) / 2⌉ : ℤ) - (-1 : 𝕜) ^ (⌊((2 * k : ℕ) : ℝ) / 2⌋ : ℤ) = 0 := by
  rw [neg_one_zpow_ceil_half_rcLike, neg_one_zpow_floor_half_rcLike,
    show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega]; ring

private lemma ceil_sub_floor_odd (k : ℕ) :
    (-1 : 𝕜) ^ (⌈((2 * k + 1 : ℕ) : ℝ) / 2⌉ : ℤ) -
      (-1 : 𝕜) ^ (⌊((2 * k + 1 : ℕ) : ℝ) / 2⌋ : ℤ) = -2 * (-1 : 𝕜) ^ k := by
  rw [neg_one_zpow_ceil_half_rcLike, neg_one_zpow_floor_half_rcLike,
    show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega, pow_succ]; ring

private lemma hasSum_const_mul_iff {c : 𝕜} (hc : c ≠ 0) (g : ℕ → 𝕜) (S : 𝕜) :
    HasSum (fun n : ℕ ↦ c * g n) (c * S) ↔ HasSum g S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_left c⟩
  simpa only [inv_mul_cancel_left₀ hc] using h.mul_left c⁻¹

/-- Unconditional `HasSum` equivalence for the sum of ceiling and floor sign weights over any real
or complex field `𝕜`: $\sum_{n=0}^\infty \bigl((-1)^{\lceil n/2 \rceil} + (-1)^{\lfloor n/2 \rfloor}
\bigr) f_n$ sums to $2 S$ if and only if $\sum_{n=0}^\infty (-1)^n f_{2n}$ sums to $S$. -/
theorem hasSum_ceil_add_floor_mul_iff (f : ℕ → 𝕜) (S : 𝕜) :
    HasSum (fun n : ℕ ↦
        ((-1 : 𝕜) ^ (⌈(n : ℝ) / 2⌉ : ℤ) + (-1 : 𝕜) ^ (⌊(n : ℝ) / 2⌋ : ℤ)) * f n) (2 * S) ↔
      HasSum (fun n : ℕ ↦ (-1 : 𝕜) ^ n * f (2 * n)) S := by
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b h ↦ by dsimp at h; omega
  rw [← hinj.hasSum_iff]
  · have hfun : ((fun n : ℕ ↦ ((-1 : 𝕜) ^ (⌈(n : ℝ) / 2⌉ : ℤ) +
        (-1 : 𝕜) ^ (⌊(n : ℝ) / 2⌋ : ℤ)) * f n) ∘ fun n : ℕ ↦ 2 * n) =
        fun n : ℕ ↦ 2 * ((-1 : 𝕜) ^ n * f (2 * n)) :=
      funext fun n ↦ by dsimp; rw [ceil_add_floor_even, mul_assoc]
    rw [hfun]
    exact hasSum_const_mul_iff (two_ne_zero : (2 : 𝕜) ≠ 0) _ S
  · intro m hm
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact False.elim (hm ⟨k, rfl⟩)
    · rw [ceil_add_floor_odd, zero_mul]

/-- Unconditional `tsum` bisection identity $\sum_{n=0}^\infty \bigl((-1)^{\lceil n/2 \rceil} +
(-1)^{\lfloor n/2 \rfloor}\bigr) f_n = 2 \sum_{n=0}^\infty (-1)^n f_{2n}$ over `ℝ` or `ℂ`. -/
theorem tsum_ceil_add_floor_mul (f : ℕ → 𝕜) :
    (∑' n : ℕ, ((-1 : 𝕜) ^ (⌈(n : ℝ) / 2⌉ : ℤ) + (-1 : 𝕜) ^ (⌊(n : ℝ) / 2⌋ : ℤ)) * f n) =
      2 * ∑' n : ℕ, (-1 : 𝕜) ^ n * f (2 * n) := by
  have hsurj : Function.Surjective (fun S : 𝕜 ↦ 2 * S) := fun y ↦
    ⟨2⁻¹ * y, mul_inv_cancel_left₀ (two_ne_zero : (2 : 𝕜) ≠ 0) y⟩
  exact hsurj.tsum_eq_tsum_of_hasSum_iff_hasSum (mul_zero 2)
    (fun {S} ↦ hasSum_ceil_add_floor_mul_iff f S)

/-- Unconditional `HasSum` equivalence for the difference of ceiling and floor sign weights over
`ℝ` or `ℂ`: $\sum_{n=0}^\infty \bigl((-1)^{\lceil n/2 \rceil} - (-1)^{\lfloor n/2 \rfloor}\bigr)
f_n$ sums to $-2 S$ if and only if $\sum_{n=0}^\infty (-1)^n f_{2n+1}$ sums to $S$. -/
theorem hasSum_ceil_sub_floor_mul_iff (f : ℕ → 𝕜) (S : 𝕜) :
    HasSum (fun n : ℕ ↦
        ((-1 : 𝕜) ^ (⌈(n : ℝ) / 2⌉ : ℤ) - (-1 : 𝕜) ^ (⌊(n : ℝ) / 2⌋ : ℤ)) * f n) (-2 * S) ↔
      HasSum (fun n : ℕ ↦ (-1 : 𝕜) ^ n * f (2 * n + 1)) S := by
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := fun a b h ↦ by dsimp at h; omega
  have hne : (-2 : 𝕜) ≠ 0 := neg_ne_zero.mpr two_ne_zero
  rw [← hinj.hasSum_iff]
  · have hfun : ((fun n : ℕ ↦ ((-1 : 𝕜) ^ (⌈(n : ℝ) / 2⌉ : ℤ) -
        (-1 : 𝕜) ^ (⌊(n : ℝ) / 2⌋ : ℤ)) * f n) ∘ fun n : ℕ ↦ 2 * n + 1) =
        fun n : ℕ ↦ -2 * ((-1 : 𝕜) ^ n * f (2 * n + 1)) :=
      funext fun n ↦ by dsimp; rw [ceil_sub_floor_odd, mul_assoc]
    rw [hfun]
    exact hasSum_const_mul_iff hne _ S
  · intro m hm
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [ceil_sub_floor_even, zero_mul]
    · exact False.elim (hm ⟨k, rfl⟩)

/-- Unconditional `tsum` bisection identity $\sum_{n=0}^\infty \bigl((-1)^{\lceil n/2 \rceil} -
(-1)^{\lfloor n/2 \rfloor}\bigr) f_n = -2 \sum_{n=0}^\infty (-1)^n f_{2n+1}$ over `ℝ` or `ℂ`. -/
theorem tsum_ceil_sub_floor_mul (f : ℕ → 𝕜) :
    (∑' n : ℕ, ((-1 : 𝕜) ^ (⌈(n : ℝ) / 2⌉ : ℤ) - (-1 : 𝕜) ^ (⌊(n : ℝ) / 2⌋ : ℤ)) * f n) =
      -2 * ∑' n : ℕ, (-1 : 𝕜) ^ n * f (2 * n + 1) := by
  have hne : (-2 : 𝕜) ≠ 0 := neg_ne_zero.mpr two_ne_zero
  have hsurj : Function.Surjective (fun S : 𝕜 ↦ -2 * S) := fun y ↦
    ⟨(-2)⁻¹ * y, mul_inv_cancel_left₀ hne y⟩
  exact hsurj.tsum_eq_tsum_of_hasSum_iff_hasSum (mul_zero (-2))
    (fun {S} ↦ hasSum_ceil_sub_floor_mul_iff f S)

/-- Counterexample showing that the factor $+2$ in place of $-2$ fails for $f = \delta_1$: the
left-hand side evaluates to $-2$, whereas $2 \sum_{n=0}^\infty (-1)^n f_{2n+1}$ evaluates to $2$. -/
theorem tsum_ceil_sub_floor_mul_single_one_ne :
    (∑' n : ℕ, ((-1 : 𝕜) ^ (⌈(n : ℝ) / 2⌉ : ℤ) - (-1 : 𝕜) ^ (⌊(n : ℝ) / 2⌋ : ℤ)) *
        Pi.single (M := fun _ : ℕ ↦ 𝕜) 1 1 n) ≠
      2 * ∑' n : ℕ, (-1 : 𝕜) ^ n * Pi.single (M := fun _ : ℕ ↦ 𝕜) 1 1 (2 * n + 1) := by
  have hrhs : (∑' n : ℕ, (-1 : 𝕜) ^ n * Pi.single (M := fun _ : ℕ ↦ 𝕜) 1 1 (2 * n + 1)) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      have hne : 2 * n + 1 ≠ 1 := by omega
      simp [Pi.single_eq_of_ne hne]
  rw [tsum_ceil_sub_floor_mul, hrhs, mul_one, mul_one]
  intro h
  have h4 : (4 : 𝕜) = 0 := by linear_combination -h
  exact (OfNat.ofNat_ne_zero 4) h4

end ParityBisection

/-! ### Bisected central-binomial power series on $(-1, 1)$ -/

/-- Radical addition identity $\sqrt{\frac{\sqrt{1 + x^2} - x}{1 + x^2}} +
\sqrt{\frac{\sqrt{1 + x^2} + x}{1 + x^2}} = \sqrt{2}\,\sqrt{\frac{1 + \sqrt{1 + x^2}}{1 + x^2}}$
for every $x \in \mathbb{R}$. -/
theorem sqrt_sub_div_add_sqrt_add_div (x : ℝ) :
    Real.sqrt ((Real.sqrt (1 + x ^ 2) - x) / (1 + x ^ 2)) +
      Real.sqrt ((Real.sqrt (1 + x ^ 2) + x) / (1 + x ^ 2)) =
      Real.sqrt 2 * Real.sqrt ((1 + Real.sqrt (1 + x ^ 2)) / (1 + x ^ 2)) := by
  set r : ℝ := Real.sqrt (1 + x ^ 2)
  have h1 : 0 < 1 + x ^ 2 := by positivity
  have hr_sq : r ^ 2 = 1 + x ^ 2 := Real.sq_sqrt h1.le
  have habs : |x| < r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  obtain ⟨hx1, hx2⟩ := abs_lt.mp habs
  have ha : 0 ≤ (r - x) / (1 + x ^ 2) := div_nonneg (by linarith) h1.le
  have hb : 0 ≤ (r + x) / (1 + x ^ 2) := div_nonneg (by linarith) h1.le
  have hprod : Real.sqrt ((r - x) / (1 + x ^ 2)) * Real.sqrt ((r + x) / (1 + x ^ 2)) =
      1 / (1 + x ^ 2) := by
    rw [← Real.sqrt_mul ha, div_mul_div_comm, show (r - x) * (r + x) = 1 by linarith [hr_sq],
      ← sq, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq h1.le]
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt ((r - x) / (1 + x ^ 2)) +
      Real.sqrt ((r + x) / (1 + x ^ 2))),
    ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * Real.sqrt ((1 + r) / (1 + x ^ 2)))]
  congr 1
  calc (Real.sqrt ((r - x) / (1 + x ^ 2)) + Real.sqrt ((r + x) / (1 + x ^ 2))) ^ 2
    _ = Real.sqrt ((r - x) / (1 + x ^ 2)) ^ 2 + Real.sqrt ((r + x) / (1 + x ^ 2)) ^ 2 +
          2 * (Real.sqrt ((r - x) / (1 + x ^ 2)) * Real.sqrt ((r + x) / (1 + x ^ 2))) := by ring
    _ = 2 * ((1 + r) / (1 + x ^ 2)) := by
          rw [Real.sq_sqrt ha, Real.sq_sqrt hb, hprod]; field_simp [h1.ne']; ring
    _ = (Real.sqrt 2 * Real.sqrt ((1 + r) / (1 + x ^ 2))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]

private lemma hasSum_choose_two_mul_div_pow {y : ℝ} (hy : |y| < 1) :
    HasSum (fun m : ℕ ↦ ((2 * m).choose m : ℝ) / 2 ^ (2 * m) * y ^ m)
      (1 / Real.sqrt (1 - y)) := by
  have hy_sub : 0 < 1 - y := by linarith [(abs_lt.mp hy).2]
  have h := Real.hasSum_centralBinomHalf_mul_pow hy
  have hrhs : (1 - y) ^ (-1 / 2 : ℝ) = 1 / Real.sqrt (1 - y) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hy_sub.le, ← Real.sqrt_eq_rpow,
      one_div]
  rw [hrhs] at h
  refine h.congr_fun fun m ↦ ?_
  rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, pow_mul]; norm_num

private lemma hasSum_alt_choose_four_mul_pow_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * ((4 * n).choose (2 * n) : ℝ) / 2 ^ (4 * n) * x ^ n)
      (1 / Real.sqrt 2 * Real.sqrt (1 + Real.sqrt (1 + x)) / Real.sqrt (1 + x)) := by
  set y : ℝ := Real.sqrt x
  have hy_sq : y ^ 2 = x := Real.sq_sqrt hx0
  have hy_abs : |y| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg x), ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hx0 hx1
  have hsum := (hasSum_ceil_centralBinom hy_abs).add (hasSum_floor_centralBinom hy_abs)
  rw [sqrt_sub_div_add_sqrt_add_div y, hy_sq] at hsum
  have hrhs : Real.sqrt 2 * Real.sqrt ((1 + Real.sqrt (1 + x)) / (1 + x)) =
      2 * (1 / Real.sqrt 2 * Real.sqrt (1 + Real.sqrt (1 + x)) / Real.sqrt (1 + x)) := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have h1x_ne : Real.sqrt (1 + x) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    rw [Real.sqrt_div (by positivity : 0 ≤ 1 + Real.sqrt (1 + x))]
    field_simp [hsq2_ne, h1x_ne]; linarith [hsq2]
  rw [hrhs] at hsum
  have hbisect := (hasSum_ceil_add_floor_mul_iff
    (fun m : ℕ ↦ ((2 * m).choose m : ℝ) / 2 ^ (2 * m) * y ^ m)
    (1 / Real.sqrt 2 * Real.sqrt (1 + Real.sqrt (1 + x)) / Real.sqrt (1 + x))).mp <|
    hsum.congr_fun fun m ↦ by ring
  refine hbisect.congr_fun fun n ↦ ?_
  rw [show 2 * (2 * n) = 4 * n by omega, pow_mul y 2 n, hy_sq]; ring

private lemma hasSum_choose_four_mul_pow_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ ((4 * n).choose (2 * n) : ℝ) / 2 ^ (4 * n) * x ^ n)
      (1 / Real.sqrt 2 * Real.sqrt (1 + Real.sqrt (1 - x)) / Real.sqrt (1 - x)) := by
  set y : ℝ := Real.sqrt x
  have hy_sq : y ^ 2 = x := Real.sq_sqrt hx0
  have hy_nn : 0 ≤ y := Real.sqrt_nonneg x
  have hy_lt : y < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx0 hx1
  have hy_abs : |y| < 1 := by rwa [abs_of_nonneg hy_nn]
  have h1 : HasSum (fun m : ℕ ↦ ((2 * m).choose m : ℝ) / 2 ^ (2 * m) * y ^ m)
      (1 / Real.sqrt (1 - y)) := hasSum_choose_two_mul_div_pow hy_abs
  have h2 : HasSum (fun m : ℕ ↦ ((2 * m).choose m : ℝ) / 2 ^ (2 * m) * (-y) ^ m)
      (1 / Real.sqrt (1 + y)) := by
    simpa only [sub_neg_eq_add] using hasSum_choose_two_mul_div_pow (y := -y) (by rwa [abs_neg])
  have hcomb := (h1.add h2).mul_left (1 / 2 : ℝ)
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b h ↦ by dsimp at h; omega
  have hser := (hinj.hasSum_iff ?_).mpr hcomb
  · have hrhs : 1 / 2 * (1 / Real.sqrt (1 - y) + 1 / Real.sqrt (1 + y)) =
        1 / Real.sqrt 2 * Real.sqrt (1 + Real.sqrt (1 - x)) / Real.sqrt (1 - x) := by
      have h1my : 0 < 1 - y := by linarith
      have h1py : 0 < 1 + y := by linarith
      have h1mx : 0 < 1 - x := by linarith
      have hprod : Real.sqrt (1 - y) * Real.sqrt (1 + y) = Real.sqrt (1 - x) := by
        rw [← Real.sqrt_mul h1my.le, show (1 - y) * (1 + y) = 1 - y ^ 2 by ring, hy_sq]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / 2 * (1 / Real.sqrt (1 - y) +
          1 / Real.sqrt (1 + y))),
        ← Real.sqrt_sq (by positivity : 0 ≤ 1 / Real.sqrt 2 *
          Real.sqrt (1 + Real.sqrt (1 - x)) / Real.sqrt (1 - x))]
      congr 1
      have hs1_ne : Real.sqrt (1 - y) ≠ 0 := (Real.sqrt_pos.mpr h1my).ne'
      have hs2_ne : Real.sqrt (1 + y) ≠ 0 := (Real.sqrt_pos.mpr h1py).ne'
      have hsx_ne : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr h1mx).ne'
      have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      calc (1 / 2 * (1 / Real.sqrt (1 - y) + 1 / Real.sqrt (1 + y))) ^ 2
        _ = 1 / 4 * (1 / Real.sqrt (1 - y) ^ 2 + 1 / Real.sqrt (1 + y) ^ 2 +
              2 / (Real.sqrt (1 - y) * Real.sqrt (1 + y))) := by
              field_simp [hs1_ne, hs2_ne]; ring
        _ = (1 + Real.sqrt (1 - x)) / (2 * (1 - x)) := by
              rw [Real.sq_sqrt h1my.le, Real.sq_sqrt h1py.le, hprod]
              have hsum_inv : 1 / (1 - y) + 1 / (1 + y) = 2 / (1 - x) := by
                rw [div_add_div _ _ h1my.ne' h1py.ne',
                  show (1 - y) * (1 + y) = 1 - x by rw [← hy_sq]; ring]; ring
              have hsx_sq : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt h1mx.le
              rw [hsum_inv]
              field_simp [hsx_ne, h1mx.ne']
              linear_combination -4 * hsx_sq
        _ = (1 / Real.sqrt 2 * Real.sqrt (1 + Real.sqrt (1 - x)) / Real.sqrt (1 - x)) ^ 2 := by
              rw [div_pow, mul_pow, div_pow, Real.sq_sqrt zero_le_two,
                Real.sq_sqrt (by positivity), Real.sq_sqrt h1mx.le]
              field_simp [h1mx.ne']
    rw [hrhs] at hser
    refine hser.congr_fun fun n ↦ ?_
    dsimp [Function.comp_def]
    rw [Even.neg_pow ⟨n, by ring⟩ y, show 2 * (2 * n) = 4 * n by omega, pow_mul y 2 n, hy_sq]; ring
  · intro m hm
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact False.elim (hm ⟨k, rfl⟩)
    · rw [Odd.neg_pow ⟨k, rfl⟩ y]; ring

/-- Generating series $\sum_{n=0}^\infty \frac{\binom{4n}{2n}}{2^{4n}} x^n =
\frac{1}{\sqrt{2}} \frac{\sqrt{1 + \sqrt{1 - x}}}{\sqrt{1 - x}}$ for $|x| < 1$ in `HasSum` form. -/
theorem hasSum_choose_four_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ ((4 * n).choose (2 * n) : ℝ) / 2 ^ (4 * n) * x ^ n)
      (1 / Real.sqrt 2 * Real.sqrt (1 + Real.sqrt (1 - x)) / Real.sqrt (1 - x)) := by
  rcases le_or_gt 0 x with hx0 | hx0
  · exact hasSum_choose_four_mul_pow_of_nonneg hx0 (abs_lt.mp hx).2
  · have hnx0 : 0 ≤ -x := by linarith
    have hnx1 : -x < 1 := by linarith [(abs_lt.mp hx).1]
    have h := hasSum_alt_choose_four_mul_pow_of_nonneg hnx0 hnx1
    rw [show 1 + -x = 1 - x by ring] at h
    refine h.congr_fun fun n ↦ ?_
    rw [neg_eq_neg_one_mul x, mul_pow,
      show (-1 : ℝ) ^ n * ((4 * n).choose (2 * n) : ℝ) / 2 ^ (4 * n) * ((-1 : ℝ) ^ n * x ^ n) =
        ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (((4 * n).choose (2 * n) : ℝ) / 2 ^ (4 * n) * x ^ n) by
        ring,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- `tsum` form of `hasSum_choose_four_mul_pow` on $(-1, 1)$. -/
theorem tsum_choose_four_mul_pow {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, ((4 * n).choose (2 * n) : ℝ) / 2 ^ (4 * n) * x ^ n) =
      1 / Real.sqrt 2 * Real.sqrt (1 + Real.sqrt (1 - x)) / Real.sqrt (1 - x) :=
  (hasSum_choose_four_mul_pow hx).tsum_eq

/-- Alternating generating series $\sum_{n=0}^\infty \frac{(-1)^n \binom{4n}{2n}}{2^{4n}} x^n =
\frac{1}{\sqrt{2}} \frac{\sqrt{1 + \sqrt{1 + x}}}{\sqrt{1 + x}}$ for $|x| < 1$ in `HasSum` form. -/
theorem hasSum_alt_choose_four_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * ((4 * n).choose (2 * n) : ℝ) / 2 ^ (4 * n) * x ^ n)
      (1 / Real.sqrt 2 * Real.sqrt (1 + Real.sqrt (1 + x)) / Real.sqrt (1 + x)) := by
  have h := hasSum_choose_four_mul_pow (x := -x) (by rwa [abs_neg])
  rw [sub_neg_eq_add] at h
  exact h.congr_fun fun n ↦ by rw [neg_eq_neg_one_mul x, mul_pow]; ring

/-- `tsum` form of `hasSum_alt_choose_four_mul_pow` on $(-1, 1)$. -/
theorem tsum_alt_choose_four_mul_pow {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (-1 : ℝ) ^ n * ((4 * n).choose (2 * n) : ℝ) / 2 ^ (4 * n) * x ^ n) =
      1 / Real.sqrt 2 * Real.sqrt (1 + Real.sqrt (1 + x)) / Real.sqrt (1 + x) :=
  (hasSum_alt_choose_four_mul_pow hx).tsum_eq

/-- Quadratic substitution $\sum_{n=0}^\infty \frac{\binom{4n}{2n}}{2^{4n}} (1 - x^2)^n =
\frac{\sqrt{1 + x}}{\sqrt{2}\,x}$ for $0 < x < 1$ in `HasSum` form. -/
theorem hasSum_choose_four_mul_one_sub_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ ((4 * n).choose (2 * n) : ℝ) / 2 ^ (4 * n) * (1 - x ^ 2) ^ n)
      (Real.sqrt (1 + x) / (Real.sqrt 2 * x)) := by
  have h_abs : |1 - x ^ 2| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have h := hasSum_choose_four_mul_pow h_abs
  rwa [show 1 - (1 - x ^ 2) = x ^ 2 by ring, Real.sqrt_sq hx0.le,
    show 1 / Real.sqrt 2 * Real.sqrt (1 + x) / x = Real.sqrt (1 + x) / (Real.sqrt 2 * x) by
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', hx0.ne']] at h

/-- `tsum` form of `hasSum_choose_four_mul_one_sub_sq` on $(0, 1)$. -/
theorem tsum_choose_four_mul_one_sub_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (∑' n : ℕ, ((4 * n).choose (2 * n) : ℝ) / 2 ^ (4 * n) * (1 - x ^ 2) ^ n) =
      Real.sqrt (1 + x) / (Real.sqrt 2 * x) :=
  (hasSum_choose_four_mul_one_sub_sq hx0 hx1).tsum_eq

/-- Alternating shifted central-binomial series
$\sum_{n=0}^\infty \frac{(-1)^{n+1} \binom{4n+2}{2n+1}}{2^{4n+2}} x^{n+1}
= -\sqrt{\frac{x}{2}} \frac{\sqrt{-1 + \sqrt{1 + x}}}{\sqrt{1 + x}}$ on $0 \le x < 1$. -/
theorem hasSum_alt_choose_four_mul_add_two_pow_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (n + 1) * ((4 * n + 2).choose (2 * n + 1) : ℝ) / 2 ^ (4 * n + 2) * x ^ (n + 1))
      (-Real.sqrt (x / 2) * Real.sqrt (-1 + Real.sqrt (1 + x)) / Real.sqrt (1 + x)) := by
  set y : ℝ := Real.sqrt x
  have hy_nn : 0 ≤ y := Real.sqrt_nonneg x
  have hy_sq : y ^ 2 = x := Real.sq_sqrt hx0
  have hy_abs : |y| < 1 := by
    rw [abs_of_nonneg hy_nn, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx0 hx1
  have hdiff := (hasSum_ceil_centralBinom hy_abs).sub (hasSum_floor_centralBinom hy_abs)
  set r : ℝ := Real.sqrt (1 + x)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_ge : 1 ≤ r := Real.one_le_sqrt.mpr (by linarith)
  have hr_sq : r ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have hsub_rad : Real.sqrt ((r - y) / (1 + x)) - Real.sqrt ((r + y) / (1 + x)) =
      -Real.sqrt 2 * Real.sqrt ((-1 + r) / (1 + x)) := by
    have h1x : 0 < 1 + x := by linarith
    have hy_lt_r : y < r := by
      dsimp [y, r]; exact Real.sqrt_lt_sqrt hx0 (by linarith)
    have ha : 0 ≤ (r - y) / (1 + x) := div_nonneg (by linarith) h1x.le
    have hb : 0 ≤ (r + y) / (1 + x) := div_nonneg (by linarith) h1x.le
    have hle : Real.sqrt ((r - y) / (1 + x)) ≤ Real.sqrt ((r + y) / (1 + x)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) h1x.le)
    have hprod : Real.sqrt ((r + y) / (1 + x)) * Real.sqrt ((r - y) / (1 + x)) = 1 / (1 + x) := by
      rw [← Real.sqrt_mul hb, div_mul_div_comm,
        show (r + y) * (r - y) = 1 by linarith [hr_sq, hy_sq], ← sq, Real.sqrt_div zero_le_one,
        Real.sqrt_one, Real.sqrt_sq h1x.le]
    have hpos_eq : Real.sqrt ((r + y) / (1 + x)) - Real.sqrt ((r - y) / (1 + x)) =
        Real.sqrt 2 * Real.sqrt ((-1 + r) / (1 + x)) := by
      rw [← Real.sqrt_sq (sub_nonneg.mpr hle),
        ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg _))]
      congr 1
      calc (Real.sqrt ((r + y) / (1 + x)) - Real.sqrt ((r - y) / (1 + x))) ^ 2
        _ = Real.sqrt ((r + y) / (1 + x)) ^ 2 + Real.sqrt ((r - y) / (1 + x)) ^ 2 -
              2 * (Real.sqrt ((r + y) / (1 + x)) * Real.sqrt ((r - y) / (1 + x))) := by ring
        _ = 2 * ((-1 + r) / (1 + x)) := by
              rw [Real.sq_sqrt hb, Real.sq_sqrt ha, hprod]; field_simp [h1x.ne']; ring
        _ = (Real.sqrt 2 * Real.sqrt ((-1 + r) / (1 + x))) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (div_nonneg (by linarith) h1x.le)]
    linarith
  rw [hy_sq, show Real.sqrt (1 + x) = r from rfl, hsub_rad] at hdiff
  have hbisect := (hasSum_ceil_sub_floor_mul_iff
    (fun m : ℕ ↦ ((2 * m).choose m : ℝ) / 2 ^ (2 * m) * y ^ m)
    (Real.sqrt 2 / 2 * Real.sqrt ((-1 + r) / (1 + x)))).mp <| by
    rw [show -2 * (Real.sqrt 2 / 2 * Real.sqrt ((-1 + r) / (1 + x))) =
      -Real.sqrt 2 * Real.sqrt ((-1 + r) / (1 + x)) by ring]
    exact hdiff.congr_fun fun m ↦ by ring
  have hmul := hbisect.mul_left (-y)
  have hrhs : -y * (Real.sqrt 2 / 2 * Real.sqrt ((-1 + r) / (1 + x))) =
      -Real.sqrt (x / 2) * Real.sqrt (-1 + r) / r := by
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hy_div : y * (Real.sqrt 2 / 2) = Real.sqrt (x / 2) := by
      rw [Real.sqrt_div hx0 2]; dsimp [y]
      field_simp [hsq2_pos.ne']; rw [hsq2_sq]
    rw [Real.sqrt_div (by linarith : 0 ≤ -1 + r), show Real.sqrt (1 + x) = r from rfl]
    calc -y * (Real.sqrt 2 / 2 * (Real.sqrt (-1 + r) / r))
      _ = -(y * (Real.sqrt 2 / 2)) * Real.sqrt (-1 + r) / r := by ring
      _ = -Real.sqrt (x / 2) * Real.sqrt (-1 + r) / r := by rw [hy_div]
  rw [hrhs] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  symm
  rw [show 2 * (2 * n + 1) = 4 * n + 2 by omega, pow_succ (-1 : ℝ) n, ← hy_sq,
    ← pow_mul y 2 (n + 1), show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ y (2 * n + 1)]
  ring

/-- `tsum` form of `hasSum_alt_choose_four_mul_add_two_pow_of_nonneg` on $[0, 1)$. -/
theorem tsum_alt_choose_four_mul_add_two_pow_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (∑' n : ℕ,
        (-1 : ℝ) ^ (n + 1) * ((4 * n + 2).choose (2 * n + 1) : ℝ) / 2 ^ (4 * n + 2) * x ^ (n + 1)) =
      -Real.sqrt (x / 2) * Real.sqrt (-1 + Real.sqrt (1 + x)) / Real.sqrt (1 + x) :=
  (hasSum_alt_choose_four_mul_add_two_pow_of_nonneg hx0 hx1).tsum_eq

/-- Non-alternating shifted central-binomial series
$\sum_{n=0}^\infty \frac{\binom{4n+2}{2n+1}}{2^{4n+2}} x^{n+1}
= \sqrt{\frac{x}{2}} \frac{\sqrt{1 - \sqrt{1 - x}}}{\sqrt{1 - x}}$ on $0 \le x < 1$. -/
theorem hasSum_choose_four_mul_add_two_pow_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ ((4 * n + 2).choose (2 * n + 1) : ℝ) / 2 ^ (4 * n + 2) * x ^ (n + 1))
      (Real.sqrt (x / 2) * Real.sqrt (1 - Real.sqrt (1 - x)) / Real.sqrt (1 - x)) := by
  set y : ℝ := Real.sqrt x
  have hy_nn : 0 ≤ y := Real.sqrt_nonneg x
  have hy_sq : y ^ 2 = x := Real.sq_sqrt hx0
  have hy_lt : y < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx0 hx1
  have hy_abs : |y| < 1 := by rwa [abs_of_nonneg hy_nn]
  have h1 := hasSum_choose_two_mul_div_pow hy_abs
  have h2 : HasSum (fun m : ℕ ↦ ((2 * m).choose m : ℝ) / 2 ^ (2 * m) * (-y) ^ m)
      (1 / Real.sqrt (1 + y)) := by
    simpa only [sub_neg_eq_add] using hasSum_choose_two_mul_div_pow (y := -y) (by rwa [abs_neg])
  have hcomb := (h1.sub h2).mul_left (1 / 2 : ℝ)
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := fun a b h ↦ by dsimp at h; omega
  have hser := ((hinj.hasSum_iff ?_).mpr hcomb).mul_left y
  · have hrhs : y * (1 / 2 * (1 / Real.sqrt (1 - y) - 1 / Real.sqrt (1 + y))) =
        Real.sqrt (x / 2) * Real.sqrt (1 - Real.sqrt (1 - x)) / Real.sqrt (1 - x) := by
      have h1my : 0 < 1 - y := by linarith
      have h1py : 0 < 1 + y := by linarith
      have h1mx : 0 < 1 - x := by linarith
      have h1mx_le : Real.sqrt (1 - x) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      have hsub_nn : 0 ≤ 1 / Real.sqrt (1 - y) - 1 / Real.sqrt (1 + y) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1my)
          (Real.sqrt_le_sqrt (by linarith)))
      have hprod : Real.sqrt (1 - y) * Real.sqrt (1 + y) = Real.sqrt (1 - x) := by
        rw [← Real.sqrt_mul h1my.le, show (1 - y) * (1 + y) = 1 - y ^ 2 by ring, hy_sq]
      rw [← Real.sqrt_sq (mul_nonneg hy_nn (mul_nonneg (by positivity) hsub_nn)),
        ← Real.sqrt_sq (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _))]
      congr 1
      have hs1_ne : Real.sqrt (1 - y) ≠ 0 := (Real.sqrt_pos.mpr h1my).ne'
      have hs2_ne : Real.sqrt (1 + y) ≠ 0 := (Real.sqrt_pos.mpr h1py).ne'
      have hsx_ne : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr h1mx).ne'
      calc (y * (1 / 2 * (1 / Real.sqrt (1 - y) - 1 / Real.sqrt (1 + y)))) ^ 2
        _ = x / 4 * (1 / Real.sqrt (1 - y) ^ 2 + 1 / Real.sqrt (1 + y) ^ 2 -
              2 / (Real.sqrt (1 - y) * Real.sqrt (1 + y))) := by
              rw [mul_pow, hy_sq]; field_simp [hs1_ne, hs2_ne]; ring
        _ = (x / 2) * (1 - Real.sqrt (1 - x)) / (1 - x) := by
              rw [Real.sq_sqrt h1my.le, Real.sq_sqrt h1py.le, hprod]
              have hsum_inv : 1 / (1 - y) + 1 / (1 + y) = 2 / (1 - x) := by
                rw [div_add_div _ _ h1my.ne' h1py.ne',
                  show (1 - y) * (1 + y) = 1 - x by rw [← hy_sq]; ring]; ring
              have hsx_sq : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt h1mx.le
              rw [hsum_inv]
              field_simp [hsx_ne, h1mx.ne']
              linear_combination 4 * x * hsx_sq
        _ = (Real.sqrt (x / 2) * Real.sqrt (1 - Real.sqrt (1 - x)) / Real.sqrt (1 - x)) ^ 2 := by
              rw [div_pow, mul_pow, Real.sq_sqrt (div_nonneg hx0 zero_le_two),
                Real.sq_sqrt (sub_nonneg.mpr h1mx_le), Real.sq_sqrt h1mx.le]
    rw [hrhs] at hser
    refine hser.congr_fun fun n ↦ ?_
    symm
    dsimp [Function.comp_def]
    rw [Odd.neg_pow ⟨n, rfl⟩ y, show 2 * (2 * n + 1) = 4 * n + 2 by omega, ← hy_sq,
      ← pow_mul y 2 (n + 1), show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ y (2 * n + 1)]
    ring
  · intro m hm
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [Even.neg_pow ⟨k, by ring⟩ y]; ring
    · exact False.elim (hm ⟨k, rfl⟩)

/-- `tsum` form of `hasSum_choose_four_mul_add_two_pow_of_nonneg` on $[0, 1)$. -/
theorem tsum_choose_four_mul_add_two_pow_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (∑' n : ℕ, ((4 * n + 2).choose (2 * n + 1) : ℝ) / 2 ^ (4 * n + 2) * x ^ (n + 1)) =
      Real.sqrt (x / 2) * Real.sqrt (1 - Real.sqrt (1 - x)) / Real.sqrt (1 - x) :=
  (hasSum_choose_four_mul_add_two_pow_of_nonneg hx0 hx1).tsum_eq

/-- Unified real closed form on all $|x| < 1$:
$\sum_{n=0}^\infty \frac{(-1)^{n+1} \binom{4n+2}{2n+1}}{2^{4n+2}} x^{n+1}
= -\mathrm{sign}(x)\,\sqrt{\frac{|x|}{2}}\,\frac{\sqrt{|-1 + \sqrt{1 + x}|}}{\sqrt{1 + x}}$. -/
theorem hasSum_alt_choose_four_mul_add_two_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (n + 1) * ((4 * n + 2).choose (2 * n + 1) : ℝ) / 2 ^ (4 * n + 2) * x ^ (n + 1))
      (-Real.sign x * Real.sqrt (|x| / 2) * Real.sqrt |-1 + Real.sqrt (1 + x)| /
        Real.sqrt (1 + x)) := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hnx0 : 0 ≤ -x := by linarith
    have hnx1 : -x < 1 := by linarith [(abs_lt.mp hx).1]
    have h := hasSum_choose_four_mul_add_two_pow_of_nonneg hnx0 hnx1
    rw [sub_neg_eq_add] at h
    have hrad_lt : Real.sqrt (1 + x) < 1 :=
      (Real.sqrt_lt' zero_lt_one).mpr (by linarith [(abs_lt.mp hx).1])
    rw [Real.sign_of_neg hx_neg, abs_of_neg hx_neg,
      abs_of_neg (by linarith : -1 + Real.sqrt (1 + x) < 0),
      show -(-1 + Real.sqrt (1 + x)) = 1 - Real.sqrt (1 + x) by ring,
      show -(-1 : ℝ) * Real.sqrt (-x / 2) * Real.sqrt (1 - Real.sqrt (1 + x)) /
          Real.sqrt (1 + x) =
        Real.sqrt (-x / 2) * Real.sqrt (1 - Real.sqrt (1 + x)) / Real.sqrt (1 + x) by ring]
    refine h.congr_fun fun n ↦ ?_
    rw [neg_eq_neg_one_mul x, mul_pow]; ring
  · simp [hasSum_zero]
  · have hrad_gt : 1 < Real.sqrt (1 + x) :=
      (Real.lt_sqrt zero_le_one).mpr (by linarith)
    rw [Real.sign_of_pos hx_pos, abs_of_pos hx_pos,
      abs_of_pos (by linarith : 0 < -1 + Real.sqrt (1 + x)), show -(1 : ℝ) * Real.sqrt (x / 2) =
        -Real.sqrt (x / 2) by ring]
    exact hasSum_alt_choose_four_mul_add_two_pow_of_nonneg hx_pos.le (abs_lt.mp hx).2

/-- `tsum` form of `hasSum_alt_choose_four_mul_add_two_pow` on $(-1, 1)$. -/
theorem tsum_alt_choose_four_mul_add_two_pow {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ,
        (-1 : ℝ) ^ (n + 1) * ((4 * n + 2).choose (2 * n + 1) : ℝ) / 2 ^ (4 * n + 2) * x ^ (n + 1)) =
      -Real.sign x * Real.sqrt (|x| / 2) * Real.sqrt |-1 + Real.sqrt (1 + x)| /
        Real.sqrt (1 + x) :=
  (hasSum_alt_choose_four_mul_add_two_pow hx).tsum_eq

/-- Unified real closed form on all $|x| < 1$:
$\sum_{n=0}^\infty \frac{\binom{4n+2}{2n+1}}{2^{4n+2}} x^{n+1}
= \mathrm{sign}(x)\,\sqrt{\frac{|x|}{2}}\,\frac{\sqrt{|1 - \sqrt{1 - x}|}}{\sqrt{1 - x}}$. -/
theorem hasSum_choose_four_mul_add_two_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ ((4 * n + 2).choose (2 * n + 1) : ℝ) / 2 ^ (4 * n + 2) * x ^ (n + 1))
      (Real.sign x * Real.sqrt (|x| / 2) * Real.sqrt |1 - Real.sqrt (1 - x)| /
        Real.sqrt (1 - x)) := by
  have h := hasSum_alt_choose_four_mul_add_two_pow (x := -x) (by rwa [abs_neg])
  rw [Real.sign_neg, neg_neg, abs_neg, show 1 + -x = 1 - x by ring,
    show |-1 + Real.sqrt (1 - x)| = |1 - Real.sqrt (1 - x)| by
      rw [← abs_neg]; congr 1; ring] at h
  refine h.congr_fun fun n ↦ ?_
  rw [neg_eq_neg_one_mul x, mul_pow,
    show (-1 : ℝ) ^ (n + 1) * ((4 * n + 2).choose (2 * n + 1) : ℝ) / 2 ^ (4 * n + 2) *
        ((-1 : ℝ) ^ (n + 1) * x ^ (n + 1)) =
      ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1)) *
        (((4 * n + 2).choose (2 * n + 1) : ℝ) / 2 ^ (4 * n + 2) * x ^ (n + 1)) by ring,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- `tsum` form of `hasSum_choose_four_mul_add_two_pow` on $(-1, 1)$. -/
theorem tsum_choose_four_mul_add_two_pow {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, ((4 * n + 2).choose (2 * n + 1) : ℝ) / 2 ^ (4 * n + 2) * x ^ (n + 1)) =
      Real.sign x * Real.sqrt (|x| / 2) * Real.sqrt |1 - Real.sqrt (1 - x)| /
        Real.sqrt (1 - x) :=
  (hasSum_choose_four_mul_add_two_pow hx).tsum_eq

/-- At $x = -1/2$, the alternating shifted central-binomial series has strictly positive sum. -/
theorem tsum_alt_choose_four_mul_add_two_neg_half_pos :
    0 < ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * ((4 * n + 2).choose (2 * n + 1) : ℝ) / 2 ^ (4 * n + 2) *
        (-1 / 2 : ℝ) ^ (n + 1) := by
  rw [tsum_alt_choose_four_mul_add_two_pow (by norm_num : |(-1 / 2 : ℝ)| < 1),
    Real.sign_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]
  have hlt : Real.sqrt (1 + (-1 / 2 : ℝ)) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos_abs : 0 < |-1 + Real.sqrt (1 + (-1 / 2 : ℝ))| := abs_pos.mpr (by linarith)
  have hpos_sq : 0 < Real.sqrt |-1 + Real.sqrt (1 + (-1 / 2 : ℝ))| := Real.sqrt_pos.mpr hpos_abs
  have hpos_x : 0 < Real.sqrt (|(-1 / 2 : ℝ)| / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hpos_den : 0 < Real.sqrt (1 + (-1 / 2 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
  rw [show -(-1 : ℝ) * Real.sqrt (|(-1 / 2 : ℝ)| / 2) = Real.sqrt (|(-1 / 2 : ℝ)| / 2) by ring]
  positivity

/-- At $x = -1/2$, the non-alternating shifted central-binomial series has strictly negative sum. -/
theorem tsum_choose_four_mul_add_two_neg_half_neg :
    (∑' n : ℕ, ((4 * n + 2).choose (2 * n + 1) : ℝ) / 2 ^ (4 * n + 2) * (-1 / 2 : ℝ) ^ (n + 1)) <
      0 := by
  rw [tsum_choose_four_mul_add_two_pow (by norm_num : |(-1 / 2 : ℝ)| < 1),
    Real.sign_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]
  have hgt : 1 < Real.sqrt (1 - (-1 / 2 : ℝ)) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hpos_sq : 0 < Real.sqrt |1 - Real.sqrt (1 - (-1 / 2 : ℝ))| :=
    Real.sqrt_pos.mpr (abs_pos.mpr (by linarith))
  have hpos_x : 0 < Real.sqrt (|(-1 / 2 : ℝ)| / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hpos_den : 0 < Real.sqrt (1 - (-1 / 2 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
  have hprod : 0 < Real.sqrt (|(-1 / 2 : ℝ)| / 2) * Real.sqrt |1 - Real.sqrt (1 - (-1 / 2 : ℝ))| /
      Real.sqrt (1 - (-1 / 2 : ℝ)) := by positivity
  linarith [show (-1 : ℝ) * Real.sqrt (|(-1 / 2 : ℝ)| / 2) *
      Real.sqrt |1 - Real.sqrt (1 - (-1 / 2 : ℝ))| / Real.sqrt (1 - (-1 / 2 : ℝ)) =
    -(Real.sqrt (|(-1 / 2 : ℝ)| / 2) * Real.sqrt |1 - Real.sqrt (1 - (-1 / 2 : ℝ))| /
      Real.sqrt (1 - (-1 / 2 : ℝ))) by ring]

private lemma ofReal_cpow_one_half_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt x : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]; push_cast; rfl

private lemma ofReal_cpow_one_half_of_neg {x : ℝ} (hx : x < 0) :
    (x : ℂ) ^ ((1 : ℂ) / 2) = Complex.I * (Real.sqrt (-x) : ℂ) := by
  set y : ℝ := -x; have hy : 0 < y := neg_pos.mpr hx
  have hx_eq : (x : ℂ) = Complex.exp ((Real.log y : ℂ) + (Real.pi : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hy, Complex.exp_pi_mul_I]
    dsimp [y]; push_cast; ring
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne), hx_eq,
    Complex.log_exp (by simp [Real.pi_pos]) (by simp),
    show ((Real.log y : ℂ) + (Real.pi : ℂ) * Complex.I) * ((1 : ℂ) / 2) =
      ((Real.log (Real.sqrt y) : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      rw [Real.log_sqrt hy.le]; push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (Real.sqrt_pos.mpr hy),
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring

private lemma mul_I_mul_I (a b : ℂ) : (Complex.I * a) * (Complex.I * b) = -(a * b) := by
  calc (Complex.I * a) * (Complex.I * b) = Complex.I ^ 2 * (a * b) := by ring
    _ = -(a * b) := by rw [Complex.I_sq]; ring

/-- Unified principal-branch complex form on all $|x| < 1$:
$\sum_{n=0}^\infty (-1)^{n+1} \frac{\binom{4n+2}{2n+1}}{2^{4n+2}} x^{n+1}
= -\sqrt{\frac{x}{2}}\,\frac{\sqrt{-1 + \sqrt{1 + x}}}{\sqrt{1 + x}}$. -/
theorem hasSum_ofReal_alt_choose_four_mul_add_two_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (((-1 : ℝ) ^ (n + 1) * ((4 * n + 2).choose (2 * n + 1) : ℝ) /
        2 ^ (4 * n + 2) * x ^ (n + 1) : ℝ) : ℂ))
      (-(((x : ℂ) / 2) ^ ((1 : ℂ) / 2)) *
        ((-1 + (1 + (x : ℂ)) ^ ((1 : ℂ) / 2)) ^ ((1 : ℂ) / 2)) /
        ((1 + (x : ℂ)) ^ ((1 : ℂ) / 2))) := by
  have hreal := Complex.hasSum_ofReal.mpr (hasSum_alt_choose_four_mul_add_two_pow hx)
  suffices h : (((-Real.sign x * Real.sqrt (|x| / 2) * Real.sqrt |-1 + Real.sqrt (1 + x)| /
      Real.sqrt (1 + x)) : ℝ) : ℂ) =
      -(((x : ℂ) / 2) ^ ((1 : ℂ) / 2)) *
        ((-1 + (1 + (x : ℂ)) ^ ((1 : ℂ) / 2)) ^ ((1 : ℂ) / 2)) /
        ((1 + (x : ℂ)) ^ ((1 : ℂ) / 2)) by rwa [← h]
  have h1x : 0 ≤ 1 + x := by linarith [(abs_lt.mp hx).1]
  rw [show (1 + (x : ℂ)) = ((1 + x : ℝ) : ℂ) by push_cast; rfl,
    ofReal_cpow_one_half_of_nonneg h1x,
    show (-1 + (Real.sqrt (1 + x) : ℂ)) = ((-1 + Real.sqrt (1 + x) : ℝ) : ℂ) by push_cast; rfl,
    show ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) by push_cast; rfl]
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hrad : Real.sqrt (1 + x) < 1 :=
      (Real.sqrt_lt' zero_lt_one).mpr (by linarith [(abs_lt.mp hx).1])
    have hr_neg : -1 + Real.sqrt (1 + x) < 0 := by linarith
    rw [Real.sign_of_neg hx_neg, abs_of_neg hx_neg, abs_of_neg hr_neg,
      ofReal_cpow_one_half_of_neg (by linarith : x / 2 < 0),
      ofReal_cpow_one_half_of_neg hr_neg, show -(x / 2) = -x / 2 by ring]; push_cast
    rw [show -(Complex.I * (Real.sqrt (-x / 2) : ℂ)) *
          (Complex.I * (Real.sqrt (-(-1 + Real.sqrt (1 + x))) : ℂ)) =
        -((Complex.I * (Real.sqrt (-x / 2) : ℂ)) *
          (Complex.I * (Real.sqrt (-(-1 + Real.sqrt (1 + x))) : ℂ))) by ring,
      mul_I_mul_I]; ring
  · simp
  · have hrad : 1 < Real.sqrt (1 + x) := (Real.lt_sqrt zero_le_one).mpr (by linarith)
    have hr_nn : 0 ≤ -1 + Real.sqrt (1 + x) := by linarith
    rw [Real.sign_of_pos hx_pos, abs_of_pos hx_pos, abs_of_nonneg hr_nn,
      ofReal_cpow_one_half_of_nonneg (by positivity : 0 ≤ x / 2),
      ofReal_cpow_one_half_of_nonneg hr_nn]; push_cast; ring

/-- `tsum` form of `hasSum_ofReal_alt_choose_four_mul_add_two_pow` on $(-1, 1)$. -/
theorem tsum_ofReal_alt_choose_four_mul_add_two_pow {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (((-1 : ℝ) ^ (n + 1) * ((4 * n + 2).choose (2 * n + 1) : ℝ) /
        2 ^ (4 * n + 2) * x ^ (n + 1) : ℝ) : ℂ)) =
      -(((x : ℂ) / 2) ^ ((1 : ℂ) / 2)) *
        ((-1 + (1 + (x : ℂ)) ^ ((1 : ℂ) / 2)) ^ ((1 : ℂ) / 2)) /
        ((1 + (x : ℂ)) ^ ((1 : ℂ) / 2)) :=
  (hasSum_ofReal_alt_choose_four_mul_add_two_pow hx).tsum_eq

/-- Unified principal-branch complex form on all $|x| < 1$:
$\sum_{n=0}^\infty \frac{\binom{4n+2}{2n+1}}{2^{4n+2}} x^{n+1}
= \sqrt{\frac{x}{2}}\,\frac{\sqrt{1 - \sqrt{1 - x}}}{\sqrt{1 - x}}$. -/
theorem hasSum_ofReal_choose_four_mul_add_two_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ ((((4 * n + 2).choose (2 * n + 1) : ℝ) /
        2 ^ (4 * n + 2) * x ^ (n + 1) : ℝ) : ℂ))
      ((((x : ℂ) / 2) ^ ((1 : ℂ) / 2)) *
        ((1 - (1 - (x : ℂ)) ^ ((1 : ℂ) / 2)) ^ ((1 : ℂ) / 2)) /
        ((1 - (x : ℂ)) ^ ((1 : ℂ) / 2))) := by
  have hreal := Complex.hasSum_ofReal.mpr (hasSum_choose_four_mul_add_two_pow hx)
  suffices h : (((Real.sign x * Real.sqrt (|x| / 2) * Real.sqrt |1 - Real.sqrt (1 - x)| /
      Real.sqrt (1 - x)) : ℝ) : ℂ) =
      (((x : ℂ) / 2) ^ ((1 : ℂ) / 2)) *
        ((1 - (1 - (x : ℂ)) ^ ((1 : ℂ) / 2)) ^ ((1 : ℂ) / 2)) /
        ((1 - (x : ℂ)) ^ ((1 : ℂ) / 2)) by rwa [← h]
  have h1x : 0 ≤ 1 - x := by linarith [(abs_lt.mp hx).2]
  rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
    ofReal_cpow_one_half_of_nonneg h1x,
    show (1 - (Real.sqrt (1 - x) : ℂ)) = ((1 - Real.sqrt (1 - x) : ℝ) : ℂ) by push_cast; rfl,
    show ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) by push_cast; rfl]
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hrad : 1 < Real.sqrt (1 - x) := (Real.lt_sqrt zero_le_one).mpr (by linarith)
    have hr_neg : 1 - Real.sqrt (1 - x) < 0 := by linarith
    rw [Real.sign_of_neg hx_neg, abs_of_neg hx_neg, abs_of_neg hr_neg,
      ofReal_cpow_one_half_of_neg (by linarith : x / 2 < 0),
      ofReal_cpow_one_half_of_neg hr_neg, show -(x / 2) = -x / 2 by ring]; push_cast
    rw [mul_I_mul_I]; ring
  · simp
  · have hrad : Real.sqrt (1 - x) < 1 :=
      (Real.sqrt_lt' zero_lt_one).mpr (by linarith [(abs_lt.mp hx).2])
    have hr_nn : 0 ≤ 1 - Real.sqrt (1 - x) := by linarith
    rw [Real.sign_of_pos hx_pos, abs_of_pos hx_pos, abs_of_nonneg hr_nn,
      ofReal_cpow_one_half_of_nonneg (by positivity : 0 ≤ x / 2),
      ofReal_cpow_one_half_of_nonneg hr_nn]; push_cast; ring

/-- `tsum` form of `hasSum_ofReal_choose_four_mul_add_two_pow` on $(-1, 1)$. -/
theorem tsum_ofReal_choose_four_mul_add_two_pow {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, ((((4 * n + 2).choose (2 * n + 1) : ℝ) /
        2 ^ (4 * n + 2) * x ^ (n + 1) : ℝ) : ℂ)) =
      (((x : ℂ) / 2) ^ ((1 : ℂ) / 2)) *
        ((1 - (1 - (x : ℂ)) ^ ((1 : ℂ) / 2)) ^ ((1 : ℂ) / 2)) /
        ((1 - (x : ℂ)) ^ ((1 : ℂ) / 2)) :=
  (hasSum_ofReal_choose_four_mul_add_two_pow hx).tsum_eq

/-! ### Even-indexed Lucas and Fibonacci central-binomial series -/

private lemma goldenConj_even_zpow {r : ℤ} (hr : Even r) :
    Real.goldenConj ^ r = Real.goldenRatio ^ (-r) := by
  obtain ⟨k, hk⟩ := hr
  have hr2 : r = 2 * k := by omega
  have hpsi_sq : Real.goldenConj ^ 2 = (Real.goldenRatio ^ 2)⁻¹ := by
    have hinv : Real.goldenConj = -Real.goldenRatio⁻¹ := by
      linarith [Real.inv_goldenRatio]
    rw [hinv, neg_sq, inv_pow]
  rw [hr2, zpow_mul, zpow_two, ← sq, hpsi_sq, inv_zpow, ← zpow_neg, sq, ← zpow_two, ← zpow_mul,
    show -(2 * k) = 2 * -k by omega]

private lemma two_le_intLucas_of_even {r : ℤ} (hr : Even r) : 2 ≤ (Int.lucas r : ℝ) := by
  obtain ⟨k, hk⟩ := id hr
  have hr2 : r = 2 * k := by omega
  have hphi_pos : 0 < Real.goldenRatio ^ k := zpow_pos Real.goldenRatio_pos k
  have hsq : 0 ≤ (Real.goldenRatio ^ k - (Real.goldenRatio ^ k)⁻¹) ^ 2 := sq_nonneg _
  have hpos_k : Real.goldenRatio ^ (2 * k) = (Real.goldenRatio ^ k) ^ 2 := by
    rw [mul_comm, zpow_mul, zpow_two, sq]
  have hinv_k : Real.goldenRatio ^ (-(2 * k)) = ((Real.goldenRatio ^ k)⁻¹) ^ 2 := by
    rw [show -(2 * k) = (-k) * 2 by omega, zpow_mul, zpow_two, zpow_neg, sq]
  rw [coe_intLucas_binet, goldenConj_even_zpow hr, hr2, hpos_k, hinv_k]
  have hprod : Real.goldenRatio ^ k * (Real.goldenRatio ^ k)⁻¹ = 1 := mul_inv_cancel₀ hphi_pos.ne'
  nlinarith

private lemma abs_goldenConj_eq_inv_goldenRatio : |Real.goldenConj| = Real.goldenRatio⁻¹ := by
  rw [abs_of_neg Real.goldenConj_neg, ← Real.inv_goldenRatio]

/-- Parity evaluation of $\varphi^{r/2} + |\psi|^{r/2}$ for $r \in \mathbb{Z}$ (with integer floor
division $r / 2$): it equals $L_{r/2}$ when $r / 2$ is even and $\sqrt{5}\,|F_{r/2}|$ otherwise. -/
theorem goldenRatio_zpow_half_add_abs_goldenConj_zpow_half (r : ℤ) :
    Real.goldenRatio ^ (r / 2) + |Real.goldenConj| ^ (r / 2) =
      if Even (r / 2) then (Int.lucas (r / 2) : ℝ) else Real.sqrt 5 * |(Int.fib (r / 2) : ℝ)| := by
  set k : ℤ := r / 2
  rw [abs_of_neg Real.goldenConj_neg]
  split_ifs with hk
  · obtain ⟨m, hm⟩ := hk
    have hk2 : k = 2 * m := by omega
    rw [coe_intLucas_binet, hk2, zpow_mul, zpow_mul, zpow_mul,
      show (-Real.goldenConj) ^ (2 : ℤ) = Real.goldenConj ^ (2 : ℤ) by norm_num]
  · rw [Int.not_even_iff_odd] at hk
    obtain ⟨m, hm⟩ := hk
    have hneg_pow : (-Real.goldenConj) ^ k = -Real.goldenConj ^ k := by
      rw [hm, zpow_add_one₀ (neg_ne_zero.mpr Real.goldenConj_ne_zero),
        zpow_add_one₀ Real.goldenConj_ne_zero, zpow_mul, zpow_mul,
        show (-Real.goldenConj) ^ (2 : ℤ) = Real.goldenConj ^ (2 : ℤ) by norm_num]; ring
    have hfib_pos : 0 < (Int.fib k : ℝ) := by
      rw [hm]; exact_mod_cast Int.fib_two_mul_add_one_pos (n := m)
    rw [hneg_pow, abs_of_pos hfib_pos, Real.coe_intFib_eq,
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by norm_num)).ne']; ring

/-- Even-indexed Lucas central-binomial series (unified over all even $r \in \mathbb{Z}$):
$\sum_{n=0}^\infty \frac{\binom{4n}{2n}}{2^{4n}} \frac{L_{rn}}{L_r^n}
= \frac{L_r^{1/4}}{\sqrt{2}} \sqrt{L_r^{3/2} + M_r + 2\sqrt{1 + L_r + \sqrt{L_r}\,M_r}}$,
where $M_r = \varphi^{r/2} + |\psi|^{r/2}$. -/
theorem hasSum_choose_four_mul_intLucas_div {r : ℤ} (hr : Even r) :
    HasSum (fun n : ℕ ↦
        ((4 * n).choose (2 * n) : ℝ) / 2 ^ (4 * n) *
          ((Int.lucas (r * n) : ℝ) / (Int.lucas r : ℝ) ^ n))
      ((Int.lucas r : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 *
        Real.sqrt ((Int.lucas r : ℝ) ^ (3 / 2 : ℝ) +
          (Real.goldenRatio ^ (r / 2) + |Real.goldenConj| ^ (r / 2)) +
          2 * Real.sqrt (1 + (Int.lucas r : ℝ) +
            Real.sqrt (Int.lucas r : ℝ) *
              (Real.goldenRatio ^ (r / 2) + |Real.goldenConj| ^ (r / 2))))) := by
  obtain ⟨k, hk⟩ := id hr
  have hr2 : r = 2 * k := by omega
  have hk_div : r / 2 = k := by omega
  set L : ℝ := (Int.lucas r : ℝ)
  have hL_ge : 2 ≤ L := two_le_intLucas_of_even hr
  have hL_pos : 0 < L := by linarith
  set a : ℝ := Real.goldenRatio ^ k
  set b : ℝ := |Real.goldenConj| ^ k
  have ha_pos : 0 < a := zpow_pos Real.goldenRatio_pos k
  have hb_pos : 0 < b := zpow_pos (abs_pos.mpr Real.goldenConj_ne_zero) k
  have hab : a * b = 1 := by
    dsimp [a, b]; rw [abs_goldenConj_eq_inv_goldenRatio, inv_zpow, mul_inv_cancel₀ ha_pos.ne']
  have ha2 : Real.goldenRatio ^ r = a ^ 2 := by dsimp [a]; rw [hr2, zpow_mul', zpow_two, ← sq]
  have hb2 : Real.goldenConj ^ r = b ^ 2 := by
    dsimp [b]; rw [abs_goldenConj_eq_inv_goldenRatio, inv_zpow, goldenConj_even_zpow hr, hr2,
      zpow_neg, zpow_mul', zpow_two, ← sq, inv_pow]
  have hL_ab : L = a ^ 2 + b ^ 2 := by dsimp [L]; rw [coe_intLucas_binet, ha2, hb2]
  have hx1_abs : |a ^ 2 / L| < 1 := abs_lt.mpr
    ⟨by linarith [div_pos (sq_pos_of_pos ha_pos) hL_pos],
      (div_lt_one hL_pos).mpr (by nlinarith [sq_pos_of_pos hb_pos, hL_ab])⟩
  have hx2_abs : |b ^ 2 / L| < 1 := abs_lt.mpr
    ⟨by linarith [div_pos (sq_pos_of_pos hb_pos) hL_pos],
      (div_lt_one hL_pos).mpr (by nlinarith [sq_pos_of_pos ha_pos, hL_ab])⟩
  have hsum := (hasSum_choose_four_mul_pow hx1_abs).add (hasSum_choose_four_mul_pow hx2_abs)
  have h1_sub1 : 1 - a ^ 2 / L = b ^ 2 / L := by field_simp [hL_pos.ne']; linarith [hL_ab]
  have h1_sub2 : 1 - b ^ 2 / L = a ^ 2 / L := by field_simp [hL_pos.ne']; linarith [hL_ab]
  rw [h1_sub1, h1_sub2] at hsum
  rw [hk_div]
  set M : ℝ := a + b
  have hsL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hsL_sq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL_pos.le
  have hL14 : Real.sqrt (Real.sqrt L) = L ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le]; norm_num
  have hL32 : L ^ (3 / 2 : ℝ) = L * Real.sqrt L := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hL_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hterm (u v : ℝ) (hv : 0 < v) (huv : u * v = 1) :
      Real.sqrt (1 + Real.sqrt (v ^ 2 / L)) / Real.sqrt (v ^ 2 / L) =
        L ^ (1 / 4 : ℝ) * (u * Real.sqrt (Real.sqrt L + v)) := by
    rw [eq_inv_of_mul_eq_one_left huv, Real.sqrt_div (sq_nonneg v), Real.sqrt_sq hv.le,
      show 1 + v / Real.sqrt L = (Real.sqrt L + v) / Real.sqrt L by field_simp [hsL_pos.ne'],
      Real.sqrt_div (by positivity : 0 ≤ Real.sqrt L + v), hL14]
    have hssL_sq : (L ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt L := by
      rw [← hL14, Real.sq_sqrt hsL_pos.le]
    have hssL_ne : L ^ (1 / 4 : ℝ) ≠ 0 := by rw [← hL14]; positivity
    field_simp [hv.ne', hsL_pos.ne', hssL_ne]
    rw [hssL_sq]
  have ht1 := hterm a b hb_pos hab
  have ht2 := hterm b a ha_pos (by rw [mul_comm]; exact hab)
  have hAB : a * Real.sqrt (Real.sqrt L + b) + b * Real.sqrt (Real.sqrt L + a) =
      Real.sqrt (L ^ (3 / 2 : ℝ) + M + 2 * Real.sqrt (1 + L + Real.sqrt L * M)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ a * Real.sqrt (Real.sqrt L + b) +
        b * Real.sqrt (Real.sqrt L + a))]
    congr 1
    have hprod_rad : Real.sqrt (Real.sqrt L + b) * Real.sqrt (Real.sqrt L + a) =
        Real.sqrt (1 + L + Real.sqrt L * M) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1
      dsimp [M]; linear_combination hsL_sq + hab
    calc (a * Real.sqrt (Real.sqrt L + b) + b * Real.sqrt (Real.sqrt L + a)) ^ 2
      _ = a ^ 2 * Real.sqrt (Real.sqrt L + b) ^ 2 + b ^ 2 * Real.sqrt (Real.sqrt L + a) ^ 2 +
            2 * (a * b) * (Real.sqrt (Real.sqrt L + b) * Real.sqrt (Real.sqrt L + a)) := by ring
      _ = L ^ (3 / 2 : ℝ) + M + 2 * Real.sqrt (1 + L + Real.sqrt L * M) := by
            have hab_sum : a ^ 2 * b + b ^ 2 * a = a + b := by linear_combination (a + b) * hab
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hprod_rad, hL32]
            dsimp [M]; rw [hL_ab, hab]; linear_combination hab_sum
  have hrhs_eq : 1 / Real.sqrt 2 * Real.sqrt (1 + Real.sqrt (b ^ 2 / L)) / Real.sqrt (b ^ 2 / L) +
      1 / Real.sqrt 2 * Real.sqrt (1 + Real.sqrt (a ^ 2 / L)) / Real.sqrt (a ^ 2 / L) =
      L ^ (1 / 4 : ℝ) / Real.sqrt 2 *
        Real.sqrt (L ^ (3 / 2 : ℝ) + M + 2 * Real.sqrt (1 + L + Real.sqrt L * M)) := by
    rw [mul_div_assoc, mul_div_assoc, ht1, ht2, ← mul_add, ← mul_add, hAB]; ring
  rw [hrhs_eq] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hLuc_rn : (Int.lucas (r * n) : ℝ) = (a ^ 2) ^ n + (b ^ 2) ^ n := by
    rw [coe_intLucas_binet, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, ha2, hb2]
  rw [hLuc_rn, div_pow, div_pow]; field_simp [pow_ne_zero n hL_pos.ne']

/-- `tsum` form of `hasSum_choose_four_mul_intLucas_div` for all even $r \in \mathbb{Z}$. -/
theorem tsum_choose_four_mul_intLucas_div {r : ℤ} (hr : Even r) :
    (∑' n : ℕ,
        ((4 * n).choose (2 * n) : ℝ) / 2 ^ (4 * n) *
          ((Int.lucas (r * n) : ℝ) / (Int.lucas r : ℝ) ^ n)) =
      (Int.lucas r : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 *
        Real.sqrt ((Int.lucas r : ℝ) ^ (3 / 2 : ℝ) +
          (Real.goldenRatio ^ (r / 2) + |Real.goldenConj| ^ (r / 2)) +
          2 * Real.sqrt (1 + (Int.lucas r : ℝ) +
            Real.sqrt (Int.lucas r : ℝ) *
              (Real.goldenRatio ^ (r / 2) + |Real.goldenConj| ^ (r / 2)))) :=
  (hasSum_choose_four_mul_intLucas_div hr).tsum_eq

/-- Verbatim Lucas central-binomial series when $4 \mid r$:
$\sum_{n=0}^\infty \frac{\binom{4n}{2n}}{2^{4n}} \frac{L_{rn}}{L_r^n}
= \frac{L_r^{1/4}}{\sqrt{2}} \sqrt{L_r^{3/2} + L_{r/2} + 2\sqrt{1 + L_r + \sqrt{L_r}\,L_{r/2}}}$. -/
theorem hasSum_choose_four_mul_intLucas_div_of_four_dvd {r : ℤ} (hr : 4 ∣ r) :
    HasSum (fun n : ℕ ↦
        ((4 * n).choose (2 * n) : ℝ) / 2 ^ (4 * n) *
          ((Int.lucas (r * n) : ℝ) / (Int.lucas r : ℝ) ^ n))
      ((Int.lucas r : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 *
        Real.sqrt ((Int.lucas r : ℝ) ^ (3 / 2 : ℝ) + (Int.lucas (r / 2) : ℝ) +
          2 * Real.sqrt (1 + (Int.lucas r : ℝ) +
            Real.sqrt (Int.lucas r : ℝ) * (Int.lucas (r / 2) : ℝ)))) := by
  obtain ⟨m, rfl⟩ := hr
  have heven : Even (4 * m) := ⟨2 * m, by omega⟩
  have heven_half : Even (4 * m / 2) := ⟨m, by omega⟩
  have h := hasSum_choose_four_mul_intLucas_div heven
  rwa [goldenRatio_zpow_half_add_abs_goldenConj_zpow_half (4 * m), ite_eq_left heven_half] at h

/-- `tsum` form of `hasSum_choose_four_mul_intLucas_div_of_four_dvd` when $4 \mid r$. -/
theorem tsum_choose_four_mul_intLucas_div_of_four_dvd {r : ℤ} (hr : 4 ∣ r) :
    (∑' n : ℕ,
        ((4 * n).choose (2 * n) : ℝ) / 2 ^ (4 * n) *
          ((Int.lucas (r * n) : ℝ) / (Int.lucas r : ℝ) ^ n)) =
      (Int.lucas r : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 *
        Real.sqrt ((Int.lucas r : ℝ) ^ (3 / 2 : ℝ) + (Int.lucas (r / 2) : ℝ) +
          2 * Real.sqrt (1 + (Int.lucas r : ℝ) +
            Real.sqrt (Int.lucas r : ℝ) * (Int.lucas (r / 2) : ℝ))) :=
  (hasSum_choose_four_mul_intLucas_div_of_four_dvd hr).tsum_eq

/-- Counterexample at the even integer $r = 2$: replacing $\varphi + |\psi| = \sqrt{5}$ by
$L_{2/2} = L_1 = 1$ strictly underestimates the series sum. -/
theorem tsum_choose_four_mul_intLucas_div_two_ne :
    (∑' n : ℕ,
        ((4 * n).choose (2 * n) : ℝ) / 2 ^ (4 * n) *
          ((Int.lucas ((2 : ℤ) * n) : ℝ) / (Int.lucas 2 : ℝ) ^ n)) ≠
      (Int.lucas 2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 *
        Real.sqrt ((Int.lucas 2 : ℝ) ^ (3 / 2 : ℝ) + (Int.lucas ((2 : ℤ) / 2) : ℝ) +
          2 * Real.sqrt (1 + (Int.lucas 2 : ℝ) +
            Real.sqrt (Int.lucas 2 : ℝ) * (Int.lucas ((2 : ℤ) / 2) : ℝ))) := by
  have hev2 : Even (2 : ℤ) := ⟨1, by omega⟩
  rw [tsum_choose_four_mul_intLucas_div hev2,
    goldenRatio_zpow_half_add_abs_goldenConj_zpow_half 2]
  have h2div : (2 : ℤ) / 2 = 1 := by omega
  have hnot_ev : ¬ Even (1 : ℤ) := by decide
  have hL2 : (Int.lucas 2 : ℝ) = 3 := by
    have h := Int.lucas_add_two 0
    rw [zero_add, zero_add, Int.lucas_zero, Int.lucas_one] at h
    rw [h]; norm_num
  rw [h2div, ite_eq_right hnot_ev, Int.fib_one, Int.lucas_one, hL2]
  simp only [Int.cast_one, abs_one, mul_one]
  have hsq5_gt : (1 : ℝ) < Real.sqrt 5 :=
    (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have dinner_lt : Real.sqrt (1 + 3 + Real.sqrt 3) <
      Real.sqrt (1 + 3 + Real.sqrt 3 * Real.sqrt 5) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have houter_lt : Real.sqrt ((3 : ℝ) ^ (3 / 2 : ℝ) + 1 + 2 * Real.sqrt (1 + 3 + Real.sqrt 3)) <
      Real.sqrt ((3 : ℝ) ^ (3 / 2 : ℝ) + Real.sqrt 5 +
        2 * Real.sqrt (1 + 3 + Real.sqrt 3 * Real.sqrt 5)) :=
    Real.sqrt_lt_sqrt (by positivity) (by gcongr)
  have hpref_pos : (0 : ℝ) < (3 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 := by positivity
  exact (mul_lt_mul_of_pos_left houter_lt hpref_pos).ne'

/-- Squared-Lucas central-binomial series for all nonzero even $r \in \mathbb{Z}$:
$\sum_{n=0}^\infty \frac{\binom{4n}{2n}}{2^{2n} L_r^{2n}}
= \frac{\sqrt{5 \varphi^{|r|} L_r}}{5 |F_r|}$. -/
theorem hasSum_choose_four_mul_div_intLucas_sq {r : ℤ} (hr : Even r) (hne : r ≠ 0) :
    HasSum (fun n : ℕ ↦ ((4 * n).choose (2 * n) : ℝ) / (2 ^ (2 * n) * (Int.lucas r : ℝ) ^ (2 * n)))
      (Real.sqrt (5 * Real.goldenRatio ^ |r| * (Int.lucas r : ℝ)) / (5 * |(Int.fib r : ℝ)|)) := by
  set L : ℝ := (Int.lucas r : ℝ)
  set F : ℝ := |(Int.fib r : ℝ)|
  have hL_ge : 2 ≤ L := two_le_intLucas_of_even hr
  have hL_pos : 0 < L := by linarith
  have hF_ne_int : Int.fib r ≠ 0 := Int.fib_eq_zero.not.mpr hne
  have hF_pos : 0 < F := abs_pos.mpr (Int.cast_ne_zero.mpr hF_ne_int)
  have hdisc : L ^ 2 = 5 * F ^ 2 + 4 := by
    obtain ⟨k, hk⟩ := id hr
    have hneg1 : (r.negOnePow : ℤ) = 1 := by
      rw [show r = 2 * k by omega, Int.negOnePow_even _ ⟨k, by omega⟩]; rfl
    have hsq := congr_arg (Int.cast : ℤ → ℝ) (Int.lucas_sq_eq r)
    rw [hneg1] at hsq; push_cast at hsq
    dsimp [L, F]; rw [sq_abs]; linarith
  set x : ℝ := Real.sqrt 5 * F / L
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hx0 : 0 < x := div_pos (mul_pos hsq5_pos hF_pos) hL_pos
  have hx_sq : 1 - x ^ 2 = 4 / L ^ 2 := by
    dsimp [x]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    field_simp [hL_pos.ne']; linarith [hdisc]
  have hx1 : x < 1 := by
    have hlt : x ^ 2 < 1 := by linarith [hx_sq, show 0 < 4 / L ^ 2 by positivity]
    nlinarith
  have h := hasSum_choose_four_mul_one_sub_sq hx0 hx1
  have hL_abs : L = Real.goldenRatio ^ |r| + Real.goldenRatio ^ (-|r|) := by
    dsimp [L]; rw [coe_intLucas_binet, goldenConj_even_zpow hr]
    rcases le_or_gt 0 r with hr0 | hr0
    · rw [abs_of_nonneg hr0]
    · rw [abs_of_neg hr0, neg_neg, add_comm]
  have hF_abs : Real.sqrt 5 * F = Real.goldenRatio ^ |r| - Real.goldenRatio ^ (-|r|) := by
    have hr_abs_pos : 0 < |r| := abs_pos.mpr hne
    have hphi_gt : Real.goldenRatio ^ (-|r|) < Real.goldenRatio ^ |r| :=
      zpow_lt_zpow_right₀ Real.one_lt_goldenRatio (by linarith)
    dsimp [F]; rw [Real.coe_intFib_eq, goldenConj_even_zpow hr, abs_div,
      abs_of_pos hsq5_pos, mul_div_cancel₀ _ hsq5_pos.ne']
    rcases le_or_gt 0 r with hr0 | hr0
    · rw [abs_of_nonneg hr0] at hphi_gt ⊢; rw [abs_of_pos (by linarith)]
    · rw [abs_of_neg hr0, neg_neg] at hphi_gt ⊢; rw [abs_of_neg (by linarith)]; ring
  have h1px : 1 + x = 2 * Real.goldenRatio ^ |r| / L := by
    dsimp [x]; field_simp [hL_pos.ne']; linarith [hL_abs, hF_abs]
  have hrhs : Real.sqrt (1 + x) / (Real.sqrt 2 * x) =
      Real.sqrt (5 * Real.goldenRatio ^ |r| * L) / (5 * F) := by
    have hphi_abs_pos : 0 < Real.goldenRatio ^ |r| := zpow_pos Real.goldenRatio_pos |r|
    rw [h1px, Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
    dsimp [x]
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsL_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
    have hsL_sq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL_pos.le
    have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hrad_split : Real.sqrt (5 * Real.goldenRatio ^ |r| * L) =
        Real.sqrt 5 * Real.sqrt (Real.goldenRatio ^ |r|) * Real.sqrt L := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    rw [hrad_split]
    field_simp [hs2_ne, hsL_ne, hL_pos.ne', hsq5_pos.ne', hF_pos.ne']
    rw [hsL_sq, hs5_sq]
  rw [hrhs] at h
  refine h.congr_fun fun n ↦ ?_
  rw [hx_sq, div_pow, ← pow_mul L 2 n, show (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) by
    rw [pow_mul]; norm_num]
  have h2_ne : (2 : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hL2_ne : L ^ (2 * n) ≠ 0 := pow_ne_zero _ hL_pos.ne'
  rw [show (2 : ℝ) ^ (4 * n) = (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (2 * n) by
    rw [← pow_add, show 2 * n + 2 * n = 4 * n by omega]]
  field_simp [h2_ne, hL2_ne]

/-- `tsum` form of `hasSum_choose_four_mul_div_intLucas_sq` for nonzero even $r \in \mathbb{Z}$. -/
theorem tsum_choose_four_mul_div_intLucas_sq {r : ℤ} (hr : Even r) (hne : r ≠ 0) :
    (∑' n : ℕ, ((4 * n).choose (2 * n) : ℝ) / (2 ^ (2 * n) * (Int.lucas r : ℝ) ^ (2 * n))) =
      Real.sqrt (5 * Real.goldenRatio ^ |r| * (Int.lucas r : ℝ)) / (5 * |(Int.fib r : ℝ)|) :=
  (hasSum_choose_four_mul_div_intLucas_sq hr hne).tsum_eq

/-- Verbatim positive-even-index Squared-Lucas series ($r > 0$ even):
$\sum_{n=0}^\infty \frac{\binom{4n}{2n}}{2^{2n} L_r^{2n}} = \frac{\sqrt{5\varphi^r L_r}}{5 F_r}$. -/
theorem hasSum_choose_four_mul_div_intLucas_sq_of_pos {r : ℤ} (hr : Even r) (hpos : 0 < r) :
    HasSum (fun n : ℕ ↦ ((4 * n).choose (2 * n) : ℝ) / (2 ^ (2 * n) * (Int.lucas r : ℝ) ^ (2 * n)))
      (Real.sqrt (5 * Real.goldenRatio ^ r * (Int.lucas r : ℝ)) / (5 * (Int.fib r : ℝ))) := by
  have h := hasSum_choose_four_mul_div_intLucas_sq hr hpos.ne'
  have hfib_pos : 0 < (Int.fib r : ℝ) := by
    rw [Real.coe_intFib_eq, goldenConj_even_zpow hr]
    exact div_pos (sub_pos.mpr (zpow_lt_zpow_right₀ Real.one_lt_goldenRatio (by linarith)))
      (Real.sqrt_pos.mpr (by norm_num))
  rwa [abs_of_pos hpos, abs_of_pos hfib_pos] at h

/-- `tsum` form of `hasSum_choose_four_mul_div_intLucas_sq_of_pos` for even $r > 0$. -/
theorem tsum_choose_four_mul_div_intLucas_sq_of_pos {r : ℤ} (hr : Even r) (hpos : 0 < r) :
    (∑' n : ℕ, ((4 * n).choose (2 * n) : ℝ) / (2 ^ (2 * n) * (Int.lucas r : ℝ) ^ (2 * n))) =
      Real.sqrt (5 * Real.goldenRatio ^ r * (Int.lucas r : ℝ)) / (5 * (Int.fib r : ℝ)) :=
  (hasSum_choose_four_mul_div_intLucas_sq_of_pos hr hpos).tsum_eq

/-- Counterexample at the nonzero even integer $r = -2$: $F_{-2} = -1 < 0$ makes
$\sqrt{5 \varphi^{-2} L_{-2}} / (5 F_{-2})$ strictly negative, whereas the left-hand series has
strictly positive sum. -/
theorem tsum_choose_four_mul_div_intLucas_sq_neg_two_ne :
    (∑' n : ℕ, ((4 * n).choose (2 * n) : ℝ) / (2 ^ (2 * n) * (Int.lucas (-2) : ℝ) ^ (2 * n))) ≠
      Real.sqrt (5 * Real.goldenRatio ^ (-2 : ℤ) * (Int.lucas (-2) : ℝ)) /
        (5 * (Int.fib (-2) : ℝ)) := by
  have hev : Even (-2 : ℤ) := ⟨-1, by omega⟩
  have hL : 0 < (Int.lucas (-2) : ℝ) := by linarith [two_le_intLucas_of_even hev]
  have hlhs_pos : 0 < ∑' n : ℕ,
      ((4 * n).choose (2 * n) : ℝ) / (2 ^ (2 * n) * (Int.lucas (-2) : ℝ) ^ (2 * n)) := by
    rw [tsum_choose_four_mul_div_intLucas_sq hev (by omega)]
    have hphi : 0 < Real.goldenRatio ^ |(-2 : ℤ)| := zpow_pos Real.goldenRatio_pos _
    rw [Int.fib_neg_two]; simp only [Int.cast_neg, Int.cast_one, abs_neg, abs_one, mul_one]
    exact div_pos (Real.sqrt_pos.mpr (by positivity)) (by norm_num)
  have hrhs_neg : Real.sqrt (5 * Real.goldenRatio ^ (-2 : ℤ) * (Int.lucas (-2) : ℝ)) /
      (5 * (Int.fib (-2) : ℝ)) < 0 := by
    have hphi : 0 < Real.goldenRatio ^ (-2 : ℤ) := zpow_pos Real.goldenRatio_pos (-2)
    rw [Int.fib_neg_two]; simp only [Int.cast_neg, Int.cast_one]
    exact div_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by positivity)) (by norm_num)
  linarith

/-- Numerical evaluation $\sum_{n=0}^\infty \frac{\binom{4n}{2n}}{20^n} = \sqrt{\varphi \sqrt{5}}$
in `HasSum` form. -/
theorem hasSum_choose_four_mul_div_twenty_pow :
    HasSum (fun n : ℕ ↦ ((4 * n).choose (2 * n) : ℝ) / (20 : ℝ) ^ n)
      (Real.sqrt (Real.goldenRatio * Real.sqrt 5)) := by
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_gt : 1 < Real.sqrt 5 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hx0 : 0 < 1 / Real.sqrt 5 := by positivity
  have hx1 : 1 / Real.sqrt 5 < 1 := (div_lt_one hsq5_pos).mpr hsq5_gt
  have h := hasSum_choose_four_mul_one_sub_sq hx0 hx1
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrhs : Real.sqrt (1 + 1 / Real.sqrt 5) / (Real.sqrt 2 * (1 / Real.sqrt 5)) =
      Real.sqrt (Real.goldenRatio * Real.sqrt 5) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (1 + 1 / Real.sqrt 5) /
      (Real.sqrt 2 * (1 / Real.sqrt 5)))]
    congr 1
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt zero_le_two, div_pow, one_pow,
      hsq5_sq]
    change (1 + 1 / Real.sqrt 5) / (2 * (1 / 5)) = ((1 + Real.sqrt 5) / 2) * Real.sqrt 5
    field_simp [hsq5_pos.ne']; rw [hsq5_sq]; ring
  rw [hrhs] at h
  refine h.congr_fun fun n ↦ ?_
  have hbase : 1 - (1 / Real.sqrt 5) ^ 2 = 4 / 5 := by
    rw [div_pow, one_pow, hsq5_sq]; norm_num
  rw [hbase, show (2 : ℝ) ^ (4 * n) = (16 : ℝ) ^ n by rw [pow_mul]; norm_num,
    div_pow, show (4 : ℝ) ^ n / (5 : ℝ) ^ n = (16 : ℝ) ^ n / (20 : ℝ) ^ n by
      rw [← div_pow, ← div_pow]; norm_num]
  have h16_ne : (16 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h20_ne : (20 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h16_ne, h20_ne]

/-- `tsum` form of `hasSum_choose_four_mul_div_twenty_pow`. -/
theorem tsum_choose_four_mul_div_twenty_pow :
    (∑' n : ℕ, ((4 * n).choose (2 * n) : ℝ) / (20 : ℝ) ^ n) =
      Real.sqrt (Real.goldenRatio * Real.sqrt 5) :=
  hasSum_choose_four_mul_div_twenty_pow.tsum_eq

/-! ### Harmonic central-binomial series and logarithmic integrals -/

private lemma coe_harmonic_eq_sum_range (v : ℕ) :
    (harmonic v : ℝ) = ∑ k ∈ Finset.range v, 1 / ((k : ℝ) + 1) := by
  induction v with
  | zero => simp
  | succ n ih => rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_range_succ]; push_cast; ring

/-- Real-cast representation of the $n$-th harmonic number $H_n = \sum_{k=1}^n \frac{1}{k}$ (with
$H_0 = 0$). -/
theorem coe_harmonic_eq_sum_Icc (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ, Rat.cast_add, ih,
      show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    push_cast; ring

private lemma one_sub_pow_eq_mul_sum_range (u : ℝ) (v : ℕ) :
    1 - (1 - u) ^ v = u * ∑ k ∈ Finset.range v, (1 - u) ^ k := by
  induction v with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]; ring

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ} {g' : ι → ℝ}
    {x : ℝ} (hg : ∀ i ∈ s, HasDerivAt (g i) (g' i) x) :
    HasDerivAt (fun y : ℝ ↦ ∑ i ∈ s, g i y) (∑ i ∈ s, g' i) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_mul_log {g : ℝ → ℝ} (hg : ContinuousOn g (Set.uIcc 0 1)) :
    IntervalIntegrable (fun x : ℝ ↦ g x * Real.log x) volume 0 1 :=
  intervalIntegral.intervalIntegrable_log'.continuousOn_mul hg

/-- Beta-logarithmic integral $\int_0^1 (1 - x)^{v - 1} \ln x\,dx = -\frac{H_v}{v}$ for every
integer $v \ge 1$. -/
theorem integral_one_sub_pow_mul_log {v : ℕ} (hv : 1 ≤ v) :
    (∫ x in (0 : ℝ)..1, (1 - x) ^ (v - 1) * Real.log x) = -(harmonic v : ℝ) / v := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  set F : ℝ → ℝ := fun x ↦ ((1 - (1 - x) ^ v) * Real.log x) / (v : ℝ) +
    (1 / (v : ℝ)) * ∑ k ∈ Finset.range v, (1 - x) ^ (k + 1) / ((k : ℝ) + 1)
  have hF_eq : F = fun x ↦ ((x * Real.log x) * ∑ k ∈ Finset.range v, (1 - x) ^ k) / (v : ℝ) +
      (1 / (v : ℝ)) * ∑ k ∈ Finset.range v, (1 - x) ^ (k + 1) / ((k : ℝ) + 1) := by
    ext x; dsimp [F]; rw [one_sub_pow_eq_mul_sum_range]; ring_nf
  have hcont : ContinuousOn F (Set.Icc 0 1) := by
    rw [hF_eq]
    exact ((Real.continuous_mul_log.mul (by fun_prop)).div_const (v : ℝ)).add
      (continuous_const.mul (by fun_prop)) |>.continuousOn
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F ((1 - x) ^ (v - 1) * Real.log x) x := fun x hx ↦ by
    have hd_1mx : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hd_pow : HasDerivAt (fun y : ℝ ↦ 1 - (1 - y) ^ v) ((v : ℝ) * (1 - x) ^ (v - 1)) x := by
      simpa using (hd_1mx.pow v).const_sub (1 : ℝ)
    have hd_part1 : HasDerivAt (fun y : ℝ ↦ ((1 - (1 - y) ^ v) * Real.log y) / (v : ℝ))
        ((1 - x) ^ (v - 1) * Real.log x +
          (1 / (v : ℝ)) * ∑ k ∈ Finset.range v, (1 - x) ^ k) x := by
      refine ((hd_pow.mul (Real.hasDerivAt_log hx.1.ne')).div_const (v : ℝ)).congr_deriv ?_
      rw [one_sub_pow_eq_mul_sum_range x v]; field_simp [hv_pos.ne', hx.1.ne']
    have hd_sum : HasDerivAt
        (fun y : ℝ ↦ ∑ k ∈ Finset.range v, (1 - y) ^ (k + 1) / ((k : ℝ) + 1))
        (∑ k ∈ Finset.range v, -(1 - x) ^ k) x := by
      refine hasDerivAt_finset_sum (Finset.range v) fun k _ ↦ ?_
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      refine ((hd_1mx.pow (k + 1)).div_const ((k : ℝ) + 1)).congr_deriv ?_
      push_cast; field_simp [hk_ne]
    refine (hd_part1.add (hd_sum.const_mul (1 / (v : ℝ)))).congr_deriv ?_
    rw [Finset.sum_neg_distrib]; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ (v - 1) * Real.log x) volume 0 1 :=
    intervalIntegrable_mul_log (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  have hF1 : F 1 = 0 := by simp [F]
  have hF0 : F 0 = (harmonic v : ℝ) / (v : ℝ) := by
    dsimp [F]; simp only [Real.log_zero, mul_zero, zero_div, zero_add, sub_zero, one_pow]
    rw [coe_harmonic_eq_sum_range]; ring
  rw [hF1, hF0]; ring

/-- Quadratic beta-logarithmic integral $\int_0^1 x (1 - x^2)^{v - 1} \ln x\,dx = -\frac{H_v}{4v}$
for every integer $v \ge 1$. -/
theorem integral_mul_one_sub_sq_pow_mul_log {v : ℕ} (hv : 1 ≤ v) :
    (∫ x in (0 : ℝ)..1, x * (1 - x ^ 2) ^ (v - 1) * Real.log x) =
      -(harmonic v : ℝ) / (4 * v) := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  set F : ℝ → ℝ := fun x ↦ ((1 - (1 - x ^ 2) ^ v) * Real.log x) / (2 * (v : ℝ)) +
    (1 / (4 * (v : ℝ))) * ∑ k ∈ Finset.range v, (1 - x ^ 2) ^ (k + 1) / ((k : ℝ) + 1)
  have hF_eq : F = fun x ↦ ((x * Real.log x) *
      (x * ∑ k ∈ Finset.range v, (1 - x ^ 2) ^ k)) / (2 * (v : ℝ)) +
      (1 / (4 * (v : ℝ))) * ∑ k ∈ Finset.range v, (1 - x ^ 2) ^ (k + 1) / ((k : ℝ) + 1) := by
    ext x; dsimp [F]; rw [one_sub_pow_eq_mul_sum_range (x ^ 2) v]; ring_nf
  have hcont : ContinuousOn F (Set.Icc 0 1) := by
    rw [hF_eq]
    exact ((Real.continuous_mul_log.mul (by fun_prop)).div_const (2 * (v : ℝ))).add
      (continuous_const.mul (by fun_prop)) |>.continuousOn
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (x * (1 - x ^ 2) ^ (v - 1) * Real.log x) x := fun x hx ↦ by
    have hd_1mx2 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x := by
      simpa [neg_mul] using (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
    have hd_pow : HasDerivAt (fun y : ℝ ↦ 1 - (1 - y ^ 2) ^ v)
        (2 * (v : ℝ) * x * (1 - x ^ 2) ^ (v - 1)) x := by
      refine ((hd_1mx2.pow v).const_sub (1 : ℝ)).congr_deriv ?_
      ring
    have hd_part1 : HasDerivAt (fun y : ℝ ↦ ((1 - (1 - y ^ 2) ^ v) * Real.log y) / (2 * (v : ℝ)))
        (x * (1 - x ^ 2) ^ (v - 1) * Real.log x +
          (1 / (2 * (v : ℝ))) * (x * ∑ k ∈ Finset.range v, (1 - x ^ 2) ^ k)) x := by
      refine ((hd_pow.mul (Real.hasDerivAt_log hx.1.ne')).div_const (2 * (v : ℝ))).congr_deriv ?_
      rw [one_sub_pow_eq_mul_sum_range (x ^ 2) v]; field_simp [hv_pos.ne', hx.1.ne']
    have hd_sum : HasDerivAt
        (fun y : ℝ ↦ ∑ k ∈ Finset.range v, (1 - y ^ 2) ^ (k + 1) / ((k : ℝ) + 1))
        (∑ k ∈ Finset.range v, -2 * x * (1 - x ^ 2) ^ k) x := by
      refine hasDerivAt_finset_sum (Finset.range v) fun k _ ↦ ?_
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      refine ((hd_1mx2.pow (k + 1)).div_const ((k : ℝ) + 1)).congr_deriv ?_
      push_cast; field_simp [hk_ne]
    refine (hd_part1.add (hd_sum.const_mul (1 / (4 * (v : ℝ))))).congr_deriv ?_
    have hpull : ∑ k ∈ Finset.range v, -2 * x * (1 - x ^ 2) ^ k =
        -2 * (x * ∑ k ∈ Finset.range v, (1 - x ^ 2) ^ k) := by
      rw [← Finset.mul_sum]; ring
    rw [hpull]; field_simp [hv_pos.ne']; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ x * (1 - x ^ 2) ^ (v - 1) * Real.log x) volume 0 1 :=
    intervalIntegrable_mul_log (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  have hF1 : F 1 = 0 := by simp [F]
  have hF0 : F 0 = (harmonic v : ℝ) / (4 * (v : ℝ)) := by
    dsimp [F]; simp only [Real.log_zero, mul_zero, zero_div, zero_add, sq, sub_zero, one_pow]
    rw [coe_harmonic_eq_sum_range]; ring
  rw [hF1, hF0]; ring

/-- Indefinite antiderivative of $\sqrt{1 + x}\,\ln x$ on $\{x > -1 \mid x \ne 0\}$:
$\frac{d}{dx}\Bigl[\frac{2}{3}\bigl((1+x)\sqrt{1+x} - 1\bigr)\ln x - \frac{4}{9}(4+x)\sqrt{1+x} +
\frac{4}{3}\ln\bigl(1 + \sqrt{1+x}\bigr)\Bigr] = \sqrt{1 + x}\,\ln x$. -/
theorem hasDerivAt_primitive_sqrt_one_add_mul_log {x : ℝ} (hx0 : -1 < x) (hxne : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ 2 / 3 * ((1 + y) * Real.sqrt (1 + y) - 1) * Real.log y -
        4 / 9 * (4 + y) * Real.sqrt (1 + y) + 4 / 3 * Real.log (1 + Real.sqrt (1 + y)))
      (Real.sqrt (1 + x) * Real.log x) x := by
  have h1x_pos : 0 < 1 + x := by linarith
  set s : ℝ := Real.sqrt (1 + x)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1x_pos
  have hs_sq : s ^ 2 = 1 + x := Real.sq_sqrt h1x_pos.le
  have hd_1py : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by simpa using (hasDerivAt_id x).const_add 1
  have hd_s : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y)) (1 / (2 * s)) x := by
    simpa [s, one_div] using hd_1py.sqrt h1x_pos.ne'
  have hd_cub : HasDerivAt (fun y : ℝ ↦ 2 / 3 * ((1 + y) * Real.sqrt (1 + y) - 1)) s x := by
    refine (((hd_1py.mul hd_s).sub_const 1).const_mul (2 / 3 : ℝ)).congr_deriv ?_
    change 2 / 3 * (1 * s + (1 + x) * (1 / (2 * s))) = s
    rw [← hs_sq]; field_simp [hs_pos.ne']; ring
  have hd_term1 : HasDerivAt (fun y : ℝ ↦ 2 / 3 * ((1 + y) * Real.sqrt (1 + y) - 1) * Real.log y)
      (s * Real.log x + 2 / 3 * ((s ^ 3 - 1) / x)) x := by
    refine (hd_cub.mul (Real.hasDerivAt_log hxne)).congr_deriv ?_
    change s * Real.log x + 2 / 3 * ((1 + x) * s - 1) * x⁻¹ = _
    rw [← hs_sq]; ring
  have hd_4py : HasDerivAt (fun y : ℝ ↦ 4 / 9 * (4 + y)) (4 / 9) x := by
    simpa using ((hasDerivAt_id x).const_add 4).const_mul (4 / 9 : ℝ)
  have hd_term2 : HasDerivAt (fun y : ℝ ↦ 4 / 9 * (4 + y) * Real.sqrt (1 + y))
      (2 * (s ^ 2 + 1) / (9 * s) * 3) x := by
    refine (hd_4py.mul hd_s).congr_deriv ?_
    change 4 / 9 * s + 4 / 9 * (4 + x) * (1 / (2 * s)) = _
    have h4x : 4 + x = s ^ 2 + 3 := by linarith [hs_sq]
    rw [h4x]; field_simp [hs_pos.ne']; ring
  have hd_term3 : HasDerivAt (fun y : ℝ ↦ 4 / 3 * Real.log (1 + Real.sqrt (1 + y)))
      (2 / (3 * s * (1 + s))) x := by
    have h1s_pos : 0 < 1 + s := by positivity
    refine (((Real.hasDerivAt_log h1s_pos.ne').comp x (hd_s.const_add 1)).const_mul
      (4 / 3 : ℝ)).congr_deriv ?_
    field_simp [hs_pos.ne', h1s_pos.ne']; ring
  refine ((hd_term1.sub hd_term2).add hd_term3).congr_deriv ?_
  have hx_eq : x = s ^ 2 - 1 := by linarith [hs_sq]
  have h1s_ne : 1 + s ≠ 0 := by positivity
  have hquot : (s ^ 3 - 1) / x = (s ^ 2 + s + 1) / (1 + s) := by
    rw [div_eq_div_iff hxne h1s_ne, hx_eq]; ring
  rw [hquot]; field_simp [hs_pos.ne', h1s_ne]; ring

/-- Evaluation $\int_0^1 \sqrt{1 + x}\,\ln x\,dx =
\frac{16}{9} - \frac{20\sqrt{2}}{9} + \frac{4}{3}\ln\frac{1 + \sqrt{2}}{2}$. -/
theorem integral_sqrt_one_add_mul_log :
    (∫ x in (0 : ℝ)..1, Real.sqrt (1 + x) * Real.log x) =
      16 / 9 - 20 * Real.sqrt 2 / 9 + 4 / 3 * Real.log ((1 + Real.sqrt 2) / 2) := by
  set F : ℝ → ℝ := fun y ↦ 2 / 3 * ((1 + y) * Real.sqrt (1 + y) - 1) * Real.log y -
    4 / 9 * (4 + y) * Real.sqrt (1 + y) + 4 / 3 * Real.log (1 + Real.sqrt (1 + y))
  have hcont : ContinuousOn F (Set.Icc 0 1) := by
    have hcongr : Set.EqOn
        (fun y : ℝ ↦ 2 / 3 * (y * Real.log y) *
            ((3 + 3 * y + y ^ 2) / ((1 + y) * Real.sqrt (1 + y) + 1)) -
          4 / 9 * (4 + y) * Real.sqrt (1 + y) + 4 / 3 * Real.log (1 + Real.sqrt (1 + y)))
        F (Set.Icc 0 1) := fun y hy ↦ by
      dsimp [F]
      have hden_pos : 0 < (1 + y) * Real.sqrt (1 + y) + 1 := by
        have : 0 ≤ 1 + y := by linarith [hy.1]
        positivity
      have hsq : Real.sqrt (1 + y) ^ 2 = 1 + y := Real.sq_sqrt (by linarith [hy.1])
      have hrat : y * ((3 + 3 * y + y ^ 2) / ((1 + y) * Real.sqrt (1 + y) + 1)) =
          (1 + y) * Real.sqrt (1 + y) - 1 := by
        rw [mul_div_assoc', div_eq_iff hden_pos.ne']
        nlinarith [hsq]
      linear_combination (2 / 3 * Real.log y) * hrat
    refine ContinuousOn.congr ?_ hcongr.symm
    have hc1 : ContinuousOn (fun y : ℝ ↦ 2 / 3 * (y * Real.log y)) (Set.Icc 0 1) :=
      (continuous_const.mul Real.continuous_mul_log).continuousOn
    have hc2 : ContinuousOn
        (fun y : ℝ ↦ (3 + 3 * y + y ^ 2) / ((1 + y) * Real.sqrt (1 + y) + 1)) (Set.Icc 0 1) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ by
        have : 0 ≤ 1 + y := by linarith [hy.1]
        positivity
    have hc3 : ContinuousOn (fun y : ℝ ↦ 4 / 9 * (4 + y) * Real.sqrt (1 + y)) (Set.Icc 0 1) := by
      fun_prop
    have hc4 : ContinuousOn (fun y : ℝ ↦ 4 / 3 * Real.log (1 + Real.sqrt (1 + y))) (Set.Icc 0 1) :=
      continuousOn_const.mul <| ContinuousOn.log (by fun_prop) fun y _ ↦ by positivity
    exact ((hc1.mul hc2).sub hc3).add hc4
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (Real.sqrt (1 + x) * Real.log x) x :=
    fun x hx ↦ hasDerivAt_primitive_sqrt_one_add_mul_log (by linarith [hx.1]) hx.1.ne'
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.sqrt (1 + x) * Real.log x) volume 0 1 :=
    intervalIntegrable_mul_log (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  have hF1 : F 1 = -20 * Real.sqrt 2 / 9 + 4 / 3 * Real.log (1 + Real.sqrt 2) := by
    dsimp [F]; rw [Real.log_one]; norm_num; ring
  have hF0 : F 0 = -16 / 9 + 4 / 3 * Real.log 2 := by
    dsimp [F]; rw [Real.log_zero]; norm_num
  rw [hF1, hF0, Real.log_div (by positivity : 1 + Real.sqrt 2 ≠ 0) two_ne_zero]; ring

/-- Closed-form harmonic central-binomial series:
$\sum_{n=0}^\infty \frac{\binom{4n}{2n}}{2^{4n}} \frac{H_{n+1}}{n+1}
= \frac{80}{9} - \frac{32\sqrt{2}}{9} - \frac{8\sqrt{2}}{3} \ln\Bigl(\frac{1 + \sqrt{2}}{2}\Bigr)$
in `HasSum` form. -/
theorem hasSum_choose_four_mul_harmonic_succ :
    HasSum (fun n : ℕ ↦
        ((4 * n).choose (2 * n) : ℝ) / 2 ^ (4 * n) * ((harmonic (n + 1) : ℝ) / (n + 1 : ℝ)))
      (80 / 9 - 32 * Real.sqrt 2 / 9 - 8 * Real.sqrt 2 / 3 * Real.log ((1 + Real.sqrt 2) / 2)) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  set c : ℕ → ℝ := fun n ↦ ((4 * n).choose (2 * n) : ℝ) / 2 ^ (4 * n)
  set F : ℕ → ℝ → ℝ := fun n x ↦ c n * (-(x * (1 - x ^ 2) ^ n * Real.log x))
  set f : ℝ → ℝ := fun x ↦ -(Real.sqrt (1 + x) * Real.log x) / Real.sqrt 2
  have hc_nn : ∀ n : ℕ, 0 ≤ c n := fun n ↦ by dsimp [c]; positivity
  have hF_nn : ∀ n : ℕ, ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ F n x := fun n x hx ↦ by
    have hlog_np : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2
    have h1x2_nn : 0 ≤ (1 - x ^ 2) ^ n := pow_nonneg (by nlinarith [hx.1, hx.2]) n
    dsimp [F]
    exact mul_nonneg (hc_nn n)
      (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx.1.le h1x2_nn) hlog_np))
  have hF_iInt : ∀ n : ℕ, IntervalIntegrable (F n) volume 0 1 := fun n ↦
    (IntervalIntegrable.neg (intervalIntegrable_mul_log (by fun_prop))).const_mul (c n)
  have hf_iInt : IntervalIntegrable f volume 0 1 :=
    (IntervalIntegrable.neg (intervalIntegrable_mul_log (by fun_prop))).div_const (Real.sqrt 2)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hF_iInt n)
  have hf_int : Integrable f μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf_iInt
  have h_pt : ∀ x ∈ Set.Ioc (0 : ℝ) 1, HasSum (fun n : ℕ ↦ F n x) (f x) := fun x hx ↦ by
    rcases hx.2.lt_or_eq with hx1 | rfl
    · have hser := (hasSum_choose_four_mul_one_sub_sq hx.1 hx1).mul_right (-x * Real.log x)
      have hrhs : Real.sqrt (1 + x) / (Real.sqrt 2 * x) * (-x * Real.log x) = f x := by
        dsimp [f]; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', hx.1.ne']
      rw [hrhs] at hser
      exact hser.congr_fun fun n ↦ by dsimp [F, c]; ring
    · simp [F, f, hasSum_zero]
  have h_ae_pt : ∀ᵐ x ∂μ, HasSum (fun n : ℕ ↦ F n x) (f x) :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall h_pt)
  have h_ae_bound : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖F n x‖ ≤ F n x := fun n ↦
    (ae_restrict_iff' measurableSet_Ioc).mpr <| Eventually.of_forall fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn n x hx)]
  have h_ae_sum : ∀ᵐ x ∂μ, Summable (fun n : ℕ ↦ F n x) :=
    h_ae_pt.mono fun _ hx ↦ hx.summable
  have h_tsum_int : Integrable (fun x : ℝ ↦ ∑' n : ℕ, F n x) μ :=
    hf_int.congr (h_ae_pt.mono fun _ hx ↦ hx.tsum_eq.symm)
  have hexch := MeasureTheory.hasSum_integral_of_dominated_convergence F
    (fun n ↦ (hF_int n).1) h_ae_bound h_ae_sum h_tsum_int h_ae_pt
  have hmul4 := hexch.mul_left 4
  have hterm : ∀ n : ℕ, 4 * (∫ x, F n x ∂μ) =
      c n * ((harmonic (n + 1) : ℝ) / (n + 1 : ℝ)) := fun n ↦ by
    have hi : (∫ x, F n x ∂μ) = ∫ x in (0 : ℝ)..1, F n x :=
      (intervalIntegral.integral_of_le zero_le_one).symm
    rw [hi]; dsimp [F]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg]
    have hint_n := integral_mul_one_sub_sq_pow_mul_log (v := n + 1) (Nat.succ_pos n)
    rw [Nat.add_sub_cancel] at hint_n
    rw [hint_n]; push_cast
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hn1]
  have hrhs : 4 * (∫ x, f x ∂μ) =
      80 / 9 - 32 * Real.sqrt 2 / 9 - 8 * Real.sqrt 2 / 3 * Real.log ((1 + Real.sqrt 2) / 2) := by
    have hi : (∫ x, f x ∂μ) = ∫ x in (0 : ℝ)..1, f x :=
      (intervalIntegral.integral_of_le zero_le_one).symm
    rw [hi]; dsimp [f]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_neg, integral_sqrt_one_add_mul_log]
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [hs2_ne]; ring_nf; rw [hs2_sq]; ring
  rw [hrhs] at hmul4
  exact hmul4.congr_fun fun n ↦ (hterm n).symm

/-- `tsum` form of `hasSum_choose_four_mul_harmonic_succ`. -/
theorem tsum_choose_four_mul_harmonic_succ :
    (∑' n : ℕ,
        ((4 * n).choose (2 * n) : ℝ) / 2 ^ (4 * n) * ((harmonic (n + 1) : ℝ) / (n + 1 : ℝ))) =
      80 / 9 - 32 * Real.sqrt 2 / 9 - 8 * Real.sqrt 2 / 3 * Real.log ((1 + Real.sqrt 2) / 2) :=
  hasSum_choose_four_mul_harmonic_succ.tsum_eq

end Papers.arxiv_2505_11575

end
