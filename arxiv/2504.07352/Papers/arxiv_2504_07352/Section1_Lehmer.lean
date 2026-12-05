module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Interesting Deformed
   $q$-Series Involving The Central Fibonomial Coefficient", arXiv:2504.07352,
   https://arxiv.org/abs/2504.07352. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FibonacciPolynomial.Fibonomial
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Central
import TauCeti.Analysis.Analytic.Binomial

/-!
# Section 1: Classical Lehmer Series and Central Fibonomial Bridge

This module formalizes Section 1 of Ronald Orozco López, *Interesting Deformed $q$-Series Involving
The Central Fibonomial Coefficient* (`arXiv:2504.07352v1`), covering the eight classical Lehmer
series of type I and the central Fibonomial-to-$q$-binomial bridge.

## Main declarations

* `Papers.«arxiv-2504.07352».hasSum_centralBinom_div_two_mul_sub_one` and
  `Papers.«arxiv-2504.07352».tsum_centralBinom_div_two_mul_sub_one`: alternating binomial series for
  $-\sqrt{1 + x}$ on $|x| < 1$ (repairing the omitted leading minus sign in the source), together
  with `Papers.«arxiv-2504.07352».centralBinom_div_two_mul_sub_one_at_zero_ne_sqrt`.
* `Papers.«arxiv-2504.07352».hasSum_centralBinom_mul_pow` and
  `Papers.«arxiv-2504.07352».tsum_centralBinom_mul_pow`: generating series $(1 - 4x)^{-1/2}$ for
  central binomial coefficients on $|x| < 1/4$.
* `Papers.«arxiv-2504.07352».hasSum_centralBinom_div_add_one`,
  `Papers.«arxiv-2504.07352».tsum_centralBinom_div_add_one`,
  `Papers.«arxiv-2504.07352».hasSum_centralBinom_div_add_one_zero`,
  `Papers.«arxiv-2504.07352».tsum_centralBinom_div_add_one_zero`, and
  `Papers.«arxiv-2504.07352».hasSum_centralBinom_div_add_one_mul_pow_succ`: Catalan generating
  series $(1 - \sqrt{1 - 4x})/(2x)$ on $x \ne 0$, $|x| < 1/4$, and its value $1$ at $x = 0$.
* `Papers.«arxiv-2504.07352».hasSum_centralBinom_div_nat`,
  `Papers.«arxiv-2504.07352».tsum_centralBinom_div_nat`,
  `Papers.«arxiv-2504.07352».hasSum_centralBinom_succ_div_succ_of_abs_lt`,
  `Papers.«arxiv-2504.07352».hasSum_centralBinom_succ_div_succ`, and
  `Papers.«arxiv-2504.07352».tsum_centralBinom_succ_div_succ`: logarithmic central binomial series
  $2 \ln((1 - \sqrt{1 - 4x})/(2x))$ on $x \ne 0$, $|x| < 1/4$, together with its continuous
  extension $2 \ln(2/(1 + \sqrt{1 - 4x}))$ on $|x| < 1/4$.
* `Papers.«arxiv-2504.07352».hasSum_centralBinom_div_mul_add_one`,
  `Papers.«arxiv-2504.07352».mul_tsum_centralBinom_div_mul_add_one`,
  `Papers.«arxiv-2504.07352».tsum_centralBinom_div_mul_add_one`,
  `Papers.«arxiv-2504.07352».hasSum_centralBinom_div_mul_add_one_ite`, and
  `Papers.«arxiv-2504.07352».mul_tsum_centralBinom_div_mul_add_one_ite`: repaired series for
  $x \sum_{n \ge 1} \binom{2n}{n} \frac{x^n}{n(n+1)}$ with coefficient $1 - \ln 4$ (in place of
  $\ln 4 - 1$ in the source), together with
  `Papers.«arxiv-2504.07352».centralBinom_div_mul_add_one_ne_paper`.
* `Papers.«arxiv-2504.07352».hasSum_nat_mul_centralBinom`,
  `Papers.«arxiv-2504.07352».tsum_nat_mul_centralBinom`,
  `Papers.«arxiv-2504.07352».hasSum_succ_mul_centralBinom_succ`, and
  `Papers.«arxiv-2504.07352».tsum_succ_mul_centralBinom_succ`: first derivative moment series
  $2x (1 - 4x)^{-3/2}$ on $|x| < 1/4$.
* `Papers.«arxiv-2504.07352».hasSum_nat_sq_mul_centralBinom`,
  `Papers.«arxiv-2504.07352».tsum_nat_sq_mul_centralBinom`,
  `Papers.«arxiv-2504.07352».hasSum_succ_sq_mul_centralBinom_succ`, and
  `Papers.«arxiv-2504.07352».tsum_succ_sq_mul_centralBinom_succ`: second moment series
  $2x(2x + 1)(1 - 4x)^{-5/2}$ on $|x| < 1/4$.
* `Papers.«arxiv-2504.07352».hasSum_centralBinom_div_two_mul_add_one` and
  `Papers.«arxiv-2504.07352».tsum_centralBinom_div_two_mul_add_one`: arcsine series
  $\frac{1}{2} \arcsin(2x)$ on $|x| < 1/2$.
* `Papers.«arxiv-2504.07352».centralFibonomial_eq_pow_mul_qBinom`: central
  Fibonomial-to-$q$-binomial bridge
  $\left\{\begin{smallmatrix}2n\\n\end{smallmatrix}\right\}_{s,t} =
  \varphi_{s,t}^{n^2} \binom{2n}{n}_q$.

## Source correspondence

* `main.tex`, Section 1, Eq. (`eqn_iden1`) (L66, repaired):
  `hasSum_centralBinom_div_two_mul_sub_one`, `tsum_centralBinom_div_two_mul_sub_one`,
  `centralBinom_div_two_mul_sub_one_at_zero_ne_sqrt`.
* Section 1, Eq. (`eqn_iden2`) (L67): `hasSum_centralBinom_mul_pow`, `tsum_centralBinom_mul_pow`.
* Section 1, Eq. (`eqn_iden3`) (L68): `hasSum_centralBinom_div_add_one`,
  `tsum_centralBinom_div_add_one`, `hasSum_centralBinom_div_add_one_zero`,
  `tsum_centralBinom_div_add_one_zero`, `hasSum_centralBinom_div_add_one_mul_pow_succ`.
* Section 1, Eq. (`eqn_iden4`) (L69): `hasSum_centralBinom_div_nat`, `tsum_centralBinom_div_nat`,
  `hasSum_centralBinom_succ_div_succ`, `tsum_centralBinom_succ_div_succ`.
* Section 1, Eq. (`eqn_iden5`) (L70, repaired): `hasSum_centralBinom_div_mul_add_one`,
  `mul_tsum_centralBinom_div_mul_add_one`, `tsum_centralBinom_div_mul_add_one`,
  `hasSum_centralBinom_div_mul_add_one_ite`, `mul_tsum_centralBinom_div_mul_add_one_ite`,
  `centralBinom_div_mul_add_one_ne_paper`.
* Section 1, Eq. (`eqn_iden6`) (L71): `hasSum_nat_mul_centralBinom`, `tsum_nat_mul_centralBinom`,
  `hasSum_succ_mul_centralBinom_succ`, `tsum_succ_mul_centralBinom_succ`.
* Section 1, Eq. (`eqn_iden7`) (L72): `hasSum_nat_sq_mul_centralBinom`,
  `tsum_nat_sq_mul_centralBinom`, `hasSum_succ_sq_mul_centralBinom_succ`,
  `tsum_succ_sq_mul_centralBinom_succ`.
* Section 1, Eq. (`eqn_iden8`) (L73): `hasSum_centralBinom_div_two_mul_add_one`,
  `tsum_centralBinom_div_two_mul_add_one`.
* Section 1, central Fibonomial display (L82): `centralFibonomial_eq_pow_mul_qBinom`.
-/

@[expose] public section

namespace Papers.arxiv_2504_07352

open scoped Topology
open Filter Set

/-! ### Generalized binomial coefficients at 1/2 and derivative infrastructure -/

private lemma choose_succ_mul_eq (r : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * Ring.choose r (n + 1) = Ring.choose r n * (r - n) := by
  have hfac1 := Ring.descPochhammer_eq_factorial_smul_choose r (n + 1)
  have hfac0 := Ring.descPochhammer_eq_factorial_smul_choose r n
  rw [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_assoc] at hfac1
  rw [nsmul_eq_mul] at hfac0
  have hp : (descPochhammer ℤ (n + 1)).smeval r =
      (descPochhammer ℤ n).smeval r * (r - n) := by
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one]
  rw [hp, hfac0] at hfac1
  have hfn : ((n.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ hfn (by linear_combination -hfac1)

private lemma multichoose_succ_mul_eq (r : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * Ring.multichoose r (n + 1) = Ring.multichoose r n * (r + n) := by
  have hfac1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r (n + 1)
  have hfac0 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rw [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_assoc] at hfac1
  rw [nsmul_eq_mul] at hfac0
  have hp : (ascPochhammer ℕ (n + 1)).smeval r =
      (ascPochhammer ℕ n).smeval r * (r + n) := by
    rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
      Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one]
  rw [hp, ← hfac0] at hfac1
  have hfn : ((n.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ hfn (by linear_combination hfac1)

private lemma two_mul_nat_sub_one_ne_zero (n : ℕ) : 2 * (n : ℝ) - 1 ≠ 0 := by
  intro h
  have hnat : 2 * n = 1 := by
    exact_mod_cast (sub_eq_zero.mp h : (2 : ℝ) * (n : ℝ) = 1)
  omega

private lemma ring_choose_half_eq (n : ℕ) :
    Ring.choose (1 / 2 : ℝ) n =
      -((Nat.choose (2 * n) n : ℝ) * (-1 : ℝ) ^ n /
        ((2 : ℝ) ^ (2 * n) * (2 * (n : ℝ) - 1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2n1 : 2 * (n : ℝ) - 1 ≠ 0 := two_mul_nat_sub_one_ne_zero n
    have h2n1_pos : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have hcb : ((n : ℝ) + 1) * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hstep := choose_succ_mul_eq (1 / 2 : ℝ) n
    rw [ih] at hstep
    apply mul_left_cancel₀ hn1
    rw [hstep]
    push_cast
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add (2 : ℝ), pow_succ (-1 : ℝ) n,
      show 2 * ((n : ℝ) + 1) - 1 = 2 * (n : ℝ) + 1 by ring]
    calc
      -((Nat.choose (2 * n) n : ℝ) * (-1 : ℝ) ^ n / ((2 : ℝ) ^ (2 * n) * (2 * (n : ℝ) - 1))) *
          (1 / 2 - (n : ℝ))
        = (Nat.choose (2 * n) n : ℝ) * (-1 : ℝ) ^ n / (2 * (2 : ℝ) ^ (2 * n)) := by
          field_simp [h2n1]
          ring
      _ = ((2 * (2 * (n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ)) * (-1 : ℝ) ^ n) /
          ((2 : ℝ) ^ (2 * n) * 2 ^ 2 * (2 * (n : ℝ) + 1)) := by
          field_simp [h2n1_pos]
      _ = ((n : ℝ) + 1) * -((Nat.choose (2 * (n + 1)) (n + 1) : ℝ) * ((-1 : ℝ) ^ n * -1) /
          ((2 : ℝ) ^ (2 * n) * 2 ^ 2 * (2 * (n : ℝ) + 1))) := by
          rw [← hcb]
          ring

private lemma ring_multichoose_half_eq (n : ℕ) :
    Ring.multichoose (1 / 2 : ℝ) n = (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hcb : ((n : ℝ) + 1) * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hstep := multichoose_succ_mul_eq (1 / 2 : ℝ) n
    rw [ih] at hstep
    apply mul_left_cancel₀ hn1
    rw [hstep, pow_succ, ← mul_div_assoc, hcb]
    ring

private lemma exists_radius_lt_quarter {x : ℝ} (hx : |x| < 1 / 4) :
    ∃ r : ℝ, 0 < r ∧ |x| < r ∧ r < 1 / 4 ∧ 4 * r < 1 :=
  ⟨(|x| + 1 / 4) / 2, by positivity [abs_nonneg x], by linarith, by linarith, by linarith⟩

private lemma exists_radius_lt_half {x : ℝ} (hx : |x| < 1 / 2) :
    ∃ r : ℝ, 0 < r ∧ |x| < r ∧ r < 1 / 2 ∧ 4 * r ^ 2 < 1 :=
  ⟨(|x| + 1 / 2) / 2, by positivity [abs_nonneg x], by linarith, by linarith,
    by nlinarith [abs_nonneg x]⟩

private lemma norm_centralBinom_mul_pow_le {r y : ℝ} (hy : |y| ≤ r) (n : ℕ) :
    ‖(Nat.choose (2 * n) n : ℝ) * y ^ n‖ ≤ (4 * r) ^ n := by
  have hcb : (Nat.choose (2 * n) n : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast Nat.centralBinom_le_four_pow n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, mul_pow]
  exact mul_le_mul hcb (pow_le_pow_left₀ (abs_nonneg _) hy n) (pow_nonneg (abs_nonneg _) _)
    (by positivity)

private lemma norm_nat_pow_mul_centralBinom_mul_pow_sub_one_le {k : ℕ} (hk : 0 < k)
    {r y : ℝ} (hr0 : 0 < r) (hy : |y| ≤ r) (n : ℕ) :
    ‖(n : ℝ) ^ k * (Nat.choose (2 * n) n : ℝ) * y ^ (n - 1)‖ ≤
      r⁻¹ * ((n : ℝ) ^ k * (4 * r) ^ n) := by
  cases n with
  | zero =>
    simp [hk.ne']
  | succ m =>
    have hcb : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by
      exact_mod_cast Nat.centralBinom_le_four_pow (m + 1)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg _), abs_pow, Nat.add_sub_cancel]
    calc
      ((m + 1 : ℕ) : ℝ) ^ k * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) * |y| ^ m
        ≤ ((m + 1 : ℕ) : ℝ) ^ k * (4 : ℝ) ^ (m + 1) * r ^ m := by
          gcongr
      _ = r⁻¹ * (((m + 1 : ℕ) : ℝ) ^ k * (4 * r) ^ (m + 1)) := by
          rw [mul_pow, pow_succ r m]
          field_simp [hr0.ne']

private lemma hasSum_of_antideriv_Ioo {r x : ℝ} (hr : 0 < r) (hx : x ∈ Set.Ioo (-r) r)
    (g g' : ℕ → ℝ → ℝ) (F F' : ℝ → ℝ) {v : ℕ → ℝ}
    (hu : Summable v)
    (hg : ∀ n y, y ∈ Set.Ioo (-r) r → HasDerivAt (g n) (g' n y) y)
    (hbound : ∀ n y, y ∈ Set.Ioo (-r) r → ‖g' n y‖ ≤ v n)
    (hg0 : Summable fun n ↦ g n 0)
    (hF : ∀ y ∈ Set.Ioo (-r) r, HasDerivAt F (F' y) y)
    (hder : ∀ y ∈ Set.Ioo (-r) r, HasSum (fun n ↦ g' n y) (F' y))
    (h0 : (∑' n, g n 0) = F 0) :
    HasSum (fun n ↦ g n x) (F x) := by
  have hr0 : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hsum : ∀ y ∈ Set.Ioo (-r) r, Summable (fun n ↦ g n y) := fun y hy ↦
    summable_of_summable_hasDerivAt_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg
      hbound hr0 hg0 hy
  have hG : ∀ y ∈ Set.Ioo (-r) r, HasDerivAt (fun z ↦ ∑' n, g n z) (F' y) y := fun y hy ↦ by
    rw [← (hder y hy).tsum_eq]
    exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hbound hr0
      hg0 hy
  have heq : (Set.Ioo (-r) r).EqOn (fun z ↦ ∑' n, g n z) F :=
    isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
      (fun y hy ↦ (hG y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hF y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by rw [(hG y hy).deriv, (hF y hy).deriv]) hr0 h0
  simpa only [heq hx] using (hsum x hx).hasSum

private lemma hasSum_deriv_of_Ioo {r x : ℝ} (hr : 0 < r) (hx : x ∈ Set.Ioo (-r) r)
    (g g' : ℕ → ℝ → ℝ) (F : ℝ → ℝ) {f' : ℝ} {v : ℕ → ℝ}
    (hu : Summable v)
    (hg : ∀ n y, y ∈ Set.Ioo (-r) r → HasDerivAt (g n) (g' n y) y)
    (hbound : ∀ n y, y ∈ Set.Ioo (-r) r → ‖g' n y‖ ≤ v n)
    (hg0 : Summable fun n ↦ g n 0)
    (hF : HasDerivAt F f' x)
    (heq : ∀ y ∈ Set.Ioo (-r) r, (∑' n, g n y) = F y) :
    HasSum (fun n ↦ g' n x) f' := by
  have hr0 : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hG := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hbound hr0
    hg0 hx
  have hev : (fun z ↦ ∑' n, g n z) =ᶠ[𝓝 x] F :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) heq
  have hG' : HasDerivAt (fun z ↦ ∑' n, g n z) f' x := hF.congr_of_eventuallyEq hev
  rw [← hG.unique hG']
  exact (Summable.of_norm_bounded hu (hbound · x hx)).hasSum

private lemma sqrt_one_sub_four_mul_pos {y : ℝ} (hy : |y| < 1 / 4) :
    0 < Real.sqrt (1 - 4 * y) := by
  have h14y : 0 < 1 - 4 * y := by linarith [(abs_lt.mp hy).2]
  exact Real.sqrt_pos.mpr h14y

private lemma two_div_one_add_sqrt_eq {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1 / 4) :
    2 / (1 + Real.sqrt (1 - 4 * x)) = (1 - Real.sqrt (1 - 4 * x)) / (2 * x) := by
  set s := Real.sqrt (1 - 4 * x)
  have h14x : 0 ≤ 1 - 4 * x := by linarith [(abs_lt.mp hx).2]
  have hs_sq : s ^ 2 = 1 - 4 * x := Real.sq_sqrt h14x
  have h1s : 1 + s ≠ 0 := by positivity
  field_simp [hx0, h1s]
  nlinarith [hs_sq]

/-! ### Classical Lehmer series of type I -/

/-- Alternating central binomial series for $-\sqrt{1 + x}$ on $|x| < 1$. -/
theorem hasSum_centralBinom_div_two_mul_sub_one {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦
        (Nat.choose (2 * n) n : ℝ) * (-1 : ℝ) ^ n /
          ((2 : ℝ) ^ (2 * n) * (2 * (n : ℝ) - 1)) * x ^ n)
      (-Real.sqrt (1 + x)) := by
  have hmem : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one, Real.norm_eq_abs]
    exact hx
  have hbinom := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := 1 / 2)).hasSum_sub hmem
  rw [sub_zero, ← Real.sqrt_eq_rpow] at hbinom
  have hneg := hbinom.neg
  refine hneg.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const,
    Finset.card_fin]
  rw [ring_choose_half_eq n]
  ring

/-- `tsum` form of the alternating central binomial series for $-\sqrt{1 + x}$ on $|x| < 1$. -/
theorem tsum_centralBinom_div_two_mul_sub_one {x : ℝ} (hx : |x| < 1) :
    ∑' n : ℕ,
        (Nat.choose (2 * n) n : ℝ) * (-1 : ℝ) ^ n /
          ((2 : ℝ) ^ (2 * n) * (2 * (n : ℝ) - 1)) * x ^ n =
      -Real.sqrt (1 + x) :=
  (hasSum_centralBinom_div_two_mul_sub_one hx).tsum_eq

/-- Discrepancy witness for the omitted sign in the alternating central binomial series: at
$x = 0$ (which satisfies $|x| < 1$), the series evaluates to $-1 \ne 1 = \sqrt{1 + 0}$. -/
theorem centralBinom_div_two_mul_sub_one_at_zero_ne_sqrt :
    ∑' n : ℕ,
        (Nat.choose (2 * n) n : ℝ) * (-1 : ℝ) ^ n /
          ((2 : ℝ) ^ (2 * n) * (2 * (n : ℝ) - 1)) * (0 : ℝ) ^ n ≠
      Real.sqrt (1 + 0) := by
  rw [tsum_centralBinom_div_two_mul_sub_one (by norm_num)]
  norm_num

/-- Generating series $(1 - 4 x)^{-1/2}$ for the central binomial coefficients on $|x| < 1/4$. -/
theorem hasSum_centralBinom_mul_pow {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (Nat.choose (2 * n) n : ℝ) * x ^ n) (1 / Real.sqrt (1 - 4 * x)) := by
  have h4x : |4 * x| < 1 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    linarith
  have hsum := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (1 / 2 : ℝ)) h4x
  rw [← Real.sqrt_eq_rpow] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [ring_multichoose_half_eq n, mul_pow]
  have h4pow : ((4 : ℝ) ^ n) ≠ 0 := by positivity
  field_simp [h4pow]

/-- `tsum` form of the central binomial generating series on $|x| < 1/4$. -/
theorem tsum_centralBinom_mul_pow {x : ℝ} (hx : |x| < 1 / 4) :
    ∑' n : ℕ, (Nat.choose (2 * n) n : ℝ) * x ^ n = 1 / Real.sqrt (1 - 4 * x) :=
  (hasSum_centralBinom_mul_pow hx).tsum_eq

/-- Shifted Catalan generating series $\sum_{n=0}^{\infty} \frac{\binom{2n}{n}}{n+1} x^{n+1} =
(1 - \sqrt{1 - 4 x}) / 2$ valid for all $|x| < 1/4$. -/
theorem hasSum_centralBinom_div_add_one_mul_pow_succ {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (Nat.choose (2 * n) n : ℝ) / (n + 1 : ℝ) * x ^ (n + 1))
      ((1 - Real.sqrt (1 - 4 * x)) / 2) := by
  obtain ⟨r, hr0, hxr, hr4, h4r⟩ := exists_radius_lt_quarter hx
  have hu : Summable (fun n : ℕ ↦ (4 * r) ^ n) :=
    summable_geometric_of_lt_one (by positivity) h4r
  refine hasSum_of_antideriv_Ioo hr0 (abs_lt.mp hxr)
    (fun n y ↦ (Nat.choose (2 * n) n : ℝ) / (n + 1 : ℝ) * y ^ (n + 1))
    (fun n y ↦ (Nat.choose (2 * n) n : ℝ) * y ^ n)
    (fun y ↦ (1 - Real.sqrt (1 - 4 * y)) / 2)
    (fun y ↦ 1 / Real.sqrt (1 - 4 * y)) hu
    (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) ?_ (fun y hy ↦ ?_) (fun y hy ↦ ?_) ?_
  · have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    convert ((hasDerivAt_pow (n + 1) y).const_mul ((Nat.choose (2 * n) n : ℝ) / (n + 1 : ℝ)))
      using 1
    push_cast
    field_simp [hn1]
  · exact norm_centralBinom_mul_pow_le (abs_lt.mpr hy).le n
  · simp [summable_zero]
  · have hy4 : |y| < 1 / 4 := (abs_lt.mpr hy).trans hr4
    have h14y : 1 - 4 * y ≠ 0 := (by linarith [(abs_lt.mp hy4).2] : 0 < 1 - 4 * y).ne'
    have hs : Real.sqrt (1 - 4 * y) ≠ 0 := (sqrt_one_sub_four_mul_pos hy4).ne'
    have hsq := (((hasDerivAt_id y).const_mul 4).const_sub 1).sqrt h14y
    convert ((hasDerivAt_const y 1).sub hsq).div_const 2 using 1
    · ext z
      rfl
    · dsimp only [id_eq]
      field_simp [hs]
      ring
  · exact hasSum_centralBinom_mul_pow ((abs_lt.mpr hy).trans hr4)
  · simp

/-- Catalan generating series $\sum_{n=0}^{\infty} \frac{\binom{2n}{n}}{n+1} x^n =
(1 - \sqrt{1 - 4 x}) / (2 x)$ for $x \ne 0$ and $|x| < 1/4$. -/
theorem hasSum_centralBinom_div_add_one {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (Nat.choose (2 * n) n : ℝ) / (n + 1 : ℝ) * x ^ n)
      ((1 - Real.sqrt (1 - 4 * x)) / (2 * x)) := by
  have h := (hasSum_centralBinom_div_add_one_mul_pow_succ hx).mul_left x⁻¹
  convert h using 1
  · ext n
    rw [pow_succ']
    field_simp [hx0]
  · field_simp [hx0]

/-- `tsum` form of the Catalan generating series for $x \ne 0$ and $|x| < 1/4$. -/
theorem tsum_centralBinom_div_add_one {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1 / 4) :
    ∑' n : ℕ, (Nat.choose (2 * n) n : ℝ) / (n + 1 : ℝ) * x ^ n =
      (1 - Real.sqrt (1 - 4 * x)) / (2 * x) :=
  (hasSum_centralBinom_div_add_one hx0 hx).tsum_eq

/-- Value of the Catalan generating series at $x = 0$. -/
theorem hasSum_centralBinom_div_add_one_zero :
    HasSum (fun n : ℕ ↦ (Nat.choose (2 * n) n : ℝ) / (n + 1 : ℝ) * (0 : ℝ) ^ n) 1 := by
  convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
  ext n
  cases n <;> simp

/-- `tsum` value of the Catalan generating series at $x = 0$. -/
theorem tsum_centralBinom_div_add_one_zero :
    ∑' n : ℕ, (Nat.choose (2 * n) n : ℝ) / (n + 1 : ℝ) * (0 : ℝ) ^ n = 1 :=
  hasSum_centralBinom_div_add_one_zero.tsum_eq

/-- Continuous form of the logarithmic central binomial series:
$\sum_{n=0}^{\infty} \frac{\binom{2(n+1)}{n+1}}{n+1} x^{n+1} =
2 \ln\left(\frac{2}{1 + \sqrt{1 - 4 x}}\right)$ for all $|x| < 1/4$. -/
theorem hasSum_centralBinom_succ_div_succ_of_abs_lt {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum
      (fun n : ℕ ↦ (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / (n + 1 : ℝ) * x ^ (n + 1))
      (2 * Real.log (2 / (1 + Real.sqrt (1 - 4 * x)))) := by
  obtain ⟨r, hr0, hxr, hr4, h4r⟩ := exists_radius_lt_quarter hx
  have hu : Summable (fun n : ℕ ↦ 4 * (4 * r) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) h4r).mul_left 4
  refine hasSum_of_antideriv_Ioo hr0 (abs_lt.mp hxr)
    (fun n y ↦ (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / (n + 1 : ℝ) * y ^ (n + 1))
    (fun n y ↦ (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) * y ^ n)
    (fun y ↦ 2 * Real.log (2 / (1 + Real.sqrt (1 - 4 * y))))
    (fun y ↦ 4 / (Real.sqrt (1 - 4 * y) * (1 + Real.sqrt (1 - 4 * y)))) hu
    (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) ?_ (fun y hy ↦ ?_) (fun y hy ↦ ?_) ?_
  · have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    convert ((hasDerivAt_pow (n + 1) y).const_mul
      ((Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / (n + 1 : ℝ))) using 1
    push_cast
    field_simp [hn1]
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    have hcb : (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) ≤ (4 : ℝ) ^ (n + 1) := by
      exact_mod_cast Nat.centralBinom_le_four_pow (n + 1)
    have hyr : |y| ≤ r := (abs_lt.mpr hy).le
    calc
      (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) * |y| ^ n
        ≤ (4 : ℝ) ^ (n + 1) * r ^ n := by gcongr
      _ = 4 * (4 * r) ^ n := by rw [pow_succ', mul_pow]; ring
  · simp [summable_zero]
  · have hy4 : |y| < 1 / 4 := (abs_lt.mpr hy).trans hr4
    have h14y : 1 - 4 * y ≠ 0 := (by linarith [(abs_lt.mp hy4).2] : 0 < 1 - 4 * y).ne'
    have hs_pos : 0 < Real.sqrt (1 - 4 * y) := sqrt_one_sub_four_mul_pos hy4
    have h1s_pos : 0 < 1 + Real.sqrt (1 - 4 * y) := by positivity
    have hsq := (((hasDerivAt_id y).const_mul 4).const_sub 1).sqrt h14y
    have hden := hsq.const_add 1
    have hquo := (hasDerivAt_const y 2).div hden h1s_pos.ne'
    have hlog := hquo.log (div_pos two_pos h1s_pos).ne'
    convert hlog.const_mul 2 using 1
    · ext z
      rfl
    · dsimp only [Pi.div_apply, id_eq]
      field_simp [hs_pos.ne', h1s_pos.ne']
      ring
  · have hy4 : |y| < 1 / 4 := (abs_lt.mpr hy).trans hr4
    have hsum_all := hasSum_centralBinom_mul_pow hy4
    have hshift := (hasSum_nat_add_iff' 1).mpr hsum_all
    simp only [Finset.sum_range_one, mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      mul_one] at hshift
    by_cases hy0 : y = 0
    · subst hy0
      convert hasSum_ite_eq (0 : ℕ) (2 : ℝ) using 1
      · ext n
        cases n <;> simp
      · norm_num
    · have hmul := hshift.mul_left y⁻¹
      convert hmul using 1
      · ext n
        rw [Nat.add_comm n 1, pow_add, pow_one]
        field_simp [hy0]
      · set s := Real.sqrt (1 - 4 * y)
        have h14y : 0 ≤ 1 - 4 * y := by linarith [(abs_lt.mp hy4).2]
        have hs_sq : s ^ 2 = 1 - 4 * y := Real.sq_sqrt h14y
        have hs_pos : 0 < s := sqrt_one_sub_four_mul_pos hy4
        have h1s : 1 + s ≠ 0 := by positivity
        field_simp [hy0, hs_pos.ne', h1s]
        nlinarith [hs_sq]
  · norm_num

/-- Shifted logarithmic central binomial series for $x \ne 0$ and $|x| < 1/4$. -/
theorem hasSum_centralBinom_succ_div_succ {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1 / 4) :
    HasSum
      (fun n : ℕ ↦ (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / (n + 1 : ℝ) * x ^ (n + 1))
      (2 * Real.log ((1 - Real.sqrt (1 - 4 * x)) / (2 * x))) := by
  rw [← two_div_one_add_sqrt_eq hx0 hx]
  exact hasSum_centralBinom_succ_div_succ_of_abs_lt hx

/-- Shifted `tsum` form of the logarithmic central binomial series for $x \ne 0$ and
$|x| < 1/4$. -/
theorem tsum_centralBinom_succ_div_succ {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1 / 4) :
    ∑' n : ℕ, (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / (n + 1 : ℝ) * x ^ (n + 1) =
      2 * Real.log ((1 - Real.sqrt (1 - 4 * x)) / (2 * x)) :=
  (hasSum_centralBinom_succ_div_succ hx0 hx).tsum_eq

/-- Logarithmic central binomial series
$\sum_{n=1}^{\infty} \frac{\binom{2n}{n}}{n} x^n = 2 \ln\left(\frac{1 - \sqrt{1 - 4x}}{2x}\right)$
for $x \ne 0$ and $|x| < 1/4$. -/
theorem hasSum_centralBinom_div_nat {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1 / 4) :
    HasSum
      (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (Nat.choose (2 * n) n : ℝ) / n * x ^ n)
      (2 * Real.log ((1 - Real.sqrt (1 - 4 * x)) / (2 * x))) := by
  let f : ℕ → ℝ := fun n ↦
    if n = 0 then (0 : ℝ) else (Nat.choose (2 * n) n : ℝ) / n * x ^ n
  have hshift : HasSum (fun n : ℕ ↦ f (n + 1))
      (2 * Real.log ((1 - Real.sqrt (1 - 4 * x)) / (2 * x))) := by
    convert hasSum_centralBinom_succ_div_succ hx0 hx using 1
    ext n
    simp [f]
  simpa only [f, ↓reduceIte, zero_add] using hshift.zero_add

/-- `tsum` form of the logarithmic central binomial series for $x \ne 0$ and $|x| < 1/4$. -/
theorem tsum_centralBinom_div_nat {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1 / 4) :
    ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (Nat.choose (2 * n) n : ℝ) / n * x ^ n) =
      2 * Real.log ((1 - Real.sqrt (1 - 4 * x)) / (2 * x)) :=
  (hasSum_centralBinom_div_nat hx0 hx).tsum_eq

private lemma hasSum_centralBinom_succ_div_mul_add_one {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1 / 4) :
    HasSum
      (fun n : ℕ ↦
        (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / ((n + 1 : ℝ) * (n + 2 : ℝ)) * x ^ (n + 1))
      (2 * Real.log ((1 - Real.sqrt (1 - 4 * x)) / (2 * x)) -
        ((1 - Real.sqrt (1 - 4 * x)) / (2 * x) - 1)) := by
  have h1 := hasSum_centralBinom_succ_div_succ hx0 hx
  have h2 := (hasSum_nat_add_iff' 1).mpr (hasSum_centralBinom_div_add_one hx0 hx)
  simp only [Finset.sum_range_one, mul_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
    zero_add, div_one, pow_zero, mul_one] at h2
  have hdiff := h1.sub h2
  refine hdiff.congr_fun fun n ↦ ?_
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp [hn1, hn2]
  ring

private lemma centralBinom_div_mul_add_one_rhs_eq {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1 / 4) :
    x * (2 * Real.log ((1 - Real.sqrt (1 - 4 * x)) / (2 * x)) -
        ((1 - Real.sqrt (1 - 4 * x)) / (2 * x) - 1)) =
      2 * x * Real.log ((1 - Real.sqrt (1 - 4 * x)) / x) + Real.sqrt (1 - 4 * x) / 2 +
        x * (1 - Real.log 4) - 1 / 2 := by
  have hpos : 0 < (1 - Real.sqrt (1 - 4 * x)) / (2 * x) := by
    rw [← two_div_one_add_sqrt_eq hx0 hx]
    have hs : 0 ≤ Real.sqrt (1 - 4 * x) := Real.sqrt_nonneg _
    positivity
  have harg : (1 - Real.sqrt (1 - 4 * x)) / x = 2 * ((1 - Real.sqrt (1 - 4 * x)) / (2 * x)) := by
    field_simp [hx0]
  have hlog2 : Real.log ((1 - Real.sqrt (1 - 4 * x)) / x) =
      Real.log 2 + Real.log ((1 - Real.sqrt (1 - 4 * x)) / (2 * x)) := by
    rw [harg, Real.log_mul (by norm_num) hpos.ne']
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  rw [hlog2, hlog4]
  field_simp [hx0]
  ring

/-- Repaired second-order Catalan-type central binomial series:
$x \sum_{n=1}^{\infty} \frac{\binom{2n}{n}}{n(n+1)} x^n =
2x \ln\left(\frac{1 - \sqrt{1 - 4x}}{x}\right) + \frac{\sqrt{1 - 4x}}{2} + x(1 - \ln 4) -
\frac{1}{2}$ for $x \ne 0$ and $|x| < 1/4$. -/
theorem hasSum_centralBinom_div_mul_add_one {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1 / 4) :
    HasSum
      (fun n : ℕ ↦
        x * ((Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / ((n + 1 : ℝ) * (n + 2 : ℝ)) *
          x ^ (n + 1)))
      (2 * x * Real.log ((1 - Real.sqrt (1 - 4 * x)) / x) + Real.sqrt (1 - 4 * x) / 2 +
        x * (1 - Real.log 4) - 1 / 2) := by
  rw [← centralBinom_div_mul_add_one_rhs_eq hx0 hx]
  exact (hasSum_centralBinom_succ_div_mul_add_one hx0 hx).mul_left x

/-- Factored `tsum` form of the repaired second-order Catalan-type central binomial series for
$x \ne 0$ and $|x| < 1/4$. -/
theorem mul_tsum_centralBinom_div_mul_add_one {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1 / 4) :
    x * ∑' n : ℕ,
        ((Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / ((n + 1 : ℝ) * (n + 2 : ℝ)) * x ^ (n + 1)) =
      2 * x * Real.log ((1 - Real.sqrt (1 - 4 * x)) / x) + Real.sqrt (1 - 4 * x) / 2 +
        x * (1 - Real.log 4) - 1 / 2 := by
  have hsum := (hasSum_centralBinom_succ_div_mul_add_one hx0 hx).tsum_eq
  simpa only [← hsum] using centralBinom_div_mul_add_one_rhs_eq hx0 hx

/-- `tsum` form of `hasSum_centralBinom_div_mul_add_one`. -/
theorem tsum_centralBinom_div_mul_add_one {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1 / 4) :
    ∑' n : ℕ,
        x * ((Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / ((n + 1 : ℝ) * (n + 2 : ℝ)) *
          x ^ (n + 1)) =
      2 * x * Real.log ((1 - Real.sqrt (1 - 4 * x)) / x) + Real.sqrt (1 - 4 * x) / 2 +
        x * (1 - Real.log 4) - 1 / 2 :=
  (hasSum_centralBinom_div_mul_add_one hx0 hx).tsum_eq

/-- Unshifted `if n = 0 then 0 else ...` `HasSum` form of the repaired second-order Catalan-type
central binomial series for $x \ne 0$ and $|x| < 1/4$. -/
theorem hasSum_centralBinom_div_mul_add_one_ite {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1 / 4) :
    HasSum
      (fun n : ℕ ↦
        if n = 0 then (0 : ℝ)
        else x * ((Nat.choose (2 * n) n : ℝ) / ((n : ℝ) * (n + 1 : ℝ)) * x ^ n))
      (2 * x * Real.log ((1 - Real.sqrt (1 - 4 * x)) / x) + Real.sqrt (1 - 4 * x) / 2 +
        x * (1 - Real.log 4) - 1 / 2) := by
  let f : ℕ → ℝ := fun n ↦
    if n = 0 then (0 : ℝ)
    else x * ((Nat.choose (2 * n) n : ℝ) / ((n : ℝ) * (n + 1 : ℝ)) * x ^ n)
  have hshift : HasSum (fun n : ℕ ↦ f (n + 1))
      (2 * x * Real.log ((1 - Real.sqrt (1 - 4 * x)) / x) + Real.sqrt (1 - 4 * x) / 2 +
        x * (1 - Real.log 4) - 1 / 2) := by
    convert hasSum_centralBinom_div_mul_add_one hx0 hx using 1
    ext n
    simp only [f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
      Nat.cast_one]
    ring_nf
  simpa only [f, ↓reduceIte, zero_add] using hshift.zero_add

/-- Unshifted `if n = 0 then 0 else ...` factored `tsum` form of the repaired second-order
Catalan-type central binomial series for $x \ne 0$ and $|x| < 1/4$. -/
theorem mul_tsum_centralBinom_div_mul_add_one_ite {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1 / 4) :
    x * ∑' n : ℕ,
        (if n = 0 then (0 : ℝ) else (Nat.choose (2 * n) n : ℝ) / ((n : ℝ) * (n + 1 : ℝ)) * x ^ n) =
      2 * x * Real.log ((1 - Real.sqrt (1 - 4 * x)) / x) + Real.sqrt (1 - 4 * x) / 2 +
        x * (1 - Real.log 4) - 1 / 2 := by
  have hsum := (hasSum_centralBinom_div_mul_add_one_ite hx0 hx).tsum_eq
  rw [← hsum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  split_ifs <;> simp

/-- Discrepancy witness for the sign of $x(\ln 4 - 1)$ in the second-order Catalan-type
central binomial series: for every nonzero $x$ with $|x| < 1/4$, the series disagrees with the
unrepaired expression containing $+ x(\ln 4 - 1)$. -/
theorem centralBinom_div_mul_add_one_ne_paper {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1 / 4) :
    x * ∑' n : ℕ,
        ((Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / ((n + 1 : ℝ) * (n + 2 : ℝ)) * x ^ (n + 1)) ≠
      2 * x * Real.log ((1 - Real.sqrt (1 - 4 * x)) / x) + Real.sqrt (1 - 4 * x) / 2 +
        x * (Real.log 4 - 1) - 1 / 2 := by
  rw [mul_tsum_centralBinom_div_mul_add_one hx0 hx]
  have hlog4 : 1 < Real.log 4 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans (by norm_num))
  intro heq
  have hdiff : x * (Real.log 4 - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h | h
  · exact hx0 h
  · linarith

/-- First moment central binomial series $\sum_{n=1}^{\infty} n \binom{2n}{n} x^n =
\frac{2x}{(1 - 4x)^{3/2}}$ for $|x| < 1/4$. -/
theorem hasSum_nat_mul_centralBinom {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (Nat.choose (2 * n) n : ℝ) * x ^ n)
      (2 * x / (1 - 4 * x) ^ ((3 : ℝ) / 2)) := by
  obtain ⟨r, hr0, hxr, hr4, h4r⟩ := exists_radius_lt_quarter hx
  have h4r_norm : ‖4 * r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact h4r
  have hu : Summable (fun n : ℕ ↦ r⁻¹ * ((n : ℝ) ^ 1 * (4 * r) ^ n)) :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 h4r_norm).mul_left r⁻¹
  have h14x : 0 < 1 - 4 * x := by linarith [(abs_lt.mp hx).2]
  have hF_deriv : HasDerivAt (fun y : ℝ ↦ (1 - 4 * y) ^ (-(1 / 2 : ℝ)))
      (2 / (1 - 4 * x) ^ ((3 : ℝ) / 2)) x := by
    have hpow := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl h14x.ne')).comp x
      (((hasDerivAt_id x).const_mul 4).const_sub 1)
    convert hpow using 1
    · ext z
      rfl
    · rw [show -(1 / 2 : ℝ) - 1 = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg h14x.le]
      ring
  have hderiv_sum := hasSum_deriv_of_Ioo hr0 (abs_lt.mp hxr)
    (fun n y ↦ (Nat.choose (2 * n) n : ℝ) * y ^ n)
    (fun n y ↦ (n : ℝ) * (Nat.choose (2 * n) n : ℝ) * y ^ (n - 1))
    (fun y ↦ (1 - 4 * y) ^ (-(1 / 2 : ℝ))) hu
    (fun n y _ ↦ by
      convert (hasDerivAt_pow n y).const_mul (Nat.choose (2 * n) n : ℝ) using 1
      ring)
    (fun n y hy ↦ by
      simpa only [pow_one] using
        norm_nat_pow_mul_centralBinom_mul_pow_sub_one_le zero_lt_one hr0 (abs_lt.mpr hy).le n)
    (by
      convert (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable using 1
      ext n
      cases n <;> simp)
    hF_deriv
    (fun y hy ↦ by
      have hy4 : |y| < 1 / 4 := (abs_lt.mpr hy).trans hr4
      have h14y : 0 ≤ 1 - 4 * y := by linarith [(abs_lt.mp hy4).2]
      rw [tsum_centralBinom_mul_pow hy4, Real.rpow_neg h14y, ← Real.sqrt_eq_rpow, one_div])
  have hmul := hderiv_sum.mul_left x
  convert hmul using 1
  · ext n
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, pow_succ]
      ring
  · ring

/-- `tsum` form of the first moment central binomial series for $|x| < 1/4$. -/
theorem tsum_nat_mul_centralBinom {x : ℝ} (hx : |x| < 1 / 4) :
    ∑' n : ℕ, (n : ℝ) * (Nat.choose (2 * n) n : ℝ) * x ^ n =
      2 * x / (1 - 4 * x) ^ ((3 : ℝ) / 2) :=
  (hasSum_nat_mul_centralBinom hx).tsum_eq

/-- Shifted first moment central binomial series for $|x| < 1/4$. -/
theorem hasSum_succ_mul_centralBinom_succ {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) * x ^ (n + 1))
      (2 * x / (1 - 4 * x) ^ ((3 : ℝ) / 2)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_nat_mul_centralBinom hx)
  simpa only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] using h

/-- Shifted `tsum` form of the first moment central binomial series for $|x| < 1/4$. -/
theorem tsum_succ_mul_centralBinom_succ {x : ℝ} (hx : |x| < 1 / 4) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) * x ^ (n + 1) =
      2 * x / (1 - 4 * x) ^ ((3 : ℝ) / 2) :=
  (hasSum_succ_mul_centralBinom_succ hx).tsum_eq

/-- Second moment central binomial series $\sum_{n=1}^{\infty} n^2 \binom{2n}{n} x^n =
\frac{2x(2x + 1)}{(1 - 4x)^{5/2}}$ for $|x| < 1/4$. -/
theorem hasSum_nat_sq_mul_centralBinom {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * (Nat.choose (2 * n) n : ℝ) * x ^ n)
      (2 * x * (2 * x + 1) / (1 - 4 * x) ^ ((5 : ℝ) / 2)) := by
  obtain ⟨r, hr0, hxr, hr4, h4r⟩ := exists_radius_lt_quarter hx
  have h4r_norm : ‖4 * r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact h4r
  have hu : Summable (fun n : ℕ ↦ r⁻¹ * ((n : ℝ) ^ 2 * (4 * r) ^ n)) :=
    (summable_pow_mul_geometric_of_norm_lt_one 2 h4r_norm).mul_left r⁻¹
  have h14x : 0 < 1 - 4 * x := by linarith [(abs_lt.mp hx).2]
  have hrpow_ne : (1 - 4 * x) ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h14x _).ne'
  have hF_deriv : HasDerivAt (fun y : ℝ ↦ 2 * y * (1 - 4 * y) ^ (-((3 : ℝ) / 2)))
      (2 * (2 * x + 1) / (1 - 4 * x) ^ ((5 : ℝ) / 2)) x := by
    have hpow := (Real.hasDerivAt_rpow_const (p := -((3 : ℝ) / 2)) (Or.inl h14x.ne')).comp x
      (((hasDerivAt_id x).const_mul 4).const_sub 1)
    have hprod := ((hasDerivAt_id x).const_mul 2).mul hpow
    have hsplit : ((1 - 4 * x) ^ ((3 : ℝ) / 2))⁻¹ =
        (1 - 4 * x) / (1 - 4 * x) ^ ((5 : ℝ) / 2) := by
      calc
        ((1 - 4 * x) ^ ((3 : ℝ) / 2))⁻¹
          = (1 - 4 * x) ^ (-((3 : ℝ) / 2)) := (Real.rpow_neg h14x.le _).symm
        _ = (1 - 4 * x) ^ ((1 : ℝ) + -((5 : ℝ) / 2)) := by norm_num
        _ = (1 - 4 * x) ^ (1 : ℝ) * (1 - 4 * x) ^ (-((5 : ℝ) / 2)) :=
            Real.rpow_add h14x 1 (-((5 : ℝ) / 2))
        _ = (1 - 4 * x) / (1 - 4 * x) ^ ((5 : ℝ) / 2) := by
            rw [Real.rpow_one, Real.rpow_neg h14x.le, ← div_eq_mul_inv]
    convert hprod using 1
    · ext z
      rfl
    · dsimp only [Function.comp_def, id_eq]
      rw [show -((3 : ℝ) / 2) - 1 = -((5 : ℝ) / 2) by norm_num]
      simp only [Real.rpow_neg h14x.le]
      rw [hsplit]
      field_simp [hrpow_ne]
      ring
  have hderiv_sum := hasSum_deriv_of_Ioo hr0 (abs_lt.mp hxr)
    (fun n y ↦ (n : ℝ) * (Nat.choose (2 * n) n : ℝ) * y ^ n)
    (fun n y ↦ (n : ℝ) ^ 2 * (Nat.choose (2 * n) n : ℝ) * y ^ (n - 1))
    (fun y ↦ 2 * y * (1 - 4 * y) ^ (-((3 : ℝ) / 2))) hu
    (fun n y _ ↦ by
      convert (hasDerivAt_pow n y).const_mul ((n : ℝ) * (Nat.choose (2 * n) n : ℝ)) using 1
      ring)
    (fun n y hy ↦
      norm_nat_pow_mul_centralBinom_mul_pow_sub_one_le two_pos hr0 (abs_lt.mpr hy).le n)
    (by
      have hs : Summable (fun _ : ℕ ↦ (0 : ℝ)) := summable_zero
      convert hs using 1
      ext n
      cases n <;> simp)
    hF_deriv
    (fun y hy ↦ by
      have hy4 : |y| < 1 / 4 := (abs_lt.mpr hy).trans hr4
      have h14y : 0 ≤ 1 - 4 * y := by linarith [(abs_lt.mp hy4).2]
      rw [tsum_nat_mul_centralBinom hy4, Real.rpow_neg h14y, div_eq_mul_inv])
  have hmul := hderiv_sum.mul_left x
  convert hmul using 1
  · ext n
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, pow_succ]
      ring
  · ring

/-- `tsum` form of the second moment central binomial series for $|x| < 1/4$. -/
theorem tsum_nat_sq_mul_centralBinom {x : ℝ} (hx : |x| < 1 / 4) :
    ∑' n : ℕ, (n : ℝ) ^ 2 * (Nat.choose (2 * n) n : ℝ) * x ^ n =
      2 * x * (2 * x + 1) / (1 - 4 * x) ^ ((5 : ℝ) / 2) :=
  (hasSum_nat_sq_mul_centralBinom hx).tsum_eq

/-- Shifted second moment central binomial series for $|x| < 1/4$. -/
theorem hasSum_succ_sq_mul_centralBinom_succ {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) * x ^ (n + 1))
      (2 * x * (2 * x + 1) / (1 - 4 * x) ^ ((5 : ℝ) / 2)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_nat_sq_mul_centralBinom hx)
  simpa only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, sub_zero] using h

/-- Shifted `tsum` form of the second moment central binomial series for $|x| < 1/4$. -/
theorem tsum_succ_sq_mul_centralBinom_succ {x : ℝ} (hx : |x| < 1 / 4) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) * x ^ (n + 1) =
      2 * x * (2 * x + 1) / (1 - 4 * x) ^ ((5 : ℝ) / 2) :=
  (hasSum_succ_sq_mul_centralBinom_succ hx).tsum_eq

/-- Arcsine central binomial series $\sum_{n=0}^{\infty} \frac{\binom{2n}{n}}{2n+1} x^{2n+1} =
\frac{1}{2} \arcsin(2x)$ for $|x| < 1/2$. -/
theorem hasSum_centralBinom_div_two_mul_add_one {x : ℝ} (hx : |x| < 1 / 2) :
    HasSum
      (fun n : ℕ ↦ (Nat.choose (2 * n) n : ℝ) / (2 * (n : ℝ) + 1) * x ^ (2 * n + 1))
      (Real.arcsin (2 * x) / 2) := by
  obtain ⟨r, hr0, hxr, hr2, h4r2⟩ := exists_radius_lt_half hx
  have hu : Summable (fun n : ℕ ↦ (4 * r ^ 2) ^ n) :=
    summable_geometric_of_lt_one (by positivity) h4r2
  refine hasSum_of_antideriv_Ioo hr0 (abs_lt.mp hxr)
    (fun n y ↦ (Nat.choose (2 * n) n : ℝ) / (2 * (n : ℝ) + 1) * y ^ (2 * n + 1))
    (fun n y ↦ (Nat.choose (2 * n) n : ℝ) * y ^ (2 * n))
    (fun y ↦ Real.arcsin (2 * y) / 2)
    (fun y ↦ 1 / Real.sqrt (1 - 4 * y ^ 2)) hu
    (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) ?_ (fun y hy ↦ ?_) (fun y hy ↦ ?_) ?_
  · have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    convert ((hasDerivAt_pow (2 * n + 1) y).const_mul
      ((Nat.choose (2 * n) n : ℝ) / (2 * (n : ℝ) + 1))) using 1
    push_cast
    field_simp [h2n1]
  · have hyr : |y| ≤ r := (abs_lt.mpr hy).le
    have hcb : (Nat.choose (2 * n) n : ℝ) ≤ (4 : ℝ) ^ n := by
      exact_mod_cast Nat.centralBinom_le_four_pow n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, pow_mul |y| 2 n]
    have hy2 : |y| ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hyr 2
    calc
      (Nat.choose (2 * n) n : ℝ) * (|y| ^ 2) ^ n
        ≤ (4 : ℝ) ^ n * (r ^ 2) ^ n := by gcongr
      _ = (4 * r ^ 2) ^ n := by rw [mul_pow]
  · simp [summable_zero]
  · have hy2 : |y| < 1 / 2 := (abs_lt.mpr hy).trans hr2
    have h2y_neg : 2 * y ≠ -1 := by linarith [(abs_lt.mp hy2).1]
    have h2y_pos : 2 * y ≠ 1 := by linarith [(abs_lt.mp hy2).2]
    have harcsin := (Real.hasDerivAt_arcsin h2y_neg h2y_pos).comp y ((hasDerivAt_id y).const_mul 2)
    convert harcsin.div_const 2 using 1
    · ext z
      rfl
    · rw [show (2 * y) ^ 2 = 4 * y ^ 2 by ring]
      ring
  · have hy2 : |y| < 1 / 2 := (abs_lt.mpr hy).trans hr2
    have hy_sq : |y ^ 2| < 1 / 4 := by
      rw [abs_sq]
      nlinarith [(abs_lt.mp hy2).1, (abs_lt.mp hy2).2]
    have hsum := hasSum_centralBinom_mul_pow hy_sq
    refine hsum.congr_fun fun n ↦ ?_
    rw [← pow_mul, mul_comm 2 n]
  · simp

/-- `tsum` form of the arcsine central binomial series for $|x| < 1/2$. -/
theorem tsum_centralBinom_div_two_mul_add_one {x : ℝ} (hx : |x| < 1 / 2) :
    ∑' n : ℕ, (Nat.choose (2 * n) n : ℝ) / (2 * (n : ℝ) + 1) * x ^ (2 * n + 1) =
      Real.arcsin (2 * x) / 2 :=
  (hasSum_centralBinom_div_two_mul_add_one hx).tsum_eq

/-! ### Central Fibonomial-to-$q$-binomial bridge -/

/-- Central Fibonomial-to-$q$-binomial bridge: for real $s > 0$ and $s^2 + 4 t > 0$,
$\left\{\begin{smallmatrix}2 n\\n\end{smallmatrix}\right\}_{s,t} =
\varphi_{s,t}^{n^2} \binom{2 n}{n}_q$ where $q = \varphi'_{s,t} / \varphi_{s,t}$. -/
theorem centralFibonomial_eq_pow_mul_qBinom {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t)
    (n : ℕ) :
    LucasSequence.fibonomial (s : ℂ) t (2 * n) n =
      LucasSequence.fibConst s t ^ (n ^ 2) *
        QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n :=
  LucasSequence.fibonomial_two_mul_self_eq_qBinom hs hdisc n

end Papers.arxiv_2504_07352

end
