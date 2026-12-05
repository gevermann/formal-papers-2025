module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Volkov, Oleksandr Volkov, Nataliia
   Voinalovych, "Mixed exponential statistical structures and their approximation operators",
   arXiv:2512.07870, https://arxiv.org/abs/2512.07870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2512_07870.PhillipsOperator

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# General Central-Moment Recurrence for Phillips-Type Structures (`arXiv:2512.07870`, Theorem 1)

Formalizes the auxiliary Taylor integration-by-parts identities and Theorem 1 (`theor1`,
`matstud__6_.tex:406-461`) giving the general central-moment recurrence for a Phillips-type
statistical structure whose auxiliary covariance characteristic `h(t)` is a polynomial of
degree `r`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2512_07870

open scoped Topology Interval

public section

private theorem probDeriv_eq_zero_of_forall_prob_eq_zero_m (B : StatisticalStructureB)
    {n k : ℕ} {x : ℝ} (hn : 1 ≤ n) (hx : x ∈ B.domain) (h0 : ∀ y ∈ B.domain, B.prob n k y = 0) :
    B.probDeriv n k x = 0 := by
  have hev : (fun y ↦ B.prob n k y) =ᶠ[nhds x] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [B.domain_open.mem_nhds hx] with y hy; exact h0 y hy
  exact ((B.hasDerivAt_prob hn hx).congr_of_eventuallyEq hev.symm).unique
    (hasDerivAt_const x (0 : ℝ))

private theorem integral_sum_range_eq_m {r : ℕ} (g : ℕ → ℝ → ℝ)
    (hg : ∀ i ∈ Finset.range r, MeasureTheory.Integrable (g i)) :
    (∫ t : ℝ, ∑ i ∈ Finset.range r, g i t) = ∑ i ∈ Finset.range r, ∫ t : ℝ, g i t := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hg_prev : ∀ i ∈ Finset.range r, MeasureTheory.Integrable (g i) := fun i hi ↦
      hg i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    have hint_prev : MeasureTheory.Integrable (fun t : ℝ ↦ ∑ i ∈ Finset.range r, g i t) := by
      clear ih hg
      induction r with
      | zero => simp
      | succ r' ihr =>
        have h1 := ihr fun i hi ↦ hg_prev i
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
        refine (h1.add (hg_prev r' (Finset.self_mem_range_succ r'))).congr
          (Filter.Eventually.of_forall fun t ↦ ?_)
        simp [Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ]
    rw [MeasureTheory.integral_add hint_prev (hg r (Finset.self_mem_range_succ r)), ih hg_prev]

private theorem intervalIntegral_sum_range_eq_m {a b : ℝ} {r : ℕ} (g : ℕ → ℝ → ℝ)
    (hg : ∀ i ∈ Finset.range r, IntervalIntegrable (g i) MeasureTheory.volume a b) :
    (∫ t in a..b, ∑ i ∈ Finset.range r, g i t) = ∑ i ∈ Finset.range r, ∫ t in a..b, g i t := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hg_prev : ∀ i ∈ Finset.range r, IntervalIntegrable (g i) MeasureTheory.volume a b :=
      fun i hi ↦ hg i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    have hadd := intervalIntegral.integral_add (IntervalIntegrable.sum _ hg_prev)
      (hg r (Finset.self_mem_range_succ r))
    simp only [Finset.sum_apply] at hadd
    simp_rw [Finset.sum_range_succ]
    rw [hadd, ih hg_prev]

private theorem poly_eval_eq_sum_taylor (f : Polynomial ℝ) {r : ℕ} (hr : f.natDegree ≤ r)
    (x t : ℝ) :
    f.eval t = ∑ i ∈ Finset.range (r + 1),
      ((Polynomial.derivative^[i] f).eval x / (i.factorial : ℝ)) * (t - x) ^ i := by
  have hsum := congrArg (fun p : Polynomial ℝ ↦ p.eval t) (Polynomial.sum_taylor_eq f x)
  have hcoeff : ∀ i : ℕ, (f.taylor x).coeff i =
      (Polynomial.derivative^[i] f).eval x / (i.factorial : ℝ) := by
    intro i
    have hfac : ((i.factorial : ℝ)) * (Polynomial.hasseDeriv i f).eval x =
        (Polynomial.derivative^[i] f).eval x := by
      have h1 := congrArg (fun p : Polynomial ℝ ↦ p.eval x)
        (congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := i)) f)
      simpa [Polynomial.smul_eq_C_mul] using h1
    rw [Polynomial.taylor_coeff, eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)),
      mul_comm]
    exact hfac
  have hdeg : (f.taylor x).natDegree ≤ r := by rwa [Polynomial.natDegree_taylor]
  rw [← hsum]
  simp only [Polynomial.eval_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X]
  rw [← Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp i hi).trans hdeg)))
    (fun i _ hi ↦ by
      have hc0 : (f.taylor x).coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      have hder0 : (Polynomial.derivative^[i] f).eval x / (i.factorial : ℝ) = 0 := by
        rw [← hcoeff i, hc0]
      rw [hder0, zero_mul])]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff i]

/-- Auxiliary finite-interval Taylor integration-by-parts identity
(`arXiv:2512.07870`, Section 3, proof of Theorem 1). -/
theorem integral_Icc_poly_mul_deriv_mul_sub_pow (f : Polynomial ℝ) {r : ℕ} (hr : f.natDegree ≤ r)
    {a b : ℝ} (hab : a ≤ b) {p p' : ℝ → ℝ}
    (hp : ∀ t ∈ Set.Icc a b, HasDerivAt p (p' t) t)
    (hp' : ContinuousOn p' (Set.Icc a b))
    (ha : f.eval a * p a = 0) (hb : f.eval b * p b = 0)
    (m : ℕ) (x : ℝ) :
    ∫ t in a..b, f.eval t * p' t * (t - x) ^ m =
      - ∑ i ∈ Finset.range (r + 1),
        ((m + i : ℕ) : ℝ) * ((Polynomial.derivative^[i] f).eval x / (i.factorial : ℝ)) *
          ∫ t in a..b, p t * (t - x) ^ (m + i - 1) := by
  have hint_term : ∀ i ∈ Finset.range (r + 1), IntervalIntegrable
      (fun t : ℝ ↦ ((Polynomial.derivative^[i] f).eval x / (i.factorial : ℝ)) *
        (p' t * (t - x) ^ (m + i))) MeasureTheory.volume a b := by
    intro i _
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.mul (hp'.mul ((continuous_id.sub continuous_const).pow _).continuousOn)
  have hfun : (fun t : ℝ ↦ f.eval t * p' t * (t - x) ^ m) =
      fun t ↦ ∑ i ∈ Finset.range (r + 1),
        ((Polynomial.derivative^[i] f).eval x / (i.factorial : ℝ)) *
          (p' t * (t - x) ^ (m + i)) := by
    ext t
    rw [poly_eval_eq_sum_taylor f hr x t, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring
  rw [hfun, intervalIntegral_sum_range_eq_m _ hint_term]
  have hibp_each : ∀ i ∈ Finset.range (r + 1),
      (∫ t in a..b, ((Polynomial.derivative^[i] f).eval x / (i.factorial : ℝ)) *
        (p' t * (t - x) ^ (m + i))) =
      ((Polynomial.derivative^[i] f).eval x / (i.factorial : ℝ)) *
        (p b * (b - x) ^ (m + i) - p a * (a - x) ^ (m + i)) -
        ((m + i : ℕ) : ℝ) * ((Polynomial.derivative^[i] f).eval x / (i.factorial : ℝ)) *
          ∫ t in a..b, p t * (t - x) ^ (m + i - 1) := by
    intro i _
    rw [intervalIntegral.integral_const_mul]
    have hp'_int : IntervalIntegrable p' MeasureTheory.volume a b :=
      ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hab])
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t ht ↦ by rw [Set.uIcc_of_le hab] at ht; exact hp t ht)
      (fun t _ ↦ ((hasDerivAt_id t).sub_const x).pow (m + i))
      hp'_int (Continuous.intervalIntegrable (by fun_prop) a b)
    simp only [id_eq, Pi.pow_apply] at hibp
    have hpow_int : (∫ t in a..b, p t * (((m + i : ℕ) : ℝ) * (t - x) ^ (m + i - 1) * 1)) =
        ((m + i : ℕ) : ℝ) * ∫ t in a..b, p t * (t - x) ^ (m + i - 1) := by
      have hfn2 : (fun t : ℝ ↦ p t * (((m + i : ℕ) : ℝ) * (t - x) ^ (m + i - 1) * 1)) =
          fun t ↦ ((m + i : ℕ) : ℝ) * (p t * (t - x) ^ (m + i - 1)) := by ext t; ring
      rw [hfn2, intervalIntegral.integral_const_mul]
    have hibp' : (∫ t in a..b, p' t * (t - x) ^ (m + i)) =
        p b * (b - x) ^ (m + i) - p a * (a - x) ^ (m + i) -
          ((m + i : ℕ) : ℝ) * ∫ t in a..b, p t * (t - x) ^ (m + i - 1) := by
      linarith [hibp, hpow_int]
    rw [hibp']; ring
  rw [Finset.sum_congr rfl hibp_each, Finset.sum_sub_distrib]
  have hbnd : (∑ i ∈ Finset.range (r + 1),
      ((Polynomial.derivative^[i] f).eval x / (i.factorial : ℝ)) *
        (p b * (b - x) ^ (m + i) - p a * (a - x) ^ (m + i))) = 0 := by
    have hsplit : (fun i : ℕ ↦
        ((Polynomial.derivative^[i] f).eval x / (i.factorial : ℝ)) *
          (p b * (b - x) ^ (m + i) - p a * (a - x) ^ (m + i))) =
        fun i ↦ ((((Polynomial.derivative^[i] f).eval x / (i.factorial : ℝ)) * (b - x) ^ i) *
          (p b * (b - x) ^ m)) -
          ((((Polynomial.derivative^[i] f).eval x / (i.factorial : ℝ)) * (a - x) ^ i) *
          (p a * (a - x) ^ m)) := by ext i; rw [pow_add, pow_add]; ring
    rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← poly_eval_eq_sum_taylor f hr x b, ← poly_eval_eq_sum_taylor f hr x a]
    calc f.eval b * (p b * (b - x) ^ m) - f.eval a * (p a * (a - x) ^ m)
        = (f.eval b * p b) * (b - x) ^ m - (f.eval a * p a) * (a - x) ^ m := by ring
      _ = 0 := by rw [hb, ha]; ring
  rw [hbnd, zero_sub]

/-- Structure-**H** Taylor integration-by-parts identity
(`arXiv:2512.07870`, Section 3, proof of Theorem 1). -/
theorem StatisticalStructureH.integral_covChar_mul_sub_pow_mul_densityDeriv
    (H : StatisticalStructureH) {Hpoly : Polynomial ℝ} {r : ℕ} (hr : Hpoly.natDegree ≤ r)
    (hcov : ∀ t ∈ H.support, H.covChar t = Hpoly.eval t)
    {n k : ℕ} (hn : H.minOrder ≤ n) (hk : H.validIndex n k) (m : ℕ)
    (hadm : H.momentAdmissible n (max (m + 1) (m + r - 1))) (z : ℝ) :
    ∫ t in interior H.support, H.covChar t * (t - z) ^ m * H.densityDeriv n k t =
      - ∑ i ∈ Finset.range (r + 1),
        (((m + i : ℕ) : ℝ) / (i.factorial : ℝ)) * (Polynomial.derivative^[i] Hpoly).eval z *
          ∫ t : ℝ, (t - z) ^ (m + i - 1) * H.density n k t := by
  let Q : Polynomial ℝ := (Polynomial.X - Polynomial.C z) ^ m
  have hQ_eval : ∀ t : ℝ, Q.eval t = (t - z) ^ m := fun t ↦ by simp [Q]
  have hQ_deg : Q.natDegree ≤ m := Polynomial.natDegree_pow_le.trans (by
    have h1 : (Polynomial.X - Polynomial.C z).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left m h1).trans (by omega))
  have hibp := H.integral_covChar_mul_poly_mul_densityDeriv hn hk Hpoly Q hcov
    (H.momentAdmissible_anti (by omega : Q.natDegree + 1 ≤ max (m + 1) (m + r - 1)) hadm)
  have hL : (∫ t in interior H.support, H.covChar t * (t - z) ^ m * H.densityDeriv n k t) =
      ∫ t in interior H.support, (Hpoly * Q).eval t * H.densityDeriv n k t := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_interior fun t ht ↦ ?_
    simp only [Polynomial.eval_mul, hQ_eval, hcov t (interior_subset ht)]
  have hderiv_taylor : ∀ t : ℝ,
      (Polynomial.derivative (Hpoly * Q)).eval t =
        ∑ i ∈ Finset.range (r + 1),
          (((m + i : ℕ) : ℝ) / (i.factorial : ℝ)) * (Polynomial.derivative^[i] Hpoly).eval z *
            (t - z) ^ (m + i - 1) := by
    intro t
    have hd : (Polynomial.derivative (Hpoly * Q)).eval t =
        (Polynomial.derivative Hpoly).eval t * (t - z) ^ m +
          Hpoly.eval t * ((m : ℝ) * (t - z) ^ (m - 1)) := by
      rw [Polynomial.derivative_mul]
      simp only [Q, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow]
    have hH'_t : (Polynomial.derivative Hpoly).eval t =
        ∑ i ∈ Finset.range r,
          ((Polynomial.derivative^[i + 1] Hpoly).eval z / (i.factorial : ℝ)) * (t - z) ^ i := by
      rcases r with _ | r'
      · rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hr)]; simp
      · have hdeg' : (Polynomial.derivative Hpoly).natDegree ≤ r' := by
          have := Polynomial.natDegree_derivative_le (p := Hpoly); omega
        rw [poly_eval_eq_sum_taylor (Polynomial.derivative Hpoly) hdeg' z t]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Function.iterate_succ_apply]
    rw [hd, poly_eval_eq_sum_taylor Hpoly hr z t, hH'_t, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_range_succ' (fun i ↦
        (((m + i : ℕ) : ℝ) / (i.factorial : ℝ)) * (Polynomial.derivative^[i] Hpoly).eval z *
          (t - z) ^ (m + i - 1)) r,
      Finset.sum_range_succ (fun i ↦
        ((Polynomial.derivative^[i] Hpoly).eval z / (i.factorial : ℝ)) * (t - z) ^ i *
          ((m : ℝ) * (t - z) ^ (m - 1))) r]
    have hterm_pair : ∀ k : ℕ,
        ((Polynomial.derivative^[k + 1] Hpoly).eval z / (k.factorial : ℝ)) * (t - z) ^ k *
          (t - z) ^ m +
        ((Polynomial.derivative^[k + 1] Hpoly).eval z / ((k + 1).factorial : ℝ)) *
          (t - z) ^ (k + 1) * ((m : ℝ) * (t - z) ^ (m - 1)) =
        (((m + (k + 1) : ℕ) : ℝ) / ((k + 1).factorial : ℝ)) *
          (Polynomial.derivative^[k + 1] Hpoly).eval z * (t - z) ^ (m + (k + 1) - 1) := by
      intro k
      have hfac : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        simp [Nat.factorial_succ]
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rcases m with _ | m'
      · simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add, Nat.add_sub_cancel,
          pow_zero, mul_one, hfac]
        field_simp [hkf, hk1]
      · have hp1 : (t - z) ^ k * (t - z) ^ (m' + 1) = (t - z) ^ (m' + (k + 1)) := by
          rw [← pow_add]; congr 1; omega
        have hp2 : (t - z) ^ (k + 1) * (((m' + 1 : ℕ) : ℝ) * (t - z) ^ m') =
            ((m' + 1 : ℕ) : ℝ) * (t - z) ^ (m' + (k + 1)) := by
          rw [mul_left_comm, ← pow_add]; congr 2; omega
        rw [Nat.succ_sub_one m', show m' + 1 + (k + 1) - 1 = m' + (k + 1) by omega,
          mul_assoc _ ((t - z) ^ k), hp1, mul_assoc _ ((t - z) ^ (k + 1)), hp2, hfac]
        field_simp [hkf, hk1]; push_cast; ring
    have h0_eq : (((m + 0 : ℕ) : ℝ) / ((0 : ℕ).factorial : ℝ)) *
        (Polynomial.derivative^[0] Hpoly).eval z * (t - z) ^ (m + 0 - 1) =
        ((Polynomial.derivative^[0] Hpoly).eval z / ((0 : ℕ).factorial : ℝ)) * (t - z) ^ 0 *
          ((m : ℝ) * (t - z) ^ (m - 1)) := by
      simp only [add_zero, Nat.factorial_zero, Nat.cast_one, div_one, Function.iterate_zero_apply,
        pow_zero, mul_one]; ring
    have htail_zero : ((Polynomial.derivative^[r + 1] Hpoly).eval z / (r.factorial : ℝ)) *
        (t - z) ^ r * (t - z) ^ m = 0 := by
      rw [Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hr)]; simp
    have hshift : (∑ i ∈ Finset.range r,
        ((Polynomial.derivative^[i] Hpoly).eval z / (i.factorial : ℝ)) * (t - z) ^ i *
          ((m : ℝ) * (t - z) ^ (m - 1))) +
        ((Polynomial.derivative^[r] Hpoly).eval z / (r.factorial : ℝ)) * (t - z) ^ r *
          ((m : ℝ) * (t - z) ^ (m - 1)) =
        ((Polynomial.derivative^[0] Hpoly).eval z / ((0 : ℕ).factorial : ℝ)) * (t - z) ^ 0 *
          ((m : ℝ) * (t - z) ^ (m - 1)) +
        ∑ k ∈ Finset.range r,
          ((Polynomial.derivative^[k + 1] Hpoly).eval z / ((k + 1).factorial : ℝ)) *
            (t - z) ^ (k + 1) * ((m : ℝ) * (t - z) ^ (m - 1)) := by
      rw [← Finset.sum_range_succ, Finset.sum_range_succ']; ring
    have hpair_sum : (∑ k ∈ Finset.range r,
        ((Polynomial.derivative^[k + 1] Hpoly).eval z / (k.factorial : ℝ)) * (t - z) ^ k *
          (t - z) ^ m) +
        (∑ k ∈ Finset.range r,
          ((Polynomial.derivative^[k + 1] Hpoly).eval z / ((k + 1).factorial : ℝ)) *
            (t - z) ^ (k + 1) * ((m : ℝ) * (t - z) ^ (m - 1))) =
        ∑ k ∈ Finset.range r,
          (((m + (k + 1) : ℕ) : ℝ) / ((k + 1).factorial : ℝ)) *
            (Polynomial.derivative^[k + 1] Hpoly).eval z * (t - z) ^ (m + (k + 1) - 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ hterm_pair k
    linarith [hshift, h0_eq, hpair_sum, htail_zero]
  have hR : (∫ t in interior H.support,
        (Polynomial.derivative (Hpoly * Q)).eval t * H.density n k t) =
      ∑ i ∈ Finset.range (r + 1),
        (((m + i : ℕ) : ℝ) / (i.factorial : ℝ)) * (Polynomial.derivative^[i] Hpoly).eval z *
          ∫ t : ℝ, (t - z) ^ (m + i - 1) * H.density n k t := by
    rw [H.setIntegral_interior_mul_density hn]
    have hfn : (fun t : ℝ ↦ (Polynomial.derivative (Hpoly * Q)).eval t * H.density n k t) =
        fun t ↦ ∑ i ∈ Finset.range (r + 1),
          (((m + i : ℕ) : ℝ) / (i.factorial : ℝ)) * (Polynomial.derivative^[i] Hpoly).eval z *
            ((t - z) ^ (m + i - 1) * H.density n k t) := by
      ext t; rw [hderiv_taylor t, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfn, integral_sum_range_eq_m _ fun i hi ↦ ?_]
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [MeasureTheory.integral_const_mul]
    · have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact (H.integrable_sub_pow_mul_density hn hk
        (H.momentAdmissible_anti (by omega : m + i - 1 ≤ max (m + 1) (m + r - 1)) hadm)
        z).const_mul _
  rw [hL, hibp, hR]

private theorem sub_mul_choose_eq_m (n j : ℕ) (hj : j ≤ n) :
    (n + 1 - j) * (n + 1).choose j = (n + 1) * n.choose j := by
  induction n generalizing j with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0; simp
  | succ n ih =>
    rcases j with _ | j'
    · simp
    · rcases eq_or_lt_of_le hj with h_eq | hlt
      · have hjn : j' = n := by omega
        subst hjn; simp
      · have hj' : j' ≤ n := by omega
        have hsub1 : n + 1 + 1 - (j' + 1) = n + 1 - j' := by omega
        have hsub2 : n + 1 - (j' + 1) + 1 = n + 1 - j' := by omega
        rw [hsub1, Nat.choose_succ_succ (n + 1) j', Nat.mul_add, ih j' hj']
        have h2 := ih (j' + 1) (by omega)
        have hadd : (n + 1 - j') * (n + 1).choose (j' + 1) =
            (n + 1 - (j' + 1)) * (n + 1).choose (j' + 1) + (n + 1).choose (j' + 1) := by
          rw [← hsub2, Nat.add_mul, one_mul]
        rw [hadd, h2, Nat.choose_succ_succ n j']; ring

private theorem integral_sub_pow_mul_density_eq_sum_m (H : StatisticalStructureH)
    {n k q : ℕ} (hnH : H.minOrder ≤ n) (hk : H.validIndex n k)
    (hadm : H.momentAdmissible n q) (z : ℝ) :
    (∫ t : ℝ, (t - z) ^ q * H.density n k t) =
      ∑ j ∈ Finset.range (q + 1),
        ((-z) ^ (q - j) * (Nat.choose q j : ℝ)) * ∫ t : ℝ, t ^ j * H.density n k t := by
  have hfn : (fun t : ℝ ↦ (t - z) ^ q * H.density n k t) =
      fun t ↦ ∑ j ∈ Finset.range (q + 1),
        ((-z) ^ (q - j) * (Nat.choose q j : ℝ)) * (t ^ j * H.density n k t) := by
    ext t; rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfn, integral_sum_range_eq_m _ fun j hj ↦
    (H.integrable_pow_mul_density hnH hk
      (H.momentAdmissible_anti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hadm)).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [MeasureTheory.integral_const_mul]

private theorem hasDerivAt_integral_sub_pow_mul_density_m (H : StatisticalStructureH)
    {n k m : ℕ} (hn : H.minOrder ≤ n) (hk : H.validIndex n k) (hm : H.momentAdmissible n m)
    {α : ℝ → ℝ} {α' x : ℝ} (hα : HasDerivAt α α' x) :
    HasDerivAt (fun y : ℝ ↦ ∫ t : ℝ, (t - α y) ^ m * H.density n k t)
      (-((m : ℝ) * α' * ∫ t : ℝ, (t - α x) ^ (m - 1) * H.density n k t)) x := by
  rcases m with _ | m'
  · simpa using hasDerivAt_const x (∫ t : ℝ, H.density n k t)
  · simp only [Nat.succ_sub_one]
    have hderiv_z : ∀ z : ℝ,
        HasDerivAt (fun w : ℝ ↦ ∑ j ∈ Finset.range (m' + 1 + 1),
          ((-w) ^ (m' + 1 - j) * (Nat.choose (m' + 1) j : ℝ)) * ∫ t : ℝ, t ^ j * H.density n k t)
          (-(((m' + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (m' + 1),
            ((-z) ^ (m' - j) * (Nat.choose m' j : ℝ)) *
              ∫ t : ℝ, t ^ j * H.density n k t)) z := by
      intro z
      have hterm : ∀ j ∈ Finset.range (m' + 1 + 1),
          HasDerivAt (fun w : ℝ ↦ ((-w) ^ (m' + 1 - j) * (Nat.choose (m' + 1) j : ℝ)) *
            ∫ t : ℝ, t ^ j * H.density n k t)
            ((-(((m' + 1 - j : ℕ) : ℝ) * (-z) ^ (m' + 1 - j - 1)) *
              (Nat.choose (m' + 1) j : ℝ)) * ∫ t : ℝ, t ^ j * H.density n k t) z := by
        intro j _
        have h1 : HasDerivAt (fun w : ℝ ↦ (-w) ^ (m' + 1 - j))
            (((m' + 1 - j : ℕ) : ℝ) * (-z) ^ (m' + 1 - j - 1) * (-1)) z :=
          (hasDerivAt_pow (m' + 1 - j) (-z)).comp z (hasDerivAt_id z).neg
        convert (h1.mul_const (Nat.choose (m' + 1) j : ℝ)).mul_const
          (∫ t : ℝ, t ^ j * H.density n k t) using 1; ring
      refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, neg_zero, zero_mul,
        zero_mul, add_zero, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hchoose : ((m' + 1 - j : ℕ) : ℝ) * (Nat.choose (m' + 1) j : ℝ) =
          ((m' + 1 : ℕ) : ℝ) * (Nat.choose m' j : ℝ) := by
        exact_mod_cast sub_mul_choose_eq_m m' j hjle
      rw [show m' + 1 - j - 1 = m' - j by omega]
      calc -(((m' + 1 - j : ℕ) : ℝ) * (-z) ^ (m' - j)) * (Nat.choose (m' + 1) j : ℝ) *
              ∫ t : ℝ, t ^ j * H.density n k t
          = -((((m' + 1 - j : ℕ) : ℝ) * (Nat.choose (m' + 1) j : ℝ)) * (-z) ^ (m' - j) *
              ∫ t : ℝ, t ^ j * H.density n k t) := by ring
        _ = -(((m' + 1 : ℕ) : ℝ) * (((-z) ^ (m' - j) * (Nat.choose m' j : ℝ)) *
              ∫ t : ℝ, t ^ j * H.density n k t)) := by rw [hchoose]; ring
    refine (((hderiv_z (α x)).comp x hα).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦
        integral_sub_pow_mul_density_eq_sum_m H hn hk hm (α y))).congr_deriv ?_
    rw [← integral_sub_pow_mul_density_eq_sum_m H hn hk
      (H.momentAdmissible_anti (Nat.le_succ m') hm) (α x)]; ring

/-- Derivative-supplied form of Theorem 1 (`arXiv:2512.07870`, Section 3, `theor1`). -/
theorem phillipsCentralMoment_rec_of_hasDerivAt
    (B : StatisticalStructureB) (H : StatisticalStructureH)
    {Hpoly : Polynomial ℝ} {r : ℕ} (hr : Hpoly.natDegree ≤ r)
    (hcov : ∀ t ∈ H.support, H.covChar t = Hpoly.eval t)
    {n m : ℕ} {α : ℝ → ℝ} {α' x : ℝ}
    (hnB : 1 ≤ n) (hnH : H.minOrder ≤ n)
    (hvalid : ∀ k, (∀ y ∈ B.domain, B.prob n k y = 0) ∨ H.validIndex n k)
    (hadm : H.momentAdmissible n (max (m + 1) (m + r - 1)))
    (hx : x ∈ B.domain)
    (hderiv_mom : HasDerivAt (phillipsCentralMoment B H α n m)
      (∑' k : ℕ, (B.probDeriv n k x * (∫ t : ℝ, (t - α x) ^ m * H.density n k t) -
        B.prob n k x * ((m : ℝ) * α' * ∫ t : ℝ, (t - α x) ^ (m - 1) * H.density n k t))) x)
    (hsum_deriv : Summable (fun k : ℕ ↦
      B.probDeriv n k x * ∫ t : ℝ, (t - α x) ^ m * H.density n k t))
    (hsum_prev : Summable (fun k : ℕ ↦
      B.prob n k x * ((m : ℝ) * α' * ∫ t : ℝ, (t - α x) ^ (m - 1) * H.density n k t)))
    (hsum_succ : Summable (fun k : ℕ ↦
      B.prob n k x * ∫ t : ℝ, (t - α x) ^ (m + 1) * H.density n k t))
    (hsum_curr : Summable (fun k : ℕ ↦
      B.prob n k x * ∫ t : ℝ, (t - α x) ^ m * H.density n k t))
    (hsum_range : ∀ i ∈ Finset.range (r + 1), Summable (fun k : ℕ ↦
      B.prob n k x * ∫ t : ℝ, (t - α x) ^ (m + i - 1) * H.density n k t)) :
    B.covChar x * (deriv (phillipsCentralMoment B H α n m) x +
        (m : ℝ) * α' * phillipsCentralMoment B H α n (m - 1) x) =
      (n : ℝ) * phillipsCentralMoment B H α n (m + 1) x +
        (n : ℝ) * (α x - x) * phillipsCentralMoment B H α n m x -
        ∑ i ∈ Finset.range (r + 1),
          (((m + i : ℕ) : ℝ) / (i.factorial : ℝ)) * (Polynomial.derivative^[i] Hpoly).eval (α x) *
            phillipsCentralMoment B H α n (m + i - 1) x := by
  have hvalid_x : ∀ k, B.prob n k x = 0 ∨ H.validIndex n k := fun k ↦
    (hvalid k).imp (fun h0 ↦ h0 x hx) id
  have h1 : B.covChar x * (deriv (phillipsCentralMoment B H α n m) x +
      (m : ℝ) * α' * phillipsCentralMoment B H α n (m - 1) x) =
      ∑' k : ℕ, (B.covChar x * B.probDeriv n k x) *
        ∫ t : ℝ, (t - α x) ^ m * H.density n k t := by
    have hprev_eq : (∑' k : ℕ,
        B.prob n k x * ((m : ℝ) * α' * ∫ t : ℝ, (t - α x) ^ (m - 1) * H.density n k t)) =
        (m : ℝ) * α' * phillipsCentralMoment B H α n (m - 1) x := by
      rw [phillipsCentralMoment_def, ← tsum_mul_left]
      exact tsum_congr fun k ↦ by ring
    have hderiv_val : deriv (phillipsCentralMoment B H α n m) x =
        (∑' k : ℕ, B.probDeriv n k x * (∫ t : ℝ, (t - α x) ^ m * H.density n k t)) -
          (m : ℝ) * α' * phillipsCentralMoment B H α n (m - 1) x := by
      rw [hderiv_mom.deriv, hsum_deriv.tsum_sub hsum_prev, hprev_eq]
    rw [hderiv_val, sub_add_cancel, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  have hterm_id : ∀ k : ℕ,
      (B.covChar x * B.probDeriv n k x) * ∫ t : ℝ, (t - α x) ^ m * H.density n k t =
      (n : ℝ) * (B.prob n k x * ∫ t : ℝ, (t - α x) ^ (m + 1) * H.density n k t) +
        (n : ℝ) * (α x - x) * (B.prob n k x * ∫ t : ℝ, (t - α x) ^ m * H.density n k t) -
        ∑ i ∈ Finset.range (r + 1),
          (((m + i : ℕ) : ℝ) / (i.factorial : ℝ)) * (Polynomial.derivative^[i] Hpoly).eval (α x) *
            (B.prob n k x * ∫ t : ℝ, (t - α x) ^ (m + i - 1) * H.density n k t) := by
    intro k
    rw [B.ode_eq hnB hx]
    rcases hvalid_x k with hp | hk
    · simp [hp]
    · have hi_m1 := H.integrable_sub_pow_mul_density hnH hk
        (H.momentAdmissible_anti (le_max_left _ _) hadm) (α x)
      have hi_m := H.integrable_sub_pow_mul_density hnH hk
        (H.momentAdmissible_anti (by omega : m ≤ max (m + 1) (m + r - 1)) hadm) (α x)
      have hint_ode : MeasureTheory.Integrable
          (fun t : ℝ ↦ ((k : ℝ) - (n : ℝ) * t) * ((t - α x) ^ m * H.density n k t)) := by
        have hfn2 : (fun t : ℝ ↦ ((k : ℝ) - (n : ℝ) * t) * ((t - α x) ^ m * H.density n k t)) =
            fun t ↦ (((k : ℝ) - (n : ℝ) * α x) * ((t - α x) ^ m * H.density n k t)) -
              (n : ℝ) * ((t - α x) ^ (m + 1) * H.density n k t) := by ext t; rw [pow_succ']; ring
        rw [hfn2]; exact (hi_m.const_mul _).sub (hi_m1.const_mul _)
      have hsplit_int : (∫ t : ℝ, ((k : ℝ) - (n : ℝ) * x) * ((t - α x) ^ m * H.density n k t)) =
          (∫ t : ℝ, ((k : ℝ) - (n : ℝ) * t) * ((t - α x) ^ m * H.density n k t)) +
            ((n : ℝ) * ∫ t : ℝ, (t - α x) ^ (m + 1) * H.density n k t) +
            ((n : ℝ) * (α x - x) * ∫ t : ℝ, (t - α x) ^ m * H.density n k t) := by
        have hfn : (fun t : ℝ ↦ ((k : ℝ) - (n : ℝ) * x) * ((t - α x) ^ m * H.density n k t)) =
            fun t ↦ (((k : ℝ) - (n : ℝ) * t) * ((t - α x) ^ m * H.density n k t) +
              (n : ℝ) * ((t - α x) ^ (m + 1) * H.density n k t)) +
              (n : ℝ) * (α x - x) * ((t - α x) ^ m * H.density n k t) := by
          ext t; rw [pow_succ']; ring
        have h12 := MeasureTheory.integral_add hint_ode (hi_m1.const_mul (n : ℝ))
        have h123 := MeasureTheory.integral_add (hint_ode.add (hi_m1.const_mul (n : ℝ)))
          (hi_m.const_mul ((n : ℝ) * (α x - x)))
        simp only [Pi.add_apply] at h12 h123
        rw [hfn, h123, h12, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      have hode_int : (∫ t : ℝ, ((k : ℝ) - (n : ℝ) * t) * ((t - α x) ^ m * H.density n k t)) =
          - ∑ i ∈ Finset.range (r + 1),
            (((m + i : ℕ) : ℝ) / (i.factorial : ℝ)) * (Polynomial.derivative^[i] Hpoly).eval (α x) *
              ∫ t : ℝ, (t - α x) ^ (m + i - 1) * H.density n k t := by
        have hfn : (fun t : ℝ ↦ ((k : ℝ) - (n : ℝ) * t) * ((t - α x) ^ m * H.density n k t)) =
            fun t ↦ (((k : ℝ) - (n : ℝ) * t) * (t - α x) ^ m) * H.density n k t := by ext t; ring
        rw [hfn, ← H.setIntegral_interior_mul_density hnH]
        have hcongr : (∫ t in interior H.support,
              (((k : ℝ) - (n : ℝ) * t) * (t - α x) ^ m) * H.density n k t) =
            ∫ t in interior H.support, H.covChar t * (t - α x) ^ m * H.densityDeriv n k t := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_interior fun t ht ↦ ?_
          calc (((k : ℝ) - (n : ℝ) * t) * (t - α x) ^ m) * H.density n k t
              = (t - α x) ^ m * (((k : ℝ) - (n : ℝ) * t) * H.density n k t) := by ring
            _ = (t - α x) ^ m * (H.covChar t * H.densityDeriv n k t) := by rw [H.ode_eq hnH ht]
            _ = H.covChar t * (t - α x) ^ m * H.densityDeriv n k t := by ring
        rw [hcongr, H.integral_covChar_mul_sub_pow_mul_densityDeriv hr hcov hnH hk m hadm (α x)]
      have hpull : B.prob n k x *
          ∫ t : ℝ, ((k : ℝ) - (n : ℝ) * x) * ((t - α x) ^ m * H.density n k t) =
          ((k : ℝ) - (n : ℝ) * x) * B.prob n k x * ∫ t : ℝ, (t - α x) ^ m * H.density n k t := by
        rw [MeasureTheory.integral_const_mul]; ring
      rw [← hpull, hsplit_int, hode_int, mul_add, mul_add, mul_neg, Finset.mul_sum]
      have hsum_neg : (∑ i ∈ Finset.range (r + 1),
          B.prob n k x * ((((m + i : ℕ) : ℝ) / (i.factorial : ℝ)) *
            (Polynomial.derivative^[i] Hpoly).eval (α x) *
            ∫ t : ℝ, (t - α x) ^ (m + i - 1) * H.density n k t)) =
          ∑ i ∈ Finset.range (r + 1),
            (((m + i : ℕ) : ℝ) / (i.factorial : ℝ)) *
              (Polynomial.derivative^[i] Hpoly).eval (α x) *
              (B.prob n k x * ∫ t : ℝ, (t - α x) ^ (m + i - 1) * H.density n k t) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_neg]; ring
  have hsum_tail : Summable (fun k : ℕ ↦ ∑ i ∈ Finset.range (r + 1),
      (((m + i : ℕ) : ℝ) / (i.factorial : ℝ)) * (Polynomial.derivative^[i] Hpoly).eval (α x) *
        (B.prob n k x * ∫ t : ℝ, (t - α x) ^ (m + i - 1) * H.density n k t)) :=
    summable_sum fun i hi ↦ (hsum_range i hi).mul_left _
  rw [h1, tsum_congr hterm_id,
    ((hsum_succ.mul_left (n : ℝ)).add (hsum_curr.mul_left ((n : ℝ) * (α x - x)))).tsum_sub
      hsum_tail,
    (hsum_succ.mul_left (n : ℝ)).tsum_add (hsum_curr.mul_left ((n : ℝ) * (α x - x))),
    tsum_mul_left, tsum_mul_left, Summable.tsum_finsetSum fun i hi ↦ (hsum_range i hi).mul_left _]
  simp only [tsum_mul_left, phillipsCentralMoment_def]

/-- Theorem 1 (`arXiv:2512.07870`, Section 3, `theor1`): general central-moment recurrence
for a Phillips-type structure whose auxiliary covariance characteristic `h(t)` is a polynomial
of degree `r`. -/
theorem phillipsCentralMoment_rec
    (B : StatisticalStructureB) (H : StatisticalStructureH)
    {Hpoly : Polynomial ℝ} {r : ℕ} (hr : Hpoly.natDegree ≤ r)
    (hcov : ∀ t ∈ H.support, H.covChar t = Hpoly.eval t)
    {n m : ℕ} {α α' : ℝ → ℝ} {x δ : ℝ}
    (hnB : 1 ≤ n) (hnH : H.minOrder ≤ n)
    (hvalid : ∀ k, (∀ y ∈ B.domain, B.prob n k y = 0) ∨ H.validIndex n k)
    (hadm : H.momentAdmissible n (max (m + 1) (m + r - 1)))
    (hx : x ∈ B.domain) (hδ : 0 < δ) (hsub : Set.Ioo (x - δ) (x + δ) ⊆ B.domain)
    (hα : ∀ y ∈ Set.Ioo (x - δ) (x + δ), HasDerivAt α (α' y) y)
    {M : ℕ → ℝ} (hM : Summable M)
    (hbound_term : ∀ k : ℕ, ∀ y ∈ Set.Ioo (x - δ) (x + δ),
      |B.prob n k y * ∫ t : ℝ, (t - α y) ^ m * H.density n k t| ≤ M k)
    (hbound_deriv : ∀ k : ℕ, ∀ y ∈ Set.Ioo (x - δ) (x + δ),
      |B.probDeriv n k y * (∫ t : ℝ, (t - α y) ^ m * H.density n k t) -
        B.prob n k y * ((m : ℝ) * α' y * ∫ t : ℝ, (t - α y) ^ (m - 1) * H.density n k t)| ≤ M k)
    (hsum_succ : Summable (fun k : ℕ ↦
      B.prob n k x * ∫ t : ℝ, (t - α x) ^ (m + 1) * H.density n k t))
    (hsum_range : ∀ i ∈ Finset.range (r + 1), Summable (fun k : ℕ ↦
      B.prob n k x * ∫ t : ℝ, (t - α x) ^ (m + i - 1) * H.density n k t)) :
    B.covChar x * (deriv (phillipsCentralMoment B H α n m) x +
        (m : ℝ) * α' x * phillipsCentralMoment B H α n (m - 1) x) =
      (n : ℝ) * phillipsCentralMoment B H α n (m + 1) x +
        (n : ℝ) * (α x - x) * phillipsCentralMoment B H α n m x -
        ∑ i ∈ Finset.range (r + 1),
          (((m + i : ℕ) : ℝ) / (i.factorial : ℝ)) * (Polynomial.derivative^[i] Hpoly).eval (α x) *
            phillipsCentralMoment B H α n (m + i - 1) x := by
  have hx_mem : x ∈ Set.Ioo (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
  have hsum_curr : Summable (fun k : ℕ ↦
      B.prob n k x * ∫ t : ℝ, (t - α x) ^ m * H.density n k t) :=
    Summable.of_norm_bounded hM fun k ↦ by simpa [Real.norm_eq_abs] using hbound_term k x hx_mem
  have hsum_all_deriv : Summable (fun k : ℕ ↦
      B.probDeriv n k x * (∫ t : ℝ, (t - α x) ^ m * H.density n k t) -
        B.prob n k x * ((m : ℝ) * α' x * ∫ t : ℝ, (t - α x) ^ (m - 1) * H.density n k t)) :=
    Summable.of_norm_bounded hM fun k ↦ by simpa [Real.norm_eq_abs] using hbound_deriv k x hx_mem
  have hsum_prev : Summable (fun k : ℕ ↦
      B.prob n k x * ((m : ℝ) * α' x * ∫ t : ℝ, (t - α x) ^ (m - 1) * H.density n k t)) := by
    have h0 := (hsum_range 0 (Finset.mem_range.mpr (Nat.succ_pos r))).mul_left ((m : ℝ) * α' x)
    refine h0.congr fun k ↦ ?_
    simp only [add_zero]; ring
  have hsum_deriv : Summable (fun k : ℕ ↦
      B.probDeriv n k x * ∫ t : ℝ, (t - α x) ^ m * H.density n k t) :=
    (hsum_all_deriv.add hsum_prev).congr fun k ↦ by ring
  have hderiv_mom : HasDerivAt (phillipsCentralMoment B H α n m)
      (∑' k : ℕ, (B.probDeriv n k x * (∫ t : ℝ, (t - α x) ^ m * H.density n k t) -
        B.prob n k x * ((m : ℝ) * α' x * ∫ t : ℝ, (t - α x) ^ (m - 1) * H.density n k t))) x := by
    have hts := hasDerivAt_tsum_of_isPreconnected (g := fun k y ↦
        B.prob n k y * ∫ t : ℝ, (t - α y) ^ m * H.density n k t)
      (g' := fun k y ↦ B.probDeriv n k y * (∫ t : ℝ, (t - α y) ^ m * H.density n k t) -
        B.prob n k y * ((m : ℝ) * α' y * ∫ t : ℝ, (t - α y) ^ (m - 1) * H.density n k t))
      hM isOpen_Ioo (convex_Ioo _ _).isPreconnected
      (fun k y hy ↦ by
        rcases hvalid k with h0 | hk
        · have hpd : B.probDeriv n k y = 0 :=
            probDeriv_eq_zero_of_forall_prob_eq_zero_m B hnB (hsub hy) h0
          have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[nhds y]
              fun w : ℝ ↦ B.prob n k w * ∫ t : ℝ, (t - α w) ^ m * H.density n k t := by
            filter_upwards [isOpen_Ioo.mem_nhds hy] with w hw; simp [h0 w (hsub hw)]
          refine ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev.symm).congr_deriv ?_
          rw [h0 y (hsub hy), hpd]; ring
        · have hint_d := hasDerivAt_integral_sub_pow_mul_density_m H hnH hk
            (H.momentAdmissible_anti (by omega : m ≤ max (m + 1) (m + r - 1)) hadm) (hα y hy)
          refine ((B.hasDerivAt_prob hnB (hsub hy)).mul hint_d).congr_deriv ?_
          ring)
      (fun k y hy ↦ by
        rw [Real.norm_eq_abs]; exact hbound_deriv k y hy)
      hx_mem hsum_curr hx_mem
    exact hts.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ phillipsCentralMoment_def B H α n m y)
  exact phillipsCentralMoment_rec_of_hasDerivAt B H hr hcov hnB hnH hvalid hadm hx
    hderiv_mom hsum_deriv hsum_prev hsum_succ hsum_curr hsum_range

end

end Papers.arxiv_2512_07870
