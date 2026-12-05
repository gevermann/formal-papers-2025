module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sela Fried, Toufik Mansour, Mark Shattuck,
   "Counting k-ary words by number of adjacency differences of a prescribed size",
   arXiv:2504.03013, https://arxiv.org/abs/2504.03013. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03013.SetPartitionsEGFTheorem

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential Generating Function Examples for $a(a+s)$ on Set Partitions

This module completes Section 4 (Part 2) of `main.tex`
(`arXiv:2504.03013`), publicly re-exporting `SetPartitionsEGFCol` and `SetPartitionsEGFTheorem`,
and proving all three worked examples (`s = 2`, `s = 3`, `s = 4`, lines 450–482): the explicit
derivatives $\frac{d}{dx} Q(x, 1)$ and the closed-form formulas for the total number of occurrences
$q_n$ of $a(a+s)$ across all set partitions of $[n]$ in terms of Bell numbers, including
`\eqref{s=2Qxy}`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

/-! ## EGF coefficient helpers for Bell numbers and convolutions -/

private theorem totalPartitionAllAscDiff_le_mul_bell (n s : ℕ) :
    totalPartitionAllAscDiff n s ≤ n * n.bell := by
  rw [totalPartitionAllAscDiff_eq_sum, Nat.bell_eq_sum_stirlingSecond, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ totalPartitionAscDiff_le n k s

private theorem summable_bell_shift_mul_pow (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun m : ℕ ↦
      (((m + k).bell : ℝ) * ((m + k).factorial : ℝ) / (m.factorial : ℝ)) *
        R ^ m / ((m + k).factorial : ℝ) := by
  have hbase : Summable fun m : ℕ ↦
      ((m + k).bell : ℝ) * (2 ^ k * (R + 1)) ^ (m + k) / ((m + k).factorial : ℝ) :=
    (summable_nat_add_iff k).mpr (hasSum_bell_div_factorial (2 ^ k * (R + 1))).summable
  refine hbase.of_nonneg_of_le (fun m ↦ by positivity) fun m ↦ ?_
  have hfac_ratio : ((m + k).factorial : ℝ) / (m.factorial : ℝ) ≤ (2 ^ k : ℝ) ^ (m + k) := by
    have hnat : ∀ j : ℕ, (m + j).factorial ≤ m.factorial * (2 ^ j) ^ (m + j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show m + (j + 1) = (m + j) + 1 from by omega, Nat.factorial_succ]
        have hstep : m + j + 1 ≤ 2 ^ (m + j) := nat_add_one_le_two_pow (m + j)
        have hpow : 2 ^ (m + j) * (2 ^ j) ^ (m + j) ≤ (2 ^ (j + 1)) ^ (m + j + 1) := by
          rw [← mul_pow, ← pow_succ']
          exact Nat.pow_le_pow_right (by positivity) (by omega)
        calc
          (m + j + 1) * (m + j).factorial
              ≤ 2 ^ (m + j) * (m.factorial * (2 ^ j) ^ (m + j)) :=
                Nat.mul_le_mul hstep ih
          _ = m.factorial * (2 ^ (m + j) * (2 ^ j) ^ (m + j)) := by ring
          _ ≤ m.factorial * (2 ^ (j + 1)) ^ (m + j + 1) :=
                Nat.mul_le_mul_left _ hpow
    have hRnat : ((m + k).factorial : ℝ) ≤ (m.factorial : ℝ) * ((2 : ℝ) ^ k) ^ (m + k) := by
      exact_mod_cast hnat k
    have hmf : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    rw [div_le_iff₀ hmf]
    linarith
  have hR_le : R ^ m ≤ (R + 1) ^ (m + k) := by
    calc
      R ^ m ≤ (R + 1) ^ m := pow_le_pow_left₀ hR (by linarith) m
      _ ≤ (R + 1) ^ (m + k) := pow_le_pow_right₀ (by linarith) (Nat.le_add_right m k)
  rw [mul_pow]
  have hnum : ((m + k).bell : ℝ) * (((m + k).factorial : ℝ) / (m.factorial : ℝ)) * R ^ m ≤
      ((m + k).bell : ℝ) * ((2 ^ k : ℝ) ^ (m + k) * (R + 1) ^ (m + k)) := by
    have hb : (0 : ℝ) ≤ ((m + k).bell : ℝ) := by positivity
    have h1 : (((m + k).factorial : ℝ) / (m.factorial : ℝ)) * R ^ m ≤
        (2 ^ k : ℝ) ^ (m + k) * (R + 1) ^ (m + k) :=
      mul_le_mul hfac_ratio hR_le (by positivity) (by positivity)
    calc
      ((m + k).bell : ℝ) * (((m + k).factorial : ℝ) / (m.factorial : ℝ)) * R ^ m
          = ((m + k).bell : ℝ) * ((((m + k).factorial : ℝ) / (m.factorial : ℝ)) * R ^ m) := by ring
      _ ≤ ((m + k).bell : ℝ) * ((2 ^ k : ℝ) ^ (m + k) * (R + 1) ^ (m + k)) :=
            mul_le_mul_of_nonneg_left h1 hb
  have hfac_pos : (0 : ℝ) < ((m + k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hrew : ((m + k).bell : ℝ) * ((m + k).factorial : ℝ) / (m.factorial : ℝ) * R ^ m /
        ((m + k).factorial : ℝ) =
      ((m + k).bell : ℝ) * (((m + k).factorial : ℝ) / (m.factorial : ℝ)) * R ^ m /
        ((m + k).factorial : ℝ) := by ring
  rw [hrew]
  exact div_le_div_of_nonneg_right hnum hfac_pos.le

private theorem summable_bell_add_div_factorial (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun m : ℕ ↦ ((m + k).bell : ℝ) * R ^ m / (m.factorial : ℝ) := by
  refine (summable_bell_shift_mul_pow k hR).congr fun m ↦ ?_
  have hf : ((m + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hf]

private theorem hasSum_deriv_partEGF_one (s : ℕ) (x : ℝ) :
    HasSum (fun m : ℕ ↦ (totalPartitionAllAscDiff (m + 1) s : ℝ) * x ^ m / (m.factorial : ℝ))
      (deriv (fun r : ℝ ↦ partEGF s r 1) x) := by
  have hdom : ∀ R : ℝ, 0 ≤ R →
      Summable fun m : ℕ ↦
        |(totalPartitionAllAscDiff (m + 1) s : ℝ)| * R ^ m / (m.factorial : ℝ) := by
    intro R hR
    have hbase := summable_bell_add_div_factorial 1 (R := 2 * R) (by positivity)
    refine hbase.of_nonneg_of_le (fun m ↦ by positivity) fun m ↦ ?_
    rw [Nat.abs_cast, mul_pow]
    have hq : (totalPartitionAllAscDiff (m + 1) s : ℝ) ≤
        ((m + 1 : ℕ) : ℝ) * ((m + 1).bell : ℝ) := by
      exact_mod_cast totalPartitionAllAscDiff_le_mul_bell (m + 1) s
    have hm : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast nat_add_one_le_two_pow m
    have hnum : (totalPartitionAllAscDiff (m + 1) s : ℝ) * R ^ m ≤
        ((m + 1).bell : ℝ) * ((2 : ℝ) ^ m * R ^ m) := by
      calc
        (totalPartitionAllAscDiff (m + 1) s : ℝ) * R ^ m
            ≤ (((m + 1 : ℕ) : ℝ) * ((m + 1).bell : ℝ)) * R ^ m := by gcongr
        _ ≤ ((2 : ℝ) ^ m * ((m + 1).bell : ℝ)) * R ^ m := by gcongr
        _ = _ := by ring
    gcongr
  have hfun : (fun r : ℝ ↦ partEGF s r 1) =
      fun r : ℝ ↦ ∑' n : ℕ, (totalPartitionAllAscDiff n s : ℝ) * r ^ n / (n.factorial : ℝ) :=
    funext fun r ↦ partEGF_one_eq_tsum s r
  have hderiv := hasDerivAt_tsum_div_factorial
    (a := fun n ↦ (totalPartitionAllAscDiff n s : ℝ)) hdom x
  rw [← hfun] at hderiv
  rw [hderiv.deriv]
  exact ((hdom |x| (abs_nonneg x)).of_norm_bounded fun m ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]).hasSum

private theorem hasSum_bell_succ_div_factorial (x : ℝ) :
    HasSum (fun m : ℕ ↦ ((m + 1).bell : ℝ) * x ^ m / (m.factorial : ℝ))
      (Real.exp (Real.exp x + x - 1)) := by
  have hdom : ∀ R : ℝ, 0 ≤ R →
      Summable fun m : ℕ ↦ |((m + 1).bell : ℝ)| * R ^ m / (m.factorial : ℝ) := fun R hR ↦
    (summable_bell_add_div_factorial 1 hR).congr fun m ↦ by simp
  have hfun : (fun t : ℝ ↦ Real.exp (Real.exp t - 1)) =
      fun t : ℝ ↦ ∑' n : ℕ, (n.bell : ℝ) * t ^ n / (n.factorial : ℝ) :=
    funext fun t ↦ (hasSum_bell_div_factorial t).tsum_eq.symm
  have hd1 := hasDerivAt_tsum_div_factorial (a := fun n ↦ (n.bell : ℝ)) hdom x
  rw [← hfun] at hd1
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (Real.exp t - 1))
      (Real.exp (Real.exp x + x - 1)) x := by
    have h := ((Real.hasDerivAt_exp x).sub_const 1).exp
    refine h.congr_deriv ?_
    rw [← Real.exp_add]
    congr 1; ring
  rw [← hd1.unique hd2]
  exact ((hdom |x| (abs_nonneg x)).of_norm_bounded fun m ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]).hasSum

private theorem hasSum_bell_succ_succ_sub_div_factorial (x : ℝ) :
    HasSum (fun m : ℕ ↦ (((m + 2).bell : ℝ) - ((m + 1).bell : ℝ)) * x ^ m / (m.factorial : ℝ))
      (Real.exp (Real.exp x + 2 * x - 1)) := by
  have hdom : ∀ R : ℝ, 0 ≤ R →
      Summable fun m : ℕ ↦ |((m + 2).bell : ℝ)| * R ^ m / (m.factorial : ℝ) := fun R hR ↦
    (summable_bell_add_div_factorial 2 hR).congr fun m ↦ by simp
  have hfun : (fun t : ℝ ↦ Real.exp (Real.exp t + t - 1)) =
      fun t : ℝ ↦ ∑' n : ℕ, ((n + 1).bell : ℝ) * t ^ n / (n.factorial : ℝ) :=
    funext fun t ↦ (hasSum_bell_succ_div_factorial t).tsum_eq.symm
  have hd1 := hasDerivAt_tsum_div_factorial (a := fun n ↦ ((n + 1).bell : ℝ)) hdom x
  rw [← hfun] at hd1
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (Real.exp t + t - 1))
      (Real.exp (Real.exp x + 2 * x - 1) + Real.exp (Real.exp x + x - 1)) x := by
    have hadd : HasDerivAt (fun t : ℝ ↦ Real.exp t + t) (Real.exp x + 1) x :=
      (Real.hasDerivAt_exp x).add (hasDerivAt_id x)
    have h := (hadd.sub_const 1).exp
    refine h.congr_deriv ?_
    rw [mul_add, mul_one, ← Real.exp_add]
    congr 2; ring
  have h2 : HasSum (fun m : ℕ ↦ ((m + 2).bell : ℝ) * x ^ m / (m.factorial : ℝ))
      (Real.exp (Real.exp x + 2 * x - 1) + Real.exp (Real.exp x + x - 1)) := by
    rw [← hd1.unique hd2]
    exact ((hdom |x| (abs_nonneg x)).of_norm_bounded fun m ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]).hasSum
  have hsub := h2.sub (hasSum_bell_succ_div_factorial x)
  rw [add_sub_cancel_right] at hsub
  exact hsub.congr_fun fun m ↦ by ring

private theorem hasSum_x_mul_egf {a : ℕ → ℝ} {S x : ℝ}
    (ha : HasSum (fun n : ℕ ↦ a n * x ^ n / (n.factorial : ℝ)) S) :
    HasSum
      (fun n : ℕ ↦ (if n = 0 then (0 : ℝ) else (n : ℝ) * a (n - 1)) * x ^ n / (n.factorial : ℝ))
      (x * S) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, zero_div, sub_zero]
  refine (ha.mul_left x).congr_fun fun m ↦ ?_
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
    pow_succ, Nat.factorial_succ]
  push_cast
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm]

private theorem hasSum_integral_bell (x : ℝ) :
    HasSum (fun n : ℕ ↦ (if n = 0 then (0 : ℝ) else ((n - 1).bell : ℝ)) * x ^ n / (n.factorial : ℝ))
      (∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) := by
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else ((n - 1).bell : ℝ)
  let F : ℝ → ℝ := fun t ↦ ∑' n : ℕ, a n * t ^ n / (n.factorial : ℝ)
  have hdom : ∀ R : ℝ, 0 ≤ R → Summable fun n : ℕ ↦ |a (n + 1)| * R ^ n / (n.factorial : ℝ) := by
    intro R _
    exact (hasSum_bell_div_factorial R).summable.congr fun n ↦ by simp [a]
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (Real.exp (Real.exp t - 1)) t := by
    intro t
    have h := hasDerivAt_tsum_div_factorial hdom t
    refine h.congr_deriv ?_
    simpa [a] using (hasSum_bell_div_factorial t).tsum_eq
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    have h0 : ∀ n : ℕ, a n * (0 : ℝ) ^ n / (n.factorial : ℝ) = 0 := fun n ↦ by
      cases n with
      | zero => simp [a]
      | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
    simp [h0]
  have hint : (∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) = F x := by
    have hcont : Continuous fun t : ℝ ↦ Real.exp (Real.exp t - 1) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t)
      (hcont.intervalIntegrable 0 x), hF0, sub_zero]
  rw [hint]
  have hsum : Summable fun n : ℕ ↦ a n * x ^ n / (n.factorial : ℝ) := by
    rw [← summable_nat_add_iff 1]
    have h := (hasSum_bell_div_factorial |x|).summable.mul_right |x|
    refine Summable.of_norm_bounded h fun n ↦ ?_
    simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, pow_succ, Nat.factorial_succ]
    push_cast
    have hle : (n.factorial : ℝ) ≤ ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      have hpos : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
      nlinarith
    calc
      (n.bell : ℝ) * (|x| ^ n * |x|) / (((n : ℝ) + 1) * (n.factorial : ℝ))
          ≤ (n.bell : ℝ) * (|x| ^ n * |x|) / (n.factorial : ℝ) := by gcongr
      _ = (n.bell : ℝ) * |x| ^ n / (n.factorial : ℝ) * |x| := by ring
  exact hsum.hasSum

private theorem hasSum_exp_mul_const (c x : ℝ) :
    HasSum (fun n : ℕ ↦ c ^ n * x ^ n / (n.factorial : ℝ)) (Real.exp (c * x)) := by
  have h : HasSum (fun n : ℕ ↦ (c * x) ^ n / (n.factorial : ℝ)) (Real.exp (c * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (c * x)
  exact h.congr_fun fun n ↦ by rw [mul_pow]

private theorem hasSum_const_egf (d x : ℝ) :
    HasSum (fun n : ℕ ↦ (if n = 0 then d else 0) * x ^ n / (n.factorial : ℝ)) d := by
  have h := hasSum_ite_eq (0 : ℕ) d
  refine h.congr_fun fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn]

private theorem hasSum_exp_mul_integral_bell (c x : ℝ) :
    HasSum
      (fun n : ℕ ↦
        (∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * c ^ (n - j) * ((j - 1).bell : ℝ)) *
          x ^ n / (n.factorial : ℝ))
      (Real.exp (c * x) * ∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) := by
  let f : ℕ → ℝ := fun i ↦ c ^ i * x ^ i / (i.factorial : ℝ)
  let g : ℕ → ℝ := fun j ↦
    (if j = 0 then (0 : ℝ) else ((j - 1).bell : ℝ)) * x ^ j / (j.factorial : ℝ)
  have hf : HasSum f (Real.exp (c * x)) := hasSum_exp_mul_const c x
  have hg : HasSum g (∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) := hasSum_integral_bell x
  have hf_norm : Summable fun i ↦ ‖f i‖ := by
    have h := Real.summable_pow_div_factorial (|c| * |x|)
    refine h.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, Nat.abs_cast, mul_pow]
  have hg_norm : Summable fun j ↦ ‖g j‖ := by
    rw [← summable_nat_add_iff 1]
    have h := (hasSum_bell_div_factorial |x|).summable.mul_right |x|
    refine h.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    dsimp only [g]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, pow_succ, Nat.factorial_succ]
    push_cast
    have hle : (j.factorial : ℝ) ≤ ((j : ℝ) + 1) * (j.factorial : ℝ) := by
      have hpos : (0 : ℝ) ≤ (j.factorial : ℝ) := by positivity
      nlinarith
    calc
      (j.bell : ℝ) * (|x| ^ j * |x|) / (((j : ℝ) + 1) * (j.factorial : ℝ))
          ≤ (j.bell : ℝ) * (|x| ^ j * |x|) / (j.factorial : ℝ) := by gcongr
      _ = (j.bell : ℝ) * |x| ^ j / (j.factorial : ℝ) * |x| := by ring
  have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf.tsum_eq, hg.tsum_eq] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  -- Swap index `i ↦ n - j`
  have hswap : (∑ i ∈ Finset.range (n + 1), f i * g (n - i)) =
      ∑ j ∈ Finset.range (n + 1), f (n - j) * g j := by
    refine Finset.sum_bij (fun i _ ↦ n - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
      (fun j hj ↦ ⟨n - j, ?_, by rw [Finset.mem_range] at hj; omega⟩) (fun i hi ↦ ?_)
    · rw [Finset.mem_range] at hi ⊢; omega
    · rw [Finset.mem_range] at hi₁ hi₂; omega
    · rw [Finset.mem_range] at hj ⊢; omega
    · rw [Finset.mem_range] at hi
      rw [Nat.sub_sub_self (by omega)]
  rw [hswap]
  have hsub : (∑ j ∈ Finset.range (n + 1), f (n - j) * g j) =
      ∑ j ∈ Finset.Icc 1 n, f (n - j) * g j := by
    symm
    refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
    · simp only [Finset.mem_Icc] at hj
      exact Finset.mem_range.mpr (by omega)
    · simp only [Finset.mem_range] at hj
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      have hj0 : j = 0 := by omega
      subst hj0
      simp [g]
  rw [hsub, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  dsimp only [f, g]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  have hch := Nat.choose_mul_factorial_mul_factorial hj.2
  have hchR : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast hch
  have hpow : x ^ (n - j) * x ^ j = x ^ n := by rw [← pow_add, Nat.sub_add_cancel hj.2]
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnjf : ((n - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch0 : (n.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj.2).ne'
  symm
  calc
    c ^ (n - j) * x ^ (n - j) / ((n - j).factorial : ℝ) *
        (((j - 1).bell : ℝ) * x ^ j / (j.factorial : ℝ))
        = (c ^ (n - j) * ((j - 1).bell : ℝ) * (x ^ (n - j) * x ^ j)) /
            (((n - j).factorial : ℝ) * (j.factorial : ℝ)) := by ring
    _ = (c ^ (n - j) * ((j - 1).bell : ℝ) * x ^ n) /
          (((n - j).factorial : ℝ) * (j.factorial : ℝ)) := by rw [hpow]
    _ = (n.choose j : ℝ) * c ^ (n - j) * ((j - 1).bell : ℝ) * x ^ n / (n.factorial : ℝ) := by
          rw [← hchR]; field_simp [hch0, hjf, hnjf]

private theorem hasDerivAt_exp_exp_sub_one (u : ℝ) :
    HasDerivAt (fun w : ℝ ↦ Real.exp (Real.exp w - 1))
      (Real.exp (Real.exp u - 1) * Real.exp u) u := by
  simpa using ((Real.hasDerivAt_exp u).sub_const 1).exp

private theorem integral_exp_exp_sub_one_mul_sub {P Q : ℝ → ℝ} (C x : ℝ)
    (hQ : Continuous Q)
    (hanti : ∀ u : ℝ, HasDerivAt (fun w : ℝ ↦ P w * Real.exp (Real.exp w - 1))
      (Real.exp (Real.exp u - 1) * Q u) u) :
    (∫ u in (0 : ℝ)..x, Real.exp (Real.exp u - 1) * (Q u - C)) =
      P x * Real.exp (Real.exp x - 1) - P 0 -
        C * (∫ u in (0 : ℝ)..x, Real.exp (Real.exp u - 1)) := by
  have hcontQ : Continuous fun u : ℝ ↦ Real.exp (Real.exp u - 1) * Q u := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun u _ ↦ hanti u) (hcontQ.intervalIntegrable 0 x)
  simp only [Real.exp_zero, sub_self, mul_one] at hftc
  have hrew : (∫ u in (0 : ℝ)..x, Real.exp (Real.exp u - 1) * (Q u - C)) =
      (∫ u in (0 : ℝ)..x, Real.exp (Real.exp u - 1) * Q u) -
        (∫ u in (0 : ℝ)..x, C * Real.exp (Real.exp u - 1)) := by
    rw [← intervalIntegral.integral_sub (hcontQ.intervalIntegrable 0 x)
      ((by fun_prop : Continuous fun u : ℝ ↦ C * Real.exp (Real.exp u - 1)).intervalIntegrable 0 x)]
    refine intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [hrew, hftc, intervalIntegral.integral_const_mul]

/-! ## Example $s = 2$ (`main.tex`, lines 450–460) -/

/-- Derivative formula for $Q(x, 1)$ when $s = 2$ (`main.tex`, line 452). -/
theorem deriv_partEGF_two_one (x : ℝ) :
    deriv (fun r : ℝ ↦ partEGF 2 r 1) x =
      x * Real.exp (Real.exp x + x - 1) - (2 * x + 3) * Real.exp (Real.exp x - 1) +
        (Real.exp x + 2) * (∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) +
        Real.exp x + 2 := by
  rw [deriv_partEGF_eq (by omega : 2 ≤ 2) x 1]
  have hsub :
      (∫ t in (0 : ℝ)..x,
        Real.exp (1 * (Real.exp (x - t) - 1)) *
          (1 * Real.exp x * truncExp (2 - 1) ((Real.exp t - 1) * Real.exp (x - t) * 1) -
            ((2 : ℕ) : ℝ) * truncExp 2 ((Real.exp t - 1) * Real.exp (x - t) * 1))) =
      ∫ u in (0 : ℝ)..x,
        Real.exp (Real.exp u - 1) *
          ((-(Real.exp u) ^ 2 + (Real.exp x + 2) * Real.exp u) - (Real.exp x + 2)) := by
    have hcov := intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ ↦
        Real.exp (Real.exp u - 1) *
          ((-(Real.exp u) ^ 2 + (Real.exp x + 2) * Real.exp u) - (Real.exp x + 2)))
      (a := 0) (b := x) x
    rw [sub_self, sub_zero] at hcov
    rw [← hcov]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hexp : (Real.exp t - 1) * Real.exp (x - t) = Real.exp x - Real.exp (x - t) := by
      rw [sub_mul, one_mul, ← Real.exp_add, add_sub_cancel]
    simp only [one_mul, mul_one, truncExp_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial]
    rw [hexp]
    norm_num
    ring
  rw [hsub]
  have hint_eval := integral_exp_exp_sub_one_mul_sub
    (P := fun w ↦ Real.exp x + 3 - Real.exp w)
    (Q := fun u ↦ -(Real.exp u) ^ 2 + (Real.exp x + 2) * Real.exp u)
    (Real.exp x + 2) x (by fun_prop) (fun u ↦ by
      have h1 : HasDerivAt (fun w : ℝ ↦ Real.exp x + 3 - Real.exp w) (-Real.exp u) u := by
        have h : HasDerivAt (fun w : ℝ ↦ Real.exp x + 3 - Real.exp w) (0 - Real.exp u) u :=
          (hasDerivAt_const u (Real.exp x + 3)).sub (Real.hasDerivAt_exp u)
        exact h.congr_deriv (zero_sub _)
      exact (h1.mul (hasDerivAt_exp_exp_sub_one u)).congr_deriv (by ring))
  simp only [Real.exp_zero] at hint_eval
  rw [hint_eval]
  have hexp_add : Real.exp x * Real.exp (Real.exp x - 1) = Real.exp (Real.exp x + x - 1) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    (x * 1 * Real.exp x - ((2 : ℕ) : ℝ) * x) * Real.exp (1 * (Real.exp x - 1)) -
        ((Real.exp x + 3 - Real.exp x) * Real.exp (Real.exp x - 1) - (Real.exp x + 3 - 1) -
          (Real.exp x + 2) * ∫ u in (0 : ℝ)..x, Real.exp (Real.exp u - 1))
        = x * (Real.exp x * Real.exp (Real.exp x - 1)) -
            (2 * x + 3) * Real.exp (Real.exp x - 1) +
            (Real.exp x + 2) * (∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) +
            Real.exp x + 2 := by push_cast; ring
    _ = _ := by rw [hexp_add]

/-- Intermediate Bell-number formula for $q_n$ when $s = 2$ (`main.tex`, lines 454–455). -/
theorem totalPartitionAllAscDiff_two_step {n : ℕ} (hn : 2 ≤ n) :
    (totalPartitionAllAscDiff n 2 : ℤ) =
      1 + ((n : ℤ) - 4) * (n - 1).bell - (2 * (n : ℤ) - 4) * (n - 2).bell +
        ∑ j ∈ Finset.Icc 1 (n - 1), ((n - 1).choose j : ℤ) * (j - 1).bell := by
  let b : ℕ → ℝ := fun m ↦
    (if m = 0 then (0 : ℝ) else (m : ℝ) * ((m + 1 - 1).bell : ℝ)) -
      2 * (if m = 0 then (0 : ℝ) else (m : ℝ) * ((m - 1).bell : ℝ)) -
      3 * (m.bell : ℝ) +
      (∑ j ∈ Finset.Icc 1 m, (m.choose j : ℝ) * (1 : ℝ) ^ (m - j) * ((j - 1).bell : ℝ)) +
      2 * (if m = 0 then (0 : ℝ) else ((m - 1).bell : ℝ)) +
      (1 : ℝ) ^ m +
      (if m = 0 then (2 : ℝ) else 0)
  have hRHS : ∀ x : ℝ, HasSum (fun m : ℕ ↦ b m * x ^ m / (m.factorial : ℝ))
      (deriv (fun r : ℝ ↦ partEGF 2 r 1) x) := by
    intro x
    rw [deriv_partEGF_two_one x]
    have h1 := hasSum_x_mul_egf (hasSum_bell_succ_div_factorial x)
    have h2 := (hasSum_x_mul_egf (hasSum_bell_div_factorial x)).mul_left 2
    have h3 := (hasSum_bell_div_factorial x).mul_left 3
    have h4 := hasSum_exp_mul_integral_bell 1 x
    have h5 := (hasSum_integral_bell x).mul_left 2
    have h6 := hasSum_exp_mul_const 1 x
    have h7 := hasSum_const_egf 2 x
    have hall := (((((h1.sub h2).sub h3).add h4).add h5).add h6).add h7
    have hlim :
        x * Real.exp (Real.exp x + x - 1) - 2 * (x * Real.exp (Real.exp x - 1)) -
            3 * Real.exp (Real.exp x - 1) +
            Real.exp (1 * x) * (∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) +
            2 * (∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) +
            Real.exp (1 * x) + 2 =
        x * Real.exp (Real.exp x + x - 1) - (2 * x + 3) * Real.exp (Real.exp x - 1) +
          (Real.exp x + 2) * (∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) +
          Real.exp x + 2 := by
      simp only [one_mul]; ring
    rw [hlim] at hall
    refine hall.congr_fun fun m ↦ ?_
    dsimp only [b]
    have hidx : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    have hsub1 : ∀ k, k ≠ 0 → (k - 1 + 1) = k := fun k hk ↦ by omega
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [hm, ↓reduceIte, hidx, hsub1 m hm]; ring
  have hcoeff := egf_coeff_unique (fun x ↦ hasSum_deriv_partEGF_one 2 x) hRHS (n - 1)
  have hnm : n - 1 + 1 = n := by omega
  have hm0 : n - 1 ≠ 0 := by omega
  have hnm2 : n - 1 - 1 = n - 2 := by omega
  rw [hnm] at hcoeff
  dsimp only [b] at hcoeff
  simp only [hm0, ↓reduceIte, one_pow, mul_one, Nat.add_sub_cancel, hnm2, add_zero] at hcoeff
  have hR : ((totalPartitionAllAscDiff n 2 : ℤ) : ℝ) =
      (((1 + ((n : ℤ) - 4) * (n - 1).bell - (2 * (n : ℤ) - 4) * (n - 2).bell +
        ∑ j ∈ Finset.Icc 1 (n - 1), ((n - 1).choose j : ℤ) * (j - 1).bell : ℤ)) : ℝ) := by
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    push_cast
    rw [hcoeff, hn1]
    ring
  exact Int.cast_injective hR

/-- Bell-number binomial summation identity (`main.tex`, line 456):
$1 + \sum_{j=1}^{n-1} \binom{n-1}{j} B_{j-1} = \sum_{j=0}^{n-1} B_j$ for all $n \ge 1$. -/
theorem one_add_sum_choose_bell {n : ℕ} (hn : 1 ≤ n) :
    1 + ∑ j ∈ Finset.Icc 1 (n - 1), (n - 1).choose j * (j - 1).bell =
      ∑ j ∈ Finset.range n, j.bell := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [Nat.bell_zero]
  | succ m hm ih =>
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub, Finset.sum_range_succ, ← ih]
    have hm_eq : m = (m - 1) + 1 := by omega
    have hpascal :
        (∑ j ∈ Finset.Icc 1 m, m.choose j * (j - 1).bell) =
        (∑ j ∈ Finset.Icc 1 m, (m - 1).choose j * (j - 1).bell) +
          (∑ j ∈ Finset.Icc 1 m, (m - 1).choose (j - 1) * (j - 1).bell) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      have hj_eq : j = (j - 1) + 1 := by omega
      have hch : m.choose j = (m - 1).choose (j - 1) + (m - 1).choose j := by
        conv_lhs => rw [hm_eq, hj_eq]
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← hj_eq]
      rw [hch]
      ring
    have hpart1 :
        (∑ j ∈ Finset.Icc 1 m, (m - 1).choose j * (j - 1).bell) =
        ∑ j ∈ Finset.Icc 1 (m - 1), (m - 1).choose j * (j - 1).bell := by
      symm
      refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
      · simp only [Finset.mem_Icc] at hj ⊢; omega
      · simp only [Finset.mem_Icc] at hj hnot
        have hjm : j = m := by omega
        subst hjm
        rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    have hpart2 :
        (∑ j ∈ Finset.Icc 1 m, (m - 1).choose (j - 1) * (j - 1).bell) = m.bell := by
      have hbell := Nat.bell_succ (m - 1)
      rw [← hm_eq] at hbell
      rw [hbell]
      have hIic : Finset.Iic (m - 1) = Finset.range m := by
        ext i; simp only [Finset.mem_Iic, Finset.mem_range]; omega
      have hrange : (∑ i ≤ m - 1, (m - 1).choose i * (m - 1 - i).bell) =
          ∑ i ∈ Finset.range m, (m - 1).choose i * i.bell := by
        rw [hIic]
        refine Finset.sum_bij (fun i _ ↦ m - 1 - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
          (fun k hk ↦ ⟨m - 1 - k, ?_, by rw [Finset.mem_range] at hk; omega⟩) (fun i hi ↦ ?_)
        · rw [Finset.mem_range] at hi ⊢; omega
        · rw [Finset.mem_range] at hi₁ hi₂; omega
        · rw [Finset.mem_range] at hk ⊢; omega
        · rw [Finset.mem_range] at hi
          rw [Nat.choose_symm (by omega)]
      rw [hrange]
      refine Finset.sum_bij (fun j _ ↦ j - 1) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
        (fun k hk ↦ ⟨k + 1, ?_, Nat.add_sub_cancel k 1⟩) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_Icc] at hj
        exact Finset.mem_range.mpr (by omega)
      · simp only [Finset.mem_Icc] at hj₁ hj₂; omega
      · rw [Finset.mem_range] at hk
        simp only [Finset.mem_Icc]; omega
    rw [hpascal, hpart1, hpart2]
    omega

/-- Explicit Bell-number formula `\eqref{s=2Qxy}` for $q_n$ when $s = 2$ (`main.tex`, line 458):
$q_n = (n - 3) B_{n-1} - (2n - 5) B_{n-2} + \sum_{j=0}^{n-3} B_j$ for all $n \ge 2$. -/
theorem totalPartitionAllAscDiff_two_eq {n : ℕ} (hn : 2 ≤ n) :
    (totalPartitionAllAscDiff n 2 : ℤ) =
      ((n : ℤ) - 3) * (n - 1).bell - (2 * (n : ℤ) - 5) * (n - 2).bell +
        ∑ j ∈ Finset.range (n - 2), (j.bell : ℤ) := by
  rw [totalPartitionAllAscDiff_two_step hn]
  have hid : (1 : ℤ) + ∑ j ∈ Finset.Icc 1 (n - 1), ((n - 1).choose j : ℤ) * (j - 1).bell =
      ∑ j ∈ Finset.range n, (j.bell : ℤ) := by
    exact_mod_cast one_add_sum_choose_bell (by omega : 1 ≤ n)
  have hsplit : (∑ j ∈ Finset.range n, (j.bell : ℤ)) =
      (∑ j ∈ Finset.range (n - 2), (j.bell : ℤ)) + ((n - 2).bell : ℤ) + ((n - 1).bell : ℤ) := by
    have hn_eq : n = (n - 2) + 1 + 1 := by omega
    have hn1 : (n - 2) + 1 = n - 1 := by omega
    conv_lhs => rw [hn_eq, Finset.sum_range_succ, Finset.sum_range_succ, hn1]
  linarith

/-! ## Example $s = 3$ (`main.tex`, lines 462–470) -/

/-- Derivative formula for $Q(x, 1)$ when $s = 3$ (`main.tex`, lines 464–466). -/
theorem deriv_partEGF_three_one (x : ℝ) :
    deriv (fun r : ℝ ↦ partEGF 3 r 1) x =
      ((2 * x - 1) / 2) * Real.exp (Real.exp x + x - 1) -
        ((6 * x + 11) / 2) * Real.exp (Real.exp x - 1) +
        ((Real.exp (2 * x) + 4 * Real.exp x + 6) / 2) *
          (∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) +
        (1 / 2) * Real.exp (2 * x) + 2 * Real.exp x + 7 / 2 := by
  rw [deriv_partEGF_eq (by omega : 2 ≤ 3) x 1]
  let E : ℝ := Real.exp x
  have hsub :
      (∫ t in (0 : ℝ)..x,
        Real.exp (1 * (Real.exp (x - t) - 1)) *
          (1 * Real.exp x * truncExp (3 - 1) ((Real.exp t - 1) * Real.exp (x - t) * 1) -
            ((3 : ℕ) : ℝ) * truncExp 3 ((Real.exp t - 1) * Real.exp (x - t) * 1))) =
      (1 / 2) * ∫ u in (0 : ℝ)..x,
        Real.exp (Real.exp u - 1) *
          ((Real.exp u) ^ 3 - (2 * E + 3) * (Real.exp u) ^ 2 +
            (E ^ 2 + 4 * E + 6) * Real.exp u - (E ^ 2 + 4 * E + 6)) := by
    rw [← intervalIntegral.integral_const_mul]
    have hcov := intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ ↦
        (1 / 2) * (Real.exp (Real.exp u - 1) *
          ((Real.exp u) ^ 3 - (2 * E + 3) * (Real.exp u) ^ 2 +
            (E ^ 2 + 4 * E + 6) * Real.exp u - (E ^ 2 + 4 * E + 6))))
      (a := 0) (b := x) x
    rw [sub_self, sub_zero] at hcov
    rw [← hcov]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hexp : (Real.exp t - 1) * Real.exp (x - t) = E - Real.exp (x - t) := by
      dsimp only [E]
      rw [sub_mul, one_mul, ← Real.exp_add, add_sub_cancel]
    simp only [one_mul, mul_one, truncExp_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial]
    rw [hexp]
    dsimp only [E]
    norm_num
    ring
  rw [hsub]
  have hint_eval := integral_exp_exp_sub_one_mul_sub
    (P := fun w ↦ (Real.exp w) ^ 2 - (2 * E + 5) * Real.exp w + (E ^ 2 + 6 * E + 11))
    (Q := fun u ↦ (Real.exp u) ^ 3 - (2 * E + 3) * (Real.exp u) ^ 2 +
      (E ^ 2 + 4 * E + 6) * Real.exp u)
    (E ^ 2 + 4 * E + 6) x (by fun_prop) (fun u ↦ by
      have ha : HasDerivAt (fun w : ℝ ↦ (Real.exp w) ^ 2) (2 * Real.exp u * Real.exp u) u := by
        have h := (hasDerivAt_pow 2 (Real.exp u)).comp u (Real.hasDerivAt_exp u)
        refine h.congr_deriv ?_; norm_num
      have hb : HasDerivAt (fun w : ℝ ↦ (2 * E + 5) * Real.exp w) ((2 * E + 5) * Real.exp u) u :=
        (Real.hasDerivAt_exp u).const_mul (2 * E + 5)
      have h1 : HasDerivAt
          (fun w : ℝ ↦ (Real.exp w) ^ 2 - (2 * E + 5) * Real.exp w + (E ^ 2 + 6 * E + 11))
          (2 * Real.exp u * Real.exp u - (2 * E + 5) * Real.exp u) u := by
        simpa using (ha.sub hb).add_const (E ^ 2 + 6 * E + 11)
      exact (h1.mul (hasDerivAt_exp_exp_sub_one u)).congr_deriv (by ring))
  simp only [Real.exp_zero] at hint_eval
  rw [hint_eval]
  have hexp_add : Real.exp x * Real.exp (Real.exp x - 1) = Real.exp (Real.exp x + x - 1) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : E ^ 2 = Real.exp (2 * x) := by
    dsimp only [E]; rw [sq, ← Real.exp_add]; congr 1; ring
  calc
    (x * 1 * Real.exp x - ((3 : ℕ) : ℝ) * x) * Real.exp (1 * (Real.exp x - 1)) -
        1 / 2 * (((Real.exp x) ^ 2 - (2 * E + 5) * Real.exp x + (E ^ 2 + 6 * E + 11)) *
            Real.exp (Real.exp x - 1) - (1 ^ 2 - (2 * E + 5) * 1 + (E ^ 2 + 6 * E + 11)) -
          (E ^ 2 + 4 * E + 6) * ∫ u in (0 : ℝ)..x, Real.exp (Real.exp u - 1))
        = ((2 * x - 1) / 2) * (Real.exp x * Real.exp (Real.exp x - 1)) -
            ((6 * x + 11) / 2) * Real.exp (Real.exp x - 1) +
            ((E ^ 2 + 4 * Real.exp x + 6) / 2) *
              (∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) +
            (1 / 2) * E ^ 2 + 2 * Real.exp x + 7 / 2 := by
          dsimp only [E]; push_cast; ring
    _ = _ := by rw [hexp_add, hexp2]

/-- Explicit Bell-number formula for $q_n$ when $s = 3$ (`main.tex`, lines 468–469), valid for
all $n \ge 2$. -/
theorem totalPartitionAllAscDiff_three_eq {n : ℕ} (hn : 2 ≤ n) :
    (totalPartitionAllAscDiff n 3 : ℚ) =
      -(1 / 2 : ℚ) * n.bell + ((2 * (n : ℚ) - 13) / 2) * (n - 1).bell -
        3 * ((n : ℚ) - 2) * (n - 2).bell + (2 : ℚ) ^ (n - 2) + 2 +
        ∑ j ∈ Finset.Icc 1 (n - 1),
          ((n - 1).choose j : ℚ) * ((2 : ℚ) ^ ((n : ℤ) - 2 - (j : ℤ)) + 2) * (j - 1).bell := by
  let b : ℕ → ℝ := fun m ↦
    (if m = 0 then (0 : ℝ) else (m : ℝ) * (m.bell : ℝ)) -
      (1 / 2) * ((m + 1).bell : ℝ) -
      3 * (if m = 0 then (0 : ℝ) else (m : ℝ) * ((m - 1).bell : ℝ)) -
      (11 / 2) * (m.bell : ℝ) +
      (1 / 2) * (∑ j ∈ Finset.Icc 1 m, (m.choose j : ℝ) * (2 : ℝ) ^ (m - j) * ((j - 1).bell : ℝ)) +
      2 * (∑ j ∈ Finset.Icc 1 m, (m.choose j : ℝ) * (1 : ℝ) ^ (m - j) * ((j - 1).bell : ℝ)) +
      3 * (if m = 0 then (0 : ℝ) else ((m - 1).bell : ℝ)) +
      (1 / 2) * (2 : ℝ) ^ m +
      2 * (1 : ℝ) ^ m +
      (if m = 0 then (7 / 2 : ℝ) else 0)
  have hRHS : ∀ x : ℝ, HasSum (fun m : ℕ ↦ b m * x ^ m / (m.factorial : ℝ))
      (deriv (fun r : ℝ ↦ partEGF 3 r 1) x) := by
    intro x
    rw [deriv_partEGF_three_one x]
    have h1 := hasSum_x_mul_egf (hasSum_bell_succ_div_factorial x)
    have h2 := (hasSum_bell_succ_div_factorial x).mul_left (1 / 2 : ℝ)
    have h3 := (hasSum_x_mul_egf (hasSum_bell_div_factorial x)).mul_left (3 : ℝ)
    have h4 := (hasSum_bell_div_factorial x).mul_left (11 / 2 : ℝ)
    have h5 := (hasSum_exp_mul_integral_bell 2 x).mul_left (1 / 2 : ℝ)
    have h6 := (hasSum_exp_mul_integral_bell 1 x).mul_left (2 : ℝ)
    have h7 := (hasSum_integral_bell x).mul_left (3 : ℝ)
    have h8 := (hasSum_exp_mul_const 2 x).mul_left (1 / 2 : ℝ)
    have h9 := (hasSum_exp_mul_const 1 x).mul_left (2 : ℝ)
    have h10 := hasSum_const_egf (7 / 2) x
    have hall := ((((((((h1.sub h2).sub h3).sub h4).add h5).add h6).add h7).add h8).add h9).add h10
    have hlim :
        x * Real.exp (Real.exp x + x - 1) - 1 / 2 * Real.exp (Real.exp x + x - 1) -
            3 * (x * Real.exp (Real.exp x - 1)) - 11 / 2 * Real.exp (Real.exp x - 1) +
            1 / 2 * (Real.exp (2 * x) * ∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) +
            2 * (Real.exp (1 * x) * ∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) +
            3 * (∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) +
            1 / 2 * Real.exp (2 * x) + 2 * Real.exp (1 * x) + 7 / 2 =
        ((2 * x - 1) / 2) * Real.exp (Real.exp x + x - 1) -
          ((6 * x + 11) / 2) * Real.exp (Real.exp x - 1) +
          ((Real.exp (2 * x) + 4 * Real.exp x + 6) / 2) *
            (∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) +
          (1 / 2) * Real.exp (2 * x) + 2 * Real.exp x + 7 / 2 := by
      simp only [one_mul]; ring
    rw [hlim] at hall
    refine hall.congr_fun fun m ↦ ?_
    dsimp only [b]
    by_cases hm : m = 0
    · subst hm; simp
    · have hsub1 : m - 1 + 1 = m := by omega
      simp only [hm, ↓reduceIte, hsub1]; ring
  have hcoeff := egf_coeff_unique (fun x ↦ hasSum_deriv_partEGF_one 3 x) hRHS (n - 1)
  have hnm : n - 1 + 1 = n := by omega
  have hm0 : n - 1 ≠ 0 := by omega
  have hnm2 : n - 1 - 1 = n - 2 := by omega
  rw [hnm] at hcoeff
  dsimp only [b] at hcoeff
  simp only [hm0, ↓reduceIte, one_pow, mul_one, hnm, hnm2, add_zero] at hcoeff
  have hR : ((totalPartitionAllAscDiff n 3 : ℚ) : ℝ) =
      (((-(1 / 2 : ℚ) * n.bell + ((2 * (n : ℚ) - 13) / 2) * (n - 1).bell -
        3 * ((n : ℚ) - 2) * (n - 2).bell + (2 : ℚ) ^ (n - 2) + 2 +
        ∑ j ∈ Finset.Icc 1 (n - 1),
          ((n - 1).choose j : ℚ) * ((2 : ℚ) ^ ((n : ℤ) - 2 - (j : ℤ)) + 2) *
            (j - 1).bell : ℚ)) : ℝ) := by
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hpow2 : (1 / 2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ (n - 2) := by
      have hne : n - 1 = (n - 2) + 1 := by omega
      rw [hne, pow_succ]; ring
    have hsum_eq :
        (1 / 2 : ℝ) * (∑ j ∈ Finset.Icc 1 (n - 1),
            ((n - 1).choose j : ℝ) * (2 : ℝ) ^ (n - 1 - j) * ((j - 1).bell : ℝ)) +
          2 * (∑ j ∈ Finset.Icc 1 (n - 1), ((n - 1).choose j : ℝ) * ((j - 1).bell : ℝ)) =
        ∑ j ∈ Finset.Icc 1 (n - 1),
          ((n - 1).choose j : ℝ) * ((2 : ℝ) ^ ((n : ℤ) - 2 - (j : ℤ)) + 2) *
            ((j - 1).bell : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      have hzpow : (1 / 2 : ℝ) * (2 : ℝ) ^ (n - 1 - j) = (2 : ℝ) ^ ((n : ℤ) - 2 - (j : ℤ)) := by
        have h2ne : (2 : ℝ) ≠ 0 := by norm_num
        have h1 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) := by norm_num
        have h2 : (2 : ℝ) ^ (n - 1 - j) = (2 : ℝ) ^ ((n - 1 - j : ℕ) : ℤ) :=
          (zpow_natCast 2 _).symm
        rw [h1, h2, ← zpow_add₀ h2ne]
        congr 1
        have hcast : ((n - 1 - j : ℕ) : ℤ) = (n : ℤ) - 1 - (j : ℤ) := by omega
        omega
      calc
        1 / 2 * (((n - 1).choose j : ℝ) * (2 : ℝ) ^ (n - 1 - j) * ((j - 1).bell : ℝ)) +
            2 * (((n - 1).choose j : ℝ) * ((j - 1).bell : ℝ))
            = ((n - 1).choose j : ℝ) * ((1 / 2 * (2 : ℝ) ^ (n - 1 - j)) + 2) *
                ((j - 1).bell : ℝ) := by
              ring
        _ = _ := by rw [hzpow]
    push_cast
    rw [hcoeff, hn1, hpow2]
    linarith [hsum_eq]
  exact Rat.cast_injective hR

/-! ## Example $s = 4$ (`main.tex`, lines 472–482) -/

/-- Derivative formula for $Q(x, 1)$ when $s = 4$ (`main.tex`, lines 475–477). -/
theorem deriv_partEGF_four_one (x : ℝ) :
    deriv (fun r : ℝ ↦ partEGF 4 r 1) x =
      -(1 / 6) * Real.exp (Real.exp x + 2 * x - 1) +
        ((6 * x - 7) / 6) * Real.exp (Real.exp x + x - 1) -
        ((12 * x + 25) / 3) * Real.exp (Real.exp x - 1) +
        (Real.exp (3 * x) + 6 * Real.exp (2 * x) + 21 * Real.exp x + 30) / 6 +
        ((Real.exp (3 * x) + 6 * Real.exp (2 * x) + 18 * Real.exp x + 24) / 6) *
          (∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) := by
  rw [deriv_partEGF_eq (by omega : 2 ≤ 4) x 1]
  let E : ℝ := Real.exp x
  have hsub :
      (∫ t in (0 : ℝ)..x,
        Real.exp (1 * (Real.exp (x - t) - 1)) *
          (1 * Real.exp x * truncExp (4 - 1) ((Real.exp t - 1) * Real.exp (x - t) * 1) -
            ((4 : ℕ) : ℝ) * truncExp 4 ((Real.exp t - 1) * Real.exp (x - t) * 1))) =
      (1 / 6) * ∫ u in (0 : ℝ)..x,
        Real.exp (Real.exp u - 1) *
          (-(Real.exp u) ^ 4 + (3 * E + 4) * (Real.exp u) ^ 3 -
            (3 * E ^ 2 + 9 * E + 12) * (Real.exp u) ^ 2 +
            (E ^ 3 + 6 * E ^ 2 + 18 * E + 24) * Real.exp u -
            (E ^ 3 + 6 * E ^ 2 + 18 * E + 24)) := by
    rw [← intervalIntegral.integral_const_mul]
    have hcov := intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ ↦
        (1 / 6) * (Real.exp (Real.exp u - 1) *
          (-(Real.exp u) ^ 4 + (3 * E + 4) * (Real.exp u) ^ 3 -
            (3 * E ^ 2 + 9 * E + 12) * (Real.exp u) ^ 2 +
            (E ^ 3 + 6 * E ^ 2 + 18 * E + 24) * Real.exp u -
            (E ^ 3 + 6 * E ^ 2 + 18 * E + 24))))
      (a := 0) (b := x) x
    rw [sub_self, sub_zero] at hcov
    rw [← hcov]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hexp : (Real.exp t - 1) * Real.exp (x - t) = E - Real.exp (x - t) := by
      dsimp only [E]
      rw [sub_mul, one_mul, ← Real.exp_add, add_sub_cancel]
    simp only [one_mul, mul_one, truncExp_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial]
    rw [hexp]
    dsimp only [E]
    norm_num
    ring
  rw [hsub]
  have hint_eval := integral_exp_exp_sub_one_mul_sub
    (P := fun w ↦ -(Real.exp w) ^ 3 + (3 * E + 7) * (Real.exp w) ^ 2 -
      (3 * E ^ 2 + 15 * E + 26) * Real.exp w + (E ^ 3 + 9 * E ^ 2 + 33 * E + 50))
    (Q := fun u ↦ -(Real.exp u) ^ 4 + (3 * E + 4) * (Real.exp u) ^ 3 -
      (3 * E ^ 2 + 9 * E + 12) * (Real.exp u) ^ 2 + (E ^ 3 + 6 * E ^ 2 + 18 * E + 24) * Real.exp u)
    (E ^ 3 + 6 * E ^ 2 + 18 * E + 24) x (by fun_prop) (fun u ↦ by
      have ha3 : HasDerivAt (fun w : ℝ ↦ -(Real.exp w) ^ 3)
          (-(3 * (Real.exp u) ^ 2 * Real.exp u)) u := by
        have h := ((hasDerivAt_pow 3 (Real.exp u)).comp u (Real.hasDerivAt_exp u)).neg
        refine h.congr_deriv ?_; norm_num
      have ha2 : HasDerivAt (fun w : ℝ ↦ (3 * E + 7) * (Real.exp w) ^ 2)
          ((3 * E + 7) * (2 * Real.exp u * Real.exp u)) u := by
        have h := ((hasDerivAt_pow 2 (Real.exp u)).comp u (Real.hasDerivAt_exp u)).const_mul
          (3 * E + 7)
        refine h.congr_deriv ?_; norm_num
      have ha1 : HasDerivAt (fun w : ℝ ↦ (3 * E ^ 2 + 15 * E + 26) * Real.exp w)
          ((3 * E ^ 2 + 15 * E + 26) * Real.exp u) u :=
        (Real.hasDerivAt_exp u).const_mul _
      have h32 : HasDerivAt (fun w : ℝ ↦ -(Real.exp w) ^ 3 + (3 * E + 7) * (Real.exp w) ^ 2)
          (-(3 * (Real.exp u) ^ 2 * Real.exp u) +
            (3 * E + 7) * (2 * Real.exp u * Real.exp u)) u := ha3.add ha2
      have h321 : HasDerivAt
          (fun w : ℝ ↦
            -(Real.exp w) ^ 3 + (3 * E + 7) * (Real.exp w) ^ 2 -
              (3 * E ^ 2 + 15 * E + 26) * Real.exp w)
          (-(3 * (Real.exp u) ^ 2 * Real.exp u) +
            (3 * E + 7) * (2 * Real.exp u * Real.exp u) -
            (3 * E ^ 2 + 15 * E + 26) * Real.exp u) u := h32.sub ha1
      have h1 : HasDerivAt
          (fun w : ℝ ↦
            -(Real.exp w) ^ 3 + (3 * E + 7) * (Real.exp w) ^ 2 -
              (3 * E ^ 2 + 15 * E + 26) * Real.exp w + (E ^ 3 + 9 * E ^ 2 + 33 * E + 50))
          (-(3 * (Real.exp u) ^ 2 * Real.exp u) +
            (3 * E + 7) * (2 * Real.exp u * Real.exp u) -
            (3 * E ^ 2 + 15 * E + 26) * Real.exp u) u :=
        h321.add_const (E ^ 3 + 9 * E ^ 2 + 33 * E + 50)
      exact (h1.mul (hasDerivAt_exp_exp_sub_one u)).congr_deriv (by ring))
  simp only [Real.exp_zero] at hint_eval
  rw [hint_eval]
  have hexp_add1 : Real.exp x * Real.exp (Real.exp x - 1) = Real.exp (Real.exp x + x - 1) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_add2 : E ^ 2 * Real.exp (Real.exp x - 1) = Real.exp (Real.exp x + 2 * x - 1) := by
    dsimp only [E]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hexp2 : E ^ 2 = Real.exp (2 * x) := by
    dsimp only [E]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp3 : E ^ 3 = Real.exp (3 * x) := by
    dsimp only [E]; rw [pow_succ, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc
    (x * 1 * Real.exp x - ((4 : ℕ) : ℝ) * x) * Real.exp (1 * (Real.exp x - 1)) -
        1 / 6 * ((-(Real.exp x) ^ 3 + (3 * E + 7) * (Real.exp x) ^ 2 -
              (3 * E ^ 2 + 15 * E + 26) * Real.exp x + (E ^ 3 + 9 * E ^ 2 + 33 * E + 50)) *
            Real.exp (Real.exp x - 1) -
          (-(1 : ℝ) ^ 3 + (3 * E + 7) * 1 ^ 2 - (3 * E ^ 2 + 15 * E + 26) * 1 +
            (E ^ 3 + 9 * E ^ 2 + 33 * E + 50)) -
          (E ^ 3 + 6 * E ^ 2 + 18 * E + 24) * ∫ u in (0 : ℝ)..x, Real.exp (Real.exp u - 1))
        = -(1 / 6) * (E ^ 2 * Real.exp (Real.exp x - 1)) +
            ((6 * x - 7) / 6) * (Real.exp x * Real.exp (Real.exp x - 1)) -
            ((12 * x + 25) / 3) * Real.exp (Real.exp x - 1) +
            (E ^ 3 + 6 * E ^ 2 + 21 * Real.exp x + 30) / 6 +
            ((E ^ 3 + 6 * E ^ 2 + 18 * Real.exp x + 24) / 6) *
              (∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) := by
          dsimp only [E]; push_cast; ring
    _ = _ := by rw [hexp_add2, hexp_add1, hexp2, hexp3]

/-- Explicit Bell-number formula for $q_{n+1}$ when $s = 4$ (`main.tex`, lines 480–481), valid for
all $n \ge 1$. -/
theorem totalPartitionAllAscDiff_four_eq {n : ℕ} (hn : 1 ≤ n) :
    (totalPartitionAllAscDiff (n + 1) 4 : ℚ) =
      -(1 / 6 : ℚ) * (n + 2).bell - (n + 1).bell + ((3 * (n : ℚ) - 25) / 3) * n.bell -
        4 * ((n : ℚ) - 1) * (n - 1).bell + ((3 : ℚ) ^ n + 6 * (2 : ℚ) ^ n + 21) / 6 +
        ∑ j ∈ Finset.Icc 1 n,
          (n.choose j : ℚ) * (((3 : ℚ) ^ (n - j) + 6 * (2 : ℚ) ^ (n - j) + 18) / 6) *
            (j - 1).bell := by
  let b : ℕ → ℝ := fun m ↦
    -(1 / 6) * (((m + 2).bell : ℝ) - ((m + 1).bell : ℝ)) +
      (if m = 0 then (0 : ℝ) else (m : ℝ) * (m.bell : ℝ)) -
      (7 / 6) * ((m + 1).bell : ℝ) -
      4 * (if m = 0 then (0 : ℝ) else (m : ℝ) * ((m - 1).bell : ℝ)) -
      (25 / 3) * (m.bell : ℝ) +
      (1 / 6) * (3 : ℝ) ^ m +
      (2 : ℝ) ^ m +
      (7 / 2) * (1 : ℝ) ^ m +
      (if m = 0 then (5 : ℝ) else 0) +
      (1 / 6) * (∑ j ∈ Finset.Icc 1 m, (m.choose j : ℝ) * (3 : ℝ) ^ (m - j) * ((j - 1).bell : ℝ)) +
      (∑ j ∈ Finset.Icc 1 m, (m.choose j : ℝ) * (2 : ℝ) ^ (m - j) * ((j - 1).bell : ℝ)) +
      3 * (∑ j ∈ Finset.Icc 1 m, (m.choose j : ℝ) * (1 : ℝ) ^ (m - j) * ((j - 1).bell : ℝ)) +
      4 * (if m = 0 then (0 : ℝ) else ((m - 1).bell : ℝ))
  have hRHS : ∀ x : ℝ, HasSum (fun m : ℕ ↦ b m * x ^ m / (m.factorial : ℝ))
      (deriv (fun r : ℝ ↦ partEGF 4 r 1) x) := by
    intro x
    rw [deriv_partEGF_four_one x]
    have h1 := (hasSum_bell_succ_succ_sub_div_factorial x).mul_left (-(1 / 6 : ℝ))
    have h2 := hasSum_x_mul_egf (hasSum_bell_succ_div_factorial x)
    have h3 := (hasSum_bell_succ_div_factorial x).mul_left (7 / 6 : ℝ)
    have h4 := (hasSum_x_mul_egf (hasSum_bell_div_factorial x)).mul_left (4 : ℝ)
    have h5 := (hasSum_bell_div_factorial x).mul_left (25 / 3 : ℝ)
    have h6 := (hasSum_exp_mul_const 3 x).mul_left (1 / 6 : ℝ)
    have h7 := hasSum_exp_mul_const 2 x
    have h8 := (hasSum_exp_mul_const 1 x).mul_left (7 / 2 : ℝ)
    have h9 := hasSum_const_egf 5 x
    have h10 := (hasSum_exp_mul_integral_bell 3 x).mul_left (1 / 6 : ℝ)
    have h11 := hasSum_exp_mul_integral_bell 2 x
    have h12 := (hasSum_exp_mul_integral_bell 1 x).mul_left (3 : ℝ)
    have h13 := (hasSum_integral_bell x).mul_left (4 : ℝ)
    have hall := (((((((((((h1.add h2).sub h3).sub h4).sub h5).add h6).add h7).add h8).add
      h9).add h10).add h11).add h12).add h13
    have hlim :
        -(1 / 6) * Real.exp (Real.exp x + 2 * x - 1) + x * Real.exp (Real.exp x + x - 1) -
            7 / 6 * Real.exp (Real.exp x + x - 1) - 4 * (x * Real.exp (Real.exp x - 1)) -
            25 / 3 * Real.exp (Real.exp x - 1) + 1 / 6 * Real.exp (3 * x) + Real.exp (2 * x) +
            7 / 2 * Real.exp (1 * x) + 5 +
            1 / 6 * (Real.exp (3 * x) * ∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) +
            Real.exp (2 * x) * (∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) +
            3 * (Real.exp (1 * x) * ∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) +
            4 * (∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) =
        -(1 / 6) * Real.exp (Real.exp x + 2 * x - 1) +
          ((6 * x - 7) / 6) * Real.exp (Real.exp x + x - 1) -
          ((12 * x + 25) / 3) * Real.exp (Real.exp x - 1) +
          (Real.exp (3 * x) + 6 * Real.exp (2 * x) + 21 * Real.exp x + 30) / 6 +
          ((Real.exp (3 * x) + 6 * Real.exp (2 * x) + 18 * Real.exp x + 24) / 6) *
            (∫ t in (0 : ℝ)..x, Real.exp (Real.exp t - 1)) := by
      simp only [one_mul]; ring
    rw [hlim] at hall
    refine hall.congr_fun fun m ↦ ?_
    dsimp only [b]
    by_cases hm : m = 0
    · subst hm; simp
    · have hsub1 : m - 1 + 1 = m := by omega
      simp only [hm, ↓reduceIte, hsub1]; ring
  have hcoeff := egf_coeff_unique (fun x ↦ hasSum_deriv_partEGF_one 4 x) hRHS n
  have hn0 : n ≠ 0 := by omega
  dsimp only [b] at hcoeff
  simp only [hn0, ↓reduceIte, one_pow, mul_one, add_zero] at hcoeff
  have hR : ((totalPartitionAllAscDiff (n + 1) 4 : ℚ) : ℝ) =
      (((-(1 / 6 : ℚ) * (n + 2).bell - (n + 1).bell + ((3 * (n : ℚ) - 25) / 3) * n.bell -
        4 * ((n : ℚ) - 1) * (n - 1).bell + ((3 : ℚ) ^ n + 6 * (2 : ℚ) ^ n + 21) / 6 +
        ∑ j ∈ Finset.Icc 1 n,
          (n.choose j : ℚ) * (((3 : ℚ) ^ (n - j) + 6 * (2 : ℚ) ^ (n - j) + 18) / 6) *
            (j - 1).bell : ℚ)) : ℝ) := by
    have hsum_eq :
        (1 / 6 : ℝ) *
            (∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * (3 : ℝ) ^ (n - j) * ((j - 1).bell : ℝ)) +
          (∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * (2 : ℝ) ^ (n - j) * ((j - 1).bell : ℝ)) +
          3 * (∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * ((j - 1).bell : ℝ)) =
        ∑ j ∈ Finset.Icc 1 n,
          (n.choose j : ℝ) * (((3 : ℝ) ^ (n - j) + 6 * (2 : ℝ) ^ (n - j) + 18) / 6) *
            ((j - 1).bell : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    push_cast
    rw [hcoeff]
    linarith [hsum_eq]
  exact Rat.cast_injective hR

end Papers.arxiv_2504_03013
