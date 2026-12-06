module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Allagan, G. Morgan, S. Langley, R.
   Lopez-Bonilla, V. Deriglazov, "Chromatic Feature Vectors for 2-Trees: Exact Formulas for
   Partition Enumeration with Network Applications", arXiv:2512.07120,
   https://arxiv.org/abs/2512.07120. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07120.Combinatorics
public import Papers.arxiv_2512_07120.Defs
public import Papers.arxiv_2512_07120.Fan
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Closed Forms and Exponential Formulas for Fan Graphs (`arXiv:2512.07120`, Section 5.1)

This module formalizes Section 5.1 of `arXiv:2512.07120`, deriving explicit closed-form expressions
for $r_k(\Phi_n)$ when $k \in \{2, 3, 4, 5\}$ via Fibonacci polynomials, verifying the OEIS
sequences A390491, A390130, and A390131, proving the Binet-type exponential forms, and verifying
Kotesovec's explicit radical formula for $r_4(\Phi_n)$.

## Main definitions

* `binetAlpha`, `binetBeta`: characteristic roots $\frac{1 \pm \sqrt{1 + 4r}}{2}$ of
  $t^2 - t - r = 0$.

## Main results

* `sum_choose_mul_pow_eq_fibPolyEval` & `sigmaSum_eq_mul_fanPolyA`: Lemma 11
  (`lem:phi_gen_identity`, `main.tex:383–407`).
* `fanPolyA_at_one` & `fanPolyA_at_two`: OEIS A390491 columns $r = 1$ and $r = 2$
  (`main.tex:427–429`).
* `cor_fan_k2`: Corollary 9 (`cor:phi_k2`, `main.tex:313–320`).
* `cor_fan_k3_int` & `cor_fan_k3`: Corollary 10 (`cor:phi_k3`, `main.tex:353–359`).
* `cor_fan_k4`: Corollary 12 (`cor:phi_k4`, `main.tex:431–438`).
* `cor_fan_k5`: Corollary 13 (`cor:phi_k5`, `main.tex:472–487`).
* `oeis_A390130_initial_values` & `oeis_A390131_initial_values`: OEIS initial segments
  (`main.tex:455–456`, `main.tex:504–505`).
* `binet_fibPolyEval` & `binet_fanPolyA`: Binet-type exponential forms (`main.tex:512–522`).
* `kotesovec_fanGraph_four`: Kotesovec's radical exponential formula for $r_4(\Phi_n)$
  (`main.tex:460–469`).
-/

public section

open Finset

namespace Papers.arxiv_2512_07120

/-! ### 1. Binomial–Fibonacci-Polynomial Identity (`lem:phi_gen_identity`) -/

section FibonacciPolynomialIdentities

/-- Shifted binomial–Fibonacci-polynomial identity using the signed-top convention `intChoose`:
for any `L M : ℕ` with `L ≤ M + 1` and any `x` in a semiring `R`,
$\sum_{u=0}^{M} \binom{L - 1 - u}{u} x^u = F_L(x)$. -/
theorem sum_intChoose_sub_one_mul_pow_eq_fibPolyEval {R : Type*} [Semiring R]
    {L M : ℕ} (hLM : L ≤ M + 1) (x : R) :
    ∑ u ∈ Finset.range (M + 1), (intChoose ((L : ℤ) - 1 - u) u : R) * x ^ u =
      fibPolyEval L x := by
  induction L using Nat.strong_induction_on generalizing M with
  | ind L ih =>
    match L with
    | 0 =>
      rw [fibPolyEval_zero]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [intChoose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    | 1 =>
      rw [fibPolyEval_one, Finset.sum_range_succ']
      have hrest :
          ∑ u ∈ Finset.range M,
              (intChoose ((1 : ℕ) - 1 - ((u + 1 : ℕ) : ℤ)) ((u + 1 : ℕ) : ℤ) : R) *
                x ^ (u + 1) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        rw [intChoose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
      have h0 : intChoose (((1 : ℕ) : ℤ) - 1 - (0 : ℕ)) (0 : ℕ) = 1 := by
        rw [show ((1 : ℕ) : ℤ) - 1 - (0 : ℕ) = ((0 : ℕ) : ℤ) by ring, intChoose_natCast]
        decide
      rw [hrest, zero_add, h0, Nat.cast_one, pow_zero, mul_one]
    | k + 2 =>
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have h1 : fibPolyEval (k + 1) x =
          ∑ u ∈ Finset.range (M' + 2),
            (intChoose (((k + 1 : ℕ) : ℤ) - 1 - u) u : R) * x ^ u :=
        (ih (k + 1) (by omega) (by omega)).symm
      have h0 : fibPolyEval k x =
          ∑ v ∈ Finset.range (M' + 1),
            (intChoose ((k : ℤ) - 1 - v) v : R) * x ^ v :=
        (ih k (by omega) (by omega)).symm
      rw [fibPolyEval_add_two, h1, h0, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_range_succ']
      conv_rhs => rw [Finset.sum_range_succ']
      have hbase1 : intChoose (((k + 2 : ℕ) : ℤ) - 1 - (0 : ℕ)) (0 : ℕ) = 1 := by
        rw [show ((k + 2 : ℕ) : ℤ) - 1 - (0 : ℕ) = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
          intChoose_natCast, Nat.choose_zero_right]
      have hbase2 : intChoose (((k + 1 : ℕ) : ℤ) - 1 - (0 : ℕ)) (0 : ℕ) = 1 := by
        rw [show ((k + 1 : ℕ) : ℤ) - 1 - (0 : ℕ) = ((k : ℕ) : ℤ) by push_cast; ring,
          intChoose_natCast, Nat.choose_zero_right]
      rw [hbase1, hbase2, Nat.cast_one, pow_zero, mul_one]
      have hcomb :
          (∑ v ∈ Finset.range (M' + 1),
              (intChoose (((k + 2 : ℕ) : ℤ) - 1 - ((v + 1 : ℕ) : ℤ)) ((v + 1 : ℕ) : ℤ) : R) *
                x ^ (v + 1)) =
            (∑ v ∈ Finset.range (M' + 1),
              (intChoose (((k + 1 : ℕ) : ℤ) - 1 - ((v + 1 : ℕ) : ℤ)) ((v + 1 : ℕ) : ℤ) : R) *
                x ^ (v + 1)) +
            ∑ v ∈ Finset.range (M' + 1),
              x * ((intChoose ((k : ℤ) - 1 - v) v : R) * x ^ v) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hpas := intChoose_pascal (u := (k : ℤ) - 1 - v) (r := v)
        have ha : ((k + 2 : ℕ) : ℤ) - 1 - ((v + 1 : ℕ) : ℤ) = ((k : ℤ) - 1 - v) + 1 := by
          push_cast; ring
        have hb : ((k + 1 : ℕ) : ℤ) - 1 - ((v + 1 : ℕ) : ℤ) = (k : ℤ) - 1 - v := by
          push_cast; ring
        rw [ha, hb, ← hpas, Nat.cast_add, add_mul, pow_succ']
        have hcomm : (intChoose ((k : ℤ) - 1 - v) v : R) * (x * x ^ v) =
            x * ((intChoose ((k : ℤ) - 1 - v) v : R) * x ^ v) := by
          rw [← mul_assoc, ← mul_assoc, Nat.cast_comm]
        rw [hcomm, add_comm]
      rw [hcomb]
      ac_rfl

/-- **Lemma 11 (Binomial–Fibonacci-polynomial identity, Part 1)** (`lem:phi_gen_identity`,
`eq:gen-binom-fib-sum`, `main.tex:383–394`):
for every `N : ℕ` and any `x` in a semiring `R`,
$\sum_{u=0}^{N} \binom{N - u}{u} x^u = F_{N + 1}(x)$. -/
theorem sum_choose_mul_pow_eq_fibPolyEval {R : Type*} [Semiring R] (N : ℕ) (x : R) :
    ∑ u ∈ Finset.range (N + 1), ((N - u).choose u : R) * x ^ u = fibPolyEval (N + 1) x := by
  have h := sum_intChoose_sub_one_mul_pow_eq_fibPolyEval (L := N + 1) (M := N) le_rfl x
  rw [← h]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have huN : u ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  have hcast : ((N + 1 : ℕ) : ℤ) - 1 - (u : ℤ) = ((N - u : ℕ) : ℤ) := by omega
  rw [hcast, intChoose_natCast]

/-- **Lemma 11 (Binomial–Fibonacci-polynomial identity, Part 2)** (`lem:phi_gen_identity`,
`eq:Sigma-r-expansion`, `main.tex:396–407`): for any `m : ℕ` and any `r` in a semiring `R`,
$\Sigma_r = \sum_{t=1}^{m} a_{m,t} r^t = r \cdot (F_m(r) + 2 F_{m-1}(r) + F_{m-2}(r))$. -/
theorem sigmaSum_eq_mul_fanPolyA {R : Type*} [Semiring R] {m : ℕ} (r : R) :
    ∑ t ∈ Finset.Icc 1 m, (fanBlockCount m t : R) * r ^ t = r * fanPolyA m r := by
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm
  · have hm_eq : m = 0 := by omega
    subst hm_eq
    simp [fanPolyA_eq_fibPolyEval]
  · have hfb : fanBlockCount 1 1 = 1 := by
      rw [fanBlockCount_eq_sum_intChoose]
      have h0 : intChoose 0 0 = 1 := by simpa using intChoose_natCast 0 0
      have h1 : intChoose (-1) 0 = 0 := intChoose_eq_zero_of_neg_left (by norm_num)
      have h2 : intChoose (-2) 0 = 0 := intChoose_eq_zero_of_neg_left (by norm_num)
      norm_num [h0, h1, h2]
    simp [hfb, fanPolyA_eq_fibPolyEval]
  · have hshift :
        ∑ t ∈ Finset.Icc 1 m, (fanBlockCount m t : R) * r ^ t =
          ∑ u ∈ Finset.range m, (fanBlockCount m (u + 1) : R) * r ^ (u + 1) := by
      refine Finset.sum_nbij (fun t ↦ t - 1) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_Icc] at ht
        exact Finset.mem_range.mpr (by omega)
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
        dsimp only at heq
        omega
      · intro u hu
        have hu' : u < m := Finset.mem_range.mp (Finset.mem_coe.mp hu)
        exact ⟨u + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          Nat.add_sub_cancel u 1⟩
      · intro t ht
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        rw [Nat.sub_add_cancel ht1]
    rw [hshift, fanPolyA_eq_fibPolyEval]
    have hsplit :
        ∑ u ∈ Finset.range m, (fanBlockCount m (u + 1) : R) * r ^ (u + 1) =
          r * (∑ u ∈ Finset.range m, (intChoose ((m : ℤ) - 1 - u) u : R) * r ^ u) +
          r * (2 * ∑ u ∈ Finset.range m, (intChoose (((m - 1 : ℕ) : ℤ) - 1 - u) u : R) * r ^ u) +
          r * (∑ u ∈ Finset.range m, (intChoose (((m - 2 : ℕ) : ℤ) - 1 - u) u : R) * r ^ u) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [fanBlockCount_eq_sum_intChoose, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have h1 : (m : ℤ) - ((u + 1 : ℕ) : ℤ) = (m : ℤ) - 1 - u := by push_cast; ring
      have h2 : (m : ℤ) - ((u + 1 : ℕ) : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) - 1 - u := by omega
      have h3 : (m : ℤ) - ((u + 1 : ℕ) : ℤ) - 2 = ((m - 2 : ℕ) : ℤ) - 1 - u := by omega
      have h4 : ((u + 1 : ℕ) : ℤ) - 1 = (u : ℤ) := by push_cast; ring
      rw [h3, h2, h1, h4, pow_succ', add_mul, add_mul]
      have hc1 (c : ℕ) : (c : R) * (r * r ^ u) = r * ((c : R) * r ^ u) := by
        rw [← mul_assoc, ← mul_assoc, Nat.cast_comm]
      have hc2 (c : ℕ) : (2 : R) * (c : R) * (r * r ^ u) = r * (2 * ((c : R) * r ^ u)) := by
        have h2r : (2 : R) * r = r * 2 := by
          simpa using (Nat.cast_comm 2 r : ((2 : ℕ) : R) * r = r * 2)
        rw [← mul_assoc, ← mul_assoc, mul_assoc (2 : R) (c : R) r, Nat.cast_comm,
          ← mul_assoc (2 : R) r (c : R), h2r]
        simp only [mul_assoc]
      rw [hc1, hc2, hc1]
    rw [hsplit]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [sum_intChoose_sub_one_mul_pow_eq_fibPolyEval (L := m' + 1) (M := m') le_rfl r,
      sum_intChoose_sub_one_mul_pow_eq_fibPolyEval (L := m' + 1 - 1) (M := m') (by omega) r,
      sum_intChoose_sub_one_mul_pow_eq_fibPolyEval (L := m' + 1 - 2) (M := m') (by omega) r,
      ← mul_add, ← mul_add]

/-- Column `r = 1` of the OEIS A390491 array (`main.tex:427–429`):
for `2 ≤ m`, $A_1 = F_m(1) + 2 F_{m-1}(1) + F_{m-2}(1) = F_{m + 2}$. -/
theorem fanPolyA_at_one {R : Type*} [Semiring R] {m : ℕ} (hm : 2 ≤ m) :
    fanPolyA m (1 : R) = (Nat.fib (m + 2) : R) := by
  rw [fanPolyA_eq_fibPolyEval, fibPolyEval_at_one, fibPolyEval_at_one, fibPolyEval_at_one]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h1 : Nat.fib (k + 2) + 2 * Nat.fib (k + 1) + Nat.fib k = Nat.fib (k + 4) := by
    have ha : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have hb : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have hc : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
    omega
  simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast (R := R)) h1

/-- Recurrence for `fanPolyA`: $A_r(m + 2) = A_r(m + 1) + r \cdot A_r(m)$ for `2 ≤ m`. -/
theorem fanPolyA_add_two {R : Type*} [Semiring R] {m : ℕ} (hm : 2 ≤ m) (r : R) :
    fanPolyA (m + 2) r = fanPolyA (m + 1) r + r * fanPolyA m r := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  simp only [fanPolyA_eq_fibPolyEval, show k + 2 + 2 - 1 = k + 3 by omega,
    show k + 2 + 2 - 2 = k + 2 by omega, show k + 2 + 1 - 1 = k + 2 by omega,
    show k + 2 + 1 - 2 = k + 1 by omega, show k + 2 - 1 = k + 1 by omega,
    show k + 2 - 2 = k by omega]
  have h2 (a : R) : (2 : R) * (r * a) = r * (2 * a) := by
    have h2r : (2 : R) * r = r * 2 := by
      simpa using (Nat.cast_comm 2 r : ((2 : ℕ) : R) * r = r * 2)
    rw [← mul_assoc, ← mul_assoc, h2r]
  rw [fibPolyEval_add_two (k + 2), fibPolyEval_add_two (k + 1), fibPolyEval_add_two k]
  simp only [mul_add, h2]
  ac_rfl

/-- Column `r = 2` of the OEIS A390491 array (`main.tex:427–429`, OEIS A007283):
for `2 ≤ m`, $A_2 = F_m(2) + 2 F_{m-1}(2) + F_{m-2}(2) = 3 \cdot 2^{m - 2}$. -/
theorem fanPolyA_at_two {R : Type*} [Semiring R] {m : ℕ} (hm : 2 ≤ m) :
    fanPolyA m (2 : R) = 3 * (2 : R) ^ (m - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  clear hm
  rw [Nat.add_sub_cancel]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      rw [fanPolyA_eq_fibPolyEval]
      simp [fibPolyEval_add_two]
      norm_num
    | 1 =>
      rw [fanPolyA_eq_fibPolyEval]
      simp [fibPolyEval_add_two]
      norm_num
    | l + 2 =>
      rw [show l + 2 + 2 = (l + 2) + 2 from rfl, fanPolyA_add_two (by omega),
        ih (l + 1) (by omega), ih l (by omega)]
      have h1 : (2 : R) ^ (l + 2) = 2 * (2 : R) ^ (l + 1) := by rw [pow_succ']
      have h2 : (2 : R) ^ (l + 1) = 2 * (2 : R) ^ l := by rw [pow_succ']
      rw [h1, h2]
      have hcomm : (2 : R) * (3 * (2 : R) ^ l) = 3 * (2 * (2 : R) ^ l) := by
        rw [← mul_assoc, ← mul_assoc]; norm_num
      have hsum : (2 : R) * (2 : R) ^ l + 2 * (2 : R) ^ l = 2 * (2 * (2 : R) ^ l) :=
        (two_mul ((2 : R) * (2 : R) ^ l)).symm
      rw [hcomm, ← mul_add, hsum]

end FibonacciPolynomialIdentities

/-! ### 2. Explicit Closed Forms for `k ∈ {2, 3, 4, 5}` (`cor:phi_k2`–`cor:phi_k5`) -/

section SmallKClosedForms

/-- **Corollary 9 (Case $k = 2$)** (`cor:phi_k2`, `main.tex:313–320`):
for `3 ≤ n` (`m = n - 1 ≥ 2`),
$r_2(\Phi_n) = \sum_{t=1}^{n-1} a_{n-1, t} = F_{n + 1}$. -/
theorem cor_fan_k2 {n : ℕ} (hn : 3 ≤ n) :
    bichromaticPartitionCount (fanGraph n) 2 =
      ∑ t ∈ Finset.Icc 1 (n - 1), fanBlockCount (n - 1) t ∧
    ∑ t ∈ Finset.Icc 1 (n - 1), fanBlockCount (n - 1) t = Nat.fib (n + 1) := by
  have h1 : bichromaticPartitionCount (fanGraph n) 2 =
      ∑ t ∈ Finset.Icc 1 (n - 1), fanBlockCount (n - 1) t := by
    rw [bichromaticPartitionCount_fanGraph_eq_sum hn le_rfl]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨t', rfl⟩ :=
      Nat.exists_eq_succ_of_ne_zero (n := t) (by have ht1 := (Finset.mem_Icc.mp ht).1; omega)
    rw [show 2 - 1 = 1 from rfl, Nat.stirlingSecond_one_right, mul_one]
  have h2 : ∑ t ∈ Finset.Icc 1 (n - 1), fanBlockCount (n - 1) t = Nat.fib (n + 1) := by
    have hsig := sigmaSum_eq_mul_fanPolyA (R := ℕ) (m := n - 1) 1
    simp only [Nat.cast_id, one_pow, mul_one, one_mul] at hsig
    rw [hsig, fanPolyA_at_one (by omega), show n - 1 + 2 = n + 1 by omega]
    simp only [Nat.cast_id]
  exact ⟨h1, h2⟩

/-- **Corollary 10 (Case $k = 3$, integer form)** (`cor:phi_k3`, `main.tex:353–359`):
for `3 ≤ n` (`m = n - 1 ≥ 2`),
$r_3(\Phi_n) = 3 \cdot 2^{n - 3} - F_{n + 1}$ in `ℤ`. -/
theorem cor_fan_k3_int {n : ℕ} (hn : 3 ≤ n) :
    (bichromaticPartitionCount (fanGraph n) 3 : ℤ) =
      3 * (2 : ℤ) ^ (n - 3) - (Nat.fib (n + 1) : ℤ) := by
  have hsum := bichromaticPartitionCount_fanGraph_eq_sum (n := n) (k := 3) hn (by omega)
  have hext :
      ∑ t ∈ Finset.Icc 2 (n - 1), fanBlockCount (n - 1) t * t.stirlingSecond 2 =
        ∑ t ∈ Finset.Icc 1 (n - 1), fanBlockCount (n - 1) t * t.stirlingSecond 2 := by
    refine Finset.sum_subset (fun t ht ↦ by simp only [Finset.mem_Icc] at ht ⊢; omega) ?_
    intro t ht hnot
    simp only [Finset.mem_Icc] at ht hnot
    have ht1 : t = 1 := by omega
    subst ht1
    simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : 1 < 2)]
  rw [hsum, hext]
  have hdouble :
      (2 : ℤ) * ((∑ t ∈ Finset.Icc 1 (n - 1),
          fanBlockCount (n - 1) t * t.stirlingSecond 2 : ℕ) : ℤ) =
        (∑ t ∈ Finset.Icc 1 (n - 1), (fanBlockCount (n - 1) t : ℤ) * (2 : ℤ) ^ t) -
          2 * (∑ t ∈ Finset.Icc 1 (n - 1), (fanBlockCount (n - 1) t : ℤ) * (1 : ℤ) ^ t) := by
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    rw [stirlingSecond_two ht1]
    have hpow : 1 ≤ 2 ^ (t - 1) := Nat.one_le_two_pow
    rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, one_pow, mul_one]
    have h2t : (2 : ℤ) ^ t = 2 * (2 : ℤ) ^ (t - 1) := by
      conv_lhs => rw [show t = t - 1 + 1 by omega, pow_succ, mul_comm]
    rw [h2t]
    ring
  rw [sigmaSum_eq_mul_fanPolyA (R := ℤ) (m := n - 1) 2,
    sigmaSum_eq_mul_fanPolyA (R := ℤ) (m := n - 1) 1,
    fanPolyA_at_two (R := ℤ) (by omega), fanPolyA_at_one (R := ℤ) (by omega),
    show n - 1 - 2 = n - 3 by omega, show n - 1 + 2 = n + 1 by omega] at hdouble
  linarith

/-- **Corollary 10 (Case $k = 3$, natural-number form)** (`cor:phi_k3`, `main.tex:353–359`):
for `3 ≤ n`, $r_3(\Phi_n) = 3 \cdot 2^{n - 3} - F_{n + 1}$ in `ℕ`. -/
theorem cor_fan_k3 {n : ℕ} (hn : 3 ≤ n) :
    bichromaticPartitionCount (fanGraph n) 3 = 3 * 2 ^ (n - 3) - Nat.fib (n + 1) := by
  have hint := cor_fan_k3_int hn
  have hle : Nat.fib (n + 1) ≤ 3 * 2 ^ (n - 3) := by
    have hnn : (0 : ℤ) ≤ (bichromaticPartitionCount (fanGraph n) 3 : ℤ) := Nat.cast_nonneg _
    have : (Nat.fib (n + 1) : ℤ) ≤ ((3 * 2 ^ (n - 3) : ℕ) : ℤ) := by
      push_cast; linarith
    exact Int.ofNat_le.mp this
  exact Nat.cast_injective (R := ℤ) (by rw [hint, Nat.cast_sub hle]; push_cast; rfl)

/-- Integer form of Corollary 12 (`cor:phi_k4`, `main.tex:431–438`):
for `3 ≤ n` (`m = n - 1 ≥ 2`), $2 \cdot r_4(\Phi_n) = A_3 - 2 A_2 + A_1$ in `ℤ`. -/
theorem two_mul_bichromaticPartitionCount_fanGraph_four_int {n : ℕ} (hn : 3 ≤ n) :
    (2 : ℤ) * (bichromaticPartitionCount (fanGraph n) 4 : ℤ) =
      fanPolyA (n - 1) (3 : ℤ) - 2 * fanPolyA (n - 1) (2 : ℤ) + fanPolyA (n - 1) (1 : ℤ) := by
  have hsum := bichromaticPartitionCount_fanGraph_eq_sum (n := n) (k := 4) hn (by omega)
  have hext :
      ∑ t ∈ Finset.Icc 3 (n - 1), fanBlockCount (n - 1) t * t.stirlingSecond 3 =
        ∑ t ∈ Finset.Icc 1 (n - 1), fanBlockCount (n - 1) t * t.stirlingSecond 3 := by
    refine Finset.sum_subset (fun t ht ↦ by simp only [Finset.mem_Icc] at ht ⊢; omega) ?_
    intro t ht hnot
    simp only [Finset.mem_Icc] at ht hnot
    rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : t < 3), mul_zero]
  rw [hsum, hext]
  have h6 :
      (6 : ℤ) * ((∑ t ∈ Finset.Icc 1 (n - 1),
          fanBlockCount (n - 1) t * t.stirlingSecond 3 : ℕ) : ℤ) =
        (∑ t ∈ Finset.Icc 1 (n - 1), (fanBlockCount (n - 1) t : ℤ) * (3 : ℤ) ^ t) -
        3 * (∑ t ∈ Finset.Icc 1 (n - 1), (fanBlockCount (n - 1) t : ℤ) * (2 : ℤ) ^ t) +
        3 * (∑ t ∈ Finset.Icc 1 (n - 1), (fanBlockCount (n - 1) t : ℤ) * (1 : ℤ) ^ t) := by
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hst := two_mul_stirlingSecond_three_int ht1
    have h3t : (3 : ℤ) ^ t = 3 * (3 : ℤ) ^ (t - 1) := by
      conv_lhs => rw [show t = t - 1 + 1 by omega, pow_succ, mul_comm]
    rw [h3t, one_pow, mul_one]
    have hmul : (6 : ℤ) * ((fanBlockCount (n - 1) t : ℤ) * (t.stirlingSecond 3 : ℤ)) =
        3 * (fanBlockCount (n - 1) t : ℤ) * ((2 : ℤ) * (t.stirlingSecond 3 : ℤ)) := by ring
    rw [hmul, hst]
    ring
  rw [sigmaSum_eq_mul_fanPolyA (R := ℤ) (m := n - 1) 3,
    sigmaSum_eq_mul_fanPolyA (R := ℤ) (m := n - 1) 2,
    sigmaSum_eq_mul_fanPolyA (R := ℤ) (m := n - 1) 1] at h6
  linarith

/-- **Corollary 12 (Case $k = 4$)** (`cor:phi_k4`, `main.tex:431–438`):
for `4 ≤ n` (`m = n - 1 ≥ 3`),
$r_4(\Phi_n) = \frac{1}{2}(A_3 - 2 A_2 + A_1)$ in `ℚ`. -/
theorem cor_fan_k4 {n : ℕ} (hn : 4 ≤ n) :
    (bichromaticPartitionCount (fanGraph n) 4 : ℚ) =
      (1 / 2 : ℚ) *
        (fanPolyA (n - 1) (3 : ℚ) - 2 * fanPolyA (n - 1) (2 : ℚ) + fanPolyA (n - 1) (1 : ℚ)) := by
  have h := congrArg (Int.castRingHom ℚ)
    (two_mul_bichromaticPartitionCount_fanGraph_four_int (n := n) (by omega))
  simp only [map_mul, map_add, map_sub, map_ofNat, map_natCast, map_fanPolyA, map_one] at h
  linarith

/-- Integer form of Corollary 13 (`cor:phi_k5`, `main.tex:472–487`):
for `3 ≤ n` (`m = n - 1 ≥ 2`), $6 \cdot r_5(\Phi_n) = A_4 - 3 A_3 + 3 A_2 - A_1$ in `ℤ`. -/
theorem six_mul_bichromaticPartitionCount_fanGraph_five_int {n : ℕ} (hn : 3 ≤ n) :
    (6 : ℤ) * (bichromaticPartitionCount (fanGraph n) 5 : ℤ) =
      fanPolyA (n - 1) (4 : ℤ) - 3 * fanPolyA (n - 1) (3 : ℤ) +
        3 * fanPolyA (n - 1) (2 : ℤ) - fanPolyA (n - 1) (1 : ℤ) := by
  have hsum := bichromaticPartitionCount_fanGraph_eq_sum (n := n) (k := 5) hn (by omega)
  have hext :
      ∑ t ∈ Finset.Icc 4 (n - 1), fanBlockCount (n - 1) t * t.stirlingSecond 4 =
        ∑ t ∈ Finset.Icc 1 (n - 1), fanBlockCount (n - 1) t * t.stirlingSecond 4 := by
    refine Finset.sum_subset (fun t ht ↦ by simp only [Finset.mem_Icc] at ht ⊢; omega) ?_
    intro t ht hnot
    simp only [Finset.mem_Icc] at ht hnot
    rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : t < 4), mul_zero]
  rw [hsum, hext]
  have h24 :
      (24 : ℤ) * ((∑ t ∈ Finset.Icc 1 (n - 1),
          fanBlockCount (n - 1) t * t.stirlingSecond 4 : ℕ) : ℤ) =
        (∑ t ∈ Finset.Icc 1 (n - 1), (fanBlockCount (n - 1) t : ℤ) * (4 : ℤ) ^ t) -
        4 * (∑ t ∈ Finset.Icc 1 (n - 1), (fanBlockCount (n - 1) t : ℤ) * (3 : ℤ) ^ t) +
        6 * (∑ t ∈ Finset.Icc 1 (n - 1), (fanBlockCount (n - 1) t : ℤ) * (2 : ℤ) ^ t) -
        4 * (∑ t ∈ Finset.Icc 1 (n - 1), (fanBlockCount (n - 1) t : ℤ) * (1 : ℤ) ^ t) := by
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hst := twentyFour_mul_stirlingSecond_four_int ht1
    rw [one_pow, mul_one]
    have hmul : (24 : ℤ) * ((fanBlockCount (n - 1) t : ℤ) * (t.stirlingSecond 4 : ℤ)) =
        (fanBlockCount (n - 1) t : ℤ) * ((24 : ℤ) * (t.stirlingSecond 4 : ℤ)) := by ring
    rw [hmul, hst]
    ring
  rw [sigmaSum_eq_mul_fanPolyA (R := ℤ) (m := n - 1) 4,
    sigmaSum_eq_mul_fanPolyA (R := ℤ) (m := n - 1) 3,
    sigmaSum_eq_mul_fanPolyA (R := ℤ) (m := n - 1) 2,
    sigmaSum_eq_mul_fanPolyA (R := ℤ) (m := n - 1) 1] at h24
  linarith

/-- **Corollary 13 (Case $k = 5$)** (`cor:phi_k5`, `main.tex:472–487`):
for `5 ≤ n` (`m = n - 1 ≥ 4`),
$r_5(\Phi_n) = \frac{1}{6}(A_4 - 3 A_3 + 3 A_2 - A_1)$ in `ℚ`. -/
theorem cor_fan_k5 {n : ℕ} (hn : 5 ≤ n) :
    (bichromaticPartitionCount (fanGraph n) 5 : ℚ) =
      (1 / 6 : ℚ) *
        (fanPolyA (n - 1) (4 : ℚ) - 3 * fanPolyA (n - 1) (3 : ℚ) +
          3 * fanPolyA (n - 1) (2 : ℚ) - fanPolyA (n - 1) (1 : ℚ)) := by
  have h := congrArg (Int.castRingHom ℚ)
    (six_mul_bichromaticPartitionCount_fanGraph_five_int (n := n) (by omega))
  simp only [map_mul, map_add, map_sub, map_ofNat, map_natCast, map_fanPolyA, map_one] at h
  linarith

end SmallKClosedForms

/-! ### 3. OEIS A390130 and A390131 Initial Segments (`main.tex:455–456`, `main.tex:504–505`) -/

section OEISValues

private lemma fibPolyEval_eval_succ (n : ℕ) (r : ℤ) :
    fibPolyEval (n + 2) r = fibPolyEval (n + 1) r + r * fibPolyEval n r :=
  fibPolyEval_add_two n r

private lemma fanPolyA_val_eq (m : ℕ) (r : ℤ) :
    fanPolyA m r = fibPolyEval m r + 2 * fibPolyEval (m - 1) r + fibPolyEval (m - 2) r :=
  fanPolyA_eq_fibPolyEval m r

private lemma r4_eq_of_int {n v : ℕ} (hn : 3 ≤ n)
    (h : fanPolyA (n - 1) (3 : ℤ) - 2 * fanPolyA (n - 1) (2 : ℤ) + fanPolyA (n - 1) (1 : ℤ) =
      2 * (v : ℤ)) :
    bichromaticPartitionCount (fanGraph n) 4 = v := by
  have h4 := two_mul_bichromaticPartitionCount_fanGraph_four_int hn
  omega

private lemma r5_eq_of_int {n v : ℕ} (hn : 3 ≤ n)
    (h : fanPolyA (n - 1) (4 : ℤ) - 3 * fanPolyA (n - 1) (3 : ℤ) +
        3 * fanPolyA (n - 1) (2 : ℤ) - fanPolyA (n - 1) (1 : ℤ) = 6 * (v : ℤ)) :
    bichromaticPartitionCount (fanGraph n) 5 = v := by
  have h5 := six_mul_bichromaticPartitionCount_fanGraph_five_int hn
  omega

/-- Initial values of OEIS A390130 (`main.tex:455–456`):
$r_4(\Phi_n)$ for $n = 6, 7, \dots, 13$ is `1, 5, 19, 61, 180, 500, 1335, 3459`. -/
theorem oeis_A390130_initial_values :
    [bichromaticPartitionCount (fanGraph 6) 4,
     bichromaticPartitionCount (fanGraph 7) 4,
     bichromaticPartitionCount (fanGraph 8) 4,
     bichromaticPartitionCount (fanGraph 9) 4,
     bichromaticPartitionCount (fanGraph 10) 4,
     bichromaticPartitionCount (fanGraph 11) 4,
     bichromaticPartitionCount (fanGraph 12) 4,
     bichromaticPartitionCount (fanGraph 13) 4] =
    [1, 5, 19, 61, 180, 500, 1335, 3459] := by
  have h6 : bichromaticPartitionCount (fanGraph 6) 4 = 1 :=
    r4_eq_of_int (by omega) (by
      simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one]
      norm_num)
  have h7 : bichromaticPartitionCount (fanGraph 7) 4 = 5 :=
    r4_eq_of_int (by omega) (by
      simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one]
      norm_num)
  have h8 : bichromaticPartitionCount (fanGraph 8) 4 = 19 :=
    r4_eq_of_int (by omega) (by
      simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one]
      norm_num)
  have h9 : bichromaticPartitionCount (fanGraph 9) 4 = 61 :=
    r4_eq_of_int (by omega) (by
      simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one]
      norm_num)
  have h10 : bichromaticPartitionCount (fanGraph 10) 4 = 180 :=
    r4_eq_of_int (by omega) (by
      simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one]
      norm_num)
  have h11 : bichromaticPartitionCount (fanGraph 11) 4 = 500 :=
    r4_eq_of_int (by omega) (by
      simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one]
      norm_num)
  have h12 : bichromaticPartitionCount (fanGraph 12) 4 = 1335 :=
    r4_eq_of_int (by omega) (by
      simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one]
      norm_num)
  have h13 : bichromaticPartitionCount (fanGraph 13) 4 = 3459 :=
    r4_eq_of_int (by omega) (by
      simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one]
      norm_num)
  rw [h6, h7, h8, h9, h10, h11, h12, h13]

/-- Initial values of OEIS A390131 (`main.tex:504–505`):
$r_5(\Phi_n)$ for $n = 8, 9, \dots, 15$ is `1, 6, 29, 114, 410, 1366, 4341, 13264`. -/
theorem oeis_A390131_initial_values :
    [bichromaticPartitionCount (fanGraph 8) 5,
     bichromaticPartitionCount (fanGraph 9) 5,
     bichromaticPartitionCount (fanGraph 10) 5,
     bichromaticPartitionCount (fanGraph 11) 5,
     bichromaticPartitionCount (fanGraph 12) 5,
     bichromaticPartitionCount (fanGraph 13) 5,
     bichromaticPartitionCount (fanGraph 14) 5,
     bichromaticPartitionCount (fanGraph 15) 5] =
    [1, 6, 29, 114, 410, 1366, 4341, 13264] := by
  have h8 : bichromaticPartitionCount (fanGraph 8) 5 = 1 :=
    r5_eq_of_int (by omega) (by
      simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one]
      norm_num)
  have h9 : bichromaticPartitionCount (fanGraph 9) 5 = 6 :=
    r5_eq_of_int (by omega) (by
      simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one]
      norm_num)
  have h10 : bichromaticPartitionCount (fanGraph 10) 5 = 29 :=
    r5_eq_of_int (by omega) (by
      simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one]
      norm_num)
  have h11 : bichromaticPartitionCount (fanGraph 11) 5 = 114 :=
    r5_eq_of_int (by omega) (by
      simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one]
      norm_num)
  have h12 : bichromaticPartitionCount (fanGraph 12) 5 = 410 :=
    r5_eq_of_int (by omega) (by
      simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one]
      norm_num)
  have h13 : bichromaticPartitionCount (fanGraph 13) 5 = 1366 :=
    r5_eq_of_int (by omega) (by
      simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one]
      norm_num)
  have h14 : bichromaticPartitionCount (fanGraph 14) 5 = 4341 :=
    r5_eq_of_int (by omega) (by
      simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one]
      norm_num)
  have h15 : bichromaticPartitionCount (fanGraph 15) 5 = 13264 :=
    r5_eq_of_int (by omega) (by
      simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one]
      norm_num)
  rw [h8, h9, h10, h11, h12, h13, h14, h15]

end OEISValues

/-! ### 4. Binet-Type Exponential Forms and Kotesovec's Formula (`main.tex:460–469`, `512–522`) -/

section BinetAndKotesovec

/-- Positive characteristic root $\alpha_r = \frac{1 + \sqrt{1 + 4r}}{2}$ of $t^2 - t - r = 0$
(`main.tex:513`). -/
noncomputable def binetAlpha (r : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * r)) / 2

/-- Conjugate characteristic root $\beta_r = \frac{1 - \sqrt{1 + 4r}}{2}$ of $t^2 - t - r = 0$
(`main.tex:513`). -/
noncomputable def binetBeta (r : ℝ) : ℝ :=
  (1 - Real.sqrt (1 + 4 * r)) / 2

/-- Difference of the Binet characteristic roots: $\alpha_r - \beta_r = \sqrt{1 + 4r}$. -/
theorem binetAlpha_sub_binetBeta (r : ℝ) :
    binetAlpha r - binetBeta r = Real.sqrt (1 + 4 * r) := by
  unfold binetAlpha binetBeta
  ring

/-- Sum of the Binet characteristic roots: $\alpha_r + \beta_r = 1$. -/
theorem binetAlpha_add_binetBeta (r : ℝ) :
    binetAlpha r + binetBeta r = 1 := by
  unfold binetAlpha binetBeta
  ring

/-- Characteristic equation for $\alpha_r$: $\alpha_r^2 = \alpha_r + r$ for $1 + 4r \ge 0$. -/
theorem binetAlpha_sq {r : ℝ} (hr : 0 ≤ 1 + 4 * r) :
    binetAlpha r ^ 2 = binetAlpha r + r := by
  unfold binetAlpha
  have hsq : Real.sqrt (1 + 4 * r) ^ 2 = 1 + 4 * r := Real.sq_sqrt hr
  nlinarith

/-- Characteristic equation for $\beta_r$: $\beta_r^2 = \beta_r + r$ for $1 + 4r \ge 0$. -/
theorem binetBeta_sq {r : ℝ} (hr : 0 ≤ 1 + 4 * r) :
    binetBeta r ^ 2 = binetBeta r + r := by
  unfold binetBeta
  have hsq : Real.sqrt (1 + 4 * r) ^ 2 = 1 + 4 * r := Real.sq_sqrt hr
  nlinarith

/-- Product of the Binet characteristic roots: $\alpha_r \beta_r = -r$ for $1 + 4r \ge 0$. -/
theorem binetAlpha_mul_binetBeta {r : ℝ} (hr : 0 ≤ 1 + 4 * r) :
    binetAlpha r * binetBeta r = -r := by
  unfold binetAlpha binetBeta
  have hsq : Real.sqrt (1 + 4 * r) ^ 2 = 1 + 4 * r := Real.sq_sqrt hr
  nlinarith

/-- **Remark (Binet-type exponential form for $F_\ell(r)$)** (`main.tex:512–516`):
for any `r : ℝ` with `0 < 1 + 4 * r` (in particular all `r ≥ 1`) and `l : ℕ`,
$F_\ell(r) = \frac{\alpha_r^\ell - \beta_r^\ell}{\alpha_r - \beta_r}$. -/
theorem binet_fibPolyEval {r : ℝ} (hr : 0 < 1 + 4 * r) (l : ℕ) :
    fibPolyEval l r = (binetAlpha r ^ l - binetBeta r ^ l) / (binetAlpha r - binetBeta r) := by
  have hne : binetAlpha r - binetBeta r ≠ 0 := by
    rw [binetAlpha_sub_binetBeta]
    exact (Real.sqrt_pos.mpr hr).ne'
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    match l with
    | 0 => simp
    | 1 => simp [div_self hne]
    | k + 2 =>
      rw [fibPolyEval_add_two, ih (k + 1) (by omega), ih k (by omega)]
      have hα := binetAlpha_sq hr.le
      have hβ := binetBeta_sq hr.le
      have hαp : binetAlpha r ^ (k + 2) = binetAlpha r ^ (k + 1) + r * binetAlpha r ^ k := by
        calc
          binetAlpha r ^ (k + 2) = binetAlpha r ^ k * binetAlpha r ^ 2 := by ring
          _ = binetAlpha r ^ k * (binetAlpha r + r) := by rw [hα]
          _ = binetAlpha r ^ (k + 1) + r * binetAlpha r ^ k := by ring
      have hβp : binetBeta r ^ (k + 2) = binetBeta r ^ (k + 1) + r * binetBeta r ^ k := by
        calc
          binetBeta r ^ (k + 2) = binetBeta r ^ k * binetBeta r ^ 2 := by ring
          _ = binetBeta r ^ k * (binetBeta r + r) := by rw [hβ]
          _ = binetBeta r ^ (k + 1) + r * binetBeta r ^ k := by ring
      rw [hαp, hβp]
      field_simp [hne]
      ring

/-- **Remark (Binet-type exponential form for $A_r$)** (`main.tex:517–520`):
for `0 < 1 + 4 * r` and `2 ≤ m`,
$A_r = \frac{1}{\alpha_r - \beta_r}
(\alpha_r^{m-2}(\alpha_r + 1)^2 - \beta_r^{m-2}(\beta_r + 1)^2)$. -/
theorem binet_fanPolyA {r : ℝ} (hr : 0 < 1 + 4 * r) {m : ℕ} (hm : 2 ≤ m) :
    fanPolyA m r =
      (binetAlpha r ^ (m - 2) * (binetAlpha r + 1) ^ 2 -
        binetBeta r ^ (m - 2) * (binetBeta r + 1) ^ 2) / (binetAlpha r - binetBeta r) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [Nat.add_sub_cancel, fanPolyA_eq_fibPolyEval, show k + 2 - 1 = k + 1 by omega,
    show k + 2 - 2 = k by omega, binet_fibPolyEval hr (k + 2), binet_fibPolyEval hr (k + 1),
    binet_fibPolyEval hr k]
  have hne : binetAlpha r - binetBeta r ≠ 0 := by
    rw [binetAlpha_sub_binetBeta]
    exact (Real.sqrt_pos.mpr hr).ne'
  field_simp [hne]
  ring

/-- **Remark (Kotesovec's exponential formula for $r_4(\Phi_n)$)** (`main.tex:460–469`):
for `6 ≤ n`, $r_4(\Phi_n)$ equals Kotesovec's explicit radical linear combination of
$(1 \pm \sqrt{5})^n$, $(1 \pm \sqrt{13})^n$, and $4^n$ divided by
$1755 (229\sqrt{5} - 261) \cdot 2^{n + 3}$. -/
theorem kotesovec_fanGraph_four {n : ℕ} (hn : 6 ≤ n) :
    (bichromaticPartitionCount (fanGraph n) 4 : ℝ) =
      (1 / (1755 * (229 * Real.sqrt 5 - 261) * (2 : ℝ) ^ (n + 3))) *
        (1404 * (703 * Real.sqrt 5 - 1225) * (1 - Real.sqrt 5) ^ n +
         2808 * (221 * Real.sqrt 5 - 40) * (Real.sqrt 5 + 1) ^ n +
         5 * (229 * Real.sqrt 5 - 261) *
           ((182 - 46 * Real.sqrt 13) * (1 - Real.sqrt 13) ^ n -
            1053 * (4 : ℝ) ^ n +
            2 * (23 * Real.sqrt 13 + 91) * (Real.sqrt 13 + 1) ^ n)) := by
  have hfour_int := congrArg (Int.castRingHom ℝ)
    (two_mul_bichromaticPartitionCount_fanGraph_four_int (n := n) (by omega))
  simp only [map_mul, map_add, map_sub, map_ofNat, map_natCast, map_fanPolyA, map_one] at hfour_int
  have hfour : (bichromaticPartitionCount (fanGraph n) 4 : ℝ) =
      (1 / 2 : ℝ) * (fanPolyA (n - 1) (3 : ℝ) - 2 * fanPolyA (n - 1) (2 : ℝ) +
        fanPolyA (n - 1) (1 : ℝ)) := by linarith
  rw [hfour, fanPolyA_at_two (R := ℝ) (by omega),
    binet_fanPolyA (r := 3) (by norm_num) (by omega),
    binet_fanPolyA (r := 1) (by norm_num) (by omega)]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h5ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h13ne : Real.sqrt 13 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcne : 229 * Real.sqrt 5 - 261 ≠ 0 := by
    intro h
    have h1 : 229 * Real.sqrt 5 = 261 := by linarith
    have h2 : (229 * Real.sqrt 5) ^ 2 = 261 ^ 2 := by rw [h1]
    nlinarith
  have hdiff1 : binetAlpha 1 - binetBeta 1 = Real.sqrt 5 := by
    rw [binetAlpha_sub_binetBeta]; norm_num
  have hdiff3 : binetAlpha 3 - binetBeta 3 = Real.sqrt 13 := by
    rw [binetAlpha_sub_binetBeta]; norm_num
  rw [hdiff1, hdiff3, show n - 1 - 2 = n - 3 by omega]
  have hα1_pow : binetAlpha 1 ^ (n - 3) =
      (Real.sqrt 5 + 1) ^ n / (2 : ℝ) ^ n * (-binetBeta 1) ^ 3 := by
    have hprod : binetAlpha 1 * (-binetBeta 1) = 1 := by
      have := binetAlpha_mul_binetBeta (r := 1) (by norm_num)
      linarith
    have hbase : binetAlpha 1 = (Real.sqrt 5 + 1) / 2 := by
      unfold binetAlpha; norm_num; ring
    have hpow : binetAlpha 1 ^ n = (Real.sqrt 5 + 1) ^ n / (2 : ℝ) ^ n := by
      rw [hbase, div_pow]
    rw [← hpow]
    calc
      binetAlpha 1 ^ (n - 3) = binetAlpha 1 ^ (n - 3) * (binetAlpha 1 * (-binetBeta 1)) ^ 3 := by
        rw [hprod, one_pow, mul_one]
      _ = binetAlpha 1 ^ ((n - 3) + 3) * (-binetBeta 1) ^ 3 := by rw [mul_pow, pow_add]; ring
      _ = binetAlpha 1 ^ n * (-binetBeta 1) ^ 3 := by rw [Nat.sub_add_cancel (by omega)]
  have hβ1_pow : binetBeta 1 ^ (n - 3) =
      (1 - Real.sqrt 5) ^ n / (2 : ℝ) ^ n * (-binetAlpha 1) ^ 3 := by
    have hprod : binetBeta 1 * (-binetAlpha 1) = 1 := by
      have := binetAlpha_mul_binetBeta (r := 1) (by norm_num)
      linarith
    have hbase : binetBeta 1 = (1 - Real.sqrt 5) / 2 := by
      unfold binetBeta; norm_num
    have hpow : binetBeta 1 ^ n = (1 - Real.sqrt 5) ^ n / (2 : ℝ) ^ n := by
      rw [hbase, div_pow]
    rw [← hpow]
    calc
      binetBeta 1 ^ (n - 3) = binetBeta 1 ^ (n - 3) * (binetBeta 1 * (-binetAlpha 1)) ^ 3 := by
        rw [hprod, one_pow, mul_one]
      _ = binetBeta 1 ^ ((n - 3) + 3) * (-binetAlpha 1) ^ 3 := by rw [mul_pow, pow_add]; ring
      _ = binetBeta 1 ^ n * (-binetAlpha 1) ^ 3 := by rw [Nat.sub_add_cancel (by omega)]
  have hα3_pow : binetAlpha 3 ^ (n - 3) =
      (Real.sqrt 13 + 1) ^ n / (2 : ℝ) ^ n * (-binetBeta 3) ^ 3 / 27 := by
    have hprod : binetAlpha 3 * (-binetBeta 3) = 3 := by
      have := binetAlpha_mul_binetBeta (r := 3) (by norm_num)
      linarith
    have hbase : binetAlpha 3 = (Real.sqrt 13 + 1) / 2 := by
      unfold binetAlpha; norm_num; ring
    have hpow : binetAlpha 3 ^ n = (Real.sqrt 13 + 1) ^ n / (2 : ℝ) ^ n := by
      rw [hbase, div_pow]
    rw [← hpow]
    calc
      binetAlpha 3 ^ (n - 3) =
          binetAlpha 3 ^ (n - 3) * (binetAlpha 3 * (-binetBeta 3)) ^ 3 / 27 := by
        rw [hprod]; norm_num
      _ = binetAlpha 3 ^ ((n - 3) + 3) * (-binetBeta 3) ^ 3 / 27 := by rw [mul_pow, pow_add]; ring
      _ = binetAlpha 3 ^ n * (-binetBeta 3) ^ 3 / 27 := by rw [Nat.sub_add_cancel (by omega)]
  have hβ3_pow : binetBeta 3 ^ (n - 3) =
      (1 - Real.sqrt 13) ^ n / (2 : ℝ) ^ n * (-binetAlpha 3) ^ 3 / 27 := by
    have hprod : binetBeta 3 * (-binetAlpha 3) = 3 := by
      have := binetAlpha_mul_binetBeta (r := 3) (by norm_num)
      linarith
    have hbase : binetBeta 3 = (1 - Real.sqrt 13) / 2 := by
      unfold binetBeta; norm_num
    have hpow : binetBeta 3 ^ n = (1 - Real.sqrt 13) ^ n / (2 : ℝ) ^ n := by
      rw [hbase, div_pow]
    rw [← hpow]
    calc
      binetBeta 3 ^ (n - 3) =
          binetBeta 3 ^ (n - 3) * (binetBeta 3 * (-binetAlpha 3)) ^ 3 / 27 := by
        rw [hprod]; norm_num
      _ = binetBeta 3 ^ ((n - 3) + 3) * (-binetAlpha 3) ^ 3 / 27 := by rw [mul_pow, pow_add]; ring
      _ = binetBeta 3 ^ n * (-binetAlpha 3) ^ 3 / 27 := by rw [Nat.sub_add_cancel (by omega)]
  have h2pow : (2 : ℝ) ^ (n - 3) = (4 : ℝ) ^ n / (2 : ℝ) ^ (n + 3) := by
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    rw [h4, pow_add, show (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 3) * (2 : ℝ) ^ 3 by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]]
    field_simp
  have h5_3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
    calc Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 := by ring
      _ = 5 * Real.sqrt 5 := by rw [hsq5]
  have h5_4 : Real.sqrt 5 ^ 4 = 25 := by
    calc Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 := by ring
      _ = 25 := by rw [hsq5]; norm_num
  have h5_5 : Real.sqrt 5 ^ 5 = 25 * Real.sqrt 5 := by
    calc Real.sqrt 5 ^ 5 = Real.sqrt 5 ^ 4 * Real.sqrt 5 := by ring
      _ = 25 * Real.sqrt 5 := by rw [h5_4]
  have h5_6 : Real.sqrt 5 ^ 6 = 125 := by
    calc Real.sqrt 5 ^ 6 = (Real.sqrt 5 ^ 2) ^ 3 := by ring
      _ = 125 := by rw [hsq5]; norm_num
  have h13_3 : Real.sqrt 13 ^ 3 = 13 * Real.sqrt 13 := by
    calc Real.sqrt 13 ^ 3 = Real.sqrt 13 ^ 2 * Real.sqrt 13 := by ring
      _ = 13 * Real.sqrt 13 := by rw [hsq13]
  have h13_4 : Real.sqrt 13 ^ 4 = 169 := by
    calc Real.sqrt 13 ^ 4 = (Real.sqrt 13 ^ 2) ^ 2 := by ring
      _ = 169 := by rw [hsq13]; norm_num
  have h13_5 : Real.sqrt 13 ^ 5 = 169 * Real.sqrt 13 := by
    calc Real.sqrt 13 ^ 5 = Real.sqrt 13 ^ 4 * Real.sqrt 13 := by ring
      _ = 169 * Real.sqrt 13 := by rw [h13_4]
  have hcoeff_a1 :
      (-binetBeta 1) ^ 3 * (binetAlpha 1 + 1) ^ 2 / (2 * Real.sqrt 5) =
        2808 * (221 * Real.sqrt 5 - 40) / (1755 * (229 * Real.sqrt 5 - 261) * 8) := by
    unfold binetAlpha binetBeta
    rw [show (1 : ℝ) + 4 * 1 = 5 by norm_num, div_eq_div_iff (mul_ne_zero (by norm_num) h5ne)
      (mul_ne_zero (mul_ne_zero (by norm_num) hcne) (by norm_num))]
    ring_nf
    rw [hsq5, h5_3, h5_4, h5_5, h5_6]
    ring
  have hcoeff_b1 :
      -((-binetAlpha 1) ^ 3 * (binetBeta 1 + 1) ^ 2) / (2 * Real.sqrt 5) =
        1404 * (703 * Real.sqrt 5 - 1225) / (1755 * (229 * Real.sqrt 5 - 261) * 8) := by
    unfold binetAlpha binetBeta
    rw [show (1 : ℝ) + 4 * 1 = 5 by norm_num, div_eq_div_iff (mul_ne_zero (by norm_num) h5ne)
      (mul_ne_zero (mul_ne_zero (by norm_num) hcne) (by norm_num))]
    ring_nf
    rw [hsq5, h5_3, h5_4, h5_5, h5_6]
    ring
  have hcoeff_a3 :
      (-binetBeta 3) ^ 3 * (binetAlpha 3 + 1) ^ 2 / (54 * Real.sqrt 13) =
        2 * (23 * Real.sqrt 13 + 91) / (351 * 8) := by
    unfold binetAlpha binetBeta
    rw [show (1 : ℝ) + 4 * 3 = 13 by norm_num,
      div_eq_div_iff (mul_ne_zero (by norm_num) h13ne) (by norm_num)]
    ring_nf
    rw [hsq13, h13_3, h13_4, h13_5]
    ring
  have hcoeff_b3 :
      -((-binetAlpha 3) ^ 3 * (binetBeta 3 + 1) ^ 2) / (54 * Real.sqrt 13) =
        (182 - 46 * Real.sqrt 13) / (351 * 8) := by
    unfold binetAlpha binetBeta
    rw [show (1 : ℝ) + 4 * 3 = 13 by norm_num,
      div_eq_div_iff (mul_ne_zero (by norm_num) h13ne) (by norm_num)]
    ring_nf
    rw [hsq13, h13_3, h13_4, h13_5]
    ring
  rw [hα1_pow, hβ1_pow, hα3_pow, hβ3_pow, h2pow, pow_add (2 : ℝ) n 3]
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h23 : (2 : ℝ) ^ 3 = 8 := by norm_num
  have hdenom : 1755 * (229 * Real.sqrt 5 - 261) * ((2 : ℝ) ^ n * 8) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hcne) (mul_ne_zero h2n_ne (by norm_num))
  rw [h23]
  calc
    (1 / 2 : ℝ) *
        (((Real.sqrt 13 + 1) ^ n / (2 : ℝ) ^ n * (-binetBeta 3) ^ 3 / 27 *
            (binetAlpha 3 + 1) ^ 2 -
          (1 - Real.sqrt 13) ^ n / (2 : ℝ) ^ n * (-binetAlpha 3) ^ 3 / 27 *
            (binetBeta 3 + 1) ^ 2) / Real.sqrt 13 -
         2 * (3 * ((4 : ℝ) ^ n / ((2 : ℝ) ^ n * 8))) +
         ((Real.sqrt 5 + 1) ^ n / (2 : ℝ) ^ n * (-binetBeta 1) ^ 3 * (binetAlpha 1 + 1) ^ 2 -
          (1 - Real.sqrt 5) ^ n / (2 : ℝ) ^ n * (-binetAlpha 1) ^ 3 * (binetBeta 1 + 1) ^ 2) /
           Real.sqrt 5)
      = (Real.sqrt 13 + 1) ^ n / (2 : ℝ) ^ n *
          ((-binetBeta 3) ^ 3 * (binetAlpha 3 + 1) ^ 2 / (54 * Real.sqrt 13)) +
        (1 - Real.sqrt 13) ^ n / (2 : ℝ) ^ n *
          (-((-binetAlpha 3) ^ 3 * (binetBeta 3 + 1) ^ 2) / (54 * Real.sqrt 13)) -
        3 * ((4 : ℝ) ^ n / ((2 : ℝ) ^ n * 8)) +
        (Real.sqrt 5 + 1) ^ n / (2 : ℝ) ^ n *
          ((-binetBeta 1) ^ 3 * (binetAlpha 1 + 1) ^ 2 / (2 * Real.sqrt 5)) +
        (1 - Real.sqrt 5) ^ n / (2 : ℝ) ^ n *
          (-((-binetAlpha 1) ^ 3 * (binetBeta 1 + 1) ^ 2) / (2 * Real.sqrt 5)) := by ring
    _ = (Real.sqrt 13 + 1) ^ n / (2 : ℝ) ^ n * (2 * (23 * Real.sqrt 13 + 91) / (351 * 8)) +
        (1 - Real.sqrt 13) ^ n / (2 : ℝ) ^ n * ((182 - 46 * Real.sqrt 13) / (351 * 8)) -
        3 * ((4 : ℝ) ^ n / ((2 : ℝ) ^ n * 8)) +
        (Real.sqrt 5 + 1) ^ n / (2 : ℝ) ^ n *
          (2808 * (221 * Real.sqrt 5 - 40) / (1755 * (229 * Real.sqrt 5 - 261) * 8)) +
        (1 - Real.sqrt 5) ^ n / (2 : ℝ) ^ n *
          (1404 * (703 * Real.sqrt 5 - 1225) / (1755 * (229 * Real.sqrt 5 - 261) * 8)) := by
          rw [hcoeff_a3, hcoeff_b3, hcoeff_a1, hcoeff_b1]
    _ = (1 / (1755 * (229 * Real.sqrt 5 - 261) * ((2 : ℝ) ^ n * 8))) *
          (1404 * (703 * Real.sqrt 5 - 1225) * (1 - Real.sqrt 5) ^ n +
           2808 * (221 * Real.sqrt 5 - 40) * (Real.sqrt 5 + 1) ^ n +
           5 * (229 * Real.sqrt 5 - 261) *
             ((182 - 46 * Real.sqrt 13) * (1 - Real.sqrt 13) ^ n -
              1053 * (4 : ℝ) ^ n +
              2 * (23 * Real.sqrt 13 + 91) * (Real.sqrt 13 + 1) ^ n)) := by
          apply mul_left_cancel₀ hdenom
          have hrhs :
              1755 * (229 * Real.sqrt 5 - 261) * ((2 : ℝ) ^ n * 8) *
                (1 / (1755 * (229 * Real.sqrt 5 - 261) * ((2 : ℝ) ^ n * 8))) = 1 :=
            mul_one_div_cancel hdenom
          rw [← mul_assoc (1755 * (229 * Real.sqrt 5 - 261) * ((2 : ℝ) ^ n * 8)), hrhs, one_mul]
          have h1 : 1755 * (229 * Real.sqrt 5 - 261) * ((2 : ℝ) ^ n * 8) *
              ((Real.sqrt 13 + 1) ^ n / (2 : ℝ) ^ n *
                (2 * (23 * Real.sqrt 13 + 91) / (351 * 8))) =
              5 * (229 * Real.sqrt 5 - 261) *
                (2 * (23 * Real.sqrt 13 + 91) * (Real.sqrt 13 + 1) ^ n) := by
            field_simp [h2n_ne]; ring
          have h2 : 1755 * (229 * Real.sqrt 5 - 261) * ((2 : ℝ) ^ n * 8) *
              ((1 - Real.sqrt 13) ^ n / (2 : ℝ) ^ n * ((182 - 46 * Real.sqrt 13) / (351 * 8))) =
              5 * (229 * Real.sqrt 5 - 261) *
                ((182 - 46 * Real.sqrt 13) * (1 - Real.sqrt 13) ^ n) := by
            field_simp [h2n_ne]; ring
          have h3 : 1755 * (229 * Real.sqrt 5 - 261) * ((2 : ℝ) ^ n * 8) *
              (3 * ((4 : ℝ) ^ n / ((2 : ℝ) ^ n * 8))) =
              5 * (229 * Real.sqrt 5 - 261) * (1053 * (4 : ℝ) ^ n) := by
            field_simp [h2n_ne]; ring
          have h4 : 1755 * (229 * Real.sqrt 5 - 261) * ((2 : ℝ) ^ n * 8) *
              ((Real.sqrt 5 + 1) ^ n / (2 : ℝ) ^ n *
                (2808 * (221 * Real.sqrt 5 - 40) / (1755 * (229 * Real.sqrt 5 - 261) * 8))) =
              2808 * (221 * Real.sqrt 5 - 40) * (Real.sqrt 5 + 1) ^ n := by
            have hd2 : 1755 * (229 * Real.sqrt 5 - 261) * 8 ≠ 0 :=
              mul_ne_zero (mul_ne_zero (by norm_num) hcne) (by norm_num)
            calc
              1755 * (229 * Real.sqrt 5 - 261) * ((2 : ℝ) ^ n * 8) *
                  ((Real.sqrt 5 + 1) ^ n / (2 : ℝ) ^ n *
                    (2808 * (221 * Real.sqrt 5 - 40) /
                      (1755 * (229 * Real.sqrt 5 - 261) * 8)))
                = ((2 : ℝ) ^ n * ((Real.sqrt 5 + 1) ^ n / (2 : ℝ) ^ n)) *
                  ((1755 * (229 * Real.sqrt 5 - 261) * 8) *
                    (2808 * (221 * Real.sqrt 5 - 40) /
                      (1755 * (229 * Real.sqrt 5 - 261) * 8))) := by ring
              _ = (Real.sqrt 5 + 1) ^ n * (2808 * (221 * Real.sqrt 5 - 40)) := by
                rw [mul_div_cancel₀ _ h2n_ne, mul_div_cancel₀ _ hd2]
              _ = 2808 * (221 * Real.sqrt 5 - 40) * (Real.sqrt 5 + 1) ^ n := by ring
          have h5 : 1755 * (229 * Real.sqrt 5 - 261) * ((2 : ℝ) ^ n * 8) *
              ((1 - Real.sqrt 5) ^ n / (2 : ℝ) ^ n *
                (1404 * (703 * Real.sqrt 5 - 1225) / (1755 * (229 * Real.sqrt 5 - 261) * 8))) =
              1404 * (703 * Real.sqrt 5 - 1225) * (1 - Real.sqrt 5) ^ n := by
            have hd2 : 1755 * (229 * Real.sqrt 5 - 261) * 8 ≠ 0 :=
              mul_ne_zero (mul_ne_zero (by norm_num) hcne) (by norm_num)
            calc
              1755 * (229 * Real.sqrt 5 - 261) * ((2 : ℝ) ^ n * 8) *
                  ((1 - Real.sqrt 5) ^ n / (2 : ℝ) ^ n *
                    (1404 * (703 * Real.sqrt 5 - 1225) /
                      (1755 * (229 * Real.sqrt 5 - 261) * 8)))
                = ((2 : ℝ) ^ n * ((1 - Real.sqrt 5) ^ n / (2 : ℝ) ^ n)) *
                  ((1755 * (229 * Real.sqrt 5 - 261) * 8) *
                    (1404 * (703 * Real.sqrt 5 - 1225) /
                      (1755 * (229 * Real.sqrt 5 - 261) * 8))) := by ring
              _ = (1 - Real.sqrt 5) ^ n * (1404 * (703 * Real.sqrt 5 - 1225)) := by
                rw [mul_div_cancel₀ _ h2n_ne, mul_div_cancel₀ _ hd2]
              _ = 1404 * (703 * Real.sqrt 5 - 1225) * (1 - Real.sqrt 5) ^ n := by ring
          rw [mul_add, mul_add, mul_sub, mul_add, h1, h2, h3, h4, h5]
          ring

end BinetAndKotesovec

end Papers.arxiv_2512_07120
