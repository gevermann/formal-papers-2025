module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Es-said En-naoui, "The Modular Energy
   Function: Exact Identities and a Primality Equivalence", arXiv:2509.10592 (v1),
   https://arxiv.org/abs/2509.10592v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10592.BoundsAndDiagonal
public import Papers.arxiv_2509_10592.CongruencesAndRecursions
public import TauCeti.NumberTheory.LcmUpto

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Modular Energy Function: Parameter Regimes, Primes, and LCM Periodicity

This module formalizes Section 9 of `Modular_energy_function.tex`
(`arXiv:2509.10592v1`), covering the regimes $n < m$ and $n > m$, the simple form of the block
recursion, prime argument and prime cutoff identities, LCM periodicity and monotonicity, and
verified counterexamples and repairs for the two errata in Section 9.

## Main declarations

* `modularEnergy_of_le`, `modularEnergy_of_lt`, `sum_mod_eq_of_lt`, `modularEnergy_add_of_le`:
  truncation and linear tail formula $E_m(n) = E_n(n) + (m - n) n$ for $n \le m$ (`prop:nlessm`).
* `quotientLevelSet_eq_empty_of_lt_div`, `quotient_grouping_of_pos`,
  `paper_prop_ngtm_counterexample`, `paper_prop_ngtm_strict_gt`: quotient decomposition in the
  regime $n > m$, counterexample at $(m, n) = (2, 3)$ and general strict inequality showing that
  nonempty quotient level sets lie in $\lfloor n / m \rfloor \le q \le n$ rather than
  $1 \le q \le \lfloor n / m \rfloor$ (`prop:ngtm`).
* `blockRecursion_simple`, `blockRecursion_simple_int`: simple form of the block recursion
  for $n = qm + r$ (`cor:blocksimple`).
* `modularEnergy_prime_right_ge`, `modularEnergy_prime_right_lt`, `prime_div_eq_one_of_half_lt`,
  `prime_div_eq_zero_of_lt`, `two_le_prime_div_of_le_half`, `modularEnergy_prime_right_split`:
  identities and quotient simplifications when $n = p$ is prime (`prop:nprime`).
* `modularEnergy_prime_left_floor_sum`, `modularEnergy_prime_left_eq_pred_of_dvd`,
  `modularEnergy_prime_left_modEq_of_dvd`, `paper_prop_mprime_counterexample_three`,
  `paper_prop_mprime_false_for_all_odd_primes`, `modularEnergy_two_modEq_zero_of_dvd`:
  identities when $m = p$ is prime, counterexamples at $p = 3$ and for every odd prime $p$
  showing $p \mid n \not\Rightarrow E_p(n) \equiv 0 \pmod p$, and exact validity at $p = 2$
  (`prop:mprime`).
* `intModularEnergy_add_lcmUpto`, `modularEnergy_add_lcmUpto`,
  `intModularEnergy_eq_of_modEq_lcmUpto`, `modularEnergy_eq_of_modEq_lcmUpto`: periodicity of
  $E_m(n)$ modulo $L_m = \mathrm{lcm}(1, \dots, m)$ (`prop:periodicity-lcm`).
* `lcmUpto_dvd_lcmUpto_of_le`, `modEq_lcmUpto_of_le`, `nat_modEq_lcmUpto_of_le`,
  `extremal_upper_compat`, `nat_extremal_upper_compat`, `extremal_zero_compat`,
  `nat_extremal_zero_compat`: monotonicity of $L_m$ and compatibility of extremal residue
  classes across $m_1 \le m_2$ (`prop:lcm-monotone`, `cor:extremal-compat`).

## Source correspondence

Corresponds to Section 9 of `Modular_energy_function.tex`
(`arXiv:2509.10592v1`, lines 510--645):
* `\label{prop:nlessm}` (lines 514--531): `modularEnergy_of_le`, `modularEnergy_of_lt`,
  `sum_mod_eq_of_lt`, `modularEnergy_add_of_le`.
* `\label{prop:ngtm}` (lines 533--546): `quotientLevelSet_eq_empty_of_lt_div`,
  `quotient_grouping_of_pos`, `paper_prop_ngtm_counterexample`, `paper_prop_ngtm_strict_gt`.
* `\label{cor:blocksimple}` (lines 548--557): `blockRecursion_simple`, `blockRecursion_simple_int`.
* `\label{prop:nprime}` (lines 559--586): `modularEnergy_prime_right_ge`,
  `modularEnergy_prime_right_lt`, `prime_div_eq_one_of_half_lt`, `prime_div_eq_zero_of_lt`,
  `two_le_prime_div_of_le_half`, `modularEnergy_prime_right_split`.
* `\label{prop:mprime}` (lines 588--606): `modularEnergy_prime_left_floor_sum`,
  `modularEnergy_prime_left_eq_pred_of_dvd`, `modularEnergy_prime_left_modEq_of_dvd`,
  `paper_prop_mprime_counterexample_three`, `paper_prop_mprime_false_for_all_odd_primes`,
  `modularEnergy_two_modEq_zero_of_dvd`.
* `\label{prop:periodicity-lcm}` (lines 608--622): `intModularEnergy_add_lcmUpto`,
  `modularEnergy_add_lcmUpto`, `intModularEnergy_eq_of_modEq_lcmUpto`,
  `modularEnergy_eq_of_modEq_lcmUpto`.
* `\label{prop:lcm-monotone}` (lines 624--630): `lcmUpto_dvd_lcmUpto_of_le`,
  `modEq_lcmUpto_of_le`, `nat_modEq_lcmUpto_of_le`.
* `\label{cor:extremal-compat}` (lines 632--638): `extremal_upper_compat`,
  `nat_extremal_upper_compat`, `extremal_zero_compat`, `nat_extremal_zero_compat`.

## Formalization Notes

* **Section 9, `prop:ngtm` (lines 533--546)**: States for $n > m$ and $Q = \lfloor n / m \rfloor$
  that $E_m(n) = mn - \sum_{q=1}^Q q \sum_{1 \le k \le m,\, \lfloor n/k \rfloor = q} k$. Because
  $1 \le k \le m$ implies $\lfloor n/k \rfloor \ge \lfloor n/m \rfloor = Q$ (and
  $\lfloor n/1 \rfloor = n$), the nonempty quotient level sets lie in $Q \le q \le n$, not
  $1 \le q \le Q$. The stated formula fails at $(m, n) = (2, 3)$ ($E_2(3) = 1 \ne 4$) and in
  fact fails for every $2 \le m < n$.
* **Section 9, `prop:mprime` (lines 588--606)**: Claims that if $p$ is prime and $p \mid n$,
  then $E_p(n) \equiv 0 \pmod p$. This fails at $(p, n) = (3, 3)$ ($E_3(3) = 1 \not\equiv 0
  \pmod 3$) and in fact fails for every odd prime $p$ (at least one of $n = p$ or $n = L_p - p$
  has $E_p(n) \not\equiv 0 \pmod p$ since $E_p(p) + E_p(L_p - p) \equiv -1 \pmod p$); $p = 2$
  is the unique prime for which $p \mid n \implies E_p(n) \equiv 0 \pmod p$ holds for all
  $n \ge 1$.
-/

public section

namespace Papers.arxiv_2509_10592

open Finset

/-! ### Regime $n < m$: truncation and linear tail contribution (`prop:nlessm`) -/

/-- Truncation and tail identity (`prop:nlessm`) for $n \le m$:
$E_m(n) = E_n(n) + (m - n) n$. -/
theorem modularEnergy_of_le {m n : ℕ} (hnm : n ≤ m) :
    modularEnergy m n = modularEnergy n n + (m - n) * n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [modularEnergy_add_left, Nat.add_sub_cancel_left]
  congr 1
  calc
    ∑ k ∈ Finset.Icc (n + 1) (n + d), n % k
        = ∑ _k ∈ Finset.Icc (n + 1) (n + d), n := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hnk : n < k := (Finset.mem_Icc.mp hk).1
          exact Nat.mod_eq_of_lt hnk
    _ = d * n := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
          congr 1
          omega

/-- Strict regime $1 \le n < m$ of `prop:nlessm`: $E_m(n) = E_n(n) + (m - n) n$. -/
theorem modularEnergy_of_lt {m n : ℕ} (_hn : 1 ≤ n) (hnm : n < m) :
    modularEnergy m n = modularEnergy n n + (m - n) * n :=
  modularEnergy_of_le (le_of_lt hnm)

/-- Explicit sum form of `prop:nlessm` for $1 \le n < m$:
$\sum_{k=1}^m (n \bmod k) = \sum_{k=1}^n (n \bmod k) + (m - n) n$. -/
theorem sum_mod_eq_of_lt {m n : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    ∑ k ∈ Finset.Icc 1 m, n % k = ∑ k ∈ Finset.Icc 1 n, n % k + (m - n) * n := by
  simpa only [modularEnergy_def] using modularEnergy_of_lt hn hnm

/-- Linearity in $m$ for $m \ge n$ (`prop:nlessm` remark):
$E_{m + d}(n) = E_m(n) + d n$ whenever $n \le m$. -/
theorem modularEnergy_add_of_le {m n : ℕ} (hnm : n ≤ m) (d : ℕ) :
    modularEnergy (m + d) n = modularEnergy m n + d * n := by
  rw [modularEnergy_of_le (hnm.trans (Nat.le_add_right m d)), modularEnergy_of_le hnm]
  have hsub : m + d - n = (m - n) + d := by omega
  rw [hsub, add_mul, add_assoc]

/-! ### Regime $n > m$: quotient decomposition, erratum, and sharp repair (`prop:ngtm`) -/

/-- For $1 \le m$ and $q < \lfloor n / m \rfloor$, the quotient level set $K_q$ is empty. -/
theorem quotientLevelSet_eq_empty_of_lt_div {m n q : ℕ} (_hm : 1 ≤ m) (hq : q < n / m) :
    quotientLevelSet m n q = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk
  obtain ⟨hk1, hkm, hdiv⟩ := mem_quotientLevelSet.mp hk
  have hle : n / m ≤ n / k := Nat.div_le_div_left hkm hk1
  omega

/-- Sharp quotient decomposition (`prop:ngtm` corrected): for all $1 \le m$ and $n \in \mathbb{N}$
(in particular $n > m$), with $Q = \lfloor n / m \rfloor$, the nonempty quotient level sets lie in
$Q \le q \le n$ and
$$E_m(n) = mn - \sum_{q=Q}^{n} q \sum_{k \in K_q} k.$$ -/
theorem quotient_grouping_of_pos {m n : ℕ} (hm : 1 ≤ m) :
    modularEnergy m n =
      m * n - ∑ q ∈ Finset.Icc (n / m) n, q * ∑ k ∈ quotientLevelSet m n q, k := by
  rw [quotient_grouping_identity]
  congr 1
  have hqn : n / m ≤ n := Nat.div_le_self n m
  have hsplit : Finset.Icc 0 n = Finset.Ico 0 (n / m) ∪ Finset.Icc (n / m) n := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Ico 0 (n / m)) (Finset.Icc (n / m) n) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rw [Finset.mem_Ico] at hq1
    rw [Finset.mem_Icc] at hq2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ q ∈ Finset.Ico 0 (n / m), q * ∑ k ∈ quotientLevelSet m n q, k = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hqlt : q < n / m := (Finset.mem_Ico.mp hq).2
    rw [quotientLevelSet_eq_empty_of_lt_div hm hqlt, Finset.sum_empty, mul_zero]
  rw [hzero, zero_add]

/-- Minimal counterexample to the unadjusted quotient sum range $\sum_{q=1}^Q$ in `prop:ngtm`
(Section 9, lines 533--546): for $(m, n) = (2, 3)$, $Q = \lfloor 3 / 2 \rfloor = 1$, we have
$E_2(3) = 1$, whereas $2 \cdot 3 - \sum_{q=1}^1 q \sum_{k \in K_q} k = 4$. -/
theorem paper_prop_ngtm_counterexample :
    modularEnergy 2 3 = 1 ∧
      2 * 3 - ∑ q ∈ Finset.Icc 1 (3 / 2), q * ∑ k ∈ quotientLevelSet 2 3 q, k = 4 ∧
      modularEnergy 2 3 ≠
        2 * 3 - ∑ q ∈ Finset.Icc 1 (3 / 2), q * ∑ k ∈ quotientLevelSet 2 3 q, k := by
  simp only [modularEnergy_def, quotientLevelSet_def]
  decide

/-- General refutation of the $\sum_{q=1}^Q$ formula in `prop:ngtm`: for every $2 \le m < n$,
$k = 1 \in K_n$ has $n > \lfloor n / 2 \rfloor \ge \lfloor n / m \rfloor = Q$, so omitting
$q > Q$ makes the paper's expression strictly larger than $E_m(n)$. -/
theorem paper_prop_ngtm_strict_gt {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    modularEnergy m n <
      m * n - ∑ q ∈ Finset.Icc 1 (n / m), q * ∑ k ∈ quotientLevelSet m n q, k := by
  have hm1 : 1 ≤ m := by omega
  have hQ_lt_n : n / m < n := Nat.div_lt_self (by omega) hm
  have hQ_ge_one : 1 ≤ n / m := Nat.div_pos (le_of_lt hmn) hm1
  have h1_mem : 1 ∈ quotientLevelSet m n n :=
    mem_quotientLevelSet.mpr ⟨le_rfl, hm1, Nat.div_one n⟩
  have hKn_pos : 0 < n * ∑ k ∈ quotientLevelSet m n n, k := by
    have hsum_pos : 0 < ∑ k ∈ quotientLevelSet m n n, k :=
      Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨1, h1_mem, Nat.zero_lt_one⟩
    exact Nat.mul_pos (by omega) hsum_pos
  have hsub_lt :
      ∑ q ∈ Finset.Icc 1 (n / m), q * ∑ k ∈ quotientLevelSet m n q, k <
        ∑ q ∈ Finset.Icc (n / m) n, q * ∑ k ∈ quotientLevelSet m n q, k := by
    have h_Icc1_le :
        ∑ q ∈ Finset.Icc 1 (n / m), q * ∑ k ∈ quotientLevelSet m n q, k ≤
          (n / m) * ∑ k ∈ quotientLevelSet m n (n / m), k := by
      have hsplit_Q : Finset.Icc 1 (n / m) = Finset.Icc 1 (n / m - 1) ∪ {n / m} := by
        ext q
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
        omega
      have hdisj_Q : Disjoint (Finset.Icc 1 (n / m - 1)) ({n / m} : Finset ℕ) := by
        rw [Finset.disjoint_singleton_right, Finset.mem_Icc]
        omega
      rw [hsplit_Q, Finset.sum_union hdisj_Q, Finset.sum_singleton]
      have hzero :
          ∑ q ∈ Finset.Icc 1 (n / m - 1), q * ∑ k ∈ quotientLevelSet m n q, k = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hqle : q ≤ n / m - 1 := (Finset.mem_Icc.mp hq).2
        rw [quotientLevelSet_eq_empty_of_lt_div hm1 (by omega), Finset.sum_empty, mul_zero]
      rw [hzero, zero_add]
    have h_Q_n_ge :
        (n / m) * ∑ k ∈ quotientLevelSet m n (n / m), k +
          n * ∑ k ∈ quotientLevelSet m n n, k ≤
            ∑ q ∈ Finset.Icc (n / m) n, q * ∑ k ∈ quotientLevelSet m n q, k := by
      have hpair : ({n / m, n} : Finset ℕ) ⊆ Finset.Icc (n / m) n := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [Finset.mem_Icc]
        rcases hq with rfl | rfl <;> omega
      calc
        (n / m) * ∑ k ∈ quotientLevelSet m n (n / m), k +
            n * ∑ k ∈ quotientLevelSet m n n, k
            = ∑ q ∈ ({n / m, n} : Finset ℕ), q * ∑ k ∈ quotientLevelSet m n q, k := by
              rw [Finset.sum_pair (Nat.ne_of_lt hQ_lt_n)]
        _ ≤ ∑ q ∈ Finset.Icc (n / m) n, q * ∑ k ∈ quotientLevelSet m n q, k :=
              Finset.sum_le_sum_of_subset hpair
    omega
  rw [quotient_grouping_of_pos hm1]
  have hle_mn :
      ∑ q ∈ Finset.Icc (n / m) n, q * ∑ k ∈ quotientLevelSet m n q, k ≤ m * n := by
    have h := sum_mul_div_le m n
    rw [sum_mul_div_eq_sum_quotientLevelSet] at h
    have hge :
        ∑ q ∈ Finset.Icc (n / m) n, q * ∑ k ∈ quotientLevelSet m n q, k ≤
          ∑ q ∈ Finset.Icc 0 n, q * ∑ k ∈ quotientLevelSet m n q, k :=
      Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left (Nat.zero_le _))
    exact hge.trans h
  omega

/-! ### Simple form of the block recursion (`cor:blocksimple`) -/

private lemma block_div_sub_eq (m q r k : ℕ) :
    (q * m + r) / k - q * (m / k) = (q * (m % k) + r) / k := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hm : m = k * (m / k) + m % k := (Nat.div_add_mod m k).symm
    have hdecomp : q * m + r = (q * (m % k) + r) + k * (q * (m / k)) := by
      calc
        q * m + r = q * (k * (m / k) + m % k) + r := by rw [← hm]
        _ = (q * (m % k) + r) + k * (q * (m / k)) := by ring
    rw [hdecomp, Nat.add_mul_div_left _ _ hkpos, Nat.add_sub_cancel]

/-- **Block recursion (simple form)** (`cor:blocksimple`) on $\mathbb{N}$:
for $n = qm + r$ with $1 \le m$ and $0 \le r \le m - 1$ (including $q \ge 1$),
$$E_m(qm + r) = q E_m(m) + mr - \sum_{k=1}^m k \left(\left\lfloor\frac{qm + r}{k}\right\rfloor
  - q\left\lfloor\frac{m}{k}\right\rfloor\right).$$ -/
theorem blockRecursion_simple {m q r : ℕ} (hm : 1 ≤ m) (hr : r < m) :
    modularEnergy m (q * m + r) =
      q * modularEnergy m m + m * r -
        ∑ k ∈ Finset.Icc 1 m, k * ((q * m + r) / k - q * (m / k)) := by
  rw [blockRecursion hm hr]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [block_div_sub_eq]

/-- Integer-cast **block recursion (simple form)** (`cor:blocksimple`). -/
theorem blockRecursion_simple_int {m q r : ℕ} (hm : 1 ≤ m) (hr : r < m) :
    (modularEnergy m (q * m + r) : ℤ) =
      (q : ℤ) * (modularEnergy m m : ℤ) + (m : ℤ) * (r : ℤ) -
        ∑ k ∈ Finset.Icc 1 m,
          (k : ℤ) * ((((q * m + r) / k : ℕ) : ℤ) - (q : ℤ) * ((m / k : ℕ) : ℤ)) := by
  rw [blockRecursion_int hm hr]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hle : q * (m / k) ≤ (q * m + r) / k := by
    by_cases hk : k = 0
    · subst hk
      simp
    · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hk)).mpr
        (calc
          q * (m / k) * k = q * (k * (m / k)) := by ring
          _ ≤ q * m := Nat.mul_le_mul_left q (Nat.mul_div_le m k)
          _ ≤ q * m + r := Nat.le_add_right _ r)
  rw [← block_div_sub_eq m q r k, Int.ofNat_sub hle, Nat.cast_mul]

/-! ### Prime argument $n = p$ (`prop:nprime`) -/

/-- Case (1) of `prop:nprime`: for a prime $p$ and $m \ge p$,
$E_m(p) = E_p(p) + (m - p) p$. -/
theorem modularEnergy_prime_right_ge {p m : ℕ} (_hp : p.Prime) (hpm : p ≤ m) :
    modularEnergy m p = modularEnergy p p + (m - p) * p :=
  modularEnergy_of_le hpm

/-- Case (2) of `prop:nprime`: for a prime $p$ and $m < p$,
$E_m(p) = mp - \sum_{k=1}^m k \lfloor p / k \rfloor$. -/
theorem modularEnergy_prime_right_lt {p m : ℕ} (_hp : p.Prime) (_hmp : m < p) :
    modularEnergy m p = m * p - ∑ k ∈ Finset.Icc 1 m, k * (p / k) :=
  floor_sum_identity m p

/-- Auxiliary quotient simplification in `prop:nprime` (2): for $\lfloor p / 2 \rfloor < k \le p$,
$\lfloor p / k \rfloor = 1$. -/
theorem prime_div_eq_one_of_half_lt {p k : ℕ} (hk_lo : p / 2 < k) (hk_hi : k ≤ p) :
    p / k = 1 := by
  have hkpos : 0 < k := by omega
  apply le_antisymm
  · by_contra hgt
    have hge2 : 2 ≤ p / k := by omega
    have hmul : 2 * k ≤ p := (Nat.le_div_iff_mul_le hkpos).mp hge2
    omega
  · exact Nat.div_pos hk_hi hkpos

/-- Auxiliary quotient simplification in `prop:nprime` (2): for $k > p$,
$\lfloor p / k \rfloor = 0$. -/
theorem prime_div_eq_zero_of_lt {p k : ℕ} (hpk : p < k) : p / k = 0 :=
  Nat.div_eq_of_lt hpk

/-- Auxiliary quotient simplification in `prop:nprime` (2) proof:
for $1 \le k \le \lfloor p / 2 \rfloor$, $\lfloor p / k \rfloor \ge 2$. -/
theorem two_le_prime_div_of_le_half {p k : ℕ} (hk1 : 1 ≤ k) (hkhalf : k ≤ p / 2) :
    2 ≤ p / k := by
  rw [Nat.le_div_iff_mul_le hk1]
  omega

/-- Combined prime-argument simplification (`prop:nprime` (2)): for a prime $p$ and
$\lfloor p / 2 \rfloor < m < p$,
$$E_m(p) = mp - \left(\sum_{k=1}^{\lfloor p/2 \rfloor} k \lfloor p / k \rfloor +
  \sum_{k=\lfloor p/2 \rfloor + 1}^{m} k\right).$$ -/
theorem modularEnergy_prime_right_split {p m : ℕ} (hp : p.Prime) (hm_lo : p / 2 < m)
    (hm_hi : m < p) :
    modularEnergy m p =
      m * p -
        (∑ k ∈ Finset.Icc 1 (p / 2), k * (p / k) +
          ∑ k ∈ Finset.Icc (p / 2 + 1) m, k) := by
  rw [modularEnergy_prime_right_lt hp hm_hi]
  congr 1
  have hhalf_le : p / 2 ≤ m := le_of_lt hm_lo
  have hsplit : Finset.Icc 1 m = Finset.Icc 1 (p / 2) ∪ Finset.Icc (p / 2 + 1) m := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (p / 2)) (Finset.Icc (p / 2 + 1) m) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_Icc] at hk1 hk2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
  rw [prime_div_eq_one_of_half_lt (by omega) (hkm.trans (le_of_lt hm_hi)), mul_one]

/-! ### Prime cutoff $m = p$, erratum, and exact repair (`prop:mprime`) -/

/-- First identity of `prop:mprime`: for any prime $p$ and $n \in \mathbb{N}$,
$E_p(n) = pn - \sum_{k=1}^p k \lfloor n / k \rfloor$. -/
theorem modularEnergy_prime_left_floor_sum {p : ℕ} (_hp : p.Prime) (n : ℕ) :
    modularEnergy p n = p * n - ∑ k ∈ Finset.Icc 1 p, k * (n / k) :=
  floor_sum_identity p n

/-- When $p$ is prime and $p \mid n$, the $k = p$ term vanishes so $E_p(n) = E_{p-1}(n)$. -/
theorem modularEnergy_prime_left_eq_pred_of_dvd {p n : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    modularEnergy p n = modularEnergy (p - 1) n := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel, modularEnergy_succ_left, Nat.mod_eq_zero_of_dvd hpn, add_zero]

/-- True congruence reduction when $p$ is prime and $p \mid n$ (`prop:multiples-congruence`
specialized to $t = m = p$): $E_p(n) \equiv \sum_{k=1}^{p-1} (n \bmod k) \pmod p$. -/
theorem modularEnergy_prime_left_modEq_of_dvd {p n : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    modularEnergy p n ≡ ∑ k ∈ Finset.Icc 1 (p - 1), n % k [MOD p] := by
  rw [modularEnergy_prime_left_eq_pred_of_dvd hp hpn, modularEnergy_def]

/-- Minimal counterexample to the second claim of `prop:mprime` (Section 9, lines 588--606):
for the prime $p = 3$ and $n = 3$, $3 \mid 3$, yet $E_3(3) = 1 \not\equiv 0 \pmod 3$. -/
theorem paper_prop_mprime_counterexample_three :
    Nat.Prime 3 ∧ 3 ∣ 3 ∧ modularEnergy 3 3 = 1 ∧ ¬ (modularEnergy 3 3 ≡ 0 [MOD 3]) := by
  refine ⟨by decide, dvd_rfl, ?_, ?_⟩
  · simp only [modularEnergy_def]
    decide
  · simp only [modularEnergy_def]
    decide

/-- Universal refutation of the congruence claim in `prop:mprime` for every odd prime $p$:
both $n_1 = p \ge 1$ and $n_2 = L_p - p \ge 1$ are divisible by $p$, yet
$E_p(p) + E_p(L_p - p) = \frac{p(p-1)}{2} - 1 \equiv -1 \pmod p$, so at least one of
$E_p(p)$ or $E_p(L_p - p)$ is not divisible by $p$. -/
theorem paper_prop_mprime_false_for_all_odd_primes {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ n : ℕ, 1 ≤ n ∧ p ∣ n ∧ ¬ (modularEnergy p n ≡ 0 [MOD p]) := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hp_pos : 0 < p := hp.pos
  have hp_dvd_L : p ∣ Nat.lcmUpto p := Nat.dvd_lcmUpto hp_pos le_rfl
  have h2_dvd_L : 2 ∣ Nat.lcmUpto p := Nat.dvd_lcmUpto Nat.zero_lt_two (by omega)
  have hL_pos : 0 < Nat.lcmUpto p := by
    simp only [Nat.pos_iff_ne_zero, Nat.lcmUpto, ne_eq, Finset.lcm_eq_zero_iff, id_eq,
      Finset.mem_Icc, not_exists, not_and]
    intro k hk1 h0
    omega
  have hL_ge : 2 * p ≤ Nat.lcmUpto p := by
    have hcop : Nat.Coprime 2 p :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h ↦
        hp2 (hp.even_iff.mp (even_iff_two_dvd.mpr h))
    have hmul : 2 * p ∣ Nat.lcmUpto p := hcop.mul_dvd_of_dvd_of_dvd h2_dvd_L hp_dvd_L
    exact Nat.le_of_dvd hL_pos hmul
  let n₁ := p
  let n₂ := Nat.lcmUpto p - p
  have hn₂_pos : 1 ≤ n₂ := by omega
  have hp_dvd_n₂ : p ∣ n₂ := Nat.dvd_sub hp_dvd_L dvd_rfl
  have hsum_terms :
      ∀ k ∈ Finset.Icc 1 p,
        n₁ % k + n₂ % k = if k ∣ p then 0 else k := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
    have hk_dvd_L : k ∣ Nat.lcmUpto p := Nat.dvd_lcmUpto hk1 hkp
    by_cases hkd : k ∣ p
    · have h1 : n₁ % k = 0 := Nat.mod_eq_zero_of_dvd hkd
      have h2 : n₂ % k = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hk_dvd_L hkd)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkd h), h1, h2]
    · have h1_ne : n₁ % k ≠ 0 := fun h ↦ hkd (Nat.dvd_of_mod_eq_zero h)
      have hn₂_add : n₂ + p = Nat.lcmUpto p := Nat.sub_add_cancel (by omega)
      have hmod_sum : (n₂ + p) % k = 0 := by
        rw [hn₂_add]
        exact Nat.mod_eq_zero_of_dvd hk_dvd_L
      rw [Nat.add_mod] at hmod_sum
      have hlt1 : n₂ % k < k := Nat.mod_lt n₂ hk1
      have hlt2 : p % k < k := Nat.mod_lt p hk1
      have hsum_eq : n₂ % k + p % k = k := by
        by_contra hne
        by_cases hlt_k : n₂ % k + p % k < k
        · rw [Nat.mod_eq_of_lt hlt_k] at hmod_sum
          omega
        · have heq : n₂ % k + p % k = (n₂ % k + p % k - k) + k * 1 := by omega
          rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hmod_sum
          omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkd)]
      dsimp only [n₁]
      omega
  have hsum_E : modularEnergy p n₁ + modularEnergy p n₂ = p * (p - 1) / 2 - 1 := by
    rw [modularEnergy_def, modularEnergy_def, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl hsum_terms]
    have hsplit : Finset.Icc 1 p = {1} ∪ Finset.Icc 2 (p - 1) ∪ {p} := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      omega
    have hdisj12 : Disjoint ({1} : Finset ℕ) (Finset.Icc 2 (p - 1)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_Icc]
      omega
    have hdisj12_p : Disjoint ({1} ∪ Finset.Icc 2 (p - 1)) ({p} : Finset ℕ) := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_union hdisj12_p, Finset.sum_union hdisj12,
      Finset.sum_singleton, Finset.sum_singleton,
      ite_eq_left_iff.mpr (fun h ↦ absurd (one_dvd p) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd dvd_rfl h),
      zero_add, add_zero]
    have hmid : ∑ k ∈ Finset.Icc 2 (p - 1), (if k ∣ p then 0 else k) =
        ∑ k ∈ Finset.Icc 2 (p - 1), k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hk2, hkp1⟩ := Finset.mem_Icc.mp hk
      have hnot : ¬ k ∣ p := fun hkd ↦ by
        rcases hp.eq_one_or_self_of_dvd k hkd with rfl | rfl <;> omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    rw [hmid, sum_Icc_nat_eq Nat.zero_lt_two (by omega)]
    have hsub1 : p - 1 + 1 = p := by omega
    rw [hsub1]
    simp only [Nat.reduceSub, one_mul, mul_comm (p - 1) p]
    omega
  have hp_dvd_tri : p ∣ p * (p - 1) / 2 := by
    obtain ⟨m, rfl⟩ := hp_odd
    have htri : (2 * m + 1) * (2 * m + 1 - 1) / 2 = (2 * m + 1) * m := by
      have hsub : 2 * m + 1 - 1 = 2 * m := by omega
      rw [hsub]
      have hmul : (2 * m + 1) * (2 * m) = ((2 * m + 1) * m) * 2 := by ring
      rw [hmul, Nat.mul_div_cancel _ Nat.zero_lt_two]
    rw [htri]
    exact dvd_mul_right _ _
  by_cases h1 : modularEnergy p n₁ ≡ 0 [MOD p]
  · refine ⟨n₂, hn₂_pos, hp_dvd_n₂, fun h2 ↦ ?_⟩
    have hdvd1 : p ∣ modularEnergy p n₁ := Nat.dvd_of_mod_eq_zero h1
    have hdvd2 : p ∣ modularEnergy p n₂ := Nat.dvd_of_mod_eq_zero h2
    have hdvd_sum : p ∣ p * (p - 1) / 2 - 1 := by
      rw [← hsum_E]
      exact Nat.dvd_add hdvd1 hdvd2
    have hmul_ge : 2 ≤ p * (p - 1) :=
      Nat.mul_le_mul (show 1 ≤ p by omega) (show 2 ≤ p - 1 by omega)
    have htri_ge1 : 1 ≤ p * (p - 1) / 2 := Nat.div_pos hmul_ge Nat.zero_lt_two
    have hdvd_one : p ∣ 1 := by
      have heq : p * (p - 1) / 2 - (p * (p - 1) / 2 - 1) = 1 := by omega
      rw [← heq]
      exact Nat.dvd_sub hp_dvd_tri hdvd_sum
    have := Nat.le_of_dvd Nat.zero_lt_one hdvd_one
    omega
  · exact ⟨n₁, hp_pos, dvd_rfl, h1⟩

/-- Unique prime where `prop:mprime`'s congruence holds unconditionally: for $p = 2$,
$2 \mid n \implies E_2(n) = 0 \equiv 0 \pmod 2$. -/
theorem modularEnergy_two_modEq_zero_of_dvd {n : ℕ} (h2n : 2 ∣ n) :
    modularEnergy 2 n ≡ 0 [MOD 2] := by
  have heq : modularEnergy 2 n = 0 := by
    rw [modularEnergy_eq_zero_iff, Nat.lcmUpto_two]
    exact h2n
  rw [heq]

/-! ### Periodicity and LCM relations (`prop:periodicity-lcm`, `prop:lcm-monotone`,
`cor:extremal-compat`) -/

/-- Periodicity of integer modular energy (`prop:periodicity-lcm`):
$E_m(n + L_m) = E_m(n)$ for every $n \in \mathbb{Z}$, where $L_m = \mathrm{lcm}(1, \dots, m)$. -/
theorem intModularEnergy_add_lcmUpto (m : ℕ) (n : ℤ) :
    intModularEnergy m (n + (Nat.lcmUpto m : ℤ)) = intModularEnergy m n := by
  rw [intModularEnergy_def, intModularEnergy_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
  obtain ⟨c, hc⟩ := Int.natCast_dvd_natCast.mpr (Nat.dvd_lcmUpto hk1 hkm)
  rw [hc, Int.add_mul_emod_self_left]

/-- Periodicity of natural-number modular energy (`prop:periodicity-lcm`):
$E_m(n + L_m) = E_m(n)$ for every $n \in \mathbb{N}$. -/
theorem modularEnergy_add_lcmUpto (m n : ℕ) :
    modularEnergy m (n + Nat.lcmUpto m) = modularEnergy m n := by
  apply Int.ofNat_inj.mp
  rw [← intModularEnergy_natCast, ← intModularEnergy_natCast, Nat.cast_add]
  exact intModularEnergy_add_lcmUpto m (n : ℤ)

/-- Residue-class invariance modulo $L_m$ (`prop:periodicity-lcm`) on $\mathbb{Z}$:
if $n_1 \equiv n_2 \pmod{L_m}$ then $E_m(n_1) = E_m(n_2)$. -/
theorem intModularEnergy_eq_of_modEq_lcmUpto {m : ℕ} {n₁ n₂ : ℤ}
    (h : n₁ ≡ n₂ [ZMOD (Nat.lcmUpto m : ℤ)]) :
    intModularEnergy m n₁ = intModularEnergy m n₂ := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp h.symm
  have heq : n₁ = n₂ + (Nat.lcmUpto m : ℤ) * q := by linarith
  rw [heq, intModularEnergy_def, intModularEnergy_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
  obtain ⟨c, hc⟩ := Int.natCast_dvd_natCast.mpr (Nat.dvd_lcmUpto hk1 hkm)
  rw [hc, mul_assoc, Int.add_mul_emod_self_left]

/-- Residue-class invariance modulo $L_m$ (`prop:periodicity-lcm`) on $\mathbb{N}$:
if $n_1 \equiv n_2 \pmod{L_m}$ then $E_m(n_1) = E_m(n_2)$. -/
theorem modularEnergy_eq_of_modEq_lcmUpto {m n₁ n₂ : ℕ}
    (h : n₁ ≡ n₂ [MOD Nat.lcmUpto m]) :
    modularEnergy m n₁ = modularEnergy m n₂ := by
  apply Int.ofNat_inj.mp
  rw [← intModularEnergy_natCast, ← intModularEnergy_natCast]
  exact intModularEnergy_eq_of_modEq_lcmUpto (Int.natCast_modEq_iff.mpr h)

/-- Monotonicity of $L_m$ (`prop:lcm-monotone`): if $m_1 \le m_2$ then $L_{m_1} \mid L_{m_2}$. -/
theorem lcmUpto_dvd_lcmUpto_of_le {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    Nat.lcmUpto m₁ ∣ Nat.lcmUpto m₂ := by
  rw [Nat.dvd_lcmUpto_iff]
  intro q hq hqd
  exact (hq.dvd_lcmUpto_iff.mp hqd).trans hm

/-- Congruence inheritance across $m_1 \le m_2$ (`prop:lcm-monotone`) on $\mathbb{Z}$:
if $m_1 \le m_2$ and $n_1 \equiv n_2 \pmod{L_{m_2}}$, then $n_1 \equiv n_2 \pmod{L_{m_1}}$. -/
theorem modEq_lcmUpto_of_le {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {n₁ n₂ : ℤ}
    (h : n₁ ≡ n₂ [ZMOD (Nat.lcmUpto m₂ : ℤ)]) :
    n₁ ≡ n₂ [ZMOD (Nat.lcmUpto m₁ : ℤ)] :=
  h.of_dvd (Int.natCast_dvd_natCast.mpr (lcmUpto_dvd_lcmUpto_of_le hm))

/-- Congruence inheritance across $m_1 \le m_2$ (`prop:lcm-monotone`) on $\mathbb{N}$. -/
theorem nat_modEq_lcmUpto_of_le {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ ≤ m₂)
    (h : n₁ ≡ n₂ [MOD Nat.lcmUpto m₂]) :
    n₁ ≡ n₂ [MOD Nat.lcmUpto m₁] :=
  h.of_dvd (lcmUpto_dvd_lcmUpto_of_le hm)

/-- Compatibility of upper extremal classes across $m_1 \le m_2$ (`cor:extremal-compat`) on
$\mathbb{Z}$: if $m_1 \le m_2$ and $n \equiv -1 \pmod{L_{m_2}}$, then
$n \equiv -1 \pmod{L_{m_1}}$ and $E_{m_1}(n) = \frac{m_1(m_1 - 1)}{2}$. -/
theorem extremal_upper_compat {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {n : ℤ}
    (h : n ≡ -1 [ZMOD (Nat.lcmUpto m₂ : ℤ)]) :
    n ≡ -1 [ZMOD (Nat.lcmUpto m₁ : ℤ)] ∧
      intModularEnergy m₁ n = ((m₁ * (m₁ - 1) / 2 : ℕ) : ℤ) := by
  have h1 : n ≡ -1 [ZMOD (Nat.lcmUpto m₁ : ℤ)] := modEq_lcmUpto_of_le hm h
  exact ⟨h1, (intModularEnergy_eq_upper_iff m₁ n).mpr h1⟩

/-- Compatibility of upper extremal classes across $m_1 \le m_2$ (`cor:extremal-compat`) on
$\mathbb{N}$. -/
theorem nat_extremal_upper_compat {m₁ m₂ n : ℕ} (hm : m₁ ≤ m₂)
    (h : (n : ℤ) ≡ -1 [ZMOD (Nat.lcmUpto m₂ : ℤ)]) :
    (n : ℤ) ≡ -1 [ZMOD (Nat.lcmUpto m₁ : ℤ)] ∧
      modularEnergy m₁ n = m₁ * (m₁ - 1) / 2 := by
  have h1 : (n : ℤ) ≡ -1 [ZMOD (Nat.lcmUpto m₁ : ℤ)] := modEq_lcmUpto_of_le hm h
  exact ⟨h1, (modularEnergy_eq_upper_iff m₁ n).mpr h1⟩

/-- Compatibility of zero extremal classes across $m_1 \le m_2$ (`cor:extremal-compat`) on
$\mathbb{Z}$: if $m_1 \le m_2$ and $L_{m_2} \mid n$, then $L_{m_1} \mid n$ and
$E_{m_1}(n) = 0$. -/
theorem extremal_zero_compat {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {n : ℤ}
    (h : (Nat.lcmUpto m₂ : ℤ) ∣ n) :
    (Nat.lcmUpto m₁ : ℤ) ∣ n ∧ intModularEnergy m₁ n = 0 := by
  have h1 : (Nat.lcmUpto m₁ : ℤ) ∣ n :=
    (Int.natCast_dvd_natCast.mpr (lcmUpto_dvd_lcmUpto_of_le hm)).trans h
  exact ⟨h1, (intModularEnergy_eq_zero_iff m₁ n).mpr h1⟩

/-- Compatibility of zero extremal classes across $m_1 \le m_2$ (`cor:extremal-compat`) on
$\mathbb{N}$. -/
theorem nat_extremal_zero_compat {m₁ m₂ n : ℕ} (hm : m₁ ≤ m₂)
    (h : Nat.lcmUpto m₂ ∣ n) :
    Nat.lcmUpto m₁ ∣ n ∧ modularEnergy m₁ n = 0 := by
  have h1 : Nat.lcmUpto m₁ ∣ n := (lcmUpto_dvd_lcmUpto_of_le hm).trans h
  exact ⟨h1, (modularEnergy_eq_zero_iff m₁ n).mpr h1⟩

end Papers.arxiv_2509_10592
