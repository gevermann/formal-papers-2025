module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siqiong Yao, Akira Toyohara, "The length of
   the repeating decimal", arXiv:2507.01295v1, https://arxiv.org/abs/2507.01295v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.PadicValNat
public import Papers.arxiv_2507_01295.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prime-Power Repeating Decimal Period Theory

Formalizes Section 3 prime-power lemmas and Theorem 2.1 of Siqiong Yao and Akira Toyohara,
*"The length of the repeating decimal"* (`arXiv:2507.01295v1`), proved under standard Lean axioms:

1. **Minimal period divisibility**: $\min A_p \mid n$ for every
   $n \in A_p$, and $l_p \mid n$ whenever $\gcd(p, 10) = 1$ with $p > 0$.
2. **Prime-power monotonicity**: $l_{p^n} \mid l_{p^m}$ for all $p > 0$ and $n \le m$ (and
   $n < m$).
3. **One-step period-doubling dichotomy**: for every prime $p$ and
   $k \ge 1$, $l_{p^{k+1}} = l_{p^k}$ if $p \mid c_{p^k}$ and $l_{p^{k+1}} = p \cdot l_{p^k}$
   otherwise; moreover $p \nmid c_{p^k}$ implies $p \nmid c_{p^{k+1}}$.
4. **Prime-power ratio bound**: for every prime $p$ and $n \ge 1$,
   there exists $0 \le m \le n - 1$ such that $l_{p^n} = l_p \cdot p^m$.
5. **Exact prime-power period formula**: for every prime $p \notin \{2, 5\}$,
   writing $c_p = p^{m_p} k$ with $p \nmid k$ (equivalently $m_p = v_p(c_p)$), one has
   $l_{p^n} = l_p$ for $1 \le n \le m_p + 1$ and $l_{p^n} = p^{n - (m_p + 1)} l_p$ for
   $n > m_p + 1$.

## Main declarations

* `Papers.arxiv_2507_01295.sInf_modTenOrderSet_dvd`,
  `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_dvd_of_mem_modTenOrderSet`.
* `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_prime_pow_dvd_of_le`,
  `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_prime_pow_dvd_of_lt`.
* `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_prime_pow_succ`,
  `Papers.arxiv_2507_01295.not_dvd_unitRepetend_prime_pow_succ`.
* `Papers.arxiv_2507_01295.exists_unitRepeatingDecimalLen_prime_pow_eq`.
* `Papers.arxiv_2507_01295.theorem_2_1`,
  `Papers.arxiv_2507_01295.unitRepeatingDecimalLen_prime_pow_eq`.

## Source correspondence

From `LRD_adv.tex` (`arXiv:2507.01295v1`, Section 3):
* `\label{lemma:minA_p|n}`: `sInf_modTenOrderSet_dvd`,
  `unitRepeatingDecimalLen_dvd_of_mem_modTenOrderSet`.
* Unlabeled divisibility lemma (Section 3, after `\label{lemma:l_p^n=l_pp^m}`):
  `unitRepeatingDecimalLen_prime_pow_dvd_of_le`, `unitRepeatingDecimalLen_prime_pow_dvd_of_lt`.
* `\label{lemma:pn|c_p^k}`: `unitRepeatingDecimalLen_prime_pow_succ`,
  `not_dvd_unitRepetend_prime_pow_succ` (with $k \ge 1$ made explicit).
* `\label{lemma:l_p^n=l_pp^m}`: `exists_unitRepeatingDecimalLen_prime_pow_eq` (with $n \ge 1$
  explicit and the upper bound repaired from $m < n - 1$ to $m \le n - 1$).
* `\label{thm:2.1}`: `theorem_2_1` and `unitRepeatingDecimalLen_prime_pow_eq` (repaired with
  $p \neq 2, 5$ and $n \ge 1$).

## Formalization Notes

* `\label{lemma:l_p^n=l_pp^m}` states the strict inequality $0 \le m < n - 1$ for
  $l_{p^n} = l_p \cdot p^m$, which fails at $n = 1$ (where $m = 0 = n - 1$) and whenever
  $p \nmid c_p$ at $n = 2$ (for instance at $p = 11, n = 2$, where $l_{11} = 2$, $c_{11} = 9$, and
  $l_{121} = 22 = l_{11} \cdot 11^1$ requires $m = 1 = n - 1$); the sharp bound is
  $0 \le m \le n - 1$.
* `\label{thm:2.1}` omits the hypotheses $p \neq 2, 5$ and $n \ge 1$: for $p \in \{2, 5\}$, $1/p$
  terminates so $c_p = 0$ admits no factorization $c_p = p^{m_p} k$ with $p \nmid k$ and
  $l_{p^n} = 1$ for all $n \ge 1$.
* Standing convention note (not a paper error; see `README.md#formalization-notes` Section 4): the
  hypothesis $k \ge 1$
  made explicit in `\label{lemma:pn|c_p^k}` reflects the paper's positive-natural convention
  ($\mathbb{N} = \{1, 2, \dots\}$), excluding $k = 0$ where $p^0 = 1$, $c_1 = 0$, and $l_1 = 1$.
-/

public section

namespace Papers.arxiv_2507_01295

/-! ### Minimal Period Divisibility and Prime-Power Monotonicity -/

/-- Whenever $p > 0$ and $\gcd(p, 10) = 1$, the repeating decimal length $l_p$ divides every
$n \in A_p$. -/
theorem unitRepeatingDecimalLen_dvd_of_mem_modTenOrderSet {p n : ℕ} (hp : 0 < p)
    (hcop : Nat.Coprime p 10) (hn : n ∈ modTenOrderSet p) :
    unitRepeatingDecimalLen p ∣ n :=
  (unitRepeatingDecimalLen_dvd_iff_pow_modEq hp hcop).mpr (mem_modTenOrderSet_iff.mp hn).2

/-- For every $p, n \in \mathbb{N}$ with $n \in A_p$, the minimum $\min A_p$ divides $n$. -/
theorem sInf_modTenOrderSet_dvd {p n : ℕ} (hn : n ∈ modTenOrderSet p) :
    sInf (modTenOrderSet p) ∣ n := by
  obtain ⟨hn_pos, hmod⟩ := mem_modTenOrderSet_iff.mp hn
  have hp_pos : 0 < p := by
    by_contra hp0
    have hpz : p = 0 := Nat.eq_zero_of_not_pos hp0
    subst hpz
    have h1lt : 1 < 10 ^ n := Nat.one_lt_pow hn_pos.ne' (by decide)
    have heq : 10 ^ n = 1 := by simpa [Nat.ModEq] using hmod
    omega
  have hcop : Nat.Coprime p 10 := by
    refine Nat.coprime_of_dvd fun q hq hqp hq10 ↦ ?_
    have hq10n : q ∣ 10 ^ n := dvd_pow hq10 hn_pos.ne'
    have h1le : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by decide)
    have h10n : 10 ^ n = (10 ^ n - 1) + 1 := (Nat.sub_add_cancel h1le).symm
    have hmod' : (10 ^ n - 1) + 1 ≡ 1 [MOD p] := h10n ▸ hmod
    have hz : (((10 ^ n - 1 : ℕ) : ZMod p) + 1) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff ((10 ^ n - 1) + 1) 1 p).mpr hmod'
    have hz0 : ((10 ^ n - 1 : ℕ) : ZMod p) = 0 := by simpa using sub_eq_zero.mpr hz
    have hpn : p ∣ 10 ^ n - 1 := (ZMod.natCast_eq_zero_iff (10 ^ n - 1) p).mp hz0
    have hqn : q ∣ 10 ^ n - 1 := dvd_trans hqp hpn
    have hq1 : q ∣ 1 := (Nat.dvd_add_right hqn).mp (h10n.symm ▸ hq10n)
    exact hq.not_dvd_one hq1
  rw [← unitRepeatingDecimalLen_eq_sInf_modTenOrderSet hp_pos hcop]
  exact unitRepeatingDecimalLen_dvd_of_mem_modTenOrderSet hp_pos hcop hn

/-- For every $p > 0$ and $n \le m$, $l_{p^n}$ divides $l_{p^m}$. -/
theorem unitRepeatingDecimalLen_prime_pow_dvd_of_le {p n m : ℕ} (hp : 0 < p) (hnm : n ≤ m) :
    unitRepeatingDecimalLen (p ^ n) ∣ unitRepeatingDecimalLen (p ^ m) := by
  rw [unitRepeatingDecimalLen_eq_repeatingCycleLen, unitRepeatingDecimalLen_eq_repeatingCycleLen]
  exact Rat.repeatingCycleLen_one_div_dvd_of_dvd (by decide) (pow_pos hp m) (pow_dvd_pow p hnm)

/-- For every $p > 0$ and $n < m$, $l_{p^n}$ divides $l_{p^m}$. -/
theorem unitRepeatingDecimalLen_prime_pow_dvd_of_lt {p n m : ℕ} (hp : 0 < p) (hnm : n < m) :
    unitRepeatingDecimalLen (p ^ n) ∣ unitRepeatingDecimalLen (p ^ m) :=
  unitRepeatingDecimalLen_prime_pow_dvd_of_le hp hnm.le

/-! ### Prime-Power Step Dichotomy and Repetend Non-Divisibility -/

private lemma pow_mul_add_one_eq {p k C : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    ∃ Q : ℕ, (p ^ k * C + 1) ^ p = 1 + p ^ (k + 1) * C + p ^ (k + 2) * Q := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm
  have hpow : (p ^ k * C + 1) ^ p =
      ∑ i ∈ Finset.range (p + 1), (p ^ k * C) ^ i * 1 ^ (p - i) * Nat.choose p i :=
    add_pow (p ^ k * C) 1 p
  conv_rhs at hpow => rw [Finset.sum_range_succ', add_comm]
  have hsplit :
      ∑ i ∈ Finset.range p, (p ^ k * C) ^ (i + 1) * 1 ^ (p - (i + 1)) * Nat.choose p (i + 1) =
        (∑ i ∈ Finset.range (p - 1),
          (p ^ k * C) ^ (i + 2) * 1 ^ (p - (i + 2)) * Nat.choose p (i + 2)) +
          (p ^ k * C) ^ 1 * 1 ^ (p - 1) * Nat.choose p 1 := by
    conv_lhs => rw [hp_eq]
    rw [Finset.sum_range_succ']
    simp only [← hp_eq, zero_add]
  have hdvd_sum : p ^ (k + 2) ∣
      ∑ i ∈ Finset.range (p - 1),
        (p ^ k * C) ^ (i + 2) * 1 ^ (p - (i + 2)) * Nat.choose p (i + 2) := by
    refine Finset.dvd_sum fun i hi_mem ↦ ?_
    have hi : i < p - 1 := Finset.mem_range.mp hi_mem
    rw [one_pow, mul_one, mul_pow, ← pow_mul]
    rcases lt_or_eq_of_le (by omega : i + 2 ≤ p) with hlt | heq
    · have hdvd_choose : p ∣ Nat.choose p (i + 2) := hp.dvd_choose_self (by omega) hlt
      have hexp : k + 1 ≤ k * (i + 2) := by nlinarith
      have hdvd_pow : p ^ (k + 1) ∣ p ^ (k * (i + 2)) := Nat.pow_dvd_pow p hexp
      have hmul : p ^ (k + 2) ∣ p ^ (k * (i + 2)) * Nat.choose p (i + 2) := by
        rw [pow_succ]
        exact mul_dvd_mul hdvd_pow hdvd_choose
      obtain ⟨q, hq⟩ := hmul
      refine ⟨q * C ^ (i + 2), ?_⟩
      calc
        p ^ (k * (i + 2)) * C ^ (i + 2) * Nat.choose p (i + 2) =
            (p ^ (k * (i + 2)) * Nat.choose p (i + 2)) * C ^ (i + 2) := by ring
        _ = p ^ (k + 2) * (q * C ^ (i + 2)) := by rw [hq]; ring
    · have hexp : k + 2 ≤ k * (i + 2) := by
        rw [heq]
        nlinarith
      have hdvd_pow : p ^ (k + 2) ∣ p ^ (k * (i + 2)) := Nat.pow_dvd_pow p hexp
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd_pow _) _
  obtain ⟨Q, hQ⟩ := hdvd_sum
  refine ⟨Q, ?_⟩
  rw [hsplit, hQ] at hpow
  rw [hpow]
  simp only [pow_zero, one_mul, one_pow, Nat.choose_zero_right, pow_one, Nat.choose_one_right]
  ring

private lemma two_le_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : 2 ≤ p ^ k :=
  hp.two_le.trans (Nat.le_self_pow (by omega) p)

/-- For every prime $p$ and $k \ge 1$, the repeating decimal length of $1 / p^{k+1}$ equals
$l_{p^k}$ if $p \mid c_{p^k}$ and $p \cdot l_{p^k}$ otherwise. -/
theorem unitRepeatingDecimalLen_prime_pow_succ {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    unitRepeatingDecimalLen (p ^ (k + 1)) =
      if p ∣ unitRepetend (p ^ k) then unitRepeatingDecimalLen (p ^ k)
      else p * unitRepeatingDecimalLen (p ^ k) := by
  by_cases hp2 : p = 2
  · subst hp2
    simp [unitRepeatingDecimalLen_two_pow, unitRepetend_two_pow]
  by_cases hp5 : p = 5
  · subst hp5
    simp [unitRepeatingDecimalLen_five_pow, unitRepetend_five_pow]
  have hcop : Nat.Coprime p 10 := coprime_ten_of_prime hp hp2 hp5
  have hcop_k : Nat.Coprime (p ^ k) 10 := hcop.pow_left k
  have hcop_k1 : Nat.Coprime (p ^ (k + 1)) 10 := hcop.pow_left (k + 1)
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hpk1_pos : 0 < p ^ (k + 1) := pow_pos hp.pos (k + 1)
  have h2_pk : 2 ≤ p ^ k := two_le_prime_pow hp hk
  have h2_pk1 : 2 ≤ p ^ (k + 1) := two_le_prime_pow hp (by omega)
  set L := unitRepeatingDecimalLen (p ^ k)
  set L' := unitRepeatingDecimalLen (p ^ (k + 1))
  set C := unitRepetend (p ^ k)
  have hL_dvd_L' : L ∣ L' := unitRepeatingDecimalLen_prime_pow_dvd_of_le hp.pos (Nat.le_succ k)
  have hpow_L : 10 ^ L = p ^ k * C + 1 := pow_unitRepeatingDecimalLen_eq h2_pk hcop_k
  split_ifs with hdvd
  · obtain ⟨m, hm⟩ := hdvd
    have hpow_eq : 10 ^ L = 1 + p ^ (k + 1) * m := by
      rw [hpow_L, hm, pow_succ]
      ring
    have hmod : 10 ^ L ≡ 1 [MOD p ^ (k + 1)] := by
      rw [Nat.ModEq, hpow_eq, Nat.add_mul_mod_self_left]
    have hL'_dvd_L : L' ∣ L :=
      (unitRepeatingDecimalLen_dvd_iff_pow_modEq hpk1_pos hcop_k1).mpr hmod
    exact Nat.dvd_antisymm hL'_dvd_L hL_dvd_L'
  · obtain ⟨Q, hQ⟩ := pow_mul_add_one_eq (C := C) hp hp2 hk
    have hpow_pL : 10 ^ (p * L) = 1 + p ^ (k + 1) * (C + p * Q) := by
      rw [mul_comm p L, pow_mul, hpow_L, hQ]
      ring
    have hmod_pL : 10 ^ (p * L) ≡ 1 [MOD p ^ (k + 1)] := by
      rw [Nat.ModEq, hpow_pL, Nat.add_mul_mod_self_left]
    have hL'_dvd_pL : L' ∣ p * L :=
      (unitRepeatingDecimalLen_dvd_iff_pow_modEq hpk1_pos hcop_k1).mpr hmod_pL
    obtain ⟨d, hd⟩ := hL_dvd_L'
    have hL_pos : 0 < L := unitRepeatingDecimalLen_pos (p ^ k)
    have hd_dvd : d ∣ p := by
      rw [hd, mul_comm p L] at hL'_dvd_pL
      exact (Nat.mul_dvd_mul_iff_left hL_pos).mp hL'_dvd_pL
    rcases (Nat.dvd_prime hp).mp hd_dvd with rfl | rfl
    · have hL'_eq : L' = L := by simpa using hd
      have hmod_L : 10 ^ L ≡ 1 [MOD p ^ (k + 1)] := by
        rw [← hL'_eq]
        exact pow_unitRepeatingDecimalLen_modEq hpk1_pos hcop_k1
      rw [hpow_L] at hmod_L
      have hz : (((p ^ k * C : ℕ) : ZMod (p ^ (k + 1))) + 1) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff (p ^ k * C + 1) 1 (p ^ (k + 1))).mpr hmod_L
      have hz0 : ((p ^ k * C : ℕ) : ZMod (p ^ (k + 1))) = 0 := by
        simpa using sub_eq_zero.mpr hz
      have hpk1_dvd : p ^ (k + 1) ∣ p ^ k * C :=
        (ZMod.natCast_eq_zero_iff (p ^ k * C) (p ^ (k + 1))).mp hz0
      rw [pow_succ, Nat.mul_dvd_mul_iff_left hpk_pos] at hpk1_dvd
      exact absurd hpk1_dvd hdvd
    · rw [hd, mul_comm]

/-- For every prime $p$ and $k \ge 1$, if $p \nmid c_{p^k}$, then $p \nmid c_{p^{k+1}}$. -/
theorem not_dvd_unitRepetend_prime_pow_succ {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hndvd : ¬ p ∣ unitRepetend (p ^ k)) :
    ¬ p ∣ unitRepetend (p ^ (k + 1)) := by
  by_cases hp2 : p = 2
  · subst hp2
    simp [unitRepetend_two_pow] at hndvd
  by_cases hp5 : p = 5
  · subst hp5
    simp [unitRepetend_five_pow] at hndvd
  have hcop : Nat.Coprime p 10 := coprime_ten_of_prime hp hp2 hp5
  have hcop_k : Nat.Coprime (p ^ k) 10 := hcop.pow_left k
  have hcop_k1 : Nat.Coprime (p ^ (k + 1)) 10 := hcop.pow_left (k + 1)
  have h2_pk : 2 ≤ p ^ k := two_le_prime_pow hp hk
  have h2_pk1 : 2 ≤ p ^ (k + 1) := two_le_prime_pow hp (by omega)
  have hL' : unitRepeatingDecimalLen (p ^ (k + 1)) = p * unitRepeatingDecimalLen (p ^ k) := by
    rw [unitRepeatingDecimalLen_prime_pow_succ hp hk]
    split_ifs
    rfl
  obtain ⟨Q, hQ⟩ := pow_mul_add_one_eq (C := unitRepetend (p ^ k)) hp hp2 hk
  have hpow_k : 10 ^ unitRepeatingDecimalLen (p ^ k) = p ^ k * unitRepetend (p ^ k) + 1 :=
    pow_unitRepeatingDecimalLen_eq h2_pk hcop_k
  have hpow_k1 : 10 ^ unitRepeatingDecimalLen (p ^ (k + 1)) =
      p ^ (k + 1) * unitRepetend (p ^ (k + 1)) + 1 :=
    pow_unitRepeatingDecimalLen_eq h2_pk1 hcop_k1
  rw [hL', mul_comm p _, pow_mul, hpow_k, hQ] at hpow_k1
  have hmul_eq : p ^ (k + 1) * unitRepetend (p ^ (k + 1)) =
      p ^ (k + 1) * (unitRepetend (p ^ k) + p * Q) := by
    have hadd : p ^ (k + 1) * unitRepetend (p ^ (k + 1)) + 1 =
        p ^ (k + 1) * (unitRepetend (p ^ k) + p * Q) + 1 := by
      rw [← hpow_k1]
      ring
    exact Nat.add_right_cancel hadd
  have hC_eq : unitRepetend (p ^ (k + 1)) = unitRepetend (p ^ k) + p * Q :=
    Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (k + 1)) hmul_eq
  intro hdvd_k1
  rw [hC_eq] at hdvd_k1
  exact hndvd ((Nat.dvd_add_left ⟨Q, rfl⟩).mp hdvd_k1)

/-! ### Prime-Power Period Formula -/

/-- For every prime $p$ and $n \ge 1$, there exists $m \le n - 1$ such that
$l_{p^n} = l_p \cdot p^m$. -/
theorem exists_unitRepeatingDecimalLen_prime_pow_eq {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    ∃ m : ℕ, m ≤ n - 1 ∧ unitRepeatingDecimalLen (p ^ n) = unitRepeatingDecimalLen p * p ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero =>
    exact ⟨0, by omega, by simp⟩
  | succ k ih =>
    obtain ⟨m, hm_le, hm_eq⟩ := ih (by omega)
    rw [unitRepeatingDecimalLen_prime_pow_succ hp (by omega : 1 ≤ k + 1)]
    split_ifs with hdvd
    · exact ⟨m, by omega, hm_eq⟩
    · refine ⟨m + 1, by omega, ?_⟩
      rw [hm_eq, pow_succ]
      ring

private lemma unitRepeatingDecimalLen_prime_pow_of_eq_pow_mul {p m k n : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hc : unitRepetend p = p ^ m * k) (hk : ¬ p ∣ k) (hn : 1 ≤ n) :
    unitRepeatingDecimalLen (p ^ n) =
      if n ≤ m + 1 then unitRepeatingDecimalLen p
      else p ^ (n - (m + 1)) * unitRepeatingDecimalLen p := by
  have hcop : Nat.Coprime p 10 := coprime_ten_of_prime hp hp2 hp5
  have hlow : ∀ j : ℕ, j ≤ m →
      unitRepeatingDecimalLen (p ^ (j + 1)) = unitRepeatingDecimalLen p ∧
        unitRepetend (p ^ (j + 1)) = p ^ (m - j) * k := by
    intro j hj
    induction j with
    | zero =>
      simp only [zero_add, pow_one, Nat.sub_zero]
      exact ⟨trivial, hc⟩
    | succ j ih =>
      obtain ⟨ih_len, ih_rep⟩ := ih (by omega)
      have hcop_j1 : Nat.Coprime (p ^ (j + 1)) 10 := hcop.pow_left (j + 1)
      have hcop_j2 : Nat.Coprime (p ^ (j + 2)) 10 := hcop.pow_left (j + 2)
      have h2_j1 : 2 ≤ p ^ (j + 1) := two_le_prime_pow hp (by omega)
      have h2_j2 : 2 ≤ p ^ (j + 2) := two_le_prime_pow hp (by omega)
      have hsub : m - j = (m - (j + 1)) + 1 := by omega
      have hdvd_j1 : p ∣ unitRepetend (p ^ (j + 1)) := by
        rw [ih_rep, hsub, pow_succ]
        exact ⟨p ^ (m - (j + 1)) * k, by ring⟩
      have hlen_j2 : unitRepeatingDecimalLen (p ^ (j + 2)) = unitRepeatingDecimalLen p := by
        rw [show j + 2 = (j + 1) + 1 by rfl,
          unitRepeatingDecimalLen_prime_pow_succ hp (by omega : 1 ≤ j + 1)]
        split_ifs
        exact ih_len
      refine ⟨hlen_j2, ?_⟩
      have hmul_j1 := mul_unitRepetend_eq_pow_sub_one h2_j1 hcop_j1
      have hmul_j2 := mul_unitRepetend_eq_pow_sub_one h2_j2 hcop_j2
      rw [ih_len] at hmul_j1
      rw [hlen_j2, ← hmul_j1, ih_rep] at hmul_j2
      have hmul_eq : p ^ (j + 2) * unitRepetend (p ^ (j + 2)) =
          p ^ (j + 2) * (p ^ (m - (j + 1)) * k) := by
        rw [hmul_j2, hsub]
        ring
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (j + 2)) hmul_eq
  obtain ⟨hm_len, hm_rep⟩ := hlow m le_rfl
  simp only [Nat.sub_self, pow_zero, one_mul] at hm_rep
  have hm_ndvd : ¬ p ∣ unitRepetend (p ^ (m + 1)) := hm_rep ▸ hk
  have hhigh : ∀ t : ℕ,
      unitRepeatingDecimalLen (p ^ (m + 1 + t)) = p ^ t * unitRepeatingDecimalLen p ∧
        ¬ p ∣ unitRepetend (p ^ (m + 1 + t)) := by
    intro t
    induction t with
    | zero =>
      simpa using ⟨hm_len, hm_ndvd⟩
    | succ t ih =>
      obtain ⟨ih_len, ih_ndvd⟩ := ih
      rw [show m + 1 + (t + 1) = (m + 1 + t) + 1 by omega]
      refine ⟨?_, not_dvd_unitRepetend_prime_pow_succ hp (by omega : 1 ≤ m + 1 + t) ih_ndvd⟩
      rw [unitRepeatingDecimalLen_prime_pow_succ hp (by omega : 1 ≤ m + 1 + t)]
      split_ifs
      rw [ih_len, pow_succ]
      ring
  split_ifs with hle
  · obtain ⟨j, hj_eq⟩ : ∃ j : ℕ, j + 1 = n := ⟨n - 1, by omega⟩
    rw [← hj_eq]
    exact (hlow j (by omega)).1
  · obtain ⟨t, ht_eq⟩ : ∃ t : ℕ, m + 1 + t = n := ⟨n - (m + 1), by omega⟩
    have ht_val : t = n - (m + 1) := by omega
    rw [← ht_val, ← ht_eq]
    exact (hhigh t).1

private lemma unitRepetend_eq_pow_padicValNat_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp5 : p ≠ 5) :
    unitRepetend p = p ^ padicValNat p (unitRepetend p) * (unitRepetend p).divMaxPow p ∧
      ¬ p ∣ (unitRepetend p).divMaxPow p := by
  have hcop : Nat.Coprime p 10 := coprime_ten_of_prime hp hp2 hp5
  have hc_pos : 0 < unitRepetend p := unitRepetend_pos hp.two_le hcop
  refine ⟨?_, Nat.not_dvd_divMaxPow hp.one_lt hc_pos.ne'⟩
  rw [mul_comm]
  exact (Nat.divMaxPow_mul_pow_padicValNat p (unitRepetend p)).symm

/-- For every prime $p \notin \{2, 5\}$, writing $c_p = p^m k$ with $p \nmid k$, the repeating
decimal length of $1 / p^n$ ($n \ge 1$) equals $l_p$ for $n \le m + 1$ and
$p^{n - (m + 1)} l_p$ for $n > m + 1$. -/
theorem theorem_2_1 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    ∃ m k : ℕ, unitRepetend p = p ^ m * k ∧ ¬ p ∣ k ∧
      ∀ n : ℕ, 1 ≤ n → unitRepeatingDecimalLen (p ^ n) =
        if n ≤ m + 1 then unitRepeatingDecimalLen p
        else p ^ (n - (m + 1)) * unitRepeatingDecimalLen p := by
  obtain ⟨hc, hk⟩ := unitRepetend_eq_pow_padicValNat_mul hp hp2 hp5
  exact ⟨padicValNat p (unitRepetend p), (unitRepetend p).divMaxPow p, hc, hk,
    fun n hn ↦ unitRepeatingDecimalLen_prime_pow_of_eq_pow_mul hp hp2 hp5 hc hk hn⟩

/-- Closed-form prime-power repeating decimal length in terms of $v_p(c_p)$: for every prime
$p \notin \{2, 5\}$ and $n \ge 1$, $l_{p^n} = l_p$ if $n \le v_p(c_p) + 1$ and
$l_{p^n} = p^{n - (v_p(c_p) + 1)} l_p$ otherwise. -/
theorem unitRepeatingDecimalLen_prime_pow_eq {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hn : 1 ≤ n) :
    unitRepeatingDecimalLen (p ^ n) =
      if n ≤ padicValNat p (unitRepetend p) + 1 then unitRepeatingDecimalLen p
      else p ^ (n - (padicValNat p (unitRepetend p) + 1)) * unitRepeatingDecimalLen p := by
  obtain ⟨hc, hk⟩ := unitRepetend_eq_pow_padicValNat_mul hp hp2 hp5
  exact unitRepeatingDecimalLen_prime_pow_of_eq_pow_mul hp hp2 hp5 hc hk hn

end Papers.arxiv_2507_01295

end
