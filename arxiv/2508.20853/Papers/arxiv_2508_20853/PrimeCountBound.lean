module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Ingrid Vukusic, "Bounds for
   sets of remainders", arXiv:2508.20853 (v1), https://arxiv.org/abs/2508.20853v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Chebyshev

/-!
# Explicit Prime Counting Upper Bound (`arXiv:2508.20853`)

Formalization of the explicit prime-counting upper bound $\pi(n) \le 1.3 \, n / \log n$
(`n ≥ 2`) from Section 3 of Omkar Baraskar and Ingrid Vukusic, *Bounds for sets of remainders*
(`arXiv:2508.20853v1`, `main.tex`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2508_20853.primeCounting_le_one_point_three_mul_div_log`:
  for every `n ≥ 2`, `(Nat.primeCounting n : ℝ) ≤ (13 / 10 : ℝ) * (n : ℝ) / Real.log (n : ℝ)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.20853v1`), Section 3:
- `\label{lem:primecounting_ub}` (lines 360–365):
  `primeCounting_le_one_point_three_mul_div_log` (proved via certified finite verification for
  `2 ≤ n < 20000` together with Chebyshev's `30`-identity and Abel summation for `n ≥ 20000`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_20853

open Finset
open scoped Chebyshev ArithmeticFunction.vonMangoldt

section ElementaryLogLemmas

private lemma log_div_antitone {u v : ℝ} (hu : Real.exp 1 ≤ u) (huv : u ≤ v) :
    Real.log v / v ≤ Real.log u / u := by
  have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
  have hv_pos : 0 < v := hu_pos.trans_le huv
  have hlogu_ge : 1 ≤ Real.log u := by
    have h := Real.log_le_log (Real.exp_pos 1) hu
    rwa [Real.log_exp] at h
  have h1 : Real.log (v / u) ≤ v / u - 1 :=
    Real.log_le_sub_one_of_pos (_root_.div_pos hv_pos hu_pos)
  rw [Real.log_div hv_pos.ne' hu_pos.ne'] at h1
  have hvu : 1 ≤ v / u := (one_le_div hu_pos).mpr huv
  have h2 : Real.log v - Real.log u ≤ (v / u - 1) * Real.log u := by nlinarith
  rw [div_le_div_iff₀ hv_pos hu_pos]
  have h3 : u * (Real.log v - Real.log u) ≤ u * ((v / u - 1) * Real.log u) :=
    mul_le_mul_of_nonneg_left h2 hu_pos.le
  have h4 : u * ((v / u - 1) * Real.log u) = (v - u) * Real.log u := by field_simp
  linarith

private lemma div_log_monotone {u v : ℝ} (hu : Real.exp 1 ≤ u) (huv : u ≤ v) :
    u / Real.log u ≤ v / Real.log v := by
  have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
  have hv_pos : 0 < v := hu_pos.trans_le huv
  have hlogu_pos : 0 < Real.log u := by
    have h := Real.log_le_log (Real.exp_pos 1) hu
    rw [Real.log_exp] at h
    linarith
  have hlogv_pos : 0 < Real.log v := hlogu_pos.trans_le (Real.log_le_log hu_pos huv)
  have hanti := log_div_antitone hu huv
  rw [div_le_div_iff₀ hv_pos hu_pos] at hanti
  rw [div_le_div_iff₀ hlogu_pos hlogv_pos]
  linarith

private lemma log_sq_div_antitone {u v : ℝ} (hu : Real.exp 2 ≤ u) (huv : u ≤ v) :
    Real.log v ^ 2 / v ≤ Real.log u ^ 2 / u := by
  have hu_pos : 0 < u := (Real.exp_pos 2).trans_le hu
  have hv_pos : 0 < v := hu_pos.trans_le huv
  have hsu : Real.exp 1 ≤ Real.sqrt u := by
    rw [Real.le_sqrt (Real.exp_pos 1).le hu_pos.le, ← Real.exp_nat_mul]
    simpa using hu
  have hanti := log_div_antitone hsu (Real.sqrt_le_sqrt huv)
  rw [Real.log_sqrt hu_pos.le, Real.log_sqrt hv_pos.le] at hanti
  have hhalf : Real.log v / Real.sqrt v ≤ Real.log u / Real.sqrt u := by
    have h2 : (Real.log v / Real.sqrt v) / 2 ≤ (Real.log u / Real.sqrt u) / 2 := by
      simpa [div_div, mul_comm (2 : ℝ)] using hanti
    linarith
  have hlv_nn : 0 ≤ Real.log v / Real.sqrt v :=
    div_nonneg (Real.log_nonneg ((Real.one_le_exp (by norm_num)).trans (hu.trans huv)))
      (Real.sqrt_nonneg v)
  have hsq : (Real.log v / Real.sqrt v) ^ 2 ≤ (Real.log u / Real.sqrt u) ^ 2 :=
    pow_le_pow_left₀ hlv_nn hhalf 2
  rwa [div_pow, div_pow, Real.sq_sqrt hv_pos.le, Real.sq_sqrt hu_pos.le] at hsq

end ElementaryLogLemmas

section CertifiedFiniteCheck

private def log2Aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n < 2 then 0 else 1 + log2Aux fuel (n / 2)

private def log2Fast (n : ℕ) : ℕ := log2Aux 16 n

private lemma log2Aux_bounds (fuel n : ℕ) (hn1 : 1 ≤ n) (hn2 : n < 2 ^ (fuel + 1)) :
    2 ^ log2Aux fuel n ≤ n ∧ n < 2 ^ (log2Aux fuel n + 1) := by
  induction fuel generalizing n with
  | zero =>
    simp only [log2Aux, pow_zero] at hn2 ⊢
    omega
  | succ fuel ih =>
    simp only [log2Aux]
    split_ifs with hlt
    · simp only [pow_zero]
      omega
    · have hhalf2 : n / 2 < 2 ^ (fuel + 1) := by
        rw [pow_succ] at hn2
        omega
      obtain ⟨hlo, hhi⟩ := ih (n / 2) (by omega) hhalf2
      rw [Nat.add_comm 1 (log2Aux fuel (n / 2)), pow_succ, pow_succ]
      omega

private lemma log2Fast_bounds {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < 65536) :
    2 ^ log2Fast n ≤ n ∧ n < 2 ^ (log2Fast n + 1) :=
  log2Aux_bounds 16 n hn1 (by omega)

private def harm16 : ℕ → ℕ
  | 0 => 0
  | k + 1 => if k < 16 then 0 else harm16 k + (100000 / k + 1)

private def logUb100k (n : ℕ) : ℕ :=
  let d := log2Fast n
  let m := (16 * n - 1) / 2 ^ d + 1
  69315 * d + harm16 m

private lemma log_div_16_le_harm16 :
    ∀ k : ℕ, 16 ≤ k → Real.log ((k : ℝ) / 16) ≤ (harm16 k : ℝ) / 100000 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    simp [harm16]
  | succ k hk16 ih =>
    have hnot : ¬ k < 16 := by omega
    simp only [harm16, hnot, ↓reduceIte]
    rw [Nat.cast_add (harm16 k)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlog_step :
        Real.log (((k + 1 : ℕ) : ℝ) / 16) =
          Real.log ((k : ℝ) / 16) + Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      have hmul :
          ((k + 1 : ℕ) : ℝ) / 16 = ((k : ℝ) / 16) * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        field_simp
      rw [hmul, Real.log_mul (by positivity) (by positivity)]
    have hlog_inv : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
      have h1 :
          Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
        push_cast; field_simp; ring
      linarith
    have hceil : (1 : ℝ) / (k : ℝ) ≤ ((100000 / k + 1 : ℕ) : ℝ) / 100000 := by
      have hlt : 100000 < k * (100000 / k + 1) := Nat.lt_mul_div_succ 100000 (by omega)
      have hle : (100000 : ℝ) ≤ (k : ℝ) * ((100000 / k + 1 : ℕ) : ℝ) := by exact_mod_cast hlt.le
      rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 100000)]
      linarith
    linarith

private lemma log_le_logUb100k {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < 65536) :
    Real.log (n : ℝ) ≤ (logUb100k n : ℝ) / 100000 := by
  dsimp only [logUb100k]
  set d := log2Fast n with hd_def
  set m := (16 * n - 1) / 2 ^ d + 1
  obtain ⟨hd_lo, _⟩ := log2Fast_bounds hn1 hn2
  rw [← hd_def] at hd_lo
  have h2d_pos : 0 < 2 ^ d := by positivity
  have hm16 : 16 ≤ m := by
    have h1 : 15 * 2 ^ d ≤ 16 * 2 ^ d - 1 := by omega
    have h2 : 16 * 2 ^ d - 1 ≤ 16 * n - 1 := by omega
    have h3 : 15 ≤ (16 * n - 1) / 2 ^ d := (Nat.le_div_iff_mul_le h2d_pos).mpr (h1.trans h2)
    omega
  have hnm : 16 * n ≤ 2 ^ d * m := by
    have hlt : 16 * n - 1 < 2 ^ d * m := Nat.lt_mul_div_succ (16 * n - 1) h2d_pos
    omega
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ d * ((m : ℝ) / 16) := by
    have hnm_r : (16 : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ d * (m : ℝ) := by exact_mod_cast hnm
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog_le : Real.log (n : ℝ) ≤ (d : ℝ) * Real.log 2 + Real.log ((m : ℝ) / 16) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h1 := Real.log_le_log hn_pos hn_le
    rw [Real.log_mul (by positivity) (_root_.div_pos hm_pos (by norm_num)).ne',
      Real.log_pow] at h1
    exact h1
  have hl2 : Real.log 2 ≤ (69315 : ℝ) / 100000 := by linarith [Real.log_two_lt_d9]
  have hh := log_div_16_le_harm16 m hm16
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  push_cast
  nlinarith

private def smallPrimes140 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private def isPrimeFastAux (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => if n % p == 0 then n == p else isPrimeFastAux n ps

private def isPrimeFast (n : ℕ) : Bool :=
  1 < n && isPrimeFastAux n smallPrimes140

private lemma isPrimeFastAux_eq_true_iff (n : ℕ) (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime) :
    isPrimeFastAux n ps = true ↔ ∀ p ∈ ps, p ∣ n → n = p := by
  induction ps with
  | nil => simp [isPrimeFastAux]
  | cons p ps ih =>
    have hp : p.Prime := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq ↦ hps q (List.mem_cons_of_mem p hq)
    simp only [isPrimeFastAux, List.mem_cons]
    by_cases hmod : (n % p == 0) = true
    · have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      simp only [hmod, ↓reduceIte, beq_iff_eq]
      constructor
      · rintro rfl q (rfl | hq) hqd
        · rfl
        · exact ((Nat.prime_dvd_prime_iff_eq (hps' q hq) hp).mp hqd).symm
      · exact fun h ↦ h p (Or.inl rfl) hdvd
    · have hndvd : ¬ p ∣ n := fun hdvd ↦ hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
      simp only [hmod, Bool.false_eq_true, ↓reduceIte, ih hps']
      constructor
      · rintro h q (rfl | hq) hqd
        · exact absurd hqd hndvd
        · exact h q hq hqd
      · exact fun h q hq hqd ↦ h q (Or.inr hq) hqd

private lemma smallPrimes140_prime : ∀ p ∈ smallPrimes140, p.Prime := by
  intro p hp
  simp only [smallPrimes140, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma prime_le_141_mem : ∀ q ≤ 141, q.Prime → q ∈ smallPrimes140 := by decide

private lemma isPrimeFast_eq_true_iff {n : ℕ} (hn : n ≤ 20000) :
    isPrimeFast n = true ↔ n.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq,
    isPrimeFastAux_eq_true_iff n smallPrimes140 smallPrimes140_prime]
  constructor
  · rintro ⟨hn1, hdvd⟩
    by_contra hnp
    have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_le : n.minFac ≤ 141 := by nlinarith
    have hmem := prime_le_141_mem n.minFac hmf_le hmf_prime
    have heq := hdvd n.minFac hmem (Nat.minFac_dvd n)
    have hn_prime : n.Prime := heq ▸ hmf_prime
    exact hnp hn_prime
  · intro hp
    refine ⟨hp.one_lt, fun p hp_mem hdvd ↦ ?_⟩
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
    · exact absurd h1 (smallPrimes140_prime p hp_mem).ne_one
    · exact h2.symm

private def primeUbLoopAux : ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, k => (true, k)
  | fuel + 1, n, k =>
    if isPrimeFast n then
      let k' := k + 1
      let ok := 10 * k' * logUb100k n ≤ 13 * 100000 * n
      let res := primeUbLoopAux fuel (n + 1) k'
      (ok && res.1, res.2)
    else
      primeUbLoopAux fuel (n + 1) k

private lemma primeUbLoopAux_add (a b : ℕ) :
    ∀ n k,
      primeUbLoopAux (a + b) n k =
        let r1 := primeUbLoopAux a n k
        let r2 := primeUbLoopAux b (n + a) r1.2
        (r1.1 && r2.1, r2.2) := by
  induction a with
  | zero =>
    intro n k
    simp [primeUbLoopAux]
  | succ a ih =>
    intro n k
    rw [Nat.succ_add]
    by_cases h1 : isPrimeFast n = true
    · simp only [primeUbLoopAux, h1, ↓reduceIte]
      rw [ih (n + 1) (k + 1)]
      simp only [show n + 1 + a = n + (a + 1) by omega, Bool.and_assoc]
    · have h1' : isPrimeFast n = false := Bool.eq_false_iff.mpr h1
      simp only [primeUbLoopAux, h1', Bool.false_eq_true, ↓reduceIte]
      rw [ih (n + 1) k]
      simp only [show n + 1 + a = n + (a + 1) by omega]

private lemma primeUbLoopAux_one (n k : ℕ) :
    primeUbLoopAux 1 n k =
      if isPrimeFast n then
        let k' := k + 1
        (decide (10 * k' * logUb100k n ≤ 13 * 100000 * n), k')
      else (true, k) := by
  change primeUbLoopAux (0 + 1) n k = _
  simp only [primeUbLoopAux, Bool.and_true]

private def primeUbChunks : ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, k => (true, k)
  | c + 1, n, k =>
    let r1 := primeUbLoopAux 200 n k
    let r2 := primeUbChunks c (n + 200) r1.2
    (r1.1 && r2.1, r2.2)

private lemma primeUbChunks_eq_aux (c : ℕ) :
    ∀ n k, primeUbChunks c n k = primeUbLoopAux (200 * c) n k := by
  induction c with
  | zero =>
    intro n k
    simp [primeUbChunks, primeUbLoopAux]
  | succ c ih =>
    intro n k
    simp only [primeUbChunks]
    rw [ih, show 200 * (c + 1) = 200 + 200 * c by omega, primeUbLoopAux_add]

private lemma primeUbLoop_inv (N : ℕ) (hN : N ≤ 20000) :
    (primeUbLoopAux (N + 1) 0 0).2 = Nat.primeCounting N ∧
      ((primeUbLoopAux (N + 1) 0 0).1 = true → ∀ p, p.Prime → p ≤ N →
        10 * Nat.primeCounting p * logUb100k p ≤ 13 * 100000 * p) := by
  induction N with
  | zero =>
    have h0 : primeUbLoopAux 1 0 0 = (true, 0) := by decide
    rw [h0]
    refine ⟨by decide, fun _ p hp hle ↦ ?_⟩
    have := hp.two_le
    omega
  | succ N ih =>
    obtain ⟨hpi, hchk⟩ := ih (by omega)
    have hstep := primeUbLoopAux_add (N + 1) 1 0 0
    simp only [Nat.zero_add] at hstep
    have hpi_succ :
        Nat.primeCounting (N + 1) =
          if (N + 1).Prime then Nat.primeCounting N + 1 else Nat.primeCounting N := by
      simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
      split_ifs <;> omega
    have hisp : isPrimeFast (N + 1) = true ↔ (N + 1).Prime := isPrimeFast_eq_true_iff hN
    rw [hstep]
    dsimp only
    rw [primeUbLoopAux_one]
    by_cases hp : (N + 1).Prime
    · have htrue : isPrimeFast (N + 1) = true := hisp.mpr hp
      simp only [htrue, ↓reduceIte]
      refine ⟨by rw [hpi_succ, ite_eq_left_iff.mpr (fun h ↦ absurd hp h), hpi], ?_⟩
      intro hok p hpp hpN
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases lt_or_eq_of_le hpN with hlt | rfl
      · exact hchk hok.1 p hpp (by omega)
      · rw [hpi_succ, ite_eq_left_iff.mpr (fun h ↦ absurd hp h), ← hpi]
        exact hok.2
    · have hfalse : isPrimeFast (N + 1) = false := by
        cases h : isPrimeFast (N + 1) with
        | false => rfl
        | true => exact absurd (hisp.mp h) hp
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
      refine ⟨by rw [hpi_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hp), hpi], ?_⟩
      intro hok p hpp hpN
      rcases lt_or_eq_of_le hpN with hlt | rfl
      · exact hchk hok p hpp (by omega)
      · exact absurd hpp hp

private lemma primeUbChunks_100_ok : (primeUbChunks 100 0 0).1 = true := by decide

private lemma primeUbLoop_200_val : (primeUbLoopAux 201 0 0).2 = 46 := by decide

private lemma primeCounting_200_eq : Nat.primeCounting 200 = 46 :=
  (primeUbLoop_inv 200 (by omega)).1.symm.trans primeUbLoop_200_val

private def primesLe100 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def primes100To200 : List ℕ :=
  [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199]

private lemma two_pow_272_le_primorial_200 : 2 ^ 272 ≤ primorial 200 := by
  have h114 : 111 * 2 ^ 114 ≤ primesLe100.prod := by decide
  have h145 : 75 * 2 ^ 145 ≤ primes100To200.prod := by decide
  have hnodup1 : primesLe100.Nodup := by decide
  have hnodup2 : primes100To200.Nodup := by decide
  have hfast1 : ∀ p ∈ primesLe100, isPrimeFast p = true := by decide
  have hfast2 : ∀ p ∈ primes100To200, isPrimeFast p = true := by decide
  have hle1 : ∀ p ∈ primesLe100, p ≤ 200 := by decide
  have hle2 : ∀ p ∈ primes100To200, p ≤ 200 := by decide
  have hp1 : ∀ p ∈ primesLe100, p.Prime := fun p hp ↦
    (isPrimeFast_eq_true_iff (by have := hle1 p hp; omega)).mp (hfast1 p hp)
  have hp2 : ∀ p ∈ primes100To200, p.Prime := fun p hp ↦
    (isPrimeFast_eq_true_iff (by have := hle2 p hp; omega)).mp (hfast2 p hp)
  have hdisj : Disjoint primesLe100.toFinset primes100To200.toFinset := by decide
  have hsub :
      primesLe100.toFinset ∪ primes100To200.toFinset ⊆ (Finset.range 201).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_filter, Finset.mem_range] at hp ⊢
    rcases hp with h | h
    · exact ⟨by have := hle1 p h; omega, hp1 p h⟩
    · exact ⟨by have := hle2 p h; omega, hp2 p h⟩
  have hdvd : (∏ p ∈ primesLe100.toFinset ∪ primes100To200.toFinset, p) ∣ primorial 200 :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hprod_eq :
      (∏ p ∈ primesLe100.toFinset ∪ primes100To200.toFinset, p) =
        primesLe100.prod * primes100To200.prod := by
    rw [Finset.prod_union hdisj, List.prod_toFinset _ hnodup1, List.prod_toFinset _ hnodup2]
    simp only [List.map_id']
  have hle_prim : primesLe100.prod * primes100To200.prod ≤ primorial 200 := by
    rw [← hprod_eq]
    exact Nat.le_of_dvd (primorial_pos 200) hdvd
  have hpow272 : 2 ^ 272 ≤ (111 * 2 ^ 114) * (75 * 2 ^ 145) := by
    calc 2 ^ 272 = 2 ^ (13 + 259) := rfl
      _ = 2 ^ 13 * 2 ^ 259 := pow_add 2 13 259
      _ ≤ 8325 * 2 ^ 259 := Nat.mul_le_mul_right _ (by decide)
      _ = (111 * 75) * (2 ^ 114 * 2 ^ 145) := by rw [← pow_add]
      _ = (111 * 2 ^ 114) * (75 * 2 ^ 145) := by ring
  exact hpow272.trans ((Nat.mul_le_mul h114 h145).trans hle_prim)

private lemma theta_200_ge : (1885 / 10 : ℝ) ≤ θ 200 := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_ofNat]
  have h1 : (2 : ℝ) ^ 272 ≤ (primorial 200 : ℝ) := by exact_mod_cast two_pow_272_le_primorial_200
  have h2 : (272 : ℝ) * Real.log 2 ≤ Real.log (primorial 200 : ℝ) := by
    have h := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at h
  linarith [Real.log_two_gt_d9]

private lemma primeCounting_le_of_logUb100k {m : ℕ} (hm2 : 2 ≤ m) (hm : m < 65536)
    (hnat : 10 * Nat.primeCounting m * logUb100k m ≤ 13 * 100000 * m) :
    (Nat.primeCounting m : ℝ) ≤ (13 / 10 : ℝ) * (m : ℝ) / Real.log (m : ℝ) := by
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  rw [le_div_iff₀ hlog_pos]
  have hlog_le := log_le_logUb100k (n := m) (by omega) hm
  have hr : (10 : ℝ) * (Nat.primeCounting m : ℝ) * (logUb100k m : ℝ) ≤
      13 * 100000 * (m : ℝ) := by
    exact_mod_cast hnat
  have hmul : (Nat.primeCounting m : ℝ) * Real.log (m : ℝ) ≤
      (Nat.primeCounting m : ℝ) * ((logUb100k m : ℝ) / 100000) :=
    mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
  linarith

private lemma primeCounting_le_of_lt_20000 {n : ℕ} (hn2 : 2 ≤ n) (hn : n < 20000) :
    (Nat.primeCounting n : ℝ) ≤ (13 / 10 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
  have h20000 : (200 * 100 : ℕ) = 20000 := by norm_num
  have hok : (primeUbLoopAux 20001 0 0).1 = true := by
    have hsplit := primeUbLoopAux_add 20000 1 0 0
    have heq : (primeUbLoopAux 20000 0 0).1 = true := by
      rw [← h20000, ← primeUbChunks_eq_aux 100 0 0]
      exact primeUbChunks_100_ok
    have h20000_f : isPrimeFast 20000 = false := by decide
    rw [hsplit]
    dsimp only
    rw [primeUbLoopAux_one, h20000_f]
    simp [heq]
  have hinv := (primeUbLoop_inv 20000 le_rfl).2 hok
  induction n, hn2 using Nat.le_induction with
  | base =>
    exact primeCounting_le_of_logUb100k (by omega) (by omega) (hinv 2 (by decide) (by omega))
  | succ k hk2 ih =>
    have hk_lt : k < 20000 := by omega
    by_cases hkp : (k + 1).Prime
    · exact primeCounting_le_of_logUb100k (by omega) (by omega) (hinv (k + 1) hkp (by omega))
    · have hk3 : 3 ≤ k := by
        by_contra hlt
        have hk_eq : k = 2 := by omega
        subst hk_eq
        exact hkp (by decide : Nat.Prime 3)
      have hexp : Real.exp 1 ≤ (k : ℝ) := by
        have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        linarith [Real.exp_one_lt_d9]
      have hkle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have hmono := div_log_monotone hexp hkle
      have hpi : Nat.primeCounting (k + 1) = Nat.primeCounting k := by
        simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hkp), add_zero]
      rw [hpi]
      calc (Nat.primeCounting k : ℝ) ≤ (13 / 10 : ℝ) * (k : ℝ) / Real.log (k : ℝ) := ih hk_lt
        _ = (13 / 10 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) := by ring
        _ ≤ (13 / 10 : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.log ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hmono (by norm_num)
        _ = (13 / 10 : ℝ) * ((k + 1 : ℕ) : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by ring

end CertifiedFiniteCheck

section ChebyshevThirtyIdentity

private noncomputable def logFact (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, Real.log n

private noncomputable def stirlingMain (t : ℝ) : ℝ :=
  t * Real.log t - t + 1

private lemma stirlingMain_diff_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) * Real.log a ≤ stirlingMain b - stirlingMain a ∧
      stirlingMain b - stirlingMain a ≤ (b - a) * Real.log b := by
  have hb : 0 < b := ha.trans_le hab
  have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (_root_.div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h1
  have h2 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (_root_.div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h2
  have hlo : 0 ≤ b * (Real.log b - Real.log a) - (b - a) := by
    have hmul : b * (Real.log a - Real.log b) ≤ b * (a / b - 1) :=
      mul_le_mul_of_nonneg_left h1 hb.le
    have hsim : b * (a / b - 1) = a - b := by field_simp
    linarith
  have hhi : a * (Real.log b - Real.log a) - (b - a) ≤ 0 := by
    have hmul : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) :=
      mul_le_mul_of_nonneg_left h2 ha.le
    have hsim : a * (b / a - 1) = b - a := by field_simp
    linarith
  dsimp [stirlingMain]
  exact ⟨by linarith, by linarith⟩

private lemma logFact_nat_bounds {N : ℕ} (hN : 1 ≤ N) :
    stirlingMain N ≤ ∑ n ∈ Icc 1 N, Real.log n ∧
      ∑ n ∈ Icc 1 N, Real.log n ≤ stirlingMain N + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp [stirlingMain]
  | succ k hk ih =>
    have hsum : ∑ n ∈ Icc 1 (k + 1), Real.log n =
        (∑ n ∈ Icc 1 k, Real.log n) + Real.log ((k + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    have hdiff := stirlingMain_diff_bounds (a := (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ))
      (by exact_mod_cast hk) (by exact_mod_cast Nat.le_succ k)
    have hsub : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hsub, one_mul, one_mul] at hdiff
    rw [hsum]
    exact ⟨by linarith [ih.1, hdiff.2], by linarith [ih.2, hdiff.1]⟩

private lemma logFact_bounds {x : ℝ} (hx : 1 ≤ x) :
    stirlingMain x - Real.log x ≤ logFact x ∧ logFact x ≤ stirlingMain x + Real.log x := by
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := (Nat.one_le_floor_iff x).mpr hx
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  obtain ⟨hloN, hhiN⟩ := logFact_nat_bounds hN1
  obtain ⟨hdlo, hdhi⟩ := stirlingMain_diff_bounds hN_pos hN_le
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hdiff_nn : 0 ≤ stirlingMain x - stirlingMain (N : ℝ) :=
    (mul_nonneg (by linarith) hlogN_nn).trans hdlo
  have hdiff_le : stirlingMain x - stirlingMain (N : ℝ) ≤ Real.log x := by
    have h1 : (x - (N : ℝ)) * Real.log x ≤ 1 * Real.log x :=
      mul_le_mul_of_nonneg_right (by linarith) hlogx_nn
    linarith
  have hlogN_le_x : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hN_pos hN_le
  change stirlingMain x - Real.log x ≤ ∑ n ∈ Icc 1 N, Real.log n ∧
    ∑ n ∈ Icc 1 N, Real.log n ≤ stirlingMain x + Real.log x
  refine ⟨by linarith, ?_⟩
  calc ∑ n ∈ Icc 1 N, Real.log (n : ℝ) ≤ stirlingMain (N : ℝ) + Real.log (N : ℝ) := hhiN
    _ ≤ stirlingMain x + Real.log x := add_le_add (by linarith) hlogN_le_x

private lemma card_filter_dvd_Icc (N d : ℕ) (hd : 1 ≤ d) :
    ((Icc 1 N).filter (d ∣ ·)).card = N / d := by
  have heq : (Icc 1 N).filter (d ∣ ·) = (Icc 1 (N / d)).image (d * ·) := by
    ext m
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hm1, hmN⟩, ⟨q, rfl⟩⟩
      refine ⟨q, ⟨?_, ?_⟩, rfl⟩
      · by_contra hq0
        have hqz : q = 0 := by omega
        subst hqz; omega
      · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hmN)
    · rintro ⟨q, ⟨hq1, hqle⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hd hq1, ?_⟩, ⟨q, rfl⟩⟩
      have h := (Nat.le_div_iff_mul_le hd).mp hqle
      linarith [mul_comm q d]
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0)),
    Nat.card_Icc]
  exact Nat.add_sub_cancel (N / d) 1

private lemma logFact_eq_sum_vonMangoldt (N : ℕ) :
    ∑ m ∈ Icc 1 N, Real.log m = ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) := by
  have h1 : ∑ m ∈ Icc 1 N, Real.log m = ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, Λ d :=
    Finset.sum_congr rfl fun m _ ↦ ArithmeticFunction.vonMangoldt_sum.symm
  rw [h1]
  have h2 : ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, Λ d =
      ∑ m ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ m then Λ d else 0 := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hmN : m ≤ N := (mem_Icc.mp hm).2
    constructor
    · rintro ⟨hdvd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hm1, (Nat.le_of_dvd hm1 hdvd).trans hmN⟩, hdvd⟩
    · rintro ⟨_, hdvd⟩
      exact ⟨hdvd, by omega⟩
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
    card_filter_dvd_Icc N d (mem_Icc.mp hd).1]

private lemma logFact_div_eq_sum (x : ℝ) (k : ℕ) :
    logFact (x / k) = ∑ d ∈ Icc 1 ⌊x⌋₊, Λ d * (((⌊x⌋₊ / d) / k : ℕ) : ℝ) := by
  dsimp only [logFact]
  rw [Nat.floor_div_natCast, logFact_eq_sum_vonMangoldt]
  have hsub : Icc 1 (⌊x⌋₊ / k) ⊆ Icc 1 ⌊x⌋₊ :=
    Icc_subset_Icc_right (Nat.div_le_self _ _)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm k d]
  · intro d hd hdnot
    simp only [mem_Icc, not_and, not_le] at hd hdnot
    have hgt : ⌊x⌋₊ / k < d := hdnot hd.1
    have hzero : (⌊x⌋₊ / d) / k = 0 := by
      rw [Nat.div_div_eq_div_mul, mul_comm d k, ← Nat.div_div_eq_div_mul]
      exact Nat.div_eq_of_lt hgt
    simp [hzero]

private def chebWeightZ (q : ℕ) : ℤ :=
  (q : ℤ) - (q / 2 : ℕ) - (q / 3 : ℕ) - (q / 5 : ℕ) + (q / 30 : ℕ)

private lemma chebWeightZ_bounds (q : ℕ) : 0 ≤ chebWeightZ q ∧ chebWeightZ q ≤ 1 := by
  dsimp only [chebWeightZ]
  omega

private lemma chebWeightZ_eq_one {q : ℕ} (hq1 : 1 ≤ q) (hq5 : q ≤ 5) : chebWeightZ q = 1 := by
  dsimp only [chebWeightZ]
  omega

private noncomputable def chebU (x : ℝ) : ℝ :=
  logFact x - logFact (x / 2) - logFact (x / 3) - logFact (x / 5) + logFact (x / 30)

private lemma chebU_eq_sum (x : ℝ) :
    chebU x = ∑ d ∈ Icc 1 ⌊x⌋₊, Λ d * (chebWeightZ (⌊x⌋₊ / d) : ℝ) := by
  dsimp only [chebU]
  have h1 := logFact_eq_sum_vonMangoldt ⌊x⌋₊
  have h2 := logFact_div_eq_sum x 2
  have h3 := logFact_div_eq_sum x 3
  have h5 := logFact_div_eq_sum x 5
  have h30 := logFact_div_eq_sum x 30
  norm_num at h2 h3 h5 h30
  change logFact x = _ at h1
  rw [h1, h2, h3, h5, h30, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [chebWeightZ, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

private lemma psi_sub_psi_div_six_le_chebU (x : ℝ) : ψ x - ψ (x / 6) ≤ chebU x := by
  rw [chebU_eq_sum, Chebyshev.psi, Chebyshev.psi]
  have hfl : ⌊x / 6⌋₊ = ⌊x⌋₊ / 6 := by simpa using Nat.floor_div_natCast x 6
  rw [hfl]
  have hsplit : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n - ∑ n ∈ Ioc 0 (⌊x⌋₊ / 6), Λ n =
      ∑ n ∈ Ioc (⌊x⌋₊ / 6) ⌊x⌋₊, Λ n := by
    have hdisj : Disjoint (Ioc 0 (⌊x⌋₊ / 6)) (Ioc (⌊x⌋₊ / 6) ⌊x⌋₊) :=
      Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by simp only [mem_Ioc] at ha1 ha2; omega
    have hunion : Ioc 0 (⌊x⌋₊ / 6) ∪ Ioc (⌊x⌋₊ / 6) ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by
      ext a; simp only [mem_union, mem_Ioc]; omega
    rw [← hunion, Finset.sum_union hdisj]
    ring
  rw [hsplit]
  have hsub2 : Ioc (⌊x⌋₊ / 6) ⌊x⌋₊ ⊆ Icc 1 ⌊x⌋₊ := fun a ha ↦ by
    simp only [mem_Ioc, mem_Icc] at ha ⊢; omega
  calc ∑ d ∈ Ioc (⌊x⌋₊ / 6) ⌊x⌋₊, Λ d
      = ∑ d ∈ Ioc (⌊x⌋₊ / 6) ⌊x⌋₊, Λ d * (chebWeightZ (⌊x⌋₊ / d) : ℝ) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        simp only [mem_Ioc] at hd
        have hq1 : 1 ≤ ⌊x⌋₊ / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hq5 : ⌊x⌋₊ / d ≤ 5 := by
          by_contra hgt
          have h6d : 6 * d ≤ ⌊x⌋₊ := by
            have := (Nat.le_div_iff_mul_le (by omega)).mp (by omega : 6 ≤ ⌊x⌋₊ / d)
            linarith
          have hd_le : d ≤ ⌊x⌋₊ / 6 := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
          omega
        rw [chebWeightZ_eq_one hq1 hq5]
        simp
    _ ≤ ∑ d ∈ Icc 1 ⌊x⌋₊, Λ d * (chebWeightZ (⌊x⌋₊ / d) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun d _ _ ↦
          mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
            (by exact_mod_cast (chebWeightZ_bounds _).1)

private noncomputable def chebA : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

private noncomputable def chebB : ℝ := (6 / 5 : ℝ) * chebA

private lemma log_30_eq : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  have h30 : (30 : ℝ) = 2 * 3 * 5 := by norm_num
  rw [h30, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

private lemma chebA_bounds : (92128 / 100000 : ℝ) ≤ chebA ∧ chebA ≤ 92130 / 100000 := by
  dsimp only [chebA]
  rw [log_30_eq]
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9
  have h3hi := Real.log_three_lt_d9
  have h5lo := Real.log_five_gt_d9
  have h5hi := Real.log_five_lt_d9
  norm_num at h2lo h2hi h3lo h3hi h5lo h5hi
  exact ⟨by linarith, by linarith⟩

private lemma chebB_bounds : (110553 / 100000 : ℝ) ≤ chebB ∧ chebB ≤ 110556 / 100000 := by
  dsimp only [chebB]
  obtain ⟨hlo, hhi⟩ := chebA_bounds
  exact ⟨by linarith, by linarith⟩

private lemma chebU_upper {x : ℝ} (hx : 30 ≤ x) :
    chebU x ≤ chebA * x + 5 * Real.log x - 7 := by
  have h1 := logFact_bounds (x := x) (by linarith)
  have h2 := logFact_bounds (x := x / 2) (by linarith)
  have h3 := logFact_bounds (x := x / 3) (by linarith)
  have h5 := logFact_bounds (x := x / 5) (by linarith)
  have h30 := logFact_bounds (x := x / 30) (by linarith)
  have hx_ne : x ≠ 0 := by linarith
  have hmain :
      stirlingMain x - stirlingMain (x / 2) - stirlingMain (x / 3) -
        stirlingMain (x / 5) + stirlingMain (x / 30) = chebA * x - 1 := by
    dsimp only [stirlingMain, chebA]
    rw [Real.log_div hx_ne (by norm_num), Real.log_div hx_ne (by norm_num),
      Real.log_div hx_ne (by norm_num), Real.log_div hx_ne (by norm_num)]
    ring
  have herr :
      Real.log x + Real.log (x / 2) + Real.log (x / 3) + Real.log (x / 5) + Real.log (x / 30) =
        5 * Real.log x - (Real.log 2 + Real.log 3 + Real.log 5 + Real.log 30) := by
    rw [Real.log_div hx_ne (by norm_num), Real.log_div hx_ne (by norm_num),
      Real.log_div hx_ne (by norm_num), Real.log_div hx_ne (by norm_num)]
    ring
  have hlog900 : 6 < Real.log 2 + Real.log 3 + Real.log 5 + Real.log 30 := by
    rw [log_30_eq]
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
  dsimp only [chebU]
  linarith [h1.2, h2.1, h3.1, h5.1, h30.2]

private lemma lcmUpto_le_three_pow {n : ℕ} (hn : n < 30) : Nat.lcmUpto n ≤ 3 ^ n := by
  have hdec : ∀ k < 30, Nat.lcmUpto k ≤ 3 ^ k := by decide
  exact hdec n hn

private lemma psi_le_chebB_mul_add {x : ℝ} (hx : 1 ≤ x) :
    ψ x ≤ chebB * x + (3 / 2 : ℝ) * Real.log x ^ 2 := by
  suffices h : ∀ N : ℕ, ∀ y : ℝ, 1 ≤ y → ⌊y⌋₊ ≤ N →
      ψ y ≤ chebB * y + (3 / 2 : ℝ) * Real.log y ^ 2 from
    h ⌊x⌋₊ x hx le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro y hy1 hyN
    by_cases hy30 : y < 30
    · have hfl_lt : ⌊y⌋₊ < 30 := (Nat.floor_lt (by linarith)).mpr hy30
      have hlcm : Nat.lcmUpto ⌊y⌋₊ ≤ 3 ^ ⌊y⌋₊ := lcmUpto_le_three_pow hfl_lt
      have hpsi_eq : ψ y = Real.log (Nat.lcmUpto ⌊y⌋₊ : ℝ) := by
        rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
      have hlog_le : Real.log (Nat.lcmUpto ⌊y⌋₊ : ℝ) ≤ (⌊y⌋₊ : ℝ) * Real.log 3 := by
        have hpos : (0 : ℝ) < Nat.lcmUpto ⌊y⌋₊ := by exact_mod_cast Nat.lcmUpto_pos ⌊y⌋₊
        have hle : (Nat.lcmUpto ⌊y⌋₊ : ℝ) ≤ (3 : ℝ) ^ ⌊y⌋₊ := by exact_mod_cast hlcm
        simpa [Real.log_pow] using Real.log_le_log hpos hle
      have hlog3_le_B : Real.log 3 ≤ chebB := by
        linarith [Real.log_three_lt_d9, chebB_bounds.1]
      have hfl_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
      have hfl_nn : (0 : ℝ) ≤ ⌊y⌋₊ := Nat.cast_nonneg _
      have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hsq_nn : 0 ≤ (3 / 2 : ℝ) * Real.log y ^ 2 := by positivity
      rw [hpsi_eq]
      nlinarith
    · push Not at hy30
      have hfl_lt : ⌊y / 6⌋₊ < N := by
        have hfl6 : ⌊y / 6⌋₊ = ⌊y⌋₊ / 6 := by simpa using Nat.floor_div_natCast y 6
        have hfl_ge30 : 30 ≤ ⌊y⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hy30
        omega
      have hih := ih ⌊y / 6⌋₊ hfl_lt (y / 6) (by linarith) le_rfl
      have hstep := (psi_sub_psi_div_six_le_chebU y).trans (chebU_upper hy30)
      have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      have hlog6_lo : 179 / 100 ≤ Real.log 6 := by
        linarith [hlog6, Real.log_two_gt_d9, Real.log_three_gt_d9]
      have hlog6_hi : Real.log 6 ≤ 180 / 100 := by
        linarith [hlog6, Real.log_two_lt_d9, Real.log_three_lt_d9]
      rw [Real.log_div (by linarith) (by norm_num)] at hih
      have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
      have hBA : chebB * (y / 6) + chebA * y = chebB * y := by dsimp only [chebB]; ring
      nlinarith

end ChebyshevThirtyIdentity

section AbelSummationTail

private lemma log_200_bounds :
    (52983 / 10000 : ℝ) ≤ Real.log 200 ∧ Real.log 200 ≤ 52984 / 10000 := by
  have h200 : Real.log 200 = 3 * Real.log 2 + 2 * Real.log 5 := by
    have hmul : (200 : ℝ) = 2 ^ 3 * 5 ^ 2 := by norm_num
    rw [hmul, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  rw [h200]
  exact ⟨by linarith [Real.log_two_gt_d9, Real.log_five_gt_d9],
         by linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]⟩

private lemma log_20000_bounds :
    (99034 / 10000 : ℝ) ≤ Real.log 20000 ∧ Real.log 20000 ≤ 99035 / 10000 := by
  have h20k : Real.log 20000 = 5 * Real.log 2 + 4 * Real.log 5 := by
    have hmul : (20000 : ℝ) = 2 ^ 5 * 5 ^ 4 := by norm_num
    rw [hmul, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  rw [h20k]
  exact ⟨by linarith [Real.log_two_gt_d9, Real.log_five_gt_d9],
         by linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]⟩

private noncomputable def tailConst : ℝ :=
  chebB / (1 - 6 / Real.log 200 ^ 2)

private noncomputable def tailAntideriv (t : ℝ) : ℝ :=
  tailConst * (t / Real.log t ^ 2 + 2 * t / Real.log t ^ 3) + (3 / 2 : ℝ) * Real.log t

private lemma tailConst_bounds : (14 / 10 : ℝ) ≤ tailConst ∧ tailConst ≤ 141 / 100 := by
  dsimp only [tailConst]
  obtain ⟨hl_lo, hl_hi⟩ := log_200_bounds
  obtain ⟨hB_lo, hB_hi⟩ := chebB_bounds
  have hden_lo : 786 / 1000 ≤ 1 - 6 / Real.log 200 ^ 2 := by
    have hsq : (52983 / 10000 : ℝ) ^ 2 ≤ Real.log 200 ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hl_lo 2
    have hdiv : 6 / Real.log 200 ^ 2 ≤ 6 / (52983 / 10000 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
    norm_num at hdiv
    linarith
  have hden_hi : 1 - 6 / Real.log 200 ^ 2 ≤ 787 / 1000 := by
    have hsq : Real.log 200 ^ 2 ≤ (52984 / 10000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hl_hi 2
    have hdiv : 6 / (52984 / 10000 : ℝ) ^ 2 ≤ 6 / Real.log 200 ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
    norm_num at hdiv
    linarith
  have hden_pos : 0 < 1 - 6 / Real.log 200 ^ 2 := by linarith
  constructor
  · rw [le_div_iff₀ hden_pos]; nlinarith
  · rw [div_le_iff₀ hden_pos]; nlinarith

private lemma hasDerivAt_tailAntideriv {t : ℝ} (ht : 200 ≤ t) :
    HasDerivAt tailAntideriv
      (tailConst * (1 / Real.log t ^ 2 - 6 / Real.log t ^ 4) + (3 / 2 : ℝ) * t⁻¹) t := by
  have ht_ne : t ≠ 0 := by linarith
  have hlog_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hd_log : HasDerivAt (fun s ↦ Real.log s) t⁻¹ t := Real.hasDerivAt_log ht_ne
  have hd1 := (hasDerivAt_id t).fun_div (hd_log.fun_pow 2) (pow_ne_zero 2 hlog_ne)
  have hd2 :=
    ((hasDerivAt_id t).const_mul (2 : ℝ)).fun_div (hd_log.fun_pow 3) (pow_ne_zero 3 hlog_ne)
  have hd_sum : HasDerivAt tailAntideriv _ t :=
    ((hd1.fun_add hd2).const_mul tailConst).fun_add (hd_log.const_mul (3 / 2 : ℝ))
  refine hd_sum.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq]
  field_simp [ht_ne, hlog_ne]
  ring

private lemma pi_le_theta_div_log_add_tailAntideriv {x : ℝ} (hx : 200 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ θ x / Real.log x + tailAntideriv x := by
  have hpi_x := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := x) (by linarith)
  have hpi_200 := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := 200) (by norm_num)
  have hint_2_200 : IntervalIntegrable (fun t ↦ θ t / (t * Real.log t ^ 2))
      MeasureTheory.volume 2 200 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq 200
  have hint_200_x : IntervalIntegrable (fun t ↦ θ t / (t * Real.log t ^ 2))
      MeasureTheory.volume 200 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
      (Set.Icc_subset_Icc (by norm_num) le_rfl)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_2_200 hint_200_x
  let H' : ℝ → ℝ := fun t ↦
    tailConst * (1 / Real.log t ^ 2 - 6 / Real.log t ^ 4) + (3 / 2 : ℝ) * t⁻¹
  have hH'_cont : ContinuousOn H' (Set.Icc 200 x) := by
    intro t ht
    have ht_ne : t ≠ 0 := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hlog2_ne : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 hlog_ne
    have hlog4_ne : Real.log t ^ 4 ≠ 0 := pow_ne_zero 4 hlog_ne
    dsimp only [H']
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hH'_int : IntervalIntegrable H' MeasureTheory.volume 200 x :=
    hH'_cont.intervalIntegrable_of_Icc hx
  have hftc : ∫ t in (200 : ℝ)..x, H' t = tailAntideriv x - tailAntideriv 200 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) hH'_int
    rw [Set.uIcc_of_le hx] at ht
    exact hasDerivAt_tailAntideriv ht.1
  have hmono : ∫ t in (200 : ℝ)..x, θ t / (t * Real.log t ^ 2) ≤ ∫ t in (200 : ℝ)..x, H' t := by
    refine intervalIntegral.integral_mono_on hx hint_200_x hH'_int fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlogt_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hlogt_sq_pos : 0 < Real.log t ^ 2 := sq_pos_of_pos (Real.log_pos (by linarith [ht.1]))
    have hth_le : θ t ≤ chebB * t + (3 / 2 : ℝ) * Real.log t ^ 2 :=
      (Chebyshev.theta_le_psi t).trans (psi_le_chebB_mul_add (by linarith [ht.1]))
    have hdiv_le : θ t / (t * Real.log t ^ 2) ≤
        chebB / Real.log t ^ 2 + (3 / 2 : ℝ) * t⁻¹ := by
      have h1 := div_le_div_of_nonneg_right hth_le (mul_pos ht_pos hlogt_sq_pos).le
      have h2 : (chebB * t + (3 / 2 : ℝ) * Real.log t ^ 2) / (t * Real.log t ^ 2) =
          chebB / Real.log t ^ 2 + (3 / 2 : ℝ) * t⁻¹ := by
        field_simp [ht_pos.ne', hlogt_ne]
      linarith
    have hfactor : chebB / Real.log t ^ 2 ≤
        tailConst * (1 / Real.log t ^ 2 - 6 / Real.log t ^ 4) := by
      have hsq_mono : Real.log 200 ^ 2 ≤ Real.log t ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) (Real.log_le_log (by norm_num) ht.1) 2
      have h6_le : 6 / Real.log t ^ 2 ≤ 6 / Real.log 200 ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num)
          (sq_pos_of_pos (Real.log_pos (by norm_num))) hsq_mono
      have hden_pos : 0 < 1 - 6 / Real.log 200 ^ 2 := by
        have hsq : (52983 / 10000 : ℝ) ^ 2 ≤ Real.log 200 ^ 2 :=
          pow_le_pow_left₀ (by norm_num) log_200_bounds.1 2
        have hdiv : 6 / Real.log 200 ^ 2 ≤ 6 / (52983 / 10000 : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
        norm_num at hdiv; linarith
      have hB_nn : 0 ≤ chebB := by linarith [chebB_bounds.1]
      have hprod : chebB ≤ tailConst * (1 - 6 / Real.log t ^ 2) := by
        dsimp only [tailConst]
        calc chebB = chebB / (1 - 6 / Real.log 200 ^ 2) * (1 - 6 / Real.log 200 ^ 2) :=
              (div_mul_cancel₀ chebB hden_pos.ne').symm
          _ ≤ chebB / (1 - 6 / Real.log 200 ^ 2) * (1 - 6 / Real.log t ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hB_nn hden_pos.le)
      have h2 := div_le_div_of_nonneg_right hprod hlogt_sq_pos.le
      have h3 : tailConst * (1 - 6 / Real.log t ^ 2) / Real.log t ^ 2 =
          tailConst * (1 / Real.log t ^ 2 - 6 / Real.log t ^ 4) := by
        field_simp [hlogt_ne]
      linarith
    dsimp only [H']
    linarith
  have hconst_neg :
      (Nat.primeCounting ⌊(200 : ℝ)⌋₊ : ℝ) - θ 200 / Real.log 200 - tailAntideriv 200 ≤ 0 := by
    have hfl200 : ⌊(200 : ℝ)⌋₊ = 200 := by norm_num
    rw [hfl200, primeCounting_200_eq]
    obtain ⟨_, hl_hi⟩ := log_200_bounds
    have hlog200_pos : 0 < Real.log 200 := by linarith [log_200_bounds.1]
    have hth_div : (1885 / 10 : ℝ) / (52984 / 10000 : ℝ) ≤ θ 200 / Real.log 200 :=
      div_le_div₀ (Chebyshev.theta_nonneg 200) theta_200_ge hlog200_pos hl_hi
    have hg1 : 200 / (52984 / 10000 : ℝ) ^ 2 ≤ 200 / Real.log 200 ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hlog200_pos 2)
        (pow_le_pow_left₀ hlog200_pos.le hl_hi 2)
    have hg2 : 400 / (52984 / 10000 : ℝ) ^ 3 ≤ 2 * 200 / Real.log 200 ^ 3 := by
      rw [show (2 * 200 : ℝ) / Real.log 200 ^ 3 = 400 / Real.log 200 ^ 3 by ring]
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hlog200_pos 3)
        (pow_le_pow_left₀ hlog200_pos.le hl_hi 3)
    have htc := tailConst_bounds.1
    dsimp only [tailAntideriv]
    norm_num at hth_div hg1 hg2 ⊢
    nlinarith
  linarith

private lemma primeCounting_le_of_ge_20000 {n : ℕ} (hn : 20000 ≤ n) :
    (Nat.primeCounting n : ℝ) ≤ (13 / 10 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
  set x : ℝ := (n : ℝ)
  have hx : (20000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  change 20000 ≤ x at hx
  have hx_pos : 0 < x := by linarith
  have hlog_ge : (99034 / 10000 : ℝ) ≤ Real.log x :=
    log_20000_bounds.1.trans (Real.log_le_log (by norm_num) hx)
  have hlog_pos : 0 < Real.log x := by linarith
  have hpi := pi_le_theta_div_log_add_tailAntideriv (by linarith : 200 ≤ x)
  rw [Nat.floor_natCast] at hpi
  have hth_le : θ x ≤ chebB * x + (3 / 2 : ℝ) * Real.log x ^ 2 :=
    (Chebyshev.theta_le_psi x).trans (psi_le_chebB_mul_add (by linarith))
  have hexp2 : Real.exp 2 ≤ 20000 := by
    have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlogsq_div : Real.log x ^ 2 / x ≤ (99035 / 10000 : ℝ) ^ 2 / 20000 := by
    have h1 := log_sq_div_antitone hexp2 hx
    have h2 : Real.log 20000 ^ 2 / 20000 ≤ (99035 / 10000 : ℝ) ^ 2 / 20000 :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) log_20000_bounds.2 2) (by norm_num)
    exact h1.trans h2
  have hinv_le : 1 / Real.log x ≤ 1 / (99034 / 10000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog_ge
  have hinv2_le : 2 / Real.log x ^ 2 ≤ 2 / (99034 / 10000 : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) hlog_ge 2)
  have hmul_le : (Nat.primeCounting n : ℝ) * Real.log x ≤
      θ x + tailConst * (x / Real.log x + 2 * x / Real.log x ^ 2) +
        (3 / 2 : ℝ) * Real.log x ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hpi hlog_pos.le
    have h2 : (θ x / Real.log x + tailAntideriv x) * Real.log x =
        θ x + tailConst * (x / Real.log x + 2 * x / Real.log x ^ 2) +
          (3 / 2 : ℝ) * Real.log x ^ 2 := by
      dsimp only [tailAntideriv]; field_simp; ring
    linarith
  have hterm_tail :
      tailConst * (x / Real.log x + 2 * x / Real.log x ^ 2) ≤
        (141 / 100 : ℝ) * (1 / (99034 / 10000 : ℝ) + 2 / (99034 / 10000 : ℝ) ^ 2) * x := by
    have htc := tailConst_bounds.2
    have htc_nn : 0 ≤ tailConst := by linarith [tailConst_bounds.1]
    have hsum : x / Real.log x + 2 * x / Real.log x ^ 2 =
        (1 / Real.log x + 2 / Real.log x ^ 2) * x := by ring
    rw [hsum]
    have h1 : 1 / Real.log x + 2 / Real.log x ^ 2 ≤
        1 / (99034 / 10000 : ℝ) + 2 / (99034 / 10000 : ℝ) ^ 2 := add_le_add hinv_le hinv2_le
    have h1x : (1 / Real.log x + 2 / Real.log x ^ 2) * x ≤
        (1 / (99034 / 10000 : ℝ) + 2 / (99034 / 10000 : ℝ) ^ 2) * x :=
      mul_le_mul_of_nonneg_right h1 hx_pos.le
    have hsum_nn : 0 ≤ (1 / Real.log x + 2 / Real.log x ^ 2) * x := by positivity
    nlinarith
  have hlogsq_x : Real.log x ^ 2 ≤ ((99035 / 10000 : ℝ) ^ 2 / 20000) * x :=
    (div_le_iff₀ hx_pos).mp hlogsq_div
  have hB_hi := chebB_bounds.2
  rw [le_div_iff₀ hlog_pos]
  norm_num at hterm_tail hlogsq_x
  nlinarith

end AbelSummationTail

section MainTheorems

/-- For every integer `n ≥ 2`, the prime counting function satisfies
`(Nat.primeCounting n : ℝ) ≤ (13 / 10 : ℝ) * n / Real.log n`. -/
theorem primeCounting_le_one_point_three_mul_div_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.primeCounting n : ℝ) ≤ (13 / 10 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
  by_cases hlt : n < 20000
  · exact primeCounting_le_of_lt_20000 hn hlt
  · exact primeCounting_le_of_ge_20000 (not_lt.mp hlt)

end MainTheorems

end Papers.arxiv_2508_20853
