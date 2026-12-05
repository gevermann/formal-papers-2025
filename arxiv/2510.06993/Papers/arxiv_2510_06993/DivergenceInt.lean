module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Mirjanić, Daattavya Aggarwal,
   Challenger Mishra, "A remark on weighted average multiplicities in prime factorisation",
   arXiv:2510.06993, https://arxiv.org/abs/2510.06993. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06993.Defs

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Integer Weighted Average Multiplicity Divergence

This module formalizes Section 2 (`2_ProofNat.tex`) and Theorem 1 (`1_Introduction.tex`) of
Viktor Mirjanić, Daattavya Aggarwal, and Challenger Mishra,
*A remark on weighted average multiplicities in prime factorisation* (`arXiv:2510.06993`,
submitted October 2025):

1. **Mersenne ABC triples and prime-factor splitting**: For `1 ≤ n`, `(1, 2^n - 1, 2^n)` is an
   integer ABC triple with `Nat.Coprime 2 (2^n - 1)`, every prime factor `p` of `2^n - 1`
   satisfies `3 ≤ p`, and `natWamNum` / `natWamDenom` split into the `p = 2` term and the odd
   prime sum.
2. **Elementary prime-factor count bound**: Splitting primes at `2^M` gives
   `ω(m) ≤ 2^M + log m / (M log 2)` without invoking the Prime Number Theorem, yielding
   `ω(2^n - 1) / n → 0`.
3. **Real-exponent WAM divergence for `s < 1`**: `natWamReal` agrees with `natWam` on real
   exponents and diverges to `+∞` along `2^n * (2^n - 1)` for all `s < 1` (via the `s ≤ 0`
   denominator bound and Jensen concavity for `0 < s < 1`).
4. **Complex lower bound and unconditional divergence**: For `2 ≤ n` and `Re(s) < 1`, the odd-prime
   numerator sum is bounded by `n * (log 3)^(Re(s) - 1) * log 2 < n * (log 2)^Re(s)`, giving the
   ratio lower bound when `natWamDenom ≠ 0`. A Fermat-factor trichotomy on
   `(1, 2^{2^k} - 1, 2^{2^k})`, `(1, 2^{2^{k+1}} - 1, 2^{2^{k+1}})`, and
   `(1, 2^{2^k}, 2^{2^k} + 1)` avoids denominator zeros unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_06993.isIntABCTriple_mersenne`,
  `Papers.arxiv_2510_06993.natWamNum_mersenne`,
  `Papers.arxiv_2510_06993.natWamDenom_mersenne`: Mersenne ABC triples and splitting formulas.
* `Papers.arxiv_2510_06993.card_primeFactors_le`,
  `Papers.arxiv_2510_06993.tendsto_card_primeFactors_mersenne_div`: elementary bound
  `ω(2^n - 1) = o(n)`.
* `Papers.arxiv_2510_06993.natWamReal`,
  `Papers.arxiv_2510_06993.tendsto_natWamReal_mersenne`: real-exponent WAM and divergence.
* `Papers.arxiv_2510_06993.sum_factorization_norm_cpow_log_lt`,
  `Papers.arxiv_2510_06993.norm_natWam_mersenne_gt`: complex bounds for `Re(s) < 1`.
* `Papers.arxiv_2510_06993.wam_divergence_integers`: unconditional unboundedness of
  `‖intWam (a * b * c) s‖` over integer ABC triples for `Re(s) < 1`.

## Source correspondence

* `1_Introduction.tex`: `\label{thm:wam_divergence_integers}` (`wam_divergence_integers`).
* `2_ProofNat.tex`: `\label{eq:wam_num_real}` (`natWamRealNum_mersenne_gt`),
  `\label{eq:wam_num_denom_bound_s>0}` (`natWamReal_mersenne_gt_of_nonpos`),
  `\label{lemma:pf_complex_bound}` (`sum_factorization_norm_cpow_log_lt`),
  `\label{eq:pf_complex_bound}` (`sum_factorization_norm_cpow_log_lt_two`), and
  `\label{eq:complex_bound_goal}` (`norm_natWam_mersenne_gt`).

## Formalization Notes

None (explicit `2 ≤ n` thresholds for strict positivity of the odd-prime sum and denominator
non-vanishing via the Fermat-factor trichotomy are tracked directly in hypotheses and proofs).
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Topology

namespace Papers.arxiv_2510_06993

/-! ### 1. Mersenne and Fermat ABC Triples and Prime-Factor Splitting -/

/-- For `1 ≤ n`, `(1, 2^n - 1, 2^n)` is an integer ABC triple. -/
theorem isIntABCTriple_mersenne {n : ℕ} (hn : 1 ≤ n) :
    IsIntABCTriple 1 ((2 ^ n : ℤ) - 1) (2 ^ n : ℤ) := by
  have hpow : (2 : ℤ) ≤ 2 ^ n := by
    exact_mod_cast (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hn : 2 ≤ 2 ^ n)
  exact ⟨by omega, by omega, by omega, isCoprime_one_left, by omega⟩

/-- For every `n : ℕ`, `(1, 2^n, 2^n + 1)` is an integer ABC triple. -/
theorem isIntABCTriple_fermat (n : ℕ) :
    IsIntABCTriple 1 (2 ^ n : ℤ) ((2 ^ n : ℤ) + 1) := by
  have hpow : (1 : ℤ) ≤ 2 ^ n := by exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
  exact ⟨by omega, by omega, by omega, isCoprime_one_left, by omega⟩

/-- For `1 ≤ n`, `2` is coprime to `2^n - 1`. -/
theorem coprime_two_mersenne {n : ℕ} (hn : 1 ≤ n) : Nat.Coprime 2 (2 ^ n - 1) := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  have hdvd : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  have hle : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  intro h; have h1 := Nat.dvd_sub hdvd h
  rw [show 2 ^ n - (2 ^ n - 1) = 1 from by omega] at h1; omega

/-- For `1 ≤ n`, `2` is coprime to `2^n + 1`. -/
theorem coprime_two_fermat {n : ℕ} (hn : 1 ≤ n) : Nat.Coprime 2 (2 ^ n + 1) := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  have hdvd : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  intro h; have h1 := Nat.dvd_sub h hdvd
  rw [show (2 ^ n + 1) - 2 ^ n = 1 from by omega] at h1; omega

/-- Every prime factor of a number coprime to `2` is at least `3`. -/
theorem three_le_of_mem_primeFactors_of_coprime_two {q p : ℕ} (hq : Nat.Coprime 2 q)
    (hp : p ∈ q.primeFactors) : 3 ≤ p := by
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have : p ≠ 2 := fun h ↦
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hq (h ▸ Nat.dvd_of_mem_primeFactors hp)
  omega

/-- Every prime factor of `2^n - 1` (`1 ≤ n`) is at least `3`. -/
theorem three_le_of_mem_primeFactors_mersenne {n p : ℕ} (hn : 1 ≤ n)
    (hp : p ∈ (2 ^ n - 1).primeFactors) : 3 ≤ p :=
  three_le_of_mem_primeFactors_of_coprime_two (coprime_two_mersenne hn) hp

private lemma log_prime_pos {p : ℕ} (hp : p.Prime) : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

private lemma primeFactors_two_pow_mul {n q : ℕ} (hn : 1 ≤ n) (hq : Nat.Coprime 2 q) :
    (2 ^ n * q).primeFactors = insert 2 q.primeFactors ∧ 2 ∉ q.primeFactors := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hpf2 : (2 ^ n : ℕ).primeFactors = {2} :=
    Nat.primeFactors_prime_pow (by omega) Nat.prime_two
  have hdisj := (hq.pow_left n).disjoint_primeFactors
  rw [hpf2] at hdisj
  refine ⟨?_, Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self 2)⟩
  rw [Nat.primeFactors_mul (pow_ne_zero n (by norm_num)) hq0, hpf2, Finset.singleton_union]

/-- Splitting formula for `natWamNum (2^n * q) s` when `1 ≤ n` and `Nat.Coprime 2 q`. -/
theorem natWamNum_two_pow_mul {n q : ℕ} (hn : 1 ≤ n) (hq : Nat.Coprime 2 q) (s : ℂ) :
    natWamNum (2 ^ n * q) s =
      (n : ℂ) * (Real.log 2 : ℂ) ^ s +
        ∑ p ∈ q.primeFactors, (q.factorization p : ℂ) * (Real.log (p : ℝ) : ℂ) ^ s := by
  obtain ⟨hpf, hnot⟩ := primeFactors_two_pow_mul hn hq
  have hc : Nat.Coprime (2 ^ n) q := hq.pow_left n
  rw [natWamNum_def, hpf, Finset.sum_insert hnot]
  have hfac2 : (2 ^ n * q).factorization 2 = n := by
    rw [Nat.factorization_mul_apply_of_coprime hc, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hq),
      add_zero]
  rw [hfac2, show ((2 : ℕ) : ℝ) = (2 : ℝ) from by norm_num]
  congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_ne : p ≠ 2 := fun h ↦ hnot (h ▸ hp)
  have h2p : (2 ^ n : ℕ).factorization p = 0 := by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply,
      ite_eq_right (fun h ↦ (hp_ne h.symm).elim)]
  rw [Nat.factorization_mul_apply_of_coprime hc, h2p, zero_add]

/-- Splitting formula for `natWamDenom (2^n * q) s` when `1 ≤ n` and `Nat.Coprime 2 q`. -/
theorem natWamDenom_two_pow_mul {n q : ℕ} (hn : 1 ≤ n) (hq : Nat.Coprime 2 q) (s : ℂ) :
    natWamDenom (2 ^ n * q) s =
      (Real.log 2 : ℂ) ^ s + ∑ p ∈ q.primeFactors, (Real.log (p : ℝ) : ℂ) ^ s := by
  obtain ⟨hpf, hnot⟩ := primeFactors_two_pow_mul hn hq
  rw [natWamDenom_def, hpf, Finset.sum_insert hnot]; norm_num

/-- Splitting formula for `natWamNum (2^n * (2^n - 1)) s` when `1 ≤ n`. -/
theorem natWamNum_mersenne {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    natWamNum (2 ^ n * (2 ^ n - 1)) s =
      (n : ℂ) * (Real.log 2 : ℂ) ^ s +
        ∑ p ∈ (2 ^ n - 1).primeFactors,
          ((2 ^ n - 1).factorization p : ℂ) * (Real.log ((p : ℕ) : ℝ) : ℂ) ^ s :=
  natWamNum_two_pow_mul hn (coprime_two_mersenne hn) s

/-- Splitting formula for `natWamDenom (2^n * (2^n - 1)) s` when `1 ≤ n`. -/
theorem natWamDenom_mersenne {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    natWamDenom (2 ^ n * (2 ^ n - 1)) s =
      (Real.log 2 : ℂ) ^ s +
        ∑ p ∈ (2 ^ n - 1).primeFactors, (Real.log ((p : ℕ) : ℝ) : ℂ) ^ s :=
  natWamDenom_two_pow_mul hn (coprime_two_mersenne hn) s

/-! ### 2. Elementary Prime-Factor Count Bound -/

/-- Elementary bound `ω(m) ≤ 2^M + log m / (M * log 2)` obtained by splitting the prime
divisors of `m` at `2^M`. -/
theorem card_primeFactors_le {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) :
    (m.primeFactors.card : ℝ) ≤ (2 ^ M : ℝ) + Real.log (m : ℝ) / ((M : ℝ) * Real.log 2) := by
  let S₁ := m.primeFactors.filter (· < 2 ^ M)
  let S₂ := m.primeFactors.filter (fun p ↦ ¬ p < 2 ^ M)
  have hS₁ : (S₁.card : ℝ) ≤ 2 ^ M := by
    exact_mod_cast (Finset.card_le_card fun p hp ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2).trans_eq (Finset.card_range (2 ^ M))
  have hpow : (2 ^ M) ^ S₂.card ≤ ∏ p ∈ S₂, p :=
    (by simp : (2 ^ M) ^ S₂.card = ∏ _p ∈ S₂, 2 ^ M).trans_le
      (Finset.prod_le_prod fun p hp ↦ by have := (Finset.mem_filter.mp hp).2; omega)
  have hprod_le : (2 ^ M) ^ S₂.card ≤ m :=
    hpow.trans (Nat.le_of_dvd hm ((Finset.prod_dvd_prod_of_subset _ _ id
      (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd m)))
  have hS₂ : (S₂.card : ℝ) ≤ Real.log (m : ℝ) / ((M : ℝ) * Real.log 2) := by
    rw [le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hM) (Real.log_pos (by norm_num)))]
    have hlog := Real.log_le_log (by positivity)
      (by exact_mod_cast hprod_le : (((2 ^ M) ^ S₂.card : ℕ) : ℝ) ≤ m)
    push_cast at hlog; rw [Real.log_pow, Real.log_pow] at hlog; linarith
  have hsplit : (m.primeFactors.card : ℝ) = S₁.card + S₂.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (· < 2 ^ M)).symm
  linarith

/-- The ratio `ω(2^n - 1) / n` converges to `0` as `n → ∞`. -/
theorem tendsto_card_primeFactors_mersenne_div :
    Tendsto (fun n : ℕ ↦ ((2 ^ n - 1).primeFactors.card : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M0, hM0⟩ := exists_nat_gt (2 / ε)
  let M : ℕ := M0 + 1
  have hM_pos : 1 ≤ M := Nat.succ_pos M0
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hM_lt : (1 : ℝ) / M < ε / 2 := by
    have : 2 / ε < M := hM0.trans (by push_cast [M]; linarith)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [div_lt_iff₀ hε] at this; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 ^ M : ℝ) / (ε / 2))
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hm1 : 1 ≤ 2 ^ n - 1 := by
    have : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hn1
    omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log ((2 ^ n - 1 : ℕ) : ℝ) ≤ n * Real.log 2 :=
    (Real.log_le_log (Nat.cast_pos.mpr hm1)
      (by exact_mod_cast Nat.sub_le (2 ^ n) 1 : ((2 ^ n - 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ)))
      |>.trans_eq (by push_cast; rw [Real.log_pow])
  have hdiv : Real.log ((2 ^ n - 1 : ℕ) : ℝ) / (M * Real.log 2) ≤ n / M := by
    rw [div_le_iff₀ (mul_pos hM hlog2)]; exact hlog_le.trans_eq (by field_simp [hM.ne'])
  have h2M : (2 ^ M : ℝ) / n < ε / 2 := by
    have : (2 ^ M : ℝ) / (ε / 2) < n :=
      hN.trans_le (by exact_mod_cast le_trans (le_max_left N 1) hn)
    rw [div_lt_iff₀ hn_pos]; rw [div_lt_iff₀ (half_pos hε)] at this; linarith
  have hcard := card_primeFactors_le hm1 hM_pos
  have hbound : ((2 ^ n - 1).primeFactors.card : ℝ) / n ≤ (2 ^ M : ℝ) / n + 1 / M := by
    rw [div_le_iff₀ hn_pos]
    have heq : ((2 ^ M : ℝ) / n + 1 / M) * n = 2 ^ M + n / M := by field_simp [hn_pos.ne']
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; linarith

/-! ### 3. Real-Exponent WAM and Divergence for `s < 1` -/

/-- Real-exponent WAM numerator $\sum_{p \mid n} v_p(n) (\log p)^s$. -/
def natWamRealNum (n : ℕ) (s : ℝ) : ℝ :=
  ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (Real.log (p : ℝ)) ^ s

/-- Real-exponent WAM denominator $\sum_{p \mid n} (\log p)^s$. -/
def natWamRealDenom (n : ℕ) (s : ℝ) : ℝ :=
  ∑ p ∈ n.primeFactors, (Real.log (p : ℝ)) ^ s

/-- Real-exponent weighted average multiplicity for `n : ℕ` and `s : ℝ`. -/
def natWamReal (n : ℕ) (s : ℝ) : ℝ :=
  (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (Real.log (p : ℝ)) ^ s) /
    (∑ p ∈ n.primeFactors, (Real.log (p : ℝ)) ^ s)

theorem natWamRealNum_def (n : ℕ) (s : ℝ) :
    natWamRealNum n s =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (Real.log (p : ℝ)) ^ s := rfl

theorem natWamRealDenom_def (n : ℕ) (s : ℝ) :
    natWamRealDenom n s = ∑ p ∈ n.primeFactors, (Real.log (p : ℝ)) ^ s := rfl

theorem natWamReal_def (n : ℕ) (s : ℝ) :
    natWamReal n s = natWamRealNum n s / natWamRealDenom n s := rfl

private lemma ofReal_log_rpow_mem {n p : ℕ} (hp : p ∈ n.primeFactors) (s : ℝ) :
    (((Real.log (p : ℝ)) ^ s : ℝ) : ℂ) = (Real.log (p : ℝ) : ℂ) ^ (s : ℂ) :=
  Complex.ofReal_cpow (log_prime_pos (Nat.prime_of_mem_primeFactors hp)).le s

/-- Casting `natWamRealNum n s` to `ℂ` yields `natWamNum n (s : ℂ)`. -/
theorem ofReal_natWamRealNum (n : ℕ) (s : ℝ) : (natWamRealNum n s : ℂ) = natWamNum n (s : ℂ) := by
  rw [natWamRealNum_def, natWamNum_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun p hp ↦ by
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, ofReal_log_rpow_mem hp s]

/-- Casting `natWamRealDenom n s` to `ℂ` yields `natWamDenom n (s : ℂ)`. -/
theorem ofReal_natWamRealDenom (n : ℕ) (s : ℝ) :
    (natWamRealDenom n s : ℂ) = natWamDenom n (s : ℂ) := by
  rw [natWamRealDenom_def, natWamDenom_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun p hp ↦ ofReal_log_rpow_mem hp s

/-- Casting `natWamReal n s` to `ℂ` yields `natWam n (s : ℂ)`. -/
theorem ofReal_natWamReal (n : ℕ) (s : ℝ) : (natWamReal n s : ℂ) = natWam n (s : ℂ) := by
  rw [natWamReal_def, natWam_def, Complex.ofReal_div, ofReal_natWamRealNum,
    ofReal_natWamRealDenom]

/-- Real splitting formula for `natWamRealNum (2^n * (2^n - 1)) s` when `1 ≤ n`. -/
theorem natWamRealNum_mersenne {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    natWamRealNum (2 ^ n * (2 ^ n - 1)) s =
      (n : ℝ) * (Real.log 2) ^ s +
        ∑ p ∈ (2 ^ n - 1).primeFactors,
          ((2 ^ n - 1).factorization p : ℝ) * (Real.log ((p : ℕ) : ℝ)) ^ s := by
  rw [← Complex.ofReal_inj, ofReal_natWamRealNum, natWamNum_mersenne hn (s : ℂ)]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1
  · rw [(Complex.ofReal_cpow (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le s).symm]
  · exact Finset.sum_congr rfl fun p hp ↦ by rw [(ofReal_log_rpow_mem hp s).symm]

/-- Real splitting formula for `natWamRealDenom (2^n * (2^n - 1)) s` when `1 ≤ n`. -/
theorem natWamRealDenom_mersenne {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    natWamRealDenom (2 ^ n * (2 ^ n - 1)) s =
      (Real.log 2) ^ s + ∑ p ∈ (2 ^ n - 1).primeFactors, (Real.log ((p : ℕ) : ℝ)) ^ s := by
  rw [← Complex.ofReal_inj, ofReal_natWamRealDenom, natWamDenom_mersenne hn (s : ℂ)]
  simp only [Complex.ofReal_add, Complex.ofReal_sum]
  congr 1
  · exact (Complex.ofReal_cpow (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le s).symm
  · exact Finset.sum_congr rfl fun p hp ↦ (ofReal_log_rpow_mem hp s).symm

private lemma four_le_two_pow {n : ℕ} (hn : 2 ≤ n) : 4 ≤ 2 ^ n := by
  simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hn

private lemma log_mersenne_lt {n : ℕ} (hn : 2 ≤ n) :
    Real.log ((2 ^ n - 1 : ℕ) : ℝ) < (n : ℝ) * Real.log 2 := by
  have h4 := four_le_two_pow hn
  exact (Real.log_lt_log (Nat.cast_pos.mpr (by omega))
    (by exact_mod_cast (by omega : 2 ^ n - 1 < 2 ^ n) :
      ((2 ^ n - 1 : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ))).trans_eq
    (by push_cast; rw [Real.log_pow])

/-- For `2 ≤ n` and any real `s`, the numerator of `natWamReal (2^n * (2^n - 1)) s` strictly
exceeds `n * (log 2)^s`. -/
theorem natWamRealNum_mersenne_gt {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    (n : ℝ) * (Real.log 2) ^ s < natWamRealNum (2 ^ n * (2 ^ n - 1)) s := by
  have h4 := four_le_two_pow hn
  rw [natWamRealNum_mersenne (by omega)]
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < 2 ^ n - 1)
  have hfac := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd (by omega)
    (Nat.dvd_of_mem_primeFactors hp)
  have hterm : 0 < ((2 ^ n - 1).factorization p : ℝ) * (Real.log ((p : ℕ) : ℝ)) ^ s :=
    mul_pos (Nat.cast_pos.mpr hfac)
      (Real.rpow_pos_of_pos (log_prime_pos (Nat.prime_of_mem_primeFactors hp)) s)
  have hsum := lt_of_lt_of_le hterm (Finset.single_le_sum (fun q hq ↦ mul_nonneg
    (Nat.cast_nonneg _) (Real.rpow_nonneg (log_prime_pos (Nat.prime_of_mem_primeFactors hq)).le s))
    hp)
  linarith

private lemma natWamRealDenom_mersenne_pos {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    0 < natWamRealDenom (2 ^ n * (2 ^ n - 1)) s := by
  rw [natWamRealDenom_mersenne hn]
  have hlog2 : 0 < (Real.log 2) ^ s := Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) s
  have hsum : 0 ≤ ∑ p ∈ (2 ^ n - 1).primeFactors, (Real.log ((p : ℕ) : ℝ)) ^ s :=
    Finset.sum_nonneg fun p hp ↦
      Real.rpow_nonneg (log_prime_pos (Nat.prime_of_mem_primeFactors hp)).le s
  linarith

/-- For `1 ≤ n` and `s ≤ 0`, the denominator of `natWamReal (2^n * (2^n - 1)) s` is at most
`(ω(2^n - 1) + 1) * (log 2)^s`. -/
theorem natWamRealDenom_mersenne_le_of_nonpos {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ≤ 0) :
    natWamRealDenom (2 ^ n * (2 ^ n - 1)) s ≤
      (((2 ^ n - 1).primeFactors.card : ℝ) + 1) * (Real.log 2) ^ s := by
  rw [natWamRealDenom_mersenne hn]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : ∑ p ∈ (2 ^ n - 1).primeFactors, (Real.log ((p : ℕ) : ℝ)) ^ s ≤
      ((2 ^ n - 1).primeFactors.card : ℝ) * (Real.log 2) ^ s := by
    refine (Finset.sum_le_sum fun p hp ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hp3 := three_le_of_mem_primeFactors_mersenne hn hp
    exact Real.rpow_le_rpow_of_nonpos hlog2
      (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ p))) hs
  linarith

/-- For `2 ≤ n` and `s ≤ 0`, `natWamReal (2^n * (2^n - 1)) s > n / (ω(2^n - 1) + 1)`. -/
theorem natWamReal_mersenne_gt_of_nonpos {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : s ≤ 0) :
    (n : ℝ) / (((2 ^ n - 1).primeFactors.card : ℝ) + 1) <
      natWamReal (2 ^ n * (2 ^ n - 1)) s := by
  have hden_pos := natWamRealDenom_mersenne_pos (by omega : 1 ≤ n) s
  have hden_le := natWamRealDenom_mersenne_le_of_nonpos (by omega : 1 ≤ n) hs
  have hnum_gt := natWamRealNum_mersenne_gt hn s
  have hk1 : (0 : ℝ) < ((2 ^ n - 1).primeFactors.card : ℝ) + 1 := by positivity
  rw [natWamReal_def, div_lt_div_iff₀ hk1 hden_pos]
  linarith [mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg n),
    mul_lt_mul_of_pos_right hnum_gt hk1]

private lemma sum_mul_rpow_le_jensen {ι : Type*} (I : Finset ι) (w x : ι → ℝ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hw : ∀ i ∈ I, 0 ≤ w i) (hw_pos : 0 < ∑ i ∈ I, w i)
    (hx : ∀ i ∈ I, 0 ≤ x i) :
    ∑ i ∈ I, w i * x i ^ s ≤ (∑ i ∈ I, w i) ^ (1 - s) * (∑ i ∈ I, w i * x i) ^ s := by
  let W : ℝ := ∑ i ∈ I, w i
  have hW_ne : W ≠ 0 := hw_pos.ne'
  have hj := (Real.concaveOn_rpow hs0 hs1).le_map_sum (t := I) (w := fun i ↦ w i / W) (p := x)
    (fun i hi ↦ div_nonneg (hw i hi) hw_pos.le)
    (by simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ hW_ne) hx
  have h1 := mul_le_mul_of_nonneg_left hj hw_pos.le
  have hlhs : W * ∑ i ∈ I, (w i / W) • x i ^ s = ∑ i ∈ I, w i * x i ^ s := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul]; field_simp [hW_ne]
  have hrhs : ∑ i ∈ I, (w i / W) • x i = W⁻¹ * ∑ i ∈ I, w i * x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, div_eq_inv_mul, mul_assoc]
  rw [hlhs, hrhs] at h1
  have hsum_nonneg : 0 ≤ ∑ i ∈ I, w i * x i :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hx i hi)
  calc ∑ i ∈ I, w i * x i ^ s ≤ W * (W⁻¹ * ∑ i ∈ I, w i * x i) ^ s := h1
    _ = (W * (W ^ s)⁻¹) * (∑ i ∈ I, w i * x i) ^ s := by
        rw [Real.mul_rpow (inv_nonneg.mpr hw_pos.le) hsum_nonneg, Real.inv_rpow hw_pos.le]; ring
    _ = W ^ (1 - s) * (∑ i ∈ I, w i * x i) ^ s := by
        rw [Real.rpow_sub hw_pos, Real.rpow_one, div_eq_mul_inv]

/-- Jensen's inequality bound on `∑_{p ∣ m} (log p)^s` for `2 ≤ m` and `0 < s < 1`. -/
theorem sum_rpow_log_primeFactors_le_jensen {m : ℕ} (hm : 2 ≤ m) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∑ p ∈ m.primeFactors, (Real.log (p : ℝ)) ^ s ≤
      (m.primeFactors.card : ℝ) ^ (1 - s) * (Real.log (m : ℝ)) ^ s := by
  have hk_pos : (0 : ℝ) < m.primeFactors.card :=
    Nat.cast_pos.mpr (Nat.nonempty_primeFactors.mpr hm).card_pos
  have hj := sum_mul_rpow_le_jensen m.primeFactors (fun _ ↦ 1) (fun p ↦ Real.log (p : ℝ))
    hs0.le hs1.le (fun _ _ ↦ zero_le_one) (by simpa using hk_pos)
    (fun p hp ↦ (log_prime_pos (Nat.prime_of_mem_primeFactors hp)).le)
  have hsum_log : ∑ p ∈ m.primeFactors, Real.log (p : ℝ) ≤ Real.log (m : ℝ) := by
    have hprod_pos : (0 : ℝ) < ∏ p ∈ m.primeFactors, (p : ℝ) :=
      Finset.prod_pos fun p hp ↦ Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
    have hprod_le : (∏ p ∈ m.primeFactors, (p : ℝ)) ≤ m := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (by omega : 0 < m) (Nat.prod_primeFactors_dvd m)
    rw [← Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero]
    exact Real.log_le_log hprod_pos hprod_le
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hj
  simp_rw [one_mul] at hj
  exact hj.trans (by gcongr)

/-- Jensen denominator bound for `natWamRealDenom (2^n * (2^n - 1)) s` when `2 ≤ n` and
`0 < s < 1`. -/
theorem natWamRealDenom_mersenne_lt_jensen {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    natWamRealDenom (2 ^ n * (2 ^ n - 1)) s <
      (Real.log 2) ^ s +
        ((2 ^ n - 1).primeFactors.card : ℝ) ^ (1 - s) * ((n : ℝ) * Real.log 2) ^ s := by
  have h4 := four_le_two_pow hn
  have hm : 2 ≤ 2 ^ n - 1 := by omega
  have hj := sum_rpow_log_primeFactors_le_jensen hm hs0 hs1
  have hpow := Real.rpow_lt_rpow
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 ^ n - 1))) (log_mersenne_lt hn) hs0
  have hk : 0 < ((2 ^ n - 1).primeFactors.card : ℝ) ^ (1 - s) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.nonempty_primeFactors.mpr hm).card_pos) (1 - s)
  rw [natWamRealDenom_mersenne (by omega)]; linarith [mul_lt_mul_of_pos_left hpow hk]

/-- For every real `s < 1`, `natWamReal (2^n * (2^n - 1)) s → +∞` as `n → ∞`. -/
theorem tendsto_natWamReal_mersenne {s : ℝ} (hs : s < 1) :
    Tendsto (fun n : ℕ ↦ natWamReal (2 ^ n * (2 ^ n - 1)) s) atTop atTop := by
  by_cases hs0 : s ≤ 0
  · have hden : Tendsto (fun n : ℕ ↦ (((2 ^ n - 1).primeFactors.card : ℝ) + 1) / n)
        atTop (𝓝 0) := by
      simpa [add_div] using tendsto_card_primeFactors_mersenne_div.add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have hgt : ∀ᶠ n : ℕ in atTop, 0 < (((2 ^ n - 1).primeFactors.card : ℝ) + 1) / n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) / (((2 ^ n - 1).primeFactors.card : ℝ) + 1))
        atTop atTop := by
      refine (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden hgt)
        |>.inv_tendsto_nhdsGT_zero.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _; simp [inv_div]
    refine tendsto_atTop_mono' _ ?_ hinv
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (natWamReal_mersenne_gt_of_nonpos hn hs0).le
  · push Not at hs0
    let D : ℕ → ℝ := fun n ↦
      1 / (n : ℝ) + (((2 ^ n - 1).primeFactors.card : ℝ) / (n : ℝ)) ^ (1 - s)
    have hD : Tendsto D atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ ↦ (((2 ^ n - 1).primeFactors.card : ℝ) / (n : ℝ)) ^ (1 - s))
          atTop (𝓝 ((0 : ℝ) ^ (1 - s))) :=
        (Real.continuous_rpow_const (by linarith)).continuousAt.tendsto.comp
          tendsto_card_primeFactors_mersenne_div
      rw [Real.zero_rpow (by linarith)] at h2
      simpa [D] using
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).add h2
    have hD_pos : ∀ n : ℕ, 1 ≤ n → 0 < D n := fun n hn ↦ by
      have : 0 < (1 : ℝ) / n := by positivity
      have : 0 ≤ (((2 ^ n - 1).primeFactors.card : ℝ) / n) ^ (1 - s) := by positivity
      dsimp [D]; linarith
    refine tendsto_atTop_mono' _ ?_ (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hD
      (by filter_upwards [eventually_ge_atTop 1] with n hn
          exact hD_pos n hn)).inv_tendsto_nhdsGT_zero
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2s : 0 < (Real.log 2) ^ s := Real.rpow_pos_of_pos hlog2 s
    have hden_pos := natWamRealDenom_mersenne_pos (by omega : 1 ≤ n) s
    have hden_lt := natWamRealDenom_mersenne_lt_jensen hn hs0 hs
    have hDn : (D n * n) * (Real.log 2) ^ s = (Real.log 2) ^ s +
        ((2 ^ n - 1).primeFactors.card : ℝ) ^ (1 - s) * ((n : ℝ) * Real.log 2) ^ s := by
      have hnr : (n : ℝ) ^ (1 - s) * (n : ℝ) ^ s = n := by rw [← Real.rpow_add hn_pos]; simp
      have hmul : (((2 ^ n - 1).primeFactors.card : ℝ) / n) ^ (1 - s) * n =
          ((2 ^ n - 1).primeFactors.card : ℝ) ^ (1 - s) * (n : ℝ) ^ s := by
        rw [Real.div_rpow (Nat.cast_nonneg _) hn_pos.le]
        field_simp [(Real.rpow_pos_of_pos hn_pos (1 - s)).ne']; rw [mul_assoc, hnr]
      dsimp [D]
      rw [add_mul, one_div_mul_cancel hn_pos.ne', hmul, add_mul, one_mul, mul_assoc,
        ← Real.mul_rpow hn_pos.le hlog2.le]
    have hnum_gt := natWamRealNum_mersenne_gt hn s
    have hDn_pos := hD_pos n (by omega)
    calc (D n)⁻¹ = ((n : ℝ) * (Real.log 2) ^ s) / ((D n * n) * (Real.log 2) ^ s) := by
          field_simp [hn_pos.ne', hlog2s.ne', hDn_pos.ne']
      _ ≤ natWamRealNum (2 ^ n * (2 ^ n - 1)) s / natWamRealDenom (2 ^ n * (2 ^ n - 1)) s :=
          div_le_div₀ (le_trans (by positivity) hnum_gt.le) hnum_gt.le hden_pos (by linarith)
      _ = natWamReal (2 ^ n * (2 ^ n - 1)) s := (natWamReal_def _ _).symm

/-! ### 4. Complex Bound and Unconditional Divergence Theorem -/

private lemma sum_factorization_mul_log_eq_log {q : ℕ} (hq : q ≠ 0) :
    ∑ p ∈ q.primeFactors, (q.factorization p : ℝ) * Real.log (p : ℝ) = Real.log (q : ℝ) := by
  have hprod : (∏ p ∈ q.primeFactors, (p : ℝ) ^ q.factorization p) = (q : ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hq).symm
  conv_rhs => rw [← hprod]
  rw [Real.log_prod fun p hp ↦
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  exact Finset.sum_congr rfl fun p _ ↦ (Real.log_pow _ _).symm

/-- General complex numerator bound for any odd `q ≥ 3`:
`∑_{p ∣ q} v_p(q) ‖(log p)^s‖ ≤ (log 3)^(Re(s) - 1) * log q` when `Re(s) < 1`. -/
theorem sum_factorization_norm_cpow_log_le {q : ℕ} {s : ℂ} (hq : 3 ≤ q)
    (hp3 : ∀ p ∈ q.primeFactors, 3 ≤ p) (hs : s.re < 1) :
    ∑ p ∈ q.primeFactors, (q.factorization p : ℝ) * ‖(Real.log (p : ℝ) : ℂ) ^ s‖ ≤
      (Real.log 3) ^ (s.re - 1) * Real.log (q : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  let K : ℕ := ∑ p ∈ q.primeFactors, q.factorization p
  have hK_pos : 0 < K := by
    obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < q)
    exact lt_of_lt_of_le ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hq0
      (Nat.dvd_of_mem_primeFactors hp)) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp)
  have hK_r : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have h3K : 3 ^ K ≤ q :=
    calc 3 ^ K = ∏ p ∈ q.primeFactors, 3 ^ q.factorization p := by
          dsimp [K]; rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ p ∈ q.primeFactors, p ^ q.factorization p :=
          Finset.prod_le_prod fun p hp ↦ Nat.pow_le_pow_left (hp3 p hp) _
      _ = q := (Nat.prod_primeFactors_pow_factorization hq0).symm
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hK_log : (K : ℝ) ≤ Real.log (q : ℝ) / Real.log 3 := by
    rw [le_div_iff₀ hlog3]
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < ((3 ^ K : ℕ) : ℝ))
      (by exact_mod_cast h3K : ((3 ^ K : ℕ) : ℝ) ≤ q)
    push_cast at hlog; rwa [Real.log_pow] at hlog
  have hnorm : ∑ p ∈ q.primeFactors, (q.factorization p : ℝ) * ‖(Real.log (p : ℝ) : ℂ) ^ s‖ =
      ∑ p ∈ q.primeFactors, (q.factorization p : ℝ) * (Real.log (p : ℝ)) ^ s.re :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (log_prime_pos (Nat.prime_of_mem_primeFactors hp))]
  rw [hnorm]
  by_cases hs0 : s.re ≤ 0
  · calc ∑ p ∈ q.primeFactors, (q.factorization p : ℝ) * (Real.log (p : ℝ)) ^ s.re
        ≤ ∑ p ∈ q.primeFactors, (q.factorization p : ℝ) * (Real.log 3) ^ s.re :=
          Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
            hlog3 (Real.log_le_log (by norm_num) (by exact_mod_cast hp3 p hp)) hs0)
            (Nat.cast_nonneg _)
      _ = (K : ℝ) * (Real.log 3) ^ s.re := by rw [← Finset.sum_mul]; congr 1; exact_mod_cast rfl
      _ ≤ (Real.log (q : ℝ) / Real.log 3) * (Real.log 3) ^ s.re := by gcongr
      _ = (Real.log 3) ^ (s.re - 1) * Real.log (q : ℝ) := by
          rw [Real.rpow_sub hlog3, Real.rpow_one]; ring
  · push Not at hs0
    have hsumK : (∑ p ∈ q.primeFactors, (q.factorization p : ℝ)) = K := by exact_mod_cast rfl
    have hj := (sum_mul_rpow_le_jensen q.primeFactors (fun p ↦ (q.factorization p : ℝ))
      (fun p ↦ Real.log (p : ℝ)) hs0.le hs.le (fun _ _ ↦ Nat.cast_nonneg _) (hsumK ▸ hK_r)
      (fun p hp ↦ (log_prime_pos (Nat.prime_of_mem_primeFactors hp)).le)).trans_eq
      (by rw [hsumK, sum_factorization_mul_log_eq_log hq0])
    have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    calc ∑ p ∈ q.primeFactors, (q.factorization p : ℝ) * (Real.log (p : ℝ)) ^ s.re
        ≤ (K : ℝ) ^ (1 - s.re) * (Real.log (q : ℝ)) ^ s.re := hj
      _ ≤ (Real.log (q : ℝ) / Real.log 3) ^ (1 - s.re) * (Real.log (q : ℝ)) ^ s.re := by gcongr
      _ = (Real.log 3) ^ (s.re - 1) * Real.log (q : ℝ) := by
          have hq1 : (Real.log (q : ℝ)) ^ (1 - s.re) * (Real.log (q : ℝ)) ^ s.re =
              Real.log (q : ℝ) := by rw [← Real.rpow_add hlogq]; simp
          rw [Real.div_rpow hlogq.le hlog3.le, Real.rpow_sub hlog3, Real.rpow_sub hlog3,
            Real.rpow_one]
          calc (Real.log (q : ℝ)) ^ (1 - s.re) / (Real.log 3 / (Real.log 3) ^ s.re) *
                (Real.log (q : ℝ)) ^ s.re
              = ((Real.log 3) ^ s.re / Real.log 3) *
                  ((Real.log (q : ℝ)) ^ (1 - s.re) * (Real.log (q : ℝ)) ^ s.re) := by
                    field_simp [(Real.rpow_pos_of_pos hlog3 s.re).ne', hlog3.ne']
            _ = ((Real.log 3) ^ s.re / Real.log 3) * Real.log (q : ℝ) := by rw [hq1]

/-- For `2 ≤ n` and `s : ℂ` with `s.re < 1`, the odd-prime sum in the WAM numerator of
`2^n * (2^n - 1)` is strictly bounded by `n * (log 3)^(Re(s) - 1) * log 2`. -/
theorem sum_factorization_norm_cpow_log_lt {n : ℕ} {s : ℂ} (hn : 2 ≤ n) (hs : s.re < 1) :
    ∑ p ∈ (2 ^ n - 1).primeFactors,
        ((2 ^ n - 1).factorization p : ℝ) * ‖(Real.log ((p : ℕ) : ℝ) : ℂ) ^ s‖ <
      (n : ℝ) * (Real.log 3) ^ (s.re - 1) * Real.log 2 := by
  have h4 := four_le_two_pow hn
  have hle := sum_factorization_norm_cpow_log_le (by omega : 3 ≤ 2 ^ n - 1)
    (fun p hp ↦ three_le_of_mem_primeFactors_mersenne (by omega) hp) hs
  have h3 := Real.rpow_pos_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3)) (s.re - 1)
  linarith [mul_lt_mul_of_pos_left (log_mersenne_lt hn) h3]

/-- Corollary bounding the odd-prime sum in the WAM numerator of `2^n * (2^n - 1)` strictly
by `n * (log 2)^Re(s)`. -/
theorem sum_factorization_norm_cpow_log_lt_two {n : ℕ} {s : ℂ} (hn : 2 ≤ n) (hs : s.re < 1) :
    ∑ p ∈ (2 ^ n - 1).primeFactors,
        ((2 ^ n - 1).factorization p : ℝ) * ‖(Real.log ((p : ℕ) : ℝ) : ℂ) ^ s‖ <
      (n : ℝ) * (Real.log 2) ^ s.re := by
  have hlt := sum_factorization_norm_cpow_log_lt hn hs
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow := Real.rpow_lt_rpow_of_neg h2
    (Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3))
    (by linarith : s.re - 1 < 0)
  have hmul := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left hpow (by positivity : (0 : ℝ) < n)) h2
  have heq : (n : ℝ) * (Real.log 2) ^ (s.re - 1) * Real.log 2 = (n : ℝ) * (Real.log 2) ^ s.re := by
    rw [Real.rpow_sub h2, Real.rpow_one]; field_simp [h2.ne']
  linarith

private lemma log3_sub_one_mul_log2_eq (r : ℝ) :
    (Real.log 3) ^ (r - 1) * Real.log 2 =
      (Real.log 2) ^ r * (Real.log 2 / Real.log 3) ^ (1 - r) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [Real.div_rpow h2.le h3.le, Real.rpow_sub h2, Real.rpow_sub h3, Real.rpow_sub h3,
    Real.rpow_one, Real.rpow_one]
  field_simp [h2.ne', h3.ne', (Real.rpow_pos_of_pos h2 r).ne', (Real.rpow_pos_of_pos h3 r).ne']

private lemma one_sub_ratio_pos {r : ℝ} (hr : r < 1) :
    0 < 1 - (Real.log 2 / Real.log 3) ^ (1 - r) := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlt : Real.log 2 / Real.log 3 < 1 :=
    (div_lt_one h3).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  linarith [Real.rpow_lt_one (by positivity) hlt (by linarith : 0 < 1 - r)]

private lemma norm_natWamNum_two_pow_mul_ge {n q : ℕ} (hn : 1 ≤ n) (hq : Nat.Coprime 2 q)
    (s : ℂ) :
    (n : ℝ) * (Real.log 2) ^ s.re -
        ∑ p ∈ q.primeFactors, (q.factorization p : ℝ) * ‖(Real.log (p : ℝ) : ℂ) ^ s‖ ≤
      ‖natWamNum (2 ^ n * q) s‖ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [natWamNum_two_pow_mul hn hq s]
  have hnormA : ‖(n : ℂ) * (Real.log 2 : ℂ) ^ s‖ = (n : ℝ) * (Real.log 2) ^ s.re := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hlog2]
  have hnormB : ‖∑ p ∈ q.primeFactors,
        (q.factorization p : ℂ) * (Real.log (p : ℝ) : ℂ) ^ s‖ ≤
      ∑ p ∈ q.primeFactors, (q.factorization p : ℝ) * ‖(Real.log (p : ℝ) : ℂ) ^ s‖ :=
    (norm_sum_le _ _).trans_eq
      (Finset.sum_congr rfl fun p _ ↦ by rw [norm_mul, Complex.norm_natCast])
  have hrev := norm_sub_norm_le ((n : ℂ) * (Real.log 2 : ℂ) ^ s)
    (-(∑ p ∈ q.primeFactors, (q.factorization p : ℂ) * (Real.log (p : ℝ) : ℂ) ^ s))
  rw [sub_neg_eq_add, norm_neg, hnormA] at hrev; linarith

/-- Lower bound comparing `‖natWam (2^n * (2^n - 1)) s‖` to `natWamReal (2^n * (2^n - 1)) Re(s)`
for `2 ≤ n`, `Re(s) < 1`, and nonzero denominator. -/
theorem norm_natWam_mersenne_gt {n : ℕ} {s : ℂ} (hn : 2 ≤ n) (hs : s.re < 1)
    (hden : natWamDenom (2 ^ n * (2 ^ n - 1)) s ≠ 0) :
    (1 / 2) * (1 - (Real.log 2 / Real.log 3) ^ (1 - s.re)) *
        natWamReal (2 ^ n * (2 ^ n - 1)) s.re <
      ‖natWam (2 ^ n * (2 ^ n - 1)) s‖ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := (n : ℝ) * (Real.log 2) ^ s.re
  let B : ℝ := ∑ p ∈ (2 ^ n - 1).primeFactors,
    ((2 ^ n - 1).factorization p : ℝ) * ‖(Real.log ((p : ℕ) : ℝ) : ℂ) ^ s‖
  let Dr : ℝ := natWamRealDenom (2 ^ n * (2 ^ n - 1)) s.re
  have hDr : 0 < Dr := natWamRealDenom_mersenne_pos (by omega) s.re
  have hden_pos : 0 < ‖natWamDenom (2 ^ n * (2 ^ n - 1)) s‖ := norm_pos_iff.mpr hden
  have hden_le : ‖natWamDenom (2 ^ n * (2 ^ n - 1)) s‖ ≤ Dr := by
    rw [natWamDenom_mersenne (by omega)]
    refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_sum_le _ _)).trans_eq ?_)
    dsimp [Dr]; rw [natWamRealDenom_mersenne (by omega), Complex.norm_cpow_eq_rpow_re_of_pos hlog2]
    congr 1; exact Finset.sum_congr rfl fun p hp ↦
      Complex.norm_cpow_eq_rpow_re_of_pos (log_prime_pos (Nat.prime_of_mem_primeFactors hp)) s
  have hnum_ge := norm_natWamNum_two_pow_mul_ge (n := n) (q := 2 ^ n - 1) (by omega)
    (coprime_two_mersenne (by omega)) s
  have hB1 : B < A * (Real.log 2 / Real.log 3) ^ (1 - s.re) := by
    have h1 := sum_factorization_norm_cpow_log_lt hn hs
    rw [mul_assoc, log3_sub_one_mul_log2_eq s.re] at h1
    exact h1.trans_eq (by dsimp [A]; ring)
  have hB2 : B < A := sum_factorization_norm_cpow_log_lt_two hn hs
  have hnum_gt : A * (1 - (Real.log 2 / Real.log 3) ^ (1 - s.re)) <
      ‖natWamNum (2 ^ n * (2 ^ n - 1)) s‖ := by dsimp [A, B] at *; linarith
  have hreal_num : natWamRealNum (2 ^ n * (2 ^ n - 1)) s.re = A + B := by
    rw [natWamRealNum_mersenne (by omega)]; dsimp [A, B]; congr 1
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (log_prime_pos (Nat.prime_of_mem_primeFactors hp))]
  have hW : (1 / 2) * natWamReal (2 ^ n * (2 ^ n - 1)) s.re < A / Dr := by
    rw [natWamReal_def, hreal_num, one_div, mul_comm, ← div_eq_mul_inv, div_div,
      div_lt_div_iff₀ (mul_pos hDr two_pos) hDr]
    linarith [mul_lt_mul_of_pos_right (by linarith : A + B < 2 * A) hDr]
  calc (1 / 2) * (1 - (Real.log 2 / Real.log 3) ^ (1 - s.re)) *
          natWamReal (2 ^ n * (2 ^ n - 1)) s.re
      = (1 - (Real.log 2 / Real.log 3) ^ (1 - s.re)) *
          ((1 / 2) * natWamReal (2 ^ n * (2 ^ n - 1)) s.re) := by ring
    _ < (1 - (Real.log 2 / Real.log 3) ^ (1 - s.re)) * (A / Dr) :=
        mul_lt_mul_of_pos_left hW (one_sub_ratio_pos hs)
    _ = (A * (1 - (Real.log 2 / Real.log 3) ^ (1 - s.re))) / Dr := by ring
    _ < ‖natWamNum (2 ^ n * (2 ^ n - 1)) s‖ / Dr := div_lt_div_of_pos_right hnum_gt hDr
    _ ≤ ‖natWamNum (2 ^ n * (2 ^ n - 1)) s‖ / ‖natWamDenom (2 ^ n * (2 ^ n - 1)) s‖ :=
        div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_le
    _ = ‖natWam (2 ^ n * (2 ^ n - 1)) s‖ := by rw [natWam_def, norm_div]

private lemma coprime_mersenne_fermat {n : ℕ} (hn : 1 ≤ n) :
    Nat.Coprime (2 ^ n - 1) (2 ^ n + 1) := by
  have hle : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  refine Nat.coprime_of_dvd fun p hp hd1 hd2 ↦ ?_
  have hd_sub := Nat.dvd_sub hd2 hd1
  rw [show (2 ^ n + 1) - (2 ^ n - 1) = 2 from by omega] at hd_sub
  rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd_sub] at hd1
  exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp (coprime_two_mersenne hn)) hd1

private lemma natWamDenom_fermat_eq_of_mersenne_zero {n : ℕ} (hn : 1 ≤ n) (s : ℂ)
    (h1 : natWamDenom (2 ^ n * (2 ^ n - 1)) s = 0)
    (h2 : natWamDenom (2 ^ (2 * n) * (2 ^ (2 * n) - 1)) s = 0) :
    natWamDenom (2 ^ n * (2 ^ n + 1)) s = (Real.log 2 : ℂ) ^ s := by
  have h2pow : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hn
  have hmul : (2 ^ n - 1) * (2 ^ n + 1) = 2 ^ (2 * n) - 1 := by
    zify [show 1 ≤ 2 ^ n from by omega,
      show 1 ≤ 2 ^ (2 * n) from Nat.one_le_pow (2 * n) 2 (by norm_num)]
    rw [pow_mul']; ring
  have hpf : (2 ^ (2 * n) - 1).primeFactors =
      (2 ^ n - 1).primeFactors ∪ (2 ^ n + 1).primeFactors := by
    rw [← hmul, Nat.primeFactors_mul (by omega) (by omega)]
  have hsum_split : ∑ p ∈ (2 ^ (2 * n) - 1).primeFactors, (Real.log ((p : ℕ) : ℝ) : ℂ) ^ s =
      (∑ p ∈ (2 ^ n - 1).primeFactors, (Real.log ((p : ℕ) : ℝ) : ℂ) ^ s) +
        ∑ p ∈ (2 ^ n + 1).primeFactors, (Real.log ((p : ℕ) : ℝ) : ℂ) ^ s := by
    rw [hpf, Finset.sum_union (coprime_mersenne_fermat hn).disjoint_primeFactors]
  have h1' : (Real.log 2 : ℂ) ^ s +
      ∑ p ∈ (2 ^ n - 1).primeFactors, (Real.log ((p : ℕ) : ℝ) : ℂ) ^ s = 0 := by
    rwa [← natWamDenom_mersenne hn s]
  have h2' : (Real.log 2 : ℂ) ^ s +
      ((∑ p ∈ (2 ^ n - 1).primeFactors, (Real.log ((p : ℕ) : ℝ) : ℂ) ^ s) +
        ∑ p ∈ (2 ^ n + 1).primeFactors, (Real.log ((p : ℕ) : ℝ) : ℂ) ^ s) = 0 := by
    rw [← hsum_split, ← natWamDenom_mersenne (by omega : 1 ≤ 2 * n) s]; exact h2
  have hsum_f : ∑ p ∈ (2 ^ n + 1).primeFactors, (Real.log ((p : ℕ) : ℝ) : ℂ) ^ s = 0 := by
    linear_combination h2' - h1'
  rw [natWamDenom_two_pow_mul hn (coprime_two_fermat hn) s, hsum_f, add_zero]

private lemma norm_natWam_fermat_ge_of_mersenne_zero {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : s.re < 1)
    (h1 : natWamDenom (2 ^ n * (2 ^ n - 1)) s = 0)
    (h2 : natWamDenom (2 ^ (2 * n) * (2 ^ (2 * n) - 1)) s = 0) :
    (1 - (Real.log 2 / Real.log 3) ^ (1 - s.re)) * (n : ℝ) -
        (Real.log 2 / Real.log 3) ^ (1 - s.re) ≤
      ‖natWam (2 ^ n * (2 ^ n + 1)) s‖ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_norm : ‖natWamDenom (2 ^ n * (2 ^ n + 1)) s‖ = (Real.log 2) ^ s.re := by
    rw [natWamDenom_fermat_eq_of_mersenne_zero hn s h1 h2,
      Complex.norm_cpow_eq_rpow_re_of_pos hlog2]
  have hden_pos : 0 < (Real.log 2) ^ s.re := Real.rpow_pos_of_pos hlog2 s.re
  have h2pow : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hn
  have hfermat_le : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by rw [pow_succ']; omega
  have hlog_le : Real.log ((2 ^ n + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) * Real.log 2 :=
    (Real.log_le_log (by positivity)
      (by exact_mod_cast hfermat_le : ((2 ^ n + 1 : ℕ) : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ))).trans_eq
      (by push_cast; rw [Real.log_pow]; push_cast; ring)
  have h3 : 0 < (Real.log 3) ^ (s.re - 1) :=
    Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) (s.re - 1)
  have hB_le : ∑ p ∈ (2 ^ n + 1).primeFactors,
        ((2 ^ n + 1).factorization p : ℝ) * ‖(Real.log ((p : ℕ) : ℝ) : ℂ) ^ s‖ ≤
      ((n : ℝ) + 1) * (Real.log 3) ^ (s.re - 1) * Real.log 2 :=
    ((sum_factorization_norm_cpow_log_le (by omega : 3 ≤ 2 ^ n + 1)
      (fun p hp ↦ three_le_of_mem_primeFactors_of_coprime_two (coprime_two_fermat hn) hp)
      hs).trans (mul_le_mul_of_nonneg_left hlog_le h3.le)).trans_eq (by ring)
  have hB_eq : ((n : ℝ) + 1) * (Real.log 3) ^ (s.re - 1) * Real.log 2 =
      (Real.log 2) ^ s.re * (((n : ℝ) + 1) * (Real.log 2 / Real.log 3) ^ (1 - s.re)) := by
    rw [mul_assoc, log3_sub_one_mul_log2_eq s.re]; ring
  have hnum_ge : (Real.log 2) ^ s.re *
        ((1 - (Real.log 2 / Real.log 3) ^ (1 - s.re)) * (n : ℝ) -
          (Real.log 2 / Real.log 3) ^ (1 - s.re)) ≤
      ‖natWamNum (2 ^ n * (2 ^ n + 1)) s‖ := by
    linarith [norm_natWamNum_two_pow_mul_ge hn (coprime_two_fermat hn) s, hB_le.trans_eq hB_eq]
  rw [natWam_def, norm_div, hden_norm, le_div_iff₀ hden_pos]; linarith

private lemma prod_mersenne_triple (n : ℕ) :
    (1 : ℤ) * ((2 ^ n : ℤ) - 1) * (2 ^ n : ℤ) = ((2 ^ n * (2 ^ n - 1) : ℕ) : ℤ) := by
  have hle : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  push_cast [hle]; ring

private lemma prod_fermat_triple (n : ℕ) :
    (1 : ℤ) * (2 ^ n : ℤ) * ((2 ^ n : ℤ) + 1) = ((2 ^ n * (2 ^ n + 1) : ℕ) : ℤ) := by
  push_cast; ring

/-- For every `s : ℂ` with `s.re < 1` and every bound `B : ℝ`, there exists an integer ABC
triple `(a, b, c)` with nonzero WAM denominator and `B < ‖intWam (a * b * c) s‖`. -/
theorem wam_divergence_integers {s : ℂ} (hs : s.re < 1) (B : ℝ) :
    ∃ a b c : ℤ, IsIntABCTriple a b c ∧ intWamDenom (a * b * c) s ≠ 0 ∧
      B < ‖intWam (a * b * c) s‖ := by
  let α : ℝ := (Real.log 2 / Real.log 3) ^ (1 - s.re)
  have h1α : 0 < 1 - α := one_sub_ratio_pos hs
  have ht1 :=
    (tendsto_natWamReal_mersenne hs).const_mul_atTop (by positivity : 0 < (1 / 2) * (1 - α))
  have ht2 : Tendsto (fun m : ℕ ↦ (1 - α) * (m : ℝ) - α) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right _ (-α) (tendsto_natCast_atTop_atTop.const_mul_atTop h1α)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht1.eventually_gt_atTop B)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (ht2.eventually_gt_atTop B)
  let n : ℕ := max (max N₁ N₂) 2
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_max_left _ 2)
  have hnN₂ : N₂ ≤ n := le_trans (le_max_right _ _) (le_max_left _ 2)
  have hn2 : 2 ≤ n := le_max_right _ 2
  by_cases hden1 : natWamDenom (2 ^ n * (2 ^ n - 1)) s = 0
  · by_cases hden2 : natWamDenom (2 ^ (2 * n) * (2 ^ (2 * n) - 1)) s = 0
    · refine ⟨1, (2 ^ n : ℤ), (2 ^ n : ℤ) + 1, isIntABCTriple_fermat n, ?_, ?_⟩
      · rw [prod_fermat_triple, intWamDenom_natCast,
          natWamDenom_fermat_eq_of_mersenne_zero (by omega) s hden1 hden2]
        exact Complex.cpow_ne_zero_iff.mpr
          (Or.inl (Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'))
      · rw [prod_fermat_triple, intWam_natCast]
        exact lt_of_lt_of_le (hN₂ n hnN₂)
          (norm_natWam_fermat_ge_of_mersenne_zero (by omega) hs hden1 hden2)
    · refine ⟨1, (2 ^ (2 * n) : ℤ) - 1, (2 ^ (2 * n) : ℤ),
          isIntABCTriple_mersenne (by omega), ?_, ?_⟩
      · rw [prod_mersenne_triple, intWamDenom_natCast]; exact hden2
      · rw [prod_mersenne_triple, intWam_natCast]
        exact lt_trans (hN₁ (2 * n) (by omega)) (norm_natWam_mersenne_gt (by omega) hs hden2)
  · refine ⟨1, (2 ^ n : ℤ) - 1, (2 ^ n : ℤ), isIntABCTriple_mersenne (by omega), ?_, ?_⟩
    · rw [prod_mersenne_triple, intWamDenom_natCast]; exact hden1
    · rw [prod_mersenne_triple, intWam_natCast]
      exact lt_trans (hN₁ n hnN₁) (norm_natWam_mersenne_gt hn2 hs hden1)

end Papers.arxiv_2510_06993

end
