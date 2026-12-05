module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen Cung, Son Duong Hong, "On the
   largest prime divisor of polynomial and related problem", arXiv:2503.07793,
   https://arxiv.org/abs/2503.07793. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Papers.arxiv_2503_07793.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_07793.PellDivisibility
import Papers.arxiv_2503_07793.Preliminaries

/-!
# Cyclotomic Polynomials and `X ^ m - 1` in $\mathcal{P}$ (Section 3.4)

This module formalizes Section 3.4 of Cung and Duong Hong (`arXiv:2503.07793v1`) under standard
Lean axioms:

1. **Binomials `X ^ m - 1` in $\mathcal{P}$** (`X_pow_sub_one_inFactorialSet`, Proposition 3.7):
   for every `m ≥ 1`, `X ^ m - 1` divides `n!` for infinitely many `n : ℕ`.
2. **Cyclotomic polynomials in $\mathcal{P}$** (`cyclotomic_inFactorialSet`): for every `m ≥ 1`,
   `Polynomial.cyclotomic m ℤ` belongs to $\mathcal{P}$.
3. **Asymptotic largest-prime-factor bounds** (`X_pow_sub_one_maxPrimeFac_lt_rpow` and
   `cyclotomic_maxPrimeFac_lt_rpow`): for every `m ≥ 1` and `ε > 0`, there exist infinitely many
   positive integers `n ≥ 1` at which `X ^ m - 1` and `Polynomial.cyclotomic m ℤ` are nonzero and
   their largest prime factors are strictly less than `n ^ ε`.

## Main declarations

- `Papers.arxiv_2503_07793.X_pow_sub_one_inFactorialSet`: Proposition 3.7 (`X ^ m - 1 ∈ 𝒫`).
- `Papers.arxiv_2503_07793.cyclotomic_inFactorialSet`: `Polynomial.cyclotomic m ℤ ∈ 𝒫`.
- `Papers.arxiv_2503_07793.X_pow_sub_one_maxPrimeFac_lt_rpow`: `P^+(|n ^ m - 1|) < n ^ ε`
  infinitely often.
- `Papers.arxiv_2503_07793.cyclotomic_maxPrimeFac_lt_rpow`: `P^+(|Φ_m(n)|) < n ^ ε`
  infinitely often.

## Source correspondence

- `main.tex`, Section 3.4, Proposition 3.7 (lines 285–303):
  `X_pow_sub_one_inFactorialSet`, `cyclotomic_inFactorialSet`,
  `X_pow_sub_one_maxPrimeFac_lt_rpow`, `cyclotomic_maxPrimeFac_lt_rpow`.
-/

open scoped BigOperators Polynomial
open Polynomial Finset Filter

namespace Papers.arxiv_2503_07793

private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : a.Prime := hS a (Finset.mem_insert_self a t)
    have ht : ∀ p ∈ t, p.Prime := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    have hcop : a.Coprime (∏ p ∈ t, p) := by
      rw [Nat.coprime_prod_right_iff]
      intro p hp
      exact (Nat.coprime_primes ha (ht p hp)).mpr fun h ↦ hat (h ▸ hp)
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Nat.totient_mul hcop,
      Nat.totient_prime ha, ih ht]

private lemma natAbs_eval_le_sum_coeff_mul_pow {P : ℤ[X]} {d n : ℕ} (hdeg : P.natDegree ≤ d)
    (hn : 1 ≤ n) :
    (P.eval (n : ℤ)).natAbs ≤ (∑ j ∈ Finset.range (d + 1), (P.coeff j).natAbs) * n ^ d := by
  have hn_nn : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
  have habs : |P.eval (n : ℤ)| ≤
      (∑ j ∈ Finset.range (d + 1), |P.coeff j|) * (n : ℤ) ^ d := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    calc |∑ j ∈ Finset.range (d + 1), P.coeff j * (n : ℤ) ^ j|
      _ ≤ ∑ j ∈ Finset.range (d + 1), |P.coeff j * (n : ℤ) ^ j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range (d + 1), |P.coeff j| * (n : ℤ) ^ j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg hn_nn j)]
      _ ≤ ∑ j ∈ Finset.range (d + 1), |P.coeff j| * (n : ℤ) ^ d := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_le : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by exact_mod_cast hn) hj_le) (abs_nonneg _)
      _ = (∑ j ∈ Finset.range (d + 1), |P.coeff j|) * (n : ℤ) ^ d := by rw [← Finset.sum_mul]
  have hcast : ((P.eval (n : ℤ)).natAbs : ℤ) ≤
      (((∑ j ∈ Finset.range (d + 1), (P.coeff j).natAbs) * n ^ d : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    refine habs.trans (le_of_eq ?_)
    push_cast
    rfl
  exact Int.ofNat_le.mp hcast

private lemma X_pow_sub_one_witnesses {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧
      (X ^ m - 1 : ℤ[X]).eval (n : ℤ) ≠ 0 ∧
      (X ^ m - 1 : ℤ[X]).eval (n : ℤ) ∣ (n.factorial : ℤ) ∧
      (Nat.maxPrimeFac ((X ^ m - 1 : ℤ[X]).eval (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ ε := by
  set ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_right ε (1 / 2)
  have hε'_le : ε' ≤ ε := min_le_left ε (1 / 2)
  obtain ⟨M₀, hM₀, hprod⟩ := exists_finset_primes_gt_prod_gt 1 (2 * (m : ℝ) / ε')
  set S : Finset ℕ := (Finset.Icc 2 M₀).filter Nat.Prime
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have h2_mem : 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hM₀⟩, Nat.prime_two⟩
  set K : ℕ := ∏ p ∈ S, p
  have hK_pos : 0 < K := Finset.prod_pos fun p hp ↦ (hS_prime p hp).pos
  have hK_ge2 : 2 ≤ K := Nat.le_of_dvd hK_pos (Finset.dvd_prod_of_mem _ h2_mem)
  have hK_totient : K.totient = ∏ p ∈ S, (p - 1) := totient_prod_primes S hS_prime
  have hKt_pos : 0 < K.totient := Nat.totient_pos.mpr hK_pos
  set D : ℕ := m * K.totient
  have hratio_eq : ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) = (K : ℝ) / (K.totient : ℝ) := by
    rw [Finset.prod_div_distrib]
    congr 1
    · simp [K]
    · rw [hK_totient, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [Nat.cast_sub (hS_prime p hp).one_le, Nat.cast_one]
  have hD_lt_epsK : 2 * (D : ℝ) < ε' * (K : ℝ) := by
    have h1 : 2 * (m : ℝ) / ε' < (K : ℝ) / (K.totient : ℝ) := hratio_eq ▸ hprod
    have hKt_real : (0 : ℝ) < (K.totient : ℝ) := by exact_mod_cast hKt_pos
    have h2 : 2 * (m : ℝ) * (K.totient : ℝ) < (K : ℝ) * ε' :=
      (div_lt_div_iff₀ hε'_pos hKt_real).mp h1
    have hD_cast : (D : ℝ) = (m : ℝ) * (K.totient : ℝ) := by push_cast [D]; rfl
    linarith
  have hD_add_one : D + 1 ≤ K := by
    have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := by positivity
    have hD_nonneg : (0 : ℝ) ≤ (D : ℝ) := by positivity
    have hDK_real : (D : ℝ) < (K : ℝ) := by nlinarith
    have hDK : D < K := by exact_mod_cast hDK_real
    omega
  set P : ℕ → ℤ[X] := fun d ↦ (Polynomial.cyclotomic d ℤ).comp (X ^ m)
  have hP_monic : ∀ d : ℕ, (P d).Monic := fun d ↦
    (cyclotomic_int_monic d).comp (monic_X_pow m) (by rw [natDegree_X_pow]; omega)
  have hP_deg : ∀ d ∈ K.divisors, P d ≠ 0 ∧ (P d).natDegree ≤ D := by
    intro d hd
    refine ⟨(hP_monic d).ne_zero, ?_⟩
    have hd_tot : d.totient ≤ K.totient :=
      Nat.le_of_dvd hKt_pos (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    calc (P d).natDegree
      _ = (Polynomial.cyclotomic d ℤ).natDegree * (X ^ m : ℤ[X]).natDegree := natDegree_comp
      _ = d.totient * m := by rw [natDegree_cyclotomic_int, natDegree_X_pow]
      _ ≤ K.totient * m := Nat.mul_le_mul_right m hd_tot
      _ = D := mul_comm _ _
  set Q : ℤ[X] := X ^ K
  have hQ_lead : 0 < Q.leadingCoeff := by
    rw [show Q.leadingCoeff = 1 from (monic_X_pow K).leadingCoeff]
    exact zero_lt_one
  have hQ_deg : D + 1 ≤ Q.natDegree := by
    rwa [show Q.natDegree = K from natDegree_X_pow K]
  obtain ⟨S₁, hS₁⟩ := eval_prod_dvd_eval_factorial_of_natDegree_le K.divisors P D hP_deg
    hQ_lead hQ_deg
  set C₁ : ℕ :=
    K.divisors.sup (fun d ↦ ∑ j ∈ Finset.range (D + 1), ((P d).coeff j).natAbs) + 1
  have hC₁_pos : 0 < C₁ := Nat.succ_pos _
  set δ : ℝ := ε' * (K : ℝ) - (D : ℝ)
  have hδ_pos : 0 < δ := by
    have hD_nonneg : (0 : ℝ) ≤ (D : ℝ) := by positivity
    linarith
  have htend : Tendsto (fun s : ℕ ↦ (s : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨S₂, hS₂⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop ((C₁ : ℝ) + 1))
  intro N
  set s : ℕ := max (max N 2) (max S₁ S₂)
  have hsN : N ≤ s := le_trans (le_max_left N 2) (le_max_left _ _)
  have hs2 : 2 ≤ s := le_trans (le_max_right N 2) (le_max_left _ _)
  have hsS₁ : S₁ ≤ s := le_trans (le_max_left S₁ S₂) (le_max_right _ _)
  have hsS₂ : S₂ ≤ s := le_trans (le_max_right S₁ S₂) (le_max_right _ _)
  set n : ℕ := s ^ K
  have hs_le_n : s ≤ n := Nat.le_self_pow (by omega) s
  have hnN : N ≤ n := hsN.trans hs_le_n
  have hn2 : 2 ≤ n := hs2.trans hs_le_n
  have hn1 : 1 ≤ n := by omega
  have hz_pos : (0 : ℤ) < (X ^ m - 1 : ℤ[X]).eval (n : ℤ) := by
    have hn_le_pow : (n : ℤ) ≤ (n : ℤ) ^ m := by
      have : n ≤ n ^ m := Nat.le_self_pow (by omega) n
      exact_mod_cast this
    have hn_ge2 : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn2
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    linarith
  have hz_ne : (X ^ m - 1 : ℤ[X]).eval (n : ℤ) ≠ 0 := hz_pos.ne'
  have hprod_eval_eq :
      (∏ d ∈ K.divisors, (P d).eval (s : ℤ)) = (X ^ m - 1 : ℤ[X]).eval (n : ℤ) := by
    rw [← Polynomial.eval_prod, ← Polynomial.prod_comp,
      prod_cyclotomic_int_eq_X_pow_sub_one hK_pos]
    simp only [eval_comp, eval_sub, eval_pow, eval_X, eval_one, n, Nat.cast_pow]
    rw [← pow_mul, ← pow_mul, mul_comm m K]
  have hdvd_fact : (X ^ m - 1 : ℤ[X]).eval (n : ℤ) ∣ (n.factorial : ℤ) := by
    obtain ⟨_, hdvd⟩ := hS₁ s hsS₁
    rw [Polynomial.eval_prod, hprod_eval_eq] at hdvd
    simpa [Q, n] using hdvd
  have hm_bd : ∀ d ∈ K.divisors,
      (P d).eval (s : ℤ) ≠ 0 ∧ ((P d).eval (s : ℤ)).natAbs ≤ C₁ * s ^ D := by
    intro d hd
    refine ⟨?_, ?_⟩
    · have hne : (∏ d ∈ K.divisors, (P d).eval (s : ℤ)) ≠ 0 := hprod_eval_eq ▸ hz_ne
      exact Finset.prod_ne_zero_iff.mp hne d hd
    · have h1 := natAbs_eval_le_sum_coeff_mul_pow (hP_deg d hd).2 (by omega : 1 ≤ s)
      have h2 : ∑ j ∈ Finset.range (D + 1), ((P d).coeff j).natAbs ≤ C₁ :=
        le_trans (Finset.le_sup (f := fun d ↦
          ∑ j ∈ Finset.range (D + 1), ((P d).coeff j).natAbs) hd) (Nat.le_succ _)
      exact h1.trans (Nat.mul_le_mul_right (s ^ D) h2)
  have hmax_lt : (Nat.maxPrimeFac ((X ^ m - 1 : ℤ[X]).eval (n : ℤ)).natAbs : ℝ) <
      ((C₁ : ℝ) + 1) * (s : ℝ) ^ D :=
    maxPrimeFac_mul_prod_seq_lt_const_mul_pow K.divisors (fun d ↦ (P d).eval (s : ℤ))
      (dvd_of_eq hprod_eval_eq.symm) hC₁_pos (by omega : 1 ≤ s) hm_bd
  have hlt_rpow_eps' : ((C₁ : ℝ) + 1) * (s : ℝ) ^ D < (n : ℝ) ^ ε' := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hD_pos : (0 : ℝ) < (s : ℝ) ^ (D : ℝ) := Real.rpow_pos_of_pos hs_pos (D : ℝ)
    have hC_lt : (C₁ : ℝ) + 1 < (s : ℝ) ^ δ := hS₂ s hsS₂
    calc ((C₁ : ℝ) + 1) * (s : ℝ) ^ D
      _ = ((C₁ : ℝ) + 1) * (s : ℝ) ^ (D : ℝ) := by rw [Real.rpow_natCast]
      _ < (s : ℝ) ^ δ * (s : ℝ) ^ (D : ℝ) := mul_lt_mul_of_pos_right hC_lt hD_pos
      _ = (s : ℝ) ^ (δ + (D : ℝ)) := (Real.rpow_add hs_pos δ (D : ℝ)).symm
      _ = (s : ℝ) ^ ((K : ℝ) * ε') := by congr 1; simp [δ]; ring
      _ = ((s : ℝ) ^ (K : ℝ)) ^ ε' := Real.rpow_mul hs_pos.le (K : ℝ) ε'
      _ = (n : ℝ) ^ ε' := by simp [n, Real.rpow_natCast]
  have hrpow_le : (n : ℝ) ^ ε' ≤ (n : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hε'_le
  exact ⟨n, hnN, hn1, hz_ne, hdvd_fact, hmax_lt.trans (lt_of_lt_of_le hlt_rpow_eps' hrpow_le)⟩

public section

/-- **Proposition 3.7**: for every positive integer `m ≥ 1`, `X ^ m - 1 ∈ 𝒫`. -/
theorem X_pow_sub_one_inFactorialSet {m : ℕ} (hm : 1 ≤ m) :
    InFactorialSet (X ^ m - 1) := by
  rw [inFactorialSet_iff_forall_exists]
  intro N
  obtain ⟨n, hnN, _, _, hdvd, _⟩ := X_pow_sub_one_witnesses hm (by norm_num : (0 : ℝ) < 1 / 2) N
  exact ⟨n, hnN, hdvd⟩

/-- For every positive integer `m ≥ 1`, the `m`-th cyclotomic polynomial
`Polynomial.cyclotomic m ℤ` belongs to `𝒫`. -/
theorem cyclotomic_inFactorialSet {m : ℕ} (hm : 1 ≤ m) :
    InFactorialSet (Polynomial.cyclotomic m ℤ) :=
  inFactorialSet_of_dvd (Polynomial.cyclotomic.dvd_X_pow_sub_one m ℤ)
    (X_pow_sub_one_inFactorialSet hm)

/-- For every `m ≥ 1` and `ε > 0`, there exist infinitely many `n ≥ 1` such that
`(X ^ m - 1).eval (n : ℤ) ≠ 0` and `Nat.maxPrimeFac ((X ^ m - 1).eval (n : ℤ)).natAbs < n ^ ε`. -/
theorem X_pow_sub_one_maxPrimeFac_lt_rpow {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ (X ^ m - 1 : ℤ[X]).eval (n : ℤ) ≠ 0 ∧
      (Nat.maxPrimeFac ((X ^ m - 1 : ℤ[X]).eval (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ ε} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, hnN, hn1, hne, _, hlt⟩ := X_pow_sub_one_witnesses hm hε (N + 1)
  exact ⟨n, ⟨hn1, hne, hlt⟩, by omega⟩

/-- For every `m ≥ 1` and `ε > 0`, there exist infinitely many `n ≥ 1` such that
`(Polynomial.cyclotomic m ℤ).eval (n : ℤ) ≠ 0` and
`Nat.maxPrimeFac ((Polynomial.cyclotomic m ℤ).eval (n : ℤ)).natAbs < n ^ ε`. -/
theorem cyclotomic_maxPrimeFac_lt_rpow {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ (Polynomial.cyclotomic m ℤ).eval (n : ℤ) ≠ 0 ∧
      (Nat.maxPrimeFac ((Polynomial.cyclotomic m ℤ).eval (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ ε} := by
  refine (X_pow_sub_one_maxPrimeFac_lt_rpow hm hε).mono fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq] at hn ⊢
  obtain ⟨hn1, hne, hlt⟩ := hn
  have hdvd_poly : Polynomial.cyclotomic m ℤ ∣ X ^ m - 1 :=
    Polynomial.cyclotomic.dvd_X_pow_sub_one m ℤ
  have hdvd_eval : (Polynomial.cyclotomic m ℤ).eval (n : ℤ) ∣ (X ^ m - 1 : ℤ[X]).eval (n : ℤ) :=
    Polynomial.eval_dvd hdvd_poly
  have hcyc_ne : (Polynomial.cyclotomic m ℤ).eval (n : ℤ) ≠ 0 := fun h0 ↦
    hne (zero_dvd_iff.mp (h0 ▸ hdvd_eval))
  have hmp_le : Nat.maxPrimeFac ((Polynomial.cyclotomic m ℤ).eval (n : ℤ)).natAbs ≤
      Nat.maxPrimeFac ((X ^ m - 1 : ℤ[X]).eval (n : ℤ)).natAbs :=
    maxPrimeFac_le_of_dvd (Int.natAbs_ne_zero.mpr hne) (Int.natAbs_dvd_natAbs.mpr hdvd_eval)
  have hmp_real : (Nat.maxPrimeFac ((Polynomial.cyclotomic m ℤ).eval (n : ℤ)).natAbs : ℝ) ≤
      (Nat.maxPrimeFac ((X ^ m - 1 : ℤ[X]).eval (n : ℤ)).natAbs : ℝ) := by
    exact_mod_cast hmp_le
  exact ⟨hn1, hcyc_ne, hmp_real.trans_lt hlt⟩

end

end Papers.arxiv_2503_07793
