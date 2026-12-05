module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudhir Pujahari, Punya Plaban Satpathy,
   "Erdős-Kac type theorem for the number of scattering geodesics on modular surface",
   arXiv:2506.07474, https://arxiv.org/abs/2506.07474. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Papers.arxiv_2506_07474.Defs

import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Arithmetic Characterization of the Support of $s_q$ and the Exceptional Set $E(x)$

This module establishes the arithmetic characterization of $s_q \neq 0$ (Proposition 2.1) and the
combinatorial inclusion for the totient discrepancy set $E(x)$ from Section 2 of Sudhir Pujahari
and Punya Plaban Satpathy, *"Erdős-Kac type theorem for the number of scattering geodesics on
modular surface"* (`arXiv:2506.07474`):

* the multiplicative subset $\mathcal{O} \subset \mathbb{N}$ of positive integers whose prime
  factors are all congruent to $1$ modulo $4$, and the characterization of $q$ with $s_q \neq 0$
  as $q \in \mathcal{O}$ or $q / 2 \in \mathcal{O}$ (`prop_sqdes`, `prop_sqdes_rat`);
* the indicator $a_q = \mathbf{1}_{s_q \neq 0}$ (`negOneSqIndicator`) and the support counting
  function $A(x) = |\{1 \le q \le x \mid s_q \neq 0\}|$ (`negOneSqSupportCount`);
* the exceptional set $E(x) = \{1 \le q \le x \mid |\omega(n_q) - \omega(\varphi(q))| > 1\}$
  (`totientDiscrepancySet`) and the bound $|E(x)| \le A(x)$.

## Main declarations

- `Papers.arxiv_2506_07474.primesOneModFourSet`,
  `Papers.arxiv_2506_07474.prop_sqdes`,
  `Papers.arxiv_2506_07474.prop_sqdes_rat`
- `Papers.arxiv_2506_07474.negOneSqIndicator`,
  `Papers.arxiv_2506_07474.negOneSqSupportCount`,
  `Papers.arxiv_2506_07474.negOneSqSupportCount_eq_sum`
- `Papers.arxiv_2506_07474.totientDiscrepancySet`,
  `Papers.arxiv_2506_07474.card_totientDiscrepancySet_le_negOneSqSupportCount`

## Source correspondence

Corresponds to `EKS_arxiv_.tex` (`arXiv:2506.07474`),
Section 2 (lines 340–439):
- Proposition 2.1 (`\label{sqdes}`, lines 348–351): `primesOneModFourSet`, `prop_sqdes`,
  `prop_sqdes_rat`.
- Indicator $a_q$ and counting function $A(x)$ (lines 353–378): `negOneSqIndicator`,
  `negOneSqSupportCount`, `negOneSqSupportCount_eq_sum`.
- Exceptional set $E(x)$ (`\eqref{exdef}`, lines 424–438): `totientDiscrepancySet`,
  `abs_cardDistinctFactors_sub_le_one_of_le_two`,
  `abs_cardDistinctFactors_sub_le_one_of_negOneSqCount_eq_zero`,
  `totientDiscrepancySet_subset_negOneSqSupport`,
  `card_totientDiscrepancySet_le_negOneSqSupportCount`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_07474

open scoped ArithmeticFunction

/-! ### Multiplicative Set $\mathcal{O}$ and Characterization of $s_q \neq 0$ -/

/-- The set $\mathcal{O}$ of positive natural numbers all of whose prime factors are congruent to
$1$ modulo $4$ (including $1 \in \mathcal{O}$). -/
def primesOneModFourSet : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∀ p ∈ n.primeFactors, p % 4 = 1}

/-- Definitional unfolding of `primesOneModFourSet`. -/
lemma primesOneModFourSet_def :
    primesOneModFourSet = {n : ℕ | 1 ≤ n ∧ ∀ p ∈ n.primeFactors, p % 4 = 1} := by
  rfl

/-- Membership characterization for `primesOneModFourSet`. -/
@[simp]
lemma mem_primesOneModFourSet_iff {n : ℕ} :
    n ∈ primesOneModFourSet ↔ 1 ≤ n ∧ ∀ p ∈ n.primeFactors, p % 4 = 1 := by
  rfl

/-- Convention $1 \in \mathcal{O}$. -/
lemma one_mem_primesOneModFourSet : 1 ∈ primesOneModFourSet := by
  simp

/-- Zero does not belong to $\mathcal{O}$. -/
lemma zero_notMem_primesOneModFourSet : 0 ∉ primesOneModFourSet := by
  simp

/-- Every integer in $\mathcal{O}$ is odd. -/
lemma two_not_dvd_of_mem_primesOneModFourSet {n : ℕ} (hn : n ∈ primesOneModFourSet) :
    ¬ (2 ∣ n) := by
  rcases mem_primesOneModFourSet_iff.mp hn with ⟨hn1, hpf⟩
  intro h2
  have hmem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, by omega⟩
  have hmod := hpf 2 hmem
  omega

/-- Multiplicative closure and divisor-heredity of $\mathcal{O}$. -/
lemma mul_mem_primesOneModFourSet_iff {m n : ℕ} :
    m * n ∈ primesOneModFourSet ↔ m ∈ primesOneModFourSet ∧ n ∈ primesOneModFourSet := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hmn1 : 1 ≤ m * n := Nat.mul_pos hm1 hn1
  simp only [mem_primesOneModFourSet_iff, hm1, hn1, hmn1, true_and,
    Nat.primeFactors_mul hm0 hn0, Finset.mem_union]
  exact ⟨fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩,
    fun ⟨hm, hn⟩ p hp ↦ hp.elim (hm p) (hn p)⟩

/-- For a prime $p$, $p \in \mathcal{O}$ iff $p \equiv 1 \pmod 4$. -/
lemma prime_mem_primesOneModFourSet_iff {p : ℕ} (hp : p.Prime) :
    p ∈ primesOneModFourSet ↔ p % 4 = 1 := by
  have hp1 : 1 ≤ p := hp.pos
  simp [hp1, hp.primeFactors]

private lemma negOneSqCount_ne_zero_iff_isSquare {q : ℕ} (hq : 1 ≤ q) :
    negOneSqCount q ≠ 0 ↔ IsSquare (-1 : ZMod q) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp only [negOneSqCount_one, ne_eq, one_ne_zero, not_false_eq_true, true_iff]
    exact ⟨0, Subsingleton.elim _ _⟩
  · have hq2' : 2 ≤ q := by omega
    have : NeZero q := ⟨by omega⟩
    rw [negOneSqCount_of_two_le hq2', Finset.card_ne_zero]
    constructor
    · rintro ⟨p, hp⟩
      rcases mem_negOneSqResidues_iff.mp hp with ⟨_, _, hdvd⟩
      refine ⟨(p : ZMod q), ?_⟩
      have h0 : ((p ^ 2 + 1 : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      push_cast at h0
      linear_combination -h0
    · rintro ⟨x, hx⟩
      refine ⟨x.val, mem_negOneSqResidues_iff.mpr ?_⟩
      have hcast : ((x.val ^ 2 + 1 : ℕ) : ZMod q) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val, sq, ← hx]
        ring
      have hdvd : q ∣ x.val ^ 2 + 1 := (ZMod.natCast_eq_zero_iff _ _).mp hcast
      have hx0 : x.val ≠ 0 := by
        intro h0
        rw [h0] at hdvd
        have hle : q ≤ 1 := Nat.le_of_dvd one_pos (by simpa using hdvd)
        omega
      exact ⟨Nat.pos_of_ne_zero hx0, ZMod.val_lt x, hdvd⟩

private lemma isSquare_neg_one_iff_of_ringEquiv {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) : IsSquare (-1 : R) ↔ IsSquare (-1 : S) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e x, by rw [← map_mul, ← hx, map_neg, map_one]⟩
  · rintro ⟨y, hy⟩
    exact ⟨e.symm y, by rw [← map_mul, ← hy, map_neg, map_one]⟩

private lemma isSquare_neg_one_zmod_mul {m n : ℕ} (hcop : Nat.Coprime m n) :
    IsSquare (-1 : ZMod (m * n)) ↔ IsSquare (-1 : ZMod m) ∧ IsSquare (-1 : ZMod n) := by
  rw [isSquare_neg_one_iff_of_ringEquiv (ZMod.chineseRemainder hcop)]
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    injection h with ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨(a, b), Prod.ext ha hb⟩

private lemma isSquare_neg_one_of_dvd {d n : ℕ} (hdvd : d ∣ n) (h : IsSquare (-1 : ZMod n)) :
    IsSquare (-1 : ZMod d) := by
  rcases h with ⟨x, hx⟩
  refine ⟨ZMod.castHom hdvd (ZMod d) x, ?_⟩
  rw [← map_mul, ← hx, map_neg, map_one]

private lemma not_isSquare_neg_one_zmod_four : ¬ IsSquare (-1 : ZMod 4) := by
  rintro ⟨x, hx⟩
  fin_cases x <;> revert hx <;> decide

private lemma isSquare_neg_one_prime_pow {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∀ k : ℕ, IsSquare (-1 : ZMod (p ^ k))
  | 0 => by
    rw [pow_zero]
    exact ⟨0, Subsingleton.elim _ _⟩
  | 1 => by
    have : Fact p.Prime := ⟨hp⟩
    rw [pow_one, ZMod.exists_sq_eq_neg_one_iff]
    omega
  | k + 2 => by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x₀, hx₀⟩ := isSquare_neg_one_prime_pow hp hp4 (k + 1)
    have hpk_pos : 0 < p ^ (k + 1) := pow_pos hp.pos _
    have : NeZero (p ^ (k + 1)) := ⟨by omega⟩
    let x : ℤ := x₀.val
    have hx_dvd : ((p ^ (k + 1) : ℕ) : ℤ) ∣ x ^ 2 + 1 := by
      have hcast : ((x₀.val ^ 2 + 1 : ℕ) : ZMod (p ^ (k + 1))) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val, sq, ← hx₀]
        ring
      have hdvd_nat : p ^ (k + 1) ∣ x₀.val ^ 2 + 1 :=
        (ZMod.natCast_eq_zero_iff _ _).mp hcast
      dsimp [x]
      exact_mod_cast hdvd_nat
    rcases hx_dvd with ⟨m, hm⟩
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
      have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
      have h2le : 2 ≤ p := hp.two_le
      omega
    have hx_ne : (x : ZMod p) ≠ 0 := by
      intro hx0
      have hxp : (p : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx0
      have hp_dvd_pk : (p : ℤ) ∣ ((p ^ (k + 1) : ℕ) : ℤ) := by
        push_cast
        exact dvd_pow_self _ (Nat.succ_ne_zero k)
      have hp_dvd_sum : (p : ℤ) ∣ x ^ 2 + 1 :=
        dvd_trans hp_dvd_pk ⟨m, hm⟩
      have hp_dvd_sq : (p : ℤ) ∣ x ^ 2 := by
        rw [sq]
        exact dvd_mul_of_dvd_left hxp x
      have hp_dvd_one : (p : ℤ) ∣ 1 := (Int.dvd_add_right hp_dvd_sq).mp hp_dvd_sum
      have hp_le_one : p ≤ 1 := by exact_mod_cast Int.le_of_dvd one_pos hp_dvd_one
      exact absurd hp_le_one (by have := hp.two_le; omega)
    let u : ZMod p := -(m : ZMod p) * (2 * (x : ZMod p))⁻¹
    let t : ℤ := u.val
    have ht_mod : (m + 2 * x * t : ZMod p) = 0 := by
      have h2x_ne : (2 * (x : ZMod p)) ≠ 0 := mul_ne_zero h2_ne hx_ne
      push_cast [t]
      rw [ZMod.natCast_zmod_val]
      dsimp [u]
      calc (m : ZMod p) + 2 * (x : ZMod p) * (-(m : ZMod p) * (2 * (x : ZMod p))⁻¹)
          = (m : ZMod p) -
              (m : ZMod p) * ((2 * (x : ZMod p)) * (2 * (x : ZMod p))⁻¹) := by ring
        _ = 0 := by rw [mul_inv_cancel₀ h2x_ne, mul_one, sub_self]
    have hp_dvd_lin : (p : ℤ) ∣ m + 2 * x * t :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa using ht_mod)
    rcases hp_dvd_lin with ⟨r, hr⟩
    let x' : ℤ := x + t * (p : ℤ) ^ (k + 1)
    have hx'_dvd : (p : ℤ) ^ (k + 2) ∣ x' ^ 2 + 1 := by
      refine ⟨r + t ^ 2 * (p : ℤ) ^ k, ?_⟩
      have hm' : x ^ 2 + 1 = (p : ℤ) ^ (k + 1) * m := by push_cast at hm; exact hm
      dsimp [x']
      calc (x + t * (p : ℤ) ^ (k + 1)) ^ 2 + 1
          = (x ^ 2 + 1) + 2 * x * t * (p : ℤ) ^ (k + 1) +
              t ^ 2 * (p : ℤ) ^ (2 * k + 2) := by ring
        _ = (p : ℤ) ^ (k + 1) * (m + 2 * x * t) + t ^ 2 * (p : ℤ) ^ (2 * k + 2) := by
          rw [hm']; ring
        _ = (p : ℤ) ^ (k + 1) * ((p : ℤ) * r) +
            t ^ 2 * ((p : ℤ) ^ (k + 2) * (p : ℤ) ^ k) := by
          rw [hr]; congr 2; ring
        _ = (p : ℤ) ^ (k + 2) * (r + t ^ 2 * (p : ℤ) ^ k) := by ring
    refine ⟨(x' : ZMod (p ^ (k + 2))), ?_⟩
    have h0 : ((x' ^ 2 + 1 : ℤ) : ZMod (p ^ (k + 2))) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hx'_dvd)
    push_cast at h0
    linear_combination -h0

private lemma isSquare_neg_one_of_mem_primesOneModFourSet :
    ∀ n : ℕ, n ∈ primesOneModFourSet → IsSquare (-1 : ZMod n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases mem_primesOneModFourSet_iff.mp hn with ⟨hn1, hpf⟩
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · exact ⟨0, Subsingleton.elim _ _⟩
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, by omega⟩
      have hp4 : p % 4 = 1 := hpf p hp_mem
      let k := n.factorization p
      have hk_pos : 0 < k := hp.factorization_pos_of_dvd (by omega) hp_dvd
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      let m := n / p ^ k
      have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hn0 : n ≠ 0 := by omega
      have hcop : Nat.Coprime (p ^ k) m :=
        (Nat.coprime_ordCompl hp hn0).pow_left k
      have hpk_gt_one : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      have hm_lt : m < n := Nat.div_lt_self (by omega) hpk_gt_one
      have hm_mem : m ∈ primesOneModFourSet := by
        have hmn : p ^ k * m ∈ primesOneModFourSet :=
          hmul.symm ▸ mem_primesOneModFourSet_iff.mpr ⟨hn1, hpf⟩
        exact (mul_mem_primesOneModFourSet_iff.mp hmn).2
      rw [← hmul, isSquare_neg_one_zmod_mul hcop]
      exact ⟨isSquare_neg_one_prime_pow hp hp4 k, ih m hm_lt hm_mem⟩

/-- Characterization of $s_q \neq 0$: $s_q \neq 0$ if and only if $q \in \mathcal{O}$ or
$q$ is even with $q / 2 \in \mathcal{O}$. -/
theorem prop_sqdes (q : ℕ) :
    negOneSqCount q ≠ 0 ↔
      q ∈ primesOneModFourSet ∨ (2 ∣ q ∧ q / 2 ∈ primesOneModFourSet) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
  rw [negOneSqCount_ne_zero_iff_isSquare hq1]
  constructor
  · intro hsq
    have h4 : ¬ (4 ∣ q) := fun hdvd4 ↦
      not_isSquare_neg_one_zmod_four (isSquare_neg_one_of_dvd hdvd4 hsq)
    have hodd_prime : ∀ p ∈ q.primeFactors, p ≠ 2 → p % 4 = 1 := by
      intro p hp hp2
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ q := Nat.dvd_of_mem_primeFactors hp
      have : Fact p.Prime := ⟨hprime⟩
      have hsq_p : IsSquare (-1 : ZMod p) := isSquare_neg_one_of_dvd hdvd hsq
      have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq_p
      have hodd : p % 2 = 1 := hprime.eq_two_or_odd.resolve_left hp2
      omega
    by_cases h2 : 2 ∣ q
    · right
      refine ⟨h2, ?_⟩
      rcases h2 with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left m two_pos]
      have hm1 : 1 ≤ m := by omega
      refine mem_primesOneModFourSet_iff.mpr ⟨hm1, fun p hp ↦ ?_⟩
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_m : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := by
        rintro rfl
        rcases hp_dvd_m with ⟨k, rfl⟩
        exact h4 ⟨k, by ring⟩
      have hp_mem_q : p ∈ (2 * m).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_mul_of_dvd_right hp_dvd_m 2, by omega⟩
      exact hodd_prime p hp_mem_q hp2
    · left
      refine mem_primesOneModFourSet_iff.mpr ⟨hq1, fun p hp ↦ ?_⟩
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact h2 (Nat.dvd_of_mem_primeFactors hp)
      exact hodd_prime p hp hp2
  · rintro (hqO | ⟨h2, hq2O⟩)
    · exact isSquare_neg_one_of_mem_primesOneModFourSet q hqO
    · rcases h2 with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left m two_pos] at hq2O
      have hodd : ¬ (2 ∣ m) := two_not_dvd_of_mem_primesOneModFourSet hq2O
      have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hodd
      rw [isSquare_neg_one_zmod_mul hcop]
      exact ⟨⟨1, by decide⟩, isSquare_neg_one_of_mem_primesOneModFourSet m hq2O⟩

/-- Rational-division formulation of `prop_sqdes`: $s_q \neq 0$ if and only if $q \in \mathcal{O}$
or $q / 2 \in \mathcal{O}$ in $\mathbb{Q}$. -/
theorem prop_sqdes_rat (q : ℕ) :
    negOneSqCount q ≠ 0 ↔
      q ∈ primesOneModFourSet ∨ ((q : ℚ) / 2) ∈ (Nat.cast '' primesOneModFourSet) := by
  rw [prop_sqdes]
  refine or_congr_right ?_
  constructor
  · rintro ⟨⟨m, rfl⟩, hm⟩
    rw [Nat.mul_div_cancel_left m two_pos] at hm
    refine ⟨m, hm, ?_⟩
    push_cast
    ring
  · rintro ⟨m, hm, hrat⟩
    have hq_eq : (q : ℚ) = ((2 * m : ℕ) : ℚ) := by
      push_cast
      linarith
    have hq : q = 2 * m := Nat.cast_injective hq_eq
    subst hq
    exact ⟨⟨m, rfl⟩, by simpa using hm⟩

/-- Concrete value $s_3 = 0$. -/
lemma negOneSqCount_three : negOneSqCount 3 = 0 := by decide

/-- Concrete value $s_4 = 0$. -/
lemma negOneSqCount_four : negOneSqCount 4 = 0 := by decide

/-- Concrete value $s_5 = 2$. -/
lemma negOneSqCount_five : negOneSqCount 5 = 2 := by decide

/-- Concrete value $s_{10} = 2$. -/
lemma negOneSqCount_ten : negOneSqCount 10 = 2 := by decide

/-! ### Indicator $a_q$, Support Counting Function $A(x)$, and Exceptional Set $E(x)$ -/

/-- The indicator $a_q = 1$ if $s_q \neq 0$ and $a_q = 0$ otherwise. -/
def negOneSqIndicator (q : ℕ) : ℝ :=
  if negOneSqCount q ≠ 0 then 1 else 0

/-- Definitional unfolding of `negOneSqIndicator`. -/
lemma negOneSqIndicator_def (q : ℕ) :
    negOneSqIndicator q = if negOneSqCount q ≠ 0 then 1 else 0 := by
  rfl

/-- Normalization $a_0 = 0$. -/
@[simp]
lemma negOneSqIndicator_zero : negOneSqIndicator 0 = 0 := by
  simp [negOneSqIndicator_def]

/-- Normalization $a_1 = 1$. -/
@[simp]
lemma negOneSqIndicator_one : negOneSqIndicator 1 = 1 := by
  simp [negOneSqIndicator_def]

/-- Non-negativity $0 \le a_q$. -/
lemma negOneSqIndicator_nonneg (q : ℕ) : 0 ≤ negOneSqIndicator q := by
  rw [negOneSqIndicator_def]
  split_ifs <;> norm_num

/-- Upper bound $a_q \le 1$. -/
lemma negOneSqIndicator_le_one (q : ℕ) : negOneSqIndicator q ≤ 1 := by
  rw [negOneSqIndicator_def]
  split_ifs <;> norm_num

/-- The counting function $A(x) = |\{1 \le q \le x \mid s_q \neq 0\}|$. -/
noncomputable def negOneSqSupportCount (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun q ↦ negOneSqCount q ≠ 0)).card

/-- Definitional unfolding of `negOneSqSupportCount`. -/
lemma negOneSqSupportCount_def (x : ℝ) :
    negOneSqSupportCount x =
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun q ↦ negOneSqCount q ≠ 0)).card := by
  rfl

/-- Monotonicity of $A(x)$ in $x \in \mathbb{R}$. -/
lemma negOneSqSupportCount_mono : Monotone negOneSqSupportCount := by
  intro x y hxy
  rw [negOneSqSupportCount_def, negOneSqSupportCount_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)))

/-- Trivial upper bound $A(x) \le \lfloor x \rfloor_+$. -/
lemma negOneSqSupportCount_le_floor (x : ℝ) : negOneSqSupportCount x ≤ ⌊x⌋₊ := by
  rw [negOneSqSupportCount_def]
  calc
    ((Finset.Icc 1 ⌊x⌋₊).filter (fun q ↦ negOneSqCount q ≠ 0)).card
        ≤ (Finset.Icc 1 ⌊x⌋₊).card := Finset.card_filter_le _ _
    _ = ⌊x⌋₊ := by rw [Nat.card_Icc]; omega

/-- Trivial real upper bound $A(x) \le x$ for $x \ge 0$. -/
lemma negOneSqSupportCount_cast_le {x : ℝ} (hx : 0 ≤ x) :
    (negOneSqSupportCount x : ℝ) ≤ x :=
  le_trans (by exact_mod_cast negOneSqSupportCount_le_floor x) (Nat.floor_le hx)

/-- Summation identity $A(x) = \sum_{1 \le q \le x} a_q$. -/
theorem negOneSqSupportCount_eq_sum (x : ℝ) :
    (negOneSqSupportCount x : ℝ) = ∑ q ∈ Finset.Icc 1 ⌊x⌋₊, negOneSqIndicator q := by
  rw [negOneSqSupportCount_def, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [negOneSqIndicator_def]

/-- The exceptional set $E(x) = \{1 \le q \le x \mid |\omega(n_q) - \omega(\varphi(q))| > 1\}$. -/
noncomputable def totientDiscrepancySet (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun q ↦
    (1 : ℝ) < |(ArithmeticFunction.cardDistinctFactors (scatteringGeodesicCount q) : ℝ) -
      (ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ)|)

/-- Definitional unfolding of `totientDiscrepancySet`. -/
lemma totientDiscrepancySet_def (x : ℝ) :
    totientDiscrepancySet x =
      (Finset.Icc 1 ⌊x⌋₊).filter (fun q ↦
        (1 : ℝ) < |(ArithmeticFunction.cardDistinctFactors (scatteringGeodesicCount q) : ℝ) -
          (ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ)|) := by
  rfl

/-- Membership characterization for `totientDiscrepancySet`. -/
@[simp]
lemma mem_totientDiscrepancySet_iff {x : ℝ} {q : ℕ} :
    q ∈ totientDiscrepancySet x ↔
      1 ≤ q ∧ q ≤ ⌊x⌋₊ ∧
        (1 : ℝ) < |(ArithmeticFunction.cardDistinctFactors (scatteringGeodesicCount q) : ℝ) -
          (ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ)| := by
  simp [totientDiscrepancySet_def, and_assoc]

private lemma abs_cardDistinctFactors_sub_two_mul_le_one {m : ℕ} (hm : m ≠ 0) :
    |(ArithmeticFunction.cardDistinctFactors m : ℝ) -
      (ArithmeticFunction.cardDistinctFactors (2 * m) : ℝ)| ≤ 1 := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    Nat.primeFactors_mul two_ne_zero hm, Nat.Prime.primeFactors Nat.prime_two,
    Finset.singleton_union]
  have h1 : m.primeFactors.card ≤ (insert 2 m.primeFactors).card :=
    Finset.card_le_card (Finset.subset_insert 2 m.primeFactors)
  have h2 : (insert 2 m.primeFactors).card ≤ m.primeFactors.card + 1 :=
    Finset.card_insert_le 2 m.primeFactors
  have h1r : (m.primeFactors.card : ℝ) ≤ ((insert 2 m.primeFactors).card : ℝ) := by
    exact_mod_cast h1
  have h2r : ((insert 2 m.primeFactors).card : ℝ) ≤ (m.primeFactors.card : ℝ) + 1 := by
    exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- For $q \in \{1, 2\}$, $|\omega(n_q) - \omega(\varphi(q))| \le 1$. -/
theorem abs_cardDistinctFactors_sub_le_one_of_le_two {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    |(ArithmeticFunction.cardDistinctFactors (scatteringGeodesicCount q) : ℝ) -
      (ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ)| ≤ 1 := by
  interval_cases q
  · have hn : scatteringGeodesicCount 1 = 1 := by decide
    simp [hn]
  · have hn : scatteringGeodesicCount 2 = 1 := by decide
    have ht : Nat.totient 2 = 1 := by decide
    simp [hn, ht]

/-- Whenever $q \ge 1$ satisfies $s_q = 0$, $n_q = \varphi(q) / 2$ and
$|\omega(n_q) - \omega(\varphi(q))| \le 1$. -/
theorem abs_cardDistinctFactors_sub_le_one_of_negOneSqCount_eq_zero {q : ℕ} (hq : 1 ≤ q)
    (hs : negOneSqCount q = 0) :
    |(ArithmeticFunction.cardDistinctFactors (scatteringGeodesicCount q) : ℝ) -
      (ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ)| ≤ 1 := by
  have hmul : 2 * scatteringGeodesicCount q = Nat.totient q := by
    have h := two_mul_scatteringGeodesicCount hq
    omega
  have htot_pos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have hn_ne : scatteringGeodesicCount q ≠ 0 := by omega
  rw [← hmul]
  exact abs_cardDistinctFactors_sub_two_mul_le_one hn_ne

/-- Inclusion $E(x) \subseteq \{1 \le q \le x \mid s_q \neq 0\}$. -/
theorem totientDiscrepancySet_subset_negOneSqSupport (x : ℝ) :
    totientDiscrepancySet x ⊆ (Finset.Icc 1 ⌊x⌋₊).filter (fun q ↦ negOneSqCount q ≠ 0) := by
  intro q hq
  rcases mem_totientDiscrepancySet_iff.mp hq with ⟨hq1, hqx, hgt⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqx⟩, ?_⟩
  intro hs0
  have hle := abs_cardDistinctFactors_sub_le_one_of_negOneSqCount_eq_zero hq1 hs0
  linarith

/-- Cardinality bound $|E(x)| \le A(x)$. -/
theorem card_totientDiscrepancySet_le_negOneSqSupportCount (x : ℝ) :
    (totientDiscrepancySet x).card ≤ negOneSqSupportCount x := by
  rw [negOneSqSupportCount_def]
  exact Finset.card_le_card (totientDiscrepancySet_subset_negOneSqSupport x)

end Papers.arxiv_2506_07474
