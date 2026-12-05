module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Mandal, "Exploring the Relationships
   Between the Divisors of Friends of $10$", arXiv:2504.08295 (v1),
   https://arxiv.org/abs/2504.08295, DOI: https://doi.org/10.5281/zenodo.15206287. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.FriendlyNumbers.Basic
public import Mathlib.Data.Nat.ModEq
public import TauCeti.Data.Nat.ExactDivisor

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Foundations for Friends of $10$

Foundational definitions, elementary abundancy index properties, structural decomposition of
friends of $10$, and the prime-power divisor criterion used in Sagar Mandal,
*Exploring the Relationships Between the Divisors of Friends of $10$* (`arXiv:2504.08295v1`).

## Main declarations

- `Papers.arxiv_2504_08295.IsFriendOfTen`: predicate stating that a natural number $F$ is a
  friend of $10$ (`Nat.AreFriends F 10`, i.e. $0 < F$, $F \ne 10$, and $I(F) = 9 / 5$), with
  unfolding characterizations `isFriendOfTen_def`, `isFriendOfTen_iff`, and
  `isFriendOfTen_iff_five_mul_sigma_one_eq`.
- Elementary abundancy properties (Section 2, Lemma 2.1):
  `abundancyIndex_mul_of_coprime`, `abundancyIndex_lt_mul_of_one_lt`,
  `abundancyIndex_prod_prime_pow_eq_geom_sum`, `abundancyIndex_prod_prime_pow_eq_sub_div`,
  `abundancyIndex_prod_prime_pow_le_of_le`, and `abundancyIndex_prod_prime_pow_lt`.
- Structural decomposition of friends of $10$:
  `IsFriendOfTen.five_dvd`, `IsFriendOfTen.odd`, `IsFriendOfTen.isSquare`,
  `IsFriendOfTen.three_le_card_primeFactors`,
  `IsFriendOfTen.sigma_one_five_pow_mul_sigma_one_sq_eq`,
  `IsFriendOfTen.prod_sigma_one_eq`, and `IsFriendOfTen.isExactDivisor_nine_sigma_one`.
- Prime divisibility criterion for $\sigma_1(q^{2a})$:
  `dvd_sigma_one_prime_pow_even_iff_pow_modEq` and `dvd_sigma_one_prime_pow_even_iff`.

## Source correspondence

- `main.tex`, Section 1 (Introduction, lines 70–82 &
  Eq. (1)): `IsFriendOfTen`, `isFriendOfTen_iff_five_mul_sigma_one_eq`,
  `IsFriendOfTen.sigma_one_five_pow_mul_sigma_one_sq_eq`, `IsFriendOfTen.five_dvd`,
  `IsFriendOfTen.odd`, `IsFriendOfTen.isSquare`, `IsFriendOfTen.three_le_card_primeFactors`.
- `main.tex`, Section 2, Lemma 2.1 (lines 139–152):
  `abundancyIndex_mul_of_coprime`, `abundancyIndex_lt_mul_of_one_lt`,
  `abundancyIndex_prod_prime_pow_eq_geom_sum`, `abundancyIndex_prod_prime_pow_eq_sub_div`,
  `abundancyIndex_prod_prime_pow_le_of_le`, `abundancyIndex_prod_prime_pow_lt`.
- `main.tex`, Section 2, Theorem 2.2 (citing Chatterjee–Mandal–Mandal, Theorem 1.3;
  lines 156–158): `dvd_sigma_one_prime_pow_even_iff_pow_modEq`, `dvd_sigma_one_prime_pow_even_iff`.
- `main.tex`, Section 2, Remark 2.4 (lines 200–206):
  `IsFriendOfTen.prod_sigma_one_eq`, `IsFriendOfTen.isExactDivisor_nine_sigma_one`,
  `IsFriendOfTen.not_twentySeven_dvd_sigma_one`.
-/

@[expose] public section

namespace Papers.arxiv_2504_08295

open Finset
open scoped ArithmeticFunction.sigma

section FriendOfTenDefinition

section
open PaperLib

/-- A natural number $F$ is a *friend of $10$* if $F$ and $10$ form a friendly pair
(`Nat.AreFriends F 10`), equivalently $0 < F$, $F \ne 10$, and $I(F) = 9 / 5$. -/
def IsFriendOfTen (F : ℕ) : Prop :=
  Nat.AreFriends F 10

/-- Definitional unfolding of `IsFriendOfTen`. -/
theorem isFriendOfTen_def (F : ℕ) :
    IsFriendOfTen F ↔ Nat.AreFriends F 10 :=
  Iff.rfl

/-- Unfolding characterization of `IsFriendOfTen`. -/
@[simp, grind =]
theorem isFriendOfTen_iff {F : ℕ} :
    IsFriendOfTen F ↔ Nat.AreFriends F 10 :=
  Iff.rfl

end

/-- Every friend of $10$ is positive. -/
theorem IsFriendOfTen.pos {F : ℕ} (hF : IsFriendOfTen F) : 0 < F :=
  hF.pos_left

/-- Every friend of $10$ is nonzero. -/
theorem IsFriendOfTen.ne_zero {F : ℕ} (hF : IsFriendOfTen F) : F ≠ 0 :=
  hF.pos_left.ne'

/-- A friend of $10$ is distinct from $10$. -/
theorem IsFriendOfTen.ne_ten {F : ℕ} (hF : IsFriendOfTen F) : F ≠ 10 :=
  hF.ne

-- The abundancy index of $10$ is $9 / 5$.
private lemma abundancyIndex_ten : (10 : ℕ).abundancyIndex = 9 / 5 := by
  decide +kernel

/-- Every friend $F$ of $10$ has abundancy index $I(F) = 9 / 5$. -/
theorem IsFriendOfTen.abundancyIndex_eq {F : ℕ} (hF : IsFriendOfTen F) :
    F.abundancyIndex = 9 / 5 :=
  (PaperLib.Nat.AreFriends.abundancyIndex_eq hF).trans abundancyIndex_ten

/-- Cross-multiplied characterization of friends of $10$:
`IsFriendOfTen F` holds if and only if $0 < F$, $F \ne 10$, and $5 \sigma_1(F) = 9 F$. -/
theorem isFriendOfTen_iff_five_mul_sigma_one_eq {F : ℕ} :
    IsFriendOfTen F ↔ 0 < F ∧ F ≠ 10 ∧ 5 * σ 1 F = 9 * F := by
  rw [isFriendOfTen_iff, PaperLib.Nat.areFriends_iff]
  refine ⟨fun ⟨hF0, _, hne, hab⟩ ↦ ⟨hF0, hne, ?_⟩,
    fun ⟨hF0, hne, hmul⟩ ↦ ⟨hF0, by decide, hne, ?_⟩⟩
  · have hq : (σ 1 F : ℚ) / (F : ℚ) = 9 / 5 := by
      rw [← Nat.abundancyIndex_eq_sigma_one_div F, hab, abundancyIndex_ten]
    have hF_ne : (F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hF0.ne'
    have hq' : (σ 1 F : ℚ) * 5 = 9 * (F : ℚ) := (div_eq_div_iff hF_ne (by norm_num)).mp hq
    exact_mod_cast show (5 : ℚ) * (σ 1 F : ℚ) = 9 * (F : ℚ) by linarith
  · rw [Nat.abundancyIndex_eq_sigma_one_div F, abundancyIndex_ten]
    have hF_ne : (F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hF0.ne'
    rw [div_eq_div_iff hF_ne (by norm_num)]
    have hq : (5 : ℚ) * (σ 1 F : ℚ) = 9 * (F : ℚ) := by exact_mod_cast hmul
    linarith

/-- If $F$ is a friend of $10$, then $5 \sigma_1(F) = 9 F$. -/
theorem IsFriendOfTen.five_mul_sigma_one_eq {F : ℕ} (hF : IsFriendOfTen F) :
    5 * σ 1 F = 9 * F :=
  (isFriendOfTen_iff_five_mul_sigma_one_eq.mp hF).2.2

end FriendOfTenDefinition

section ElementaryAbundancyLemma

/-- Part (a) of the preliminary lemma: $I(F G) = I(F) I(G)$ for coprime $F, G \in \mathbb{N}$. -/
theorem abundancyIndex_mul_of_coprime {F G : ℕ} (h : F.Coprime G) :
    (F * G).abundancyIndex = F.abundancyIndex * G.abundancyIndex :=
  h.abundancyIndex_mul

/-- Part (b) of the preliminary lemma: if $\alpha > 1$ and $F > 0$, then $I(\alpha F) > I(F)$. -/
theorem abundancyIndex_lt_mul_of_one_lt {α F : ℕ} (hα : 1 < α) (hF : 0 < F) :
    F.abundancyIndex < (α * F).abundancyIndex := by
  rw [mul_comm]
  exact Nat.abundancyIndex_lt_mul_right hF.ne' hα

/-- Part (c)(i) of the preliminary lemma:
$I(\prod_{i=0}^{n-1} p_i^{\alpha_i}) = \prod_{i=0}^{n-1} \sum_{j=0}^{\alpha_i} p_i^{-j}$
for pairwise distinct primes $p_i$. -/
theorem abundancyIndex_prod_prime_pow_eq_geom_sum {n : ℕ} {p α : Fin n → ℕ}
    (hp : ∀ i, (p i).Prime) (hpinj : Function.Injective p) :
    (∏ i : Fin n, p i ^ α i).abundancyIndex =
      ∏ i : Fin n, ∑ j ∈ Finset.range (α i + 1), ((p i : ℚ) ^ j)⁻¹ :=
  PaperLib.Nat.abundancyIndex_prod_prime_pow_eq_geom_sum hp hpinj

/-- Part (c)(ii) of the preliminary lemma:
$I(\prod_{i=0}^{n-1} p_i^{\alpha_i}) =
\prod_{i=0}^{n-1} \frac{p_i^{\alpha_i + 1} - 1}{p_i^{\alpha_i}(p_i - 1)}$
for pairwise distinct primes $p_i$. -/
theorem abundancyIndex_prod_prime_pow_eq_sub_div {n : ℕ} {p α : Fin n → ℕ}
    (hp : ∀ i, (p i).Prime) (hpinj : Function.Injective p) :
    (∏ i : Fin n, p i ^ α i).abundancyIndex =
      ∏ i : Fin n, ((p i : ℚ) ^ (α i + 1) - 1) / ((p i : ℚ) ^ α i * ((p i : ℚ) - 1)) :=
  PaperLib.Nat.abundancyIndex_prod_prime_pow_eq_sub_div hp hpinj

/-- Part (d) of the preliminary lemma: if $p_i \le q_i$ are pairwise distinct primes, then
$I(\prod_{i=0}^{n-1} q_i^{l_i}) \le I(\prod_{i=0}^{n-1} p_i^{l_i})$. -/
theorem abundancyIndex_prod_prime_pow_le_of_le {n : ℕ} {p q l : Fin n → ℕ}
    (hp : ∀ i, (p i).Prime) (hpinj : Function.Injective p)
    (hq : ∀ i, (q i).Prime) (hqinj : Function.Injective q)
    (hpq : ∀ i, p i ≤ q i) :
    (∏ i : Fin n, q i ^ l i).abundancyIndex ≤ (∏ i : Fin n, p i ^ l i).abundancyIndex :=
  PaperLib.Nat.abundancyIndex_prod_prime_pow_le_of_le hp hpinj hq hqinj hpq

/-- Part (e) of the preliminary lemma: for $n \ge 1$ and pairwise distinct primes $p_i$,
$I(\prod_{i=0}^{n-1} p_i^{\alpha_i}) < \prod_{i=0}^{n-1} \frac{p_i}{p_i - 1}$. -/
theorem abundancyIndex_prod_prime_pow_lt {n : ℕ} (hn : 0 < n) {p α : Fin n → ℕ}
    (hp : ∀ i, (p i).Prime) (hpinj : Function.Injective p) :
    (∏ i : Fin n, p i ^ α i).abundancyIndex <
      ∏ i : Fin n, (p i : ℚ) / ((p i : ℚ) - 1) :=
  PaperLib.Nat.abundancyIndex_prod_prime_pow_lt hn hp hpinj

end ElementaryAbundancyLemma

section StructuralProperties

private lemma odd_prod_of_forall_odd {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ x ∈ s, Odd (f x)) :
    Odd (∏ x ∈ s, f x) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma sigma_one_odd_iff_isSquare {n : ℕ} (hn : n ≠ 0) (ho : Odd n) :
    Odd (σ 1 n) ↔ IsSquare n := by
  have hprod := Nat.sigma_one_eq_prod_primeFactors hn
  constructor
  · intro hodd
    rw [isSquare_iff_exists_sq]
    refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
    have hn_fac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    conv_lhs => rw [← hn_fac]
    rw [sq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_odd : Odd p := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hfac_odd : Odd (σ 1 (p ^ n.factorization p)) := by
      rw [hprod] at hodd
      rw [Nat.odd_iff]
      by_contra hne
      have hev : 2 ∣ σ 1 (p ^ n.factorization p) := by omega
      have h2prod : 2 ∣ ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) :=
        dvd_trans hev (Finset.dvd_prod_of_mem _ hp)
      obtain ⟨u, hu⟩ := h2prod
      obtain ⟨v, hv⟩ := hodd
      omega
    have heven : Even (n.factorization p) := by
      by_contra hnot
      rw [Nat.not_even_iff_odd] at hnot
      obtain ⟨k, hk⟩ := hnot
      rw [hk, show 2 * k + 1 = (2 * k) + 1 from rfl,
        ArithmeticFunction.sigma_prime_pow_succ hp_pr, pow_one] at hfac_odd
      have hsub := Nat.odd_sigma_one_prime_pow_of_even hp_pr hp_odd (even_two_mul k)
      rcases hp_odd with ⟨u, hu⟩
      rcases hsub with ⟨v, hv⟩
      obtain ⟨w, hw⟩ := hfac_odd
      rw [hv, hu] at hw
      ring_nf at hw
      omega
    obtain ⟨m, hm⟩ := heven
    rw [hm, show m + m = 2 * m from by ring, Nat.mul_div_cancel_left _ (by decide), pow_mul, sq]
    exact mul_pow p p m
  · rintro ⟨r, rfl⟩
    rw [hprod]
    have hsq_odd : Odd r := by
      by_contra hev
      rw [Nat.not_odd_iff_even] at hev
      obtain ⟨k, hk⟩ := hev
      rcases ho with ⟨m, hm⟩
      have hlin : 2 * m + 1 = (k + k) * (k + k) := hm.symm.trans (by rw [hk])
      ring_nf at hlin
      omega
    refine odd_prod_of_forall_odd fun p hp ↦ ?_
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_odd : Odd p := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hev : Even ((r * r).factorization p) := by
      rw [← sq, Nat.factorization_pow]; exact even_two_mul _
    exact Nat.odd_sigma_one_prime_pow_of_even hp_pr hp_odd hev

/-- Every friend of $10$ is divisible by $5$. -/
theorem IsFriendOfTen.five_dvd {F : ℕ} (hF : IsFriendOfTen F) : 5 ∣ F := by
  have hmul := hF.five_mul_sigma_one_eq
  have hdvd : 5 ∣ 9 * F := ⟨σ 1 F, hmul.symm⟩
  exact (show Nat.Coprime 5 9 by decide).dvd_of_dvd_mul_left hdvd

/-- Every friend of $10$ is odd (Ward 2008). -/
theorem IsFriendOfTen.odd {F : ℕ} (hF : IsFriendOfTen F) : Odd F := by
  by_contra hnot
  rw [Nat.not_odd_iff_even] at hnot
  have hF0 : F ≠ 0 := hF.ne_zero
  have hab : F.abundancyIndex = 9 / 5 := hF.abundancyIndex_eq
  by_cases h3 : 3 ∣ F
  · have h6 : 6 ∣ F :=
      (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp hnot) h3
    have hle : (6 : ℕ).abundancyIndex ≤ F.abundancyIndex := Nat.abundancyIndex_le_of_dvd hF0 h6
    rw [hab] at hle
    norm_num [show (6 : ℕ).abundancyIndex = 2 by decide +kernel] at hle
  · by_cases h4 : 4 ∣ F
    · have h20 : 20 ∣ F := (show Nat.Coprime 4 5 by decide).mul_dvd_of_dvd_of_dvd h4 hF.five_dvd
      have hle : (20 : ℕ).abundancyIndex ≤ F.abundancyIndex := Nat.abundancyIndex_le_of_dvd hF0 h20
      rw [hab] at hle
      norm_num [show (20 : ℕ).abundancyIndex = 21 / 10 by decide +kernel] at hle
    · obtain ⟨m, hm⟩ := hnot
      rw [← two_mul] at hm
      subst hm
      have hm_odd : Odd m := by
        rw [Nat.odd_iff]
        by_contra hne
        exact h4 ⟨m / 2, by omega⟩
      have hm0 : m ≠ 0 := by omega
      have hcop2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun h ↦ by obtain ⟨k, rfl⟩ := h; rcases hm_odd with ⟨u, hu⟩; omega)
      have hmul := hF.five_mul_sigma_one_eq
      rw [hcop2m.sigma_one_mul, show σ 1 2 = 3 by decide] at hmul
      have h5m : 5 * σ 1 m = 6 * m := by omega
      have h5dvd_m : 5 ∣ m :=
        (show Nat.Coprime 5 6 by decide).dvd_of_dvd_mul_left ⟨σ 1 m, h5m.symm⟩
      set a := m.factorization 5
      have ha_pos : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd Nat.prime_five hm0 h5dvd_m
      by_cases ha2 : 2 ≤ a
      · have h25 : 25 ∣ m :=
          (show (25 : ℕ) = 5 ^ 2 from rfl) ▸
            (pow_dvd_pow 5 ha2).trans (Nat.ordProj_dvd m 5)
        have hle : (25 : ℕ).abundancyIndex ≤ m.abundancyIndex :=
          Nat.abundancyIndex_le_of_dvd hm0 h25
        have hm_ab : m.abundancyIndex = 6 / 5 := by
          rw [Nat.abundancyIndex_eq_sigma_one_div]
          have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
          rw [div_eq_div_iff hm_ne (by norm_num)]
          have hq : (5 : ℚ) * (σ 1 m : ℚ) = 6 * (m : ℚ) := by exact_mod_cast h5m
          linarith
        rw [hm_ab] at hle
        norm_num [show (25 : ℕ).abundancyIndex = 31 / 25 by decide +kernel] at hle
      · have ha1 : a = 1 := by omega
        have hex5 : TauCeti.Nat.IsExactDivisor 5 m := by
          have hex5' : TauCeti.Nat.IsExactDivisor (5 ^ 1) m :=
            ha1 ▸ TauCeti.Nat.isExactDivisor_primePow
          simpa only [pow_one] using hex5'
        obtain ⟨r, hr⟩ := hex5.dvd
        have hcop5r : Nat.Coprime 5 r := by
          have h := hex5.coprime
          rwa [hr, Nat.mul_div_cancel_left _ (by decide : 0 < 5)] at h
        have h5m' := h5m
        rw [hr, hcop5r.sigma_one_mul, show σ 1 5 = 6 by decide] at h5m'
        have hsig_r : σ 1 r = r := by omega
        rcases eq_or_ne r 0 with rfl | hr0
        · simp only [mul_zero] at hr; exact hm0 hr
        · have hr1 : r = 1 := by
            by_contra hr_ne1
            have hr_gt1 : 1 < r := by omega
            have hle_sum : 1 + r ≤ σ 1 r := by
              rw [ArithmeticFunction.sigma_one_apply]
              have hsub : ({1, r} : Finset ℕ) ⊆ r.divisors := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact Nat.one_mem_divisors.mpr hr0
                · exact Nat.mem_divisors_self x hr0
              have hsum := Finset.sum_le_sum_of_subset (f := fun d ↦ d) hsub
              rwa [Finset.sum_pair hr_gt1.ne] at hsum
            omega
          have hm5 : m = 5 := by rw [hr, hr1, mul_one]
          exact hF.ne_ten (by omega)

/-- Every friend of $10$ is a square (Ward 2008). -/
theorem IsFriendOfTen.isSquare {F : ℕ} (hF : IsFriendOfTen F) : IsSquare F := by
  have hmul := hF.five_mul_sigma_one_eq
  have hoddF : Odd F := hF.odd
  have hodd_sigma : Odd (σ 1 F) := by
    have h9F : Odd (9 * F) := (by decide : Odd 9).mul hoddF
    rw [← hmul] at h9F
    exact Nat.odd_iff.mpr (by have := Nat.odd_iff.mp h9F; omega)
  exact (sigma_one_odd_iff_isSquare hF.ne_zero hoddF).mp hodd_sigma

private lemma three_not_dvd_sigma_one_five_pow_even (a : ℕ) : ¬ 3 ∣ σ 1 (5 ^ (2 * a)) := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 from by ring,
      ArithmeticFunction.sigma_prime_pow_succ Nat.prime_five,
      ArithmeticFunction.sigma_prime_pow_succ Nat.prime_five, pow_one]
    omega

private lemma three_not_dvd_sigma_one_three_pow (n : ℕ) : ¬ 3 ∣ σ 1 (3 ^ n) := by
  induction n with
  | zero => simp
  | succ k _ =>
    rw [ArithmeticFunction.sigma_prime_pow_succ Nat.prime_three, pow_one]
    omega

/-- Every friend $F$ of $10$ has at least $3$ distinct prime factors ($\omega(F) \ge 3$). -/
theorem IsFriendOfTen.three_le_card_primeFactors {F : ℕ} (hF : IsFriendOfTen F) :
    3 ≤ F.primeFactors.card := by
  have hF0 : F ≠ 0 := hF.ne_zero
  have hodd : Odd F := hF.odd
  have hsq : IsSquare F := hF.isSquare
  have h5 : 5 ∈ F.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_five, hF.five_dvd, hF0⟩
  have hpos1 : 1 ≤ F.primeFactors.card := Finset.card_pos.mpr ⟨5, h5⟩
  by_contra hlt
  have hle2 : F.primeFactors.card ≤ 2 := by omega
  rcases Nat.eq_or_lt_of_le hle2 with h2 | h1
  · obtain ⟨q, hq_mem, hq_ne5⟩ : ∃ q ∈ F.primeFactors, q ≠ 5 := by
      by_contra hall
      push Not at hall
      have hsub : F.primeFactors ⊆ {5} := fun x hx ↦ Finset.mem_singleton.mpr (hall x hx)
      have := Finset.card_le_card hsub
      simp at this
      omega
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_odd : Odd q := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq_mem)
    have hpf_eq : F.primeFactors = {5, q} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h5
        · exact hq_mem
      · rw [Finset.card_pair hq_ne5.symm, h2]
    obtain ⟨r, rfl⟩ := hsq
    have hfac5 : Even ((r * r).factorization 5) := by
      rw [← sq, Nat.factorization_pow]; exact even_two_mul _
    have hfacq : Even ((r * r).factorization q) := by
      rw [← sq, Nat.factorization_pow]; exact even_two_mul _
    obtain ⟨a, ha⟩ := hfac5
    obtain ⟨b, hb⟩ := hfacq
    have hrr_eq : r * r = 5 ^ (2 * a) * q ^ (2 * b) := by
      have hfac_prod : ∏ p ∈ (r * r).primeFactors, p ^ (r * r).factorization p = r * r := by
        simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hF0
      rw [← hfac_prod, hpf_eq, Finset.prod_pair hq_ne5.symm, ha, hb]
      ring
    by_cases hq3 : q = 3
    · subst hq3
      have hmul := hF.five_mul_sigma_one_eq
      have hcop : Nat.Coprime (5 ^ (2 * a)) (3 ^ (2 * b)) :=
        (show Nat.Coprime 5 3 by decide).pow _ _
      rw [hrr_eq, hcop.sigma_one_mul] at hmul
      have h3dvd : 3 ∣ 5 * (σ 1 (5 ^ (2 * a)) * σ 1 (3 ^ (2 * b))) := by
        rw [hmul]
        exact ⟨3 * (5 ^ (2 * a) * 3 ^ (2 * b)), by ring⟩
      have h3_prod : 3 ∣ σ 1 (5 ^ (2 * a)) * σ 1 (3 ^ (2 * b)) :=
        (show Nat.Coprime 3 5 by decide).dvd_of_dvd_mul_left h3dvd
      rcases Nat.prime_three.dvd_mul.mp h3_prod with hL | hR
      · exact three_not_dvd_sigma_one_five_pow_even a hL
      · exact three_not_dvd_sigma_one_three_pow (2 * b) hR
    · have hq7 : 7 ≤ q := by
        have hq2 := hq_pr.two_le
        rcases hq_odd with ⟨u, hu⟩
        omega
      have h2le : 2 ≤ r * r := by
        have : 5 ≤ r * r := Nat.le_of_dvd (Nat.pos_of_ne_zero hF0) hF.five_dvd
        omega
      have hlt_euler := PaperLib.Nat.abundancyIndex_lt_prod_primeFactors_of_two_le h2le
      rw [hF.abundancyIndex_eq, hpf_eq, Finset.prod_pair hq_ne5.symm] at hlt_euler
      norm_num at hlt_euler
      have hq_rat : (7 : ℚ) ≤ (q : ℚ) := Nat.ofNat_le_cast.mpr hq7
      have hq_sub_pos : (0 : ℚ) < (q : ℚ) - 1 := by linarith
      have hq_bound : (q : ℚ) / ((q : ℚ) - 1) ≤ 7 / 6 := by
        rw [div_le_div_iff₀ hq_sub_pos (by norm_num)]
        linarith
      linarith
  · have hcard1 : F.primeFactors.card = 1 := by omega
    have hpf_eq : F.primeFactors = {5} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h5)
        (by simp [hcard1])).symm
    set e := F.factorization 5
    have hF_pow : F = 5 ^ e := by
      have hfac_prod : ∏ p ∈ F.primeFactors, p ^ F.factorization p = F := by
        simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hF0
      rw [← hfac_prod, hpf_eq, Finset.prod_singleton]
    have hsol : PaperLib.Nat.IsSolitary F := by
      rw [hF_pow]
      exact PaperLib.Nat.Prime.pow_isSolitary Nat.prime_five e
    exact hsol.not_isFriendly (PaperLib.Nat.isFriendly_iff.mpr ⟨10, hF⟩)

private lemma sigma_one_prod_indexed_prime_pow {ι : Type*} (I : Finset ι) {p a : ι → ℕ}
    (hp : ∀ i ∈ I, (p i).Prime) (hpinj : Set.InjOn p I) :
    σ 1 (∏ i ∈ I, p i ^ (2 * a i)) = ∏ i ∈ I, σ 1 (p i ^ (2 * a i)) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hx_mem : x ∈ insert x s := Finset.mem_insert_self x s
    have hs_sub : ∀ i ∈ s, i ∈ insert x s := fun i hi ↦ Finset.mem_insert_of_mem hi
    have hcop : Nat.Coprime (p x ^ (2 * a x)) (∏ i ∈ s, p i ^ (2 * a i)) :=
      (Nat.Coprime.prod_right fun i hi ↦
        ((Nat.coprime_primes (hp x hx_mem) (hp i (hs_sub i hi))).mpr fun heq ↦
          hx (hpinj hx_mem (hs_sub i hi) heq ▸ hi)).pow_right _).pow_left _
    rw [hcop.sigma_one_mul, ih (fun i hi ↦ hp i (hs_sub i hi))
      (hpinj.mono (Finset.coe_subset.mpr (Finset.subset_insert x s)))]

/-- Fundamental equation (Eq. (1)): if $F = 5^{2a} Q^2$ is a friend of $10$ with $1 \le a$ and
$\gcd(5, Q) = 1$, then $\sigma_1(5^{2a}) \sigma_1(Q^2) = 9 \cdot 5^{2a - 1} Q^2$. -/
theorem IsFriendOfTen.sigma_one_five_pow_mul_sigma_one_sq_eq {F a Q : ℕ}
    (hF : IsFriendOfTen F) (hform : F = 5 ^ (2 * a) * Q ^ 2) (ha : 1 ≤ a)
    (hcop : Nat.Coprime 5 Q) :
    σ 1 (5 ^ (2 * a)) * σ 1 (Q ^ 2) = 9 * 5 ^ (2 * a - 1) * Q ^ 2 := by
  have hmul := hF.five_mul_sigma_one_eq
  have hcop' : Nat.Coprime (5 ^ (2 * a)) (Q ^ 2) := hcop.pow _ _
  rw [hform, hcop'.sigma_one_mul] at hmul
  have hexp : 2 * a = (2 * a - 1) + 1 := by omega
  have h5 : 5 * (σ 1 (5 ^ (2 * a)) * σ 1 (Q ^ 2)) =
      5 * (9 * 5 ^ (2 * a - 1) * Q ^ 2) := by
    calc 5 * (σ 1 (5 ^ (2 * a)) * σ 1 (Q ^ 2))
        = 9 * (5 ^ ((2 * a - 1) + 1) * Q ^ 2) := by simpa only [← hexp] using hmul
      _ = 5 * (9 * 5 ^ (2 * a - 1) * Q ^ 2) := by rw [pow_succ]; ring
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) h5

/-- Prime-power product identity in Remark 2.4: if
$F = 5^{2 a_1} \prod_{i \in I} p_i^{2 a_i}$ is a friend of $10$ with $1 \le a_1$ and pairwise
distinct primes $p_i \ne 5$, then
$\sigma_1(5^{2a_1}) \prod_{i \in I} \sigma_1(p_i^{2a_i}) =
9 \cdot 5^{2a_1 - 1} \prod_{i \in I} p_i^{2a_i}$. -/
theorem IsFriendOfTen.prod_sigma_one_eq {ι : Type*} {I : Finset ι}
    {F a₁ : ℕ} {p a : ι → ℕ} (hF : IsFriendOfTen F)
    (hform : F = 5 ^ (2 * a₁) * ∏ i ∈ I, p i ^ (2 * a i)) (ha₁ : 1 ≤ a₁)
    (hp : ∀ i ∈ I, (p i).Prime) (hp5 : ∀ i ∈ I, p i ≠ 5)
    (hpinj : Set.InjOn p I) :
    σ 1 (5 ^ (2 * a₁)) * ∏ i ∈ I, σ 1 (p i ^ (2 * a i)) =
      9 * 5 ^ (2 * a₁ - 1) * ∏ i ∈ I, p i ^ (2 * a i) := by
  have hQ : (∏ i ∈ I, p i ^ (2 * a i)) = (∏ i ∈ I, p i ^ a i) ^ 2 := by
    rw [sq, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_add, two_mul]
  have hcop5 : Nat.Coprime 5 (∏ i ∈ I, p i ^ a i) :=
    Nat.Coprime.prod_right fun i hi ↦
      (Nat.prime_five.coprime_iff_not_dvd.mpr fun hdvd ↦
        hp5 i hi ((Nat.prime_dvd_prime_iff_eq Nat.prime_five (hp i hi)).mp hdvd).symm).pow_right _
  have hfund := hF.sigma_one_five_pow_mul_sigma_one_sq_eq (hform.trans (by rw [hQ])) ha₁ hcop5
  have hsigmaQ : σ 1 ((∏ i ∈ I, p i ^ a i) ^ 2) = ∏ i ∈ I, σ 1 (p i ^ (2 * a i)) := by
    rw [← hQ]
    exact sigma_one_prod_indexed_prime_pow I hp hpinj
  rw [← hsigmaQ, hQ]
  exact hfund

/-- Remark 2.4: if $F = 5^{2a_1} \prod_{i \in I} p_i^{2a_i}$ is a friend of $10$ with
$1 \le a_1$ and distinct primes $p_i \ge 7$, then $9 \parallel \sigma_1(F)$
(`TauCeti.Nat.IsExactDivisor 9 (σ 1 F)`), and in particular $27 \nmid \sigma_1(F)$. -/
theorem IsFriendOfTen.isExactDivisor_nine_sigma_one {ι : Type*} {I : Finset ι}
    {F a₁ : ℕ} {p a : ι → ℕ} (hF : IsFriendOfTen F)
    (hform : F = 5 ^ (2 * a₁) * ∏ i ∈ I, p i ^ (2 * a i)) (ha₁ : 1 ≤ a₁)
    (hp : ∀ i ∈ I, (p i).Prime) (hp7 : ∀ i ∈ I, 7 ≤ p i)
    (hpinj : Set.InjOn p I) :
    TauCeti.Nat.IsExactDivisor 9 (σ 1 F) := by
  have hp5 : ∀ i ∈ I, p i ≠ 5 := fun i hi ↦ by have := hp7 i hi; omega
  have hcop5 : Nat.Coprime (5 ^ (2 * a₁)) (∏ i ∈ I, p i ^ (2 * a i)) :=
    (Nat.Coprime.prod_right fun i hi ↦
      (Nat.prime_five.coprime_iff_not_dvd.mpr fun hdvd ↦
        hp5 i hi ((Nat.prime_dvd_prime_iff_eq Nat.prime_five (hp i hi)).mp hdvd).symm).pow_right
        _).pow_left _
  have hfund := hF.prod_sigma_one_eq hform ha₁ hp hp5 hpinj
  have hsigmaF : σ 1 F = 9 * (5 ^ (2 * a₁ - 1) * ∏ i ∈ I, p i ^ (2 * a i)) := by
    calc σ 1 F
        = σ 1 (5 ^ (2 * a₁)) * σ 1 (∏ i ∈ I, p i ^ (2 * a i)) := by
            rw [hform, hcop5.sigma_one_mul]
      _ = σ 1 (5 ^ (2 * a₁)) * ∏ i ∈ I, σ 1 (p i ^ (2 * a i)) := by
            rw [sigma_one_prod_indexed_prime_pow I hp hpinj]
      _ = 9 * 5 ^ (2 * a₁ - 1) * ∏ i ∈ I, p i ^ (2 * a i) := hfund
      _ = 9 * (5 ^ (2 * a₁ - 1) * ∏ i ∈ I, p i ^ (2 * a i)) := by ring
  rw [TauCeti.Nat.isExactDivisor_iff]
  refine ⟨⟨5 ^ (2 * a₁ - 1) * ∏ i ∈ I, p i ^ (2 * a i), hsigmaF⟩, ?_⟩
  rw [hsigmaF, Nat.mul_div_cancel_left _ (by decide : 0 < 9)]
  refine Nat.Coprime.mul_right ((show Nat.Coprime 9 5 by decide).pow_right _) ?_
  refine Nat.Coprime.prod_right fun i hi ↦ ?_
  have hne3 : p i ≠ 3 := by have := hp7 i hi; omega
  have hcop3 : Nat.Coprime 3 (p i) :=
    (Nat.coprime_primes Nat.prime_three (hp i hi)).mpr hne3.symm
  exact (show 9 = 3 ^ 2 from rfl) ▸ (hcop3.pow_left 2).pow_right (2 * a i)

/-- Corollary of Remark 2.4: under the hypotheses of
`IsFriendOfTen.isExactDivisor_nine_sigma_one`, $27 \nmid \sigma_1(F)$. -/
theorem IsFriendOfTen.not_twentySeven_dvd_sigma_one {ι : Type*} {I : Finset ι}
    {F a₁ : ℕ} {p a : ι → ℕ} (hF : IsFriendOfTen F)
    (hform : F = 5 ^ (2 * a₁) * ∏ i ∈ I, p i ^ (2 * a i)) (ha₁ : 1 ≤ a₁)
    (hp : ∀ i ∈ I, (p i).Prime) (hp7 : ∀ i ∈ I, 7 ≤ p i)
    (hpinj : Set.InjOn p I) :
    ¬ 27 ∣ σ 1 F := by
  have hex : TauCeti.Nat.IsExactDivisor (3 ^ 2) (σ 1 F) :=
    hF.isExactDivisor_nine_sigma_one hform ha₁ hp hp7 hpinj
  have h9 := (PaperLib.FriendlyNumbers.Nat.isExactDivisor_prime_pow_iff_dvd_not_dvd
    Nat.prime_three (by decide) (ArithmeticFunction.sigma_pos 1 F hF.ne_zero).ne').mp hex
  exact h9.2

end StructuralProperties

section PrimeDivisorOfSigmaCriterion

/-- Prime-power divisibility equivalence for $\sigma_1(q^{2a})$: if $p, q$ are primes with
$p^{k - 1} \parallel (q - 1)$ ($k \ge 1$, i.e. $p^{k - 1} \mid q - 1$ and $p^k \nmid q - 1$),
then $p \mid \sigma_1(q^{2a}) \iff q^{2a + 1} \equiv 1 \pmod{p^k}$. -/
theorem dvd_sigma_one_prime_pow_even_iff_pow_modEq {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hk : 1 ≤ k) (hex : p ^ (k - 1) ∣ q - 1 ∧ ¬ p ^ k ∣ q - 1) (a : ℕ) :
    p ∣ σ 1 (q ^ (2 * a)) ↔ q ^ (2 * a + 1) ≡ 1 [MOD p ^ k] := by
  have hgeom : (q - 1) * σ 1 (q ^ (2 * a)) = q ^ (2 * a + 1) - 1 :=
    Nat.mul_pred_sigma_one_prime_pow hq (2 * a)
  have hex_k : k - 1 + 1 = k := by omega
  obtain ⟨hpk1_dvd, hpk_ndvd⟩ := hex
  have hmod_iff : q ^ (2 * a + 1) ≡ 1 [MOD p ^ k] ↔ p ^ k ∣ q ^ (2 * a + 1) - 1 := by
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq.pos)]
  rw [hmod_iff, ← hgeom]
  constructor
  · intro hp_dvd
    obtain ⟨u, hu⟩ := hpk1_dvd
    obtain ⟨v, hv⟩ := hp_dvd
    refine ⟨u * v, ?_⟩
    calc (q - 1) * σ 1 (q ^ (2 * a))
        = (p ^ (k - 1) * u) * (p * v) := by rw [hu, hv]
      _ = (p ^ (k - 1) * p) * (u * v) := by ring
      _ = p ^ k * (u * v) := by rw [← pow_succ, hex_k]
  · intro hpk_dvd
    obtain ⟨u, hu⟩ := hpk1_dvd
    have hcop_pu : Nat.Coprime p u := by
      rw [hp.coprime_iff_not_dvd]
      intro hpu
      obtain ⟨w, rfl⟩ := hpu
      apply hpk_ndvd
      refine ⟨w, ?_⟩
      calc q - 1 = p ^ (k - 1) * (p * w) := hu
        _ = (p ^ (k - 1) * p) * w := by ring
        _ = p ^ k * w := by rw [← pow_succ, hex_k]
    have hp_mul_dvd : p ∣ u * σ 1 (q ^ (2 * a)) := by
      obtain ⟨w, hw⟩ := hpk_dvd
      have heq : p ^ (k - 1) * (u * σ 1 (q ^ (2 * a))) = p ^ (k - 1) * (p * w) := by
        calc p ^ (k - 1) * (u * σ 1 (q ^ (2 * a)))
            = (p ^ (k - 1) * u) * σ 1 (q ^ (2 * a)) := by ring
          _ = (q - 1) * σ 1 (q ^ (2 * a)) := by rw [← hu]
          _ = p ^ k * w := hw
          _ = (p ^ (k - 1) * p) * w := by rw [← pow_succ, hex_k]
          _ = p ^ (k - 1) * (p * w) := by ring
      exact ⟨w, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) heq⟩
    exact hcop_pu.dvd_of_dvd_mul_left hp_mul_dvd

/-- **Theorem 2.2** (citing Chatterjee–Mandal–Mandal, Theorem 1.3; lines 156–158):
let $p, q$ be distinct primes with $p^{k - 1} \parallel (q - 1)$ ($k \ge 1$), and let $f$ be the
smallest odd positive integer greater than $1$ such that $q^f \equiv 1 \pmod{p^k}$. Then
$p \mid \sigma_1(q^{2a})$ if and only if $2a + 1 \equiv 0 \pmod f$. -/
theorem dvd_sigma_one_prime_pow_even_iff {p q k f : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hk : 1 ≤ k) (hex : p ^ (k - 1) ∣ q - 1 ∧ ¬ p ^ k ∣ q - 1)
    (hf : IsLeast {m : ℕ | 1 < m ∧ Odd m ∧ q ^ m ≡ 1 [MOD p ^ k]} f) (a : ℕ) :
    p ∣ σ 1 (q ^ (2 * a)) ↔ 2 * a + 1 ≡ 0 [MOD f] := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have hcop_qp : Nat.Coprime q (p ^ k) :=
    ((Nat.coprime_primes hq hp).mpr hpq.symm).pow_right k
  let u : (ZMod (p ^ k))ˣ := ZMod.unitOfCoprime q hcop_qp
  set d := orderOf u
  have hmod_iff_ord : ∀ m : ℕ, q ^ m ≡ 1 [MOD p ^ k] ↔ d ∣ m := by
    intro m
    rw [orderOf_dvd_iff_pow_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
      ZMod.coe_unitOfCoprime, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod (p ^ k)),
      ZMod.natCast_eq_natCast_iff]
  have hord_dvd_f : d ∣ f := (hmod_iff_ord f).mp hf.1.2.2
  have hord_odd : Odd d := hf.1.2.1.of_dvd_nat hord_dvd_f
  have hord_ne1 : d ≠ 1 := by
    intro h1
    have hq1 : q ^ 1 ≡ 1 [MOD p ^ k] := (hmod_iff_ord 1).mpr (by rw [h1])
    rw [pow_one, Nat.ModEq.comm, Nat.modEq_iff_dvd' hq.one_lt.le] at hq1
    exact hex.2 hq1
  have hord_pos : 0 < d := orderOf_pos u
  have hord_gt1 : 1 < d := by omega
  have hf_eq_ord : f = d := by
    refine le_antisymm (hf.2 ⟨hord_gt1, hord_odd, (hmod_iff_ord d).mpr (dvd_refl d)⟩) ?_
    exact Nat.le_of_dvd (lt_trans zero_lt_one hf.1.1) hord_dvd_f
  rw [dvd_sigma_one_prime_pow_even_iff_pow_modEq hp hq hk hex a,
    hmod_iff_ord (2 * a + 1), ← hf_eq_ord, Nat.modEq_zero_iff_dvd]

end PrimeDivisorOfSigmaCriterion

end Papers.arxiv_2504_08295
