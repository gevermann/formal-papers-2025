module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarosh Adenwalla, "A Question of Erdős and
   Graham on Covering Systems", arXiv:2501.15170, https://arxiv.org/abs/2501.15170. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15170.Density

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonexistence of Coprime-Disjoint Covering Systems on Divisors

Formalizes Section 3 of Adenwalla (2025): the prime-factor bound on `n / p` for non-intersecting
integers, the resulting two-case prime factorization structure, and the main theorem that no
integer `n` admits a coprime-disjoint distinct covering system on its divisors greater than `1`.

## Main declarations

* `Papers.arxiv_2501_15170.nonIntersecting_div_minFac_primeFactors_lt`: if `n > 1` is
  non-intersecting with smallest prime factor `p`, then `n / p` has fewer than `p` distinct
  prime divisors.
* `Papers.arxiv_2501_15170.nonIntersecting_primeFactors_cases`: two-case decomposition of a
  non-intersecting integer `n > 1` according to whether `p^2 ∤ n` or `p^2 ∣ n`.
* `Papers.arxiv_2501_15170.no_cd_covering`: there does not exist any `n : ℕ` that is CD
  covering.

## Source correspondence

* Lemma `nice` (`main.tex`, lines 133–144): `ω(n / p) < p` for
  non-intersecting `n > 1` with smallest prime factor `p`.
* Section 3 decomposition (`main.tex`, lines 146–152): Cases 1 and
  2 for the prime factorization of a non-intersecting integer `n > 1`.
* Theorem `T1` (`main.tex`, lines 156–194): nonexistence of CD
  covering integers (Cases 1a, 1b, and 2).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_15170

private theorem mod_fin_eq_iff_modEq {p : ℕ} (hp : 0 < p) (x y : ℤ) :
    (x % (p : ℤ)).toNat = (y % (p : ℤ)).toNat ↔ x ≡ y [ZMOD (p : ℤ)] := by
  have hpZ : (0 : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr hp
  constructor
  · intro h
    have h1 : ((x % (p : ℤ)).toNat : ℤ) = ((y % (p : ℤ)).toNat : ℤ) := congrArg Nat.cast h
    rw [Int.toNat_of_nonneg (Int.emod_nonneg x hpZ.ne'),
      Int.toNat_of_nonneg (Int.emod_nonneg y hpZ.ne')] at h1
    exact h1
  · intro h
    have h1 : x % (p : ℤ) = y % (p : ℤ) := h
    rw [h1]

/-- If `n > 1` is non-intersecting and `p` is the smallest prime dividing `n`, then `n / p` has
fewer than `p` distinct prime divisors. -/
theorem nonIntersecting_div_minFac_primeFactors_lt {n : ℕ} (hn1 : 1 < n)
    (hni : IsNonIntersecting n) :
    (n / n.minFac).primeFactors.card < n.minFac := by
  obtain ⟨a, hcd⟩ := hni
  let p := n.minFac
  have hn0 : n ≠ 0 := by omega
  have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hppos : 0 < p := hp.pos
  have hp1 : 1 < p := hp.one_lt
  have hpZ : (0 : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr hppos
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  by_contra hnot
  have hge : p ≤ (n / p).primeFactors.card := Nat.not_lt.mp hnot
  obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hge
  have hq_mem : ∀ q ∈ Q, (a (p * q), p * q) ∈ divisorCongruenceSet n a := by
    intro q hq
    have hqpf : q ∈ (n / p).primeFactors := hQsub hq
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqpf
    have hqdvd : q ∣ n / p := Nat.dvd_of_mem_primeFactors hqpf
    have hpqdvd : p * q ∣ n := Nat.mul_dvd_of_dvd_div hp_dvd hqdvd
    have hpq1 : 1 < p * q := by nlinarith [hqprime.one_lt]
    exact mem_divisorCongruenceSet.mpr ⟨Nat.mem_divisors.mpr ⟨hpqdvd, hn0⟩, hpq1, rfl⟩
  have hp_mem : (a p, p) ∈ divisorCongruenceSet n a :=
    mem_divisorCongruenceSet.mpr ⟨Nat.mem_divisors.mpr ⟨hp_dvd, hn0⟩, hp1, rfl⟩
  let f : Q → Fin p := fun q =>
    ⟨((a (p * q.1)) % (p : ℤ)).toNat, Int.ofNat_lt.mp (by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')]
      exact Int.emod_lt_of_pos _ hpZ)⟩
  by_cases hinj : Function.Injective f
  · have hcard_eq : Fintype.card Q = Fintype.card (Fin p) := by
      rw [Fintype.card_coe, Fintype.card_fin, hQcard]
    have hsurj : Function.Surjective f := ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, hcard_eq⟩).2
    let target : Fin p :=
      ⟨((a p) % (p : ℤ)).toNat, Int.ofNat_lt.mp (by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')]
        exact Int.emod_lt_of_pos _ hpZ)⟩
    obtain ⟨q, hfq⟩ := hsurj target
    have hmod_p : a (p * q.1) ≡ a p [ZMOD (p : ℤ)] :=
      (mod_fin_eq_iff_modEq hppos _ _).mp (congrArg Fin.val hfq)
    have hqprime : q.1.Prime := Nat.prime_of_mem_primeFactors (hQsub q.2)
    have hpq1 : 1 < p * q.1 := by nlinarith [hqprime.one_lt]
    have hne_c : (a (p * q.1), p * q.1) ≠ (a p, p) := by
      intro heq
      have hsnd : p * q.1 = p := congrArg Prod.snd heq
      nlinarith [hqprime.one_lt]
    have hov : Overlaps (a (p * q.1), p * q.1) (a p, p) :=
      ⟨a (p * q.1), ⟨Nat.zero_lt_of_lt hpq1, Int.ModEq.refl _⟩, ⟨hppos, hmod_p⟩⟩
    have hcop : Nat.Coprime (p * q.1) p :=
      hcd.2 _ (hq_mem q.1 q.2) _ hp_mem hne_c hov
    have hg : Nat.gcd (p * q.1) p = p := Nat.gcd_eq_right (dvd_mul_right p q.1)
    rw [Nat.Coprime, hg] at hcop
    omega
  · rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨q₁, q₂, hfq, hqne⟩ := hinj
    have hqne' : q₁.1 ≠ q₂.1 := fun h => hqne (Subtype.ext h)
    have hq₁prime : q₁.1.Prime := Nat.prime_of_mem_primeFactors (hQsub q₁.2)
    have hq₂prime : q₂.1.Prime := Nat.prime_of_mem_primeFactors (hQsub q₂.2)
    have hcop_q : Nat.Coprime q₁.1 q₂.1 := (Nat.coprime_primes hq₁prime hq₂prime).mpr hqne'
    have hmod_p : a (p * q₁.1) ≡ a (p * q₂.1) [ZMOD (p : ℤ)] :=
      (mod_fin_eq_iff_modEq hppos _ _).mp (congrArg Fin.val hfq)
    let b : ℤ := a (p * q₁.1) % (p : ℤ)
    have hdvd₁ : (p : ℤ) ∣ (a (p * q₁.1) - b) := by
      rw [← Int.modEq_iff_dvd]
      dsimp [b]
      simp [Int.ModEq]
    have hdvd₂ : (p : ℤ) ∣ (a (p * q₂.1) - b) := by
      rw [← Int.modEq_iff_dvd]
      have hb : b ≡ a (p * q₁.1) [ZMOD (p : ℤ)] := by
        dsimp [b]
        simp [Int.ModEq]
      exact hb.trans hmod_p
    obtain ⟨u₁, hu₁⟩ := hdvd₁
    obtain ⟨u₂, hu₂⟩ := hdvd₂
    obtain ⟨c, ⟨_, hc₁⟩, ⟨_, hc₂⟩⟩ :=
      overlaps_of_coprime (c₁ := (u₁, q₁.1)) (c₂ := (u₂, q₂.1)) hq₁prime.pos hq₂prime.pos hcop_q
    let x : ℤ := (p : ℤ) * c + b
    have hx₁ : x ≡ a (p * q₁.1) [ZMOD ((p * q₁.1 : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      obtain ⟨k₁, hk₁⟩ := Int.modEq_iff_dvd.mp hc₁
      refine ⟨k₁, ?_⟩
      have hsub : a (p * q₁.1) - x = (p : ℤ) * (u₁ - c) := by
        dsimp [x]
        linarith
      rw [hsub, hk₁]
      push_cast
      ring
    have hx₂ : x ≡ a (p * q₂.1) [ZMOD ((p * q₂.1 : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      obtain ⟨k₂, hk₂⟩ := Int.modEq_iff_dvd.mp hc₂
      refine ⟨k₂, ?_⟩
      have hsub : a (p * q₂.1) - x = (p : ℤ) * (u₂ - c) := by
        dsimp [x]
        linarith
      rw [hsub, hk₂]
      push_cast
      ring
    have hpq₁1 : 1 < p * q₁.1 := by nlinarith [hq₁prime.one_lt]
    have hpq₂1 : 1 < p * q₂.1 := by nlinarith [hq₂prime.one_lt]
    have hne_c : (a (p * q₁.1), p * q₁.1) ≠ (a (p * q₂.1), p * q₂.1) := by
      intro heq
      have hsnd : p * q₁.1 = p * q₂.1 := congrArg Prod.snd heq
      exact hqne' (Nat.eq_of_mul_eq_mul_left hppos hsnd)
    have hov : Overlaps (a (p * q₁.1), p * q₁.1) (a (p * q₂.1), p * q₂.1) :=
      ⟨x, ⟨Nat.zero_lt_of_lt hpq₁1, hx₁⟩, ⟨Nat.zero_lt_of_lt hpq₂1, hx₂⟩⟩
    have hcop_pq : Nat.Coprime (p * q₁.1) (p * q₂.1) :=
      hcd.2 _ (hq_mem q₁.1 q₁.2) _ (hq_mem q₂.1 q₂.2) hne_c hov
    have hpdvd_gcd : p ∣ Nat.gcd (p * q₁.1) (p * q₂.1) :=
      Nat.dvd_gcd (dvd_mul_right p q₁.1) (dvd_mul_right p q₂.1)
    rw [Nat.Coprime] at hcop_pq
    rw [hcop_pq] at hpdvd_gcd
    exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hp1 hpdvd_gcd

/-- If `n > 1` is non-intersecting with smallest prime factor `p` and
`Q = n.primeFactors.erase p`, then either `v_p(n) = 1` and `|Q| ≤ p - 1`, or `v_p(n) ≥ 2` and
`|Q| ≤ p - 2`. -/
theorem nonIntersecting_primeFactors_cases {n : ℕ} (hn1 : 1 < n) (hni : IsNonIntersecting n) :
    let p := n.minFac
    let Q := n.primeFactors.erase p
    p.Prime ∧ 1 ≤ n.factorization p ∧
      (∀ q ∈ Q, q.Prime ∧ p < q ∧ 1 ≤ n.factorization q) ∧
      ((n.factorization p = 1 ∧ Q.card ≤ p - 1) ∨
        (2 ≤ n.factorization p ∧ Q.card ≤ p - 2)) := by
  intro p Q
  have hn0 : n ≠ 0 := by omega
  have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hlt_bound : (n / p).primeFactors.card < p :=
    nonIntersecting_div_minFac_primeFactors_lt hn1 hni
  have hfac_p : 1 ≤ n.factorization p := by
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hn0⟩
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem)
  have hQ_props : ∀ q ∈ Q, q.Prime ∧ p < q ∧ 1 ≤ n.factorization q := by
    intro q hq
    obtain ⟨hqp, hqmem⟩ := Finset.mem_erase.mp hq
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hqdvd : q ∣ n := Nat.dvd_of_mem_primeFactors hqmem
    have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hqprime.two_le hqdvd
    have hfac_q : 1 ≤ n.factorization q :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hqmem)
    exact ⟨hqprime, lt_of_le_of_ne hp_le_q hqp.symm, hfac_q⟩
  have hdiv_ne : n / p ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero, Nat.le_of_dvd (by omega) hp_dvd⟩
  have hn_eq : p * (n / p) = n := Nat.mul_div_cancel' hp_dvd
  have hpf_union : n.primeFactors = insert p (n / p).primeFactors := by
    calc
      n.primeFactors = (p * (n / p)).primeFactors := by rw [hn_eq]
      _ = p.primeFactors ∪ (n / p).primeFactors := Nat.primeFactors_mul hp.ne_zero hdiv_ne
      _ = insert p (n / p).primeFactors := by rw [hp.primeFactors, Finset.singleton_union]
  have hQ_eq : Q = (n / p).primeFactors.erase p := by
    dsimp [Q]
    rw [hpf_union, Finset.erase_insert_eq_erase]
  refine ⟨hp, hfac_p, hQ_props, ?_⟩
  by_cases hfp1 : n.factorization p = 1
  · left
    refine ⟨hfp1, ?_⟩
    have hp_not_dvd : ¬ (p ∣ n / p) := by
      intro hdvd
      have hp2_dvd : p ^ 2 ∣ n := by
        rw [← hn_eq, sq]
        exact mul_dvd_mul_left p hdvd
      have hle2 : 2 ≤ n.factorization p :=
        (hp.pow_dvd_iff_le_factorization hn0).mp hp2_dvd
      omega
    have hp_not_mem : p ∉ (n / p).primeFactors :=
      fun hmem => hp_not_dvd (Nat.dvd_of_mem_primeFactors hmem)
    rw [hQ_eq, Finset.erase_eq_of_notMem hp_not_mem]
    omega
  · right
    have hfp2 : 2 ≤ n.factorization p := by omega
    refine ⟨hfp2, ?_⟩
    have hp2_dvd : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn0).mpr hfp2
    have hp_dvd_div : p ∣ n / p := by
      apply Nat.dvd_of_mul_dvd_mul_left hp.pos
      rw [hn_eq, ← sq]
      exact hp2_dvd
    have hp_mem_div : p ∈ (n / p).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_div, hdiv_ne⟩
    have hcard_ins : (insert p Q).card = (n / p).primeFactors.card := by
      rw [hQ_eq, Finset.insert_erase hp_mem_div]
    rw [Finset.card_insert_of_notMem (Finset.notMem_erase p _)] at hcard_ins
    dsimp [Q] at hcard_ins ⊢
    omega

private theorem finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hfs hga

private theorem geom_sum_inv_lt {q : ℚ} (hq : 1 < q) (α : ℕ) :
    ∑ j ∈ Finset.range (α + 1), (1 : ℚ) / q ^ j < q / (q - 1) := by
  have hq0 : q ≠ 0 := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hmul :
      ((q - 1) / q) * ∑ j ∈ Finset.range (α + 1), (1 : ℚ) / q ^ j =
        1 - (1 / q) ^ (α + 1) := by
    have h1 : (q - 1) / q = 1 - 1 / q := by field_simp [hq0]
    rw [h1]
    have hsum_eq :
        ∑ i ∈ Finset.range (α + 1), (1 / q) ^ i =
          ∑ j ∈ Finset.range (α + 1), (1 : ℚ) / q ^ j := by
      refine Finset.sum_congr rfl fun j _ => one_div_pow q j
    rw [← hsum_eq, mul_comm]
    exact geom_sum_mul_neg (1 / q) (α + 1)
  have hpow_pos : (0 : ℚ) < (1 / q) ^ (α + 1) := by positivity
  have hlt1 : ((q - 1) / q) * ∑ j ∈ Finset.range (α + 1), (1 : ℚ) / q ^ j < 1 := by
    linarith
  have hfac_pos : 0 < (q - 1) / q := div_pos hqm1 (by linarith)
  have hres := (lt_div_iff₀' hfac_pos).mpr hlt1
  have hdiv_eq : 1 / ((q - 1) / q) = q / (q - 1) := one_div_div (q - 1) q
  rw [hdiv_eq] at hres
  exact hres

private theorem div_sub_one_anti {x y : ℚ} (hx : 1 < x) (hxy : x ≤ y) :
    y / (y - 1) ≤ x / (x - 1) := by
  have hx1 : 0 < x - 1 := by linarith
  have hy1 : 0 < y - 1 := by linarith
  rw [div_le_div_iff₀ hy1 hx1]
  nlinarith

private theorem prod_telescoping_shift (a : ℚ) (ha : 0 < a) (s : ℕ) :
    ∏ i ∈ Finset.range s, ((a + (i : ℚ) + 1) / (a + (i : ℚ))) = (a + (s : ℚ)) / a := by
  induction s with
  | zero =>
    simp [div_self ha.ne']
  | succ s ih =>
    rw [Finset.prod_range_succ, ih]
    have has : a + (s : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp [ha.ne', has]
    ring

private theorem sorted_list_lower_bound {l : List ℕ} (hl : l.Pairwise (· < ·)) {B : ℕ}
    (hB : ∀ x ∈ l, B ≤ x) (i : ℕ) (hi : i < l.length) :
    B + i ≤ l[i] := by
  induction i with
  | zero =>
    exact hB l[0] (List.getElem_mem hi)
  | succ i ih =>
    have hi' : i < l.length := Nat.lt_of_succ_lt hi
    have hlt : l[i] < l[i + 1] := List.Pairwise.rel_get_of_lt hl (Nat.lt_succ_self i)
    have hprev := ih hi'
    omega

private theorem prod_prime_ratio_le_telescoping (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    {B : ℕ} (hB1 : 1 < B) (hBQ : ∀ q ∈ Q, B ≤ q) :
    ∏ q ∈ Q, ((q : ℚ) / ((q : ℚ) - 1)) ≤ ((B + Q.card - 1 : ℚ) / ((B : ℚ) - 1)) := by
  let l := Q.sort (· ≤ ·)
  have hl_perm : l.Perm Q.toList := Finset.sort_perm_toList Q (· ≤ ·)
  have hl_len : l.length = Q.card := by
    rw [hl_perm.length_eq, Finset.length_toList]
  have hl_sorted : l.Pairwise (· ≤ ·) := Finset.pairwise_sort Q (· ≤ ·)
  have hl_strict : l.Pairwise (· < ·) :=
    (hl_sorted.and (Finset.sort_nodup Q (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
  have hprod_eq :
      ∏ i : (Finset.range l.length),
          ((l[i.1]'(Finset.mem_range.mp i.2) : ℚ) /
            ((l[i.1]'(Finset.mem_range.mp i.2) : ℚ) - 1)) =
        ∏ q ∈ Q, ((q : ℚ) / ((q : ℚ) - 1)) := by
    refine Finset.prod_bij
      (fun (i : ↥(Finset.range l.length)) _ => l[i.1]'(Finset.mem_range.mp i.2)) ?_ ?_ ?_ ?_
    · intro i _
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (Finset.mem_range.mp i.2))
    · intro i₁ _ i₂ _ heq
      have hi₁' : i₁.1 < l.length := Finset.mem_range.mp i₁.2
      have hi₂' : i₂.1 < l.length := Finset.mem_range.mp i₂.2
      by_contra hne
      have hne' : i₁.1 ≠ i₂.1 := fun h => hne (Subtype.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hlt_el : l[i₁.1] < l[i₂.1] := List.Pairwise.rel_get_of_lt hl_strict hlt
        omega
      · have hgt_el : l[i₂.1] < l[i₁.1] := List.Pairwise.rel_get_of_lt hl_strict hgt
        omega
    · intro q hq
      have hql : q ∈ l := (Finset.mem_sort (· ≤ ·)).mpr hq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hql
      exact ⟨⟨i, Finset.mem_range.mpr hi⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [← hprod_eq]
  have hterm_le :
      ∏ i : (Finset.range l.length),
          ((l[i.1]'(Finset.mem_range.mp i.2) : ℚ) /
            ((l[i.1]'(Finset.mem_range.mp i.2) : ℚ) - 1)) ≤
        ∏ i : (Finset.range l.length),
          (((B : ℚ) - 1 + (i.1 : ℚ) + 1) / ((B : ℚ) - 1 + (i.1 : ℚ))) := by
    refine finset_prod_le_prod_of_nonneg _ _ _ (fun i _ => ?_) (fun i _ => ?_)
    · have hi' : i.1 < l.length := Finset.mem_range.mp i.2
      have hqprime : l[i.1].Prime := hQ l[i.1] ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi'))
      have hq1 : (1 : ℚ) < (l[i.1] : ℚ) := Nat.one_lt_cast.mpr hqprime.one_lt
      exact div_nonneg (by linarith) (by linarith)
    · have hi' : i.1 < l.length := Finset.mem_range.mp i.2
      have hlow_nat : B + i.1 ≤ l[i.1] :=
        sorted_list_lower_bound hl_strict
          (fun x hx => hBQ x ((Finset.mem_sort (· ≤ ·)).mp hx)) i.1 hi'
      have hlow_q : ((B : ℚ) - 1 + (i.1 : ℚ) + 1) ≤ (l[i.1] : ℚ) := by
        have hcast : ((B + i.1 : ℕ) : ℚ) ≤ (l[i.1] : ℚ) := Nat.cast_le.mpr hlow_nat
        push_cast at hcast
        linarith
      have hbase1 : (1 : ℚ) < (B : ℚ) - 1 + (i.1 : ℚ) + 1 := by
        have hB1Q : (1 : ℚ) < (B : ℚ) := Nat.one_lt_cast.mpr hB1
        linarith
      have hanti := div_sub_one_anti hbase1 hlow_q
      have hsub_eq : ((B : ℚ) - 1 + (i.1 : ℚ) + 1) - 1 = (B : ℚ) - 1 + (i.1 : ℚ) := by ring
      rwa [hsub_eq] at hanti
  have hBm1 : (0 : ℚ) < (B : ℚ) - 1 := by
    have hB1Q : (1 : ℚ) < (B : ℚ) := Nat.one_lt_cast.mpr hB1
    linarith
  refine le_trans hterm_le ?_
  rw [Finset.prod_coe_sort (Finset.range l.length)
    (fun i => ((B : ℚ) - 1 + (i : ℚ) + 1) / ((B : ℚ) - 1 + (i : ℚ))),
    prod_telescoping_shift ((B : ℚ) - 1) hBm1 l.length, hl_len]
  have hnum : (B : ℚ) - 1 + (Q.card : ℚ) = (B + Q.card - 1 : ℚ) := by ring
  rw [hnum]

/-- If `n > 1` is odd, non-intersecting, and `v_p(n) = 1` for its smallest prime factor `p`, then
`∑_{d ∣ n, d > 1} 1 / d < 1`. -/
theorem sum_inv_divisors_gt_one_lt_one_of_case1_odd {n : ℕ} (hn1 : 1 < n)
    (hni : IsNonIntersecting n) (hfp1 : n.factorization n.minFac = 1) (hp_ne2 : n.minFac ≠ 2) :
    ∑ d ∈ n.divisors.filter (1 < ·), (1 : ℚ) / (d : ℚ) < 1 := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨hp, _, hQ_props, hcases⟩ := nonIntersecting_primeFactors_cases hn1 hni
  let p := n.minFac
  let Q := n.primeFactors.erase p
  have hQcard : Q.card ≤ p - 1 := by
    rcases hcases with ⟨_, hle⟩ | ⟨hge2, _⟩
    · exact hle
    · omega
  have hp3 : 3 ≤ p := by
    have hp2 := hp.two_le
    omega
  have hpQ_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hp1Q_pos : (0 : ℚ) < (p : ℚ) + 1 := by positivity
  have heuler := sum_inv_divisors_gt_one_eq_euler_prod hn0
  rw [heuler.1, heuler.2]
  have hpf_split :
      ∏ r ∈ n.primeFactors,
          ∑ j ∈ Finset.range (n.factorization r + 1), (1 : ℚ) / (r : ℚ) ^ j =
        ((p : ℚ) + 1) / (p : ℚ) *
          ∏ q ∈ Q, ∑ j ∈ Finset.range (n.factorization q + 1), (1 : ℚ) / (q : ℚ) ^ j := by
    have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, hn0⟩
    rw [← Finset.mul_prod_erase n.primeFactors _ hpmem]
    congr 1
    rw [hfp1, Finset.sum_range_succ, Finset.sum_range_one]
    field_simp [hpQ_pos.ne']
  rw [hpf_split]
  have hBQ : ∀ q ∈ Q, p + 2 ≤ q := by
    intro q hq
    obtain ⟨hqprime, hlt, _⟩ := hQ_props q hq
    have hne_succ : q ≠ p + 1 := by
      intro heq
      have heven : Even (p + 1) := by
        obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp_ne2
        exact ⟨k + 1, by omega⟩
      have h2dvd : 2 ∣ q := heq ▸ even_iff_two_dvd.mp heven
      have hq2 : q = 2 := ((hqprime.eq_one_or_self_of_dvd 2 h2dvd).resolve_left (by omega)).symm
      omega
    omega
  have hratio := prod_prime_ratio_le_telescoping Q (fun q hq => (hQ_props q hq).1)
    (by omega : 1 < p + 2) hBQ
  have hQcardQ : (Q.card : ℚ) ≤ (p : ℚ) - 1 := by
    have hcast : (Q.card : ℚ) ≤ ((p - 1 : ℕ) : ℚ) := Nat.cast_le.mpr hQcard
    have hsub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub (by omega)
    linarith
  have hprod_lt2 :
      ((p : ℚ) + 1) / (p : ℚ) *
        ∏ q ∈ Q, ∑ j ∈ Finset.range (n.factorization q + 1), (1 : ℚ) / (q : ℚ) ^ j < 2 := by
    rcases Q.eq_empty_or_nonempty with hQemp | hQne
    · rw [hQemp, Finset.prod_empty, mul_one, div_lt_iff₀ hpQ_pos]
      have hp3Q : (3 : ℚ) ≤ (p : ℚ) := Nat.cast_le.mpr hp3
      linarith
    · have hQ_strict :
          ∏ q ∈ Q, ∑ j ∈ Finset.range (n.factorization q + 1), (1 : ℚ) / (q : ℚ) ^ j <
            ∏ q ∈ Q, ((q : ℚ) / ((q : ℚ) - 1)) := by
        obtain ⟨q₀, hq₀⟩ := hQne
        rw [← Finset.mul_prod_erase Q _ hq₀, ← Finset.mul_prod_erase Q _ hq₀]
        refine mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ?_ ?_
          (Finset.sum_nonneg fun _ _ => by positivity) ?_
        · obtain ⟨hq₀prime, _, _⟩ := hQ_props q₀ hq₀
          exact geom_sum_inv_lt (Nat.one_lt_cast.mpr hq₀prime.one_lt) (n.factorization q₀)
        · refine finset_prod_le_prod_of_nonneg _ _ _
            (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (fun q hq => ?_)
          obtain ⟨hqprime, _, _⟩ := hQ_props q (Finset.mem_of_mem_erase hq)
          exact le_of_lt (geom_sum_inv_lt (Nat.one_lt_cast.mpr hqprime.one_lt) (n.factorization q))
        · refine Finset.prod_pos fun q hq => ?_
          obtain ⟨hqprime, _, _⟩ := hQ_props q (Finset.mem_of_mem_erase hq)
          have hq1 : (1 : ℚ) < (q : ℚ) := Nat.one_lt_cast.mpr hqprime.one_lt
          exact div_pos (by linarith) (by linarith)
      have hfac_pos : (0 : ℚ) < ((p : ℚ) + 1) / (p : ℚ) := by positivity
      calc
        ((p : ℚ) + 1) / (p : ℚ) *
            ∏ q ∈ Q, ∑ j ∈ Finset.range (n.factorization q + 1), (1 : ℚ) / (q : ℚ) ^ j <
          ((p : ℚ) + 1) / (p : ℚ) *
            ∏ q ∈ Q, ((q : ℚ) / ((q : ℚ) - 1)) :=
          mul_lt_mul_of_pos_left hQ_strict hfac_pos
        _ ≤ ((p : ℚ) + 1) / (p : ℚ) *
            (((p + 2 : ℕ) + Q.card - 1 : ℚ) / (((p + 2 : ℕ) : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_left hratio hfac_pos.le
        _ = ((p : ℚ) + 1 + (Q.card : ℚ)) / (p : ℚ) := by
          push_cast
          have hsub : (p : ℚ) + 2 - 1 = (p : ℚ) + 1 := by ring
          rw [hsub]
          field_simp [hpQ_pos.ne', hp1Q_pos.ne']
          ring
        _ ≤ ((p : ℚ) + 1 + ((p : ℚ) - 1)) / (p : ℚ) := by gcongr
        _ = 2 := by field_simp [hpQ_pos.ne']; ring
  linarith

/-- If `n > 1` is non-intersecting and `v_p(n) ≥ 2` for its smallest prime factor `p`, then
`∑_{d ∣ n, d > 1} 1 / d < 1`. -/
theorem sum_inv_divisors_gt_one_lt_one_of_case2 {n : ℕ} (hn1 : 1 < n)
    (hni : IsNonIntersecting n) (hfp2 : 2 ≤ n.factorization n.minFac) :
    ∑ d ∈ n.divisors.filter (1 < ·), (1 : ℚ) / (d : ℚ) < 1 := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨hp, hfac_p, hQ_props, hcases⟩ := nonIntersecting_primeFactors_cases hn1 hni
  let p := n.minFac
  let Q := n.primeFactors.erase p
  have hQcard : Q.card ≤ p - 2 := by
    rcases hcases with ⟨hfp1, _⟩ | ⟨_, hle⟩
    · omega
    · exact hle
  have hp2 : 2 ≤ p := hp.two_le
  have hpQ : (1 : ℚ) < (p : ℚ) := Nat.one_lt_cast.mpr hp.one_lt
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have heuler := sum_inv_divisors_gt_one_eq_euler_prod hn0
  rw [heuler.1, heuler.2]
  have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, hn0⟩
  rw [← Finset.mul_prod_erase n.primeFactors _ hpmem]
  have hp_strict :
      ∑ j ∈ Finset.range (n.factorization p + 1), (1 : ℚ) / (p : ℚ) ^ j <
        (p : ℚ) / ((p : ℚ) - 1) :=
    geom_sum_inv_lt hpQ (n.factorization p)
  have hQ_bound :
      ∏ q ∈ Q, ∑ j ∈ Finset.range (n.factorization q + 1), (1 : ℚ) / (q : ℚ) ^ j ≤
        ∏ q ∈ Q, ((q : ℚ) / ((q : ℚ) - 1)) := by
    refine finset_prod_le_prod_of_nonneg _ _ _
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (fun q hq => ?_)
    obtain ⟨hqprime, _, _⟩ := hQ_props q hq
    exact le_of_lt (geom_sum_inv_lt (Nat.one_lt_cast.mpr hqprime.one_lt) (n.factorization q))
  have hQ_pos :
      0 < ∏ q ∈ Q, ∑ j ∈ Finset.range (n.factorization q + 1), (1 : ℚ) / (q : ℚ) ^ j := by
    refine Finset.prod_pos fun q _ => ?_
    rw [Finset.sum_range_succ']
    have h0 : (0 : ℚ) < (1 : ℚ) / (q : ℚ) ^ 0 := by simp
    have hnonneg : (0 : ℚ) ≤
        ∑ i ∈ Finset.range (n.factorization q), (1 : ℚ) / (q : ℚ) ^ (i + 1) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hratio := prod_prime_ratio_le_telescoping Q (fun q hq => (hQ_props q hq).1)
    (by omega : 1 < p + 1) (fun q hq => by have := (hQ_props q hq).2.1; omega)
  have hQcardQ : (Q.card : ℚ) ≤ (p : ℚ) - 2 := by
    have hcast : (Q.card : ℚ) ≤ ((p - 2 : ℕ) : ℚ) := Nat.cast_le.mpr hQcard
    have hsub : ((p - 2 : ℕ) : ℚ) = (p : ℚ) - 2 := Nat.cast_sub (by omega)
    linarith
  have hprod_lt2 :
      (∑ j ∈ Finset.range (n.factorization p + 1), (1 : ℚ) / (p : ℚ) ^ j) *
        ∏ q ∈ Q, ∑ j ∈ Finset.range (n.factorization q + 1), (1 : ℚ) / (q : ℚ) ^ j < 2 := by
    calc
      (∑ j ∈ Finset.range (n.factorization p + 1), (1 : ℚ) / (p : ℚ) ^ j) *
          ∏ q ∈ Q, ∑ j ∈ Finset.range (n.factorization q + 1), (1 : ℚ) / (q : ℚ) ^ j <
        ((p : ℚ) / ((p : ℚ) - 1)) *
          ∏ q ∈ Q, ∑ j ∈ Finset.range (n.factorization q + 1), (1 : ℚ) / (q : ℚ) ^ j :=
        mul_lt_mul_of_pos_right hp_strict hQ_pos
      _ ≤ ((p : ℚ) / ((p : ℚ) - 1)) *
          ∏ q ∈ Q, ((q : ℚ) / ((q : ℚ) - 1)) := by
        gcongr
      _ ≤ ((p : ℚ) / ((p : ℚ) - 1)) *
          (((p + 1 : ℕ) + Q.card - 1 : ℚ) / (((p + 1 : ℕ) : ℚ) - 1)) := by
        gcongr
      _ = ((p : ℚ) + (Q.card : ℚ)) / ((p : ℚ) - 1) := by
        push_cast
        have hsub : (p : ℚ) + 1 - 1 = (p : ℚ) := by ring
        rw [hsub]
        have hp0 : (p : ℚ) ≠ 0 := by linarith
        field_simp [hp0, hpm1_pos.ne']
        ring
      _ ≤ ((p : ℚ) + ((p : ℚ) - 2)) / ((p : ℚ) - 1) := by gcongr
      _ = 2 := by field_simp [hpm1_pos.ne']; ring
  linarith

private theorem divisors_gt_one_two_mul_primePow {q α : ℕ} (hq : q.Prime) (hq2 : 2 < q) :
    (2 * q ^ α).divisors.filter (1 < ·) =
      insert 2
        ((Finset.Icc 1 α).image (fun i => q ^ i) ∪
          (Finset.Icc 1 α).image (fun i => 2 * q ^ i)) := by
  have hmul0 : 2 * q ^ α ≠ 0 := by positivity
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_union,
    Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hdvd, _⟩, hd1⟩
    obtain ⟨d₁, d₂, hd₁2, hd₂q, rfl⟩ := Nat.dvd_mul.mp hdvd
    rw [Nat.dvd_prime Nat.prime_two] at hd₁2
    rw [Nat.dvd_prime_pow hq] at hd₂q
    rcases hd₂q with ⟨i, hiα, rfl⟩
    rcases hd₁2 with rfl | rfl
    · simp only [one_mul] at hd1 ⊢
      have hi0 : i ≠ 0 := fun hi0 => by simp [hi0] at hd1
      right; left; exact ⟨i, ⟨by omega, hiα⟩, rfl⟩
    · by_cases hi0 : i = 0
      · left; simp [hi0]
      · right; right; exact ⟨i, ⟨by omega, hiα⟩, rfl⟩
  · rintro (rfl | ⟨i, ⟨hi1, hiα⟩, rfl⟩ | ⟨i, ⟨hi1, hiα⟩, rfl⟩)
    · exact ⟨⟨dvd_mul_right 2 _, hmul0⟩, by omega⟩
    · refine ⟨⟨dvd_mul_of_dvd_right (pow_dvd_pow q hiα) 2, hmul0⟩, ?_⟩
      exact one_lt_pow₀ hq.one_lt (by omega)
    · refine ⟨⟨mul_dvd_mul_left 2 (pow_dvd_pow q hiα), hmul0⟩, ?_⟩
      have hpow1 : 1 ≤ q ^ i := Nat.one_le_pow i q hq.pos
      omega

private theorem density_two_mul_primePow_lt_one {q α : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hα : 1 ≤ α) {a : ℕ → ℤ}
    (hcd : IsCoprimeDisjoint (divisorCongruenceSet (2 * q ^ α) a)) :
    density (divisorCongruenceSet (2 * q ^ α) a) < 1 := by
  let n := 2 * q ^ α
  let A := divisorCongruenceSet n a
  let M := n.divisors.filter (1 < ·)
  have hM_img : A.image Prod.snd = M := by
    ext d
    simp only [A, M, Finset.mem_image, mem_divisorCongruenceSet, Finset.mem_filter]
    constructor
    · rintro ⟨c, ⟨hd, hd1, _⟩, rfl⟩; exact ⟨hd, hd1⟩
    · rintro ⟨hd, hd1⟩; exact ⟨(a d, d), ⟨hd, hd1, rfl⟩, rfl⟩
  rw [cd_distinct_density_eq_formula (isDistinctCongruenceSet_divisorCongruenceSet n a) hcd,
    hM_img, cdDensityFormula_def]
  have hM_eq :
      M = insert 2
        ((Finset.Icc 1 α).image (fun i => q ^ i) ∪
          (Finset.Icc 1 α).image (fun i => 2 * q ^ i)) :=
    divisors_gt_one_two_mul_primePow hq hq2
  have hq_not_two : ∀ i ∈ Finset.Icc 1 α, q ^ i ≠ 2 := by
    intro i hi heq
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hpow : 3 ≤ q ^ i := le_trans (by omega : 3 ≤ q) (Nat.le_self_pow (by omega) q)
    omega
  have h2q_not_two : ∀ i ∈ Finset.Icc 1 α, 2 * q ^ i ≠ 2 := by
    intro i hi heq
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hpow : 3 ≤ q ^ i := le_trans (by omega : 3 ≤ q) (Nat.le_self_pow (by omega) q)
    omega
  have hq_disj_2q : Disjoint ((Finset.Icc 1 α).image (fun i => q ^ i))
      ((Finset.Icc 1 α).image (fun i => 2 * q ^ i)) := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j, _, heq⟩
    have h2dvd : 2 ∣ q ^ i := heq ▸ dvd_mul_right 2 _
    have h2q : 2 ∣ q := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
    have hqeq := ((hq.eq_one_or_self_of_dvd 2 h2q).resolve_left (by omega)).symm
    omega
  let P_fam := M.powerset.filter (fun I : Finset ℕ =>
      I.Nonempty ∧ ∀ d₁ ∈ I, ∀ d₂ ∈ I, d₁ ≠ d₂ → Nat.Coprime d₁ d₂)
  have hcard_le2 : ∀ I ∈ P_fam, I.card = 1 ∨ I.card = 2 := by
    intro I hI
    obtain ⟨hIM, hne, hcop⟩ := Finset.mem_filter.mp hI
    have hsub := Finset.mem_powerset.mp hIM
    by_contra hnot12
    have hne1 : I.card ≠ 1 := fun h => hnot12 (Or.inl h)
    have hne2 : I.card ≠ 2 := fun h => hnot12 (Or.inr h)
    have hne0 : I.card ≠ 0 := Finset.card_ne_zero.mpr hne
    have hge3 : 3 ≤ I.card := by omega
    obtain ⟨T, hTI, hTcard⟩ := Finset.exists_subset_card_eq hge3
    have hT_even : (T.filter (fun d => 2 ∣ d)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun d₁ hd₁ d₂ hd₂ => ?_
      by_contra hne_d
      have hcop12 := hcop d₁ (hTI (Finset.mem_filter.mp hd₁).1)
        d₂ (hTI (Finset.mem_filter.mp hd₂).1) hne_d
      exact Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < 2)
        (Finset.mem_filter.mp hd₁).2 (Finset.mem_filter.mp hd₂).2 hcop12
    have hT_qdvd : (T.filter (fun d => q ∣ d)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun d₁ hd₁ d₂ hd₂ => ?_
      by_contra hne_d
      have hcop12 := hcop d₁ (hTI (Finset.mem_filter.mp hd₁).1)
        d₂ (hTI (Finset.mem_filter.mp hd₂).1) hne_d
      exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt
        (Finset.mem_filter.mp hd₁).2 (Finset.mem_filter.mp hd₂).2 hcop12
    have hT_cov : T = T.filter (fun d => 2 ∣ d) ∪ T.filter (fun d => q ∣ d) := by
      ext d
      simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hdT => ?_, fun h => h.elim And.left And.left⟩
      have hdM : d ∈ M := hsub (hTI hdT)
      rw [hM_eq, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hdM
      rcases hdM with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact Or.inl ⟨hdT, dvd_rfl⟩
      · exact Or.inr ⟨hdT, dvd_pow_self q (by have := (Finset.mem_Icc.mp hi).1; omega)⟩
      · exact Or.inl ⟨hdT, dvd_mul_right 2 _⟩
    have hT_le2 : T.card ≤ 2 := by
      calc
        T.card = (T.filter (fun d => 2 ∣ d) ∪ T.filter (fun d => q ∣ d)).card :=
          congrArg Finset.card hT_cov
        _ ≤ (T.filter (fun d => 2 ∣ d)).card + (T.filter (fun d => q ∣ d)).card :=
          Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add hT_even hT_qdvd
        _ = 2 := rfl
    omega
  have hpart : P_fam = P_fam.filter (·.card = 1) ∪ P_fam.filter (·.card = 2) := by
    ext I
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hI => (hcard_le2 I hI).imp (fun h => ⟨hI, h⟩) (fun h => ⟨hI, h⟩),
      fun h => h.elim And.left And.left⟩
  have hdisj12 : Disjoint (P_fam.filter (·.card = 1)) (P_fam.filter (·.card = 2)) :=
    Finset.disjoint_left.mpr fun I h1 h2 => by
      have c1 := (Finset.mem_filter.mp h1).2
      have c2 := (Finset.mem_filter.mp h2).2
      omega
  change ∑ I ∈ P_fam, (-1 : ℚ) ^ (I.card - 1) * ∏ d ∈ I, (1 : ℚ) / (d : ℚ) < 1
  rw [hpart, Finset.sum_union hdisj12]
  have hsum1 :
      ∑ I ∈ P_fam.filter (·.card = 1),
          (-1 : ℚ) ^ (I.card - 1) * ∏ d ∈ I, (1 : ℚ) / (d : ℚ) =
        ∑ d ∈ M, (1 : ℚ) / (d : ℚ) := by
    symm
    refine Finset.sum_bij (fun d _ => ({d} : Finset ℕ)) ?_ ?_ ?_ ?_
    · intro d hdM
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hdM),
          Finset.singleton_nonempty d, ?_⟩, Finset.card_singleton d⟩
      intro d₁ hd₁ d₂ hd₂ hne
      rw [Finset.mem_singleton] at hd₁ hd₂
      exact absurd (hd₁.trans hd₂.symm) hne
    · intro d₁ _ d₂ _ heq
      exact Finset.singleton_injective heq
    · intro I hI
      obtain ⟨hIP, hc1⟩ := Finset.mem_filter.mp hI
      obtain ⟨hIM, _, _⟩ := Finset.mem_filter.mp hIP
      obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hc1
      exact ⟨d, (Finset.mem_powerset.mp hIM) (Finset.mem_singleton_self d), rfl⟩
    · intro d _
      simp
  have hsum2 :
      ∑ I ∈ P_fam.filter (·.card = 2),
          (-1 : ℚ) ^ (I.card - 1) * ∏ d ∈ I, (1 : ℚ) / (d : ℚ) =
        - ∑ i ∈ Finset.Icc 1 α, (1 : ℚ) / ((2 * q ^ i : ℕ) : ℚ) := by
    rw [← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_bij (fun i _ => ({2, q ^ i} : Finset ℕ)) ?_ ?_ ?_ ?_
    · intro i hi
      have h2M : 2 ∈ M := by
        rw [hM_eq]
        exact Finset.mem_insert_self 2 _
      have hqiM : q ^ i ∈ M := by
        rw [hM_eq]
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
      have hcop2q : Nat.Coprime 2 (q ^ i) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2q => by
          have hqeq := ((hq.eq_one_or_self_of_dvd 2 h2q).resolve_left (by omega)).symm
          omega).pow_right i
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
        Finset.insert_nonempty 2 _, ?_⟩, Finset.card_pair (hq_not_two i hi).symm⟩
      · intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd'
        · exact h2M
        · rw [Finset.mem_singleton] at hd'
          exact hd' ▸ hqiM
      · intro d₁ hd₁ d₂ hd₂ hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
        rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
        · exact absurd rfl hne
        · exact hcop2q
        · exact hcop2q.symm
        · exact absurd rfl hne
    · intro i₁ hi₁ i₂ hi₂ heq
      have hmem : q ^ i₁ ∈ ({2, q ^ i₂} : Finset ℕ) := by
        rw [← heq]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h2 | hpow
      · exact absurd h2 (hq_not_two i₁ hi₁)
      · exact Nat.pow_right_injective hq.two_le hpow
    · intro I hI
      obtain ⟨hIP, hcard2⟩ := Finset.mem_filter.mp hI
      obtain ⟨hIM, _, hcop⟩ := Finset.mem_filter.mp hIP
      have hsub := Finset.mem_powerset.mp hIM
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard2
      have hxM : x ∈ M := hsub (by simp)
      have hyM : y ∈ M := hsub (by simp)
      have hcopxy : Nat.Coprime x y := hcop x (by simp) y (by simp) hxy
      have hnot_2q : ∀ z ∈ ({x, y} : Finset ℕ), ∀ i ∈ Finset.Icc 1 α, z ≠ 2 * q ^ i := by
        intro z hz i hi heq
        have hi1 := (Finset.mem_Icc.mp hi).1
        have hother : ∃ w ∈ ({x, y} : Finset ℕ), w ≠ z := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl
          · exact ⟨y, Or.inr rfl, hxy.symm⟩
          · exact ⟨x, Or.inl rfl, hxy⟩
        obtain ⟨w, hw, hwz⟩ := hother
        have hcopzw : Nat.Coprime z w := hcop z hz w hw hwz.symm
        have hwM : w ∈ M := hsub hw
        rw [hM_eq, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hwM
        rcases hwM with hw2 | ⟨j, hj, hwj⟩ | ⟨j, hj, hwj⟩
        · exact Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < 2)
            (heq ▸ dvd_mul_right 2 _) (hw2 ▸ dvd_rfl) hcopzw
        · have hj1 := (Finset.mem_Icc.mp hj).1
          exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt
            (heq ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) 2)
            (hwj ▸ dvd_pow_self q (by omega)) hcopzw
        · exact Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < 2)
            (heq ▸ dvd_mul_right 2 _) (hwj ▸ dvd_mul_right 2 _) hcopzw
      rw [hM_eq, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image]
        at hxM hyM
      rcases hxM with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · rcases hyM with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · exact absurd rfl hxy
        · exact ⟨j, hj, rfl⟩
        · exact absurd rfl (hnot_2q (2 * q ^ j) (by simp) j hj)
      · rcases hyM with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · exact ⟨i, hi, Finset.pair_comm 2 (q ^ i)⟩
        · have hi1 := (Finset.mem_Icc.mp hi).1
          have hj1 := (Finset.mem_Icc.mp hj).1
          exact absurd hcopxy (Nat.not_coprime_of_dvd_of_dvd hq.one_lt
            (dvd_pow_self q (by omega)) (dvd_pow_self q (by omega)))
        · exact absurd rfl (hnot_2q (2 * q ^ j) (by simp) j hj)
      · exact absurd rfl (hnot_2q (2 * q ^ i) (by simp) i hi)
    · intro i hi
      rw [Finset.card_pair (hq_not_two i hi).symm, Finset.prod_pair (hq_not_two i hi).symm]
      push_cast
      ring
  have hsumM :
      ∑ d ∈ M, (1 : ℚ) / (d : ℚ) =
        1 / 2 + ∑ i ∈ Finset.Icc 1 α, (1 : ℚ) / (q : ℚ) ^ i +
          ∑ i ∈ Finset.Icc 1 α, (1 : ℚ) / ((2 * q ^ i : ℕ) : ℚ) := by
    rw [hM_eq, Finset.sum_insert, Finset.sum_union hq_disj_2q]
    · rw [Finset.sum_image (fun i _ j _ hij => Nat.pow_right_injective hq.two_le hij),
        Finset.sum_image (fun i _ j _ hij =>
          Nat.pow_right_injective hq.two_le (Nat.eq_of_mul_eq_mul_left Nat.two_pos hij))]
      push_cast
      ring
    · simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨fun i hi heq => hq_not_two i hi heq, fun i hi heq => h2q_not_two i hi heq⟩
  rw [hsum1, hsum2, hsumM]
  have hgeom_icc :
      ∑ i ∈ Finset.Icc 1 α, (1 : ℚ) / (q : ℚ) ^ i =
        (∑ j ∈ Finset.range (α + 1), (1 : ℚ) / (q : ℚ) ^ j) - 1 := by
    have hrange : Finset.range (α + 1) = insert 0 (Finset.Icc 1 α) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    norm_num
  have hgeom_bound :
      (∑ j ∈ Finset.range (α + 1), (1 : ℚ) / (q : ℚ) ^ j) - 1 < 1 / 2 := by
    have hlt := geom_sum_inv_lt (Nat.one_lt_cast.mpr hq.one_lt) α
    have hq3 : (3 : ℚ) ≤ (q : ℚ) := Nat.cast_le.mpr hq2
    have hqm1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
    have hsub : (q : ℚ) / ((q : ℚ) - 1) - 1 = 1 / ((q : ℚ) - 1) := by
      field_simp [hqm1.ne']
      ring
    have hle_half : 1 / ((q : ℚ) - 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hqm1 (by norm_num : (0 : ℚ) < 2)]
      linarith
    linarith
  linarith

/-- There does not exist any `n : ℕ` that admits a coprime-disjoint distinct covering system on
its divisors greater than `1`. -/
theorem no_cd_covering (n : ℕ) : ¬ IsCDCovering n := by
  intro hcov
  have hn1 : 1 < n := one_lt_of_isCDCovering hcov
  obtain ⟨a, hdist, hcd⟩ := hcov
  obtain ⟨hp, _, hQ_props, hcases⟩ := nonIntersecting_primeFactors_cases hn1 ⟨a, hcd⟩
  have hsum_ge1 : (1 : ℚ) ≤ ∑ d ∈ n.divisors.filter (1 < ·), (1 : ℚ) / (d : ℚ) := by
    have hP1 := coveringSystem_sum_inv_ge_one hdist.isCoveringSystem
    have hsum_eq :
        ∑ c ∈ divisorCongruenceSet n a, (1 : ℚ) / (c.2 : ℚ) =
          ∑ d ∈ n.divisors.filter (1 < ·), (1 : ℚ) / (d : ℚ) := by
      refine Finset.sum_bij (fun c _ => c.2) ?_ ?_ ?_ ?_
      · intro c hc
        obtain ⟨hd, hd1, _⟩ := mem_divisorCongruenceSet.mp hc
        exact Finset.mem_filter.mpr ⟨hd, hd1⟩
      · intro c₁ hc₁ c₂ hc₂ heq
        exact (isDistinctCongruenceSet_divisorCongruenceSet n a).2 hc₁ hc₂ heq
      · intro d hd
        obtain ⟨hd', hd1⟩ := Finset.mem_filter.mp hd
        exact ⟨(a d, d), mem_divisorCongruenceSet.mpr ⟨hd', hd1, rfl⟩, rfl⟩
      · intro _ _; rfl
    rwa [hsum_eq] at hP1
  rcases hcases with ⟨hfp1, hQcard⟩ | ⟨hfp2, _⟩
  · by_cases hp2 : n.minFac = 2
    · have hdens_eq1 : density (divisorCongruenceSet n a) = 1 :=
        (density_eq_one_iff_isCoveringSystem hcd.1).mpr hdist.isCoveringSystem
      have hn0 : n ≠ 0 := by omega
      let Q := n.primeFactors.erase 2
      have hQcard1 : Q.card ≤ 1 := by
        have h' : (n.primeFactors.erase n.minFac).card ≤ n.minFac - 1 := hQcard
        rw [hp2] at h'
        exact h'
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hQcard1 with hQ0 | hQ1
      · have hpf2 : n.primeFactors = {2} := by
          have hmem2 : 2 ∈ n.primeFactors := by
            rw [← hp2]
            exact Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, hn0⟩
          rw [← Finset.insert_erase hmem2]
          change insert 2 Q = {2}
          simp [Finset.card_eq_zero.mp hQ0]
        have hn_eq2 : n = 2 := by
          have hfac := prod_primeFactors_pow_factorization_eq hn0
          rw [hpf2, Finset.prod_singleton] at hfac
          have hf2 : n.factorization 2 = 1 := hp2 ▸ hfp1
          rw [hf2, pow_one] at hfac
          exact hfac.symm
        subst hn_eq2
        have hdiv2 : (2 : ℕ).divisors.filter (1 < ·) = {2} := by decide
        rw [hdiv2, Finset.sum_singleton] at hsum_ge1
        norm_num at hsum_ge1
      · obtain ⟨q, hQq⟩ := Finset.card_eq_one.mp hQ1
        rw [hp2] at hQ_props
        have hqmemQ : q ∈ n.primeFactors.erase 2 := by
          change q ∈ Q
          rw [hQq]
          exact Finset.mem_singleton_self q
        obtain ⟨hqprime, hqgt, hfac_q⟩ := hQ_props q hqmemQ
        have hpf2q : n.primeFactors = {2, q} := by
          have hmem2 : 2 ∈ n.primeFactors := by
            rw [← hp2]
            exact Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, hn0⟩
          rw [← Finset.insert_erase hmem2]
          change insert 2 Q = {2, q}
          rw [hQq]
        have hn_eq2q : n = 2 * q ^ n.factorization q := by
          have hfac := prod_primeFactors_pow_factorization_eq hn0
          rw [hpf2q, Finset.prod_pair (by omega : 2 ≠ q)] at hfac
          have hf2 : n.factorization 2 = 1 := hp2 ▸ hfp1
          rw [hf2, pow_one] at hfac
          exact hfac.symm
        have hcd' : IsCoprimeDisjoint (divisorCongruenceSet (2 * q ^ n.factorization q) a) := by
          rwa [← hn_eq2q]
        have hdens_lt1 := density_two_mul_primePow_lt_one hqprime hqgt hfac_q hcd'
        rw [← hn_eq2q] at hdens_lt1
        linarith
    · have hlt1 := sum_inv_divisors_gt_one_lt_one_of_case1_odd hn1 ⟨a, hcd⟩ hfp1 hp2
      linarith
  · have hlt1 := sum_inv_divisors_gt_one_lt_one_of_case2 hn1 ⟨a, hcd⟩ hfp2
    linarith

end Papers.arxiv_2501_15170
