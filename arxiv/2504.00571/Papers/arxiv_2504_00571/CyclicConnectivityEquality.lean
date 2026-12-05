module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ramesh Prasad Panda, "On finite groups whose power graphs satisfy certain connectivity
conditions", arXiv:2504.00571 (v1), https://arxiv.org/abs/2504.00571v1. Original paper copyright
(c) 2025 Ramesh Prasad Panda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See Papers/arxiv_2504_00571/README.md.
-/

public import Papers.arxiv_2504_00571.CyclicConnectivityEqualityCases

import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equality of Vertex Connectivity and Cyclic Vertex Connectivity in Power Graphs of Cyclic Groups

This module completes the sharp characterization of finite cyclic groups $G$ whose power graph
satisfies $\kappa(\mathcal{P}(G)) = c\kappa(\mathcal{P}(G))$ (Theorem 2.10, repaired by excluding
the omitted family $n = 6 p^k$ with $p \ge 5$ prime and $k \ge 1$), together with concrete
witnesses on $C_{18}$ and $C_{20}$, from Section 2.1 of Ramesh Prasad Panda, *"On finite groups
whose power graphs satisfy certain connectivity conditions"* (`arXiv:2504.00571v1`).

## Main declarations

- **Re-exported from `CyclicConnectivityEqualityCases`**:
  `vertexConnectivity_powerGraph_four_mul_prime`,
  `cyclicVertexConnectivity_powerGraph_four_mul_prime`,
  `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_of_four_mul_odd_prime`,
  `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_of_isPrimePow`,
  `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_of_lem3`,
  `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_six_mul_prime_pow`,
  `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_zmod_thirty`,
  `not_literal_cyclic_connectivity_equality_zmod_thirty`.
- **Repaired Theorem 2.10**:
  `vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_iff_of_isCyclic`,
  `vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_zmod_iff`.
- **Concrete witnesses**:
  `vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_zmod_eighteen`,
  `vertexConnectivity_powerGraph_zmod_twenty`,
  `cyclicVertexConnectivity_powerGraph_zmod_twenty`,
  `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_zmod_twenty`.

## Source correspondence

- `main.tex` (`arXiv:2504.00571v1`):
  - Section 2.1, Theorem 2.10 (lines 381–574):
    `vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_iff_of_isCyclic`,
    `vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_zmod_iff`.

## Formalization notes

- In `arXiv:2504.00571v1`, Section 2.1, Theorem 2.10 (`main.tex`, lines 381–574) asserts that
  $\kappa(\mathcal{P}(C_n)) = c\kappa(\mathcal{P}(C_n))$ if and only if $n$ has at least two
  distinct prime factors, $n \neq p_1 p_2$ for primes $p_1 < p_2$ with $p_1 \le 3$, and
  $n \neq 4 p$ for any odd prime $p$. In Case 4 (`main.tex`, line 546), the strict inequality
  implicitly assumes $(2^{\alpha_1} - 1)(3^{\alpha_2} - 1) - \phi(2^{\alpha_1} 3^{\alpha_2}) > 0$,
  which fails when $\alpha_1 = \alpha_2 = 1$. Every order $n = 6 p^k$ ($p \ge 5$ prime, $k \ge 1$)
  has $\kappa(\mathcal{P}(C_n)) \neq c\kappa(\mathcal{P}(C_n))$ (proved in
  `CyclicConnectivityEqualityCases`, with explicit counterexample at $n = 30$). Excluding
  $n = 6 p^k$ ($p \ge 5$ prime, $k \ge 1$) yields the sharp repaired equivalence proved here. All
  proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_00571

open Group

/-! ### 1. Arithmetic and Cutset Helpers -/

section Helpers

private lemma natCard_multiplicative_zmod {n : ℕ} [NeZero n] :
    Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]

private lemma finite_multiplicative_zmod (n : ℕ) [NeZero n] :
    Finite (Multiplicative (ZMod n)) :=
  Finite.of_equiv (ZMod n) Multiplicative.ofAdd

private lemma isCyclic_multiplicative_zmod (n : ℕ) [NeZero n] :
    IsCyclic (Multiplicative (ZMod n)) := by
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨Multiplicative.ofAdd (1 : ZMod n), (Subgroup.eq_top_iff' _).mpr fun x ↦ ?_⟩
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨(Multiplicative.toAdd x).val, ?_⟩
  change Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ℤ) • (1 : ZMod n)) = x
  simp

private lemma reachable_induce_of_orderOf_dvd {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {S : Set G} {a b : (Sᶜ : Set G)} (hdvd : orderOf a.1 ∣ orderOf b.1) :
    ((powerGraph G).induce Sᶜ).Reachable a b := by
  rcases eq_or_ne a b with rfl | hne
  · exact .rfl
  · exact SimpleGraph.Adj.reachable (powerGraph_adj.mpr ⟨Subtype.coe_ne_coe.mpr hne,
      Or.inl (mem_zpowers_iff_orderOf_dvd.mpr hdvd)⟩)

private lemma ncard_biUnion_finset {ι α : Type*} [Finite α] (s : Finset ι) (f : ι → Set α)
    (hdisj : (s : Set ι).PairwiseDisjoint f) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hunion : (⋃ i ∈ insert a t, f i) = f a ∪ ⋃ i ∈ t, f i := by ext x; simp
    have hdisj_at : Disjoint (f a) (⋃ i ∈ t, f i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hit ↦
        hdisj (by simp) (by simp [hit]) (fun h ↦ hat (h ▸ hit))
    rw [hunion, Set.ncard_union_eq hdisj_at, Finset.sum_insert hat,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t)))]

private lemma prime_factorization_ne {p r : ℕ} (hp : p.Prime) (hrp : r ≠ p) :
    p.factorization r = 0 := by
  rw [← Finsupp.notMem_support_iff, Nat.support_factorization, hp.primeFactors,
    Finset.mem_singleton]
  exact hrp

private lemma coprime_ordProj_ordCompl {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    (p ^ (n.factorization p)).Coprime (n / p ^ (n.factorization p)) :=
  ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_ordCompl hp hn)).pow_left _

private lemma div_prime_eq_pow_pred_mul_ordCompl {n p : ℕ} (hp : p ∈ n.primeFactors) :
    n / p = p ^ (n.factorization p - 1) * (n / p ^ (n.factorization p)) := by
  obtain ⟨hp_prime, hp_dvd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hα : 1 ≤ n.factorization p := hp_prime.factorization_pos_of_dvd hn0 hp_dvd
  have hpow : p ^ n.factorization p = p * p ^ (n.factorization p - 1) := by
    conv_lhs => rw [show n.factorization p = (n.factorization p - 1) + 1 by omega, pow_succ']
  have h1 : p * (p ^ (n.factorization p - 1) * (n / p ^ n.factorization p)) = n := by
    rw [← mul_assoc, ← hpow, Nat.mul_div_cancel' (Nat.ordProj_dvd n p)]
  exact (Nat.eq_of_mul_eq_mul_left hp_prime.pos (h1.trans (Nat.mul_div_cancel' hp_dvd).symm)).symm

private lemma cyclicPrimeCutsetSize_eq_mul_add {n p : ℕ} (hp : p ∈ n.primeFactors) :
    cyclicPrimeCutsetSize n p =
      p ^ (n.factorization p - 1) *
        (n / p ^ (n.factorization p) + (p - 2) * (n / p ^ (n.factorization p)).totient) := by
  obtain ⟨hp_prime, hp_dvd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hα : 1 ≤ n.factorization p := hp_prime.factorization_pos_of_dvd hn0 hp_dvd
  have htot : n.totient =
      p ^ (n.factorization p - 1) * (p - 1) * (n / p ^ n.factorization p).totient := by
    conv_lhs => rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd n p)]
    rw [Nat.totient_mul (coprime_ordProj_ordCompl hp_prime hn0), Nat.totient_prime_pow hp_prime hα]
  have hsub : p ^ (n.factorization p - 1) * (n / p ^ n.factorization p).totient ≤
      n.totient + n / p := (le_div_prime_totient_compl hp).trans (Nat.le_add_left _ _)
  rw [cyclicPrimeCutsetSize_def, ← Nat.cast_inj (R := ℤ), Nat.cast_sub hsub, htot,
    div_prime_eq_pow_pred_mul_ordCompl hp]
  push_cast [Nat.cast_sub (show 1 ≤ p from hp_prime.pos), Nat.cast_sub hp_prime.two_le]
  ring

private lemma sum_range_totient_prime_pow_of_pos {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) :
    ∑ j ∈ Finset.range α, (p ^ j).totient = p ^ (α - 1) := by
  conv_lhs => rw [show α = (α - 1) + 1 by omega]
  rw [← Nat.sum_divisors_prime_pow hp, Nat.sum_totient]

private lemma totient_le_two_cases {d : ℕ} (hd0 : 0 < d) (hd1 : d ≠ 1) (htot : d.totient ≤ 2) :
    d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 := by
  have htot_pos : 0 < d.totient := Nat.totient_pos.mpr hd0
  have hpf_sub : d.primeFactors ⊆ {2, 3} := by
    intro q hq
    obtain ⟨hq_prime, hq_dvd, -⟩ := Nat.mem_primeFactors.mp hq
    have hq_le : q.totient ≤ d.totient :=
      Nat.le_of_dvd htot_pos (Nat.totient_dvd_of_dvd hq_dvd)
    rw [Nat.totient_prime hq_prime] at hq_le
    have := hq_prime.two_le
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have ha_le : d.factorization 2 ≤ 2 := by
    by_contra hgt
    have h8 : 2 ^ 3 ∣ d := (Nat.prime_two.pow_dvd_iff_le_factorization hd0.ne').mpr (by omega)
    have h4 : (2 ^ 3).totient ≤ d.totient := Nat.le_of_dvd htot_pos (Nat.totient_dvd_of_dvd h8)
    have htot8 : (2 ^ 3).totient = 4 := by decide
    omega
  have hb_le : d.factorization 3 ≤ 1 := by
    by_contra hgt
    have h9 : 3 ^ 2 ∣ d := (Nat.prime_three.pow_dvd_iff_le_factorization hd0.ne').mpr (by omega)
    have h6 : (3 ^ 2).totient ≤ d.totient := Nat.le_of_dvd htot_pos (Nat.totient_dvd_of_dvd h9)
    have htot9 : (3 ^ 2).totient = 6 := by decide
    omega
  have hd_eq : d = 2 ^ (d.factorization 2) * 3 ^ (d.factorization 3) := by
    have hprod : ∏ q ∈ d.primeFactors, q ^ (d.factorization q) = d := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hd0.ne'
    have hprod2 : ∏ q ∈ ({2, 3} : Finset ℕ), q ^ (d.factorization q) =
        ∏ q ∈ d.primeFactors, q ^ (d.factorization q) := by
      symm
      refine Finset.prod_subset hpf_sub fun q _ hq_not ↦ ?_
      have hz : d.factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hq_not
      simp [hz]
    rw [Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)] at hprod2
    exact (hprod2.trans hprod).symm
  set a := d.factorization 2
  set b := d.factorization 3
  interval_cases a <;> interval_cases b <;> norm_num at hd_eq
  · exact absurd hd_eq hd1
  · exact Or.inr (Or.inl hd_eq)
  · exact Or.inl hd_eq
  · exact Or.inr (Or.inr (Or.inr hd_eq))
  · exact Or.inr (Or.inr (Or.inl hd_eq))
  · rw [hd_eq] at htot
    exact absurd htot (by decide)

private lemma exists_other_prime_of_primeFactors_card_two {n p : ℕ}
    (hcard2 : n.primeFactors.card = 2) (hp : p ∈ n.primeFactors) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∈ n.primeFactors ∧ n.primeFactors = {p, q} ∧
      1 ≤ n.factorization p ∧ 1 ≤ n.factorization q ∧
      n = p ^ (n.factorization p) * q ^ (n.factorization q) := by
  obtain ⟨hp_prime, hp_dvd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have herase_card : (n.primeFactors.erase p).card = 1 := by
    rw [Finset.card_erase_of_mem hp, hcard2]
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp herase_card
  have hq_erase : q ∈ n.primeFactors.erase p := by rw [hq_eq]; simp
  have hqp : q ≠ p := Finset.ne_of_mem_erase hq_erase
  have hq_mem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq_erase
  obtain ⟨hq_prime, hq_dvd, -⟩ := Nat.mem_primeFactors.mp hq_mem
  have hpf_pair : n.primeFactors = {p, q} := by
    ext r
    by_cases hrp : r = p
    · subst hrp; simp [hp]
    · have : r ∈ n.primeFactors ↔ r ∈ n.primeFactors.erase p := by simp [hrp]
      rw [this, hq_eq]; simp [hrp]
  have hprod : ∏ r ∈ n.primeFactors, r ^ (n.factorization r) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
  rw [hpf_pair, Finset.prod_pair hqp.symm] at hprod
  exact ⟨q, hq_prime, hqp, hq_mem, hpf_pair,
    hp_prime.factorization_pos_of_dvd hn0 hp_dvd,
    hq_prime.factorization_pos_of_dvd hn0 hq_dvd, hprod.symm⟩

private lemma mul_totient_le_pred_mul_of_prime_dvd {m q : ℕ} (hq : q.Prime) (hqm : q ∣ m) :
    q * m.totient ≤ (q - 1) * m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  set a := m.factorization q
  have ha : 1 ≤ a := hq.factorization_pos_of_dvd hm0 hqm
  have hsplit : q ^ a * (m / q ^ a) = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m q)
  have hqa : q * q ^ (a - 1) = q ^ a := by
    conv_rhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
  calc q * m.totient
      = q * ((q ^ a).totient * (m / q ^ a).totient) := by
        conv_lhs => rw [← hsplit]
        rw [Nat.totient_mul (coprime_ordProj_ordCompl hq hm0)]
    _ = q * (q ^ (a - 1) * (q - 1) * (m / q ^ a).totient) := by
        rw [Nat.totient_prime_pow hq ha]
    _ = (q - 1) * (q ^ a * (m / q ^ a).totient) := by
        rw [← hqa]; ring
    _ ≤ (q - 1) * (q ^ a * (m / q ^ a)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.totient_le _))
    _ = (q - 1) * m := by rw [hsplit]

private lemma isCyclicVertexCutset_cyclicPrimeCutset_of_two_pow_mul_odd_prime_pow
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {q α₁ α₂ : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hα₁ : 1 ≤ α₁) (hα₂ : 2 ≤ α₂)
    (hcard : Nat.card G = 2 ^ α₁ * q ^ α₂) :
    (powerGraph G).IsCyclicVertexCutset (cyclicPrimeCutset G 2) := by
  set Y := cyclicPrimeCutset G 2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hY_eq : Y = orderSet G (Nat.card G) ∪
      (cyclicOrderSubgroup G (2 ^ (α₁ - 1) * q ^ (α₂ - 1)) : Set G) :=
    cyclicPrimeCutset_eq_union_cyclicOrderSubgroup_of_two_primes Nat.prime_two hq hq2.symm
      hα₁ (by omega) hcard
  have hcop : ∀ i : ℕ, (2 ^ α₁).Coprime (q ^ i) := fun i ↦
    ((Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm).pow _ _
  let A : Set G := orderSet G (q ^ α₂)
  let B : Set G := ⋃ i ∈ Finset.range α₂, orderSet G (2 ^ α₁ * q ^ i)
  have hA_clique : (powerGraph G).IsClique A := isClique_powerGraph_orderSet (q ^ α₂)
  have hB_clique : (powerGraph G).IsClique B := by
    have hB_eq : B = ⋃ d ∈ (fun i ↦ 2 ^ α₁ * q ^ i) '' (Finset.range α₂ : Set ℕ),
        orderSet G d := by
      ext x; simp [B]
    rw [hB_eq]
    refine isClique_powerGraph_biUnion_orderSet_of_isChain ?_
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ -
    rcases le_total i j with hij | hji
    · exact Or.inl (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow q hij))
    · exact Or.inr (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow q hji))
  have hA_encard : 3 ≤ A.encard := by
    rw [encard_orderSet_eq_totient (hcard ▸ dvd_mul_left _ _),
      Nat.totient_prime_pow hq (by omega)]
    have hqpow : 3 ≤ q ^ (α₂ - 1) := by
      calc 3 ≤ q := hq3
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (α₂ - 1) := Nat.pow_le_pow_right hq.pos (by omega)
    have h3 : 3 ≤ q ^ (α₂ - 1) * (q - 1) := by
      calc 3 ≤ q ^ (α₂ - 1) * 1 := by simpa using hqpow
        _ ≤ q ^ (α₂ - 1) * (q - 1) := Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast h3
  have hB_encard : 3 ≤ B.encard := by
    rw [← Set.Finite.cast_ncard_eq (Set.toFinite B)]
    have hdisj : (Finset.range α₂ : Set ℕ).PairwiseDisjoint
        (fun i ↦ orderSet G (2 ^ α₁ * q ^ i)) := fun i _ j _ hij ↦
      disjoint_orderSet_of_ne fun heq ↦
        hij (Nat.pow_right_injective hq.two_le
          (Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) heq))
    have hB_ncard : B.ncard = (2 ^ α₁).totient * q ^ (α₂ - 1) := by
      rw [ncard_biUnion_finset _ _ hdisj]
      have hcongr : ∑ i ∈ Finset.range α₂, (orderSet G (2 ^ α₁ * q ^ i)).ncard =
          ∑ i ∈ Finset.range α₂, (2 ^ α₁).totient * (q ^ i).totient :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hi_le : i ≤ α₂ := le_of_lt (Finset.mem_range.mp hi)
          rw [ncard_orderSet_eq_totient
              (hcard ▸ Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow q hi_le)),
            Nat.totient_mul (hcop i)]
      rw [hcongr, ← Finset.mul_sum, sum_range_totient_prime_pow_of_pos hq (by omega)]
    have h2tot : 1 ≤ (2 ^ α₁).totient := Nat.totient_pos.mpr (pow_pos (by decide) _)
    have hqpow : 3 ≤ q ^ (α₂ - 1) := by
      calc 3 ≤ q := hq3
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (α₂ - 1) := Nat.pow_le_pow_right hq.pos (by omega)
    have h3 : 3 ≤ B.ncard := by
      rw [hB_ncard]
      exact (show 3 ≤ 1 * q ^ (α₂ - 1) by simpa using hqpow).trans
        (Nat.mul_le_mul_right (q ^ (α₂ - 1)) h2tot)
    exact_mod_cast h3
  have hAY : Disjoint A Y := Set.disjoint_left.mpr fun x hxA hxY ↦ by
    have hxord : orderOf x = q ^ α₂ := mem_orderSet_iff.mp hxA
    rw [hY_eq] at hxY
    rcases hxY with hxO | hxH
    · have heq : q ^ α₂ = 2 ^ α₁ * q ^ α₂ :=
        hxord.symm.trans ((mem_orderSet_iff.mp hxO).trans hcard)
      have h21 : 2 ^ α₁ = 1 := by
        have hpos : 0 < q ^ α₂ := pow_pos hq.pos _
        nlinarith
      have h2ge : 2 ≤ 2 ^ α₁ := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ α₁ := Nat.pow_le_pow_right (by decide) hα₁
      omega
    · rw [SetLike.mem_coe, mem_cyclicOrderSubgroup_iff, hxord] at hxH
      have hq_dvd : q ^ α₂ ∣ q ^ (α₂ - 1) :=
        (((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow _ _).dvd_of_dvd_mul_left hxH
      have hle := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hq_dvd
      omega
  have hBY : Disjoint B Y := Set.disjoint_left.mpr fun x hxB hxY ↦ by
    simp only [B, Set.mem_iUnion, Finset.mem_range, mem_orderSet_iff] at hxB
    obtain ⟨i, hi, hxord⟩ := hxB
    rw [hY_eq] at hxY
    rcases hxY with hxO | hxH
    · have heq : 2 ^ α₁ * q ^ i = 2 ^ α₁ * q ^ α₂ :=
        hxord.symm.trans ((mem_orderSet_iff.mp hxO).trans hcard)
      have hqi : q ^ i = q ^ α₂ := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) heq
      exact absurd (Nat.pow_right_injective hq.two_le hqi) (by omega)
    · rw [SetLike.mem_coe, mem_cyclicOrderSubgroup_iff, hxord] at hxH
      have h2_dvd : 2 ^ α₁ ∣ 2 ^ (α₁ - 1) :=
        ((hcop (α₂ - 1)).dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hxH))
      have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h2_dvd
      omega
  obtain ⟨a₀, ha₀⟩ := orderSet_nonempty_of_dvd (G := G) (hcard ▸ dvd_mul_left (q ^ α₂) (2 ^ α₁))
  obtain ⟨b₀, hb₀⟩ := orderSet_nonempty_of_dvd (G := G) (hcard ▸ dvd_mul_right (2 ^ α₁) (q ^ α₂))
  have hb₀_B : b₀ ∈ B := by
    simp only [B, Set.mem_iUnion, Finset.mem_range]
    exact ⟨0, by omega, by simpa using hb₀⟩
  have ha₀_notY : a₀ ∉ Y := Set.disjoint_left.mp hAY ha₀
  have hb₀_notY : b₀ ∉ Y := Set.disjoint_left.mp hBY hb₀_B
  refine SimpleGraph.isCyclicVertexCutset_of_two_cliques hA_clique hB_clique hA_encard hB_encard
    hAY hBY (a := ⟨a₀, ha₀_notY⟩) (b := ⟨b₀, hb₀_notY⟩) ha₀ hb₀_B ?_
  rintro ⟨w⟩
  have hstay : ∀ {u v : (Yᶜ : Set G)}, ((powerGraph G).induce Yᶜ).Walk u v →
      q ^ α₂ ∣ orderOf u.1 → q ^ α₂ ∣ orderOf v.1 := by
    intro u v walk
    induction walk with
    | nil => exact id
    | @cons x y z hxy walk' ih =>
      intro hxq
      refine ih (by_contra fun hyq ↦ ?_)
      have hy_notY : y.1 ∉ orderSet G (Nat.card G) ∪
          (cyclicOrderSubgroup G (2 ^ (α₁ - 1) * q ^ (α₂ - 1)) : Set G) :=
        fun h ↦ y.2 (hY_eq.symm.subset h)
      rw [Set.mem_union, not_or, SetLike.mem_coe, mem_cyclicOrderSubgroup_iff] at hy_notY
      have hy_dvd : orderOf y.1 ∣ 2 ^ α₁ * q ^ α₂ := hcard ▸ orderOf_dvd_natCard y.1
      have h2_dvd_y : 2 ^ α₁ ∣ orderOf y.1 := by
        by_contra h2ny
        have hy0 : orderOf y.1 ≠ 0 := (orderOf_pos y.1).ne'
        have hle2 : (orderOf y.1).factorization 2 ≤ α₁ - 1 := by
          have h1 : (orderOf y.1).factorization 2 < α₁ := by
            by_contra hge
            exact h2ny ((Nat.prime_two.pow_dvd_iff_le_factorization hy0).mpr (by omega))
          omega
        have hleq : (orderOf y.1).factorization q ≤ α₂ - 1 := by
          have h1 : (orderOf y.1).factorization q < α₂ := by
            by_contra hge
            exact hyq ((hq.pow_dvd_iff_le_factorization hy0).mpr (by omega))
          omega
        have hsub : orderOf y.1 ∣ 2 ^ (α₁ - 1) * q ^ (α₂ - 1) := by
          rw [← Nat.factorization_le_iff_dvd hy0
            (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hq.ne_zero))]
          intro r
          have hr_le := (Nat.factorization_le_iff_dvd hy0
            (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hq.ne_zero))).mpr hy_dvd r
          rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ hq.ne_zero),
            Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply,
            Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hr_le ⊢
          by_cases hr2 : r = 2
          · subst hr2; simp [Nat.prime_two.factorization_self, prime_factorization_ne hq hq2.symm,
              hle2]
          · by_cases hrq : r = q
            · subst hrq; simp [hq.factorization_self, prime_factorization_ne Nat.prime_two hq2,
                hleq]
            · simp only [prime_factorization_ne Nat.prime_two hr2, prime_factorization_ne hq hrq,
                mul_zero, add_zero] at hr_le ⊢
              exact hr_le
        exact hy_notY.2 hsub
      have hadj : (powerGraph G).Adj x.1 y.1 := hxy
      rw [powerGraph_adj, mem_zpowers_iff_orderOf_dvd, mem_zpowers_iff_orderOf_dvd] at hadj
      rcases hadj.2 with hxy_dvd | hyx_dvd
      · exact hyq (hxq.trans hxy_dvd)
      · have hnx : Nat.card G ∣ orderOf x.1 :=
          hcard ▸ (hcop α₂).mul_dvd_of_dvd_of_dvd (h2_dvd_y.trans hyx_dvd) hxq
        have hx_eq : orderOf x.1 = Nat.card G :=
          Nat.dvd_antisymm (orderOf_dvd_natCard x.1) hnx
        exact x.2 (hY_eq.symm.subset (Or.inl (mem_orderSet_iff.mpr hx_eq)))
  have hb₀q : q ^ α₂ ∣ orderOf b₀ := hstay w (mem_orderSet_iff.mp ha₀ ▸ dvd_rfl)
  rw [mem_orderSet_iff.mp hb₀] at hb₀q
  have hq_one : q ^ α₂ ∣ 1 :=
    (((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow α₂ α₁).dvd_of_dvd_mul_left
      (by simpa using hb₀q)
  have hle : q ^ α₂ ≤ 1 := Nat.le_of_dvd (by decide) hq_one
  have hge : 3 ≤ q ^ α₂ := by
    calc 3 ≤ q := hq3
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ α₂ := Nat.pow_le_pow_right hq.pos (by omega)
  omega

end Helpers

/-! ### 2. Converse Direction: Structure of Non-Cyclic Minimum Cutsets and Case Analysis -/

section ConverseAnalysis

variable {G : Type*} [Group G] [Finite G] [IsCyclic G]

private lemma exists_orderOf_mem_and_isMinimumVertexCutset_externalNeighborSet
    (h2 : 2 ≤ (Nat.card G).primeFactors.card)
    (hne : (powerGraph G).vertexConnectivity ≠ (powerGraph G).cyclicVertexConnectivity) :
    ∃ x₀ : G, (orderOf x₀ = 2 ∨ orderOf x₀ = 3 ∨ orderOf x₀ = 4 ∨ orderOf x₀ = 6) ∧
      orderOf x₀ ≠ Nat.card G ∧
      (powerGraph G).IsMinimumVertexCutset
        ((powerGraph G).externalNeighborSet (generatorSet x₀)) := by
  have hne_pf : (Nat.card G).primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, hp₀⟩ := hne_pf
  have hne_top : powerGraph G ≠ ⊤ := (SimpleGraph.exists_isVertexCutset_iff_ne_top _).mp
    ⟨cyclicPrimeCutset G p₀, (isMinimalVertexCutset_cyclicPrimeCutset h2 hp₀).isVertexCutset⟩
  obtain ⟨X, hX_min⟩ := SimpleGraph.exists_isMinimumVertexCutset hne_top
  have hX_cut : (powerGraph G).IsVertexCutset X := hX_min.isVertexCutset
  have hX_minimal : (powerGraph G).IsMinimalVertexCutset X := hX_min.isMinimalVertexCutset
  have hX_not_cyc : ¬ (powerGraph G).IsCyclicVertexCutset X := fun hcyc ↦
    hne ((SimpleGraph.vertexConnectivity_eq_cyclicVertexConnectivity_iff _).mpr ⟨X, hX_min, hcyc⟩)
  have hD_sub : orderSet G (Nat.card G) ∪ orderSet G 1 ⊆ X :=
    orderSet_card_union_one_subset_of_isVertexCutset hX_cut
  obtain ⟨u, v, huv_nr⟩ := (SimpleGraph.isVertexCutset_iff_exists_not_reachable _ _).mp hX_cut
  let H := (powerGraph G).induce Xᶜ
  have hex_acyc_comp : ∃ x₀ : (Xᶜ : Set G), ∀ w : (Xᶜ : Set G), H.Reachable x₀ w →
      ¬ ∃ c : H.Walk w w, c.IsCycle := by
    by_contra hboth
    push Not at hboth
    obtain ⟨w₁, huw₁, c₁, hc₁⟩ := hboth u
    obtain ⟨w₂, hvw₂, c₂, hc₂⟩ := hboth v
    have hw₁₂_nr : ¬ H.Reachable w₁ w₂ := fun h12 ↦
      huv_nr (huw₁.trans (h12.trans hvw₂.symm))
    exact hX_not_cyc (SimpleGraph.isCyclicVertexCutset_iff_exists_cycles.mpr
      ⟨w₁, w₂, c₁, c₂, hc₁, hc₂, hw₁₂_nr⟩)
  obtain ⟨x₀, hx₀_acyc⟩ := hex_acyc_comp
  have horderSet_sub : ∀ w : (Xᶜ : Set G), H.Reachable x₀ w →
      orderSet G (orderOf w.1) ⊆ Xᶜ ∧
      (orderOf w.1 = 2 ∨ orderOf w.1 = 3 ∨ orderOf w.1 = 4 ∨ orderOf w.1 = 6) := by
    intro w hw_reach
    have hw_ne_1 : orderOf w.1 ≠ 1 := fun h ↦
      w.2 (hD_sub (Or.inr (mem_orderSet_iff.mpr h)))
    have hdisj : Disjoint (orderSet G (orderOf w.1)) X := by
      rcases SimpleGraph.subset_or_disjoint_of_isMinimalVertexCutset_of_twin_clique
          (isClique_powerGraph_orderSet (orderOf w.1))
          (fun _ hx _ hy _ hz ↦ powerGraph_adj_iff_of_mem_orderSet hx hy hz)
          hX_minimal with hsub | hdisj
      · exact absurd (hsub (mem_orderSet_iff.mpr rfl)) w.2
      · exact hdisj
    have hsub_compl : orderSet G (orderOf w.1) ⊆ Xᶜ := fun y hy hyX ↦
      Set.disjoint_left.mp hdisj hy hyX
    have htot_le2 : (orderOf w.1).totient ≤ 2 := by
      by_contra hgt
      have hcard3 : 3 ≤ (orderSet G (orderOf w.1)).encard := by
        rw [encard_orderSet_eq_totient (orderOf_dvd_natCard w.1)]
        exact_mod_cast (show 3 ≤ (orderOf w.1).totient by omega)
      exact hx₀_acyc w hw_reach
        (SimpleGraph.exists_isCycle_induce_of_isClique_three_le
          (isClique_powerGraph_orderSet (orderOf w.1)) hcard3 hsub_compl
          (u := w) (mem_orderSet_iff.mpr rfl))
    exact ⟨hsub_compl, totient_le_two_cases (orderOf_pos w.1) hw_ne_1 htot_le2⟩
  have hadj_same_ord : ∀ a b : (Xᶜ : Set G), H.Reachable x₀ a → H.Adj a b →
      orderOf b.1 = orderOf a.1 := by
    intro a b ha_reach hab
    by_contra hne_ord
    have hb_reach : H.Reachable x₀ b := ha_reach.trans hab.reachable
    obtain ⟨ha_sub, ha_cases⟩ := horderSet_sub a ha_reach
    obtain ⟨hb_sub, hb_cases⟩ := horderSet_sub b hb_reach
    have hadjG : (powerGraph G).Adj a.1 b.1 := hab
    have hdvd_or : orderOf a.1 ∣ orderOf b.1 ∨ orderOf b.1 ∣ orderOf a.1 :=
      (powerGraph_adj_iff_dvd_of_mem_orderSet (mem_orderSet_iff.mpr rfl)
        (mem_orderSet_iff.mpr rfl) (Ne.symm hne_ord)).mp hadjG
    let C : Set G := orderSet G (orderOf a.1) ∪ orderSet G (orderOf b.1)
    have hC_sub : C ⊆ Xᶜ := Set.union_subset ha_sub hb_sub
    have hC_clique : (powerGraph G).IsClique C := by
      intro p hp q hq hpq
      rcases hp with hpa | hpb <;> rcases hq with hqa | hqb
      · exact isClique_powerGraph_orderSet _ hpa hqa hpq
      · rcases hdvd_or with h1 | h2
        · exact powerGraph_adj_of_mem_orderSet_of_dvd (Ne.symm hne_ord) h1 hpa hqb
        · exact (powerGraph_adj_of_mem_orderSet_of_dvd hne_ord h2 hqb hpa).symm
      · rcases hdvd_or with h1 | h2
        · exact (powerGraph_adj_of_mem_orderSet_of_dvd (Ne.symm hne_ord) h1 hqa hpb).symm
        · exact powerGraph_adj_of_mem_orderSet_of_dvd hne_ord h2 hpb hqa
      · exact isClique_powerGraph_orderSet _ hpb hqb hpq
    have hC_encard : 3 ≤ C.encard := by
      rw [← Set.Finite.cast_ncard_eq (Set.toFinite C),
        Set.ncard_union_eq (disjoint_orderSet_of_ne (Ne.symm hne_ord)),
        ncard_orderSet_eq_totient (orderOf_dvd_natCard a.1),
        ncard_orderSet_eq_totient (orderOf_dvd_natCard b.1)]
      have h3 : 3 ≤ (orderOf a.1).totient + (orderOf b.1).totient := by
        rcases ha_cases with ha | ha | ha | ha <;>
        rcases hb_cases with hb | hb | hb | hb <;>
        first | exact absurd (hb.trans ha.symm) hne_ord | (rw [ha, hb]; decide)
      exact_mod_cast h3
    exact hx₀_acyc a ha_reach
      (SimpleGraph.exists_isCycle_induce_of_isClique_three_le hC_clique hC_encard hC_sub
        (u := a) (Or.inl (mem_orderSet_iff.mpr rfl)))
  have hwalk_same_ord : ∀ {a b : (Xᶜ : Set G)}, H.Walk a b → H.Reachable x₀ a →
      orderOf b.1 = orderOf a.1 := by
    intro a b walk
    induction walk with
    | nil => intro _; rfl
    | @cons p q r hpq walk' ih =>
      intro hp_reach
      have hqp : orderOf q.1 = orderOf p.1 := hadj_same_ord p q hp_reach hpq
      exact (ih (hp_reach.trans hpq.reachable)).trans hqp
  obtain ⟨hx₀_sub, hx₀_cases⟩ := horderSet_sub x₀ .rfl
  have hx₀_ne_n : orderOf x₀.1 ≠ Nat.card G := fun h ↦
    x₀.2 (hD_sub (Or.inl (mem_orderSet_iff.mpr h)))
  have hN_sub_X : (powerGraph G).externalNeighborSet (generatorSet x₀.1) ⊆ X := by
    intro z hz
    obtain ⟨hz_notGen, y, hy_gen, hyz⟩ := ((powerGraph G).mem_externalNeighborSet_iff).mp hz
    by_contra hz_notX
    have hy_ord : orderOf y = orderOf x₀.1 := by
      rw [generatorSet_eq_orderSet x₀.1, mem_orderSet_iff] at hy_gen; exact hy_gen
    have hy_notX : y ∉ X := hx₀_sub (mem_orderSet_iff.mpr hy_ord)
    have hreach_y : H.Reachable x₀ ⟨y, hy_notX⟩ :=
      reachable_induce_of_orderOf_dvd (a := x₀) (b := ⟨y, hy_notX⟩) (hy_ord ▸ dvd_rfl)
    have hreach_z : H.Reachable x₀ ⟨z, hz_notX⟩ :=
      hreach_y.trans (SimpleGraph.Adj.reachable (show H.Adj ⟨y, hy_notX⟩ ⟨z, hz_notX⟩ from hyz))
    obtain ⟨w⟩ := hreach_z
    have hz_ord : orderOf z = orderOf x₀.1 := hwalk_same_ord w .rfl
    exact hz_notGen (by rw [generatorSet_eq_orderSet x₀.1, mem_orderSet_iff]; exact hz_ord)
  have hN_cut : (powerGraph G).IsVertexCutset
      ((powerGraph G).externalNeighborSet (generatorSet x₀.1)) := by
    rcases hx₀_cases with h2' | h3' | h4' | h6'
    · exact isVertexCutset_externalNeighborSet_prime_pow (β := 1) h2 Nat.prime_two (by decide)
        (by simpa using h2')
    · exact isVertexCutset_externalNeighborSet_prime_pow (β := 1) h2 Nat.prime_three (by decide)
        (by simpa using h3')
    · exact isVertexCutset_externalNeighborSet_prime_pow (β := 2) h2 Nat.prime_two (by decide)
        (by simpa using h4')
    · exact isVertexCutset_externalNeighborSet_orderOf_six (fun hn6 ↦ hx₀_ne_n (h6'.trans hn6.symm))
        h6'
  have hN_eq_X : (powerGraph G).externalNeighborSet (generatorSet x₀.1) = X :=
    ((SimpleGraph.isMinimalVertexCutset_iff _ _).mp hX_minimal).2 _ hN_sub_X hN_cut
  exact ⟨x₀.1, hx₀_cases, hx₀_ne_n, hN_eq_X.symm ▸ hX_min⟩

private lemma case_six_subcase_4b_ineq {A B m' : ℕ} (hm' : 5 ≤ m')
    (hAB : (4 ≤ A ∧ 1 ≤ B) ∨ (2 ≤ A ∧ 3 ≤ B)) :
    A * B + A * B * m' < 2 + (A - 1) * (3 * B - 1) * m' := by
  have hA1 : 1 ≤ A := by omega
  have h3B1 : 1 ≤ 3 * B := by omega
  zify [hA1, h3B1]
  rcases hAB with ⟨hA4, hB1⟩ | ⟨hA2, hB3⟩
  · have hdiff : 0 ≤ ((A : ℤ) - 1) * (3 * (B : ℤ) - 1) - (A : ℤ) * (B : ℤ) := by nlinarith
    have hmul : 5 * (((A : ℤ) - 1) * (3 * (B : ℤ) - 1) - (A : ℤ) * (B : ℤ)) ≤
        (((A : ℤ) - 1) * (3 * (B : ℤ) - 1) - (A : ℤ) * (B : ℤ)) * (m' : ℤ) := by nlinarith
    nlinarith
  · have hdiff : 0 ≤ ((A : ℤ) - 1) * (3 * (B : ℤ) - 1) - (A : ℤ) * (B : ℤ) := by nlinarith
    have hmul : 5 * (((A : ℤ) - 1) * (3 * (B : ℤ) - 1) - (A : ℤ) * (B : ℤ)) ≤
        (((A : ℤ) - 1) * (3 * (B : ℤ) - 1) - (A : ℤ) * (B : ℤ)) * (m' : ℤ) := by nlinarith
    nlinarith

private lemma converse_case_six (h2 : 2 ≤ (Nat.card G).primeFactors.card) {x₀ : G}
    (hx₀ : orderOf x₀ = 6)
    (hmin : (powerGraph G).IsMinimumVertexCutset
      ((powerGraph G).externalNeighborSet (generatorSet x₀))) :
    ∃ p k : ℕ, p.Prime ∧ 5 ≤ p ∧ 1 ≤ k ∧ Nat.card G = 6 * p ^ k := by
  set n := Nat.card G
  set α₁ := n.factorization 2
  set α₂ := n.factorization 3
  set m' := n / (2 ^ α₁ * 3 ^ α₂)
  set S₆ := (powerGraph G).externalNeighborSet (generatorSet x₀)
  have hn_pos : 0 < n := Nat.card_pos
  have hn0 : n ≠ 0 := hn_pos.ne'
  have h6 : 6 ∣ n := hx₀ ▸ orderOf_dvd_natCard x₀
  have h2_dvd : 2 ∣ n := (by decide : 2 ∣ 6).trans h6
  have h3_dvd : 3 ∣ n := (by decide : 3 ∣ 6).trans h6
  have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd, hn0⟩
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd, hn0⟩
  have hα₁ : 1 ≤ α₁ := Nat.prime_two.factorization_pos_of_dvd hn0 h2_dvd
  have hα₂ : 1 ≤ α₂ := Nat.prime_three.factorization_pos_of_dvd hn0 h3_dvd
  have hcop23 : (2 ^ α₁).Coprime (3 ^ α₂) := (by decide : (2 : ℕ).Coprime 3).pow α₁ α₂
  have h23_dvd : 2 ^ α₁ * 3 ^ α₂ ∣ n :=
    hcop23.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n 2) (Nat.ordProj_dvd n 3)
  have hmul_n : 2 ^ α₁ * 3 ^ α₂ * m' = n := Nat.mul_div_cancel' h23_dvd
  have hS₆_ncard : S₆.ncard = 2 + (2 ^ α₁ - 1) * (3 ^ α₂ - 1) * m' :=
    ncard_externalNeighborSet_orderOf_six hx₀
  have hle_cut : ∀ T : Set G, (powerGraph G).IsVertexCutset T → S₆.ncard ≤ T.ncard := by
    intro T hT
    have h1 := ((SimpleGraph.isMinimumVertexCutset_iff _ _).mp hmin).2 T hT
    rw [← Set.Finite.cast_ncard_eq (Set.toFinite S₆), ← Set.Finite.cast_ncard_eq (Set.toFinite T),
      Nat.cast_le] at h1
    exact h1
  have hle_alpha : S₆.ncard ≤ cyclicAlpha n := by
    have h1 : S₆.encard ≤ cyclicAlpha n :=
      hmin.encard_eq_vertexConnectivity ▸ vertexConnectivity_powerGraph_le_cyclicAlpha h2
    rw [← Set.Finite.cast_ncard_eq (Set.toFinite S₆), Nat.cast_le] at h1
    exact h1
  by_cases hcard2 : n.primeFactors.card = 2
  · exfalso
    have hpf_eq : n.primeFactors = {2, 3} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hcard2, Finset.card_pair (by decide)])).symm
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption
    have hn_eq : n = 2 ^ α₁ * 3 ^ α₂ := by
      have hprod : ∏ r ∈ n.primeFactors, r ^ (n.factorization r) = n := by
        simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
      rw [hpf_eq, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)] at hprod
      exact hprod.symm
    have hm'_eq : m' = 1 := by
      have hpos : 0 < 2 ^ α₁ * 3 ^ α₂ := Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)
      exact Nat.eq_of_mul_eq_mul_left hpos (by rw [hmul_n, hn_eq, mul_one])
    obtain ⟨y, hy⟩ := orderSet_nonempty_of_dvd (G := G) (Nat.ordProj_dvd n 2)
    have hy_ord : orderOf y = 2 ^ α₁ := mem_orderSet_iff.mp hy
    have hT_cut := isVertexCutset_externalNeighborSet_prime_pow h2 Nat.prime_two hα₁ hy_ord
    have hT_ncard : ((powerGraph G).externalNeighborSet (generatorSet y)).ncard =
        2 ^ (α₁ - 1) * 3 ^ α₂ := by
      rw [ncard_externalNeighborSet_two_pow hα₁ hy_ord]
      have hdiv : n / 2 ^ α₁ = 3 ^ α₂ := by
        rw [hn_eq, Nat.mul_div_cancel_left _ (pow_pos (by decide) _)]
      have h2pow : 2 ^ α₁ = 2 * 2 ^ (α₁ - 1) := by
        conv_lhs => rw [show α₁ = (α₁ - 1) + 1 by omega, pow_succ']
      rw [hdiv, show 2 ^ α₁ - 2 ^ (α₁ - 1) = 2 ^ (α₁ - 1) by omega]
    have hle := hle_cut _ hT_cut
    rw [hS₆_ncard, hm'_eq, mul_one, hT_ncard] at hle
    have h2pow : 2 ^ α₁ = 2 * 2 ^ (α₁ - 1) := by
      conv_lhs => rw [show α₁ = (α₁ - 1) + 1 by omega, pow_succ']
    have hA : 1 ≤ 2 ^ (α₁ - 1) := Nat.one_le_pow _ _ (by decide)
    have hB : 3 ≤ 3 ^ α₂ := by
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ α₂ := Nat.pow_le_pow_right (by decide) hα₂
    have h2ge1 : 1 ≤ 2 ^ α₁ := Nat.one_le_pow _ _ (by decide)
    have h3ge1 : 1 ≤ 3 ^ α₂ := Nat.one_le_pow _ _ (by decide)
    zify [h2ge1, h3ge1] at hle
    have h2z : ((2 ^ α₁ : ℕ) : ℤ) = 2 * ((2 ^ (α₁ - 1) : ℕ) : ℤ) := by exact_mod_cast h2pow
    nlinarith
  · have h3 : 3 ≤ n.primeFactors.card := by omega
    by_cases hgt1 : 2 ≤ α₁ ∨ 2 ≤ α₂
    · exfalso
      obtain ⟨y, hy⟩ := orderSet_nonempty_of_dvd (G := G) h23_dvd
      have hy_ord : orderOf y = 2 ^ α₁ * 3 ^ α₂ := mem_orderSet_iff.mp hy
      have hT_cut := isVertexCutset_externalNeighborSet_two_pow_mul_three_pow h6 h3 hy_ord
      have htot23 : (2 ^ α₁ * 3 ^ α₂).totient = 2 ^ α₁ * 3 ^ (α₂ - 1) := by
        have h2p : 2 ^ (α₁ - 1) * 2 = 2 ^ α₁ := by
          rw [← pow_succ, show α₁ - 1 + 1 = α₁ by omega]
        rw [Nat.totient_mul hcop23, Nat.totient_prime_pow Nat.prime_two hα₁,
          Nat.totient_prime_pow Nat.prime_three hα₂]
        calc 2 ^ (α₁ - 1) * (2 - 1) * (3 ^ (α₂ - 1) * (3 - 1))
            = (2 ^ (α₁ - 1) * 2) * 3 ^ (α₂ - 1) := by ring
          _ = 2 ^ α₁ * 3 ^ (α₂ - 1) := by rw [h2p]
      have hT_ncard : ((powerGraph G).externalNeighborSet (generatorSet y)).ncard =
          2 ^ α₁ * 3 ^ (α₂ - 1) + 2 ^ α₁ * 3 ^ (α₂ - 1) * m' := by
        rw [ncard_externalNeighborSet_two_pow_mul_three_pow h6 hy_ord, htot23]
      have herase : ((n.primeFactors.erase 2).erase 3).Nonempty := by
        rw [← Finset.card_pos,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide, h3_mem⟩),
          Finset.card_erase_of_mem h2_mem]
        omega
      obtain ⟨q, hq⟩ := herase
      have hq3 : q ≠ 3 := Finset.ne_of_mem_erase hq
      have hq2 : q ≠ 2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
      obtain ⟨hq_prime, hq_dvd, -⟩ :=
        Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
      have hq5 : 5 ≤ q := by
        have := hq_prime.two_le
        have hq4 : q ≠ 4 := fun h4 ↦ by subst h4; exact absurd hq_prime (by decide)
        omega
      have hcop_q : q.Coprime (2 ^ α₁ * 3 ^ α₂) :=
        (((Nat.coprime_primes hq_prime Nat.prime_two).mpr hq2).pow_right α₁).mul_right
          (((Nat.coprime_primes hq_prime Nat.prime_three).mpr hq3).pow_right α₂)
      have hq_m' : q ∣ m' := hcop_q.dvd_of_dvd_mul_left (hmul_n.symm ▸ hq_dvd)
      have hm'_pos : 0 < m' :=
        Nat.div_pos (Nat.le_of_dvd hn_pos h23_dvd)
          (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
      have hm'_ge5 : 5 ≤ m' := hq5.trans (Nat.le_of_dvd hm'_pos hq_m')
      have hle := hle_cut _ hT_cut
      rw [hS₆_ncard, hT_ncard] at hle
      have h3pow : 3 ^ α₂ = 3 * 3 ^ (α₂ - 1) := by
        conv_lhs => rw [show α₂ = (α₂ - 1) + 1 by omega, pow_succ']
      rw [h3pow] at hle
      have hlt : 2 ^ α₁ * 3 ^ (α₂ - 1) + 2 ^ α₁ * 3 ^ (α₂ - 1) * m' <
          2 + (2 ^ α₁ - 1) * (3 * 3 ^ (α₂ - 1) - 1) * m' := by
        refine case_six_subcase_4b_ineq hm'_ge5 ?_
        rcases hgt1 with hα₁_2 | hα₂_2
        · left
          refine ⟨?_, Nat.one_le_pow _ _ (by decide)⟩
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ α₁ := Nat.pow_le_pow_right (by decide) hα₁_2
        · right
          refine ⟨?_, ?_⟩
          · calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ α₁ := Nat.pow_le_pow_right (by decide) hα₁
          · calc 3 = 3 ^ 1 := by decide
              _ ≤ 3 ^ (α₂ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · push Not at hgt1
      have hα₁_eq : α₁ = 1 := by omega
      have hα₂_eq : α₂ = 1 := by omega
      have h6m' : 6 * m' = n := by
        simpa [hα₁_eq, hα₂_eq] using hmul_n
      have hS₆_eq : S₆.ncard = 2 + 2 * m' := by
        rw [hS₆_ncard, hα₁_eq, hα₂_eq]
        ring
      by_cases hcard4 : 4 ≤ n.primeFactors.card
      · exfalso
        have hne_pf : n.primeFactors.Nonempty := ⟨2, h2_mem⟩
        set pr := n.primeFactors.max' hne_pf
        have hpr_mem : pr ∈ n.primeFactors := Finset.max'_mem _ hne_pf
        obtain ⟨hpr_prime, hpr_dvd, -⟩ := Nat.mem_primeFactors.mp hpr_mem
        have hαr : 1 ≤ n.factorization pr := hpr_prime.factorization_pos_of_dvd hn0 hpr_dvd
        have herase23 : ((n.primeFactors.erase 2).erase 3).card ≥ 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide, h3_mem⟩),
            Finset.card_erase_of_mem h2_mem]
          omega
        obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (show 0 < ((n.primeFactors.erase 2).erase 3).card by
          omega)
        have hr₀_3 : r₀ ≠ 3 := Finset.ne_of_mem_erase hr₀
        have hr₀_2 : r₀ ≠ 2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr₀)
        have hr₀_mem : r₀ ∈ n.primeFactors :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr₀)
        have hr₀_prime : r₀.Prime := (Nat.mem_primeFactors.mp hr₀_mem).1
        have hr₀_5 : 5 ≤ r₀ := by
          have := hr₀_prime.two_le
          have hr₀_4 : r₀ ≠ 4 := fun h4 ↦ by subst h4; exact absurd hr₀_prime (by decide)
          omega
        have hpr_ge5 : 5 ≤ pr := hr₀_5.trans (Finset.le_max' _ r₀ hr₀_mem)
        have hpr_in23 : pr ∈ (n.primeFactors.erase 2).erase 3 :=
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hpr_mem⟩⟩
        have herase_pr : (((n.primeFactors.erase 2).erase 3).erase pr).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hpr_in23]
          omega
        obtain ⟨q, hq⟩ := herase_pr
        have hq_ne_pr : q ≠ pr := Finset.ne_of_mem_erase hq
        have hq_23 : q ∈ (n.primeFactors.erase 2).erase 3 := Finset.mem_of_mem_erase hq
        have hq3 : q ≠ 3 := Finset.ne_of_mem_erase hq_23
        have hq2 : q ≠ 2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq_23)
        have hq_mem : q ∈ n.primeFactors :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq_23)
        obtain ⟨hq_prime, hq_dvd, -⟩ := Nat.mem_primeFactors.mp hq_mem
        have hq_lt_pr : q < pr := lt_of_le_of_ne (Finset.le_max' _ q hq_mem) hq_ne_pr
        have hq_odd : q % 2 = 1 := Nat.Prime.eq_two_or_odd hq_prime |>.resolve_left hq2
        have hpr_odd : pr % 2 = 1 := Nat.Prime.eq_two_or_odd hpr_prime |>.resolve_left (by omega)
        have hq_le_pr2 : q ≤ pr - 2 := by omega
        have hcop_pr6 : (pr ^ (n.factorization pr)).Coprime 6 := by
          have h1 : pr.Coprime 2 := (Nat.coprime_primes hpr_prime Nat.prime_two).mpr (by omega)
          have h2' : pr.Coprime 3 := (Nat.coprime_primes hpr_prime Nat.prime_three).mpr (by omega)
          exact ((by decide : 6 = 2 * 3) ▸ h1.mul_right h2').pow_left _
        have hpr_dvd_m' : pr ^ (n.factorization pr) ∣ m' :=
          hcop_pr6.dvd_of_dvd_mul_left (h6m'.symm ▸ Nat.ordProj_dvd n pr)
        set m₀ := m' / pr ^ (n.factorization pr)
        have hm'_eq : pr ^ (n.factorization pr) * m₀ = m' := Nat.mul_div_cancel' hpr_dvd_m'
        have hn_div_pr : n / pr ^ (n.factorization pr) = 6 * m₀ := by
          have heq : pr ^ (n.factorization pr) * (6 * m₀) = n := by
            calc pr ^ (n.factorization pr) * (6 * m₀)
                = 6 * (pr ^ (n.factorization pr) * m₀) := by ring
              _ = 6 * m' := by rw [hm'_eq]
              _ = n := h6m'
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hpr_prime.pos _)
            ((Nat.mul_div_cancel' (Nat.ordProj_dvd n pr)).trans heq.symm)
        have hcop_6m₀ : (6 : ℕ).Coprime m₀ := by
          have hm₀_dvd_m' : m₀ ∣ m' := Nat.div_dvd_of_dvd hpr_dvd_m'
          have h2_nm' : ¬ 2 ∣ m' := fun h2m' ↦ by
            have h4 : 2 ^ 2 ∣ n := by
              rw [← h6m']
              obtain ⟨t, ht⟩ := h2m'
              exact ⟨3 * t, by rw [ht]; ring⟩
            have hge2 := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h4
            omega
          have h3_nm' : ¬ 3 ∣ m' := fun h3m' ↦ by
            have h9 : 3 ^ 2 ∣ n := by
              rw [← h6m']
              obtain ⟨t, ht⟩ := h3m'
              exact ⟨2 * t, by rw [ht]; ring⟩
            have hge2 := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h9
            omega
          have h2_nm₀ : ¬ 2 ∣ m₀ := fun h ↦ h2_nm' (h.trans hm₀_dvd_m')
          have h3_nm₀ : ¬ 3 ∣ m₀ := fun h ↦ h3_nm' (h.trans hm₀_dvd_m')
          exact (by decide : 6 = 2 * 3) ▸
            (Nat.prime_two.coprime_iff_not_dvd.mpr h2_nm₀).mul_left
              (Nat.prime_three.coprime_iff_not_dvd.mpr h3_nm₀)
        have hq_m₀ : q ∣ m₀ := by
          have hcop_q6 : q.Coprime 6 := (by decide : 6 = 2 * 3) ▸
            ((Nat.coprime_primes hq_prime Nat.prime_two).mpr hq2).mul_right
              ((Nat.coprime_primes hq_prime Nat.prime_three).mpr hq3)
          have hcop_qpr : q.Coprime (pr ^ (n.factorization pr)) :=
            ((Nat.coprime_primes hq_prime hpr_prime).mpr hq_ne_pr).pow_right _
          have hq_m' : q ∣ m' := hcop_q6.dvd_of_dvd_mul_left (h6m'.symm ▸ hq_dvd)
          exact hcop_qpr.dvd_of_dvd_mul_left (hm'_eq.symm ▸ hq_m')
        have hq_ineq : q * m₀.totient ≤ (q - 1) * m₀ :=
          mul_totient_le_pred_mul_of_prime_dvd hq_prime hq_m₀
        have hm₀_tot_le : m₀.totient ≤ m₀ := Nat.totient_le m₀
        have hdiff_ge : m₀ ≤ (pr - 2) * (m₀ - m₀.totient) := by
          have h1 : m₀ ≤ q * (m₀ - m₀.totient) := by
            zify [hm₀_tot_le, hq_prime.pos] at hq_ineq ⊢
            linarith
          exact h1.trans (Nat.mul_le_mul_right _ hq_le_pr2)
        have hinner : 6 * m₀ + (pr - 2) * (2 * m₀.totient) ≤ 2 * pr * m₀ := by
          zify [hm₀_tot_le, show 2 ≤ pr by omega] at hdiff_ge ⊢
          nlinarith
        have halpha_eq : cyclicAlpha n =
            pr ^ (n.factorization pr - 1) * (6 * m₀ + (pr - 2) * (2 * m₀.totient)) := by
          rw [cyclicAlpha_eq_of_nonempty hne_pf, cyclicPrimeCutsetSize_eq_mul_add hpr_mem,
            hn_div_pr, Nat.totient_mul hcop_6m₀, show (6 : ℕ).totient = 2 by decide]
        have hpr_pow : pr ^ (n.factorization pr) = pr ^ (n.factorization pr - 1) * pr := by
          conv_lhs => rw [show n.factorization pr = (n.factorization pr - 1) + 1 by omega, pow_succ]
        have hS₆_rewrite : S₆.ncard = 2 + pr ^ (n.factorization pr - 1) * (2 * pr * m₀) := by
          rw [hS₆_eq, ← hm'_eq, hpr_pow]
          ring
        rw [hS₆_rewrite, halpha_eq] at hle_alpha
        have hmul_le := Nat.mul_le_mul_left (pr ^ (n.factorization pr - 1)) hinner
        omega
      · have hcard3 : n.primeFactors.card = 3 := by omega
        have herase_card : ((n.primeFactors.erase 2).erase 3).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide, h3_mem⟩),
            Finset.card_erase_of_mem h2_mem, hcard3]
        obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp herase_card
        have hp_mem_er : p ∈ (n.primeFactors.erase 2).erase 3 := by rw [hp_eq]; simp
        have hp3 : p ≠ 3 := Finset.ne_of_mem_erase hp_mem_er
        have hp2 : p ≠ 2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp_mem_er)
        have hp_mem : p ∈ n.primeFactors :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp_mem_er)
        obtain ⟨hp_prime, hp_dvd, -⟩ := Nat.mem_primeFactors.mp hp_mem
        have hp5 : 5 ≤ p := by
          have := hp_prime.two_le
          have hp4 : p ≠ 4 := fun h4 ↦ by subst h4; exact absurd hp_prime (by decide)
          omega
        have hk : 1 ≤ n.factorization p := hp_prime.factorization_pos_of_dvd hn0 hp_dvd
        have hpf_eq : n.primeFactors = {2, 3, p} := by
          ext r
          by_cases hr2 : r = 2
          · subst hr2; simp [h2_mem]
          · by_cases hr3 : r = 3
            · subst hr3; simp [h3_mem]
            · have : r ∈ n.primeFactors ↔ r ∈ (n.primeFactors.erase 2).erase 3 := by
                simp [hr2, hr3]
              rw [this, hp_eq]
              simp [hr2, hr3]
        have hprod : ∏ r ∈ n.primeFactors, r ^ (n.factorization r) = n := by
          simpa [Finsupp.prod, Nat.support_factorization] using
            Nat.prod_factorization_pow_eq_self hn0
        rw [hpf_eq, Finset.prod_insert (by simp [hp2.symm]),
          Finset.prod_pair hp3.symm] at hprod
        change 2 ^ α₁ * (3 ^ α₂ * p ^ n.factorization p) = n at hprod
        rw [hα₁_eq, hα₂_eq] at hprod
        refine ⟨p, n.factorization p, hp_prime, hp5, hk, ?_⟩
        calc n = 2 ^ 1 * (3 ^ 1 * p ^ n.factorization p) := hprod.symm
          _ = 6 * p ^ n.factorization p := by ring

private lemma converse_of_vertexConnectivity_ne_cyclicVertexConnectivity
    (h2 : 2 ≤ (Nat.card G).primeFactors.card)
    (hne : (powerGraph G).vertexConnectivity ≠ (powerGraph G).cyclicVertexConnectivity) :
    (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ ≤ 3 ∧ Nat.card G = p₁ * p₂) ∨
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ Nat.card G = 4 * p) ∨
    (∃ p k : ℕ, p.Prime ∧ 5 ≤ p ∧ 1 ≤ k ∧ Nat.card G = 6 * p ^ k) := by
  obtain ⟨x₀, hx₀_cases, -, hmin⟩ :=
    exists_orderOf_mem_and_isMinimumVertexCutset_externalNeighborSet h2 hne
  have hn0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  rcases hx₀_cases with hx2 | hx3 | hx4 | hx6
  · have h2_mem : 2 ∈ (Nat.card G).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hx2 ▸ orderOf_dvd_natCard x₀, hn0⟩
    obtain ⟨hα₁, hcard2, -⟩ :=
      (isMinimumVertexCutset_externalNeighborSet_prime_pow_iff (β := 1) h2 h2_mem (by decide)
        (by simpa using hx2)).mp hmin
    obtain ⟨q, hq, hq2, -, -, -, hα₂, hcard⟩ :=
      exists_other_prime_of_primeFactors_card_two hcard2 h2_mem
    rw [← hα₁] at hcard
    by_cases hα₂_ge2 : 2 ≤ (Nat.card G).factorization q
    · exfalso
      have hY_min := isMinimumVertexCutset_cyclicPrimeCutset_of_two_primes (G := G)
        Nat.prime_two hq hq2.symm (by decide) hα₂ hcard
      have hY_cyc := isCyclicVertexCutset_cyclicPrimeCutset_of_two_pow_mul_odd_prime_pow
        hq hq2 (by decide) hα₂_ge2 hcard
      exact hne ((SimpleGraph.vertexConnectivity_eq_cyclicVertexConnectivity_iff _).mpr
        ⟨cyclicPrimeCutset G 2, hY_min, hY_cyc⟩)
    · have hα₂_eq : (Nat.card G).factorization q = 1 := by omega
      left
      refine ⟨2, q, Nat.prime_two, hq, ?_, by decide, ?_⟩
      · have := hq.two_le; omega
      · simpa [hα₂_eq] using hcard
  · have h3_mem : 3 ∈ (Nat.card G).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hx3 ▸ orderOf_dvd_natCard x₀, hn0⟩
    obtain ⟨hα, hcard2, h3_or⟩ :=
      (isMinimumVertexCutset_externalNeighborSet_prime_pow_iff (β := 1) h2 h3_mem (by decide)
        (by simpa using hx3)).mp hmin
    have hq_prime : (Nat.card G / 3 ^ ((Nat.card G).factorization 3)).Prime :=
      h3_or.resolve_left (by decide)
    set q := Nat.card G / 3 ^ ((Nat.card G).factorization 3)
    have hq_ne3 : q ≠ 3 := fun hq3 ↦
      Nat.not_dvd_ordCompl Nat.prime_three hn0 hq3.symm.dvd
    have hcard : Nat.card G = 3 * q := by
      have h1 := (Nat.mul_div_cancel' (Nat.ordProj_dvd (Nat.card G) 3)).symm
      simpa [← hα, q] using h1
    left
    by_cases hq2 : q = 2
    · exact ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, by decide, by rw [hcard, hq2]⟩
    · refine ⟨3, q, Nat.prime_three, hq_prime, ?_, by decide, hcard⟩
      have := hq_prime.two_le; omega
  · have h2_mem : 2 ∈ (Nat.card G).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
        (by decide : 2 ∣ 4).trans (hx4 ▸ orderOf_dvd_natCard x₀), hn0⟩
    obtain ⟨hα₁, hcard2, -⟩ :=
      (isMinimumVertexCutset_externalNeighborSet_prime_pow_iff (β := 2) h2 h2_mem (by decide)
        (by simpa using hx4)).mp hmin
    obtain ⟨q, hq, hq2, -, -, -, hα₂, hcard⟩ :=
      exists_other_prime_of_primeFactors_card_two hcard2 h2_mem
    rw [← hα₁] at hcard
    by_cases hα₂_ge2 : 2 ≤ (Nat.card G).factorization q
    · exfalso
      have hY_min := isMinimumVertexCutset_cyclicPrimeCutset_of_two_primes (G := G)
        Nat.prime_two hq hq2.symm (by decide) hα₂ hcard
      have hY_cyc := isCyclicVertexCutset_cyclicPrimeCutset_of_two_pow_mul_odd_prime_pow
        hq hq2 (by decide) hα₂_ge2 hcard
      exact hne ((SimpleGraph.vertexConnectivity_eq_cyclicVertexConnectivity_iff _).mpr
        ⟨cyclicPrimeCutset G 2, hY_min, hY_cyc⟩)
    · have hα₂_eq : (Nat.card G).factorization q = 1 := by omega
      right; left
      refine ⟨q, hq, hq2, ?_⟩
      simpa [hα₂_eq] using hcard
  · exact Or.inr (Or.inr (converse_case_six h2 hx6 hmin))

end ConverseAnalysis

/-! ### 3. Repaired Theorem 2.10 and Concrete Witnesses -/

section MainTheoremsAndWitnesses

/-- Complete characterization of when the vertex connectivity and cyclic vertex connectivity of
`Group.powerGraph G` coincide for a finite cyclic group `G`: equality holds if and only if
1. `Nat.card G` has at least two distinct prime factors,
2. `Nat.card G ≠ p₁ * p₂` for any primes `p₁ < p₂` with `p₁ ≤ 3`,
3. `Nat.card G ≠ 4 * p` for any odd prime `p`, and
4. `Nat.card G ≠ 6 * p ^ k` for any prime `p ≥ 5` and `k ≥ 1`. -/
theorem vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_iff_of_isCyclic
    {G : Type*} [Group G] [Finite G] [IsCyclic G] :
    (powerGraph G).vertexConnectivity = (powerGraph G).cyclicVertexConnectivity ↔
      2 ≤ (Nat.card G).primeFactors.card ∧
      (∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → p₁ < p₂ → p₁ ≤ 3 → Nat.card G ≠ p₁ * p₂) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → Nat.card G ≠ 4 * p) ∧
      (∀ p k : ℕ, p.Prime → 5 ≤ p → 1 ≤ k → Nat.card G ≠ 6 * p ^ k) := by
  constructor
  · intro heq
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hlt
      exact vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_of_lem3
        (Or.inl (by omega)) heq
    · intro p₁ p₂ hp₁ hp₂ hlt hle3 hcard
      exact vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_of_lem3
        (Or.inr (Or.inl ⟨p₁, p₂, hp₁, hp₂, hlt, hle3, hcard⟩)) heq
    · intro p hp hp2 hcard
      exact vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_of_lem3
        (Or.inr (Or.inr ⟨p, hp, hp2, hcard⟩)) heq
    · intro p k hp hp5 hk hcard
      exact vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_six_mul_prime_pow
        hp hp5 hk hcard heq
  · rintro ⟨h2, hno_pq, hno_4p, hno_6pk⟩
    by_contra hne
    rcases converse_of_vertexConnectivity_ne_cyclicVertexConnectivity h2 hne with
        ⟨p₁, p₂, hp₁, hp₂, hlt, hle3, hcard⟩ | ⟨p, hp, hp2, hcard⟩ | ⟨p, k, hp, hp5, hk, hcard⟩
    · exact hno_pq p₁ p₂ hp₁ hp₂ hlt hle3 hcard
    · exact hno_4p p hp hp2 hcard
    · exact hno_6pk p k hp hp5 hk hcard

/-- Specialization of `vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_iff_of_isCyclic`
to `Multiplicative (ZMod n)` for `0 < n`. -/
theorem vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_zmod_iff {n : ℕ} (hn : 0 < n) :
    (powerGraph (Multiplicative (ZMod n))).vertexConnectivity =
      (powerGraph (Multiplicative (ZMod n))).cyclicVertexConnectivity ↔
      2 ≤ n.primeFactors.card ∧
      (∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → p₁ < p₂ → p₁ ≤ 3 → n ≠ p₁ * p₂) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → n ≠ 4 * p) ∧
      (∀ p k : ℕ, p.Prime → 5 ≤ p → 1 ≤ k → n ≠ 6 * p ^ k) := by
  have : NeZero n := ⟨hn.ne'⟩
  have : Finite (Multiplicative (ZMod n)) := finite_multiplicative_zmod n
  have : IsCyclic (Multiplicative (ZMod n)) := isCyclic_multiplicative_zmod n
  simpa [natCard_multiplicative_zmod] using
    vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_iff_of_isCyclic
      (G := Multiplicative (ZMod n))

/-- Concrete witness on `C_18`: `Group.powerGraph (Multiplicative (ZMod 18))` satisfies
`vertexConnectivity = cyclicVertexConnectivity`. -/
theorem vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_zmod_eighteen :
    (powerGraph (Multiplicative (ZMod 18))).vertexConnectivity =
      (powerGraph (Multiplicative (ZMod 18))).cyclicVertexConnectivity := by
  rw [vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_zmod_iff (by decide)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsub : ({2, 3} : Finset ℕ) ⊆ (18 : ℕ).primeFactors := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> exact Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
    exact (Finset.card_pair (by decide : (2 : ℕ) ≠ 3)).symm.le.trans (Finset.card_le_card hsub)
  · intro p₁ p₂ hp₁ hp₂ hlt hle3 h18
    have := hp₁.two_le
    interval_cases p₁
    · have : p₂ = 9 := by omega
      subst this; exact absurd hp₂ (by decide)
    · have : p₂ = 6 := by omega
      subst this; exact absurd hp₂ (by decide)
  · intro p _ _ h18; omega
  · intro p k hp hp5 hk h18
    have hpk : 5 ≤ p ^ k := by
      calc 5 ≤ p := hp5
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    omega

/-- Concrete exact vertex connectivity on `C_20`:
`(Group.powerGraph (Multiplicative (ZMod 20))).vertexConnectivity = 10`. -/
theorem vertexConnectivity_powerGraph_zmod_twenty :
    (powerGraph (Multiplicative (ZMod 20))).vertexConnectivity = 10 := by
  have : Finite (Multiplicative (ZMod 20)) := finite_multiplicative_zmod 20
  have : IsCyclic (Multiplicative (ZMod 20)) := isCyclic_multiplicative_zmod 20
  have h := vertexConnectivity_powerGraph_four_mul_prime
    (G := Multiplicative (ZMod 20)) (p := 5) (by decide) (by decide) natCard_multiplicative_zmod
  have htot : (4 * 5 : ℕ).totient + 2 = 10 := by decide
  rw [h, htot]
  rfl

/-- Concrete exact cyclic vertex connectivity on `C_20`:
`(Group.powerGraph (Multiplicative (ZMod 20))).cyclicVertexConnectivity = 13`. -/
theorem cyclicVertexConnectivity_powerGraph_zmod_twenty :
    (powerGraph (Multiplicative (ZMod 20))).cyclicVertexConnectivity = 13 := by
  have : Finite (Multiplicative (ZMod 20)) := finite_multiplicative_zmod 20
  have : IsCyclic (Multiplicative (ZMod 20)) := isCyclic_multiplicative_zmod 20
  have h := cyclicVertexConnectivity_powerGraph_four_mul_prime
    (G := Multiplicative (ZMod 20)) (p := 5) (by decide) (by decide) natCard_multiplicative_zmod
  have htot : (4 * 5 : ℕ).totient + 5 = 13 := by decide
  rw [h, htot]
  rfl

/-- Concrete witness on `C_20`: `Group.powerGraph (Multiplicative (ZMod 20))` has unequal
vertex connectivity (`10`) and cyclic vertex connectivity (`13`). -/
theorem vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_zmod_twenty :
    (powerGraph (Multiplicative (ZMod 20))).vertexConnectivity ≠
      (powerGraph (Multiplicative (ZMod 20))).cyclicVertexConnectivity := by
  rw [vertexConnectivity_powerGraph_zmod_twenty, cyclicVertexConnectivity_powerGraph_zmod_twenty]
  decide

end MainTheoremsAndWitnesses

end Papers.arxiv_2504_00571
