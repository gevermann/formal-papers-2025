module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Chhajer, Sumana Hatui, Palash
   Sharma, "Finite groups with nearly half as many cyclic subgroups as elements",
   arXiv:2506.21163, https://arxiv.org/abs/2506.21163v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ElementOrderSum.CyclicSubgroupNum
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.ExponentPrime

/-!
# Key-Step Partition, Direct-Product Doubling, and Infinite Families

This module formalizes the foundational tools, prime-divisor and involution bounds, and main
existence theorems from Chhajer, Hatui, and Sharma (`arXiv:2506.21163v2`):

1. **Normality and direct-product doubling**:
   - `normal_of_unique_cyclic`: a unique cyclic subgroup of its order in a finite group is normal.
   - `numCyclicSubgroups_prod_prime`: $|C(G \times C_p)| = 2 |C(G)|$ whenever $p = 2$ or
     $p \nmid |G|$.
2. **Key-step excess sum identity, prime-divisor bound, and divisor/totient machinery**:
   - `keyStep_excess_sum`: for any finite group $G$,
     $$\sum_{d \mid |G|,\, d > 2} (\varphi(d) - 2)\, n_d(G) + 2 |C(G)| =
       |G| + 1 + \mathcal{O}_2(G),$$
     translating the element-order partition into an exact subtraction-free identity.
   - `lemma_bound`, `lemma_bound_rat`, `numInvolutions_gt_of_half_add`, and
     `numInvolutions_gt_of_half_add_rat`: if $2 |C(G)| = |G| + 2m$ ($m \in \mathbb{Z}$), then any
     prime divisor $p \mid |G|$ satisfies $p \le \mathcal{O}_2(G) + 4 - 2m$, and hence
     $\mathcal{O}_2(G) > 2m - 3$.
   - Complete classifications `totient_eq_two_iff`, `totient_eq_four_iff`, and
     `totient_eq_six_iff` of solutions to $\varphi(d) \in \{2, 4, 6\}$, together with
     subgroup-divisor containment lemmas (`exists_cyclicSubgroup_le_of_dvd`,
     `cyclicSubgroupCount_dvd_of_le`, `exists_cyclicSubgroup_of_cyclicSubgroupCount_pos`).
3. **Infinite families**:
   - Explicit cyclic-subgroup and involution counts on finite elementary abelian $3$-groups
     (`numCyclicSubgroups_elemAbelian_three`, `numInvolutions_elemAbelian_three`) and on
     `ModularMaximalCyclicGroup 2 1` ($M_{16}$ of order $16$, $|C(M_{16})| = 8$,
     $\mathcal{O}_2(M_{16}) = 3$).
   - `infinitely_many_half_card`, `infinitely_many_card_div_prime`,
     `infinitely_many_card_div_prime_pow`, `infinitely_many_half_add_two_pow`, and
     `theorem_mainresult`: infinitely many pairwise non-isomorphic finite groups with
     $|C(G)| = |G| / 2$, with $|C(G)| = |G| / p^{q-1}$ for odd prime $p$ and prime $q \neq p$,
     with $|C(G)| = |G| / p$ for every prime $p$, and with $|C(G)| = |G| / 2 + 2^k$ for every
     $k \in \mathbb{N}$.

## Main declarations

* `Papers.arxiv_2506_21163.normal_of_unique_cyclic`,
  `Papers.arxiv_2506_21163.normal_of_cyclicSubgroupCount_eq_one`
* `Papers.arxiv_2506_21163.numCyclicSubgroups_prod_prime`
* `Papers.arxiv_2506_21163.keyStep_excess_sum`
* `Papers.arxiv_2506_21163.lemma_bound`,
  `Papers.arxiv_2506_21163.lemma_bound_rat`,
  `Papers.arxiv_2506_21163.numInvolutions_gt_of_half_add`,
  `Papers.arxiv_2506_21163.numInvolutions_gt_of_half_add_rat`
* `Papers.arxiv_2506_21163.totient_even_of_two_lt`,
  `Papers.arxiv_2506_21163.two_le_totient_of_two_lt`,
  `Papers.arxiv_2506_21163.totient_eq_two_iff`,
  `Papers.arxiv_2506_21163.totient_eq_four_iff`,
  `Papers.arxiv_2506_21163.totient_eq_six_iff`
* `Papers.arxiv_2506_21163.exists_cyclicSubgroup_of_cyclicSubgroupCount_pos`,
  `Papers.arxiv_2506_21163.exists_cyclicSubgroup_le_of_dvd`,
  `Papers.arxiv_2506_21163.cyclicSubgroupCount_dvd_of_le`
* `Papers.arxiv_2506_21163.numCyclicSubgroups_elemAbelian_three`,
  `Papers.arxiv_2506_21163.numInvolutions_elemAbelian_three`
* `Papers.arxiv_2506_21163.numCyclicSubgroups_modularMaximalCyclicGroup_two_one`,
  `Papers.arxiv_2506_21163.numInvolutions_modularMaximalCyclicGroup_two_one`
* `Papers.arxiv_2506_21163.infinitely_many_half_card`,
  `Papers.arxiv_2506_21163.infinitely_many_card_div_prime`,
  `Papers.arxiv_2506_21163.infinitely_many_card_div_prime_pow`,
  `Papers.arxiv_2506_21163.infinitely_many_half_add_two_pow`,
  `Papers.arxiv_2506_21163.theorem_mainresult`

## Source correspondence

Citing `Classification.tex` (`arXiv:2506.21163v2`):

* `\label{normal}`: `normal_of_unique_cyclic`, `normal_of_cyclicSubgroupCount_eq_one`.
* `\label{bound}` and immediate corollary $\mathcal{O}_2(G) > 2m - 3$: `lemma_bound`,
  `lemma_bound_rat`, `numInvolutions_gt_of_half_add`, `numInvolutions_gt_of_half_add_rat`.
* `\label{keystep}`: `keyStep_excess_sum`, `totient_even_of_two_lt`, `two_le_totient_of_two_lt`.
* `\label{|G|/p}`: `numCyclicSubgroups_prod_prime`.
* `\label{mainresult}`: `infinitely_many_half_card`, `infinitely_many_card_div_prime_pow`,
  `infinitely_many_card_div_prime`, `infinitely_many_half_add_two_pow`, `theorem_mainresult`.
-/

public section

namespace Papers.arxiv_2506_21163

/-! ### 1. Normality and Direct-Product Doubling -/

section BasicResults

/-- If $H$ is the unique cyclic subgroup of its cardinality in a group $G$, then $H$ is
normal in $G$. -/
theorem normal_of_unique_cyclic {G : Type*} [Group G]
    (H : Subgroup G) [IsCyclic H]
    (huniq : ∀ K : Subgroup G, IsCyclic K → Nat.card K = Nat.card H → K = H) :
    H.Normal :=
  Group.normal_of_unique_cyclicSubgroup H huniq

/-- If a cyclic subgroup $H \le G$ of a finite group satisfies $n_{|H|}(G) = 1$, then $H$ is
normal in $G$. -/
theorem normal_of_cyclicSubgroupCount_eq_one {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) [IsCyclic H] (hcnt : Group.cyclicSubgroupCount G (Nat.card H) = 1) :
    H.Normal :=
  Group.normal_of_cyclicSubgroupCount_eq_one H hcnt

/-- For any finite group $G$ and prime $p$ such that $p = 2$ or $p \nmid |G|$,
$|C(G \times C_p)| = 2 |C(G)|$. -/
theorem numCyclicSubgroups_prod_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hdiv : p = 2 ∨ ¬ p ∣ Nat.card G) :
    Group.numCyclicSubgroups (G × Multiplicative (ZMod p)) = 2 * Group.numCyclicSubgroups G :=
  Group.numCyclicSubgroups_prod_zmod_prime hp hdiv

end BasicResults

/-! ### 2. Key-Step Excess Sum Identity and Totient/Divisor Machinery -/

section KeyStepMachinery

/-- Euler's totient $\varphi(d)$ is even for every $d > 2$. -/
theorem totient_even_of_two_lt {d : ℕ} (hd : 2 < d) : Even d.totient :=
  Nat.totient_even hd

/-- Euler's totient satisfies $\varphi(d) \ge 2$ for every $d > 2$. -/
theorem two_le_totient_of_two_lt {d : ℕ} (hd : 2 < d) : 2 ≤ d.totient := by
  obtain ⟨k, hk⟩ := Nat.totient_even hd
  have hpos : 0 < d.totient := Nat.totient_pos.mpr (by omega)
  omega

/-- For every $d > 2$, $\varphi(d) - 2$ is even. -/
theorem even_totient_sub_two {d : ℕ} (hd : 2 < d) : Even (d.totient - 2) := by
  obtain ⟨k, hk⟩ := Nat.totient_even hd
  have h2 : 2 ≤ d.totient := two_le_totient_of_two_lt hd
  refine ⟨k - 1, ?_⟩
  omega

/-- **Key-step excess sum identity**: for any finite group $G$,
$$\sum_{d \mid |G|,\, d > 2} (\varphi(d) - 2)\, n_d(G) + 2 |C(G)| = |G| + 1 + \mathcal{O}_2(G).$$ -/
theorem keyStep_excess_sum (G : Type*) [Group G] [Finite G] :
    ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
        (d.totient - 2) * Group.cyclicSubgroupCount G d +
      2 * Group.numCyclicSubgroups G =
      Nat.card G + 1 + Group.numInvolutions G := by
  have hnat := Group.natCard_eq_one_add_numInvolutions_add_sum G
  have hcyc := Group.numCyclicSubgroups_eq_one_add_numInvolutions_add_sum G
  have hsum :
      (∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
          (d.totient - 2) * Group.cyclicSubgroupCount G d) +
        2 * ∑ d ∈ (Nat.card G).divisors.filter (2 < ·), Group.cyclicSubgroupCount G d =
        ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
          d.totient * Group.cyclicSubgroupCount G d := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd2 : 2 ≤ d.totient := two_le_totient_of_two_lt (Finset.mem_filter.mp hd).2
    rw [← add_mul, Nat.sub_add_cancel hd2]
  omega

private lemma le_24_of_totient_le_six {n : ℕ} (hn : n.totient ≤ 6) : n ≤ 24 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · omega
  let S : Finset ℕ := n.primeFactors
  have hodd_uniq : ∀ p ∈ S, p ≠ 2 → ∀ q ∈ S, q ≠ 2 → p = q := by
    intro p hpS hp2 q hqS hq2
    by_contra hpq
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hqS
    obtain ⟨a, ha⟩ := hp_prime.odd_of_ne_two hp2
    obtain ⟨b, hb⟩ := hq_prime.odd_of_ne_two hq2
    have hcop : p.Coprime q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
    have hdvd : p * q ∣ n :=
      hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hpS)
        (Nat.dvd_of_mem_primeFactors hqS)
    have htot_dvd : (p * q).totient ∣ n.totient := Nat.totient_dvd_of_dvd hdvd
    have htot_pos : 0 < n.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn0)
    have htot_le : (p - 1) * (q - 1) ≤ 6 := by
      rw [← Nat.totient_prime hp_prime, ← Nat.totient_prime hq_prime, ← Nat.totient_mul hcop]
      exact (Nat.le_of_dvd htot_pos htot_dvd).trans hn
    have ha_pos : 1 ≤ a := by have := hp_prime.two_le; omega
    have hb_pos : 1 ≤ b := by have := hq_prime.two_le; omega
    have hab_ne : a ≠ b := by omega
    have hab_ge : 2 ≤ a * b := by
      rcases (by omega : 2 ≤ a ∨ 2 ≤ b) with h2 | h2
      · nlinarith
      · nlinarith
    have hmul_ge : 8 ≤ (p - 1) * (q - 1) := by
      have hp1 : p - 1 = 2 * a := by omega
      have hq1 : q - 1 = 2 * b := by omega
      rw [hp1, hq1]
      nlinarith
    omega
  have hS_card : S.card ≤ 2 := by
    rw [← Finset.card_filter_add_card_filter_not (s := S) (fun p ↦ p = 2)]
    have h1 : (S.filter (fun p ↦ p = 2)).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦
        (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    have h2 : (S.filter (fun p ↦ ¬ p = 2)).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦
        hodd_uniq a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
          b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
    omega
  have hprod_le : ∏ p ∈ S, p ≤ 2 ^ S.card * ∏ p ∈ S, (p - 1) := by
    have h2mul : ∏ p ∈ S, p ≤ ∏ p ∈ S, (2 * (p - 1)) := by
      refine Finset.prod_le_prod fun p hpS ↦ ?_
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hpS).two_le
      omega
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h2mul
    exact h2mul
  have hprod_pos : 0 < ∏ p ∈ S, (p - 1) :=
    Finset.prod_pos fun p hpS ↦ Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hpS).one_lt
  have hmul_eq : n * ∏ p ∈ S, (p - 1) = n.totient * ∏ p ∈ S, p :=
    (Nat.totient_mul_prod_primeFactors n).symm
  have h2pow : 2 ^ S.card ≤ 4 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hS_card).trans_eq (by decide)
  have hn_mul : n * ∏ p ∈ S, (p - 1) ≤ (4 * n.totient) * ∏ p ∈ S, (p - 1) := by
    calc n * ∏ p ∈ S, (p - 1)
        = n.totient * ∏ p ∈ S, p := hmul_eq
      _ ≤ n.totient * (2 ^ S.card * ∏ p ∈ S, (p - 1)) := Nat.mul_le_mul_left _ hprod_le
      _ ≤ n.totient * (4 * ∏ p ∈ S, (p - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2pow)
      _ = (4 * n.totient) * ∏ p ∈ S, (p - 1) := by ring
  have hn_le : n ≤ 4 * n.totient := Nat.le_of_mul_le_mul_right hn_mul hprod_pos
  omega

/-- Classification of natural numbers with $\varphi(d) = 2$: $d \in \{3, 4, 6\}$. -/
theorem totient_eq_two_iff {d : ℕ} : d.totient = 2 ↔ d = 3 ∨ d = 4 ∨ d = 6 := by
  constructor
  · intro hd
    have hlt : d < 25 := Nat.lt_succ_of_le (le_24_of_totient_le_six (by omega))
    have hdec : ∀ m ∈ Finset.range 25, m.totient = 2 ↔ m = 3 ∨ m = 4 ∨ m = 6 := by decide
    exact (hdec d (Finset.mem_range.mpr hlt)).mp hd
  · rintro (rfl | rfl | rfl) <;> decide

/-- Classification of natural numbers with $\varphi(d) = 4$: $d \in \{5, 8, 10, 12\}$. -/
theorem totient_eq_four_iff {d : ℕ} :
    d.totient = 4 ↔ d = 5 ∨ d = 8 ∨ d = 10 ∨ d = 12 := by
  constructor
  · intro hd
    have hlt : d < 25 := Nat.lt_succ_of_le (le_24_of_totient_le_six (by omega))
    have hdec :
        ∀ m ∈ Finset.range 25, m.totient = 4 ↔ m = 5 ∨ m = 8 ∨ m = 10 ∨ m = 12 := by decide
    exact (hdec d (Finset.mem_range.mpr hlt)).mp hd
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- Classification of natural numbers with $\varphi(d) = 6$: $d \in \{7, 9, 14, 18\}$. -/
theorem totient_eq_six_iff {d : ℕ} :
    d.totient = 6 ↔ d = 7 ∨ d = 9 ∨ d = 14 ∨ d = 18 := by
  constructor
  · intro hd
    have hlt : d < 25 := Nat.lt_succ_of_le (le_24_of_totient_le_six (by omega))
    have hdec :
        ∀ m ∈ Finset.range 25, m.totient = 6 ↔ m = 7 ∨ m = 9 ∨ m = 14 ∨ m = 18 := by decide
    exact (hdec d (Finset.mem_range.mpr hlt)).mp hd
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- If $n_d(G) > 0$, then $G$ contains a cyclic subgroup $H$ of cardinality $d$. -/
theorem exists_cyclicSubgroup_of_cyclicSubgroupCount_pos {G : Type*} [Group G] {d : ℕ}
    (h : 0 < Group.cyclicSubgroupCount G d) :
    ∃ H : Subgroup G, IsCyclic H ∧ Nat.card H = d := by
  by_contra hemp
  rw [not_exists] at hemp
  have : IsEmpty {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} :=
    ⟨fun ⟨H, h1, h2⟩ ↦ hemp H ⟨h1, h2⟩⟩
  rw [Group.cyclicSubgroupCount_def, Nat.card_of_isEmpty] at h
  exact lt_irrefl 0 h

/-- If $H \le G$ is a cyclic subgroup of cardinality $d$ in a finite group $G$ and $k \mid d$, then
$H$ contains a cyclic subgroup $K \le H$ of cardinality $k$. -/
theorem exists_cyclicSubgroup_le_of_dvd {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) [IsCyclic H] {d k : ℕ} (hH : Nat.card H = d) (hk : k ∣ d) :
    ∃ K : Subgroup G, K ≤ H ∧ IsCyclic K ∧ Nat.card K = k := by
  have hd_pos : 0 < d := hH ▸ Nat.card_pos
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  let K : Subgroup G := Subgroup.zpowers ((g : G) ^ (d / k))
  have hKH : K ≤ H := Subgroup.zpowers_le.mpr (pow_mem g.2 (d / k))
  have hord_coe : orderOf ((g : G) ^ (d / k)) = orderOf (g ^ (d / k)) := by
    rw [← Subgroup.coe_pow, Subgroup.orderOf_coe]
  have hK_card : Nat.card K = k := by
    rw [Nat.card_zpowers, hord_coe, orderOf_pow, hg, hH,
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hk), Nat.div_div_self hk hd_pos.ne']
  exact ⟨K, hKH, inferInstance, hK_card⟩

/-- If $H \le G$ is a cyclic subgroup of cardinality $d$ in a finite group $G$ and $k \mid d$, then
$n_k(G) \ge 1$. -/
theorem cyclicSubgroupCount_dvd_of_le {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) [IsCyclic H] {d k : ℕ} (hH : Nat.card H = d) (hk : k ∣ d) :
    1 ≤ Group.cyclicSubgroupCount G k := by
  obtain ⟨K, -, hK_cyc, hK_card⟩ := exists_cyclicSubgroup_le_of_dvd H hH hk
  have : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  have : Finite {L : Subgroup G // IsCyclic L ∧ Nat.card L = k} := Subtype.finite
  have : Nonempty {L : Subgroup G // IsCyclic L ∧ Nat.card L = k} := ⟨⟨K, hK_cyc, hK_card⟩⟩
  rw [Group.cyclicSubgroupCount_def]
  exact Nat.card_pos

/-- Two cyclic subgroups of equal cardinality $d$ in a finite group $G$ with $n_d(G) = 1$ are
equal. -/
theorem eq_of_isCyclic_of_cyclicSubgroupCount_eq_one {G : Type*} [Group G] [Finite G]
    {H₁ H₂ : Subgroup G} [IsCyclic H₁] [IsCyclic H₂]
    (hcard : Nat.card H₁ = Nat.card H₂)
    (hcnt : Group.cyclicSubgroupCount G (Nat.card H₁) = 1) :
    H₁ = H₂ := by
  have : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  have : Finite {L : Subgroup G // IsCyclic L ∧ Nat.card L = Nat.card H₁} := Subtype.finite
  rw [Group.cyclicSubgroupCount_def] at hcnt
  have : Subsingleton {L : Subgroup G // IsCyclic L ∧ Nat.card L = Nat.card H₁} :=
    Finite.card_le_one_iff_subsingleton.mp hcnt.le
  exact congrArg Subtype.val
    (Subsingleton.elim
      (⟨H₁, ‹IsCyclic H₁›, rfl⟩ : {L : Subgroup G // IsCyclic L ∧ Nat.card L = Nat.card H₁})
      ⟨H₂, ‹IsCyclic H₂›, hcard.symm⟩)

/-- Prime-divisor bound: if $G$ is a finite group with
$2 |C(G)| = |G| + 2m$ ($m \in \mathbb{Z}$) and $p$ is a prime divisor of $|G|$, then
$p \le \mathcal{O}_2(G) + 4 - 2m$. -/
theorem lemma_bound {G : Type*} [Group G] [Finite G] {m : ℤ}
    (hC : 2 * (Group.numCyclicSubgroups G : ℤ) = (Nat.card G : ℤ) + 2 * m)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G) :
    (p : ℤ) ≤ (Group.numInvolutions G : ℤ) + 4 - 2 * m := by
  have hks :
      ((∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
          (d.totient - 2) * Group.cyclicSubgroupCount G d : ℕ) : ℤ) +
        2 * (Group.numCyclicSubgroups G : ℤ) =
        (Nat.card G : ℤ) + 1 + (Group.numInvolutions G : ℤ) := by
    have h0 := congrArg (Nat.cast (R := ℤ)) (keyStep_excess_sum G)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h0
  have hsum_eq :
      ((∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
          (d.totient - 2) * Group.cyclicSubgroupCount G d : ℕ) : ℤ) =
        (Group.numInvolutions G : ℤ) + 1 - 2 * m := by
    linarith
  by_cases hp2 : p = 2
  · subst hp2
    have hnonneg :
        (0 : ℤ) ≤
          ((∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
              (d.totient - 2) * Group.cyclicSubgroupCount G d : ℕ) : ℤ) :=
      Int.natCast_nonneg _
    rw [Nat.cast_ofNat]
    linarith
  · have hp_gt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    have hmem : p ∈ (Nat.card G).divisors.filter (2 < ·) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, (Nat.card_pos (α := G)).ne'⟩, hp_gt⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
    have hcard_x : Nat.card (Subgroup.zpowers x) = p := by
      rw [Nat.card_zpowers, hx]
    have hcnt : 1 ≤ Group.cyclicSubgroupCount G p :=
      cyclicSubgroupCount_dvd_of_le (Subgroup.zpowers x) hcard_x dvd_rfl
    have htot : p.totient = p - 1 := Nat.totient_prime hp
    have hterm_le : p - 3 ≤ (p.totient - 2) * Group.cyclicSubgroupCount G p := by
      calc p - 3 = (p.totient - 2) * 1 := by omega
        _ ≤ (p.totient - 2) * Group.cyclicSubgroupCount G p := Nat.mul_le_mul_left _ hcnt
    have hle_nat :
        p - 3 ≤
          ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
            (d.totient - 2) * Group.cyclicSubgroupCount G d :=
      hterm_le.trans
        (Finset.single_le_sum
          (f := fun d ↦ (d.totient - 2) * Group.cyclicSubgroupCount G d)
          (fun _ _ ↦ Nat.zero_le _) hmem)
    have hle_int :
        ((p - 3 : ℕ) : ℤ) ≤
          ((∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
              (d.totient - 2) * Group.cyclicSubgroupCount G d : ℕ) : ℤ) :=
      Nat.cast_le.mpr hle_nat
    have hsub : ((p - 3 : ℕ) : ℤ) = (p : ℤ) - 3 := by omega
    linarith

/-- Rational-division form of the prime-divisor bound: if $G$ is a finite
group with $|C(G)| = |G| / 2 + m$ ($m \in \mathbb{Z}$) and $p$ is a prime divisor of $|G|$, then
$p \le \mathcal{O}_2(G) + 4 - 2m$. -/
theorem lemma_bound_rat {G : Type*} [Group G] [Finite G] {m : ℤ}
    (hC : (Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ) / 2 + (m : ℚ))
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G) :
    (p : ℚ) ≤ (Group.numInvolutions G : ℚ) + 4 - 2 * (m : ℚ) := by
  have hC_int : 2 * (Group.numCyclicSubgroups G : ℤ) = (Nat.card G : ℤ) + 2 * m :=
    Int.cast_injective
      (show ((2 * (Group.numCyclicSubgroups G : ℤ) : ℤ) : ℚ) =
          (((Nat.card G : ℤ) + 2 * m : ℤ) : ℚ) by
        push_cast
        linarith)
  have hq : ((p : ℤ) : ℚ) ≤ ((Group.numInvolutions G : ℤ) + 4 - 2 * m : ℤ) :=
    Int.cast_le.mpr (lemma_bound hC_int hp hdvd)
  push_cast at hq
  exact hq

/-- Any finite group $G$ with $2 |C(G)| = |G| + 2m$ ($m \in \mathbb{Z}$) satisfies
$\mathcal{O}_2(G) > 2m - 3$ (immediate consequence of `\label{bound}` at $p = 2$). -/
theorem numInvolutions_gt_of_half_add {G : Type*} [Group G] [Finite G] {m : ℤ}
    (hC : 2 * (Group.numCyclicSubgroups G : ℤ) = (Nat.card G : ℤ) + 2 * m) :
    2 * m - 3 < (Group.numInvolutions G : ℤ) := by
  have hdvd_int : (2 : ℤ) ∣ (Nat.card G : ℤ) :=
    ⟨(Group.numCyclicSubgroups G : ℤ) - m, by linarith⟩
  have hdvd : 2 ∣ Nat.card G := Int.natCast_dvd_natCast.mp hdvd_int
  have hb := lemma_bound hC Nat.prime_two hdvd
  rw [Nat.cast_ofNat] at hb
  linarith

/-- Rational-division form of the involution lower bound: any finite group $G$ with
$|C(G)| = |G| / 2 + m$ ($m \in \mathbb{Z}$) satisfies $\mathcal{O}_2(G) > 2m - 3$. -/
theorem numInvolutions_gt_of_half_add_rat {G : Type*} [Group G] [Finite G] {m : ℤ}
    (hC : (Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ) / 2 + (m : ℚ)) :
    2 * (m : ℚ) - 3 < (Group.numInvolutions G : ℚ) := by
  have hC_int : 2 * (Group.numCyclicSubgroups G : ℤ) = (Nat.card G : ℤ) + 2 * m :=
    Int.cast_injective
      (show ((2 * (Group.numCyclicSubgroups G : ℤ) : ℤ) : ℚ) =
          (((Nat.card G : ℤ) + 2 * m : ℤ) : ℚ) by
        push_cast
        linarith)
  have hq : ((2 * m - 3 : ℤ) : ℚ) < ((Group.numInvolutions G : ℤ) : ℚ) :=
    Int.cast_lt.mpr (numInvolutions_gt_of_half_add hC_int)
  push_cast at hq
  exact hq

end KeyStepMachinery

/-! ### 3. Elementary Abelian Groups, $M_{16}$, and Infinite Families -/

section InfiniteFamilies

/-- In any finite group $G$ satisfying $g^3 = 1$ for all $g \in G$,
$2 |C(G)| = |G| + 1$. -/
theorem numCyclicSubgroups_of_pow_three_eq_one {G : Type*} [Group G] [Finite G]
    (hpow : ∀ g : G, g ^ 3 = 1) :
    2 * Group.numCyclicSubgroups G = Nat.card G + 1 := by
  classical
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
    Group.numCyclicSubgroups_eq_sum_totient_inv,
    ← Finset.add_sum_erase Finset.univ
      (fun x : G ↦ ((orderOf x).totient : ℚ)⁻¹) (Finset.mem_univ (1 : G))]
  have hone : ((orderOf (1 : G)).totient : ℚ)⁻¹ = 1 := by simp
  have hterm : ∀ x ∈ Finset.univ.erase (1 : G),
      ((orderOf x).totient : ℚ)⁻¹ = (2 : ℚ)⁻¹ := by
    intro x hx
    have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
    have hdvd : orderOf x ∣ 3 := orderOf_dvd_of_pow_eq_one (hpow x)
    have hord : orderOf x = 3 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd).resolve_left
        (mt orderOf_eq_one_iff.mp hx1)
    rw [hord, show (3 : ℕ).totient = 2 by decide, Nat.cast_ofNat]
  have hcard1 : 1 ≤ Fintype.card G := Fintype.card_pos
  have herase : (Finset.univ.erase (1 : G)).card = Fintype.card G - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [hone, Finset.sum_congr rfl hterm, Finset.sum_const, herase, nsmul_eq_mul,
    Nat.cast_sub hcard1, Nat.cast_one]
  ring

/-- Any group $G$ satisfying $g^3 = 1$ for all $g \in G$ has no involutions:
$\mathcal{O}_2(G) = 0$. -/
theorem numInvolutions_of_pow_three_eq_one {G : Type*} [Group G]
    (hpow : ∀ g : G, g ^ 3 = 1) :
    Group.numInvolutions G = 0 := by
  rw [Group.numInvolutions_def]
  have : IsEmpty {x : G // Group.IsInvolution x} := by
    refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
    have h2 : orderOf x = 2 := hx.orderOf_eq_two
    have hdvd : orderOf x ∣ 3 := orderOf_dvd_of_pow_eq_one (hpow x)
    rw [h2] at hdvd
    exact absurd hdvd (by decide)
  exact Nat.card_of_isEmpty

private lemma multiplicative_zmod_three_cube (y : Multiplicative (ZMod 3)) : y ^ 3 = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul]
  exact show ((3 : ℕ) : ZMod 3) * Multiplicative.toAdd y = 0 by
    rw [show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul]

/-- For the elementary abelian $3$-group
$E = (\mathrm{Fin}\ m \to \mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z}))$,
$2 |C(E)| = |E| + 1$. -/
theorem numCyclicSubgroups_elemAbelian_three (m : ℕ) :
    2 * Group.numCyclicSubgroups (Fin m → Multiplicative (ZMod 3)) =
      Nat.card (Fin m → Multiplicative (ZMod 3)) + 1 :=
  numCyclicSubgroups_of_pow_three_eq_one fun g ↦ funext fun i ↦
    multiplicative_zmod_three_cube (g i)

/-- The elementary abelian $3$-group
$E = (\mathrm{Fin}\ m \to \mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z}))$ has
$\mathcal{O}_2(E) = 0$. -/
theorem numInvolutions_elemAbelian_three (m : ℕ) :
    Group.numInvolutions (Fin m → Multiplicative (ZMod 3)) = 0 :=
  numInvolutions_of_pow_three_eq_one fun g ↦ funext fun i ↦
    multiplicative_zmod_three_cube (g i)

/-- The elementary abelian $2$-group
$E_2 = (\mathrm{Fin}\ n \to \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}))$ has
$\mathcal{O}_2(E_2) = 2^n - 1$. -/
theorem numInvolutions_elemAbelian_two (n : ℕ) :
    Group.numInvolutions (Fin n → Multiplicative (ZMod 2)) = 2 ^ n - 1 := by
  have hiff := (Group.numInvolutions_eq_card_sub_one_iff
    (G := Fin n → Multiplicative (ZMod 2))).mpr ⟨n, ⟨MulEquiv.refl _⟩⟩
  have hcard : Nat.card (Fin n → Multiplicative (ZMod 2)) = 2 ^ n := by
    simp
  omega

private def modTwoOneEquiv : ModularMaximalCyclicGroup 2 1 ≃ ZMod 8 × ZMod 2 where
  toFun g := (Multiplicative.toAdd g.left, Multiplicative.toAdd g.right)
  invFun p := ⟨Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2⟩
  left_inv g := SemidirectProduct.ext (ofAdd_toAdd g.left) (ofAdd_toAdd g.right)
  right_inv p := Prod.ext (toAdd_ofAdd p.1) (toAdd_ofAdd p.2)

private lemma modTwoOne_sq (i : ZMod 8) (j : ZMod 2) :
    (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩ : ModularMaximalCyclicGroup 2 1) ^ 2 =
      SemidirectProduct.inl
        (Multiplicative.ofAdd (2 * i * (1 + (j.val : ZMod 8) * 2))) := by
  simpa using ModularMaximalCyclicGroup.sq_mk_two 1 i j

private lemma modTwoOne_sq_eq_one_iff (i : ZMod 8) (j : ZMod 2) :
    (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩ : ModularMaximalCyclicGroup 2 1) ^ 2 = 1 ↔
      (2 * i).val = 0 := by
  let u : ZMod 8 := 1 + (j.val : ZMod 8) * 2
  have hu : u * u = 1 := by fin_cases j <;> decide
  rw [modTwoOne_sq]
  change SemidirectProduct.inl (Multiplicative.ofAdd (2 * i * u)) = 1 ↔ (2 * i).val = 0
  rw [← map_one SemidirectProduct.inl, SemidirectProduct.inl_injective.eq_iff, ← ofAdd_zero,
    Multiplicative.ofAdd.injective.eq_iff]
  constructor
  · intro h
    have h0 : 2 * i = 0 := calc
      2 * i = (2 * i) * (u * u) := by rw [hu, mul_one]
      _ = (2 * i * u) * u := by ring
      _ = 0 * u := by rw [h]
      _ = 0 := zero_mul u
    rw [h0, ZMod.val_zero]
  · intro h
    rw [(ZMod.val_eq_zero (2 * i)).mp h, zero_mul]

private lemma modTwoOne_pow_four_eq_one_iff (i : ZMod 8) (j : ZMod 2) :
    (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩ : ModularMaximalCyclicGroup 2 1) ^ 4 = 1 ↔
      (4 * i).val = 0 := by
  let g : ModularMaximalCyclicGroup 2 1 := ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩
  let u : ZMod 8 := 1 + (j.val : ZMod 8) * 2
  have hu : u * u = 1 := by fin_cases j <;> decide
  have hg4 : g ^ 4 = SemidirectProduct.inl (Multiplicative.ofAdd (4 * i * u)) := by
    calc g ^ 4 = (g ^ 2) ^ 2 := by rw [← pow_mul]
      _ = SemidirectProduct.inl (Multiplicative.ofAdd (2 * (2 * i * u))) := by
          rw [modTwoOne_sq, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
      _ = SemidirectProduct.inl (Multiplicative.ofAdd (4 * i * u)) := by
          congr 2; ring
  rw [hg4, ← map_one SemidirectProduct.inl, SemidirectProduct.inl_injective.eq_iff, ← ofAdd_zero,
    Multiplicative.ofAdd.injective.eq_iff]
  constructor
  · intro h
    have h0 : 4 * i = 0 := calc
      4 * i = (4 * i) * (u * u) := by rw [hu, mul_one]
      _ = (4 * i * u) * u := by ring
      _ = 0 * u := by rw [h]
      _ = 0 := zero_mul u
    rw [h0, ZMod.val_zero]
  · intro h
    rw [(ZMod.val_eq_zero (4 * i)).mp h, zero_mul]

private lemma modTwoOne_pow_eight_eq_one (g : ModularMaximalCyclicGroup 2 1) : g ^ 8 = 1 := by
  have hg : g = ⟨Multiplicative.ofAdd (Multiplicative.toAdd g.left),
      Multiplicative.ofAdd (Multiplicative.toAdd g.right)⟩ :=
    SemidirectProduct.ext (ofAdd_toAdd g.left).symm (ofAdd_toAdd g.right).symm
  rw [hg]
  set i := Multiplicative.toAdd g.left
  set j := Multiplicative.toAdd g.right
  let u : ZMod 8 := 1 + (j.val : ZMod 8) * 2
  have hg4 : (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩ :
      ModularMaximalCyclicGroup 2 1) ^ 4 =
      SemidirectProduct.inl (Multiplicative.ofAdd (4 * i * u)) := by
    calc (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩ :
          ModularMaximalCyclicGroup 2 1) ^ 4
        = ((⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩ :
            ModularMaximalCyclicGroup 2 1) ^ 2) ^ 2 := by rw [← pow_mul]
      _ = SemidirectProduct.inl (Multiplicative.ofAdd (2 * (2 * i * u))) := by
          rw [modTwoOne_sq, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
      _ = SemidirectProduct.inl (Multiplicative.ofAdd (4 * i * u)) := by
          congr 2; ring
  calc (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩ : ModularMaximalCyclicGroup 2 1) ^ 8
      = ((⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩ :
          ModularMaximalCyclicGroup 2 1) ^ 4) ^ 2 := by rw [← pow_mul]
    _ = SemidirectProduct.inl (Multiplicative.ofAdd (2 * (4 * i * u))) := by
        rw [hg4, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
    _ = SemidirectProduct.inl (Multiplicative.ofAdd ((8 : ZMod 8) * i * u)) := by
        congr 2; ring
    _ = 1 := by
        rw [show (8 : ZMod 8) = 0 by decide, zero_mul, zero_mul, ofAdd_zero, map_one]

private def modTwoOneWeight (i : ZMod 8) : ℕ :=
  if (2 * i).val = 0 then 4 else if (4 * i).val = 0 then 2 else 1

private lemma modTwoOne_totient_inv (g : ModularMaximalCyclicGroup 2 1) :
    ((orderOf g).totient : ℚ)⁻¹ =
      (modTwoOneWeight (Multiplicative.toAdd g.left) : ℚ) / 4 := by
  have hg : g = ⟨Multiplicative.ofAdd (Multiplicative.toAdd g.left),
      Multiplicative.ofAdd (Multiplicative.toAdd g.right)⟩ :=
    SemidirectProduct.ext (ofAdd_toAdd g.left).symm (ofAdd_toAdd g.right).symm
  set i := Multiplicative.toAdd g.left
  set j := Multiplicative.toAdd g.right
  dsimp only [modTwoOneWeight]
  by_cases h2 : (2 * i).val = 0
  · rw [ite_eq_left h2]
    have hg2 : g ^ 2 = 1 := by rw [hg]; exact (modTwoOne_sq_eq_one_iff i j).mpr h2
    have hdvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hg2
    have hpos : 0 < orderOf g := orderOf_pos g
    have hle : orderOf g ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    rcases (by omega : orderOf g = 1 ∨ orderOf g = 2) with h1 | h1 <;> simp [h1]
  · rw [ite_eq_right h2]
    have hg2 : g ^ 2 ≠ 1 := by rw [hg]; exact mt (modTwoOne_sq_eq_one_iff i j).mp h2
    have hndvd2 : ¬ orderOf g ∣ 2 := mt orderOf_dvd_iff_pow_eq_one.mp hg2
    by_cases h4 : (4 * i).val = 0
    · rw [ite_eq_left h4]
      have hg4 : g ^ 4 = 1 := by rw [hg]; exact (modTwoOne_pow_four_eq_one_iff i j).mpr h4
      have hdvd4 : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one hg4
      have hpos : 0 < orderOf g := orderOf_pos g
      have hle4 : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
      have hord : orderOf g = 4 := by
        have h1 : orderOf g ≠ 1 := fun h ↦ hndvd2 (by rw [h]; decide)
        have h2' : orderOf g ≠ 2 := fun h ↦ hndvd2 (by rw [h])
        have h3 : orderOf g ≠ 3 := fun h ↦ by rw [h] at hdvd4; exact absurd hdvd4 (by decide)
        omega
      rw [hord, show (4 : ℕ).totient = 2 by decide]
      norm_num
    · rw [ite_eq_right h4]
      have hg4 : g ^ 4 ≠ 1 := by rw [hg]; exact mt (modTwoOne_pow_four_eq_one_iff i j).mp h4
      have hndvd4 : ¬ orderOf g ∣ 4 := mt orderOf_dvd_iff_pow_eq_one.mp hg4
      have hdvd8 : orderOf g ∣ 8 := orderOf_dvd_of_pow_eq_one (modTwoOne_pow_eight_eq_one g)
      have hpos : 0 < orderOf g := orderOf_pos g
      have hle8 : orderOf g ≤ 8 := Nat.le_of_dvd (by decide) hdvd8
      have hord : orderOf g = 8 := by
        have h1 : orderOf g ≠ 1 := fun h ↦ hndvd4 (by rw [h]; decide)
        have h2' : orderOf g ≠ 2 := fun h ↦ hndvd4 (by rw [h]; decide)
        have h3 : orderOf g ≠ 3 := fun h ↦ by rw [h] at hdvd8; exact absurd hdvd8 (by decide)
        have h4' : orderOf g ≠ 4 := fun h ↦ hndvd4 (by rw [h])
        have h5 : orderOf g ≠ 5 := fun h ↦ by rw [h] at hdvd8; exact absurd hdvd8 (by decide)
        have h6 : orderOf g ≠ 6 := fun h ↦ by rw [h] at hdvd8; exact absurd hdvd8 (by decide)
        have h7 : orderOf g ≠ 7 := fun h ↦ by rw [h] at hdvd8; exact absurd hdvd8 (by decide)
        omega
      rw [hord, show (8 : ℕ).totient = 4 by decide]
      norm_num

/-- The modular maximal-cyclic group `ModularMaximalCyclicGroup 2 1` ($M_{16}$ of order $16$) has
$|C(M_{16})| = 8 = |M_{16}| / 2$. -/
theorem numCyclicSubgroups_modularMaximalCyclicGroup_two_one :
    Group.numCyclicSubgroups (ModularMaximalCyclicGroup 2 1) = 8 := by
  let _ : Fintype (ModularMaximalCyclicGroup 2 1) :=
    Fintype.ofEquiv (ZMod 8 × ZMod 2) modTwoOneEquiv.symm
  apply Nat.cast_injective (R := ℚ)
  rw [Group.numCyclicSubgroups_eq_sum_totient_inv]
  have hsum_eq :
      ∑ g : ModularMaximalCyclicGroup 2 1, ((orderOf g).totient : ℚ)⁻¹ =
        ∑ p : ZMod 8 × ZMod 2, (modTwoOneWeight p.1 : ℚ) / 4 := by
    refine Fintype.sum_equiv modTwoOneEquiv _ _ fun g ↦ ?_
    exact modTwoOne_totient_inv g
  have hsum_val : (∑ i : ZMod 8, modTwoOneWeight i) = 16 := by decide
  rw [hsum_eq, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat,
    div_eq_mul_inv]
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum, hsum_val]
  norm_num

/-- The modular maximal-cyclic group `ModularMaximalCyclicGroup 2 1` ($M_{16}$) has
$\mathcal{O}_2(M_{16}) = 3$. -/
theorem numInvolutions_modularMaximalCyclicGroup_two_one :
    Group.numInvolutions (ModularMaximalCyclicGroup 2 1) = 3 := by
  rw [Group.numInvolutions_def]
  have hinv_iff : ∀ g : ModularMaximalCyclicGroup 2 1,
      Group.IsInvolution g ↔
        (2 * Multiplicative.toAdd g.left).val = 0 ∧
          (Multiplicative.toAdd g.left ≠ 0 ∨ Multiplicative.toAdd g.right ≠ 0) := by
    intro g
    have hg : g = ⟨Multiplicative.ofAdd (Multiplicative.toAdd g.left),
        Multiplicative.ofAdd (Multiplicative.toAdd g.right)⟩ :=
      SemidirectProduct.ext (ofAdd_toAdd g.left).symm (ofAdd_toAdd g.right).symm
    rw [Group.isInvolution_iff]
    constructor
    · rintro ⟨hsq, hne⟩
      refine ⟨(modTwoOne_sq_eq_one_iff (Multiplicative.toAdd g.left)
        (Multiplicative.toAdd g.right)).mp (hg ▸ hsq), ?_⟩
      by_contra h0
      push Not at h0
      apply hne
      rw [hg, h0.1, h0.2, ofAdd_zero]
      rfl
    · rintro ⟨h2, hne⟩
      refine ⟨?_, ?_⟩
      · rw [hg]
        exact (modTwoOne_sq_eq_one_iff (Multiplicative.toAdd g.left)
          (Multiplicative.toAdd g.right)).mpr h2
      · intro hg1
        rcases hne with hl | hr
        · exact hl (by rw [hg1, SemidirectProduct.one_left, toAdd_one])
        · exact hr (by rw [hg1, SemidirectProduct.one_right, toAdd_one])
  let e : {g : ModularMaximalCyclicGroup 2 1 // Group.IsInvolution g} ≃
      {p : ZMod 8 × ZMod 2 // (2 * p.1).val = 0 ∧ (p.1 ≠ 0 ∨ p.2 ≠ 0)} :=
    { toFun := fun ⟨g, hg⟩ ↦ ⟨modTwoOneEquiv g, (hinv_iff g).mp hg⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨modTwoOneEquiv.symm p, (hinv_iff (modTwoOneEquiv.symm p)).mpr hp⟩
      left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (modTwoOneEquiv.left_inv g)
      right_inv := fun ⟨p, _⟩ ↦ Subtype.ext (modTwoOneEquiv.right_inv p) }
  have hcard :
      Fintype.card {p : ZMod 8 × ZMod 2 // (2 * p.1).val = 0 ∧ (p.1 ≠ 0 ∨ p.2 ≠ 0)} = 3 := by
    decide
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, hcard]

private def piSuccMulEquiv (n : ℕ) (G : Type*) [Group G] :
    (Fin (n + 1) → G) ≃* (Fin n → G) × G where
  toFun f := (fun i ↦ f i.castSucc, f (Fin.last n))
  invFun p i := if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2
  left_inv f := by
    ext i
    dsimp only
    split_ifs with h
    · rfl
    · have hval : i.val = n := by omega
      have hlast : i = Fin.last n := Fin.ext (hval.trans (Fin.val_last n).symm)
      rw [hlast]
  right_inv p := by
    ext i
    · dsimp only
      have hi : (i.castSucc : Fin (n + 1)).val < n := by
        rw [Fin.val_castSucc]
        exact i.isLt
      rw [dite_eq_left hi]
      exact congrArg p.1 (Fin.ext (Fin.val_castSucc i))
    · dsimp only
      have hnot : ¬ (Fin.last n : Fin (n + 1)).val < n := by
        rw [Fin.val_last]
        exact lt_irrefl n
      rw [dite_eq_right hnot]
  map_mul' _ _ := Prod.ext rfl rfl

private def prodPiZeroMulEquiv (G H : Type*) [Group G] [Group H] :
    G × (Fin 0 → H) ≃* G where
  toFun p := p.1
  invFun g := (g, Fin.elim0)
  left_inv _ := Prod.ext rfl (funext fun i ↦ Fin.elim0 i)
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def prodPiSuccMulEquiv (G H : Type*) [Group G] [Group H] (k : ℕ) :
    G × (Fin (k + 1) → H) ≃* (G × (Fin k → H)) × H :=
  ((MulEquiv.refl G).prodCongr (piSuccMulEquiv k H)).trans
    (MulEquiv.prodAssoc (M := G) (N := Fin k → H) (P := H)).symm

private lemma numCyclicSubgroups_prod_elemAbelian_two (G : Type*) [Group G] [Finite G] (k : ℕ) :
    Group.numCyclicSubgroups (G × (Fin k → Multiplicative (ZMod 2))) =
      2 ^ k * Group.numCyclicSubgroups G := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    exact (prodPiZeroMulEquiv G (Multiplicative (ZMod 2))).numCyclicSubgroups_eq
  | succ k ih =>
    rw [(prodPiSuccMulEquiv G (Multiplicative (ZMod 2)) k).numCyclicSubgroups_eq,
      numCyclicSubgroups_prod_prime Nat.prime_two (Or.inl rfl), ih, pow_succ']
    ring

/-- For every prime $p$, there exist infinitely many pairwise non-isomorphic finite groups $G$
satisfying $p |C(G)| = |G|$. -/
theorem infinitely_many_card_div_prime (p : ℕ) (hp : p.Prime) :
    ∃ (f : ℕ → Type) (_ : ∀ k, Group (f k)) (_ : ∀ k, Finite (f k)),
      (∀ i j, i ≠ j → IsEmpty (f i ≃* f j)) ∧
      ∀ k, p * Group.numCyclicSubgroups (f k) = Nat.card (f k) := by
  by_cases hp2 : p = 2
  · subst hp2
    let f : ℕ → Type := fun k ↦ ModularMaximalCyclicGroup 2 1 × (Fin k → Multiplicative (ZMod 2))
    refine ⟨f, fun _ ↦ inferInstance, fun _ ↦ inferInstance, ?_, ?_⟩
    · intro i j hij
      refine ⟨fun e ↦ hij ?_⟩
      have hcard : Nat.card (f i) = Nat.card (f j) := Nat.card_congr e.toEquiv
      have hcard_fn : ∀ k : ℕ, Nat.card (f k) = 16 * 2 ^ k := fun k ↦ by
        simp [f]
      rw [hcard_fn i, hcard_fn j] at hcard
      have hpow : 2 ^ i = 2 ^ j := Nat.mul_left_cancel (by decide : 0 < 16) hcard
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) hpow
    · intro k
      have hcard_fk : Nat.card (f k) = 16 * 2 ^ k := by
        simp [f]
      have hcyc_fk : Group.numCyclicSubgroups (f k) = 2 ^ k * 8 := by
        rw [numCyclicSubgroups_prod_elemAbelian_two,
          numCyclicSubgroups_modularMaximalCyclicGroup_two_one]
      rw [hcard_fk, hcyc_fk]
      ring
  · let f : ℕ → Type := fun k ↦
      (ModularMaximalCyclicGroup 2 1 × (Fin k → Multiplicative (ZMod 2))) ×
        Multiplicative (ZMod p)
    have : NeZero p := ⟨hp.ne_zero⟩
    refine ⟨f, fun _ ↦ inferInstance, fun _ ↦ inferInstance, ?_, ?_⟩
    · intro i j hij
      refine ⟨fun e ↦ hij ?_⟩
      have hcard : Nat.card (f i) = Nat.card (f j) := Nat.card_congr e.toEquiv
      have hcard_fn : ∀ k : ℕ, Nat.card (f k) = (16 * 2 ^ k) * p := fun k ↦ by
        simp [f]
      rw [hcard_fn i, hcard_fn j] at hcard
      have h16 : 16 * 2 ^ i = 16 * 2 ^ j := Nat.mul_right_cancel hp.pos hcard
      have hpow : 2 ^ i = 2 ^ j := Nat.mul_left_cancel (by decide : 0 < 16) h16
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) hpow
    · intro k
      let Gk := ModularMaximalCyclicGroup 2 1 × (Fin k → Multiplicative (ZMod 2))
      have hcard_Gk : Nat.card Gk = 16 * 2 ^ k := by
        simp [Gk]
      have hndvd : ¬ p ∣ Nat.card Gk := by
        rw [hcard_Gk, show 16 * 2 ^ k = 2 ^ (k + 4) by ring]
        intro hdvd
        have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
        rcases (Nat.dvd_prime Nat.prime_two).mp hp_dvd2 with rfl | rfl
        · exact hp.ne_one rfl
        · exact hp2 rfl
      have hcyc_fk : Group.numCyclicSubgroups (f k) = 2 * (2 ^ k * 8) := by
        change Group.numCyclicSubgroups (Gk × Multiplicative (ZMod p)) = 2 * (2 ^ k * 8)
        rw [numCyclicSubgroups_prod_prime hp (Or.inr hndvd),
          numCyclicSubgroups_prod_elemAbelian_two,
          numCyclicSubgroups_modularMaximalCyclicGroup_two_one]
      have hcard_fk : Nat.card (f k) = (16 * 2 ^ k) * p := by
        simp [f]
      rw [hcard_fk, hcyc_fk]
      ring

/-- For every $k \in \mathbb{N}$, there exist infinitely many pairwise non-isomorphic finite groups
$G$ satisfying $2 |C(G)| = |G| + 2^{k+1}$ (equivalently, $|C(G)| = |G| / 2 + 2^k$). -/
theorem infinitely_many_half_add_two_pow (k : ℕ) :
    ∃ (f : ℕ → Type) (_ : ∀ m, Group (f m)) (_ : ∀ m, Finite (f m)),
      (∀ i j, i ≠ j → IsEmpty (f i ≃* f j)) ∧
      ∀ m, 2 * Group.numCyclicSubgroups (f m) = Nat.card (f m) + 2 ^ (k + 1) := by
  let f : ℕ → Type := fun m ↦
    (Fin (m + 1) → Multiplicative (ZMod 3)) × (Fin (k + 1) → Multiplicative (ZMod 2))
  refine ⟨f, fun _ ↦ inferInstance, fun _ ↦ inferInstance, ?_, ?_⟩
  · intro i j hij
    refine ⟨fun e ↦ hij ?_⟩
    have hcard : Nat.card (f i) = Nat.card (f j) := Nat.card_congr e.toEquiv
    have hcard_fn : ∀ m : ℕ, Nat.card (f m) = 3 ^ (m + 1) * 2 ^ (k + 1) := fun m ↦ by
      simp [f]
    rw [hcard_fn i, hcard_fn j] at hcard
    have hpow : 3 ^ (i + 1) = 3 ^ (j + 1) :=
      Nat.mul_right_cancel (pow_pos (by decide : 0 < 2) (k + 1)) hcard
    have hsucc : i + 1 = j + 1 := Nat.pow_right_injective (by decide : 2 ≤ 3) hpow
    omega
  · intro m
    have hcard_E : Nat.card (Fin (m + 1) → Multiplicative (ZMod 3)) = 3 ^ (m + 1) := by
      simp
    have hcard_fm : Nat.card (f m) = 3 ^ (m + 1) * 2 ^ (k + 1) := by
      simp [f]
    have hcyc_E :
        2 * Group.numCyclicSubgroups (Fin (m + 1) → Multiplicative (ZMod 3)) =
          3 ^ (m + 1) + 1 := by
      rw [numCyclicSubgroups_elemAbelian_three, hcard_E]
    have hcyc_fm :
        Group.numCyclicSubgroups (f m) =
          2 ^ (k + 1) * Group.numCyclicSubgroups (Fin (m + 1) → Multiplicative (ZMod 3)) :=
      numCyclicSubgroups_prod_elemAbelian_two (Fin (m + 1) → Multiplicative (ZMod 3)) (k + 1)
    rw [hcard_fm]
    calc 2 * Group.numCyclicSubgroups (f m)
        = 2 ^ (k + 1) *
            (2 * Group.numCyclicSubgroups (Fin (m + 1) → Multiplicative (ZMod 3))) := by
            rw [hcyc_fm]; ring
      _ = 2 ^ (k + 1) * (3 ^ (m + 1) + 1) := by rw [hcyc_E]
      _ = 3 ^ (m + 1) * 2 ^ (k + 1) + 2 ^ (k + 1) := by ring

/-- There exist infinitely many pairwise non-isomorphic finite groups $G$ satisfying
$2 |C(G)| = |G| + 2$ and $\mathcal{O}_2(G) = 1$. -/
theorem infinitely_many_half_add_one_numInvolutions_eq_one :
    ∃ (f : ℕ → Type) (_ : ∀ m, Group (f m)) (_ : ∀ m, Finite (f m)),
      (∀ i j, i ≠ j → IsEmpty (f i ≃* f j)) ∧
      ∀ m, 2 * Group.numCyclicSubgroups (f m) = Nat.card (f m) + 2 ∧
        Group.numInvolutions (f m) = 1 := by
  let f : ℕ → Type := fun m ↦
    (Fin (m + 1) → Multiplicative (ZMod 3)) × (Fin 1 → Multiplicative (ZMod 2))
  refine ⟨f, fun _ ↦ inferInstance, fun _ ↦ inferInstance, ?_, ?_⟩
  · intro i j hij
    refine ⟨fun e ↦ hij ?_⟩
    have hcard : Nat.card (f i) = Nat.card (f j) := Nat.card_congr e.toEquiv
    have hcard_fn : ∀ m : ℕ, Nat.card (f m) = 3 ^ (m + 1) * 2 := fun m ↦ by
      simp [f]
    rw [hcard_fn i, hcard_fn j] at hcard
    have hpow : 3 ^ (i + 1) = 3 ^ (j + 1) :=
      Nat.mul_right_cancel (by decide : 0 < 2) hcard
    have hsucc : i + 1 = j + 1 := Nat.pow_right_injective (by decide : 2 ≤ 3) hpow
    omega
  · intro m
    have hcard_E : Nat.card (Fin (m + 1) → Multiplicative (ZMod 3)) = 3 ^ (m + 1) := by
      simp
    have hcard_fm : Nat.card (f m) = 3 ^ (m + 1) * 2 := by
      simp [f]
    have hcyc_E :
        2 * Group.numCyclicSubgroups (Fin (m + 1) → Multiplicative (ZMod 3)) =
          3 ^ (m + 1) + 1 := by
      rw [numCyclicSubgroups_elemAbelian_three, hcard_E]
    have hcyc_fm :
        Group.numCyclicSubgroups (f m) =
          2 ^ 1 * Group.numCyclicSubgroups (Fin (m + 1) → Multiplicative (ZMod 3)) :=
      numCyclicSubgroups_prod_elemAbelian_two (Fin (m + 1) → Multiplicative (ZMod 3)) 1
    refine ⟨?_, ?_⟩
    · rw [hcard_fm]
      calc 2 * Group.numCyclicSubgroups (f m)
          = 2 * (2 * Group.numCyclicSubgroups (Fin (m + 1) → Multiplicative (ZMod 3))) := by
              rw [hcyc_fm, pow_one]
        _ = 2 * (3 ^ (m + 1) + 1) := by rw [hcyc_E]
        _ = 3 ^ (m + 1) * 2 + 2 := by ring
    · dsimp only [f]
      rw [Group.numInvolutions_prod, numInvolutions_elemAbelian_three,
        numInvolutions_elemAbelian_two]
      decide

/-- There exist infinitely many pairwise non-isomorphic finite groups $G$ satisfying
$2 |C(G)| = |G|$. -/
theorem infinitely_many_half_card :
    ∃ (f : ℕ → Type) (_ : ∀ m, Group (f m)) (_ : ∀ m, Finite (f m)),
      (∀ i j, i ≠ j → IsEmpty (f i ≃* f j)) ∧
      ∀ m, 2 * Group.numCyclicSubgroups (f m) = Nat.card (f m) :=
  infinitely_many_card_div_prime 2 Nat.prime_two

/-- For any odd prime $p$ and prime $q \neq p$, there exist infinitely many pairwise non-isomorphic
finite groups $G$ satisfying $p^{q-1} |C(G)| = |G|$. -/
theorem infinitely_many_card_div_prime_pow {p q : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hq : q.Prime) (hqp : q ≠ p) :
    ∃ (f : ℕ → Type) (_ : ∀ m, Group (f m)) (_ : ∀ m, Finite (f m)),
      (∀ i j, i ≠ j → IsEmpty (f i ≃* f j)) ∧
      ∀ m, p ^ (q - 1) * Group.numCyclicSubgroups (f m) = Nat.card (f m) := by
  let f : ℕ → Type := fun m ↦
    ((ModularMaximalCyclicGroup 2 1 × (Fin m → Multiplicative (ZMod 2))) ×
      Multiplicative (ZMod q)) × Multiplicative (ZMod (p ^ (q - 1)))
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (p ^ (q - 1)) := ⟨pow_ne_zero (q - 1) hp.ne_zero⟩
  refine ⟨f, fun _ ↦ inferInstance, fun _ ↦ inferInstance, ?_, ?_⟩
  · intro i j hij
    refine ⟨fun e ↦ hij ?_⟩
    have hcard : Nat.card (f i) = Nat.card (f j) := Nat.card_congr e.toEquiv
    have hcard_fn : ∀ m : ℕ, Nat.card (f m) = 16 * 2 ^ m * q * p ^ (q - 1) := fun m ↦ by
      simp [f]
    rw [hcard_fn i, hcard_fn j] at hcard
    have h1 : 16 * 2 ^ i * q = 16 * 2 ^ j * q :=
      Nat.mul_right_cancel (pow_pos hp.pos (q - 1)) hcard
    have h2 : 16 * 2 ^ i = 16 * 2 ^ j := Nat.mul_right_cancel hq.pos h1
    have hpow : 2 ^ i = 2 ^ j := Nat.mul_left_cancel (by decide : 0 < 16) h2
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) hpow
  · intro m
    let Gm := ModularMaximalCyclicGroup 2 1 × (Fin m → Multiplicative (ZMod 2))
    let H := Gm × Multiplicative (ZMod q)
    have hcard_Gm : Nat.card Gm = 16 * 2 ^ m := by
      simp [Gm]
    have hcard_H : Nat.card H = 16 * 2 ^ m * q := by
      simp [H, Gm]
    have hcard_Z : Nat.card (Multiplicative (ZMod (p ^ (q - 1)))) = p ^ (q - 1) := by
      simp
    have hcard_fm : Nat.card (f m) = 16 * 2 ^ m * q * p ^ (q - 1) := by
      simp [f]
    have hdiv_q : q = 2 ∨ ¬ q ∣ Nat.card Gm := by
      by_cases hq2 : q = 2
      · exact Or.inl hq2
      · right
        rw [hcard_Gm, show 16 * 2 ^ m = 2 ^ (m + 4) by ring]
        intro hdvd
        rcases (Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow hdvd) with rfl | rfl
        · exact hq.ne_one rfl
        · exact hq2 rfl
    have hcyc_H : Group.numCyclicSubgroups H = 2 * (2 ^ m * 8) := by
      change Group.numCyclicSubgroups (Gm × Multiplicative (ZMod q)) = 2 * (2 ^ m * 8)
      rw [numCyclicSubgroups_prod_prime hq hdiv_q,
        numCyclicSubgroups_prod_elemAbelian_two,
        numCyclicSubgroups_modularMaximalCyclicGroup_two_one]
    have hp_ne2 : 2 ≠ p := by
      rintro rfl
      exact absurd hp_odd (by decide)
    have hcop2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr hp_ne2
    have hcop16 : Nat.Coprime 16 p := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
      exact hcop2.pow_left 4
    have hcop_q : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr hqp
    have hcop_H : (Nat.card H).Coprime (Nat.card (Multiplicative (ZMod (p ^ (q - 1))))) := by
      rw [hcard_H, hcard_Z]
      exact ((hcop16.mul_left (hcop2.pow_left m)).mul_left hcop_q).pow_right (q - 1)
    have hcyc_Z : Group.numCyclicSubgroups (Multiplicative (ZMod (p ^ (q - 1)))) = q := by
      rw [Group.numCyclicSubgroups_multiplicative_zmod, ArithmeticFunction.sigma_zero_apply,
        Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      have hq1 : 1 ≤ q := hq.one_lt.le
      omega
    have hcyc_fm : Group.numCyclicSubgroups (f m) = 2 * (2 ^ m * 8) * q := by
      change Group.numCyclicSubgroups (H × Multiplicative (ZMod (p ^ (q - 1)))) =
        2 * (2 ^ m * 8) * q
      rw [Group.numCyclicSubgroups_prod_of_coprime H (Multiplicative (ZMod (p ^ (q - 1)))) hcop_H,
        hcyc_H, hcyc_Z]
    rw [hcard_fm, hcyc_fm]
    ring

/-- **Main existence theorem for cyclic-subgroup proportions**:
for any odd prime $p$,
1. there exist infinitely many pairwise non-isomorphic finite groups $G$ with $2 |C(G)| = |G|$;
2. for every prime $q \neq p$, there exist infinitely many pairwise non-isomorphic finite groups
   $G$ with $p^{q-1} |C(G)| = |G|$;
3. for every $k \in \mathbb{N}$, there exist infinitely many pairwise non-isomorphic finite groups
   $G$ with $2 |C(G)| = |G| + 2^{k+1}$. -/
theorem theorem_mainresult (p : ℕ) (hp : p.Prime) (hp_odd : Odd p) :
    (∃ (f : ℕ → Type) (_ : ∀ m, Group (f m)) (_ : ∀ m, Finite (f m)),
      (∀ i j, i ≠ j → IsEmpty (f i ≃* f j)) ∧
      ∀ m, 2 * Group.numCyclicSubgroups (f m) = Nat.card (f m)) ∧
    (∀ q : ℕ, q.Prime → q ≠ p →
      ∃ (f : ℕ → Type) (_ : ∀ m, Group (f m)) (_ : ∀ m, Finite (f m)),
        (∀ i j, i ≠ j → IsEmpty (f i ≃* f j)) ∧
        ∀ m, p ^ (q - 1) * Group.numCyclicSubgroups (f m) = Nat.card (f m)) ∧
    (∀ k : ℕ, ∃ (f : ℕ → Type) (_ : ∀ m, Group (f m)) (_ : ∀ m, Finite (f m)),
      (∀ i j, i ≠ j → IsEmpty (f i ≃* f j)) ∧
      ∀ m, 2 * Group.numCyclicSubgroups (f m) = Nat.card (f m) + 2 ^ (k + 1)) :=
  ⟨infinitely_many_half_card, fun _ hq hqp ↦ infinitely_many_card_div_prime_pow hp hp_odd hq hqp,
    infinitely_many_half_add_two_pow⟩

end InfiniteFamilies

end Papers.arxiv_2506_21163

end
