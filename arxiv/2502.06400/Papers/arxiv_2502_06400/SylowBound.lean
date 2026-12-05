module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Shi, Wenjing Liu, "A note on
   Frobenius quotient for prime-power divisor of the exponent of finite groups",
   arXiv:2502.06400, https://arxiv.org/abs/2502.06400. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Order.OrderType
public import Mathlib.GroupTheory.Sylow

import PaperLib.GroupTheory.Order.MinMax

/-!
# Cyclic Sylow Frobenius-Quotient Lower Bounds and Reductions

This module establishes quantitative lower bounds on prime-power power-solution loci
$S_{q^m}(G) = \{x \in G \mid x^{q^m} = 1\}$ (`Monoid.powSolSet`) in finite groups having a cyclic
Sylow $q$-subgroup, together with the Sylow cyclicity, normality, and index-$2$ maximal-subgroup
normality reductions under bounded Frobenius quotients $e_G(n) \le q \cdot n$.

## Main declarations

- `Papers.arxiv_2502_06400.sylow_pow_add_pred_mul_le_natCard_powSolSet`: if $q \mid |G|$ is
  prime and $Q \in \mathrm{Syl}_q(G)$ is cyclic of order $q^m$ ($m \ge 1$) with
  $t = |\mathrm{Syl}_q(G)|$, then
  $|S_{|Q|}(G)| = |S_{q^m}(G)| \ge q^m + (t - 1)(q^m - q^{m-1})$.
- `Papers.arxiv_2502_06400.sylow_card_add_pred_card_sylow_mul_le_exponentType`: exponent-type
  form $|Q| + (|\mathrm{Syl}_q(G)| - 1)(|Q| - |Q|/q) \le e_G(|Q|)$.
- `Papers.arxiv_2502_06400.sylow_exponent_prime_pow_and_dvd`,
  `Papers.arxiv_2502_06400.sylow_isPrimePow_exponent_and_dvd`: prime-power and
  exponent-divisibility properties of $\mathrm{exp}(P)$ for a Sylow $p$-subgroup $P$.
- `Papers.arxiv_2502_06400.sylow_isCyclic_of_exponentType_le`: a Sylow $p$-subgroup $P$ with
  $q < p$ and $e_G(\mathrm{exp}(P)) \le q \cdot \mathrm{exp}(P)$ is cyclic.
- `Papers.arxiv_2502_06400.sylow_normal_of_isCyclic_of_exponentType_le`: a cyclic Sylow
  $p$-subgroup $P$ with $p \mid |G|$, $q < p$, and $e_G(|P|) \le q \cdot |P|$ is normal in $G$.
- `Papers.arxiv_2502_06400.sylow_normal_of_card_eq_prime_mul_exponent_of_exponentType_le`: a Sylow
  $q$-subgroup $Q$ with $|Q| = q \cdot \mathrm{exp}(Q)$ and
  $e_G(\mathrm{exp}(Q)) \le q \cdot \mathrm{exp}(Q)$ is normal.
- `Papers.arxiv_2502_06400.sylow_eq_two_and_card_sylow_eq_three_of_not_normal`: when $q$ is the
  least prime divisor of $|G|$ and a cyclic Sylow $q$-subgroup $Q$ is not normal with
  $e_G(|Q|) \le q \cdot |Q|$, one has $q = 2$, $|\mathrm{Syl}_2(G)| = 3$, and $3 \mid |G|$.
- `Papers.arxiv_2502_06400.sylow_exists_unique_maximal_normal_of_card_sylow_eq_three`: when
  $Q \in \mathrm{Syl}_2(G)$ is cyclic of order $2^m$ ($m \ge 1$), $|\mathrm{Syl}_2(G)| = 3$, and
  $e_G(2^m) \le 2 \cdot 2^m$, the unique maximal subgroup $Q_0 \le Q$ of order $2^{m-1}$ is normal
  in $G$.

## Source correspondence

- `main.tex` (`arXiv:2502.06400`):
  - Section 2: `sylow_pow_add_pred_mul_le_natCard_powSolSet`,
    `sylow_card_add_pred_card_sylow_mul_le_exponentType`.
  - Section 3, Case 2: `sylow_exponent_prime_pow_and_dvd`,
    `sylow_isPrimePow_exponent_and_dvd`, `sylow_isCyclic_of_exponentType_le`,
    `sylow_normal_of_isCyclic_of_exponentType_le`,
    `sylow_normal_of_card_eq_prime_mul_exponent_of_exponentType_le`,
    `sylow_eq_two_and_card_sylow_eq_three_of_not_normal`,
    `sylow_exists_unique_maximal_normal_of_card_sylow_eq_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_06400

private lemma one_le_of_prime_dvd_card {G : Type*} [Group G] [Finite G]
    {q m : ℕ} (hq : q.Prime) (hq_dvd : q ∣ Nat.card G)
    (Q : Sylow q G) (hQ_card : Nat.card Q = q ^ m) : 1 ≤ m := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_dvd_Q : q ∣ Nat.card Q := Q.dvd_card_of_dvd_card hq_dvd
  rw [hQ_card] at hq_dvd_Q
  rcases m with _ | m'
  · exfalso
    rw [pow_zero] at hq_dvd_Q
    exact hq.not_dvd_one hq_dvd_Q
  · exact Nat.succ_le_succ (Nat.zero_le m')

private lemma isCyclic_and_natCard_eq_of_sylow {G : Type*} [Group G] [Finite G]
    {q m : ℕ} (hq : q.Prime) (Q : Sylow q G) [IsCyclic Q] (hQ_card : Nat.card Q = q ^ m)
    (Q' : Sylow q G) : IsCyclic Q' ∧ Nat.card Q' = q ^ m := by
  have : Fact q.Prime := ⟨hq⟩
  let e : Q ≃* Q' := Q.equiv Q'
  exact ⟨isCyclic_of_surjective e.toMonoidHom e.surjective,
    (Nat.card_congr e.toEquiv).symm.trans hQ_card⟩

private lemma natCard_zpowers_eq_sub {G : Type*} [Group G] [Finite G]
    {q m : ℕ} (hq : q.Prime) (hm : 1 ≤ m) (Q' : Sylow q G) [IsCyclic Q']
    (hQ'_card : Nat.card Q' = q ^ m) :
    Nat.card {x : G | Subgroup.zpowers x = (Q' : Subgroup G)} = q ^ m - q ^ (m - 1) := by
  classical
  let _ := Fintype.ofFinite Q'
  let e : {x : G | Subgroup.zpowers x = (Q' : Subgroup G)} ≃ {y : Q' // orderOf y = q ^ m} :=
    { toFun := fun x ↦
        have hxQ' : x.1 ∈ (Q' : Subgroup G) :=
          (SetLike.ext_iff.mp x.2 x.1).mp (Subgroup.mem_zpowers x.1)
        ⟨⟨x.1, hxQ'⟩, by
          rw [Subgroup.orderOf_mk, ← Nat.card_zpowers, x.2, hQ'_card]⟩
      invFun := fun y ↦
        ⟨y.1.1, by
          refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr y.1.2) ?_
          have hord : orderOf (y.1 : G) = q ^ m := (Subgroup.orderOf_coe y.1).trans y.2
          rw [Nat.card_zpowers, hord, hQ'_card]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdvd : q ^ m ∣ Fintype.card Q' := by
    rw [← Nat.card_eq_fintype_card, hQ'_card]
  have htot := IsCyclic.card_orderOf_eq_totient hdvd
  rw [Nat.totient_prime_pow hq hm, Nat.mul_sub_left_distrib, mul_one, ← pow_succ,
    Nat.sub_add_cancel hm] at htot
  convert htot using 2

private lemma sylow_union_genSet_subset_and_card {G : Type*} [Group G] [Finite G]
    {q m : ℕ} (hq : q.Prime) (hm : 1 ≤ m) (Q : Sylow q G) [IsCyclic Q]
    (hQ_card : Nat.card Q = q ^ m) :
    ∃ S : Finset G,
      (∀ x : G, x ∈ S ↔ x ∈ (Q : Subgroup G) ∨
        ∃ Q' : Sylow q G, Q' ≠ Q ∧ Subgroup.zpowers x = (Q' : Subgroup G)) ∧
      (S : Set G) ⊆ Monoid.powSolSet (q ^ m) G ∧
      S.card = q ^ m + (Nat.card (Sylow q G) - 1) * (q ^ m - q ^ (m - 1)) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Sylow q G)
  let S₀ : Finset G := (Q : Set G).toFinset
  let gen : Sylow q G → Finset G := fun Q' ↦
    ({x : G | Subgroup.zpowers x = (Q' : Subgroup G)} : Set G).toFinset
  let S : Finset G := S₀ ∪ (Finset.univ.erase Q).biUnion gen
  have hS_mem : ∀ x : G, x ∈ S ↔ x ∈ (Q : Subgroup G) ∨
      ∃ Q' : Sylow q G, Q' ≠ Q ∧ Subgroup.zpowers x = (Q' : Subgroup G) := by
    intro x
    simp only [S, S₀, gen, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase,
      Finset.mem_univ, and_true, Set.mem_toFinset, SetLike.mem_coe, Set.mem_ofPred_eq]
    rfl
  have hQ'_prop : ∀ Q' : Sylow q G, IsCyclic Q' ∧ Nat.card Q' = q ^ m :=
    isCyclic_and_natCard_eq_of_sylow hq Q hQ_card
  have hS_sub : (S : Set G) ⊆ Monoid.powSolSet (q ^ m) G := by
    intro x hx
    rw [Finset.mem_coe, hS_mem] at hx
    rw [Monoid.mem_powSolSet_iff]
    rcases hx with hxQ | ⟨Q', _, hxQ'⟩
    · have hpow : (⟨x, hxQ⟩ : (Q : Subgroup G)) ^ Nat.card Q = 1 := pow_card_eq_one'
      have hpow' := congrArg Subtype.val hpow
      simpa only [Subgroup.coe_pow, OneMemClass.coe_one, hQ_card] using hpow'
    · have hxmem : x ∈ (Q' : Subgroup G) := hxQ' ▸ Subgroup.mem_zpowers x
      have hpow : (⟨x, hxmem⟩ : (Q' : Subgroup G)) ^ Nat.card Q' = 1 := pow_card_eq_one'
      have hpow' := congrArg Subtype.val hpow
      simpa only [Subgroup.coe_pow, OneMemClass.coe_one, (hQ'_prop Q').2] using hpow'
  have hdisj_bi : (Finset.univ.erase Q : Set (Sylow q G)).PairwiseDisjoint gen := by
    intro Q₁ _ Q₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    simp only [gen, Set.mem_toFinset, Set.mem_ofPred_eq] at hx₁ hx₂
    exact hne (Sylow.ext (hx₁.symm.trans hx₂))
  have hdisj_S₀ : Disjoint S₀ ((Finset.univ.erase Q).biUnion gen) := by
    rw [Finset.disjoint_left]
    intro x hx₀ hxbi
    simp only [S₀, Set.mem_toFinset, SetLike.mem_coe] at hx₀
    simp only [gen, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
      Set.mem_toFinset, Set.mem_ofPred_eq] at hxbi
    obtain ⟨Q', hQ'_ne, hQ'_eq⟩ := hxbi
    have hle : (Q' : Subgroup G) ≤ (Q : Subgroup G) := hQ'_eq ▸ Subgroup.zpowers_le.mpr hx₀
    exact hQ'_ne (Sylow.ext (Subgroup.eq_of_le_of_card_ge hle
      (by rw [(hQ'_prop Q').2, hQ_card])))
  have hS₀_card : S₀.card = q ^ m := by
    rw [← Set.ncard_coe_finset, show (S₀ : Set G) = (Q : Set G) by simp [S₀],
      ← Nat.card_coe_set_eq]
    exact hQ_card
  have hgen_card : ∀ Q' ∈ Finset.univ.erase Q, (gen Q').card = q ^ m - q ^ (m - 1) := by
    intro Q' _
    have : IsCyclic Q' := (hQ'_prop Q').1
    rw [← Set.ncard_coe_finset, show (gen Q' : Set G) =
        {x : G | Subgroup.zpowers x = (Q' : Subgroup G)} by simp [gen],
      ← Nat.card_coe_set_eq]
    exact natCard_zpowers_eq_sub hq hm Q' (hQ'_prop Q').2
  have hcard : S.card = q ^ m + (Nat.card (Sylow q G) - 1) * (q ^ m - q ^ (m - 1)) := by
    rw [Finset.card_union_of_disjoint hdisj_S₀, hS₀_card, Finset.card_biUnion hdisj_bi,
      Finset.sum_congr rfl hgen_card, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ Q), Finset.card_univ, Nat.card_eq_fintype_card]
  exact ⟨S, hS_mem, hS_sub, hcard⟩

/-- If $q$ is a prime divisor of $|G|$ and $Q \in \mathrm{Syl}_q(G)$ is cyclic of order
$q^m$ where $G$ has exactly $t$ Sylow $q$-subgroups, then
$|S_{|Q|}(G)| = |S_{q^m}(G)| \ge q^m + (t - 1)(q^m - q^{m-1})$. -/
theorem sylow_pow_add_pred_mul_le_natCard_powSolSet {G : Type*} [Group G] [Finite G]
    {q m t : ℕ} (hq : q.Prime) (hq_dvd : q ∣ Nat.card G)
    (Q : Sylow q G) [IsCyclic Q] (hQ_card : Nat.card Q = q ^ m)
    (ht : Nat.card (Sylow q G) = t) :
    Nat.card (Monoid.powSolSet (Nat.card Q) G) = Nat.card (Monoid.powSolSet (q ^ m) G) ∧
      q ^ m + (t - 1) * (q ^ m - q ^ (m - 1)) ≤ Nat.card (Monoid.powSolSet (q ^ m) G) := by
  classical
  let _ := Fintype.ofFinite G
  have hm : 1 ≤ m := one_le_of_prime_dvd_card hq hq_dvd Q hQ_card
  obtain ⟨S, _, hS_sub, hS_card⟩ := sylow_union_genSet_subset_and_card hq hm Q hQ_card
  refine ⟨by rw [hQ_card], ?_⟩
  rw [← ht, ← hS_card]
  have hsub_fin : S ⊆ (Monoid.powSolSet (q ^ m) G).toFinset := fun x hx ↦
    Set.mem_toFinset.mpr (hS_sub hx)
  have hle_fin := Finset.card_le_card hsub_fin
  exact hle_fin.trans_eq (by rw [← Set.ncard_coe_finset, Set.coe_toFinset, ← Nat.card_coe_set_eq])

/-- Exponent-type form of the cyclic Sylow lower bound: if $q \mid |G|$ is prime and
$Q \in \mathrm{Syl}_q(G)$ is cyclic, then
$|Q| + (|\mathrm{Syl}_q(G)| - 1)(|Q| - |Q| / q) \le e_G(|Q|)$. -/
theorem sylow_card_add_pred_card_sylow_mul_le_exponentType {G : Type*} [Group G] [Finite G]
    {q : ℕ} (hq : q.Prime) (hq_dvd : q ∣ Nat.card G) (Q : Sylow q G) [IsCyclic Q] :
    Nat.card Q + (Nat.card (Sylow q G) - 1) * (Nat.card Q - Nat.card Q / q) ≤
      Monoid.exponentType G (Nat.card Q) := by
  have : Fact q.Prime := ⟨hq⟩
  let m : ℕ := (Nat.card G).factorization q
  have hQ_card : Nat.card Q = q ^ m := Q.card_eq_multiplicity
  have hm : 1 ≤ m := one_le_of_prime_dvd_card hq hq_dvd Q hQ_card
  have hdiv : q ^ m / q = q ^ (m - 1) := by
    nth_rw 2 [← pow_one q]
    exact Nat.pow_div hm hq.pos
  obtain ⟨heq, hle⟩ :=
    sylow_pow_add_pred_mul_le_natCard_powSolSet hq hq_dvd Q hQ_card rfl
  rw [Monoid.exponentType_def, heq, hQ_card, hdiv]
  exact hle

/-- For any finite group $G$, prime $p$, and Sylow $p$-subgroup $P$, the exponent $\mathrm{exp}(P)$
is either $1$ or a prime power, and divides $\mathrm{exp}(G)$. -/
theorem sylow_exponent_prime_pow_and_dvd {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (P : Sylow p G) :
    (Monoid.exponent P = 1 ∨ IsPrimePow (Monoid.exponent P)) ∧
      Monoid.exponent P ∣ Monoid.exponent G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := P.isPGroup.exists_exponent_eq_pow
  refine ⟨?_, Monoid.exponent_dvd_of_monoidHom P.toSubgroup.subtype P.toSubgroup.subtype_injective⟩
  rcases k with _ | k'
  · left; rw [hk, pow_zero]
  · right; rw [hk]; exact hp.isPrimePow.pow (Nat.succ_ne_zero k')

/-- When $p \mid |G|$ is prime and $P \in \mathrm{Syl}_p(G)$, $\mathrm{exp}(P)$ is a prime power
dividing $\mathrm{exp}(G)$. -/
theorem sylow_isPrimePow_exponent_and_dvd {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ Nat.card G) (P : Sylow p G) :
    IsPrimePow (Monoid.exponent P) ∧ Monoid.exponent P ∣ Monoid.exponent G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hpow, hdvd⟩ := sylow_exponent_prime_pow_and_dvd hp P
  have hp_dvd_P : p ∣ Nat.card P := P.dvd_card_of_dvd_card hp_dvd
  have hcard_gt : 1 < Nat.card P := hp.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos hp_dvd_P)
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp hcard_gt
  have hexp_gt : 1 < Monoid.exponent P := Monoid.one_lt_exponent
  exact ⟨hpow.resolve_left hexp_gt.ne', hdvd⟩

/-- If $G$ is finite, $p$ is prime, $q < p$, and a Sylow $p$-subgroup $P$ satisfies
$e_G(\mathrm{exp}(P)) \le q \cdot \mathrm{exp}(P)$, then $P$ is cyclic. -/
theorem sylow_isCyclic_of_exponentType_le {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hqp : q < p) (P : Sylow p G)
    (hle : Monoid.exponentType G (Monoid.exponent P) ≤ q * Monoid.exponent P) :
    IsCyclic P := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  by_contra hnc
  have : Group.IsNilpotent P := P.isPGroup.isNilpotent
  obtain ⟨g, hg⟩ := Group.exists_orderOf_eq_exponent_of_finite_of_isNilpotent P
  have hexp_ne_card : Monoid.exponent P ≠ Nat.card P := fun heq ↦
    hnc (isCyclic_of_orderOf_eq_card g (hg.trans heq))
  obtain ⟨r, hr⟩ := Group.exponent_dvd_nat_card (G := P)
  have hcard_pos : 0 < Nat.card P := Nat.card_pos
  have hr_ne_zero : r ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hr; exact hcard_pos.ne' hr
  have hr_ne_one : r ≠ 1 := fun h1 ↦ by
    rw [h1, mul_one] at hr; exact hexp_ne_card hr.symm
  obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
  have hr_dvd_pow : r ∣ p ^ k := by rw [← hk, hr]; exact dvd_mul_left r (Monoid.exponent P)
  have hmin_prime : r.minFac.Prime := Nat.minFac_prime hr_ne_one
  have hmin_dvd_pow : r.minFac ∣ p ^ k := (Nat.minFac_dvd r).trans hr_dvd_pow
  have hmin_eq_p : r.minFac = p :=
    (Nat.prime_dvd_prime_iff_eq hmin_prime hp).mp (hmin_prime.dvd_of_dvd_pow hmin_dvd_pow)
  have hp_dvd_r : p ∣ r := hmin_eq_p ▸ Nat.minFac_dvd r
  have hp_le_r : p ≤ r := Nat.le_of_dvd (Nat.pos_of_ne_zero hr_ne_zero) hp_dvd_r
  have hmul_le_card : p * Monoid.exponent P ≤ Nat.card P := by
    rw [hr, mul_comm (Monoid.exponent P) r]
    exact Nat.mul_le_mul_right (Monoid.exponent P) hp_le_r
  let _ := Fintype.ofFinite G
  have hsub : (P : Set G) ⊆ Monoid.powSolSet (Monoid.exponent P) G := fun x hx ↦ by
    rw [Monoid.mem_powSolSet_iff]
    exact Subgroup.pow_exponent_eq_one hx
  have hcard_le_exp : Nat.card P ≤ Monoid.exponentType G (Monoid.exponent P) := by
    rw [Monoid.exponentType_def, Nat.card_coe_set_eq]
    refine le_trans ?_ (Set.ncard_le_ncard hsub (Set.toFinite _))
    rw [← Nat.card_coe_set_eq]
    exact le_rfl
  have hchain : p * Monoid.exponent P ≤ q * Monoid.exponent P :=
    (hmul_le_card.trans hcard_le_exp).trans hle
  have hexp_pos : 0 < Monoid.exponent P := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  exact (Nat.not_le_of_gt hqp) (Nat.le_of_mul_le_mul_right hchain hexp_pos)

/-- If $G$ is finite, $p \mid |G|$ is prime, $q < p$, and a Sylow $p$-subgroup $P$ is cyclic with
$e_G(|P|) \le q \cdot |P|$, then $P \trianglelefteq G$. -/
theorem sylow_normal_of_isCyclic_of_exponentType_le {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hp_dvd : p ∣ Nat.card G) (hqp : q < p)
    (P : Sylow p G) [IsCyclic P]
    (hle : Monoid.exponentType G (Nat.card P) ≤ q * Nat.card P) :
    (P : Subgroup G).Normal := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hnn
  have ht_ne_one : Nat.card (Sylow p G) ≠ 1 := fun h1 ↦ by
    have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp h1).1
    exact hnn (Sylow.normal_of_subsingleton P)
  have ht_pos : 0 < Nat.card (Sylow p G) := Nat.card_pos
  have hp_dvd_pred : p ∣ Nat.card (Sylow p G) - 1 :=
    (Nat.modEq_iff_dvd' ht_pos).mp (card_sylow_modEq_one p G).symm
  have hp_le_pred : p ≤ Nat.card (Sylow p G) - 1 := Nat.le_of_dvd (by omega) hp_dvd_pred
  have hbound := sylow_card_add_pred_card_sylow_mul_le_exponentType hp hp_dvd P
  have hp_dvd_P : p ∣ Nat.card P := P.dvd_card_of_dvd_card hp_dvd
  have hmul_eq : Nat.card P + p * (Nat.card P - Nat.card P / p) = p * Nat.card P := by
    have hdiv : p * (Nat.card P / p) = Nat.card P := Nat.mul_div_cancel' hp_dvd_P
    have hle_mul : Nat.card P ≤ p * Nat.card P := Nat.le_mul_of_pos_left (Nat.card P) hp.pos
    rw [Nat.mul_sub_left_distrib, hdiv]
    omega
  have hstep : p * Nat.card P ≤
      Nat.card P + (Nat.card (Sylow p G) - 1) * (Nat.card P - Nat.card P / p) := by
    rw [← hmul_eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hp_le_pred) (Nat.card P)
  have hchain : p * Nat.card P ≤ q * Nat.card P := (hstep.trans hbound).trans hle
  exact (Nat.not_le_of_gt hqp) (Nat.le_of_mul_le_mul_right hchain Nat.card_pos)

/-- If $G$ is finite, $q$ is prime, and $Q \in \mathrm{Syl}_q(G)$ satisfies
$|Q| = q \cdot \mathrm{exp}(Q)$ and $e_G(\mathrm{exp}(Q)) \le q \cdot \mathrm{exp}(Q)$, then
$Q \trianglelefteq G$. -/
theorem sylow_normal_of_card_eq_prime_mul_exponent_of_exponentType_le {G : Type*} [Group G]
    [Finite G] {q : ℕ} (hq : q.Prime) (Q : Sylow q G)
    (hcard : Nat.card Q = q * Monoid.exponent Q)
    (hle : Monoid.exponentType G (Monoid.exponent Q) ≤ q * Monoid.exponent Q) :
    (Q : Subgroup G).Normal := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  by_contra hnn
  have hnot_sub : ¬ Subsingleton (Sylow q G) := fun _ ↦ hnn (Sylow.normal_of_subsingleton Q)
  have : Nontrivial (Sylow q G) := not_subsingleton_iff_nontrivial.mp hnot_sub
  obtain ⟨Q', hQ'_ne⟩ := exists_ne Q
  have hnot_le : ¬ ((Q' : Subgroup G) ≤ (Q : Subgroup G)) := fun hle_sub ↦
    hQ'_ne (Sylow.ext (Subgroup.eq_of_le_of_card_ge hle_sub
      (by rw [Q'.card_eq_multiplicity, Q.card_eq_multiplicity])))
  obtain ⟨x, hxQ', hx_not_Q⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  have hexp_eq : Monoid.exponent Q' = Monoid.exponent Q :=
    Monoid.exponent_eq_of_mulEquiv (Q'.equiv Q)
  have hx_sol : x ∈ Monoid.powSolSet (Monoid.exponent Q) G := by
    rw [Monoid.mem_powSolSet_iff, ← hexp_eq]
    exact Subgroup.pow_exponent_eq_one hxQ'
  have hQ_sub : (Q : Set G) ⊆ Monoid.powSolSet (Monoid.exponent Q) G := fun y hy ↦ by
    rw [Monoid.mem_powSolSet_iff]
    exact Subgroup.pow_exponent_eq_one hy
  let _ := Fintype.ofFinite G
  have hssub : (Q : Set G).toFinset ⊂ (Monoid.powSolSet (Monoid.exponent Q) G).toFinset := by
    rw [Finset.ssubset_iff_of_subset fun y hy ↦
      Set.mem_toFinset.mpr (hQ_sub (Set.mem_toFinset.mp hy))]
    exact ⟨x, Set.mem_toFinset.mpr hx_sol, by simpa only [Set.mem_toFinset, SetLike.mem_coe]⟩
  have hlt := Finset.card_lt_card hssub
  rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, Set.coe_toFinset, Set.coe_toFinset,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Monoid.exponentType_def] at hlt
  have hlt' : Nat.card Q < Monoid.exponentType G (Monoid.exponent Q) := hlt
  rw [hcard] at hlt'
  omega

/-- If $G$ is finite, $q$ is the smallest prime divisor of $|G|$, and $Q \in \mathrm{Syl}_q(G)$ is
cyclic, non-normal, and satisfies $e_G(|Q|) \le q \cdot |Q|$, then $q = 2$,
$|\mathrm{Syl}_q(G)| = 3$, and $3 \mid |G|$. -/
theorem sylow_eq_two_and_card_sylow_eq_three_of_not_normal {G : Type*} [Group G] [Finite G]
    {q : ℕ} (hq : q.Prime) (hq_dvd : q ∣ Nat.card G)
    (hq_min : ∀ p, p.Prime → p ∣ Nat.card G → q ≤ p)
    (Q : Sylow q G) [IsCyclic Q] (hnn : ¬ (Q : Subgroup G).Normal)
    (hle : Monoid.exponentType G (Nat.card Q) ≤ q * Nat.card Q) :
    q = 2 ∧ Nat.card (Sylow q G) = 3 ∧ 3 ∣ Nat.card G := by
  have : Fact q.Prime := ⟨hq⟩
  let m : ℕ := (Nat.card G).factorization q
  have hQ_card : Nat.card Q = q ^ m := Q.card_eq_multiplicity
  have hm : 1 ≤ m := one_le_of_prime_dvd_card hq hq_dvd Q hQ_card
  have ht_ne_one : Nat.card (Sylow q G) ≠ 1 := fun h1 ↦ by
    have : Subsingleton (Sylow q G) := (Nat.card_eq_one_iff_unique.mp h1).1
    exact hnn (Sylow.normal_of_subsingleton Q)
  have ht_pos : 0 < Nat.card (Sylow q G) := Nat.card_pos
  have hq_dvd_pred : q ∣ Nat.card (Sylow q G) - 1 :=
    (Nat.modEq_iff_dvd' ht_pos).mp (card_sylow_modEq_one q G).symm
  obtain ⟨h, hh⟩ := hq_dvd_pred
  have hh_pos : 1 ≤ h := by
    by_contra hh0
    have h0 : h = 0 := by omega
    rw [h0, mul_zero] at hh
    omega
  have hpow_le := (sylow_pow_add_pred_mul_le_natCard_powSolSet hq hq_dvd Q hQ_card rfl).2
  rw [← Monoid.exponentType_def, ← hQ_card] at hpow_le
  have hle' : q ^ m + (Nat.card (Sylow q G) - 1) * (q ^ m - q ^ (m - 1)) ≤ q * q ^ m := by
    have h1 := hpow_le.trans hle
    rwa [hQ_card] at h1
  have hmul_sub : q * (q ^ m - q ^ (m - 1)) = (q - 1) * q ^ m := by
    have hpow : q * q ^ (m - 1) = q ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
    rw [Nat.mul_sub_left_distrib, hpow, Nat.sub_mul, one_mul]
  have hrew : q ^ m + (Nat.card (Sylow q G) - 1) * (q ^ m - q ^ (m - 1)) =
      (1 + h * (q - 1)) * q ^ m := by
    rw [hh, mul_comm q h, mul_assoc, hmul_sub, Nat.add_mul, one_mul, mul_assoc]
  rw [hrew] at hle'
  have hcoeff : 1 + h * (q - 1) ≤ q :=
    Nat.le_of_mul_le_mul_right hle' (pow_pos hq.pos m)
  have hq_two : 2 ≤ q := hq.two_le
  have hh_eq_one : h = 1 := by
    by_contra hh_ne
    have hh_ge_two : 2 ≤ h := by omega
    have h2 : 1 + 2 * (q - 1) ≤ 1 + h * (q - 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right (q - 1) hh_ge_two) 1
    omega
  have ht_eq : Nat.card (Sylow q G) = q + 1 := by
    rw [hh_eq_one, mul_one] at hh
    omega
  have ht_dvd_G : q + 1 ∣ Nat.card G := by
    rw [← ht_eq]
    exact Q.card_dvd_index.trans Q.toSubgroup.index_dvd_card
  have hq_eq_two : q = 2 := by
    by_contra hq_ne
    have hodd : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hq_ne
      · exact hodd
    have h2_dvd : 2 ∣ q + 1 := by omega
    have hq_le_two : q ≤ 2 := hq_min 2 Nat.prime_two (h2_dvd.trans ht_dvd_G)
    omega
  subst hq_eq_two
  exact ⟨rfl, ht_eq, ht_dvd_G⟩

/-- If $G$ is finite, $Q \in \mathrm{Syl}_2(G)$ is cyclic of order $2^m$ ($m \ge 1$),
$|\mathrm{Syl}_2(G)| = 3$, and $e_G(2^m) \le 2 \cdot 2^m$, then the unique maximal subgroup
$Q_0 \le Q$ of order $2^{m - 1}$ is normal in $G$. -/
theorem sylow_exists_unique_maximal_normal_of_card_sylow_eq_three {G : Type*} [Group G] [Finite G]
    {m : ℕ} (Q : Sylow 2 G) [IsCyclic Q] (hQ_card : Nat.card Q = 2 ^ m)
    (hm : 1 ≤ m) (ht : Nat.card (Sylow 2 G) = 3)
    (hle : Monoid.exponentType G (2 ^ m) ≤ 2 * 2 ^ m) :
    ∃ Q₀ : Subgroup G,
      Q₀ ≤ (Q : Subgroup G) ∧ Nat.card Q₀ = 2 ^ (m - 1) ∧ Q₀.Normal ∧
        ∀ H : Subgroup G, H < (Q : Subgroup G) → H ≤ Q₀ := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨g, hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq (Q : Subgroup G)).mp inferInstance
  let Q₀ : Subgroup G := Subgroup.zpowers (g ^ 2)
  have hg_ord : orderOf g = 2 ^ m := by
    rw [← Nat.card_zpowers, hg, hQ_card]
  have hQ₀_le : Q₀ ≤ (Q : Subgroup G) := by
    rw [← hg]
    exact Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) 2)
  have h2_dvd_pow : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  have hQ₀_card : Nat.card Q₀ = 2 ^ (m - 1) := by
    rw [Nat.card_zpowers, orderOf_pow g, hg_ord, Nat.gcd_eq_right h2_dvd_pow,
      Nat.pow_div hm (by decide)]
  have hQ₀_max : ∀ H : Subgroup G, H < (Q : Subgroup G) → H ≤ Q₀ := by
    intro H hH_lt
    have hH_card_lt : Nat.card H < 2 ^ m := hQ_card ▸ Subgroup.card_lt_of_lt hH_lt
    have hH_dvd : Nat.card H ∣ 2 ^ m := hQ_card ▸ Subgroup.card_dvd_of_le hH_lt.le
    obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hH_dvd
    have hk_lt : k < m := (Nat.pow_lt_pow_iff_right one_lt_two).mp (hk_eq ▸ hH_card_lt)
    have hk_le : k ≤ m - 1 := by omega
    have hH_dvd_Q₀ : Nat.card H ∣ Nat.card Q₀ := by
      rw [hk_eq, hQ₀_card]
      exact pow_dvd_pow 2 hk_le
    have hsub_le : H.subgroupOf (Q : Subgroup G) ≤ Q₀.subgroupOf (Q : Subgroup G) := by
      rw [IsCyclic.subgroup_le_iff_card_dvd]
      have he1 : Nat.card (H.subgroupOf (Q : Subgroup G)) = Nat.card H :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH_lt.le).toEquiv
      have he2 : Nat.card (Q₀.subgroupOf (Q : Subgroup G)) = Nat.card Q₀ :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ₀_le).toEquiv
      rwa [he1, he2]
    intro x hx
    exact hsub_le (show (⟨x, hH_lt.le hx⟩ : Q) ∈ H.subgroupOf (Q : Subgroup G) from hx)
  obtain ⟨S, hS_mem, hS_sub, hS_card⟩ :=
    sylow_union_genSet_subset_and_card Nat.prime_two hm Q hQ_card
  have hS_eq_card : S.card = 2 * 2 ^ m := by
    have h2pow : 2 * 2 ^ (m - 1) = 2 ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    rw [hS_card, ht]
    omega
  have hS_sub_fin : S ⊆ (Monoid.powSolSet (2 ^ m) G).toFinset := fun y hy ↦
    Set.mem_toFinset.mpr (hS_sub hy)
  have hpow_card_le : (Monoid.powSolSet (2 ^ m) G).toFinset.card ≤ S.card := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset, ← Nat.card_coe_set_eq,
      ← Monoid.exponentType_def, hS_eq_card]
    exact hle
  have hS_eq : S = (Monoid.powSolSet (2 ^ m) G).toFinset :=
    Finset.eq_of_subset_of_card_le hS_sub_fin hpow_card_le
  have hpow_lt : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right one_lt_two (by omega)
  have hQ₀_norm : Q₀.Normal := ⟨fun x hx g' ↦ by
    have hx_ord_dvd : orderOf x ∣ 2 ^ (m - 1) := by
      rw [← hQ₀_card, ← Subgroup.orderOf_mk x hx]
      exact orderOf_dvd_natCard (⟨x, hx⟩ : Q₀)
    have hy_ord_dvd : orderOf (g' * x * g'⁻¹) ∣ 2 ^ (m - 1) := by
      rwa [← MulAut.conj_apply g' x, (MulAut.conj g').orderOf_eq x]
    have hy_ord_lt : orderOf (g' * x * g'⁻¹) < 2 ^ m :=
      (Nat.le_of_dvd (pow_pos (by decide) _) hy_ord_dvd).trans_lt hpow_lt
    have hy_sol : g' * x * g'⁻¹ ∈ (Monoid.powSolSet (2 ^ m) G).toFinset := by
      rw [Set.mem_toFinset, Monoid.mem_powSolSet_iff, ← orderOf_dvd_iff_pow_eq_one]
      exact hy_ord_dvd.trans (pow_dvd_pow 2 (Nat.sub_le m 1))
    rw [← hS_eq, hS_mem] at hy_sol
    rcases hy_sol with hyQ | ⟨Q', _, hyQ'⟩
    · have hy_zpow_lt : Subgroup.zpowers (g' * x * g'⁻¹) < (Q : Subgroup G) := by
        refine lt_of_le_of_ne (Subgroup.zpowers_le.mpr hyQ) fun heq ↦ ?_
        have hord_eq : orderOf (g' * x * g'⁻¹) = 2 ^ m := by
          rw [← Nat.card_zpowers, heq, hQ_card]
        omega
      exact hQ₀_max _ hy_zpow_lt (Subgroup.mem_zpowers _)
    · exfalso
      have hQ'_card : Nat.card Q' = 2 ^ m :=
        (isCyclic_and_natCard_eq_of_sylow Nat.prime_two Q hQ_card Q').2
      have hord_eq : orderOf (g' * x * g'⁻¹) = 2 ^ m := by
        rw [← Nat.card_zpowers, hyQ', hQ'_card]
      omega⟩
  exact ⟨Q₀, hQ₀_le, hQ₀_card, hQ₀_norm, hQ₀_max⟩

end Papers.arxiv_2502_06400

end
