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
public import Papers.arxiv_2506_21163.ConcreteGroups

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_21163.HalfOrderMinusOne
import Papers.arxiv_2506_21163.KeyStep

/-!
# Classification of Finite Groups with $|C(G)| = |G| / 2 \pm 1$ for Prescribed Involution Counts

This module formalizes the classifications of finite groups $G$ satisfying
$|C(G)| = |G| / 2 - 1$ or $|C(G)| = |G| / 2 + 1$ for prescribed values of the involution count
$\mathcal{O}_2(G)$ from Chhajer, Hatui, and Sharma (*Finite groups with nearly half as many
cyclic subgroups as elements*, `arXiv:2506.21163v2`) under standard Lean axioms:

1. **Groups with $|C(G)| = |G| / 2 - 1$ and $\frac{|G|}{2} - 4 \le \mathcal{O}_2(G) \le
   \frac{|G|}{2} - 2$**:
   - `not_half_sub_one_and_numInvolutions_eq_half_sub_two` and
     `not_half_sub_one_and_numInvolutions_eq_half_sub_two_rat`: no finite group satisfies
     $|C(G)| = |G| / 2 - 1$ and $\mathcal{O}_2(G) = |G| / 2 - 2$.
   - `not_half_sub_one_and_numInvolutions_eq_half_sub_three` and
     `not_half_sub_one_and_numInvolutions_eq_half_sub_three_rat`: no finite group satisfies
     $|C(G)| = |G| / 2 - 1$ and $\mathcal{O}_2(G) = |G| / 2 - 3$.
   - `half_sub_one_and_numInvolutions_eq_half_sub_four_iff` and
     `half_sub_one_and_numInvolutions_eq_half_sub_four_iff_rat`: a finite group satisfies
     $|C(G)| = |G| / 2 - 1$ and $\mathcal{O}_2(G) = |G| / 2 - 4$ if and only if
     $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/10\mathbb{Z})$.
2. **Combined classification for $|C(G)| = |G| / 2 - 1$**:
   - `half_sub_one_and_numInvolutions_eq_one_iff`, `theorem_mainresult_3`, and
     `theorem_mainresult_3_rat`: for a finite group $G$ with $|C(G)| = |G| / 2 - 1$:
     - $\mathcal{O}_2(G) = 1$ if and only if
       $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/10\mathbb{Z})$ or
       $G \simeq^* \mathrm{SmallGroup20\_1}$;
     - $\mathcal{O}_2(G) \notin \{|G| / 2 - 2, |G| / 2 - 3\}$;
     - $\mathcal{O}_2(G) = |G| / 2 - 4$ if and only if
       $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/10\mathbb{Z})$.
3. **Combined classification for $|C(G)| = |G| / 2 + 1$**:
   - `theorem_mainresult_4_part_one` and `theorem_mainresult_4_part_one_rat`: there exist
     infinitely many pairwise non-isomorphic finite groups $G$ with $|C(G)| = |G| / 2 + 1$ and
     $\mathcal{O}_2(G) = 1$.
   - `not_half_add_one_and_numInvolutions_eq_three` and
     `not_half_add_one_and_numInvolutions_eq_three_rat`: no finite group satisfies
     $|C(G)| = |G| / 2 + 1$ and $\mathcal{O}_2(G) = 3$.
   - `half_add_one_and_numInvolutions_eq_half_iff`,
     `half_add_one_and_numInvolutions_eq_half_sub_one_iff`, and
     `half_add_one_and_numInvolutions_eq_half_sub_two_iff` (with rational forms): for
     $|C(G)| = |G| / 2 + 1$, $\mathcal{O}_2(G) = |G| / 2 \iff G \simeq^* C_2$,
     $\mathcal{O}_2(G) = |G| / 2 - 1 \iff G \simeq^* C_4$, and
     $\mathcal{O}_2(G) = |G| / 2 - 2 \iff G \simeq^* C_6$.
   - `theorem_mainresult_4`, `theorem_mainresult_4_rat`, `theorem_mainresult_4_full`, and
     `theorem_mainresult_4_full_rat`.

## Main declarations

* `Papers.arxiv_2506_21163.not_half_sub_one_and_numInvolutions_eq_half_sub_two`,
  `Papers.arxiv_2506_21163.not_half_sub_one_and_numInvolutions_eq_half_sub_two_rat`
* `Papers.arxiv_2506_21163.not_half_sub_one_and_numInvolutions_eq_half_sub_three`,
  `Papers.arxiv_2506_21163.not_half_sub_one_and_numInvolutions_eq_half_sub_three_rat`
* `Papers.arxiv_2506_21163.half_sub_one_and_numInvolutions_eq_half_sub_four_iff`,
  `Papers.arxiv_2506_21163.half_sub_one_and_numInvolutions_eq_half_sub_four_iff_rat`
* `Papers.arxiv_2506_21163.half_sub_one_and_numInvolutions_eq_one_iff`,
  `Papers.arxiv_2506_21163.theorem_mainresult_3`,
  `Papers.arxiv_2506_21163.theorem_mainresult_3_rat`
* `Papers.arxiv_2506_21163.theorem_mainresult_4_part_one`,
  `Papers.arxiv_2506_21163.theorem_mainresult_4_part_one_rat`
* `Papers.arxiv_2506_21163.not_half_add_one_and_numInvolutions_eq_three`,
  `Papers.arxiv_2506_21163.not_half_add_one_and_numInvolutions_eq_three_rat`
* `Papers.arxiv_2506_21163.half_add_one_and_numInvolutions_eq_half_iff`,
  `Papers.arxiv_2506_21163.half_add_one_and_numInvolutions_eq_half_iff_rat`
* `Papers.arxiv_2506_21163.half_add_one_and_numInvolutions_eq_half_sub_one_iff`,
  `Papers.arxiv_2506_21163.half_add_one_and_numInvolutions_eq_half_sub_one_iff_rat`
* `Papers.arxiv_2506_21163.half_add_one_and_numInvolutions_eq_half_sub_two_iff`,
  `Papers.arxiv_2506_21163.half_add_one_and_numInvolutions_eq_half_sub_two_iff_rat`
* `Papers.arxiv_2506_21163.theorem_mainresult_4`,
  `Papers.arxiv_2506_21163.theorem_mainresult_4_rat`,
  `Papers.arxiv_2506_21163.theorem_mainresult_4_full`,
  `Papers.arxiv_2506_21163.theorem_mainresult_4_full_rat`

## Source correspondence

Citing `Classification.tex` (`arXiv:2506.21163v2`):

* Section 3.5 (`\label{2.6}`, lines 631–670):
  `not_half_sub_one_and_numInvolutions_eq_half_sub_two`,
  `not_half_sub_one_and_numInvolutions_eq_half_sub_two_rat`,
  `not_half_sub_one_and_numInvolutions_eq_half_sub_three`,
  `not_half_sub_one_and_numInvolutions_eq_half_sub_three_rat`,
  `half_sub_one_and_numInvolutions_eq_half_sub_four_iff`,
  `half_sub_one_and_numInvolutions_eq_half_sub_four_iff_rat`.
* Theorem 1.3 (`\label{mainresult_3}`, lines 215–227 & 673–678):
  `half_sub_one_and_numInvolutions_eq_one_iff`, `theorem_mainresult_3`,
  `theorem_mainresult_3_rat`.
* Theorem 1.4 (`\label{mainresult_4}`, lines 230–239 & 683–688):
  `theorem_mainresult_4_part_one`, `theorem_mainresult_4_part_one_rat`,
  `not_half_add_one_and_numInvolutions_eq_three`,
  `not_half_add_one_and_numInvolutions_eq_three_rat`,
  `half_add_one_and_numInvolutions_eq_half_iff`,
  `half_add_one_and_numInvolutions_eq_half_iff_rat`,
  `half_add_one_and_numInvolutions_eq_half_sub_one_iff`,
  `half_add_one_and_numInvolutions_eq_half_sub_one_iff_rat`,
  `half_add_one_and_numInvolutions_eq_half_sub_two_iff`,
  `half_add_one_and_numInvolutions_eq_half_sub_two_iff_rat`,
  `theorem_mainresult_4`, `theorem_mainresult_4_rat`,
  `theorem_mainresult_4_full`, `theorem_mainresult_4_full_rat`.
-/

public section

namespace Papers.arxiv_2506_21163

/-! ### 1. Private Helpers for Subgroup Counting, Divisors, and Involutions -/

section PrivateHelpers

private lemma cyclicSubgroupCount_eq_zero_of_not_dvd {G : Type*} [Group G]
    {d : ℕ} (hd : ¬ d ∣ Nat.card G) : Group.cyclicSubgroupCount G d = 0 := by
  rw [Group.cyclicSubgroupCount_def]
  have : IsEmpty {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} :=
    ⟨fun ⟨H, _, hcard⟩ ↦ hd (hcard ▸ H.card_subgroup_dvd_card)⟩
  exact Nat.card_of_isEmpty

private lemma cyclicSubgroupCount_pos_of_exists_orderOf {G : Type*} [Group G] [Finite G]
    {d : ℕ} (h : ∃ x : G, orderOf x = d) : 0 < Group.cyclicSubgroupCount G d := by
  obtain ⟨x, hx⟩ := h
  have : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  have : Finite {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} := Subtype.finite
  have : Nonempty {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} :=
    ⟨⟨Subgroup.zpowers x, inferInstance, by rw [Nat.card_zpowers, hx]⟩⟩
  rw [Group.cyclicSubgroupCount_def]; exact Nat.card_pos

private lemma sum_eq_one_exists {S : Finset ℕ} {f : ℕ → ℕ} (h : ∑ x ∈ S, f x = 1) :
    ∃ d ∈ S, f d = 1 ∧ ∀ k ∈ S, k ≠ d → f k = 0 := by
  have hex : ∃ d ∈ S, f d ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ x ∈ S, f x = 0 := Finset.sum_eq_zero hall
    omega
  obtain ⟨d, hdS, hfd⟩ := hex
  have herase := Finset.add_sum_erase S f hdS; rw [h] at herase
  have hrest : ∑ x ∈ S.erase d, f x = 0 := by omega
  exact ⟨d, hdS, by omega,
    fun k hkS hkd ↦ (Finset.sum_eq_zero_iff.mp hrest) k (Finset.mem_erase.mpr ⟨hkd, hkS⟩)⟩

private lemma sum_eq_two_cases {S : Finset ℕ} {f : ℕ → ℕ} (h : ∑ x ∈ S, f x = 2) :
    (∃ d ∈ S, f d = 2 ∧ ∀ k ∈ S, k ≠ d → f k = 0) ∨
      (∃ d₁ ∈ S, ∃ d₂ ∈ S, d₁ ≠ d₂ ∧ f d₁ = 1 ∧ f d₂ = 1 ∧
        ∀ k ∈ S, k ≠ d₁ → k ≠ d₂ → f k = 0) := by
  have hex : ∃ d₁ ∈ S, f d₁ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ x ∈ S, f x = 0 := Finset.sum_eq_zero hall
    omega
  obtain ⟨d₁, hd₁S, hfd₁⟩ := hex
  have herase := Finset.add_sum_erase S f hd₁S; rw [h] at herase
  rcases (by omega : f d₁ = 2 ∨ (f d₁ = 1 ∧ ∑ x ∈ S.erase d₁, f x = 1)) with
    hfd2 | ⟨hfd1, hrest1⟩
  · have hrest0 : ∑ x ∈ S.erase d₁, f x = 0 := by omega
    exact Or.inl ⟨d₁, hd₁S, hfd2,
      fun k hkS hkd ↦ (Finset.sum_eq_zero_iff.mp hrest0) k (Finset.mem_erase.mpr ⟨hkd, hkS⟩)⟩
  · obtain ⟨d₂, hd₂_mem, hfd₂, hzero⟩ := sum_eq_one_exists hrest1
    obtain ⟨hd₂_ne, hd₂S⟩ := Finset.mem_erase.mp hd₂_mem
    exact Or.inr ⟨d₁, hd₁S, d₂, hd₂S, hd₂_ne.symm, hfd1, hfd₂,
      fun k hkS hk1 hk2 ↦ hzero k (Finset.mem_erase.mpr ⟨hk1, hkS⟩) hk2⟩

private lemma eq_four_or_odd_prime_of_no_proper_divisor_gt_two {d : ℕ} (hd : 2 < d)
    (hno : ∀ k : ℕ, 2 < k → k < d → ¬ k ∣ d) :
    d = 4 ∨ (d.Prime ∧ d ≠ 2) := by
  set p := d.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ d := Nat.minFac_dvd d
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  rcases eq_or_lt_of_le (Nat.minFac_le (n := d) (by omega)) with hp_eq | hp_lt
  · exact Or.inr ⟨hp_eq ▸ hp_prime, by omega⟩
  · by_cases hp2 : 2 < p
    · exact False.elim (hno p hp2 hp_lt hp_dvd)
    · obtain ⟨m, hm⟩ : 2 ∣ d := (show p = 2 by omega) ▸ hp_dvd
      rcases (by omega : m = 2 ∨ 2 < m) with rfl | hm2
      · exact Or.inl hm
      · exact False.elim (hno m hm2 (by omega) ⟨2, by rw [hm, mul_comm]⟩)

private lemma isCyclic_of_subgroup_natCard_eq {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) [IsCyclic H] (hH : Nat.card H = Nat.card G) : IsCyclic G := by
  have : Finite H := Subtype.finite
  obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  exact isCyclic_of_orderOf_eq_card (x : G) ((Subgroup.orderOf_coe x).trans (hx.trans hH))

private lemma nonempty_mulEquiv_zmod_of_isCyclic {G : Type*} [Group G]
    (hcyc : IsCyclic G) {m : ℕ} (hcard : Nat.card G = m) :
    Nonempty (G ≃* Multiplicative (ZMod m)) :=
  ⟨(zmodCyclicMulEquiv hcyc).symm.trans
    (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hcard).toAddEquiv)⟩

private lemma eq_two_mul_of_dvd_of_lt {d n : ℕ} (hn : 0 < n) (hdvd : d ∣ 2 * n) (hlt : n < d) :
    d = 2 * n := by
  obtain ⟨m, hm⟩ := hdvd
  rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | hm2 <;> [omega; omega; nlinarith]

private lemma one_add_totient_add_totient_le_of_dvd {d₁ d₂ : ℕ}
    (hd₁ : 1 < d₁) (hlt : d₁ < d₂) (hdvd : d₁ ∣ d₂) :
    1 + d₁.totient + d₂.totient ≤ d₂ := by
  let T : Finset ℕ := {1, d₁, d₂}
  have hsub : T ⊆ d₂.divisors := fun k hk ↦ by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd d₂, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨hdvd, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have h1 : (1 : ℕ) ∉ ({d₁, d₂} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : d₁ ∉ ({d₂} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  have hsum_T : ∑ k ∈ T, k.totient = 1 + d₁.totient + d₂.totient := by
    rw [show T = insert 1 (insert d₁ {d₂}) from rfl, Finset.sum_insert h1,
      Finset.sum_insert h2, Finset.sum_singleton, Nat.totient_one, add_assoc]
  exact hsum_T ▸ (Finset.sum_le_sum_of_subset hsub).trans_eq (Nat.sum_totient d₂)

private lemma exists_orderOf_mul_of_unique_cyclic_primes {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcnt_p : Group.cyclicSubgroupCount G p = 1)
    (hcnt_q : Group.cyclicSubgroupCount G q = 1) :
    0 < Group.cyclicSubgroupCount G (p * q) := by
  obtain ⟨Hp, hHp_cyc, hHp_card⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos
    (by omega : 0 < Group.cyclicSubgroupCount G p)
  obtain ⟨Hq, hHq_cyc, hHq_card⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos
    (by omega : 0 < Group.cyclicSubgroupCount G q)
  have hHp_norm : Hp.Normal := normal_of_cyclicSubgroupCount_eq_one Hp (hHp_card ▸ hcnt_p)
  have hHq_norm : Hq.Normal := normal_of_cyclicSubgroupCount_eq_one Hq (hHq_card ▸ hcnt_q)
  have : Finite Hp := Subtype.finite
  have : Finite Hq := Subtype.finite
  obtain ⟨x, hx_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Hp)
  obtain ⟨y, hy_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Hq)
  have hxG : orderOf (x : G) = p := (Subgroup.orderOf_coe x).trans (hx_ord.trans hHp_card)
  have hyG : orderOf (y : G) = q := (Subgroup.orderOf_coe y).trans (hy_ord.trans hHq_card)
  set c : G := (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹
  have hc_Hp : c ∈ Hp := by
    simpa [c, mul_assoc] using
      Hp.mul_mem x.2 (hHp_norm.conj_mem (x : G)⁻¹ (Hp.inv_mem x.2) (y : G))
  have hc_Hq : c ∈ Hq :=
    Hq.mul_mem (hHq_norm.conj_mem (y : G) y.2 (x : G)) (Hq.inv_mem y.2)
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hc_dvd_p : orderOf c ∣ p := by
    rw [← hHp_card, show c = ((⟨c, hc_Hp⟩ : Hp) : G) from rfl, Subgroup.orderOf_coe]
    exact orderOf_dvd_natCard (⟨c, hc_Hp⟩ : Hp)
  have hc_dvd_q : orderOf c ∣ q := by
    rw [← hHq_card, show c = ((⟨c, hc_Hq⟩ : Hq) : G) from rfl, Subgroup.orderOf_coe]
    exact orderOf_dvd_natCard (⟨c, hc_Hq⟩ : Hq)
  have hc_one : c = 1 := orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hc_dvd_p hc_dvd_q))
  have hcomm : Commute (x : G) (y : G) := mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hc_one)
  have hcop_ord : (orderOf (x : G)).Coprime (orderOf (y : G)) := by rw [hxG, hyG]; exact hcop
  exact cyclicSubgroupCount_pos_of_exists_orderOf
    ⟨(x : G) * (y : G), by rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop_ord, hxG, hyG]⟩

private lemma cyclicSubgroupCount_le_one_of_natCard_eq_two_mul_odd
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp_odd : Odd p) (hcard : Nat.card G = 2 * p) :
    Group.cyclicSubgroupCount G p ≤ 1 := by
  classical
  have : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  have : Finite {H : Subgroup G // IsCyclic H ∧ Nat.card H = p} := Subtype.finite
  rw [Group.cyclicSubgroupCount_def]
  refine Finite.card_le_one_iff_subsingleton.mpr ⟨fun ⟨H₁, _, hH₁⟩ ⟨H₂, _, hH₂⟩ ↦ Subtype.ext ?_⟩
  change H₁ = H₂
  have hp_pos : 0 < p := hp_odd.pos
  have hidx_mul := Subgroup.index_mul_card H₂
  have hidx2 : H₂.index = 2 :=
    Nat.mul_right_cancel hp_pos (by rw [hH₂] at hidx_mul; rw [hidx_mul, hcard])
  have hle : H₁ ≤ H₂ := fun x hx ↦ by
    let f : Fin 3 → G ⧸ H₂ := fun i ↦ QuotientGroup.mk (x ^ i.val)
    have hnot_inj : ¬ Function.Injective f := fun hinj ↦ by
      have hle_card := Nat.card_le_card_of_injective f hinj
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← Subgroup.index_eq_card] at hle_card
      omega
    rw [Function.Injective] at hnot_inj; push Not at hnot_inj
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
    have hpow_mem : ∀ u v : Fin 3, u.val < v.val → f u = f v → x ^ (v.val - u.val) ∈ H₂ := by
      intro u v huv hfeq
      have hq : (x ^ u.val)⁻¹ * x ^ v.val ∈ H₂ := QuotientGroup.eq.mp hfeq
      have hsub : (x ^ u.val)⁻¹ * x ^ v.val = x ^ (v.val - u.val) := by
        conv_lhs => rw [← Nat.add_sub_of_le huv.le]
        rw [pow_add, inv_mul_cancel_left]
      rwa [hsub] at hq
    have hd_mem : ∃ d : ℕ, (d = 1 ∨ d = 2) ∧ x ^ d ∈ H₂ := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
      · have := j.isLt; exact ⟨j.val - i.val, by omega, hpow_mem i j hlt hij_eq⟩
      · have := i.isLt; exact ⟨i.val - j.val, by omega, hpow_mem j i hgt hij_eq.symm⟩
    obtain ⟨d, hd12, hxd⟩ := hd_mem
    rcases hd12 with rfl | rfl
    · simpa using hxd
    · have hxp : x ^ p = 1 := by
        have hdvd : orderOf (⟨x, hx⟩ : H₁) ∣ p := hH₁ ▸ orderOf_dvd_natCard (⟨x, hx⟩ : H₁)
        rw [← Subgroup.orderOf_coe] at hdvd
        exact orderOf_dvd_iff_pow_eq_one.mp hdvd
      obtain ⟨m, rfl⟩ := hp_odd
      have hx_eq : (x ^ 2) ^ (m + 1) = x := by
        calc (x ^ 2) ^ (m + 1) = x ^ (2 * m + 1) * x := by ring_nf; group
          _ = x := by rw [hxp, one_mul]
      exact hx_eq ▸ pow_mem hxd (m + 1)
  exact Subgroup.eq_of_le_of_card_ge hle (by omega)

private lemma excess_sum_eq_two_counts {G : Type*} [Group G] [Finite G]
    (hsum : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      (d.totient - 2) * Group.cyclicSubgroupCount G d = 2) :
    Group.cyclicSubgroupCount G 5 + Group.cyclicSubgroupCount G 8 +
      Group.cyclicSubgroupCount G 12 = 1 ∧
    Group.cyclicSubgroupCount G 10 = 0 := by
  let S : Finset ℕ := (Nat.card G).divisors.filter (2 < ·)
  have hd_cases : ∀ d ∈ S, 0 < Group.cyclicSubgroupCount G d →
      d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 5 ∨ d = 8 ∨ d = 10 ∨ d = 12 := by
    intro d hdS hcnt
    have hd2 : 2 < d := (Finset.mem_filter.mp hdS).2
    have hle : (d.totient - 2) * Group.cyclicSubgroupCount G d ≤ 2 :=
      (Finset.single_le_sum (f := fun k ↦ (k.totient - 2) * Group.cyclicSubgroupCount G k)
        (fun _ _ ↦ Nat.zero_le _) hdS).trans_eq hsum
    have hsub_le : d.totient - 2 ≤ 2 := by nlinarith
    obtain ⟨m, hm⟩ := even_totient_sub_two hd2
    have h2le : 2 ≤ d.totient := two_le_totient_of_two_lt hd2
    rcases (by omega : d.totient = 2 ∨ d.totient = 4) with h2 | h4
    · rcases totient_eq_two_iff.mp h2 with rfl | rfl | rfl <;> tauto
    · rcases totient_eq_four_iff.mp h4 with rfl | rfl | rfl | rfl <;> tauto
  let T : Finset ℕ := {5, 8, 10, 12}
  have hsum_SU : ∑ d ∈ S, (d.totient - 2) * Group.cyclicSubgroupCount G d =
      ∑ d ∈ S ∪ T, (d.totient - 2) * Group.cyclicSubgroupCount G d := by
    refine Finset.sum_subset Finset.subset_union_left fun d hdU hdS ↦ ?_
    have hdT : d ∈ T := (Finset.mem_union.mp hdU).resolve_left hdS
    have h2lt : 2 < d := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hdT
      rcases hdT with rfl | rfl | rfl | rfl <;> decide
    have hndvd : ¬ d ∣ Nat.card G := fun hdvd ↦ hdS <|
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, Nat.card_pos.ne'⟩, h2lt⟩
    rw [cyclicSubgroupCount_eq_zero_of_not_dvd hndvd, mul_zero]
  have hsum_TU : ∑ d ∈ T, (d.totient - 2) * Group.cyclicSubgroupCount G d =
      ∑ d ∈ S ∪ T, (d.totient - 2) * Group.cyclicSubgroupCount G d := by
    refine Finset.sum_subset Finset.subset_union_right fun d hdU hdT ↦ ?_
    have hdS : d ∈ S := (Finset.mem_union.mp hdU).resolve_right hdT
    by_cases hcnt : Group.cyclicSubgroupCount G d = 0
    · simp [hcnt]
    · rcases hd_cases d hdS (Nat.pos_of_ne_zero hcnt) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show (3 : ℕ).totient - 2 = 0 by decide, zero_mul]
      · rw [show (4 : ℕ).totient - 2 = 0 by decide, zero_mul]
      · rw [show (6 : ℕ).totient - 2 = 0 by decide, zero_mul]
      · exact False.elim (hdT (by simp [T]))
      · exact False.elim (hdT (by simp [T]))
      · exact False.elim (hdT (by simp [T]))
      · exact False.elim (hdT (by simp [T]))
  have hT_eval : ∑ d ∈ T, (d.totient - 2) * Group.cyclicSubgroupCount G d =
      2 * (Group.cyclicSubgroupCount G 5 + Group.cyclicSubgroupCount G 8 +
        Group.cyclicSubgroupCount G 10 + Group.cyclicSubgroupCount G 12) := by
    have h5 : (5 : ℕ).totient - 2 = 2 := by decide
    have h8 : (8 : ℕ).totient - 2 = 2 := by decide
    have h10 : (10 : ℕ).totient - 2 = 2 := by decide
    have h12 : (12 : ℕ).totient - 2 = 2 := by decide
    simp only [T, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, or_self, not_false_eq_true, Nat.reduceEqDiff, h5, h8, h10, h12]
    ring
  have h2mul : 2 * (Group.cyclicSubgroupCount G 5 + Group.cyclicSubgroupCount G 8 +
      Group.cyclicSubgroupCount G 10 + Group.cyclicSubgroupCount G 12) = 2 :=
    hT_eval.symm.trans (hsum_TU.trans (hsum_SU.symm.trans hsum))
  have h10_zero : Group.cyclicSubgroupCount G 10 = 0 := by
    by_contra h10
    obtain ⟨H, _, hH⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos (Nat.pos_of_ne_zero h10)
    have h5_le : 1 ≤ Group.cyclicSubgroupCount G 5 :=
      cyclicSubgroupCount_dvd_of_le H hH (by decide : 5 ∣ 10)
    omega
  exact ⟨by omega, h10_zero⟩

private lemma exists_involution_notMem_of_isCyclic_of_two_le {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [IsCyclic N] (hinv : 2 ≤ Group.numInvolutions G) :
    ∃ t : G, Group.IsInvolution t ∧ t ∉ N := by
  by_contra hall
  push Not at hall
  have : Finite N := Subtype.finite
  have hN_inv : Group.numInvolutions N ≤ 1 := by
    rw [IsCyclic.numInvolutions_eq N]
    split_ifs <;> omega
  let f : {t : G // Group.IsInvolution t} → {x : N // Group.IsInvolution x} :=
    fun ⟨t, ht⟩ ↦ ⟨⟨t, hall t ht⟩,
      ⟨Subtype.ext ht.sq_eq_one, fun h1 ↦ ht.ne_one (congrArg Subtype.val h1)⟩⟩
  have hf_inj : Function.Injective f := fun ⟨t₁, _⟩ ⟨t₂, _⟩ h ↦
    Subtype.ext (congrArg (fun u : {x : N // Group.IsInvolution x} ↦ (u.1 : G)) h)
  have hle : Group.numInvolutions G ≤ Group.numInvolutions N := by
    rw [Group.numInvolutions_def, Group.numInvolutions_def]
    exact Nat.card_le_card_of_injective f hf_inj
  omega

private lemma exists_nat_pow_eq_of_mem_zpowers {G : Type*} [Group G] {a y : G} {m : ℕ}
    (ha : orderOf a = m) (hm : 0 < m) (hy : y ∈ Subgroup.zpowers a) :
    ∃ k < m, a ^ k = y := by
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  have hmZ : (0 : ℤ) < m := by omega
  have hr0 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (by omega)
  have hr_lt : z % (m : ℤ) < m := Int.emod_lt_of_pos z hmZ
  let k : ℕ := (z % (m : ℤ)).toNat
  have hk_cast : (k : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg hr0
  have hz_eq : z = (m : ℤ) * (z / (m : ℤ)) + (k : ℤ) := by
    rw [hk_cast]
    exact (Int.mul_ediv_add_emod z m).symm
  refine ⟨k, by omega, ?_⟩
  conv_rhs => rw [hz_eq]
  rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, ← ha, pow_orderOf_eq_one, one_zpow, one_mul]

private lemma conj_pow_eq_pow_mul {G : Type*} [Group G] {a t : G} {k : ℕ}
    (hconj : t * a * t⁻¹ = a ^ k) (j : ℕ) :
    t * a ^ j * t⁻¹ = a ^ (k * j) := by
  change MulAut.conj t (a ^ j) = a ^ (k * j)
  rw [map_pow]
  change (t * a * t⁻¹) ^ j = a ^ (k * j)
  rw [hconj, ← pow_mul]

private lemma mul_involution_sq_eq {G : Type*} [Group G] {a t : G} {k : ℕ}
    (ht : Group.IsInvolution t) (hconj : t * a * t⁻¹ = a ^ k) (j : ℕ) :
    (a ^ j * t) ^ 2 = a ^ ((k + 1) * j) := by
  have hgrp : ∀ b : G, (b * t) ^ 2 = b * (t * b * t⁻¹) * (t * t) := fun b ↦ by rw [sq]; group
  rw [hgrp (a ^ j), ht.mul_self, mul_one, conj_pow_eq_pow_mul hconj j, ← pow_add,
    show j + k * j = (k + 1) * j by ring]

private lemma four_le_numInvolutions_of_step {G : Type*} [Group G] [Finite G]
    {a t : G} {m k s : ℕ} (ha : orderOf a = m) (ht : Group.IsInvolution t)
    (htN : t ∉ Subgroup.zpowers a) (hconj : t * a * t⁻¹ = a ^ k)
    (hs_pos : 0 < s) (h3s : 3 * s < m) (hdvd : m ∣ (k + 1) * s) :
    4 ≤ Group.numInvolutions G := by
  have hinv_i : ∀ i : Fin 4, Group.IsInvolution (a ^ (s * i.val) * t) := fun i ↦ by
    refine ⟨?_, fun heq ↦ htN ?_⟩
    · rw [mul_involution_sq_eq ht hconj (s * i.val), ← mul_assoc]
      exact orderOf_dvd_iff_pow_eq_one.mp (ha ▸ dvd_mul_of_dvd_left hdvd i.val)
    · have ht_eq : t = (a ^ (s * i.val))⁻¹ := eq_inv_of_mul_eq_one_right heq
      rw [ht_eq]
      exact Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _)
  let f : Fin 4 → {x : G // Group.IsInvolution x} := fun i ↦ ⟨a ^ (s * i.val) * t, hinv_i i⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hmul : a ^ (s * i.val) * t = a ^ (s * j.val) * t := congrArg Subtype.val hij
    have hpow : a ^ (s * i.val) = a ^ (s * j.val) := mul_right_cancel hmul
    have hmod : (s * i.val) % m = (s * j.val) % m := ha ▸ pow_eq_pow_iff_modEq.mp hpow
    have hi_lt : s * i.val < m := by have := i.isLt; nlinarith
    have hj_lt : s * j.val < m := by have := j.isLt; nlinarith
    rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hmod
    exact Fin.ext (Nat.mul_left_cancel hs_pos hmod)
  rw [Group.numInvolutions_def, ← Fintype.card_fin 4, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective f hf_inj

private lemma orderOf_eq_two_mul_of_orderOf_sq {G : Type*} [Group G] {y : G} {r : ℕ}
    (hr_even : 2 ∣ r) (hsq : orderOf (y ^ 2) = r) :
    orderOf y = 2 * r := by
  have hpow := orderOf_pow' y (by decide : 2 ≠ 0)
  rw [hsq] at hpow
  set d := orderOf y
  have hdvd2 : d.gcd 2 ∣ 2 := Nat.gcd_dvd_right d 2
  have hpos : 0 < d.gcd 2 := Nat.gcd_pos_of_pos_right d (by decide)
  have hle : d.gcd 2 ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
  rcases (by omega : d.gcd 2 = 1 ∨ d.gcd 2 = 2) with hg1 | hg2
  · rw [hg1, Nat.div_one] at hpow
    have : 2 ∣ d.gcd 2 := Nat.dvd_gcd (hpow ▸ hr_even) dvd_rfl
    omega
  · rw [hg2] at hpow
    have h2d : 2 ∣ d := hg2 ▸ Nat.gcd_dvd_left d 2
    omega

private lemma two_le_cyclicSubgroupCount_of_notMem_zpowers {G : Type*} [Group G] [Finite G]
    {a y : G} {m : ℕ} (ha : orderOf a = m) (hy : orderOf y = m)
    (hnot : y ∉ Subgroup.zpowers a) :
    2 ≤ Group.cyclicSubgroupCount G m := by
  let H₁ : {H : Subgroup G // IsCyclic H ∧ Nat.card H = m} :=
    ⟨Subgroup.zpowers a, inferInstance, (Nat.card_zpowers a).trans ha⟩
  let H₂ : {H : Subgroup G // IsCyclic H ∧ Nat.card H = m} :=
    ⟨Subgroup.zpowers y, inferInstance, (Nat.card_zpowers y).trans hy⟩
  have hne : H₁ ≠ H₂ := fun heq ↦ by
    have hsub : Subgroup.zpowers a = Subgroup.zpowers y := congrArg Subtype.val heq
    exact hnot (hsub ▸ Subgroup.mem_zpowers y)
  let f : Fin 2 → {H : Subgroup G // IsCyclic H ∧ Nat.card H = m} :=
    fun i ↦ if i.val = 0 then H₁ else H₂
  have hf_inj : Function.Injective f := by
    intro i j hij
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j
    · rfl
    · exact False.elim (hne hij)
    · exact False.elim (hne hij.symm)
    · rfl
  rw [Group.cyclicSubgroupCount_def, ← Fintype.card_fin 2, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective f hf_inj

private lemma totient_mul_eq_of_sum_single {S : Finset ℕ} {f : ℕ → ℕ} {d rhs : ℕ}
    (hdS : d ∈ S) (hzero : ∀ k ∈ S, k ≠ d → f k = 0)
    (htot : ∑ k ∈ S, k.totient * f k = rhs) :
    d.totient * f d = rhs := by
  rw [Finset.sum_eq_single d
    (fun k hkS hkd ↦ by rw [hzero k hkS hkd, mul_zero])
    (fun hnot ↦ False.elim (hnot hdS))] at htot
  exact htot

private lemma totient_add_totient_eq_of_two_unique {S : Finset ℕ} {f : ℕ → ℕ} {d₁ d₂ rhs : ℕ}
    (hne : d₁ ≠ d₂) (hd₁S : d₁ ∈ S) (hd₂S : d₂ ∈ S) (hf₁ : f d₁ = 1) (hf₂ : f d₂ = 1)
    (hzero : ∀ k ∈ S, k ≠ d₁ → k ≠ d₂ → f k = 0)
    (htot : ∑ k ∈ S, k.totient * f k = rhs) :
    d₁.totient + d₂.totient = rhs := by
  have her1 := Finset.add_sum_erase S (fun k ↦ k.totient * f k) hd₁S
  have her2 : ∑ k ∈ S.erase d₁, k.totient * f k = d₂.totient * f d₂ :=
    Finset.sum_eq_single d₂
      (fun k hk_mem hk2 ↦ by
        obtain ⟨hk1, hkS⟩ := Finset.mem_erase.mp hk_mem
        rw [hzero k hkS hk1 hk2, mul_zero])
      (fun hnot ↦ False.elim (hnot (Finset.mem_erase.mpr ⟨hne.symm, hd₂S⟩)))
  rw [htot, her2, hf₁, hf₂, mul_one, mul_one] at her1
  exact her1

private lemma eq_four_or_odd_prime_of_cyclicSubgroupCount_pos {G : Type*} [Group G] [Finite G]
    {d : ℕ} (hdS : d ∈ (Nat.card G).divisors.filter (2 < ·))
    (hcnt : 0 < Group.cyclicSubgroupCount G d)
    (hzero : ∀ k ∈ (Nat.card G).divisors.filter (2 < ·),
      k < d → Group.cyclicSubgroupCount G k = 0) :
    d ∣ Nat.card G ∧ (d = 4 ∨ (d.Prime ∧ d ≠ 2)) := by
  obtain ⟨hd_div, hd_gt2⟩ := Finset.mem_filter.mp hdS
  have hd_dvd : d ∣ Nat.card G := (Nat.mem_divisors.mp hd_div).1
  obtain ⟨H, _, hH⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos hcnt
  refine ⟨hd_dvd,
    eq_four_or_odd_prime_of_no_proper_divisor_gt_two hd_gt2 fun k hk2 hklt hkdvd ↦ ?_⟩
  have hpos : 1 ≤ Group.cyclicSubgroupCount G k := cyclicSubgroupCount_dvd_of_le H hH hkdvd
  have hkS : k ∈ (Nat.card G).divisors.filter (2 < ·) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans hkdvd hd_dvd, Nat.card_pos.ne'⟩, hk2⟩
  have h0 : Group.cyclicSubgroupCount G k = 0 := hzero k hkS hklt
  omega

private lemma two_unique_cyclic_gt_two_dichotomy {G : Type*} [Group G] [Finite G]
    {n d₁ d₂ : ℕ} (hcard : Nat.card G = 2 * n)
    (hlt : d₁ < d₂) (hd₁S : d₁ ∈ (Nat.card G).divisors.filter (2 < ·))
    (hd₂S : d₂ ∈ (Nat.card G).divisors.filter (2 < ·))
    (hcnt₁ : Group.cyclicSubgroupCount G d₁ = 1) (hcnt₂ : Group.cyclicSubgroupCount G d₂ = 1)
    (hzero : ∀ k ∈ (Nat.card G).divisors.filter (2 < ·),
      k ≠ d₁ → k ≠ d₂ → Group.cyclicSubgroupCount G k = 0)
    (hn_le : n ≤ d₁.totient + d₂.totient) :
    (IsCyclic G ∧ Group.numInvolutions G = 1) ∨
      (d₁ = 4 ∧ d₂.Prime ∧ d₂ ≠ 2 ∧ d₁ ∣ 2 * n ∧ d₂ ∣ 2 * n) ∨
      (d₁ = 3 ∧ d₂ = 4 ∧ d₂ ∣ 2 * n) := by
  have hn_pos : 0 < n := by have := Nat.card_pos (α := G); omega
  have hd₁_gt2 : 2 < d₁ := (Finset.mem_filter.mp hd₁S).2
  have hd₂_gt2 : 2 < d₂ := (Finset.mem_filter.mp hd₂S).2
  have hd₁_dvd : d₁ ∣ 2 * n := hcard ▸ (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁S).1).1
  have hd₂_dvd : d₂ ∣ 2 * n := hcard ▸ (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂S).1).1
  have hzero_all : ∀ k : ℕ, 2 < k → k ≠ d₁ → k ≠ d₂ → Group.cyclicSubgroupCount G k = 0 := by
    intro k hk2 hk1 hk2'
    by_cases hkdvd : k ∣ Nat.card G
    · exact hzero k (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hkdvd, Nat.card_pos.ne'⟩, hk2⟩)
        hk1 hk2'
    · exact cyclicSubgroupCount_eq_zero_of_not_dvd hkdvd
  by_cases hdvd : d₁ ∣ d₂
  · have hle_d₂ := one_add_totient_add_totient_le_of_dvd (by omega) hlt hdvd
    have hd₂_eq : d₂ = 2 * n := eq_two_mul_of_dvd_of_lt hn_pos hd₂_dvd (by omega)
    obtain ⟨H₂, _, hH₂⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos
      (by omega : 0 < Group.cyclicSubgroupCount G d₂)
    have hcycG : IsCyclic G :=
      isCyclic_of_subgroup_natCard_eq H₂ (hH₂.trans (hd₂_eq.trans hcard.symm))
    have hO2_eq1 : Group.numInvolutions G = 1 := by
      rw [IsCyclic.numInvolutions_eq G, hcard, ite_eq_left_iff.mpr fun h ↦
        False.elim (h (dvd_mul_right 2 n))]
    exact Or.inl ⟨hcycG, hO2_eq1⟩
  · obtain ⟨H₁, _, hH₁⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos
      (by omega : 0 < Group.cyclicSubgroupCount G d₁)
    obtain ⟨H₂, _, hH₂⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos
      (by omega : 0 < Group.cyclicSubgroupCount G d₂)
    have hd₁_form : d₁ = 4 ∨ (d₁.Prime ∧ d₁ ≠ 2) := by
      refine eq_four_or_odd_prime_of_no_proper_divisor_gt_two hd₁_gt2 fun k hk2 hklt hkdvd ↦ ?_
      have := cyclicSubgroupCount_dvd_of_le H₁ hH₁ hkdvd
      have := hzero_all k hk2 (by omega) (by omega); omega
    have hd₂_form : d₂ = 4 ∨ (d₂.Prime ∧ d₂ ≠ 2) := by
      refine eq_four_or_odd_prime_of_no_proper_divisor_gt_two hd₂_gt2 fun k hk2 hklt hkdvd ↦ ?_
      have := cyclicSubgroupCount_dvd_of_le H₂ hH₂ hkdvd
      have := hzero_all k hk2 (fun hk_eq ↦ hdvd (hk_eq ▸ hkdvd)) (by omega); omega
    rcases hd₁_form with rfl | ⟨hp₁, hp₁_ne2⟩
    · rcases hd₂_form with rfl | ⟨hp₂, hp₂_ne2⟩
      · omega
      · exact Or.inr (Or.inl ⟨rfl, hp₂, hp₂_ne2, hd₁_dvd, hd₂_dvd⟩)
    · rcases hd₂_form with rfl | ⟨hp₂, _⟩
      · exact Or.inr (Or.inr ⟨by omega, rfl, hd₂_dvd⟩)
      · exfalso
        have := exists_orderOf_mul_of_unique_cyclic_primes hp₁ hp₂ hlt.ne hcnt₁ hcnt₂
        have := hzero_all (d₁ * d₂) (by nlinarith) (by nlinarith) (by nlinarith)
        omega

end PrivateHelpers

/-! ### 2. Groups with $|C(G)| = |G| / 2 - 1$ and $\frac{|G|}{2} - 4 \le \mathcal{O}_2(G) \le
\frac{|G|}{2} - 2$ -/

section HalfOrderMinusOneNearMaxInvolutions

/-- No finite group $G$ satisfies both $2 |C(G)| + 2 = |G|$ and $2 \mathcal{O}_2(G) + 4 = |G|$. -/
theorem not_half_sub_one_and_numInvolutions_eq_half_sub_two {G : Type*} [Group G] [Finite G] :
    ¬ (2 * Group.numCyclicSubgroups G + 2 = Nat.card G ∧
      2 * Group.numInvolutions G + 4 = Nat.card G) := by
  rintro ⟨hC, hO2⟩
  have hcyc := Group.numCyclicSubgroups_eq_one_add_numInvolutions_add_sum G
  have hnat := Group.natCard_eq_one_add_numInvolutions_add_sum G
  have hsum0 : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      Group.cyclicSubgroupCount G d = 0 := by
    omega
  have htot0 : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      d.totient * Group.cyclicSubgroupCount G d = 0 :=
    Finset.sum_eq_zero fun d hd ↦ by
      rw [(Finset.sum_eq_zero_iff.mp hsum0) d hd, mul_zero]
  omega

/-- Rational-cast form of `not_half_sub_one_and_numInvolutions_eq_half_sub_two`: no finite group
$G$ satisfies $|C(G)| = |G| / 2 - 1$ and $\mathcal{O}_2(G) = |G| / 2 - 2$. -/
theorem not_half_sub_one_and_numInvolutions_eq_half_sub_two_rat {G : Type*} [Group G] [Finite G] :
    ¬ ((Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ) / 2 - 1 ∧
      (Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 - 2) := by
  rintro ⟨hC, hO2⟩
  apply not_half_sub_one_and_numInvolutions_eq_half_sub_two (G := G)
  refine ⟨?_, ?_⟩
  · exact Nat.cast_injective (R := ℚ) (by push_cast; linarith)
  · exact Nat.cast_injective (R := ℚ) (by push_cast; linarith)

/-- No finite group $G$ satisfies both $2 |C(G)| + 2 = |G|$ and $2 \mathcal{O}_2(G) + 6 = |G|$. -/
theorem not_half_sub_one_and_numInvolutions_eq_half_sub_three {G : Type*} [Group G] [Finite G] :
    ¬ (2 * Group.numCyclicSubgroups G + 2 = Nat.card G ∧
      2 * Group.numInvolutions G + 6 = Nat.card G) := by
  rintro ⟨hC, hO2⟩
  set n := Group.numCyclicSubgroups G + 1
  have hcard : Nat.card G = 2 * n := by omega
  have hn3 : 3 ≤ n := by omega
  have hcyc := Group.numCyclicSubgroups_eq_one_add_numInvolutions_add_sum G
  have hnat := Group.natCard_eq_one_add_numInvolutions_add_sum G
  have hsum1 : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      Group.cyclicSubgroupCount G d = 1 := by
    omega
  have htot_sum : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      d.totient * Group.cyclicSubgroupCount G d = n + 2 := by
    omega
  obtain ⟨d, hdS, hd_cnt, hd_zero⟩ := sum_eq_one_exists hsum1
  have htot_eq : d.totient = n + 2 := by
    rw [Finset.sum_eq_single d
      (fun k hkS hkd ↦ by rw [hd_zero k hkS hkd, mul_zero])
      (fun hnot ↦ False.elim (hnot hdS)), hd_cnt, mul_one] at htot_sum
    exact htot_sum
  obtain ⟨hd_div, hd_gt2⟩ := Finset.mem_filter.mp hdS
  have hd_dvd : d ∣ 2 * n := hcard ▸ (Nat.mem_divisors.mp hd_div).1
  have hd_lt_tot : d.totient < d := Nat.totient_lt d (by omega)
  have hd_eq : d = 2 * n := eq_two_mul_of_dvd_of_lt (by omega) hd_dvd (by omega)
  obtain ⟨H, _, hH⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos
    (by omega : 0 < Group.cyclicSubgroupCount G d)
  have : IsCyclic G := isCyclic_of_subgroup_natCard_eq H (hH.trans (hd_eq.trans hcard.symm))
  have hO2_eq1 : Group.numInvolutions G = 1 := by
    rw [IsCyclic.numInvolutions_eq G, hcard, ite_eq_left_iff.mpr fun h ↦
      False.elim (h (dvd_mul_right 2 n))]
  have hn4 : n = 4 := by omega
  have hd8 : d = 8 := by omega
  rw [hd8, hn4] at htot_eq
  exact absurd htot_eq (by decide)

/-- Rational-cast form of `not_half_sub_one_and_numInvolutions_eq_half_sub_three`: no finite group
$G$ satisfies $|C(G)| = |G| / 2 - 1$ and $\mathcal{O}_2(G) = |G| / 2 - 3$. -/
theorem not_half_sub_one_and_numInvolutions_eq_half_sub_three_rat
    {G : Type*} [Group G] [Finite G] :
    ¬ ((Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ) / 2 - 1 ∧
      (Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 - 3) := by
  rintro ⟨hC, hO2⟩
  apply not_half_sub_one_and_numInvolutions_eq_half_sub_three (G := G)
  refine ⟨?_, ?_⟩
  · exact Nat.cast_injective (R := ℚ) (by push_cast; linarith)
  · exact Nat.cast_injective (R := ℚ) (by push_cast; linarith)

private lemma zmod_ten_of_two_unique_cyclic_gt_two {G : Type*} [Group G] [Finite G]
    {n d₁ d₂ : ℕ} (hcard : Nat.card G = 2 * n) (hO2 : Group.numInvolutions G + 4 = n)
    (hlt : d₁ < d₂) (hd₁S : d₁ ∈ (Nat.card G).divisors.filter (2 < ·))
    (hd₂S : d₂ ∈ (Nat.card G).divisors.filter (2 < ·))
    (hcnt₁ : Group.cyclicSubgroupCount G d₁ = 1) (hcnt₂ : Group.cyclicSubgroupCount G d₂ = 1)
    (hzero : ∀ k ∈ (Nat.card G).divisors.filter (2 < ·),
      k ≠ d₁ → k ≠ d₂ → Group.cyclicSubgroupCount G k = 0)
    (htot : d₁.totient + d₂.totient = n + 3) :
    Nonempty (G ≃* Multiplicative (ZMod 10)) := by
  rcases two_unique_cyclic_gt_two_dichotomy hcard hlt hd₁S hd₂S hcnt₁ hcnt₂ hzero (by omega) with
    ⟨hcycG, hO2_eq1⟩ | ⟨rfl, hp₂, _, _, hd₂_dvd⟩ | ⟨rfl, rfl, _⟩
  · exact nonempty_mulEquiv_zmod_of_isCyclic hcycG (by omega)
  · exfalso
    have htot4 : (4 : ℕ).totient = 2 := by decide
    have htotp : d₂.totient = d₂ - 1 := Nat.totient_prime hp₂
    have := hp₂.two_le
    have hd₂_dvd4 : d₂ ∣ 4 := (Nat.dvd_add_right hd₂_dvd).mp ⟨2, by omega⟩
    have := Nat.le_of_dvd (by decide) hd₂_dvd4
    omega
  · exfalso
    have : (3 : ℕ).totient + (4 : ℕ).totient = 4 := by decide
    omega

/-- A finite group $G$ satisfies both $2 |C(G)| + 2 = |G|$ and $2 \mathcal{O}_2(G) + 8 = |G|$ if
and only if $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/10\mathbb{Z})$. -/
theorem half_sub_one_and_numInvolutions_eq_half_sub_four_iff {G : Type*} [Group G] [Finite G] :
    (2 * Group.numCyclicSubgroups G + 2 = Nat.card G ∧
      2 * Group.numInvolutions G + 8 = Nat.card G) ↔
      Nonempty (G ≃* Multiplicative (ZMod 10)) := by
  constructor
  · rintro ⟨hC, hO2⟩
    set n := Group.numCyclicSubgroups G + 1
    have hcard : Nat.card G = 2 * n := by omega
    have hO2_n : Group.numInvolutions G + 4 = n := by omega
    have hcyc := Group.numCyclicSubgroups_eq_one_add_numInvolutions_add_sum G
    have hnat := Group.natCard_eq_one_add_numInvolutions_add_sum G
    let S : Finset ℕ := (Nat.card G).divisors.filter (2 < ·)
    have hsum2 : ∑ d ∈ S, Group.cyclicSubgroupCount G d = 2 := by dsimp only [S]; omega
    have htot_sum : ∑ d ∈ S, d.totient * Group.cyclicSubgroupCount G d = n + 3 := by
      dsimp only [S]; omega
    rcases sum_eq_two_cases hsum2 with
      ⟨d, hdS, hd_cnt, hd_zero⟩ | ⟨d₁, hd₁S, d₂, hd₂S, hd_ne, hcnt₁, hcnt₂, hzero⟩
    · exfalso
      have htot_eq : 2 * d.totient = n + 3 := by
        have hm := totient_mul_eq_of_sum_single hdS hd_zero htot_sum
        rwa [hd_cnt, mul_comm] at hm
      obtain ⟨hd_dvdG, hd_form⟩ := eq_four_or_odd_prime_of_cyclicSubgroupCount_pos hdS (by omega)
        fun k hkS hklt ↦ hd_zero k hkS hklt.ne
      have hd_dvd : d ∣ 2 * n := hcard ▸ hd_dvdG
      rcases hd_form with rfl | ⟨hp, hp_ne2⟩
      · have htot4 : (4 : ℕ).totient = 2 := by decide
        omega
      · have htotp : d.totient = d - 1 := Nat.totient_prime hp
        have := hp.two_le
        have h4p : 2 * n + 10 = d * 4 := by omega
        have hd_dvd10 : d ∣ 10 := (Nat.dvd_add_right hd_dvd).mp ⟨4, h4p⟩
        have hd_le10 : d ≤ 10 := Nat.le_of_dvd (by decide) hd_dvd10
        have hd5 : d = 5 :=
          (by decide : ∀ p ≤ 10, p ∣ 10 → p.Prime → p ≠ 2 → p = 5) d hd_le10 hd_dvd10 hp hp_ne2
        subst hd5
        have hcard10 : Nat.card G = 10 := by omega
        have hle1 :=
          cyclicSubgroupCount_le_one_of_natCard_eq_two_mul_odd (p := 5) ⟨2, rfl⟩ hcard10
        omega
    · have htot12 :=
        totient_add_totient_eq_of_two_unique hd_ne hd₁S hd₂S hcnt₁ hcnt₂ hzero htot_sum
      rcases lt_or_gt_of_ne hd_ne with hlt | hgt
      · exact zmod_ten_of_two_unique_cyclic_gt_two hcard hO2_n hlt hd₁S hd₂S hcnt₁ hcnt₂
          hzero htot12
      · exact zmod_ten_of_two_unique_cyclic_gt_two hcard hO2_n hgt hd₂S hd₁S hcnt₂ hcnt₁
          (fun k hkS hk2 hk1 ↦ hzero k hkS hk1 hk2) ((add_comm _ _).trans htot12)
  · rintro ⟨e⟩
    have hcard10 : Nat.card G = 10 := by
      rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hcyc4 : Group.numCyclicSubgroups G = 4 := by
      rw [e.numCyclicSubgroups_eq, Group.numCyclicSubgroups_multiplicative_zmod,
        ArithmeticFunction.sigma_zero_apply]
      decide
    have hinv1 : Group.numInvolutions G = 1 := by
      rw [e.numInvolutions_eq, Group.numInvolutions_multiplicative_zmod]
      decide
    omega

/-- Rational-cast form of `half_sub_one_and_numInvolutions_eq_half_sub_four_iff`: a finite group
$G$ satisfies $|C(G)| = |G| / 2 - 1$ and $\mathcal{O}_2(G) = |G| / 2 - 4$ if and only if
$G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/10\mathbb{Z})$. -/
theorem half_sub_one_and_numInvolutions_eq_half_sub_four_iff_rat
    {G : Type*} [Group G] [Finite G] :
    ((Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ) / 2 - 1 ∧
      (Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 - 4) ↔
      Nonempty (G ≃* Multiplicative (ZMod 10)) := by
  rw [← half_sub_one_and_numInvolutions_eq_half_sub_four_iff (G := G)]
  constructor
  · rintro ⟨hC, hO2⟩
    exact ⟨Nat.cast_injective (R := ℚ) (by push_cast; linarith),
      Nat.cast_injective (R := ℚ) (by push_cast; linarith)⟩
  · rintro ⟨hC, hO2⟩
    have hCq : ((2 * Group.numCyclicSubgroups G + 2 : ℕ) : ℚ) = (Nat.card G : ℚ) :=
      congrArg Nat.cast hC
    have hOq : ((2 * Group.numInvolutions G + 8 : ℕ) : ℚ) = (Nat.card G : ℚ) :=
      congrArg Nat.cast hO2
    push_cast at hCq hOq
    exact ⟨by linarith, by linarith⟩

end HalfOrderMinusOneNearMaxInvolutions

/-! ### 3. Combined Classification for $|C(G)| = |G| / 2 - 1$ -/

section MainResultThree

/-- A finite group $G$ satisfies both $2 |C(G)| + 2 = |G|$ and $\mathcal{O}_2(G) = 1$ if and only
if $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/10\mathbb{Z})$ or
$G \simeq^* \mathrm{SmallGroup20\_1}$. -/
theorem half_sub_one_and_numInvolutions_eq_one_iff {G : Type*} [Group G] [Finite G] :
    (2 * Group.numCyclicSubgroups G + 2 = Nat.card G ∧ Group.numInvolutions G = 1) ↔
      Nonempty (G ≃* Multiplicative (ZMod 10)) ∨ Nonempty (G ≃* SmallGroup20_1) := by
  constructor
  · intro h
    exact (lemma9 ((half_sub_one_numInvolutions_one_iff_propertyP4 G).mp h)).2
  · rintro (h | h)
    · obtain ⟨e⟩ := h
      exact ⟨(half_sub_one_and_numInvolutions_eq_half_sub_four_iff.mpr ⟨e⟩).1, by
        rw [e.numInvolutions_eq, Group.numInvolutions_multiplicative_zmod]; decide⟩
    · obtain ⟨e⟩ := h
      have hcard20 : Nat.card G = 20 :=
        (Nat.card_congr e.toEquiv).trans natCard_smallGroup20_1
      have hcyc9 : Group.numCyclicSubgroups G = 9 :=
        e.numCyclicSubgroups_eq.trans numCyclicSubgroups_smallGroup20_1
      have hinv1 : Group.numInvolutions G = 1 :=
        e.numInvolutions_eq.trans numInvolutions_smallGroup20_1
      omega

/-- **Classification for $|C(G)| = |G| / 2 - 1$ (integer form)**:
let $G$ be a finite group with $2 |C(G)| + 2 = |G|$. Then:
1. $\mathcal{O}_2(G) = 1$ if and only if
   $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/10\mathbb{Z})$ or
   $G \simeq^* \mathrm{SmallGroup20\_1}$;
2. neither $2 \mathcal{O}_2(G) + 4 = |G|$ nor $2 \mathcal{O}_2(G) + 6 = |G|$ holds;
3. $2 \mathcal{O}_2(G) + 8 = |G|$ if and only if
   $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/10\mathbb{Z})$. -/
theorem theorem_mainresult_3 {G : Type*} [Group G] [Finite G]
    (hC : 2 * Group.numCyclicSubgroups G + 2 = Nat.card G) :
    (Group.numInvolutions G = 1 ↔
      Nonempty (G ≃* Multiplicative (ZMod 10)) ∨ Nonempty (G ≃* SmallGroup20_1)) ∧
    ¬ (2 * Group.numInvolutions G + 4 = Nat.card G ∨
      2 * Group.numInvolutions G + 6 = Nat.card G) ∧
    (2 * Group.numInvolutions G + 8 = Nat.card G ↔
      Nonempty (G ≃* Multiplicative (ZMod 10))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨fun hO2 ↦ half_sub_one_and_numInvolutions_eq_one_iff.mp ⟨hC, hO2⟩,
      fun h ↦ (half_sub_one_and_numInvolutions_eq_one_iff.mpr h).2⟩
  · rintro (h4 | h6)
    · exact not_half_sub_one_and_numInvolutions_eq_half_sub_two ⟨hC, h4⟩
    · exact not_half_sub_one_and_numInvolutions_eq_half_sub_three ⟨hC, h6⟩
  · exact ⟨fun h8 ↦ half_sub_one_and_numInvolutions_eq_half_sub_four_iff.mp ⟨hC, h8⟩,
      fun h ↦ (half_sub_one_and_numInvolutions_eq_half_sub_four_iff.mpr h).2⟩

/-- **Classification for $|C(G)| = |G| / 2 - 1$ (rational form)**:
let $G$ be a finite group with $|C(G)| = |G| / 2 - 1$. Then:
1. $\mathcal{O}_2(G) = 1$ if and only if
   $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/10\mathbb{Z})$ or
   $G \simeq^* \mathrm{SmallGroup20\_1}$;
2. neither $\mathcal{O}_2(G) = |G| / 2 - 2$ nor $\mathcal{O}_2(G) = |G| / 2 - 3$ holds;
3. $\mathcal{O}_2(G) = |G| / 2 - 4$ if and only if
   $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/10\mathbb{Z})$. -/
theorem theorem_mainresult_3_rat {G : Type*} [Group G] [Finite G]
    (hC : (Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ) / 2 - 1) :
    (Group.numInvolutions G = 1 ↔
      Nonempty (G ≃* Multiplicative (ZMod 10)) ∨ Nonempty (G ≃* SmallGroup20_1)) ∧
    ¬ ((Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 - 2 ∨
      (Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 - 3) ∧
    ((Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 - 4 ↔
      Nonempty (G ≃* Multiplicative (ZMod 10))) := by
  have hC_nat : 2 * Group.numCyclicSubgroups G + 2 = Nat.card G :=
    Nat.cast_injective (R := ℚ) (by push_cast; linarith)
  obtain ⟨h1, _, _⟩ := theorem_mainresult_3 hC_nat
  refine ⟨h1, ?_, ?_⟩
  · rintro (h2 | h3)
    · exact not_half_sub_one_and_numInvolutions_eq_half_sub_two_rat ⟨hC, h2⟩
    · exact not_half_sub_one_and_numInvolutions_eq_half_sub_three_rat ⟨hC, h3⟩
  · exact ⟨fun h4 ↦ half_sub_one_and_numInvolutions_eq_half_sub_four_iff_rat.mp ⟨hC, h4⟩,
      fun h ↦ (half_sub_one_and_numInvolutions_eq_half_sub_four_iff_rat.mpr h).2⟩

end MainResultThree

/-! ### 4. Classification for $|C(G)| = |G| / 2 + 1$ -/

section MainResultFour

/-- There exist infinitely many pairwise non-isomorphic finite groups $G$ satisfying
$2 |C(G)| = |G| + 2$ and $\mathcal{O}_2(G) = 1$. -/
theorem theorem_mainresult_4_part_one :
    ∃ (f : ℕ → Type) (_ : ∀ m, Group (f m)) (_ : ∀ m, Finite (f m)),
      (∀ i j, i ≠ j → IsEmpty (f i ≃* f j)) ∧
      ∀ m, 2 * Group.numCyclicSubgroups (f m) = Nat.card (f m) + 2 ∧
        Group.numInvolutions (f m) = 1 :=
  infinitely_many_half_add_one_numInvolutions_eq_one

/-- Rational-cast form of `theorem_mainresult_4_part_one`: there exist infinitely many pairwise
non-isomorphic finite groups $G$ satisfying $|C(G)| = |G| / 2 + 1$ and $\mathcal{O}_2(G) = 1$. -/
theorem theorem_mainresult_4_part_one_rat :
    ∃ (f : ℕ → Type) (_ : ∀ m, Group (f m)) (_ : ∀ m, Finite (f m)),
      (∀ i j, i ≠ j → IsEmpty (f i ≃* f j)) ∧
      ∀ m, (Group.numCyclicSubgroups (f m) : ℚ) = (Nat.card (f m) : ℚ) / 2 + 1 ∧
        Group.numInvolutions (f m) = 1 := by
  obtain ⟨f, hG, hF, hne, hprop⟩ := infinitely_many_half_add_one_numInvolutions_eq_one
  refine ⟨f, hG, hF, hne, fun m ↦ ?_⟩
  obtain ⟨hC, hO2⟩ := hprop m
  refine ⟨?_, hO2⟩
  have hq : ((2 * Group.numCyclicSubgroups (f m) : ℕ) : ℚ) =
      ((Nat.card (f m) + 2 : ℕ) : ℚ) :=
    congrArg Nat.cast hC
  push_cast at hq
  linarith

/-- No finite group $G$ satisfies both $2 |C(G)| = |G| + 2$ and $\mathcal{O}_2(G) = 3$. -/
theorem not_half_add_one_and_numInvolutions_eq_three {G : Type*} [Group G] [Finite G] :
    ¬ (2 * Group.numCyclicSubgroups G = Nat.card G + 2 ∧
      Group.numInvolutions G = 3) := by
  rintro ⟨hC, hO2⟩
  have hex := keyStep_excess_sum G
  have hsum2 : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
      (d.totient - 2) * Group.cyclicSubgroupCount G d = 2 := by
    omega
  obtain ⟨hc_5812, hc10⟩ := excess_sum_eq_two_counts hsum2
  obtain ⟨m, hm_cases, hcnt_m⟩ :
      ∃ m : ℕ, (m = 5 ∨ m = 8 ∨ m = 12) ∧ Group.cyclicSubgroupCount G m = 1 := by
    rcases (by omega :
        Group.cyclicSubgroupCount G 5 = 1 ∨
        Group.cyclicSubgroupCount G 8 = 1 ∨
        Group.cyclicSubgroupCount G 12 = 1) with h5 | h8 | h12
    · exact ⟨5, Or.inl rfl, h5⟩
    · exact ⟨8, Or.inr (Or.inl rfl), h8⟩
    · exact ⟨12, Or.inr (Or.inr rfl), h12⟩
  have hm_pos : 0 < m := by rcases hm_cases with rfl | rfl | rfl <;> decide
  obtain ⟨N, hN_cyc, hN_card⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos
    (by omega : 0 < Group.cyclicSubgroupCount G m)
  have hN_norm : N.Normal := normal_of_cyclicSubgroupCount_eq_one N (hN_card ▸ hcnt_m)
  have : Finite N := Subtype.finite
  obtain ⟨a_sub, ha_sub⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := N)
  let a : G := a_sub.1
  have ha_ord : orderOf a = m := (Subgroup.orderOf_coe a_sub).trans (ha_sub.trans hN_card)
  have hN_eq : N = Subgroup.zpowers a :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr a_sub.2)
      (by rw [Nat.card_zpowers, ha_ord, hN_card])).symm
  obtain ⟨t, ht, htN_raw⟩ := exists_involution_notMem_of_isCyclic_of_two_le N (by omega)
  have htN : t ∉ Subgroup.zpowers a := hN_eq ▸ htN_raw
  have hconj_mem : t * a * t⁻¹ ∈ Subgroup.zpowers a := hN_eq ▸ hN_norm.conj_mem a a_sub.2 t
  obtain ⟨k, hk_lt, hk_eq⟩ := exists_nat_pow_eq_of_mem_zpowers ha_ord hm_pos hconj_mem
  have hconj : t * a * t⁻¹ = a ^ k := hk_eq.symm
  have ha_kk : a ^ (k * k) = a ^ 1 := by
    calc a ^ (k * k) = t * a ^ k * t⁻¹ := (conj_pow_eq_pow_mul hconj k).symm
      _ = t * (t * a * t⁻¹) * t⁻¹ := by rw [← hconj]
      _ = (t * t) * a * (t * t)⁻¹ := by group
      _ = a ^ 1 := by rw [ht.mul_self, one_mul, inv_one, mul_one, pow_one]
  have hk_sq_mod : (k * k) % m = 1 % m := ha_ord ▸ pow_eq_pow_iff_modEq.mp ha_kk
  have hat_notMem : a * t ∉ Subgroup.zpowers a := fun hmem ↦
    htN ((Subgroup.mul_mem_cancel_left _ (Subgroup.mem_zpowers a)).mp hmem)
  rcases hm_cases with rfl | rfl | rfl
  · rcases (by decide : ∀ k < 5, k * k % 5 = 1 % 5 → k = 1 ∨ k = 4) k hk_lt hk_sq_mod with
      rfl | rfl
    · have hcomm : Commute a t :=
        (mul_inv_eq_iff_eq_mul.mp (by simpa using hconj)).symm
      have hcop : (orderOf a).Coprime (orderOf t) := by
        rw [ha_ord, ht.orderOf_eq_two]; decide
      have h10 : orderOf (a * t) = 10 := by
        rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, ha_ord, ht.orderOf_eq_two]
      have := cyclicSubgroupCount_pos_of_exists_orderOf ⟨a * t, h10⟩
      omega
    · have := four_le_numInvolutions_of_step ha_ord ht htN hconj
        (s := 1) (by decide) (by decide) (by decide)
      omega
  · rcases (by decide : ∀ k < 8, k * k % 8 = 1 % 8 → k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7) k hk_lt
      hk_sq_mod with rfl | rfl | rfl | rfl
    · have hsq : (a * t) ^ 2 = a ^ 2 := by simpa using mul_involution_sq_eq ht hconj 1
      have hsq4 : orderOf ((a * t) ^ 2) = 4 := by rw [hsq, orderOf_pow, ha_ord]; decide
      have hord8 : orderOf (a * t) = 8 :=
        orderOf_eq_two_mul_of_orderOf_sq (by decide) hsq4
      have := two_le_cyclicSubgroupCount_of_notMem_zpowers ha_ord hord8 hat_notMem
      omega
    · have := four_le_numInvolutions_of_step ha_ord ht htN hconj
        (s := 2) (by decide) (by decide) (by decide)
      omega
    · have hsq : (a * t) ^ 2 = a ^ 6 := by simpa using mul_involution_sq_eq ht hconj 1
      have hsq4 : orderOf ((a * t) ^ 2) = 4 := by rw [hsq, orderOf_pow, ha_ord]; decide
      have hord8 : orderOf (a * t) = 8 :=
        orderOf_eq_two_mul_of_orderOf_sq (by decide) hsq4
      have := two_le_cyclicSubgroupCount_of_notMem_zpowers ha_ord hord8 hat_notMem
      omega
    · have := four_le_numInvolutions_of_step ha_ord ht htN hconj
        (s := 1) (by decide) (by decide) (by decide)
      omega
  · rcases (by decide : ∀ k < 12, k * k % 12 = 1 % 12 → k = 1 ∨ k = 5 ∨ k = 7 ∨ k = 11) k hk_lt
      hk_sq_mod with rfl | rfl | rfl | rfl
    · have hsq : (a * t) ^ 2 = a ^ 2 := by simpa using mul_involution_sq_eq ht hconj 1
      have hsq6 : orderOf ((a * t) ^ 2) = 6 := by rw [hsq, orderOf_pow, ha_ord]; decide
      have hord12 : orderOf (a * t) = 12 :=
        orderOf_eq_two_mul_of_orderOf_sq (by decide) hsq6
      have := two_le_cyclicSubgroupCount_of_notMem_zpowers ha_ord hord12 hat_notMem
      omega
    · have := four_le_numInvolutions_of_step ha_ord ht htN hconj
        (s := 2) (by decide) (by decide) (by decide)
      omega
    · have := four_le_numInvolutions_of_step ha_ord ht htN hconj
        (s := 3) (by decide) (by decide) (by decide)
      omega
    · have := four_le_numInvolutions_of_step ha_ord ht htN hconj
        (s := 1) (by decide) (by decide) (by decide)
      omega

/-- Rational-cast form of `not_half_add_one_and_numInvolutions_eq_three`: no finite group $G$
satisfies $|C(G)| = |G| / 2 + 1$ and $\mathcal{O}_2(G) = 3$. -/
theorem not_half_add_one_and_numInvolutions_eq_three_rat {G : Type*} [Group G] [Finite G] :
    ¬ ((Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ) / 2 + 1 ∧
      Group.numInvolutions G = 3) := by
  rintro ⟨hC, hO2⟩
  apply not_half_add_one_and_numInvolutions_eq_three (G := G)
  exact ⟨Nat.cast_injective (R := ℚ) (by push_cast; linarith), hO2⟩

/-- A finite group $G$ satisfies both $2 |C(G)| = |G| + 2$ and $2 \mathcal{O}_2(G) = |G|$ if and
only if $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
theorem half_add_one_and_numInvolutions_eq_half_iff {G : Type*} [Group G] [Finite G] :
    (2 * Group.numCyclicSubgroups G = Nat.card G + 2 ∧
      2 * Group.numInvolutions G = Nat.card G) ↔
      Nonempty (G ≃* Multiplicative (ZMod 2)) := by
  constructor
  · rintro ⟨hC, hO2⟩
    have hcyc := Group.numCyclicSubgroups_eq_one_add_numInvolutions_add_sum G
    have hnat := Group.natCard_eq_one_add_numInvolutions_add_sum G
    have hsum0 : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
        Group.cyclicSubgroupCount G d = 0 := by
      omega
    have htot0 : ∑ d ∈ (Nat.card G).divisors.filter (2 < ·),
        d.totient * Group.cyclicSubgroupCount G d = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by
        rw [(Finset.sum_eq_zero_iff.mp hsum0) d hd, mul_zero]
    have hcard2 : Nat.card G = 2 := by omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact nonempty_mulEquiv_zmod_of_isCyclic (isCyclic_of_prime_card hcard2) hcard2
  · rintro ⟨e⟩
    have hcard2 : Nat.card G = 2 := by
      rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hcyc2 : Group.numCyclicSubgroups G = 2 := by
      rw [e.numCyclicSubgroups_eq, Group.numCyclicSubgroups_multiplicative_zmod,
        ArithmeticFunction.sigma_zero_apply]
      decide
    have hinv1 : Group.numInvolutions G = 1 := by
      rw [e.numInvolutions_eq, Group.numInvolutions_multiplicative_zmod]
      decide
    omega

/-- Rational-cast form of `half_add_one_and_numInvolutions_eq_half_iff`: a finite group $G$
satisfies $|C(G)| = |G| / 2 + 1$ and $\mathcal{O}_2(G) = |G| / 2$ if and only if
$G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
theorem half_add_one_and_numInvolutions_eq_half_iff_rat {G : Type*} [Group G] [Finite G] :
    ((Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ) / 2 + 1 ∧
      (Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2) ↔
      Nonempty (G ≃* Multiplicative (ZMod 2)) := by
  rw [← half_add_one_and_numInvolutions_eq_half_iff (G := G)]
  constructor
  · rintro ⟨hC, hO2⟩
    exact ⟨Nat.cast_injective (R := ℚ) (by push_cast; linarith),
      Nat.cast_injective (R := ℚ) (by push_cast; linarith)⟩
  · rintro ⟨hC, hO2⟩
    have hCq : ((2 * Group.numCyclicSubgroups G : ℕ) : ℚ) = ((Nat.card G + 2 : ℕ) : ℚ) :=
      congrArg Nat.cast hC
    have hOq : ((2 * Group.numInvolutions G : ℕ) : ℚ) = (Nat.card G : ℚ) :=
      congrArg Nat.cast hO2
    push_cast at hCq hOq
    exact ⟨by linarith, by linarith⟩

/-- A finite group $G$ satisfies both $2 |C(G)| = |G| + 2$ and $2 \mathcal{O}_2(G) + 2 = |G|$ if
and only if $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$. -/
theorem half_add_one_and_numInvolutions_eq_half_sub_one_iff {G : Type*} [Group G] [Finite G] :
    (2 * Group.numCyclicSubgroups G = Nat.card G + 2 ∧
      2 * Group.numInvolutions G + 2 = Nat.card G) ↔
      Nonempty (G ≃* Multiplicative (ZMod 4)) := by
  constructor
  · rintro ⟨hC, hO2⟩
    set n := Group.numInvolutions G + 1
    have hcard : Nat.card G = 2 * n := by omega
    have hcyc := Group.numCyclicSubgroups_eq_one_add_numInvolutions_add_sum G
    have hnat := Group.natCard_eq_one_add_numInvolutions_add_sum G
    let S : Finset ℕ := (Nat.card G).divisors.filter (2 < ·)
    have hsum1 : ∑ d ∈ S, Group.cyclicSubgroupCount G d = 1 := by dsimp only [S]; omega
    have htot_sum : ∑ d ∈ S, d.totient * Group.cyclicSubgroupCount G d = n := by
      dsimp only [S]; omega
    obtain ⟨d, hdS, hd_cnt, hd_zero⟩ := sum_eq_one_exists hsum1
    have htot_eq : d.totient = n := by
      have hm := totient_mul_eq_of_sum_single hdS hd_zero htot_sum
      rwa [hd_cnt, mul_one] at hm
    obtain ⟨hd_dvdG, hd_form⟩ := eq_four_or_odd_prime_of_cyclicSubgroupCount_pos hdS (by omega)
      fun k hkS hklt ↦ hd_zero k hkS hklt.ne
    have hd_dvd : d ∣ 2 * n := hcard ▸ hd_dvdG
    rcases hd_form with rfl | ⟨hp, _⟩
    · have htot4 : (4 : ℕ).totient = 2 := by decide
      have hcard4 : Nat.card G = 4 := by omega
      obtain ⟨H, _, hH⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos
        (by omega : 0 < Group.cyclicSubgroupCount G 4)
      have hcycG : IsCyclic G := isCyclic_of_subgroup_natCard_eq H (hH.trans hcard4.symm)
      exact nonempty_mulEquiv_zmod_of_isCyclic hcycG hcard4
    · exfalso
      have htotp : d.totient = d - 1 := Nat.totient_prime hp
      have hd_dvd2 : d ∣ 2 := (Nat.dvd_add_right hd_dvd).mp ⟨2, by omega⟩
      have := Nat.le_of_dvd (by decide) hd_dvd2
      have := (Finset.mem_filter.mp hdS).2
      omega
  · rintro ⟨e⟩
    have hcard4 : Nat.card G = 4 := by
      rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hcyc3 : Group.numCyclicSubgroups G = 3 := by
      rw [e.numCyclicSubgroups_eq, Group.numCyclicSubgroups_multiplicative_zmod,
        ArithmeticFunction.sigma_zero_apply]
      decide
    have hinv1 : Group.numInvolutions G = 1 := by
      rw [e.numInvolutions_eq, Group.numInvolutions_multiplicative_zmod]
      decide
    omega

/-- Rational-cast form of `half_add_one_and_numInvolutions_eq_half_sub_one_iff`: a finite group
$G$ satisfies $|C(G)| = |G| / 2 + 1$ and $\mathcal{O}_2(G) = |G| / 2 - 1$ if and only if
$G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$. -/
theorem half_add_one_and_numInvolutions_eq_half_sub_one_iff_rat {G : Type*} [Group G] [Finite G] :
    ((Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ) / 2 + 1 ∧
      (Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 - 1) ↔
      Nonempty (G ≃* Multiplicative (ZMod 4)) := by
  rw [← half_add_one_and_numInvolutions_eq_half_sub_one_iff (G := G)]
  constructor
  · rintro ⟨hC, hO2⟩
    exact ⟨Nat.cast_injective (R := ℚ) (by push_cast; linarith),
      Nat.cast_injective (R := ℚ) (by push_cast; linarith)⟩
  · rintro ⟨hC, hO2⟩
    have hCq : ((2 * Group.numCyclicSubgroups G : ℕ) : ℚ) = ((Nat.card G + 2 : ℕ) : ℚ) :=
      congrArg Nat.cast hC
    have hOq : ((2 * Group.numInvolutions G + 2 : ℕ) : ℚ) = (Nat.card G : ℚ) :=
      congrArg Nat.cast hO2
    push_cast at hCq hOq
    exact ⟨by linarith, by linarith⟩

private lemma zmod_six_of_two_unique_cyclic_gt_two {G : Type*} [Group G] [Finite G]
    {n d₁ d₂ : ℕ} (hcard : Nat.card G = 2 * n) (hO2 : Group.numInvolutions G + 2 = n)
    (hlt : d₁ < d₂) (hd₁S : d₁ ∈ (Nat.card G).divisors.filter (2 < ·))
    (hd₂S : d₂ ∈ (Nat.card G).divisors.filter (2 < ·))
    (hcnt₁ : Group.cyclicSubgroupCount G d₁ = 1) (hcnt₂ : Group.cyclicSubgroupCount G d₂ = 1)
    (hzero : ∀ k ∈ (Nat.card G).divisors.filter (2 < ·),
      k ≠ d₁ → k ≠ d₂ → Group.cyclicSubgroupCount G k = 0)
    (htot : d₁.totient + d₂.totient = n + 1) :
    Nonempty (G ≃* Multiplicative (ZMod 6)) := by
  rcases two_unique_cyclic_gt_two_dichotomy hcard hlt hd₁S hd₂S hcnt₁ hcnt₂ hzero (by omega) with
    ⟨hcycG, hO2_eq1⟩ | ⟨rfl, hp₂, hp₂_ne2, hd₁_dvd, _⟩ | ⟨rfl, rfl, hd₂_dvd⟩
  · exact nonempty_mulEquiv_zmod_of_isCyclic hcycG (by omega)
  · exfalso
    have htot4 : (4 : ℕ).totient = 2 := by decide
    have htotp : d₂.totient = d₂ - 1 := Nat.totient_prime hp₂
    have := hp₂.two_le
    have hn_eq : n = d₂ := by omega
    rw [hn_eq] at hd₁_dvd
    obtain ⟨t, ht⟩ := hd₁_dvd
    have h2_dvd : 2 ∣ d₂ := ⟨t, by omega⟩
    exact hp₂_ne2 (((Nat.dvd_prime hp₂).mp h2_dvd).resolve_left (by decide)).symm
  · exfalso
    have : (3 : ℕ).totient + (4 : ℕ).totient = 4 := by decide
    have hn3 : n = 3 := by omega
    rw [hn3] at hd₂_dvd
    exact absurd hd₂_dvd (by decide)

/-- A finite group $G$ satisfies both $2 |C(G)| = |G| + 2$ and $2 \mathcal{O}_2(G) + 4 = |G|$ if
and only if $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z})$. -/
theorem half_add_one_and_numInvolutions_eq_half_sub_two_iff {G : Type*} [Group G] [Finite G] :
    (2 * Group.numCyclicSubgroups G = Nat.card G + 2 ∧
      2 * Group.numInvolutions G + 4 = Nat.card G) ↔
      Nonempty (G ≃* Multiplicative (ZMod 6)) := by
  constructor
  · rintro ⟨hC, hO2⟩
    set n := Group.numInvolutions G + 2
    have hcard : Nat.card G = 2 * n := by omega
    have hO2_n : Group.numInvolutions G + 2 = n := rfl
    have hcyc := Group.numCyclicSubgroups_eq_one_add_numInvolutions_add_sum G
    have hnat := Group.natCard_eq_one_add_numInvolutions_add_sum G
    let S : Finset ℕ := (Nat.card G).divisors.filter (2 < ·)
    have hsum2 : ∑ d ∈ S, Group.cyclicSubgroupCount G d = 2 := by dsimp only [S]; omega
    have htot_sum : ∑ d ∈ S, d.totient * Group.cyclicSubgroupCount G d = n + 1 := by
      dsimp only [S]; omega
    rcases sum_eq_two_cases hsum2 with
      ⟨d, hdS, hd_cnt, hd_zero⟩ | ⟨d₁, hd₁S, d₂, hd₂S, hd_ne, hcnt₁, hcnt₂, hzero⟩
    · exfalso
      have htot_eq : 2 * d.totient = n + 1 := by
        have hm := totient_mul_eq_of_sum_single hdS hd_zero htot_sum
        rwa [hd_cnt, mul_comm] at hm
      obtain ⟨hd_dvdG, hd_form⟩ := eq_four_or_odd_prime_of_cyclicSubgroupCount_pos hdS (by omega)
        fun k hkS hklt ↦ hd_zero k hkS hklt.ne
      have hd_dvd : d ∣ 2 * n := hcard ▸ hd_dvdG
      rcases hd_form with rfl | ⟨hp, hp_ne2⟩
      · have htot4 : (4 : ℕ).totient = 2 := by decide
        have hn3 : n = 3 := by omega
        rw [hn3] at hd_dvd
        exact absurd hd_dvd (by decide)
      · have htotp : d.totient = d - 1 := Nat.totient_prime hp
        have := hp.two_le
        have h4p : 2 * n + 6 = d * 4 := by omega
        have hd_dvd6 : d ∣ 6 := (Nat.dvd_add_right hd_dvd).mp ⟨4, h4p⟩
        have hd_le6 : d ≤ 6 := Nat.le_of_dvd (by decide) hd_dvd6
        have hd3 : d = 3 :=
          (by decide : ∀ p ≤ 6, p ∣ 6 → p.Prime → p ≠ 2 → p = 3) d hd_le6 hd_dvd6 hp hp_ne2
        subst hd3
        have hcard6 : Nat.card G = 6 := by omega
        have hle1 := cyclicSubgroupCount_le_one_of_natCard_eq_two_mul_odd (p := 3) ⟨1, rfl⟩ hcard6
        omega
    · have htot12 :=
        totient_add_totient_eq_of_two_unique hd_ne hd₁S hd₂S hcnt₁ hcnt₂ hzero htot_sum
      rcases lt_or_gt_of_ne hd_ne with hlt | hgt
      · exact zmod_six_of_two_unique_cyclic_gt_two hcard hO2_n hlt hd₁S hd₂S hcnt₁ hcnt₂
          hzero htot12
      · exact zmod_six_of_two_unique_cyclic_gt_two hcard hO2_n hgt hd₂S hd₁S hcnt₂ hcnt₁
          (fun k hkS hk2 hk1 ↦ hzero k hkS hk1 hk2) ((add_comm _ _).trans htot12)
  · rintro ⟨e⟩
    have hcard6 : Nat.card G = 6 := by
      rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hcyc4 : Group.numCyclicSubgroups G = 4 := by
      rw [e.numCyclicSubgroups_eq, Group.numCyclicSubgroups_multiplicative_zmod,
        ArithmeticFunction.sigma_zero_apply]
      decide
    have hinv1 : Group.numInvolutions G = 1 := by
      rw [e.numInvolutions_eq, Group.numInvolutions_multiplicative_zmod]
      decide
    omega

/-- Rational-cast form of `half_add_one_and_numInvolutions_eq_half_sub_two_iff`: a finite group
$G$ satisfies $|C(G)| = |G| / 2 + 1$ and $\mathcal{O}_2(G) = |G| / 2 - 2$ if and only if
$G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z})$. -/
theorem half_add_one_and_numInvolutions_eq_half_sub_two_iff_rat {G : Type*} [Group G] [Finite G] :
    ((Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ) / 2 + 1 ∧
      (Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 - 2) ↔
      Nonempty (G ≃* Multiplicative (ZMod 6)) := by
  rw [← half_add_one_and_numInvolutions_eq_half_sub_two_iff (G := G)]
  constructor
  · rintro ⟨hC, hO2⟩
    exact ⟨Nat.cast_injective (R := ℚ) (by push_cast; linarith),
      Nat.cast_injective (R := ℚ) (by push_cast; linarith)⟩
  · rintro ⟨hC, hO2⟩
    have hCq : ((2 * Group.numCyclicSubgroups G : ℕ) : ℚ) = ((Nat.card G + 2 : ℕ) : ℚ) :=
      congrArg Nat.cast hC
    have hOq : ((2 * Group.numInvolutions G + 4 : ℕ) : ℚ) = (Nat.card G : ℚ) :=
      congrArg Nat.cast hO2
    push_cast at hCq hOq
    exact ⟨by linarith, by linarith⟩

/-- **Classification for $|C(G)| = |G| / 2 + 1$ (integer form)**:
let $G$ be a finite group with $2 |C(G)| = |G| + 2$. Then:
1. $\mathcal{O}_2(G) \ne 3$;
2. $2 \mathcal{O}_2(G) = |G|$ if and only if
   $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$;
3. $2 \mathcal{O}_2(G) + 2 = |G|$ if and only if
   $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$;
4. $2 \mathcal{O}_2(G) + 4 = |G|$ if and only if
   $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z})$. -/
theorem theorem_mainresult_4 {G : Type*} [Group G] [Finite G]
    (hC : 2 * Group.numCyclicSubgroups G = Nat.card G + 2) :
    Group.numInvolutions G ≠ 3 ∧
    (2 * Group.numInvolutions G = Nat.card G ↔
      Nonempty (G ≃* Multiplicative (ZMod 2))) ∧
    (2 * Group.numInvolutions G + 2 = Nat.card G ↔
      Nonempty (G ≃* Multiplicative (ZMod 4))) ∧
    (2 * Group.numInvolutions G + 4 = Nat.card G ↔
      Nonempty (G ≃* Multiplicative (ZMod 6))) := by
  refine ⟨fun h3 ↦ not_half_add_one_and_numInvolutions_eq_three ⟨hC, h3⟩, ?_, ?_, ?_⟩
  · exact ⟨fun h ↦ half_add_one_and_numInvolutions_eq_half_iff.mp ⟨hC, h⟩,
      fun h ↦ (half_add_one_and_numInvolutions_eq_half_iff.mpr h).2⟩
  · exact ⟨fun h ↦ half_add_one_and_numInvolutions_eq_half_sub_one_iff.mp ⟨hC, h⟩,
      fun h ↦ (half_add_one_and_numInvolutions_eq_half_sub_one_iff.mpr h).2⟩
  · exact ⟨fun h ↦ half_add_one_and_numInvolutions_eq_half_sub_two_iff.mp ⟨hC, h⟩,
      fun h ↦ (half_add_one_and_numInvolutions_eq_half_sub_two_iff.mpr h).2⟩

/-- **Classification for $|C(G)| = |G| / 2 + 1$ (rational form)**:
let $G$ be a finite group with $|C(G)| = |G| / 2 + 1$. Then:
1. $\mathcal{O}_2(G) \ne 3$;
2. $\mathcal{O}_2(G) = |G| / 2$ if and only if
   $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$;
3. $\mathcal{O}_2(G) = |G| / 2 - 1$ if and only if
   $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$;
4. $\mathcal{O}_2(G) = |G| / 2 - 2$ if and only if
   $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z})$. -/
theorem theorem_mainresult_4_rat {G : Type*} [Group G] [Finite G]
    (hC : (Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ) / 2 + 1) :
    Group.numInvolutions G ≠ 3 ∧
    ((Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 ↔
      Nonempty (G ≃* Multiplicative (ZMod 2))) ∧
    ((Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 - 1 ↔
      Nonempty (G ≃* Multiplicative (ZMod 4))) ∧
    ((Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 - 2 ↔
      Nonempty (G ≃* Multiplicative (ZMod 6))) := by
  refine ⟨fun h3 ↦ not_half_add_one_and_numInvolutions_eq_three_rat ⟨hC, h3⟩, ?_, ?_, ?_⟩
  · exact ⟨fun h ↦ half_add_one_and_numInvolutions_eq_half_iff_rat.mp ⟨hC, h⟩,
      fun h ↦ (half_add_one_and_numInvolutions_eq_half_iff_rat.mpr h).2⟩
  · exact ⟨fun h ↦ half_add_one_and_numInvolutions_eq_half_sub_one_iff_rat.mp ⟨hC, h⟩,
      fun h ↦ (half_add_one_and_numInvolutions_eq_half_sub_one_iff_rat.mpr h).2⟩
  · exact ⟨fun h ↦ half_add_one_and_numInvolutions_eq_half_sub_two_iff_rat.mp ⟨hC, h⟩,
      fun h ↦ (half_add_one_and_numInvolutions_eq_half_sub_two_iff_rat.mpr h).2⟩

/-- **Complete five-part statement for $|C(G)| = |G| / 2 + 1$ (integer form)** combining the
infinite family with $\mathcal{O}_2(G) = 1$ and the classification/non-existence statements for
all finite groups $G$ satisfying $2 |C(G)| = |G| + 2$. -/
theorem theorem_mainresult_4_full :
    (∃ (f : ℕ → Type) (_ : ∀ m, Group (f m)) (_ : ∀ m, Finite (f m)),
      (∀ i j, i ≠ j → IsEmpty (f i ≃* f j)) ∧
      ∀ m, 2 * Group.numCyclicSubgroups (f m) = Nat.card (f m) + 2 ∧
        Group.numInvolutions (f m) = 1) ∧
    ∀ {G : Type*} [Group G] [Finite G],
      2 * Group.numCyclicSubgroups G = Nat.card G + 2 →
      Group.numInvolutions G ≠ 3 ∧
      (2 * Group.numInvolutions G = Nat.card G ↔
        Nonempty (G ≃* Multiplicative (ZMod 2))) ∧
      (2 * Group.numInvolutions G + 2 = Nat.card G ↔
        Nonempty (G ≃* Multiplicative (ZMod 4))) ∧
      (2 * Group.numInvolutions G + 4 = Nat.card G ↔
        Nonempty (G ≃* Multiplicative (ZMod 6))) :=
  ⟨theorem_mainresult_4_part_one, fun hC ↦ theorem_mainresult_4 hC⟩

/-- **Complete five-part statement for $|C(G)| = |G| / 2 + 1$ (rational form)** combining the
infinite family with $\mathcal{O}_2(G) = 1$ and the classification/non-existence statements for
all finite groups $G$ satisfying $|C(G)| = |G| / 2 + 1$. -/
theorem theorem_mainresult_4_full_rat :
    (∃ (f : ℕ → Type) (_ : ∀ m, Group (f m)) (_ : ∀ m, Finite (f m)),
      (∀ i j, i ≠ j → IsEmpty (f i ≃* f j)) ∧
      ∀ m, (Group.numCyclicSubgroups (f m) : ℚ) = (Nat.card (f m) : ℚ) / 2 + 1 ∧
        Group.numInvolutions (f m) = 1) ∧
    ∀ {G : Type*} [Group G] [Finite G],
      (Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ) / 2 + 1 →
      Group.numInvolutions G ≠ 3 ∧
      ((Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 ↔
        Nonempty (G ≃* Multiplicative (ZMod 2))) ∧
      ((Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 - 1 ↔
        Nonempty (G ≃* Multiplicative (ZMod 4))) ∧
      ((Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 - 2 ↔
        Nonempty (G ≃* Multiplicative (ZMod 6))) :=
  ⟨theorem_mainresult_4_part_one_rat, fun hC ↦ theorem_mainresult_4_rat hC⟩

end MainResultFour

end Papers.arxiv_2506_21163

end
