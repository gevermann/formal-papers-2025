module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Lucchini, "Finite groups with
   regular subgroup graph", arXiv:2504.11480, https://arxiv.org/abs/2504.11480. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Galois.FrattiniExtension
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2504_11480.CyclicAndElemAbelian
public import Papers.arxiv_2504_11480.OddMinimalClaim
public import Papers.arxiv_2504_11480.QuotientTwoClaim
public import Papers.arxiv_2504_11480.SubgroupGraph

import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.ZGroup

/-!
# Abelian Structure, Squarefree Order, and Main Theorem (Claims 5, 6, and Main Theorem)

This module completes Andrea Lucchini's proof that a finite group $G$ has a regular subgroup graph
$\Gamma(G)$ if and only if $G$ is cyclic of squarefree order:

1. **Claim 5**: From $G = N Q$ with $Q$ an elementary abelian Sylow $2$-subgroup (Claims 3 and 4)
   and $N \le C_G(A)$ for every order-$2$ subgroup $A$ (Claim 2), we have $[N, Q] = 1$, so $G$ is
   abelian and every Sylow subgroup of $G$ is elementary abelian.
2. **Claim 6**: If a Sylow $p$-subgroup $P$ of $G$ had order $p^d$ with $d \ge 2$, taking a
   maximal subgroup $X$ of $G$ of index $p$ gives $\alpha(X) + 1 = \alpha(G)$, hence
   $\alpha_p(X) + 1 = \alpha_p(G)$ and $p^d = p^{d-1} + p - 1$, a contradiction. Thus $|G|$ is
   squarefree and $G$ is cyclic.
3. **Main Theorem**: For any finite group $G$, $\Gamma(G)$ is regular if and only if $G$ is cyclic
   and $|G|$ is squarefree (stated both in terms of `IsRegularSubgroupGraph G`,
   `SimpleGraph.IsRegular`, and `SimpleGraph.IsRegularOfDegree`).

## Main declarations

- `Papers.arxiv_2504_11480.isMulCommutative_of_isRegularSubgroupGraph`,
  `Papers.arxiv_2504_11480.sylow_isElementaryAbelian_of_isRegularSubgroupGraph`: Claim 5.
- `Papers.arxiv_2504_11480.squarefree_natCard_of_isRegularSubgroupGraph`,
  `Papers.arxiv_2504_11480.isCyclic_of_isRegularSubgroupGraph`: Claim 6.
- `Papers.arxiv_2504_11480.isRegularSubgroupGraph_iff_isCyclic_and_squarefree`,
  `Papers.arxiv_2504_11480.subgroupGraph_isRegular_iff_isCyclic_and_squarefree`,
  `Papers.arxiv_2504_11480.exists_isRegularOfDegree_subgroupGraph_iff`: Main Theorem.

## Source correspondence

`main.tex` (`arXiv:2504.11480`):
- `main.tex:139-141`: Main Theorem.
- `main.tex:191-198`: Claim 5 ($G$ is abelian and all its Sylow subgroups are elementary abelian).
- `main.tex:200-210`: Claim 6 ($G$ is cyclic with square-free order; note `main.tex:205-206` takes
  a maximal subgroup $X$ of index $p$ and prints minor typos `"pf G"` / `"\alpha_p(q)"` /
  `"\alpha_p(G)"` for `"of G"` / `"\alpha_q(G)"`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_11480

open Subgroup
open scoped IsMulCommutative

/-! ### 1. Claim 5: $G$ is Abelian with Elementary Abelian Sylow Subgroups -/

section ClaimFive

/-- **Claim 5 (abelian)**: if $\Gamma(G)$ is regular, then $G$ is abelian. -/
theorem isMulCommutative_of_isRegularSubgroupGraph {G : Type*} [Group G] [Finite G]
    (hreg : IsRegularSubgroupGraph G) : IsMulCommutative G := by
  let N := oddMinimalClosure G
  have hN_comm : IsMulCommutative N := oddMinimalClosure_isMulCommutative hreg
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q : Sylow 2 G := default
  have hsup : N ⊔ (Q : Subgroup G) = ⊤ := oddMinimalClosure_sup_sylow_two_eq_top hreg Q
  have hQ_elem : Group.IsElementaryAbelianPGroup 2 Q := sylow_two_isElementaryAbelian hreg Q
  have hQ_comm : IsMulCommutative Q := hQ_elem.1
  have hNQ_comm : ∀ n ∈ N, ∀ q ∈ (Q : Subgroup G), n * q = q * n := by
    intro n hn q hq
    rcases eq_or_ne q 1 with rfl | hq1
    · simp
    · have hq_sq : q ^ 2 = 1 := by
        have hpow : (⟨q, hq⟩ : Q) ^ 2 = 1 := hQ_elem.2 ⟨q, hq⟩
        simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hpow
      have hord : orderOf q = 2 := orderOf_eq_prime hq_sq hq1
      have hA_card : Nat.card (Subgroup.zpowers q) = 2 := (Nat.card_zpowers q).trans hord
      have hcent := oddMinimalClosure_le_centralizer_of_natCard_eq_two hreg hA_card
      exact (Subgroup.mem_centralizer_iff.mp (hcent hn) q (Subgroup.mem_zpowers q)).symm
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  have ha_sup : a ∈ N ⊔ (Q : Subgroup G) := hsup.symm ▸ Subgroup.mem_top a
  have hb_sup : b ∈ N ⊔ (Q : Subgroup G) := hsup.symm ▸ Subgroup.mem_top b
  obtain ⟨n₁, hn₁, q₁, hq₁, rfl⟩ :=
    (@Subgroup.mem_sup_of_normal_left _ _ N (Q : Subgroup G) oddMinimalClosure_normal _).mp ha_sup
  obtain ⟨n₂, hn₂, q₂, hq₂, rfl⟩ :=
    (@Subgroup.mem_sup_of_normal_left _ _ N (Q : Subgroup G) oddMinimalClosure_normal _).mp hb_sup
  have hn₁₂ : n₁ * n₂ = n₂ * n₁ :=
    congrArg Subtype.val (mul_comm' (⟨n₁, hn₁⟩ : N) ⟨n₂, hn₂⟩)
  have hq₁₂ : q₁ * q₂ = q₂ * q₁ :=
    congrArg Subtype.val (mul_comm' (⟨q₁, hq₁⟩ : Q) ⟨q₂, hq₂⟩)
  calc (n₁ * q₁) * (n₂ * q₂) = n₁ * (q₁ * n₂) * q₂ := by group
    _ = n₁ * (n₂ * q₁) * q₂ := by rw [hNQ_comm n₂ hn₂ q₁ hq₁]
    _ = (n₁ * n₂) * (q₁ * q₂) := by group
    _ = (n₂ * n₁) * (q₂ * q₁) := by rw [hn₁₂, hq₁₂]
    _ = n₂ * (n₁ * q₂) * q₁ := by group
    _ = n₂ * (q₂ * n₁) * q₁ := by rw [hNQ_comm n₁ hn₁ q₂ hq₂]
    _ = (n₂ * q₂) * (n₁ * q₁) := by group

/-- **Claim 5 (Sylow structure)**: if $\Gamma(G)$ is regular, then every Sylow $p$-subgroup of
$G$ is an elementary abelian $p$-group. -/
theorem sylow_isElementaryAbelian_of_isRegularSubgroupGraph {G : Type*} [Group G] [Finite G]
    (hreg : IsRegularSubgroupGraph G) {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    Group.IsElementaryAbelianPGroup p P := by
  by_cases hp2 : p = 2
  · subst hp2
    exact sylow_two_isElementaryAbelian hreg P
  · let N := oddMinimalClosure G
    have hPN : (P : Subgroup G) ≤ N := by
      intro x hx
      obtain ⟨k, hk⟩ := P.isPGroup ⟨x, hx⟩
      have hxk : x ^ (p ^ k) = 1 :=
        by simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hk
      have hquot : IsPGroup 2 (G ⧸ N) := quotient_oddMinimalClosure_isPGroup_two hreg
      obtain ⟨m, hm⟩ := hquot (QuotientGroup.mk' N x)
      have hbar_p : (QuotientGroup.mk' N x) ^ (p ^ k) = 1 := by
        rw [← map_pow, hxk, map_one]
      have hp_not_dvd : ¬ p ∣ 2 := fun hdvd ↦
        hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p hdvd).resolve_left (Fact.out : p.Prime).ne_one)
      have hcop : Nat.Coprime (p ^ k) (2 ^ m) :=
        ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp_not_dvd).pow k m
      have hord1 : orderOf (QuotientGroup.mk' N x) = 1 :=
        Nat.eq_one_of_dvd_coprimes hcop
          (orderOf_dvd_of_pow_eq_one hbar_p) (orderOf_dvd_of_pow_eq_one hm)
      exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp hord1)
    let P' : Sylow p N := P.subtype hPN
    have hP'_elem : Group.IsElementaryAbelianPGroup p P' :=
      oddMinimalClosure_sylow_isElementaryAbelian hreg P'
    let e : P' ≃* P :=
      { toFun := fun ⟨⟨x, hxN⟩, hx⟩ ↦ ⟨x, by
          have hmem : (⟨x, hxN⟩ : N) ∈ P.subgroupOf N := by
            change (⟨x, hxN⟩ : N) ∈ (P.subtype hPN : Subgroup N) at hx
            rwa [Sylow.coe_subtype] at hx
          exact Subgroup.mem_subgroupOf.mp hmem⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hPN hx⟩, by
          rw [Sylow.coe_subtype]
          exact Subgroup.mem_subgroupOf.mpr hx⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_mul' := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ↦ rfl }
    exact (Group.isElementaryAbelianPGroup_congr e).mp hP'_elem

end ClaimFive

/-! ### 2. Claim 6: Squarefree Order and Cyclicity -/

section ClaimSix

private lemma normal_of_comm {G : Type*} [Group G] [IsMulCommutative G] (K : Subgroup G) :
    K.Normal :=
  ⟨fun _ hn g ↦ by rw [mul_comm' g, mul_inv_cancel_right]; exact hn⟩

private def coprimeSubgroup {G : Type*} [Group G] [IsMulCommutative G] (p : ℕ) : Subgroup G where
  carrier := {x : G | Nat.Coprime p (orderOf x)}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    have hdvd : orderOf (x * y) ∣ orderOf x * orderOf y :=
      (Commute.all x y).orderOf_mul_dvd_mul_orderOf
    exact (hx.mul_right hy).coprime_dvd_right hdvd
  inv_mem' {x} hx := by simpa [orderOf_inv] using hx

private lemma sylow_sup_coprimeSubgroup_eq_top {G : Type*} [Group G] [Finite G]
    [IsMulCommutative G] {p : ℕ} [Fact p.Prime] (hpG : p ∣ Nat.card G) (P : Sylow p G) :
    (P : Subgroup G) ⊔ coprimeSubgroup p = ⊤ := by
  have : Unique (Sylow p G) := Sylow.unique_of_normal P (normal_of_comm _)
  have hpP : p ∣ Nat.card P := P.dvd_card_of_dvd_card hpG
  have hpm : Nat.Coprime p P.index := P.card_coprime_index.coprime_dvd_left hpP
  refine eq_top_iff.mpr fun g _ ↦ ?_
  let k := Nat.card P
  let m := P.index
  have hkm : k * m = Nat.card G := P.card_mul_index
  have hbez : (1 : ℤ) = k * Nat.gcdA k m + m * Nat.gcdB k m := by
    have hgcd := Nat.gcd_eq_gcd_ab k m
    rw [P.card_coprime_index] at hgcd
    simpa using hgcd
  let v : G := (g ^ (k : ℤ)) ^ Nat.gcdA k m
  let u : G := (g ^ (m : ℤ)) ^ Nat.gcdB k m
  have hguv : g = v * u := by
    calc g = g ^ (1 : ℤ) := (zpow_one g).symm
      _ = g ^ (k * Nat.gcdA k m + m * Nat.gcdB k m) := by rw [← hbez]
      _ = g ^ ((k : ℤ) * Nat.gcdA k m) * g ^ ((m : ℤ) * Nat.gcdB k m) := zpow_add g _ _
      _ = v * u := by simp only [v, u, zpow_mul]
  have hv : v ∈ coprimeSubgroup p := by
    have hvm : v ^ m = 1 := by
      have : (v : G) ^ (m : ℤ) = 1 := by
        calc (v : G) ^ (m : ℤ)
            = g ^ ((k : ℤ) * Nat.gcdA k m * (m : ℤ)) := by simp only [v, ← zpow_mul]
          _ = g ^ (((k * m : ℕ) : ℤ) * Nat.gcdA k m) := by congr 1; push_cast; ring
          _ = (g ^ (Nat.card G : ℕ)) ^ Nat.gcdA k m := by rw [hkm, zpow_mul, zpow_natCast]
          _ = (1 : G) ^ Nat.gcdA k m := by rw [pow_card_eq_one']
          _ = 1 := one_zpow _
      simpa [zpow_natCast] using this
    exact hpm.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hvm)
  have hu : u ∈ (P : Subgroup G) := by
    have huk : u ^ k = 1 := by
      have : (u : G) ^ (k : ℤ) = 1 := by
        calc (u : G) ^ (k : ℤ)
            = g ^ ((m : ℤ) * Nat.gcdB k m * (k : ℤ)) := by simp only [u, ← zpow_mul]
          _ = g ^ (((k * m : ℕ) : ℤ) * Nat.gcdB k m) := by congr 1; push_cast; ring
          _ = (g ^ (Nat.card G : ℕ)) ^ Nat.gcdB k m := by rw [hkm, zpow_mul, zpow_natCast]
          _ = (1 : G) ^ Nat.gcdB k m := by rw [pow_card_eq_one']
          _ = 1 := one_zpow _
      simpa [zpow_natCast] using this
    obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp P.isPGroup
    have hord_dvd : orderOf u ∣ p ^ r := hr ▸ orderOf_dvd_of_pow_eq_one huk
    have hzu : IsPGroup p (Subgroup.zpowers u) := by
      rw [IsPGroup.iff_card, Nat.card_zpowers]
      obtain ⟨s, -, hs_eq⟩ := (Nat.dvd_prime_pow Fact.out).mp hord_dvd
      exact ⟨s, hs_eq⟩
    obtain ⟨Q, hQ⟩ := hzu.exists_le_sylow
    rw [Subsingleton.elim Q P] at hQ
    exact hQ (Subgroup.mem_zpowers u)
  rw [hguv]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hv) (Subgroup.mem_sup_left hu)

private lemma sylow_inf_coprimeSubgroup_eq_bot {G : Type*} [Group G] [IsMulCommutative G]
    {p : ℕ} (P : Sylow p G) :
    (P : Subgroup G) ⊓ coprimeSubgroup p = ⊥ := by
  refine eq_bot_iff.mpr fun x ⟨hxP, hxC⟩ ↦ ?_
  obtain ⟨k, hk⟩ := P.isPGroup ⟨x, hxP⟩
  have hxp : x ^ (p ^ k) = 1 :=
    by simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hk
  have hdvd : orderOf x ∣ p ^ k := orderOf_dvd_of_pow_eq_one hxp
  have hcop : Nat.Coprime (p ^ k) (orderOf x) := hxC.pow_left k
  have h1 : orderOf x = 1 :=
    Nat.dvd_one.mp (hcop.symm.dvd_of_dvd_mul_left (hdvd.trans (dvd_mul_right _ _)))
  exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp h1)

private lemma alphaP_eq_sylow_alphaP_of_comm {G : Type*} [Group G] [Finite G]
    [IsMulCommutative G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    alphaP G p = alphaP P p := by
  have : Unique (Sylow p G) := Sylow.unique_of_normal P (normal_of_comm _)
  let e : {A : Subgroup G // Nat.card A = p} ≃ {B : Subgroup P // Nat.card B = p} :=
    { toFun := fun ⟨A, hA⟩ ↦
        have hAP : A ≤ P := by
          have hAp : IsPGroup p A := by
            rw [IsPGroup.iff_card, hA]
            exact ⟨1, (pow_one p).symm⟩
          obtain ⟨Q, hAQ⟩ := hAp.exists_le_sylow
          rwa [Subsingleton.elim Q P] at hAQ
        ⟨A.subgroupOf (P : Subgroup G),
          (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAP).toEquiv).trans hA⟩
      invFun := fun ⟨B, hB⟩ ↦ ⟨B.map (P : Subgroup G).subtype,
        (Nat.card_congr (Subgroup.equivMapOfInjective B _
          (P : Subgroup G).subtype_injective).symm.toEquiv).trans hB⟩
      left_inv := fun ⟨A, hA⟩ ↦ by
        ext x
        have hAP : A ≤ P := by
          have hAp : IsPGroup p A := by
            rw [IsPGroup.iff_card, hA]
            exact ⟨1, (pow_one p).symm⟩
          obtain ⟨Q, hAQ⟩ := hAp.exists_le_sylow
          rwa [Subsingleton.elim Q P] at hAQ
        simp only [Subgroup.mem_map, Subgroup.coe_subtype, Subgroup.mem_subgroupOf,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hxA⟩ ↦ hxA, fun hxA ↦ ⟨hAP hxA, hxA⟩⟩
      right_inv := fun ⟨B, _⟩ ↦ by
        ext ⟨x, hxP⟩
        simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype, Subtype.exists]
        exact ⟨fun ⟨_, _, hyB, hyx⟩ ↦ by subst hyx; exact hyB, fun hxB ↦ ⟨x, hxP, hxB, rfl⟩⟩ }
  rw [alphaP_def, alphaP_def, Nat.card_congr e]

/-- **Claim 6 (squarefree order)**: if $\Gamma(G)$ is regular, then $|G|$ is squarefree. -/
theorem squarefree_natCard_of_isRegularSubgroupGraph {G : Type*} [Group G] [Finite G]
    (hreg : IsRegularSubgroupGraph G) : Squarefree (Nat.card G) := by
  have hcomm : IsMulCommutative G := isMulCommutative_of_isRegularSubgroupGraph hreg
  by_contra hnsq
  rw [Nat.squarefree_iff_prime_squarefree] at hnsq
  push Not at hnsq
  rcases hnsq with ⟨p, hp, hp_sq_dvd⟩
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  have hP_elem : Group.IsElementaryAbelianPGroup p P :=
    sylow_isElementaryAbelian_of_isRegularSubgroupGraph hreg P
  obtain ⟨d, hd⟩ := P.isPGroup.exists_card_eq
  have hd2 : 2 ≤ d := by
    have hmul : p * p ∣ p ^ d * P.index := by
      rw [← hd, P.card_mul_index]
      exact hp_sq_dvd
    have hcop : Nat.Coprime (p * p) P.index :=
      (hp.coprime_iff_not_dvd.mpr P.not_dvd_index).mul_left
        (hp.coprime_iff_not_dvd.mpr P.not_dvd_index)
    have hpow2 : p ^ 2 ∣ p ^ d := by
      simpa only [sq] using hcop.dvd_of_dvd_mul_right hmul
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpow2
  have hP_nt : Nontrivial P := by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p (hd ▸ dvd_pow_self p (by omega))
    exact ⟨⟨x, 1, fun h ↦ hp.ne_one (by rw [← hx, h, orderOf_one])⟩⟩
  have hwgt : WellFoundedGT (Subgroup P) := Finite.to_wellFoundedGT
  obtain ⟨K, _, hK_cov⟩ := exists_le_covBy_of_lt (α := Subgroup P) bot_lt_top
  have hK : IsCoatom K := covBy_top_iff.mp hK_cov
  have hK_idx : K.index = p := P.isPGroup.isCoatom_iff_index_eq_prime.mp hK
  have hK_card : Nat.card K = p ^ (d - 1) := by
    have hmul := K.card_mul_index
    rw [hK_idx, hd] at hmul
    have heq_pow : p ^ d = p ^ (d - 1) * p := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    rw [heq_pow] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.pos hmul
  have hpG : p ∣ Nat.card G := (dvd_mul_left p p).trans hp_sq_dvd
  let X : Subgroup G := K.map (P : Subgroup G).subtype ⊔ coprimeSubgroup p
  have hX_norm : X.Normal := normal_of_comm X
  have hX_sub : X.subgroupOf (P : Subgroup G) = K := by
    ext ⟨x, hxP⟩
    rw [Subgroup.mem_subgroupOf]
    refine ⟨fun hxX ↦ ?_, fun hxK ↦ Subgroup.mem_sup_left ⟨⟨x, hxP⟩, hxK, rfl⟩⟩
    obtain ⟨y, hy, z, hz, hyzx⟩ :=
      (@Subgroup.mem_sup_of_normal_right _ _ _ _ (normal_of_comm _)).mp hxX
    have hzP : z ∈ (P : Subgroup G) := by
      have hyP : y ∈ (P : Subgroup G) := Subgroup.map_subtype_le K hy
      rw [eq_inv_mul_of_mul_eq hyzx]
      exact P.mul_mem (P.inv_mem hyP) hxP
    have hz1 : z = 1 := Subgroup.mem_bot.mp
      (sylow_inf_coprimeSubgroup_eq_bot P ▸ ⟨hzP, hz⟩)
    subst hz1
    rw [mul_one] at hyzx
    subst hyzx
    obtain ⟨⟨w, hw⟩, hwK, rfl⟩ := hy
    exact hwK
  have hX_sup : X ⊔ (P : Subgroup G) = ⊤ := by
    have hle : (P : Subgroup G) ⊔ coprimeSubgroup p ≤ X ⊔ (P : Subgroup G) :=
      sup_le le_sup_right (le_sup_of_le_left le_sup_right)
    exact top_unique ((sylow_sup_coprimeSubgroup_eq_top hpG P).symm.le.trans hle)
  have hX_idx : X.index = p := by
    rw [← Subgroup.relIndex_top_right, ← hX_sup, Subgroup.relIndex_sup_left]
    change (X.subgroupOf (P : Subgroup G)).index = p
    rw [hX_sub, hK_idx]
  have hX_coatom : IsCoatom X := Subgroup.isCoatom_of_index_prime (hX_idx ▸ hp)
  have hdelta2 : delta₂ G X = 1 := by
    rw [delta₂_def]
    have huniq : ∀ L : {L : Subgroup G // X ⋖ L}, L = ⟨⊤, covBy_top_iff.mpr hX_coatom⟩ :=
      fun ⟨L, hL⟩ ↦ Subtype.ext (hX_coatom.le_iff.mp hL.le |>.resolve_right hL.ne.symm)
    have : Unique {L : Subgroup G // X ⋖ L} :=
      ⟨⟨⟨⊤, covBy_top_iff.mpr hX_coatom⟩⟩, huniq⟩
    exact Nat.card_unique
  have hX_sylow : ∀ (r : ℕ) [Fact r.Prime] (R : Sylow r X),
      Group.IsElementaryAbelianPGroup r R := by
    intro r _ R
    have hR_map : IsPGroup r ((R : Subgroup X).map X.subtype) := R.isPGroup.map X.subtype
    obtain ⟨S, hRS⟩ := hR_map.exists_le_sylow
    have hS_elem : Group.IsElementaryAbelianPGroup r S :=
      sylow_isElementaryAbelian_of_isRegularSubgroupGraph hreg S
    let R_G : Subgroup S := ((R : Subgroup X).map X.subtype).subgroupOf (S : Subgroup G)
    let e_top : (⊤ : Subgroup S) ≃* S :=
      { toFun := fun x ↦ x.1
        invFun := fun x ↦ ⟨x, Subgroup.mem_top x⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    have htop_elem : Group.IsElementaryAbelianPGroup r (⊤ : Subgroup S) :=
      (Group.isElementaryAbelianPGroup_congr e_top).mpr hS_elem
    have hR_elem : Group.IsElementaryAbelianPGroup r R_G :=
      isElementaryAbelianPGroup_subgroup le_top htop_elem
    have hR_iso : R ≃* R_G :=
      (Subgroup.equivMapOfInjective (R : Subgroup X) X.subtype X.subtype_injective).trans
        (Subgroup.subgroupOfEquivOfLe hRS).symm
    exact (Group.isElementaryAbelianPGroup_congr hR_iso).mpr hR_elem
  have hdelta1 : delta₁ G X = alpha X := by
    have h1 : delta₁ G X = Nat.card {M : Subgroup X | IsCoatom M} := delta₁_eq_natCard_isCoatom X
    have h2 : Nat.card {M : Subgroup X | IsCoatom M} = delta₁ X ⊤ := by
      rw [delta₁_def]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ covBy_top_iff).symm
    rw [h1, h2]
    exact delta₁_top_eq_alpha_of_isMulCommutative_of_sylow_isElemAbelian hX_sylow
  have halpha_eq : alpha X + 1 = alpha G := by
    have hregX : delta G X = alpha G := isRegularSubgroupGraph_iff_forall_delta_eq_alpha.mp hreg X
    rwa [delta_eq_delta₁_add_delta₂, hdelta1, hdelta2] at hregX
  have hnot_le_card : ∀ {A : Subgroup G}, IsAtom A → ¬ A ≤ X → Nat.card A = p := by
    intro A hA hnot
    have hq : (Nat.card A).Prime := isAtom_iff_prime_natCard.mp hA
    by_contra hqp
    have hcop : Nat.Coprime (Nat.card A) p :=
      hq.coprime_iff_not_dvd.mpr fun hdvd ↦
        hqp ((hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hq.ne_one)
    apply hnot
    intro a ha
    have ha_ord : a ^ Nat.card A = 1 := by
      have hpow : (⟨a, ha⟩ : A) ^ Nat.card A = 1 := pow_card_eq_one'
      simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hpow
    have hq_A : (QuotientGroup.mk' X a) ^ Nat.card A = 1 := by rw [← map_pow, ha_ord, map_one]
    have hq_p : (QuotientGroup.mk' X a) ^ p = 1 := by
      have hcard : Nat.card (G ⧸ X) = p := X.index_eq_card.symm.trans hX_idx
      exact hcard ▸ pow_card_eq_one'
    have hord1 : orderOf (QuotientGroup.mk' X a) = 1 :=
      Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one hq_A)
        (orderOf_dvd_of_pow_eq_one hq_p)
    exact (QuotientGroup.eq_one_iff a).mp (orderOf_eq_one_iff.mp hord1)
  have hcomp_card : Nat.card {A : Subgroup G // Nat.card A = p ∧ ¬ A ≤ X} = 1 := by
    classical
    let e₁ : {A : Subgroup G // IsAtom A} ≃
        {B : Subgroup X // IsAtom B} ⊕ {A : Subgroup G // IsAtom A ∧ ¬ A ≤ X} :=
      { toFun := fun ⟨A, hA⟩ ↦
          if hle : A ≤ X then Sum.inl ⟨A.subgroupOf X, by
            rw [isAtom_iff_prime_natCard,
              Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]
            exact isAtom_iff_prime_natCard.mp hA⟩
          else Sum.inr ⟨A, hA, hle⟩
        invFun := Sum.elim
          (fun ⟨B, hB⟩ ↦ ⟨B.map X.subtype, by
            rw [isAtom_iff_prime_natCard,
              Nat.card_congr (Subgroup.equivMapOfInjective B X.subtype
                X.subtype_injective).symm.toEquiv]
            exact isAtom_iff_prime_natCard.mp hB⟩)
          (fun ⟨A, hA, _⟩ ↦ ⟨A, hA⟩)
        left_inv := fun ⟨A, hA⟩ ↦ by
          dsimp only
          split_ifs with hle
          · exact Subtype.ext (Subgroup.map_subgroupOf_eq_of_le hle)
          · rfl
        right_inv := by
          rintro (⟨B, hB⟩ | ⟨A, hA, hnot⟩)
          · have hle : B.map X.subtype ≤ X := Subgroup.map_subtype_le B
            simp only [Sum.elim_inl, hle, ↓reduceDIte]
            congr 1
            ext ⟨x, hxX⟩
            simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype,
              Subtype.exists]
            exact ⟨fun ⟨_, _, hyB, hyx⟩ ↦ by subst hyx; exact hyB,
              fun hxB ↦ ⟨x, hxX, hxB, rfl⟩⟩
          · simp only [Sum.elim_inr, hnot, ↓reduceDIte] }
    have hsplit : alpha G = alpha X + Nat.card {A : Subgroup G // IsAtom A ∧ ¬ A ≤ X} := by
      rw [alpha_def, alpha_def, Nat.card_congr e₁, Nat.card_sum]
    have h1 : Nat.card {A : Subgroup G // IsAtom A ∧ ¬ A ≤ X} = 1 := by omega
    let e₂ : {A : Subgroup G // IsAtom A ∧ ¬ A ≤ X} ≃
        {A : Subgroup G // Nat.card A = p ∧ ¬ A ≤ X} :=
      Equiv.subtypeEquivRight fun A ↦
        ⟨fun ⟨hA, hnot⟩ ↦ ⟨hnot_le_card hA hnot, hnot⟩,
          fun ⟨hAp, hnot⟩ ↦ ⟨isAtom_iff_prime_natCard.mpr (hAp ▸ hp), hnot⟩⟩
    rw [← Nat.card_congr e₂, h1]
  have halphaP_eq : alphaP X p + 1 = alphaP G p := by
    classical
    let e : {A : Subgroup G // Nat.card A = p} ≃
        {B : Subgroup X // Nat.card B = p} ⊕ {A : Subgroup G // Nat.card A = p ∧ ¬ A ≤ X} :=
      { toFun := fun ⟨A, hAp⟩ ↦
          if hle : A ≤ X then Sum.inl ⟨A.subgroupOf X,
            (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv).trans hAp⟩
          else Sum.inr ⟨A, hAp, hle⟩
        invFun := Sum.elim
          (fun ⟨B, hBp⟩ ↦ ⟨B.map X.subtype,
            (Nat.card_congr (Subgroup.equivMapOfInjective B X.subtype
              X.subtype_injective).symm.toEquiv).trans hBp⟩)
          (fun ⟨A, hAp, _⟩ ↦ ⟨A, hAp⟩)
        left_inv := fun ⟨A, hAp⟩ ↦ by
          dsimp only
          split_ifs with hle
          · exact Subtype.ext (Subgroup.map_subgroupOf_eq_of_le hle)
          · rfl
        right_inv := by
          rintro (⟨B, hBp⟩ | ⟨A, hAp, hnot⟩)
          · have hle : B.map X.subtype ≤ X := Subgroup.map_subtype_le B
            simp only [Sum.elim_inl, hle, ↓reduceDIte]
            congr 1
            ext ⟨x, hxX⟩
            simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype,
              Subtype.exists]
            exact ⟨fun ⟨_, _, hyB, hyx⟩ ↦ by subst hyx; exact hyB,
              fun hxB ↦ ⟨x, hxX, hxB, rfl⟩⟩
          · simp only [Sum.elim_inr, hnot, ↓reduceDIte] }
    rw [alphaP_def, alphaP_def, Nat.card_congr e, Nat.card_sum, hcomp_card]
  let KX : Subgroup X := (K.map (P : Subgroup G).subtype).subgroupOf X
  have hKX_le : K.map (P : Subgroup G).subtype ≤ X := le_sup_left
  have hKX_iso : K ≃* KX :=
    (Subgroup.equivMapOfInjective K (P : Subgroup G).subtype
      (P : Subgroup G).subtype_injective).trans (Subgroup.subgroupOfEquivOfLe hKX_le).symm
  have hKX_isP : IsPGroup p KX := IsPGroup.of_equiv (P.isPGroup.to_subgroup K) hKX_iso
  have hKX_card : Nat.card KX = p ^ (d - 1) := by
    rw [← Nat.card_congr hKX_iso.toEquiv, hK_card]
  have hKX_not_dvd : ¬ p ∣ KX.index := by
    have hX_card_mul : Nat.card X * p = p ^ d * P.index := by
      calc Nat.card X * p = Nat.card X * X.index := by rw [hX_idx]
        _ = Nat.card G := X.card_mul_index
        _ = Nat.card P * P.index := P.card_mul_index.symm
        _ = p ^ d * P.index := by rw [hd]
    have hX_card : Nat.card X = p ^ (d - 1) * P.index := by
      have hpow : p ^ d * P.index = (p ^ (d - 1) * P.index) * p := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
        ring
      rw [hpow] at hX_card_mul
      exact Nat.eq_of_mul_eq_mul_right hp.pos hX_card_mul
    have hKX_mul := KX.card_mul_index
    rw [hKX_card, hX_card] at hKX_mul
    have hidx_eq : KX.index = P.index :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (d - 1)) hKX_mul
    rw [hidx_eq]
    exact P.not_dvd_index
  let PX : Sylow p X := hKX_isP.toSylow hKX_not_dvd
  have hPX_elem : Group.IsElementaryAbelianPGroup p PX := hX_sylow p PX
  have hPX_card : Nat.card PX = p ^ (d - 1) := by
    have hcoe : (PX : Subgroup X) = KX := IsPGroup.toSylow_coe hKX_isP hKX_not_dvd
    rw [hcoe, hKX_card]
  have hG_cnt := mul_alphaP_add_one_eq_natCard_of_isElementaryAbelian hp hP_elem
  have hX_cnt := mul_alphaP_add_one_eq_natCard_of_isElementaryAbelian hp hPX_elem
  rw [hd, ← alphaP_eq_sylow_alphaP_of_comm P] at hG_cnt
  rw [hPX_card, ← alphaP_eq_sylow_alphaP_of_comm PX] at hX_cnt
  have hpow_eq : p ^ d = p ^ (d - 1) + (p - 1) := by
    calc p ^ d = (p - 1) * alphaP G p + 1 := hG_cnt.symm
      _ = (p - 1) * (alphaP X p + 1) + 1 := by rw [halphaP_eq]
      _ = ((p - 1) * alphaP X p + 1) + (p - 1) := by ring
      _ = p ^ (d - 1) + (p - 1) := by rw [hX_cnt]
  have hlt : p ^ (d - 1) + (p - 1) < p ^ d := by
    have hp2 : 2 ≤ p := hp.two_le
    have hpow_ge : p ≤ p ^ (d - 1) := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (d - 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have hd_succ : p ^ d = p * p ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have hmul_ge : 2 * (p - 1) ≤ p ^ (d - 1) * (p - 1) :=
      Nat.mul_le_mul_right (p - 1) (hp2.trans hpow_ge)
    have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hexpand : p ^ (d - 1) + p ^ (d - 1) * (p - 1) = p * p ^ (d - 1) := by
      calc p ^ (d - 1) + p ^ (d - 1) * (p - 1)
          = p ^ (d - 1) * 1 + p ^ (d - 1) * (p - 1) := by rw [mul_one]
        _ = p ^ (d - 1) * (1 + (p - 1)) := by rw [← mul_add]
        _ = p ^ (d - 1) * p := by rw [Nat.add_sub_of_le hp.pos]
        _ = p * p ^ (d - 1) := mul_comm _ _
    omega
  omega

/-- **Claim 6 (cyclicity)**: if $\Gamma(G)$ is regular, then $G$ is cyclic. -/
theorem isCyclic_of_isRegularSubgroupGraph {G : Type*} [Group G] [Finite G]
    (hreg : IsRegularSubgroupGraph G) : IsCyclic G := by
  have hcomm : IsMulCommutative G := isMulCommutative_of_isRegularSubgroupGraph hreg
  have hsq : Squarefree (Nat.card G) := squarefree_natCard_of_isRegularSubgroupGraph hreg
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := mul_comm' }
  have : IsZGroup G := IsZGroup.of_squarefree hsq
  exact inferInstance

end ClaimSix

/-! ### 3. Main Theorem -/

section MainTheorem

/-- **Main Theorem** (`arXiv:2504.11480`, `main.tex:139-141`): the subgroup graph $\Gamma(G)$ of a
finite group $G$ is regular if and only if $G$ is cyclic and $|G|$ is squarefree. -/
theorem isRegularSubgroupGraph_iff_isCyclic_and_squarefree {G : Type*} [Group G] [Finite G] :
    IsRegularSubgroupGraph G ↔ IsCyclic G ∧ Squarefree (Nat.card G) :=
  ⟨fun hreg ↦
      ⟨isCyclic_of_isRegularSubgroupGraph hreg,
        squarefree_natCard_of_isRegularSubgroupGraph hreg⟩,
    fun ⟨hcyc, hsq⟩ ↦ isRegularSubgroupGraph_of_isCyclic_of_squarefree hcyc hsq⟩

/-- **Main Theorem** (graph-regularity formulation via `SimpleGraph.IsRegular`): for a finite
group $G$, `SimpleGraph.hasse (Subgroup G)` is regular iff $G$ is cyclic and $|G|$ is
squarefree. -/
theorem subgroupGraph_isRegular_iff_isCyclic_and_squarefree {G : Type*} [Group G] [Finite G]
    [(SimpleGraph.hasse (Subgroup G)).LocallyFinite] :
    (SimpleGraph.hasse (Subgroup G)).IsRegular ↔ IsCyclic G ∧ Squarefree (Nat.card G) :=
  (isRegularSubgroupGraph_iff_isRegular).symm.trans
    isRegularSubgroupGraph_iff_isCyclic_and_squarefree

/-- **Main Theorem** (degree formulation via `SimpleGraph.IsRegularOfDegree`): for a finite
group $G$, `SimpleGraph.hasse (Subgroup G)` is $d$-regular for some $d$ iff $G$ is cyclic and
$|G|$ is squarefree. -/
theorem exists_isRegularOfDegree_subgroupGraph_iff {G : Type*} [Group G] [Finite G]
    [(SimpleGraph.hasse (Subgroup G)).LocallyFinite] :
    (∃ d : ℕ, (SimpleGraph.hasse (Subgroup G)).IsRegularOfDegree d) ↔
      IsCyclic G ∧ Squarefree (Nat.card G) :=
  (isRegularSubgroupGraph_iff_exists_isRegularOfDegree).symm.trans
    isRegularSubgroupGraph_iff_isCyclic_and_squarefree

end MainTheorem

end Papers.arxiv_2504_11480
