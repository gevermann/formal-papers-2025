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
public import Papers.arxiv_2506_21163.HalfOrderThreeProps

import PaperLib.GroupTheory.ElementOrderSum.Basic
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_21163.KeyStep
import Papers.arxiv_2506_21163.TwoGroupUniqueInv

/-!
# $\{2, 3\}$-Groups with $|C(G)| = |G| / 2$, $\mathcal{O}_2(G) = 3$, and $n_{12}(G) = 2$

This module formalizes Lemma 3.6 from Section 3.2 of Chhajer, Hatui, and Sharma
(*Finite groups with nearly half as many cyclic subgroups as elements*, `arXiv:2506.21163v2`),
proved under standard Lean axioms:

* `lemma7_of_cyclicSubgroupCount` and `lemma7`: if a finite group $G$ satisfies `PropertyP2 G` and
  has two distinct cyclic subgroups of order $12$ (equivalently $n_{12}(G) = 2$), then $G$ is a
  $\{2, 3\}$-group and is isomorphic to one of the five groups
  $\mathbb{Z}_{12} \times \mathbb{Z}_2$,
  $\mathbb{Z}_4 \times (\mathbb{Z}_3 \rtimes \mathbb{Z}_4)$,
  `SmallGroup48_12` ($(\mathbb{Z}_3 \rtimes \mathbb{Z}_4) \rtimes \mathbb{Z}_4$),
  `SmallGroup48_13` ($\mathbb{Z}_{12} \rtimes \mathbb{Z}_4$), or
  $\mathbb{Z}_2 \times (\mathbb{Z}_3 \rtimes Q_8)$.
* `propertyP2_smallGroup48_12`: verification that `SmallGroup48_12` satisfies `PropertyP2`.

## Main declarations

* `Papers.arxiv_2506_21163.propertyP2_smallGroup48_12`
* `Papers.arxiv_2506_21163.lemma7_of_cyclicSubgroupCount`
* `Papers.arxiv_2506_21163.lemma7`

## Source correspondence

Citing `Classification.tex` (`arXiv:2506.21163v2`):
* `\label{lemma7}` (Section 3.2, lines 505–512): `lemma7_of_cyclicSubgroupCount`, `lemma7`,
  `propertyP2_smallGroup48_12` (matching Theorem 1.2(2), line 203).
-/

public section

namespace Papers.arxiv_2506_21163

/-! ### 1. Verification of `SmallGroup48_12` under `PropertyP2` -/

section Verification48_12

/-- `SmallGroup48_12` satisfies `PropertyP2`. -/
theorem propertyP2_smallGroup48_12 : PropertyP2 SmallGroup48_12 := by
  have : Finite SmallGroup48_12 :=
    Nat.finite_of_card_ne_zero (by rw [natCard_smallGroup48_12]; decide)
  exact (half_card_numInvolutions_three_iff_propertyP2 SmallGroup48_12).mp
    ⟨by rw [numCyclicSubgroups_smallGroup48_12, natCard_smallGroup48_12],
     numInvolutions_smallGroup48_12⟩

end Verification48_12

/-! ### 2. $\{2, 3\}$-Structure, Unique Order-$3$ Subgroup, and Group Order $2^a \cdot 3$ -/

section TwoThreeStructure

private lemma exists_pow_lt_of_mem_zpowers {G : Type*} [Group G] {x y : G} {d : ℕ}
    (hd : 0 < d) (hx : orderOf x = d) (hy : y ∈ Subgroup.zpowers x) :
    ∃ r : ℕ, r < d ∧ y = x ^ r := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  rw [← zpow_mod_orderOf x k, hx]
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k (b := (d : ℤ)) (by omega))
  refine ⟨r, ?_, by rw [hr, zpow_natCast]⟩
  have := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < (d : ℤ)); omega

private lemma mul_sq_eq {H : Type*} [Group H] (x y : H) :
    (x * y) ^ 2 = x * (y * x * y⁻¹) * y ^ 2 := by simp [sq, mul_assoc]

private lemma conj_sq {H : Type*} [Group H] (g x : H) :
    (g * x * g⁻¹) ^ 2 = g * x ^ 2 * g⁻¹ := by simp [sq, mul_assoc]

private lemma orderOf_eq_four_of_pow {H : Type*} [Group H] {x : H}
    (h4 : x ^ 4 = 1) (h2 : x ^ 2 ≠ 1) : orderOf x = 4 := by
  have hdvd := orderOf_dvd_of_pow_eq_one h4
  have := Nat.pos_of_dvd_of_pos hdvd (by decide); have := Nat.le_of_dvd (by decide) hdvd
  interval_cases ho : orderOf x <;>
    first | rfl | exact absurd hdvd (by decide) |
      exact absurd (by rw [orderOf_eq_one_iff.mp ho, one_pow]) h2 |
      exact absurd (by rw [← ho, pow_orderOf_eq_one]) h2

private lemma cyclicSubgroupCount_pos_of_orderOf {G : Type*} [Group G] [Finite G] (x : G) :
    0 < Group.cyclicSubgroupCount G (orderOf x) := by
  have : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  have : Finite {H : Subgroup G // IsCyclic H ∧ Nat.card H = orderOf x} := Subtype.finite
  have : Nonempty {H : Subgroup G // IsCyclic H ∧ Nat.card H = orderOf x} :=
    ⟨⟨Subgroup.zpowers x, inferInstance, Nat.card_zpowers x⟩⟩
  rw [Group.cyclicSubgroupCount_def]; exact Nat.card_pos

private lemma orderOf_mem_twelve_of_propertyP2 {G : Type*} [Group G] [Finite G]
    (hP2 : PropertyP2 G) (hc12 : Group.cyclicSubgroupCount G 12 = 2) (x : G) :
    orderOf x ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) := by
  have h4 := hP2.2.1
  have hmem := orderOf_mem_of_propertyP2 hP2 x
  have hc_pos := cyclicSubgroupCount_pos_of_orderOf x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
  rcases hmem with h | h | h | h | h | h | h | h | h <;>
    first | (simp [h]; done) | (rw [h] at hc_pos; omega)

private lemma prime_two_or_three_of_propertyP2 {G : Type*} [Group G] [Finite G]
    (hP2 : PropertyP2 G) (hc12 : Group.cyclicSubgroupCount G 12 = 2) :
    ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3 := by
  intro p hp hdvd; have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hmem := orderOf_mem_twelve_of_propertyP2 hP2 hc12 g
  rw [hg] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp (by decide)

private lemma normalizer_index_le_cyclicSubgroupCount {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [hK : IsCyclic K] {d : ℕ} (hKd : Nat.card K = d) :
    (Subgroup.normalizer (K : Set G)).index ≤ Group.cyclicSubgroupCount G d := by
  classical
  have : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  have : Finite {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} := Subtype.finite
  let φ : G → {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} := fun g ↦
    ⟨K.map (MulAut.conj g).toMonoidHom,
      isCyclic_of_surjective (hH := hK) _
        (Subgroup.equivMapOfInjective K _ (MulAut.conj g).injective).surjective,
      (Subgroup.card_map_of_injective (MulAut.conj g).injective).trans hKd⟩
  have hmem_φ : ∀ g y : G, g * y * g⁻¹ ∈ (φ g).1 ↔ y ∈ K := fun g y ↦
    ⟨fun ⟨z, hz, hz_eq⟩ ↦ (MulAut.conj g).injective hz_eq ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
  have hiff : ∀ g₁ g₂ : G, φ g₁ = φ g₂ ↔ g₁⁻¹ * g₂ ∈ Subgroup.normalizer (K : Set G) := by
    intro g₁ g₂; rw [Subtype.ext_iff, SetLike.ext_iff, Subgroup.mem_normalizer_iff]
    refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
    · have h1 := hmem_φ g₁ ((g₁⁻¹ * g₂) * y * (g₁⁻¹ * g₂)⁻¹)
      have h2 : g₁ * ((g₁⁻¹ * g₂) * y * (g₁⁻¹ * g₂)⁻¹) * g₁⁻¹ = g₂ * y * g₂⁻¹ := by group
      rwa [h2, h (g₂ * y * g₂⁻¹), hmem_φ g₂ y] at h1
    · obtain ⟨y, rfl⟩ := (MulAut.conj g₂).surjective x
      change g₂ * y * g₂⁻¹ ∈ (φ g₁).1 ↔ g₂ * y * g₂⁻¹ ∈ (φ g₂).1
      have h2 : g₂ * y * g₂⁻¹ = g₁ * ((g₁⁻¹ * g₂) * y * (g₁⁻¹ * g₂)⁻¹) * g₁⁻¹ := by group
      rw [hmem_φ g₂ y]; nth_rewrite 1 [h2]; rw [hmem_φ g₁, (h y).symm]
  let ψ : (G ⧸ Subgroup.normalizer (K : Set G)) →
      {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} :=
    Quotient.lift φ fun g₁ g₂ hq ↦ (hiff g₁ g₂).mpr (QuotientGroup.leftRel_apply.mp hq)
  rw [Subgroup.index_eq_card, Group.cyclicSubgroupCount_def]
  refine Nat.card_le_card_of_injective ψ fun q₁ q₂ hq ↦ ?_
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  exact QuotientGroup.eq.mpr ((hiff g₁ g₂).mp hq)

private lemma mem_zpowers_four_of_mem_zpowers_twelve {G : Type*} [Group G] {g x : G}
    (hg12 : orderOf g = 12) (hx_mem : x ∈ Subgroup.zpowers g) (hx3 : x ^ 3 = 1) :
    x ∈ Subgroup.zpowers (g ^ 4) := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx_mem
  have hdvd : (12 : ℤ) ∣ 3 * k := by
    simpa [hg12] using (orderOf_dvd_iff_zpow_eq_one (x := g) (i := 3 * k)).mpr
      (by rw [mul_comm 3 k, zpow_mul, zpow_ofNat, hx3])
  obtain ⟨m, hm⟩ := hdvd
  rw [show k = 4 * m by omega, zpow_mul, zpow_ofNat]
  exact Subgroup.zpow_mem_zpowers (g ^ 4) m

private lemma zpowers_eq_of_mem_of_card {G : Type*} [Group G] [Finite G] {H : Subgroup G} {x : G}
    (hx : x ∈ H) (hcard : Nat.card H = orderOf x) : Subgroup.zpowers x = H :=
  Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx) (by rw [Nat.card_zpowers, hcard])

private noncomputable def cyclicSubgroupMulEquivZMod {G : Type*} [Group G] (A : Subgroup G)
    [IsCyclic A] {n : ℕ} (hA : Nat.card A = n) : A ≃* Multiplicative (ZMod n) :=
  (zmodCyclicMulEquiv ‹IsCyclic A›).symm.trans
    (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hA).toAddEquiv)

private lemma unique_order_three_of_propertyP2 {G : Type*} [Group G] [Finite G]
    (hc12 : Group.cyclicSubgroupCount G 12 = 2) :
    ∃ c : G, orderOf c = 3 ∧ (Subgroup.zpowers c).Normal ∧
      Group.cyclicSubgroupCount G 3 = 1 ∧
      ∀ y : G, orderOf y = 3 → y ∈ Subgroup.zpowers c := by
  obtain ⟨K₁, hK₁cyc, hK₁12⟩ :=
    exists_cyclicSubgroup_of_cyclicSubgroupCount_pos (by rw [hc12]; decide)
  obtain ⟨a₀, ha₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K₁)
  let a : G := a₀.1
  have ha12 : orderOf a = 12 := (Subgroup.orderOf_coe a₀).trans (ha₀.trans hK₁12)
  have hK₁_eq : Subgroup.zpowers a = K₁ := zpowers_eq_of_mem_of_card a₀.2 (hK₁12.trans ha12.symm)
  let c : G := a ^ 4
  have hc3 : orderOf c = 3 := by rw [orderOf_pow, ha12]; decide
  let M : Subgroup G := Subgroup.normalizer (K₁ : Set G)
  have hM_idx : M.index ≤ 2 :=
    (normalizer_index_le_cyclicSubgroupCount K₁ hK₁12).trans hc12.le
  have hall3 : ∀ y : G, orderOf y = 3 → y ∈ Subgroup.zpowers c := fun y hy3 ↦ by
    have hyM : y ∈ M := by
      have hpos := Subgroup.index_pos (H := M)
      rcases (by omega : M.index = 1 ∨ M.index = 2) with h1 | h2
      · rw [Subgroup.index_eq_one.mp h1]; exact Subgroup.mem_top y
      · have : M.Normal := Subgroup.normal_of_index_eq_two h2
        have hq2 : (QuotientGroup.mk (s := M) y) ^ 2 = 1 :=
          (Subgroup.index_eq_card M ▸ h2) ▸ pow_card_eq_one'
        have hq3 : (QuotientGroup.mk (s := M) y) ^ 3 = 1 := by
          rw [← QuotientGroup.mk_pow, ← hy3, pow_orderOf_eq_one, QuotientGroup.mk_one]
        refine (QuotientGroup.eq_one_iff y).mp ?_
        calc QuotientGroup.mk (s := M) y
            = (QuotientGroup.mk (s := M) y) ^ 3 * ((QuotientGroup.mk (s := M) y) ^ 2)⁻¹ := by group
          _ = 1 := by rw [hq3, hq2, inv_one, mul_one]
    obtain ⟨r, hr_lt, hy_conj⟩ := exists_pow_lt_of_mem_zpowers (by decide) ha12
      (hK₁_eq.symm ▸ (Subgroup.mem_normalizer_iff.mp hyM a).mp a₀.2)
    have hr_cube : (r * (r * r)) % 12 = 1 := by
      have hy_pow : ∀ k : ℕ, y * a ^ k * y⁻¹ = a ^ (r * k) := fun k ↦ by
        rw [pow_mul, ← hy_conj]; exact map_pow (MulAut.conj y) a k
      have hpow : a ^ (r * (r * r)) = a ^ 1 := by
        calc a ^ (r * (r * r)) = y * (y * (y * a * y⁻¹) * y⁻¹) * y⁻¹ := by
              rw [hy_conj, hy_pow r, hy_pow (r * r)]
          _ = y ^ 3 * a * (y ^ 3)⁻¹ := by simp [pow_succ, mul_assoc]
          _ = a ^ 1 := by rw [← hy3, pow_orderOf_eq_one, one_mul, inv_one, mul_one, pow_one]
      rw [← pow_mod_orderOf a (r * (r * r)), ha12] at hpow
      have hinj := pow_injOn_Iio_orderOf (x := a); rw [ha12] at hinj
      exact hinj (Nat.mod_lt _ (by decide)) (by decide : 1 < 12) hpow
    have hr1 : r = 1 := by interval_cases r <;> first | rfl | exact absurd hr_cube (by decide)
    have hcomm : Commute a y := (mul_inv_eq_iff_eq_mul.mp (by rw [hy_conj, hr1, pow_one])).symm
    by_contra hy_notMem
    have hy_pow3 : y ^ 3 = 1 := hy3 ▸ pow_orderOf_eq_one y
    have hy_pow4 : y ^ 4 = y := by rw [pow_succ, hy_pow3, one_mul]
    have hc_pow3 : c ^ 3 = 1 := hc3 ▸ pow_orderOf_eq_one c
    have ha_pow12 : a ^ 12 = 1 := ha12 ▸ pow_orderOf_eq_one a
    have ha3_ord : orderOf (a ^ 3) = 4 := by rw [orderOf_pow, ha12]; decide
    have hx1_ord : orderOf (a ^ 3 * y) = 12 := by
      rw [(hcomm.pow_left 3).orderOf_mul_eq_mul_orderOf_of_coprime
        (by rw [ha3_ord, hy3]; decide), ha3_ord, hy3]
    have hcy_ne : c * y ≠ 1 := fun hcy ↦ hy_notMem
      ((eq_inv_of_mul_eq_one_right hcy).symm ▸ Subgroup.inv_mem _ (Subgroup.mem_zpowers c))
    have hx2_12 : (a * y) ^ 12 = 1 := by
      rw [hcomm.mul_pow, ha_pow12, show (12 : ℕ) = 3 * 4 by decide, pow_mul y, hy_pow3, one_pow,
        mul_one]
    have hx2_4 : (a * y) ^ 4 ≠ 1 := by rw [hcomm.mul_pow, hy_pow4]; exact hcy_ne
    have hx2_6 : (a * y) ^ 6 ≠ 1 := by
      rw [hcomm.mul_pow, show (6 : ℕ) = 3 * 2 by decide, pow_mul y, hy_pow3, one_pow, mul_one]
      intro ha6; have hdvd := orderOf_dvd_of_pow_eq_one ha6
      rw [ha12] at hdvd; exact absurd hdvd (by decide)
    have hx2_ord : orderOf (a * y) = 12 := by
      have hdvd := orderOf_dvd_of_pow_eq_one hx2_12
      have hd4 : ¬ orderOf (a * y) ∣ 4 := mt orderOf_dvd_iff_pow_eq_one.mp hx2_4
      have hd6 : ¬ orderOf (a * y) ∣ 6 := mt orderOf_dvd_iff_pow_eq_one.mp hx2_6
      have := Nat.pos_of_dvd_of_pos hdvd (by decide); have := Nat.le_of_dvd (by decide) hdvd
      interval_cases orderOf (a * y) <;>
        first
        | rfl
        | exact absurd hdvd (by decide)
        | exact absurd (by decide) hd4
        | exact absurd (by decide) hd6
    let L₀ : Subgroup G := Subgroup.zpowers a
    let L₁ : Subgroup G := Subgroup.zpowers (a ^ 3 * y)
    let L₂ : Subgroup G := Subgroup.zpowers (a * y)
    have hx1_4 : (a ^ 3 * y) ^ 4 = y := by
      rw [(hcomm.pow_left 3).mul_pow, ← pow_mul, show 3 * 4 = 12 by decide, ha_pow12, one_mul,
        hy_pow4]
    have hx2_4_eq : (a * y) ^ 4 = c * y := by rw [hcomm.mul_pow, hy_pow4]
    have h01 : L₀ ≠ L₁ := fun hEq ↦ hy_notMem <|
      mem_zpowers_four_of_mem_zpowers_twelve ha12
        (hEq.symm.le (hx1_4 ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 4)) hy_pow3
    have h02 : L₀ ≠ L₂ := fun hEq ↦ hy_notMem <| by
      have hmul := L₀.mul_mem (L₀.inv_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) 4))
        (hEq.symm.le (hx2_4_eq ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 4))
      rw [show (a ^ 4)⁻¹ * (c * y) = y from inv_mul_cancel_left c y] at hmul
      exact mem_zpowers_four_of_mem_zpowers_twelve ha12 hmul hy_pow3
    have h12 : L₁ ≠ L₂ := fun hEq ↦ hy_notMem <| by
      have hcy_pow3 : (c * y) ^ 3 = 1 := by
        rw [(hcomm.pow_left 4).mul_pow, hc_pow3, hy_pow3, mul_one]
      have hcy_in_y := mem_zpowers_four_of_mem_zpowers_twelve hx1_ord
        (hEq.symm.le (hx2_4_eq ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 4)) hcy_pow3
      rw [hx1_4] at hcy_in_y
      have hc_in_y : c ∈ Subgroup.zpowers y := by
        simpa [mul_assoc] using (Subgroup.zpowers y).mul_mem hcy_in_y
          ((Subgroup.zpowers y).inv_mem (Subgroup.mem_zpowers y))
      exact (zpowers_eq_of_mem_of_card hc_in_y (by rw [Nat.card_zpowers, hy3, hc3])) ▸
        Subgroup.mem_zpowers y
    have : Finite (Subgroup G) :=
      Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
    have : Finite {H : Subgroup G // IsCyclic H ∧ Nat.card H = 12} := Subtype.finite
    let f : Fin 3 → {H : Subgroup G // IsCyclic H ∧ Nat.card H = 12}
      | ⟨0, _⟩ => ⟨L₀, inferInstance, by rw [Nat.card_zpowers, ha12]⟩
      | ⟨1, _⟩ => ⟨L₁, inferInstance, by rw [Nat.card_zpowers, hx1_ord]⟩
      | ⟨_ + 2, _⟩ => ⟨L₂, inferInstance, by rw [Nat.card_zpowers, hx2_ord]⟩
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      have hval := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> dsimp only [f] at hval <;>
        first | rfl | exact absurd hval h01 | exact absurd hval h01.symm |
          exact absurd hval h02 | exact absurd hval h02.symm |
          exact absurd hval h12 | exact absurd hval h12.symm
    have h3le : 3 ≤ Group.cyclicSubgroupCount G 12 := by
      rw [Group.cyclicSubgroupCount_def]; simpa using Nat.card_le_card_of_injective f hf_inj
    omega
  have huniq : ∀ H : Subgroup G, IsCyclic H → Nat.card H = 3 → H = Subgroup.zpowers c := by
    intro H hHcyc hH3
    obtain ⟨y, hy⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
    have hy_ord : orderOf (y : G) = 3 := (Subgroup.orderOf_coe y).trans (hy.trans hH3)
    rw [← zpowers_eq_of_mem_of_card y.2 (hH3.trans hy_ord.symm)]
    exact zpowers_eq_of_mem_of_card (hall3 y.1 hy_ord) (by rw [Nat.card_zpowers, hc3, hy_ord])
  have hnorm : (Subgroup.zpowers c).Normal := normal_of_unique_cyclic (Subgroup.zpowers c)
    fun H hH hHcard ↦ huniq H hH (hHcard.trans (by rw [Nat.card_zpowers, hc3]))
  have hcnt3 : Group.cyclicSubgroupCount G 3 = 1 := by
    have : Unique {H : Subgroup G // IsCyclic H ∧ Nat.card H = 3} :=
      { default := ⟨Subgroup.zpowers c, inferInstance, by rw [Nat.card_zpowers, hc3]⟩
        uniq := fun ⟨H, hHcyc, hH3⟩ ↦ Subtype.ext (huniq H hHcyc hH3) }
    rw [Group.cyclicSubgroupCount_def]; exact Nat.card_unique
  exact ⟨c, hc3, hnorm, hcnt3, hall3⟩

private lemma natCard_eq_two_pow_mul_three {G : Type*} [Group G] [Finite G]
    (hP2 : PropertyP2 G) (hc12 : Group.cyclicSubgroupCount G 12 = 2)
    (hc3 : Group.cyclicSubgroupCount G 3 = 1) :
    ∃ a : ℕ, 2 ≤ a ∧ Nat.card G = 2 ^ a * 3 := by
  obtain ⟨K₁, _, hK₁12⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos (by rw [hc12]; decide)
  have h12_dvd : 12 ∣ Nat.card G := hK₁12 ▸ K₁.card_subgroup_dvd_card
  have h4_dvd : 4 ∣ Nat.card G := dvd_trans (by decide : 4 ∣ 12) h12_dvd
  have h3_dvd : 3 ∣ Nat.card G := dvd_trans (by decide : 3 ∣ 12) h12_dvd
  have hnot9 : ¬ 9 ∣ Nat.card G := fun h9 ↦ by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    let S : Sylow 3 G := default
    have h2le : 2 ≤ (Nat.card G).factorization 3 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by decide) Nat.card_pos.ne').mp h9
    obtain ⟨L₀, hL₀⟩ := exists_subgroup_natCard_eq_of_isPGroup S.isPGroup S.card_eq_multiplicity
      h2le
    let L : Subgroup G := L₀.map S.toSubgroup.subtype
    have hL9 : Nat.card L = 9 :=
      (Subgroup.card_map_of_injective S.toSubgroup.subtype_injective).trans hL₀
    have hexp3 : ∀ x : L, x ^ 3 = 1 := fun x ↦ by
      have hdvd9 : orderOf (x : G) ∣ 9 := by
        rw [Subgroup.orderOf_coe, ← hL9]; exact orderOf_dvd_natCard x
      have hmem := orderOf_mem_twelve_of_propertyP2 hP2 hc12 (x : G)
      rw [Subgroup.orderOf_coe] at hdvd9 hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h <;>
        first | rw [orderOf_eq_one_iff.mp h, one_pow] | exact h ▸ pow_orderOf_eq_one x |
          (rw [h] at hdvd9; exact absurd hdvd9 (by decide))
    have hcycL := numCyclicSubgroups_of_pow_three_eq_one hexp3
    rw [hL9] at hcycL
    have hpartL := Group.numCyclicSubgroups_eq_one_add_numInvolutions_add_sum L
    have hc9L : Group.cyclicSubgroupCount L 9 = 0 := by
      rw [Group.cyclicSubgroupCount_def]
      have : IsEmpty {H : Subgroup L // IsCyclic H ∧ Nat.card H = 9} := ⟨fun ⟨H, _, hH9⟩ ↦ by
        obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
        have hdvd := orderOf_dvd_of_pow_eq_one (hexp3 x.1)
        rw [Subgroup.orderOf_coe x, hx, hH9] at hdvd; exact absurd hdvd (by decide)⟩
      exact Nat.card_of_isEmpty
    rw [show (Nat.card L).divisors.filter (2 < ·) = {3, 9} by rw [hL9]; decide,
      numInvolutions_of_pow_three_eq_one hexp3, Finset.sum_pair (by decide : (3 : ℕ) ≠ 9),
      hc9L, add_zero] at hpartL
    have := cyclicSubgroupCount_subgroup_le L 3; omega
  have hpf : (Nat.card G).primeFactors = {2, 3} := by
    ext p; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hp ↦ prime_two_or_three_of_propertyP2 hP2 hc12 p
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), ?_⟩
    rintro (rfl | rfl)
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_trans (by decide) h4_dvd, Nat.card_pos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide, h3_dvd, Nat.card_pos.ne'⟩
  let a : ℕ := (Nat.card G).factorization 2
  let b : ℕ := (Nat.card G).factorization 3
  have ha2 : 2 ≤ a := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Nat.card_pos.ne').mp
    h4_dvd
  have hb_ge : 1 ≤ b := (Nat.Prime.pow_dvd_iff_le_factorization (by decide) Nat.card_pos.ne').mp
    (by simpa using h3_dvd)
  have hb_lt : b < 2 := not_le.mp fun hge ↦
    hnot9 ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) Nat.card_pos.ne').mpr hge)
  have hprod := Nat.prod_primeFactors_pow_factorization (n := Nat.card G) Nat.card_pos.ne'
  rw [hpf, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)] at hprod
  change Nat.card G = 2 ^ a * 3 ^ b at hprod
  rw [show b = 1 by omega, pow_one] at hprod
  exact ⟨a, ha2, hprod⟩

end TwoThreeStructure

/-! ### 3. Centralizer $C_G(c) \cong C_3 \times (C_4 \times C_2)$ and Order-$24$ Case -/

section CentralizerAndOrder24

private noncomputable def mulEquivProdOfCentral {H : Type*} [Group H] [Finite H]
    (Z Q : Subgroup H) (hZ : Z ≤ Subgroup.center H) (hinf : Z ⊓ Q = ⊥)
    (hcard : Nat.card Z * Nat.card Q = Nat.card H) : Z × Q ≃* H := by
  let φ : Z × Q →* H :=
    { toFun := fun p ↦ p.1.1 * p.2.1
      map_one' := mul_one 1
      map_mul' := fun p₁ p₂ ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
        have hcomm := (Subgroup.mem_center_iff.mp (hZ p₂.1.2) p₁.2.1).symm
        calc (p₁.1.1 * p₂.1.1) * (p₁.2.1 * p₂.2.1)
            = p₁.1.1 * (p₂.1.1 * p₁.2.1) * p₂.2.1 := by group
          _ = (p₁.1.1 * p₁.2.1) * (p₂.1.1 * p₂.2.1) := by rw [hcomm]; group }
  have hφ_inj : Function.Injective φ := fun ⟨z₁, q₁⟩ ⟨z₂, q₂⟩ h ↦ by
    change z₁.1 * q₁.1 = z₂.1 * q₂.1 at h
    have hcomm1 : z₂.1⁻¹ * z₁.1 = q₂.1 * q₁.1⁻¹ := by
      have hz2 : z₂.1⁻¹ ∈ Subgroup.center H := Subgroup.inv_mem _ (hZ z₂.2)
      have hc := (Subgroup.mem_center_iff.mp hz2 q₁.1).symm
      calc z₂.1⁻¹ * z₁.1 = z₂.1⁻¹ * (z₁.1 * q₁.1) * q₁.1⁻¹ := by group
        _ = z₂.1⁻¹ * (z₂.1 * q₂.1) * q₁.1⁻¹ := by rw [h]
        _ = q₂.1 * q₁.1⁻¹ := by group
    have hbot : z₂.1⁻¹ * z₁.1 ∈ Z ⊓ Q :=
      ⟨Z.mul_mem (Z.inv_mem z₂.2) z₁.2, hcomm1 ▸ Q.mul_mem q₂.2 (Q.inv_mem q₁.2)⟩
    rw [hinf, Subgroup.mem_bot] at hbot
    have hz_eq : z₁ = z₂ := Subtype.ext (eq_of_inv_mul_eq_one hbot).symm
    have hq_eq : q₁ = q₂ := by
      rw [hbot, eq_comm] at hcomm1
      exact Subtype.ext (eq_of_mul_inv_eq_one hcomm1).symm
    exact Prod.ext hz_eq hq_eq
  exact MulEquiv.ofBijective φ
    ((Nat.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by rw [Nat.card_prod, hcard]⟩)

private lemma mulEquivProdOfCentral_apply {H : Type*} [Group H] [Finite H]
    (Z Q : Subgroup H) (hZ : Z ≤ Subgroup.center H) (hinf : Z ⊓ Q = ⊥)
    (hcard : Nat.card Z * Nat.card Q = Nat.card H) (p : Z × Q) :
    mulEquivProdOfCentral Z Q hZ hinf hcard p = p.1.1 * p.2.1 := rfl

private lemma conj_order_three_eq_self_or_inv {G : Type*} [Group G] {c : G}
    (hc3 : orderOf c = 3) (hnorm : (Subgroup.zpowers c).Normal) (g : G) :
    g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c⁻¹ := by
  obtain ⟨r, hr_lt, hk⟩ := exists_pow_lt_of_mem_zpowers (by decide) hc3
    (hnorm.conj_mem c (Subgroup.mem_zpowers c) g)
  interval_cases r
  · have h1 : c = 1 := (MulAut.conj g).injective (hk.trans ((pow_zero c).trans (map_one _).symm))
    rw [h1, orderOf_one] at hc3; omega
  · exact Or.inl (hk.trans (pow_one c))
  · exact Or.inr (hk.trans (eq_inv_of_mul_eq_one_left
      (by rw [← pow_succ, show 2 + 1 = 3 from rfl, ← hc3, pow_orderOf_eq_one])))

private lemma mem_centralizer_singleton_iff {G : Type*} [Group G] {c x : G} :
    x ∈ Subgroup.centralizer ({c} : Set G) ↔ x * c * x⁻¹ = c := by
  rw [Subgroup.mem_centralizer_iff]
  exact ⟨fun h ↦ mul_inv_eq_iff_eq_mul.mpr (h c rfl).symm,
    fun h m hm ↦ Set.mem_singleton_iff.mp hm ▸ (mul_inv_eq_iff_eq_mul.mp h).symm⟩

private lemma centralizer_order_three_normal_and_index {G : Type*} [Group G] [Finite G] {c : G}
    (hc3 : orderOf c = 3) (hnorm : (Subgroup.zpowers c).Normal) :
    (Subgroup.centralizer ({c} : Set G)).Normal ∧
      ((Subgroup.centralizer ({c} : Set G)).index = 1 ∨
        (Subgroup.centralizer ({c} : Set G)).index = 2) := by
  let C := Subgroup.centralizer ({c} : Set G)
  have hCnorm : C.Normal := ⟨fun x hx g ↦ mem_centralizer_singleton_iff.mpr <| by
    have hxc : x * c * x⁻¹ = c := mem_centralizer_singleton_iff.mp hx
    have hxc_inv : x * c⁻¹ * x⁻¹ = c⁻¹ := by
      calc x * c⁻¹ * x⁻¹ = (x * c * x⁻¹)⁻¹ := by group
        _ = c⁻¹ := by rw [hxc]
    rw [show (g * x * g⁻¹) * c * (g * x * g⁻¹)⁻¹ = g * (x * (g⁻¹ * c * g) * x⁻¹) * g⁻¹ by group]
    rcases conj_order_three_eq_self_or_inv hc3 hnorm g⁻¹ with hg | hg <;> rw [inv_inv] at hg
    · have hgg : g * c * g⁻¹ = c := by
        calc g * c * g⁻¹ = g * (g⁻¹ * c * g) * g⁻¹ := by rw [hg]
          _ = c := by group
      rw [hg, hxc, hgg]
    · have hgg : g * c⁻¹ * g⁻¹ = c := by
        calc g * c⁻¹ * g⁻¹ = g * (g⁻¹ * c * g) * g⁻¹ := by rw [hg]
          _ = c := by group
      rw [hg, hxc_inv, hgg]⟩
  refine ⟨hCnorm, ?_⟩
  by_cases htop : C = ⊤
  · exact Or.inl (Subgroup.index_eq_one.mpr htop)
  · right
    let f : G ⧸ C → Bool := fun q ↦ by classical exact decide (q = 1)
    have hf_inj : Function.Injective f := by
      classical
      intro q₁ q₂ hq
      obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      by_cases h1 : QuotientGroup.mk (s := C) x₁ = 1 <;>
        by_cases h2 : QuotientGroup.mk (s := C) x₂ = 1
      · exact h1.trans h2.symm
      · exfalso; simp [f, h1, h2] at hq
      · exfalso; simp [f, h1, h2] at hq
      · have hx₁_c := (conj_order_three_eq_self_or_inv hc3 hnorm x₁).resolve_left
          (mt mem_centralizer_singleton_iff.mpr (mt (QuotientGroup.eq_one_iff x₁).mpr h1))
        have hx₂_c := (conj_order_three_eq_self_or_inv hc3 hnorm x₂).resolve_left
          (mt mem_centralizer_singleton_iff.mpr (mt (QuotientGroup.eq_one_iff x₂).mpr h2))
        refine QuotientGroup.eq.mpr (mem_centralizer_singleton_iff.mpr ?_)
        rw [show (x₁⁻¹ * x₂) * c * (x₁⁻¹ * x₂)⁻¹ = x₁⁻¹ * (x₂ * c * x₂⁻¹) * x₁ by group,
          hx₂_c, ← hx₁_c]; group
    have hle2 : C.index ≤ 2 := by
      rw [Subgroup.index_eq_card]
      simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f hf_inj
    have hpos : 0 < C.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
    have hne1 : C.index ≠ 1 := mt Subgroup.index_eq_one.mp htop
    dsimp only [C] at hle2 hpos hne1
    omega

private lemma centralizer_sylow_two_structure {G : Type*} [Group G] [Finite G]
    (hP2 : PropertyP2 G) (hc12 : Group.cyclicSubgroupCount G 12 = 2)
    {c : G} (hc3 : orderOf c = 3) (hnorm : (Subgroup.zpowers c).Normal)
    (hall3 : ∀ y : G, orderOf y = 3 → y ∈ Subgroup.zpowers c)
    {a : ℕ} (ha2 : 2 ≤ a) (hcardG : Nat.card G = 2 ^ a * 3) :
    ∃ Q : Subgroup G,
      Q.Normal ∧
      (∀ x : G, x ∈ Q ↔ x ∈ Subgroup.centralizer ({c} : Set G) ∧ x ^ 4 = 1) ∧
      Nat.card Q = 8 ∧
      Group.numInvolutions Q = 3 ∧
      Nonempty (Q ≃* Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) ∧
      Nonempty (Subgroup.centralizer ({c} : Set G) ≃* Multiplicative (ZMod 3) × Q) := by
  let C := Subgroup.centralizer ({c} : Set G)
  obtain ⟨hCnorm, hCidx⟩ := centralizer_order_three_normal_and_index hc3 hnorm
  have : C.Normal := hCnorm
  have hcC : c ∈ C := mem_centralizer_singleton_iff.mpr (by group)
  obtain ⟨b, hb1, hcardC⟩ : ∃ b : ℕ, 1 ≤ b ∧ Nat.card C = 2 ^ b * 3 := by
    have hmul := C.card_mul_index
    rcases hCidx with h1 | h2
    · exact ⟨a, by omega, by rw [h1, mul_one] at hmul; exact hmul.trans hcardG⟩
    · refine ⟨a - 1, by omega, ?_⟩
      rw [h2, hcardG, show 2 ^ a * 3 = (2 ^ (a - 1) * 3) * 2 by
        rw [mul_right_comm, ← pow_succ, show a - 1 + 1 = a by omega]] at hmul
      exact Nat.eq_of_mul_eq_mul_right (by decide) hmul
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q₀ : Sylow 2 C := default
  have hQ₀_card : Nat.card Q₀.toSubgroup = 2 ^ b := by
    rw [Q₀.card_eq_multiplicity, hcardC, Nat.factorization_mul (by positivity) (by decide),
      Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]; simp
  let cC : C := ⟨c, hcC⟩
  have hcC_ord : orderOf cC = 3 := (Subgroup.orderOf_coe cC).symm.trans hc3
  let Z : Subgroup C := Subgroup.zpowers cC
  have hZ_card : Nat.card Z = 3 := by rw [Nat.card_zpowers, hcC_ord]
  have hZ_center : Z ≤ Subgroup.center C := Subgroup.zpowers_le.mpr <|
    Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (Subgroup.mem_centralizer_iff.mp y.2 c rfl).symm
  have hZQ_inf : Z ⊓ Q₀.toSubgroup = ⊥ := Subgroup.card_eq_one.mp <| by
    have hdvdZ : Nat.card ↥(Z ⊓ Q₀.toSubgroup) ∣ 3 := hZ_card ▸ Subgroup.card_dvd_of_le inf_le_left
    have hdvdQ : Nat.card ↥(Z ⊓ Q₀.toSubgroup) ∣ 2 ^ b :=
      hQ₀_card ▸ Subgroup.card_dvd_of_le inf_le_right
    have hcop : Nat.Coprime 3 (2 ^ b) :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by decide)).pow_right b
    exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvdZ hdvdQ)
  let eCQ : Z × Q₀.toSubgroup ≃* C := mulEquivProdOfCentral Z Q₀.toSubgroup hZ_center hZQ_inf
    (by rw [hZ_card, hQ₀_card, hcardC, mul_comm])
  have hQ₀_pow4 : ∀ q : Q₀.toSubgroup, (q : C) ^ 4 = 1 := fun q ↦ by
    have hdvd2b : orderOf (q : G) ∣ 2 ^ b := by
      rw [show (q : G) = ((q : C) : G) from rfl, Subgroup.orderOf_coe, Subgroup.orderOf_coe,
        ← hQ₀_card]; exact orderOf_dvd_natCard q
    have hnot3 : ¬ 3 ∣ orderOf (q : G) := fun h3 ↦
      absurd (Nat.Prime.dvd_of_dvd_pow (by decide) (dvd_trans h3 hdvd2b)) (by decide)
    have hmem12 := orderOf_mem_twelve_of_propertyP2 hP2 hc12 (q : G)
    have hdvd4 : orderOf (q : G) ∣ 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem12
      rcases hmem12 with h | h | h | h | h | h <;> rw [h] at hnot3 ⊢ <;>
        first | decide | exact absurd (by decide) hnot3
    exact Subtype.ext (orderOf_dvd_iff_pow_eq_one.mp hdvd4)
  have hmem_Q₀_iff : ∀ y : C, y ∈ Q₀.toSubgroup ↔ y ^ 4 = 1 := fun y ↦ by
    refine ⟨fun hy ↦ hQ₀_pow4 ⟨y, hy⟩, fun hy4 ↦ ?_⟩
    obtain ⟨⟨z, q⟩, rfl⟩ := eCQ.surjective y
    have hy_eq : eCQ (z, q) = z.1 * q.1 :=
      mulEquivProdOfCentral_apply Z Q₀.toSubgroup hZ_center hZQ_inf _ (z, q)
    have hz_comm : Commute z.1 q.1 := (Subgroup.mem_center_iff.mp (hZ_center z.2) q.1).symm
    have hz3 : z.1 ^ 3 = 1 := by
      have hdvd : orderOf z ∣ 3 := hZ_card ▸ orderOf_dvd_natCard z
      rw [← Subgroup.coe_pow, orderOf_dvd_iff_pow_eq_one.mp hdvd, Subgroup.coe_one]
    have hz1 : z.1 = 1 := by
      calc z.1 = z.1 ^ 3 * z.1 := by rw [hz3, one_mul]
        _ = z.1 ^ 4 * q.1 ^ 4 := by rw [← pow_succ z.1 3, hQ₀_pow4 q, mul_one]
        _ = 1 := by rw [← hz_comm.mul_pow 4, ← hy_eq, hy4]
    rw [hy_eq, hz1, one_mul]; exact q.2
  let Q : Subgroup G := Q₀.toSubgroup.map C.subtype
  have hQ_mem : ∀ x : G, x ∈ Q ↔ x ∈ C ∧ x ^ 4 = 1 := fun x ↦ by
    rw [Subgroup.mem_map]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨hyx ▸ y.2, hyx ▸ congrArg Subtype.val ((hmem_Q₀_iff y).mp hy)⟩,
      fun ⟨hxC, hx4⟩ ↦ ⟨⟨x, hxC⟩, (hmem_Q₀_iff ⟨x, hxC⟩).mpr (Subtype.ext hx4), rfl⟩⟩
  have hQ_norm : Q.Normal := ⟨fun x hx g ↦ by
    obtain ⟨hxC, hx4⟩ := (hQ_mem x).mp hx
    refine (hQ_mem (g * x * g⁻¹)).mpr ⟨hCnorm.conj_mem x hxC g, ?_⟩
    calc (g * x * g⁻¹) ^ 4 = g * x ^ 4 * g⁻¹ := by
          simpa only [MulAut.conj_apply] using (map_pow (MulAut.conj g) x 4).symm
      _ = 1 := by rw [hx4, mul_one, mul_inv_cancel]⟩
  have hQ_card : Nat.card Q = 2 ^ b :=
    (Subgroup.card_map_of_injective C.subtype_injective).trans hQ₀_card
  have hQ_no16 : ∀ x : Q, orderOf x ≠ 16 := fun x h16 ↦ by
    have hdvd := orderOf_dvd_of_pow_eq_one (Subtype.ext (((hQ_mem x.1).mp x.2).2) : x ^ 4 = 1)
    rw [h16] at hdvd; exact absurd hdvd (by decide)
  have hc8Q : Group.cyclicSubgroupCount Q 8 = 0 := by
    rw [Group.cyclicSubgroupCount_def]
    have : IsEmpty {H : Subgroup Q // IsCyclic H ∧ Nat.card H = 8} := ⟨fun ⟨H, _, hH8⟩ ↦ by
      obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
      have hx8 : orderOf (x : Q) = 8 := (Subgroup.orderOf_coe x).trans (hx.trans hH8)
      have hdvd := orderOf_dvd_of_pow_eq_one
        (Subtype.ext (((hQ_mem x.1.1).mp x.1.2).2) : (x : Q) ^ 4 = 1)
      rw [hx8] at hdvd; exact absurd hdvd (by decide)⟩
    exact Nat.card_of_isEmpty
  have hc4Q : Group.cyclicSubgroupCount Q 4 = 2 := by
    have : Finite (Subgroup G) :=
      Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
    have : Finite (Subgroup Q) :=
      Finite.of_injective (SetLike.coe : Subgroup Q → Set Q) SetLike.coe_injective
    have : Finite {K : Subgroup G // IsCyclic K ∧ Nat.card K = 12} := Subtype.finite
    have : Finite {H : Subgroup Q // IsCyclic H ∧ Nat.card H = 4} := Subtype.finite
    have hF : ∀ H : {H : Subgroup Q // IsCyclic H ∧ Nat.card H = 4},
        IsCyclic ↥(Subgroup.zpowers c ⊔ H.1.map Q.subtype) ∧
          Nat.card ↥(Subgroup.zpowers c ⊔ H.1.map Q.subtype) = 12 := fun ⟨H, hHcyc, hH4⟩ ↦ by
      obtain ⟨u, hu⟩ := @IsCyclic.exists_ofOrder_eq_natCard _ _ hHcyc
      let uG : G := (u : Q).1
      have hu4 : orderOf uG = 4 := by rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hu, hH4]
      have hcomm : Commute c uG :=
        Subgroup.mem_centralizer_iff.mp (((hQ_mem uG).mp (u : Q).2).1) c rfl
      have hcu12 : orderOf (c * uG) = 12 := by
        rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hc3, hu4]; decide), hc3, hu4]
      have hH_eq : Subgroup.zpowers (u : Q) = H :=
        zpowers_eq_of_mem_of_card u.2 (by rw [← Subgroup.orderOf_coe (u : Q), hu4, hH4])
      have hc_pow3 : c ^ 3 = 1 := hc3 ▸ pow_orderOf_eq_one c
      have hu_pow4 : uG ^ 4 = 1 := ((hQ_mem uG).mp (u : Q).2).2
      have hsup : Subgroup.zpowers c ⊔ H.map Q.subtype = Subgroup.zpowers (c * uG) := by
        refine le_antisymm (sup_le (Subgroup.zpowers_le.mpr ?_) ?_)
          (Subgroup.zpowers_le.mpr (Subgroup.mul_mem_sup (Subgroup.mem_zpowers c)
            (Subgroup.mem_map_of_mem _ u.2)))
        · have hp := pow_mem (Subgroup.mem_zpowers (c * uG)) 4
          rwa [hcomm.mul_pow, pow_succ c 3, hc_pow3, one_mul, hu_pow4, mul_one] at hp
        · rw [← hH_eq, Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le, Subgroup.mem_comap]
          have hp := pow_mem (Subgroup.mem_zpowers (c * uG)) 9
          rwa [hcomm.mul_pow, show (9 : ℕ) = 3 * 3 by decide, pow_mul c, hc_pow3, one_pow,
            one_mul, show 3 * 3 = 4 * 2 + 1 by decide, pow_add, pow_mul, hu_pow4, one_pow,
            one_mul, pow_one] at hp
      rw [hsup]; exact ⟨inferInstance, by rw [Nat.card_zpowers, hcu12]⟩
    have hG : ∀ K : {K : Subgroup G // IsCyclic K ∧ Nat.card K = 12},
        c ∈ K.1 ∧ (IsCyclic ↥(K.1.comap Q.subtype) ∧ Nat.card ↥(K.1.comap Q.subtype) = 4) :=
      fun ⟨K, hKcyc, hK12⟩ ↦ by
        obtain ⟨x, hx⟩ := @IsCyclic.exists_ofOrder_eq_natCard _ _ hKcyc
        let xG : G := x.1
        have hx12 : orderOf xG = 12 := (Subgroup.orderOf_coe x).trans (hx.trans hK12)
        have hx_eq : Subgroup.zpowers xG = K :=
          zpowers_eq_of_mem_of_card x.2 (hK12.trans hx12.symm)
        have hx4_ord : orderOf (xG ^ 4) = 3 := by rw [orderOf_pow, hx12]; decide
        have hsub_c : Subgroup.zpowers (xG ^ 4) = Subgroup.zpowers c :=
          zpowers_eq_of_mem_of_card (hall3 _ hx4_ord) (by rw [Nat.card_zpowers, hc3, hx4_ord])
        have hcK : c ∈ K :=
          (Subgroup.zpowers_le.mpr (pow_mem x.2 4)) (hsub_c ▸ Subgroup.mem_zpowers c)
        have hKC : K ≤ C := fun y hy ↦ Subgroup.mem_centralizer_iff.mpr fun m hm ↦ by
          rw [Set.mem_singleton_iff.mp hm]
          exact congrArg Subtype.val
            ((@IsCyclic.isMulCommutative _ _ hKcyc).is_comm.comm ⟨c, hcK⟩ ⟨y, hy⟩)
        have hx3Q : xG ^ 3 ∈ Q := (hQ_mem _).mpr ⟨hKC (pow_mem x.2 3),
          by rw [← pow_mul, show 3 * 4 = 12 by decide, ← hx12, pow_orderOf_eq_one]⟩
        let q₃ : Q := ⟨xG ^ 3, hx3Q⟩
        have hq₃4 : orderOf q₃ = 4 := by rw [← Subgroup.orderOf_coe, orderOf_pow, hx12]; decide
        have hcomap : K.comap Q.subtype = Subgroup.zpowers q₃ := by
          refine le_antisymm (fun q hq ↦ ?_) (Subgroup.zpowers_le.mpr (pow_mem x.2 3))
          obtain ⟨r, hr_lt, hr_eq⟩ :=
            exists_pow_lt_of_mem_zpowers (by decide) hx12 (hx_eq.symm ▸ hq)
          have hd12 : 12 ∣ 4 * r := by
            rw [← hx12]; apply orderOf_dvd_of_pow_eq_one
            rw [mul_comm, pow_mul, ← hr_eq]; exact ((hQ_mem q.1).mp q.2).2
          obtain ⟨m, rfl⟩ : 3 ∣ r := by omega
          have hqm : q = q₃ ^ m := Subtype.ext (by simp [q₃, ← pow_mul, ← hr_eq])
          rw [hqm]; exact pow_mem (Subgroup.mem_zpowers q₃) m
        rw [hcomap]; exact ⟨hcK, inferInstance, by rw [Nat.card_zpowers, hq₃4]⟩
    let e4_12 : {H : Subgroup Q // IsCyclic H ∧ Nat.card H = 4} ≃
        {K : Subgroup G // IsCyclic K ∧ Nat.card K = 12} :=
      { toFun := fun H ↦ ⟨Subgroup.zpowers c ⊔ H.1.map Q.subtype, hF H⟩
        invFun := fun K ↦ ⟨K.1.comap Q.subtype, (hG K).2⟩
        left_inv := fun H ↦ Subtype.ext (Eq.symm <| Subgroup.eq_of_le_of_card_ge
          (fun q hq ↦ Subgroup.mem_sup_right (Subgroup.mem_map_of_mem _ hq))
          (by rw [H.2.2, ((hG ⟨_, hF H⟩).2).2]))
        right_inv := fun K ↦ Subtype.ext (Subgroup.eq_of_le_of_card_ge
          (sup_le (Subgroup.zpowers_le.mpr (hG K).1) (Subgroup.map_comap_le _ _))
          (by rw [K.2.2, (hF ⟨_, (hG K).2⟩).2])) }
    rw [Group.cyclicSubgroupCount_def, Nat.card_congr e4_12, ← Group.cyclicSubgroupCount_def,
      hc12]
  have hpartQ := natCard_two_pow_eq_one_add_numInvolutions_add_four_eight hQ_card hQ_no16
  rw [hQ_card, hc4Q, hc8Q] at hpartQ
  have hinvQ_le : Group.numInvolutions Q ≤ 3 := (numInvolutions_subgroup_le Q).trans_eq hP2.1
  have hb3 : b = 3 := by
    by_contra hne3; rcases lt_or_gt_of_ne hne3 with hlt | hgt
    · interval_cases b <;> omega
    · have := (show 16 = 2 ^ 4 by decide) ▸ Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt; omega
  have hQ8 : Nat.card Q = 8 := by rw [hQ_card, hb3]; rfl
  have hinvQ3 : Group.numInvolutions Q = 3 := by subst hb3; omega
  have hex4 : ∃ u : Q, orderOf u = 4 := by
    obtain ⟨H, _, hH4⟩ := exists_cyclicSubgroup_of_cyclicSubgroupCount_pos (by rw [hc4Q]; decide)
    obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
    exact ⟨u.1, (Subgroup.orderOf_coe u).trans (hu.trans hH4)⟩
  obtain ⟨eQ⟩ :=
    nonempty_mulEquiv_zmod_four_prod_two_of_card_8_of_numInv_eq_three hQ8 hex4 hinvQ3
  exact ⟨Q, hQ_norm, hQ_mem, hQ8, hinvQ3, ⟨eQ⟩,
    ⟨eCQ.symm.trans (MulEquiv.prodCongr (cyclicSubgroupMulEquivZMod Z hZ_card)
      (Subgroup.equivMapOfInjective Q₀.toSubgroup C.subtype C.subtype_injective))⟩⟩

private def zmodThreeProdFourMulEquiv :
    Multiplicative (ZMod 3) × Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 12) := by
  let cr := (ZMod.chineseRemainder (by decide : Nat.Coprime 3 4)).toAddEquiv
  exact
    { toFun := fun p ↦
        Multiplicative.ofAdd (cr.symm (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2))
      invFun := fun z ↦
        (Multiplicative.ofAdd (cr (Multiplicative.toAdd z)).1,
         Multiplicative.ofAdd (cr (Multiplicative.toAdd z)).2)
      left_inv := fun ⟨_, _⟩ ↦ by simp only [toAdd_ofAdd, cr.apply_symm_apply, ofAdd_toAdd]
      right_inv := fun _ ↦ by simp only [toAdd_ofAdd, Prod.mk.eta, cr.symm_apply_apply, ofAdd_toAdd]
      map_mul' := fun _ _ ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, ← Prod.mk_add_mk, map_add, ofAdd_add] }

private lemma nonempty_mulEquiv_zmod12_prod_zmod2_of_index_one {G : Type*} [Group G]
    {C Q : Subgroup G} (hidx1 : C.index = 1)
    (eQ : Q ≃* Multiplicative (ZMod 4) × Multiplicative (ZMod 2))
    (eC : C ≃* Multiplicative (ZMod 3) × Q) :
    Nonempty (G ≃* Multiplicative (ZMod 12) × Multiplicative (ZMod 2)) := by
  have htop : C = ⊤ := Subgroup.index_eq_one.mp hidx1
  let eGC : G ≃* C := htop.symm ▸ Subgroup.topEquiv.symm
  exact ⟨eGC.trans <| eC.trans <| (MulEquiv.prodCongr (MulEquiv.refl _) eQ).trans <|
    MulEquiv.prodAssoc.symm.trans (MulEquiv.prodCongr zmodThreeProdFourMulEquiv
      (MulEquiv.refl _))⟩

end CentralizerAndOrder24

/-! ### 4. Order-$48$ Case ($[G : C_G(c)] = 2$): Conjugation on $Q$ and Four Isomorphism Types -/

section Order48Classification

private def multiplicativeZModHom {d : ℕ} {H : Type*} [Group H] {x : H} (hx : x ^ d = 1) :
    Multiplicative (ZMod d) →* H :=
  (ZMod.lift d ⟨zmultiplesHom (Additive H) (Additive.ofMul x), by
    simpa using congrArg Additive.ofMul hx⟩).toMultiplicativeLeft

private lemma multiplicativeZModHom_ofAdd {d : ℕ} [NeZero d] {H : Type*} [Group H] {x : H}
    (hx : x ^ d = 1) (j : ZMod d) :
    multiplicativeZModHom hx (Multiplicative.ofAdd j) = x ^ j.val := by
  let p : {f : ℤ →+ Additive H // f (d : ℤ) = 0} :=
    ⟨zmultiplesHom (Additive H) (Additive.ofMul x), by simpa using congrArg Additive.ofMul hx⟩
  have hj : ((j.val : ℤ) : ZMod d) = j := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have h := congrArg Additive.toMul (ZMod.lift_coe d p (j.val : ℤ))
  rw [hj] at h
  simpa only [multiplicativeZModHom, p, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply,
    toAdd_ofAdd, zmultiplesHom_apply, toMul_zsmul, toMul_ofMul, zpow_natCast] using h

private lemma multiplicativeZModHom_injective {d : ℕ} [NeZero d] {H : Type*} [Group H] {x : H}
    {hx : x ^ d = 1} (hord : orderOf x = d) :
    Function.Injective (multiplicativeZModHom hx) := by
  rw [injective_iff_map_eq_one]
  intro y hy
  obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective y
  rw [multiplicativeZModHom_ofAdd] at hy
  have hdvd : orderOf x ∣ j.val := orderOf_dvd_of_pow_eq_one hy
  rw [hord] at hdvd
  have hj0 : j.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd j.val_lt
  rw [(ZMod.val_eq_zero j).mp hj0, ofAdd_zero]

private noncomputable def semidirectMulEquivOfGenFour {N G : Type*} [Group N] [Finite N]
    [Group G] [Finite G] (φ : Multiplicative (ZMod 4) →* MulAut N)
    (fn : N →* G) (hfn_inj : Function.Injective fn)
    {y : G} (hy_ord : orderOf y = 4)
    (hact : ∀ n : N, fn (φ (Multiplicative.ofAdd 1) n) = y * fn n * y⁻¹)
    (hinf : fn.range ⊓ Subgroup.zpowers y = ⊥)
    (hcard : Nat.card N * 4 = Nat.card G) :
    (N ⋊[φ] Multiplicative (ZMod 4)) ≃* G := by
  have hy4 : y ^ 4 = 1 := by rw [← hy_ord, pow_orderOf_eq_one]
  let fg : Multiplicative (ZMod 4) →* G := multiplicativeZModHom hy4
  have hfg1 : fg (Multiplicative.ofAdd 1) = y := by
    rw [multiplicativeZModHom_ofAdd, show (1 : ZMod 4).val = 1 by decide, pow_one]
  have hpow : ∀ (k : ℕ) (n : N),
      fn (φ (Multiplicative.ofAdd 1 ^ k) n) =
        fg (Multiplicative.ofAdd 1 ^ k) * fn n * (fg (Multiplicative.ofAdd 1 ^ k))⁻¹ := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ m ih =>
      intro n
      rw [pow_succ, map_mul, MulAut.mul_apply, ih, hact, map_mul, hfg1]
      group
  have hcompat : ∀ b : Multiplicative (ZMod 4),
      fn.comp (φ b).toMonoidHom = (MulAut.conj (fg b)).toMonoidHom.comp fn := by
    intro b
    obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective b
    have hj_pow : Multiplicative.ofAdd j = Multiplicative.ofAdd (1 : ZMod 4) ^ j.val := by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    ext n
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← hj_pow]
      using hpow j.val n
  let F : (N ⋊[φ] Multiplicative (ZMod 4)) →* G := SemidirectProduct.lift fn fg hcompat
  have hfg_inj : Function.Injective fg := multiplicativeZModHom_injective hy_ord
  have hF_inj : Function.Injective F := by
    rw [injective_iff_map_eq_one]
    rintro ⟨n, b⟩ hnb
    have hmul : fn n * fg b = 1 := by
      have h1 : SemidirectProduct.inl n * SemidirectProduct.inr b = (⟨n, b⟩ : N ⋊[φ] _) := by
        ext <;> simp
      rw [← SemidirectProduct.lift_inl fn fg hcompat, ← SemidirectProduct.lift_inr fn fg hcompat]
      change F (SemidirectProduct.inl n) * F (SemidirectProduct.inr b) = 1
      rw [← map_mul, h1, hnb]
    obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective b
    have hfg_mem : fg (Multiplicative.ofAdd j) ∈ Subgroup.zpowers y := by
      rw [multiplicativeZModHom_ofAdd]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers y) j.val
    have hn_bot : fn n ∈ fn.range ⊓ Subgroup.zpowers y :=
      ⟨⟨n, rfl⟩, (eq_inv_of_mul_eq_one_left hmul) ▸ (Subgroup.zpowers y).inv_mem hfg_mem⟩
    rw [hinf, Subgroup.mem_bot] at hn_bot
    have hn1 : n = 1 := hfn_inj (hn_bot.trans (map_one fn).symm)
    have hb1 : Multiplicative.ofAdd j = 1 := by
      apply hfg_inj
      rw [map_one]
      rwa [hn_bot, one_mul] at hmul
    exact SemidirectProduct.ext hn1 hb1
  have : Finite (N ⋊[φ] Multiplicative (ZMod 4)) :=
    Finite.of_equiv (N × Multiplicative (ZMod 4)) SemidirectProduct.equivProd.symm
  have hF_bij : Function.Bijective F := (Nat.bijective_iff_injective_and_card F).mpr
    ⟨hF_inj, by rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
      hcard]⟩
  exact MulEquiv.ofBijective F hF_bij

private lemma exists_quaternionRangeMulEquiv {G : Type*} [Group G] {n : ℕ} {r s : G}
    (hr : orderOf r = 2 * n) (hs : s ^ 2 = r ^ n) (hconj : s * r * s⁻¹ = r⁻¹)
    (hs_notMem : s ∉ Subgroup.zpowers r) :
    ∃ B : Subgroup G, Nonempty (QuaternionGroup n ≃* B) ∧ r ∈ B ∧ s ∈ B := by
  let fn : QuaternionGroup n →* G :=
    QuaternionGroup.liftHom (hr ▸ pow_orderOf_eq_one r) hs hconj
  have hfn_inj : Function.Injective fn :=
    QuaternionGroup.liftHom_injective hr hs hconj hs_notMem
  let eB : QuaternionGroup n ≃* fn.range :=
    MulEquiv.ofBijective fn.rangeRestrict
      ⟨fun x y h ↦ hfn_inj (congrArg Subtype.val h), fn.rangeRestrict_surjective⟩
  refine ⟨fn.range, ⟨eB⟩, ?_, ?_⟩
  · exact ⟨.a 1, QuaternionGroup.liftHom_a_one _ hs hconj⟩
  · exact ⟨.xa 0, QuaternionGroup.liftHom_xa_zero _ hs hconj⟩

private lemma eq_of_mem_of_numInvolutions_eq_one {G : Type*} [Group G] [Finite G] {B : Subgroup G}
    (hB : Group.numInvolutions B = 1) {x y : G} (hxB : x ∈ B) (hyB : y ∈ B)
    (hx : Group.IsInvolution x) (hy : Group.IsInvolution y) : x = y := by
  have : Finite {q : B // Group.IsInvolution q} := Subtype.finite
  rw [Group.numInvolutions_def] at hB
  have : Subsingleton {q : B // Group.IsInvolution q} :=
    Finite.card_le_one_iff_subsingleton.mp hB.le
  have heq := Subsingleton.elim
    (⟨⟨x, hxB⟩, ⟨Subtype.ext hx.sq_eq_one, fun h1 ↦ hx.ne_one (congrArg Subtype.val h1)⟩⟩ :
      {q : B // Group.IsInvolution q})
    ⟨⟨y, hyB⟩, ⟨Subtype.ext hy.sq_eq_one, fun h1 ↦ hy.ne_one (congrArg Subtype.val h1)⟩⟩
  exact congrArg (Subtype.val ∘ Subtype.val) heq

private lemma quaternion_range_mem_zmod4 {G : Type*} [Group G] [Finite G] {B : Subgroup G}
    (eB : QuaternionGroup 3 ≃* B) {z y : G} (hzB : z ∈ B) (hz_inv : Group.IsInvolution z)
    (hy4 : orderOf y = 4) (hy2_ne : y ^ 2 ≠ z) :
    B ⊓ Subgroup.zpowers y = ⊥ := by
  have hB_inv1 : Group.numInvolutions B = 1 := by
    rw [← eB.numInvolutions_eq, QuaternionGroup.numInvolutions_eq]
  have hy2_inv : Group.IsInvolution (y ^ 2) := by
    rw [Group.isInvolution_iff_orderOf_eq_two, orderOf_pow, hy4]; decide
  have hy_pow4 : y ^ 4 = 1 := by rw [← hy4, pow_orderOf_eq_one]
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  obtain ⟨r, hr_lt, rfl⟩ := exists_pow_lt_of_mem_zpowers (by decide) hy4 hx.2
  interval_cases r
  · exact pow_zero y
  · rw [pow_one] at hx
    exact False.elim (hy2_ne (eq_of_mem_of_numInvolutions_eq_one hB_inv1
      (B.pow_mem hx.1 2) hzB hy2_inv hz_inv))
  · exact False.elim (hy2_ne (eq_of_mem_of_numInvolutions_eq_one hB_inv1
      hx.1 hzB hy2_inv hz_inv))
  · have hy6 : (y ^ 3) ^ 2 = y ^ 2 := by
      calc (y ^ 3) ^ 2 = y ^ 4 * y ^ 2 := by group
        _ = y ^ 2 := by rw [hy_pow4, one_mul]
    exact False.elim (hy2_ne (eq_of_mem_of_numInvolutions_eq_one hB_inv1
      (hy6 ▸ B.pow_mem hx.1 2) hzB hy2_inv hz_inv))

private lemma zmod4_prod_zmod2_involution_iff
    (p : Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) :
    Group.IsInvolution p ↔
      p = (Multiplicative.ofAdd 2, 1) ∨
        p = (1, Multiplicative.ofAdd 1) ∨
        p = (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1) := by
  rw [Group.isInvolution_iff]
  obtain ⟨x, y⟩ := p
  obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective x
  obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective y
  fin_cases i <;> fin_cases j <;> decide

private lemma zmod4_prod_zmod2_orderOf_four_iff
    (p : Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) :
    orderOf p = 4 ↔
      p = (Multiplicative.ofAdd 1, 1) ∨
        p = (Multiplicative.ofAdd 3, 1) ∨
        p = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) ∨
        p = (Multiplicative.ofAdd 3, Multiplicative.ofAdd 1) := by
  have hord4 : ∀ {H : Type} [Group H] (q : H),
      orderOf q = 4 ↔ q ^ 4 = 1 ∧ q ^ 2 ≠ 1 := fun q ↦
    ⟨fun h ↦ ⟨h ▸ pow_orderOf_eq_one q, fun h2 ↦ by
      have hdvd := orderOf_dvd_of_pow_eq_one h2
      rw [h] at hdvd; exact absurd hdvd (by decide)⟩,
      fun ⟨h4, h2⟩ ↦ orderOf_eq_four_of_pow h4 h2⟩
  rw [hord4 p]
  obtain ⟨x, y⟩ := p
  obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective x
  obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective y
  fin_cases i <;> fin_cases j <;> decide

private lemma subcase_A_zmod4_prod_z3SemidirectZ4 {G : Type*} [Group G] [Finite G]
    (hcardG : Nat.card G = 48) {c u g : G}
    (hc3 : orderOf c = 3) (hu4 : orderOf u = 4) (hg4 : orderOf g = 4)
    (hu_center : u ∈ Subgroup.center G)
    (hg2_c : Commute c (g ^ 2)) (hgc : g * c * g⁻¹ = c⁻¹)
    (hg_notC : g ∉ Subgroup.centralizer ({c} : Set G))
    (hg2_ne_u2 : g ^ 2 ≠ u ^ 2) :
    Nonempty (G ≃* Multiplicative (ZMod 4) × Z3SemidirectZ4) := by
  have hc_pow3 : c ^ 3 = 1 := by rw [← hc3, pow_orderOf_eq_one]
  have hg_pow4 : g ^ 4 = 1 := by rw [← hg4, pow_orderOf_eq_one]
  let A : Subgroup G := Subgroup.zpowers u
  have hA4 : Nat.card A = 4 := by rw [Nat.card_zpowers, hu4]
  let r : G := c * g ^ 2
  have hg2_ord : orderOf (g ^ 2) = 2 := by rw [orderOf_pow, hg4]; decide
  have hr6 : orderOf r = 2 * 3 := by
    rw [hg2_c.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hc3, hg2_ord]; decide), hc3, hg2_ord]
  have hr3 : g ^ 2 = r ^ 3 := by
    rw [hg2_c.mul_pow, hc_pow3, one_mul,
      show (g ^ 2) ^ 3 = g ^ 4 * g ^ 2 by group, hg_pow4, one_mul]
  have hgr : g * r * g⁻¹ = r⁻¹ := by
    have hg2_inv : (g ^ 2)⁻¹ = g ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_add, hg_pow4])
    calc g * (c * g ^ 2) * g⁻¹ = (g * c * g⁻¹) * (g * g ^ 2 * g⁻¹) := by group
      _ = c⁻¹ * g ^ 2 := by rw [hgc]; congr 1; group
      _ = (c * g ^ 2)⁻¹ := by rw [mul_inv_rev, hg2_inv, hg2_c.inv_left.symm.eq]
  have hg_not_r : g ∉ Subgroup.zpowers r := fun hmem ↦ hg_notC <|
    Subgroup.zpowers_le.mpr (Subgroup.mul_mem _ (mem_centralizer_singleton_iff.mpr (by group))
      (mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mpr hg2_c.symm.eq))) hmem
  obtain ⟨B, ⟨eB⟩, _, hgB⟩ := exists_quaternionRangeMulEquiv hr6 hr3 hgr hg_not_r
  have hB12 : Nat.card B = 12 := by rw [← Nat.card_congr eB.toEquiv, QuaternionGroup.nat_card]
  have hAB_inf : A ⊓ B = ⊥ := inf_comm A B ▸ quaternion_range_mem_zmod4 eB (B.pow_mem hgB 2)
    (Group.isInvolution_iff_orderOf_eq_two.mpr hg2_ord) hu4 hg2_ne_u2.symm
  let eG := mulEquivProdOfCentral A B (Subgroup.zpowers_le.mpr hu_center) hAB_inf
    (by rw [hA4, hB12, hcardG])
  exact ⟨eG.symm.trans (MulEquiv.prodCongr (cyclicSubgroupMulEquivZMod A hA4)
    (eB.symm.trans quaternionGroupThreeMulEquiv))⟩

private lemma subcase_B_zmod2_prod_z3SemidirectQ8 {G : Type*} [Group G] [Finite G]
    (hcardG : Nat.card G = 48) {c u z g : G}
    (hc3 : orderOf c = 3) (hu4 : orderOf u = 4) (hz2 : orderOf z = 2)
    (hz_center : z ∈ Subgroup.center G) (hzu2 : z ≠ u ^ 2)
    (hcu : Commute c u) (hgc : g * c * g⁻¹ = c⁻¹) (hgu : g * u * g⁻¹ = u⁻¹)
    (hg_notC : g ∉ Subgroup.centralizer ({c} : Set G)) (hg2_eq : g ^ 2 = u ^ 2) :
    Nonempty (G ≃* Multiplicative (ZMod 2) × Z3SemidirectQ8) := by
  have hc_pow3 : c ^ 3 = 1 := by rw [← hc3, pow_orderOf_eq_one]
  have hu_pow4 : u ^ 4 = 1 := by rw [← hu4, pow_orderOf_eq_one]
  let A : Subgroup G := Subgroup.zpowers z
  have hA2 : Nat.card A = 2 := by rw [Nat.card_zpowers, hz2]
  let w : G := c * u
  have hw12 : orderOf w = 2 * 6 := by
    rw [hcu.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hc3, hu4]; decide), hc3, hu4]
  have hw6 : g ^ 2 = w ^ 6 := by
    rw [hcu.mul_pow, show (6 : ℕ) = 3 * 2 by decide, pow_mul c, hc_pow3,
      one_pow, one_mul, show u ^ (3 * 2) = u ^ 4 * u ^ 2 by group, hu_pow4, one_mul, hg2_eq]
  have hgw : g * w * g⁻¹ = w⁻¹ := by
    calc g * (c * u) * g⁻¹ = (g * c * g⁻¹) * (g * u * g⁻¹) := by group
      _ = (c * u)⁻¹ := by rw [hgc, hgu, mul_inv_rev, hcu.inv_inv.eq]
  have hg_not_w : g ∉ Subgroup.zpowers w := fun hmem ↦ hg_notC <|
    Subgroup.zpowers_le.mpr (Subgroup.mul_mem _ (mem_centralizer_singleton_iff.mpr (by group))
      (mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mpr hcu.symm.eq))) hmem
  obtain ⟨B, ⟨eB⟩, _, hgB⟩ := exists_quaternionRangeMulEquiv hw12 hw6 hgw hg_not_w
  have hB24 : Nat.card B = 24 := by rw [← Nat.card_congr eB.toEquiv, QuaternionGroup.nat_card]
  have hB_inv1 : Group.numInvolutions B = 1 := by
    rw [← eB.numInvolutions_eq, QuaternionGroup.numInvolutions_eq]
  have hu2_inv : Group.IsInvolution (u ^ 2) := by
    rw [Group.isInvolution_iff_orderOf_eq_two, orderOf_pow, hu4]; decide
  have hz_notB : z ∉ B := fun hzB ↦ hzu2 <|
    eq_of_mem_of_numInvolutions_eq_one hB_inv1 hzB (hg2_eq ▸ B.pow_mem hgB 2)
      (Group.isInvolution_iff_orderOf_eq_two.mpr hz2) hu2_inv
  have hAB_inf : A ⊓ B = ⊥ := eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr <| by
    obtain ⟨r, hr_lt, rfl⟩ := exists_pow_lt_of_mem_zpowers (by decide) hz2 hx.1
    interval_cases r
    · exact pow_zero z
    · rw [pow_one] at hx; exact False.elim (hz_notB hx.2)
  let eG := mulEquivProdOfCentral A B (Subgroup.zpowers_le.mpr hz_center) hAB_inf
    (by rw [hA2, hB24, hcardG])
  exact ⟨eG.symm.trans (MulEquiv.prodCongr (cyclicSubgroupMulEquivZMod A hA2)
    (eB.symm.trans quaternionGroupSixMulEquiv))⟩

private lemma subcase_C_smallGroup48_13 {G : Type*} [Group G] [Finite G]
    (hcardG : Nat.card G = 48) {c u g : G}
    (hc3 : orderOf c = 3) (hu4 : orderOf u = 4) (hg4 : orderOf g = 4)
    (hcu : Commute c u) (hgc : g * c * g⁻¹ = c⁻¹) (hgu : g * u * g⁻¹ = u⁻¹)
    (hg_notC : g ∉ Subgroup.centralizer ({c} : Set G)) (hg2_ne_u2 : g ^ 2 ≠ u ^ 2) :
    Nonempty (G ≃* SmallGroup48_13) := by
  have hc_pow3 : c ^ 3 = 1 := by rw [← hc3, pow_orderOf_eq_one]
  have hu_pow4 : u ^ 4 = 1 := by rw [← hu4, pow_orderOf_eq_one]
  have hg_pow4 : g ^ 4 = 1 := by rw [← hg4, pow_orderOf_eq_one]
  let w : G := c * u
  have hw_ord : orderOf w = 12 := by
    rw [hcu.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hc3, hu4]; decide), hc3, hu4]
  have hw12 : w ^ 12 = 1 := by rw [← hw_ord, pow_orderOf_eq_one]
  have hgw : g * w * g⁻¹ = w⁻¹ := by
    calc g * (c * u) * g⁻¹ = (g * c * g⁻¹) * (g * u * g⁻¹) := by group
      _ = (c * u)⁻¹ := by rw [hgc, hgu, mul_inv_rev, hcu.inv_inv.eq]
  let fn : Multiplicative (ZMod 12) →* G := multiplicativeZModHom hw12
  have hfn_inj : Function.Injective fn := multiplicativeZModHom_injective hw_ord
  have hact : ∀ n : Multiplicative (ZMod 12),
      fn (SplitMetacyclicGroup.action 12 4 (-1) (by decide) (Multiplicative.ofAdd 1) n) =
        g * fn n * g⁻¹ := fun n ↦ by
    obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective n
    rw [SplitMetacyclicGroup.action_ofAdd_one]
    have hi_pow : Multiplicative.ofAdd (i : ZMod 12) = Multiplicative.ofAdd 1 ^ i.val := by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    have hneg_pow : Multiplicative.ofAdd (((-1 : (ZMod 12)ˣ) : ZMod 12) * i) =
        (Multiplicative.ofAdd (-1 : ZMod 12)) ^ i.val := by
      rw [Units.val_neg, Units.val_one, ← ofAdd_nsmul, nsmul_eq_mul,
        mul_comm (i.val : ZMod 12), ZMod.natCast_zmod_val]
    have hfn1 : fn (Multiplicative.ofAdd 1) = w := by
      rw [multiplicativeZModHom_ofAdd, show (1 : ZMod 12).val = 1 by decide, pow_one]
    have hfn_neg1 : fn (Multiplicative.ofAdd (-1)) = w⁻¹ := by
      rw [multiplicativeZModHom_ofAdd, show (-1 : ZMod 12).val = 11 by decide]
      exact (inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hw12])).symm
    rw [hneg_pow, map_pow, hfn_neg1, hi_pow, map_pow, hfn1, ← hgw]
    simpa only [MulAut.conj_apply] using (map_pow (MulAut.conj g) w i.val).symm
  have hwC : w ∈ Subgroup.centralizer ({c} : Set G) :=
    Subgroup.mul_mem _ (mem_centralizer_singleton_iff.mpr (by group))
      (mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mpr hcu.symm.eq))
  have hw6_eq : w ^ 6 = u ^ 2 := by
    rw [hcu.mul_pow, show (6 : ℕ) = 3 * 2 by decide, pow_mul c, hc_pow3,
      one_pow, one_mul, show u ^ (3 * 2) = u ^ 4 * u ^ 2 by group, hu_pow4, one_mul]
  have hg2_not_w : g ^ 2 ∉ Subgroup.zpowers w := fun hmem ↦ by
    obtain ⟨r, hr_lt, hk⟩ := exists_pow_lt_of_mem_zpowers (by decide) hw_ord hmem
    have hd12 : 12 ∣ 2 * r := by
      rw [← hw_ord]; apply orderOf_dvd_of_pow_eq_one
      rw [mul_comm, pow_mul, ← hk, ← pow_mul, hg_pow4]
    rcases (by omega : r = 0 ∨ r = 6) with rfl | rfl
    · have hd := orderOf_dvd_of_pow_eq_one (hk.trans (pow_zero w))
      rw [hg4] at hd; exact absurd hd (by decide)
    · exact hg2_ne_u2 (hk.trans hw6_eq)
  have hinf : fn.range ⊓ Subgroup.zpowers g = ⊥ := eq_bot_iff.mpr fun x hx ↦
    Subgroup.mem_bot.mpr <| by
      have hx_w : x ∈ Subgroup.zpowers w := by
        obtain ⟨n, rfl⟩ := hx.1; obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective n
        rw [multiplicativeZModHom_ofAdd]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers w) i.val
      obtain ⟨r, hr_lt, rfl⟩ := exists_pow_lt_of_mem_zpowers (by decide) hg4 hx.2
      interval_cases r
      · exact pow_zero g
      · rw [pow_one] at hx_w; exact False.elim (hg_notC (Subgroup.zpowers_le.mpr hwC hx_w))
      · exact False.elim (hg2_not_w hx_w)
      · have hg_inv : g = (g ^ 3)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ', hg_pow4])
        exact False.elim (hg_notC (Subgroup.zpowers_le.mpr hwC
          (hg_inv ▸ (Subgroup.zpowers w).inv_mem hx_w)))
  exact ⟨(semidirectMulEquivOfGenFour _ fn hfn_inj hg4 hact hinf
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hcardG])).symm⟩

private lemma subcase_D_smallGroup48_12 {G : Type*} [Group G] [Finite G]
    (hcardG : Nat.card G = 48) {c u z g : G}
    (hc3 : orderOf c = 3) (hu4 : orderOf u = 4) (hz2 : orderOf z = 2) (hg4 : orderOf g = 4)
    (hcu : Commute c u) (hcz : Commute c z) (huz : Commute u z) (hzu2 : z ≠ u ^ 2)
    (hgc : g * c * g⁻¹ = c⁻¹) (hgu : g * u * g⁻¹ = u * z) (hgz : g * z * g⁻¹ = z)
    (hg_notC : g ∉ Subgroup.centralizer ({c} : Set G))
    (hg2_or : g ^ 2 = u ^ 2 ∨ g ^ 2 = z) :
    Nonempty (G ≃* SmallGroup48_12) := by
  have hc_pow3 : c ^ 3 = 1 := by rw [← hc3, pow_orderOf_eq_one]
  have hu_pow4 : u ^ 4 = 1 := by rw [← hu4, pow_orderOf_eq_one]
  have hz_pow2 : z ^ 2 = 1 := by rw [← hz2, pow_orderOf_eq_one]
  have hz_inv_eq : z⁻¹ = z := inv_eq_of_mul_eq_one_right (sq z ▸ hz_pow2)
  let r : G := c * z
  have hr6 : orderOf r = 2 * 3 := by
    rw [hcz.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hc3, hz2]; decide), hc3, hz2]
  have hr3 : r ^ 3 = z := by
    rw [hcz.mul_pow, hc_pow3, one_mul, show z ^ 3 = z ^ 2 * z by group, hz_pow2, one_mul]
  have hgr : g * r * g⁻¹ = r⁻¹ := by
    calc g * (c * z) * g⁻¹ = (g * c * g⁻¹) * (g * z * g⁻¹) := by group
      _ = c⁻¹ * z := by rw [hgc, hgz]
      _ = c⁻¹ * z⁻¹ := by rw [hz_inv_eq]
      _ = (c * z)⁻¹ := by rw [mul_inv_rev, hcz.inv_inv.eq]
  have hu_r : Commute u r := hcu.symm.mul_right huz
  have hugr : (u * g) * r * (u * g)⁻¹ = r⁻¹ := by
    calc (u * g) * r * (u * g)⁻¹ = u * (g * r * g⁻¹) * u⁻¹ := by group
      _ = u * r⁻¹ * u⁻¹ := by rw [hgr]
      _ = r⁻¹ := mul_inv_eq_iff_eq_mul.mpr hu_r.inv_right.eq
  have hrC : r ∈ Subgroup.centralizer ({c} : Set G) :=
    Subgroup.mul_mem _ (mem_centralizer_singleton_iff.mpr (by group))
      (mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mpr hcz.symm.eq))
  have huC : u ∈ Subgroup.centralizer ({c} : Set G) :=
    mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mpr hcu.symm.eq)
  have hg_not_r : g ∉ Subgroup.zpowers r :=
    fun hmem ↦ hg_notC (Subgroup.zpowers_le.mpr hrC hmem)
  have hug_not_r : u * g ∉ Subgroup.zpowers r := fun hmem ↦ hg_notC <| by
    simpa [mul_assoc] using (Subgroup.centralizer ({c} : Set G)).mul_mem
      ((Subgroup.centralizer ({c} : Set G)).inv_mem huC) (Subgroup.zpowers_le.mpr hrC hmem)
  have hug_sq : (u * g) ^ 2 = u ^ 2 * z * g ^ 2 := by
    rw [mul_sq_eq, hgu, ← mul_assoc u u z, ← sq u]
  have hex_sy : ∃ s y : G, s ^ 2 = r ^ 3 ∧ s * r * s⁻¹ = r⁻¹ ∧ s ∉ Subgroup.zpowers r ∧
      orderOf y = 4 ∧ y ^ 2 = u ^ 2 ∧ y * r * y⁻¹ = r⁻¹ ∧ y * s * y⁻¹ = s⁻¹ := by
    rcases hg2_or with hg2 | hg2
    · refine ⟨u * g, g, ?_, hugr, hug_not_r, hg4, hg2, hgr, ?_⟩
      · rw [hug_sq, hg2, mul_assoc (u ^ 2) z (u ^ 2), (huz.pow_left 2).symm.eq,
          ← mul_assoc, show u ^ 2 * u ^ 2 = u ^ 4 by group, hu_pow4, one_mul, hr3]
      · refine (inv_eq_of_mul_eq_one_right ?_).symm
        have hprod : (u * g) * (g * (u * g) * g⁻¹) = u * g ^ 2 * u := by simp [sq, mul_assoc]
        rw [hprod, hg2, show u * u ^ 2 * u = u ^ 4 by group, hu_pow4]
    · have hy2 : (u * g) ^ 2 = u ^ 2 := by
        rw [hug_sq, hg2, mul_assoc (u ^ 2) z z, ← sq z, hz_pow2, mul_one]
      have hy4 : orderOf (u * g) = 4 := by
        refine orderOf_eq_four_of_pow
          (by rw [show 4 = 2 * 2 from rfl, pow_mul, hy2, ← pow_mul, hu_pow4]) ?_
        rw [hy2]
        intro h1
        have hd := orderOf_dvd_of_pow_eq_one h1
        rw [hu4] at hd
        exact absurd hd (by decide)
      refine ⟨g, u * g, hg2.trans hr3.symm, hgr, hg_not_r, hy4, hy2, hugr, ?_⟩
      refine eq_inv_of_mul_eq_one_left ?_
      have hgu_inv : g * u⁻¹ * g⁻¹ = u⁻¹ * z⁻¹ := by
        calc g * u⁻¹ * g⁻¹ = (g * u * g⁻¹)⁻¹ := by group
          _ = (u * z)⁻¹ := by rw [hgu]
          _ = u⁻¹ * z⁻¹ := by rw [mul_inv_rev, huz.inv_inv.symm.eq]
      have hprod : ((u * g) * g * (u * g)⁻¹) * g = u * (g * u⁻¹ * g⁻¹) * g ^ 2 := by
        simp [sq, mul_assoc]
      rw [hprod, hgu_inv, hg2]; group
  obtain ⟨s, y, hs2, hsr, hs_not_r, hy4, hy2, hyr, hys⟩ := hex_sy
  let fn : QuaternionGroup 3 →* G :=
    QuaternionGroup.liftHom (hr6 ▸ pow_orderOf_eq_one r) hs2 hsr
  have hfn_inj : Function.Injective fn := QuaternionGroup.liftHom_injective hr6 hs2 hsr hs_not_r
  have hact : ∀ q : QuaternionGroup 3,
      fn (smallGroup48_12Action (Multiplicative.ofAdd 1) q) = y * fn q * y⁻¹ := by
    let φ₁ : QuaternionGroup 3 →* G :=
      fn.comp (smallGroup48_12Action (Multiplicative.ofAdd 1)).toMonoidHom
    let φ₂ : QuaternionGroup 3 →* G := (MulAut.conj y).toMonoidHom.comp fn
    have ha1 : smallGroup48_12Action (Multiplicative.ofAdd 1) (.a 1) =
        (.a 1 : QuaternionGroup 3)⁻¹ := (inv_eq_of_mul_eq_one_right (by decide)).symm
    have hxa0 : smallGroup48_12Action (Multiplicative.ofAdd 1) (.xa 0) =
        (.xa 0 : QuaternionGroup 3)⁻¹ := (inv_eq_of_mul_eq_one_right (by decide)).symm
    have hφ : φ₁ = φ₂ := QuaternionGroup.hom_ext
      (by simp only [φ₁, φ₂, fn, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, ha1, map_inv, QuaternionGroup.liftHom_a_one, hyr])
      (by simp only [φ₁, φ₂, fn, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, hxa0, map_inv, QuaternionGroup.liftHom_xa_zero, hys])
    exact fun q ↦ DFunLike.congr_fun hφ q
  let eB : QuaternionGroup 3 ≃* fn.range := MulEquiv.ofBijective fn.rangeRestrict
    ⟨fun a b h ↦ hfn_inj (congrArg Subtype.val h), fn.rangeRestrict_surjective⟩
  have hs_range : s ∈ fn.range := ⟨.xa 0, QuaternionGroup.liftHom_xa_zero _ hs2 hsr⟩
  have hz_range : z ∈ fn.range := (hs2.trans hr3) ▸ fn.range.pow_mem hs_range 2
  have hinf : fn.range ⊓ Subgroup.zpowers y = ⊥ := quaternion_range_mem_zmod4 eB hz_range
    (Group.isInvolution_iff_orderOf_eq_two.mpr hz2) hy4 (hy2 ▸ hzu2.symm)
  exact ⟨(semidirectMulEquivOfGenFour _ fn hfn_inj hy4 hact hinf
    (by rw [QuaternionGroup.nat_card, hcardG])).symm⟩

private lemma order48_of_index_two {G : Type*} [Group G] [Finite G]
    (hP2 : PropertyP2 G) (hc12 : Group.cyclicSubgroupCount G 12 = 2)
    {c : G} (hc3 : orderOf c = 3) (hnorm_c : (Subgroup.zpowers c).Normal)
    (hall3 : ∀ y : G, orderOf y = 3 → y ∈ Subgroup.zpowers c)
    (hidx2 : (Subgroup.centralizer ({c} : Set G)).index = 2)
    {Q : Subgroup G} (hQ_norm : Q.Normal)
    (hQ_mem : ∀ x : G, x ∈ Q ↔ x ∈ Subgroup.centralizer ({c} : Set G) ∧ x ^ 4 = 1)
    (hQ8 : Nat.card Q = 8) (hinvQ3 : Group.numInvolutions Q = 3)
    (eQ : Q ≃* Multiplicative (ZMod 4) × Multiplicative (ZMod 2))
    (eC : Subgroup.centralizer ({c} : Set G) ≃* Multiplicative (ZMod 3) × Q) :
    Nonempty (G ≃* Multiplicative (ZMod 4) × Z3SemidirectZ4) ∨
      Nonempty (G ≃* SmallGroup48_12) ∨
      Nonempty (G ≃* SmallGroup48_13) ∨
      Nonempty (G ≃* Multiplicative (ZMod 2) × Z3SemidirectQ8) := by
  let C := Subgroup.centralizer ({c} : Set G)
  have hcardC : Nat.card C = 24 := by
    rw [Nat.card_congr eC.toEquiv, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, hQ8]
  have hcardG : Nat.card G = 48 := by rw [← C.card_mul_index, hcardC, hidx2]
  have hQ_le_C : Q ≤ C := fun x hx ↦ ((hQ_mem x).mp hx).1
  have hQ_eq : ∀ a b : Q, eQ a = eQ b → a.1 = b.1 := fun a b h ↦
    congrArg Subtype.val (eQ.injective h)
  have hQ_comm : ∀ x ∈ Q, ∀ y ∈ Q, Commute x y := fun x hx y hy ↦ by
    change x * y = y * x
    exact hQ_eq (⟨x, hx⟩ * ⟨y, hy⟩) (⟨y, hy⟩ * ⟨x, hx⟩) (by rw [map_mul, map_mul, mul_comm])
  have hinv_in_Q : ∀ x : G, Group.IsInvolution x → x ∈ Q := fun x hx ↦ by
    have : Finite {q : Q // Group.IsInvolution q} := Subtype.finite
    have : Finite {y : G // Group.IsInvolution y} := Subtype.finite
    let ι : {q : Q // Group.IsInvolution q} → {y : G // Group.IsInvolution y} :=
      fun ⟨q, hq⟩ ↦ ⟨q.1, ⟨congrArg Subtype.val hq.sq_eq_one,
        fun h1 ↦ hq.ne_one (Subtype.ext h1)⟩⟩
    have hι_bij : Function.Bijective ι := (Nat.bijective_iff_injective_and_card ι).mpr
      ⟨fun ⟨a, _⟩ ⟨b, _⟩ h ↦ Subtype.ext (Subtype.ext
          (congrArg (fun z : {y : G // Group.IsInvolution y} ↦ z.1) h)),
        by rw [← Group.numInvolutions_def, ← Group.numInvolutions_def, hinvQ3, hP2.1]⟩
    obtain ⟨⟨q, _⟩, hq_eq⟩ := hι_bij.2 ⟨x, hx⟩
    have hqx : q.1 = x := congrArg Subtype.val hq_eq
    exact hqx ▸ q.2
  have hord4_notC : ∀ w : G, w ∉ C → orderOf w = 4 := fun w hw_notC ↦ by
    have hnot3 : ∀ k : ℕ, orderOf (w ^ k) ≠ 3 := fun k h3 ↦ hw_notC <| by
      have hsub_eq : Subgroup.zpowers (w ^ k) = Subgroup.zpowers c :=
        zpowers_eq_of_mem_of_card (hall3 (w ^ k) h3) (by rw [Nat.card_zpowers, hc3, h3])
      have hc_in_w : c ∈ Subgroup.zpowers w :=
        (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers w) k))
          (hsub_eq ▸ Subgroup.mem_zpowers c)
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc_in_w
      exact mem_centralizer_singleton_iff.mpr
        (mul_inv_eq_iff_eq_mul.mpr ((Commute.refl w).zpow_right m).eq)
    have hmem := orderOf_mem_twelve_of_propertyP2 hP2 hc12 w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h
    · exact False.elim (hw_notC ((orderOf_eq_one_iff.mp h) ▸ C.one_mem))
    · exact False.elim (hw_notC (hQ_le_C (hinv_in_Q w
        (Group.isInvolution_iff_orderOf_eq_two.mpr h))))
    · exact False.elim (hnot3 1 (by rwa [pow_one]))
    · exact h
    · exact False.elim (hnot3 2 (by rw [orderOf_pow, h]; decide))
    · exact False.elim (hnot3 4 (by rw [orderOf_pow, h]; decide))
  let uQ : Q := eQ.symm (Multiplicative.ofAdd 1, 1)
  let zQ : Q := eQ.symm (1, Multiplicative.ofAdd 1)
  let u : G := uQ.1
  let z : G := zQ.1
  have huQ_eq : eQ uQ = (Multiplicative.ofAdd 1, 1) := eQ.apply_symm_apply _
  have hzQ_eq : eQ zQ = (1, Multiplicative.ofAdd 1) := eQ.apply_symm_apply _
  have hu4 : orderOf u = 4 := by
    rw [Subgroup.orderOf_coe, ← MulEquiv.orderOf_eq eQ, huQ_eq, zmod4_prod_zmod2_orderOf_four_iff]
    exact Or.inl rfl
  have hz_inv : Group.IsInvolution z := by
    have hp : Group.IsInvolution (eQ zQ) := by
      rw [hzQ_eq, zmod4_prod_zmod2_involution_iff]; exact Or.inr (Or.inl rfl)
    exact ⟨hQ_eq (zQ ^ 2) 1 (by rw [map_pow, hp.sq_eq_one, map_one]),
      fun h1 ↦ hp.ne_one ((congrArg eQ (Subtype.ext h1 : zQ = 1)).trans (map_one eQ))⟩
  have hz2 : orderOf z = 2 := Group.isInvolution_iff_orderOf_eq_two.mp hz_inv
  have hzu2 : z ≠ u ^ 2 := fun h ↦ absurd (congrArg eQ (Subtype.ext h : zQ = uQ ^ 2))
    (by simp only [map_pow, huQ_eq, hzQ_eq]; decide)
  have hu2_inv : Group.IsInvolution (u ^ 2) := by
    rw [Group.isInvolution_iff_orderOf_eq_two, orderOf_pow, hu4]; decide
  have huz : Commute u z := hQ_comm u uQ.2 z zQ.2
  have hcu : Commute c u := Subgroup.mem_centralizer_iff.mp (hQ_le_C uQ.2) c rfl
  have hcz : Commute c z := Subgroup.mem_centralizer_iff.mp (hQ_le_C zQ.2) c rfl
  have hinv_cases : ∀ x : G, Group.IsInvolution x → x = u ^ 2 ∨ x = z ∨ x = u ^ 2 * z := by
    intro x hx
    let q : Q := ⟨x, hinv_in_Q x hx⟩
    have hq_inv : Group.IsInvolution (eQ q) :=
      ⟨by rw [← map_pow, show q ^ 2 = 1 from Subtype.ext hx.sq_eq_one, map_one],
        fun h1 ↦ hx.ne_one (hQ_eq q 1 (h1.trans (map_one eQ).symm))⟩
    rcases (zmod4_prod_zmod2_involution_iff (eQ q)).mp hq_inv with h | h | h
    · exact Or.inl (hQ_eq q (uQ ^ 2) (by rw [h, map_pow, huQ_eq]; decide))
    · exact Or.inr (Or.inl (hQ_eq q zQ (h.trans hzQ_eq.symm)))
    · exact Or.inr (Or.inr (hQ_eq q (uQ ^ 2 * zQ)
        (by rw [h, map_mul, map_pow, huQ_eq, hzQ_eq]; decide)))
  have hord4_Q : ∀ x : G, x ∈ Q → orderOf x = 4 →
      x = u ∨ x = u⁻¹ ∨ x = u * z ∨ x = u⁻¹ * z := fun x hxQ hx4 ↦ by
    let q : Q := ⟨x, hxQ⟩
    have hq4 : orderOf (eQ q) = 4 :=
      (MulEquiv.orderOf_eq eQ q).trans ((Subgroup.orderOf_coe q).symm.trans hx4)
    rcases (zmod4_prod_zmod2_orderOf_four_iff (eQ q)).mp hq4 with h | h | h | h
    · exact Or.inl (hQ_eq q uQ (h.trans huQ_eq.symm))
    · exact Or.inr (Or.inl (hQ_eq q uQ⁻¹ (by rw [h, map_inv, huQ_eq]; decide)))
    · exact Or.inr (Or.inr (Or.inl (hQ_eq q (uQ * zQ)
        (by rw [h, map_mul, huQ_eq, hzQ_eq]; decide))))
    · exact Or.inr (Or.inr (Or.inr (hQ_eq q (uQ⁻¹ * zQ)
        (by rw [h, map_mul, map_inv, huQ_eq, hzQ_eq]; decide))))
  have hcenter_of_fix : ∀ x : G, x ∈ Q → ∀ g : G, g ∉ C → g * x * g⁻¹ = x →
      x ∈ Subgroup.center G := fun x hxQ g hg_notC hgx ↦ by
    let L := Subgroup.centralizer ({x} : Set G)
    let K := L ⊓ C
    have hc_in_K : Subgroup.zpowers c ≤ K := Subgroup.zpowers_le.mpr
      ⟨mem_centralizer_singleton_iff.mpr
        (mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_iff.mp (hQ_le_C hxQ) c rfl)),
       mem_centralizer_singleton_iff.mpr (by group)⟩
    have hQ_in_K : Q ≤ K := fun q hq ↦
      ⟨mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mpr (hQ_comm q hq x hxQ).eq),
       hQ_le_C hq⟩
    have h3_dvd : 3 ∣ Nat.card K :=
      (show Nat.card (Subgroup.zpowers c) = 3 by rw [Nat.card_zpowers, hc3]) ▸
        Subgroup.card_dvd_of_le hc_in_K
    have h24_dvd : 24 ∣ Nat.card K := (by decide : Nat.Coprime 3 8).mul_dvd_of_dvd_of_dvd
      h3_dvd (hQ8 ▸ Subgroup.card_dvd_of_le hQ_in_K)
    have hKC : K = C := Subgroup.eq_of_le_of_card_ge inf_le_right
      (hcardC ▸ Nat.le_of_dvd Nat.card_pos h24_dvd)
    have hC_le_L : C ≤ L := hKC ▸ inf_le_left
    have hLC_ne : L ≠ C := fun hEq ↦ hg_notC (hEq ▸ mem_centralizer_singleton_iff.mpr hgx)
    have hL_gt : 24 < Nat.card L := by
      by_contra hle; exact hLC_ne (Subgroup.eq_of_le_of_card_ge hC_le_L (by omega)).symm
    obtain ⟨m, hm⟩ := L.card_subgroup_dvd_card
    have hL48 : Nat.card L = 48 := by
      rw [hcardG] at hm
      rcases m with _ | _ | m <;> simp only [Nat.mul_zero, Nat.mul_succ] at hm <;> omega
    have hL_top : L = ⊤ := Subgroup.eq_top_of_card_eq L (hL48.trans hcardG.symm)
    rw [Subgroup.mem_center_iff]
    intro t
    have ht : t ∈ L := by rw [hL_top]; trivial
    exact mul_inv_eq_iff_eq_mul.mp (mem_centralizer_singleton_iff.mp ht)
  obtain ⟨g, hg_notC⟩ : ∃ g : G, g ∉ C := by
    by_contra hall; push Not at hall
    exact absurd (Subgroup.index_eq_one.mpr (eq_top_iff.mpr fun x _ ↦ hall x))
      (by rw [hidx2]; decide)
  have hg4 : orderOf g = 4 := hord4_notC g hg_notC
  have hgc : g * c * g⁻¹ = c⁻¹ := (conj_order_three_eq_self_or_inv hc3 hnorm_c g).resolve_left
    (mt mem_centralizer_singleton_iff.mpr hg_notC)
  have hg2_inv : Group.IsInvolution (g ^ 2) := by
    rw [Group.isInvolution_iff_orderOf_eq_two, orderOf_pow, hg4]; decide
  have hg2_Q : g ^ 2 ∈ Q := hinv_in_Q (g ^ 2) hg2_inv
  have hg2_cases := hinv_cases (g ^ 2) hg2_inv
  have hmul_sq_ne1 : ∀ q : G, q ∈ Q → (q * g) ^ 2 ≠ 1 := fun q hq h1 ↦ by
    have hnotC : q * g ∉ C := fun hm ↦ hg_notC (by
      simpa [mul_assoc] using C.mul_mem (C.inv_mem (hQ_le_C hq)) hm)
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [hord4_notC (q * g) hnotC] at hd; exact absurd hd (by decide)
  have hgu_cases := hord4_Q (g * u * g⁻¹) (hQ_norm.conj_mem u uQ.2 g)
    ((MulAut.conj g).orderOf_eq u ▸ hu4)
  have hgu2 : g * u ^ 2 * g⁻¹ = u ^ 2 := by
    rw [← conj_sq]
    rcases hgu_cases with h | h | h | h <;> rw [h]
    · exact hQ_eq (uQ⁻¹ ^ 2) (uQ ^ 2) (by simp only [map_pow, map_inv, huQ_eq]; decide)
    · exact hQ_eq ((uQ * zQ) ^ 2) (uQ ^ 2)
        (by simp only [map_pow, map_mul, huQ_eq, hzQ_eq]; decide)
    · exact hQ_eq ((uQ⁻¹ * zQ) ^ 2) (uQ ^ 2)
        (by simp only [map_pow, map_mul, map_inv, huQ_eq, hzQ_eq]; decide)
  have hgz : g * z * g⁻¹ = z := by
    have hgz_inv : Group.IsInvolution (g * z * g⁻¹) :=
      ⟨by rw [conj_sq, hz_inv.sq_eq_one, mul_one, mul_inv_cancel],
       fun h1 ↦ hz_inv.ne_one ((MulAut.conj g).injective (h1.trans (map_one _).symm))⟩
    rcases hinv_cases (g * z * g⁻¹) hgz_inv with h | h | h
    · exact False.elim (hzu2 ((MulAut.conj g).injective (h.trans hgu2.symm)))
    · exact h
    · exfalso
      have hg2_fix : g * g ^ 2 * g⁻¹ = g ^ 2 := by group
      have hg2_eq_u2 : g ^ 2 = u ^ 2 := by
        rcases hg2_cases with h2 | h2 | h2
        · exact h2
        · rw [h2, h] at hg2_fix
          exact False.elim (hu2_inv.ne_one (mul_eq_right.mp hg2_fix))
        · have hconj_prod : g * (u ^ 2 * z) * g⁻¹ = z := by
            calc g * (u ^ 2 * z) * g⁻¹ = (g * u ^ 2 * g⁻¹) * (g * z * g⁻¹) := by group
              _ = u ^ 2 * (u ^ 2 * z) := by rw [hgu2, h]
              _ = z := hQ_eq (uQ ^ 2 * (uQ ^ 2 * zQ)) zQ
                  (by simp only [map_mul, map_pow, huQ_eq, hzQ_eq]; decide)
          rw [h2, hconj_prod] at hg2_fix
          exact False.elim (hu2_inv.ne_one (mul_eq_right.mp hg2_fix.symm))
      refine hmul_sq_ne1 z zQ.2 ?_
      rw [mul_sq_eq, h, hg2_eq_u2]
      exact hQ_eq (zQ * (uQ ^ 2 * zQ) * uQ ^ 2) 1
        (by simp only [map_mul, map_pow, map_one, huQ_eq, hzQ_eq]; decide)
  rcases hgu_cases with hgu | hgu | hgu | hgu
  · left
    have hg2_ne : g ^ 2 ≠ u ^ 2 := fun h2 ↦ hmul_sq_ne1 u uQ.2 <| by
      rw [mul_sq_eq, hgu, h2]
      exact hQ_eq (uQ * uQ * uQ ^ 2) 1 (by simp only [map_mul, map_pow, map_one, huQ_eq]; decide)
    exact subcase_A_zmod4_prod_z3SemidirectZ4 hcardG hc3 hu4 hg4
      (hcenter_of_fix u uQ.2 g hg_notC hgu)
      (Subgroup.mem_centralizer_iff.mp (hQ_le_C hg2_Q) c rfl) hgc hg_notC hg2_ne
  · by_cases hg2_eq : g ^ 2 = u ^ 2
    · right; right; right
      exact subcase_B_zmod2_prod_z3SemidirectQ8 hcardG hc3 hu4 hz2
        (hcenter_of_fix z zQ.2 g hg_notC hgz) hzu2 hcu hgc hgu hg_notC hg2_eq
    · right; right; left
      exact subcase_C_smallGroup48_13 hcardG hc3 hu4 hg4 hcu hgc hgu hg_notC hg2_eq
  · right; left
    have hg2_or : g ^ 2 = u ^ 2 ∨ g ^ 2 = z := by
      rcases hg2_cases with h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr h2
      · exfalso
        refine hmul_sq_ne1 u uQ.2 ?_
        rw [mul_sq_eq, hgu, h2]
        exact hQ_eq (uQ * (uQ * zQ) * (uQ ^ 2 * zQ)) 1
          (by simp only [map_mul, map_pow, map_one, huQ_eq, hzQ_eq]; decide)
    exact subcase_D_smallGroup48_12 hcardG hc3 hu4 hz2 hg4 hcu hcz huz hzu2 hgc hgu hgz hg_notC
      hg2_or
  · right; left
    let u'Q : Q := uQ⁻¹
    let z'Q : Q := uQ ^ 2 * zQ
    let u' : G := u'Q.1
    let z' : G := z'Q.1
    have hu'4 : orderOf u' = 4 := (orderOf_inv u).trans hu4
    have hu'2 : u' ^ 2 = u ^ 2 :=
      hQ_eq (u'Q ^ 2) (uQ ^ 2) (by simp only [u'Q, map_pow, map_inv, huQ_eq]; decide)
    have hz'_inv : Group.IsInvolution z' :=
      ⟨hQ_eq (z'Q ^ 2) 1 (by simp only [z'Q, map_pow, map_mul, map_one, huQ_eq, hzQ_eq]; decide),
       fun h1 ↦ absurd (congrArg eQ (Subtype.ext h1 : z'Q = 1))
         (by simp only [z'Q, map_mul, map_pow, map_one, huQ_eq, hzQ_eq]; decide)⟩
    have hz'2 : orderOf z' = 2 := Group.isInvolution_iff_orderOf_eq_two.mp hz'_inv
    have hzu'2 : z' ≠ u' ^ 2 := fun h ↦
      absurd (congrArg eQ (Subtype.ext h : z'Q = u'Q ^ 2))
        (by simp only [z'Q, u'Q, map_mul, map_pow, map_inv, huQ_eq, hzQ_eq]; decide)
    have hgu' : g * u' * g⁻¹ = u' * z' := by
      have h1 : g * u⁻¹ * g⁻¹ = (u⁻¹ * z)⁻¹ := by
        calc g * u⁻¹ * g⁻¹ = (g * u * g⁻¹)⁻¹ := by group
          _ = (u⁻¹ * z)⁻¹ := by rw [hgu]
      exact h1.trans (hQ_eq ((uQ⁻¹ * zQ)⁻¹) (u'Q * z'Q)
        (by simp only [u'Q, z'Q, map_mul, map_pow, map_inv, huQ_eq, hzQ_eq]; decide))
    have hgz' : g * z' * g⁻¹ = z' := by
      calc g * (u ^ 2 * z) * g⁻¹ = (g * u ^ 2 * g⁻¹) * (g * z * g⁻¹) := by group
        _ = u ^ 2 * z := by rw [hgu2, hgz]
    have hg2_or' : g ^ 2 = u' ^ 2 ∨ g ^ 2 = z' := by
      rcases hg2_cases with h2 | h2 | h2
      · exact Or.inl (h2.trans hu'2.symm)
      · exfalso
        refine hmul_sq_ne1 u' u'Q.2 ?_
        rw [mul_sq_eq, hgu', h2]
        exact hQ_eq (u'Q * (u'Q * z'Q) * zQ) 1
          (by simp only [u'Q, z'Q, map_mul, map_pow, map_inv, map_one, huQ_eq, hzQ_eq]; decide)
      · exact Or.inr h2
    exact subcase_D_smallGroup48_12 hcardG hc3 hu'4 hz'2 hg4 hcu.inv_right
      ((hcu.pow_right 2).mul_right hcz) (hQ_comm u' u'Q.2 z' z'Q.2) hzu'2 hgc hgu' hgz'
      hg_notC hg2_or'

end Order48Classification

/-! ### 5. Main Classification Theorems (`lemma7_of_cyclicSubgroupCount` and `lemma7`) -/

section MainClassification

/-- Count-form classification for `PropertyP2` with $n_{12}(G) = 2$: if a finite group $G$
satisfies `PropertyP2 G` and $n_{12}(G) = 2$, then every prime divisor of $|G|$ lies in $\{2, 3\}$
and $G$ is isomorphic to one of $\mathbb{Z}_{12} \times \mathbb{Z}_2$,
$\mathbb{Z}_4 \times (\mathbb{Z}_3 \rtimes \mathbb{Z}_4)$, `SmallGroup48_12`, `SmallGroup48_13`,
or $\mathbb{Z}_2 \times (\mathbb{Z}_3 \rtimes Q_8)$. -/
theorem lemma7_of_cyclicSubgroupCount {G : Type*} [Group G] [Finite G]
    (hP2 : PropertyP2 G) (hc12 : Group.cyclicSubgroupCount G 12 = 2) :
    (∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3) ∧
      (Nonempty (G ≃* Multiplicative (ZMod 12) × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 4) × Z3SemidirectZ4) ∨
        Nonempty (G ≃* SmallGroup48_12) ∨
        Nonempty (G ≃* SmallGroup48_13) ∨
        Nonempty (G ≃* Multiplicative (ZMod 2) × Z3SemidirectQ8)) := by
  refine ⟨prime_two_or_three_of_propertyP2 hP2 hc12, ?_⟩
  obtain ⟨c, hc3, hnorm_c, hc3_cnt, hall3⟩ := unique_order_three_of_propertyP2 hc12
  obtain ⟨a, ha2, hcardG⟩ := natCard_eq_two_pow_mul_three hP2 hc12 hc3_cnt
  obtain ⟨_, hCidx⟩ := centralizer_order_three_normal_and_index hc3 hnorm_c
  obtain ⟨Q, hQ_norm, hQ_mem, hQ8, hinvQ3, ⟨eQ⟩, ⟨eC⟩⟩ :=
    centralizer_sylow_two_structure hP2 hc12 hc3 hnorm_c hall3 ha2 hcardG
  rcases hCidx with hidx1 | hidx2
  · exact Or.inl (nonempty_mulEquiv_zmod12_prod_zmod2_of_index_one hidx1 eQ eC)
  · exact Or.inr (order48_of_index_two hP2 hc12 hc3 hnorm_c hall3 hidx2 hQ_norm hQ_mem hQ8
      hinvQ3 eQ eC)

/-- Classification for `PropertyP2` with two distinct cyclic subgroups of order $12$: if a
finite group $G$ satisfies `PropertyP2 G` and possesses two distinct cyclic subgroups $K_1 \neq K_2$
of order $12$, then every prime divisor of $|G|$ lies in $\{2, 3\}$ and $G$ is isomorphic to one of
$\mathbb{Z}_{12} \times \mathbb{Z}_2$,
$\mathbb{Z}_4 \times (\mathbb{Z}_3 \rtimes \mathbb{Z}_4)$, `SmallGroup48_12`, `SmallGroup48_13`,
or $\mathbb{Z}_2 \times (\mathbb{Z}_3 \rtimes Q_8)$. -/
theorem lemma7 {G : Type*} [Group G] [Finite G] (hP2 : PropertyP2 G)
    {K₁ K₂ : Subgroup G} (hne : K₁ ≠ K₂)
    (hK₁ : IsCyclic K₁ ∧ Nat.card K₁ = 12)
    (hK₂ : IsCyclic K₂ ∧ Nat.card K₂ = 12) :
    (∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3) ∧
      (Nonempty (G ≃* Multiplicative (ZMod 12) × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 4) × Z3SemidirectZ4) ∨
        Nonempty (G ≃* SmallGroup48_12) ∨
        Nonempty (G ≃* SmallGroup48_13) ∨
        Nonempty (G ≃* Multiplicative (ZMod 2) × Z3SemidirectQ8)) := by
  have : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  have : Finite {H : Subgroup G // IsCyclic H ∧ Nat.card H = 12} := Subtype.finite
  let f : Bool → {H : Subgroup G // IsCyclic H ∧ Nat.card H = 12} :=
    fun b ↦ if b then ⟨K₁, hK₁⟩ else ⟨K₂, hK₂⟩
  have hf_inj : Function.Injective f := by
    rintro (_ | _) (_ | _) h <;> simp only [f, Bool.false_eq_true, ↓reduceIte, Subtype.mk.injEq]
      at h <;> first | rfl | exact absurd h hne.symm | exact absurd h hne
  have h2le : 2 ≤ Group.cyclicSubgroupCount G 12 := by
    rw [Group.cyclicSubgroupCount_def]
    simpa using Nat.card_le_card_of_injective f hf_inj
  have hsum := hP2.2.1
  exact lemma7_of_cyclicSubgroupCount hP2 (by omega)

end MainClassification

end Papers.arxiv_2506_21163

end
