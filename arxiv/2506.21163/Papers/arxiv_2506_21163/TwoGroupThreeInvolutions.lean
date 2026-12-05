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

import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.NormalAbelian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2506_21163.TwoGroupUniqueInv

/-!
# Order Upper Bound for Finite $2$-Groups with at Most Three Involutions

This module proves that no finite $2$-group $G$ of order $2^a$ with $a \ge 6$ can
simultaneously satisfy $\mathcal{O}_2(G) \le 3$, $1 \le n_8(G) \le 2$, and
$\forall x \in G,\ \mathrm{ord}(x) \neq 16$ (`not_card_two_pow_ge_64_of_numInvolutions_le_three`).
This eliminates all $2$-groups of order $\ge 64$ in Section 3.2 of Chhajer,
Hatui, and Sharma (*Finite groups with nearly half as many cyclic subgroups as elements*,
`arXiv:2506.21163v2`).

## Main declarations

* `Papers.arxiv_2506_21163.not_card_two_pow_ge_64_of_numInvolutions_le_three`

## Source correspondence

Citing `Classification.tex` (`arXiv:2506.21163v2`):
* Section 3.2 (`\label{lemma6}`, lines 497–504):
  `not_card_two_pow_ge_64_of_numInvolutions_le_three`.
-/

public section

namespace Papers.arxiv_2506_21163

open Subgroup

private lemma exists_order_16_of_sixteen_le {G : Type*} [Group G] (hG : IsPGroup 2 G)
    {x : G} (hx : 16 ≤ orderOf x) : ∃ y : G, orderOf y = 16 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hG) x
  have hk4 : 4 ≤ k := by
    rw [hk] at hx
    by_contra hlt
    have hle : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    omega
  refine ⟨x ^ (2 ^ (k - 4)), ?_⟩
  rw [orderOf_pow' x (by positivity), hk, Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega)),
    Nat.pow_div (by omega) (by decide), show k - (k - 4) = 4 by omega]

private lemma orderOf_eq_four_of_notMem {G : Type*} [Group G] (hG : IsPGroup 2 G)
    {L : Subgroup G} (hinvL : ∀ x : G, Group.IsInvolution x → x ∈ L)
    (hall8 : ∀ x : G, orderOf x = 8 → x ∈ L) (h16 : ∀ x : G, orderOf x ≠ 16)
    {w : G} (hw : w ∉ L) : orderOf w = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hG) w
  have hk0 : k ≠ 0 := fun h0 ↦ hw (by
    rw [h0, pow_zero] at hk
    rw [orderOf_eq_one_iff.mp hk]
    exact L.one_mem)
  have hk1 : k ≠ 1 := fun h1 ↦
    hw (hinvL w (Group.isInvolution_iff_orderOf_eq_two.mpr (by simpa [h1] using hk)))
  have hk3 : k ≠ 3 := fun h3 ↦ hw (hall8 w (by simpa [h3] using hk))
  have hk4 : ¬ 4 ≤ k := fun h4 ↦
    let ⟨y, hy⟩ := exists_order_16_of_sixteen_le hG
      (by rw [hk]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) h4)
    h16 y hy
  have hk2 : k = 2 := by omega
  rw [hk, hk2]
  decide

private lemma orderOf_eq_eight_of_pow_eight_of_pow_four_ne {G : Type*} [Group G]
    {x : G} (h8 : x ^ 8 = 1) (h4 : x ^ 4 ≠ 1) : orderOf x = 8 := by
  have hdvd : orderOf x ∣ 8 := orderOf_dvd_of_pow_eq_one h8
  have hndvd : ¬ orderOf x ∣ 4 := fun h ↦ h4 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hle : orderOf x ≤ 8 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf x <;> simp_all

private lemma notMem_of_conj_a0_eq {G : Type*} [Group G] (hG : IsPGroup 2 G)
    {L : Subgroup G} (hLcomm : IsMulCommutative L)
    (hinvL : ∀ x : G, Group.IsInvolution x → x ∈ L)
    (hall8 : ∀ x : G, orderOf x = 8 → x ∈ L) (h16 : ∀ x : G, orderOf x ≠ 16)
    {a₀ z₀ : G} (ha₀L : a₀ ∈ L) (ha₀_ord : orderOf a₀ = 8)
    (hz₀L : z₀ ∈ L) (hz₀_sq : z₀ ^ 2 = 1)
    {w : G} (hw : w ∉ L) {u δ : ℕ}
    (hu : (δ = 0 ∨ δ = 1) ∧ (u = 1 ∨ u = 5))
    (hconj : w * a₀ * w⁻¹ = a₀ ^ u * z₀ ^ δ) : False := by
  have hw_ord := orderOf_eq_four_of_notMem hG hinvL hall8 h16 hw
  have hw2_sq : (w ^ 2) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * 2 = 4 by decide, ← hw_ord, pow_orderOf_eq_one]
  have hw2L : w ^ 2 ∈ L := by
    by_cases h1 : w ^ 2 = 1
    · rw [h1]; exact L.one_mem
    · exact hinvL (w ^ 2) ⟨hw2_sq, h1⟩
  have hzw_comm : Commute (a₀ ^ (1 + u)) (z₀ ^ δ * w ^ 2) :=
    show a₀ ^ (1 + u) * (z₀ ^ δ * w ^ 2) = z₀ ^ δ * w ^ 2 * a₀ ^ (1 + u) from
      congrArg Subtype.val
        (hLcomm.is_comm.comm ((⟨a₀, ha₀L⟩ : L) ^ (1 + u)) ((⟨z₀, hz₀L⟩ : L) ^ δ * ⟨w ^ 2, hw2L⟩))
  have hzw_sq : (z₀ ^ δ * w ^ 2) ^ 2 = 1 := by
    have hcomm_zw : Commute (z₀ ^ δ) (w ^ 2) :=
      show z₀ ^ δ * w ^ 2 = w ^ 2 * z₀ ^ δ from
        congrArg Subtype.val (hLcomm.is_comm.comm ((⟨z₀, hz₀L⟩ : L) ^ δ) ⟨w ^ 2, hw2L⟩)
    rw [hcomm_zw.mul_pow, ← pow_mul, mul_comm δ 2, pow_mul, hz₀_sq, one_pow, hw2_sq, one_mul]
  have haw2 : (a₀ * w) ^ 2 = a₀ ^ (1 + u) * (z₀ ^ δ * w ^ 2) := by
    calc (a₀ * w) ^ 2 = a₀ * (w * a₀ * w⁻¹) * w ^ 2 := by rw [sq]; group
      _ = a₀ * (a₀ ^ u * z₀ ^ δ) * w ^ 2 := by rw [hconj]
      _ = a₀ ^ (1 + u) * (z₀ ^ δ * w ^ 2) := by rw [pow_add, pow_one]; group
  have ha8 : a₀ ^ 8 = 1 := ha₀_ord ▸ pow_orderOf_eq_one a₀
  have ha4_ne : a₀ ^ 4 ≠ 1 := fun h4 ↦ by
    have hdvd := orderOf_dvd_of_pow_eq_one h4
    rw [ha₀_ord] at hdvd
    omega
  have haw4 : (a₀ * w) ^ 4 = a₀ ^ 4 := by
    calc (a₀ * w) ^ 4 = ((a₀ * w) ^ 2) ^ 2 := by rw [← pow_mul]
      _ = (a₀ ^ (1 + u)) ^ 2 * (z₀ ^ δ * w ^ 2) ^ 2 := by rw [haw2, hzw_comm.mul_pow]
      _ = a₀ ^ (2 * (1 + u)) := by rw [hzw_sq, mul_one, ← pow_mul, mul_comm (1 + u) 2]
      _ = a₀ ^ 4 := by
        rcases hu.2 with rfl | rfl
        · rfl
        · calc a₀ ^ (2 * (1 + 5)) = a₀ ^ 8 * a₀ ^ 4 := by rw [← pow_add]
            _ = a₀ ^ 4 := by rw [ha8, one_mul]
  have haw4_ne : (a₀ * w) ^ 4 ≠ 1 := haw4 ▸ ha4_ne
  have haw8 : (a₀ * w) ^ 8 = 1 := by
    rw [show 8 = 4 * 2 by decide, pow_mul, haw4, ← pow_mul, ha8]
  have haw_ord : orderOf (a₀ * w) = 8 := orderOf_eq_eight_of_pow_eight_of_pow_four_ne haw8 haw4_ne
  exact hw (by simpa [mul_assoc] using L.mul_mem (L.inv_mem ha₀L) (hall8 (a₀ * w) haw_ord))

private lemma normalizer_index_le_of_cyclicSubgroupCount_le {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) (hK : IsCyclic K) {d : ℕ} (hKd : Nat.card K = d) :
    (Subgroup.normalizer (K : Set G)).index ≤ Group.cyclicSubgroupCount G d := by
  classical
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  have : Finite {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} := Subtype.finite
  let φ : G → {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} := fun g ↦
    ⟨K.map (MulAut.conj g).toMonoidHom,
      isCyclic_of_surjective (hH := hK) _
        (Subgroup.equivMapOfInjective K _ (MulAut.conj g).injective).surjective,
      (Subgroup.card_map_of_injective (MulAut.conj g).injective).trans hKd⟩
  have hwel : ∀ g₁ g₂ : G, g₁⁻¹ * g₂ ∈ Subgroup.normalizer (K : Set G) → φ g₁ = φ g₂ := by
    intro g₁ g₂ hq
    apply Subtype.ext
    ext x
    simp only [φ, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(g₁⁻¹ * g₂)⁻¹ * y * (g₁⁻¹ * g₂), ?_, by group⟩
      simpa only [inv_inv] using
        (Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer (K : Set G)).inv_mem hq) y).mp hy
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(g₁⁻¹ * g₂) * y * (g₁⁻¹ * g₂)⁻¹,
        (Subgroup.mem_normalizer_iff.mp hq y).mp hy, by group⟩
  let ψ : (G ⧸ Subgroup.normalizer (K : Set G)) →
      {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} :=
    Quotient.lift φ fun g₁ g₂ hq ↦ hwel g₁ g₂ (QuotientGroup.leftRel_apply.mp hq)
  have hψ_inj : Function.Injective ψ := by
    intro q₁ q₂ hq
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    rw [QuotientGroup.eq, Subgroup.mem_normalizer_iff]
    have hmap : K.map (MulAut.conj g₁).toMonoidHom = K.map (MulAut.conj g₂).toMonoidHom :=
      congrArg Subtype.val hq
    intro y
    have hy_iff : (g₁⁻¹ * g₂) * y * (g₁⁻¹ * g₂)⁻¹ ∈ K ↔
        g₂ * y * g₂⁻¹ ∈ K.map (MulAut.conj g₁).toMonoidHom := by
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      refine ⟨fun hy ↦ ⟨(g₁⁻¹ * g₂) * y * (g₁⁻¹ * g₂)⁻¹, hy, by group⟩, fun ⟨z, hz, hz_eq⟩ ↦ ?_⟩
      have hzeq : z = (g₁⁻¹ * g₂) * y * (g₁⁻¹ * g₂)⁻¹ :=
        calc z = g₁⁻¹ * (g₁ * z * g₁⁻¹) * g₁ := by group
          _ = g₁⁻¹ * (g₂ * y * g₂⁻¹) * g₁ := by rw [hz_eq]
          _ = (g₁⁻¹ * g₂) * y * (g₁⁻¹ * g₂)⁻¹ := by group
      rwa [← hzeq]
    have hy_iff2 : y ∈ K ↔ g₂ * y * g₂⁻¹ ∈ K.map (MulAut.conj g₂).toMonoidHom := by
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      refine ⟨fun hy ↦ ⟨y, hy, rfl⟩, fun ⟨z, hz, hz_eq⟩ ↦ ?_⟩
      have hzeq : z = y :=
        calc z = g₂⁻¹ * (g₂ * z * g₂⁻¹) * g₂ := by group
          _ = g₂⁻¹ * (g₂ * y * g₂⁻¹) * g₂ := by rw [hz_eq]
          _ = y := by group
      rwa [← hzeq]
    rw [hy_iff2, ← hmap, ← hy_iff]
  rw [Subgroup.index_eq_card, Group.cyclicSubgroupCount_def]
  exact Nat.card_le_card_of_injective ψ hψ_inj

private lemma centralizer_le_normalizer {G : Type*} [Group G] (K : Subgroup G) :
    Subgroup.centralizer (K : Set G) ≤ Subgroup.normalizer (K : Set G) := fun g hg ↦
  (Subgroup.mem_normalizer_iff).mpr fun n ↦
    ⟨fun hn ↦ by
      rw [← (Subgroup.mem_centralizer_iff.mp hg) n hn, mul_inv_cancel_right]
      exact hn,
    fun hgn ↦ by
      have h1 := (Subgroup.mem_centralizer_iff.mp
        ((Subgroup.centralizer (K : Set G)).inv_mem hg)) (g * n * g⁻¹) hgn
      have h2 : g * n * g⁻¹ = n := by simpa [mul_assoc] using congrArg (· * g) h1
      rw [← h2]
      exact hgn⟩

private lemma sixteen_le_natCard_centralizer_of_card_ge_64
    {G : Type*} [Group G] [Finite G] {a : ℕ} (ha : 6 ≤ a) (hcard : Nat.card G = 2 ^ a)
    (hinv : Group.numInvolutions G ≤ 3) (hc8_le : Group.cyclicSubgroupCount G 8 ≤ 2)
    {K₁ : Subgroup G} (hK₁ : IsCyclic K₁) (hK₁8 : Nat.card K₁ = 8) :
    16 ≤ Nat.card (Subgroup.centralizer (K₁ : Set G)) := by
  classical
  let N := Subgroup.normalizer (K₁ : Set G)
  let C := Subgroup.centralizer (K₁ : Set G)
  have hCN : C ≤ N := centralizer_le_normalizer K₁
  have hNidx : N.index ≤ 2 :=
    (normalizer_index_le_of_cyclicSubgroupCount_le K₁ hK₁ hK₁8).trans hc8_le
  let conjAut : N →* MulAut K₁ :=
    { toFun := fun g ↦
        { toFun := fun x ↦ ⟨g.1 * x.1 * g.1⁻¹, (Subgroup.mem_normalizer_iff.mp g.2 x.1).mp x.2⟩
          invFun := fun x ↦ ⟨g.1⁻¹ * x.1 * g.1, by
            simpa only [inv_inv] using (Subgroup.mem_normalizer_iff.mp (N.inv_mem g.2) x.1).mp x.2⟩
          left_inv := fun x ↦ Subtype.ext (by group)
          right_inv := fun x ↦ Subtype.ext (by group)
          map_mul' := fun x y ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
      map_one' := by ext x; simp
      map_mul' := fun g h ↦ by ext x; simp [mul_assoc] }
  have hker : conjAut.ker = C.subgroupOf N := by
    ext ⟨g, hg⟩
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, DFunLike.ext_iff, Subtype.ext_iff]
    refine ⟨fun h x hx ↦ ?_, fun h x ↦ ?_⟩
    · have h1 : g * x * g⁻¹ = x := h ⟨x, hx⟩
      exact (mul_inv_eq_iff_eq_mul.mp h1).symm
    · change g * x.1 * g⁻¹ = x.1
      exact mul_inv_eq_iff_eq_mul.mpr (h x.1 x.2).symm
  let eQ : (N ⧸ C.subgroupOf N) ≃* conjAut.range :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivRange conjAut)
  have hq_dvd : Nat.card (N ⧸ C.subgroupOf N) ∣ 4 := by
    have hdvd := conjAut.range.card_subgroup_dvd_card
    rw [← Nat.card_congr eQ.toEquiv, IsCyclic.card_mulAut, hK₁8] at hdvd
    exact hdvd
  have hK₁C : K₁ ≤ C := Subgroup.le_centralizer_iff.mpr fun x hx y hy ↦
    (congrArg Subtype.val (hK₁.isMulCommutative.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)).symm
  by_contra hlt16
  have hC_dvd_G : Nat.card C ∣ 2 ^ a := hcard ▸ C.card_subgroup_dvd_card
  obtain ⟨k, _, hkC⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hC_dvd_G
  have h8_dvd_C : 8 ∣ Nat.card C := hK₁8 ▸ Subgroup.card_dvd_of_le hK₁C
  have hk3 : k = 3 := by
    rw [hkC] at h8_dvd_C hlt16
    have hk_ge : 3 ≤ k :=
      (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp ((show 8 = 2 ^ 3 by decide) ▸ h8_dvd_C)
    have hk_lt : k < 4 := by
      by_contra h4
      have h16_le : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      omega
    omega
  have hC8 : Nat.card C = 8 := by rw [hkC, hk3]; decide
  have hC_eq : K₁ = C := Subgroup.eq_of_le_of_card_ge hK₁C (by rw [hC8, hK₁8])
  have hmul_NC : Nat.card C * Nat.card (N ⧸ C.subgroupOf N) = Nat.card N := by
    have h1 := (C.subgroupOf N).card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCN).toEquiv, Subgroup.index_eq_card] at h1
    exact h1
  have hmul_GN : Nat.card N * N.index = Nat.card G := N.card_mul_index
  have hq_le : Nat.card (N ⧸ C.subgroupOf N) ≤ 4 := Nat.le_of_dvd (by decide) hq_dvd
  have hN_le : Nat.card N ≤ 32 := by rw [← hmul_NC, hC8]; exact Nat.mul_le_mul_left 8 hq_le
  have hG_le : Nat.card G ≤ 64 := by rw [← hmul_GN]; exact Nat.mul_le_mul hN_le hNidx
  have ha6 : a = 6 := by
    have h64_le : 2 ^ 6 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
    have h64_eq : 2 ^ a = 64 := by omega
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) (h64_eq.trans (by decide : 64 = 2 ^ 6))
  have hN32 : Nat.card N = 32 := by
    have h64 : Nat.card G = 64 := by rw [hcard, ha6]; decide
    rw [h64] at hmul_GN
    nlinarith
  have hq4 : Nat.card (N ⧸ C.subgroupOf N) = 4 := by
    rw [hC8, hN32] at hmul_NC
    omega
  have hrange_top : conjAut.range = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [← Nat.card_congr eQ.toEquiv, hq4, IsCyclic.card_mulAut, hK₁8]
    decide
  let eZ : Multiplicative (ZMod 8) ≃* K₁ :=
    (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hK₁8).toAddEquiv).symm.trans
      (zmodCyclicMulEquiv hK₁)
  let u : K₁ := eZ (Multiplicative.ofAdd 1)
  have hu_ord : orderOf (u : G) = 8 := by
    rw [Subgroup.orderOf_coe, eZ.orderOf_eq, orderOf_eq_iff (by decide)]
    refine ⟨by apply Multiplicative.toAdd.injective; change (8 : ℕ) • (1 : ZMod 8) = 0; decide,
      fun m hm8 hm0 hpow ↦ ?_⟩
    have h0 : (m : ZMod 8) = 0 := by simpa using congrArg Multiplicative.toAdd hpow
    have hle := Nat.le_of_dvd hm0 ((ZMod.natCast_eq_zero_iff m 8).mp h0)
    omega
  let α₀ : MulAut (Multiplicative (ZMod 8)) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (3 * Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd (3 * Multiplicative.toAdd x)
      left_inv := fun x ↦ Multiplicative.toAdd.injective (by
        simp only [toAdd_ofAdd]
        have h33 : (3 : ZMod 8) * 3 = 1 := by decide
        rw [← mul_assoc, h33, one_mul])
      right_inv := fun x ↦ Multiplicative.toAdd.injective (by
        simp only [toAdd_ofAdd]
        have h33 : (3 : ZMod 8) * 3 = 1 := by decide
        rw [← mul_assoc, h33, one_mul])
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective (by simp [mul_add]) }
  let α : MulAut K₁ :=
    { toFun := fun x ↦ eZ (α₀ (eZ.symm x))
      invFun := fun x ↦ eZ (α₀.symm (eZ.symm x))
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp
      map_mul' := fun x y ↦ by simp }
  obtain ⟨g, hg⟩ : α ∈ conjAut.range := hrange_top ▸ Subgroup.mem_top α
  have hgu : (g.1 : G) * (u : G) * (g.1 : G)⁻¹ = (u : G) ^ (3 : ℤ) := by
    have h1 := congrArg (fun φ : MulAut K₁ ↦ (φ u : G)) hg
    have hαu : (α u : G) = (u : G) ^ 3 := by
      have hα₀ : α₀ (Multiplicative.ofAdd 1) = (Multiplicative.ofAdd (1 : ZMod 8)) ^ 3 :=
        Multiplicative.toAdd.injective (by simp [α₀])
      have h2 : α u = eZ (α₀ (eZ.symm u)) := rfl
      rw [h2, eZ.symm_apply_apply, hα₀, map_pow]
      rfl
    exact h1.trans (hαu.trans (zpow_natCast (u : G) 3).symm)
  have hg2_mem : (g.1 : G) ^ 2 ∈ Subgroup.zpowers (u : G) := by
    have hg2_ker : g ^ 2 ∈ conjAut.ker := by
      rw [MonoidHom.mem_ker, map_pow, hg]
      ext x
      change (eZ (α₀ (eZ.symm (eZ (α₀ (eZ.symm x))))) : G) = x.1
      rw [eZ.symm_apply_apply]
      have hα2 : α₀ (α₀ (eZ.symm x)) = eZ.symm x := Multiplicative.toAdd.injective (by
        change 3 * (3 * Multiplicative.toAdd (eZ.symm x)) = Multiplicative.toAdd (eZ.symm x)
        have h33 : (3 : ZMod 8) * 3 = 1 := by decide
        rw [← mul_assoc, h33, one_mul])
      rw [hα2, eZ.apply_symm_apply]
    rw [hker, Subgroup.mem_subgroupOf, ← hC_eq] at hg2_ker
    have hx_pow : ∀ x : K₁, x ∈ Subgroup.zpowers u := fun x ↦ by
      refine Subgroup.mem_zpowers_iff.mpr ⟨((Multiplicative.toAdd (eZ.symm x)).val : ℤ), ?_⟩
      rw [zpow_natCast, ← map_pow]
      apply eZ.symm.injective
      rw [eZ.symm_apply_apply]
      apply Multiplicative.toAdd.injective
      simp
    obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp (hx_pow ⟨_, hg2_ker⟩)
    exact Subgroup.mem_zpowers_iff.mpr ⟨s, congrArg Subtype.val hs⟩
  obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp hg2_mem
  have hs_dvd : (4 : ℤ) ∣ s := by
    have hcomm_g2 : (g.1 : G) * (u : G) ^ s * (g.1 : G)⁻¹ = (u : G) ^ s := by rw [hs]; group
    have hpow3 : (u : G) ^ (3 * s) = (u : G) ^ s := by
      rw [zpow_mul, ← hgu, conj_zpow, hcomm_g2]
    have h1 : (u : G) ^ (2 * s) = 1 := by
      have h2s : 2 * s = 3 * s - s := by ring
      rw [h2s, zpow_sub, hpow3, mul_inv_cancel]
    have hdvd : (8 : ℤ) ∣ 2 * s := by
      simpa [hu_ord] using orderOf_dvd_iff_zpow_eq_one.mpr h1
    omega
  obtain ⟨t, rfl⟩ := hs_dvd
  have hu8 : (u : G) ^ 8 = 1 := hu_ord ▸ pow_orderOf_eq_one (u : G)
  have hg2_cases : (g.1 : G) ^ 2 = 1 ∨ (g.1 : G) ^ 2 = (u : G) ^ 4 := by
    have hu4_z2 : ((u : G) ^ (4 : ℤ)) ^ (2 : ℤ) = 1 := by
      rw [← zpow_mul]
      exact_mod_cast hu8
    rw [← hs, zpow_mul]
    rcases Int.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [← two_mul, zpow_mul, hu4_z2, one_zpow]
    · right; rw [zpow_add, zpow_mul, hu4_z2, one_zpow, one_mul, zpow_one]; exact zpow_natCast _ 4
  let h : G := if (g.1 : G) ^ 2 = 1 then g.1 else (u : G) * g.1
  have hgu_nat : (g.1 : G) * (u : G) * (g.1 : G)⁻¹ = (u : G) ^ 3 :=
    hgu.trans (zpow_natCast (u : G) 3)
  have hh_sq : h ^ 2 = 1 := by
    dsimp only [h]
    split_ifs with hg2
    · exact hg2
    · have hg4 : (g.1 : G) ^ 2 = (u : G) ^ 4 := hg2_cases.resolve_left hg2
      calc ((u : G) * g.1) ^ 2 = (u : G) * ((g.1 : G) * (u : G) * (g.1 : G)⁻¹) * (g.1 : G) ^ 2 := by
            rw [sq]; group
        _ = (u : G) * (u : G) ^ 3 * (u : G) ^ 4 := by rw [hgu_nat, hg4]
        _ = (u : G) ^ 8 := by rw [mul_assoc, ← pow_add, ← pow_succ']
        _ = 1 := hu8
  have hhu : h * (u : G) * h⁻¹ = (u : G) ^ 3 := by
    dsimp only [h]
    split_ifs with hg2
    · exact hgu_nat
    · calc ((u : G) * g.1) * (u : G) * ((u : G) * g.1)⁻¹
          = (u : G) * ((g.1 : G) * (u : G) * (g.1 : G)⁻¹) * (u : G)⁻¹ := by group
        _ = (u : G) * (u : G) ^ 3 * (u : G)⁻¹ := by rw [hgu_nat]
        _ = (u : G) ^ 3 := by group
  have hh_notMem : h ∉ Subgroup.zpowers (u : G) := by
    rintro ⟨m, hm⟩
    have hcomm : h * (u : G) = (u : G) * h := by
      rw [← hm]
      exact ((Commute.refl (u : G)).zpow_left m).eq
    have hu3 : (u : G) ^ 3 = (u : G) := by rw [← hhu, hcomm, mul_inv_cancel_right]
    have hu2 : (u : G) ^ 2 = 1 := by
      calc (u : G) ^ 2 = (u : G) ^ 3 * (u : G)⁻¹ := by rw [pow_succ]; group
        _ = 1 := by rw [hu3, mul_inv_cancel]
    have hdvd := orderOf_dvd_of_pow_eq_one hu2
    rw [hu_ord] at hdvd
    omega
  have hinv_j : ∀ j : Fin 4, Group.IsInvolution ((u : G) ^ (2 * j.1) * h) := fun j ↦ by
    refine ⟨?_, fun h1 ↦ hh_notMem ?_⟩
    · have hconj_pow : h * (u : G) ^ (2 * j.1) * h⁻¹ = (u : G) ^ (6 * j.1) := by
        calc h * (u : G) ^ (2 * j.1) * h⁻¹ = (h * (u : G) * h⁻¹) ^ (2 * j.1) := by
              simpa only [MulAut.conj_apply] using map_pow (MulAut.conj h) (u : G) (2 * j.1)
          _ = (u : G) ^ (6 * j.1) := by rw [hhu, ← pow_mul]; congr 1; ring
      calc ((u : G) ^ (2 * j.1) * h) ^ 2
          = (u : G) ^ (2 * j.1) * (h * (u : G) ^ (2 * j.1) * h⁻¹) * h ^ 2 := by rw [sq]; group
        _ = ((u : G) ^ 8) ^ j.1 := by
            rw [hconj_pow, hh_sq, mul_one, ← pow_add, ← pow_mul]; congr 1; ring
        _ = 1 := by rw [hu8, one_pow]
    · rw [eq_inv_mul_of_mul_eq h1, mul_one]
      exact (Subgroup.zpowers (u : G)).inv_mem (Subgroup.npow_mem_zpowers _ _)
  have hinj : Function.Injective (fun j : Fin 4 ↦
      (⟨(u : G) ^ (2 * j.1) * h, hinv_j j⟩ : {x : G // Group.IsInvolution x})) := by
    intro j₁ j₂ hj
    have heq : (u : G) ^ (2 * j₁.1) = (u : G) ^ (2 * j₂.1) :=
      mul_right_cancel (congrArg Subtype.val hj)
    have hmod : 2 * j₁.1 % 8 = 2 * j₂.1 % 8 := by
      have h1 := pow_eq_pow_iff_modEq.mp heq
      rwa [hu_ord] at h1
    have hj1 : j₁.1 < 4 := j₁.2
    have hj2 : j₂.1 < 4 := j₂.2
    ext
    omega
  have h4le : 4 ≤ Group.numInvolutions G := by
    have : Finite {x : G // Group.IsInvolution x} := Subtype.finite
    rw [Group.numInvolutions_def]
    simpa using Nat.card_le_card_of_injective _ hinj
  omega

private lemma conj_eq_pow_of_mem_zpowers_eight {G : Type*} [Group G]
    {a b y : G} (ha : orderOf a = 8) (hb : orderOf b = 8)
    (hmem : y * a * y⁻¹ ∈ Subgroup.zpowers b) :
    ∃ u : ℕ, (u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7) ∧ y * a * y⁻¹ = b ^ u := by
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hpow : b ^ (m % 8).toNat = y * a * y⁻¹ := by
    rw [← zpow_natCast, ← hm, zpow_eq_zpow_iff_modEq, hb]
    have h0 : 0 ≤ m % 8 := Int.emod_nonneg m (by decide)
    rw [Int.toNat_of_nonneg h0]
    exact Int.mod_modEq m 8
  let u : ℕ := (m % 8).toNat
  have hu_lt : u < 8 := by
    have h1 : m % 8 < 8 := Int.emod_lt_of_pos m (by decide)
    omega
  have hu_eq : y * a * y⁻¹ = b ^ u := hpow.symm
  have hu_ord : orderOf (b ^ u) = 8 := by
    rw [← hu_eq, ← MulAut.conj_apply y a, (MulAut.conj y).orderOf_eq, ha]
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0] at hu_ord
    simp at hu_ord
  have hcop : Nat.Coprime 8 u := by
    rw [orderOf_pow' b hu_ne, hb] at hu_ord
    exact Nat.coprime_iff_gcd_eq_one.mpr ((Nat.div_eq_self.mp hu_ord).resolve_left (by decide))
  have hu_odd : u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7 := by
    have h2 : ¬ 2 ∣ u := fun h2u ↦ by
      have hdvd : 2 ∣ Nat.gcd 8 u := Nat.dvd_gcd (by decide) h2u
      rw [hcop.gcd_eq_one] at hdvd
      omega
    omega
  exact ⟨u, hu_odd, hu_eq⟩

private lemma conj_generator_three_or_seven_of_notMem {G : Type*} [Group G] (hG : IsPGroup 2 G)
    {L : Subgroup G} (hLcomm : IsMulCommutative L)
    (hinvL : ∀ x : G, Group.IsInvolution x → x ∈ L)
    (hall8 : ∀ x : G, orderOf x = 8 → x ∈ L) (h16 : ∀ x : G, orderOf x ≠ 16)
    {a₁ z₁ : G} (ha₁L : a₁ ∈ L) (ha₁_ord : orderOf a₁ = 8)
    (hz₁L : z₁ ∈ L) (hz₁_sq : z₁ ^ 2 = 1)
    {y : G} (hyN : y ∈ Subgroup.normalizer (Subgroup.zpowers a₁ : Set G)) (hyL : y ∉ L) :
    ∃ u : ℕ, (u = 3 ∨ u = 7) ∧ y * a₁ * y⁻¹ = a₁ ^ u := by
  have hmem : y * a₁ * y⁻¹ ∈ Subgroup.zpowers a₁ :=
    (Subgroup.mem_normalizer_iff.mp hyN a₁).mp (Subgroup.mem_zpowers a₁)
  obtain ⟨u, hu_odd, hconj⟩ := conj_eq_pow_of_mem_zpowers_eight ha₁_ord ha₁_ord hmem
  rcases hu_odd with rfl | rfl | rfl | rfl
  · exact False.elim (notMem_of_conj_a0_eq hG hLcomm hinvL hall8 h16 ha₁L ha₁_ord hz₁L hz₁_sq
      hyL ⟨Or.inl rfl, Or.inl rfl⟩ (by simpa using hconj))
  · exact ⟨3, Or.inl rfl, hconj⟩
  · exact False.elim (notMem_of_conj_a0_eq hG hLcomm hinvL hall8 h16 ha₁L ha₁_ord hz₁L hz₁_sq
      hyL ⟨Or.inl rfl, Or.inr rfl⟩ (by simpa using hconj))
  · exact ⟨7, Or.inr rfl, hconj⟩

private lemma mem_subgroup_of_isInvolution_of_numInvolutions_eq
    {G : Type*} [Group G] [Finite G] (L : Subgroup G)
    (hG : Group.numInvolutions G ≤ 3) (hL : Group.numInvolutions L = 3)
    {x : G} (hx : Group.IsInvolution x) : x ∈ L := by
  classical
  by_contra hxL
  have : Finite {y : G // Group.IsInvolution y} := Subtype.finite
  let f : {y : L // Group.IsInvolution y} ⊕ Unit → {y : G // Group.IsInvolution y} := fun
    | Sum.inl y => ⟨y.1.1, y.2.map_of_injective L.subtype_injective⟩
    | Sum.inr () => ⟨x, hx⟩
  have hf : Function.Injective f := by
    rintro (y₁ | ⟨⟩) (y₂ | ⟨⟩) h
    · exact congrArg Sum.inl (Subtype.ext (Subtype.ext
        (congrArg (fun z : {y : G // Group.IsInvolution y} ↦ z.1) h)))
    · exact False.elim (hxL (by
        have h1 : (y₁.1 : G) = x := congrArg Subtype.val h
        rw [← h1]
        exact y₁.1.2))
    · exact False.elim (hxL (by
        have h1 : x = (y₂.1 : G) := congrArg Subtype.val h
        rw [h1]
        exact y₂.1.2))
    · rfl
  have h4le : 4 ≤ Group.numInvolutions G := by
    have hcard_le := Nat.card_le_card_of_injective f hf
    rw [Nat.card_sum, ← Group.numInvolutions_def, ← Group.numInvolutions_def, hL,
      show Nat.card Unit = 1 from Nat.card_unique] at hcard_le
    exact hcard_le
  omega

private lemma eq_or_eq_of_cyclicSubgroupCount_le_two {G : Type*} [Group G] [Finite G]
    (hc8 : Group.cyclicSubgroupCount G 8 ≤ 2) {K₁ K₂ : Subgroup G}
    (hK₁ : IsCyclic K₁) (hK₁8 : Nat.card K₁ = 8)
    (hK₂ : IsCyclic K₂) (hK₂8 : Nat.card K₂ = 8) (hne : K₁ ≠ K₂)
    (K : Subgroup G) (hK : IsCyclic K) (hK8 : Nat.card K = 8) :
    K = K₁ ∨ K = K₂ := by
  classical
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  have : Finite {H : Subgroup G // IsCyclic H ∧ Nat.card H = 8} := Subtype.finite
  let _ := Fintype.ofFinite {H : Subgroup G // IsCyclic H ∧ Nat.card H = 8}
  let m₁ : {H : Subgroup G // IsCyclic H ∧ Nat.card H = 8} := ⟨K₁, hK₁, hK₁8⟩
  let m₂ : {H : Subgroup G // IsCyclic H ∧ Nat.card H = 8} := ⟨K₂, hK₂, hK₂8⟩
  let mK : {H : Subgroup G // IsCyclic H ∧ Nat.card H = 8} := ⟨K, hK, hK8⟩
  have hm12 : m₁ ≠ m₂ := fun h ↦ hne (congrArg Subtype.val h)
  have hcard_le2 : Fintype.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = 8} ≤ 2 := by
    rw [← Nat.card_eq_fintype_card, ← Group.cyclicSubgroupCount_def]
    exact hc8
  have hmK_eq : mK = m₁ ∨ mK = m₂ := by
    by_contra hnot
    push Not at hnot
    have hins : (insert mK ({m₁, m₂} :
        Finset {H : Subgroup G // IsCyclic H ∧ Nat.card H = 8})).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2]), Finset.card_pair hm12]
    have hcard3 : 3 ≤ Fintype.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = 8} :=
      hins ▸ Finset.card_le_card (Finset.subset_univ _)
    omega
  exact hmK_eq.imp (congrArg Subtype.val) (congrArg Subtype.val)

private lemma eq_three_cases_of_numInvolutions_eq_three {L : Type*} [Group L] [Finite L]
    (hL : Group.numInvolutions L = 3) {v₁ v₂ v₃ : L}
    (hv₁ : Group.IsInvolution v₁) (hv₂ : Group.IsInvolution v₂) (hv₃ : Group.IsInvolution v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    {v : L} (hv : Group.IsInvolution v) : v = v₁ ∨ v = v₂ ∨ v = v₃ := by
  classical
  have : Finite {y : L // Group.IsInvolution y} := Subtype.finite
  let _ := Fintype.ofFinite {y : L // Group.IsInvolution y}
  let x₁ : {y : L // Group.IsInvolution y} := ⟨v₁, hv₁⟩
  let x₂ : {y : L // Group.IsInvolution y} := ⟨v₂, hv₂⟩
  let x₃ : {y : L // Group.IsInvolution y} := ⟨v₃, hv₃⟩
  let x : {y : L // Group.IsInvolution y} := ⟨v, hv⟩
  have hx12 : x₁ ≠ x₂ := fun h ↦ h12 (congrArg Subtype.val h)
  have hx13 : x₁ ≠ x₃ := fun h ↦ h13 (congrArg Subtype.val h)
  have hx23 : x₂ ≠ x₃ := fun h ↦ h23 (congrArg Subtype.val h)
  have hcard_le3 : Fintype.card {y : L // Group.IsInvolution y} ≤ 3 := by
    rw [← Nat.card_eq_fintype_card, ← Group.numInvolutions_def, hL]
  have hx_eq : x = x₁ ∨ x = x₂ ∨ x = x₃ := by
    by_contra hnot
    push Not at hnot
    have hins : (insert x ({x₁, x₂, x₃} : Finset {y : L // Group.IsInvolution y})).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2.1, hnot.2.2]),
        Finset.card_insert_of_notMem (by simp [hx12, hx13]), Finset.card_pair hx23]
    have hcard4 : 4 ≤ Fintype.card {y : L // Group.IsInvolution y} :=
      hins ▸ Finset.card_le_card (Finset.subset_univ _)
    omega
  rcases hx_eq with h1 | h2 | h3
  · exact Or.inl (congrArg Subtype.val h1)
  · exact Or.inr (Or.inl (congrArg Subtype.val h2))
  · exact Or.inr (Or.inr (congrArg Subtype.val h3))

private lemma index_subgroupOf_le_two_of_mul_mem {G : Type*} [Group G] [Finite G]
    (L N : Subgroup G) (hLN : L ≤ N)
    (hmul : ∀ y₁ y₂ : G, y₁ ∈ N → y₁ ∉ L → y₂ ∈ N → y₂ ∉ L → y₁ * y₂ ∈ L) :
    (L.subgroupOf N).index ≤ 2 := by
  by_cases hall : ∀ y : N, y.1 ∈ L
  · have htop : L.subgroupOf N = ⊤ := eq_top_iff.mpr fun y _ ↦ hall y
    rw [htop, Subgroup.index_top]
    decide
  · push Not at hall
    obtain ⟨y₁, hy₁L⟩ := hall
    let f : L ⊕ L → N := fun
      | Sum.inl z => ⟨z.1, hLN z.2⟩
      | Sum.inr z => ⟨y₁.1 * z.1, N.mul_mem y₁.2 (hLN z.2)⟩
    have hf : Function.Surjective f := by
      intro y
      by_cases hyL : y.1 ∈ L
      · exact ⟨Sum.inl ⟨y.1, hyL⟩, Subtype.ext rfl⟩
      · have h11 : y₁.1 * y₁.1 ∈ L := hmul y₁.1 y₁.1 y₁.2 hy₁L y₁.2 hy₁L
        have h1y : y₁.1 * y.1 ∈ L := hmul y₁.1 y.1 y₁.2 hy₁L y.2 hyL
        have hinv_mem : y₁.1⁻¹ * y.1 ∈ L := by
          have heq : (y₁.1 * y₁.1)⁻¹ * (y₁.1 * y.1) = y₁.1⁻¹ * y.1 := by group
          rw [← heq]
          exact L.mul_mem (L.inv_mem h11) h1y
        exact ⟨Sum.inr ⟨y₁.1⁻¹ * y.1, hinv_mem⟩, Subtype.ext (by simp [f])⟩
    have hcard_le : Nat.card N ≤ Nat.card (L ⊕ L) := Nat.card_le_card_of_surjective f hf
    rw [Nat.card_sum, ← two_mul] at hcard_le
    have hmul_idx := (L.subgroupOf N).card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLN).toEquiv] at hmul_idx
    have hLpos : 0 < Nat.card L := Nat.card_pos
    nlinarith

private lemma exists_involution_notMem {G : Type*} [Group G] [Finite G]
    (K₁ L : Subgroup G) (hL : Group.numInvolutions L = 3) (hK₁ : Group.numInvolutions K₁ = 1) :
    ∃ z : L, Group.IsInvolution z ∧ z.1 ∉ K₁ := by
  classical
  by_contra hnot
  push Not at hnot
  have : Finite {y : L // Group.IsInvolution y} := Subtype.finite
  let f : {y : L // Group.IsInvolution y} → {y : K₁ // Group.IsInvolution y} := fun y ↦
    ⟨⟨y.1.1, hnot y.1 y.2⟩, ⟨Subtype.ext (by simpa using congrArg Subtype.val y.2.sq_eq_one),
      fun h1 ↦ y.2.ne_one (Subtype.ext (by simpa using congrArg Subtype.val h1))⟩⟩
  have hf : Function.Injective f := fun y₁ y₂ hy ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : {y : K₁ // Group.IsInvolution y} ↦ z.1.1) hy))
  have hle : Group.numInvolutions L ≤ Group.numInvolutions K₁ := by
    rw [Group.numInvolutions_def, Group.numInvolutions_def]
    exact Nat.card_le_card_of_injective f hf
  omega

private lemma conj_involution_eq_zero_or_four {G : Type*} [Group G] [Finite G]
    (L : Subgroup G) (hL_inv3 : Group.numInvolutions L = 3)
    (hinvL : ∀ x : G, Group.IsInvolution x → x ∈ L)
    (K₁ : Subgroup G) (a₁ : G) (ha₁K₁ : a₁ ∈ K₁) (ha₁L : a₁ ∈ L) (ha₁_ord : orderOf a₁ = 8)
    (z₁_sub : L) (hz₁_inv : Group.IsInvolution z₁_sub) (hz₁_notK₁ : z₁_sub.1 ∉ K₁)
    (haz₁_comm : Commute a₁ z₁_sub.1)
    {x : G} (hxN : x ∈ Subgroup.normalizer (K₁ : Set G)) :
    x * z₁_sub.1 * x⁻¹ = a₁ ^ 0 * z₁_sub.1 ∨ x * z₁_sub.1 * x⁻¹ = a₁ ^ 4 * z₁_sub.1 := by
  let z₁ : G := z₁_sub.1
  have hz₁L : z₁ ∈ L := z₁_sub.2
  have hz₁_sq : z₁ ^ 2 = 1 := congrArg Subtype.val hz₁_inv.sq_eq_one
  have ha8 : a₁ ^ 8 = 1 := ha₁_ord ▸ pow_orderOf_eq_one a₁
  have hxz_sq : (x * z₁ * x⁻¹) ^ 2 = 1 := by
    calc (x * z₁ * x⁻¹) ^ 2 = x * (z₁ * z₁) * x⁻¹ := by rw [sq]; group
      _ = x * 1 * x⁻¹ := by rw [← sq, hz₁_sq]
      _ = 1 := by group
  have hxz_L : x * z₁ * x⁻¹ ∈ L := by
    refine hinvL _ ⟨hxz_sq, fun h1 ↦ hz₁_inv.ne_one (Subtype.ext ?_)⟩
    calc z₁ = x⁻¹ * (x * z₁ * x⁻¹) * x := by group
      _ = x⁻¹ * 1 * x := by rw [h1]
      _ = 1 := by group
  have hxz_notK₁ : x * z₁ * x⁻¹ ∉ K₁ := fun hmem ↦ hz₁_notK₁ <| by
    have h1 := (Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer (K₁ : Set G)).inv_mem hxN)
      (x * z₁ * x⁻¹)).mp hmem
    have h2 : x⁻¹ * (x * z₁ * x⁻¹) * (x⁻¹)⁻¹ = z₁ := by group
    rwa [h2] at h1
  have ha₁4_invL : Group.IsInvolution (⟨a₁ ^ 4, L.pow_mem ha₁L 4⟩ : L) := by
    refine ⟨Subtype.ext ?_, fun h1 ↦ ?_⟩
    · change (a₁ ^ 4) ^ 2 = 1
      rw [← pow_mul, ha8]
    · have hdvd := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val h1)
      rw [ha₁_ord] at hdvd
      omega
  have haz₁4_invL : Group.IsInvolution (⟨a₁ ^ 4 * z₁, L.mul_mem (L.pow_mem ha₁L 4) hz₁L⟩ : L) := by
    refine ⟨Subtype.ext ?_, fun h1 ↦ hz₁_notK₁ ?_⟩
    · change (a₁ ^ 4 * z₁) ^ 2 = 1
      rw [(haz₁_comm.pow_left 4).mul_pow, ← pow_mul, ha8, hz₁_sq, one_mul]
    · have hz_eq : z₁ = (a₁ ^ 4)⁻¹ := eq_inv_of_mul_eq_one_right (congrArg Subtype.val h1)
      change z₁ ∈ K₁
      rw [hz_eq]
      exact K₁.inv_mem (K₁.pow_mem ha₁K₁ 4)
  have h12 : (⟨a₁ ^ 4, L.pow_mem ha₁L 4⟩ : L) ≠ z₁_sub := fun h ↦ hz₁_notK₁ <| by
    rw [← congrArg Subtype.val h]
    exact K₁.pow_mem ha₁K₁ 4
  have h13 : (⟨a₁ ^ 4, L.pow_mem ha₁L 4⟩ : L) ≠
      ⟨a₁ ^ 4 * z₁, L.mul_mem (L.pow_mem ha₁L 4) hz₁L⟩ := fun h ↦ hz₁_notK₁ <| by
    have heq : a₁ ^ 4 * 1 = a₁ ^ 4 * z₁ := (mul_one _).trans (congrArg Subtype.val h)
    have hz1 : z₁ = 1 := (mul_left_cancel heq).symm
    change z₁ ∈ K₁
    rw [hz1]
    exact K₁.one_mem
  have h23 : z₁_sub ≠ ⟨a₁ ^ 4 * z₁, L.mul_mem (L.pow_mem ha₁L 4) hz₁L⟩ := fun h ↦ by
    have ha4 : a₁ ^ 4 = 1 :=
      mul_right_cancel ((congrArg Subtype.val h).symm.trans (one_mul _).symm)
    have hdvd := orderOf_dvd_of_pow_eq_one ha4
    rw [ha₁_ord] at hdvd
    omega
  have hvx : Group.IsInvolution (⟨x * z₁ * x⁻¹, hxz_L⟩ : L) :=
    ⟨Subtype.ext hxz_sq, fun h1 ↦ hxz_notK₁ (by
      have heq : x * z₁ * x⁻¹ = 1 := congrArg Subtype.val h1
      rw [heq]
      exact K₁.one_mem)⟩
  rcases eq_three_cases_of_numInvolutions_eq_three hL_inv3 ha₁4_invL hz₁_inv haz₁4_invL
      h12 h13 h23 hvx with h1 | h2 | h3
  · exact False.elim (hxz_notK₁ (by
      have heq : x * z₁ * x⁻¹ = a₁ ^ 4 := congrArg Subtype.val h1
      rw [heq]
      exact K₁.pow_mem ha₁K₁ 4))
  · left; rw [pow_zero, one_mul]; exact congrArg Subtype.val h2
  · right; exact congrArg Subtype.val h3

private lemma pow_eq_pow_mod_eight {G : Type*} [Group G] {a₁ : G} (ha₈ : a₁ ^ 8 = 1) (n : ℕ) :
    a₁ ^ n = a₁ ^ (n % 8) := by
  conv_lhs => rw [← Nat.div_add_mod n 8, pow_add, pow_mul, ha₈, one_pow, one_mul]

private lemma exists_notMem_of_index_eq_two {H : Type*} [Group H] (M : Subgroup H)
    (hM : M.index = 2) : ∃ x : H, x ∉ M := by
  by_contra hall
  push Not at hall
  have htop : M = ⊤ := eq_top_iff.mpr fun y _ ↦ hall y
  rw [htop, Subgroup.index_top] at hM
  omega

private lemma notMem_mul_conj_a0 {G : Type*} [Group G] (hG : IsPGroup 2 G)
    {L : Subgroup G} (hLcomm : IsMulCommutative L)
    (hinvL : ∀ x : G, Group.IsInvolution x → x ∈ L)
    (hall8 : ∀ x : G, orderOf x = 8 → x ∈ L) (h16 : ∀ x : G, orderOf x ≠ 16)
    {a₁ z₁ : G} (ha₁L : a₁ ∈ L) (ha₁_ord : orderOf a₁ = 8)
    (hz₁L : z₁ ∈ L) (hz₁_sq : z₁ ^ 2 = 1)
    {x g : G} (hxgL : x * g ∉ L) {r m c : ℕ}
    (hr : r = 3 ∨ r = 7) (hm : m = 3 ∨ m = 7) (hc : c = 0 ∨ c = 4)
    (hxa : x * a₁ * x⁻¹ = a₁ ^ r) (hxz : x * z₁ * x⁻¹ = a₁ ^ c * z₁)
    (hga : g * a₁ * g⁻¹ = a₁ ^ m * z₁) : False := by
  have ha8 : a₁ ^ 8 = 1 := ha₁_ord ▸ pow_orderOf_eq_one a₁
  have hconj_m : x * a₁ ^ m * x⁻¹ = (x * a₁ * x⁻¹) ^ m := by
    simpa only [MulAut.conj_apply] using map_pow (MulAut.conj x) a₁ m
  have hconj : (x * g) * a₁ * (x * g)⁻¹ = a₁ ^ ((r * m + c) % 8) * z₁ ^ 1 := by
    calc (x * g) * a₁ * (x * g)⁻¹ = x * (g * a₁ * g⁻¹) * x⁻¹ := by group
      _ = x * (a₁ ^ m * z₁) * x⁻¹ := by rw [hga]
      _ = (x * a₁ ^ m * x⁻¹) * (x * z₁ * x⁻¹) := by group
      _ = (x * a₁ * x⁻¹) ^ m * (x * z₁ * x⁻¹) := by rw [hconj_m]
      _ = (a₁ ^ r) ^ m * (a₁ ^ c * z₁) := by rw [hxa, hxz]
      _ = a₁ ^ (r * m + c) * z₁ := by rw [← pow_mul, ← mul_assoc, ← pow_add]
      _ = a₁ ^ ((r * m + c) % 8) * z₁ ^ 1 := by rw [pow_eq_pow_mod_eight ha8, pow_one]
  have hk15 : (r * m + c) % 8 = 1 ∨ (r * m + c) % 8 = 5 := by
    rcases hr with rfl | rfl <;> rcases hm with rfl | rfl <;> rcases hc with rfl | rfl <;> decide
  exact notMem_of_conj_a0_eq hG hLcomm hinvL hall8 h16 ha₁L ha₁_ord hz₁L hz₁_sq hxgL
    ⟨Or.inr rfl, hk15⟩ hconj

private lemma not_card_64_of_L_N {G : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G)
    (h16 : ∀ x : G, orderOf x ≠ 16)
    (K₁ K₂ L N : Subgroup G) (hK₁ : IsCyclic K₁) (hK₁8 : Nat.card K₁ = 8)
    (hLcomm : IsMulCommutative L) (hL_inv3 : Group.numInvolutions L = 3)
    (hinvL : ∀ x : G, Group.IsInvolution x → x ∈ L)
    (hall8 : ∀ x : G, orderOf x = 8 → x ∈ L)
    (htwo8 : ∀ K : Subgroup G, IsCyclic K → Nat.card K = 8 → K = K₁ ∨ K = K₂)
    (a₁ z₁ : G) (ha₁K₁ : a₁ ∈ K₁) (ha₁L : a₁ ∈ L) (ha₁_ord : orderOf a₁ = 8)
    (hK₁_zpow : K₁ = Subgroup.zpowers a₁) (hN_eq : N = Subgroup.normalizer (K₁ : Set G))
    (hz₁L : z₁ ∈ L) (hz₁_inv : Group.IsInvolution (⟨z₁, hz₁L⟩ : L)) (hz₁_notK₁ : z₁ ∉ K₁)
    (haz₁_comm : Commute a₁ z₁) (haz₁_ord : orderOf (a₁ * z₁) = 8)
    (hK₂_eq : K₂ = Subgroup.zpowers (a₁ * z₁))
    (hLN : L ≤ N) (hNL_idx2 : (L.subgroupOf N).index = 2) (hNidx2 : N.index = 2) : False := by
  have hz₁_sq : z₁ ^ 2 = 1 := congrArg Subtype.val hz₁_inv.sq_eq_one
  obtain ⟨x, hxL⟩ := exists_notMem_of_index_eq_two (L.subgroupOf N) hNL_idx2
  obtain ⟨g, hgN⟩ := exists_notMem_of_index_eq_two N hNidx2
  have hgL : g ∉ L := fun hgL ↦ hgN (hLN hgL)
  have hxN : x.1 ∈ Subgroup.normalizer (K₁ : Set G) := hN_eq ▸ x.2
  have hxN' : x.1 ∈ Subgroup.normalizer (Subgroup.zpowers a₁ : Set G) := hK₁_zpow ▸ hxN
  obtain ⟨r, hr_37, hxa⟩ := conj_generator_three_or_seven_of_notMem hG hLcomm hinvL hall8 h16
    ha₁L ha₁_ord hz₁L hz₁_sq hxN' hxL
  have hxz_cases := conj_involution_eq_zero_or_four L hL_inv3 hinvL K₁ a₁ ha₁K₁ ha₁L ha₁_ord
    ⟨z₁, hz₁L⟩ hz₁_inv hz₁_notK₁ haz₁_comm hxN
  let Kg : Subgroup G := K₁.map (MulAut.conj g).toMonoidHom
  have hKg_cyc : IsCyclic Kg :=
    isCyclic_of_surjective (hH := hK₁) _
      (Subgroup.equivMapOfInjective K₁ _ (MulAut.conj g).injective).surjective
  have hKg8 : Nat.card Kg = 8 :=
    (Subgroup.card_map_of_injective (MulAut.conj g).injective).trans hK₁8
  have hKg_ne : Kg ≠ K₁ := fun heq ↦ hgN <| hN_eq ▸ (Subgroup.mem_normalizer_iff).mpr fun n ↦ by
    have hn_iff : n ∈ K₁ ↔ g * n * g⁻¹ ∈ Kg := by
      simp only [Kg, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      refine ⟨fun hn ↦ ⟨n, hn, rfl⟩, fun ⟨z, hz, hz_eq⟩ ↦ ?_⟩
      have hzeq : z = n := by
        calc z = g⁻¹ * (g * z * g⁻¹) * g := by group
          _ = g⁻¹ * (g * n * g⁻¹) * g := by rw [hz_eq]
          _ = n := by group
      rwa [← hzeq]
    rwa [heq] at hn_iff
  have hga_mem : g * a₁ * g⁻¹ ∈ K₂ := by
    rw [← (htwo8 Kg hKg_cyc hKg8).resolve_left hKg_ne]
    exact ⟨a₁, ha₁K₁, rfl⟩
  rw [hK₂_eq] at hga_mem
  obtain ⟨u, hu_odd, hm_eq⟩ := conj_eq_pow_of_mem_zpowers_eight ha₁_ord haz₁_ord hga_mem
  have hga_eq : g * a₁ * g⁻¹ = a₁ ^ u * z₁ := by
    have hz_odd : z₁ ^ u = z₁ := by
      rcases hu_odd with rfl | rfl | rfl | rfl
      · exact pow_one z₁
      · rw [show 3 = 2 + 1 by decide, pow_add, hz₁_sq, one_mul, pow_one]
      · rw [show 5 = 2 * 2 + 1 by decide, pow_add, pow_mul, hz₁_sq, one_pow, one_mul, pow_one]
      · rw [show 7 = 2 * 3 + 1 by decide, pow_add, pow_mul, hz₁_sq, one_pow, one_mul, pow_one]
    rw [hm_eq, haz₁_comm.mul_pow, hz_odd]
  have hwgL : x.1 * g ∉ L := fun hmem ↦ hgN <| by
    simpa [mul_assoc] using N.mul_mem (N.inv_mem x.2) (hLN hmem)
  rcases hu_odd with rfl | rfl | rfl | rfl
  · exact notMem_of_conj_a0_eq hG hLcomm hinvL hall8 h16 ha₁L ha₁_ord hz₁L hz₁_sq hgL
      ⟨Or.inr rfl, Or.inl rfl⟩ (by simpa using hga_eq)
  · rcases hxz_cases with hxz0 | hxz4
    · exact notMem_mul_conj_a0 hG hLcomm hinvL hall8 h16 ha₁L ha₁_ord hz₁L hz₁_sq hwgL
        hr_37 (Or.inl rfl) (Or.inl rfl) hxa hxz0 hga_eq
    · exact notMem_mul_conj_a0 hG hLcomm hinvL hall8 h16 ha₁L ha₁_ord hz₁L hz₁_sq hwgL
        hr_37 (Or.inl rfl) (Or.inr rfl) hxa hxz4 hga_eq
  · exact notMem_of_conj_a0_eq hG hLcomm hinvL hall8 h16 ha₁L ha₁_ord hz₁L hz₁_sq hgL
      ⟨Or.inr rfl, Or.inr rfl⟩ (by simpa using hga_eq)
  · rcases hxz_cases with hxz0 | hxz4
    · exact notMem_mul_conj_a0 hG hLcomm hinvL hall8 h16 ha₁L ha₁_ord hz₁L hz₁_sq hwgL
        hr_37 (Or.inr rfl) (Or.inl rfl) hxa hxz0 hga_eq
    · exact notMem_mul_conj_a0 hG hLcomm hinvL hall8 h16 ha₁L ha₁_ord hz₁L hz₁_sq hwgL
        hr_37 (Or.inr rfl) (Or.inr rfl) hxa hxz4 hga_eq

/-- No finite $2$-group $G$ of order $2^a$ with $a \ge 6$ can simultaneously satisfy
$\mathcal{O}_2(G) \le 3$, $1 \le n_8(G) \le 2$, and $\forall x \in G,\ \mathrm{ord}(x) \neq 16$. -/
theorem not_card_two_pow_ge_64_of_numInvolutions_le_three
    {G : Type*} [Group G] {a : ℕ} (ha : 6 ≤ a) (hcard : Nat.card G = 2 ^ a)
    (hinv : Group.numInvolutions G ≤ 3)
    (hc8_pos : 1 ≤ Group.cyclicSubgroupCount G 8)
    (hc8_le : Group.cyclicSubgroupCount G 8 ≤ 2)
    (h16 : ∀ x : G, orderOf x ≠ 16) : False := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hG : IsPGroup 2 G := IsPGroup.of_card hcard
  have hpos8 : 0 < Nat.card {K : Subgroup G // IsCyclic K ∧ Nat.card K = 8} := by
    rw [← Group.cyclicSubgroupCount_def]; omega
  obtain ⟨⟨K₁, hK₁, hK₁8⟩⟩ := Nat.card_pos_iff.mp hpos8
  let N := Subgroup.normalizer (K₁ : Set G)
  let C := Subgroup.centralizer (K₁ : Set G)
  have hCN : C ≤ N := centralizer_le_normalizer K₁
  have h16C : 16 ≤ Nat.card C :=
    sixteen_le_natCard_centralizer_of_card_ge_64 ha hcard hinv hc8_le hK₁ hK₁8
  have hK₁C : K₁ ≤ C := Subgroup.le_centralizer_iff.mpr fun x hx y hy ↦
    (congrArg Subtype.val (hK₁.isMulCommutative.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)).symm
  have hC_p : IsPGroup 2 C := hG.to_subgroup C
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨mC, hmC⟩ := hC_p.exists_card_eq
  have hmC4 : 4 ≤ mC := by
    rw [hmC] at h16C
    by_contra hlt
    have hle : 2 ^ mC ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    omega
  have hleC : K₁.subgroupOf C ≤ Subgroup.center C := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    exact Subtype.ext ((Subgroup.mem_centralizer_iff.mp y.2) x.1 hx).symm
  have hnormK₁ : (K₁.subgroupOf C).Normal := Subgroup.normal_of_le_center hleC
  obtain ⟨L_sub, -, hK₁L_sub, -, hL_card⟩ := hC_p.exists_normal_between_card_eq_pow
    (M := K₁.subgroupOf C) (N := ⊤) le_top (a := 3) (b := mC) (k := 4)
    (by rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK₁C).toEquiv, hK₁8]; decide)
    (by simpa using hmC) (by decide) hmC4
  let L : Subgroup G := L_sub.map C.subtype
  have hL16 : Nat.card L = 16 := by
    rw [Subgroup.card_map_of_injective C.subtype_injective, hL_card]
    decide
  have hLC : L ≤ C := Subgroup.map_subtype_le L_sub
  have hK₁L : K₁ ≤ L := fun x hx ↦ ⟨⟨x, hK₁C hx⟩, hK₁L_sub hx, rfl⟩
  have hLcomm : IsMulCommutative L := by
    have hleL : K₁.subgroupOf L ≤ Subgroup.center L := by
      intro x hx
      rw [Subgroup.mem_center_iff]
      intro y
      exact Subtype.ext ((Subgroup.mem_centralizer_iff.mp (hLC y.2)) x.1 hx).symm
    have hnormK : (K₁.subgroupOf L).Normal := Subgroup.normal_of_le_center hleL
    have hker_le : (QuotientGroup.mk' (K₁.subgroupOf L)).ker ≤ Subgroup.center L := by
      rwa [QuotientGroup.ker_mk']
    have hcycQ : IsCyclic (L ⧸ K₁.subgroupOf L) := by
      refine isCyclic_of_prime_card (p := 2) ?_
      have hmul := (K₁.subgroupOf L).card_mul_index
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK₁L).toEquiv, hK₁8, hL16,
        Subgroup.index_eq_card] at hmul
      omega
    exact (QuotientGroup.mk' (K₁.subgroupOf L)).isMulCommutative_of_isCyclic_of_ker_le_center
      hker_le
  obtain ⟨a₁_sub, ha₁_gen⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K₁)
  let a₁ : G := a₁_sub.1
  have ha₁L : a₁ ∈ L := hK₁L a₁_sub.2
  have ha₁_ord : orderOf a₁ = 8 := (Subgroup.orderOf_coe a₁_sub).trans (ha₁_gen.trans hK₁8)
  have ha8 : a₁ ^ 8 = 1 := ha₁_ord ▸ pow_orderOf_eq_one a₁
  have hK₁_eq : K₁ = Subgroup.zpowers a₁ :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr a₁_sub.2)
      (by rw [Nat.card_zpowers, ha₁_ord, hK₁8])).symm
  obtain ⟨eL⟩ := nonempty_mulEquiv_zmod_eight_prod_two_of_card_16 hL16
    ⟨⟨a₁, ha₁L⟩, (Subgroup.orderOf_coe (⟨a₁, ha₁L⟩ : L)).symm ▸ ha₁_ord⟩
    fun x ↦ (Subgroup.orderOf_coe x).symm ▸ h16 x.1
  have hL_inv3 : Group.numInvolutions L = 3 := by
    rw [eL.numInvolutions_eq, Group.numInvolutions_prod, Group.numInvolutions_multiplicative_zmod 8,
      Group.numInvolutions_multiplicative_zmod 2]
    decide
  have hinvL : ∀ x : G, Group.IsInvolution x → x ∈ L := fun x hx ↦
    mem_subgroup_of_isInvolution_of_numInvolutions_eq L hinv hL_inv3 hx
  have hK₁_inv1 : Group.numInvolutions K₁ = 1 := by rw [IsCyclic.numInvolutions_eq, hK₁8]; decide
  obtain ⟨z₁_sub, hz₁_inv, hz₁_notK₁⟩ := exists_involution_notMem K₁ L hL_inv3 hK₁_inv1
  let z₁ : G := z₁_sub.1
  have hz₁L : z₁ ∈ L := z₁_sub.2
  have hz₁_sq : z₁ ^ 2 = 1 := congrArg Subtype.val hz₁_inv.sq_eq_one
  have haz₁_comm : Commute a₁ z₁ :=
    congrArg Subtype.val (hLcomm.is_comm.comm ⟨a₁, ha₁L⟩ z₁_sub)
  have haz₁_ord : orderOf (a₁ * z₁) = 8 := by
    refine orderOf_eq_eight_of_pow_eight_of_pow_four_ne ?_ ?_
    · rw [haz₁_comm.mul_pow, ha8, one_mul, show 8 = 2 * 4 by decide, pow_mul, hz₁_sq, one_pow]
    · rw [haz₁_comm.mul_pow, show z₁ ^ 4 = (z₁ ^ 2) ^ 2 by rw [← pow_mul], hz₁_sq, one_pow,
        mul_one]
      intro h4
      have hdvd := orderOf_dvd_of_pow_eq_one h4
      rw [ha₁_ord] at hdvd
      omega
  let K₂ : Subgroup G := Subgroup.zpowers (a₁ * z₁)
  have hK₂8 : Nat.card K₂ = 8 := by rw [Nat.card_zpowers, haz₁_ord]
  have hK₁₂_ne : K₁ ≠ K₂ := fun heq ↦ hz₁_notK₁ <| by
    have hmem : a₁ * z₁ ∈ K₁ := heq ▸ Subgroup.mem_zpowers (a₁ * z₁)
    simpa [a₁, mul_assoc] using K₁.mul_mem (K₁.inv_mem a₁_sub.2) hmem
  have htwo8 := eq_or_eq_of_cyclicSubgroupCount_le_two hc8_le hK₁ hK₁8 inferInstance hK₂8 hK₁₂_ne
  have hall8 : ∀ x : G, orderOf x = 8 → x ∈ L := by
    intro x hx
    rcases htwo8 (Subgroup.zpowers x) inferInstance (by rw [Nat.card_zpowers, hx]) with h1 | h2
    · exact hK₁L (h1 ▸ Subgroup.mem_zpowers x)
    · exact Subgroup.zpowers_le.mpr (L.mul_mem ha₁L hz₁L)
        (show x ∈ K₂ from h2 ▸ Subgroup.mem_zpowers x)
  have hCL_eq : L = C := by
    refine Subgroup.eq_of_le_of_card_ge hLC ?_
    by_contra hlt
    have hne : L ≠ C := fun h ↦ hlt (by rw [h])
    obtain ⟨w, hwC, hwL⟩ : ∃ w : G, w ∈ C ∧ w ∉ L := by
      by_contra hall
      push Not at hall
      exact hne (le_antisymm hLC hall)
    have hconj : w * a₁ * w⁻¹ = a₁ ^ 1 * z₁ ^ 0 := by
      have hcomm_wa : a₁ * w = w * a₁ := (Subgroup.mem_centralizer_iff.mp hwC) a₁ a₁_sub.2
      rw [pow_one, pow_zero, mul_one, ← hcomm_wa, mul_inv_cancel_right]
    exact notMem_of_conj_a0_eq hG hLcomm hinvL hall8 h16 ha₁L ha₁_ord hz₁L hz₁_sq hwL
      ⟨Or.inl rfl, Or.inl rfl⟩ hconj
  have hLN : L ≤ N := hCL_eq ▸ hCN
  have hNL_idx : (L.subgroupOf N).index ≤ 2 := by
    refine index_subgroupOf_le_two_of_mul_mem L N hLN fun y₁ y₂ hy₁N hy₁L hy₂N hy₂L ↦ ?_
    by_contra hy₁₂L
    have hy₁N' : y₁ ∈ Subgroup.normalizer (Subgroup.zpowers a₁ : Set G) := by
      simpa [N, hK₁_eq] using hy₁N
    have hy₂N' : y₂ ∈ Subgroup.normalizer (Subgroup.zpowers a₁ : Set G) := by
      simpa [N, hK₁_eq] using hy₂N
    obtain ⟨u₁, hu₁_37, hconj₁⟩ := conj_generator_three_or_seven_of_notMem hG hLcomm hinvL hall8 h16
      ha₁L ha₁_ord hz₁L hz₁_sq hy₁N' hy₁L
    obtain ⟨u₂, hu₂_37, hconj₂⟩ := conj_generator_three_or_seven_of_notMem hG hLcomm hinvL hall8 h16
      ha₁L ha₁_ord hz₁L hz₁_sq hy₂N' hy₂L
    have hconj₁₂ : (y₁ * y₂) * a₁ * (y₁ * y₂)⁻¹ = a₁ ^ ((u₁ * u₂) % 8) * z₁ ^ 0 := by
      calc (y₁ * y₂) * a₁ * (y₁ * y₂)⁻¹ = y₁ * (y₂ * a₁ * y₂⁻¹) * y₁⁻¹ := by group
        _ = y₁ * a₁ ^ u₂ * y₁⁻¹ := by rw [hconj₂]
        _ = (y₁ * a₁ * y₁⁻¹) ^ u₂ := by
            simpa only [MulAut.conj_apply] using map_pow (MulAut.conj y₁) a₁ u₂
        _ = a₁ ^ (u₁ * u₂) := by rw [hconj₁, ← pow_mul]
        _ = a₁ ^ ((u₁ * u₂) % 8) * z₁ ^ 0 := by
            rw [pow_eq_pow_mod_eight ha8, pow_zero, mul_one]
    have hu15 : (u₁ * u₂) % 8 = 1 ∨ (u₁ * u₂) % 8 = 5 := by
      rcases hu₁_37 with rfl | rfl <;> rcases hu₂_37 with rfl | rfl <;> decide
    exact notMem_of_conj_a0_eq hG hLcomm hinvL hall8 h16 ha₁L ha₁_ord hz₁L hz₁_sq hy₁₂L
      ⟨Or.inl rfl, hu15⟩ hconj₁₂
  have hNidx : N.index ≤ 2 :=
    (normalizer_index_le_of_cyclicSubgroupCount_le K₁ hK₁ hK₁8).trans hc8_le
  have hmul_NL : Nat.card L * (L.subgroupOf N).index = Nat.card N := by
    have h1 := (L.subgroupOf N).card_mul_index
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLN).toEquiv] at h1
  have hmul_GN : Nat.card N * N.index = Nat.card G := N.card_mul_index
  have hle_N : Nat.card N ≤ 32 := by rw [← hmul_NL, hL16]; exact Nat.mul_le_mul_left 16 hNL_idx
  have ha6 : a = 6 := by
    have h64_le : 2 ^ 6 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
    have hle64 : Nat.card G ≤ 64 := by rw [← hmul_GN]; exact Nat.mul_le_mul hle_N hNidx
    have h64_eq : 2 ^ a = 64 := by omega
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) (h64_eq.trans (by decide : 64 = 2 ^ 6))
  have hN32 : Nat.card N = 32 := by
    have h64 : Nat.card G = 64 := by rw [hcard, ha6]; decide
    rw [h64] at hmul_GN
    nlinarith
  have hNL_idx2 : (L.subgroupOf N).index = 2 := by rw [hL16, hN32] at hmul_NL; omega
  have hNidx2 : N.index = 2 := by
    have h64 : Nat.card G = 64 := by rw [hcard, ha6]; decide
    rw [hN32, h64] at hmul_GN
    omega
  exact not_card_64_of_L_N hG h16 K₁ K₂ L N hK₁ hK₁8 hLcomm hL_inv3 hinvL hall8
    htwo8 a₁ z₁ a₁_sub.2 ha₁L ha₁_ord hK₁_eq rfl hz₁L hz₁_inv hz₁_notK₁ haz₁_comm
    haz₁_ord rfl hLN hNL_idx2 hNidx2

end Papers.arxiv_2506_21163

end
