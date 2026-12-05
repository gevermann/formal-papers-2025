module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "The Reidemeister
   spectrum of ZM-groups", arXiv:2511.09982, https://arxiv.org/abs/2511.09982, DOI:
   https://doi.org/10.1017/S0004972725100798. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import Papers.arxiv_2511_09982.ZMGroup

import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.OrderOfElement

/-!
# Z-Group Classification of ZM-Groups (Huppert Ch. IV, Satz 2.11)

This module proves the equivalence between finite Z-groups (finite groups all of whose Sylow
subgroups are cyclic) and the groups `ZMGroup m n r hn hpow` cited in Section 1 of
`arXiv:2511.09982` (dated November 13, 2025; DOI `10.1017/S0004972725100798`), together with the
Section 1 remark on split metacyclic groups $C_n \rtimes C_p$ with $(n, p) = 1$.

## Main declarations

* `isZGroup_zmGroup`: every `ZMGroup m n r hn hpow` with `0 < m` and `(m, n) = 1` is a Z-group.
* `exists_mulEquiv_zmGroup_of_isZGroup`: Huppert Ch. IV, Satz 2.11 — every finite Z-group is
  isomorphic to `ZMGroup m n r hn hpow` for some positive `m, n` and `r` satisfying
  `(m, n) = (m, r - 1) = 1` and `r^n ≡ 1 [MOD m]`.
* `isZGroup_semidirect_cyclic_prime`: any split metacyclic group $C_n \rtimes C_p$ with `p` prime
  and `(n, p) = 1` is a Z-group.

## Source correspondence

* `paper.tex` (`arXiv:2511.09982`, Section 1):
  * Lines 59–68 (Huppert Ch. IV, Satz 2.11): `isZGroup_zmGroup`,
    `exists_mulEquiv_zmGroup_of_isZGroup`.
  * Line 113 (Remark on $(C_n \times C_{p^m}) \rtimes C_p$ for $m = 0$):
    `isZGroup_semidirect_cyclic_prime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09982

/-- Every `ZMGroup m n r hn hpow` with `0 < m` and `(m, n) = 1` is a Z-group (all Sylow subgroups
cyclic). -/
theorem isZGroup_zmGroup {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m.Coprime n)
    (hpow : r ^ n ≡ 1 [MOD m]) : IsZGroup (ZMGroup m n r hn hpow) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hcop :
      (Nat.card (Multiplicative (ZMod m))).Coprime (Nat.card (Multiplicative (ZMod n))) := by
    simpa [Nat.card_eq_fintype_card, ZMod.card] using hmn
  exact isZGroup_of_coprime SemidirectProduct.range_inl_eq_ker_rightHom.ge hcop

/-- **Huppert Ch. IV, Satz 2.11**: every finite Z-group is isomorphic to `ZMGroup m n r hn hpow`
for some positive integers `m, n` and `r` satisfying `(m, n) = (m, r - 1) = 1` and
`r^n ≡ 1 [MOD m]`. -/
theorem exists_mulEquiv_zmGroup_of_isZGroup {G : Type*} [Group G] [Finite G] [hG : IsZGroup G] :
    ∃ (m n r : ℕ) (_ : 0 < m) (hn : 0 < n) (_ : m.Coprime n) (_ : m.Coprime (r - 1))
      (hpow : r ^ n ≡ 1 [MOD m]), Nonempty (G ≃* ZMGroup m n r hn hpow) := by
  classical
  have hcop_comm : (Nat.card (commutator G)).Coprime (commutator G).index :=
    hG.coprime_commutator_index
  obtain ⟨H, hH⟩ := Subgroup.exists_right_complement'_of_coprime hcop_comm
  have hNcyc : IsCyclic (commutator G) := hG.isCyclic_commutator
  have hab : Group.Abelianization G ≃* H := hH.symm.QuotientMulEquiv
  have hHcyc : IsCyclic H := isCyclic_of_surjective _ hab.surjective
  have hcop : (Nat.card (commutator G)).Coprime (Nat.card H) :=
    Nat.card_congr hab.toEquiv ▸ hcop_comm
  obtain ⟨a, ha⟩ := hNcyc.exists_generator
  obtain ⟨b, hb⟩ := hHcyc.exists_generator
  set m := Nat.card (commutator G)
  set n := Nat.card H
  have hm : 0 < m := Nat.card_pos
  have hn : 0 < n := Nat.card_pos
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hord_a : orderOf (a : G) = m := by
    have h1 : orderOf a = m := by
      rw [← Nat.card_zpowers, Subgroup.zpowers_eq_closure]
      have htop : Subgroup.closure ({a} : Set (commutator G)) = ⊤ := by
        ext x
        simp only [Subgroup.mem_top, iff_true, ← Subgroup.zpowers_eq_closure]
        exact ha x
      rw [htop]
      exact Nat.card_congr Subgroup.topEquiv.toEquiv
    rw [← h1]
    exact Subgroup.orderOf_coe a
  have hord_b : orderOf (b : G) = n := by
    have h1 : orderOf b = n := by
      rw [← Nat.card_zpowers, Subgroup.zpowers_eq_closure]
      have htop : Subgroup.closure ({b} : Set H) = ⊤ := by
        ext x
        simp only [Subgroup.mem_top, iff_true, ← Subgroup.zpowers_eq_closure]
        exact hb x
      rw [htop]
      exact Nat.card_congr Subgroup.topEquiv.toEquiv
    rw [← h1]
    exact Subgroup.orderOf_coe b
  have hconj_mem : (b : G)⁻¹ * (a : G) * (b : G) ∈ commutator G := by
    have : (commutator G).Normal := inferInstance
    simpa [mul_assoc] using Subgroup.Normal.conj_mem' this (a : G) a.2 (b : G)
  obtain ⟨z, hz⟩ := ha ⟨(b : G)⁻¹ * (a : G) * (b : G), hconj_mem⟩
  have hzG : (a : G) ^ z = (b : G)⁻¹ * (a : G) * (b : G) := by
    have := congrArg Subtype.val hz
    simpa using this
  let r0 : ℕ := (z % (m : ℤ)).toNat
  let r : ℕ := if r0 = 0 then m else r0
  have hr_eq : (b : G)⁻¹ * (a : G) * (b : G) = (a : G) ^ r := by
    have hmod : (a : G) ^ z = (a : G) ^ r0 := by
      rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hord_a]
      have hnn : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (Nat.cast_ne_zero.mpr hm.ne')
      rw [Int.toNat_of_nonneg hnn]
      exact (Int.mod_modEq z m).symm
    rw [← hzG, hmod]
    dsimp only [r]
    split_ifs with h0
    · rw [h0, pow_zero, ← hord_a, pow_orderOf_eq_one]
    · rfl
  have hconj_pow : ∀ k : ℕ, ((b : G) ^ k)⁻¹ * (a : G) * (b : G) ^ k = (a : G) ^ (r ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      have hcp : ∀ (y x : G) (v : ℕ), y⁻¹ * x ^ v * y = (y⁻¹ * x * y) ^ v := by
        intro y x v
        induction v with
        | zero => simp
        | succ t iht => rw [pow_succ, pow_succ, ← iht]; group
      calc
        ((b : G) ^ (j + 1))⁻¹ * (a : G) * (b : G) ^ (j + 1) =
            (b : G)⁻¹ * (((b : G) ^ j)⁻¹ * (a : G) * (b : G) ^ j) * (b : G) := by
          rw [pow_succ, mul_inv_rev]; group
        _ = (b : G)⁻¹ * (a : G) ^ (r ^ j) * (b : G) := by rw [ih]
        _ = ((b : G)⁻¹ * (a : G) * (b : G)) ^ (r ^ j) := hcp (b : G) (a : G) (r ^ j)
        _ = ((a : G) ^ r) ^ (r ^ j) := by rw [hr_eq]
        _ = (a : G) ^ (r ^ (j + 1)) := by rw [← pow_mul, pow_succ']
  have hpow : r ^ n ≡ 1 [MOD m] := by
    have hbn : (b : G) ^ n = 1 := by rw [← hord_b, pow_orderOf_eq_one]
    have h1 : (a : G) ^ (r ^ n) = (a : G) ^ 1 := by
      rw [← hconj_pow n, hbn]
      simp
    rw [pow_eq_pow_iff_modEq, hord_a] at h1
    exact h1
  let φ : ZMGroup m n r hn hpow →* G :=
    zmGroupLiftHom hm (by rw [← hord_a, pow_orderOf_eq_one])
      (by rw [← hord_b, pow_orderOf_eq_one]) hr_eq
  have hφ_surj : Function.Surjective φ := by
    intro g
    obtain ⟨⟨x, y⟩, hxy⟩ := hH.2 g
    obtain ⟨k, hk⟩ := ha x
    obtain ⟨l, hl⟩ := hb y
    have hxk : (x : G) = (a : G) ^ k := by
      have := congrArg Subtype.val hk
      simpa using this.symm
    have hyl : (y : G) = (b : G) ^ l := by
      have := congrArg Subtype.val hl
      simpa using this.symm
    have hg : g = (a : G) ^ k * (b : G) ^ l := by
      rw [← hxy]
      simp [hxk, hyl]
    refine ⟨(zmA m n r hn hpow) ^ k * (zmB m n r hn hpow) ^ l, ?_⟩
    rw [map_mul, map_zpow, map_zpow, zmGroupLiftHom_zmA, zmGroupLiftHom_zmB, hg]
  have hcard_G : Nat.card G = m * n := by
    rw [Nat.card_congr (Equiv.ofBijective _ hH).symm, Nat.card_prod]
    rfl
  have hcard_eq : Nat.card (ZMGroup m n r hn hpow) = Nat.card G := by
    rw [natCard_zmGroup, hcard_G]
  have hφ_bij : Function.Bijective φ := by
    have : Finite (ZMGroup m n r hn hpow) :=
      Finite.of_equiv (ZMod n × ZMod m) (zmElemEquiv m n r hn hpow)
    have : Fintype (ZMGroup m n r hn hpow) := Fintype.ofFinite _
    have : Fintype G := Fintype.ofFinite G
    have hfc : Fintype.card (ZMGroup m n r hn hpow) = Fintype.card G := by
      simpa [Nat.card_eq_fintype_card] using hcard_eq
    exact (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, hfc⟩
  let e : G ≃* ZMGroup m n r hn hpow := (MulEquiv.ofBijective φ hφ_bij).symm
  have hr1 : m.Coprime (r - 1) := by
    rcases eq_or_ne m 1 with hm1 | hm1
    · rw [hm1]
      exact Nat.coprime_one_left _
    · have hmgt : 1 < m := by omega
      have hrpos : 1 ≤ r := one_le_of_pow_modEq_one hmgt hn hpow
      have hcomm_map : (commutator (ZMGroup m n r hn hpow)).map φ = commutator G := by
        rw [commutator, commutator, Subgroup.map_commutator, Subgroup.map_top,
          MonoidHom.range_eq_top.mpr hφ_surj]
      have hcard_comm : Nat.card (commutator (ZMGroup m n r hn hpow)) = m := by
        have hinj := hφ_bij.1
        have h1 : Nat.card ((commutator (ZMGroup m n r hn hpow)).map φ) = m := by
          rw [hcomm_map]
        have h2 : Nat.card ((commutator (ZMGroup m n r hn hpow)).map φ) =
            Nat.card (commutator (ZMGroup m n r hn hpow)) :=
          Nat.card_congr (Equiv.ofBijective (φ.subgroupMap _)
            ⟨fun x y h ↦ Subtype.ext (hinj (congrArg Subtype.val h)),
             φ.subgroupMap_surjective _⟩).symm
        exact h2.symm.trans h1
      rw [SplitMetacyclicGroup.commutator_eq_zpowers] at hcard_comm
      set uval : ZMod m := (((rUnit m n r hn hpow)⁻¹ : (ZMod m)ˣ) : ZMod m) - 1
      have hord_u : orderOf (SemidirectProduct.inl
          (φ := SplitMetacyclicGroup.action m n (rUnit m n r hn hpow)⁻¹
            (rUnit_inv_pow m n r hn hpow))
          (Multiplicative.ofAdd uval)) = m := by
        rw [← Nat.card_zpowers]
        exact hcard_comm
      rw [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective] at hord_u
      have hadd : addOrderOf uval = m := hord_u
      have hu_sub : IsUnit uval := by
        have hval : addOrderOf (uval.val : ZMod m) = m / m.gcd uval.val :=
          ZMod.addOrderOf_coe uval.val hm.ne'
        rw [ZMod.natCast_zmod_val, hadd] at hval
        have hgcd : m.gcd uval.val = 1 := by
          have hdvd : m.gcd uval.val ∣ m := Nat.gcd_dvd_left _ _
          have hmul := Nat.div_mul_cancel hdvd
          rw [← hval] at hmul
          nlinarith
        rw [← ZMod.natCast_zmod_val uval]
        exact (ZMod.isUnit_iff_coprime _ m).mpr (Nat.coprime_iff_gcd_eq_one.mpr hgcd).symm
      have hrsub_unit : IsUnit ((r : ZMod m) - 1) := by
        have heq : (r : ZMod m) - 1 = -((r : ZMod m) * uval) := by
          have hmul : (r : ZMod m) * (((rUnit m n r hn hpow)⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := by
            rw [← coe_rUnit m n r hn hpow]
            exact Units.mul_inv _
          calc
            (r : ZMod m) - 1 = (r : ZMod m) -
                (r : ZMod m) * (((rUnit m n r hn hpow)⁻¹ : (ZMod m)ˣ) : ZMod m) := by
              rw [hmul]
            _ = -((r : ZMod m) * uval) := by simp only [uval]; ring
        rw [heq]
        have hr_unit : IsUnit (r : ZMod m) := by
          rw [← coe_rUnit m n r hn hpow]
          exact Units.isUnit _
        exact (hr_unit.mul hu_sub).neg
      have hcast : ((r - 1 : ℕ) : ZMod m) = (r : ZMod m) - 1 := by
        rw [Nat.cast_sub hrpos, Nat.cast_one]
      rw [← hcast] at hrsub_unit
      exact ((ZMod.isUnit_iff_coprime (r - 1) m).mp hrsub_unit).symm
  exact ⟨m, n, r, hm, hn, hcop, hr1, hpow, ⟨e⟩⟩

/-- For a prime `p` and `n > 0` coprime to `p`, any split metacyclic group $C_n \rtimes_\varphi
C_p$ (the $m = 0$ specialization of $(C_n \times C_{p^m}) \rtimes C_p$) is a Z-group. -/
theorem isZGroup_semidirect_cyclic_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hnp : n.Coprime p)
    (φ : Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod n))) :
    IsZGroup (Multiplicative (ZMod n) ⋊[φ] Multiplicative (ZMod p)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcop :
      (Nat.card (Multiplicative (ZMod n))).Coprime (Nat.card (Multiplicative (ZMod p))) := by
    simpa [Nat.card_eq_fintype_card, ZMod.card] using hnp
  exact isZGroup_of_coprime SemidirectProduct.range_inl_eq_ker_rightHom.ge hcop

end Papers.arxiv_2511_09982
