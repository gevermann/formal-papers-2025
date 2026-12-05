module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Cisneros-Molina, Meral Tosun,
   "McKay quivers of small finite subgroups of $GL(2,\mathbb{C})$", arXiv:2507.23171,
   https://arxiv.org/abs/2507.23171v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.BinaryPolyhedral
public import PaperLib.GroupTheory.QuotientGroup.Subdirect
public import PaperLib.RepresentationTheory.SU2.FiniteSubgroups
public import Papers.arxiv_2507_23171.SmallSubgroups
public import Papers.arxiv_2507_23171.SmallSubgroupsFamilies
public import Papers.arxiv_2507_23171.SmallSubgroupsDihedral
public import Papers.arxiv_2507_23171.SmallSubgroupsTetrahedral
public import Papers.arxiv_2507_23171.SmallSubgroupsPolyhedral
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Complete Classification of Small Finite Subgroups of $GL(2, \mathbb{C})$

Completes Section 4.2.2 (Theorem 4.1 `thm:sfs` and Remark 4.2 `rem:GxC`) of
José Luis Cisneros-Molina and Meral Tosun, *"McKay quivers of small finite subgroups of
$GL(2,\mathbb{C})$"*, `arXiv:2507.23171v1`, under standard Lean axioms:

* Binary dihedral classification (`classify_binaryDihedral`: direct product `BD_{2q} × C_m` and
  twisted `D_{2^k(2r+1)} × C_l`, ruling out index `4`).
* Binary tetrahedral classification (`classify_binaryTetrahedral`: direct product `BT × C_m` and
  twisted `P'_{8·3^k} × C_l`, conjugating the two `C_3` automorphisms by `octahedralGen`).
* `q = 1` dihedral–cyclic overlap (`smallU2_q_one_binaryDihedral_isCyclic`).
* Full `U(2)` and `GL(2, ℂ)` classification theorems (`isSmallU2_classification`,
  `isSmallGL2_classification`) and direct-product summary (`isSmallU2_directProd_summary`).

## Main declarations
* `smallU2_q_one_binaryDihedral_isCyclic`, `isSmallU2_classification`,
  `isSmallGL2_classification`, `isSmallU2_directProd_summary`.

## Source correspondence
* `sssec:sfsU2`, `thm:sfs`: `isSmallGL2_classification`, `isSmallU2_classification`.
* `rem:GxC`: `isSmallU2_directProd_summary`.
-/

public section

namespace Papers.arxiv_2507_23171

open scoped Quaternion
open Multiplicative (ofAdd toAdd)
open TauCeti (SU2)

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev U2 := Matrix.unitaryGroup (Fin 2) ℂ
private abbrev GL2 := Matrix.GeneralLinearGroup (Fin 2) ℂ
private abbrev UQ := unitary ℍ[ℝ]

/-! ### 1. Binary Dihedral Classification Case -/

private lemma classify_binaryDihedral {G : Subgroup U2} [Finite G] (hG : IsSmallU2 G)
    {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hR : u2R G = TauCeti.SU2.binaryDihedralSubgroup q) :
    (∃ (m : ℕ), 0 < m ∧ Nat.Coprime m (2 * q) ∧ G = smallDihedralProdU2 q m) ∨
    (∃ (k r l : ℕ), 3 ≤ k ∧ 1 ≤ r ∧ Odd l ∧ Nat.Coprime l (2 * r + 1) ∧ q = 2 * r + 1 ∧
      G = smallDihedralTwistedU2 k r l) := by
  let _ : Finite (u2R G) := finite_u2R G
  let _ : Finite (u2RK G) := finite_u2RK G
  let _ : Finite (u2L G) := finite_u2L G
  let _ : Finite (u2LK G) := finite_u2LK G
  let a := TauCeti.SU2.binaryDihedralRotation q
  let b := Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ
  have haR : a ∈ u2R G := hR ▸ TauCeti.SU2.binaryDihedralRotation_mem_binaryDihedralSubgroup q
  have hbR : b ∈ u2R G := by
    dsimp [b]; rw [hR, Quaternion.unitaryEquivSpecialUnitaryGroup_unitJ]
    exact inv_mem (TauCeti.SU2.weylElement_mem_binaryDihedralSubgroup q)
  have hcomm_a2 : a ^ (-2 : ℤ) ∈ u2RK G := by
    have hq_conj : Quaternion.unitJ * Quaternion.binaryDihedralUnitaryRotation q *
        Quaternion.unitJ⁻¹ = (Quaternion.binaryDihedralUnitaryRotation q)⁻¹ := by
      apply Subtype.ext
      simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp [Quaternion.coe_binaryDihedralUnitaryRotation, Quaternion.coe_unitJ]
    have hconj : b * a * b⁻¹ = a⁻¹ := by
      dsimp [b, a]
      rw [← Quaternion.unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitaryRotation q,
        ← map_inv, ← map_mul, ← map_mul, hq_conj, map_inv]
    have heq : b * a * b⁻¹ * a⁻¹ = a ^ (-2 : ℤ) := by
      rw [hconj, show (-2 : ℤ) = -1 + (-1) by rfl, zpow_add, zpow_neg_one]
    exact heq ▸ commutator_mem_u2RK G hbR haR
  have ha2_RK : a ^ 2 ∈ u2RK G := by
    simpa [show -(-2 : ℤ) = (2 : ℕ) by rfl] using inv_mem hcomm_a2
  have hz_le : Subgroup.zpowers (a ^ 2) ≤ u2RK G := Subgroup.zpowers_le.mpr ha2_RK
  have hRK_le_R : u2RK G ≤ u2R G := u2RK_le_u2R G
  have ha_ord : orderOf a = 2 * q := TauCeti.SU2.orderOf_binaryDihedralRotation q
  have ha2_ord : orderOf (a ^ 2) = q := by
    refine (orderOf_eq_iff (by omega : 0 < q)).mpr
      ⟨by rw [← pow_mul, ← ha_ord, pow_orderOf_eq_one], fun m hmq hmpos hm1 ↦ ?_⟩
    rw [← pow_mul] at hm1
    have hdvd : 2 * q ∣ 2 * m := ha_ord ▸ orderOf_dvd_of_pow_eq_one hm1
    have hqm := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
    exact absurd (Nat.le_of_dvd hmpos hqm) (by omega)
  have hcard_z : Nat.card (Subgroup.zpowers (a ^ 2)) = q := by rw [Nat.card_zpowers, ha2_ord]
  have hcard_R : Nat.card (u2R G) = 4 * q := by
    rw [hR, TauCeti.SU2.natCard_binaryDihedralSubgroup q]
  have hdvd_z_RK : q ∣ Nat.card (u2RK G) := hcard_z ▸ Subgroup.card_dvd_of_le hz_le
  have hdvd_RK_R : Nat.card (u2RK G) ∣ 4 * q := hcard_R ▸ Subgroup.card_dvd_of_le hRK_le_R
  have hquot_card : Nat.card (u2R G ⧸ (u2RK G).subgroupOf (u2R G)) * Nat.card (u2RK G) = 4 * q := by
    have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup ((u2RK G).subgroupOf (u2R G))
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRK_le_R).toEquiv, hcard_R] at hq
    exact hq.symm
  rcases hdvd_z_RK with ⟨d, hd⟩
  have hd_dvd : d ∣ 4 := by
    rw [hd] at hdvd_RK_R
    exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < q)).mp (mul_comm 4 q ▸ hdvd_RK_R)
  have hd_cases : d = 1 ∨ d = 2 ∨ d = 4 := by
    have : d ≤ 4 := Nat.le_of_dvd (by decide) hd_dvd
    interval_cases d <;> simp at hd_dvd <;> tauto
  rcases hd_cases with rfl | rfl | rfl
  · exfalso
    have hcard_RK : Nat.card (u2RK G) = q := by omega
    have hz_eq : Subgroup.zpowers (a ^ 2) = u2RK G :=
      Subgroup.eq_of_le_of_card_ge hz_le (by rw [hcard_z, hcard_RK])
    have hidx : Nat.card (u2R G ⧸ (u2RK G).subgroupOf (u2R G)) = 4 := by
      have : 4 * q = Nat.card (u2R G ⧸ (u2RK G).subgroupOf (u2R G)) * q := by
        rw [hcard_RK] at hquot_card; exact hquot_card.symm
      exact Nat.mul_right_cancel (by omega : 0 < q) this.symm
    rcases Nat.even_or_odd q with hq_even | hq_odd
    · have _ : IsCyclic (u2R G ⧸ (u2RK G).subgroupOf (u2R G)) := quot_u2R_isCyclic G
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator
        (α := u2R G ⧸ (u2RK G).subgroupOf (u2R G))
      have hord_g : orderOf g = 4 := by rw [← hidx]; exact orderOf_eq_card_of_forall_mem_zpowers hg
      have hsq1 : ∀ x : u2R G ⧸ (u2RK G).subgroupOf (u2R G), x ^ 2 = 1 := fun x ↦ by
        obtain ⟨⟨r, hr⟩, rfl⟩ := QuotientGroup.mk_surjective x
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, ← hz_eq]
        change r ^ 2 ∈ Subgroup.zpowers (a ^ 2)
        rw [hR] at hr
        let rq := (TauCeti.SU2.binaryDihedralEquiv q).symm ⟨r, hr⟩
        have hr_eq : r = TauCeti.SU2.binaryDihedralHom q rq :=
          ((TauCeti.SU2.coe_binaryDihedralEquiv q rq).symm.trans (congrArg Subtype.val
            ((TauCeti.SU2.binaryDihedralEquiv q).apply_symm_apply ⟨r, hr⟩))).symm
        rcases rq with i | i
        · rw [hr_eq]
          have hgen_a : TauCeti.SU2.binaryDihedralHom q (.a i) = a ^ i.val := by
            dsimp [a]
            rw [TauCeti.SU2.binaryDihedralRotation_pow q i.val, ZMod.natCast_zmod_val]
          rw [hgen_a, ← pow_mul, mul_comm i.val 2, pow_mul]; exact Subgroup.npow_mem_zpowers _ _
        · have hb2 : r ^ 2 = Matrix.su2NegOne := by
            rw [hr_eq, TauCeti.SU2.binaryDihedralHom_xa]
            apply Subtype.ext; ext c d
            change (((TauCeti.SU2.weylElement⁻¹ *
                TauCeti.SU2.torusHom (ZMod.toCircle i) : SU2) ^ 2 : SU2) : Mat2) c d =
              (Matrix.su2NegOne : Mat2) c d
            simp only [sq, Submonoid.coe_mul]
            fin_cases c <;> fin_cases d <;>
              simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
                TauCeti.SU2.coe_weylElement_inv, TauCeti.SU2.coe_torusHom,
                TauCeti.SU2.torusMatrix_apply_zero_zero, TauCeti.SU2.torusMatrix_apply_zero_one,
                TauCeti.SU2.torusMatrix_apply_one_zero, TauCeti.SU2.torusMatrix_apply_one_one,
                Matrix.coe_su2NegOne]
          have hneg : Matrix.su2NegOne = a ^ q := by
            apply Subtype.ext
            rw [Matrix.coe_su2NegOne]
            exact (TauCeti.SU2.coe_binaryDihedralRotation_pow_self q).symm
          rcases hq_even with ⟨t, ht⟩
          rw [hb2, hneg, show q = 2 * t by omega, pow_mul]; exact Subgroup.npow_mem_zpowers _ _
      have := orderOf_dvd_of_pow_eq_one (hsq1 g)
      rw [hord_g] at this; omega
    · have hneg_not : Matrix.su2NegOne ∉ u2RK G := fun hmem ↦ by
        rw [← hz_eq] at hmem
        have hord_m1 : orderOf Matrix.su2NegOne = 2 := by
          refine (orderOf_eq_iff (by decide : 0 < 2)).mpr
            ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.coe_su2NegOne],
            fun m hm hpos h1 ↦ by
              have : m = 1 := by omega
              subst this; exact absurd (pow_one Matrix.su2NegOne ▸ h1) Matrix.su2NegOne_ne_one⟩
        have h2q : 2 ∣ q := by
          have : orderOf (⟨Matrix.su2NegOne, hmem⟩ : Subgroup.zpowers (a ^ 2)) ∣ q :=
            hcard_z ▸ orderOf_dvd_natCard _
          rwa [Subgroup.orderOf_mk, hord_m1] at this
        exact absurd h2q hq_odd.not_two_dvd_nat
      have hnegL_not : (-1 : Circle) ∉ u2LK G := fun hm ↦
        hneg_not ((neg_one_mem_u2LK_iff G).mp hm)
      have hcard_L_mul : Nat.card (u2L G) = 4 * Nat.card (u2LK G) := by
        have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup ((u2LK G).subgroupOf (u2L G))
        have _ := Subgroup.normal_goursatFst (u2Subdirect_surj_fst G)
        have _ := Subgroup.normal_goursatSnd (u2Subdirect_surj_snd G)
        have heq := Nat.card_congr (u2GoursatEquiv G).toEquiv
        rw [hidx] at heq
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (u2LK_le_u2L G)).toEquiv, heq] at hq
        exact hq
      have hodd_LK : Odd (Nat.card (u2LK G)) := by
        by_contra hev
        rw [Nat.not_odd_iff_even] at hev
        let _ := Fintype.ofFinite (u2LK G)
        have h2card : 2 ∣ Fintype.card (u2LK G) := by
          rw [← Nat.card_eq_fintype_card]; exact hev.two_dvd
        rcases exists_prime_orderOf_dvd_card 2 h2card with ⟨⟨z, hz⟩, hord⟩
        have hz2 : z ^ 2 = 1 := by
          have := pow_orderOf_eq_one (⟨z, hz⟩ : u2LK G)
          rw [hord] at this; exact congrArg Subtype.val this
        have hne1 : z ≠ 1 := fun h1 ↦ by
          have : (⟨z, hz⟩ : u2LK G) = 1 := Subtype.ext h1; rw [this, orderOf_one] at hord; omega
        rcases sq_eq_one_iff.mp (congrArg (fun x : Circle ↦ (x : ℂ)) hz2) with h1 | hm1
        · exact hne1 (Subtype.ext h1)
        · exact hnegL_not ((Subtype.ext hm1 : z = -1) ▸ hz)
      set m := Nat.card (u2LK G)
      have hm_pos : 0 < m := Nat.card_pos
      have hc4_L : circleGen 4 ∈ u2L G := by
        rw [eq_circleCyclic_of_finite (u2L G), hcard_L_mul]
        exact (@circleCyclic_dvd_le 4 (4 * m) (by omega) ⟨m, rfl⟩)
          (circleCyclic_def 4 ▸ Subgroup.mem_zpowers (circleGen 4))
      rcases (mem_u2L G (circleGen 4)).mp hc4_L with ⟨r, hr_mem⟩
      have hrR : r ∈ u2R G := (mem_u2R G r).mpr ⟨circleGen 4, hr_mem⟩
      rw [hR] at hrR
      let rq := (TauCeti.SU2.binaryDihedralEquiv q).symm ⟨r, hrR⟩
      have hr_eq : r = TauCeti.SU2.binaryDihedralHom q rq :=
        ((TauCeti.SU2.coe_binaryDihedralEquiv q rq).symm.trans (congrArg Subtype.val
          ((TauCeti.SU2.binaryDihedralEquiv q).apply_symm_apply ⟨r, hrR⟩))).symm
      have hr_xa : ∃ i : ZMod (2 * q), rq = .xa i := by
        rcases rq with i | i
        · exfalso
          have hr2 : r ^ 2 = a ^ (2 * i.val) := by
            rw [hr_eq]
            have hgen_a : TauCeti.SU2.binaryDihedralHom q (.a i) = a ^ i.val := by
              dsimp [a]
              rw [TauCeti.SU2.binaryDihedralRotation_pow q i.val, ZMod.natCast_zmod_val]
            rw [hgen_a, ← pow_mul, mul_comm i.val 2]
          have hr2_mem : r ^ 2 ∈ u2RK G := by
            rw [← hz_eq, hr2, pow_mul]
            exact Subgroup.npow_mem_zpowers _ _
          have hr_mem2 : (circleGen 4, r) ^ 2 ∈ u2CoverPreimage G := pow_mem hr_mem 2
          have hsq : circleGen 4 ^ 2 = -1 := by
            simpa using circleGen_two_mul_pow_half (m := 2) (by decide : 0 < 2)
          have hm1_LK : (-1 : Circle) ∈ u2LK G := by
            rw [mem_u2LK, ← hsq]
            simpa using mul_mem hr_mem2 (inv_mem ((mem_u2RK G _).mp hr2_mem))
          exact hnegL_not hm1_LK
        · exact ⟨i, rfl⟩
      rcases hr_xa with ⟨i, hi⟩
      exact absurd_smallU2_re_zero hG hr_mem
        (by rw [hr_eq, hi]; exact (Quaternion.coe_binaryDihedralUnitaryEquiv_apply q (.xa i)).symm)
        (binaryDihedral_re_of_xa i)
  · right
    have hcard_RK : Nat.card (u2RK G) = 2 * q := by omega
    have hidx : Nat.card (u2R G ⧸ (u2RK G).subgroupOf (u2R G)) = 2 := by
      have : 2 * (2 * q) = Nat.card (u2R G ⧸ (u2RK G).subgroupOf (u2R G)) * (2 * q) := by
        rw [hcard_RK] at hquot_card; linarith
      exact Nat.mul_right_cancel (by omega : 0 < 2 * q) this.symm
    have hneg_RK : Matrix.su2NegOne ∈ u2RK G :=
      su2NegOne_mem_of_even_natCard (u2RK G) ⟨q, by omega⟩
    have hdvd_LK : 2 ∣ Nat.card (u2LK G) :=
      orderTwo_circle_mem_u2LK ((neg_one_mem_u2LK_iff G).mpr hneg_RK)
    set m := Nat.card (u2LK G) / 2
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd Nat.card_pos hdvd_LK) (by decide)
    have h2m : 2 * m = Nat.card (u2LK G) := Nat.mul_div_cancel' hdvd_LK
    have hcard_L_mul : Nat.card (u2L G) = 4 * m := by
      have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup ((u2LK G).subgroupOf (u2L G))
      have _ := Subgroup.normal_goursatFst (u2Subdirect_surj_fst G)
      have _ := Subgroup.normal_goursatSnd (u2Subdirect_surj_snd G)
      have heq := Nat.card_congr (u2GoursatEquiv G).toEquiv
      rw [hidx] at heq
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (u2LK_le_u2L G)).toEquiv, heq, ← h2m] at hq
      linarith
    have hLK_eq : u2LK G = circleCyclic (2 * m) := by
      rw [h2m]; exact eq_circleCyclic_of_finite (u2LK G)
    have hL_eq : u2L G = circleCyclic (4 * m) := by
      rw [← hcard_L_mul]; exact eq_circleCyclic_of_finite (u2L G)
    have hm_even : Even m := by
      by_contra hm_odd
      rw [Nat.not_even_iff_odd] at hm_odd
      have hc4_L : circleGen 4 ∈ u2L G := by
        rw [hL_eq]; exact (@circleCyclic_dvd_le 4 (4 * m) (by omega) ⟨m, rfl⟩)
          (circleCyclic_def 4 ▸ Subgroup.mem_zpowers (circleGen 4))
      have hc4_not_LK : circleGen 4 ∉ u2LK G := fun hm ↦ by
        rw [hLK_eq] at hm
        have hpow := mem_circleCyclic_pow_eq_one hm
        have hneg : circleGen 4 ^ 2 = -1 := by
          simpa using circleGen_two_mul_pow_half (m := 2) (by decide : 0 < 2)
        rw [pow_mul, hneg, hm_odd.neg_one_pow] at hpow
        exact absurd (congrArg (fun x : Circle ↦ (x : ℂ)) hpow) (by norm_num)
      have hpick : ∃ i : ZMod (2 * q), TauCeti.SU2.binaryDihedralHom q (.xa i) ∉ u2RK G := by
        by_contra! hall
        have ha_mem : a ∈ u2RK G := by
          have hmul : (TauCeti.SU2.binaryDihedralHom q (.xa 0))⁻¹ *
              TauCeti.SU2.binaryDihedralHom q (.xa 1) ∈ u2RK G :=
            mul_mem (inv_mem (hall 0)) (hall 1)
          have ha_eq : (TauCeti.SU2.binaryDihedralHom q (.xa 0))⁻¹ *
              TauCeti.SU2.binaryDihedralHom q (.xa 1) = a := by
            rw [TauCeti.SU2.binaryDihedralHom_xa, TauCeti.SU2.binaryDihedralHom_xa,
              AddChar.map_zero_eq_one, map_one, mul_one, ← mul_assoc, inv_mul_cancel, one_mul,
              ← TauCeti.SU2.binaryDihedralRotation_def]
          exact ha_eq ▸ hmul
        have hR_le : u2R G ≤ u2RK G := by
          rw [hR, ← Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup q,
            Quaternion.binaryDihedralUnitarySubgroup_eq_closure q, MonoidHom.map_closure,
            Subgroup.closure_le]
          rintro _ ⟨u, rfl | rfl, rfl⟩
          · simpa [a, Quaternion.unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitaryRotation]
              using ha_mem
          · simpa [TauCeti.SU2.binaryDihedralHom_xa,
              Quaternion.unitaryEquivSpecialUnitaryGroup_unitJ] using hall 0
        have heq := Subgroup.eq_of_le_of_card_ge hR_le (by rw [hcard_R, hcard_RK]; omega)
        have : Nat.card (u2R G) = Nat.card (u2RK G) :=
          congrArg (fun S : Subgroup SU2 ↦ Nat.card S) heq
        rw [hcard_R, hcard_RK] at this; omega
      rcases hpick with ⟨i, hi_not⟩
      have hiR : TauCeti.SU2.binaryDihedralHom q (.xa i) ∈ u2R G := by
        rw [hR, ← TauCeti.SU2.coe_binaryDihedralEquiv]
        exact (TauCeti.SU2.binaryDihedralEquiv q (.xa i)).2
      have hc4_mem : (circleGen 4, TauCeti.SU2.binaryDihedralHom q (.xa i)) ∈
          u2CoverPreimage G := by
        rw [mem_u2CoverPreimage_iff_goursat]
        refine ⟨hc4_L, hiR, ?_⟩
        classical
        have _ := Subgroup.normal_goursatFst (u2Subdirect_surj_fst G)
        have _ := Subgroup.normal_goursatSnd (u2Subdirect_surj_snd G)
        have hneL : (QuotientGroup.mk ⟨circleGen 4, hc4_L⟩ :
            u2L G ⧸ (u2LK G).subgroupOf (u2L G)) ≠ 1 :=
          fun h1 ↦ hc4_not_LK ((QuotientGroup.eq_one_iff
            (N := (u2LK G).subgroupOf (u2L G)) ⟨circleGen 4, hc4_L⟩).mp h1)
        have hneR : (QuotientGroup.mk ⟨TauCeti.SU2.binaryDihedralHom q (.xa i), hiR⟩ :
            u2R G ⧸ (u2RK G).subgroupOf (u2R G)) ≠ 1 :=
          fun h1 ↦ hi_not ((QuotientGroup.eq_one_iff
            (N := (u2RK G).subgroupOf (u2R G))
            ⟨TauCeti.SU2.binaryDihedralHom q (.xa i), hiR⟩).mp h1)
        have hϕne : u2GoursatEquiv G (QuotientGroup.mk ⟨circleGen 4, hc4_L⟩) ≠ 1 :=
          fun h1 ↦ hneL ((u2GoursatEquiv G).injective (h1.trans (map_one _).symm))
        have _ : Fintype (u2R G ⧸ (u2RK G).subgroupOf (u2R G)) := Fintype.ofFinite _
        have hc2 : Fintype.card (u2R G ⧸ (u2RK G).subgroupOf (u2R G)) = 2 := by
          simpa [Nat.card_eq_fintype_card] using hidx
        have hsub : (Finset.univ : Finset (u2R G ⧸ (u2RK G).subgroupOf (u2R G))) =
            ({1, QuotientGroup.mk ⟨TauCeti.SU2.binaryDihedralHom q (.xa i), hiR⟩} :
              Finset (u2R G ⧸ (u2RK G).subgroupOf (u2R G))) := by
          symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          rw [Finset.card_pair hneR.symm, Finset.card_univ, hc2]
        rcases Finset.mem_insert.mp (hsub ▸ Finset.mem_univ
            (u2GoursatEquiv G (QuotientGroup.mk ⟨circleGen 4, hc4_L⟩))) with hp | hp'
        · exact (hϕne hp).elim
        · exact Finset.mem_singleton.mp hp'
      exact absurd_smallU2_re_zero hG hc4_mem
        (Quaternion.coe_binaryDihedralUnitaryEquiv_apply q (.xa i)).symm
        (binaryDihedral_re_of_xa i)
    have hc4_LK : circleGen 4 ∈ u2LK G := by
      rcases hm_even with ⟨t, ht⟩
      rw [hLK_eq, ht, ← two_mul]
      exact (@circleCyclic_dvd_le 4 (2 * (2 * t)) (by omega) ⟨t, by ring⟩)
        (circleCyclic_def 4 ▸ Subgroup.mem_zpowers (circleGen 4))
    have hgen_rot : su2CyclicGen (2 * q) = a := by
      rw [su2CyclicGen_def, show a = TauCeti.SU2.binaryDihedralRotation q from rfl,
        TauCeti.SU2.binaryDihedralRotation_def]
      have hval := ZMod.toCircle_natCast (N := 2 * q) 1
      simp only [Nat.cast_one] at hval
      have hce : (ZMod.toCircle (1 : ZMod (2 * q)) : ℂ) =
          Complex.exp (((2 * Real.pi / ((2 * q : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [hval]; congr 1; push_cast; ring
      apply Subtype.ext; ext i j
      rw [TauCeti.SU2.coe_torusExp, TauCeti.SU2.coe_torusHom]
      fin_cases i <;> fin_cases j <;>
        simp [TauCeti.SU2.torusMatrix_apply_zero_zero, TauCeti.SU2.torusMatrix_apply_zero_one,
          TauCeti.SU2.torusMatrix_apply_one_zero, TauCeti.SU2.torusMatrix_apply_one_one, hce,
          Complex.exp_neg]
    have hRK_cyc : u2RK G = su2CyclicSubgroup (2 * q) := by
      have hle : u2RK G ≤ su2CyclicSubgroup (2 * q) := fun r hr ↦ by
        have hrR : r ∈ TauCeti.SU2.binaryDihedralSubgroup q := hR ▸ hRK_le_R hr
        let rq := (TauCeti.SU2.binaryDihedralEquiv q).symm ⟨r, hrR⟩
        have hr_eq : r = TauCeti.SU2.binaryDihedralHom q rq :=
          ((TauCeti.SU2.coe_binaryDihedralEquiv q rq).symm.trans (congrArg Subtype.val
            ((TauCeti.SU2.binaryDihedralEquiv q).apply_symm_apply ⟨r, hrR⟩))).symm
        rcases rq with i | i
        · rw [hr_eq, su2CyclicSubgroup_def, Subgroup.mem_zpowers_iff]
          refine ⟨i.val, ?_⟩
          rw [hgen_rot, zpow_natCast]
          dsimp [a]
          rw [TauCeti.SU2.binaryDihedralRotation_pow q i.val, ZMod.natCast_zmod_val]
        · exfalso
          have hmem : (circleGen 4, r) ∈ u2CoverPreimage G := by
            simpa using mul_mem ((mem_u2LK G _).mp hc4_LK) ((mem_u2RK G _).mp hr)
          exact absurd_smallU2_re_zero hG hmem
            (hr_eq.trans (Quaternion.coe_binaryDihedralUnitaryEquiv_apply q (.xa i)).symm)
            (binaryDihedral_re_of_xa i)
      have _ : NeZero (2 * q) := ⟨by omega⟩
      exact Subgroup.eq_of_le_of_card_ge hle
        (by rw [natCard_su2CyclicSubgroup (2 * q), hcard_RK])
    have ha_RK : a ∈ u2RK G := by
      rw [hRK_cyc, su2CyclicSubgroup_def, Subgroup.mem_zpowers_iff]
      exact ⟨1, by rw [zpow_one, hgen_rot]⟩
    have hq_odd : Odd q := by
      by_contra hqe
      rw [Nat.not_odd_iff_even] at hqe
      rcases hqe with ⟨s, hs⟩
      have hpow_rot (n : ℕ) : ((Quaternion.binaryDihedralUnitaryRotation q ^ n : UQ) : ℍ[ℝ]) =
          ⟨Real.cos (n * (Real.pi / q)), Real.sin (n * (Real.pi / q)), 0, 0⟩ := by
        induction n with
        | zero => ext <;> simp
        | succ n ih =>
          rw [pow_succ, Submonoid.coe_mul, ih, Quaternion.coe_binaryDihedralUnitaryRotation]
          ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
            Quaternion.imK_mul, mul_zero, sub_zero, add_zero, zero_mul]
          · rw [show ((n + 1 : ℕ) : ℝ) * (Real.pi / q) = n * (Real.pi / q) + Real.pi / q by
              push_cast; ring, Real.cos_add]
          · rw [show ((n + 1 : ℕ) : ℝ) * (Real.pi / q) = n * (Real.pi / q) + Real.pi / q by
              push_cast; ring, Real.sin_add]; ring
      have hrot_pow : a ^ s =
          Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitI := by
        dsimp [a]
        rw [← Quaternion.unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitaryRotation q, ← map_pow]
        congr 1; apply Subtype.ext; rw [hpow_rot s]; ext
        · simp only [Quaternion.coe_unitI]
          rw [show (s : ℝ) * (Real.pi / (q : ℝ)) = Real.pi / 2 by
            rw [hs]; push_cast
            have : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp; ring, Real.cos_pi_div_two]
        · simp only [Quaternion.coe_unitI]
          rw [show (s : ℝ) * (Real.pi / (q : ℝ)) = Real.pi / 2 by
            rw [hs]; push_cast
            have : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp; ring, Real.sin_pi_div_two]
        · simp
        · simp
      have hI_RK : Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitI ∈ u2RK G :=
        hrot_pow ▸ pow_mem ha_RK s
      have hmem : (circleGen 4, Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitI) ∈
          u2CoverPreimage G := by
        simpa using mul_mem ((mem_u2LK G _).mp hc4_LK) ((mem_u2RK G _).mp hI_RK)
      exact absurd_smallU2_re_zero hG hmem rfl (by simp)
    rcases hq_odd with ⟨r, hr⟩
    have hr_pos : 1 ≤ r := by omega
    set e := m.factorization 2
    have he_pos : 1 ≤ e :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm_pos.ne').mp hm_even.two_dvd
    set k := e + 2
    set l := m / 2 ^ e
    have hm_fac : 2 ^ e * l = m := Nat.ordProj_mul_ordCompl_eq_self m 2
    have hl_odd : Odd l :=
      Nat.not_even_iff_odd.mp fun hev ↦
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp
          (Nat.coprime_ordCompl Nat.prime_two hm_pos.ne') hev.two_dvd
    have hcop_lq : Nat.Coprime l q := by
      have hm_cop_q : Nat.Coprime m q :=
        coprime_of_isSmallU2_rot hG hm_pos ha_RK (le_of_eq hLK_eq.symm)
      exact hm_cop_q.coprime_dvd_left ⟨2 ^ e, by linarith⟩
    have hk3 : 3 ≤ k := by omega
    have hl_cop : Nat.Coprime l (2 * r + 1) := by simpa [← hr] using hcop_lq
    have h2e : 2 ^ (k - 2) * l = m := by simpa [k] using hm_fac
    have _ : NeZero l := ⟨hl_odd.pos.ne'⟩
    have hG_card : Nat.card G = 2 ^ k * (2 * r + 1) * l := by
      have hcP := natCard_u2CoverPreimage_eq_two_mul G
      have hcL := natCard_u2L_mul_u2RK G
      rw [hcard_L_mul, hcard_RK, ← h2e, hr] at hcL
      have hcG : 2 * Nat.card G = 2 * (2 ^ k * (2 * r + 1) * l) := by
        rw [← hcP, hcL]
        have hkk : 4 * (2 ^ (k - 2) * l) = 2 ^ k * l := by
          have hk_eq : k = (k - 2) + 2 := by omega
          nth_rw 2 [hk_eq]; rw [pow_add]; ring
        calc 4 * (2 ^ (k - 2) * l) * (2 * (2 * r + 1))
            = (4 * (2 ^ (k - 2) * l)) * (2 * (2 * r + 1)) := by ring
          _ = (2 ^ k * l) * (2 * (2 * r + 1)) := by rw [hkk]
          _ = 2 * (2 ^ k * (2 * r + 1) * l) := by ring
      exact Nat.mul_left_cancel (by decide : 0 < 2) hcG
    have hX_mem : dihedralTwistedGenX k ∈ G := by
      rw [dihedralTwistedGenX_def]
      have hxk : circleGen (2 ^ k) ∈ u2L G := by
        rw [hL_eq, ← h2e]
        have h4eq : 4 * (2 ^ (k - 2) * l) = 2 ^ k * l := by
          have hk_eq : k = (k - 2) + 2 := by omega
          nth_rw 2 [hk_eq]; rw [pow_add]; ring
        exact (@circleCyclic_dvd_le (2 ^ k) (4 * (2 ^ (k - 2) * l))
          (by have := Nat.two_pow_pos (k - 2); have := hl_odd.pos; positivity)
          ⟨l, h4eq⟩)
          (circleCyclic_def (2 ^ k) ▸ Subgroup.mem_zpowers (circleGen (2 ^ k)))
      have hxk_not : circleGen (2 ^ k) ∉ u2LK G := fun hm ↦ by
        rw [hLK_eq, ← h2e] at hm
        have hpow := mem_circleCyclic_pow_eq_one hm
        have hneg : circleGen (2 ^ k) ^ (2 ^ (k - 1)) = -1 := by
          have := circleGen_two_mul_pow_half (m := 2 ^ (k - 1)) (Nat.two_pow_pos (k - 1))
          rwa [show 2 * 2 ^ (k - 1) = 2 ^ k by rw [← pow_succ', show k - 1 + 1 = k by omega]]
            at this
        have h2m_eq : 2 * (2 ^ (k - 2) * l) = 2 ^ (k - 1) * l := by
          have hk_eq : k - 1 = (k - 2) + 1 := by omega
          rw [hk_eq, pow_add]; ring
        rw [h2m_eq, pow_mul, hneg, hl_odd.neg_one_pow] at hpow
        exact absurd (congrArg (fun x : Circle ↦ (x : ℂ)) hpow) (by norm_num)
      have hb_not : b ∉ u2RK G := fun hm ↦ by
        rw [hRK_cyc, su2CyclicSubgroup_def, Subgroup.mem_zpowers_iff] at hm
        rcases hm with ⟨t, ht⟩
        have hrot_npow (n : ℕ) :
            ((Quaternion.binaryDihedralUnitaryRotation q ^ n : UQ) : ℍ[ℝ]).imJ = 0 ∧
            ((Quaternion.binaryDihedralUnitaryRotation q ^ n : UQ) : ℍ[ℝ]).imK = 0 := by
          have him0 : ((Quaternion.binaryDihedralUnitaryRotation q : UQ) : ℍ[ℝ]).imJ = 0 ∧
              ((Quaternion.binaryDihedralUnitaryRotation q : UQ) : ℍ[ℝ]).imK = 0 := by
            rw [Quaternion.coe_binaryDihedralUnitaryRotation]; simp
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, Submonoid.coe_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
              ih.1, ih.2, him0.1, him0.2]
            constructor <;> ring
        have hrot_imJK : ∀ s : ℤ,
            ((Quaternion.binaryDihedralUnitaryRotation q ^ s : UQ) : ℍ[ℝ]).imJ = 0 ∧
            ((Quaternion.binaryDihedralUnitaryRotation q ^ s : UQ) : ℍ[ℝ]).imK = 0 := fun s ↦ by
          cases s with
          | ofNat n => simpa using hrot_npow n
          | negSucc n =>
            rw [zpow_negSucc, ← Unitary.star_eq_inv, Unitary.coe_star,
              Quaternion.imJ_star, Quaternion.imK_star, (hrot_npow _).1, (hrot_npow _).2]
            simp
        have hinj : Quaternion.binaryDihedralUnitaryRotation q ^ t = Quaternion.unitJ :=
          Quaternion.unitaryEquivSpecialUnitaryGroup.injective (by
            rw [map_zpow,
              Quaternion.unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitaryRotation q,
              ← show a = TauCeti.SU2.binaryDihedralRotation q from rfl, ← hgen_rot]
            exact ht)
        have hj := congrArg (fun x : UQ ↦ (x : ℍ[ℝ]).imJ) hinj
        rw [(hrot_imJK t).1] at hj
        exact absurd hj (by change (0 : ℝ) ≠ (Quaternion.unitJ : ℍ[ℝ]).imJ; norm_num)
      have hpair : (circleGen (2 ^ k), b) ∈ u2CoverPreimage G := by
        rw [mem_u2CoverPreimage_iff_goursat]
        refine ⟨hxk, hbR, ?_⟩
        classical
        have _ := Subgroup.normal_goursatFst (u2Subdirect_surj_fst G)
        have _ := Subgroup.normal_goursatSnd (u2Subdirect_surj_snd G)
        have hneL : (QuotientGroup.mk ⟨circleGen (2 ^ k), hxk⟩ :
            u2L G ⧸ (u2LK G).subgroupOf (u2L G)) ≠ 1 :=
          fun h1 ↦ hxk_not ((QuotientGroup.eq_one_iff
            (N := (u2LK G).subgroupOf (u2L G)) ⟨circleGen (2 ^ k), hxk⟩).mp h1)
        have hneR : (QuotientGroup.mk ⟨b, hbR⟩ :
            u2R G ⧸ (u2RK G).subgroupOf (u2R G)) ≠ 1 :=
          fun h1 ↦ hb_not ((QuotientGroup.eq_one_iff
            (N := (u2RK G).subgroupOf (u2R G)) ⟨b, hbR⟩).mp h1)
        have hϕne : u2GoursatEquiv G (QuotientGroup.mk ⟨circleGen (2 ^ k), hxk⟩) ≠ 1 :=
          fun h1 ↦ hneL ((u2GoursatEquiv G).injective (h1.trans (map_one _).symm))
        have _ : Fintype (u2R G ⧸ (u2RK G).subgroupOf (u2R G)) := Fintype.ofFinite _
        have hc2 : Fintype.card (u2R G ⧸ (u2RK G).subgroupOf (u2R G)) = 2 := by
          simpa [Nat.card_eq_fintype_card] using hidx
        have hsub : (Finset.univ : Finset (u2R G ⧸ (u2RK G).subgroupOf (u2R G))) =
            ({1, QuotientGroup.mk ⟨b, hbR⟩} :
              Finset (u2R G ⧸ (u2RK G).subgroupOf (u2R G))) := by
          symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          rw [Finset.card_pair hneR.symm, Finset.card_univ, hc2]
        rcases Finset.mem_insert.mp (hsub ▸ Finset.mem_univ
            (u2GoursatEquiv G (QuotientGroup.mk ⟨circleGen (2 ^ k), hxk⟩))) with hp | hp'
        · exact (hϕne hp).elim
        · exact Finset.mem_singleton.mp hp'
      exact (mem_u2CoverPreimage G _).mp hpair
    have hY_mem : dihedralTwistedGenY r ∈ G := by
      rw [dihedralTwistedGenY_def]
      have ha2_eq : Quaternion.unitaryEquivSpecialUnitaryGroup
          (Quaternion.binaryDihedralUnitaryRotation (2 * r + 1) ^ 2) = a ^ 2 := by
        have hrot_eq : Quaternion.binaryDihedralUnitaryRotation (2 * r + 1) =
            Quaternion.binaryDihedralUnitaryRotation q :=
          Subtype.ext (by ext <;> simp [Quaternion.coe_binaryDihedralUnitaryRotation, hr])
        dsimp [a]
        rw [hrot_eq, map_pow,
          Quaternion.unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitaryRotation]
      exact (mem_u2CoverPreimage G _).mp ((mem_u2RK G _).mp (ha2_eq ▸ ha2_RK))
    have hZ_mem : dihedralTwistedGenZ l ∈ G := by
      rw [dihedralTwistedGenZ_def]
      have hl_LK : circleGen l ∈ u2LK G := by
        rw [hLK_eq, ← h2e]
        have h2eq : 2 * (2 ^ (k - 2) * l) = l * 2 ^ (k - 1) := by
          have hk_eq : k - 1 = (k - 2) + 1 := by omega
          rw [hk_eq, pow_add]; ring
        exact (@circleCyclic_dvd_le l (2 * (2 ^ (k - 2) * l))
          (by have := Nat.two_pow_pos (k - 2); have := hl_odd.pos; positivity)
          ⟨2 ^ (k - 1), h2eq⟩)
          (circleCyclic_def l ▸ Subgroup.mem_zpowers (circleGen l))
      exact (mem_u2CoverPreimage G _).mp ((mem_u2LK G _).mp hl_LK)
    have hle_tw : smallDihedralTwistedU2 k r l ≤ G := by
      rw [smallDihedralTwistedU2_def, Subgroup.closure_le]
      rintro u (rfl | rfl | rfl)
      exacts [hX_mem, hY_mem, hZ_mem]
    have heq_tw : smallDihedralTwistedU2 k r l = G :=
      Subgroup.eq_of_le_of_card_ge hle_tw
        (by rw [hG_card, (smallDihedralTwistedU2_card_and_equiv k r l hk3 hl_odd).1])
    exact ⟨k, r, l, hk3, hr_pos, hl_odd, hl_cop, hr, heq_tw.symm⟩
  · left
    have hcard_RK : Nat.card (u2RK G) = 4 * q := by omega
    have hRK_eq : u2RK G = u2R G :=
      Subgroup.eq_of_le_of_card_ge hRK_le_R (by rw [hcard_R, hcard_RK])
    obtain ⟨hG_prod, h2L⟩ := eq_u2ProdSubgroup_of_u2RK_eq_u2R hRK_eq
    set m := Nat.card (u2L G) / 2
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd Nat.card_pos h2L) (by decide)
    have h2m : 2 * m = Nat.card (u2L G) := Nat.mul_div_cancel' h2L
    have hL_cyc : u2L G = circleCyclic (2 * m) := by
      rw [h2m]; exact eq_circleCyclic_of_finite (u2L G)
    have hLK_ge : circleCyclic (2 * m) ≤ u2LK G := by
      rw [← hL_cyc]; intro z hz; rcases (mem_u2L G z).mp hz with ⟨r, hr⟩
      have hrK : r ∈ u2RK G := hRK_eq.symm ▸ (mem_u2R G r).mpr ⟨z, hr⟩
      simpa using mul_mem hr (inv_mem ((mem_u2RK G r).mp hrK))
    have hJ_RK : Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ ∈ u2RK G :=
      hRK_eq.symm ▸ hbR
    have hodd_m : Odd m := odd_of_isSmallU2_unitJ hG hJ_RK hm_pos hLK_ge
    have ha_RK : a ∈ u2RK G := hRK_eq.symm ▸ haR
    have hcop_q : Nat.Coprime m q := coprime_of_isSmallU2_rot hG hm_pos ha_RK hLK_ge
    have hcop_2q : Nat.Coprime m (2 * q) := (hodd_m.coprime_two_right).mul_right hcop_q
    exact ⟨m, hm_pos, hcop_2q, by rw [hG_prod, hR, smallDihedralProdU2_def]⟩

/-! ### 2. Binary Tetrahedral Classification Case -/

private lemma classify_binaryTetrahedral {G : Subgroup U2} [Finite G] (hG : IsSmallU2 G)
    (hR : u2R G = Quaternion.binaryTetrahedralSubgroup.map
      Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom) :
    (∃ (m : ℕ), 0 < m ∧ Nat.Coprime m 6 ∧ G = smallTetrahedralProdU2 m) ∨
    (∃ (k l : ℕ) (P : U2), 2 ≤ k ∧ Odd l ∧ Nat.Coprime l 3 ∧
      G.map (MulAut.conj P).toMonoidHom = smallTetrahedralTwistedU2 k l) := by
  let _ : Finite (u2R G) := finite_u2R G
  let _ : Finite (u2RK G) := finite_u2RK G
  let _ : Finite (u2L G) := finite_u2L G
  let _ : Finite (u2LK G) := finite_u2LK G
  let e := Quaternion.unitaryEquivSpecialUnitaryGroup
  have hQ8_le : TauCeti.SU2.binaryDihedralSubgroup 2 ≤ u2RK G := q8_le_u2RK_of_bt (le_of_eq hR.symm)
  have hRK_le_R : u2RK G ≤ u2R G := u2RK_le_u2R G
  have hcard_Q8 : Nat.card (TauCeti.SU2.binaryDihedralSubgroup 2) = 8 := by
    rw [TauCeti.SU2.natCard_binaryDihedralSubgroup]
  have hcard_R : Nat.card (u2R G) = 24 := by
    have eBT := Subgroup.equivMapOfInjective Quaternion.binaryTetrahedralSubgroup e.toMonoidHom
      e.injective
    rw [hR, ← Nat.card_congr eBT.toEquiv, Quaternion.natCard_binaryTetrahedralSubgroup]
  have hdvd8 : 8 ∣ Nat.card (u2RK G) := hcard_Q8 ▸ Subgroup.card_dvd_of_le hQ8_le
  have hdvd24 : Nat.card (u2RK G) ∣ 24 := hcard_R ▸ Subgroup.card_dvd_of_le hRK_le_R
  rcases hdvd8 with ⟨d, hd⟩
  have hd_dvd3 : d ∣ 3 := by
    rw [hd] at hdvd24
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 8)).mp hdvd24
  rcases (Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three d hd_dvd3) with rfl | rfl
  · right
    have hcard_RK : Nat.card (u2RK G) = 8 := by omega
    have hRK_eq : u2RK G = TauCeti.SU2.binaryDihedralSubgroup 2 :=
      (Subgroup.eq_of_le_of_card_ge hQ8_le (by rw [hcard_Q8, hcard_RK])).symm
    have hidx : Nat.card (u2R G ⧸ (u2RK G).subgroupOf (u2R G)) = 3 := by
      have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup ((u2RK G).subgroupOf (u2R G))
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRK_le_R).toEquiv, hcard_R, hcard_RK] at hq
      omega
    have hneg_RK : Matrix.su2NegOne ∈ u2RK G := by
      rw [hRK_eq]; exact su2NegOne_mem_binaryDihedral 2
    have hdvd_LK : 2 ∣ Nat.card (u2LK G) :=
      orderTwo_circle_mem_u2LK ((neg_one_mem_u2LK_iff G).mpr hneg_RK)
    set m := Nat.card (u2LK G) / 2
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd Nat.card_pos hdvd_LK) (by decide)
    have h2m : 2 * m = Nat.card (u2LK G) := Nat.mul_div_cancel' hdvd_LK
    have hcard_L_mul : Nat.card (u2L G) = 6 * m := by
      have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup ((u2LK G).subgroupOf (u2L G))
      have _ := Subgroup.normal_goursatFst (u2Subdirect_surj_fst G)
      have _ := Subgroup.normal_goursatSnd (u2Subdirect_surj_snd G)
      have heq := Nat.card_congr (u2GoursatEquiv G).toEquiv
      rw [hidx] at heq
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (u2LK_le_u2L G)).toEquiv, heq, ← h2m] at hq
      linarith
    have hLK_eq : u2LK G = circleCyclic (2 * m) := by
      rw [h2m]; exact eq_circleCyclic_of_finite (u2LK G)
    have hL_eq : u2L G = circleCyclic (6 * m) := by
      rw [← hcard_L_mul]; exact eq_circleCyclic_of_finite (u2L G)
    have hrot2 : Quaternion.binaryDihedralUnitaryRotation 2 = Quaternion.unitI := by
      apply Subtype.ext; rw [Quaternion.coe_binaryDihedralUnitaryRotation]
      ext <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hI_RK : e Quaternion.unitI ∈ u2RK G := by
      rw [hRK_eq, ← Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup 2]
      exact ⟨Quaternion.unitI, hrot2 ▸ Quaternion.binaryDihedralUnitaryRotation_mem 2, rfl⟩
    have hJ_RK : e Quaternion.unitJ ∈ u2RK G := by
      rw [hRK_eq, ← Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup 2]
      exact ⟨Quaternion.unitJ, Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2, rfl⟩
    have hm_odd : Odd m := odd_of_isSmallU2_unitJ hG hJ_RK hm_pos (le_of_eq hLK_eq.symm)
    have hw0_R : e tetraQuatW0 ∈ u2R G := by
      rw [hR]; exact ⟨tetraQuatW0, tetraQuatW0_mem_binaryTetrahedralSubgroup, rfl⟩
    have hw0_not_RK : e tetraQuatW0 ∉ u2RK G := fun hm ↦ by
      rw [hRK_eq, ← Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup 2]
        at hm
      rcases hm with ⟨q, hq, hqeq⟩
      have hre := congrArg (fun u : UQ ↦ (u : ℍ[ℝ]).re) (e.injective hqeq)
      rw [coe_tetraQuatW0] at hre
      rcases q8_re_mem hq with h | h | h <;> linarith
    classical
    have _ := Subgroup.normal_goursatFst (u2Subdirect_surj_fst G)
    have _ := Subgroup.normal_goursatSnd (u2Subdirect_surj_snd G)
    have _ : Fintype (u2R G ⧸ (u2RK G).subgroupOf (u2R G)) := Fintype.ofFinite _
    have hcR3 : Fintype.card (u2R G ⧸ (u2RK G).subgroupOf (u2R G)) = 3 := by
      simpa [Nat.card_eq_fintype_card] using hidx
    let wR : u2R G ⧸ (u2RK G).subgroupOf (u2R G) := QuotientGroup.mk ⟨e tetraQuatW0, hw0_R⟩
    have hwR_ne1 : wR ≠ 1 := fun h1 ↦ hw0_not_RK ((QuotientGroup.eq_one_iff
      (N := (u2RK G).subgroupOf (u2R G)) ⟨e tetraQuatW0, hw0_R⟩).mp h1)
    have hwR_sq : wR ^ 2 ≠ 1 := fun h1 ↦ by
      have hw3 : wR ^ 3 = 1 := by
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
        have : (⟨e tetraQuatW0, hw0_R⟩ : u2R G) ^ 3 = 1 :=
          Subtype.ext (by change (e tetraQuatW0) ^ 3 = 1; rw [← map_pow, tetraQuatW0_cube, map_one])
        rw [this]; exact one_mem _
      exact hwR_ne1 (by simpa [h1, hw3] using show wR = wR ^ 3 * (wR ^ 2)⁻¹ by group)
    have hwR_univ : (Finset.univ : Finset (u2R G ⧸ (u2RK G).subgroupOf (u2R G))) =
        {1, wR, wR ^ 2} := by
      symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      have hdisj1 : wR ∉ ({wR ^ 2} : Finset _) := fun h ↦ by
        rw [Finset.mem_singleton] at h
        exact hwR_ne1 (by simpa [sq] using (congrArg (· * wR⁻¹) h).symm)
      have hdisj0 : (1 : u2R G ⧸ (u2RK G).subgroupOf (u2R G)) ∉ ({wR, wR ^ 2} : Finset _) := by
        simp [hwR_ne1.symm, hwR_sq.symm]
      rw [Finset.card_insert_of_notMem hdisj0,
        Finset.card_pair (fun h ↦ hdisj1 (Finset.mem_singleton.mpr h)), Finset.card_univ, hcR3]
    have h3m : 3 ∣ m := by
      by_contra hn3
      have hc3_L : circleGen 3 ∈ u2L G := by
        rw [hL_eq]; exact (@circleCyclic_dvd_le 3 (6 * m) (by omega) ⟨2 * m, by ring⟩)
          (circleCyclic_def 3 ▸ Subgroup.mem_zpowers (circleGen 3))
      have hc3_not_LK : circleGen 3 ∉ u2LK G := fun hm ↦ by
        rw [hLK_eq] at hm
        have hpow := mem_circleCyclic_pow_eq_one hm
        have h3_dvd : 3 ∣ 2 * m := by
          simpa [orderOf_circleGen (by decide : 0 < 3)] using orderOf_dvd_of_pow_eq_one hpow
        exact hn3 ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3_dvd)
      have hϕ_eq : ∃ t : ℕ, (t = 1 ∨ t = 2) ∧
          u2GoursatEquiv G (QuotientGroup.mk ⟨circleGen 3, hc3_L⟩) = wR ^ t := by
        have hmem := hwR_univ ▸ Finset.mem_univ
          (u2GoursatEquiv G (QuotientGroup.mk ⟨circleGen 3, hc3_L⟩))
        rcases Finset.mem_insert.mp hmem with h1 | hmem'
        · exfalso; exact hc3_not_LK ((QuotientGroup.eq_one_iff
            (N := (u2LK G).subgroupOf (u2L G)) ⟨circleGen 3, hc3_L⟩).mp
            ((u2GoursatEquiv G).injective (h1.trans (map_one _).symm)))
        · rcases Finset.mem_insert.mp hmem' with h1 | h2
          · exact ⟨1, .inl rfl, by simpa using h1⟩
          · exact ⟨2, .inr rfl, Finset.mem_singleton.mp h2⟩
      rcases hϕ_eq with ⟨t, ht12, ht_eq⟩
      have hwt_mem : (circleGen 3, e (tetraQuatW0 ^ t)) ∈ u2CoverPreimage G := by
        rw [mem_u2CoverPreimage_iff_goursat]
        have hwtR : e (tetraQuatW0 ^ t) ∈ u2R G := by rw [map_pow]; exact pow_mem hw0_R t
        refine ⟨hc3_L, hwtR, ?_⟩
        rw [ht_eq]
        change (QuotientGroup.mk ⟨e tetraQuatW0, hw0_R⟩ :
            u2R G ⧸ (u2RK G).subgroupOf (u2R G)) ^ t =
          QuotientGroup.mk ⟨e (tetraQuatW0 ^ t), hwtR⟩
        rw [← QuotientGroup.mk_pow]; congr 1; exact Subtype.ext (map_pow e _ t).symm
      have hreR : ((tetraQuatW0 ^ t : UQ) : ℍ[ℝ]).re = -1 / 2 := by
        rcases ht12 with rfl | rfl
        · simp [coe_tetraQuatW0]; norm_num
        · have hre2 : ((tetraQuatW0 ^ 2 : UQ) : ℍ[ℝ]).re = -1 / 2 := by
            simp [sq]; norm_num
          rw [hre2]
      exact absurd_smallU2_re_neg_half hG hwt_mem rfl hreR
    set d := m.factorization 3
    have hd_pos : 1 ≤ d :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hm_pos.ne').mp h3m
    set k := d + 1
    set l := m / 3 ^ d
    have hm_fac : 3 ^ d * l = m := Nat.ordProj_mul_ordCompl_eq_self m 3
    have hl_odd : Odd l := (Nat.odd_mul.mp (hm_fac ▸ hm_odd)).2
    have hl_cop : Nat.Coprime l 3 := (Nat.coprime_ordCompl Nat.prime_three hm_pos.ne').symm
    have hk2 : 2 ≤ k := by omega
    have h3k : 3 ^ (k - 1) * l = m := by simpa [k] using hm_fac
    have h3kl : 2 * 3 ^ (k - 1) * l = 2 * m := by rw [← h3k]; ring
    have h6m_eq : 6 * m = 2 * l * 3 ^ k := by
      calc 6 * m = 2 * 3 * (3 ^ (k - 1) * l) := by rw [← h3k]
        _ = 2 * l * (3 ^ (k - 1) * 3) := by ring
        _ = 2 * l * 3 ^ k := by rw [← pow_succ, show k - 1 + 1 = k by omega]
    have hG_card : Nat.card G = 8 * 3 ^ k * l := by
      have hcP := natCard_u2CoverPreimage_eq_two_mul G
      have hcL := natCard_u2L_mul_u2RK G
      rw [hcard_L_mul, hcard_RK] at hcL
      have hmul : 2 * Nat.card G = 2 * (8 * 3 ^ k * l) := by
        rw [← hcP, hcL, h6m_eq]; ring
      exact Nat.mul_left_cancel (by decide : 0 < 2) hmul
    have hz_L : circleGen (3 ^ k) ∈ u2L G := by
      rw [hL_eq, h6m_eq]
      exact (@circleCyclic_dvd_le (3 ^ k) (2 * l * 3 ^ k)
          (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hl_odd.pos) (pow_pos (by decide : 0 < 3) k))
          ⟨2 * l, by ring⟩)
        (circleCyclic_def (3 ^ k) ▸ Subgroup.mem_zpowers (circleGen (3 ^ k)))
    have hz_not_LK : circleGen (3 ^ k) ∉ u2LK G := fun hm ↦ by
      rw [hLK_eq] at hm
      have hpow := mem_circleCyclic_pow_eq_one hm
      have hdvd : 3 ^ k ∣ 2 * m := by
        simpa [orderOf_circleGen (pow_pos (by decide : 0 < 3) k)] using
          orderOf_dvd_of_pow_eq_one hpow
      have hdvd2 : 3 ∣ 2 * l := (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 3) (k - 1))).mp
        (by rwa [show 3 ^ (k - 1) * 3 = 3 ^ k by rw [← pow_succ, show k - 1 + 1 = k by omega],
          show 3 ^ (k - 1) * (2 * l) = 2 * m by rw [← h3k]; ring])
      have h3l : 3 ∣ l := (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left hdvd2
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hl_cop.symm) h3l
    have hϕ_eq : ∃ t : ℕ, (t = 1 ∨ t = 2) ∧
        u2GoursatEquiv G (QuotientGroup.mk ⟨circleGen (3 ^ k), hz_L⟩) = wR ^ t := by
      have hmem := hwR_univ ▸ Finset.mem_univ
        (u2GoursatEquiv G (QuotientGroup.mk ⟨circleGen (3 ^ k), hz_L⟩))
      rcases Finset.mem_insert.mp hmem with h1 | hmem'
      · exfalso; exact hz_not_LK ((QuotientGroup.eq_one_iff
          (N := (u2LK G).subgroupOf (u2L G)) ⟨circleGen (3 ^ k), hz_L⟩).mp
          ((u2GoursatEquiv G).injective (h1.trans (map_one _).symm)))
      · rcases Finset.mem_insert.mp hmem' with h1 | h2
        · exact ⟨1, .inl rfl, by simpa using h1⟩
        · exact ⟨2, .inr rfl, Finset.mem_singleton.mp h2⟩
    have hl_LK : circleGen l ∈ u2LK G := by
      rw [hLK_eq, ← h3kl]
      exact (@circleCyclic_dvd_le l (2 * 3 ^ (k - 1) * l)
          (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (pow_pos (by decide : 0 < 3) (k - 1)))
            hl_odd.pos)
          ⟨2 * 3 ^ (k - 1), by ring⟩)
        (circleCyclic_def l ▸ Subgroup.mem_zpowers (circleGen l))
    rcases hϕ_eq with ⟨t, rfl | rfl, ht_eq⟩
    · refine ⟨k, l, 1, hk2, hl_odd, hl_cop, ?_⟩
      have hle_tw : smallTetrahedralTwistedU2 k l ≤ G := by
        rw [smallTetrahedralTwistedU2_def, Subgroup.closure_le]
        rintro u (rfl | rfl | rfl | rfl)
        · rw [tetraTwistedGenX_def, quatToU2Hom_eq_u2CoverHom]
          exact (mem_u2CoverPreimage G _).mp ((mem_u2RK G _).mp hI_RK)
        · rw [tetraTwistedGenY_def, quatToU2Hom_eq_u2CoverHom]
          exact (mem_u2CoverPreimage G _).mp ((mem_u2RK G _).mp hJ_RK)
        · rw [tetraTwistedGenZ_def]
          apply (mem_u2CoverPreimage G _).mp
          rw [mem_u2CoverPreimage_iff_goursat]
          exact ⟨hz_L, hw0_R, by simpa [wR] using ht_eq⟩
        · rw [tetraTwistedGenW_def]
          exact (mem_u2CoverPreimage G _).mp ((mem_u2LK G _).mp hl_LK)
      have hcard_tw := (smallTetrahedralTwistedU2_card_and_equiv k l hk2 hl_odd hl_cop).1
      rw [show (MulAut.conj (1 : U2)).toMonoidHom = MonoidHom.id _ by ext x; simp,
        Subgroup.map_id]
      exact (Subgroup.eq_of_le_of_card_ge hle_tw (by rw [hcard_tw, hG_card])).symm
    · let s := Quaternion.octahedralGen
      let P : U2 := su2ToU2Hom (e s)
      let G' := G.map (MulAut.conj P).toMonoidHom
      refine ⟨k, l, P, hk2, hl_odd, hl_cop, ?_⟩
      have hs_conj_i : s⁻¹ * Quaternion.unitI * s = Quaternion.unitI := by
        apply Subtype.ext; simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
        ext <;> simp [s, Quaternion.coe_octahedralGen, Quaternion.coe_unitI]
        ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
      have hs_conj_j : s⁻¹ * Quaternion.unitJ * s = -Quaternion.unitK := by
        apply Subtype.ext; simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
        ext <;> simp [s, Quaternion.coe_octahedralGen, Quaternion.coe_unitJ,
          Quaternion.coe_unitK, Unitary.coe_neg]
        ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
      have hs_conj_w0 : s * tetraQuatW0 ^ 2 * s⁻¹ = tetraQuatW0 * (-Quaternion.unitK) := by
        apply Subtype.ext; simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
        ext <;> simp [s, Quaternion.coe_octahedralGen, coe_tetraQuatW0, Quaternion.coe_unitK, sq,
          Unitary.coe_neg] <;> ring_nf <;> rw [Real.sq_sqrt (by norm_num)] <;> ring
      have hK_RK : e Quaternion.unitK ∈ u2RK G := by
        have heq : e Quaternion.unitI * e Quaternion.unitJ = e Quaternion.unitK := by
          rw [← map_mul]; congr 1; apply Subtype.ext; ext <;> simp
        exact heq ▸ mul_mem hI_RK hJ_RK
      have hI_RK' : e Quaternion.unitI ∈ u2RK G' := by
        rw [mem_u2RK, u2CoverPreimage_conj_quat s 1 (e Quaternion.unitI)]
        have heq : e s⁻¹ * e Quaternion.unitI * e s = e Quaternion.unitI := by
          rw [← map_mul, ← map_mul, hs_conj_i]
        rw [heq]; exact (mem_u2RK G _).mp hI_RK
      have hJ_RK' : e Quaternion.unitJ ∈ u2RK G' := by
        rw [mem_u2RK, u2CoverPreimage_conj_quat s 1 (e Quaternion.unitJ)]
        have heq : e s⁻¹ * e Quaternion.unitJ * e s = (e Quaternion.unitK)⁻¹ := by
          rw [← map_mul, ← map_mul, hs_conj_j, ← map_inv]
          congr 1; apply Subtype.ext; rw [← Unitary.star_eq_inv, Unitary.coe_star]
          ext <;> simp [Unitary.coe_neg]
        rw [heq]; exact (mem_u2RK G _).mp (inv_mem hK_RK)
      have hK_RK' : e Quaternion.unitK ∈ u2RK G' := by
        have heq : e Quaternion.unitI * e Quaternion.unitJ = e Quaternion.unitK := by
          rw [← map_mul]; congr 1; apply Subtype.ext; ext <;> simp
        exact heq ▸ mul_mem hI_RK' hJ_RK'
      have hz_tw_G' : (circleGen (3 ^ k), e tetraQuatW0) ∈ u2CoverPreimage G' := by
        have hwt2 : (circleGen (3 ^ k), e (tetraQuatW0 ^ 2)) ∈ u2CoverPreimage G := by
          rw [mem_u2CoverPreimage_iff_goursat]
          have hw2R : e (tetraQuatW0 ^ 2) ∈ u2R G := by rw [map_pow]; exact pow_mem hw0_R 2
          refine ⟨hz_L, hw2R, ?_⟩
          rw [ht_eq]
          change (QuotientGroup.mk ⟨e tetraQuatW0, hw0_R⟩ :
              u2R G ⧸ (u2RK G).subgroupOf (u2R G)) ^ 2 =
            QuotientGroup.mk ⟨e (tetraQuatW0 ^ 2), hw2R⟩
          rw [← QuotientGroup.mk_pow]; congr 1; exact Subtype.ext (map_pow e _ 2).symm
        have hstep1 : (circleGen (3 ^ k), e (tetraQuatW0 * (-Quaternion.unitK))) ∈
            u2CoverPreimage G' := by
          rw [u2CoverPreimage_conj_quat s]
          have heq : e s⁻¹ * e (tetraQuatW0 * (-Quaternion.unitK)) * e s = e (tetraQuatW0 ^ 2) := by
            rw [← map_mul, ← map_mul]
            congr 1
            have : s⁻¹ * (s * tetraQuatW0 ^ 2 * s⁻¹) * s = tetraQuatW0 ^ 2 := by group
            rwa [hs_conj_w0] at this
          rw [heq]; exact hwt2
        have hmul : (circleGen (3 ^ k), e (tetraQuatW0 * (-Quaternion.unitK))) *
            ((1 : Circle), e Quaternion.unitK) ∈ u2CoverPreimage G' :=
          mul_mem hstep1 ((mem_u2RK G' _).mp hK_RK')
        have heq_w0 :
            e (tetraQuatW0 * (-Quaternion.unitK)) * e Quaternion.unitK = e tetraQuatW0 := by
          rw [← map_mul]; congr 1; apply Subtype.ext
          ext <;> simp [coe_tetraQuatW0, Quaternion.coe_unitK, Unitary.coe_neg]
        have hmul' : (circleGen (3 ^ k),
            e (tetraQuatW0 * (-Quaternion.unitK)) * e Quaternion.unitK) ∈ u2CoverPreimage G' := by
          simpa using hmul
        rwa [heq_w0] at hmul'
      have hle_tw : smallTetrahedralTwistedU2 k l ≤ G' := by
        rw [smallTetrahedralTwistedU2_def, Subgroup.closure_le]
        rintro u (rfl | rfl | rfl | rfl)
        · rw [tetraTwistedGenX_def, quatToU2Hom_eq_u2CoverHom]
          exact (mem_u2CoverPreimage G' _).mp ((mem_u2RK G' _).mp hI_RK')
        · rw [tetraTwistedGenY_def, quatToU2Hom_eq_u2CoverHom]
          exact (mem_u2CoverPreimage G' _).mp ((mem_u2RK G' _).mp hJ_RK')
        · rw [tetraTwistedGenZ_def]
          exact (mem_u2CoverPreimage G' _).mp hz_tw_G'
        · rw [tetraTwistedGenW_def]
          refine Subgroup.mem_map.mpr ⟨u2CoverHom (circleGen l, 1),
            (mem_u2CoverPreimage G _).mp ((mem_u2LK G _).mp hl_LK), ?_⟩
          dsimp [P]; rw [← u2CoverHom_one_left, ← map_inv, ← map_mul, ← map_mul]
          congr 1; ext <;> simp
      have hcard_G' : Nat.card G' = Nat.card G :=
        Nat.card_congr (MulEquiv.subgroupMap (MulAut.conj P) G).toEquiv.symm
      have _ : Finite G' :=
        Finite.of_surjective _ ((MulAut.conj P).toMonoidHom.subgroupMap_surjective G)
      have hcard_tw := (smallTetrahedralTwistedU2_card_and_equiv k l hk2 hl_odd hl_cop).1
      exact (Subgroup.eq_of_le_of_card_ge hle_tw (by rw [hcard_tw, hcard_G', hG_card])).symm
  · left
    have hcard_RK : Nat.card (u2RK G) = 24 := by omega
    have hRK_eq : u2RK G = u2R G :=
      Subgroup.eq_of_le_of_card_ge hRK_le_R (by rw [hcard_R, hcard_RK])
    obtain ⟨hG_prod, h2L⟩ := eq_u2ProdSubgroup_of_u2RK_eq_u2R hRK_eq
    set m := Nat.card (u2L G) / 2
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd Nat.card_pos h2L) (by decide)
    have h2m : 2 * m = Nat.card (u2L G) := Nat.mul_div_cancel' h2L
    have hL_cyc : u2L G = circleCyclic (2 * m) := by
      rw [h2m]; exact eq_circleCyclic_of_finite (u2L G)
    have hLK_ge : circleCyclic (2 * m) ≤ u2LK G := by
      rw [← hL_cyc]; intro z hz; rcases (mem_u2L G z).mp hz with ⟨r, hr⟩
      have hrK : r ∈ u2RK G := hRK_eq.symm ▸ (mem_u2R G r).mpr ⟨z, hr⟩
      simpa using mul_mem hr (inv_mem ((mem_u2RK G r).mp hrK))
    have hJ_RK : e Quaternion.unitJ ∈ u2RK G := by
      rw [hRK_eq, hR]; exact ⟨Quaternion.unitJ,
        Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
          (Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2), rfl⟩
    have hw0_RK : e tetraQuatW0 ∈ u2RK G := by
      rw [hRK_eq, hR]; exact ⟨tetraQuatW0, tetraQuatW0_mem_binaryTetrahedralSubgroup, rfl⟩
    have hodd_m : Odd m := odd_of_isSmallU2_unitJ hG hJ_RK hm_pos hLK_ge
    have hn3 : ¬ 3 ∣ m := not_three_dvd_of_isSmallU2_w0 hG hw0_RK hm_pos hLK_ge
    have hcop6 : Nat.Coprime m 6 :=
      (hodd_m.coprime_two_right).mul_right
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hn3).symm
    exact ⟨m, hm_pos, hcop6, by rw [hG_prod, hR, smallTetrahedralProdU2_def]⟩

/-! ### 3. Main Classification Theorems (`thm:sfs` and `rem:GxC`) -/

/-- Note on the `q = 1` dihedral overlap: the binary dihedral subgroup of parameter `q = 1`
(`BD_2`) is abelian of order `4` and conjugate in `SU(2)` to `su2CyclicSubgroup 4 ≤ SU2.torus`,
so any small subgroup of `U(2)` projecting to a conjugate of `BD_2` is conjugate to a cyclic
group `cyclicSubgroupU2 n q'`. -/
theorem smallU2_q_one_binaryDihedral_isCyclic (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ))
    [Finite G] (hG : IsSmallU2 G)
    (hR : u2R G = TauCeti.SU2.binaryDihedralSubgroup 1) :
    ∃ (P : Matrix.unitaryGroup (Fin 2) ℂ) (n q' : ℕ), 2 ≤ n ∧ 0 < q' ∧ q' < n ∧ Nat.Coprime n q' ∧
      G.map (MulAut.conj P).toMonoidHom = cyclicSubgroupU2 n q' := by
  let _ : Finite (u2R G) := finite_u2R G
  let u : UQ := ⟨⟨Real.sqrt 2 / 2, 0, 0, Real.sqrt 2 / 2⟩,
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by
      simp only [Quaternion.normSq_def']
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)])⟩
  let P : U2 := su2ToU2Hom (Quaternion.unitaryEquivSpecialUnitaryGroup u)
  let G' := G.map (MulAut.conj P).toMonoidHom
  have _ : Finite G' :=
    Finite.of_surjective _ ((MulAut.conj P).toMonoidHom.subgroupMap_surjective G)
  have hG' : IsSmallU2 G' := (isSmallU2_conj G P).mpr hG
  have hdiag : u2R G' ≤ SU2.torus := by
    rw [u2R_conj_su2, hR,
      ← Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup 1,
      Quaternion.binaryDihedralUnitarySubgroup_eq_closure 1, MonoidHom.map_closure,
      MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨q, rfl | rfl, rfl⟩, rfl⟩
    · have hrot1 : Quaternion.binaryDihedralUnitaryRotation 1 = -1 := by
        apply Subtype.ext; rw [Quaternion.coe_binaryDihedralUnitaryRotation]
        ext <;> simp [Real.cos_pi, Real.sin_pi, Unitary.coe_neg]
      rw [hrot1]
      change (MulAut.conj (Quaternion.unitaryEquivSpecialUnitaryGroup u))
        (Quaternion.unitaryEquivSpecialUnitaryGroup (-1)) ∈ SU2.torus
      rw [MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]
      have hu_neg : u * (-1 : UQ) * u⁻¹ = (-1 : UQ) := by simp
      rw [hu_neg, SU2.mem_torus_iff, Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply,
        Quaternion.toComplexMatrix_apply]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [Unitary.coe_neg] at hij ⊢
    · have hu_conj : u * Quaternion.unitJ * u⁻¹ = -Quaternion.unitI := by
        apply Subtype.ext; simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
        ext <;> simp [u, Quaternion.coe_unitJ, Quaternion.coe_unitI, Unitary.coe_neg]
        ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
      change (MulAut.conj (Quaternion.unitaryEquivSpecialUnitaryGroup u))
        (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ) ∈ SU2.torus
      rw [MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul, hu_conj,
        SU2.mem_torus_iff, Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply,
        Quaternion.toComplexMatrix_apply]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [Unitary.coe_neg, Quaternion.coe_unitI] at hij ⊢
  rcases isSmallU2_diagonal_eq_cyclicSubgroupU2 G' hG' hdiag with hbot |
      ⟨n, q', hn2, hq0, hqn, hcop, hG'eq⟩
  · exfalso
    have _ : Finite (u2R G') := finite_u2R G'
    have hR_sub : (u2R G' : Set SU2) ⊆ ({1, Matrix.su2NegOne} : Set SU2) := fun r hr ↦ by
      rcases (mem_u2R G' r).mp hr with ⟨z, hz⟩
      rw [mem_u2CoverPreimage, hbot, Subgroup.mem_bot,
        ← MonoidHom.mem_ker, mem_ker_u2CoverHom] at hz
      rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have hcard_le : Nat.card (u2R G') ≤ 2 := by
      have h2 : ({1, Matrix.su2NegOne} : Set SU2).ncard ≤ 2 := by
        simpa [Set.ncard_singleton] using Set.ncard_insert_le (1 : SU2) {Matrix.su2NegOne}
      exact (Nat.card_coe_set_eq (u2R G' : Set SU2)).symm.trans_le
        ((Set.ncard_le_ncard hR_sub (Set.toFinite _)).trans h2)
    have hcard_R' : Nat.card (u2R G') = 4 := by
      rw [u2R_conj_su2, ← Nat.card_congr
        (Subgroup.equivMapOfInjective (u2R G) _ (MulAut.conj _).injective).toEquiv,
        hR, TauCeti.SU2.natCard_binaryDihedralSubgroup]
    omega
  · exact ⟨P, n, q', hn2, hq0, hqn, hcop, hG'eq⟩

/-- **Theorem 4.1 (`thm:sfs`) in `U(2)`**: every finite small subgroup `G ≤ U(2)` is conjugate in
`U(2)` to one of the canonical families (`⊥`, `C_{n,q}`, `BD_{2q} × C_m`,
`D_{2^k(2r+1)} × C_l`, `BT × C_m`, `P'_{8·3^k} × C_l`, `BO × C_m`, `BI × C_m`). -/
theorem isSmallU2_classification (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) [Finite G]
    (hG : IsSmallU2 G) :
    G = ⊥ ∨
    (∃ P : Matrix.unitaryGroup (Fin 2) ℂ,
      (∃ (n q : ℕ), 2 ≤ n ∧ 0 < q ∧ q < n ∧ Nat.Coprime n q ∧
        G.map (MulAut.conj P).toMonoidHom = cyclicSubgroupU2 n q) ∨
      (∃ (q m : ℕ) (_ : NeZero q), 2 ≤ q ∧ 0 < m ∧ Nat.Coprime m (2 * q) ∧
        G.map (MulAut.conj P).toMonoidHom = smallDihedralProdU2 q m) ∨
      (∃ (k r l : ℕ), 3 ≤ k ∧ 1 ≤ r ∧ Odd l ∧ Nat.Coprime l (2 * r + 1) ∧
        G.map (MulAut.conj P).toMonoidHom = smallDihedralTwistedU2 k r l) ∨
      (∃ m : ℕ, 0 < m ∧ Nat.Coprime m 6 ∧
        G.map (MulAut.conj P).toMonoidHom = smallTetrahedralProdU2 m) ∨
      (∃ k l : ℕ, 2 ≤ k ∧ Odd l ∧ Nat.Coprime l 3 ∧
        G.map (MulAut.conj P).toMonoidHom = smallTetrahedralTwistedU2 k l) ∨
      (∃ m : ℕ, 0 < m ∧ Nat.Coprime m 6 ∧
        G.map (MulAut.conj P).toMonoidHom = smallOctahedralU2 m) ∨
      (∃ m : ℕ, 0 < m ∧ Nat.Coprime m 30 ∧
        G.map (MulAut.conj P).toMonoidHom = smallIcosahedralU2 m)) := by
  let _ : Finite (u2R G) := finite_u2R G
  rcases Matrix.eq_bot_or_exists_conj_finiteSubgroup_specialUnitaryGroup (u2R G) with
    hR_bot | ⟨Q, hQ⟩
  · have hle : u2R G ≤ SU2.torus := by rw [hR_bot]; exact bot_le
    rcases isSmallU2_diagonal_eq_cyclicSubgroupU2 G hG hle with
      hbot | ⟨n, q, hn2, hq0, hqn, hcop, hGeq⟩
    · exact .inl hbot
    · refine .inr ⟨1, .inl ⟨n, q, hn2, hq0, hqn, hcop, ?_⟩⟩
      rw [show (MulAut.conj (1 : U2)).toMonoidHom = MonoidHom.id _ by ext x; simp,
        Subgroup.map_id]
      exact hGeq
  · let P0 : U2 := su2ToU2Hom Q
    let G' := G.map (MulAut.conj P0).toMonoidHom
    have _ : Finite G' :=
      Finite.of_surjective _ ((MulAut.conj P0).toMonoidHom.subgroupMap_surjective G)
    have hG' : IsSmallU2 G' := (isSmallU2_conj G P0).mpr hG
    have hR' : u2R G' = (u2R G).map (MulAut.conj Q).toMonoidHom := u2R_conj_su2 Q
    rcases hQ with ⟨q, hq2, hCyc⟩ | ⟨q, hq0, hq2, hBD⟩ | hBT | hBO | hBI
    · have hle : u2R G' ≤ SU2.torus := by
        rw [hR', hCyc, Quaternion.map_unitaryEquivSpecialUnitaryGroup_cyclicUnitarySubgroup]
        rw [Subgroup.zpowers_le, SU2.mem_torus_iff]
        intro i j hij; fin_cases i <;> fin_cases j <;>
          simp [SU2.coe_torusExp] at hij ⊢
      rcases isSmallU2_diagonal_eq_cyclicSubgroupU2 G' hG' hle with
        hbot | ⟨n, q', hn2, hq'0, hq'n, hcop, hG'eq⟩
      · left
        have hcard : Nat.card G = 1 := by
          have hc := Nat.card_congr (MulEquiv.subgroupMap (MulAut.conj P0) G).toEquiv.symm
          change Nat.card G' = Nat.card G at hc
          rw [hbot, Subgroup.card_bot] at hc; exact hc.symm
        exact Subgroup.eq_bot_of_card_eq G hcard
      · exact .inr ⟨P0, .inl ⟨n, q', hn2, hq'0, hq'n, hcop, hG'eq⟩⟩
    · rcases classify_binaryDihedral hG' hq2 (hR'.trans hBD) with
        ⟨m, hm, hcop, hG'eq⟩ | ⟨k, r, l, hk3, hr1, hl_odd, hl_cop, _, hG'eq⟩
      · exact .inr ⟨P0, .inr (.inl ⟨q, m, hq0, hq2, hm, hcop, hG'eq⟩)⟩
      · exact .inr ⟨P0, .inr (.inr (.inl ⟨k, r, l, hk3, hr1, hl_odd, hl_cop, hG'eq⟩))⟩
    · rcases classify_binaryTetrahedral hG' (hR'.trans hBT) with
        ⟨m, hm, hcop6, hG'eq⟩ | ⟨k, l, P1, hk2, hl_odd, hl_cop, hG''eq⟩
      · exact .inr ⟨P0, .inr (.inr (.inr (.inl ⟨m, hm, hcop6, hG'eq⟩)))⟩
      · refine .inr ⟨P1 * P0, .inr (.inr (.inr (.inr (.inl ⟨k, l, hk2, hl_odd, hl_cop, ?_⟩))))⟩
        rwa [show (MulAut.conj (P1 * P0)).toMonoidHom =
            (MulAut.conj P1).toMonoidHom.comp (MulAut.conj P0).toMonoidHom by
              ext x; simp [MulAut.conj_apply, mul_assoc],
          ← Subgroup.map_map]
    · obtain ⟨m, hm, hcop6, hG'eq⟩ := classify_binaryOctahedral hG' (hR'.trans hBO)
      exact .inr ⟨P0, .inr (.inr (.inr (.inr (.inr (.inl ⟨m, hm, hcop6, hG'eq⟩)))))⟩
    · obtain ⟨m, hm, hcop30, hG'eq⟩ := classify_binaryIcosahedral hG' (hR'.trans hBI)
      exact .inr ⟨P0, .inr (.inr (.inr (.inr (.inr (.inr ⟨m, hm, hcop30, hG'eq⟩)))))⟩

/-- **Theorem 4.1 (`thm:sfs`) in `GL(2, ℂ)`**: every finite small subgroup `G ≤ GL(2, ℂ)` is
conjugate in `GL(2, ℂ)` to `⊥` or to the `GL(2, ℂ)`-image of one of the seven explicit small
unitary families (`C_{n,q}`, `BD_{2q} × C_m`, `D_{2^k(2r+1)} × C_l`, `BT × C_m`,
`P'_{8·3^k} × C_l`, `BO × C_m`, `BI × C_m`). -/
theorem isSmallGL2_classification (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ))
    [Finite G] (hG : IsSmallGL2 G) :
    G = ⊥ ∨
    (∃ P : Matrix.GeneralLinearGroup (Fin 2) ℂ,
      (∃ (n q : ℕ), 2 ≤ n ∧ 0 < q ∧ q < n ∧ Nat.Coprime n q ∧
        G.map (MulAut.conj P).toMonoidHom = (cyclicSubgroupU2 n q).map u2ToGL2Hom) ∨
      (∃ (q m : ℕ) (_ : NeZero q), 2 ≤ q ∧ 0 < m ∧ Nat.Coprime m (2 * q) ∧
        G.map (MulAut.conj P).toMonoidHom = (smallDihedralProdU2 q m).map u2ToGL2Hom) ∨
      (∃ (k r l : ℕ), 3 ≤ k ∧ 1 ≤ r ∧ Odd l ∧ Nat.Coprime l (2 * r + 1) ∧
        G.map (MulAut.conj P).toMonoidHom = (smallDihedralTwistedU2 k r l).map u2ToGL2Hom) ∨
      (∃ m : ℕ, 0 < m ∧ Nat.Coprime m 6 ∧
        G.map (MulAut.conj P).toMonoidHom = (smallTetrahedralProdU2 m).map u2ToGL2Hom) ∨
      (∃ k l : ℕ, 2 ≤ k ∧ Odd l ∧ Nat.Coprime l 3 ∧
        G.map (MulAut.conj P).toMonoidHom = (smallTetrahedralTwistedU2 k l).map u2ToGL2Hom) ∨
      (∃ m : ℕ, 0 < m ∧ Nat.Coprime m 6 ∧
        G.map (MulAut.conj P).toMonoidHom = (smallOctahedralU2 m).map u2ToGL2Hom) ∨
      (∃ m : ℕ, 0 < m ∧ Nat.Coprime m 30 ∧
        G.map (MulAut.conj P).toMonoidHom = (smallIcosahedralU2 m).map u2ToGL2Hom)) := by
  obtain ⟨P, U, _, hU, hPU⟩ := exists_conj_u2_of_isSmallGL2 G hG
  rcases isSmallU2_classification U hU with hbot | ⟨Q, hQ⟩
  · left
    have hcard : Nat.card G = 1 := by
      have hc := Nat.card_congr (MulEquiv.subgroupMap (MulAut.conj P⁻¹) G).toEquiv.symm
      change Nat.card (G.map (MulAut.conj P⁻¹).toMonoidHom) = Nat.card G at hc
      rw [hPU, hbot, Subgroup.map_bot, Subgroup.card_bot] at hc; exact hc.symm
    exact Subgroup.eq_bot_of_card_eq G hcard
  · refine .inr ⟨u2ToGL2Hom Q * P⁻¹, ?_⟩
    have hconj (K : Subgroup U2) (hK : U.map (MulAut.conj Q).toMonoidHom = K) :
        G.map (MulAut.conj (u2ToGL2Hom Q * P⁻¹)).toMonoidHom = K.map u2ToGL2Hom := by
      rw [show (MulAut.conj (u2ToGL2Hom Q * P⁻¹)).toMonoidHom =
          (MulAut.conj (u2ToGL2Hom Q)).toMonoidHom.comp (MulAut.conj P⁻¹).toMonoidHom by
            ext x; simp [MulAut.conj_apply, mul_assoc],
        ← Subgroup.map_map, hPU, ← hK, Subgroup.map_map, Subgroup.map_map]
      congr 1; ext x; simp [MulAut.conj_apply]
    rcases hQ with ⟨n, q, hn2, hq0, hqn, hcop, hK⟩ |
        ⟨q, m, hq0, hq2, hm, hcop, hK⟩ | ⟨k, r, l, hk3, hr1, hl_odd, hl_cop, hK⟩ |
        ⟨m, hm, hcop, hK⟩ | ⟨k, l, hk2, hl_odd, hl_cop, hK⟩ |
        ⟨m, hm, hcop, hK⟩ | ⟨m, hm, hcop, hK⟩
    · exact .inl ⟨n, q, hn2, hq0, hqn, hcop, hconj _ hK⟩
    · exact .inr (.inl ⟨q, m, hq0, hq2, hm, hcop, hconj _ hK⟩)
    · exact .inr (.inr (.inl ⟨k, r, l, hk3, hr1, hl_odd, hl_cop, hconj _ hK⟩))
    · exact .inr (.inr (.inr (.inl ⟨m, hm, hcop, hconj _ hK⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨k, l, hk2, hl_odd, hl_cop, hconj _ hK⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨m, hm, hcop, hconj _ hK⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨m, hm, hcop, hconj _ hK⟩)))))

/-- **Remark 4.2 (`rem:GxC`)**: every nontrivial small finite subgroup `G ≤ U(2)` is either
conjugate to `C_{n,q}`, or isomorphic to `Γ × C_m` with `Nat.Coprime m |Γ|` (`m ≥ 1`, where
`m = 1` recovers `Γ` itself) for `Γ` among `BD_{2q}` (`2 ≤ q`), `D_{2^k(2r+1)}` (`3 ≤ k, 1 ≤ r`),
`BT`, `P'_{8·3^k}` (`2 ≤ k`), `BO`, and `BI`. -/
theorem isSmallU2_directProd_summary (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)) [Finite G]
    (hG : IsSmallU2 G) :
    G = ⊥ ∨
    (∃ (P : Matrix.unitaryGroup (Fin 2) ℂ) (n q : ℕ), 2 ≤ n ∧ 0 < q ∧ q < n ∧ Nat.Coprime n q ∧
      G.map (MulAut.conj P).toMonoidHom = cyclicSubgroupU2 n q) ∨
    (∃ (q m : ℕ), 2 ≤ q ∧ 0 < m ∧ Nat.Coprime m (4 * q) ∧
      Nonempty (QuaternionGroup q × Multiplicative (ZMod m) ≃* G)) ∨
    (∃ (k r l : ℕ), 3 ≤ k ∧ 1 ≤ r ∧ 0 < l ∧ Nat.Coprime l (2 ^ k * (2 * r + 1)) ∧
      Nonempty (DihedralPresented k r × Multiplicative (ZMod l) ≃* G)) ∨
    (∃ m : ℕ, 0 < m ∧ Nat.Coprime m 24 ∧
      Nonempty (Quaternion.binaryTetrahedralSubgroup × Multiplicative (ZMod m) ≃* G)) ∨
    (∃ k l : ℕ, 2 ≤ k ∧ 0 < l ∧ Nat.Coprime l (8 * 3 ^ k) ∧
      Nonempty (TetraPresented k × Multiplicative (ZMod l) ≃* G)) ∨
    (∃ m : ℕ, 0 < m ∧ Nat.Coprime m 48 ∧
      Nonempty (Quaternion.binaryOctahedralSubgroup × Multiplicative (ZMod m) ≃* G)) ∨
    (∃ m : ℕ, 0 < m ∧ Nat.Coprime m 120 ∧
      Nonempty (Quaternion.binaryIcosahedralSubgroup × Multiplicative (ZMod m) ≃* G)) := by
  rcases isSmallU2_classification G hG with hbot | ⟨P, hP⟩
  · exact .inl hbot
  · rcases hP with ⟨n, q, hn2, hq0, hqn, hcop, hK⟩ |
        ⟨q, m, hq0, hq2, hm, hcop, hK⟩ | ⟨k, r, l, hk3, hr1, hl_odd, hl_cop, hK⟩ |
        ⟨m, hm, hcop, hK⟩ | ⟨k, l, hk2, hl_odd, hl_cop, hK⟩ |
        ⟨m, hm, hcop, hK⟩ | ⟨m, hm, hcop, hK⟩
    · exact .inr (.inl ⟨P, n, q, hn2, hq0, hqn, hcop, hK⟩)
    · have hodd : Odd m := odd_of_coprime_even hcop ⟨q, rfl⟩
      have hcop4 : Nat.Coprime m (4 * q) := by
        simpa [show 2 * (2 * q) = 4 * q by ring] using hodd.coprime_two_right.mul_right hcop
      obtain ⟨_, ⟨e⟩⟩ := smallDihedralProdU2_card_and_equiv q m hcop
      exact .inr (.inr (.inl ⟨q, m, hq2, hm, hcop4,
        ⟨(e.trans (MulEquiv.subgroupCongr hK.symm)).trans
          (MulEquiv.subgroupMap (MulAut.conj P) G).symm⟩⟩))
    · have hcop_tw : Nat.Coprime l (2 ^ k * (2 * r + 1)) :=
        (Nat.Coprime.pow_right k hl_odd.coprime_two_right).mul_right hl_cop
      obtain ⟨_, ⟨e⟩⟩ := smallDihedralTwistedU2_card_and_equiv k r l hk3 hl_odd
      exact .inr (.inr (.inr (.inl ⟨k, r, l, hk3, hr1, hl_odd.pos, hcop_tw,
        ⟨(e.trans (MulEquiv.subgroupCongr hK.symm)).trans
          (MulEquiv.subgroupMap (MulAut.conj P) G).symm⟩⟩)))
    · have hodd : Odd m := odd_of_coprime_even hcop ⟨3, rfl⟩
      have hn3 : ¬ 3 ∣ m :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp
          (hcop.coprime_dvd_right ⟨2, rfl⟩).symm
      have hcop24 : Nat.Coprime m 24 := by
        have h8 : Nat.Coprime m (2 ^ 3) := Nat.Coprime.pow_right 3 hodd.coprime_two_right
        have h3 : Nat.Coprime m 3 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hn3 |>.symm
        simpa using h8.mul_right h3
      obtain ⟨_, ⟨e⟩⟩ := smallTetrahedralProdU2_card_and_equiv m hcop
      exact .inr (.inr (.inr (.inr (.inl ⟨m, hm, hcop24,
        ⟨(e.trans (MulEquiv.subgroupCongr hK.symm)).trans
          (MulEquiv.subgroupMap (MulAut.conj P) G).symm⟩⟩))))
    · have hcop_tw : Nat.Coprime l (8 * 3 ^ k) :=
        ((Nat.Coprime.pow_right 3 hl_odd.coprime_two_right).mul_right
          (Nat.Coprime.pow_right k hl_cop))
      obtain ⟨_, ⟨e⟩⟩ := smallTetrahedralTwistedU2_card_and_equiv k l hk2 hl_odd hl_cop
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨k, l, hk2, hl_odd.pos, hcop_tw,
        ⟨(e.trans (MulEquiv.subgroupCongr hK.symm)).trans
          (MulEquiv.subgroupMap (MulAut.conj P) G).symm⟩⟩)))))
    · have hodd : Odd m := odd_of_coprime_even hcop ⟨3, rfl⟩
      have hn3 : ¬ 3 ∣ m :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp
          (hcop.coprime_dvd_right ⟨2, rfl⟩).symm
      have hcop48 : Nat.Coprime m 48 := by
        have h16 : Nat.Coprime m (2 ^ 4) := Nat.Coprime.pow_right 4 hodd.coprime_two_right
        have h3 : Nat.Coprime m 3 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hn3 |>.symm
        simpa using h16.mul_right h3
      obtain ⟨_, ⟨e⟩⟩ := smallOctahedralU2_card_and_equiv m hcop
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨m, hm, hcop48,
        ⟨(e.trans (MulEquiv.subgroupCongr hK.symm)).trans
          (MulEquiv.subgroupMap (MulAut.conj P) G).symm⟩⟩))))))
    · have hodd : Odd m := odd_of_coprime_even hcop ⟨15, rfl⟩
      have hn3 : ¬ 3 ∣ m :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp
          (hcop.coprime_dvd_right ⟨10, rfl⟩).symm
      have hn5 : ¬ 5 ∣ m :=
        (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mp
          (hcop.coprime_dvd_right ⟨6, rfl⟩).symm
      have hcop120 : Nat.Coprime m 120 := by
        have h8 : Nat.Coprime m (2 ^ 3) := Nat.Coprime.pow_right 3 hodd.coprime_two_right
        have h3 : Nat.Coprime m 3 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hn3 |>.symm
        have h5 : Nat.Coprime m 5 :=
          (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hn5 |>.symm
        simpa using (h8.mul_right h3).mul_right h5
      obtain ⟨_, ⟨e⟩⟩ := smallIcosahedralU2_card_and_equiv m hcop
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨m, hm, hcop120,
        ⟨(e.trans (MulEquiv.subgroupCongr hK.symm)).trans
          (MulEquiv.subgroupMap (MulAut.conj P) G).symm⟩⟩))))))

/-- Unconditional non-degenerate witness for `IsSmallU2` and `IsSmallGL2` on the non-abelian
twisted tetrahedral subgroup `P'_{8 · 3^2} × C_5` (order `360`). -/
theorem isSmallGL2_nondegenerate_witness :
    ∃ (G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ)),
      Finite G ∧ IsSmallU2 G ∧ IsSmallGL2 (G.map u2ToGL2Hom) ∧
        Nat.card (G.map u2ToGL2Hom) = 360 := by
  let G := smallTetrahedralTwistedU2 2 5
  have hcard_eq := smallTetrahedralTwistedU2_card_and_equiv 2 5 (by decide) (by decide) (by decide)
  have _ : Finite G := Finite.of_equiv _ hcard_eq.2.some.toEquiv
  have hsmallU2 : IsSmallU2 G :=
    isSmallU2_smallTetrahedralTwistedU2 2 5 (by decide) (by decide) (by decide)
  refine ⟨G, inferInstance, hsmallU2, (isSmallU2_iff_map_gl2 G).mp hsmallU2, ?_⟩
  rw [Nat.card_congr (Subgroup.equivMapOfInjective G u2ToGL2Hom u2ToGL2Hom_injective).toEquiv.symm,
    hcard_eq.1]
  norm_num

end Papers.arxiv_2507_23171
