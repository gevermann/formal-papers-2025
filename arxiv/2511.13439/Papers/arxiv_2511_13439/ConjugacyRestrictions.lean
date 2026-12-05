module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Klanderman, Chloe Lewis, Harlea
   Monson, Koki Shibata, Danika Van Niel, "Characterizing Transfer Systems for Non-Abelian
   Groups", arXiv:2511.13439 (v2), https://arxiv.org/abs/2511.13439v2. Original paper copyright
   (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.GroupTheory.SpecificGroups.Affine
public import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2511_13439.TransferSystem

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.OrderOfElement

/-!
# Conjugacy Restrictions on Non-Abelian Transfer Systems

This module formalizes restrictions due to conjugacy (DTC restrictions) — and an example without
DTC restrictions — for transfer systems on four classes of finite non-abelian lossless groups:
the Frobenius group $F_5$ (`TauCeti.AffineGroup (ZMod 5)`), odd prime-power dihedral groups
$D_{p^n}$, $2$-power dihedral groups $D_{2^n}$ (including $D_8$), and odd prime-power dicyclic
groups $\mathrm{Dic}_{p^n}$ (`QuaternionGroup (p ^ n)`).

## Main declarations

- `Papers.arxiv_2511_13439.f5C2Subgroup`, `Papers.arxiv_2511_13439.f5C2Subgroup_def`,
  `Papers.arxiv_2511_13439.f5C2Subgroup_lt_affineLinearSubgroup`,
  `Papers.arxiv_2511_13439.f5_conj_f5C2Subgroup_eq_of_le_affineLinearSubgroup`,
  `Papers.arxiv_2511_13439.f5_existsUnique_conj_f5C2Subgroup_le`,
  `Papers.arxiv_2511_13439.card_orbit_f5C2Subgroup`,
  `Papers.arxiv_2511_13439.card_orbit_f5AffineLinearSubgroup`,
  `Papers.arxiv_2511_13439.isLossless_f5`,
  `Papers.arxiv_2511_13439.f5_no_dtc_restriction_example`
- `Papers.arxiv_2511_13439.dihedralPrimePow_bot_c2_of_c2_dpk`,
  `Papers.arxiv_2511_13439.dihedralPrimePow_bot_c2_of_c2_dp`,
  `Papers.arxiv_2511_13439.dihedralPrimePow_cpi_dpi_of_dpi_dpi_succ`,
  `Papers.arxiv_2511_13439.dihedralTwoPow_wing_dtc`,
  `Papers.arxiv_2511_13439.dihedralEight_dtc_example`
- `Papers.arxiv_2511_13439.dicyclicWingSubgroup`,
  `Papers.arxiv_2511_13439.dicyclicWingSubgroup_def`,
  `Papers.arxiv_2511_13439.dicyclicPrimePow_c2_c4_of_c4_dicp`,
  `Papers.arxiv_2511_13439.dicyclicPrimePow_c2pni_dicpni_of_dicpni_succ`

## Source correspondence

- `Characterizing_Transfer_Systems_for_Non_Abelian_Groups.tex`
  (arXiv:2511.13439v2):
  - Frobenius group $F_5$ and `\label{fig:F_5DTCrestriction}` (lines 216–253): `f5C2Subgroup`,
    `f5C2Subgroup_lt_affineLinearSubgroup`,
    `f5_conj_f5C2Subgroup_eq_of_le_affineLinearSubgroup`, `f5_existsUnique_conj_f5C2Subgroup_le`,
    `card_orbit_f5C2Subgroup`, `card_orbit_f5AffineLinearSubgroup`, `isLossless_f5`,
    `f5_no_dtc_restriction_example`.
  - `\label{ex: dihedral odds}`, and
    `\label{fig: conj resetrictions for Dp^3}` (lines 258–324):
    `dihedralPrimePow_bot_c2_of_c2_dpk`, `dihedralPrimePow_bot_c2_of_c2_dp`,
    `dihedralPrimePow_cpi_dpi_of_dpi_dpi_succ`.
  - `\label{ex: dihedral evens}`, and
    `\label{fig: d8 dtc restrictions}` (lines 328–417):
    `dihedralTwoPow_wing_dtc`, `dihedralEight_dtc_example`.
  - `\label{ex: Dic p^n}`, and
    `\label{fig: Dic_p restrictions}` (lines 421–505):
    `dicyclicWingSubgroup`, `dicyclicPrimePow_c2_c4_of_c4_dicp`,
    `dicyclicPrimePow_c2pni_dicpni_of_dicpni_succ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_13439

open scoped Pointwise

private lemma isShortEdge_of_card_eq_mul_prime {G : Type*} [Group G] [Finite G]
    {K H : Subgroup G} (hKH : K ≤ H) {p : ℕ} (hp : p.Prime) (hcard : Nat.card H = p * Nat.card K) :
    IsShortEdge K H := by
  rw [isShortEdge_iff]
  have hKpos : 0 < Nat.card K := Nat.card_pos
  refine ⟨lt_of_le_of_ne hKH fun hEq ↦ hp.ne_one <|
    mul_right_cancel₀ hKpos.ne' (by simpa [hEq] using hcard.symm), fun M hKM hMH ↦ ?_⟩
  obtain ⟨d, hd⟩ := Subgroup.card_dvd_of_le hKM.le
  have hd_dvd : d ∣ p := (Nat.mul_dvd_mul_iff_left hKpos).mp
    (by have h2 := Subgroup.card_dvd_of_le hMH.le; rwa [hd, hcard, mul_comm p] at h2)
  rcases hp.eq_one_or_self_of_dvd d hd_dvd with rfl | rfl
  · exact hKM.ne (Subgroup.eq_of_le_of_card_ge hKM.le (by rw [hd, mul_one]))
  · exact hMH.ne (Subgroup.eq_of_le_of_card_ge hMH.le (by rw [hd, hcard, mul_comm]))

private lemma smul_eq_map_conj {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    ConjAct.toConjAct g • H = H.map (MulAut.conj g).toMonoidHom := by
  ext x; simp only [Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, ConjAct.toConjAct_smul_eq_mulAut_conj]

private lemma conjAct_smul_zpowers {G : Type*} [Group G] (g x : G) :
    ConjAct.toConjAct g • Subgroup.zpowers x = Subgroup.zpowers (g * x * g⁻¹) :=
  (smul_eq_map_conj g _).trans (MonoidHom.map_zpowers (MulAut.conj g).toMonoidHom x)

/-! ### 1. Frobenius Group $F_5$: Losslessness and Absence of DTC Restrictions -/

section FrobeniusF5

/-- The unique subgroup of order `2` inside `TauCeti.affineLinearSubgroup (ZMod 5)`, generated by
linear scaling by `-1`. -/
def f5C2Subgroup : Subgroup (TauCeti.AffineGroup (ZMod 5)) :=
  Subgroup.zpowers (SemidirectProduct.inr (-1 : (ZMod 5)ˣ))

/-- Definitional equation for `f5C2Subgroup`. -/
theorem f5C2Subgroup_def :
    f5C2Subgroup = Subgroup.zpowers (SemidirectProduct.inr (-1 : (ZMod 5)ˣ)) := rfl

private lemma card_f5_twenty : Nat.card (TauCeti.AffineGroup (ZMod 5)) = 20 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [TauCeti.card_affineGroup (ZMod 5), Nat.card_zmod]

private lemma card_f5C2Subgroup : Nat.card f5C2Subgroup = 2 := by
  rw [f5C2Subgroup_def, Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [← map_pow, neg_one_sq, map_one]) fun h ↦
    absurd (congrArg Units.val (congrArg SemidirectProduct.right h)) (by decide)

private lemma card_f5C4Subgroup : Nat.card (TauCeti.affineLinearSubgroup (ZMod 5)) = 4 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [TauCeti.card_affineLinearSubgroup (ZMod 5), Nat.card_zmod]

private lemma f5C2Subgroup_le_affineLinearSubgroup :
    f5C2Subgroup ≤ TauCeti.affineLinearSubgroup (ZMod 5) :=
  Subgroup.zpowers_le.mpr ((TauCeti.mem_affineLinearSubgroup_iff _).mpr rfl)

/-- `f5C2Subgroup` is strictly contained in `TauCeti.affineLinearSubgroup (ZMod 5)`. -/
theorem f5C2Subgroup_lt_affineLinearSubgroup :
    f5C2Subgroup < TauCeti.affineLinearSubgroup (ZMod 5) := by
  refine lt_of_le_of_ne f5C2Subgroup_le_affineLinearSubgroup fun heq ↦ ?_
  have hc := card_f5C2Subgroup; rw [heq, card_f5C4Subgroup] at hc; omega

private lemma mem_f5C4_of_conj_f5C2_le {g : TauCeti.AffineGroup (ZMod 5)}
    (h : ConjAct.toConjAct g • f5C2Subgroup ≤ TauCeti.affineLinearSubgroup (ZMod 5)) :
    g ∈ TauCeti.affineLinearSubgroup (ZMod 5) := by
  let x₀ : TauCeti.AffineGroup (ZMod 5) := SemidirectProduct.inr (-1 : (ZMod 5)ˣ)
  have hx₀_ne : x₀ ≠ 1 := fun h1 ↦ by
    have hval : (-1 : ZMod 5) = 1 := congrArg Units.val (congrArg SemidirectProduct.right h1)
    revert hval; decide
  have hx₀_mem := f5C2Subgroup_le_affineLinearSubgroup (Subgroup.mem_zpowers x₀)
  have hgx₀ := h (Subgroup.smul_mem_pointwise_smul x₀ (ConjAct.toConjAct g) f5C2Subgroup
    (Subgroup.mem_zpowers x₀))
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_contra hg
  exact hx₀_ne ((TauCeti.isTISubgroup_affineLinearSubgroup (ZMod 5)).eq_one hg hx₀_mem hgx₀)

private lemma conj_inr_smul_f5C2Subgroup (u : (ZMod 5)ˣ) :
    ConjAct.toConjAct (SemidirectProduct.inr u : TauCeti.AffineGroup (ZMod 5)) • f5C2Subgroup =
      f5C2Subgroup := by
  rw [f5C2Subgroup_def, conjAct_smul_zpowers, ← map_inv, ← map_mul, ← map_mul, mul_right_comm,
    mul_inv_cancel, one_mul]

/-- Any conjugate of `f5C2Subgroup` contained in `TauCeti.affineLinearSubgroup (ZMod 5)` equals
`f5C2Subgroup` itself. -/
theorem f5_conj_f5C2Subgroup_eq_of_le_affineLinearSubgroup {g : TauCeti.AffineGroup (ZMod 5)}
    (h : ConjAct.toConjAct g • f5C2Subgroup ≤ TauCeti.affineLinearSubgroup (ZMod 5)) :
    ConjAct.toConjAct g • f5C2Subgroup = f5C2Subgroup := by
  have hg := mem_f5C4_of_conj_f5C2_le h
  have hgeq : g = SemidirectProduct.inr g.right :=
    SemidirectProduct.ext (Multiplicative.ext ((TauCeti.mem_affineLinearSubgroup_iff g).mp hg)) rfl
  conv_lhs => rw [hgeq]
  exact conj_inr_smul_f5C2Subgroup g.right

/-- Each conjugate of `TauCeti.affineLinearSubgroup (ZMod 5)` in `TauCeti.AffineGroup (ZMod 5)`
contains a unique conjugate of `f5C2Subgroup`. -/
theorem f5_existsUnique_conj_f5C2Subgroup_le (h : TauCeti.AffineGroup (ZMod 5)) :
    ∃! K : Subgroup (TauCeti.AffineGroup (ZMod 5)),
      K ∈ MulAction.orbit (ConjAct (TauCeti.AffineGroup (ZMod 5))) f5C2Subgroup ∧
        K ≤ ConjAct.toConjAct h • TauCeti.affineLinearSubgroup (ZMod 5) := by
  refine ⟨ConjAct.toConjAct h • f5C2Subgroup, ⟨MulAction.mem_orbit _ _,
    Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr f5C2Subgroup_le_affineLinearSubgroup⟩, ?_⟩
  rintro K ⟨⟨c, rfl⟩, hle⟩
  have hle' : ConjAct.toConjAct (h⁻¹ * ConjAct.ofConjAct c) • f5C2Subgroup ≤
      TauCeti.affineLinearSubgroup (ZMod 5) := by
    rw [map_mul, map_inv, mul_smul, ConjAct.toConjAct_ofConjAct]
    exact Subgroup.subset_pointwise_smul_iff.mp hle
  have heq := f5_conj_f5C2Subgroup_eq_of_le_affineLinearSubgroup hle'
  rwa [map_mul, map_inv, mul_smul, ConjAct.toConjAct_ofConjAct, inv_smul_eq_iff] at heq

private lemma card_orbit_f5_of_inr_fixed {H : Subgroup (TauCeti.AffineGroup (ZMod 5))}
    (hinr : ∀ u : (ZMod 5)ˣ,
      ConjAct.toConjAct (SemidirectProduct.inr u : TauCeti.AffineGroup (ZMod 5)) • H = H)
    (hstab : ∀ g : TauCeti.AffineGroup (ZMod 5),
      ConjAct.toConjAct g • H = H → g ∈ TauCeti.affineLinearSubgroup (ZMod 5)) :
    Nat.card (MulAction.orbit (ConjAct (TauCeti.AffineGroup (ZMod 5))) H) = 5 := by
  let f : ZMod 5 → Subgroup (TauCeti.AffineGroup (ZMod 5)) := fun b ↦
    ConjAct.toConjAct
      (SemidirectProduct.inl (Multiplicative.ofAdd b) : TauCeti.AffineGroup (ZMod 5)) • H
  have hf_mem : ∀ b : ZMod 5,
      f b ∈ MulAction.orbit (ConjAct (TauCeti.AffineGroup (ZMod 5))) H := fun b ↦
    MulAction.mem_orbit H (ConjAct.toConjAct
      (SemidirectProduct.inl (Multiplicative.ofAdd b) : TauCeti.AffineGroup (ZMod 5)))
  have hf_inj : Function.Injective f := fun b₁ b₂ hb ↦ by
    let g₁ : TauCeti.AffineGroup (ZMod 5) := SemidirectProduct.inl (Multiplicative.ofAdd b₁)
    let g₂ : TauCeti.AffineGroup (ZMod 5) := SemidirectProduct.inl (Multiplicative.ofAdd b₂)
    have hsmul : ConjAct.toConjAct (g₂⁻¹ * g₁) • H = H := by
      rw [map_mul, map_inv, mul_smul, inv_smul_eq_iff]; exact hb
    have hmem := hstab (g₂⁻¹ * g₁) hsmul
    have hleft : (g₂⁻¹ * g₁).left.toAdd = -b₂ + b₁ := by
      dsimp only [g₁, g₂]
      rw [← map_inv, ← map_mul, SemidirectProduct.left_inl, toAdd_mul, toAdd_inv, toAdd_ofAdd,
        toAdd_ofAdd]
    have h0 : (g₂⁻¹ * g₁).left.toAdd = 0 := (TauCeti.mem_affineLinearSubgroup_iff _).mp hmem
    rw [hleft] at h0
    exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg, add_comm])
  have hf_surj : ∀ K ∈ MulAction.orbit (ConjAct (TauCeti.AffineGroup (ZMod 5))) H,
      ∃ b : ZMod 5, f b = K := fun K hK ↦ by
    obtain ⟨c, hc⟩ := MulAction.mem_orbit_iff.mp hK
    let g := ConjAct.ofConjAct c
    refine ⟨g.left.toAdd, ?_⟩
    have hg : g = SemidirectProduct.inl (Multiplicative.ofAdd g.left.toAdd) *
        SemidirectProduct.inr g.right := by
      simpa only [ofAdd_toAdd] using (SemidirectProduct.inl_left_mul_inr_right g).symm
    have hc' : ConjAct.toConjAct g • H = K := by rwa [ConjAct.toConjAct_ofConjAct]
    rw [← hc']; conv_rhs => rw [hg, map_mul, mul_smul, hinr g.right]
  let f' : ZMod 5 → MulAction.orbit (ConjAct (TauCeti.AffineGroup (ZMod 5))) H :=
    fun b ↦ ⟨f b, hf_mem b⟩
  have hbij : Function.Bijective f' :=
    ⟨fun b₁ b₂ h ↦ hf_inj (congrArg Subtype.val h),
      fun ⟨K, hK⟩ ↦ let ⟨b, hb⟩ := hf_surj K hK; ⟨b, Subtype.ext hb⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f' hbij), Nat.card_zmod]

/-- The conjugacy class of `f5C2Subgroup` in `TauCeti.AffineGroup (ZMod 5)` has cardinality `5`. -/
theorem card_orbit_f5C2Subgroup :
    Nat.card (MulAction.orbit (ConjAct (TauCeti.AffineGroup (ZMod 5))) f5C2Subgroup) = 5 :=
  card_orbit_f5_of_inr_fixed conj_inr_smul_f5C2Subgroup fun _ hg ↦
    mem_f5C4_of_conj_f5C2_le (hg.symm ▸ f5C2Subgroup_le_affineLinearSubgroup)

/-- The conjugacy class of `TauCeti.affineLinearSubgroup (ZMod 5)` in
`TauCeti.AffineGroup (ZMod 5)` has cardinality `5`. -/
theorem card_orbit_f5AffineLinearSubgroup :
    Nat.card (MulAction.orbit (ConjAct (TauCeti.AffineGroup (ZMod 5)))
      (TauCeti.affineLinearSubgroup (ZMod 5))) = 5 :=
  card_orbit_f5_of_inr_fixed
    (fun _ ↦ Subgroup.conjAct_pointwise_smul_eq_self
      (Subgroup.le_normalizer ((TauCeti.mem_affineLinearSubgroup_iff _).mpr rfl)))
    (fun _ hg ↦ mem_f5C4_of_conj_f5C2_le
      (hg ▸ Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr f5C2Subgroup_le_affineLinearSubgroup))

private lemma pow_eq_one_of_mem_of_card_eq {G : Type*} [Group G] {H : Subgroup G} {x : G} {k : ℕ}
    (hx : x ∈ H) (hk : Nat.card H = k) : x ^ k = 1 := by
  obtain ⟨q, hq⟩ := orderOf_dvd_natCard (⟨x, hx⟩ : H)
  have h1 : (⟨x, hx⟩ : H) ^ k = 1 := by rw [← hk, hq, pow_mul, pow_orderOf_eq_one, one_pow]
  exact congrArg Subtype.val h1

private lemma eq_of_le_of_card_four_two {H M₁ M₂ : Subgroup (TauCeti.AffineGroup (ZMod 5))}
    (hH : Nat.card H = 4) (hM₁ : M₁ ≤ H) (hM₂ : M₂ ≤ H)
    (hc₁ : Nat.card M₁ = 2) (hc₂ : Nat.card M₂ = 2) : M₁ = M₂ := by
  have hcT : Nat.card (TauCeti.affineTranslationSubgroup (ZMod 5)) = 5 := by
    rw [TauCeti.card_affineTranslationSubgroup, Nat.card_zmod]
  have heq1 : ∀ {z : TauCeti.AffineGroup (ZMod 5)}, z ∈ H → z.right = 1 → z = 1 :=
    fun {z} hzH hzr ↦ by
      have hzT := (TauCeti.mem_affineTranslationSubgroup_iff _).mpr hzr
      calc z = z ^ 4 * z := by rw [pow_eq_one_of_mem_of_card_eq hzH hH, one_mul]
        _ = z ^ 5 := by group
        _ = 1 := pow_eq_one_of_mem_of_card_eq hzT hcT
  have hex : ∀ {M : Subgroup (TauCeti.AffineGroup (ZMod 5))}, M ≤ H → Nat.card M = 2 →
      ∃ x ∈ M, x.right = -1 ∧ Subgroup.zpowers x = M := fun {M} hMH hM ↦ by
    have hne : M ≠ ⊥ := by rintro rfl; rw [Subgroup.card_bot] at hM; omega
    obtain ⟨⟨x, hxM⟩, hx_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
    have hx1 : x ≠ 1 := fun h ↦ hx_ne (Subtype.ext h)
    have hzp : Nat.card (Subgroup.zpowers x) = 2 := by
      have hd := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hxM); rw [hM] at hd
      exact (Nat.prime_two.eq_one_or_self_of_dvd _ hd).resolve_left fun h1 ↦ hx1 <|
        (Subgroup.eq_bot_iff_forall _).mp ((Subgroup.eq_bot_iff_card _).mpr h1) x
          (Subgroup.mem_zpowers x)
    have hr_sq : x.right ^ 2 = 1 := by
      rw [← SemidirectProduct.rightHom_eq_right, ← map_pow,
        pow_eq_one_of_mem_of_card_eq hxM hM, map_one]
    have hr_ne : x.right ≠ 1 := fun hr1 ↦ hx1 (heq1 (hMH hxM) hr1)
    have hr_neg : x.right = -1 := by revert hr_sq hr_ne; generalize x.right = u; decide +revert
    exact ⟨x, hxM, hr_neg,
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxM) (by rw [hzp, hM])⟩
  obtain ⟨x₁, hx₁, hr₁, rfl⟩ := hex hM₁ hc₁
  obtain ⟨x₂, hx₂, hr₂, rfl⟩ := hex hM₂ hc₂
  have hz1 : x₁ * x₂⁻¹ = 1 := heq1 (mul_mem (hM₁ hx₁) (inv_mem (hM₂ hx₂)))
    (by change x₁.right * x₂.right⁻¹ = 1; rw [hr₁, hr₂, mul_inv_cancel])
  rw [mul_inv_eq_one.mp hz1]

private lemma dvd_four_cases {c : ℕ} (hd : c ∣ 4) : c = 1 ∨ c = 2 ∨ c = 4 :=
  (by decide : ∀ n : Fin 5, n.1 ∣ 4 → n.1 = 1 ∨ n.1 = 2 ∨ n.1 = 4)
    ⟨c, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd

/-- The Frobenius group `TauCeti.AffineGroup (ZMod 5)` of order `20` is lossless. -/
theorem isLossless_f5 : IsLossless (TauCeti.AffineGroup (ZMod 5)) := by
  rw [isLossless_iff]; intro K H g hKH hgKH
  have hdvdH : Nat.card H ∣ 20 := card_f5_twenty ▸ H.card_subgroup_dvd_card
  have hdvdK : Nat.card K ∣ Nat.card H := Subgroup.card_dvd_of_le hKH
  have htriv : K = ⊥ ∨ K = H →
      ∃ h ∈ Subgroup.normalizer (H : Set (TauCeti.AffineGroup (ZMod 5))),
        ConjAct.toConjAct h • K = ConjAct.toConjAct g • K := by
    rintro (rfl | rfl)
    · exact ⟨1, one_mem _, by simp⟩
    · have hg_eq : ConjAct.toConjAct g • K = K := Subgroup.eq_of_le_of_card_ge hgKH
        (ConjClass.card_eq_of_mkConjClass_eq (ConjClass.mkConjClass_toConjAct_smul g K)).symm.le
      exact ⟨1, one_mem _, by rw [map_one, one_smul, hg_eq]⟩
  have hof_norm : H.Normal → ∃ h ∈ Subgroup.normalizer (H : Set (TauCeti.AffineGroup (ZMod 5))),
      ConjAct.toConjAct h • K = ConjAct.toConjAct g • K := fun hnorm ↦
    ⟨g, Subgroup.mem_normalizer_iff.mpr fun x ↦ ⟨fun hx ↦ hnorm.conj_mem x hx g, fun hx ↦ by
      convert hnorm.conj_mem (g * x * g⁻¹) hx g⁻¹ using 1; group⟩, rfl⟩
  have hH_cases : Nat.card H = 1 ∨ (Nat.card H = 2 ∨ Nat.card H = 5) ∨ Nat.card H = 4 ∨
      Nat.card H = 10 ∨ Nat.card H = 20 :=
    (by decide : ∀ n : Fin 21, n.1 ∣ 20 → n.1 = 1 ∨ (n.1 = 2 ∨ n.1 = 5) ∨ n.1 = 4 ∨
      n.1 = 10 ∨ n.1 = 20) ⟨Nat.card H, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdvdH)⟩ hdvdH
  rcases hH_cases with hH1 | hHp | hH4 | hH10 | hH20
  · exact htriv (Or.inl ((Subgroup.eq_bot_iff_card K).mpr (Nat.eq_one_of_dvd_one (hH1 ▸ hdvdK))))
  · have hp : (Nat.card H).Prime := by rcases hHp with h2 | h5 <;> [rw [h2]; rw [h5]] <;> decide
    rcases hp.eq_one_or_self_of_dvd _ hdvdK with h1 | hp'
    · exact htriv (Or.inl ((Subgroup.eq_bot_iff_card K).mpr h1))
    · exact htriv (Or.inr (Subgroup.eq_of_le_of_card_ge hKH hp'.symm.le))
  · rcases dvd_four_cases (hH4 ▸ hdvdK) with hK1 | hK2 | hK4
    · exact htriv (Or.inl ((Subgroup.eq_bot_iff_card K).mpr hK1))
    · have hgK2 := (ConjClass.card_eq_of_mkConjClass_eq
        (ConjClass.mkConjClass_toConjAct_smul g K)).trans hK2
      exact ⟨1, one_mem _, (by simp : ConjAct.toConjAct (1 : TauCeti.AffineGroup (ZMod 5)) • K =
        K).trans (eq_of_le_of_card_four_two hH4 hKH hgKH hK2 hgK2)⟩
    · exact htriv (Or.inr (Subgroup.eq_of_le_of_card_ge hKH (by rw [hK4, hH4])))
  · exact hof_norm (Subgroup.normal_of_index_eq_two
      (by have hmul := H.card_mul_index; rw [hH10, card_f5_twenty] at hmul; omega))
  · exact hof_norm (Subgroup.normal_of_index_eq_one
      (by have hmul := H.card_mul_index; rw [hH20, card_f5_twenty] at hmul; omega))

private lemma subgroup_of_le_f5C4 {M : Subgroup (TauCeti.AffineGroup (ZMod 5))}
    (hM : M ≤ TauCeti.affineLinearSubgroup (ZMod 5)) :
    M = ⊥ ∨ M = f5C2Subgroup ∨ M = TauCeti.affineLinearSubgroup (ZMod 5) := by
  rcases dvd_four_cases (card_f5C4Subgroup ▸ Subgroup.card_dvd_of_le hM) with h1 | h2 | h4
  · exact Or.inl ((Subgroup.eq_bot_iff_card M).mpr h1)
  · exact Or.inr (Or.inl (eq_of_le_of_card_four_two card_f5C4Subgroup hM
      f5C2Subgroup_le_affineLinearSubgroup h2 card_f5C2Subgroup))
  · exact Or.inr (Or.inr (Subgroup.eq_of_le_of_card_ge hM (by rw [h4, card_f5C4Subgroup])))

/-- In `TauCeti.AffineGroup (ZMod 5)`, the transfer system generated by
`f5C2Subgroup → TauCeti.affineLinearSubgroup (ZMod 5)` contains that strict edge and does not
induce `⊥ → f5C2Subgroup`. -/
theorem f5_no_dtc_restriction_example :
    let T := TransferSystem.generate {(f5C2Subgroup, TauCeti.affineLinearSubgroup (ZMod 5))}
    T.rel f5C2Subgroup (TauCeti.affineLinearSubgroup (ZMod 5)) ∧
      f5C2Subgroup < TauCeti.affineLinearSubgroup (ZMod 5) ∧ ¬ T.rel ⊥ f5C2Subgroup := by
  intro T
  let T₀ : TransferSystem (TauCeti.AffineGroup (ZMod 5)) :=
    { rel := fun K H ↦ K = H ∨ ∃ g : TauCeti.AffineGroup (ZMod 5),
        K = ConjAct.toConjAct g • f5C2Subgroup ∧
        H = ConjAct.toConjAct g • TauCeti.affineLinearSubgroup (ZMod 5)
      le_of_rel := by
        rintro K H (rfl | ⟨g, rfl, rfl⟩)
        · exact le_rfl
        · exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr
            f5C2Subgroup_le_affineLinearSubgroup
      refl := fun _ ↦ Or.inl rfl
      trans := by
        rintro L K H (rfl | ⟨g₁, rfl, rfl⟩) (rfl | ⟨g₂, hK, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨g₂, hK, rfl⟩
        · exact Or.inr ⟨g₁, rfl, rfl⟩
        · have hc := congrArg (fun S : Subgroup (TauCeti.AffineGroup (ZMod 5)) ↦ Nat.card S) hK
          have hc1 := (ConjClass.card_eq_of_mkConjClass_eq
            (ConjClass.mkConjClass_toConjAct_smul g₁ _)).trans card_f5C4Subgroup
          have hc2 := (ConjClass.card_eq_of_mkConjClass_eq
            (ConjClass.mkConjClass_toConjAct_smul g₂ _)).trans card_f5C2Subgroup
          omega
      restrict := by
        rintro K H L (rfl | ⟨g, rfl, rfl⟩) hLH
        · exact Or.inl (inf_of_le_right hLH)
        · have hM : (ConjAct.toConjAct g)⁻¹ • L ≤ TauCeti.affineLinearSubgroup (ZMod 5) :=
            Subgroup.subset_pointwise_smul_iff.mp hLH
          have hL : L = ConjAct.toConjAct g • ((ConjAct.toConjAct g)⁻¹ • L) :=
            (smul_inv_smul _ _).symm
          rcases subgroup_of_le_f5C4 hM with hM_eq | hM_eq | hM_eq
          · rw [hL, hM_eq, Subgroup.smul_bot, inf_bot_eq]; exact Or.inl rfl
          · rw [hL, hM_eq, inf_idem]; exact Or.inl rfl
          · rw [hL, hM_eq, inf_of_le_left (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr
              f5C2Subgroup_le_affineLinearSubgroup)]
            exact Or.inr ⟨g, rfl, rfl⟩
      conj := by
        rintro K H g' (rfl | ⟨g, rfl, rfl⟩)
        · exact Or.inl rfl
        · refine Or.inr ⟨g' * g, ?_, ?_⟩ <;> simp [map_mul, mul_smul] }
  have hle : T ≤ T₀ := TransferSystem.generate_le_iff.mpr fun _ hp _ ↦ by
    rcases hp; exact Or.inr ⟨1, by simp, by simp⟩
  refine ⟨TransferSystem.rel_generate_of_mem (Set.mem_singleton _)
      f5C2Subgroup_le_affineLinearSubgroup, f5C2Subgroup_lt_affineLinearSubgroup, fun hbot ↦ ?_⟩
  rcases hle ⊥ f5C2Subgroup hbot with h | ⟨g, h1, _⟩
  · have hc := card_f5C2Subgroup; rw [← h, Subgroup.card_bot] at hc; omega
  · have hc := congrArg (fun S : Subgroup (TauCeti.AffineGroup (ZMod 5)) ↦ Nat.card S) h1
    have hc2 := (ConjClass.card_eq_of_mkConjClass_eq
      (ConjClass.mkConjClass_toConjAct_smul g _)).trans card_f5C2Subgroup
    rw [Subgroup.card_bot, hc2] at hc; omega

end FrobeniusF5

/-! ### 2. Dihedral Groups $D_{p^n}$ and $D_{2^n}$: DTC Restrictions -/

section DihedralRestrictions

open DihedralGroup

private lemma dihedralSubgroup_le_of_dvd {m d₁ d₂ : ℕ} (hm : 0 < m) (hd₁ : d₁ ∣ m) (hd₂ : d₂ ∣ m)
    (hd : d₁ ∣ d₂) (j : ZMod m) : dihedralSubgroup m d₁ j ≤ dihedralSubgroup m d₂ j := by
  have hpos₁ : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁ hm
  have hpos₂ : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂ hm
  obtain ⟨k, hk⟩ := hd; obtain ⟨t, ht⟩ := hd₂
  have hm1 : m / d₁ = (m / d₂) * k := by
    rw [Nat.div_eq_of_eq_mul_left hpos₂ (by rw [ht, mul_comm])]
    exact Nat.div_eq_of_eq_mul_left hpos₁ (by rw [ht, hk]; ring)
  rw [dihedralSubgroup_def, Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  refine ⟨?_, sr_mem_dihedralSubgroup m d₂ j⟩
  have hr : r ((m / d₁ : ℕ) : ZMod m) = r ((m / d₂ : ℕ) : ZMod m) ^ (k : ℤ) := by
    rw [r_zpow, Int.cast_natCast, ← Nat.cast_mul, ← hm1]
  rw [hr]; exact zpow_mem (r_div_mem_dihedralSubgroup m d₂ j) k

private lemma dihedralSubgroup_shift_le_of_dvd {m d₁ d₂ : ℕ} (hm : 0 < m) (hd₁ : d₁ ∣ m)
    (hd₂ : d₂ ∣ m) (hd : d₁ ∣ d₂) (j : ZMod m) :
    dihedralSubgroup m d₁ (j + ((m / d₂ : ℕ) : ZMod m)) ≤ dihedralSubgroup m d₂ j := by
  refine (dihedralSubgroup_le_of_dvd hm hd₁ hd₂ hd _).trans ?_
  rw [dihedralSubgroup_def, Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  refine ⟨r_div_mem_dihedralSubgroup m d₂ j, ?_⟩
  rw [← sr_mul_r]; exact mul_mem (sr_mem_dihedralSubgroup m d₂ j) (r_div_mem_dihedralSubgroup _ _ _)

private lemma dihedralSubgroup_inf_shift {m d₁ d₂ : ℕ} (hm : 0 < m) (hd₁ : d₁ ∣ m) (hd₂ : d₂ ∣ m)
    (hstep : m / d₂ < m / d₁) (j : ZMod m) :
    dihedralSubgroup m d₁ j ⊓ dihedralSubgroup m d₁ (j + ((m / d₂ : ℕ) : ZMod m)) =
      Subgroup.zpowers (r ((m / d₁ : ℕ) : ZMod m)) := by
  have hpos₂ : 0 < m / d₂ := Nat.div_pos (Nat.le_of_dvd hm hd₂) (Nat.pos_of_dvd_of_pos hd₂ hm)
  have hne : ((m / d₂ : ℕ) : ZMod (m / d₁)) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun hdvd ↦ Nat.not_lt.mpr (Nat.le_of_dvd hpos₂ hdvd) hstep
  rw [← dihedralSubgroup_inf_rotations hm hd₁ j]; ext (a | a)
  · simp [mem_dihedralSubgroup_r_iff hm hd₁, TauCeti.r_mem_dihedralRotations]
  · simp only [Subgroup.mem_inf, mem_dihedralSubgroup_sr_iff hm hd₁, map_add, map_natCast,
      TauCeti.sr_notMem_dihedralRotations, and_false, iff_false, not_and]
    intro h1 h2; rw [h1] at h2
    exact hne (add_right_cancel (b := ZMod.castHom (Nat.div_dvd_of_dvd hd₁) (ZMod (m / d₁)) j)
      (by simpa [zero_add] using h2.symm))

private lemma dihedralSubgroup_conj_r {m d : ℕ} (k j : ZMod m) :
    ConjAct.toConjAct (r k) • dihedralSubgroup m d j = dihedralSubgroup m d (j - 2 * k) := by
  rw [dihedralSubgroup_def, dihedralSubgroup_def, smul_eq_map_conj, MonoidHom.map_closure,
    Set.image_pair]
  have h1 : (MulAut.conj (r k)).toMonoidHom (r ((m / d : ℕ) : ZMod m)) =
      r ((m / d : ℕ) : ZMod m) := by
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_r, r_mul_r]; congr 1; ring
  have h2 : (MulAut.conj (r k)).toMonoidHom (sr j) = sr (j - 2 * k) := by
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_r, r_mul_sr, sr_mul_r]
    congr 1; ring
  rw [h1, h2]

private lemma zpowers_r_conj_r {m : ℕ} (k c : ZMod m) :
    ConjAct.toConjAct (r k) • Subgroup.zpowers (r c) = Subgroup.zpowers (r c) := by
  rw [conjAct_smul_zpowers, inv_r, r_mul_r, r_mul_r, show k + c + -k = c by ring]

private lemma card_dihedralSubgroup {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) (j : ZMod m) :
    Nat.card (dihedralSubgroup m d j) = 2 * d := by
  have : NeZero m := ⟨hm.ne'⟩
  let D := dihedralSubgroup m d j
  let φ : D →* Multiplicative (ZMod 2) := (TauCeti.dihedralReflectionParity m).comp D.subtype
  have hsurj : Function.Surjective φ := fun y ↦ by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) y.toAdd with h0 | h1
    · exact ⟨1, Multiplicative.toAdd.injective (by simpa [φ] using h0.symm)⟩
    · exact ⟨⟨sr j, sr_mem_dihedralSubgroup m d j⟩,
        Multiplicative.toAdd.injective (by simpa [φ] using h1.symm)⟩
  have hidx : φ.ker.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hker_eq : φ.ker = (D ⊓ TauCeti.dihedralRotations m).subgroupOf D := by
    ext ⟨a | a, _⟩
    · simp [φ, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, TauCeti.r_mem_dihedralRotations]
    · simp [φ, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, TauCeti.sr_notMem_dihedralRotations]
  have hmul := φ.ker.card_mul_index
  rw [hidx, hker_eq, Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv,
    natCard_dihedralSubgroup_inf_rotations hm hd j, mul_comm] at hmul
  exact hmul.symm

private lemma dihedralSubgroup_conj_odd_zero {m d : ℕ} (hm_odd : Odd m) (j : ZMod m) :
    ∃ k : ZMod m, ConjAct.toConjAct (r k) • dihedralSubgroup m d j = dihedralSubgroup m d 0 := by
  obtain ⟨t, ht⟩ := hm_odd; refine ⟨((t + 1 : ℕ) : ZMod m) * j, ?_⟩
  have h2 : (2 : ZMod m) * ((t + 1 : ℕ) : ZMod m) = 1 := by
    calc (2 : ZMod m) * ((t + 1 : ℕ) : ZMod m)
        = ((2 * t + 1 : ℕ) : ZMod m) + 1 := by push_cast; ring
      _ = ((m : ℕ) : ZMod m) + 1 := by rw [ht]
      _ = 1 := by rw [ZMod.natCast_self, zero_add]
  rw [dihedralSubgroup_conj_r, ← mul_assoc, h2, one_mul, sub_self]

private lemma dihedralOdd_dtc_step {m d₁ d₂ : ℕ} (hm : 0 < m) (hm_odd : Odd m) (hd₁ : d₁ ∣ m)
    (hd₂ : d₂ ∣ m) (hd : d₁ ∣ d₂) (hstep : m / d₂ < m / d₁)
    {T : TransferSystem (DihedralGroup m)}
    (h : T.rel (dihedralSubgroup m d₁ 0) (dihedralSubgroup m d₂ 0)) :
    T.rel (Subgroup.zpowers (r ((m / d₁ : ℕ) : ZMod m))) (dihedralSubgroup m d₁ 0) := by
  have hres := dihedralSubgroup_inf_shift hm hd₁ hd₂ hstep 0 ▸
    T.restrict h (dihedralSubgroup_shift_le_of_dvd hm hd₁ hd₂ hd 0)
  obtain ⟨k, hk⟩ := dihedralSubgroup_conj_odd_zero (d := d₁) hm_odd _
  have hconj := T.conj (r k) hres; rwa [zpowers_r_conj_r, hk] at hconj

/-- In `DihedralGroup (p ^ n)` for an odd prime `p` and `1 ≤ k ≤ n`, any transfer system containing
`dihedralSubgroup (p ^ n) 1 0 → dihedralSubgroup (p ^ n) (p ^ k) 0` ($C_2 \to D_{p^k}$) also
contains `⊥ → dihedralSubgroup (p ^ n) 1 0` ($\bot \to C_2$). -/
theorem dihedralPrimePow_bot_c2_of_c2_dpk {p n k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hkn : k ≤ n) {T : TransferSystem (DihedralGroup (p ^ n))}
    (h : T.rel (dihedralSubgroup (p ^ n) 1 0) (dihedralSubgroup (p ^ n) (p ^ k) 0)) :
    T.rel ⊥ (dihedralSubgroup (p ^ n) 1 0) := by
  have hm : 0 < p ^ n := pow_pos hp.pos n
  have hres := dihedralOdd_dtc_step hm (hp.odd_of_ne_two hp2).pow (one_dvd _)
    (Nat.pow_dvd_pow p hkn) (one_dvd _)
    (by rw [Nat.div_one]; exact Nat.div_lt_self hm (one_lt_pow₀ hp.one_lt (by omega))) h
  rwa [Nat.div_one, ZMod.natCast_self, r_zero, Subgroup.zpowers_one_eq_bot] at hres

/-- In `DihedralGroup (p ^ n)` for an odd prime `p` and `1 ≤ n`, any transfer system containing
`dihedralSubgroup (p ^ n) 1 0 → dihedralSubgroup (p ^ n) p 0` ($C_2 \to D_p$) also contains
`⊥ → dihedralSubgroup (p ^ n) 1 0` ($\bot \to C_2$). -/
theorem dihedralPrimePow_bot_c2_of_c2_dp {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n)
    {T : TransferSystem (DihedralGroup (p ^ n))}
    (h : T.rel (dihedralSubgroup (p ^ n) 1 0) (dihedralSubgroup (p ^ n) p 0)) :
    T.rel ⊥ (dihedralSubgroup (p ^ n) 1 0) :=
  dihedralPrimePow_bot_c2_of_c2_dpk hp hp2 le_rfl hn (by rwa [pow_one])

/-- In `DihedralGroup (p ^ n)` for an odd prime `p` and `i < n`, any transfer system containing
`dihedralSubgroup (p ^ n) (p ^ i) 0 → dihedralSubgroup (p ^ n) (p ^ (i + 1)) 0`
($D_{p^i} \to D_{p^{i+1}}$) also contains the cyclic-to-dihedral edge
`zpowers (r (p ^ (n - i))) → dihedralSubgroup (p ^ n) (p ^ i) 0` ($C_{p^i} \to D_{p^i}$). -/
theorem dihedralPrimePow_cpi_dpi_of_dpi_dpi_succ {p n i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hin : i < n) {T : TransferSystem (DihedralGroup (p ^ n))}
    (h : T.rel (dihedralSubgroup (p ^ n) (p ^ i) 0) (dihedralSubgroup (p ^ n) (p ^ (i + 1)) 0)) :
    T.rel (Subgroup.zpowers (r ((p ^ (n - i) : ℕ) : ZMod (p ^ n))))
      (dihedralSubgroup (p ^ n) (p ^ i) 0) := by
  have hdiv1 : p ^ n / p ^ i = p ^ (n - i) := Nat.pow_div hin.le hp.pos
  have hres := dihedralOdd_dtc_step (pow_pos hp.pos n) (hp.odd_of_ne_two hp2).pow
    (Nat.pow_dvd_pow p hin.le) (Nat.pow_dvd_pow p hin) (Nat.pow_dvd_pow p (Nat.le_succ i))
    (by rw [hdiv1, Nat.pow_div hin hp.pos]; exact Nat.pow_lt_pow_right hp.one_lt (by omega)) h
  rwa [hdiv1] at hres

/-- In `DihedralGroup (2 ^ n)` for `1 ≤ i < n` and any wing index `j : ZMod (2 ^ n)`, a vertical
wing edge `dihedralSubgroup (2 ^ n) (2 ^ (i - 1)) j → dihedralSubgroup (2 ^ n) (2 ^ i) j` induces
the short edge `zpowers (r (2 ^ (n - i + 1))) → dihedralSubgroup (2 ^ n) (2 ^ (i - 1)) j` from the
rotation spine to that wing. -/
theorem dihedralTwoPow_wing_dtc {n i : ℕ} (hi : 1 ≤ i) (hin : i < n)
    (j : ZMod (2 ^ n)) {T : TransferSystem (DihedralGroup (2 ^ n))}
    (h : T.rel (dihedralSubgroup (2 ^ n) (2 ^ (i - 1)) j)
      (dihedralSubgroup (2 ^ n) (2 ^ i) j)) :
    T.rel (Subgroup.zpowers (r ((2 ^ (n - i + 1) : ℕ) : ZMod (2 ^ n))))
        (dihedralSubgroup (2 ^ n) (2 ^ (i - 1)) j) ∧
      IsShortEdge (Subgroup.zpowers (r ((2 ^ (n - i + 1) : ℕ) : ZMod (2 ^ n))))
        (dihedralSubgroup (2 ^ n) (2 ^ (i - 1)) j) := by
  have hm : 0 < 2 ^ n := pow_pos two_pos n
  have h_i_sub : i - 1 ≤ n := (Nat.sub_le i 1).trans hin.le
  have hd₁ : 2 ^ (i - 1) ∣ 2 ^ n := Nat.pow_dvd_pow 2 h_i_sub
  have hd₂ : 2 ^ i ∣ 2 ^ n := Nat.pow_dvd_pow 2 hin.le
  have hdiv1 : 2 ^ n / 2 ^ (i - 1) = 2 ^ (n - i + 1) := by
    rw [Nat.pow_div h_i_sub two_pos, show n - (i - 1) = n - i + 1 by omega]
  have hdiv2 : 2 ^ n / 2 ^ i = 2 ^ (n - i) := Nat.pow_div hin.le two_pos
  have hstep : 2 ^ n / 2 ^ i < 2 ^ n / 2 ^ (i - 1) := by
    rw [hdiv1, hdiv2]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hinf := dihedralSubgroup_inf_shift hm hd₁ hd₂ hstep j; rw [hdiv1] at hinf
  have hres := hinf ▸ T.restrict h
    (dihedralSubgroup_shift_le_of_dvd hm hd₁ hd₂ (Nat.pow_dvd_pow 2 (Nat.sub_le i 1)) j)
  have h2_mul : ((2 ^ n / 2 ^ i : ℕ) : ZMod (2 ^ n)) =
      2 * ((2 ^ (n - i - 1) : ℕ) : ZMod (2 ^ n)) := by
    rw [hdiv2]; conv_lhs => rw [show n - i = (n - i - 1) + 1 by omega, pow_succ']
    rw [Nat.cast_mul, Nat.cast_ofNat]
  let k : ZMod (2 ^ n) := ((2 ^ (n - i - 1) : ℕ) : ZMod (2 ^ n))
  have hconj := T.conj (r k) hres
  rw [zpowers_r_conj_r, dihedralSubgroup_conj_r k _,
    show j + ((2 ^ n / 2 ^ i : ℕ) : ZMod (2 ^ n)) - 2 * k = j by rw [h2_mul]; ring] at hconj
  have hZ_le : Subgroup.zpowers (r ((2 ^ (n - i + 1) : ℕ) : ZMod (2 ^ n))) ≤
      dihedralSubgroup (2 ^ n) (2 ^ (i - 1)) j :=
    (hdiv1 ▸ (dihedralSubgroup_inf_rotations hm hd₁ j)).symm ▸ inf_le_left
  have hZ_card : Nat.card (Subgroup.zpowers (r ((2 ^ (n - i + 1) : ℕ) : ZMod (2 ^ n)))) =
      2 ^ (i - 1) := by
    rw [← hdiv1, ← dihedralSubgroup_inf_rotations hm hd₁ j,
      natCard_dihedralSubgroup_inf_rotations hm hd₁ j]
  exact ⟨hconj, isShortEdge_of_card_eq_mul_prime hZ_le Nat.prime_two
    (by rw [card_dihedralSubgroup hm hd₁ j, hZ_card])⟩

/-- In `DihedralGroup 8`, the wing edge `dihedralSubgroup 8 2 0 → dihedralSubgroup 8 4 0`
($D_2 \to D_4$) induces the short edge `zpowers (r 4) → dihedralSubgroup 8 2 0` ($C_2 \to D_2$)
together with the restrictions `zpowers (r 4) → zpowers (r 2)` ($C_2 \to C_4$) and
`⊥ → zpowers (sr 0)` ($\bot \to C_2$). -/
theorem dihedralEight_dtc_example {T : TransferSystem (DihedralGroup 8)}
    (h : T.rel (dihedralSubgroup 8 2 0) (dihedralSubgroup 8 4 0)) :
    T.rel (Subgroup.zpowers (r 4)) (dihedralSubgroup 8 2 0) ∧
      IsShortEdge (Subgroup.zpowers (r 4)) (dihedralSubgroup 8 2 0) ∧
      T.rel (Subgroup.zpowers (r 4)) (Subgroup.zpowers (r 2)) ∧
      T.rel ⊥ (Subgroup.zpowers (sr 0)) := by
  have hdtc := dihedralTwoPow_wing_dtc (n := 3) (i := 2) (by decide) (by decide) 0 h
  norm_num at hdtc
  have hc4_le : Subgroup.zpowers (r (2 : ZMod 8)) ≤ dihedralSubgroup 8 4 0 := by
    rw [Subgroup.zpowers_le, mem_dihedralSubgroup_r_iff (by decide) (by decide)]; rfl
  have hinf4 : dihedralSubgroup 8 2 0 ⊓ Subgroup.zpowers (r (2 : ZMod 8)) =
      Subgroup.zpowers (r 4) := by
    have hinf := dihedralSubgroup_inf_rotations (n := 8) (d := 2) (by decide) (by decide) 0
    refine le_antisymm ?_ (le_inf (hinf.symm ▸ inf_le_left)
      (Subgroup.zpowers_le.mpr ⟨(2 : ℤ), by decide⟩))
    exact (inf_le_inf_left _ (Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations 2))).trans
      hinf.le
  have hinf_sr : Subgroup.zpowers (r (4 : ZMod 8)) ⊓ Subgroup.zpowers (sr 0) = ⊥ :=
    (Subgroup.eq_bot_iff_forall _).mpr fun _ ⟨hg1, hg2⟩ ↦
      TauCeti.eq_one_of_mem_dihedralRotations_of_mem_zpowers_sr
        (Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations 4) hg1) hg2
  exact ⟨hdtc.1, hdtc.2, hinf4 ▸ T.restrict h hc4_le,
    hinf_sr ▸ T.restrict hdtc.1 (Subgroup.zpowers_le.mpr (sr_mem_dihedralSubgroup 8 2 0))⟩

end DihedralRestrictions

/-! ### 3. Odd Prime-Power Dicyclic Groups $\mathrm{Dic}_{p^n}$: DTC Restrictions -/

section DicyclicRestrictions

open QuaternionGroup

/-- The non-rotation subgroup of `QuaternionGroup m` obtained as the preimage of
`DihedralGroup.dihedralSubgroup m d j` along `QuaternionGroup.toDihedralHom m`. -/
def dicyclicWingSubgroup (m d : ℕ) (j : ZMod m) : Subgroup (QuaternionGroup m) :=
  (DihedralGroup.dihedralSubgroup m d j).comap (toDihedralHom m)

/-- Definitional equation for `dicyclicWingSubgroup`. -/
theorem dicyclicWingSubgroup_def (m d : ℕ) (j : ZMod m) :
    dicyclicWingSubgroup m d j = (DihedralGroup.dihedralSubgroup m d j).comap (toDihedralHom m) :=
  rfl

private lemma conjAct_comap_toDihedralHom {m : ℕ} (u : QuaternionGroup m)
    (S : Subgroup (DihedralGroup m)) :
    ConjAct.toConjAct u • S.comap (toDihedralHom m) =
      (ConjAct.toConjAct (toDihedralHom m u) • S).comap (toDihedralHom m) := by
  ext g; simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_comap,
    ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, map_mul, map_inv, inv_inv]

private lemma a_pow_nat {m : ℕ} (c : ZMod (2 * m)) :
    ∀ k : ℕ, (a c : QuaternionGroup m) ^ k = a (c * (k : ZMod (2 * m)))
  | 0 => by simp
  | k + 1 => by rw [pow_succ, a_pow_nat c k, a_mul_a]; push_cast; ring_nf

private lemma zpowers_a_conj_a {m : ℕ} (k c : ZMod (2 * m)) :
    ConjAct.toConjAct (a k) • Subgroup.zpowers (a c) = Subgroup.zpowers (a c) := by
  have hinv : (a k : QuaternionGroup m)⁻¹ = a (-k) :=
    inv_eq_of_mul_eq_one_right (by rw [a_mul_a, add_neg_cancel, a_zero])
  rw [conjAct_smul_zpowers, hinv, a_mul_a, a_mul_a, show k + c + -k = c by ring]

private lemma dicyclic_conj_shift_zero {m d : ℕ} (hm : 0 < m) (hm_odd : Odd m)
    (c : ZMod (2 * m)) (j : ZMod m) :
    ∃ k : ZMod (2 * m),
      ConjAct.toConjAct (a k) • Subgroup.zpowers (a c) = Subgroup.zpowers (a c) ∧
      ConjAct.toConjAct (a k) • dicyclicWingSubgroup m d j = dicyclicWingSubgroup m d 0 := by
  obtain ⟨k₀, hk₀⟩ := dihedralSubgroup_conj_odd_zero (d := d) hm_odd j
  refine ⟨((k₀.val : ℕ) : ZMod (2 * m)), zpowers_a_conj_a _ c, ?_⟩
  have : NeZero m := ⟨hm.ne'⟩
  have hk_cast : ZMod.castHom (dvd_mul_left m 2) (ZMod m) ((k₀.val : ℕ) : ZMod (2 * m)) = k₀ := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  rw [dicyclicWingSubgroup_def, conjAct_comap_toDihedralHom, toDihedralHom_a, hk_cast, hk₀,
    ← dicyclicWingSubgroup_def]

private lemma card_zpowers_a_of_dvd {m d : ℕ} (hm : 0 < m) (hd : d ∣ 2 * m) :
    Nat.card (Subgroup.zpowers (a ((d : ℕ) : ZMod (2 * m)) : QuaternionGroup m)) = 2 * m / d := by
  have h2m : 0 < 2 * m := mul_pos two_pos hm
  have hcoe : (a ((d : ℕ) : ZMod (2 * m)) : QuaternionGroup m) =
      ((TauCeti.quaternionRotationsMulEquiv m).symm
        (Multiplicative.ofAdd ((d : ℕ) : ZMod (2 * m))) : QuaternionGroup m) := by
    simp [TauCeti.coe_quaternionRotationsMulEquiv_symm]
  rw [Nat.card_zpowers, hcoe, Subgroup.orderOf_coe, MulEquiv.orderOf_eq,
    orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe d h2m.ne', Nat.gcd_eq_right hd]

private lemma zpowers_a_le_of_dvd {m d₁ d₂ : ℕ} (hd : d₂ ∣ d₁) :
    Subgroup.zpowers (a ((d₁ : ℕ) : ZMod (2 * m)) : QuaternionGroup m) ≤
      Subgroup.zpowers (a ((d₂ : ℕ) : ZMod (2 * m))) := by
  obtain ⟨k, rfl⟩ := hd; rw [Subgroup.zpowers_le]
  have hk : (a ((d₂ * k : ℕ) : ZMod (2 * m)) : QuaternionGroup m) =
      a ((d₂ : ℕ) : ZMod (2 * m)) ^ k := by rw [a_pow_nat, Nat.cast_mul]
  rw [hk]; exact pow_mem (Subgroup.mem_zpowers _) k

private lemma zpowers_a_inf_two_mul_pow {p n k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    Subgroup.zpowers (a ((p ^ k : ℕ) : ZMod (2 * p ^ n)) : QuaternionGroup (p ^ n)) ⊓
        Subgroup.zpowers (a ((2 * p ^ (k - 1) : ℕ) : ZMod (2 * p ^ n))) =
      Subgroup.zpowers (a ((2 * p ^ k : ℕ) : ZMod (2 * p ^ n))) := by
  have hm : 0 < p ^ n := pow_pos hp.pos n
  have : NeZero (p ^ n) := ⟨hm.ne'⟩
  let I := Subgroup.zpowers (a ((p ^ k : ℕ) : ZMod (2 * p ^ n)) : QuaternionGroup (p ^ n)) ⊓
    Subgroup.zpowers (a ((2 * p ^ (k - 1) : ℕ) : ZMod (2 * p ^ n)))
  have hle : Subgroup.zpowers (a ((2 * p ^ k : ℕ) : ZMod (2 * p ^ n))) ≤ I :=
    le_inf (zpowers_a_le_of_dvd (dvd_mul_left _ 2))
      (zpowers_a_le_of_dvd (Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow p (Nat.sub_le k 1))))
  have hd1 := Subgroup.card_dvd_of_le (inf_le_left : I ≤ _)
  have hd2 := Subgroup.card_dvd_of_le (inf_le_right : I ≤ _)
  rw [card_zpowers_a_of_dvd hm ((Nat.pow_dvd_pow p hkn).trans (dvd_mul_left _ 2)),
    Nat.mul_div_assoc 2 (Nat.pow_dvd_pow p hkn), Nat.pow_div hkn hp.pos] at hd1
  rw [card_zpowers_a_of_dvd hm (Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow p (by omega))),
    Nat.mul_div_mul_left _ _ two_pos, Nat.pow_div (by omega) hp.pos] at hd2
  have hcop2 : Nat.Coprime (Nat.card I) 2 :=
    ((hp.coprime_iff_not_dvd.mpr fun hd ↦ hp2 ((Nat.le_of_dvd two_pos hd).antisymm
      hp.two_le)).pow_left _).coprime_dvd_left hd2
  have hc_target : Nat.card (Subgroup.zpowers
      (a ((2 * p ^ k : ℕ) : ZMod (2 * p ^ n)) : QuaternionGroup (p ^ n))) = p ^ (n - k) := by
    rw [card_zpowers_a_of_dvd hm (Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow p hkn)),
      Nat.mul_div_mul_left _ _ two_pos, Nat.pow_div hkn hp.pos]
  exact (Subgroup.eq_of_le_of_card_ge hle
    (hc_target ▸ Nat.le_of_dvd (pow_pos hp.pos _) (hcop2.dvd_of_dvd_mul_left hd1))).symm

private lemma comap_zpowers_r_of_dvd {m c : ℕ} (hm : 0 < m) (hc : c ∣ m) :
    (Subgroup.zpowers (DihedralGroup.r ((c : ℕ) : ZMod m))).comap (toDihedralHom m) =
      Subgroup.zpowers (a ((c : ℕ) : ZMod (2 * m))) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hc2m : c ∣ 2 * m := hc.trans (dvd_mul_left m 2)
  have hd : m / c ∣ m := Nat.div_dvd_of_dvd hc
  have hle : Subgroup.zpowers (a ((c : ℕ) : ZMod (2 * m))) ≤
      (Subgroup.zpowers (DihedralGroup.r ((c : ℕ) : ZMod m))).comap (toDihedralHom m) := by
    rw [Subgroup.zpowers_le, Subgroup.mem_comap, toDihedralHom_a, map_natCast]
    exact Subgroup.mem_zpowers _
  let S := Subgroup.zpowers (DihedralGroup.r ((c : ℕ) : ZMod m))
  have hcard_S : Nat.card S = m / c := by
    have hinf := DihedralGroup.natCard_dihedralSubgroup_inf_rotations hm hd 0
    rwa [DihedralGroup.dihedralSubgroup_inf_rotations hm hd 0, Nat.div_div_self hc hm.ne'] at hinf
  have hmulQ := (S.comap (toDihedralHom m)).card_mul_index
  have hmulD := S.card_mul_index
  rw [nat_card, S.index_comap_of_surjective (toDihedralHom_surjective m)] at hmulQ
  rw [DihedralGroup.nat_card, hcard_S] at hmulD
  have hidx_pos : 0 < S.index := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmulD; omega
  have hcard_comap : Nat.card (S.comap (toDihedralHom m)) = 2 * (m / c) :=
    mul_right_cancel₀ hidx_pos.ne' (by linarith)
  exact (Subgroup.eq_of_le_of_card_ge hle
    (by rw [card_zpowers_a_of_dvd hm hc2m, Nat.mul_div_assoc 2 hc, hcard_comap])).symm

private lemma dicyclicWingSubgroup_inf_zpowers_a {m d c : ℕ} (hm : 0 < m) (hd : d ∣ m)
    (hc : c ∣ m) (hcd : c ∣ m / d) :
    dicyclicWingSubgroup m d 0 ⊓ Subgroup.zpowers (a ((c : ℕ) : ZMod (2 * m))) =
      Subgroup.zpowers (a ((m / d : ℕ) : ZMod (2 * m))) := by
  rw [dicyclicWingSubgroup_def, ← comap_zpowers_r_of_dvd hm hc,
    ← comap_zpowers_r_of_dvd hm (Nat.div_dvd_of_dvd hd), ← Subgroup.comap_inf]
  congr 1; refine le_antisymm ?_ (le_inf ?_ ?_)
  · exact (inf_le_inf_left _ (Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations _))).trans
      (DihedralGroup.dihedralSubgroup_inf_rotations hm hd 0).le
  · exact Subgroup.zpowers_le.mpr (DihedralGroup.r_div_mem_dihedralSubgroup m d 0)
  · obtain ⟨q, hq⟩ := hcd; rw [Subgroup.zpowers_le]
    exact Subgroup.mem_zpowers_iff.mpr ⟨(q : ℤ), by
      rw [DihedralGroup.r_zpow, Int.cast_natCast, ← Nat.cast_mul, ← hq]⟩

private lemma dicyclicOdd_dtc_step {m d₁ d₂ : ℕ} (hm : 0 < m) (hm_odd : Odd m) (hd₁ : d₁ ∣ m)
    (hd₂ : d₂ ∣ m) (hd : d₁ ∣ d₂) (hstep : m / d₂ < m / d₁)
    {T : TransferSystem (QuaternionGroup m)}
    (h : T.rel (dicyclicWingSubgroup m d₁ 0) (dicyclicWingSubgroup m d₂ 0)) :
    T.rel (Subgroup.zpowers (a ((m / d₁ : ℕ) : ZMod (2 * m)))) (dicyclicWingSubgroup m d₁ 0) := by
  let j : ZMod m := 0 + ((m / d₂ : ℕ) : ZMod m)
  have hL_le : dicyclicWingSubgroup m d₁ j ≤ dicyclicWingSubgroup m d₂ 0 :=
    Subgroup.comap_mono (dihedralSubgroup_shift_le_of_dvd hm hd₁ hd₂ hd 0)
  have hinf : dicyclicWingSubgroup m d₁ 0 ⊓ dicyclicWingSubgroup m d₁ j =
      Subgroup.zpowers (a ((m / d₁ : ℕ) : ZMod (2 * m))) := by
    rw [dicyclicWingSubgroup_def, dicyclicWingSubgroup_def, ← Subgroup.comap_inf,
      dihedralSubgroup_inf_shift hm hd₁ hd₂ hstep 0,
      comap_zpowers_r_of_dvd hm (Nat.div_dvd_of_dvd hd₁)]
  obtain ⟨k, hk_a, hk_wing⟩ := dicyclic_conj_shift_zero (d := d₁) hm hm_odd
    ((m / d₁ : ℕ) : ZMod (2 * m)) j
  have hconj := T.conj (a k) (hinf ▸ T.restrict h hL_le)
  rwa [hk_a, hk_wing] at hconj

/-- In `QuaternionGroup (p ^ n)` ($\mathrm{Dic}_{p^n}$) for an odd prime `p` and `1 ≤ n`, the wing
edge `dicyclicWingSubgroup (p ^ n) 1 0 → dicyclicWingSubgroup (p ^ n) p 0`
($C_4 \to \mathrm{Dic}_p$) induces the DTC restriction
`zpowers (a (p ^ n)) → dicyclicWingSubgroup (p ^ n) 1 0` ($C_2 \to C_4$) together with the cyclic
restrictions $C_2 \to C_{2p}$ and $\bot \to C_p$. -/
theorem dicyclicPrimePow_c2_c4_of_c4_dicp {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n)
    {T : TransferSystem (QuaternionGroup (p ^ n))}
    (h : T.rel (dicyclicWingSubgroup (p ^ n) 1 0) (dicyclicWingSubgroup (p ^ n) p 0)) :
    T.rel (Subgroup.zpowers (a ((p ^ n : ℕ) : ZMod (2 * p ^ n))))
        (dicyclicWingSubgroup (p ^ n) 1 0) ∧
      T.rel (Subgroup.zpowers (a ((p ^ n : ℕ) : ZMod (2 * p ^ n))))
        (Subgroup.zpowers (a ((p ^ (n - 1) : ℕ) : ZMod (2 * p ^ n)))) ∧
      T.rel ⊥ (Subgroup.zpowers (a ((2 * p ^ (n - 1) : ℕ) : ZMod (2 * p ^ n)))) := by
  have hm : 0 < p ^ n := pow_pos hp.pos n
  have hdtc : T.rel (Subgroup.zpowers (a ((p ^ n : ℕ) : ZMod (2 * p ^ n))))
      (dicyclicWingSubgroup (p ^ n) 1 0) := by
    have hstep : p ^ n / p < p ^ n / 1 := by rw [Nat.div_one]; exact Nat.div_lt_self hm hp.one_lt
    simpa only [Nat.div_one] using dicyclicOdd_dtc_step hm (hp.odd_of_ne_two hp2).pow (one_dvd _)
      (dvd_pow_self p (by omega)) (one_dvd p) hstep h
  have hp_dvd : p ^ (n - 1) ∣ p ^ n := Nat.pow_dvd_pow p (Nat.sub_le n 1)
  have hdiv_p : p ^ n / p = p ^ (n - 1) := by simpa only [pow_one] using Nat.pow_div hn hp.pos
  have hc2p_le : Subgroup.zpowers (a ((p ^ (n - 1) : ℕ) : ZMod (2 * p ^ n))) ≤
      dicyclicWingSubgroup (p ^ n) p 0 := by
    rw [← comap_zpowers_r_of_dvd hm hp_dvd, dicyclicWingSubgroup_def]
    exact Subgroup.comap_mono (Subgroup.zpowers_le.mpr
      (hdiv_p ▸ DihedralGroup.r_div_mem_dihedralSubgroup (p ^ n) p 0))
  have hinf_c2p : dicyclicWingSubgroup (p ^ n) 1 0 ⊓
      Subgroup.zpowers (a ((p ^ (n - 1) : ℕ) : ZMod (2 * p ^ n))) =
      Subgroup.zpowers (a ((p ^ n : ℕ) : ZMod (2 * p ^ n))) := by
    simpa only [Nat.div_one] using dicyclicWingSubgroup_inf_zpowers_a hm (one_dvd _) hp_dvd
      (by rwa [Nat.div_one])
  have hc2_c2p := hinf_c2p ▸ T.restrict h hc2p_le
  have hinf_cp : Subgroup.zpowers (a ((p ^ n : ℕ) : ZMod (2 * p ^ n))) ⊓
      Subgroup.zpowers (a ((2 * p ^ (n - 1) : ℕ) : ZMod (2 * p ^ n))) = ⊥ := by
    rw [zpowers_a_inf_two_mul_pow hp hp2 hn le_rfl, ZMod.natCast_self, a_zero,
      Subgroup.zpowers_one_eq_bot]
  exact ⟨hdtc, hc2_c2p, hinf_cp ▸ T.restrict hc2_c2p (zpowers_a_le_of_dvd (dvd_mul_left _ 2))⟩

/-- In `QuaternionGroup (p ^ n)` ($\mathrm{Dic}_{p^n}$) for an odd prime `p` and `1 ≤ i < n`, the
edge
`dicyclicWingSubgroup (p ^ n) (p ^ (n - i)) 0 → dicyclicWingSubgroup (p ^ n) (p ^ (n - i + 1)) 0`
($\mathrm{Dic}_{p^{n-i}} \to \mathrm{Dic}_{p^{n-i+1}}$) induces the DTC restriction
`zpowers (a (p ^ i)) → dicyclicWingSubgroup (p ^ n) (p ^ (n - i)) 0`
($C_{2 p^{n-i}} \to \mathrm{Dic}_{p^{n-i}}$) together with the restrictions
$C_{2 p^{n-i}} \to C_{2 p^{n-i+1}}$, $C_2 \to C_4$, and $C_{p^{n-i}} \to C_{p^{n-i+1}}$. -/
theorem dicyclicPrimePow_c2pni_dicpni_of_dicpni_succ {p n i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hi : 1 ≤ i) (hin : i < n)
    {T : TransferSystem (QuaternionGroup (p ^ n))}
    (h : T.rel (dicyclicWingSubgroup (p ^ n) (p ^ (n - i)) 0)
      (dicyclicWingSubgroup (p ^ n) (p ^ (n - i + 1)) 0)) :
    T.rel (Subgroup.zpowers (a ((p ^ i : ℕ) : ZMod (2 * p ^ n))))
        (dicyclicWingSubgroup (p ^ n) (p ^ (n - i)) 0) ∧
      T.rel (Subgroup.zpowers (a ((p ^ i : ℕ) : ZMod (2 * p ^ n))))
        (Subgroup.zpowers (a ((p ^ (i - 1) : ℕ) : ZMod (2 * p ^ n)))) ∧
      T.rel (Subgroup.zpowers (a ((p ^ n : ℕ) : ZMod (2 * p ^ n))))
        (dicyclicWingSubgroup (p ^ n) 1 0) ∧
      T.rel (Subgroup.zpowers (a ((2 * p ^ i : ℕ) : ZMod (2 * p ^ n))))
        (Subgroup.zpowers (a ((2 * p ^ (i - 1) : ℕ) : ZMod (2 * p ^ n)))) := by
  have hm : 0 < p ^ n := pow_pos hp.pos n
  have hd₁ : p ^ (n - i) ∣ p ^ n := Nat.pow_dvd_pow p (Nat.sub_le n i)
  have hpi_dvd : p ^ i ∣ p ^ n := Nat.pow_dvd_pow p hin.le
  have hpi1_dvd : p ^ (i - 1) ∣ p ^ n := Nat.pow_dvd_pow p (by omega)
  have hdiv1 : p ^ n / p ^ (n - i) = p ^ i := by
    rw [Nat.pow_div (Nat.sub_le n i) hp.pos, show n - (n - i) = i by omega]
  have hdiv2 : p ^ n / p ^ (n - i + 1) = p ^ (i - 1) := by
    rw [Nat.pow_div (by omega) hp.pos, show n - (n - i + 1) = i - 1 by omega]
  have hdtc : T.rel (Subgroup.zpowers (a ((p ^ i : ℕ) : ZMod (2 * p ^ n))))
      (dicyclicWingSubgroup (p ^ n) (p ^ (n - i)) 0) :=
    hdiv1 ▸ dicyclicOdd_dtc_step hm (hp.odd_of_ne_two hp2).pow hd₁ (Nat.pow_dvd_pow p (by omega))
      (Nat.pow_dvd_pow p (Nat.le_succ _))
      (by rw [hdiv1, hdiv2]; exact Nat.pow_lt_pow_right hp.one_lt (by omega)) h
  have hspine_le : Subgroup.zpowers (a ((p ^ (i - 1) : ℕ) : ZMod (2 * p ^ n))) ≤
      dicyclicWingSubgroup (p ^ n) (p ^ (n - i + 1)) 0 := by
    rw [← comap_zpowers_r_of_dvd hm hpi1_dvd, dicyclicWingSubgroup_def]
    exact Subgroup.comap_mono (Subgroup.zpowers_le.mpr
      (hdiv2 ▸ DihedralGroup.r_div_mem_dihedralSubgroup (p ^ n) (p ^ (n - i + 1)) 0))
  have hinf_spine := hdiv1 ▸ dicyclicWingSubgroup_inf_zpowers_a hm hd₁ hpi1_dvd
    (hdiv1.symm ▸ Nat.pow_dvd_pow p (Nat.sub_le i 1))
  have hspine := hinf_spine ▸ T.restrict h hspine_le
  have hc4_le : dicyclicWingSubgroup (p ^ n) 1 0 ≤ dicyclicWingSubgroup (p ^ n) (p ^ (n - i)) 0 :=
    Subgroup.comap_mono (dihedralSubgroup_le_of_dvd hm (one_dvd _) hd₁ (one_dvd _) 0)
  have hinf_c4 : Subgroup.zpowers (a ((p ^ i : ℕ) : ZMod (2 * p ^ n))) ⊓
      dicyclicWingSubgroup (p ^ n) 1 0 =
      Subgroup.zpowers (a ((p ^ n : ℕ) : ZMod (2 * p ^ n))) := by
    rw [inf_comm]
    simpa only [Nat.div_one] using dicyclicWingSubgroup_inf_zpowers_a hm (one_dvd _) hpi_dvd
      (by rwa [Nat.div_one])
  exact ⟨hdtc, hspine, hinf_c4 ▸ T.restrict hdtc hc4_le,
    zpowers_a_inf_two_mul_pow hp hp2 hi hin.le ▸
      T.restrict hspine (zpowers_a_le_of_dvd (dvd_mul_left _ 2))⟩

end DicyclicRestrictions

end Papers.arxiv_2511_13439
