module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nogata, "Non-isomorphic metacyclic
   $p$-groups of split type with the same group zeta function", arXiv:2512.24546,
   https://arxiv.org/abs/2512.24546v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.Semidihedral
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.Metacyclic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2512_24546.GroupZeta
public import Papers.arxiv_2512_24546.MetacyclicTwoStructure

import PaperLib.GroupTheory.PGroup.AgemoOhm
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.SpecificGroups.Dihedral
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# Subgroup-Order Formulas for Finite Metacyclic 2-Groups (Fact 2.10)

This module formalizes Fact 2.10(1)–(5) (`fac:metacyclic-2-subgroup-numbers`) of Nogata
(`arXiv:2512.24546`, citing Berkovich 2011) for arbitrary finite metacyclic $2$-groups, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_24546.metacyclic_two_subgroupOrderCount_case1`,
  `Papers.arxiv_2512_24546.metacyclic_two_subgroupOrderCount_case2`,
  `Papers.arxiv_2512_24546.metacyclic_two_subgroupOrderCount_case3`,
  `Papers.arxiv_2512_24546.metacyclic_two_subgroupOrderCount_case4`,
  `Papers.arxiv_2512_24546.metacyclic_two_subgroupOrderCount_case5_card`: Fact 2.10(1)–(5),
  explicit formulas for $a_{2^t}(G)$ and $|G|$.

## Source correspondence

* `main.tex` (`arXiv:2512.24546`):
  * Section 2, Fact 2.10:
    `metacyclic_two_subgroupOrderCount_case1`, `metacyclic_two_subgroupOrderCount_case2`,
    `subgroupOrderCount_dihedral_two`, `subgroupOrderCount_quaternion_two`,
    `subgroupOrderCount_semidihedral_two`, `metacyclic_two_subgroupOrderCount_case3`,
    `metacyclic_two_subgroupOrderCount_case4`, `metacyclic_two_subgroupOrderCount_case5_card`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_24546

private theorem ncard_coe_subgroup {G : Type*} [Group G] (H : Subgroup G) :
    (H : Set G).ncard = Nat.card H := (Nat.card_coe_set_eq (H : Set G)).symm

private theorem pow_natCard_eq_one {G : Type*} [Group G] (x : G) :
    x ^ Nat.card G = 1 := orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard x)

private theorem exists_pow_lt_of_mem_zpowers {G : Type*} [Group G] {a g : G} {N : ℕ}
    (hord : orderOf a = N) (hpos : 0 < N) (hg : g ∈ Subgroup.zpowers a) :
    ∃ x < N, g = a ^ x := by
  obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have hN : (0 : ℤ) < N := Nat.cast_pos.mpr hpos
  refine ⟨(r % (N : ℤ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg r hN.ne')).mpr (Int.emod_lt_of_pos r hN), ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg r hN.ne')]
  have := zpow_mod_orderOf a r; rw [hord] at this; exact this.symm

private theorem subgroupOrderCount_natCard (G : Type*) [Group G] [Finite G] :
    subgroupOrderCount G (Nat.card G) = 1 := by
  have hsing : {H : Subgroup G | Nat.card H = Nat.card G} = {(⊤ : Subgroup G)} := by
    ext H; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hH ↦ SetLike.coe_injective (Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      (by rw [Subgroup.coe_top, Set.ncard_univ, ncard_coe_subgroup, hH])),
      fun h ↦ h ▸ Nat.card_congr Subgroup.topEquiv.toEquiv⟩
  rw [subgroupOrderCount_def, hsing, Set.ncard_singleton]

private theorem subgroupOrderCount_two_eq_omegaTwoSet_ncard_sub_one
    (G : Type*) [Group G] [Finite G] :
    subgroupOrderCount G 2 = (omegaTwoSet G 1).ncard - 1 := by
  have hord2 : ∀ x ∈ omegaTwoSet G 1 \ {1}, orderOf x = 2 := fun x hx ↦ by
    rw [Set.mem_sdiff, mem_omegaTwoSet_iff, Set.mem_singleton_iff] at hx
    exact ((Nat.dvd_prime Nat.prime_two).mp
      (orderOf_dvd_of_pow_eq_one (by simpa using hx.1))).resolve_left
        (by simpa [orderOf_eq_one_iff] using hx.2)
  have hbij : {H : Subgroup G | Nat.card H = 2}.ncard = (omegaTwoSet G 1 \ {1}).ncard := by
    symm
    refine Set.ncard_congr (fun x _ ↦ Subgroup.zpowers x)
      (fun x hx ↦ by rw [Set.mem_ofPred_eq, Nat.card_zpowers, hord2 x hx])
      (fun x y hx hy hxy ↦ ?_) (fun H hH ↦ ?_)
    · obtain ⟨k, hk, rfl⟩ :=
        exists_pow_lt_of_mem_zpowers (hord2 y hy) (by norm_num) (hxy ▸ Subgroup.mem_zpowers x)
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · simp at hx
      · simp
    · rw [Set.mem_ofPred_eq] at hH
      have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨⟨x, hxH⟩, hne⟩ := exists_ne (1 : H)
      have hx1 : x ≠ 1 := fun h ↦ hne (Subtype.ext h)
      have hdvd : orderOf x ∣ 2 := by
        rw [← Nat.card_zpowers, ← hH]
        exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hxH)
      have hord : orderOf x = 2 := ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left
        (by simpa [orderOf_eq_one_iff] using hx1)
      exact ⟨x, ⟨by rw [mem_omegaTwoSet_iff, pow_one, ← hord, pow_orderOf_eq_one], hx1⟩,
        SetLike.coe_injective (Set.eq_of_subset_of_ncard_le
        (Subgroup.zpowers_le.mpr hxH)
        (by rw [ncard_coe_subgroup, ncard_coe_subgroup, Nat.card_zpowers, hord, hH]))⟩
  rw [subgroupOrderCount_def, hbij, Set.ncard_sdiff (Set.singleton_subset_iff.mpr (by simp)),
    Set.ncard_singleton]

private theorem natCard_comap_mk' {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (K : Subgroup (G ⧸ N)) :
    Nat.card (K.comap (QuotientGroup.mk' N)) = Nat.card N * Nat.card K := by
  have h := ncard_preimage_quotient N (K : Set (G ⧸ N))
  rwa [← Subgroup.coe_comap, ncard_coe_subgroup, ncard_coe_subgroup] at h

private theorem subgroupOrderCount_quotient_eq_ncard_le {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (k : ℕ) :
    {H : Subgroup G | Nat.card H = Nat.card N * k ∧ N ≤ H}.ncard =
      subgroupOrderCount (G ⧸ N) k := by
  rw [subgroupOrderCount_def]; symm
  refine Set.ncard_congr (fun K _ ↦ K.comap (QuotientGroup.mk' N)) ?_
    (fun _ _ _ _ h ↦ Subgroup.comap_injective (QuotientGroup.mk'_surjective N) h) ?_
  · intro K hK; rw [Set.mem_ofPred_eq] at hK ⊢
    refine ⟨by rw [natCard_comap_mk', hK], fun x hx ↦ ?_⟩
    change QuotientGroup.mk' N x ∈ K
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]; exact K.one_mem
  · intro H hH; rw [Set.mem_ofPred_eq] at hH
    have hcomap : (H.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = H := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hH.2]
    refine ⟨H.map (QuotientGroup.mk' N), ?_, hcomap⟩
    rw [Set.mem_ofPred_eq]
    have hcard := natCard_comap_mk' N (H.map (QuotientGroup.mk' N))
    rw [hcomap, hH.1] at hcard; exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hcard.symm


private theorem subgroupOrderCount_zmod_two_pow (ℓ : ℕ) :
    ∀ t ≤ ℓ, subgroupOrderCount (Multiplicative (ZMod (2 ^ ℓ))) (2 ^ t) = 1 := fun t ht ↦ by
  have : NeZero (2 ^ ℓ) := ⟨pow_ne_zero ℓ (by norm_num)⟩
  let H₀ : Subgroup (Multiplicative (ZMod (2 ^ ℓ))) :=
    Subgroup.zpowers (Multiplicative.ofAdd ((2 ^ (ℓ - t) : ℕ) : ZMod (2 ^ ℓ)))
  have hH₀_card : Nat.card H₀ = 2 ^ t := by
    rw [Nat.card_zpowers, show Multiplicative.ofAdd ((2 ^ (ℓ - t) : ℕ) : ZMod (2 ^ ℓ)) =
      (Multiplicative.ofAdd (1 : ZMod (2 ^ ℓ))) ^ (2 ^ (ℓ - t)) by
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one], orderOf_pow,
      show orderOf (Multiplicative.ofAdd (1 : ZMod (2 ^ ℓ))) = 2 ^ ℓ by simp,
      Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (Nat.sub_le ℓ t)),
      Nat.pow_div (Nat.sub_le ℓ t) (by norm_num), Nat.sub_sub_self ht]
  have hsing : {H : Subgroup (Multiplicative (ZMod (2 ^ ℓ))) | Nat.card H = 2 ^ t} = {H₀} := by
    ext H; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hH ↦ ?_, fun h ↦ h ▸ hH₀_card⟩
    have hsub : ∀ K : Subgroup (Multiplicative (ZMod (2 ^ ℓ))), Nat.card K = 2 ^ t →
        (K : Set _) = omegaTwoSet (Multiplicative (ZMod (2 ^ ℓ))) t := fun K hK ↦ by
      have hcard : Nat.card (Multiplicative (ZMod (2 ^ ℓ))) = 2 ^ ℓ := by
        simp [Nat.card_eq_fintype_card, ZMod.card]
      exact Set.eq_of_subset_of_ncard_le (fun x hx ↦ by
        rw [mem_omegaTwoSet_iff]
        have h1 : (⟨x, hx⟩ : K) ^ (2 ^ t) = 1 := hK ▸ pow_natCard_eq_one (⟨x, hx⟩ : K)
        simpa using congrArg Subtype.val h1)
        (by
          rw [omegaTwoSet_ncard_of_isCyclic_two_pow hcard, min_eq_left ht,
            ncard_coe_subgroup, hK])
    exact SetLike.coe_injective ((hsub H hH).trans (hsub H₀ hH₀_card).symm)
  rw [subgroupOrderCount_def, hsing, Set.ncard_singleton]

/-- Fact 2.10(1): A cyclic $2$-group of order $2^\ell$ has a unique subgroup of order $2^t$ for
every $0 \le t \le \ell$. -/
theorem metacyclic_two_subgroupOrderCount_case1 {G : Type*} [Group G] {ℓ : ℕ}
    (_hcard : Nat.card G = 2 ^ ℓ) (hiso : Nonempty (G ≃* Multiplicative (ZMod (2 ^ ℓ)))) :
    ∀ t ≤ ℓ, subgroupOrderCount G (2 ^ t) = 1 := by
  obtain ⟨e⟩ := hiso; intro t ht; rw [subgroupOrderCount_congr e]
  exact subgroupOrderCount_zmod_two_pow ℓ t ht


/-! ### 5. Fact 2.10(2): Subgroup Numbers for Dihedral, Quaternion, and Semidihedral 2-Groups -/

private theorem omegaTwoSet_one_ncard_eq_natCard_sq (G : Type*) [Group G] :
    (omegaTwoSet G 1).ncard = Nat.card {g : G // g ^ 2 = 1} := by
  rw [← Nat.card_coe_set_eq, omegaTwoSet_def]; simp only [pow_one]; rfl

/-- For $\ell \ge 3$, $D_{2^\ell}$ has $2^{\ell-1} + 1$ subgroups of order $2$. -/
theorem subgroupOrderCount_dihedral_two {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    subgroupOrderCount (DihedralGroup (2 ^ (ℓ - 1))) 2 = 2 ^ (ℓ - 1) + 1 := by
  have hsplit : 2 ^ (ℓ - 1) = 2 * 2 ^ (ℓ - 2) := by
    rw [show ℓ - 1 = (ℓ - 2) + 1 by omega, pow_succ']
  rw [subgroupOrderCount_two_eq_omegaTwoSet_ncard_sub_one, omegaTwoSet_one_ncard_eq_natCard_sq]
  have h := DihedralGroup.natCard_sq_eq_one_even (m := 2 ^ (ℓ - 2)) (by positivity)
  rw [← hsplit] at h; rw [h]; omega

/-- For $\ell \ge 3$, $Q_{2^\ell}$ has a unique subgroup of order $2$. -/
theorem subgroupOrderCount_quaternion_two {ℓ : ℕ} (_hℓ : 3 ≤ ℓ) :
    subgroupOrderCount (QuaternionGroup (2 ^ (ℓ - 2))) 2 = 1 := by
  rw [subgroupOrderCount_two_eq_omegaTwoSet_ncard_sub_one, omegaTwoSet_one_ncard_eq_natCard_sq,
    QuaternionGroup.natCard_sq_eq_one (n := 2 ^ (ℓ - 2)) (by positivity)]

/-- For $\ell \ge 4$, $\mathrm{SD}_{2^\ell}$ has $2^{\ell-2} + 1$ subgroups of order $2$. -/
theorem subgroupOrderCount_semidihedral_two {ℓ : ℕ} (hℓ : 4 ≤ ℓ) :
    subgroupOrderCount (SemidihedralGroup (ℓ - 4)) 2 = 2 ^ (ℓ - 2) + 1 := by
  have : Finite (SemidihedralGroup (ℓ - 4)) :=
    Nat.finite_of_card_ne_zero (by rw [SemidihedralGroup.nat_card]; positivity)
  rw [subgroupOrderCount_two_eq_omegaTwoSet_ncard_sub_one, omegaTwoSet_one_ncard_eq_natCard_sq,
    SemidihedralGroup.natCard_sq_eq_one, show ℓ - 4 + 2 = ℓ - 2 by omega]
  have : 0 < 2 ^ (ℓ - 2) := by positivity
  omega

private theorem subgroupOrderCount_eq_quotient_of_cyclic_index_two {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [IsCyclic A] (hA_idx : A.index = 2)
    (N : Subgroup G) [N.Normal] (hNA : N ≤ A) (hN2 : Nat.card N = 2)
    {t : ℕ} (ht : 2 ≤ t) :
    subgroupOrderCount G (2 ^ t) = subgroupOrderCount (G ⧸ N) (2 ^ (t - 1)) := by
  have h2t : 2 ^ t = Nat.card N * 2 ^ (t - 1) := by
    rw [hN2, ← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [← subgroupOrderCount_quotient_eq_ncard_le N (2 ^ (t - 1)), subgroupOrderCount_def]
  congr 1; ext H; simp only [Set.mem_ofPred_eq, h2t]
  refine ⟨fun hH ↦ ⟨hH, ?_⟩, fun hH ↦ hH.1⟩
  have hH_card : Nat.card H = 2 ^ t := h2t ▸ hH
  have hA_norm : A.Normal := Subgroup.normal_of_index_eq_two hA_idx
  have hinf_card : 2 ≤ Nat.card (H ⊓ A : Subgroup G) := by
    let φ : H →* G ⧸ A := (QuotientGroup.mk' A).comp H.subtype
    have hker : φ.ker = A.subgroupOf H := by
      ext ⟨x, hx⟩; change QuotientGroup.mk' A x = 1 ↔ x ∈ A
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    have he := QuotientGroup.quotientKerEquivRange φ
    have hmul : Nat.card φ.ker * Nat.card φ.range = Nat.card H := by
      rw [← Nat.card_congr he.toEquiv, ← Subgroup.index_eq_card]; exact φ.ker.card_mul_index
    have hrg_le : Nat.card φ.range ≤ 2 := by
      have hdvd := Subgroup.card_subgroup_dvd_card φ.range
      have hQ2 : Nat.card (G ⧸ A) = 2 := by rw [← Subgroup.index_eq_card]; exact hA_idx
      rw [hQ2] at hdvd; exact Nat.le_of_dvd (by norm_num) hdvd
    have hker_eq : Nat.card φ.ker = Nat.card (H ⊓ A : Subgroup G) := by
      rw [hker]
      exact Nat.card_congr
        { toFun := fun ⟨⟨x, hxH⟩, hxA⟩ ↦ ⟨x, hxH, hxA⟩
          invFun := fun ⟨x, hxH, hxA⟩ ↦ ⟨⟨x, hxH⟩, hxA⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have h4 : 4 ≤ 2 ^ t := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) ht; norm_num at this; exact this
    rw [hker_eq, hH_card] at hmul; nlinarith
  have hdvd_inf : Nat.card (H ⊓ A : Subgroup G) ∣ 2 ^ t := by
    rw [← hH_card]; exact Subgroup.card_dvd_of_le inf_le_left
  obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_inf
  have h2dvd : 2 ∣ Nat.card (H ⊓ A : Subgroup G) := by
    rw [hk_eq]; exact dvd_pow_self 2 (by rintro rfl; rw [pow_zero] at hk_eq; omega)
  have : Fintype (H ⊓ A : Subgroup G) := Fintype.ofFinite _
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨⟨x, hxH, hxA⟩, hx_ord⟩ :=
    exists_prime_orderOf_dvd_card (G := (H ⊓ A : Subgroup G)) 2
      (Nat.card_eq_fintype_card (α := (H ⊓ A : Subgroup G)) ▸ h2dvd)
  have hx_ordG : orderOf x = 2 :=
    (orderOf_injective (H ⊓ A).subtype Subtype.val_injective ⟨x, hxH, hxA⟩).trans hx_ord
  have hA_sub : ∀ K₁ K₂ : Subgroup G, K₁ ≤ A → K₂ ≤ A → Nat.card K₁ = 2 → Nat.card K₂ = 2 →
      K₁ = K₂ := fun K₁ K₂ h1 h2 hc1 hc2 ↦ by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := A)
    have hordg : orderOf g = Nat.card A := orderOf_eq_card_of_forall_mem_zpowers hg
    have h2A : 2 ∣ Nat.card A := by rw [← hc1]; exact Subgroup.card_dvd_of_le h1
    have hmem2 : ∀ K : Subgroup G, K ≤ A → Nat.card K = 2 →
        ∀ y : G, y ∈ K → y = 1 ∨ y = (g ^ (Nat.card A / 2) : A).1 := fun K hKA hK2 y hy ↦ by
      have hy2 : y ^ 2 = 1 := by
        have h := pow_natCard_eq_one (⟨y, hy⟩ : K); rw [hK2] at h
        simpa using congrArg Subtype.val h
      obtain ⟨r, hr⟩ := hg ⟨y, hKA hy⟩
      have hpos : (0 : ℤ) < Nat.card A := Nat.cast_pos.mpr Nat.card_pos
      set s : ℕ := (r % (Nat.card A : ℤ)).toNat
      have hs_lt : s < Nat.card A :=
        (Int.toNat_lt (Int.emod_nonneg r hpos.ne')).mpr (Int.emod_lt_of_pos r hpos)
      have hgs : g ^ s = ⟨y, hKA hy⟩ := by
        rw [← hr, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg r hpos.ne')]
        have := zpow_mod_orderOf g r; rw [hordg] at this; exact this
      have hdvd : Nat.card A ∣ 2 * s := hordg ▸ orderOf_dvd_of_pow_eq_one (by
        rw [mul_comm, pow_mul, hgs]; exact Subtype.ext hy2)
      obtain ⟨q, hq⟩ := h2A
      have hsd : q ∣ s := (mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0)).mp (by rw [← hq]; exact hdvd)
      obtain ⟨j, hj⟩ := hsd
      have hj2 : j < 2 := by nlinarith
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · left; rw [mul_zero] at hj; rw [hj, pow_zero] at hgs
        exact (congrArg Subtype.val hgs).symm
      · right; rw [mul_one] at hj
        rw [show Nat.card A / 2 = q by rw [hq]; omega, ← hj]; exact (congrArg Subtype.val hgs).symm
    have hK_eq : ∀ K : Subgroup G, K ≤ A → Nat.card K = 2 →
        (K : Set G) = {1, (g ^ (Nat.card A / 2) : A).1} := fun K hKA hK2 ↦ by
      have hsub : (K : Set G) ⊆ {1, (g ^ (Nat.card A / 2) : A).1} := fun y hy ↦ by
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem2 K hKA hK2 y hy
      have hne : (1 : G) ≠ (g ^ (Nat.card A / 2) : A).1 := fun h ↦ by
        have h1' : g ^ (Nat.card A / 2) = 1 := Subtype.ext h.symm
        have hdvd := hordg ▸ orderOf_dvd_of_pow_eq_one h1'
        have hposA : 0 < Nat.card A := Nat.card_pos
        have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hposA h2A) (by norm_num)) hdvd
        omega
      exact Set.eq_of_subset_of_ncard_le hsub (by
        rw [ncard_coe_subgroup, hK2, Set.ncard_pair hne])
    exact SetLike.coe_injective ((hK_eq K₁ h1 hc1).trans (hK_eq K₂ h2 hc2).symm)
  have hNeq : N = Subgroup.zpowers x :=
    hA_sub N (Subgroup.zpowers x) hNA (Subgroup.zpowers_le.mpr hxA) hN2
      (by rw [Nat.card_zpowers, hx_ordG])
  rw [hNeq]; exact Subgroup.zpowers_le.mpr hxH

private theorem subgroupOrderCount_dihedral_two_pow :
    ∀ m : ℕ, 1 ≤ m → ∀ t, 1 ≤ t → t ≤ m →
      subgroupOrderCount (DihedralGroup (2 ^ m)) (2 ^ t) = 2 ^ (m + 1 - t) + 1 := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ t ht htm
    by_cases ht1 : t = 1
    · subst ht1
      rw [pow_one, subgroupOrderCount_two_eq_omegaTwoSet_ncard_sub_one,
        omegaTwoSet_one_ncard_eq_natCard_sq]
      have h := DihedralGroup.natCard_sq_eq_one_even (m := 2 ^ m) (by positivity)
      rw [show 2 ^ (m + 1) = 2 * 2 ^ m by rw [pow_succ']]
      rw [h, show m + 1 + 1 - 1 = m + 1 by omega, pow_succ']; omega
    · have ht2 : 2 ≤ t := by omega
      have hm1 : 1 ≤ m := by omega
      let cHom : ZMod (2 ^ (m + 1)) →+ ZMod (2 ^ m) :=
        (ZMod.castHom (show 2 ^ m ∣ 2 ^ (m + 1) by rw [pow_succ']; exact dvd_mul_left _ _)
          (ZMod (2 ^ m))).toAddMonoidHom
      let φ : DihedralGroup (2 ^ (m + 1)) →* DihedralGroup (2 ^ m) :=
        { toFun := fun g ↦ match g with
            | DihedralGroup.r i => DihedralGroup.r (cHom i)
            | DihedralGroup.sr i => DihedralGroup.sr (cHom i)
          map_one' := by change DihedralGroup.r (cHom 0) = DihedralGroup.r 0; simp
          map_mul' := fun x y ↦ by
            cases x <;> cases y <;>
              simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
                DihedralGroup.sr_mul_sr, map_add, map_sub] }
      have hsurj : Function.Surjective φ := fun y ↦ by
        have hc : Function.Surjective cHom := ZMod.castHom_surjective
          (show 2 ^ m ∣ 2 ^ (m + 1) by rw [pow_succ']; exact dvd_mul_left _ _)
        cases y with
        | r j => obtain ⟨i, rfl⟩ := hc j; exact ⟨DihedralGroup.r i, rfl⟩
        | sr j => obtain ⟨i, rfl⟩ := hc j; exact ⟨DihedralGroup.sr i, rfl⟩
      have hkerA : φ.ker ≤ TauCeti.dihedralRotations (2 ^ (m + 1)) := fun g hg ↦ by
        cases g with
        | r i => exact TauCeti.r_mem_dihedralRotations i
        | sr i => exact absurd hg (by change DihedralGroup.sr _ ≠ DihedralGroup.r 0; simp)
      let eQ : DihedralGroup (2 ^ (m + 1)) ⧸ φ.ker ≃* DihedralGroup (2 ^ m) :=
        QuotientGroup.quotientKerEquivOfSurjective φ hsurj
      have hker2 : Nat.card φ.ker = 2 := by
        have hmul : Nat.card φ.ker * Nat.card (DihedralGroup (2 ^ m)) =
            Nat.card (DihedralGroup (2 ^ (m + 1))) := by
          rw [← Nat.card_congr eQ.toEquiv, ← Subgroup.index_eq_card]; exact φ.ker.card_mul_index
        rw [DihedralGroup.nat_card, DihedralGroup.nat_card] at hmul
        have h2 : 2 * 2 ^ (m + 1) = 2 * (2 * 2 ^ m) := by rw [pow_succ']
        have hpos : 0 < 2 * 2 ^ m := by positivity
        nlinarith
      rw [subgroupOrderCount_eq_quotient_of_cyclic_index_two (TauCeti.dihedralRotations _)
        (TauCeti.index_dihedralRotations _) φ.ker hkerA hker2 ht2,
        subgroupOrderCount_congr eQ, ih hm1 (t - 1) (by omega) (by omega),
        show m + 1 - (t - 1) = m + 1 + 1 - t by omega]

/-- **Fact 2.10(2)**: For a finite $2$-group $G$ of order $2^\ell$ ($\ell \ge 3$) with $w(G) = 0$
isomorphic to $D_{2^\ell}$, $Q_{2^\ell}$, or ($\ell \ge 4$) $\mathrm{SD}_{2^\ell}$, we have
$a_1(G) = a_{2^\ell}(G) = 1$ and $a_{2^t}(G) = 2^{\ell-t} + 1$ for every $2 \le t < \ell$. -/
theorem metacyclic_two_subgroupOrderCount_case2 {G : Type*} [Group G] [Finite G] {ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) (hcard : Nat.card G = 2 ^ ℓ) (_hw : berkovichW G = 0)
    (hiso : Nonempty (G ≃* DihedralGroup (2 ^ (ℓ - 1))) ∨
      Nonempty (G ≃* QuaternionGroup (2 ^ (ℓ - 2))) ∨
      (4 ≤ ℓ ∧ Nonempty (G ≃* SemidihedralGroup (ℓ - 4)))) :
    subgroupOrderCount G 1 = 1 ∧ subgroupOrderCount G (2 ^ ℓ) = 1 ∧
    ∀ t, 2 ≤ t → t < ℓ → subgroupOrderCount G (2 ^ t) = 2 ^ (ℓ - t) + 1 := by
  refine ⟨subgroupOrderCount_one G, hcard ▸ subgroupOrderCount_natCard G, fun t ht htl ↦ ?_⟩
  rcases hiso with h1 | h2 | ⟨hℓ4, ⟨e⟩⟩
  · obtain ⟨e⟩ := h1
    rw [subgroupOrderCount_congr e,
      subgroupOrderCount_dihedral_two_pow (ℓ - 1) (by omega) t (by omega) (by omega),
      show ℓ - 1 + 1 - t = ℓ - t by omega]
  · obtain ⟨e⟩ := h2
    rw [subgroupOrderCount_congr e]
    have h2 : 2 ≤ 2 ^ (ℓ - 2) := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ ℓ - 2 by omega); simpa using this
    have hZA : Subgroup.center (QuaternionGroup (2 ^ (ℓ - 2))) ≤
        TauCeti.quaternionRotations (2 ^ (ℓ - 2)) := by
      rw [QuaternionGroup.center_eq_zpowers_a h2]
      exact Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations _)
    rw [subgroupOrderCount_eq_quotient_of_cyclic_index_two (TauCeti.quaternionRotations _)
      (TauCeti.index_quaternionRotations _) (Subgroup.center _) hZA
      (QuaternionGroup.natCard_center h2) ht,
      subgroupOrderCount_congr (QuaternionGroup.quotientCenterMulEquiv h2),
      subgroupOrderCount_dihedral_two_pow (ℓ - 2) (by omega) (t - 1) (by omega) (by omega),
      show ℓ - 2 + 1 - (t - 1) = ℓ - t by omega]
  · rw [subgroupOrderCount_congr e]
    have : Finite (SemidihedralGroup (ℓ - 4)) := Finite.of_equiv G e.toEquiv
    let A := SplitMetacyclicGroup.baseSubgroup (2 ^ ((ℓ - 4) + 3)) 2
      (SemidihedralGroup.scaleUnit (ℓ - 4)) (SemidihedralGroup.scaleUnit_sq (ℓ - 4))
    have hZA : Subgroup.center (SemidihedralGroup (ℓ - 4)) ≤ A := by
      rw [SemidihedralGroup.center_eq_zpowers]
      exact Subgroup.zpowers_le.mpr ((SplitMetacyclicGroup.mem_baseSubgroup_iff _).mpr rfl)
    rw [subgroupOrderCount_eq_quotient_of_cyclic_index_two A
      (SplitMetacyclicGroup.index_baseSubgroup _ _ _ _) (Subgroup.center _) hZA
      (SemidihedralGroup.natCard_center (ℓ - 4)) ht,
      subgroupOrderCount_congr (SemidihedralGroup.quotientCenterMulEquiv (ℓ - 4)),
      subgroupOrderCount_dihedral_two_pow (ℓ - 4 + 2) (by omega) (t - 1) (by omega) (by omega),
      show ℓ - 4 + 2 + 1 - (t - 1) = ℓ - t by omega]

/-! ### 6. Fact 2.10(3)–(5): No-$Q_8$ Lemma and Subgroup Numbers for $w > 0$ -/

private theorem no_quaternionEight_of_omegaTwoOne_four {G : Type*} [Group G] [Finite G]
    [Group.IsMetacyclic G] (W : Subgroup G) (hW : (W : Set G) = omegaTwoSet G 1)
    (hW4 : Nat.card W = 4) (H : Subgroup G) (e : H ≃* QuaternionGroup 2) : False := by
  have hW_norm : W.Normal := normal_of_coe_eq_omegaTwoSet W hW
  let Z : Subgroup G := H ⊓ W
  have hZ2 : Nat.card Z = 2 := by
    have hZ_coe : (Z : Set G) = Subtype.val '' omegaTwoSet H 1 := by
      ext g; simp only [Z, Subgroup.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, hW,
        mem_omegaTwoSet_iff, pow_one, Set.mem_image]
      exact ⟨fun ⟨hgH, hg2⟩ ↦ ⟨⟨g, hgH⟩, Subtype.ext hg2, rfl⟩,
        fun ⟨⟨x, hxH⟩, hx2, hgx⟩ ↦ hgx ▸ ⟨hxH, congrArg Subtype.val hx2⟩⟩
    rw [← ncard_coe_subgroup, hZ_coe, Set.ncard_image_of_injective _ Subtype.val_injective,
      omegaTwoSet_ncard_congr e, omegaTwoSet_one_ncard_eq_natCard_sq,
      QuaternionGroup.natCard_sq_eq_one (n := 2) (by norm_num)]
  have hH8 : Nat.card H = 8 := by
    rw [Nat.card_congr e.toEquiv, QuaternionGroup.nat_card]
  let K : Subgroup G := H ⊔ W
  have hK16 : Nat.card K = 16 := by
    have hK_eq : K = (H.map (QuotientGroup.mk' W)).comap (QuotientGroup.mk' W) := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
    let φ : H →* G ⧸ W := (QuotientGroup.mk' W).comp H.subtype
    have hker : Nat.card φ.ker = 2 := by
      have he : φ.ker ≃ Z :=
        { toFun := fun ⟨⟨x, hxH⟩, hxW⟩ ↦ ⟨x, hxH, by
            change QuotientGroup.mk' W x = 1 at hxW
            rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hxW⟩
          invFun := fun ⟨x, hxH, hxW⟩ ↦ ⟨⟨x, hxH⟩, by
            change QuotientGroup.mk' W x = 1
            rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hxW⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr he, hZ2]
    have hrg : φ.range = H.map (QuotientGroup.mk' W) := by
      ext q; simp only [MonoidHom.mem_range, Subgroup.mem_map, φ, MonoidHom.comp_apply,
        Subgroup.coe_subtype, Subtype.exists, exists_prop]
    have hmul : Nat.card φ.ker * Nat.card φ.range = Nat.card H := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv,
        ← Subgroup.index_eq_card]
      exact φ.ker.card_mul_index
    rw [hker, hrg, hH8] at hmul
    rw [hK_eq, natCard_comap_mk', hW4]; omega
  have hHsq : ∀ x ∈ H, x ^ 2 ∈ Z := fun x hx ↦ by
    refine ⟨H.pow_mem hx 2, ?_⟩
    change x ^ 2 ∈ (W : Set G); rw [hW, mem_omegaTwoSet_iff, pow_one]
    have h4 : (e ⟨x, hx⟩) ^ 4 = 1 := by
      cases hg : e ⟨x, hx⟩ with
      | a j =>
        change QuaternionGroup.a (4 • j) = QuaternionGroup.a 0
        congr 1; simp [nsmul_eq_mul, show (4 : ZMod (2 * 2)) = 0 by decide]
      | xa j =>
        have h2 : (QuaternionGroup.xa j : QuaternionGroup 2) ^ 2 = QuaternionGroup.a 2 := by
          rw [sq]; change QuaternionGroup.a (2 + j - j) = _; simp
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2, sq]
        change QuaternionGroup.a ((2 : ZMod (2 * 2)) + 2) = QuaternionGroup.a 0
        decide
    have hx4 : (⟨x, hx⟩ : H) ^ 4 = 1 := e.injective (by rw [map_pow, h4, map_one])
    simpa [← pow_mul] using congrArg Subtype.val hx4
  have hZ_norm : ∀ x ∈ H, ∀ z ∈ Z, x⁻¹ * z * x ∈ Z := fun x hx z hz ↦
    ⟨H.mul_mem (H.mul_mem (H.inv_mem hx) hz.1) hx,
      by simpa [inv_inv] using hW_norm.conj_mem z hz.2 x⁻¹⟩
  have hKsq : ∀ k ∈ K, k ^ 2 ∈ Z := fun k hk ↦ by
    rw [← SetLike.mem_coe, Subgroup.mul_normal] at hk
    obtain ⟨x, hx, u, hu, rfl⟩ := hk
    have hu2 : u ^ 2 = 1 := by
      have : u ∈ omegaTwoSet G 1 := hW ▸ hu; simpa using this
    have hvW : x⁻¹ * u * x ∈ W := by simpa [inv_inv] using hW_norm.conj_mem u hu x⁻¹
    have hvuZ : x⁻¹ * u * x * u ∈ Z := by
      by_cases huZ : u ∈ Z
      · exact Z.mul_mem (hZ_norm x hx u huZ) huZ
      · have hv_notZ : x⁻¹ * u * x ∉ Z := fun hvZ ↦ huZ (by
          have := hZ_norm x⁻¹ (H.inv_mem hx) _ hvZ; simpa [mul_assoc] using this)
        let ZW : Subgroup W := Z.subgroupOf W
        have hZW2 : Nat.card ZW = 2 := by
          have he : ZW ≃ Z :=
            { toFun := fun ⟨⟨y, _⟩, hyZ⟩ ↦ ⟨y, hyZ⟩
              invFun := fun ⟨y, hyZ⟩ ↦ ⟨⟨y, hyZ.2⟩, hyZ⟩
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
          rw [Nat.card_congr he, hZ2]
        have hQ2 : ZW.index = 2 := by
          have h := ZW.card_mul_index; rw [hZW2, hW4] at h; omega
        have hZW_norm : ZW.Normal := Subgroup.normal_of_index_eq_two hQ2
        have hcardQ : Nat.card (W ⧸ ZW) = 2 := by rw [← Subgroup.index_eq_card]; exact hQ2
        have hne1 : QuotientGroup.mk' ZW ⟨u, hu⟩ ≠ 1 := fun h ↦ huZ (by
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h; exact h)
        have hne2 : QuotientGroup.mk' ZW ⟨x⁻¹ * u * x, hvW⟩ ≠ 1 := fun h ↦ hv_notZ (by
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h; exact h)
        have heqQ : QuotientGroup.mk' ZW ⟨x⁻¹ * u * x, hvW⟩ = QuotientGroup.mk' ZW ⟨u, hu⟩ := by
          have hsub : ({1, QuotientGroup.mk' ZW ⟨u, hu⟩} : Set (W ⧸ ZW)) = Set.univ :=
            Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
              (by rw [Set.ncard_univ, hcardQ, Set.ncard_pair hne1.symm])
          have hmem : QuotientGroup.mk' ZW ⟨x⁻¹ * u * x, hvW⟩ ∈
              ({1, QuotientGroup.mk' ZW ⟨u, hu⟩} : Set (W ⧸ ZW)) := hsub.symm ▸ Set.mem_univ _
          rcases hmem with h1 | h2
          · exact absurd h1 hne2
          · exact h2
        have hdiv : (⟨x⁻¹ * u * x, hvW⟩ : W) * (⟨u, hu⟩ : W)⁻¹ ∈ ZW := by
          rw [← QuotientGroup.eq_one_iff]; change QuotientGroup.mk' ZW _ = 1
          rw [map_mul, map_inv, heqQ, mul_inv_cancel]
        have huinv : u⁻¹ = u := inv_eq_of_mul_eq_one_left (by simpa [sq] using hu2)
        have hdiv' : x⁻¹ * u * x * u⁻¹ ∈ Z := hdiv
        rwa [huinv] at hdiv'
    have hcalc : (x * u) ^ 2 = x ^ 2 * (x⁻¹ * u * x * u) := by rw [sq, sq]; group
    rw [hcalc]; exact Z.mul_mem (hHsq x hx) hvuZ
  let A : Subgroup K := Subgroup.agemo 2 1 (⊤ : Subgroup K)
  have hAle : A ≤ Z.subgroupOf K := Subgroup.agemo_le_iff.mpr fun k _ ↦ by
    change k.1 ^ (2 ^ 1) ∈ Z; rw [pow_one]; exact hKsq k.1 k.2
  have hA_le2 : Nat.card A ≤ 2 := by
    have hle1 : Nat.card A ≤ Nat.card (Z.subgroupOf K) :=
      Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hAle)
    have hle2 : Nat.card (Z.subgroupOf K) ≤ Nat.card Z := by
      have : Fintype (Z.subgroupOf K) := Fintype.ofFinite _
      have : Fintype Z := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective (fun y : Z.subgroupOf K ↦ (⟨y.1.1, y.2⟩ : Z))
        (fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
    omega
  have hQ_le4 : Nat.card (K ⧸ A) ≤ 4 := by
    have hpow : ∀ q : K ⧸ A, q ^ 2 = 1 := fun q ↦ by
      obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective A q
      simpa using Subgroup.mk_quotient_top_agemo_pow (p := 2) (k := 1) k
    simpa using Group.IsMetacyclic.natCard_le_sq_of_pow_prime_eq_one Nat.prime_two hpow
  have hmul : Nat.card A * Nat.card (K ⧸ A) = Nat.card K := by
    rw [← Subgroup.index_eq_card]; exact A.card_mul_index
  rw [hK16] at hmul; nlinarith

private theorem quaternionEight_embeds_quaternionTwoPow {k : ℕ} (hk : 1 ≤ k) :
    ∃ H : Subgroup (QuaternionGroup (2 ^ k)), Nonempty (H ≃* QuaternionGroup 2) := by
  have : NeZero (2 * 2 ^ k) := ⟨by positivity⟩
  let c : QuaternionGroup (2 ^ k) := QuaternionGroup.a ((2 ^ (k - 1) : ℕ) : ZMod (2 * 2 ^ k))
  let x : QuaternionGroup (2 ^ k) := QuaternionGroup.xa 0
  have hsplit : 2 * 2 ^ k = 4 * 2 ^ (k - 1) := by
    have hk1 : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
    rw [hk1]; ring
  have hordc : orderOf c = 2 * 2 := by
    have ha_pow : ∀ n : ℕ, (QuaternionGroup.a (1 : ZMod (2 * 2 ^ k))) ^ n =
        QuaternionGroup.a (n : ZMod (2 * 2 ^ k)) := fun n ↦ by
      induction n with
      | zero => rw [pow_zero, Nat.cast_zero]; rfl
      | succ n ih =>
        rw [pow_succ, ih, QuaternionGroup.a_mul_a, Nat.cast_add, Nat.cast_one]
    rw [show c = (QuaternionGroup.a (1 : ZMod (2 * 2 ^ k))) ^ (2 ^ (k - 1)) from
      (ha_pow (2 ^ (k - 1))).symm, orderOf_pow,
      show orderOf (QuaternionGroup.a (1 : ZMod (2 * 2 ^ k))) = 2 * 2 ^ k by
        rw [QuaternionGroup.orderOf_a_one], hsplit, Nat.gcd_eq_right (dvd_mul_left _ _),
      Nat.mul_div_cancel _ (pow_pos (by norm_num) _)]
  have hx2 : x ^ 2 = c ^ 2 := by
    rw [sq, sq]; dsimp only [x, c]
    rw [QuaternionGroup.xa_mul_xa, QuaternionGroup.a_mul_a]
    congr 1; simp only [add_zero, sub_zero]
    rw [← Nat.cast_add, ← two_mul]; congr 1; rw [← pow_succ', Nat.sub_add_cancel hk]
  have hconj : x * c * x⁻¹ = c⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]; dsimp only [x, c]
    rw [QuaternionGroup.xa_mul_a, zero_add]
    change QuaternionGroup.xa (((2 ^ (k - 1) : ℕ) : ZMod (2 * 2 ^ k)) -
      ((2 ^ (k - 1) : ℕ) : ZMod (2 * 2 ^ k))) = QuaternionGroup.xa 0
    rw [sub_self]
  have hx_not : x ∉ Subgroup.zpowers c := fun h ↦ by
    have hle : Subgroup.zpowers c ≤ TauCeti.quaternionRotations (2 ^ k) :=
      Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations _)
    exact absurd (hle h) (by simp [x, TauCeti.mem_quaternionRotations_iff])
  have hc4 : c ^ (2 * 2) = 1 := hordc ▸ pow_orderOf_eq_one c
  let φ : QuaternionGroup 2 →* QuaternionGroup (2 ^ k) :=
    QuaternionGroup.liftHom hc4 hx2 hconj
  have hinj : Function.Injective φ :=
    QuaternionGroup.liftHom_injective hordc hx2 hconj hx_not
  exact ⟨φ.range, ⟨(MulEquiv.ofBijective φ.rangeRestrict
    ⟨fun a b h ↦ hinj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩).symm⟩⟩

private theorem omegaTwoOne_le_of_not_isCyclic {G : Type*} [Group G] [Finite G]
    [Group.IsMetacyclic G] (hG : IsPGroup 2 G)
    (W : Subgroup G) (hW : (W : Set G) = omegaTwoSet G 1) (hW4 : Nat.card W = 4)
    (H : Subgroup G) : ¬ IsCyclic H ↔ W ≤ H := by
  refine ⟨fun hnc ↦ ?_, fun hle hcyc ↦ ?_⟩
  · rcases berkovichStepDichotomy (hG.to_subgroup H) with ⟨W', hW'_coe, hW'4⟩ | ⟨_, hcls⟩
    · have hsub : (W'.map H.subtype : Set G) ⊆ (W : Set G) := by
        rintro g ⟨⟨x, hxH⟩, hxW', rfl⟩
        rw [hW, mem_omegaTwoSet_iff]
        have hx2 : (⟨x, hxH⟩ : H) ∈ omegaTwoSet H 1 := hW'_coe ▸ hxW'
        rw [mem_omegaTwoSet_iff] at hx2
        simpa using congrArg Subtype.val hx2
      have hcard_map : Nat.card (W'.map H.subtype) = 4 := by
        rw [← ncard_coe_subgroup, Subgroup.coe_map,
          Set.ncard_image_of_injective _ H.subtype_injective, ncard_coe_subgroup, hW'4]
      have heq : W'.map H.subtype = W := SetLike.coe_injective
        (Set.eq_of_subset_of_ncard_le hsub (by rw [ncard_coe_subgroup, ncard_coe_subgroup, hW4,
          hcard_map]))
      rw [← heq]; rintro g ⟨⟨x, hxH⟩, _, rfl⟩; exact hxH
    · exfalso
      have homega_le4 : (omegaTwoSet H 1).ncard ≤ 4 := by
        have hsub : Subtype.val '' omegaTwoSet H 1 ⊆ (W : Set G) := by
          rintro g ⟨⟨x, hxH⟩, hx2, rfl⟩
          rw [hW, mem_omegaTwoSet_iff]
          rw [mem_omegaTwoSet_iff] at hx2
          simpa using congrArg Subtype.val hx2
        have hle := Set.ncard_le_ncard hsub
        rwa [Set.ncard_image_of_injective _ Subtype.val_injective, ncard_coe_subgroup, hW4] at hle
      rcases hcls with h1 | ⟨c, _, ⟨e⟩⟩ | ⟨c, hc3, ⟨e⟩⟩ | ⟨c, hc3, ⟨e⟩⟩ | ⟨c, hc4, ⟨e⟩⟩
      · obtain ⟨e⟩ := h1; exact hnc (e.isCyclic.mpr inferInstance)
      · exact hnc (e.isCyclic.mpr inferInstance)
      · rw [omegaTwoSet_ncard_congr e, omegaTwoSet_one_ncard_eq_natCard_sq] at homega_le4
        have hsplit : 2 ^ (c - 1) = 2 * 2 ^ (c - 2) := by
          rw [show c - 1 = (c - 2) + 1 by omega, pow_succ']
        have h := DihedralGroup.natCard_sq_eq_one_even (m := 2 ^ (c - 2)) (by positivity)
        rw [← hsplit] at h; rw [h] at homega_le4
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ c - 1 by omega)
        norm_num at this; omega
      · obtain ⟨Q, ⟨eQ⟩⟩ := quaternionEight_embeds_quaternionTwoPow (k := c - 2) (by omega)
        let QH : Subgroup H := Q.comap e.toMonoidHom
        let QG : Subgroup G := QH.map H.subtype
        let e1 : QH ≃* QG := Subgroup.equivMapOfInjective QH H.subtype H.subtype_injective
        let e2 : QH ≃* Q := (MulEquiv.subgroupMap e QH).trans
          (MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self_of_surjective e.surjective Q))
        exact no_quaternionEight_of_omegaTwoOne_four W hW hW4 QG ((e1.symm.trans e2).trans eQ)
      · rw [omegaTwoSet_ncard_congr e, omegaTwoSet_one_ncard_eq_natCard_sq,
          SemidihedralGroup.natCard_sq_eq_one] at homega_le4
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ c - 4 + 2 by omega)
        norm_num at this; omega
  · obtain ⟨k, hk⟩ := (hG.to_subgroup H).exists_card_eq
    have h4le : 4 ≤ (omegaTwoSet H 1).ncard := by
      have hsub : (W : Set G) ⊆ Subtype.val '' omegaTwoSet H 1 := fun g hg ↦ by
        refine ⟨⟨g, hle hg⟩, ?_, rfl⟩
        rw [mem_omegaTwoSet_iff]
        have hg1 : g ∈ omegaTwoSet G 1 := hW ▸ hg
        rw [mem_omegaTwoSet_iff] at hg1
        exact Subtype.ext hg1
      have hle' := Set.ncard_le_ncard hsub
      rwa [ncard_coe_subgroup, hW4, Set.ncard_image_of_injective _ Subtype.val_injective] at hle'
    rw [omegaTwoSet_ncard_of_isCyclic_two_pow hk] at h4le
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (min_le_left 1 k)
    norm_num at this; omega

private theorem cyclic_subgroupOrderCount_mul_two_pow {G : Type*} [Group G] [Finite G]
    {t : ℕ} (ht : 1 ≤ t) :
    2 ^ (t - 1) * {H : Subgroup G | Nat.card H = 2 ^ t ∧ IsCyclic H}.ncard =
      (omegaTwoSet G t).ncard - (omegaTwoSet G (t - 1)).ncard := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let s : Finset G := Finset.univ.filter fun x ↦ x ∈ omegaTwoSet G t \ omegaTwoSet G (t - 1)
  let T : Finset (Subgroup G) := Finset.univ.filter fun H ↦ Nat.card H = 2 ^ t ∧ IsCyclic H
  have hord : ∀ x : G, x ∈ s ↔ orderOf x = 2 ^ t := fun x ↦ by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff, mem_omegaTwoSet_iff]
    refine ⟨fun ⟨ht1, ht2⟩ ↦ ?_, fun h ↦ ⟨h ▸ pow_orderOf_eq_one x, fun h' ↦ ?_⟩⟩
    · obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one ht1)
      by_cases hkt : k = t
      · exact hkt ▸ hk
      · exact absurd (orderOf_dvd_iff_pow_eq_one.mp (hk ▸ Nat.pow_dvd_pow 2 (by omega))) ht2
    · have := Nat.le_of_dvd (pow_pos (by norm_num) _) (h ▸ orderOf_dvd_of_pow_eq_one h')
      have := Nat.pow_lt_pow_right (a := 2) (by norm_num) (show t - 1 < t by omega); omega
  have hmaps : Set.MapsTo (fun x : G ↦ Subgroup.zpowers x) (s : Set G) (T : Set (Subgroup G)) := by
    intro x hx; simp only [Finset.mem_coe] at hx ⊢
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rw [Nat.card_zpowers, (hord x).mp hx], inferInstance⟩
  have hfib : ∀ H ∈ T, ({x ∈ s | Subgroup.zpowers x = H}).card = 2 ^ (t - 1) := fun H hH ↦ by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hH
    obtain ⟨hH_card, hH_cyc⟩ := hH
    have hset : (({x ∈ s | Subgroup.zpowers x = H} : Finset G) : Set G) =
        Subtype.val '' ((Set.univ : Set H) \ omegaTwoSet H (t - 1)) := by
      ext x; simp only [Finset.coe_filter, Set.mem_ofPred_eq, hord, Set.mem_image,
        Set.mem_sdiff, Set.mem_univ, true_and, mem_omegaTwoSet_iff]
      refine ⟨fun ⟨hx_ord, hxH⟩ ↦ ⟨⟨x, hxH ▸ Subgroup.mem_zpowers x⟩, fun hpow ↦ ?_, rfl⟩,
        fun ⟨⟨y, hyH⟩, hpow, hyx⟩ ↦ hyx ▸ ?_⟩
      · have hx1 : x ^ (2 ^ (t - 1)) = 1 := congrArg Subtype.val hpow
        have := Nat.le_of_dvd (pow_pos (by norm_num) _) (hx_ord ▸ orderOf_dvd_of_pow_eq_one hx1)
        have := Nat.pow_lt_pow_right (a := 2) (by norm_num) (show t - 1 < t by omega); omega
      · have hy_dvd : orderOf y ∣ 2 ^ t := by
          rw [← hH_card]
          exact (orderOf_injective H.subtype H.subtype_injective ⟨y, hyH⟩) ▸
            orderOf_dvd_natCard (⟨y, hyH⟩ : H)
        obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hy_dvd
        have hkt : k = t := by
          by_contra hne
          exact hpow (Subtype.ext (orderOf_dvd_iff_pow_eq_one.mp
            (hk ▸ Nat.pow_dvd_pow 2 (by omega))))
        have hy_ord : orderOf y = 2 ^ t := hkt ▸ hk
        exact ⟨hy_ord, SetLike.coe_injective (Set.eq_of_subset_of_ncard_le
          (Subgroup.zpowers_le.mpr hyH)
          (by rw [ncard_coe_subgroup, ncard_coe_subgroup, Nat.card_zpowers, hy_ord, hH_card]))⟩
    rw [← Set.ncard_coe_finset, hset, Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, hH_card,
      omegaTwoSet_ncard_of_isCyclic_two_pow hH_card, min_eq_left (by omega)]
    have h2t : 2 ^ t = 2 ^ (t - 1) + 2 ^ (t - 1) := by
      rw [← two_mul, ← pow_succ', Nat.sub_add_cancel ht]
    rw [h2t]; exact Nat.add_sub_cancel _ _
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  have hs_ncard : s.card = (omegaTwoSet G t).ncard - (omegaTwoSet G (t - 1)).ncard := by
    rw [← Set.ncard_coe_finset, show (s : Set G) = omegaTwoSet G t \ omegaTwoSet G (t - 1) by
      ext x; simp [s], Set.ncard_sdiff (omegaTwoSet_mono (by omega))]
  have hT_ncard : T.card = {H : Subgroup G | Nat.card H = 2 ^ t ∧ IsCyclic H}.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext H; simp [T]
  rw [← hT_ncard, ← hs_ncard, hsum]

private theorem metacyclic_two_subgroupOrderCount_cyclic_quotient :
    ∀ w : ℕ, ∀ (G : Type*) [Group G] [Finite G] [Group.IsMetacyclic G] (hG : IsPGroup 2 G),
      berkovichW G = w → ∀ c : ℕ, IsCyclic (G ⧸ berkovichRSubgroup hG) →
      Nat.card (G ⧸ berkovichRSubgroup hG) = 2 ^ c →
      Nat.card G = 2 ^ (2 * w + c) ∧
      (∀ i, (omegaTwoSet G i).ncard = 2 ^ min (2 * i) (min (i + w) (2 * w + c))) ∧
      ∀ t ≤ 2 * w + c, subgroupOrderCount G (2 ^ t) =
        if t ≤ w then 2 ^ (t + 1) - 1
        else if t < w + c then 2 ^ (w + 1) - 1
        else 2 ^ (2 * w + c - t + 1) - 1 := by
  intro w
  induction w with
  | zero =>
    intro G _ _ _ hG hw c hQ_cyc hQ_card
    have hRbot : berkovichRSubgroup hG = ⊥ := Subgroup.card_eq_one.mp (by
      rw [natCard_berkovichRSubgroup, hw]; norm_num)
    let e : G ≃* G ⧸ berkovichRSubgroup hG :=
      QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hRbot.symm)
    have hG_cyc : IsCyclic G := e.isCyclic.mpr hQ_cyc
    have hG_card : Nat.card G = 2 ^ c := by rw [Nat.card_congr e.toEquiv, hQ_card]
    refine ⟨by simpa using hG_card, fun i ↦ ?_, fun t ht ↦ ?_⟩
    · rw [omegaTwoSet_ncard_of_isCyclic_two_pow hG_card]; congr 1; omega
    · obtain ⟨ez⟩ := nonempty_mulEquiv_zmod_of_isCyclic hG_card
      rw [subgroupOrderCount_congr ez, subgroupOrderCount_zmod_two_pow c t (by omega)]
      split_ifs
      · rw [show t = 0 by omega]; norm_num
      · norm_num
      · rw [show 2 * 0 + c - t + 1 = 1 by omega]; norm_num
  | succ w ih =>
    intro G _ _ _ hG hw c hQ_cyc hQ_card
    rcases berkovichStepDichotomy hG with ⟨W, hW_coe, hW4⟩ | ⟨hw0, _⟩
    · have hW_norm : W.Normal := normal_of_coe_eq_omegaTwoSet W hW_coe
      obtain ⟨hw_eq, hR_eq⟩ := berkovichW_eq_quotient_add_one W hW_coe hW4
      have hwQ : berkovichW (G ⧸ W) = w := by omega
      have hR_comap : berkovichRSubgroup hG =
          (berkovichRSubgroup (hG.to_quotient W)).comap (QuotientGroup.mk' W) :=
        SetLike.coe_injective (by rw [coe_berkovichRSubgroup, Subgroup.coe_comap,
          coe_berkovichRSubgroup, hR_eq])
      have hW_le_R : W ≤ berkovichRSubgroup hG := fun x hx ↦ by
        rw [hR_comap]; change QuotientGroup.mk' W x ∈ berkovichRSubgroup (hG.to_quotient W)
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]; exact Subgroup.one_mem _
      let eQR : G ⧸ berkovichRSubgroup hG ≃* (G ⧸ W) ⧸ berkovichRSubgroup (hG.to_quotient W) :=
        (QuotientGroup.quotientQuotientEquivQuotient W _ hW_le_R).symm.trans
          (QuotientGroup.quotientMulEquivOfEq (by
            rw [hR_comap, Subgroup.map_comap_eq_self_of_surjective
              (QuotientGroup.mk'_surjective W)]))
      obtain ⟨hQ_Gcard, hQ_om, hQ_cnt⟩ := ih (G ⧸ W) (hG.to_quotient W) hwQ c
        (eQR.isCyclic.mp hQ_cyc) (by rw [← Nat.card_congr eQR.toEquiv, hQ_card])
      have hG_card : Nat.card G = 2 ^ (2 * (w + 1) + c) := by
        have hmul : Nat.card W * Nat.card (G ⧸ W) = Nat.card G := by
          rw [← Subgroup.index_eq_card]; exact W.card_mul_index
        rw [hW4, hQ_Gcard] at hmul
        rw [← hmul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
      have hG_om : ∀ i, (omegaTwoSet G i).ncard =
          2 ^ min (2 * i) (min (i + (w + 1)) (2 * (w + 1) + c)) := fun i ↦ by
        cases i with
        | zero =>
          have h0 : omegaTwoSet G 0 = {1} := by ext x; simp
          simp [h0]
        | succ j =>
          rw [omegaTwoSet_succ_eq_preimage W hW_coe j, ncard_preimage_quotient, hW4, hQ_om j,
            show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
      refine ⟨hG_card, hG_om, fun t ht ↦ ?_⟩
      rcases t with _ | _ | t'
      · simp [subgroupOrderCount_one]
      · rw [pow_one, subgroupOrderCount_two_eq_omegaTwoSet_ncard_sub_one, ← hW_coe,
          ncard_coe_subgroup, hW4]
        simp [show 1 ≤ w + 1 by omega]
      · set t : ℕ := t' + 2
        have hsplit : {H : Subgroup G | Nat.card H = 2 ^ t} =
            {H : Subgroup G | Nat.card H = 2 ^ t ∧ IsCyclic H} ∪
            {H : Subgroup G | Nat.card H = 2 ^ t ∧ W ≤ H} := by
          ext H; simp only [Set.mem_ofPred_eq, Set.mem_union]
          refine ⟨fun hH ↦ ?_, fun hH ↦ hH.elim And.left And.left⟩
          by_cases hc : IsCyclic H
          · exact Or.inl ⟨hH, hc⟩
          · exact Or.inr ⟨hH, (omegaTwoOne_le_of_not_isCyclic hG W hW_coe hW4 H).mp hc⟩
        have hdisj : Disjoint {H : Subgroup G | Nat.card H = 2 ^ t ∧ IsCyclic H}
            {H : Subgroup G | Nat.card H = 2 ^ t ∧ W ≤ H} :=
          Set.disjoint_left.mpr fun H h1 h2 ↦
            (omegaTwoOne_le_of_not_isCyclic hG W hW_coe hW4 H).mpr h2.2 h1.2
        have hnoncyc : {H : Subgroup G | Nat.card H = 2 ^ t ∧ W ≤ H}.ncard =
            subgroupOrderCount (G ⧸ W) (2 ^ t') := by
          rw [← subgroupOrderCount_quotient_eq_ncard_le W (2 ^ t'), hW4,
            show 4 * 2 ^ t' = 2 ^ t by rw [show t = t' + 2 by rfl, pow_add]; ring]
        have hcyc_mul := cyclic_subgroupOrderCount_mul_two_pow (G := G) (t := t) (by omega)
        rw [hG_om t, hG_om (t - 1)] at hcyc_mul
        have htot : subgroupOrderCount G (2 ^ t) =
            {H : Subgroup G | Nat.card H = 2 ^ t ∧ IsCyclic H}.ncard +
            subgroupOrderCount (G ⧸ W) (2 ^ t') := by
          rw [subgroupOrderCount_def, hsplit, Set.ncard_union_eq hdisj, hnoncyc]
        have hQ_t' := hQ_cnt t' (by omega)
        set nc := {H : Subgroup G | Nat.card H = 2 ^ t ∧ IsCyclic H}.ncard
        have hpos : 0 < 2 ^ (t - 1) := pow_pos (by norm_num) _
        have hnc_val : nc =
            if t ≤ w + 1 then 2 ^ (t + 1) - 2 ^ (t - 1)
            else if t ≤ w + 1 + c ∧ 1 ≤ c then 2 ^ (w + 1)
            else 0 := by
          split_ifs with h1 h2
          · have e1 : min (2 * t) (min (t + (w + 1)) (2 * (w + 1) + c)) = 2 * t := by omega
            have e2 : min (2 * (t - 1)) (min (t - 1 + (w + 1)) (2 * (w + 1) + c)) =
                2 * (t - 1) := by omega
            rw [e1, e2] at hcyc_mul
            have hmul : 2 ^ (t - 1) * (2 ^ (t + 1) - 2 ^ (t - 1)) =
                2 ^ (2 * t) - 2 ^ (2 * (t - 1)) := by
              rw [Nat.mul_sub, ← pow_add, ← pow_add, show t - 1 + (t + 1) = 2 * t by omega,
                show t - 1 + (t - 1) = 2 * (t - 1) by omega]
            exact Nat.eq_of_mul_eq_mul_left hpos (hcyc_mul.trans hmul.symm)
          · have e1 : min (2 * t) (min (t + (w + 1)) (2 * (w + 1) + c)) = t + (w + 1) := by omega
            have e2 : min (2 * (t - 1)) (min (t - 1 + (w + 1)) (2 * (w + 1) + c)) =
                t - 1 + (w + 1) := by omega
            rw [e1, e2] at hcyc_mul
            have hmul : 2 ^ (t - 1) * 2 ^ (w + 1) = 2 ^ (t + (w + 1)) - 2 ^ (t - 1 + (w + 1)) := by
              rw [← pow_add, show t + (w + 1) = (t - 1 + (w + 1)) + 1 by omega, pow_succ', two_mul]
              exact (Nat.add_sub_cancel _ _).symm
            exact Nat.eq_of_mul_eq_mul_left hpos (hcyc_mul.trans hmul.symm)
          · have e1 : min (2 * t) (min (t + (w + 1)) (2 * (w + 1) + c)) =
                2 * (w + 1) + c := by omega
            have e2 : min (2 * (t - 1)) (min (t - 1 + (w + 1)) (2 * (w + 1) + c)) =
                2 * (w + 1) + c := by omega
            rw [e1, e2, Nat.sub_self] at hcyc_mul
            exact Nat.eq_of_mul_eq_mul_left hpos (by simpa using hcyc_mul)
        rw [htot, hnc_val, hQ_t']
        by_cases h1 : t ≤ w + 1
        · have ht'1 : t' ≤ w := by omega
          simp only [h1, ↓reduceIte, ht'1, show t' + 1 = t - 1 by omega]
          have hle1 : 1 ≤ 2 ^ (t - 1) := Nat.one_le_two_pow
          have hle2 : 2 ^ (t - 1) ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        · by_cases h2 : t < w + 1 + c
          · have hc1 : 1 ≤ c := by omega
            simp only [h1, ↓reduceIte, h2, h2.le, hc1, and_self]
            have hq : (if t' ≤ w then 2 ^ (t' + 1) - 1
                else if t' < w + c then 2 ^ (w + 1) - 1 else 2 ^ (2 * w + c - t' + 1) - 1) =
                2 ^ (w + 1) - 1 := by
              split_ifs with ha hb
              · rw [show t' = w by omega]
              · rfl
              · omega
            rw [hq, show 2 ^ (w + 1 + 1) = 2 ^ (w + 1) + 2 ^ (w + 1) by rw [pow_succ', two_mul]]
            have : 1 ≤ 2 ^ (w + 1) := Nat.one_le_two_pow; omega
          · by_cases h3 : t = w + 1 + c ∧ 1 ≤ c
            · rcases h3 with ⟨hteq, hc1⟩
              simp only [h1, ↓reduceIte, h2, hteq.le, hc1, and_self]
              have hq : (if t' ≤ w then 2 ^ (t' + 1) - 1
                  else if t' < w + c then 2 ^ (w + 1) - 1 else 2 ^ (2 * w + c - t' + 1) - 1) =
                  2 ^ (w + 1) - 1 := by
                split_ifs with ha hb
                · rw [show t' = w by omega]
                · rfl
                · omega
              rw [hq, show 2 * (w + 1) + c - t + 1 = (w + 1) + 1 by omega, pow_succ', two_mul]
              have : 1 ≤ 2 ^ (w + 1) := Nat.one_le_two_pow; omega
            · have hnot : ¬ (t ≤ w + 1 + c ∧ 1 ≤ c) := fun h ↦ h3 ⟨by omega, h.2⟩
              simp only [h1, ↓reduceIte, h2, hnot, zero_add]
              split_ifs with ha hb
              · congr 1; congr 1; omega
              · omega
              · congr 1; congr 1; omega
    · omega

/-- **Fact 2.10(3)**: If $G$ is a finite metacyclic $2$-group with $w = w(G) > 0$ and $R(G) = G$,
then $|G| = 2^{2w}$ and $a_{2^t}(G) = 2^{t+1} - 1$ for $t \le w$ and $2^{2w - t + 1} - 1$ for
$w < t \le 2w$. -/
theorem metacyclic_two_subgroupOrderCount_case3 {G : Type*} [Group G] [Finite G]
    [Group.IsMetacyclic G] (hG : IsPGroup 2 G) (_hw : 0 < berkovichW G)
    (hR : berkovichRSubgroup hG = ⊤) :
    Nat.card G = 2 ^ (2 * berkovichW G) ∧
    ∀ t ≤ 2 * berkovichW G, subgroupOrderCount G (2 ^ t) =
      if t ≤ berkovichW G then 2 ^ (t + 1) - 1 else 2 ^ (2 * berkovichW G - t + 1) - 1 := by
  have hQ1 : Nat.card (G ⧸ berkovichRSubgroup hG) = 2 ^ 0 := by
    rw [pow_zero, ← Subgroup.index_eq_card, hR, Subgroup.index_top]
  have hQ_sub : Subsingleton (G ⧸ berkovichRSubgroup hG) :=
    Finite.card_le_one_iff_subsingleton.mp (by rw [hQ1]; norm_num)
  have hQ_cyc : IsCyclic (G ⧸ berkovichRSubgroup hG) := inferInstance
  obtain ⟨hcard, _, hcnt⟩ :=
    metacyclic_two_subgroupOrderCount_cyclic_quotient (berkovichW G) G hG rfl 0 hQ_cyc hQ1
  refine ⟨by simpa using hcard, fun t ht ↦ ?_⟩
  have h := hcnt t (by omega)
  rw [h]; split_ifs <;> [rfl; omega; (simp only [add_zero])]

/-- **Fact 2.10(4)**: If $G$ is a finite metacyclic $2$-group with $w = w(G) > 0$, $R(G) \ne G$, and
$G / R(G) \simeq \mathbb{Z}_{2^c}$ ($c \ge 1$), then $|G| = 2^{2w + c}$ and $a_{2^t}(G)$ equals
$2^{t+1} - 1$ ($t \le w$), $2^{w+1} - 1$ ($w < t < w + c$), and $2^{2w + c - t + 1} - 1$
($w + c \le t \le 2w + c$). -/
theorem metacyclic_two_subgroupOrderCount_case4 {G : Type*} [Group G] [Finite G]
    [Group.IsMetacyclic G] (hG : IsPGroup 2 G) (_hw : 0 < berkovichW G)
    (_hR : berkovichRSubgroup hG ≠ ⊤) {c : ℕ} (_hc : 1 ≤ c)
    (hiso : Nonempty (G ⧸ berkovichRSubgroup hG ≃* Multiplicative (ZMod (2 ^ c)))) :
    Nat.card G = 2 ^ (2 * berkovichW G + c) ∧
    ∀ t ≤ 2 * berkovichW G + c, subgroupOrderCount G (2 ^ t) =
      if t ≤ berkovichW G then 2 ^ (t + 1) - 1
      else if t < berkovichW G + c then 2 ^ (berkovichW G + 1) - 1
      else 2 ^ (2 * berkovichW G + c - t + 1) - 1 := by
  obtain ⟨e⟩ := hiso
  have : NeZero (2 ^ c) := ⟨pow_ne_zero c (by norm_num)⟩
  have hQ_cyc : IsCyclic (G ⧸ berkovichRSubgroup hG) := e.isCyclic.mpr inferInstance
  have hQ_card : Nat.card (G ⧸ berkovichRSubgroup hG) = 2 ^ c := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  obtain ⟨hcard, _, hcnt⟩ :=
    metacyclic_two_subgroupOrderCount_cyclic_quotient (berkovichW G) G hG rfl c hQ_cyc hQ_card
  exact ⟨hcard, hcnt⟩

/-- **Fact 2.10(5)** (group order): If $G$ is a finite metacyclic $2$-group with $w = w(G) > 0$,
$R(G) \ne G$, and $G / R(G)$ is isomorphic to $D_{2^c}$ ($c \ge 3$), $Q_{2^c}$ ($c \ge 3$), or
$\mathrm{SD}_{2^c}$ ($c \ge 4$), then $|G| = 2^{2w + c}$. -/
theorem metacyclic_two_subgroupOrderCount_case5_card {G : Type*} [Group G] [Finite G]
    [Group.IsMetacyclic G] (hG : IsPGroup 2 G) (_hw : 0 < berkovichW G)
    (_hR : berkovichRSubgroup hG ≠ ⊤) {c : ℕ}
    (hiso : (3 ≤ c ∧ Nonempty (G ⧸ berkovichRSubgroup hG ≃* DihedralGroup (2 ^ (c - 1)))) ∨
      (3 ≤ c ∧ Nonempty (G ⧸ berkovichRSubgroup hG ≃* QuaternionGroup (2 ^ (c - 2)))) ∨
      (4 ≤ c ∧ Nonempty (G ⧸ berkovichRSubgroup hG ≃* SemidihedralGroup (c - 4)))) :
    Nat.card G = 2 ^ (2 * berkovichW G + c) := by
  have hQ_card : Nat.card (G ⧸ berkovichRSubgroup hG) = 2 ^ c := by
    rcases hiso with ⟨hc, ⟨e⟩⟩ | ⟨hc, ⟨e⟩⟩ | ⟨hc, ⟨e⟩⟩
    · rw [Nat.card_congr e.toEquiv, DihedralGroup.nat_card, ← pow_succ',
        Nat.sub_add_cancel (by omega)]
    · rw [Nat.card_congr e.toEquiv, QuaternionGroup.nat_card,
        show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (c - 2) = c by omega]
    · rw [Nat.card_congr e.toEquiv, SemidihedralGroup.nat_card, show c - 4 + 4 = c by omega]
  have hmul : Nat.card (berkovichRSubgroup hG) * Nat.card (G ⧸ berkovichRSubgroup hG) =
      Nat.card G := by
    rw [← Subgroup.index_eq_card]; exact (berkovichRSubgroup hG).card_mul_index
  rw [← hmul, natCard_berkovichRSubgroup, hQ_card, ← pow_add]

end Papers.arxiv_2512_24546
