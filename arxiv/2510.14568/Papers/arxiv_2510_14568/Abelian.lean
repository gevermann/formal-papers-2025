module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niccolo' Castronuovo, Alberto Dennunzio,
   Luciano Margara, "Decidability and Characterization of Expansivity for Group Cellular
   Automata", arXiv:2510.14568, https://arxiv.org/abs/2510.14568. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2510_14568.Fronts
public import Papers.arxiv_2510_14568.GroupSubshift

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characterization of Expansivity for Abelian Group Cellular Automata

Formalizes the Section 4 characterization of expansivity on finite abelian groups from
*Decidability and Characterization of Expansivity for Group Cellular Automata*
(`arXiv:2510.14568`, `main.tex` §4, lines 838–925):

## Main definitions

- `GCA.subInv`: for an injective GCA `F` on a finite commutative group `G`, the difference GCA
  `H = F - F⁻¹` (written multiplicatively as `fun c ↦ F c * (F.invOfInjective hinj c)⁻¹`).

## Main results

- `GCA.isExpansive_iff_subInv_isPositivelyExpansive_of_exponent_prime`: for any finite abelian
  group `G` of prime exponent `p`, an injective GCA `F` is expansive if and only if
  `H = F - F⁻¹` is positively expansive.
- `GCA.isExpansive_iff_subInv_isPositivelyExpansive_zmod_pi` (**Theorem 1**, `su_p`,
  `main.tex:842`): exact specialization to `G = (ℤ/pℤ)^n`.
- `GCA.isExpansive_iff_subInv_isPositivelyExpansive` (**Theorem 2**, `su_ab`, `main.tex:916`):
  for any finite abelian group `G`, an injective GCA `F` is expansive if and only if
  `H = F - F⁻¹` is positively expansive.
-/

public section

namespace Papers.arxiv_2510_14568

namespace GCA

/-! ### The difference GCA `H = F - F⁻¹` on finite abelian groups -/

/-- For an injective GCA `F` on a finite commutative group `G`, `F.subInv hinj` is the GCA
`H(c) = F(c) * (F⁻¹(c))⁻¹` (written additively in the paper as `H = F - F⁻¹`, `main.tex:843`). -/
noncomputable def subInv {G : Type*} [CommGroup G] [Finite G] (F : GCA G)
    (hinj : Function.Injective F) : GCA G where
  toMonoidHom :=
    { toFun := fun c ↦ F c * (F.invOfInjective hinj c)⁻¹
      map_one' := by simp
      map_mul' := fun c₁ c₂ ↦ by
        rw [map_mul, map_mul, mul_inv, mul_mul_mul_comm] }
  continuous_toFun := by
    let tG : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    let _ : TopologicalSpace (G × G) := @instTopologicalSpaceProd G G tG tG
    have : DiscreteTopology (G × G) := inferInstance
    refine continuous_pi fun i ↦ ?_
    have h1 : Continuous (fun c : ℤ → G ↦ F c i) :=
      (continuous_apply i).comp F.continuous_toFun
    have h2 : Continuous (fun c : ℤ → G ↦ F.invOfInjective hinj c i) :=
      (continuous_apply i).comp (F.invOfInjective hinj).continuous_toFun
    have hpair : Continuous (fun c : ℤ → G ↦ (F c i, F.invOfInjective hinj c i)) :=
      h1.prodMk h2
    exact (continuous_of_discreteTopology (f := fun p : G × G ↦ p.1 * p.2⁻¹)).comp hpair
  comm_shift c := by
    ext i
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Pi.mul_apply, Pi.inv_apply, shiftMap_apply]
    have h1 := congrFun (F.map_shift c) i
    have h2 := congrFun ((F.invOfInjective hinj).map_shift c) i
    simp only [shiftMap_apply] at h1 h2
    rw [h1, h2]

@[simp]
theorem subInv_apply {G : Type*} [CommGroup G] [Finite G] (F : GCA G)
    (hinj : Function.Injective F) (c : ℤ → G) :
    F.subInv hinj c = F c * (F.invOfInjective hinj c)⁻¹ := by rfl

theorem subInv_reflect {G : Type*} [CommGroup G] [Finite G] (F : GCA G)
    (hinj : Function.Injective F) :
    F.reflect.subInv (F.reflect_injective_iff.mpr hinj) = (F.subInv hinj).reflect := by
  ext c i
  change F.reflect.subInv (F.reflect_injective_iff.mpr hinj) c i = (F.subInv hinj).reflect c i
  rw [subInv_apply, Pi.mul_apply, Pi.inv_apply, GCA.reflect_apply, GCA.reflect_apply,
    subInv_apply, Pi.mul_apply, Pi.inv_apply]
  have hinv : F.reflect.invOfInjective (F.reflect_injective_iff.mpr hinj) c i =
      F.invOfInjective hinj (reflectConfig c) (-i) := by
    have h := congrFun (F.reflect_zpow hinj (-1) c) i
    simpa [zpow_neg_one, reflectConfig_apply] using h
  rw [hinv]

theorem subInv_invOfInjective_apply {G : Type*} [CommGroup G] [Finite G] (F : GCA G)
    (hinj : Function.Injective F) (c : ℤ → G) :
    (F.invOfInjective hinj).subInv (F.invOfInjective_injective hinj) c = (F.subInv hinj c)⁻¹ := by
  have hinv2 :
      (F.invOfInjective hinj).invOfInjective (F.invOfInjective_injective hinj) c = F c := by
    apply F.invOfInjective_injective hinj
    rw [apply_invOfInjective, invOfInjective_apply_self]
  rw [subInv_apply, subInv_apply, hinv2, mul_inv, inv_inv, mul_comm]

theorem subInv_invOfInjective_iterate {G : Type*} [CommGroup G] [Finite G] (F : GCA G)
    (hinj : Function.Injective F) (m : ℕ) (c : ℤ → G) :
    ((F.invOfInjective hinj).subInv (F.invOfInjective_injective hinj))^[m] c =
      if Even m then (F.subInv hinj)^[m] c else ((F.subInv hinj)^[m] c)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    by_cases hm : Even m
    · have hnot : ¬ Even (m + 1) := by
        rcases hm with ⟨k, rfl⟩
        intro ⟨l, hl⟩; omega
      simp only [hm, ↓reduceIte, hnot]
      exact subInv_invOfInjective_apply F hinj ((F.subInv hinj)^[m] c)
    · have hev : Even (m + 1) := by
        rcases Nat.even_or_odd m with h | ⟨k, rfl⟩
        · exact absurd h hm
        · exact ⟨k + 1, by omega⟩
      simp only [hm, ↓reduceIte, hev]
      rw [map_inv, subInv_invOfInjective_apply, inv_inv]

theorem subInv_preservesSubgroup {G : Type*} [CommGroup G] [Finite G] (F : GCA G)
    (hinj : Function.Injective F) (H : Subgroup G) (hinv : F.PreservesSubgroup H) :
    (F.subInv hinj).PreservesSubgroup H := by
  rw [preservesSubgroup_iff]
  intro c hc i
  rw [subInv_apply, Pi.mul_apply, Pi.inv_apply]
  refine H.mul_mem ((preservesSubgroup_iff.mp hinv) c hc i) (H.inv_mem ?_)
  let cH : ℤ → H := fun j ↦ ⟨c j, hc j⟩
  have h1 := F.restrict_zpow_coe hinj H hinv (-1) cH i
  rw [zpow_neg_one, zpow_neg_one] at h1
  change (((F.restrict H hinv).invOfInjective _ cH i : H) : G) =
    F.invOfInjective hinj c i at h1
  rw [← h1]
  exact Subtype.prop _

theorem subInv_restrict {G : Type*} [CommGroup G] [Finite G] (F : GCA G)
    (hinj : Function.Injective F) (H : Subgroup G) (hinv : F.PreservesSubgroup H) :
    (F.subInv hinj).restrict H (F.subInv_preservesSubgroup hinj H hinv) =
      (F.restrict H hinv).subInv ((F.injective_iff_restrict_and_quotient H hinv).mp hinj).1 := by
  ext c i
  have hres_inj := ((F.injective_iff_restrict_and_quotient H hinv).mp hinj).1
  change (((F.subInv hinj).restrict H (F.subInv_preservesSubgroup hinj H hinv) c i : H) : G) =
    (((F.restrict H hinv).subInv hres_inj c i : H) : G)
  rw [restrict_apply_coe, subInv_apply, subInv_apply, Pi.mul_apply, Pi.inv_apply,
    Pi.mul_apply, Pi.inv_apply, Subgroup.coe_mul, Subgroup.coe_inv, restrict_apply_coe]
  congr 2
  have h1 := F.restrict_zpow_coe hinj H hinv (-1) c i
  simpa [zpow_neg_one] using h1.symm

theorem subInv_quotient {G : Type*} [CommGroup G] [Finite G] (F : GCA G)
    (hinj : Function.Injective F) (H : Subgroup G) (hinv : F.PreservesSubgroup H) :
    have : Finite (G ⧸ H) := Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
    (F.subInv hinj).quotient H (F.subInv_preservesSubgroup hinj H hinv) =
      (F.quotient H hinv).subInv ((F.injective_iff_restrict_and_quotient H hinv).mp hinj).2 := by
  have : Finite (G ⧸ H) := Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
  have hq_inj := ((F.injective_iff_restrict_and_quotient H hinv).mp hinj).2
  ext q i
  change (F.subInv hinj).quotient H (F.subInv_preservesSubgroup hinj H hinv) q i =
    (F.quotient H hinv).subInv hq_inj q i
  let c : ℤ → G := fun j ↦ Quotient.out (q j)
  have hq : q = fun j ↦ QuotientGroup.mk (c j) := by
    ext j; exact (QuotientGroup.out_eq' (q j)).symm
  rw [hq, GCA.quotient_mk, subInv_apply, subInv_apply, Pi.mul_apply, Pi.inv_apply,
    Pi.mul_apply, Pi.inv_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv, GCA.quotient_mk]
  congr 2
  have h1 := F.quotient_zpow_mk hinj H hinv (-1) c i
  simpa [zpow_neg_one] using h1.symm

theorem subInv_mapEquiv {G₁ G₂ : Type*} [CommGroup G₁] [CommGroup G₂] [Finite G₁] [Finite G₂]
    (e : G₁ ≃* G₂) (F : GCA G₁) (hinj : Function.Injective F) :
    (F.mapEquiv e).subInv ((F.mapEquiv_injective_iff e).mpr hinj) =
      (F.subInv hinj).mapEquiv e := by
  have heinj := (F.mapEquiv_injective_iff e).mpr hinj
  have hinv : (F.mapEquiv e).invOfInjective heinj = (F.invOfInjective hinj).mapEquiv e := by
    ext c i
    have h : (F.mapEquiv e) ((F.mapEquiv e).invOfInjective heinj c) =
        (F.mapEquiv e) ((F.invOfInjective hinj).mapEquiv e c) := by
      rw [apply_invOfInjective]
      ext j
      rw [mapEquiv_apply]
      have harg : (fun k ↦ e.symm (((F.invOfInjective hinj).mapEquiv e c) k)) =
          F.invOfInjective hinj (fun k ↦ e.symm (c k)) := by
        ext k; simp [mapEquiv_apply]
      rw [harg, apply_invOfInjective, MulEquiv.apply_symm_apply]
    exact congrFun (heinj h) i
  ext c i
  change (F.mapEquiv e).subInv heinj c i = (F.subInv hinj).mapEquiv e c i
  rw [subInv_apply, Pi.mul_apply, Pi.inv_apply, hinv, mapEquiv_apply, mapEquiv_apply,
    mapEquiv_apply, subInv_apply, Pi.mul_apply, Pi.inv_apply, map_mul, map_inv]

/-! ### Binomial and Frobenius iterate identities for commuting endomorphisms -/

private def subHom {M : Type*} [CommGroup M] (A B : M →* M) : M →* M where
  toFun x := A x * (B x)⁻¹
  map_one' := by simp
  map_mul' x y := by rw [map_mul, map_mul, mul_inv, mul_mul_mul_comm]

private theorem comm_iterate_right {M : Type*} (A B : M → M) (hAB : ∀ x, A (B x) = B (A x)) :
    ∀ (n : ℕ) (x : M), A (B^[n] x) = B^[n] (A x) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply' B, hAB, ih, Function.iterate_succ_apply' B]

private theorem comm_iterate {M : Type*} (A B : M → M) (hAB : ∀ x, A (B x) = B (A x)) :
    ∀ (m n : ℕ) (x : M), A^[m] (B^[n] x) = B^[n] (A^[m] x) := by
  intro m n
  induction m with
  | zero => intro x; rfl
  | succ m ih =>
    intro x
    rw [Function.iterate_succ_apply' A, ih, comm_iterate_right A B hAB n,
      Function.iterate_succ_apply' A]

private theorem subHom_iterate {M : Type*} [CommGroup M] (A B : M →* M)
    (hAB : ∀ x, A (B x) = B (A x)) (m : ℕ) (x : M) :
    (subHom A B)^[m] x =
      ∏ j ∈ Finset.range (m + 1),
        (A^[m - j] (B^[j] x)) ^ (((Nat.choose m j : ℕ) : ℤ) * (-1 : ℤ) ^ j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    change A (∏ j ∈ Finset.range (m + 1), _) * (B (∏ j ∈ Finset.range (m + 1), _))⁻¹ = _
    rw [map_prod, map_prod, ← Finset.prod_inv_distrib]
    have hA : ∀ j ∈ Finset.range (m + 1),
        A ((A^[m - j] (B^[j] x)) ^ (((Nat.choose m j : ℕ) : ℤ) * (-1 : ℤ) ^ j)) =
          (A^[m + 1 - j] (B^[j] x)) ^ (((Nat.choose m j : ℕ) : ℤ) * (-1 : ℤ) ^ j) := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [map_zpow, ← Function.iterate_succ_apply' A, Nat.succ_eq_add_one]
      have hsub : m - j + 1 = m + 1 - j := by omega
      rw [hsub]
    have hB : ∀ j ∈ Finset.range (m + 1),
        (B ((A^[m - j] (B^[j] x)) ^ (((Nat.choose m j : ℕ) : ℤ) * (-1 : ℤ) ^ j)))⁻¹ =
          (A^[m - j] (B^[j + 1] x)) ^ (((Nat.choose m j : ℕ) : ℤ) * (-1 : ℤ) ^ (j + 1)) := by
      intro j _
      rw [map_zpow, ← zpow_neg, comm_iterate_right B A (fun y ↦ (hAB y).symm) (m - j),
        ← Function.iterate_succ_apply' B]
      congr 1
      rw [_root_.pow_succ]; ring
    rw [Finset.prod_congr rfl hA, Finset.prod_congr rfl hB]
    rw [Finset.prod_range_succ' (f := fun j ↦
      (A^[m + 1 - j] (B^[j] x)) ^ (((Nat.choose m j : ℕ) : ℤ) * (-1 : ℤ) ^ j))]
    rw [Finset.prod_range_succ (f := fun j ↦
      (A^[m - j] (B^[j + 1] x)) ^ (((Nat.choose m j : ℕ) : ℤ) * (-1 : ℤ) ^ (j + 1)))]
    have hmid :
        (∏ k ∈ Finset.range m,
          (A^[m + 1 - (k + 1)] (B^[k + 1] x)) ^
            (((Nat.choose m (k + 1) : ℕ) : ℤ) * (-1 : ℤ) ^ (k + 1))) *
        (∏ k ∈ Finset.range m,
          (A^[m - k] (B^[k + 1] x)) ^ (((Nat.choose m k : ℕ) : ℤ) * (-1 : ℤ) ^ (k + 1))) =
        ∏ k ∈ Finset.range m,
          (A^[m + 1 - (k + 1)] (B^[k + 1] x)) ^
            (((Nat.choose (m + 1) (k + 1) : ℕ) : ℤ) * (-1 : ℤ) ^ (k + 1)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hsub, ← _root_.zpow_add]
      congr 1
      rw [Nat.choose_succ_succ]
      push_cast
      ring
    have hrearr : ∀ a b c d : M, (a * b) * (c * d) = ((a * c) * d) * b := fun a b c d ↦ by
      ac_rfl
    rw [hrearr, hmid]
    rw [Finset.prod_range_succ' (f := fun j ↦
      (A^[m + 1 - j] (B^[j] x)) ^ (((Nat.choose (m + 1) j : ℕ) : ℤ) * (-1 : ℤ) ^ j))]
    rw [Finset.prod_range_succ (f := fun k ↦
      (A^[m + 1 - (k + 1)] (B^[k + 1] x)) ^
        (((Nat.choose (m + 1) (k + 1) : ℕ) : ℤ) * (-1 : ℤ) ^ (k + 1)))]
    simp [Nat.choose_self]

private theorem zpow_eq_one_of_dvd {M : Type*} [CommGroup M] {p : ℕ}
    (hexp : ∀ x : M, x ^ p = 1) (x : M) {n : ℤ} (hdvd : (p : ℤ) ∣ n) :
    x ^ n = 1 := by
  rcases hdvd with ⟨k, rfl⟩
  rw [zpow_mul, _root_.zpow_natCast, hexp x, one_zpow]

private theorem subHom_iterate_prime {M : Type*} [CommGroup M] {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : M, x ^ p = 1) (A B : M →* M) (hAB : ∀ x, A (B x) = B (A x)) (x : M) :
    (subHom A B)^[p] x = A^[p] x * (B^[p] x)⁻¹ := by
  have hmid :
      ∏ k ∈ Finset.range (p - 1),
        (A^[p - (k + 1)] (B^[k + 1] x)) ^
          (((Nat.choose p (k + 1) : ℕ) : ℤ) * (-1 : ℤ) ^ (k + 1)) = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hk_lt : k + 1 < p := by
      have := Finset.mem_range.mp hk
      omega
    have hdvd : p ∣ Nat.choose p (k + 1) := hp.dvd_choose_self (Nat.succ_ne_zero k) hk_lt
    exact zpow_eq_one_of_dvd hexp _ (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hdvd) _)
  have hrange : Finset.range p = Finset.range ((p - 1) + 1) := by
    congr 1; exact (Nat.sub_add_cancel hp.one_le).symm
  have hsplit :
      (∏ j ∈ Finset.range p,
        (A^[p - j] (B^[j] x)) ^ (((Nat.choose p j : ℕ) : ℤ) * (-1 : ℤ) ^ j)) =
      (∏ k ∈ Finset.range (p - 1),
        (A^[p - (k + 1)] (B^[k + 1] x)) ^
          (((Nat.choose p (k + 1) : ℕ) : ℤ) * (-1 : ℤ) ^ (k + 1))) *
      (A^[p - 0] (B^[0] x)) ^ (((Nat.choose p 0 : ℕ) : ℤ) * (-1 : ℤ) ^ 0) := by
    rw [hrange, Finset.prod_range_succ']
  rw [subHom_iterate A B hAB p x, Finset.prod_range_succ, hsplit, hmid, one_mul]
  simp only [Nat.sub_zero, Nat.sub_self, Function.iterate_zero, id_eq, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, one_mul, _root_.pow_zero, _root_.zpow_one]
  congr 1
  rcases hp.eq_two_or_odd with rfl | hodd
  · simp only [even_two, Even.neg_pow, one_pow, _root_.zpow_one]
    exact mul_eq_one_iff_eq_inv.mp (by simpa [sq] using hexp (B^[2] x))
  · have hodd' : Odd p := Nat.odd_iff.mpr hodd
    rw [hodd'.neg_one_pow, _root_.zpow_neg_one]

private theorem subHom_iterate_prime_pow {M : Type*} [CommGroup M] {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : M, x ^ p = 1) (A B : M →* M) (hAB : ∀ x, A (B x) = B (A x)) (α : ℕ) (x : M) :
    (subHom A B)^[p ^ α] x = A^[p ^ α] x * (B^[p ^ α] x)⁻¹ := by
  induction α generalizing x with
  | zero => simp [subHom]
  | succ α ih =>
    rw [_root_.pow_succ, Function.iterate_mul]
    let Ap : M →* M :=
      { toFun := A^[p ^ α]
        map_one' := by
          induction (p ^ α) with
          | zero => rfl
          | succ n ihn => rw [Function.iterate_succ_apply', ihn, map_one]
        map_mul' := fun u v ↦ by
          induction (p ^ α) with
          | zero => rfl
          | succ n ihn =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              Function.iterate_succ_apply', ihn, map_mul] }
    let Bp : M →* M :=
      { toFun := B^[p ^ α]
        map_one' := by
          induction (p ^ α) with
          | zero => rfl
          | succ n ihn => rw [Function.iterate_succ_apply', ihn, map_one]
        map_mul' := fun u v ↦ by
          induction (p ^ α) with
          | zero => rfl
          | succ n ihn =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              Function.iterate_succ_apply', ihn, map_mul] }
    have hfun : (subHom A B)^[p ^ α] = subHom Ap Bp := by
      ext y; exact ih y
    rw [hfun]
    have hcomm : ∀ y, Ap (Bp y) = Bp (Ap y) := fun y ↦
      comm_iterate A B hAB (p ^ α) (p ^ α) y
    have hstep := subHom_iterate_prime hp hexp Ap Bp hcomm x
    rw [hstep]
    have hA : Ap^[p] x = A^[p ^ α * p] x := by
      rw [Function.iterate_mul]; rfl
    have hB : Bp^[p] x = B^[p ^ α * p] x := by
      rw [Function.iterate_mul]; rfl
    rw [hA, hB]

/-- Binomial expansion of `(F - F⁻¹)^m(c)` for any injective GCA `F` on a finite abelian group
(`main.tex:857`, with the exact alternating signs `(-1)^j`). -/
theorem subInv_iterate_eq_prod {G : Type*} [CommGroup G] [Finite G] (F : GCA G)
    (hinj : Function.Injective F) (m : ℕ) (c : ℤ → G) :
    (F.subInv hinj)^[m] c =
      ∏ j ∈ Finset.range (m + 1),
        (F.zpow hinj ((m : ℤ) - 2 * (j : ℤ)) c) ^
          (((Nat.choose m j : ℕ) : ℤ) * (-1 : ℤ) ^ j) := by
  have hAB : ∀ x, F.toMonoidHom ((F.invOfInjective hinj).toMonoidHom x) =
      (F.invOfInjective hinj).toMonoidHom (F.toMonoidHom x) := fun x ↦ by
    change F (F.invOfInjective hinj x) = F.invOfInjective hinj (F x)
    rw [apply_invOfInjective, invOfInjective_apply_self]
  have hsub : (F.subInv hinj).toMonoidHom =
      subHom F.toMonoidHom (F.invOfInjective hinj).toMonoidHom := by
    ext x i; rfl
  have hiter : (F.subInv hinj)^[m] c =
      (subHom F.toMonoidHom (F.invOfInjective hinj).toMonoidHom)^[m] c := by
    rw [← hsub]; rfl
  rw [hiter, subHom_iterate _ _ hAB m c]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  congr 1
  have h1 : F.toMonoidHom^[m - j] ((F.invOfInjective hinj).toMonoidHom^[j] c) =
      F.zpow hinj ((m - j : ℕ) : ℤ) (F.zpow hinj (-(j : ℤ)) c) := by
    rw [F.zpow_natCast, GCA.pow_apply]
    congr 1
    cases j with
    | zero => simp
    | succ j' =>
      change (F.invOfInjective hinj)^[j' + 1] c = F.zpow hinj (Int.negSucc j') c
      rw [F.zpow_negSucc, GCA.pow_apply]
  rw [h1, ← F.zpow_add]
  have hexp : ((m - j : ℕ) : ℤ) + -(j : ℤ) = (m : ℤ) - 2 * (j : ℤ) := by omega
  rw [hexp]

/-- Frobenius identity in prime exponent `p`: `(F - F⁻¹)^{p^α}(c) = F^{p^α}(c) * (F^{-p^α}(c))⁻¹`
(`main.tex:897`). -/
theorem subInv_iterate_prime_pow {G : Type*} [CommGroup G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hexp : ∀ g : G, g ^ p = 1) (F : GCA G) (hinj : Function.Injective F) (α : ℕ) (c : ℤ → G) :
    (F.subInv hinj)^[p ^ α] c =
      F.zpow hinj ((p ^ α : ℕ) : ℤ) c * (F.zpow hinj (-((p ^ α : ℕ) : ℤ)) c)⁻¹ := by
  have hAB : ∀ x, F.toMonoidHom ((F.invOfInjective hinj).toMonoidHom x) =
      (F.invOfInjective hinj).toMonoidHom (F.toMonoidHom x) := fun x ↦ by
    change F (F.invOfInjective hinj x) = F.invOfInjective hinj (F x)
    rw [apply_invOfInjective, invOfInjective_apply_self]
  have hsub : (F.subInv hinj).toMonoidHom =
      subHom F.toMonoidHom (F.invOfInjective hinj).toMonoidHom := by
    ext x i; rfl
  have hexp_cfg : ∀ x : ℤ → G, x ^ p = 1 := fun x ↦ by
    ext i; exact hexp (x i)
  have hiter : (F.subInv hinj)^[p ^ α] c =
      (subHom F.toMonoidHom (F.invOfInjective hinj).toMonoidHom)^[p ^ α] c := by
    rw [← hsub]; rfl
  rw [hiter, subHom_iterate_prime_pow hp hexp_cfg _ _ hAB α c]
  have hA : F.toMonoidHom^[p ^ α] c = F.zpow hinj ((p ^ α : ℕ) : ℤ) c := by
    rw [F.zpow_natCast, GCA.pow_apply]; rfl
  have hB : (F.invOfInjective hinj).toMonoidHom^[p ^ α] c =
      F.zpow hinj (-((p ^ α : ℕ) : ℤ)) c := by
    have hpos : 0 < p ^ α := pow_pos hp.pos α
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
    rw [hk]
    change (F.invOfInjective hinj)^[k + 1] c = F.zpow hinj (Int.negSucc k) c
    rw [F.zpow_negSucc, GCA.pow_apply]
  rw [hA, hB]

/-! ### Reverse implication `(H positively expansive) → (F expansive)` for all abelian GCAs -/

/-- For any finite abelian group `G` and injective GCA `F`, if `H = F - F⁻¹` is positively
expansive then `F` is expansive (`main.tex:853-863`). -/
theorem isExpansive_of_subInv_isPositivelyExpansive {G : Type*} [CommGroup G] [Finite G]
    (F : GCA G) (hinj : Function.Injective F) (hpos : (F.subInv hinj).IsPositivelyExpansive) :
    F.IsExpansive := by
  rw [isPositivelyExpansive_iff_exists_window] at hpos
  rw [F.isExpansive_iff_exists_window_zpow hinj]
  obtain ⟨M, hM⟩ := hpos
  refine ⟨M, fun c hc ↦ hM c fun m j hj ↦ ?_⟩
  rw [F.subInv_iterate_eq_prod hinj m c, Finset.prod_apply]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  change (F.zpow hinj ((m : ℤ) - 2 * (k : ℤ)) c j) ^
    (((Nat.choose m k : ℕ) : ℤ) * (-1 : ℤ) ^ k) = 1
  rw [hc ((m : ℤ) - 2 * (k : ℤ)) j hj, one_zpow]

/-! ### Forward implication in prime exponent `p` (Theorem 1, `su_p`) -/

private theorem zpow_eq_of_agree_right {G : Type*} [Group G] [Finite G] (F : GCA G)
    (hinj : Function.Injective F) {R : ℕ}
    (hF : ∀ (c₁ c₂ : ℤ → G) (i : ℤ), (∀ j : ℤ, |j - i| ≤ R → c₁ j = c₂ j) → F c₁ i = F c₂ i)
    (hFinv : ∀ (c₁ c₂ : ℤ → G) (i : ℤ), (∀ j : ℤ, |j - i| ≤ R → c₁ j = c₂ j) →
      F.invOfInjective hinj c₁ i = F.invOfInjective hinj c₂ i) :
    ∀ (d : ℤ) {c₁ c₂ : ℤ → G} {M : ℤ},
      (∀ j : ℤ, M < j → c₁ j = c₂ j) →
      ∀ j : ℤ, M + |d| * (R : ℤ) < j → F.zpow hinj d c₁ j = F.zpow hinj d c₂ j := by
  have hstep : ∀ (T : GCA G),
      (∀ (c₁ c₂ : ℤ → G) (i : ℤ), (∀ j : ℤ, |j - i| ≤ R → c₁ j = c₂ j) → T c₁ i = T c₂ i) →
      ∀ (m : ℕ) (c₁ c₂ : ℤ → G) (M : ℤ),
        (∀ j : ℤ, M < j → c₁ j = c₂ j) →
        ∀ j : ℤ, M + (m : ℤ) * (R : ℤ) < j → T^[m] c₁ j = T^[m] c₂ j := by
    intro T hT m
    induction m with
    | zero =>
      intro c₁ c₂ M hagree j hj
      simpa using hagree j (by simpa using hj)
    | succ m ih =>
      intro c₁ c₂ M hagree j hj
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine hT _ _ j fun t ht ↦ ?_
      have hbd := abs_le.mp ht
      apply ih c₁ c₂ M hagree t
      push_cast at hj
      linarith
  intro d c₁ c₂ M hagree j hj
  cases d with
  | ofNat n =>
    change F.zpow hinj (n : ℤ) c₁ j = F.zpow hinj (n : ℤ) c₂ j
    rw [F.zpow_natCast, GCA.pow_apply, GCA.pow_apply]
    have habs : |Int.ofNat n| = (n : ℤ) := abs_of_nonneg (Int.natCast_nonneg n)
    exact hstep F hF n c₁ c₂ M hagree j (by rwa [habs] at hj)
  | negSucc n =>
    rw [F.zpow_negSucc, GCA.pow_apply, GCA.pow_apply]
    have habs : |Int.negSucc n| = ((n + 1 : ℕ) : ℤ) := by
      change |-(↑(n + 1) : ℤ)| = ↑(n + 1)
      rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
    exact hstep (F.invOfInjective hinj) hFinv (n + 1) c₁ c₂ M hagree j (by rwa [habs] at hj)

/-- Core contradiction in Theorem 1 (`su_p`, `main.tex:864-911`): if `c ∈ L(0)` has
`H^[m](c)` staying `≤ 0` for all `m : ℕ`, yet `leftPos (F^i c)` is unbounded for `i : ℕ`,
then applying Frobenius at a large prime power `p^α` produces a lower angular configuration
`F^(-n)(c)` violating Lemma 3 (`not_isLowerAngular_of_pos_gt`). -/
private theorem not_leftFront_subInv_bounded_of_unbounded_pos {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hexp : ∀ g : G, g ^ p = 1) (F : GCA G)
    (hinj : Function.Injective F) (hexpF : F.IsExpansive)
    {c : ℤ → G} (hc : c ∈ LeftFront G 0)
    (hbound : ∀ m : ℕ, ∀ j : ℤ, 0 < j → (F.subInv hinj)^[m] c j = 1)
    (hunb : ∀ B : ℤ, ∃ i : ℕ, (B : WithBot ℤ) < leftPos (F.zpow hinj (i : ℤ) c)) :
    False := by
  classical
  obtain ⟨kF, hkF, hL, _⟩ := F.exists_uniform_front_bound_forall hinj hexpF
  obtain ⟨ρ₁, L₁, hL₁⟩ := F.exists_localGCA
  obtain ⟨ρ₂, L₂, hL₂⟩ := (F.invOfInjective hinj).exists_localGCA
  let R : ℕ := max ρ₁ ρ₂
  have hF_rad : ∀ (c₁ c₂ : ℤ → G) (i : ℤ),
      (∀ j : ℤ, |j - i| ≤ R → c₁ j = c₂ j) → F c₁ i = F c₂ i := fun c₁ c₂ i h ↦ by
    rw [← hL₁]
    exact localGCA_eq_of_agree L₁ fun j hj ↦ h j (le_trans hj (by exact_mod_cast le_max_left _ _))
  have hFinv_rad : ∀ (c₁ c₂ : ℤ → G) (i : ℤ),
      (∀ j : ℤ, |j - i| ≤ R → c₁ j = c₂ j) →
        F.invOfInjective hinj c₁ i = F.invOfInjective hinj c₂ i := fun c₁ c₂ i h ↦ by
    rw [← hL₂]
    exact localGCA_eq_of_agree L₂ fun j hj ↦ h j (le_trans hj (by exact_mod_cast le_max_right _ _))
  have hfront : ∀ n : ℤ, ∃ k : ℤ, F.zpow hinj n c ∈ LeftFront G k :=
    fun n ↦ exists_mem_leftFront_zpow F hinj hc n
  choose posOf hposOf using hfront
  have hleftPos_eq : ∀ n : ℤ, leftPos (F.zpow hinj n c) = (posOf n : WithBot ℤ) :=
    fun n ↦ leftPos_eq_coe_of_mem (hposOf n)
  -- Step 1: Find an initial forward record high `q₀ > kF`, so `F^{q₀}(c)` is lower angular.
  let M₀ : ℤ := (Finset.range (kF + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos kF)⟩ (fun j : ℕ ↦ posOf (j : ℤ))
  have hex₀ : ∃ i : ℕ, M₀ < posOf (i : ℤ) := by
    obtain ⟨i, hi⟩ := hunb M₀
    rw [hleftPos_eq, WithBot.coe_lt_coe] at hi
    exact ⟨i, hi⟩
  let q₀ : ℕ := Nat.find hex₀
  have hq₀_gt : M₀ < posOf (q₀ : ℤ) := Nat.find_spec hex₀
  have hq₀_gt_kF : kF < q₀ := by
    by_contra hle
    have hmem : q₀ ∈ Finset.range (kF + 1) := Finset.mem_range.mpr (by omega)
    have hle_M : posOf (q₀ : ℤ) ≤ M₀ :=
      Finset.le_sup' (f := fun j : ℕ ↦ posOf (j : ℤ)) hmem
    omega
  have hq₀_low : IsLowerAngular F hinj kF (F.zpow hinj (q₀ : ℤ) c) (posOf (q₀ : ℤ)) := by
    rw [isLowerAngular_iff]
    refine ⟨hposOf (q₀ : ℤ), fun s hs j hj ↦ ?_⟩
    rw [← F.zpow_add]
    by_cases hs0 : s = 0
    · subst hs0
      simp only [Nat.cast_zero, neg_zero, zero_add]
      exact (mem_leftFront_iff.mp (hposOf (q₀ : ℤ))).2 j hj
    · have hlt : q₀ - s < q₀ := by omega
      have hmin : posOf ((q₀ - s : ℕ) : ℤ) ≤ M₀ := not_lt.mp (Nat.find_min hex₀ hlt)
      have harg : -(s : ℤ) + (q₀ : ℤ) = ((q₀ - s : ℕ) : ℤ) := by omega
      rw [harg]
      exact (mem_leftFront_iff.mp (hposOf ((q₀ - s : ℕ) : ℤ))).2 j
        (lt_trans (lt_of_le_of_lt hmin hq₀_gt) hj)
  -- Step 2: Build the strictly increasing sequence of lower-angular record times `q : ℕ → ℕ`
  -- with `1 ≤ q (t + 1) - q t ≤ kF` and `posOf (q t) < posOf (q (t + 1))`.
  let recState := { q : ℕ // IsLowerAngular F hinj kF (F.zpow hinj (q : ℤ) c) (posOf (q : ℤ)) }
  have hnext : ∀ st : recState,
      ∃ st' : recState,
        st.1 < st'.1 ∧ st'.1 ≤ st.1 + kF ∧ posOf (st.1 : ℤ) < posOf (st'.1 : ℤ) := by
    intro st
    obtain ⟨m, k', hm1, hmkF, hkk', hlow', _⟩ := lowerAngular_exists_next F hinj hL st.2
    rw [← F.zpow_add] at hlow'
    have harg : (m : ℤ) + (st.1 : ℤ) = ((st.1 + m : ℕ) : ℤ) := by omega
    rw [harg] at hlow'
    have hk'_eq : k' = posOf ((st.1 + m : ℕ) : ℤ) :=
      leftFront_unique (isLowerAngular_iff.mp hlow').1 (hposOf _)
    rw [hk'_eq] at hlow' hkk'
    exact ⟨⟨st.1 + m, hlow'⟩, by dsimp only; omega, by dsimp only; omega, hkk'⟩
  choose nextState hnext_gt hnext_le hnext_pos using hnext
  let seq : ℕ → recState := fun t ↦ Nat.rec ⟨q₀, hq₀_low⟩ (fun _ st ↦ nextState st) t
  have hseq_gt : ∀ t : ℕ, (seq t).1 < (seq (t + 1)).1 := fun t ↦ hnext_gt (seq t)
  have hseq_le : ∀ t : ℕ, (seq (t + 1)).1 ≤ (seq t).1 + kF := fun t ↦ hnext_le (seq t)
  have hseq_pos_lt : ∀ t : ℕ, posOf ((seq t).1 : ℤ) < posOf ((seq (t + 1)).1 : ℤ) :=
    fun t ↦ hnext_pos (seq t)
  have hseq_mono : StrictMono (fun t ↦ (seq t).1) := strictMono_nat_of_lt_succ hseq_gt
  have hpos_mono : StrictMono (fun t ↦ posOf ((seq t).1 : ℤ)) :=
    strictMono_nat_of_lt_succ hseq_pos_lt
  have hpos_ge : ∀ t : ℕ, posOf (q₀ : ℤ) + (t : ℤ) ≤ posOf ((seq t).1 : ℤ) := by
    intro t
    induction t with
    | zero => simp [seq]
    | succ t ih =>
      have hlt := hseq_pos_lt t
      push_cast
      omega
  -- Step 3: Pick `t₀` so that `posOf (seq t₀) > (2 * kF) * R + kF * ρ₂`, and pick `α` so that
  -- `p ^ α ≥ (seq t₀).1`.
  let threshold : ℤ := (2 * (kF : ℤ)) * (R : ℤ) + (kF : ℤ) * (ρ₂ : ℤ) + 1
  let t₀ : ℕ := (max 0 (threshold - posOf (q₀ : ℤ))).toNat
  have ht₀_pos : threshold ≤ posOf ((seq t₀).1 : ℤ) := by
    have h1 := hpos_ge t₀
    have h2 : threshold - posOf (q₀ : ℤ) ≤ (t₀ : ℤ) := by
      dsimp only [t₀]
      omega
    omega
  let α : ℕ := (seq t₀).1
  have hα_ge : (seq t₀).1 ≤ p ^ α := le_of_lt (Nat.lt_pow_self hp.one_lt)
  have hex_gt : ∃ s : ℕ, p ^ α < (seq s).1 := by
    refine ⟨p ^ α + 1, ?_⟩
    have hge : ∀ s : ℕ, s ≤ (seq s).1 := fun s ↦ hseq_mono.id_le s
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hge (p ^ α + 1))
  let s_top : ℕ := Nat.find hex_gt
  have hs_top_gt : p ^ α < (seq s_top).1 := Nat.find_spec hex_gt
  have hs_top_pos : 0 < s_top := by
    by_contra h0
    have hs0 : s_top = 0 := by omega
    rw [hs0] at hs_top_gt
    have h0le : (seq 0).1 ≤ (seq t₀).1 := hseq_mono.monotone (Nat.zero_le t₀)
    omega
  let t : ℕ := s_top - 1
  have ht_succ : t + 1 = s_top := Nat.sub_add_cancel hs_top_pos
  have hqt_le : (seq t).1 ≤ p ^ α := by
    have hmin := Nat.find_min hex_gt (show t < s_top by omega)
    exact not_lt.mp hmin
  have hqt_next_gt : p ^ α < (seq (t + 1)).1 := by rwa [ht_succ]
  have ht_ge_t₀ : t₀ ≤ t := by
    by_contra hlt
    have hle : t + 1 ≤ t₀ := by omega
    have := hseq_mono.monotone hle
    omega
  -- Step 4: Set `d = p ^ α - q_t` (`0 ≤ d < kF`) and `n = p ^ α + d = 2 * p ^ α - q_t`.
  let q_t : ℕ := (seq t).1
  let k_n : ℤ := posOf (q_t : ℤ)
  let d : ℕ := p ^ α - q_t
  have hd_lt : d < kF := by
    have hstep := hseq_le t
    dsimp only [d, q_t]
    omega
  let n : ℕ := p ^ α + d
  -- Step 5: Frobenius agreement on `(0, +∞)`: `F^(p^α) c` and `F^(-p^α) c` agree on `(0, +∞)`.
  have hfrob : ∀ j : ℤ, 0 < j →
      F.zpow hinj ((p ^ α : ℕ) : ℤ) c j = F.zpow hinj (-((p ^ α : ℕ) : ℤ)) c j := by
    intro j hj
    have h1 := hbound (p ^ α) j hj
    rw [F.subInv_iterate_prime_pow hp hexp hinj α c, Pi.mul_apply, Pi.inv_apply] at h1
    exact mul_inv_eq_one.mp h1
  -- Propagate agreement by `-(d + s)` for every `s ≤ kF`.
  have hagree : ∀ s : ℕ, s ≤ kF → ∀ j : ℤ, (2 * (kF : ℤ)) * (R : ℤ) < j →
      F.zpow hinj (-(s : ℤ)) (F.zpow hinj (-(n : ℤ)) c) j =
        F.zpow hinj (-(s : ℤ)) (F.zpow hinj (q_t : ℤ) c) j := by
    intro s hs j hj
    rw [← F.zpow_add, ← F.zpow_add]
    have h1 : -(s : ℤ) + -(n : ℤ) = -((d + s : ℕ) : ℤ) + -((p ^ α : ℕ) : ℤ) := by
      dsimp only [n]; push_cast; omega
    have h2 : -(s : ℤ) + (q_t : ℤ) = -((d + s : ℕ) : ℤ) + ((p ^ α : ℕ) : ℤ) := by
      dsimp only [d, q_t]; omega
    rw [h1, h2, F.zpow_add, F.zpow_add]
    symm
    refine zpow_eq_of_agree_right F hinj hF_rad hFinv_rad (-((d + s : ℕ) : ℤ)) hfrob j ?_
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _), zero_add]
    have hds : ((d + s : ℕ) : ℤ) ≤ 2 * (kF : ℤ) := by omega
    have hmul : ((d + s : ℕ) : ℤ) * (R : ℤ) ≤ (2 * (kF : ℤ)) * (R : ℤ) :=
      mul_le_mul_of_nonneg_right hds (Int.natCast_nonneg R)
    linarith
  have hkn_ge : threshold ≤ k_n := le_trans ht₀_pos (hpos_mono.monotone ht_ge_t₀)
  have hkn_gt_2kR : (2 * (kF : ℤ)) * (R : ℤ) < k_n := by
    have : 0 ≤ (kF : ℤ) * (ρ₂ : ℤ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    dsimp only [threshold] at hkn_ge
    linarith
  -- Step 6: Show `F^(-n) c ∈ L(k_n)` and `IsLowerAngular F hinj kF (F^(-n) c) k_n`.
  have hfront_n : F.zpow hinj (-(n : ℤ)) c ∈ LeftFront G k_n := by
    rw [mem_leftFront_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · have heq := hagree 0 (Nat.zero_le kF) k_n hkn_gt_2kR
      simp only [Nat.cast_zero, neg_zero, F.zpow_zero, GCA.id_apply] at heq
      rw [heq]
      exact (mem_leftFront_iff.mp (hposOf (q_t : ℤ))).1
    · have heq := hagree 0 (Nat.zero_le kF) j (lt_trans hkn_gt_2kR hj)
      simp only [Nat.cast_zero, neg_zero, F.zpow_zero, GCA.id_apply] at heq
      rw [heq]
      exact (mem_leftFront_iff.mp (hposOf (q_t : ℤ))).2 j hj
  have hlow_n : IsLowerAngular F hinj kF (F.zpow hinj (-(n : ℤ)) c) k_n := by
    rw [isLowerAngular_iff]
    refine ⟨hfront_n, fun s hs j hj ↦ ?_⟩
    rw [hagree s hs j (lt_trans hkn_gt_2kR hj)]
    exact (isLowerAngular_iff.mp (seq t).2).2 s hs j hj
  -- Step 7: Contradict Lemma 3 (`not_isLowerAngular_of_pos_gt`)!
  have hkn_gt_lem3 : (0 : ℤ) + (kF : ℤ) * (ρ₂ : ℤ) < k_n := by
    have : 0 ≤ (2 * (kF : ℤ)) * (R : ℤ) :=
      mul_nonneg (by positivity) (Int.natCast_nonneg R)
    dsimp only [threshold] at hkn_ge
    linarith
  exact not_isLowerAngular_of_pos_gt F hinj hL₂ hL hc n hfront_n hkn_gt_lem3 hlow_n

/-- Left-front step of Theorem 1 (`su_p`): for a finite abelian group `G` of prime exponent `p`
and an injective expansive GCA `F`, every left front in `L(0)` moves strictly past `0` under
forward iterates of `H = F - F⁻¹`. -/
private theorem leftFront_subInv_moves_of_exponent_prime {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hexp : ∀ g : G, g ^ p = 1) (F : GCA G)
    (hinj : Function.Injective F) (hexpF : F.IsExpansive)
    {c : ℤ → G} (hc : c ∈ LeftFront G 0) :
    ∃ m : ℕ, (0 : WithBot ℤ) < leftPos ((F.subInv hinj)^[m] c) := by
  by_contra hno
  push Not at hno
  have hrc : IsRightZero c := isRightZero_iff.mpr ⟨0, (mem_leftFront_iff.mp hc).2⟩
  have hbound : ∀ m : ℕ, ∀ j : ℤ, 0 < j → (F.subInv hinj)^[m] c j = 1 := fun m ↦
    (leftPos_le_iff_of_isRightZero ((F.subInv hinj).isRightZero_iterate m hrc) 0).mp (hno m)
  obtain ⟨kF, _, hL, _⟩ := F.exists_uniform_front_bound_forall hinj hexpF
  have hfront : ∀ n : ℤ, ∃ k : ℤ, F.zpow hinj n c ∈ LeftFront G k :=
    fun n ↦ exists_mem_leftFront_zpow F hinj hc n
  choose posOf hposOf using hfront
  have hunb_int : ∀ t : ℕ, ∃ n : ℤ, (t : ℤ) ≤ posOf n := by
    intro t
    induction t with
    | zero =>
      refine ⟨0, ?_⟩
      have h0 := hposOf 0
      rw [F.zpow_zero, GCA.id_apply] at h0
      rw [leftFront_unique h0 hc]
      simp
    | succ t ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨δ, _, hgt⟩ := hL (posOf n) (F.zpow hinj n c) (hposOf n)
      rw [← F.zpow_add, leftPos_eq_coe_of_mem (hposOf _), WithBot.coe_lt_coe] at hgt
      refine ⟨δ + n, ?_⟩
      push_cast
      omega
  by_cases hfwd : ∀ B : ℤ, ∃ i : ℕ, (B : WithBot ℤ) < leftPos (F.zpow hinj (i : ℤ) c)
  · exact not_leftFront_subInv_bounded_of_unbounded_pos hp hexp F hinj hexpF hc hbound hfwd
  · push Not at hfwd
    obtain ⟨B₁, hB₁⟩ := hfwd
    have hbwd : ∀ B : ℤ, ∃ i : ℕ,
        (B : WithBot ℤ) <
          leftPos ((F.invOfInjective hinj).zpow (F.invOfInjective_injective hinj) (i : ℤ) c) := by
      intro B
      let M : ℤ := max B B₁ + 1
      obtain ⟨n, hn⟩ := hunb_int (max 0 M).toNat
      have hnM : M ≤ posOf n := by omega
      have hn_neg : n < 0 := by
        by_contra hnn
        have h0le : 0 ≤ n := not_lt.mp hnn
        have hle := hB₁ n.toNat
        have harg : (n.toNat : ℤ) = n := by omega
        rw [harg, leftPos_eq_coe_of_mem (hposOf n), WithBot.coe_le_coe] at hle
        dsimp only [M] at hnM
        omega
      refine ⟨(-n).toNat, ?_⟩
      rw [zpow_invOfInjective]
      have harg : -((-n).toNat : ℤ) = n := by omega
      rw [harg, leftPos_eq_coe_of_mem (hposOf n), WithBot.coe_lt_coe]
      dsimp only [M] at hnM
      omega
    have hbound_inv : ∀ m : ℕ, ∀ j : ℤ, 0 < j →
        ((F.invOfInjective hinj).subInv (F.invOfInjective_injective hinj))^[m] c j = 1 := by
      intro m j hj
      rw [subInv_invOfInjective_iterate]
      split_ifs
      · exact hbound m j hj
      · rw [Pi.inv_apply, hbound m j hj, inv_one]
    exact not_leftFront_subInv_bounded_of_unbounded_pos hp hexp
      (F.invOfInjective hinj) (F.invOfInjective_injective hinj)
      ((F.isExpansive_invOfInjective_iff hinj).mpr hexpF) hc hbound_inv hbwd

/-- **Generalized Theorem 1** (`su_p`): for any finite abelian group `G` of prime exponent `p`
and any injective GCA `F`, `F` is expansive if and only if `H = F - F⁻¹` is positively
expansive. -/
theorem isExpansive_iff_subInv_isPositivelyExpansive_of_exponent_prime
    {G : Type*} [CommGroup G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hexp : ∀ g : G, g ^ p = 1) (F : GCA G) (hinj : Function.Injective F) :
    F.IsExpansive ↔ (F.subInv hinj).IsPositivelyExpansive := by
  constructor
  · intro hexpF
    rw [(F.subInv hinj).isPositivelyExpansive_iff_front 0]
    refine ⟨fun c hc ↦ leftFront_subInv_moves_of_exponent_prime hp hexp F hinj hexpF hc,
      fun c hc ↦ ?_⟩
    have hrc : reflectConfig c ∈ LeftFront G 0 := by
      simpa using reflectConfig_mem_leftFront_iff.mpr hc
    have hrinj := F.reflect_injective_iff.mpr hinj
    have hrexp := (F.isExpansive_reflect_iff hinj).mpr hexpF
    obtain ⟨m, hm⟩ := leftFront_subInv_moves_of_exponent_prime hp hexp F.reflect hrinj hrexp hrc
    rw [F.subInv_reflect hinj, (F.subInv hinj).reflect_iterate, reflectConfig_involutive] at hm
    have hlc : IsLeftZero c := isLeftZero_iff.mpr ⟨0, (mem_rightFront_iff.mp hc).2⟩
    have hlc_m : IsLeftZero ((F.subInv hinj)^[m] c) := (F.subInv hinj).isLeftZero_iterate m hlc
    have hrc_rev : IsRightZero (reflectConfig ((F.subInv hinj)^[m] c)) := by
      obtain ⟨M, hM⟩ := isLeftZero_iff.mp hlc_m
      exact isRightZero_iff.mpr ⟨-M, fun i hi ↦ hM (-i) (by omega)⟩
    have hm' : ((0 : ℤ) : WithBot ℤ) < leftPos (reflectConfig ((F.subInv hinj)^[m] c)) := hm
    rw [leftPos_gt_iff_of_isRightZero hrc_rev 0] at hm'
    obtain ⟨j, hj0, hjne⟩ := hm'
    refine ⟨m, ?_⟩
    rw [rightPos_lt_iff_of_isLeftZero hlc_m 0]
    exact ⟨-j, by omega, hjne⟩
  · exact F.isExpansive_of_subInv_isPositivelyExpansive hinj

/-- **Theorem 1** (`main.tex:842`, `su_p`): for a prime `p`, `n : ℕ`, and an injective GCA `F`
on `(ℤ/pℤ)^n` (represented multiplicatively as `Fin n → Multiplicative (ZMod p)`), `F` is
expansive if and only if `H = F - F⁻¹` is positively expansive. -/
theorem isExpansive_iff_subInv_isPositivelyExpansive_zmod_pi {p : ℕ} [Fact p.Prime] {n : ℕ}
    (F : GCA (Fin n → Multiplicative (ZMod p))) (hinj : Function.Injective F) :
    F.IsExpansive ↔ (F.subInv hinj).IsPositivelyExpansive := by
  have hexp : ∀ g : Fin n → Multiplicative (ZMod p), g ^ p = 1 := fun g ↦ by
    ext i
    change Multiplicative.ofAdd (p • Multiplicative.toAdd (g i)) = Multiplicative.ofAdd 0
    simp [nsmul_eq_mul]
  exact isExpansive_iff_subInv_isPositivelyExpansive_of_exponent_prime Fact.out hexp F hinj

/-! ### Theorem 2 (`su_ab`): arbitrary finite abelian groups -/

private theorem isExpansive_iff_subInv_isPositivelyExpansive_aux :
    ∀ (N : ℕ) (G : Type*) [CommGroup G] [Finite G], Nat.card G = N →
      ∀ (F : GCA G) (hinj : Function.Injective F),
        F.IsExpansive ↔ (F.subInv hinj).IsPositivelyExpansive := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro G _ _ hcard F hinj
    classical
    by_cases h1 : N ≤ 1
    · have hsub : Subsingleton G := by
        have hpos : 0 < Nat.card G := Nat.card_pos
        have hcard1 : Nat.card G = 1 := by omega
        exact (Nat.card_eq_one_iff_unique.mp hcard1).1
      constructor
      · intro _
        rw [isPositivelyExpansive_iff_exists_window]
        exact ⟨0, fun c _ ↦ Subsingleton.elim c 1⟩
      · intro _
        rw [F.isExpansive_iff_exists_window_zpow hinj]
        exact ⟨0, fun c _ ↦ Subsingleton.elim c 1⟩
    · have hne1 : Nat.card G ≠ 1 := by omega
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne1
      have : Fact p.Prime := ⟨hp⟩
      let Hp : Subgroup G :=
        { carrier := { g : G | g ^ p = 1 }
          mul_mem' := fun {a b} ha hb ↦ by
            change (a * b) ^ p = 1
            rw [mul_pow, ha, hb, one_mul]
          one_mem' := one_pow p
          inv_mem' := fun {a} ha ↦ by
            change a⁻¹ ^ p = 1
            rw [inv_pow, ha, inv_one] }
      by_cases htop : Hp = ⊤
      · have hexp : ∀ g : G, g ^ p = 1 := fun g ↦ by
          have hg : g ∈ Hp := by rw [htop]; trivial
          exact hg
        exact isExpansive_iff_subInv_isPositivelyExpansive_of_exponent_prime hp hexp F hinj
      · have hfi : IsFullyInvariant Hp := isFullyInvariant_iff.mpr fun φ g hg ↦ by
          change (φ g) ^ p = 1
          rw [← map_pow, hg, map_one]
        have hinv : F.PreservesSubgroup Hp := F.preservesSubgroup_of_isFullyInvariant hfi
        have hinv_sub := F.subInv_preservesSubgroup hinj Hp hinv
        have : Finite (G ⧸ Hp) :=
          Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
        have hcard_prod := Subgroup.card_eq_card_quotient_mul_card_subgroup Hp
        obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p hdvd
        have hx_mem : x ∈ Hp := by
          change x ^ p = 1
          rw [← hx, pow_orderOf_eq_one]
        have hx_ne : x ≠ 1 := by
          intro hx1
          rw [hx1, orderOf_one] at hx
          exact hp.ne_one hx.symm
        have hcard_Hp_gt1 : 1 < Nat.card Hp := by
          have hnt : Nontrivial Hp := ⟨⟨⟨x, hx_mem⟩, 1, fun h ↦ hx_ne (congrArg Subtype.val h)⟩⟩
          exact Finite.one_lt_card
        have hcard_Hp_lt : Nat.card Hp < N := by
          rw [← hcard]
          have hne_top : ∃ g : G, g ∉ Hp := by
            by_contra hall
            push Not at hall
            exact htop (eq_top_iff.mpr fun g _ ↦ hall g)
          obtain ⟨g, hg⟩ := hne_top
          have hq_nt : Nontrivial (G ⧸ Hp) :=
            ⟨⟨QuotientGroup.mk g, 1, fun heq ↦ hg (by
              have := QuotientGroup.eq.mp heq
              simpa using this)⟩⟩
          have hq_gt1 : 1 < Nat.card (G ⧸ Hp) := Finite.one_lt_card
          have hHp_pos : 0 < Nat.card Hp := Nat.card_pos
          nlinarith
        have hcard_Q_lt : Nat.card (G ⧸ Hp) < N := by
          rw [← hcard]
          have hQ_pos : 0 < Nat.card (G ⧸ Hp) := Nat.card_pos
          nlinarith
        have hres_inj := ((F.injective_iff_restrict_and_quotient Hp hinv).mp hinj).1
        have hquot_inj := ((F.injective_iff_restrict_and_quotient Hp hinv).mp hinj).2
        rw [F.isExpansive_iff_restrict_and_quotient hinj Hp hinv,
          (F.subInv hinj).isPositivelyExpansive_iff_restrict_and_quotient Hp hinv_sub,
          F.subInv_restrict hinj Hp hinv,
          F.subInv_quotient hinj Hp hinv,
          ih (Nat.card Hp) hcard_Hp_lt Hp rfl (F.restrict Hp hinv) hres_inj,
          ih (Nat.card (G ⧸ Hp)) hcard_Q_lt (G ⧸ Hp) rfl (F.quotient Hp hinv) hquot_inj]

/-- **Theorem 2** (`main.tex:916`, `su_ab`): for any finite abelian group `G` and any injective
GCA `F`, `F` is expansive if and only if `H = F - F⁻¹` is positively expansive. -/
theorem isExpansive_iff_subInv_isPositivelyExpansive {G : Type*} [CommGroup G] [Finite G]
    (F : GCA G) (hinj : Function.Injective F) :
    F.IsExpansive ↔ (F.subInv hinj).IsPositivelyExpansive :=
  isExpansive_iff_subInv_isPositivelyExpansive_aux (Nat.card G) G rfl F hinj

end GCA

end Papers.arxiv_2510_14568
