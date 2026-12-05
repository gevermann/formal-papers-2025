module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Ameri, Behnam Afshar, "Zariski
   topology of (Krasner) hyperrings", arXiv:2502.15748 (v1), https://arxiv.org/abs/2502.15748.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15748.ZariskiTopology
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Int.NatPrime
public import Mathlib.RingTheory.Ideal.Prime

/-!
# Section 3 (Part 2b): Localization Spectra and Krasner Quotient Hyperring Examples

This module formalizes Remark `\ref{iii-32}` through Example `\ref{iii-38}` of Reza Ameri and
Behnam Afshar, *Zariski topology of (Krasner) hyperrings* (`arXiv:2502.15748v1`), covering:
- Prime correspondence and irreducibility under localization `S⁻¹R` (Remark `\ref{iii-32}`,
  Proposition `\ref{iii-33}`),
- Order isomorphism of ideals and homeomorphism of prime spectra for Krasner quotient
  hyperrings `A / G` (Example `\ref{iii-35}`, Corollary `\ref{iii-36}`),
- Explicit examples `ℤ / {±1}` and `F[x] / (F \ {0})` (Examples `\ref{iii-37}` and
  `\ref{iii-38}`).
-/

@[expose] public section

namespace Papers.arxiv_2502_15748

open Topology

universe u

section Localization
variable {R : Type u} [CommKrasnerHyperring R]

/-- Remark `\ref{iii-32}`: For a multiplicative submonoid `S` of `R` and hyperideal `I` of `R`,
`S ∩ I ≠ ∅ ↔ S⁻¹I = S⁻¹R`, and `P ↦ S⁻¹P` induces an order isomorphism between
`{P ∈ Spec(R) | P ∩ S = ∅}` and `Spec(S⁻¹R)`. -/
theorem rem3_32_localization_prime_correspondence (S : Submonoid R) (I : Hyperideal R) :
    ((∃ s : S, (s : R) ∈ I) ↔ KrasnerLocalization.mapIdeal S I = ⊤) ∧
      Nonempty ({P : Hyperideal R // P.IsPrime ∧ Disjoint (P : Set R) S} ≃o
        {Q : Hyperideal (KrasnerLocalization S) // Q.IsPrime}) := by
  refine ⟨?_, ⟨KrasnerLocalization.primeOrderIso S⟩⟩
  rw [← not_iff_not, not_exists]
  refine Iff.trans ?_ ((KrasnerLocalization.mapIdeal_eq_top_iff S I).not.trans not_not).symm
  rw [Set.disjoint_left]
  exact ⟨fun h x hxI hxS ↦ h ⟨x, hxS⟩ hxI, fun h ⟨s, hsS⟩ hsI ↦ h hsI hsS⟩

/-- Proposition `\ref{iii-33}` (forward and regular-submonoid equivalence):
If `Spec(R)` is irreducible and `nil(R) ∩ S = ∅`, then `Spec(S⁻¹R)` is irreducible. Moreover,
when `S` has no zero-divisors modulo `nil(R)`, the converse also holds. -/
theorem prop3_33_localization_irreducible (S : Submonoid R) :
    (IrreducibleSpace (Spec R) ∧ Disjoint (Hyperideal.nilradical R : Set R) S →
      IrreducibleSpace (Spec (KrasnerLocalization S))) ∧
    ((∀ s : S, ∀ x : R, (s : R) * x ∈ Hyperideal.nilradical R → x ∈ Hyperideal.nilradical R) →
      (IrreducibleSpace (Spec R) ∧ Disjoint (Hyperideal.nilradical R : Set R) S ↔
        IrreducibleSpace (Spec (KrasnerLocalization S)))) := by
  rw [KrasnerSpectrum.irreducibleSpace_iff_nilradical_isPrime,
    KrasnerSpectrum.irreducibleSpace_iff_nilradical_isPrime,
    KrasnerLocalization.nilradical_eq_mapIdeal]
  let iso := KrasnerLocalization.primeOrderIso S
  have hfwd : (Hyperideal.nilradical R).IsPrime ∧ Disjoint (Hyperideal.nilradical R : Set R) S →
      (KrasnerLocalization.mapIdeal S (Hyperideal.nilradical R)).IsPrime := by
    rintro ⟨hnil_prime, hdisj⟩
    exact (iso ⟨Hyperideal.nilradical R, hnil_prime, hdisj⟩).2
  refine ⟨hfwd, fun hreg ↦ ⟨hfwd, fun hmap_prime ↦ ?_⟩⟩
  let Psub := iso.symm ⟨KrasnerLocalization.mapIdeal S (Hyperideal.nilradical R), hmap_prime⟩
  have hmap_eq : KrasnerLocalization.mapIdeal S Psub.1 =
      KrasnerLocalization.mapIdeal S (Hyperideal.nilradical R) :=
    congrArg Subtype.val (iso.apply_symm_apply
      ⟨KrasnerLocalization.mapIdeal S (Hyperideal.nilradical R), hmap_prime⟩)
  have hP_eq : Psub.1 = Hyperideal.nilradical R := by
    refine le_antisymm (fun x hxP ↦ ?_) (fun x hxN ↦ ?_)
    · have hmk : KrasnerLocalization.mk S x 1 ∈
          KrasnerLocalization.mapIdeal S (Hyperideal.nilradical R) :=
        hmap_eq ▸ KrasnerLocalization.mk_mem_mapIdeal hxP 1
      rcases hmk with ⟨a, haN, s, hmk_eq⟩
      rw [KrasnerLocalization.mk_eq_mk_iff] at hmk_eq
      rcases hmk_eq with ⟨t, ht⟩
      have ht' : (t : R) * (x * (s : R)) = (t : R) * (a * 1) := ht
      rw [mul_one] at ht'
      have hmul_eq : ((t : R) * (s : R)) * x = (t : R) * a := by
        calc
          ((t : R) * (s : R)) * x = (t : R) * (x * (s : R)) := by ac_rfl
          _ = (t : R) * a := ht'
      have hts_nil : ((t : R) * (s : R)) * x ∈ Hyperideal.nilradical R := by
        rw [hmul_eq]
        exact (Hyperideal.nilradical R).mul_left_mem (t : R) haN
      exact hreg ⟨(t : R) * (s : R), S.mul_mem t.2 s.2⟩ x hts_nil
    · rw [Hyperideal.nilradical_eq_sInf] at hxN
      exact (sInf_le (show Psub.1 ∈ {P : Hyperideal R | P.IsPrime} from Psub.2.1)) hxN
  exact ⟨hP_eq ▸ Psub.2.1, hP_eq ▸ Psub.2.2⟩

end Localization

section KrasnerQuotientExamples

/-- Forward image `I / G` of an ideal `I : Ideal A` in `KrasnerQuotient G`. -/
def krasnerQuotientMapIdeal {A : Type u} [CommRing A] (G : Subgroup Aˣ) (I : Ideal A) :
    Hyperideal (KrasnerQuotient G) where
  carrier := {q : KrasnerQuotient G | ∃ x ∈ I, KrasnerQuotient.mk G x = q}
  zero_mem' := ⟨0, I.zero_mem, rfl⟩
  hadd_subset' := by
    rintro _ _ ⟨a, haI, rfl⟩ ⟨b, hbI, rfl⟩ z hz
    revert hz
    refine KrasnerQuotient.ind (fun c hc ↦ ?_) z
    rcases KrasnerQuotient.mem_hadd_mk_iff.mp hc with ⟨u, _, v, _, rfl⟩
    exact ⟨a * (u : A) + b * (v : A), I.add_mem (I.mul_mem_right _ haI)
      (I.mul_mem_right _ hbI), rfl⟩
  neg_mem' := by
    rintro _ ⟨a, haI, rfl⟩
    exact ⟨-a, I.neg_mem haI, (KrasnerQuotient.neg_mk G a).symm⟩
  mul_left_mem' := by
    rintro q _ ⟨a, haI, rfl⟩
    revert q
    exact KrasnerQuotient.ind fun r ↦ ⟨r * a, I.mul_mem_left r haI, rfl⟩
  mul_right_mem' := by
    rintro _ q ⟨a, haI, rfl⟩
    revert q
    exact KrasnerQuotient.ind fun r ↦ ⟨a * r, I.mul_mem_right r haI, rfl⟩

lemma mem_krasnerQuotientMapIdeal {A : Type u} [CommRing A] (G : Subgroup Aˣ) (I : Ideal A)
    (q : KrasnerQuotient G) :
    q ∈ krasnerQuotientMapIdeal G I ↔ ∃ x ∈ I, KrasnerQuotient.mk G x = q :=
  Iff.rfl

/-- Preimage of a hyperideal `J` of `KrasnerQuotient G` in `A`. -/
def krasnerQuotientComapIdeal {A : Type u} [CommRing A] (G : Subgroup Aˣ)
    (J : Hyperideal (KrasnerQuotient G)) : Ideal A where
  carrier := {x : A | KrasnerQuotient.mk G x ∈ J}
  add_mem' := fun {a b} ha hb ↦
    J.hadd_subset ha hb (KrasnerQuotient.mk_add_mem_hadd G a b)
  zero_mem' := J.zero_mem
  smul_mem' := fun r {_} ha ↦ J.mul_left_mem (KrasnerQuotient.mk G r) ha

lemma mem_krasnerQuotientComapIdeal {A : Type u} [CommRing A] (G : Subgroup Aˣ)
    (J : Hyperideal (KrasnerQuotient G)) (x : A) :
    x ∈ krasnerQuotientComapIdeal G J ↔ KrasnerQuotient.mk G x ∈ J :=
  Iff.rfl

/-- Order isomorphism between ideals of a commutative ring `A` and hyperideals of the Krasner
quotient hyperring `KrasnerQuotient G` for any unit subgroup `G : Subgroup Aˣ`
(Example `\ref{iii-35}`(1)). -/
def krasnerQuotientIdealOrderIso {A : Type u} [CommRing A] (G : Subgroup Aˣ) :
    Ideal A ≃o Hyperideal (KrasnerQuotient G) where
  toFun := krasnerQuotientMapIdeal G
  invFun := krasnerQuotientComapIdeal G
  left_inv I := by
    ext x
    rw [mem_krasnerQuotientComapIdeal, mem_krasnerQuotientMapIdeal]
    refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hyI, hmk⟩
    rcases KrasnerQuotient.mk_eq_mk_iff.mp hmk with ⟨u, _, rfl⟩
    exact I.mul_mem_right (u : A) hyI
  right_inv J := by
    ext q
    revert q
    refine KrasnerQuotient.ind fun x ↦ ?_
    exact ⟨fun ⟨y, hyJ, hmk⟩ ↦ hmk ▸ hyJ, fun hxJ ↦ ⟨x, hxJ, rfl⟩⟩
  map_rel_iff' := @fun I₁ I₂ ↦
    ⟨fun h x hxI₁ ↦ by
      obtain ⟨y, hyI₂, hmk⟩ := (mem_krasnerQuotientMapIdeal G I₂ _).mp
        (h ((mem_krasnerQuotientMapIdeal G I₁ _).mpr ⟨x, hxI₁, rfl⟩))
      rcases KrasnerQuotient.mk_eq_mk_iff.mp hmk with ⟨u, _, rfl⟩
      exact I₂.mul_mem_right (u : A) hyI₂,
     fun h q hq ↦ by
      obtain ⟨x, hxI₁, rfl⟩ := (mem_krasnerQuotientMapIdeal G I₁ q).mp hq
      exact (mem_krasnerQuotientMapIdeal G I₂ _).mpr ⟨x, h hxI₁, rfl⟩⟩

/-- Example `\ref{iii-35}`(1): For a commutative ring `A` and unit subgroup `G : Subgroup Aˣ`,
`I ↦ I / G` induces an order isomorphism `Spec(DiscreteHyper A) ≃o Spec(KrasnerQuotient G)`. -/
def ex3_35_krasnerQuotientSpectrumOrderIso {A : Type u} [CommRing A] (G : Subgroup Aˣ) :
    Spec (DiscreteHyper A) ≃o Spec (KrasnerQuotient G) where
  toFun x :=
    let I : Ideal A := (DiscreteHyper.hyperidealOrderIso (R := A)).symm x.asHyperideal
    ⟨krasnerQuotientIdealOrderIso G I, by
      rw [Hyperideal.isPrime_iff_mem_mul]
      refine ⟨fun htop ↦ x.isPrime.1 ?_, ?_⟩
      · have h1 : (1 : KrasnerQuotient G) ∈ krasnerQuotientMapIdeal G I := by
          change (1 : KrasnerQuotient G) ∈ krasnerQuotientIdealOrderIso G I
          rw [htop]; trivial
        obtain ⟨y, hyI, hmk⟩ := (mem_krasnerQuotientMapIdeal G I 1).mp h1
        rcases KrasnerQuotient.mk_eq_mk_iff.mp hmk with ⟨u, _, hu1⟩
        have h1I : (1 : A) ∈ I := hu1 ▸ I.mul_mem_right (u : A) hyI
        exact Hyperideal.eq_top_iff_one_mem.mpr h1I
      · intro q₁ q₂ hmul
        revert hmul
        refine KrasnerQuotient.ind₂ (fun a b hab ↦ ?_) q₁ q₂
        have hab' : KrasnerQuotient.mk G (a * b) ∈ krasnerQuotientMapIdeal G I := hab
        obtain ⟨y, hyI, hmk⟩ := (mem_krasnerQuotientMapIdeal G I _).mp hab'
        rcases KrasnerQuotient.mk_eq_mk_iff.mp hmk with ⟨u, _, habu⟩
        have habI : a * b ∈ I := by
          have h1 : y * (u : A) ∈ I := I.mul_mem_right (u : A) hyI
          rwa [← habu] at h1
        have hab_x : (⟨a⟩ : DiscreteHyper A) * ⟨b⟩ ∈ x.asHyperideal := habI
        rcases (Hyperideal.isPrime_iff_mem_mul.mp x.isPrime).2 ⟨a⟩ ⟨b⟩ hab_x with ha | hb
        · exact Or.inl ((mem_krasnerQuotientMapIdeal G I _).mpr ⟨a, ha, rfl⟩)
        · exact Or.inr ((mem_krasnerQuotientMapIdeal G I _).mpr ⟨b, hb, rfl⟩)⟩
  invFun y :=
    let I : Ideal A := (krasnerQuotientIdealOrderIso G).symm y.asHyperideal
    ⟨DiscreteHyper.hyperidealOrderIso I, by
      rw [Hyperideal.isPrime_iff_mem_mul]
      refine ⟨fun htop ↦ y.isPrime.1 ?_, ?_⟩
      · have h1 : (1 : DiscreteHyper A) ∈ DiscreteHyper.hyperidealOrderIso I := by
          rw [htop]; trivial
        have h1_mk : KrasnerQuotient.mk G 1 ∈ y.asHyperideal := h1
        exact Hyperideal.eq_top_iff_one_mem.mpr h1_mk
      · rintro ⟨a⟩ ⟨b⟩ hab
        have hab_mk : KrasnerQuotient.mk G a * KrasnerQuotient.mk G b ∈ y.asHyperideal := hab
        rcases (Hyperideal.isPrime_iff_mem_mul.mp y.isPrime).2
            (KrasnerQuotient.mk G a) (KrasnerQuotient.mk G b) hab_mk with ha | hb
        · exact Or.inl ha
        · exact Or.inr hb⟩
  left_inv x := by
    apply KrasnerSpectrum.ext
    dsimp only
    rw [(krasnerQuotientIdealOrderIso G).symm_apply_apply]
    exact (DiscreteHyper.hyperidealOrderIso (R := A)).apply_symm_apply x.asHyperideal
  right_inv y := by
    apply KrasnerSpectrum.ext
    exact (krasnerQuotientIdealOrderIso G).apply_symm_apply y.asHyperideal
  map_rel_iff' :=
    (krasnerQuotientIdealOrderIso G).map_rel_iff.trans
      (DiscreteHyper.hyperidealOrderIso (R := A)).symm.map_rel_iff

/-- Corollary `\ref{iii-36}`: For a commutative ring `A` and unit subgroup `G : Subgroup Aˣ`,
`Spec(KrasnerQuotient G)` is homeomorphic to `Spec(DiscreteHyper A)`, so `Spec(KrasnerQuotient G)`
is irreducible (respectively disconnected) if and only if `Spec(DiscreteHyper A)` is irreducible
(respectively disconnected). -/
noncomputable def cor3_36_krasnerQuotientHomeomorph {A : Type u} [CommRing A] (G : Subgroup Aˣ) :
    Spec (DiscreteHyper A) ≃ₜ Spec (KrasnerQuotient G) :=
  let e := (ex3_35_krasnerQuotientSpectrumOrderIso G).toEquiv
  have hzero : ∀ I : Ideal A,
      e '' KrasnerSpectrum.zeroLocus
          ((DiscreteHyper.hyperidealOrderIso I : Hyperideal (DiscreteHyper A)) :
            Set (DiscreteHyper A)) =
        KrasnerSpectrum.zeroLocus
          ((krasnerQuotientIdealOrderIso G I : Hyperideal (KrasnerQuotient G)) :
            Set (KrasnerQuotient G)) := by
    intro I
    ext y
    refine ⟨?_, fun hyI ↦ ?_⟩
    · rintro ⟨x, hxI, rfl⟩
      intro q hq
      obtain ⟨a, haI, hqa⟩ := (mem_krasnerQuotientMapIdeal G I q).mp hq
      rw [← hqa]
      exact (mem_krasnerQuotientMapIdeal G _ _).mpr ⟨a, hxI haI, rfl⟩
    · refine ⟨e.symm y, fun a haI ↦ ?_, e.apply_symm_apply y⟩
      exact hyI ((mem_krasnerQuotientMapIdeal G I _).mpr ⟨a.val, haI, rfl⟩)
  { toEquiv := e
    continuous_toFun := by
      rw [continuous_iff_isClosed]
      intro Z hZ
      rcases (KrasnerSpectrum.isClosed_iff_zeroLocus_hyperideal Z).mp hZ with ⟨J, rfl⟩
      let I : Ideal A := (krasnerQuotientIdealOrderIso G).symm J
      have hJ_eq : krasnerQuotientIdealOrderIso G I = J :=
        (krasnerQuotientIdealOrderIso G).apply_symm_apply J
      have hpre : e.toFun ⁻¹' KrasnerSpectrum.zeroLocus (J : Set (KrasnerQuotient G)) =
          KrasnerSpectrum.zeroLocus
            ((DiscreteHyper.hyperidealOrderIso I : Hyperideal (DiscreteHyper A)) :
              Set (DiscreteHyper A)) := by
        change e ⁻¹' KrasnerSpectrum.zeroLocus (J : Set (KrasnerQuotient G)) = _
        rw [← hJ_eq, ← hzero I, Set.preimage_image_eq _ e.injective]
      rw [hpre]
      exact KrasnerSpectrum.isClosed_zeroLocus _
    continuous_invFun := by
      rw [continuous_iff_isClosed]
      intro Z hZ
      rcases (KrasnerSpectrum.isClosed_iff_zeroLocus_hyperideal Z).mp hZ with ⟨K, rfl⟩
      let I : Ideal A := (DiscreteHyper.hyperidealOrderIso (R := A)).symm K
      have hK_eq : DiscreteHyper.hyperidealOrderIso I = K :=
        (DiscreteHyper.hyperidealOrderIso (R := A)).apply_symm_apply K
      have hpre : e.invFun ⁻¹' KrasnerSpectrum.zeroLocus (K : Set (DiscreteHyper A)) =
          KrasnerSpectrum.zeroLocus
            ((krasnerQuotientIdealOrderIso G I : Hyperideal (KrasnerQuotient G)) :
              Set (KrasnerQuotient G)) := by
        ext y
        change e.symm y ∈ KrasnerSpectrum.zeroLocus (K : Set (DiscreteHyper A)) ↔ _
        rw [← hK_eq, ← hzero I]
        exact ⟨fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩,
          fun ⟨x, hx, hxy⟩ ↦ (e.symm_apply_eq.mpr hxy.symm) ▸ hx⟩
      rw [hpre]
      exact KrasnerSpectrum.isClosed_zeroLocus _ }

theorem cor3_36_irreducible_and_disconnected_iff {A : Type u} [CommRing A] (G : Subgroup Aˣ) :
    (IrreducibleSpace (Spec (KrasnerQuotient G)) ↔ IrreducibleSpace (Spec (DiscreteHyper A))) ∧
      (¬ ConnectedSpace (Spec (KrasnerQuotient G)) ↔
        ¬ ConnectedSpace (Spec (DiscreteHyper A))) := by
  let h := cor3_36_krasnerQuotientHomeomorph G
  refine ⟨⟨fun hirr ↦ ?_, fun hirr ↦ ?_⟩, not_congr ⟨fun hconn ↦ ?_, fun hconn ↦ ?_⟩⟩
  · have hpre : PreirreducibleSpace (Spec (DiscreteHyper A)) :=
      ⟨by
        rw [← Set.range_eq_univ.mpr h.symm.surjective, ← Set.image_univ]
        exact (hirr.isIrreducible_univ.image h.symm
          h.symm.continuous.continuousOn).isPreirreducible⟩
    exact @IrreducibleSpace.mk _ _ hpre ⟨h.symm hirr.toNonempty.some⟩
  · have hpre : PreirreducibleSpace (Spec (KrasnerQuotient G)) :=
      ⟨by
        rw [← Set.range_eq_univ.mpr h.surjective, ← Set.image_univ]
        exact (hirr.isIrreducible_univ.image h h.continuous.continuousOn).isPreirreducible⟩
    exact @IrreducibleSpace.mk _ _ hpre ⟨h hirr.toNonempty.some⟩
  · refine connectedSpace_iff_univ.mpr ?_
    rw [← Set.range_eq_univ.mpr h.symm.surjective, ← Set.image_univ]
    exact (@isConnected_univ _ _ hconn).image h.symm h.symm.continuous.continuousOn
  · refine connectedSpace_iff_univ.mpr ?_
    rw [← Set.range_eq_univ.mpr h.surjective, ← Set.image_univ]
    exact (@isConnected_univ _ _ hconn).image h h.continuous.continuousOn

/-- Example `\ref{iii-37}`: For `R = ℤ` and `G = ℤˣ = {±1}`, `ℤ / ℤˣ` is a commutative Krasner
hyperdomain whose prime spectrum is irreducible and connected, and for every prime `p ∈ ℕ` with
`Nat.Prime p`, `(p) / ℤˣ` is a prime hyperideal of `ℤ / ℤˣ`. -/
theorem ex3_37_int_mod_units :
    IsKrasnerDomain (KrasnerQuotient (⊤ : Subgroup ℤˣ)) ∧
      IrreducibleSpace (Spec (KrasnerQuotient (⊤ : Subgroup ℤˣ))) ∧
      ConnectedSpace (Spec (KrasnerQuotient (⊤ : Subgroup ℤˣ))) ∧
      ∀ p : ℕ, Nat.Prime p →
        (krasnerQuotientIdealOrderIso (⊤ : Subgroup ℤˣ) (Ideal.span {(p : ℤ)})).IsPrime := by
  have hnozd : NoZeroDivisors (KrasnerQuotient (⊤ : Subgroup ℤˣ)) := ⟨by
    intro a b hab
    revert hab
    refine KrasnerQuotient.ind₂ (fun x y hxy ↦ ?_) a b
    change KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) (x * y) = 0 at hxy
    rw [KrasnerQuotient.mk_eq_zero_iff, mul_eq_zero] at hxy
    exact hxy.imp (fun hx ↦ by rw [hx]; rfl) (fun hy ↦ by rw [hy]; rfl)⟩
  have hdom : IsKrasnerDomain (KrasnerQuotient (⊤ : Subgroup ℤˣ)) := ⟨⟩
  have hirr : IrreducibleSpace (Spec (KrasnerQuotient (⊤ : Subgroup ℤˣ))) :=
    @KrasnerSpectrum.irreducibleSpace_of_isKrasnerDomain _ _ hdom
  refine ⟨hdom, hirr, inferInstance, fun p hp ↦ ?_⟩
  have hp_int : Prime (p : ℤ) := by
    refine ⟨Nat.cast_ne_zero.mpr hp.ne_zero, fun hu ↦ hp.1 ?_, fun a b hab ↦ ?_⟩
    · rw [Nat.isUnit_iff, ← Int.natAbs_natCast p]
      exact Int.isUnit_iff_natAbs_eq.mp hu
    · have hdvd : p ∣ (a * b).natAbs := Int.ofNat_dvd_left.mp hab
      rw [Int.natAbs_mul] at hdvd
      exact (hp.dvd_mul.mp hdvd).imp Int.ofNat_dvd_left.mpr Int.ofNat_dvd_left.mpr
  have hspan_prime : (Ideal.span {(p : ℤ)}).IsPrime :=
    Ideal.span_singleton_prime hp_int.ne_zero |>.mpr hp_int
  let x : Spec (DiscreteHyper ℤ) :=
    ⟨DiscreteHyper.hyperidealOrderIso (Ideal.span {(p : ℤ)}), by
      rw [Hyperideal.isPrime_iff_mem_mul]
      refine ⟨fun htop ↦ hspan_prime.ne_top ?_, fun ⟨a⟩ ⟨b⟩ hab ↦ ?_⟩
      · have h1 : (1 : DiscreteHyper ℤ) ∈
            DiscreteHyper.hyperidealOrderIso (Ideal.span {(p : ℤ)}) := by
          rw [htop]; trivial
        exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
      · exact hspan_prime.mem_or_mem hab⟩
  have hprime := (ex3_35_krasnerQuotientSpectrumOrderIso (⊤ : Subgroup ℤˣ) x).isPrime
  dsimp only [ex3_35_krasnerQuotientSpectrumOrderIso, x] at hprime
  exact (congrArg (fun I ↦ (krasnerQuotientIdealOrderIso (⊤ : Subgroup ℤˣ) I).IsPrime)
    ((DiscreteHyper.hyperidealOrderIso (R := ℤ)).symm_apply_apply
      (Ideal.span {(p : ℤ)}))).mp hprime

/-- Example `\ref{iii-38}`: For a field `F`, `A = F[X]`, and `G = (F[X])ˣ` (the nonzero constant
polynomials), `F[X] / G` is an integral Krasner hyperdomain, and every irreducible polynomial
`f ∈ F[X]` generates a prime hyperideal `(f) / G` in `F[X] / G`. -/
theorem ex3_38_poly_mod_units (F : Type u) [Field F] :
    IsKrasnerDomain (KrasnerQuotient (⊤ : Subgroup (Polynomial F)ˣ)) ∧
      IrreducibleSpace (Spec (KrasnerQuotient (⊤ : Subgroup (Polynomial F)ˣ))) ∧
      ∀ f : Polynomial F, Irreducible f →
        (krasnerQuotientIdealOrderIso (⊤ : Subgroup (Polynomial F)ˣ)
          (Ideal.span {f})).IsPrime := by
  have hnozd : NoZeroDivisors (KrasnerQuotient (⊤ : Subgroup (Polynomial F)ˣ)) := ⟨by
    intro a b hab
    revert hab
    refine KrasnerQuotient.ind₂ (fun x y hxy ↦ ?_) a b
    change KrasnerQuotient.mk (⊤ : Subgroup (Polynomial F)ˣ) (x * y) = 0 at hxy
    rw [KrasnerQuotient.mk_eq_zero_iff, mul_eq_zero] at hxy
    exact hxy.imp (fun hx ↦ by rw [hx]; rfl) (fun hy ↦ by rw [hy]; rfl)⟩
  have hdom : IsKrasnerDomain (KrasnerQuotient (⊤ : Subgroup (Polynomial F)ˣ)) := ⟨⟩
  refine ⟨hdom, @KrasnerSpectrum.irreducibleSpace_of_isKrasnerDomain _ _ hdom, fun f hf ↦ ?_⟩
  have hf_prime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
  have hspan_prime : (Ideal.span {f}).IsPrime :=
    Ideal.span_singleton_prime hf_prime.ne_zero |>.mpr hf_prime
  let x : Spec (DiscreteHyper (Polynomial F)) :=
    ⟨DiscreteHyper.hyperidealOrderIso (Ideal.span {f}), by
      rw [Hyperideal.isPrime_iff_mem_mul]
      refine ⟨fun htop ↦ hspan_prime.ne_top ?_, fun ⟨a⟩ ⟨b⟩ hab ↦ ?_⟩
      · have h1 : (1 : DiscreteHyper (Polynomial F)) ∈
            DiscreteHyper.hyperidealOrderIso (Ideal.span {f}) := by
          rw [htop]; trivial
        exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
      · exact hspan_prime.mem_or_mem hab⟩
  have hprime := (ex3_35_krasnerQuotientSpectrumOrderIso (⊤ : Subgroup (Polynomial F)ˣ) x).isPrime
  dsimp only [ex3_35_krasnerQuotientSpectrumOrderIso, x] at hprime
  exact (congrArg (fun I ↦ (krasnerQuotientIdealOrderIso (⊤ : Subgroup (Polynomial F)ˣ) I).IsPrime)
    ((DiscreteHyper.hyperidealOrderIso (R := Polynomial F)).symm_apply_apply
      (Ideal.span {f}))).mp hprime

end KrasnerQuotientExamples

end Papers.arxiv_2502_15748
