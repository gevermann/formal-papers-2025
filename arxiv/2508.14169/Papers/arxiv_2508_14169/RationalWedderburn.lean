module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leo Margolis, Taro Sakurai, "Where
   isomorphisms of group algebras fail to lift", arXiv:2508.14169,
   https://arxiv.org/abs/2508.14169v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import TauCeti.RingTheory.Semisimple.RegularIsotypicComponent

import PaperLib.RepresentationTheory.Character.Center
import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
import PaperLib.RepresentationTheory.FDRep.Semisimple
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.Galois
import TauCeti.RepresentationTheory.CharacterTable.IrreducibleClassification
import TauCeti.RepresentationTheory.CharacterTable.Wedderburn
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.RepresentationRing.Injective
import TauCeti.RingTheory.Semisimple.Wedderburn.Blocks

/-!
# Conjugacy Classes of Cyclic Subgroups and Wedderburn Invariants over `ℚ` and `ℂ`

This module formalizes the cyclic-subgroup counting formulas and group-algebra Wedderburn criteria
used in Section 4 of Margolis and Sakurai (`arXiv:2508.14169v1`) to compare complex and rational
group algebras of finite groups under standard Lean axioms:

1. **Conjugacy classes of cyclic subgroups (`CyclicSubgroupConjClasses`)**: quotient of the cyclic
   subgroups of a group `Γ` by the conjugation action of `ConjAct Γ`, equipped with the generator
   projection `mkCyclicConjClass`, transport along multiplicative equivalences, collapse to cyclic
   subgroups on commutative groups, and the finite-group element-sum identity
   `|\mathcal{C}(\Gamma)| = \sum_{g \in \Gamma} [\Gamma : N_\Gamma(\langle g \rangle)]^{-1}
   \varphi(|g|)^{-1}`.
2. **Closed cyclic-subgroup count on `C_{p^n} \times C_{p^m} \times C_{p^\ell}`**: exact rational
   and natural-number formulas for `|\mathcal{C}(C_{p^n} \times C_{p^m} \times C_{p^\ell})|` for
   primes `p` and exponents `n \ge m \ge \ell \ge 0`, proved via element-order summation and three
   telescoping difference equations.
3. **Simple-block count of rational group algebras**: equality between the number of simple
   module isomorphism classes of `\mathbb{Q}[\Gamma]` and `|\mathcal{C}(\Gamma)|` for every finite
   group `\Gamma`, proved by comparing the character span of coset permutation modules
   `\mathbb{Q}[\Gamma / C]` with the simple basis of the representation ring, together with
   invariance of `|\mathcal{C}(\Gamma)|` under ring or `\mathbb{Q}`-algebra isomorphisms
   `\mathbb{Q}[\Gamma_1] \simeq \mathbb{Q}[\Gamma_2]`.
4. **Complex group-algebra isomorphism criterion in abelian-maximal-subgroup case**: if `G_1, G_2`
   are finite groups of equal order and equal derived-quotient order `|G_i / G_i'|`, each admitting
   an abelian normal subgroup of index `2`, then `\mathbb{C}[G_1] \simeq_{\mathbb{C}}
   \mathbb{C}[G_2]`.

## Main declarations

* `Papers.arxiv_2508_14169.CyclicSubgroupConjClasses`,
  `Papers.arxiv_2508_14169.mkCyclicConjClass`,
  `Papers.arxiv_2508_14169.mkCyclicConjClass_surjective`,
  `Papers.arxiv_2508_14169.mkCyclicConjClass_eq_iff`,
  `Papers.arxiv_2508_14169.cyclicSubgroupConjClassesEquivOfMulEquiv`,
  `Papers.arxiv_2508_14169.card_cyclicSubgroupConjClasses_eq_of_mulEquiv`,
  `Papers.arxiv_2508_14169.cyclicSubgroupConjClassesEquivSubtypes`,
  `Papers.arxiv_2508_14169.card_cyclicSubgroupConjClasses_eq_sum`,
  `Papers.arxiv_2508_14169.card_cyclicSubgroupConjClasses_comm_eq_sum`: conjugacy classes of
  cyclic subgroups and the elementwise normalizer-totient sum formulas.
* `Papers.arxiv_2508_14169.AbProd`,
  `Papers.arxiv_2508_14169.card_cyclicSubgroupConjClasses_prod_three_rat`,
  `Papers.arxiv_2508_14169.card_cyclicSubgroupConjClasses_prod_three`: closed rational and
  natural-number formulas for `|\mathcal{C}(C_{p^n} \times C_{p^m} \times C_{p^\ell})|`.
* `Papers.arxiv_2508_14169.natCard_simpleSubmoduleClasses_rat_eq_card_cyclicSubgroupConjClasses`,
  `Papers.arxiv_2508_14169.card_cyclicSubgroupConjClasses_eq_of_rat_ringEquiv`,
  `Papers.arxiv_2508_14169.card_cyclicSubgroupConjClasses_eq_of_rat_algEquiv`: equality between
  the number of Wedderburn components of `\mathbb{Q}[\Gamma]` and `|\mathcal{C}(\Gamma)|`, and
  isomorphism invariance.
* `Papers.arxiv_2508_14169.exists_complex_wedderburn_of_abelian_index_two`,
  `Papers.arxiv_2508_14169.nonempty_complex_algEquiv_of_abelian_index_two`: Wedderburn
  decomposition and complex algebra isomorphism criterion for finite groups with an abelian normal
  subgroup of index `2`.

## Source correspondence

* `mod4.tex` (Section 4, lines 1070–1075):
  `CyclicSubgroupConjClasses`, `mkCyclicConjClass`, `card_cyclicSubgroupConjClasses_eq_sum`,
  `card_cyclicSubgroupConjClasses_comm_eq_sum`, `card_cyclicSubgroupConjClasses_eq_of_mulEquiv`.
* `mod4.tex` (`\label{lem:count}`, lines 1078–1136):
  `AbProd`, `card_cyclicSubgroupConjClasses_prod_three_rat`,
  `card_cyclicSubgroupConjClasses_prod_three`.
* `mod4.tex` (`\label{prop:unit}` proof, lines 1355–1373):
  `natCard_simpleSubmoduleClasses_rat_eq_card_cyclicSubgroupConjClasses`,
  `card_cyclicSubgroupConjClasses_eq_of_rat_ringEquiv`,
  `card_cyclicSubgroupConjClasses_eq_of_rat_algEquiv`,
  `exists_complex_wedderburn_of_abelian_index_two`,
  `nonempty_complex_algEquiv_of_abelian_index_two`.

## Formalization Notes

None.
-/

public section

open CategoryTheory
open scoped BigOperators Pointwise

namespace Papers.arxiv_2508_14169

/-! ### 1. Conjugacy Classes of Cyclic Subgroups and the Element-Sum Formula -/

section CyclicSubgroups

private lemma isCyclic_map_monoidHom {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (K : Subgroup G₁) (hK : IsCyclic K) : IsCyclic (K.map f) := by
  obtain ⟨⟨g, hg⟩, hgen⟩ := hK.exists_generator
  refine ⟨⟨⟨f g, Subgroup.mem_map_of_mem f hg⟩, ?_⟩⟩
  rintro ⟨y, x, hx, rfl⟩
  obtain ⟨k, hk⟩ := hgen ⟨x, hx⟩
  refine ⟨k, Subtype.ext ?_⟩
  have hval : (g : G₁) ^ k = x := by simpa [Subtype.ext_iff] using hk
  simp [← map_zpow, hval]

/-- Conjugation action of `ConjAct Γ` on the subtype `{ K : Subgroup Γ // IsCyclic K }` of cyclic
subgroups of `Γ`, sending `K` under `g : ConjAct Γ` to `K.map (MulAut.conj (ofConjAct g))`. -/
scoped instance instMulActionConjActCyclicSubgroup {Γ : Type*} [Group Γ] :
    MulAction (ConjAct Γ) { K : Subgroup Γ // IsCyclic K } where
  smul g K :=
    ⟨K.1.map (MulAut.conj (ConjAct.ofConjAct g)).toMonoidHom, by
      let f : Γ →* Γ := (MulAut.conj (ConjAct.ofConjAct g)).toMonoidHom
      obtain ⟨⟨x, hx⟩, hgen⟩ := K.2.exists_generator
      refine ⟨⟨⟨f x, Subgroup.mem_map_of_mem f hx⟩, ?_⟩⟩
      rintro ⟨y, z, hz, rfl⟩
      obtain ⟨k, hk⟩ := hgen ⟨z, hz⟩
      refine ⟨k, Subtype.ext ?_⟩
      have hval : (x : Γ) ^ k = z := by simpa [Subtype.ext_iff] using hk
      rw [Subgroup.coe_zpow, ← map_zpow, hval]⟩
  one_smul K := Subtype.ext <| by
    change K.1.map (MulAut.conj (1 : Γ)).toMonoidHom = K.1
    ext x
    simp
  mul_smul g₁ g₂ K := Subtype.ext <| by
    change K.1.map (MulAut.conj (ConjAct.ofConjAct g₁ * ConjAct.ofConjAct g₂)).toMonoidHom =
      (K.1.map (MulAut.conj (ConjAct.ofConjAct g₂)).toMonoidHom).map
        (MulAut.conj (ConjAct.ofConjAct g₁)).toMonoidHom
    rw [Subgroup.map_map, map_mul]
    rfl

private lemma coe_conjAct_smul_cyclicSubgroup {Γ : Type*} [Group Γ]
    (g : ConjAct Γ) (K : { K : Subgroup Γ // IsCyclic K }) :
    (g • K).1 = K.1.map (MulAut.conj (ConjAct.ofConjAct g)).toMonoidHom :=
  rfl

/-- The type of conjugacy classes of cyclic subgroups of a group `Γ`, defined as the orbit quotient
of `{ K : Subgroup Γ // IsCyclic K }` under conjugation by `ConjAct Γ`. -/
def CyclicSubgroupConjClasses (Γ : Type*) [Group Γ] : Type _ :=
  MulAction.orbitRel.Quotient (ConjAct Γ) { K : Subgroup Γ // IsCyclic K }

/-- The conjugacy class of the cyclic subgroup `Subgroup.zpowers g` generated by `g : Γ`. -/
def mkCyclicConjClass {Γ : Type*} [Group Γ] (g : Γ) : CyclicSubgroupConjClasses Γ :=
  Quotient.mk'' ⟨Subgroup.zpowers g, inferInstance⟩

private lemma exists_zpowers_eq_of_isCyclic {Γ : Type*} [Group Γ]
    (K : Subgroup Γ) (hK : IsCyclic K) : ∃ g : Γ, Subgroup.zpowers g = K := by
  obtain ⟨⟨g, hg⟩, hgen⟩ := hK.exists_generator
  refine ⟨g, le_antisymm (Subgroup.zpowers_le.mpr hg) fun y hy ↦ ?_⟩
  obtain ⟨k, hk⟩ := hgen ⟨y, hy⟩
  exact ⟨k, by simpa [Subtype.ext_iff] using hk⟩

/-- Every conjugacy class of cyclic subgroups is represented by `Subgroup.zpowers g` for some
element `g : Γ`. -/
theorem mkCyclicConjClass_surjective {Γ : Type*} [Group Γ] :
    Function.Surjective (mkCyclicConjClass (Γ := Γ)) := by
  intro c
  refine Quotient.inductionOn' c fun K ↦ ?_
  obtain ⟨g, hg⟩ := exists_zpowers_eq_of_isCyclic K.1 K.2
  refine ⟨g, ?_⟩
  change (Quotient.mk'' (⟨Subgroup.zpowers g, inferInstance⟩ : { K : Subgroup Γ // IsCyclic K }) :
    CyclicSubgroupConjClasses Γ) = Quotient.mk'' K
  congr 1
  exact Subtype.ext hg

/-- A finite group has finitely many conjugacy classes of cyclic subgroups. -/
instance instFiniteCyclicSubgroupConjClasses {Γ : Type*} [Group Γ] [Finite Γ] :
    Finite (CyclicSubgroupConjClasses Γ) :=
  Finite.of_surjective mkCyclicConjClass mkCyclicConjClass_surjective

/-- Two elements `g, h : Γ` define the same cyclic-subgroup conjugacy class if and only if
`Subgroup.zpowers g` is conjugate to `Subgroup.zpowers h` via `MulAut.conj x` for some `x : Γ`. -/
theorem mkCyclicConjClass_eq_iff {Γ : Type*} [Group Γ] {g h : Γ} :
    mkCyclicConjClass g = mkCyclicConjClass h ↔
      ∃ x : Γ, (Subgroup.zpowers g).map (MulAut.conj x : Γ →* Γ) = Subgroup.zpowers h := by
  change (Quotient.mk'' _ : MulAction.orbitRel.Quotient (ConjAct Γ) _) = Quotient.mk'' _ ↔ _
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(ConjAct.ofConjAct c)⁻¹, ?_⟩
    have hc' : (Subgroup.zpowers h).map (MulAut.conj (ConjAct.ofConjAct c)).toMonoidHom =
        Subgroup.zpowers g := congrArg Subtype.val hc
    rw [← hc', Subgroup.map_map]
    have hid : ((MulAut.conj (ConjAct.ofConjAct c)⁻¹ : Γ →* Γ).comp
        (MulAut.conj (ConjAct.ofConjAct c)).toMonoidHom) = MonoidHom.id Γ := by
      ext y
      simp [MulAut.conj_apply, mul_assoc]
    change (Subgroup.zpowers h).map ((MulAut.conj (ConjAct.ofConjAct c)⁻¹ : Γ →* Γ).comp
      (MulAut.conj (ConjAct.ofConjAct c)).toMonoidHom) = Subgroup.zpowers h
    rw [hid, Subgroup.map_id]
  · rintro ⟨x, hx⟩
    refine ⟨ConjAct.toConjAct x⁻¹, Subtype.ext ?_⟩
    change (Subgroup.zpowers h).map (MulAut.conj x⁻¹).toMonoidHom = Subgroup.zpowers g
    rw [← hx, Subgroup.map_map]
    have hid : ((MulAut.conj x⁻¹).toMonoidHom.comp (MulAut.conj x : Γ →* Γ)) = MonoidHom.id Γ := by
      ext y
      simp [MulAut.conj_apply, mul_assoc]
    rw [hid, Subgroup.map_id]

/-- A group isomorphism `e : Γ₁ ≃* Γ₂` induces a bijection between the conjugacy classes of cyclic
subgroups of `Γ₁` and `Γ₂`. -/
def cyclicSubgroupConjClassesEquivOfMulEquiv {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    (e : Γ₁ ≃* Γ₂) : CyclicSubgroupConjClasses Γ₁ ≃ CyclicSubgroupConjClasses Γ₂ where
  toFun := Quotient.lift
    (fun K ↦ (Quotient.mk'' ⟨K.1.map e.toMonoidHom, isCyclic_map_monoidHom e.toMonoidHom K.1 K.2⟩ :
      CyclicSubgroupConjClasses Γ₂))
    fun K₁ K₂ h ↦ by
      change MulAction.orbitRel (ConjAct Γ₁) _ K₁ K₂ at h
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h
      obtain ⟨c, rfl⟩ := h
      apply Quotient.sound'
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      refine ⟨ConjAct.toConjAct (e (ConjAct.ofConjAct c)), Subtype.ext ?_⟩
      change (K₂.1.map e.toMonoidHom).map (MulAut.conj (e (ConjAct.ofConjAct c))).toMonoidHom =
        (K₂.1.map (MulAut.conj (ConjAct.ofConjAct c)).toMonoidHom).map e.toMonoidHom
      rw [Subgroup.map_map, Subgroup.map_map]
      congr 1
      ext y
      simp [MulAut.conj_apply]
  invFun := Quotient.lift
    (fun K ↦ (Quotient.mk''
      ⟨K.1.map e.symm.toMonoidHom, isCyclic_map_monoidHom e.symm.toMonoidHom K.1 K.2⟩ :
      CyclicSubgroupConjClasses Γ₁))
    fun K₁ K₂ h ↦ by
      change MulAction.orbitRel (ConjAct Γ₂) _ K₁ K₂ at h
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h
      obtain ⟨c, rfl⟩ := h
      apply Quotient.sound'
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      refine ⟨ConjAct.toConjAct (e.symm (ConjAct.ofConjAct c)), Subtype.ext ?_⟩
      change (K₂.1.map e.symm.toMonoidHom).map
        (MulAut.conj (e.symm (ConjAct.ofConjAct c))).toMonoidHom =
        (K₂.1.map (MulAut.conj (ConjAct.ofConjAct c)).toMonoidHom).map e.symm.toMonoidHom
      rw [Subgroup.map_map, Subgroup.map_map]
      congr 1
      ext y
      simp [MulAut.conj_apply]
  left_inv c := Quotient.inductionOn' c fun K ↦ by
    change (Quotient.mk'' (⟨(K.1.map e.toMonoidHom).map e.symm.toMonoidHom, _⟩ :
      { K : Subgroup Γ₁ // IsCyclic K }) : CyclicSubgroupConjClasses Γ₁) = Quotient.mk'' K
    congr 1
    apply Subtype.ext
    change (K.1.map e.toMonoidHom).map e.symm.toMonoidHom = K.1
    rw [Subgroup.map_map]
    simp
  right_inv c := Quotient.inductionOn' c fun K ↦ by
    change (Quotient.mk'' (⟨(K.1.map e.symm.toMonoidHom).map e.toMonoidHom, _⟩ :
      { K : Subgroup Γ₂ // IsCyclic K }) : CyclicSubgroupConjClasses Γ₂) = Quotient.mk'' K
    congr 1
    apply Subtype.ext
    change (K.1.map e.symm.toMonoidHom).map e.toMonoidHom = K.1
    rw [Subgroup.map_map]
    simp

@[simp, grind =]
theorem cyclicSubgroupConjClassesEquivOfMulEquiv_mk {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    (e : Γ₁ ≃* Γ₂) (g : Γ₁) :
    cyclicSubgroupConjClassesEquivOfMulEquiv e (mkCyclicConjClass g) =
      mkCyclicConjClass (e g) := by
  change (Quotient.mk'' (⟨(Subgroup.zpowers g).map e.toMonoidHom, _⟩ :
    { K : Subgroup Γ₂ // IsCyclic K }) : CyclicSubgroupConjClasses Γ₂) =
    Quotient.mk'' (⟨Subgroup.zpowers (e g), _⟩ : { K : Subgroup Γ₂ // IsCyclic K })
  congr 1
  exact Subtype.ext (MonoidHom.map_zpowers e.toMonoidHom g)

@[simp, grind =]
theorem cyclicSubgroupConjClassesEquivOfMulEquiv_symm_mk {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    (e : Γ₁ ≃* Γ₂) (g : Γ₂) :
    (cyclicSubgroupConjClassesEquivOfMulEquiv e).symm (mkCyclicConjClass g) =
      mkCyclicConjClass (e.symm g) :=
  cyclicSubgroupConjClassesEquivOfMulEquiv_mk e.symm g

/-- Isomorphic groups have the same number of conjugacy classes of cyclic subgroups. -/
theorem card_cyclicSubgroupConjClasses_eq_of_mulEquiv {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    (e : Γ₁ ≃* Γ₂) :
    Nat.card (CyclicSubgroupConjClasses Γ₁) = Nat.card (CyclicSubgroupConjClasses Γ₂) :=
  Nat.card_congr (cyclicSubgroupConjClassesEquivOfMulEquiv e)

/-- In a commutative group `A`, conjugation acts trivially on subgroups, so conjugacy classes of
cyclic subgroups identify canonically with cyclic subgroups `{ K : Subgroup A // IsCyclic K }`. -/
def cyclicSubgroupConjClassesEquivSubtypes (A : Type*) [CommGroup A] :
    CyclicSubgroupConjClasses A ≃ { K : Subgroup A // IsCyclic K } where
  toFun := Quotient.lift id fun K₁ K₂ h ↦ by
    change MulAction.orbitRel (ConjAct A) _ K₁ K₂ at h
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h
    obtain ⟨c, rfl⟩ := h
    apply Subtype.ext
    change (c • K₂).1 = K₂.1
    rw [coe_conjAct_smul_cyclicSubgroup]
    have hid : (MulAut.conj (ConjAct.ofConjAct c)).toMonoidHom = MonoidHom.id A := by
      ext x
      simp [MulAut.conj_apply, mul_comm]
    rw [hid, Subgroup.map_id]
  invFun K := Quotient.mk'' K
  left_inv c := Quotient.inductionOn' c fun _ ↦ rfl
  right_inv _ := rfl

@[simp, grind =]
theorem cyclicSubgroupConjClassesEquivSubtypes_mk {A : Type*} [CommGroup A] (a : A) :
    cyclicSubgroupConjClassesEquivSubtypes A (mkCyclicConjClass a) =
      ⟨Subgroup.zpowers a, inferInstance⟩ := by
  rfl

private lemma card_generators_eq_totient {Γ : Type*} [Group Γ] [Fintype Γ]
    (K : { K : Subgroup Γ // IsCyclic K }) [Fintype K.1]
    [DecidablePred fun g : Γ ↦ Subgroup.zpowers g = K.1] :
    (Finset.univ.filter fun g : Γ ↦ Subgroup.zpowers g = K.1).card =
      Nat.totient (Fintype.card K.1) := by
  have : IsCyclic K.1 := K.2
  have hbij : (Finset.univ.filter fun a : K.1 ↦ orderOf a = Fintype.card K.1).card =
      (Finset.univ.filter fun g : Γ ↦ Subgroup.zpowers g = K.1).card := by
    refine Finset.card_bij (fun a _ ↦ (a : Γ)) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hle : Subgroup.zpowers (a : Γ) ≤ K.1 := Subgroup.zpowers_le.mpr a.2
      have hcard : Nat.card (Subgroup.zpowers (a : Γ)) = Nat.card K.1 := by
        rw [Nat.card_zpowers, Subgroup.orderOf_coe, ha.2, Nat.card_eq_fintype_card]
      exact Subgroup.eq_of_le_of_card_ge hle hcard.ge
    · intro a₁ _ a₂ _ h
      exact Subtype.ext h
    · intro g hg
      rw [Finset.mem_filter] at hg
      have hgK : g ∈ K.1 := hg.2 ▸ Subgroup.mem_zpowers g
      refine ⟨⟨g, hgK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [← Subgroup.orderOf_coe (⟨g, hgK⟩ : K.1), ← Nat.card_zpowers, hg.2,
        Nat.card_eq_fintype_card]
  rw [← hbij]
  exact IsCyclic.card_orderOf_eq_totient dvd_rfl

private lemma stabilizer_cyclicSubgroup_index {Γ : Type*} [Group Γ]
    (K : { K : Subgroup Γ // IsCyclic K }) :
    (MulAction.stabilizer (ConjAct Γ) K).index = (Subgroup.normalizer (K.1 : Set Γ)).index := by
  have hcomap : (MulAction.stabilizer (ConjAct Γ) K).comap ConjAct.toConjAct.toMonoidHom =
      Subgroup.normalizer (K.1 : Set Γ) := by
    ext x
    change ConjAct.toConjAct x ∈ MulAction.stabilizer (ConjAct Γ) K ↔
      x ∈ Subgroup.normalizer (K.1 : Set Γ)
    rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff, coe_conjAct_smul_cyclicSubgroup,
      ConjAct.ofConjAct_toConjAct, ← Subgroup.conjAct_pointwise_smul_iff]
    rfl
  rw [← hcomap]
  exact (Subgroup.index_comap_of_surjective _ ConjAct.toConjAct.surjective).symm

private lemma normalizer_conj_index {Γ : Type*} [Group Γ] (K : Subgroup Γ) (x : Γ) :
    (Subgroup.normalizer ((K.map (MulAut.conj x).toMonoidHom : Subgroup Γ) : Set Γ)).index =
      (Subgroup.normalizer (K : Set Γ)).index := by
  have hmap : Subgroup.normalizer ((K.map (MulAut.conj x).toMonoidHom : Subgroup Γ) : Set Γ) =
      (Subgroup.normalizer (K : Set Γ)).map (MulAut.conj x).toMonoidHom := by
    ext y
    rw [← Subgroup.conjAct_pointwise_smul_iff, Subgroup.mem_map_equiv, MulAut.conj_symm_apply,
      ← Subgroup.conjAct_pointwise_smul_iff]
    change (K.map (MulAut.conj x).toMonoidHom).map (MulAut.conj y).toMonoidHom =
        K.map (MulAut.conj x).toMonoidHom ↔
      K.map (MulAut.conj (x⁻¹ * y * x)).toMonoidHom = K
    rw [Subgroup.map_map]
    constructor <;> intro h
    · have h' := congrArg (Subgroup.map (MulAut.conj x⁻¹).toMonoidHom) h
      rw [Subgroup.map_map, Subgroup.map_map] at h'
      have h1 : (MulAut.conj x⁻¹).toMonoidHom.comp
          ((MulAut.conj y).toMonoidHom.comp (MulAut.conj x).toMonoidHom) =
          (MulAut.conj (x⁻¹ * y * x)).toMonoidHom := by
        ext z; simp [MulAut.conj_apply, mul_assoc]
      have h2 : (MulAut.conj x⁻¹).toMonoidHom.comp (MulAut.conj x).toMonoidHom =
          MonoidHom.id Γ := by
        ext z; simp [MulAut.conj_apply, mul_assoc]
      rwa [h1, h2, Subgroup.map_id] at h'
    · have h' := congrArg (Subgroup.map (MulAut.conj x).toMonoidHom) h
      rw [Subgroup.map_map] at h'
      have h1 : (MulAut.conj x).toMonoidHom.comp (MulAut.conj (x⁻¹ * y * x)).toMonoidHom =
          (MulAut.conj y).toMonoidHom.comp (MulAut.conj x).toMonoidHom := by
        ext z; simp [MulAut.conj_apply, mul_assoc]
      rwa [h1] at h'
  rw [hmap]
  exact Subgroup.index_map_equiv _ (MulAut.conj x)

/-- For a finite group `Γ`, the number of conjugacy classes of cyclic subgroups equals
`∑ g : Γ, (1 / [Γ : N_Γ(⟨g⟩)]) * (1 / φ(|g|))`. -/
theorem card_cyclicSubgroupConjClasses_eq_sum {Γ : Type*} [Group Γ] [Fintype Γ] :
    (Nat.card (CyclicSubgroupConjClasses Γ) : ℚ) =
      ∑ g : Γ,
        (1 / ((Subgroup.normalizer (Subgroup.zpowers g : Set Γ)).index : ℚ)) *
          (1 / (Nat.totient (orderOf g) : ℚ)) := by
  classical
  let _ : Fintype { K : Subgroup Γ // IsCyclic K } := Fintype.ofFinite _
  let _ : Fintype (CyclicSubgroupConjClasses Γ) := Fintype.ofFinite _
  set term : Γ → ℚ := fun g ↦
    (1 / ((Subgroup.normalizer (Subgroup.zpowers g : Set Γ)).index : ℚ)) *
      (1 / (Nat.totient (orderOf g) : ℚ))
  -- Step 1: fiber over cyclic subgroups `{ K : Subgroup Γ // IsCyclic K }`.
  have hstep1 : ∑ g : Γ, term g =
      ∑ K : { K : Subgroup Γ // IsCyclic K },
        (1 / ((Subgroup.normalizer (K.1 : Set Γ)).index : ℚ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun g : Γ ↦ (⟨Subgroup.zpowers g, inferInstance⟩ : { K : Subgroup Γ // IsCyclic K }))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    let _ : Fintype K.1 := Fintype.ofFinite K.1
    have hcongr : Finset.univ.filter
        (fun g : Γ ↦
          (⟨Subgroup.zpowers g, inferInstance⟩ : { K : Subgroup Γ // IsCyclic K }) = K) =
        Finset.univ.filter (fun g : Γ ↦ Subgroup.zpowers g = K.1) :=
      Finset.filter_congr fun g _ ↦ Subtype.ext_iff
    rw [hcongr]
    have hval : ∀ g ∈ Finset.univ.filter (fun g : Γ ↦ Subgroup.zpowers g = K.1),
        term g = (1 / ((Subgroup.normalizer (K.1 : Set Γ)).index : ℚ)) *
          (1 / (Nat.totient (Fintype.card K.1) : ℚ)) := by
      intro g hg
      rw [Finset.mem_filter] at hg
      have hord : orderOf g = Fintype.card K.1 := by
        rw [← Nat.card_zpowers, hg.2, Nat.card_eq_fintype_card]
      simp only [term, hg.2, hord]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, card_generators_eq_totient K, nsmul_eq_mul,
      ← mul_assoc]
    have htot_ne : (Nat.totient (Fintype.card K.1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr Fintype.card_pos).ne'
    field_simp [htot_ne]
  -- Step 2: fiber over conjugacy orbits `CyclicSubgroupConjClasses Γ`.
  rw [hstep1, ← Finset.sum_fiberwise_of_maps_to
    (g := (Quotient.mk'' : { K : Subgroup Γ // IsCyclic K } → CyclicSubgroupConjClasses Γ))
    (fun _ _ ↦ Finset.mem_univ _)]
  symm
  refine (Finset.sum_congr (g := fun _ ↦ (1 : ℚ)) rfl fun c _ ↦ ?_).trans ?_
  · refine Quotient.inductionOn' c fun K₀ ↦ ?_
    have horb : Finset.univ.filter
        (fun K : { K : Subgroup Γ // IsCyclic K } ↦
          (Quotient.mk'' K : CyclicSubgroupConjClasses Γ) = Quotient.mk'' K₀) =
        Finset.univ.filter (fun K ↦ K ∈ MulAction.orbit (ConjAct Γ) K₀) :=
      Finset.filter_congr fun K _ ↦ by simp [Quotient.eq'', MulAction.orbitRel_apply]
    rw [horb]
    have hval : ∀ K ∈ Finset.univ.filter (fun K ↦ K ∈ MulAction.orbit (ConjAct Γ) K₀),
        (1 / ((Subgroup.normalizer (K.1 : Set Γ)).index : ℚ)) =
          1 / ((Subgroup.normalizer (K₀.1 : Set Γ)).index : ℚ) := by
      intro K hK
      rw [Finset.mem_filter] at hK
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hK.2
      rw [coe_conjAct_smul_cyclicSubgroup, normalizer_conj_index]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun K ↦ K ∈ MulAction.orbit (ConjAct Γ) K₀)).card =
        (Subgroup.normalizer (K₀.1 : Set Γ)).index := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      have heqv : { K // K ∈ Finset.univ.filter (fun K ↦ K ∈ MulAction.orbit (ConjAct Γ) K₀) } ≃
          MulAction.orbit (ConjAct Γ) K₀ :=
        Equiv.subtypeEquivRight fun K ↦ by simp
      rw [Nat.card_congr heqv,
        Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct Γ) K₀),
        ← Subgroup.index_eq_card, stabilizer_cyclicSubgroup_index]
    rw [hcard]
    have hidx_ne : ((Subgroup.normalizer (K₀.1 : Set Γ)).index : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
    field_simp [hidx_ne]
  · rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one]
    rfl

end CyclicSubgroups

/-! ### 2. Closed Cyclic-Subgroup Formula on `C_{p^n} × C_{p^m} × C_{p^ℓ}` -/

section AbelianPrimePowerProduct

/-- The three-factor finite abelian `p`-group
`C_{p^n} × C_{p^m} × C_{p^ℓ} = Multiplicative (ZMod (p^n)) × Multiplicative (ZMod (p^m)) ×
Multiplicative (ZMod (p^ℓ))`. -/
abbrev AbProd (p n m ℓ : ℕ) : Type :=
  Multiplicative (ZMod (p ^ n)) × Multiplicative (ZMod (p ^ m)) × Multiplicative (ZMod (p ^ ℓ))

/-- For any finite group `A` with commutative multiplication (`[IsMulCommutative A]`), every
subgroup is normal, so the number of cyclic subgroups equals `∑ a : A, 1 / φ(|a|)`. -/
theorem card_cyclicSubgroupConjClasses_comm_eq_sum {A : Type*} [Group A] [IsMulCommutative A]
    [Fintype A] :
    (Nat.card (CyclicSubgroupConjClasses A) : ℚ) =
      ∑ a : A, 1 / (Nat.totient (orderOf a) : ℚ) := by
  rw [card_cyclicSubgroupConjClasses_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hnorm : Subgroup.normalizer (Subgroup.zpowers a : Set A) = ⊤ := by
    rw [eq_top_iff]
    intro x _ y
    rw [mul_comm' x y, mul_inv_cancel_right]
  simp [hnorm]

private lemma sum_orderOf_zmod_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) [NeZero (p ^ a)]
    (f : ℕ → ℚ) :
    (∑ x : Multiplicative (ZMod (p ^ a)), f (orderOf x)) =
      ∑ i ∈ Finset.range (a + 1), (Nat.totient (p ^ i) : ℚ) * f (p ^ i) := by
  classical
  have hcard : Fintype.card (Multiplicative (ZMod (p ^ a))) = p ^ a := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have hexp : ∀ x : Multiplicative (ZMod (p ^ a)),
      orderOf x = p ^ Nat.log p (orderOf x) ∧ Nat.log p (orderOf x) ≤ a := by
    intro x
    have hdvd : orderOf x ∣ p ^ a := orderOf_dvd_card.trans (dvd_of_eq hcard)
    obtain ⟨i, hi, hord⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    rw [hord, Nat.log_pow hp.one_lt]
    exact ⟨rfl, hi⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ Nat.log p (orderOf x))
    (fun x _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hexp x).2))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfib : Finset.univ.filter
      (fun x : Multiplicative (ZMod (p ^ a)) ↦ Nat.log p (orderOf x) = i) =
      Finset.univ.filter (fun x ↦ orderOf x = p ^ i) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h ▸ (hexp x).1, fun h ↦ by rw [h, Nat.log_pow hp.one_lt]⟩
  rw [hfib, Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
    Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hdvd_card : p ^ i ∣ Fintype.card (Multiplicative (ZMod (p ^ a))) :=
    (pow_dvd_pow p hia).trans (dvd_of_eq hcard.symm)
  exact_mod_cast IsCyclic.card_orderOf_eq_totient hdvd_card

private lemma lcm_prime_pow (p i j : ℕ) :
    Nat.lcm (p ^ i) (p ^ j) = p ^ max i j := by
  rcases le_total i j with hij | hji
  · rw [max_eq_right hij, Nat.lcm_eq_right (pow_dvd_pow p hij)]
  · rw [max_eq_left hji, Nat.lcm_eq_left (pow_dvd_pow p hji)]

private def tothSum (p n m ℓ : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (ℓ + 1),
    (Nat.totient (p ^ i) : ℚ) * (Nat.totient (p ^ j) : ℚ) * (Nat.totient (p ^ k) : ℚ) /
      (Nat.totient (p ^ max i (max j k)) : ℚ)

private lemma card_abProd_eq_tothSum {p : ℕ} (hp : p.Prime) (n m ℓ : ℕ) :
    (Nat.card (CyclicSubgroupConjClasses (AbProd p n m ℓ)) : ℚ) = tothSum p n m ℓ := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ ℓ) := ⟨pow_ne_zero ℓ hp.ne_zero⟩
  rw [card_cyclicSubgroupConjClasses_comm_eq_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Prod.orderOf_mk]
  rw [sum_orderOf_zmod_prime_pow hp n (fun d₁ ↦
    ∑ y : Multiplicative (ZMod (p ^ m)), ∑ z : Multiplicative (ZMod (p ^ ℓ)),
      1 / (Nat.totient (d₁.lcm ((orderOf y).lcm (orderOf z))) : ℚ))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_orderOf_zmod_prime_pow hp m (fun d₂ ↦
    ∑ z : Multiplicative (ZMod (p ^ ℓ)),
      1 / (Nat.totient ((p ^ i).lcm (d₂.lcm (orderOf z))) : ℚ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_orderOf_zmod_prime_pow hp ℓ (fun d₃ ↦
    1 / (Nat.totient ((p ^ i).lcm ((p ^ j).lcm d₃)) : ℚ)), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lcm_prime_pow p j k, lcm_prime_pow p i (max j k)]
  ring

private lemma sum_totient_prime_pow_rat {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (∑ i ∈ Finset.range (a + 1), (Nat.totient (p ^ i) : ℚ)) = (p : ℚ) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, Nat.totient_prime_pow hp (Nat.succ_pos a),
      Nat.succ_sub_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.pos]
    ring

private lemma totient_prime_pow_ne_zero {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (Nat.totient (p ^ a) : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (pow_pos hp.pos a)).ne'

private lemma tothSum_diff_first {p : ℕ} (hp : p.Prime) {n m ℓ : ℕ}
    (hℓm : ℓ ≤ m) (hmn : m ≤ n) :
    tothSum p (n + 1) m ℓ = tothSum p n m ℓ + (p : ℚ) ^ (m + ℓ) := by
  simp only [tothSum]
  rw [Finset.sum_range_succ]
  congr 1
  have hslice : (∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (ℓ + 1),
      (Nat.totient (p ^ (n + 1)) : ℚ) * (Nat.totient (p ^ j) : ℚ) *
        (Nat.totient (p ^ k) : ℚ) / (Nat.totient (p ^ max (n + 1) (max j k)) : ℚ)) =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (ℓ + 1),
        (Nat.totient (p ^ j) : ℚ) * (Nat.totient (p ^ k) : ℚ) := by
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    have hj' : j ≤ n + 1 := by
      have := Finset.mem_range.mp hj; omega
    have hk' : k ≤ n + 1 := by
      have := Finset.mem_range.mp hk; omega
    have hmax : max (n + 1) (max j k) = n + 1 := max_eq_left (max_le hj' hk')
    rw [hmax]
    have hne := totient_prime_pow_ne_zero hp (n + 1)
    field_simp [hne]
  rw [hslice, ← Finset.sum_mul_sum, sum_totient_prime_pow_rat hp m,
    sum_totient_prime_pow_rat hp ℓ, pow_add]

private lemma tothSum_step_first {p : ℕ} (hp : p.Prime) {n m ℓ : ℕ}
    (hℓm : ℓ ≤ m) (hmn : m ≤ n) :
    tothSum p n m ℓ = ((n - m : ℕ) : ℚ) * (p : ℚ) ^ (m + ℓ) + tothSum p m m ℓ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, tothSum_diff_first hp hℓm (Nat.le_add_right m d),
      ih (Nat.le_add_right m d), Nat.cast_add, Nat.cast_one]
    ring

private lemma tothSum_diff_second {p : ℕ} (hp : p.Prime) {m ℓ : ℕ} (hℓm : ℓ ≤ m) :
    tothSum p (m + 1) (m + 1) ℓ =
      tothSum p m m ℓ + ((p : ℚ) ^ (m + ℓ + 1) + (p : ℚ) ^ (m + ℓ)) := by
  simp only [tothSum]
  rw [Finset.sum_range_succ]
  have h1 : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1 + 1),
      ∑ k ∈ Finset.range (ℓ + 1),
        (Nat.totient (p ^ i) : ℚ) * (Nat.totient (p ^ j) : ℚ) *
          (Nat.totient (p ^ k) : ℚ) / (Nat.totient (p ^ max i (max j k)) : ℚ)) =
      (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        ∑ k ∈ Finset.range (ℓ + 1),
          (Nat.totient (p ^ i) : ℚ) * (Nat.totient (p ^ j) : ℚ) *
            (Nat.totient (p ^ k) : ℚ) / (Nat.totient (p ^ max i (max j k)) : ℚ)) +
      (p : ℚ) ^ (m + ℓ) := by
    simp_rw [Finset.sum_range_succ (n := m + 1), Finset.sum_add_distrib]
    congr 1
    have hjslice : (∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (ℓ + 1),
        (Nat.totient (p ^ i) : ℚ) * (Nat.totient (p ^ (m + 1)) : ℚ) *
          (Nat.totient (p ^ k) : ℚ) / (Nat.totient (p ^ max i (max (m + 1) k)) : ℚ)) =
        ∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (ℓ + 1),
          (Nat.totient (p ^ i) : ℚ) * (Nat.totient (p ^ k) : ℚ) := by
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      have hi' : i ≤ m + 1 := Nat.le_of_lt (Finset.mem_range.mp hi)
      have hk' : k ≤ m + 1 := by have := Finset.mem_range.mp hk; omega
      have hmax : max i (max (m + 1) k) = m + 1 := by
        rw [max_eq_left hk', max_eq_right hi']
      rw [hmax]
      have hne := totient_prime_pow_ne_zero hp (m + 1)
      field_simp [hne]
    rw [hjslice, ← Finset.sum_mul_sum, sum_totient_prime_pow_rat hp m,
      sum_totient_prime_pow_rat hp ℓ, pow_add]
  have h2 : (∑ j ∈ Finset.range (m + 1 + 1), ∑ k ∈ Finset.range (ℓ + 1),
      (Nat.totient (p ^ (m + 1)) : ℚ) * (Nat.totient (p ^ j) : ℚ) *
        (Nat.totient (p ^ k) : ℚ) / (Nat.totient (p ^ max (m + 1) (max j k)) : ℚ)) =
      (p : ℚ) ^ (m + ℓ + 1) := by
    have hislice : (∑ j ∈ Finset.range (m + 1 + 1), ∑ k ∈ Finset.range (ℓ + 1),
        (Nat.totient (p ^ (m + 1)) : ℚ) * (Nat.totient (p ^ j) : ℚ) *
          (Nat.totient (p ^ k) : ℚ) / (Nat.totient (p ^ max (m + 1) (max j k)) : ℚ)) =
        ∑ j ∈ Finset.range (m + 1 + 1), ∑ k ∈ Finset.range (ℓ + 1),
          (Nat.totient (p ^ j) : ℚ) * (Nat.totient (p ^ k) : ℚ) := by
      refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      have hj' : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hk' : k ≤ m + 1 := by have := Finset.mem_range.mp hk; omega
      have hmax : max (m + 1) (max j k) = m + 1 := max_eq_left (max_le hj' hk')
      rw [hmax]
      have hne := totient_prime_pow_ne_zero hp (m + 1)
      field_simp [hne]
    rw [hislice, ← Finset.sum_mul_sum, sum_totient_prime_pow_rat hp (m + 1),
      sum_totient_prime_pow_rat hp ℓ, ← pow_add]
    ring_nf
  rw [h1, h2]
  ring

private lemma geom_sum_rat {b : ℚ} (hb : b ≠ 1) (d : ℕ) :
    (∑ r ∈ Finset.range d, b ^ r) = (b ^ d - 1) / (b - 1) := by
  have hb' : b - 1 ≠ 0 := sub_ne_zero.mpr hb
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp [hb']
    ring

private lemma tothSum_step_second {p : ℕ} (hp : p.Prime) {m ℓ : ℕ} (hℓm : ℓ ≤ m) :
    tothSum p m m ℓ =
      ((p : ℚ) ^ (2 * ℓ + 1) + (p : ℚ) ^ (2 * ℓ)) *
        (((p : ℚ) ^ (m - ℓ) - 1) / ((p : ℚ) - 1)) + tothSum p ℓ ℓ ℓ := by
  have hp1 : (p : ℚ) ≠ 1 := Nat.cast_ne_one.mpr hp.ne_one
  rw [← geom_sum_rat hp1 (m - ℓ)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hℓm
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, tothSum_diff_second hp (Nat.le_add_right ℓ d),
      ih (Nat.le_add_right ℓ d), Finset.sum_range_succ]
    have hexp1 : (p : ℚ) ^ (ℓ + d + ℓ + 1) = (p : ℚ) ^ (2 * ℓ + 1) * (p : ℚ) ^ d := by
      rw [← pow_add]; congr 1; omega
    have hexp2 : (p : ℚ) ^ (ℓ + d + ℓ) = (p : ℚ) ^ (2 * ℓ) * (p : ℚ) ^ d := by
      rw [← pow_add]; congr 1; omega
    rw [hexp1, hexp2]
    ring

private lemma tothSum_diff_third {p : ℕ} (hp : p.Prime) (ℓ : ℕ) :
    tothSum p (ℓ + 1) (ℓ + 1) (ℓ + 1) =
      tothSum p ℓ ℓ ℓ + ((p : ℚ) ^ (2 * ℓ + 2) + (p : ℚ) ^ (2 * ℓ + 1) + (p : ℚ) ^ (2 * ℓ)) := by
  have hkslice : tothSum p (ℓ + 1) (ℓ + 1) (ℓ + 1) =
      tothSum p (ℓ + 1) (ℓ + 1) ℓ + (p : ℚ) ^ (2 * ℓ + 2) := by
    simp only [tothSum]
    have hk : ∀ i j : ℕ,
        (∑ k ∈ Finset.range (ℓ + 1 + 1),
          (Nat.totient (p ^ i) : ℚ) * (Nat.totient (p ^ j) : ℚ) *
            (Nat.totient (p ^ k) : ℚ) / (Nat.totient (p ^ max i (max j k)) : ℚ)) =
        (∑ k ∈ Finset.range (ℓ + 1),
          (Nat.totient (p ^ i) : ℚ) * (Nat.totient (p ^ j) : ℚ) *
            (Nat.totient (p ^ k) : ℚ) / (Nat.totient (p ^ max i (max j k)) : ℚ)) +
        (Nat.totient (p ^ i) : ℚ) * (Nat.totient (p ^ j) : ℚ) *
          (Nat.totient (p ^ (ℓ + 1)) : ℚ) /
          (Nat.totient (p ^ max i (max j (ℓ + 1))) : ℚ) :=
      fun _ _ ↦ Finset.sum_range_succ _ (ℓ + 1)
    simp_rw [hk, Finset.sum_add_distrib]
    congr 1
    have hsimp : (∑ i ∈ Finset.range (ℓ + 1 + 1), ∑ j ∈ Finset.range (ℓ + 1 + 1),
        (Nat.totient (p ^ i) : ℚ) * (Nat.totient (p ^ j) : ℚ) *
          (Nat.totient (p ^ (ℓ + 1)) : ℚ) /
          (Nat.totient (p ^ max i (max j (ℓ + 1))) : ℚ)) =
        ∑ i ∈ Finset.range (ℓ + 1 + 1), ∑ j ∈ Finset.range (ℓ + 1 + 1),
          (Nat.totient (p ^ i) : ℚ) * (Nat.totient (p ^ j) : ℚ) := by
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have hi' : i ≤ ℓ + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj' : j ≤ ℓ + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hmax : max i (max j (ℓ + 1)) = ℓ + 1 := by
        rw [max_eq_right hj', max_eq_right hi']
      rw [hmax]
      have hne := totient_prime_pow_ne_zero hp (ℓ + 1)
      field_simp [hne]
    rw [hsimp, ← Finset.sum_mul_sum, sum_totient_prime_pow_rat hp (ℓ + 1), ← pow_add]
    ring_nf
  rw [hkslice, tothSum_diff_second hp le_rfl]
  have h2 : ℓ + ℓ = 2 * ℓ := by omega
  have h2' : ℓ + ℓ + 1 = 2 * ℓ + 1 := by omega
  rw [h2', h2]
  ring

private lemma tothSum_step_third {p : ℕ} (hp : p.Prime) (ℓ : ℕ) :
    tothSum p ℓ ℓ ℓ =
      ((p : ℚ) ^ 2 + p + 1) * (((p : ℚ) ^ (2 * ℓ) - 1) / ((p : ℚ) ^ 2 - 1)) + 1 := by
  have hp2 : (p : ℚ) ^ 2 ≠ 1 := by
    have : (1 : ℚ) < (p : ℚ) := Nat.one_lt_cast.mpr hp.one_lt
    nlinarith
  rw [pow_mul (p : ℚ) 2 ℓ, ← geom_sum_rat hp2 ℓ]
  induction ℓ with
  | zero => simp [tothSum]
  | succ ℓ ih =>
    rw [tothSum_diff_third hp ℓ, ih, Finset.sum_range_succ]
    have e0 : (p : ℚ) ^ (2 * ℓ) = ((p : ℚ) ^ 2) ^ ℓ := pow_mul (p : ℚ) 2 ℓ
    have e1 : (p : ℚ) ^ (2 * ℓ + 1) = (p : ℚ) * ((p : ℚ) ^ 2) ^ ℓ := by
      rw [pow_succ', e0]
    have e2 : (p : ℚ) ^ (2 * ℓ + 2) = (p : ℚ) ^ 2 * ((p : ℚ) ^ 2) ^ ℓ := by
      rw [show 2 * ℓ + 2 = 2 + 2 * ℓ by omega, pow_add, e0]
    rw [e2, e1, e0]
    ring

/-- Closed rational formula for the number of cyclic subgroups (equivalently, conjugacy classes of
cyclic subgroups) of `C_{p^n} × C_{p^m} × C_{p^ℓ}` when `p` is prime and `ℓ ≤ m ≤ n`. -/
theorem card_cyclicSubgroupConjClasses_prod_three_rat {p n m ℓ : ℕ}
    (hp : p.Prime) (hℓm : ℓ ≤ m) (hmn : m ≤ n) :
    (Nat.card (CyclicSubgroupConjClasses
        (Multiplicative (ZMod (p ^ n)) × Multiplicative (ZMod (p ^ m)) ×
          Multiplicative (ZMod (p ^ ℓ)))) : ℚ) =
      ((n - m : ℕ) : ℚ) * (p : ℚ) ^ (m + ℓ) +
        ((p : ℚ) ^ (2 * ℓ + 1) + (p : ℚ) ^ (2 * ℓ)) *
          (((p : ℚ) ^ (m - ℓ) - 1) / ((p : ℚ) - 1)) +
        ((p : ℚ) ^ 2 + p + 1) * (((p : ℚ) ^ (2 * ℓ) - 1) / ((p : ℚ) ^ 2 - 1)) + 1 := by
  rw [card_abProd_eq_tothSum hp n m ℓ, tothSum_step_first hp hℓm hmn,
    tothSum_step_second hp hℓm, tothSum_step_third hp ℓ]
  ring

private lemma nat_geom_mul {b : ℕ} (hb : 2 ≤ b) (d : ℕ) :
    (b - 1) * (∑ r ∈ Finset.range d, b ^ r) = b ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpos : 1 ≤ b ^ d := Nat.one_le_pow d b (by omega)
    have hle_pow : b ^ d ≤ b ^ (d + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
    have hstep : (b - 1) * b ^ d = b ^ (d + 1) - b ^ d := by
      rw [Nat.sub_mul, one_mul, pow_succ']
    omega

private lemma cast_nat_geom_div {b : ℕ} (hb : 2 ≤ b) (d : ℕ) :
    (((b ^ d - 1) / (b - 1) : ℕ) : ℚ) = ((b : ℚ) ^ d - 1) / ((b : ℚ) - 1) := by
  have hdvd : (b - 1) ∣ b ^ d - 1 := ⟨∑ r ∈ Finset.range d, b ^ r, (nat_geom_mul hb d).symm⟩
  have hb_pos : 0 < b - 1 := by omega
  have hpos_pow : 1 ≤ b ^ d := Nat.one_le_pow d b (by omega)
  rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr hb_pos.ne'), Nat.cast_sub hpos_pow,
    Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_pow, Nat.cast_one]

/-- Closed natural-number formula for the number of cyclic subgroups (equivalently, conjugacy
classes of cyclic subgroups) of `C_{p^n} × C_{p^m} × C_{p^ℓ}` when `p` is prime and `ℓ ≤ m ≤ n`. -/
theorem card_cyclicSubgroupConjClasses_prod_three {p n m ℓ : ℕ}
    (hp : p.Prime) (hℓm : ℓ ≤ m) (hmn : m ≤ n) :
    Nat.card (CyclicSubgroupConjClasses
        (Multiplicative (ZMod (p ^ n)) × Multiplicative (ZMod (p ^ m)) ×
          Multiplicative (ZMod (p ^ ℓ)))) =
      (n - m) * p ^ (m + ℓ) +
        (p ^ (2 * ℓ + 1) + p ^ (2 * ℓ)) * ((p ^ (m - ℓ) - 1) / (p - 1)) +
        (p ^ 2 + p + 1) * ((p ^ (2 * ℓ) - 1) / (p ^ 2 - 1)) + 1 := by
  apply Nat.cast_injective (R := ℚ)
  rw [card_cyclicSubgroupConjClasses_prod_three_rat hp hℓm hmn]
  have hdiv1 := cast_nat_geom_div hp.two_le (m - ℓ)
  have hp2_ge : 2 ≤ p ^ 2 := by have := hp.two_le; nlinarith
  have hdiv2 := cast_nat_geom_div hp2_ge ℓ
  rw [← pow_mul] at hdiv2
  push_cast [hdiv1, hdiv2]
  rw [← pow_mul]

end AbelianPrimePowerProduct

/-! ### 3. Rational Group Algebra Block Count and `|𝒞(Γ)|` Invariance -/

section RationalWedderburnBlocks

private def cycConstFun (Γ : Type*) [Group Γ] : Submodule ℚ (Γ → ℚ) where
  carrier := { f : Γ → ℚ | ∀ x y : Γ, mkCyclicConjClass x = mkCyclicConjClass y → f x = f y }
  add_mem' hf hg x y hxy := by simp [hf x y hxy, hg x y hxy]
  zero_mem' _ _ _ := rfl
  smul_mem' c f hf x y hxy := by simp [hf x y hxy]

private noncomputable def cycConstFunEquiv (Γ : Type*) [Group Γ] :
    cycConstFun Γ ≃ₗ[ℚ] (CyclicSubgroupConjClasses Γ → ℚ) where
  toFun f c := f.1 (Classical.choose (mkCyclicConjClass_surjective c))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun F := ⟨fun g ↦ F (mkCyclicConjClass g), fun _ _ hxy ↦ congrArg F hxy⟩
  left_inv f := Subtype.ext <| funext fun g ↦
    f.2 _ g (Classical.choose_spec (mkCyclicConjClass_surjective (mkCyclicConjClass g)))
  right_inv F := funext fun c ↦
    congrArg F (Classical.choose_spec (mkCyclicConjClass_surjective c))

private lemma finrank_cycConstFun {Γ : Type*} [Group Γ] [Finite Γ] :
    Module.finrank ℚ (cycConstFun Γ) = Nat.card (CyclicSubgroupConjClasses Γ) := by
  let _ := Fintype.ofFinite (CyclicSubgroupConjClasses Γ)
  rw [(cycConstFunEquiv Γ).finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]

private lemma fdRep_character_mem_cycConstFun {Γ : Type*} [Group Γ] [Finite Γ]
    (M : FDRep ℚ Γ) : M.character ∈ cycConstFun Γ := by
  intro x y hxy
  obtain ⟨z, hz⟩ := mkCyclicConjClass_eq_iff.mp hxy
  have hz' : Subgroup.zpowers y = Subgroup.zpowers (z * x * z⁻¹) := by
    rw [← hz, MonoidHom.map_zpowers]
    rfl
  rw [M.character_eq_of_zpowers_eq hz']
  symm
  rw [FDRep.character, FDRep.character, M.ρ.map_mul, M.ρ.map_mul, LinearMap.trace_mul_comm,
    ← mul_assoc, ← M.ρ.map_mul, inv_mul_cancel, M.ρ.map_one, one_mul]

private noncomputable def cycRepGen {Γ : Type*} [Group Γ] (c : CyclicSubgroupConjClasses Γ) : Γ :=
  Classical.choose (mkCyclicConjClass_surjective c)

private lemma mkCyclicConjClass_cycRepGen {Γ : Type*} [Group Γ]
    (c : CyclicSubgroupConjClasses Γ) : mkCyclicConjClass (cycRepGen c) = c :=
  Classical.choose_spec (mkCyclicConjClass_surjective c)

private noncomputable def cosetPermFDRep {Γ : Type*} [Group Γ] [Finite Γ]
    (c : CyclicSubgroupConjClasses Γ) : FDRep ℚ Γ :=
  have : FiniteDimensional ℚ (MonoidAlgebra ℚ (Γ ⧸ Subgroup.zpowers (cycRepGen c))) :=
    Module.Finite.of_basis (MonoidAlgebra.basis _ ℚ)
  FDRep.ofShrink (Representation.ofMulAction ℚ Γ (Γ ⧸ Subgroup.zpowers (cycRepGen c)))

private lemma cosetPermFDRep_char_apply {Γ : Type*} [Group Γ] [Finite Γ]
    (c : CyclicSubgroupConjClasses Γ) (g : Γ) :
    (cosetPermFDRep c).character g =
      (Nat.card { q : Γ ⧸ Subgroup.zpowers (cycRepGen c) // g • q = q } : ℚ) := by
  have : FiniteDimensional ℚ (MonoidAlgebra ℚ (Γ ⧸ Subgroup.zpowers (cycRepGen c))) :=
    Module.Finite.of_basis (MonoidAlgebra.basis _ ℚ)
  rw [cosetPermFDRep, FDRep.character_ofShrink, TauCeti.char_ofMulAction]

private lemma cosetPermFDRep_char_self_ne_zero {Γ : Type*} [Group Γ] [Finite Γ]
    (c : CyclicSubgroupConjClasses Γ) :
    (cosetPermFDRep c).character (cycRepGen c) ≠ 0 := by
  rw [cosetPermFDRep_char_apply, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero]
  let q₀ : Γ ⧸ Subgroup.zpowers (cycRepGen c) := QuotientGroup.mk (1 : Γ)
  have hfix : cycRepGen c • q₀ = q₀ := by
    rw [TauCeti.smul_quotientGroup_mk_eq_self_iff]
    simp [Subgroup.mem_zpowers]
  have : Nonempty { q : Γ ⧸ Subgroup.zpowers (cycRepGen c) // cycRepGen c • q = q } :=
    ⟨⟨q₀, hfix⟩⟩
  exact Nat.card_pos

private lemma orderOf_le_and_eq_of_cosetPermFDRep_char_ne_zero {Γ : Type*} [Group Γ] [Finite Γ]
    {c d : CyclicSubgroupConjClasses Γ}
    (hne : (cosetPermFDRep c).character (cycRepGen d) ≠ 0) :
    orderOf (cycRepGen d) ≤ orderOf (cycRepGen c) ∧
      (orderOf (cycRepGen d) = orderOf (cycRepGen c) → d = c) := by
  rw [cosetPermFDRep_char_apply, Nat.cast_ne_zero] at hne
  have hnonempty :
      Nonempty { q : Γ ⧸ Subgroup.zpowers (cycRepGen c) // cycRepGen d • q = q } :=
    (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hne)).1
  obtain ⟨⟨q, hq⟩⟩ := hnonempty
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
  have hmem : s⁻¹ * cycRepGen d * s ∈ Subgroup.zpowers (cycRepGen c) :=
    (TauCeti.smul_quotientGroup_mk_eq_self_iff (Subgroup.zpowers (cycRepGen c))
      (cycRepGen d) s).mp hq
  have hle : Subgroup.zpowers (s⁻¹ * cycRepGen d * s) ≤ Subgroup.zpowers (cycRepGen c) :=
    Subgroup.zpowers_le.mpr hmem
  have hord_conj : orderOf (s⁻¹ * cycRepGen d * s) = orderOf (cycRepGen d) := by
    simpa [MulAut.conj_apply] using MulEquiv.orderOf_eq (MulAut.conj s⁻¹) (cycRepGen d)
  have hcard_le : orderOf (cycRepGen d) ≤ orderOf (cycRepGen c) := by
    rw [← hord_conj, ← Nat.card_zpowers, ← Nat.card_zpowers]
    exact Subgroup.card_le_of_le hle
  refine ⟨hcard_le, fun hord_eq ↦ ?_⟩
  have hsub_eq : Subgroup.zpowers (s⁻¹ * cycRepGen d * s) = Subgroup.zpowers (cycRepGen c) := by
    refine Subgroup.eq_of_le_of_card_ge hle ?_
    rw [Nat.card_zpowers, Nat.card_zpowers, hord_conj, hord_eq]
  have hmap : (Subgroup.zpowers (cycRepGen d)).map (MulAut.conj s⁻¹ : Γ →* Γ) =
      Subgroup.zpowers (cycRepGen c) := by
    rw [MonoidHom.map_zpowers]
    simpa [MulAut.conj_apply] using hsub_eq
  rw [← mkCyclicConjClass_cycRepGen d, ← mkCyclicConjClass_cycRepGen c]
  exact mkCyclicConjClass_eq_iff.mpr ⟨s⁻¹, hmap⟩

private lemma span_cosetPermFDRep_eq_top {Γ : Type*} [Group Γ] [Finite Γ] :
    Submodule.span ℚ
      (Set.range fun c : CyclicSubgroupConjClasses Γ ↦
        (⟨(cosetPermFDRep c).character, fdRep_character_mem_cycConstFun _⟩ : cycConstFun Γ)) =
      ⊤ := by
  classical
  have : Nonempty (CyclicSubgroupConjClasses Γ) := ⟨mkCyclicConjClass 1⟩
  let _ := Fintype.ofFinite (CyclicSubgroupConjClasses Γ)
  set v : CyclicSubgroupConjClasses Γ → cycConstFun Γ :=
    fun c ↦ ⟨(cosetPermFDRep c).character, fdRep_character_mem_cycConstFun _⟩
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    by_contra hnot
    push Not at hnot
    obtain ⟨c₀, hc₀⟩ := hnot
    let supp := Finset.univ.filter fun c ↦ α c ≠ 0
    have hsupp : supp.Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀⟩⟩
    obtain ⟨d, hd_mem, hd_max⟩ :=
      Finset.exists_max_image supp (fun c ↦ orderOf (cycRepGen c)) hsupp
    have hd_ne : α d ≠ 0 := (Finset.mem_filter.mp hd_mem).2
    have heval : (∑ c, α c * (cosetPermFDRep c).character (cycRepGen d)) = 0 := by
      have h0 := congrFun (congrArg Subtype.val hα) (cycRepGen d)
      simpa [v, smul_eq_mul] using h0
    have hother : ∀ c ≠ d, α c * (cosetPermFDRep c).character (cycRepGen d) = 0 := by
      intro c hcd
      by_cases hαc : α c = 0
      · simp [hαc]
      · have hc_mem : c ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαc⟩
        have hle1 : orderOf (cycRepGen c) ≤ orderOf (cycRepGen d) := hd_max c hc_mem
        have hchar0 : (cosetPermFDRep c).character (cycRepGen d) = 0 := by
          by_contra hne
          obtain ⟨hle2, heq⟩ := orderOf_le_and_eq_of_cosetPermFDRep_char_ne_zero hne
          exact hcd (heq (le_antisymm hle2 hle1)).symm
        simp [hchar0]
    rw [Finset.sum_eq_single d (fun c _ hcd ↦ hother c hcd)
      (fun hd ↦ absurd (Finset.mem_univ d) hd)] at heval
    exact mul_ne_zero hd_ne (cosetPermFDRep_char_self_ne_zero d) heval
  exact hli.span_eq_top_of_card_eq_finrank
    (by rw [finrank_cycConstFun, Nat.card_eq_fintype_card])

private lemma natCard_simpleClasses_rat_eq_card_cyclicSubgroupConjClasses
    {Γ : Type*} [Group Γ] [Finite Γ] :
    Nat.card (TauCeti.SimpleClasses (FDRep ℚ Γ)) = Nat.card (CyclicSubgroupConjClasses Γ) := by
  classical
  have : NeZero (Nat.card Γ : ℚ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let _ := Fintype.ofFinite (TauCeti.SimpleClasses (FDRep ℚ Γ))
  set w : TauCeti.SimpleClasses (FDRep ℚ Γ) → cycConstFun Γ :=
    fun S ↦ ⟨S.repr.character, fdRep_character_mem_cycConstFun S.repr⟩
  have hw_li : LinearIndependent ℚ w := by
    rw [Fintype.linearIndependent_iff]
    intro q hq
    set D : ℕ := ∏ S : TauCeti.SimpleClasses (FDRep ℚ Γ), (q S).den
    have hD_pos : 0 < D := Finset.prod_pos fun S _ ↦ (q S).den_pos
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    let z : TauCeti.SimpleClasses (FDRep ℚ Γ) → ℤ := fun S ↦
      (q S).num * ((∏ T ∈ Finset.univ.erase S, (q T).den : ℕ) : ℤ)
    have hz_eq : ∀ S, (z S : ℚ) = (D : ℚ) * q S := by
      intro S
      have hprod : D = (q S).den * ∏ T ∈ Finset.univ.erase S, (q T).den :=
        (Finset.mul_prod_erase Finset.univ (fun T ↦ (q T).den) (Finset.mem_univ S)).symm
      calc (z S : ℚ)
          = ((q S).num : ℚ) * ((∏ T ∈ Finset.univ.erase S, (q T).den : ℕ) : ℚ) := by
            simp [z]
        _ = (q S * ((q S).den : ℚ)) * ((∏ T ∈ Finset.univ.erase S, (q T).den : ℕ) : ℚ) := by
            rw [Rat.mul_den_eq_num]
        _ = (D : ℚ) * q S := by
            rw [hprod, Nat.cast_mul]
            ring
    have hrep_zero :
        TauCeti.repRingCharacter ℚ Γ
          (∑ S, z S • TauCeti.SplitK0.simpleBasis (FDRep ℚ Γ) S) = 0 := by
      ext g
      have hval := congrFun (congrArg Subtype.val hq) g
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, w] at hval
      simp only [map_sum, map_zsmul, TauCeti.SplitK0.simpleBasis_apply,
        TauCeti.repRingCharacter_of, Finset.sum_apply, Pi.zero_apply]
      have hterm : ∀ S, (z S • S.repr.character) g = (D : ℚ) * q S * S.repr.character g := by
        intro S
        rw [Pi.smul_apply, zsmul_eq_mul, hz_eq]
      simp_rw [hterm]
      calc ∑ S, (D : ℚ) * q S * S.repr.character g
          = (D : ℚ) * ∑ S, q S * S.repr.character g := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ ↦ by ring
        _ = 0 := by rw [hval, mul_zero]
    have hbasis_zero : (∑ S, z S • TauCeti.SplitK0.simpleBasis (FDRep ℚ Γ) S) = 0 :=
      TauCeti.repRingCharacter_injective (by simpa using hrep_zero)
    have hz_all := Fintype.linearIndependent_iff.mp
      (TauCeti.SplitK0.simpleBasis (FDRep ℚ Γ)).linearIndependent z hbasis_zero
    intro S
    have hmul0 : (D : ℚ) * q S = 0 := by rw [← hz_eq S, hz_all S, Int.cast_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left hD_ne
  have hw_span : Submodule.span ℚ (Set.range w) = ⊤ := by
    rw [eq_top_iff, ← span_cosetPermFDRep_eq_top, Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    set M := cosetPermFDRep c
    have hM_decomp := (TauCeti.SplitK0.simpleBasis (FDRep ℚ Γ)).sum_repr (TauCeti.SplitK0.of M)
    have hM_char := congrArg (TauCeti.repRingCharacter ℚ Γ) hM_decomp
    simp only [map_sum, map_zsmul, TauCeti.SplitK0.simpleBasis_apply,
      TauCeti.repRingCharacter_of] at hM_char
    have hM_eq : (⟨M.character, fdRep_character_mem_cycConstFun M⟩ : cycConstFun Γ) =
        ∑ S : TauCeti.SimpleClasses (FDRep ℚ Γ),
          (((TauCeti.SplitK0.simpleBasis (FDRep ℚ Γ)).repr (TauCeti.SplitK0.of M) S : ℤ) : ℚ) •
            w S := by
      apply Subtype.ext
      ext g
      have hg := congrFun hM_char.symm g
      simpa [w, zsmul_eq_mul, smul_eq_mul] using hg
    change (⟨M.character, fdRep_character_mem_cycConstFun M⟩ : cycConstFun Γ) ∈
      Submodule.span ℚ (Set.range w)
    rw [hM_eq]
    exact Submodule.sum_mem _ fun S _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩)
  let b : Module.Basis (TauCeti.SimpleClasses (FDRep ℚ Γ)) ℚ (cycConstFun Γ) :=
    Module.Basis.mk hw_li hw_span.ge
  rw [Nat.card_eq_fintype_card, ← Module.finrank_eq_card_basis b, finrank_cycConstFun]

private lemma toSimpleSubmoduleClasses_bijective {k : Type*} {Γ : Type*} [Field k] [Group Γ]
    [Finite Γ] [IsSemisimpleRing (MonoidAlgebra k Γ)] :
    Function.Bijective
      (TauCeti.SimpleFDRepClasses.toSimpleSubmoduleClasses :
        TauCeti.SimpleFDRepClasses k Γ →
          TauCeti.SimpleSubmoduleClasses (MonoidAlgebra k Γ) (MonoidAlgebra k Γ)) := by
  refine ⟨TauCeti.SimpleFDRepClasses.toSimpleSubmoduleClasses_injective, ?_⟩
  refine TauCeti.SimpleSubmoduleClasses.ind fun I hI ↦ ?_
  let ρ : Representation k Γ I := Representation.ofModule' (k := k) (G := Γ) I
  have : Module.Finite k (MonoidAlgebra k Γ) :=
    Module.Finite.of_basis (MonoidAlgebra.basis Γ k)
  have : FiniteDimensional k I :=
    FiniteDimensional.of_injective (I.restrictScalars k).subtype Subtype.val_injective
  let eMod : ρ.asModule ≃ₗ[MonoidAlgebra k Γ] I :=
    { toAddEquiv := ρ.asModuleEquiv.toAddEquiv
      map_smul' := fun r m ↦ by
        change ρ.asModuleEquiv (r • m) = r • ρ.asModuleEquiv m
        rw [Representation.asModuleEquiv_map_smul]
        apply r.induction_on
        · intro g
          change (ρ.asAlgebraHom (MonoidAlgebra.single g 1)) (ρ.asModuleEquiv m) =
            MonoidAlgebra.of k Γ g • ρ.asModuleEquiv m
          rw [Representation.asAlgebraHom_single, one_smul]
          simp [ρ, Representation.ofModule']
        · intro a b ha hb
          rw [map_add, LinearMap.add_apply, ha, hb, add_smul]
        · intro c a ha
          rw [map_smul, LinearMap.smul_apply, ha, smul_assoc] }
  let X : FDRep k Γ := FDRep.ofShrink ρ
  let eX : Representation.asModule X.ρ ≃ₗ[MonoidAlgebra k Γ] I :=
    (TauCeti.Representation.asModuleLinearEquivOfEquiv (FDRep.ofShrinkEquiv ρ)).trans eMod
  have : IsSimpleModule (MonoidAlgebra k Γ) (Representation.asModule X.ρ) :=
    IsSimpleModule.congr eX
  have : Representation.IsIrreducible X.ρ :=
    (Representation.irreducible_iff_isSimpleModule_asModule X.ρ).mpr inferInstance
  have : Simple X := inferInstance
  refine ⟨TauCeti.SimpleFDRepClasses.mk X, ?_⟩
  rw [TauCeti.SimpleFDRepClasses.toSimpleSubmoduleClasses_mk]
  exact (TauCeti.simpleModuleClass_eq_mk_iff I).mpr ⟨eX⟩

/-- For any finite group `Γ`, the number of isomorphism classes of simple modules over the rational
group algebra `ℚ[Γ]` (i.e., the number of Wedderburn components of `ℚ[Γ]`) equals the number of
conjugacy classes of cyclic subgroups of `Γ`. -/
theorem natCard_simpleSubmoduleClasses_rat_eq_card_cyclicSubgroupConjClasses
    {Γ : Type*} [Group Γ] [Finite Γ] :
    Nat.card (TauCeti.SimpleSubmoduleClasses (MonoidAlgebra ℚ Γ) (MonoidAlgebra ℚ Γ)) =
      Nat.card (CyclicSubgroupConjClasses Γ) := by
  have : NeZero (Nat.card Γ : ℚ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  rw [← Nat.card_congr
      (Equiv.ofBijective _ (toSimpleSubmoduleClasses_bijective (k := ℚ) (Γ := Γ))),
    Nat.card_congr (TauCeti.simpleFDRepClassesEquivSimpleClasses ℚ Γ),
    natCard_simpleClasses_rat_eq_card_cyclicSubgroupConjClasses]

private lemma natCard_simpleSubmoduleClasses_eq_of_ringEquiv {R₁ R₂ : Type*}
    [Ring R₁] [IsSemisimpleRing R₁] [Ring R₂] [IsSemisimpleRing R₂] (e : R₁ ≃+* R₂) :
    Nat.card (TauCeti.SimpleSubmoduleClasses R₁ R₁) =
      Nat.card (TauCeti.SimpleSubmoduleClasses R₂ R₂) := by
  obtain ⟨n, D, d, hD, hd, ⟨f⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing R₁
  let _ := hD
  let _ : ∀ i, Nonempty (Fin (d i)) := fun i ↦ ⟨⟨0, Nat.pos_of_ne_zero (hd i).ne⟩⟩
  exact f.card_simpleSubmoduleClasses_eq_of_pi.trans
    (e.symm.trans f).card_simpleSubmoduleClasses_eq_of_pi.symm

/-- If two finite groups `Γ₁` and `Γ₂` have ring-isomorphic rational group algebras
`ℚ[Γ₁] ≃+* ℚ[Γ₂]`, then they have the same number of conjugacy classes of cyclic subgroups. -/
theorem card_cyclicSubgroupConjClasses_eq_of_rat_ringEquiv {Γ₁ Γ₂ : Type*}
    [Group Γ₁] [Finite Γ₁] [Group Γ₂] [Finite Γ₂]
    (e : MonoidAlgebra ℚ Γ₁ ≃+* MonoidAlgebra ℚ Γ₂) :
    Nat.card (CyclicSubgroupConjClasses Γ₁) = Nat.card (CyclicSubgroupConjClasses Γ₂) := by
  have : NeZero (Nat.card Γ₁ : ℚ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have : NeZero (Nat.card Γ₂ : ℚ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  rw [← natCard_simpleSubmoduleClasses_rat_eq_card_cyclicSubgroupConjClasses,
    ← natCard_simpleSubmoduleClasses_rat_eq_card_cyclicSubgroupConjClasses]
  exact natCard_simpleSubmoduleClasses_eq_of_ringEquiv e

/-- If two finite groups `Γ₁` and `Γ₂` have isomorphic rational group algebras
`ℚ[Γ₁] ≃ₐ[ℚ] ℚ[Γ₂]`, then they have the same number of conjugacy classes of cyclic subgroups. -/
theorem card_cyclicSubgroupConjClasses_eq_of_rat_algEquiv {Γ₁ Γ₂ : Type*}
    [Group Γ₁] [Finite Γ₁] [Group Γ₂] [Finite Γ₂]
    (e : MonoidAlgebra ℚ Γ₁ ≃ₐ[ℚ] MonoidAlgebra ℚ Γ₂) :
    Nat.card (CyclicSubgroupConjClasses Γ₁) = Nat.card (CyclicSubgroupConjClasses Γ₂) :=
  card_cyclicSubgroupConjClasses_eq_of_rat_ringEquiv e.toRingEquiv

end RationalWedderburnBlocks

/-! ### 4. Complex Group Algebra Isomorphism Criterion via Abelian Subgroups of Index `2` -/

section ComplexWedderburnIndexTwo

private def matrixFinOneAlgEquiv (R : Type*) [CommSemiring R] :
    Matrix (Fin 1) (Fin 1) R ≃ₐ[R] R where
  toFun M := M 0 0
  invFun c := Matrix.of fun _ _ ↦ c
  left_inv M := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  right_inv _ := rfl
  map_mul' M N := by simp [Matrix.mul_apply]
  map_add' _ _ := rfl
  commutes' r := by simp [Matrix.algebraMap_eq_diagonal]

private def sumPiAlgEquivProdPi (R : Type*) [CommSemiring R] {ι₁ ι₂ : Type*}
    (B : ι₁ ⊕ ι₂ → Type*) [∀ k, Semiring (B k)] [∀ k, Algebra R (B k)] :
    (Π k : ι₁ ⊕ ι₂, B k) ≃ₐ[R] (Π i : ι₁, B (.inl i)) × (Π j : ι₂, B (.inr j)) where
  toFun f := (fun i ↦ f (.inl i), fun j ↦ f (.inr j))
  invFun p k := Sum.casesOn k p.1 p.2
  left_inv f := funext fun k ↦ by cases k <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma card_degree_one_eq_index_commutator {G : Type*} [Group G] [Finite G]
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    (Finset.univ.filter fun i : Fin n ↦ d i = 1).card = (commutator G).index := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have : ∀ i, (TauCeti.blockRepresentation e i).IsIrreducible :=
    fun i ↦ TauCeti.isIrreducible_blockRepresentation e i
  choose f hf using fun r : Fin (Nat.card (ConjClasses G)) ↦
    TauCeti.exists_nonempty_equiv_blockRepresentation e (TauCeti.irreducibleRepresentation ℂ r)
  have hinj : Function.Injective f := by
    intro r₁ r₂ hfr
    by_contra hne
    obtain ⟨φ₁⟩ := hf r₁
    obtain ⟨φ₂⟩ := hf r₂
    rw [hfr] at φ₁
    exact (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ hne).elim
      (φ₁.trans φ₂.symm)
  have hn_eq : Fintype.card (Fin (Nat.card (ConjClasses G))) = Fintype.card (Fin n) := by
    rw [Fintype.card_fin, Fintype.card_fin]
    simpa using e.card_eq_card_conjClasses_of_pi_matrix.symm
  let σ : Fin (Nat.card (ConjClasses G)) ≃ Fin n :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hn_eq⟩)
  have hdeg : ∀ r, TauCeti.characterDegree ℂ r = d (σ r) := by
    intro r
    obtain ⟨φ⟩ := hf r
    have hrank := φ.toLinearEquiv.finrank_eq
    rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at hrank
  have hcard : (TauCeti.linearDegreeRows ℂ G).card =
      (Finset.univ.filter fun i : Fin n ↦ d i = 1).card := by
    rw [TauCeti.linearDegreeRows_def]
    refine Finset.card_bij (fun r _ ↦ σ r) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
    · intro r hr
      rw [Finset.mem_filter] at hr ⊢
      exact ⟨Finset.mem_univ _, (hdeg r).symm.trans hr.2⟩
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply i⟩
      rw [hdeg, σ.apply_symm_apply, hi.2]
  rw [← hcard]
  exact TauCeti.card_linearDegreeRows_eq_index_commutator

/-- If a finite group `G` has an abelian normal subgroup `A` of index `2`, then `4` divides
`|G| - [G : G']` and the complex group algebra `ℂ[G]` decomposes as
`ℂ^[G : G'] × M₂(ℂ)^((|G| - [G : G']) / 4)`. -/
theorem exists_complex_wedderburn_of_abelian_index_two {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] (hA : A.index = 2) :
    4 ∣ Nat.card G - (commutator G).index ∧
      Nonempty (MonoidAlgebra ℂ G ≃ₐ[ℂ]
        (Fin (commutator G).index → ℂ) ×
          (Fin ((Nat.card G - (commutator G).index) / 4) → Matrix (Fin 2) (Fin 2) ℂ)) := by
  classical
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨n, d, hd, ⟨e⟩⟩ := TauCeti.exists_algEquiv_pi_matrix ℂ G
  let _ := hd
  have hd_one_or_two : ∀ i : Fin n, d i = 1 ∨ d i = 2 := by
    intro i
    have : (TauCeti.blockRepresentation e i).IsIrreducible :=
      TauCeti.isIrreducible_blockRepresentation e i
    have hdvd : Module.finrank ℂ (Fin (d i) → ℂ) ∣ A.index :=
      Representation.finrank_dvd_index_of_normal_of_isMulCommutative
        (TauCeti.blockRepresentation e i) A
    rw [Module.finrank_fin_fun, hA] at hdvd
    have hle : d i ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < d i := Nat.pos_of_ne_zero (hd i).ne
    omega
  set s₁ : Finset (Fin n) := Finset.univ.filter fun i ↦ d i = 1
  set s₂ : Finset (Fin n) := Finset.univ.filter fun i ↦ d i = 2
  have hs_compl : s₂ = s₁ᶜ := by
    ext i
    simp only [s₁, s₂, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hd_one_or_two i with h1 | h2 <;> omega
  have hsum : s₁.card + 4 * s₂.card = Nat.card G := by
    have hsq := e.sum_sq_eq_card_of_pi_matrix
    rw [← Finset.sum_add_sum_compl s₁, ← hs_compl] at hsq
    have hsq1 : ∑ i ∈ s₁, d i ^ 2 = s₁.card := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, one_pow],
        Finset.sum_const, smul_eq_mul, mul_one]
    have hsq2 : ∑ i ∈ s₂, d i ^ 2 = 4 * s₂.card := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
        Finset.sum_const, smul_eq_mul, mul_comm]
      rfl
    omega
  have hs₁_card : s₁.card = (commutator G).index := card_degree_one_eq_index_commutator e
  have hdvd4 : 4 ∣ Nat.card G - (commutator G).index := ⟨s₂.card, by omega⟩
  have hs₂_card : s₂.card = (Nat.card G - (commutator G).index) / 4 := by omega
  -- Reindex the product over `Fin n` along `(Fin s₁.card) ⊕ (Fin s₂.card)`.
  let eqvCompl : { i : Fin n // i ∉ s₁ } ≃ { i : Fin n // i ∈ s₂ } :=
    Equiv.subtypeEquivRight fun i ↦ by rw [hs_compl, Finset.mem_compl]
  let eqvIdx : Fin (commutator G).index ⊕ Fin ((Nat.card G - (commutator G).index) / 4) ≃ Fin n :=
    ((finCongr hs₁_card.symm).trans (Finset.equivFin s₁).symm).sumCongr
      ((finCongr hs₂_card.symm).trans ((Finset.equivFin s₂).symm.trans eqvCompl.symm)) |>.trans
      (Equiv.sumCompl (· ∈ s₁))
  have hd_inl : ∀ a : Fin (commutator G).index, d (eqvIdx (.inl a)) = 1 := by
    intro a
    exact (Finset.mem_filter.mp (((Finset.equivFin s₁).symm (finCongr hs₁_card.symm a)).2)).2
  have hd_inr : ∀ b : Fin ((Nat.card G - (commutator G).index) / 4), d (eqvIdx (.inr b)) = 2 := by
    intro b
    exact (Finset.mem_filter.mp (((Finset.equivFin s₂).symm (finCongr hs₂_card.symm b)).2)).2
  let eSplit := (e.trans (AlgEquiv.piCongrLeft ℂ (fun i ↦ Matrix (Fin (d i)) (Fin (d i)) ℂ)
    eqvIdx).symm).trans (sumPiAlgEquivProdPi ℂ _)
  let eLeft : (Π a : Fin (commutator G).index,
      Matrix (Fin (d (eqvIdx (.inl a)))) (Fin (d (eqvIdx (.inl a)))) ℂ) ≃ₐ[ℂ]
      (Fin (commutator G).index → ℂ) :=
    AlgEquiv.piCongrRight fun a ↦
      (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hd_inl a))).trans (matrixFinOneAlgEquiv ℂ)
  let eRight : (Π b : Fin ((Nat.card G - (commutator G).index) / 4),
      Matrix (Fin (d (eqvIdx (.inr b)))) (Fin (d (eqvIdx (.inr b)))) ℂ) ≃ₐ[ℂ]
      (Fin ((Nat.card G - (commutator G).index) / 4) → Matrix (Fin 2) (Fin 2) ℂ) :=
    AlgEquiv.piCongrRight fun b ↦ Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hd_inr b))
  exact ⟨hdvd4, ⟨eSplit.trans (AlgEquiv.prodCongr eLeft eRight)⟩⟩

/-- If two finite groups `G₁` and `G₂` satisfy `|G₁| = |G₂|` and `[G₁ : G₁'] = [G₂ : G₂']`, and
each admits an abelian normal subgroup of index `2`, then their complex group algebras are
isomorphic as `ℂ`-algebras (`ℂ[G₁] ≃ₐ[ℂ] ℂ[G₂]`). -/
theorem nonempty_complex_algEquiv_of_abelian_index_two {G₁ G₂ : Type*}
    [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (hcard : Nat.card G₁ = Nat.card G₂)
    (hcomm : (commutator G₁).index = (commutator G₂).index)
    (A₁ : Subgroup G₁) [A₁.Normal] [IsMulCommutative A₁] (hA₁ : A₁.index = 2)
    (A₂ : Subgroup G₂) [A₂.Normal] [IsMulCommutative A₂] (hA₂ : A₂.index = 2) :
    Nonempty (MonoidAlgebra ℂ G₁ ≃ₐ[ℂ] MonoidAlgebra ℂ G₂) := by
  obtain ⟨-, ⟨e₁⟩⟩ := exists_complex_wedderburn_of_abelian_index_two A₁ hA₁
  obtain ⟨-, ⟨e₂⟩⟩ := exists_complex_wedderburn_of_abelian_index_two A₂ hA₂
  rw [hcard, hcomm] at e₁
  exact ⟨e₁.trans e₂.symm⟩

end ComplexWedderburnIndexTwo

end Papers.arxiv_2508_14169
