module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dinamérico P. Pombo Jr., "On exact diagrams and strict morphisms", arXiv:2506.16585,
https://arxiv.org/abs/2506.16585. Original paper copyright (c) 2025 Dinamérico P. Pombo Jr.,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Topology.Maps.Strict.Group
public import Papers.arxiv_2506_16585.Defs

/-!
# Preliminaries on Hom Composition Maps, Strict Morphisms, and Abelian Exactness

This module formalizes Section 2 of `arXiv:2506.16585`: covariant postcomposition (`u*`) and
contravariant precomposition (`u_*`) maps on spaces of abstract and continuous group homomorphisms,
equivalent characterizations of Bourbaki strictness for continuous group homomorphisms, and the
equivalence between set-diagram exactness and group-homomorphism exactness when targets are
commutative.

## Main declarations

* `Papers.arxiv_2506_16585.AbstractMulHom.postcomp`,
  `Papers.arxiv_2506_16585.AbstractMulHom.precomp`,
  `Papers.arxiv_2506_16585.AbstractMulHom.postcompHom`,
  `Papers.arxiv_2506_16585.AbstractMulHom.precompHom` (and additive counterparts in
  `Papers.arxiv_2506_16585.AbstractAddHom`): covariant and contravariant composition maps on
  abstract group homomorphisms.
* `Papers.arxiv_2506_16585.ContinuousMulHom.postcomp`,
  `Papers.arxiv_2506_16585.ContinuousMulHom.precomp`,
  `Papers.arxiv_2506_16585.ContinuousMulHom.postcompHom`,
  `Papers.arxiv_2506_16585.ContinuousMulHom.precompHom` (and additive counterparts in
  `Papers.arxiv_2506_16585.ContinuousAddHom`): covariant and contravariant composition maps on
  continuous group homomorphisms.
* `Papers.arxiv_2506_16585.ContinuousMulHom.isStrictMap_iff_isHomeomorph_quotientKerEquivRange`,
  `Papers.arxiv_2506_16585.ContinuousMulHom.isStrictMap_iff_exists_continuousMulEquiv_range`,
  `Papers.arxiv_2506_16585.ContinuousMulHom.isStrictMap_iff_isOpenMap_rangeRestrict` (and
  additive counterparts): Bourbaki strictness criteria.
* `Papers.arxiv_2506_16585.AbstractMulHom.isDiagramExact_postcomp_iff_mulExact`,
  `Papers.arxiv_2506_16585.AbstractMulHom.isDiagramExact_precomp_iff_mulExact`,
  `Papers.arxiv_2506_16585.ContinuousMulHom.isDiagramExact_postcomp_iff_mulExact`,
  `Papers.arxiv_2506_16585.ContinuousMulHom.isDiagramExact_precomp_iff_mulExact` (and additive
  counterparts): abelian Hom-exactness equivalences.
-/

public section

namespace Papers.arxiv_2506_16585

open Topology

/-! ### Composition maps on abstract group homomorphisms -/

namespace AbstractMulHom

section MulOneClass

variable (D : Type*) [MulOneClass D] {A B C : Type*}
  [MulOneClass A] [MulOneClass B] [MulOneClass C]

/-- Covariant postcomposition map `φ ↦ u.comp φ` on monoid homomorphisms from `D`. -/
@[expose, to_additive AbstractAddHom.postcomp
  /-- Covariant postcomposition map `φ ↦ u.comp φ` on additive monoid homomorphisms from `D`. -/]
def postcomp (u : A →* B) : (D →* A) → (D →* B) :=
  fun φ ↦ u.comp φ

@[to_additive AbstractAddHom.postcomp_def]
lemma postcomp_def (u : A →* B) : postcomp D u = fun φ ↦ u.comp φ :=
  rfl

@[to_additive (attr := simp, grind =) AbstractAddHom.postcomp_apply]
lemma postcomp_apply (u : A →* B) (φ : D →* A) : postcomp D u φ = u.comp φ :=
  rfl

@[to_additive (attr := simp) AbstractAddHom.postcomp_id]
lemma postcomp_id : postcomp D (MonoidHom.id A) = _root_.id := by
  ext φ d
  rfl

@[to_additive (attr := simp) AbstractAddHom.postcomp_comp]
lemma postcomp_comp (v : B →* C) (u : A →* B) :
    postcomp D (v.comp u) = postcomp D v ∘ postcomp D u := by
  ext φ d
  rfl

@[to_additive (attr := simp) AbstractAddHom.postcomp_zero]
lemma postcomp_one : postcomp D (1 : A →* B) = fun _ ↦ 1 := by
  ext φ d
  rfl

/-- Contravariant precomposition map `ψ ↦ ψ.comp u` on monoid homomorphisms into `D`. -/
@[expose, to_additive AbstractAddHom.precomp
  /-- Contravariant precomposition map `ψ ↦ ψ.comp u` on additive monoid homomorphisms into
  `D`. -/]
def precomp (u : A →* B) : (B →* D) → (A →* D) :=
  fun ψ ↦ ψ.comp u

@[to_additive AbstractAddHom.precomp_def]
lemma precomp_def (u : A →* B) : precomp D u = fun ψ ↦ ψ.comp u :=
  rfl

@[to_additive (attr := simp, grind =) AbstractAddHom.precomp_apply]
lemma precomp_apply (u : A →* B) (ψ : B →* D) : precomp D u ψ = ψ.comp u :=
  rfl

@[to_additive (attr := simp) AbstractAddHom.precomp_id]
lemma precomp_id : precomp D (MonoidHom.id A) = _root_.id := by
  ext ψ a
  rfl

@[to_additive (attr := simp) AbstractAddHom.precomp_comp]
lemma precomp_comp (v : B →* C) (u : A →* B) :
    precomp D (v.comp u) = precomp D u ∘ precomp D v := by
  ext ψ a
  rfl

@[to_additive (attr := simp) AbstractAddHom.precomp_zero]
lemma precomp_one : precomp D (1 : A →* B) = fun _ ↦ 1 := by
  ext ψ a
  simp

end MulOneClass

section PostcompHom

variable (D : Type*) [MulOneClass D] {A B C : Type*} [CommGroup A] [CommGroup B] [CommGroup C]

/-- Covariant postcomposition `(D →* A) →* (D →* B)` as a group homomorphism when targets are
commutative groups. -/
@[expose, to_additive AbstractAddHom.postcompAddHom
  /-- Covariant postcomposition `(D →+ A) →+ (D →+ B)` as an additive group homomorphism when
  targets are additive commutative groups. -/]
def postcompHom (u : A →* B) : (D →* A) →* (D →* B) where
  toFun := postcomp D u
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

@[to_additive AbstractAddHom.coe_postcompAddHom]
lemma coe_postcompHom (u : A →* B) : ⇑(postcompHom D u) = postcomp D u :=
  rfl

@[to_additive (attr := simp, grind =) AbstractAddHom.postcompAddHom_apply]
lemma postcompHom_apply (u : A →* B) (φ : D →* A) : postcompHom D u φ = u.comp φ :=
  rfl

@[to_additive (attr := simp) AbstractAddHom.postcompAddHom_id]
lemma postcompHom_id : postcompHom D (MonoidHom.id A) = MonoidHom.id (D →* A) := by
  ext φ d
  rfl

@[to_additive (attr := simp) AbstractAddHom.postcompAddHom_comp]
lemma postcompHom_comp (v : B →* C) (u : A →* B) :
    postcompHom D (v.comp u) = (postcompHom D v).comp (postcompHom D u) := by
  ext φ d
  rfl

@[to_additive (attr := simp) AbstractAddHom.postcompAddHom_zero]
lemma postcompHom_one : postcompHom D (1 : A →* B) = 1 := by
  ext φ d
  rfl

/-- For commutative target groups, exactness of the covariant Hom diagram of sets is equivalent to
injectivity and exactness of the induced sequence of group homomorphisms. -/
@[to_additive AbstractAddHom.isDiagramExact_postcomp_iff_exact
  /-- For additive commutative target groups, exactness of the covariant Hom diagram of sets is
  equivalent to injectivity and exactness of the induced sequence of additive group
  homomorphisms. -/]
theorem isDiagramExact_postcomp_iff_mulExact (u : A →* B) (v : B →* C) :
    IsDiagramExact (postcomp D u) (postcomp D v) (fun _ ↦ 1) ↔
      Function.Injective (postcompHom D u) ∧
        Function.MulExact (postcompHom D u) (postcompHom D v) := by
  rw [isDiagramExact_iff_mem_range]
  exact and_congr Iff.rfl (forall_congr' fun _ ↦ Iff.comm)

end PostcompHom

section PrecompHom

variable (D : Type*) [CommGroup D] {A B C : Type*}
  [MulOneClass A] [MulOneClass B] [MulOneClass C]

/-- Contravariant precomposition `(B →* D) →* (A →* D)` as a group homomorphism when the target `D`
is a commutative group. -/
@[expose, to_additive AbstractAddHom.precompAddHom
  /-- Contravariant precomposition `(B →+ D) →+ (A →+ D)` as an additive group homomorphism when the
  target `D` is an additive commutative group. -/]
def precompHom (u : A →* B) : (B →* D) →* (A →* D) where
  toFun := precomp D u
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

@[to_additive AbstractAddHom.coe_precompAddHom]
lemma coe_precompHom (u : A →* B) : ⇑(precompHom D u) = precomp D u :=
  rfl

@[to_additive (attr := simp, grind =) AbstractAddHom.precompAddHom_apply]
lemma precompHom_apply (u : A →* B) (ψ : B →* D) : precompHom D u ψ = ψ.comp u :=
  rfl

@[to_additive (attr := simp) AbstractAddHom.precompAddHom_id]
lemma precompHom_id : precompHom D (MonoidHom.id A) = MonoidHom.id (A →* D) := by
  ext ψ a
  rfl

@[to_additive (attr := simp) AbstractAddHom.precompAddHom_comp]
lemma precompHom_comp (v : B →* C) (u : A →* B) :
    precompHom D (v.comp u) = (precompHom D u).comp (precompHom D v) := by
  ext ψ a
  rfl

@[to_additive (attr := simp) AbstractAddHom.precompAddHom_zero]
lemma precompHom_one : precompHom D (1 : A →* B) = 1 := by
  ext ψ a
  simp

/-- For a commutative target group `D`, exactness of the contravariant Hom diagram of sets is
equivalent to injectivity and exactness of the induced sequence of group homomorphisms. -/
@[to_additive AbstractAddHom.isDiagramExact_precomp_iff_exact
  /-- For an additive commutative target group `D`, exactness of the contravariant Hom diagram of
  sets is equivalent to injectivity and exactness of the induced sequence of additive group
  homomorphisms. -/]
theorem isDiagramExact_precomp_iff_mulExact (u : A →* B) (v : B →* C) :
    IsDiagramExact (precomp D v) (precomp D u) (fun _ ↦ 1) ↔
      Function.Injective (precompHom D v) ∧
        Function.MulExact (precompHom D v) (precompHom D u) := by
  rw [isDiagramExact_iff_mem_range]
  exact and_congr Iff.rfl (forall_congr' fun _ ↦ Iff.comm)

end PrecompHom

end AbstractMulHom

/-! ### Composition maps, strictness characterizations, and abelian exactness for `A →ₜ* B` -/

namespace ContinuousMulHom

section Monoid

variable (D : Type*) [Monoid D] [TopologicalSpace D]
  {A B C : Type*} [Monoid A] [TopologicalSpace A]
  [Monoid B] [TopologicalSpace B] [Monoid C] [TopologicalSpace C]

/-- Covariant postcomposition map `u* : (D →ₜ* A) → (D →ₜ* B)` sending `φ` to `u.comp φ`. -/
@[expose, to_additive ContinuousAddHom.postcomp
  /-- Covariant postcomposition map `u* : (D →ₜ+ A) → (D →ₜ+ B)` sending `φ` to `u.comp φ`. -/]
def postcomp (u : A →ₜ* B) : (D →ₜ* A) → (D →ₜ* B) :=
  fun φ ↦ u.comp φ

@[to_additive ContinuousAddHom.postcomp_def]
lemma postcomp_def (u : A →ₜ* B) : postcomp D u = fun φ ↦ u.comp φ :=
  rfl

@[to_additive (attr := simp, grind =) ContinuousAddHom.postcomp_apply]
lemma postcomp_apply (u : A →ₜ* B) (φ : D →ₜ* A) : postcomp D u φ = u.comp φ :=
  rfl

@[to_additive (attr := simp) ContinuousAddHom.postcomp_id]
lemma postcomp_id : postcomp D (ContinuousMonoidHom.id A) = _root_.id := by
  ext φ d
  rfl

@[to_additive (attr := simp) ContinuousAddHom.postcomp_comp]
lemma postcomp_comp (v : B →ₜ* C) (u : A →ₜ* B) :
    postcomp D (v.comp u) = postcomp D v ∘ postcomp D u := by
  ext φ d
  rfl

@[to_additive (attr := simp) ContinuousAddHom.postcomp_zero]
lemma postcomp_one : postcomp D (1 : A →ₜ* B) = fun _ ↦ 1 := by
  ext φ d
  rfl

/-- Contravariant precomposition map `u_* : (B →ₜ* D) → (A →ₜ* D)` sending `ψ` to `ψ.comp u`. -/
@[expose, to_additive ContinuousAddHom.precomp
  /-- Contravariant precomposition map `u_* : (B →ₜ+ D) → (A →ₜ+ D)` sending `ψ` to
  `ψ.comp u`. -/]
def precomp (u : A →ₜ* B) : (B →ₜ* D) → (A →ₜ* D) :=
  fun ψ ↦ ψ.comp u

@[to_additive ContinuousAddHom.precomp_def]
lemma precomp_def (u : A →ₜ* B) : precomp D u = fun ψ ↦ ψ.comp u :=
  rfl

@[to_additive (attr := simp, grind =) ContinuousAddHom.precomp_apply]
lemma precomp_apply (u : A →ₜ* B) (ψ : B →ₜ* D) : precomp D u ψ = ψ.comp u :=
  rfl

@[to_additive (attr := simp) ContinuousAddHom.precomp_id]
lemma precomp_id : precomp D (ContinuousMonoidHom.id A) = _root_.id := by
  ext ψ a
  rfl

@[to_additive (attr := simp) ContinuousAddHom.precomp_comp]
lemma precomp_comp (v : B →ₜ* C) (u : A →ₜ* B) :
    precomp D (v.comp u) = precomp D u ∘ precomp D v := by
  ext ψ a
  rfl

@[to_additive (attr := simp) ContinuousAddHom.precomp_zero]
lemma precomp_one : precomp D (1 : A →ₜ* B) = fun _ ↦ 1 := by
  ext ψ a
  simp

end Monoid

section StrictCharacterizations

variable {A B : Type*} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]

/-- A continuous group homomorphism `u : A →ₜ* B` is strict if and only if the canonical group
isomorphism `A ⧸ u.toMonoidHom.ker ≃* u.toMonoidHom.range` is a homeomorphism. -/
@[to_additive ContinuousAddHom.isStrictMap_iff_isHomeomorph_quotientKerEquivRange
  /-- A continuous additive group homomorphism `u : A →ₜ+ B` is strict if and only if the
  canonical additive group isomorphism `A ⧸ u.toAddMonoidHom.ker ≃+ u.toAddMonoidHom.range` is a
  homeomorphism. -/]
theorem isStrictMap_iff_isHomeomorph_quotientKerEquivRange (u : A →ₜ* B) :
    IsStrictMap u ↔ IsHomeomorph (QuotientGroup.quotientKerEquivRange u.toMonoidHom) :=
  u.toMonoidHom.isStrictMap_iff_isHomeomorph_quotientKerEquivRange

/-- A continuous group homomorphism `u : A →ₜ* B` is strict if and only if there exists a
topological group isomorphism `e : (A ⧸ u.toMonoidHom.ker) ≃ₜ* u.toMonoidHom.range` factoring `u`
through the quotient projection. -/
@[to_additive ContinuousAddHom.isStrictMap_iff_exists_continuousAddEquiv_range
  /-- A continuous additive group homomorphism `u : A →ₜ+ B` is strict if and only if there exists
  a topological additive group isomorphism
  `e : (A ⧸ u.toAddMonoidHom.ker) ≃ₜ+ u.toAddMonoidHom.range` factoring `u` through the quotient
  projection. -/]
theorem isStrictMap_iff_exists_continuousMulEquiv_range (u : A →ₜ* B) :
    IsStrictMap u ↔
      ∃ e : (A ⧸ u.toMonoidHom.ker) ≃ₜ* u.toMonoidHom.range,
        ∀ x : A, (e x : B) = u x := by
  rw [isStrictMap_iff_isHomeomorph_quotientKerEquivRange]
  constructor
  · intro hu
    have hstrict : IsStrictMap u.toMonoidHom :=
      u.toMonoidHom.isStrictMap_iff_isHomeomorph_quotientKerEquivRange.mpr hu
    exact ⟨ContinuousMulEquiv.quotientKerEquivRange hstrict, fun x ↦ rfl⟩
  · rintro ⟨e, he⟩
    have heq : (QuotientGroup.quotientKerEquivRange u.toMonoidHom :
        A ⧸ u.toMonoidHom.ker → u.toMonoidHom.range) = e := by
      ext q
      induction q using QuotientGroup.induction_on with
      | H x => exact (he x).symm
    rw [heq]
    exact e.toHomeomorph.isHomeomorph

variable [IsTopologicalGroup A] in
/-- A continuous homomorphism from a topological group `A` into `B` is strict if and only if its
corestriction onto `u.toMonoidHom.range` is an open map. -/
@[to_additive ContinuousAddHom.isStrictMap_iff_isOpenMap_rangeRestrict
  /-- A continuous homomorphism from an additive topological group `A` into `B` is strict if and
  only if its corestriction onto `u.toAddMonoidHom.range` is an open map. -/]
theorem isStrictMap_iff_isOpenMap_rangeRestrict (u : A →ₜ* B) :
    IsStrictMap u ↔ IsOpenMap u.toMonoidHom.rangeRestrict := by
  rw [show IsStrictMap u ↔ IsStrictMap u.toMonoidHom from Iff.rfl,
    u.toMonoidHom.isStrictMap_iff_isOpenQuotientMap_rangeRestrict]
  exact ⟨IsOpenQuotientMap.isOpenMap, fun ho ↦
    ⟨u.toMonoidHom.rangeRestrict_surjective, u.continuous.subtype_mk _, ho⟩⟩

end StrictCharacterizations

section PostcompHom

variable (D : Type*) [Monoid D] [TopologicalSpace D]
  {A B C : Type*}
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C]

/-- Covariant postcomposition `u* : (D →ₜ* A) →* (D →ₜ* B)` as a group homomorphism when `A` and
`B` are commutative topological groups. -/
@[expose, to_additive ContinuousAddHom.postcompAddHom
  /-- Covariant postcomposition `u* : (D →ₜ+ A) →+ (D →ₜ+ B)` as an additive group homomorphism
  when `A` and `B` are commutative additive topological groups. -/]
def postcompHom (u : A →ₜ* B) : (D →ₜ* A) →* (D →ₜ* B) where
  toFun := postcomp D u
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

@[to_additive ContinuousAddHom.coe_postcompAddHom]
lemma coe_postcompHom (u : A →ₜ* B) : ⇑(postcompHom D u) = postcomp D u :=
  rfl

@[to_additive (attr := simp, grind =) ContinuousAddHom.postcompAddHom_apply]
lemma postcompHom_apply (u : A →ₜ* B) (φ : D →ₜ* A) : postcompHom D u φ = u.comp φ :=
  rfl

@[to_additive (attr := simp) ContinuousAddHom.postcompAddHom_id]
lemma postcompHom_id : postcompHom D (ContinuousMonoidHom.id A) = MonoidHom.id (D →ₜ* A) := by
  ext φ d
  rfl

@[to_additive (attr := simp) ContinuousAddHom.postcompAddHom_comp]
lemma postcompHom_comp (v : B →ₜ* C) (u : A →ₜ* B) :
    postcompHom D (v.comp u) = (postcompHom D v).comp (postcompHom D u) := by
  ext φ d
  rfl

@[to_additive (attr := simp) ContinuousAddHom.postcompAddHom_zero]
lemma postcompHom_one : postcompHom D (1 : A →ₜ* B) = 1 := by
  ext φ d
  rfl

/-- When `A`, `B`, `C` are commutative topological groups, exactness of the covariant diagram
`(D →ₜ* A) →[u*] (D →ₜ* B) ⇉[v*, 1] (D →ₜ* C)` of mappings is equivalent to injectivity of `u*`
and exactness of `(D →ₜ* A) →[u*] (D →ₜ* B) →[v*] (D →ₜ* C)` as group homomorphisms. -/
@[to_additive ContinuousAddHom.isDiagramExact_postcomp_iff_exact
  /-- When `A`, `B`, `C` are commutative additive topological groups, exactness of the covariant
  diagram `(D →ₜ+ A) →[u*] (D →ₜ+ B) ⇉[v*, 0] (D →ₜ+ C)` of mappings is equivalent to injectivity
  of `u*` and exactness of `(D →ₜ+ A) →[u*] (D →ₜ+ B) →[v*] (D →ₜ+ C)` as additive group
  homomorphisms. -/]
theorem isDiagramExact_postcomp_iff_mulExact (u : A →ₜ* B) (v : B →ₜ* C) :
    IsDiagramExact (postcomp D u) (postcomp D v) (fun _ ↦ 1) ↔
      Function.Injective (postcompHom D u) ∧
        Function.MulExact (postcompHom D u) (postcompHom D v) := by
  rw [isDiagramExact_iff_mem_range]
  exact and_congr Iff.rfl (forall_congr' fun _ ↦ Iff.comm)

end PostcompHom

section PrecompHom

variable (D : Type*) [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D]
  {A B C : Type*} [Monoid A] [TopologicalSpace A]
  [Monoid B] [TopologicalSpace B] [Monoid C] [TopologicalSpace C]

/-- Contravariant precomposition `u_* : (B →ₜ* D) →* (A →ₜ* D)` as a group homomorphism when `D`
is a commutative topological group. -/
@[expose, to_additive ContinuousAddHom.precompAddHom
  /-- Contravariant precomposition `u_* : (B →ₜ+ D) →+ (A →ₜ+ D)` as an additive group homomorphism
  when `D` is a commutative additive topological group. -/]
def precompHom (u : A →ₜ* B) : (B →ₜ* D) →* (A →ₜ* D) where
  toFun := precomp D u
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

@[to_additive ContinuousAddHom.coe_precompAddHom]
lemma coe_precompHom (u : A →ₜ* B) : ⇑(precompHom D u) = precomp D u :=
  rfl

@[to_additive (attr := simp, grind =) ContinuousAddHom.precompAddHom_apply]
lemma precompHom_apply (u : A →ₜ* B) (ψ : B →ₜ* D) : precompHom D u ψ = ψ.comp u :=
  rfl

@[to_additive (attr := simp) ContinuousAddHom.precompAddHom_id]
lemma precompHom_id : precompHom D (ContinuousMonoidHom.id A) = MonoidHom.id (A →ₜ* D) := by
  ext ψ a
  rfl

@[to_additive (attr := simp) ContinuousAddHom.precompAddHom_comp]
lemma precompHom_comp (v : B →ₜ* C) (u : A →ₜ* B) :
    precompHom D (v.comp u) = (precompHom D u).comp (precompHom D v) := by
  ext ψ a
  rfl

@[to_additive (attr := simp) ContinuousAddHom.precompAddHom_zero]
lemma precompHom_one : precompHom D (1 : A →ₜ* B) = 1 := by
  ext ψ a
  simp

/-- When `D` is a commutative topological group, exactness of the contravariant diagram
`(C →ₜ* D) →[v_*] (B →ₜ* D) ⇉[u_*, 1] (A →ₜ* D)` of mappings is equivalent to injectivity of
`v_*` and exactness of `(C →ₜ* D) →[v_*] (B →ₜ* D) →[u_*] (A →ₜ* D)` as group homomorphisms. -/
@[to_additive ContinuousAddHom.isDiagramExact_precomp_iff_exact
  /-- When `D` is a commutative additive topological group, exactness of the contravariant diagram
  `(C →ₜ+ D) →[v_*] (B →ₜ+ D) ⇉[u_*, 0] (A →ₜ+ D)` of mappings is equivalent to injectivity of
  `v_*` and exactness of `(C →ₜ+ D) →[v_*] (B →ₜ+ D) →[u_*] (A →ₜ+ D)` as additive group
  homomorphisms. -/]
theorem isDiagramExact_precomp_iff_mulExact (u : A →ₜ* B) (v : B →ₜ* C) :
    IsDiagramExact (precomp D v) (precomp D u) (fun _ ↦ 1) ↔
      Function.Injective (precompHom D v) ∧
        Function.MulExact (precompHom D v) (precompHom D u) := by
  rw [isDiagramExact_iff_mem_range]
  exact and_congr Iff.rfl (forall_congr' fun _ ↦ Iff.comm)

end PrecompHom

end ContinuousMulHom

end Papers.arxiv_2506_16585
