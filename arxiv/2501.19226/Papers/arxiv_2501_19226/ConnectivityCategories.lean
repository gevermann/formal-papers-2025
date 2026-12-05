module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean F. Du Plessis, Zurab Janelidze,
   Bernardus A. Wessels, "What is Connectivity?", arXiv:2501.19226,
   https://arxiv.org/abs/2501.19226, DOI: https://doi.org/10.1007/s10485-025-09840-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Order.Atoms
public import Mathlib.Order.CompleteBooleanAlgebra
public import Papers.arxiv_2501_19226.AbsoluteConnectivity

/-!
# Categories of Connectivity Lattices, Adjunctions, Chainmail Taxonomy, and Connectivity Posets

Categories `JLat`, `Con`, and `Chm`, the adjunctions `π₁ ⊣ Δ` and `𝓓 ⊣ π₂`, the induced
equivalence `AbsCon ≌ Chm`, atom chainmails of complete atomic Boolean algebras, and connectivity
posets inside chainmail exteriors, formalizing line 165 and Section 5 (lines 1026–1056) of *What is
connectivity?* by Jean F. Du Plessis, Zurab Janelidze, and Bernardus A. Wessels
(`arXiv:2501.19226`) inside `namespace Papers.arxiv_2501_19226` under standard Lean axioms.

## Main declarations

- **Disjointness & uniqueness:** `isConnectivity_univ`,
  `not_isDegenerateConnectivity_and_isAbsoluteConnectivity`, `isDegenerateConnectivity_unique`,
  `existsUnique_isDegenerateConnectivity`, `IsAbsoluteConnectivity.unique`.
- **Projections, `π₁ ⊣ Δ`, and `𝓓 : Chm ⥤ Con`:** `Con.projLat`, `JLat.degenCon`,
  `degenCon_comp_projLat`, `degenConCompProjLatIso`, `projLatAdjDegenCon`,
  `isIso_projLatAdjDegenCon_unit_app_iff`, `ConHom.toChmHom`, `Con.projChm`,
  `Exterior.pullbackChmHom`, `Exterior.mapChmHom`, `Exterior.downSet_mapChmHom_eq_sInter`,
  `Chm.exteriorCon`.
- **Adjunction `𝓓 ⊣ π₂` & `AbsCon ≌ Chm`:** `exteriorAdjProjChm`, `isIso_exteriorAdjProjChm_unit`,
  `exteriorConCompProjChmIso`, `Chm.exteriorConFullyFaithful`,
  `isIso_counit_app_iff_isAbsoluteConnectivity`, `AbsCon`, `AbsCon.forgetToCon`, `AbsCon.projChm`,
  `Chm.exteriorAbsCon`, `absConEquivalenceChm`, `absConEquivalenceChmIsoEquiv`,
  `absConEquivalenceChmIsoEquiv_eq_absConLatIsoEquivChmIso`.
- **Chainmail taxonomy & connectivity posets:**
  `completeAtomicBooleanAlgebra_absolutelyConnectedSet_eq_setOf_isAtom`,
  `exists_completeAtomicBooleanAlgebra_atoms_orderIso_iff`, `IsConnectivityPoset`,
  `exteriorSingletonImage`, `isConnectivityPoset_iff_isConnectivity_exteriorSingletonImage`,
  `connectivityPosetOrderIsoExteriorConnectivity`,
  `sevenElemChainmail_not_exists_isBot_and_connectivityPoset`.

## Source correspondence

From `main.tex` (`arXiv:2501.19226`):
- Lines 1026–1027: `not_isDegenerateConnectivity_and_isAbsoluteConnectivity`,
  `existsUnique_isDegenerateConnectivity`, `IsAbsoluteConnectivity.unique`.
- Lines 165, 1027–1050: `Con.projLat`, `JLat.degenCon`, `projLatAdjDegenCon`,
  `Con.projChm`, `Exterior.mapChmHom`, `Exterior.downSet_mapChmHom_eq_sInter`, `Chm.exteriorCon`,
  `exteriorAdjProjChm`, `exteriorConCompProjChmIso`, `isIso_counit_app_iff_isAbsoluteConnectivity`,
  `AbsCon`, `absConEquivalenceChm`, `absConEquivalenceChmIsoEquiv_eq_absConLatIsoEquivChmIso`.
- Line 1052: `exists_completeAtomicBooleanAlgebra_atoms_orderIso_iff`.
- Lines 1054–1056: `IsConnectivityPoset`, `exteriorSingletonImage_subset_absolutelyConnectedSet`,
  `isConnectivityPoset_iff_isConnectivity_exteriorSingletonImage`,
  `connectivityPosetOrderIsoExteriorConnectivity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_19226

open CategoryTheory
open scoped Papers.arxiv_2501_19226

/-! ### 1. Disjointness and Uniqueness at the Bottom of the Taxonomy -/

section BottomTaxonomyDisjointness

/-- In any complete lattice `L`, the full subset `Set.univ` is a connectivity. -/
@[simp] theorem isConnectivity_univ (L : Type*) [CompleteLattice L] :
    IsConnectivity (Set.univ : Set L) :=
  isConnectivity_iff.mpr isSubchainmail_univ

/-- Every degenerate connectivity in a complete lattice `L` is a connectivity in `L`. -/
theorem IsDegenerateConnectivity.isConnectivity {L : Type*} [CompleteLattice L] {C : Set L}
    (h : IsDegenerateConnectivity C) : IsConnectivity C :=
  (isDegenerateConnectivity_iff.mp h).symm ▸ isConnectivity_univ L

/-- Degenerate connectivity lattices and absolute connectivity lattices are mutually disjoint. -/
theorem not_isDegenerateConnectivity_and_isAbsoluteConnectivity {L : Type*} [CompleteLattice L]
    (C : Set L) : ¬ (IsDegenerateConnectivity C ∧ IsAbsoluteConnectivity C) := by
  rintro ⟨hdeg, habs⟩
  refine absolutelyConnectedSet_not_isCl0 L ?_
  rw [← habs.eq_absolutelyConnectedSet, isDegenerateConnectivity_iff.mp hdeg, isCl0_iff]
  exact Set.mem_univ ⊥

/-- Uniqueness of the degenerate connectivity on any type `L`. -/
theorem isDegenerateConnectivity_unique {L : Type*} {C₁ C₂ : Set L}
    (h₁ : IsDegenerateConnectivity C₁) (h₂ : IsDegenerateConnectivity C₂) : C₁ = C₂ :=
  (isDegenerateConnectivity_iff.mp h₁).trans (isDegenerateConnectivity_iff.mp h₂).symm

/-- Every type `L` admits a unique subset satisfying `IsDegenerateConnectivity`. -/
theorem existsUnique_isDegenerateConnectivity (L : Type*) :
    ∃! C : Set L, IsDegenerateConnectivity C :=
  ⟨Set.univ, rfl, fun _ h ↦ isDegenerateConnectivity_iff.mp h⟩

/-- Uniqueness of absolute connectivity on a complete lattice `L`: any two absolute connectivities
in `L` both equal `absolutelyConnectedSet L` and hence coincide. -/
theorem IsAbsoluteConnectivity.unique {L : Type*} [CompleteLattice L] {C₁ C₂ : Set L}
    (h₁ : IsAbsoluteConnectivity C₁) (h₂ : IsAbsoluteConnectivity C₂) : C₁ = C₂ :=
  h₁.eq_absolutelyConnectedSet.trans h₂.eq_absolutelyConnectedSet.symm

end BottomTaxonomyDisjointness

/-! ### 2. Projections `π₁`, `π₂` and the Degenerate Embedding Adjunction `π₁ ⊣ Δ` -/

section ProjectionsAndDegenAdjunction
universe u

namespace Con

/-- First projection functor `π₁ : Con ⥤ JLat` mapping `(L, C)` to `L` and `f` to `f.toSupHom`. -/
def projLat : Con.{u} ⥤ JLat.{u} where obj X := JLat.of X; map f := f.toSupHom

@[simp] lemma projLat_map {X Y : Con.{u}} (f : X ⟶ Y) : projLat.map f = f.toSupHom := rfl

/-- For every `X : Con`, the induced subposet `↥X.conn` of connected elements is a chainmail. -/
instance instIsChainmailConn (X : Con.{u}) : IsChainmail ↥X.conn := X.isConnectivity.isChainmail
end Con

namespace JLat
/-- Degenerate-connectivity embedding functor `Δ : JLat ⥤ Con` equipping `L` with `Set.univ`. -/
def degenCon : JLat.{u} ⥤ Con.{u} where
  obj L := Con.of L Set.univ (isConnectivity_univ L); map f := ⟨f, Set.mapsTo_univ _ _⟩

@[simp] lemma conn_degenCon_obj (L : JLat.{u}) : (degenCon.obj L).conn = Set.univ := rfl
@[simp] lemma degenCon_map_apply {L M : JLat.{u}} (f : L ⟶ M) (x : L) :
    degenCon.map f x = f x := rfl

/-- Full faithfulness of `JLat.degenCon`. -/
def degenConFullyFaithful : degenCon.{u}.FullyFaithful where
  preimage f := f.toSupHom; map_preimage _ := (by ext; rfl); preimage_map _ := rfl

/-- Fullness of `JLat.degenCon`. -/
instance instFullDegenCon : degenCon.{u}.Full := degenConFullyFaithful.full
/-- Faithfulness of `JLat.degenCon`. -/
instance instFaithfulDegenCon : degenCon.{u}.Faithful := degenConFullyFaithful.faithful
end JLat

/-- Strict right-inverse identity `Δ ⋙ π₁ = 𝟭 JLat`. -/
@[simp] theorem degenCon_comp_projLat : JLat.degenCon.{u} ⋙ Con.projLat.{u} = 𝟭 JLat.{u} := rfl

/-- Canonical natural isomorphism `Δ ⋙ π₁ ≅ 𝟭 JLat`. -/
def degenConCompProjLatIso : JLat.degenCon.{u} ⋙ Con.projLat.{u} ≅ 𝟭 JLat.{u} :=
  NatIso.ofComponents (fun L ↦ Iso.refl L) (fun _ ↦ rfl)
@[simp] lemma degenConCompProjLatIso_hom_app (L : JLat.{u}) :
    degenConCompProjLatIso.hom.app L = 𝟙 L := rfl
@[simp] lemma degenConCompProjLatIso_inv_app (L : JLat.{u}) :
    degenConCompProjLatIso.inv.app L = 𝟙 L := rfl

/-- Adjunction `π₁ ⊣ Δ` (`Con.projLat ⊣ JLat.degenCon`): `π₁` is left adjoint to `Δ`. -/
def projLatAdjDegenCon : Con.projLat.{u} ⊣ JLat.degenCon.{u} where
  unit := { app := fun X ↦ ⟨sSupHom.id X, Set.mapsTo_univ _ _⟩ }; counit := { app := fun L ↦ 𝟙 L }
@[simp] lemma projLatAdjDegenCon_unit_app (X : Con.{u}) :
    projLatAdjDegenCon.unit.app X = ⟨sSupHom.id X, Set.mapsTo_univ _ _⟩ := rfl
@[simp] lemma projLatAdjDegenCon_counit_app (L : JLat.{u}) :
    projLatAdjDegenCon.counit.app L = 𝟙 L := rfl

/-- At `X : Con`, `projLatAdjDegenCon.unit.app X` is an isomorphism iff `X` is degenerate. -/
theorem isIso_projLatAdjDegenCon_unit_app_iff (X : Con.{u}) :
    IsIso (projLatAdjDegenCon.unit.app X) ↔ IsDegenerateConnectivity X.conn := by
  refine ⟨fun hiso ↦ isDegenerateConnectivity_iff.mpr (Set.eq_univ_of_forall fun x ↦ ?_),
    fun hdeg ↦ ⟨⟨⟨sSupHom.id X, fun x _ ↦ (isDegenerateConnectivity_iff.mp hdeg).symm ▸
      Set.mem_univ x⟩, by ext; rfl, by ext; rfl⟩⟩⟩
  let g : JLat.degenCon.obj (Con.projLat.obj X) ⟶ X := inv (projLatAdjDegenCon.unit.app X)
  have hgx : g x = x := DFunLike.congr_fun (IsIso.hom_inv_id (projLatAdjDegenCon.unit.app X)) x
  exact hgx ▸ g.map_mem (Set.mem_univ x)

namespace ConHom

/-- Restricts `f : ConHom C C'` (with `IsConnectivity C`) to `ChmHom ↥C ↥C'`. -/
def toChmHom {L L' : Type*} [CompleteLattice L] [CompleteLattice L'] {C : Set L} {C' : Set L'}
    (f : ConHom C C') (hC : IsConnectivity C) : ChmHom ↥C ↥C' where
  toFun c := ⟨f c.1, f.map_mem c.2⟩
  isLUB_image_of_isMail := fun M hM a ha ↦ by
    obtain ⟨a', ha'C, ha'_lub⟩ :=
      isSubchainmail_iff_forall_isMail_exists.mp (isConnectivity_iff.mp hC) hM
    have ha_sub : IsLUB M (⟨a', ha'C⟩ : ↥C) :=
      ⟨fun m hm ↦ ha'_lub.1 ⟨m, hm, rfl⟩,
       fun _ hb ↦ ha'_lub.2 (by rintro _ ⟨m, hm, rfl⟩; exact hb hm)⟩
    have hfa : f (a : L) = sSup ((fun x : ↥C ↦ f x.1) '' M) := by
      rw [(congrArg Subtype.val (ha.unique ha_sub)).trans ha'_lub.sSup_eq.symm, map_sSup,
        Set.image_image]
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨m, hm, rfl⟩; change f m.1 ≤ f a.1; exact hfa ▸ le_sSup ⟨m, hm, rfl⟩
    · change f a.1 ≤ b.1; exact hfa ▸ sSup_le (by rintro _ ⟨m, hm, rfl⟩; exact hb ⟨m, hm, rfl⟩)

@[simp] lemma coe_toChmHom_apply {L L' : Type*} [CompleteLattice L] [CompleteLattice L']
    {C : Set L} {C' : Set L'} (f : ConHom C C') (hC : IsConnectivity C) (c : ↥C) :
    ((f.toChmHom hC c : ↥C') : L') = f (c : L) := rfl
@[simp] lemma toChmHom_id {L : Type*} [CompleteLattice L] {C : Set L} (hC : IsConnectivity C) :
    (ConHom.id C).toChmHom hC = ChmHom.id ↥C := by ext; rfl
@[simp] lemma toChmHom_comp {L L' L'' : Type*} [CompleteLattice L] [CompleteLattice L']
    [CompleteLattice L''] {C : Set L} {C' : Set L'} {C'' : Set L''}
    (g : ConHom C' C'') (f : ConHom C C') (hC : IsConnectivity C) (hC' : IsConnectivity C') :
    (g.comp f).toChmHom hC = (g.toChmHom hC').comp (f.toChmHom hC) := by ext; rfl

end ConHom

/-- Second projection functor `π₂ : Con ⥤ Chm` sending `(L, C)` to the chainmail `↥C`. -/
def Con.projChm : Con.{u} ⥤ Chm.{u} where
  obj X := Chm.of ↥X.conn
  map {X _} f := f.toChmHom X.isConnectivity
  map_id X := ConHom.toChmHom_id X.isConnectivity
  map_comp f g := ConHom.toChmHom_comp g f _ _

@[simp] lemma Con.val_projChm_map_apply {X Y : Con.{u}} (f : X ⟶ Y) (c : ↥X.conn) :
    (Con.projChm.map f c).1 = f c.1 := rfl

end ProjectionsAndDegenAdjunction

/-! ### 3. Exterior Functor `𝓓 : Chm ⥤ Con` via Down-Closed Subchainmails -/

section ExteriorFunctor
universe u

private lemma isMail_image_subtypeVal {α : Type*} [PartialOrder α] {S : Set α} {M : Set ↥S}
    (hM : IsMail M) : IsMail ((↑) '' M : Set α) := by
  obtain ⟨⟨m₀, hm₀⟩, q, hq⟩ := isMail_iff.mp hM
  exact isMail_iff.mpr ⟨⟨m₀.1, m₀, hm₀, rfl⟩, q.1, by rintro _ ⟨m, hm, rfl⟩; exact hq m hm⟩

/-- Pulling back a lower set along a chainmail morphism yields a lower set. -/
theorem ChmHom.isLowerSet_preimage {Γ Γ' : Type*} [PartialOrder Γ] [PartialOrder Γ']
    (f : ChmHom Γ Γ') {U : Set Γ'} (hU : IsLowerSet U) : IsLowerSet (f ⁻¹' U) :=
  hU.preimage f.monotone

/-- Pulling back a subchainmail of `Γ'` along `f : ChmHom Γ Γ'` yields a subchainmail of `Γ`. -/
theorem ChmHom.isSubchainmail_preimage {Γ Γ' : Type*} [PartialOrder Γ] [IsChainmail Γ]
    [PartialOrder Γ'] [IsChainmail Γ'] (f : ChmHom Γ Γ') {U : Set Γ'} (hU : IsSubchainmail U) :
    IsSubchainmail (f ⁻¹' U) := by
  rw [isSubchainmail_iff_forall_isMail]
  intro M hM a ha
  obtain ⟨⟨m₀, hm₀⟩, q, hq⟩ := isMail_iff.mp hM
  let g : ↥(f ⁻¹' U) → ↥U := fun x ↦ ⟨f x.1, x.2⟩
  have hgM : IsMail (g '' M) := isMail_iff.mpr
    ⟨⟨g m₀, m₀, hm₀, rfl⟩, g q, by rintro _ ⟨m, hm, rfl⟩; exact f.monotone (hq m hm)⟩
  have himg : ((↑) '' (g '' M) : Set Γ') = f '' ((↑) '' M : Set Γ) := by
    ext y; simp only [g, Set.mem_image, exists_exists_and_eq_and]
  exact isSubchainmail_iff_forall_isMail.mp hU hgM
    (himg ▸ f.isLUB_image_of_isMail (isMail_image_subtypeVal hM) ha)

namespace Exterior

section PartialOrderHelpers
variable {Γ Γ' : Type*} [PartialOrder Γ] [PartialOrder Γ']

/-- A singleton `{x}` lies below `E : Exterior Γ` iff `x ∈ E.downSet`. -/
@[grind =] theorem singleton_le_iff_mem_downSet {x : Γ} {E : Exterior Γ} :
    singleton x ≤ E ↔ x ∈ E.downSet := by simp [le_iff, mem_downSet_iff]

/-- Preimage of `E.downSet` under `f : ChmHom Γ Γ'` is a lower set in `Γ`. -/
theorem isLowerSet_preimage_downSet (f : ChmHom Γ Γ') (E : Exterior Γ') :
    IsLowerSet (f ⁻¹' E.downSet) := f.isLowerSet_preimage E.isLowerSet_downSet

end PartialOrderHelpers

section MapChmHom
variable {Γ Γ' Γ'' : Type*} [PartialOrder Γ] [IsChainmail Γ] [PartialOrder Γ'] [IsChainmail Γ']
  [PartialOrder Γ''] [IsChainmail Γ'']

/-- Preimage of `E.downSet` under `f : ChmHom Γ Γ'` is a subchainmail of `Γ`. -/
theorem isSubchainmail_preimage_downSet (f : ChmHom Γ Γ') (E : Exterior Γ') :
    IsSubchainmail (f ⁻¹' E.downSet) := f.isSubchainmail_preimage E.isSubchainmail_downSet

/-- Right Galois adjoint `Exterior Γ' → Exterior Γ` pulling back down-closed subchainmails along
`f : ChmHom Γ Γ'`. -/
noncomputable def pullbackChmHom (f : ChmHom Γ Γ') (E : Exterior Γ') : Exterior Γ :=
  (exteriorOrderIsoLowerSubchainmail Γ).symm
    ⟨f ⁻¹' E.downSet, isLowerSet_preimage_downSet f E, isSubchainmail_preimage_downSet f E⟩

@[simp] lemma downSet_pullbackChmHom (f : ChmHom Γ Γ') (E : Exterior Γ') :
    (pullbackChmHom f E).downSet = f ⁻¹' E.downSet :=
  downSet_maxJoinExterior (isLowerSet_preimage_downSet f E) (isSubchainmail_preimage_downSet f E)

/-- Order characterization `D ≤ pullbackChmHom f E ↔ D.downSet ⊆ f ⁻¹' E.downSet`. -/
theorem le_pullbackChmHom_iff (f : ChmHom Γ Γ') {D : Exterior Γ} {E : Exterior Γ'} :
    D ≤ pullbackChmHom f E ↔ D.downSet ⊆ f ⁻¹' E.downSet := by
  rw [← downSet_le_downSet_iff, downSet_pullbackChmHom]

omit [IsChainmail Γ] in
private lemma iSup_singleton_le_iff_downSet_subset (f : ChmHom Γ Γ') {D : Exterior Γ}
    {E : Exterior Γ'} :
    (⨆ d ∈ (D : Set Γ), singleton (f d)) ≤ E ↔ D.downSet ⊆ f ⁻¹' E.downSet := by
  rw [iSup₂_le_iff]; simp only [singleton_le_iff_mem_downSet]
  refine ⟨fun h x hx ↦ ?_, fun h d hd ↦ h (D.subset_downSet hd)⟩
  obtain ⟨d, hd, hxd⟩ := mem_downSet_iff.mp hx
  exact isLowerSet_preimage_downSet f E hxd (h d hd)

private lemma iSup_singleton_galoisConnection (f : ChmHom Γ Γ') :
    GaloisConnection (fun D : Exterior Γ ↦ ⨆ d ∈ (D : Set Γ), singleton (f d))
      (pullbackChmHom f) :=
  fun _ _ ↦ (iSup_singleton_le_iff_downSet_subset f).trans (le_pullbackChmHom_iff f).symm

/-- Connectivity-lattice morphism `Exterior.mapChmHom f` induced on exteriors by `f : ChmHom Γ Γ'`,
sending `D : Exterior Γ` to `⨆ d ∈ (D : Set Γ), Exterior.singleton (f d)`. -/
noncomputable def mapChmHom (f : ChmHom Γ Γ') :
    ConHom (Set.range (singleton : Γ → Exterior Γ))
      (Set.range (singleton : Γ' → Exterior Γ')) where
  toSupHom :=
    { toFun := fun D ↦ ⨆ d ∈ (D : Set Γ), singleton (f d)
      map_sSup' := fun S ↦ by rw [(iSup_singleton_galoisConnection f).l_sSup, sSup_image] }
  mapsTo := by
    rintro _ ⟨x, rfl⟩; refine ⟨f x, ?_⟩
    change singleton (f x) = ⨆ d ∈ (singleton x : Set Γ), singleton (f d); simp

lemma mapChmHom_apply (f : ChmHom Γ Γ') (D : Exterior Γ) :
    mapChmHom f D = ⨆ d ∈ (D : Set Γ), singleton (f d) := rfl

/-- Order characterization `mapChmHom f D ≤ E ↔ D.downSet ⊆ f ⁻¹' E.downSet`. -/
theorem mapChmHom_le_iff_downSet_subset (f : ChmHom Γ Γ') {D : Exterior Γ} {E : Exterior Γ'} :
    mapChmHom f D ≤ E ↔ D.downSet ⊆ f ⁻¹' E.downSet := iSup_singleton_le_iff_downSet_subset f

/-- Galois connection `Exterior.mapChmHom f ⊣ Exterior.pullbackChmHom f`. -/
theorem mapChmHom_galoisConnection (f : ChmHom Γ Γ') :
    GaloisConnection (mapChmHom f) (pullbackChmHom f) := iSup_singleton_galoisConnection f

/-- Down-closed subchainmail intersection formula: `(mapChmHom f D).downSet` equals the
intersection of all down-closed subchainmails of `Γ'` containing `f '' D.downSet`. -/
theorem downSet_mapChmHom_eq_sInter (f : ChmHom Γ Γ') (D : Exterior Γ) :
    (mapChmHom f D).downSet =
      ⋂₀ {U : Set Γ' | IsLowerSet U ∧ IsSubchainmail U ∧ f '' D.downSet ⊆ U} := by
  let 𝓕 : Set (Set Γ') := {U : Set Γ' | IsLowerSet U ∧ IsSubchainmail U ∧ f '' D.downSet ⊆ U}
  have hmem : (mapChmHom f D).downSet ∈ 𝓕 :=
    ⟨(mapChmHom f D).isLowerSet_downSet, (mapChmHom f D).isSubchainmail_downSet,
      Set.image_subset_iff.mpr ((mapChmHom_le_iff_downSet_subset f).mp le_rfl)⟩
  have hlow : IsLowerSet (⋂₀ 𝓕) := isLowerSet_sInter fun _ hU ↦ hU.1
  have hsub : IsSubchainmail (⋂₀ 𝓕) := isSubchainmail_sInter fun _ hU ↦ hU.2.1
  have hcont : f '' D.downSet ⊆ ⋂₀ 𝓕 := Set.subset_sInter fun _ hU ↦ hU.2.2
  let E₀ : Exterior Γ' := (exteriorOrderIsoLowerSubchainmail Γ').symm ⟨⋂₀ 𝓕, hlow, hsub⟩
  have hE₀ : E₀.downSet = ⋂₀ 𝓕 := downSet_maxJoinExterior hlow hsub
  have hle : mapChmHom f D ≤ E₀ :=
    (mapChmHom_le_iff_downSet_subset f).mpr (Set.image_subset_iff.mp (hE₀.symm ▸ hcont))
  exact Set.Subset.antisymm (hE₀ ▸ downSet_mono hle) (Set.sInter_subset_of_mem hmem)

/-- Action of `Exterior.mapChmHom f` on connected singletons. -/
@[simp] theorem mapChmHom_singleton (f : ChmHom Γ Γ') (x : Γ) :
    mapChmHom f (singleton x) = singleton (f x) := by rw [mapChmHom_apply]; simp

/-- Identity preservation for `Exterior.mapChmHom`. -/
@[simp] theorem mapChmHom_id :
    mapChmHom (ChmHom.id Γ) = ConHom.id (Set.range (singleton : Γ → Exterior Γ)) := by
  refine ConHom.ext (sSupHom.ext fun D ↦ le_antisymm
    ((mapChmHom_le_iff_downSet_subset (ChmHom.id Γ)).mpr Set.Subset.rfl) ?_)
  rw [ConHom.coe_toSupHom, ConHom.id_apply, ← downSet_le_downSet_iff]
  exact (mapChmHom_le_iff_downSet_subset (ChmHom.id Γ)).mp le_rfl

/-- Composition preservation for `Exterior.mapChmHom`. -/
theorem mapChmHom_comp (g : ChmHom Γ' Γ'') (f : ChmHom Γ Γ') :
    mapChmHom (g.comp f) = (mapChmHom g).comp (mapChmHom f) := by
  refine ConHom.ext (sSupHom.ext fun D ↦ ?_)
  have hiff : ∀ E : Exterior Γ'',
      mapChmHom (g.comp f) D ≤ E ↔ mapChmHom g (mapChmHom f D) ≤ E := fun E ↦ by
    rw [mapChmHom_le_iff_downSet_subset, mapChmHom_le_iff_downSet_subset]
    change D.downSet ⊆ f ⁻¹' (g ⁻¹' E.downSet) ↔ (mapChmHom f D).downSet ⊆ g ⁻¹' E.downSet
    rw [← downSet_pullbackChmHom g E, ← mapChmHom_le_iff_downSet_subset f, downSet_le_downSet_iff]
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

end MapChmHom
end Exterior

namespace Chm

/-- Exterior functor `𝓓 : Chm ⥤ Con` equipping `Exterior Γ` with `Set.range Exterior.singleton`
and acting on morphisms via `Exterior.mapChmHom`. -/
noncomputable def exteriorCon : Chm.{u} ⥤ Con.{u} where
  obj Γ := Con.of (Exterior Γ) (Set.range (Exterior.singleton : Γ → Exterior Γ))
    (exterior_isAbsoluteConnectivity_range_singleton Γ).isConnectivity
  map f := Exterior.mapChmHom f
  map_id _ := Exterior.mapChmHom_id; map_comp f g := Exterior.mapChmHom_comp g f

@[simp] lemma conn_exteriorCon_obj (Γ : Chm.{u}) :
    (exteriorCon.obj Γ).conn = Set.range (Exterior.singleton : Γ → Exterior Γ) := rfl
@[simp] lemma exteriorCon_map {Γ Γ' : Chm.{u}} (f : Γ ⟶ Γ') :
    exteriorCon.map f = Exterior.mapChmHom f := rfl

/-- Every object in the image of `Chm.exteriorCon` is an absolute connectivity lattice. -/
theorem isAbsoluteConnectivity_exteriorCon_obj (Γ : Chm.{u}) :
    IsAbsoluteConnectivity (exteriorCon.obj Γ).conn :=
  exterior_isAbsoluteConnectivity_range_singleton Γ

/-- `(Chm.exteriorCon.obj Γ).conn` equals `absolutelyConnectedSet (Exterior Γ)`. -/
theorem conn_exteriorCon_obj_eq_absolutelyConnectedSet (Γ : Chm.{u}) :
    (exteriorCon.obj Γ).conn = absolutelyConnectedSet (Exterior Γ) :=
  (absolutelyConnectedSet_exterior_eq_range_singleton Γ).symm
end Chm
end ExteriorFunctor

/-! ### 4. Exterior Adjunction `𝓓 ⊣ π₂` and Induced Equivalence `AbsCon ≌ Chm` -/

section ExteriorAdjunctionAndEquivalence
universe u

/-- Chainmail morphism `ChmHom α β` induced by an order isomorphism `e : α ≃o β`. -/
def ChmHom.ofOrderIso {α β : Type*} [PartialOrder α] [PartialOrder β] (e : α ≃o β) :
    ChmHom α β where
  toFun := e
  isLUB_image_of_isMail := fun _ _ _ ha ↦ by rw [e.isLUB_image, e.symm_apply_apply]; exact ha
@[simp] lemma ChmHom.coe_ofOrderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) : ⇑(ChmHom.ofOrderIso e) = ⇑e := rfl

namespace Chm
/-- Categorical isomorphism in `Chm` induced by an order isomorphism `Γ₁ ≃o Γ₂`. -/
def isoOfOrderIso {Γ₁ Γ₂ : Chm.{u}} (e : Γ₁ ≃o Γ₂) : Γ₁ ≅ Γ₂ where
  hom := ChmHom.ofOrderIso e; inv := ChmHom.ofOrderIso e.symm
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

/-- Order isomorphism `Γ₁ ≃o Γ₂` extracted from a categorical isomorphism `i : Γ₁ ≅ Γ₂` in `Chm`. -/
def orderIsoOfIso {Γ₁ Γ₂ : Chm.{u}} (i : Γ₁ ≅ Γ₂) : Γ₁ ≃o Γ₂ where
  toFun := i.hom; invFun := i.inv
  left_inv x := DFunLike.congr_fun i.hom_inv_id x
  right_inv y := DFunLike.congr_fun i.inv_hom_id y
  map_rel_iff' := by
    intro x y; change i.hom x ≤ i.hom y ↔ x ≤ y
    refine ⟨fun h ↦ ?_, fun h ↦ i.hom.monotone h⟩
    have hinv := i.inv.monotone h
    have hx : i.inv (i.hom x) = x := DFunLike.congr_fun i.hom_inv_id x
    have hy : i.inv (i.hom y) = y := DFunLike.congr_fun i.hom_inv_id y
    rwa [hx, hy] at hinv

/-- Two bundled chainmails are isomorphic in `Chm` if and only if they are order-isomorphic. -/
theorem nonempty_iso_iff_nonempty_orderIso {Γ₁ Γ₂ : Chm.{u}} :
    Nonempty (Γ₁ ≅ Γ₂) ↔ Nonempty (Γ₁ ≃o Γ₂) :=
  ⟨fun ⟨i⟩ ↦ ⟨orderIsoOfIso i⟩, fun ⟨e⟩ ↦ ⟨isoOfOrderIso e⟩⟩
end Chm

namespace Con
/-- Order isomorphism `X ≃o Y` between underlying complete lattices extracted from `i : X ≅ Y` in
`Con`. -/
def orderIsoOfIso {X Y : Con.{u}} (i : X ≅ Y) : X ≃o Y where
  toFun := i.hom; invFun := i.inv
  left_inv x := DFunLike.congr_fun i.hom_inv_id x
  right_inv y := DFunLike.congr_fun i.inv_hom_id y
  map_rel_iff' := by
    intro x y; change i.hom x ≤ i.hom y ↔ x ≤ y
    refine ⟨fun h ↦ ?_, fun h ↦ OrderHomClass.mono i.hom.toSupHom h⟩
    have hinv : i.inv (i.hom x) ≤ i.inv (i.hom y) := OrderHomClass.mono i.inv.toSupHom h
    have hx : i.inv (i.hom x) = x := DFunLike.congr_fun i.hom_inv_id x
    have hy : i.inv (i.hom y) = y := DFunLike.congr_fun i.hom_inv_id y
    rwa [hx, hy] at hinv

/-- Left Galois adjoint `connAdjLeft X.conn` bundled as an `sSupHom (Exterior ↥X.conn) X`. -/
noncomputable def connAdjLeftSupHom (X : Con.{u}) : sSupHom (Exterior ↥X.conn) X where
  toFun := connAdjLeft X.conn
  map_sSup' S := by rw [X.isConnectivity.galoisConnection.l_sSup, sSup_image]

@[simp] lemma coe_connAdjLeftSupHom (X : Con.{u}) :
    ⇑(connAdjLeftSupHom X) = connAdjLeft X.conn := rfl

/-- Counit component `ε_X : 𝓓(π₂(X)) ⟶ X` in `Con` with underlying map `connAdjLeft X.conn`. -/
noncomputable def counitApp (X : Con.{u}) :
    Chm.exteriorCon.obj (Con.projChm.obj X) ⟶ X where
  toSupHom := connAdjLeftSupHom X
  mapsTo := by
    rintro _ ⟨c, rfl⟩; let c' : ↥X.conn := c
    change connAdjLeft X.conn (Exterior.singleton c') ∈ X.conn
    rw [connAdjLeft_singleton]; exact c'.2

@[simp] lemma counitApp_apply (X : Con.{u}) (D : Exterior ↥X.conn) :
    counitApp X D = connAdjLeft X.conn D := rfl

end Con

/-- Unit component `η_Γ : Γ ⟶ π₂(𝓓(Γ))` in `Chm` sending `x : Γ` to `⟨Exterior.singleton x, _⟩`. -/
noncomputable def Chm.unitApp (Γ : Chm.{u}) :
    Γ ⟶ Con.projChm.obj (Chm.exteriorCon.obj Γ) :=
  ChmHom.ofOrderIso (exteriorRangeSingletonOrderIso Γ).symm

@[simp] lemma Chm.unitApp_apply (Γ : Chm.{u}) (x : Γ) :
    Chm.unitApp Γ x = ⟨Exterior.singleton x, ⟨x, rfl⟩⟩ := rfl

/-- Exterior-projection adjunction `𝓓 ⊣ π₂` (`Chm.exteriorCon ⊣ Con.projChm`): `𝓓` is left adjoint
to `π₂`, with unit `x ↦ ⟨Exterior.singleton x, _⟩` and counit `connAdjLeft`. -/
noncomputable def exteriorAdjProjChm : Chm.exteriorCon.{u} ⊣ Con.projChm.{u} where
  unit :=
    { app := Chm.unitApp
      naturality := fun _ _ f ↦ by
        ext x; exact Subtype.ext (Exterior.mapChmHom_singleton f x).symm }
  counit :=
    { app := Con.counitApp
      naturality := fun X Y g ↦ by
        refine Con.hom_ext fun D ↦ ?_
        let D₁ : Exterior ↥X.conn := D
        let g' : sSupHom X Y := g.toSupHom
        change Con.connAdjLeftSupHom Y (Exterior.mapChmHom (g.toChmHom X.isConnectivity) D₁) =
          g' (connAdjLeft X.conn D₁)
        rw [Exterior.mapChmHom_apply, map_iSup₂ (Con.connAdjLeftSupHom Y)]
        simp only [Con.coe_connAdjLeftSupHom, connAdjLeft_singleton, ConHom.coe_toChmHom_apply]
        rw [connAdjLeft_def, Exterior.toAmbientSet_def, map_sSup g', Set.image_image, sSup_image]
        rfl }
  left_triangle_components Γ := by
    refine Con.hom_ext fun D ↦ ?_
    let D' : Exterior Γ := D
    let u : ChmHom Γ ↥(Chm.exteriorCon.obj Γ).conn := Chm.unitApp Γ
    change Con.connAdjLeftSupHom (Chm.exteriorCon.obj Γ) (Exterior.mapChmHom u D') = D'
    rw [Exterior.mapChmHom_apply, map_iSup₂ (Con.connAdjLeftSupHom (Chm.exteriorCon.obj Γ))]
    simp only [Con.coe_connAdjLeftSupHom, connAdjLeft_singleton]
    change (⨆ d ∈ (D' : Set Γ), Exterior.singleton d) = D'
    rw [← sSup_image, Exterior.sSup_singleton_image_coe]
  right_triangle_components X := by ext c; exact Subtype.ext (connAdjLeft_singleton X.conn c)

@[simp] lemma exteriorAdjProjChm_unit_app (Γ : Chm.{u}) :
    exteriorAdjProjChm.unit.app Γ = Chm.unitApp Γ := rfl
@[simp] lemma exteriorAdjProjChm_counit_app (X : Con.{u}) :
    exteriorAdjProjChm.counit.app X = Con.counitApp X := rfl

/-- Every component of `exteriorAdjProjChm.unit` is an isomorphism in `Chm`. -/
instance isIso_exteriorAdjProjChm_unit_app (Γ : Chm.{u}) :
    IsIso (exteriorAdjProjChm.unit.app Γ) :=
  ⟨⟨ChmHom.ofOrderIso (exteriorRangeSingletonOrderIso Γ),
    by ext x; exact exteriorRangeSingletonOrderIso_singleton x,
    by ext D; exact Subtype.ext (singleton_exteriorRangeSingletonOrderIso D)⟩⟩

/-- The unit of `exteriorAdjProjChm` is a natural isomorphism. -/
instance isIso_exteriorAdjProjChm_unit : IsIso exteriorAdjProjChm.{u}.unit :=
  NatIso.isIso_of_isIso_app _

/-- Natural isomorphism `𝓓 ⋙ π₂ ≅ 𝟭 Chm` witnessing that `𝓓` is a left inverse (up to isomorphism)
of `π₂`. -/
noncomputable def exteriorConCompProjChmIso :
    Chm.exteriorCon.{u} ⋙ Con.projChm.{u} ≅ 𝟭 Chm.{u} where
  hom :=
    { app := fun Γ ↦ ChmHom.ofOrderIso (exteriorRangeSingletonOrderIso Γ)
      naturality := fun Γ Γ' f ↦ by
        ext D; obtain ⟨x, hx⟩ := D.2
        have hD : D = ⟨Exterior.singleton x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
        subst hD
        change exteriorRangeSingletonOrderIso Γ' ⟨Exterior.mapChmHom f (Exterior.singleton x), _⟩ =
          f (exteriorRangeSingletonOrderIso Γ ⟨Exterior.singleton x, ⟨x, rfl⟩⟩)
        simp [Exterior.mapChmHom_singleton] }
  inv := exteriorAdjProjChm.unit
  hom_inv_id := by ext Γ D; exact Subtype.ext (singleton_exteriorRangeSingletonOrderIso D)
  inv_hom_id := by ext Γ x; exact exteriorRangeSingletonOrderIso_singleton x

@[simp] lemma exteriorConCompProjChmIso_hom_app (Γ : Chm.{u}) :
    exteriorConCompProjChmIso.hom.app Γ = ChmHom.ofOrderIso (exteriorRangeSingletonOrderIso Γ) :=
  rfl
@[simp] lemma exteriorConCompProjChmIso_inv_app (Γ : Chm.{u}) :
    exteriorConCompProjChmIso.inv.app Γ = Chm.unitApp Γ := rfl

/-- Full faithfulness of `Chm.exteriorCon` (`𝓓 : Chm ⥤ Con`). -/
noncomputable def Chm.exteriorConFullyFaithful : Chm.exteriorCon.{u}.FullyFaithful where
  preimage {Γ Γ'} g :=
    Chm.unitApp Γ ≫ Con.projChm.map g ≫ exteriorConCompProjChmIso.hom.app Γ'
  map_preimage {Γ Γ'} g := by
    refine ConHom.ext (sSupHom.ext fun D ↦ ?_)
    let D' : Exterior Γ := D
    let g' : sSupHom (Exterior Γ) (Exterior Γ') := g.toSupHom
    change (⨆ d ∈ (D' : Set Γ), Exterior.singleton
        (exteriorRangeSingletonOrderIso Γ' ⟨g' (Exterior.singleton d), g.map_mem ⟨d, rfl⟩⟩)) = g' D'
    simp only [singleton_exteriorRangeSingletonOrderIso]
    conv_rhs => rw [← Exterior.sSup_singleton_image_coe D', map_sSup g', Set.image_image,
      sSup_image]
  preimage_map {Γ Γ'} f := by
    ext x
    change exteriorRangeSingletonOrderIso Γ' ⟨Exterior.mapChmHom f (Exterior.singleton x), _⟩ = f x
    simp [Exterior.mapChmHom_singleton]

/-- Fullness of `Chm.exteriorCon`. -/
instance Chm.instFullExteriorCon : Chm.exteriorCon.{u}.Full := Chm.exteriorConFullyFaithful.full

/-- Faithfulness of `Chm.exteriorCon`. -/
instance Chm.instFaithfulExteriorCon : Chm.exteriorCon.{u}.Faithful :=
  Chm.exteriorConFullyFaithful.faithful

/-- Inverse morphism `X ⟶ 𝓓(π₂(X))` in `Con` induced by `connAdjRight X.isConnectivity` when
`X.conn` is an absolute connectivity. -/
noncomputable def IsAbsoluteConnectivity.counitInvHom {X : Con.{u}}
    (habs : IsAbsoluteConnectivity X.conn) :
    X ⟶ Chm.exteriorCon.obj (Con.projChm.obj X) where
  toSupHom :=
    { toFun := connAdjRight X.isConnectivity
      map_sSup' := fun S ↦ by
        change habs.connAdjOrderIso.symm (sSup S) = sSup (habs.connAdjOrderIso.symm '' S)
        rw [map_sSup, sSup_image] }
  mapsTo := fun x hx ↦ ⟨⟨x, hx⟩, (connAdjRight_coe X.isConnectivity ⟨x, hx⟩).symm⟩

@[simp] lemma IsAbsoluteConnectivity.counitInvHom_apply {X : Con.{u}}
    (habs : IsAbsoluteConnectivity X.conn) (x : X) :
    habs.counitInvHom x = connAdjRight X.isConnectivity x := rfl

/-- At `X : Con`, `exteriorAdjProjChm.counit.app X` is an isomorphism in `Con` iff
`IsAbsoluteConnectivity X.conn`. -/
theorem isIso_counit_app_iff_isAbsoluteConnectivity (X : Con.{u}) :
    IsIso (exteriorAdjProjChm.counit.app X) ↔ IsAbsoluteConnectivity X.conn := by
  refine ⟨fun hiso ↦ ?_, fun habs ↦ ⟨⟨habs.counitInvHom,
    by ext D; exact habs.leftInverse_connAdjRight D,
    by ext x; exact habs.rightInverse_connAdjRight x⟩⟩⟩
  let e : Exterior ↥X.conn ≃o X := Con.orderIsoOfIso (asIso (exteriorAdjProjChm.counit.app X))
  exact isAbsoluteConnectivity_iff.mpr ⟨X.isConnectivity, e, rfl⟩

/-- Full subcategory `AbsCon` of `Con` consisting of absolute connectivity lattices, reusing the
canonical bundled carrier `AbsConLat`. -/
abbrev AbsCon : Type (u + 1) := AbsConLat.{u}

namespace AbsCon

/-- Full-subcategory `LargeCategory` instance on `AbsCon` inherited from `Con`. -/
instance instCategory : LargeCategory AbsCon.{u} where
  Hom A B := ConHom A.conn B.conn; id A := ConHom.id A.conn; comp f g := g.comp f

/-- `FunLike` instance on `AbsCon` hom-types. -/
instance instFunLikeHom (A B : AbsCon.{u}) : FunLike (A ⟶ B) A B :=
  inferInstanceAs (FunLike (ConHom A.conn B.conn) A B)

@[ext] lemma hom_ext {A B : AbsCon.{u}} {f g : A ⟶ B} (h : ∀ x : A, f x = g x) : f = g :=
  ConHom.ext (sSupHom.ext h)

/-- Fully faithful forgetful functor `AbsCon ⥤ Con`. -/
def forgetToCon : AbsCon.{u} ⥤ Con.{u} where obj A := A.toCon; map f := f

/-- Full faithfulness of `AbsCon.forgetToCon`. -/
def forgetToConFullyFaithful : forgetToCon.{u}.FullyFaithful where
  preimage f := f; map_preimage _ := rfl; preimage_map _ := rfl

/-- Fullness of `AbsCon.forgetToCon`. -/
instance instFullForgetToCon : forgetToCon.{u}.Full := forgetToConFullyFaithful.full
/-- Faithfulness of `AbsCon.forgetToCon`. -/
instance instFaithfulForgetToCon : forgetToCon.{u}.Faithful := forgetToConFullyFaithful.faithful

/-- Connected-elements functor `AbsCon ⥤ Chm` restricting `Con.projChm`. -/
def projChm : AbsCon.{u} ⥤ Chm.{u} := forgetToCon.{u} ⋙ Con.projChm.{u}

/-- Categorical isomorphism in `AbsCon` induced by an order isomorphism `e : A ≃o B`. -/
def isoOfOrderIso {A B : AbsCon.{u}} (e : A ≃o B) : A ≅ B where
  hom :=
    { toSupHom := { toFun := e, map_sSup' := fun S ↦ by rw [map_sSup, sSup_image] }
      mapsTo := fun x hx ↦ by rw [← A.orderIso_image_conn e]; exact ⟨x, hx, rfl⟩ }
  inv :=
    { toSupHom := { toFun := e.symm, map_sSup' := fun S ↦ by rw [map_sSup, sSup_image] }
      mapsTo := fun y hy ↦ by rw [← B.orderIso_image_conn e.symm]; exact ⟨y, hy, rfl⟩ }
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

/-- Two objects of `AbsCon` are categorically isomorphic iff their underlying complete lattices are
order-isomorphic. -/
theorem nonempty_iso_iff_nonempty_orderIso {A B : AbsCon.{u}} :
    Nonempty (A ≅ B) ↔ Nonempty (A ≃o B) :=
  ⟨fun ⟨i⟩ ↦ ⟨Con.orderIsoOfIso (forgetToCon.mapIso i)⟩, fun ⟨e⟩ ↦ ⟨isoOfOrderIso e⟩⟩

end AbsCon

/-- Lifted exterior functor `Chm ⥤ AbsCon` landing in absolute connectivity lattices. -/
noncomputable def Chm.exteriorAbsCon : Chm.{u} ⥤ AbsCon.{u} where
  obj Γ := AbsConLat.of (Exterior Γ) (Set.range (Exterior.singleton : Γ → Exterior Γ))
    (exterior_isAbsoluteConnectivity_range_singleton Γ)
  map f := Chm.exteriorCon.map f
  map_id := Chm.exteriorCon.map_id; map_comp f g := Chm.exteriorCon.map_comp f g

/-- Equivalence of categories `AbsCon ≌ Chm` induced by restricting `𝓓 ⊣ π₂`
(`exteriorAdjProjChm`) to the full subcategory of absolute connectivity lattices. -/
noncomputable def absConEquivalenceChm : AbsCon.{u} ≌ Chm.{u} :=
  CategoryTheory.Equivalence.mk AbsCon.projChm.{u} Chm.exteriorAbsCon.{u}
    (NatIso.ofComponents
      (fun A ↦
        { hom := IsAbsoluteConnectivity.counitInvHom (X := A.toCon) A.isAbsolute
          inv := Con.counitApp A.toCon
          hom_inv_id := by ext x; exact A.isAbsolute.rightInverse_connAdjRight x
          inv_hom_id := by ext D; exact A.isAbsolute.leftInverse_connAdjRight D })
      (fun {A B} f ↦ by
        have hnat := exteriorAdjProjChm.counit.naturality (AbsCon.forgetToCon.map f)
        ext x
        let iA := IsAbsoluteConnectivity.counitInvHom (X := A.toCon) A.isAbsolute
        let iB := IsAbsoluteConnectivity.counitInvHom (X := B.toCon) B.isAbsolute
        have h1 : Con.counitApp B.toCon (iB (f x)) = f x :=
          B.isAbsolute.rightInverse_connAdjRight (f x)
        have h2 : Con.counitApp B.toCon
            (Chm.exteriorCon.map (Con.projChm.map (AbsCon.forgetToCon.map f)) (iA x)) =
            f (Con.counitApp A.toCon (iA x)) := DFunLike.congr_fun hnat (iA x)
        have hax : Con.counitApp A.toCon (iA x) = x := A.isAbsolute.rightInverse_connAdjRight x
        rw [hax] at h2
        exact B.isAbsolute.leftInverse_connAdjRight.injective (h1.trans h2.symm)))
    exteriorConCompProjChmIso.{u}

/-- Bijection between isomorphism classes of absolute connectivity lattices and chainmails induced
directly by `absConEquivalenceChm`. -/
noncomputable def absConEquivalenceChmIsoEquiv :
    Quotient AbsConLat.isoSetoid.{u} ≃ Quotient Chm.isoSetoid.{u} where
  toFun := Quotient.map absConEquivalenceChm.functor.obj fun _ _ ⟨e⟩ ↦
    Chm.nonempty_iso_iff_nonempty_orderIso.mp
      ⟨absConEquivalenceChm.functor.mapIso (AbsCon.isoOfOrderIso e)⟩
  invFun := Quotient.map absConEquivalenceChm.inverse.obj fun _ _ ⟨e⟩ ↦
    AbsCon.nonempty_iso_iff_nonempty_orderIso.mp
      ⟨absConEquivalenceChm.inverse.mapIso (Chm.isoOfOrderIso e)⟩
  left_inv := Quotient.ind fun A ↦ Quotient.sound <|
    AbsCon.nonempty_iso_iff_nonempty_orderIso.mp ⟨(absConEquivalenceChm.unitIso.app A).symm⟩
  right_inv := Quotient.ind fun Γ ↦ Quotient.sound <|
    Chm.nonempty_iso_iff_nonempty_orderIso.mp ⟨absConEquivalenceChm.counitIso.app Γ⟩

/-- The isomorphism-class bijection induced by `absConEquivalenceChm` coincides with
`absConLatIsoEquivChmIso`. -/
theorem absConEquivalenceChmIsoEquiv_eq_absConLatIsoEquivChmIso :
    absConEquivalenceChmIsoEquiv.{u} = absConLatIsoEquivChmIso.{u} := by
  ext q; induction q using Quotient.ind; rfl

end ExteriorAdjunctionAndEquivalence

/-! ### 5. Taxonomy of Chainmails: Atom Chainmails of Complete Atomic Boolean Algebras -/

section TaxonomyOfChainmails
universe u

/-- A whole poset `Set.univ : Set P` is totally mail-disconnected iff `x ≤ y → x = y`. -/
theorem isTotallyMailDisconnected_univ_iff_forall_le_eq {P : Type*} [PartialOrder P] :
    IsTotallyMailDisconnected (Set.univ : Set P) ↔ ∀ ⦃x y : P⦄, x ≤ y → x = y := by
  rw [isTotallyMailDisconnected_iff]
  exact ⟨fun h x y hxy ↦ h (Set.mem_univ x) (Set.mem_univ y) ⟨x, le_rfl, hxy⟩,
    fun h _ _ _ _ ⟨_, hqx, hqy⟩ ↦ (h hqx).symm.trans (h hqy)⟩

/-- In any complete atomic Boolean algebra `B`, `absolutelyConnectedSet B = {a : B | IsAtom a}`. -/
theorem completeAtomicBooleanAlgebra_absolutelyConnectedSet_eq_setOf_isAtom (B : Type*)
    [CompleteAtomicBooleanAlgebra B] : absolutelyConnectedSet B = {a : B | IsAtom a} := by
  ext a; rw [mem_absolutelyConnectedSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun ha ↦ ?_, fun ha ↦ frame_isAbsolutelyConnected_iff_isCondE3.mpr (isAtom_isCondE3 ha)⟩
  obtain ⟨S, hS_lub, hS_atoms⟩ := IsAtomistic.isLUB_atoms a
  have hS_dis : IsTotallyMailDisconnectedIn {x : B | x ≠ ⊥} S :=
    isTotallyMailDisconnectedIn_ne_bot_iff.mpr ⟨fun x hx ↦ (hS_atoms x hx).1,
      fun x hx y hy hne ↦ (hS_atoms x hx).disjoint_of_ne (hS_atoms y hy) hne⟩
  exact hS_atoms a (isCondE3_iff.mp ha.isCondE3 hS_dis hS_lub.sSup_eq.symm)

/-- Every complete atomic Boolean algebra `B` is an absolute connectivity lattice with connected
elements `{a : B | IsAtom a}`. -/
theorem completeAtomicBooleanAlgebra_isAbsoluteConnectivity (B : Type*)
    [CompleteAtomicBooleanAlgebra B] : IsAbsoluteConnectivity {a : B | IsAtom a} := by
  rw [← completeAtomicBooleanAlgebra_absolutelyConnectedSet_eq_setOf_isAtom]
  refine isAbsoluteConnectivity_absolutelyConnectedSet_of_isCl2 (isCl2_iff.mpr fun x ↦ ?_)
  obtain ⟨S, hS_lub, hS_atoms⟩ := IsAtomistic.isLUB_atoms x
  rw [completeAtomicBooleanAlgebra_absolutelyConnectedSet_eq_setOf_isAtom]
  exact ⟨S, hS_atoms, hS_lub.sSup_eq.symm⟩

/-- A poset (in particular, any chainmail) `Γ` is order-isomorphic to `{a : B // IsAtom a}` for some
complete atomic Boolean algebra `B` if and only if `Γ` is totally mail-disconnected. -/
theorem exists_completeAtomicBooleanAlgebra_atoms_orderIso_iff (Γ : Type u) [PartialOrder Γ] :
    (∃ (B : Type u) (_ : CompleteAtomicBooleanAlgebra B),
      Nonempty (Γ ≃o {a : B // IsAtom a})) ↔
      IsTotallyMailDisconnected (Set.univ : Set Γ) := by
  rw [isTotallyMailDisconnected_univ_iff_forall_le_eq]
  refine ⟨fun ⟨B, _, ⟨e⟩⟩ x y hxy ↦
    e.injective (Subtype.ext (((e y).2.le_iff_eq (e x).2.1).mp (e.monotone hxy))), fun hdisc ↦ ?_⟩
  refine ⟨Set Γ, inferInstance, ⟨{
    toFun := fun x ↦ ⟨{x}, Set.isAtom_singleton x⟩
    invFun := fun a ↦ (Set.isAtom_iff.mp a.2).choose
    left_inv := fun x ↦ Set.singleton_injective
      (Set.isAtom_iff.mp (Set.isAtom_singleton x)).choose_spec.symm
    right_inv := fun a ↦ Subtype.ext (Set.isAtom_iff.mp a.2).choose_spec.symm
    map_rel_iff' := fun {x y} ↦ by
      change ({x} : Set Γ) ⊆ {y} ↔ x ≤ y; rw [Set.singleton_subset_singleton]
      exact ⟨fun h ↦ h ▸ le_rfl, fun h ↦ hdisc h⟩ }⟩⟩

end TaxonomyOfChainmails

/-! ### 6. Connectivity Posets and Representation Inside Chainmail Exteriors -/

section ConnectivityPosets

/-- A pair `(Γ, C)` is a *connectivity poset* when `Γ` is a chainmail and `C` is a subchainmail of
`Γ`. -/
def IsConnectivityPoset {Γ : Type*} [PartialOrder Γ] (C : Set Γ) : Prop :=
  IsChainmail Γ ∧ IsSubchainmail C

lemma isConnectivityPoset_def {Γ : Type*} [PartialOrder Γ] (C : Set Γ) :
    IsConnectivityPoset C ↔ IsChainmail Γ ∧ IsSubchainmail C := Iff.rfl

@[simp, grind =] lemma isConnectivityPoset_iff {Γ : Type*} [PartialOrder Γ] [IsChainmail Γ]
    {C : Set Γ} : IsConnectivityPoset C ↔ IsSubchainmail C :=
  ⟨And.right, fun h ↦ ⟨inferInstance, h⟩⟩

/-- Singleton image `C' = {{x} | x ∈ C}` of `C : Set Γ` inside `Exterior Γ`. -/
def exteriorSingletonImage {Γ : Type*} [PartialOrder Γ] (C : Set Γ) : Set (Exterior Γ) :=
  Exterior.singleton '' C

lemma exteriorSingletonImage_def {Γ : Type*} [PartialOrder Γ] (C : Set Γ) :
    exteriorSingletonImage C = Exterior.singleton '' C := rfl

@[simp, grind =] lemma mem_exteriorSingletonImage_iff {Γ : Type*} [PartialOrder Γ] {C : Set Γ}
    {D : Exterior Γ} :
    D ∈ exteriorSingletonImage C ↔ ∃ x ∈ C, Exterior.singleton x = D := Iff.rfl

/-- Every element of `exteriorSingletonImage C` is absolutely connected in `Exterior Γ`. -/
theorem exteriorSingletonImage_subset_absolutelyConnectedSet {Γ : Type*} [PartialOrder Γ]
    [IsChainmail Γ] (C : Set Γ) :
    exteriorSingletonImage C ⊆ absolutelyConnectedSet (Exterior Γ) := by
  rw [absolutelyConnectedSet_exterior_eq_range_singleton]
  exact Set.image_subset_range Exterior.singleton C

private noncomputable def subtypeOrderIsoExteriorSingletonImage {Γ : Type*} [PartialOrder Γ]
    (C : Set Γ) : ↥C ≃o ↥(exteriorSingletonImage C) where
  toFun c := ⟨Exterior.singleton c.1, ⟨c.1, c.2, rfl⟩⟩
  invFun d := ⟨d.2.choose, d.2.choose_spec.1⟩
  left_inv c := Subtype.ext (Exterior.singleton_injective
    (mem_exteriorSingletonImage_iff.mp ⟨c.1, c.2, rfl⟩).choose_spec.2)
  right_inv d := Subtype.ext d.2.choose_spec.2
  map_rel_iff' := Exterior.singleton_le_singleton_iff

/-- For any chainmail `Γ` and `C : Set Γ`, `(Γ, C)` is a connectivity poset iff
`exteriorSingletonImage C` is a connectivity in the complete lattice `Exterior Γ`. -/
theorem isConnectivityPoset_iff_isConnectivity_exteriorSingletonImage {Γ : Type*} [PartialOrder Γ]
    [IsChainmail Γ] {C : Set Γ} :
    IsConnectivityPoset C ↔ IsConnectivity (exteriorSingletonImage C) := by
  rw [isConnectivityPoset_iff, isConnectivity_iff, isSubchainmail_iff_forall_isMail_exists,
    isSubchainmail_iff_forall_isMail_exists]
  let e := subtypeOrderIsoExteriorSingletonImage C
  refine ⟨fun hC M' hM' ↦ ?_, fun hC' M hM ↦ ?_⟩
  · have hM : IsMail (e.symm '' M') := (ChmHom.ofOrderIso e.symm).isMail_image hM'
    obtain ⟨a, haC, ha_lub⟩ := hC hM
    have himg : Exterior.singleton '' ((↑) '' (e.symm '' M') : Set Γ) =
        ((↑) '' M' : Set (Exterior Γ)) := by
      rw [Set.image_image, Set.image_image]
      exact Set.image_congr fun m' _ ↦ congrArg Subtype.val (e.apply_symm_apply m')
    exact ⟨Exterior.singleton a, ⟨a, haC, rfl⟩,
      himg ▸ Exterior.isLUB_singleton_image_of_isMail (isMail_image_subtypeVal hM) ha_lub⟩
  · have hM' : IsMail (e '' M) := (ChmHom.ofOrderIso e).isMail_image hM
    obtain ⟨D, hDC', hD_lub⟩ := hC' hM'
    obtain ⟨a, haC, rfl⟩ := mem_exteriorSingletonImage_iff.mp hDC'
    have himg : ((↑) '' (e '' M) : Set (Exterior Γ)) = Exterior.singleton '' ((↑) '' M : Set Γ) :=
      by simp only [Set.image_image]; rfl
    rw [himg] at hD_lub
    obtain ⟨a', ha'_eq, ha'_lub⟩ :=
      Exterior.exists_eq_singleton_and_isLUB_of_isMail (isMail_image_subtypeVal hM) hD_lub
    cases Exterior.singleton_injective ha'_eq
    exact ⟨a, haC, ha'_lub⟩

/-- Order isomorphism between connectivity posets `(Γ, C)` on a chainmail `Γ` and connectivities
`C'` in `Exterior Γ` contained in `absolutelyConnectedSet (Exterior Γ)`. -/
def connectivityPosetOrderIsoExteriorConnectivity (Γ : Type*) [PartialOrder Γ] [IsChainmail Γ] :
    {C : Set Γ // IsConnectivityPoset C} ≃o
      {C' : Set (Exterior Γ) // IsConnectivity C' ∧ C' ⊆ absolutelyConnectedSet (Exterior Γ)} where
  toFun C := ⟨exteriorSingletonImage C.1,
    isConnectivityPoset_iff_isConnectivity_exteriorSingletonImage.mp C.2,
    exteriorSingletonImage_subset_absolutelyConnectedSet C.1⟩
  invFun C' := ⟨Exterior.singleton ⁻¹' C'.1, by
    have himg : exteriorSingletonImage (Exterior.singleton ⁻¹' C'.1) = C'.1 :=
      Set.image_preimage_eq_of_subset
        (absolutelyConnectedSet_exterior_eq_range_singleton Γ ▸ C'.2.2)
    exact isConnectivityPoset_iff_isConnectivity_exteriorSingletonImage.mpr (himg.symm ▸ C'.2.1)⟩
  left_inv C := Subtype.ext (Set.preimage_image_eq C.1 Exterior.singleton_injective)
  right_inv C' := Subtype.ext (Set.image_preimage_eq_of_subset
    (absolutelyConnectedSet_exterior_eq_range_singleton Γ ▸ C'.2.2))
  map_rel_iff' := Set.image_subset_image_iff Exterior.singleton_injective

@[simp] lemma val_connectivityPosetOrderIsoExteriorConnectivity_apply {Γ : Type*} [PartialOrder Γ]
    [IsChainmail Γ] (C : {C : Set Γ // IsConnectivityPoset C}) :
    (connectivityPosetOrderIsoExteriorConnectivity Γ C).1 = exteriorSingletonImage C.1 := rfl
@[simp] lemma val_connectivityPosetOrderIsoExteriorConnectivity_symm_apply {Γ : Type*}
    [PartialOrder Γ] [IsChainmail Γ]
    (C' : {C' : Set (Exterior Γ) //
      IsConnectivity C' ∧ C' ⊆ absolutelyConnectedSet (Exterior Γ)}) :
    ((connectivityPosetOrderIsoExteriorConnectivity Γ).symm C').1 =
      Exterior.singleton ⁻¹' C'.1 := rfl

/-- Concrete non-lattice connectivity-poset witness on `SevenElemChainmail`: `SevenElemChainmail`
has no bottom element, while `(SevenElemChainmail, Set.univ)` corresponds under
`connectivityPosetOrderIsoExteriorConnectivity` to
`absolutelyConnectedSet (Exterior SevenElemChainmail)`. -/
theorem sevenElemChainmail_not_exists_isBot_and_connectivityPoset :
    (¬ ∃ b : SevenElemChainmail, IsBot b) ∧
      IsConnectivityPoset (Set.univ : Set SevenElemChainmail) ∧
      (connectivityPosetOrderIsoExteriorConnectivity SevenElemChainmail
        ⟨Set.univ, isConnectivityPoset_iff.mpr isSubchainmail_univ⟩).1 =
        absolutelyConnectedSet (Exterior SevenElemChainmail) := by
  refine ⟨?_, isConnectivityPoset_iff.mpr isSubchainmail_univ, ?_⟩
  · rintro ⟨b, hb⟩
    have h1 : b ≤ .e1 := hb .e1
    have h4 : b ≤ .e4 := hb .e4
    clear hb; revert b h1 h4; decide
  · rw [val_connectivityPosetOrderIsoExteriorConnectivity_apply, exteriorSingletonImage_def,
      Set.image_univ, absolutelyConnectedSet_exterior_eq_range_singleton]

end ConnectivityPosets

end Papers.arxiv_2501_19226
