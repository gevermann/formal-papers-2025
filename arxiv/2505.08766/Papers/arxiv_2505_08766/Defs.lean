module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivia Caramello, Axel Osmond, "Morphisms
   and comorphisms of sites I -- Double categories of sites", arXiv:2505.08766v1,
   https://arxiv.org/abs/2505.08766, DOI: https://doi.org/10.1007/s10485-026-09853-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Sites.CoveringFlat.Basic
public import PaperLib.CategoryTheory.Sites.GeometricMorphism
public import PaperLib.CategoryTheory.Sites.GiraudAxioms
public import PaperLib.CategoryTheory.HigherDimensional.Quintet
public import Mathlib.CategoryTheory.GuitartExact.KanExtension
public import Mathlib.CategoryTheory.Category.Cat

/-!
# Core Definitions for Morphisms and Comorphisms of Sites I

This module defines the shared types and predicates used across the formalization of
O. Caramello and A. Osmond, *Morphisms and comorphisms of sites I -- Double categories of sites*
(`arXiv:2505.08766v1`):

- Bundled small sites (`SmallSite`), morphisms of sites (`SiteMorphism`), comorphisms of sites
  (`SiteComorphism`), and bundled Grothendieck topoi (`GrothendieckTopos`).
- Presheaf extension, restriction, and right-extension functors (`lext`, `rest`, `rext`) and
  their canonical cross-adjoint transformations.
- Relative `L`-cofinality (`RelativelyCofinal`) of a morphism of diagrams over a site.
- Grothendieck coverages (`GrothendieckCoverage`) and filters of sieves (`SieveFilter`,
  `SieveMeetFilter`) used in the cofree-site and indexed-comonad constructions.
-/

@[expose] public section

namespace Papers.arxiv_2505_08766

open CategoryTheory Opposite

universe u v w

/-! ## Bundled sites, morphisms, comorphisms, and Grothendieck topoi -/

/-- A bundled small site `(C, J)` consisting of a small category `cat` and a Grothendieck
topology `topology` on `cat`. -/
structure SmallSite where
  /-- The underlying small category of the site. -/
  cat : Cat.{u, u}
  /-- The Grothendieck topology on `cat`. -/
  topology : GrothendieckTopology cat

/-- A morphism of small sites `f : (C, J) ⟶ (D, K)` (cover-preserving and covering-flat). -/
@[ext]
structure SiteMorphism (S T : SmallSite.{u}) where
  /-- The underlying functor between the categories of the sites. -/
  functor : S.cat ⥤ T.cat
  /-- Proof that `functor` is a morphism of sites (continuous and covering-flat). -/
  isSiteMorphism : functor.IsSiteMorphism S.topology T.topology

/-- Scoped typeclass instance exposing `f.isSiteMorphism`. -/
scoped instance SiteMorphism.instIsSiteMorphism
    {S T : SmallSite.{u}} (f : SiteMorphism S T) :
    f.functor.IsSiteMorphism S.topology T.topology :=
  f.isSiteMorphism

/-- Identity morphism of small sites. -/
def SiteMorphism.id (S : SmallSite.{u}) : SiteMorphism S S where
  functor := 𝟭 S.cat
  isSiteMorphism := Functor.isSiteMorphism_id S.topology

/-- Diagrammatic composition `f ⋙ g` of morphisms of small sites. -/
def SiteMorphism.comp {S T U : SmallSite.{u}} (f : SiteMorphism S T) (g : SiteMorphism T U) :
    SiteMorphism S U where
  functor := f.functor ⋙ g.functor
  isSiteMorphism :=
    let _ := f.isSiteMorphism
    let _ := g.isSiteMorphism
    Functor.IsSiteMorphism.comp f.functor g.functor S.topology T.topology U.topology

/-- A comorphism of small sites `G : (D, K) ⟶ (C, J)` (a cover-lifting / cocontinuous functor). -/
@[ext]
structure SiteComorphism (S T : SmallSite.{u}) where
  /-- The underlying functor between the categories of the sites. -/
  functor : S.cat ⥤ T.cat
  /-- Proof that `functor` is cocontinuous (cover-lifting). -/
  isCocontinuous : functor.IsCocontinuous S.topology T.topology

/-- Scoped typeclass instance exposing `G.isCocontinuous`. -/
scoped instance SiteComorphism.instIsCocontinuous
    {S T : SmallSite.{u}} (G : SiteComorphism S T) :
    G.functor.IsCocontinuous S.topology T.topology :=
  G.isCocontinuous

/-- Identity comorphism of small sites. -/
def SiteComorphism.id (S : SmallSite.{u}) : SiteComorphism S S where
  functor := 𝟭 S.cat
  isCocontinuous := isCocontinuous_id S.topology

/-- Diagrammatic composition `G ⋙ H` of comorphisms of small sites. -/
def SiteComorphism.comp {S T U : SmallSite.{u}}
    (G : SiteComorphism S T) (H : SiteComorphism T U) : SiteComorphism S U where
  functor := G.functor ⋙ H.functor
  isCocontinuous :=
    let _ := G.isCocontinuous
    let _ := H.isCocontinuous
    isCocontinuous_comp (G := G.functor) (G' := H.functor)
      (J := S.topology) (K := T.topology) (L := U.topology)

/-- A bundled Grothendieck topos in universe `u` (a locally `u`-small category satisfying
`IsGrothendieckTopos`). -/
structure GrothendieckTopos where
  /-- The underlying locally `u`-small category of the topos. -/
  cat : Cat.{u, u + 1}
  /-- Proof that `cat` is a Grothendieck topos. -/
  isTopos : IsGrothendieckTopos.{u} cat

/-- The Grothendieck topos of `Type u`-valued sheaves on a small site `S`. -/
def SmallSite.toTopos (S : SmallSite.{u}) : GrothendieckTopos.{u} where
  cat := Cat.of (Sheaf S.topology (Type u))
  isTopos := isGrothendieckTopos_sheaf S.topology

/-! ## Presheaf extensions and restrictions -/

/-- The restriction functor `rest_f : (Dᵒᵖ ⥤ Type w) ⥤ (Cᵒᵖ ⥤ Type w)` along `f : C ⥤ D`. -/
abbrev rest {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    (f : C ⥤ D) : (Dᵒᵖ ⥤ Type w) ⥤ (Cᵒᵖ ⥤ Type w) :=
  (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type w)).obj f.op

/-- The left extension functor `lext_f : (Cᵒᵖ ⥤ Type u) ⥤ (Dᵒᵖ ⥤ Type u)` along `f : C ⥤ D`. -/
noncomputable abbrev lext {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) : (Cᵒᵖ ⥤ Type u) ⥤ (Dᵒᵖ ⥤ Type u) :=
  f.op.lan

/-- The right extension functor `rext_f : (Cᵒᵖ ⥤ Type u) ⥤ (Dᵒᵖ ⥤ Type u)` along `f : C ⥤ D`. -/
noncomputable abbrev rext {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) : (Cᵒᵖ ⥤ Type u) ⥤ (Dᵒᵖ ⥤ Type u) :=
  f.op.ran

/-- The left nerve `D(1, f) = f ⋙ yoneda : C ⥤ (Dᵒᵖ ⥤ Type v)` of a functor `f : C ⥤ D`. -/
abbrev leftNerve {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    (f : C ⥤ D) : C ⥤ (Dᵒᵖ ⥤ Type v) :=
  f ⋙ yoneda

/-- The right nerve `D(f, 1) : D ⥤ (Cᵒᵖ ⥤ Type v)` sending `d` to `D(f(-), d)`. -/
def rightNerve {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    (f : C ⥤ D) : D ⥤ (Cᵒᵖ ⥤ Type v) :=
  yoneda ⋙ rest f

/-- A lax square `φ : f ⋙ K ⟶ G ⋙ h` of functors between categories, corresponding to a
2-cell from `K ∘ f` to `h ∘ G` in diagrammatic notation. -/
structure LaxSquare {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    (f : A ⥤ B) (G : A ⥤ C) (K : B ⥤ D) (h : C ⥤ D) where
  /-- The underlying natural transformation `f ⋙ K ⟶ G ⋙ h`. -/
  natTrans : f ⋙ K ⟶ G ⋙ h

/-! ## Relative `L`-cofinality (Section 3.1) -/

/-- Two objects in a comma category `StructuredArrow b H` lie in the same connected component,
modeled as the equivalence relation generated by morphisms in `StructuredArrow b H`
(`Relation.EqvGen`). -/
def SameComponent {X B : Type*} [Category* X] [Category* B] {b : B} {H : X ⥤ B}
    (s t : StructuredArrow b H) : Prop :=
  Relation.EqvGen (fun u v : StructuredArrow b H ↦ Nonempty (u ⟶ v)) s t

/-- A morphism of diagrams `(G, ξ)` over a site `(B, L)` (consisting of `G : X ⥤ Y`,
`F : X ⥤ B`, `H : Y ⥤ B`, and `ξ : F ⟶ G ⋙ H`) is *relatively `L`-cofinal* if it satisfies the
two conditions of Caramello's Lemma 2.21 (Definition 3.1.4). -/
structure RelativelyCofinal {X Y B : Type*} [Category* X] [Category* Y] [Category* B]
    (L : GrothendieckTopology B) {F : X ⥤ B} {H : Y ⥤ B} (G : X ⥤ Y) (ξ : F ⟶ G ⋙ H) : Prop where
  /-- Local essential surjectivity into connected components of `b ↓ H`. -/
  surj : ∀ {b : B} {y : Y} (u : b ⟶ H.obj y),
    { S : Sieve b // S ∈ L b ∧
      ∀ ⦃b' : B⦄ (s : b' ⟶ b), S s →
        ∃ (x : X) (t : b' ⟶ F.obj x),
          SameComponent
            (StructuredArrow.mk (t ≫ ξ.app x) : StructuredArrow b' H)
            (StructuredArrow.mk (s ≫ u) : StructuredArrow b' H) } |> Nonempty
  /-- Local injectivity on spans over `b` merging in `b ↓ H`. -/
  inj : ∀ {b : B} {x x' : X} (v : b ⟶ F.obj x) (v' : b ⟶ F.obj x'),
    SameComponent
      (StructuredArrow.mk (v ≫ ξ.app x) : StructuredArrow b H)
      (StructuredArrow.mk (v' ≫ ξ.app x') : StructuredArrow b H) →
    Nonempty { S : Sieve b // S ∈ L b ∧
      ∀ ⦃b' : B⦄ (s : b' ⟶ b), S s →
        SameComponent
          (StructuredArrow.mk (s ≫ v) : StructuredArrow b' F)
          (StructuredArrow.mk (s ≫ v') : StructuredArrow b' F) }

/-! ## Grothendieck coverages and sieve filters (Section 4) -/

/-- A *sieve filter* (up-closed collection of sieves containing `⊤`) on an object `X : C`, as used
in Remark 4.2.2 and Section 4.2 of the paper. -/
@[ext]
structure SieveFilter {C : Type u} [Category.{v} C] (X : C) where
  /-- The underlying set of sieves on `X`. -/
  sieves : Set (Sieve X)
  /-- The maximal sieve `⊤` belongs to `sieves`. -/
  top_mem : (⊤ : Sieve X) ∈ sieves
  /-- Up-closure: if `S ∈ sieves` and `S ≤ T`, then `T ∈ sieves`. -/
  up_closed : ∀ ⦃S T : Sieve X⦄, S ∈ sieves → S ≤ T → T ∈ sieves

/-- A *meet-closed sieve filter* (genuine order filter of sieves on `X`: up-closed, containing
`⊤`, and closed under binary intersections `⊓`). -/
@[ext]
structure SieveMeetFilter {C : Type u} [Category.{v} C] (X : C) extends SieveFilter X where
  /-- Closure under binary intersection of sieves. -/
  inf_mem : ∀ ⦃S T : Sieve X⦄, S ∈ sieves → T ∈ sieves → S ⊓ T ∈ sieves

/-- A *Grothendieck coverage* on a category `C` (maximality, pullback stability, and up-closure,
without requiring locality/transitivity). -/
@[ext]
structure GrothendieckCoverage (C : Type u) [Category.{v} C] where
  /-- The set of covering sieves on each object `X : C`. -/
  sieves : ∀ X : C, Set (Sieve X)
  /-- Maximality: `⊤ ∈ sieves X` for every `X : C`. -/
  top_mem : ∀ X : C, (⊤ : Sieve X) ∈ sieves X
  /-- Pullback stability: if `S ∈ sieves X` and `f : Y ⟶ X`, then `S.pullback f ∈ sieves Y`. -/
  pullback_stable : ∀ ⦃X Y : C⦄ (f : Y ⟶ X) ⦃S : Sieve X⦄, S ∈ sieves X → S.pullback f ∈ sieves Y
  /-- Up-closure: if `S ∈ sieves X` and `S ≤ T`, then `T ∈ sieves X`. -/
  up_closed : ∀ ⦃X : C⦄ ⦃S T : Sieve X⦄, S ∈ sieves X → S ≤ T → T ∈ sieves X

/-- Every `GrothendieckTopology C` is a `GrothendieckCoverage C`. -/
def GrothendieckTopology.toGrothendieckCoverage {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) : GrothendieckCoverage C where
  sieves X := J X
  top_mem X := J.top_mem X
  pullback_stable _ _ f _ hS := J.pullback_stable f hS
  up_closed _ _ _ hS hle := J.superset_covering hle hS

/-- A `GrothendieckCoverage` on `C` is cover-preserving along `f : C ⥤ D` into `K` if
`S.functorPushforward f ∈ K.sieves (f.obj X)` for every `S ∈ J.sieves X`. -/
def GrothendieckCoverage.CoverPreserving {C : Type u} [Category.{v} C]
    {D : Type u} [Category.{v} D]
    (J : GrothendieckCoverage C) (K : GrothendieckCoverage D) (f : C ⥤ D) : Prop :=
  ∀ ⦃X : C⦄ ⦃S : Sieve X⦄, S ∈ J.sieves X → S.functorPushforward f ∈ K.sieves (f.obj X)

/-- A `GrothendieckCoverage` on `C` is cover-lifting along `f : C ⥤ D` from `K` if
`S.functorPullback f ∈ J.sieves X` for every `S ∈ K.sieves (f.obj X)`. -/
def GrothendieckCoverage.CoverLifting {C : Type u} [Category.{v} C]
    {D : Type u} [Category.{v} D]
    (J : GrothendieckCoverage C) (K : GrothendieckCoverage D) (f : C ⥤ D) : Prop :=
  ∀ ⦃X : C⦄ ⦃S : Sieve (f.obj X)⦄, S ∈ K.sieves (f.obj X) → S.functorPullback f ∈ J.sieves X

end Papers.arxiv_2505_08766
