module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Ferri, Youichi Shibukawa, "Structure
   groupoids of quiver-theoretic Yang–Baxter maps", arXiv:2503.10327,
   https://arxiv.org/abs/2503.10327, DOI: https://doi.org/10.1016/j.jalgebra.2025.10.045. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_10327/README.md.
-/

public import PaperLib.Algebra.Semiheap.Pointed
public import PaperLib.CategoryTheory.Groupoid.Basic
public import Papers.arxiv_2503_10327.BraidedQuiver

import Mathlib.GroupTheory.Perm.Fin

/-!
# Principal Homogeneous Groupoids, Pre-Braidings, Heaps, and Categorical Equivalences

Formalization of Section 7.1 of *Structure groupoids of quiver-theoretic Yang--Baxter maps*
(`arXiv:2503.10327`): principal homogeneous (PH) groupoids, pre-braided and braided groupoids,
ternary-operation characterization of PH solutions, bijectivity and non-degeneracy of
pre-braidings, bijections between heaps/groups and (pointed) pre-braidings on pair groupoids,
equivalences `Type u ≌ PHGCat.{v, u}` and
`GrpCat.{u} ≌ Heap.PointedHeapCat.{u} ≌ PointedBrPHGCat.{v, u}`, and nontrivial witnesses.
All declarations live in `namespace Papers.arxiv_2503_10327`.

## Main declarations

* **PH groupoids**: `TensorEndo`, `IsCompleteOne.toGroupoid`, `phGroupoid_mul_unique`,
  `IsCompleteOne.uniqueGroupoid`, `pairGroupoid`, `isCompleteOne_pairGroupoid`, `PHGCat`,
  `PHGCat.objects`, `PHGCat.ofType`, `PHGCat.ofType_comp_objects`, `PHGCat.toPairIso`,
  `PHGCat.equivType`, `PHGCat.ofCodiscrete`, `PHGCat.ofCodiscreteIsoOfType`.
* **Pre-braided and braided groupoids**: `IsPreBraiding`, `isPreBraiding_def`,
  `isPreBraiding_iff`, `IsBraiding`, `isBraiding_def`, `isBraiding_iff`,
  `IsPreBraiding.leftActMap_id`, `IsPreBraiding.leftActMap_comp`, `IsPreBraiding.rightActMap_id`,
  `IsPreBraiding.rightActMap_comp`, `IsPreBraiding.isYangBaxterMap`,
  `IsPreBraiding.isNondegenerate`, `IsPreBraiding.isBraiding_of_isInvolutive`.
* **Ternary-operation dictionary**: `ternaryOfFixedHom`, `fixedHomOfTernary`,
  `fixedHomEquivTernary`, `codiscreteFixedHomOfTernary`, `ternaryOfCodiscreteFixedHom`,
  `codiscreteFixedHomEquivTernary`, `pairFixedHomOfTernary`, `isYangBaxterMap_iff_ternary`,
  `isInvolutive_iff_ternary`, `isNondegenerate_iff_ternary`,
  `isYangBaxterMap_codiscreteFixedHomOfTernary_iff`,
  `isInvolutive_codiscreteFixedHomOfTernary_iff`,
  `isNondegenerate_codiscreteFixedHomOfTernary_iff`.
* **Bijectivity, heaps, and groups**: `isPreBraiding_iff_isHeapOp`,
  `IsPreBraiding.isBraiding_of_isCompleteOne`, `IsPreBraiding.ternary_cancel_left`,
  `IsPreBraiding.ternary_cancel_right`, `IsPreBraiding.ternary_involutive_identities`,
  `ternary_operation_bijective`, `isPreBraiding_codiscreteFixedHomOfTernary_iff`,
  `heapEquivCodiscretePreBraiding`, `abelianHeapEquivCodiscreteInvolutiveBraiding`,
  `pointedHeapEquivCodiscretePointedPreBraiding`, `groupEquivCodiscretePointedPreBraiding`,
  `commGroupEquivCodiscretePointedInvolutiveBraiding`.
* **Functoriality and equivalences**: `mapTensorHom`, `IsWeakIntertwining`,
  `isWeakIntertwining_iff_map_ternary`, `tfae_hom_group_pointedHeap_preBraidedPH`, `BrPHGCat`,
  `PointedBrPHGCat`, `PointedHeapCat.toPointedBrPHGCat`, `PointedBrPHGCat.toPointedHeapCat`,
  `PointedHeapCat.toPointedBrPHGCat_comp_toPointedHeapCat`,
  `PointedBrPHGCat.toPointedHeapCatCompToPointedBrPHGCatIso`,
  `PointedHeapCat.equivalencePointedBrPHGCat`, `GrpCat.equivalencePointedBrPHGCat`.
* **Witnesses**: `codiscreteZMod3Braiding`, `codiscreteZMod3Braiding_witness`,
  `codiscretePermFin3Braiding`, `codiscretePermFin3Braiding_witness`,
  `not_isPreBraiding_id_codiscreteBool`.

## Source correspondence

* `main.tex`:
  - `\label{def:weak-morph}`, `\label{rem:blow-up}`:
    `IsCompleteOne.toGroupoid`, `phGroupoid_mul_unique`, `IsCompleteOne.uniqueGroupoid`,
    `pairGroupoid`, `PHGCat`, `PHGCat.equivType`, `PHGCat.ofCodiscreteIsoOfType`.
  - `\label{braided_groupoid}` (`\label{bg1}`–`\label{braided-commutative}`):
    `IsPreBraiding`, `IsBraiding`, `IsPreBraiding.isYangBaxterMap`,
    `IsPreBraiding.isNondegenerate`, `IsPreBraiding.isBraiding_of_isInvolutive`.
  - `\label{eq:heap}`, `\label{prop:ternary-op-and-YBM}`:
    `ternaryOfFixedHom`, `codiscreteFixedHomEquivTernary`, `isYangBaxterMap_iff_ternary`,
    `isInvolutive_iff_ternary`, `isNondegenerate_iff_ternary`, and `Codiscrete` versions.
  - `\label{ternary_operation_bijective}`: `IsPreBraiding.ternary_cancel_left`,
    `IsPreBraiding.ternary_cancel_right`, `IsPreBraiding.ternary_involutive_identities`,
    `ternary_operation_bijective`.
  - `\label{ternary_operation_and_braiding}`: `isPreBraiding_iff_isHeapOp`,
    `heapEquivCodiscretePreBraiding`, `abelianHeapEquivCodiscreteInvolutiveBraiding`.
  - `\label{ternary_operation_and_left_quasigroup}`:
    `pointedHeapEquivCodiscretePointedPreBraiding`, `groupEquivCodiscretePointedPreBraiding`,
    `commGroupEquivCodiscretePointedInvolutiveBraiding`.
  - `\label{prop:heap_category_equiv}`: `IsWeakIntertwining`,
    `tfae_hom_group_pointedHeap_preBraidedPH`, `BrPHGCat`, `PointedBrPHGCat`,
    `PointedHeapCat.toPointedBrPHGCat`, `PointedBrPHGCat.toPointedHeapCat`,
    `PointedHeapCat.toPointedBrPHGCat_comp_toPointedHeapCat`,
    `PointedBrPHGCat.toPointedHeapCatCompToPointedBrPHGCatIso`,
    `PointedHeapCat.equivalencePointedBrPHGCat`, `GrpCat.equivalencePointedBrPHGCat`.

## Formalization notes

None (note: in `\label{prop:ternary-op-and-YBM}`, the universal quantification lists
"$a, b, c \in \Lambda$" where $d \in \Lambda$ also occurs in the equations; the formalization
quantifies over all `a b c d`).
-/

public section

universe v v₁ v₂ u u₁ u₂

namespace Papers.arxiv_2503_10327

open CategoryTheory Quiver Heap
open Heap.PointedHeap (pt)

/-- Shorthand for fixed-vertex endomorphisms of the tensor square `Q ⊗ Q` of a quiver `V`. -/
abbrev TensorEndo (V : Type u) [Q : Quiver.{v} V] : Type (max u v) :=
  FixedHom (tensor Q Q) (tensor Q Q)

/-! ### 1. Principal homogeneous groupoids and `PHGCat` -/

section PHGroupoid

/-- Every 1-complete quiver admits a canonical groupoid structure. -/
@[instance_reducible]
noncomputable def IsCompleteOne.toGroupoid (G : Type u) [Q : Quiver.{v} G] [IsCompleteOne G] :
    Groupoid.{v} G where
  toQuiver := Q; id a := Classical.choice (IsCompleteOne.nonempty_hom a a)
  comp _ _ := Classical.choice (IsCompleteOne.nonempty_hom _ _)
  id_comp _ := IsSchurian.hom_eq _ _; comp_id _ := IsSchurian.hom_eq _ _
  assoc _ _ _ := IsSchurian.hom_eq _ _; inv _ := Classical.choice (IsCompleteOne.nonempty_hom _ _)
  inv_comp _ := IsSchurian.hom_eq _ _; comp_inv _ := IsSchurian.hom_eq _ _

/-- Any two groupoid structures on a 1-complete quiver with the same underlying quiver agree. -/
theorem phGroupoid_mul_unique {G : Type u} (g₁ g₂ : Groupoid.{v} G)
    (hQ : g₁.toQuiver = g₂.toQuiver) [h : @IsCompleteOne G g₁.toQuiver] : g₁ = g₂ := by
  cases g₁ with | @mk c₁ inv₁ _ _ => cases g₂ with | @mk c₂ inv₂ _ _ =>
  cases c₁ with | @mk cs₁ _ _ _ => cases c₂ with | @mk cs₂ _ _ _ =>
  cases cs₁ with | @mk q₁ id₁ comp₁ => cases cs₂ with | @mk q₂ id₂ comp₂ =>
  change q₁ = q₂ at hQ; subst hQ; have hS := @IsCompleteOne.toIsSchurian G q₁ h
  have hid : id₁ = id₂ := funext fun a ↦ @IsSchurian.hom_eq G q₁ hS a a (id₁ a) (id₂ a)
  have hcomp : @comp₁ = @comp₂ := funext fun a ↦ funext fun b ↦ funext fun c ↦
    funext fun f ↦ funext fun g ↦ @IsSchurian.hom_eq G q₁ hS a c (comp₁ f g) (comp₂ f g)
  have hinv : @inv₁ = @inv₂ := funext fun a ↦ funext fun b ↦ funext fun f ↦
    @IsSchurian.hom_eq G q₁ hS b a (inv₁ f) (inv₂ f)
  subst hid; subst hcomp; subst hinv; rfl

/-- A 1-complete quiver admits a unique groupoid structure extending it. -/
@[instance_reducible]
noncomputable def IsCompleteOne.uniqueGroupoid (G : Type u) [Q : Quiver.{v} G]
    [h : IsCompleteOne G] : Unique { g : Groupoid.{v} G // g.toQuiver = Q } where
  default := ⟨IsCompleteOne.toGroupoid G, rfl⟩
  uniq g := Subtype.ext (@phGroupoid_mul_unique G g.1 (IsCompleteOne.toGroupoid G) g.2
    (by rw [g.2]; exact h))

/-- Canonical pair groupoid directly on a vertex type `X`, with unique arrow `PUnit.unit`. -/
@[expose, instance_reducible] def pairGroupoid (X : Type u) : Groupoid.{v} X where
  Hom _ _ := PUnit.{v + 1}; id _ := PUnit.unit; comp _ _ := PUnit.unit; inv _ := PUnit.unit

/-- The pair groupoid on any type `X` is 1-complete. -/
theorem isCompleteOne_pairGroupoid (X : Type u) : @IsCompleteOne X (pairGroupoid.{v} X).toQuiver :=
  @IsCompleteOne.mk X (pairGroupoid.{v} X).toQuiver
    (fun _ _ ↦ ⟨PUnit.unit⟩) (fun _ _ ↦ inferInstanceAs (Subsingleton PUnit.{v + 1}))

/-- Bundled category of principal homogeneous (1-complete) groupoids and weak morphisms. -/
structure PHGCat : Type (max (u + 1) (v + 1)) where
  /-- The underlying vertex type of a PH groupoid. -/
  carrier : Type u
  /-- The groupoid structure on `carrier`. -/
  [str : Groupoid.{v} carrier]
  /-- Proof that the underlying quiver is 1-complete. -/
  [complete : IsCompleteOne carrier]

scoped[Papers.arxiv_2503_10327] attribute [instance] PHGCat.str PHGCat.complete

namespace PHGCat

/-- Coercion from a `PHGCat` object to its carrier type. -/
@[expose, instance_reducible]
def instCoeSort : CoeSort PHGCat.{v, u} (Type u) := ⟨PHGCat.carrier⟩

scoped[Papers.arxiv_2503_10327] attribute [instance] PHGCat.instCoeSort

/-- Construct a bundled `PHGCat` object from a 1-complete groupoid. -/
abbrev of (G : Type u) [Groupoid.{v} G] [IsCompleteOne G] : PHGCat.{v, u} := ⟨G⟩

/-- Category structure on `PHGCat`. -/
@[expose, instance_reducible] def instCategory : Category.{max u v} PHGCat.{v, u} where
  Hom X Y := X ⥤ Y; id X := 𝟭 X; comp F G := F ⋙ G

scoped[Papers.arxiv_2503_10327] attribute [instance] PHGCat.instCategory

/-- Two functors between PH groupoids coincide whenever they agree on vertices. -/
theorem hom_ext {X Y : PHGCat.{v, u}} {F G : X ⟶ Y} (h : ∀ x : X, F.obj x = G.obj x) : F = G :=
  CategoryTheory.Functor.ext h fun _ _ _ ↦ IsSchurian.hom_eq _ _

/-- Object-extraction functor `PHGCat.{v, u} ⥤ Type u`. -/
@[expose] def objects : PHGCat.{v, u} ⥤ Type u where obj X := X.carrier; map F := ↾F.obj

/-- Pair-groupoid functor `Type u ⥤ PHGCat.{v, u}` sending `X` to `(X, pairGroupoid X)`. -/
@[expose] def ofType : Type u ⥤ PHGCat.{v, u} where
  obj X := @PHGCat.mk X (pairGroupoid.{v} X) (isCompleteOne_pairGroupoid.{v} X)
  map {X Y} f := @CategoryTheory.Functor.mk X (pairGroupoid.{v} X).toCategory Y
    (pairGroupoid.{v} Y).toCategory f (fun _ ↦ PUnit.unit) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

theorem objects_obj (X : PHGCat.{v, u}) : objects.obj X = X.carrier := rfl
@[simp, grind =] theorem objects_map_apply {X Y : PHGCat.{v, u}} (F : X ⟶ Y) (x : X) :
    objects.map F x = F.obj x := rfl
@[simp, grind =] theorem ofType_obj_carrier (X : Type u) : (ofType.{v, u}.obj X).carrier = X := rfl
@[simp, grind =] theorem ofType_map_obj {X Y : Type u} (f : X ⟶ Y) (x : X) :
    (ofType.{v, u}.map f).obj x = f x := rfl

/-- Strict left-inverse identity `ofType ⋙ objects = 𝟭 (Type u)`. -/
theorem ofType_comp_objects : ofType.{v, u} ⋙ objects.{v, u} = 𝟭 (Type u) := rfl

/-- Canonical isomorphism between `ofType.obj G.carrier` and a PH groupoid `G`. -/
noncomputable def toPairIso (G : PHGCat.{v, u}) : ofType.{v, u}.obj G.carrier ≅ G where
  hom := @CategoryTheory.Functor.mk G.carrier (pairGroupoid.{v} G.carrier).toCategory G.carrier
    G.str.toCategory id
    (fun {a b} _ ↦ @Classical.choice _ (@IsCompleteOne.nonempty_hom G.carrier _ G.complete a b))
    (fun _ ↦ IsSchurian.hom_eq _ _) (fun _ _ ↦ IsSchurian.hom_eq _ _)
  inv := @CategoryTheory.Functor.mk G.carrier G.str.toCategory G.carrier
    (pairGroupoid.{v} G.carrier).toCategory id (fun _ ↦ PUnit.unit) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  hom_inv_id := hom_ext fun _ ↦ rfl
  inv_hom_id := hom_ext fun _ ↦ rfl

/-- Categorical equivalence `Type u ≌ PHGCat.{v, u}` between sets and PH groupoids. -/
noncomputable def equivType : Type u ≌ PHGCat.{v, u} where
  functor := ofType.{v, u}; inverse := objects.{v, u}; unitIso := Iso.refl (𝟭 (Type u))
  counitIso := NatIso.ofComponents toPairIso fun _ ↦ hom_ext fun _ ↦ rfl
  functor_unitIso_comp _ := hom_ext fun _ ↦ rfl

/-- Functor `Type u ⥤ PHGCat.{0, u}` sending a type `X` to `Codiscrete X`. -/
@[expose] def ofCodiscrete : Type u ⥤ PHGCat.{0, u} where
  obj X := of (Codiscrete X); map f := Codiscrete.functorOfFun f
  map_id _ := CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ rfl
  map_comp _ _ := CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ rfl

/-- Canonical natural isomorphism identifying `PHGCat.ofCodiscrete` with `PHGCat.ofType.{0, u}`. -/
def ofCodiscreteIsoOfType : ofCodiscrete.{u} ≅ ofType.{0, u} :=
  NatIso.ofComponents (fun X ↦
    { hom := @CategoryTheory.Functor.mk (Codiscrete X) inferInstance X
        (pairGroupoid.{0} X).toCategory Codiscrete.as (fun _ ↦ PUnit.unit)
        (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      inv := @CategoryTheory.Functor.mk X (pairGroupoid.{0} X).toCategory (Codiscrete X)
        inferInstance Codiscrete.mk (fun _ ↦ ()) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      hom_inv_id := hom_ext fun _ ↦ rfl
      inv_hom_id := hom_ext fun _ ↦ rfl })
    (fun _ ↦ hom_ext fun _ ↦ rfl)

end PHGCat
end PHGroupoid

/-! ### 2. Pre-braided and braided groupoids -/

section BraidedGroupoid

variable {G : Type u} [Groupoid.{v} G]

/-- A fixed-vertex endomorphism `σ` of `G ⊗ G` on a groupoid `G` is a *pre-braiding* if it
satisfies (BG1)–(BG5). -/
structure IsPreBraiding (σ : TensorEndo G) : Prop where
  /-- Right unit law (BG1): `σ (x, 𝟙 b) = (𝟙 a, x)`. -/
  bg1 : ∀ ⦃a b : G⦄ (x : a ⟶ b), σ ⟨b, x, 𝟙 b⟩ = ⟨a, 𝟙 a, x⟩
  /-- Left unit law (BG2): `σ (𝟙 a, x) = (x, 𝟙 b)`. -/
  bg2 : ∀ ⦃a b : G⦄ (x : a ⟶ b), σ ⟨a, 𝟙 a, x⟩ = ⟨b, x, 𝟙 b⟩
  /-- Right action and left cocycle law (BG3): `σ ∘ m₂₃ = m₁₂ ∘ σ₂₃ ∘ σ₁₂`. -/
  bg3 : ∀ ⦃a b c d : G⦄ (x : a ⟶ b) (y : b ⟶ c) (z : c ⟶ d), σ ⟨b, x, y ≫ z⟩ =
    ⟨midVertex σ (rAct σ x y) z, lAct σ x y ≫ lAct σ (rAct σ x y) z, rAct σ (rAct σ x y) z⟩
  /-- Left action and right cocycle law (BG4): `σ ∘ m₁₂ = m₂₃ ∘ σ₁₂ ∘ σ₂₃`. -/
  bg4 : ∀ ⦃a b c d : G⦄ (x : a ⟶ b) (y : b ⟶ c) (z : c ⟶ d), σ ⟨c, x ≫ y, z⟩ =
    ⟨midVertex σ x (lAct σ y z), lAct σ x (lAct σ y z), rAct σ x (lAct σ y z) ≫ rAct σ y z⟩
  /-- Braided-commutativity (BG5): `(x ⇀ y) ≫ (x ↼ y) = x ≫ y`. -/
  bg5 : ∀ ⦃a b c : G⦄ (x : a ⟶ b) (y : b ⟶ c), lAct σ x y ≫ rAct σ x y = x ≫ y

theorem isPreBraiding_def (σ : TensorEndo G) :
    IsPreBraiding σ ↔
      (∀ ⦃a b : G⦄ (x : a ⟶ b), σ ⟨b, x, 𝟙 b⟩ = ⟨a, 𝟙 a, x⟩) ∧
      (∀ ⦃a b : G⦄ (x : a ⟶ b), σ ⟨a, 𝟙 a, x⟩ = ⟨b, x, 𝟙 b⟩) ∧
      (∀ ⦃a b c d : G⦄ (x : a ⟶ b) (y : b ⟶ c) (z : c ⟶ d), σ ⟨b, x, y ≫ z⟩ =
        ⟨midVertex σ (rAct σ x y) z, lAct σ x y ≫ lAct σ (rAct σ x y) z, rAct σ (rAct σ x y) z⟩) ∧
      (∀ ⦃a b c d : G⦄ (x : a ⟶ b) (y : b ⟶ c) (z : c ⟶ d), σ ⟨c, x ≫ y, z⟩ =
        ⟨midVertex σ x (lAct σ y z), lAct σ x (lAct σ y z), rAct σ x (lAct σ y z) ≫ rAct σ y z⟩) ∧
      (∀ ⦃a b c : G⦄ (x : a ⟶ b) (y : b ⟶ c), lAct σ x y ≫ rAct σ x y = x ≫ y) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

theorem isPreBraiding_iff (σ : TensorEndo G) :
    IsPreBraiding σ ↔
      (∀ ⦃a b : G⦄ (x : a ⟶ b), σ ⟨b, x, 𝟙 b⟩ = ⟨a, 𝟙 a, x⟩) ∧
      (∀ ⦃a b : G⦄ (x : a ⟶ b), σ ⟨a, 𝟙 a, x⟩ = ⟨b, x, 𝟙 b⟩) ∧
      (∀ ⦃a b c d : G⦄ (x : a ⟶ b) (y : b ⟶ c) (z : c ⟶ d), σ ⟨b, x, y ≫ z⟩ =
        ⟨midVertex σ (rAct σ x y) z, lAct σ x y ≫ lAct σ (rAct σ x y) z, rAct σ (rAct σ x y) z⟩) ∧
      (∀ ⦃a b c d : G⦄ (x : a ⟶ b) (y : b ⟶ c) (z : c ⟶ d), σ ⟨c, x ≫ y, z⟩ =
        ⟨midVertex σ x (lAct σ y z), lAct σ x (lAct σ y z), rAct σ x (lAct σ y z) ≫ rAct σ y z⟩) ∧
      (∀ ⦃a b c : G⦄ (x : a ⟶ b) (y : b ⟶ c), lAct σ x y ≫ rAct σ x y = x ≫ y) :=
  isPreBraiding_def σ

/-- A *braiding* on a groupoid `G` is an invertible pre-braiding on `G ⊗ G`. -/
@[expose] def IsBraiding (σ : TensorEndo G) : Prop :=
  IsPreBraiding σ ∧ ∃ τ : TensorEndo G, τ.comp σ = FixedHom.id _ ∧ σ.comp τ = FixedHom.id _

theorem isBraiding_def (σ : TensorEndo G) : IsBraiding σ ↔
    IsPreBraiding σ ∧ ∃ τ : TensorEndo G, τ.comp σ = FixedHom.id _ ∧ σ.comp τ = FixedHom.id _ :=
  Iff.rfl
theorem isBraiding_iff (σ : TensorEndo G) : IsBraiding σ ↔
    IsPreBraiding σ ∧ ∃ τ : TensorEndo G, τ.comp σ = FixedHom.id _ ∧ σ.comp τ = FixedHom.id _ :=
  Iff.rfl

namespace IsPreBraiding

variable {σ : TensorEndo G}

private lemma star_eq_of_tensorHom_eq {a c : G}
    {t₁ t₂ : TensorHom (inferInstance : Quiver G) inferInstance a c} (h : t₁ = t₂) :
    (⟨t₁.mid, t₁.fst⟩ : Quiver.Star a) = ⟨t₂.mid, t₂.fst⟩ := by subst h; rfl

private lemma costar_eq_of_tensorHom_eq {a c : G}
    {t₁ t₂ : TensorHom (inferInstance : Quiver G) inferInstance a c} (h : t₁ = t₂) :
    (⟨t₁.mid, t₁.snd⟩ : Quiver.Costar c) = ⟨t₂.mid, t₂.snd⟩ := by subst h; rfl

/-- By (BG2), `leftActMap σ (𝟙 a)` acts as the identity on `Quiver.Star a`. -/
theorem leftActMap_id (hσ : IsPreBraiding σ) {a : G} (s : Quiver.Star a) :
    leftActMap σ (𝟙 a) s = s := by rcases s with ⟨_, x⟩; exact star_eq_of_tensorHom_eq (hσ.bg2 x)

/-- By (BG4), `leftActMap σ` is a left action of `G` on stars. -/
theorem leftActMap_comp (hσ : IsPreBraiding σ) {a b c : G} (x : a ⟶ b) (y : b ⟶ c)
    (s : Quiver.Star c) : leftActMap σ (x ≫ y) s = leftActMap σ x (leftActMap σ y s) := by
  rcases s with ⟨_, z⟩; exact star_eq_of_tensorHom_eq (hσ.bg4 x y z)

/-- By (BG1), `rightActMap σ (𝟙 b)` acts as the identity on `Quiver.Costar b`. -/
theorem rightActMap_id (hσ : IsPreBraiding σ) {b : G} (s : Quiver.Costar b) :
    rightActMap σ (𝟙 b) s = s := by rcases s with ⟨_, x⟩; exact costar_eq_of_tensorHom_eq (hσ.bg1 x)

/-- By (BG3), `rightActMap σ` is a right action of `G` on costars. -/
theorem rightActMap_comp (hσ : IsPreBraiding σ) {b c d : G} (y : b ⟶ c) (z : c ⟶ d)
    (s : Quiver.Costar b) : rightActMap σ (y ≫ z) s = rightActMap σ z (rightActMap σ y s) := by
  rcases s with ⟨_, x⟩; exact costar_eq_of_tensorHom_eq (hσ.bg3 x y z)

/-- Every pre-braiding on a groupoid is non-degenerate. -/
theorem isNondegenerate (hσ : IsPreBraiding σ) : IsNondegenerate σ :=
  ⟨fun _ _ x ↦ Function.bijective_iff_has_inverse.mpr ⟨leftActMap σ (Groupoid.inv x),
      fun s ↦ by
        rw [← hσ.leftActMap_comp (Groupoid.inv x) x s, Groupoid.inv_comp, hσ.leftActMap_id],
      fun s ↦ by
        rw [← hσ.leftActMap_comp x (Groupoid.inv x) s, Groupoid.comp_inv, hσ.leftActMap_id]⟩,
    fun _ _ y ↦ Function.bijective_iff_has_inverse.mpr ⟨rightActMap σ (Groupoid.inv y),
      fun s ↦ by
        rw [← hσ.rightActMap_comp y (Groupoid.inv y) s, Groupoid.comp_inv, hσ.rightActMap_id],
      fun s ↦ by
        rw [← hσ.rightActMap_comp (Groupoid.inv y) y s, Groupoid.inv_comp, hσ.rightActMap_id]⟩⟩

/-- An involutive pre-braiding on any groupoid is a braiding. -/
theorem isBraiding_of_isInvolutive (hσ : IsPreBraiding σ) (hinv : IsInvolutive σ) :
    IsBraiding σ := ⟨hσ, σ, hinv, hinv⟩

private lemma tensorTriple_eq_of_star_costar_comp {a d m₁ m₂ n₁ n₂ : G}
    (x₁ : a ⟶ m₁) (y₁ : m₁ ⟶ m₂) (z₁ : m₂ ⟶ d) (x₂ : a ⟶ n₁) (y₂ : n₁ ⟶ n₂) (z₂ : n₂ ⟶ d)
    (h1 : (⟨m₁, x₁⟩ : Quiver.Star a) = ⟨n₁, x₂⟩) (h3 : (⟨m₂, z₁⟩ : Quiver.Costar d) = ⟨n₂, z₂⟩)
    (hcomp : x₁ ≫ y₁ ≫ z₁ = x₂ ≫ y₂ ≫ z₂) :
    (⟨m₂, ⟨m₁, x₁, y₁⟩, z₁⟩ :
        TensorHom (tensor (inferInstance : Quiver G) inferInstance) inferInstance a d) =
      ⟨n₂, ⟨n₁, x₂, y₂⟩, z₂⟩ := by
  cases h1; cases h3
  have hy : y₁ = y₂ :=
    (cancel_epi x₁).mp ((cancel_mono z₁).mp (by simpa only [Category.assoc] using hcomp))
  subst hy; rfl

/-- Every pre-braiding on a groupoid satisfies the quiver-theoretic Yang--Baxter equation. -/
theorem isYangBaxterMap (hσ : IsPreBraiding σ) : IsYangBaxterMap σ := by
  rw [isYangBaxterMap_iff, FixedHom.ext_iff']; rintro a d ⟨c, ⟨b, x, y⟩, z⟩
  simp only [FixedHom.comp_apply, sigma12_apply, sigma23_apply, sigma_apply_mk]
  refine tensorTriple_eq_of_star_costar_comp _ _ _ _ _ _ ?_ ?_ ?_
  · calc leftActMap σ (lAct σ x y) (leftActMap σ (rAct σ x y) ⟨d, z⟩)
        = leftActMap σ (lAct σ x y ≫ rAct σ x y) ⟨d, z⟩ := (hσ.leftActMap_comp _ _ _).symm
      _ = leftActMap σ (x ≫ y) ⟨d, z⟩ := by rw [hσ.bg5]
      _ = leftActMap σ x (leftActMap σ y ⟨d, z⟩) := hσ.leftActMap_comp x y ⟨d, z⟩
  · calc rightActMap σ z (rightActMap σ y ⟨a, x⟩)
        = rightActMap σ (y ≫ z) ⟨a, x⟩ := (hσ.rightActMap_comp y z ⟨a, x⟩).symm
      _ = rightActMap σ (lAct σ y z ≫ rAct σ y z) ⟨a, x⟩ := by rw [hσ.bg5]
      _ = rightActMap σ (rAct σ y z) (rightActMap σ (lAct σ y z) ⟨a, x⟩) :=
          hσ.rightActMap_comp _ _ _
  · simp only [← Category.assoc, hσ.bg5]
    rw [Category.assoc, hσ.bg5, ← Category.assoc, hσ.bg5, Category.assoc, ← hσ.bg5 y z,
      ← Category.assoc, ← hσ.bg5 x (lAct σ y z), Category.assoc, ← hσ.bg5]

end IsPreBraiding
end BraidedGroupoid

/-! ### 3. Ternary-operation dictionary on PH groupoids -/

section TernaryDictionary

/-- In a Schurian quiver, two `TensorHom`s with the same middle vertex coincide. -/
theorem isSchurian_tensorHom_ext {V : Type u} [Q : Quiver.{v} V] [IsSchurian V] {a c : V}
    {t₁ t₂ : TensorHom Q Q a c} (h : t₁.mid = t₂.mid) : t₁ = t₂ := by
  cases t₁; cases t₂; dsimp only at h; subst h; congr 1 <;> exact IsSchurian.hom_eq _ _

private lemma isSchurian_tensorTriple_ext {V : Type u} [Q : Quiver.{v} V] [IsSchurian V] {a d : V}
    {t₁ t₂ : TensorHom (tensor Q Q) Q a d}
    (h1 : t₁.fst.mid = t₂.fst.mid) (h2 : t₁.mid = t₂.mid) : t₁ = t₂ := by
  cases t₁; cases t₂; dsimp only at h2; subst h2
  congr 1; · exact isSchurian_tensorHom_ext h1
  · exact IsSchurian.hom_eq _ _

private lemma isSchurian_star_ext {V : Type u} [Q : Quiver.{v} V] [IsSchurian V] {a : V}
    {s₁ s₂ : Quiver.Star a} (h : s₁.1 = s₂.1) : s₁ = s₂ := by
  cases s₁; cases s₂; dsimp only at h; subst h; congr 1; exact IsSchurian.hom_eq _ _

private lemma isSchurian_costar_ext {V : Type u} [Q : Quiver.{v} V] [IsSchurian V] {c : V}
    {s₁ s₂ : Quiver.Costar c} (h : s₁.1 = s₂.1) : s₁ = s₂ := by
  cases s₁; cases s₂; dsimp only at h; subst h; congr 1; exact IsSchurian.hom_eq _ _

section GeneralCompleteOne

variable {G : Type u} [Q : Quiver.{v} G] [IsCompleteOne G]

/-- Extract the ternary operation on vertices of a 1-complete quiver from `σ : TensorEndo G`. -/
@[expose] noncomputable def ternaryOfFixedHom (σ : TensorEndo G) (a b c : G) : G :=
  midVertex σ (Classical.choice (IsCompleteOne.nonempty_hom a b))
    (Classical.choice (IsCompleteOne.nonempty_hom b c))

/-- On a 1-complete quiver, `midVertex σ x y` depends only on the vertices `a, b, c`. -/
theorem midVertex_eq_ternaryOfFixedHom (σ : TensorEndo G) {a b c : G} (x : a ⟶ b) (y : b ⟶ c) :
    midVertex σ x y = ternaryOfFixedHom σ a b c := by
  dsimp only [ternaryOfFixedHom]; rw [IsSchurian.hom_eq x, IsSchurian.hom_eq y]

private lemma sigma_mid_eq_ternary (σ : TensorEndo G) {a b c : G} (x : a ⟶ b) (y : b ⟶ c) :
    (σ ⟨b, x, y⟩).mid = ternaryOfFixedHom σ a b c := midVertex_eq_ternaryOfFixedHom σ x y

/-- Construct `TensorEndo G` on a 1-complete quiver from a ternary operation on `G`. -/
@[expose] noncomputable def fixedHomOfTernary (op : G → G → G → G) : TensorEndo G where
  toFun {a c} t := ⟨op a t.mid c, Classical.choice (IsCompleteOne.nonempty_hom a (op a t.mid c)),
    Classical.choice (IsCompleteOne.nonempty_hom (op a t.mid c) c)⟩

@[simp, grind =] theorem ternaryOfFixedHom_fixedHomOfTernary (op : G → G → G → G) (a b c : G) :
    ternaryOfFixedHom (fixedHomOfTernary (Q := Q) op) a b c = op a b c := rfl

/-- Bijection between `TensorEndo G` and ternary operations on `G`. -/
noncomputable def fixedHomEquivTernary : TensorEndo G ≃ (G → G → G → G) where
  toFun := ternaryOfFixedHom; invFun := fixedHomOfTernary
  left_inv σ := by
    ext a c t; exact isSchurian_tensorHom_ext (midVertex_eq_ternaryOfFixedHom σ _ _).symm
  right_inv _ := rfl

private noncomputable def starEquivVertex (a : G) : Quiver.Star a ≃ G :=
  ⟨fun s ↦ s.1, fun b ↦ ⟨b, Classical.choice (IsCompleteOne.nonempty_hom a b)⟩,
    fun _ ↦ isSchurian_star_ext rfl, fun _ ↦ rfl⟩

private noncomputable def costarEquivVertex (c : G) : Quiver.Costar c ≃ G :=
  ⟨fun s ↦ s.1, fun a ↦ ⟨a, Classical.choice (IsCompleteOne.nonempty_hom a c)⟩,
    fun _ ↦ isSchurian_costar_ext rfl, fun _ ↦ rfl⟩

/-- Characterization of Yang--Baxter maps on a 1-complete quiver via ternary operations. -/
theorem isYangBaxterMap_iff_ternary (σ : TensorEndo G) :
    IsYangBaxterMap σ ↔ ∀ a b c d : G, let op := ternaryOfFixedHom σ
      op a (op a b c) (op (op a b c) c d) = op a b (op b c d) ∧
      op (op a b (op b c d)) (op b c d) d = op (op a b c) c d := by
  rw [isYangBaxterMap_iff, FixedHom.ext_iff']; constructor
  · intro h a b c d
    have heq := h (⟨c, ⟨b, Classical.choice (IsCompleteOne.nonempty_hom a b),
      Classical.choice (IsCompleteOne.nonempty_hom b c)⟩,
      Classical.choice (IsCompleteOne.nonempty_hom c d)⟩ : TensorHom (tensor Q Q) Q a d)
    have hm1 := congrArg (fun t ↦ t.fst.mid) heq; have hm2 := congrArg TensorHom.mid heq
    simp only [FixedHom.comp_apply, sigma12_apply, sigma23_apply, sigma_apply_mk,
      midVertex_eq_ternaryOfFixedHom] at hm1 hm2
    exact ⟨hm1, hm2.symm⟩
  · rintro h a d ⟨c, ⟨b, x, y⟩, z⟩
    simp only [FixedHom.comp_apply, sigma12_apply, sigma23_apply, sigma_apply_mk]
    refine isSchurian_tensorTriple_ext ?_ ?_
    · simpa only [midVertex_eq_ternaryOfFixedHom] using (h a b c d).1
    · simpa only [midVertex_eq_ternaryOfFixedHom] using (h a b c d).2.symm

/-- Characterization of involutivity on a 1-complete quiver via the ternary operation. -/
theorem isInvolutive_iff_ternary (σ : TensorEndo G) :
    IsInvolutive σ ↔ ∀ a b c : G, ternaryOfFixedHom σ a (ternaryOfFixedHom σ a b c) c = b := by
  rw [isInvolutive_iff, FixedHom.ext_iff']; constructor
  · intro h a b c
    have heq := congrArg TensorHom.mid (h (⟨b, Classical.choice (IsCompleteOne.nonempty_hom a b),
      Classical.choice (IsCompleteOne.nonempty_hom b c)⟩ : TensorHom Q Q a c))
    change (σ (σ ⟨b, _, _⟩)).mid = b at heq
    rwa [sigma_apply_mk, sigma_mid_eq_ternary, midVertex_eq_ternaryOfFixedHom] at heq
  · rintro h a c ⟨b, x, y⟩; refine isSchurian_tensorHom_ext ?_
    change (σ (σ ⟨b, x, y⟩)).mid = b
    rw [sigma_apply_mk, sigma_mid_eq_ternary, midVertex_eq_ternaryOfFixedHom]; exact h a b c

/-- Characterization of non-degeneracy on a 1-complete quiver via the ternary operation. -/
theorem isNondegenerate_iff_ternary (σ : TensorEndo G) :
    IsNondegenerate σ ↔ (∀ b c : G, Function.Bijective (fun a ↦ ternaryOfFixedHom σ a b c)) ∧
      (∀ a b : G, Function.Bijective (fun c ↦ ternaryOfFixedHom σ a b c)) := by
  rw [isNondegenerate_iff, isLeftNondegenerate_iff, isRightNondegenerate_iff, and_comm]
  refine and_congr ⟨fun h b c ↦ ?_, fun h b c y ↦ ?_⟩ ⟨fun h a b ↦ ?_, fun h a b x ↦ ?_⟩
  · have hy := Classical.choice (IsCompleteOne.nonempty_hom b c)
    have hc : (fun a ↦ ternaryOfFixedHom σ a b c) =
        costarEquivVertex c ∘ rightActMap σ hy ∘ (costarEquivVertex b).symm :=
      funext fun _ ↦ (midVertex_eq_ternaryOfFixedHom σ _ hy).symm
    rw [hc]; exact (costarEquivVertex c).bijective.comp
      ((h hy).comp (costarEquivVertex b).symm.bijective)
  · have hc : rightActMap σ y =
        (costarEquivVertex c).symm ∘ (fun a ↦ ternaryOfFixedHom σ a b c) ∘ costarEquivVertex b :=
      funext fun s ↦ isSchurian_costar_ext (midVertex_eq_ternaryOfFixedHom σ s.2 y)
    rw [hc]; exact (costarEquivVertex c).symm.bijective.comp
      ((h b c).comp (costarEquivVertex b).bijective)
  · have hx := Classical.choice (IsCompleteOne.nonempty_hom a b)
    have hc : (fun c ↦ ternaryOfFixedHom σ a b c) =
        starEquivVertex a ∘ leftActMap σ hx ∘ (starEquivVertex b).symm :=
      funext fun _ ↦ (midVertex_eq_ternaryOfFixedHom σ hx _).symm
    rw [hc]; exact (starEquivVertex a).bijective.comp
      ((h hx).comp (starEquivVertex b).symm.bijective)
  · have hc : leftActMap σ x =
        (starEquivVertex a).symm ∘ (fun c ↦ ternaryOfFixedHom σ a b c) ∘ starEquivVertex b :=
      funext fun s ↦ isSchurian_star_ext (midVertex_eq_ternaryOfFixedHom σ x s.2)
    rw [hc]; exact (starEquivVertex a).symm.bijective.comp
      ((h a b).comp (starEquivVertex b).bijective)

end GeneralCompleteOne

section CodiscreteAndPair

variable {Λ : Type u}

/-- Computable endomorphism of `Codiscrete Λ ⊗ Codiscrete Λ` from `op : Λ → Λ → Λ → Λ`. -/
@[expose] def codiscreteFixedHomOfTernary (op : Λ → Λ → Λ → Λ) : TensorEndo (Codiscrete Λ) where
  toFun {a c} t := ⟨⟨op a.as t.mid.as c.as⟩, (), ()⟩

/-- Computable extraction of the ternary operation on `Λ` from `σ` on `Codiscrete Λ`. -/
@[expose] def ternaryOfCodiscreteFixedHom (σ : TensorEndo (Codiscrete Λ)) (a b c : Λ) : Λ :=
  (midVertex σ (a := Codiscrete.mk a) (b := Codiscrete.mk b) (c := Codiscrete.mk c) () ()).as

@[simp, grind =] theorem codiscreteFixedHomOfTernary_apply (op : Λ → Λ → Λ → Λ)
    {a c : Codiscrete Λ} (t : TensorHom (inferInstance : Quiver (Codiscrete Λ)) inferInstance a c) :
    codiscreteFixedHomOfTernary op t = ⟨⟨op a.as t.mid.as c.as⟩, (), ()⟩ := rfl
@[simp, grind =] theorem ternaryOfCodiscreteFixedHom_codiscreteFixedHomOfTernary
    (op : Λ → Λ → Λ → Λ) (a b c : Λ) :
    ternaryOfCodiscreteFixedHom (codiscreteFixedHomOfTernary op) a b c = op a b c := rfl
@[simp] theorem codiscreteFixedHomOfTernary_ternaryOfCodiscreteFixedHom
    (σ : TensorEndo (Codiscrete Λ)) :
    codiscreteFixedHomOfTernary (ternaryOfCodiscreteFixedHom σ) = σ := by
  ext ⟨a⟩ ⟨c⟩ ⟨⟨b⟩, ⟨⟩, ⟨⟩⟩; exact isSchurian_tensorHom_ext rfl

/-- Computable equivalence between `TensorEndo (Codiscrete Λ)` and ternary operations on `Λ`. -/
@[expose] def codiscreteFixedHomEquivTernary (Λ : Type u) :
    TensorEndo (Codiscrete Λ) ≃ (Λ → Λ → Λ → Λ) where
  toFun := ternaryOfCodiscreteFixedHom; invFun := codiscreteFixedHomOfTernary
  left_inv := codiscreteFixedHomOfTernary_ternaryOfCodiscreteFixedHom; right_inv _ := rfl

/-- On `Codiscrete Λ`, `codiscreteFixedHomOfTernary op` is a YBM iff `op` satisfies the two
ternary Yang--Baxter identities. -/
theorem isYangBaxterMap_codiscreteFixedHomOfTernary_iff (op : Λ → Λ → Λ → Λ) :
    IsYangBaxterMap (codiscreteFixedHomOfTernary op) ↔
      ∀ a b c d : Λ,
        op a (op a b c) (op (op a b c) c d) = op a b (op b c d) ∧
        op (op a b (op b c d)) (op b c d) d = op (op a b c) c d := by
  rw [isYangBaxterMap_iff_ternary]
  exact ⟨fun h a b c d ↦ ⟨congrArg Codiscrete.as (h ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩).1,
      congrArg Codiscrete.as (h ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩).2⟩,
    fun h ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ ↦ ⟨congrArg Codiscrete.mk (h a b c d).1,
      congrArg Codiscrete.mk (h a b c d).2⟩⟩

/-- On `Codiscrete Λ`, `codiscreteFixedHomOfTernary op` is involutive iff
`op a (op a b c) c = b` for all `a, b, c : Λ`. -/
theorem isInvolutive_codiscreteFixedHomOfTernary_iff (op : Λ → Λ → Λ → Λ) :
    IsInvolutive (codiscreteFixedHomOfTernary op) ↔ ∀ a b c : Λ, op a (op a b c) c = b := by
  rw [isInvolutive_iff_ternary]
  exact ⟨fun h a b c ↦ congrArg Codiscrete.as (h ⟨a⟩ ⟨b⟩ ⟨c⟩),
    fun h ⟨a⟩ ⟨b⟩ ⟨c⟩ ↦ congrArg Codiscrete.mk (h a b c)⟩

/-- On `Codiscrete Λ`, `codiscreteFixedHomOfTernary op` is non-degenerate iff `a ↦ op a b c` is
bijective for all `b, c` and `c ↦ op a b c` is bijective for all `a, b`. -/
theorem isNondegenerate_codiscreteFixedHomOfTernary_iff (op : Λ → Λ → Λ → Λ) :
    IsNondegenerate (codiscreteFixedHomOfTernary op) ↔
      (∀ b c : Λ, Function.Bijective (fun a ↦ op a b c)) ∧
      (∀ a b : Λ, Function.Bijective (fun c ↦ op a b c)) := by
  rw [isNondegenerate_iff_ternary]
  exact ⟨fun ⟨hr, hl⟩ ↦ ⟨fun b c ↦
        codiscreteEquiv.bijective.comp ((hr ⟨b⟩ ⟨c⟩).comp codiscreteEquiv.symm.bijective),
      fun a b ↦ codiscreteEquiv.bijective.comp ((hl ⟨a⟩ ⟨b⟩).comp codiscreteEquiv.symm.bijective)⟩,
    fun ⟨hr, hl⟩ ↦ ⟨fun ⟨b⟩ ⟨c⟩ ↦
        codiscreteEquiv.symm.bijective.comp ((hr b c).comp codiscreteEquiv.bijective),
      fun ⟨a⟩ ⟨b⟩ ↦ codiscreteEquiv.symm.bijective.comp ((hl a b).comp codiscreteEquiv.bijective)⟩⟩

/-- Computable endomorphism of `pairGroupoid.{v} Λ ⊗ pairGroupoid.{v} Λ` from `op`. -/
@[expose] def pairFixedHomOfTernary (op : Λ → Λ → Λ → Λ) :
    @TensorEndo Λ (pairGroupoid.{v} Λ).toQuiver where
  toFun {a c} t := ⟨op a t.mid c, PUnit.unit, PUnit.unit⟩

end CodiscreteAndPair
end TernaryDictionary

/-! ### 4. Pre-braidings on PH groupoids, bijectivity, and heaps -/

section PreBraidingAndHeap

section GeneralPH

variable {G : Type u} [Groupoid.{v} G] [IsCompleteOne G]

/-- A fixed-vertex endomorphism `σ` on a PH groupoid is a pre-braiding iff its associated ternary
operation is a Prüfer--Baer heap operation. -/
theorem isPreBraiding_iff_isHeapOp (σ : TensorEndo G) :
    IsPreBraiding σ ↔ IsHeapOp (ternaryOfFixedHom σ) := by
  rw [isPreBraiding_iff, isHeapOp_iff_weakAssoc]; constructor
  · rintro ⟨h1, h2, h3, h4, _⟩
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b c d ↦ ?_, fun a b c d ↦ ?_⟩
    · have hm := congrArg TensorHom.mid (h1 (Classical.choice (IsCompleteOne.nonempty_hom a b)))
      rwa [sigma_mid_eq_ternary] at hm
    · have hm := congrArg TensorHom.mid (h2 (Classical.choice (IsCompleteOne.nonempty_hom a b)))
      rwa [sigma_mid_eq_ternary] at hm
    · have hm := congrArg TensorHom.mid (h3 (Classical.choice (IsCompleteOne.nonempty_hom a b))
        (Classical.choice (IsCompleteOne.nonempty_hom b c))
        (Classical.choice (IsCompleteOne.nonempty_hom c d)))
      simpa only [sigma_mid_eq_ternary, midVertex_eq_ternaryOfFixedHom] using hm
    · have hm := congrArg TensorHom.mid (h4 (Classical.choice (IsCompleteOne.nonempty_hom a b))
        (Classical.choice (IsCompleteOne.nonempty_hom b c))
        (Classical.choice (IsCompleteOne.nonempty_hom c d)))
      simpa only [sigma_mid_eq_ternary, midVertex_eq_ternaryOfFixedHom] using hm
  · rintro ⟨hmr, hml, hwa1, hwa2⟩
    refine ⟨fun a b x ↦ isSchurian_tensorHom_ext (by rw [sigma_mid_eq_ternary]; exact hmr a b),
      fun a b x ↦ isSchurian_tensorHom_ext (by rw [sigma_mid_eq_ternary]; exact hml a b),
      fun a b c d x y z ↦ isSchurian_tensorHom_ext (by
        change (σ ⟨b, x, y ≫ z⟩).mid = midVertex σ (rAct σ x y) z
        rw [sigma_mid_eq_ternary, midVertex_eq_ternaryOfFixedHom,
          midVertex_eq_ternaryOfFixedHom]; exact hwa1 a b c d),
      fun a b c d x y z ↦ isSchurian_tensorHom_ext (by
        change (σ ⟨c, x ≫ y, z⟩).mid = midVertex σ x (lAct σ y z)
        rw [sigma_mid_eq_ternary, midVertex_eq_ternaryOfFixedHom,
          midVertex_eq_ternaryOfFixedHom]; exact hwa2 a b c d),
      fun _ _ _ _ _ ↦ IsSchurian.hom_eq _ _⟩

/-- Every pre-braiding on a PH groupoid is invertible (hence a braiding), with inverse obtained
by reversing the outer arguments of the associated heap operation. -/
theorem IsPreBraiding.isBraiding_of_isCompleteOne {σ : TensorEndo G} (hσ : IsPreBraiding σ) :
    IsBraiding σ := by
  let hHeap : Heap G := Heap.ofIsHeapOp (ternaryOfFixedHom σ) ((isPreBraiding_iff_isHeapOp σ).mp hσ)
  let τ := fixedHomOfTernary (Q := (inferInstance : Quiver G))
    (fun a b c ↦ ternaryOfFixedHom σ c b a)
  refine ⟨hσ, τ, ?_, ?_⟩
  · ext a c ⟨b, x, y⟩; refine isSchurian_tensorHom_ext ?_
    change (τ (σ ⟨b, x, y⟩)).mid = b
    rw [sigma_apply_mk, sigma_mid_eq_ternary, ternaryOfFixedHom_fixedHomOfTernary,
      midVertex_eq_ternaryOfFixedHom]
    have hcalc : @Ternar.br G hHeap.toTernar c (@Ternar.br G hHeap.toTernar a b c) a = b := by
      rw [@Semiheap.br_assoc_mid_right G hHeap.toSemiheap c c b a a,
        @Heap.br_self_right G hHeap, @Heap.br_self_left G hHeap]
    simpa only [hHeap, Heap.ofIsHeapOp_br] using hcalc
  · ext a c ⟨b, x, y⟩; refine isSchurian_tensorHom_ext ?_
    change (σ (τ ⟨b, x, y⟩)).mid = b
    rw [sigma_apply_mk, sigma_mid_eq_ternary, midVertex_eq_ternaryOfFixedHom,
      ternaryOfFixedHom_fixedHomOfTernary]
    have hcalc : @Ternar.br G hHeap.toTernar a (@Ternar.br G hHeap.toTernar c b a) c = b := by
      rw [@Semiheap.br_assoc_mid_right G hHeap.toSemiheap a a b c c,
        @Heap.br_self_right G hHeap, @Heap.br_self_left G hHeap]
    simpa only [hHeap, Heap.ofIsHeapOp_br] using hcalc

/-- Left cancellation in a pre-braided PH groupoid: `op b a (op a b c) = c`. -/
theorem IsPreBraiding.ternary_cancel_left {σ : TensorEndo G} (hσ : IsPreBraiding σ) (a b c : G) :
    ternaryOfFixedHom σ b a (ternaryOfFixedHom σ a b c) = c := by
  simpa only [Heap.ofIsHeapOp_br] using
    @Heap.br_cancel_left G
      (Heap.ofIsHeapOp (ternaryOfFixedHom σ) ((isPreBraiding_iff_isHeapOp σ).mp hσ)) a b c

/-- Right cancellation in a pre-braided PH groupoid: `op (op a b c) c b = a`. -/
theorem IsPreBraiding.ternary_cancel_right {σ : TensorEndo G} (hσ : IsPreBraiding σ) (a b c : G) :
    ternaryOfFixedHom σ (ternaryOfFixedHom σ a b c) c b = a := by
  simpa only [Heap.ofIsHeapOp_br] using
    @Heap.br_cancel_right G
      (Heap.ofIsHeapOp (ternaryOfFixedHom σ) ((isPreBraiding_iff_isHeapOp σ).mp hσ)) a b c

/-- For an involutive pre-braiding on a PH groupoid, `op c b a = op a b c`,
`op b c (op a b c) = a`, and `op (op b c a) b c = a`. -/
theorem IsPreBraiding.ternary_involutive_identities {σ : TensorEndo G} (hσ : IsPreBraiding σ)
    (hinv : IsInvolutive σ) (a b c : G) :
    ternaryOfFixedHom σ b c (ternaryOfFixedHom σ a b c) = a ∧
      ternaryOfFixedHom σ (ternaryOfFixedHom σ b c a) b c = a ∧
      ternaryOfFixedHom σ c b a = ternaryOfFixedHom σ a b c := by
  let hHeap : Heap G := Heap.ofIsHeapOp (ternaryOfFixedHom σ) ((isPreBraiding_iff_isHeapOp σ).mp hσ)
  have hcomm_br :=
    (@Heap.isAbelian_iff_involutive G hHeap).mpr
      (by simpa only [hHeap, Heap.ofIsHeapOp_br] using (isInvolutive_iff_ternary σ).mp hinv)
  have hcomm : ∀ x y z : G, ternaryOfFixedHom σ x y z = ternaryOfFixedHom σ z y x := by
    intro x y z
    simpa only [hHeap, Heap.ofIsHeapOp_br] using
      @Semiheap.IsAbelian.br_comm G hHeap.toTernar hcomm_br x y z
  exact ⟨by rw [hcomm a b c]; exact hσ.ternary_cancel_left c b a,
    by rw [hcomm b c a]; exact hσ.ternary_cancel_right a c b, (hcomm a b c).symm⟩

/-- Bijectivity and symmetry of the ternary operation of a pre-braided PH groupoid. -/
theorem ternary_operation_bijective {σ : TensorEndo G} (hσ : IsPreBraiding σ) :
    (∀ a b : G,
      Function.LeftInverse (fun c ↦ ternaryOfFixedHom σ b a c)
        (fun c ↦ ternaryOfFixedHom σ a b c) ∧
      Function.RightInverse (fun c ↦ ternaryOfFixedHom σ b a c)
        (fun c ↦ ternaryOfFixedHom σ a b c)) ∧
    (∀ b c : G,
      Function.LeftInverse (fun a ↦ ternaryOfFixedHom σ a c b)
        (fun a ↦ ternaryOfFixedHom σ a b c) ∧
      Function.RightInverse (fun a ↦ ternaryOfFixedHom σ a c b)
        (fun a ↦ ternaryOfFixedHom σ a b c)) ∧
    (IsInvolutive σ → ∀ a b c : G,
      ternaryOfFixedHom σ b c (ternaryOfFixedHom σ a b c) = a ∧
      ternaryOfFixedHom σ (ternaryOfFixedHom σ b c a) b c = a ∧
      ternaryOfFixedHom σ c b a = ternaryOfFixedHom σ a b c) :=
  ⟨fun a b ↦ ⟨fun c ↦ hσ.ternary_cancel_left a b c, fun c ↦ hσ.ternary_cancel_left b a c⟩,
    fun b c ↦ ⟨fun a ↦ hσ.ternary_cancel_right a b c, fun a ↦ hσ.ternary_cancel_right a c b⟩,
    fun hinv a b c ↦ hσ.ternary_involutive_identities hinv a b c⟩

end GeneralPH

section CodiscreteAndPairPreBraiding

variable {Λ : Type u}

/-- A ternary operation `op` on `Λ` induces a pre-braiding on `Codiscrete Λ` iff `IsHeapOp op`. -/
theorem isPreBraiding_codiscreteFixedHomOfTernary_iff (op : Λ → Λ → Λ → Λ) :
    IsPreBraiding (codiscreteFixedHomOfTernary op) ↔ IsHeapOp op := by
  rw [isPreBraiding_iff_isHeapOp, isHeapOp_iff, isHeapOp_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun a b ↦ congrArg Codiscrete.as (h1 ⟨a⟩ ⟨b⟩),
      fun a b ↦ congrArg Codiscrete.as (h2 ⟨a⟩ ⟨b⟩),
      fun a b c d e ↦ congrArg Codiscrete.as (h3 ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ ⟨e⟩)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun ⟨a⟩ ⟨b⟩ ↦ congrArg Codiscrete.mk (h1 a b),
      fun ⟨a⟩ ⟨b⟩ ↦ congrArg Codiscrete.mk (h2 a b),
      fun ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ ⟨e⟩ ↦ congrArg Codiscrete.mk (h3 a b c d e)⟩⟩

/-- A ternary operation `op` on `Λ` induces a pre-braiding on `pairGroupoid.{v} Λ` iff
`IsHeapOp op`. -/
theorem isPreBraiding_pairFixedHomOfTernary_iff (op : Λ → Λ → Λ → Λ) :
    @IsPreBraiding Λ (pairGroupoid.{v} Λ) (pairFixedHomOfTernary.{v} op) ↔ IsHeapOp op :=
  @isPreBraiding_iff_isHeapOp Λ (pairGroupoid.{v} Λ)
    (isCompleteOne_pairGroupoid.{v} Λ) (pairFixedHomOfTernary.{v} op)

/-- Canonical equivalence between heap structures on `Λ` and pre-braidings on `Codiscrete Λ`. -/
@[expose] def heapEquivCodiscretePreBraiding (Λ : Type u) :
    Heap Λ ≃ { σ : TensorEndo (Codiscrete Λ) // IsPreBraiding σ } where
  toFun H := ⟨codiscreteFixedHomOfTernary (@Ternar.br Λ H.toTernar),
    (isPreBraiding_codiscreteFixedHomOfTernary_iff (@Ternar.br Λ H.toTernar)).mpr
      (@Heap.isHeapOp Λ H)⟩
  invFun σ := Heap.ofIsHeapOp (ternaryOfCodiscreteFixedHom σ.1)
    ((isPreBraiding_codiscreteFixedHomOfTernary_iff _).mp
      (by rw [codiscreteFixedHomOfTernary_ternaryOfCodiscreteFixedHom]; exact σ.2))
  left_inv _ := Heap.ext fun _ _ _ ↦ Heap.ofIsHeapOp_br _ _ _ _ _
  right_inv σ := Subtype.ext (codiscreteFixedHomOfTernary_ternaryOfCodiscreteFixedHom σ.1)

@[simp, grind =] theorem heapEquivCodiscretePreBraiding_apply_val (Λ : Type u) (H : Heap Λ) :
    (heapEquivCodiscretePreBraiding Λ H).1 =
      codiscreteFixedHomOfTernary (@Ternar.br Λ H.toTernar) := rfl

/-- Equivalence between abelian heaps on `Λ` and involutive braidings on `Codiscrete Λ`. -/
def abelianHeapEquivCodiscreteInvolutiveBraiding (Λ : Type u) :
    { H : Heap Λ // @Semiheap.IsAbelian Λ H.toTernar } ≃
      { σ : TensorEndo (Codiscrete Λ) // IsBraiding σ ∧ IsInvolutive σ } where
  toFun H :=
    let σ := codiscreteFixedHomOfTernary (@Ternar.br Λ H.1.toTernar)
    let hpre : IsPreBraiding σ :=
      (isPreBraiding_codiscreteFixedHomOfTernary_iff (@Ternar.br Λ H.1.toTernar)).mpr
        (@Heap.isHeapOp Λ H.1)
    let hinv : IsInvolutive σ :=
      (isInvolutive_codiscreteFixedHomOfTernary_iff (@Ternar.br Λ H.1.toTernar)).mpr
        ((@Heap.isAbelian_iff_involutive Λ H.1).mp H.2)
    ⟨σ, hpre.isBraiding_of_isInvolutive hinv, hinv⟩
  invFun σ :=
    let H : Heap Λ := (heapEquivCodiscretePreBraiding Λ).symm ⟨σ.1, σ.2.1.1⟩
    ⟨H, (@Heap.isAbelian_iff_involutive Λ H).mpr fun a b c ↦ by
      have hinv := (isInvolutive_codiscreteFixedHomOfTernary_iff
        (ternaryOfCodiscreteFixedHom σ.1)).mp
        (by rw [codiscreteFixedHomOfTernary_ternaryOfCodiscreteFixedHom]; exact σ.2.2)
      exact hinv a b c⟩
  left_inv _ := Subtype.ext (Heap.ext fun _ _ _ ↦ rfl)
  right_inv σ := Subtype.ext (codiscreteFixedHomOfTernary_ternaryOfCodiscreteFixedHom σ.1)

/-- Equivalence between pointed heaps on `Λ` and pre-braidings on `Codiscrete Λ` with a vertex. -/
def pointedHeapEquivCodiscretePointedPreBraiding (Λ : Type u) :
    PointedHeap Λ ≃ (Σ _ : { σ : TensorEndo (Codiscrete Λ) // IsPreBraiding σ }, Λ) where
  toFun H := ⟨heapEquivCodiscretePreBraiding Λ H.toHeap, H.pt⟩
  invFun p := { toHeap := (heapEquivCodiscretePreBraiding Λ).symm p.1, pt := p.2 }
  left_inv _ := PointedHeap.ext (fun _ _ _ ↦ rfl) rfl
  right_inv p := Sigma.ext ((heapEquivCodiscretePreBraiding Λ).right_inv p.1) (heq_of_eq rfl)

/-- Equivalence between group structures on `Λ` and pre-braidings on `Codiscrete Λ` with a
distinguished vertex. -/
def groupEquivCodiscretePointedPreBraiding (Λ : Type u) :
    Group Λ ≃ (Σ _ : { σ : TensorEndo (Codiscrete Λ) // IsPreBraiding σ }, Λ) :=
  (groupEquivPointedHeap Λ).trans (pointedHeapEquivCodiscretePointedPreBraiding Λ)

@[simp, grind =] theorem groupEquivCodiscretePointedPreBraiding_apply_fst (Λ : Type u)
    (g : Group Λ) : (groupEquivCodiscretePointedPreBraiding Λ g).1.1 =
      codiscreteFixedHomOfTernary (@Ternar.br Λ (@Heap.ofGroup Λ g).toTernar) := by
  rw [groupEquivCodiscretePointedPreBraiding, Equiv.trans_apply, groupEquivPointedHeap_def]
  rfl
@[simp, grind =] theorem groupEquivCodiscretePointedPreBraiding_apply_snd (Λ : Type u)
    (g : Group Λ) : (groupEquivCodiscretePointedPreBraiding Λ g).2 =
      @OfNat.ofNat Λ 1 (@One.toOfNat1 Λ g.toOne) := by
  rw [groupEquivCodiscretePointedPreBraiding, Equiv.trans_apply, groupEquivPointedHeap_def]
  rfl

/-- Equivalence between commutative group structures on `Λ` and involutive braidings on
`Codiscrete Λ` with a distinguished vertex. -/
def commGroupEquivCodiscretePointedInvolutiveBraiding (Λ : Type u) :
    CommGroup Λ ≃ (Σ _ : { σ : TensorEndo (Codiscrete Λ) // IsBraiding σ ∧ IsInvolutive σ }, Λ) :=
  (commGroupEquivAbelianPointedHeap Λ).trans
    { toFun := fun H ↦ ⟨abelianHeapEquivCodiscreteInvolutiveBraiding Λ ⟨H.1.toHeap, H.2⟩, H.1.pt⟩
      invFun := fun p ↦
        let H := (abelianHeapEquivCodiscreteInvolutiveBraiding Λ).symm p.1
        ⟨{ toHeap := H.1, pt := p.2 }, H.2⟩
      left_inv := fun _ ↦ Subtype.ext (PointedHeap.ext (fun _ _ _ ↦ rfl) rfl)
      right_inv := fun p ↦
        Sigma.ext ((abelianHeapEquivCodiscreteInvolutiveBraiding Λ).right_inv p.1)
          (heq_of_eq rfl) }

end CodiscreteAndPairPreBraiding
end PreBraidingAndHeap

/-! ### 5. Intertwining weak morphisms, `BrPHGCat`, `PointedBrPHGCat`, and equivalences -/

section CategoricalEquivalence

/-- Action of a prefunctor `F : V₁ ⥤q V₂` on tensor-square arrows `TensorHom Q₁ Q₁ a c`. -/
@[expose] def mapTensorHom {V₁ : Type u₁} {V₂ : Type u₂} [Q₁ : Quiver.{v₁} V₁] [Q₂ : Quiver.{v₂} V₂]
    (F : V₁ ⥤q V₂) {a c : V₁} (t : TensorHom Q₁ Q₁ a c) : TensorHom Q₂ Q₂ (F.obj a) (F.obj c) :=
  ⟨F.obj t.mid, F.map t.fst, F.map t.snd⟩

@[simp, grind =] theorem mapTensorHom_comp {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type*}
    [Q₁ : Quiver.{v₁} V₁] [Q₂ : Quiver.{v₂} V₂] [Q₃ : Quiver V₃]
    (F : V₁ ⥤q V₂) (G : V₂ ⥤q V₃) {a c : V₁} (t : TensorHom Q₁ Q₁ a c) :
    mapTensorHom (F ⋙q G) t = mapTensorHom G (mapTensorHom F t) := rfl

/-- A weak quiver morphism `F : V₁ ⥤q V₂` intertwines `σ₁` and `σ₂` if
`(F ⊗ F) ∘ σ₁ = σ₂ ∘ (F ⊗ F)` on `TensorHom`. -/
@[expose] def IsWeakIntertwining {V₁ : Type u₁} {V₂ : Type u₂}
    [Q₁ : Quiver.{v₁} V₁] [Q₂ : Quiver.{v₂} V₂]
    (σ₁ : TensorEndo V₁) (σ₂ : TensorEndo V₂) (F : V₁ ⥤q V₂) : Prop :=
  ∀ ⦃a c : V₁⦄ (t : TensorHom Q₁ Q₁ a c), mapTensorHom F (σ₁ t) = σ₂ (mapTensorHom F t)

/-- The identity prefunctor intertwines any endomorphism `σ` with itself. -/
theorem IsWeakIntertwining.id {V : Type u} [Quiver.{v} V] (σ : TensorEndo V) :
    IsWeakIntertwining σ σ (Prefunctor.id V) := fun _ _ _ ↦ rfl

/-- Composition of weakly intertwining prefunctors is weakly intertwining. -/
theorem IsWeakIntertwining.comp {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type*}
    [Q₁ : Quiver.{v₁} V₁] [Q₂ : Quiver.{v₂} V₂] [Q₃ : Quiver V₃]
    {σ₁ : TensorEndo V₁} {σ₂ : TensorEndo V₂} {σ₃ : TensorEndo V₃} {F : V₁ ⥤q V₂} {G : V₂ ⥤q V₃}
    (hF : IsWeakIntertwining σ₁ σ₂ F) (hG : IsWeakIntertwining σ₂ σ₃ G) :
    IsWeakIntertwining σ₁ σ₃ (F ⋙q G) :=
  fun _ _ t ↦ by rw [mapTensorHom_comp, hF t, hG, mapTensorHom_comp]; rfl

/-- Between 1-complete quivers, a prefunctor intertwines `σ₁` and `σ₂` iff its vertex map
preserves the associated ternary operations. -/
theorem isWeakIntertwining_iff_map_ternary {G : Type u₁} {H : Type u₂}
    [Q₁ : Quiver.{v₁} G] [Q₂ : Quiver.{v₂} H] [IsCompleteOne G] [IsCompleteOne H]
    (σ₁ : TensorEndo G) (σ₂ : TensorEndo H) (F : G ⥤q H) :
    IsWeakIntertwining σ₁ σ₂ F ↔ ∀ a b c : G,
      F.obj (ternaryOfFixedHom σ₁ a b c) = ternaryOfFixedHom σ₂ (F.obj a) (F.obj b) (F.obj c) := by
  constructor
  · intro h a b c
    have hm := congrArg TensorHom.mid (h (⟨b, Classical.choice (IsCompleteOne.nonempty_hom a b),
      Classical.choice (IsCompleteOne.nonempty_hom b c)⟩ : TensorHom Q₁ Q₁ a c))
    change F.obj (σ₁ ⟨b, _, _⟩).mid = (σ₂ ⟨F.obj b, _, _⟩).mid at hm
    rwa [sigma_mid_eq_ternary, sigma_mid_eq_ternary] at hm
  · rintro h a c ⟨b, x, y⟩; refine isSchurian_tensorHom_ext ?_
    change F.obj (σ₁ ⟨b, x, y⟩).mid = (σ₂ ⟨F.obj b, F.map x, F.map y⟩).mid
    rw [sigma_mid_eq_ternary, sigma_mid_eq_ternary]; exact h a b c

/-- Three-way equivalence on a map `f : Λ → Λ'` between groups: preserving multiplication, being
a pointed heap morphism, and inducing a distinguished-vertex-preserving intertwining functor on
pair groupoids. -/
theorem tfae_hom_group_pointedHeap_preBraidedPH {Λ : Type u₁} {Λ' : Type u₂}
    [Group Λ] [Group Λ'] (f : Λ → Λ') :
    let σ := codiscreteFixedHomOfTernary (@Ternar.br Λ (PointedHeap.ofGroup Λ).toTernar)
    let σ' := codiscreteFixedHomOfTernary (@Ternar.br Λ' (PointedHeap.ofGroup Λ').toTernar)
    List.TFAE
      [ ∀ a b : Λ, f (a * b) = f a * f b,
        (∀ a b c : Λ, f (@Ternar.br Λ (PointedHeap.ofGroup Λ).toTernar a b c) =
            @Ternar.br Λ' (PointedHeap.ofGroup Λ').toTernar (f a) (f b) (f c)) ∧
          f (@pt Λ (PointedHeap.ofGroup Λ)) = @pt Λ' (PointedHeap.ofGroup Λ'),
        IsWeakIntertwining σ σ' (Codiscrete.functorOfFun f).toPrefunctor ∧
          (Codiscrete.functorOfFun f).obj (Codiscrete.mk 1) = Codiscrete.mk 1 ] := by
  dsimp only
  tfae_have 1 → 2
  | hmul => (isMonoidHom_iff_isPointedHeapHom f).mp
      ⟨hmul, mul_left_cancel (a := f 1) (by rw [← hmul 1 1, mul_one, mul_one])⟩
  tfae_have 2 → 3
  | ⟨hheap, hpt⟩ => by
      simp only [PointedHeap.ofGroup_pt] at hpt
      exact ⟨(isWeakIntertwining_iff_map_ternary _ _ _).mpr
        fun ⟨a⟩ ⟨b⟩ ⟨c⟩ ↦ congrArg Codiscrete.mk (hheap a b c),
        congrArg Codiscrete.mk hpt⟩
  tfae_have 3 → 1
  | ⟨hint, hpt⟩ => by
      have hpt' : f 1 = 1 := congrArg Codiscrete.as hpt
      simp only [← PointedHeap.ofGroup_pt] at hpt'
      exact ((isMonoidHom_iff_isPointedHeapHom f).mpr
        ⟨fun a b c ↦ congrArg Codiscrete.as
          ((isWeakIntertwining_iff_map_ternary _ _ _).mp hint ⟨a⟩ ⟨b⟩ ⟨c⟩),
         hpt'⟩).1
  tfae_finish

/-- Bundled category of pre-braided PH groupoids and intertwining functors. -/
structure BrPHGCat : Type (max (u + 1) (v + 1)) where
  /-- The underlying vertex type of a pre-braided PH groupoid. -/
  carrier : Type u
  /-- The groupoid structure on `carrier`. -/
  [str : Groupoid.{v} carrier]
  /-- Proof that the underlying quiver is 1-complete. -/
  [complete : IsCompleteOne carrier]
  /-- The pre-braiding on the tensor square of the PH groupoid. -/
  braiding : @TensorEndo carrier str.toQuiver
  /-- Proof that `braiding` is a pre-braiding. -/
  isPreBraiding : IsPreBraiding braiding

scoped[Papers.arxiv_2503_10327] attribute [instance] BrPHGCat.str BrPHGCat.complete

namespace BrPHGCat

/-- Coercion from a `BrPHGCat` object to its carrier type. -/
@[expose, instance_reducible]
def instCoeSort : CoeSort BrPHGCat.{v, u} (Type u) := ⟨BrPHGCat.carrier⟩

scoped[Papers.arxiv_2503_10327] attribute [instance] BrPHGCat.instCoeSort

/-- Construct a bundled `BrPHGCat` object from a pre-braided PH groupoid. -/
abbrev of (G : Type u) [Groupoid.{v} G] [IsCompleteOne G] (σ : TensorEndo G)
    (hσ : IsPreBraiding σ) : BrPHGCat.{v, u} := ⟨G, σ, hσ⟩

/-- Morphisms in `BrPHGCat`: functors intertwining the pre-braidings. -/
@[ext] structure Hom (X Y : BrPHGCat.{v, u}) : Type (max u v) where
  /-- The underlying functor of groupoids. -/
  toFunctor : X ⥤ Y
  /-- Proof that `toFunctor` intertwines the pre-braidings. -/
  intertwine : IsWeakIntertwining X.braiding Y.braiding toFunctor.toPrefunctor

/-- Category structure on `BrPHGCat`. -/
@[expose, instance_reducible] def instCategory : Category.{max u v} BrPHGCat.{v, u} where
  Hom X Y := Hom X Y
  id X := ⟨𝟭 X, IsWeakIntertwining.id X.braiding⟩
  comp f g := ⟨f.toFunctor ⋙ g.toFunctor, f.intertwine.comp g.intertwine⟩

scoped[Papers.arxiv_2503_10327] attribute [instance] BrPHGCat.instCategory

/-- Two morphisms in `BrPHGCat` coincide whenever their underlying vertex maps coincide. -/
theorem hom_ext {X Y : BrPHGCat.{v, u}} {f g : X ⟶ Y}
    (h : ∀ x : X, f.toFunctor.obj x = g.toFunctor.obj x) : f = g :=
  Hom.ext (CategoryTheory.Functor.ext h fun _ _ _ ↦ IsSchurian.hom_eq _ _)

/-- Forgetful functor from `BrPHGCat` to `PHGCat`. -/
@[expose] def forgetToPHGCat : BrPHGCat.{v, u} ⥤ PHGCat.{v, u} where
  obj X := PHGCat.of X.carrier; map f := f.toFunctor

end BrPHGCat

/-- Bundled category of pre-braided PH groupoids with a distinguished vertex, and
vertex-preserving intertwining functors. -/
structure PointedBrPHGCat : Type (max (u + 1) (v + 1)) where
  /-- The underlying vertex type. -/
  carrier : Type u
  /-- The groupoid structure on `carrier`. -/
  [str : Groupoid.{v} carrier]
  /-- Proof that the underlying quiver is 1-complete. -/
  [complete : IsCompleteOne carrier]
  /-- The pre-braiding on the tensor square of the PH groupoid. -/
  braiding : @TensorEndo carrier str.toQuiver
  /-- Proof that `braiding` is a pre-braiding. -/
  isPreBraiding : IsPreBraiding braiding
  /-- The distinguished vertex. -/
  pt : carrier

scoped[Papers.arxiv_2503_10327] attribute [instance] PointedBrPHGCat.str PointedBrPHGCat.complete

namespace PointedBrPHGCat

/-- Coercion from a `PointedBrPHGCat` object to its carrier type. -/
@[expose, instance_reducible] def instCoeSort : CoeSort PointedBrPHGCat.{v, u} (Type u) :=
  ⟨PointedBrPHGCat.carrier⟩

scoped[Papers.arxiv_2503_10327] attribute [instance] PointedBrPHGCat.instCoeSort

/-- Construct a bundled `PointedBrPHGCat` object from a pre-braided PH groupoid and a vertex. -/
abbrev of (G : Type u) [Groupoid.{v} G] [IsCompleteOne G] (σ : TensorEndo G)
    (hσ : IsPreBraiding σ) (u : G) : PointedBrPHGCat.{v, u} := ⟨G, σ, hσ, u⟩

/-- Morphisms in `PointedBrPHGCat`: intertwining functors preserving the distinguished vertex. -/
@[ext] structure Hom (X Y : PointedBrPHGCat.{v, u}) : Type (max u v) where
  /-- The underlying functor of groupoids. -/
  toFunctor : X ⥤ Y
  /-- Proof that `toFunctor` intertwines the pre-braidings. -/
  intertwine : IsWeakIntertwining X.braiding Y.braiding toFunctor.toPrefunctor
  /-- Preservation of the distinguished vertex. -/
  map_pt : toFunctor.obj X.pt = Y.pt

/-- Category structure on `PointedBrPHGCat`. -/
@[expose, instance_reducible] def instCategory : Category.{max u v} PointedBrPHGCat.{v, u} where
  Hom X Y := Hom X Y
  id X := ⟨𝟭 X, IsWeakIntertwining.id X.braiding, rfl⟩
  comp {X _ _} f g := ⟨f.toFunctor ⋙ g.toFunctor, f.intertwine.comp g.intertwine,
    by change g.toFunctor.obj (f.toFunctor.obj X.pt) = _; rw [f.map_pt, g.map_pt]⟩

scoped[Papers.arxiv_2503_10327] attribute [instance] PointedBrPHGCat.instCategory

/-- Two morphisms in `PointedBrPHGCat` coincide whenever their underlying vertex maps coincide. -/
theorem hom_ext {X Y : PointedBrPHGCat.{v, u}} {f g : X ⟶ Y}
    (h : ∀ x : X, f.toFunctor.obj x = g.toFunctor.obj x) : f = g :=
  Hom.ext (CategoryTheory.Functor.ext h fun _ _ _ ↦ IsSchurian.hom_eq _ _)

/-- Forgetful functor from `PointedBrPHGCat` to `BrPHGCat`. -/
@[expose] def forgetToBrPHGCat : PointedBrPHGCat.{v, u} ⥤ BrPHGCat.{v, u} where
  obj X := BrPHGCat.of X.carrier X.braiding X.isPreBraiding; map f := ⟨f.toFunctor, f.intertwine⟩

/-- The pointed heap structure induced on the vertex type of a pointed pre-braided PH groupoid. -/
@[expose, instance_reducible]
noncomputable def toPointedHeap (X : PointedBrPHGCat.{v, u}) : PointedHeap X.carrier where
  toHeap := Heap.ofIsHeapOp (ternaryOfFixedHom X.braiding)
    ((isPreBraiding_iff_isHeapOp X.braiding).mp X.isPreBraiding)
  pt := X.pt

/-- Functor `PointedBrPHGCat.{v, u} ⥤ PointedHeapCat.{u}` extracting the associated pointed heap
on the vertex type. -/
@[expose] noncomputable def toPointedHeapCat : PointedBrPHGCat.{v, u} ⥤ PointedHeapCat.{u} where
  obj X := @PointedHeapCat.of X.carrier (toPointedHeap X)
  map {X Y} f :=
    let _ := toPointedHeap X
    let _ := toPointedHeap Y
    PointedHeapCat.ofHom
      { toTernarHom :=
          { toFun := f.toFunctor.obj
            map_br' := fun a b c ↦
              (isWeakIntertwining_iff_map_ternary X.braiding Y.braiding
                f.toFunctor.toPrefunctor).mp f.intertwine a b c }
        map_pt' := f.map_pt }
  map_id _ := by ext x; simp only [ConcreteCategory.id_apply]; rfl
  map_comp _ _ := by ext x; simp only [ConcreteCategory.comp_apply]; rfl

theorem toPointedHeapCat_obj_carrier (X : PointedBrPHGCat.{v, u}) :
    (toPointedHeapCat.obj X).carrier = X.carrier := rfl
@[simp, grind =] theorem toPointedHeapCat_map_apply {X Y : PointedBrPHGCat.{v, u}} (f : X ⟶ Y)
    (x : toPointedHeapCat.obj X) : toPointedHeapCat.map f x = f.toFunctor.obj x := rfl

end PointedBrPHGCat

/-- Functor `PointedHeapCat.{u} ⥤ PointedBrPHGCat.{v, u}` sending a pointed heap to the
pre-braided pair groupoid on its carrier with the same distinguished vertex. -/
@[expose] def PointedHeapCat.toPointedBrPHGCat : PointedHeapCat.{u} ⥤ PointedBrPHGCat.{v, u} where
  obj X := @PointedBrPHGCat.mk X.carrier (pairGroupoid.{v} X.carrier)
    (isCompleteOne_pairGroupoid.{v} X.carrier)
    (pairFixedHomOfTernary.{v} (@Ternar.br X.carrier X.str.toTernar))
    ((isPreBraiding_pairFixedHomOfTernary_iff.{v} _).mpr (@Heap.isHeapOp X.carrier X.str.toHeap))
    X.str.pt
  map {X Y} f :=
    { toFunctor := @CategoryTheory.Functor.mk X.carrier (pairGroupoid.{v} X.carrier).toCategory
        Y.carrier (pairGroupoid.{v} Y.carrier).toCategory (fun x ↦ f x) (fun _ ↦ PUnit.unit)
        (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      intertwine := fun _ _ t ↦
        @isSchurian_tensorHom_ext Y.carrier (pairGroupoid.{v} Y.carrier).toQuiver
          (@IsCompleteOne.toIsSchurian Y.carrier (pairGroupoid.{v} Y.carrier).toQuiver
            (isCompleteOne_pairGroupoid.{v} Y.carrier)) _ _ _ _ (f.hom.map_br _ t.mid _)
      map_pt := f.hom.map_pt }
  map_id _ := PointedBrPHGCat.hom_ext fun x ↦ ConcreteCategory.id_apply (C := PointedHeapCat.{u}) x
  map_comp f g := PointedBrPHGCat.hom_ext fun x ↦
    ConcreteCategory.comp_apply (C := PointedHeapCat.{u}) f g x

@[simp, grind =] theorem PointedHeapCat.toPointedBrPHGCat_obj_carrier (X : PointedHeapCat.{u}) :
    (PointedHeapCat.toPointedBrPHGCat.{v, u}.obj X).carrier = X.carrier := rfl
@[simp, grind =] theorem PointedHeapCat.toPointedBrPHGCat_map_obj {X Y : PointedHeapCat.{u}}
    (f : X ⟶ Y) (x : X) : (PointedHeapCat.toPointedBrPHGCat.{v, u}.map f).toFunctor.obj x = f x :=
  rfl

private theorem pointedHeapCat_eqToHom_comp_eq {α β : Type u}
    {hα₁ hα₂ : PointedHeap α} {hβ₁ hβ₂ : PointedHeap β}
    (heqα : hα₁ = hα₂) (heqβ : hβ₁ = hβ₂)
    (f : @PointedHeapCat.mk α hα₂ ⟶ @PointedHeapCat.mk β hβ₂)
    (g : @PointedHeapCat.mk α hα₁ ⟶ @PointedHeapCat.mk β hβ₁) (hfun : ∀ x : α, g x = f x) :
    g = CategoryTheory.eqToHom (congrArg (fun h ↦ @PointedHeapCat.mk α h) heqα) ≫ f ≫
      CategoryTheory.eqToHom (congrArg (fun h ↦ @PointedHeapCat.mk β h) heqβ.symm) := by
  subst heqα; subst heqβ; ext x; simpa using hfun x

/-- Strict left-inverse identity `toPointedBrPHGCat ⋙ toPointedHeapCat = 𝟭 PointedHeapCat`. -/
theorem PointedHeapCat.toPointedBrPHGCat_comp_toPointedHeapCat :
    PointedHeapCat.toPointedBrPHGCat.{v, u} ⋙ PointedBrPHGCat.toPointedHeapCat.{v, u} =
      𝟭 PointedHeapCat.{u} := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨α, hα⟩
    exact congrArg (fun h ↦ @PointedHeapCat.mk α h) (PointedHeap.ext (fun _ _ _ ↦ rfl) rfl)
  · rintro ⟨α, hα⟩ ⟨β, hβ⟩ f
    exact pointedHeapCat_eqToHom_comp_eq
      (PointedHeap.ext (fun _ _ _ ↦ rfl) rfl)
      (PointedHeap.ext (fun _ _ _ ↦ rfl) rfl) f
      (PointedBrPHGCat.toPointedHeapCat.map (PointedHeapCat.toPointedBrPHGCat.map f))
      (fun _ ↦ rfl)

/-- Canonical natural isomorphism `toPointedHeapCat ⋙ toPointedBrPHGCat ≅ 𝟭 PointedBrPHGCat`. -/
noncomputable def PointedBrPHGCat.toPointedHeapCatCompToPointedBrPHGCatIso :
    PointedBrPHGCat.toPointedHeapCat.{v, u} ⋙ PointedHeapCat.toPointedBrPHGCat.{v, u} ≅
      𝟭 PointedBrPHGCat.{v, u} :=
  NatIso.ofComponents (fun X ↦
    { hom :=
        { toFunctor :=
            @CategoryTheory.Functor.mk X.carrier (pairGroupoid.{v} X.carrier).toCategory
              X.carrier X.str.toCategory id
              (fun {a b} _ ↦
                @Classical.choice _ (@IsCompleteOne.nonempty_hom X.carrier _ X.complete a b))
              (fun _ ↦ IsSchurian.hom_eq _ _) (fun _ _ ↦ IsSchurian.hom_eq _ _)
          intertwine := (@isWeakIntertwining_iff_map_ternary X.carrier X.carrier
            (pairGroupoid.{v} X.carrier).toQuiver X.str.toQuiver
            (isCompleteOne_pairGroupoid.{v} X.carrier) X.complete _ _ _).mpr (fun _ _ _ ↦ rfl)
          map_pt := rfl }
      inv :=
        { toFunctor := @CategoryTheory.Functor.mk X.carrier X.str.toCategory X.carrier
            (pairGroupoid.{v} X.carrier).toCategory id (fun _ ↦ PUnit.unit)
            (fun _ ↦ rfl) (fun _ _ ↦ rfl)
          intertwine := (@isWeakIntertwining_iff_map_ternary X.carrier X.carrier
            X.str.toQuiver (pairGroupoid.{v} X.carrier).toQuiver
            X.complete (isCompleteOne_pairGroupoid.{v} X.carrier) _ _ _).mpr (fun _ _ _ ↦ rfl)
          map_pt := rfl }
      hom_inv_id := PointedBrPHGCat.hom_ext fun _ ↦ rfl
      inv_hom_id := PointedBrPHGCat.hom_ext fun _ ↦ rfl })
    (fun _ ↦ PointedBrPHGCat.hom_ext fun _ ↦ rfl)

/-- Equivalence of categories `PointedHeapCat.{u} ≌ PointedBrPHGCat.{v, u}`. -/
noncomputable def PointedHeapCat.equivalencePointedBrPHGCat :
    PointedHeapCat.{u} ≌ PointedBrPHGCat.{v, u} where
  functor := PointedHeapCat.toPointedBrPHGCat.{v, u}
  inverse := PointedBrPHGCat.toPointedHeapCat.{v, u}
  unitIso := NatIso.ofComponents (fun _ ↦
    { hom := { hom' := {
        toTernarHom := { toFun := fun x ↦ x, map_br' := fun _ _ _ ↦ rfl }
        map_pt' := rfl } }
      inv := { hom' := {
        toTernarHom := { toFun := fun x ↦ x, map_br' := fun _ _ _ ↦ rfl }
        map_pt' := rfl } }
      hom_inv_id := by
        ext x; simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply]; rfl
      inv_hom_id := by
        ext x; simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply]; rfl })
    (fun _ ↦ by
      ext x
      simp only [ConcreteCategory.comp_apply, Functor.comp_map]
      rfl)
  counitIso := PointedBrPHGCat.toPointedHeapCatCompToPointedBrPHGCatIso.{v, u}
  functor_unitIso_comp _ := PointedBrPHGCat.hom_ext fun _ ↦ rfl

/-- Equivalence of categories `GrpCat.{u} ≌ PointedBrPHGCat.{v, u}` obtained by composing
`PointedHeapCat.equivalenceGrpCat.symm` with `PointedHeapCat.equivalencePointedBrPHGCat`. -/
noncomputable def GrpCat.equivalencePointedBrPHGCat : GrpCat.{u} ≌ PointedBrPHGCat.{v, u} :=
  Heap.PointedHeapCat.equivalenceGrpCat.{u}.symm.trans
    PointedHeapCat.equivalencePointedBrPHGCat.{v, u}

end CategoricalEquivalence

/-! ### 6. Nontrivial witnesses -/

section Witnesses

/-- Involutive non-degenerate braiding on `Codiscrete (ZMod 3)` via `(a, b, c) ↦ a - b + c`. -/
@[expose] def codiscreteZMod3Braiding : TensorEndo (Codiscrete (ZMod 3)) :=
  codiscreteFixedHomOfTernary (@Ternar.br (ZMod 3) (Heap.ofAddGroup (ZMod 3)).toTernar)

/-- Positive `[Nontrivial]` witness: `codiscreteZMod3Braiding` is an involutive, non-degenerate
Yang--Baxter braiding on `Codiscrete (ZMod 3)`. -/
theorem codiscreteZMod3Braiding_witness :
    IsBraiding codiscreteZMod3Braiding ∧ IsInvolutive codiscreteZMod3Braiding ∧
      IsYangBaxterMap codiscreteZMod3Braiding ∧ IsNondegenerate codiscreteZMod3Braiding := by
  have hpre : IsPreBraiding codiscreteZMod3Braiding :=
    (isPreBraiding_codiscreteFixedHomOfTernary_iff _).mpr
      (@Heap.isHeapOp (ZMod 3) (Heap.ofAddGroup (ZMod 3)))
  have hinv : IsInvolutive codiscreteZMod3Braiding :=
    (isInvolutive_codiscreteFixedHomOfTernary_iff _).mpr fun a b c ↦ by
      simp only [Heap.ofAddGroup_br]; abel
  exact ⟨hpre.isBraiding_of_isInvolutive hinv, hinv, hpre.isYangBaxterMap, hpre.isNondegenerate⟩

/-- Non-involutive non-degenerate braiding on `Codiscrete (Equiv.Perm (Fin 3))` via
`(a, b, c) ↦ a * b⁻¹ * c`. -/
@[expose] def codiscretePermFin3Braiding : TensorEndo (Codiscrete (Equiv.Perm (Fin 3))) :=
  codiscreteFixedHomOfTernary
    (@Ternar.br (Equiv.Perm (Fin 3)) (Heap.ofGroup (Equiv.Perm (Fin 3))).toTernar)

/-- Separating `[Nontrivial]` witness: `codiscretePermFin3Braiding` is a non-involutive,
non-degenerate Yang--Baxter braiding on `Codiscrete (Equiv.Perm (Fin 3))`. -/
theorem codiscretePermFin3Braiding_witness :
    IsBraiding codiscretePermFin3Braiding ∧ ¬ IsInvolutive codiscretePermFin3Braiding ∧
      IsYangBaxterMap codiscretePermFin3Braiding ∧ IsNondegenerate codiscretePermFin3Braiding := by
  have hpre : IsPreBraiding codiscretePermFin3Braiding :=
    (isPreBraiding_codiscreteFixedHomOfTernary_iff _).mpr
      (@Heap.isHeapOp (Equiv.Perm (Fin 3)) (Heap.ofGroup (Equiv.Perm (Fin 3))))
  have hni : ¬ IsInvolutive codiscretePermFin3Braiding := fun hinv ↦
    Heap.permFin3_not_isAbelianHeap
      ((@Heap.isAbelian_iff_involutive (Equiv.Perm (Fin 3))
          (Heap.ofGroup (Equiv.Perm (Fin 3)))).mpr
        ((isInvolutive_codiscreteFixedHomOfTernary_iff _).mp hinv))
  exact ⟨hpre.isBraiding_of_isCompleteOne, hni, hpre.isYangBaxterMap, hpre.isNondegenerate⟩

/-- Negative `[Nontrivial]` witness: the identity endomorphism on `Codiscrete Bool ⊗ Codiscrete
Bool` is not a pre-braiding. -/
theorem not_isPreBraiding_id_codiscreteBool :
    ¬ IsPreBraiding
      (FixedHom.id (tensor (inferInstance : Quiver (Codiscrete Bool)) inferInstance)) :=
  fun h ↦ not_isLeftNondegenerate_id_codiscreteBool h.isNondegenerate.1

end Witnesses

end Papers.arxiv_2503_10327
