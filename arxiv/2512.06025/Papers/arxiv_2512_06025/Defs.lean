module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, Jonas Hofer, Christian
   Sattler, "A Note About Models of Synthetic Algebraic Geometry", arXiv:2512.06025,
   https://arxiv.org/abs/2512.06025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.CubeCategory.Kan
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.FinitePresentation

import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.Finset.Card
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Core Definitions for Cubical Presheaves over Finitely Presented Algebras

This module defines the category of finitely presented `k`-algebras, its small presentation site,
cubical presheaves over the affine site, cubical ring objects and cubical presheaf rings, and the
term-nerve cubical presheaf ring used to exhibit the Section 1 obstructions of arXiv:2512.06025.

## Main declarations

* `FpCommAlgCat`, `FpCommAlgCat.of`, `FpCommAlgCat.ofHom`:
  full subcategory of finitely presented commutative `k`-algebras.
* `FpAlgSite`, `presentedAlg`, `fpAlgSiteFunctor`, `fpAlgSiteEquiv`:
  small category of finite presentations and its equivalence with `FpCommAlgCat k`.
* `CubicalPresheaf`, `constPresheaf`, `ptPresheaf`, `powerPresheaf`, `constCubeHom`,
  `ringPresheaf`:
  cubical presheaves on the affine site (covariant functors `FpCommAlgCat k ⥤ CubeSet`),
  constant presheaves, finite powers, and the affine line ring presheaf `R(L) = Δ(L)`.
* `CubicalRingObj`, `IsStrictCubicalRing`, `CubicalRingHom`, `CubicalPresheafRing`,
  `StrictCubicalPresheafRing`, `CubicalPresheafRingHom`:
  weak (up-to-path) and strict cubical ring structures and morphisms.
* `RingExpr`, `RingExpr.eval`, `RingExpr.maxXDeg`, `termSetoid`, `termNervePresheaf`,
  `termNervePresheafRing`, `ringToTermNerve`, `varXGlobal`:
  syntax of ring expressions over `L[X]`, polynomial evaluation, syntactic `X`-degree bound, and
  the Kan h-set term-nerve cubical presheaf ring.

## Source correspondence

* `note.tex`, Section 1 (arXiv:2512.06025).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2512_06025

open CategoryTheory Opposite

/-! ### 1. Finitely Presented `k`-Algebras and the Small Presentation Site -/

/-- The full subcategory of finitely presented commutative `k`-algebras. -/
abbrev FpCommAlgCat (k : Type u) [CommRing k] : Type (u + 1) :=
  ObjectProperty.FullSubcategory
    (fun L : CommAlgCat.{u} (CommRingCat.of k) ↦ Algebra.FinitePresentation k L)

/-- Construct an object of `FpCommAlgCat k` from a finitely presented `k`-algebra. -/
@[expose] def FpCommAlgCat.of (k : Type u) [CommRing k] (L : Type u) [CommRing L] [Algebra k L]
    [hL : Algebra.FinitePresentation k L] : FpCommAlgCat k :=
  ⟨CommAlgCat.of (CommRingCat.of k) L, hL⟩

lemma FpCommAlgCat.of_def (k : Type u) [CommRing k] (L : Type u) [CommRing L] [Algebra k L]
    [hL : Algebra.FinitePresentation k L] :
    FpCommAlgCat.of k L = ⟨CommAlgCat.of (CommRingCat.of k) L, hL⟩ := by rfl

@[simp]
lemma FpCommAlgCat.of_obj (k : Type u) [CommRing k] (L : Type u) [CommRing L] [Algebra k L]
    [Algebra.FinitePresentation k L] :
    (FpCommAlgCat.of k L).obj = CommAlgCat.of (CommRingCat.of k) L := by rfl

/-- Construct a morphism in `FpCommAlgCat k` from a `k`-algebra homomorphism. -/
@[expose] def FpCommAlgCat.ofHom {k : Type u} [CommRing k] {L M : FpCommAlgCat k}
    (f : L.obj →ₐ[k] M.obj) : L ⟶ M :=
  ObjectProperty.homMk (CommAlgCat.ofHom (R := CommRingCat.of k) f)

@[simp]
lemma FpCommAlgCat.ofHom_hom {k : Type u} [CommRing k] {L M : FpCommAlgCat k}
    (f : L.obj →ₐ[k] M.obj) : (FpCommAlgCat.ofHom f).hom.hom = f := by rfl

/-- A small site of finite presentations of commutative `k`-algebras, specified by a number of
generators `numVars`, a number of relations `numRels`, and a family of polynomial relations. -/
structure FpAlgSite (k : Type u) [CommRing k] : Type u where
  /-- Number of polynomial generators. -/
  numVars : ℕ
  /-- Number of defining polynomial relations. -/
  numRels : ℕ
  /-- The family of defining relations in `k[X_0, ..., X_{numVars - 1}]`. -/
  rels : Fin numRels → MvPolynomial (Fin numVars) k

/-- The commutative `k`-algebra presented by `ξ : FpAlgSite k`. -/
abbrev presentedAlg {k : Type u} [CommRing k] (ξ : FpAlgSite k) : Type u :=
  MvPolynomial (Fin ξ.numVars) k ⧸ Ideal.span (Set.range ξ.rels)

/-- Every algebra presented by a finite presentation in `FpAlgSite k` is finitely presented. -/
theorem presentedAlg_finitePresentation {k : Type u} [CommRing k] (ξ : FpAlgSite k) :
    Algebra.FinitePresentation k (presentedAlg ξ) := by
  classical
  have hfg : (Ideal.span (Set.range ξ.rels)).FG :=
    ⟨Finset.univ.image ξ.rels, by simp⟩
  exact Algebra.FinitePresentation.quotient hfg

/-- Small category structure on `FpAlgSite k` with `k`-algebra homomorphisms between presented
algebras as morphisms. -/
noncomputable instance instSmallCategoryFpAlgSite (k : Type u) [CommRing k] :
    SmallCategory (FpAlgSite k) where
  Hom ξ η := presentedAlg ξ →ₐ[k] presentedAlg η
  id ξ := AlgHom.id k (presentedAlg ξ)
  comp f g := g.comp f
  id_comp _ := AlgHom.comp_id _
  comp_id _ := AlgHom.id_comp _
  assoc _ _ _ := rfl

/-- The canonical comparison functor from the small presentation site `FpAlgSite k` to
`FpCommAlgCat k`. -/
@[expose] noncomputable def fpAlgSiteFunctor (k : Type u) [CommRing k] :
    FpAlgSite k ⥤ FpCommAlgCat k where
  obj ξ :=
    have : Algebra.FinitePresentation k (presentedAlg ξ) := presentedAlg_finitePresentation ξ
    FpCommAlgCat.of k (presentedAlg ξ)
  map f := FpCommAlgCat.ofHom f
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    rfl
  map_comp _ _ := by
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    rfl

@[simp]
lemma fpAlgSiteFunctor_obj (k : Type u) [CommRing k] (ξ : FpAlgSite k) :
    ((fpAlgSiteFunctor k).obj ξ).obj = CommAlgCat.of (CommRingCat.of k) (presentedAlg ξ) := by rfl

@[simp]
lemma fpAlgSiteFunctor_map (k : Type u) [CommRing k] {ξ η : FpAlgSite k} (f : ξ ⟶ η) :
    ((fpAlgSiteFunctor k).map f).hom.hom = f := by rfl

/-- `fpAlgSiteFunctor k` is full. -/
noncomputable instance instFullFpAlgSiteFunctor (k : Type u) [CommRing k] :
    (fpAlgSiteFunctor k).Full where
  map_surjective {ξ η} g := ⟨g.hom.hom, by
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    rfl⟩

/-- `fpAlgSiteFunctor k` is faithful. -/
instance instFaithfulFpAlgSiteFunctor (k : Type u) [CommRing k] :
    (fpAlgSiteFunctor k).Faithful where
  map_injective {ξ η} _ _ h :=
    congrArg (fun φ : (fpAlgSiteFunctor k).obj ξ ⟶ (fpAlgSiteFunctor k).obj η ↦ φ.hom.hom) h

/-- `fpAlgSiteFunctor k` is essentially surjective. -/
instance instEssSurjFpAlgSiteFunctor (k : Type u) [CommRing k] :
    (fpAlgSiteFunctor k).EssSurj where
  mem_essImage L := by
    have hfp : Algebra.FinitePresentation k L.obj := L.property
    obtain ⟨n, I, e, S, hS⟩ := Algebra.FinitePresentation.iff.mp hfp
    let rels : Fin S.card → MvPolynomial (Fin n) k := fun i ↦ (S.equivFin.symm i).1
    have hrange : Set.range rels = (S : Set (MvPolynomial (Fin n) k)) := by
      ext p
      constructor
      · rintro ⟨i, rfl⟩
        exact (S.equivFin.symm i).2
      · intro hp
        exact ⟨S.equivFin ⟨p, hp⟩, by simp [rels]⟩
    have hI : Ideal.span (Set.range rels) = I := by rw [hrange, hS]
    let ξ : FpAlgSite k := ⟨n, S.card, rels⟩
    have e' : presentedAlg ξ ≃ₐ[k] L.obj := (Ideal.quotientEquivAlgOfEq k hI).trans e
    refine ⟨ξ, ⟨{
      hom := FpCommAlgCat.ofHom e'.toAlgHom
      inv := FpCommAlgCat.ofHom e'.symm.toAlgHom
      hom_inv_id := by
        apply ObjectProperty.hom_ext; apply CommAlgCat.hom_ext
        ext x; exact e'.symm_apply_apply x
      inv_hom_id := by
        apply ObjectProperty.hom_ext; apply CommAlgCat.hom_ext
        ext x; exact e'.apply_symm_apply x }⟩⟩

/-- Category equivalence between the small presentation site `FpAlgSite k` and `FpCommAlgCat k`. -/
noncomputable def fpAlgSiteEquiv (k : Type u) [CommRing k] :
    FpAlgSite k ≌ FpCommAlgCat k := by
  have : (fpAlgSiteFunctor k).IsEquivalence := {}
  exact (fpAlgSiteFunctor k).asEquivalence

/-! ### 2. Cubical Presheaves, Constant Presheaves, and the Affine Line Ring -/

/-- Cubical presheaves on the affine site `(FpCommAlgCat k)ᵒᵖ`, presented equivalently as
covariant functors `FpCommAlgCat k ⥤ CubeSet.{u}`. -/
abbrev CubicalPresheaf (k : Type u) [CommRing k] : Type (u + 1) :=
  FpCommAlgCat k ⥤ CubeSet.{u}

/-- The constant cubical presheaf `Δ ∘ F` associated to a set-valued presheaf `F`. -/
@[expose] def constPresheaf {k : Type u} [CommRing k] (F : FpCommAlgCat k ⥤ Type u) :
    CubicalPresheaf k :=
  F ⋙ CubeSet.const

lemma constPresheaf_def {k : Type u} [CommRing k] (F : FpCommAlgCat k ⥤ Type u) :
    constPresheaf F = F ⋙ CubeSet.const := by rfl

@[simp]
lemma constPresheaf_obj {k : Type u} [CommRing k] (F : FpCommAlgCat k ⥤ Type u)
    (L : FpCommAlgCat k) :
    (constPresheaf F).obj L = CubeSet.const.obj (F.obj L) := by rfl

@[simp]
lemma constPresheaf_map {k : Type u} [CommRing k] (F : FpCommAlgCat k ⥤ Type u)
    {L M : FpCommAlgCat k} (f : L ⟶ M) :
    (constPresheaf F).map f = CubeSet.const.map (F.map f) := by rfl

/-- The terminal (point) cubical presheaf. -/
@[expose] def ptPresheaf (k : Type u) [CommRing k] : CubicalPresheaf k :=
  (Functor.const (FpCommAlgCat k)).obj CubeSet.pt

@[simp]
lemma ptPresheaf_obj (k : Type u) [CommRing k] (L : FpCommAlgCat k) :
    (ptPresheaf k).obj L = CubeSet.pt := by rfl

@[simp]
lemma ptPresheaf_map (k : Type u) [CommRing k] {L M : FpCommAlgCat k} (f : L ⟶ M) :
    (ptPresheaf k).map f = 𝟙 CubeSet.pt := by rfl

/-- Pair two `m`-cubes into an `m`-cube of the Cartesian square `X.power 2`. -/
@[expose] def pairCube {X : CubeSet.{u}} {m : Cubeᵒᵖ} (x y : X.obj m) : (X.power 2).obj m :=
  fun i ↦ if i.val = 0 then x else y

@[simp]
lemma pairCube_zero {X : CubeSet.{u}} {m : Cubeᵒᵖ} (x y : X.obj m) :
    pairCube x y 0 = x := by rfl

@[simp]
lemma pairCube_one {X : CubeSet.{u}} {m : Cubeᵒᵖ} (x y : X.obj m) :
    pairCube x y 1 = y := by rfl

/-- Functorial action of a cubical morphism `f : X ⟶ Y` on the `n`-th Cartesian power. -/
@[expose] def powerMap {X Y : CubeSet.{u}} (n : ℕ) (f : X ⟶ Y) : X.power n ⟶ Y.power n :=
  CubeSet.powerLift (fun i ↦ CubeSet.powerProj X n i ≫ f)

@[simp]
lemma powerMap_app {X Y : CubeSet.{u}} (n : ℕ) (f : X ⟶ Y) (m : Cubeᵒᵖ)
    (x : (X.power n).obj m) (i : Fin n) :
    (powerMap n f).app m x i = f.app m (x i) := by rfl

/-- Pointwise `n`-th Cartesian power of a cubical presheaf. -/
@[expose] def powerPresheaf {k : Type u} [CommRing k] (A : CubicalPresheaf k) (n : ℕ) :
    CubicalPresheaf k where
  obj L := (A.obj L).power n
  map f := powerMap n (A.map f)
  map_id L := by
    ext m x i
    change (A.map (𝟙 L)).app m (x i) = x i
    rw [A.map_id]; rfl
  map_comp f g := by
    ext m x i
    change (A.map (f ≫ g)).app m (x i) = (A.map g).app m ((A.map f).app m (x i))
    rw [A.map_comp]; rfl

@[simp]
lemma powerPresheaf_obj {k : Type u} [CommRing k] (A : CubicalPresheaf k) (n : ℕ)
    (L : FpCommAlgCat k) :
    (powerPresheaf A n).obj L = (A.obj L).power n := by rfl

@[simp]
lemma powerPresheaf_map {k : Type u} [CommRing k] (A : CubicalPresheaf k) (n : ℕ)
    {L M : FpCommAlgCat k} (f : L ⟶ M) :
    (powerPresheaf A n).map f = powerMap n (A.map f) := by rfl

/-- Canonical cubical morphism `CubeSet.const.obj E ⟶ X` extending a function on `0`-cubes via
degeneracies from `Cube.mk 0`. -/
def constCubeHom {E : Type u} {X : CubeSet.{u}} (f : E → X.obj (op (Cube.mk 0))) :
    CubeSet.const.obj E ⟶ X where
  app m := TypeCat.ofHom fun e ↦ X.map (op (Cube.proj m.unop.dim)) (f e)
  naturality m₁ m₂ φ := by
    ext e
    change X.map (op (Cube.proj m₂.unop.dim)) (f e) =
      X.map φ (X.map (op (Cube.proj m₁.unop.dim)) (f e))
    rw [← types_comp_apply (X.map (op (Cube.proj m₁.unop.dim))) (X.map φ), ← X.map_comp]
    have hproj : φ.unop ≫ Cube.proj m₁.unop.dim = Cube.proj m₂.unop.dim := Cube.eq_proj _
    have hop : op (Cube.proj m₁.unop.dim) ≫ φ = op (Cube.proj m₂.unop.dim) :=
      Quiver.Hom.unop_inj (by simpa using hproj)
    rw [hop]

lemma constCubeHom_app {E : Type u} {X : CubeSet.{u}} (f : E → X.obj (op (Cube.mk 0)))
    (m : Cubeᵒᵖ) (e : E) :
    (constCubeHom f).app m e = X.map (op (Cube.proj m.unop.dim)) (f e) := by rfl

lemma constCubeHom_app_zero {E : Type u} {X : CubeSet.{u}} (f : E → X.obj (op (Cube.mk 0)))
    (e : E) :
    (constCubeHom f).app (op (Cube.mk 0)) e = f e := by
  have h0 : Cube.proj 0 = 𝟙 (Cube.mk 0) := Cube.hom_ext (fun j ↦ Fin.elim0 j)
  change X.map (op (Cube.proj 0)) (f e) = f e
  rw [h0]
  exact congrArg (fun g ↦ g (f e)) (X.map_id (op (Cube.mk 0)))

/-- The affine line ring presheaf `R`, sending a finitely presented `k`-algebra `L` to the
constant cubical set `Δ(L)`. -/
@[expose] def ringPresheaf (k : Type u) [CommRing k] : CubicalPresheaf k :=
  constPresheaf
    { obj := fun L ↦ L.obj
      map := fun f ↦ TypeCat.ofHom f.hom.hom
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }

@[simp]
lemma ringPresheaf_obj (k : Type u) [CommRing k] (L : FpCommAlgCat k) :
    (ringPresheaf k).obj L = CubeSet.const.obj L.obj := by rfl

@[simp]
lemma ringPresheaf_map_app (k : Type u) [CommRing k] {L M : FpCommAlgCat k} (f : L ⟶ M)
    (m : Cubeᵒᵖ) (x : L.obj) :
    ((ringPresheaf k).map f).app m x = f.hom.hom x := by rfl

/-! ### 3. Cubical Ring Objects and Cubical Presheaf Rings -/

/-- A cubical set equipped with cubical commutative-ring operations whose axioms hold up to
cubical path equality on `0`-cubes. -/
structure CubicalRingObj (X : CubeSet.{u}) : Type u where
  /-- Zero constant `pt ⟶ X`. -/
  zero : CubeSet.pt ⟶ X
  /-- One constant `pt ⟶ X`. -/
  one : CubeSet.pt ⟶ X
  /-- Addition morphism `X² ⟶ X`. -/
  add : X.power 2 ⟶ X
  /-- Negation morphism `X ⟶ X`. -/
  neg : X ⟶ X
  /-- Multiplication morphism `X² ⟶ X`. -/
  mul : X.power 2 ⟶ X
  /-- Associativity of addition up to path. -/
  add_assoc : ∀ x y z : X.obj (op (Cube.mk 0)),
    Nonempty (CubeSet.Path X
      (add.app (op (Cube.mk 0)) (pairCube (add.app (op (Cube.mk 0)) (pairCube x y)) z))
      (add.app (op (Cube.mk 0)) (pairCube x (add.app (op (Cube.mk 0)) (pairCube y z)))))
  /-- Left additive identity up to path. -/
  zero_add : ∀ x : X.obj (op (Cube.mk 0)),
    Nonempty (CubeSet.Path X
      (add.app (op (Cube.mk 0)) (pairCube (zero.app (op (Cube.mk 0)) PUnit.unit) x)) x)
  /-- Commutativity of addition up to path. -/
  add_comm : ∀ x y : X.obj (op (Cube.mk 0)),
    Nonempty (CubeSet.Path X
      (add.app (op (Cube.mk 0)) (pairCube x y))
      (add.app (op (Cube.mk 0)) (pairCube y x)))
  /-- Left additive inverse up to path. -/
  neg_add_cancel : ∀ x : X.obj (op (Cube.mk 0)),
    Nonempty (CubeSet.Path X
      (add.app (op (Cube.mk 0)) (pairCube (neg.app (op (Cube.mk 0)) x) x))
      (zero.app (op (Cube.mk 0)) PUnit.unit))
  /-- Associativity of multiplication up to path. -/
  mul_assoc : ∀ x y z : X.obj (op (Cube.mk 0)),
    Nonempty (CubeSet.Path X
      (mul.app (op (Cube.mk 0)) (pairCube (mul.app (op (Cube.mk 0)) (pairCube x y)) z))
      (mul.app (op (Cube.mk 0)) (pairCube x (mul.app (op (Cube.mk 0)) (pairCube y z)))))
  /-- Left multiplicative identity up to path. -/
  one_mul : ∀ x : X.obj (op (Cube.mk 0)),
    Nonempty (CubeSet.Path X
      (mul.app (op (Cube.mk 0)) (pairCube (one.app (op (Cube.mk 0)) PUnit.unit) x)) x)
  /-- Commutativity of multiplication up to path. -/
  mul_comm : ∀ x y : X.obj (op (Cube.mk 0)),
    Nonempty (CubeSet.Path X
      (mul.app (op (Cube.mk 0)) (pairCube x y))
      (mul.app (op (Cube.mk 0)) (pairCube y x)))
  /-- Left distributivity up to path. -/
  left_distrib : ∀ x y z : X.obj (op (Cube.mk 0)),
    Nonempty (CubeSet.Path X
      (mul.app (op (Cube.mk 0)) (pairCube x (add.app (op (Cube.mk 0)) (pairCube y z))))
      (add.app (op (Cube.mk 0))
        (pairCube (mul.app (op (Cube.mk 0)) (pairCube x y))
          (mul.app (op (Cube.mk 0)) (pairCube x z)))))

namespace CubicalRingObj

/-- Zero `0`-cube of a cubical ring object. -/
@[expose] def zeroPt {X : CubeSet.{u}} (R : CubicalRingObj X) : X.obj (op (Cube.mk 0)) :=
  R.zero.app (op (Cube.mk 0)) PUnit.unit

/-- One `0`-cube of a cubical ring object. -/
@[expose] def onePt {X : CubeSet.{u}} (R : CubicalRingObj X) : X.obj (op (Cube.mk 0)) :=
  R.one.app (op (Cube.mk 0)) PUnit.unit

/-- Binary addition on `0`-cubes of a cubical ring object. -/
@[expose] def addPt {X : CubeSet.{u}} (R : CubicalRingObj X) (x y : X.obj (op (Cube.mk 0))) :
    X.obj (op (Cube.mk 0)) :=
  R.add.app (op (Cube.mk 0)) (pairCube x y)

/-- Negation on `0`-cubes of a cubical ring object. -/
@[expose] def negPt {X : CubeSet.{u}} (R : CubicalRingObj X) (x : X.obj (op (Cube.mk 0))) :
    X.obj (op (Cube.mk 0)) :=
  R.neg.app (op (Cube.mk 0)) x

/-- Binary multiplication on `0`-cubes of a cubical ring object. -/
@[expose] def mulPt {X : CubeSet.{u}} (R : CubicalRingObj X) (x y : X.obj (op (Cube.mk 0))) :
    X.obj (op (Cube.mk 0)) :=
  R.mul.app (op (Cube.mk 0)) (pairCube x y)

@[simp]
lemma zeroPt_eq {X : CubeSet.{u}} (R : CubicalRingObj X) :
    R.zeroPt = R.zero.app (op (Cube.mk 0)) PUnit.unit := by rfl

@[simp]
lemma onePt_eq {X : CubeSet.{u}} (R : CubicalRingObj X) :
    R.onePt = R.one.app (op (Cube.mk 0)) PUnit.unit := by rfl

@[simp]
lemma addPt_eq {X : CubeSet.{u}} (R : CubicalRingObj X) (x y : X.obj (op (Cube.mk 0))) :
    R.addPt x y = R.add.app (op (Cube.mk 0)) (pairCube x y) := by rfl

@[simp]
lemma negPt_eq {X : CubeSet.{u}} (R : CubicalRingObj X) (x : X.obj (op (Cube.mk 0))) :
    R.negPt x = R.neg.app (op (Cube.mk 0)) x := by rfl

@[simp]
lemma mulPt_eq {X : CubeSet.{u}} (R : CubicalRingObj X) (x y : X.obj (op (Cube.mk 0))) :
    R.mulPt x y = R.mul.app (op (Cube.mk 0)) (pairCube x y) := by rfl

end CubicalRingObj

/-- Pair two paths in `X` into a path in `X.power 2`. -/
def pairPath {X : CubeSet.{u}} {x₁ x₂ y₁ y₂ : X.obj (op (Cube.mk 0))}
    (p : CubeSet.Path X x₁ x₂) (q : CubeSet.Path X y₁ y₂) :
    CubeSet.Path (X.power 2) (pairCube x₁ y₁) (pairCube x₂ y₂) where
  val := pairCube p.val q.val
  src := by
    funext i
    fin_cases i
    · exact p.src
    · exact q.src
  tgt := by
    funext i
    fin_cases i
    · exact p.tgt
    · exact q.tgt

/-- Path-connectedness setoid on the `0`-cubes of a Kan cubical set. -/
@[expose] def pathSetoid (X : CubeSet.{u}) [CubeSet.IsKan X] :
    Setoid (X.obj (op (Cube.mk 0))) where
  r x y := Nonempty (CubeSet.Path X x y)
  iseqv :=
    { refl := fun x ↦ ⟨CubeSet.Path.refl X x⟩
      symm := fun ⟨p⟩ ↦ ⟨p.symm⟩
      trans := fun ⟨p⟩ ⟨q⟩ ↦ ⟨p.trans q⟩ }

@[simp]
lemma pathSetoid_r_iff (X : CubeSet.{u}) [CubeSet.IsKan X] (x y : X.obj (op (Cube.mk 0))) :
    (pathSetoid X).r x y ↔ Nonempty (CubeSet.Path X x y) := Iff.rfl

/-- Construct a `CommRing` instance from the eight equational ring laws. -/
@[expose, instance_reducible]
def mkCommRingOfLaws {α : Type u} (zero one : α) (add mul : α → α → α) (neg : α → α)
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hzero_add : ∀ a, add zero a = a)
    (hadd_comm : ∀ a b, add a b = add b a)
    (hneg_add : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hone_mul : ∀ a, mul one a = a)
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)) :
    CommRing α :=
  have hzero_mul : ∀ a, mul zero a = zero := fun a ↦ by
    have h1 : add (mul zero a) (mul zero a) = mul zero a := by
      have hld := hleft_distrib a zero zero
      rw [hzero_add, hmul_comm a zero] at hld
      exact hld.symm
    calc mul zero a
        = add zero (mul zero a) := (hzero_add _).symm
      _ = add (add (neg (mul zero a)) (mul zero a)) (mul zero a) := by rw [hneg_add]
      _ = add (neg (mul zero a)) (add (mul zero a) (mul zero a)) := hadd_assoc _ _ _
      _ = add (neg (mul zero a)) (mul zero a) := by rw [h1]
      _ = zero := hneg_add _
  let _ : Zero α := ⟨zero⟩
  let _ : One α := ⟨one⟩
  let _ : Add α := ⟨add⟩
  let _ : Neg α := ⟨neg⟩
  let _ : Mul α := ⟨mul⟩
  { add := add
    add_assoc := hadd_assoc
    zero := zero
    zero_add := hzero_add
    add_zero := fun a ↦ (hadd_comm a zero).trans (hzero_add a)
    nsmul := nsmulRec
    nsmul_zero := fun _ ↦ rfl
    nsmul_succ := fun _ _ ↦ rfl
    add_comm := hadd_comm
    neg := neg
    zsmul := zsmulRec
    zsmul_zero' := fun _ ↦ rfl
    zsmul_succ' := fun _ _ ↦ rfl
    zsmul_neg' := fun _ _ ↦ rfl
    neg_add_cancel := hneg_add
    mul := mul
    mul_assoc := hmul_assoc
    one := one
    one_mul := hone_mul
    mul_one := fun a ↦ (hmul_comm a one).trans (hone_mul a)
    mul_comm := hmul_comm
    left_distrib := hleft_distrib
    right_distrib := fun a b c ↦ by
      change mul (add a b) c = add (mul a c) (mul b c)
      rw [hmul_comm, hleft_distrib, hmul_comm c a, hmul_comm c b]
    zero_mul := hzero_mul
    mul_zero := fun a ↦ (hmul_comm a zero).trans (hzero_mul a) }

/-- Commutative ring structure on the path components `Quotient (pathSetoid X)` of a Kan cubical
ring object. -/
@[expose, instance_reducible]
def CubicalRingObj.pathQuotientCommRing {X : CubeSet.{u}} [CubeSet.IsKan X]
    (R : CubicalRingObj X) : CommRing (Quotient (pathSetoid X)) :=
  mkCommRingOfLaws
    (Quotient.mk (pathSetoid X) R.zeroPt)
    (Quotient.mk (pathSetoid X) R.onePt)
    (Quotient.lift₂ (fun x y ↦ Quotient.mk (pathSetoid X) (R.addPt x y)) fun _ _ _ _ ⟨p⟩ ⟨q⟩ ↦
      Quotient.sound ⟨CubeSet.Path.map R.add (pairPath p q)⟩)
    (Quotient.lift₂ (fun x y ↦ Quotient.mk (pathSetoid X) (R.mulPt x y)) fun _ _ _ _ ⟨p⟩ ⟨q⟩ ↦
      Quotient.sound ⟨CubeSet.Path.map R.mul (pairPath p q)⟩)
    (Quotient.lift (fun x ↦ Quotient.mk (pathSetoid X) (R.negPt x)) fun _ _ ⟨p⟩ ↦
      Quotient.sound ⟨CubeSet.Path.map R.neg p⟩)
    (fun a b c ↦ Quotient.inductionOn₃ a b c fun x y z ↦ Quotient.sound (R.add_assoc x y z))
    (fun a ↦ Quotient.inductionOn a fun x ↦ Quotient.sound (R.zero_add x))
    (fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound (R.add_comm x y))
    (fun a ↦ Quotient.inductionOn a fun x ↦ Quotient.sound (R.neg_add_cancel x))
    (fun a b c ↦ Quotient.inductionOn₃ a b c fun x y z ↦ Quotient.sound (R.mul_assoc x y z))
    (fun a ↦ Quotient.inductionOn a fun x ↦ Quotient.sound (R.one_mul x))
    (fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound (R.mul_comm x y))
    (fun a b c ↦ Quotient.inductionOn₃ a b c fun x y z ↦ Quotient.sound (R.left_distrib x y z))

/-- Predicate asserting that the commutative ring axioms of a `CubicalRingObj` hold strictly as
equalities on `0`-cubes. -/
structure IsStrictCubicalRing {X : CubeSet.{u}} (R : CubicalRingObj X) : Prop where
  /-- Strict associativity of addition. -/
  add_assoc : ∀ x y z, R.addPt (R.addPt x y) z = R.addPt x (R.addPt y z)
  /-- Strict left additive identity. -/
  zero_add : ∀ x, R.addPt R.zeroPt x = x
  /-- Strict commutativity of addition. -/
  add_comm : ∀ x y, R.addPt x y = R.addPt y x
  /-- Strict left additive inverse. -/
  neg_add_cancel : ∀ x, R.addPt (R.negPt x) x = R.zeroPt
  /-- Strict associativity of multiplication. -/
  mul_assoc : ∀ x y z, R.mulPt (R.mulPt x y) z = R.mulPt x (R.mulPt y z)
  /-- Strict left multiplicative identity. -/
  one_mul : ∀ x, R.mulPt R.onePt x = x
  /-- Strict commutativity of multiplication. -/
  mul_comm : ∀ x y, R.mulPt x y = R.mulPt y x
  /-- Strict left distributivity. -/
  left_distrib : ∀ x y z, R.mulPt x (R.addPt y z) = R.addPt (R.mulPt x y) (R.mulPt x z)

/-- Commutative ring structure on the `0`-cubes of a strict cubical ring object. -/
@[expose, instance_reducible]
def IsStrictCubicalRing.toCommRing {X : CubeSet.{u}} {R : CubicalRingObj X}
    (hR : IsStrictCubicalRing R) : CommRing (X.obj (op (Cube.mk 0))) :=
  mkCommRingOfLaws R.zeroPt R.onePt R.addPt R.mulPt R.negPt
    hR.add_assoc hR.zero_add hR.add_comm hR.neg_add_cancel
    hR.mul_assoc hR.one_mul hR.mul_comm hR.left_distrib

/-- A morphism of cubical ring objects preserving `0, 1, +, -, *` up to cubical path equality on
`0`-cubes. -/
structure CubicalRingHom {X Y : CubeSet.{u}}
    (RX : CubicalRingObj X) (RY : CubicalRingObj Y) : Type u where
  /-- Underlying cubical set morphism. -/
  toHom : X ⟶ Y
  /-- Preservation of zero up to path. -/
  map_zero : Nonempty (CubeSet.Path Y (toHom.app (op (Cube.mk 0)) RX.zeroPt) RY.zeroPt)
  /-- Preservation of one up to path. -/
  map_one : Nonempty (CubeSet.Path Y (toHom.app (op (Cube.mk 0)) RX.onePt) RY.onePt)
  /-- Preservation of addition up to path. -/
  map_add : ∀ x y : X.obj (op (Cube.mk 0)),
    Nonempty (CubeSet.Path Y
      (toHom.app (op (Cube.mk 0)) (RX.addPt x y))
      (RY.addPt (toHom.app (op (Cube.mk 0)) x) (toHom.app (op (Cube.mk 0)) y)))
  /-- Preservation of negation up to path. -/
  map_neg : ∀ x : X.obj (op (Cube.mk 0)),
    Nonempty (CubeSet.Path Y
      (toHom.app (op (Cube.mk 0)) (RX.negPt x))
      (RY.negPt (toHom.app (op (Cube.mk 0)) x)))
  /-- Preservation of multiplication up to path. -/
  map_mul : ∀ x y : X.obj (op (Cube.mk 0)),
    Nonempty (CubeSet.Path Y
      (toHom.app (op (Cube.mk 0)) (RX.mulPt x y))
      (RY.mulPt (toHom.app (op (Cube.mk 0)) x) (toHom.app (op (Cube.mk 0)) y)))

/-- A cubical presheaf ring: a levelwise `CubicalRingObj` structure whose cubical operations
commute strictly with restriction maps. -/
structure CubicalPresheafRing {k : Type u} [CommRing k] (A : CubicalPresheaf k) : Type (u + 1) where
  /-- Levelwise cubical ring structure at each finitely presented `k`-algebra `L`. -/
  level : ∀ L : FpCommAlgCat k, CubicalRingObj (A.obj L)
  /-- Strict naturality of zero. -/
  zero_nat : ∀ {L M : FpCommAlgCat k} (f : L ⟶ M), (level L).zero ≫ A.map f = (level M).zero
  /-- Strict naturality of one. -/
  one_nat : ∀ {L M : FpCommAlgCat k} (f : L ⟶ M), (level L).one ≫ A.map f = (level M).one
  /-- Strict naturality of addition. -/
  add_nat : ∀ {L M : FpCommAlgCat k} (f : L ⟶ M),
    powerMap 2 (A.map f) ≫ (level M).add = (level L).add ≫ A.map f
  /-- Strict naturality of negation. -/
  neg_nat : ∀ {L M : FpCommAlgCat k} (f : L ⟶ M),
    A.map f ≫ (level M).neg = (level L).neg ≫ A.map f
  /-- Strict naturality of multiplication. -/
  mul_nat : ∀ {L M : FpCommAlgCat k} (f : L ⟶ M),
    powerMap 2 (A.map f) ≫ (level M).mul = (level L).mul ≫ A.map f

namespace CubicalPresheafRing

/-- Natural zero morphism `ptPresheaf k ⟶ A`. -/
@[expose] def zero {k : Type u} [CommRing k] {A : CubicalPresheaf k}
    (RA : CubicalPresheafRing A) : ptPresheaf k ⟶ A where
  app L := (RA.level L).zero
  naturality L M f := by
    change 𝟙 CubeSet.pt ≫ (RA.level M).zero = (RA.level L).zero ≫ A.map f
    rw [Category.id_comp]
    exact (RA.zero_nat f).symm

/-- Natural one morphism `ptPresheaf k ⟶ A`. -/
@[expose] def one {k : Type u} [CommRing k] {A : CubicalPresheaf k}
    (RA : CubicalPresheafRing A) : ptPresheaf k ⟶ A where
  app L := (RA.level L).one
  naturality L M f := by
    change 𝟙 CubeSet.pt ≫ (RA.level M).one = (RA.level L).one ≫ A.map f
    rw [Category.id_comp]
    exact (RA.one_nat f).symm

/-- Natural addition morphism `powerPresheaf A 2 ⟶ A`. -/
@[expose] def add {k : Type u} [CommRing k] {A : CubicalPresheaf k}
    (RA : CubicalPresheafRing A) : powerPresheaf A 2 ⟶ A where
  app L := (RA.level L).add
  naturality _ _ f := RA.add_nat f

/-- Natural negation morphism `A ⟶ A`. -/
@[expose] def neg {k : Type u} [CommRing k] {A : CubicalPresheaf k}
    (RA : CubicalPresheafRing A) : A ⟶ A where
  app L := (RA.level L).neg
  naturality _ _ f := RA.neg_nat f

/-- Natural multiplication morphism `powerPresheaf A 2 ⟶ A`. -/
@[expose] def mul {k : Type u} [CommRing k] {A : CubicalPresheaf k}
    (RA : CubicalPresheafRing A) : powerPresheaf A 2 ⟶ A where
  app L := (RA.level L).mul
  naturality _ _ f := RA.mul_nat f

end CubicalPresheafRing

/-- A cubical presheaf ring whose commutative ring laws hold strictly on `0`-cubes at every
level. -/
structure StrictCubicalPresheafRing {k : Type u} [CommRing k] (A : CubicalPresheaf k) :
    Type (u + 1) where
  /-- Underlying cubical presheaf ring. -/
  toCubicalPresheafRing : CubicalPresheafRing A
  /-- Levelwise strictness of the commutative ring axioms. -/
  levelStrict : ∀ L : FpCommAlgCat k, IsStrictCubicalRing (toCubicalPresheafRing.level L)

/-- Path in a constant cubical set induced by a propositional equality. -/
@[expose] def constPathOfEq {E : Type u} {x y : E} (h : x = y) :
    CubeSet.Path (CubeSet.const.obj E) x y :=
  h ▸ CubeSet.Path.refl (CubeSet.const.obj E) x

/-- Construct a `StrictCubicalPresheafRing` on a constant presheaf of commutative rings. -/
@[expose] def strictConstPresheafRing {k : Type u} [CommRing k]
    (F : FpCommAlgCat k ⥤ Type u)
    (ringInst : ∀ L, CommRing (F.obj L))
    (map_zero : ∀ {L M} (f : L ⟶ M), F.map f (ringInst L).zero = (ringInst M).zero)
    (map_one : ∀ {L M} (f : L ⟶ M), F.map f (ringInst L).one = (ringInst M).one)
    (map_add : ∀ {L M} (f : L ⟶ M) (x y : F.obj L),
      F.map f ((ringInst L).add x y) = (ringInst M).add (F.map f x) (F.map f y))
    (map_neg : ∀ {L M} (f : L ⟶ M) (x : F.obj L),
      F.map f ((ringInst L).neg x) = (ringInst M).neg (F.map f x))
    (map_mul : ∀ {L M} (f : L ⟶ M) (x y : F.obj L),
      F.map f ((ringInst L).mul x y) = (ringInst M).mul (F.map f x) (F.map f y)) :
    StrictCubicalPresheafRing (constPresheaf F) where
  toCubicalPresheafRing :=
    { level := fun L ↦
        { zero := { app := fun _ ↦ TypeCat.ofHom fun _ ↦ (ringInst L).zero }
          one := { app := fun _ ↦ TypeCat.ofHom fun _ ↦ (ringInst L).one }
          add := { app := fun _ ↦ TypeCat.ofHom fun p ↦ (ringInst L).add (p 0) (p 1) }
          neg := { app := fun _ ↦ TypeCat.ofHom fun x ↦ (ringInst L).neg x }
          mul := { app := fun _ ↦ TypeCat.ofHom fun p ↦ (ringInst L).mul (p 0) (p 1) }
          add_assoc := fun x y z ↦ ⟨constPathOfEq ((ringInst L).add_assoc x y z)⟩
          zero_add := fun x ↦ ⟨constPathOfEq ((ringInst L).zero_add x)⟩
          add_comm := fun x y ↦ ⟨constPathOfEq ((ringInst L).add_comm x y)⟩
          neg_add_cancel := fun x ↦ ⟨constPathOfEq ((ringInst L).neg_add_cancel x)⟩
          mul_assoc := fun x y z ↦ ⟨constPathOfEq ((ringInst L).mul_assoc x y z)⟩
          one_mul := fun x ↦ ⟨constPathOfEq ((ringInst L).one_mul x)⟩
          mul_comm := fun x y ↦ ⟨constPathOfEq ((ringInst L).mul_comm x y)⟩
          left_distrib := fun x y z ↦ ⟨constPathOfEq ((ringInst L).left_distrib x y z)⟩ }
      zero_nat := fun f ↦ by ext _ _; exact map_zero f
      one_nat := fun f ↦ by ext _ _; exact map_one f
      add_nat := fun f ↦ by ext _ p; exact (map_add f (p 0) (p 1)).symm
      neg_nat := fun f ↦ by ext _ x; exact (map_neg f x).symm
      mul_nat := fun f ↦ by ext _ p; exact (map_mul f (p 0) (p 1)).symm }
  levelStrict L :=
    { add_assoc := fun x y z ↦ (ringInst L).add_assoc x y z
      zero_add := fun x ↦ (ringInst L).zero_add x
      add_comm := fun x y ↦ (ringInst L).add_comm x y
      neg_add_cancel := fun x ↦ (ringInst L).neg_add_cancel x
      mul_assoc := fun x y z ↦ (ringInst L).mul_assoc x y z
      one_mul := fun x ↦ (ringInst L).one_mul x
      mul_comm := fun x y ↦ (ringInst L).mul_comm x y
      left_distrib := fun x y z ↦ (ringInst L).left_distrib x y z }

/-- A morphism of cubical presheaf rings: a strictly natural transformation of cubical presheaves
preserving `0, 1, +, -, *` up to cubical path equality on `0`-cubes at every level. -/
structure CubicalPresheafRingHom {k : Type u} [CommRing k] {A B : CubicalPresheaf k}
    (RA : CubicalPresheafRing A) (RB : CubicalPresheafRing B) : Type (u + 1) where
  /-- Underlying strictly natural transformation of cubical presheaves. -/
  toNatTrans : A ⟶ B
  /-- Levelwise preservation of zero up to path. -/
  map_zero : ∀ L, Nonempty (CubeSet.Path (B.obj L)
    ((toNatTrans.app L).app (op (Cube.mk 0)) (RA.level L).zeroPt) (RB.level L).zeroPt)
  /-- Levelwise preservation of one up to path. -/
  map_one : ∀ L, Nonempty (CubeSet.Path (B.obj L)
    ((toNatTrans.app L).app (op (Cube.mk 0)) (RA.level L).onePt) (RB.level L).onePt)
  /-- Levelwise preservation of addition up to path. -/
  map_add : ∀ L (x y : (A.obj L).obj (op (Cube.mk 0))),
    Nonempty (CubeSet.Path (B.obj L)
      ((toNatTrans.app L).app (op (Cube.mk 0)) ((RA.level L).addPt x y))
      ((RB.level L).addPt ((toNatTrans.app L).app (op (Cube.mk 0)) x)
        ((toNatTrans.app L).app (op (Cube.mk 0)) y)))
  /-- Levelwise preservation of negation up to path. -/
  map_neg : ∀ L (x : (A.obj L).obj (op (Cube.mk 0))),
    Nonempty (CubeSet.Path (B.obj L)
      ((toNatTrans.app L).app (op (Cube.mk 0)) ((RA.level L).negPt x))
      ((RB.level L).negPt ((toNatTrans.app L).app (op (Cube.mk 0)) x)))
  /-- Levelwise preservation of multiplication up to path. -/
  map_mul : ∀ L (x y : (A.obj L).obj (op (Cube.mk 0))),
    Nonempty (CubeSet.Path (B.obj L)
      ((toNatTrans.app L).app (op (Cube.mk 0)) ((RA.level L).mulPt x y))
      ((RB.level L).mulPt ((toNatTrans.app L).app (op (Cube.mk 0)) x)
        ((toNatTrans.app L).app (op (Cube.mk 0)) y)))

/-- The level-`L` cubical ring homomorphism induced by a morphism of cubical presheaf rings. -/
@[expose] def CubicalPresheafRingHom.level {k : Type u} [CommRing k] {A B : CubicalPresheaf k}
    {RA : CubicalPresheafRing A} {RB : CubicalPresheafRing B}
    (φ : CubicalPresheafRingHom RA RB) (L : FpCommAlgCat k) :
    CubicalRingHom (RA.level L) (RB.level L) where
  toHom := φ.toNatTrans.app L
  map_zero := φ.map_zero L
  map_one := φ.map_one L
  map_add := φ.map_add L
  map_neg := φ.map_neg L
  map_mul := φ.map_mul L

/-- Strict cubical presheaf ring structure on the affine line `ringPresheaf k`. -/
@[expose] noncomputable def ringPresheafStrictRing (k : Type u) [CommRing k] :
    StrictCubicalPresheafRing (ringPresheaf k) :=
  strictConstPresheafRing _
    (fun L ↦ inferInstanceAs (CommRing L.obj))
    (fun f ↦ map_zero f.hom.hom)
    (fun f ↦ map_one f.hom.hom)
    (fun f x y ↦ map_add f.hom.hom x y)
    (fun f x ↦ map_neg f.hom.hom x)
    (fun f x y ↦ map_mul f.hom.hom x y)

/-- Cubical presheaf ring structure on `ringPresheaf k`. -/
@[expose] noncomputable def ringPresheafRing (k : Type u) [CommRing k] :
    CubicalPresheafRing (ringPresheaf k) :=
  (ringPresheafStrictRing k).toCubicalPresheafRing

lemma ringPresheafRing_zeroPt (k : Type u) [CommRing k] (L : FpCommAlgCat k) :
    ((ringPresheafRing k).level L).zeroPt = (0 : L.obj) := by rfl

lemma ringPresheafRing_onePt (k : Type u) [CommRing k] (L : FpCommAlgCat k) :
    ((ringPresheafRing k).level L).onePt = (1 : L.obj) := by rfl

@[simp]
lemma ringPresheafRing_addPt (k : Type u) [CommRing k] (L : FpCommAlgCat k) (x y : L.obj) :
    ((ringPresheafRing k).level L).addPt x y = x + y := by rfl

@[simp]
lemma ringPresheafRing_negPt (k : Type u) [CommRing k] (L : FpCommAlgCat k) (x : L.obj) :
    ((ringPresheafRing k).level L).negPt x = -x := by rfl

@[simp]
lemma ringPresheafRing_mulPt (k : Type u) [CommRing k] (L : FpCommAlgCat k) (x y : L.obj) :
    ((ringPresheafRing k).level L).mulPt x y = x * y := by rfl

/-! ### 4. Ring Expressions, Term Setoid, and the Term-Nerve Cubical Presheaf -/

/-- Free ring expression syntax over a set of constants `L` and one indeterminate `X`. -/
inductive RingExpr (L : Type u) : Type u where
  /-- Constant from the base ring `L`. -/
  | const : L → RingExpr L
  /-- The indeterminate `X`. -/
  | varX : RingExpr L
  /-- Additive identity symbol `0`. -/
  | zero : RingExpr L
  /-- Multiplicative identity symbol `1`. -/
  | one : RingExpr L
  /-- Addition expression `t₁ + t₂`. -/
  | add : RingExpr L → RingExpr L → RingExpr L
  /-- Negation expression `-t`. -/
  | neg : RingExpr L → RingExpr L
  /-- Multiplication expression `t₁ * t₂`. -/
  | mul : RingExpr L → RingExpr L → RingExpr L

namespace RingExpr

/-- Functorial action on ring expressions induced by a map `f : L → M` on constants. -/
@[expose] def map {L M : Type u} (f : L → M) : RingExpr L → RingExpr M
  | const l => const (f l)
  | varX => varX
  | zero => zero
  | one => one
  | add t₁ t₂ => add (map f t₁) (map f t₂)
  | neg t => neg (map f t)
  | mul t₁ t₂ => mul (map f t₁) (map f t₂)

@[simp] lemma map_const {L M : Type u} (f : L → M) (l : L) :
    (const l).map f = const (f l) := by rfl
@[simp] lemma map_varX {L M : Type u} (f : L → M) : (varX : RingExpr L).map f = varX := by rfl
@[simp] lemma map_zero {L M : Type u} (f : L → M) : (zero : RingExpr L).map f = zero := by rfl
@[simp] lemma map_one {L M : Type u} (f : L → M) : (one : RingExpr L).map f = one := by rfl
@[simp] lemma map_add {L M : Type u} (f : L → M) (t₁ t₂ : RingExpr L) :
    (add t₁ t₂).map f = add (t₁.map f) (t₂.map f) := by rfl
@[simp] lemma map_neg {L M : Type u} (f : L → M) (t : RingExpr L) :
    (neg t).map f = neg (t.map f) := by rfl
@[simp] lemma map_mul {L M : Type u} (f : L → M) (t₁ t₂ : RingExpr L) :
    (mul t₁ t₂).map f = mul (t₁.map f) (t₂.map f) := by rfl

lemma map_id {L : Type u} (t : RingExpr L) : t.map id = t := by
  induction t with
  | const _ | varX | zero | one => rfl
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

lemma map_comp {L M N : Type u} (g : M → N) (f : L → M) (t : RingExpr L) :
    t.map (g ∘ f) = (t.map f).map g := by
  induction t with
  | const _ | varX | zero | one => rfl
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Evaluation of a ring expression over a commutative ring `L` in `Polynomial L`. -/
@[expose] noncomputable def eval {L : Type u} [CommRing L] : RingExpr L → Polynomial L
  | const l => Polynomial.C l
  | varX => Polynomial.X
  | zero => 0
  | one => 1
  | add t₁ t₂ => eval t₁ + eval t₂
  | neg t => -eval t
  | mul t₁ t₂ => eval t₁ * eval t₂

@[simp] lemma eval_const {L : Type u} [CommRing L] (l : L) :
    (const l).eval = Polynomial.C l := by rfl
@[simp] lemma eval_varX {L : Type u} [CommRing L] :
    (varX : RingExpr L).eval = Polynomial.X := by rfl
@[simp] lemma eval_zero {L : Type u} [CommRing L] : (zero : RingExpr L).eval = 0 := by rfl
@[simp] lemma eval_one {L : Type u} [CommRing L] : (one : RingExpr L).eval = 1 := by rfl
@[simp] lemma eval_add {L : Type u} [CommRing L] (t₁ t₂ : RingExpr L) :
    (add t₁ t₂).eval = t₁.eval + t₂.eval := by rfl
@[simp] lemma eval_neg {L : Type u} [CommRing L] (t : RingExpr L) :
    (neg t).eval = -t.eval := by rfl
@[simp] lemma eval_mul {L : Type u} [CommRing L] (t₁ t₂ : RingExpr L) :
    (mul t₁ t₂).eval = t₁.eval * t₂.eval := by rfl

lemma eval_map {L M : Type u} [CommRing L] [CommRing M] (f : L →+* M) (t : RingExpr L) :
    (t.map f).eval = Polynomial.map f t.eval := by
  induction t with
  | const l => simp
  | varX => simp
  | zero => simp
  | one => simp
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Syntactic upper bound on the `X`-degree of a ring expression, invariant under renaming
constants. -/
def maxXDeg {L : Type u} : RingExpr L → ℕ
  | const _ => 0
  | varX => 1
  | zero => 0
  | one => 0
  | add t₁ t₂ => max (maxXDeg t₁) (maxXDeg t₂)
  | neg t => maxXDeg t
  | mul t₁ t₂ => maxXDeg t₁ + maxXDeg t₂

@[simp] lemma maxXDeg_const {L : Type u} (l : L) : (const l).maxXDeg = 0 := by rfl
@[simp] lemma maxXDeg_varX {L : Type u} : (varX : RingExpr L).maxXDeg = 1 := by rfl
@[simp] lemma maxXDeg_zero {L : Type u} : (zero : RingExpr L).maxXDeg = 0 := by rfl
@[simp] lemma maxXDeg_one {L : Type u} : (one : RingExpr L).maxXDeg = 0 := by rfl
@[simp] lemma maxXDeg_add {L : Type u} (t₁ t₂ : RingExpr L) :
    (add t₁ t₂).maxXDeg = max t₁.maxXDeg t₂.maxXDeg := by rfl
@[simp] lemma maxXDeg_neg {L : Type u} (t : RingExpr L) : (neg t).maxXDeg = t.maxXDeg := by rfl
@[simp] lemma maxXDeg_mul {L : Type u} (t₁ t₂ : RingExpr L) :
    (mul t₁ t₂).maxXDeg = t₁.maxXDeg + t₂.maxXDeg := by rfl

@[simp]
lemma maxXDeg_map {L M : Type u} (f : L → M) (t : RingExpr L) :
    (t.map f).maxXDeg = t.maxXDeg := by
  induction t with
  | const _ | varX | zero | one => rfl
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- The polynomial degree of `t.eval` is bounded above by the syntactic degree `t.maxXDeg`. -/
theorem natDegree_eval_le_maxXDeg {L : Type u} [CommRing L] (t : RingExpr L) :
    t.eval.natDegree ≤ t.maxXDeg := by
  induction t with
  | const l => simp
  | varX => exact Polynomial.natDegree_X_le
  | zero => simp
  | one => simp
  | add t₁ t₂ ih₁ ih₂ =>
    exact (Polynomial.natDegree_add_le _ _).trans (max_le_max ih₁ ih₂)
  | neg t ih =>
    simpa [Polynomial.natDegree_neg] using ih
  | mul t₁ t₂ ih₁ ih₂ =>
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ih₁ ih₂)

end RingExpr

/-- Ring-equivalence setoid on `RingExpr L`, equating terms with the same polynomial evaluation. -/
@[expose] def termSetoid (L : Type u) [CommRing L] : Setoid (RingExpr L) where
  r t₁ t₂ := t₁.eval = t₂.eval
  iseqv :=
    { refl := fun _ ↦ rfl
      symm := Eq.symm
      trans := Eq.trans }

@[simp]
lemma termSetoid_r_iff {L : Type u} [CommRing L] (t₁ t₂ : RingExpr L) :
    (termSetoid L).r t₁ t₂ ↔ t₁.eval = t₂.eval := Iff.rfl

/-- Constant `n`-cube of `setoidNerve (termSetoid L)` with every vertex equal to `t`. -/
@[expose] def termConstCell {L : Type u} [CommRing L] (n : ℕ) (t : RingExpr L) :
    CubeSet.SetoidCell (termSetoid L) n :=
  ⟨fun _ ↦ t, fun _ _ ↦ rfl⟩

@[simp]
lemma termConstCell_toFun {L : Type u} [CommRing L] (n : ℕ) (t : RingExpr L) (u : Fin n → Bool) :
    (termConstCell n t).toFun u = t := by rfl

/-- The term-nerve cubical presheaf sending `L` to the Kan h-set `setoidNerve (termSetoid L)`. -/
@[expose] def termNervePresheaf (k : Type u) [CommRing k] : CubicalPresheaf k where
  obj L := CubeSet.setoidNerve (termSetoid L.obj)
  map {L M} f :=
    { app := fun _ ↦ TypeCat.ofHom fun c ↦
        ⟨fun u ↦ (c.toFun u).map f.hom.hom, fun u v ↦ by
          change ((c.toFun u).map f.hom.hom.toRingHom).eval =
            ((c.toFun v).map f.hom.hom.toRingHom).eval
          rw [RingExpr.eval_map f.hom.hom.toRingHom, RingExpr.eval_map f.hom.hom.toRingHom]
          exact congrArg (Polynomial.map f.hom.hom.toRingHom) (c.clique u v)⟩
      naturality := fun _ _ _ ↦ rfl }
  map_id L := by
    ext m c
    apply CubeSet.SetoidCell.ext
    funext u
    exact (c.toFun u).map_id
  map_comp f g := by
    ext m c
    apply CubeSet.SetoidCell.ext
    funext u
    exact (c.toFun u).map_comp g.hom.hom f.hom.hom

@[simp]
lemma termNervePresheaf_obj (k : Type u) [CommRing k] (L : FpCommAlgCat k) :
    (termNervePresheaf k).obj L = CubeSet.setoidNerve (termSetoid L.obj) := by rfl

@[simp]
lemma termNervePresheaf_map_app_toFun (k : Type u) [CommRing k] {L M : FpCommAlgCat k}
    (f : L ⟶ M) (m : Cubeᵒᵖ) (c : CubeSet.SetoidCell (termSetoid L.obj) m.unop.dim)
    (u : Fin m.unop.dim → Bool) :
    (((termNervePresheaf k).map f).app m c).toFun u = (c.toFun u).map f.hom.hom := by rfl

/-- Every level of `termNervePresheaf k` is a Kan cubical set. -/
instance instIsKanTermNervePresheaf (k : Type u) [CommRing k] (L : FpCommAlgCat k) :
    CubeSet.IsKan ((termNervePresheaf k).obj L) :=
  CubeSet.instIsKanSetoidNerve (termSetoid L.obj)

/-- Every level of `termNervePresheaf k` is a Kan homotopy set (`0`-type). -/
instance instIsHSetTermNervePresheaf (k : Type u) [CommRing k] (L : FpCommAlgCat k) :
    CubeSet.IsHSet ((termNervePresheaf k).obj L) :=
  CubeSet.instIsHSetSetoidNerve (termSetoid L.obj)

/-- Cubical presheaf ring structure on `termNervePresheaf k`, whose operations are syntactic and
satisfy commutative ring laws up to path equality. -/
@[expose] def termNervePresheafRing (k : Type u) [CommRing k] :
    CubicalPresheafRing (termNervePresheaf k) where
  level L :=
    { zero :=
        { app := fun m ↦ TypeCat.ofHom fun _ ↦ termConstCell m.unop.dim RingExpr.zero
          naturality := fun _ _ _ ↦ rfl }
      one :=
        { app := fun m ↦ TypeCat.ofHom fun _ ↦ termConstCell m.unop.dim RingExpr.one
          naturality := fun _ _ _ ↦ rfl }
      add :=
        { app := fun _ ↦ TypeCat.ofHom fun p ↦
            ⟨fun u ↦ RingExpr.add ((p 0).toFun u) ((p 1).toFun u), fun u v ↦ by
              change ((p 0).toFun u).eval + ((p 1).toFun u).eval =
                ((p 0).toFun v).eval + ((p 1).toFun v).eval
              rw [(p 0).clique u v, (p 1).clique u v]⟩
          naturality := fun _ _ _ ↦ rfl }
      neg :=
        { app := fun _ ↦ TypeCat.ofHom fun c ↦
            ⟨fun u ↦ RingExpr.neg (c.toFun u), fun u v ↦ by
              change -(c.toFun u).eval = -(c.toFun v).eval
              rw [c.clique u v]⟩
          naturality := fun _ _ _ ↦ rfl }
      mul :=
        { app := fun _ ↦ TypeCat.ofHom fun p ↦
            ⟨fun u ↦ RingExpr.mul ((p 0).toFun u) ((p 1).toFun u), fun u v ↦ by
              change ((p 0).toFun u).eval * ((p 1).toFun u).eval =
                ((p 0).toFun v).eval * ((p 1).toFun v).eval
              rw [(p 0).clique u v, (p 1).clique u v]⟩
          naturality := fun _ _ _ ↦ rfl }
      add_assoc := fun x y z ↦
        (CubeSet.setoidNerve_path_iff (termSetoid L.obj) _ _).mpr
          (add_assoc (x.toFun Fin.elim0).eval (y.toFun Fin.elim0).eval (z.toFun Fin.elim0).eval)
      zero_add := fun x ↦
        (CubeSet.setoidNerve_path_iff (termSetoid L.obj) _ _).mpr
          (zero_add (x.toFun Fin.elim0).eval)
      add_comm := fun x y ↦
        (CubeSet.setoidNerve_path_iff (termSetoid L.obj) _ _).mpr
          (add_comm (x.toFun Fin.elim0).eval (y.toFun Fin.elim0).eval)
      neg_add_cancel := fun x ↦
        (CubeSet.setoidNerve_path_iff (termSetoid L.obj) _ _).mpr
          (neg_add_cancel (x.toFun Fin.elim0).eval)
      mul_assoc := fun x y z ↦
        (CubeSet.setoidNerve_path_iff (termSetoid L.obj) _ _).mpr
          (mul_assoc (x.toFun Fin.elim0).eval (y.toFun Fin.elim0).eval (z.toFun Fin.elim0).eval)
      one_mul := fun x ↦
        (CubeSet.setoidNerve_path_iff (termSetoid L.obj) _ _).mpr
          (one_mul (x.toFun Fin.elim0).eval)
      mul_comm := fun x y ↦
        (CubeSet.setoidNerve_path_iff (termSetoid L.obj) _ _).mpr
          (mul_comm (x.toFun Fin.elim0).eval (y.toFun Fin.elim0).eval)
      left_distrib := fun x y z ↦
        (CubeSet.setoidNerve_path_iff (termSetoid L.obj) _ _).mpr
          (left_distrib (x.toFun Fin.elim0).eval (y.toFun Fin.elim0).eval
            (z.toFun Fin.elim0).eval) }
  zero_nat _ := rfl
  one_nat _ := rfl
  add_nat _ := rfl
  neg_nat _ := rfl
  mul_nat _ := rfl

lemma termNervePresheafRing_zeroPt_toFun (k : Type u) [CommRing k] (L : FpCommAlgCat k)
    (u : Fin 0 → Bool) :
    ((termNervePresheafRing k).level L).zeroPt.toFun u = RingExpr.zero := by rfl

lemma termNervePresheafRing_onePt_toFun (k : Type u) [CommRing k] (L : FpCommAlgCat k)
    (u : Fin 0 → Bool) :
    ((termNervePresheafRing k).level L).onePt.toFun u = RingExpr.one := by rfl

lemma termNervePresheafRing_addPt_toFun (k : Type u) [CommRing k] (L : FpCommAlgCat k)
    (x y : ((termNervePresheaf k).obj L).obj (op (Cube.mk 0))) (u : Fin 0 → Bool) :
    (((termNervePresheafRing k).level L).addPt x y).toFun u =
      RingExpr.add (x.toFun u) (y.toFun u) := by rfl

lemma termNervePresheafRing_negPt_toFun (k : Type u) [CommRing k] (L : FpCommAlgCat k)
    (x : ((termNervePresheaf k).obj L).obj (op (Cube.mk 0))) (u : Fin 0 → Bool) :
    (((termNervePresheafRing k).level L).negPt x).toFun u = RingExpr.neg (x.toFun u) := by rfl

lemma termNervePresheafRing_mulPt_toFun (k : Type u) [CommRing k] (L : FpCommAlgCat k)
    (x y : ((termNervePresheaf k).obj L).obj (op (Cube.mk 0))) (u : Fin 0 → Bool) :
    (((termNervePresheafRing k).level L).mulPt x y).toFun u =
      RingExpr.mul (x.toFun u) (y.toFun u) := by rfl

/-- Canonical morphism of cubical presheaf rings `R ⟶ termNervePresheaf k` sending a constant
`l : L` to the constant cell `RingExpr.const l`. -/
@[expose] noncomputable def ringToTermNerve (k : Type u) [CommRing k] :
    CubicalPresheafRingHom (ringPresheafRing k) (termNervePresheafRing k) where
  toNatTrans :=
    { app := fun _ ↦
        { app := fun m ↦ TypeCat.ofHom fun l ↦ termConstCell m.unop.dim (RingExpr.const l)
          naturality := fun _ _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ rfl }
  map_zero L :=
    (CubeSet.setoidNerve_path_iff (termSetoid L.obj) _ _).mpr (map_zero Polynomial.C)
  map_one L :=
    (CubeSet.setoidNerve_path_iff (termSetoid L.obj) _ _).mpr (map_one Polynomial.C)
  map_add L (x y : L.obj) :=
    (CubeSet.setoidNerve_path_iff (termSetoid L.obj) _ _).mpr (map_add Polynomial.C x y)
  map_neg L (x : L.obj) :=
    (CubeSet.setoidNerve_path_iff (termSetoid L.obj) _ _).mpr (map_neg Polynomial.C x)
  map_mul L (x y : L.obj) :=
    (CubeSet.setoidNerve_path_iff (termSetoid L.obj) _ _).mpr (map_mul Polynomial.C x y)

@[simp]
lemma ringToTermNerve_app_toFun (k : Type u) [CommRing k] (L : FpCommAlgCat k) (m : Cubeᵒᵖ)
    (l : L.obj) (u : Fin m.unop.dim → Bool) :
    (((ringToTermNerve k).toNatTrans.app L).app m l).toFun u = RingExpr.const l := by rfl

/-- The distinguished global element `X : ptPresheaf k ⟶ termNervePresheaf k`. -/
@[expose] def varXGlobal (k : Type u) [CommRing k] : ptPresheaf k ⟶ termNervePresheaf k where
  app _ :=
    { app := fun m ↦ TypeCat.ofHom fun _ ↦ termConstCell m.unop.dim RingExpr.varX
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

@[simp]
lemma varXGlobal_app_toFun (k : Type u) [CommRing k] (L : FpCommAlgCat k) (m : Cubeᵒᵖ)
    (p : PUnit) (u : Fin m.unop.dim → Bool) :
    (((varXGlobal k).app L).app m p).toFun u = RingExpr.varX := by rfl

end Papers.arxiv_2512_06025
