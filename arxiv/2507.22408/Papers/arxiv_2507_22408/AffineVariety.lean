/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Chernov, "On the generators of
   coordinate algebras of affine ind-varieties", arXiv:2507.22408 (v3),
   https://arxiv.org/abs/2507.22408. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.AlgebraicGeometry.AffineScheme

/-!
# Affine Algebraic Varieties and Closed-Point Evaluation

This file provides the affine-variety foundation for `arXiv:2507.22408v3` under standard Lean
axioms:

- `AffineVariety K`: an affine, reduced scheme locally of finite type over `Spec ↧K`, with
  coordinate ring $\mathcal{O}(V) = \Gamma(V, \top)$, which is a reduced, finitely generated,
  Noetherian, and Jacobson `K`-algebra.
- `AffineVarietyHom`: morphisms of affine varieties over `Spec ↧K`, together with contravariant
  pullback `pullbackAlgHom`, equivalence with `K`-algebra homomorphisms via `ofAlgHom`, and
  closed-immersion criteria.
- `affineSpaceVar` and `affineSpaceCoordinateEquiv`: affine `n`-space $\mathbb{A}^n_{\mathbb{K}}$
  and its coordinate-ring isomorphism with $\mathbb{K}[x_1, \dots, x_n]$.
- Closed points and evaluation over an algebraically closed field `K`: `evalClosedPoint`,
  `maxIdealOfClosedPoint`, `mapClosedPoint`, `mkClosedPoint`, existence of a closed point outside
  a proper closed subvariety (`exists_closedPoint_notMem_range_of_not_isIso`), and morphism
  extensionality (`AffineVarietyHom.ext_of_pullbackAlgHom`, `AffineVarietyHom.ext_of_apply_eq`).

## Main declarations

- `Papers.arxiv_2507_22408.AffineVariety`: affine algebraic variety over `K`.
- `Papers.arxiv_2507_22408.AffineVarietyHom`: morphism of affine varieties over `K`.
- `Papers.arxiv_2507_22408.affineSpaceVar`: affine `n`-space $\mathbb{A}^n_{\mathbb{K}}$.
- `Papers.arxiv_2507_22408.affineSpaceCoordinateEquiv`: canonical `K`-algebra equivalence
  $\mathcal{O}(\mathbb{A}^n_{\mathbb{K}}) \simeqₐ[K] \mathbb{K}[x_1, \dots, x_n]$.
- `Papers.arxiv_2507_22408.evalClosedPoint`: evaluation $\mathrm{ev}_p : \mathcal{O}(V)
  \toₐ[K] K$ at a closed point.
- `Papers.arxiv_2507_22408.maxIdealOfClosedPoint`: maximal ideal $\mathfrak{m}_p =
  \ker(\mathrm{ev}_p)$.
- `Papers.arxiv_2507_22408.mapClosedPoint`: pushforward of closed points along a morphism.
- `Papers.arxiv_2507_22408.mkClosedPoint`: closed point corresponding to a `K`-algebra
  character $\mathcal{O}(V) \toₐ[K] K$.
- `Papers.arxiv_2507_22408.exists_closedPoint_notMem_range_of_not_isIso`: existence of a
  closed point outside a proper closed subvariety.
- `Papers.arxiv_2507_22408.AffineVarietyHom.ext_of_pullbackAlgHom`: extensionality of
  morphisms from their pullbacks on coordinate rings.
- `Papers.arxiv_2507_22408.AffineVarietyHom.ext_of_apply_eq`: extensionality of morphisms
  from pointwise agreement over an algebraically closed field.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_22408

open scoped Papers.arxiv_2507_22408

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

/-! ### Affine Algebraic Varieties over `K` -/

/-- An affine algebraic variety over a field `K`: an affine, reduced scheme locally of finite
type over `Spec ↧K`. -/
structure AffineVariety (K : Type u) [Field K] where
  /-- The underlying scheme. -/
  carrier : Scheme.{u}
  /-- The structure morphism to `Spec ↧K`. -/
  struct : carrier ⟶ Spec ↧K
  /-- The underlying scheme is affine. -/
  [isAffine : IsAffine carrier]
  /-- The underlying scheme is reduced. -/
  [isReduced : IsReduced carrier]
  /-- The structure morphism is locally of finite type. -/
  [locallyOfFiniteType : LocallyOfFiniteType struct]

attribute [scoped instance] AffineVariety.isAffine AffineVariety.isReduced
  AffineVariety.locallyOfFiniteType

/-- The coordinate ring $\mathcal{O}(V) = \Gamma(V, \top)$ of an affine variety `V`. -/
abbrev AffineVariety.coordinateRing {K : Type u} [Field K] (V : AffineVariety K) : Type u :=
  Γ(V.carrier, ⊤)

/-- Canonical `K`-algebra structure on the coordinate ring $\mathcal{O}(V)$ induced by
`V.struct : V.carrier ⟶ Spec ↧K`. -/
@[instance_reducible]
noncomputable def AffineVariety.instAlgebraCoordinateRing {K : Type u} [Field K]
    (V : AffineVariety K) : Algebra K V.coordinateRing :=
  RingHom.toAlgebra (V.struct.appTop.hom.comp (Scheme.ΓSpecIso ↧K).inv.hom)

attribute [scoped instance] AffineVariety.instAlgebraCoordinateRing

namespace AffineVariety

variable {K : Type u} [Field K]

lemma algebraMap_coordinateRing_apply (V : AffineVariety K) (c : K) :
    algebraMap K V.coordinateRing c = V.struct.appTop ((Scheme.ΓSpecIso ↧K).inv c) := rfl

/-- The coordinate ring of an affine variety over `K` is a finitely generated `K`-algebra. -/
theorem finiteType_coordinateRing (V : AffineVariety K) :
    Algebra.FiniteType K V.coordinateRing := by
  have hft : (V.struct.appLE ⊤ ⊤ (by simp)).hom.FiniteType :=
    V.locallyOfFiniteType.finiteType_appLE (isAffineOpen_top _) (isAffineOpen_top _) (by simp)
  have heq : V.struct.appTop = V.struct.appLE ⊤ ⊤ (by simp) := by
    dsimp [Scheme.Hom.appTop, Scheme.Hom.appLE]
    exact (Category.comp_id _).symm.trans
      (congrArg (Scheme.Hom.app V.struct ⊤ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm)
  rw [← heq] at hft
  rw [← RingHom.finiteType_algebraMap]
  exact RingHom.FiniteType.comp hft
    (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso ↧K).commRingCatIsoToRingEquiv.symm.surjective)

/-- The coordinate ring of an affine variety over `K` is a Noetherian ring. -/
theorem isNoetherianRing_coordinateRing (V : AffineVariety K) :
    IsNoetherianRing V.coordinateRing :=
  have _ := finiteType_coordinateRing V
  Algebra.FiniteType.isNoetherianRing K V.coordinateRing

/-- The coordinate ring of an affine variety over `K` is reduced. -/
theorem isReduced_coordinateRing (V : AffineVariety K) :
    IsReduced V.coordinateRing :=
  inferInstance

/-- The coordinate ring of an affine variety over `K` is a Jacobson ring. -/
theorem isJacobsonRing_coordinateRing (V : AffineVariety K) :
    IsJacobsonRing V.coordinateRing := by
  have _ := finiteType_coordinateRing V
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := V.coordinateRing)
  let φ : MvPolynomial s K →ₐ[K] V.coordinateRing :=
    MvPolynomial.aeval (fun x : s ↦ (x : V.coordinateRing))
  have hsurj : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hs]
    refine Algebra.adjoin_le fun x hx ↦ ⟨MvPolynomial.X ⟨x, hx⟩, by simp [φ]⟩
  exact isJacobsonRing_of_surjective (R := MvPolynomial s K) (S := V.coordinateRing)
    ⟨φ.toRingHom, hsurj⟩

lemma isoSpec_inv_comp_struct (U : AffineVariety K) :
    U.carrier.isoSpec.inv ≫ U.struct =
      Spec.map (CommRingCat.ofHom (algebraMap K U.coordinateRing)) := by
  apply (ΓSpec.adjunction.homEquiv (Spec ↧U.coordinateRing) (Opposite.op ↧K)).symm.injective
  apply Quiver.Hom.unop_inj
  rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply]
  ext c
  change ((Scheme.ΓSpecIso ↧K).inv ≫
      (U.carrier.isoSpec.inv ≫ U.struct).appTop) c =
    ((Scheme.ΓSpecIso ↧K).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap K U.coordinateRing))).appTop) c
  rw [Scheme.Hom.comp_appTop, Scheme.isoSpec_inv_appTop, ← Category.assoc,
    CommRingCat.comp_apply, CommRingCat.comp_apply]
  apply (Scheme.ΓSpecIso Γ(U.carrier, ⊤)).commRingCatIsoToRingEquiv.injective
  change ((Scheme.ΓSpecIso ↧K).inv ≫
      U.struct.appTop ≫ (Scheme.ΓSpecIso Γ(U.carrier, ⊤)).inv ≫
      (Scheme.ΓSpecIso Γ(U.carrier, ⊤)).hom) c =
    ((Scheme.ΓSpecIso ↧K).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap K U.coordinateRing))).appTop ≫
      (Scheme.ΓSpecIso Γ(U.carrier, ⊤)).hom) c
  rw [Iso.inv_hom_id, Category.comp_id, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rfl

end AffineVariety

/-- A morphism of affine varieties over `K`. -/
@[ext]
structure AffineVarietyHom {K : Type u} [Field K] (V W : AffineVariety K) where
  /-- The underlying scheme morphism. -/
  toHom : V.carrier ⟶ W.carrier
  /-- Compatibility with the structure morphisms over `Spec ↧K`. -/
  over_struct : toHom ≫ W.struct = V.struct

namespace AffineVarietyHom

variable {K : Type u} [Field K]

/-- Identity morphism on an affine variety. -/
def id (V : AffineVariety K) : AffineVarietyHom V V where
  toHom := 𝟙 V.carrier
  over_struct := Category.id_comp V.struct

/-- Composition of morphisms of affine varieties. -/
def comp {U V W : AffineVariety K} (f : AffineVarietyHom U V) (g : AffineVarietyHom V W) :
    AffineVarietyHom U W where
  toHom := f.toHom ≫ g.toHom
  over_struct := by rw [Category.assoc, g.over_struct, f.over_struct]

lemma id_def (V : AffineVariety K) :
    id V = ⟨𝟙 V.carrier, Category.id_comp V.struct⟩ := rfl

lemma comp_def {U V W : AffineVariety K}
    (f : AffineVarietyHom U V) (g : AffineVarietyHom V W) :
    comp f g = ⟨f.toHom ≫ g.toHom, by rw [Category.assoc, g.over_struct, f.over_struct]⟩ := rfl

@[simp]
lemma id_toHom (V : AffineVariety K) : (id V).toHom = 𝟙 V.carrier := rfl

@[simp]
lemma comp_toHom {U V W : AffineVariety K}
    (f : AffineVarietyHom U V) (g : AffineVarietyHom V W) :
    (comp f g).toHom = f.toHom ≫ g.toHom := rfl

@[simp]
lemma comp_id {V W : AffineVariety K} (f : AffineVarietyHom V W) :
    comp f (id W) = f := by
  ext1
  simp

@[simp]
lemma id_comp {V W : AffineVariety K} (f : AffineVarietyHom V W) :
    comp (id V) f = f := by
  ext1
  simp

lemma comp_assoc {U V W Z : AffineVariety K}
    (f : AffineVarietyHom U V) (g : AffineVarietyHom V W) (h : AffineVarietyHom W Z) :
    comp (comp f g) h = comp f (comp g h) := by
  ext1
  simp [comp, Category.assoc]

/-- Pullback `K`-algebra homomorphism $\varphi^* : \mathcal{O}(W) \toₐ[K] \mathcal{O}(V)$
induced by a morphism $\varphi : V \to W$ of affine varieties. -/
noncomputable def pullbackAlgHom {V W : AffineVariety K} (f : AffineVarietyHom V W) :
    W.coordinateRing →ₐ[K] V.coordinateRing where
  toRingHom := f.toHom.appTop.hom
  commutes' c := by
    simp only [AffineVariety.algebraMap_coordinateRing_apply, RingHom.toMonoidHom_eq_coe,
      OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_ofClass]
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, f.over_struct]

@[simp]
lemma pullbackAlgHom_apply {V W : AffineVariety K} (f : AffineVarietyHom V W)
    (g : W.coordinateRing) :
    f.pullbackAlgHom g = f.toHom.appTop g := rfl

@[simp]
lemma pullbackAlgHom_id (V : AffineVariety K) :
    (id V).pullbackAlgHom = AlgHom.id K V.coordinateRing := by
  ext g
  simp [id]

lemma pullbackAlgHom_comp {U V W : AffineVariety K}
    (f : AffineVarietyHom U V) (g : AffineVarietyHom V W) :
    (comp f g).pullbackAlgHom = f.pullbackAlgHom.comp g.pullbackAlgHom := by
  ext x
  simp only [pullbackAlgHom_apply, comp, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    AlgHom.coe_comp, Function.comp_apply]

lemma isoSpec_hom_appTop_inv (X : Scheme.{u}) [IsAffine X] (y : Γ(X, ⊤)) :
    X.isoSpec.hom.appTop ((Scheme.ΓSpecIso Γ(X, ⊤)).inv y) = y := by
  have h : Scheme.Hom.appTop (X.isoSpec.hom ≫ X.isoSpec.inv) = Scheme.Hom.appTop (𝟙 X) :=
    congrArg Scheme.Hom.appTop X.isoSpec.hom_inv_id
  rw [Scheme.Hom.comp_appTop, Scheme.isoSpec_inv_appTop, Scheme.Hom.id_appTop] at h
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) y

/-- Construct a morphism of affine varieties `V ⟶ W` from a `K`-algebra homomorphism
$\mathcal{O}(W) \toₐ[K] \mathcal{O}(V)$ via `V ≅ Spec Γ(V, ⊤)` and `W ≅ Spec Γ(W, ⊤)`. -/
noncomputable def ofAlgHom {V W : AffineVariety K}
    (φ : W.coordinateRing →ₐ[K] V.coordinateRing) : AffineVarietyHom V W where
  toHom := V.carrier.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ W.carrier.isoSpec.inv
  over_struct := by
    rw [← cancel_epi V.carrier.isoSpec.inv, ← Category.assoc, Iso.inv_hom_id_assoc,
      Category.assoc, W.isoSpec_inv_comp_struct, V.isoSpec_inv_comp_struct,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext c
    exact φ.commutes c

@[simp]
lemma pullbackAlgHom_ofAlgHom {V W : AffineVariety K}
    (φ : W.coordinateRing →ₐ[K] V.coordinateRing) :
    (ofAlgHom φ).pullbackAlgHom = φ := by
  ext x
  rw [pullbackAlgHom_apply]
  dsimp [ofAlgHom]
  change V.carrier.isoSpec.hom.appTop
    ((W.carrier.isoSpec.inv.appTop ≫
      (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop) x) = φ x
  rw [Scheme.isoSpec_inv_appTop]
  have hnat : (Scheme.ΓSpecIso Γ(W.carrier, ⊤)).inv ≫
      (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop =
      CommRingCat.ofHom φ.toRingHom ≫ (Scheme.ΓSpecIso Γ(V.carrier, ⊤)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← Scheme.ΓSpecIso_naturality, Category.assoc]
    change _ = _ ≫ (Scheme.ΓSpecIso Γ(V.carrier, ⊤)).hom ≫ (Scheme.ΓSpecIso Γ(V.carrier, ⊤)).inv
    rw [Iso.hom_inv_id, Category.comp_id]
  rw [hnat, CommRingCat.comp_apply]
  exact isoSpec_hom_appTop_inv V.carrier (φ x)

lemma isClosedImmersion_ofAlgHom {V W : AffineVariety K}
    (φ : W.coordinateRing →ₐ[K] V.coordinateRing) (hsurj : Function.Surjective φ) :
    IsClosedImmersion (ofAlgHom φ).toHom := by
  refine IsClosedImmersion.of_surjective_of_isAffine _ ?_
  change Function.Surjective (ofAlgHom φ).pullbackAlgHom
  rw [pullbackAlgHom_ofAlgHom]
  exact hsurj

lemma surjective_pullbackAlgHom_of_isClosedImmersion {V W : AffineVariety K}
    (f : AffineVarietyHom V W) [IsClosedImmersion f.toHom] :
    Function.Surjective f.pullbackAlgHom :=
  (IsClosedImmersion.isAffine_surjective_of_isAffine f.toHom).2

end AffineVarietyHom

/-! ### Affine Space $\mathbb{A}^n_{\mathbb{K}}$ -/

/-- Affine `n`-space $\mathbb{A}^n_{\mathbb{K}} = \mathrm{Spec}\,\mathbb{K}[x_1, \dots, x_n]$
as an `AffineVariety K`. -/
noncomputable def affineSpaceVar (K : Type u) [Field K] (n : ℕ) : AffineVariety K where
  carrier := Spec (CommRingCat.of.{u} (MvPolynomial (Fin n) K))
  struct := Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K)))
  isAffine := inferInstance
  isReduced := inferInstance
  locallyOfFiniteType := by
    have hft : RingHom.FiniteType (algebraMap K (MvPolynomial (Fin n) K)) := by
      rw [RingHom.finiteType_algebraMap]
      infer_instance
    exact HasRingHomProperty.Spec_iff.mpr hft

/-- Canonical `K`-algebra isomorphism $\mathcal{O}(\mathbb{A}^n_{\mathbb{K}}) \simeqₐ[K]
\mathbb{K}[x_1, \dots, x_n]$. -/
noncomputable def affineSpaceCoordinateEquiv (K : Type u) [Field K] (n : ℕ) :
    (affineSpaceVar K n).coordinateRing ≃ₐ[K] MvPolynomial (Fin n) K :=
  AlgEquiv.ofRingEquiv
    (f := (Scheme.ΓSpecIso (CommRingCat.of.{u} (MvPolynomial (Fin n) K))).commRingCatIsoToRingEquiv)
    (fun c ↦ by
      dsimp [affineSpaceVar]
      change ((Scheme.ΓSpecIso ↧K).inv ≫
          (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K)))).appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of.{u} (MvPolynomial (Fin n) K))).hom) c =
        algebraMap K (MvPolynomial (Fin n) K) c
      rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
      rfl)

/-! ### Closed Points and Evaluation on Affine Varieties over Algebraically Closed Fields -/

section ClosedPoints

variable {K : Type u} [Field K]

/-- Every closed point in `closedPoints X` has a closed singleton. -/
lemma closedPoint_isClosed {X : Type*} [TopologicalSpace X] (p : closedPoints X) :
    IsClosed ({p.1} : Set X) := p.2

/-- Evaluation $\mathrm{ev}_p : \mathcal{O}(V) \to_K K$ at a closed point $p \in V$ over an
algebraically closed field $K$. -/
noncomputable def evalClosedPoint [IsAlgClosed K] (V : AffineVariety K)
    (p : closedPoints V.carrier) : V.coordinateRing →ₐ[K] K where
  toRingHom :=
    ((pointOfClosedPoint V.struct p.1 (closedPoint_isClosed p)).appTop ≫
      (Scheme.ΓSpecIso ↧K).hom).hom
  commutes' c := by
    have hcomp :=
      pointOfClosedPoint_comp V.struct p.1 (closedPoint_isClosed p)
    have h1 : Scheme.Hom.appTop (pointOfClosedPoint V.struct p.1 (closedPoint_isClosed p) ≫
        V.struct) = Scheme.Hom.appTop (𝟙 (Spec ↧K)) :=
      congrArg Scheme.Hom.appTop hcomp
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h1
    change ((Scheme.ΓSpecIso ↧K).inv ≫
        (V.struct.appTop ≫ (pointOfClosedPoint V.struct p.1 (closedPoint_isClosed p)).appTop) ≫
        (Scheme.ΓSpecIso ↧K).hom) c = c
    rw [h1, Category.id_comp, Iso.inv_hom_id, CommRingCat.id_apply]

/-- The maximal ideal $\mathfrak{m}_p = \ker(\mathrm{ev}_p) \subset \mathcal{O}(V)$
corresponding to a closed point $p \in \mathrm{closedPoints}(V)$. -/
noncomputable def maxIdealOfClosedPoint [IsAlgClosed K] (V : AffineVariety K)
    (p : closedPoints V.carrier) : Ideal V.coordinateRing :=
  RingHom.ker (evalClosedPoint V p).toRingHom

@[simp]
lemma mem_maxIdealOfClosedPoint_iff [IsAlgClosed K] (V : AffineVariety K)
    (p : closedPoints V.carrier) (f : V.coordinateRing) :
    f ∈ maxIdealOfClosedPoint V p ↔ evalClosedPoint V p f = 0 :=
  Iff.rfl

instance maxIdealOfClosedPoint_isMaximal [IsAlgClosed K] (V : AffineVariety K)
    (p : closedPoints V.carrier) : (maxIdealOfClosedPoint V p).IsMaximal := by
  have hsurj : Function.Surjective (evalClosedPoint V p) := fun c ↦
    ⟨algebraMap K V.coordinateRing c, (evalClosedPoint V p).commutes c⟩
  exact RingHom.ker_isMaximal_of_surjective _ hsurj

/-- Pushforward of a closed point along a morphism of affine varieties over an algebraically
closed field. -/
noncomputable def mapClosedPoint [IsAlgClosed K] {V W : AffineVariety K}
    (f : AffineVarietyHom V W) (p : closedPoints V.carrier) : closedPoints W.carrier :=
  pointEquivClosedPoint W.struct
    ⟨pointOfClosedPoint V.struct p.1 (closedPoint_isClosed p) ≫ f.toHom,
      by rw [Category.assoc, f.over_struct, pointOfClosedPoint_comp]⟩

lemma mapClosedPoint_val [IsAlgClosed K] {V W : AffineVariety K}
    (f : AffineVarietyHom V W) (p : closedPoints V.carrier) :
    (mapClosedPoint f p).1 = f.toHom p.1 := by
  change f.toHom (pointOfClosedPoint V.struct p.1 (closedPoint_isClosed p)
    (IsLocalRing.closedPoint K)) = f.toHom p.1
  exact congrArg f.toHom (pointOfClosedPoint_apply V.struct p.1 (closedPoint_isClosed p) _)

lemma evalClosedPoint_mapClosedPoint [IsAlgClosed K] {V W : AffineVariety K}
    (f : AffineVarietyHom V W) (p : closedPoints V.carrier) (g : W.coordinateRing) :
    evalClosedPoint W (mapClosedPoint f p) g = evalClosedPoint V p (f.pullbackAlgHom g) := by
  have hpt : pointOfClosedPoint W.struct (mapClosedPoint f p).1
      (closedPoint_isClosed (mapClosedPoint f p)) =
      pointOfClosedPoint V.struct p.1 (closedPoint_isClosed p) ≫ f.toHom := by
    have h := (pointEquivClosedPoint W.struct).symm_apply_apply
      ⟨pointOfClosedPoint V.struct p.1 (closedPoint_isClosed p) ≫ f.toHom,
        by rw [Category.assoc, f.over_struct, pointOfClosedPoint_comp]⟩
    exact congrArg Subtype.val h
  have happ : (pointOfClosedPoint W.struct (mapClosedPoint f p).1
      (closedPoint_isClosed (mapClosedPoint f p))).appTop =
      f.toHom.appTop ≫ (pointOfClosedPoint V.struct p.1 (closedPoint_isClosed p)).appTop := by
    rw [← Scheme.Hom.comp_appTop]
    exact congrArg Scheme.Hom.appTop hpt
  dsimp [evalClosedPoint]
  rw [happ, CommRingCat.comp_apply]

lemma mapClosedPoint_injective_of_isClosedImmersion [IsAlgClosed K] {V W : AffineVariety K}
    (f : AffineVarietyHom V W) [IsClosedImmersion f.toHom] :
    Function.Injective (mapClosedPoint f) := by
  intro p q hpq
  apply Subtype.ext
  apply f.toHom.isClosedEmbedding.injective
  rw [← mapClosedPoint_val, ← mapClosedPoint_val, hpq]

/-- Construct a closed point of an affine variety `V` over an algebraically closed field `K`
from a `K`-algebra evaluation homomorphism `ev : V.coordinateRing →ₐ[K] K`. -/
noncomputable def mkClosedPoint [IsAlgClosed K] (V : AffineVariety K)
    (ev : V.coordinateRing →ₐ[K] K) : closedPoints V.carrier :=
  let pt : Spec ↧K ⟶ V.carrier :=
    Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ V.carrier.isoSpec.inv
  have hpt_over : pt ≫ V.struct = 𝟙 (Spec ↧K) := by
    dsimp [pt]
    rw [Category.assoc, V.isoSpec_inv_comp_struct, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hcomp : (ev : V.coordinateRing →+* K).comp (algebraMap K V.coordinateRing) =
        RingHom.id K := by
      ext c
      exact ev.commutes c
    rw [hcomp, CommRingCat.ofHom_id, Spec.map_id]
  pointEquivClosedPoint V.struct ⟨pt, hpt_over⟩

/-- Evaluating a regular function at `mkClosedPoint V ev` recovers `ev`. -/
lemma evalClosedPoint_mkClosedPoint [IsAlgClosed K] (V : AffineVariety K)
    (ev : V.coordinateRing →ₐ[K] K) (g : V.coordinateRing) :
    evalClosedPoint V (mkClosedPoint V ev) g = ev g := by
  let pt : Spec ↧K ⟶ V.carrier :=
    Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ V.carrier.isoSpec.inv
  have hpt_over : pt ≫ V.struct = 𝟙 (Spec ↧K) := by
    dsimp [pt]
    rw [Category.assoc, V.isoSpec_inv_comp_struct, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hcomp : (ev : V.coordinateRing →+* K).comp (algebraMap K V.coordinateRing) =
        RingHom.id K := by
      ext c
      exact ev.commutes c
    rw [hcomp, CommRingCat.ofHom_id, Spec.map_id]
  have hpt_eq : pointOfClosedPoint V.struct (mkClosedPoint V ev).1
      (closedPoint_isClosed (mkClosedPoint V ev)) = pt := by
    have h := (pointEquivClosedPoint V.struct).symm_apply_apply ⟨pt, hpt_over⟩
    exact congrArg Subtype.val h
  have happ : (pointOfClosedPoint V.struct (mkClosedPoint V ev).1
      (closedPoint_isClosed (mkClosedPoint V ev))).appTop = pt.appTop :=
    congrArg Scheme.Hom.appTop hpt_eq
  dsimp [evalClosedPoint]
  rw [happ]
  dsimp [pt]
  change (Scheme.ΓSpecIso ↧K).hom
    ((V.carrier.isoSpec.inv.appTop ≫
      (Spec.map (CommRingCat.ofHom ev.toRingHom)).appTop) g) = ev g
  rw [Scheme.isoSpec_inv_appTop]
  have hnat : (Scheme.ΓSpecIso Γ(V.carrier, ⊤)).inv ≫
      (Spec.map (CommRingCat.ofHom ev.toRingHom)).appTop =
      CommRingCat.ofHom ev.toRingHom ≫ (Scheme.ΓSpecIso ↧K).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← Scheme.ΓSpecIso_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [hnat, CommRingCat.comp_apply, ← CommRingCat.comp_apply, Iso.inv_hom_id,
    CommRingCat.id_apply]
  rfl

/-- If `j : W ⟶ V` is a closed immersion of affine varieties over an algebraically closed field
`K` which is not an isomorphism, then there exists a closed point `p ∈ closedPoints V.carrier`
not lying in `Set.range j.toHom`. -/
theorem exists_closedPoint_notMem_range_of_not_isIso [IsAlgClosed K] {V W : AffineVariety K}
    (j : AffineVarietyHom W V) [IsClosedImmersion j.toHom] (hnot : ¬ IsIso j.toHom) :
    ∃ p : closedPoints V.carrier, p.1 ∉ Set.range j.toHom := by
  have hnotinj : ¬ Function.Injective j.pullbackAlgHom := fun hinj ↦
    hnot (IsClosedImmersion.isIso_of_injective_of_isAffine (f := j.toHom) hinj)
  rw [RingHom.injective_iff_ker_eq_bot] at hnotinj
  let I : Ideal V.coordinateRing := RingHom.ker j.pullbackAlgHom.toRingHom
  have hI_ne : I ≠ ⊥ := hnotinj
  have _ : IsJacobsonRing V.coordinateRing := V.isJacobsonRing_coordinateRing
  have _ : IsReduced V.coordinateRing := V.isReduced_coordinateRing
  have hjac : (⊥ : Ideal V.coordinateRing).jacobson = ⊥ := by
    rw [← Ideal.radical_eq_jacobson]
    exact Ideal.radical_bot_of_isReduced
  have hexM : ∃ M : Ideal V.coordinateRing, M.IsMaximal ∧ ¬ (I ≤ M) := by
    by_contra! hall
    have hle : I ≤ (⊥ : Ideal V.coordinateRing).jacobson :=
      le_sInf fun M ⟨_, hM⟩ ↦ hall M hM
    rw [hjac, le_bot_iff] at hle
    exact hI_ne hle
  obtain ⟨M, hM, hnotle⟩ := hexM
  have _ : M.IsMaximal := hM
  let _ : Field (V.coordinateRing ⧸ M) := Ideal.Quotient.field M
  have halg : Algebra.IsAlgebraic K (V.coordinateRing ⧸ M) := by
    obtain ⟨s, hs⟩ := V.finiteType_coordinateRing.out
    let ψ : MvPolynomial s K →ₐ[K] V.coordinateRing ⧸ M :=
      (Ideal.Quotient.mkₐ K M).comp
        (MvPolynomial.aeval (R := K) (fun x : s ↦ (x : V.coordinateRing)))
    have hψ_surj : Function.Surjective ψ := by
      have haeval : Function.Surjective
          (MvPolynomial.aeval (R := K) (fun x : s ↦ (x : V.coordinateRing))) := by
        rw [← AlgHom.range_eq_top, eq_top_iff, ← hs]
        refine Algebra.adjoin_le fun x hx ↦ ⟨MvPolynomial.X ⟨x, hx⟩, by simp⟩
      exact Ideal.Quotient.mk_surjective.comp haeval
    rw [Algebra.isAlgebraic_iff_isIntegral, ← algebraMap_isIntegral_iff]
    have hint := MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing
      ψ.toRingHom hψ_surj
    have hcomp_eq : ψ.toRingHom.comp MvPolynomial.C = algebraMap K (V.coordinateRing ⧸ M) := by
      ext c
      exact ψ.commutes c
    rwa [hcomp_eq] at hint
  let e : (V.coordinateRing ⧸ M) →ₐ[K] K := IsAlgClosed.lift
  let ev : V.coordinateRing →ₐ[K] K := e.comp (Ideal.Quotient.mkₐ K M)
  let p : closedPoints V.carrier := mkClosedPoint V ev
  refine ⟨p, ?_⟩
  rintro ⟨q, hq⟩
  have hq_closed : IsClosed ({q} : Set W.carrier) := by
    have hpre : j.toHom ⁻¹' {p.1} = {q} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hz ↦ j.toHom.isClosedEmbedding.injective (hz.trans hq.symm),
        fun hz ↦ hz ▸ hq⟩
    rw [← hpre]
    exact (closedPoint_isClosed p).preimage j.toHom.continuous
  have hmap_eq : mapClosedPoint j ⟨q, hq_closed⟩ = p :=
    Subtype.ext ((mapClosedPoint_val j ⟨q, hq_closed⟩).trans hq)
  apply hnotle
  intro g hg
  have hg0 : j.pullbackAlgHom g = 0 := hg
  have hev_g : ev g = 0 := by
    rw [← evalClosedPoint_mkClosedPoint V ev g]
    change evalClosedPoint V p g = 0
    rw [← hmap_eq, evalClosedPoint_mapClosedPoint, hg0, map_zero]
  have hmk0 : Ideal.Quotient.mk M g = 0 := by
    apply RingHom.injective (e : (V.coordinateRing ⧸ M) →+* K)
    simpa [ev] using hev_g
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0

namespace AffineVarietyHom

lemma ext_of_pullbackAlgHom {V W : AffineVariety K} {f₁ f₂ : AffineVarietyHom V W}
    (h : f₁.pullbackAlgHom = f₂.pullbackAlgHom) : f₁ = f₂ := by
  ext1
  rw [← cancel_mono W.carrier.isoSpec.hom]
  apply (ΓSpec.adjunction.homEquiv V.carrier (Opposite.op Γ(W.carrier, ⊤))).symm.injective
  apply Quiver.Hom.unop_inj
  rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply]
  dsimp
  ext g
  simp only [CommRingCat.comp_apply]
  exact congrArg
    (fun φ : W.coordinateRing →ₐ[K] V.coordinateRing ↦
      φ (W.carrier.isoSpec.hom.appTop ((Scheme.ΓSpecIso Γ(W.carrier, ⊤)).inv g))) h

lemma ext_of_closedPoints_eq [IsAlgClosed K] {W Z : AffineVariety K}
    {f₁ f₂ : AffineVarietyHom W Z}
    (h : ∀ p : closedPoints W.carrier, f₁.toHom p.1 = f₂.toHom p.1) : f₁ = f₂ := by
  apply ext_of_pullbackAlgHom
  ext g
  rw [← sub_eq_zero]
  let d : W.coordinateRing := f₁.pullbackAlgHom g - f₂.pullbackAlgHom g
  change d = 0
  have _ : IsJacobsonRing W.coordinateRing := W.isJacobsonRing_coordinateRing
  have _ : IsReduced W.coordinateRing := W.isReduced_coordinateRing
  have hjac : (⊥ : Ideal W.coordinateRing).jacobson = ⊥ := by
    rw [← Ideal.radical_eq_jacobson]
    exact Ideal.radical_bot_of_isReduced
  have hmem_jac : d ∈ (⊥ : Ideal W.coordinateRing).jacobson := by
    rw [Ideal.jacobson, Ideal.mem_sInf]
    rintro M ⟨_, hM⟩
    have _ : M.IsMaximal := hM
    let _ : Field (W.coordinateRing ⧸ M) := Ideal.Quotient.field M
    have halg : Algebra.IsAlgebraic K (W.coordinateRing ⧸ M) := by
      obtain ⟨s, hs⟩ := W.finiteType_coordinateRing.out
      let ψ : MvPolynomial s K →ₐ[K] W.coordinateRing ⧸ M :=
        (Ideal.Quotient.mkₐ K M).comp
          (MvPolynomial.aeval (R := K) (fun x : s ↦ (x : W.coordinateRing)))
      have hψ_surj : Function.Surjective ψ := by
        have haeval : Function.Surjective
            (MvPolynomial.aeval (R := K) (fun x : s ↦ (x : W.coordinateRing))) := by
          rw [← AlgHom.range_eq_top, eq_top_iff, ← hs]
          refine Algebra.adjoin_le fun x hx ↦ ⟨MvPolynomial.X ⟨x, hx⟩, by simp⟩
        exact Ideal.Quotient.mk_surjective.comp haeval
      rw [Algebra.isAlgebraic_iff_isIntegral, ← algebraMap_isIntegral_iff]
      have hint := MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing
        ψ.toRingHom hψ_surj
      have hcomp_eq : ψ.toRingHom.comp MvPolynomial.C = algebraMap K (W.coordinateRing ⧸ M) := by
        ext c
        exact ψ.commutes c
      rwa [hcomp_eq] at hint
    let e : (W.coordinateRing ⧸ M) →ₐ[K] K := IsAlgClosed.lift
    let ev : W.coordinateRing →ₐ[K] K := e.comp (Ideal.Quotient.mkₐ K M)
    let p : closedPoints W.carrier := mkClosedPoint W ev
    have hmap_eq : mapClosedPoint f₁ p = mapClosedPoint f₂ p :=
      Subtype.ext ((mapClosedPoint_val f₁ p).trans ((h p).trans (mapClosedPoint_val f₂ p).symm))
    have hev_d : ev d = 0 := by
      rw [← evalClosedPoint_mkClosedPoint W ev d, map_sub,
        ← evalClosedPoint_mapClosedPoint, ← evalClosedPoint_mapClosedPoint, hmap_eq, sub_self]
    have hmk0 : Ideal.Quotient.mk M d = 0 := by
      apply RingHom.injective (e : (W.coordinateRing ⧸ M) →+* K)
      simpa [ev] using hev_d
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
  rw [hjac, Ideal.mem_bot] at hmem_jac
  exact hmem_jac

lemma ext_of_apply_eq [IsAlgClosed K] {W Z : AffineVariety K}
    {f₁ f₂ : AffineVarietyHom W Z} (h : ∀ p : W.carrier, f₁.toHom p = f₂.toHom p) : f₁ = f₂ :=
  ext_of_closedPoints_eq fun p ↦ h p.1

end AffineVarietyHom

end ClosedPoints

end Papers.arxiv_2507_22408
