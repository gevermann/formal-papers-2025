module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim Gritskov, Andrey Losev,
   "Perturbations vs deformations", arXiv:2504.12479 (v1), https://arxiv.org/abs/2504.12479v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2504_12479.PertDefRings

import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Perturbative and Deformational Charts (`arXiv:2504.12479v1`)

This module formalizes pointed ("punctured") affine varieties and schemes, perturbative charts
$E : \mathrm{Spec}(\mathrm{Pert}_{n,k}(\lambda)) \to X$, deformational charts
$E' : \mathrm{Spec}(\mathrm{Def}_{n,k}(\epsilon)) \to X$, the iterated $n$-fold tangent functor
equivalence, the $\mathrm{S}_k$-action on deformational charts, and Main Theorem 2.1
identifying perturbative charts with $\mathrm{S}_k$-invariant deformational charts.

## Main declarations

- **Coordinate rings & pointed schemes**: `AffineCoordRing`, `varCoordRing`, `PointedKAlg`,
  `PointedScheme`, `PointedSchemeHom`, `PointedScheme.ofPointedKAlg`,
  `pointedSchemeHomEquivAlgHom`, `comp_aug_eq_iff_map_ker_le_maximalIdeal`.
- **Perturbative & deformational charts**: `PointedScheme.ofPert`, `PointedScheme.ofDef`,
  `PertChart`, `DefChart`, `SchemeOverHom`, `VarietySolution`, `PointedVarietySolution`.
- **Iterated $n$-fold tangent equivalence**: `nFoldTangentObj`, `iterNFoldTangent`,
  `defRingEquivIterTangent`, `defChartEquivIterTangent`, `unpointedDefChartEquivIterTangent`.
- **Main Theorem 2.1 ($\mathrm{S}_k$-invariance)**: `instMulActionDefChart`,
  `pertChartToDefChart`, `pertChartToDefChart_injective`, `pertChartEquivInvDefChartAffine`,
  `pertChartEquivInvDefChart`, `unpointedPertChartEquivInvDefChart`, `pointedSolutionEquivInvDef`.
- **Non-vacuous intended-domain witness**: `circlePointedScheme`, `circlePertChart`,
  `circleDefChart`, `pertChartEquivInvDefChart_circlePertChart`.

## Source correspondence

- `main.tex` (`arXiv:2504.12479v1`): Section 2.1 (lines 82–141,
  Notation 1, Definitions 2 & 4, Remark eq. (122), $\mathrm{S}_k$-action eq. (132), and
  Theorem 2.1 eq. (138)), and Appendix A (lines 258–298).

## Formalization Notes

- None.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Papers.arxiv_2504_12479

universe u

private theorem commRingCat_ofHom_injective {R S : Type u} [CommRing R] [CommRing S] :
    Function.Injective (CommRingCat.ofHom : (R →+* S) → (CommRingCat.of R ⟶ CommRingCat.of S)) :=
  fun _ _ h ↦ (ConcreteCategory.homEquiv (C := CommRingCat)).symm.injective h

private theorem specMap_ofHom_ext {R S : Type u} [CommRing R] [CommRing S] {φ ψ : R →+* S}
    (h : ∀ r : R, φ r = ψ r) :
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ) =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom ψ) :=
  congrArg (fun u : R →+* S ↦ AlgebraicGeometry.Spec.map (CommRingCat.ofHom u)) (RingHom.ext h)

private theorem specMap_ofHom_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) :
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom g) ≫
        AlgebraicGeometry.Spec.map (CommRingCat.ofHom f) =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom (g.comp f)) := by
  rw [← AlgebraicGeometry.Spec.map_comp, ← CommRingCat.ofHom_comp]

private theorem specMap_algHom_base {K R A : Type u} [CommRing K] [CommRing R] [CommRing A]
    [Algebra K R] [Algebra K A] (φ : A →ₐ[K] R) :
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap K R)) =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap K A)) := by
  rw [specMap_ofHom_comp]; exact specMap_ofHom_ext fun k ↦ (φ.commutes k).symm

private theorem aeval_comp_algHom {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] {N : ℕ} (g : R →ₐ[K] S) (p : Fin N → R)
    (P : MvPolynomial (Fin N) K) :
    g (MvPolynomial.aeval p P) = MvPolynomial.aeval (fun a ↦ g (p a)) P := by
  rw [← AlgHom.comp_apply]; exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun a ↦ by simp) P

/-! ### Section 1: Coordinate Rings & Pointed Schemes -/

/-- The coordinate ring $K[x^0, \dots, x^{N-1}] / I$ of an affine variety cut out by `I`. -/
abbrev AffineCoordRing (K : Type*) [CommRing K] (N : ℕ)
    (I : Ideal (MvPolynomial (Fin N) K)) : Type _ := MvPolynomial (Fin N) K ⧸ I

/-- The coordinate ring $K[x^0, \dots, x^{N-1}] / (F_0, \dots, F_{M-1})$ cut out by `F`. -/
abbrev varCoordRing (K : Type*) [CommRing K] (N : ℕ) {M : ℕ}
    (F : Fin M → MvPolynomial (Fin N) K) : Type _ :=
  AffineCoordRing K N (Ideal.span (Set.range F))

namespace AffineCoordRing

/-- Canonical quotient map $K[x^0, \dots, x^{N-1}] \to_K \mathrm{AffineCoordRing}\, K\, N\, I$. -/
@[expose] def mk {K : Type*} [CommRing K] {N : ℕ} (I : Ideal (MvPolynomial (Fin N) K)) :
    MvPolynomial (Fin N) K →ₐ[K] AffineCoordRing K N I := Ideal.Quotient.mkₐ K I

/-- The $a$-th coordinate function $x^a$ in `AffineCoordRing K N I`. -/
@[expose] def coord {K : Type*} [CommRing K] {N : ℕ} (I : Ideal (MvPolynomial (Fin N) K))
    (a : Fin N) : AffineCoordRing K N I := mk I (MvPolynomial.X a)

@[simp] theorem mk_X {K : Type*} [CommRing K] {N : ℕ}
    (I : Ideal (MvPolynomial (Fin N) K)) (a : Fin N) : mk I (MvPolynomial.X a) = coord I a := rfl

/-- Universal property of `AffineCoordRing K N I`. -/
@[expose] def lift {K : Type*} [CommRing K] {N : ℕ} (I : Ideal (MvPolynomial (Fin N) K))
    {R : Type*} [CommRing R] [Algebra K R] (p : Fin N → R)
    (hp : ∀ f ∈ I, MvPolynomial.aeval p f = 0) : AffineCoordRing K N I →ₐ[K] R where
  toRingHom := Ideal.Quotient.lift I (MvPolynomial.aeval p).toRingHom fun P hP ↦ hp P hP
  commutes' r := by
    change Ideal.Quotient.lift I (MvPolynomial.aeval (R := K) p).toRingHom _
      (Ideal.Quotient.mk I (algebraMap K (MvPolynomial (Fin N) K) r)) = algebraMap K R r
    rw [Ideal.Quotient.lift_mk]; exact (MvPolynomial.aeval (R := K) p).commutes r

@[simp] theorem lift_coord {K : Type*} [CommRing K] {N : ℕ} (I : Ideal (MvPolynomial (Fin N) K))
    {R : Type*} [CommRing R] [Algebra K R] (p : Fin N → R)
    (hp : ∀ f ∈ I, MvPolynomial.aeval p f = 0) (a : Fin N) :
    lift I p hp (coord I a) = p a := MvPolynomial.aeval_X (R := K) p a

/-- Two $K$-algebra homomorphisms out of `AffineCoordRing K N I` are equal when they agree on all
coordinate generators `coord I a`. -/
theorem algHom_ext {K : Type*} [CommRing K] {N : ℕ} {I : Ideal (MvPolynomial (Fin N) K)}
    {R : Type*} [CommRing R] [Algebra K R] {φ ψ : AffineCoordRing K N I →ₐ[K] R}
    (h : ∀ a : Fin N, φ (coord I a) = ψ (coord I a)) : φ = ψ :=
  Ideal.Quotient.algHom_ext K (MvPolynomial.algHom_ext h)

scoped[Papers.arxiv_2504_12479] attribute [ext] AffineCoordRing.algHom_ext

/-- Canonical augmentation `AffineCoordRing K N I →ₐ[K] K` given by evaluation at `xStar`. -/
@[expose] def evalAug {K : Type*} [CommRing K] {N : ℕ} (I : Ideal (MvPolynomial (Fin N) K))
    (xStar : Fin N → K) (hx : ∀ f ∈ I, MvPolynomial.eval xStar f = 0) :
    AffineCoordRing K N I →ₐ[K] K := lift I xStar fun f hf ↦ hx f hf

@[simp] theorem evalAug_coord {K : Type*} [CommRing K] {N : ℕ} (I : Ideal (MvPolynomial (Fin N) K))
    (xStar : Fin N → K) (hx : ∀ f ∈ I, MvPolynomial.eval xStar f = 0) (a : Fin N) :
    evalAug I xStar hx (coord I a) = xStar a := lift_coord I xStar _ a

end AffineCoordRing

namespace varCoordRing

/-- Canonical augmentation `varCoordRing K N F →ₐ[K] K` given by evaluation at `xStar`. -/
@[expose] def evalAug {K : Type*} [CommRing K] {N M : ℕ} (F : Fin M → MvPolynomial (Fin N) K)
    (xStar : Fin N → K) (hx : ∀ A : Fin M, MvPolynomial.eval xStar (F A) = 0) :
    varCoordRing K N F →ₐ[K] K :=
  AffineCoordRing.evalAug (Ideal.span (Set.range F)) xStar fun f hf ↦ by
    refine Submodule.span_induction (p := fun g _ ↦ MvPolynomial.eval xStar g = 0)
      (fun g hg ↦ ?_) (by simp) (fun g₁ g₂ _ _ h₁ h₂ ↦ by simp [h₁, h₂])
      (fun c g _ hg ↦ by simp [hg]) hf
    obtain ⟨A, rfl⟩ := hg; exact hx A

@[simp] theorem evalAug_coord {K : Type*} [CommRing K] {N M : ℕ}
    (F : Fin M → MvPolynomial (Fin N) K) (xStar : Fin N → K)
    (hx : ∀ A : Fin M, MvPolynomial.eval xStar (F A) = 0) (a : Fin N) :
    evalAug F xStar hx (AffineCoordRing.coord (Ideal.span (Set.range F)) a) = xStar a :=
  AffineCoordRing.evalAug_coord _ xStar _ a

end varCoordRing

/-- An augmented $K$-algebra $(A, \mathrm{aug}_A)$ representing a pointed affine scheme over $K$. -/
structure PointedKAlg (K : Type u) [CommRing K] : Type (u + 1) where
  /-- The underlying commutative ring. -/
  carrier : Type u
  /-- Commutative ring instance on the underlying carrier. -/
  [commRing : CommRing carrier]
  /-- $K$-algebra instance on the underlying carrier. -/
  [algebra : Algebra K carrier]
  /-- The augmentation homomorphism $A \to_K K$ corresponding to the marked $K$-point. -/
  aug : carrier →ₐ[K] K

scoped[Papers.arxiv_2504_12479] attribute [instance] PointedKAlg.commRing PointedKAlg.algebra

/-- Coercion from a pointed $K$-algebra to its underlying carrier type. -/
instance instCoeSortPointedKAlg (K : Type u) [CommRing K] : CoeSort (PointedKAlg K) (Type u) :=
  ⟨PointedKAlg.carrier⟩

namespace PointedKAlg

/-- Canonical pointed $K$-algebra structure on $\mathrm{Pert}_{n,k}(\lambda)$. -/
@[expose] def ofPert (K : Type u) [CommRing K] (n k : ℕ) : PointedKAlg K :=
  ⟨PertRing n k K, PertRing.aug⟩

/-- Canonical pointed $K$-algebra structure on $\mathrm{Def}_{n,k}(\epsilon)$. -/
@[expose] def ofDef (K : Type u) [CommRing K] (n k : ℕ) : PointedKAlg K :=
  ⟨DefRing n k K, DefRing.aug⟩

/-- Canonical pointed $K$-algebra structure on `(AffineCoordRing K N I, xStar)`. -/
@[expose] def ofAffineCoordRing (K : Type u) [CommRing K] {N : ℕ}
    (I : Ideal (MvPolynomial (Fin N) K)) (xStar : Fin N → K)
    (hx : ∀ f ∈ I, MvPolynomial.eval xStar f = 0) : PointedKAlg K :=
  ⟨AffineCoordRing K N I, AffineCoordRing.evalAug I xStar hx⟩

/-- Canonical pointed $K$-algebra structure on `(varCoordRing K N F, xStar)`. -/
@[expose] def ofVarCoordRing (K : Type u) [CommRing K] {N M : ℕ}
    (F : Fin M → MvPolynomial (Fin N) K) (xStar : Fin N → K)
    (hx : ∀ A : Fin M, MvPolynomial.eval xStar (F A) = 0) : PointedKAlg K :=
  ⟨varCoordRing K N F, varCoordRing.evalAug F xStar hx⟩

end PointedKAlg

/-- A pointed ("punctured") scheme $(X, x_\star)$ over $\mathrm{Spec}(K)$ with
`point ≫ toBase = 𝟙 _`. -/
structure PointedScheme (K : Type u) [CommRing K] : Type (u + 1) where
  /-- The underlying scheme. -/
  scheme : AlgebraicGeometry.Scheme.{u}
  /-- The structure morphism $X \to \mathrm{Spec}(K)$. -/
  toBase : scheme ⟶ AlgebraicGeometry.Spec (CommRingCat.of K)
  /-- The marked $K$-point $x_\star : \mathrm{Spec}(K) \to X$. -/
  point : AlgebraicGeometry.Spec (CommRingCat.of K) ⟶ scheme
  /-- Compatibility of the marked $K$-point with the structure morphism. -/
  point_toBase : point ≫ toBase = 𝟙 _

/-- A morphism of pointed schemes over $\mathrm{Spec}(K)$ commuting with `toBase` and `point`. -/
@[ext] structure PointedSchemeHom {K : Type u} [CommRing K] (Y X : PointedScheme K) : Type u where
  /-- The underlying scheme morphism. -/
  hom : Y.scheme ⟶ X.scheme
  /-- Compatibility with the structure morphisms to $\mathrm{Spec}(K)$. -/
  toBase_eq : Y.toBase = hom ≫ X.toBase := by aesop_cat
  /-- Preservation of the marked $K$-points. -/
  point_eq : Y.point ≫ hom = X.point := by aesop_cat

namespace PointedSchemeHom

/-- Identity morphism of a pointed scheme. -/
@[expose] def id {K : Type u} [CommRing K] (X : PointedScheme K) : PointedSchemeHom X X :=
  ⟨𝟙 X.scheme, (Category.id_comp _).symm, Category.comp_id _⟩

/-- Composition of pointed scheme morphisms. -/
@[expose] def comp {K : Type u} [CommRing K] {Z Y X : PointedScheme K}
    (g : PointedSchemeHom Z Y) (f : PointedSchemeHom Y X) : PointedSchemeHom Z X :=
  ⟨g.hom ≫ f.hom, by rw [Category.assoc, ← f.toBase_eq, ← g.toBase_eq],
    by rw [← Category.assoc, g.point_eq, f.point_eq]⟩

/-- Equivalence between `PointedSchemeHom Y X` and scheme morphisms commuting with `toBase` and
`point`. -/
@[expose] def equivSubtype {K : Type u} [CommRing K] (Y X : PointedScheme K) :
    PointedSchemeHom Y X ≃
      { f : Y.scheme ⟶ X.scheme // Y.toBase = f ≫ X.toBase ∧ Y.point ≫ f = X.point } :=
  ⟨fun f ↦ ⟨f.hom, f.toBase_eq, f.point_eq⟩, fun f ↦ ⟨f.1, f.2.1, f.2.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

end PointedSchemeHom

namespace PointedScheme

/-- Canonical pointed affine scheme `PointedScheme.ofPointedKAlg K A augA` for `(A, augA)`. -/
abbrev ofPointedKAlg (K : Type u) [CommRing K] (A : Type u) [CommRing A] [Algebra K A]
    (augA : A →ₐ[K] K) : PointedScheme K where
  scheme := AlgebraicGeometry.Spec (CommRingCat.of A)
  toBase := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap K A))
  point := AlgebraicGeometry.Spec.map (CommRingCat.ofHom augA.toRingHom)
  point_toBase := by
    rw [specMap_ofHom_comp]
    have h : augA.toRingHom.comp (algebraMap K A) = RingHom.id K := by ext r; exact augA.commutes r
    rw [h, CommRingCat.ofHom_id, AlgebraicGeometry.Spec.map_id]

/-- Canonical pointed affine scheme associated to a bundled `PointedKAlg K`. -/
abbrev ofAlg {K : Type u} [CommRing K] (A : PointedKAlg K) : PointedScheme K :=
  ofPointedKAlg K A A.aug

end PointedScheme

/-- Contravariant equivalence between pointed scheme morphisms
`PointedSchemeHom (PointedScheme.ofPointedKAlg K R augR) (PointedScheme.ofPointedKAlg K A augA)`
and augmentation-preserving $K$-algebra homomorphisms `A →ₐ[K] R`. -/
@[expose] def pointedSchemeHomEquivAlgHom {K : Type u} [CommRing K]
    (R : Type u) [CommRing R] [Algebra K R] (augR : R →ₐ[K] K)
    (A : Type u) [CommRing A] [Algebra K A] (augA : A →ₐ[K] K) :
    PointedSchemeHom (PointedScheme.ofPointedKAlg K R augR)
        (PointedScheme.ofPointedKAlg K A augA) ≃
      { φ : A →ₐ[K] R // augR.comp φ = augA } where
  toFun f :=
    let φ₀ : A →+* R := AlgebraicGeometry.Spec.homEquivRingHom f.hom
    have hf : AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ₀) = f.hom :=
      AlgebraicGeometry.Spec.homEquivRingHom.symm_apply_apply f.hom
    let φ : A →ₐ[K] R := { φ₀ with
      commutes' := fun k ↦ by
        have hbase := f.toBase_eq
        change AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap K R)) =
          f.hom ≫ AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap K A)) at hbase
        rw [← hf, specMap_ofHom_comp, AlgebraicGeometry.Spec.map_inj] at hbase
        exact DFunLike.congr_fun (commRingCat_ofHom_injective hbase.symm) k }
    ⟨φ, by
      ext a
      have hpt := f.point_eq
      change AlgebraicGeometry.Spec.map (CommRingCat.ofHom augR.toRingHom) ≫ f.hom =
        AlgebraicGeometry.Spec.map (CommRingCat.ofHom augA.toRingHom) at hpt
      rw [← hf, specMap_ofHom_comp, AlgebraicGeometry.Spec.map_inj] at hpt
      exact DFunLike.congr_fun (commRingCat_ofHom_injective hpt) a⟩
  invFun φ :=
    { hom := AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ.1.toRingHom)
      toBase_eq := by exact specMap_algHom_base φ.1
      point_eq := by
        change AlgebraicGeometry.Spec.map (CommRingCat.ofHom augR.toRingHom) ≫
            AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ.1.toRingHom) =
          AlgebraicGeometry.Spec.map (CommRingCat.ofHom augA.toRingHom)
        rw [specMap_ofHom_comp]; exact specMap_ofHom_ext fun a ↦ AlgHom.congr_fun φ.2 a }
  left_inv f := PointedSchemeHom.ext (AlgebraicGeometry.Spec.homEquivRingHom.symm_apply_apply f.hom)
  right_inv φ := by
    ext a; exact DFunLike.congr_fun
      (AlgebraicGeometry.Spec.homEquivRingHom.apply_symm_apply φ.1.toRingHom) a

@[simp] theorem pointedSchemeHomEquivAlgHom_symm_hom {K : Type u} [CommRing K]
    (R : Type u) [CommRing R] [Algebra K R] (augR : R →ₐ[K] K)
    (A : Type u) [CommRing A] [Algebra K A] (augA : A →ₐ[K] K)
    (φ : { φ : A →ₐ[K] R // augR.comp φ = augA }) :
    ((pointedSchemeHomEquivAlgHom R augR A augA).symm φ).hom =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ.1.toRingHom) := rfl

/-- When `R` is local with maximal ideal `RingHom.ker augR.toRingHom`, `augR.comp φ = augA` iff
`φ` maps `RingHom.ker augA.toRingHom` into `IsLocalRing.maximalIdeal R`. -/
theorem comp_aug_eq_iff_map_ker_le_maximalIdeal {K R A : Type*} [CommRing K] [CommRing R]
    [IsLocalRing R] [Algebra K R] (augR : R →ₐ[K] K)
    (hker : RingHom.ker augR.toRingHom = IsLocalRing.maximalIdeal R)
    [CommRing A] [Algebra K A] (augA : A →ₐ[K] K) (φ : A →ₐ[K] R) :
    augR.comp φ = augA ↔
      Ideal.map φ.toRingHom (RingHom.ker augA.toRingHom) ≤ IsLocalRing.maximalIdeal R := by
  rw [Ideal.map_le_iff_le_comap, ← hker]
  constructor
  · intro h a ha
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at ha
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change augR (φ a) = 0; rw [← AlgHom.comp_apply, h, ha]
  · intro hle; ext a
    have ha0 : a - algebraMap K A (augA a) ∈ RingHom.ker augA.toRingHom := by
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
        AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    have hmem := hle ha0
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, map_sub] at hmem
    change augR (φ a) - augR (φ (algebraMap K A (augA a))) = 0 at hmem
    rw [φ.commutes, augR.commutes, sub_eq_zero] at hmem; exact hmem

/-- Over a field `K`, `RingHom.ker PertRing.aug.toRingHom` is the maximal ideal of
`PertRing n k K`. -/
theorem PertRing.ker_aug_eq_maximalIdeal (n k : ℕ) (K : Type*) [Field K] :
    RingHom.ker (PertRing.aug (n := n) (k := k) (K := K)).toRingHom =
      IsLocalRing.maximalIdeal (PertRing n k K) := by
  ext x; rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PertRing.isUnit_iff_aug_ne_zero, not_not]

/-- Over a field `K`, `RingHom.ker DefRing.aug.toRingHom` is the maximal ideal of
`DefRing n k K`. -/
theorem DefRing.ker_aug_eq_maximalIdeal (n k : ℕ) (K : Type*) [Field K] :
    RingHom.ker (DefRing.aug (n := n) (k := k) (K := K)).toRingHom =
      IsLocalRing.maximalIdeal (DefRing n k K) := by
  ext x; rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, DefRing.isUnit_iff_aug_ne_zero, not_not]

/-! ### Section 2: Perturbative & Deformational Charts and Polynomial Solutions -/

namespace PointedScheme

/-- The pointed affine scheme $\mathrm{Spec}(\mathrm{Pert}_{n,k}(\lambda))$ over
$\mathrm{Spec}(K)$. -/
abbrev ofPert (K : Type u) [CommRing K] (n k : ℕ) : PointedScheme K :=
  ofPointedKAlg K (PertRing n k K) PertRing.aug

/-- The pointed affine scheme $\mathrm{Spec}(\mathrm{Def}_{n,k}(\epsilon))$ over
$\mathrm{Spec}(K)$. -/
abbrev ofDef (K : Type u) [CommRing K] (n k : ℕ) : PointedScheme K :=
  ofPointedKAlg K (DefRing n k K) DefRing.aug

end PointedScheme

/-- A $k$-th order $n$-parameter perturbative chart
$E : \mathrm{Spec}(\mathrm{Pert}_{n,k}(\lambda)) \to X$. -/
abbrev PertChart (K : Type u) [CommRing K] (n k : ℕ) (X : PointedScheme K) : Type u :=
  PointedSchemeHom (PointedScheme.ofPert K n k) X

/-- A $k$-th order $n$-parameter deformational chart
$E' : \mathrm{Spec}(\mathrm{Def}_{n,k}(\epsilon)) \to X$. -/
abbrev DefChart (K : Type u) [CommRing K] (n k : ℕ) (X : PointedScheme K) : Type u :=
  PointedSchemeHom (PointedScheme.ofDef K n k) X

/-- Canonical structure morphism $\mathrm{Spec}(R) \to \mathrm{Spec}(K)$ induced by `R`. -/
@[expose] def specBaseMap (K : Type u) [CommRing K] (R : Type u) [CommRing R] [Algebra K R] :
    AlgebraicGeometry.Spec (CommRingCat.of R) ⟶ AlgebraicGeometry.Spec (CommRingCat.of K) :=
  AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap K R))

/-- Unpointed morphism of $K$-schemes $Y \to X$ commuting with structure morphisms to
$\mathrm{Spec}(K)$. -/
@[ext] structure SchemeOverHom {K : Type u} [CommRing K] (Y X : AlgebraicGeometry.Scheme.{u})
    (toBaseY : Y ⟶ AlgebraicGeometry.Spec (CommRingCat.of K))
    (toBaseX : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of K)) : Type u where
  /-- The underlying morphism of schemes. -/
  hom : Y ⟶ X
  /-- Compatibility with the structure morphisms to $\mathrm{Spec}(K)$. -/
  toBase_eq : toBaseY = hom ≫ toBaseX := by aesop_cat

/-- Equivalence between unpointed `K`-scheme morphisms `Spec R ⟶ Spec A` and $K$-algebra
homomorphisms `A →ₐ[K] R`. -/
@[expose] def schemeOverHomSpecEquivAlgHom {K : Type u} [CommRing K]
    (R : Type u) [CommRing R] [Algebra K R] (A : Type u) [CommRing A] [Algebra K A] :
    SchemeOverHom (AlgebraicGeometry.Spec (CommRingCat.of R))
        (AlgebraicGeometry.Spec (CommRingCat.of A)) (specBaseMap K R) (specBaseMap K A) ≃
      (A →ₐ[K] R) where
  toFun f :=
    let φ₀ : A →+* R := AlgebraicGeometry.Spec.homEquivRingHom f.hom
    have hf : AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ₀) = f.hom :=
      AlgebraicGeometry.Spec.homEquivRingHom.symm_apply_apply f.hom
    { φ₀ with
      commutes' := fun k ↦ by
        have hbase := f.toBase_eq
        change AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap K R)) =
          f.hom ≫ AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap K A)) at hbase
        rw [← hf, specMap_ofHom_comp, AlgebraicGeometry.Spec.map_inj] at hbase
        exact DFunLike.congr_fun (commRingCat_ofHom_injective hbase.symm) k }
  invFun φ := ⟨AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ.toRingHom),
    by exact specMap_algHom_base φ⟩
  left_inv f := SchemeOverHom.ext (AlgebraicGeometry.Spec.homEquivRingHom.symm_apply_apply f.hom)
  right_inv φ := by
    ext a; exact DFunLike.congr_fun
      (AlgebraicGeometry.Spec.homEquivRingHom.apply_symm_apply φ.toRingHom) a

@[simp] theorem schemeOverHomSpecEquivAlgHom_symm_hom {K : Type u} [CommRing K]
    (R : Type u) [CommRing R] [Algebra K R] (A : Type u) [CommRing A] [Algebra K A]
    (φ : A →ₐ[K] R) :
    ((schemeOverHomSpecEquivAlgHom R A).symm φ).hom =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ.toRingHom) := rfl

/-- The set of $R$-valued solutions $p \in R^N$ to $F_0 = \dots = F_{M-1} = 0$. -/
@[ext] structure VarietySolution {K : Type*} [CommRing K] (R : Type*) [CommRing R] [Algebra K R]
    {N M : ℕ} (F : Fin M → MvPolynomial (Fin N) K) : Type _ where
  /-- The coordinate tuple $p : \mathrm{Fin}\, N \to R$. -/
  val : Fin N → R
  /-- Vanishing of the defining equations $F_A(p) = 0$. -/
  vanishes : ∀ A : Fin M, MvPolynomial.aeval val (F A) = 0

/-- The set of pointed $R$-valued solutions $p \in R^N$ to $F_0 = \dots = F_{M-1} = 0$ satisfying
$\mathrm{aug}_R(p^a) = x_\star^a$. -/
@[ext] structure PointedVarietySolution {K : Type*} [CommRing K] (R : Type*) [CommRing R]
    [Algebra K R] (augR : R →ₐ[K] K) {N M : ℕ} (F : Fin M → MvPolynomial (Fin N) K)
    (xStar : Fin N → K) : Type _ where
  /-- The coordinate tuple $p : \mathrm{Fin}\, N \to R$. -/
  val : Fin N → R
  /-- Vanishing of the defining equations $F_A(p) = 0$. -/
  vanishes : ∀ A : Fin M, MvPolynomial.aeval val (F A) = 0
  /-- Compatibility with the base point $\mathrm{aug}_R(p^a) = x_\star^a$. -/
  atBase : ∀ a : Fin N, augR (val a) = xStar a

/-- Equivalence between pointed scheme morphisms from `(R, augR)` into the pointed affine variety
defined by `F` at `xStar` and `PointedVarietySolution R augR F xStar`. -/
def pointedSchemeHomVarEquivSolution {K : Type u} [CommRing K] (R : Type u) [CommRing R]
    [Algebra K R] (augR : R →ₐ[K] K) {N M : ℕ} (F : Fin M → MvPolynomial (Fin N) K)
    (xStar : Fin N → K) (hx : ∀ A : Fin M, MvPolynomial.eval xStar (F A) = 0) :
    PointedSchemeHom (PointedScheme.ofPointedKAlg K R augR)
        (PointedScheme.ofPointedKAlg K (varCoordRing K N F) (varCoordRing.evalAug F xStar hx)) ≃
      PointedVarietySolution R augR F xStar :=
  (pointedSchemeHomEquivAlgHom R augR (varCoordRing K N F) (varCoordRing.evalAug F xStar hx)).trans
    { toFun := fun φ ↦
        ⟨fun a ↦ φ.1 (AffineCoordRing.coord (Ideal.span (Set.range F)) a),
         fun A ↦ by
            have h0 : Ideal.Quotient.mk (Ideal.span (Set.range F)) (F A) = 0 :=
              (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨A, rfl⟩)
            have hcomp : φ.1.comp (AffineCoordRing.mk (Ideal.span (Set.range F))) =
                MvPolynomial.aeval
                  (fun a ↦ φ.1 (AffineCoordRing.coord (Ideal.span (Set.range F)) a)) :=
              MvPolynomial.algHom_ext fun a ↦ by simp
            rw [← AlgHom.congr_fun hcomp (F A), AlgHom.comp_apply]
            change φ.1 (Ideal.Quotient.mk (Ideal.span (Set.range F)) (F A)) = 0; rw [h0, map_zero],
         fun a ↦ by
            simpa using AlgHom.congr_fun φ.2
              (AffineCoordRing.coord (Ideal.span (Set.range F)) a)⟩
      invFun := fun p ↦
        ⟨AffineCoordRing.lift (Ideal.span (Set.range F)) p.val fun f hf ↦ by
            refine Submodule.span_induction (p := fun g _ ↦ MvPolynomial.aeval p.val g = 0)
              (fun g hg ↦ ?_) (by simp) (fun g₁ g₂ _ _ h₁ h₂ ↦ by simp [h₁, h₂])
              (fun c g _ hg ↦ by simp [hg]) hf
            obtain ⟨A, rfl⟩ := hg; exact p.vanishes A,
          by ext a; simpa using p.atBase a⟩
      left_inv := fun φ ↦ Subtype.ext (AffineCoordRing.algHom_ext fun a ↦ by simp)
      right_inv := fun p ↦ by ext a; simp }

/-! ### Section 3: Iterated $n$-Fold Tangent Functor Equivalence -/

/-- The $n$-fold tangent algebra object $R \otimes_K \mathrm{Def}_{n,1}(\epsilon)$ of `R`. -/
abbrev nFoldTangentObj (K : Type u) [CommRing K] (n : ℕ) (R : Type u) [CommRing R] [Algebra K R] :
    Type u := R ⊗[K] DefRing n 1 K

/-- Canonical augmentation on $R \otimes_K \mathrm{Def}_{n,1}(\epsilon)$ induced by `augR`. -/
@[expose] def nFoldTangentAug {K : Type u} [CommRing K] {n : ℕ} {R : Type u} [CommRing R]
    [Algebra K R] (augR : R →ₐ[K] K) : nFoldTangentObj K n R →ₐ[K] K :=
  Algebra.TensorProduct.lift augR (DefRing.aug (n := n) (k := 1) (K := K)) (fun _ _ ↦ mul_comm _ _)

/-- Bundled commutative $K$-algebra step used to define `iterNFoldTangent` by recursion. -/
structure IterTangentStep (K : Type u) [CommRing K] : Type (u + 1) where
  /-- The carrier algebra at step $k$. -/
  carrier : Type u
  /-- Commutative ring instance on the carrier algebra at step $k$. -/
  [commRing : CommRing carrier]
  /-- $K$-algebra instance on the carrier algebra at step $k$. -/
  [algebra : Algebra K carrier]

scoped[Papers.arxiv_2504_12479] attribute [instance]
  IterTangentStep.commRing IterTangentStep.algebra

/-- Recursive step constructing the $k$-fold iterated $n$-tangent algebra of $R$. -/
@[expose] def iterNFoldTangentStep (K : Type u) [CommRing K] (n : ℕ) (R : Type u) [CommRing R]
    [Algebra K R] : ℕ → IterTangentStep K
  | 0 => ⟨R⟩
  | k + 1 => ⟨(iterNFoldTangentStep K n R k).carrier ⊗[K] DefRing n 1 K⟩

/-- The $k$-fold iterated $n$-tangent algebra $(T^{\oplus n})^k R$ of a $K$-algebra $R$. -/
abbrev iterNFoldTangent (K : Type u) [CommRing K] (n k : ℕ)
    (R : Type u) [CommRing R] [Algebra K R] : Type u :=
  (iterNFoldTangentStep K n R k).carrier

private def defRingZeroEquivBase (K : Type u) [CommRing K] (n : ℕ) : DefRing n 0 K ≃ₐ[K] K :=
  AlgEquiv.ofAlgHom (DefRing.aug (n := n) (k := 0) (K := K)) (Algebra.ofId K (DefRing n 0 K))
    (AlgHom.ext fun r ↦ by simp) (DefRing.algHom_ext fun i _ ↦ Fin.elim0 i)

/-- Canonical $K$-algebra isomorphism $\mathrm{Def}_{n,k}(\epsilon) \simeq_K (T^{\oplus n})^k K$. -/
def defRingEquivIterTangent (K : Type u) [CommRing K] (n : ℕ) :
    ∀ k : ℕ, DefRing n k K ≃ₐ[K] iterNFoldTangent K n k K
  | 0 => defRingZeroEquivBase K n
  | k + 1 => (DefRing.tensorSuccEquiv k).trans
      (Algebra.TensorProduct.congr (defRingEquivIterTangent K n k)
        (AlgEquiv.refl : DefRing n 1 K ≃ₐ[K] DefRing n 1 K))

/-- Canonical $K$-algebra isomorphism between `iterNFoldTangent K n k K` and
$\bigotimes_{i \in \mathrm{Fin}\, k} \mathrm{Def}_{n,1}(\epsilon)$. -/
def iterTangentEquivTensorPow (K : Type u) [CommRing K] (n k : ℕ) :
    iterNFoldTangent K n k K ≃ₐ[K] (⨂[K] _ : Fin k, DefRing n 1 K) :=
  (defRingEquivIterTangent K n k).symm.trans (DefRing.tensorPowEquiv k)

/-- Canonical augmentation on $\bigotimes_{i \in \mathrm{Fin}\, k} \mathrm{Def}_{n,1}(\epsilon)$
transported from `DefRing.aug` via `DefRing.tensorPowEquiv`. -/
def tensorPowAug (K : Type u) [CommRing K] (n k : ℕ) : (⨂[K] _ : Fin k, DefRing n 1 K) →ₐ[K] K :=
  (DefRing.aug (n := n) (k := k) (K := K)).comp (DefRing.tensorPowEquiv k).symm.toAlgHom

@[simp] theorem tensorPowAug_comp_tensorPowEquiv (K : Type u) [CommRing K] (n k : ℕ) :
    (tensorPowAug K n k).comp (DefRing.tensorPowEquiv (n := n) k (K := K)).toAlgHom = DefRing.aug :=
  AlgHom.ext fun x ↦
    congrArg (fun y ↦ DefRing.aug y) ((DefRing.tensorPowEquiv k).symm_apply_apply x)

/-- Canonical augmentation on `iterNFoldTangent K n k K` transported from `DefRing.aug` via
`defRingEquivIterTangent`. -/
def iterTangentAug (K : Type u) [CommRing K] (n k : ℕ) : iterNFoldTangent K n k K →ₐ[K] K :=
  (DefRing.aug (n := n) (k := k) (K := K)).comp (defRingEquivIterTangent K n k).symm.toAlgHom

@[simp] theorem iterTangentAug_comp_defRingEquivIterTangent (K : Type u) [CommRing K] (n k : ℕ) :
    (iterTangentAug K n k).comp (defRingEquivIterTangent K n k).toAlgHom = DefRing.aug :=
  AlgHom.ext fun x ↦
    congrArg (fun y ↦ DefRing.aug y) ((defRingEquivIterTangent K n k).symm_apply_apply x)

private def pointedAlgEquivTransport {K : Type u} [CommRing K] {A R S : Type u} [CommRing A]
    [CommRing R] [CommRing S] [Algebra K A] [Algebra K R] [Algebra K S]
    (augA : A →ₐ[K] K) (augR : R →ₐ[K] K) (augS : S →ₐ[K] K) (e : R ≃ₐ[K] S)
    (he : augS.comp e.toAlgHom = augR) :
    { φ : A →ₐ[K] R // augR.comp φ = augA } ≃ { ψ : A →ₐ[K] S // augS.comp ψ = augA } where
  toFun φ := ⟨e.toAlgHom.comp φ.1, by rw [← AlgHom.comp_assoc, he, φ.2]⟩
  invFun ψ := ⟨e.symm.toAlgHom.comp ψ.1, by
    have h : augR.comp e.symm.toAlgHom = augS := by
      ext x; exact (AlgHom.congr_fun he (e.symm x)).symm.trans (by simp)
    rw [← AlgHom.comp_assoc, h, ψ.2]⟩
  left_inv φ := Subtype.ext (AlgHom.ext fun a ↦ e.symm_apply_apply (φ.1 a))
  right_inv ψ := Subtype.ext (AlgHom.ext fun a ↦ e.apply_symm_apply (ψ.1 a))

private def unpointedAlgEquivTransport {K : Type u} [CommRing K] {A R S : Type u} [CommRing A]
    [CommRing R] [CommRing S] [Algebra K A] [Algebra K R] [Algebra K S] (e : R ≃ₐ[K] S) :
    (A →ₐ[K] R) ≃ (A →ₐ[K] S) :=
  ⟨fun φ ↦ e.toAlgHom.comp φ, fun ψ ↦ e.symm.toAlgHom.comp ψ,
    fun φ ↦ AlgHom.ext fun a ↦ e.symm_apply_apply (φ a),
    fun ψ ↦ AlgHom.ext fun a ↦ e.apply_symm_apply (ψ a)⟩

/-- Iterated $n$-fold tangent functor equivalence: deformational charts
$E' : \mathrm{Spec}(\mathrm{Def}_{n,k}(\epsilon)) \to \mathrm{Spec}(A)$ correspond bijectively
to pointed $K$-algebra homomorphisms $A \to_K \bigotimes_{i \in \mathrm{Fin}\, k}
\mathrm{Def}_{n,1}(\epsilon)$ via `DefRing.tensorPowEquiv`. -/
def defChartEquivIterTangent {K : Type u} [CommRing K] (n k : ℕ) (A : Type u) [CommRing A]
    [Algebra K A] (augA : A →ₐ[K] K) :
    DefChart K n k (PointedScheme.ofPointedKAlg K A augA) ≃
      { φ : A →ₐ[K] (⨂[K] _ : Fin k, DefRing n 1 K) // (tensorPowAug K n k).comp φ = augA } :=
  (pointedSchemeHomEquivAlgHom (DefRing n k K) DefRing.aug A augA).trans
    (pointedAlgEquivTransport augA DefRing.aug (tensorPowAug K n k) (DefRing.tensorPowEquiv k)
      (tensorPowAug_comp_tensorPowEquiv K n k))

/-- Unpointed version of `defChartEquivIterTangent`: morphisms
$\mathrm{Spec}(\mathrm{Def}_{n,k}(\epsilon)) \to \mathrm{Spec}(A)$ over $\mathrm{Spec}(K)$
correspond bijectively to $K$-algebra homomorphisms
$A \to_K \bigotimes_{i \in \mathrm{Fin}\, k} \mathrm{Def}_{n,1}(\epsilon)$. -/
def unpointedDefChartEquivIterTangent {K : Type u} [CommRing K] (n k : ℕ) (A : Type u) [CommRing A]
    [Algebra K A] :
    SchemeOverHom (AlgebraicGeometry.Spec (CommRingCat.of (DefRing n k K)))
        (AlgebraicGeometry.Spec (CommRingCat.of A))
        (specBaseMap K (DefRing n k K)) (specBaseMap K A) ≃
      (A →ₐ[K] (⨂[K] _ : Fin k, DefRing n 1 K)) :=
  (schemeOverHomSpecEquivAlgHom (DefRing n k K) A).trans
    (unpointedAlgEquivTransport (DefRing.tensorPowEquiv k))

/-- Pointed equivalence between `DefChart K n k (PointedScheme.ofPointedKAlg K A augA)` and
pointed $K$-algebra homomorphisms into `iterNFoldTangent K n k K`. -/
def defChartEquivIterNFoldTangent {K : Type u} [CommRing K] (n k : ℕ) (A : Type u) [CommRing A]
    [Algebra K A] (augA : A →ₐ[K] K) :
    DefChart K n k (PointedScheme.ofPointedKAlg K A augA) ≃
      { φ : A →ₐ[K] iterNFoldTangent K n k K // (iterTangentAug K n k).comp φ = augA } :=
  (pointedSchemeHomEquivAlgHom (DefRing n k K) DefRing.aug A augA).trans
    (pointedAlgEquivTransport augA DefRing.aug (iterTangentAug K n k)
      (defRingEquivIterTangent K n k) (iterTangentAug_comp_defRingEquivIterTangent K n k))

/-- Unpointed equivalence between `Spec (DefRing n k K) ⟶ Spec A` over `Spec K` and
$K$-algebra homomorphisms into `iterNFoldTangent K n k K`. -/
def unpointedDefChartEquivIterNFoldTangent {K : Type u} [CommRing K] (n k : ℕ) (A : Type u)
    [CommRing A] [Algebra K A] :
    SchemeOverHom (AlgebraicGeometry.Spec (CommRingCat.of (DefRing n k K)))
        (AlgebraicGeometry.Spec (CommRingCat.of A))
        (specBaseMap K (DefRing n k K)) (specBaseMap K A) ≃
      (A →ₐ[K] iterNFoldTangent K n k K) :=
  (schemeOverHomSpecEquivAlgHom (DefRing n k K) A).trans
    (unpointedAlgEquivTransport (defRingEquivIterTangent K n k))

/-! ### Section 4: Symmetric Group Action & Main Theorem 2.1 -/

private theorem permAlgEquiv_comp {n k : ℕ} {K : Type*} [CommRing K] (σ τ : Equiv.Perm (Fin k)) :
    (DefRing.permAlgEquiv σ : DefRing n k K ≃ₐ[K] DefRing n k K).toRingHom.comp
      (DefRing.permAlgEquiv τ : DefRing n k K ≃ₐ[K] DefRing n k K).toRingHom =
      (DefRing.permAlgEquiv (σ * τ) : DefRing n k K ≃ₐ[K] DefRing n k K).toRingHom := by
  have h : (DefRing.permAlgEquiv σ : DefRing n k K ≃ₐ[K] DefRing n k K).toAlgHom.comp
      (DefRing.permAlgEquiv τ : DefRing n k K ≃ₐ[K] DefRing n k K).toAlgHom =
      (DefRing.permAlgEquiv (σ * τ) : DefRing n k K ≃ₐ[K] DefRing n k K).toAlgHom := by
    ext i α; simp [DefRing.permAlgEquiv_eps]
  exact congrArg AlgHom.toRingHom h

private theorem permAlgEquiv_one_ringHom {n k : ℕ} {K : Type*} [CommRing K] :
    (DefRing.permAlgEquiv (1 : Equiv.Perm (Fin k)) :
      DefRing n k K ≃ₐ[K] DefRing n k K).toRingHom = RingHom.id (DefRing n k K) := by
  have h : (DefRing.permAlgEquiv (1 : Equiv.Perm (Fin k)) :
      DefRing n k K ≃ₐ[K] DefRing n k K).toAlgHom = AlgHom.id K (DefRing n k K) := by
    ext i α; simp [DefRing.permAlgEquiv_eps]
  exact congrArg AlgHom.toRingHom h

private theorem aug_comp_permAlgEquiv {n k : ℕ} {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin k)) :
    (DefRing.aug (n := n) (k := k) (K := K)).comp (DefRing.permAlgEquiv σ).toAlgHom =
      DefRing.aug := by ext i α; simp [DefRing.permAlgEquiv_eps]

private theorem specMap_perm_one_comp {K : Type u} [CommRing K] {n k : ℕ}
    {X : AlgebraicGeometry.Scheme.{u}}
    (h : AlgebraicGeometry.Spec (CommRingCat.of (DefRing n k K)) ⟶ X) :
    AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (DefRing.permAlgEquiv (1 : Equiv.Perm (Fin k))).toRingHom) ≫ h = h := by
  rw [permAlgEquiv_one_ringHom, CommRingCat.ofHom_id, AlgebraicGeometry.Spec.map_id,
    Category.id_comp]

private theorem specMap_perm_mul_comp {K : Type u} [CommRing K] {n k : ℕ}
    {X : AlgebraicGeometry.Scheme.{u}} (σ τ : Equiv.Perm (Fin k))
    (h : AlgebraicGeometry.Spec (CommRingCat.of (DefRing n k K)) ⟶ X) :
    AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (DefRing.permAlgEquiv (σ * τ)).toRingHom) ≫ h =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom (DefRing.permAlgEquiv σ).toRingHom) ≫
        (AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom (DefRing.permAlgEquiv τ).toRingHom) ≫ h) := by
  rw [← Category.assoc, specMap_ofHom_comp, permAlgEquiv_comp]

/-- Left action of $\mathrm{S}_k$ on deformational charts `DefChart K n k X`, induced
contravariantly by `DefRing.permAlgEquiv`. -/
instance instMulActionDefChart (K : Type u) [CommRing K] (n k : ℕ) (X : PointedScheme K) :
    MulAction (Equiv.Perm (Fin k)) (DefChart K n k X) where
  smul σ E :=
    { hom := AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (DefRing.permAlgEquiv σ).toRingHom) ≫ E.hom
      toBase_eq := by
        rw [Category.assoc, ← E.toBase_eq]
        exact specMap_algHom_base (DefRing.permAlgEquiv σ).toAlgHom
      point_eq := by
        rw [← Category.assoc]
        have hpt : (PointedScheme.ofDef K n k).point ≫
            AlgebraicGeometry.Spec.map (CommRingCat.ofHom (DefRing.permAlgEquiv σ).toRingHom) =
            (PointedScheme.ofDef K n k).point := by
          change AlgebraicGeometry.Spec.map (CommRingCat.ofHom DefRing.aug.toRingHom) ≫
              AlgebraicGeometry.Spec.map (CommRingCat.ofHom (DefRing.permAlgEquiv σ).toRingHom) =
            AlgebraicGeometry.Spec.map (CommRingCat.ofHom DefRing.aug.toRingHom)
          rw [specMap_ofHom_comp]
          exact specMap_ofHom_ext fun x ↦ AlgHom.congr_fun (aug_comp_permAlgEquiv σ) x
        rw [hpt, E.point_eq] }
  one_smul E := PointedSchemeHom.ext (by exact specMap_perm_one_comp E.hom)
  mul_smul σ τ E := PointedSchemeHom.ext (by exact specMap_perm_mul_comp σ τ E.hom)

@[simp] theorem smul_defChart_hom {K : Type u} [CommRing K] {n k : ℕ} {X : PointedScheme K}
    (σ : Equiv.Perm (Fin k)) (E : DefChart K n k X) :
    (σ • E).hom =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom (DefRing.permAlgEquiv σ).toRingHom) ≫
        E.hom := rfl

/-- Left action of $\mathrm{S}_k$ on unpointed morphisms
$\mathrm{Spec}(\mathrm{Def}_{n,k}(\epsilon)) \to X$ over $\mathrm{Spec}(K)$. -/
instance instMulActionSchemeOverDef (K : Type u) [CommRing K] (n k : ℕ)
    (X : AlgebraicGeometry.Scheme.{u})
    (toBaseX : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of K)) :
    MulAction (Equiv.Perm (Fin k))
      (SchemeOverHom (AlgebraicGeometry.Spec (CommRingCat.of (DefRing n k K))) X
        (specBaseMap K (DefRing n k K)) toBaseX) where
  smul σ E :=
    { hom := AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (DefRing.permAlgEquiv σ).toRingHom) ≫ E.hom
      toBase_eq := by
        rw [Category.assoc, ← E.toBase_eq]
        exact specMap_algHom_base (DefRing.permAlgEquiv σ).toAlgHom }
  one_smul E := SchemeOverHom.ext (by exact specMap_perm_one_comp E.hom)
  mul_smul σ τ E := SchemeOverHom.ext (by exact specMap_perm_mul_comp σ τ E.hom)

@[simp] theorem smul_schemeOverDef_hom {K : Type u} [CommRing K] {n k : ℕ}
    {X : AlgebraicGeometry.Scheme.{u}}
    {toBaseX : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of K)} (σ : Equiv.Perm (Fin k))
    (E : SchemeOverHom (AlgebraicGeometry.Spec (CommRingCat.of (DefRing n k K))) X
      (specBaseMap K (DefRing n k K)) toBaseX) :
    (σ • E).hom =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom (DefRing.permAlgEquiv σ).toRingHom) ≫
        E.hom := rfl

/-- Left action of $\mathrm{S}_k$ on unpointed $\mathrm{Def}_{n,k}(\epsilon)$-valued solutions
to $F_0 = \dots = F_{M-1} = 0$. -/
instance instMulActionVarietySolutionDef (K : Type*) [CommRing K] (n k : ℕ) {N M : ℕ}
    (F : Fin M → MvPolynomial (Fin N) K) :
    MulAction (Equiv.Perm (Fin k)) (VarietySolution (DefRing n k K) F) where
  smul σ p :=
    ⟨fun a ↦ σ • p.val a, fun A ↦ by
      let g : DefRing n k K →ₐ[K] DefRing n k K := (DefRing.permAlgEquiv σ).toAlgHom
      change MvPolynomial.aeval (fun a ↦ g (p.val a)) (F A) = 0
      rw [← aeval_comp_algHom g p.val (F A), p.vanishes A, map_zero]⟩
  one_smul p := by ext a; exact one_smul (Equiv.Perm (Fin k)) (p.val a)
  mul_smul σ τ p := by ext a; exact mul_smul σ τ (p.val a)

/-- Left action of $\mathrm{S}_k$ on pointed $\mathrm{Def}_{n,k}(\epsilon)$-valued solutions
to $F_0 = \dots = F_{M-1} = 0$ centered at $x_\star$. -/
instance instMulActionPointedVarietySolutionDef (K : Type*) [CommRing K] (n k : ℕ) {N M : ℕ}
    (F : Fin M → MvPolynomial (Fin N) K) (xStar : Fin N → K) :
    MulAction (Equiv.Perm (Fin k))
      (PointedVarietySolution (DefRing n k K) DefRing.aug F xStar) where
  smul σ p :=
    ⟨fun a ↦ σ • p.val a,
      fun A ↦ by
        let g : DefRing n k K →ₐ[K] DefRing n k K := (DefRing.permAlgEquiv σ).toAlgHom
        change MvPolynomial.aeval (fun a ↦ g (p.val a)) (F A) = 0
        rw [← aeval_comp_algHom g p.val (F A), p.vanishes A, map_zero],
      fun a ↦ by
        change (DefRing.aug.comp (DefRing.permAlgEquiv σ).toAlgHom) (p.val a) = xStar a
        rw [aug_comp_permAlgEquiv, p.atBase a]⟩
  one_smul p := by ext a; exact one_smul (Equiv.Perm (Fin k)) (p.val a)
  mul_smul σ τ p := by ext a; exact mul_smul σ τ (p.val a)

@[simp] theorem smul_pointedVarietySolution_val {K : Type*} [CommRing K] {n k N M : ℕ}
    {F : Fin M → MvPolynomial (Fin N) K} {xStar : Fin N → K} (σ : Equiv.Perm (Fin k))
    (p : PointedVarietySolution (DefRing n k K) DefRing.aug F xStar) (a : Fin N) :
    (σ • p).val a = σ • p.val a := rfl

private theorem specMap_comp_homEquiv_eq {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
    (ψ : R →+* S)
    (f₁ : AlgebraicGeometry.Spec (CommRingCat.of R) ⟶ AlgebraicGeometry.Spec (CommRingCat.of A))
    (f₂ : AlgebraicGeometry.Spec (CommRingCat.of S) ⟶ AlgebraicGeometry.Spec (CommRingCat.of A))
    (h : f₂ = AlgebraicGeometry.Spec.map (CommRingCat.ofHom ψ) ≫ f₁) :
    AlgebraicGeometry.Spec.homEquivRingHom f₂ =
      ψ.comp (AlgebraicGeometry.Spec.homEquivRingHom f₁) := by
  apply AlgebraicGeometry.Spec.homEquivRingHom.symm.injective
  rw [AlgebraicGeometry.Spec.homEquivRingHom.symm_apply_apply f₂]
  change f₂ = AlgebraicGeometry.Spec.map
    (CommRingCat.ofHom (ψ.comp (AlgebraicGeometry.Spec.homEquivRingHom f₁)))
  rw [← specMap_ofHom_comp]
  change f₂ = AlgebraicGeometry.Spec.map (CommRingCat.ofHom ψ) ≫
    AlgebraicGeometry.Spec.homEquivRingHom.symm (AlgebraicGeometry.Spec.homEquivRingHom f₁)
  rw [AlgebraicGeometry.Spec.homEquivRingHom.symm_apply_apply f₁, h]

/-- Equivariance of the polynomial-solution correspondence under $\mathrm{S}_k$:
$\sigma(E_{p(\epsilon)}) = E_{\sigma(p(\epsilon))}$. -/
theorem pointedSchemeHomVarEquivSolution_smul {K : Type u} [CommRing K] {n k N M : ℕ}
    (F : Fin M → MvPolynomial (Fin N) K) (xStar : Fin N → K)
    (hx : ∀ A : Fin M, MvPolynomial.eval xStar (F A) = 0) (σ : Equiv.Perm (Fin k))
    (E : DefChart K n k (PointedScheme.ofPointedKAlg K (varCoordRing K N F)
      (varCoordRing.evalAug F xStar hx))) :
    pointedSchemeHomVarEquivSolution (DefRing n k K) DefRing.aug F xStar hx (σ • E) =
      σ • pointedSchemeHomVarEquivSolution (DefRing n k K) DefRing.aug F xStar hx E := by
  ext a
  have h := specMap_comp_homEquiv_eq (DefRing.permAlgEquiv σ).toRingHom E.hom (σ • E).hom rfl
  exact DFunLike.congr_fun h (AffineCoordRing.coord (Ideal.span (Set.range F)) a)

/-- Canonical pointed morphism $\mathrm{Spec}(\mathrm{Def}_{n,k}(\epsilon)) \to
\mathrm{Spec}(\mathrm{Pert}_{n,k}(\lambda))$ induced by `DefRing.symmEmbed n k K`. -/
@[expose] def defToPertSpecMap (K : Type u) [CommRing K] (n k : ℕ) :
    PointedSchemeHom (PointedScheme.ofDef K n k) (PointedScheme.ofPert K n k) where
  hom := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (DefRing.symmEmbed n k K).toRingHom)
  toBase_eq := by exact specMap_algHom_base (DefRing.symmEmbed n k K)
  point_eq := by
    change AlgebraicGeometry.Spec.map (CommRingCat.ofHom DefRing.aug.toRingHom) ≫
        AlgebraicGeometry.Spec.map (CommRingCat.ofHom (DefRing.symmEmbed n k K).toRingHom) =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom PertRing.aug.toRingHom)
    rw [specMap_ofHom_comp]
    exact specMap_ofHom_ext fun x ↦ AlgHom.congr_fun (DefRing.aug_comp_symmEmbed n k K) x

/-- Canonical embedding `PertChart K n k X → DefChart K n k X` induced by precomposing with
$\mathrm{Spec}(\mathcal{I}_S)$. -/
@[expose] def pertChartToDefChart {K : Type u} [CommRing K] {n k : ℕ} {X : PointedScheme K}
    (E : PertChart K n k X) : DefChart K n k X := (defToPertSpecMap K n k).comp E

@[simp] theorem pertChartToDefChart_hom {K : Type u} [CommRing K] {n k : ℕ} {X : PointedScheme K}
    (E : PertChart K n k X) :
    (pertChartToDefChart E).hom =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom (DefRing.symmEmbed n k K).toRingHom) ≫
        E.hom := rfl

/-- Every deformational chart in the image of `pertChartToDefChart` is $\mathrm{S}_k$-invariant. -/
theorem pertChartToDefChart_mem_fixedPoints {K : Type u} [CommRing K] {n k : ℕ}
    {X : PointedScheme K} (E : PertChart K n k X) :
    pertChartToDefChart E ∈ MulAction.fixedPoints (Equiv.Perm (Fin k)) (DefChart K n k X) := by
  intro σ; ext1
  rw [smul_defChart_hom, pertChartToDefChart_hom, ← Category.assoc, specMap_ofHom_comp]
  congr 1; exact specMap_ofHom_ext fun x ↦ DefRing.perm_symmEmbed σ x

private def fixedPointsEquivOfEquiv {G α β : Type*} [Group G] [MulAction G α] [MulAction G β]
    (e : α ≃ β) (he : ∀ (g : G) (a : α), e (g • a) = g • e a) :
    MulAction.fixedPoints G α ≃ MulAction.fixedPoints G β where
  toFun a := ⟨e a.1, fun g ↦ by rw [← he, a.2 g]⟩
  invFun b := ⟨e.symm b.1, fun g ↦ e.injective (by rw [he, e.apply_symm_apply, b.2 g])⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)

/-- Equivalence between $K$-algebra homomorphisms `A →ₐ[K] PertRing n k K` and
$\mathrm{S}_k$-invariant $K$-algebra homomorphisms `A →ₐ[K] DefRing n k K`. -/
@[expose] def algHomToFixedEquiv {K : Type u} [CommRing K] [Algebra ℚ K] (n k : ℕ) (A : Type u)
    [CommRing A] [Algebra K A] :
    (A →ₐ[K] PertRing n k K) ≃
      { ψ : A →ₐ[K] DefRing n k K // ∀ (σ : Equiv.Perm (Fin k)) (a : A), σ • ψ a = ψ a } where
  toFun φ := ⟨(DefRing.symmEmbed n k K).comp φ, fun σ a ↦ DefRing.perm_symmEmbed σ (φ a)⟩
  invFun ψ :=
    let φInv : A →ₐ[K] MulAction.fixedPoints (Equiv.Perm (Fin k)) (DefRing n k K) :=
      { toFun := fun a ↦ ⟨ψ.1 a, fun σ ↦ ψ.2 σ a⟩
        map_one' := Subtype.ext (map_one ψ.1)
        map_mul' := fun a b ↦ Subtype.ext (map_mul ψ.1 a b)
        map_zero' := Subtype.ext (map_zero ψ.1)
        map_add' := fun a b ↦ Subtype.ext (map_add ψ.1 a b)
        commutes' := fun r ↦ Subtype.ext (ψ.1.commutes r) }
    (DefRing.pertEquivInvariants n k K).symm.toAlgHom.comp φInv
  left_inv φ := AlgHom.ext fun a ↦ by
    apply DefRing.symmEmbed_injective n k K; rw [← DefRing.pertEquivInvariants_apply]
    exact congrArg Subtype.val ((DefRing.pertEquivInvariants n k K).apply_symm_apply _)
  right_inv ψ := Subtype.ext (AlgHom.ext fun a ↦ by
    change DefRing.symmEmbed n k K ((DefRing.pertEquivInvariants n k K).symm ⟨ψ.1 a, _⟩) = ψ.1 a
    rw [← DefRing.pertEquivInvariants_apply]
    exact congrArg Subtype.val ((DefRing.pertEquivInvariants n k K).apply_symm_apply _))

/-- Pointed equivalence between augmentation-preserving $K$-algebra homomorphisms into
`PertRing n k K` and $\mathrm{S}_k$-invariant augmentation-preserving homomorphisms into
`DefRing n k K`. -/
@[expose] def pointedAlgHomToFixedEquiv {K : Type u} [CommRing K] [Algebra ℚ K] (n k : ℕ)
    (A : Type u) [CommRing A] [Algebra K A] (augA : A →ₐ[K] K) :
    { φ : A →ₐ[K] PertRing n k K // PertRing.aug.comp φ = augA } ≃
      { ψ : A →ₐ[K] DefRing n k K //
        DefRing.aug.comp ψ = augA ∧ ∀ (σ : Equiv.Perm (Fin k)) (a : A), σ • ψ a = ψ a } where
  toFun φ :=
    ⟨(DefRing.symmEmbed n k K).comp φ.1,
      ⟨by rw [← AlgHom.comp_assoc, DefRing.aug_comp_symmEmbed, φ.2],
       fun σ a ↦ DefRing.perm_symmEmbed σ (φ.1 a)⟩⟩
  invFun ψ :=
    let φ := (algHomToFixedEquiv n k A).symm ⟨ψ.1, ψ.2.2⟩
    ⟨φ, AlgHom.ext fun a ↦ by
      have hsymm : DefRing.symmEmbed n k K (φ a) = ψ.1 a :=
        AlgHom.congr_fun (congrArg Subtype.val
          ((algHomToFixedEquiv n k A).apply_symm_apply ⟨ψ.1, ψ.2.2⟩)) a
      have haug : PertRing.aug (φ a) = DefRing.aug (DefRing.symmEmbed n k K (φ a)) :=
        (AlgHom.congr_fun (DefRing.aug_comp_symmEmbed n k K) (φ a)).symm
      change PertRing.aug (φ a) = augA a; rw [haug, hsymm]; exact AlgHom.congr_fun ψ.2.1 a⟩
  left_inv φ := Subtype.ext ((algHomToFixedEquiv n k A).symm_apply_apply φ.1)
  right_inv ψ := Subtype.ext (AlgHom.ext fun a ↦ by
    change DefRing.symmEmbed n k K ((DefRing.pertEquivInvariants n k K).symm ⟨ψ.1 a, _⟩) = ψ.1 a
    rw [← DefRing.pertEquivInvariants_apply]
    exact congrArg Subtype.val ((DefRing.pertEquivInvariants n k K).apply_symm_apply _))

/-- Equivalence between perturbative charts and $\mathrm{S}_k$-invariant deformational charts
for any pointed affine scheme $X = \mathrm{Spec}(A)$ over a commutative $\mathbb{Q}$-algebra
$K$. -/
@[expose] def pertChartEquivInvDefChartAffine {K : Type u} [CommRing K] [Algebra ℚ K] (n k : ℕ)
    (A : Type u) [CommRing A] [Algebra K A] (augA : A →ₐ[K] K) :
    PertChart K n k (PointedScheme.ofPointedKAlg K A augA) ≃
      MulAction.fixedPoints (Equiv.Perm (Fin k))
        (DefChart K n k (PointedScheme.ofPointedKAlg K A augA)) where
  toFun E := ⟨pertChartToDefChart E, pertChartToDefChart_mem_fixedPoints E⟩
  invFun E' :=
    let eP := pointedSchemeHomEquivAlgHom (PertRing n k K) PertRing.aug A augA
    let eD := pointedSchemeHomEquivAlgHom (DefRing n k K) DefRing.aug A augA
    let ψ := eD E'.1
    have hinv : ∀ (σ : Equiv.Perm (Fin k)) (a : A), σ • ψ.1 a = ψ.1 a := by
      intro σ a
      exact DFunLike.congr_fun (specMap_comp_homEquiv_eq (DefRing.permAlgEquiv σ).toRingHom
        E'.1.hom E'.1.hom (congrArg PointedSchemeHom.hom (E'.2 σ)).symm).symm a
    eP.symm ((pointedAlgHomToFixedEquiv n k A augA).symm ⟨ψ.1, ψ.2, hinv⟩)
  left_inv E := by
    let eP := pointedSchemeHomEquivAlgHom (PertRing n k K) PertRing.aug A augA
    apply eP.injective; rw [eP.apply_symm_apply]
    apply (pointedAlgHomToFixedEquiv n k A augA).injective
    rw [(pointedAlgHomToFixedEquiv n k A augA).apply_symm_apply]
    have h := specMap_comp_homEquiv_eq (DefRing.symmEmbed n k K).toRingHom
      E.hom (pertChartToDefChart E).hom rfl
    exact Subtype.ext (AlgHom.ext fun a ↦ DFunLike.congr_fun h a)
  right_inv E' := by
    let eD := pointedSchemeHomEquivAlgHom (DefRing n k K) DefRing.aug A augA
    have hE' : AlgebraicGeometry.Spec.map (CommRingCat.ofHom (eD E'.1).1.toRingHom) = E'.1.hom :=
      AlgebraicGeometry.Spec.homEquivRingHom.symm_apply_apply E'.1.hom
    refine Subtype.ext (PointedSchemeHom.ext (Eq.trans ?_ hE'))
    rw [pertChartToDefChart_hom, pointedSchemeHomEquivAlgHom_symm_hom, specMap_ofHom_comp]
    exact specMap_ofHom_ext fun a ↦ AlgHom.congr_fun (congrArg Subtype.val
      ((pointedAlgHomToFixedEquiv n k A augA).apply_symm_apply _)) a

@[simp] theorem pertChartEquivInvDefChartAffine_apply {K : Type u} [CommRing K] [Algebra ℚ K]
    (n k : ℕ) (A : Type u) [CommRing A] [Algebra K A] (augA : A →ₐ[K] K)
    (E : PertChart K n k (PointedScheme.ofPointedKAlg K A augA)) :
    (pertChartEquivInvDefChartAffine n k A augA E :
      DefChart K n k (PointedScheme.ofPointedKAlg K A augA)) = pertChartToDefChart E := rfl

/-- Injectivity of `pertChartToDefChart` for any pointed affine scheme over a commutative
$\mathbb{Q}$-algebra `K`. -/
theorem pertChartToDefChart_injective_affine {K : Type u} [CommRing K] [Algebra ℚ K] (n k : ℕ)
    (A : Type u) [CommRing A] [Algebra K A] (augA : A →ₐ[K] K) :
    Function.Injective (pertChartToDefChart (K := K) (n := n) (k := k)
      (X := PointedScheme.ofPointedKAlg K A augA)) :=
  fun _ _ h ↦ (pertChartEquivInvDefChartAffine n k A augA).injective (Subtype.ext h)

private theorem local_aug_spec_closedPoint {K R : Type u} [Field K] [CommRing R] [IsLocalRing R]
    [Algebra K R] (augR : R →ₐ[K] K)
    (hker : RingHom.ker augR.toRingHom = IsLocalRing.maximalIdeal R) :
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom augR.toRingHom)
      (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint R := by
  apply PrimeSpectrum.ext
  change Ideal.comap augR.toRingHom (IsLocalRing.maximalIdeal K) = IsLocalRing.maximalIdeal R
  rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, hker]

private theorem chart_range_subset_open {K R : Type u} [Field K] [CommRing R] [IsLocalRing R]
    [Algebra K R] (augR : R →ₐ[K] K)
    (hker : RingHom.ker augR.toRingHom = IsLocalRing.maximalIdeal R) {X : PointedScheme K}
    (U : X.scheme.Opens) (hx₀ : X.point (IsLocalRing.closedPoint K) ∈ U)
    (E : PointedSchemeHom (PointedScheme.ofPointedKAlg K R augR) X) : Set.range E.hom ⊆ U := by
  have hpt : E.hom (IsLocalRing.closedPoint R) ∈ U := by
    rw [← local_aug_spec_closedPoint augR hker]
    have hcomp : E.hom ((PointedScheme.ofPointedKAlg K R augR).point
        (IsLocalRing.closedPoint K)) =
        ((PointedScheme.ofPointedKAlg K R augR).point ≫ E.hom) (IsLocalRing.closedPoint K) := rfl
    rw [hcomp, E.point_eq]; exact hx₀
  have hpre : E.hom ⁻¹ᵁ U = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem E.hom hpt
  rintro _ ⟨z, rfl⟩; exact hpre.ge trivial

/-- Injectivity of `pertChartToDefChart` for an arbitrary pointed scheme `X` over a field `K`
of characteristic zero (via an affine open neighborhood of `X.point`). -/
theorem pertChartToDefChart_injective {K : Type u} [Field K] [Algebra ℚ K] (n k : ℕ)
    (X : PointedScheme K) :
    Function.Injective (pertChartToDefChart (K := K) (n := n) (k := k) (X := X)) := by
  intro E₁ E₂ h
  obtain ⟨U, hU, hx₀, -⟩ := exists_isAffineOpen_mem_and_subset (X := X.scheme)
    (x := X.point (IsLocalRing.closedPoint K)) (U := ⊤) trivial
  have hpre₁ : E₁.hom ⁻¹ᵁ U = ⊤ := eq_top_iff.mpr fun z _ ↦
    chart_range_subset_open PertRing.aug (PertRing.ker_aug_eq_maximalIdeal n k K) U hx₀ E₁ ⟨z, rfl⟩
  have hpre₂ : E₂.hom ⁻¹ᵁ U = ⊤ := eq_top_iff.mpr fun z _ ↦
    chart_range_subset_open PertRing.aug (PertRing.ker_aug_eq_maximalIdeal n k K) U hx₀ E₂ ⟨z, rfl⟩
  ext1
  exact eq_of_SpecMap_comp_eq_of_isAffineOpen
    (CommRingCat.ofHom (DefRing.symmEmbed n k K).toRingHom)
    (DefRing.symmEmbed_injective n k K) U hU hpre₁ hpre₂ (congrArg PointedSchemeHom.hom h)

private def pointedSchemeChartTransfer {K : Type u} [CommRing K] {Z Y X : PointedScheme K}
    (ι : PointedSchemeHom Y X) (hopen : IsOpenImmersion ι.hom)
    (hsurj : ∀ E : PointedSchemeHom Z X, Set.range E.hom ⊆ Set.range ι.hom) :
    PointedSchemeHom Z Y ≃ PointedSchemeHom Z X where
  toFun E := E.comp ι
  invFun E :=
    { hom := IsOpenImmersion.lift ι.hom E.hom (hsurj E)
      toBase_eq := by
        calc Z.toBase = E.hom ≫ X.toBase := E.toBase_eq
          _ = (IsOpenImmersion.lift ι.hom E.hom (hsurj E) ≫ ι.hom) ≫ X.toBase := by
              rw [IsOpenImmersion.lift_fac]
          _ = IsOpenImmersion.lift ι.hom E.hom (hsurj E) ≫ (ι.hom ≫ X.toBase) :=
              Category.assoc _ _ _
          _ = IsOpenImmersion.lift ι.hom E.hom (hsurj E) ≫ Y.toBase := by rw [← ι.toBase_eq]
      point_eq := by
        rw [← cancel_mono ι.hom, Category.assoc, IsOpenImmersion.lift_fac, E.point_eq, ι.point_eq] }
  left_inv E := PointedSchemeHom.ext
    (IsOpenImmersion.lift_uniq ι.hom (E.comp ι).hom (hsurj (E.comp ι)) E.hom rfl).symm
  right_inv E := PointedSchemeHom.ext (IsOpenImmersion.lift_fac ι.hom E.hom (hsurj E))

private theorem pointedSchemeChartTransfer_apply {K : Type u} [CommRing K] {Z Y X : PointedScheme K}
    (ι : PointedSchemeHom Y X) (hopen : IsOpenImmersion ι.hom)
    (hsurj : ∀ E : PointedSchemeHom Z X, Set.range E.hom ⊆ Set.range ι.hom)
    (E : PointedSchemeHom Z Y) : pointedSchemeChartTransfer ι hopen hsurj E = E.comp ι := rfl

private theorem pointedSchemeChartTransfer_symm_hom {K : Type u} [CommRing K]
    {Z Y X : PointedScheme K} (ι : PointedSchemeHom Y X) (hopen : IsOpenImmersion ι.hom)
    (hsurj : ∀ E : PointedSchemeHom Z X, Set.range E.hom ⊆ Set.range ι.hom)
    (E : PointedSchemeHom Z X) :
    ((pointedSchemeChartTransfer ι hopen hsurj).symm E).hom =
      @IsOpenImmersion.lift _ _ _ ι.hom E.hom hopen (hsurj E) := rfl

private structure AffineNbhd (K : Type u) [Field K] (X : PointedScheme K) : Type (u + 1) where
  openSet : X.scheme.Opens
  isAffine : IsAffineOpen openSet
  mem : X.point (IsLocalRing.closedPoint K) ∈ openSet
  [algebra : Algebra K Γ(X.scheme, openSet)]
  aug : Γ(X.scheme, openSet) →ₐ[K] K
  toBase_eq : AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap K Γ(X.scheme, openSet))) =
    isAffine.fromSpec ≫ X.toBase
  point_eq : AlgebraicGeometry.Spec.map (CommRingCat.ofHom aug.toRingHom) ≫ isAffine.fromSpec =
    X.point

attribute [local instance] AffineNbhd.algebra

private def getAffineNbhd (K : Type u) [Field K] (X : PointedScheme K) : AffineNbhd K X :=
  let h := exists_isAffineOpen_mem_and_subset (X := X.scheme)
    (x := X.point (IsLocalRing.closedPoint K)) (U := ⊤) trivial
  let U := h.choose
  have hU : IsAffineOpen U := h.choose_spec.1
  have hx₀ : X.point (IsLocalRing.closedPoint K) ∈ U := h.choose_spec.2.1
  let toBaseU := hU.fromSpec ≫ X.toBase
  let _instAlg : Algebra K Γ(X.scheme, U) :=
    (AlgebraicGeometry.Spec.homEquivRingHom toBaseU).toAlgebra
  have htoBase : AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap K Γ(X.scheme, U))) =
      toBaseU := AlgebraicGeometry.Spec.homEquivRingHom.symm_apply_apply toBaseU
  have hrange : Set.range X.point ⊆ Set.range hU.fromSpec := by
    rintro _ ⟨q, rfl⟩; rw [Subsingleton.elim q (IsLocalRing.closedPoint K), hU.range_fromSpec]
    exact hx₀
  let pointU := IsOpenImmersion.lift hU.fromSpec X.point hrange
  let augU₀ : Γ(X.scheme, U) →+* K := AlgebraicGeometry.Spec.homEquivRingHom pointU
  have hpoint : AlgebraicGeometry.Spec.map (CommRingCat.ofHom augU₀) = pointU :=
    AlgebraicGeometry.Spec.homEquivRingHom.symm_apply_apply pointU
  have hcomm : ∀ r : K, augU₀ (algebraMap K Γ(X.scheme, U) r) = r := fun r ↦ by
    have hcomp : pointU ≫ toBaseU = 𝟙 (AlgebraicGeometry.Spec (CommRingCat.of K)) := by
      rw [← Category.assoc, IsOpenImmersion.lift_fac, X.point_toBase]
    rw [← hpoint, ← htoBase, specMap_ofHom_comp,
      ← AlgebraicGeometry.Spec.map_id, ← CommRingCat.ofHom_id, AlgebraicGeometry.Spec.map_inj]
      at hcomp
    exact DFunLike.congr_fun (commRingCat_ofHom_injective hcomp) r
  ⟨U, hU, hx₀, { augU₀ with commutes' := hcomm }, htoBase, by
    change AlgebraicGeometry.Spec.map (CommRingCat.ofHom augU₀) ≫ hU.fromSpec = X.point
    rw [hpoint, IsOpenImmersion.lift_fac]⟩

@[reducible] private def affineNbhdPointedScheme {K : Type u} [Field K] {X : PointedScheme K}
    (nb : AffineNbhd K X) : PointedScheme K :=
  PointedScheme.ofPointedKAlg K Γ(X.scheme, nb.openSet) nb.aug

@[reducible] private def affineNbhdIncl {K : Type u} [Field K] {X : PointedScheme K}
    (nb : AffineNbhd K X) : PointedSchemeHom (affineNbhdPointedScheme nb) X :=
  ⟨nb.isAffine.fromSpec, nb.toBase_eq, nb.point_eq⟩

private def pertChartEquivInvDefChartOfNbhd {K : Type u} [Field K] [Algebra ℚ K] (n k : ℕ)
    (X : PointedScheme K) (nb : AffineNbhd K X) :
    PertChart K n k X ≃ MulAction.fixedPoints (Equiv.Perm (Fin k)) (DefChart K n k X) :=
  let hopen : IsOpenImmersion (affineNbhdIncl nb).hom := nb.isAffine.isOpenImmersion_fromSpec
  let ePert : PertChart K n k (affineNbhdPointedScheme nb) ≃ PertChart K n k X :=
    pointedSchemeChartTransfer (affineNbhdIncl nb) hopen fun E ↦
      (chart_range_subset_open PertRing.aug (PertRing.ker_aug_eq_maximalIdeal n k K)
        nb.openSet nb.mem E).trans nb.isAffine.range_fromSpec.symm.subset
  let eDef : DefChart K n k (affineNbhdPointedScheme nb) ≃ DefChart K n k X :=
    pointedSchemeChartTransfer (affineNbhdIncl nb) hopen fun E ↦
      (chart_range_subset_open DefRing.aug (DefRing.ker_aug_eq_maximalIdeal n k K)
        nb.openSet nb.mem E).trans nb.isAffine.range_fromSpec.symm.subset
  let eInv : MulAction.fixedPoints (Equiv.Perm (Fin k))
        (DefChart K n k (affineNbhdPointedScheme nb)) ≃
      MulAction.fixedPoints (Equiv.Perm (Fin k)) (DefChart K n k X) :=
    fixedPointsEquivOfEquiv eDef fun _ E ↦
      PointedSchemeHom.ext (Category.assoc _ E.hom (affineNbhdIncl nb).hom)
  ePert.symm.trans ((pertChartEquivInvDefChartAffine n k Γ(X.scheme, nb.openSet) nb.aug).trans eInv)

private theorem pertChartEquivInvDefChartOfNbhd_apply {K : Type u} [Field K] [Algebra ℚ K]
    (n k : ℕ) (X : PointedScheme K) (nb : AffineNbhd K X) (E : PertChart K n k X) :
    (pertChartEquivInvDefChartOfNbhd n k X nb E : DefChart K n k X) = pertChartToDefChart E := by
  dsimp only [pertChartEquivInvDefChartOfNbhd]
  rw [Equiv.trans_apply, Equiv.trans_apply]
  change ((pointedSchemeChartTransfer (affineNbhdIncl nb) nb.isAffine.isOpenImmersion_fromSpec _
    (pertChartEquivInvDefChartAffine n k Γ(X.scheme, nb.openSet) nb.aug _))) =
    pertChartToDefChart E
  rw [pertChartEquivInvDefChartAffine_apply, pointedSchemeChartTransfer_apply]
  ext1; dsimp only [PointedSchemeHom.comp]
  rw [pertChartToDefChart_hom, pertChartToDefChart_hom, Category.assoc,
    pointedSchemeChartTransfer_symm_hom]
  congr 1; exact @IsOpenImmersion.lift_fac _ _ _ (affineNbhdIncl nb).hom E.hom
    nb.isAffine.isOpenImmersion_fromSpec _

/-- Equivalence between perturbative charts $\mathrm{Spec}(\mathrm{Pert}_{n,k}(\lambda)) \to X$
and $\mathrm{S}_k$-invariant deformational charts
$\mathrm{Spec}(\mathrm{Def}_{n,k}(\epsilon)) \to X$ for any pointed scheme $X$ over a field $K$
of characteristic zero, via an affine open neighborhood of the marked point $x_\star \in X$. -/
def pertChartEquivInvDefChart {K : Type u} [Field K] [Algebra ℚ K] (n k : ℕ)
    (X : PointedScheme K) :
    PertChart K n k X ≃ MulAction.fixedPoints (Equiv.Perm (Fin k)) (DefChart K n k X) :=
  pertChartEquivInvDefChartOfNbhd n k X (getAffineNbhd K X)

@[simp] theorem pertChartEquivInvDefChart_apply {K : Type u} [Field K] [Algebra ℚ K] (n k : ℕ)
    (X : PointedScheme K) (E : PertChart K n k X) :
    (pertChartEquivInvDefChart n k X E : DefChart K n k X) = pertChartToDefChart E :=
  pertChartEquivInvDefChartOfNbhd_apply n k X (getAffineNbhd K X) E

/-- Unpointed chart equivalence: for any affine scheme `Spec A` over `Spec K` (with
`[CommRing K] [Algebra ℚ K]`), unpointed morphisms `Spec (PertRing n k K) ⟶ Spec A` over `Spec K`
are in canonical bijection with $\mathrm{S}_k$-invariant unpointed morphisms
`Spec (DefRing n k K) ⟶ Spec A` over `Spec K`. -/
def unpointedPertChartEquivInvDefChart {K : Type u} [CommRing K] [Algebra ℚ K] (n k : ℕ)
    (A : Type u) [CommRing A] [Algebra K A] :
    SchemeOverHom (AlgebraicGeometry.Spec (CommRingCat.of (PertRing n k K)))
        (AlgebraicGeometry.Spec (CommRingCat.of A))
        (specBaseMap K (PertRing n k K)) (specBaseMap K A) ≃
      MulAction.fixedPoints (Equiv.Perm (Fin k))
        (SchemeOverHom (AlgebraicGeometry.Spec (CommRingCat.of (DefRing n k K)))
          (AlgebraicGeometry.Spec (CommRingCat.of A))
          (specBaseMap K (DefRing n k K)) (specBaseMap K A)) where
  toFun E :=
    ⟨{ hom := AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom (DefRing.symmEmbed n k K).toRingHom) ≫ E.hom
       toBase_eq := by
        rw [Category.assoc, ← E.toBase_eq]; exact specMap_algHom_base (DefRing.symmEmbed n k K) },
     fun σ ↦ by
      ext1; rw [smul_schemeOverDef_hom, ← Category.assoc, specMap_ofHom_comp]
      congr 1; exact specMap_ofHom_ext fun x ↦ DefRing.perm_symmEmbed σ x⟩
  invFun E' :=
    let eP := schemeOverHomSpecEquivAlgHom (K := K) (PertRing n k K) A
    let eD := schemeOverHomSpecEquivAlgHom (K := K) (DefRing n k K) A
    let ψ : A →ₐ[K] DefRing n k K := eD E'.1
    have hinv : ∀ (σ : Equiv.Perm (Fin k)) (a : A), σ • ψ a = ψ a := fun σ a ↦
      DFunLike.congr_fun (specMap_comp_homEquiv_eq (DefRing.permAlgEquiv σ).toRingHom
        E'.1.hom E'.1.hom (congrArg SchemeOverHom.hom (E'.2 σ)).symm).symm a
    eP.symm ((algHomToFixedEquiv (K := K) n k A).symm ⟨ψ, hinv⟩)
  left_inv E := by
    let eP := schemeOverHomSpecEquivAlgHom (K := K) (PertRing n k K) A
    apply eP.injective; rw [eP.apply_symm_apply]
    apply (algHomToFixedEquiv (K := K) n k A).injective
    rw [(algHomToFixedEquiv (K := K) n k A).apply_symm_apply]
    have h := specMap_comp_homEquiv_eq (DefRing.symmEmbed n k K).toRingHom E.hom
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (DefRing.symmEmbed n k K).toRingHom) ≫ E.hom)
      rfl
    exact Subtype.ext (AlgHom.ext fun a ↦ DFunLike.congr_fun h a)
  right_inv E' := by
    let eD := schemeOverHomSpecEquivAlgHom (K := K) (DefRing n k K) A
    have hE' : AlgebraicGeometry.Spec.map (CommRingCat.ofHom (eD E'.1).toRingHom) = E'.1.hom :=
      AlgebraicGeometry.Spec.homEquivRingHom.symm_apply_apply E'.1.hom
    refine Subtype.ext (SchemeOverHom.ext (Eq.trans ?_ hE'))
    dsimp only; rw [schemeOverHomSpecEquivAlgHom_symm_hom, specMap_ofHom_comp]
    exact specMap_ofHom_ext fun a ↦ AlgHom.congr_fun (congrArg Subtype.val
      ((algHomToFixedEquiv (K := K) n k A).apply_symm_apply _)) a

/-- Explicit polynomial-solution chart equivalence: pointed solutions of
$F_0 = \dots = F_{M-1} = 0$ over $\mathrm{Pert}_{n,k}(\lambda)$ centered at $x_\star$ are in
canonical bijection with $\mathrm{S}_k$-invariant pointed solutions over
$\mathrm{Def}_{n,k}(\epsilon)$ centered at $x_\star$. -/
def pointedSolutionEquivInvDef {K : Type*} [CommRing K] [Algebra ℚ K] (n k : ℕ) {N M : ℕ}
    (F : Fin M → MvPolynomial (Fin N) K) (xStar : Fin N → K) :
    PointedVarietySolution (PertRing n k K) PertRing.aug F xStar ≃
      MulAction.fixedPoints (Equiv.Perm (Fin k))
        (PointedVarietySolution (DefRing n k K) DefRing.aug F xStar) where
  toFun p :=
    ⟨⟨fun a ↦ DefRing.symmEmbed n k K (p.val a),
      fun A ↦ by
        rw [← aeval_comp_algHom (DefRing.symmEmbed n k K) p.val (F A), p.vanishes A, map_zero],
      fun a ↦ by rw [← AlgHom.comp_apply, DefRing.aug_comp_symmEmbed, p.atBase a]⟩,
     fun σ ↦ by ext a; exact DefRing.perm_symmEmbed σ (p.val a)⟩
  invFun q :=
    let p : Fin N → PertRing n k K := fun a ↦
      (DefRing.pertEquivInvariants n k K).symm ⟨q.1.val a, fun σ ↦
        congrArg (fun u ↦ u.val a) (q.2 σ)⟩
    have hp : ∀ a : Fin N, DefRing.symmEmbed n k K (p a) = q.1.val a := fun a ↦ by
      rw [← DefRing.pertEquivInvariants_apply]
      exact congrArg Subtype.val ((DefRing.pertEquivInvariants n k K).apply_symm_apply _)
    ⟨p,
      fun A ↦ by
        apply DefRing.symmEmbed_injective n k K
        rw [aeval_comp_algHom (DefRing.symmEmbed n k K) p (F A), funext hp, q.1.vanishes A,
          map_zero],
      fun a ↦ by
        have haug : PertRing.aug (p a) = DefRing.aug (DefRing.symmEmbed n k K (p a)) :=
          (AlgHom.congr_fun (DefRing.aug_comp_symmEmbed n k K) (p a)).symm
        rw [haug, hp]; exact q.1.atBase a⟩
  left_inv p := by ext a; exact (DefRing.pertEquivInvariants n k K).symm_apply_apply (p.val a)
  right_inv q := by
    ext1; ext a
    change DefRing.symmEmbed n k K ((DefRing.pertEquivInvariants n k K).symm ⟨q.1.val a, _⟩) =
      q.1.val a
    rw [← DefRing.pertEquivInvariants_apply]
    exact congrArg Subtype.val ((DefRing.pertEquivInvariants n k K).apply_symm_apply _)

/-! ### Section 5: Non-Vacuous Intended-Domain Witness (Smooth Circle over $\mathbb{R}$) -/

/-- The defining polynomial $F(x_0, x_1) = x_0^2 + x_1^2 - 1 \in \mathbb{R}[x_0, x_1]$ of the
unit circle. -/
@[expose] def circleEq : Fin 1 → MvPolynomial (Fin 2) ℝ :=
  fun _ ↦ MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1

/-- The smooth marked point $x_\star = (1, 0) \in \mathbb{R}^2$ on the unit circle. -/
@[expose] def circleBasePoint : Fin 2 → ℝ | 0 => 1 | 1 => 0

theorem circleBasePoint_mem : ∀ A : Fin 1, MvPolynomial.eval circleBasePoint (circleEq A) = 0 := by
  intro A; fin_cases A; simp [circleEq, circleBasePoint]

/-- Coordinate ring $\mathbb{R}[x_0, x_1] / (x_0^2 + x_1^2 - 1)$ of the unit circle. -/
abbrev circleCoordRing : Type := varCoordRing ℝ 2 circleEq

/-- Augmentation on `circleCoordRing` at $x_\star = (1, 0)$. -/
abbrev circleAug : circleCoordRing →ₐ[ℝ] ℝ :=
  varCoordRing.evalAug circleEq circleBasePoint circleBasePoint_mem

/-- The unit circle $X = \mathrm{Spec}(\mathbb{R}[x_0, x_1]/(x_0^2 + x_1^2 - 1))$ pointed at
$x_\star = (1, 0)$. -/
abbrev circlePointedScheme : PointedScheme ℝ :=
  PointedScheme.ofPointedKAlg ℝ circleCoordRing circleAug

/-- Concrete nontrivial 2nd-order perturbative solution
$p(\lambda) = (1 - \tfrac{1}{2}\lambda^2, \lambda)$ on the unit circle at $x_\star = (1, 0)$. -/
def circlePertSol :
    PointedVarietySolution (PertRing 1 2 ℝ) PertRing.aug circleEq circleBasePoint :=
  ⟨fun a ↦ match a with
    | 0 => 1 - algebraMap ℝ (PertRing 1 2 ℝ) (1 / 2) * (PertRing.lam 0) ^ 2
    | 1 => PertRing.lam 0,
   fun A ↦ by
      simp only [circleEq, map_sub, map_add, map_pow, map_one, MvPolynomial.aeval_X]
      let lam0 : PertRing 1 2 ℝ := PertRing.lam 0
      let half : PertRing 1 2 ℝ := algebraMap ℝ (PertRing 1 2 ℝ) (1 / 2)
      have hpow : lam0 ^ 3 = 0 := PertRing.pow_lam_eq_zero (n := 1) (k := 2) (K := ℝ) 0
      have htwo : half * 2 = 1 := by
        rw [← map_ofNat (algebraMap ℝ (PertRing 1 2 ℝ)) 2, ← map_mul]; norm_num
      calc (1 - half * lam0 ^ 2) ^ 2 + lam0 ^ 2 - 1
          = (1 - half * 2) * lam0 ^ 2 + half ^ 2 * (lam0 * lam0 ^ 3) := by ring
        _ = 0 := by rw [htwo, sub_self, zero_mul, hpow, mul_zero, mul_zero, add_zero],
   fun a ↦ by fin_cases a <;> simp [circleBasePoint, PertRing.aug_lam]⟩

/-- Concrete nontrivial 2nd-order perturbative chart
$E : \mathrm{Spec}(\mathrm{Pert}_{1,2}(\lambda)) \to X$ on the unit circle at $x_\star = (1, 0)$. -/
def circlePertChart : PertChart ℝ 1 2 circlePointedScheme :=
  (pointedSchemeHomVarEquivSolution (PertRing 1 2 ℝ) PertRing.aug circleEq
    circleBasePoint circleBasePoint_mem).symm circlePertSol

/-- The constant perturbative chart sending $\mathrm{Spec}(\mathrm{Pert}_{1,2}(\lambda))$ to
$x_\star = (1, 0)$. -/
def circleConstPertChart : PertChart ℝ 1 2 circlePointedScheme :=
  (pointedSchemeHomVarEquivSolution (PertRing 1 2 ℝ) PertRing.aug circleEq
    circleBasePoint circleBasePoint_mem).symm
    ⟨fun a ↦ algebraMap ℝ (PertRing 1 2 ℝ) (circleBasePoint a),
     fun A ↦ by
        simp only [circleEq, map_sub, map_add, map_pow, map_one, MvPolynomial.aeval_X,
          circleBasePoint]
        norm_num,
     fun a ↦ by simp⟩

/-- `circlePertChart` is genuinely nontrivial (distinct from the constant chart at $x_\star$). -/
theorem circlePertChart_ne_const : circlePertChart ≠ circleConstPertChart := by
  intro h
  have hsol := congrArg (pointedSchemeHomVarEquivSolution (PertRing 1 2 ℝ) PertRing.aug
    circleEq circleBasePoint circleBasePoint_mem) h
  simp only [circlePertChart, circleConstPertChart, Equiv.apply_symm_apply] at hsol
  have h1 : (PertRing.lam 0 : PertRing 1 2 ℝ) = 0 := by
    have hval := congrArg (fun u ↦ u.val 1) hsol
    change PertRing.lam 0 = algebraMap ℝ (PertRing 1 2 ℝ) 0 at hval; rwa [map_zero] at hval
  have hcoeff := congrArg (PertRing.coeff (Finsupp.single 0 1)) h1
  rw [PertRing.coeff_lam] at hcoeff
  have h0 : PertRing.coeff (Finsupp.single (0 : Fin 1) 1) (0 : PertRing 1 2 ℝ) = 0 := by
    simpa using PertRing.coeff_smul (n := 1) (k := 2) (Finsupp.single 0 1) (0 : ℝ) 0
  rw [h0] at hcoeff; simp at hcoeff

/-- Concrete $\mathrm{S}_2$-invariant 2nd-order deformational solution
$q(\epsilon_0, \epsilon_1) = (1 - \epsilon_0 \epsilon_1, \epsilon_0 + \epsilon_1)$ on the unit
circle at $x_\star = (1, 0)$. -/
def circleDefSol :
    PointedVarietySolution (DefRing 1 2 ℝ) DefRing.aug circleEq circleBasePoint :=
  ⟨fun a ↦ match a with
    | 0 => 1 - DefRing.eps 0 0 * DefRing.eps 1 0
    | 1 => DefRing.eps 0 0 + DefRing.eps 1 0,
   fun A ↦ by
      simp only [circleEq, map_sub, map_add, map_pow, map_one, MvPolynomial.aeval_X]
      let e0 : DefRing 1 2 ℝ := DefRing.eps 0 0
      let e1 : DefRing 1 2 ℝ := DefRing.eps 1 0
      have h0 : e0 * e0 = 0 := DefRing.eps_mul_eps 0 0 0
      have h1 : e1 * e1 = 0 := DefRing.eps_mul_eps 1 0 0
      calc (1 - e0 * e1) ^ 2 + (e0 + e1) ^ 2 - 1
          = (e0 * e0) * (e1 * e1) + (e0 * e0) + (e1 * e1) := by ring
        _ = 0 := by rw [h0, h1]; ring,
   fun a ↦ by fin_cases a <;> simp [circleBasePoint, DefRing.aug_eps]⟩

/-- Concrete $\mathrm{S}_2$-invariant 2nd-order deformational chart
$E' : \mathrm{Spec}(\mathrm{Def}_{1,2}(\epsilon)) \to X$ on the unit circle. -/
def circleDefChart : DefChart ℝ 1 2 circlePointedScheme :=
  (pointedSchemeHomVarEquivSolution (DefRing 1 2 ℝ) DefRing.aug circleEq
    circleBasePoint circleBasePoint_mem).symm circleDefSol

/-- Explicit verification of the chart equivalence on the unit circle: `pertChartEquivInvDefChart`
maps `circlePertChart` to `circleDefChart`. -/
theorem pertChartEquivInvDefChart_circlePertChart :
    (pertChartEquivInvDefChart 1 2 circlePointedScheme circlePertChart :
      DefChart ℝ 1 2 circlePointedScheme) = circleDefChart := by
  rw [pertChartEquivInvDefChart_apply]
  let eD := pointedSchemeHomVarEquivSolution (DefRing 1 2 ℝ) DefRing.aug circleEq
    circleBasePoint circleBasePoint_mem
  apply eD.injective; simp only [circleDefChart]; rw [eD.apply_symm_apply]; ext a
  have hcompat : (eD (pertChartToDefChart circlePertChart)).val a =
      DefRing.symmEmbed 1 2 ℝ (circlePertSol.val a) := by
    let eP := pointedSchemeHomVarEquivSolution (PertRing 1 2 ℝ) PertRing.aug circleEq
      circleBasePoint circleBasePoint_mem
    have heP : (eP circlePertChart).val a = circlePertSol.val a :=
      congrArg (fun u ↦ u.val a) (eP.apply_symm_apply circlePertSol)
    rw [← heP]
    have h := specMap_comp_homEquiv_eq (DefRing.symmEmbed 1 2 ℝ).toRingHom
      circlePertChart.hom (pertChartToDefChart circlePertChart).hom rfl
    exact DFunLike.congr_fun h (AffineCoordRing.coord (Ideal.span (Set.range circleEq)) a)
  rw [hcompat]; fin_cases a
  · simp only [circlePertSol, circleDefSol, map_sub, map_one, map_mul, map_pow,
      DefRing.symmEmbed_lam, Fin.sum_univ_two, Fin.isValue]
    let e0 : DefRing 1 2 ℝ := DefRing.eps 0 0
    let e1 : DefRing 1 2 ℝ := DefRing.eps 1 0
    let half : DefRing 1 2 ℝ := algebraMap ℝ (DefRing 1 2 ℝ) (1 / 2)
    have h0 : e0 * e0 = 0 := DefRing.eps_mul_eps 0 0 0
    have h1 : e1 * e1 = 0 := DefRing.eps_mul_eps 1 0 0
    have htwo : half * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℝ (DefRing 1 2 ℝ)) 2, ← map_mul]; norm_num
    rw [(DefRing.symmEmbed 1 2 ℝ).commutes (1 / 2)]
    change 1 - half * (e0 + e1) ^ 2 = 1 - e0 * e1
    calc 1 - half * (e0 + e1) ^ 2
        = 1 - half * (e0 * e0 + e1 * e1) - (half * 2) * (e0 * e1) := by ring
      _ = 1 - e0 * e1 := by rw [h0, h1, add_zero, mul_zero, sub_zero, htwo, one_mul]
  · simp [circlePertSol, circleDefSol, DefRing.symmEmbed_lam, Fin.sum_univ_two]

/-- Asymmetric 2nd-order deformational solution $q_{\mathrm{asym}}(\epsilon_0, \epsilon_1) =
(1, \epsilon_0)$ on the unit circle, demonstrating that non-symmetric deformational charts do
not arise from perturbative charts. -/
def circleAsymDefSol :
    PointedVarietySolution (DefRing 1 2 ℝ) DefRing.aug circleEq circleBasePoint :=
  ⟨fun a ↦ match a with | 0 => 1 | 1 => DefRing.eps 0 0,
   fun A ↦ by
      simp only [circleEq, map_sub, map_add, map_pow, map_one, MvPolynomial.aeval_X]
      rw [sq (DefRing.eps 0 0), DefRing.eps_mul_eps]; ring,
   fun a ↦ by fin_cases a <;> simp [circleBasePoint, DefRing.aug_eps]⟩

/-- `circleAsymDefSol` is not invariant under $\mathrm{swap}(0, 1) \in \mathrm{S}_2$, hence does
not lie in the image of `pointedSolutionEquivInvDef`. -/
theorem circleAsymDefSol_not_mem_range :
    circleAsymDefSol ∉
      Set.range (Subtype.val ∘ pointedSolutionEquivInvDef 1 2 circleEq circleBasePoint) := by
  rintro ⟨p, hp⟩
  have hfixed := (pointedSolutionEquivInvDef 1 2 circleEq circleBasePoint p).2 (Equiv.swap 0 1)
  change (pointedSolutionEquivInvDef 1 2 circleEq circleBasePoint p :
      PointedVarietySolution (DefRing 1 2 ℝ) DefRing.aug circleEq circleBasePoint) =
    circleAsymDefSol at hp
  rw [hp] at hfixed
  have h1 := congrArg (fun u ↦ u.val 1) hfixed
  simp only [smul_pointedVarietySolution_val, circleAsymDefSol, DefRing.perm_eps,
    Equiv.swap_apply_left] at h1
  have hcoeff := congrArg
    (DefRing.coeff (Function.update (fun _ : Fin 2 ↦ none) 1 (some 0))) h1
  rw [DefRing.coeff_eps, DefRing.coeff_eps, ite_eq_left rfl] at hcoeff
  have h01 : Function.update (fun _ : Fin 2 ↦ none) 1 (some (0 : Fin 1)) ≠
      Function.update (fun _ : Fin 2 ↦ none) 0 (some 0) := by
    intro h; have := congrFun h 1; simp at this
  rw [ite_eq_right h01] at hcoeff; exact one_ne_zero hcoeff

end Papers.arxiv_2504_12479
