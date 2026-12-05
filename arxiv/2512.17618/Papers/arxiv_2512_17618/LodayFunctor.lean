module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Baskov, "Isomorphic Loday functors of
   non-homeomorphic spaces", arXiv:2512.17618 (v1), https://arxiv.org/abs/2512.17618. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Limits.SurjectionQuotient
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.WithOne.Basic

/-!
# The Category of Surjections $\Omega$ and Non-Unital Loday Functors

This module formalizes the category $\Omega$ of finite sets $\langle n \rangle = \{1, \dots, n\}$
($n \in \mathbb{N}_+$) and surjective maps via `CategoryTheory.FinSetSurj.Skeleton.{0}`, together
with the Loday functor $\mathcal{L}_A : \Omega \to \mathsf{Mod}_k$ of a non-unital commutative
$k$-algebra $A$ from Baskov (*Isomorphic Loday functors of non-homeomorphic spaces*, Section 1), and
proves that on unital commutative $k$-algebras it is naturally isomorphic to the unital Loday
functor built from `lodayMap`.

## Main declarations

- `Papers.arxiv_2512_17618.SurjectionCat`: the skeletal category $\Omega$ of positive finite
  sets $\langle n \rangle \simeq \mathrm{Fin}\,n$ and surjective maps, defined as
  `CategoryTheory.FinSetSurj.Skeleton.{0}`.
- `Papers.arxiv_2512_17618.surjectionObj`, `Papers.arxiv_2512_17618.surjectionHom`: helper
  constructors for objects and surjective morphisms in `SurjectionCat`.
- `Papers.arxiv_2512_17618.nonemptyProd`: finite product over a nonempty `Finset` in a
  commutative semigroup via adjunction of a unit `WithOne`.
- `Papers.arxiv_2512_17618.nonUnitalLodayFiberProd`,
  `Papers.arxiv_2512_17618.nonUnitalLodayMultilinearMap`,
  `Papers.arxiv_2512_17618.nonUnitalLodayMap`: fiberwise multiplication and induced linear maps
  $A^{\otimes n} \to_k A^{\otimes m}$ along surjections in $\Omega$.
- `Papers.arxiv_2512_17618.lodayFunctor`: the functor $\mathcal{L}_A : \Omega \to
  \mathsf{Mod}_k$.
- `Papers.arxiv_2512_17618.lodayFiberProd`, `Papers.arxiv_2512_17618.lodayMap`,
  `Papers.arxiv_2512_17618.nonUnitalLodayFiberProd_eq_lodayFiberProd`,
  `Papers.arxiv_2512_17618.nonUnitalLodayMap_eq_lodayMap`,
  `Papers.arxiv_2512_17618.unitalLodayOmegaFunctor`,
  `Papers.arxiv_2512_17618.lodayFunctorIsoUnital`: unital fiberwise multiplication, unital Loday
  maps, and natural isomorphism between `lodayFunctor` and `unitalLodayOmegaFunctor`.

Verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17618

open CategoryTheory
open scoped TensorProduct

section SurjectionCategory

/-- The skeletal category $\Omega$ of nonempty finite sets $\langle n \rangle =
\{1, \dots, n\} \simeq \mathrm{Fin}\,n$ ($n \ge 1$) and surjective maps, realized as
`CategoryTheory.FinSetSurj.Skeleton.{0}`. -/
abbrev SurjectionCat : Type := CategoryTheory.FinSetSurj.Skeleton.{0}

/-- Canonical equivalence between the skeletal surjection category `SurjectionCat` ($\Omega$) and
`CategoryTheory.FinSetSurj.{0}`. -/
noncomputable def surjectionCatEquivFinSetSurj :
    SurjectionCat ≌ CategoryTheory.FinSetSurj.{0} :=
  CategoryTheory.FinSetSurj.Skeleton.equivalence.{0, 0}

/-- Construct the object $\langle n \rangle$ of `SurjectionCat` from `n : ℕ+`, represented by
`ULift.up (n.1 - 1)`. -/
def surjectionObj (n : ℕ+) : SurjectionCat := ULift.up (n.1 - 1)

/-- Definitional characterization of `surjectionObj`. -/
lemma surjectionObj_def (n : ℕ+) : surjectionObj n = ULift.up (n.1 - 1) := by rfl

/-- The cardinality `(surjectionObj n).down + 1` equals `n.1`. -/
@[simp]
lemma surjectionObj_down (n : ℕ+) : (surjectionObj n).down + 1 = n.1 :=
  Nat.sub_add_cancel n.pos

/-- Construct a morphism `X ⟶ Y` in `SurjectionCat` from a surjective map
`f : Fin (X.down + 1) → Fin (Y.down + 1)`. -/
def surjectionHom {X Y : SurjectionCat} (f : Fin (X.down + 1) → Fin (Y.down + 1))
    (hf : Function.Surjective f) : X ⟶ Y :=
  ULift.up ⟨f, hf⟩

/-- Definitional characterization of `surjectionHom`. -/
lemma surjectionHom_def {X Y : SurjectionCat} (f : Fin (X.down + 1) → Fin (Y.down + 1))
    (hf : Function.Surjective f) : surjectionHom f hf = ULift.up ⟨f, hf⟩ := by rfl

/-- Underlying function of `surjectionHom f hf`. -/
@[simp]
lemma surjectionHom_down_coe {X Y : SurjectionCat}
    (f : Fin (X.down + 1) → Fin (Y.down + 1)) (hf : Function.Surjective f) :
    ((surjectionHom f hf).down : Fin (X.down + 1) → Fin (Y.down + 1)) = f := by rfl

/-- Pointwise extensionality for morphisms in `SurjectionCat`. -/
@[ext]
lemma surjectionHom_ext {X Y : SurjectionCat} {f g : X ⟶ Y}
    (h : ∀ i, f.down.1 i = g.down.1 i) : f = g :=
  ULift.ext (Subtype.ext (funext h))

/-- Underlying function of the identity morphism `𝟙 X` in `SurjectionCat`. -/
@[simp]
lemma id_down_coe (X : SurjectionCat) :
    ((𝟙 X : X ⟶ X).down : Fin (X.down + 1) → Fin (X.down + 1)) = id := by rfl

/-- Underlying function of a composite morphism `σ ≫ τ` in `SurjectionCat`. -/
@[simp]
lemma comp_down_coe {X Y Z : SurjectionCat} (σ : X ⟶ Y) (τ : Y ⟶ Z) :
    ((σ ≫ τ).down : Fin (X.down + 1) → Fin (Z.down + 1)) = τ.down.1 ∘ σ.down.1 := by rfl

end SurjectionCategory

section NonemptySemigroupProd

/-- The product of values embedded in `WithOne A` over a nonempty `Finset` is never `1`. -/
lemma prod_withOne_ne_one {ι A : Type*} [CommSemigroup A] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → A) : (∏ i ∈ s, (f i : WithOne A)) ≠ 1 := by
  refine Finset.prod_induction_nonempty (fun i ↦ (f i : WithOne A)) (fun z : WithOne A ↦ z ≠ 1)
    (fun a b ha hb ↦ ?_) hs (fun _ _ ↦ WithOne.coe_ne_one)
  rcases WithOne.ne_one_iff_exists.1 ha with ⟨a', rfl⟩
  rcases WithOne.ne_one_iff_exists.1 hb with ⟨b', rfl⟩
  rw [← WithOne.coe_mul]
  exact WithOne.coe_ne_one

/-- Product of `f : ι → A` over a nonempty finite set `s : Finset ι` in a commutative semigroup
`A`. -/
def nonemptyProd {ι A : Type*} [CommSemigroup A] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → A) : A :=
  WithOne.unone (prod_withOne_ne_one hs f)

/-- Unwrapped definitional characterization of `nonemptyProd` via `WithOne`. -/
lemma nonemptyProd_def {ι A : Type*} [CommSemigroup A] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → A) :
    nonemptyProd s hs f = WithOne.unone (prod_withOne_ne_one hs f) := by rfl

/-- Embedding `nonemptyProd s hs f` into `WithOne A` yields `∏ i ∈ s, (f i : WithOne A)`. -/
@[simp]
lemma coe_nonemptyProd {ι A : Type*} [CommSemigroup A] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → A) :
    WithOne.coe (nonemptyProd s hs f) = ∏ i ∈ s, (f i : WithOne A) := by
  rw [nonemptyProd_def, WithOne.coe_unone]

/-- Product over a singleton `Finset` in a commutative semigroup equals the value at that point.
-/
@[simp]
lemma nonemptyProd_singleton {ι A : Type*} [CommSemigroup A] (a : ι) (f : ι → A)
    (hs : ({a} : Finset ι).Nonempty := Finset.singleton_nonempty a) :
    nonemptyProd {a} hs f = f a :=
  WithOne.coe_injective <| by simp

/-- Congruence for `nonemptyProd` when the underlying `Finset` and factor values agree. -/
lemma nonemptyProd_congr {ι A : Type*} [CommSemigroup A] {s t : Finset ι} (hst : s = t)
    (hs : s.Nonempty) {f g : ι → A} (hfg : ∀ x ∈ t, f x = g x) :
    nonemptyProd s hs f = nonemptyProd t (hst ▸ hs) g := by
  subst hst
  exact WithOne.coe_injective <| by
    simpa only [coe_nonemptyProd] using Finset.prod_congr rfl fun x hx ↦
      congrArg WithOne.coe (hfg x hx)

end NonemptySemigroupProd

section NonUnitalLodayConstruction

universe u v

/-- Every fiber of a surjective morphism `σ : X ⟶ Y` in `SurjectionCat` is nonempty. -/
lemma fiber_nonempty {X Y : SurjectionCat} (σ : X ⟶ Y) (j : Fin (Y.down + 1)) :
    (Finset.univ.filter fun i ↦ σ.down.1 i = j).Nonempty := by
  obtain ⟨i, hi⟩ := σ.down.2 j
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩

/-- Fiberwise multiplication along a surjection `σ : X ⟶ Y` in a commutative semigroup `A`,
sending `j : Fin (Y.down + 1)` to `∏_{i ∈ σ⁻¹(j)} a i` without requiring a multiplicative
identity in `A`. -/
def nonUnitalLodayFiberProd {A : Type*} [CommSemigroup A] {X Y : SurjectionCat}
    (σ : X ⟶ Y) (a : Fin (X.down + 1) → A) (j : Fin (Y.down + 1)) : A :=
  nonemptyProd (Finset.univ.filter fun i ↦ σ.down.1 i = j) (fiber_nonempty σ j) a

/-- Definitional characterization of `nonUnitalLodayFiberProd`. -/
lemma nonUnitalLodayFiberProd_def {A : Type*} [CommSemigroup A] {X Y : SurjectionCat}
    (σ : X ⟶ Y) (a : Fin (X.down + 1) → A) (j : Fin (Y.down + 1)) :
    nonUnitalLodayFiberProd σ a j =
      nonemptyProd (Finset.univ.filter fun i ↦ σ.down.1 i = j) (fiber_nonempty σ j) a := by rfl

private lemma coe_nonUnitalLodayFiberProd {A : Type*} [CommSemigroup A] {X Y : SurjectionCat}
    (σ : X ⟶ Y) (a : Fin (X.down + 1) → A) (j : Fin (Y.down + 1)) :
    WithOne.coe (nonUnitalLodayFiberProd σ a j) =
      ∏ i ∈ Finset.univ.filter (fun i ↦ σ.down.1 i = j), (a i : WithOne A) := by
  rw [nonUnitalLodayFiberProd_def, coe_nonemptyProd]

/-- Fiberwise product along the identity surjection returns `a`. -/
@[simp]
lemma nonUnitalLodayFiberProd_id {A : Type*} [CommSemigroup A] (X : SurjectionCat)
    (a : Fin (X.down + 1) → A) (j : Fin (X.down + 1)) :
    nonUnitalLodayFiberProd (𝟙 X) a j = a j := by
  apply WithOne.coe_injective
  rw [coe_nonUnitalLodayFiberProd, Finset.prod_filter]
  simp

/-- Fiberwise product along a composite surjection `σ ≫ τ` iterates fiberwise products. -/
lemma nonUnitalLodayFiberProd_comp {A : Type*} [CommSemigroup A] {X Y Z : SurjectionCat}
    (σ : X ⟶ Y) (τ : Y ⟶ Z) (a : Fin (X.down + 1) → A) (k : Fin (Z.down + 1)) :
    nonUnitalLodayFiberProd (σ ≫ τ) a k =
      nonUnitalLodayFiberProd τ (nonUnitalLodayFiberProd σ a) k := by
  apply WithOne.coe_injective
  simp only [coe_nonUnitalLodayFiberProd]
  symm
  rw [Finset.prod_fiberwise_eq_prod_filter (s := Finset.univ)
    (t := Finset.univ.filter fun j ↦ τ.down.1 j = k) (g := σ.down.1)
    (f := fun i ↦ (a i : WithOne A))]
  refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
  ext i
  simp

private lemma nonUnitalLodayFiberProd_update_singleton {A : Type*} [CommSemigroup A]
    {X Y : SurjectionCat} [DecidableEq (Fin (X.down + 1))] (σ : X ⟶ Y)
    (a : Fin (X.down + 1) → A) (i₀ : Fin (X.down + 1))
    (h : ¬ ((Finset.univ.filter fun i ↦ σ.down.1 i = σ.down.1 i₀).erase i₀).Nonempty)
    (w : A) :
    nonUnitalLodayFiberProd σ (Function.update a i₀ w) =
      Function.update (nonUnitalLodayFiberProd σ a) (σ.down.1 i₀) w := by
  funext j
  apply WithOne.coe_injective
  by_cases hj : j = σ.down.1 i₀
  · subst hj
    rw [Function.update_self, coe_nonUnitalLodayFiberProd]
    have hempty : (Finset.univ.filter fun i ↦ σ.down.1 i = σ.down.1 i₀).erase i₀ = ∅ :=
      Finset.not_nonempty_iff_eq_empty.1 h
    rw [← Finset.mul_prod_erase _ _
        (by simp : i₀ ∈ Finset.univ.filter fun i ↦ σ.down.1 i = σ.down.1 i₀),
      hempty, Finset.prod_empty, mul_one, Function.update_self]
  · rw [Function.update_of_ne hj, coe_nonUnitalLodayFiberProd, coe_nonUnitalLodayFiberProd]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i ≠ i₀ := fun heq ↦ hj (by subst heq; exact (Finset.mem_filter.1 hi).2.symm)
    rw [Function.update_of_ne hne]

private lemma nonUnitalLodayFiberProd_update_nonempty {A : Type*} [CommSemigroup A]
    {X Y : SurjectionCat} [DecidableEq (Fin (X.down + 1))] (σ : X ⟶ Y)
    (a : Fin (X.down + 1) → A) (i₀ : Fin (X.down + 1))
    (h : ((Finset.univ.filter fun i ↦ σ.down.1 i = σ.down.1 i₀).erase i₀).Nonempty) (w : A) :
    nonUnitalLodayFiberProd σ (Function.update a i₀ w) =
      Function.update (nonUnitalLodayFiberProd σ a) (σ.down.1 i₀)
        (w * nonemptyProd ((Finset.univ.filter fun i ↦ σ.down.1 i = σ.down.1 i₀).erase i₀)
          h a) := by
  funext j
  apply WithOne.coe_injective
  by_cases hj : j = σ.down.1 i₀
  · subst hj
    rw [Function.update_self, coe_nonUnitalLodayFiberProd, WithOne.coe_mul, coe_nonemptyProd]
    rw [← Finset.mul_prod_erase _ _
        (by simp : i₀ ∈ Finset.univ.filter fun i ↦ σ.down.1 i = σ.down.1 i₀),
      Function.update_self]
    refine congrArg ((w : WithOne A) * ·) <| Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.1 hi).1]
  · rw [Function.update_of_ne hj, coe_nonUnitalLodayFiberProd, coe_nonUnitalLodayFiberProd]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i ≠ i₀ := fun heq ↦ hj (by subst heq; exact (Finset.mem_filter.1 hi).2.symm)
    rw [Function.update_of_ne hne]

/-- The $k$-multilinear map `(Fin (X.down + 1) → A) →ₘₗ[k] ⨂[k] (_ : Fin (Y.down + 1)), A`
sending `a` to `⨂ₜ[k] j, nonUnitalLodayFiberProd σ a j`. -/
def nonUnitalLodayMultilinearMap (k : Type u) (A : Type v) [CommSemiring k]
    [NonUnitalCommSemiring A] [Module k A] [IsScalarTower k A A] {X Y : SurjectionCat}
    (σ : X ⟶ Y) :
    (Fin (X.down + 1) → A) →ₘₗ[k] (⨂[k] (_ : Fin (Y.down + 1)), A) where
  toFun a := PiTensorProduct.tprod k (nonUnitalLodayFiberProd σ a)
  map_update_add' := fun a i₀ x y ↦ by
    by_cases h : ((Finset.univ.filter fun i ↦ σ.down.1 i = σ.down.1 i₀).erase i₀).Nonempty
    · simp only [nonUnitalLodayFiberProd_update_nonempty σ a i₀ h, add_mul]
      exact (PiTensorProduct.tprod k).map_update_add _ (σ.down.1 i₀) _ _
    · simp only [nonUnitalLodayFiberProd_update_singleton σ a i₀ h]
      exact (PiTensorProduct.tprod k).map_update_add _ (σ.down.1 i₀) _ _
  map_update_smul' := fun a i₀ r x ↦ by
    by_cases h : ((Finset.univ.filter fun i ↦ σ.down.1 i = σ.down.1 i₀).erase i₀).Nonempty
    · simp only [nonUnitalLodayFiberProd_update_nonempty σ a i₀ h, smul_mul_assoc]
      exact (PiTensorProduct.tprod k).map_update_smul _ (σ.down.1 i₀) r _
    · simp only [nonUnitalLodayFiberProd_update_singleton σ a i₀ h]
      exact (PiTensorProduct.tprod k).map_update_smul _ (σ.down.1 i₀) r _

/-- Pointwise evaluation of `nonUnitalLodayMultilinearMap`. -/
@[simp]
lemma nonUnitalLodayMultilinearMap_apply (k : Type u) (A : Type v) [CommSemiring k]
    [NonUnitalCommSemiring A] [Module k A] [IsScalarTower k A A] {X Y : SurjectionCat}
    (σ : X ⟶ Y) (a : Fin (X.down + 1) → A) :
    nonUnitalLodayMultilinearMap k A σ a =
      PiTensorProduct.tprod k (nonUnitalLodayFiberProd σ a) := by rfl

/-- The linear map
$\sigma^* : A^{\otimes (X.\mathrm{down} + 1)} \to_k A^{\otimes (Y.\mathrm{down} + 1)}$
induced by a surjection $\sigma : X \longrightarrow Y$ via fiberwise multiplication. -/
noncomputable def nonUnitalLodayMap (k : Type u) (A : Type v) [CommSemiring k]
    [NonUnitalCommSemiring A] [Module k A] [IsScalarTower k A A] {X Y : SurjectionCat}
    (σ : X ⟶ Y) :
    (⨂[k] (_ : Fin (X.down + 1)), A) →ₗ[k] (⨂[k] (_ : Fin (Y.down + 1)), A) :=
  PiTensorProduct.lift (nonUnitalLodayMultilinearMap k A σ)

/-- Definitional characterization of `nonUnitalLodayMap` via `PiTensorProduct.lift`. -/
lemma nonUnitalLodayMap_def (k : Type u) (A : Type v) [CommSemiring k]
    [NonUnitalCommSemiring A] [Module k A] [IsScalarTower k A A] {X Y : SurjectionCat}
    (σ : X ⟶ Y) :
    nonUnitalLodayMap k A σ = PiTensorProduct.lift (nonUnitalLodayMultilinearMap k A σ) := by rfl

/-- Action of `nonUnitalLodayMap k A σ` on a pure tensor `PiTensorProduct.tprod k a`. -/
@[simp]
lemma nonUnitalLodayMap_tprod (k : Type u) (A : Type v) [CommSemiring k]
    [NonUnitalCommSemiring A] [Module k A] [IsScalarTower k A A] {X Y : SurjectionCat}
    (σ : X ⟶ Y) (a : Fin (X.down + 1) → A) :
    nonUnitalLodayMap k A σ (PiTensorProduct.tprod k a) =
      PiTensorProduct.tprod k (nonUnitalLodayFiberProd σ a) := by
  rw [nonUnitalLodayMap_def, PiTensorProduct.lift.tprod, nonUnitalLodayMultilinearMap_apply]

/-- `nonUnitalLodayMap` maps the identity surjection to `LinearMap.id`. -/
@[simp]
lemma nonUnitalLodayMap_id (k : Type u) (A : Type v) [CommSemiring k]
    [NonUnitalCommSemiring A] [Module k A] [IsScalarTower k A A] (X : SurjectionCat) :
    nonUnitalLodayMap k A (𝟙 X) = LinearMap.id := by
  apply PiTensorProduct.ext
  ext a
  dsimp
  rw [nonUnitalLodayMap_tprod]
  exact congrArg (PiTensorProduct.tprod k) (funext (nonUnitalLodayFiberProd_id X a))

/-- `nonUnitalLodayMap` respects composition of surjections in `Ω`. -/
lemma nonUnitalLodayMap_comp (k : Type u) (A : Type v) [CommSemiring k]
    [NonUnitalCommSemiring A] [Module k A] [IsScalarTower k A A] {X Y Z : SurjectionCat}
    (σ : X ⟶ Y) (τ : Y ⟶ Z) :
    nonUnitalLodayMap k A (σ ≫ τ) =
      nonUnitalLodayMap k A τ ∘ₗ nonUnitalLodayMap k A σ := by
  apply PiTensorProduct.ext
  ext a
  dsimp
  rw [nonUnitalLodayMap_tprod, nonUnitalLodayMap_tprod, nonUnitalLodayMap_tprod]
  exact congrArg (PiTensorProduct.tprod k) (funext (nonUnitalLodayFiberProd_comp σ τ a))

end NonUnitalLodayConstruction

section LodayFunctorSection

universe u v

/-- The Loday functor $\mathcal{L}_A : \Omega \to \mathsf{Mod}_k$ of a non-unital commutative
$k$-algebra $A$, taking `X` to $A^{\otimes (X.\mathrm{down} + 1)}$ and a surjection
`σ : X ⟶ Y` to `nonUnitalLodayMap k A σ`. -/
@[expose]
noncomputable def lodayFunctor (k : Type u) (A : Type v) [CommRing k] [NonUnitalCommRing A]
    [Module k A] [IsScalarTower k A A] : SurjectionCat ⥤ ModuleCat.{max u v} k where
  obj X := ModuleCat.of k (⨂[k] (_ : Fin (X.down + 1)), A)
  map {X Y} σ := ModuleCat.ofHom (nonUnitalLodayMap k A σ)
  map_id X := ModuleCat.hom_ext <| by
    rw [ModuleCat.hom_ofHom, ModuleCat.hom_id]
    exact nonUnitalLodayMap_id k A X
  map_comp {X Y Z} σ τ := ModuleCat.hom_ext <| by
    rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
    exact nonUnitalLodayMap_comp k A σ τ

/-- Object evaluation of `lodayFunctor k A` at `X : SurjectionCat`. -/
@[simp]
lemma lodayFunctor_obj (k : Type u) (A : Type v) [CommRing k] [NonUnitalCommRing A]
    [Module k A] [IsScalarTower k A A] (X : SurjectionCat) :
    (lodayFunctor k A).obj X = ModuleCat.of k (⨂[k] (_ : Fin (X.down + 1)), A) := by rfl

/-- Underlying $k$-linear map of `(lodayFunctor k A).map σ`. -/
@[simp]
lemma lodayFunctor_map_hom (k : Type u) (A : Type v) [CommRing k] [NonUnitalCommRing A]
    [Module k A] [IsScalarTower k A A] {X Y : SurjectionCat} (σ : X ⟶ Y) :
    ((lodayFunctor k A).map σ).hom = nonUnitalLodayMap k A σ := by rfl

/-- Action of `(lodayFunctor k A).map σ` on a pure tensor `PiTensorProduct.tprod k a`. -/
lemma lodayFunctor_map_tprod (k : Type u) (A : Type v) [CommRing k] [NonUnitalCommRing A]
    [Module k A] [IsScalarTower k A A] {X Y : SurjectionCat} (σ : X ⟶ Y)
    (a : Fin (X.down + 1) → A) :
    (lodayFunctor k A).map σ (PiTensorProduct.tprod k a) =
      PiTensorProduct.tprod k (nonUnitalLodayFiberProd σ a) := by
  exact nonUnitalLodayMap_tprod k A σ a

end LodayFunctorSection

section UpstreamComparison

universe u v

/-- Fiberwise multiplication along a map `σ : ι → κ` in a commutative monoid `A`, sending
`j : κ` to `∏_{i ∈ σ⁻¹(j)} a i`. -/
def lodayFiberProd {ι κ A : Type*} [Fintype ι] [DecidableEq κ] [CommMonoid A]
    (σ : ι → κ) (a : ι → A) (j : κ) : A :=
  ∏ i ∈ Finset.univ.filter (fun i ↦ σ i = j), a i

/-- Definitional characterization of `lodayFiberProd`. -/
lemma lodayFiberProd_def {ι κ A : Type*} [Fintype ι] [DecidableEq κ] [CommMonoid A]
    (σ : ι → κ) (a : ι → A) (j : κ) :
    lodayFiberProd σ a j = ∏ i ∈ Finset.univ.filter (fun i ↦ σ i = j), a i := by rfl

private lemma lodayFiberProd_id {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid A]
    (a : ι → A) (j : ι) : lodayFiberProd id a j = a j := by
  rw [lodayFiberProd_def, Finset.prod_filter]
  simp

private lemma lodayFiberProd_comp {ι κ μ A : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [DecidableEq μ] [CommMonoid A] (σ : ι → κ) (τ : κ → μ) (a : ι → A) (k : μ) :
    lodayFiberProd (τ ∘ σ) a k = lodayFiberProd τ (lodayFiberProd σ a) k := by
  simp only [lodayFiberProd_def]
  symm
  rw [Finset.prod_fiberwise_eq_prod_filter (s := Finset.univ)
    (t := Finset.univ.filter fun j ↦ τ j = k) (g := σ) (f := a)]
  refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
  ext i
  simp

private lemma lodayFiberProd_update {ι κ A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    [CommMonoid A] (σ : ι → κ) (a : ι → A) (i₀ : ι) (w : A) :
    lodayFiberProd σ (Function.update a i₀ w) =
      Function.update (lodayFiberProd σ a) (σ i₀)
        (w * ∏ i ∈ (Finset.univ.filter fun i ↦ σ i = σ i₀).erase i₀, a i) := by
  funext j
  by_cases hj : j = σ i₀
  · subst hj
    rw [Function.update_self, lodayFiberProd_def]
    rw [← Finset.mul_prod_erase _ _
        (by simp : i₀ ∈ Finset.univ.filter fun i ↦ σ i = σ i₀),
      Function.update_self]
    refine congrArg (w * ·) <| Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.1 hi).1]
  · rw [Function.update_of_ne hj, lodayFiberProd_def, lodayFiberProd_def]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i ≠ i₀ := fun heq ↦ hj (by subst heq; exact (Finset.mem_filter.1 hi).2.symm)
    rw [Function.update_of_ne hne]

/-- The $k$-multilinear map `(ι → A) →ₘₗ[k] ⨂[k] (_ : κ), A` sending `a` to
`⨂ₜ[k] j, lodayFiberProd σ a j` for a unital commutative $k$-algebra `A`. -/
def lodayMultilinearMap (k : Type u) (A : Type v) [CommSemiring k] [CommSemiring A]
    [Algebra k A] {ι κ : Type*} [Fintype ι] [DecidableEq κ] (σ : ι → κ) :
    (ι → A) →ₘₗ[k] (⨂[k] (_ : κ), A) where
  toFun a := PiTensorProduct.tprod k (lodayFiberProd σ a)
  map_update_add' := fun a i₀ x y ↦ by
    simp only [lodayFiberProd_update σ a i₀, add_mul]
    exact (PiTensorProduct.tprod k).map_update_add _ (σ i₀) _ _
  map_update_smul' := fun a i₀ r x ↦ by
    simp only [lodayFiberProd_update σ a i₀, smul_mul_assoc]
    exact (PiTensorProduct.tprod k).map_update_smul _ (σ i₀) r _

/-- Pointwise evaluation of `lodayMultilinearMap`. -/
@[simp]
lemma lodayMultilinearMap_apply (k : Type u) (A : Type v) [CommSemiring k] [CommSemiring A]
    [Algebra k A] {ι κ : Type*} [Fintype ι] [DecidableEq κ] (σ : ι → κ) (a : ι → A) :
    lodayMultilinearMap k A σ a = PiTensorProduct.tprod k (lodayFiberProd σ a) := by rfl

/-- The linear map $A^{\otimes \iota} \to_k A^{\otimes \kappa}$ induced by a map `σ : ι → κ` via
fiberwise multiplication in a unital commutative $k$-algebra `A`. -/
noncomputable def lodayMap (k : Type u) (A : Type v) [CommSemiring k] [CommSemiring A]
    [Algebra k A] {ι κ : Type*} [Fintype ι] [DecidableEq κ] (σ : ι → κ) :
    (⨂[k] (_ : ι), A) →ₗ[k] (⨂[k] (_ : κ), A) :=
  PiTensorProduct.lift (lodayMultilinearMap k A σ)

/-- Definitional characterization of `lodayMap` via `PiTensorProduct.lift`. -/
lemma lodayMap_def (k : Type u) (A : Type v) [CommSemiring k] [CommSemiring A]
    [Algebra k A] {ι κ : Type*} [Fintype ι] [DecidableEq κ] (σ : ι → κ) :
    lodayMap k A σ = PiTensorProduct.lift (lodayMultilinearMap k A σ) := by rfl

/-- Action of `lodayMap k A σ` on a pure tensor `PiTensorProduct.tprod k a`. -/
@[simp]
lemma lodayMap_tprod (k : Type u) (A : Type v) [CommSemiring k] [CommSemiring A]
    [Algebra k A] {ι κ : Type*} [Fintype ι] [DecidableEq κ] (σ : ι → κ) (a : ι → A) :
    lodayMap k A σ (PiTensorProduct.tprod k a) =
      PiTensorProduct.tprod k (lodayFiberProd σ a) := by
  rw [lodayMap_def, PiTensorProduct.lift.tprod, lodayMultilinearMap_apply]

/-- `lodayMap` maps the identity function to `LinearMap.id`. -/
@[simp]
lemma lodayMap_id (k : Type u) (A : Type v) [CommSemiring k] [CommSemiring A]
    [Algebra k A] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    lodayMap k A (id : ι → ι) = LinearMap.id := by
  apply PiTensorProduct.ext
  ext a
  dsimp
  rw [lodayMap_tprod]
  exact congrArg (PiTensorProduct.tprod k) (funext (lodayFiberProd_id a))

/-- `lodayMap` respects composition of maps between finite types. -/
lemma lodayMap_comp (k : Type u) (A : Type v) [CommSemiring k] [CommSemiring A]
    [Algebra k A] {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [DecidableEq μ]
    (σ : ι → κ) (τ : κ → μ) :
    lodayMap k A (τ ∘ σ) = lodayMap k A τ ∘ₗ lodayMap k A σ := by
  apply PiTensorProduct.ext
  ext a
  dsimp
  rw [lodayMap_tprod, lodayMap_tprod, lodayMap_tprod]
  exact congrArg (PiTensorProduct.tprod k) (funext (lodayFiberProd_comp σ τ a))

/-- On a unital commutative semiring `A`, `nonUnitalLodayFiberProd` agrees with unital
`lodayFiberProd`. -/
lemma nonUnitalLodayFiberProd_eq_lodayFiberProd {A : Type v} [CommSemiring A]
    {X Y : SurjectionCat} (σ : X ⟶ Y) (a : Fin (X.down + 1) → A) (j : Fin (Y.down + 1)) :
    nonUnitalLodayFiberProd σ a j = lodayFiberProd σ.down.1 a j := by
  let f : WithOne A →* A := WithOne.lift (MulHom.id A)
  calc
    nonUnitalLodayFiberProd σ a j
      = f (WithOne.coe (nonUnitalLodayFiberProd σ a j)) :=
          (WithOne.lift_coe (MulHom.id A) _).symm
    _ = f (∏ i ∈ Finset.univ.filter (fun i ↦ σ.down.1 i = j), (a i : WithOne A)) := by
        rw [coe_nonUnitalLodayFiberProd]
    _ = ∏ i ∈ Finset.univ.filter (fun i ↦ σ.down.1 i = j), f (a i : WithOne A) :=
        map_prod f _ _
    _ = lodayFiberProd σ.down.1 a j := by
        simp only [f, WithOne.lift_coe, MulHom.id_apply, lodayFiberProd_def]

/-- On a unital commutative $k$-algebra `A`, `nonUnitalLodayMap` coincides with unital
`lodayMap`. -/
theorem nonUnitalLodayMap_eq_lodayMap (k : Type u) (A : Type v) [CommSemiring k] [CommSemiring A]
    [Algebra k A] {X Y : SurjectionCat} (σ : X ⟶ Y) :
    nonUnitalLodayMap k A σ = lodayMap k A σ.down.1 := by
  apply PiTensorProduct.ext
  ext a
  dsimp
  rw [nonUnitalLodayMap_tprod, lodayMap_tprod]
  exact congrArg (PiTensorProduct.tprod k)
    (funext (nonUnitalLodayFiberProd_eq_lodayFiberProd σ a))

/-- The unital Loday functor $\Omega \to \mathsf{Mod}_k$ for a unital commutative $k$-algebra
`A`, built directly from `lodayMap`. -/
@[expose]
noncomputable def unitalLodayOmegaFunctor (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] : SurjectionCat ⥤ ModuleCat.{max u v} k where
  obj X := ModuleCat.of k (⨂[k] (_ : Fin (X.down + 1)), A)
  map {X Y} σ := ModuleCat.ofHom (lodayMap k A σ.down.1)
  map_id X := ModuleCat.hom_ext <| by
    rw [ModuleCat.hom_ofHom, ModuleCat.hom_id]
    exact lodayMap_id k A (Fin (X.down + 1))
  map_comp {X Y Z} σ τ := ModuleCat.hom_ext <| by
    rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
    exact lodayMap_comp k A σ.down.1 τ.down.1

/-- Object evaluation of `unitalLodayOmegaFunctor k A` at `X : SurjectionCat`. -/
@[simp]
lemma unitalLodayOmegaFunctor_obj (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] (X : SurjectionCat) :
    (unitalLodayOmegaFunctor k A).obj X =
      ModuleCat.of k (⨂[k] (_ : Fin (X.down + 1)), A) := by rfl

/-- Underlying $k$-linear map of `(unitalLodayOmegaFunctor k A).map σ`. -/
@[simp]
lemma unitalLodayOmegaFunctor_map_hom (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] {X Y : SurjectionCat} (σ : X ⟶ Y) :
    ((unitalLodayOmegaFunctor k A).map σ).hom = lodayMap k A σ.down.1 := by rfl

/-- Natural isomorphism identifying `lodayFunctor k A` with `unitalLodayOmegaFunctor k A` when
`A` is a unital commutative $k$-algebra. -/
noncomputable def lodayFunctorIsoUnital (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] : lodayFunctor k A ≅ unitalLodayOmegaFunctor k A :=
  NatIso.ofComponents
    (fun X ↦
      { hom := ModuleCat.ofHom (LinearMap.id : (⨂[k] (_ : Fin (X.down + 1)), A) →ₗ[k] _)
        inv := ModuleCat.ofHom (LinearMap.id : (⨂[k] (_ : Fin (X.down + 1)), A) →ₗ[k] _)
        hom_inv_id := ModuleCat.hom_ext rfl
        inv_hom_id := ModuleCat.hom_ext rfl })
    fun {X Y} σ ↦ by
      apply ModuleCat.hom_ext
      ext x
      change ((lodayFunctor k A).map σ).hom x = ((unitalLodayOmegaFunctor k A).map σ).hom x
      simp only [lodayFunctor_map_hom, unitalLodayOmegaFunctor_map_hom,
        nonUnitalLodayMap_eq_lodayMap]
      rfl

end UpstreamComparison

end Papers.arxiv_2512_17618
