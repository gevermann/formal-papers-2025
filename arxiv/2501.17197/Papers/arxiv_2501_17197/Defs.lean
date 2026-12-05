module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morton E. Harris, "A Classification of the
   Isomorphism Types of Indecomposable and Simple Modules that Refines the Green Theory in
   Finite Group Modular Representation Theory", arXiv:2501.17197 (v5),
   https://arxiv.org/abs/2501.17197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Modular.GreenCorrespondence
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Core Definitions for Field Extensions and Green Theory Classification

This module defines the representation-theoretic functors and isomorphism-type spaces used in our
formalization of Morton E. Harris, *A Classification of the Isomorphism Types of Indecomposable
and Simple Modules that Refines the Green Theory in Finite Group Modular Representation Theory*
(`arXiv:2501.17197v5`):

- Base change `repBaseChange`, scalar restriction `repRestrictScalars`, and field-automorphism
  twist `repAutTwist` on `Rep.{u} K G`, together with their adjunction and compatibility with
  retracts, subgroup restriction, and subgroup induction.
- Isomorphism-type quotients `ITI K G` (indecomposable finite-dimensional `KG`-modules) and
  `ITS K G` (simple finite-dimensional `KG`-modules).
- The prime subfield `primeSubfield Φ`, finite-subfield family `Delta Φ`, index sets
  `IΩ Φ G`, `SΩ Φ G`, `FIΩ Φ G`, `FSΩ Φ G`, the relation `Uparrow` ($\uparrow$) with
  reflexivity and transitivity, and the set `ESet W` ($\mathcal{E}(W)$).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct MonoidAlgebra

namespace Papers.arxiv_2501_17197

universe u

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-! ### Wrapper carrier for scalar restriction -/

section ResCarrier

/-- Wrapper carrier equipping an `L`-module `V` with the restricted `K`-module structure
`k • ⟨v⟩ = ⟨algebraMap K L k • v⟩` without introducing `Module K V` typeclass diamonds. -/
structure ResCarrier (K L : Type u) [Field K] [Field L] [Algebra K L] (V : Type u) : Type u where
  /-- The underlying element of `V`. -/
  val : V

namespace ResCarrier

@[ext]
theorem ext {K L : Type u} [Field K] [Field L] [Algebra K L] {V : Type u}
    {x y : ResCarrier K L V} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

section AddCommGroup
variable {K L : Type u} [Field K] [Field L] [Algebra K L] {V : Type u} [AddCommGroup V]

/-- Underlying equivalence `ResCarrier K L V ≃ V`. -/
def equivVal : ResCarrier K L V ≃ V where
  toFun := ResCarrier.val
  invFun := ResCarrier.mk
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

instance instAddCommGroup : AddCommGroup (ResCarrier K L V) :=
  equivVal.addCommGroup

@[simp]
theorem val_zero : (0 : ResCarrier K L V).val = 0 := rfl

@[simp]
theorem val_add (x y : ResCarrier K L V) : (x + y).val = x.val + y.val := rfl

@[simp]
theorem val_neg (x : ResCarrier K L V) : (-x).val = -x.val := rfl

end AddCommGroup

section Module
variable {K L : Type u} [Field K] [Field L] [Algebra K L] {V : Type u} [AddCommGroup V]
  [Module L V]

instance instModuleK : Module K (ResCarrier K L V) where
  smul k x := ⟨algebraMap K L k • x.val⟩
  one_smul x := ext (show algebraMap K L 1 • x.val = x.val by simp)
  mul_smul k₁ k₂ x := ext (show algebraMap K L (k₁ * k₂) • x.val =
    algebraMap K L k₁ • (algebraMap K L k₂ • x.val) by simp [map_mul, mul_smul])
  smul_zero k := ext (show algebraMap K L k • (0 : V) = 0 by simp)
  smul_add k x y := ext (show algebraMap K L k • (x.val + y.val) =
    algebraMap K L k • x.val + algebraMap K L k • y.val by simp [smul_add])
  add_smul k₁ k₂ x := ext (show algebraMap K L (k₁ + k₂) • x.val =
    algebraMap K L k₁ • x.val + algebraMap K L k₂ • x.val by simp [map_add, add_smul])
  zero_smul x := ext (show algebraMap K L 0 • x.val = 0 by simp)

@[simp]
theorem val_smul (k : K) (x : ResCarrier K L V) : (k • x).val = algebraMap K L k • x.val := rfl

/-- Finite-dimensionality over `K` when `[FiniteDimensional K L]` and `[Module.Finite L V]`. -/
instance instModuleFinite [FiniteDimensional K L] [Module.Finite L V] :
    Module.Finite K (ResCarrier K L V) := by
  classical
  obtain ⟨sL, hsL⟩ := ‹FiniteDimensional K L›
  obtain ⟨sV, hsV⟩ := ‹Module.Finite L V›
  let S : Finset (ResCarrier K L V) := (sL ×ˢ sV).image (fun p ↦ ⟨p.1 • p.2⟩)
  have hstep : ∀ w ∈ sV, ∀ d : L,
      (⟨d • w⟩ : ResCarrier K L V) ∈ Submodule.span K (S : Set (ResCarrier K L V)) := by
    intro w hw d
    have hd : d ∈ Submodule.span K (sL : Set L) := hsL ▸ Submodule.mem_top
    induction hd using Submodule.span_induction with
    | mem e he =>
      exact Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨(e, w), Finset.mem_product.mpr ⟨he, hw⟩, rfl⟩))
    | zero =>
      change (⟨(0 : L) • w⟩ : ResCarrier K L V) ∈ _
      rw [zero_smul]
      exact Submodule.zero_mem _
    | add d₁ d₂ _ _ h₁ h₂ =>
      change (⟨(d₁ + d₂) • w⟩ : ResCarrier K L V) ∈ _
      rw [add_smul]
      exact Submodule.add_mem _ h₁ h₂
    | smul k d _ hd' =>
      change (⟨(k • d) • w⟩ : ResCarrier K L V) ∈ _
      rw [Algebra.smul_def, mul_smul]
      exact Submodule.smul_mem _ k hd'
  have hsmul_mem : ∀ z ∈ Submodule.span K (S : Set (ResCarrier K L V)),
      ∀ b : L, (⟨b • z.val⟩ : ResCarrier K L V) ∈
        Submodule.span K (S : Set (ResCarrier K L V)) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem u hu =>
      intro b
      rw [Finset.mem_coe, Finset.mem_image] at hu
      obtain ⟨⟨c, w⟩, hcw, rfl⟩ := hu
      obtain ⟨_, hw⟩ := Finset.mem_product.mp hcw
      simpa [mul_smul] using hstep w hw (b * c)
    | zero =>
      intro b
      change (⟨b • (0 : V)⟩ : ResCarrier K L V) ∈ _
      rw [smul_zero]
      exact Submodule.zero_mem _
    | add u₁ u₂ _ _ h₁ h₂ =>
      intro b
      change (⟨b • (u₁.val + u₂.val)⟩ : ResCarrier K L V) ∈ _
      rw [smul_add]
      exact Submodule.add_mem _ (h₁ b) (h₂ b)
    | smul k u _ hu =>
      intro b
      change (⟨b • (algebraMap K L k • u.val)⟩ : ResCarrier K L V) ∈ _
      rw [smul_comm]
      exact Submodule.smul_mem _ k (hu b)
  refine ⟨S, ?_⟩
  rw [eq_top_iff]
  rintro ⟨v⟩ -
  have hv : v ∈ Submodule.span L (sV : Set V) := hsV ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx => simpa [one_smul] using hstep x hx 1
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact hsmul_mem ⟨x⟩ hx a

end Module

end ResCarrier

end ResCarrier

/-! ### Base change and scalar restriction functors on `Rep.{u} K G` -/

section BaseChangeAndRestrict

variable {K L M G : Type u} [Field K] [Field L] [Field M] [Group G]
  [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]

variable (L) in
/-- Extension of scalars `V ↦ L ⊗[K] V` as a functor `Rep.{u} K G ⥤ Rep.{u} L G`. -/
def repBaseChange : Rep.{u} K G ⥤ Rep.{u} L G where
  obj V := Rep.of (Representation.baseChange L V.ρ)
  map f := Rep.ofHom (f.hom.baseChange L)
  map_id V := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply TensorProduct.AlgebraTensorModule.ext
    intro a v
    simp
  map_comp f g := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply TensorProduct.AlgebraTensorModule.ext
    intro a v
    simp

@[simp]
theorem repBaseChange_map_tmul {V W : Rep.{u} K G} (f : V ⟶ W) (a : L) (v : V) :
    ((repBaseChange L).map f).hom (a ⊗ₜ[K] v) = a ⊗ₜ[K] f.hom v :=
  Representation.IntertwiningMap.baseChange_tmul f.hom L a v

/-- `repBaseChange L` is an additive functor. -/
instance instAdditiveRepBaseChange : (repBaseChange (K := K) (G := G) L).Additive where
  map_add {V W f g} := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change ((f + g).hom.baseChange L) x = (f.hom.baseChange L) x + (g.hom.baseChange L) x
    induction x using TensorProduct.inductionOn with
    | tmul a v =>
      simp only [Representation.IntertwiningMap.baseChange_tmul, Rep.add_hom]
      exact TensorProduct.tmul_add a (f.hom v) (g.hom v)
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy]
      abel

/-- Base change preserves finite-dimensionality over the base field. -/
instance instModuleFiniteRepBaseChange (V : Rep.{u} K G) [Module.Finite K V] :
    Module.Finite L ((repBaseChange L).obj V) :=
  inferInstanceAs (Module.Finite L (L ⊗[K] V.V))

/-- Base change preserves `Retract` (direct summands). -/
def retract_repBaseChange {V W : Rep.{u} K G} (r : Retract V W) :
    Retract ((repBaseChange L).obj V) ((repBaseChange L).obj W) :=
  r.map (repBaseChange L)

variable (K) in
/-- Helper representation restricting `U : Rep.{u} L G` to `K` on `ResCarrier K L U.V`. -/
def repRestrictScalarsObj (U : Rep.{u} L G) : Rep.{u} K G :=
  Rep.of
    { toFun := fun g ↦
        { toFun := fun (x : ResCarrier K L U.V) ↦ ⟨U.ρ g x.val⟩
          map_add' := fun x y ↦ ResCarrier.ext (map_add (U.ρ g) x.val y.val)
          map_smul' := fun k x ↦ ResCarrier.ext (by
            change U.ρ g (algebraMap K L k • x.val) = algebraMap K L k • U.ρ g x.val
            exact map_smul (U.ρ g) (algebraMap K L k) x.val) }
      map_one' := by ext ⟨u⟩; simp
      map_mul' := fun g₁ g₂ ↦ by ext ⟨u⟩; simp [map_mul] }

variable (K) in
/-- Restriction of scalars `U ↦ Res_K^L(U)` as a functor `Rep.{u} L G ⥤ Rep.{u} K G`,
carried on `ResCarrier K L U.V`. -/
def repRestrictScalars : Rep.{u} L G ⥤ Rep.{u} K G where
  obj := repRestrictScalarsObj K
  map {U W} f := Rep.ofHom (X := repRestrictScalarsObj K U) (Y := repRestrictScalarsObj K W)
    { toFun := fun (x : ResCarrier K L U.V) ↦ (⟨f.hom x.val⟩ : ResCarrier K L W.V)
      map_add' := fun x y ↦ ResCarrier.ext (map_add f.hom x.val y.val)
      map_smul' := fun k x ↦ ResCarrier.ext (by
        change f.hom (algebraMap K L k • x.val) = algebraMap K L k • f.hom x.val
        exact map_smul f.hom (algebraMap K L k) x.val)
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦
        ResCarrier.ext (congrFun (congrArg DFunLike.coe (f.hom.isIntertwining' g)) x.val) }
  map_id _ := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl))
  map_comp _ _ := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl))

@[simp]
theorem repRestrictScalars_map_val {U W : Rep.{u} L G} (f : U ⟶ W)
    (x : ResCarrier K L U.V) :
    (((repRestrictScalars K).map f).hom x).val = f.hom x.val := rfl

/-- `repRestrictScalars K` is an additive functor. -/
instance instAdditiveRepRestrictScalars : (repRestrictScalars (L := L) (G := G) K).Additive where
  map_add := by
    intros
    exact Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl))

/-- Scalar restriction preserves finite-dimensionality along finite field extensions. -/
instance instModuleFiniteRepRestrictScalars [FiniteDimensional K L] (U : Rep.{u} L G)
    [Module.Finite L U] : Module.Finite K ((repRestrictScalars K).obj U) :=
  inferInstanceAs (Module.Finite K (ResCarrier K L U.V))

/-- Scalar restriction preserves `Retract` (direct summands). -/
def retract_repRestrictScalars {U W : Rep.{u} L G} (r : Retract U W) :
    Retract ((repRestrictScalars K).obj U) ((repRestrictScalars K).obj W) :=
  r.map (repRestrictScalars K)

/-- Lifting a `K`-linear equivariant map `V ⟶ Res_K^L(U)` to an `L`-linear equivariant map
`L ⊗[K] V ⟶ U`. -/
def repBaseChangeLiftHom {V : Rep.{u} K G} {U : Rep.{u} L G}
    (f : V ⟶ (repRestrictScalars K).obj U) : (repBaseChange L).obj V ⟶ U :=
  let _ : Module K U.V := Module.compHom U.V (algebraMap K L)
  let _ : IsScalarTower K L U.V :=
    { smul_assoc := fun k a u ↦ by
        rw [Algebra.smul_def]
        change (algebraMap K L k * a) • u = algebraMap K L k • (a • u)
        rw [mul_smul] }
  let c : V.V →ₗ[K] U.V :=
    { toFun := fun v ↦ (f.hom v).val
      map_add' := fun v₁ v₂ ↦ by rw [map_add]; rfl
      map_smul' := fun k v ↦ by
        change (f.hom (k • v)).val = algebraMap K L k • (f.hom v).val
        rw [map_smul]; rfl }
  Rep.ofHom (X := (repBaseChange L).obj V) (Y := U)
    { toLinearMap := LinearMap.liftBaseChange L c
      isIntertwining' := fun g ↦ LinearMap.ext fun (x : L ⊗[K] V.V) ↦ by
        change LinearMap.liftBaseChange L c ((Representation.baseChange L V.ρ g) x) =
          U.ρ g (LinearMap.liftBaseChange L c x)
        induction x using TensorProduct.inductionOn with
        | tmul a v =>
          rw [Representation.baseChange_apply, LinearMap.baseChange_tmul,
            LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul]
          change a • (f.hom (V.ρ g v)).val = U.ρ g (a • (f.hom v).val)
          rw [map_smul]
          congr 1
          exact congrArg ResCarrier.val
            (congrFun (congrArg DFunLike.coe (f.hom.isIntertwining' g)) v)
        | add x y hx hy =>
          rw [map_add, map_add, map_add, map_add, hx, hy] }

@[simp]
theorem repBaseChangeLiftHom_tmul {V : Rep.{u} K G} {U : Rep.{u} L G}
    (f : V ⟶ (repRestrictScalars K).obj U) (a : L) (v : V) :
    (repBaseChangeLiftHom f).hom (a ⊗ₜ[K] v) = a • (f.hom v).val := by
  let _ : Module K U.V := Module.compHom U.V (algebraMap K L)
  let _ : IsScalarTower K L U.V :=
    { smul_assoc := fun k a u ↦ by
        rw [Algebra.smul_def]
        change (algebraMap K L k * a) • u = algebraMap K L k • (a • u)
        rw [mul_smul] }
  exact LinearMap.liftBaseChange_tmul (R := K) L _ a v

variable (K L) in
/-- `repBaseChange L` is left adjoint to `repRestrictScalars K`. -/
def repBaseChangeAdjunction :
    (repBaseChange (K := K) (G := G) L) ⊣ (repRestrictScalars (L := L) (G := G) K) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun V U ↦
        { toFun := fun f ↦ Rep.ofHom (X := V) (Y := (repRestrictScalars K).obj U)
            { toFun := fun v ↦ (⟨f.hom (1 ⊗ₜ[K] v)⟩ : ResCarrier K L U.V)
              map_add' := fun v₁ v₂ ↦ ResCarrier.ext (by
                change f.hom (1 ⊗ₜ[K] (v₁ + v₂)) = f.hom (1 ⊗ₜ[K] v₁) + f.hom (1 ⊗ₜ[K] v₂)
                rw [TensorProduct.tmul_add]
                exact map_add f.hom.toLinearMap (1 ⊗ₜ[K] v₁) (1 ⊗ₜ[K] v₂))
              map_smul' := fun k v ↦ ResCarrier.ext (by
                change f.hom (1 ⊗ₜ[K] (k • v)) = algebraMap K L k • f.hom (1 ⊗ₜ[K] v)
                have htmul : (1 : L) ⊗ₜ[K] (k • v) = algebraMap K L k • ((1 : L) ⊗ₜ[K] v) := by
                  calc (1 : L) ⊗ₜ[K] (k • v) = (k • (1 : L)) ⊗ₜ[K] v :=
                        (TensorProduct.smul_tmul k (1 : L) v).symm
                    _ = (algebraMap K L k • (1 : L)) ⊗ₜ[K] v := by
                        rw [Algebra.smul_def, smul_eq_mul]
                    _ = algebraMap K L k • ((1 : L) ⊗ₜ[K] v) :=
                        (TensorProduct.smul_tmul' (algebraMap K L k) (1 : L) v).symm
                rw [htmul]
                exact map_smul f.hom.toLinearMap (algebraMap K L k) (1 ⊗ₜ[K] v))
              isIntertwining' := fun g ↦ LinearMap.ext fun v ↦ ResCarrier.ext (by
                change f.hom (1 ⊗ₜ[K] V.ρ g v) = U.ρ g (f.hom (1 ⊗ₜ[K] v))
                have h := congrFun (congrArg DFunLike.coe (f.hom.isIntertwining' g)) (1 ⊗ₜ[K] v)
                change f.hom ((Representation.baseChange L V.ρ g) (1 ⊗ₜ[K] v)) =
                  U.ρ g (f.hom (1 ⊗ₜ[K] v)) at h
                rw [Representation.baseChange_apply, LinearMap.baseChange_tmul] at h
                exact h) }
          invFun := repBaseChangeLiftHom
          left_inv := fun f ↦ by
            apply Rep.hom_ext
            apply Representation.IntertwiningMap.ext
            apply LinearMap.ext
            intro (x : L ⊗[K] V.V)
            induction x using TensorProduct.inductionOn with
            | tmul a v =>
              refine (repBaseChangeLiftHom_tmul _ a v).trans ?_
              have h1 : a • ((1 : L) ⊗ₜ[K] v) = a ⊗ₜ[K] v := by
                rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
              exact (map_smul f.hom.toLinearMap a (1 ⊗ₜ[K] v)).symm.trans
                (congrArg f.hom.toLinearMap h1)
            | add x y hx hy =>
              exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans
                (map_add f.hom.toLinearMap x y).symm)
          right_inv := fun f ↦ by
            apply Rep.hom_ext
            apply Representation.IntertwiningMap.ext
            apply LinearMap.ext
            intro v
            refine ResCarrier.ext ?_
            exact (repBaseChangeLiftHom_tmul f 1 v).trans (one_smul L (f.hom v).val) }
      homEquiv_naturality_left_symm := fun {V' V U} g f ↦ by
        apply Rep.hom_ext
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro (x : L ⊗[K] V'.V)
        induction x using TensorProduct.inductionOn with
        | tmul a v =>
          change (repBaseChangeLiftHom (g ≫ f)).hom (a ⊗ₜ[K] v) =
            (repBaseChangeLiftHom f).hom (((repBaseChange L).map g).hom (a ⊗ₜ[K] v))
          rw [repBaseChangeLiftHom_tmul, repBaseChange_map_tmul, repBaseChangeLiftHom_tmul]
          rfl
        | add x y hx hy =>
          exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
      homEquiv_naturality_right := fun {V U U'} f g ↦
        Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)) }

/-- Base change along `id : K → K` is naturally isomorphic to the identity representation. -/
def repBaseChangeSelfIso (V : Rep.{u} K G) : (repBaseChange K).obj V ≅ V :=
  Rep.mkIso
    { toLinearEquiv := TensorProduct.lid K V.V
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul a v => simp [Representation.baseChange_apply, map_smul]
        | add x y hx hy =>
          simp only [LinearMap.comp_apply, map_add] at hx hy ⊢
          rw [hx, hy] }

/-- Tower isomorphism `M ⊗[L] (L ⊗[K] V) ≅ M ⊗[K] V` in `Rep.{u} M G`. -/
def repBaseChangeCompIso (V : Rep.{u} K G) :
    (repBaseChange M).obj ((repBaseChange L).obj V) ≅ (repBaseChange M).obj V :=
  Rep.mkIso
    { toLinearEquiv := TensorProduct.AlgebraTensorModule.cancelBaseChange K L M M V.V
      isIntertwining' := fun g ↦ LinearMap.ext fun (x : M ⊗[L] (L ⊗[K] V.V)) ↦ by
        change TensorProduct.AlgebraTensorModule.cancelBaseChange K L M M V.V
            ((Representation.baseChange M (Representation.baseChange L V.ρ) g) x) =
          (Representation.baseChange M V.ρ g)
            (TensorProduct.AlgebraTensorModule.cancelBaseChange K L M M V.V x)
        induction x using TensorProduct.inductionOn with
        | tmul c y =>
          induction y using TensorProduct.inductionOn with
          | tmul b v =>
            rw [Representation.baseChange_apply, LinearMap.baseChange_tmul,
              Representation.baseChange_apply, LinearMap.baseChange_tmul,
              TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
              TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
              Representation.baseChange_apply, LinearMap.baseChange_tmul]
          | add y₁ y₂ hy₁ hy₂ =>
            rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hy₁, hy₂]
        | add x₁ x₂ hx₁ hx₂ =>
          rw [map_add, map_add, map_add, map_add, hx₁, hx₂] }

/-- Base change commutes with restriction to a subgroup via `φ : H →* G`. -/
def repBaseChangeResIso {H : Type u} [Group H] (φ : H →* G) (V : Rep.{u} K G) :
    Rep.res φ ((repBaseChange L).obj V) ≅ (repBaseChange L).obj (Rep.res φ V) :=
  eqToIso (congrArg Rep.of (Representation.baseChange_comp V.ρ φ).symm)

/-- Scalar restriction commutes strictly with restriction along `φ : H →* G`. -/
def repRestrictScalarsResNatIso {H : Type u} [Group H] (φ : H →* G) :
    Rep.resFunctor.{u} (k := L) φ ⋙ repRestrictScalars (L := L) (G := H) K ≅
      repRestrictScalars (L := L) (G := G) K ⋙ Rep.resFunctor.{u} (k := K) φ :=
  NatIso.ofComponents
    (fun U ↦ Rep.mkIso
      { toLinearEquiv := LinearEquiv.refl K (ResCarrier K L U.V)
        isIntertwining' := fun _ ↦ by ext; rfl })
    (fun _ ↦ by
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      ext x
      rfl)

/-- Base change commutes with induction `Rep.ind φ` via uniqueness of left adjoints. -/
def repBaseChangeIndIso {H : Type u} [Group H] (φ : H →* G) (V : Rep.{u} K H) :
    Rep.ind φ ((repBaseChange L).obj V) ≅ (repBaseChange L).obj (Rep.ind φ V) := by
  have hadj₁ : (repBaseChange (K := K) (G := H) L ⋙ Rep.indFunctor.{u} L φ) ⊣
      (Rep.resFunctor.{u} (k := L) φ ⋙ repRestrictScalars (L := L) (G := H) K) :=
    (repBaseChangeAdjunction K L).comp (Rep.indResAdjunction L φ)
  have hadj₂ : (Rep.indFunctor.{u} K φ ⋙ repBaseChange (K := K) (G := G) L) ⊣
      (repRestrictScalars (L := L) (G := G) K ⋙ Rep.resFunctor.{u} (k := K) φ) :=
    (Rep.indResAdjunction K φ).comp (repBaseChangeAdjunction K L)
  have hadj₂' : (Rep.indFunctor.{u} K φ ⋙ repBaseChange (K := K) (G := G) L) ⊣
      (Rep.resFunctor.{u} (k := L) φ ⋙ repRestrictScalars (L := L) (G := H) K) :=
    hadj₂.ofNatIsoRight (repRestrictScalarsResNatIso (K := K) (L := L) φ).symm
  exact (hadj₁.leftAdjointUniq hadj₂').app V

end BaseChangeAndRestrict

/-! ### Field automorphism twists -/

section AutTwist

variable {K G : Type u} [Field K] [Group G]

/-- Wrapper carrier for the `σ`-twisted `K`-module structure `c • ⟨v⟩ = ⟨σ.symm c • v⟩`. -/
structure TwistCarrier (σ : K ≃+* K) (V : Type u) : Type u where
  /-- The underlying element of `V`. -/
  val : V

namespace TwistCarrier

@[ext]
theorem ext {σ : K ≃+* K} {V : Type u} {x y : TwistCarrier σ V} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

section AddCommGroup
variable {σ : K ≃+* K} {V : Type u} [AddCommGroup V]

/-- Underlying equivalence `TwistCarrier σ V ≃ V`. -/
def equivVal : TwistCarrier σ V ≃ V where
  toFun := TwistCarrier.val
  invFun := TwistCarrier.mk
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

instance instAddCommGroup : AddCommGroup (TwistCarrier σ V) :=
  equivVal.addCommGroup

@[simp]
theorem val_zero : (0 : TwistCarrier σ V).val = 0 := rfl

@[simp]
theorem val_add (x y : TwistCarrier σ V) : (x + y).val = x.val + y.val := rfl

@[simp]
theorem val_neg (x : TwistCarrier σ V) : (-x).val = -x.val := rfl

end AddCommGroup

section Module
variable {σ : K ≃+* K} {V : Type u} [AddCommGroup V] [Module K V]

instance instModule : Module K (TwistCarrier σ V) where
  smul c x := ⟨σ.symm c • x.val⟩
  one_smul x := ext (show σ.symm 1 • x.val = x.val by simp)
  mul_smul c d x := ext (show σ.symm (c * d) • x.val = σ.symm c • (σ.symm d • x.val) by
    simp [map_mul, mul_smul])
  smul_zero c := ext (show σ.symm c • (0 : V) = 0 by simp)
  smul_add c x y := ext (show σ.symm c • (x.val + y.val) =
    σ.symm c • x.val + σ.symm c • y.val by simp [smul_add])
  add_smul c d x := ext (show σ.symm (c + d) • x.val =
    σ.symm c • x.val + σ.symm d • x.val by simp [map_add, add_smul])
  zero_smul x := ext (show σ.symm 0 • x.val = 0 by simp)

@[simp]
theorem val_smul (c : K) (x : TwistCarrier σ V) : (c • x).val = σ.symm c • x.val := rfl

/-- Finite-dimensionality is preserved under field-automorphism twist. -/
instance instModuleFinite [Module.Finite K V] : Module.Finite K (TwistCarrier σ V) := by
  classical
  obtain ⟨s, hs⟩ := ‹Module.Finite K V›
  refine ⟨s.image TwistCarrier.mk, ?_⟩
  rw [eq_top_iff]
  rintro ⟨v⟩ -
  have hv : v ∈ Submodule.span K (s : Set V) := hs ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx =>
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have hsmul : (σ c) • (⟨x⟩ : TwistCarrier σ V) = ⟨c • x⟩ := ext (by simp)
    rw [← hsmul]
    exact Submodule.smul_mem _ (σ c) hx

end Module

end TwistCarrier

/-- Helper representation twisting `V : Rep.{u} K G` along `σ : K ≃+* K` on `TwistCarrier σ V.V`. -/
def repAutTwistObj (σ : K ≃+* K) (V : Rep.{u} K G) : Rep.{u} K G :=
  Rep.of
    { toFun := fun g ↦
        { toFun := fun (x : TwistCarrier σ V.V) ↦ ⟨V.ρ g x.val⟩
          map_add' := fun x y ↦ TwistCarrier.ext (map_add (V.ρ g) x.val y.val)
          map_smul' := fun c x ↦ TwistCarrier.ext (by
            change V.ρ g (σ.symm c • x.val) = σ.symm c • V.ρ g x.val
            exact map_smul (V.ρ g) (σ.symm c) x.val) }
      map_one' := by ext ⟨v⟩; simp
      map_mul' := fun g₁ g₂ ↦ by ext ⟨v⟩; simp [map_mul] }

/-- The Galois-conjugate representation `V^σ` for a field automorphism `σ : K ≃+* K`. -/
def repAutTwist (σ : K ≃+* K) : Rep.{u} K G ⥤ Rep.{u} K G where
  obj := repAutTwistObj σ
  map {V W} f := Rep.ofHom (X := repAutTwistObj σ V) (Y := repAutTwistObj σ W)
    { toFun := fun (x : TwistCarrier σ V.V) ↦ (⟨f.hom x.val⟩ : TwistCarrier σ W.V)
      map_add' := fun x y ↦ TwistCarrier.ext (map_add f.hom x.val y.val)
      map_smul' := fun c x ↦ TwistCarrier.ext (by
        change f.hom (σ.symm c • x.val) = σ.symm c • f.hom x.val
        exact map_smul f.hom (σ.symm c) x.val)
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦
        TwistCarrier.ext (congrFun (congrArg DFunLike.coe (f.hom.isIntertwining' g)) x.val) }
  map_id _ := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl))
  map_comp _ _ := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl))

/-- `repAutTwist σ` is an additive functor. -/
instance instAdditiveRepAutTwist (σ : K ≃+* K) : (repAutTwist (K := K) (G := G) σ).Additive where
  map_add := by
    intros
    exact Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl))

/-- `repAutTwist σ` preserves finite-dimensionality over `K`. -/
instance instModuleFiniteRepAutTwist (σ : K ≃+* K) (V : Rep.{u} K G) [Module.Finite K V] :
    Module.Finite K ((repAutTwist σ).obj V) :=
  inferInstanceAs (Module.Finite K (TwistCarrier σ V.V))

/-- `repAutTwist σ` is an autoequivalence of `Rep.{u} K G` with inverse `repAutTwist σ.symm`. -/
def repAutTwistEquiv (σ : K ≃+* K) : Rep.{u} K G ≌ Rep.{u} K G where
  functor := repAutTwist σ
  inverse := repAutTwist σ.symm
  unitIso := NatIso.ofComponents
    (fun V ↦ Rep.mkIso
      { toFun := fun v ↦ (⟨⟨v⟩⟩ : TwistCarrier σ.symm (TwistCarrier σ V.V))
        invFun := fun (x : TwistCarrier σ.symm (TwistCarrier σ V.V)) ↦ x.val.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun c v ↦ TwistCarrier.ext (TwistCarrier.ext (by
          change c • v = σ.symm (σ c) • v; simp))
        isIntertwining' := fun _ ↦ by ext; rfl })
    (fun _ ↦ by
      apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; ext; rfl)
  counitIso := NatIso.ofComponents
    (fun V ↦ Rep.mkIso
      { toFun := fun (x : TwistCarrier σ (TwistCarrier σ.symm V.V)) ↦ x.val.val
        invFun := fun v ↦ (⟨⟨v⟩⟩ : TwistCarrier σ (TwistCarrier σ.symm V.V))
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun c (x : TwistCarrier σ (TwistCarrier σ.symm V.V)) ↦ by
          change σ (σ.symm c) • x.val.val = c • x.val.val; simp
        isIntertwining' := fun _ ↦ by ext; rfl })
    (fun _ ↦ by
      apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; ext; rfl)
  functor_unitIso_comp := fun _ ↦ by
    apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; ext; rfl

/-- `repAutTwist σ` preserves `Indecomposable`. -/
theorem indecomposable_repAutTwist_iff (σ : K ≃+* K) (V : Rep.{u} K G) :
    Indecomposable ((repAutTwist σ).obj V) ↔ Indecomposable V := by
  have hbij₁ : Function.Bijective
      ((repAutTwistEquiv (G := G) σ).functor.map :
        (V ⟶ V) → ((repAutTwistEquiv (G := G) σ).functor.obj V ⟶
          (repAutTwistEquiv (G := G) σ).functor.obj V)) :=
    (repAutTwistEquiv (G := G) σ).fullyFaithfulFunctor.homEquiv.bijective
  have hbij₂ : Function.Bijective
      ((repAutTwistEquiv (G := G) σ).inverse.map :
        ((repAutTwistEquiv (G := G) σ).functor.obj V ⟶
          (repAutTwistEquiv (G := G) σ).functor.obj V) →
        ((repAutTwistEquiv (G := G) σ).inverse.obj ((repAutTwistEquiv (G := G) σ).functor.obj V) ⟶
          (repAutTwistEquiv (G := G) σ).inverse.obj
            ((repAutTwistEquiv (G := G) σ).functor.obj V))) :=
    (repAutTwistEquiv (G := G) σ).fullyFaithfulInverse.homEquiv.bijective
  constructor
  · intro h
    have h' : Indecomposable ((repAutTwistEquiv (G := G) σ).inverse.obj
        ((repAutTwistEquiv (G := G) σ).functor.obj V)) :=
      (repAutTwistEquiv (G := G) σ).inverse.indecomposable_obj_of_map_bijective h hbij₂
    exact h'.of_iso ((repAutTwistEquiv (G := G) σ).unitIso.app V).symm
  · intro h
    exact (repAutTwistEquiv (G := G) σ).functor.indecomposable_obj_of_map_bijective h hbij₁

/-- `repAutTwist σ` preserves `Simple`. -/
theorem simple_repAutTwist_iff (σ : K ≃+* K) (V : Rep.{u} K G) :
    Simple ((repAutTwist σ).obj V) ↔ Simple V := by
  rw [Rep.simple_iff_isIrreducible, Rep.simple_iff_isIrreducible]
  let eSub : Subrepresentation ((repAutTwist σ).obj V).ρ ≃o Subrepresentation V.ρ :=
    { toFun := fun W ↦
        { toSubmodule :=
            { carrier := { v | (⟨v⟩ : TwistCarrier σ V.V) ∈ W.toSubmodule }
              add_mem' := fun ha hb ↦ W.toSubmodule.add_mem ha hb
              zero_mem' := W.toSubmodule.zero_mem
              smul_mem' := fun c v hv ↦ by
                change (⟨c • v⟩ : TwistCarrier σ V.V) ∈ W.toSubmodule
                have hsm : (σ c) • (⟨v⟩ : TwistCarrier σ V.V) = ⟨c • v⟩ :=
                  TwistCarrier.ext (by simp)
                rw [← hsm]
                exact W.toSubmodule.smul_mem (σ c) hv }
          apply_mem_toSubmodule := fun g _ hv ↦ W.apply_mem_toSubmodule g hv }
      invFun := fun W ↦
        { toSubmodule :=
            { carrier := { x : TwistCarrier σ V.V | x.val ∈ W.toSubmodule }
              add_mem' := fun ha hb ↦ W.toSubmodule.add_mem ha hb
              zero_mem' := W.toSubmodule.zero_mem
              smul_mem' := fun c x hx ↦ W.toSubmodule.smul_mem (σ.symm c) hx }
          apply_mem_toSubmodule := fun g _ hx ↦ W.apply_mem_toSubmodule g hx }
      left_inv := fun W ↦ by ext x; rfl
      right_inv := fun W ↦ by ext v; rfl
      map_rel_iff' := fun {W₁ W₂} ↦ ⟨fun h x hx ↦ h hx, fun h v hv ↦ h hv⟩ }
  exact ⟨fun _ ↦ eSub.symm.isSimpleOrder, fun _ ↦ eSub.isSimpleOrder⟩

end AutTwist

/-! ### Isomorphism types `ITI(KG)` and `ITS(KG)` -/

section IsoTypes

variable (K G : Type u) [Field K] [Group G]

/-- Finite-dimensional indecomposable `Rep.{u} K G` modules. -/
abbrev IndecRep : Type (u + 1) :=
  { M : Rep.{u} K G // Module.Finite K M ∧ Indecomposable M }

/-- Isomorphism setoid on finite-dimensional indecomposable `Rep.{u} K G` modules. -/
def indecRepSetoid : Setoid (IndecRep K G) where
  r M N := Nonempty (M.1 ≅ N.1)
  iseqv :=
    { refl := fun M ↦ ⟨Iso.refl M.1⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁ ≪≫ e₂⟩ }

/-- `ITI(KG)`: the type of isomorphism classes of finite-dimensional indecomposable `KG`-modules. -/
def ITI : Type (u + 1) := Quotient (indecRepSetoid K G)

/-- Finite-dimensional simple `Rep.{u} K G` modules. -/
abbrev SimpleRep : Type (u + 1) :=
  { M : Rep.{u} K G // Module.Finite K M ∧ Simple M }

/-- Isomorphism setoid on finite-dimensional simple `Rep.{u} K G` modules. -/
def simpleRepSetoid : Setoid (SimpleRep K G) where
  r M N := Nonempty (M.1 ≅ N.1)
  iseqv :=
    { refl := fun M ↦ ⟨Iso.refl M.1⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁ ≪≫ e₂⟩ }

/-- `ITS(KG)`: the type of isomorphism classes of finite-dimensional simple `KG`-modules. -/
def ITS : Type (u + 1) := Quotient (simpleRepSetoid K G)

variable {K G}

/-- Construct an element of `ITI K G` from a finite-dimensional indecomposable representation. -/
def ITI.mk (M : Rep.{u} K G) [hfin : Module.Finite K M] (hind : Indecomposable M) : ITI K G :=
  Quotient.mk (indecRepSetoid K G) ⟨M, hfin, hind⟩

@[simp]
theorem ITI.mk_eq_mk_iff {M N : Rep.{u} K G} [Module.Finite K M] [Module.Finite K N]
    (hM : Indecomposable M) (hN : Indecomposable N) :
    ITI.mk M hM = ITI.mk N hN ↔ Nonempty (M ≅ N) :=
  Quotient.eq (r := indecRepSetoid K G)

/-- Representative representation of an isomorphism class `c : ITI K G`. -/
def ITI.rep (c : ITI K G) : Rep.{u} K G := (Quotient.out c).1

instance ITI.instModuleFiniteRep (c : ITI K G) : Module.Finite K c.rep :=
  (Quotient.out c).2.1

theorem ITI.indecomposable_rep (c : ITI K G) : Indecomposable c.rep :=
  (Quotient.out c).2.2

@[simp]
theorem ITI.mk_rep (c : ITI K G) : ITI.mk c.rep c.indecomposable_rep = c :=
  Quotient.out_eq c

theorem ITI.rep_iso_of_mk {M : Rep.{u} K G} [Module.Finite K M] (hM : Indecomposable M) :
    Nonempty ((ITI.mk M hM).rep ≅ M) := by
  have h : ITI.mk (ITI.mk M hM).rep (ITI.mk M hM).indecomposable_rep = ITI.mk M hM :=
    ITI.mk_rep _
  exact (ITI.mk_eq_mk_iff _ _).mp h

/-- Predicate on `ITI K G` stating that the isomorphism class is simple. -/
abbrev ITI.IsSimple (c : ITI K G) : Prop := Simple c.rep

theorem ITI.isSimple_mk_iff {M : Rep.{u} K G} [Module.Finite K M] (hM : Indecomposable M) :
    (ITI.mk M hM).IsSimple ↔ Simple M := by
  obtain ⟨e⟩ := ITI.rep_iso_of_mk hM
  exact ⟨fun h ↦ @Simple.of_iso _ _ _ _ _ h e.symm, fun h ↦ @Simple.of_iso _ _ _ _ _ h e⟩

/-- Every simple representation in `Rep.{u} K G` is indecomposable. -/
theorem indecomposable_of_simple (M : Rep.{u} K G) [Simple M] : Indecomposable M := by
  refine TauCeti.indecomposable_of_idempotent_eq_zero_or_id (Simple.not_isZero M) fun e he ↦ ?_
  by_cases h0 : e = 0
  · exact Or.inl h0
  · have : IsIso e := (isIso_iff_ne_zero e).mpr h0
    right
    calc e = inv e ≫ (e ≫ e) := by rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
      _ = inv e ≫ e := by rw [he]
      _ = 𝟙 M := IsIso.inv_hom_id e

/-- Construct an element of `ITS K G` from a finite-dimensional simple representation. -/
def ITS.mk (M : Rep.{u} K G) [hfin : Module.Finite K M] [hsim : Simple M] : ITS K G :=
  Quotient.mk (simpleRepSetoid K G) ⟨M, hfin, hsim⟩

@[simp]
theorem ITS.mk_eq_mk_iff {M N : Rep.{u} K G} [Module.Finite K M] [Module.Finite K N]
    [Simple M] [Simple N] :
    ITS.mk M = ITS.mk N ↔ Nonempty (M ≅ N) :=
  Quotient.eq (r := simpleRepSetoid K G)

/-- Representative representation of an isomorphism class `c : ITS K G`. -/
def ITS.rep (c : ITS K G) : Rep.{u} K G := (Quotient.out c).1

instance ITS.instModuleFiniteRep (c : ITS K G) : Module.Finite K c.rep :=
  (Quotient.out c).2.1

instance ITS.instSimpleRep (c : ITS K G) : Simple c.rep :=
  (Quotient.out c).2.2

@[simp]
theorem ITS.mk_rep (c : ITS K G) : ITS.mk c.rep = c :=
  Quotient.out_eq c

theorem ITS.rep_iso_of_mk {M : Rep.{u} K G} [Module.Finite K M] [Simple M] :
    Nonempty ((ITS.mk M).rep ≅ M) := by
  have h : ITS.mk (ITS.mk M).rep = ITS.mk M := ITS.mk_rep _
  exact (ITS.mk_eq_mk_iff).mp h

/-- Canonical inclusion `ITS K G ↪ ITI K G`. -/
def ITS.toITI (c : ITS K G) : ITI K G :=
  ITI.mk c.rep (indecomposable_of_simple c.rep)

@[simp]
theorem ITS.toITI_mk (M : Rep.{u} K G) [Module.Finite K M] [Simple M] :
    (ITS.mk M).toITI = ITI.mk M (indecomposable_of_simple M) := by
  rw [ITS.toITI, ITI.mk_eq_mk_iff]
  exact ITS.rep_iso_of_mk

theorem ITS.toITI_injective : Function.Injective (ITS.toITI (K := K) (G := G)) := by
  intro c₁ c₂ h
  rw [← ITS.mk_rep c₁, ← ITS.mk_rep c₂, ITS.mk_eq_mk_iff]
  rw [ITS.toITI, ITS.toITI, ITI.mk_eq_mk_iff] at h
  exact h

theorem ITS.isSimple_toITI (c : ITS K G) : c.toITI.IsSimple := by
  rw [ITS.toITI, ITI.isSimple_mk_iff]
  exact c.instSimpleRep

/-- Equivalence between `ITS K G` and `{ c : ITI K G // c.IsSimple }`. -/
def itsEquivSimpleITI : ITS K G ≃ { c : ITI K G // c.IsSimple } where
  toFun c := ⟨c.toITI, c.isSimple_toITI⟩
  invFun c := @ITS.mk K G _ _ c.1.rep c.1.instModuleFiniteRep c.2
  left_inv c := by
    dsimp only
    have ⟨e⟩ : Nonempty (c.toITI.rep ≅ c.rep) := ITI.rep_iso_of_mk _
    have h := (@ITS.mk_eq_mk_iff K G _ _ c.toITI.rep c.rep
      c.toITI.instModuleFiniteRep c.instModuleFiniteRep c.isSimple_toITI c.instSimpleRep).mpr ⟨e⟩
    exact h.trans (ITS.mk_rep c)
  right_inv c := by
    ext
    dsimp only
    have : Simple c.1.rep := c.2
    rw [ITS.toITI_mk, ITI.mk_rep]

/-- Galois twist action of `σ : K ≃+* K` on `ITI K G`. -/
def ITI.autTwist (σ : K ≃+* K) (c : ITI K G) : ITI K G :=
  ITI.mk ((repAutTwist σ).obj c.rep) ((indecomposable_repAutTwist_iff σ c.rep).mpr
    c.indecomposable_rep)

theorem ITI.autTwist_mk (σ : K ≃+* K) (M : Rep.{u} K G) [Module.Finite K M]
    (hM : Indecomposable M) :
    (ITI.mk M hM).autTwist σ =
      ITI.mk ((repAutTwist σ).obj M) ((indecomposable_repAutTwist_iff σ M).mpr hM) := by
  rw [ITI.autTwist, ITI.mk_eq_mk_iff]
  obtain ⟨e⟩ := ITI.rep_iso_of_mk hM
  exact ⟨(repAutTwist σ).mapIso e⟩

/-- `Q` is a Green vertex of `c : ITI K G`. -/
def ITI.IsGreenVertex (Q : Subgroup G) (c : ITI K G) : Prop :=
  c.rep.IsGreenVertex Q

theorem ITI.isGreenVertex_mk_iff {Q : Subgroup G} {M : Rep.{u} K G} [Module.Finite K M]
    (hM : Indecomposable M) : (ITI.mk M hM).IsGreenVertex Q ↔ M.IsGreenVertex Q := by
  obtain ⟨e⟩ := ITI.rep_iso_of_mk hM
  exact Rep.isGreenVertex_congr e

/-- `(Q, 𝒲)` is a vertex-source pair of `c : ITI K G`. -/
def ITI.IsGreenSource (Q : Subgroup G) (c : ITI K G) (𝒲 : ITI K Q) : Prop :=
  Rep.IsGreenSource Q c.rep 𝒲.rep

theorem ITI.isGreenSource_mk_iff {Q : Subgroup G} {M : Rep.{u} K G} [Module.Finite K M]
    (hM : Indecomposable M) {S : Rep.{u} K Q} [Module.Finite K S] (hS : Indecomposable S) :
    (ITI.mk M hM).IsGreenSource Q (ITI.mk S hS) ↔ Rep.IsGreenSource Q M S := by
  obtain ⟨eM⟩ := ITI.rep_iso_of_mk hM
  obtain ⟨eS⟩ := ITI.rep_iso_of_mk hS
  exact Rep.isGreenSource_congr eM eS

/-- `cG : ITI K G` and `cN : ITI K N` are Green correspondents with respect to `(Q, N)`. -/
def ITI.IsGreenCorrespondent (Q N : Subgroup G) (cG : ITI K G) (cN : ITI K N) : Prop :=
  Rep.IsGreenCorrespondent Q N cG.rep cN.rep

theorem ITI.isGreenCorrespondent_mk_iff {Q N : Subgroup G} {U : Rep.{u} K G} [Module.Finite K U]
    (hU : Indecomposable U) {W : Rep.{u} K N} [Module.Finite K W] (hW : Indecomposable W) :
    ITI.IsGreenCorrespondent Q N (ITI.mk U hU) (ITI.mk W hW) ↔
      Rep.IsGreenCorrespondent Q N U W := by
  obtain ⟨eU⟩ := ITI.rep_iso_of_mk hU
  obtain ⟨eW⟩ := ITI.rep_iso_of_mk hW
  exact Rep.isGreenCorrespondent_congr eU eW

end IsoTypes

/-! ### The ambient field `Φ`, prime subfield `F`, `I(Ω(G))`, `↑`, and `ℰ(W)` -/

section AmbientField

variable (Φ G : Type u) [Field Φ] [Group G]

/-- The unique minimal (prime) subfield `F = ⊥` of `Φ`. -/
abbrev primeSubfield : Subfield Φ := ⊥

/-- The set `Δ` of finite subfields of `Φ`. -/
def Delta : Set (Subfield Φ) := { K : Subfield Φ | Finite K }

/-- `I(Ω(G)) = {(K, V) | K ≤ Φ, V ∈ ITI(KG)}`. -/
abbrev IΩ : Type (u + 1) := Σ K : Subfield Φ, ITI K G

/-- `S(Ω(G)) = {(K, V) ∈ I(Ω(G)) | V ∈ ITS(KG)}`. -/
def SΩ : Set (IΩ Φ G) := { x : IΩ Φ G | x.2.IsSimple }

/-- `FI(Ω(G)) = {(K, V) ∈ I(Ω(G)) | K ∈ Δ}`. -/
def FIΩ : Set (IΩ Φ G) := { x : IΩ Φ G | x.1 ∈ Delta Φ }

/-- `FS(Ω(G)) = {(K, V) ∈ FI(Ω(G)) | V ∈ ITS(KG)}`. -/
def FSΩ : Set (IΩ Φ G) := { x : IΩ Φ G | x ∈ FIΩ Φ G ∧ x.2.IsSimple }

variable {Φ G}

/-- The relation `(K, V) ↑ (L, U)` on `I(Ω(G))`: `K ≤ L` and `U ∣ V ⊗_K L` in `Rep L G`. -/
def Uparrow (x y : IΩ Φ G) : Prop :=
  ∃ hKL : x.1 ≤ y.1,
    let _ : Algebra x.1 y.1 := (Subfield.inclusion hKL).toAlgebra
    Nonempty (Retract y.2.rep ((repBaseChange y.1).obj x.2.rep))

theorem uparrow_def (x y : IΩ Φ G) :
    Uparrow x y = ∃ hKL : x.1 ≤ y.1,
      let _ : Algebra x.1 y.1 := (Subfield.inclusion hKL).toAlgebra
      Nonempty (Retract y.2.rep ((repBaseChange y.1).obj x.2.rep)) := rfl

/-- `↑` is reflexive on `I(Ω(G))`. -/
theorem uparrow_refl (x : IΩ Φ G) : Uparrow x x := by
  refine ⟨le_rfl, ?_⟩
  let _ : Algebra x.1 x.1 := (Subfield.inclusion (le_rfl : x.1 ≤ x.1)).toAlgebra
  have hAlg : (Subfield.inclusion (le_rfl : x.1 ≤ x.1)).toAlgebra = Algebra.id x.1 := by
    ext r; rfl
  rw [hAlg]
  exact ⟨Retract.ofIso (repBaseChangeSelfIso x.2.rep).symm⟩

/-- `↑` is transitive on `I(Ω(G))`. -/
theorem uparrow_trans {x y z : IΩ Φ G} (hxy : Uparrow x y) (hyz : Uparrow y z) :
    Uparrow x z := by
  obtain ⟨hKL, ⟨rxy⟩⟩ := hxy
  obtain ⟨hLM, ⟨ryz⟩⟩ := hyz
  have hKM : x.1 ≤ z.1 := hKL.trans hLM
  refine ⟨hKM, ?_⟩
  let _ : Algebra x.1 y.1 := (Subfield.inclusion hKL).toAlgebra
  let _ : Algebra y.1 z.1 := (Subfield.inclusion hLM).toAlgebra
  let _ : Algebra x.1 z.1 := (Subfield.inclusion hKM).toAlgebra
  have : IsScalarTower x.1 y.1 z.1 := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ⟨ryz.trans ((retract_repBaseChange rxy).trans
    (Retract.ofIso (repBaseChangeCompIso x.2.rep)))⟩

/-- `ℰ(W) = {(K, V) ∈ FI(Ω(G)) | (F, W) ↑ (K, V)}` for `W ∈ ITI(FG)`. -/
def ESet (W : ITI (primeSubfield Φ) G) : Set (IΩ Φ G) :=
  { x : IΩ Φ G | x ∈ FIΩ Φ G ∧ Uparrow ⟨primeSubfield Φ, W⟩ x }

@[simp]
theorem mem_eSet_iff {W : ITI (primeSubfield Φ) G} {x : IΩ Φ G} :
    x ∈ ESet W ↔ x ∈ FIΩ Φ G ∧ Uparrow ⟨primeSubfield Φ, W⟩ x := Iff.rfl

end AmbientField

end

end Papers.arxiv_2501_17197
