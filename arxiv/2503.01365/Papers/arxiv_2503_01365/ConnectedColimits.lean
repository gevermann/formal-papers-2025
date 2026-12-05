module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Lachman, "Tensor Product in the
   Category of Effect Algebras", arXiv:2503.01365 (v1), https://arxiv.org/abs/2503.01365v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01365.Preliminaries
public import PaperLib.Algebra.EffectAlgebra.Colimits
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.WithTerminal.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.ConnectedComponents
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Tensor Product and Connected Colimits (Section 3 of Lachman, arXiv:2503.01365v1)

This module formalizes Section 3 ("Tensor product and connected colimits") of Dominik Lachman's
*Tensor Product in the Category of Effect Algebras* on canonical `Mathlib` and `PaperLib`
carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Declarations

* **Pointwise generalized effect algebra `[E, F]`**: characterization of orthogonality,
  pointwise orthosum, pointwise subtraction, and pointwise ordering on `Order.GEAHom E F`.
* **Internal hom intervals (`lem:intIsEA`)**: principal lower intervals `[E, G]_h` as effect
  algebras via `eaInternalHomObj` and functor `eaInternalHomUnderFunctor`.
* **Coslice adjunction (`thm:adj`)**: `eaTensorUnderFunctor E ⊣ eaInternalHomUnderFunctor E`
  together with the coslice identifications (`eq:loc0`, `eq:loc1`, `eq:splitH`) and unit/counit
  component `@[simp]` lemmas.
* **Non-preservation of binary coproducts (`ex:cop`)**: `coprodComparison` fails to be an
  isomorphism for every effect algebra with a proper interior element, and explicit cardinality
  separation for `Order.ThreeChainEA`.
* **Connected colimit characterization (`thm:conCol`)**: full characterization of diagram shapes
  whose colimits are preserved by `E ⊗ -`, together with coequalizer preservation and the
  binary coproduct pushout formula.
-/

public section

namespace Papers.arxiv_2503_01365

open Order GeneralizedEffectAlgebra CategoryTheory MonoidalCategory

universe u v w

/-! ### 1. Pointwise Generalized Effect Algebra `[E, F]` -/

section PointwiseGEAHom

/-- Pointwise orthogonality characterization in `[E, F]`: `f ⊥ g` iff `f x ⊥ g x` for all
`x : E`. -/
theorem geahom_ortho_iff_pointwise {E : Type u} {F : Type v}
    [GeneralizedEffectAlgebra E] [GeneralizedEffectAlgebra F] (f g : GEAHom E F) :
    Ortho f g ↔ ∀ x : E, Ortho (f x) (g x) :=
  GEAHom.ortho_iff

/-- Pointwise orthosum in `[E, F]`: whenever `f x ⊥ g x` for all `x : E`, `f ⊥ g` in
`GEAHom E F` and `(f ⊕ g) x = f x ⊕ g x`. -/
theorem geahom_pointwise_oadd_apply {E : Type u} {F : Type v}
    [GeneralizedEffectAlgebra E] [GeneralizedEffectAlgebra F] {f g : GEAHom E F}
    (h : ∀ x : E, Ortho (f x) (g x)) :
    Ortho f g ∧ ∀ x : E, oadd f g x = oadd (f x) (g x) :=
  ⟨GEAHom.ortho_iff.mpr h, fun x ↦ GEAHom.oadd_apply (GEAHom.ortho_iff.mpr h) x⟩

/-- Pointwise order characterization in `[E, F]`: the algebraic ordering on `GEAHom E F`
coincides with the pointwise order. -/
theorem geahom_le_iff_pointwise {E : Type u} {F : Type v}
    [GeneralizedEffectAlgebra E] [GeneralizedEffectAlgebra F] (f g : GEAHom E F) :
    f ≤ g ↔ ∀ x : E, f x ≤ g x :=
  GEAHom.le_iff

/-- Pointwise subtraction in `[E, F]`: whenever `f x ≤ g x` for all `x : E`, `f ≤ g` in
`GEAHom E F` and `(g ⊖ f) x = g x ⊖ f x`. -/
theorem geahom_pointwise_osub_apply {E : Type u} {F : Type v}
    [GeneralizedEffectAlgebra E] [GeneralizedEffectAlgebra F] {f g : GEAHom E F}
    (h : ∀ x : E, f x ≤ g x) :
    f ≤ g ∧ ∀ x : E, osub g f x = osub (g x) (f x) :=
  ⟨GEAHom.le_iff.mpr h, fun x ↦ GEAHom.osub_apply (GEAHom.le_iff.mpr h) x⟩

end PointwiseGEAHom

/-! ### 2. Internal Hom Interval Effect Algebras (`lem:intIsEA`) -/

section InternalHom

/-- For `h : Under E`, the principal lower interval `[E, h.right]_{h}` of generalized effect
algebra homomorphisms `g ≤ h` forms an effect algebra (Lemma `lem:intIsEA`). -/
@[expose] noncomputable def eaInternalHomObj (E : EffectCat.{u}) (h : Under E) :
    EffectCat.{u} :=
  EffectCat.of (Interval h.hom.hom.toGEAHom)

/-- The principal interval `[E, F]_h` in `[E, F]` carries an `EffectAlgebra` structure with
top element `h` (Lemma `lem:intIsEA`). -/
theorem ea_interval_isEffectAlgebra {E : Type u} {F : Type v}
    [EffectAlgebra E] [EffectAlgebra F] (h : GEAHom E F) :
    ((1 : Interval h) : GEAHom E F) = h :=
  Interval.coe_one

private theorem interval_val_of_eq_eaOne {E : Type u} [GeneralizedEffectAlgebra E]
    {a : E} {x : Interval a}
    (hx : x = @OfNat.ofNat (Interval a) 1 (@One.toOfNat1 _ Interval.instEffectAlgebra.toOne)) :
    (x : E) = a :=
  le_antisymm x.le_top
    (Interval.le_iff.mp (hx ▸ EffectAlgebra.le_one (⟨a, le_rfl⟩ : Interval a)))

/-- Functorial action of a morphism `u : h₁ ⟶ h₂` in `Under E` on internal hom intervals. -/
@[expose] noncomputable def eaInternalHomUnderMap {E : EffectCat.{u}} {h₁ h₂ : Under E}
    (u : h₁ ⟶ h₂) :
    eaInternalHomObj E h₁ ⟶ eaInternalHomObj E h₂ :=
  ConcreteCategory.ofHom (C := EffectCat.{u})
    (X := eaInternalHomObj E h₁) (Y := eaInternalHomObj E h₂)
    { toGEAHom :=
        { toFun x := ⟨u.right.hom.toGEAHom.comp x.val, GEAHom.le_iff.mpr fun a ↦ by
            have hle : x.val a ≤ h₁.hom a := GEAHom.le_iff.mp x.le_top a
            have hw := congrArg (fun (m : E ⟶ h₂.right) ↦ m a) (Under.w u)
            rw [EffectCat.comp_apply] at hw
            rw [GEAHom.comp_apply]
            exact hw ▸ u.right.hom.monotone hle⟩
          map_oadd?_some' {x y s} hxy := by
            have hxy' : oadd? x.val y.val = some s.val := Interval.oadd?_eq_some_iff.mp hxy
            rcases GEAHom.oadd?_eq_some_iff_forall.mp hxy' with ⟨hortho, hadd⟩
            refine Interval.oadd?_eq_some_iff.mpr (GEAHom.oadd?_eq_some_iff_forall.mpr ?_)
            refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
            · dsimp only
              rw [GEAHom.comp_apply, GEAHom.comp_apply]
              exact u.right.hom.map_ortho (hortho a)
            · dsimp only
              rw [GEAHom.comp_apply, GEAHom.comp_apply, GEAHom.comp_apply, hadd a,
                EffectAlgebraHom.toGEAHom_apply, EffectAlgebraHom.toGEAHom_apply,
                EffectAlgebraHom.toGEAHom_apply]
              exact u.right.hom.map_oadd (hortho a) }
      map_one' := by
        apply Interval.ext; apply GEAHom.ext; intro a
        have h11 :
            ((@OfNat.ofNat (Interval h₁.hom.hom.toGEAHom) 1
              (@One.toOfNat1 _ Interval.instEffectAlgebra.toOne) : Interval _) :
              GEAHom E h₁.right) = h₁.hom.hom.toGEAHom :=
          interval_val_of_eq_eaOne rfl
        have h21 :
            ((@OfNat.ofNat (Interval h₂.hom.hom.toGEAHom) 1
              (@One.toOfNat1 _ Interval.instEffectAlgebra.toOne) : Interval _) :
              GEAHom E h₂.right) = h₂.hom.hom.toGEAHom :=
          interval_val_of_eq_eaOne rfl
        change (GEAHom.comp u.right.hom.toGEAHom
          (@OfNat.ofNat (Interval h₁.hom.hom.toGEAHom) 1
            (@One.toOfNat1 _ Interval.instEffectAlgebra.toOne) : Interval _).val) a =
          (@OfNat.ofNat (Interval h₂.hom.hom.toGEAHom) 1
            (@One.toOfNat1 _ Interval.instEffectAlgebra.toOne) : Interval _).val a
        rw [GEAHom.comp_apply, h11, h21]
        have hw := congrArg (fun (m : E ⟶ h₂.right) ↦ m a) (Under.w u)
        rw [EffectCat.comp_apply] at hw
        exact hw }

private theorem eaInternalHomUnderMap_apply_val {E : EffectCat.{u}} {h₁ h₂ : Under E}
    (u : h₁ ⟶ h₂) (x : eaInternalHomObj E h₁) (a : E) :
    Interval.val (eaInternalHomUnderMap u x) a = u.right (Interval.val x a) :=
  GEAHom.comp_apply u.right.hom.toGEAHom _ a

/-- Right-adjoint functor `[E, -]_- : Under E ⥤ EffectCat.{u}` sending `h : E ⟶ G` to the
interval effect algebra `[E, G]_h`. -/
@[expose] noncomputable def eaInternalHomUnderFunctor (E : EffectCat.{u}) :
    Under E ⥤ EffectCat.{u} where
  obj h := eaInternalHomObj E h
  map u := eaInternalHomUnderMap u
  map_id h := by
    apply EffectCat.ext; intro x; apply Interval.ext; apply GEAHom.ext; intro a
    have hL : Interval.val (eaInternalHomUnderMap (𝟙 h) x) a = Interval.val x a :=
      (eaInternalHomUnderMap_apply_val (𝟙 h) x a).trans
        (EffectCat.id_apply h.right (Interval.val x a))
    have hR : Interval.val ((𝟙 (eaInternalHomObj E h)) x) a = Interval.val x a :=
      congrArg (fun (y : eaInternalHomObj E h) ↦ Interval.val y a)
        (EffectCat.id_apply (eaInternalHomObj E h) x)
    exact hL.trans hR.symm
  map_comp f g := by
    apply EffectCat.ext; intro x; apply Interval.ext; apply GEAHom.ext; intro a
    have hL : Interval.val (eaInternalHomUnderMap (f ≫ g) x) a =
        g.right (f.right (Interval.val x a)) :=
      (eaInternalHomUnderMap_apply_val (f ≫ g) x a).trans
        (EffectCat.comp_apply f.right g.right (Interval.val x a))
    have hR1 : Interval.val ((eaInternalHomUnderMap f ≫ eaInternalHomUnderMap g) x) a =
        Interval.val (eaInternalHomUnderMap g (eaInternalHomUnderMap f x)) a :=
      congrArg (fun (y : eaInternalHomObj E _) ↦ Interval.val y a)
        (EffectCat.comp_apply (eaInternalHomUnderMap f) (eaInternalHomUnderMap g) x)
    have hR2 : Interval.val (eaInternalHomUnderMap g (eaInternalHomUnderMap f x)) a =
        g.right (f.right (Interval.val x a)) :=
      (eaInternalHomUnderMap_apply_val g (eaInternalHomUnderMap f x) a).trans
        (congrArg g.right (eaInternalHomUnderMap_apply_val f x a))
    exact hL.trans (hR1.trans hR2).symm

theorem eaInternalHomUnderFunctor_obj (E : EffectCat.{u}) (h : Under E) :
    (eaInternalHomUnderFunctor E).obj h = eaInternalHomObj E h := rfl

@[simp, grind =]
theorem eaInternalHomUnderFunctor_map_apply_val {E : EffectCat.{u}} {h₁ h₂ : Under E}
    (u : h₁ ⟶ h₂) (x : (eaInternalHomUnderFunctor E).obj h₁) (a : E) :
    Interval.val ((eaInternalHomUnderFunctor E).map u x) a = u.right (Interval.val x a) :=
  eaInternalHomUnderMap_apply_val u x a

end InternalHom

/-! ### 3. Coslice Lifting of `E ⊗ -` (`eq:loc0`, `eq:loc1`, `eq:splitH`) -/

section TensorUnder

/-- Lift of `E ⊗ -` into the coslice category `Under E` sending `F` to `ι_{E, F} : E ⟶ E ⊗ F`
(eq. `eq:loc1`). -/
@[expose] noncomputable def eaTensorUnderFunctor (E : EffectCat.{u}) :
    EffectCat.{u} ⥤ Under E where
  obj F := Under.mk (eaIota E F)
  map f := Under.homMk (E ◁ f)
    (semiCocartesianIota_natural_right ea_tensorUnit_isInitial.{u} E f)
  map_id F := by ext1; exact MonoidalCategory.whiskerLeft_id E F
  map_comp f g := by ext1; exact MonoidalCategory.whiskerLeft_comp E f g

theorem eaTensorUnderFunctor_obj (E F : EffectCat.{u}) :
    (eaTensorUnderFunctor E).obj F = Under.mk (eaIota E F) := rfl

@[simp]
theorem eaTensorUnderFunctor_map (E : EffectCat.{u}) {F₁ F₂ : EffectCat.{u}} (f : F₁ ⟶ F₂) :
    (eaTensorUnderFunctor E).map f =
      Under.homMk (E ◁ f)
        (semiCocartesianIota_natural_right ea_tensorUnit_isInitial.{u} E f) :=
  rfl

/-- Splitting of `E ⊗ -` through the coslice category `Under E` (eq. `eq:splitH`):
`eaTensorUnderFunctor E ⋙ Under.forget E = eaTensorLeftFunctor E`. -/
theorem eaTensorUnderFunctor_eq_split (E : EffectCat.{u}) :
    eaTensorUnderFunctor E ⋙ Under.forget E = eaTensorLeftFunctor E := rfl

/-- Compatibility of `eaTensorUnderFunctor E` with `Under.post (E ⊗ -)` via the initial-unit
equivalence `EffectCat ≃ Under (𝟙_ EffectCat)` and `ρ_ E⁻¹` (eq. `eq:loc0`). -/
noncomputable def eaTensorUnderFunctor_iso_post (E : EffectCat.{u}) :
    (Under.equivalenceOfIsInitial ea_tensorUnit_isInitial.{u}).inverse ⋙
        Under.post (eaTensorLeftFunctor E) ⋙ Under.map (ρ_ E).inv ≅
      eaTensorUnderFunctor E :=
  NatIso.ofComponents
    (fun F ↦ Under.isoMk (Iso.refl (E ⊗ F)) (by
      change ((ρ_ E).inv ≫ (E ◁ ea_tensorUnit_isInitial.{u}.to F)) ≫ 𝟙 (E ⊗ F) =
        eaIota E F
      rw [Category.comp_id, eaIota_def, semiCocartesianIota_def]))
    (fun {F₁ F₂} f ↦ by
      ext1
      change (E ◁ f) ≫ 𝟙 (E ⊗ F₂) = 𝟙 (E ⊗ F₁) ≫ (E ◁ f)
      rw [Category.comp_id, Category.id_comp])

end TensorUnder

/-! ### 4. Coslice Adjunction `E ⊗ - ⊣ [E, -]_-` (`thm:adj`) -/

section AdjunctionSection

private noncomputable def homEquivToFun (E F : EffectCat.{u}) (h : Under E)
    (f : (eaTensorUnderFunctor E).obj F ⟶ h) :
    F ⟶ (eaInternalHomUnderFunctor E).obj h :=
  let β := EATensor.homEquivBihom E F h.right f.right.hom
  ConcreteCategory.ofHom (C := EffectCat.{u})
    (X := F) (Y := (eaInternalHomUnderFunctor E).obj h)
    { toGEAHom :=
        { toFun b := ⟨β.toGEAHomRight b, GEAHom.le_iff.mpr fun a ↦ by
            rw [EABihom.toGEAHomRight_apply, EffectAlgebraHom.toGEAHom_apply]
            have hle : β a b ≤ β a 1 := β.monotone_right a (EffectAlgebra.le_one b)
            have hw := congrArg (fun (m : E ⟶ h.right) ↦ m a) (Under.w f)
            rw [EffectCat.comp_apply] at hw
            change f.right (eaIota E F a) = h.hom a at hw
            rw [eaIota_apply] at hw
            have h1 : β a 1 = h.hom a :=
              (EATensor.homEquivBihom_apply f.right.hom a 1).trans hw
            exact h1 ▸ hle⟩
          map_oadd?_some' {b₁ b₂ s} hbs := by
            refine Interval.oadd?_eq_some_iff.mpr (GEAHom.oadd?_eq_some_iff_forall.mpr ?_)
            refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
            · change Ortho (β.toGEAHomRight b₁ a) (β.toGEAHomRight b₂ a)
              rw [EABihom.toGEAHomRight_apply, EABihom.toGEAHomRight_apply]
              exact (oadd?_eq_some_iff.mp (β.map_oadd?_right' a hbs)).1
            · change β.toGEAHomRight s a =
                oadd (β.toGEAHomRight b₁ a) (β.toGEAHomRight b₂ a)
              rw [EABihom.toGEAHomRight_apply, EABihom.toGEAHomRight_apply,
                EABihom.toGEAHomRight_apply]
              exact (oadd?_eq_some_iff.mp (β.map_oadd?_right' a hbs)).2.symm }
      map_one' := by
        apply Interval.ext; apply GEAHom.ext; intro a
        have h11 :
            ((@OfNat.ofNat (Interval h.hom.hom.toGEAHom) 1
              (@One.toOfNat1 _ Interval.instEffectAlgebra.toOne) : Interval _) :
              GEAHom E h.right) = h.hom.hom.toGEAHom :=
          interval_val_of_eq_eaOne rfl
        change β.toGEAHomRight 1 a = ((@OfNat.ofNat (Interval h.hom.hom.toGEAHom) 1
            (@One.toOfNat1 _ Interval.instEffectAlgebra.toOne) : Interval _) :
            GEAHom E h.right) a
        rw [EABihom.toGEAHomRight_apply, h11]
        have hw := congrArg (fun (m : E ⟶ h.right) ↦ m a) (Under.w f)
        rw [EffectCat.comp_apply] at hw
        change f.right (eaIota E F a) = h.hom a at hw
        rw [eaIota_apply] at hw
        exact (EATensor.homEquivBihom_apply f.right.hom a 1).trans hw }

private noncomputable def homEquivInvFun (E F : EffectCat.{u}) (h : Under E)
    (g : F ⟶ (eaInternalHomUnderFunctor E).obj h) :
    (eaTensorUnderFunctor E).obj F ⟶ h :=
  let gI (b : F) : Interval h.hom.hom.toGEAHom := g b
  let β : EABihom E F h.right :=
    { toFun a b := (gI b : GEAHom E h.right) a
      map_oadd?_left' {_ _ _} b ha := (gI b : GEAHom E h.right).map_oadd?_eq_some ha
      map_oadd?_right' a {_ _ _} hb := by
        have h1 := g.hom.map_oadd?_eq_some hb
        have h2 := Interval.oadd?_eq_some_iff.mp h1
        have h3 := GEAHom.oadd?_eq_some_iff_forall.mp h2
        exact oadd?_eq_some_iff.mpr ⟨h3.1 a, (h3.2 a).symm⟩
      map_one_one' := by
        have hg1Val : (gI 1 : GEAHom E h.right) = h.hom.hom.toGEAHom :=
          interval_val_of_eq_eaOne g.hom.map_one
        change (gI 1 : GEAHom E h.right) 1 = 1
        rw [hg1Val]
        exact h.hom.hom.map_one }
  Under.homMk
    (ConcreteCategory.ofHom (C := EffectCat.{u}) (X := E ⊗ F) (Y := h.right)
      ((EATensor.homEquivBihom E F h.right).symm β))
    (by
      apply EffectCat.ext; intro a
      change (eaIota E F ≫ ConcreteCategory.ofHom (C := EffectCat.{u})
        (X := E ⊗ F) (Y := h.right)
        ((EATensor.homEquivBihom E F h.right).symm β)) a = h.hom a
      rw [EffectCat.comp_apply, eaIota_apply]
      change ((EATensor.homEquivBihom E F h.right).symm β) (EATensor.tmul a 1) = h.hom a
      rw [EATensor.homEquivBihom_symm_apply, EATensor.lift_tmul]
      have hg1Val : (gI 1 : GEAHom E h.right) = h.hom.hom.toGEAHom :=
        interval_val_of_eq_eaOne g.hom.map_one
      change (gI 1 : GEAHom E h.right) a = h.hom a
      rw [hg1Val]
      rfl)

private noncomputable def adjHomEquiv (E F : EffectCat.{u}) (h : Under E) :
    ((eaTensorUnderFunctor E).obj F ⟶ h) ≃ (F ⟶ (eaInternalHomUnderFunctor E).obj h) where
  toFun := homEquivToFun E F h
  invFun := homEquivInvFun E F h
  left_inv f := by
    ext1
    apply EffectCat.hom_ext
    apply EATensor.hom_ext (H := h.right)
    intro a b
    change ((EATensor.homEquivBihom E F h.right).symm _) (EATensor.tmul a b) =
      f.right (EATensor.tmul a b)
    rw [EATensor.homEquivBihom_symm_apply, EATensor.lift_tmul]
    change (EATensor.homEquivBihom E F h.right f.right.hom).toGEAHomRight b a = _
    rw [EABihom.toGEAHomRight_apply]
    exact EATensor.homEquivBihom_apply f.right.hom a b
  right_inv g := by
    apply EffectCat.ext; intro b
    apply Interval.ext; apply GEAHom.ext; intro a
    change (EATensor.homEquivBihom E F h.right
        ((EATensor.homEquivBihom E F h.right).symm _)).toGEAHomRight b a =
      Interval.val (g b) a
    rw [EABihom.toGEAHomRight_apply, Equiv.apply_symm_apply]

/-- Main adjunction (Theorem `thm:adj`): `eaTensorUnderFunctor E ⊣ eaInternalHomUnderFunctor E`.
-/
noncomputable def eaTensorUnderAdjunction (E : EffectCat.{u}) :
    eaTensorUnderFunctor E ⊣ eaInternalHomUnderFunctor E :=
  Adjunction.mkOfHomEquiv
    { homEquiv F h := adjHomEquiv E F h
      homEquiv_naturality_left_symm {F' F h} u g := by
        ext1
        apply EffectCat.hom_ext
        apply EATensor.hom_ext (H := h.right)
        intro a b
        have hL : (homEquivInvFun E F' h (u ≫ g)).right (EATensor.tmul a b) =
            Interval.val ((u ≫ g) b) a := by
          change ((EATensor.homEquivBihom E F' h.right).symm _) (EATensor.tmul a b) = _
          rw [EATensor.homEquivBihom_symm_apply, EATensor.lift_tmul]
        let r : E ⊗ F ⟶ h.right := (homEquivInvFun E F h g).right
        have hcomp :
            (((eaTensorUnderFunctor E).map u).right ≫ (homEquivInvFun E F h g).right)
              (EATensor.tmul a b) = r ((E ◁ u) (EATensor.tmul a b)) :=
          EffectCat.comp_apply (E ◁ u) r (EATensor.tmul a b)
        have hR : r ((E ◁ u) (EATensor.tmul a b)) = Interval.val (g (u b)) a := by
          rw [EffectCat.whiskerLeft_tmul]
          change ((EATensor.homEquivBihom E F h.right).symm _) (EATensor.tmul a (u b)) = _
          rw [EATensor.homEquivBihom_symm_apply, EATensor.lift_tmul]
        have hUG : Interval.val ((u ≫ g) b) a = Interval.val (g (u b)) a :=
          congrArg (fun (y : (eaInternalHomUnderFunctor E).obj h) ↦ Interval.val y a)
            (EffectCat.comp_apply u g b)
        exact hL.trans (hUG.trans (hcomp.trans hR).symm)
      homEquiv_naturality_right {F h₁ h₂} f u := by
        apply EffectCat.ext; intro b
        apply Interval.ext; apply GEAHom.ext; intro a
        rw [EffectCat.comp_apply, eaInternalHomUnderFunctor_map_apply_val]
        let f' : E ⊗ F ⟶ h₁.right := f.right
        change (EATensor.homEquivBihom E F h₂.right (f' ≫ u.right).hom).toGEAHomRight b a =
          u.right ((EATensor.homEquivBihom E F h₁.right f'.hom).toGEAHomRight b a)
        rw [EABihom.toGEAHomRight_apply, EABihom.toGEAHomRight_apply,
          EATensor.homEquivBihom_apply, EATensor.homEquivBihom_apply, EffectCat.comp_apply] }

@[simp]
theorem eaTensorUnderAdjunction_homEquiv_apply (E F : EffectCat.{u}) (h : Under E)
    (f : (eaTensorUnderFunctor E).obj F ⟶ h) (b : F) (a : E) :
    Interval.val ((eaTensorUnderAdjunction E).homEquiv F h f b) a =
      f.right (EATensor.tmul a b) := by
  dsimp only [eaTensorUnderAdjunction]
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  change (EATensor.homEquivBihom E F h.right f.right.hom).toGEAHomRight b a = _
  rw [EABihom.toGEAHomRight_apply]
  exact EATensor.homEquivBihom_apply f.right.hom a b

@[simp]
theorem eaTensorUnderAdjunction_homEquiv_symm_apply_right_tmul (E F : EffectCat.{u})
    (h : Under E) (g : F ⟶ (eaInternalHomUnderFunctor E).obj h) (a : E) (b : F) :
    (((eaTensorUnderAdjunction E).homEquiv F h).symm g).right (EATensor.tmul a b) =
      Interval.val (g b) a := by
  dsimp only [eaTensorUnderAdjunction]
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  change ((EATensor.homEquivBihom E F h.right).symm _) (EATensor.tmul a b) = _
  rw [EATensor.homEquivBihom_symm_apply, EATensor.lift_tmul]

@[simp]
theorem eaTensorUnderAdjunction_unit_app_apply (E F : EffectCat.{u}) (b : F) (a : E) :
    Interval.val (dsimp% (eaTensorUnderAdjunction E).unit.app F b) a =
      EATensor.tmul a b := by
  have h := (eaTensorUnderAdjunction E).homEquiv_unit F ((eaTensorUnderFunctor E).obj F) (𝟙 _)
  rw [(eaInternalHomUnderFunctor E).map_id] at h
  have hu : (eaTensorUnderAdjunction E).unit.app F =
      ((eaTensorUnderAdjunction E).homEquiv F ((eaTensorUnderFunctor E).obj F)) (𝟙 _) :=
    (Category.comp_id ((eaTensorUnderAdjunction E).unit.app F)).symm.trans h.symm
  rw [hu]
  exact (eaTensorUnderAdjunction_homEquiv_apply E F ((eaTensorUnderFunctor E).obj F)
    (𝟙 _) b a).trans (EffectCat.id_apply (E ⊗ F) (EATensor.tmul a b))

@[simp]
theorem eaTensorUnderAdjunction_counit_app_right_tmul (E : EffectCat.{u}) (h : Under E)
    (a : E) (b : (eaInternalHomUnderFunctor E).obj h) :
    dsimp% ((eaTensorUnderAdjunction E).counit.app h).right (EATensor.tmul a b) =
      Interval.val b a := by
  have hc := (eaTensorUnderAdjunction E).homEquiv_counit
    ((eaInternalHomUnderFunctor E).obj h) h (𝟙 _)
  rw [(eaTensorUnderFunctor E).map_id] at hc
  have hcu : (eaTensorUnderAdjunction E).counit.app h =
      ((eaTensorUnderAdjunction E).homEquiv ((eaInternalHomUnderFunctor E).obj h) h).symm
        (𝟙 _) :=
    (Category.id_comp ((eaTensorUnderAdjunction E).counit.app h)).symm.trans hc.symm
  rw [hcu]
  exact (eaTensorUnderAdjunction_homEquiv_symm_apply_right_tmul E
    ((eaInternalHomUnderFunctor E).obj h) h (𝟙 _) a b).trans
    (congrArg (fun (y : (eaInternalHomUnderFunctor E).obj h) ↦ Interval.val y a)
      (EffectCat.id_apply _ b))

end AdjunctionSection

/-! ### 5. Non-Preservation of Binary Coproducts (`ex:cop`) -/

section CoproductCounterexample

/-- Auxiliary `BinaryCofan` in `EffectCat.{u}` built on `EffectCoprod Bool`. -/
private noncomputable def boolCoprodCofan (E : EffectCat.{u}) : Limits.BinaryCofan E E :=
  Limits.BinaryCofan.mk
    (EffectCat.ofHom (EffectCoprod.inl (E := fun _ : Bool ↦ (E : Type u)) true))
    (EffectCat.ofHom (EffectCoprod.inl (E := fun _ : Bool ↦ (E : Type u)) false))

private noncomputable def boolCofanLegs {E : EffectCat.{u}}
    (s : Limits.Cocone (Limits.pair E E)) : Bool → EffectAlgebraHom E s.pt
  | true => (s.ι.app ⟨.left⟩ : E ⟶ s.pt).hom
  | false => (s.ι.app ⟨.right⟩ : E ⟶ s.pt).hom

private noncomputable def isColimitBoolCoprodCofan (E : EffectCat.{u}) :
    Limits.IsColimit (boolCoprodCofan E) :=
  { desc s :=
      ConcreteCategory.ofHom (C := EffectCat.{u})
        (X := (boolCoprodCofan E).pt) (Y := s.pt)
        (EffectCoprod.desc (boolCofanLegs s))
    fac s j := by
      rcases j with ⟨_ | _⟩ <;> apply EffectCat.ext <;> intro x
      · rw [EffectCat.comp_apply]
        change EffectCoprod.desc (boolCofanLegs s)
            (EffectCoprod.inl (E := fun _ : Bool ↦ (E : Type u)) true (x : E)) =
          (boolCofanLegs s true) (x : E)
        exact EffectCoprod.desc_inl_apply (boolCofanLegs s) true (x : E)
      · rw [EffectCat.comp_apply]
        change EffectCoprod.desc (boolCofanLegs s)
            (EffectCoprod.inl (E := fun _ : Bool ↦ (E : Type u)) false (x : E)) =
          (boolCofanLegs s false) (x : E)
        exact EffectCoprod.desc_inl_apply (boolCofanLegs s) false (x : E)
    uniq s m hm := by
      apply EffectCat.hom_ext
      refine EffectCoprod.desc_unique (boolCofanLegs s) m.hom fun b ↦ ?_
      rcases b with _ | _
      · apply EffectAlgebraHom.ext; intro x
        exact congrArg (fun (k : E ⟶ s.pt) ↦ k x) (hm ⟨.right⟩)
      · apply EffectAlgebraHom.ext; intro x
        exact congrArg (fun (k : E ⟶ s.pt) ↦ k x) (hm ⟨.left⟩) }

/-- Canonical isomorphism `(E ⊗ EffectCat.twoObj.{u}) ≅ E` via the monoidal right unitor. -/
private noncomputable def eaTensorTwoIso (E : EffectCat.{u}) :
    (E ⊗ EffectCat.twoObj.{u}) ≅ E :=
  MonoidalCategory.whiskerLeftIso E (eqToIso EffectCat.tensorUnit_def.{u}.symm) ≪≫ (ρ_ E)

/-- For any effect algebra `E` containing a proper interior element `a ≠ 0, 1`, the canonical
coproduct comparison morphism `(E ⊗ 2) ⨿ (E ⊗ 2) ⟶ E ⊗ (2 ⨿ 2)` is not an isomorphism
(Example `ex:cop`). -/
theorem eaTensorLeft_not_isIso_coprodComparison_of_proper (E : EffectCat.{u})
    (hprop : ∃ a : E, a ≠ 0 ∧ a ≠ 1) :
    ¬ IsIso (Limits.coprodComparison (eaTensorLeftFunctor E)
      EffectCat.twoObj.{u} EffectCat.twoObj.{u}) := by
  rcases hprop with ⟨a, ha0, ha1⟩
  intro hIso
  have htwo : (Limits.coprod.inl :
      EffectCat.twoObj.{u} ⟶ EffectCat.twoObj.{u} ⨿ EffectCat.twoObj.{u}) =
      Limits.coprod.inr :=
    EffectCat.twoInitial.hom_ext _ _
  have hcomp :
      (Limits.coprod.inl :
        (eaTensorLeftFunctor E).obj EffectCat.twoObj.{u} ⟶
          (eaTensorLeftFunctor E).obj EffectCat.twoObj.{u} ⨿
            (eaTensorLeftFunctor E).obj EffectCat.twoObj.{u}) ≫
        Limits.coprodComparison (eaTensorLeftFunctor E)
          EffectCat.twoObj.{u} EffectCat.twoObj.{u} =
      Limits.coprod.inr ≫
        Limits.coprodComparison (eaTensorLeftFunctor E)
          EffectCat.twoObj.{u} EffectCat.twoObj.{u} := by
    rw [Limits.inl_coprodComparison, Limits.inr_coprodComparison, htwo]
  have hinl :
      (Limits.coprod.inl :
        E ⊗ EffectCat.twoObj.{u} ⟶
          (E ⊗ EffectCat.twoObj.{u}) ⨿ (E ⊗ EffectCat.twoObj.{u})) =
      Limits.coprod.inr :=
    (cancel_mono (Limits.coprodComparison (eaTensorLeftFunctor E)
      EffectCat.twoObj.{u} EffectCat.twoObj.{u})).mp hcomp
  let g₁ : E ⊗ EffectCat.twoObj.{u} ⟶
      EffectCat.of (EffectCoprod Bool (fun _ ↦ E)) :=
    (eaTensorTwoIso E).hom ≫
      EffectCat.ofHom (EffectCoprod.inl (E := fun _ : Bool ↦ (E : Type u)) true)
  let g₂ : E ⊗ EffectCat.twoObj.{u} ⟶
      EffectCat.of (EffectCoprod Bool (fun _ ↦ E)) :=
    (eaTensorTwoIso E).hom ≫
      EffectCat.ofHom (EffectCoprod.inl (E := fun _ : Bool ↦ (E : Type u)) false)
  have hg : g₁ = g₂ := by
    have h1 := Limits.coprod.inl_desc g₁ g₂
    have h2 := Limits.coprod.inr_desc g₁ g₂
    rw [← h1, hinl, h2]
  have hval := congrArg (fun (m : E ⊗ EffectCat.twoObj.{u} ⟶
      EffectCat.of (EffectCoprod Bool (fun _ ↦ E))) ↦ m ((eaTensorTwoIso E).inv a)) hg
  have heval1 : g₁ ((eaTensorTwoIso E).inv a) =
      EffectCoprod.inl (E := fun _ : Bool ↦ (E : Type u)) true a := by
    dsimp only [g₁]
    rw [EffectCat.comp_apply, EffectCat.ofHom_apply, ← EffectCat.comp_apply,
      (eaTensorTwoIso E).inv_hom_id, EffectCat.id_apply]
  have heval2 : g₂ ((eaTensorTwoIso E).inv a) =
      EffectCoprod.inl (E := fun _ : Bool ↦ (E : Type u)) false a := by
    dsimp only [g₂]
    rw [EffectCat.comp_apply, EffectCat.ofHom_apply, ← EffectCat.comp_apply,
      (eaTensorTwoIso E).inv_hom_id, EffectCat.id_apply]
  rw [heval1, heval2] at hval
  exact EffectCoprod.inl_true_ne_inl_false ha0 ha1 hval

/-- For the 3-element chain effect algebra `ThreeChainEA`, the tensor product
`E ⊗ (twoObj ⨿ twoObj)` (which is isomorphic to `E`, of cardinality 3) is not isomorphic to
`E ⨿ E` (which has at least 4 distinct elements) (Example `ex:cop`). -/
theorem eaTensor_threeChain_not_iso_coprod :
    let E : EffectCat.{0} := EffectCat.of ThreeChainEA
    IsEmpty ((E ⊗ (EffectCat.twoObj.{0} ⨿ EffectCat.twoObj.{0})) ≅ (E ⨿ E)) := by
  intro E
  refine ⟨fun e ↦ ?_⟩
  have htwoCoprod : (EffectCat.twoObj.{0} ⨿ EffectCat.twoObj.{0}) ≅ EffectCat.twoObj.{0} :=
    { hom := Limits.coprod.desc (𝟙 EffectCat.twoObj.{0}) (𝟙 EffectCat.twoObj.{0})
      inv := Limits.coprod.inl
      hom_inv_id := Limits.coprod.hom_ext
        (EffectCat.twoInitial.hom_ext _ _) (EffectCat.twoInitial.hom_ext _ _)
      inv_hom_id := Limits.coprod.inl_desc _ _ }
  have hL : (E ⊗ (EffectCat.twoObj.{0} ⨿ EffectCat.twoObj.{0})) ≅ E :=
    MonoidalCategory.whiskerLeftIso E htwoCoprod ≪≫ eaTensorTwoIso E
  have hR : (E ⨿ E) ≅ EffectCat.of (EffectCoprod Bool (fun _ ↦ ThreeChainEA)) :=
    (Limits.coprodIsCoprod E E).coconePointUniqueUpToIso (isColimitBoolCoprodCofan E)
  let iso : E ≅ EffectCat.of (EffectCoprod Bool (fun _ ↦ ThreeChainEA)) :=
    hL.symm ≪≫ e ≪≫ hR
  let eqv : ThreeChainEA ≃ EffectCoprod Bool (fun _ ↦ ThreeChainEA) :=
    (EffectCat.isoToEffectAlgebraIso iso).toEquiv
  let f : Fin 4 → EffectCoprod Bool (fun _ ↦ ThreeChainEA)
    | 0 => 0
    | 1 => 1
    | 2 => EffectCoprod.inl (E := fun _ : Bool ↦ ThreeChainEA) true ThreeChainEA.half
    | 3 => EffectCoprod.inl (E := fun _ : Bool ↦ ThreeChainEA) false ThreeChainEA.half
  have hf_inj : Function.Injective f := by
    let fold := EffectCoprod.desc (E := fun _ : Bool ↦ ThreeChainEA)
      (fun _ ↦ EffectAlgebraHom.id)
    have h0h : (0 : ThreeChainEA) ≠ ThreeChainEA.half := by
      rw [← ThreeChainEA.zero_eq_zero]; decide
    have h1h : (1 : ThreeChainEA) ≠ ThreeChainEA.half := by
      rw [← ThreeChainEA.one_eq_one]; decide
    have h01 : (0 : ThreeChainEA) ≠ 1 := by
      rw [← ThreeChainEA.zero_eq_zero, ← ThreeChainEA.one_eq_one]; decide
    have hf0 : fold (f 0) = 0 := fold.map_zero
    have hf1 : fold (f 1) = 1 := fold.map_one
    have hf2 : fold (f 2) = ThreeChainEA.half := by
      dsimp only [f, fold]
      exact (EffectCoprod.desc_inl_apply (fun _ : Bool ↦ EffectAlgebraHom.id)
        true ThreeChainEA.half).trans (EffectAlgebraHom.id_apply ThreeChainEA.half)
    have hf3 : fold (f 3) = ThreeChainEA.half := by
      dsimp only [f, fold]
      exact (EffectCoprod.desc_inl_apply (fun _ : Bool ↦ EffectAlgebraHom.id)
        false ThreeChainEA.half).trans (EffectAlgebraHom.id_apply ThreeChainEA.half)
    have hmid : f 2 ≠ f 3 :=
      EffectCoprod.inl_true_ne_inl_false h0h.symm h1h.symm
    intro i j hij
    have hfold := congrArg fold hij
    fin_cases i <;> fin_cases j
    · rfl
    · rw [hf0, hf1] at hfold; exact absurd hfold h01
    · rw [hf0, hf2] at hfold; exact absurd hfold h0h
    · rw [hf0, hf3] at hfold; exact absurd hfold h0h
    · rw [hf1, hf0] at hfold; exact absurd hfold h01.symm
    · rfl
    · rw [hf1, hf2] at hfold; exact absurd hfold h1h
    · rw [hf1, hf3] at hfold; exact absurd hfold h1h
    · rw [hf2, hf0] at hfold; exact absurd hfold h0h.symm
    · rw [hf2, hf1] at hfold; exact absurd hfold h1h.symm
    · rfl
    · exact absurd hij hmid
    · rw [hf3, hf0] at hfold; exact absurd hfold h0h.symm
    · rw [hf3, hf1] at hfold; exact absurd hfold h1h.symm
    · exact absurd hij hmid.symm
    · rfl
  have hle : Fintype.card (Fin 4) ≤ Fintype.card ThreeChainEA :=
    Fintype.card_le_of_injective (eqv.symm ∘ f) (eqv.symm.injective.comp hf_inj)
  rw [Fintype.card_fin, ThreeChainEA.card] at hle
  omega

end CoproductCounterexample

/-! ### 6. Characterization of Colimits Preserved by `E ⊗ -` (`thm:conCol`) -/

section ConnectedColimitsSection

/-- For any connected category `D`, the canonical inclusion `D ⥤ WithInitial D` (corresponding to
`D ↪ D^•`) is a final functor. -/
theorem withInitial_incl_final_of_isConnected (D : Type v) [Category.{w} D] [IsConnected D] :
    Functor.Final (WithInitial.incl : D ⥤ WithInitial D) := by
  refine (final_iff_forall_isConnected _).mpr fun d ↦ ?_
  cases d with
  | of x =>
    let s₀ : StructuredArrow (WithInitial.of x) WithInitial.incl :=
      StructuredArrow.mk (𝟙 (WithInitial.of x))
    have hs₀ : Limits.IsInitial s₀ := StructuredArrow.mkIdInitial (T := WithInitial.incl)
    have _ : Nonempty (StructuredArrow (WithInitial.of x) WithInitial.incl) := ⟨s₀⟩
    exact zigzag_isConnected fun s₁ s₂ ↦
      Zigzag.trans (Zigzag.symm (Zigzag.of_hom (hs₀.to s₁))) (Zigzag.of_hom (hs₀.to s₂))
  | star =>
    let e : StructuredArrow WithInitial.star WithInitial.incl ≌ D :=
      { functor := StructuredArrow.proj WithInitial.star WithInitial.incl
        inverse :=
          { obj d := StructuredArrow.mk (WithInitial.starInitial.to (WithInitial.of d))
            map f := StructuredArrow.homMk f (WithInitial.starInitial.hom_ext _ _) }
        unitIso := NatIso.ofComponents
          (fun s ↦ StructuredArrow.isoMk (Iso.refl s.right)
            (WithInitial.starInitial.hom_ext _ _))
          (fun _ ↦ by ext1; simp)
        counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) }
    exact isConnected_of_equivalent e.symm

/-- Every connected colimit in `EffectCat.{u}` is preserved by `E ⊗ -`, since `E ⊗ -` factors
as the left adjoint `eaTensorUnderFunctor E` followed by `Under.forget E`, which preserves
connected colimits (`thm:conCol`, forward connected case). -/
theorem eaTensorLeft_preservesColimitsOfShape_of_isConnected {D : Type v} [Category.{w} D]
    [IsConnected D] (E : EffectCat.{u}) :
    Limits.PreservesColimitsOfShape D (eaTensorLeftFunctor E) := by
  have _ : Limits.PreservesColimitsOfSize.{w, v} (eaTensorUnderFunctor E) :=
    (eaTensorUnderAdjunction E).leftAdjoint_preservesColimits
  have _ : Limits.PreservesColimitsOfShape D (eaTensorUnderFunctor E) := inferInstance
  have _ : Limits.PreservesColimitsOfShape D (Under.forget E) :=
    Under.preservesColimitsOfShape_forget_of_isConnected
  rw [← eaTensorUnderFunctor_eq_split E]
  exact Limits.comp_preservesColimitsOfShape (eaTensorUnderFunctor E) (Under.forget E)

private noncomputable def tensorLeftIsoIdOfIsoTwo (E : EffectCat.{u})
    (e : E ≅ EffectCat.twoObj.{u}) :
    eaTensorLeftFunctor E ≅ 𝟭 EffectCat.{u} :=
  let e' : E ≅ 𝟙_ EffectCat.{u} := e ≪≫ eqToIso EffectCat.tensorUnit_def.{u}.symm
  NatIso.ofComponents (fun F ↦ MonoidalCategory.whiskerRightIso e' F ≪≫ (λ_ F))
    fun {F₁ F₂} f ↦ by
      change (E ◁ f) ≫ (MonoidalCategory.whiskerRightIso e' F₂ ≪≫ (λ_ F₂)).hom =
        (MonoidalCategory.whiskerRightIso e' F₁ ≪≫ (λ_ F₁)).hom ≫ f
      rw [Iso.trans_hom, Iso.trans_hom, MonoidalCategory.whiskerRightIso_hom,
        MonoidalCategory.whiskerRightIso_hom, ← Category.assoc,
        MonoidalCategory.whisker_exchange, Category.assoc,
        MonoidalCategory.leftUnitor_naturality, ← Category.assoc]

private theorem preservesColimitsOfShape_of_iso_oneObj_nonempty {D : Type u} [Category.{u} D]
    (hD : Nonempty D) {E : EffectCat.{u}} (e : E ≅ EffectCat.oneObj.{u}) :
    Limits.PreservesColimitsOfShape D (eaTensorLeftFunctor E) := by
  rcases hD with ⟨d₀⟩
  refine ⟨fun {K} ↦ ⟨fun {c} _ ↦ ⟨?_⟩⟩⟩
  refine
    { desc s :=
        have hsub : Subsingleton s.pt := EffectCat.subsingleton_of_hom_from_oneObj
          ((EffectCat.oneObjTensorIso (K.obj d₀)).inv ≫ (e.inv ▷ K.obj d₀) ≫ s.ι.app d₀)
        let _ := hsub
        EffectCat.oneTerminal.from ((eaTensorLeftFunctor E).obj c.pt) ≫
          (EffectCat.isoOneObjOfHom
            ((EffectCat.oneObjTensorIso (K.obj d₀)).inv ≫
              (e.inv ▷ K.obj d₀) ≫ s.ι.app d₀)).inv
      fac s d := by
        have _ : Subsingleton s.pt := EffectCat.subsingleton_of_hom_from_oneObj
          ((EffectCat.oneObjTensorIso (K.obj d₀)).inv ≫ (e.inv ▷ K.obj d₀) ≫ s.ι.app d₀)
        ext x; exact Subsingleton.elim _ _
      uniq s m _ := by
        have _ : Subsingleton s.pt := EffectCat.subsingleton_of_hom_from_oneObj
          ((EffectCat.oneObjTensorIso (K.obj d₀)).inv ≫ (e.inv ▷ K.obj d₀) ≫ s.ι.app d₀)
        ext x; exact Subsingleton.elim _ _ }

/-- Full characterization of diagram shapes whose colimits are preserved by `E ⊗ -`
(Theorem `thm:conCol`): for a small category `D` and `E : EffectCat.{u}`, `E ⊗ -` preserves
`D`-shaped colimits iff `D` is connected, `E ≅ twoObj`, or `E ≅ oneObj` and `D` is nonempty.
-/
theorem eaTensorLeft_preservesColimitsOfShape_iff {D : Type u} [Category.{u} D]
    (E : EffectCat.{u}) :
    Limits.PreservesColimitsOfShape D (eaTensorLeftFunctor E) ↔
      IsConnected D ∨ Nonempty (E ≅ EffectCat.twoObj.{u}) ∨
        (Nonempty (E ≅ EffectCat.oneObj.{u}) ∧ Nonempty D) := by
  constructor
  · intro hPres
    rcases isEmpty_or_nonempty D with hEmpty | hNonempty
    · refine Or.inr (Or.inl ?_)
      let K : D ⥤ EffectCat.{u} := (Functor.const D).obj EffectCat.twoObj.{u}
      let c : Limits.Cocone K :=
        { pt := EffectCat.twoObj.{u}
          ι :=
            { app d := False.elim (hEmpty.false d)
              naturality d _ _ := False.elim (hEmpty.false d) } }
      have hc : Limits.IsColimit c :=
        { desc s := EffectCat.twoInitial.to s.pt
          fac _ d := False.elim (hEmpty.false d)
          uniq _ _ _ := EffectCat.twoInitial.hom_ext _ _ }
      obtain ⟨hc'⟩ := (hPres.preservesColimit (K := K)).preserves hc
      let c0 : Limits.Cocone (K ⋙ eaTensorLeftFunctor E) :=
        { pt := EffectCat.twoObj.{u}
          ι :=
            { app d := False.elim (hEmpty.false d)
              naturality d _ _ := False.elim (hEmpty.false d) } }
      have hc0 : Limits.IsColimit c0 :=
        { desc s := EffectCat.twoInitial.to s.pt
          fac _ d := False.elim (hEmpty.false d)
          uniq _ _ _ := EffectCat.twoInitial.hom_ext _ _ }
      exact ⟨(eaTensorTwoIso E).symm ≪≫ hc'.coconePointUniqueUpToIso hc0⟩
    · by_cases hConn : IsConnected D
      · exact Or.inl hConn
      · have hAll : ∀ a : E, a = 0 ∨ a = 1 := by
          intro a
          by_contra ha
          push Not at ha
          rcases ha with ⟨ha0, ha1⟩
          have ⟨d₀⟩ := hNonempty
          have hNotZig : ∃ d₁ d₂ : D, ¬ Zigzag d₁ d₂ := by
            by_contra hzig
            push Not at hzig
            exact hConn (@zigzag_isConnected D _ hNonempty hzig)
          rcases hNotZig with ⟨d₁, d₂, hne⟩
          have hCompNe :
              CategoryTheory.ConnectedComponents.mk d₁ ≠
                CategoryTheory.ConnectedComponents.mk d₂ := by
            intro heq
            exact hne (Quotient.eq''.mp heq)
          let K : D ⥤ EffectCat.{u} := (Functor.const D).obj EffectCat.twoObj.{u}
          let c : Limits.Cocone K :=
            { pt := EffectCat.twoObj.{u}
              ι := { app _ := 𝟙 EffectCat.twoObj.{u} } }
          have hc : Limits.IsColimit c :=
            { desc s := s.ι.app d₀
              fac s d := by
                change 𝟙 EffectCat.twoObj.{u} ≫ (s.ι.app d₀ : EffectCat.twoObj.{u} ⟶ s.pt) =
                  s.ι.app d
                rw [Category.id_comp]
                exact EffectCat.twoInitial.hom_ext _ _
              uniq s m hm := by rw [← Category.id_comp m]; exact hm d₀ }
          obtain ⟨hc'⟩ := (hPres.preservesColimit (K := K)).preserves hc
          let T := EffectCat.of
            (EffectCoprod (CategoryTheory.ConnectedComponents D) (fun _ ↦ E))
          let appFn (d : D) : E ⊗ EffectCat.twoObj.{u} ⟶ T :=
            (eaTensorTwoIso E).hom ≫
              EffectCat.ofHom
                (EffectCoprod.inl
                  (E := fun _ : CategoryTheory.ConnectedComponents D ↦ (E : Type u))
                  (CategoryTheory.ConnectedComponents.mk d))
          let s : Limits.Cocone (K ⋙ eaTensorLeftFunctor E) :=
            { pt := T
              ι :=
                { app d := appFn d
                  naturality x y f := by
                    have hmk :
                        CategoryTheory.ConnectedComponents.mk x =
                          CategoryTheory.ConnectedComponents.mk y :=
                      Quotient.sound' (Zigzag.of_hom f)
                    change (E ◁ 𝟙 EffectCat.twoObj.{u}) ≫ appFn y = appFn x ≫ 𝟙 T
                    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp,
                      Category.comp_id]
                    dsimp only [appFn]
                    rw [hmk] } }
          have hdesc1 := hc'.fac s d₁
          have hdesc2 := hc'.fac s d₂
          change (eaTensorLeftFunctor E).map (𝟙 EffectCat.twoObj.{u}) ≫ hc'.desc s =
            s.ι.app d₁ at hdesc1
          change (eaTensorLeftFunctor E).map (𝟙 EffectCat.twoObj.{u}) ≫ hc'.desc s =
            s.ι.app d₂ at hdesc2
          rw [(eaTensorLeftFunctor E).map_id EffectCat.twoObj.{u}, Category.id_comp]
            at hdesc1 hdesc2
          have hιeq : appFn d₁ = appFn d₂ := hdesc1.symm.trans hdesc2
          have hval := congrArg (fun (m : E ⊗ EffectCat.twoObj.{u} ⟶ T) ↦
            m ((eaTensorTwoIso E).inv a)) hιeq
          have hL : appFn d₁ ((eaTensorTwoIso E).inv a) =
              EffectCoprod.inl
                (E := fun _ : CategoryTheory.ConnectedComponents D ↦ (E : Type u))
                (CategoryTheory.ConnectedComponents.mk d₁) a := by
            dsimp only [appFn]
            rw [EffectCat.comp_apply, EffectCat.ofHom_apply, ← EffectCat.comp_apply,
              (eaTensorTwoIso E).inv_hom_id, EffectCat.id_apply]
          have hR : appFn d₂ ((eaTensorTwoIso E).inv a) =
              EffectCoprod.inl
                (E := fun _ : CategoryTheory.ConnectedComponents D ↦ (E : Type u))
                (CategoryTheory.ConnectedComponents.mk d₂) a := by
            dsimp only [appFn]
            rw [EffectCat.comp_apply, EffectCat.ofHom_apply, ← EffectCat.comp_apply,
              (eaTensorTwoIso E).inv_hom_id, EffectCat.id_apply]
          rw [hL, hR] at hval
          exact EffectCoprod.inl_ne_inl_of_ne (fun _ ↦ ⟨⟨a, 0, ha0⟩⟩)
            hCompNe ha0 ha1 ha0 ha1 hval
        rcases EffectCat.iso_oneObj_or_iso_twoObj_of_forall_eq_zero_or_one E hAll with
          hOne | hTwo
        · exact Or.inr (Or.inr ⟨hOne, hNonempty⟩)
        · exact Or.inr (Or.inl hTwo)
  · rintro (hConn | ⟨⟨e⟩⟩ | ⟨⟨e⟩, hNonempty⟩)
    · exact eaTensorLeft_preservesColimitsOfShape_of_isConnected E
    · exact Limits.preservesColimitsOfShape_of_natIso (tensorLeftIsoIdOfIsoTwo E e).symm
    · exact preservesColimitsOfShape_of_iso_oneObj_nonempty hNonempty e

end ConnectedColimitsSection

/-! ### 7. Coequalizers and Binary Coproduct Pushout Formula -/

section Corollaries

/-- For every `E : EffectCat.{u}`, `E ⊗ -` preserves all coequalizers. -/
theorem eaTensorLeft_preservesCoequalizers (E : EffectCat.{u}) :
    Limits.PreservesColimitsOfShape Limits.WalkingParallelPair (eaTensorLeftFunctor E) :=
  eaTensorLeft_preservesColimitsOfShape_of_isConnected E

/-- For any triple `E, F₁, F₂ : EffectCat.{u}`, `E ⊗ (F₁ ⨿ F₂)` is isomorphic to the pushout of
the span `E ⊗ F₁ ← E → E ⊗ F₂` along `eaIota E F₁` and `eaIota E F₂`. -/
noncomputable def eaTensor_coprod_iso_pushout (E F₁ F₂ : EffectCat.{u}) :
    (E ⊗ (F₁ ⨿ F₂)) ≅ Limits.pushout (eaIota E F₁) (eaIota E F₂) := by
  have _ : Limits.PreservesColimitsOfSize.{0, 0} (eaTensorUnderFunctor E) :=
    (eaTensorUnderAdjunction E).leftAdjoint_preservesColimits
  have _ : Limits.PreservesColimitsOfShape (Discrete Limits.WalkingPair)
      (eaTensorUnderFunctor E) := inferInstance
  let c : Limits.BinaryCofan F₁ F₂ := Limits.BinaryCofan.mk Limits.coprod.inl Limits.coprod.inr
  have hc : Limits.IsColimit c := Limits.coprodIsCoprod F₁ F₂
  let hcUnder : Limits.IsColimit ((eaTensorUnderFunctor E).mapCocone c) :=
    Limits.isColimitOfPreserves (eaTensorUnderFunctor E) hc
  let P := Limits.pushout (eaIota E F₁) (eaIota E F₂)
  let pInl : E ⊗ F₁ ⟶ P := Limits.pushout.inl (eaIota E F₁) (eaIota E F₂)
  let pInr : E ⊗ F₂ ⟶ P := Limits.pushout.inr (eaIota E F₁) (eaIota E F₂)
  let cPush : Limits.Cocone (Limits.pair F₁ F₂ ⋙ eaTensorUnderFunctor E) :=
    { pt := Under.mk (eaIota E F₁ ≫ pInl)
      ι :=
        { app j := match j with
            | ⟨.left⟩ => Under.homMk pInl rfl
            | ⟨.right⟩ => Under.homMk pInr (Limits.pushout.condition.symm)
          naturality j₁ j₂ f := by
            rcases j₁ with ⟨_ | _⟩ <;> rcases j₂ with ⟨_ | _⟩
            · have hf : f = 𝟙 _ := Subsingleton.elim _ _
              subst hf; simp
            · exact False.elim (Limits.WalkingPair.noConfusion (Discrete.eq_of_hom f))
            · exact False.elim (Limits.WalkingPair.noConfusion (Discrete.eq_of_hom f))
            · have hf : f = 𝟙 _ := Subsingleton.elim _ _
              subst hf; simp } }
  let descR (s : Limits.Cocone (Limits.pair F₁ F₂ ⋙ eaTensorUnderFunctor E)) : P ⟶ s.pt.right :=
    Limits.pushout.desc
      ((s.ι.app ⟨.left⟩).right : E ⊗ F₁ ⟶ s.pt.right)
      ((s.ι.app ⟨.right⟩).right : E ⊗ F₂ ⟶ s.pt.right)
      (by
        have h1 : eaIota E F₁ ≫ (s.ι.app ⟨.left⟩).right = s.pt.hom :=
          Under.w (s.ι.app ⟨.left⟩)
        have h2 : eaIota E F₂ ≫ (s.ι.app ⟨.right⟩).right = s.pt.hom :=
          Under.w (s.ι.app ⟨.right⟩)
        exact h1.trans h2.symm)
  have hDescL (s : Limits.Cocone (Limits.pair F₁ F₂ ⋙ eaTensorUnderFunctor E)) :
      pInl ≫ descR s = (s.ι.app ⟨.left⟩).right :=
    Limits.pushout.inl_desc _ _ _
  have hDescR (s : Limits.Cocone (Limits.pair F₁ F₂ ⋙ eaTensorUnderFunctor E)) :
      pInr ≫ descR s = (s.ι.app ⟨.right⟩).right :=
    Limits.pushout.inr_desc _ _ _
  have hcPush : Limits.IsColimit cPush :=
    { desc s := Under.homMk (descR s) (by
        dsimp only [cPush, Under.mk_hom]
        rw [Category.assoc, hDescL s]
        exact Under.w (s.ι.app ⟨.left⟩))
      fac s j := by
        rcases j with ⟨_ | _⟩
        · ext1; exact hDescL s
        · ext1; exact hDescR s
      uniq s m hm := by
        ext1
        refine Limits.pushout.hom_ext ?_ ?_
        · exact (congrArg CommaMorphism.right (hm ⟨.left⟩)).trans (hDescL s).symm
        · exact (congrArg CommaMorphism.right (hm ⟨.right⟩)).trans (hDescR s).symm }
  exact (Under.forget E).mapIso (hcUnder.coconePointUniqueUpToIso hcPush)

end Corollaries

end Papers.arxiv_2503_01365
