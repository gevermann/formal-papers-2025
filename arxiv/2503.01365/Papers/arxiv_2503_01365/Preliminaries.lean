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

public import PaperLib.Algebra.EffectAlgebra.TensorProduct
public import PaperLib.Algebra.Order.UnitalPOGroup.TensorProduct
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Preliminaries (Section 2 of Lachman, arXiv:2503.01365v1)

This module formalizes Section 2 ("Preliminary") of Dominik Lachman's *Tensor Product in the
Category of Effect Algebras* on canonical `Mathlib` and `PaperLib` carriers under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Declarations

* **Effect algebras and generalized effect algebras**: positivity, cancellation, principal lower
  interval effect algebras, morphism preservation, and `ea_vol_osub_oadd_osub`.
* **Effect algebra tensor product**: universal property (`eaTensor_universal`), simple-tensor
  orthosum decomposition (`eaTensor_exists_listOrthoSum`, Dvurečenskij–Pulmannová Thm. 4.2.2),
  bifunctoriality (`eaTensor_bifunctor_diag`), and functor laws.
* **Semi-cocartesian monoidal categories**: unit initiality witnesses for `EffectCat` and
  `POGUnitCat`, `semiCocartesianIota` with naturality
  and unit laws, and the specializations `eaIota`, `upogIota` with explicit formulas.
* **Monoidal functors**: explicit `tensorHom` unitality and associativity squares for
  `CategoryTheory.Functor.LaxMonoidal`, and equivalence with
  `CategoryTheory.Functor.Monoidal`.
* **Coslice categories and finality**: connectedness criterion
  `final_iff_forall_colimit_pre_isIso` and colimit-preservation characterization
  `final_iff_forall_hasColimit_and_colimit_pre_isIso`.
-/

public section

namespace Papers.arxiv_2503_01365

open Order GeneralizedEffectAlgebra CategoryTheory

universe u v w

/-! ### 1. Effect Algebras and Generalized Effect Algebras -/

section EffectAlgebras

/-- Positivity in any generalized effect algebra: if `a ⊥ b` and `a ⊕ b = 0`, then `a = 0` and
`b = 0`. -/
theorem ea_positivity {E : Type u} [GeneralizedEffectAlgebra E] {a b : E}
    (hab : Ortho a b) (hzero : oadd a b = 0) : a = 0 ∧ b = 0 :=
  ⟨eq_zero_of_oadd_eq_zero hab hzero, eq_zero_right_of_oadd_eq_zero hab hzero⟩

/-- Left cancellation in any generalized effect algebra: if `a ⊥ b`, `a ⊥ c`, and
`a ⊕ b = a ⊕ c`, then `b = c`. -/
theorem ea_cancellation {E : Type u} [GeneralizedEffectAlgebra E] {a b c : E}
    (hab : Ortho a b) (hac : Ortho a c) (h : oadd a b = oadd a c) : b = c :=
  oadd_left_cancel hab hac h

/-- Every principal lower interval `[0, a]` in a generalized effect algebra inherits an
`EffectAlgebra` structure whose top element coerces to `a`. -/
theorem ea_interval_effectAlgebra {E : Type u} [GeneralizedEffectAlgebra E] (a : E) :
    ((1 : Interval a) : E) = a :=
  Interval.coe_one

/-- Every effect algebra homomorphism `f : EffectAlgebraHom E F` restricts to a generalized
effect algebra homomorphism `f.toGEAHom` and preserves `0` and orthocomplementation `compl`. -/
theorem eaHom_preserves_zero_compl {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    (f : EffectAlgebraHom E F) :
    f 0 = 0 ∧ ∀ a : E, f (EffectAlgebra.compl a) = EffectAlgebra.compl (f a) :=
  ⟨f.map_zero, f.map_compl⟩

/-- Morphisms of effect algebras `f : EffectAlgebraHom E F` restrict to generalized effect
algebra morphisms `f.toGEAHom` preserving identity and composition, complementing the canonical
forgetful functor `EffectCat.forgetToGenEffectCat : EffectCat.{u} ⥤ GenEffectCat.{u}`. -/
theorem eaHom_toGEAHom_comp {E : Type u} {F : Type v} {G : Type w}
    [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra G]
    (f : EffectAlgebraHom E F) (g : EffectAlgebraHom F G) :
    (EffectAlgebraHom.id (E := E)).toGEAHom = GEAHom.id ∧
      (g.comp f).toGEAHom = g.toGEAHom.comp f.toGEAHom :=
  ⟨GEAHom.ext fun _ ↦ by simp, GEAHom.ext fun _ ↦ by simp⟩

/-- Cancellation-subtraction identity (Lemma `lem:vol`, eq. `eq:vol`): if `a ⊥ b`, `c ≤ a`, and
`d ≤ b` in an effect algebra `E`, then `(a ⊖ c) ⊥ (b ⊖ d)` and
`(a ⊕ b) ⊖ (c ⊕ d) = (a ⊖ c) ⊕ (b ⊖ d)`. Also available via
`Order.GeneralizedEffectAlgebra.osub_oadd_osub`. -/
theorem ea_vol_osub_oadd_osub {E : Type u} [EffectAlgebra E] {a b c d : E}
    (hab : Ortho a b) (hca : c ≤ a) (hdb : d ≤ b) :
    Ortho (osub a c) (osub b d) ∧
      osub (oadd a b) (oadd c d) = oadd (osub a c) (osub b d) := by
  have hsub := ortho_osub_of_ortho hab hca hdb
  have hcd := ortho_of_ortho_of_le hab hca hdb
  have hcd_le := oadd_le_oadd hca hdb hab
  have hL_ortho : Ortho (osub (oadd a b) (oadd c d)) (oadd c d) := (ortho_osub_of_le hcd_le).symm
  have hL_eq : oadd (osub (oadd a b) (oadd c d)) (oadd c d) = oadd a b := osub_oadd_of_le hcd_le
  have h2 : oadd? (osub a c) b = some (oadd (osub a c) b) :=
    oadd?_eq_some (ortho_of_le_left (osub_le a c) hab)
  have h1 : (oadd? c (osub a c)).bind (fun x ↦ oadd? x b) = some (oadd a b) := by
    rw [osub_spec hca, Option.bind_some, oadd?_eq_some hab]
  have h_c_acb : oadd? c (oadd (osub a c) b) = some (oadd a b) := by
    have ha := oadd?_assoc c (osub a c) b
    rw [h1, h2, Option.bind_some] at ha; exact ha.symm
  have h_subb_eq : (oadd? (osub b d) d).bind (fun y ↦ oadd? (osub a c) y) =
      some (oadd (osub a c) b) := by
    rw [oadd?_comm (osub b d) d, osub_spec hdb, Option.bind_some, h2]
  have h_sum_d : oadd? (oadd (osub a c) (osub b d)) d = some (oadd (osub a c) b) := by
    have hb := oadd?_assoc (osub a c) (osub b d) d
    rw [oadd?_eq_some hsub, Option.bind_some] at hb; exact hb.trans h_subb_eq
  have h_R_some : oadd? (oadd (osub a c) (osub b d)) (oadd c d) = some (oadd a b) := by
    have hc := oadd?_assoc (oadd (osub a c) (osub b d)) d c
    rw [h_sum_d, Option.bind_some, oadd?_comm (oadd (osub a c) b) c] at hc
    rw [oadd?_comm d c, oadd?_eq_some hcd, Option.bind_some] at hc
    rw [← hc, h_c_acb]
  obtain ⟨hR_ortho, hR_eq⟩ := oadd?_eq_some_iff.mp h_R_some
  exact ⟨hsub, oadd_right_cancel hL_ortho hR_ortho (hL_eq.trans hR_eq.symm)⟩

end EffectAlgebras

/-! ### 2. Effect Algebra Tensor Product and Bifunctoriality -/

section EATensorSection

/-- Universal property of the tensor product `EATensor E F`: every bihomomorphism
`β : EABihom E F G` factors uniquely through `EATensor.bihom E F`. -/
theorem eaTensor_universal {E : Type u} {F : Type v} {G : Type w}
    [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra G] (β : EABihom E F G) :
    ∃! h : EffectAlgebraHom (EATensor E F) G,
      ∀ (a : E) (b : F), h (EATensor.tmul a b) = β a b :=
  ⟨EATensor.lift β, EATensor.lift_tmul β, fun _ hk ↦ EATensor.lift_unique β _ hk⟩

/-- Simple-tensor orthosum decomposition (Dvurečenskij–Pulmannová, Thm. 4.2.2): every element
`c : EATensor E F` is a finite orthogonal sum `ListOrthoSum` of pure tensors
`EATensor.tmul (a i) (b i)`. -/
theorem eaTensor_exists_listOrthoSum {E : Type u} {F : Type v}
    [EffectAlgebra E] [EffectAlgebra F] (c : EATensor E F) :
    ∃ (n : ℕ) (a : Fin n → E) (b : Fin n → F),
      ListOrthoSum (List.ofFn fun i ↦ EATensor.tmul (a i) (b i)) c := by
  obtain ⟨xs, hxs⟩ := EATensor.exists_listOrthoSum_tmul c
  refine ⟨xs.length, fun i ↦ (xs[i]).1, fun i ↦ (xs[i]).2, ?_⟩
  have hmap : (List.ofFn fun i : Fin xs.length ↦ EATensor.tmul (xs[i]).1 (xs[i]).2) =
      xs.map (fun p ↦ EATensor.tmul p.1 p.2) := by
    simpa using List.ofFn_getElem_eq_map xs (fun p ↦ EATensor.tmul p.1 p.2)
  exact hmap.symm ▸ hxs

/-- Bifunctoriality diagram (eq. `diag:bifunctors`): `EATensor.mapHom g h` is the unique
effect algebra homomorphism making `(g × h) ≫ tmul = tmul ≫ (g ⊗ h)` commute. -/
theorem eaTensor_bifunctor_diag {E₁ : Type u} {E₂ : Type v} {F₁ : Type w} {F₂ : Type*}
    [EffectAlgebra E₁] [EffectAlgebra E₂] [EffectAlgebra F₁] [EffectAlgebra F₂]
    (g : EffectAlgebraHom E₁ E₂) (h : EffectAlgebraHom F₁ F₂) :
    (∀ (a : E₁) (b : F₁),
        EATensor.mapHom g h (EATensor.tmul a b) = EATensor.tmul (g a) (h b)) ∧
      ∀ k : EffectAlgebraHom (EATensor E₁ F₁) (EATensor E₂ F₂),
        (∀ (a : E₁) (b : F₁), k (EATensor.tmul a b) = EATensor.tmul (g a) (h b)) →
          k = EATensor.mapHom g h :=
  ⟨EATensor.mapHom_tmul g h, fun _ hk ↦
    EATensor.hom_ext fun a b ↦ (hk a b).trans (EATensor.mapHom_tmul g h a b).symm⟩

/-- `EATensor.mapHom` preserves identity morphisms. -/
@[simp]
theorem eaTensor_mapHom_id (E F : Type u) [EffectAlgebra E] [EffectAlgebra F] :
    EATensor.mapHom (EffectAlgebraHom.id : EffectAlgebraHom E E)
        (EffectAlgebraHom.id : EffectAlgebraHom F F) =
      EffectAlgebraHom.id :=
  EATensor.hom_ext fun a b ↦ by simp

/-- `EATensor.mapHom` preserves composition in both arguments simultaneously. -/
theorem eaTensor_mapHom_comp {E₁ E₂ E₃ F₁ F₂ F₃ : Type*}
    [EffectAlgebra E₁] [EffectAlgebra E₂] [EffectAlgebra E₃]
    [EffectAlgebra F₁] [EffectAlgebra F₂] [EffectAlgebra F₃]
    (g₁ : EffectAlgebraHom E₁ E₂) (g₂ : EffectAlgebraHom E₂ E₃)
    (h₁ : EffectAlgebraHom F₁ F₂) (h₂ : EffectAlgebraHom F₂ F₃) :
    EATensor.mapHom (g₂.comp g₁) (h₂.comp h₁) =
      (EATensor.mapHom g₂ h₂).comp (EATensor.mapHom g₁ h₁) :=
  EATensor.hom_ext fun a b ↦ by simp

/-- For any fixed `E : EffectCat.{u}`, left tensoring `E ⊗ -` defines an endofunctor on
`EffectCat.{u}`. -/
@[expose] noncomputable def eaTensorLeftFunctor (E : EffectCat.{u}) :
    EffectCat.{u} ⥤ EffectCat.{u} :=
  MonoidalCategory.tensorLeft E

/-- Definitional characterization of `eaTensorLeftFunctor`. -/
theorem eaTensorLeftFunctor_def (E : EffectCat.{u}) :
    eaTensorLeftFunctor E = MonoidalCategory.tensorLeft E := rfl

end EATensorSection

/-! ### 3. Semi-Cocartesian Monoidal Categories and `ι` -/

section SemiCocartesian

open MonoidalCategory

/-- In `EffectCat.{u}`, the monoidal unit `𝟙_ EffectCat.{u}` (= `twoObj.{u}`) is initial. -/
noncomputable def ea_tensorUnit_isInitial : Limits.IsInitial (𝟙_ EffectCat.{u}) :=
  EffectCat.tensorUnit_def.{u} ▸ EffectCat.twoInitial.{u}

/-- In `POGUnitCat.{u}`, the monoidal unit `𝟙_ POGUnitCat.{u}` (= `uliftIntUnitalPOGroup.{u}`)
is initial. -/
noncomputable def upog_tensorUnit_isInitial : Limits.IsInitial (𝟙_ POGUnitCat.{u}) :=
  POGUnitCat.tensorUnit_def.{u} ▸ POGUnitCat.uliftIntInitial.{u}

/-- The canonical semi-cocartesian inclusion `ι_{A, B} : A ⟶ A ⊗ B` in a monoidal category `C`
whose monoidal unit `𝟙_ C` is initial (Definition `def:iota`, eq. `eq:iota`):
`ι_{A, B} = (ρ_ A).inv ≫ (A ◁ !_ B)`. -/
@[expose] noncomputable def semiCocartesianIota {C : Type*} [Category C] [MonoidalCategory C]
    (hI : Limits.IsInitial (𝟙_ C)) (A B : C) : A ⟶ A ⊗ B :=
  (ρ_ A).inv ≫ (A ◁ hI.to B)

/-- Definitional formula for `semiCocartesianIota`. -/
theorem semiCocartesianIota_def {C : Type*} [Category C] [MonoidalCategory C]
    (hI : Limits.IsInitial (𝟙_ C)) (A B : C) :
    semiCocartesianIota hI A B = (ρ_ A).inv ≫ (A ◁ hI.to B) := rfl

/-- Naturality of `semiCocartesianIota` in the second argument `B`. -/
@[reassoc]
theorem semiCocartesianIota_natural_right {C : Type*} [Category C] [MonoidalCategory C]
    (hI : Limits.IsInitial (𝟙_ C)) (A : C) {B B' : C} (g : B ⟶ B') :
    semiCocartesianIota hI A B ≫ (A ◁ g) = semiCocartesianIota hI A B' := by
  dsimp only [semiCocartesianIota]
  rw [Category.assoc, ← whiskerLeft_comp, hI.hom_ext (hI.to B ≫ g) (hI.to B')]

/-- Naturality of `semiCocartesianIota` in the first argument `A`. -/
@[reassoc]
theorem semiCocartesianIota_natural_left {C : Type*} [Category C] [MonoidalCategory C]
    (hI : Limits.IsInitial (𝟙_ C)) {A A' : C} (f : A ⟶ A') (B : C) :
    f ≫ semiCocartesianIota hI A' B = semiCocartesianIota hI A B ≫ (f ▷ B) := by
  dsimp only [semiCocartesianIota]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange, Category.assoc]

/-- Simultaneous bifunctorial naturality of `semiCocartesianIota`. -/
@[reassoc]
theorem semiCocartesianIota_natural {C : Type*} [Category C] [MonoidalCategory C]
    (hI : Limits.IsInitial (𝟙_ C)) {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    f ≫ semiCocartesianIota hI A' B' = semiCocartesianIota hI A B ≫ (f ⊗ₘ g) := by
  rw [tensorHom_def, ← Category.assoc, ← semiCocartesianIota_natural_left, Category.assoc,
    semiCocartesianIota_natural_right]

/-- Specialization of `semiCocartesianIota` at `B = 𝟙_ C`: `ι_{A, I} = ρ_A⁻¹`. -/
@[simp]
theorem semiCocartesianIota_id_unit {C : Type*} [Category C] [MonoidalCategory C]
    (hI : Limits.IsInitial (𝟙_ C)) (A : C) :
    semiCocartesianIota hI A (𝟙_ C) = (ρ_ A).inv := by
  dsimp only [semiCocartesianIota]
  rw [hI.hom_ext (hI.to (𝟙_ C)) (𝟙 (𝟙_ C)), whiskerLeft_id, Category.comp_id]

/-- Canonical semi-cocartesian inclusion `ι_{E, F} : E ⟶ E ⊗ F` in `EffectCat.{u}`. -/
@[expose] noncomputable def eaIota (E F : EffectCat.{u}) : E ⟶ E ⊗ F :=
  semiCocartesianIota ea_tensorUnit_isInitial.{u} E F

/-- Definitional formula for `eaIota`. -/
theorem eaIota_def (E F : EffectCat.{u}) :
    eaIota E F = semiCocartesianIota ea_tensorUnit_isInitial.{u} E F := rfl

open scoped Order.EffectAlgebra.Instances in
/-- Explicit action of `eaIota E F` on elements: `a ↦ a ⊗ 1`. -/
@[simp, grind =]
theorem eaIota_apply (E F : EffectCat.{u}) (a : E) :
    eaIota E F a = Order.EATensor.tmul a (1 : F) := by
  dsimp only [eaIota, semiCocartesianIota]
  rw [EffectCat.comp_apply, EffectCat.rightUnitor_inv_apply, EffectCat.whiskerLeft_tmul]
  have h1 : (⟨true⟩ : ULift.{u} Bool) = (1 : EffectCat.twoObj.{u}) := by
    rw [EffectAlgebra.uliftBool_one]
  rw [h1]
  have hmap : (ea_tensorUnit_isInitial.{u}.to F) (1 : 𝟙_ EffectCat.{u}) = (1 : F) :=
    (ea_tensorUnit_isInitial.{u}.to F).hom.map_one
  exact congrArg (Order.EATensor.tmul a) hmap

/-- Canonical semi-cocartesian inclusion `ι_{A, B} : A ⟶ A ⊗ B` in `POGUnitCat.{u}`. -/
@[expose] noncomputable def upogIota (A B : POGUnitCat.{u}) : A ⟶ A ⊗ B :=
  semiCocartesianIota upog_tensorUnit_isInitial.{u} A B

/-- Definitional formula for `upogIota`. -/
theorem upogIota_def (A B : POGUnitCat.{u}) :
    upogIota A B = semiCocartesianIota upog_tensorUnit_isInitial.{u} A B := rfl

/-- Explicit action of `upogIota A B` on elements: `a ↦ a ⊗ v`, where `v` is the order unit of
`B`. -/
@[simp, grind =]
theorem upogIota_apply (A B : POGUnitCat.{u}) (a : A) :
    upogIota A B a = Order.POGTensor.tmul a (B : UnitalPOGroup.{u}).unit := by
  dsimp only [upogIota, semiCocartesianIota]
  rw [POGUnitCat.comp_apply, POGUnitCat.rightUnitor_inv_apply, POGUnitCat.whiskerLeft_tmul]
  have hmap :
      (upog_tensorUnit_isInitial.{u}.to B) (uliftIntUnitalPOGroup.{u}.unit) =
        (B : UnitalPOGroup.{u}).unit :=
    (upog_tensorUnit_isInitial.{u}.to B).hom.map_unit
  exact congrArg (Order.POGTensor.tmul a) hmap

end SemiCocartesian

/-! ### 4. Monoidal Functors (`defn:monoidalFunctor`) -/

section MonoidalFunctors

open MonoidalCategory Functor.LaxMonoidal

variable {C : Type*} [Category C] [MonoidalCategory C]
  {D : Type*} [Category D] [MonoidalCategory D]

/-- Left unitality diagram (eq. `eq:unital`, left square) for a `LaxMonoidal` functor `F`:
`(ε F ⊗ₘ 𝟙 (F.obj A)) ≫ μ F (𝟙_ C) A ≫ F.map (λ_ A).hom = (λ_ (F.obj A)).hom`. -/
theorem laxMonoidal_left_unitality (F : C ⥤ D) [F.LaxMonoidal] (A : C) :
    (ε F ⊗ₘ 𝟙 (F.obj A)) ≫ μ F (𝟙_ C) A ≫ F.map (λ_ A).hom = (λ_ (F.obj A)).hom := by
  simp [tensorHom_id]

/-- Right unitality diagram (eq. `eq:unital`, right square) for a `LaxMonoidal` functor `F`:
`(𝟙 (F.obj A) ⊗ₘ ε F) ≫ μ F A (𝟙_ C) ≫ F.map (ρ_ A).hom = (ρ_ (F.obj A)).hom`. -/
theorem laxMonoidal_right_unitality (F : C ⥤ D) [F.LaxMonoidal] (A : C) :
    (𝟙 (F.obj A) ⊗ₘ ε F) ≫ μ F A (𝟙_ C) ≫ F.map (ρ_ A).hom = (ρ_ (F.obj A)).hom := by
  simp [id_tensorHom]

/-- Associativity pentagon/hexagon diagram (eq. `eq:asso`) for a `LaxMonoidal` functor `F`. -/
theorem laxMonoidal_associativity (F : C ⥤ D) [F.LaxMonoidal] (A B C' : C) :
    (μ F A B ⊗ₘ 𝟙 (F.obj C')) ≫ μ F (A ⊗ B) C' ≫ F.map (α_ A B C').hom =
      (α_ (F.obj A) (F.obj B) (F.obj C')).hom ≫
        (𝟙 (F.obj A) ⊗ₘ μ F B C') ≫ μ F A (B ⊗ C') := by
  simp [tensorHom_id, id_tensorHom]

/-- Naturality of the lax tensorator `μ F` with respect to pairs of morphisms `(f, g)`. -/
theorem laxMonoidal_naturality (F : C ⥤ D) [F.LaxMonoidal] {A A' B B' : C}
    (f : A ⟶ A') (g : B ⟶ B') :
    (F.map f ⊗ₘ F.map g) ≫ μ F A' B' = μ F A B ≫ F.map (f ⊗ₘ g) :=
  Functor.LaxMonoidal.μ_natural F f g

/-- A lax monoidal functor `F` whose unit map `ε F` and tensorator `μ F X Y` are isomorphisms
upgrades to a strong monoidal functor `F.Monoidal` (`CategoryTheory.Functor.Monoidal`). -/
@[instance_reducible]
noncomputable def monoidalOfLaxMonoidalIsIso (F : C ⥤ D) [F.LaxMonoidal]
    [IsIso (ε F)] [∀ X Y : C, IsIso (μ F X Y)] : F.Monoidal :=
  Functor.Monoidal.ofLaxMonoidal F

/-- A functor `F` admits a strong monoidal structure `F.Monoidal` if and only if it admits a
`F.LaxMonoidal` structure whose unit `ε F` and tensorators `μ F X Y` are all isomorphisms. -/
theorem nonempty_monoidal_iff_laxMonoidal_isIso (F : C ⥤ D) :
    Nonempty F.Monoidal ↔
      ∃ _ : F.LaxMonoidal, IsIso (ε F) ∧ ∀ X Y : C, IsIso (μ F X Y) :=
  ⟨fun ⟨_⟩ ↦ ⟨inferInstance, inferInstance, fun _ _ ↦ inferInstance⟩,
    fun ⟨_, _, _⟩ ↦ ⟨Functor.Monoidal.ofLaxMonoidal F⟩⟩

end MonoidalFunctors

/-! ### 5. Coslice Categories and Finality Criterion (`lem:final`) -/

section Finality

/-- Equivalence between Mathlib's `Functor.Final F` and pointwise connectedness of every coslice
(`StructuredArrow d F`). -/
theorem final_iff_forall_isConnected {E : Type*} [Category E] {D : Type*} [Category D]
    (F : E ⥤ D) :
    Functor.Final F ↔ ∀ d : D, IsConnected (StructuredArrow d F) :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- Coslice finality criterion for `Type u`-valued functors (Lemma `lem:final`): for small
categories `E` and `D` and `F : E ⥤ D`, every coslice `StructuredArrow d F` is connected if and
only if `colimit.pre G F` is an isomorphism for every `G : D ⥤ Type u`. -/
theorem final_iff_forall_colimit_pre_isIso {E D : Type u} [Category.{u} E] [Category.{u} D]
    (F : E ⥤ D) :
    (∀ d : D, IsConnected (StructuredArrow d F)) ↔
      (∀ G : D ⥤ Type u, IsIso (Limits.colimit.pre G F)) :=
  (final_iff_forall_isConnected F).symm.trans (Functor.final_iff_isIso_colimit_pre F)

/-- Forward colimit-preservation property of any final functor `F` into an arbitrary target
category `C`: if `colimit G` exists, then `colimit (F ⋙ G)` exists and `colimit.pre G F` is an
isomorphism. -/
theorem final_comp_hasColimit_and_isIso_pre {E : Type*} [Category E] {D : Type*} [Category D]
    (F : E ⥤ D) [Functor.Final F] {C : Type v} [Category.{w} C]
    (G : D ⥤ C) [Limits.HasColimit G] :
    Limits.HasColimit (F ⋙ G) ∧ ∀ [Limits.HasColimit (F ⋙ G)], IsIso (Limits.colimit.pre G F) :=
  ⟨inferInstance, @fun _ ↦ by convert Functor.Final.colimit_pre_isIso (G := G) F⟩

/-- Auxiliary small induced category over `D` carrying `PUnit`,
`colimit (F ⋙ coyoneda.obj (op d))`, and `(d ⟶ ·)` in `Type u`, used to transfer finality from
small target categories `C : Type u`. -/
private noncomputable def coyonedaSliceObj {E D : Type u} [Category.{u} E] [Category.{u} D]
    (F : E ⥤ D) (d : D) : (Unit ⊕ Unit) ⊕ D → Type u
  | .inl (.inl ()) => PUnit
  | .inl (.inr ()) => Limits.colimit (F ⋙ coyoneda.obj (Opposite.op d))
  | .inr d' => d ⟶ d'

/-- Finality characterization by colimit preservation across small target categories
`C : Type u` (Lemma `lem:final` combined with the definition of final functor). -/
theorem final_iff_forall_hasColimit_and_colimit_pre_isIso {E D : Type u}
    [Category.{u} E] [Category.{u} D] (F : E ⥤ D) :
    Functor.Final F ↔
      ∀ (C : Type u) [Category.{u} C] (G : D ⥤ C) [Limits.HasColimit G],
        Limits.HasColimit (F ⋙ G) ∧
          ∀ [Limits.HasColimit (F ⋙ G)], IsIso (Limits.colimit.pre G F) := by
  refine ⟨fun _ C _ G _ ↦ final_comp_hasColimit_and_isIso_pre F G, fun h ↦ ?_⟩
  refine Functor.final_of_colimit_comp_coyoneda_iso_pUnit F fun d ↦ ?_
  let obj := coyonedaSliceObj F d
  let G : D ⥤ InducedCategory (Type u) obj := {
    obj d' := .inr d'
    map {x y} f := InducedCategory.homMk ((coyoneda.obj (Opposite.op d)).map f)
  }
  let coconeG : Limits.Cocone G := {
    pt := .inl (.inl ())
    ι := {
      app d' := InducedCategory.homMk (TypeCat.ofHom fun _ ↦ PUnit.unit)
      naturality _ _ _ := by apply InducedCategory.hom_ext; ext; rfl
    }
  }
  have isColimG : Limits.IsColimit coconeG := {
    desc s := InducedCategory.homMk (TypeCat.ofHom fun _ ↦ (s.ι.app d).hom (𝟙 d))
    fac s j := by
      apply InducedCategory.hom_ext; ext (f : d ⟶ j)
      have h1 : (s.ι.app d).hom (𝟙 d) = ((G.map f ≫ s.ι.app j).hom) (𝟙 d) :=
        congrArg (fun m ↦ m.hom (𝟙 d)) (s.w f).symm
      have h2 : ((G.map f ≫ s.ι.app j).hom) (𝟙 d) = (s.ι.app j).hom ((G.map f).hom (𝟙 d)) := rfl
      have h3 : (G.map f).hom (𝟙 d) = f := Category.id_comp f
      exact h1.trans (h2.trans (congrArg (s.ι.app j).hom h3))
    uniq s m hm := by
      apply InducedCategory.hom_ext; ext ⟨⟩
      exact congrArg (fun k ↦ k (𝟙 d)) (congrArg InducedCategory.Hom.hom (hm d))
  }
  have _ : Limits.HasColimit G := ⟨⟨coconeG, isColimG⟩⟩
  obtain ⟨_, hiso⟩ := h (InducedCategory (Type u) obj) G
  let coconeFG : Limits.Cocone (F ⋙ G) := {
    pt := .inl (.inr ())
    ι := {
      app e := InducedCategory.homMk (Limits.colimit.ι (F ⋙ coyoneda.obj (Opposite.op d)) e)
      naturality e₁ e₂ u :=
        InducedCategory.hom_ext (Limits.colimit.w (F ⋙ coyoneda.obj (Opposite.op d)) u)
    }
  }
  let descCoconeFG (s : Limits.Cocone (F ⋙ G)) :
      Limits.Cocone (F ⋙ coyoneda.obj (Opposite.op d)) := {
    pt := obj s.pt
    ι := {
      app e := (s.ι.app e).hom
      naturality _ _ u := congrArg InducedCategory.Hom.hom (s.ι.naturality u)
    }
  }
  have isColimFG : Limits.IsColimit coconeFG := {
    desc s := InducedCategory.homMk
      (Limits.colimit.desc (F ⋙ coyoneda.obj (Opposite.op d)) (descCoconeFG s))
    fac s e := InducedCategory.hom_ext (Limits.colimit.ι_desc (descCoconeFG s) e)
    uniq s m hm := by
      apply InducedCategory.hom_ext; apply Limits.colimit.hom_ext; intro e
      exact (congrArg InducedCategory.Hom.hom (hm e)).trans
        (Limits.colimit.ι_desc (descCoconeFG s) e).symm
  }
  have _ : IsIso (Limits.colimit.pre G F) := hiso
  exact (inducedFunctor obj).mapIso
    ((Limits.colimit.isoColimitCocone ⟨coconeFG, isColimFG⟩).symm ≪≫
      asIso (Limits.colimit.pre G F) ≪≫
      Limits.colimit.isoColimitCocone ⟨coconeG, isColimG⟩)

end Finality

end Papers.arxiv_2503_01365
