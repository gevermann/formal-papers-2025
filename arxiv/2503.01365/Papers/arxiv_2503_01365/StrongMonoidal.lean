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

public import Papers.arxiv_2503_01365.AdjunctionSquare

/-!
# Strong Monoidality of the Universal Group Functor (Section 6 of Lachman, arXiv:2503.01365v1)

This module formalizes Section 6 ("Construction of universal group `Gr` is strong monoidal") of
Dominik Lachman's *Tensor Product in the Category of Effect Algebras* on canonical `Mathlib` and
`PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Declarations

* **Canonical comparison morphisms (`prop:greatDeal`, `eq:unitality`)**: `gammaComparison`,
  `gammaComparison_ofGr_tmul` (`eq:deter`), `gammaComparison_natural`,
  `gammaComparison_left_unitality`, and `gammaComparison_right_unitality`.
* **Coslice natural transformation (`diag:cos`, `eq:defGammaE`)**: `gammaComparisonNatTrans` and
  `gammaComparisonNatTrans_app_right`.
* **Conjugate natural transformations (`thm:conjugation`, `thm:criOfCon`)**:
  `conjugate_natTrans_iso` and `conjugate_criterion_iff` (`diag:criOfCon`).
* **Conjugacy and invertibility (`prop:isConv`, `diag:criOfC`)**:
  `gammaComparisonNatTrans_conjugate_betaNatIso`, `isIso_gammaComparisonNatTrans`,
  `isIso_gammaComparison`, and `grTensorIso_hom_eq_gammaComparison`.
* **Strong monoidal structure (`def:grIsMonoidal`, `eq:mu`)**: `grMonoidal`, `grMonoidal_ε`,
  `grMonoidal_μ_ofGr_tmul`, `grMonoidal_δ_eq_gammaComparison`, and `gr_isStrongMonoidal`.
-/

public section

namespace Papers.arxiv_2503_01365

open Order GeneralizedEffectAlgebra CategoryTheory MonoidalCategory

universe u

/-! ### 1. The Comparison Morphism `γ_{E,F} : Gr(E ⊗ F) ⟶ Gr(E) ⊗ Gr(F)` (`prop:greatDeal`) -/

section GammaComparison

private lemma pogTensor_tmul_le_unit {A B : UnitalPOGroup.{u}} {a : A} {b : B}
    (ha0 : 0 ≤ a) (ha1 : a ≤ A.unit) (hb1 : b ≤ B.unit) :
    POGTensor.tmul a b ≤ (POGTensor A B).unit := by
  have h1 : POGTensor.tmul a b ≤ POGTensor.tmul a B.unit := by
    rw [← sub_nonneg, ← POGTensor.tmul_sub_right]
    exact POGTensor.tmul_nonneg ha0 (sub_nonneg.mpr hb1)
  have h2 : POGTensor.tmul a B.unit ≤ POGTensor.tmul A.unit B.unit := by
    rw [← sub_nonneg, ← POGTensor.tmul_sub_left]
    exact POGTensor.tmul_nonneg (sub_nonneg.mpr ha1) B.isOrderUnit_unit.nonneg
  exact (h1.trans h2).trans_eq (POGTensor.tmul_unit A B)

private noncomputable def intervalPOGTensorBihom (E F : EffectCat.{u}) :
    EABihom (POInterval (Order.universalGroup E).toPointedPOGroup)
      (POInterval (Order.universalGroup F).toPointedPOGroup)
      (POInterval
        (POGTensor (Order.universalGroup E) (Order.universalGroup F)).toPointedPOGroup) where
  toFun a b :=
    ⟨POGTensor.tmul a.val b.val, POGTensor.tmul_nonneg a.nonneg b.nonneg,
      pogTensor_tmul_le_unit a.nonneg a.le_point b.le_point⟩
  map_oadd?_left' {a₁ a₂ s} b h := by
    obtain ⟨_, hs⟩ := POInterval.oadd?_eq_some_iff.mp h
    have hle : POGTensor.tmul a₁.val b.val + POGTensor.tmul a₂.val b.val ≤
        (POGTensor (Order.universalGroup E) (Order.universalGroup F)).unit := by
      rw [← POGTensor.tmul_add_left, ← hs]
      exact pogTensor_tmul_le_unit s.nonneg s.le_point b.le_point
    exact POInterval.oadd?_eq_some_iff.mpr
      ⟨hle, by dsimp only; rw [← POGTensor.tmul_add_left, hs]⟩
  map_oadd?_right' a {b₁ b₂ s} h := by
    obtain ⟨_, hs⟩ := POInterval.oadd?_eq_some_iff.mp h
    have hle : POGTensor.tmul a.val b₁.val + POGTensor.tmul a.val b₂.val ≤
        (POGTensor (Order.universalGroup E) (Order.universalGroup F)).unit := by
      rw [← POGTensor.tmul_add_right, ← hs]
      exact pogTensor_tmul_le_unit a.nonneg a.le_point s.le_point
    exact POInterval.oadd?_eq_some_iff.mpr
      ⟨hle, by dsimp only; rw [← POGTensor.tmul_add_right, hs]⟩
  map_one_one' := POInterval.ext <| by
    change POGTensor.tmul
        ((1 : POInterval (Order.universalGroup E).toPointedPOGroup) : Order.universalGroup E)
        ((1 : POInterval (Order.universalGroup F).toPointedPOGroup) : Order.universalGroup F) =
      ((1 : POInterval
        (POGTensor (Order.universalGroup E) (Order.universalGroup F)).toPointedPOGroup) :
        POGTensor (Order.universalGroup E) (Order.universalGroup F))
    rw [POInterval.coe_one, POInterval.coe_one, POInterval.coe_one]
    exact POGTensor.tmul_unit _ _

private lemma universalGroupFunctor_map_ofGr {A B : EffectCat.{u}} (k : A ⟶ B) (a : A) :
    Order.universalGroupFunctor.{u}.map k (Order.universalGroup.ofGr A a) =
      Order.universalGroup.ofGr B (k a) := by
  have h := congrArg
    (fun m : Order.universalGroupFunctor.{u}.obj A ⟶
        Order.universalGroupFunctor.{u}.obj B ↦
      m (Order.universalGroup.ofGr A a))
    (Order.universalGroupFunctor_map k)
  exact h.trans (Order.universalGroup.mapHom_ofGr k.hom a)

private lemma grMundiciAdjunction_unit_app_val (E : EffectCat.{u}) (x : E) :
    (grMundiciAdjunction.{u}.unit.app E x).val = Order.universalGroup.ofGr E x := by
  have h := congrArg
    (fun k : E ⟶ Order.mundiciFunctor.{u}.obj (Order.universalGroupFunctor.{u}.obj E) ↦
      POInterval.val (k x))
    (grMundiciAdjunction_unit_app E)
  exact h.trans (Order.universalGroup.unitHom_coe E x)

private lemma grMundiciAdjunction_counit_app_ofGr (B : POGUnitCat.{u})
    (v : Order.mundiciFunctor.{u}.obj B) :
    grMundiciAdjunction.{u}.counit.app B
        (Order.universalGroup.ofGr (Order.mundiciFunctor.{u}.obj B) v) =
      v.val := by
  have h1 := congrArg
    (fun m : Order.universalGroupFunctor.{u}.obj (Order.mundiciFunctor.{u}.obj B) ⟶ B ↦
      m (Order.universalGroup.ofGr (Order.mundiciFunctor.{u}.obj B) v))
    (grMundiciAdjunction_counit_app B)
  have h2 :
      (POGUnitCat.ofHom (Order.universalGroup.lift
          (EffectAlgebraHom.id (E := POInterval B.toPointedPOGroup))))
        (Order.universalGroup.ofGr (Order.mundiciFunctor.{u}.obj B) v) =
      (Order.universalGroup.lift
          (EffectAlgebraHom.id (E := POInterval B.toPointedPOGroup)))
        (Order.universalGroup.ofGr (POInterval B.toPointedPOGroup) v) := rfl
  have h3 := Order.universalGroup.lift_ofGr
    (EffectAlgebraHom.id (E := POInterval B.toPointedPOGroup)) v
  have h4 := congrArg POInterval.val (Order.EffectAlgebraHom.id_apply v)
  exact h1.trans (h2.trans (h3.trans h4))

/-- Canonical comparison morphism `γ_{E,F} : Gr(E ⊗ F) ⟶ Gr(E) ⊗ Gr(F)` (`prop:greatDeal`,
eq. `eq:natDirection`), constructed in four steps by restricting `POGTensor.bihom` to Mundici
intervals (`eq:al1`), lifting along `EATensor`, precomposing with `η_E ⊗ₘ η_F`, and transposing
under `Gr ⊣ Γ`. -/
noncomputable def gammaComparison (E F : EffectCat.{u}) :
    Order.universalGroupFunctor.{u}.obj (E ⊗ F) ⟶
      Order.universalGroupFunctor.{u}.obj E ⊗ Order.universalGroupFunctor.{u}.obj F :=
  let liftedEA :
      Order.mundiciFunctor.{u}.obj (Order.universalGroupFunctor.{u}.obj E) ⊗
        Order.mundiciFunctor.{u}.obj (Order.universalGroupFunctor.{u}.obj F) ⟶
        Order.mundiciFunctor.{u}.obj
          (Order.universalGroupFunctor.{u}.obj E ⊗ Order.universalGroupFunctor.{u}.obj F) :=
    EffectCat.ofHom (EATensor.lift (intervalPOGTensorBihom E F))
  let precompEA :
      E ⊗ F ⟶
        Order.mundiciFunctor.{u}.obj
          (Order.universalGroupFunctor.{u}.obj E ⊗ Order.universalGroupFunctor.{u}.obj F) :=
    (grMundiciAdjunction.{u}.unit.app E ⊗ₘ grMundiciAdjunction.{u}.unit.app F) ≫ liftedEA
  (grMundiciAdjunction.{u}.homEquiv (E ⊗ F)
    (Order.universalGroupFunctor.{u}.obj E ⊗ Order.universalGroupFunctor.{u}.obj F)).symm
    precompEA

/-- Evaluation of `gammaComparison E F` on pure-tensor generators (`eq:deter`):
`γ_{E,F}([x ⊗ y]) = [x] ⊗ [y]`. -/
@[simp, grind =] theorem gammaComparison_ofGr_tmul (E F : EffectCat.{u}) (x : E) (y : F) :
    gammaComparison E F (Order.universalGroup.ofGr _ (Order.EATensor.tmul x y)) =
      Order.POGTensor.tmul (Order.universalGroup.ofGr E x) (Order.universalGroup.ofGr F y) := by
  let B : POGUnitCat.{u} :=
    Order.universalGroupFunctor.{u}.obj E ⊗ Order.universalGroupFunctor.{u}.obj F
  let liftedEA :
      Order.mundiciFunctor.{u}.obj (Order.universalGroupFunctor.{u}.obj E) ⊗
        Order.mundiciFunctor.{u}.obj (Order.universalGroupFunctor.{u}.obj F) ⟶
        Order.mundiciFunctor.{u}.obj B :=
    EffectCat.ofHom (EATensor.lift (intervalPOGTensorBihom E F))
  let precompEA : E ⊗ F ⟶ Order.mundiciFunctor.{u}.obj B :=
    (grMundiciAdjunction.{u}.unit.app E ⊗ₘ grMundiciAdjunction.{u}.unit.app F) ≫ liftedEA
  have hhom : gammaComparison E F =
      Order.universalGroupFunctor.{u}.map precompEA ≫ grMundiciAdjunction.{u}.counit.app B :=
    grMundiciAdjunction.{u}.homEquiv_counit (E ⊗ F) B precompEA
  have h1 := congrArg
    (fun m : Order.universalGroupFunctor.{u}.obj (E ⊗ F) ⟶ B ↦
      m (Order.universalGroup.ofGr _ (Order.EATensor.tmul x y)))
    hhom
  have h2 := POGUnitCat.comp_apply
    (Order.universalGroupFunctor.{u}.map precompEA)
    (grMundiciAdjunction.{u}.counit.app B)
    (Order.universalGroup.ofGr _ (Order.EATensor.tmul x y))
  have h3 := congrArg (grMundiciAdjunction.{u}.counit.app B)
    (universalGroupFunctor_map_ofGr precompEA (Order.EATensor.tmul x y))
  have h4 := grMundiciAdjunction_counit_app_ofGr B (precompEA (Order.EATensor.tmul x y))
  have hp1 : precompEA (Order.EATensor.tmul x y) =
      liftedEA ((grMundiciAdjunction.{u}.unit.app E ⊗ₘ grMundiciAdjunction.{u}.unit.app F)
        (Order.EATensor.tmul x y)) :=
    EffectCat.comp_apply
      (grMundiciAdjunction.{u}.unit.app E ⊗ₘ grMundiciAdjunction.{u}.unit.app F)
      liftedEA (Order.EATensor.tmul x y)
  have hp2 := congrArg liftedEA (EffectCat.tensorHom_tmul
    (grMundiciAdjunction.{u}.unit.app E) (grMundiciAdjunction.{u}.unit.app F) x y)
  have hp3 : liftedEA (Order.EATensor.tmul (grMundiciAdjunction.{u}.unit.app E x)
        (grMundiciAdjunction.{u}.unit.app F y)) =
      intervalPOGTensorBihom E F
        (grMundiciAdjunction.{u}.unit.app E x) (grMundiciAdjunction.{u}.unit.app F y) :=
    EATensor.lift_tmul (intervalPOGTensorBihom E F)
      (grMundiciAdjunction.{u}.unit.app E x) (grMundiciAdjunction.{u}.unit.app F y)
  have hp4 : (intervalPOGTensorBihom E F
        (grMundiciAdjunction.{u}.unit.app E x) (grMundiciAdjunction.{u}.unit.app F y)).val =
      Order.POGTensor.tmul
        (grMundiciAdjunction.{u}.unit.app E x).val
        (grMundiciAdjunction.{u}.unit.app F y).val := rfl
  have hp5 := congrArg₂ Order.POGTensor.tmul
    (grMundiciAdjunction_unit_app_val E x) (grMundiciAdjunction_unit_app_val F y)
  have hp : (precompEA (Order.EATensor.tmul x y)).val =
      Order.POGTensor.tmul (Order.universalGroup.ofGr E x) (Order.universalGroup.ofGr F y) :=
    (congrArg POInterval.val (hp1.trans (hp2.trans hp3))).trans (hp4.trans hp5)
  exact h1.trans (h2.trans (h3.trans (h4.trans hp)))

private lemma pogUnitHom_universalGroup_ext {E : EffectCat.{u}} {B : POGUnitCat.{u}}
    {f g : Order.universalGroupFunctor.{u}.obj E ⟶ B}
    (h : ∀ x : E, f (Order.universalGroup.ofGr E x) = g (Order.universalGroup.ofGr E x)) :
    f = g := by
  refine POGUnitCat.ext fun z ↦ ?_
  exact Order.universalGroup.eq_of_eq_on_ofGr f.hom g.hom (fun a ↦ h a) z

private lemma pogUnitHom_universalGroup_tensor_ext {E F : EffectCat.{u}} {B : POGUnitCat.{u}}
    {f g : Order.universalGroupFunctor.{u}.obj (E ⊗ F) ⟶ B}
    (h : ∀ (x : E) (y : F),
      f (Order.universalGroup.ofGr _ (Order.EATensor.tmul x y)) =
        g (Order.universalGroup.ofGr _ (Order.EATensor.tmul x y))) :
    f = g := by
  refine (grMundiciAdjunction.{u}.homEquiv (E ⊗ F) B).injective ?_
  refine EffectCat.hom_ext <| Order.EATensor.hom_ext fun x y ↦ POInterval.ext ?_
  have eval_homEquiv (k : Order.universalGroupFunctor.{u}.obj (E ⊗ F) ⟶ B) :
      POInterval.val
          (grMundiciAdjunction.{u}.homEquiv (E ⊗ F) B k (Order.EATensor.tmul x y)) =
        k (Order.universalGroup.ofGr _ (Order.EATensor.tmul x y)) := by
    have h1 := congrArg
      (fun m : (E ⊗ F : EffectCat.{u}) ⟶ Order.mundiciFunctor.{u}.obj B ↦
        POInterval.val (m (Order.EATensor.tmul x y)))
      (grMundiciAdjunction.{u}.homEquiv_unit (E ⊗ F) B k)
    have h2 := congrArg POInterval.val
      (EffectCat.comp_apply (grMundiciAdjunction.{u}.unit.app (E ⊗ F))
        (Order.mundiciFunctor.{u}.map k) (Order.EATensor.tmul x y))
    have h3 := congrArg
      (fun m : Order.mundiciFunctor.{u}.obj (Order.universalGroupFunctor.{u}.obj (E ⊗ F)) ⟶
            Order.mundiciFunctor.{u}.obj B ↦
        POInterval.val
          (m (grMundiciAdjunction.{u}.unit.app (E ⊗ F) (Order.EATensor.tmul x y))))
      (Order.mundiciFunctor_map k)
    have h4 := POInterval.mapHom_coe k.hom.toPointedPOGroupHom
      (grMundiciAdjunction.{u}.unit.app (E ⊗ F) (Order.EATensor.tmul x y))
    have h5 := congrArg k
      (grMundiciAdjunction_unit_app_val (E ⊗ F) (Order.EATensor.tmul x y))
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  exact (eval_homEquiv f).trans ((h x y).trans (eval_homEquiv g).symm)

/-- Naturality of `gammaComparison E F` in both `E` and `F` (`prop:greatDeal`). -/
theorem gammaComparison_natural {E E' F F' : EffectCat.{u}} (g : E ⟶ E') (h : F ⟶ F') :
    Order.universalGroupFunctor.{u}.map (g ⊗ₘ h) ≫ gammaComparison E' F' =
      gammaComparison E F ≫
        (Order.universalGroupFunctor.{u}.map g ⊗ₘ Order.universalGroupFunctor.{u}.map h) := by
  refine pogUnitHom_universalGroup_tensor_ext fun x y ↦ ?_
  have h1 := POGUnitCat.comp_apply (Order.universalGroupFunctor.{u}.map (g ⊗ₘ h))
    (gammaComparison E' F') (Order.universalGroup.ofGr _ (Order.EATensor.tmul x y))
  have h2 := congrArg (gammaComparison E' F')
    ((universalGroupFunctor_map_ofGr (g ⊗ₘ h) (Order.EATensor.tmul x y)).trans
      (congrArg (Order.universalGroup.ofGr _) (EffectCat.tensorHom_tmul g h x y)))
  have h3 := gammaComparison_ofGr_tmul E' F' (g x) (h y)
  have h4 := POGUnitCat.comp_apply (gammaComparison E F)
    (Order.universalGroupFunctor.{u}.map g ⊗ₘ Order.universalGroupFunctor.{u}.map h)
    (Order.universalGroup.ofGr _ (Order.EATensor.tmul x y))
  have h5 := congrArg
    (Order.universalGroupFunctor.{u}.map g ⊗ₘ Order.universalGroupFunctor.{u}.map h)
    (gammaComparison_ofGr_tmul E F x y)
  have h6 := POGUnitCat.tensorHom_tmul
    (Order.universalGroupFunctor.{u}.map g) (Order.universalGroupFunctor.{u}.map h)
    (Order.universalGroup.ofGr E x) (Order.universalGroup.ofGr F y)
  have h7 := congrArg₂ Order.POGTensor.tmul
    (universalGroupFunctor_map_ofGr g x) (universalGroupFunctor_map_ofGr h y)
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7))).symm))

open scoped Order.EffectAlgebra.Instances in
private lemma universalGroupTwoIso_inv_unit :
    Order.universalGroupTwoIso.{u}.inv uliftIntUnitalPOGroup.{u}.unit =
      Order.universalGroup.ofGr (ULift.{u} Bool) ⟨true⟩ := by
  have h1 : (1 : ULift.{u} Bool) = ⟨true⟩ := EffectAlgebra.uliftBool_one.{u}
  have h0 := Order.universalGroupTwoIso_inv_apply.{u} uliftIntUnitalPOGroup.{u}.unit
  rw [uliftIntUnitalPOGroup_unit_down, one_zsmul,
    ← Order.universalGroup.ofGr_one_eq_unit, h1] at h0
  exact h0

/-- Left unitality diagram for `gammaComparison` (`prop:greatDeal`, eq. `eq:unitality` left). -/
theorem gammaComparison_left_unitality (F : EffectCat.{u}) :
    Order.universalGroupFunctor.{u}.map (λ_ F).inv ≫
        gammaComparison (𝟙_ EffectCat.{u}) F =
      (λ_ (Order.universalGroupFunctor.{u}.obj F)).inv ≫
        (Order.universalGroupTwoIso.{u}.inv ⊗ₘ 𝟙 (Order.universalGroupFunctor.{u}.obj F)) := by
  refine pogUnitHom_universalGroup_ext fun y ↦ ?_
  have h1 := POGUnitCat.comp_apply (Order.universalGroupFunctor.{u}.map (λ_ F).inv)
    (gammaComparison (𝟙_ EffectCat.{u}) F) (Order.universalGroup.ofGr F y)
  have h2 := congrArg (gammaComparison (𝟙_ EffectCat.{u}) F)
    ((universalGroupFunctor_map_ofGr (λ_ F).inv y).trans
      (congrArg (Order.universalGroup.ofGr _) (EffectCat.leftUnitor_inv_apply F y)))
  have h3 := gammaComparison_ofGr_tmul (𝟙_ EffectCat.{u}) F (⟨true⟩ : ULift.{u} Bool) y
  have h4 := POGUnitCat.comp_apply (λ_ (Order.universalGroupFunctor.{u}.obj F)).inv
    (Order.universalGroupTwoIso.{u}.inv ⊗ₘ 𝟙 (Order.universalGroupFunctor.{u}.obj F))
    (Order.universalGroup.ofGr F y)
  have h5 := congrArg
    (Order.universalGroupTwoIso.{u}.inv ⊗ₘ 𝟙 (Order.universalGroupFunctor.{u}.obj F))
    (POGUnitCat.leftUnitor_inv_apply (Order.universalGroupFunctor.{u}.obj F)
      (Order.universalGroup.ofGr F y))
  have h6 := POGUnitCat.tensorHom_tmul Order.universalGroupTwoIso.{u}.inv
    (𝟙 (Order.universalGroupFunctor.{u}.obj F))
    uliftIntUnitalPOGroup.{u}.unit (Order.universalGroup.ofGr F y)
  have h7 := congrArg₂ Order.POGTensor.tmul universalGroupTwoIso_inv_unit.{u}
    (POGUnitCat.id_apply (Order.universalGroupFunctor.{u}.obj F)
      (Order.universalGroup.ofGr F y))
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7))).symm))

/-- Right unitality diagram for `gammaComparison` (`prop:greatDeal`, eq. `eq:unitality` right). -/
theorem gammaComparison_right_unitality (E : EffectCat.{u}) :
    Order.universalGroupFunctor.{u}.map (ρ_ E).inv ≫
        gammaComparison E (𝟙_ EffectCat.{u}) =
      (ρ_ (Order.universalGroupFunctor.{u}.obj E)).inv ≫
        (𝟙 (Order.universalGroupFunctor.{u}.obj E) ⊗ₘ Order.universalGroupTwoIso.{u}.inv) := by
  refine pogUnitHom_universalGroup_ext fun x ↦ ?_
  have h1 := POGUnitCat.comp_apply (Order.universalGroupFunctor.{u}.map (ρ_ E).inv)
    (gammaComparison E (𝟙_ EffectCat.{u})) (Order.universalGroup.ofGr E x)
  have h2 := congrArg (gammaComparison E (𝟙_ EffectCat.{u}))
    ((universalGroupFunctor_map_ofGr (ρ_ E).inv x).trans
      (congrArg (Order.universalGroup.ofGr _) (EffectCat.rightUnitor_inv_apply E x)))
  have h3 := gammaComparison_ofGr_tmul E (𝟙_ EffectCat.{u}) x (⟨true⟩ : ULift.{u} Bool)
  have h4 := POGUnitCat.comp_apply (ρ_ (Order.universalGroupFunctor.{u}.obj E)).inv
    (𝟙 (Order.universalGroupFunctor.{u}.obj E) ⊗ₘ Order.universalGroupTwoIso.{u}.inv)
    (Order.universalGroup.ofGr E x)
  have h5 := congrArg
    (𝟙 (Order.universalGroupFunctor.{u}.obj E) ⊗ₘ Order.universalGroupTwoIso.{u}.inv)
    (POGUnitCat.rightUnitor_inv_apply (Order.universalGroupFunctor.{u}.obj E)
      (Order.universalGroup.ofGr E x))
  have h6 := POGUnitCat.tensorHom_tmul (𝟙 (Order.universalGroupFunctor.{u}.obj E))
    Order.universalGroupTwoIso.{u}.inv
    (Order.universalGroup.ofGr E x) uliftIntUnitalPOGroup.{u}.unit
  have h7 := congrArg₂ Order.POGTensor.tmul
    (POGUnitCat.id_apply (Order.universalGroupFunctor.{u}.obj E)
      (Order.universalGroup.ofGr E x))
    universalGroupTwoIso_inv_unit.{u}
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7))).symm))

end GammaComparison

/-! ### 2. Coslice Natural Transformation `γ_{E,-} : L₁ ⟶ L₂` (`diag:cos`, `eq:defGammaE`) -/

section GammaNatTrans

private noncomputable def grTwoUnitInv :
    𝟙_ POGUnitCat.{u} ⟶ Order.universalGroupFunctor.{u}.obj (𝟙_ EffectCat.{u}) :=
  Order.universalGroupTwoIso.{u}.inv

/-- For fixed `E : EffectCat.{u}`, `γ_{E,-}` defines a natural transformation
`adjSquareLeft₁ E ⟶ adjSquareLeft₂ E` into `Under (Gr E)` (`diag:cos`, eq. `eq:defGammaE`). -/
noncomputable def gammaComparisonNatTrans (E : EffectCat.{u}) :
    adjSquareLeft₁ E ⟶ adjSquareLeft₂ E where
  app F := Under.homMk (gammaComparison E F) <| by
    change Order.universalGroupFunctor.{u}.map (eaIota E F) ≫ gammaComparison E F =
      upogIota (Order.universalGroupFunctor.{u}.obj E) (Order.universalGroupFunctor.{u}.obj F)
    have h1 : eaIota E F = (ρ_ E).inv ≫ (𝟙 E ⊗ₘ ea_tensorUnit_isInitial.{u}.to F) := by
      rw [eaIota_def, semiCocartesianIota_def, id_tensorHom]
    have h2 : upogIota (Order.universalGroupFunctor.{u}.obj E)
          (Order.universalGroupFunctor.{u}.obj F) =
        (ρ_ (Order.universalGroupFunctor.{u}.obj E)).inv ≫
          (𝟙 (Order.universalGroupFunctor.{u}.obj E) ⊗ₘ
            upog_tensorUnit_isInitial.{u}.to (Order.universalGroupFunctor.{u}.obj F)) := by
      rw [upogIota_def, semiCocartesianIota_def, id_tensorHom]
    have h3 : Order.universalGroupFunctor.{u}.map
          ((ρ_ E).inv ≫ (𝟙 E ⊗ₘ ea_tensorUnit_isInitial.{u}.to F)) ≫ gammaComparison E F =
        Order.universalGroupFunctor.{u}.map (ρ_ E).inv ≫
          (Order.universalGroupFunctor.{u}.map (𝟙 E ⊗ₘ ea_tensorUnit_isInitial.{u}.to F) ≫
            gammaComparison E F) := by
      rw [Order.universalGroupFunctor.{u}.map_comp, Category.assoc]
    have h4 := congrArg (Order.universalGroupFunctor.{u}.map (ρ_ E).inv ≫ ·)
      (gammaComparison_natural (𝟙 E) (ea_tensorUnit_isInitial.{u}.to F))
    have h5 : Order.universalGroupFunctor.{u}.map (ρ_ E).inv ≫
          (gammaComparison E (𝟙_ EffectCat.{u}) ≫
            (Order.universalGroupFunctor.{u}.map (𝟙 E) ⊗ₘ
              Order.universalGroupFunctor.{u}.map (ea_tensorUnit_isInitial.{u}.to F))) =
        (Order.universalGroupFunctor.{u}.map (ρ_ E).inv ≫
            gammaComparison E (𝟙_ EffectCat.{u})) ≫
          (𝟙 (Order.universalGroupFunctor.{u}.obj E) ⊗ₘ
            Order.universalGroupFunctor.{u}.map (ea_tensorUnit_isInitial.{u}.to F)) := by
      rw [Category.assoc, Order.universalGroupFunctor.{u}.map_id]
    have h6 : (Order.universalGroupFunctor.{u}.map (ρ_ E).inv ≫
            gammaComparison E (𝟙_ EffectCat.{u})) ≫
          (𝟙 (Order.universalGroupFunctor.{u}.obj E) ⊗ₘ
            Order.universalGroupFunctor.{u}.map (ea_tensorUnit_isInitial.{u}.to F)) =
        ((ρ_ (Order.universalGroupFunctor.{u}.obj E)).inv ≫
            (𝟙 (Order.universalGroupFunctor.{u}.obj E) ⊗ₘ grTwoUnitInv.{u})) ≫
          (𝟙 (Order.universalGroupFunctor.{u}.obj E) ⊗ₘ
            Order.universalGroupFunctor.{u}.map (ea_tensorUnit_isInitial.{u}.to F)) :=
      congrArg (· ≫ (𝟙 (Order.universalGroupFunctor.{u}.obj E) ⊗ₘ
          Order.universalGroupFunctor.{u}.map (ea_tensorUnit_isInitial.{u}.to F)))
        (gammaComparison_right_unitality E)
    have h7 : ((ρ_ (Order.universalGroupFunctor.{u}.obj E)).inv ≫
            (𝟙 (Order.universalGroupFunctor.{u}.obj E) ⊗ₘ grTwoUnitInv.{u})) ≫
          (𝟙 (Order.universalGroupFunctor.{u}.obj E) ⊗ₘ
            Order.universalGroupFunctor.{u}.map (ea_tensorUnit_isInitial.{u}.to F)) =
        (ρ_ (Order.universalGroupFunctor.{u}.obj E)).inv ≫
          (𝟙 (Order.universalGroupFunctor.{u}.obj E) ⊗ₘ
            upog_tensorUnit_isInitial.{u}.to (Order.universalGroupFunctor.{u}.obj F)) := by
      rw [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]
      have hinit : grTwoUnitInv.{u} ≫
            Order.universalGroupFunctor.{u}.map (ea_tensorUnit_isInitial.{u}.to F) =
          upog_tensorUnit_isInitial.{u}.to (Order.universalGroupFunctor.{u}.obj F) :=
        upog_tensorUnit_isInitial.{u}.hom_ext _ _
      rw [hinit]
    exact (congrArg (Order.universalGroupFunctor.{u}.map · ≫ gammaComparison E F) h1).trans
      (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h2.symm)))))
  naturality {F F'} f := Under.UnderMorphism.ext <| by
    change Order.universalGroupFunctor.{u}.map (E ◁ f) ≫ gammaComparison E F' =
      gammaComparison E F ≫ (Order.universalGroupFunctor.{u}.obj E ◁
        Order.universalGroupFunctor.{u}.map f)
    rw [← id_tensorHom, gammaComparison_natural (𝟙 E) f,
      Order.universalGroupFunctor.{u}.map_id, id_tensorHom]

/-- Underlying morphism of `(gammaComparisonNatTrans E).app F` in `POGUnitCat.{u}` is
`gammaComparison E F`. -/
@[simp] theorem gammaComparisonNatTrans_app_right (E F : EffectCat.{u}) :
    ((gammaComparisonNatTrans E).app F).right = gammaComparison E F := by
  dsimp only [gammaComparisonNatTrans]
  rfl

end GammaNatTrans

/-! ### 3. Conjugate Natural Transformations (`thm:conjugation`, `thm:criOfCon`) -/

section ConjugationCriteria

/-- Existence, uniqueness, and isomorphism-preservation of conjugate natural transformations
(Theorem `thm:conjugation`, Mac Lane Sec. I.7). -/
theorem conjugate_natTrans_iso {C D : Type*} [Category C] [Category D]
    {L L' : C ⥤ D} {R R' : D ⥤ C} (adj : L ⊣ R) (adj' : L' ⊣ R') (α : L ⟶ L') :
    (∃! β : R' ⟶ R, ∀ (X : C) (Y : D) (f : L'.obj X ⟶ Y),
      adj.homEquiv X Y (α.app X ≫ f) = adj'.homEquiv X Y f ≫ β.app Y) ∧
      (IsIso α ↔ IsIso (CategoryTheory.conjugateEquiv adj' adj α)) := by
  refine ⟨⟨CategoryTheory.conjugateEquiv adj' adj α, fun X Y f ↦ ?_, fun β' hβ' ↦ ?_⟩, ?_⟩
  · rw [adj.homEquiv_unit, R.map_comp, ← Category.assoc,
      ← CategoryTheory.unit_conjugateEquiv adj' adj α X, Category.assoc,
      ← (CategoryTheory.conjugateEquiv adj' adj α).naturality f, ← Category.assoc,
      ← adj'.homEquiv_unit]
  · ext Y
    have h1 := hβ' (R'.obj Y) Y (adj'.counit.app Y)
    have hnat : (CategoryTheory.conjugateEquiv adj' adj α).app (L'.obj (R'.obj Y)) ≫
          R.map (adj'.counit.app Y) =
        R'.map (adj'.counit.app Y) ≫ (CategoryTheory.conjugateEquiv adj' adj α).app Y :=
      ((CategoryTheory.conjugateEquiv adj' adj α).naturality (adj'.counit.app Y)).symm
    have h2 : adj.homEquiv (R'.obj Y) Y (α.app (R'.obj Y) ≫ adj'.counit.app Y) =
        adj'.homEquiv (R'.obj Y) Y (adj'.counit.app Y) ≫
          (CategoryTheory.conjugateEquiv adj' adj α).app Y := by
      rw [adj.homEquiv_unit, R.map_comp, ← Category.assoc,
        ← CategoryTheory.unit_conjugateEquiv adj' adj α (R'.obj Y), Category.assoc,
        hnat, ← Category.assoc, ← adj'.homEquiv_unit]
      rfl
    have hc : adj'.homEquiv (R'.obj Y) Y (adj'.counit.app Y) = 𝟙 (R'.obj Y) := by
      rw [adj'.homEquiv_unit]
      exact adj'.right_triangle_components Y
    rw [hc, Category.id_comp] at h1 h2
    exact h1.symm.trans h2
  · constructor
    · intro _; infer_instance
    · intro _; exact CategoryTheory.conjugateEquiv_of_iso adj' adj α

/-- Unit-square criterion for conjugate natural transformations (Theorem `thm:criOfCon`,
diag. `diag:criOfCon`, Mac Lane Thm. I.7.2). -/
theorem conjugate_criterion_iff {C D : Type*} [Category C] [Category D]
    {L L' : C ⥤ D} {R R' : D ⥤ C} (adj : L ⊣ R) (adj' : L' ⊣ R')
    (α : L ⟶ L') (β : R' ⟶ R) :
    β = CategoryTheory.conjugateEquiv adj' adj α ↔
      ∀ c : C, adj'.unit.app c ≫ β.app (L'.obj c) = adj.unit.app c ≫ R.map (α.app c) := by
  constructor
  · rintro rfl c
    exact CategoryTheory.unit_conjugateEquiv adj' adj α c
  · intro h
    obtain ⟨β₀, hβ₀, huniq⟩ := (conjugate_natTrans_iso adj adj' α).1
    have hβ : ∀ (X : C) (Y : D) (f : L'.obj X ⟶ Y),
        adj.homEquiv X Y (α.app X ≫ f) = adj'.homEquiv X Y f ≫ β.app Y := fun X Y f ↦ by
      rw [adj.homEquiv_unit, R.map_comp, ← Category.assoc, ← h X, Category.assoc,
        ← β.naturality f, ← Category.assoc, ← adj'.homEquiv_unit]
    have hβeq : β = β₀ := huniq β hβ
    have hconjeq : CategoryTheory.conjugateEquiv adj' adj α = β₀ :=
      huniq (CategoryTheory.conjugateEquiv adj' adj α) fun X Y f ↦ by
        rw [adj.homEquiv_unit, R.map_comp, ← Category.assoc,
          ← CategoryTheory.unit_conjugateEquiv adj' adj α X, Category.assoc,
          ← (CategoryTheory.conjugateEquiv adj' adj α).naturality f, ← Category.assoc,
          ← adj'.homEquiv_unit]
    exact hβeq.trans hconjeq.symm

end ConjugationCriteria

/-! ### 4. Conjugacy of `γ_E` and `β_E` and Invertibility (`prop:isConv`, `diag:criOfC`) -/

section ConjugacyAndIso

/-- Proposition `prop:isConv`: for fixed `E : EffectCat.{u}`, `(betaNatIso E).hom : R₂ ⟶ R₁`
is conjugate to `gammaComparisonNatTrans E : L₁ ⟶ L₂` (`diag:criOfC`). -/
theorem gammaComparisonNatTrans_conjugate_betaNatIso (E : EffectCat.{u}) :
    (betaNatIso E).hom =
      CategoryTheory.conjugateEquiv (adjSquareAdj₂ E) (adjSquareAdj₁ E)
        (gammaComparisonNatTrans E) := by
  refine (conjugate_criterion_iff (adjSquareAdj₁ E) (adjSquareAdj₂ E)
    (gammaComparisonNatTrans E) (betaNatIso E).hom).mpr fun F ↦ ?_
  apply EffectCat.ext; intro y
  apply Interval.ext; apply GEAHom.ext; intro x
  apply POInterval.ext
  rw [EffectCat.comp_apply, EffectCat.comp_apply]
  have hL : POInterval.val
      (Interval.val ((betaNatIso E).hom.app ((adjSquareLeft₂ E).obj F)
        ((adjSquareAdj₂ E).unit.app F y)) x) =
      Order.POGTensor.tmul (Order.universalGroup.ofGr E x) (Order.universalGroup.ofGr F y) := by
    rw [betaNatIso_hom_app_apply_val]
    exact adjSquareAdj₂_unit_app_apply E F y (Order.universalGroup.ofGr E x)
  have hR : POInterval.val
      (Interval.val ((adjSquareRight₁ E).map ((gammaComparisonNatTrans E).app F)
        ((adjSquareAdj₁ E).unit.app F y)) x) =
      Order.POGTensor.tmul (Order.universalGroup.ofGr E x) (Order.universalGroup.ofGr F y) := by
    let k := (gammaComparisonNatTrans E).app F
    have hm1 : Interval.val ((adjSquareRight₁ E).map k ((adjSquareAdj₁ E).unit.app F y)) x =
        ((underMundiciFunctor E).map k).right
          (Interval.val ((adjSquareAdj₁ E).unit.app F y) x) :=
      eaInternalHomUnderFunctor_map_apply_val ((underMundiciFunctor E).map k)
        ((adjSquareAdj₁ E).unit.app F y) x
    have hm2 : POInterval.val
        (((underMundiciFunctor E).map k).right
          (Interval.val ((adjSquareAdj₁ E).unit.app F y) x)) =
        k.right (POInterval.val (Interval.val ((adjSquareAdj₁ E).unit.app F y) x)) := by
      let u := Interval.val ((adjSquareAdj₁ E).unit.app F y) x
      have hmap := congrArg (fun m : Order.mundiciFunctor.{u}.obj _ ⟶
            Order.mundiciFunctor.{u}.obj _ ↦ POInterval.val (m u))
        (Order.mundiciFunctor_map k.right)
      exact hmap.trans (POInterval.mapHom_coe k.right.hom.toPointedPOGroupHom u)
    have hm3 := congrArg
      (fun m : Order.universalGroupFunctor.{u}.obj (E ⊗ F) ⟶
          Order.universalGroupFunctor.{u}.obj E ⊗ Order.universalGroupFunctor.{u}.obj F ↦
        m (POInterval.val (Interval.val ((adjSquareAdj₁ E).unit.app F y) x)))
      (gammaComparisonNatTrans_app_right E F)
    have hm4 := congrArg (gammaComparison E F) (adjSquareAdj₁_unit_app_apply_val E F y x)
    exact (congrArg POInterval.val hm1).trans
      (hm2.trans (hm3.trans (hm4.trans (gammaComparison_ofGr_tmul E F x y))))
  exact hL.trans hR.symm

/-- For each `E : EffectCat.{u}`, the natural transformation
`gammaComparisonNatTrans E : adjSquareLeft₁ E ⟶ adjSquareLeft₂ E` is an isomorphism
(`def:grIsMonoidal`). -/
theorem isIso_gammaComparisonNatTrans (E : EffectCat.{u}) :
    IsIso (gammaComparisonNatTrans E) := by
  have _ : IsIso (CategoryTheory.conjugateEquiv (adjSquareAdj₂ E) (adjSquareAdj₁ E)
      (gammaComparisonNatTrans E)) := by
    rw [← gammaComparisonNatTrans_conjugate_betaNatIso E]
    infer_instance
  exact (conjugate_natTrans_iso (adjSquareAdj₁ E) (adjSquareAdj₂ E)
    (gammaComparisonNatTrans E)).2.mpr inferInstance

/-- For all `E F : EffectCat.{u}`, `gammaComparison E F` is an isomorphism in `POGUnitCat.{u}`
(`def:grIsMonoidal`). -/
theorem isIso_gammaComparison (E F : EffectCat.{u}) :
    IsIso (gammaComparison E F) := by
  let isoNat : adjSquareLeft₁ E ≅ adjSquareLeft₂ E :=
    @asIso _ _ _ _ (gammaComparisonNatTrans E) (isIso_gammaComparisonNatTrans E)
  let isoRight :=
    (Under.forget (Order.universalGroupFunctor.{u}.obj E)).mapIso (isoNat.app F)
  have hhom : isoRight.hom = gammaComparison E F :=
    gammaComparisonNatTrans_app_right E F
  refine ⟨⟨isoRight.inv, ?_, ?_⟩⟩
  · exact (congrArg (· ≫ isoRight.inv) hhom.symm).trans isoRight.hom_inv_id
  · exact (congrArg (isoRight.inv ≫ ·) hhom.symm).trans isoRight.inv_hom_id

/-- The left-adjoint square isomorphism `(grTensorIso E F).hom` from `AdjunctionSquare` coincides
with `gammaComparison E F`. -/
theorem grTensorIso_hom_eq_gammaComparison (E F : EffectCat.{u}) :
    (grTensorIso E F).hom = gammaComparison E F := by
  have hnat : (leftAdjointSquareIso E).hom = gammaComparisonNatTrans E := by
    rw [leftAdjointSquareIso_def]
    change (CategoryTheory.conjugateEquiv (adjSquareAdj₂ E) (adjSquareAdj₁ E)).symm
        (betaNatIso E).hom = gammaComparisonNatTrans E
    rw [gammaComparisonNatTrans_conjugate_betaNatIso E, Equiv.symm_apply_apply]
  rw [grTensorIso_hom, hnat, gammaComparisonNatTrans_app_right]

end ConjugacyAndIso

/-! ### 5. Strong Monoidal Functor Structure on `Gr` (`def:grIsMonoidal`, `eq:mu`) -/

section StrongMonoidalFunctor

private lemma addMonoidHom_universalGroupFunctor_ext {E : EffectCat.{u}} {D : POGUnitCat.{u}}
    (f g : Order.universalGroupFunctor.{u}.obj E →+ D)
    (h : ∀ x : E, f (Order.universalGroup.ofGr E x) = g (Order.universalGroup.ofGr E x))
    (z : Order.universalGroupFunctor.{u}.obj E) :
    f z = g z := by
  let f' : Order.universalGroup E →+ D := f
  let g' : Order.universalGroup E →+ D := g
  exact Order.universalGroup.eq_of_eq_on_ofGr f' g' h z

private lemma pogTensor_threefold_ofGr_ext {X Y Z : EffectCat.{u}} {D : POGUnitCat.{u}}
    {f g : (Order.universalGroupFunctor.{u}.obj X ⊗
        Order.universalGroupFunctor.{u}.obj Y) ⊗
        Order.universalGroupFunctor.{u}.obj Z ⟶ D}
    (h : ∀ (x : X) (y : Y) (z : Z),
      f (POGTensor.tmul (POGTensor.tmul (Order.universalGroup.ofGr X x)
          (Order.universalGroup.ofGr Y y)) (Order.universalGroup.ofGr Z z)) =
        g (POGTensor.tmul (POGTensor.tmul (Order.universalGroup.ofGr X x)
          (Order.universalGroup.ofGr Y y)) (Order.universalGroup.ofGr Z z))) :
    f = g := by
  refine POGUnitCat.Hom.ext <| POGTensor.ext_threefold fun a b c ↦ ?_
  let fC (a₀ : Order.universalGroupFunctor.{u}.obj X)
      (b₀ : Order.universalGroupFunctor.{u}.obj Y) :
      Order.universalGroupFunctor.{u}.obj Z →+ D :=
    { toFun := fun c₀ ↦ f (POGTensor.tmul (POGTensor.tmul a₀ b₀) c₀)
      map_zero' := by rw [POGTensor.tmul_zero_right, map_zero]
      map_add' := fun c₁ c₂ ↦ by rw [POGTensor.tmul_add_right, map_add] }
  let gC (a₀ : Order.universalGroupFunctor.{u}.obj X)
      (b₀ : Order.universalGroupFunctor.{u}.obj Y) :
      Order.universalGroupFunctor.{u}.obj Z →+ D :=
    { toFun := fun c₀ ↦ g (POGTensor.tmul (POGTensor.tmul a₀ b₀) c₀)
      map_zero' := by rw [POGTensor.tmul_zero_right, map_zero]
      map_add' := fun c₁ c₂ ↦ by rw [POGTensor.tmul_add_right, map_add] }
  refine addMonoidHom_universalGroupFunctor_ext (fC a b) (gC a b) (fun z ↦ ?_) c
  let z' : Order.universalGroupFunctor.{u}.obj Z := Order.universalGroup.ofGr Z z
  let fB (a₀ : Order.universalGroupFunctor.{u}.obj X) :
      Order.universalGroupFunctor.{u}.obj Y →+ D :=
    { toFun := fun b₀ ↦ f (POGTensor.tmul (POGTensor.tmul a₀ b₀) z')
      map_zero' := by
        rw [POGTensor.tmul_zero_right, POGTensor.tmul_zero_left, map_zero]
      map_add' := fun b₁ b₂ ↦ by
        rw [POGTensor.tmul_add_right, POGTensor.tmul_add_left, map_add] }
  let gB (a₀ : Order.universalGroupFunctor.{u}.obj X) :
      Order.universalGroupFunctor.{u}.obj Y →+ D :=
    { toFun := fun b₀ ↦ g (POGTensor.tmul (POGTensor.tmul a₀ b₀) z')
      map_zero' := by
        rw [POGTensor.tmul_zero_right, POGTensor.tmul_zero_left, map_zero]
      map_add' := fun b₁ b₂ ↦ by
        rw [POGTensor.tmul_add_right, POGTensor.tmul_add_left, map_add] }
  refine addMonoidHom_universalGroupFunctor_ext (fB a) (gB a) (fun y ↦ ?_) b
  let y' : Order.universalGroupFunctor.{u}.obj Y := Order.universalGroup.ofGr Y y
  let fA : Order.universalGroupFunctor.{u}.obj X →+ D :=
    { toFun := fun a₀ ↦ f (POGTensor.tmul (POGTensor.tmul a₀ y') z')
      map_zero' := by
        rw [POGTensor.tmul_zero_left, POGTensor.tmul_zero_left, map_zero]
      map_add' := fun a₁ a₂ ↦ by
        rw [POGTensor.tmul_add_left, POGTensor.tmul_add_left, map_add] }
  let gA : Order.universalGroupFunctor.{u}.obj X →+ D :=
    { toFun := fun a₀ ↦ g (POGTensor.tmul (POGTensor.tmul a₀ y') z')
      map_zero' := by
        rw [POGTensor.tmul_zero_left, POGTensor.tmul_zero_left, map_zero]
      map_add' := fun a₁ a₂ ↦ by
        rw [POGTensor.tmul_add_left, POGTensor.tmul_add_left, map_add] }
  exact addMonoidHom_universalGroupFunctor_ext fA gA (fun x ↦ h x y z) a

private lemma inv_gammaComparison_ofGr_tmul (E F : EffectCat.{u}) (x : E) (y : F) :
    @CategoryTheory.inv _ _ _ _ (gammaComparison E F) (isIso_gammaComparison E F)
        (Order.POGTensor.tmul (Order.universalGroup.ofGr E x) (Order.universalGroup.ofGr F y)) =
      Order.universalGroup.ofGr _ (Order.EATensor.tmul x y) := by
  let _ : IsIso (gammaComparison E F) := isIso_gammaComparison E F
  have h1 := congrArg (CategoryTheory.inv (gammaComparison E F))
    (gammaComparison_ofGr_tmul E F x y).symm
  have h2 := (POGUnitCat.comp_apply (gammaComparison E F)
    (CategoryTheory.inv (gammaComparison E F))
    (Order.universalGroup.ofGr _ (Order.EATensor.tmul x y))).symm
  have h3 := congrArg
    (fun m : Order.universalGroupFunctor.{u}.obj (E ⊗ F) ⟶
        Order.universalGroupFunctor.{u}.obj (E ⊗ F) ↦
      m (Order.universalGroup.ofGr _ (Order.EATensor.tmul x y)))
    (IsIso.hom_inv_id (gammaComparison E F))
  have h4 := POGUnitCat.id_apply (Order.universalGroupFunctor.{u}.obj (E ⊗ F))
    (Order.universalGroup.ofGr _ (Order.EATensor.tmul x y))
  exact h1.trans (h2.trans (h3.trans h4))

@[instance_reducible]
private noncomputable def grLaxMonoidal : Order.universalGroupFunctor.{u}.LaxMonoidal :=
  let _ (E F : EffectCat.{u}) : IsIso (gammaComparison E F) := isIso_gammaComparison E F
  CategoryTheory.Functor.LaxMonoidal.ofTensorHom
    (ε := grTwoUnitInv.{u})
    (μ := fun E F ↦ CategoryTheory.inv (gammaComparison E F))
    (μ_natural := fun {E E' F F'} f g ↦ by
      rw [IsIso.eq_inv_comp, ← Category.assoc, ← gammaComparison_natural f g, Category.assoc,
        IsIso.hom_inv_id, Category.comp_id])
    (associativity := fun X Y Z ↦ by
      refine pogTensor_threefold_ofGr_ext fun x y z ↦ ?_
      have hμ (A B : EffectCat.{u}) (a : A) (b : B) :
          CategoryTheory.inv (gammaComparison A B)
              (Order.POGTensor.tmul (Order.universalGroup.ofGr A a)
                (Order.universalGroup.ofGr B b)) =
            Order.universalGroup.ofGr _ (Order.EATensor.tmul a b) :=
        inv_gammaComparison_ofGr_tmul A B a b
      have hL1 := POGUnitCat.comp_apply
        (CategoryTheory.inv (gammaComparison X Y) ⊗ₘ 𝟙 (Order.universalGroupFunctor.{u}.obj Z))
        (CategoryTheory.inv (gammaComparison (X ⊗ Y) Z) ≫
          Order.universalGroupFunctor.{u}.map (α_ X Y Z).hom)
        (Order.POGTensor.tmul
          (Order.POGTensor.tmul (Order.universalGroup.ofGr X x) (Order.universalGroup.ofGr Y y))
          (Order.universalGroup.ofGr Z z))
      have hL2 := congrArg
        (CategoryTheory.inv (gammaComparison (X ⊗ Y) Z) ≫
          Order.universalGroupFunctor.{u}.map (α_ X Y Z).hom)
        ((POGUnitCat.tensorHom_tmul
            (CategoryTheory.inv (gammaComparison X Y))
            (𝟙 (Order.universalGroupFunctor.{u}.obj Z))
            (Order.POGTensor.tmul (Order.universalGroup.ofGr X x)
              (Order.universalGroup.ofGr Y y))
            (Order.universalGroup.ofGr Z z)).trans
          (congrArg₂ Order.POGTensor.tmul (hμ X Y x y)
            (POGUnitCat.id_apply (Order.universalGroupFunctor.{u}.obj Z)
              (Order.universalGroup.ofGr Z z))))
      have hL3 := POGUnitCat.comp_apply
        (CategoryTheory.inv (gammaComparison (X ⊗ Y) Z))
        (Order.universalGroupFunctor.{u}.map (α_ X Y Z).hom)
        (Order.POGTensor.tmul
          (Order.universalGroup.ofGr _ (Order.EATensor.tmul x y))
          (Order.universalGroup.ofGr Z z))
      have hL4 := congrArg (Order.universalGroupFunctor.{u}.map (α_ X Y Z).hom)
        (hμ (X ⊗ Y) Z (Order.EATensor.tmul x y) z)
      have hL5 := (universalGroupFunctor_map_ofGr (α_ X Y Z).hom
          (Order.EATensor.tmul (Order.EATensor.tmul x y) z)).trans
        (congrArg (Order.universalGroup.ofGr _)
          (Order.EffectCat.associator_hom_tmul X Y Z x y z))
      have hR1 := POGUnitCat.comp_apply
        (α_ (Order.universalGroupFunctor.{u}.obj X) (Order.universalGroupFunctor.{u}.obj Y)
          (Order.universalGroupFunctor.{u}.obj Z)).hom
        ((𝟙 (Order.universalGroupFunctor.{u}.obj X) ⊗ₘ
            CategoryTheory.inv (gammaComparison Y Z)) ≫
          CategoryTheory.inv (gammaComparison X (Y ⊗ Z)))
        (Order.POGTensor.tmul
          (Order.POGTensor.tmul (Order.universalGroup.ofGr X x) (Order.universalGroup.ofGr Y y))
          (Order.universalGroup.ofGr Z z))
      have hR2 := congrArg
        ((𝟙 (Order.universalGroupFunctor.{u}.obj X) ⊗ₘ
            CategoryTheory.inv (gammaComparison Y Z)) ≫
          CategoryTheory.inv (gammaComparison X (Y ⊗ Z)))
        (POGUnitCat.associator_hom_tmul
          (Order.universalGroupFunctor.{u}.obj X) (Order.universalGroupFunctor.{u}.obj Y)
          (Order.universalGroupFunctor.{u}.obj Z)
          (Order.universalGroup.ofGr X x) (Order.universalGroup.ofGr Y y)
          (Order.universalGroup.ofGr Z z))
      have hR3 := POGUnitCat.comp_apply
        (𝟙 (Order.universalGroupFunctor.{u}.obj X) ⊗ₘ CategoryTheory.inv (gammaComparison Y Z))
        (CategoryTheory.inv (gammaComparison X (Y ⊗ Z)))
        (Order.POGTensor.tmul (Order.universalGroup.ofGr X x)
          (Order.POGTensor.tmul (Order.universalGroup.ofGr Y y) (Order.universalGroup.ofGr Z z)))
      have hR4 := congrArg (CategoryTheory.inv (gammaComparison X (Y ⊗ Z)))
        ((POGUnitCat.tensorHom_tmul
            (𝟙 (Order.universalGroupFunctor.{u}.obj X))
            (CategoryTheory.inv (gammaComparison Y Z))
            (Order.universalGroup.ofGr X x)
            (Order.POGTensor.tmul (Order.universalGroup.ofGr Y y)
              (Order.universalGroup.ofGr Z z))).trans
          (congrArg₂ Order.POGTensor.tmul
            (POGUnitCat.id_apply (Order.universalGroupFunctor.{u}.obj X)
              (Order.universalGroup.ofGr X x))
            (hμ Y Z y z)))
      have hR5 := hμ X (Y ⊗ Z) x (Order.EATensor.tmul y z)
      exact (hL1.trans (hL2.trans (hL3.trans (hL4.trans hL5)))).trans
        (hR1.trans (hR2.trans (hR3.trans (hR4.trans hR5)))).symm)
    (left_unitality := fun X ↦ by
      have h0 : Order.universalGroupFunctor.{u}.map (λ_ X).inv ≫
            gammaComparison (𝟙_ EffectCat.{u}) X =
          (λ_ (Order.universalGroupFunctor.{u}.obj X)).inv ≫
            (grTwoUnitInv.{u} ⊗ₘ 𝟙 (Order.universalGroupFunctor.{u}.obj X)) :=
        gammaComparison_left_unitality X
      have h := congrArg (fun m ↦ (λ_ (Order.universalGroupFunctor.{u}.obj X)).hom ≫ m ≫
          CategoryTheory.inv (gammaComparison (𝟙_ EffectCat.{u}) X) ≫
          Order.universalGroupFunctor.{u}.map (λ_ X).hom)
        h0
      rw [Category.assoc, IsIso.hom_inv_id_assoc, ← Order.universalGroupFunctor.{u}.map_comp,
        Iso.inv_hom_id, Order.universalGroupFunctor.{u}.map_id, Category.comp_id] at h
      simp only [Category.assoc, Iso.hom_inv_id_assoc] at h
      exact h)
    (right_unitality := fun X ↦ by
      have h0 : Order.universalGroupFunctor.{u}.map (ρ_ X).inv ≫
            gammaComparison X (𝟙_ EffectCat.{u}) =
          (ρ_ (Order.universalGroupFunctor.{u}.obj X)).inv ≫
            (𝟙 (Order.universalGroupFunctor.{u}.obj X) ⊗ₘ grTwoUnitInv.{u}) :=
        gammaComparison_right_unitality X
      have h := congrArg (fun m ↦ (ρ_ (Order.universalGroupFunctor.{u}.obj X)).hom ≫ m ≫
          CategoryTheory.inv (gammaComparison X (𝟙_ EffectCat.{u})) ≫
          Order.universalGroupFunctor.{u}.map (ρ_ X).hom)
        h0
      rw [Category.assoc, IsIso.hom_inv_id_assoc, ← Order.universalGroupFunctor.{u}.map_comp,
        Iso.inv_hom_id, Order.universalGroupFunctor.{u}.map_id, Category.comp_id] at h
      simp only [Category.assoc, Iso.hom_inv_id_assoc] at h
      exact h)

/-- Strong monoidal structure on `Order.universalGroupFunctor.{u}` (`def:grIsMonoidal`),
with unit `ε = universalGroupTwoIso.inv` and tensorator `μ_{E,F} = γ_{E,F}⁻¹`. -/
@[instance_reducible]
noncomputable def grMonoidal : Order.universalGroupFunctor.{u}.Monoidal :=
  let _ : Order.universalGroupFunctor.{u}.LaxMonoidal := grLaxMonoidal.{u}
  let _ : IsIso (Functor.LaxMonoidal.ε Order.universalGroupFunctor.{u}) :=
    ⟨⟨(Order.universalGroupTwoIso.{u}.hom :
          Order.universalGroupFunctor.{u}.obj (𝟙_ EffectCat.{u}) ⟶ 𝟙_ POGUnitCat.{u}),
        Order.universalGroupTwoIso.{u}.inv_hom_id,
        Order.universalGroupTwoIso.{u}.hom_inv_id⟩⟩
  let _ (E F : EffectCat.{u}) :
      IsIso (Functor.LaxMonoidal.μ Order.universalGroupFunctor.{u} E F) :=
    let _ : IsIso (gammaComparison E F) := isIso_gammaComparison E F
    (inferInstance : IsIso (CategoryTheory.inv (gammaComparison E F)))
  Functor.Monoidal.ofLaxMonoidal Order.universalGroupFunctor.{u}

/-- The unit morphism `ε` of `grMonoidal` is the canonical isomorphism
`universalGroupTwoIso.inv : ℤ ⟶ Gr(2)` (`def:grIsMonoidal`). -/
theorem grMonoidal_ε :
    @Functor.LaxMonoidal.ε _ _ _ _ _ _ Order.universalGroupFunctor.{u}
        grMonoidal.{u}.toLaxMonoidal =
      Order.universalGroupTwoIso.{u}.inv := by
  have h : @Functor.LaxMonoidal.ε _ _ _ _ _ _ Order.universalGroupFunctor.{u}
        grMonoidal.{u}.toLaxMonoidal = grTwoUnitInv.{u} := rfl
  exact h

/-- Evaluation of the tensorator `μ_{E,F}` of `grMonoidal` on pure tensors (`eq:mu`):
`μ_{E,F}([x] ⊗ [y]) = [x ⊗ y]`. -/
theorem grMonoidal_μ_ofGr_tmul (E F : EffectCat.{u}) (x : E) (y : F) :
    @Functor.LaxMonoidal.μ _ _ _ _ _ _ Order.universalGroupFunctor.{u}
        grMonoidal.{u}.toLaxMonoidal E F
        (Order.POGTensor.tmul (Order.universalGroup.ofGr E x) (Order.universalGroup.ofGr F y)) =
      Order.universalGroup.ofGr _ (Order.EATensor.tmul x y) := by
  have hμ : @Functor.LaxMonoidal.μ _ _ _ _ _ _ Order.universalGroupFunctor.{u}
        grMonoidal.{u}.toLaxMonoidal E F =
      @CategoryTheory.inv _ _ _ _ (gammaComparison E F) (isIso_gammaComparison E F) := rfl
  have h := congrArg
    (fun m : Order.universalGroupFunctor.{u}.obj E ⊗ Order.universalGroupFunctor.{u}.obj F ⟶
        Order.universalGroupFunctor.{u}.obj (E ⊗ F) ↦
      m (Order.POGTensor.tmul (Order.universalGroup.ofGr E x) (Order.universalGroup.ofGr F y)))
    hμ
  exact h.trans (inv_gammaComparison_ofGr_tmul E F x y)

/-- The oplax cotensorator `δ_{E,F}` of `grMonoidal` equals `gammaComparison E F`. -/
theorem grMonoidal_δ_eq_gammaComparison (E F : EffectCat.{u}) :
    @Functor.OplaxMonoidal.δ _ _ _ _ _ _ Order.universalGroupFunctor.{u}
        grMonoidal.{u}.toOplaxMonoidal E F =
      gammaComparison E F := by
  let _ : IsIso (gammaComparison E F) := isIso_gammaComparison E F
  have h : @Functor.OplaxMonoidal.δ _ _ _ _ _ _ Order.universalGroupFunctor.{u}
        grMonoidal.{u}.toOplaxMonoidal E F =
      CategoryTheory.inv (CategoryTheory.inv (gammaComparison E F)) := rfl
  exact h.trans IsIso.inv_inv

/-- Theorem `def:grIsMonoidal`: the universal group functor `Gr : EffectCat.{u} ⥤ POGUnitCat.{u}`
is strong monoidal. -/
theorem gr_isStrongMonoidal : Nonempty Order.universalGroupFunctor.{u}.Monoidal :=
  ⟨grMonoidal.{u}⟩

end StrongMonoidalFunctor

end Papers.arxiv_2503_01365
