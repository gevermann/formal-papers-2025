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
public import PaperLib.Algebra.Order.UnitalPOGroup.Colimits
public import PaperLib.Algebra.Order.UnitalPOGroup.RieszEquivalence
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Unital Abelian po-groups (Section 4 of Lachman, arXiv:2503.01365v1)

This module formalizes Section 4 ("Unital Abelian po-groups") of Dominik Lachman's *Tensor
Product in the Category of Effect Algebras* on canonical `Mathlib` and `PaperLib` carriers
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Declarations

* **Universal group adjunction (`diag:adj1`) and unit epimorphism (`lem:univ`)**:
  `grMundiciAdjunction`, `gr_unit_listOrthoSum`, `gr_closure_range_ofGr_eq_top`, and
  `gr_unit_epi`.
* **Ravindran's Riesz equivalence (`thm:RDP`)**: `gr_mundici_rieszEquivalence`, with Riesz
  decomposition and interpolation preservation (`poInterval_hasRieszDecomposition`,
  `universalGroup_hasRieszInterpolation`).
* **Internal homs and tensor product (`defn:biHomuG`, `thm:tensorPOG`)**: cone and subgroup
  characterizations for `Order.POGHom` and `Order.UnitalPOGHomInterval`, `Order.UnitalPOGBihom`,
  `upogTensor_universal`, and `upogTensor_nonneg_iff`.
* **Under-category adjunction and connected colimits**: `upogTensorUnderFunctor`,
  `upogInternalHomUnderFunctor`, `upogTensorUnderAdjunction` with unit/counit `@[simp]` lemmas,
  and `upogTensorLeft_preservesColimitsOfShape_of_isConnected`.
* **Pointed PO-group adjunction (`eq:adjPOGp`) and internal adjunction (`eq:internalAdj`)**:
  `grPointedAdjunction`, `gr_pointed_homEquiv`, `geaHom_iso_unitalPOGHomGEA`, naturality in both
  arguments, and the orthogonality characterization `unitalPOGHomGEA_ortho_iff`.
-/

public section

namespace Papers.arxiv_2503_01365

open Order GeneralizedEffectAlgebra CategoryTheory

universe u v w

/-! ### 1. Universal Group Adjunction (`diag:adj1`), Lemma `lem:univ`, and `thm:RDP` -/

section UniversalGroupAndRiesz

/-- The adjunction `Gr ⊣ Γ` between `EffectCat.{u}` and `POGUnitCat.{u}` (`diag:adj1`). -/
@[expose] noncomputable def grMundiciAdjunction :
    Order.universalGroupFunctor.{u} ⊣ Order.mundiciFunctor.{u} :=
  Order.universalGroupAdjunction.{u}

/-- Definitional formula for `grMundiciAdjunction`. -/
theorem grMundiciAdjunction_def :
    grMundiciAdjunction.{u} = Order.universalGroupAdjunction.{u} := rfl

/-- Unit component of `grMundiciAdjunction` at `E : EffectCat.{u}`. -/
@[simp] theorem grMundiciAdjunction_unit_app (E : EffectCat.{u}) :
    grMundiciAdjunction.unit.app E = EffectCat.ofHom (universalGroup.unitHom E) :=
  universalGroupAdjunction_unit_app E

/-- Counit component of `grMundiciAdjunction` at `A : POGUnitCat.{u}`. -/
@[simp] theorem grMundiciAdjunction_counit_app (A : POGUnitCat.{u}) :
    grMundiciAdjunction.counit.app A =
      POGUnitCat.ofHom (universalGroup.lift EffectAlgebraHom.id) :=
  universalGroupAdjunction_counit_app A

/-- First part of Lemma `lem:univ`: every element of `Γ(Gr(E))` is a finite orthogonal sum
`ListOrthoSum` of elements in the image of the unit `η_E`. -/
theorem gr_unit_listOrthoSum (E : Type u) [EffectAlgebra E]
    (y : POInterval (universalGroup E).toPointedPOGroup) :
    ∃ as : List E, ListOrthoSum (as.map (universalGroup.unitHom E)) y :=
  universalGroup.unit_listOrthoSum E y

/-- Second part of Lemma `lem:univ`: the canonical generators `ofGr E a` generate `Gr(E)` as an
additive subgroup. -/
theorem gr_closure_range_ofGr_eq_top (E : Type u) [EffectAlgebra E] :
    AddSubgroup.closure (Set.range (universalGroup.ofGr E)) = ⊤ :=
  universalGroup.addSubgroup_closure_range_ofGr_eq_top E

/-- Second part of Lemma `lem:univ` phrased directly via the image of the unit `η_E` coerced into
`Gr(E)`. -/
theorem gr_closure_range_unitHom_eq_top (E : Type u) [EffectAlgebra E] :
    AddSubgroup.closure
        (Set.range fun a : E ↦
          ((universalGroup.unitHom E a :
            POInterval (universalGroup E).toPointedPOGroup) : universalGroup E)) = ⊤ := by
  simp_rw [universalGroup.unitHom_coe]
  exact gr_closure_range_ofGr_eq_top E

/-- Epimorphism property of the unit `η_E : E ⟶ Γ(Gr(E))` (Lemma `lem:univ`), deduced from
`gr_unit_listOrthoSum`, `EffectAlgebraHom.map_listOrthoSum`, and `listOrthoSum_unique`. -/
theorem gr_unit_epi (E : EffectCat.{u}) :
    Epi (Order.universalGroupAdjunction.{u}.unit.app E) :=
  ⟨fun {F} f g hfg ↦ EffectCat.hom_ext <| EffectAlgebraHom.ext fun y ↦ by
    obtain ⟨as, has⟩ := gr_unit_listOrthoSum E y
    have hf := EffectAlgebraHom.map_listOrthoSum f.hom has
    have hg := EffectAlgebraHom.map_listOrthoSum g.hom has
    have hfg_pt : ∀ a : E, f.hom (universalGroup.unitHom E a) =
        g.hom (universalGroup.unitHom E a) := fun a ↦ by
      have hu : (Order.universalGroupAdjunction.{u}.unit.app E a :
          POInterval (universalGroup E).toPointedPOGroup) = universalGroup.unitHom E a :=
        congrArg (fun k : E ⟶ (Order.universalGroupFunctor.{u} ⋙
            Order.mundiciFunctor.{u}).obj E ↦ k a) (Order.universalGroupAdjunction_unit_app E)
      have hL : (Order.universalGroupAdjunction.{u}.unit.app E ≫ f) a =
          f.hom (universalGroup.unitHom E a) :=
        (EffectCat.comp_apply (Order.universalGroupAdjunction.{u}.unit.app E) f a).trans
          (congrArg f.hom hu)
      have hR : (Order.universalGroupAdjunction.{u}.unit.app E ≫ g) a =
          g.hom (universalGroup.unitHom E a) :=
        (EffectCat.comp_apply (Order.universalGroupAdjunction.{u}.unit.app E) g a).trans
          (congrArg g.hom hu)
      exact hL.symm.trans ((congrArg (fun k : E ⟶ F ↦ k a) hfg).trans hR)
    have hf' : ListOrthoSum ((as.map (universalGroup.unitHom E)).map g.hom) (f.hom y) := by
      have hmap : List.map (⇑f.hom) (as.map (universalGroup.unitHom E)) =
          List.map (⇑g.hom) (as.map (universalGroup.unitHom E)) := by
        refine List.map_congr_left fun x hx ↦ ?_
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        exact hfg_pt a
      convert hf using 2
      exact hmap.symm
    exact listOrthoSum_unique hf' hg⟩

/-- Epimorphism property of the unit of `grMundiciAdjunction`. -/
theorem grMundiciAdjunction_unit_epi (E : EffectCat.{u}) :
    Epi (grMundiciAdjunction.{u}.unit.app E) :=
  gr_unit_epi E

/-- Theorem `thm:RDP` (Ravindran's equivalence): `Gr ⊣ Γ` restricts to an adjoint equivalence
between effect algebras with Riesz decomposition and unital po-groups with interpolation. -/
@[expose] noncomputable def gr_mundici_rieszEquivalence :
    Order.EffectRieszCat.{u} ≌ Order.POGUnitRieszCat.{u} :=
  Order.rieszEquivalence.{u}

/-- Definitional formula for `gr_mundici_rieszEquivalence`. -/
theorem gr_mundici_rieszEquivalence_def :
    gr_mundici_rieszEquivalence.{u} = Order.rieszEquivalence.{u} := rfl

/-- The forward functor of `gr_mundici_rieszEquivalence` is `universalGroupRieszFunctor`. -/
@[simp] theorem gr_mundici_rieszEquivalence_functor :
    gr_mundici_rieszEquivalence.{u}.functor = Order.universalGroupRieszFunctor.{u} :=
  Order.rieszEquivalence_functor

/-- The inverse functor of `gr_mundici_rieszEquivalence` is `mundiciRieszFunctor`. -/
@[simp] theorem gr_mundici_rieszEquivalence_inverse :
    gr_mundici_rieszEquivalence.{u}.inverse = Order.mundiciRieszFunctor.{u} :=
  Order.rieszEquivalence_inverse

/-- Mundici's interval functor maps unital po-groups with Riesz interpolation to effect algebras
with Riesz decomposition. -/
theorem poInterval_hasRieszDecomposition (A : UnitalPOGroup.{u}) [HasRieszInterpolation A] :
    HasRieszDecomposition (POInterval A.toPointedPOGroup) :=
  POInterval.hasRieszDecomposition_of_hasRieszInterpolation A

/-- The universal group functor maps effect algebras with Riesz decomposition to unital po-groups
with Riesz interpolation. -/
theorem universalGroup_hasRieszInterpolation (E : Type u) [EffectAlgebra E]
    [HasRieszDecomposition E] : HasRieszInterpolation (universalGroup E) :=
  HasRieszInterpolation.of_universalGroup E

/-- When `E` satisfies Riesz decomposition, the adjunction unit `η_E` is an isomorphism. -/
theorem gr_unit_isIso_of_riesz (E : EffectCat.{u}) [HasRieszDecomposition E] :
    IsIso (grMundiciAdjunction.{u}.unit.app E) :=
  universalGroupAdjunction_isIso_unit E

/-- When `A` satisfies Riesz interpolation, the adjunction counit `ε_A` is an isomorphism. -/
theorem gr_counit_isIso_of_interpolation (A : POGUnitCat.{u}) [HasRieszInterpolation A] :
    IsIso (grMundiciAdjunction.{u}.counit.app A) :=
  universalGroupAdjunction_isIso_counit A

end UniversalGroupAndRiesz

/-! ### 2. Internal Hom Groups `[A, B]`, `[A, B]_h`, and Tensor Product (`thm:tensorPOG`) -/

section InternalHomAndTensor

open scoped TensorProduct

/-- The positive cone of `Order.POGHom A B` (`[A, B]`) consists of homomorphisms mapping `A⁺`
into `B⁺`. -/
theorem pogHom_nonneg_iff {A B : UnitalPOGroup.{u}} (f : Order.POGHom A B) :
    0 ≤ f ↔ ∀ a : A, 0 ≤ a → 0 ≤ f a :=
  POGHom.nonneg_iff

/-- Equivalently, the positive cone of `Order.POGHom A B` consists of all order-preserving group
homomorphisms `A → B`. -/
theorem pogHom_nonneg_iff_monotone {A B : UnitalPOGroup.{u}} (f : Order.POGHom A B) :
    0 ≤ f ↔ Monotone f :=
  ⟨fun hf x y hxy ↦ by
    rw [← sub_nonneg, ← map_sub]
    exact (POGHom.nonneg_iff.mp hf) (y - x) (sub_nonneg.mpr hxy),
   fun hf ↦ POGHom.nonneg_iff.mpr fun a ha ↦ by simpa [map_zero] using hf ha⟩

/-- Membership characterization for `[A, B]_h` (`UnitalPOGHomInterval h`) inside `POGHom A B`. -/
theorem unitalPOGHomInterval_mem_iff {A B : UnitalPOGroup.{u}} (h : UnitalPOGroupHom A B)
    (f : Order.POGHom A B) :
    f ∈ h.toPointedPOGHom.boundedSubgroup ↔
      ∃ n : ℕ, -(n • h.toPOGHom) ≤ f ∧ f ≤ n • h.toPOGHom :=
  UnitalPOGHomInterval.mem_boundedSubgroup_iff h

/-- `[A, B]_h` (`UnitalPOGHomInterval h`) is the greatest subgroup of `POGHom A B` admitting `h`
as an order unit. -/
theorem unitalPOGHomInterval_isGreatest {A B : UnitalPOGroup.{u}} (h : UnitalPOGroupHom A B) :
    IsGreatest
      { H : AddSubgroup (Order.POGHom A B) |
        ∃ hh : h.toPOGHom ∈ H, Order.IsOrderUnit (⟨h.toPOGHom, hh⟩ : H) }
      h.toPointedPOGHom.boundedSubgroup :=
  UnitalPOGHomInterval.isGreatest_boundedSubgroup h

/-- Fixing the first argument at `A.unit` in a `UnitalPOGBihom A B C` yields a unital po-group
homomorphism `B → C` (condition (iii) of Definition `defn:biHomuG`). -/
def unitalPOGBihom_left_hom {A B C : UnitalPOGroup.{u}} (β : UnitalPOGBihom A B C) :
    UnitalPOGroupHom B C where
  toOrderAddMonoidHom :=
    { toAddMonoidHom :=
        { toFun := fun b ↦ β A.unit b
          map_zero' := β.map_zero_right A.unit
          map_add' := fun b₁ b₂ ↦ β.map_add_right A.unit b₁ b₂ }
      monotone' := fun b₁ b₂ hb ↦ by
        rw [← sub_nonneg]
        change 0 ≤ β A.unit b₂ - β A.unit b₁
        rw [sub_eq_add_neg, ← β.map_neg_right, ← β.map_add_right, ← sub_eq_add_neg]
        exact β.map_nonneg A.isOrderUnit_unit.nonneg (sub_nonneg.mpr hb) }
  map_unit' := β.map_unit

/-- Fixing the second argument at `B.unit` in a `UnitalPOGBihom A B C` yields a unital po-group
homomorphism `A → C` (condition (iii) of Definition `defn:biHomuG`). -/
def unitalPOGBihom_right_hom {A B C : UnitalPOGroup.{u}} (β : UnitalPOGBihom A B C) :
    UnitalPOGroupHom A C where
  toOrderAddMonoidHom :=
    { toAddMonoidHom :=
        { toFun := fun a ↦ β a B.unit
          map_zero' := β.map_zero_left B.unit
          map_add' := fun a₁ a₂ ↦ β.map_add_left a₁ a₂ B.unit }
      monotone' := fun a₁ a₂ ha ↦ by
        rw [← sub_nonneg]
        change 0 ≤ β a₂ B.unit - β a₁ B.unit
        rw [sub_eq_add_neg, ← β.map_neg_left, ← β.map_add_left, ← sub_eq_add_neg]
        exact β.map_nonneg (sub_nonneg.mpr ha) B.isOrderUnit_unit.nonneg }
  map_unit' := β.map_unit

/-- Universal property of `POGTensor A B` (Theorem `thm:tensorPOG`): every unital positive
bihomomorphism `β : UnitalPOGBihom A B C` factors uniquely through `POGTensor.tmul`. -/
theorem upogTensor_universal {A B C : UnitalPOGroup.{u}} (β : UnitalPOGBihom A B C) :
    ∃! h : UnitalPOGroupHom (POGTensor A B) C,
      ∀ (a : A) (b : B), h (POGTensor.tmul a b) = β a b :=
  ⟨POGTensor.lift β, POGTensor.lift_tmul β, fun _ hk ↦ POGTensor.lift_unique β _ hk⟩

private noncomputable def tensorPosCone (A B : UnitalPOGroup.{u}) :
    AddSubmonoid (A ⊗[ℤ] B) :=
  AddSubmonoid.closure { z : A ⊗[ℤ] B | ∃ (a : A) (b : B), 0 ≤ a ∧ 0 ≤ b ∧ z = a ⊗ₜ[ℤ] b }

private lemma tensorPosCone_le (A B : UnitalPOGroup.{u}) :
    tensorPosCone A B ≤ POGTensor.cone A B :=
  AddSubmonoid.closure_le.mpr fun _ ⟨_, _, ha, hb, hz⟩ ↦ hz ▸ POGTensor.tmul_mem_cone ha hb

private lemma tensorPosCone_isPointed (A B : UnitalPOGroup.{u}) :
    (tensorPosCone A B).IsPointed :=
  fun x hx hnx ↦
    POGTensor.isPointed_cone A B x (tensorPosCone_le A B hx) (tensorPosCone_le A B hnx)

private instance instFactIsPointedTensorPosCone {A B : UnitalPOGroup.{u}} :
    Fact (tensorPosCone A B).IsPointed :=
  ⟨tensorPosCone_isPointed A B⟩

private lemma tensorPosGroup_isOrderUnit (A B : UnitalPOGroup.{u}) :
    Order.IsOrderUnit (Order.WithCone.toCone (tensorPosCone A B) (A.unit ⊗ₜ[ℤ] B.unit)) := by
  have htmul : ∀ {a : A} {b : B}, 0 ≤ a → 0 ≤ b → a ⊗ₜ[ℤ] b ∈ tensorPosCone A B :=
    fun ha hb ↦ AddSubmonoid.subset_closure ⟨_, _, ha, hb, rfl⟩
  refine Order.IsOrderUnit.of_forall_exists_le_nsmul
    (Order.WithCone.nonneg_iff_mem.mpr
      (htmul A.isOrderUnit_unit.nonneg B.isOrderUnit_unit.nonneg)) fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (Order.WithCone.toCone (tensorPosCone A B)).surjective x
  suffices h : ∀ z : A ⊗[ℤ] B, ∃ n : ℕ, n • (A.unit ⊗ₜ[ℤ] B.unit) - z ∈ tensorPosCone A B by
    obtain ⟨n, hn⟩ := h y
    exact ⟨n, Order.WithCone.le_iff_sub_mem.mpr (by simpa [← map_nsmul, ← map_sub] using hn)⟩
  intro z
  refine TensorProduct.inductionOn z (fun a b ↦ ?_) ?_
  · obtain ⟨m, hm_lo, hm_hi⟩ := A.isOrderUnit_unit.2 a
    obtain ⟨k, hk_lo, hk_hi⟩ := B.isOrderUnit_unit.2 b
    refine ⟨3 * m * k, ?_⟩
    have hmem := add_mem (add_mem
      (htmul (sub_nonneg.mpr hm_hi) (neg_le_iff_add_nonneg'.mp hk_lo))
      (htmul (nsmul_nonneg A.isOrderUnit_unit.nonneg m) (sub_nonneg.mpr hk_hi)))
      (htmul (neg_le_iff_add_nonneg'.mp hm_lo) (nsmul_nonneg B.isOrderUnit_unit.nonneg k))
    have hid :
        (m • A.unit - a) ⊗ₜ[ℤ] (k • B.unit + b) + (m • A.unit) ⊗ₜ[ℤ] (k • B.unit - b) +
        (m • A.unit + a) ⊗ₜ[ℤ] (k • B.unit) =
        (3 * m * k) • (A.unit ⊗ₜ[ℤ] B.unit) - a ⊗ₜ[ℤ] b := by
      simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.add_tmul,
        TensorProduct.tmul_add, ← natCast_zsmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
        smul_add, smul_sub, smul_smul]
      push_cast
      have h3 : (3 * (m : ℤ) * (k : ℤ)) • (A.unit ⊗ₜ[ℤ] B.unit) =
          ((k : ℤ) * (m : ℤ)) • (A.unit ⊗ₜ[ℤ] B.unit) +
          ((k : ℤ) * (m : ℤ)) • (A.unit ⊗ₜ[ℤ] B.unit) +
          ((k : ℤ) * (m : ℤ)) • (A.unit ⊗ₜ[ℤ] B.unit) := by
        rw [← add_smul, ← add_smul]; congr 1; ring
      rw [h3]; abel
    rwa [hid] at hmem
  · rintro z₁ z₂ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    refine ⟨n₁ + n₂, ?_⟩
    rw [show (n₁ + n₂) • (A.unit ⊗ₜ[ℤ] B.unit) - (z₁ + z₂) =
      (n₁ • (A.unit ⊗ₜ[ℤ] B.unit) - z₁) + (n₂ • (A.unit ⊗ₜ[ℤ] B.unit) - z₂) by
      rw [add_nsmul]; abel]
    exact add_mem hn₁ hn₂

private noncomputable abbrev tensorPosGroup (A B : UnitalPOGroup.{u}) : UnitalPOGroup.{u} :=
  UnitalPOGroup.of (Order.WithCone (tensorPosCone A B))
    (Order.WithCone.toCone (tensorPosCone A B) (A.unit ⊗ₜ[ℤ] B.unit))
    (tensorPosGroup_isOrderUnit A B)

/-- Positive cone characterization for `POGTensor A B` (Theorem `thm:tensorPOG`): an element
`x : POGTensor A B` is nonnegative if and only if it is a finite sum `∑ i, a_i ⊗ b_i` with
`0 ≤ a_i` and `0 ≤ b_i`. -/
theorem upogTensor_nonneg_iff {A B : UnitalPOGroup.{u}} (x : POGTensor A B) :
    0 ≤ x ↔ ∃ (n : ℕ) (a : Fin n → A) (b : Fin n → B),
      (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧ x = ∑ i, POGTensor.tmul (a i) (b i) := by
  constructor
  · intro hx
    let β : UnitalPOGBihom A B (tensorPosGroup A B) :=
      { toFun := fun a b ↦ Order.WithCone.toCone (tensorPosCone A B) (a ⊗ₜ[ℤ] b)
        map_add_left' := fun a₁ a₂ b ↦ by rw [TensorProduct.add_tmul, map_add]
        map_add_right' := fun a b₁ b₂ ↦ by rw [TensorProduct.tmul_add, map_add]
        map_nonneg' := fun {a b} ha hb ↦
          (@Order.WithCone.nonneg_iff_mem _ _ (tensorPosCone A B)
            ⟨tensorPosCone_isPointed A B⟩ _).mpr
            (AddSubmonoid.subset_closure ⟨a, b, ha, hb, rfl⟩)
        map_unit' := rfl }
    let liftHom : UnitalPOGroupHom (POGTensor A B) (tensorPosGroup A B) := POGTensor.lift β
    have hnonneg : (0 : tensorPosGroup A B) ≤ liftHom x := by
      simpa using OrderHomClass.mono liftHom hx
    have hmem : Order.WithCone.ofCone (tensorPosCone A B) (liftHom x) ∈ tensorPosCone A B :=
      (@Order.WithCone.nonneg_iff_mem _ _ (tensorPosCone A B)
        ⟨tensorPosCone_isPointed A B⟩ (liftHom x)).mp hnonneg
    let ofTensorHom : POGTensor A B →+ A ⊗[ℤ] B :=
      { toFun := fun z ↦ Order.WithCone.ofCone (POGTensor.cone A B) z
        map_zero' := (Order.WithCone.ofCone (POGTensor.cone A B)).map_zero
        map_add' := fun z₁ z₂ ↦ (Order.WithCone.ofCone (POGTensor.cone A B)).map_add z₁ z₂ }
    let ofPosHom : tensorPosGroup A B →+ A ⊗[ℤ] B :=
      { toFun := fun z ↦ Order.WithCone.ofCone (tensorPosCone A B) z
        map_zero' := (Order.WithCone.ofCone (tensorPosCone A B)).map_zero
        map_add' := fun z₁ z₂ ↦ (Order.WithCone.ofCone (tensorPosCone A B)).map_add z₁ z₂ }
    have hofCone : ∀ z : POGTensor A B, ofPosHom (liftHom z) = ofTensorHom z := by
      intro z
      induction z using POGTensor.inductionOn with
      | tmul_case a b =>
        change Order.WithCone.ofCone (tensorPosCone A B) (POGTensor.lift β (POGTensor.tmul a b)) =
          Order.WithCone.ofCone (POGTensor.cone A B) (POGTensor.tmul a b)
        rw [POGTensor.lift_tmul, POGTensor.ofCone_tmul]
        rfl
      | add z₁ z₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, ih₁, ih₂]
    have hcone : ofTensorHom x ∈ tensorPosCone A B := by
      rw [← hofCone x]
      exact hmem
    suffices h : ∀ y ∈ tensorPosCone A B,
        ∃ (n : ℕ) (a : Fin n → A) (b : Fin n → B),
          (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧ y = ∑ i, a i ⊗ₜ[ℤ] b i by
      obtain ⟨n, a, b, ha, hb, heq⟩ := h _ hcone
      refine ⟨n, a, b, ha, hb, (Order.WithCone.ofCone (POGTensor.cone A B)).injective ?_⟩
      change ofTensorHom x = ofTensorHom (∑ i, POGTensor.tmul (a i) (b i))
      rw [heq, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (POGTensor.ofCone_tmul (a i) (b i)).symm
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem _ hz =>
      obtain ⟨a, b, ha, hb, rfl⟩ := hz
      exact ⟨1, fun _ ↦ a, fun _ ↦ b, fun _ ↦ ha, fun _ ↦ hb, by simp⟩
    | zero =>
      exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨n₁, a₁, b₁, ha₁, hb₁, heq₁⟩ := ih₁
      obtain ⟨n₂, a₂, b₂, ha₂, hb₂, heq₂⟩ := ih₂
      refine ⟨n₁ + n₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, ?_, ?_, ?_⟩
      · intro i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [ha₁, ha₂]
      · intro i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [hb₁, hb₂]
      · rw [heq₁, heq₂, Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right]
  · rintro ⟨n, a, b, ha, hb, rfl⟩
    exact Finset.sum_nonneg fun i _ ↦ POGTensor.tmul_nonneg (ha i) (hb i)

/-- The order unit of `POGTensor A B` is `A.unit ⊗ₜ B.unit`. -/
theorem upogTensor_unit_eq (A B : UnitalPOGroup.{u}) :
    (POGTensor A B).unit = POGTensor.tmul A.unit B.unit :=
  (POGTensor.tmul_unit A B).symm

open MonoidalCategory in
/-- The monoidal unit of `POGUnitCat.{u}` is `(ULift.{u} ℤ, up 1)`. -/
theorem upog_monoidalUnit_eq :
    (𝟙_ POGUnitCat.{u}) = uliftIntUnitalPOGroup.{u} :=
  POGUnitCat.tensorUnit_def

end InternalHomAndTensor

/-! ### 3. Under-Category Adjunction and Preservation of Connected Colimits -/

section UnderAdjunction

open MonoidalCategory

/-- The left-tensoring functor `B ↦ (ι_{A, B} : A ⟶ A ⊗ B)` from `POGUnitCat.{u}` to the
coslice category `Under A`. -/
@[expose] noncomputable def upogTensorUnderFunctor (A : POGUnitCat.{u}) :
    POGUnitCat.{u} ⥤ Under A where
  obj B := Under.mk (upogIota A B)
  map f :=
    Under.homMk (A ◁ f) (semiCocartesianIota_natural_right upog_tensorUnit_isInitial.{u} A f)
  map_id _ := Under.UnderMorphism.ext (by
    change A ◁ 𝟙 _ = 𝟙 (A ⊗ _)
    simp)
  map_comp f g := Under.UnderMorphism.ext (by
    change A ◁ (f ≫ g) = (A ◁ f) ≫ (A ◁ g)
    exact MonoidalCategory.whiskerLeft_comp A f g)

/-- Object action of `upogTensorUnderFunctor A`. -/
theorem upogTensorUnderFunctor_obj (A B : POGUnitCat.{u}) :
    (upogTensorUnderFunctor A).obj B = Under.mk (upogIota A B) := rfl

/-- Morphism action of `upogTensorUnderFunctor A`. -/
theorem upogTensorUnderFunctor_map (A : POGUnitCat.{u}) {B C : POGUnitCat.{u}}
    (f : B ⟶ C) :
    (upogTensorUnderFunctor A).map f =
      Under.homMk (A ◁ f) (semiCocartesianIota_natural_right upog_tensorUnit_isInitial.{u} A f) :=
  rfl

/-- Composing `upogTensorUnderFunctor A` with `Under.forget A` recovers `A ⊗ -`. -/
theorem upogTensorUnderFunctor_forget (A : POGUnitCat.{u}) :
    upogTensorUnderFunctor A ⋙ Under.forget A = MonoidalCategory.tensorLeft A := rfl

/-- Postcomposition map `[A, X.right]_{X.hom} → [A, Y.right]_{Y.hom}` induced by a morphism
`k : X ⟶ Y` in `Under A`. -/
noncomputable def upogInternalHomMapHom {A : POGUnitCat.{u}} {X Y : Under A} (k : X ⟶ Y) :
    UnitalPOGroupHom (UnitalPOGHomInterval X.hom.hom) (UnitalPOGHomInterval Y.hom.hom) :=
  let mapPOGHom (f : UnitalPOGHomInterval X.hom.hom) : POGHom A Y.right :=
    POGHom.ofAddMonoidHom
      { toFun := fun a ↦ k.right (f a)
        map_zero' := by rw [map_zero, map_zero]
        map_add' := fun a₁ a₂ ↦ by rw [map_add, map_add] }
  have hmap (f : UnitalPOGHomInterval X.hom.hom) (a : A) :
      mapPOGHom f a = k.right (f a) :=
    POGHom.ofAddMonoidHom_apply _ a
  have hbound (f : UnitalPOGHomInterval X.hom.hom) :
      ∃ n : ℕ, -(n • Y.hom.hom.toPOGHom) ≤ mapPOGHom f ∧
        mapPOGHom f ≤ n • Y.hom.hom.toPOGHom := by
    obtain ⟨n, hlo, hhi⟩ := (UnitalPOGHomInterval.mem_boundedSubgroup_iff X.hom.hom).mp f.2
    refine ⟨n, POGHom.le_iff.mpr fun a ha ↦ ?_, POGHom.le_iff.mpr fun a ha ↦ ?_⟩
    · have h1 := (POGHom.le_iff.mp hlo) a ha
      simp only [POGHom.neg_apply, POGHom.nsmul_apply, UnitalPOGroupHom.toPOGHom_apply] at h1
      have h2 : k.right (-(n • X.hom a)) ≤ k.right (f a) := OrderHomClass.mono k.right.hom h1
      have hcomm : k.right (X.hom a) = Y.hom a :=
        (POGUnitCat.comp_apply X.hom k.right a).symm.trans (congrArg (fun m ↦ m a) (Under.w k))
      rw [map_neg, map_nsmul, hcomm] at h2
      change (-(n • Y.hom.hom.toPOGHom)) a ≤ mapPOGHom f a
      simp only [POGHom.neg_apply, POGHom.nsmul_apply, UnitalPOGroupHom.toPOGHom_apply]
      rw [hmap]
      exact h2
    · have h1 := (POGHom.le_iff.mp hhi) a ha
      simp only [POGHom.nsmul_apply, UnitalPOGroupHom.toPOGHom_apply] at h1
      have h2 : k.right (f a) ≤ k.right (n • X.hom a) := OrderHomClass.mono k.right.hom h1
      have hcomm : k.right (X.hom a) = Y.hom a :=
        (POGUnitCat.comp_apply X.hom k.right a).symm.trans (congrArg (fun m ↦ m a) (Under.w k))
      rw [map_nsmul, hcomm] at h2
      change mapPOGHom f a ≤ (n • Y.hom.hom.toPOGHom) a
      simp only [POGHom.nsmul_apply, UnitalPOGroupHom.toPOGHom_apply]
      rw [hmap]
      exact h2
  { toOrderAddMonoidHom :=
      { toFun := fun f ↦ UnitalPOGHomInterval.mkOfBound Y.hom.hom (mapPOGHom f) (hbound f)
        map_zero' := UnitalPOGHomInterval.ext fun a ↦ by
          rw [UnitalPOGHomInterval.mkOfBound_apply, UnitalPOGHomInterval.zero_apply]
          rw [hmap, UnitalPOGHomInterval.zero_apply, map_zero]
        map_add' := fun f g ↦ UnitalPOGHomInterval.ext fun a ↦ by
          rw [UnitalPOGHomInterval.add_apply, UnitalPOGHomInterval.mkOfBound_apply,
            UnitalPOGHomInterval.mkOfBound_apply, UnitalPOGHomInterval.mkOfBound_apply]
          rw [hmap, hmap, hmap, UnitalPOGHomInterval.add_apply, map_add]
        monotone' := fun f₁ f₂ hf ↦ UnitalPOGHomInterval.le_iff.mpr fun a ha ↦ by
          rw [UnitalPOGHomInterval.mkOfBound_apply, UnitalPOGHomInterval.mkOfBound_apply]
          rw [hmap, hmap]
          exact OrderHomClass.mono k.right.hom ((UnitalPOGHomInterval.le_iff.mp hf) a ha) }
    map_unit' := UnitalPOGHomInterval.ext fun a ↦ by
      rw [UnitalPOGHomInterval.unit_apply]
      change UnitalPOGHomInterval.mkOfBound Y.hom.hom
        (mapPOGHom (UnitalPOGHomInterval X.hom.hom).unit) (hbound _) a = Y.hom a
      rw [UnitalPOGHomInterval.mkOfBound_apply, hmap, UnitalPOGHomInterval.unit_apply]
      exact (POGUnitCat.comp_apply X.hom k.right a).symm.trans
        (congrArg (fun m ↦ m a) (Under.w k)) }

/-- Elementwise action of `upogInternalHomMapHom`: postcomposition by `k.right`. -/
@[simp, grind =] theorem upogInternalHomMapHom_apply {A : POGUnitCat.{u}} {X Y : Under A}
    (k : X ⟶ Y) (f : UnitalPOGHomInterval X.hom.hom) (a : A) :
    upogInternalHomMapHom k f a = k.right (f a) := by
  rw [upogInternalHomMapHom]
  change (UnitalPOGHomInterval.mkOfBound Y.hom.hom _ _) a = k.right (f a)
  rw [UnitalPOGHomInterval.mkOfBound_apply, POGHom.ofAddMonoidHom_apply]
  rfl

/-- The internal-hom functor `Under A ⥤ POGUnitCat.{u}` sending `(h : A ⟶ B)` to
`[A, B]_h` (`UnitalPOGHomInterval h.hom`). -/
@[expose] noncomputable def upogInternalHomUnderFunctor (A : POGUnitCat.{u}) :
    Under A ⥤ POGUnitCat.{u} where
  obj X := UnitalPOGHomInterval X.hom.hom
  map k := POGUnitCat.ofHom (upogInternalHomMapHom k)
  map_id _ := POGUnitCat.ext fun _ ↦ UnitalPOGHomInterval.ext fun _ ↦ by simp
  map_comp _ _ := POGUnitCat.ext fun _ ↦ UnitalPOGHomInterval.ext fun _ ↦ by simp

/-- Object action of `upogInternalHomUnderFunctor A`. -/
theorem upogInternalHomUnderFunctor_obj (A : POGUnitCat.{u}) (X : Under A) :
    (upogInternalHomUnderFunctor A).obj X = UnitalPOGHomInterval X.hom.hom := rfl

/-- Morphism action of `upogInternalHomUnderFunctor A`. -/
@[simp] theorem upogInternalHomUnderFunctor_map (A : POGUnitCat.{u}) {X Y : Under A}
    (k : X ⟶ Y) :
    (upogInternalHomUnderFunctor A).map k = POGUnitCat.ofHom (upogInternalHomMapHom k) := rfl

/-- Elementwise morphism action of `upogInternalHomUnderFunctor A`. -/
theorem upogInternalHomUnderFunctor_map_apply (A : POGUnitCat.{u})
    {X Y : Under A} (k : X ⟶ Y) (f : UnitalPOGHomInterval X.hom.hom) (a : A) :
    (((upogInternalHomUnderFunctor A).map k) f).val a = k.right (f a) := by
  change (upogInternalHomMapHom k f).val a = k.right (f a)
  exact upogInternalHomMapHom_apply k f a

private noncomputable def upogTensorUnderToHom (A B : POGUnitCat.{u}) (X : Under A)
    (f : (upogTensorUnderFunctor A).obj B ⟶ X) :
    B ⟶ UnitalPOGHomInterval X.hom.hom :=
  let fr : POGTensor A B ⟶ X.right := f.right
  let slicePOGHom (b : B) : POGHom A X.right :=
    POGHom.ofAddMonoidHom
      { toFun := fun a ↦ fr (POGTensor.tmul a b)
        map_zero' := by rw [POGTensor.tmul_zero_left, map_zero]
        map_add' := fun a₁ a₂ ↦ by rw [POGTensor.tmul_add_left, map_add] }
  have hbound (b : B) : ∃ n : ℕ,
      -(n • X.hom.hom.toPOGHom) ≤ slicePOGHom b ∧ slicePOGHom b ≤ n • X.hom.hom.toPOGHom := by
    obtain ⟨n, hlo, hhi⟩ := B.isOrderUnit_unit.2 b
    refine ⟨n, POGHom.le_iff.mpr fun a ha ↦ ?_, POGHom.le_iff.mpr fun a ha ↦ ?_⟩
    · have hnonneg : 0 ≤ POGTensor.tmul a (n • B.unit + b) :=
        POGTensor.tmul_nonneg ha (neg_le_iff_add_nonneg'.mp hlo)
      have hmap : 0 ≤ fr (POGTensor.tmul a (n • B.unit + b)) := by
        simpa using OrderHomClass.mono fr.hom hnonneg
      have hcomm : fr (POGTensor.tmul a B.unit) = X.hom a := by
        rw [← upogIota_apply A B a]
        exact (POGUnitCat.comp_apply (upogIota A B) f.right a).symm.trans
          (congrArg (fun m ↦ m a) (Under.w f))
      rw [POGTensor.tmul_add_right, ← natCast_zsmul, POGTensor.tmul_zsmul_right, map_add,
        map_zsmul, natCast_zsmul, hcomm] at hmap
      simpa [slicePOGHom] using neg_le_iff_add_nonneg'.mpr hmap
    · have hnonneg : 0 ≤ POGTensor.tmul a (n • B.unit - b) :=
        POGTensor.tmul_nonneg ha (sub_nonneg.mpr hhi)
      have hmap : 0 ≤ fr (POGTensor.tmul a (n • B.unit - b)) := by
        simpa using OrderHomClass.mono fr.hom hnonneg
      have hcomm : fr (POGTensor.tmul a B.unit) = X.hom a := by
        rw [← upogIota_apply A B a]
        exact (POGUnitCat.comp_apply (upogIota A B) f.right a).symm.trans
          (congrArg (fun m ↦ m a) (Under.w f))
      rw [POGTensor.tmul_sub_right, ← natCast_zsmul, POGTensor.tmul_zsmul_right, map_sub,
        map_zsmul, natCast_zsmul, hcomm] at hmap
      simpa [slicePOGHom] using sub_nonneg.mp hmap
  POGUnitCat.ofHom
    { toOrderAddMonoidHom :=
        { toFun := fun b ↦ UnitalPOGHomInterval.mkOfBound X.hom.hom (slicePOGHom b) (hbound b)
          map_zero' := UnitalPOGHomInterval.ext fun a ↦ by
            simp [slicePOGHom, POGTensor.tmul_zero_right]
          map_add' := fun b₁ b₂ ↦ UnitalPOGHomInterval.ext fun a ↦ by
            simp [slicePOGHom, POGTensor.tmul_add_right]
          monotone' := fun b₁ b₂ hb ↦ UnitalPOGHomInterval.le_iff.mpr fun a ha ↦ by
            have hnonneg : 0 ≤ POGTensor.tmul a (b₂ - b₁) :=
              POGTensor.tmul_nonneg ha (sub_nonneg.mpr hb)
            have hmap : 0 ≤ fr (POGTensor.tmul a (b₂ - b₁)) := by
              simpa using OrderHomClass.mono fr.hom hnonneg
            rw [POGTensor.tmul_sub_right, map_sub] at hmap
            simpa [slicePOGHom] using sub_nonneg.mp hmap }
      map_unit' := UnitalPOGHomInterval.ext fun a ↦ by
        rw [UnitalPOGHomInterval.unit_apply]
        change (UnitalPOGHomInterval.mkOfBound X.hom.hom (slicePOGHom B.unit)
          (hbound B.unit)) a = X.hom a
        rw [UnitalPOGHomInterval.mkOfBound_apply]
        dsimp only [slicePOGHom]
        rw [POGHom.ofAddMonoidHom_apply]
        change fr (POGTensor.tmul a B.unit) = X.hom a
        rw [← upogIota_apply A B a]
        exact (POGUnitCat.comp_apply (upogIota A B) f.right a).symm.trans
          (congrArg (fun m ↦ m a) (Under.w f)) }

private lemma upogTensorUnderToHom_apply (A B : POGUnitCat.{u}) (X : Under A)
    (f : (upogTensorUnderFunctor A).obj B ⟶ X) (b : B) (a : A) :
    upogTensorUnderToHom A B X f b a = f.right (POGTensor.tmul a b) := by
  rw [upogTensorUnderToHom]
  change (UnitalPOGHomInterval.mkOfBound X.hom.hom _ _) a = f.right (POGTensor.tmul a b)
  rw [UnitalPOGHomInterval.mkOfBound_apply, POGHom.ofAddMonoidHom_apply]
  rfl

private noncomputable def upogTensorUnderOfHom (A B : POGUnitCat.{u}) (X : Under A)
    (g : B ⟶ UnitalPOGHomInterval X.hom.hom) :
    (upogTensorUnderFunctor A).obj B ⟶ X :=
  let β : UnitalPOGBihom A B X.right :=
    { toFun := fun a b ↦ g b a
      map_add_left' := fun a₁ a₂ b ↦ map_add (g b) a₁ a₂
      map_add_right' := fun a b₁ b₂ ↦ by rw [map_add, UnitalPOGHomInterval.add_apply]
      map_nonneg' := fun {a b} ha hb ↦ by
        have hgb : (0 : UnitalPOGHomInterval X.hom.hom) ≤ g b := by
          simpa using OrderHomClass.mono g.hom hb
        exact (UnitalPOGHomInterval.nonneg_iff.mp hgb) a ha
      map_unit' := by
        have hunit : g B.unit = (UnitalPOGHomInterval X.hom.hom).unit := g.hom.map_unit
        calc g B.unit A.unit = (UnitalPOGHomInterval X.hom.hom).unit A.unit :=
              congrArg (fun k ↦ k A.unit) hunit
          _ = X.hom A.unit := UnitalPOGHomInterval.unit_apply X.hom.hom A.unit
          _ = X.right.unit := X.hom.hom.map_unit }
  Under.homMk (POGUnitCat.ofHom (POGTensor.lift β)) <| POGUnitCat.ext fun a ↦ by
    change POGUnitCat.ofHom (POGTensor.lift β) (upogIota A B a) = X.hom a
    rw [upogIota_apply, ConcreteCategory.hom_ofHom, POGTensor.lift_tmul]
    change g B.unit a = X.hom a
    rw [g.hom.map_unit, UnitalPOGHomInterval.unit_apply]

private lemma upogTensorUnderOfHom_right_tmul (A B : POGUnitCat.{u}) (X : Under A)
    (g : B ⟶ UnitalPOGHomInterval X.hom.hom) (a : A) (b : B) :
    (upogTensorUnderOfHom A B X g).right (POGTensor.tmul a b) = g b a := by
  dsimp only [upogTensorUnderOfHom]
  change POGTensor.lift _ (POGTensor.tmul a b) = g b a
  rw [POGTensor.lift_tmul]

/-- The under-category adjunction `(A ⊗ -) ⊣ [A, -]_-` for `POGUnitCat.{u}` (Section 4,
lines 413–422). -/
noncomputable def upogTensorUnderAdjunction (A : POGUnitCat.{u}) :
    upogTensorUnderFunctor A ⊣ upogInternalHomUnderFunctor A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun B X ↦
        { toFun := upogTensorUnderToHom A B X
          invFun := upogTensorUnderOfHom A B X
          left_inv := fun f ↦ Under.UnderMorphism.ext <| POGUnitCat.ext fun x ↦ by
            let lhs : POGTensor A B ⟶ X.right :=
              (upogTensorUnderOfHom A B X (upogTensorUnderToHom A B X f)).right
            let rhs : POGTensor A B ⟶ X.right := f.right
            change lhs x = rhs x
            induction x using POGTensor.inductionOn with
            | tmul_case a b =>
              change (upogTensorUnderOfHom A B X (upogTensorUnderToHom A B X f)).right
                (POGTensor.tmul a b) = f.right (POGTensor.tmul a b)
              rw [upogTensorUnderOfHom_right_tmul, upogTensorUnderToHom_apply]
            | add x₁ x₂ ih₁ ih₂ =>
              rw [map_add, map_add, ih₁, ih₂]
          right_inv := fun g ↦ POGUnitCat.ext fun b ↦ UnitalPOGHomInterval.ext fun a ↦ by
            let g' : B ⟶ UnitalPOGHomInterval X.hom.hom := g
            change upogTensorUnderToHom A B X (upogTensorUnderOfHom A B X g') b a = g' b a
            rw [upogTensorUnderToHom_apply, upogTensorUnderOfHom_right_tmul] }
      homEquiv_naturality_left_symm := fun {B B' X} f g ↦
        Under.UnderMorphism.ext <| POGUnitCat.ext fun x ↦ by
          let g' : B' ⟶ UnitalPOGHomInterval X.hom.hom := g
          let lhs : POGTensor A B ⟶ X.right :=
            (upogTensorUnderOfHom A B X (f ≫ g')).right
          let rhs : POGTensor A B ⟶ X.right :=
            ((upogTensorUnderFunctor A).map f ≫ upogTensorUnderOfHom A B' X g').right
          change lhs x = rhs x
          induction x using POGTensor.inductionOn with
          | tmul_case a b =>
            change (upogTensorUnderOfHom A B X (f ≫ g')).right (POGTensor.tmul a b) =
              (upogTensorUnderOfHom A B' X g').right ((A ◁ f) (POGTensor.tmul a b))
            rw [upogTensorUnderOfHom_right_tmul, POGUnitCat.whiskerLeft_tmul,
              upogTensorUnderOfHom_right_tmul, POGUnitCat.comp_apply]
          | add x₁ x₂ ih₁ ih₂ =>
            rw [map_add, map_add, ih₁, ih₂]
      homEquiv_naturality_right := fun {B X Y} f k ↦ by
        change upogTensorUnderToHom A B Y (f ≫ k) =
          upogTensorUnderToHom A B X f ≫ POGUnitCat.ofHom (upogInternalHomMapHom k)
        exact POGUnitCat.ext fun b ↦ UnitalPOGHomInterval.ext fun a ↦ by
          rw [upogTensorUnderToHom_apply, POGUnitCat.comp_apply, ConcreteCategory.hom_ofHom,
            upogInternalHomMapHom_apply, upogTensorUnderToHom_apply]
          let fr : POGTensor A B ⟶ X.right := f.right
          let kr : X.right ⟶ Y.right := k.right
          change (fr ≫ kr) (POGTensor.tmul a b) = kr (fr (POGTensor.tmul a b))
          exact POGUnitCat.comp_apply fr kr (POGTensor.tmul a b) }

/-- Elementwise formula for the forward hom-equivalence of `upogTensorUnderAdjunction A`. -/
@[simp, grind =] theorem upogTensorUnderAdjunction_homEquiv_apply (A B : POGUnitCat.{u})
    (X : Under A) (f : (upogTensorUnderFunctor A).obj B ⟶ X) (b : B) (a : A) :
    (((upogTensorUnderAdjunction A).homEquiv B X f) b).val a = f.right (POGTensor.tmul a b) := by
  rw [upogTensorUnderAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact upogTensorUnderToHom_apply A B X f b a

/-- Elementwise formula on pure tensors for the inverse hom-equivalence of
`upogTensorUnderAdjunction A`. -/
@[simp, grind =] theorem upogTensorUnderAdjunction_homEquiv_symm_right_tmul (A B : POGUnitCat.{u})
    (X : Under A) (g : B ⟶ (upogInternalHomUnderFunctor A).obj X) (a : A) (b : B) :
    (((upogTensorUnderAdjunction A).homEquiv B X).symm g).right (POGTensor.tmul a b) =
      (g b).val a := by
  rw [upogTensorUnderAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  let g' : B ⟶ UnitalPOGHomInterval X.hom.hom := g
  exact upogTensorUnderOfHom_right_tmul A B X g' a b

/-- Elementwise formula for the unit of `upogTensorUnderAdjunction A`: `(η_B b) a = a ⊗ b`. -/
@[simp, grind =] theorem upogTensorUnderAdjunction_unit_app_apply (A B : POGUnitCat.{u})
    (b : B) (a : A) :
    dsimp% (((upogTensorUnderAdjunction A).unit.app B) b).val a = POGTensor.tmul a b := by
  let u : B ⟶ (upogInternalHomUnderFunctor A).obj ((upogTensorUnderFunctor A).obj B) :=
    (upogTensorUnderAdjunction A).unit.app B
  have hunit : u = (upogTensorUnderAdjunction A).homEquiv B ((upogTensorUnderFunctor A).obj B)
      (𝟙 ((upogTensorUnderFunctor A).obj B)) := by
    have h : u ≫ (upogInternalHomUnderFunctor A).map (𝟙 ((upogTensorUnderFunctor A).obj B)) =
        (upogTensorUnderAdjunction A).homEquiv B ((upogTensorUnderFunctor A).obj B)
          (𝟙 ((upogTensorUnderFunctor A).obj B)) :=
      (Adjunction.homEquiv_unit (upogTensorUnderAdjunction A) B
        ((upogTensorUnderFunctor A).obj B) (𝟙 ((upogTensorUnderFunctor A).obj B))).symm
    rwa [(upogInternalHomUnderFunctor A).map_id, Category.comp_id] at h
  exact (congrArg (fun k : B ⟶ (upogInternalHomUnderFunctor A).obj
      ((upogTensorUnderFunctor A).obj B) ↦ (k b).val a) hunit).trans
    (upogTensorUnderAdjunction_homEquiv_apply A B ((upogTensorUnderFunctor A).obj B)
      (𝟙 ((upogTensorUnderFunctor A).obj B)) b a)

/-- Elementwise formula on pure tensors for the counit of `upogTensorUnderAdjunction A`:
`ε_X (a ⊗ f) = f a`. -/
@[simp, grind =] theorem upogTensorUnderAdjunction_counit_app_right_tmul (A : POGUnitCat.{u})
    (X : Under A) (a : A) (f : UnitalPOGHomInterval X.hom.hom) :
    dsimp% ((upogTensorUnderAdjunction A).counit.app X).right (POGTensor.tmul a f) = f a := by
  have hcounit : (upogTensorUnderAdjunction A).counit.app X =
      ((upogTensorUnderAdjunction A).homEquiv ((upogInternalHomUnderFunctor A).obj X) X).symm
        (𝟙 ((upogInternalHomUnderFunctor A).obj X)) := by
    simpa only [CategoryTheory.Functor.map_id, Category.id_comp] using
      (Adjunction.homEquiv_counit (upogTensorUnderAdjunction A)
        ((upogInternalHomUnderFunctor A).obj X) X
        (𝟙 ((upogInternalHomUnderFunctor A).obj X))).symm
  rw [hcounit]
  exact upogTensorUnderAdjunction_homEquiv_symm_right_tmul A
    ((upogInternalHomUnderFunctor A).obj X) X
    (𝟙 ((upogInternalHomUnderFunctor A).obj X)) a f

/-- For any `A : POGUnitCat.{u}`, left tensoring `A ⊗ -` defines an endofunctor on
`POGUnitCat.{u}`. -/
@[expose] noncomputable def upogTensorLeftFunctor (A : POGUnitCat.{u}) :
    POGUnitCat.{u} ⥤ POGUnitCat.{u} :=
  MonoidalCategory.tensorLeft A

/-- Definitional formula for `upogTensorLeftFunctor`. -/
theorem upogTensorLeftFunctor_def (A : POGUnitCat.{u}) :
    upogTensorLeftFunctor A = MonoidalCategory.tensorLeft A := rfl

/-- Corollary (Section 4, line 423): in `POGUnitCat.{u}`, left tensoring `A ⊗ -` preserves
colimits of every connected shape `D`. -/
theorem upogTensorLeft_preservesColimitsOfShape_of_isConnected
    (A : POGUnitCat.{u}) (D : Type v) [Category.{w} D] [IsConnected D] :
    Limits.PreservesColimitsOfShape D (upogTensorLeftFunctor A) := by
  have _ : Limits.PreservesColimitsOfSize.{w, v} (upogTensorUnderFunctor A) :=
    (upogTensorUnderAdjunction A).leftAdjoint_preservesColimits
  have hcomp :
      Limits.PreservesColimitsOfShape D (upogTensorUnderFunctor A ⋙ Under.forget A) :=
    Limits.comp_preservesColimitsOfShape (upogTensorUnderFunctor A) (Under.forget A)
  rw [upogTensorUnderFunctor_forget A] at hcomp
  exact hcomp

end UnderAdjunction

/-! ### 4. Pointed PO-Group Adjunction (`eq:adjPOGp`) and Internalization (`eq:internalAdj`) -/

section PointedAndInternalAdjunction

/-- `P.boundedSubgroup` is the greatest subgroup of `P : PointedPOGroup.{u}` in which `P.point`
is an order unit, defining the right adjoint `R : (A, x) ↦ (A₀, x)`. -/
theorem pointedPOGroup_maxUnitSubgroup_isGreatest (P : PointedPOGroup.{u}) :
    IsGreatest
      { H : AddSubgroup P | ∃ hP : P.point ∈ H, Order.IsOrderUnit (⟨P.point, hP⟩ : H) }
      P.boundedSubgroup :=
  P.isGreatest_boundedSubgroup

/-- Composed adjunction `(Gr ⋙ i) ⊣ Γ_p` (`eq:adjPOGp`) between `EffectCat.{u}` and
`POGPointedCat.{u}`, obtained by composing `universalGroupAdjunction` with
`POGUnitCat.inclusionAdjunction` and transporting along `mundiciMaxUnitSubgroupIso`. -/
noncomputable def grPointedAdjunction :
    (Order.universalGroupFunctor.{u} ⋙ Order.POGUnitCat.inclusion.{u}) ⊣
      Order.mundiciPointedFunctor.{u} :=
  (Order.universalGroupAdjunction.{u}.comp Order.POGUnitCat.inclusionAdjunction.{u}).ofNatIsoRight
    Order.mundiciMaxUnitSubgroupIso.{u}

/-- Explicit natural isomorphism `Hom_{POG_p}((Gr(E), 1), (A, x)) ≃ Hom_{EA}(E, Γ(A, x))`
(`eq:adjPOGp`). -/
noncomputable def gr_pointed_homEquiv (E : EffectCat.{u}) (P : POGPointedCat.{u}) :
    ((universalGroup E).toPointedPOGroup ⟶ P) ≃ (E ⟶ mundiciPointedFunctor.obj P) :=
  grPointedAdjunction.homEquiv E P

private lemma mundiciMaxUnitSubgroupIso_hom_app_val (P : POGPointedCat.{u})
    (x : ↑((POGUnitCat.maxUnitSubgroup.{u} ⋙ mundiciFunctor.{u}).obj P)) :
    POInterval.val (Order.mundiciMaxUnitSubgroupIso.{u}.hom.app P x) = x.val.val := by
  let x' : POInterval P.maxUnitSubgroup.toPointedPOGroup := x
  let isoHom := Order.mundiciMaxUnitSubgroupIso.{u}.hom
  let Z : POGPointedCat.{u} := uliftIntUnitalPOGroup.{u}.toPointedPOGroup
  let Q : POGPointedCat.{u} :=
    @PointedPOGroup.mk (ULift.{u} (ℤ × ℤ)) inferInstance inferInstance
      { add_le_add_left := fun _ _ hab c ↦ ULift.up_le.mpr
          ⟨by have h := (ULift.down_le.mpr hab).1; change _ + c.down.1 ≤ _ + c.down.1; omega,
           by have h := (ULift.down_le.mpr hab).2; change _ + c.down.2 ≤ _ + c.down.2; omega⟩
        add_le_add_right := fun _ _ hab c ↦ ULift.up_le.mpr
          ⟨by have h := (ULift.down_le.mpr hab).1; change c.down.1 + _ ≤ c.down.1 + _; omega,
           by have h := (ULift.down_le.mpr hab).2; change c.down.2 + _ ≤ c.down.2 + _; omega⟩ }
      (ULift.up (1, 1)) (ULift.up_le.mpr ⟨zero_le_one, zero_le_one⟩)
  let π₁ : Q ⟶ Z := POGPointedCat.ofHom
    { toOrderAddMonoidHom :=
        { toFun := fun u ↦ ULift.up u.down.1
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl
          monotone' := fun _ _ h ↦ ULift.up_le.mpr (ULift.down_le.mpr h).1 }
      map_point' := rfl }
  let π₂ : Q ⟶ Z := POGPointedCat.ofHom
    { toOrderAddMonoidHom :=
        { toFun := fun u ↦ ULift.up u.down.2
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl
          monotone' := fun _ _ h ↦ ULift.up_le.mpr (ULift.down_le.mpr h).2 }
      map_point' := rfl }
  let e₀ : Q.maxUnitSubgroup := ⟨ULift.up (1, 0), Q.mem_boundedSubgroup_iff.mpr
    ⟨1, ULift.up_le.mpr (by change (-1, -1) ≤ (1, 0); exact ⟨by omega, by omega⟩),
      ULift.up_le.mpr (by change (1, 0) ≤ (1, 1); exact ⟨le_rfl, zero_le_one⟩)⟩⟩
  let x₀ : POInterval Q.maxUnitSubgroup.toPointedPOGroup :=
    ⟨e₀, Subtype.coe_le_coe.mp (ULift.down_le.mp ⟨zero_le_one, le_rfl⟩), by
      change (e₀ : Q) ≤ (Q.maxUnitSubgroup.unit : Q)
      rw [Q.coe_maxUnitSubgroup_unit]
      exact ULift.up_le.mpr ⟨le_rfl, zero_le_one⟩⟩
  have hx_le : x'.val.val ≤ P.point :=
    (Subtype.coe_le_coe.mpr x'.le_point).trans_eq P.coe_maxUnitSubgroup_unit
  let φ : Q ⟶ P := POGPointedCat.ofHom
    { toOrderAddMonoidHom :=
        { toFun := fun u ↦ u.down.1 • x'.val.val + u.down.2 • (P.point - x'.val.val)
          map_zero' := by simp
          map_add' := fun u v ↦ by
            change (u.down.1 + v.down.1) • x'.val.val +
                (u.down.2 + v.down.2) • (P.point - x'.val.val) =
              (u.down.1 • x'.val.val + u.down.2 • (P.point - x'.val.val)) +
                (v.down.1 • x'.val.val + v.down.2 • (P.point - x'.val.val))
            simp only [add_zsmul]
            abel
          monotone' := fun u v huv ↦ by
            obtain ⟨h1, h2⟩ := ULift.down_le.mpr huv
            exact add_le_add (zsmul_le_zsmul_left x'.nonneg h1)
              (zsmul_le_zsmul_left (sub_nonneg.mpr hx_le) h2) }
      map_point' := by
        change (1 : ℤ) • x'.val.val + (1 : ℤ) • (P.point - x'.val.val) = P.point
        simp }
  have hmap_val : ∀ {R S : POGPointedCat.{u}} (ψ : R ⟶ S)
      (z : POInterval (POGUnitCat.maxUnitSubgroup.{u}.obj R).toPointedPOGroup),
      ((POGUnitCat.maxUnitSubgroup.{u} ⋙ mundiciFunctor.{u}).map ψ z).val.val = ψ z.val.val :=
    fun {R S} ψ z ↦ by
      have h1 : ((POGUnitCat.maxUnitSubgroup.{u} ⋙ mundiciFunctor.{u}).map ψ z).val.val =
          (POInterval.mapHom
            (POGUnitCat.maxUnitSubgroup.map ψ).hom.toPointedPOGroupHom z).val.val :=
        rfl
      rw [h1, POInterval.mapHom_coe, UnitalPOGroupHom.toPointedPOGroupHom_apply]
      exact POGUnitCat.maxUnitSubgroup_map_apply ψ z.val
  have hφx₀ : (POGUnitCat.maxUnitSubgroup.{u} ⋙ mundiciFunctor.{u}).map φ x₀ = x' :=
    POInterval.ext <| Subtype.ext <| (hmap_val φ x₀).trans <| by
      change (1 : ℤ) • x'.val.val + (0 : ℤ) • (P.point - x'.val.val) = x'.val.val
      simp
  have hπ₁x₀ : (POGUnitCat.maxUnitSubgroup.{u} ⋙ mundiciFunctor.{u}).map π₁ x₀ =
      (1 : POInterval Z.maxUnitSubgroup.toPointedPOGroup) :=
    POInterval.ext <| Subtype.ext <| (hmap_val π₁ x₀).trans <| by
      rw [POInterval.coe_one, Z.coe_maxUnitSubgroup_unit]
      rfl
  have hπ₂x₀ : (POGUnitCat.maxUnitSubgroup.{u} ⋙ mundiciFunctor.{u}).map π₂ x₀ =
      (0 : POInterval Z.maxUnitSubgroup.toPointedPOGroup) :=
    POInterval.ext <| Subtype.ext <| (hmap_val π₂ x₀).trans <| by
      rw [POInterval.coe_zero]
      rfl
  let y : POInterval Q := isoHom.app Q x₀
  have hy1 : (y.val.down.1 : ℤ) = 1 := by
    have hnat := congrArg (fun k : (POGUnitCat.maxUnitSubgroup.{u} ⋙
        mundiciFunctor.{u}).obj Q ⟶ mundiciPointedFunctor.{u}.obj Z ↦ (k x₀).val)
      (isoHom.naturality π₁)
    have hL : (((POGUnitCat.maxUnitSubgroup.{u} ⋙ mundiciFunctor.{u}).map π₁ ≫
        isoHom.app Z) x₀).val =
        (isoHom.app Z (1 : POInterval Z.maxUnitSubgroup.toPointedPOGroup)).val := by
      have hc := EffectCat.comp_apply
        ((POGUnitCat.maxUnitSubgroup.{u} ⋙ mundiciFunctor.{u}).map π₁) (isoHom.app Z) x₀
      rw [hc, hπ₁x₀]
    have hR : ((isoHom.app Q ≫ mundiciPointedFunctor.{u}.map π₁) x₀).val =
        (ULift.up y.val.down.1 : Z) := by
      have hc := EffectCat.comp_apply (isoHom.app Q) (mundiciPointedFunctor.{u}.map π₁) x₀
      rw [hc]
      have hm : (mundiciPointedFunctor.{u}.map π₁ y).val = (POInterval.mapHom π₁.hom y).val := rfl
      rw [hm, POInterval.mapHom_coe]
      rfl
    rw [hL, hR] at hnat
    have hone : (isoHom.app Z (1 : POInterval Z.maxUnitSubgroup.toPointedPOGroup)).val =
        (ULift.up (1 : ℤ) : Z) := by
      have h1 := (isoHom.app Z).hom.map_one
      change isoHom.app Z (1 : POInterval Z.maxUnitSubgroup.toPointedPOGroup) =
        (1 : POInterval Z) at h1
      rw [h1, POInterval.coe_one]
      rfl
    rw [hone] at hnat
    exact (ULift.up.inj hnat).symm
  have hy2 : (y.val.down.2 : ℤ) = 0 := by
    have hnat := congrArg (fun k : (POGUnitCat.maxUnitSubgroup.{u} ⋙
        mundiciFunctor.{u}).obj Q ⟶ mundiciPointedFunctor.{u}.obj Z ↦ (k x₀).val)
      (isoHom.naturality π₂)
    have hL : (((POGUnitCat.maxUnitSubgroup.{u} ⋙ mundiciFunctor.{u}).map π₂ ≫
        isoHom.app Z) x₀).val =
        (isoHom.app Z (0 : POInterval Z.maxUnitSubgroup.toPointedPOGroup)).val := by
      have hc := EffectCat.comp_apply
        ((POGUnitCat.maxUnitSubgroup.{u} ⋙ mundiciFunctor.{u}).map π₂) (isoHom.app Z) x₀
      rw [hc, hπ₂x₀]
    have hR : ((isoHom.app Q ≫ mundiciPointedFunctor.{u}.map π₂) x₀).val =
        (ULift.up y.val.down.2 : Z) := by
      have hc := EffectCat.comp_apply (isoHom.app Q) (mundiciPointedFunctor.{u}.map π₂) x₀
      rw [hc]
      have hm : (mundiciPointedFunctor.{u}.map π₂ y).val = (POInterval.mapHom π₂.hom y).val := rfl
      rw [hm, POInterval.mapHom_coe]
      rfl
    rw [hL, hR] at hnat
    have hzero : (isoHom.app Z (0 : POInterval Z.maxUnitSubgroup.toPointedPOGroup)).val =
        (ULift.up (0 : ℤ) : Z) := by
      have h0 := (isoHom.app Z).hom.map_zero
      change isoHom.app Z (0 : POInterval Z.maxUnitSubgroup.toPointedPOGroup) =
        (0 : POInterval Z) at h0
      rw [h0, POInterval.coe_zero]
      rfl
    rw [hzero] at hnat
    exact (ULift.up.inj hnat).symm
  have hnatφ := congrArg (fun k : (POGUnitCat.maxUnitSubgroup.{u} ⋙
      mundiciFunctor.{u}).obj Q ⟶ mundiciPointedFunctor.{u}.obj P ↦ (k x₀).val)
    (isoHom.naturality φ)
  have hLφ : (((POGUnitCat.maxUnitSubgroup.{u} ⋙ mundiciFunctor.{u}).map φ ≫
      isoHom.app P) x₀).val = (isoHom.app P x').val := by
    have hc := EffectCat.comp_apply
      ((POGUnitCat.maxUnitSubgroup.{u} ⋙ mundiciFunctor.{u}).map φ) (isoHom.app P) x₀
    rw [hc, hφx₀]
  have hRφ : ((isoHom.app Q ≫ mundiciPointedFunctor.{u}.map φ) x₀).val =
      y.val.down.1 • x'.val.val + y.val.down.2 • (P.point - x'.val.val) := by
    have hc := EffectCat.comp_apply (isoHom.app Q) (mundiciPointedFunctor.{u}.map φ) x₀
    rw [hc]
    have hm : (mundiciPointedFunctor.{u}.map φ y).val = (POInterval.mapHom φ.hom y).val := rfl
    rw [hm, POInterval.mapHom_coe]
    rfl
  rw [hLφ, hRφ] at hnatφ
  change (isoHom.app P x').val = x'.val.val
  rw [hnatφ, hy1, hy2]
  simp

private def coneQ (n : ℕ) : AddSubmonoid (ULift.{u} (ℤ × ℤ)) where
  carrier := { p | (n : ℤ) * |p.down.2| ≤ p.down.1 }
  zero_mem' := by simp
  add_mem' := fun {p q} hp hq ↦ by
    have hp' : (n : ℤ) * |p.down.2| ≤ p.down.1 := hp
    have hq' : (n : ℤ) * |q.down.2| ≤ q.down.1 := hq
    have h1 : (n : ℤ) * |p.down.2 + q.down.2| ≤ (n : ℤ) * (|p.down.2| + |q.down.2|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg n)
    rw [mul_add] at h1
    exact h1.trans (add_le_add hp' hq')

private lemma coneQ_isPointed (n : ℕ) [NeZero n] : (coneQ.{u} n).IsPointed := by
  intro p hp hnp
  have hn_pos : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hp' : (n : ℤ) * |p.down.2| ≤ p.down.1 := hp
  have hnp' : (n : ℤ) * |p.down.2| ≤ -p.down.1 := by simpa [coneQ] using hnp
  have h2 : (n : ℤ) * |p.down.2| = 0 := by nlinarith [abs_nonneg p.down.2]
  have hb : p.down.2 = 0 := abs_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hn_pos.ne')
  have ha : p.down.1 = 0 := by
    rw [hb, abs_zero, mul_zero] at hp' hnp'
    omega
  exact ULift.ext (Prod.ext ha hb)

private instance instFactIsPointedConeQ {n : ℕ} [NeZero n] : Fact (coneQ.{u} n).IsPointed :=
  ⟨coneQ_isPointed n⟩

private lemma groupQ_isOrderUnit (n : ℕ) [NeZero n] :
    Order.IsOrderUnit (Order.WithCone.toCone (coneQ.{u} n) (ULift.up (1, 0))) :=
  Order.IsOrderUnit.of_forall_exists_le_nsmul
    ((@Order.WithCone.nonneg_iff_mem _ _ (coneQ.{u} n) ⟨coneQ_isPointed n⟩ _).mpr
      (by rw [Order.WithCone.ofCone_toCone]; simp [coneQ])) fun x ↦ by
      let p := Order.WithCone.ofCone (coneQ.{u} n) x
      refine ⟨p.down.1.natAbs + n * p.down.2.natAbs,
        (@Order.WithCone.le_iff_sub_mem _ _ (coneQ.{u} n) ⟨coneQ_isPointed n⟩ _ _).mpr ?_⟩
      rw [map_nsmul, Order.WithCone.ofCone_toCone]
      change (n : ℤ) * |((p.down.1.natAbs + n * p.down.2.natAbs) • (1, 0) - p.down).2| ≤
        ((p.down.1.natAbs + n * p.down.2.natAbs) • (1, 0) - p.down).1
      simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, mul_zero, zero_sub, abs_neg,
        Prod.fst_sub, Prod.smul_fst, mul_one, ← natCast_zsmul]
      push_cast
      have hnat2 : (p.down.2.natAbs : ℤ) = |p.down.2| := Int.natCast_natAbs p.down.2
      have hnat1 : (p.down.1.natAbs : ℤ) = |p.down.1| := Int.natCast_natAbs p.down.1
      nlinarith [abs_nonneg p.down.1, le_abs_self p.down.1]

private noncomputable abbrev groupQ (n : ℕ) [NeZero n] : UnitalPOGroup.{u} :=
  UnitalPOGroup.of (Order.WithCone (coneQ.{u} n))
    (Order.WithCone.toCone (coneQ.{u} n) (ULift.up (1, 0))) (groupQ_isOrderUnit n)

private lemma inclusionAdjunction_unit_app_val (U : POGUnitCat.{u}) (u : U) :
    ((Order.POGUnitCat.inclusionAdjunction.{u}.unit.app U) u).val = u := by
  obtain ⟨m, hm_lo, hm_hi⟩ := U.isOrderUnit_unit.2 u
  have hn_pos : (0 : ℤ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hu_hi : u ≤ (m + 1) • U.unit :=
    hm_hi.trans (by
      rw [add_nsmul, one_nsmul]
      exact le_add_of_nonneg_right U.isOrderUnit_unit.nonneg)
  have hu_lo : -((m + 1) • U.unit) ≤ u :=
    (neg_le_neg (by
      rw [add_nsmul, one_nsmul]
      exact le_add_of_nonneg_right U.isOrderUnit_unit.nonneg)).trans hm_lo
  let Q : POGUnitCat.{u} := groupQ.{u} (m + 1)
  let Z : POGUnitCat.{u} := uliftIntUnitalPOGroup.{u}
  let π₀ : Q ⟶ Z := POGUnitCat.ofHom
    { toOrderAddMonoidHom :=
        { toFun := fun x ↦ ULift.up (Order.WithCone.ofCone (coneQ (m + 1)) x).down.1
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl
          monotone' := fun x y hxy ↦ by
            have hd : ((m + 1 : ℕ) : ℤ) * |(Order.WithCone.ofCone (coneQ (m + 1)) y -
                Order.WithCone.ofCone (coneQ (m + 1)) x).down.2| ≤
                (Order.WithCone.ofCone (coneQ (m + 1)) y -
                Order.WithCone.ofCone (coneQ (m + 1)) x).down.1 :=
              (@Order.WithCone.le_iff_sub_mem _ _ (coneQ.{u} (m + 1))
                ⟨coneQ_isPointed (m + 1)⟩ _ _).mp hxy
            have hnonneg : 0 ≤ (Order.WithCone.ofCone (coneQ (m + 1)) y -
                Order.WithCone.ofCone (coneQ (m + 1)) x).down.1 :=
              le_trans (mul_nonneg hn_pos.le (abs_nonneg _)) hd
            exact ULift.up_le.mpr (sub_nonneg.mp hnonneg) }
      map_unit' := rfl }
  let π₁ : Q ⟶ Z := POGUnitCat.ofHom
    { toOrderAddMonoidHom :=
        { toFun := fun x ↦ ULift.up ((Order.WithCone.ofCone (coneQ (m + 1)) x).down.1 +
            (Order.WithCone.ofCone (coneQ (m + 1)) x).down.2)
          map_zero' := rfl
          map_add' := fun x y ↦ ULift.ext (by
            change (Order.WithCone.ofCone (coneQ (m + 1)) (x + y)).down.1 +
                (Order.WithCone.ofCone (coneQ (m + 1)) (x + y)).down.2 =
              ((Order.WithCone.ofCone (coneQ (m + 1)) x).down.1 +
                (Order.WithCone.ofCone (coneQ (m + 1)) x).down.2) +
              ((Order.WithCone.ofCone (coneQ (m + 1)) y).down.1 +
                (Order.WithCone.ofCone (coneQ (m + 1)) y).down.2)
            simp only [map_add, ULift.add_down, Prod.fst_add, Prod.snd_add]
            ring)
          monotone' := fun x y hxy ↦ by
            have hd : ((m + 1 : ℕ) : ℤ) * |(Order.WithCone.ofCone (coneQ (m + 1)) y -
                Order.WithCone.ofCone (coneQ (m + 1)) x).down.2| ≤
                (Order.WithCone.ofCone (coneQ (m + 1)) y -
                Order.WithCone.ofCone (coneQ (m + 1)) x).down.1 :=
              (@Order.WithCone.le_iff_sub_mem _ _ (coneQ.{u} (m + 1))
                ⟨coneQ_isPointed (m + 1)⟩ _ _).mp hxy
            have hsub : 0 ≤ (Order.WithCone.ofCone (coneQ (m + 1)) y -
                Order.WithCone.ofCone (coneQ (m + 1)) x).down.1 +
                (Order.WithCone.ofCone (coneQ (m + 1)) y -
                Order.WithCone.ofCone (coneQ (m + 1)) x).down.2 := by
              nlinarith [neg_le_abs (Order.WithCone.ofCone (coneQ (m + 1)) y -
                  Order.WithCone.ofCone (coneQ (m + 1)) x).down.2,
                abs_nonneg (Order.WithCone.ofCone (coneQ (m + 1)) y -
                  Order.WithCone.ofCone (coneQ (m + 1)) x).down.2]
            simp only [ULift.sub_down, Prod.fst_sub, Prod.snd_sub] at hsub
            exact ULift.up_le.mpr (by
              change (Order.WithCone.ofCone (coneQ (m + 1)) x).down.1 +
                  (Order.WithCone.ofCone (coneQ (m + 1)) x).down.2 ≤
                (Order.WithCone.ofCone (coneQ (m + 1)) y).down.1 +
                  (Order.WithCone.ofCone (coneQ (m + 1)) y).down.2
              linarith) }
      map_unit' := rfl }
  let φ : Q ⟶ U := POGUnitCat.ofHom
    { toOrderAddMonoidHom :=
        { toFun := fun x ↦ (Order.WithCone.ofCone (coneQ (m + 1)) x).down.1 • U.unit +
            (Order.WithCone.ofCone (coneQ (m + 1)) x).down.2 • u
          map_zero' := by simp
          map_add' := fun _ _ ↦ by simp only [map_add, ULift.add_down, Prod.fst_add,
            Prod.snd_add, add_zsmul]; abel
          monotone' := fun x y hxy ↦ by
            let d := Order.WithCone.ofCone (coneQ (m + 1)) y -
              Order.WithCone.ofCone (coneQ (m + 1)) x
            have hd : ((m + 1 : ℕ) : ℤ) * |d.down.2| ≤ d.down.1 :=
              (@Order.WithCone.le_iff_sub_mem _ _ (coneQ.{u} (m + 1))
                ⟨coneQ_isPointed (m + 1)⟩ _ _).mp hxy
            have hbu : -((((m + 1 : ℕ) : ℤ) * |d.down.2|) • U.unit) ≤ d.down.2 • u := by
              by_cases hb : 0 ≤ d.down.2
              · rw [abs_of_nonneg hb, mul_comm, mul_zsmul, natCast_zsmul, ← zsmul_neg]
                exact zsmul_le_zsmul_right hb hu_lo
              · have hnb : 0 ≤ -d.down.2 := by linarith
                rw [abs_of_neg (not_le.mp hb)]
                have h1 : (-d.down.2) • u ≤ (-d.down.2) • ((m + 1) • U.unit) :=
                  zsmul_le_zsmul_right hnb hu_hi
                calc -((((m + 1 : ℕ) : ℤ) * -d.down.2) • U.unit)
                    = -((-d.down.2) • ((m + 1) • U.unit)) := by
                      rw [mul_comm, mul_zsmul, natCast_zsmul]
                  _ ≤ -((-d.down.2) • u) := neg_le_neg h1
                  _ = d.down.2 • u := by rw [← neg_smul, neg_neg]
            have hdu : -(d.down.1 • U.unit) ≤ d.down.2 • u :=
              (neg_le_neg (zsmul_le_zsmul_left U.isOrderUnit_unit.nonneg hd)).trans hbu
            have hdiff : 0 ≤ d.down.1 • U.unit + d.down.2 • u :=
              neg_le_iff_add_nonneg'.mp hdu
            have heq : (Order.WithCone.ofCone (coneQ (m + 1)) y).down.1 • U.unit +
                (Order.WithCone.ofCone (coneQ (m + 1)) y).down.2 • u -
                ((Order.WithCone.ofCone (coneQ (m + 1)) x).down.1 • U.unit +
                (Order.WithCone.ofCone (coneQ (m + 1)) x).down.2 • u) =
                d.down.1 • U.unit + d.down.2 • u := by
              simp only [d, ULift.sub_down, Prod.fst_sub, Prod.snd_sub, sub_zsmul]
              abel
            exact sub_nonneg.mp (heq ▸ hdiff) }
      map_unit' := by
        change (1 : ℤ) • U.unit + (0 : ℤ) • u = U.unit
        simp }
  let unit := Order.POGUnitCat.inclusionAdjunction.{u}.unit
  let u₀ : Q := Order.WithCone.toCone (coneQ (m + 1)) (ULift.up (0, 1))
  let y : Q := (unit.app Q u₀).val
  have hy_fst : (Order.WithCone.ofCone (coneQ (m + 1)) y).down.1 = 0 := by
    have hnat := congrArg (fun k : Q ⟶ (POGUnitCat.inclusion.{u} ⋙
        POGUnitCat.maxUnitSubgroup.{u}).obj Z ↦ (k u₀).val) (unit.naturality π₀)
    have hL : (((𝟭 POGUnitCat.{u}).map π₀ ≫ unit.app Z) u₀).val =
        (unit.app Z (((𝟭 POGUnitCat.{u}).map π₀) u₀)).val :=
      congrArg Subtype.val
        (POGUnitCat.comp_apply ((𝟭 POGUnitCat.{u}).map π₀) (unit.app Z) u₀)
    have hR : ((unit.app Q ≫ (POGUnitCat.inclusion.{u} ⋙
        POGUnitCat.maxUnitSubgroup.{u}).map π₀) u₀).val = π₀ y := by
      have hc : (unit.app Q ≫ (POGUnitCat.inclusion.{u} ⋙
          POGUnitCat.maxUnitSubgroup.{u}).map π₀) u₀ =
          POGUnitCat.maxUnitSubgroup.{u}.map (POGUnitCat.inclusion.{u}.map π₀)
            (unit.app Q u₀) :=
        POGUnitCat.comp_apply (unit.app Q) _ u₀
      exact (congrArg Subtype.val hc).trans
        (POGUnitCat.maxUnitSubgroup_map_apply _ (unit.app Q u₀))
    rw [hL, hR] at hnat
    have h0 : ((𝟭 POGUnitCat.{u}).map π₀) u₀ = 0 := rfl
    rw [h0, map_zero] at hnat
    have hnat' : (ULift.up (0 : ℤ) : Z) = π₀ y := hnat
    exact (ULift.up.inj hnat').symm
  have hy_snd : (Order.WithCone.ofCone (coneQ (m + 1)) y).down.2 = 1 := by
    have hnat := congrArg (fun k : Q ⟶ (POGUnitCat.inclusion.{u} ⋙
        POGUnitCat.maxUnitSubgroup.{u}).obj Z ↦ (k u₀).val) (unit.naturality π₁)
    have hL : (((𝟭 POGUnitCat.{u}).map π₁ ≫ unit.app Z) u₀).val =
        (unit.app Z (((𝟭 POGUnitCat.{u}).map π₁) u₀)).val :=
      congrArg Subtype.val
        (POGUnitCat.comp_apply ((𝟭 POGUnitCat.{u}).map π₁) (unit.app Z) u₀)
    have hR : ((unit.app Q ≫ (POGUnitCat.inclusion.{u} ⋙
        POGUnitCat.maxUnitSubgroup.{u}).map π₁) u₀).val = π₁ y := by
      have hc : (unit.app Q ≫ (POGUnitCat.inclusion.{u} ⋙
          POGUnitCat.maxUnitSubgroup.{u}).map π₁) u₀ =
          POGUnitCat.maxUnitSubgroup.{u}.map (POGUnitCat.inclusion.{u}.map π₁)
            (unit.app Q u₀) :=
        POGUnitCat.comp_apply (unit.app Q) _ u₀
      exact (congrArg Subtype.val hc).trans
        (POGUnitCat.maxUnitSubgroup_map_apply _ (unit.app Q u₀))
    rw [hL, hR] at hnat
    have h1 : ((𝟭 POGUnitCat.{u}).map π₁) u₀ = Z.unit := rfl
    rw [h1] at hnat
    have hunitZ : ((unit.app Z) Z.unit).val = Z.unit := by
      have hu1 := congrArg Subtype.val ((unit.app Z).hom.map_unit)
      exact hu1.trans Z.toPointedPOGroup.coe_maxUnitSubgroup_unit
    have hnat' : (ULift.up ((Order.WithCone.ofCone (coneQ (m + 1)) y).down.1 +
        (Order.WithCone.ofCone (coneQ (m + 1)) y).down.2) : Z) = (ULift.up (1 : ℤ) : Z) :=
      (hunitZ.symm.trans hnat).symm
    have hsum := ULift.up.inj hnat'
    rw [hy_fst, zero_add] at hsum
    exact hsum
  have hy_eq : y = u₀ := by
    apply (Order.WithCone.ofCone (coneQ (m + 1))).injective
    apply ULift.ext
    exact Prod.ext hy_fst hy_snd
  have hnatφ := congrArg (fun k : Q ⟶ (POGUnitCat.inclusion.{u} ⋙
      POGUnitCat.maxUnitSubgroup.{u}).obj U ↦ (k u₀).val) (unit.naturality φ)
  have hLφ : (((𝟭 POGUnitCat.{u}).map φ ≫ unit.app U) u₀).val =
      (unit.app U (((𝟭 POGUnitCat.{u}).map φ) u₀)).val :=
    congrArg Subtype.val
      (POGUnitCat.comp_apply ((𝟭 POGUnitCat.{u}).map φ) (unit.app U) u₀)
  have hRφ : ((unit.app Q ≫ (POGUnitCat.inclusion.{u} ⋙
      POGUnitCat.maxUnitSubgroup.{u}).map φ) u₀).val = φ y := by
    have hc : (unit.app Q ≫ (POGUnitCat.inclusion.{u} ⋙
        POGUnitCat.maxUnitSubgroup.{u}).map φ) u₀ =
        POGUnitCat.maxUnitSubgroup.{u}.map (POGUnitCat.inclusion.{u}.map φ)
          (unit.app Q u₀) :=
      POGUnitCat.comp_apply (unit.app Q) _ u₀
    exact (congrArg Subtype.val hc).trans
      (POGUnitCat.maxUnitSubgroup_map_apply _ (unit.app Q u₀))
  rw [hLφ, hRφ] at hnatφ
  have hφu₀ : φ u₀ = u := by
    change (0 : ℤ) • U.unit + (1 : ℤ) • u = u
    simp
  have hφu₀' : ((𝟭 POGUnitCat.{u}).map φ) u₀ = u := hφu₀
  rw [hφu₀'] at hnatφ
  exact hnatφ.trans (by rw [hy_eq, hφu₀])

/-- Action of `gr_pointed_homEquiv E P g` on `a : E`: evaluation at `ofGr E a`. -/
@[simp, grind =] theorem gr_pointed_homEquiv_apply_coe (E : EffectCat.{u})
    (P : POGPointedCat.{u}) (g : (universalGroup E).toPointedPOGroup ⟶ P) (a : E) :
    (gr_pointed_homEquiv E P g a).val = g (universalGroup.ofGr E a) := by
  let g' : (Order.universalGroupFunctor.{u} ⋙ Order.POGUnitCat.inclusion.{u}).obj E ⟶ P := g
  have h0 : gr_pointed_homEquiv E P g =
      ((Order.universalGroupAdjunction.{u}.comp
        Order.POGUnitCat.inclusionAdjunction.{u}).homEquiv E P g') ≫
        Order.mundiciMaxUnitSubgroupIso.{u}.hom.app P :=
    Adjunction.homEquiv_ofNatIsoRight_apply _ _ g'
  rw [h0, EffectCat.comp_apply]
  have hval := mundiciMaxUnitSubgroupIso_hom_app_val P
    ((Order.universalGroupAdjunction.{u}.comp
      Order.POGUnitCat.inclusionAdjunction.{u}).homEquiv E P g' a)
  change POInterval.val (Order.mundiciMaxUnitSubgroupIso.{u}.hom.app P _) = _
  rw [hval, Adjunction.comp_homEquiv]
  dsimp only [Equiv.trans_apply]
  let g1 : universalGroupFunctor.obj E ⟶ POGUnitCat.maxUnitSubgroup.obj P :=
    Order.POGUnitCat.inclusionAdjunction.{u}.homEquiv (universalGroupFunctor.obj E) P g'
  change (Order.universalGroupAdjunction.{u}.homEquiv E (POGUnitCat.maxUnitSubgroup.obj P)
    g1 a).val.val = g (universalGroup.ofGr E a)
  rw [Adjunction.homEquiv_unit, EffectCat.comp_apply]
  have hm : (Order.mundiciFunctor.{u}.map g1
      (Order.universalGroupAdjunction.{u}.unit.app E a)).val =
      g1 (Order.universalGroupAdjunction.{u}.unit.app E a).val := by
    let z : POInterval (universalGroupFunctor.{u}.obj E).toPointedPOGroup :=
      Order.universalGroupAdjunction.{u}.unit.app E a
    change (POInterval.mapHom g1.hom.toPointedPOGroupHom z).val = g1 z.val
    rw [POInterval.mapHom_coe, UnitalPOGroupHom.toPointedPOGroupHom_apply]
  have hu : (Order.universalGroupAdjunction.{u}.unit.app E a).val =
      universalGroup.ofGr E a :=
    (congrArg (fun k : E ⟶ (Order.universalGroupFunctor.{u} ⋙
        Order.mundiciFunctor.{u}).obj E ↦ (k a).val)
      (Order.universalGroupAdjunction_unit_app E)).trans (universalGroup.unitHom_coe E a)
  rw [hm, hu]
  have hg1 : g1 =
      Order.POGUnitCat.inclusionAdjunction.{u}.unit.app (universalGroupFunctor.obj E) ≫
        Order.POGUnitCat.maxUnitSubgroup.map g' :=
    Adjunction.homEquiv_unit _ _ _ _
  let u : universalGroupFunctor.{u}.obj E := universalGroup.ofGr E a
  have hg1a : (g1 u).val = g' u := by
    rw [hg1, POGUnitCat.comp_apply]
    exact (POGUnitCat.maxUnitSubgroup_map_apply g' _).trans
      (congrArg g' (inclusionAdjunction_unit_app_val (universalGroupFunctor.{u}.obj E) u))
  exact hg1a

/-- Action of `(gr_pointed_homEquiv E P).symm f` on `ofGr E a`. -/
@[simp, grind =] theorem gr_pointed_homEquiv_symm_ofGr (E : EffectCat.{u})
    (P : POGPointedCat.{u}) (f : E ⟶ mundiciPointedFunctor.obj P) (a : E) :
    (gr_pointed_homEquiv E P).symm f (universalGroup.ofGr E a) = (f a).val := by
  have h := gr_pointed_homEquiv_apply_coe E P ((gr_pointed_homEquiv E P).symm f) a
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Naturality of `gr_pointed_homEquiv` in `E`. -/
theorem gr_pointed_homEquiv_natural_left {E₁ E₂ : EffectCat.{u}} (P : POGPointedCat.{u})
    (φ : E₁ ⟶ E₂) (g : (universalGroup E₂).toPointedPOGroup ⟶ P) :
    gr_pointed_homEquiv E₁ P
        ((Order.universalGroupFunctor.{u} ⋙ Order.POGUnitCat.inclusion.{u}).map φ ≫ g) =
      φ ≫ gr_pointed_homEquiv E₂ P g :=
  grPointedAdjunction.homEquiv_naturality_left φ g

/-- Naturality of `gr_pointed_homEquiv` in `P`. -/
theorem gr_pointed_homEquiv_natural_right (E : EffectCat.{u}) {P₁ P₂ : POGPointedCat.{u}}
    (g : (universalGroup E).toPointedPOGroup ⟶ P₁) (ψ : P₁ ⟶ P₂) :
    gr_pointed_homEquiv E P₂ (g ≫ ψ) =
      gr_pointed_homEquiv E P₁ g ≫ Order.mundiciPointedFunctor.{u}.map ψ :=
  grPointedAdjunction.homEquiv_naturality_right g ψ

/-- Pointwise orthogonality criterion on `UnitalPOGHomGEA A B` (`[A, B]_GEA`): `g₁ ⊥ g₂` if
and only if `g₁ A.unit + g₂ A.unit ≤ B.unit`. -/
theorem unitalPOGHomGEA_ortho_iff {A : UnitalPOGroup.{u}} {B : UnitalPOGroup.{v}}
    (g₁ g₂ : UnitalPOGHomGEA A B) :
    Ortho g₁ g₂ ↔ g₁ A.unit + g₂ A.unit ≤ B.unit :=
  UnitalPOGHomGEA.ortho_iff

/-- Internalization Lemma (`eq:internalAdj`): generalized effect algebra isomorphism
`[E, Γ(B, v)] ≃ [Gr(E), (B, v)]_GEA`. -/
@[expose] noncomputable def geaHom_iso_unitalPOGHomGEA (E : Type u) [EffectAlgebra E]
    (B : UnitalPOGroup.{v}) :
    GEAIso (GEAHom E (POInterval B.toPointedPOGroup))
      (UnitalPOGHomGEA (universalGroup E) B) :=
  Order.geaHomEquivUniversalHom E B

/-- Definitional formula for `geaHom_iso_unitalPOGHomGEA`. -/
theorem geaHom_iso_unitalPOGHomGEA_def (E : Type u) [EffectAlgebra E]
    (B : UnitalPOGroup.{v}) :
    geaHom_iso_unitalPOGHomGEA E B = Order.geaHomEquivUniversalHom E B := rfl

/-- Evaluation of `geaHom_iso_unitalPOGHomGEA E B f` at `ofGr E a`. -/
@[simp, grind =] theorem geaHom_iso_unitalPOGHomGEA_ofGr (E : Type u) [EffectAlgebra E]
    (B : UnitalPOGroup.{v}) (f : GEAHom E (POInterval B.toPointedPOGroup)) (a : E) :
    geaHom_iso_unitalPOGHomGEA E B f (universalGroup.ofGr E a) = f a :=
  geaHomEquivUniversalHom_ofGr E B f a

/-- Evaluation of `(geaHom_iso_unitalPOGHomGEA E B).symm g` (the map `Φ(g) = g ∘ η_E`) at
`a : E`. -/
@[simp, grind =] theorem geaHom_iso_unitalPOGHomGEA_symm_coe (E : Type u) [EffectAlgebra E]
    (B : UnitalPOGroup.{v}) (g : UnitalPOGHomGEA (universalGroup E) B) (a : E) :
    (((geaHom_iso_unitalPOGHomGEA E B).symm g a : POInterval B.toPointedPOGroup) : B) =
      g (universalGroup.ofGr E a) :=
  geaHomEquivUniversalHom_symm_coe E B g a

/-- Naturality of `geaHom_iso_unitalPOGHomGEA` in the effect algebra argument `E`. -/
theorem geaHom_iso_unitalPOGHomGEA_natural_left
    {E₁ E₂ : Type u} [EffectAlgebra E₁] [EffectAlgebra E₂]
    (B : UnitalPOGroup.{v}) (φ : EffectAlgebraHom E₁ E₂)
    (f : GEAHom E₂ (POInterval B.toPointedPOGroup)) (x : universalGroup E₁) :
    geaHom_iso_unitalPOGHomGEA E₁ B (f.comp φ.toGEAHom) x =
      geaHom_iso_unitalPOGHomGEA E₂ B f (universalGroup.mapHom φ x) :=
  geaHomEquivUniversalHom_comp_left B φ f x

/-- Naturality of `geaHom_iso_unitalPOGHomGEA` in the unital po-group argument `B`. -/
theorem geaHom_iso_unitalPOGHomGEA_natural_right (E : Type u) [EffectAlgebra E]
    {B₁ B₂ : UnitalPOGroup.{v}} (ψ : UnitalPOGroupHom B₁ B₂)
    (f : GEAHom E (POInterval B₁.toPointedPOGroup)) (x : universalGroup E) :
    geaHom_iso_unitalPOGHomGEA E B₂
        ((POInterval.mapHom ψ.toPointedPOGroupHom).toGEAHom.comp f) x =
      ψ (geaHom_iso_unitalPOGHomGEA E B₁ f x) :=
  geaHomEquivUniversalHom_comp_right E ψ f x

/-- Naturality of the inverse map `Φ = (geaHom_iso_unitalPOGHomGEA · ·).symm` in `E`. -/
theorem geaHom_iso_unitalPOGHomGEA_symm_natural_left
    {E₁ E₂ : Type u} [EffectAlgebra E₁] [EffectAlgebra E₂]
    (B : UnitalPOGroup.{v}) (φ : EffectAlgebraHom E₁ E₂)
    (g : UnitalPOGHomGEA (universalGroup E₂) B) (a : E₁) :
    (((geaHom_iso_unitalPOGHomGEA E₁ B).symm
        { toOrderAddMonoidHom :=
            g.toOrderAddMonoidHom.comp (universalGroup.mapHom φ).toOrderAddMonoidHom
          map_unit_le' := by
            simpa [UnitalPOGroupHom.map_unit] using g.map_unit_le } a :
      POInterval B.toPointedPOGroup) : B) =
      (((geaHom_iso_unitalPOGHomGEA E₂ B).symm g (φ a) : POInterval B.toPointedPOGroup) : B) := by
  rw [geaHom_iso_unitalPOGHomGEA_symm_coe, geaHom_iso_unitalPOGHomGEA_symm_coe]
  change g (universalGroup.mapHom φ (universalGroup.ofGr E₁ a)) = g (universalGroup.ofGr E₂ (φ a))
  rw [universalGroup.mapHom_ofGr]

/-- Naturality of the inverse map `Φ = (geaHom_iso_unitalPOGHomGEA · ·).symm` in `B`. -/
theorem geaHom_iso_unitalPOGHomGEA_symm_natural_right (E : Type u) [EffectAlgebra E]
    {B₁ B₂ : UnitalPOGroup.{v}} (ψ : UnitalPOGroupHom B₁ B₂)
    (g : UnitalPOGHomGEA (universalGroup E) B₁) (a : E) :
    (((geaHom_iso_unitalPOGHomGEA E B₂).symm
        { toOrderAddMonoidHom := ψ.toOrderAddMonoidHom.comp g.toOrderAddMonoidHom
          map_unit_le' := by
            calc ψ (g (universalGroup E).unit) ≤ ψ B₁.unit := OrderHomClass.mono ψ g.map_unit_le
              _ = B₂.unit := ψ.map_unit } a : POInterval B₂.toPointedPOGroup) : B₂) =
      ψ (((geaHom_iso_unitalPOGHomGEA E B₁).symm g a : POInterval B₁.toPointedPOGroup) : B₁) := by
  rw [geaHom_iso_unitalPOGHomGEA_symm_coe, geaHom_iso_unitalPOGHomGEA_symm_coe]
  rfl

/-- Explicit equivalence of orthogonality under `Φ` (lines 458–461 of the paper):
`g₁ ⊥ g₂ ↔ g₁ u + g₂ u ≤ v ↔ Φ(g₁) ⊥ Φ(g₂)`. -/
theorem geaHom_iso_unitalPOGHomGEA_symm_ortho_iff (E : Type u) [EffectAlgebra E]
    (B : UnitalPOGroup.{v}) (g₁ g₂ : UnitalPOGHomGEA (universalGroup E) B) :
    (Ortho g₁ g₂ ↔ g₁ (universalGroup E).unit + g₂ (universalGroup E).unit ≤ B.unit) ∧
      (Ortho g₁ g₂ ↔
        Ortho ((geaHom_iso_unitalPOGHomGEA E B).symm g₁)
          ((geaHom_iso_unitalPOGHomGEA E B).symm g₂)) :=
  ⟨unitalPOGHomGEA_ortho_iff g₁ g₂,
    ((geaHom_iso_unitalPOGHomGEA E B).symm.ortho_iff).symm⟩

end PointedAndInternalAdjunction

end Papers.arxiv_2503_01365
