module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Alexander Bilokon, "Computation as a
   Game", arXiv:2511.00058, https://arxiv.org/abs/2511.00058. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Topos.Sheaf
public import PaperLib.CategoryTheory.Monad.MealyCoalgebra
public import Papers.arxiv_2511_00058.Defs

import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Computation as a Categorical Game (`arXiv:2511.00058`, §4)

This module formalizes Section 4 (`main.tex:196-272`) of Paul Alexander Bilokon,
*"Computation as a Game"* (`arXiv:2511.00058`), under standard Lean axioms:

* **§4.1 (`main.tex:199-209`)**: Internal refinement relation `MorphismRefines` and internal-hom
  postcomposition endomaps in a monoidal/cartesian closed category.
* **§4.2 (`main.tex:210-233`, Definition 4.1)**: Algorithm action endofunctor
  `algFunctor A : C ⥤ C`, contravariant Nature reaction functor `natFunctorOp B : Cᵒᵖ ⥤ C`,
  composite `compFunctorOp A B : Cᵒᵖ ⥤ C`, covariant Mealy interaction endofunctor
  `mealyGameFunctor A B : C ⥤ C`, `IsCategoricalEquilibrium` on endofunctor coalgebras, Lambek's
  fixed-point characterization, and cardinality refutations (`not_nonempty_bool_equiv_comp_bool`,
  `not_nonempty_prop_equiv_comp_prop`) explaining why `B^{A × X}` with `X` in the contravariant
  exponent requires the covariant coalgebraic formulation.
* **§4.3 & §4.4 (`main.tex:234-272`, Definition 4.2 & Theorem 4.3)**: Wide resource-bounded
  morphism classes, the category `FeasibleCat` of encoded domains and polynomial-time morphisms,
  its Grothendieck presheaf topos `FeasibleTopos = FeasibleCatᵒᵖ ⥤ Type 1` (equipped with
  `MonoidalClosed` and subobject classifier `CategoryTheory.Presheaf.classifier`), existential
  witness-projection closure `WitnessExistsClosure` (left adjoint `∃_π ⊣ π*` and equivalence
  with `Cslib.Complexity.NP`), deterministic and existential endofunctors `detFunctor` and
  `existFunctor`, and **Theorem 4.3 (`categorical_P_eq_NP_iff`)** proving that `P = NP` across
  all encoded domains if and only if `detFunctor ≅ existFunctor` in `FeasibleTopos ⥤ FeasibleTopos`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace Papers.arxiv_2511_00058

section MorphismsAndGameFunctors

/-- Morphism refinement relation `x ⊑ y ↔ ∃ m : A ⟶ B, x ≫ m = y` (`main.tex:206`). -/
def MorphismRefines {C : Type*} [Category C] {Z A B : C} (x : Z ⟶ A) (y : Z ⟶ B) : Prop :=
  ∃ m : A ⟶ B, x ≫ m = y

/-- Reflexivity of `MorphismRefines` when domain and codomain coincide. -/
theorem morphismRefines_refl {C : Type*} [Category C] {Z A : C} (x : Z ⟶ A) :
    MorphismRefines x x :=
  ⟨𝟙 A, Category.comp_id x⟩

/-- Transitivity of `MorphismRefines` across composable morphisms. -/
theorem morphismRefines_trans {C : Type*} [Category C] {Z A B D : C}
    {x : Z ⟶ A} {y : Z ⟶ B} {z : Z ⟶ D}
    (hxy : MorphismRefines x y) (hyz : MorphismRefines y z) :
    MorphismRefines x z := by
  rcases hxy with ⟨m₁, rfl⟩
  rcases hyz with ⟨m₂, rfl⟩
  exact ⟨m₁ ≫ m₂, (Category.assoc x m₁ m₂).symm⟩

/-- Internal-hom postcomposition endomap `T_m : (A ⟹ B) ⟶ (A ⟹ B)` induced by `m : B ⟶ B`
(`main.tex:208`). -/
def ihomPostcomp {C : Type*} [Category C] [MonoidalCategory C] (A : C) [Closed A]
    {B : C} (m : B ⟶ B) : (ihom A).obj B ⟶ (ihom A).obj B :=
  (ihom A).map m

/-- Algorithm action endofunctor `Alg(X) = A ⊗ X` (`main.tex:214`). -/
@[expose]
def algFunctor {C : Type*} [Category C] [MonoidalCategory C] (A : C) : C ⥤ C :=
  tensorLeft A

/-- Contravariant Nature reaction functor `Nat(Xᵒᵖ) = (X ⟹ B)` (`main.tex:215`). -/
@[expose]
def natFunctorOp {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]
    (B : C) : Cᵒᵖ ⥤ C :=
  PaperLib.CategoryTheory.expContravariantFunctor B

/-- Contravariant composite exponential functor `Comp(Xᵒᵖ) = (A ⊗ X ⟹ B)` (`main.tex:220`). -/
@[expose]
def compFunctorOp {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]
    (A B : C) : Cᵒᵖ ⥤ C :=
  (algFunctor A).op ⋙ natFunctorOp B

@[simp]
theorem compFunctorOp_obj {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]
    (A B : C) (X : Cᵒᵖ) :
    (compFunctorOp A B).obj X = (ihom (A ⊗ X.unop)).obj B := by
  rfl

/-- Covariant Mealy game interaction endofunctor `X ↦ (A ⟹ B ⊗ X)` supporting coalgebraic state
transitions and Lambek's fixed-point lemma (`PaperLib.CategoryTheory.mealyEndofunctor`). -/
@[expose]
def mealyGameFunctor {C : Type*} [Category C] [MonoidalCategory C] (A B : C) [Closed A] :
    C ⥤ C :=
  PaperLib.CategoryTheory.mealyEndofunctor A B

/-- **Definition 4.1 (`IsCategoricalEquilibrium`, `main.tex:224-230`)**: for a covariant game
endofunctor `F : C ⥤ C`, a coalgebra `G : Endofunctor.Coalgebra F`, and a target coalgebra
`T : Endofunctor.Coalgebra F`, a morphism `η : G.V ⟶ T.V` is a categorical equilibrium if it is
a coalgebra homomorphism `G.str ≫ F.map η = η ≫ T.str`. -/
def IsCategoricalEquilibrium {C : Type*} [Category C] {F : C ⥤ C}
    (G T : Endofunctor.Coalgebra F) (η : G.V ⟶ T.V) : Prop :=
  G.str ≫ F.map η = η ≫ T.str

/-- **Lambek's Lemma Characterization (`main.tex:227-229`)**: into a terminal `F`-coalgebra `T`,
`η` is a categorical equilibrium if and only if `η = G.str ≫ F.map η ≫ strInv hT`. -/
theorem isCategoricalEquilibrium_iff_lambekFixedPoint {C : Type*} [Category C] {F : C ⥤ C}
    {T : Endofunctor.Coalgebra F} (hT : Limits.IsTerminal T)
    (G : Endofunctor.Coalgebra F) (η : G.V ⟶ T.V) :
    IsCategoricalEquilibrium G T η ↔
      η = G.str ≫ F.map η ≫ Endofunctor.Coalgebra.Terminal.strInv hT :=
  PaperLib.CategoryTheory.coalgebraHom_iff_lambekFixedPoint hT G η

/-- Every `F`-coalgebra `G` admits a unique categorical equilibrium into any terminal
`F`-coalgebra `T`. -/
theorem existsUnique_categoricalEquilibrium {C : Type*} [Category C] {F : C ⥤ C}
    {T : Endofunctor.Coalgebra F} (hT : Limits.IsTerminal T)
    (G : Endofunctor.Coalgebra F) :
    ∃! η : G.V ⟶ T.V, IsCategoricalEquilibrium G T η := by
  simpa only [isCategoricalEquilibrium_iff_lambekFixedPoint hT G] using
    PaperLib.CategoryTheory.existsUnique_lambekFixedPoint hT G

/-- Variance/cardinality clarification for `main.tex:220-229`: in `Type`, placing `X` in the
contravariant exponent `B^{A × X}` admits no Lambek fixed-point bijection `B ≃ (A × B → B)` at
`A = Unit`, `B = Bool` (`2 ≠ 4`). -/
theorem not_nonempty_bool_equiv_comp_bool :
    ¬ Nonempty (Bool ≃ (Unit × Bool → Bool)) := by
  rintro ⟨e⟩
  have hcard := Fintype.card_congr e
  simp at hcard

/-- Even at the subobject classifier `Ω = Prop` of `Type`, there is no bijection
`Prop ≃ (Unit × Prop → Prop)` under standard Lean axioms. -/
theorem not_nonempty_prop_equiv_comp_prop :
    ¬ Nonempty (Prop ≃ (Unit × Prop → Prop)) := by
  classical
  rintro ⟨e⟩
  have hb : Bool ≃ Prop :=
    { toFun := fun b ↦ b = true
      invFun := fun P ↦ decide P
      left_inv := fun b ↦ by cases b <;> simp
      right_inv := fun P ↦ by by_cases h : P <;> simp [h] }
  have hprod : Unit × Bool ≃ Unit × Prop := Equiv.prodCongr (Equiv.refl Unit) hb
  have hfun : (Unit × Prop → Prop) ≃ (Unit × Bool → Bool) :=
    Equiv.arrowCongr hprod.symm hb.symm
  exact not_nonempty_bool_equiv_comp_bool ⟨hb.trans (e.trans hfun)⟩

end MorphismsAndGameFunctors

section FeasibleCategoryAndTopos

/-- Objects of the category of feasible computations: types `carrier : Type` equipped with an
injective binary encoding `enc : carrier ↪ List Bool` (`main.tex:236, 263`). -/
structure FeasibleCat : Type 1 where
  /-- Underlying data domain. -/
  carrier : Type
  /-- Injective binary encoding into `List Bool`. -/
  enc : carrier ↪ List Bool

instance : Inhabited FeasibleCat :=
  ⟨⟨Unit, Turing.MultiTapeTM.encUnit⟩⟩

/-- Predicate `C_{≤ T}` of transformations computable within resource bound `O(T(n))`
(`main.tex:236`). -/
def IsResourceBoundedHom (T : ℕ → ℕ) (X Y : FeasibleCat) (f : X.carrier → Y.carrier) : Prop :=
  ∃ S : X.carrier → ℕ,
    Turing.MultiTapeTM.ComputableInO f X.enc Y.enc (fun x ↦ T (X.enc x).length) S

/-- Morphisms of `FeasibleCat`: transformations `X.carrier → Y.carrier` computable in
polynomial time (`main.tex:239, 263`). -/
@[ext]
structure FeasibleHom (X Y : FeasibleCat) : Type where
  /-- Underlying function between encoded domains. -/
  fn : X.carrier → Y.carrier
  /-- Polynomial-time computability witness. -/
  polyTime : Turing.MultiTapeTM.ComputableInPolyTime fn X.enc Y.enc

instance instCategoryFeasibleCat : Category.{0, 1} FeasibleCat where
  Hom := FeasibleHom
  id _ := ⟨fun x ↦ x, Turing.MultiTapeTM.ComputableInPolyTime.id'⟩
  comp f g := ⟨fun x ↦ g.fn (f.fn x),
    Turing.MultiTapeTM.ComputableInPolyTime.comp' g.polyTime f.polyTime⟩
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

@[simp]
theorem feasibleCat_id_fn (X : FeasibleCat) (x : X.carrier) :
    (𝟙 X : FeasibleHom X X).fn x = x := by
  rfl

@[simp]
theorem feasibleCat_comp_fn {X Y Z : FeasibleCat} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) :
    (f ≫ g).fn x = g.fn (f.fn x) := by
  rfl

/-- Terminal one-point encoded domain `(Unit, encUnit)`. -/
@[expose]
def unitFeasibleObj : FeasibleCat :=
  ⟨Unit, Turing.MultiTapeTM.encUnit⟩

/-- Boolean truth-value encoded domain `(Bool, encBool)`. -/
@[expose]
def boolFeasibleObj : FeasibleCat :=
  ⟨Bool, Turing.MultiTapeTM.encBool⟩

/-- Bitstring encoded domain `(List Bool, encBits)`. -/
@[expose]
def bitsFeasibleObj : FeasibleCat :=
  ⟨List Bool, Turing.MultiTapeTM.encBits⟩

/-- Product encoded domain `(X × Y, encPair X.enc Y.enc)`. -/
@[expose]
def pairFeasibleObj (X Y : FeasibleCat) : FeasibleCat :=
  ⟨X.carrier × Y.carrier, Turing.MultiTapeTM.encPair X.enc Y.enc⟩

/-- Constant polynomial-time morphism `() ↦ x₀` from `unitFeasibleObj` to `X`. -/
def constFeasibleHom (X : FeasibleCat) (x₀ : X.carrier) : unitFeasibleObj ⟶ X where
  fn _ := x₀
  polyTime := Turing.MultiTapeTM.ComputableInPolyTime.const x₀

@[simp]
theorem constFeasibleHom_fn (X : FeasibleCat) (x₀ : X.carrier) (u : Unit) :
    (constFeasibleHom X x₀).fn u = x₀ := by
  rfl

/-- First-projection polynomial-time morphism `X × Y ⟶ X`. -/
def fstFeasibleHom (X Y : FeasibleCat) : pairFeasibleObj X Y ⟶ X where
  fn := Prod.fst
  polyTime := Turing.MultiTapeTM.ComputableInPolyTime.fst X.enc Y.enc

/-- Internal-logic characterization of `P`-computability (`main.tex:268`): a predicate
`L : Set X.carrier` belongs to `Cslib.Complexity.P X.enc` if and only if its characteristic map
factors as a morphism `X ⟶ boolFeasibleObj` in `FeasibleCat`. -/
theorem mem_P_iff_exists_feasibleHom (X : FeasibleCat) (L : Set X.carrier) :
    L ∈ Cslib.Complexity.P X.enc ↔
      ∃ f : X ⟶ boolFeasibleObj, ∀ x : X.carrier, x ∈ L ↔ f.fn x = true := by
  rw [Cslib.Complexity.mem_P]
  constructor
  · rintro ⟨f, hf, hiff⟩
    exact ⟨⟨f, hf⟩, hiff⟩
  · rintro ⟨f, hiff⟩
    exact ⟨f.fn, f.polyTime, hiff⟩

/-- Every `FeasibleHom` induces a polynomial-time many-one reduction along preimages. -/
theorem polyTimeReducible_preimage {X Y : FeasibleCat} (f : X ⟶ Y) (L : Set Y.carrier) :
    Cslib.Complexity.PolyTimeReducible X.enc Y.enc (f.fn ⁻¹' L) L :=
  Cslib.Complexity.polyTimeReducible_iff_manyOneReducibleBy.mpr
    ⟨f.fn, f.polyTime, fun _ ↦ Set.mem_preimage⟩

/-- Galois connection `∃_π ⊣ π*` (left Kan extension on subobject posets) between existential
direct image `Set.image π` and pullback `Set.preimage π` (`main.tex:240-242`). -/
theorem galoisConnection_exists_pullback {X Y : Type*} (π : X → Y) :
    GaloisConnection (Set.image π) (Set.preimage π) :=
  fun _ _ ↦ Set.image_subset_iff

/-- Categorical adjunction `∃_π ⊣ π*` induced by `galoisConnection_exists_pullback`. -/
def existentialDirectImageAdjunction {X Y : Type*} (π : X → Y) :
    (galoisConnection_exists_pullback π).monotone_l.functor ⊣
      (galoisConnection_exists_pullback π).monotone_u.functor :=
  (galoisConnection_exists_pullback π).adjunction

/-- Existential witness-projection closure `∃-closure(P)` over `X : FeasibleCat` along
`fstFeasibleHom X bitsFeasibleObj` (`main.tex:240-242`). -/
def WitnessExistsClosure (X : FeasibleCat) : Set (Set X.carrier) :=
  {L : Set X.carrier | ∃ (p : Polynomial ℕ) (R : Set (X.carrier × List Bool)),
    R ∈ Cslib.Complexity.P (pairFeasibleObj X bitsFeasibleObj).enc ∧
    ∀ x : X.carrier, x ∈ L ↔
      ∃ w : List Bool, w.length = p.eval (X.enc x).length ∧ (x, w) ∈ R}

/-- `WitnessExistsClosure X` coincides identically with `Cslib.Complexity.NP X.enc`. -/
theorem witnessExistsClosure_eq_NP (X : FeasibleCat) :
    WitnessExistsClosure X = Cslib.Complexity.NP X.enc := by
  ext L
  constructor
  · rintro ⟨p, R, hR_P, hiff⟩
    obtain ⟨V, hV_poly, hV_iff⟩ := Cslib.Complexity.mem_P.mp hR_P
    refine Cslib.Complexity.mem_NP.mpr ⟨p, V, hV_poly, fun x ↦ ?_⟩
    rw [hiff x]
    exact exists_congr fun w ↦ and_congr_right fun _ ↦ hV_iff (x, w)
  · intro hL_NP
    obtain ⟨p, V, hV_poly, hVer⟩ := Cslib.Complexity.mem_NP.mp hL_NP
    refine ⟨p, {xw | V xw = true}, ?_, fun x ↦ hVer x⟩
    exact Cslib.Complexity.mem_P.mpr ⟨V, hV_poly, fun _ ↦ Iff.rfl⟩

/-- Grothendieck presheaf topos `ℰ = FeasibleCatᵒᵖ ⥤ Type 1` over feasible computations
(`main.tex:261-265`). -/
abbrev FeasibleTopos : Type 2 :=
  FeasibleCatᵒᵖ ⥤ Type 1

/-- Canonical subobject classifier `Ω` in the presheaf topos `FeasibleTopos` (`main.tex:266`). -/
noncomputable def feasibleToposClassifier : Subobject.Classifier FeasibleTopos :=
  CategoryTheory.Presheaf.classifier FeasibleCat

/-- Contravariant presheaf of deterministic `P` predicates on `FeasibleCat`. -/
@[expose]
def detPresheaf : FeasibleTopos where
  obj X := ULift.{1} {L : Set (Opposite.unop X).carrier //
    L ∈ Cslib.Complexity.P (Opposite.unop X).enc}
  map f := TypeCat.ofHom fun s ↦
    ULift.up ⟨f.unop.fn ⁻¹' s.down.1,
      (polyTimeReducible_preimage f.unop s.down.1).mem_P s.down.2⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro _
    rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro _
    rfl

/-- Contravariant presheaf of existential `NP` predicates on `FeasibleCat`. -/
@[expose]
def ndetPresheaf : FeasibleTopos where
  obj X := ULift.{1} {L : Set (Opposite.unop X).carrier //
    L ∈ Cslib.Complexity.NP (Opposite.unop X).enc}
  map f := TypeCat.ofHom fun s ↦
    ULift.up ⟨f.unop.fn ⁻¹' s.down.1,
      Cslib.Complexity.PolyTimeReducible.mem_NP
        (polyTimeReducible_preimage f.unop s.down.1) s.down.2⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro _
    rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro _
    rfl

/-- Contravariant presheaf of `∃-closure(P)` predicates on `FeasibleCat`, naturally isomorphic
to `ndetPresheaf`. -/
@[expose]
def existClosurePresheaf : FeasibleTopos where
  obj X := ULift.{1} {L : Set (Opposite.unop X).carrier //
    L ∈ WitnessExistsClosure (Opposite.unop X)}
  map {X _} f := TypeCat.ofHom fun s ↦
    ULift.up ⟨f.unop.fn ⁻¹' s.down.1, by
      rw [witnessExistsClosure_eq_NP]
      have hNP : s.down.1 ∈ Cslib.Complexity.NP (Opposite.unop X).enc := by
        rw [← witnessExistsClosure_eq_NP]
        exact s.down.2
      exact Cslib.Complexity.PolyTimeReducible.mem_NP
        (polyTimeReducible_preimage f.unop s.down.1) hNP⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro _
    rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro _
    rfl

/-- Natural isomorphism `existClosurePresheaf ≅ ndetPresheaf` realizing `NP = ∃-closure(P)` in
`FeasibleTopos` (`main.tex:240`). -/
def existClosurePresheafIso : existClosurePresheaf ≅ ndetPresheaf :=
  NatIso.ofComponents
    (fun X ↦
      { hom := TypeCat.ofHom fun s ↦
          ULift.up ⟨s.down.1, by rw [← witnessExistsClosure_eq_NP]; exact s.down.2⟩
        inv := TypeCat.ofHom fun s ↦
          ULift.up ⟨s.down.1, by rw [witnessExistsClosure_eq_NP]; exact s.down.2⟩
        hom_inv_id := by
          apply ConcreteCategory.hom_ext
          intro _
          rfl
        inv_hom_id := by
          apply ConcreteCategory.hom_ext
          intro _
          rfl })
    (fun _ ↦ by
      apply ConcreteCategory.hom_ext
      intro _
      rfl)

/-- Pointwise Cartesian product endofunctor `G ↦ P × G` on `FeasibleTopos`. -/
@[expose]
def presheafProdEndofunctor (P : FeasibleTopos) : FeasibleTopos ⥤ FeasibleTopos where
  obj G :=
    { obj := fun X ↦ P.obj X × G.obj X
      map := fun f ↦ TypeCat.ofHom fun pg ↦ (P.map f pg.1, G.map f pg.2)
      map_id := fun _ ↦ by
        apply ConcreteCategory.hom_ext
        intro _
        ext <;> simp
      map_comp := fun _ _ ↦ by
        apply ConcreteCategory.hom_ext
        intro _
        ext <;> simp }
  map α :=
    { app := fun X ↦ TypeCat.ofHom fun pg ↦ (pg.1, α.app X pg.2)
      naturality := fun _ _ f ↦ by
        apply ConcreteCategory.hom_ext
        intro pg
        ext : 1
        · rfl
        · simp }
  map_id _ := by
    ext X <;> simp
  map_comp _ _ := by
    ext X <;> simp

/-- Terminal presheaf `1_ℰ` in `FeasibleTopos` sending every object to `PUnit.{2}`. -/
@[expose]
def terminalFeasiblePresheaf : FeasibleTopos where
  obj _ := PUnit.{2}
  map _ := TypeCat.ofHom fun _ ↦ PUnit.unit
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro u
    cases u
    rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro u
    cases u
    rfl

/-- Right-unit isomorphism `(presheafProdEndofunctor P).obj terminalFeasiblePresheaf ≅ P`. -/
def presheafProdTerminalIso (P : FeasibleTopos) :
    (presheafProdEndofunctor P).obj terminalFeasiblePresheaf ≅ P :=
  NatIso.ofComponents
    (fun _ ↦
      { hom := TypeCat.ofHom Prod.fst
        inv := TypeCat.ofHom fun p ↦ (p, PUnit.unit)
        hom_inv_id := by
          apply ConcreteCategory.hom_ext
          intro pq
          rcases pq with ⟨_, ⟨⟩⟩
          rfl
        inv_hom_id := by
          apply ConcreteCategory.hom_ext
          intro _
          rfl })
    (fun _ ↦ by
      apply ConcreteCategory.hom_ext
      intro _
      rfl)

/-- **Definition 4.2 (`detFunctor`, $\mathsf{F_P}$, `main.tex:244-247`)**: deterministic
endofunctor on `FeasibleTopos`. -/
@[expose]
def detFunctor : FeasibleTopos ⥤ FeasibleTopos :=
  presheafProdEndofunctor detPresheaf

/-- **Definition 4.2 (`existFunctor`, $\mathsf{F_{NP}} = \exists \circ \mathsf{F_P}$,
`main.tex:244-247`)**: existential endofunctor on `FeasibleTopos`. -/
@[expose]
def existFunctor : FeasibleTopos ⥤ FeasibleTopos :=
  presheafProdEndofunctor ndetPresheaf

/-- Natural inclusion transformation `detFunctor ⟶ existFunctor` induced by
`Cslib.Complexity.P_subset_NP`. -/
def detToExistNatTrans : detFunctor ⟶ existFunctor where
  app _ :=
    { app := fun _ ↦ TypeCat.ofHom fun pg ↦
        (ULift.up ⟨pg.1.down.1, Cslib.Complexity.P_subset_NP pg.1.down.2⟩, pg.2)
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext
        intro _
        rfl }
  naturality _ _ _ := by
    ext X
    rfl

/-- **Theorem 4.3 (`Categorical Form of P = NP`, `main.tex:249-255`)**:
`Cslib.Complexity.P enc = Cslib.Complexity.NP enc` holds across all encoded domains if and only
if the deterministic and existential endofunctors `detFunctor` and `existFunctor` are naturally
isomorphic in `FeasibleTopos ⥤ FeasibleTopos`. -/
theorem categorical_P_eq_NP_iff :
    (∀ {α : Type} (enc : α ↪ List Bool),
      Cslib.Complexity.P enc = Cslib.Complexity.NP enc) ↔
    Nonempty (detFunctor ≅ existFunctor) := by
  constructor
  · intro heq
    let hpresheaf : detPresheaf ≅ ndetPresheaf :=
      NatIso.ofComponents
        (fun X ↦
          { hom := TypeCat.ofHom fun s ↦
              ULift.up ⟨s.down.1, Cslib.Complexity.P_subset_NP s.down.2⟩
            inv := TypeCat.ofHom fun s ↦
              ULift.up ⟨s.down.1, by rw [heq (Opposite.unop X).enc]; exact s.down.2⟩
            hom_inv_id := by
              apply ConcreteCategory.hom_ext
              intro _
              rfl
            inv_hom_id := by
              apply ConcreteCategory.hom_ext
              intro _
              rfl })
        (fun _ ↦ by
          apply ConcreteCategory.hom_ext
          intro _
          rfl)
    refine ⟨NatIso.ofComponents
      (fun _ ↦ NatIso.ofComponents
        (fun X ↦
          { hom := TypeCat.ofHom fun pg ↦ (hpresheaf.hom.app X pg.1, pg.2)
            inv := TypeCat.ofHom fun pg ↦ (hpresheaf.inv.app X pg.1, pg.2)
            hom_inv_id := by
              apply ConcreteCategory.hom_ext
              intro ⟨_, _⟩
              apply Prod.ext <;> rfl
            inv_hom_id := by
              apply ConcreteCategory.hom_ext
              intro ⟨_, _⟩
              apply Prod.ext <;> rfl })
        (fun _ ↦ by
          apply ConcreteCategory.hom_ext
          intro ⟨_, _⟩
          apply Prod.ext <;> rfl))
      (fun _ ↦ by
        ext X
        rfl)⟩
  · classical
    rintro ⟨iso⟩
    have θ : detPresheaf ≅ ndetPresheaf :=
      (presheafProdTerminalIso detPresheaf).symm ≪≫
        iso.app terminalFeasiblePresheaf ≪≫
        presheafProdTerminalIso ndetPresheaf
    have hX_eq : ∀ X : FeasibleCat, Cslib.Complexity.P X.enc = Cslib.Complexity.NP X.enc := by
      intro X
      apply Set.Subset.antisymm Cslib.Complexity.P_subset_NP
      intro M hM
      let uUnit := Opposite.op unitFeasibleObj
      let uX := Opposite.op X
      let empUnit : detPresheaf.obj uUnit :=
        ULift.up ⟨∅, Cslib.Complexity.empty_mem_P⟩
      let univUnit : detPresheaf.obj uUnit :=
        ULift.up ⟨Set.univ, Cslib.Complexity.univ_mem_P⟩
      have hne_unit : empUnit ≠ univUnit := by
        intro h
        have hset : (∅ : Set unitFeasibleObj.carrier) = Set.univ :=
          congrArg Subtype.val (congrArg ULift.down h)
        have hmem : (() : unitFeasibleObj.carrier) ∈ (∅ : Set unitFeasibleObj.carrier) := by
          rw [hset]
          trivial
        exact hmem
      have hinj_unit : Function.Injective (θ.hom.app uUnit) := by
        intro a b hab
        have hleft := ConcreteCategory.congr_hom (θ.hom_inv_id_app uUnit) a
        have hright := ConcreteCategory.congr_hom (θ.hom_inv_id_app uUnit) b
        simp only [comp_apply, ConcreteCategory.id_apply] at hleft hright
        rw [← hleft, hab, hright]
      have hθ_ne : θ.hom.app uUnit empUnit ≠ θ.hom.app uUnit univUnit :=
        fun h ↦ hne_unit (hinj_unit h)
      let mElem : ndetPresheaf.obj uX := ULift.up ⟨M, hM⟩
      let lElem : detPresheaf.obj uX := θ.inv.app uX mElem
      have hl_hom : θ.hom.app uX lElem = mElem := by
        have hinv := ConcreteCategory.congr_hom (θ.inv_hom_id_app uX) mElem
        simpa only [comp_apply, ConcreteCategory.id_apply, lElem] using hinv
      have hpull_eq : ∀ x₀ : X.carrier,
          detPresheaf.map (constFeasibleHom X x₀).op lElem =
            if x₀ ∈ lElem.down.1 then univUnit else empUnit := by
        intro x₀
        change ULift.up ⟨(constFeasibleHom X x₀).fn ⁻¹' lElem.down.1, _⟩ =
          if x₀ ∈ lElem.down.1 then univUnit else empUnit
        by_cases hx : x₀ ∈ lElem.down.1
        · simp only [hx, ↓reduceIte]
          apply ULift.ext
          apply Subtype.ext
          ext u
          exact iff_of_true hx trivial
        · simp only [hx, ↓reduceIte]
          apply ULift.ext
          apply Subtype.ext
          ext u
          exact iff_of_false hx (Set.notMem_empty u)
      have hmem_iff : ∀ x₀ : X.carrier,
          x₀ ∈ M ↔
            (() : unitFeasibleObj.carrier) ∈
              (θ.hom.app uUnit (if x₀ ∈ lElem.down.1 then univUnit else empUnit)).down.1 := by
        intro x₀
        have hsq := ConcreteCategory.congr_hom
          (θ.hom.naturality (constFeasibleHom X x₀).op) lElem
        have hsq' : ndetPresheaf.map (constFeasibleHom X x₀).op mElem =
            θ.hom.app uUnit (detPresheaf.map (constFeasibleHom X x₀).op lElem) := by
          simp only [comp_apply] at hsq
          rw [hl_hom] at hsq
          exact hsq.symm
        rw [hpull_eq x₀] at hsq'
        have hset : (constFeasibleHom X x₀).fn ⁻¹' M =
            (θ.hom.app uUnit (if x₀ ∈ lElem.down.1 then univUnit else empUnit)).down.1 :=
          congrArg (Subtype.val ∘ ULift.down) hsq'
        exact Eq.to_iff (congrArg (fun S ↦ (() : unitFeasibleObj.carrier) ∈ S) hset)
      by_cases huniv : (() : unitFeasibleObj.carrier) ∈ (θ.hom.app uUnit univUnit).down.1
      · have hemp : (() : unitFeasibleObj.carrier) ∉ (θ.hom.app uUnit empUnit).down.1 := by
          intro hemp_in
          apply hθ_ne
          apply ULift.ext
          apply Subtype.ext
          ext u
          cases u
          exact iff_of_true hemp_in huniv
        have hM_eq : M = lElem.down.1 := by
          ext x₀
          have hx := hmem_iff x₀
          by_cases hxl : x₀ ∈ lElem.down.1
          · simp only [hxl, ↓reduceIte] at hx
            exact iff_of_true (hx.mpr huniv) hxl
          · simp only [hxl, ↓reduceIte] at hx
            exact iff_of_false (fun hm ↦ hemp (hx.mp hm)) hxl
        rw [hM_eq]
        exact lElem.down.2
      · have hemp : (() : unitFeasibleObj.carrier) ∈ (θ.hom.app uUnit empUnit).down.1 := by
          by_contra hemp_out
          apply hθ_ne
          apply ULift.ext
          apply Subtype.ext
          ext u
          cases u
          exact iff_of_false hemp_out huniv
        have hM_eq : M = lElem.down.1ᶜ := by
          ext x₀
          have hx := hmem_iff x₀
          by_cases hxl : x₀ ∈ lElem.down.1
          · simp only [hxl, ↓reduceIte] at hx
            exact iff_of_false (fun hm ↦ huniv (hx.mp hm)) (not_not.mpr hxl)
          · simp only [hxl, ↓reduceIte] at hx
            exact iff_of_true (hx.mpr hemp) hxl
        rw [hM_eq]
        exact Cslib.Complexity.compl_mem_P lElem.down.2
    intro α enc
    exact hX_eq ⟨α, enc⟩

/-- Single-language corollary of Theorem 4.3 via Cook–Levin `SAT` completeness:
`SAT ∈ P encCNF ↔ Nonempty (detFunctor ≅ existFunctor)`. -/
theorem sat_mem_P_iff_detFunctor_iso_existFunctor :
    Cslib.Complexity.SAT ∈ Cslib.Complexity.P Cslib.Complexity.encCNF ↔
      Nonempty (detFunctor ≅ existFunctor) :=
  (Cslib.Complexity.CookLevin.SAT_npComplete.mem_P_iff).trans categorical_P_eq_NP_iff

/-- Joint non-vacuity witness for Section 4: `nonEmptyBitsLanguage` defines a non-trivial
section of both `detPresheaf` and `existClosurePresheaf` on `bitsFeasibleObj`, separated by
`constFeasibleHom` pullbacks on `[true]` and `[]`. -/
theorem nonvacuity_section4_feasibleTopos :
    nonEmptyBitsLanguage ∈ WitnessExistsClosure bitsFeasibleObj ∧
      ∃ f : bitsFeasibleObj ⟶ boolFeasibleObj,
        f.fn [true] = true ∧ f.fn [] = false ∧
        ∀ l : List Bool, l ∈ nonEmptyBitsLanguage ↔ f.fn l = true := by
  refine ⟨?_, ?_⟩
  · rw [witnessExistsClosure_eq_NP]
    exact nonEmptyBitsLanguage_mem_NP
  · obtain ⟨f, hf⟩ := (mem_P_iff_exists_feasibleHom bitsFeasibleObj nonEmptyBitsLanguage).mp
      nonEmptyBitsLanguage_mem_P
    refine ⟨f, (hf [true]).mp single_true_mem_nonEmptyBitsLanguage, ?_, hf⟩
    by_contra hne
    have htrue : f.fn [] = true := Bool.eq_true_of_not_eq_false hne
    exact nil_notMem_nonEmptyBitsLanguage ((hf []).mpr htrue)

end FeasibleCategoryAndTopos

end Papers.arxiv_2511_00058
