module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Carneiro, Emily Riehl, "Formalizing
   colimits in Cat", arXiv:2503.20704, https://arxiv.org/abs/2503.20704. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Sums.Basic

import Mathlib.AlgebraicTopology.SimplicialSet.Dimension
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Path
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# Running Examples for Colimits in Cat

This module formalizes all concrete running examples from Section 1 (Introduction) of Mario
Carneiro and Emily Riehl's paper *"Formalizing colimits in $\mathcal{C}\mathrm{at}$"*
(`arXiv:2503.20704`), under standard Lean axioms.

## Main declarations

### Coequalizer $\mathrm{Fin}(1) \rightrightarrows \mathrm{Fin}(2) \to \mathrm{B}\mathbb{N}$
* `catFin1`, `catFin2`, `arrowFin2`, `catBBN`: the terminal category $\mathrm{Fin}(1)$, the
  walking arrow $\mathrm{Fin}(2)$ with generating arrow `arrowFin2 : 0 ⟶ 1`, and the delooping
  category $\mathrm{B}\mathbb{N}$ of the additive monoid $\mathbb{N}$.
* `inclZero`, `inclOne`, `quotToBBN`, `firstExample_comm`, `firstExampleCofork`: the parallel
  pair $0, 1 \colon \mathrm{Fin}(1) \rightrightarrows \mathrm{Fin}(2)$ and the quotient cofork
  $q \colon \mathrm{Fin}(2) \to \mathrm{B}\mathbb{N}$.
* `powEnd`, `powEnd_zero`, `powEnd_succ`, `powEnd_one`, `powEnd_add`, `bbnFunctor`: iterated
  endomorphism powers and the induced functor out of $\mathrm{B}\mathbb{N}$.
* `isColimitFirstExample`, `coequalizerInclZeroInclOneIsoBBN`: universal property of
  `firstExampleCofork` in $\mathcal{C}\mathrm{at}$ and the resulting isomorphism
  $\mathrm{coeq}(0, 1) \cong \mathrm{B}\mathbb{N}$.

### Simplicial circle $S^1$ and its homotopy category
* `s1ULift`, `s1ULiftCofork`, `isColimitS1ULiftCofork`, `s1Cofork`, `isColimitS1Cofork`: the
  defining coequalizer cofork $\Delta^0 \rightrightarrows \Delta^1 \to S^1$ in simplicial sets
  (both in arbitrary universe `u` and at universe `0` for `SSet.S1`).
* `s1ULiftLoop`, `s1ULiftLoop_mem_nonDegenerate`, `s1Loop`, `s1Loop_mem_nonDegenerate`: the
  unique non-degenerate 1-simplex of $S^1$.
* `s1ULift_nonDegenerate_eq_empty_of_two_le`, `s1_nonDegenerate_eq_empty_of_two_le`,
  `s1_nonDegenerate_two`: vanishing of non-degenerate $n$-simplices of $S^1$ for $n \ge 2$ (and
  specifically $n = 2$).
* `not_isStrictSegal_s1ULift`, `not_isStrictSegal_s1`: proof that $S^1$ fails the strict Segal
  condition because no 2-simplex of $S^1$ has spine equal to the length-2 loop path.
* `hoS1IsoAsSmallBBN`, `hoS1IsoBBN`: isomorphisms $\mathrm{ho}(S^1) \cong \mathrm{B}\mathbb{N}$
  (universe-polymorphic and at universe `0`), proved by colimit preservation of `SSet.hoFunctor`.

### Coproduct–coequalizer presentations of $\mathrm{B}\mathbb{N}$
* `sumCofan`, `isColimitSumCofan`: explicit colimit binary coproduct cocone `C ⊕ D` in
  $\mathcal{C}\mathrm{at}$.
* `coprodPairLeft`, `coprodPairRight`, `coprodQuotToBBN`, `coprodPresentation_comm`,
  `isColimitCoprodPresentation`, `coequalizerCoprodPresentationIsoBBN`: the 3-summand
  coproduct–coequalizer presentation
  $\mathrm{Fin}(1) \sqcup \mathrm{Fin}(1) \sqcup \mathrm{Fin}(2) \rightrightarrows
  \mathrm{Fin}(1) \sqcup \mathrm{Fin}(2) \to \mathrm{B}\mathbb{N}$.
* `macLanePairLeft`, `macLanePairRight`, `macLanePresentation_comm`,
  `isColimitMacLanePresentation`, `coequalizerMacLanePresentationIsoBBN`: the 4-summand Mac Lane
  coproduct–coequalizer presentation indexed by all four morphisms of the parallel pair shape.

## Source correspondence

* Section 1, Equation `\eqref{eq:first-example}` (lines 244–245): `catFin1`, `catFin2`,
  `arrowFin2`, `catBBN`, `inclZero`, `inclOne`, `quotToBBN`, `firstExample_comm`,
  `firstExampleCofork`, `isColimitFirstExample`, `coequalizerInclZeroInclOneIsoBBN`.
* Section 1, simplicial circle example (lines 314–316): `s1ULift`, `s1ULiftCofork`,
  `isColimitS1ULiftCofork`, `s1Cofork`, `isColimitS1Cofork`, `s1ULiftLoop`,
  `s1ULiftLoop_mem_nonDegenerate`, `s1Loop`, `s1Loop_mem_nonDegenerate`,
  `s1ULift_nonDegenerate_eq_empty_of_two_le`, `s1_nonDegenerate_eq_empty_of_two_le`,
  `s1_nonDegenerate_two`, `not_isStrictSegal_s1ULift`, `not_isStrictSegal_s1`,
  `hoS1IsoAsSmallBBN`, `hoS1IsoBBN`.
* Section 1, coproduct–coequalizer example (lines 317–320): `sumCofan`, `isColimitSumCofan`,
  `coprodPairLeft`, `coprodPairRight`, `coprodQuotToBBN`, `coprodPresentation_comm`,
  `isColimitCoprodPresentation`, `coequalizerCoprodPresentationIsoBBN`,
  `macLanePairLeft`, `macLanePairRight`, `macLanePresentation_comm`,
  `isColimitMacLanePresentation`, `coequalizerMacLanePresentationIsoBBN`.

## Formalization Notes

None.
-/

public section

universe u

open CategoryTheory Opposite
open scoped Simplicial

namespace Papers.arxiv_2503_20704

/-! ### 1. Coequalizer `Fin 1 ⇉ Fin 2 → Bℕ` in `Cat` -/

/-- The terminal category `Fin 1` as an object of `Cat.{0, 0}`. -/
abbrev catFin1 : Cat.{0, 0} := Cat.of (Fin 1)

/-- The walking arrow category `Fin 2` as an object of `Cat.{0, 0}`. -/
abbrev catFin2 : Cat.{0, 0} := Cat.of (Fin 2)

/-- The unique non-identity morphism `0 ⟶ 1` in `Fin 2`. -/
@[expose] def arrowFin2 : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- The delooping category `Bℕ = SingleObj (Multiplicative ℕ)` with one object and morphisms `ℕ`. -/
abbrev catBBN : Cat.{0, 0} := Cat.of (SingleObj (Multiplicative ℕ))

/-- The functor `0 : Fin 1 ⟶ Fin 2` picking out object `0`. -/
@[expose] def inclZero : catFin1 ⟶ catFin2 :=
  Functor.toCatHom
    { obj := fun _ => (0 : Fin 2)
      map := fun {_ _} _ => 𝟙 (0 : Fin 2)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

/-- The functor `1 : Fin 1 ⟶ Fin 2` picking out object `1`. -/
@[expose] def inclOne : catFin1 ⟶ catFin2 :=
  Functor.toCatHom
    { obj := fun _ => (1 : Fin 2)
      map := fun {_ _} _ => 𝟙 (1 : Fin 2)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

/-- The quotient functor `q : Fin 2 ⟶ Bℕ` sending both objects to the unique star object,
identity morphisms to `0 ∈ ℕ` (`1` in `Multiplicative ℕ`), and `0 ⟶ 1` to `1 ∈ ℕ`. -/
@[expose] def quotToBBN : catFin2 ⟶ catBBN :=
  Functor.toCatHom
    { obj := fun _ => SingleObj.star (Multiplicative ℕ)
      map := fun {x y : Fin 2} (_ : x ⟶ y) =>
        if x = y then (1 : Multiplicative ℕ) else Multiplicative.ofAdd 1
      map_id := fun x => by simp [SingleObj.id_as_one]
      map_comp := fun {x y z : Fin 2} (f : x ⟶ y) (g : y ⟶ z) => by
        have hxy : x ≤ y := leOfHom f
        have hyz : y ≤ z := leOfHom g
        fin_cases x <;> fin_cases y <;> fin_cases z <;> dsimp at hxy hyz ⊢ <;>
          first
          | exact absurd hxy (by decide)
          | exact absurd hyz (by decide)
          | rfl }

private theorem congr_toFunctor {C D : Cat} {F G : C ⟶ D} (h : F = G) :
    F.toFunctor = G.toFunctor :=
  congrArg Cat.Hom.toFunctor h

/-- The two inclusions `0, 1 : Fin 1 ⟶ Fin 2` are equalized by `quotToBBN`. -/
theorem firstExample_comm : inclZero ≫ quotToBBN = inclOne ≫ quotToBBN := by
  refine Cat.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => ?_)
  have hxy : x = y := @Subsingleton.elim (Fin 1) _ x y
  subst hxy
  have hf : f = 𝟙 x := rfl
  subst hf
  rfl

/-- The coequalizer cofork `Fin 1 ⇉ Fin 2 → Bℕ`. -/
@[expose] def firstExampleCofork : Limits.Cofork inclZero inclOne :=
  Limits.Cofork.ofπ quotToBBN firstExample_comm

/-- Iterated `n`-fold composition of an endomorphism `f : X ⟶ X` in a category. -/
@[expose] def powEnd {C : Type*} [Category C] {X : C} (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => powEnd f n ≫ f

@[simp]
theorem powEnd_zero {C : Type*} [Category C] {X : C} (f : X ⟶ X) :
    powEnd f 0 = 𝟙 X := rfl

@[simp]
theorem powEnd_succ {C : Type*} [Category C] {X : C} (f : X ⟶ X) (n : ℕ) :
    powEnd f (n + 1) = powEnd f n ≫ f := rfl

theorem powEnd_one {C : Type*} [Category C] {X : C} (f : X ⟶ X) :
    powEnd f 1 = f := Category.id_comp f

theorem powEnd_add {C : Type*} [Category C] {X : C} (f : X ⟶ X) (m n : ℕ) :
    powEnd f (m + n) = powEnd f m ≫ powEnd f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, powEnd_succ, ih, powEnd_succ, Category.assoc]

/-- The functor `Bℕ ⥤ C` determined by an object `X : C` and an endomorphism `f : X ⟶ X`,
sending `n : ℕ` to `powEnd f n`. -/
@[expose] def bbnFunctor {C : Type*} [Category C] {X : C} (f : X ⟶ X) :
    SingleObj (Multiplicative ℕ) ⥤ C where
  obj _ := X
  map a := powEnd f (Multiplicative.toAdd a)
  map_id _ := by simp [SingleObj.id_as_one]
  map_comp {x y z} a b := by
    rcases x with ⟨⟩
    rcases y with ⟨⟩
    rcases z with ⟨⟩
    let a' : Multiplicative ℕ := a
    let b' : Multiplicative ℕ := b
    change powEnd f (Multiplicative.toAdd (b' * a')) =
      powEnd f (Multiplicative.toAdd a') ≫ powEnd f (Multiplicative.toAdd b')
    rw [toAdd_mul, add_comm, powEnd_add]

private theorem bbnFunctor_uniq {C : Type*} [Category C]
    (F : SingleObj (Multiplicative ℕ) ⥤ C) {X : C} (f : X ⟶ X)
    (hObj : F.obj (SingleObj.star (Multiplicative ℕ)) = X)
    (hGen : F.map (Multiplicative.ofAdd 1) = eqToHom hObj ≫ f ≫ eqToHom hObj.symm) :
    F = bbnFunctor f := by
  refine CategoryTheory.Functor.ext (fun _ => hObj) fun x y a => ?_
  rcases x with ⟨⟩
  rcases y with ⟨⟩
  let step : ℕ → (SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star (Multiplicative ℕ)) :=
    fun k => Multiplicative.ofAdd k
  have hPow : ∀ n : ℕ, F.map (step n) = eqToHom hObj ≫ powEnd f n ≫ eqToHom hObj.symm := by
    intro n
    induction n with
    | zero =>
      have hOne : step 0 = 𝟙 (SingleObj.star (Multiplicative ℕ)) := rfl
      rw [hOne, F.map_id]
      simp
    | succ n ih =>
      have hMul : step (n + 1) = step n ≫ step 1 := by
        change (Multiplicative.ofAdd (n + 1) : Multiplicative ℕ) =
          Multiplicative.ofAdd 1 * Multiplicative.ofAdd n
        rw [← ofAdd_add, add_comm]
      rw [hMul, F.map_comp, ih]
      have hGen' : F.map (step 1) = eqToHom hObj ≫ f ≫ eqToHom hObj.symm := hGen
      rw [hGen']
      simp [Category.assoc]
  exact hPow (Multiplicative.toAdd a)

private def uInclZeroFunctor : ULift.{u} (Fin 1) ⥤ ULift.{u} (Fin 2) where
  obj _ := ULift.up (0 : Fin 2)
  map {_ _} _ := 𝟙 (ULift.up (0 : Fin 2))

private def uInclOneFunctor : ULift.{u} (Fin 1) ⥤ ULift.{u} (Fin 2) where
  obj _ := ULift.up (1 : Fin 2)
  map {_ _} _ := 𝟙 (ULift.up (1 : Fin 2))

private def uInclZero :
    Cat.of (ULift.{u} (Fin 1)) ⟶ Cat.of (ULift.{u} (Fin 2)) :=
  uInclZeroFunctor.toCatHom

private def uInclOne :
    Cat.of (ULift.{u} (Fin 1)) ⟶ Cat.of (ULift.{u} (Fin 2)) :=
  uInclOneFunctor.toCatHom

private def uliftFin2ToAsSmallBBN :
    ULift.{u} (Fin 2) ⥤ AsSmall.{u} (SingleObj (Multiplicative ℕ)) where
  obj _ := AsSmall.up.obj (SingleObj.star (Multiplicative ℕ))
  map {x y : ULift.{u} (Fin 2)} (_ : x ⟶ y) :=
    AsSmall.up.map (if x.down = y.down then (1 : Multiplicative ℕ) else Multiplicative.ofAdd 1)
  map_id _ := by simp; rfl
  map_comp {x y z : ULift.{u} (Fin 2)} f g := by
    have hxy : x ≤ y := leOfHom f
    have hyz : y ≤ z := leOfHom g
    rcases x with ⟨x⟩
    rcases y with ⟨y⟩
    rcases z with ⟨z⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;> dsimp at hxy hyz ⊢ <;>
      first
      | exact absurd hxy (by decide)
      | exact absurd hyz (by decide)
      | rfl

private def uQuotToBBN :
    Cat.of (ULift.{u} (Fin 2)) ⟶ Cat.of (AsSmall.{u} (SingleObj (Multiplicative ℕ))) :=
  uliftFin2ToAsSmallBBN.toCatHom

private theorem uFirstExample_comm :
    uInclZero.{u} ≫ uQuotToBBN.{u} = uInclOne.{u} ≫ uQuotToBBN.{u} := by
  refine Cat.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => ?_)
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  have hx : x = 0 := Subsingleton.elim x 0
  have hy : y = 0 := Subsingleton.elim y 0
  subst hx hy
  have hf : f = 𝟙 (ULift.up (0 : Fin 1)) := rfl
  subst hf
  rfl

private def uFirstExampleCofork : Limits.Cofork uInclZero.{u} uInclOne.{u} :=
  Limits.Cofork.ofπ uQuotToBBN.{u} uFirstExample_comm.{u}

private noncomputable def isColimitUFirstExample :
    Limits.IsColimit uFirstExampleCofork.{u} := by
  let uArrow : (ULift.up (0 : Fin 2) : ULift.{u} (Fin 2)) ⟶ ULift.up 1 :=
    homOfLE (by decide)
  let descFun : ∀ s : Limits.Cofork uInclZero.{u} uInclOne.{u},
      uFirstExampleCofork.{u}.pt ⟶ s.pt := fun s =>
    let h0 : s.π.toFunctor.obj (ULift.up 0) = s.π.toFunctor.obj (ULift.up 0) := rfl
    let hObj : s.π.toFunctor.obj (ULift.up 0) = s.π.toFunctor.obj (ULift.up 1) := by
      simpa [uInclZero, uInclOne, uInclZeroFunctor, uInclOneFunctor] using
        CategoryTheory.Functor.congr_obj (congr_toFunctor s.condition) (ULift.up (0 : Fin 1))
    let f₀ := eqToHom h0 ≫ s.π.toFunctor.map uArrow ≫ eqToHom hObj.symm
    (AsSmall.down ⋙ bbnFunctor f₀).toCatHom
  refine Limits.Cofork.IsColimit.mk _ descFun
    (fun s => by
      let h0 : s.π.toFunctor.obj (ULift.up 0) = s.π.toFunctor.obj (ULift.up 0) := rfl
      let hObj : s.π.toFunctor.obj (ULift.up 0) = s.π.toFunctor.obj (ULift.up 1) := by
        simpa [uInclZero, uInclOne, uInclZeroFunctor, uInclOneFunctor] using
          CategoryTheory.Functor.congr_obj (congr_toFunctor s.condition) (ULift.up (0 : Fin 1))
      let f₀ := eqToHom h0 ≫ s.π.toFunctor.map uArrow ≫ eqToHom hObj.symm
      have hx : ∀ x : ULift.{u} (Fin 2),
          (uFirstExampleCofork.{u}.π ≫ descFun s).toFunctor.obj x = s.π.toFunctor.obj x :=
        fun ⟨x⟩ => match x with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => hObj
      refine Cat.ext (CategoryTheory.Functor.ext hx fun x y g => ?_)
      let x' : ULift.{u} (Fin 2) := x
      let y' : ULift.{u} (Fin 2) := y
      have hxy : x' ≤ y' := leOfHom (g : x' ⟶ y')
      rcases x with ⟨x⟩
      rcases y with ⟨y⟩
      fin_cases x <;> fin_cases y <;> dsimp at hxy ⊢
      · have hg : g = 𝟙 (ULift.up (0 : Fin 2)) := rfl
        subst hg
        simp only [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans]
        rfl
      · have hg : g = uArrow := rfl
        subst hg
        have hMap : (uFirstExampleCofork.{u}.π ≫ descFun s).toFunctor.map uArrow = f₀ := by
          change powEnd f₀ (Multiplicative.toAdd (Multiplicative.ofAdd 1)) = f₀
          rw [toAdd_ofAdd, powEnd_one]
        erw [hMap]
        rfl
      · exact absurd hxy (by decide)
      · have hg : g = 𝟙 (ULift.up (1 : Fin 2)) := rfl
        subst hg
        simp only [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans]
        rfl)
    (fun s m hm => by
      let h0 : s.π.toFunctor.obj (ULift.up 0) = s.π.toFunctor.obj (ULift.up 0) := rfl
      let hObj : s.π.toFunctor.obj (ULift.up 0) = s.π.toFunctor.obj (ULift.up 1) := by
        simpa [uInclZero, uInclOne, uInclZeroFunctor, uInclOneFunctor] using
          CategoryTheory.Functor.congr_obj (congr_toFunctor s.condition) (ULift.up (0 : Fin 1))
      let f₀ := eqToHom h0 ≫ s.π.toFunctor.map uArrow ≫ eqToHom hObj.symm
      let F : SingleObj (Multiplicative ℕ) ⥤ s.pt := AsSmall.up ⋙ m.toFunctor
      have hmObj : F.obj (SingleObj.star (Multiplicative ℕ)) =
          s.π.toFunctor.obj (ULift.up 0) :=
        CategoryTheory.Functor.congr_obj (congr_toFunctor hm) (ULift.up (0 : Fin 2))
      have hmArrow := CategoryTheory.Functor.congr_hom (congr_toFunctor hm) uArrow
      have hGen : F.map (Multiplicative.ofAdd 1) = eqToHom hmObj ≫ f₀ ≫ eqToHom hmObj.symm := by
        have hLHS : (uFirstExampleCofork.{u}.π ≫ m).toFunctor.map uArrow =
            F.map (Multiplicative.ofAdd 1) := rfl
        rw [hLHS] at hmArrow
        have hStart : eqToHom
            (CategoryTheory.Functor.congr_obj (congr_toFunctor hm) (ULift.up 0)) =
            eqToHom hmObj := rfl
        rw [hmArrow, hStart]
        simp only [f₀, eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans]
        rfl
      have hF : F = bbnFunctor f₀ := bbnFunctor_uniq F f₀ hmObj hGen
      refine Cat.ext ?_
      change AsSmall.down ⋙ F = AsSmall.down ⋙ bbnFunctor f₀
      rw [hF])

/-- `firstExampleCofork` is a colimit cofork in `Cat.{0, 0}`, exhibiting `Bℕ` as the coequalizer
of `0, 1 : Fin 1 ⇉ Fin 2`. -/
noncomputable def isColimitFirstExample : Limits.IsColimit firstExampleCofork := by
  let e₀ : Cat.of (ULift.{0} (Fin 1)) ≅ catFin1 :=
    { hom := ULift.downFunctor.toCatHom
      inv := ULift.upFunctor.toCatHom
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let e₁ : Cat.of (ULift.{0} (Fin 2)) ≅ catFin2 :=
    { hom := ULift.downFunctor.toCatHom
      inv := ULift.upFunctor.toCatHom
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let e₂ : Cat.of (AsSmall.{0} (SingleObj (Multiplicative ℕ))) ≅ catBBN :=
    { hom := AsSmall.down.toCatHom
      inv := AsSmall.up.toCatHom
      hom_inv_id := rfl
      inv_hom_id := rfl }
  exact Limits.Cofork.isColimitOfIsos uFirstExampleCofork.{0} (isColimitUFirstExample.{0})
    firstExampleCofork e₀ e₁ e₂
    (Cat.ext (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => rfl)))
    (Cat.ext (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => rfl)))
    (Cat.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => by
      let x' : Fin 2 := x
      let y' : Fin 2 := y
      have hMap : AsSmall.down.map (uQuotToBBN.toFunctor.map (ULift.upFunctor.map f)) =
          (𝟙 (SingleObj.star (Multiplicative ℕ)) ≫ quotToBBN.toFunctor.map f) ≫
            𝟙 (SingleObj.star (Multiplicative ℕ)) := by
        change (if x' = y' then (1 : Multiplicative ℕ) else Multiplicative.ofAdd 1) =
          1 * ((if x' = y' then (1 : Multiplicative ℕ) else Multiplicative.ofAdd 1) * 1)
        split_ifs <;> rfl
      exact hMap))

/-- The categorical coequalizer of `inclZero` and `inclOne` in `Cat.{0, 0}` is isomorphic to
`catBBN`. -/
noncomputable def coequalizerInclZeroInclOneIsoBBN :
    Limits.coequalizer inclZero inclOne ≅ catBBN :=
  Limits.IsColimit.coconePointUniqueUpToIso (Limits.colimit.isColimit _) isColimitFirstExample

/-! ### 2. Simplicial Circle `S¹`, Non-Degenerate Simplices, Strict Segal Failure, and `ho(S¹)` -/

/-- Universe-polymorphic simplicial circle `Δ[0] ⇉ Δ[1] → S¹` in `SSet.{u}` (which coincides
definitionally with `SSet.S1` at `u = 0`). -/
@[expose] noncomputable def s1ULift : SSet.{u} :=
  Limits.coequalizer (SSet.stdSimplex.{u}.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1])
    (SSet.stdSimplex.{u}.δ (1 : Fin 2))

/-- The defining coequalizer cofork `Δ[0] ⇉ Δ[1] → s1ULift` in `SSet.{u}`. -/
@[expose] noncomputable def s1ULiftCofork :
    Limits.Cofork (SSet.stdSimplex.{u}.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1])
      (SSet.stdSimplex.{u}.δ (1 : Fin 2)) :=
  Limits.colimit.cocone _

/-- `s1ULiftCofork` is a colimit cofork in `SSet.{u}`. -/
noncomputable def isColimitS1ULiftCofork : Limits.IsColimit s1ULiftCofork.{u} :=
  Limits.colimit.isColimit _

/-- The defining coequalizer cofork `Δ[0] ⇉ Δ[1] → S¹` for `SSet.S1`. -/
@[expose] noncomputable def s1Cofork :
    Limits.Cofork (SSet.stdSimplex.{0}.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1])
      (SSet.stdSimplex.{0}.δ (1 : Fin 2)) :=
  s1ULiftCofork.{0}

/-- `s1Cofork` is a colimit cofork in `SSet`. -/
noncomputable def isColimitS1Cofork : Limits.IsColimit s1Cofork :=
  isColimitS1ULiftCofork.{0}

/-- The generating 1-simplex (loop) of `s1ULift.{u}`, defined as the image of the unique
non-degenerate 1-simplex of `Δ[1]` under the coequalizer projection. -/
@[expose] noncomputable def s1ULiftLoop : s1ULift.{u} _⦋1⦌ :=
  (Limits.coequalizer.π (SSet.stdSimplex.{u}.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1])
    (SSet.stdSimplex.{u}.δ (1 : Fin 2))).app (op ⦋1⦌)
    (SSet.stdSimplex.objMk (OrderHom.id : Fin 2 →o Fin 2))

/-- The generating 1-simplex (loop) of `SSet.S1`, defined as the image of
`SSet.stdSimplex.edge 1 0 1 (by decide)` under the coequalizer projection. -/
@[expose] noncomputable def s1Loop : SSet.S1 _⦋1⦌ :=
  (Limits.coequalizer.π (SSet.stdSimplex.{0}.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1])
    (SSet.stdSimplex.{0}.δ (1 : Fin 2))).app (op ⦋1⦌)
    (SSet.stdSimplex.edge 1 0 1 (by decide))

private theorem s1Loop_eq_s1ULiftLoop : s1Loop = s1ULiftLoop.{0} := by
  refine congrArg ((Limits.coequalizer.π (SSet.stdSimplex.{0}.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1])
    (SSet.stdSimplex.{0}.δ (1 : Fin 2))).app (op ⦋1⦌)) ?_
  ext i
  fin_cases i <;> rfl

private noncomputable def deltaOneToNerveBBN :
    (Δ[1] : SSet.{u}) ⟶ nerve (AsSmall.{u} (SingleObj (Multiplicative ℕ))) :=
  let gen : SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star (Multiplicative ℕ) :=
    Multiplicative.ofAdd 1
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (AsSmall.up.map gen))

private theorem deltaOneToNerveBBN_comm :
    (SSet.stdSimplex.{u}.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1]) ≫ deltaOneToNerveBBN.{u} =
      SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫ deltaOneToNerveBBN.{u} := by
  apply SSet.yonedaEquiv.injective
  have hSub : Subsingleton (AsSmall.{u} (SingleObj (Multiplicative ℕ))) :=
    ⟨fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ => rfl⟩
  exact ComposableArrows.ext₀ (hSub.allEq _ _)

private noncomputable def s1ULiftToNerveBBN :
    s1ULift.{u} ⟶ nerve (AsSmall.{u} (SingleObj (Multiplicative ℕ))) :=
  Limits.coequalizer.desc deltaOneToNerveBBN.{u} deltaOneToNerveBBN_comm.{u}

private theorem s1ULiftLoop_ne_σ_zero (x : s1ULift.{u} _⦋0⦌) :
    s1ULiftLoop.{u} ≠ s1ULift.{u}.σ 0 x := by
  intro hEq
  let e1 : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objMk (OrderHom.id : Fin 2 →o Fin 2)
  have hApp := congrArg (s1ULiftToNerveBBN.{u}.app (op ⦋1⦌)) hEq
  have hLHS : s1ULiftToNerveBBN.{u}.app (op ⦋1⦌) s1ULiftLoop.{u} =
      deltaOneToNerveBBN.{u}.app (op ⦋1⦌) e1 := by
    have hFac : Limits.coequalizer.π (SSet.stdSimplex.{u}.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1])
        (SSet.stdSimplex.{u}.δ (1 : Fin 2)) ≫ s1ULiftToNerveBBN.{u} = deltaOneToNerveBBN.{u} :=
      Limits.coequalizer.π_desc deltaOneToNerveBBN.{u} deltaOneToNerveBBN_comm.{u}
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hFac (op ⦋1⦌)) e1
  have hRHS : s1ULiftToNerveBBN.{u}.app (op ⦋1⦌) (s1ULift.{u}.σ 0 x) =
      (nerve (AsSmall.{u} (SingleObj (Multiplicative ℕ)))).σ 0
        (s1ULiftToNerveBBN.{u}.app (op ⦋0⦌) x) := by
    simp [SimplicialObject.σ_def]
  rw [hLHS, hRHS] at hApp
  have hMap := CategoryTheory.Functor.congr_hom hApp (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hMapDown := congrArg ULift.down hMap
  have hLHSDown : ((deltaOneToNerveBBN.{u}.app (op ⦋1⦌) e1).map
      (homOfLE (by decide : (0 : Fin 2) ≤ 1))).down = Multiplicative.ofAdd 1 := rfl
  have hRHSDown : (eqToHom (CategoryTheory.Functor.congr_obj hApp 0) ≫
      ((nerve (AsSmall.{u} (SingleObj (Multiplicative ℕ)))).σ 0
        (s1ULiftToNerveBBN.{u}.app (op ⦋0⦌) x)).map
        (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
      eqToHom (CategoryTheory.Functor.congr_obj hApp 1).symm).down =
      (1 : Multiplicative ℕ) := by
    change (𝟙 (SingleObj.star (Multiplicative ℕ)) ≫
      ((s1ULiftToNerveBBN.{u}.app (op ⦋0⦌) x).map (𝟙 (0 : Fin 1))).down) ≫
      𝟙 (SingleObj.star (Multiplicative ℕ)) = (1 : Multiplicative ℕ)
    rw [(s1ULiftToNerveBBN.{u}.app (op ⦋0⦌) x).map_id]
    rfl
  rw [hLHSDown, hRHSDown] at hMapDown
  have hAdd := congrArg Multiplicative.toAdd hMapDown
  simp at hAdd

/-- The loop `s1ULiftLoop` is a non-degenerate 1-simplex of `s1ULift`. -/
theorem s1ULiftLoop_mem_nonDegenerate :
    s1ULiftLoop.{u} ∈ s1ULift.{u}.nonDegenerate 1 := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.degenerate_eq_iUnion_range_σ,
    Set.mem_iUnion]
  rintro ⟨i, x, hx⟩
  fin_cases i
  exact s1ULiftLoop_ne_σ_zero x hx.symm

/-- The loop `s1Loop` is a non-degenerate 1-simplex of `SSet.S1`. -/
theorem s1Loop_mem_nonDegenerate : s1Loop ∈ SSet.S1.nonDegenerate 1 := by
  rw [s1Loop_eq_s1ULiftLoop]
  exact s1ULiftLoop_mem_nonDegenerate.{0}

/-- Every `n`-simplex of `s1ULift` with `2 ≤ n` is degenerate. -/
theorem s1ULift_nonDegenerate_eq_empty_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    s1ULift.{u}.nonDegenerate n = ∅ := by
  have hDim : s1ULift.{u}.HasDimensionLT 2 :=
    SSet.hasDimensionLT_of_epi
      (Limits.coequalizer.π (SSet.stdSimplex.{u}.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1])
        (SSet.stdSimplex.{u}.δ (1 : Fin 2))) 2
  exact SSet.nonDegenerate_eq_empty_of_hasDimensionLT s1ULift.{u} 2 n hn

/-- Every `n`-simplex of `SSet.S1` with `2 ≤ n` is degenerate, so `SSet.S1.nonDegenerate n = ∅`. -/
theorem s1_nonDegenerate_eq_empty_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    SSet.S1.nonDegenerate n = ∅ :=
  s1ULift_nonDegenerate_eq_empty_of_two_le.{0} hn

/-- `SSet.S1` has no non-degenerate 2-simplices. -/
theorem s1_nonDegenerate_two : SSet.S1.nonDegenerate 2 = ∅ :=
  s1_nonDegenerate_eq_empty_of_two_le le_rfl

private theorem s1ULiftLoop_src_eq_tgt :
    s1ULift.{u}.δ (1 : Fin 2) s1ULiftLoop.{u} = s1ULift.{u}.δ (0 : Fin 2) s1ULiftLoop.{u} := by
  let π := Limits.coequalizer.π (SSet.stdSimplex.{u}.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1])
    (SSet.stdSimplex.{u}.δ (1 : Fin 2))
  let e1 : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objMk (OrderHom.id : Fin 2 →o Fin 2)
  have hδ₁ : (Δ[1] : SSet.{u}).δ (1 : Fin 2) e1 =
      SSet.yonedaEquiv (SSet.stdSimplex.{u}.δ (1 : Fin 2)) := by
    ext i
    rfl
  have hδ₀ : (Δ[1] : SSet.{u}).δ (0 : Fin 2) e1 =
      SSet.yonedaEquiv (SSet.stdSimplex.{u}.δ (0 : Fin 2)) := by
    ext i
    rfl
  have hNat₁ : s1ULift.{u}.δ (1 : Fin 2) s1ULiftLoop.{u} =
      π.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ (1 : Fin 2) e1) :=
    (ConcreteCategory.congr_hom
      (NatTrans.naturality π (SimplexCategory.δ (1 : Fin 2)).op) e1).symm
  have hNat₀ : s1ULift.{u}.δ (0 : Fin 2) s1ULiftLoop.{u} =
      π.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ (0 : Fin 2) e1) :=
    (ConcreteCategory.congr_hom
      (NatTrans.naturality π (SimplexCategory.δ (0 : Fin 2)).op) e1).symm
  rw [hNat₁, hNat₀, hδ₁, hδ₀, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
  exact congrArg SSet.yonedaEquiv
    (Limits.coequalizer.condition (SSet.stdSimplex.{u}.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1])
      (SSet.stdSimplex.{u}.δ (1 : Fin 2))).symm

/-- `s1ULift` does not satisfy the strict Segal condition: the length-2 path traversing
`s1ULiftLoop` twice does not lie in the image of `s1ULift.spine 2`. -/
theorem not_isStrictSegal_s1ULift : ¬ s1ULift.{u}.IsStrictSegal := by
  intro hSegal
  let v₀ : s1ULift.{u} _⦋0⦌ := s1ULift.{u}.δ (1 : Fin 2) s1ULiftLoop.{u}
  let loopPath : SSet.Path s1ULift.{u} 2 :=
    { vertex := fun _ => v₀
      arrow := fun _ => s1ULiftLoop.{u}
      arrow_src := fun _ => rfl
      arrow_tgt := fun _ => s1ULiftLoop_src_eq_tgt.{u}.symm }
  obtain ⟨σ, hSpine⟩ := (hSegal.segal 2).surjective loopPath
  have hArrow0 : (s1ULift.{u}.spine 2 σ).arrow 0 = s1ULiftLoop.{u} :=
    SSet.Path.congr_arrow hSpine 0
  have hArrow1 : (s1ULift.{u}.spine 2 σ).arrow 1 = s1ULiftLoop.{u} :=
    SSet.Path.congr_arrow hSpine 1
  have hMk0 : SimplexCategory.mkOfSucc (0 : Fin 2) = SimplexCategory.δ (2 : Fin 3) := by
    ext i
    fin_cases i <;> rfl
  have hMk1 : SimplexCategory.mkOfSucc (1 : Fin 2) = SimplexCategory.δ (0 : Fin 3) := by
    ext i
    fin_cases i <;> rfl
  have hFace2 : s1ULift.{u}.δ (2 : Fin 3) σ = s1ULiftLoop.{u} := by
    simpa [SSet.spine_arrow, hMk0, SimplicialObject.δ_def] using hArrow0
  have hFace0 : s1ULift.{u}.δ (0 : Fin 3) σ = s1ULiftLoop.{u} := by
    simpa [SSet.spine_arrow, hMk1, SimplicialObject.δ_def] using hArrow1
  let π := Limits.coequalizer.π (SSet.stdSimplex.{u}.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1])
    (SSet.stdSimplex.{u}.δ (1 : Fin 2))
  obtain ⟨τ, hτ⟩ := (epi_iff_surjective (π.app (op ⦋2⦌))).1 inferInstance σ
  have hDeg : τ ∈ (Δ[1] : SSet.{u}).degenerate 2 := by
    rw [SSet.degenerate_eq_univ_of_hasDimensionLT (Δ[1] : SSet.{u}) 2 2 le_rfl]
    trivial
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hDeg
  obtain ⟨i, y, rfl⟩ := hDeg
  fin_cases i
  · have hSimp : (Δ[1] : SSet.{u}).δ (2 : Fin 3) ((Δ[1] : SSet.{u}).σ (0 : Fin 2) y) =
        (Δ[1] : SSet.{u}).σ (0 : Fin 1) ((Δ[1] : SSet.{u}).δ (1 : Fin 2) y) := by
      ext k
      fin_cases k <;> rfl
    have hNatδ := ConcreteCategory.congr_hom
      (NatTrans.naturality π (SimplexCategory.δ (2 : Fin 3)).op)
      ((Δ[1] : SSet.{u}).σ (0 : Fin 2) y)
    have hNatσ := ConcreteCategory.congr_hom
      (NatTrans.naturality π (SimplexCategory.σ (0 : Fin 1)).op)
      ((Δ[1] : SSet.{u}).δ (1 : Fin 2) y)
    simp only [types_comp_apply, ← SimplicialObject.δ_def, ← SimplicialObject.σ_def]
      at hNatδ hNatσ
    rw [hSimp] at hNatδ
    have hContra : s1ULiftLoop.{u} = s1ULift.{u}.σ 0 (π.app (op ⦋0⦌)
        ((Δ[1] : SSet.{u}).δ (1 : Fin 2) y)) := by
      rw [← hFace2, ← hτ]
      exact hNatδ.symm.trans hNatσ
    exact s1ULiftLoop_ne_σ_zero _ hContra
  · have hSimp : (Δ[1] : SSet.{u}).δ (0 : Fin 3) ((Δ[1] : SSet.{u}).σ (1 : Fin 2) y) =
        (Δ[1] : SSet.{u}).σ (0 : Fin 1) ((Δ[1] : SSet.{u}).δ (0 : Fin 2) y) := by
      ext k
      fin_cases k <;> rfl
    have hNatδ := ConcreteCategory.congr_hom
      (NatTrans.naturality π (SimplexCategory.δ (0 : Fin 3)).op)
      ((Δ[1] : SSet.{u}).σ (1 : Fin 2) y)
    have hNatσ := ConcreteCategory.congr_hom
      (NatTrans.naturality π (SimplexCategory.σ (0 : Fin 1)).op)
      ((Δ[1] : SSet.{u}).δ (0 : Fin 2) y)
    simp only [types_comp_apply, ← SimplicialObject.δ_def, ← SimplicialObject.σ_def]
      at hNatδ hNatσ
    rw [hSimp] at hNatδ
    have hContra : s1ULiftLoop.{u} = s1ULift.{u}.σ 0 (π.app (op ⦋0⦌)
        ((Δ[1] : SSet.{u}).δ (0 : Fin 2) y)) := by
      rw [← hFace0, ← hτ]
      exact hNatδ.symm.trans hNatσ
    exact s1ULiftLoop_ne_σ_zero _ hContra

/-- `SSet.S1` does not satisfy the strict Segal condition. -/
theorem not_isStrictSegal_s1 : ¬ SSet.S1.IsStrictSegal :=
  not_isStrictSegal_s1ULift.{0}

private noncomputable def hoDeltaZeroIso :
    SSet.hoFunctor.{u}.obj Δ[0] ≅ Cat.of (ULift.{u} (Fin 1)) :=
  SSet.hoFunctor.{u}.mapIso (SSet.stdSimplex.isoNerve.{u} 0) ≪≫
    CategoryTheory.nerveFunctorCompHoFunctorIso.{u}.app (Cat.of (ULift.{u} (Fin 1)))

private noncomputable def hoDeltaOneIso :
    SSet.hoFunctor.{u}.obj Δ[1] ≅ Cat.of (ULift.{u} (Fin 2)) :=
  SSet.hoFunctor.{u}.mapIso (SSet.stdSimplex.isoNerve.{u} 1) ≪≫
    CategoryTheory.nerveFunctorCompHoFunctorIso.{u}.app (Cat.of (ULift.{u} (Fin 2)))

private theorem hoDeltaZeroIso_hom_comp_uInclOne :
    hoDeltaZeroIso.{u}.hom ≫ uInclOne.{u} =
      SSet.hoFunctor.{u}.map (SSet.stdSimplex.{u}.δ (0 : Fin 2)) ≫ hoDeltaOneIso.{u}.hom := by
  have hNerve : (SSet.stdSimplex.isoNerve.{u} 0).hom ≫ nerveFunctor.{u, u}.map uInclOne.{u} =
      SSet.stdSimplex.{u}.δ (0 : Fin 2) ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom := by
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₀
    rfl
  have hHo := congrArg (fun f => SSet.hoFunctor.{u}.map f ≫
      CategoryTheory.nerveFunctorCompHoFunctorIso.{u}.hom.app (Cat.of (ULift.{u} (Fin 2)))) hNerve
  erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hHo
  have hNat := CategoryTheory.nerveFunctorCompHoFunctorIso.{u}.hom.naturality uInclOne.{u}
  erw [Category.assoc, hNat] at hHo
  exact hHo

private theorem hoDeltaZeroIso_hom_comp_uInclZero :
    hoDeltaZeroIso.{u}.hom ≫ uInclZero.{u} =
      SSet.hoFunctor.{u}.map (SSet.stdSimplex.{u}.δ (1 : Fin 2)) ≫ hoDeltaOneIso.{u}.hom := by
  have hNerve : (SSet.stdSimplex.isoNerve.{u} 0).hom ≫ nerveFunctor.{u, u}.map uInclZero.{u} =
      SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom := by
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₀
    rfl
  have hHo := congrArg (fun f => SSet.hoFunctor.{u}.map f ≫
      CategoryTheory.nerveFunctorCompHoFunctorIso.{u}.hom.app (Cat.of (ULift.{u} (Fin 2)))) hNerve
  erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hHo
  have hNat := CategoryTheory.nerveFunctorCompHoFunctorIso.{u}.hom.naturality uInclZero.{u}
  erw [Category.assoc, hNat] at hHo
  exact hHo

private noncomputable def isColimitCoforkSymm {C : Type*} [Category C] {X Y : C} {f g : X ⟶ Y}
    {c : Limits.Cofork f g} (hc : Limits.IsColimit c) :
    Limits.IsColimit (Limits.Cofork.ofπ c.π c.condition.symm) :=
  Limits.Cofork.IsColimit.mk _
    (fun s => hc.desc (Limits.Cofork.ofπ s.π s.condition.symm))
    (fun s => hc.fac (Limits.Cofork.ofπ s.π s.condition.symm) Limits.WalkingParallelPair.one)
    (fun s m hm => hc.uniq (Limits.Cofork.ofπ s.π s.condition.symm) m (by
      rintro (_ | _)
      · simp [← hm]
      · exact hm))

/-- Universe-polymorphic isomorphism
`hoFunctor.obj s1ULift ≅ AsSmall (SingleObj (Multiplicative ℕ))`, proved by colimit preservation
of `hoFunctor` along `Δ[0] ⇉ Δ[1] → s1ULift`. -/
noncomputable def hoS1IsoAsSmallBBN :
    SSet.hoFunctor.{u}.obj s1ULift.{u} ≅
      Cat.of (AsSmall.{u} (SingleObj (Multiplicative ℕ))) := by
  let f₀ := (SSet.stdSimplex.{u}.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1])
  let g₀ := SSet.stdSimplex.{u}.δ (1 : Fin 2)
  have hcHo := Limits.isColimitCoforkMapOfIsColimit SSet.hoFunctor.{u}
    (Limits.coequalizer.condition f₀ g₀) (Limits.coequalizerIsCoequalizer f₀ g₀)
  let πU := hoDeltaOneIso.{u}.inv ≫ SSet.hoFunctor.{u}.map (Limits.coequalizer.π f₀ g₀)
  have hCommSwap : uInclOne.{u} ≫ πU = uInclZero.{u} ≫ πU := by
    have h1 : uInclOne.{u} ≫ hoDeltaOneIso.{u}.inv =
        hoDeltaZeroIso.{u}.inv ≫ SSet.hoFunctor.{u}.map f₀ := by
      rw [← Category.id_comp uInclOne.{u}, ← hoDeltaZeroIso.{u}.inv_hom_id,
        Category.assoc hoDeltaZeroIso.{u}.inv hoDeltaZeroIso.{u}.hom uInclOne.{u},
        hoDeltaZeroIso_hom_comp_uInclOne.{u}]
      simp only [Category.assoc, hoDeltaOneIso.{u}.hom_inv_id, Category.comp_id]
      rfl
    have h0 : uInclZero.{u} ≫ hoDeltaOneIso.{u}.inv =
        hoDeltaZeroIso.{u}.inv ≫ SSet.hoFunctor.{u}.map g₀ := by
      rw [← Category.id_comp uInclZero.{u}, ← hoDeltaZeroIso.{u}.inv_hom_id,
        Category.assoc hoDeltaZeroIso.{u}.inv hoDeltaZeroIso.{u}.hom uInclZero.{u},
        hoDeltaZeroIso_hom_comp_uInclZero.{u}]
      simp only [Category.assoc, hoDeltaOneIso.{u}.hom_inv_id, Category.comp_id]
      rfl
    have hNat : SSet.hoFunctor.{u}.map f₀ ≫ SSet.hoFunctor.{u}.map (Limits.coequalizer.π f₀ g₀) =
        SSet.hoFunctor.{u}.map g₀ ≫ SSet.hoFunctor.{u}.map (Limits.coequalizer.π f₀ g₀) := by
      simp only [← CategoryTheory.Functor.map_comp]
      rw [Limits.coequalizer.condition f₀ g₀]
    rw [← Category.assoc, h1, Category.assoc, hNat,
      ← Category.assoc hoDeltaZeroIso.{u}.inv (SSet.hoFunctor.{u}.map g₀), ← h0, Category.assoc]
  let cSwap : Limits.Cofork uInclOne.{u} uInclZero.{u} := Limits.Cofork.ofπ πU hCommSwap
  have hcSwap : Limits.IsColimit cSwap :=
    Limits.Cofork.isColimitOfIsos _ hcHo cSwap hoDeltaZeroIso.{u} hoDeltaOneIso.{u}
      (Iso.refl _) hoDeltaZeroIso_hom_comp_uInclOne.{u} hoDeltaZeroIso_hom_comp_uInclZero.{u} rfl
  exact Limits.IsColimit.coconePointUniqueUpToIso
    (isColimitCoforkSymm hcSwap) (isColimitUFirstExample.{u})

/-- The homotopy category of the simplicial circle `SSet.S1` is isomorphic to `catBBN`. -/
noncomputable def hoS1IsoBBN : SSet.hoFunctor.{0}.obj SSet.S1 ≅ catBBN :=
  hoS1IsoAsSmallBBN.{0} ≪≫
    { hom := AsSmall.down.toCatHom
      inv := AsSmall.up.toCatHom
      hom_inv_id := rfl
      inv_hom_id := rfl }

/-! ### 3. Coproduct–Coequalizer Presentations of `Bℕ` -/

/-- Binary coproduct cofan for `Cat.of C` and `Cat.of D` with vertex `Cat.of (C ⊕ D)`. -/
@[expose] def sumCofan (C D : Type) [SmallCategory C] [SmallCategory D] :
    Limits.BinaryCofan (Cat.of C) (Cat.of D) :=
  Limits.BinaryCofan.mk (CategoryTheory.Sum.inl_ C D).toCatHom
    (CategoryTheory.Sum.inr_ C D).toCatHom

/-- `sumCofan C D` is a colimit binary coproduct cocone in `Cat.{0, 0}`. -/
def isColimitSumCofan (C D : Type) [SmallCategory C] [SmallCategory D] :
    Limits.IsColimit (sumCofan C D) := by
  refine Limits.BinaryCofan.IsColimit.mk (sumCofan C D)
    (fun f g => (f.toFunctor.sum' g.toFunctor).toCatHom)
    (fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun {T} f g m hm₁ hm₂ => ?_)
  refine Cat.ext (CategoryTheory.Functor.ext ?_ fun x y φ => ?_)
  · rintro (c | d)
    · exact CategoryTheory.Functor.congr_obj (congr_toFunctor hm₁) c
    · exact CategoryTheory.Functor.congr_obj (congr_toFunctor hm₂) d
  · induction φ using CategoryTheory.Sum.homInduction with
    | inl c c' ψ => exact CategoryTheory.Functor.congr_hom (congr_toFunctor hm₁) ψ
    | inr d d' ψ => exact CategoryTheory.Functor.congr_hom (congr_toFunctor hm₂) ψ

/-- Left morphism of the 3-summand coproduct–coequalizer presentation
`Fin 1 ⊔ Fin 1 ⊔ Fin 2 ⇉ Fin 1 ⊔ Fin 2`, sending both `Fin 1` summands to `inl 0` and the
`Fin 2` summand identically to `inr`. -/
@[expose] def coprodPairLeft :
    Cat.of ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) ⟶ Cat.of (Fin 1 ⊕ Fin 2) :=
  let c0 : Fin 1 ⥤ Fin 1 ⊕ Fin 2 :=
    (CategoryTheory.Functor.const (Fin 1)).obj (Sum.inl (0 : Fin 1))
  ((c0.sum' c0).sum' (CategoryTheory.Sum.inr_ (Fin 1) (Fin 2))).toCatHom

/-- Right morphism of the 3-summand coproduct–coequalizer presentation
`Fin 1 ⊔ Fin 1 ⊔ Fin 2 ⇉ Fin 1 ⊔ Fin 2`, sending the first `Fin 1` to `inr 0`, the second `Fin 1`
to `inr 1`, and the `Fin 2` summand identically to `inr`. -/
@[expose] def coprodPairRight :
    Cat.of ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) ⟶ Cat.of (Fin 1 ⊕ Fin 2) :=
  let c0 : Fin 1 ⥤ Fin 1 ⊕ Fin 2 :=
    (CategoryTheory.Functor.const (Fin 1)).obj (Sum.inr (0 : Fin 2))
  let c1 : Fin 1 ⥤ Fin 1 ⊕ Fin 2 :=
    (CategoryTheory.Functor.const (Fin 1)).obj (Sum.inr (1 : Fin 2))
  ((c0.sum' c1).sum' (CategoryTheory.Sum.inr_ (Fin 1) (Fin 2))).toCatHom

/-- The quotient functor `Fin 1 ⊔ Fin 2 ⟶ Bℕ` formed as the copairing of the constant functor on
`Fin 1` and `quotToBBN` on `Fin 2`. -/
@[expose] def coprodQuotToBBN : Cat.of (Fin 1 ⊕ Fin 2) ⟶ catBBN :=
  (((CategoryTheory.Functor.const (Fin 1)).obj (SingleObj.star (Multiplicative ℕ))).sum'
    quotToBBN.toFunctor).toCatHom

/-- `coprodQuotToBBN` equalizes `coprodPairLeft` and `coprodPairRight`. -/
theorem coprodPresentation_comm :
    coprodPairLeft ≫ coprodQuotToBBN = coprodPairRight ≫ coprodQuotToBBN := by
  refine Cat.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => ?_)
  induction f using CategoryTheory.Sum.homInduction with
  | inl a b g =>
    induction g using CategoryTheory.Sum.homInduction with
    | inl u v h =>
      have hu : u = 0 := Subsingleton.elim u 0
      have hv : v = 0 := Subsingleton.elim v 0
      subst hu hv
      have hh : h = 𝟙 0 := rfl
      subst hh
      simp [coprodPairLeft, coprodPairRight, coprodQuotToBBN]
    | inr u v h =>
      have hu : u = 0 := Subsingleton.elim u 0
      have hv : v = 0 := Subsingleton.elim v 0
      subst hu hv
      have hh : h = 𝟙 0 := rfl
      subst hh
      simp [coprodPairLeft, coprodPairRight, coprodQuotToBBN]
  | inr a b g => simp [coprodPairLeft, coprodPairRight, coprodQuotToBBN]; rfl

private noncomputable def isColimitCoprodQuotAux
    {D : Cat.{0, 0}} (l r : D ⟶ Cat.of (Fin 1 ⊕ Fin 2))
    (comm : l ≫ coprodQuotToBBN = r ≫ coprodQuotToBBN)
    (hZero : ∀ {C : Cat.{0, 0}} (π : Cat.of (Fin 1 ⊕ Fin 2) ⟶ C),
      l ≫ π = r ≫ π → π.toFunctor.obj (Sum.inl 0) = π.toFunctor.obj (Sum.inr 0))
    (hOne : ∀ {C : Cat.{0, 0}} (π : Cat.of (Fin 1 ⊕ Fin 2) ⟶ C),
      l ≫ π = r ≫ π → π.toFunctor.obj (Sum.inl 0) = π.toFunctor.obj (Sum.inr 1)) :
    Limits.IsColimit (Limits.Cofork.ofπ coprodQuotToBBN comm) := by
  let ellSum : (Sum.inr (0 : Fin 2) : Fin 1 ⊕ Fin 2) ⟶ Sum.inr 1 :=
    (CategoryTheory.Sum.inr_ (Fin 1) (Fin 2)).map arrowFin2
  let descFun : ∀ s : Limits.Cofork l r,
      (Limits.Cofork.ofπ coprodQuotToBBN comm).pt ⟶ s.pt := fun s =>
    let h0 := hZero s.π s.condition
    let h1 := hOne s.π s.condition
    let f₀ := eqToHom h0 ≫ s.π.toFunctor.map ellSum ≫ eqToHom h1.symm
    (bbnFunctor f₀).toCatHom
  refine Limits.Cofork.IsColimit.mk _ descFun
    (fun s => by
      let h0 := hZero s.π s.condition
      let h1 := hOne s.π s.condition
      let f₀ := eqToHom h0 ≫ s.π.toFunctor.map ellSum ≫ eqToHom h1.symm
      have hx : ∀ x : Fin 1 ⊕ Fin 2,
          ((Limits.Cofork.ofπ coprodQuotToBBN comm).π ≫ descFun s).toFunctor.obj x =
            s.π.toFunctor.obj x := by
        rintro (x | x)
        · have hx0 : x = 0 := Subsingleton.elim x 0
          subst hx0
          rfl
        · fin_cases x
          · exact h0
          · exact h1
      refine Cat.ext (CategoryTheory.Functor.ext hx fun x y g => ?_)
      induction g using CategoryTheory.Sum.homInduction with
      | inl a b φ =>
        have ha : a = 0 := Subsingleton.elim a 0
        have hb : b = 0 := Subsingleton.elim b 0
        subst ha hb
        have hφ : φ = 𝟙 0 := rfl
        subst hφ
        simp only [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans]
        rfl
      | inr a b φ =>
        have hab : a ≤ b := leOfHom φ
        fin_cases a <;> fin_cases b <;> dsimp at hab ⊢
        · have hφ : φ = 𝟙 0 := rfl
          subst hφ
          simp only [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans]
          rfl
        · have hφ : φ = arrowFin2 := rfl
          subst hφ
          have hMap : ((Limits.Cofork.ofπ coprodQuotToBBN comm).π ≫ descFun s).toFunctor.map
              ((CategoryTheory.Sum.inr_ (Fin 1) (Fin 2)).map arrowFin2) = f₀ := by
            change powEnd f₀ (Multiplicative.toAdd (Multiplicative.ofAdd 1)) = f₀
            rw [toAdd_ofAdd, powEnd_one]
          change ((Limits.Cofork.ofπ coprodQuotToBBN comm).π ≫ descFun s).toFunctor.map
              ((CategoryTheory.Sum.inr_ (Fin 1) (Fin 2)).map arrowFin2) = _
          rw [hMap]
          rfl
        · exact absurd hab (by decide)
        · have hφ : φ = 𝟙 1 := rfl
          subst hφ
          simp only [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans]
          rfl)
    (fun s m hm => by
      let h0 := hZero s.π s.condition
      let h1 := hOne s.π s.condition
      let f₀ := eqToHom h0 ≫ s.π.toFunctor.map ellSum ≫ eqToHom h1.symm
      have hmObj : m.toFunctor.obj (SingleObj.star (Multiplicative ℕ)) =
          s.π.toFunctor.obj (Sum.inl 0) :=
        CategoryTheory.Functor.congr_obj (congr_toFunctor hm) (Sum.inl 0)
      have hmArrow := CategoryTheory.Functor.congr_hom (congr_toFunctor hm) ellSum
      have hGen : m.toFunctor.map (Multiplicative.ofAdd 1) =
          eqToHom hmObj ≫ f₀ ≫ eqToHom hmObj.symm := by
        have hLHS : ((Limits.Cofork.ofπ coprodQuotToBBN comm).π ≫ m).toFunctor.map ellSum =
            m.toFunctor.map (Multiplicative.ofAdd 1) := by
          change m.toFunctor.map
            (if (0 : Fin 2) = 1 then (1 : Multiplicative ℕ) else Multiplicative.ofAdd 1) =
            m.toFunctor.map (Multiplicative.ofAdd 1)
          rfl
        rw [hLHS] at hmArrow
        have hStart : eqToHom (CategoryTheory.Functor.congr_obj (congr_toFunctor hm) (Sum.inr 0)) =
            eqToHom hmObj ≫ eqToHom h0 :=
          (eqToHom_trans hmObj h0).symm
        have hEnd : eqToHom
            (CategoryTheory.Functor.congr_obj (congr_toFunctor hm) (Sum.inr 1)).symm =
            eqToHom h1.symm ≫ eqToHom hmObj.symm :=
          (eqToHom_trans h1.symm hmObj.symm).symm
        rw [hmArrow, hStart, hEnd]
        simp only [f₀, Category.assoc]
      exact Cat.ext (bbnFunctor_uniq m.toFunctor f₀ hmObj hGen))

/-- `coprodQuotToBBN` is a colimit coequalizer cofork for the 3-summand parallel pair
`coprodPairLeft, coprodPairRight`. -/
noncomputable def isColimitCoprodPresentation :
    Limits.IsColimit (Limits.Cofork.ofπ coprodQuotToBBN coprodPresentation_comm) :=
  isColimitCoprodQuotAux coprodPairLeft coprodPairRight coprodPresentation_comm
    (fun _ h => by
      simpa [coprodPairLeft, coprodPairRight] using
        CategoryTheory.Functor.congr_obj (congr_toFunctor h) (Sum.inl (Sum.inl 0)))
    (fun _ h => by
      simpa [coprodPairLeft, coprodPairRight] using
        CategoryTheory.Functor.congr_obj (congr_toFunctor h) (Sum.inl (Sum.inr 0)))

/-- The coequalizer of the 3-summand coproduct presentation in `Cat.{0, 0}` is isomorphic to
`catBBN`. -/
noncomputable def coequalizerCoprodPresentationIsoBBN :
    Limits.coequalizer coprodPairLeft coprodPairRight ≅ catBBN :=
  Limits.IsColimit.coconePointUniqueUpToIso
    (Limits.colimit.isColimit _) isColimitCoprodPresentation

/-- Left morphism of the full 4-summand Mac Lane coproduct–coequalizer presentation
`(Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 2) ⇉ Fin 1 ⊕ Fin 2`, corresponding to the domain inclusions of
all four morphisms of `WalkingParallelPair`. -/
@[expose] def macLanePairLeft :
    Cat.of ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 2)) ⟶ Cat.of (Fin 1 ⊕ Fin 2) :=
  let c0 : Fin 1 ⥤ Fin 1 ⊕ Fin 2 :=
    (CategoryTheory.Functor.const (Fin 1)).obj (Sum.inl (0 : Fin 1))
  ((c0.sum' c0).sum' (c0.sum' (CategoryTheory.Sum.inr_ (Fin 1) (Fin 2)))).toCatHom

/-- Right morphism of the full 4-summand Mac Lane coproduct–coequalizer presentation
`(Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 2) ⇉ Fin 1 ⊕ Fin 2`, corresponding to the target actions of all
four morphisms of `WalkingParallelPair`. -/
@[expose] def macLanePairRight :
    Cat.of ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 2)) ⟶ Cat.of (Fin 1 ⊕ Fin 2) :=
  let cl : Fin 1 ⥤ Fin 1 ⊕ Fin 2 :=
    (CategoryTheory.Functor.const (Fin 1)).obj (Sum.inl (0 : Fin 1))
  let c0 : Fin 1 ⥤ Fin 1 ⊕ Fin 2 :=
    (CategoryTheory.Functor.const (Fin 1)).obj (Sum.inr (0 : Fin 2))
  let c1 : Fin 1 ⥤ Fin 1 ⊕ Fin 2 :=
    (CategoryTheory.Functor.const (Fin 1)).obj (Sum.inr (1 : Fin 2))
  ((c0.sum' c1).sum' (cl.sum' (CategoryTheory.Sum.inr_ (Fin 1) (Fin 2)))).toCatHom

/-- `coprodQuotToBBN` equalizes the 4-summand Mac Lane parallel pair `macLanePairLeft` and
`macLanePairRight`. -/
theorem macLanePresentation_comm :
    macLanePairLeft ≫ coprodQuotToBBN = macLanePairRight ≫ coprodQuotToBBN := by
  refine Cat.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => ?_)
  induction f using CategoryTheory.Sum.homInduction with
  | inl a b g =>
    induction g using CategoryTheory.Sum.homInduction with
    | inl u v h =>
      have hu : u = 0 := Subsingleton.elim u 0
      have hv : v = 0 := Subsingleton.elim v 0
      subst hu hv
      have hh : h = 𝟙 0 := rfl
      subst hh
      simp [macLanePairLeft, macLanePairRight, coprodQuotToBBN]
    | inr u v h =>
      have hu : u = 0 := Subsingleton.elim u 0
      have hv : v = 0 := Subsingleton.elim v 0
      subst hu hv
      have hh : h = 𝟙 0 := rfl
      subst hh
      simp [macLanePairLeft, macLanePairRight, coprodQuotToBBN]
  | inr a b g =>
    induction g using CategoryTheory.Sum.homInduction with
    | inl u v h => simp [macLanePairLeft, macLanePairRight, coprodQuotToBBN]; rfl
    | inr u v h => simp [macLanePairLeft, macLanePairRight, coprodQuotToBBN]; rfl

/-- `coprodQuotToBBN` is a colimit coequalizer cofork for the 4-summand Mac Lane parallel pair
`macLanePairLeft, macLanePairRight`. -/
noncomputable def isColimitMacLanePresentation :
    Limits.IsColimit (Limits.Cofork.ofπ coprodQuotToBBN macLanePresentation_comm) :=
  isColimitCoprodQuotAux macLanePairLeft macLanePairRight macLanePresentation_comm
    (fun _ h => by
      simpa [macLanePairLeft, macLanePairRight] using
        CategoryTheory.Functor.congr_obj (congr_toFunctor h) (Sum.inl (Sum.inl 0)))
    (fun _ h => by
      simpa [macLanePairLeft, macLanePairRight] using
        CategoryTheory.Functor.congr_obj (congr_toFunctor h) (Sum.inl (Sum.inr 0)))

/-- The coequalizer of the 4-summand Mac Lane coproduct presentation in `Cat.{0, 0}` is isomorphic
to `catBBN`. -/
noncomputable def coequalizerMacLanePresentationIsoBBN :
    Limits.coequalizer macLanePairLeft macLanePairRight ≅ catBBN :=
  Limits.IsColimit.coconePointUniqueUpToIso
    (Limits.colimit.isColimit _) isColimitMacLanePresentation

end Papers.arxiv_2503_20704
