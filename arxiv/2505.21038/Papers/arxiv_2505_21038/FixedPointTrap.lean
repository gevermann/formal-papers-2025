module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, "Fixed-Point Traps and
   Identity Emergence in Educational Feedback Systems", arXiv:2505.21038 (v1),
   https://arxiv.org/abs/2505.21038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21038.CollapseSystem
public import Mathlib.CategoryTheory.Types.Basic

import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Fixed-Point Traps, Creativity Blockage, and Sharpness Counterexample

Formalizes Sections 3 and 4 of Faruk Alpay, *Fixed-Point Traps and Identity Emergence in
Educational Feedback Systems* (`arXiv:2505.21038v1`), together with the sharp repaired hypotheses
for Theorem 3.1 / Corollary 3.1 and an explicit counterexample on `Type u` (`Set`) showing why
the entropy non-inflation bound `h(φ(X)) ≤ h(X)` is necessary.

## Main declarations

* `Papers.«arxiv-2505.21038».ExhibitsPhiEmergence`: existence of an initial `φ`-algebra realizing
  the emergent identity of `φ`.
* `Papers.«arxiv-2505.21038».ExamGradeCollapseSystem.no_simultaneous_fixedPoint`: when `entropy`
  is isomorphism-invariant, no object can simultaneously be a fixed point of `gen` (`φ`) and of
  `composite` (`F = E ∘ φ`).
* `Papers.«arxiv-2505.21038».ExamGradeCollapseSystem.initial_gen_algebra_not_composite_fixedPoint`:
  Theorem 4.1 (Categorical Blocking of Creativity), showing that any emergent initial
  `φ`-algebra `μ_φ` is a fixed point of `φ` yet fails to be a fixed point of `F = E ∘ φ`.
* `Papers.«arxiv-2505.21038».ExamGradeCollapseSystem.no_composite_initial_algebra_of_entropy_le`
  and `no_nontrivial_composite_initial_algebra_of_noninflationary`: the sharp repaired forms of
  Theorem 3.1 and Corollary 3.1 under isomorphism invariance of `entropy` and the
  non-inflationary bound `entropy (gen.obj X) ≤ entropy X`.
* `Papers.«arxiv-2505.21038».setCollapseSystem` and
  `Papers.«arxiv-2505.21038».setCollapseSystem_counterexample_to_unbounded_thm31`: a concrete
  exam-grade collapse system on `Type u` with isomorphism-invariant cardinality entropy whose
  composite functor `F = E ∘ φ` admits the nontrivial initial algebra `(PUnit, id)`.

## Source correspondence

* Definition 4.1 (`arXiv:2505.21038v1`, Section 4): `ExhibitsPhiEmergence`.
* Theorem 4.1 (`arXiv:2505.21038v1`, Section 4): `no_simultaneous_fixedPoint` and
  `initial_gen_algebra_not_composite_fixedPoint`.
* Theorem 3.1 and Corollary 3.1 (`arXiv:2505.21038v1`, Section 3):
  `no_composite_fixedPoint_of_entropy_le`, `no_composite_initial_algebra_of_entropy_le`,
  `no_nontrivial_composite_initial_algebra_of_noninflationary`, and
  `no_nontrivial_composite_fixedPoint_of_noninflationary`.

In `arXiv:2505.21038v1`, Section 3 (Theorem 3.1 and Corollary 3.1), the proof deduces
`E(φ(μ)) ≇ μ` from `h(E(φ(μ))) < h(φ(μ))` without assuming isomorphism invariance of `h` or
the upper bound `h(φ(μ)) ≤ h(μ)`. See `README.md#formalization-notes` and
`setCollapseSystem_counterexample_to_unbounded_thm31`.
-/

public section

universe w v u

open CategoryTheory

namespace Papers.arxiv_2505_21038

section ObstructionTheorems

variable {C : Type u} [Category.{v} C]

/-- An endofunctor `φ : C ⥤ C` exhibits `φ`-emergence of identity if `φ` admits an initial
algebra `(A, hA)`. -/
def ExhibitsPhiEmergence (φ : C ⥤ C) : Prop :=
  Nonempty (Σ A : Endofunctor.Algebra φ, Limits.IsInitial A)

@[simp]
theorem exhibitsPhiEmergence_iff {φ : C ⥤ C} :
    ExhibitsPhiEmergence φ ↔ Nonempty (Σ A : Endofunctor.Algebra φ, Limits.IsInitial A) :=
  Iff.rfl

/-- By Lambek's Lemma, if `φ` exhibits `φ`-emergence of identity, then `φ` admits a fixed-point
object `X ≅ φ.obj X`. -/
theorem ExhibitsPhiEmergence.exists_fixedPoint {φ : C ⥤ C} (hφ : ExhibitsPhiEmergence φ) :
    ∃ X : C, IsEndofunctorFixedPoint φ X := by
  rcases hφ with ⟨⟨A, hA⟩⟩
  exact ⟨A.a, lambek_fixedPoint hA⟩

/-- When `entropy` is isomorphism-invariant, no object `X : C` can simultaneously be a fixed
point of `gen` (`φ`) and a fixed point of `composite` (`F = E ∘ φ`). -/
theorem ExamGradeCollapseSystem.no_simultaneous_fixedPoint (sys : ExamGradeCollapseSystem.{w} C)
    (hh : IsIsoInvariant sys.entropy) (X : C)
    (hgen : IsEndofunctorFixedPoint sys.gen X)
    (hcomp : IsEndofunctorFixedPoint sys.composite X) : False := by
  rw [isEndofunctorFixedPoint_iff] at hgen hcomp
  rcases hgen with ⟨egen⟩
  rcases hcomp with ⟨ecomp⟩
  have heq : sys.entropy (sys.composite.obj X) = sys.entropy (sys.gen.obj X) :=
    (hh.eq_of_iso ecomp).symm.trans (hh.eq_of_iso egen)
  exact ne_of_lt (sys.entropy_lt_gen X) heq

/-- Under isomorphism-invariant entropy, any fixed point of `gen` (`φ`) fails to be a fixed point
of `composite` (`F = E ∘ φ`). -/
theorem ExamGradeCollapseSystem.not_composite_fixedPoint_of_gen_fixedPoint
    (sys : ExamGradeCollapseSystem.{w} C) (hh : IsIsoInvariant sys.entropy) {X : C}
    (hgen : IsEndofunctorFixedPoint sys.gen X) :
    ¬ IsEndofunctorFixedPoint sys.composite X :=
  fun hcomp ↦ sys.no_simultaneous_fixedPoint hh X hgen hcomp

/-- Categorical Blocking of Creativity: when `entropy` is isomorphism-invariant, the carrier `A.a`
of any initial `gen`-algebra `(A, hA)` is a fixed point of `gen`, yet is categorically blocked
from being a fixed point of the composite collapse functor `composite = gen ⋙ collapse`. -/
theorem ExamGradeCollapseSystem.initial_gen_algebra_not_composite_fixedPoint
    (sys : ExamGradeCollapseSystem.{w} C) (hh : IsIsoInvariant sys.entropy)
    {A : Endofunctor.Algebra sys.gen} (hA : Limits.IsInitial A) :
    IsEndofunctorFixedPoint sys.gen A.a ∧ ¬ IsEndofunctorFixedPoint sys.composite A.a :=
  ⟨lambek_fixedPoint hA, sys.not_composite_fixedPoint_of_gen_fixedPoint hh (lambek_fixedPoint hA)⟩

/-- Under isomorphism-invariant entropy, the carrier of an initial `gen`-algebra cannot be
isomorphic to the carrier of an initial `composite`-algebra. -/
theorem ExamGradeCollapseSystem.no_composite_initial_iso_gen_initial
    (sys : ExamGradeCollapseSystem.{w} C) (hh : IsIsoInvariant sys.entropy)
    {A : Endofunctor.Algebra sys.gen} (hA : Limits.IsInitial A)
    {B : Endofunctor.Algebra sys.composite} (hB : Limits.IsInitial B) :
    IsEmpty (A.a ≅ B.a) := by
  refine ⟨fun e ↦ ?_⟩
  have hBfix : IsEndofunctorFixedPoint sys.composite B.a := lambek_fixedPoint hB
  have hAfix : IsEndofunctorFixedPoint sys.composite A.a := hBfix.of_iso e.symm
  exact (sys.initial_gen_algebra_not_composite_fixedPoint hh hA).2 hAfix

/-- Sharp fixed-point obstruction: under isomorphism-invariant entropy, no object `X` satisfying
`entropy (gen.obj X) ≤ entropy X` can be a fixed point of `composite = gen ⋙ collapse`. -/
theorem ExamGradeCollapseSystem.no_composite_fixedPoint_of_entropy_le
    (sys : ExamGradeCollapseSystem.{w} C) (hh : IsIsoInvariant sys.entropy) {X : C}
    (hle : sys.entropy (sys.gen.obj X) ≤ sys.entropy X) :
    ¬ IsEndofunctorFixedPoint sys.composite X := by
  intro hcomp
  rw [isEndofunctorFixedPoint_iff] at hcomp
  rcases hcomp with ⟨ecomp⟩
  have hlt : sys.entropy (sys.composite.obj X) < sys.entropy X :=
    lt_of_lt_of_le (sys.entropy_lt_gen X) hle
  exact ne_of_lt hlt (hh.eq_of_iso ecomp).symm

/-- Sharp initial-algebra obstruction: under isomorphism-invariant entropy, `composite` admits no
initial algebra `(A, hA)` whose carrier satisfies `entropy (gen.obj A.a) ≤ entropy A.a`. -/
theorem ExamGradeCollapseSystem.no_composite_initial_algebra_of_entropy_le
    (sys : ExamGradeCollapseSystem.{w} C) (hh : IsIsoInvariant sys.entropy)
    {A : Endofunctor.Algebra sys.composite} (hA : Limits.IsInitial A)
    (hle : sys.entropy (sys.gen.obj A.a) ≤ sys.entropy A.a) : False :=
  sys.no_composite_fixedPoint_of_entropy_le hh hle (lambek_fixedPoint hA)

/-- Repaired nonexistence of nontrivial initial `composite`-algebras: when `entropy` is
isomorphism-invariant and `gen` does not increase entropy on objects non-isomorphic to the initial
object `Limits.initial C`, every initial `composite`-algebra has carrier isomorphic to
`Limits.initial C`. -/
theorem ExamGradeCollapseSystem.no_nontrivial_composite_initial_algebra_of_noninflationary
    (sys : ExamGradeCollapseSystem.{w} C) (hh : IsIsoInvariant sys.entropy)
    (hnoninf : ∀ X : C, IsEmpty (X ≅ @Limits.initial C _ sys.hasInitial) →
      sys.entropy (sys.gen.obj X) ≤ sys.entropy X)
    (A : Endofunctor.Algebra sys.composite) (hA : Limits.IsInitial A) :
    Nonempty (A.a ≅ @Limits.initial C _ sys.hasInitial) := by
  by_contra hnot
  have hempty : IsEmpty (A.a ≅ @Limits.initial C _ sys.hasInitial) := ⟨fun e ↦ hnot ⟨e⟩⟩
  exact sys.no_composite_initial_algebra_of_entropy_le hh hA (hnoninf A.a hempty)

/-- Repaired nonexistence of nontrivial `composite`-fixed points under non-inflationary `gen`. -/
theorem ExamGradeCollapseSystem.no_nontrivial_composite_fixedPoint_of_noninflationary
    (sys : ExamGradeCollapseSystem.{w} C) (hh : IsIsoInvariant sys.entropy)
    (hnoninf : ∀ X : C, IsEmpty (X ≅ @Limits.initial C _ sys.hasInitial) →
      sys.entropy (sys.gen.obj X) ≤ sys.entropy X)
    {X : C} (hfix : IsEndofunctorFixedPoint sys.composite X) :
    Nonempty (X ≅ @Limits.initial C _ sys.hasInitial) := by
  by_contra hnot
  have hempty : IsEmpty (X ≅ @Limits.initial C _ sys.hasInitial) := ⟨fun e ↦ hnot ⟨e⟩⟩
  exact sys.no_composite_fixedPoint_of_entropy_le hh (hnoninf X hempty) hfix

end ObstructionTheorems

section SetCounterexample

/-- Generative endofunctor `X ↦ X ⊕ Bool` on `Type u`, adjoining two distinct elements at each
step. -/
@[expose] def setGenFunctor : Type u ⥤ Type u where
  obj X := X ⊕ Bool
  map f := ↾Sum.map f id
  map_id _ := by
    ext x
    cases x <;> rfl
  map_comp _ _ := by
    ext x
    cases x <;> rfl

/-- Collapse endofunctor `Y ↦ PUnit` on `Type u`, collapsing every state to a single grade. -/
@[expose] def setCollapseFunctor : Type u ⥤ Type u where
  obj _ := PUnit
  map _ := ↾fun _ ↦ PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Natural transformation `ε_X : X ⊕ Bool ⟶ PUnit` from `setGenFunctor` to
`setGenFunctor ⋙ setCollapseFunctor`. -/
@[expose] def setCollapseNat : setGenFunctor.{u} ⟶ setGenFunctor.{u} ⋙ setCollapseFunctor.{u} where
  app _ := ↾fun _ ↦ PUnit.unit
  naturality _ _ _ := rfl

/-- Isomorphism-invariant ordinal complexity measure on `Type u` given by cardinality order. -/
noncomputable def setEntropy (X : Type u) : Ordinal.{u} :=
  (Cardinal.mk X).ord

/-- `setEntropy` assigns equal ordinals to isomorphic types. -/
theorem setEntropy_isIsoInvariant : IsIsoInvariant setEntropy.{u} := by
  rw [isIsoInvariant_iff]
  rintro X Y ⟨e⟩
  simp only [setEntropy]
  exact congrArg Cardinal.ord (Cardinal.mk_congr e.toEquiv)

/-- Every component of `setCollapseNat` is a fold morphism with respect to `setEntropy`. -/
theorem setCollapseNat_isFoldMorph (X : Type u) :
    IsFoldMorph setEntropy.{u} (setCollapseNat.{u}.app X) := by
  rw [isFoldMorph_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [epi_iff_surjective]
    intro y
    cases y
    exact ⟨Sum.inr true, rfl⟩
  · intro hiso
    rw [isIso_iff_bijective] at hiso
    have hinj : (Sum.inr true : X ⊕ Bool) = Sum.inr false := hiso.1 rfl
    cases hinj
  · dsimp [setEntropy, setCollapseFunctor, setGenFunctor]
    rw [Cardinal.ord_lt_ord, Cardinal.mk_punit]
    have htwo : (2 : Cardinal.{u}) ≤ Cardinal.mk (X ⊕ Bool) := by
      have hbool : Cardinal.mk (ULift.{u} Bool) = 2 := by simp
      rw [← hbool]
      exact Cardinal.mk_le_of_injective
        (f := fun b : ULift.{u} Bool ↦ (Sum.inr b.down : X ⊕ Bool))
        (fun a b hab ↦ by
          injection hab with h'
          exact ULift.ext h')
    exact lt_of_lt_of_le Cardinal.one_lt_two htwo

/-- Concrete Exam-Grade Collapse System on `Type u` with cardinality-ordinal entropy,
generative functor `X ↦ X ⊕ Bool`, and collapse functor `Y ↦ PUnit`. -/
@[expose] noncomputable def setCollapseSystem :
    ExamGradeCollapseSystem.{u, u, u + 1} (Type u) where
  hasInitial :=
    (Limits.IsInitial.ofUniqueHom
      (fun _ ↦ ↾fun x : PEmpty.{u + 1} ↦ x.elim)
      (fun _ _ ↦ by
        ext x
        exact x.elim)).hasInitial
  entropy := setEntropy.{u}
  gen := setGenFunctor.{u}
  collapse := setCollapseFunctor.{u}
  collapseNat := setCollapseNat.{u}
  component_fold := setCollapseNat_isFoldMorph.{u}

/-- The trivial-grade algebra `(PUnit, id)` for `setCollapseSystem.composite`. -/
@[expose] def setCompositeInitialAlg : Endofunctor.Algebra setCollapseSystem.{u}.composite where
  a := PUnit
  str := ↾fun _ ↦ PUnit.unit

/-- `(PUnit, id)` is an initial algebra for `setCollapseSystem.composite`. -/
noncomputable def setCompositeInitialAlgIsInitial :
    Limits.IsInitial setCompositeInitialAlg.{u} :=
  Limits.IsInitial.ofUniqueHom
    (fun B ↦
      { f := ↾fun _ ↦ B.str PUnit.unit
        h := by
          ext x
          cases x
          rfl })
    (fun B m ↦ by
      ext x
      cases x
      have hm := congrArg (fun g : PUnit ⟶ B.a ↦ g PUnit.unit) m.h
      exact hm.symm)

/-- The carrier `PUnit` of `setCompositeInitialAlg` is not isomorphic to the initial object
`Limits.initial (Type u)`. -/
theorem setCompositeInitialAlg_nontrivial :
    IsEmpty
      (setCompositeInitialAlg.{u}.a ≅
        @Limits.initial (Type u) _ setCollapseSystem.{u}.hasInitial) :=
  ⟨fun e ↦ ((e ≪≫ Limits.Types.initialIso).hom PUnit.unit).elim⟩

/-- Counterexample showing that without the entropy bound `h(φ(X)) ≤ h(X)`, an EGCS with
isomorphism-invariant entropy can admit a nontrivial initial `F`-algebra (`F = E ∘ φ`). -/
theorem setCollapseSystem_counterexample_to_unbounded_thm31 :
    ∃ (sys : ExamGradeCollapseSystem.{u, u, u + 1} (Type u))
      (A : Endofunctor.Algebra sys.composite),
      IsIsoInvariant sys.entropy ∧
      Nonempty (Limits.IsInitial A) ∧
      IsEmpty (A.a ≅ @Limits.initial (Type u) _ sys.hasInitial) :=
  ⟨setCollapseSystem.{u}, setCompositeInitialAlg.{u},
    setEntropy_isIsoInvariant.{u}, ⟨setCompositeInitialAlgIsInitial.{u}⟩,
    setCompositeInitialAlg_nontrivial.{u}⟩

end SetCounterexample

end Papers.arxiv_2505_21038
