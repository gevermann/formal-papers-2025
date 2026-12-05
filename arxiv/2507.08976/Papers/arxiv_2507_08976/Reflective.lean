module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Nilpotent BCK-algebras",
   arXiv:2507.08976, https://arxiv.org/abs/2507.08976v3. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Papers.arxiv_2507_08976.PseudoCommutator

/-!
# Reflectivity of Commutative BCK-Algebras

This module formalizes the categorical reflection of subtractive BCK-algebras onto commutative
BCK-algebras from C. Matthew Evans, *Nilpotent BCK-algebras* (`arXiv:2507.08976`, v3,
`Nilpotent_BCK-algebras__draft_2_.tex`, Abstract, Section 1, and Section 3 Theorem
`\ref{hom props of derived ideal}`(3)), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- `BCKCat` and `CommBCKCat`: bundled categories of subtractive BCK-algebras and commutative
  BCK-algebras with BCK-homomorphisms as morphisms.
- `commBCKForget`: the full and faithful forgetful functor $\mathsf{U} : \mathbf{cBCK} \to
  \mathbf{BCK}$.
- `commutativizationFunctor`: the commutativization functor $(-)^{\mathrm{comm}} : \mathbf{BCK}
  \to \mathbf{cBCK}$ sending $\mathbf{A}$ to $\mathbf{A}/\mathrm{DI}(\mathbf{A})$.
- `commutativizationAdjunction`: the adjunction $(-)^{\mathrm{comm}} \dashv \mathsf{U}$ built
  from the natural hom-set equivalence `commutativizationHomEquiv`.
- `instReflectiveCommBCKForget` and `commBCK_isReflective`: the reflectivity instance and theorem
  showing that $\mathbf{cBCK}$ is a reflective subcategory of $\mathbf{BCK}$.

## Source correspondence

Corresponds to `Nilpotent_BCK-algebras__draft_2_.tex` (Abstract,
Section 1, and Section 3 Theorem `\ref{hom props of derived ideal}`(3), lines 429–459):

- Bundled categories $\mathbf{BCK}$ and $\mathbf{cBCK}$: `BCKCat`, `CommBCKCat`,
  `instCategoryBCKCat`, `instCategoryCommBCKCat`.
- Forgetful functor $\mathsf{U} : \mathbf{cBCK} \to \mathbf{BCK}$ and commutativization functor
  $(-)^{\mathrm{comm}} : \mathbf{BCK} \to \mathbf{cBCK}$: `commBCKForget`,
  `commutativizationFunctor`.
- Adjunction $(-)^{\mathrm{comm}} \dashv \mathsf{U}$ and reflectivity of $\mathbf{cBCK}$ in
  $\mathbf{BCK}$: `commutativizationAdjunction`, `instReflectiveCommBCKForget`,
  `commBCK_isReflective`.
-/

namespace Papers.arxiv_2507_08976

open SubtractiveBCKAlgebra CategoryTheory

public section

section Categories

universe u

/-- Bundled category object of subtractive BCK-algebras in universe `u`. -/
structure BCKCat.{v} : Type (v + 1) where
  /-- The underlying carrier type of a subtractive BCK-algebra. -/
  carrier : Type v
  /-- The subtractive BCK-algebra structure on `carrier`. -/
  [inst : SubtractiveBCKAlgebra carrier]

instance instCoeSortBCKCat : CoeSort BCKCat.{u} (Type u) :=
  ⟨BCKCat.carrier⟩

instance instSubtractiveBCKAlgebraBCKCat (A : BCKCat.{u}) : SubtractiveBCKAlgebra A :=
  A.inst

/-- Bundled category object of commutative subtractive BCK-algebras in universe `u`. -/
structure CommBCKCat.{v} : Type (v + 1) where
  /-- The underlying carrier type of a commutative BCK-algebra. -/
  carrier : Type v
  /-- The subtractive BCK-algebra structure on `carrier`. -/
  [inst : SubtractiveBCKAlgebra carrier]
  /-- Commutativity of the meet operation $x \wedge y = y \wedge x$. -/
  isComm : IsCommutative carrier

instance instCoeSortCommBCKCat : CoeSort CommBCKCat.{u} (Type u) :=
  ⟨CommBCKCat.carrier⟩

instance instSubtractiveBCKAlgebraCommBCKCat (A : CommBCKCat.{u}) : SubtractiveBCKAlgebra A :=
  A.inst

instance instCategoryBCKCat : Category BCKCat.{u} where
  Hom A B := BCKHom A B
  id A := BCKHom.id A
  comp f g := g.comp f
  id_comp _ := BCKHom.ext fun _ ↦ rfl
  comp_id _ := BCKHom.ext fun _ ↦ rfl
  assoc _ _ _ := BCKHom.ext fun _ ↦ rfl

instance instCategoryCommBCKCat : Category CommBCKCat.{u} where
  Hom A B := BCKHom A B
  id A := BCKHom.id A
  comp f g := g.comp f
  id_comp _ := BCKHom.ext fun _ ↦ rfl
  comp_id _ := BCKHom.ext fun _ ↦ rfl
  assoc _ _ _ := BCKHom.ext fun _ ↦ rfl

/-- The forgetful functor $\mathsf{U} : \mathbf{cBCK} \to \mathbf{BCK}$ forgetting
commutativity. -/
@[expose]
def commBCKForget : CommBCKCat.{u} ⥤ BCKCat.{u} where
  obj A := ⟨A.carrier⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
theorem commBCKForget_obj (A : CommBCKCat.{u}) :
    commBCKForget.obj A = ⟨A.carrier⟩ := rfl

@[simp]
theorem commBCKForget_map {A B : CommBCKCat.{u}} (f : A ⟶ B) :
    commBCKForget.map f = f := rfl

/-- The commutativization functor $(-)^{\mathrm{comm}} : \mathbf{BCK} \to \mathbf{cBCK}$
sending $\mathbf{A}$ to $\mathbf{A}/\mathrm{DI}(\mathbf{A})$. -/
@[expose]
def commutativizationFunctor : BCKCat.{u} ⥤ CommBCKCat.{u} where
  obj A := ⟨Commutativization A, isCommutative_commutativization A⟩
  map f := commutativizationMap f
  map_id A := commutativizationMap_id A
  map_comp f g := commutativizationMap_comp g f

@[simp]
theorem commutativizationFunctor_obj (A : BCKCat.{u}) :
    commutativizationFunctor.obj A = ⟨Commutativization A, isCommutative_commutativization A⟩ :=
  rfl

@[simp]
theorem commutativizationFunctor_map {A B : BCKCat.{u}} (f : A ⟶ B) :
    commutativizationFunctor.map f = commutativizationMap f := rfl

/-- The adjunction $(-)^{\mathrm{comm}} \dashv \mathsf{U}$ between commutativization and the
forgetful functor from commutative BCK-algebras to subtractive BCK-algebras. -/
@[expose]
def commutativizationAdjunction :
    commutativizationFunctor.{u} ⊣ commBCKForget.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ C ↦ commutativizationHomEquiv C.isComm
      homEquiv_naturality_left_symm := fun {_ A C} f g ↦
        (commutativizationHomEquiv C.isComm).symm_apply_eq.2
          ((commutativizationHomEquiv_natural_left C.isComm f
              ((commutativizationHomEquiv C.isComm).symm g)).trans
            (congrArg (fun h : BCKHom A C ↦ h.comp f)
              ((commutativizationHomEquiv C.isComm).apply_symm_apply g)))
      homEquiv_naturality_right := fun {_ C C'} f g ↦
        commutativizationHomEquiv_natural_right C.isComm C'.isComm g f }

@[simp]
theorem commutativizationAdjunction_homEquiv (A : BCKCat.{u}) (C : CommBCKCat.{u}) :
    commutativizationAdjunction.homEquiv A C = commutativizationHomEquiv C.isComm := by
  simp only [commutativizationAdjunction, Adjunction.mkOfHomEquiv_homEquiv]; rfl

instance instFullCommBCKForget : commBCKForget.{u}.Full where
  map_surjective f := ⟨f, rfl⟩

instance instFaithfulCommBCKForget : commBCKForget.{u}.Faithful where
  map_injective h := h

/-- The category $\mathbf{cBCK}$ of commutative BCK-algebras is a reflective subcategory of
$\mathbf{BCK}$ via the commutativization functor $(-)^{\mathrm{comm}}$. -/
instance instReflectiveCommBCKForget : Reflective commBCKForget.{u} where
  L := commutativizationFunctor.{u}
  adj := commutativizationAdjunction.{u}

/-- Main categorical theorem: the forgetful functor $\mathsf{U} : \mathbf{cBCK} \to
\mathbf{BCK}$ admits a reflective structure with left adjoint $(-)^{\mathrm{comm}}$. -/
theorem commBCK_isReflective : Nonempty (Reflective commBCKForget.{u}) :=
  ⟨inferInstance⟩

end Categories

end

end Papers.arxiv_2507_08976
