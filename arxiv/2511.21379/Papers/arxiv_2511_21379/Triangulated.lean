module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixia Zhang, Panyue Zhou, "Triangulated
   categories arising from n-fold matrix factorizations", arXiv:2511.21379,
   https://arxiv.org/abs/2511.21379, DOI: https://doi.org/10.1142/s0219498828500818. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Cat
public import Papers.arxiv_2511_21379.RightRotation
public import Papers.arxiv_2511_21379.RightTriangulated

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Triangulated Structure on the Homotopy Category of `n`-Fold Matrix Factorizations

This module formalizes binary-biproduct preservation for the suspension endofunctor, strict
category-automorphism properties of the suspension and its right-rotation inverse, and the
triangulated category structure on the homotopy category
$\mathrm{HFact}_{n}(\mathcal{A}, T, \omega)$ for even $n \ge 2$ when $T$ arises from an additive
autoequivalence or a strict category automorphism of $\mathcal{A}$, verified under standard Lean
axioms together with a curved Eisenbud matrix-factorization witness over $\mathbb{Q}[X]$.

## Main declarations

- `Papers.«arxiv-2511.21379».NFoldFactorization.instPreservesBinaryBiproductsSuspensionFunctor`,
  `instPreservesBinaryBiproductsHomotopySuspensionFunctor`, `suspensionFunctorMapBiprodIso`,
  `homotopySuspensionFunctorMapBiprodIso`: binary-biproduct preservation for $\Sigma$ on
  $\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$ and $\mathrm{HFact}_{n}(\mathcal{A}, T, \omega)$.
- `Papers.«arxiv-2511.21379».NFoldFactorization.obj_ext`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.hom_eq_eqToHom`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.suspensionCatIsoOfStrict`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.homotopySuspensionCatIsoOfStrict`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.catEquivOfIso`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.suspensionCatIso`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.homotopySuspensionCatIso`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.homotopySuspensionFunctor_comp_inv_eq_id`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.homotopyInvSuspensionFunctor_comp_eq_id`:
  strict category automorphisms induced by $\Sigma$ and its right-rotation inverse $\Sigma^{-1}$
  in `Cat`.
- `Papers.«arxiv-2511.21379».NFoldFactorization.homotopyHasShift`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.homotopyShiftFunctorAdditive`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.homotopyShiftFunctorOneIso`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.homotopyShiftFunctorNegOneIso`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.homotopyPretriangulated`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.mem_homotopyDistTriang_iff`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isTriangulated_nFoldHomotopyCategory`:
  the additive $\mathbb{Z}$-shift, pretriangulated structure, distinguished-triangle
  characterization, and triangulated structure on $\mathrm{HFact}_{n}(\mathcal{A}, T, \omega)$ for
  an additive autoequivalence $e : \mathcal{A} \simeq \mathcal{A}$.
- `Papers.«arxiv-2511.21379».NFoldFactorization.catAutoHasShift`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.catAutoShiftFunctorAdditive`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.catAutoPretriangulated`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isTriangulated_nFoldHomotopyCategory_of_catIso`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.exists_curved_eisenbud_triangulated_nontrivial`:
  strict-automorphism specialization and curved intended-domain Eisenbud witness over
  $\mathbb{Q}[X]$.

## Source correspondence

Formalizes Remark 3.2(3) (coproduct/biproduct preservation) and Corollary 3.8 (with Remark 3.9
context) of Yixia Zhang and Panyue Zhou, *Triangulated categories arising from $n$-fold matrix
factorizations* (`arXiv:2511.21379v1`, `ZZ1126.tex`, lines 444--454 and 1412--1421):

- Remark 3.2(3) (`ZZ1126.tex`, lines 444--454):
  `instPreservesBinaryBiproductsSuspensionFunctor`,
  `instPreservesBinaryBiproductsHomotopySuspensionFunctor`,
  `suspensionFunctorMapBiprodIso`, `homotopySuspensionFunctorMapBiprodIso`.
- Corollary 3.8 (`ZZ1126.tex`, lines 1412--1414):
  `homotopySuspensionCatIso`, `homotopySuspensionFunctor_comp_inv_eq_id`,
  `homotopyInvSuspensionFunctor_comp_eq_id`, `homotopyHasShift`, `homotopyPretriangulated`,
  `isTriangulated_nFoldHomotopyCategory`, `catAutoHasShift`, `catAutoPretriangulated`,
  `isTriangulated_nFoldHomotopyCategory_of_catIso`.
-/

public section

universe v u

namespace Papers.arxiv_2511_21379

open CategoryTheory Limits Pretriangulated
open scoped ZeroObject

namespace NFoldFactorization

/-! ### Binary-biproduct preservation for the suspension endofunctor -/

section BiproductPreservation

variable {A : Type u} [Category.{v} A] [Preadditive A]
  (T : A ⥤ A) [T.Additive] (ω : 𝟭 A ⟶ T) (n : ℕ) [NeZero n]
  (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)

/-- The suspension endofunctor on `NFoldFactorization T ω n` preserves binary biproducts. -/
instance instPreservesBinaryBiproductsSuspensionFunctor :
    PreservesBinaryBiproducts (suspensionFunctor T ω n hω hn) :=
  preservesBinaryBiproducts_of_preservesBiproducts (suspensionFunctor T ω n hω hn)

/-- The induced suspension endofunctor on `NFoldHomotopyCategory T ω n` preserves binary
biproducts. -/
instance instPreservesBinaryBiproductsHomotopySuspensionFunctor :
    PreservesBinaryBiproducts (homotopySuspensionFunctor T ω n hω hn) :=
  preservesBinaryBiproducts_of_preservesBiproducts (homotopySuspensionFunctor T ω n hω hn)

/-- The suspension endofunctor on `NFoldFactorization T ω n` preserves binary coproducts. -/
theorem preservesBinaryCoproducts_suspensionFunctor :
    PreservesColimitsOfShape (Discrete WalkingPair) (suspensionFunctor T ω n hω hn) :=
  preservesBinaryCoproducts_of_preservesBinaryBiproducts (suspensionFunctor T ω n hω hn)

/-- The induced suspension endofunctor on `NFoldHomotopyCategory T ω n` preserves binary
coproducts. -/
theorem preservesBinaryCoproducts_homotopySuspensionFunctor :
    PreservesColimitsOfShape (Discrete WalkingPair) (homotopySuspensionFunctor T ω n hω hn) :=
  preservesBinaryCoproducts_of_preservesBinaryBiproducts (homotopySuspensionFunctor T ω n hω hn)

/-- Canonical binary-biproduct comparison isomorphism
`Σ(X ⊞ Y) ≅ ΣX ⊞ ΣY` in `NFoldFactorization T ω n` when `A` has binary biproducts. -/
@[expose]
noncomputable def suspensionFunctorMapBiprodIso [HasBinaryBiproducts A]
    (X Y : NFoldFactorization T ω n) :
    (suspensionFunctor T ω n hω hn).obj (X ⊞ Y) ≅
      (suspensionFunctor T ω n hω hn).obj X ⊞ (suspensionFunctor T ω n hω hn).obj Y :=
  (suspensionFunctor T ω n hω hn).mapBiprod X Y

/-- The forward morphism of `suspensionFunctorMapBiprodIso` is `Functor.biprodComparison`. -/
@[simp]
theorem suspensionFunctorMapBiprodIso_hom [HasBinaryBiproducts A]
    (X Y : NFoldFactorization T ω n) :
    (suspensionFunctorMapBiprodIso T ω n hω hn X Y).hom =
      Functor.biprodComparison (suspensionFunctor T ω n hω hn) X Y :=
  rfl

/-- The inverse morphism of `suspensionFunctorMapBiprodIso` is `Functor.biprodComparison'`. -/
@[simp]
theorem suspensionFunctorMapBiprodIso_inv [HasBinaryBiproducts A]
    (X Y : NFoldFactorization T ω n) :
    (suspensionFunctorMapBiprodIso T ω n hω hn X Y).inv =
      Functor.biprodComparison' (suspensionFunctor T ω n hω hn) X Y :=
  rfl

/-- Canonical binary-biproduct comparison isomorphism
`Σ(U ⊞ V) ≅ ΣU ⊞ ΣV` in `NFoldHomotopyCategory T ω n` when `A` has binary biproducts. -/
@[expose]
noncomputable def homotopySuspensionFunctorMapBiprodIso [HasBinaryBiproducts A]
    (U V : NFoldHomotopyCategory T ω n) :
    (homotopySuspensionFunctor T ω n hω hn).obj (U ⊞ V) ≅
      (homotopySuspensionFunctor T ω n hω hn).obj U ⊞
        (homotopySuspensionFunctor T ω n hω hn).obj V :=
  (homotopySuspensionFunctor T ω n hω hn).mapBiprod U V

/-- The forward morphism of `homotopySuspensionFunctorMapBiprodIso` is
`Functor.biprodComparison`. -/
@[simp]
theorem homotopySuspensionFunctorMapBiprodIso_hom [HasBinaryBiproducts A]
    (U V : NFoldHomotopyCategory T ω n) :
    (homotopySuspensionFunctorMapBiprodIso T ω n hω hn U V).hom =
      Functor.biprodComparison (homotopySuspensionFunctor T ω n hω hn) U V :=
  rfl

/-- The inverse morphism of `homotopySuspensionFunctorMapBiprodIso` is
`Functor.biprodComparison'`. -/
@[simp]
theorem homotopySuspensionFunctorMapBiprodIso_inv [HasBinaryBiproducts A]
    (U V : NFoldHomotopyCategory T ω n) :
    (homotopySuspensionFunctorMapBiprodIso T ω n hω hn U V).inv =
      Functor.biprodComparison' (homotopySuspensionFunctor T ω n hω hn) U V :=
  rfl

end BiproductPreservation

/-! ### Specialization to strict category automorphisms (`Cat.of A ≅ Cat.of A`) -/

section CatAutomorphism

section ObjExt

variable {A : Type u} [Category.{v} A] {T : A ⥤ A} {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]

/-- Two `n`-fold `(A, T)`-factorizations of `ω` are equal when their component object families
coincide and their component differentials agree along `eqToHom`. -/
theorem obj_ext {U V : NFoldFactorization T ω n} (hobj : U.obj = V.obj)
    (hd : ∀ j : Fin n, U.d j = eqToHom (congrFun hobj j) ≫ V.d j ≫ eqToHom (by rw [hobj])) :
    U = V := by
  cases U; cases V; dsimp only at hobj hd; subst hobj; congr; funext j; simpa using hd j

/-- Any morphism `φ : U ⟶ V` between equal `n`-fold factorizations whose components are `eqToHom`
along the underlying object equality equals `eqToHom hUV`. -/
theorem hom_eq_eqToHom {U V : NFoldFactorization T ω n} (hUV : U = V) (φ : U ⟶ V)
    (hφ : ∀ j : Fin n, φ.f j = eqToHom (congrArg (fun W ↦ W.obj j) hUV)) : φ = eqToHom hUV := by
  subst hUV; ext j; simpa using hφ j

end ObjExt

section StrictEquivalence

variable {A : Type u} [Category.{v} A] [Preadditive A]
  (e : A ≌ A) [e.functor.Additive] (ω : 𝟭 A ⟶ e.functor) {n : ℕ} [NeZero n]

omit [Preadditive A] [e.functor.Additive] in
private lemma nextMap_eqToHom_of_eq {T : A ⥤ A} {X Y : Fin n → A} (hXY : X = Y) (j : Fin n) :
    nextMap T (fun i ↦ eqToHom (congrFun hXY i)) j =
      eqToHom (congrArg (fun Z ↦ nextObj T Z j) hXY) := by
  subst hXY; simp [nextMap_id]

omit [Preadditive A] [e.functor.Additive] in
private lemma unitCompIso_hom_eq_eqToHom_of_strict
    (h₁ : ∀ Z : A, e.inverse.obj (e.functor.obj Z) = Z)
    (h₃ : ∀ Z : A, e.unitIso.hom.app Z = eqToHom (h₁ Z).symm)
    (X : Fin n → A) (hX : invSuspensionObjFamily e (nextObj e.functor X) = X) (j : Fin n) :
    (unitCompIso e X j).hom = eqToHom (congrFun hX j).symm := by
  by_cases hj : j.val = 0
  · obtain rfl : j = 0 := Fin.ext hj
    rw [unitCompIso_hom_zero e]
    change e.unitIso.hom.app (X 0) ≫ _ = _
    rw [h₃ (X 0), eqToHom_trans]
  · rw [unitCompIso_hom_of_pos e X (Nat.pos_of_ne_zero hj)]

omit [Preadditive A] [e.functor.Additive] in
private lemma counitCompIso_hom_eq_eqToHom_of_strict
    (h₂ : ∀ Z : A, e.functor.obj (e.inverse.obj Z) = Z)
    (h₄ : ∀ Z : A, e.counitIso.hom.app Z = eqToHom (h₂ Z))
    (X : Fin n → A) (hX : nextObj e.functor (invSuspensionObjFamily e X) = X) (j : Fin n) :
    (counitCompIso e X j).hom = eqToHom (congrFun hX j) := by
  by_cases hlt : j.val + 1 < n
  · rw [counitCompIso_hom_of_lt e X hlt]
  · rw [counitCompIso_hom_of_not_lt e X hlt]
    change _ ≫ e.counitIso.hom.app (X (lastIdx n)) ≫ _ = _
    rw [h₄ (X (lastIdx n)), eqToHom_trans_assoc, eqToHom_trans]

/-- When an additive autoequivalence `e : A ≌ A` is strict on objects and unit, `invSuspensionObj`
is a strict left inverse to `suspensionObj` on objects. -/
theorem invSuspensionObj_suspensionObj_of_strict
    (h₁ : ∀ Z : A, e.inverse.obj (e.functor.obj Z) = Z)
    (h₃ : ∀ Z : A, e.unitIso.hom.app Z = eqToHom (h₁ Z).symm)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization e.functor ω n) :
    invSuspensionObj e ω hω hn (suspensionObj hω hn X) = X := by
  have hobj : invSuspensionObjFamily e (nextObj e.functor X.obj) = X.obj := by
    funext j; by_cases hj : j.val = 0
    · obtain rfl : j = 0 := Fin.ext hj
      rw [invSuspensionObjFamily_zero, nextObj_last_fin]; exact h₁ (X.obj 0)
    · rw [invSuspensionObjFamily_of_pos e _ (Nat.pos_of_ne_zero hj)]
      exact nextObj_pred_eq j (Nat.pos_of_ne_zero hj)
  refine obj_ext hobj (fun j ↦ ?_)
  have hcomm := unitCompIso_comm_d e hn X.obj X.d j
  rw [unitCompIso_hom_eq_eqToHom_of_strict e h₁ h₃ X.obj hobj j,
    funext (unitCompIso_hom_eq_eqToHom_of_strict e h₁ h₃ X.obj hobj),
    nextMap_eqToHom_of_eq hobj.symm j] at hcomm
  have h1 := congrArg (eqToHom (congrFun hobj j) ≫ ·) hcomm.symm
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h1; exact h1

/-- When an additive autoequivalence `e : A ≌ A` is strict on objects and counit, `suspensionObj`
is a strict left inverse to `invSuspensionObj` on objects. -/
theorem suspensionObj_invSuspensionObj_of_strict
    (h₂ : ∀ Z : A, e.functor.obj (e.inverse.obj Z) = Z)
    (h₄ : ∀ Z : A, e.counitIso.hom.app Z = eqToHom (h₂ Z))
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization e.functor ω n) :
    suspensionObj hω hn (invSuspensionObj e ω hω hn X) = X := by
  have hobj : nextObj e.functor (invSuspensionObjFamily e X.obj) = X.obj := by
    funext j; by_cases hlt : j.val + 1 < n
    · exact nextObj_invSuspensionObjFamily_of_lt e X.obj hlt
    · rw [nextObj_invSuspensionObjFamily_of_not_lt e X.obj hlt]
      have hjlast : lastIdx n = j := Fin.ext (by have := j.isLt; change n - 1 = j.val; omega)
      exact (h₂ (X.obj (lastIdx n))).trans (congrArg X.obj hjlast)
  refine obj_ext hobj (fun j ↦ ?_)
  have hcomm := counitCompIso_comm_d e hn X.obj X.d j
  rw [counitCompIso_hom_eq_eqToHom_of_strict e h₂ h₄ X.obj hobj j,
    funext (counitCompIso_hom_eq_eqToHom_of_strict e h₂ h₄ X.obj hobj),
    nextMap_eqToHom_of_eq hobj j] at hcomm
  have h1 := congrArg (· ≫ eqToHom (congrArg (fun Z ↦ nextObj e.functor Z j) hobj).symm) hcomm
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h1; exact h1

/-- When `e : A ≌ A` is strict on objects and unit, the unit of `suspensionEquivalence` at `X`
is `eqToHom` along `invSuspensionObj_suspensionObj_of_strict`. -/
theorem unitIso_hom_app_of_strict
    (h₁ : ∀ Z : A, e.inverse.obj (e.functor.obj Z) = Z)
    (h₃ : ∀ Z : A, e.unitIso.hom.app Z = eqToHom (h₁ Z).symm)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization e.functor ω n) :
    (suspensionEquivalence e ω n hω hn).unitIso.hom.app X =
      eqToHom (invSuspensionObj_suspensionObj_of_strict e ω h₁ h₃ hω hn X).symm :=
  hom_eq_eqToHom (invSuspensionObj_suspensionObj_of_strict e ω h₁ h₃ hω hn X).symm _
    (unitCompIso_hom_eq_eqToHom_of_strict e h₁ h₃ X.obj
      (congrArg NFoldFactorization.obj
        (invSuspensionObj_suspensionObj_of_strict e ω h₁ h₃ hω hn X)))

/-- When `e : A ≌ A` is strict on objects and counit, the counit of `suspensionEquivalence` at `X`
is `eqToHom` along `suspensionObj_invSuspensionObj_of_strict`. -/
theorem counitIso_hom_app_of_strict
    (h₂ : ∀ Z : A, e.functor.obj (e.inverse.obj Z) = Z)
    (h₄ : ∀ Z : A, e.counitIso.hom.app Z = eqToHom (h₂ Z))
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization e.functor ω n) :
    (suspensionEquivalence e ω n hω hn).counitIso.hom.app X =
      eqToHom (suspensionObj_invSuspensionObj_of_strict e ω h₂ h₄ hω hn X) :=
  hom_eq_eqToHom (suspensionObj_invSuspensionObj_of_strict e ω h₂ h₄ hω hn X) _
    (counitCompIso_hom_eq_eqToHom_of_strict e h₂ h₄ X.obj
      (congrArg NFoldFactorization.obj
        (suspensionObj_invSuspensionObj_of_strict e ω h₂ h₄ hω hn X)))

/-- When `e : A ≌ A` is strict on objects and unit, `homotopyInvSuspensionFunctor` is a strict
left inverse to `homotopySuspensionFunctor` on objects of `NFoldHomotopyCategory`. -/
theorem homotopyInvSuspensionObj_suspensionObj_of_strict
    (h₁ : ∀ Z : A, e.inverse.obj (e.functor.obj Z) = Z)
    (h₃ : ∀ Z : A, e.unitIso.hom.app Z = eqToHom (h₁ Z).symm)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)
    (U : NFoldHomotopyCategory e.functor ω n) :
    (homotopyInvSuspensionFunctor e ω n hω hn).obj
        ((homotopySuspensionFunctor e.functor ω n hω hn).obj U) = U := by
  let X : NFoldFactorization e.functor ω n := U.as
  have hU : U = (homotopyQuotientFunctor e.functor ω n).obj X := rfl
  rw [hU, homotopySuspensionFunctor_obj, homotopyInvSuspensionFunctor_obj,
    invSuspensionObj_suspensionObj_of_strict e ω h₁ h₃ hω hn X]

/-- When `e : A ≌ A` is strict on objects and counit, `homotopySuspensionFunctor` is a strict
left inverse to `homotopyInvSuspensionFunctor` on objects of `NFoldHomotopyCategory`. -/
theorem homotopySuspensionObj_invSuspensionObj_of_strict
    (h₂ : ∀ Z : A, e.functor.obj (e.inverse.obj Z) = Z)
    (h₄ : ∀ Z : A, e.counitIso.hom.app Z = eqToHom (h₂ Z))
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)
    (U : NFoldHomotopyCategory e.functor ω n) :
    (homotopySuspensionFunctor e.functor ω n hω hn).obj
        ((homotopyInvSuspensionFunctor e ω n hω hn).obj U) = U := by
  let X : NFoldFactorization e.functor ω n := U.as
  have hU : U = (homotopyQuotientFunctor e.functor ω n).obj X := rfl
  rw [hU, homotopyInvSuspensionFunctor_obj, homotopySuspensionFunctor_obj,
    suspensionObj_invSuspensionObj_of_strict e ω h₂ h₄ hω hn X]

/-- When `e : A ≌ A` is strict on objects and unit, the unit of `homotopySuspensionEquivalence`
at `U` is `eqToHom` along `homotopyInvSuspensionObj_suspensionObj_of_strict`. -/
theorem homotopyUnitIso_hom_app_of_strict
    (h₁ : ∀ Z : A, e.inverse.obj (e.functor.obj Z) = Z)
    (h₃ : ∀ Z : A, e.unitIso.hom.app Z = eqToHom (h₁ Z).symm)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)
    (U : NFoldHomotopyCategory e.functor ω n) :
    (homotopySuspensionEquivalence e ω n hω hn).unitIso.hom.app U =
      eqToHom (homotopyInvSuspensionObj_suspensionObj_of_strict e ω h₁ h₃ hω hn U).symm := by
  let X : NFoldFactorization e.functor ω n := U.as
  have h1 := homotopyIdIsoSuspensionCompInvSuspension_hom_app e ω hω hn X
  have hu : ((idIsoSuspensionCompInvSuspension e ω n hω hn).hom.app X :
      X ⟶ invSuspensionObj e ω hω hn (suspensionObj hω hn X)) =
      eqToHom (invSuspensionObj_suspensionObj_of_strict e ω h₁ h₃ hω hn X).symm :=
    unitIso_hom_app_of_strict e ω h₁ h₃ hω hn X
  exact h1.trans ((congrArg (fun g : X ⟶ invSuspensionObj e ω hω hn (suspensionObj hω hn X) ↦
    (homotopyQuotientFunctor e.functor ω n).map g ≫ _) hu).trans
    ((congrArg (· ≫ _) (eqToHom_map (homotopyQuotientFunctor e.functor ω n) _)).trans
      (eqToHom_trans _ _)))

/-- When `e : A ≌ A` is strict on objects and counit, the counit of
`homotopySuspensionEquivalence` at `U` is `eqToHom` along
`homotopySuspensionObj_invSuspensionObj_of_strict`. -/
theorem homotopyCounitIso_hom_app_of_strict
    (h₂ : ∀ Z : A, e.functor.obj (e.inverse.obj Z) = Z)
    (h₄ : ∀ Z : A, e.counitIso.hom.app Z = eqToHom (h₂ Z))
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)
    (U : NFoldHomotopyCategory e.functor ω n) :
    (homotopySuspensionEquivalence e ω n hω hn).counitIso.hom.app U =
      eqToHom (homotopySuspensionObj_invSuspensionObj_of_strict e ω h₂ h₄ hω hn U) := by
  let X : NFoldFactorization e.functor ω n := U.as
  have h1 := homotopyInvSuspensionCompSuspensionIso_hom_app e ω hω hn X
  have hc : ((invSuspensionCompSuspensionIso e ω n hω hn).hom.app X :
      suspensionObj hω hn (invSuspensionObj e ω hω hn X) ⟶ X) =
      eqToHom (suspensionObj_invSuspensionObj_of_strict e ω h₂ h₄ hω hn X) :=
    counitIso_hom_app_of_strict e ω h₂ h₄ hω hn X
  exact h1.trans ((congrArg (fun g : suspensionObj hω hn (invSuspensionObj e ω hω hn X) ⟶ X ↦
    _ ≫ (homotopyQuotientFunctor e.functor ω n).map g) hc).trans
    ((congrArg (_ ≫ ·) (eqToHom_map (homotopyQuotientFunctor e.functor ω n) _)).trans
      (eqToHom_trans _ _)))

variable (n) in
/-- Upgrade `suspensionEquivalence` to an isomorphism in `Cat` when `e : A ≌ A` is strict. -/
@[expose]
def suspensionCatIsoOfStrict
    (h₁ : ∀ Z : A, e.inverse.obj (e.functor.obj Z) = Z)
    (h₂ : ∀ Z : A, e.functor.obj (e.inverse.obj Z) = Z)
    (h₃ : ∀ Z : A, e.unitIso.hom.app Z = eqToHom (h₁ Z).symm)
    (h₄ : ∀ Z : A, e.counitIso.hom.app Z = eqToHom (h₂ Z))
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n) :
    Cat.of (NFoldFactorization e.functor ω n) ≅ Cat.of (NFoldFactorization e.functor ω n) :=
  Cat.isoOfEquiv (C := Cat.of (NFoldFactorization e.functor ω n))
    (D := Cat.of (NFoldFactorization e.functor ω n)) (suspensionEquivalence e ω n hω hn)
    (invSuspensionObj_suspensionObj_of_strict e ω h₁ h₃ hω hn)
    (suspensionObj_invSuspensionObj_of_strict e ω h₂ h₄ hω hn)
    (unitIso_hom_app_of_strict e ω h₁ h₃ hω hn) (counitIso_hom_app_of_strict e ω h₂ h₄ hω hn)

variable (n) in
/-- Upgrade `homotopySuspensionEquivalence` to an isomorphism in `Cat` when `e : A ≌ A` is
strict. -/
@[expose]
noncomputable def homotopySuspensionCatIsoOfStrict
    (h₁ : ∀ Z : A, e.inverse.obj (e.functor.obj Z) = Z)
    (h₂ : ∀ Z : A, e.functor.obj (e.inverse.obj Z) = Z)
    (h₃ : ∀ Z : A, e.unitIso.hom.app Z = eqToHom (h₁ Z).symm)
    (h₄ : ∀ Z : A, e.counitIso.hom.app Z = eqToHom (h₂ Z))
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n) :
    Cat.of (NFoldHomotopyCategory e.functor ω n) ≅
      Cat.of (NFoldHomotopyCategory e.functor ω n) :=
  Cat.isoOfEquiv (C := Cat.of (NFoldHomotopyCategory e.functor ω n))
    (D := Cat.of (NFoldHomotopyCategory e.functor ω n))
    (homotopySuspensionEquivalence e ω n hω hn)
    (homotopyInvSuspensionObj_suspensionObj_of_strict e ω h₁ h₃ hω hn)
    (homotopySuspensionObj_invSuspensionObj_of_strict e ω h₂ h₄ hω hn)
    (homotopyUnitIso_hom_app_of_strict e ω h₁ h₃ hω hn)
    (homotopyCounitIso_hom_app_of_strict e ω h₂ h₄ hω hn)

variable (n) in
/-- When `e : A ≌ A` is strict, `suspensionFunctor ⋙ invSuspensionFunctor` equals the identity
endofunctor on `NFoldFactorization e.functor ω n`. -/
theorem suspensionFunctor_comp_inv_eq_id_of_strict
    (h₁ : ∀ Z : A, e.inverse.obj (e.functor.obj Z) = Z)
    (h₂ : ∀ Z : A, e.functor.obj (e.inverse.obj Z) = Z)
    (h₃ : ∀ Z : A, e.unitIso.hom.app Z = eqToHom (h₁ Z).symm)
    (h₄ : ∀ Z : A, e.counitIso.hom.app Z = eqToHom (h₂ Z))
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n) :
    suspensionFunctor e.functor ω n hω hn ⋙ invSuspensionFunctor e ω n hω hn =
      𝟭 (NFoldFactorization e.functor ω n) :=
  congrArg Cat.Hom.toFunctor (suspensionCatIsoOfStrict e ω n h₁ h₂ h₃ h₄ hω hn).hom_inv_id

variable (n) in
/-- When `e : A ≌ A` is strict, `invSuspensionFunctor ⋙ suspensionFunctor` equals the identity
endofunctor on `NFoldFactorization e.functor ω n`. -/
theorem invSuspensionFunctor_comp_eq_id_of_strict
    (h₁ : ∀ Z : A, e.inverse.obj (e.functor.obj Z) = Z)
    (h₂ : ∀ Z : A, e.functor.obj (e.inverse.obj Z) = Z)
    (h₃ : ∀ Z : A, e.unitIso.hom.app Z = eqToHom (h₁ Z).symm)
    (h₄ : ∀ Z : A, e.counitIso.hom.app Z = eqToHom (h₂ Z))
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n) :
    invSuspensionFunctor e ω n hω hn ⋙ suspensionFunctor e.functor ω n hω hn =
      𝟭 (NFoldFactorization e.functor ω n) :=
  congrArg Cat.Hom.toFunctor (suspensionCatIsoOfStrict e ω n h₁ h₂ h₃ h₄ hω hn).inv_hom_id

variable (n) in
/-- When `e : A ≌ A` is strict, `homotopySuspensionFunctor ⋙ homotopyInvSuspensionFunctor` equals
the identity endofunctor on `NFoldHomotopyCategory e.functor ω n`. -/
theorem homotopySuspensionFunctor_comp_inv_eq_id_of_strict
    (h₁ : ∀ Z : A, e.inverse.obj (e.functor.obj Z) = Z)
    (h₂ : ∀ Z : A, e.functor.obj (e.inverse.obj Z) = Z)
    (h₃ : ∀ Z : A, e.unitIso.hom.app Z = eqToHom (h₁ Z).symm)
    (h₄ : ∀ Z : A, e.counitIso.hom.app Z = eqToHom (h₂ Z))
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n) :
    homotopySuspensionFunctor e.functor ω n hω hn ⋙ homotopyInvSuspensionFunctor e ω n hω hn =
      𝟭 (NFoldHomotopyCategory e.functor ω n) :=
  congrArg Cat.Hom.toFunctor
    (homotopySuspensionCatIsoOfStrict e ω n h₁ h₂ h₃ h₄ hω hn).hom_inv_id

variable (n) in
/-- When `e : A ≌ A` is strict, `homotopyInvSuspensionFunctor ⋙ homotopySuspensionFunctor` equals
the identity endofunctor on `NFoldHomotopyCategory e.functor ω n`. -/
theorem homotopyInvSuspensionFunctor_comp_eq_id_of_strict
    (h₁ : ∀ Z : A, e.inverse.obj (e.functor.obj Z) = Z)
    (h₂ : ∀ Z : A, e.functor.obj (e.inverse.obj Z) = Z)
    (h₃ : ∀ Z : A, e.unitIso.hom.app Z = eqToHom (h₁ Z).symm)
    (h₄ : ∀ Z : A, e.counitIso.hom.app Z = eqToHom (h₂ Z))
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n) :
    homotopyInvSuspensionFunctor e ω n hω hn ⋙ homotopySuspensionFunctor e.functor ω n hω hn =
      𝟭 (NFoldHomotopyCategory e.functor ω n) :=
  congrArg Cat.Hom.toFunctor
    (homotopySuspensionCatIsoOfStrict e ω n h₁ h₂ h₃ h₄ hω hn).inv_hom_id

end StrictEquivalence

section CatIsoSpecialization

section CatEquivDef

variable {A : Type u} [Category.{v} A] (γ : Cat.of A ≅ Cat.of A)

/-- The underlying autoequivalence `A ≌ A` induced by a strict category automorphism
`γ : Cat.of A ≅ Cat.of A`, typed directly on `A`. -/
@[expose]
def catEquivOfIso : A ≌ A where
  functor := γ.hom.toFunctor
  inverse := γ.inv.toFunctor
  unitIso := eqToIso (congrArg Cat.Hom.toFunctor γ.hom_inv_id).symm
  counitIso := eqToIso (congrArg Cat.Hom.toFunctor γ.inv_hom_id)
  functor_unitIso_comp Z := by simp [eqToHom_map]

/-- Forward functor of `catEquivOfIso γ`. -/
@[simp] theorem catEquivOfIso_functor : (catEquivOfIso γ).functor = γ.hom.toFunctor := rfl

/-- Inverse functor of `catEquivOfIso γ`. -/
@[simp] theorem catEquivOfIso_inverse : (catEquivOfIso γ).inverse = γ.inv.toFunctor := rfl

/-- Strict left-inverse object identity `(catEquivOfIso γ).inverse.obj (functor.obj Z) = Z`. -/
theorem catEquivOfIso_inv_functor_obj (Z : A) :
    (catEquivOfIso γ).inverse.obj ((catEquivOfIso γ).functor.obj Z) = Z :=
  congrArg (fun F : A ⥤ A ↦ F.obj Z) (congrArg Cat.Hom.toFunctor γ.hom_inv_id)

/-- Strict right-inverse object identity `(catEquivOfIso γ).functor.obj (inverse.obj Z) = Z`. -/
theorem catEquivOfIso_functor_inv_obj (Z : A) :
    (catEquivOfIso γ).functor.obj ((catEquivOfIso γ).inverse.obj Z) = Z :=
  congrArg (fun F : A ⥤ A ↦ F.obj Z) (congrArg Cat.Hom.toFunctor γ.inv_hom_id)

/-- Unit component of `catEquivOfIso γ` as an `eqToHom`. -/
theorem catEquivOfIso_unitIso_hom_app (Z : A) :
    (catEquivOfIso γ).unitIso.hom.app Z = eqToHom (catEquivOfIso_inv_functor_obj γ Z).symm :=
  eqToHom_app (congrArg Cat.Hom.toFunctor γ.hom_inv_id).symm Z

/-- Counit component of `catEquivOfIso γ` as an `eqToHom`. -/
theorem catEquivOfIso_counitIso_hom_app (Z : A) :
    (catEquivOfIso γ).counitIso.hom.app Z = eqToHom (catEquivOfIso_functor_inv_obj γ Z) :=
  eqToHom_app (congrArg Cat.Hom.toFunctor γ.inv_hom_id) Z

end CatEquivDef

variable {A : Type u} [Category.{v} A] [Preadditive A]
  (γ : Cat.of A ≅ Cat.of A) [Functor.Additive (C := A) (D := A) γ.hom.toFunctor]

/-- Additivity of `(catEquivOfIso γ).functor` inherited from `γ.hom.toFunctor`. -/
instance instAdditiveCatEquivOfIsoFunctor : (catEquivOfIso γ).functor.Additive :=
  ‹Functor.Additive (C := A) (D := A) γ.hom.toFunctor›

variable (ω : 𝟭 A ⟶ (catEquivOfIso γ).functor) {n : ℕ} [NeZero n]

/-- When `T` comes from `γ : Cat.of A ≅ Cat.of A`, `invSuspensionObj` after `suspensionObj`
returns `X` strictly. -/
theorem invSuspensionObj_suspensionObj_catIso
    (hω : ∀ Z : A, ω.app (γ.hom.toFunctor.obj Z) = γ.hom.toFunctor.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization (catEquivOfIso γ).functor ω n) :
    invSuspensionObj (catEquivOfIso γ) ω hω hn (suspensionObj hω hn X) = X :=
  invSuspensionObj_suspensionObj_of_strict (catEquivOfIso γ) ω
    (catEquivOfIso_inv_functor_obj γ) (catEquivOfIso_unitIso_hom_app γ) hω hn X

/-- When `T` comes from `γ : Cat.of A ≅ Cat.of A`, `suspensionObj` after `invSuspensionObj`
returns `X` strictly. -/
theorem suspensionObj_invSuspensionObj_catIso
    (hω : ∀ Z : A, ω.app (γ.hom.toFunctor.obj Z) = γ.hom.toFunctor.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization (catEquivOfIso γ).functor ω n) :
    suspensionObj hω hn (invSuspensionObj (catEquivOfIso γ) ω hω hn X) = X :=
  suspensionObj_invSuspensionObj_of_strict (catEquivOfIso γ) ω
    (catEquivOfIso_functor_inv_obj γ) (catEquivOfIso_counitIso_hom_app γ) hω hn X

variable (n) in
/-- For a strict category automorphism `γ : Cat.of A ≅ Cat.of A` and even `n`, the suspension
endofunctor `Σ` and its right-rotation inverse `Σ⁻¹` assemble into a strict category automorphism
of `NFoldFactorization (catEquivOfIso γ).functor ω n` in `Cat`. -/
@[expose]
def suspensionCatIso
    (hω : ∀ Z : A, ω.app (γ.hom.toFunctor.obj Z) = γ.hom.toFunctor.map (ω.app Z)) (hn : Even n) :
    Cat.of (NFoldFactorization (catEquivOfIso γ).functor ω n) ≅
      Cat.of (NFoldFactorization (catEquivOfIso γ).functor ω n) :=
  suspensionCatIsoOfStrict (catEquivOfIso γ) ω n
    (catEquivOfIso_inv_functor_obj γ) (catEquivOfIso_functor_inv_obj γ)
    (catEquivOfIso_unitIso_hom_app γ) (catEquivOfIso_counitIso_hom_app γ) hω hn

variable (n) in
/-- Forward functor of `suspensionCatIso` is `suspensionFunctor`. -/
@[simp]
theorem suspensionCatIso_hom_toFunctor
    (hω : ∀ Z : A, ω.app (γ.hom.toFunctor.obj Z) = γ.hom.toFunctor.map (ω.app Z)) (hn : Even n) :
    (suspensionCatIso γ ω n hω hn).hom.toFunctor =
      suspensionFunctor (catEquivOfIso γ).functor ω n hω hn :=
  rfl

variable (n) in
/-- Inverse functor of `suspensionCatIso` is the right-rotation `invSuspensionFunctor`. -/
@[simp]
theorem suspensionCatIso_inv_toFunctor
    (hω : ∀ Z : A, ω.app (γ.hom.toFunctor.obj Z) = γ.hom.toFunctor.map (ω.app Z)) (hn : Even n) :
    (suspensionCatIso γ ω n hω hn).inv.toFunctor =
      invSuspensionFunctor (catEquivOfIso γ) ω n hω hn :=
  rfl

variable (n) in
/-- When `T` comes from `γ : Cat.of A ≅ Cat.of A`, `Σ ⋙ Σ⁻¹ = 𝟭` strictly on
`NFoldFactorization (catEquivOfIso γ).functor ω n`. -/
theorem suspensionFunctor_comp_inv_eq_id
    (hω : ∀ Z : A, ω.app (γ.hom.toFunctor.obj Z) = γ.hom.toFunctor.map (ω.app Z)) (hn : Even n) :
    suspensionFunctor (catEquivOfIso γ).functor ω n hω hn ⋙
        invSuspensionFunctor (catEquivOfIso γ) ω n hω hn =
      𝟭 (NFoldFactorization (catEquivOfIso γ).functor ω n) :=
  suspensionFunctor_comp_inv_eq_id_of_strict (catEquivOfIso γ) ω n
    (catEquivOfIso_inv_functor_obj γ) (catEquivOfIso_functor_inv_obj γ)
    (catEquivOfIso_unitIso_hom_app γ) (catEquivOfIso_counitIso_hom_app γ) hω hn

variable (n) in
/-- When `T` comes from `γ : Cat.of A ≅ Cat.of A`, `Σ⁻¹ ⋙ Σ = 𝟭` strictly on
`NFoldFactorization (catEquivOfIso γ).functor ω n`. -/
theorem invSuspensionFunctor_comp_eq_id
    (hω : ∀ Z : A, ω.app (γ.hom.toFunctor.obj Z) = γ.hom.toFunctor.map (ω.app Z)) (hn : Even n) :
    invSuspensionFunctor (catEquivOfIso γ) ω n hω hn ⋙
        suspensionFunctor (catEquivOfIso γ).functor ω n hω hn =
      𝟭 (NFoldFactorization (catEquivOfIso γ).functor ω n) :=
  invSuspensionFunctor_comp_eq_id_of_strict (catEquivOfIso γ) ω n
    (catEquivOfIso_inv_functor_obj γ) (catEquivOfIso_functor_inv_obj γ)
    (catEquivOfIso_unitIso_hom_app γ) (catEquivOfIso_counitIso_hom_app γ) hω hn

variable (n) in
/-- For a strict category automorphism `γ : Cat.of A ≅ Cat.of A` and even `n`, the induced
homotopy suspension endofunctor `Σ` and its right-rotation inverse `Σ⁻¹` assemble into a strict
category automorphism of `NFoldHomotopyCategory (catEquivOfIso γ).functor ω n` in `Cat`. -/
@[expose]
noncomputable def homotopySuspensionCatIso
    (hω : ∀ Z : A, ω.app (γ.hom.toFunctor.obj Z) = γ.hom.toFunctor.map (ω.app Z)) (hn : Even n) :
    Cat.of (NFoldHomotopyCategory (catEquivOfIso γ).functor ω n) ≅
      Cat.of (NFoldHomotopyCategory (catEquivOfIso γ).functor ω n) :=
  homotopySuspensionCatIsoOfStrict (catEquivOfIso γ) ω n
    (catEquivOfIso_inv_functor_obj γ) (catEquivOfIso_functor_inv_obj γ)
    (catEquivOfIso_unitIso_hom_app γ) (catEquivOfIso_counitIso_hom_app γ) hω hn

variable (n) in
/-- Forward functor of `homotopySuspensionCatIso` is `homotopySuspensionFunctor`. -/
@[simp]
theorem homotopySuspensionCatIso_hom_toFunctor
    (hω : ∀ Z : A, ω.app (γ.hom.toFunctor.obj Z) = γ.hom.toFunctor.map (ω.app Z)) (hn : Even n) :
    (homotopySuspensionCatIso γ ω n hω hn).hom.toFunctor =
      homotopySuspensionFunctor (catEquivOfIso γ).functor ω n hω hn :=
  rfl

variable (n) in
/-- Inverse functor of `homotopySuspensionCatIso` is `homotopyInvSuspensionFunctor`. -/
@[simp]
theorem homotopySuspensionCatIso_inv_toFunctor
    (hω : ∀ Z : A, ω.app (γ.hom.toFunctor.obj Z) = γ.hom.toFunctor.map (ω.app Z)) (hn : Even n) :
    (homotopySuspensionCatIso γ ω n hω hn).inv.toFunctor =
      homotopyInvSuspensionFunctor (catEquivOfIso γ) ω n hω hn :=
  rfl

variable (n) in
/-- When `T` comes from `γ : Cat.of A ≅ Cat.of A`,
`homotopySuspensionFunctor ⋙ homotopyInvSuspensionFunctor = 𝟭` strictly on
`NFoldHomotopyCategory (catEquivOfIso γ).functor ω n`. -/
theorem homotopySuspensionFunctor_comp_inv_eq_id
    (hω : ∀ Z : A, ω.app (γ.hom.toFunctor.obj Z) = γ.hom.toFunctor.map (ω.app Z)) (hn : Even n) :
    homotopySuspensionFunctor (catEquivOfIso γ).functor ω n hω hn ⋙
        homotopyInvSuspensionFunctor (catEquivOfIso γ) ω n hω hn =
      𝟭 (NFoldHomotopyCategory (catEquivOfIso γ).functor ω n) :=
  homotopySuspensionFunctor_comp_inv_eq_id_of_strict (catEquivOfIso γ) ω n
    (catEquivOfIso_inv_functor_obj γ) (catEquivOfIso_functor_inv_obj γ)
    (catEquivOfIso_unitIso_hom_app γ) (catEquivOfIso_counitIso_hom_app γ) hω hn

variable (n) in
/-- When `T` comes from `γ : Cat.of A ≅ Cat.of A`,
`homotopyInvSuspensionFunctor ⋙ homotopySuspensionFunctor = 𝟭` strictly on
`NFoldHomotopyCategory (catEquivOfIso γ).functor ω n`. -/
theorem homotopyInvSuspensionFunctor_comp_eq_id
    (hω : ∀ Z : A, ω.app (γ.hom.toFunctor.obj Z) = γ.hom.toFunctor.map (ω.app Z)) (hn : Even n) :
    homotopyInvSuspensionFunctor (catEquivOfIso γ) ω n hω hn ⋙
        homotopySuspensionFunctor (catEquivOfIso γ).functor ω n hω hn =
      𝟭 (NFoldHomotopyCategory (catEquivOfIso γ).functor ω n) :=
  homotopyInvSuspensionFunctor_comp_eq_id_of_strict (catEquivOfIso γ) ω n
    (catEquivOfIso_inv_functor_obj γ) (catEquivOfIso_functor_inv_obj γ)
    (catEquivOfIso_unitIso_hom_app γ) (catEquivOfIso_counitIso_hom_app γ) hω hn

end CatIsoSpecialization

end CatAutomorphism

/-! ### Triangulated structure on `NFoldHomotopyCategory` -/

section TriangulatedAutoequivalence

section Shift

variable {A : Type u} [Category.{v} A] [Preadditive A]
  (e : A ≌ A) [e.functor.Additive] (ω : 𝟭 A ⟶ e.functor) (n : ℕ) [NeZero n]
  (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)

/-- Additivity of the forward functor of `homotopySuspensionEquivalence`. -/
instance instAdditiveHomotopySuspensionEquivalenceFunctor :
    (homotopySuspensionEquivalence e ω n hω hn).functor.Additive :=
  instAdditiveHomotopySuspensionFunctor hω hn

/-- The `ℤ`-shift structure on `NFoldHomotopyCategory e.functor ω n` generated by the suspension
autoequivalence `homotopySuspensionEquivalence e ω n hω hn` for even `n`. -/
@[expose, instance_reducible]
noncomputable def homotopyHasShift : HasShift (NFoldHomotopyCategory e.functor ω n) ℤ :=
  (homotopySuspensionEquivalence e ω n hω hn).hasShift

/-- Every integer shift functor on `NFoldHomotopyCategory e.functor ω n` generated by
`homotopySuspensionEquivalence e ω n hω hn` is additive. -/
theorem homotopyShiftFunctorAdditive :
    let := homotopyHasShift e ω n hω hn
    ∀ k : ℤ,
      (CategoryTheory.shiftFunctor (NFoldHomotopyCategory e.functor ω n) k).Additive :=
  fun k ↦ (homotopySuspensionEquivalence e ω n hω hn).shiftFunctor_additive k

/-- Shift by `1 : ℤ` on `NFoldHomotopyCategory e.functor ω n` is naturally isomorphic to
`homotopySuspensionFunctor e.functor ω n hω hn`. -/
@[expose]
noncomputable def homotopyShiftFunctorOneIso :
    let := homotopyHasShift e ω n hω hn
    CategoryTheory.shiftFunctor (NFoldHomotopyCategory e.functor ω n) (1 : ℤ) ≅
      homotopySuspensionFunctor e.functor ω n hω hn :=
  (homotopySuspensionEquivalence e ω n hω hn).shiftFunctorOneIso

/-- Shift by `-1 : ℤ` on `NFoldHomotopyCategory e.functor ω n` is naturally isomorphic to the
right-rotation inverse suspension `homotopyInvSuspensionFunctor e ω n hω hn`. -/
@[expose]
noncomputable def homotopyShiftFunctorNegOneIso :
    let := homotopyHasShift e ω n hω hn
    CategoryTheory.shiftFunctor (NFoldHomotopyCategory e.functor ω n) (-1 : ℤ) ≅
      homotopyInvSuspensionFunctor e ω n hω hn :=
  (homotopySuspensionEquivalence e ω n hω hn).shiftFunctorNegOneIso
    (homotopySuspensionEquivalence e ω n hω hn).counitIso

end Shift

section Triangulated

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A]
  (e : A ≌ A) [e.functor.Additive] (ω : 𝟭 A ⟶ e.functor) (n : ℕ) [NeZero n]
  (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)

/-- The pretriangulated category structure on `NFoldHomotopyCategory e.functor ω n` for an
additive autoequivalence `e : A ≌ A` and even `n`, transported from
`instRightTriangulatedNFoldHomotopyCategory hω hn` along
`homotopySuspensionEquivalence e ω n hω hn`. -/
@[expose, instance_reducible]
noncomputable def homotopyPretriangulated :
    let := homotopyHasShift e ω n hω hn
    let := homotopyShiftFunctorAdditive e ω n hω hn
    Pretriangulated (NFoldHomotopyCategory e.functor ω n) :=
  RightTriangulated.pretriangulatedOfRightTriangulatedEquiv
    (homotopySuspensionEquivalence e ω n hω hn)
    (Iso.refl (homotopySuspensionFunctor e.functor ω n hω hn))

/-- A triangle in `NFoldHomotopyCategory e.functor ω n` is distinguished in
`homotopyPretriangulated` if and only if its associated right triangle along
`homotopyShiftFunctorOneIso` belongs to `coneDistinguishedRightTriangles`. -/
theorem mem_homotopyDistTriang_iff :
    let := homotopyHasShift e ω n hω hn
    let := homotopyShiftFunctorAdditive e ω n hω hn
    let := homotopyPretriangulated e ω n hω hn
    ∀ Δ : Triangle (NFoldHomotopyCategory e.functor ω n),
      Δ ∈ distTriang (NFoldHomotopyCategory e.functor ω n) ↔
        (RightTriangulated.triangleToRightTriangle
            (homotopyShiftFunctorOneIso e ω n hω hn)).obj Δ ∈
          coneDistinguishedRightTriangles e.functor ω n hω hn := by
  dsimp only
  let := homotopyHasShift e ω n hω hn
  let := homotopyShiftFunctorAdditive e ω n hω hn
  let := homotopyPretriangulated e ω n hω hn
  intro Δ
  rw [RightTriangulated.mem_distTriang_ofRightTriangulatedEquiv_iff
    (homotopySuspensionEquivalence e ω n hω hn)
    (Iso.refl (homotopySuspensionFunctor e.functor ω n hω hn)) Δ,
    distinguishedRightTriangles_eq_coneDistinguishedRightTriangles]
  have heq :
      (RightTriangulated.triangleToRightTriangle
          ((homotopySuspensionEquivalence e ω n hω hn).shiftFunctorOneIso ≪≫
            Iso.refl (homotopySuspensionFunctor e.functor ω n hω hn))).obj Δ =
        (RightTriangulated.triangleToRightTriangle
          (homotopyShiftFunctorOneIso e ω n hω hn)).obj Δ :=
    congrArg (fun α ↦ (RightTriangulated.triangleToRightTriangle α).obj Δ)
      (by ext X; exact Category.comp_id _)
  rw [heq]

/-- For an additive autoequivalence `e : A ≌ A` on an additive category `A` and even `n`, the
homotopy category `NFoldHomotopyCategory e.functor ω n` is a triangulated category. -/
theorem isTriangulated_nFoldHomotopyCategory :
    let := homotopyHasShift e ω n hω hn
    let := homotopyShiftFunctorAdditive e ω n hω hn
    let := homotopyPretriangulated e ω n hω hn
    IsTriangulated (NFoldHomotopyCategory e.functor ω n) :=
  RightTriangulated.isTriangulated_of_rightTriangulatedEquiv
    (homotopySuspensionEquivalence e ω n hω hn)
    (Iso.refl (homotopySuspensionFunctor e.functor ω n hω hn))

end Triangulated

end TriangulatedAutoequivalence

/-! ### Strict-automorphism triangulated specialization -/

section TriangulatedCatAutomorphism

section Shift

variable {A : Type u} [Category.{v} A] [Preadditive A]
  (γ : Cat.of A ≅ Cat.of A) [Functor.Additive (C := A) (D := A) γ.hom.toFunctor]
  (ω : 𝟭 A ⟶ (catEquivOfIso γ).functor) (n : ℕ) [NeZero n]
  (hω : ∀ Z : A, ω.app (γ.hom.toFunctor.obj Z) = γ.hom.toFunctor.map (ω.app Z)) (hn : Even n)

/-- The `ℤ`-shift structure on `NFoldHomotopyCategory (catEquivOfIso γ).functor ω n` induced by a
strict additive category automorphism `γ : Cat.of A ≅ Cat.of A` for even `n`. -/
@[expose, instance_reducible]
noncomputable def catAutoHasShift :
    HasShift (NFoldHomotopyCategory (catEquivOfIso γ).functor ω n) ℤ :=
  homotopyHasShift (catEquivOfIso γ) ω n hω hn

/-- Every integer shift functor on `NFoldHomotopyCategory (catEquivOfIso γ).functor ω n` induced
by a strict additive category automorphism `γ` is additive. -/
theorem catAutoShiftFunctorAdditive :
    let := catAutoHasShift γ ω n hω hn
    ∀ k : ℤ,
      (CategoryTheory.shiftFunctor
        (NFoldHomotopyCategory (catEquivOfIso γ).functor ω n) k).Additive :=
  homotopyShiftFunctorAdditive (catEquivOfIso γ) ω n hω hn

/-- Shift by `1 : ℤ` under `catAutoHasShift` is naturally isomorphic to
`homotopySuspensionFunctor`. -/
@[expose]
noncomputable def catAutoShiftFunctorOneIso :
    let := catAutoHasShift γ ω n hω hn
    CategoryTheory.shiftFunctor
        (NFoldHomotopyCategory (catEquivOfIso γ).functor ω n) (1 : ℤ) ≅
      homotopySuspensionFunctor (catEquivOfIso γ).functor ω n hω hn :=
  homotopyShiftFunctorOneIso (catEquivOfIso γ) ω n hω hn

/-- Shift by `-1 : ℤ` under `catAutoHasShift` is naturally isomorphic to the right-rotation
inverse `homotopyInvSuspensionFunctor`. -/
@[expose]
noncomputable def catAutoShiftFunctorNegOneIso :
    let := catAutoHasShift γ ω n hω hn
    CategoryTheory.shiftFunctor
        (NFoldHomotopyCategory (catEquivOfIso γ).functor ω n) (-1 : ℤ) ≅
      homotopyInvSuspensionFunctor (catEquivOfIso γ) ω n hω hn :=
  homotopyShiftFunctorNegOneIso (catEquivOfIso γ) ω n hω hn

end Shift

section Triangulated

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A]
  (γ : Cat.of A ≅ Cat.of A) [Functor.Additive (C := A) (D := A) γ.hom.toFunctor]
  (ω : 𝟭 A ⟶ (catEquivOfIso γ).functor) (n : ℕ) [NeZero n]
  (hω : ∀ Z : A, ω.app (γ.hom.toFunctor.obj Z) = γ.hom.toFunctor.map (ω.app Z)) (hn : Even n)

/-- The pretriangulated category structure on
`NFoldHomotopyCategory (catEquivOfIso γ).functor ω n` for a strict additive category automorphism
`γ : Cat.of A ≅ Cat.of A` and even `n`. -/
@[expose, instance_reducible]
noncomputable def catAutoPretriangulated :
    let := catAutoHasShift γ ω n hω hn
    let := catAutoShiftFunctorAdditive γ ω n hω hn
    Pretriangulated (NFoldHomotopyCategory (catEquivOfIso γ).functor ω n) :=
  homotopyPretriangulated (catEquivOfIso γ) ω n hω hn

/-- Characterization of distinguished triangles in `catAutoPretriangulated` via
`coneDistinguishedRightTriangles`. -/
theorem mem_catAutoDistTriang_iff :
    let := catAutoHasShift γ ω n hω hn
    let := catAutoShiftFunctorAdditive γ ω n hω hn
    let := catAutoPretriangulated γ ω n hω hn
    ∀ Δ : Triangle (NFoldHomotopyCategory (catEquivOfIso γ).functor ω n),
      Δ ∈ distTriang (NFoldHomotopyCategory (catEquivOfIso γ).functor ω n) ↔
        (RightTriangulated.triangleToRightTriangle
            (catAutoShiftFunctorOneIso γ ω n hω hn)).obj Δ ∈
          coneDistinguishedRightTriangles (catEquivOfIso γ).functor ω n hω hn :=
  mem_homotopyDistTriang_iff (catEquivOfIso γ) ω n hω hn

/-- When `T` comes from a strict additive category automorphism `γ : Cat.of A ≅ Cat.of A` on an
additive category `A` and `n` is even, `NFoldHomotopyCategory (catEquivOfIso γ).functor ω n` is a
triangulated category. -/
theorem isTriangulated_nFoldHomotopyCategory_of_catIso :
    let := catAutoHasShift γ ω n hω hn
    let := catAutoShiftFunctorAdditive γ ω n hω hn
    let := catAutoPretriangulated γ ω n hω hn
    IsTriangulated (NFoldHomotopyCategory (catEquivOfIso γ).functor ω n) :=
  isTriangulated_nFoldHomotopyCategory (catEquivOfIso γ) ω n hω hn

end Triangulated

end TriangulatedCatAutomorphism

/-! ### Curved intended-domain Eisenbud matrix factorization witness -/

section CurvedEisenbudWitness

noncomputable section

private abbrev PolyRatMod : Type 1 := ModuleCat.{0} (Polynomial ℚ)

private abbrev polyRatReflCatIso : Cat.of PolyRatMod ≅ Cat.of PolyRatMod :=
  Iso.refl (Cat.of PolyRatMod)

private abbrev polyRatFree : PolyRatMod :=
  ModuleCat.of (Polynomial ℚ) (Polynomial ℚ)

private def polyRatMulX : polyRatFree ⟶ polyRatFree :=
  ModuleCat.ofHom ((Polynomial.X : Polynomial ℚ) • LinearMap.id)

private def polyRatCurvedOmega : 𝟭 PolyRatMod ⟶ (catEquivOfIso polyRatReflCatIso).functor where
  app M := ModuleCat.ofHom ((Polynomial.X ^ 2 : Polynomial ℚ) • (LinearMap.id : M →ₗ[_] M))
  naturality {M N} φ := by
    apply ModuleCat.hom_ext
    ext m
    exact (φ.hom.map_smul (Polynomial.X ^ 2) m).symm

private lemma polyRatCurvedOmega_ne_zero : polyRatCurvedOmega ≠ 0 := by
  intro h0
  have happ := congrArg (fun η : 𝟭 PolyRatMod ⟶ (catEquivOfIso polyRatReflCatIso).functor ↦
    (η.app polyRatFree).hom (1 : Polynomial ℚ)) h0
  change (Polynomial.X ^ 2 : Polynomial ℚ) • (1 : Polynomial ℚ) = 0 at happ
  rw [smul_eq_mul, mul_one] at happ
  have heval := congrArg (Polynomial.eval (1 : ℚ)) happ
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Polynomial.eval_zero] at heval
  exact one_ne_zero heval

private lemma polyRatNextObj_eq (j : Fin 2) :
    nextObj (catEquivOfIso polyRatReflCatIso).functor (fun _ : Fin 2 ↦ polyRatFree) j =
      polyRatFree := by
  by_cases hlt : j.val + 1 < 2
  · exact nextObj_of_lt _ _ hlt
  · exact nextObj_of_not_lt _ _ hlt

private lemma polyRatMulX_comp_mulX :
    polyRatMulX ≫ polyRatMulX = polyRatCurvedOmega.app polyRatFree := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  change (Polynomial.X : Polynomial ℚ) • ((Polynomial.X : Polynomial ℚ) • p) =
    (Polynomial.X ^ 2 : Polynomial ℚ) • p
  rw [smul_smul, sq]

private def curvedEisenbudFactorization :
    NFoldFactorization (catEquivOfIso polyRatReflCatIso).functor polyRatCurvedOmega 2 where
  obj _ := polyRatFree
  d j := polyRatMulX ≫ eqToHom (polyRatNextObj_eq j).symm
  comp_d_eq_omega j := by
    match j with
    | ⟨0, _⟩ =>
      change nFoldComp _ _ _ 0 = _
      rw [nFoldComp_two_zero]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]
      exact polyRatMulX_comp_mulX
    | ⟨1, _⟩ =>
      change nFoldComp _ _ _ 1 = _
      rw [nFoldComp_two_one]
      change (polyRatMulX ≫ eqToHom (polyRatNextObj_eq 1).symm) ≫ eqToHom _ ≫
        (polyRatMulX ≫ eqToHom (polyRatNextObj_eq 0).symm) ≫ eqToHom _ =
        polyRatCurvedOmega.app polyRatFree
      simp only [Category.assoc]
      exact polyRatMulX_comp_mulX

private instance instAdditivePolyRatReflFunctor :
    Functor.Additive (C := PolyRatMod) (D := PolyRatMod) polyRatReflCatIso.hom.toFunctor :=
  inferInstanceAs (Functor.Additive (𝟭 PolyRatMod))

private lemma not_isZero_curvedEisenbudFactorization :
    ¬ IsZero
      ((homotopyQuotientFunctor (catEquivOfIso polyRatReflCatIso).functor polyRatCurvedOmega 2).obj
        curvedEisenbudFactorization) := by
  intro hz
  obtain ⟨h⟩ := (isZero_homotopyQuotientFunctor_obj_iff
    (catEquivOfIso polyRatReflCatIso).functor polyRatCurvedOmega 2
    curvedEisenbudFactorization).1 hz
  let j₀ : Fin 2 := ⟨0, by decide⟩
  let j₁ : Fin 2 := ⟨1, by decide⟩
  have hcomm := h.commSucc j₁ (by decide : 0 < j₁.val)
  let s₀ : polyRatFree ⟶ polyRatFree := eqToHom (polyRatNextObj_eq j₀).symm ≫ h.s j₀
  let s₁ : polyRatFree ⟶ polyRatFree := eqToHom (polyRatNextObj_eq j₁).symm ≫ h.s j₁
  rw [id_f, zero_f, sub_zero] at hcomm
  have hcomm' : (𝟙 polyRatFree : polyRatFree ⟶ polyRatFree) =
      s₀ ≫ polyRatMulX + polyRatMulX ≫ s₁ := hcomm
  have hone := congrArg (fun φ : polyRatFree ⟶ polyRatFree ↦ φ.hom (1 : Polynomial ℚ)) hcomm'
  change (1 : Polynomial ℚ) =
    (Polynomial.X : Polynomial ℚ) • s₀.hom (1 : Polynomial ℚ) +
      s₁.hom ((Polynomial.X : Polynomial ℚ) • (1 : Polynomial ℚ)) at hone
  rw [s₁.hom.map_smul, smul_eq_mul, smul_eq_mul] at hone
  have heval := congrArg (Polynomial.eval (0 : ℚ)) hone
  simp only [Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    zero_mul, add_zero] at heval
  exact one_ne_zero heval

/-- Curved intended-domain non-vacuity witness over `R = Polynomial ℚ`: on
`A = ModuleCat.{0} (Polynomial ℚ)` with strict identity category automorphism `γ = Iso.refl _`,
even period `n = 2`, and non-zero curved scalar-multiplication natural transformation `ω = · X²`,
the classical Eisenbud matrix factorization `R --(· X)--> R --(· X)--> R` defines a
non-contractible object in `NFoldHomotopyCategory (catEquivOfIso γ).functor ω 2`, so the homotopy
category is nontrivial, its suspension endofunctor is a strict category automorphism with inverse
given by right rotation, and it is triangulated. -/
theorem exists_curved_eisenbud_triangulated_nontrivial :
    ∃ (A : Type 1) (_ : Category.{0} A) (_ : Preadditive A) (_ : HasZeroObject A)
      (_ : HasBinaryBiproducts A) (γ : Cat.of A ≅ Cat.of A)
      (_ : Functor.Additive (C := A) (D := A) γ.hom.toFunctor)
      (ω : 𝟭 A ⟶ (catEquivOfIso γ).functor)
      (hω : ∀ Z : A, ω.app (γ.hom.toFunctor.obj Z) = γ.hom.toFunctor.map (ω.app Z))
      (hn : Even 2)
      (Eis : NFoldFactorization (catEquivOfIso γ).functor ω 2),
      ω ≠ 0 ∧
      ¬ IsZero ((homotopyQuotientFunctor (catEquivOfIso γ).functor ω 2).obj Eis) ∧
      Nontrivial (NFoldHomotopyCategory (catEquivOfIso γ).functor ω 2) ∧
      (homotopySuspensionCatIso γ ω 2 hω hn).hom.toFunctor =
        homotopySuspensionFunctor (catEquivOfIso γ).functor ω 2 hω hn ∧
      (homotopySuspensionCatIso γ ω 2 hω hn).inv.toFunctor =
        homotopyInvSuspensionFunctor (catEquivOfIso γ) ω 2 hω hn ∧
      homotopySuspensionFunctor (catEquivOfIso γ).functor ω 2 hω hn ⋙
          homotopyInvSuspensionFunctor (catEquivOfIso γ) ω 2 hω hn =
        𝟭 (NFoldHomotopyCategory (catEquivOfIso γ).functor ω 2) ∧
      homotopyInvSuspensionFunctor (catEquivOfIso γ) ω 2 hω hn ⋙
          homotopySuspensionFunctor (catEquivOfIso γ).functor ω 2 hω hn =
        𝟭 (NFoldHomotopyCategory (catEquivOfIso γ).functor ω 2) ∧
      (let := catAutoHasShift γ ω 2 hω hn
       let := catAutoShiftFunctorAdditive γ ω 2 hω hn
       let := catAutoPretriangulated γ ω 2 hω hn
       IsTriangulated (NFoldHomotopyCategory (catEquivOfIso γ).functor ω 2)) := by
  let A := PolyRatMod
  let γ := polyRatReflCatIso
  have : Functor.Additive (C := A) (D := A) γ.hom.toFunctor :=
    inferInstanceAs (Functor.Additive (𝟭 A))
  have hn : Even 2 := ⟨1, rfl⟩
  have hω : ∀ Z : A, polyRatCurvedOmega.app (γ.hom.toFunctor.obj Z) =
      γ.hom.toFunctor.map (polyRatCurvedOmega.app Z) := fun _ ↦ rfl
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, γ,
    this, polyRatCurvedOmega, hω, hn,
    curvedEisenbudFactorization, polyRatCurvedOmega_ne_zero,
    not_isZero_curvedEisenbudFactorization, ?_, rfl, rfl,
    homotopySuspensionFunctor_comp_inv_eq_id γ polyRatCurvedOmega 2 hω hn,
    homotopyInvSuspensionFunctor_comp_eq_id γ polyRatCurvedOmega 2 hω hn,
    isTriangulated_nFoldHomotopyCategory_of_catIso γ polyRatCurvedOmega 2 hω hn⟩
  exact ⟨⟨(homotopyQuotientFunctor (catEquivOfIso γ).functor polyRatCurvedOmega 2).obj
      curvedEisenbudFactorization, 0,
    fun heq ↦ not_isZero_curvedEisenbudFactorization (heq ▸ isZero_zero _)⟩⟩

end

end CurvedEisenbudWitness

end NFoldFactorization

end Papers.arxiv_2511_21379
