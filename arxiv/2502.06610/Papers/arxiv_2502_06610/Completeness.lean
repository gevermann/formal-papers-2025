module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Campanini, Laura Cossu, Salvatore
   Tringali, "The Category of Atomic Monoids: Universal Constructions and Arithmetic
   Properties", arXiv:2502.06610 (v1), https://arxiv.org/abs/2502.06610v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06610.Coproducts
public import Papers.arxiv_2502_06610.EqualizersAndCoequalizers
public import Papers.arxiv_2502_06610.Products
public import Mathlib.Algebra.Category.MonCat.Colimits
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-!
# Pushouts, Cocompleteness, Completeness, and Epimorphisms in `AtoMon`

This module completes the formalization of Section 6 and
Remark 3.1(iv)–(v) of Campanini, Cossu, and Tringali's
*The Category of Atomic Monoids: Universal Constructions and Arithmetic Properties*
(`arXiv:2502.06610v1`), under standard Lean axioms:

1. **Pushouts**: for any span `f : L ⟶ H` and `g : L ⟶ K` in
   `AtoMon`, the pushout `Q` is constructed explicitly as the coequalizer of
   `f ≫ coprodInl (pairFamily H K) ⟨.left⟩` and `g ≫ coprodInl (pairFamily H K) ⟨.right⟩` on the
   binary coproduct `coprodObj (pairFamily H K)`. Because coproducts and coequalizers in `AtoMon`
   coincide with those in `MonCat`, this pushout cocone remains colimiting under `AtoMon.incl`,
   giving `HasPushouts AtoMon`, preservation of pushouts, and creation of pushouts by
   `AtoMon.incl`.
2. **Cocompleteness**: `AtoMon` has all small colimits, and
   `AtoMon.incl : AtoMon ⥤ MonCat` both preserves and creates all small colimits, with canonical
   isomorphism `AtoMon.inclColimitIso : incl.obj (colimit F) ≅ colimit (F ⋙ incl)`.
3. **Epimorphisms and pullback characterization of monomorphisms**
   (`\label{rem: AtoMon basics}` (iv)–(v)): a morphism `φ : H ⟶ K` in `AtoMon` is an epimorphism
   in `AtoMon` if and only if `incl.map φ` is an epimorphism in `MonCat`; dually, `φ` is a
   monomorphism if and only if `(𝟙 H, 𝟙 H)` is a pullback of `(φ, φ)`, recovering injectivity on
   atoms and units directly from the explicit pullback construction `pullbackObj φ φ`.
4. **Completeness**: `AtoMon` has all small limits from arbitrary
   products and equalizers, whereas `AtoMon.incl` fails to preserve terminal objects, binary
   products, and general limits.

## Main declarations

- `AtoMon.binaryCoprodInl`, `AtoMon.binaryCoprodInr`, `AtoMon.binaryCoprodDesc`,
  `AtoMon.pushoutObj`, `AtoMon.pushoutPi`, `AtoMon.pushoutInl`, `AtoMon.pushoutInr`,
  `AtoMon.pushoutCocone`, `AtoMon.pushoutDesc`, `AtoMon.pushoutCoconeIsColimit`,
  `AtoMon.inclMapPushoutCoconeIsColimit`, `AtoMon.instHasPushouts`,
  `AtoMon.instPreservesPushoutsIncl`, `AtoMon.createsPushoutsIncl`.
- `AtoMon.instHasColimits`, `AtoMon.instPreservesColimitsIncl`,
  `AtoMon.instCreatesColimitsIncl`, `AtoMon.inclColimitIso`.
- `AtoMon.isPushout_id_iff_epi`, `AtoMon.instPreservesEpimorphismsIncl`,
  `AtoMon.instReflectsEpimorphismsIncl`, `AtoMon.epi_iff_epi_incl`,
  `AtoMon.mono_iff_isPullback_id`, `AtoMon.isPullback_id_iff_injective_atoms_units`.
- `AtoMon.instHasLimits`, `AtoMon.not_preservesTerminal_incl`,
  `AtoMon.not_preservesBinaryProducts_incl`, `AtoMon.not_preservesLimits_incl`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.06610v1`):
- `\label{prop: pushouts}`: `AtoMon.binaryCoprodInl`, `AtoMon.binaryCoprodInr`,
  `AtoMon.binaryCoprodDesc`, `AtoMon.pushoutObj`, `AtoMon.pushoutPi`, `AtoMon.pushoutInl`,
  `AtoMon.pushoutInr`, `AtoMon.pushoutCocone`, `AtoMon.pushoutCoconeIsColimit`,
  `AtoMon.inclMapPushoutCoconeIsColimit`, `AtoMon.instHasPushouts`,
  `AtoMon.instPreservesPushoutsIncl`, `AtoMon.createsPushoutsIncl`.
- `\label{thm: cocomplete}`: `AtoMon.instHasColimits`, `AtoMon.instPreservesColimitsIncl`,
  `AtoMon.instCreatesColimitsIncl`, `AtoMon.inclColimitIso`.
- `\label{rem: AtoMon basics}` (iv)–(v): `AtoMon.mono_iff_isPullback_id`,
  `AtoMon.isPullback_id_iff_injective_atoms_units`, `AtoMon.isPushout_id_iff_epi`,
  `AtoMon.epi_iff_epi_incl`.
- `\label{thm: complete}`: `AtoMon.instHasLimits`, `AtoMon.not_preservesTerminal_incl`,
  `AtoMon.not_preservesBinaryProducts_incl`, `AtoMon.not_preservesLimits_incl`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_06610

universe u

open CategoryTheory CategoryTheory.Limits Monoid
open scoped Papers.arxiv_2502_06610

namespace AtoMon

/-! ### Pushouts in `AtoMon` -/

section Pushouts

variable {L H K : AtoMon.{u}}

private def pairMor {W : AtoMon.{u}} (h : H ⟶ W) (k : K ⟶ W) :
    ∀ i : ULift.{u} WalkingPair, pairFamily H K i ⟶ W
  | ⟨.left⟩ => h
  | ⟨.right⟩ => k

private def monCatPairMor {W : MonCat.{u}} (h : incl.obj H ⟶ W) (k : incl.obj K ⟶ W) :
    ∀ i : ULift.{u} WalkingPair, incl.obj (pairFamily H K i) ⟶ W
  | ⟨.left⟩ => h
  | ⟨.right⟩ => k

/-- Left canonical coprojection `e_H : H ⟶ coprodObj (pairFamily H K)` into the binary coproduct
in `AtoMon`. -/
def binaryCoprodInl (H K : AtoMon.{u}) : H ⟶ coprodObj (pairFamily H K) :=
  coprodInl (pairFamily H K) ⟨.left⟩

/-- Definitional characterization of `AtoMon.binaryCoprodInl`. -/
theorem binaryCoprodInl_def (H K : AtoMon.{u}) :
    binaryCoprodInl H K = coprodInl (pairFamily H K) ⟨.left⟩ := by rfl

/-- Pointwise evaluation of `AtoMon.binaryCoprodInl`. -/
@[simp, grind =]
theorem binaryCoprodInl_apply (H K : AtoMon.{u}) (x : H) :
    binaryCoprodInl H K x =
      Monoid.CoprodI.of (M := fun j ↦ pairFamily H K j) (i := ⟨.left⟩) x := by
  rw [binaryCoprodInl_def]
  exact coprodInl_apply (pairFamily H K) ⟨.left⟩ x

/-- Right canonical coprojection `e_K : K ⟶ coprodObj (pairFamily H K)` into the binary coproduct
in `AtoMon`. -/
def binaryCoprodInr (H K : AtoMon.{u}) : K ⟶ coprodObj (pairFamily H K) :=
  coprodInl (pairFamily H K) ⟨.right⟩

/-- Definitional characterization of `AtoMon.binaryCoprodInr`. -/
theorem binaryCoprodInr_def (H K : AtoMon.{u}) :
    binaryCoprodInr H K = coprodInl (pairFamily H K) ⟨.right⟩ := by rfl

/-- Pointwise evaluation of `AtoMon.binaryCoprodInr`. -/
@[simp, grind =]
theorem binaryCoprodInr_apply (H K : AtoMon.{u}) (x : K) :
    binaryCoprodInr H K x =
      Monoid.CoprodI.of (M := fun j ↦ pairFamily H K j) (i := ⟨.right⟩) x := by
  rw [binaryCoprodInr_def]
  exact coprodInl_apply (pairFamily H K) ⟨.right⟩ x

/-- Universal descent morphism `coprodObj (pairFamily H K) ⟶ W` from the binary coproduct in
`AtoMon` induced by `h : H ⟶ W` and `k : K ⟶ W`. -/
def binaryCoprodDesc {W : AtoMon.{u}} (h : H ⟶ W) (k : K ⟶ W) :
    coprodObj (pairFamily H K) ⟶ W :=
  coprodDesc (pairMor h k)

/-- Definitional characterization of `AtoMon.binaryCoprodDesc`. -/
theorem binaryCoprodDesc_def {W : AtoMon.{u}} (h : H ⟶ W) (k : K ⟶ W) :
    binaryCoprodDesc h k =
      coprodDesc fun i : ULift.{u} WalkingPair ↦
        match i with
        | ⟨.left⟩ => h
        | ⟨.right⟩ => k := by rfl

/-- Composing `binaryCoprodInl H K` with `binaryCoprodDesc h k` recovers `h`. -/
@[reassoc (attr := simp)]
theorem binaryCoprodInl_desc {W : AtoMon.{u}} (h : H ⟶ W) (k : K ⟶ W) :
    binaryCoprodInl H K ≫ binaryCoprodDesc h k = h :=
  coprodInl_comp_coprodDesc (pairMor h k) ⟨.left⟩

/-- Composing `binaryCoprodInr H K` with `binaryCoprodDesc h k` recovers `k`. -/
@[reassoc (attr := simp)]
theorem binaryCoprodInr_desc {W : AtoMon.{u}} (h : H ⟶ W) (k : K ⟶ W) :
    binaryCoprodInr H K ≫ binaryCoprodDesc h k = k :=
  coprodInl_comp_coprodDesc (pairMor h k) ⟨.right⟩

/-- Pointwise evaluation of `AtoMon.binaryCoprodDesc` on `binaryCoprodInl H K x`. -/
theorem binaryCoprodDesc_inl_apply {W : AtoMon.{u}} (h : H ⟶ W) (k : K ⟶ W) (x : H) :
    binaryCoprodDesc h k (binaryCoprodInl H K x) = h x :=
  ConcreteCategory.congr_hom (binaryCoprodInl_desc h k) x

/-- Pointwise evaluation of `AtoMon.binaryCoprodDesc` on a left summand generator in simp-normal
form. -/
@[simp]
theorem binaryCoprodDesc_of_left {W : AtoMon.{u}} (h : H ⟶ W) (k : K ⟶ W) (x : H) :
    binaryCoprodDesc h k (Monoid.CoprodI.of (M := fun j ↦ pairFamily H K j) (i := ⟨.left⟩) x) =
      h x := by
  rw [← binaryCoprodInl_apply, binaryCoprodDesc_inl_apply]

/-- Pointwise evaluation of `AtoMon.binaryCoprodDesc` on `binaryCoprodInr H K x`. -/
theorem binaryCoprodDesc_inr_apply {W : AtoMon.{u}} (h : H ⟶ W) (k : K ⟶ W) (x : K) :
    binaryCoprodDesc h k (binaryCoprodInr H K x) = k x :=
  ConcreteCategory.congr_hom (binaryCoprodInr_desc h k) x

/-- Pointwise evaluation of `AtoMon.binaryCoprodDesc` on a right summand generator in simp-normal
form. -/
@[simp]
theorem binaryCoprodDesc_of_right {W : AtoMon.{u}} (h : H ⟶ W) (k : K ⟶ W) (x : K) :
    binaryCoprodDesc h k (Monoid.CoprodI.of (M := fun j ↦ pairFamily H K j) (i := ⟨.right⟩) x) =
      k x := by
  rw [← binaryCoprodInr_apply, binaryCoprodDesc_inr_apply]

/-- The pushout object `Q` of `f : L ⟶ H` and `g : L ⟶ K` in `AtoMon`, constructed as the
coequalizer of `f ≫ binaryCoprodInl H K` and `g ≫ binaryCoprodInr H K` on the binary coproduct
`coprodObj (pairFamily H K)`. -/
@[expose]
def pushoutObj (f : L ⟶ H) (g : L ⟶ K) : AtoMon.{u} :=
  coequalizerObj (f ≫ binaryCoprodInl H K) (g ≫ binaryCoprodInr H K)

/-- Definitional unfolding of `AtoMon.pushoutObj`. -/
theorem pushoutObj_def (f : L ⟶ H) (g : L ⟶ K) :
    pushoutObj f g = coequalizerObj (f ≫ binaryCoprodInl H K) (g ≫ binaryCoprodInr H K) := by rfl

/-- The coequalizer quotient morphism `q : coprodObj (pairFamily H K) ⟶ pushoutObj f g` in the
explicit pushout construction. -/
def pushoutPi (f : L ⟶ H) (g : L ⟶ K) : coprodObj (pairFamily H K) ⟶ pushoutObj f g :=
  coequalizerPi (f ≫ binaryCoprodInl H K) (g ≫ binaryCoprodInr H K)

/-- Definitional unfolding of `AtoMon.pushoutPi`. -/
theorem pushoutPi_def (f : L ⟶ H) (g : L ⟶ K) :
    pushoutPi f g = coequalizerPi (f ≫ binaryCoprodInl H K) (g ≫ binaryCoprodInr H K) := by rfl

/-- Pointwise evaluation of `AtoMon.pushoutPi`. -/
@[simp, grind =]
theorem pushoutPi_apply (f : L ⟶ H) (g : L ⟶ K) (x : coprodObj (pairFamily H K)) :
    pushoutPi f g x =
      (coequalizerCon (f ≫ binaryCoprodInl H K) (g ≫ binaryCoprodInr H K)).mk' x := by
  change coequalizerPi (f ≫ binaryCoprodInl H K) (g ≫ binaryCoprodInr H K) x = _
  exact coequalizerPi_apply (f ≫ binaryCoprodInl H K) (g ≫ binaryCoprodInr H K) x

/-- The first pushout injection `q ∘ e_H : H ⟶ pushoutObj f g` in `AtoMon`. -/
def pushoutInl (f : L ⟶ H) (g : L ⟶ K) : H ⟶ pushoutObj f g :=
  binaryCoprodInl H K ≫ pushoutPi f g

/-- Definitional characterization of `AtoMon.pushoutInl`. -/
theorem pushoutInl_def (f : L ⟶ H) (g : L ⟶ K) :
    pushoutInl f g = binaryCoprodInl H K ≫ pushoutPi f g := by rfl

/-- Pointwise evaluation of `AtoMon.pushoutInl`. -/
@[simp, grind =]
theorem pushoutInl_apply (f : L ⟶ H) (g : L ⟶ K) (x : H) :
    pushoutInl f g x = pushoutPi f g (binaryCoprodInl H K x) := by rfl

/-- The second pushout injection `q ∘ e_K : K ⟶ pushoutObj f g` in `AtoMon`. -/
def pushoutInr (f : L ⟶ H) (g : L ⟶ K) : K ⟶ pushoutObj f g :=
  binaryCoprodInr H K ≫ pushoutPi f g

/-- Definitional characterization of `AtoMon.pushoutInr`. -/
theorem pushoutInr_def (f : L ⟶ H) (g : L ⟶ K) :
    pushoutInr f g = binaryCoprodInr H K ≫ pushoutPi f g := by rfl

/-- Pointwise evaluation of `AtoMon.pushoutInr`. -/
@[simp, grind =]
theorem pushoutInr_apply (f : L ⟶ H) (g : L ⟶ K) (x : K) :
    pushoutInr f g x = pushoutPi f g (binaryCoprodInr H K x) := by rfl

/-- Commutativity of the pushout square `f ≫ pushoutInl f g = g ≫ pushoutInr f g`. -/
@[reassoc]
theorem pushout_condition (f : L ⟶ H) (g : L ⟶ K) :
    f ≫ pushoutInl f g = g ≫ pushoutInr f g := by
  rw [pushoutInl_def, pushoutInr_def, ← Category.assoc, ← Category.assoc]
  exact coequalizerPi_condition (f ≫ binaryCoprodInl H K) (g ≫ binaryCoprodInr H K)

/-- The canonical pushout cocone for `f : L ⟶ H` and `g : L ⟶ K` in `AtoMon`. -/
@[expose]
def pushoutCocone (f : L ⟶ H) (g : L ⟶ K) : PushoutCocone f g :=
  PushoutCocone.mk (pushoutInl f g) (pushoutInr f g) (pushout_condition f g)

/-- Definitional unfolding of `AtoMon.pushoutCocone`. -/
theorem pushoutCocone_def (f : L ⟶ H) (g : L ⟶ K) :
    pushoutCocone f g =
      PushoutCocone.mk (pushoutInl f g) (pushoutInr f g) (pushout_condition f g) := by rfl

/-- The cocone point of `pushoutCocone f g` is `pushoutObj f g`. -/
@[simp]
theorem pushoutCocone_pt (f : L ⟶ H) (g : L ⟶ K) :
    (pushoutCocone f g).pt = pushoutObj f g := by rfl

/-- The left injection of `pushoutCocone f g` is `pushoutInl f g`. -/
@[simp]
theorem pushoutCocone_inl (f : L ⟶ H) (g : L ⟶ K) :
    (pushoutCocone f g).inl = pushoutInl f g := by rfl

/-- The right injection of `pushoutCocone f g` is `pushoutInr f g`. -/
@[simp]
theorem pushoutCocone_inr (f : L ⟶ H) (g : L ⟶ K) :
    (pushoutCocone f g).inr = pushoutInr f g := by rfl

/-- `binaryCoprodDesc h k` coequalizes `f ≫ binaryCoprodInl H K` and `g ≫ binaryCoprodInr H K`
whenever `f ≫ h = g ≫ k`. -/
theorem binaryCoprodDesc_condition {W : AtoMon.{u}} {f : L ⟶ H} {g : L ⟶ K}
    (h : H ⟶ W) (k : K ⟶ W) (w : f ≫ h = g ≫ k) :
    (f ≫ binaryCoprodInl H K) ≫ binaryCoprodDesc h k =
      (g ≫ binaryCoprodInr H K) ≫ binaryCoprodDesc h k := by
  rw [Category.assoc, binaryCoprodInl_desc, Category.assoc, binaryCoprodInr_desc, w]

/-- Universal descent morphism `pushoutObj f g ⟶ W` in `AtoMon` induced by `h : H ⟶ W` and
`k : K ⟶ W` satisfying `f ≫ h = g ≫ k`. -/
def pushoutDesc {W : AtoMon.{u}} {f : L ⟶ H} {g : L ⟶ K} (h : H ⟶ W) (k : K ⟶ W)
    (w : f ≫ h = g ≫ k) : pushoutObj f g ⟶ W :=
  coequalizerDesc (binaryCoprodDesc h k) (binaryCoprodDesc_condition h k w)

/-- Definitional unfolding of `AtoMon.pushoutDesc`. -/
theorem pushoutDesc_def {W : AtoMon.{u}} {f : L ⟶ H} {g : L ⟶ K} (h : H ⟶ W) (k : K ⟶ W)
    (w : f ≫ h = g ≫ k) :
    pushoutDesc h k w =
      coequalizerDesc (binaryCoprodDesc h k) (binaryCoprodDesc_condition h k w) := by rfl

/-- Composing `pushoutPi f g` with `pushoutDesc h k w` recovers `binaryCoprodDesc h k`. -/
@[reassoc (attr := simp)]
theorem pushoutPi_desc {W : AtoMon.{u}} {f : L ⟶ H} {g : L ⟶ K} (h : H ⟶ W) (k : K ⟶ W)
    (w : f ≫ h = g ≫ k) :
    pushoutPi f g ≫ pushoutDesc h k w = binaryCoprodDesc h k :=
  coequalizerPi_desc (binaryCoprodDesc h k) (binaryCoprodDesc_condition h k w)

/-- Pointwise evaluation of `AtoMon.pushoutDesc` on `pushoutPi f g x`. -/
theorem pushoutDesc_pushoutPi_apply {W : AtoMon.{u}} {f : L ⟶ H} {g : L ⟶ K} (h : H ⟶ W)
    (k : K ⟶ W) (w : f ≫ h = g ≫ k) (x : coprodObj (pairFamily H K)) :
    pushoutDesc h k w (pushoutPi f g x) = binaryCoprodDesc h k x :=
  ConcreteCategory.congr_hom (pushoutPi_desc h k w) x

/-- Pointwise evaluation of `AtoMon.pushoutDesc` on a quotient class in simp-normal form. -/
@[simp]
theorem pushoutDesc_coe {W : AtoMon.{u}} {f : L ⟶ H} {g : L ⟶ K} (h : H ⟶ W) (k : K ⟶ W)
    (w : f ≫ h = g ≫ k) (x : coprodObj (pairFamily H K)) :
    pushoutDesc h k w
        (x : (coequalizerCon (f ≫ binaryCoprodInl H K) (g ≫ binaryCoprodInr H K)).Quotient) =
      binaryCoprodDesc h k x := by
  change pushoutDesc h k w ((coequalizerCon _ _).mk' x) = binaryCoprodDesc h k x
  rw [← pushoutPi_apply, pushoutDesc_pushoutPi_apply]

/-- Composing `pushoutInl f g` with `pushoutDesc h k w` recovers `h`. -/
@[reassoc (attr := simp)]
theorem pushoutInl_desc {W : AtoMon.{u}} {f : L ⟶ H} {g : L ⟶ K} (h : H ⟶ W) (k : K ⟶ W)
    (w : f ≫ h = g ≫ k) : pushoutInl f g ≫ pushoutDesc h k w = h := by
  rw [pushoutInl_def, Category.assoc, pushoutPi_desc, binaryCoprodInl_desc]

/-- Composing `pushoutInr f g` with `pushoutDesc h k w` recovers `k`. -/
@[reassoc (attr := simp)]
theorem pushoutInr_desc {W : AtoMon.{u}} {f : L ⟶ H} {g : L ⟶ K} (h : H ⟶ W) (k : K ⟶ W)
    (w : f ≫ h = g ≫ k) : pushoutInr f g ≫ pushoutDesc h k w = k := by
  rw [pushoutInr_def, Category.assoc, pushoutPi_desc, binaryCoprodInr_desc]

/-- `pushoutCocone f g` is a colimit pushout cocone in `AtoMon`. -/
def pushoutCoconeIsColimit (f : L ⟶ H) (g : L ⟶ K) : IsColimit (pushoutCocone f g) :=
  PushoutCocone.IsColimit.mk (pushout_condition f g)
    (fun s ↦ pushoutDesc s.inl s.inr s.condition)
    (fun s ↦ pushoutInl_desc s.inl s.inr s.condition)
    (fun s ↦ pushoutInr_desc s.inl s.inr s.condition)
    (fun s m hm₁ hm₂ ↦ by
      refine Cofork.IsColimit.hom_ext
        (coequalizerCoforkIsColimit (f ≫ binaryCoprodInl H K) (g ≫ binaryCoprodInr H K)) ?_
      change pushoutPi f g ≫ m = pushoutPi f g ≫ pushoutDesc s.inl s.inr s.condition
      refine Cofan.IsColimit.hom_ext (coprodCofanIsColimit (pairFamily H K))
        (pushoutPi f g ≫ m) (pushoutPi f g ≫ pushoutDesc s.inl s.inr s.condition) fun i ↦ ?_
      rcases i with ⟨_ | _⟩
      · change binaryCoprodInl H K ≫ (pushoutPi f g ≫ m) =
          binaryCoprodInl H K ≫ (pushoutPi f g ≫ pushoutDesc s.inl s.inr s.condition)
        rw [← Category.assoc, ← Category.assoc, ← pushoutInl_def, hm₁, pushoutInl_desc]
      · change binaryCoprodInr H K ≫ (pushoutPi f g ≫ m) =
          binaryCoprodInr H K ≫ (pushoutPi f g ≫ pushoutDesc s.inl s.inr s.condition)
        rw [← Category.assoc, ← Category.assoc, ← pushoutInr_def, hm₂, pushoutInr_desc])

/-- `pushoutInl f g` and `pushoutInr f g` form a pushout square over `f` and `g` in `AtoMon`. -/
theorem isPushout_pushoutInl_pushoutInr (f : L ⟶ H) (g : L ⟶ K) :
    IsPushout f g (pushoutInl f g) (pushoutInr f g) :=
  IsPushout.of_isColimit (pushoutCoconeIsColimit f g)

/-- Mapping `pushoutCocone f g` along `AtoMon.incl : AtoMon ⥤ MonCat` yields a colimit cocone in
`MonCat`, showing that pushouts in `AtoMon` coincide with pushouts in `MonCat`. -/
def inclMapPushoutCoconeIsColimit (f : L ⟶ H) (g : L ⟶ K) :
    IsColimit (incl.mapCocone (pushoutCocone f g)) := by
  let P := pairFamily H K
  let eH : H ⟶ coprodObj P := binaryCoprodInl H K
  let eK : K ⟶ coprodObj P := binaryCoprodInr H K
  let hc_coprod : IsColimit (Cofan.mk (incl.obj (coprodObj P)) fun i ↦ incl.map (coprodInl P i)) :=
    (isColimitMapCoconeCofanMkEquiv incl P (coprodInl P)) (inclMapCoprodCofanIsColimit P)
  let hc_coeq :=
    (isColimitMapCoconeCoforkEquiv incl (coequalizerPi_condition (f ≫ eH) (g ≫ eK)))
      (inclMapCoequalizerCoforkIsColimit (f ≫ eH) (g ≫ eK))
  let uOf (s : PushoutCocone (incl.map f) (incl.map g)) : incl.obj (coprodObj P) ⟶ s.pt :=
    Cofan.IsColimit.desc hc_coprod (monCatPairMor s.inl s.inr)
  have huL (s : PushoutCocone (incl.map f) (incl.map g)) : incl.map eH ≫ uOf s = s.inl :=
    Cofan.IsColimit.fac hc_coprod (monCatPairMor s.inl s.inr) ⟨.left⟩
  have huR (s : PushoutCocone (incl.map f) (incl.map g)) : incl.map eK ≫ uOf s = s.inr :=
    Cofan.IsColimit.fac hc_coprod (monCatPairMor s.inl s.inr) ⟨.right⟩
  have huCond (s : PushoutCocone (incl.map f) (incl.map g)) :
      incl.map (f ≫ eH) ≫ uOf s = incl.map (g ≫ eK) ≫ uOf s := by
    rw [incl.map_comp, Category.assoc, huL s, incl.map_comp, Category.assoc, huR s, s.condition]
  let dOf (s : PushoutCocone (incl.map f) (incl.map g)) : incl.obj (pushoutObj f g) ⟶ s.pt :=
    Cofork.IsColimit.desc hc_coeq (uOf s) (huCond s)
  have hdPi (s : PushoutCocone (incl.map f) (incl.map g)) :
      incl.map (pushoutPi f g) ≫ dOf s = uOf s :=
    hc_coeq.fac (Cofork.ofπ (uOf s) (huCond s)) WalkingParallelPair.one
  refine (isColimitMapCoconePushoutCoconeEquiv incl (pushout_condition f g)).symm ?_
  refine PushoutCocone.IsColimit.mk _ dOf
    (fun s ↦ by rw [pushoutInl_def, incl.map_comp, Category.assoc, hdPi s, huL s])
    (fun s ↦ by rw [pushoutInr_def, incl.map_comp, Category.assoc, hdPi s, huR s])
    (fun s m hm₁ hm₂ ↦ by
      refine Cofork.IsColimit.hom_ext hc_coeq ?_
      change incl.map (pushoutPi f g) ≫ m = incl.map (pushoutPi f g) ≫ dOf s
      rw [hdPi s]
      refine Cofan.IsColimit.hom_ext hc_coprod
        (incl.map (pushoutPi f g) ≫ m) (uOf s) fun i ↦ ?_
      rcases i with ⟨_ | _⟩
      · change incl.map eH ≫ (incl.map (pushoutPi f g) ≫ m) = incl.map eH ≫ uOf s
        rw [← Category.assoc, ← incl.map_comp, ← pushoutInl_def, hm₁, huL s]
      · change incl.map eK ≫ (incl.map (pushoutPi f g) ≫ m) = incl.map eK ≫ uOf s
        rw [← Category.assoc, ← incl.map_comp, ← pushoutInr_def, hm₂, huR s])

/-- Mapping the explicit pushout square in `AtoMon` along `AtoMon.incl` produces a pushout square
in `MonCat`. -/
theorem isPushout_incl_pushoutInl_pushoutInr (f : L ⟶ H) (g : L ⟶ K) :
    IsPushout (incl.map f) (incl.map g) (incl.map (pushoutInl f g)) (incl.map (pushoutInr f g)) :=
  IsPushout.of_isColimit
    (isColimitMapCoconePushoutCoconeEquiv incl (pushout_condition f g)
      (inclMapPushoutCoconeIsColimit f g))

/-- Every span `f : L ⟶ H`, `g : L ⟶ K` in `AtoMon` has a pushout. -/
instance instHasPushoutPair (f : L ⟶ H) (g : L ⟶ K) : HasPushout f g :=
  HasColimit.mk ⟨pushoutCocone f g, pushoutCoconeIsColimit f g⟩

/-- The category `AtoMon` has all pushouts. -/
instance instHasPushouts : HasPushouts AtoMon.{u} :=
  hasPushouts_of_hasColimit_span AtoMon.{u}

/-- `AtoMon.incl` preserves the pushout of any span `f : L ⟶ H`, `g : L ⟶ K`. -/
instance instPreservesPushoutIncl (f : L ⟶ H) (g : L ⟶ K) :
    PreservesColimit (span f g) incl.{u} :=
  preservesColimit_of_preserves_colimit_cocone
    (pushoutCoconeIsColimit f g) (inclMapPushoutCoconeIsColimit f g)

/-- The inclusion functor `AtoMon.incl : AtoMon ⥤ MonCat` preserves all pushouts. -/
instance instPreservesPushoutsIncl : PreservesColimitsOfShape WalkingSpan incl.{u} where
  preservesColimit {F} := preservesColimit_of_iso_diagram incl (diagramIsoSpan F).symm

/-- The inclusion functor `AtoMon.incl : AtoMon ⥤ MonCat` creates all pushouts. -/
noncomputable instance createsPushoutsIncl : CreatesColimitsOfShape WalkingSpan incl.{u} where
  CreatesColimit := createsColimitOfReflectsIsomorphismsOfPreserves

end Pushouts

/-! ### Cocompleteness of `AtoMon` -/

section Cocompleteness

/-- The category `AtoMon` is cocomplete: it has all small colimits, constructed from arbitrary
small coproducts and coequalizers. -/
instance instHasColimits : HasColimitsOfSize.{u, u} AtoMon.{u} :=
  has_colimits_of_hasCoequalizers_and_coproducts

/-- The inclusion functor `AtoMon.incl : AtoMon ⥤ MonCat` preserves all small colimits. -/
instance instPreservesColimitsIncl : PreservesColimitsOfSize.{u, u} incl.{u} :=
  preservesColimits_of_preservesCoequalizers_and_coproducts incl.{u}

/-- The inclusion functor `AtoMon.incl : AtoMon ⥤ MonCat` creates all small colimits. -/
noncomputable instance instCreatesColimitsIncl : CreatesColimitsOfSize.{u, u} incl.{u} where
  CreatesColimitsOfShape := { CreatesColimit := createsColimitOfReflectsIsomorphismsOfPreserves }

/-- Canonical isomorphism `incl.obj (colimit F) ≅ colimit (F ⋙ incl)` witnessing that every small
colimit in `AtoMon` is computed as in `MonCat`. -/
noncomputable def inclColimitIso {J : Type u} [SmallCategory J] (F : J ⥤ AtoMon.{u}) :
    incl.obj (colimit F) ≅ colimit (F ⋙ incl) :=
  preservesColimitIso incl F

/-- Definitional unfolding of `AtoMon.inclColimitIso`. -/
theorem inclColimitIso_def {J : Type u} [SmallCategory J] (F : J ⥤ AtoMon.{u}) :
    inclColimitIso F = preservesColimitIso incl F := by rfl

/-- Compatibility of `(inclColimitIso F).hom` with the colimit coprojections. -/
@[reassoc (attr := simp)]
theorem ι_inclColimitIso_hom {J : Type u} [SmallCategory J] (F : J ⥤ AtoMon.{u}) (j : J) :
    incl.map (colimit.ι F j) ≫ (inclColimitIso F).hom = colimit.ι (F ⋙ incl) j :=
  ι_preservesColimitIso_hom incl F j

/-- Compatibility of `(inclColimitIso F).inv` with the colimit coprojections. -/
@[reassoc (attr := simp)]
theorem ι_inclColimitIso_inv {J : Type u} [SmallCategory J] (F : J ⥤ AtoMon.{u}) (j : J) :
    colimit.ι (F ⋙ incl) j ≫ (inclColimitIso F).inv = incl.map (colimit.ι F j) :=
  ι_preservesColimitIso_inv incl F j

end Cocompleteness

/-! ### Epimorphisms and Pullback Characterization of Monomorphisms -/

section EpiAndMono

/-- A morphism `φ : H ⟶ K` in `AtoMon` is an epimorphism if and only if the square with `(φ, φ)`
and `(𝟙 K, 𝟙 K)` is a pushout square. -/
theorem isPushout_id_iff_epi {H K : AtoMon.{u}} (φ : H ⟶ K) :
    IsPushout φ φ (𝟙 K) (𝟙 K) ↔ Epi φ :=
  ⟨fun h ↦ PushoutCocone.epi_of_isColimitMkIdId φ h.isColimit,
   fun _ ↦ IsPushout.of_isColimit (PushoutCocone.isColimitMkIdId φ)⟩

/-- `AtoMon.incl` preserves epimorphisms, since it preserves pushouts. -/
instance instPreservesEpimorphismsIncl : incl.{u}.PreservesEpimorphisms :=
  preservesEpimorphisms_of_preservesColimitsOfShape incl.{u}

/-- `AtoMon.incl` reflects epimorphisms, since it is faithful. -/
instance instReflectsEpimorphismsIncl : incl.{u}.ReflectsEpimorphisms :=
  inferInstance

/-- A morphism `φ : H ⟶ K` in `AtoMon` is an epimorphism in `AtoMon` if and only if `incl.map φ`
is an epimorphism in `MonCat`. -/
theorem epi_iff_epi_incl {H K : AtoMon.{u}} (φ : H ⟶ K) :
    Epi φ ↔ Epi (incl.map φ) :=
  ⟨fun _ ↦ inferInstance, fun h ↦ incl.epi_of_epi_map h⟩

/-- A morphism `φ : H ⟶ K` in `AtoMon` is a monomorphism if and only if the square with
`(𝟙 H, 𝟙 H)` and `(φ, φ)` is a pullback square. -/
theorem mono_iff_isPullback_id {H K : AtoMon.{u}} (φ : H ⟶ K) :
    Mono φ ↔ IsPullback (𝟙 H) (𝟙 H) φ φ :=
  ⟨fun _ ↦ IsPullback.of_isLimit (PullbackCone.isLimitMkIdId φ),
   fun h ↦ PullbackCone.mono_of_isLimitMkIdId φ h.isLimit⟩

/-- Direct derivation of the monomorphism injectivity criterion from the explicit pullback
`pullbackObj φ φ`: `(𝟙 H, 𝟙 H)` is a pullback of `(φ, φ)` in `AtoMon` if and only if the
restriction of `φ` to atoms and units of `H` is injective. -/
theorem isPullback_id_iff_injective_atoms_units {H K : AtoMon.{u}} (φ : H ⟶ K) :
    IsPullback (𝟙 H) (𝟙 H) φ φ ↔
      Function.Injective (fun x : {x : H // Irreducible x ∨ IsUnit x} ↦ φ x.1) := by
  constructor
  · intro hpb ⟨x, hx⟩ ⟨y, hy⟩ (hxy : φ x = φ y)
    have hproj_eq : pullbackFst φ φ = pullbackSnd φ φ := by
      have h1 := hpb.lift_fst (pullbackFst φ φ) (pullbackSnd φ φ) (pullback_condition φ φ)
      have h2 := hpb.lift_snd (pullbackFst φ φ) (pullbackSnd φ φ) (pullback_condition φ φ)
      rw [Category.comp_id] at h1 h2
      exact h1.symm.trans h2
    refine Subtype.ext ?_
    rcases hx with hx_irr | hx_unit <;> rcases hy with hy_irr | hy_unit
    · let p : pullbackObj φ φ :=
        ⟨(x, y), by
          rw [pullbackSubmonoid_def]
          exact Submonoid.subset_closure
            (Or.inl (mem_pullbackAtomSet_iff.mpr ⟨hx_irr, hy_irr, hxy⟩))⟩
      exact (pullbackFst_apply φ φ p).symm.trans
        ((ConcreteCategory.congr_hom hproj_eq p).trans (pullbackSnd_apply φ φ p))
    · exact absurd (hxy ▸ φ.isUnit_map_iff.mpr hy_unit) (φ.map_irreducible hx_irr).not_isUnit
    · exact absurd (hxy.symm ▸ φ.isUnit_map_iff.mpr hx_unit) (φ.map_irreducible hy_irr).not_isUnit
    · let p : pullbackObj φ φ :=
        ⟨(x, y), by
          rw [pullbackSubmonoid_def]
          exact Submonoid.subset_closure
            (Or.inr (mem_pullbackUnitSet_iff.mpr ⟨hx_unit, hy_unit, hxy⟩))⟩
      exact (pullbackFst_apply φ φ p).symm.trans
        ((ConcreteCategory.congr_hom hproj_eq p).trans (pullbackSnd_apply φ φ p))
  · intro hinj
    exact (mono_iff_isPullback_id φ).mp ((mono_iff φ).mpr hinj)

end EpiAndMono

/-! ### Completeness of `AtoMon` and Non-Preservation of Limits -/

section Completeness

/-- The category `AtoMon` is complete: it has all small limits, constructed from arbitrary small
products and equalizers. -/
instance instHasLimits : HasLimitsOfSize.{u, u} AtoMon.{u} :=
  has_limits_of_hasEqualizers_and_products

/-- Contrary to colimits, `AtoMon.incl` does not preserve the terminal object (empty product):
`terminalObj` has three elements `{1, a, 0}`, whereas a terminal object in `MonCat` is
subsingleton. -/
theorem not_preservesTerminal_incl :
    ¬PreservesLimit (Functor.empty.{0} AtoMon.{u}) incl.{u} := by
  intro hpres
  let hterm : IsTerminal (incl.obj terminalObj.{u}) :=
    IsTerminal.isTerminalObj incl.{u} terminalObj.{u} terminalObjIsTerminal
  have heq : 𝟙 (incl.obj terminalObj.{u}) = MonCat.ofHom 1 :=
    hterm.hom_ext _ _
  have hval := congrArg (fun f : incl.obj terminalObj.{u} ⟶ incl.obj terminalObj.{u} ↦
    (f (ULift.up TermAtoMon.atom)).down) heq
  change TermAtoMon.atom = TermAtoMon.one at hval
  cases hval

/-- `AtoMon.incl` does not preserve binary products: in `AtoMon`, every element of a product whose
second projection is a unit must itself be a unit, whereas direct products in `MonCat` allow
`(atom, 1)`. -/
theorem not_preservesBinaryProducts_incl :
    ¬PreservesLimitsOfShape (Discrete WalkingPair) incl.{u} := by
  intro hpres
  have : PreservesLimitsOfShape (Discrete (ULift.{u} WalkingPair)) incl.{u} :=
    preservesLimitsOfShape_of_equiv
      (Discrete.equivalence (Equiv.ulift (α := WalkingPair)).symm) incl.{u}
  let F := pairFamily terminalObj.{u} terminalObj.{u}
  let hl_fan : IsLimit (Fan.mk (incl.obj (prodObj F)) fun j ↦ incl.map (prodProj F j)) :=
    (isLimitMapConeFanMkEquiv incl.{u} F (prodProj F))
      (isLimitOfPreserves incl.{u} (prodFanIsLimit F))
  let φ : ∀ j : ULift.{u} WalkingPair, incl.obj terminalObj.{u} ⟶ incl.obj (F j)
    | ⟨.left⟩ => 𝟙 (incl.obj terminalObj.{u})
    | ⟨.right⟩ => MonCat.ofHom 1
  let ℓ : incl.obj terminalObj.{u} ⟶ incl.obj (prodObj F) := Fan.IsLimit.lift hl_fan φ
  have hL : ℓ ≫ incl.map (prodProj F ⟨.left⟩) = 𝟙 (incl.obj terminalObj.{u}) :=
    Fan.IsLimit.fac hl_fan φ ⟨.left⟩
  have hR : ℓ ≫ incl.map (prodProj F ⟨.right⟩) = MonCat.ofHom 1 :=
    Fan.IsLimit.fac hl_fan φ ⟨.right⟩
  let a : terminalObj.{u} := ULift.up TermAtoMon.atom
  have hπR : prodProj F ⟨.right⟩ (ℓ a) = 1 :=
    congrArg (fun m : incl.obj terminalObj.{u} ⟶ incl.obj terminalObj.{u} ↦ m a) hR
  have hπL : prodProj F ⟨.left⟩ (ℓ a) = a :=
    congrArg (fun m : incl.obj terminalObj.{u} ⟶ incl.obj terminalObj.{u} ↦ m a) hL
  have hu_la : IsUnit (ℓ a) :=
    (prodProj F ⟨.right⟩).isUnit_map_iff.mp (hπR ▸ isUnit_one)
  have hu_a : IsUnit a := hπL ▸ (prodProj F ⟨.left⟩).isUnit_map_iff.mpr hu_la
  have hu_atom : IsUnit TermAtoMon.atom :=
    (MulEquiv.isUnit_map (MulEquiv.ulift (α := TermAtoMon))).mpr hu_a
  simp at hu_atom

/-- `AtoMon.incl` does not preserve all small limits. -/
theorem not_preservesLimits_incl : ¬PreservesLimitsOfSize.{u, u} incl.{u} := by
  intro _
  have : PreservesLimitsOfShape (Discrete WalkingPair) incl.{u} :=
    preservesLimitsOfShape_of_equiv
      (Discrete.equivalence (Equiv.ulift (α := WalkingPair))) incl.{u}
  exact not_preservesBinaryProducts_incl.{u} inferInstance

end Completeness

end AtoMon

end Papers.arxiv_2502_06610
