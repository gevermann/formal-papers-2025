module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivia Caramello, Axel Osmond, "Morphisms
   and comorphisms of sites I -- Double categories of sites", arXiv:2505.08766,
   https://arxiv.org/abs/2505.08766, DOI: https://doi.org/10.1007/s10485-026-09853-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08766.Defs
public import PaperLib.CategoryTheory.HigherDimensional.DoubleCategory
public import PaperLib.CategoryTheory.Bicategory.StrictTwoFunctor
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Sections 4.1–4.3: Sites as a Double Category of Coalgebras

Formalization of Sections 4.1–4.3 of Caramello–Osmond (*Morphisms and comorphisms of sites I --
Double categories of sites*, `arXiv:2505.08766`): Section 4.1 (coalgebra double category
`CoalgebraDouble`, Prop. 4.1.2, `TwoComonad`), Section 4.2 (`CofreeSite`, Lemma 4.2.3, pointwise
laws, Case-2 refutations of Lemma 4.2.4 & Prop. 4.2.5), and Section 4.3 (Props. 4.3.1, 4.3.3,
4.3.4, Remark 4.3.5, Prop. 4.3.7). Section 4.4 continues in `IndexedCoalgebras.lean`. Standard
Lean axioms only.
-/

public section
namespace Papers.arxiv_2505_08766
open CategoryTheory Bicategory StrictDoubleCategory
universe w v v₁ v₂ u u₁ u₂

/-! ## Section 4.1: Double category of coalgebras -/
section DoubleCategoryOfCoalgebras
variable {K : Type u} [Bicategory.{w, v} K]

section StrictHelpers
private lemma s_wL_eq {a b c : K} (f : a ⟶ b) {g h : b ⟶ c} (η : g = h) :
    f ◁ eqToHom η = eqToHom (congrArg (f ≫ ·) η) := by
  subst η; simp only [eqToHom_refl, whiskerLeft_id]
private lemma s_eq_wR {a b c : K} {f g : a ⟶ b} (η : f = g) (h : b ⟶ c) :
    eqToHom η ▷ h = eqToHom (congrArg (· ≫ h) η) := by
  subst η; simp only [eqToHom_refl, id_whiskerRight]
private lemma s_wR_congr {a b c : K} {f g : a ⟶ b} (α : f ⟶ g) {h h' : b ⟶ c} (hh : h = h') :
    α ▷ h = eqToHom (by rw [hh]) ≫ (α ▷ h') ≫ eqToHom (by rw [hh]) := by
  subst hh; simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
private lemma s_map₂_wL (F : StrictPseudofunctor K K) {a b c : K} (f : a ⟶ b) {g g' : b ⟶ c}
    (η : g ⟶ g') : F.map₂ (f ◁ η) = eqToHom (F.map_comp f g) ≫ (F.map f ◁ F.map₂ η) ≫
      eqToHom (F.map_comp f g').symm := by
  rw [F.map₂_whisker_left, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso]; rfl
private lemma s_map₂_wR (F : StrictPseudofunctor K K) {a b c : K} {f f' : a ⟶ b} (η : f ⟶ f')
    (g : b ⟶ c) : F.map₂ (η ▷ g) = eqToHom (F.map_comp f g) ≫ (F.map₂ η ▷ F.map g) ≫
      eqToHom (F.map_comp f' g).symm := by
  rw [F.map₂_whisker_right, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso]; rfl
private lemma strip_eqToHom {a b : K} {f₁ f₂ g₁ g₂ k₁ k₂ : a ⟶ b} {h₁ : f₁ = f₂} {h₂ : g₁ = g₂}
    {h₃ : k₁ = k₂} {A : f₂ ⟶ g₁} {B : g₂ ⟶ k₁} {Y : f₁ ⟶ k₂}
    (h : eqToHom h₁ ≫ A ≫ eqToHom h₂ ≫ B ≫ eqToHom h₃ = Y) :
    A ≫ eqToHom h₂ ≫ B = eqToHom h₁.symm ≫ Y ≫ eqToHom h₃.symm := by
  subst h₁ h₂ h₃; simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h
variable [Bicategory.Strict K]
open Bicategory.Strict
private lemma s_id_wL {a b : K} {f g : a ⟶ b} (α : f ⟶ g) :
    𝟙 a ◁ α = eqToHom (id_comp f) ≫ α ≫ eqToHom (id_comp g).symm := by
  rw [id_whiskerLeft, leftUnitor_eqToIso, leftUnitor_eqToIso]; rfl
private lemma s_wR_id {a b : K} {f g : a ⟶ b} (α : f ⟶ g) :
    α ▷ 𝟙 b = eqToHom (comp_id f) ≫ α ≫ eqToHom (comp_id g).symm := by
  rw [whiskerRight_id, rightUnitor_eqToIso, rightUnitor_eqToIso]; rfl
private lemma s_c_wL {a b c d : K} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (α : h ⟶ h') :
    (f ≫ g) ◁ α = eqToHom (assoc f g h) ≫ (f ◁ g ◁ α) ≫ eqToHom (assoc f g h').symm := by
  rw [comp_whiskerLeft, associator_eqToIso, associator_eqToIso]; rfl
private lemma s_wR_c {a b c d : K} {f f' : a ⟶ b} (α : f ⟶ f') (g : b ⟶ c) (h : c ⟶ d) :
    α ▷ (g ≫ h) = eqToHom (assoc f g h).symm ≫ ((α ▷ g) ▷ h) ≫ eqToHom (assoc f' g h) := by
  rw [whiskerRight_comp, associator_eqToIso, associator_eqToIso]; rfl
private lemma s_wR_wR {a b c d : K} {f f' : a ⟶ b} (α : f ⟶ f') (g : b ⟶ c) (h : c ⟶ d) :
    (α ▷ g) ▷ h = eqToHom (assoc f g h) ≫ (α ▷ (g ≫ h)) ≫ eqToHom (assoc f' g h).symm := by
  rw [s_wR_c]; simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, Category.id_comp]
private lemma s_w_a {a b c d : K} (f : a ⟶ b) {g g' : b ⟶ c} (α : g ⟶ g') (h : c ⟶ d) :
    (f ◁ α) ▷ h = eqToHom (assoc f g h) ≫ (f ◁ (α ▷ h)) ≫ eqToHom (assoc f g' h).symm := by
  rw [whisker_assoc, associator_eqToIso, associator_eqToIso]; rfl
end StrictHelpers

variable [Bicategory.Strict K]
/-- A copointed 2-endofunctor `(T, ε)` on a strict 2-category `L`. -/
structure CopointedTwoEndofunctor (L : Type u) [Bicategory.{w, v} L] [Bicategory.Strict L] where
  /-- Underlying strict 2-endofunctor. -/
  T : StrictPseudofunctor L L
  /-- Counit strict 2-natural transformation `ε : T ⇒ id_L`. -/
  counit : StrictPseudofunctor.TwoNatTrans T (StrictPseudofunctor.id L)
/-- Typed component `ε_a : T a ⟶ a` of a copointed 2-endofunctor's counit. -/
abbrev CopointedTwoEndofunctor.counitApp (T : CopointedTwoEndofunctor K) (a : K) :
    T.T.obj a ⟶ a := T.counit.app a
lemma CopointedTwoEndofunctor.counitApp_naturality₁ (T : CopointedTwoEndofunctor K) {a b : K}
    (f : a ⟶ b) : T.T.map f ≫ T.counitApp b = T.counitApp a ≫ f := T.counit.naturality₁ f
/-- A strict coalgebra `(C, γ)` for a copointed 2-endofunctor `(T, ε)`. -/
structure StrictCoalgebra (T : CopointedTwoEndofunctor K) where
  /-- Underlying object in `K`. -/
  carrier : K
  /-- Coaction 1-morphism `γ : C ⟶ T C`. -/
  coact : carrier ⟶ T.T.obj carrier
  /-- Counit retraction `γ ≫ ε_C = 𝟙 C`. -/
  counit_coact : coact ≫ T.counitApp carrier = 𝟙 carrier
lemma lax_counit_eq {T : CopointedTwoEndofunctor K} {A B : StrictCoalgebra T}
    (f : A.carrier ⟶ B.carrier) :
    (f ≫ B.coact) ≫ T.counitApp B.carrier = (A.coact ≫ T.T.map f) ≫ T.counitApp B.carrier := by
  rw [Strict.assoc, B.counit_coact, Strict.comp_id, Strict.assoc,
    T.counitApp_naturality₁ f, ← Strict.assoc, A.counit_coact, Strict.id_comp]
/-- A lax morphism `(f, φ) : A ⟶ B` of strict `T`-coalgebras (Definition 4.1.1). -/
structure LaxCoalgebraHom {T : CopointedTwoEndofunctor K} (A B : StrictCoalgebra T) where
  /-- Underlying 1-morphism `f : A ⟶ B`. -/
  hom : A.carrier ⟶ B.carrier
  /-- Lax structure 2-cell `φ : f ≫ B.coact ⟶ A.coact ≫ T.map f`. -/
  cell : hom ≫ B.coact ⟶ A.coact ≫ T.T.map hom
  /-- Counit coherence: whiskering `φ` with `ε_B` equals the identity on `f`. -/
  counit_coherence : cell ▷ T.counitApp B.carrier = eqToHom (lax_counit_eq hom)
/-- A colax morphism `(h, η) : A ⟶ B` of strict `T`-coalgebras (Definition 4.1.1). -/
structure ColaxCoalgebraHom {T : CopointedTwoEndofunctor K} (A B : StrictCoalgebra T) where
  /-- Underlying 1-morphism `h : A ⟶ B`. -/
  hom : A.carrier ⟶ B.carrier
  /-- Colax structure 2-cell `η : A.coact ≫ T.map h ⟶ h ≫ B.coact`. -/
  cell : A.coact ≫ T.T.map hom ⟶ hom ≫ B.coact
  /-- Counit coherence: whiskering `η` with `ε_B` equals the identity on `h`. -/
  counit_coherence : cell ▷ T.counitApp B.carrier = eqToHom (lax_counit_eq hom).symm

namespace LaxCoalgebraHom
variable {T : CopointedTwoEndofunctor K} {A B C D : StrictCoalgebra T}
lemma ext_heq {f g : LaxCoalgebraHom A B} (hhom : f.hom = g.hom) (hcell : HEq f.cell g.cell) :
    f = g := by cases f; cases g; dsimp only at hhom hcell; subst hhom; cases hcell; rfl
/-- Identity lax morphism on a strict coalgebra. -/
abbrev id (A : StrictCoalgebra T) : LaxCoalgebraHom A A where
  hom := 𝟙 A.carrier; cell := eqToHom (by rw [Strict.id_comp, T.T.map_id, Strict.comp_id])
  counit_coherence := by simp only [s_eq_wR]
/-- Diagrammatic composition of lax morphisms of strict coalgebras. -/
abbrev comp (f : LaxCoalgebraHom A B) (g : LaxCoalgebraHom B C) : LaxCoalgebraHom A C where
  hom := f.hom ≫ g.hom
  cell := eqToHom (Strict.assoc f.hom g.hom C.coact) ≫ (f.hom ◁ g.cell) ≫
    eqToHom (Strict.assoc f.hom B.coact (T.T.map g.hom)).symm ≫ (f.cell ▷ T.T.map g.hom) ≫
    eqToHom (by rw [Strict.assoc, T.T.map_comp])
  counit_coherence := by
    simp only [comp_whiskerRight, s_eq_wR, s_w_a, g.counit_coherence, s_wL_eq,
      eqToHom_trans_assoc, eqToHom_trans]
    rw [s_wR_wR, s_wR_congr f.cell (T.counitApp_naturality₁ g.hom)]
    simp only [s_wR_c, f.counit_coherence, s_eq_wR, eqToHom_trans]
lemma id_comp (f : LaxCoalgebraHom A B) : (id A).comp f = f :=
  ext_heq (Strict.id_comp f.hom) <| (conj_eqToHom_iff_heq _ f.cell
    (by dsimp only [id, comp]; rw [Strict.id_comp])
    (by dsimp only [id, comp]; rw [Strict.id_comp])).mp <| by
  simp only [id, comp, s_id_wL, s_eq_wR, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
lemma comp_id (f : LaxCoalgebraHom A B) : f.comp (id B) = f :=
  ext_heq (Strict.comp_id f.hom) <| (conj_eqToHom_iff_heq _ f.cell
    (by dsimp only [id, comp]; rw [Strict.comp_id])
    (by dsimp only [id, comp]; rw [Strict.comp_id])).mp <| by
  dsimp only [id, comp]; rw [s_wR_congr f.cell (T.T.map_id B.carrier)]
  simp only [s_wL_eq, s_wR_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
lemma comp_assoc (f : LaxCoalgebraHom A B) (g : LaxCoalgebraHom B C) (h : LaxCoalgebraHom C D) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  ext_heq (Strict.assoc f.hom g.hom h.hom) <| (conj_eqToHom_iff_heq _ _
    (by dsimp only [comp]; rw [Strict.assoc f.hom g.hom h.hom])
    (by dsimp only [comp]; rw [Strict.assoc f.hom g.hom h.hom])).mp <| by
  dsimp only [comp]; rw [s_wR_congr f.cell (T.T.map_comp g.hom h.hom)]
  simp only [s_c_wL, comp_whiskerRight, whiskerLeft_comp, s_eq_wR, s_wL_eq, s_w_a, s_wR_c,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
end LaxCoalgebraHom

namespace ColaxCoalgebraHom
variable {T : CopointedTwoEndofunctor K} {A B C D : StrictCoalgebra T}
lemma ext_heq {f g : ColaxCoalgebraHom A B} (hhom : f.hom = g.hom) (hcell : HEq f.cell g.cell) :
    f = g := by cases f; cases g; dsimp only at hhom hcell; subst hhom; cases hcell; rfl
/-- Identity colax morphism on a strict coalgebra. -/
abbrev id (A : StrictCoalgebra T) : ColaxCoalgebraHom A A where
  hom := 𝟙 A.carrier; cell := eqToHom (by rw [T.T.map_id, Strict.comp_id, Strict.id_comp])
  counit_coherence := by simp only [s_eq_wR]
/-- Diagrammatic composition of colax morphisms of strict coalgebras. -/
abbrev comp (f : ColaxCoalgebraHom A B) (g : ColaxCoalgebraHom B C) : ColaxCoalgebraHom A C where
  hom := f.hom ≫ g.hom
  cell := eqToHom (by rw [T.T.map_comp, ← Strict.assoc]) ≫ (f.cell ▷ T.T.map g.hom) ≫
    eqToHom (Strict.assoc f.hom B.coact (T.T.map g.hom)) ≫ (f.hom ◁ g.cell) ≫
    eqToHom (Strict.assoc f.hom g.hom C.coact).symm
  counit_coherence := by
    simp only [comp_whiskerRight, s_eq_wR, s_w_a, g.counit_coherence, s_wL_eq, eqToHom_trans]
    rw [s_wR_wR, s_wR_congr f.cell (T.counitApp_naturality₁ g.hom)]
    simp only [s_wR_c, f.counit_coherence, s_eq_wR, eqToHom_trans]
lemma id_comp (f : ColaxCoalgebraHom A B) : (id A).comp f = f :=
  ext_heq (Strict.id_comp f.hom) <| (conj_eqToHom_iff_heq _ f.cell
    (by dsimp only [id, comp]; rw [Strict.id_comp])
    (by dsimp only [id, comp]; rw [Strict.id_comp])).mp <| by
  simp only [id, comp, s_id_wL, s_eq_wR, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
lemma comp_id (f : ColaxCoalgebraHom A B) : f.comp (id B) = f :=
  ext_heq (Strict.comp_id f.hom) <| (conj_eqToHom_iff_heq _ f.cell
    (by dsimp only [id, comp]; rw [Strict.comp_id])
    (by dsimp only [id, comp]; rw [Strict.comp_id])).mp <| by
  dsimp only [id, comp]; rw [s_wR_congr f.cell (T.T.map_id B.carrier)]
  simp only [s_wL_eq, s_wR_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
lemma comp_assoc (f : ColaxCoalgebraHom A B) (g : ColaxCoalgebraHom B C)
    (h : ColaxCoalgebraHom C D) : (f.comp g).comp h = f.comp (g.comp h) :=
  ext_heq (Strict.assoc f.hom g.hom h.hom) <| (conj_eqToHom_iff_heq _ _
    (by dsimp only [comp]; rw [Strict.assoc f.hom g.hom h.hom])
    (by dsimp only [comp]; rw [Strict.assoc f.hom g.hom h.hom])).mp <| by
  dsimp only [comp]; rw [s_wR_congr f.cell (T.T.map_comp g.hom h.hom)]
  simp only [s_c_wL, comp_whiskerRight, whiskerLeft_comp, s_eq_wR, s_wL_eq, s_w_a, s_wR_c,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
end ColaxCoalgebraHom

/-- Wrapper type for the strict double category `T-coAlg` of strict `T`-coalgebras (Prop. 4.1.2). -/
@[ext] structure CoalgebraDouble (T : CopointedTwoEndofunctor K) where
  /-- Wrap a strict coalgebra as an object of `CoalgebraDouble T`. -/
  of ::
  /-- Underlying strict coalgebra. -/
  as : StrictCoalgebra T
/-- A coherent lax square in `CoalgebraDouble T` (Remark 4.1.3). -/
@[ext] structure CoalgebraSq {T : CopointedTwoEndofunctor K} {A B A' B' : StrictCoalgebra T}
    (f : LaxCoalgebraHom A B) (u : ColaxCoalgebraHom A A')
    (v : ColaxCoalgebraHom B B') (g : LaxCoalgebraHom A' B') where
  /-- Underlying 2-cell `ψ : f ≫ v ⟶ u ≫ g` in `K`. -/
  cell : f.hom ≫ v.hom ⟶ u.hom ≫ g.hom
  /-- Coherence pasting equation intertwining `φ, η, χ, κ` with `T ψ`. -/
  coherence :
    (f.cell ▷ T.T.map v.hom) ≫ eqToHom (by rw [Strict.assoc, ← T.T.map_comp]) ≫
      (A.coact ◁ T.T.map₂ cell) ≫ eqToHom (by rw [T.T.map_comp, ← Strict.assoc]) ≫
      (u.cell ▷ T.T.map g.hom) =
    eqToHom (Strict.assoc f.hom B.coact (T.T.map v.hom)) ≫ (f.hom ◁ v.cell) ≫
      eqToHom (Strict.assoc f.hom v.hom B'.coact).symm ≫ (cell ▷ B'.coact) ≫
      eqToHom (Strict.assoc u.hom g.hom B'.coact) ≫ (u.hom ◁ g.cell) ≫
      eqToHom (Strict.assoc u.hom A'.coact (T.T.map g.hom)).symm
private lemma coalgebraSq_heq {T : CopointedTwoEndofunctor K} {A B A' B' : StrictCoalgebra T}
    {f₁ f₂ : LaxCoalgebraHom A B} {u₁ u₂ : ColaxCoalgebraHom A A'}
    {v₁ v₂ : ColaxCoalgebraHom B B'} {g₁ g₂ : LaxCoalgebraHom A' B'}
    (hf : f₁ = f₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hg : g₁ = g₂)
    {α : CoalgebraSq f₁ u₁ v₁ g₁} {β : CoalgebraSq f₂ u₂ v₂ g₂}
    (hcell : HEq α.cell β.cell) : HEq α β := by
  subst hf hu hv hg; exact heq_of_eq (CoalgebraSq.ext (eq_of_heq hcell))

namespace CoalgebraDouble
/-- Vertical category of strict coalgebras and colax morphisms. -/
@[instance_reducible] noncomputable instance instCategory (T : CopointedTwoEndofunctor K) :
    Category (CoalgebraDouble T) where
  Hom A B := ColaxCoalgebraHom A.as B.as; id A := ColaxCoalgebraHom.id A.as
  comp u v := u.comp v; id_comp := ColaxCoalgebraHom.id_comp
  comp_id := ColaxCoalgebraHom.comp_id; assoc := ColaxCoalgebraHom.comp_assoc
/-- Proposition 4.1.2: Strict coalgebras, lax morphisms (horizontally), colax morphisms
(vertically), and coherent lax squares form a strict double category `CoalgebraDouble T`. -/
noncomputable instance instStrictDoubleCategory (T : CopointedTwoEndofunctor K) :
    StrictDoubleCategory (CoalgebraDouble T) where
  Pro A B := LaxCoalgebraHom A.as B.as; hId A := LaxCoalgebraHom.id A.as; hComp f g := f.comp g
  hId_hComp := LaxCoalgebraHom.id_comp; hComp_hId := LaxCoalgebraHom.comp_id
  hComp_assoc := LaxCoalgebraHom.comp_assoc; Sq f u v g := CoalgebraSq f u v g
  vIdSq f := ⟨eqToHom ((Strict.comp_id f.hom).trans (Strict.id_comp f.hom).symm), by
    dsimp only [CategoryStruct.id, instCategory, ColaxCoalgebraHom.id]
    rw [PrelaxFunctor.map₂_eqToHom, s_wR_congr f.cell (T.T.map_id _)]
    simp only [s_wR_id, s_id_wL, s_wL_eq, s_eq_wR,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]⟩
  vCompSq {_ _ _ _ _ _ f₀ f₁ f₂ u₁ v₁ u₂ v₂} α β :=
    ⟨eqToHom (Strict.assoc f₀.hom v₁.hom v₂.hom).symm ≫ (α.cell ▷ v₂.hom) ≫
      eqToHom (Strict.assoc u₁.hom f₁.hom v₂.hom) ≫ (u₁.hom ◁ β.cell) ≫
      eqToHom (Strict.assoc u₁.hom u₂.hom f₂.hom).symm, by
      dsimp only [CategoryStruct.comp, instCategory, ColaxCoalgebraHom.comp]
      have h1 := congrArg (· ▷ T.T.map v₂.hom) α.coherence
      simp only [comp_whiskerRight, s_eq_wR, s_w_a,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at h1
      have h2 := congrArg (u₁.hom ◁ ·) β.coherence; simp only [whiskerLeft_comp, s_wL_eq] at h2
      have hexL := whisker_exchange u₁.cell (T.T.map₂ β.cell)
      rw [s_wR_congr u₁.cell (T.T.map_comp u₂.hom f₂.hom),
        s_wR_congr u₁.cell (T.T.map_comp f₁.hom v₂.hom)] at hexL
      simp only [s_c_wL, s_wR_c, Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hexL
      have hexL' := strip_eqToHom hexL
      have hexR := (whisker_exchange α.cell v₂.cell).symm
      simp only [s_c_wL, s_wR_c, Category.assoc, eqToHom_trans_assoc] at hexR
      have hexR' := strip_eqToHom hexR
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hexL' hexR'
      rw [s_wR_congr f₀.cell (T.T.map_comp v₁.hom v₂.hom)]
      simp only [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_eqToHom, s_map₂_wR, s_map₂_wL,
        whiskerLeft_comp, comp_whiskerRight, s_wL_eq, s_eq_wR, s_w_a, s_c_wL, s_wR_c,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      rw [reassoc_of% hexL']; simp only [eqToHom_trans_assoc]; rw [reassoc_of% h1]
      simp only [eqToHom_trans_assoc]; rw [reassoc_of% h2]
      simp only [eqToHom_trans_assoc, eqToHom_trans]; rw [reassoc_of% hexR']
      simp only [eqToHom_trans_assoc]⟩
  vIdSq_vCompSq {_ _ _ _ _ _ u v} α := by
    refine coalgebraSq_heq rfl (ColaxCoalgebraHom.id_comp u)
      (ColaxCoalgebraHom.id_comp v) rfl <| (conj_eqToHom_iff_heq _ α.cell
        (by dsimp only [CategoryStruct.id, CategoryStruct.comp, instCategory,
              ColaxCoalgebraHom.id, ColaxCoalgebraHom.comp]; rw [Strict.id_comp])
        (by dsimp only [CategoryStruct.id, CategoryStruct.comp, instCategory,
              ColaxCoalgebraHom.id, ColaxCoalgebraHom.comp]; rw [Strict.id_comp])).mp ?_
    simp only [CategoryStruct.id, CategoryStruct.comp, ColaxCoalgebraHom.id,
      ColaxCoalgebraHom.comp, s_eq_wR, s_id_wL, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  vCompSq_vIdSq {_ _ _ _ _ _ u v} α := by
    refine coalgebraSq_heq rfl (ColaxCoalgebraHom.comp_id u)
      (ColaxCoalgebraHom.comp_id v) rfl <| (conj_eqToHom_iff_heq _ α.cell
        (by dsimp only [CategoryStruct.id, CategoryStruct.comp, instCategory,
              ColaxCoalgebraHom.id, ColaxCoalgebraHom.comp]; rw [Strict.comp_id])
        (by dsimp only [CategoryStruct.id, CategoryStruct.comp, instCategory,
              ColaxCoalgebraHom.id, ColaxCoalgebraHom.comp]; rw [Strict.comp_id])).mp ?_
    simp only [CategoryStruct.id, CategoryStruct.comp, ColaxCoalgebraHom.id,
      ColaxCoalgebraHom.comp, s_wL_eq, s_wR_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  vCompSq_assoc {_ _ _ _ _ _ _ _ _ _ _ _ u₀ v₀ u₁ v₁ u₂ v₂} α β γ := by
    refine coalgebraSq_heq rfl (ColaxCoalgebraHom.comp_assoc u₀ u₁ u₂)
      (ColaxCoalgebraHom.comp_assoc v₀ v₁ v₂) rfl <| (conj_eqToHom_iff_heq _ _
        (by dsimp only [CategoryStruct.comp, instCategory, ColaxCoalgebraHom.comp]
            rw [Strict.assoc v₀.hom v₁.hom v₂.hom])
        (by dsimp only [CategoryStruct.comp, instCategory, ColaxCoalgebraHom.comp]
            rw [Strict.assoc u₀.hom u₁.hom u₂.hom])).mp ?_
    simp only [CategoryStruct.comp, ColaxCoalgebraHom.comp, comp_whiskerRight,
      whiskerLeft_comp, s_eq_wR, s_wL_eq, s_w_a, s_wR_c, s_c_wL,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  hIdSq u := ⟨eqToHom ((Strict.id_comp u.hom).trans (Strict.comp_id u.hom).symm), by
    dsimp only [LaxCoalgebraHom.id]
    rw [PrelaxFunctor.map₂_eqToHom, s_wR_congr u.cell (T.T.map_id _)]
    simp only [s_wR_id, s_id_wL, s_wL_eq, s_eq_wR,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]⟩
  hIdSq_id _ := CoalgebraSq.ext rfl
  hIdSq_comp _ _ := CoalgebraSq.ext (by
    simp only [LaxCoalgebraHom.id, s_eq_wR, s_wL_eq, eqToHom_trans])
  hCompSq {_ _ _ _ _ _ f g f' g' u v w} α γ :=
    ⟨eqToHom (Strict.assoc f.hom g.hom w.hom) ≫ (f.hom ◁ γ.cell) ≫
      eqToHom (Strict.assoc f.hom v.hom g'.hom).symm ≫ (α.cell ▷ g'.hom) ≫
      eqToHom (Strict.assoc u.hom f'.hom g'.hom), by
      dsimp only [LaxCoalgebraHom.comp]
      have h1 := congrArg (f.hom ◁ ·) γ.coherence; simp only [whiskerLeft_comp, s_wL_eq] at h1
      have h2 := congrArg (· ▷ T.T.map g'.hom) α.coherence
      simp only [comp_whiskerRight, s_eq_wR, s_w_a,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at h2
      have hexL := (whisker_exchange f.cell (T.T.map₂ γ.cell)).symm
      rw [s_wR_congr f.cell (T.T.map_comp g.hom w.hom),
        s_wR_congr f.cell (T.T.map_comp v.hom g'.hom)] at hexL
      simp only [s_c_wL, s_wR_c, Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hexL
      have hexL' := strip_eqToHom hexL
      have hexR := whisker_exchange α.cell g'.cell
      simp only [s_c_wL, s_wR_c, Category.assoc, eqToHom_trans_assoc] at hexR
      have hexR' := strip_eqToHom hexR
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hexL' hexR'
      rw [s_wR_congr u.cell (T.T.map_comp f'.hom g'.hom)]
      simp only [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_eqToHom, s_map₂_wR, s_map₂_wL,
        whiskerLeft_comp, comp_whiskerRight, s_wL_eq, s_eq_wR, s_w_a, s_c_wL, s_wR_c,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      rw [reassoc_of% hexL']; simp only [eqToHom_trans_assoc]; rw [reassoc_of% h2]
      simp only [eqToHom_trans_assoc, eqToHom_trans]; rw [reassoc_of% h1]
      simp only [eqToHom_trans_assoc]; rw [reassoc_of% hexR']
      simp only [eqToHom_trans_assoc]⟩
  hIdSq_hCompSq {_ _ _ _ f f' _ _} α := by
    refine coalgebraSq_heq (LaxCoalgebraHom.id_comp f) rfl rfl
      (LaxCoalgebraHom.id_comp f') <| (conj_eqToHom_iff_heq _ α.cell
        (by dsimp only [LaxCoalgebraHom.id, LaxCoalgebraHom.comp]; rw [Strict.id_comp])
        (by dsimp only [LaxCoalgebraHom.id, LaxCoalgebraHom.comp]; rw [Strict.id_comp])).mp ?_
    simp only [LaxCoalgebraHom.id, LaxCoalgebraHom.comp, s_id_wL, s_eq_wR,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  hCompSq_hIdSq {_ _ _ _ f f' _ _} α := by
    refine coalgebraSq_heq (LaxCoalgebraHom.comp_id f) rfl rfl
      (LaxCoalgebraHom.comp_id f') <| (conj_eqToHom_iff_heq _ α.cell
        (by dsimp only [LaxCoalgebraHom.id, LaxCoalgebraHom.comp]; rw [Strict.comp_id])
        (by dsimp only [LaxCoalgebraHom.id, LaxCoalgebraHom.comp]; rw [Strict.comp_id])).mp ?_
    simp only [LaxCoalgebraHom.id, LaxCoalgebraHom.comp, s_wL_eq, s_wR_id,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  hCompSq_assoc {_ _ _ _ _ _ _ _ f g h f' g' h' _ _ _ _} α β γ := by
    refine coalgebraSq_heq (LaxCoalgebraHom.comp_assoc f g h) rfl rfl
      (LaxCoalgebraHom.comp_assoc f' g' h') <| (conj_eqToHom_iff_heq _ _
        (by dsimp only [LaxCoalgebraHom.comp]; rw [Strict.assoc f.hom g.hom h.hom])
        (by dsimp only [LaxCoalgebraHom.comp]; rw [Strict.assoc f'.hom g'.hom h'.hom])).mp ?_
    simp only [LaxCoalgebraHom.comp, whiskerLeft_comp, comp_whiskerRight, s_wL_eq, s_eq_wR, s_w_a,
      s_c_wL, s_wR_c, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  hCompSq_vIdSq _ _ := CoalgebraSq.ext (by
    simp only [LaxCoalgebraHom.comp, s_wL_eq, s_eq_wR, eqToHom_trans])
  interchange α₁ α₂ γ₁ γ₂ := CoalgebraSq.ext <| by
    have hex := whisker_exchange α₁.cell γ₂.cell
    simp only [s_c_wL, s_wR_c, Category.assoc, eqToHom_trans_assoc] at hex
    have hex' := strip_eqToHom hex
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hex'
    simp only [LaxCoalgebraHom.comp, whiskerLeft_comp, comp_whiskerRight, s_wL_eq, s_eq_wR, s_w_a,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [reassoc_of% hex']; simp only [eqToHom_trans_assoc]
end CoalgebraDouble

/-- A strict 2-comonad `(T, ε, δ)` on a strict 2-category `L` (Definition 4.1.4). -/
structure TwoComonad (L : Type u) [Bicategory.{w, v} L] [Bicategory.Strict L] extends
    CopointedTwoEndofunctor L where
  /-- Comultiplication strict 2-natural transformation `δ : T ⇒ T ∘ T`. -/
  comul : StrictPseudofunctor.TwoNatTrans T (T.comp T)
  /-- Left counit axiom `δ_a ≫ ε_{T a} = 𝟙 (T a)`. -/
  counit_left (a : L) :
    (comul.app a : T.obj a ⟶ T.obj (T.obj a)) ≫ counit.app (T.obj a) = 𝟙 (T.obj a)
  /-- Right counit axiom `δ_a ≫ T(ε_a) = 𝟙 (T a)`. -/
  counit_right (a : L) :
    (comul.app a : T.obj a ⟶ T.obj (T.obj a)) ≫ T.map (counit.app a) = 𝟙 (T.obj a)
  /-- Strict coassociativity `δ_a ≫ δ_{T a} = δ_a ≫ T(δ_a)`. -/
  coassoc (a : L) :
    (comul.app a : T.obj a ⟶ T.obj (T.obj a)) ≫
      (comul.app (T.obj a) : T.obj (T.obj a) ⟶ T.obj (T.obj (T.obj a))) =
    (comul.app a : T.obj a ⟶ T.obj (T.obj a)) ≫ T.map (comul.app a : T.obj a ⟶ T.obj (T.obj a))
/-- Typed component `δ_a : T a ⟶ T (T a)` of a 2-comonad's comultiplication. -/
abbrev TwoComonad.comulApp (M : TwoComonad K) (a : K) : M.T.obj a ⟶ M.T.obj (M.T.obj a) :=
  M.comul.app a
lemma TwoComonad.comulApp_counit_left (M : TwoComonad K) (a : K) :
    M.comulApp a ≫ M.counitApp (M.T.obj a) = 𝟙 (M.T.obj a) := M.counit_left a
lemma TwoComonad.comulApp_counit_right (M : TwoComonad K) (a : K) :
    M.comulApp a ≫ M.T.map (M.counitApp a) = 𝟙 (M.T.obj a) := M.counit_right a
lemma TwoComonad.comulApp_coassoc (M : TwoComonad K) (a : K) :
    M.comulApp a ≫ M.comulApp (M.T.obj a) = M.comulApp a ≫ M.T.map (M.comulApp a) := M.coassoc a
lemma TwoComonad.comulApp_naturality₁ (M : TwoComonad K) {a b : K} (f : a ⟶ b) :
    M.T.map f ≫ M.comulApp b = M.comulApp a ≫ M.T.map (M.T.map f) := M.comul.naturality₁ f
/-- A strict coalgebra for a 2-comonad `M` (Definition 4.1.5). -/
structure StrictComonadCoalgebra (M : TwoComonad K) extends
    StrictCoalgebra M.toCopointedTwoEndofunctor where
  /-- Strict coassociativity `γ ≫ δ_C = γ ≫ T γ`. -/
  coassoc : coact ≫ M.comulApp carrier = coact ≫ M.T.map coact
/-- A normal lax coalgebra for a 2-comonad `M` (Definition 4.1.5). -/
structure NormalLaxComonadCoalgebra (M : TwoComonad K) extends
    StrictCoalgebra M.toCopointedTwoEndofunctor where
  /-- Coassociator 2-cell `λ : γ ≫ δ_C ⟶ γ ≫ T γ`. -/
  coassocCell : coact ≫ M.comulApp carrier ⟶ coact ≫ M.T.map coact
  /-- Left counit coherence for `coassocCell`. -/
  counit_left_coh : coassocCell ▷ M.counitApp (M.T.obj carrier) = eqToHom (by
    rw [Strict.assoc, M.comulApp_counit_left, Strict.comp_id, Strict.assoc,
      M.counitApp_naturality₁ coact, ← Strict.assoc, counit_coact, Strict.id_comp])
  /-- Right counit coherence for `coassocCell`. -/
  counit_right_coh : coassocCell ▷ M.T.map (M.counitApp carrier) = eqToHom (by
    rw [Strict.assoc, M.comulApp_counit_right, Strict.comp_id, Strict.assoc, ← M.T.map_comp,
      counit_coact, M.T.map_id, Strict.comp_id])
  /-- Coassociativity coherence for `coassocCell`. -/
  coassoc_coh :
    (coassocCell ▷ M.comulApp (M.T.obj carrier)) ≫
      eqToHom (by rw [Strict.assoc, M.comulApp_naturality₁ coact, ← Strict.assoc]) ≫
      (coassocCell ▷ M.T.map (M.T.map coact)) =
    eqToHom (by rw [Strict.assoc, M.comulApp_coassoc, ← Strict.assoc]) ≫
      (coassocCell ▷ M.T.map (M.comulApp carrier)) ≫
      eqToHom (by rw [Strict.assoc, ← M.T.map_comp]) ≫
      (coact ◁ M.T.map₂ coassocCell) ≫ eqToHom (by rw [M.T.map_comp, ← Strict.assoc])
/-- A lax morphism of strict `M`-coalgebras (Definition 4.1.6). -/
structure LaxComonadCoalgebraHom {M : TwoComonad K} (A B : StrictComonadCoalgebra M) extends
    LaxCoalgebraHom A.toStrictCoalgebra B.toStrictCoalgebra where
  /-- Comultiplication coherence for a lax morphism of comonad coalgebras. -/
  comul_coherence :
    (cell ▷ M.comulApp B.carrier) ≫ eqToHom (show (A.coact ≫ M.T.map hom) ≫ M.comulApp B.carrier =
        (A.coact ≫ M.T.map A.coact) ≫ M.T.map (M.T.map hom) by
      rw [Strict.assoc, M.comulApp_naturality₁ hom, ← Strict.assoc, A.coassoc]) =
    eqToHom (by rw [Strict.assoc, B.coassoc, ← Strict.assoc]) ≫ (cell ▷ M.T.map B.coact) ≫
      eqToHom (by rw [Strict.assoc, ← M.T.map_comp]) ≫ (A.coact ◁ M.T.map₂ cell) ≫
      eqToHom (show A.coact ≫ M.T.map (A.coact ≫ M.T.map hom) =
        (A.coact ≫ M.T.map A.coact) ≫ M.T.map (M.T.map hom) by rw [M.T.map_comp, ← Strict.assoc])
/-- A colax morphism of strict `M`-coalgebras (Definition 4.1.6). -/
structure ColaxComonadCoalgebraHom {M : TwoComonad K} (A B : StrictComonadCoalgebra M) extends
    ColaxCoalgebraHom A.toStrictCoalgebra B.toStrictCoalgebra where
  /-- Comultiplication coherence for a colax morphism of comonad coalgebras. -/
  comul_coherence :
    eqToHom (show (A.coact ≫ M.T.map A.coact) ≫ M.T.map (M.T.map hom) =
        (A.coact ≫ M.T.map hom) ≫ M.comulApp B.carrier by
      rw [← A.coassoc, Strict.assoc, ← M.comulApp_naturality₁ hom, ← Strict.assoc]) ≫
      (cell ▷ M.comulApp B.carrier) =
    eqToHom (show (A.coact ≫ M.T.map A.coact) ≫ M.T.map (M.T.map hom) =
        A.coact ≫ M.T.map (A.coact ≫ M.T.map hom) by rw [Strict.assoc, ← M.T.map_comp]) ≫
      (A.coact ◁ M.T.map₂ cell) ≫ eqToHom (by rw [M.T.map_comp, ← Strict.assoc]) ≫
      (cell ▷ M.T.map B.coact) ≫ eqToHom (by rw [Strict.assoc, ← B.coassoc, ← Strict.assoc])
end DoubleCategoryOfCoalgebras

/-! ## Section 4.2: The cofree site construction `𝕊` and refutation of comonad naturality -/

private lemma mem_transport_sieve {E : Type u} [Category.{v} E] {a b d : E} (h : a = b)
    (S : Sieve a) (w : d ⟶ b) : (h ▸ S : Sieve b) w ↔ S (w ≫ eqToHom h.symm) := by
  subst h; simp only [eqToHom_refl, Category.comp_id]
private lemma transport_filter_mem {E : Type u} [Category.{v} E] (F : (z : E) → SieveFilter z)
    {a b : E} (h : a = b) (S : Sieve b) (hS : (h.symm ▸ S : Sieve a) ∈ (F a).sieves) :
    S ∈ (F b).sieves := by subst h; exact hS

section CofreeSiteConstruction
section CofreeBasic
variable {C : Type u} [Category.{v} C]
/-- The maximal sieve filter containing all sieves on `X`. -/
@[expose] def SieveFilter.maximal (X : C) : SieveFilter X where
  sieves := Set.univ; top_mem := trivial; up_closed _ _ _ _ := trivial
/-- The minimal sieve filter containing only the maximal sieve `⊤`. -/
@[expose] def SieveFilter.minimal (X : C) : SieveFilter X where
  sieves := {⊤}; top_mem := rfl; up_closed _ _ hS hle := le_antisymm le_top (hS ▸ hle)
/-- Pullback of a sieve filter `F` along `u : b ⟶ c`. -/
@[expose] def filterPullback {b c : C} (u : b ⟶ c) (F : SieveFilter c) : SieveFilter b where
  sieves := { T : Sieve b | ∃ R ∈ F.sieves, R.pullback u ≤ T }
  top_mem := ⟨⊤, F.top_mem, le_top⟩
  up_closed _ _ := fun ⟨R, hR, hle⟩ hle' ↦ ⟨R, hR, hle.trans hle'⟩
/-- Pushforward of a sieve filter `F` along a functor `f : C ⥤ D`. -/
@[expose] def filterPushforward {D : Type u₂} [Category.{v₂} D]
    (f : C ⥤ D) {c : C} (F : SieveFilter c) : SieveFilter (f.obj c) where
  sieves := { R : Sieve (f.obj c) | ∃ S ∈ F.sieves, S.functorPushforward f ≤ R }
  top_mem := ⟨⊤, F.top_mem, le_top⟩
  up_closed _ _ := fun ⟨S, hS, hle⟩ hle' ↦ ⟨S, hS, hle.trans hle'⟩
/-- Adjunction characterization `R ∈ lext_f[F] ↔ rest_f(R) ∈ F` (Section 4.2). -/
lemma mem_filterPushforward_iff {D : Type u₂} [Category.{v₂} D]
    (f : C ⥤ D) {c : C} (F : SieveFilter c) (R : Sieve (f.obj c)) :
    R ∈ (filterPushforward f F).sieves ↔ R.functorPullback f ∈ F.sieves :=
  ⟨fun ⟨_, hS, hle⟩ ↦ F.up_closed hS fun Y u hu ↦
      hle (f.map u) ⟨Y, u, 𝟙 _, hu, (Category.id_comp _).symm⟩,
    fun hR ↦ ⟨R.functorPullback f, hR, fun _ _ ⟨_, _, h, hu, hgu⟩ ↦
      hgu.symm ▸ R.downward_closed hu h⟩⟩
@[simp] lemma filterPushforward_id {c : C} (F : SieveFilter c) :
    filterPushforward (𝟭 C) F = F := by
  ext R; simp only [mem_filterPushforward_iff, Sieve.functorPullback_id]
@[simp] lemma filterPushforward_comp {D : Type u₁} [Category.{v₁} D]
    {E : Type u₂} [Category.{v₂} E] (f : C ⥤ D) (g : D ⥤ E) {c : C} (F : SieveFilter c) :
    filterPushforward (f ⋙ g) F = filterPushforward g (filterPushforward f F) := by
  ext R; simp only [mem_filterPushforward_iff, Sieve.functorPullback_comp]
/-- The cofree site `𝕊 C` over a category `C` (Definition 4.2.3). -/
@[ext] structure CofreeSite (C : Type u) [Category.{v} C] where
  /-- Underlying object in `C`. -/
  obj : C
  /-- Sieve filter on `obj`. -/
  filter : SieveFilter obj
instance CofreeSite.instCategory (C : Type u) [Category.{v} C] : Category.{v} (CofreeSite C) where
  Hom x y := { u : x.obj ⟶ y.obj // ∀ S ∈ y.filter.sieves, S.pullback u ∈ x.filter.sieves }
  id x := ⟨𝟙 x.obj, fun _ hS ↦ by simpa only [Sieve.pullback_id] using hS⟩
  comp u v := ⟨u.1 ≫ v.1, fun S hS ↦ by rw [Sieve.pullback_comp]; exact u.2 _ (v.2 _ hS)⟩
  id_comp _ := Subtype.ext (Category.id_comp _); comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)
private lemma sieve_functorPullback_pullback {D : Type u₂} [Category.{v₂} D]
    (f : C ⥤ D) {c c' : C} (u : c ⟶ c') (R : Sieve (f.obj c')) :
    (R.pullback (f.map u)).functorPullback f = (R.functorPullback f).pullback u := by
  ext Y g; change R (f.map g ≫ f.map u) ↔ R (f.map (g ≫ u)); rw [f.map_comp]
/-- Action `𝕊 f : CofreeSite C ⥤ CofreeSite D` on functors. -/
@[expose] def cofreeSiteMap {D : Type u₂} [Category.{v₂} D] (f : C ⥤ D) :
    CofreeSite C ⥤ CofreeSite D where
  obj x := ⟨f.obj x.obj, filterPushforward f x.filter⟩
  map u := ⟨f.map u.1, fun (R : Sieve (f.obj _)) hR ↦ by
    rw [mem_filterPushforward_iff] at hR ⊢; rw [sieve_functorPullback_pullback]; exact u.2 _ hR⟩
  map_id _ := Subtype.ext (f.map_id _); map_comp _ _ := Subtype.ext (f.map_comp _ _)
/-- Action `𝕊 α : cofreeSiteMap f ⟶ cofreeSiteMap g` on natural transformations. -/
@[expose] def cofreeSiteMap₂ {D : Type u₂} [Category.{v₂} D] {f g : C ⥤ D} (α : f ⟶ g) :
    cofreeSiteMap f ⟶ cofreeSiteMap g where
  app x := ⟨α.app x.obj, fun (R : Sieve (g.obj x.obj))
      (hR : R ∈ (filterPushforward g x.filter).sieves) ↦ by
    change R.pullback (α.app x.obj) ∈ (filterPushforward f x.filter).sieves
    rw [mem_filterPushforward_iff] at hR ⊢; refine x.filter.up_closed hR fun Y u hu ↦ ?_
    change R (f.map u ≫ α.app x.obj); rw [α.naturality u]; exact R.downward_closed hu _⟩
  naturality _ _ u := Subtype.ext (α.naturality u.1)
/-- Canonical projection functor `π_C : CofreeSite C ⥤ C`. -/
abbrev cofreeSiteProj (C : Type u) [Category.{v} C] : CofreeSite C ⥤ C where
  obj x := x.obj; map u := u.1
private lemma cofreeSite_heq_hom {c c' : C} {F₁ F₂ : SieveFilter c} {G₁ G₂ : SieveFilter c'}
    (hF : F₁ = F₂) (hG : G₁ = G₂) {u : (⟨c, F₁⟩ : CofreeSite C) ⟶ ⟨c', G₁⟩}
    {v : (⟨c, F₂⟩ : CofreeSite C) ⟶ ⟨c', G₂⟩} (hval : u.1 = v.1) : HEq u v := by
  subst hF hG; exact heq_of_eq (Subtype.ext hval)
private lemma cofreeSite_filter_eq {c : C} {F G : SieveFilter c}
    (h : (⟨c, F⟩ : CofreeSite C) = ⟨c, G⟩) : F = G := by cases h; rfl
private lemma cat_hom₂_eq_of_val {A B : Cat.{u, u}} {F G : A ⟶ Cat.of (CofreeSite B)}
    {η₁ η₂ : F ⟶ G} (h : ∀ x : A, (η₁.toNatTrans.app x).1 = (η₂.toNatTrans.app x).1) :
    η₁ = η₂ := by apply Cat.Hom₂.ext; ext x; exact Subtype.ext (h x)
private lemma eqToHom_cofreeSite_conj {D : Type u} [Category.{v} D] {F₁ F₂ G₁ G₂ : C ⥤ CofreeSite D}
    (hF : F₁ = F₂) (hG : G₁ = G₂) (x : C) {a b : D} (ha : (F₁.obj x).obj = a)
    (hb : (G₁.obj x).obj = b) (m : (F₂.obj x).obj ⟶ (G₂.obj x).obj) (m' : a ⟶ b) (hm : HEq m m') :
    HEq (((eqToHom hF : F₁ ⟶ F₂).app x).1 ≫ m ≫ ((eqToHom hG.symm : G₂ ⟶ G₁).app x).1) m' := by
  subst hF hG ha hb; cases hm; change HEq (𝟙 _ ≫ m ≫ 𝟙 _) m; rw [Category.id_comp, Category.comp_id]
lemma cofreeSiteMap_id (C : Type u) [Category.{v} C] : cofreeSiteMap (𝟭 C) = 𝟭 (CofreeSite C) :=
  Functor.hext (fun x ↦ congrArg (CofreeSite.mk x.obj) (filterPushforward_id x.filter))
    fun x y _ ↦ cofreeSite_heq_hom (filterPushforward_id x.filter)
      (filterPushforward_id y.filter) rfl
lemma cofreeSiteMap_comp {D : Type u₁} [Category.{v₁} D] {E : Type u₂} [Category.{v₂} E]
    (f : C ⥤ D) (g : D ⥤ E) : cofreeSiteMap (f ⋙ g) = cofreeSiteMap f ⋙ cofreeSiteMap g :=
  Functor.hext (fun x ↦ congrArg (CofreeSite.mk _) (filterPushforward_comp f g x.filter))
    fun x y _ ↦ cofreeSite_heq_hom (filterPushforward_comp f g x.filter)
      (filterPushforward_comp f g y.filter) rfl
private lemma cofreeSite_whisker_aux {A B E : Cat.{u, u}} {f₁ f₂ : A ⟶ B} {g₁ g₂ : B ⟶ E}
    (η : (cofreeSiteMap (f₁.toFunctor ⋙ g₁.toFunctor)).toCatHom ⟶
      (cofreeSiteMap (f₂.toFunctor ⋙ g₂.toFunctor)).toCatHom)
    (ζ : (cofreeSiteMap f₁.toFunctor ⋙ cofreeSiteMap g₁.toFunctor).toCatHom ⟶
      (cofreeSiteMap f₂.toFunctor ⋙ cofreeSiteMap g₂.toFunctor).toCatHom)
    (h : ∀ x : CofreeSite A, (η.toNatTrans.app x).1 = (ζ.toNatTrans.app x).1) :
    η = eqToHom (Cat.ext (cofreeSiteMap_comp f₁.toFunctor g₁.toFunctor)) ≫ ζ ≫
      eqToHom (Cat.ext (cofreeSiteMap_comp f₂.toFunctor g₂.toFunctor)).symm :=
  cat_hom₂_eq_of_val fun x ↦ by
    simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.Hom₂.eqToHom_toNatTrans]
    exact (eq_of_heq (eqToHom_cofreeSite_conj (cofreeSiteMap_comp f₁.toFunctor g₁.toFunctor)
      (cofreeSiteMap_comp f₂.toFunctor g₂.toFunctor) x rfl rfl (ζ.toNatTrans.app x).1
      (η.toNatTrans.app x).1 (heq_of_eq (h x).symm))).symm
/-- The strict 2-endofunctor `𝕊 : Cat → Cat`. -/
@[expose] def cofreeSiteTwoFunctor : StrictPseudofunctor Cat.{u, u} Cat.{u, u} :=
  StrictPseudofunctor.mk''
    { obj := fun C ↦ Cat.of (CofreeSite C), map := fun f ↦ (cofreeSiteMap f.toFunctor).toCatHom
      map₂ := fun α ↦ (cofreeSiteMap₂ α.toNatTrans).toCatHom₂
      map₂_id := fun _ ↦ by exact cat_hom₂_eq_of_val fun _ ↦ rfl
      map₂_comp := fun _ _ ↦ by exact cat_hom₂_eq_of_val fun _ ↦ rfl
      map_id := fun C ↦ Cat.ext (cofreeSiteMap_id C)
      map_comp := fun f g ↦ Cat.ext (cofreeSiteMap_comp f.toFunctor g.toFunctor)
      map₂_whisker_left := fun _ _ _ _ ↦ by exact cofreeSite_whisker_aux _ _ fun _ ↦ rfl
      map₂_whisker_right := fun _ _ ↦ by exact cofreeSite_whisker_aux _ _ fun _ ↦ rfl }
/-- The copointed 2-endofunctor `(𝕊, π)` on `Cat.{u, u}`. -/
@[expose] def cofreeSiteCopointed : CopointedTwoEndofunctor Cat.{u, u} where
  T := cofreeSiteTwoFunctor
  counit :=
    { app := fun C ↦ (cofreeSiteProj C).toCatHom, naturality₁ := fun _ ↦ Cat.ext rfl
      naturality₂ := fun η ↦ Cat.Hom₂.ext <| NatTrans.ext <| funext fun x ↦ by
        simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
          Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app]
        change η.toNatTrans.app x.obj ≫ 𝟙 _ = 𝟙 _ ≫ η.toNatTrans.app x.obj
        rw [Category.comp_id, Category.id_comp] }
/-- The stabilizing sieve `ℛ_{(S, F)}` on `(c, F) : CofreeSite C` (Section 4.2). -/
@[expose] def stabilizingSieve (c : C) (F : SieveFilter c) (S : Sieve c) :
    Sieve (⟨c, F⟩ : CofreeSite C) where
  arrows y v := ∃ (b : C) (u : b ⟶ c), S u ∧ ∃ (w : y ⟶ ⟨b, filterPullback u F⟩), w.1 ≫ u = v.1
  downward_closed := fun {y z} v ⟨b, u, hu, w, hw⟩ g ↦
    ⟨b, u, hu, g ≫ w, by change (g.1 ≫ w.1) ≫ u = g.1 ≫ v.1; rw [Category.assoc, hw]⟩
lemma stabilizingSieve_eq_functorPullback (c : C) (F : SieveFilter c) (S : Sieve c) :
    stabilizingSieve c F S =
      Sieve.functorPullback (X := (⟨c, F⟩ : CofreeSite C)) (cofreeSiteProj C) S := by
  ext y v
  refine ⟨fun ⟨_, _, hu, _, hw⟩ ↦ by change S v.1; rw [← hw]; exact S.downward_closed hu _,
    fun hv ↦ ⟨y.obj, v.1, hv, ⟨𝟙 y.obj, fun _ ⟨R, hR, hle⟩ ↦ by
      simpa only [Sieve.pullback_id] using y.filter.up_closed (v.2 R hR) hle⟩,
      Category.id_comp v.1⟩⟩
/-- The stabilizing sieve filter `ℱ_{(c, F)}` on `x : CofreeSite C` (Section 4.2). -/
@[expose] def stabilizingFilter (x : CofreeSite C) : SieveFilter x where
  sieves := { R : Sieve x | ∃ S ∈ x.filter.sieves, stabilizingSieve x.obj x.filter S ≤ R }
  top_mem := ⟨⊤, x.filter.top_mem, le_top⟩
  up_closed _ _ := fun ⟨S, hS, hle⟩ hle' ↦ ⟨S, hS, hle.trans hle'⟩
lemma mem_stabilizingFilter_iff (x : CofreeSite C) (R : Sieve x) :
    R ∈ (stabilizingFilter x).sieves ↔
      ∃ S ∈ x.filter.sieves, Sieve.functorPullback (X := x) (cofreeSiteProj C) S ≤ R := by
  simp only [stabilizingFilter, Set.mem_ofPred_eq, stabilizingSieve_eq_functorPullback]
/-- Lemma 4.2.3: The comultiplication functor `δ_C : CofreeSite C ⥤ CofreeSite (CofreeSite C)`. -/
@[expose] def cofreeSiteComul (C : Type u) [Category.{v} C] :
    CofreeSite C ⥤ CofreeSite (CofreeSite C) where
  obj x := ⟨x, stabilizingFilter x⟩
  map u := ⟨u, fun (R : Sieve _) hR ↦ by
    rw [mem_stabilizingFilter_iff] at hR ⊢; rcases hR with ⟨S, hS, hle⟩
    exact ⟨S.pullback u.1, u.2 S hS, fun _ w hw ↦ hle (w ≫ u) hw⟩⟩
  map_id _ := Subtype.ext rfl; map_comp _ _ := Subtype.ext rfl
/-- First pointwise comonad counit law: `δ_C ⋙ π_{𝕊 C} = 𝟭 (𝕊 C)`. -/
theorem cofreeSiteProj_comp_comul (C : Type u) [Category.{v} C] :
    cofreeSiteComul C ⋙ cofreeSiteProj (CofreeSite C) = 𝟭 (CofreeSite C) := rfl
/-- Second pointwise comonad counit law: `δ_C ⋙ 𝕊 π_C = 𝟭 (𝕊 C)`. -/
theorem cofreeSiteMap_proj_comp_comul (C : Type u) [Category.{v} C] :
    cofreeSiteComul C ⋙ cofreeSiteMap (cofreeSiteProj C) = 𝟭 (CofreeSite C) := by
  have hfilt : ∀ x : CofreeSite C,
      filterPushforward (cofreeSiteProj C) (stabilizingFilter x) = x.filter := fun x ↦ by
    ext T; rw [mem_filterPushforward_iff, mem_stabilizingFilter_iff]
    exact ⟨fun ⟨S, hS, hle⟩ ↦ x.filter.up_closed hS fun b u hu ↦
      hle (⟨u, fun _ _ ↦ trivial⟩ : (⟨b, SieveFilter.maximal b⟩ : CofreeSite C) ⟶ x) hu,
      fun hT ↦ ⟨T, hT, le_rfl⟩⟩
  exact Functor.hext (fun x ↦ congrArg (CofreeSite.mk x.obj) (hfilt x))
    fun x y _ ↦ cofreeSite_heq_hom (hfilt x) (hfilt y) rfl
/-- Pointwise coassociativity law: `δ_C ⋙ δ_{𝕊 C} = δ_C ⋙ 𝕊 δ_C` for every category `C`. -/
theorem cofreeSiteComul_coassoc (C : Type u) [Category.{v} C] :
    cofreeSiteComul C ⋙ cofreeSiteComul (CofreeSite C) =
      cofreeSiteComul C ⋙ cofreeSiteMap (cofreeSiteComul C) := by
  have hfilt : ∀ x : CofreeSite C, stabilizingFilter ((cofreeSiteComul C).obj x) =
      filterPushforward (cofreeSiteComul C) (stabilizingFilter x) := fun x ↦ by
    ext M; rw [mem_stabilizingFilter_iff, mem_filterPushforward_iff, mem_stabilizingFilter_iff]
    refine ⟨fun ⟨R, hR, hle⟩ ↦ let ⟨S, hS, hSR⟩ := (mem_stabilizingFilter_iff x R).mp hR
      ⟨S, hS, fun _ v hv ↦ hle ((cofreeSiteComul C).map v) (hSR v hv)⟩, fun ⟨S, hS, hle⟩ ↦
      ⟨Sieve.functorPullback (X := x) (cofreeSiteProj C) S,
        (mem_stabilizingFilter_iff x _).mpr ⟨S, hS, le_rfl⟩, fun ⟨⟨d, G⟩, 𝒢⟩ v hv ↦ ?_⟩⟩
    let v11 : d ⟶ x.obj := v.1.1
    let v₀ : (⟨d, filterPullback v11 x.filter⟩ : CofreeSite C) ⟶ x :=
      ⟨v11, fun R hR ↦ ⟨R, hR, le_rfl⟩⟩
    let ι₀ : (⟨d, G⟩ : CofreeSite C) ⟶ ⟨d, filterPullback v11 x.filter⟩ :=
      ⟨𝟙 d, fun _ ⟨R, hR, hRT⟩ ↦ by
        simpa only [Sieve.pullback_id] using G.up_closed (v.1.2 R hR) hRT⟩
    let ι : (⟨⟨d, G⟩, 𝒢⟩ : CofreeSite (CofreeSite C)) ⟶
        (cofreeSiteComul C).obj ⟨d, filterPullback v11 x.filter⟩ :=
      ⟨ι₀, fun (ℛ : Sieve _) hℛ ↦ by
        rcases (mem_stabilizingFilter_iff _ ℛ).mp hℛ with ⟨(T : Sieve d), ⟨R, hR, hRT⟩, hTℛ⟩
        refine 𝒢.up_closed (v.2 _ ((mem_stabilizingFilter_iff x _).mpr ⟨R, hR, le_rfl⟩))
          fun _ w hw ↦ hTℛ (w ≫ ι₀) ?_
        change T (w.1 ≫ 𝟙 d); rw [Category.comp_id]; exact hRT w.1 hw⟩
    rw [show v = ι ≫ (cofreeSiteComul C).map v₀ from
      Subtype.ext (Subtype.ext (Category.id_comp _).symm)]
    exact M.downward_closed (hle v₀ hv) ι
  exact Functor.hext (fun x ↦ congrArg (CofreeSite.mk _) (hfilt x))
    fun x y _ ↦ cofreeSite_heq_hom (hfilt x) (hfilt y) rfl
/-- Lax naturality 2-cell `δ_C ⋙ 𝕊 (𝕊 f) ⟶ 𝕊 f ⋙ δ_D` for every functor `f : C ⥤ D`. -/
def cofreeSiteComul_laxNat {D : Type u₂} [Category.{v₂} D] (f : C ⥤ D) :
    cofreeSiteComul C ⋙ cofreeSiteMap (cofreeSiteMap f) ⟶ cofreeSiteMap f ⋙ cofreeSiteComul D where
  app x := ⟨𝟙 ((cofreeSiteMap f).obj x), fun (M : Sieve ((cofreeSiteMap f).obj x)) hM ↦ by
    change M.pullback (𝟙 ((cofreeSiteMap f).obj x)) ∈
      (filterPushforward (cofreeSiteMap f) (stabilizingFilter x)).sieves
    rw [Sieve.pullback_id, mem_filterPushforward_iff, mem_stabilizingFilter_iff]
    rcases (mem_stabilizingFilter_iff _ M).mp hM with ⟨R, hR, hRM⟩
    exact ⟨R.functorPullback f, (mem_filterPushforward_iff f x.filter R).mp hR,
      fun _ v hv ↦ hRM ((cofreeSiteMap f).map v) hv⟩⟩
  naturality _ _ u := Subtype.ext (Subtype.ext (by
    change f.map u.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.map u.1; rw [Category.comp_id, Category.id_comp]))
end CofreeBasic

/-! ### Case-2 Refutation of Lemma 4.2.4 and Proposition 4.2.5 -/
/-- The small fan category `FanCat` (objects `none` and `some n` for `n : ℕ`, with identities and
unique rays `some n ⟶ none`). -/
inductive FanCat : Type 0
  | none : FanCat
  | some (n : ℕ) : FanCat
/-- Hom type of `FanCat`: identities plus unique rays `some n ⟶ none`. -/
@[expose] def FanCat.Hom : FanCat → FanCat → Type 0
  | .some m, .some n => PLift (m = n) | .some _, .none => PUnit
  | .none, .some _ => PEmpty | .none, .none => PUnit
instance FanCat.instSmallCategory : SmallCategory FanCat where
  Hom := FanCat.Hom; id | .some _ => ⟨rfl⟩ | .none => PUnit.unit
  comp {X Y Z} f g := match X, Y, Z, f, g with
    | .some _, .some _, .some _, ⟨h₁⟩, ⟨h₂⟩ => ⟨h₁.trans h₂⟩
    | .some _, .some _, .none, _, _ | .some _, .none, .none, _, _
    | .none, .none, .none, _, _ => PUnit.unit
    | .none, .some _, _, f, _ => f.elim | _, .none, .some _, _, g => g.elim
  id_comp {X Y} f := by cases X <;> cases Y <;> cases f <;> rfl
  comp_id {X Y} f := by cases X <;> cases Y <;> cases f <;> rfl
  assoc {W X Y Z} f g h := by
    cases W <;> cases X <;> cases Y <;> cases Z <;> cases f <;> cases g <;> cases h <;> rfl
/-- The unique ray `some n ⟶ none` in `FanCat`. -/
@[expose] def FanCat.ray (n : ℕ) : FanCat.some n ⟶ FanCat.none := PUnit.unit
/-- The cofinite sieve filter on `FanCat.none` (closed under binary intersections `⊓`). -/
def cofiniteFilter : SieveMeetFilter FanCat.none where
  sieves := { S : Sieve FanCat.none | { n : ℕ | ¬ S (FanCat.ray n) }.Finite }
  top_mem := by simp only [Set.mem_ofPred_eq, Sieve.top_apply, not_true_eq_false,
    Set.ofPred_false, Set.finite_empty]
  up_closed _ _ hS hle := hS.subset fun _ hn h ↦ hn (hle _ h)
  inf_mem S T hS hT := (hS.union hT).subset fun n hn ↦ by
    by_contra h; exact hn ⟨by_contra fun h1 ↦ h (Or.inl h1), by_contra fun h2 ↦ h (Or.inr h2)⟩
/-- The terminal functor `FanCat ⥤ Discrete PUnit`. -/
@[expose] def toPUnit : FanCat ⥤ Discrete PUnit.{1} where
  obj _ := Discrete.mk PUnit.unit; map _ := 𝟙 _
private def fanRaysSieve : Sieve FanCat.none where
  arrows | .some _, _ => True | .none, _ => False
  downward_closed {Y Z f} h g := match Y, Z, f, h, g with
    | .none, _, _, h, _ => h.elim
    | .some _, .none, _, _, g => g.elim
    | .some _, .some _, _, _, _ => trivial
private lemma fanRaysSieve_mem_cofinite : fanRaysSieve ∈ cofiniteFilter.sieves := by
  change { n : ℕ | ¬ True }.Finite
  simp only [not_true_eq_false, Set.ofPred_false, Set.finite_empty]
private lemma bot_not_mem_cofinite : (⊥ : Sieve FanCat.none) ∉ cofiniteFilter.sieves := by
  intro h
  change { n : ℕ | ¬ (⊥ : Sieve FanCat.none) (FanCat.ray n) }.Finite at h
  exact Set.infinite_univ
    ((show { n : ℕ | ¬ (⊥ : Sieve FanCat.none) (FanCat.ray n) } = Set.univ from by
      ext; simp only [Sieve.bot_apply, not_false_eq_true, Set.mem_ofPred_eq, Set.mem_univ]) ▸ h)
private lemma filterPushforward_toPUnit_cofinite :
    filterPushforward toPUnit cofiniteFilter.toSieveFilter =
      SieveFilter.minimal (Discrete.mk PUnit.unit) := by
  ext R; rw [mem_filterPushforward_iff]; refine ⟨fun hR ↦ ?_, fun hR ↦ ?_⟩
  · by_contra hne
    have hbot : R = ⊥ := by
      ext ⟨x⟩ f; simp only [Sieve.bot_apply, iff_false]; intro hf
      apply hne; ext ⟨y⟩ g; simp only [Sieve.top_apply, iff_true]
      rw [show g = 𝟙 _ ≫ f from Subsingleton.elim _ _]; exact R.downward_closed hf _
    subst hbot; rw [Sieve.functorPullback_bot] at hR; exact bot_not_mem_cofinite hR
  · rw [(hR : R = ⊤), Sieve.functorPullback_top]; exact cofiniteFilter.top_mem
private lemma bot_mem_of_fanCat_hom {n : ℕ} {H : SieveFilter (FanCat.some n)}
    (v : (⟨FanCat.some n, H⟩ : CofreeSite FanCat) ⟶ ⟨FanCat.none, cofiniteFilter.toSieveFilter⟩) :
    (⊥ : Sieve (FanCat.some n)) ∈ H.sieves := by
  let S : Sieve FanCat.none :=
    { arrows := fun | .some m, _ => m ≠ n | .none, _ => False
      downward_closed := fun {Y Z f} h g ↦ match Y, Z, f, h, g with
        | .none, _, _, h, _ => h.elim
        | .some _, .none, _, _, g => g.elim
        | .some _, .some _, _, h, ⟨hkm⟩ => hkm ▸ h }
  have hmem := v.2 S (by
    change { m : ℕ | ¬ (m ≠ n) }.Finite
    rw [show { m : ℕ | ¬ (m ≠ n) } = {n} from by ext m; exact not_ne_iff]
    exact Set.finite_singleton n)
  have hbot : S.pullback v.1 = ⊥ := by
    ext x g; simp only [Sieve.pullback_apply, Sieve.bot_apply, iff_false]
    cases x with | none => cases g | some m => cases g with | up h => subst h; exact fun h ↦ h rfl
  rwa [hbot] at hmem
/-- Case-2 Refutation of Lemma 4.2.4: `δ` is NOT strictly natural on `Cat.{0, 0}`. -/
theorem not_natural_cofreeSiteComul :
    ∃ (C D : Cat.{0, 0}) (f : C ⟶ D),
      (cofreeSiteComul C ⋙ cofreeSiteMap (cofreeSiteMap f.toFunctor)) ≠
        (cofreeSiteMap f.toFunctor ⋙ cofreeSiteComul D) := by
  refine ⟨Cat.of FanCat, Cat.of (Discrete PUnit.{1}), toPUnit.toCatHom, fun heq ↦ ?_⟩
  let x : CofreeSite FanCat := ⟨FanCat.none, cofiniteFilter.toSieveFilter⟩
  let star : Discrete PUnit.{1} := Discrete.mk PUnit.unit
  let xD : CofreeSite (Discrete PUnit.{1}) := ⟨star, SieveFilter.minimal star⟩
  let M₀ : Sieve xD :=
    { arrows := fun y _ ↦ (⊥ : Sieve y.obj) ∈ y.filter.sieves
      downward_closed := fun hy g ↦ by have h := g.2 ⊥ hy; rwa [Sieve.pullback_bot] at h }
  have hxD : (cofreeSiteMap toPUnit).obj x = xD :=
    congrArg (CofreeSite.mk star) filterPushforward_toPUnit_cofinite
  have hL : (hxD.symm ▸ M₀ : Sieve _) ∈
      (filterPushforward (cofreeSiteMap toPUnit) (stabilizingFilter x)).sieves := by
    rw [mem_filterPushforward_iff, mem_stabilizingFilter_iff]
    refine ⟨fanRaysSieve, fanRaysSieve_mem_cofinite, fun ⟨yc, yF⟩ v hv ↦ ?_⟩
    cases yc with | none => exact hv.elim | some n =>
      exact (mem_transport_sieve hxD.symm M₀ _).mpr ((mem_filterPushforward_iff toPUnit yF ⊥).mpr
        (by rw [Sieve.functorPullback_bot]; exact bot_mem_of_fanCat_hom v))
  have hfeq : filterPushforward (cofreeSiteMap toPUnit) (stabilizingFilter x) =
      stabilizingFilter ((cofreeSiteMap toPUnit).obj x) :=
    cofreeSite_filter_eq (congrArg (fun F ↦ F.obj x) heq)
  rw [hfeq] at hL
  rcases (mem_stabilizingFilter_iff xD M₀).mp
    (transport_filter_mem stabilizingFilter hxD M₀ hL) with ⟨S, hS, hle⟩
  have hStop : S = ⊤ := hS; subst hStop
  exact ((hle (𝟙 xD) trivial : (⊥ : Sieve star) = ⊤).symm ▸ trivial : (⊥ : Sieve star) (𝟙 star))
/-- Meet-closed version of `CofreeSite C` as the full subcategory of meet-closed sieve filters. -/
abbrev CofreeMeetSite (C : Type u) [Category.{v} C] :=
  ObjectProperty.FullSubcategory (fun x : CofreeSite C ↦ ∀ S T, S ∈ x.filter.sieves →
    T ∈ x.filter.sieves → S ⊓ T ∈ x.filter.sieves)
/-- Functorial action `𝕊_meet f` on `CofreeMeetSite`. -/
@[expose] def cofreeMeetSiteMap {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (f : C ⥤ D) : CofreeMeetSite C ⥤ CofreeMeetSite D where
  obj x := ⟨(cofreeSiteMap f).obj x.obj, fun (S T : Sieve (f.obj x.obj.obj)) hS hT ↦
    (mem_filterPushforward_iff f x.obj.filter (S ⊓ T)).mpr (by
      rw [Sieve.functorPullback_inter]
      exact x.2 _ _ ((mem_filterPushforward_iff f x.obj.filter S).mp hS)
        ((mem_filterPushforward_iff f x.obj.filter T).mp hT))⟩
  map u := ⟨(cofreeSiteMap f).map u.hom⟩
  map_id x := by ext; exact (cofreeSiteMap f).map_id x.obj
  map_comp u v := by ext; exact (cofreeSiteMap f).map_comp u.hom v.hom
/-- Projection `CofreeMeetSite C ⥤ C`. -/
abbrev cofreeMeetSiteProj (C : Type u) [Category.{v} C] : CofreeMeetSite C ⥤ C :=
  ObjectProperty.ι _ ⋙ cofreeSiteProj C
/-- Comultiplication functor on `CofreeMeetSite C`. -/
@[expose] def cofreeMeetSiteComul (C : Type u) [Category.{v} C] :
    CofreeMeetSite C ⥤ CofreeMeetSite (CofreeMeetSite C) where
  obj x :=
    ⟨⟨x, { sieves := { R : Sieve x | ∃ S ∈ x.obj.filter.sieves,
              Sieve.functorPullback (X := x) (cofreeMeetSiteProj C) S ≤ R },
           top_mem := ⟨⊤, x.obj.filter.top_mem, le_top⟩,
           up_closed := fun _ _ ⟨S, hS, hle⟩ hle' ↦ ⟨S, hS, hle.trans hle'⟩ }⟩,
     fun _ _ ⟨S₁, h₁, hle₁⟩ ⟨S₂, h₂, hle₂⟩ ↦
       ⟨S₁ ⊓ S₂, x.2 _ _ h₁ h₂, fun _ v hv ↦ ⟨hle₁ v hv.1, hle₂ v hv.2⟩⟩⟩
  map u := ⟨⟨u, fun _ ⟨S, hS, hle⟩ ↦
    ⟨S.pullback u.hom.1, u.hom.2 S hS, fun _ w hw ↦ hle (w ≫ u) hw⟩⟩⟩
/-- Case-2 Refutation of Lemma 4.2.4 even on meet-closed sieve filters (`SieveMeetFilter`). -/
theorem not_natural_cofreeSiteComul_meetFilter :
    ∃ (C D : Cat.{0, 0}) (f : C ⟶ D),
      (cofreeMeetSiteComul C ⋙ cofreeMeetSiteMap (cofreeMeetSiteMap f.toFunctor)) ≠
        (cofreeMeetSiteMap f.toFunctor ⋙ cofreeMeetSiteComul D) := by
  refine ⟨Cat.of FanCat, Cat.of (Discrete PUnit.{1}), toPUnit.toCatHom, fun heq ↦ ?_⟩
  let x : CofreeMeetSite FanCat :=
    ⟨⟨FanCat.none, cofiniteFilter.toSieveFilter⟩, fun _ _ h₁ h₂ ↦ cofiniteFilter.inf_mem h₁ h₂⟩
  let star : Discrete PUnit.{1} := Discrete.mk PUnit.unit
  let xD : CofreeMeetSite (Discrete PUnit.{1}) :=
    ⟨⟨star, SieveFilter.minimal star⟩, fun _ _ h₁ h₂ ↦ by
      change _ = (⊤ : Sieve star); rw [(h₁ : _ = ⊤), (h₂ : _ = ⊤), top_inf_eq]⟩
  let M₀ : Sieve xD :=
    { arrows := fun y _ ↦ (⊥ : Sieve y.obj.obj) ∈ y.obj.filter.sieves
      downward_closed := fun hy g ↦ by have h := g.hom.2 ⊥ hy; rwa [Sieve.pullback_bot] at h }
  have hxD : (cofreeMeetSiteMap toPUnit).obj x = xD := ObjectProperty.FullSubcategory.ext
    (CofreeSite.ext rfl (heq_of_eq filterPushforward_toPUnit_cofinite))
  have hL : (hxD.symm ▸ M₀ : Sieve _) ∈
      (filterPushforward (cofreeMeetSiteMap toPUnit)
        ((cofreeMeetSiteComul FanCat).obj x).obj.filter).sieves :=
    (mem_filterPushforward_iff _ _ _).mpr
      ⟨fanRaysSieve, fanRaysSieve_mem_cofinite, fun ⟨⟨yc, yF⟩, _⟩ v hv ↦ by
        cases yc with | none => exact hv.elim | some n =>
          exact (mem_transport_sieve hxD.symm M₀ _).mpr
            ((mem_filterPushforward_iff toPUnit yF ⊥).mpr
              (by rw [Sieve.functorPullback_bot]; exact bot_mem_of_fanCat_hom v.hom))⟩
  have hfeq : filterPushforward (cofreeMeetSiteMap toPUnit)
        ((cofreeMeetSiteComul FanCat).obj x).obj.filter =
      ((cofreeMeetSiteComul (Discrete PUnit.{1})).obj
        ((cofreeMeetSiteMap toPUnit).obj x)).obj.filter :=
    cofreeSite_filter_eq (congrArg (fun F ↦ (F.obj x).obj) heq)
  rw [hfeq] at hL
  rcases transport_filter_mem
    (fun z ↦ ((cofreeMeetSiteComul (Discrete PUnit.{1})).obj z).obj.filter)
    hxD M₀ hL with ⟨S, hS, hle⟩
  have hStop : S = ⊤ := hS; subst hStop
  exact ((hle (𝟙 xD) trivial : (⊥ : Sieve star) = ⊤).symm ▸ trivial : (⊥ : Sieve star) (𝟙 star))
/-- Case-2 Refutation of Proposition 4.2.5: `(𝕊, π, δ)` does NOT form a `TwoComonad` on
`Cat.{0, 0}`. -/
theorem not_twoComonad_cofreeSite :
    ¬ ∃ (M : TwoComonad Cat.{0, 0}),
        M.toCopointedTwoEndofunctor = cofreeSiteCopointed ∧
        ∀ C : Cat.{0, 0}, HEq (M.comul.app C).toFunctor (cofreeSiteComul C) := by
  rintro ⟨⟨cp, comul, _, _, _⟩, hcp, hcomul⟩; dsimp only at hcp; subst hcp
  rcases not_natural_cofreeSiteComul with ⟨C, D, f, hne⟩; apply hne
  have hnat := congrArg Cat.Hom.toFunctor (comul.naturality₁ f)
  change cofreeSiteMap f.toFunctor ⋙ (comul.app D).toFunctor =
    (comul.app C).toFunctor ⋙ cofreeSiteMap (cofreeSiteMap f.toFunctor) at hnat
  rw [eq_of_heq (hcomul C), eq_of_heq (hcomul D)] at hnat; exact hnat.symm
/-- Non-vacuity witness for the `FanCat` counterexample. -/
theorem fanCat_cofiniteFilter_nonvacuity :
    Nonempty FanCat ∧ Infinite FanCat ∧ (⊥ : Sieve FanCat.none) ∉ cofiniteFilter.sieves ∧
      (cofreeSiteComul (Discrete PUnit.{1}) ⋙
        cofreeSiteMap (cofreeSiteMap (𝟭 (Discrete PUnit.{1})))) =
      (cofreeSiteMap (𝟭 (Discrete PUnit.{1})) ⋙ cofreeSiteComul (Discrete PUnit.{1})) :=
  ⟨⟨FanCat.none⟩, Infinite.of_injective FanCat.some (fun _ _ h ↦ by cases h; rfl),
    bot_not_mem_cofinite, by rw [cofreeSiteMap_id, cofreeSiteMap_id]; rfl⟩
end CofreeSiteConstruction

/-! ## Section 4.3: Sites, morphisms, and comorphisms as coalgebras -/
section SitesAsCoalgebras
/-- The sieve filter `J(c)` associated to a `GrothendieckCoverage` at `c`. -/
abbrev GrothendieckCoverage.filter {C : Type u} [Category.{v} C]
    (J : GrothendieckCoverage C) (c : C) : SieveFilter c where
  sieves := J.sieves c; top_mem := J.top_mem c; up_closed _ _ hS hle := J.up_closed hS hle
/-- The section functor `C ⥤ CofreeSite C` associated to a `GrothendieckCoverage`. -/
abbrev GrothendieckCoverage.toFunctor {C : Type u} [Category.{v} C]
    (J : GrothendieckCoverage C) : C ⥤ CofreeSite C where
  obj c := ⟨c, J.filter c⟩; map u := ⟨u, fun _ hS ↦ J.pullback_stable u hS⟩
  map_id _ := Subtype.ext rfl; map_comp _ _ := Subtype.ext rfl
/-- The strict `(𝕊, π)`-coalgebra associated to a `GrothendieckCoverage` on `C : Cat.{u, u}`. -/
abbrev GrothendieckCoverage.toStrictCoalgebra {C : Cat.{u, u}} (J : GrothendieckCoverage C) :
    StrictCoalgebra cofreeSiteCopointed.{u} where
  carrier := C; coact := J.toFunctor.toCatHom; counit_coact := Cat.ext rfl
private lemma transport_sieveFilter_sieves {C : Type u} [Category.{v} C]
    {a b : C} (h : a = b) (F : SieveFilter a) (S : Sieve b) :
    S ∈ (h ▸ F : SieveFilter b).sieves ↔ (h.symm ▸ S : Sieve a) ∈ F.sieves := by subst h; rfl
private lemma pullback_transport_sieve {C : Type u} [Category.{v} C]
    {X Y X' Y' : C} (hX : X' = X) (hY : Y' = Y) (f : Y ⟶ X) (g : Y' ⟶ X')
    (hg : g = eqToHom hY ≫ f ≫ eqToHom hX.symm) (S : Sieve X) :
    (hX.symm ▸ S : Sieve X').pullback g = (hY.symm ▸ S.pullback f : Sieve Y') := by
  subst hX hY; rw [hg]; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
private lemma cofreeSite_mk_transport {C : Type u} [Category.{v} C] (x : CofreeSite C) {c : C}
    (h : x.obj = c) (F : SieveFilter c) (hF : F = h ▸ x.filter) :
    (⟨c, F⟩ : CofreeSite C) = x := by cases x; dsimp only at h hF; subst h hF; rfl
private lemma cofreeSite_hom_heq_transport {C : Type u} [Category.{v} C] {X Y : C} {f : X ⟶ Y}
    (a b : CofreeSite C) (ha : a.obj = X) (hb : b.obj = Y)
    {Fa : SieveFilter X} {Fb : SieveFilter Y} (hFa : Fa = ha ▸ a.filter) (hFb : Fb = hb ▸ b.filter)
    (u : (⟨X, Fa⟩ : CofreeSite C) ⟶ ⟨Y, Fb⟩) (v : a ⟶ b)
    (hu : u.1 = f) (hv : v.1 = eqToHom ha ≫ f ≫ eqToHom hb.symm) : HEq u v := by
  cases a; cases b; dsimp only at ha hb hFa hFb; subst ha hb hFa hFb
  exact heq_of_eq (Subtype.ext (hu.trans (by
    rw [hv]; simp only [eqToHom_refl, Category.id_comp, Category.comp_id])))
/-- Proposition 4.3.1: Grothendieck coverages on a small category `C` are in bijection with strict
`(𝕊, π)`-coalgebra structures on `C`. -/
def grothendieckCoverageEquivCoalgebra (C : Cat.{u, u}) :
    GrothendieckCoverage C ≃ { A : StrictCoalgebra cofreeSiteCopointed.{u} // A.carrier = C } where
  toFun J := ⟨J.toStrictCoalgebra, rfl⟩
  invFun := fun ⟨A, hA⟩ ↦ by
    subst hA
    have hcF : A.coact.toFunctor ⋙ cofreeSiteProj A.carrier = 𝟭 A.carrier :=
      congrArg Cat.Hom.toFunctor A.counit_coact
    have hobj : ∀ c : A.carrier, (A.coact.toFunctor.obj c).obj = c :=
      fun c ↦ congrArg (fun F : A.carrier ⥤ A.carrier ↦ F.obj c) hcF
    exact
      { sieves := fun c ↦ (hobj c ▸ (A.coact.toFunctor.obj c).filter : SieveFilter c).sieves
        top_mem := fun c ↦ (hobj c ▸ (A.coact.toFunctor.obj c).filter : SieveFilter c).top_mem
        up_closed := fun {c} _ _ hS hle ↦
          (hobj c ▸ (A.coact.toFunctor.obj c).filter : SieveFilter c).up_closed hS hle
        pullback_stable := fun {X Y} f S hS ↦ by
          rw [transport_sieveFilter_sieves] at hS ⊢
          have hpb := (A.coact.toFunctor.map f).2 ((hobj X).symm ▸ S) hS
          rwa [pullback_transport_sieve (hobj X) (hobj Y) f (A.coact.toFunctor.map f).1
            (Functor.congr_hom hcF f) S] at hpb }
  left_inv _ := by ext c S; rfl
  right_inv := by
    rintro ⟨⟨carrier, coact, counit_coact⟩, rfl⟩
    apply Subtype.ext; dsimp only [GrothendieckCoverage.toStrictCoalgebra]; congr 1; apply Cat.ext
    have hcF : coact.toFunctor ⋙ cofreeSiteProj carrier = 𝟭 carrier :=
      congrArg Cat.Hom.toFunctor counit_coact
    have hobj : ∀ c : carrier, (coact.toFunctor.obj c).obj = c :=
      fun c ↦ congrArg (fun F : carrier ⥤ carrier ↦ F.obj c) hcF
    refine Functor.hext (fun c ↦ cofreeSite_mk_transport (coact.toFunctor.obj c) (hobj c) _
      (SieveFilter.ext rfl)) fun X Y f ↦ cofreeSite_hom_heq_transport (coact.toFunctor.obj X)
        (coact.toFunctor.obj Y) (hobj X) (hobj Y) (SieveFilter.ext rfl) (SieveFilter.ext rfl) _
        (coact.toFunctor.map f) rfl (Functor.congr_hom hcF f)
/-- Proposition 4.3.3: `ℱ_{(c, J(c))} ⊆ lext_J[J(c)]`. -/
theorem grothendieckCoverage_stabilizing_le {C : Type u} [Category.{v} C]
    (J : GrothendieckCoverage C) (c : C) :
    (stabilizingFilter (J.toFunctor.obj c)).sieves ⊆
      (filterPushforward J.toFunctor (J.filter c)).sieves := fun _ hR ↦ by
  rw [mem_stabilizingFilter_iff] at hR; rw [mem_filterPushforward_iff]
  rcases hR with ⟨S, hS, hle⟩; exact J.up_closed hS fun _ u hu ↦ hle (J.toFunctor.map u) hu
/-- Proposition 4.3.3 (2-cell form): `J ⋙ 𝕊 J ⟶ J ⋙ δ_C`. -/
def grothendieckCoverage_laxCoassoc {C : Type u} [Category.{v} C] (J : GrothendieckCoverage C) :
    J.toFunctor ⋙ cofreeSiteMap J.toFunctor ⟶ J.toFunctor ⋙ cofreeSiteComul C where
  app c := ⟨𝟙 (J.toFunctor.obj c), fun (R : Sieve (J.toFunctor.obj c))
      (hR : R ∈ (stabilizingFilter (J.toFunctor.obj c)).sieves) ↦ by
    change R.pullback (𝟙 (J.toFunctor.obj c)) ∈ (filterPushforward J.toFunctor (J.filter c)).sieves
    rw [Sieve.pullback_id]; exact grothendieckCoverage_stabilizing_le J c hR⟩
  naturality _ _ u := Subtype.ext (Subtype.ext (by
    change u ≫ 𝟙 _ = 𝟙 _ ≫ u; rw [Category.comp_id, Category.id_comp]))
private lemma laxHom_app_val_eq_id {C D : Cat.{u, u}} (J : GrothendieckCoverage C)
    (K : GrothendieckCoverage D) (L : LaxCoalgebraHom J.toStrictCoalgebra K.toStrictCoalgebra)
    (c : C) : (L.cell.toNatTrans.app c).1 = 𝟙 (L.hom.toFunctor.obj c) := by
  have h := congrArg (fun η ↦ η.toNatTrans.app c) L.counit_coherence
  change (L.cell.toNatTrans.app c).1 = _ at h; rw [h, Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app]; rfl
private lemma colaxHom_app_val_eq_id {C D : Cat.{u, u}} (J : GrothendieckCoverage C)
    (K : GrothendieckCoverage D) (L : ColaxCoalgebraHom J.toStrictCoalgebra K.toStrictCoalgebra)
    (c : C) : (L.cell.toNatTrans.app c).1 = 𝟙 (L.hom.toFunctor.obj c) := by
  have h := congrArg (fun η ↦ η.toNatTrans.app c) L.counit_coherence
  change (L.cell.toNatTrans.app c).1 = _ at h; rw [h, Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app]; rfl
private lemma id_site_nat {D : Type u} [Category.{v} D] {x y : D} (g : x ⟶ y) :
    g ≫ 𝟙 y = 𝟙 x ≫ g := by rw [Category.comp_id, Category.id_comp]
/-- Proposition 4.3.4 (lax part): `f : C ⥤ D` supports a lax `(𝕊, π)`-coalgebra morphism iff `f`
is cover-preserving. -/
theorem laxHom_iff_coverPreserving {C D : Cat.{u, u}}
    (J : GrothendieckCoverage C) (K : GrothendieckCoverage D) (f : C ⥤ D) :
    (∃ L : LaxCoalgebraHom J.toStrictCoalgebra K.toStrictCoalgebra, L.hom.toFunctor = f) ↔
      J.CoverPreserving K f := by
  refine ⟨fun ⟨L, hL⟩ c S hS ↦ ?_, fun hf ↦ ⟨{
      hom := f.toCatHom
      cell := (NatTrans.mk (fun c ↦ (⟨𝟙 (f.obj c), fun (R : Sieve (f.obj c))
          (hR : R ∈ (filterPushforward f (J.filter c)).sieves) ↦ by
        change R.pullback (𝟙 (f.obj c)) ∈ K.sieves (f.obj c)
        rcases hR with ⟨S, hS, hle⟩; rw [Sieve.pullback_id]; exact K.up_closed (hf hS) hle⟩ :
        (f ⋙ K.toFunctor).obj c ⟶ (J.toFunctor ⋙ cofreeSiteMap f).obj c))
        (fun _ _ u ↦ Subtype.ext (id_site_nat (f.map u)))).toCatHom₂
      counit_coherence := Cat.Hom₂.ext <| NatTrans.ext <| funext fun _ ↦ by
        rw [Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app]; rfl }, rfl⟩⟩
  subst hL
  have hpb : (S.functorPushforward L.hom.toFunctor).pullback (L.cell.toNatTrans.app c).1 ∈
      K.sieves (L.hom.toFunctor.obj c) :=
    (L.cell.toNatTrans.app c).2 _ (⟨S, hS, le_rfl⟩ :
      S.functorPushforward L.hom.toFunctor ∈
        (filterPushforward L.hom.toFunctor (J.filter c)).sieves)
  rw [laxHom_app_val_eq_id J K L c] at hpb
  change (S.functorPushforward L.hom.toFunctor).pullback (𝟙 (L.hom.toFunctor.obj c)) ∈
    K.sieves (L.hom.toFunctor.obj c) at hpb
  rwa [Sieve.pullback_id] at hpb
/-- Uniqueness of the lax coalgebra morphism structure on a functor (Remark 4.3.5). -/
theorem laxHom_unique {C D : Cat.{u, u}} (J : GrothendieckCoverage C) (K : GrothendieckCoverage D)
    {L₁ L₂ : LaxCoalgebraHom J.toStrictCoalgebra K.toStrictCoalgebra} (h : L₁.hom = L₂.hom) :
    L₁ = L₂ := by
  rcases L₁ with ⟨hom₁, cell₁, coh₁⟩; rcases L₂ with ⟨hom₂, cell₂, coh₂⟩
  dsimp only at h; subst h; congr 1
  exact cat_hom₂_eq_of_val fun c ↦
    (laxHom_app_val_eq_id J K ⟨hom₁, cell₁, coh₁⟩ c).trans
      (laxHom_app_val_eq_id J K ⟨hom₁, cell₂, coh₂⟩ c).symm
/-- Proposition 4.3.4 (colax part): `f : C ⥤ D` supports a colax `(𝕊, π)`-coalgebra morphism iff
`f` is cover-lifting. -/
theorem colaxHom_iff_coverLifting {C D : Cat.{u, u}}
    (J : GrothendieckCoverage C) (K : GrothendieckCoverage D) (f : C ⥤ D) :
    (∃ L : ColaxCoalgebraHom J.toStrictCoalgebra K.toStrictCoalgebra, L.hom.toFunctor = f) ↔
      J.CoverLifting K f := by
  refine ⟨fun ⟨L, hL⟩ c S hS ↦ ?_, fun hf ↦ ⟨{
      hom := f.toCatHom
      cell := (NatTrans.mk (fun c ↦ (⟨𝟙 (f.obj c), fun (R : Sieve (f.obj c))
          (hR : R ∈ K.sieves (f.obj c)) ↦ by
        change R.pullback (𝟙 (f.obj c)) ∈ (filterPushforward f (J.filter c)).sieves
        rw [Sieve.pullback_id, mem_filterPushforward_iff]; exact hf hR⟩ :
        (J.toFunctor ⋙ cofreeSiteMap f).obj c ⟶ (f ⋙ K.toFunctor).obj c))
        (fun _ _ u ↦ Subtype.ext (id_site_nat (f.map u)))).toCatHom₂
      counit_coherence := Cat.Hom₂.ext <| NatTrans.ext <| funext fun _ ↦ by
        rw [Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app]; rfl }, rfl⟩⟩
  subst hL
  have hpb : S.pullback (L.cell.toNatTrans.app c).1 ∈
      (filterPushforward L.hom.toFunctor (J.filter c)).sieves := (L.cell.toNatTrans.app c).2 S hS
  rw [colaxHom_app_val_eq_id J K L c] at hpb
  change S.pullback (𝟙 (L.hom.toFunctor.obj c)) ∈
    (filterPushforward L.hom.toFunctor (J.filter c)).sieves at hpb
  rw [Sieve.pullback_id] at hpb
  exact (mem_filterPushforward_iff L.hom.toFunctor (J.filter c) S).mp hpb
/-- Uniqueness of the colax coalgebra morphism structure on a functor (Remark 4.3.5). -/
theorem colaxHom_unique {C D : Cat.{u, u}} (J : GrothendieckCoverage C) (K : GrothendieckCoverage D)
    {L₁ L₂ : ColaxCoalgebraHom J.toStrictCoalgebra K.toStrictCoalgebra} (h : L₁.hom = L₂.hom) :
    L₁ = L₂ := by
  rcases L₁ with ⟨hom₁, cell₁, coh₁⟩; rcases L₂ with ⟨hom₂, cell₂, coh₂⟩
  dsimp only at h; subst h; congr 1
  exact cat_hom₂_eq_of_val fun c ↦
    (colaxHom_app_val_eq_id J K ⟨hom₁, cell₁, coh₁⟩ c).trans
      (colaxHom_app_val_eq_id J K ⟨hom₁, cell₂, coh₂⟩ c).symm
/-- Proposition 4.3.7 (terminal category obstruction): Neither Grothendieck coverage on
`Discrete PUnit` is terminal for functors that are both cover-preserving and cover-lifting. -/
theorem no_terminal_coverage_on_punit :
    ¬ ∃ (K : GrothendieckCoverage (Discrete PUnit.{u + 1})),
        ∀ (C : Cat.{u, u}) (J : GrothendieckCoverage C),
          ∃ f : C ⥤ Discrete PUnit.{u + 1}, J.CoverPreserving K f ∧ J.CoverLifting K f := by
  rintro ⟨K, hK⟩; let star : Discrete PUnit.{u + 1} := Discrete.mk PUnit.unit
  by_cases hbot : (⊥ : Sieve star) ∈ K.sieves star
  · rcases hK (Cat.of (Discrete PUnit.{u + 1}))
      { sieves := fun _ ↦ {⊤}, top_mem := fun _ ↦ rfl
        pullback_stable := fun _ _ _ _ h ↦ by rw [(h : _ = (⊤ : Sieve _)), Sieve.pullback_top]; rfl
        up_closed := fun _ _ _ hS hle ↦ le_antisymm le_top (hS ▸ hle) } with ⟨f, _, hlift⟩
    have hpb : Sieve.functorPullback (X := star) f (⊥ : Sieve (f.obj star)) = ⊤ :=
      hlift (X := star) hbot
    rw [Sieve.functorPullback_bot] at hpb
    exact (hpb.symm ▸ trivial : (⊥ : Sieve star) (𝟙 star))
  · rcases hK (Cat.of (Discrete PUnit.{u + 1}))
      { sieves := fun _ ↦ Set.univ, top_mem := fun _ ↦ trivial
        pullback_stable := fun _ _ _ _ _ ↦ trivial, up_closed := fun _ _ _ _ _ ↦ trivial }
      with ⟨f, hpres, _⟩
    have hpf : (⊥ : Sieve star).functorPushforward f ∈ K.sieves (f.obj star) := hpres trivial
    rw [Sieve.functorPushforward_bot] at hpf; exact hbot hpf
private structure WellOrderSite (W : Type u) where val : W
@[instance_reducible] private def wellOrderSiteCat (W : Type u) (r : W → W → Prop)
    [IsWellOrder W r] : SmallCategory (WellOrderSite W) where
  Hom x y := ULift.{u} (PLift (r x.val y.val ∨ x.val = y.val)); id _ := ⟨⟨Or.inr rfl⟩⟩
  comp f g := ⟨⟨f.down.down.elim (fun hf ↦ g.down.down.elim (fun hg ↦ Or.inl (_root_.trans hf hg))
    (fun h ↦ Or.inl (h ▸ hf))) (fun h ↦ h ▸ g.down.down)⟩⟩
private def wellOrderCoverage (W : Type u) (r : W → W → Prop) [IsWellOrder W r] :
    @GrothendieckCoverage (WellOrderSite W) (wellOrderSiteCat W r) :=
  let _ : SmallCategory (WellOrderSite W) := wellOrderSiteCat W r
  { sieves := fun w ↦ { S : Sieve w | ∀ v : W, (hv : r v w.val) → S ⟨⟨Or.inl hv⟩⟩ }
    top_mem := fun _ _ _ ↦ trivial
    pullback_stable := fun {x y} f S hS v hv ↦ f.down.down.elim (fun hf ↦ hS v (_root_.trans hv hf))
      (fun hxy ↦ by cases x; cases y; dsimp only at hxy; subst hxy; exact hS v hv)
    up_closed := fun _ _ _ hS hle v hv ↦ hle _ (hS v hv) }
/-- Proposition 4.3.7 (full general statement): No small site `(T, K)` is terminal among sites for
functors that are both cover-preserving and cover-lifting. -/
theorem no_terminal_pseudoCoalgebra :
    ¬ ∃ (T : Cat.{u, u}) (K : GrothendieckCoverage T),
        ∀ (C : Cat.{u, u}) (J : GrothendieckCoverage C),
          ∃! (f : C ⥤ T), J.CoverPreserving K f ∧ J.CoverLifting K f := by
  rintro ⟨T, K, hT⟩
  let _ : SmallCategory (WellOrderSite (Set T)) := wellOrderSiteCat (Set T) WellOrderingRel
  rcases (hT (Cat.of (WellOrderSite (Set T))) (wellOrderCoverage (Set T) WellOrderingRel)).exists
    with ⟨f, hpres, hlift⟩
  let wf : WellFounded (@WellOrderingRel (Set T)) := WellOrderingRel.isWellOrder.wf
  let CoveredBy : Set T → T → Prop := wf.fix (C := fun _ ↦ T → Prop) fun w rec t ↦
    ∃ S ∈ K.sieves t, ∀ ⦃t' : T⦄ (g : t' ⟶ t), S g →
      ∃ v : Set T, ∃ hv : WellOrderingRel v w, rec v hv t'
  have hcb_eq : ∀ w t, CoveredBy w t ↔ ∃ S ∈ K.sieves t, ∀ ⦃t' : T⦄ (g : t' ⟶ t), S g →
        ∃ v : Set T, WellOrderingRel v w ∧ CoveredBy v t' := fun w t ↦ by
    dsimp only [CoveredBy]; rw [WellFounded.fix_eq]; simp only [exists_prop]
  have hcb_pb : ∀ w {t t' : T} (g : t' ⟶ t), CoveredBy w t → CoveredBy w t' := fun w _ _ g hw ↦ by
    rcases (hcb_eq w _).mp hw with ⟨S, hS, h⟩
    exact (hcb_eq w _).mpr ⟨S.pullback g, K.pullback_stable g hS, fun _ k hk ↦ h (k ≫ g) hk⟩
  have hcb_sound : ∀ w : Set T, CoveredBy w (f.obj ⟨w⟩) := fun w ↦
    wf.induction (C := fun w ↦ CoveredBy w (f.obj ⟨w⟩)) w fun w ih ↦ (hcb_eq w _).mpr <| by
      let Sw : Sieve (⟨w⟩ : WellOrderSite (Set T)) :=
        { arrows := fun y _ ↦ WellOrderingRel y.val w
          downward_closed := fun hy g ↦
            g.down.down.elim (fun hg ↦ _root_.trans hg hy) (fun hzy ↦ hzy ▸ hy) }
      exact ⟨Sw.functorPushforward f, hpres (fun _ hv ↦ hv), fun _ _ ⟨y, _, h, hu, _⟩ ↦
        ⟨y.val, hu, hcb_pb y.val h (ih y.val hu)⟩⟩
  have hcb_no_jump : ∀ w₁ w₂ : Set T, CoveredBy w₁ (f.obj ⟨w₂⟩) → ¬ WellOrderingRel w₁ w₂ :=
    fun w₁ ↦ wf.induction (C := fun w₁ ↦ ∀ w₂, CoveredBy w₁ (f.obj ⟨w₂⟩) → ¬ WellOrderingRel w₁ w₂)
      w₁ fun w₁ ih w₂ hcb hr ↦ by
        rcases (hcb_eq w₁ _).mp hcb with ⟨S, hS, h⟩
        rcases h _ (hlift hS w₁ hr) with ⟨v, hv, hcv⟩; exact ih v hv w₁ hcv hv
  have hinj : Function.Injective (fun w : Set T ↦ f.obj ⟨w⟩) := fun w₁ w₂ heq ↦ by
    have heq' : f.obj ⟨w₁⟩ = f.obj ⟨w₂⟩ := heq
    by_contra hne; rcases trichotomous_of WellOrderingRel w₁ w₂ with h12 | rfl | h21
    · exact hcb_no_jump w₁ w₂ (heq' ▸ hcb_sound w₁) h12
    · exact hne rfl
    · exact hcb_no_jump w₂ w₁ (heq'.symm ▸ hcb_sound w₂) h21
  let diag : Set T := { t : T | ∀ s : Set T, f.obj ⟨s⟩ = t → t ∉ s }
  have hmem : f.obj ⟨diag⟩ ∈ diag ↔ f.obj ⟨diag⟩ ∉ diag :=
    ⟨fun h ↦ h diag rfl, fun h s hs ↦ hinj hs ▸ h⟩
  exact (fun h ↦ hmem.mp h h) (hmem.mpr fun h ↦ hmem.mp h h)
end SitesAsCoalgebras
end Papers.arxiv_2505_08766
