module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Hoefnagel, Zurab Janelidze,
   "Abelian objects in categories with normal projections", arXiv:2502.20474,
   https://arxiv.org/abs/2502.20474. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.RegularCategory.Protomodular
public import PaperLib.CategoryTheory.RegularCategory.SemiAbelian
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Papers.arxiv_2502_20474.NormalProjections

/-!
# Congruence Hyperextensible, Centralic, and Gumm Categories

Formalizes the second part of Section 2 of Michael Hoefnagel and Zurab Janelidze,
*Abelian objects in categories with normal projections* (`arXiv:2502.20474`):
the kernel-congruence shifting-lemma interpretation of normal projections, congruence
hyperextensible categories, centralic categories, Gumm categories, and normal local projections.

## Main declarations
- `Papers.arxiv_2502_20474.InternalRel`: generalized-element membership `(u, v) ∈ R` for an
  internal relation `(r₁, r₂ : R ⟶ X)`.
- `Papers.arxiv_2502_20474.IsGummCategory`: Gumm's shifting lemma for internal equivalence
  relations.
- `Papers.arxiv_2502_20474.IsCongruenceHyperextensible`: pointed weakening of Gumm's shifting
  lemma on the zero-class of the vertical equivalence relation.
- `Papers.arxiv_2502_20474.IsCentralic`: centralic law `f(x, 0) = f(y, 0) → f(x, z) = f(y, z)`.
- `Papers.arxiv_2502_20474.eqnC_iff_kernelPair_shifting`: kernel-congruence rewriting of the
  normal-projections implication.
- `Papers.arxiv_2502_20474.IsCongruenceHyperextensible.isCentralic`,
  `Papers.arxiv_2502_20474.IsCentralic.hasNormalProjections`,
  `Papers.arxiv_2502_20474.IsCongruenceHyperextensible.hasNormalProjections`,
  `Papers.arxiv_2502_20474.IsGummCategory.hasNormalProjections`: every congruence
  hyperextensible category is centralic and has normal projections.
- `Papers.arxiv_2502_20474.HasNormalLocalProjections`,
  `Papers.arxiv_2502_20474.isGummCategory_iff_forall_ptCat_isCongruenceHyperextensible`,
  `Papers.arxiv_2502_20474.IsGummCategory.hasNormalLocalProjections`: characterization of Gumm
  categories via congruence hyperextensibility of fibers `PtCat Y`, and deduction of normal local
  projections.

## Source correspondence
- Kernel-congruence shifting-lemma diagram (`main.tex`,
  lines 180-186) ↔ `InternalRel`, `eqnC_iff_kernelPair_shifting`.
- Theorem 2.2 (`main.tex`, lines 188-190) ↔
  `IsCongruenceHyperextensible.hasNormalProjections`.
- Gumm categories and normal local projections (`main.tex`, line 192) ↔
  `IsGummCategory`, `HasNormalLocalProjections`,
  `isGummCategory_iff_forall_ptCat_isCongruenceHyperextensible`,
  `IsGummCategory.hasNormalLocalProjections`.
- Centralic categories (`main.tex`, lines 194-196) ↔
  `IsCentralic`, `IsCongruenceHyperextensible.isCentralic`, `IsCentralic.hasNormalProjections`.

## Formalization Notes
None for this part of Section 2.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace Papers.arxiv_2502_20474

universe v u

section InternalRelations

variable {C : Type u} [Category.{v} C]

/-- Two generalized elements `u, v : W ⟶ X` are related by an internal relation `(r₁, r₂ : R ⟶ X)`
if they factor jointly through `(r₁, r₂)` via some morphism `w : W ⟶ R`. -/
def InternalRel {R X W : C} (r₁ r₂ : R ⟶ X) (u v : W ⟶ X) : Prop :=
  ∃ w : W ⟶ R, w ≫ r₁ = u ∧ w ≫ r₂ = v

/-- Definitional unfolding of `InternalRel`. -/
@[simp, grind =]
theorem internalRel_iff {R X W : C} (r₁ r₂ : R ⟶ X) (u v : W ⟶ X) :
    InternalRel r₁ r₂ u v ↔ ∃ w : W ⟶ R, w ≫ r₁ = u ∧ w ≫ r₂ = v :=
  Iff.rfl

/-- An internal equivalence relation is reflexive on generalized elements. -/
theorem internalRel_refl {R X W : C} {r₁ r₂ : R ⟶ X} (hr : IsInternalEqRel r₁ r₂)
    (u : W ⟶ X) : InternalRel r₁ r₂ u u := by
  obtain ⟨δ, hδ₁, hδ₂⟩ := hr.refl
  exact ⟨u ≫ δ, by rw [Category.assoc, hδ₁, Category.comp_id],
    by rw [Category.assoc, hδ₂, Category.comp_id]⟩

/-- An internal equivalence relation is symmetric on generalized elements. -/
theorem internalRel_symm {R X W : C} {r₁ r₂ : R ⟶ X} (hr : IsInternalEqRel r₁ r₂)
    {u v : W ⟶ X} (h : InternalRel r₁ r₂ u v) : InternalRel r₁ r₂ v u := by
  obtain ⟨w, hw₁, hw₂⟩ := h
  obtain ⟨σ, hσ₁, hσ₂⟩ := hr.symm
  exact ⟨w ≫ σ, by rw [Category.assoc, hσ₁, hw₂], by rw [Category.assoc, hσ₂, hw₁]⟩

/-- An internal equivalence relation is transitive on generalized elements. -/
theorem internalRel_trans {R X W : C} {r₁ r₂ : R ⟶ X} (hr : IsInternalEqRel r₁ r₂)
    {u v z : W ⟶ X} (huv : InternalRel r₁ r₂ u v) (hvz : InternalRel r₁ r₂ v z) :
    InternalRel r₁ r₂ u z := by
  obtain ⟨w₁, h₁, h₂⟩ := huv
  obtain ⟨w₂, h₃, h₄⟩ := hvz
  obtain ⟨c, hc₁, hc₂⟩ := hr.trans w₁ w₂ (h₂.trans h₃.symm)
  exact ⟨c, hc₁.trans h₁, hc₂.trans h₄⟩

/-- Generalized elements related by a kernel pair `IsKernelPair f k₁ k₂` are precisely pairs
equalized by `f`. -/
theorem isKernelPair_internalRel_iff {R X Y W : C} {f : X ⟶ Y} {k₁ k₂ : R ⟶ X}
    (hk : IsKernelPair f k₁ k₂) (u v : W ⟶ X) :
    InternalRel k₁ k₂ u v ↔ u ≫ f = v ≫ f := by
  constructor
  · rintro ⟨w, hw₁, hw₂⟩
    rw [← hw₁, Category.assoc, hk.w, ← Category.assoc, hw₂]
  · intro huv
    exact ⟨hk.lift u v huv, hk.lift_fst _ _ _, hk.lift_snd _ _ _⟩

/-- Canonical kernel pair of `prod.fst : A ⨯ B ⟶ A` formed using binary products alone. -/
theorem isKernelPair_prod_fst [HasBinaryProducts C] (A B : C) :
    IsKernelPair (prod.fst : A ⨯ B ⟶ A)
      (prod.lift prod.fst (prod.snd ≫ prod.fst) : A ⨯ (B ⨯ B) ⟶ A ⨯ B)
      (prod.lift prod.fst (prod.snd ≫ prod.snd) : A ⨯ (B ⨯ B) ⟶ A ⨯ B) := by
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk (by simp)
    (fun s ↦ prod.lift (s.fst ≫ prod.fst) (prod.lift (s.fst ≫ prod.snd) (s.snd ≫ prod.snd)))
    (fun s ↦ prod.hom_ext (by simp) (by simp))
    (fun s ↦ prod.hom_ext (by simpa using s.condition) (by simp))
    (fun s m hm₁ hm₂ ↦ prod.hom_ext (by simpa using hm₁ =≫ prod.fst) (prod.hom_ext
      (by simpa using hm₁ =≫ prod.snd) (by simpa using hm₂ =≫ prod.snd)))⟩⟩

/-- Canonical kernel pair of `prod.snd : A ⨯ B ⟶ B` formed using binary products alone. -/
theorem isKernelPair_prod_snd [HasBinaryProducts C] (A B : C) :
    IsKernelPair (prod.snd : A ⨯ B ⟶ B)
      (prod.lift (prod.fst ≫ prod.fst) prod.snd : (A ⨯ A) ⨯ B ⟶ A ⨯ B)
      (prod.lift (prod.fst ≫ prod.snd) prod.snd : (A ⨯ A) ⨯ B ⟶ A ⨯ B) := by
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk (by simp)
    (fun s ↦ prod.lift (prod.lift (s.fst ≫ prod.fst) (s.snd ≫ prod.fst)) (s.fst ≫ prod.snd))
    (fun s ↦ prod.hom_ext (by simp) (by simp))
    (fun s ↦ prod.hom_ext (by simp) (by simpa using s.condition))
    (fun s m hm₁ hm₂ ↦ prod.hom_ext (prod.hom_ext
      (by simpa using hm₁ =≫ prod.fst) (by simpa using hm₂ =≫ prod.fst))
      (by simpa using hm₁ =≫ prod.snd))⟩⟩

end InternalRelations

section CategoriesAndTheorem22

variable (C : Type u) [Category.{v} C]

/-- A category `C` is a *Gumm category* if it satisfies Gumm's shifting lemma for internal
equivalence relations: whenever `R ∧ S ≤ T`, `(x₁, x₂) ∈ R`, `(y₁, y₂) ∈ R`, `(x₁, y₁) ∈ S ∩ T`,
and `(x₂, y₂) ∈ S`, then `(x₂, y₂) ∈ T`. -/
def IsGummCategory : Prop :=
  ∀ ⦃R S T X W : C⦄ {r₁ r₂ : R ⟶ X} {s₁ s₂ : S ⟶ X} {t₁ t₂ : T ⟶ X},
    IsInternalEqRel r₁ r₂ → IsInternalEqRel s₁ s₂ → IsInternalEqRel t₁ t₂ →
    (∀ ⦃U : C⦄ {u v : U ⟶ X},
      InternalRel r₁ r₂ u v → InternalRel s₁ s₂ u v → InternalRel t₁ t₂ u v) →
    ∀ (x₁ x₂ y₁ y₂ : W ⟶ X),
      InternalRel r₁ r₂ x₁ x₂ → InternalRel r₁ r₂ y₁ y₂ →
      InternalRel s₁ s₂ x₁ y₁ → InternalRel t₁ t₂ x₁ y₁ → InternalRel s₁ s₂ x₂ y₂ →
      InternalRel t₁ t₂ x₂ y₂

/-- Definitional unfolding of `IsGummCategory`. -/
@[simp, grind =]
theorem isGummCategory_iff :
    IsGummCategory C ↔
      ∀ ⦃R S T X W : C⦄ {r₁ r₂ : R ⟶ X} {s₁ s₂ : S ⟶ X} {t₁ t₂ : T ⟶ X},
        IsInternalEqRel r₁ r₂ → IsInternalEqRel s₁ s₂ → IsInternalEqRel t₁ t₂ →
        (∀ ⦃U : C⦄ {u v : U ⟶ X},
          InternalRel r₁ r₂ u v → InternalRel s₁ s₂ u v → InternalRel t₁ t₂ u v) →
        ∀ (x₁ x₂ y₁ y₂ : W ⟶ X),
          InternalRel r₁ r₂ x₁ x₂ → InternalRel r₁ r₂ y₁ y₂ →
          InternalRel s₁ s₂ x₁ y₁ → InternalRel t₁ t₂ x₁ y₁ → InternalRel s₁ s₂ x₂ y₂ →
          InternalRel t₁ t₂ x₂ y₂ :=
  Iff.rfl

/-- A category with zero morphisms is *congruence hyperextensible* if it satisfies the pointed
shifting lemma restricted to configurations where `x₁` and `y₁` lie in the `0`-class of `S`. -/
def IsCongruenceHyperextensible [HasZeroMorphisms C] : Prop :=
  ∀ ⦃R S T X W : C⦄ {r₁ r₂ : R ⟶ X} {s₁ s₂ : S ⟶ X} {t₁ t₂ : T ⟶ X},
    IsInternalEqRel r₁ r₂ → IsInternalEqRel s₁ s₂ → IsInternalEqRel t₁ t₂ →
    (∀ ⦃U : C⦄ {u v : U ⟶ X},
      InternalRel r₁ r₂ u v → InternalRel s₁ s₂ u v → InternalRel t₁ t₂ u v) →
    ∀ (x₁ x₂ y₁ y₂ : W ⟶ X),
      InternalRel r₁ r₂ x₁ x₂ → InternalRel r₁ r₂ y₁ y₂ →
      InternalRel s₁ s₂ x₁ 0 → InternalRel s₁ s₂ y₁ 0 →
      InternalRel t₁ t₂ x₁ y₁ → InternalRel s₁ s₂ x₂ y₂ →
      InternalRel t₁ t₂ x₂ y₂

/-- Definitional unfolding of `IsCongruenceHyperextensible`. -/
@[simp, grind =]
theorem isCongruenceHyperextensible_iff [HasZeroMorphisms C] :
    IsCongruenceHyperextensible C ↔
      ∀ ⦃R S T X W : C⦄ {r₁ r₂ : R ⟶ X} {s₁ s₂ : S ⟶ X} {t₁ t₂ : T ⟶ X},
        IsInternalEqRel r₁ r₂ → IsInternalEqRel s₁ s₂ → IsInternalEqRel t₁ t₂ →
        (∀ ⦃U : C⦄ {u v : U ⟶ X},
          InternalRel r₁ r₂ u v → InternalRel s₁ s₂ u v → InternalRel t₁ t₂ u v) →
        ∀ (x₁ x₂ y₁ y₂ : W ⟶ X),
          InternalRel r₁ r₂ x₁ x₂ → InternalRel r₁ r₂ y₁ y₂ →
          InternalRel s₁ s₂ x₁ 0 → InternalRel s₁ s₂ y₁ 0 →
          InternalRel t₁ t₂ x₁ y₁ → InternalRel s₁ s₂ x₂ y₂ →
          InternalRel t₁ t₂ x₂ y₂ :=
  Iff.rfl

/-- A category with zero morphisms and binary products is *centralic* if
`f(x, 0) = f(y, 0) → f(x, z) = f(y, z)` for all `f : A ⨯ B ⟶ Z`, `x y : U ⟶ A`, `z : U ⟶ B`. -/
def IsCentralic [HasZeroMorphisms C] [HasBinaryProducts C] : Prop :=
  ∀ ⦃A B Z U : C⦄ (f : A ⨯ B ⟶ Z) (x y : U ⟶ A) (z : U ⟶ B),
    prod.lift x 0 ≫ f = prod.lift y 0 ≫ f → prod.lift x z ≫ f = prod.lift y z ≫ f

/-- Definitional unfolding of `IsCentralic`. -/
@[simp, grind =]
theorem isCentralic_iff [HasZeroMorphisms C] [HasBinaryProducts C] :
    IsCentralic C ↔
      ∀ ⦃A B Z U : C⦄ (f : A ⨯ B ⟶ Z) (x y : U ⟶ A) (z : U ⟶ B),
        prod.lift x 0 ≫ f = prod.lift y 0 ≫ f → prod.lift x z ≫ f = prod.lift y z ≫ f :=
  Iff.rfl

variable {C}

/-- Kernel-congruence reformulation of the normal-projections implication for a morphism `f`
with kernel pair `(k₁, k₂)`. -/
theorem eqnC_iff_kernelPair_shifting [HasZeroMorphisms C] [HasBinaryProducts C]
    {A B Z U R : C} {f : A ⨯ B ⟶ Z} {k₁ k₂ : R ⟶ A ⨯ B} (hk : IsKernelPair f k₁ k₂)
    (a : U ⟶ A) (b : U ⟶ B) :
    (prod.lift a 0 ≫ f = 0 → prod.lift a b ≫ f = prod.lift 0 b ≫ f) ↔
      (InternalRel k₁ k₂ (prod.lift a 0) 0 →
        InternalRel k₁ k₂ (prod.lift a b) (prod.lift 0 b)) := by
  rw [isKernelPair_internalRel_iff hk, isKernelPair_internalRel_iff hk, Limits.zero_comp]

/-- Every pointed Gumm category is congruence hyperextensible. -/
theorem IsGummCategory.isCongruenceHyperextensible [HasZeroMorphisms C]
    (hG : IsGummCategory C) : IsCongruenceHyperextensible C := by
  intro R S T X W r₁ r₂ s₁ s₂ t₁ t₂ hr hs ht hsub x₁ x₂ y₁ y₂ hx₁₂ hy₁₂ hx₀ hy₀ hTxy₁ hSxy₂
  exact hG hr hs ht hsub x₁ x₂ y₁ y₂ hx₁₂ hy₁₂
    (internalRel_trans hs hx₀ (internalRel_symm hs hy₀)) hTxy₁ hSxy₂

/-- Every congruence hyperextensible category with binary products and pullbacks is centralic. -/
theorem IsCongruenceHyperextensible.isCentralic [HasZeroMorphisms C] [HasBinaryProducts C]
    [HasPullbacks C] (hch : IsCongruenceHyperextensible C) : IsCentralic C := by
  intro A B Z U f x y z hxy
  let kr₁ : A ⨯ (B ⨯ B) ⟶ A ⨯ B := prod.lift prod.fst (prod.snd ≫ prod.fst)
  let kr₂ : A ⨯ (B ⨯ B) ⟶ A ⨯ B := prod.lift prod.fst (prod.snd ≫ prod.snd)
  let ks₁ : (A ⨯ A) ⨯ B ⟶ A ⨯ B := prod.lift (prod.fst ≫ prod.fst) prod.snd
  let ks₂ : (A ⨯ A) ⨯ B ⟶ A ⨯ B := prod.lift (prod.fst ≫ prod.snd) prod.snd
  let kt₁ : pullback f f ⟶ A ⨯ B := pullback.fst f f
  let kt₂ : pullback f f ⟶ A ⨯ B := pullback.snd f f
  have hkr : IsKernelPair (prod.fst : A ⨯ B ⟶ A) kr₁ kr₂ := isKernelPair_prod_fst A B
  have hks : IsKernelPair (prod.snd : A ⨯ B ⟶ B) ks₁ ks₂ := isKernelPair_prod_snd A B
  have hkt : IsKernelPair f kt₁ kt₂ := IsKernelPair.of_hasPullback f
  have hsub : ∀ ⦃W : C⦄ {u v : W ⟶ A ⨯ B},
      InternalRel kr₁ kr₂ u v → InternalRel ks₁ ks₂ u v → InternalRel kt₁ kt₂ u v := by
    intro W u v huvR huvS
    rw [isKernelPair_internalRel_iff hkr] at huvR
    rw [isKernelPair_internalRel_iff hks] at huvS
    rw [isKernelPair_internalRel_iff hkt, prod.hom_ext huvR huvS]
  have hx₁₂ : InternalRel kr₁ kr₂ (prod.lift x 0) (prod.lift x z) :=
    (isKernelPair_internalRel_iff hkr _ _).mpr (by simp)
  have hy₁₂ : InternalRel kr₁ kr₂ (prod.lift y 0) (prod.lift y z) :=
    (isKernelPair_internalRel_iff hkr _ _).mpr (by simp)
  have hx₀ : InternalRel ks₁ ks₂ (prod.lift x 0) 0 :=
    (isKernelPair_internalRel_iff hks _ _).mpr (by simp)
  have hy₀ : InternalRel ks₁ ks₂ (prod.lift y 0) 0 :=
    (isKernelPair_internalRel_iff hks _ _).mpr (by simp)
  have hTxy₁ : InternalRel kt₁ kt₂ (prod.lift x 0) (prod.lift y 0) :=
    (isKernelPair_internalRel_iff hkt _ _).mpr hxy
  have hSxy₂ : InternalRel ks₁ ks₂ (prod.lift x z) (prod.lift y z) :=
    (isKernelPair_internalRel_iff hks _ _).mpr (by simp)
  exact (isKernelPair_internalRel_iff hkt _ _).mp
    (hch hkr.isInternalEqRel hks.isInternalEqRel hkt.isInternalEqRel hsub
      (prod.lift x 0) (prod.lift x z) (prod.lift y 0) (prod.lift y z)
      hx₁₂ hy₁₂ hx₀ hy₀ hTxy₁ hSxy₂)

/-- Every centralic category has normal projections. -/
theorem IsCentralic.hasNormalProjections [HasZeroMorphisms C] [HasBinaryProducts C]
    (hc : IsCentralic C) : HasNormalProjections C := by
  rw [hasNormalProjections_iff_eqnC]
  intro A B Z U f a b hf
  apply hc f a 0 b
  rwa [show (prod.lift 0 0 : U ⟶ A ⨯ B) = 0 from prod.hom_ext (by simp) (by simp),
    Limits.zero_comp]

/-- Every congruence hyperextensible category with binary products and pullbacks has normal
projections. -/
theorem IsCongruenceHyperextensible.hasNormalProjections [HasZeroMorphisms C]
    [HasBinaryProducts C] [HasPullbacks C] (hch : IsCongruenceHyperextensible C) :
    HasNormalProjections C :=
  hch.isCentralic.hasNormalProjections

/-- Every pointed Gumm category with binary products and pullbacks has normal projections. -/
theorem IsGummCategory.hasNormalProjections [HasZeroMorphisms C] [HasBinaryProducts C]
    [HasPullbacks C] (hG : IsGummCategory C) : HasNormalProjections C :=
  hG.isCongruenceHyperextensible.hasNormalProjections

end CategoriesAndTheorem22

section PointsStructure

variable {C : Type u} [Category.{v} C]

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

/-- The object `(Y, 𝟙 Y, 𝟙 Y)` is a zero object in `PtCat Y`. -/
theorem isZero_zero_ptCat (Y : C) : IsZero (⟨Y, 𝟙 Y, 𝟙 Y, Category.id_comp _⟩ : PtCat Y) where
  unique_to P := ⟨⟨⟨P.s, P.sec, Category.id_comp _⟩, fun f ↦
    PtCat.hom_ext (by simpa using f.w_s)⟩⟩
  unique_from P := ⟨⟨⟨P.p, Category.comp_id _, P.sec⟩, fun f ↦
    PtCat.hom_ext (by simpa using f.w_p)⟩⟩

/-- Canonical `HasZeroObject` instance-reducible theorem on `PtCat Y`. -/
theorem instHasZeroObjectPtCat (Y : C) : HasZeroObject (PtCat Y) :=
  (isZero_zero_ptCat Y).hasZeroObject

/-- Canonical `HasZeroMorphisms` instance-reducible definition on `PtCat Y`. -/
@[expose, instance_reducible]
def instHasZeroMorphismsPtCat (Y : C) : HasZeroMorphisms (PtCat Y) where
  zero P Q := ⟨⟨P.p ≫ Q.s, by simp, by simp⟩⟩
  comp_zero := fun {P Q} f Z ↦ PtCat.hom_ext (by
    change f.hom ≫ (Q.p ≫ Z.s) = P.p ≫ Z.s
    rw [← Category.assoc, f.w_p])
  zero_comp := fun X {P Q} f ↦ PtCat.hom_ext (by
    change (X.p ≫ P.s) ≫ f.hom = X.p ≫ Q.s
    rw [Category.assoc, f.w_s])

attribute [local instance] instHasZeroObjectPtCat instHasZeroMorphismsPtCat

private theorem ptCat_zero_hom {Y : C} (P Q : PtCat Y) : (0 : P ⟶ Q).hom = P.p ≫ Q.s :=
  rfl

private theorem ptCat_comp_hom {Y : C} {P Q R : PtCat Y} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

section PtLimits

variable [HasPullbacks C] {Y : C}

/-- Binary fan cone in `PtCat Y` given by pullback over `Y`. -/
private noncomputable def ptCatProductFan (P Q : PtCat Y) : BinaryFan P Q :=
  BinaryFan.mk
    (P := ⟨Limits.pullback P.p Q.p, pullback.fst P.p Q.p ≫ P.p,
      pullback.lift P.s Q.s (by rw [P.sec, Q.sec]),
      by rw [pullback.lift_fst_assoc, P.sec]⟩)
    ⟨pullback.fst P.p Q.p, rfl, pullback.lift_fst _ _ _⟩
    ⟨pullback.snd P.p Q.p, pullback.condition.symm, pullback.lift_snd _ _ _⟩

private noncomputable def ptCatProductIsLimit (P Q : PtCat Y) :
    IsLimit (ptCatProductFan P Q) :=
  BinaryFan.IsLimit.mk (ptCatProductFan P Q)
    (fun f g ↦ ⟨pullback.lift f.hom g.hom (by rw [f.w_p, g.w_p]),
      by simp [ptCatProductFan],
      pullback.hom_ext (by simp [ptCatProductFan]) (by simp [ptCatProductFan])⟩)
    (fun f g ↦ PtCat.hom_ext (pullback.lift_fst _ _ _))
    (fun f g ↦ PtCat.hom_ext (pullback.lift_snd _ _ _))
    (fun f g m hm₁ hm₂ ↦ PtCat.hom_ext (pullback.hom_ext
      (by
        have h1 := congrArg PtCat.Hom.hom hm₁
        rw [ptCat_comp_hom] at h1
        dsimp [ptCatProductFan] at h1
        simpa using h1)
      (by
        have h2 := congrArg PtCat.Hom.hom hm₂
        rw [ptCat_comp_hom] at h2
        dsimp [ptCatProductFan] at h2
        simpa using h2)))

/-- Canonical `HasBinaryProducts` instance theorem on `PtCat Y`. -/
theorem instHasBinaryProductsPtCat (Y : C) : HasBinaryProducts (PtCat Y) :=
  @hasBinaryProducts_of_hasLimit_pair (PtCat Y) _ fun {P Q} ↦
    HasLimit.mk ⟨ptCatProductFan P Q, ptCatProductIsLimit P Q⟩

private noncomputable def ptCatPullbackCone {P₁ P₂ P₃ : PtCat Y} (f : P₁ ⟶ P₃) (g : P₂ ⟶ P₃) :
    PullbackCone f g :=
  PullbackCone.mk
    (W := ⟨Limits.pullback f.hom g.hom, pullback.fst f.hom g.hom ≫ P₁.p,
      pullback.lift P₁.s P₂.s (by rw [f.w_s, g.w_s]),
      by rw [pullback.lift_fst_assoc, P₁.sec]⟩)
    ⟨pullback.fst f.hom g.hom, rfl, pullback.lift_fst _ _ _⟩
    ⟨pullback.snd f.hom g.hom, by
      dsimp
      rw [← g.w_p, ← Category.assoc, ← pullback.condition, Category.assoc, f.w_p],
      pullback.lift_snd _ _ _⟩
    (PtCat.hom_ext pullback.condition)

private noncomputable def ptCatPullbackIsLimit {P₁ P₂ P₃ : PtCat Y} (f : P₁ ⟶ P₃) (g : P₂ ⟶ P₃) :
    IsLimit (ptCatPullbackCone f g) :=
  PullbackCone.IsLimit.mk (ptCatPullbackCone f g).condition
    (fun s ↦ ⟨pullback.lift s.fst.hom s.snd.hom (congrArg PtCat.Hom.hom s.condition),
      by dsimp [ptCatPullbackCone]; simp [← Category.assoc],
      pullback.hom_ext (by simp [ptCatPullbackCone]) (by simp [ptCatPullbackCone])⟩)
    (fun s ↦ PtCat.hom_ext (pullback.lift_fst _ _ _))
    (fun s ↦ PtCat.hom_ext (pullback.lift_snd _ _ _))
    (fun s m hm₁ hm₂ ↦ PtCat.hom_ext (pullback.hom_ext
      (by
        have h1 := congrArg PtCat.Hom.hom hm₁
        rw [ptCat_comp_hom] at h1
        dsimp [ptCatPullbackCone] at h1
        simpa using h1)
      (by
        have h2 := congrArg PtCat.Hom.hom hm₂
        rw [ptCat_comp_hom] at h2
        dsimp [ptCatPullbackCone] at h2
        simpa using h2)))

/-- Canonical `HasPullbacks` instance theorem on `PtCat Y`. -/
theorem instHasPullbacksPtCat (Y : C) : HasPullbacks (PtCat Y) :=
  @hasPullbacks_of_hasLimit_cospan (PtCat Y) _ fun {_ _ _} f g ↦
    HasLimit.mk ⟨ptCatPullbackCone f g, ptCatPullbackIsLimit f g⟩

end PtLimits

end PointsStructure

section GummLocalCharacterization

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

attribute [local instance] instHasZeroObjectPtCat instHasZeroMorphismsPtCat
  instHasBinaryProductsPtCat instHasPullbacksPtCat

private theorem isInternalEqRel_of_ptCat {Y : C} {R P : PtCat Y} {r₁ r₂ : R ⟶ P}
    (hr : IsInternalEqRel r₁ r₂) : IsInternalEqRel r₁.hom r₂.hom := by
  have hrp₁ : r₁.hom ≫ P.p = R.p := r₁.w_p
  have hrp₂ : r₂.hom ≫ P.p = R.p := r₂.w_p
  let m₀ : R.obj ⟶ Limits.pullback P.p P.p :=
    pullback.lift r₁.hom r₂.hom (hrp₁.trans hrp₂.symm)
  have hm₀_fst : m₀ ≫ pullback.fst P.p P.p = r₁.hom := pullback.lift_fst _ _ _
  have hm₀_snd : m₀ ≫ pullback.snd P.p P.p = r₂.hom := pullback.lift_snd _ _ _
  let Qm : PtCat Y :=
    ⟨Limits.pullback m₀ m₀, pullback.fst m₀ m₀ ≫ R.p,
      pullback.lift R.s R.s rfl, by rw [pullback.lift_fst_assoc, R.sec]⟩
  let q₁ : Qm ⟶ R := ⟨pullback.fst m₀ m₀, rfl, pullback.lift_fst _ _ _⟩
  let q₂ : Qm ⟶ R :=
    ⟨pullback.snd m₀ m₀, by
      dsimp [Qm]
      calc pullback.snd m₀ m₀ ≫ R.p
          = pullback.snd m₀ m₀ ≫ (r₁.hom ≫ P.p) := congrArg (pullback.snd m₀ m₀ ≫ ·) hrp₁.symm
        _ = (pullback.snd m₀ m₀ ≫ m₀) ≫ pullback.fst P.p P.p ≫ P.p := by
              rw [Category.assoc, ← Category.assoc m₀, hm₀_fst]
        _ = (pullback.fst m₀ m₀ ≫ m₀) ≫ pullback.fst P.p P.p ≫ P.p := by
              rw [pullback.condition (f := m₀) (g := m₀)]
        _ = pullback.fst m₀ m₀ ≫ (r₁.hom ≫ P.p) := by
              rw [Category.assoc, ← Category.assoc m₀, hm₀_fst]
        _ = pullback.fst m₀ m₀ ≫ R.p := congrArg (pullback.fst m₀ m₀ ≫ ·) hrp₁,
      pullback.lift_snd _ _ _⟩
  have hpi : pullback.fst m₀ m₀ = pullback.snd m₀ m₀ := by
    have hq : q₁ = q₂ := by
      apply hr.hom_ext
      · apply PtCat.hom_ext
        rw [ptCat_comp_hom, ptCat_comp_hom]
        dsimp [q₁, q₂]
        calc pullback.fst m₀ m₀ ≫ r₁.hom
            = (pullback.fst m₀ m₀ ≫ m₀) ≫ pullback.fst P.p P.p := by
                simp only [hm₀_fst, Category.assoc]
          _ = (pullback.snd m₀ m₀ ≫ m₀) ≫ pullback.fst P.p P.p := by
                rw [pullback.condition (f := m₀) (g := m₀)]
          _ = pullback.snd m₀ m₀ ≫ r₁.hom := by simp only [hm₀_fst, Category.assoc]
      · apply PtCat.hom_ext
        rw [ptCat_comp_hom, ptCat_comp_hom]
        dsimp [q₁, q₂]
        calc pullback.fst m₀ m₀ ≫ r₂.hom
            = (pullback.fst m₀ m₀ ≫ m₀) ≫ pullback.snd P.p P.p := by
                simp only [hm₀_snd, Category.assoc]
          _ = (pullback.snd m₀ m₀ ≫ m₀) ≫ pullback.snd P.p P.p := by
                rw [pullback.condition (f := m₀) (g := m₀)]
          _ = pullback.snd m₀ m₀ ≫ r₂.hom := by simp only [hm₀_snd, Category.assoc]
    exact congrArg PtCat.Hom.hom hq
  have hm₀_mono : Mono m₀ := (IsKernelPair.of_hasPullback m₀).mono_of_eq_fst_snd hpi
  have hjoint : ∀ ⦃W : C⦄ ⦃u v : W ⟶ R.obj⦄,
      u ≫ r₁.hom = v ≫ r₁.hom → u ≫ r₂.hom = v ≫ r₂.hom → u = v := by
    intro W u v h₁ h₂
    have heq : u ≫ m₀ = v ≫ m₀ := pullback.hom_ext
      (by simp only [Category.assoc, hm₀_fst, h₁])
      (by simp only [Category.assoc, hm₀_snd, h₂])
    exact (cancel_mono m₀).mp heq
  refine ⟨hjoint, ?_, ?_, ?_⟩
  · obtain ⟨δ, hδ₁, hδ₂⟩ := hr.refl
    exact ⟨δ.hom, congrArg PtCat.Hom.hom hδ₁, congrArg PtCat.Hom.hom hδ₂⟩
  · obtain ⟨σ, hσ₁, hσ₂⟩ := hr.symm
    exact ⟨σ.hom, congrArg PtCat.Hom.hom hσ₁, congrArg PtCat.Hom.hom hσ₂⟩
  · intro W a b hab
    let Q : PtCat Y :=
      ⟨Limits.pullback r₂.hom r₁.hom, pullback.fst r₂.hom r₁.hom ≫ R.p,
        pullback.lift R.s R.s (by rw [r₂.w_s, r₁.w_s]),
        by rw [pullback.lift_fst_assoc, R.sec]⟩
    let a' : Q ⟶ R := ⟨pullback.fst r₂.hom r₁.hom, rfl, pullback.lift_fst _ _ _⟩
    let b' : Q ⟶ R :=
      ⟨pullback.snd r₂.hom r₁.hom, by
        dsimp [Q]
        calc pullback.snd r₂.hom r₁.hom ≫ R.p
            = (pullback.snd r₂.hom r₁.hom ≫ r₁.hom) ≫ P.p := by
                rw [Category.assoc]
                exact congrArg (pullback.snd r₂.hom r₁.hom ≫ ·) hrp₁.symm
          _ = (pullback.fst r₂.hom r₁.hom ≫ r₂.hom) ≫ P.p := by
                rw [pullback.condition (f := r₂.hom) (g := r₁.hom)]
          _ = pullback.fst r₂.hom r₁.hom ≫ R.p := by
                rw [Category.assoc]
                exact congrArg (pullback.fst r₂.hom r₁.hom ≫ ·) hrp₂,
        pullback.lift_snd _ _ _⟩
    have hab' : a' ≫ r₂ = b' ≫ r₁ := PtCat.hom_ext pullback.condition
    obtain ⟨c', hc₁, hc₂⟩ := hr.trans a' b' hab'
    let l : W ⟶ Limits.pullback r₂.hom r₁.hom := pullback.lift a b hab
    have hc₁' : c'.hom ≫ r₁.hom = pullback.fst r₂.hom r₁.hom ≫ r₁.hom := by
      have h := congrArg PtCat.Hom.hom hc₁
      rw [ptCat_comp_hom, ptCat_comp_hom] at h
      exact h
    have hc₂' : c'.hom ≫ r₂.hom = pullback.snd r₂.hom r₁.hom ≫ r₂.hom := by
      have h := congrArg PtCat.Hom.hom hc₂
      rw [ptCat_comp_hom, ptCat_comp_hom] at h
      exact h
    exact ⟨l ≫ c'.hom,
      by rw [Category.assoc, hc₁', ← Category.assoc, pullback.lift_fst],
      by rw [Category.assoc, hc₂', ← Category.assoc, pullback.lift_snd]⟩

private theorem ptCat_isGummCategory {Y : C} (hG : IsGummCategory C) :
    IsGummCategory (PtCat Y) := by
  intro R S T P W r₁ r₂ s₁ s₂ t₁ t₂ hr hs ht hsub x₁ x₂ y₁ y₂ hx₁₂ hy₁₂ hSxy₁ hTxy₁ hSxy₂
  let hr' := isInternalEqRel_of_ptCat hr
  let hs' := isInternalEqRel_of_ptCat hs
  let ht' := isInternalEqRel_of_ptCat ht
  have hrp₁ : r₁.hom ≫ P.p = R.p := r₁.w_p
  have hrp₂ : r₂.hom ≫ P.p = R.p := r₂.w_p
  have hsp₁ : s₁.hom ≫ P.p = S.p := s₁.w_p
  have hsp₂ : s₂.hom ≫ P.p = S.p := s₂.w_p
  let mR : R.obj ⟶ Limits.pullback P.p P.p :=
    pullback.lift r₁.hom r₂.hom (hrp₁.trans hrp₂.symm)
  let mS : S.obj ⟶ Limits.pullback P.p P.p :=
    pullback.lift s₁.hom s₂.hom (hsp₁.trans hsp₂.symm)
  have hm_sec : R.s ≫ mR = S.s ≫ mS := by
    apply pullback.hom_ext
    · simp only [mR, mS, Category.assoc, pullback.lift_fst]
      rw [r₁.w_s, s₁.w_s]
    · simp only [mR, mS, Category.assoc, pullback.lift_snd]
      rw [r₂.w_s, s₂.w_s]
  let Q : PtCat Y :=
    ⟨Limits.pullback mR mS, pullback.fst mR mS ≫ R.p,
      pullback.lift R.s S.s hm_sec,
      by rw [pullback.lift_fst_assoc, R.sec]⟩
  let q₁ : Q ⟶ R := ⟨pullback.fst mR mS, rfl, pullback.lift_fst _ _ _⟩
  let q₂ : Q ⟶ S :=
    ⟨pullback.snd mR mS, by
      dsimp [Q]
      have hfp : pullback.fst mR mS ≫ r₁.hom = pullback.snd mR mS ≫ s₁.hom := by
        have := pullback.condition (f := mR) (g := mS) =≫ pullback.fst P.p P.p
        simpa [mR, mS] using this
      calc pullback.snd mR mS ≫ S.p
          = (pullback.snd mR mS ≫ s₁.hom) ≫ P.p := by
              rw [Category.assoc]
              exact congrArg (pullback.snd mR mS ≫ ·) hsp₁.symm
        _ = (pullback.fst mR mS ≫ r₁.hom) ≫ P.p := by rw [hfp]
        _ = pullback.fst mR mS ≫ R.p := by
              rw [Category.assoc]
              exact congrArg (pullback.fst mR mS ≫ ·) hrp₁,
      pullback.lift_snd _ _ _⟩
  have hq₁₂_1 : q₁ ≫ r₁ = q₂ ≫ s₁ := by
    apply PtCat.hom_ext
    rw [ptCat_comp_hom, ptCat_comp_hom]
    have := pullback.condition (f := mR) (g := mS) =≫ pullback.fst P.p P.p
    simpa [q₁, q₂, mR, mS] using this
  have hq₁₂_2 : q₁ ≫ r₂ = q₂ ≫ s₂ := by
    apply PtCat.hom_ext
    rw [ptCat_comp_hom, ptCat_comp_hom]
    have := pullback.condition (f := mR) (g := mS) =≫ pullback.snd P.p P.p
    simpa [q₁, q₂, mR, mS] using this
  obtain ⟨wQ, hwQ₁, hwQ₂⟩ := hsub ⟨q₁, rfl, rfl⟩ ⟨q₂, hq₁₂_1.symm, hq₁₂_2.symm⟩
  have hsub' : ∀ ⦃U : C⦄ {u v : U ⟶ P.obj},
      InternalRel r₁.hom r₂.hom u v → InternalRel s₁.hom s₂.hom u v →
      InternalRel t₁.hom t₂.hom u v := by
    intro U u v ⟨au, hau₁, hau₂⟩ ⟨bu, hbu₁, hbu₂⟩
    have hm_u : au ≫ mR = bu ≫ mS := by
      apply pullback.hom_ext <;> simp [mR, mS, hau₁, hau₂, hbu₁, hbu₂]
    let l : U ⟶ Q.obj := pullback.lift au bu hm_u
    have hwQ₁' : wQ.hom ≫ t₁.hom = q₁.hom ≫ r₁.hom := by
      have h := congrArg PtCat.Hom.hom hwQ₁
      rw [ptCat_comp_hom, ptCat_comp_hom] at h
      exact h
    have hwQ₂' : wQ.hom ≫ t₂.hom = q₁.hom ≫ r₂.hom := by
      have h := congrArg PtCat.Hom.hom hwQ₂
      rw [ptCat_comp_hom, ptCat_comp_hom] at h
      exact h
    refine ⟨l ≫ wQ.hom, ?_, ?_⟩
    · calc (l ≫ wQ.hom) ≫ t₁.hom = l ≫ (wQ.hom ≫ t₁.hom) := Category.assoc _ _ _
        _ = l ≫ q₁.hom ≫ r₁.hom := by rw [hwQ₁']
        _ = (l ≫ pullback.fst mR mS) ≫ r₁.hom := by simp [q₁, Category.assoc]
        _ = u := by rw [pullback.lift_fst, hau₁]
    · calc (l ≫ wQ.hom) ≫ t₂.hom = l ≫ (wQ.hom ≫ t₂.hom) := Category.assoc _ _ _
        _ = l ≫ q₁.hom ≫ r₂.hom := by rw [hwQ₂']
        _ = (l ≫ pullback.fst mR mS) ≫ r₂.hom := by simp [q₁, Category.assoc]
        _ = v := by rw [pullback.lift_fst, hau₂]
  obtain ⟨wₓ, hwx₁, hwx₂⟩ := hx₁₂
  obtain ⟨wy, hwy₁, hwy₂⟩ := hy₁₂
  obtain ⟨ws₁, hws₁₁, hws₁₂⟩ := hSxy₁
  obtain ⟨wt₁, hwt₁₁, hwt₁₂⟩ := hTxy₁
  obtain ⟨ws₂, hws₂₁, hws₂₂⟩ := hSxy₂
  obtain ⟨w₀, hw₀₁, hw₀₂⟩ := hG hr' hs' ht' hsub' x₁.hom x₂.hom y₁.hom y₂.hom
    ⟨wₓ.hom, by simpa [ptCat_comp_hom] using congrArg PtCat.Hom.hom hwx₁,
      by simpa [ptCat_comp_hom] using congrArg PtCat.Hom.hom hwx₂⟩
    ⟨wy.hom, by simpa [ptCat_comp_hom] using congrArg PtCat.Hom.hom hwy₁,
      by simpa [ptCat_comp_hom] using congrArg PtCat.Hom.hom hwy₂⟩
    ⟨ws₁.hom, by simpa [ptCat_comp_hom] using congrArg PtCat.Hom.hom hws₁₁,
      by simpa [ptCat_comp_hom] using congrArg PtCat.Hom.hom hws₁₂⟩
    ⟨wt₁.hom, by simpa [ptCat_comp_hom] using congrArg PtCat.Hom.hom hwt₁₁,
      by simpa [ptCat_comp_hom] using congrArg PtCat.Hom.hom hwt₁₂⟩
    ⟨ws₂.hom, by simpa [ptCat_comp_hom] using congrArg PtCat.Hom.hom hws₂₁,
      by simpa [ptCat_comp_hom] using congrArg PtCat.Hom.hom hws₂₂⟩
  have hw₀_p : w₀ ≫ T.p = W.p := by
    calc w₀ ≫ T.p = w₀ ≫ t₁.hom ≫ P.p := by rw [t₁.w_p]
      _ = x₂.hom ≫ P.p := by rw [← Category.assoc, hw₀₁]
      _ = W.p := x₂.w_p
  have hw₀_s : W.s ≫ w₀ = T.s := by
    apply ht'.hom_ext
    · calc (W.s ≫ w₀) ≫ t₁.hom = W.s ≫ x₂.hom := by rw [Category.assoc, hw₀₁]
        _ = P.s := x₂.w_s
        _ = T.s ≫ t₁.hom := t₁.w_s.symm
    · calc (W.s ≫ w₀) ≫ t₂.hom = W.s ≫ y₂.hom := by rw [Category.assoc, hw₀₂]
        _ = P.s := y₂.w_s
        _ = T.s ≫ t₂.hom := t₂.w_s.symm
  exact ⟨⟨w₀, hw₀_p, hw₀_s⟩, PtCat.hom_ext hw₀₁, PtCat.hom_ext hw₀₂⟩

/-- Every Gumm category satisfies `IsGummCategory (PtCat Y)` and hence
`IsCongruenceHyperextensible (PtCat Y)` for every object `Y`. -/
theorem IsGummCategory.ptCat_isCongruenceHyperextensible (hG : IsGummCategory C) (Y : C) :
    IsCongruenceHyperextensible (PtCat Y) :=
  (ptCat_isGummCategory hG).isCongruenceHyperextensible

section FiberCharacterization

variable [HasBinaryProducts C]

private noncomputable abbrev ptBase {W X : C} (x₁ : W ⟶ X) : PtCat W :=
  ⟨W ⨯ X, prod.fst, prod.lift (𝟙 W) x₁, prod.lift_fst _ _⟩

private noncomputable abbrev ptRel {W X E : C} (x₁ : W ⟶ X) (δ : X ⟶ E) : PtCat W :=
  ⟨W ⨯ E, prod.fst, prod.lift (𝟙 W) (x₁ ≫ δ), prod.lift_fst _ _⟩

private noncomputable def ptRelMap₁ {W X E : C} (x₁ : W ⟶ X) (δ : X ⟶ E) (e₁ : E ⟶ X)
    (hδ₁ : δ ≫ e₁ = 𝟙 X) : ptRel x₁ δ ⟶ ptBase x₁ :=
  ⟨prod.map (𝟙 W) e₁, by simp, by apply prod.hom_ext <;> simp [hδ₁]⟩

private noncomputable def ptRelMap₂ {W X E : C} (x₁ : W ⟶ X) (δ : X ⟶ E) (e₂ : E ⟶ X)
    (hδ₂ : δ ≫ e₂ = 𝟙 X) : ptRel x₁ δ ⟶ ptBase x₁ :=
  ⟨prod.map (𝟙 W) e₂, by simp, by apply prod.hom_ext <;> simp [hδ₂]⟩

omit [HasPullbacks C] in
private theorem ptRel_isInternalEqRel {W X E : C} (x₁ : W ⟶ X) {e₁ e₂ : E ⟶ X}
    (hE : IsInternalEqRel e₁ e₂) (δ : X ⟶ E) (hδ₁ : δ ≫ e₁ = 𝟙 X) (hδ₂ : δ ≫ e₂ = 𝟙 X) :
    IsInternalEqRel (ptRelMap₁ x₁ δ e₁ hδ₁) (ptRelMap₂ x₁ δ e₂ hδ₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q u v h₁ h₂
    apply PtCat.hom_ext
    apply prod.hom_ext
    · exact u.w_p.trans v.w_p.symm
    · apply hE.hom_ext
      · have h := congrArg PtCat.Hom.hom h₁ =≫ prod.snd
        rw [ptCat_comp_hom] at h
        simpa [ptRelMap₁, Category.assoc] using h
      · have h := congrArg PtCat.Hom.hom h₂ =≫ prod.snd
        rw [ptCat_comp_hom] at h
        simpa [ptRelMap₂, Category.assoc] using h
  · refine ⟨⟨prod.map (𝟙 W) δ, by simp, by apply prod.hom_ext <;> simp⟩, ?_, ?_⟩
    · apply PtCat.hom_ext
      rw [ptCat_comp_hom]
      apply prod.hom_ext <;> simp [ptRelMap₁, hδ₁]
    · apply PtCat.hom_ext
      rw [ptCat_comp_hom]
      apply prod.hom_ext <;> simp [ptRelMap₂, hδ₂]
  · obtain ⟨σ, hσ₁, hσ₂⟩ := hE.symm
    have hδσ : δ ≫ σ = δ :=
      hE.hom_ext (by rw [Category.assoc, hσ₁, hδ₂, hδ₁]) (by rw [Category.assoc, hσ₂, hδ₁, hδ₂])
    refine ⟨⟨prod.map (𝟙 W) σ, by simp, by apply prod.hom_ext <;> simp [hδσ]⟩, ?_, ?_⟩
    · apply PtCat.hom_ext
      rw [ptCat_comp_hom]
      apply prod.hom_ext <;> simp [ptRelMap₁, ptRelMap₂, hσ₁]
    · apply PtCat.hom_ext
      rw [ptCat_comp_hom]
      apply prod.hom_ext <;> simp [ptRelMap₁, ptRelMap₂, hσ₂]
  · intro Q a b hab
    have hab' : (a.hom ≫ prod.snd) ≫ e₂ = (b.hom ≫ prod.snd) ≫ e₁ := by
      have h := congrArg PtCat.Hom.hom hab =≫ prod.snd
      rw [ptCat_comp_hom, ptCat_comp_hom] at h
      simpa [ptRelMap₁, ptRelMap₂, Category.assoc] using h
    obtain ⟨c₂, hc₁, hc₂⟩ := hE.trans (a.hom ≫ prod.snd) (b.hom ≫ prod.snd) hab'
    have hsc₂ : Q.s ≫ c₂ = x₁ ≫ δ := by
      have ha_s : Q.s ≫ a.hom ≫ prod.snd = x₁ ≫ δ := by simp
      have hb_s : Q.s ≫ b.hom ≫ prod.snd = x₁ ≫ δ := by simp
      apply hE.hom_ext
      · rw [Category.assoc, hc₁, ← Category.assoc, ha_s, Category.assoc, hδ₁, Category.comp_id]
      · rw [Category.assoc, hc₂, ← Category.assoc, hb_s, Category.assoc, hδ₂, Category.comp_id]
    refine ⟨⟨prod.lift Q.p c₂, prod.lift_fst _ _,
      prod.hom_ext (by simp) (by simp [hsc₂])⟩, ?_, ?_⟩
    · apply PtCat.hom_ext
      rw [ptCat_comp_hom, ptCat_comp_hom]
      apply prod.hom_ext
      · calc (prod.lift Q.p c₂ ≫ (ptRelMap₁ x₁ δ e₁ hδ₁).hom) ≫ prod.fst = Q.p := by
              simp [ptRelMap₁]
          _ = a.hom ≫ prod.fst := a.w_p.symm
          _ = (a.hom ≫ (ptRelMap₁ x₁ δ e₁ hδ₁).hom) ≫ prod.fst := by simp [ptRelMap₁]
      · simp [ptRelMap₁, Category.assoc, hc₁]
    · apply PtCat.hom_ext
      rw [ptCat_comp_hom, ptCat_comp_hom]
      apply prod.hom_ext
      · calc (prod.lift Q.p c₂ ≫ (ptRelMap₂ x₁ δ e₂ hδ₂).hom) ≫ prod.fst = Q.p := by
              simp [ptRelMap₂]
          _ = b.hom ≫ prod.fst := b.w_p.symm
          _ = (b.hom ≫ (ptRelMap₂ x₁ δ e₂ hδ₂).hom) ≫ prod.fst := by simp [ptRelMap₂]
      · simp [ptRelMap₂, Category.assoc, hc₂]

omit [HasPullbacks C] in
private theorem ptRel_internalRel_iff {W X E : C} (x₁ : W ⟶ X) {e₁ e₂ : E ⟶ X}
    (hE : IsInternalEqRel e₁ e₂) (δ : X ⟶ E) (hδ₁ : δ ≫ e₁ = 𝟙 X) (hδ₂ : δ ≫ e₂ = 𝟙 X)
    {Q : PtCat W} (u v : Q ⟶ ptBase x₁) :
    InternalRel (ptRelMap₁ x₁ δ e₁ hδ₁) (ptRelMap₂ x₁ δ e₂ hδ₂) u v ↔
      InternalRel e₁ e₂ (u.hom ≫ prod.snd) (v.hom ≫ prod.snd) := by
  constructor
  · rintro ⟨w, hw₁, hw₂⟩
    have h₁ := congrArg PtCat.Hom.hom hw₁ =≫ prod.snd
    have h₂ := congrArg PtCat.Hom.hom hw₂ =≫ prod.snd
    rw [ptCat_comp_hom] at h₁ h₂
    exact ⟨w.hom ≫ prod.snd,
      by simpa [ptRelMap₁, Category.assoc] using h₁,
      by simpa [ptRelMap₂, Category.assoc] using h₂⟩
  · rintro ⟨w₂, hw₁, hw₂⟩
    have hsw : Q.s ≫ w₂ = x₁ ≫ δ := by
      have hus : Q.s ≫ u.hom ≫ prod.snd = x₁ := by simp
      have hvs : Q.s ≫ v.hom ≫ prod.snd = x₁ := by simp
      apply hE.hom_ext
      · rw [Category.assoc, hw₁, hus, Category.assoc, hδ₁, Category.comp_id]
      · rw [Category.assoc, hw₂, hvs, Category.assoc, hδ₂, Category.comp_id]
    refine ⟨⟨prod.lift Q.p w₂, prod.lift_fst _ _,
      prod.hom_ext (by simp) (by simp [hsw])⟩, ?_, ?_⟩
    · apply PtCat.hom_ext
      rw [ptCat_comp_hom]
      apply prod.hom_ext
      · calc (prod.lift Q.p w₂ ≫ (ptRelMap₁ x₁ δ e₁ hδ₁).hom) ≫ prod.fst = Q.p := by
              simp [ptRelMap₁]
          _ = u.hom ≫ prod.fst := u.w_p.symm
      · simp [ptRelMap₁, hw₁]
    · apply PtCat.hom_ext
      rw [ptCat_comp_hom]
      apply prod.hom_ext
      · calc (prod.lift Q.p w₂ ≫ (ptRelMap₂ x₁ δ e₂ hδ₂).hom) ≫ prod.fst = Q.p := by
              simp [ptRelMap₂]
          _ = v.hom ≫ prod.fst := v.w_p.symm
      · simp [ptRelMap₂, hw₂]

private theorem isGummCategory_of_forall_ptCat_isCongruenceHyperextensible
    (hfib : ∀ (Y : C), IsCongruenceHyperextensible (PtCat Y)) : IsGummCategory C := by
  intro R S T X W r₁ r₂ s₁ s₂ t₁ t₂ hr hs ht hsub x₁ x₂ y₁ y₂ hx₁₂ hy₁₂ hSxy₁ hTxy₁ hSxy₂
  obtain ⟨δR, hδR₁, hδR₂⟩ := hr.refl
  obtain ⟨δS, hδS₁, hδS₂⟩ := hs.refl
  obtain ⟨δT, hδT₁, hδT₂⟩ := ht.refl
  obtain ⟨wR₁, hwR₁₁, hwR₁₂⟩ := hx₁₂
  obtain ⟨wR₂, hwR₂₁, hwR₂₂⟩ := hy₁₂
  obtain ⟨wS₁, hwS₁₁, hwS₁₂⟩ := hSxy₁
  obtain ⟨wT₁, hwT₁₁, hwT₁₂⟩ := hTxy₁
  obtain ⟨wS₂, hwS₂₁, hwS₂₂⟩ := hSxy₂
  let Da := Limits.pullback r₁ x₁
  let pWa : Da ⟶ W := pullback.snd r₁ x₁
  let ra : Da ⟶ R := pullback.fst r₁ x₁
  have hDa : ra ≫ r₁ = pWa ≫ x₁ := pullback.condition
  let sa : W ⟶ Da := pullback.lift (x₁ ≫ δR) (𝟙 W) (by simp [hδR₁])
  let σa : W ⟶ Da := pullback.lift wR₁ (𝟙 W) (by simp [hwR₁₁])
  let ST := Limits.pullback (prod.lift s₁ s₂) (prod.lift t₁ t₂)
  let st₁ : ST ⟶ X := pullback.fst _ _ ≫ s₁
  let st₂ : ST ⟶ X := pullback.fst _ _ ≫ s₂
  have hst₁_t : pullback.snd _ _ ≫ t₁ = st₁ := by
    have := pullback.condition (f := prod.lift s₁ s₂) (g := prod.lift t₁ t₂) =≫ prod.fst
    simpa [st₁] using this.symm
  have hst₂_t : pullback.snd _ _ ≫ t₂ = st₂ := by
    have := pullback.condition (f := prod.lift s₁ s₂) (g := prod.lift t₁ t₂) =≫ prod.snd
    simpa [st₂] using this.symm
  let st_refl : X ⟶ ST :=
    pullback.lift δS δT (prod.hom_ext (by simp [hδS₁, hδT₁]) (by simp [hδS₂, hδT₂]))
  let st_w₁ : W ⟶ ST :=
    pullback.lift wS₁ wT₁ (prod.hom_ext (by simp [hwS₁₁, hwT₁₁]) (by simp [hwS₁₂, hwT₁₂]))
  let Db := Limits.pullback st₁ (pWa ≫ x₁)
  let st : Db ⟶ ST := pullback.fst st₁ (pWa ≫ x₁)
  let πab : Db ⟶ Da := pullback.snd st₁ (pWa ≫ x₁)
  have hDb : st ≫ st₁ = (πab ≫ pWa) ≫ x₁ := by
    simpa [Category.assoc] using pullback.condition (f := st₁) (g := pWa ≫ x₁)
  let sb : W ⟶ Db := pullback.lift (x₁ ≫ st_refl) sa (by simp [st₁, st_refl, hδS₁, sa, pWa])
  let σb : W ⟶ Db := pullback.lift st_w₁ σa (by simp [st₁, st_w₁, hwS₁₁, σa, pWa])
  let RS := Limits.pullback r₂ s₂
  let mRS : RS ⟶ X ⨯ X := prod.lift (pullback.fst r₂ s₂ ≫ r₁) (pullback.snd r₂ s₂ ≫ s₁)
  let mDb : Db ⟶ X ⨯ X := prod.lift (st ≫ st₂) (πab ≫ ra ≫ r₂)
  let D := Limits.pullback mRS mDb
  let πd : D ⟶ Db := pullback.snd mRS mDb
  let πrs : D ⟶ RS := pullback.fst mRS mDb
  let pW : D ⟶ W := πd ≫ πab ≫ pWa
  let rb : D ⟶ R := πrs ≫ pullback.fst r₂ s₂
  let s₂₂ : D ⟶ S := πrs ≫ pullback.snd r₂ s₂
  have hD_rb₁ : rb ≫ r₁ = πd ≫ st ≫ st₂ := by
    have := pullback.condition (f := mRS) (g := mDb) =≫ prod.fst
    simpa [rb, πrs, πd, mRS, mDb, Category.assoc] using this
  have hD_s₂₂₁ : s₂₂ ≫ s₁ = πd ≫ πab ≫ ra ≫ r₂ := by
    have := pullback.condition (f := mRS) (g := mDb) =≫ prod.snd
    simpa [s₂₂, πrs, πd, mRS, mDb, Category.assoc] using this
  have hD_b₂ : rb ≫ r₂ = s₂₂ ≫ s₂ := by
    simpa [rb, s₂₂, Category.assoc] using
      (pullback.fst mRS mDb) ≫= pullback.condition (f := r₂) (g := s₂)
  let rs_refl : X ⟶ RS := pullback.lift δR δS (by rw [hδR₂, hδS₂])
  let rs_w₂ : W ⟶ RS := pullback.lift wR₂ wS₂ (by rw [hwR₂₂, hwS₂₂])
  let sD : W ⟶ D := pullback.lift (x₁ ≫ rs_refl) sb (by
    apply prod.hom_ext
    · simp [mRS, mDb, rs_refl, hδR₁, sb, st, st₂, st_refl, hδS₂]
    · simp [mRS, mDb, rs_refl, hδS₁, sb, πab, sa, ra, hδR₂])
  let σD : W ⟶ D := pullback.lift rs_w₂ σb (by
    apply prod.hom_ext
    · simp [mRS, mDb, rs_w₂, hwR₂₁, σb, st, st₂, st_w₁, hwS₁₂]
    · simp [mRS, mDb, rs_w₂, hwS₂₁, σb, πab, σa, ra, hwR₁₂])
  have hsD_p : sD ≫ pW = 𝟙 W := by simp [sD, pW, πd, sb, πab, sa, pWa]
  have hσD_p : σD ≫ pW = 𝟙 W := by simp [σD, pW, πd, σb, πab, σa, pWa]
  let W' : PtCat W := ⟨D, pW, sD, hsD_p⟩
  let P' := ptBase x₁
  have hs_ra : sD ≫ πd ≫ πab ≫ ra = x₁ ≫ δR := by
    dsimp [sD, πd, sb, πab, sa, ra]
    rw [pullback.lift_snd_assoc, pullback.lift_snd_assoc, pullback.lift_fst]
  have hs_st : sD ≫ πd ≫ st = x₁ ≫ st_refl := by
    dsimp [sD, πd, sb, st]
    rw [pullback.lift_snd_assoc, pullback.lift_fst]
  have hs_rb : sD ≫ rb = x₁ ≫ δR := by
    simp [sD, rb, πrs, rs_refl]
  let x₂' : W' ⟶ P' :=
    ⟨prod.lift pW (πd ≫ πab ≫ ra ≫ r₂), prod.lift_fst _ _,
      prod.hom_ext (by simp [W', P', hsD_p]) (by
        dsimp [W', P']
        rw [Category.assoc, prod.lift_snd, prod.lift_snd]
        calc sD ≫ πd ≫ πab ≫ ra ≫ r₂
            = (sD ≫ πd ≫ πab ≫ ra) ≫ r₂ := by simp only [Category.assoc]
          _ = (x₁ ≫ δR) ≫ r₂ := by rw [hs_ra]
          _ = x₁ := by rw [Category.assoc, hδR₂, Category.comp_id])⟩
  let y₁' : W' ⟶ P' :=
    ⟨prod.lift pW (πd ≫ st ≫ st₂), prod.lift_fst _ _,
      prod.hom_ext (by simp [W', P', hsD_p]) (by
        dsimp [W', P']
        rw [Category.assoc, prod.lift_snd, prod.lift_snd]
        calc sD ≫ πd ≫ st ≫ st₂
            = (sD ≫ πd ≫ st) ≫ st₂ := by simp only [Category.assoc]
          _ = (x₁ ≫ st_refl) ≫ st₂ := by rw [hs_st]
          _ = x₁ := by simp [st₂, st_refl, hδS₂])⟩
  let y₂' : W' ⟶ P' :=
    ⟨prod.lift pW (rb ≫ r₂), prod.lift_fst _ _,
      prod.hom_ext (by simp [W', P', hsD_p]) (by
        dsimp [W', P']
        rw [Category.assoc, prod.lift_snd, prod.lift_snd]
        calc sD ≫ rb ≫ r₂
            = (sD ≫ rb) ≫ r₂ := by simp only [rb, Category.assoc]
          _ = (x₁ ≫ δR) ≫ r₂ := by rw [hs_rb]
          _ = x₁ := by rw [Category.assoc, hδR₂, Category.comp_id])⟩
  have hsub' : ∀ ⦃U : PtCat W⦄ {u v : U ⟶ P'},
      InternalRel (ptRelMap₁ x₁ δR r₁ hδR₁) (ptRelMap₂ x₁ δR r₂ hδR₂) u v →
      InternalRel (ptRelMap₁ x₁ δS s₁ hδS₁) (ptRelMap₂ x₁ δS s₂ hδS₂) u v →
      InternalRel (ptRelMap₁ x₁ δT t₁ hδT₁) (ptRelMap₂ x₁ δT t₂ hδT₂) u v := by
    intro U u v huvR huvS
    rw [ptRel_internalRel_iff x₁ ht δT hδT₁ hδT₂]
    exact hsub ((ptRel_internalRel_iff x₁ hr δR hδR₁ hδR₂ u v).mp huvR)
      ((ptRel_internalRel_iff x₁ hs δS hδS₁ hδS₂ u v).mp huvS)
  have hR' := ptRel_isInternalEqRel x₁ hr δR hδR₁ hδR₂
  have hS' := ptRel_isInternalEqRel x₁ hs δS hδS₁ hδS₂
  have hT' := ptRel_isInternalEqRel x₁ ht δT hδT₁ hδT₂
  have h0_hom : (0 : W' ⟶ P').hom = prod.lift pW (pW ≫ x₁) := by
    apply prod.hom_ext <;> simp [P', ptCat_zero_hom, W']
  have hx₁₂' : InternalRel (ptRelMap₁ x₁ δR r₁ hδR₁) (ptRelMap₂ x₁ δR r₂ hδR₂) 0 x₂' := by
    rw [ptRel_internalRel_iff x₁ hr δR hδR₁ hδR₂]
    refine ⟨πd ≫ πab ≫ ra, ?_, ?_⟩
    · simp [h0_hom, hDa, pW, Category.assoc]
    · simp [x₂']
  have hy₁₂' : InternalRel (ptRelMap₁ x₁ δR r₁ hδR₁) (ptRelMap₂ x₁ δR r₂ hδR₂) y₁' y₂' := by
    rw [ptRel_internalRel_iff x₁ hr δR hδR₁ hδR₂]
    exact ⟨rb, by simp [y₁', hD_rb₁], by simp [y₂']⟩
  have hSxy₁' : InternalRel (ptRelMap₁ x₁ δS s₁ hδS₁) (ptRelMap₂ x₁ δS s₂ hδS₂) 0 0 :=
    internalRel_refl hS' (0 : W' ⟶ P')
  have hS0y₁' : InternalRel (ptRelMap₁ x₁ δS s₁ hδS₁) (ptRelMap₂ x₁ δS s₂ hδS₂) y₁' 0 := by
    rw [ptRel_internalRel_iff x₁ hs δS hδS₁ hδS₂]
    exact internalRel_symm hs ⟨πd ≫ st ≫ pullback.fst _ _,
      by simp [h0_hom, hDb, st₁, st, pW, Category.assoc],
      by simp [y₁', st₂, Category.assoc]⟩
  have hTxy₁' : InternalRel (ptRelMap₁ x₁ δT t₁ hδT₁) (ptRelMap₂ x₁ δT t₂ hδT₂) 0 y₁' := by
    rw [ptRel_internalRel_iff x₁ ht δT hδT₁ hδT₂]
    refine ⟨πd ≫ st ≫ pullback.snd _ _, ?_, ?_⟩
    · calc (πd ≫ st ≫ pullback.snd _ _) ≫ t₁
          = πd ≫ st ≫ st₁ := by rw [Category.assoc, Category.assoc, hst₁_t]
        _ = (0 : W' ⟶ P').hom ≫ prod.snd := by simp [h0_hom, hDb, pW, st]
    · simp [y₁', hst₂_t, Category.assoc]
  have hSxy₂' : InternalRel (ptRelMap₁ x₁ δS s₁ hδS₁) (ptRelMap₂ x₁ δS s₂ hδS₂) x₂' y₂' := by
    rw [ptRel_internalRel_iff x₁ hs δS hδS₁ hδS₂]
    exact ⟨s₂₂, by simp [x₂', hD_s₂₂₁], by simp [y₂', hD_b₂]⟩
  have hres := hfib W hR' hS' hT' hsub' 0 x₂' y₁' y₂' hx₁₂' hy₁₂' hSxy₁' hS0y₁' hTxy₁' hSxy₂'
  obtain ⟨w₂, hw₂₁, hw₂₂⟩ := (ptRel_internalRel_iff x₁ ht δT hδT₁ hδT₂ x₂' y₂').mp hres
  refine ⟨σD ≫ w₂, ?_, ?_⟩
  · calc (σD ≫ w₂) ≫ t₁ = σD ≫ w₂ ≫ t₁ := Category.assoc _ _ _
      _ = σD ≫ (x₂'.hom ≫ prod.snd) := by rw [hw₂₁]
      _ = x₂ := by simp [x₂', σD, πd, σb, πab, σa, ra, hwR₁₂]
  · calc (σD ≫ w₂) ≫ t₂ = σD ≫ w₂ ≫ t₂ := Category.assoc _ _ _
      _ = σD ≫ (y₂'.hom ≫ prod.snd) := by rw [hw₂₂]
      _ = y₂ := by simp [y₂', σD, rb, πrs, rs_w₂, hwR₂₂]

/-- Characterization of Gumm categories with binary products and pullbacks as categories whose
fibers `PtCat Y` are all congruence hyperextensible. -/
theorem isGummCategory_iff_forall_ptCat_isCongruenceHyperextensible :
    IsGummCategory C ↔ ∀ (Y : C), IsCongruenceHyperextensible (PtCat Y) :=
  ⟨fun hG Y ↦ hG.ptCat_isCongruenceHyperextensible Y,
    isGummCategory_of_forall_ptCat_isCongruenceHyperextensible⟩

end FiberCharacterization

end GummLocalCharacterization

section NormalLocalProjectionsSection

/-- A category `C` with pullbacks has *normal local projections* if every fiber `PtCat Y` has
normal projections. -/
def HasNormalLocalProjections (C : Type u) [Category.{v} C] [HasPullbacks C] : Prop :=
  let _ := instHasZeroMorphismsPtCat (C := C)
  let _ := instHasBinaryProductsPtCat (C := C)
  ∀ (Y : C), @HasNormalProjections (PtCat Y) _ (instHasZeroMorphismsPtCat Y)
    (instHasBinaryProductsPtCat Y)

/-- Definitional unfolding of `HasNormalLocalProjections`. -/
@[simp, grind =]
theorem hasNormalLocalProjections_iff (C : Type u) [Category.{v} C] [HasPullbacks C] :
    HasNormalLocalProjections C ↔
      ∀ (Y : C), @HasNormalProjections (PtCat Y) _ (instHasZeroMorphismsPtCat Y)
        (instHasBinaryProductsPtCat Y) :=
  Iff.rfl

/-- Every Gumm category with pullbacks has normal local projections. -/
theorem IsGummCategory.hasNormalLocalProjections {C : Type u} [Category.{v} C] [HasPullbacks C]
    (hG : IsGummCategory C) : HasNormalLocalProjections C := by
  intro Y
  let _ := instHasZeroMorphismsPtCat Y
  let _ := instHasBinaryProductsPtCat Y
  let _ := instHasPullbacksPtCat Y
  exact (hG.ptCat_isCongruenceHyperextensible Y).hasNormalProjections

end NormalLocalProjectionsSection

end Papers.arxiv_2502_20474
