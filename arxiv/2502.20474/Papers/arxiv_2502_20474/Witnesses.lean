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
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.CategoryTheory.Category.Pointed
public import Papers.arxiv_2502_20474.AbelianObjects
public import Papers.arxiv_2502_20474.CongruenceHyperextensible
public import Papers.arxiv_2502_20474.NormalProjections
public import TauCeti.CategoryTheory.Category.Pointed.Limits

import Mathlib.GroupTheory.Perm.Fin

/-!
# Nontrivial Witnesses and Errata Counterexample

Instantiates the categorical notions and main theorems of Michael Hoefnagel and Zurab Janelidze,
*Abelian objects in categories with normal projections* (`arXiv:2502.20474`), on canonical
mathematical categories:

1. Positive witnesses in the abelian category `AddCommGrpCat.{u}` and the non-abelian semi-abelian
   category `GrpCat.{u}` (satisfying Gumm's shifting lemma, congruence hyperextensibility,
   centrality, normal projections, normal local projections, and a subtractive theory of abelian
   objects, with nontrivial abelian object `ℤ` and non-abelian object `S₃`).
2. Negative non-tautology witnesses in `Pointed.{u}` (failing normal projections, centrality,
   congruence hyperextensibility, and Gumm's shifting lemma).
3. A concrete counterexample in `AddCommGrpCat.{u}` to the unguarded diagram claim in Remark 1.3
   (`main.tex`, lines 137-145) when `f₂ ≫ g₂ = 0` is omitted.

## Main declarations
- `Papers.arxiv_2502_20474.addCommGrpCat_isGummCategory`,
  `Papers.arxiv_2502_20474.addCommGrpCat_hasNormalProjections`,
  `Papers.arxiv_2502_20474.addCommGrpCat_hasSubtractiveAbelianTheory`,
  `Papers.arxiv_2502_20474.int_isAbelianObject_addCommGrpCat`: abelian witnesses.
- `Papers.arxiv_2502_20474.grpCat_isGummCategory`,
  `Papers.arxiv_2502_20474.grpCat_hasNormalProjections`,
  `Papers.arxiv_2502_20474.grpCat_hasSubtractiveAbelianTheory`,
  `Papers.arxiv_2502_20474.grpCat_hasNormalLocalProjections`,
  `Papers.arxiv_2502_20474.int_isAbelianObject_grpCat`,
  `Papers.arxiv_2502_20474.perm3_not_isAbelianObject_grpCat`: non-abelian group witnesses.
- `Papers.arxiv_2502_20474.pointed_not_hasNormalProjections`,
  `Papers.arxiv_2502_20474.pointed_not_isCentralic`,
  `Papers.arxiv_2502_20474.pointed_not_isCongruenceHyperextensible`,
  `Papers.arxiv_2502_20474.pointed_not_isGummCategory`: negative witnesses in `Pointed`.
- `Papers.arxiv_2502_20474.remark13_counterexample_in_addCommGrpCat`: counterexample showing
  `f₂ ≫ g₂ = 0` cannot be omitted in Remark 1.3.

## Source correspondence
- Introduction (`main.tex`, lines 51-71), Theorem 2.1
  (`main.tex`, lines 158-178), and Theorem 2.2 / Gumm & centralic remarks
  (`main.tex`, lines 188-196): positive witnesses in `AddCommGrpCat` and `GrpCat`, and
  negative witnesses in `Pointed`.
- Remark 1.3 (`main.tex`, lines 137-145): `remark13_counterexample_in_addCommGrpCat`.

## Formalization Notes
`remark13_counterexample_in_addCommGrpCat` provides the compiling counterexample documented in
`README.md#formalization-notes`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

namespace Papers.arxiv_2502_20474

universe u

section AddCommGrpCatWitnesses

attribute [local instance] AddCommGrpCat.cartesianMonoidalCategory

/-- The category `AddCommGrpCat.{u}` of abelian groups satisfies Gumm's shifting lemma. -/
theorem addCommGrpCat_isGummCategory : IsGummCategory AddCommGrpCat.{u} := by
  rw [isGummCategory_iff]
  intro R S T X W r₁ r₂ s₁ s₂ t₁ t₂ hr hs ht hsub x₁ x₂ y₁ y₂ hx₁₂ hy₁₂ hSxy₁ hTxy₁ hSxy₂
  rw [internalRel_iff] at hx₁₂ hy₁₂ hSxy₁ hTxy₁ hSxy₂
  obtain ⟨δR, hδR₁, hδR₂⟩ := hr.refl
  obtain ⟨σR, hσR₁, hσR₂⟩ := hr.symm
  obtain ⟨δS, hδS₁, hδS₂⟩ := hs.refl
  obtain ⟨δT, hδT₁, hδT₂⟩ := ht.refl
  obtain ⟨wR₁, hwR₁₁, hwR₁₂⟩ := hx₁₂
  obtain ⟨wR₂, hwR₂₁, hwR₂₂⟩ := hy₁₂
  obtain ⟨wS₁, hwS₁₁, hwS₁₂⟩ := hSxy₁
  obtain ⟨wT₁, hwT₁₁, hwT₁₂⟩ := hTxy₁
  obtain ⟨wS₂, hwS₂₁, hwS₂₂⟩ := hSxy₂
  let z : W ⟶ X := x₁ - y₁ + y₂
  let mR : W ⟶ R := wR₁ ≫ σR - y₁ ≫ δR + wR₂
  have hmR₁ : mR ≫ r₁ = x₂ := by
    simp [mR, Preadditive.add_comp, Preadditive.sub_comp, Category.assoc,
      hσR₁, hδR₁, hwR₁₂, hwR₂₁]
  have hmR₂ : mR ≫ r₂ = z := by
    simp [mR, z, Preadditive.add_comp, Preadditive.sub_comp, Category.assoc,
      hσR₂, hδR₂, hwR₁₁, hwR₂₂]
  let mS : W ⟶ S := wS₂ + (x₁ ≫ δS - wS₁)
  have hmS₁ : mS ≫ s₁ = x₂ := by
    simp [mS, Preadditive.add_comp, Preadditive.sub_comp, Category.assoc,
      hδS₁, hwS₂₁, hwS₁₁]
  have hmS₂ : mS ≫ s₂ = z := by
    simp only [mS, z, Preadditive.add_comp, Preadditive.sub_comp, Category.assoc,
      hδS₂, Category.comp_id, hwS₂₂, hwS₁₂]
    abel
  have hTx₂z : InternalRel t₁ t₂ x₂ z :=
    hsub ((internalRel_iff _ _ _ _).mpr ⟨mR, hmR₁, hmR₂⟩)
      ((internalRel_iff _ _ _ _).mpr ⟨mS, hmS₁, hmS₂⟩)
  let mT : W ⟶ T := wT₁ - y₁ ≫ δT + y₂ ≫ δT
  have hmT₁ : mT ≫ t₁ = z := by
    simp [mT, z, Preadditive.add_comp, Preadditive.sub_comp, Category.assoc,
      hδT₁, hwT₁₁]
  have hmT₂ : mT ≫ t₂ = y₂ := by
    simp [mT, Preadditive.add_comp, Preadditive.sub_comp, Category.assoc,
      hδT₂, hwT₁₂]
  exact internalRel_trans ht hTx₂z ((internalRel_iff _ _ _ _).mpr ⟨mT, hmT₁, hmT₂⟩)

/-- `AddCommGrpCat.{u}` has normal projections. -/
theorem addCommGrpCat_hasNormalProjections : HasNormalProjections AddCommGrpCat.{u} :=
  addCommGrpCat_isGummCategory.hasNormalProjections

/-- `AddCommGrpCat.{u}` has normal local projections. -/
theorem addCommGrpCat_hasNormalLocalProjections :
    HasNormalLocalProjections AddCommGrpCat.{u} :=
  addCommGrpCat_isGummCategory.hasNormalLocalProjections

/-- `AddCommGrpCat.{u}` has a subtractive theory of abelian objects. -/
theorem addCommGrpCat_hasSubtractiveAbelianTheory :
    HasSubtractiveAbelianTheory AddCommGrpCat.{u} :=
  addCommGrpCat_hasNormalProjections.hasSubtractiveAbelianTheory

/-- Every object of `AddCommGrpCat.{u}` is an abelian object. -/
theorem addCommGrpCat_isAbelianObject (A : AddCommGrpCat.{u}) : IsAbelianObject A := by
  rw [isAbelianObject_iff_exists_isSubtraction addCommGrpCat_hasSubtractiveAbelianTheory]
  let s : A ⊗ A ⟶ A := AddCommGrpCat.ofHom
    { toFun := fun p ↦ p.1 - p.2
      map_zero' := sub_zero 0
      map_add' := fun _ _ ↦ add_sub_add_comm _ _ _ _ }
  refine ⟨s, (isSubtraction_iff s).mpr ⟨?_, ?_⟩⟩
  · ext x
    have h1 : (lift (𝟙 A) (𝟙 A) ≫ fst A A) x = x :=
      ConcreteCategory.congr_hom (lift_fst (𝟙 A) (𝟙 A)) x
    have h2 : (lift (𝟙 A) (𝟙 A) ≫ snd A A) x = x :=
      ConcreteCategory.congr_hom (lift_snd (𝟙 A) (𝟙 A)) x
    have hfst : ∀ p : A × A, (fst A A : A ⊗ A ⟶ A) p = p.1 := fun _ ↦ rfl
    have hsnd : ∀ p : A × A, (snd A A : A ⊗ A ⟶ A) p = p.2 := fun _ ↦ rfl
    have hp : lift (𝟙 A) (𝟙 A) x = (x, x) :=
      _root_.Prod.ext ((hfst _).symm.trans h1) ((hsnd _).symm.trans h2)
    change s (lift (𝟙 A) (𝟙 A) x) = 0
    rw [hp]
    exact sub_self x
  · ext x
    have h1 : (lift (𝟙 A) (0 : A ⟶ A) ≫ fst A A) x = x :=
      ConcreteCategory.congr_hom (lift_fst (𝟙 A) (0 : A ⟶ A)) x
    have h2 : (lift (𝟙 A) (0 : A ⟶ A) ≫ snd A A) x = 0 :=
      ConcreteCategory.congr_hom (lift_snd (𝟙 A) (0 : A ⟶ A)) x
    have hfst : ∀ p : A × A, (fst A A : A ⊗ A ⟶ A) p = p.1 := fun _ ↦ rfl
    have hsnd : ∀ p : A × A, (snd A A : A ⊗ A ⟶ A) p = p.2 := fun _ ↦ rfl
    have hp : lift (𝟙 A) (0 : A ⟶ A) x = (x, 0) :=
      _root_.Prod.ext ((hfst _).symm.trans h1) ((hsnd _).symm.trans h2)
    change s (lift (𝟙 A) (0 : A ⟶ A) x) = x
    rw [hp]
    exact sub_zero x

/-- Positive non-vacuity witness: the nontrivial group `ULift ℤ` is an abelian object in
`AddCommGrpCat.{u}`. -/
theorem int_isAbelianObject_addCommGrpCat :
    IsAbelianObject (AddCommGrpCat.of (ULift.{u} ℤ)) :=
  addCommGrpCat_isAbelianObject _

end AddCommGrpCatWitnesses

section GrpCatWitnesses

/-- The non-abelian category `GrpCat.{u}` of all groups satisfies Gumm's shifting lemma. -/
theorem grpCat_isGummCategory : IsGummCategory GrpCat.{u} := by
  rw [isGummCategory_iff]
  intro R S T X W r₁ r₂ s₁ s₂ t₁ t₂ hr hs ht hsub x₁ x₂ y₁ y₂ hx₁₂ hy₁₂ hSxy₁ hTxy₁ hSxy₂
  rw [internalRel_iff] at hx₁₂ hy₁₂ hSxy₁ hTxy₁ hSxy₂
  obtain ⟨wR₁, hwR₁₁, hwR₁₂⟩ := hx₁₂
  obtain ⟨wR₂, hwR₂₁, hwR₂₂⟩ := hy₁₂
  obtain ⟨wS₁, hwS₁₁, hwS₁₂⟩ := hSxy₁
  obtain ⟨wT₁, hwT₁₁, hwT₁₂⟩ := hTxy₁
  obtain ⟨wS₂, hwS₂₁, hwS₂₂⟩ := hSxy₂
  let cR := GrpCat.internalEqRelCon hr
  let cS := GrpCat.internalEqRelCon hs
  let cT := GrpCat.internalEqRelCon ht
  have hT_elem : ∀ g : W, ∃ t : T, t₁ t = x₂ g ∧ t₂ t = y₂ g := by
    intro g
    let z : X := x₁ g * (y₁ g)⁻¹ * y₂ g
    have hcR_xz : cR (x₂ g) z := by
      have hx_r : cR (x₂ g) (x₁ g) :=
        cR.symm ⟨wR₁ g, ConcreteCategory.congr_hom hwR₁₁ g, ConcreteCategory.congr_hom hwR₁₂ g⟩
      have hy_r : cR (y₁ g) (y₂ g) :=
        ⟨wR₂ g, ConcreteCategory.congr_hom hwR₂₁ g, ConcreteCategory.congr_hom hwR₂₂ g⟩
      have hinv_r : cR 1 ((y₁ g)⁻¹ * y₂ g) := by
        simpa [inv_mul_cancel] using cR.mul (cR.refl (y₁ g)⁻¹) hy_r
      simpa [z, mul_one, mul_assoc] using cR.mul hx_r hinv_r
    have hcS_xz : cS (x₂ g) z := by
      have hx₁₂_s : cS (x₂ g) (y₂ g) :=
        ⟨wS₂ g, ConcreteCategory.congr_hom hwS₂₁ g, ConcreteCategory.congr_hom hwS₂₂ g⟩
      have hxy₁_s : cS (x₁ g) (y₁ g) :=
        ⟨wS₁ g, ConcreteCategory.congr_hom hwS₁₁ g, ConcreteCategory.congr_hom hwS₁₂ g⟩
      have hzy₂_s : cS z (y₂ g) := by
        have h1 : cS (x₁ g * (y₁ g)⁻¹) 1 := by
          simpa [mul_inv_cancel] using cS.mul hxy₁_s (cS.refl (y₁ g)⁻¹)
        simpa [z, one_mul] using cS.mul h1 (cS.refl (y₂ g))
      exact cS.trans hx₁₂_s (cS.symm hzy₂_s)
    obtain ⟨r₀, hr₀₁, hr₀₂⟩ := hcR_xz
    obtain ⟨s₀, hs₀₁, hs₀₂⟩ := hcS_xz
    have hR_el : InternalRel r₁ r₂ (GrpCat.elHom (x₂ g)) (GrpCat.elHom z) :=
      (internalRel_iff _ _ _ _).mpr
        ⟨GrpCat.elHom r₀, by rw [GrpCat.elHom_comp, hr₀₁], by rw [GrpCat.elHom_comp, hr₀₂]⟩
    have hS_el : InternalRel s₁ s₂ (GrpCat.elHom (x₂ g)) (GrpCat.elHom z) :=
      (internalRel_iff _ _ _ _).mpr
        ⟨GrpCat.elHom s₀, by rw [GrpCat.elHom_comp, hs₀₁], by rw [GrpCat.elHom_comp, hs₀₂]⟩
    obtain ⟨t₀, ht₀₁, ht₀₂⟩ := (internalRel_iff _ _ _ _).mp (hsub hR_el hS_el)
    let u₁ : ULift.{u} (Multiplicative ℤ) := ULift.up (Multiplicative.ofAdd (1 : ℤ))
    have hcT_xz : cT (x₂ g) z :=
      ⟨t₀ u₁,
        (ConcreteCategory.congr_hom ht₀₁ u₁).symm ▸ GrpCat.elHom_up_one (x₂ g),
        (ConcreteCategory.congr_hom ht₀₂ u₁).symm ▸ GrpCat.elHom_up_one z⟩
    have hcT_zy : cT z (y₂ g) := by
      have hxy₁_t : cT (x₁ g) (y₁ g) :=
        ⟨wT₁ g, ConcreteCategory.congr_hom hwT₁₁ g, ConcreteCategory.congr_hom hwT₁₂ g⟩
      have h1 : cT (x₁ g * (y₁ g)⁻¹) 1 := by
        simpa [mul_inv_cancel] using cT.mul hxy₁_t (cT.refl (y₁ g)⁻¹)
      simpa [z, one_mul] using cT.mul h1 (cT.refl (y₂ g))
    exact cT.trans hcT_xz hcT_zy
  have hinj : ∀ {a b : T}, t₁ a = t₁ b → t₂ a = t₂ b → a = b := fun h₁ h₂ ↦
    GrpCat.elHom_inj (ht.hom_ext
      (by rw [GrpCat.elHom_comp, GrpCat.elHom_comp, h₁])
      (by rw [GrpCat.elHom_comp, GrpCat.elHom_comp, h₂]))
  let zFun (g : W) : T := Classical.choose (hT_elem g)
  have hz₁ (g : W) : t₁ (zFun g) = x₂ g := (Classical.choose_spec (hT_elem g)).1
  have hz₂ (g : W) : t₂ (zFun g) = y₂ g := (Classical.choose_spec (hT_elem g)).2
  let w₂ : W ⟶ T := GrpCat.ofHom
    { toFun := zFun
      map_one' := hinj
        ((hz₁ 1).trans ((map_one x₂.hom).trans (map_one t₁.hom).symm))
        ((hz₂ 1).trans ((map_one y₂.hom).trans (map_one t₂.hom).symm))
      map_mul' := fun a b ↦ hinj
        ((hz₁ (a * b)).trans ((map_mul x₂.hom a b).trans (by rw [map_mul, hz₁, hz₁])))
        ((hz₂ (a * b)).trans ((map_mul y₂.hom a b).trans (by rw [map_mul, hz₂, hz₂]))) }
  exact (internalRel_iff _ _ _ _).mpr ⟨w₂, GrpCat.ext hz₁, GrpCat.ext hz₂⟩

/-- `GrpCat.{u}` has normal projections. -/
theorem grpCat_hasNormalProjections : HasNormalProjections GrpCat.{u} :=
  grpCat_isGummCategory.hasNormalProjections

/-- `GrpCat.{u}` has normal local projections. -/
theorem grpCat_hasNormalLocalProjections : HasNormalLocalProjections GrpCat.{u} :=
  grpCat_isGummCategory.hasNormalLocalProjections

/-- `GrpCat.{u}` has a subtractive theory of abelian objects. -/
theorem grpCat_hasSubtractiveAbelianTheory : HasSubtractiveAbelianTheory GrpCat.{u} :=
  grpCat_hasNormalProjections.hasSubtractiveAbelianTheory

/-- Every commutative group defines an abelian object in `GrpCat.{u}`. -/
theorem commGroup_isAbelianObject_grpCat (G : Type u) [CommGroup G] :
    IsAbelianObject (GrpCat.of G) := by
  rw [isAbelianObject_iff_exists_isSubtraction grpCat_hasSubtractiveAbelianTheory]
  let X := GrpCat.of G
  let s : X ⊗ X ⟶ X := GrpCat.ofHom
    { toFun := fun p ↦ p.1 * p.2⁻¹
      map_one' := by simp
      map_mul' := fun _ _ ↦ by
        rw [Prod.fst_mul, Prod.snd_mul, mul_inv, mul_mul_mul_comm] }
  refine ⟨s, (isSubtraction_iff s).mpr ⟨?_, ?_⟩⟩
  · ext x
    have h1 : (lift (𝟙 X) (𝟙 X) ≫ fst X X) x = x :=
      ConcreteCategory.congr_hom (lift_fst (𝟙 X) (𝟙 X)) x
    have h2 : (lift (𝟙 X) (𝟙 X) ≫ snd X X) x = x :=
      ConcreteCategory.congr_hom (lift_snd (𝟙 X) (𝟙 X)) x
    have hfst : ∀ p : G × G, (fst X X : X ⊗ X ⟶ X) p = p.1 := fun _ ↦ rfl
    have hsnd : ∀ p : G × G, (snd X X : X ⊗ X ⟶ X) p = p.2 := fun _ ↦ rfl
    have hp : lift (𝟙 X) (𝟙 X) x = (x, x) :=
      _root_.Prod.ext ((hfst _).symm.trans h1) ((hsnd _).symm.trans h2)
    change s (lift (𝟙 X) (𝟙 X) x) = 1
    rw [hp]
    exact mul_inv_cancel x
  · ext x
    have h1 : (lift (𝟙 X) (0 : X ⟶ X) ≫ fst X X) x = x :=
      ConcreteCategory.congr_hom (lift_fst (𝟙 X) (0 : X ⟶ X)) x
    have h2 : (lift (𝟙 X) (0 : X ⟶ X) ≫ snd X X) x = 1 :=
      ConcreteCategory.congr_hom (lift_snd (𝟙 X) (0 : X ⟶ X)) x
    have hfst : ∀ p : G × G, (fst X X : X ⊗ X ⟶ X) p = p.1 := fun _ ↦ rfl
    have hsnd : ∀ p : G × G, (snd X X : X ⊗ X ⟶ X) p = p.2 := fun _ ↦ rfl
    have hp : lift (𝟙 X) (0 : X ⟶ X) x = (x, 1) :=
      _root_.Prod.ext ((hfst _).symm.trans h1) ((hsnd _).symm.trans h2)
    change s (lift (𝟙 X) (0 : X ⟶ X) x) = x
    rw [hp]
    change x * (1 : G)⁻¹ = x
    simp

/-- Positive non-vacuity witness: the nontrivial group `ULift (Multiplicative ℤ)` is an abelian
object in `GrpCat.{u}`. -/
theorem int_isAbelianObject_grpCat :
    IsAbelianObject (GrpCat.of (ULift.{u} (Multiplicative ℤ))) :=
  commGroup_isAbelianObject_grpCat _

/-- Negative non-tautology witness inside `GrpCat.{u}`: the non-abelian symmetric group
`ULift (Equiv.Perm (Fin 3))` is not an abelian object in `GrpCat.{u}`. -/
theorem perm3_not_isAbelianObject_grpCat :
    ¬ IsAbelianObject (GrpCat.of (ULift.{u} (Equiv.Perm (Fin 3)))) := by
  intro h
  rw [isAbelianObject_iff_of_braided] at h
  obtain ⟨G, _⟩ := h
  let X := GrpCat.of (ULift.{u} (Equiv.Perm (Fin 3)))
  let _ : AddGrpObj X := G
  let u₁ : ULift.{u} (Multiplicative ℤ) := ULift.up (Multiplicative.ofAdd (1 : ℤ))
  have hcomm : ∀ x y : ULift.{u} (Equiv.Perm (Fin 3)), x * y = y * x := by
    intro x y
    let a : ↥(X ⊗ X) := (lift (GrpCat.elHom x) (0 : _ ⟶ X)) u₁
    let b : ↥(X ⊗ X) := (lift (0 : _ ⟶ X) (GrpCat.elHom y)) u₁
    have ha1 : fst X X a = x := by
      dsimp [a]
      rw [← GrpCat.comp_apply, lift_fst, GrpCat.elHom_up_one]
    have ha2 : snd X X a = 1 := by
      dsimp [a]
      rw [← GrpCat.comp_apply, lift_snd]
      simp [GrpCat.zero_hom]
    have hb1 : fst X X b = 1 := by
      dsimp [b]
      rw [← GrpCat.comp_apply, lift_fst]
      simp [GrpCat.zero_hom]
    have hb2 : snd X X b = y := by
      dsimp [b]
      rw [← GrpCat.comp_apply, lift_snd, GrpCat.elHom_up_one]
    have hmul_ab : a * b = b * a := GrpCat.elHom_inj (CartesianMonoidalCategory.hom_ext _ _
      (by rw [GrpCat.elHom_comp, GrpCat.elHom_comp, map_mul, map_mul, ha1, hb1, mul_one, one_mul])
      (by rw [GrpCat.elHom_comp, GrpCat.elHom_comp, map_mul, map_mul, ha2, hb2, one_mul, mul_one]))
    have hGa : G.add a = x := by
      have h0 : lift (GrpCat.elHom x) (0 : _ ⟶ X) ≫ G.add = GrpCat.elHom x := by
        rw [← Limits.comp_zero (f := toUnit _), ← addMonObj_zero_eq_zero X,
          AddMonObj.lift_comp_zero_right]
      dsimp [a]
      rw [← GrpCat.comp_apply, h0, GrpCat.elHom_up_one]
    have hGb : G.add b = y := by
      have h0 : lift (0 : _ ⟶ X) (GrpCat.elHom y) ≫ G.add = GrpCat.elHom y := by
        rw [← Limits.comp_zero (f := toUnit _), ← addMonObj_zero_eq_zero X,
          AddMonObj.lift_comp_zero_left]
      dsimp [b]
      rw [← GrpCat.comp_apply, h0, GrpCat.elHom_up_one]
    calc x * y = G.add a * G.add b := by rw [hGa, hGb]
      _ = G.add (a * b) := (map_mul G.add.hom a b).symm
      _ = G.add (b * a) := by rw [hmul_ab]
      _ = G.add b * G.add a := map_mul G.add.hom b a
      _ = y * x := by rw [hGa, hGb]
  have heq : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 0 =
      (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 0 :=
    congrArg (fun σ ↦ σ.down 0)
      (hcomm (ULift.up (Equiv.swap (0 : Fin 3) 1)) (ULift.up (Equiv.swap (1 : Fin 3) 2)))
  have h12_0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hL : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) (0 : Fin 3) = 1 := by
    rw [Equiv.Perm.mul_apply, h12_0, Equiv.swap_apply_left]
  have hR : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) (0 : Fin 3) = 2 := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_left]
  rw [hL, hR] at heq
  exact absurd heq (by decide)

end GrpCatWitnesses

section PointedWitnesses

attribute [local instance] CategoryTheory.pointedHasZeroMorphisms

/-- Negative non-tautology witness: the pointed category `Pointed.{u}` does not have normal
projections. -/
theorem pointed_not_hasNormalProjections : ¬ HasNormalProjections Pointed.{u} := by
  intro hnp
  let B : Pointed.{u} := Pointed.of (ULift.up.{u} false)
  let P : Pointed.{u} := Pointed.of (ULift.up.{u} false, ULift.up.{u} false)
  let π₁ : P ⟶ B := ⟨_root_.Prod.fst, rfl⟩
  let π₂ : P ⟶ B := ⟨_root_.Prod.snd, rfl⟩
  let pCone : BinaryFan B B := BinaryFan.mk π₁ π₂
  let pLim : IsLimit pCone :=
    BinaryFan.IsLimit.mk pCone
      (fun l r ↦ ⟨fun u ↦ (l.toFun u, r.toFun u),
        _root_.Prod.ext l.map_point r.map_point⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun l r m hm₁ hm₂ ↦ Pointed.Hom.ext (funext fun u ↦
        _root_.Prod.ext
          (congr_fun (congr_arg Pointed.Hom.toFun hm₁) u)
          (congr_fun (congr_arg Pointed.Hom.toFun hm₂) u)))
  let e : (B ⨯ B) ≅ P := (limit.isLimit (pair B B)).conePointUniqueUpToIso pLim
  have he_fst : e.hom ≫ π₁ = prod.fst :=
    (limit.isLimit (pair B B)).conePointUniqueUpToIso_hom_comp pLim ⟨WalkingPair.left⟩
  have he_snd : e.hom ≫ π₂ = prod.snd :=
    (limit.isLimit (pair B B)).conePointUniqueUpToIso_hom_comp pLim ⟨WalkingPair.right⟩
  have hlift_e : ∀ {U : Pointed.{u}} (a b : U ⟶ B) (u : U),
      (prod.lift a b ≫ e.hom).toFun u = (a.toFun u, b.toFun u) := by
    intro U a b u
    have hcomp₁ : (prod.lift a b ≫ e.hom) ≫ π₁ = a := by
      rw [Category.assoc, he_fst, prod.lift_fst]
    have hcomp₂ : (prod.lift a b ≫ e.hom) ≫ π₂ = b := by
      rw [Category.assoc, he_snd, prod.lift_snd]
    exact _root_.Prod.ext
      (congr_fun (congr_arg Pointed.Hom.toFun hcomp₁) u)
      (congr_fun (congr_arg Pointed.Hom.toFun hcomp₂) u)
  have hzero_apply : ∀ (x : B), (0 : B ⟶ B).toFun x = ULift.up false := fun _ ↦ rfl
  let m : P ⟶ B := ⟨fun xy ↦ ULift.up (xy.1.down && xy.2.down), rfl⟩
  let f : B ⨯ B ⟶ B := e.hom ≫ m
  have hf0 : prod.lift (𝟙 B) (0 : B ⟶ B) ≫ f = 0 := by
    apply Pointed.Hom.ext
    funext x
    have h1 := hlift_e (𝟙 B) (0 : B ⟶ B) x
    change m.toFun ((prod.lift (𝟙 B) (0 : B ⟶ B) ≫ e.hom).toFun x) = ULift.up false
    rw [h1]
    change ULift.up ((Pointed.Hom.toFun (𝟙 B) x).down && ((0 : B ⟶ B).toFun x).down) =
      ULift.up false
    rw [hzero_apply]
    simp
  have hc := (hasNormalProjections_iff_diag.mp hnp) f hf0
  have hL : (prod.lift (𝟙 B) (𝟙 B) ≫ f).toFun (ULift.up true) = ULift.up true := by
    have h1 := hlift_e (𝟙 B) (𝟙 B) (ULift.up true)
    change m.toFun ((prod.lift (𝟙 B) (𝟙 B) ≫ e.hom).toFun (ULift.up true)) = ULift.up true
    rw [h1]
    rfl
  have hR : (prod.lift (0 : B ⟶ B) (𝟙 B) ≫ f).toFun (ULift.up true) = ULift.up false := by
    have h1 := hlift_e (0 : B ⟶ B) (𝟙 B) (ULift.up true)
    change m.toFun ((prod.lift (0 : B ⟶ B) (𝟙 B) ≫ e.hom).toFun (ULift.up true)) = ULift.up false
    rw [h1]
    change ULift.up (((0 : B ⟶ B).toFun (ULift.up true)).down && true) = ULift.up false
    rw [hzero_apply]
    rfl
  have hcongr := congr_fun (congr_arg Pointed.Hom.toFun hc) (ULift.up true)
  rw [hL, hR] at hcongr
  exact Bool.noConfusion (congrArg ULift.down hcongr)

/-- Negative non-tautology witness: `Pointed.{u}` is not centralic. -/
theorem pointed_not_isCentralic : ¬ IsCentralic Pointed.{u} :=
  fun h ↦ pointed_not_hasNormalProjections h.hasNormalProjections

/-- Negative non-tautology witness: `Pointed.{u}` is not congruence hyperextensible. -/
theorem pointed_not_isCongruenceHyperextensible :
    ¬ IsCongruenceHyperextensible Pointed.{u} :=
  fun h ↦ pointed_not_hasNormalProjections h.hasNormalProjections

/-- Negative non-tautology witness: `Pointed.{u}` does not satisfy Gumm's shifting lemma. -/
theorem pointed_not_isGummCategory : ¬ IsGummCategory Pointed.{u} :=
  fun h ↦ pointed_not_isCongruenceHyperextensible h.isCongruenceHyperextensible

end PointedWitnesses

section ErrataCounterexample

/-- Concrete counterexample in `AddCommGrpCat.{u}` showing that the zero-composite hypothesis
`f₂ ≫ g₂ = 0` cannot be omitted in the general split-epimorphism diagram cokernel lemma (see
`README.md#formalization-notes`). -/
theorem remark13_counterexample_in_addCommGrpCat :
    ∃ (X₁ Y₁ Z₁ X₂ Y₂ Z₂ : AddCommGrpCat.{u})
      (f₁ : X₁ ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂)
      (p : X₁ ⟶ X₂) (r : Y₁ ⟶ Y₂) (s : Y₂ ⟶ Y₁) (i : Z₂ ⟶ Z₁)
      (w₁ : f₁ ≫ g₁ = 0),
      f₁ ≫ r = p ≫ f₂ ∧
      s ≫ g₁ = g₂ ≫ i ∧
      s ≫ r = 𝟙 Y₂ ∧
      Nonempty (IsColimit (CokernelCofork.ofπ g₁ w₁)) ∧
      Epi g₂ ∧
      Epi p ∧
      f₂ ≫ g₂ ≠ 0 ∧
      ¬ ∃ w₂ : f₂ ≫ g₂ = 0, Nonempty (IsColimit (CokernelCofork.ofπ g₂ w₂)) := by
  let A : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
  let Z : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} PUnit)
  have hZ : IsZero Z := AddCommGrpCat.isZero_of_subsingleton Z
  refine ⟨A, A, Z, A, A, A, 𝟙 A, 0, 𝟙 A, 𝟙 A, 𝟙 A, 𝟙 A, 𝟙 A, 0,
    by simp, by simp, by simp, by simp, ⟨?_⟩, inferInstance, inferInstance, ?_, ?_⟩
  · refine CokernelCofork.IsColimit.ofπ (0 : A ⟶ Z) (by simp)
      (fun {T} h _ ↦ 0)
      (fun {T} h hh ↦ by
        rw [Category.id_comp] at hh
        rw [hh, Limits.comp_zero])
      (fun {T} h _ m _ ↦ hZ.eq_of_src m 0)
  · intro h
    have h1 := ConcreteCategory.congr_hom h (ULift.up (1 : ℤ))
    have h0 : (0 : A ⟶ A) (ULift.up (1 : ℤ)) = ULift.up (0 : ℤ) := rfl
    have hid : (𝟙 A ≫ 𝟙 A : A ⟶ A) (ULift.up (1 : ℤ)) = ULift.up (1 : ℤ) := rfl
    rw [hid, h0] at h1
    exact one_ne_zero (congrArg ULift.down h1)
  · rintro ⟨w₂, _⟩
    have h1 := ConcreteCategory.congr_hom w₂ (ULift.up (1 : ℤ))
    have h0 : (0 : A ⟶ A) (ULift.up (1 : ℤ)) = ULift.up (0 : ℤ) := rfl
    have hid : (𝟙 A ≫ 𝟙 A : A ⟶ A) (ULift.up (1 : ℤ)) = ULift.up (1 : ℤ) := rfl
    rw [hid, h0] at h1
    exact one_ne_zero (congrArg ULift.down h1)

end ErrataCounterexample

end Papers.arxiv_2502_20474
