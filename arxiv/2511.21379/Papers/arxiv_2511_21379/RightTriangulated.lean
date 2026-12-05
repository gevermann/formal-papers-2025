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

public import PaperLib.CategoryTheory.Triangulated.RightTriangulated
public import Papers.arxiv_2511_21379.MappingCone

import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Right Triangulated Structure on the Homotopy Category of `n`-Fold Matrix Factorizations

This module formalizes sixtuples (right triangles), canonical mapping-cone sixtuples
$X \xrightarrow{[f]} Y \xrightarrow{[i_f]} C_f \xrightarrow{[\pi_f]} \Sigma X$, homotopy invariance,
and the right triangulated category structure on $\mathrm{HFact}_{n}(\mathcal{A}, T, \omega)$ for
even $n \ge 2$ under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2511.21379».NFoldFactorization.Sixtuple`, `isIso_sixtuple_hom_iff`: sixtuples and
  componentwise isomorphism characterization.
- `Papers.«arxiv-2511.21379».NFoldFactorization.standardConeRightTriangle`,
  `coneDistinguishedRightTriangles`, `standardConeRightTriangleHomOfHomotopy`,
  `standardConeRightTriangleIsoOfHomotopy`, `nonempty_iso_standardConeRightTriangle_of_isHomotopic`:
  canonical mapping-cone sixtuples, the distinguished class $\nabla$, and homotopy invariance.
- `Papers.«arxiv-2511.21379».NFoldFactorization.rotateAlpha`, `rotateBeta`,
  `homotopyIdRotateBetaAlpha`, `homotopyConeInrRotateAlpha`, `standardConeRightTriangleRotateIso`,
  `rotate_coneDistinguishedRightTriangles`, `complete_coneDistinguished_morphism`: explicit matrix
  morphisms and homotopies for (RTR2) and morphism completion (RTR3).
- `Papers.«arxiv-2511.21379».NFoldFactorization.octAlpha`, `octBeta`, `octSigma`, `octTau`,
  `homotopyIdOctTauSigma`, `homotopyConeInrOctSigma`, `standardOctahedron`,
  `octahedron_coneDistinguishedRightTriangles`: $4 \times 4$ cone-of-cone matrices and homotopies
  for the octahedral axiom (RTR4).
- `Papers.«arxiv-2511.21379».NFoldFactorization.instRightTriangulatedNFoldHomotopyCategory`,
  `exists_remark36_printed_matrix_not_isIso`,
  `exists_nontrivial_rightTriangulated_not_isEquivalence`: right triangulated structure, Remark
  3.6(2) matrix counterexample, and intended-domain non-equivalence witness.

## Source correspondence
Section 3 (`arXiv:2511.21379v1`, `ZZ1126.tex`, lines 729--1410): Definition 3.5 (`Sixtuple`,
`standardConeRightTriangle`), Remark 3.6(1)--(2) (`isIso_sixtuple_hom_iff`,
`standardConeRightTriangleIsoOfHomotopy`, `exists_remark36_printed_matrix_not_isIso`), and
Theorem 3.7 `\label{the3.8}` (`instRightTriangulatedNFoldHomotopyCategory`).

## Formalization notes
In Remark 3.6(2) (`arXiv:2511.21379v1`, `ZZ1126.tex`, lines 783--799), the $2 \times 2$ block
matrices for $\lambda : C_{f_1} \to C_{f_2}$ and $\lambda^{-1}$ induced by a homotopy $s$ are
printed with bottom-right entry $0$ ($\begin{bmatrix} 1 & 0 \\ \pm s^j & 0 \end{bmatrix}$), which
annihilates non-contractible $Y$ summands (`exists_remark36_printed_matrix_not_isIso`). With
bottom-right entry $1$, $\lambda$ and $\lambda^{-1}$ define mutually inverse isomorphisms
(`mappingConeIsoOfHomotopy`, `standardConeRightTriangleIsoOfHomotopy`).
-/

@[expose] public section
universe v u

namespace Papers.arxiv_2511_21379
open CategoryTheory Limits
open scoped ZeroObject

namespace NFoldFactorization

/-! ### Sixtuples in the homotopy category -/

section Sixtuples
variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- A sixtuple `(X, Y, Z, [f], [g], [h])` in `NFoldHomotopyCategory T ω n` relative to the
suspension functor `homotopySuspensionFunctor T ω n hω hn` for even `n`. -/
abbrev Sixtuple (T : A ⥤ A) [T.Additive] (ω : 𝟭 A ⟶ T) (n : ℕ) [NeZero n]
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n) : Type (max u v) :=
  RightTriangle (NFoldHomotopyCategory T ω n) (homotopySuspensionFunctor T ω n hω hn)

/-- A morphism between two sixtuples in `NFoldHomotopyCategory T ω n` is an isomorphism if and
only if each of its three vertical component morphisms is an isomorphism. -/
theorem isIso_sixtuple_hom_iff {T : A ⥤ A} [T.Additive] {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {Δ₁ Δ₂ : Sixtuple T ω n hω hn} (φ : Δ₁ ⟶ Δ₂) :
    IsIso φ ↔ IsIso φ.hom₁ ∧ IsIso φ.hom₂ ∧ IsIso φ.hom₃ :=
  RightTriangle.isIso_iff φ
end Sixtuples

/-! ### Standard mapping-cone right triangles and homotopy invariance -/

section StandardConeTriangles
variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]
  {T : A ⥤ A} [T.Additive] {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]

/-- The canonical mapping-cone right triangle `X ⟶ Y ⟶ mappingCone f ⟶ ΣX` in
`NFoldHomotopyCategory T ω n` associated to `f : X ⟶ Y` in `NFoldFactorization T ω n`. -/
@[implicit_reducible]
noncomputable def standardConeRightTriangle (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    RightTriangle (NFoldHomotopyCategory T ω n) (homotopySuspensionFunctor T ω n hω hn) :=
  RightTriangle.mk ((homotopyQuotientFunctor T ω n).map f)
    ((homotopyQuotientFunctor T ω n).map (coneInr hω hn f))
    ((homotopyQuotientFunctor T ω n).map (coneFst hω hn f) ≫
      eqToHom (homotopySuspensionFunctor_obj hω hn X).symm)

@[simp] theorem standardConeRightTriangle_obj₁ (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    (standardConeRightTriangle hω hn f).obj₁ = (homotopyQuotientFunctor T ω n).obj X := rfl
@[simp] theorem standardConeRightTriangle_obj₂ (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    (standardConeRightTriangle hω hn f).obj₂ = (homotopyQuotientFunctor T ω n).obj Y := rfl
@[simp] theorem standardConeRightTriangle_obj₃ (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    (standardConeRightTriangle hω hn f).obj₃ =
      (homotopyQuotientFunctor T ω n).obj (mappingCone hω hn f) := rfl
@[simp] theorem standardConeRightTriangle_mor₁ (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    (standardConeRightTriangle hω hn f).mor₁ = (homotopyQuotientFunctor T ω n).map f := rfl
@[simp] theorem standardConeRightTriangle_mor₂ (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    (standardConeRightTriangle hω hn f).mor₂ =
      (homotopyQuotientFunctor T ω n).map (coneInr hω hn f) := rfl
@[simp] theorem standardConeRightTriangle_mor₃ (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    (standardConeRightTriangle hω hn f).mor₃ =
      (homotopyQuotientFunctor T ω n).map (coneFst hω hn f) ≫
        eqToHom (homotopySuspensionFunctor_obj hω hn X).symm := rfl
end StandardConeTriangles

section ConeDistinguishedClass
variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]
/-- The class `∇` of right triangles in `NFoldHomotopyCategory T ω n` isomorphic to
`standardConeRightTriangle hω hn f` for some morphism `f` in `NFoldFactorization T ω n`. -/
def coneDistinguishedRightTriangles (T : A ⥤ A) [T.Additive] (ω : 𝟭 A ⟶ T) (n : ℕ) [NeZero n]
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n) :
    Set (RightTriangle (NFoldHomotopyCategory T ω n) (homotopySuspensionFunctor T ω n hω hn)) :=
  { Δ | ∃ (X Y : NFoldFactorization T ω n) (f : X ⟶ Y),
    Nonempty (Δ ≅ standardConeRightTriangle hω hn f) }
end ConeDistinguishedClass

section StandardConeTriangles
variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]
  {T : A ⥤ A} [T.Additive] {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]
@[simp, grind =] theorem mem_coneDistinguishedRightTriangles_iff
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    (Δ : RightTriangle (NFoldHomotopyCategory T ω n) (homotopySuspensionFunctor T ω n hω hn)) :
    Δ ∈ coneDistinguishedRightTriangles T ω n hω hn ↔
      ∃ (X Y : NFoldFactorization T ω n) (f : X ⟶ Y),
        Nonempty (Δ ≅ standardConeRightTriangle hω hn f) := Iff.rfl

/-- Every canonical mapping-cone right triangle belongs to `coneDistinguishedRightTriangles`. -/
theorem standardConeRightTriangle_mem (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    standardConeRightTriangle hω hn f ∈ coneDistinguishedRightTriangles T ω n hω hn :=
  ⟨X, Y, f, ⟨Iso.refl _⟩⟩
/-- Closure of `coneDistinguishedRightTriangles` under isomorphism of right triangles. -/
theorem isomorphic_coneDistinguishedRightTriangles
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    (Δ₁ : RightTriangle (NFoldHomotopyCategory T ω n) (homotopySuspensionFunctor T ω n hω hn))
    (hΔ₁ : Δ₁ ∈ coneDistinguishedRightTriangles T ω n hω hn)
    (Δ₂ : RightTriangle (NFoldHomotopyCategory T ω n) (homotopySuspensionFunctor T ω n hω hn))
    (e : Δ₂ ≅ Δ₁) : Δ₂ ∈ coneDistinguishedRightTriangles T ω n hω hn := by
  rcases hΔ₁ with ⟨X, Y, f, ⟨e₀⟩⟩; exact ⟨X, Y, f, ⟨e ≪≫ e₀⟩⟩

/-- Every morphism in `NFoldHomotopyCategory T ω n` completes to a right triangle in
`coneDistinguishedRightTriangles`. -/
theorem cocone_coneDistinguishedRightTriangles
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {U V : NFoldHomotopyCategory T ω n} (u : U ⟶ V) :
    ∃ (Z : NFoldHomotopyCategory T ω n) (g : V ⟶ Z)
      (h : Z ⟶ (homotopySuspensionFunctor T ω n hω hn).obj U),
      RightTriangle.mk u g h ∈ coneDistinguishedRightTriangles T ω n hω hn := by
  obtain ⟨X⟩ := U; obtain ⟨Y⟩ := V
  obtain ⟨f, rfl⟩ := (homotopyQuotientFunctor T ω n).map_surjective u
  exact ⟨_, _, _, standardConeRightTriangle_mem hω hn f⟩

/-- A homotopy `h : Homotopy (f₁ ≫ β) (α ≫ f₂)` induces a morphism of canonical mapping-cone
right triangles `standardConeRightTriangle hω hn f₁ ⟶ standardConeRightTriangle hω hn f₂` via
`mappingConeMapOfHomotopy`. -/
noncomputable def standardConeRightTriangleHomOfHomotopy
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X₁ Y₁ X₂ Y₂ : NFoldFactorization T ω n} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (α : X₁ ⟶ X₂) (β : Y₁ ⟶ Y₂) (h : Homotopy (f₁ ≫ β) (α ≫ f₂)) :
    standardConeRightTriangle hω hn f₁ ⟶ standardConeRightTriangle hω hn f₂ where
  hom₁ := (homotopyQuotientFunctor T ω n).map α
  hom₂ := (homotopyQuotientFunctor T ω n).map β
  hom₃ := (homotopyQuotientFunctor T ω n).map (mappingConeMapOfHomotopy hω hn α β h)
  comm₁ := by
    rw [standardConeRightTriangle_mor₁, standardConeRightTriangle_mor₁,
      ← (homotopyQuotientFunctor T ω n).map_comp, ← (homotopyQuotientFunctor T ω n).map_comp,
      homotopyQuotientFunctor_map_eq_iff]; exact ⟨h⟩
  comm₂ := by
    rw [standardConeRightTriangle_mor₂, standardConeRightTriangle_mor₂,
      ← (homotopyQuotientFunctor T ω n).map_comp, ← (homotopyQuotientFunctor T ω n).map_comp,
      coneInr_comp_mappingConeMapOfHomotopy]
  comm₃ := by
    rw [standardConeRightTriangle_mor₃, standardConeRightTriangle_mor₃, Category.assoc,
      homotopySuspensionFunctor_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← Category.assoc, ← Category.assoc, ← (homotopyQuotientFunctor T ω n).map_comp,
      ← (homotopyQuotientFunctor T ω n).map_comp, mappingConeMapOfHomotopy_comp_coneFst]

@[simp] theorem standardConeRightTriangleHomOfHomotopy_hom₁
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X₁ Y₁ X₂ Y₂ : NFoldFactorization T ω n} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (α : X₁ ⟶ X₂) (β : Y₁ ⟶ Y₂) (h : Homotopy (f₁ ≫ β) (α ≫ f₂)) :
    (standardConeRightTriangleHomOfHomotopy hω hn α β h).hom₁ =
      (homotopyQuotientFunctor T ω n).map α := rfl
@[simp] theorem standardConeRightTriangleHomOfHomotopy_hom₂
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X₁ Y₁ X₂ Y₂ : NFoldFactorization T ω n} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (α : X₁ ⟶ X₂) (β : Y₁ ⟶ Y₂) (h : Homotopy (f₁ ≫ β) (α ≫ f₂)) :
    (standardConeRightTriangleHomOfHomotopy hω hn α β h).hom₂ =
      (homotopyQuotientFunctor T ω n).map β := rfl
@[simp] theorem standardConeRightTriangleHomOfHomotopy_hom₃
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X₁ Y₁ X₂ Y₂ : NFoldFactorization T ω n} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (α : X₁ ⟶ X₂) (β : Y₁ ⟶ Y₂) (h : Homotopy (f₁ ≫ β) (α ≫ f₂)) :
    (standardConeRightTriangleHomOfHomotopy hω hn α β h).hom₃ =
      (homotopyQuotientFunctor T ω n).map (mappingConeMapOfHomotopy hω hn α β h) := rfl

/-- A homotopy `h : Homotopy f₁ f₂` between parallel morphisms induces an isomorphism of
canonical mapping-cone right triangles `standardConeRightTriangle hω hn f₁` and
`standardConeRightTriangle hω hn f₂` with identity morphisms on the first two vertices and
`mappingConeIsoOfHomotopy hω hn h` on the mapping cone. -/
noncomputable def standardConeRightTriangleIsoOfHomotopy
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} {f₁ f₂ : X ⟶ Y} (h : Homotopy f₁ f₂) :
    standardConeRightTriangle hω hn f₁ ≅ standardConeRightTriangle hω hn f₂ :=
  RightTriangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    ((homotopyQuotientFunctor T ω n).mapIso (mappingConeIsoOfHomotopy hω hn h))
    (by dsimp; rw [Category.comp_id, Category.id_comp, homotopyQuotientFunctor_map_eq_iff]
        exact ⟨h⟩)
    (by dsimp; rw [Category.id_comp, ← (homotopyQuotientFunctor T ω n).map_comp,
          coneInr_comp_mappingConeIsoOfHomotopy_hom])
    (by dsimp; rw [CategoryTheory.Functor.map_id, Category.comp_id, ← Category.assoc,
          ← (homotopyQuotientFunctor T ω n).map_comp, mappingConeIsoOfHomotopy_hom_comp_coneFst])

@[simp] theorem standardConeRightTriangleIsoOfHomotopy_hom_hom₁
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} {f₁ f₂ : X ⟶ Y} (h : Homotopy f₁ f₂) :
    (standardConeRightTriangleIsoOfHomotopy hω hn h).hom.hom₁ =
      𝟙 ((homotopyQuotientFunctor T ω n).obj X) := rfl
@[simp] theorem standardConeRightTriangleIsoOfHomotopy_hom_hom₂
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} {f₁ f₂ : X ⟶ Y} (h : Homotopy f₁ f₂) :
    (standardConeRightTriangleIsoOfHomotopy hω hn h).hom.hom₂ =
      𝟙 ((homotopyQuotientFunctor T ω n).obj Y) := rfl
@[simp] theorem standardConeRightTriangleIsoOfHomotopy_hom_hom₃
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} {f₁ f₂ : X ⟶ Y} (h : Homotopy f₁ f₂) :
    (standardConeRightTriangleIsoOfHomotopy hω hn h).hom.hom₃ =
      (homotopyQuotientFunctor T ω n).map (mappingConeIsoOfHomotopy hω hn h).hom := rfl
@[simp] theorem standardConeRightTriangleIsoOfHomotopy_inv_hom₃
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} {f₁ f₂ : X ⟶ Y} (h : Homotopy f₁ f₂) :
    (standardConeRightTriangleIsoOfHomotopy hω hn h).inv.hom₃ =
      (homotopyQuotientFunctor T ω n).map (mappingConeIsoOfHomotopy hω hn h).inv := rfl

/-- Homotopic morphisms induce isomorphic canonical mapping-cone right triangles in
`NFoldHomotopyCategory T ω n`. -/
theorem nonempty_iso_standardConeRightTriangle_of_isHomotopic
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} {f₁ f₂ : X ⟶ Y} (h : IsHomotopic f₁ f₂) :
    Nonempty (standardConeRightTriangle hω hn f₁ ≅ standardConeRightTriangle hω hn f₂) :=
  h.map (standardConeRightTriangleIsoOfHomotopy hω hn)

end StandardConeTriangles

/-! ### Biproduct, periodic evaluation, rotation (RTR2), and morphism completion (RTR3) -/

section BiprodHelpers
variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]
private lemma biprod_map_id (X Y : A) : biprod.map (𝟙 X) (𝟙 Y) = 𝟙 (X ⊞ Y) := by
  apply biprod.hom_ext' <;> simp
private lemma biprod_map_comp {X₁ Y₁ X₂ Y₂ X₃ Y₃ : A}
    (f₁ : X₁ ⟶ X₂) (g₁ : Y₁ ⟶ Y₂) (f₂ : X₂ ⟶ X₃) (g₂ : Y₂ ⟶ Y₃) :
    biprod.map f₁ g₁ ≫ biprod.map f₂ g₂ = biprod.map (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  apply biprod.hom_ext' <;> simp
private lemma biprod_lift_comp {P Q₁ Q₂ R : A} (u : P ⟶ Q₁) (v : P ⟶ Q₂) (g : Q₁ ⊞ Q₂ ⟶ R) :
    biprod.lift u v ≫ g = u ≫ (biprod.inl ≫ g) + v ≫ (biprod.inr ≫ g) := by
  rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, ← biprod.lift_eq]
private lemma inr_comp_block {P₁ P₂ Q₁ Q₂ : A} (a : P₁ ⟶ P₂) (c : P₁ ⟶ Q₂) (d : Q₁ ⟶ Q₂) :
    (biprod.inr : Q₁ ⟶ P₁ ⊞ Q₁) ≫ biprod.desc (biprod.lift a c) (biprod.lift 0 d) =
      d ≫ biprod.inr := by apply biprod.hom_ext <;> simp
private lemma block_comp_fst {P₁ P₂ Q₁ Q₂ : A} (a : P₁ ⟶ P₂) (c : P₁ ⟶ Q₂) (d : Q₁ ⟶ Q₂) :
    biprod.desc (biprod.lift a c) (biprod.lift 0 d) ≫ (biprod.fst : P₂ ⊞ Q₂ ⟶ P₂) =
      biprod.fst ≫ a := by apply biprod.hom_ext' <;> simp
private lemma diag_block_comp_desc {P₁ P₂ Q₁ Q₂ R : A}
    (a : P₁ ⟶ P₂) (d : Q₁ ⟶ Q₂) (u : P₂ ⟶ R) (v : Q₂ ⟶ R) :
    biprod.desc (biprod.lift a 0) (biprod.lift 0 d) ≫ biprod.desc u v =
      biprod.desc (a ≫ u) (d ≫ v) := by apply biprod.hom_ext' <;> simp
end BiprodHelpers

section EvalHelpers
variable {A : Type u} [Category.{v} A] {T : A ⥤ A} {n : ℕ} [NeZero n]
private lemma evalMap_congr_div_mod {P Q : Fin n → A} (u : ∀ j : Fin n, P j ⟶ Q j) (m q : ℕ)
    (j : Fin n) (hq : m / n = q)
    (hj : (⟨m % n, Nat.mod_lt m (Nat.pos_of_ne_zero (NeZero.ne n))⟩ : Fin n) = j) :
    evalMap T u m = eqToHom (by rw [evalObj_def, hq, hj]) ≫ (functorPow T q).map (u j) ≫
      eqToHom (by rw [evalObj_def, hq, hj]) := by
  subst hq; subst hj; change (functorPow T (m / n)).map _ = eqToHom rfl ≫ _ ≫ eqToHom rfl; simp

private lemma evalMap_succ_eq_functorPow_nextMap {P Q : Fin n → A}
    (u : ∀ j : Fin n, P j ⟶ Q j) (k : ℕ) :
    evalMap T u (k + 1) = eqToHom (evalObj_succ_eq_functorPow_nextObj T P k) ≫
      evalMap T (nextMap T u) k ≫ eqToHom (evalObj_succ_eq_functorPow_nextObj T Q k).symm := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  change evalMap T u (k + 1) = eqToHom (evalObj_succ_eq_functorPow_nextObj T P k) ≫
    (functorPow T (k / n)).map (nextMap T u ⟨k % n, Nat.mod_lt k hn0⟩) ≫
    eqToHom (evalObj_succ_eq_functorPow_nextObj T Q k).symm
  by_cases hlt : k % n + 1 < n
  · have hk1 : k + 1 = (k % n + 1) + n * (k / n) := by have := Nat.div_add_mod k n; omega
    have hdiv : (k + 1) / n = k / n := by
      rw [hk1, Nat.add_mul_div_left _ _ hn0, Nat.div_eq_of_lt hlt, Nat.zero_add]
    have hmod : (⟨(k + 1) % n, Nat.mod_lt (k + 1) hn0⟩ : Fin n) = ⟨k % n + 1, hlt⟩ :=
      Fin.ext (by dsimp; rw [hk1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt])
    rw [evalMap_congr_div_mod u (k + 1) (k / n) ⟨k % n + 1, hlt⟩ hdiv hmod, nextMap_of_lt T u hlt]
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
      eqToHom_trans]
  · have hmul : k + 1 = n * (k / n + 1) := by
      have := Nat.mod_lt k hn0; have := Nat.div_add_mod k n; rw [Nat.mul_add, Nat.mul_one]; omega
    have hdiv : (k + 1) / n = k / n + 1 := by rw [hmul, Nat.mul_div_cancel_left _ hn0]
    have hmod : (⟨(k + 1) % n, Nat.mod_lt (k + 1) hn0⟩ : Fin n) = 0 :=
      Fin.ext (by dsimp; rw [hmul, Nat.mul_mod_right])
    rw [evalMap_congr_div_mod u (k + 1) (k / n + 1) 0 hdiv hmod, nextMap_of_not_lt T u hlt]
    simp only [CategoryTheory.Functor.map_comp, functorPow_map_comm, eqToHom_map,
      functorPow_map_succ, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]; rfl
end EvalHelpers

section RotationAndCompletion
variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]
  {T : A ⥤ A} [T.Additive] {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]

omit [HasBinaryBiproducts A] in
private lemma evalMap_zero {P Q : Fin n → A} (k : ℕ) :
    evalMap T (fun j : Fin n ↦ (0 : P j ⟶ Q j)) k = 0 := (functorPow T (k / n)).map_zero _ _

private lemma hom_at_comp_iso_hom_snd (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (φ : Z ⟶ mappingCone hω hn f)
    (k : ℕ) : φ.at k ≫ (mappingConeEvalAtIso hω hn f k).hom ≫ biprod.snd =
      evalMap T (fun j ↦ φ.f j ≫ biprod.snd) k :=
  (congrArg (φ.at k ≫ ·) (mappingConeEvalAtIso_hom_snd hω hn f k)).trans
    ((functorPow T (k / n)).map_comp _ _).symm

private lemma inl_iso_inv_comp_hom_at (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (φ : mappingCone hω hn f ⟶ Z)
    (k : ℕ) : biprod.inl ≫ (mappingConeEvalAtIso hω hn f k).inv ≫ φ.at k =
      eqToHom (suspensionObj_evalAt_eq hω hn X k).symm ≫ evalMap T (fun j ↦ biprod.inl ≫ φ.f j) k :=
  (inl_mappingConeEvalAtIso_inv_assoc hω hn f k (φ.at k)).trans ((Category.assoc _ _ _).trans
    (congrArg (eqToHom (suspensionObj_evalAt_eq hω hn X k).symm ≫ ·)
      ((functorPow T (k / n)).map_comp _ _).symm))

private lemma inl_iso_inv_comp_hom_at_comp_iso_hom_snd
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X₁ Y₁ X₂ Y₂ : NFoldFactorization T ω n} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (φ : mappingCone hω hn f₁ ⟶ mappingCone hω hn f₂) (k : ℕ) :
    biprod.inl ≫ (mappingConeEvalAtIso hω hn f₁ k).inv ≫ φ.at k ≫
        (mappingConeEvalAtIso hω hn f₂ k).hom ≫ biprod.snd =
      eqToHom (suspensionObj_evalAt_eq hω hn X₁ k).symm ≫
        evalMap T (fun j ↦ biprod.inl ≫ φ.f j ≫ biprod.snd) k := by
  rw [hom_at_comp_iso_hom_snd]
  exact (inl_mappingConeEvalAtIso_inv_assoc hω hn f₁ k _).trans ((Category.assoc _ _ _).trans
    (congrArg (eqToHom (suspensionObj_evalAt_eq hω hn X₁ k).symm ≫ ·)
      ((functorPow T (k / n)).map_comp _ _).symm))

private lemma mappingConeEvalAtIso_add_n_hom (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k : ℕ) :
    (mappingConeEvalAtIso hω hn f (k + n)).hom =
      eqToHom (evalObj_add_n T (mappingCone hω hn f).obj k) ≫
        T.map (mappingConeEvalAtIso hω hn f k).hom ≫
        (mapBiprodIso T (X.evalAt (k + 1)) (Y.evalAt k)).inv ≫
        biprod.map (eqToHom (evalAt_add_n_succ X k).symm)
          (eqToHom (evalObj_add_n T Y.obj k).symm) := by
  apply biprod.hom_ext
  · rw [mappingConeEvalAtIso_hom_fst, Hom.at_add_n]
    simp only [Category.assoc, biprod.map_fst, mapBiprodIso_inv_fst_assoc, ← T.map_comp_assoc,
      mappingConeEvalAtIso_hom_fst, T.map_comp, eqToHom_map, eqToHom_trans]
  · rw [mappingConeEvalAtIso_hom_snd]
    change evalMap T
      (fun j ↦ (biprod.snd : (suspensionObj hω hn X).obj j ⊞ Y.obj j ⟶ Y.obj j)) (k + n) = _
    rw [evalMap_add_n]; simp only [Category.assoc, biprod.map_snd, mapBiprodIso_inv_snd_assoc,
      ← T.map_comp_assoc, mappingConeEvalAtIso_hom_snd]; rfl

private lemma mappingConeEvalAtIso_add_n_inv (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k : ℕ) :
    (mappingConeEvalAtIso hω hn f (k + n)).inv =
      biprod.map (eqToHom (evalAt_add_n_succ X k)) (eqToHom (evalObj_add_n T Y.obj k)) ≫
        (mapBiprodIso T (X.evalAt (k + 1)) (Y.evalAt k)).hom ≫
        T.map (mappingConeEvalAtIso hω hn f k).inv ≫
        eqToHom (evalObj_add_n T (mappingCone hω hn f).obj k).symm := by
  rw [← cancel_mono (mappingConeEvalAtIso hω hn f (k + n)).hom, Iso.inv_hom_id,
    mappingConeEvalAtIso_add_n_hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← T.map_comp_assoc, Iso.inv_hom_id, T.map_id, Category.id_comp, Iso.hom_inv_id_assoc,
    biprod_map_comp, eqToHom_trans, biprod_map_id]

private lemma mappingConeEvalAtIso_congr_idx (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) {a b : ℕ} (hab : a = b) :
    (mappingConeEvalAtIso hω hn f a).hom = eqToHom (by rw [hab]) ≫
      (mappingConeEvalAtIso hω hn f b).hom ≫
      biprod.map (eqToHom (by rw [hab])) (eqToHom (by rw [hab])) := by
  subst hab; simp only [eqToHom_refl, Category.id_comp, biprod_map_id, Category.comp_id]

private lemma mappingConeEvalAtIso_inv_congr_idx (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) {a b : ℕ} (hab : a = b) :
    (mappingConeEvalAtIso hω hn f a).inv =
      biprod.map (eqToHom (by rw [hab])) (eqToHom (by rw [hab])) ≫
        (mappingConeEvalAtIso hω hn f b).inv ≫ eqToHom (by rw [hab]) := by
  subst hab; simp only [eqToHom_refl, biprod_map_id, Category.id_comp, Category.comp_id]

/-- The forward morphism `α : ΣX ⟶ C_{i_f}` in `NFoldFactorization T ω n` with component column
vector `[-f^{j+1}, 1, 0]^T`, used to identify the rotated cone triangle with the cone of `i_f`. -/
noncomputable def rotateAlpha (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    suspensionObj hω hn X ⟶ mappingCone hω hn (coneInr hω hn f) :=
  mappingConeLift hω hn (coneInr hω hn f) (fun j ↦ -nextMap T f.f j) (fun _ ↦ biprod.inl)
    (fun j ↦ by
      change (-nextMap T X.d j) ≫ nextMap T (fun i ↦ -nextMap T f.f i) j =
        (-nextMap T f.f j) ≫ (-nextMap T Y.d j)
      rw [nextMap_neg, Preadditive.comp_neg (-nextMap T X.d j),
        Preadditive.neg_comp (nextMap T f.f j), neg_inj]; exact (suspensionMap hω hn f).comm j)
    (fun j ↦ by
      change (-nextMap T X.d j) ≫
          nextMap T (fun i ↦ (biprod.inl : nextObj T X.obj i ⟶ nextObj T X.obj i ⊞ Y.obj i)) j =
        (-nextMap T f.f j) ≫
          nextMap T (fun i ↦ (biprod.inr : Y.obj i ⟶ nextObj T X.obj i ⊞ Y.obj i)) j +
          (biprod.inl : nextObj T X.obj j ⟶ nextObj T X.obj j ⊞ Y.obj j) ≫
            (biprod.desc (biprod.lift (-nextMap T X.d j) (nextMap T f.f j))
              (biprod.lift 0 (Y.d j)) ≫ (nextObjBiprodIso T (nextObj T X.obj) Y.obj j).hom)
      rw [biprod.inl_desc_assoc, biprod_lift_comp, inl_nextObjBiprodIso_hom,
        inr_nextObjBiprodIso_hom]; simp only [Preadditive.neg_comp]; abel)

@[simp] theorem rotateAlpha_f (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (j : Fin n) :
    (rotateAlpha hω hn f).f j = (biprod.lift (-nextMap T f.f j) biprod.inl :
      (suspensionObj hω hn X).obj j ⟶
        (suspensionObj hω hn Y).obj j ⊞ (mappingCone hω hn f).obj j) := rfl

/-- The backward morphism `β : C_{i_f} ⟶ ΣX` in `NFoldFactorization T ω n` with component row
vector `[0, 1, 0]`, serving as the homotopy inverse of `rotateAlpha hω hn f`. -/
noncomputable def rotateBeta (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    mappingCone hω hn (coneInr hω hn f) ⟶ suspensionObj hω hn X :=
  mappingConeDesc hω hn (coneInr hω hn f) (fun _ ↦ 0) (fun j ↦ (coneFst hω hn f).f j)
    (fun j ↦ by
      rw [nextMap_zero, comp_zero, zero_add, zero_comp, ← nextMap_comp,
        show (fun i ↦ (coneInr hω hn f).f i ≫ (coneFst hω hn f).f i) =
          (coneInr hω hn f ≫ coneFst hω hn f).f from rfl, coneInr_comp_coneFst]
      exact nextMap_zero T j)
    (fun j ↦ (coneFst hω hn f).comm j)

@[simp] theorem rotateBeta_f (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (j : Fin n) :
    (rotateBeta hω hn f).f j = (biprod.desc 0 biprod.fst :
      (suspensionObj hω hn Y).obj j ⊞ (mappingCone hω hn f).obj j ⟶
        (suspensionObj hω hn X).obj j) := rfl

/-- The composite `rotateAlpha hω hn f ≫ rotateBeta hω hn f` is strictly `𝟙 (ΣX)`. -/
@[simp, reassoc] theorem rotateAlpha_comp_rotateBeta
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    rotateAlpha hω hn f ≫ rotateBeta hω hn f = 𝟙 (suspensionObj hω hn X) := by
  ext j; rw [comp_f, id_f, rotateAlpha_f, rotateBeta_f]
  exact (fun {P Q R : A} (u : P ⟶ Q) ↦ by simp : ∀ {P Q R : A} (u : P ⟶ Q),
    (biprod.lift u (biprod.inl : P ⟶ P ⊞ R)) ≫ biprod.desc 0 biprod.fst = 𝟙 P) _

/-- The composite `coneInr (coneInr f) ≫ rotateBeta f` equals `coneFst f`. -/
@[simp, reassoc] theorem coneInr_comp_rotateBeta (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    coneInr hω hn (coneInr hω hn f) ≫ rotateBeta hω hn f = coneFst hω hn f := by
  ext j; rw [comp_f, coneInr_f, rotateBeta_f, coneFst_f]; exact biprod.inr_desc _ _

/-- The composite `rotateAlpha hω hn f ≫ coneFst hω hn (coneInr hω hn f)` equals `-Σf`. -/
@[simp, reassoc] theorem rotateAlpha_comp_coneFst (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    rotateAlpha hω hn f ≫ coneFst hω hn (coneInr hω hn f) = -suspensionMap hω hn f := by
  ext j; rw [comp_f, rotateAlpha_f, coneFst_f, neg_f, suspensionMap_f]; exact biprod.lift_fst _ _

private lemma rotateAlpha_at (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k : ℕ) :
    (rotateAlpha hω hn f).at k ≫ (mappingConeEvalAtIso hω hn (coneInr hω hn f) k).hom =
      eqToHom (suspensionObj_evalAt_eq hω hn X k) ≫
        biprod.lift (-(f.at (k + 1))) (biprod.inl ≫ (mappingConeEvalAtIso hω hn f k).inv) := by
  apply biprod.hom_ext
  · rw [Category.assoc, mappingConeEvalAtIso_hom_fst, ← Hom.at_comp_assoc, rotateAlpha_comp_coneFst,
      Hom.at_neg, suspensionMap_at]
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id, biprod.lift_fst]
  · simp only [Category.assoc, biprod.lift_snd]
    rw [hom_at_comp_iso_hom_snd, inl_mappingConeEvalAtIso_inv]
    refine (congrArg (fun u ↦ evalMap T u k) (funext fun _ ↦ biprod.lift_snd _ _)).trans ?_
    exact ((eqToHom_trans_assoc _ _ _).trans
      ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _))).symm

private lemma rotateBeta_at (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k : ℕ) :
    (mappingConeEvalAtIso hω hn (coneInr hω hn f) k).inv ≫ (rotateBeta hω hn f).at k =
      biprod.snd ≫ (coneFst hω hn f).at k := by
  apply biprod.hom_ext'
  · rw [inl_iso_inv_comp_hom_at, biprod.inl_snd_assoc, zero_comp]
    have hz : (fun j ↦ biprod.inl ≫ (rotateBeta hω hn f).f j) = fun _ ↦ 0 :=
      funext fun _ ↦ biprod.inl_desc _ _
    rw [hz, evalMap_zero, comp_zero]
  · rw [inr_mappingConeEvalAtIso_inv_assoc, ← Hom.at_comp, coneInr_comp_rotateBeta,
      biprod.inr_snd_assoc]

/-- Explicit diagonal homotopy `Homotopy (𝟙 C_{i_f}) (rotateBeta f ≫ rotateAlpha f)` with
`3 × 3` matrix components having `1` in entry `(1, 3)` and `0` elsewhere. -/
noncomputable def homotopyIdRotateBetaAlpha (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    Homotopy (𝟙 (mappingCone hω hn (coneInr hω hn f)))
      (rotateBeta hω hn f ≫ rotateAlpha hω hn f) :=
  Homotopy.ofAt
    (fun k ↦ (mappingConeEvalAtIso hω hn (coneInr hω hn f) (k + 1)).hom ≫ biprod.snd ≫
      (mappingConeEvalAtIso hω hn f (k + 1)).hom ≫ biprod.snd ≫ biprod.inl ≫
      (mappingConeEvalAtIso hω hn (coneInr hω hn f) k).inv)
    (fun k ↦ by
      rw [mappingConeEvalAtIso_congr_idx hω hn (coneInr hω hn f) (Nat.add_right_comm k n 1),
        mappingConeEvalAtIso_add_n_hom hω hn (coneInr hω hn f) (k + 1),
        mappingConeEvalAtIso_congr_idx hω hn f (Nat.add_right_comm k n 1),
        mappingConeEvalAtIso_add_n_hom hω hn f (k + 1),
        mappingConeEvalAtIso_add_n_inv hω hn (coneInr hω hn f) k]
      simp only [Category.assoc, biprod.map_snd_assoc, mapBiprodIso_inv_snd_assoc,
        biprod.inl_map_assoc, inl_mapBiprodIso_hom_assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, T.map_comp])
    (fun k ↦ by
      let ei := mappingConeEvalAtIso hω hn (coneInr hω hn f)
      let ef := mappingConeEvalAtIso hω hn f
      rw [← cancel_epi (ei (k + 1)).inv, ← cancel_mono (ei (k + 1)).hom,
        Preadditive.comp_add, Preadditive.add_comp]
      have hLHS : ((ei (k + 1)).inv ≫
          (Hom.at (𝟙 (mappingCone hω hn (coneInr hω hn f))) (k + 1) -
            Hom.at (rotateBeta hω hn f ≫ rotateAlpha hω hn f) (k + 1))) ≫ (ei (k + 1)).hom =
          𝟙 _ - biprod.snd ≫ (ef (k + 1)).hom ≫ biprod.fst ≫
            biprod.lift (-(f.at (k + 2))) (biprod.inl ≫ (ef (k + 1)).inv) := by
        dsimp only [ei, ef]; rw [Preadditive.comp_sub, Preadditive.sub_comp, Hom.at_id,
          Category.comp_id, Iso.inv_hom_id, Hom.at_comp]; congr 1
        rw [← Category.assoc _ (Hom.at (rotateBeta hω hn f) (k + 1)), rotateBeta_at,
          Category.assoc, Category.assoc, rotateAlpha_at, coneFst_at]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have hd1 := evalD_mappingCone hω hn (coneInr hω hn f) k
      have hd2 : (mappingCone hω hn (coneInr hω hn f)).dAt (k + 1) ≫ (ei (k + 2)).hom =
          (ei (k + 1)).hom ≫ biprod.desc (biprod.lift (-(Y.dAt (k + 2)))
              ((coneInr hω hn f).at (k + 2)))
            (biprod.lift 0 ((mappingCone hω hn f).dAt (k + 1))) := by
        dsimp only [ei]; rw [← Iso.inv_comp_eq]; exact evalD_mappingCone hω hn (coneInr hω hn f) _
      have hdf : (mappingCone hω hn f).dAt (k + 1) ≫ (ef (k + 2)).hom =
          (ef (k + 1)).hom ≫ biprod.desc (biprod.lift (-(X.dAt (k + 2))) (f.at (k + 2)))
            (biprod.lift 0 (Y.dAt (k + 1))) := by
        dsimp only [ef]; rw [← Iso.inv_comp_eq]; exact evalD_mappingCone hω hn f (k + 1)
      have hR1 : ((ei (k + 1)).inv ≫ (((ei (k + 1)).hom ≫ biprod.snd ≫ (ef (k + 1)).hom ≫
          biprod.snd ≫ biprod.inl ≫ (ei k).inv) ≫
            (mappingCone hω hn (coneInr hω hn f)).dAt k)) ≫ (ei (k + 1)).hom =
          biprod.snd ≫ (ef (k + 1)).hom ≫ biprod.snd ≫
            biprod.lift (-(Y.dAt (k + 1))) (biprod.inr ≫ (ef (k + 1)).inv) := by
        dsimp only [ei, ef]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, hd1, biprod.inl_desc, coneInr_at]
      have hR2 : ((ei (k + 1)).inv ≫ ((mappingCone hω hn (coneInr hω hn f)).dAt (k + 1) ≫
          (ei (k + 2)).hom ≫ biprod.snd ≫ (ef (k + 2)).hom ≫ biprod.snd ≫ biprod.inl ≫
            (ei (k + 1)).inv)) ≫ (ei (k + 1)).hom =
          biprod.desc biprod.inl ((ef (k + 1)).hom ≫
            biprod.desc (f.at (k + 2) ≫ biprod.inl) (Y.dAt (k + 1) ≫ biprod.inl)) := by
        dsimp only [ei, ef] at hd2 hdf ⊢
        rw [← Category.assoc ((mappingCone hω hn (coneInr hω hn f)).dAt (k + 1)), hd2]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
        apply biprod.hom_ext'
        · rw [biprod.inl_desc_assoc, biprod.lift_snd_assoc, coneInr_at_comp_iso_hom_assoc,
            biprod.inr_snd_assoc, biprod.inl_desc]
        · rw [biprod.inr_desc_assoc, biprod.lift_snd_assoc,
            ← Category.assoc ((mappingCone hω hn f).dAt (k + 1)), hdf, biprod.inr_desc]
          simp only [Category.assoc]; congr 1; apply biprod.hom_ext' <;> simp
      dsimp only [ei, ef] at hLHS hR1 hR2 ⊢; rw [hLHS, hR1, hR2]
      apply biprod.hom_ext
      on_goal 2 => rw [← cancel_mono (mappingConeEvalAtIso hω hn f (k + 1)).hom]
      all_goals
        apply biprod.hom_ext'
        on_goal 2 =>
          rw [← cancel_epi (mappingConeEvalAtIso hω hn f (k + 1)).inv]; apply biprod.hom_ext'
        all_goals
          try apply biprod.hom_ext
          all_goals
            simp [-mappingConeEvalAtIso_hom_fst, -mappingConeEvalAtIso_hom_fst_assoc,
              -mappingConeEvalAtIso_hom_snd, -mappingConeEvalAtIso_hom_snd_assoc,
              -inl_mappingConeEvalAtIso_inv, -inl_mappingConeEvalAtIso_inv_assoc,
              -inr_mappingConeEvalAtIso_inv, -inr_mappingConeEvalAtIso_inv_assoc])

/-- Explicit diagonal homotopy `Homotopy (coneInr (coneInr f)) (coneFst f ≫ rotateAlpha f)`
obtained by precomposing `homotopyIdRotateBetaAlpha` with `coneInr (coneInr f)`. -/
noncomputable def homotopyConeInrRotateAlpha (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    Homotopy (coneInr hω hn (coneInr hω hn f)) (coneFst hω hn f ≫ rotateAlpha hω hn f) := by
  have h := (homotopyIdRotateBetaAlpha hω hn f).compLeft (coneInr hω hn (coneInr hω hn f))
  rwa [Category.comp_id, coneInr_comp_rotateBeta_assoc] at h

/-- The isomorphism `Q(ΣX) ≅ Q(C_{i_f})` in `NFoldHomotopyCategory T ω n` induced by
`rotateAlpha` and `rotateBeta`. -/
noncomputable def rotateAlphaQuotientIso (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    (homotopyQuotientFunctor T ω n).obj (suspensionObj hω hn X) ≅
      (homotopyQuotientFunctor T ω n).obj (mappingCone hω hn (coneInr hω hn f)) where
  hom := (homotopyQuotientFunctor T ω n).map (rotateAlpha hω hn f)
  inv := (homotopyQuotientFunctor T ω n).map (rotateBeta hω hn f)
  hom_inv_id := by
    rw [← (homotopyQuotientFunctor T ω n).map_comp, rotateAlpha_comp_rotateBeta,
      (homotopyQuotientFunctor T ω n).map_id]
  inv_hom_id := by
    rw [← (homotopyQuotientFunctor T ω n).map_comp, ← (homotopyQuotientFunctor T ω n).map_id,
      homotopyQuotientFunctor_map_eq_iff]; exact ⟨(homotopyIdRotateBetaAlpha hω hn f).symm⟩

/-- Forward rotation of `standardConeRightTriangle hω hn f` is isomorphic to
`standardConeRightTriangle hω hn (coneInr hω hn f)`. -/
noncomputable def standardConeRightTriangleRotateIso
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    (standardConeRightTriangle hω hn f).rotate ≅
      standardConeRightTriangle hω hn (coneInr hω hn f) :=
  RightTriangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (eqToIso (homotopySuspensionFunctor_obj hω hn X) ≪≫ rotateAlphaQuotientIso hω hn f)
    (by dsimp; simp)
    (by dsimp [rotateAlphaQuotientIso]
        rw [Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          ← (homotopyQuotientFunctor T ω n).map_comp, homotopyQuotientFunctor_map_eq_iff]
        exact ⟨(homotopyConeInrRotateAlpha hω hn f).symm⟩)
    (by dsimp [rotateAlphaQuotientIso]
        rw [CategoryTheory.Functor.map_id, Category.comp_id, homotopySuspensionFunctor_map,
          Category.assoc,
          ← Category.assoc ((homotopyQuotientFunctor T ω n).map (rotateAlpha _ _ _)),
          ← (homotopyQuotientFunctor T ω n).map_comp, rotateAlpha_comp_coneFst,
          (homotopyQuotientFunctor T ω n).map_neg, Preadditive.neg_comp, Preadditive.comp_neg])

/-- Forward rotation preserves membership in `coneDistinguishedRightTriangles`. -/
theorem rotate_coneDistinguishedRightTriangles
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    (Δ : RightTriangle (NFoldHomotopyCategory T ω n) (homotopySuspensionFunctor T ω n hω hn))
    (hΔ : Δ ∈ coneDistinguishedRightTriangles T ω n hω hn) :
    Δ.rotate ∈ coneDistinguishedRightTriangles T ω n hω hn := by
  rcases hΔ with ⟨X, Y, f, ⟨e⟩⟩
  exact ⟨Y, mappingCone hω hn f, coneInr hω hn f,
    ⟨(RightTriangle.rotateFunctor _ _).mapIso e ≪≫ standardConeRightTriangleRotateIso hω hn f⟩⟩

/-- Any commutative square between the first morphisms of two right triangles in
`coneDistinguishedRightTriangles` extends to a morphism of right triangles. -/
theorem complete_coneDistinguished_morphism
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    (Δ₁ Δ₂ : RightTriangle (NFoldHomotopyCategory T ω n) (homotopySuspensionFunctor T ω n hω hn))
    (hΔ₁ : Δ₁ ∈ coneDistinguishedRightTriangles T ω n hω hn)
    (hΔ₂ : Δ₂ ∈ coneDistinguishedRightTriangles T ω n hω hn)
    (a : Δ₁.obj₁ ⟶ Δ₂.obj₁) (b : Δ₁.obj₂ ⟶ Δ₂.obj₂) (comm : Δ₁.mor₁ ≫ b = a ≫ Δ₂.mor₁) :
    ∃ c : Δ₁.obj₃ ⟶ Δ₂.obj₃, Δ₁.mor₂ ≫ c = b ≫ Δ₂.mor₂ ∧
      Δ₁.mor₃ ≫ (homotopySuspensionFunctor T ω n hω hn).map a = c ≫ Δ₂.mor₃ := by
  let Q := homotopyQuotientFunctor T ω n
  let S := homotopySuspensionFunctor T ω n hω hn
  rcases hΔ₁ with ⟨X₁, Y₁, f₁, ⟨e₁⟩⟩; rcases hΔ₂ with ⟨X₂, Y₂, f₂, ⟨e₂⟩⟩
  obtain ⟨α, hα⟩ := Q.map_surjective (e₁.inv.hom₁ ≫ a ≫ e₂.hom.hom₁)
  obtain ⟨β, hβ⟩ := Q.map_surjective (e₁.inv.hom₂ ≫ b ≫ e₂.hom.hom₂)
  have hsq : Q.map (f₁ ≫ β) = Q.map (α ≫ f₂) := by
    rw [Q.map_comp, Q.map_comp, hα, hβ]
    calc (standardConeRightTriangle hω hn f₁).mor₁ ≫ (e₁.inv.hom₂ ≫ b ≫ e₂.hom.hom₂)
        = e₁.inv.hom₁ ≫ (Δ₁.mor₁ ≫ b) ≫ e₂.hom.hom₂ := by rw [e₁.inv.comm₁_assoc, Category.assoc]
      _ = e₁.inv.hom₁ ≫ (a ≫ Δ₂.mor₁) ≫ e₂.hom.hom₂ := by rw [comm]
      _ = (e₁.inv.hom₁ ≫ a ≫ e₂.hom.hom₁) ≫ (standardConeRightTriangle hω hn f₂).mor₁ := by
            simp only [Category.assoc, e₂.hom.comm₁]
  obtain ⟨h⟩ := (homotopyQuotientFunctor_map_eq_iff T ω n).1 hsq
  let φ := standardConeRightTriangleHomOfHomotopy hω hn α β h
  refine ⟨e₁.hom.hom₃ ≫ φ.hom₃ ≫ e₂.inv.hom₃, ?_, ?_⟩
  · calc Δ₁.mor₂ ≫ (e₁.hom.hom₃ ≫ φ.hom₃ ≫ e₂.inv.hom₃)
        = e₁.hom.hom₂ ≫ (e₁.inv.hom₂ ≫ b ≫ e₂.hom.hom₂) ≫
            (standardConeRightTriangle hω hn f₂).mor₂ ≫ e₂.inv.hom₃ := by
            rw [e₁.hom.comm₂_assoc, φ.comm₂_assoc, show φ.hom₂ = _ from hβ]
      _ = b ≫ Δ₂.mor₂ := by
            rw [e₂.inv.comm₂]; simp only [Category.assoc, RightTriangle.hom_inv_id_hom₂_assoc]
  · have hφ₃ : (standardConeRightTriangle hω hn f₁).mor₃ ≫
        S.map (e₁.inv.hom₁ ≫ a ≫ e₂.hom.hom₁) =
        φ.hom₃ ≫ (standardConeRightTriangle hω hn f₂).mor₃ := by
      simpa only [show φ.hom₁ = _ from hα] using φ.comm₃
    calc Δ₁.mor₃ ≫ S.map a
        = e₁.hom.hom₃ ≫ (standardConeRightTriangle hω hn f₁).mor₃ ≫
            S.map (e₁.inv.hom₁ ≫ a ≫ e₂.hom.hom₁) ≫ S.map e₂.inv.hom₁ := by
            rw [← S.map_comp, Category.assoc, Category.assoc, RightTriangle.hom_inv_id_hom₁,
              Category.comp_id, S.map_comp, ← e₁.hom.comm₃_assoc, ← S.map_comp_assoc,
              RightTriangle.hom_inv_id_hom₁, S.map_id, Category.id_comp]
      _ = (e₁.hom.hom₃ ≫ φ.hom₃ ≫ e₂.inv.hom₃) ≫ Δ₂.mor₃ := by
            rw [← Category.assoc (standardConeRightTriangle hω hn f₁).mor₃, hφ₃]
            dsimp only [S]; simp only [Category.assoc, e₂.inv.comm₃]

private lemma comp_mor₁_mor₂_zero_of_mem
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {Δ : RightTriangle (NFoldHomotopyCategory T ω n) (homotopySuspensionFunctor T ω n hω hn)}
    (hΔ : Δ ∈ coneDistinguishedRightTriangles T ω n hω hn) : Δ.mor₁ ≫ Δ.mor₂ = 0 := by
  rcases hΔ with ⟨X, Y, f, ⟨e⟩⟩
  rw [← cancel_mono e.hom.hom₃, zero_comp, Category.assoc, e.hom.comm₂, e.hom.comm₁_assoc]
  dsimp; rw [homotopyQuotientFunctor_map_comp_coneInr, comp_zero]

private lemma comp_mor₃_map_mor₁_zero_of_mem
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {Δ : RightTriangle (NFoldHomotopyCategory T ω n) (homotopySuspensionFunctor T ω n hω hn)}
    (hΔ : Δ ∈ coneDistinguishedRightTriangles T ω n hω hn) :
    Δ.mor₃ ≫ (homotopySuspensionFunctor T ω n hω hn).map Δ.mor₁ = 0 := by
  have h := comp_mor₁_mor₂_zero_of_mem hω hn
    (rotate_coneDistinguishedRightTriangles hω hn _
      (rotate_coneDistinguishedRightTriangles hω hn Δ hΔ))
  change Δ.mor₃ ≫ (-(homotopySuspensionFunctor T ω n hω hn).map Δ.mor₁) = 0 at h
  rwa [Preadditive.comp_neg, neg_eq_zero] at h
end RotationAndCompletion

/-! ### Octahedral axiom (RTR4) and right triangulated category structure -/

section Octahedron
variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]
  {T : A ⥤ A} [T.Additive] {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]

private lemma diag_cone_hom_at (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X₁ Y₁ X₂ Y₂ : NFoldFactorization T ω n} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (α : X₁ ⟶ X₂) (β : Y₁ ⟶ Y₂) (φ : mappingCone hω hn f₁ ⟶ mappingCone hω hn f₂)
    (hφ : ∀ j : Fin n,
      φ.f j = biprod.desc (biprod.lift ((suspensionMap hω hn α).f j) 0) (biprod.lift 0 (β.f j)))
    (k : ℕ) :
    (mappingConeEvalAtIso hω hn f₁ k).inv ≫ φ.at k ≫ (mappingConeEvalAtIso hω hn f₂ k).hom =
      biprod.map (α.at (k + 1)) (β.at k) := by
  have h_inr : coneInr hω hn f₁ ≫ φ = β ≫ coneInr hω hn f₂ := by
    ext j; rw [comp_f, comp_f, coneInr_f, hφ j, coneInr_f]; exact inr_comp_block _ _ _
  have h_fst : φ ≫ coneFst hω hn f₂ = coneFst hω hn f₁ ≫ suspensionMap hω hn α := by
    ext j; rw [comp_f, comp_f, hφ j, coneFst_f, coneFst_f]; exact block_comp_fst _ _ _
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    simp only [Category.assoc, biprod.map_fst, biprod.map_snd, biprod.inl_fst_assoc,
      biprod.inl_snd_assoc, biprod.inr_fst_assoc, biprod.inr_snd_assoc, zero_comp]
  · rw [mappingConeEvalAtIso_hom_fst, ← Hom.at_comp_assoc, h_fst, Hom.at_comp_assoc,
      ← Category.assoc (mappingConeEvalAtIso hω hn f₁ k).inv, iso_inv_comp_coneFst_at,
      Category.assoc, suspensionMap_at]
    simp only [biprod.inl_fst_assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, eqToHom_trans, Category.comp_id]
  · rw [inl_iso_inv_comp_hom_at_comp_iso_hom_snd]
    have hz : (fun j ↦ biprod.inl ≫ φ.f j ≫ biprod.snd) = fun _ ↦ 0 := funext fun j ↦ by
      rw [hφ j]; exact (biprod.inl_desc_assoc _ _ _).trans (biprod.lift_snd _ _)
    rw [hz, evalMap_zero, comp_zero]
  · rw [inr_mappingConeEvalAtIso_inv_assoc, mappingConeEvalAtIso_hom_fst, ← Hom.at_comp_assoc,
      h_inr, Hom.at_comp_assoc, ← Hom.at_comp_assoc (coneInr hω hn f₂), coneInr_comp_coneFst,
      Hom.at_zero, zero_comp, comp_zero]
  · rw [inr_mappingConeEvalAtIso_inv_assoc, ← Hom.at_comp_assoc, h_inr, Hom.at_comp_assoc,
      coneInr_at_comp_iso_hom_assoc, biprod.inr_snd, Category.comp_id]

/-- The block-diagonal morphism `α : C_f ⟶ C_{f ≫ g}` with components `[[1, 0], [0, g^j]]` in
the octahedral construction for composable morphisms `f : X ⟶ Y` and `g : Y ⟶ Z`. -/
noncomputable def octAlpha (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mappingCone hω hn f ⟶ mappingCone hω hn (f ≫ g) :=
  mappingConeBlock hω hn f (f ≫ g)
    (fun j ↦ 𝟙 (nextObj T X.obj j)) (fun _ ↦ 0) (fun _ ↦ 0) (fun j ↦ g.f j)
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp [← nextMap_comp]; rfl)
    (fun j ↦ by rw [zero_comp, zero_add]; exact g.comm j)

@[simp] theorem octAlpha_f (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) (j : Fin n) :
    (octAlpha hω hn f g).f j =
      biprod.desc (biprod.lift (𝟙 ((suspensionObj hω hn X).obj j)) 0) (biprod.lift 0 (g.f j)) := rfl

/-- The block-diagonal morphism `β : C_{f ≫ g} ⟶ C_g` with components `[[f^{j+1}, 0], [0, 1]]` in
the octahedral construction for composable morphisms `f : X ⟶ Y` and `g : Y ⟶ Z`. -/
noncomputable def octBeta (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mappingCone hω hn (f ≫ g) ⟶ mappingCone hω hn g :=
  mappingConeBlock hω hn (f ≫ g) g
    (fun j ↦ nextMap T f.f j) (fun _ ↦ 0) (fun _ ↦ 0) (fun j ↦ 𝟙 (Z.obj j))
    (fun j ↦ by rw [nextMap_zero, comp_zero, add_zero]; exact (suspensionMap hω hn f).comm j)
    (fun _ ↦ by simp) (fun _ ↦ by simp [← nextMap_comp]; rfl) (fun _ ↦ by simp)

@[simp] theorem octBeta_f (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) (j : Fin n) :
    (octBeta hω hn f g).f j =
      biprod.desc (biprod.lift ((suspensionMap hω hn f).f j) 0) (biprod.lift 0 (𝟙 (Z.obj j))) := rfl
@[simp, reassoc] theorem coneInr_comp_octAlpha (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    coneInr hω hn f ≫ octAlpha hω hn f g = g ≫ coneInr hω hn (f ≫ g) := by
  ext j; rw [comp_f, comp_f, coneInr_f, octAlpha_f, coneInr_f]; exact inr_comp_block _ _ _
@[simp, reassoc] theorem octAlpha_comp_coneFst (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    octAlpha hω hn f g ≫ coneFst hω hn (f ≫ g) = coneFst hω hn f := by
  ext j; rw [comp_f, octAlpha_f, coneFst_f, coneFst_f]
  exact (block_comp_fst _ _ _).trans (Category.comp_id _)
@[simp, reassoc] theorem coneInr_comp_octBeta (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    coneInr hω hn (f ≫ g) ≫ octBeta hω hn f g = coneInr hω hn g := by
  ext j; rw [comp_f, coneInr_f, octBeta_f, coneInr_f]
  exact (inr_comp_block _ _ _).trans (Category.id_comp _)
@[simp, reassoc] theorem octBeta_comp_coneFst (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    octBeta hω hn f g ≫ coneFst hω hn g = coneFst hω hn (f ≫ g) ≫ suspensionMap hω hn f := by
  ext j; rw [comp_f, comp_f, octBeta_f, coneFst_f, coneFst_f]; exact block_comp_fst _ _ _

/-- The comparison morphism `σ : C_g ⟶ C_{octAlpha f g}` with component `4 × 2` block matrix
`[[0, 0], [1, 0], [0, 0], [0, 1]]` identifying `C_g` with the mapping cone of `octAlpha f g`. -/
noncomputable def octSigma (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mappingCone hω hn g ⟶ mappingCone hω hn (octAlpha hω hn f g) :=
  mappingConeBlock hω hn g (octAlpha hω hn f g)
    (fun j ↦ (suspensionMap hω hn (coneInr hω hn f)).f j) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun j ↦ (coneInr hω hn (f ≫ g)).f j)
    (fun j ↦ by
      rw [nextMap_zero, comp_zero, add_zero]; exact (suspensionMap hω hn (coneInr hω hn f)).comm j)
    (fun _ ↦ by simp)
    (fun j ↦ by
      rw [nextMap_zero, comp_zero, zero_add, zero_comp, add_zero, suspensionMap_f,
        ← nextMap_comp, ← nextMap_comp]
      exact congrArg (fun u ↦ nextMap T u j)
        (congrArg Hom.f (coneInr_comp_octAlpha hω hn f g).symm))
    (fun j ↦ by rw [zero_comp, zero_add]; exact (coneInr hω hn (f ≫ g)).comm j)

@[simp] theorem octSigma_f (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) (j : Fin n) :
    (octSigma hω hn f g).f j =
      biprod.desc (biprod.lift ((suspensionMap hω hn (coneInr hω hn f)).f j) 0)
        (biprod.lift 0 ((coneInr hω hn (f ≫ g)).f j)) := rfl

/-- The homotopy inverse `τ : C_{octAlpha f g} ⟶ C_g` of `octSigma hω hn f g`, given componentwise
by the `2 × 4` block matrix `[[0, 1, f^{j+1}, 0], [0, 0, 0, 1]]`. -/
noncomputable def octTau (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mappingCone hω hn (octAlpha hω hn f g) ⟶ mappingCone hω hn g :=
  mappingConeDesc hω hn (octAlpha hω hn f g)
    (fun j ↦ nextMap T
      (fun i ↦ (biprod.snd : (suspensionObj hω hn X).obj i ⊞ Y.obj i ⟶ Y.obj i)) j ≫ biprod.inl)
    (fun j ↦ (octBeta hω hn f g).f j)
    (fun j ↦ by
      let snd_f : ∀ i : Fin n, nextObj T X.obj i ⊞ Y.obj i ⟶ Y.obj i := fun _ ↦ biprod.snd
      let dCf : ∀ i : Fin n,
          nextObj T X.obj i ⊞ Y.obj i ⟶ nextObj T (fun k ↦ nextObj T X.obj k ⊞ Y.obj k) i :=
        fun i ↦ biprod.desc (biprod.lift (-nextMap T X.d i) (nextMap T f.f i))
          (biprod.lift 0 (Y.d i)) ≫ (nextObjBiprodIso T (nextObj T X.obj) Y.obj i).hom
      let u : ∀ i : Fin n,
          nextObj T (fun k ↦ nextObj T X.obj k ⊞ Y.obj k) i ⟶ nextObj T Y.obj i ⊞ Z.obj i :=
        fun i ↦ nextMap T snd_f i ≫ biprod.inl
      let αf : ∀ i : Fin n, nextObj T X.obj i ⊞ Y.obj i ⟶ nextObj T X.obj i ⊞ Z.obj i :=
        fun i ↦ biprod.desc (biprod.lift (𝟙 (nextObj T X.obj i)) 0) (biprod.lift 0 (g.f i))
      let βf : ∀ i : Fin n, nextObj T X.obj i ⊞ Z.obj i ⟶ nextObj T Y.obj i ⊞ Z.obj i :=
        fun i ↦ biprod.desc (biprod.lift (nextMap T f.f i) 0) (biprod.lift 0 (𝟙 (Z.obj i)))
      change (-nextMap T dCf j) ≫ nextMap T u j + nextMap T αf j ≫ nextMap T βf j =
        u j ≫ (biprod.desc (biprod.lift (-nextMap T Y.d j) (nextMap T g.f j))
          (biprod.lift 0 (Z.d j)) ≫ (nextObjBiprodIso T (nextObj T Y.obj) Z.obj j).hom)
      rw [Preadditive.neg_comp, ← nextMap_comp, ← nextMap_neg, ← nextMap_comp, ← nextMap_add]
      have hpoint : (fun i ↦ -(dCf i ≫ u i) + αf i ≫ βf i) =
          fun i ↦ snd_f i ≫ biprod.lift (-Y.d i) (g.f i) := funext fun i ↦ by
        have hsnd : (nextObjBiprodIso T (nextObj T X.obj) Y.obj i).hom ≫ nextMap T snd_f i =
            biprod.snd := by rw [← nextObjBiprodIso_inv_snd, Iso.hom_inv_id_assoc]
        have hdu : dCf i ≫ u i =
            biprod.desc (nextMap T f.f i ≫ biprod.inl) (Y.d i ≫ biprod.inl) := by
          dsimp only [dCf, u, snd_f]; rw [Category.assoc, ← Category.assoc _ _ biprod.inl, hsnd]
          apply biprod.hom_ext' <;> simp
        have hab : αf i ≫ βf i =
            biprod.desc (nextMap T f.f i ≫ biprod.inl) (g.f i ≫ biprod.inr) := by
          dsimp only [αf, βf]; apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
        rw [hdu, hab]; dsimp only [snd_f]; apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
      rw [hpoint, nextMap_comp]; dsimp only [u, snd_f]; rw [Category.assoc, biprod.inl_desc_assoc]
      congr 1; rw [← Iso.comp_inv_eq]; apply biprod.hom_ext
      · rw [Category.assoc, nextObjBiprodIso_inv_fst, ← nextMap_comp, biprod.lift_fst]
        have hl : (fun k ↦ biprod.lift (-Y.d k) (g.f k) ≫ biprod.fst) = fun k ↦ -Y.d k :=
          funext fun _ ↦ biprod.lift_fst _ _
        rw [hl, nextMap_neg]
      · rw [Category.assoc, nextObjBiprodIso_inv_snd, ← nextMap_comp, biprod.lift_snd]
        exact congrArg (fun m ↦ nextMap T m j) (funext fun _ ↦ biprod.lift_snd _ _))
    (fun j ↦ (octBeta hω hn f g).comm j)

@[simp] theorem octTau_f (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) (j : Fin n) :
    (octTau hω hn f g).f j = biprod.desc
      ((show (suspensionObj hω hn (mappingCone hω hn f)).obj j ⟶ (suspensionObj hω hn Y).obj j
          from nextMap T
            (fun i ↦ (biprod.snd : (suspensionObj hω hn X).obj i ⊞ Y.obj i ⟶ Y.obj i)) j) ≫
        biprod.inl) ((octBeta hω hn f g).f j) := rfl

/-- The composite `octSigma hω hn f g ≫ octTau hω hn f g` is strictly `𝟙 C_g`. -/
@[simp, reassoc] theorem octSigma_comp_octTau (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    octSigma hω hn f g ≫ octTau hω hn f g = 𝟙 (mappingCone hω hn g) := by
  ext j; rw [comp_f, id_f, octSigma_f, octTau_f]
  refine (diag_block_comp_desc (R := (mappingCone hω hn g).obj j) _ _ _ _).trans ?_
  have h1 : (suspensionMap hω hn (coneInr hω hn f)).f j ≫
      ((show (suspensionObj hω hn (mappingCone hω hn f)).obj j ⟶ (suspensionObj hω hn Y).obj j
          from nextMap T
            (fun i ↦ (biprod.snd : (suspensionObj hω hn X).obj i ⊞ Y.obj i ⟶ Y.obj i)) j) ≫
        (biprod.inl : (suspensionObj hω hn Y).obj j ⟶ (mappingCone hω hn g).obj j)) =
      biprod.inl := by
    rw [← Category.assoc]
    have h1' : nextMap T (fun i : Fin n ↦ (biprod.inr : Y.obj i ⟶
          (suspensionObj hω hn X).obj i ⊞ Y.obj i)) j ≫
        nextMap T (fun i : Fin n ↦ (biprod.snd :
          (suspensionObj hω hn X).obj i ⊞ Y.obj i ⟶ Y.obj i)) j = 𝟙 (nextObj T Y.obj j) := by
      rw [← nextMap_comp]
      have hs : (fun i : Fin n ↦ (biprod.inr : Y.obj i ⟶ (suspensionObj hω hn X).obj i ⊞ Y.obj i) ≫
          biprod.snd) = fun i ↦ 𝟙 (Y.obj i) := funext fun _ ↦ biprod.inr_snd
      rw [hs, nextMap_id]
    exact (congrArg (· ≫ _) h1').trans (Category.id_comp _)
  have h2 : (coneInr hω hn (f ≫ g)).f j ≫ (octBeta hω hn f g).f j = biprod.inr := by
    simpa only [comp_f, coneInr_f] using congrArg (fun φ ↦ φ.f j) (coneInr_comp_octBeta hω hn f g)
  refine (congrArg₂ biprod.desc h1 h2).trans ?_
  exact (fun (P Q : A) ↦ by apply biprod.hom_ext' <;> simp :
    ∀ (P Q : A), biprod.desc (biprod.inl : P ⟶ P ⊞ Q) biprod.inr = 𝟙 (P ⊞ Q)) _ _

@[simp, reassoc] theorem coneInr_comp_octTau (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    coneInr hω hn (octAlpha hω hn f g) ≫ octTau hω hn f g = octBeta hω hn f g := by
  ext j; rw [comp_f, coneInr_f, octTau_f]; exact biprod.inr_desc _ _

@[simp, reassoc] theorem octSigma_comp_coneFst (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    octSigma hω hn f g ≫ coneFst hω hn (octAlpha hω hn f g) =
      coneFst hω hn g ≫ suspensionMap hω hn (coneInr hω hn f) := by
  ext j; rw [comp_f, comp_f, octSigma_f, coneFst_f, coneFst_f]; exact block_comp_fst _ _ _

private lemma octAlpha_at (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) (k : ℕ) :
    (mappingConeEvalAtIso hω hn f k).inv ≫ (octAlpha hω hn f g).at k ≫
      (mappingConeEvalAtIso hω hn (f ≫ g) k).hom = biprod.map (𝟙 (X.evalAt (k + 1))) (g.at k) := by
  simpa only [Hom.at_id] using diag_cone_hom_at hω hn f (f ≫ g) (𝟙 X) g (octAlpha hω hn f g)
    (fun j ↦ by
      rw [octAlpha_f, suspensionMap_f, show (𝟙 X : X ⟶ X).f = fun i ↦ 𝟙 (X.obj i) from rfl,
        nextMap_id]; rfl) k

private lemma octBeta_at (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) (k : ℕ) :
    (mappingConeEvalAtIso hω hn (f ≫ g) k).inv ≫ (octBeta hω hn f g).at k ≫
      (mappingConeEvalAtIso hω hn g k).hom = biprod.map (f.at (k + 1)) (𝟙 (Z.evalAt k)) := by
  simpa only [Hom.at_id] using
    diag_cone_hom_at hω hn (f ≫ g) g f (𝟙 Z) (octBeta hω hn f g) (fun _ ↦ rfl) k

private lemma octSigma_at (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) (k : ℕ) :
    (mappingConeEvalAtIso hω hn g k).inv ≫ (octSigma hω hn f g).at k ≫
      (mappingConeEvalAtIso hω hn (octAlpha hω hn f g) k).hom =
      biprod.map ((coneInr hω hn f).at (k + 1)) ((coneInr hω hn (f ≫ g)).at k) :=
  diag_cone_hom_at hω hn g (octAlpha hω hn f g) (coneInr hω hn f) (coneInr hω hn (f ≫ g))
    (octSigma hω hn f g) (fun _ ↦ rfl) k

private lemma octTau_at (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) (k : ℕ) :
    (mappingConeEvalAtIso hω hn (octAlpha hω hn f g) k).inv ≫ (octTau hω hn f g).at k ≫
      (mappingConeEvalAtIso hω hn g k).hom =
      biprod.desc ((mappingConeEvalAtIso hω hn f (k + 1)).hom ≫ biprod.snd ≫ biprod.inl)
        ((mappingConeEvalAtIso hω hn (f ≫ g) k).hom ≫
          biprod.map (f.at (k + 1)) (𝟙 (Z.evalAt k))) := by
  apply biprod.hom_ext'
  · rw [biprod.inl_desc]; apply biprod.hom_ext
    · simp only [Category.assoc, biprod.inl_fst, Category.comp_id]
      rw [mappingConeEvalAtIso_hom_fst, ← Hom.at_comp_assoc, ← Category.assoc _ _ (eqToHom _),
        ← Category.assoc biprod.inl _ (eqToHom _), inl_iso_inv_comp_hom_at,
        mappingConeEvalAtIso_hom_snd]
      have h1 : (fun j ↦ biprod.inl ≫ (octTau hω hn f g ≫ coneFst hω hn g).f j) =
          nextMap T (fun i ↦ (biprod.snd : (suspensionObj hω hn X).obj i ⊞ Y.obj i ⟶ Y.obj i)) :=
        funext fun j ↦ by
          rw [comp_f, octTau_f, coneFst_f]; exact (biprod.inl_desc_assoc _ _ _).trans
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) biprod.inl_fst).trans
              (Category.comp_id _)))
      rw [h1]; exact (Category.assoc _ _ _).trans (evalMap_succ_eq_functorPow_nextMap (T := T)
        (fun i ↦ (biprod.snd : (suspensionObj hω hn X).obj i ⊞ Y.obj i ⟶ Y.obj i)) k).symm
    · simp only [Category.assoc, biprod.inl_snd, comp_zero]
      rw [inl_iso_inv_comp_hom_at_comp_iso_hom_snd]
      have hz : (fun j ↦ biprod.inl ≫ (octTau hω hn f g).f j ≫ biprod.snd) = fun _ ↦ 0 :=
        funext fun j ↦ by
          rw [octTau_f]; exact (biprod.inl_desc_assoc _ _ _).trans
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) biprod.inl_snd).trans comp_zero))
      rw [hz, evalMap_zero, comp_zero]
  · rw [inr_mappingConeEvalAtIso_inv_assoc, ← Hom.at_comp_assoc, coneInr_comp_octTau,
      biprod.inr_desc, ← Iso.inv_comp_eq]; exact octBeta_at hω hn f g k

/-- Explicit diagonal homotopy `Homotopy (𝟙 C_{octAlpha f g}) (octTau f g ≫ octSigma f g)` with
`4 × 4` matrix components having `1` in entry `(1, 3)` and `0` elsewhere. -/
noncomputable def homotopyIdOctTauSigma (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Homotopy (𝟙 (mappingCone hω hn (octAlpha hω hn f g)))
      (octTau hω hn f g ≫ octSigma hω hn f g) :=
  Homotopy.ofAt
    (fun k ↦ (mappingConeEvalAtIso hω hn (octAlpha hω hn f g) (k + 1)).hom ≫ biprod.snd ≫
      (mappingConeEvalAtIso hω hn (f ≫ g) (k + 1)).hom ≫ biprod.fst ≫
      biprod.inl ≫ (mappingConeEvalAtIso hω hn f (k + 1)).inv ≫
      biprod.inl ≫ (mappingConeEvalAtIso hω hn (octAlpha hω hn f g) k).inv)
    (fun k ↦ by
      rw [mappingConeEvalAtIso_congr_idx hω hn (octAlpha hω hn f g) (Nat.add_right_comm k n 1),
        mappingConeEvalAtIso_add_n_hom hω hn (octAlpha hω hn f g) (k + 1),
        mappingConeEvalAtIso_congr_idx hω hn (f ≫ g) (Nat.add_right_comm k n 1),
        mappingConeEvalAtIso_add_n_hom hω hn (f ≫ g) (k + 1),
        mappingConeEvalAtIso_inv_congr_idx hω hn f (Nat.add_right_comm k n 1),
        mappingConeEvalAtIso_add_n_inv hω hn f (k + 1),
        mappingConeEvalAtIso_add_n_inv hω hn (octAlpha hω hn f g) k]
      simp only [Category.assoc, biprod.map_snd_assoc, mapBiprodIso_inv_snd_assoc,
        biprod.map_fst_assoc, mapBiprodIso_inv_fst_assoc, biprod.inl_map_assoc,
        inl_mapBiprodIso_hom_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        T.map_comp])
    (fun k ↦ by
      let eα := mappingConeEvalAtIso hω hn (octAlpha hω hn f g)
      let ef := mappingConeEvalAtIso hω hn f
      let efg := mappingConeEvalAtIso hω hn (f ≫ g)
      let eg := mappingConeEvalAtIso hω hn g
      rw [← cancel_epi (eα (k + 1)).inv, ← cancel_mono (eα (k + 1)).hom,
        Preadditive.comp_add, Preadditive.add_comp]
      have hLHS : ((eα (k + 1)).inv ≫
          (Hom.at (𝟙 (mappingCone hω hn (octAlpha hω hn f g))) (k + 1) -
            Hom.at (octTau hω hn f g ≫ octSigma hω hn f g) (k + 1))) ≫ (eα (k + 1)).hom =
          𝟙 _ - biprod.desc ((ef (k + 2)).hom ≫ biprod.snd ≫ biprod.inl)
            ((efg (k + 1)).hom ≫ biprod.map (f.at (k + 2)) (𝟙 (Z.evalAt (k + 1)))) ≫
            biprod.map ((coneInr hω hn f).at (k + 2)) ((coneInr hω hn (f ≫ g)).at (k + 1)) := by
        dsimp only [eα, ef, efg]; rw [Preadditive.comp_sub, Preadditive.sub_comp, Hom.at_id,
          Category.comp_id, Iso.inv_hom_id, Hom.at_comp]; congr 1
        have hts : ((mappingConeEvalAtIso hω hn (octAlpha hω hn f g) (k + 1)).inv ≫
            ((octTau hω hn f g).at (k + 1) ≫ (octSigma hω hn f g).at (k + 1))) ≫
            (mappingConeEvalAtIso hω hn (octAlpha hω hn f g) (k + 1)).hom =
            ((mappingConeEvalAtIso hω hn (octAlpha hω hn f g) (k + 1)).inv ≫
              (octTau hω hn f g).at (k + 1) ≫ (eg (k + 1)).hom) ≫
              ((eg (k + 1)).inv ≫ (octSigma hω hn f g).at (k + 1) ≫
                (mappingConeEvalAtIso hω hn (octAlpha hω hn f g) (k + 1)).hom) := by
          dsimp only [eg]; simp only [Category.assoc, Iso.hom_inv_id_assoc]
        dsimp only [eg] at hts; rw [hts, octTau_at, octSigma_at]
      have hdα1 := evalD_mappingCone hω hn (octAlpha hω hn f g) k
      have hdα2 : (mappingCone hω hn (octAlpha hω hn f g)).dAt (k + 1) ≫ (eα (k + 2)).hom =
          (eα (k + 1)).hom ≫ biprod.desc (biprod.lift (-((mappingCone hω hn f).dAt (k + 2)))
              ((octAlpha hω hn f g).at (k + 2)))
            (biprod.lift 0 ((mappingCone hω hn (f ≫ g)).dAt (k + 1))) := by
        dsimp only [eα]; rw [← Iso.inv_comp_eq]; exact evalD_mappingCone hω hn _ (k + 1)
      have hdf : (ef (k + 1)).inv ≫ (mappingCone hω hn f).dAt (k + 1) =
          biprod.desc (biprod.lift (-(X.dAt (k + 2))) (f.at (k + 2)))
            (biprod.lift 0 (Y.dAt (k + 1))) ≫ (ef (k + 2)).inv := by
        dsimp only [ef]; rw [Iso.eq_comp_inv, Category.assoc]; exact evalD_mappingCone hω hn f _
      have hα1 : (ef (k + 1)).inv ≫ (octAlpha hω hn f g).at (k + 1) =
          biprod.map (𝟙 (X.evalAt (k + 2))) (g.at (k + 1)) ≫ (efg (k + 1)).inv := by
        dsimp only [ef, efg]; rw [Iso.eq_comp_inv, Category.assoc]; exact octAlpha_at hω hn f g _
      have hα2 : (octAlpha hω hn f g).at (k + 2) ≫ (efg (k + 2)).hom =
          (ef (k + 2)).hom ≫ biprod.map (𝟙 (X.evalAt (k + 3))) (g.at (k + 2)) := by
        dsimp only [ef, efg]; rw [← Iso.inv_comp_eq]; exact octAlpha_at hω hn f g (k + 2)
      have hdfg : (mappingCone hω hn (f ≫ g)).dAt (k + 1) ≫ (efg (k + 2)).hom =
          (efg (k + 1)).hom ≫ biprod.desc (biprod.lift (-(X.dAt (k + 2))) (Hom.at (f ≫ g) (k + 2)))
            (biprod.lift 0 (Z.dAt (k + 1))) := by
        dsimp only [efg]; rw [← Iso.inv_comp_eq]; exact evalD_mappingCone hω hn (f ≫ g) (k + 1)
      have hR1 : ((eα (k + 1)).inv ≫ (((eα (k + 1)).hom ≫ biprod.snd ≫ (efg (k + 1)).hom ≫
          biprod.fst ≫ biprod.inl ≫ (ef (k + 1)).inv ≫ biprod.inl ≫ (eα k).inv) ≫
            (mappingCone hω hn (octAlpha hω hn f g)).dAt k)) ≫ (eα (k + 1)).hom =
          biprod.snd ≫ (efg (k + 1)).hom ≫ biprod.fst ≫
            biprod.lift (biprod.lift (X.dAt (k + 2)) (-(f.at (k + 2))) ≫ (ef (k + 2)).inv)
              (biprod.inl ≫ (efg (k + 1)).inv) := by
        dsimp only [eα, ef, efg] at hdf hα1 ⊢
        simp only [Category.assoc, Iso.inv_hom_id_assoc, hdα1, biprod.inl_desc]
        congr 3; apply biprod.hom_ext
        · rw [Category.assoc, Category.assoc, biprod.lift_fst, biprod.lift_fst,
            Preadditive.comp_neg, Preadditive.comp_neg, hdf, biprod.inl_desc_assoc,
            ← Preadditive.neg_comp]; congr 1; apply biprod.hom_ext <;> simp
        · rw [Category.assoc, Category.assoc, biprod.lift_snd, biprod.lift_snd, hα1,
            biprod.inl_map_assoc, Category.id_comp]
      have hR2 : ((eα (k + 1)).inv ≫ ((mappingCone hω hn (octAlpha hω hn f g)).dAt (k + 1) ≫
          (eα (k + 2)).hom ≫ biprod.snd ≫ (efg (k + 2)).hom ≫ biprod.fst ≫
            biprod.inl ≫ (ef (k + 2)).inv ≫ biprod.inl ≫ (eα (k + 1)).inv)) ≫ (eα (k + 1)).hom =
          biprod.desc ((ef (k + 2)).hom ≫ biprod.fst ≫ biprod.inl ≫ (ef (k + 2)).inv ≫ biprod.inl)
            ((efg (k + 1)).hom ≫ biprod.fst ≫ (-(X.dAt (k + 2))) ≫
              biprod.inl ≫ (ef (k + 2)).inv ≫ biprod.inl) := by
        dsimp only [eα, ef, efg] at hdα2 hα2 hdfg ⊢
        rw [← Category.assoc ((mappingCone hω hn (octAlpha hω hn f g)).dAt (k + 1)), hdα2]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
        apply biprod.hom_ext'
        · rw [biprod.inl_desc_assoc, biprod.lift_snd_assoc,
            ← Category.assoc ((octAlpha hω hn f g).at (k + 2)), hα2]
          simp only [Category.assoc, biprod.map_fst_assoc, Category.id_comp, biprod.inl_desc]
        · rw [biprod.inr_desc_assoc, biprod.lift_snd_assoc,
            ← Category.assoc ((mappingCone hω hn (f ≫ g)).dAt (k + 1)), hdfg, biprod.inr_desc]
          simp only [Category.assoc]; congr 1; apply biprod.hom_ext' <;> simp
      dsimp only [eα, ef, efg] at hLHS hR1 hR2 ⊢; rw [hLHS, hR1, hR2]
      apply biprod.hom_ext
      on_goal 1 => rw [← cancel_mono (mappingConeEvalAtIso hω hn f (k + 2)).hom]
      on_goal 2 => rw [← cancel_mono (mappingConeEvalAtIso hω hn (f ≫ g) (k + 1)).hom]
      all_goals
        apply biprod.hom_ext'
        on_goal 1 => rw [← cancel_epi (mappingConeEvalAtIso hω hn f (k + 2)).inv]
        on_goal 2 => rw [← cancel_epi (mappingConeEvalAtIso hω hn (f ≫ g) (k + 1)).inv]
        all_goals
          apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
            simp [-mappingConeEvalAtIso_hom_fst, -mappingConeEvalAtIso_hom_fst_assoc,
              -mappingConeEvalAtIso_hom_snd, -mappingConeEvalAtIso_hom_snd_assoc,
              -inl_mappingConeEvalAtIso_inv, -inl_mappingConeEvalAtIso_inv_assoc,
              -inr_mappingConeEvalAtIso_inv, -inr_mappingConeEvalAtIso_inv_assoc])

/-- Explicit diagonal homotopy `Homotopy (coneInr (octAlpha f g)) (octBeta f g ≫ octSigma f g)`
obtained by precomposing `homotopyIdOctTauSigma` with `coneInr (octAlpha f g)`. -/
noncomputable def homotopyConeInrOctSigma (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Homotopy (coneInr hω hn (octAlpha hω hn f g)) (octBeta hω hn f g ≫ octSigma hω hn f g) := by
  have h := (homotopyIdOctTauSigma hω hn f g).compLeft (coneInr hω hn (octAlpha hω hn f g))
  rwa [Category.comp_id, coneInr_comp_octTau_assoc] at h

/-- The isomorphism `Q(C_g) ≅ Q(C_{octAlpha f g})` in `NFoldHomotopyCategory T ω n` induced by
`octSigma` and `octTau`. -/
noncomputable def octSigmaQuotientIso (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (homotopyQuotientFunctor T ω n).obj (mappingCone hω hn g) ≅
      (homotopyQuotientFunctor T ω n).obj (mappingCone hω hn (octAlpha hω hn f g)) where
  hom := (homotopyQuotientFunctor T ω n).map (octSigma hω hn f g)
  inv := (homotopyQuotientFunctor T ω n).map (octTau hω hn f g)
  hom_inv_id := by
    rw [← (homotopyQuotientFunctor T ω n).map_comp, octSigma_comp_octTau,
      (homotopyQuotientFunctor T ω n).map_id]
  inv_hom_id := by
    rw [← (homotopyQuotientFunctor T ω n).map_comp, ← (homotopyQuotientFunctor T ω n).map_id,
      homotopyQuotientFunctor_map_eq_iff]; exact ⟨(homotopyIdOctTauSigma hω hn f g).symm⟩

/-- Explicit octahedral diagram datum on canonical mapping-cone right triangles for composable
morphisms `f : X ⟶ Y` and `g : Y ⟶ Z` in `NFoldFactorization T ω n`. -/
noncomputable def standardOctahedron (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    RightTriangulated.Octahedron (coneDistinguishedRightTriangles T ω n hω hn)
      ((homotopyQuotientFunctor T ω n).map_comp f g).symm (standardConeRightTriangle_mem hω hn f)
      (standardConeRightTriangle_mem hω hn g) (standardConeRightTriangle_mem hω hn (f ≫ g)) where
  m₁ := (homotopyQuotientFunctor T ω n).map (octAlpha hω hn f g)
  m₃ := (homotopyQuotientFunctor T ω n).map (octBeta hω hn f g)
  comm₁ := by
    rw [← (homotopyQuotientFunctor T ω n).map_comp, ← (homotopyQuotientFunctor T ω n).map_comp,
      coneInr_comp_octAlpha]
  comm₂ := by
    rw [← Category.assoc, ← (homotopyQuotientFunctor T ω n).map_comp, octAlpha_comp_coneFst]
  comm₃ := by rw [← (homotopyQuotientFunctor T ω n).map_comp, coneInr_comp_octBeta]
  comm₄ := by
    rw [Category.assoc, homotopySuspensionFunctor_map, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, ← Category.assoc, ← Category.assoc,
      ← (homotopyQuotientFunctor T ω n).map_comp, ← (homotopyQuotientFunctor T ω n).map_comp,
      octBeta_comp_coneFst]
  mem := ⟨mappingCone hω hn f, mappingCone hω hn (f ≫ g), octAlpha hω hn f g,
    ⟨RightTriangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (octSigmaQuotientIso hω hn f g)
      (by dsimp; simp)
      (by dsimp [octSigmaQuotientIso]; rw [Category.id_comp,
            ← (homotopyQuotientFunctor T ω n).map_comp, homotopyQuotientFunctor_map_eq_iff]
          exact ⟨(homotopyConeInrOctSigma hω hn f g).symm⟩)
      (by dsimp [octSigmaQuotientIso]; rw [CategoryTheory.Functor.map_id, Category.comp_id,
            Category.assoc, homotopySuspensionFunctor_map, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp, ← Category.assoc, ← Category.assoc,
            ← (homotopyQuotientFunctor T ω n).map_comp,
            ← (homotopyQuotientFunctor T ω n).map_comp, octSigma_comp_coneFst])⟩⟩

end Octahedron

section RightTriangulatedCategory
variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A]
  {T : A ⥤ A} [T.Additive] {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]

/-- Every contractible right triangle `(U, U, 0, 𝟙 U, 0, 0)` in `NFoldHomotopyCategory T ω n`
belongs to `coneDistinguishedRightTriangles`. -/
theorem contractible_mem_coneDistinguishedRightTriangles
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    (U : NFoldHomotopyCategory T ω n) :
    RightTriangle.contractible (homotopySuspensionFunctor T ω n hω hn) U ∈
      coneDistinguishedRightTriangles T ω n hω hn := by
  obtain ⟨X⟩ := U; have hz := isZero_homotopyQuotientFunctor_mappingCone_id hω hn X
  exact ⟨X, X, 𝟙 X, ⟨RightTriangle.isoMk _ _ (Iso.refl _) (Iso.refl _) hz.isoZero.symm
    (by dsimp; simp) (hz.eq_of_tgt _ _)
    ((isZero_zero (NFoldHomotopyCategory T ω n)).eq_of_src _ _)⟩⟩

/-- For every object `W : NFoldHomotopyCategory T ω n`, the right triangle `0 ⟶ W ⟶ W ⟶ 0`
belongs to `coneDistinguishedRightTriangles` (without any equivalence assumption on `T`). -/
theorem zero_id_mem_coneDistinguishedRightTriangles
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    (W : NFoldHomotopyCategory T ω n) :
    RightTriangle.mk (S := homotopySuspensionFunctor T ω n hω hn) (0 : 0 ⟶ W) (𝟙 W) 0 ∈
      coneDistinguishedRightTriangles T ω n hω hn := by
  obtain ⟨Y⟩ := W; let Z₀ : NFoldFactorization T ω n := zeroObj T ω n; let f₀ : Z₀ ⟶ Y := 0
  have hzQ₀ :=
    (homotopyQuotientFunctor T ω n).map_isZero (isZero_zeroObj (T := T) (ω := ω) (n := n))
  have hzS : ∀ j : Fin n, IsZero ((suspensionObj hω hn Z₀).obj j) := fun j ↦ by
    change IsZero (nextObj T Z₀.obj j); by_cases hlt : j.val + 1 < n
    · rw [nextObj_of_lt T Z₀.obj hlt]; exact isZero_zero A
    · rw [nextObj_of_not_lt T Z₀.obj hlt]; exact T.map_isZero (isZero_zero A)
  have hisoInr : IsIso (coneInr hω hn f₀) := by
    rw [NFoldFactorization.isIso_iff]; intro j; rw [coneInr_f]
    refine ⟨⟨biprod.snd, biprod.inr_snd, ?_⟩⟩
    apply biprod.hom_ext'
    · exact (hzS j).eq_of_src _ _
    · simp
  exact ⟨Z₀, Y, f₀, ⟨RightTriangle.isoMk _ _ ((isZero_zero _).iso hzQ₀) (Iso.refl _)
    (asIso ((homotopyQuotientFunctor T ω n).map (coneInr hω hn f₀)))
    ((isZero_zero _).eq_of_src _ _) (by dsimp)
    (((homotopySuspensionFunctor T ω n hω hn).map_isZero hzQ₀).eq_of_tgt _ _)⟩⟩

private lemma exact_hom_of_mem (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {Δ : RightTriangle (NFoldHomotopyCategory T ω n) (homotopySuspensionFunctor T ω n hω hn)}
    (hΔ : Δ ∈ coneDistinguishedRightTriangles T ω n hω hn)
    {W : NFoldHomotopyCategory T ω n} (k : Δ.obj₂ ⟶ W) (hk : Δ.mor₁ ≫ k = 0) :
    ∃ l : Δ.obj₃ ⟶ W, Δ.mor₂ ≫ l = k := by
  obtain ⟨l, hl₁, -⟩ := complete_coneDistinguished_morphism hω hn Δ
    (RightTriangle.mk (0 : 0 ⟶ W) (𝟙 W) 0) hΔ
    (zero_id_mem_coneDistinguishedRightTriangles hω hn W) 0 k (by simpa using hk)
  exact ⟨l, by simpa using hl₁⟩

private noncomputable def isoStandardConeOfMem
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) {Z : NFoldHomotopyCategory T ω n}
    {v : (homotopyQuotientFunctor T ω n).obj Y ⟶ Z}
    {w : Z ⟶ (homotopySuspensionFunctor T ω n hω hn).obj ((homotopyQuotientFunctor T ω n).obj X)}
    (hΔ : RightTriangle.mk ((homotopyQuotientFunctor T ω n).map f) v w ∈
      coneDistinguishedRightTriangles T ω n hω hn) :
    RightTriangle.mk ((homotopyQuotientFunctor T ω n).map f) v w ≅
      standardConeRightTriangle hω hn f := by
  let Δ₁ := RightTriangle.mk (S := homotopySuspensionFunctor T ω n hω hn)
    ((homotopyQuotientFunctor T ω n).map f) v w
  let Δ₂ := standardConeRightTriangle hω hn f
  have hΔ₂ := standardConeRightTriangle_mem hω hn f
  have hc := complete_coneDistinguished_morphism hω hn Δ₁ Δ₂ hΔ hΔ₂ (𝟙 _) (𝟙 _)
    (by dsimp [Δ₁, Δ₂]; rw [Category.comp_id, Category.id_comp])
  let c : Z ⟶ (homotopyQuotientFunctor T ω n).obj (mappingCone hω hn f) := hc.choose
  have hc₂ : v ≫ c = Δ₂.mor₂ := by simpa [Δ₁, Δ₂, c] using hc.choose_spec.1
  have hc₃ : w = c ≫ Δ₂.mor₃ := by simpa [Δ₁, Δ₂, c] using hc.choose_spec.2
  have hiso_c : IsIso c := by
    refine isIso_of_coyoneda_map_bijective c fun W ↦ ⟨?_, ?_⟩
    · intro x₁ x₂ hx; dsimp only at hx
      suffices hzero : ∀ x : (homotopyQuotientFunctor T ω n).obj (mappingCone hω hn f) ⟶ W,
          c ≫ x = 0 → x = 0 from
        sub_eq_zero.mp (hzero (x₁ - x₂) (by rw [Preadditive.comp_sub, hx, sub_self]))
      intro x hx0
      have h2x : Δ₂.mor₂ ≫ x = 0 := by rw [← hc₂, Category.assoc, hx0, comp_zero]
      obtain ⟨y, hy⟩ := exact_hom_of_mem hω hn
        (rotate_coneDistinguishedRightTriangles hω hn Δ₂ hΔ₂) x h2x
      have hy' : Δ₂.mor₃ ≫ y = x := hy
      have h3y : Δ₁.mor₃ ≫ y = 0 := by change w ≫ y = 0; rw [hc₃, Category.assoc, hy', hx0]
      obtain ⟨z, hz⟩ := exact_hom_of_mem hω hn
        (rotate_coneDistinguishedRightTriangles hω hn _
          (rotate_coneDistinguishedRightTriangles hω hn Δ₁ hΔ)) y h3y
      have hz' : (-(homotopySuspensionFunctor T ω n hω hn).map Δ₂.mor₁) ≫ z = y := hz
      have hsy : (homotopySuspensionFunctor T ω n hω hn).map Δ₂.mor₁ ≫ (-z) = y := by
        rw [Preadditive.comp_neg, ← Preadditive.neg_comp]; exact hz'
      have h31 := comp_mor₃_map_mor₁_zero_of_mem hω hn hΔ₂
      rw [← hy', ← hsy, ← Category.assoc, h31, zero_comp]
    · intro a
      have h1a : Δ₂.mor₁ ≫ (v ≫ a) = 0 := by
        have h12 := comp_mor₁_mor₂_zero_of_mem hω hn hΔ
        dsimp [Δ₁, Δ₂] at h12 ⊢; rw [← Category.assoc, h12, zero_comp]
      obtain ⟨x₀, hx₀⟩ := exact_hom_of_mem hω hn hΔ₂ (v ≫ a) h1a
      have hdiff : Δ₁.mor₂ ≫ (a - c ≫ x₀) = 0 := by
        dsimp [Δ₁, Δ₂] at hc₂ hx₀ ⊢; rw [Preadditive.comp_sub, ← Category.assoc, hc₂, hx₀, sub_self]
      obtain ⟨u, hu⟩ := exact_hom_of_mem hω hn
        (rotate_coneDistinguishedRightTriangles hω hn Δ₁ hΔ) (a - c ≫ x₀) hdiff
      have hu' : w ≫ u = a - c ≫ x₀ := hu
      refine ⟨x₀ + Δ₂.mor₃ ≫ u, ?_⟩
      dsimp only; rw [Preadditive.comp_add, ← Category.assoc c, ← hc₃, hu', add_sub_cancel]
  exact RightTriangle.isoMk Δ₁ Δ₂ (Iso.refl _) (Iso.refl _) (asIso c)
    (by dsimp [Δ₁, Δ₂]; simp) (by dsimp [Δ₁, Δ₂] at hc₂ ⊢; simpa using hc₂)
    (by dsimp [Δ₁, Δ₂] at hc₃ ⊢; simpa using hc₃)

/-- Octahedral axiom (RTR4) for arbitrary composable morphisms and right triangles in
`coneDistinguishedRightTriangles`. -/
theorem octahedron_coneDistinguishedRightTriangles
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : NFoldHomotopyCategory T ω n}
    {u₁₂ : X₁ ⟶ X₂} {u₂₃ : X₂ ⟶ X₃} {u₁₃ : X₁ ⟶ X₃} (comm : u₁₂ ≫ u₂₃ = u₁₃)
    {v₁₂ : X₂ ⟶ Z₁₂} {w₁₂ : Z₁₂ ⟶ (homotopySuspensionFunctor T ω n hω hn).obj X₁}
    (h₁₂ : RightTriangle.mk u₁₂ v₁₂ w₁₂ ∈ coneDistinguishedRightTriangles T ω n hω hn)
    {v₂₃ : X₃ ⟶ Z₂₃} {w₂₃ : Z₂₃ ⟶ (homotopySuspensionFunctor T ω n hω hn).obj X₂}
    (h₂₃ : RightTriangle.mk u₂₃ v₂₃ w₂₃ ∈ coneDistinguishedRightTriangles T ω n hω hn)
    {v₁₃ : X₃ ⟶ Z₁₃} {w₁₃ : Z₁₃ ⟶ (homotopySuspensionFunctor T ω n hω hn).obj X₁}
    (h₁₃ : RightTriangle.mk u₁₃ v₁₃ w₁₃ ∈ coneDistinguishedRightTriangles T ω n hω hn) :
    Nonempty (RightTriangulated.Octahedron (coneDistinguishedRightTriangles T ω n hω hn)
      comm h₁₂ h₂₃ h₁₃) := by
  obtain ⟨X⟩ := X₁; obtain ⟨Y⟩ := X₂; obtain ⟨Z⟩ := X₃
  obtain ⟨f, rfl⟩ := (homotopyQuotientFunctor T ω n).map_surjective u₁₂
  obtain ⟨g, rfl⟩ := (homotopyQuotientFunctor T ω n).map_surjective u₂₃
  have hu₁₃ : u₁₃ = (homotopyQuotientFunctor T ω n).map (f ≫ g) := by
    rw [← comm, (homotopyQuotientFunctor T ω n).map_comp]
  subst hu₁₃
  let e₁₂ := isoStandardConeOfMem hω hn f h₁₂; let e₂₃ := isoStandardConeOfMem hω hn g h₂₃
  let e₁₃ := isoStandardConeOfMem hω hn (f ≫ g) h₁₃; let o := standardOctahedron hω hn f g
  have ho₁ : (standardConeRightTriangle hω hn f).mor₂ ≫ o.m₁ =
      (homotopyQuotientFunctor T ω n).map g ≫ (standardConeRightTriangle hω hn (f ≫ g)).mor₂ :=
    o.comm₁
  have ho₂ : o.m₁ ≫ (standardConeRightTriangle hω hn (f ≫ g)).mor₃ =
      (standardConeRightTriangle hω hn f).mor₃ := o.comm₂
  have ho₃ : (standardConeRightTriangle hω hn (f ≫ g)).mor₂ ≫ o.m₃ =
      (standardConeRightTriangle hω hn g).mor₂ := o.comm₃
  have ho₄ : (standardConeRightTriangle hω hn (f ≫ g)).mor₃ ≫
      (homotopySuspensionFunctor T ω n hω hn).map ((homotopyQuotientFunctor T ω n).map f) =
      o.m₃ ≫ (standardConeRightTriangle hω hn g).mor₃ := o.comm₄
  refine ⟨⟨e₁₂.hom.hom₃ ≫ o.m₁ ≫ e₁₃.inv.hom₃, e₁₃.hom.hom₃ ≫ o.m₃ ≫ e₂₃.inv.hom₃,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hc₂ : v₁₂ ≫ e₁₂.hom.hom₃ = (standardConeRightTriangle hω hn f).mor₂ := by
      simpa [show e₁₂.hom.hom₂ = 𝟙 _ from rfl] using e₁₂.hom.comm₂
    have hc₂' : (standardConeRightTriangle hω hn (f ≫ g)).mor₂ ≫ e₁₃.inv.hom₃ = v₁₃ := by
      simpa [show e₁₃.inv.hom₂ = 𝟙 _ from rfl] using e₁₃.inv.comm₂
    rw [← Category.assoc v₁₂, hc₂, ← Category.assoc _ o.m₁, ho₁, Category.assoc, hc₂']
  · have hc₃ : (standardConeRightTriangle hω hn (f ≫ g)).mor₃ = e₁₃.inv.hom₃ ≫ w₁₃ := by
      simpa [show e₁₃.inv.hom₁ = 𝟙 _ from rfl] using e₁₃.inv.comm₃
    have hc₃' : w₁₂ = e₁₂.hom.hom₃ ≫ (standardConeRightTriangle hω hn f).mor₃ := by
      simpa [show e₁₂.hom.hom₁ = 𝟙 _ from rfl] using e₁₂.hom.comm₃
    exact (Category.assoc _ _ _).trans ((congrArg (e₁₂.hom.hom₃ ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (o.m₁ ≫ ·) hc₃.symm).trans ho₂))).trans hc₃'.symm)
  · have hc₂ : v₁₃ ≫ e₁₃.hom.hom₃ = (standardConeRightTriangle hω hn (f ≫ g)).mor₂ := by
      simpa [show e₁₃.hom.hom₂ = 𝟙 _ from rfl] using e₁₃.hom.comm₂
    have hc₂' : (standardConeRightTriangle hω hn g).mor₂ ≫ e₂₃.inv.hom₃ = v₂₃ := by
      simpa [show e₂₃.inv.hom₂ = 𝟙 _ from rfl] using e₂₃.inv.comm₂
    rw [← Category.assoc v₁₃, hc₂, ← Category.assoc _ o.m₃, ho₃, hc₂']
  · have hc₃ : w₁₃ = e₁₃.hom.hom₃ ≫ (standardConeRightTriangle hω hn (f ≫ g)).mor₃ := by
      simpa [show e₁₃.hom.hom₁ = 𝟙 _ from rfl] using e₁₃.hom.comm₃
    have hc₃' : (standardConeRightTriangle hω hn g).mor₃ = e₂₃.inv.hom₃ ≫ w₂₃ := by
      simpa [show e₂₃.inv.hom₁ = 𝟙 _ from rfl] using e₂₃.inv.comm₃
    calc w₁₃ ≫ (homotopySuspensionFunctor T ω n hω hn).map ((homotopyQuotientFunctor T ω n).map f)
        = (e₁₃.hom.hom₃ ≫ (standardConeRightTriangle hω hn (f ≫ g)).mor₃) ≫
            (homotopySuspensionFunctor T ω n hω hn).map ((homotopyQuotientFunctor T ω n).map f) :=
          congrArg (· ≫ _) hc₃
      _ = (e₁₃.hom.hom₃ ≫ o.m₃ ≫ e₂₃.inv.hom₃) ≫ w₂₃ := by
          rw [Category.assoc, ho₄, hc₃', Category.assoc, Category.assoc]
  · let i₁₂ : Z₁₂ ≅ (homotopyQuotientFunctor T ω n).obj (mappingCone hω hn f) :=
      { hom := e₁₂.hom.hom₃, inv := e₁₂.inv.hom₃ }
    let i₁₃ : Z₁₃ ≅ (homotopyQuotientFunctor T ω n).obj (mappingCone hω hn (f ≫ g)) :=
      { hom := e₁₃.hom.hom₃, inv := e₁₃.inv.hom₃ }
    let i₂₃ : Z₂₃ ≅ (homotopyQuotientFunctor T ω n).obj (mappingCone hω hn g) :=
      { hom := e₂₃.hom.hom₃, inv := e₂₃.inv.hom₃ }
    refine isomorphic_coneDistinguishedRightTriangles hω hn _ o.mem _
      (RightTriangle.isoMk _ _ i₁₂ i₁₃ i₂₃
        (by dsimp [i₁₂, i₁₃]; rw [Category.assoc, Category.assoc, RightTriangle.inv_hom_id_hom₃]
            exact congrArg (e₁₂.hom.hom₃ ≫ ·) (Category.comp_id o.m₁))
        (by dsimp [i₁₃, i₂₃]; rw [Category.assoc, Category.assoc, RightTriangle.inv_hom_id_hom₃]
            exact congrArg (e₁₃.hom.hom₃ ≫ ·) (Category.comp_id o.m₃)) ?_)
    dsimp [i₁₂, i₂₃]
    have hc₃ : w₂₃ = e₂₃.hom.hom₃ ≫ (standardConeRightTriangle hω hn g).mor₃ := by
      simpa [show e₂₃.hom.hom₁ = 𝟙 _ from rfl] using e₂₃.hom.comm₃
    have hc₂ : v₁₂ ≫ e₁₂.hom.hom₃ = (standardConeRightTriangle hω hn f).mor₂ := by
      simpa [show e₁₂.hom.hom₂ = 𝟙 _ from rfl] using e₁₂.hom.comm₂
    rw [Category.assoc, ← (homotopySuspensionFunctor T ω n hω hn).map_comp, hc₂]
    exact (congrArg (· ≫ _) hc₃).trans (Category.assoc _ _ _)

/-- The homotopy category `NFoldHomotopyCategory T ω n` of `n`-fold `(A, T)`-factorizations of a
`T`-commuting natural transformation `ω : 𝟭 A ⟶ T` for even `n`, equipped with the suspension
functor `homotopySuspensionFunctor T ω n hω hn` and `coneDistinguishedRightTriangles T ω n hω hn`,
is a right triangulated category. -/
noncomputable instance instRightTriangulatedNFoldHomotopyCategory
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n) :
    RightTriangulated (NFoldHomotopyCategory T ω n) (homotopySuspensionFunctor T ω n hω hn) where
  distinguishedRightTriangles := coneDistinguishedRightTriangles T ω n hω hn
  isomorphic_distinguished := isomorphic_coneDistinguishedRightTriangles hω hn
  distinguished_cocone_rightTriangle := cocone_coneDistinguishedRightTriangles hω hn
  contractible_distinguished := contractible_mem_coneDistinguishedRightTriangles hω hn
  rotate_distinguished := rotate_coneDistinguishedRightTriangles hω hn
  complete_distinguished_morphism := complete_coneDistinguished_morphism hω hn
  octahedron := octahedron_coneDistinguishedRightTriangles hω hn

@[simp] theorem distinguishedRightTriangles_eq_coneDistinguishedRightTriangles
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n) :
    RightTriangulated.distinguishedRightTriangles (C := NFoldHomotopyCategory T ω n)
      (S := homotopySuspensionFunctor T ω n hω hn) =
      coneDistinguishedRightTriangles T ω n hω hn := rfl

end RightTriangulatedCategory

/-! ### Source-erratum counterexample and intended-domain non-vacuity witness -/

section CounterexamplesAndWitnesses

private def ratTwoZeroFactorization : NFoldFactorization (𝟭 (ModuleCat.{0} ℚ)) 0 2 where
  obj _ := ModuleCat.of ℚ ℚ; d _ := 0
  comp_d_eq_omega j := by
    rw [nFoldComp_eq_compEvalD, compEvalD_succ_left, evalD_of_lt _ _ _ j.isLt]; simp

private lemma not_isZero_ratTwoZeroFactorization :
    ¬ IsZero ((homotopyQuotientFunctor (𝟭 (ModuleCat.{0} ℚ)) 0 2).obj ratTwoZeroFactorization) := by
  intro hz; obtain ⟨h⟩ := (isZero_homotopyQuotientFunctor_obj_iff (𝟭 (ModuleCat.{0} ℚ)) 0 2 _).1 hz
  have hcomm := h.commSucc ⟨1, by decide⟩ (by decide : 0 < (1 : Fin 2).val)
  have hd0 : ratTwoZeroFactorization.d ⟨1 - 1, by decide⟩ = 0 := rfl
  have hd1 : ratTwoZeroFactorization.d ⟨1, by decide⟩ = 0 := rfl
  simp only [id_f, zero_f, sub_zero, hd0, hd1, zero_comp, comp_zero, add_zero] at hcomm
  have hcomm' : (𝟙 (ModuleCat.of ℚ ℚ) : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) = 0 := hcomm
  exact one_ne_zero (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomm') 1)

/-- Counterexample on genuine `2`-fold matrix factorizations over `ModuleCat.{0} ℚ` showing that
the literal block matrix `[[1, 0], [s^j, 0]] : C_{f₁} ⟶ C_{f₂}` with bottom-right entry `0` fails
to induce an isomorphism in `NFoldHomotopyCategory`, even when both `X` and `Y` are
non-contractible. -/
theorem exists_remark36_printed_matrix_not_isIso :
    ∃ (A : Type 1) (_ : Category.{0} A) (_ : Preadditive A) (_ : HasZeroObject A)
      (_ : HasBinaryBiproducts A)
      (hω : ∀ Z : A, (0 : 𝟭 A ⟶ 𝟭 A).app ((𝟭 A).obj Z) = (𝟭 A).map ((0 : 𝟭 A ⟶ 𝟭 A).app Z))
      (hn : Even 2) (X Y : NFoldFactorization (𝟭 A) 0 2) (f₁ f₂ : X ⟶ Y) (h : Homotopy f₁ f₂)
      (lam : mappingCone hω hn f₁ ⟶ mappingCone hω hn f₂),
      ¬ IsZero ((homotopyQuotientFunctor (𝟭 A) 0 2).obj X) ∧
      ¬ IsZero ((homotopyQuotientFunctor (𝟭 A) 0 2).obj Y) ∧
      (∀ j : Fin 2, lam.f j =
        biprod.desc (biprod.lift (𝟙 ((suspensionObj hω hn X).obj j)) (h.s j)) (biprod.lift 0 0)) ∧
      ¬ IsIso ((homotopyQuotientFunctor (𝟭 A) 0 2).map lam) := by
  let A := ModuleCat.{0} ℚ; have hn : Even 2 := ⟨1, rfl⟩
  have hω : ∀ Z : A, (0 : 𝟭 A ⟶ 𝟭 A).app ((𝟭 A).obj Z) = (𝟭 A).map ((0 : 𝟭 A ⟶ 𝟭 A).app Z) :=
    fun _ ↦ rfl
  let X : NFoldFactorization (𝟭 A) 0 2 := ratTwoZeroFactorization
  let h : Homotopy (0 : X ⟶ X) (0 : X ⟶ X) := Homotopy.refl 0
  let lam : mappingCone hω hn (0 : X ⟶ X) ⟶ mappingCone hω hn (0 : X ⟶ X) :=
    mappingConeBlock hω hn (0 : X ⟶ X) (0 : X ⟶ X)
      (fun j ↦ 𝟙 (nextObj (𝟭 A) X.obj j)) (fun _ ↦ 0) (fun j ↦ h.s j) (fun _ ↦ 0)
      (fun _ ↦ by simp) (fun _ ↦ by simp)
      (fun _ ↦ by simp [h, show (0 : X ⟶ X).f = fun _ ↦ 0 from rfl]) (fun _ ↦ by simp)
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, hω, hn, X, X, 0, 0, h,
    lam, not_isZero_ratTwoZeroFactorization, not_isZero_ratTwoZeroFactorization,
    fun _ ↦ rfl, fun hiso ↦ ?_⟩
  obtain ⟨mu, ⟨h1⟩, -⟩ := (isIso_homotopyQuotientFunctor_map_iff (𝟭 A) 0 2 lam).1 hiso
  let j₁ : Fin 2 := ⟨1, by decide⟩
  have hcd : ∀ i : Fin 2, (mappingCone hω hn (0 : X ⟶ X)).d i = 0 := fun i ↦ by
    change biprod.desc (biprod.lift (-nextMap (𝟭 A) X.d i) (nextMap (𝟭 A) (0 : X ⟶ X).f i))
      (biprod.lift 0 (X.d i)) ≫ (nextObjBiprodIso (𝟭 A) (nextObj (𝟭 A) X.obj) X.obj i).hom = 0
    have h0 : ∀ {P₁ P₂ Q₁ Q₂ : A}, biprod.desc (biprod.lift (0 : P₁ ⟶ Q₁) (0 : P₁ ⟶ Q₂))
        (biprod.lift (0 : P₂ ⟶ Q₁) (0 : P₂ ⟶ Q₂)) = 0 := fun {_ _ _ _} ↦ by
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
    rw [show X.d = fun _ ↦ 0 from rfl, show (0 : X ⟶ X).f = fun _ ↦ 0 from rfl,
      nextMap_zero, nextMap_zero, neg_zero, h0, zero_comp]
  have hcomm := h1.commSucc j₁ (by decide : 0 < j₁.val)
  simp only [hcd, zero_comp, comp_zero, add_zero, comp_f, id_f, sub_eq_zero] at hcomm
  have hzero : (coneInr hω hn (0 : X ⟶ X)).f j₁ ≫ lam.f j₁ = 0 :=
    (inr_comp_block _ _ _).trans zero_comp
  let sndC : (mappingCone hω hn (0 : X ⟶ X)).obj j₁ ⟶ X.obj j₁ := biprod.snd
  have hinr := congrArg (fun φ ↦ (coneInr hω hn (0 : X ⟶ X)).f j₁ ≫ φ ≫ sndC) hcomm
  simp only [← Category.assoc, hzero, zero_comp, Category.comp_id] at hinr
  change 0 = (biprod.inr : X.obj j₁ ⟶ (suspensionObj hω hn X).obj j₁ ⊞ X.obj j₁) ≫ biprod.snd
    at hinr
  rw [biprod.inr_snd] at hinr
  have hinr' : (0 : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) = 𝟙 (ModuleCat.of ℚ ℚ) := hinr
  exact one_ne_zero (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hinr'.symm) 1)

private noncomputable def ratZeroFunctorFactorization :
    NFoldFactorization (RightTriangulated.zeroFunctor (ModuleCat.{0} ℚ)) 0 2 where
  obj j := if j.val = 0 then 0 else ModuleCat.of ℚ ℚ; d _ := 0
  comp_d_eq_omega _ := (isZero_zero (ModuleCat.{0} ℚ)).eq_of_tgt _ _

private lemma not_isZero_ratZeroFunctorFactorization :
    ¬ IsZero ((homotopyQuotientFunctor (RightTriangulated.zeroFunctor (ModuleCat.{0} ℚ)) 0 2).obj
      ratZeroFunctorFactorization) := by
  intro hz; obtain ⟨h⟩ := (isZero_homotopyQuotientFunctor_obj_iff
    (RightTriangulated.zeroFunctor (ModuleCat.{0} ℚ)) 0 2 _).1 hz
  let j₁ : Fin 2 := ⟨1, by decide⟩
  have hcomm := h.commSucc j₁ (by decide : 0 < j₁.val)
  have hd0 : ratZeroFunctorFactorization.d ⟨j₁.val - 1, by decide⟩ = 0 := rfl
  have hd1 : ratZeroFunctorFactorization.d j₁ = 0 := rfl
  simp only [id_f, zero_f, sub_zero, hd0, hd1, zero_comp, comp_zero, add_zero] at hcomm
  have hcomm' : (𝟙 (ModuleCat.of ℚ ℚ) : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) = 0 := hcomm
  exact one_ne_zero (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomm') 1)

private lemma not_isEquivalence_ratZeroFunctor_homotopySuspension
    (hω : ∀ Z : ModuleCat.{0} ℚ,
      (0 : 𝟭 _ ⟶ RightTriangulated.zeroFunctor (ModuleCat.{0} ℚ)).app
        ((RightTriangulated.zeroFunctor (ModuleCat.{0} ℚ)).obj Z) =
      (RightTriangulated.zeroFunctor (ModuleCat.{0} ℚ)).map ((0 : 𝟭 _ ⟶ _).app Z))
    (hn : Even 2) :
    ¬ (homotopySuspensionFunctor (RightTriangulated.zeroFunctor (ModuleCat.{0} ℚ)) 0 2
        hω hn).IsEquivalence := by
  let T := RightTriangulated.zeroFunctor (ModuleCat.{0} ℚ); let Q := homotopyQuotientFunctor T 0 2
  let S := homotopySuspensionFunctor T 0 2 hω hn; let X := ratZeroFunctorFactorization
  intro heq
  obtain ⟨U, ⟨e⟩⟩ : ∃ U : NFoldHomotopyCategory T 0 2, Nonempty (S.obj U ≅ Q.obj X) :=
    ⟨S.objPreimage (Q.obj X), ⟨S.objObjPreimageIso (Q.obj X)⟩⟩
  obtain ⟨Z⟩ := U
  let e' : Q.obj (suspensionObj hω hn Z) ≅ Q.obj X :=
    eqToIso (homotopySuspensionFunctor_obj hω hn Z).symm ≪≫ e
  obtain ⟨v, hv⟩ := Q.map_surjective e'.inv; obtain ⟨u, hu⟩ := Q.map_surjective e'.hom
  have hvu : Q.map (v ≫ u) = Q.map (𝟙 X) := by rw [Q.map_comp, hv, hu, e'.inv_hom_id, Q.map_id]
  obtain ⟨h⟩ := (homotopyQuotientFunctor_map_eq_iff T 0 2).1 hvu
  let j₁ : Fin 2 := ⟨1, by decide⟩
  have hzS1 : IsZero ((suspensionObj hω hn Z).obj j₁) := by
    change IsZero (nextObj T Z.obj j₁)
    rw [nextObj_of_not_lt T Z.obj (by decide : ¬ j₁.val + 1 < 2)]
    exact isZero_zero (ModuleCat.{0} ℚ)
  have hvf1 : v.f j₁ = 0 := hzS1.eq_of_tgt _ _
  have hcomm := h.commSucc j₁ (by decide : 0 < j₁.val)
  have hd0 : X.d ⟨j₁.val - 1, by decide⟩ = 0 := rfl; have hd1 : X.d j₁ = 0 := rfl
  simp only [comp_f, hvf1, zero_comp, id_f, zero_sub, hd0, hd1, comp_zero, add_zero,
    neg_eq_zero] at hcomm
  have hcomm' : (𝟙 (ModuleCat.of ℚ ℚ) : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) = 0 := hcomm
  exact one_ne_zero (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomm') 1)

/-- Intended-domain non-vacuity and strict-generalization witness: on `ModuleCat.{0} ℚ` with the
constant zero endofunctor `T = zeroFunctor`, `NFoldHomotopyCategory T 0 2` is nontrivial and
right triangulated via `instRightTriangulatedNFoldHomotopyCategory`, whereas neither `T` nor
`homotopySuspensionFunctor T 0 2` is an equivalence of categories. -/
theorem exists_nontrivial_rightTriangulated_not_isEquivalence :
    ∃ (A : Type 1) (_ : Category.{0} A) (_ : Preadditive A) (_ : HasZeroObject A)
      (_ : HasBinaryBiproducts A) (T : A ⥤ A) (_ : T.Additive) (ω : 𝟭 A ⟶ T)
      (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even 2),
      ¬ T.IsEquivalence ∧ ¬ (homotopySuspensionFunctor T ω 2 hω hn).IsEquivalence ∧
      Nontrivial (NFoldHomotopyCategory T ω 2) ∧
      Nonempty (RightTriangulated (NFoldHomotopyCategory T ω 2)
        (homotopySuspensionFunctor T ω 2 hω hn)) := by
  let A := ModuleCat.{0} ℚ; let T := RightTriangulated.zeroFunctor A; have hn : Even 2 := ⟨1, rfl⟩
  have hω : ∀ Z : A, (0 : 𝟭 A ⟶ T).app (T.obj Z) = T.map ((0 : 𝟭 A ⟶ T).app Z) :=
    fun _ ↦ (isZero_zero A).eq_of_tgt _ _
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, T, inferInstance, 0,
    hω, hn, RightTriangulated.not_isEquivalence_zeroFunctor_moduleCat_rat,
    not_isEquivalence_ratZeroFunctor_homotopySuspension hω hn, ?_,
    ⟨instRightTriangulatedNFoldHomotopyCategory hω hn⟩⟩
  exact ⟨⟨(homotopyQuotientFunctor T 0 2).obj ratZeroFunctorFactorization, 0,
    fun heq ↦ not_isZero_ratZeroFunctorFactorization (heq ▸ isZero_zero _)⟩⟩

end CounterexamplesAndWitnesses

end NFoldFactorization

end Papers.arxiv_2511_21379
