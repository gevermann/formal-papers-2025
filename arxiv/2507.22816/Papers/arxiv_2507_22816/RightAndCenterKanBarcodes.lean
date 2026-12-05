module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreya Arya, Justin Curry, "Kan
   Approximations of the Persistent Homology Transform", arXiv:2507.22816,
   https://arxiv.org/abs/2507.22816. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2507_22816.DiskBarcodes

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.IsConnected

/-!
# Right Kan, Center Kan, and Bipartite Cokernel Barcodes on $\mathbb{D}^2$

This module formalizes under standard Lean axioms the explicit bipartite cokernel realization at
$(e^{i\pi/2}, -\pi/6)$ together with the strict and capped right and center Kan persistence
module decompositions of $\mathrm{PHT}_0^\Theta(\mathbb{D}^2)$ from $A_6$ at the north pole
$w = e^{i\pi/2}$, following Sections 3.2–3.3 (Examples 3.5, 3.8, and 3.9) of Shreya Arya and
Justin Curry, *Kan Approximations of the Persistent Homology Transform* (`arXiv:2507.22816`).

## Main declarations

- `Papers.arxiv_2507_22816.diskFourObjPaperMatrix`,
  `Papers.arxiv_2507_22816.diskFourObjCoequalizerMatrix`,
  `Papers.arxiv_2507_22816.diskFourObjPaperWMap`,
  `Papers.arxiv_2507_22816.diskFourObjCoequalizerMap`,
  `Papers.arxiv_2507_22816.cokernelDiskFourObjPaperWIso`,
  `Papers.arxiv_2507_22816.colimitFourObjIsoCokernelCoequalizer`,
  `Papers.arxiv_2507_22816.diskFourObjPaperW_comp_sum_ne_zero`: explicit $2 \times 2$ matrix
  cokernels `≅ ModuleCat.of 𝓀 𝓀`, canonical bipartite colimit identification, and characteristic
  sign note for the unoriented matrix `[[1, 1], [1, 1]]`.
- `Papers.arxiv_2507_22816.strictRightKanPHTAngularDiskNorthIso`: strict right Kan barcode
  `intervalModule 𝓀 [-π, -π/6] ⊞ intervalModule 𝓀 (-π/2, -π/6]`.
- `Papers.arxiv_2507_22816.strictCenterKanPHTAngularDiskNorthIso`: strict center Kan barcode
  `intervalModule 𝓀 [-5π/6, -π/6]`.
- `Papers.arxiv_2507_22816.rightKanPHTAngularDiskNorthIso`: capped right Kan barcode
  `intervalModule 𝓀 Set.univ` on `Θ = [-π, 0]`.
- `Papers.arxiv_2507_22816.centerKanPHTAngularDiskNorthIso`: capped center Kan barcode
  `intervalModule 𝓀 [-5π/6, 0]`.

## Source correspondence

- Section 3.2, Example 3.5 (`\label{ex:disk_geod_left}`, lines 624–644):
  `diskFourObjPaperMatrix`, `diskFourObjCoequalizerMatrix`, `cokernelDiskFourObjPaperWIso`,
  `colimitFourObjIsoCokernelCoequalizer`, `leftKanPHTAngularDiskNorthNegPiDivSixIsoCokernelPaperW`.
- Section 3.3, Examples 3.8 & 3.9 (`\label{ex:right-Kan-disc}`,
  lines 709–728): `strictRightKanPHTAngularDiskNorthIso`,
  `strictCenterKanPHTAngularDiskNorthIso`, `rightKanPHTAngularDiskNorthIso`,
  `centerKanPHTAngularDiskNorthIso`.

## Formalization Notes

- Section 3.2, Example 3.5 (`\label{ex:disk_geod_left}`, lines 632–642, `arXiv:2507.22816`):
  the bipartite four-object diagram `L₁, L₂ ⇉ H₁, H₂` with identity transition maps yields
  canonical coequalizer matrix `[[1, 1], [-1, -1]]` (`diskFourObjCoequalizerMatrix`), whereas the
  text writes `W = [[1, 1], [1, 1]]` (`diskFourObjPaperMatrix`). Both cokernels are isomorphic to
  `ModuleCat.of 𝓀 𝓀`, though over a field with `(2 : 𝓀) ≠ 0` the canonical cocone map
  `[1, 1] : 𝓀² → 𝓀` does not vanish on `diskFourObjPaperWMap`
  (`diskFourObjPaperW_comp_sum_ne_zero`).
- Section 3.3, Examples 3.8 & 3.9 (`\label{ex:right-Kan-disc}`, lines
  709–728, `arXiv:2507.22816`): the Section 3.1 top-cap morphisms `(v, θ) ≤ (w, 0)` make the
  capped right Kan extension equal `[-π, 0]` (`rightKanPHTAngularDiskNorthIso`) and the capped
  center Kan extension equal `[-5π/6, 0]` (`centerKanPHTAngularDiskNorthIso`); omitting those
  top-cap morphisms (`StrictSpaceTime`) recovers `[-π, -π/6] ⊕ (-π/2, -π/6]`
  (`strictRightKanPHTAngularDiskNorthIso`) and `[-5π/6, -π/6]`
  (`strictCenterKanPHTAngularDiskNorthIso`).
-/

public section

open CategoryTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2507_22816

noncomputable section

universe u

/-! ### Section 1: Local Zero and Isomorphism Helpers -/

private lemma isZero_of_id_eq_zero_rc {C : Type*} [Category* C] [Limits.HasZeroMorphisms C]
    {X : C} (h0 : (𝟙 X : X ⟶ X) = 0) : Limits.IsZero X :=
  ⟨fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by change f = 0; rw [← Category.id_comp f, h0, Limits.zero_comp]⟩⟩,
    fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by change f = 0; rw [← Category.comp_id f, h0, Limits.comp_zero]⟩⟩⟩

private lemma isZero_limit_of_isEmpty_rc {J : Type} [SmallCategory J] {C : Type*}
    [Category* C] [Limits.HasZeroMorphisms C] [Limits.HasLimitsOfSize.{0, 0} C]
    (hEmp : IsEmpty J) (D : J ⥤ C) : Limits.IsZero (Limits.limit D) :=
  isZero_of_id_eq_zero_rc <| Limits.limit.hom_ext fun j ↦ hEmp.elim j

private lemma isZero_image_of_isZero_src {C : Type*} [Category* C] [Abelian C]
    {X Y : C} (f : X ⟶ Y) (hX : Limits.IsZero X) : Limits.IsZero (Limits.image f) := by
  have hpi : Limits.factorThruImage f = 0 := hX.eq_of_src _ _
  have h0 : (0 : Limits.image f ⟶ Limits.image f) = 𝟙 _ := by
    rw [← cancel_epi (Limits.factorThruImage f), Limits.comp_zero, Category.comp_id, hpi]
  exact isZero_of_id_eq_zero_rc h0.symm

private lemma isZero_image_of_isZero_tgt {C : Type*} [Category* C] [Abelian C]
    {X Y : C} (f : X ⟶ Y) (hY : Limits.IsZero Y) : Limits.IsZero (Limits.image f) := by
  have hι : Limits.image.ι f = 0 := hY.eq_of_tgt _ _
  have h0 : (0 : Limits.image f ⟶ Limits.image f) = 𝟙 _ := by
    rw [← cancel_mono (Limits.image.ι f), Limits.zero_comp, Category.id_comp, hι]
  exact isZero_of_id_eq_zero_rc h0.symm

/-! ### Section 2: Bipartite Cokernel Matrices at $(e^{i\pi/2}, -\pi/6)$ -/

section BipartiteCokernel

/-- Unoriented all-ones $2 \times 2$ matrix `[[1, 1], [1, 1]]` for the four-object bipartite
diagram. -/
def diskFourObjPaperMatrix (𝓀 : Type u) [Field 𝓀] : Matrix (Fin 2) (Fin 2) 𝓀 :=
  Matrix.of fun _ _ ↦ 1

lemma diskFourObjPaperMatrix_apply (𝓀 : Type u) [Field 𝓀] (i j : Fin 2) :
    diskFourObjPaperMatrix 𝓀 i j = 1 := by rfl

/-- Canonical bipartite coequalizer matrix `[[1, 1], [-1, -1]]` for `L₁, L₂ ⇉ H₁, H₂`. -/
def diskFourObjCoequalizerMatrix (𝓀 : Type u) [Field 𝓀] : Matrix (Fin 2) (Fin 2) 𝓀 :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else -1

lemma diskFourObjCoequalizerMatrix_apply (𝓀 : Type u) [Field 𝓀] (i j : Fin 2) :
    diskFourObjCoequalizerMatrix 𝓀 i j = if i = 0 then 1 else -1 := by rfl

/-- Linear morphism `W : 𝓀² ⟶ 𝓀²` induced by `diskFourObjPaperMatrix 𝓀`. -/
def diskFourObjPaperWMap (𝓀 : Type u) [Field 𝓀] :
    ModuleCat.of 𝓀 (Fin 2 → 𝓀) ⟶ ModuleCat.of 𝓀 (Fin 2 → 𝓀) :=
  ModuleCat.ofHom (Matrix.mulVecLin (diskFourObjPaperMatrix 𝓀))

/-- Linear morphism `W_coeq : 𝓀² ⟶ 𝓀²` induced by `diskFourObjCoequalizerMatrix 𝓀`. -/
def diskFourObjCoequalizerMap (𝓀 : Type u) [Field 𝓀] :
    ModuleCat.of 𝓀 (Fin 2 → 𝓀) ⟶ ModuleCat.of 𝓀 (Fin 2 → 𝓀) :=
  ModuleCat.ofHom (Matrix.mulVecLin (diskFourObjCoequalizerMatrix 𝓀))

private lemma diskFourObjPaperWMap_apply (𝓀 : Type u) [Field 𝓀] (v : Fin 2 → 𝓀) (i : Fin 2) :
    diskFourObjPaperWMap 𝓀 v i = v 0 + v 1 := by
  change Matrix.mulVec (diskFourObjPaperMatrix 𝓀) v i = v 0 + v 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, diskFourObjPaperMatrix_apply]

private lemma diskFourObjCoequalizerMap_apply (𝓀 : Type u) [Field 𝓀] (v : Fin 2 → 𝓀) :
    diskFourObjCoequalizerMap 𝓀 v 0 = v 0 + v 1 ∧
      diskFourObjCoequalizerMap 𝓀 v 1 = -(v 0 + v 1) := by
  change Matrix.mulVec (diskFourObjCoequalizerMatrix 𝓀) v 0 = v 0 + v 1 ∧
    Matrix.mulVec (diskFourObjCoequalizerMatrix 𝓀) v 1 = -(v 0 + v 1)
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, diskFourObjCoequalizerMatrix_apply]

/-- Canonical isomorphism `Limits.cokernel (diskFourObjPaperWMap 𝓀) ≅ ModuleCat.of 𝓀 𝓀`. -/
def cokernelDiskFourObjPaperWIso (𝓀 : Type u) [Field 𝓀] :
    Limits.cokernel (diskFourObjPaperWMap 𝓀) ≅ ModuleCat.of 𝓀 𝓀 := by
  let π : ModuleCat.of 𝓀 (Fin 2 → 𝓀) ⟶ ModuleCat.of 𝓀 𝓀 :=
    ModuleCat.ofHom
      { toFun := fun v ↦ v 0 - v 1
        map_add' := fun u v ↦ by simp only [Pi.add_apply]; ring
        map_smul' := fun r v ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let s : ModuleCat.of 𝓀 𝓀 ⟶ ModuleCat.of 𝓀 (Fin 2 → 𝓀) :=
    ModuleCat.ofHom
      { toFun := fun r i ↦ if i = 0 then r else 0
        map_add' := fun a b ↦ by funext i; fin_cases i <;> simp
        map_smul' := fun a b ↦ by funext i; fin_cases i <;> simp }
  have hzero : diskFourObjPaperWMap 𝓀 ≫ π = 0 := by
    refine ModuleCat.hom_ext <| LinearMap.ext fun v ↦ ?_
    change diskFourObjPaperWMap 𝓀 v 0 - diskFourObjPaperWMap 𝓀 v 1 = 0
    rw [diskFourObjPaperWMap_apply, diskFourObjPaperWMap_apply, sub_self]
  refine
    { hom := Limits.cokernel.desc (diskFourObjPaperWMap 𝓀) π hzero
      inv := s ≫ Limits.cokernel.π (diskFourObjPaperWMap 𝓀)
      hom_inv_id := by
        rw [← cancel_epi (Limits.cokernel.π (diskFourObjPaperWMap 𝓀)), ← Category.assoc,
          Limits.cokernel.π_desc, Category.comp_id]
        refine ModuleCat.hom_ext <| LinearMap.ext fun v ↦ ?_
        let w : Fin 2 → 𝓀 := fun i ↦ if i = 0 then v 1 else 0
        have hdiff : v - s (π v) = diskFourObjPaperWMap 𝓀 w := by
          funext i; fin_cases i
          · change v 0 - (v 0 - v 1) = diskFourObjPaperWMap 𝓀 w 0
            rw [diskFourObjPaperWMap_apply]; simp [w]
          · change v 1 - 0 = diskFourObjPaperWMap 𝓀 w 1
            rw [diskFourObjPaperWMap_apply]; simp [w]
        have hcond := congrArg (fun m ↦ m w) (Limits.cokernel.condition (diskFourObjPaperWMap 𝓀))
        change (Limits.cokernel.π (diskFourObjPaperWMap 𝓀)) (s (π v)) =
          (Limits.cokernel.π (diskFourObjPaperWMap 𝓀)) v
        have heq := congrArg (Limits.cokernel.π (diskFourObjPaperWMap 𝓀)) hdiff
        rw [map_sub] at heq
        have hw0 : (Limits.cokernel.π (diskFourObjPaperWMap 𝓀)) (diskFourObjPaperWMap 𝓀 w) = 0 :=
          hcond
        rw [hw0, sub_eq_zero] at heq; exact heq.symm
      inv_hom_id := by
        rw [Category.assoc, Limits.cokernel.π_desc]
        refine ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
        change π (s r) = r; simp [π, s] }

/-- Canonical isomorphism `Limits.cokernel (diskFourObjCoequalizerMap 𝓀) ≅ ModuleCat.of 𝓀 𝓀`. -/
def cokernelDiskFourObjCoequalizerIso (𝓀 : Type u) [Field 𝓀] :
    Limits.cokernel (diskFourObjCoequalizerMap 𝓀) ≅ ModuleCat.of 𝓀 𝓀 := by
  let π : ModuleCat.of 𝓀 (Fin 2 → 𝓀) ⟶ ModuleCat.of 𝓀 𝓀 :=
    ModuleCat.ofHom
      { toFun := fun v ↦ v 0 + v 1
        map_add' := fun u v ↦ by simp only [Pi.add_apply]; ring
        map_smul' := fun r v ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let s : ModuleCat.of 𝓀 𝓀 ⟶ ModuleCat.of 𝓀 (Fin 2 → 𝓀) :=
    ModuleCat.ofHom
      { toFun := fun r i ↦ if i = 0 then r else 0
        map_add' := fun a b ↦ by funext i; fin_cases i <;> simp
        map_smul' := fun a b ↦ by funext i; fin_cases i <;> simp }
  have hzero : diskFourObjCoequalizerMap 𝓀 ≫ π = 0 := by
    refine ModuleCat.hom_ext <| LinearMap.ext fun v ↦ ?_
    change diskFourObjCoequalizerMap 𝓀 v 0 + diskFourObjCoequalizerMap 𝓀 v 1 = 0
    obtain ⟨h0, h1⟩ := diskFourObjCoequalizerMap_apply 𝓀 v; rw [h0, h1, add_neg_cancel]
  refine
    { hom := Limits.cokernel.desc (diskFourObjCoequalizerMap 𝓀) π hzero
      inv := s ≫ Limits.cokernel.π (diskFourObjCoequalizerMap 𝓀)
      hom_inv_id := by
        rw [← cancel_epi (Limits.cokernel.π (diskFourObjCoequalizerMap 𝓀)), ← Category.assoc,
          Limits.cokernel.π_desc, Category.comp_id]
        refine ModuleCat.hom_ext <| LinearMap.ext fun v ↦ ?_
        let w : Fin 2 → 𝓀 := fun i ↦ if i = 0 then -v 1 else 0
        have hdiff : v - s (π v) = diskFourObjCoequalizerMap 𝓀 w := by
          obtain ⟨h0, h1⟩ := diskFourObjCoequalizerMap_apply 𝓀 w
          funext i; fin_cases i
          · change v 0 - (v 0 + v 1) = diskFourObjCoequalizerMap 𝓀 w 0; rw [h0]; simp [w]
          · change v 1 - 0 = diskFourObjCoequalizerMap 𝓀 w 1; rw [h1]; simp [w]
        have hcond :=
          congrArg (fun m ↦ m w) (Limits.cokernel.condition (diskFourObjCoequalizerMap 𝓀))
        change (Limits.cokernel.π (diskFourObjCoequalizerMap 𝓀)) (s (π v)) =
          (Limits.cokernel.π (diskFourObjCoequalizerMap 𝓀)) v
        have heq := congrArg (Limits.cokernel.π (diskFourObjCoequalizerMap 𝓀)) hdiff
        rw [map_sub] at heq
        have hw0 : (Limits.cokernel.π (diskFourObjCoequalizerMap 𝓀))
            (diskFourObjCoequalizerMap 𝓀 w) = 0 := hcond
        rw [hw0, sub_eq_zero] at heq; exact heq.symm
      inv_hom_id := by
        rw [Category.assoc, Limits.cokernel.π_desc]
        refine ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
        change π (s r) = r; simp [π, s] }

/-- Explicit canonical isomorphism between `(leftKanPHTAngular ... northDir).obj (-π/6)` and
`Limits.cokernel (diskFourObjCoequalizerMap 𝓀)`. -/
def colimitFourObjIsoCokernelCoequalizer (𝓀 : Type u) [Field 𝓀] :
    (leftKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0
      sixthRootSample northDir).obj angNegPiDivSix ≅
      Limits.cokernel (diskFourObjCoequalizerMap 𝓀) :=
  leftKanPHTAngularDiskNorthNegPiDivSixIso 𝓀 ≪≫ (cokernelDiskFourObjCoequalizerIso 𝓀).symm

/-- Equivalence between `(leftKanPHTAngular ... northDir).obj (-π/6)` and
`Limits.cokernel (diskFourObjPaperWMap 𝓀)`, as both identify with `ModuleCat.of 𝓀 𝓀`. -/
def leftKanPHTAngularDiskNorthNegPiDivSixIsoCokernelPaperW (𝓀 : Type u) [Field 𝓀] :
    (leftKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0
      sixthRootSample northDir).obj angNegPiDivSix ≅
      Limits.cokernel (diskFourObjPaperWMap 𝓀) :=
  leftKanPHTAngularDiskNorthNegPiDivSixIso 𝓀 ≪≫ (cokernelDiskFourObjPaperWIso 𝓀).symm

/-- Over any field `𝓀` with `(2 : 𝓀) ≠ 0`, the canonical augmentation sum
`sumMap : (v₀, v₁) ↦ v₀ + v₁` vanishes on `diskFourObjCoequalizerMap 𝓀` and does not vanish on
`diskFourObjPaperWMap 𝓀`. -/
theorem diskFourObjPaperW_comp_sum_ne_zero (𝓀 : Type u) [Field 𝓀] (h2 : (2 : 𝓀) ≠ 0) :
    let sumMap : ModuleCat.of 𝓀 (Fin 2 → 𝓀) ⟶ ModuleCat.of 𝓀 𝓀 :=
      ModuleCat.ofHom
        { toFun := fun v ↦ v 0 + v 1
          map_add' := fun u v ↦ by simp only [Pi.add_apply]; ring
          map_smul' := fun r v ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    diskFourObjCoequalizerMap 𝓀 ≫ sumMap = 0 ∧
      diskFourObjPaperWMap 𝓀 ≫ sumMap ≠ 0 := by
  intro sumMap
  refine ⟨?_, ?_⟩
  · refine ModuleCat.hom_ext <| LinearMap.ext fun v ↦ ?_
    obtain ⟨h0, h1⟩ := diskFourObjCoequalizerMap_apply 𝓀 v
    change diskFourObjCoequalizerMap 𝓀 v 0 + diskFourObjCoequalizerMap 𝓀 v 1 = 0
    rw [h0, h1, add_neg_cancel]
  · intro heq
    let v₀ : Fin 2 → 𝓀 := Fin.cases 1 (fun _ ↦ 0)
    have hval := congrArg (fun m : ModuleCat.of 𝓀 (Fin 2 → 𝓀) ⟶ ModuleCat.of 𝓀 𝓀 ↦ m v₀) heq
    change diskFourObjPaperWMap 𝓀 v₀ 0 + diskFourObjPaperWMap 𝓀 v₀ 1 = 0 at hval
    rw [diskFourObjPaperWMap_apply, diskFourObjPaperWMap_apply] at hval
    have hv0 : v₀ 0 = 1 := rfl
    have hv1 : v₀ 1 = 0 := rfl
    rw [hv0, hv1, add_zero, ← two_mul, mul_one] at hval
    exact h2 hval

end BipartiteCokernel

/-! ### Section 3: Strict Future Light-Cone Geometry and Strict Right/Center Kan Barcodes -/

section StrictKanBarcodes

private abbrev strictNorthL :
    StrictSpaceTime ↥(geodesicSpherePreimage sixthRootSample) angularInterval ⥤
      StrictSpaceTime (GeodesicSphere 2) angularInterval :=
  strictSpaceTimeIncl (geodesicSpherePreimage sixthRootSample) angularInterval

private lemma strictFutureCone_empty_of_gt (θ : ↥angularInterval) (hθ : -Real.pi / 6 < (θ : ℝ)) :
    IsEmpty (StructuredArrow (⟨⟨northDir⟩, θ⟩ : StrictSpaceTime (GeodesicSphere 2) angularInterval)
      strictNorthL) where
  false g := by
    have hle : (θ : ℝ) + geodesicSphereDist northDir g.right.dir.1.toSphereDir ≤
        (g.right.param : ℝ) := by
      simpa [dist_geodesicSphere] using g.hom.le
    obtain ⟨k, hk⟩ := g.right.dir.2
    rw [geodesicSphereDist_comm, ← hk] at hle
    have hmin := pi_div_six_le_geodesicSphereDist_sixthRootDir_northDir k
    linarith [g.right.param.2.2]

private lemma strictRightKan_isZero_of_gt (𝓀 : Type u) [Field 𝓀] (θ : ↥angularInterval)
    (hθ : -Real.pi / 6 < (θ : ℝ)) :
    Limits.IsZero ((strictRightKanPHTAngular 𝓀
      (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0 sixthRootSample northDir).obj θ) :=
  isZero_limit_of_isEmpty_rc (strictFutureCone_empty_of_gt θ hθ) _

private lemma strictFutureCone_dir_of_gt_neg_pi_div_two (θ : ↥angularInterval)
    (hθ : -Real.pi / 2 < (θ : ℝ))
    (g : StructuredArrow (⟨⟨northDir⟩, θ⟩ : StrictSpaceTime (GeodesicSphere 2) angularInterval)
      strictNorthL) :
    g.right.dir = sixthRootGeodesicSample 1 ∨ g.right.dir = sixthRootGeodesicSample 2 := by
  have hpi := Real.pi_pos
  have hle : (θ : ℝ) + geodesicSphereDist g.right.dir.1.toSphereDir northDir ≤
      (g.right.param : ℝ) := by
    have h : (θ : ℝ) + dist (⟨northDir⟩ : GeodesicSphere 2) g.right.dir.1 ≤
        (g.right.param : ℝ) := g.hom.le
    rwa [dist_comm, dist_geodesicSphere] at h
  obtain ⟨k, hk⟩ := g.right.dir.2
  rw [← hk] at hle
  rcases fin6_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [geodesicSphereDist_sixthRootDir_zero_northDir] at hle; linarith [g.right.param.2.2]
  · left; exact Subtype.ext (GeodesicSphere.ext hk.symm)
  · right; exact Subtype.ext (GeodesicSphere.ext hk.symm)
  · rw [geodesicSphereDist_sixthRootDir_three_northDir] at hle; linarith [g.right.param.2.2]
  · rw [geodesicSphereDist_sixthRootDir_four_northDir] at hle; linarith [g.right.param.2.2]
  · rw [geodesicSphereDist_sixthRootDir_five_northDir] at hle; linarith [g.right.param.2.2]

private lemma strictFutureCone_no_cross_of_gt (θ : ↥angularInterval)
    (hθ : -Real.pi / 2 < (θ : ℝ))
    {g₁ g₂ : StructuredArrow (⟨⟨northDir⟩, θ⟩ : StrictSpaceTime (GeodesicSphere 2) angularInterval)
      strictNorthL}
    (f : g₁ ⟶ g₂) : g₁.right.dir = g₂.right.dir := by
  have hpi := Real.pi_pos
  have hle₁ : (θ : ℝ) + geodesicSphereDist g₁.right.dir.1.toSphereDir northDir ≤
      (g₁.right.param : ℝ) := by
    have h : (θ : ℝ) + dist (⟨northDir⟩ : GeodesicSphere 2) g₁.right.dir.1 ≤
        (g₁.right.param : ℝ) := g₁.hom.le
    rwa [dist_comm, dist_geodesicSphere] at h
  have hf : (g₁.right.param : ℝ) +
      geodesicSphereDist g₁.right.dir.1.toSphereDir g₂.right.dir.1.toSphereDir ≤
      (g₂.right.param : ℝ) := by
    simpa [Subtype.dist_eq, dist_geodesicSphere] using f.right.le
  rcases strictFutureCone_dir_of_gt_neg_pi_div_two θ hθ g₁ with hg₁ | hg₁ <;>
    rcases strictFutureCone_dir_of_gt_neg_pi_div_two θ hθ g₂ with hg₂ | hg₂
  · exact hg₁.trans hg₂.symm
  · rw [hg₁] at hle₁; rw [hg₁, hg₂] at hf
    simp only [sixthRootGeodesicSample_coe_toSphereDir,
      geodesicSphereDist_sixthRootDir_one_northDir,
      geodesicSphereDist_sixthRootDir_one_two] at hle₁ hf
    linarith [g₂.right.param.2.2]
  · rw [hg₁] at hle₁; rw [hg₁, hg₂] at hf
    simp only [sixthRootGeodesicSample_coe_toSphereDir,
      geodesicSphereDist_sixthRootDir_two_northDir,
      geodesicSphereDist_comm (sixthRootDir 2) (sixthRootDir 1),
      geodesicSphereDist_sixthRootDir_one_two] at hle₁ hf
    linarith [g₂.right.param.2.2]
  · exact hg₁.trans hg₂.symm

private def strictInitConePt (k : Fin 6)
    (hk : geodesicSphereDist (sixthRootDir k) northDir = Real.pi / 6)
    (θ : ↥angularInterval) (hθ : (θ : ℝ) ≤ -Real.pi / 6) :
    StructuredArrow (⟨⟨northDir⟩, θ⟩ : StrictSpaceTime (GeodesicSphere 2) angularInterval)
      strictNorthL :=
  StructuredArrow.mk
    (Y := (⟨sixthRootGeodesicSample k, ⟨(θ : ℝ) + Real.pi / 6,
      ⟨by linarith [θ.2.1, Real.pi_pos], by linarith⟩⟩⟩ :
        StrictSpaceTime ↥(geodesicSpherePreimage sixthRootSample) angularInterval))
    (homOfLE (by
      change (θ : ℝ) + dist (⟨northDir⟩ : GeodesicSphere 2) (sixthRootGeodesicSample k).1 ≤
        (θ : ℝ) + Real.pi / 6
      rw [dist_comm, dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir, hk]))

private def strictInitConePt₁ (θ : ↥angularInterval) (hθ : (θ : ℝ) ≤ -Real.pi / 6) :=
  strictInitConePt 1 geodesicSphereDist_sixthRootDir_one_northDir θ hθ

private def strictInitConePt₂ (θ : ↥angularInterval) (hθ : (θ : ℝ) ≤ -Real.pi / 6) :=
  strictInitConePt 2 geodesicSphereDist_sixthRootDir_two_northDir θ hθ

private def strictInitConePt_le_of_dir (k : Fin 6)
    (hk : geodesicSphereDist (sixthRootDir k) northDir = Real.pi / 6)
    (θ : ↥angularInterval) (hθ : (θ : ℝ) ≤ -Real.pi / 6)
    (g : StructuredArrow (⟨⟨northDir⟩, θ⟩ : StrictSpaceTime (GeodesicSphere 2) angularInterval)
      strictNorthL)
    (hg : g.right.dir = sixthRootGeodesicSample k) :
    strictInitConePt k hk θ hθ ⟶ g :=
  StructuredArrow.homMk (homOfLE (by
    change ((θ : ℝ) + Real.pi / 6) +
      dist (sixthRootGeodesicSample k) g.right.dir ≤ (g.right.param : ℝ)
    rw [Subtype.dist_eq, hg, dist_self, add_zero]
    have hcone : (θ : ℝ) + dist (⟨northDir⟩ : GeodesicSphere 2) g.right.dir.1 ≤
        (g.right.param : ℝ) := g.hom.le
    rw [dist_comm, dist_geodesicSphere, hg, sixthRootGeodesicSample_coe_toSphereDir, hk] at hcone
    exact hcone)) (Subsingleton.elim _ _)

private lemma strictFutureCone_isConnected_of_le_neg_pi_div_two (θ : ↥angularInterval)
    (hθ : (θ : ℝ) ≤ -Real.pi / 2) :
    IsConnected (StructuredArrow
      (⟨⟨northDir⟩, θ⟩ : StrictSpaceTime (GeodesicSphere 2) angularInterval) strictNorthL) := by
  have hpi := Real.pi_pos
  have hθ16 : (θ : ℝ) ≤ -Real.pi / 6 := by linarith
  let m₁ := strictInitConePt₁ θ hθ16
  let m₂ := strictInitConePt₂ θ hθ16
  let topDir : ∀ k : Fin 6, (θ : ℝ) + geodesicSphereDist (sixthRootDir k) northDir ≤ 0 →
      StructuredArrow (⟨⟨northDir⟩, θ⟩ : StrictSpaceTime (GeodesicSphere 2) angularInterval)
        strictNorthL := fun k hk ↦
    StructuredArrow.mk
      (Y := (⟨sixthRootGeodesicSample k, angularTop⟩ :
        StrictSpaceTime ↥(geodesicSpherePreimage sixthRootSample) angularInterval))
      (homOfLE (by
        change (θ : ℝ) + dist (⟨northDir⟩ : GeodesicSphere 2) (sixthRootGeodesicSample k).1 ≤ 0
        rwa [dist_comm, dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir]))
  let top₁ := topDir 1 (by rw [geodesicSphereDist_sixthRootDir_one_northDir]; linarith)
  let top₂ := topDir 2 (by rw [geodesicSphereDist_sixthRootDir_two_northDir]; linarith)
  have : Nonempty (StructuredArrow
      (⟨⟨northDir⟩, θ⟩ : StrictSpaceTime (GeodesicSphere 2) angularInterval) strictNorthL) := ⟨top₁⟩
  refine IsConnected.of_constant_of_preserves_morphisms fun {α} F hF u v ↦ ?_
  have hm₁₁ : F m₁ = F top₁ := hF (strictInitConePt_le_of_dir 1 _ θ hθ16 top₁ rfl)
  have hm₂₂ : F m₂ = F top₂ := hF (strictInitConePt_le_of_dir 2 _ θ hθ16 top₂ rfl)
  have hm₁₂ : F m₁ = F top₂ := hF <| StructuredArrow.homMk (homOfLE (by
    change ((θ : ℝ) + Real.pi / 6) +
      dist (sixthRootGeodesicSample 1) (sixthRootGeodesicSample 2) ≤ 0
    rw [Subtype.dist_eq, dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir,
      sixthRootGeodesicSample_coe_toSphereDir, geodesicSphereDist_sixthRootDir_one_two]; linarith))
    (Subsingleton.elim _ _)
  have htop₂₁ : F top₂ = F top₁ := hm₁₂.symm.trans hm₁₁
  have hm₂₁ : F m₂ = F top₁ := hm₂₂.trans htop₂₁
  have to_top₁ : ∀ g : StructuredArrow
      (⟨⟨northDir⟩, θ⟩ : StrictSpaceTime (GeodesicSphere 2) angularInterval) strictNorthL,
      F g = F top₁ := fun g ↦ by
    obtain ⟨k, hk⟩ := g.right.dir.2
    have hcone : (θ : ℝ) + geodesicSphereDist (sixthRootDir k) northDir ≤ 0 := by
      have h : (θ : ℝ) + dist (⟨northDir⟩ : GeodesicSphere 2) g.right.dir.1 ≤
          (g.right.param : ℝ) := g.hom.le
      rw [dist_comm, dist_geodesicSphere, ← hk] at h
      linarith [g.right.param.2.2]
    let gk := topDir k hcone
    have hgk : F g = F gk := hF <| StructuredArrow.homMk (homOfLE (by
      change (g.right.param : ℝ) +
        dist g.right.dir (sixthRootGeodesicSample k) ≤ 0
      rw [Subtype.dist_eq, dist_geodesicSphere, ← hk, sixthRootGeodesicSample_coe_toSphereDir,
        geodesicSphereDist_self, add_zero]
      exact g.right.param.2.2)) (Subsingleton.elim _ _)
    have mk_to_gk : ∀ (j : Fin 6) (hj : geodesicSphereDist (sixthRootDir j) northDir = Real.pi / 6),
        ((θ : ℝ) + Real.pi / 6) + geodesicSphereDist (sixthRootDir j) (sixthRootDir k) ≤ 0 →
        F (strictInitConePt j hj θ hθ16) = F gk := fun j hj hle ↦
      hF <| StructuredArrow.homMk (homOfLE (by
        change ((θ : ℝ) + Real.pi / 6) +
          dist (sixthRootGeodesicSample j) (sixthRootGeodesicSample k) ≤ 0
        rwa [Subtype.dist_eq, dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir,
          sixthRootGeodesicSample_coe_toSphereDir])) (Subsingleton.elim _ _)
    rcases fin6_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · refine hgk.trans ((mk_to_gk 1 geodesicSphereDist_sixthRootDir_one_northDir (by
        rw [geodesicSphereDist_comm, geodesicSphereDist_sixthRootDir_zero_one]
        linarith)).symm.trans hm₁₁)
    · exact hgk.trans ((mk_to_gk 1 geodesicSphereDist_sixthRootDir_one_northDir
        (by rw [geodesicSphereDist_self]; linarith)).symm.trans hm₁₁)
    · exact hgk.trans ((mk_to_gk 2 geodesicSphereDist_sixthRootDir_two_northDir
        (by rw [geodesicSphereDist_self]; linarith)).symm.trans hm₂₁)
    · refine hgk.trans ((mk_to_gk 2 geodesicSphereDist_sixthRootDir_two_northDir (by
        rw [geodesicSphereDist_comm, geodesicSphereDist_sixthRootDir_three_two]
        linarith)).symm.trans hm₂₁)
    · rw [geodesicSphereDist_sixthRootDir_four_northDir] at hcone
      refine hgk.trans ((mk_to_gk 2 geodesicSphereDist_sixthRootDir_two_northDir (by
        rw [geodesicSphereDist_comm, geodesicSphereDist_sixthRootDir_four_two]
        linarith)).symm.trans hm₂₁)
    · rw [geodesicSphereDist_sixthRootDir_five_northDir] at hcone
      refine hgk.trans ((mk_to_gk 1 geodesicSphereDist_sixthRootDir_one_northDir (by
        rw [geodesicSphereDist_comm, geodesicSphereDist_sixthRootDir_five_one]
        linarith)).symm.trans hm₁₁)
  exact (to_top₁ u).trans (to_top₁ v).symm

private def strictRightKanAugment (𝓀 : Type u) [Field 𝓀] (k : Fin 6)
    (hk : geodesicSphereDist (sixthRootDir k) northDir = Real.pi / 6)
    (θ : ↥angularInterval) (hθ : (θ : ℝ) ≤ -Real.pi / 6) :
    (strictRightKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0
      sixthRootSample northDir).obj θ ⟶ ModuleCat.of 𝓀 𝓀 :=
  Limits.limit.π (StructuredArrow.proj _ strictNorthL ⋙
    phtStrictGeodesicSubspaceFunctor 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
      0 sixthRootSample) (strictInitConePt k hk θ hθ) ≫
    (phtStrictGeodesicSubspaceDisk₀Iso 𝓀 sixthRootSample).hom.app
      (strictInitConePt k hk θ hθ).right

private lemma strictRightKanAugment_naturality (𝓀 : Type u) [Field 𝓀] (k : Fin 6)
    (hk : geodesicSphereDist (sixthRootDir k) northDir = Real.pi / 6)
    {θ₁ θ₂ : ↥angularInterval} (f : θ₁ ⟶ θ₂)
    (h₁ : (θ₁ : ℝ) ≤ -Real.pi / 6) (h₂ : (θ₂ : ℝ) ≤ -Real.pi / 6) :
    (strictRightKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0
      sixthRootSample northDir).map f ≫ strictRightKanAugment 𝓀 k hk θ₂ h₂ =
      strictRightKanAugment 𝓀 k hk θ₁ h₁ := by
  let S := strictSliceFunctor (Y := GeodesicSphere 2) (X := angularInterval) ⟨northDir⟩
  let G := phtStrictGeodesicSubspaceFunctor 𝓀
    (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0 sixthRootSample
  let η := phtStrictGeodesicSubspaceDisk₀Iso 𝓀 sixthRootSample
  let pt₂' : StructuredArrow (S.obj θ₁) strictNorthL :=
    (StructuredArrow.map (S.map f)).obj (strictInitConePt k hk θ₂ h₂)
  let φ : strictInitConePt k hk θ₁ h₁ ⟶ pt₂' :=
    StructuredArrow.homMk (homOfLE (by
      change ((θ₁ : ℝ) + Real.pi / 6) +
        dist (sixthRootGeodesicSample k) (sixthRootGeodesicSample k) ≤ (θ₂ : ℝ) + Real.pi / 6
      rw [Subtype.dist_eq, dist_self, add_zero]
      linarith [Subtype.coe_le_coe.mpr f.le])) (Subsingleton.elim _ _)
  have hlift : (strictRightKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
        0 sixthRootSample northDir).map f ≫
      Limits.limit.π (StructuredArrow.proj (S.obj θ₂) strictNorthL ⋙ G)
        (strictInitConePt k hk θ₂ h₂) =
      Limits.limit.π (StructuredArrow.proj (S.obj θ₁) strictNorthL ⋙ G) pt₂' := by
    change (strictNorthL.pointwiseRightKanExtension G).map (S.map f) ≫
      Limits.limit.π (StructuredArrow.proj (S.obj θ₂) strictNorthL ⋙ G)
        (strictInitConePt k hk θ₂ h₂) = _
    rw [Functor.pointwiseRightKanExtension_map]
    exact Limits.limit.lift_π _ _
  have hw : Limits.limit.π (StructuredArrow.proj (S.obj θ₁) strictNorthL ⋙ G)
        (strictInitConePt k hk θ₁ h₁) ≫ G.map φ.right =
      Limits.limit.π (StructuredArrow.proj (S.obj θ₁) strictNorthL ⋙ G) pt₂' :=
    Limits.limit.w (StructuredArrow.proj (S.obj θ₁) strictNorthL ⋙ G) φ
  have hnat := η.hom.naturality φ.right
  dsimp only [Functor.comp_obj, Functor.const_obj_obj, Functor.const_obj_map] at hnat
  rw [Category.comp_id] at hnat
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ η.hom.app (strictInitConePt k hk θ₂ h₂).right) hlift).trans
      ((congrArg (· ≫ η.hom.app pt₂'.right) hw.symm).trans
        ((Category.assoc _ _ _).trans
          (congrArg (Limits.limit.π (StructuredArrow.proj (S.obj θ₁) strictNorthL ⋙ G)
            (strictInitConePt k hk θ₁ h₁) ≫ ·) hnat))))

private lemma strictRightKanAugment_one_eq_two_of_le (𝓀 : Type u) [Field 𝓀]
    (θ : ↥angularInterval) (hθ : (θ : ℝ) ≤ -Real.pi / 2)
    (h16 : (θ : ℝ) ≤ -Real.pi / 6) :
    strictRightKanAugment 𝓀 1 geodesicSphereDist_sixthRootDir_one_northDir θ h16 =
      strictRightKanAugment 𝓀 2 geodesicSphereDist_sixthRootDir_two_northDir θ h16 := by
  let S := strictSliceFunctor (Y := GeodesicSphere 2) (X := angularInterval) ⟨northDir⟩
  have : IsConnected (StructuredArrow (S.obj θ) strictNorthL) :=
    strictFutureCone_isConnected_of_le_neg_pi_div_two θ hθ
  let G := phtStrictGeodesicSubspaceFunctor 𝓀
    (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0 sixthRootSample
  let η := phtStrictGeodesicSubspaceDisk₀Iso 𝓀 sixthRootSample
  refine constant_of_preserves_morphisms
    (fun w : StructuredArrow (S.obj θ) strictNorthL ↦
      Limits.limit.π (StructuredArrow.proj (S.obj θ) strictNorthL ⋙ G) w ≫ η.hom.app w.right)
    (fun {w₁ w₂} φ ↦ ?_) (strictInitConePt₁ θ h16) (strictInitConePt₂ θ h16)
  have hw := Limits.limit.w (StructuredArrow.proj (S.obj θ) strictNorthL ⋙ G) φ
  have hnat := η.hom.naturality φ.right
  dsimp only [Functor.comp_obj, Functor.const_obj_obj, Functor.const_obj_map] at hnat
  rw [Category.comp_id] at hnat
  exact ((congrArg (· ≫ η.hom.app w₂.right) hw.symm).trans
    ((Category.assoc _ _ _).trans
      (congrArg (Limits.limit.π (StructuredArrow.proj (S.obj θ) strictNorthL ⋙ G) w₁ ≫ ·)
        hnat))).symm

private def strictRightKanDiskNorthP₁ (𝓀 : Type u) [Field 𝓀] :
    strictRightKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
        0 sixthRootSample northDir ⟶
      CategoryTheory.intervalModule 𝓀 angIccNegPiNegPiDivSix where
  app θ := @dite _ (θ ∈ angIccNegPiNegPiDivSix) (Classical.propDecidable _)
    (fun hθ ↦ strictRightKanAugment 𝓀 1 geodesicSphereDist_sixthRootDir_one_northDir θ
      (mem_angIccNegPiNegPiDivSix.mp hθ) ≫ (CategoryTheory.intervalModuleObjIso 𝓀 hθ).inv)
    (fun _ ↦ 0)
  naturality {θ₁ θ₂} f := by
    classical
    by_cases h₂ : θ₂ ∈ angIccNegPiNegPiDivSix
    · have h₁ : θ₁ ∈ angIccNegPiNegPiDivSix := mem_angIccNegPiNegPiDivSix.mpr <|
        (Subtype.coe_le_coe.mpr f.le).trans (mem_angIccNegPiNegPiDivSix.mp h₂)
      rw [dite_eq_left h₁, dite_eq_left h₂, ← Category.assoc,
        strictRightKanAugment_naturality 𝓀 1 _ f
          (mem_angIccNegPiNegPiDivSix.mp h₁) (mem_angIccNegPiNegPiDivSix.mp h₂),
        Category.assoc]
      congr 1
      rw [CategoryTheory.intervalModuleObjIso_inv, CategoryTheory.intervalModuleObjIso_inv]
      refine ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
      exact (CategoryTheory.intervalModule_map_symm_apply 𝓀 f h₁ h₂ r).symm
    · exact (CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 h₂).eq_of_tgt _ _

private lemma strictRightKanDiskNorthP₁_app (𝓀 : Type u) [Field 𝓀] (θ : ↥angularInterval)
    (hθ : θ ∈ angIccNegPiNegPiDivSix) :
    (strictRightKanDiskNorthP₁ 𝓀).app θ =
      strictRightKanAugment 𝓀 1 geodesicSphereDist_sixthRootDir_one_northDir θ
        (mem_angIccNegPiNegPiDivSix.mp hθ) ≫
        (CategoryTheory.intervalModuleObjIso 𝓀 hθ).inv :=
  dite_eq_left hθ

private def strictRightKanDiskNorthP₂ (𝓀 : Type u) [Field 𝓀] :
    strictRightKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
        0 sixthRootSample northDir ⟶
      CategoryTheory.intervalModule 𝓀 angIocNegPiDivTwoNegPiDivSix where
  app θ := @dite _ (θ ∈ angIocNegPiDivTwoNegPiDivSix) (Classical.propDecidable _)
    (fun hθ ↦ (strictRightKanAugment 𝓀 2 geodesicSphereDist_sixthRootDir_two_northDir θ
        (mem_angIocNegPiDivTwoNegPiDivSix.mp hθ).2 -
      strictRightKanAugment 𝓀 1 geodesicSphereDist_sixthRootDir_one_northDir θ
        (mem_angIocNegPiDivTwoNegPiDivSix.mp hθ).2) ≫
      (CategoryTheory.intervalModuleObjIso 𝓀 hθ).inv)
    (fun _ ↦ 0)
  naturality {θ₁ θ₂} f := by
    classical
    by_cases h₂ : θ₂ ∈ angIocNegPiDivTwoNegPiDivSix
    · by_cases h₁ : θ₁ ∈ angIocNegPiDivTwoNegPiDivSix
      · rw [dite_eq_left h₁, dite_eq_left h₂, ← Category.assoc, Preadditive.comp_sub,
          strictRightKanAugment_naturality 𝓀 2 _ f
            (mem_angIocNegPiDivTwoNegPiDivSix.mp h₁).2
            (mem_angIocNegPiDivTwoNegPiDivSix.mp h₂).2,
          strictRightKanAugment_naturality 𝓀 1 _ f
            (mem_angIocNegPiDivTwoNegPiDivSix.mp h₁).2
            (mem_angIocNegPiDivTwoNegPiDivSix.mp h₂).2,
          Category.assoc]
        congr 1
        rw [CategoryTheory.intervalModuleObjIso_inv, CategoryTheory.intervalModuleObjIso_inv]
        refine ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
        exact (CategoryTheory.intervalModule_map_symm_apply 𝓀 f h₁ h₂ r).symm
      · rw [dite_eq_right h₁, dite_eq_left h₂, Limits.zero_comp]
        have h1le : (θ₁ : ℝ) ≤ -Real.pi / 2 := by
          by_contra hgt; push Not at hgt
          exact h₁ ⟨hgt, (Subtype.coe_le_coe.mpr f.le).trans
            (mem_angIocNegPiDivTwoNegPiDivSix.mp h₂).2⟩
        have h116 : (θ₁ : ℝ) ≤ -Real.pi / 6 :=
          (Subtype.coe_le_coe.mpr f.le).trans (mem_angIocNegPiDivTwoNegPiDivSix.mp h₂).2
        rw [← Category.assoc, Preadditive.comp_sub,
          strictRightKanAugment_naturality 𝓀 2 _ f h116
            (mem_angIocNegPiDivTwoNegPiDivSix.mp h₂).2,
          strictRightKanAugment_naturality 𝓀 1 _ f h116
            (mem_angIocNegPiDivTwoNegPiDivSix.mp h₂).2,
          strictRightKanAugment_one_eq_two_of_le 𝓀 θ₁ h1le h116,
          sub_self, Limits.zero_comp]
    · exact (CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 h₂).eq_of_tgt _ _

private lemma strictRightKanDiskNorthP₂_app (𝓀 : Type u) [Field 𝓀] (θ : ↥angularInterval)
    (hθ : θ ∈ angIocNegPiDivTwoNegPiDivSix) :
    (strictRightKanDiskNorthP₂ 𝓀).app θ =
      (strictRightKanAugment 𝓀 2 geodesicSphereDist_sixthRootDir_two_northDir θ
          (mem_angIocNegPiDivTwoNegPiDivSix.mp hθ).2 -
        strictRightKanAugment 𝓀 1 geodesicSphereDist_sixthRootDir_one_northDir θ
          (mem_angIocNegPiDivTwoNegPiDivSix.mp hθ).2) ≫
        (CategoryTheory.intervalModuleObjIso 𝓀 hθ).inv :=
  dite_eq_left hθ

/-- Canonical isomorphism identifying `strictRightKanPHTAngular` on `𝔻²` at `northDir` with
`intervalModule 𝓀 [-π, -π/6] ⊞ intervalModule 𝓀 (-π/2, -π/6]`. -/
def strictRightKanPHTAngularDiskNorthIso (𝓀 : Type u) [Field 𝓀] :
    strictRightKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
      0 sixthRootSample northDir ≅
    CategoryTheory.intervalModule 𝓀 angIccNegPiNegPiDivSix ⊞
      CategoryTheory.intervalModule 𝓀 angIocNegPiDivTwoNegPiDivSix := by
  classical
  let Ran := strictRightKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
    0 sixthRootSample northDir
  let M₁ := CategoryTheory.intervalModule 𝓀 angIccNegPiNegPiDivSix
  let M₂ := CategoryTheory.intervalModule 𝓀 angIocNegPiDivTwoNegPiDivSix
  let K := ModuleCat.of 𝓀 𝓀
  let S := strictSliceFunctor (Y := GeodesicSphere 2) (X := angularInterval) ⟨northDir⟩
  let G := phtStrictGeodesicSubspaceFunctor 𝓀
    (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0 sixthRootSample
  let η := phtStrictGeodesicSubspaceDisk₀Iso 𝓀 sixthRootSample
  let p₁ : Ran ⟶ M₁ := strictRightKanDiskNorthP₁ 𝓀
  let p₂ : Ran ⟶ M₂ := strictRightKanDiskNorthP₂ 𝓀
  let Φ : Ran ⟶ M₁ ⊞ M₂ := Limits.biprod.lift p₁ p₂
  have hΦ_app : ∀ θ : ↥angularInterval, IsIso (Φ.app θ) := fun θ ↦ by
    let fstθ : (M₁ ⊞ M₂).obj θ ⟶ M₁.obj θ := (Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁).app θ
    let sndθ : (M₁ ⊞ M₂).obj θ ⟶ M₂.obj θ := (Limits.biprod.snd : M₁ ⊞ M₂ ⟶ M₂).app θ
    let inlθ : M₁.obj θ ⟶ (M₁ ⊞ M₂).obj θ := (Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂).app θ
    let inrθ : M₂.obj θ ⟶ (M₁ ⊞ M₂).obj θ := (Limits.biprod.inr : M₂ ⟶ M₁ ⊞ M₂).app θ
    have htotal : fstθ ≫ inlθ + sndθ ≫ inrθ = 𝟙 ((M₁ ⊞ M₂).obj θ) :=
      congrArg (fun η : M₁ ⊞ M₂ ⟶ M₁ ⊞ M₂ ↦ η.app θ)
        (Limits.biprod.total (X := M₁) (Y := M₂))
    have hΦ_fst : Φ.app θ ≫ fstθ = p₁.app θ :=
      congrArg (fun η : Ran ⟶ M₁ ↦ η.app θ) (Limits.biprod.lift_fst p₁ p₂)
    have hΦ_snd : Φ.app θ ≫ sndθ = p₂.app θ :=
      congrArg (fun η : Ran ⟶ M₂ ↦ η.app θ) (Limits.biprod.lift_snd p₁ p₂)
    have hom_eq_of_fst_snd : ∀ {X : ModuleCat.{u} 𝓀} {f g : X ⟶ (M₁ ⊞ M₂).obj θ},
        f ≫ fstθ = g ≫ fstθ → f ≫ sndθ = g ≫ sndθ → f = g := fun {X f g} hf hs ↦ by
      calc f = f ≫ 𝟙 _ := (Category.comp_id f).symm
        _ = f ≫ (fstθ ≫ inlθ + sndθ ≫ inrθ) := by rw [htotal]
        _ = (f ≫ fstθ) ≫ inlθ + (f ≫ sndθ) ≫ inrθ := by
            rw [Preadditive.comp_add, Category.assoc, Category.assoc]
        _ = (g ≫ fstθ) ≫ inlθ + (g ≫ sndθ) ≫ inrθ := by rw [hf, hs]
        _ = g ≫ (fstθ ≫ inlθ + sndθ ≫ inrθ) := by
            rw [Preadditive.comp_add, Category.assoc, Category.assoc]
        _ = g := by rw [htotal, Category.comp_id]
    rcases lt_or_ge (-Real.pi / 6) (θ : ℝ) with hgt | hle16
    · have hZeroR := strictRightKan_isZero_of_gt 𝓀 θ hgt
      have h1 : θ ∉ angIccNegPiNegPiDivSix := by
        simp only [mem_angIccNegPiNegPiDivSix]; linarith
      have h2 : θ ∉ angIocNegPiDivTwoNegPiDivSix := by
        simp only [mem_angIocNegPiDivTwoNegPiDivSix]; intro h; linarith
      have hZero1 := CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 h1
      have hZero2 := CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 h2
      refine ⟨⟨0, hZeroR.eq_of_src _ _, ?_⟩⟩
      exact hom_eq_of_fst_snd (hZero1.eq_of_tgt _ _) (hZero2.eq_of_tgt _ _)
    · rcases lt_or_ge (-Real.pi / 2) (θ : ℝ) with hgt2 | hle2
      · have h1 : θ ∈ angIccNegPiNegPiDivSix := mem_angIccNegPiNegPiDivSix.mpr hle16
        have h2 : θ ∈ angIocNegPiDivTwoNegPiDivSix := ⟨hgt2, hle16⟩
        let e₁ := CategoryTheory.intervalModuleObjIso 𝓀 h1
        let e₂ := CategoryTheory.intervalModuleObjIso 𝓀 h2
        let cone : Limits.Cone (StructuredArrow.proj (S.obj θ) strictNorthL ⋙ G) :=
          { pt := (M₁ ⊞ M₂).obj θ
            π :=
              { app := fun g ↦
                  (if g.right.dir = sixthRootGeodesicSample 1 then fstθ ≫ e₁.hom
                  else fstθ ≫ e₁.hom + sndθ ≫ e₂.hom) ≫ η.inv.app g.right
                naturality := fun {g g'} φ ↦ by
                  dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_obj,
                    Functor.comp_map, StructuredArrow.proj_map]
                  rw [Category.id_comp]
                  have hgg' := strictFutureCone_no_cross_of_gt θ hgt2 φ
                  have hnat := η.inv.naturality φ.right
                  dsimp only [Functor.comp_obj, Functor.const_obj_obj,
                    Functor.const_obj_map] at hnat
                  rw [Category.id_comp] at hnat
                  rw [Category.assoc, ← hnat]
                  by_cases hg : g.right.dir = sixthRootGeodesicSample 1
                  · have hg' : g'.right.dir = sixthRootGeodesicSample 1 := hgg' ▸ hg
                    simp only [hg, hg', ↓reduceIte]
                  · have hg' : g'.right.dir ≠ sixthRootGeodesicSample 1 := fun h ↦ hg (hgg'.trans h)
                    simp only [hg, hg', ↓reduceIte] } }
        let invθ : (M₁ ⊞ M₂).obj θ ⟶ Ran.obj θ := Limits.limit.lift _ cone
        have hp₁_eq : p₁.app θ =
            strictRightKanAugment 𝓀 1 geodesicSphereDist_sixthRootDir_one_northDir θ hle16 ≫
              e₁.inv :=
          strictRightKanDiskNorthP₁_app 𝓀 θ h1
        have hp₂_eq : p₂.app θ =
            (strictRightKanAugment 𝓀 2 geodesicSphereDist_sixthRootDir_two_northDir θ hle16 -
              strictRightKanAugment 𝓀 1 geodesicSphereDist_sixthRootDir_one_northDir θ hle16) ≫
              e₂.inv :=
          strictRightKanDiskNorthP₂_app 𝓀 θ h2
        have hlim_g : ∀ g : StructuredArrow (S.obj θ) strictNorthL,
            (Φ.app θ ≫ invθ) ≫
              Limits.limit.π (StructuredArrow.proj (S.obj θ) strictNorthL ⋙ G) g =
              Limits.limit.π (StructuredArrow.proj (S.obj θ) strictNorthL ⋙ G) g := fun g ↦ by
          have hlift : invθ ≫
              Limits.limit.π (StructuredArrow.proj (S.obj θ) strictNorthL ⋙ G) g =
              cone.π.app g := Limits.limit.lift_π cone g
          refine (Category.assoc (Φ.app θ) invθ _).trans
            ((congrArg (Φ.app θ ≫ ·) hlift).trans ?_)
          dsimp only [cone]
          rcases strictFutureCone_dir_of_gt_neg_pi_div_two θ hgt2 g with hg1 | hg2
          · simp only [hg1, ↓reduceIte]
            let pt₁ := strictInitConePt 1 geodesicSphereDist_sixthRootDir_one_northDir θ hle16
            have hleft : (Φ.app θ ≫ fstθ) ≫ e₁.hom =
                strictRightKanAugment 𝓀 1
                  geodesicSphereDist_sixthRootDir_one_northDir θ hle16 := by
              rw [hΦ_fst, hp₁_eq, Category.assoc, e₁.inv_hom_id, Category.comp_id]
            let φ := strictInitConePt_le_of_dir 1 geodesicSphereDist_sixthRootDir_one_northDir
              θ hle16 g hg1
            have hnat := η.inv.naturality φ.right
            dsimp only [Functor.comp_obj, Functor.const_obj_obj, Functor.const_obj_map] at hnat
            rw [Category.id_comp] at hnat
            have hw := Limits.limit.w (StructuredArrow.proj (S.obj θ) strictNorthL ⋙ G) φ
            have hrhs : η.hom.app pt₁.right ≫ η.inv.app g.right =
                (StructuredArrow.proj (S.obj θ) strictNorthL ⋙ G).map φ :=
              (congrArg (η.hom.app pt₁.right ≫ ·) hnat).trans
                ((Category.assoc (η.hom.app pt₁.right) (η.inv.app pt₁.right)
                  (G.map φ.right)).symm.trans
                  ((congrArg (· ≫ G.map φ.right) (η.hom_inv_id_app pt₁.right)).trans
                    (Category.id_comp (G.map φ.right))))
            have hstep1 : (Φ.app θ ≫ fstθ ≫ e₁.hom) ≫ η.inv.app g.right =
                Limits.limit.π (StructuredArrow.proj (S.obj θ) strictNorthL ⋙ G) pt₁ ≫
                  (η.hom.app pt₁.right ≫ η.inv.app g.right) :=
              (congrArg (· ≫ η.inv.app g.right)
                ((Category.assoc (Φ.app θ) fstθ e₁.hom).symm.trans hleft)).trans
                (Category.assoc _ _ _)
            exact hstep1.trans
              ((congrArg (Limits.limit.π (StructuredArrow.proj (S.obj θ) strictNorthL ⋙ G) pt₁ ≫
                ·) hrhs).trans hw)
          · have hne1 : g.right.dir ≠ sixthRootGeodesicSample 1 := by
              rw [hg2]
              exact fun h ↦ sixthRootDir_one_ne_two (congrArg (fun z ↦ z.1.toSphereDir) h).symm
            simp only [hne1, ↓reduceIte]
            let pt₂ := strictInitConePt 2 geodesicSphereDist_sixthRootDir_two_northDir θ hle16
            have hleft1 : (Φ.app θ ≫ fstθ) ≫ e₁.hom =
                strictRightKanAugment 𝓀 1
                  geodesicSphereDist_sixthRootDir_one_northDir θ hle16 := by
              rw [hΦ_fst, hp₁_eq, Category.assoc, e₁.inv_hom_id, Category.comp_id]
            have hleft2 : (Φ.app θ ≫ sndθ) ≫ e₂.hom =
                strictRightKanAugment 𝓀 2 geodesicSphereDist_sixthRootDir_two_northDir θ hle16 -
                  strictRightKanAugment 𝓀 1
                    geodesicSphereDist_sixthRootDir_one_northDir θ hle16 := by
              rw [hΦ_snd, hp₂_eq, Category.assoc, e₂.inv_hom_id, Category.comp_id]
            have hleft : Φ.app θ ≫ (fstθ ≫ e₁.hom + sndθ ≫ e₂.hom) =
                strictRightKanAugment 𝓀 2
                  geodesicSphereDist_sixthRootDir_two_northDir θ hle16 := by
              rw [Preadditive.comp_add, ← Category.assoc (Φ.app θ) fstθ, hleft1,
                ← Category.assoc (Φ.app θ) sndθ, hleft2, add_sub_cancel]
            let φ := strictInitConePt_le_of_dir 2 geodesicSphereDist_sixthRootDir_two_northDir
              θ hle16 g hg2
            have hnat := η.inv.naturality φ.right
            dsimp only [Functor.comp_obj, Functor.const_obj_obj, Functor.const_obj_map] at hnat
            rw [Category.id_comp] at hnat
            have hw := Limits.limit.w (StructuredArrow.proj (S.obj θ) strictNorthL ⋙ G) φ
            have hrhs : η.hom.app pt₂.right ≫ η.inv.app g.right =
                (StructuredArrow.proj (S.obj θ) strictNorthL ⋙ G).map φ :=
              (congrArg (η.hom.app pt₂.right ≫ ·) hnat).trans
                ((Category.assoc (η.hom.app pt₂.right) (η.inv.app pt₂.right)
                  (G.map φ.right)).symm.trans
                  ((congrArg (· ≫ G.map φ.right) (η.hom_inv_id_app pt₂.right)).trans
                    (Category.id_comp (G.map φ.right))))
            have hstep1 : (Φ.app θ ≫ (fstθ ≫ e₁.hom + sndθ ≫ e₂.hom)) ≫ η.inv.app g.right =
                Limits.limit.π (StructuredArrow.proj (S.obj θ) strictNorthL ⋙ G) pt₂ ≫
                  (η.hom.app pt₂.right ≫ η.inv.app g.right) :=
              (congrArg (· ≫ η.inv.app g.right) hleft).trans (Category.assoc _ _ _)
            exact hstep1.trans
              ((congrArg (Limits.limit.π (StructuredArrow.proj (S.obj θ) strictNorthL ⋙ G) pt₂ ≫
                ·) hrhs).trans hw)
        refine ⟨⟨invθ, Limits.limit.hom_ext hlim_g, ?_⟩⟩
        have hinv_init1 : invθ ≫
            strictRightKanAugment 𝓀 1 geodesicSphereDist_sixthRootDir_one_northDir θ hle16 =
            fstθ ≫ e₁.hom := by
          have hlift := Limits.limit.lift_π cone (strictInitConePt₁ θ hle16)
          have happ : cone.π.app (strictInitConePt₁ θ hle16) =
              (fstθ ≫ e₁.hom) ≫ η.inv.app (strictInitConePt₁ θ hle16).right := by
            dsimp only [cone]
            have h1d : (strictInitConePt₁ θ hle16).right.dir = sixthRootGeodesicSample 1 := rfl
            simp only [h1d, ↓reduceIte]
          exact (Category.assoc invθ _ _).symm.trans
            ((congrArg (· ≫ _) (hlift.trans happ)).trans
              ((Category.assoc _ _ _).trans
                ((congrArg ((fstθ ≫ e₁.hom) ≫ ·) (η.inv_hom_id_app _)).trans
                  (Category.comp_id _))))
        have hinv_init2 : invθ ≫
            strictRightKanAugment 𝓀 2 geodesicSphereDist_sixthRootDir_two_northDir θ hle16 =
            fstθ ≫ e₁.hom + sndθ ≫ e₂.hom := by
          have hlift := Limits.limit.lift_π cone (strictInitConePt₂ θ hle16)
          have happ : cone.π.app (strictInitConePt₂ θ hle16) =
              (fstθ ≫ e₁.hom + sndθ ≫ e₂.hom) ≫ η.inv.app (strictInitConePt₂ θ hle16).right := by
            dsimp only [cone]
            have h2ne : (strictInitConePt₂ θ hle16).right.dir ≠ sixthRootGeodesicSample 1 :=
              fun h ↦ sixthRootDir_one_ne_two (congrArg (fun z ↦ z.1.toSphereDir) h).symm
            simp only [h2ne, ↓reduceIte]
          exact (Category.assoc invθ _ _).symm.trans
            ((congrArg (· ≫ _) (hlift.trans happ)).trans
              ((Category.assoc _ _ _).trans
                ((congrArg ((fstθ ≫ e₁.hom + sndθ ≫ e₂.hom) ≫ ·) (η.inv_hom_id_app _)).trans
                  (Category.comp_id _))))
        refine hom_eq_of_fst_snd ?_ ?_
        · rw [Category.assoc, hΦ_fst, hp₁_eq, ← Category.assoc, hinv_init1, Category.assoc,
            e₁.hom_inv_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, hΦ_snd, hp₂_eq, ← Category.assoc, Preadditive.comp_sub,
            hinv_init2, hinv_init1, add_sub_cancel_left, Category.assoc, e₂.hom_inv_id,
            Category.comp_id, Category.id_comp]
      · have h1 : θ ∈ angIccNegPiNegPiDivSix := mem_angIccNegPiNegPiDivSix.mpr hle16
        have h2 : θ ∉ angIocNegPiDivTwoNegPiDivSix := by
          simp only [mem_angIocNegPiDivTwoNegPiDivSix]; intro h; linarith
        have hZero2 := CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 h2
        have : IsConnected (StructuredArrow (S.obj θ) strictNorthL) :=
          strictFutureCone_isConnected_of_le_neg_pi_div_two θ hle2
        let e₁ := CategoryTheory.intervalModuleObjIso 𝓀 h1
        let D := StructuredArrow.proj (S.obj θ) strictNorthL ⋙ G
        let ε : D ≅ (Functor.const (StructuredArrow (S.obj θ) strictNorthL)).obj K :=
          Functor.isoWhiskerLeft (StructuredArrow.proj (S.obj θ) strictNorthL) η
        let coneK : Limits.Cone D := { pt := K, π := ε.inv }
        let c₁ : K ⟶ Ran.obj θ := Limits.limit.lift D coneK
        let invθ : (M₁ ⊞ M₂).obj θ ⟶ Ran.obj θ := fstθ ≫ e₁.hom ≫ c₁
        have hp₁_eq : p₁.app θ =
            strictRightKanAugment 𝓀 1 geodesicSphereDist_sixthRootDir_one_northDir θ hle16 ≫
              e₁.inv :=
          strictRightKanDiskNorthP₁_app 𝓀 θ h1
        have hc₁_aug : c₁ ≫
            strictRightKanAugment 𝓀 1 geodesicSphereDist_sixthRootDir_one_northDir θ hle16 =
            𝟙 K :=
          (Category.assoc c₁ _ _).symm.trans
            ((congrArg (· ≫ η.hom.app (strictInitConePt₁ θ hle16).right)
              (Limits.limit.lift_π coneK (strictInitConePt₁ θ hle16))).trans
              (η.inv_hom_id_app _))
        have hlim_g : ∀ g : StructuredArrow (S.obj θ) strictNorthL,
            (Φ.app θ ≫ invθ) ≫ Limits.limit.π D g = Limits.limit.π D g := fun g ↦ by
          have hlift_g : c₁ ≫ Limits.limit.π D g = η.inv.app g.right := Limits.limit.lift_π coneK g
          have hstep1 : (Φ.app θ ≫ invθ) ≫ Limits.limit.π D g =
              ((Φ.app θ ≫ fstθ) ≫ e₁.hom) ≫ η.inv.app g.right := by
            dsimp only [invθ]
            exact (Category.assoc _ _ _).trans
              ((congrArg (Φ.app θ ≫ ·)
                ((Category.assoc _ _ _).trans
                  ((congrArg (fstθ ≫ ·)
                    ((Category.assoc _ _ _).trans (congrArg (e₁.hom ≫ ·) hlift_g))).trans
                    (Category.assoc _ _ _).symm))).trans
                (Category.assoc _ _ _).symm)
          have hstep2 : ((Φ.app θ ≫ fstθ) ≫ e₁.hom) ≫ η.inv.app g.right =
              strictRightKanAugment 𝓀 1 geodesicSphereDist_sixthRootDir_one_northDir θ hle16 ≫
                η.inv.app g.right := by
            rw [hΦ_fst, hp₁_eq, Category.assoc, Category.assoc _ e₁.inv, e₁.inv_hom_id_assoc]
          have hconst : Limits.limit.π D (strictInitConePt₁ θ hle16) ≫
              η.hom.app (strictInitConePt₁ θ hle16).right =
              Limits.limit.π D g ≫ η.hom.app g.right := by
            refine constant_of_preserves_morphisms
              (fun w : StructuredArrow (S.obj θ) strictNorthL ↦
                Limits.limit.π D w ≫ η.hom.app w.right)
              (fun {w₁ w₂} φ ↦ ?_) (strictInitConePt₁ θ hle16) g
            have hw := Limits.limit.w D φ
            have hnat := η.hom.naturality φ.right
            dsimp only [Functor.comp_obj, Functor.const_obj_obj, Functor.const_obj_map] at hnat
            rw [Category.comp_id] at hnat
            exact ((congrArg (· ≫ η.hom.app w₂.right) hw.symm).trans
              ((Category.assoc _ _ _).trans
                (congrArg (Limits.limit.π D w₁ ≫ ·) hnat))).symm
          have hstep3 : strictRightKanAugment 𝓀 1 geodesicSphereDist_sixthRootDir_one_northDir
                θ hle16 ≫ η.inv.app g.right = Limits.limit.π D g :=
            (Category.assoc _ _ _).trans
              ((congrArg (· ≫ η.inv.app g.right) hconst).trans
                ((Category.assoc _ _ _).trans
                  ((congrArg (Limits.limit.π D g ≫ ·) (η.hom_inv_id_app _)).trans
                    (Category.comp_id _))))
          exact hstep1.trans (hstep2.trans hstep3)
        refine ⟨⟨invθ, Limits.limit.hom_ext hlim_g, ?_⟩⟩
        refine hom_eq_of_fst_snd ?_ (hZero2.eq_of_tgt _ _)
        rw [Category.assoc, hΦ_fst, hp₁_eq, Category.id_comp]
        dsimp only [invθ]
        rw [Category.assoc, Category.assoc, ← Category.assoc c₁, hc₁_aug, Category.id_comp,
          e₁.hom_inv_id, Category.comp_id]
  have : IsIso Φ := NatIso.isIso_of_isIso_app Φ
  exact asIso Φ

/-- Canonical isomorphism identifying `strictCenterKanPHTAngular` on `𝔻²` at `northDir` with
`intervalModule 𝓀 [-5π/6, -π/6]`. -/
def strictCenterKanPHTAngularDiskNorthIso (𝓀 : Type u) [Field 𝓀] :
    strictCenterKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
      0 sixthRootSample northDir ≅
    CategoryTheory.intervalModule 𝓀 angIccNegFivePiDivSixNegPiDivSix := by
  let Cen := strictCenterKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
    0 sixthRootSample northDir
  let Lan := strictLeftKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
    0 sixthRootSample northDir
  let Ran := strictRightKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
    0 sixthRootSample northDir
  let G := phtStrictGeodesicSubspaceFunctor 𝓀
    (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0 sixthRootSample
  let η := phtStrictGeodesicSubspaceDisk₀Iso 𝓀 sixthRootSample
  let S := strictSliceFunctor (Y := GeodesicSphere 2) (X := angularInterval) ⟨northDir⟩
  let toR := centerToRightKanNatTrans strictNorthL G
  let toL := leftToCenterKanNatTrans strictNorthL G
  let lToR := leftToRightKanNatTrans strictNorthL G
  have hOut : ∀ θ : ↥angularInterval, θ ∉ angIccNegFivePiDivSixNegPiDivSix →
      Limits.IsZero (Cen.obj θ) := fun θ hθ ↦ by
    rw [mem_angIccNegFivePiDivSixNegPiDivSix, not_and_or, not_le, not_le] at hθ
    rcases hθ with hlt | hgt
    · have hemp : IsEmpty (CostructuredArrow strictNorthL (S.obj θ)) := ⟨fun g ↦ by
        have hle : (g.left.param : ℝ) + geodesicSphereDist g.left.dir.1.toSphereDir northDir ≤
            (θ : ℝ) := by simpa [S, dist_geodesicSphere] using g.hom.le
        obtain ⟨k, hk⟩ := g.left.dir.2; rw [← hk] at hle
        linarith [g.left.param.2.1, pi_div_six_le_geodesicSphereDist_sixthRootDir_northDir k]⟩
      have hZeroL : Limits.IsZero (Lan.obj θ) :=
        isZero_of_id_eq_zero_rc <| Limits.colimit.hom_ext fun g ↦ (hemp.false g).elim
      exact isZero_image_of_isZero_src (lToR.app (S.obj θ)) hZeroL
    · exact isZero_image_of_isZero_tgt (lToR.app (S.obj θ))
        (strictRightKan_isZero_of_gt 𝓀 θ hgt)
  let isoIn : ∀ θ ∈ angIccNegFivePiDivSixNegPiDivSix, Cen.obj θ ≅ ModuleCat.of 𝓀 𝓀 :=
    fun θ hθ ↦ by
      let h16 : (θ : ℝ) ≤ -Real.pi / 6 := (mem_angIccNegFivePiDivSixNegPiDivSix.mp hθ).2
      let augR₁ : Ran.obj θ ⟶ ModuleCat.of 𝓀 𝓀 :=
        strictRightKanAugment 𝓀 1 geodesicSphereDist_sixthRootDir_one_northDir θ h16
      let augR₂ : Ran.obj θ ⟶ ModuleCat.of 𝓀 𝓀 :=
        strictRightKanAugment 𝓀 2 geodesicSphereDist_sixthRootDir_two_northDir θ h16
      let toR_θ : Cen.obj θ ⟶ Ran.obj θ := toR.app (S.obj θ)
      let toL_θ : Limits.colimit (CostructuredArrow.proj strictNorthL (S.obj θ) ⋙ G) ⟶
          Cen.obj θ := toL.app (S.obj θ)
      let lToR_θ : Limits.colimit (CostructuredArrow.proj strictNorthL (S.obj θ) ⋙ G) ⟶
          Ran.obj θ := lToR.app (S.obj θ)
      let augC : Cen.obj θ ⟶ ModuleCat.of 𝓀 𝓀 := toR_θ ≫ augR₁
      have hι_mono : Mono toR_θ :=
        inferInstanceAs (Mono (Limits.image.ι (lToR.app (S.obj θ))))
      have hπ_epi : Epi toL_θ :=
        inferInstanceAs (Epi (Limits.factorThruImage (lToR.app (S.obj θ))))
      let c_minus : CostructuredArrow strictNorthL (S.obj θ) :=
        CostructuredArrow.mk
          (Y := (⟨sixthRootGeodesicSample 1, ⟨(θ : ℝ) - Real.pi / 6,
            ⟨by linarith [(mem_angIccNegFivePiDivSixNegPiDivSix.mp hθ).1],
              by linarith [Real.pi_pos, θ.2.2]⟩⟩⟩ :
              StrictSpaceTime ↥(geodesicSpherePreimage sixthRootSample) angularInterval))
          (homOfLE (by
            change ((θ : ℝ) - Real.pi / 6) +
              dist (sixthRootGeodesicSample 1).1 ⟨northDir⟩ ≤ (θ : ℝ)
            rw [dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir,
              geodesicSphereDist_sixthRootDir_one_northDir]; linarith))
      have heval : ∀ (k : Fin 6) (hk : geodesicSphereDist (sixthRootDir k) northDir = Real.pi / 6)
          (g_minus : CostructuredArrow strictNorthL (S.obj θ)),
          Limits.colimit.ι (CostructuredArrow.proj strictNorthL (S.obj θ) ⋙ G) g_minus ≫
            lToR_θ ≫ strictRightKanAugment 𝓀 k hk θ h16 =
            η.hom.app g_minus.left := fun k hk g_minus ↦ by
        have hcol := colimit_ι_leftToRightKanNatTrans_limit_π_assoc strictNorthL G (S.obj θ)
          g_minus (strictInitConePt k hk θ h16) (η.hom.app (strictInitConePt k hk θ h16).right)
        have hnat := η.hom.naturality (strictNorthL.preimage (g_minus.hom ≫
          (strictInitConePt k hk θ h16).hom))
        dsimp only [Functor.comp_obj, Functor.const_obj_obj, Functor.const_obj_map] at hnat
        rw [Category.comp_id] at hnat
        exact hcol.trans hnat
      have hepi : Epi augC := by
        let ιc := Limits.colimit.ι (CostructuredArrow.proj strictNorthL (S.obj θ) ⋙ G) c_minus
        have hfac : toL_θ ≫ toR_θ = lToR_θ := Limits.image.fac (lToR.app (S.obj θ))
        have hmid : (ιc ≫ toL_θ) ≫ augC = ιc ≫ lToR_θ ≫ augR₁ :=
          (Category.assoc ιc toL_θ augC).trans
            (congrArg (ιc ≫ ·)
              ((Category.assoc toL_θ toR_θ augR₁).symm.trans (congrArg (· ≫ augR₁) hfac)))
        have hcomp : (ιc ≫ toL_θ) ≫ augC = η.hom.app c_minus.left :=
          hmid.trans (heval 1 geodesicSphereDist_sixthRootDir_one_northDir c_minus)
        exact epi_of_epi_fac hcomp
      have hmono : Mono augC := by
        rw [Preadditive.mono_iff_cancel_zero]
        intro Z f hf
        have hf₁ : (f ≫ toR_θ) ≫ augR₁ = 0 := by
          dsimp only [augC] at hf; rwa [Category.assoc]
        have hf₂ : (f ≫ toR_θ) ≫ augR₂ = 0 := by
          have hdiff0 : lToR_θ ≫ (augR₂ - augR₁) = 0 := by
            refine Limits.colimit.hom_ext fun g_minus ↦ ?_
            rw [Limits.comp_zero, Preadditive.comp_sub, Preadditive.comp_sub,
              heval 2 geodesicSphereDist_sixthRootDir_two_northDir g_minus,
              heval 1 geodesicSphereDist_sixthRootDir_one_northDir g_minus, sub_self]
          have hfac : toL_θ ≫ toR_θ = lToR_θ := Limits.image.fac (lToR.app (S.obj θ))
          have hdiff0' : toL_θ ≫ toR_θ ≫ (augR₂ - augR₁) = 0 :=
            (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hfac).trans hdiff0)
          have hsub0 : toR_θ ≫ (augR₂ - augR₁) = 0 :=
            hπ_epi.left_cancellation _ _ (hdiff0'.trans (Limits.comp_zero).symm)
          have hcomp0 : (f ≫ toR_θ) ≫ (augR₂ - augR₁) = 0 := by
            rw [Category.assoc, hsub0, Limits.comp_zero]
          rwa [Preadditive.comp_sub, hf₁, sub_zero] at hcomp0
        let M₁ : ↥angularInterval ⥤ ModuleCat.{u} 𝓀 :=
          CategoryTheory.intervalModule 𝓀 angIccNegPiNegPiDivSix
        let M₂ : ↥angularInterval ⥤ ModuleCat.{u} 𝓀 :=
          CategoryTheory.intervalModule 𝓀 angIocNegPiDivTwoNegPiDivSix
        let isoR : Ran.obj θ ≅ (M₁ ⊞ M₂).obj θ := (strictRightKanPHTAngularDiskNorthIso 𝓀).app θ
        let fstθ : (M₁ ⊞ M₂).obj θ ⟶ M₁.obj θ := (Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁).app θ
        let sndθ : (M₁ ⊞ M₂).obj θ ⟶ M₂.obj θ := (Limits.biprod.snd : M₁ ⊞ M₂ ⟶ M₂).app θ
        let inlθ : M₁.obj θ ⟶ (M₁ ⊞ M₂).obj θ := (Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂).app θ
        let inrθ : M₂.obj θ ⟶ (M₁ ⊞ M₂).obj θ := (Limits.biprod.inr : M₂ ⟶ M₁ ⊞ M₂).app θ
        have hfst : ((f ≫ toR_θ) ≫ isoR.hom) ≫ fstθ = 0 := by
          have hlf : isoR.hom ≫ fstθ = augR₁ ≫
              (CategoryTheory.intervalModuleObjIso 𝓀
                (mem_angIccNegPiNegPiDivSix.mpr h16)).inv := by
            have h := congrArg (fun m : Ran ⟶ M₁ ↦ m.app θ)
              (Limits.biprod.lift_fst (strictRightKanDiskNorthP₁ 𝓀) (strictRightKanDiskNorthP₂ 𝓀))
            change isoR.hom ≫ fstθ = (strictRightKanDiskNorthP₁ 𝓀).app θ at h
            rw [h, strictRightKanDiskNorthP₁_app 𝓀 θ (mem_angIccNegPiNegPiDivSix.mpr h16)]
          rw [Category.assoc, hlf, ← Category.assoc, hf₁, Limits.zero_comp]
        have hsnd : ((f ≫ toR_θ) ≫ isoR.hom) ≫ sndθ = 0 := by
          by_cases hgt2 : -Real.pi / 2 < (θ : ℝ)
          · have h2 : θ ∈ angIocNegPiDivTwoNegPiDivSix := ⟨hgt2, h16⟩
            have hls : isoR.hom ≫ sndθ = (augR₂ - augR₁) ≫
                (CategoryTheory.intervalModuleObjIso 𝓀 h2).inv := by
              have h := congrArg (fun m : Ran ⟶ M₂ ↦ m.app θ)
                (Limits.biprod.lift_snd (strictRightKanDiskNorthP₁ 𝓀)
                  (strictRightKanDiskNorthP₂ 𝓀))
              change isoR.hom ≫ sndθ = (strictRightKanDiskNorthP₂ 𝓀).app θ at h
              rw [h, strictRightKanDiskNorthP₂_app 𝓀 θ h2]
            rw [Category.assoc, hls, ← Category.assoc, Preadditive.comp_sub, hf₂, hf₁, sub_self,
              Limits.zero_comp]
          · have h2 : θ ∉ angIocNegPiDivTwoNegPiDivSix := fun h ↦ hgt2 h.1
            exact (CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 h2).eq_of_tgt _ _
        have htot : fstθ ≫ inlθ + sndθ ≫ inrθ = 𝟙 ((M₁ ⊞ M₂).obj θ) :=
          congrArg (fun m : M₁ ⊞ M₂ ⟶ M₁ ⊞ M₂ ↦ m.app θ) (Limits.biprod.total (X := M₁) (Y := M₂))
        have hfz : (f ≫ toR_θ) ≫ isoR.hom = 0 := by
          calc (f ≫ toR_θ) ≫ isoR.hom
              = ((f ≫ toR_θ) ≫ isoR.hom) ≫ 𝟙 _ := (Category.comp_id _).symm
            _ = ((f ≫ toR_θ) ≫ isoR.hom) ≫ (fstθ ≫ inlθ + sndθ ≫ inrθ) := by
                rw [htot]
            _ = 0 := by
                rw [Preadditive.comp_add, ← Category.assoc, hfst, Limits.zero_comp,
                  ← Category.assoc, hsnd, Limits.zero_comp, add_zero]
        have hfR : f ≫ toR_θ = 0 :=
          (cancel_mono isoR.hom).mp (hfz.trans Limits.zero_comp.symm)
        exact hι_mono.right_cancellation _ _ (hfR.trans Limits.zero_comp.symm)
      have haug_iso : IsIso augC := @isIso_of_mono_of_epi _ _ _ _ _ augC hmono hepi
      exact @asIso _ _ _ _ augC haug_iso
  refine isoIntervalModuleOfAugmentation 𝓀 Cen angIccNegFivePiDivSixNegPiDivSix hOut isoIn
    (fun {θ₁ θ₂} f hp hq ↦ ?_)
  have h1 := (mem_angIccNegFivePiDivSixNegPiDivSix.mp hp).2
  have h2 := (mem_angIccNegFivePiDivSixNegPiDivSix.mp hq).2
  have hnatR : Cen.map f ≫ toR.app (S.obj θ₂) = toR.app (S.obj θ₁) ≫ Ran.map f := by
    exact toR.naturality (S.map f)
  have haugNat : Ran.map f ≫
      strictRightKanAugment 𝓀 1 geodesicSphereDist_sixthRootDir_one_northDir θ₂ h2 =
      strictRightKanAugment 𝓀 1 geodesicSphereDist_sixthRootDir_one_northDir θ₁ h1 :=
    strictRightKanAugment_naturality 𝓀 1 geodesicSphereDist_sixthRootDir_one_northDir f h1 h2
  dsimp only [isoIn]
  exact (Category.assoc (Cen.map f) (toR.app (S.obj θ₂)) _).symm.trans
    ((congrArg (· ≫ strictRightKanAugment 𝓀 1 geodesicSphereDist_sixthRootDir_one_northDir θ₂ h2)
        hnatR).trans
      ((Category.assoc (toR.app (S.obj θ₁)) (Ran.map f) _).trans
        (congrArg (toR.app (S.obj θ₁) ≫ ·) haugNat)))

end StrictKanBarcodes

/-! ### Section 4: Capped Right Kan and Center Kan Barcodes on $\mathbb{D}^2$ at `northDir` -/

section CappedKanBarcodes

private def limitIsoOfConnectedConstAt {J : Type*} [SmallCategory J] [IsConnected J]
    {C : Type*} [Category* C] (D : J ⥤ C) [Limits.HasLimit D] (X : C)
    (ε : D ≅ (Functor.const J).obj X) (j₀ : J) :
    Limits.limit D ≅ X := by
  let c : Limits.Cone D := { pt := X, π := ε.inv }
  refine
    { hom := Limits.limit.π D j₀ ≫ ε.hom.app j₀
      inv := Limits.limit.lift D c
      hom_inv_id := by
        refine Limits.limit.hom_ext fun j ↦ ?_
        rw [Category.id_comp, Category.assoc, Limits.limit.lift_π]
        change (Limits.limit.π D j₀ ≫ ε.hom.app j₀) ≫ ε.inv.app j = Limits.limit.π D j
        have hconst : Limits.limit.π D j₀ ≫ ε.hom.app j₀ =
            Limits.limit.π D j ≫ ε.hom.app j := by
          refine constant_of_preserves_morphisms (fun k : J ↦ Limits.limit.π D k ≫ ε.hom.app k)
            (fun k₁ k₂ f ↦ ?_) j₀ j
          have hnat := ε.hom.naturality f
          dsimp at hnat
          rw [Category.comp_id] at hnat
          rw [← Limits.limit.w D f, Category.assoc, hnat]
        rw [hconst, Category.assoc, ε.hom_inv_id_app, Category.comp_id]
      inv_hom_id := by
        rw [← Category.assoc, Limits.limit.lift_π]
        exact ε.inv_hom_id_app j₀ }

private abbrev cappedNorthL :
    CappedSpaceTime ↥(geodesicSpherePreimage sixthRootSample) angularInterval ⥤
      CappedSpaceTime (GeodesicSphere 2) angularInterval :=
  cappedSpaceTimeIncl (geodesicSpherePreimage sixthRootSample) angularInterval

private abbrev cappedNorthS (θ : ↥angularInterval) :
    CappedSpaceTime (GeodesicSphere 2) angularInterval :=
  (cappedSliceFunctor (Y := GeodesicSphere 2) (X := angularInterval) ⟨northDir⟩).obj θ

private def cappedTopSA (θ : ↥angularInterval) :
    StructuredArrow (cappedNorthS θ) cappedNorthL :=
  StructuredArrow.mk
    (Y := (⟨sixthRootGeodesicSample 1, angularTop⟩ :
      CappedSpaceTime ↥(geodesicSpherePreimage sixthRootSample) angularInterval))
    (homOfLE (by
      rw [show angularTop = ⟨sSup angularInterval, isCappedInterval_angularInterval.sSup_mem⟩ from
        Subtype.ext sSup_angularInterval.symm]
      exact CappedSpaceTime.le_top isCappedInterval_angularInterval _ _))

private lemma cappedFutureCone_isConnected (θ : ↥angularInterval) :
    IsConnected (StructuredArrow (cappedNorthS θ) cappedNorthL) := by
  have : Nonempty (StructuredArrow (cappedNorthS θ) cappedNorthL) := ⟨cappedTopSA θ⟩
  refine IsConnected.of_constant_of_preserves_morphisms fun {α} F hF u v ↦ ?_
  have to_top : ∀ w : StructuredArrow (cappedNorthS θ) cappedNorthL,
      F w = F (cappedTopSA θ) := fun w ↦ by
    have hle : w.right ≤ (cappedTopSA θ).right := by
      have htop : (⟨sixthRootGeodesicSample 1,
          ⟨sSup angularInterval, isCappedInterval_angularInterval.sSup_mem⟩⟩ :
          CappedSpaceTime ↥(geodesicSpherePreimage sixthRootSample) angularInterval) =
          (cappedTopSA θ).right := by
        ext : 1
        · rfl
        · exact Subtype.ext sSup_angularInterval
      rw [← htop]; exact CappedSpaceTime.le_top isCappedInterval_angularInterval _ _
    exact hF (StructuredArrow.homMk (homOfLE hle) (Subsingleton.elim _ _))
  exact (to_top u).trans (to_top v).symm

private def cappedRightKanAugment (𝓀 : Type u) [Field 𝓀] (θ : ↥angularInterval) :
    (rightKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0
      sixthRootSample northDir).obj θ ⟶ ModuleCat.of 𝓀 𝓀 :=
  Limits.limit.π (StructuredArrow.proj (cappedNorthS θ) cappedNorthL ⋙
    phtGeodesicSubspaceFunctor 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
      0 sixthRootSample) (cappedTopSA θ) ≫
    (phtGeodesicSubspaceDisk₀Iso 𝓀 sixthRootSample).hom.app (cappedTopSA θ).right

private lemma cappedRightKanAugment_naturality (𝓀 : Type u) [Field 𝓀]
    {θ₁ θ₂ : ↥angularInterval} (f : θ₁ ⟶ θ₂) :
    (rightKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0
      sixthRootSample northDir).map f ≫ cappedRightKanAugment 𝓀 θ₂ =
      cappedRightKanAugment 𝓀 θ₁ := by
  let S := cappedSliceFunctor (Y := GeodesicSphere 2) (X := angularInterval) ⟨northDir⟩
  let G := phtGeodesicSubspaceFunctor 𝓀
    (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0 sixthRootSample
  let η := phtGeodesicSubspaceDisk₀Iso 𝓀 sixthRootSample
  have hlift : (rightKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0
        sixthRootSample northDir).map f ≫
      Limits.limit.π (StructuredArrow.proj (cappedNorthS θ₂) cappedNorthL ⋙ G) (cappedTopSA θ₂) =
      Limits.limit.π (StructuredArrow.proj (cappedNorthS θ₁) cappedNorthL ⋙ G)
        (cappedTopSA θ₁) := by
    change (cappedNorthL.pointwiseRightKanExtension G).map (S.map f) ≫
        Limits.limit.π (StructuredArrow.proj (S.obj θ₂) cappedNorthL ⋙ G) (cappedTopSA θ₂) = _
    rw [Functor.pointwiseRightKanExtension_map]
    exact Limits.limit.lift_π _ (cappedTopSA θ₂)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η.hom.app (cappedTopSA θ₂).right) hlift)

private def cappedRightKanAugmentIso (𝓀 : Type u) [Field 𝓀] (θ : ↥angularInterval) :
    (rightKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0
      sixthRootSample northDir).obj θ ≅ ModuleCat.of 𝓀 𝓀 := by
  let G := phtGeodesicSubspaceFunctor 𝓀
    (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0 sixthRootSample
  let η := phtGeodesicSubspaceDisk₀Iso 𝓀 sixthRootSample
  have : IsConnected (StructuredArrow (cappedNorthS θ) cappedNorthL) :=
    cappedFutureCone_isConnected θ
  let D : StructuredArrow (cappedNorthS θ) cappedNorthL ⥤ ModuleCat.{u} 𝓀 :=
    StructuredArrow.proj (cappedNorthS θ) cappedNorthL ⋙ G
  let ε : D ≅ (Functor.const _).obj (ModuleCat.of 𝓀 𝓀) :=
    Functor.isoWhiskerLeft (StructuredArrow.proj (cappedNorthS θ) cappedNorthL) η
  exact limitIsoOfConnectedConstAt D (ModuleCat.of 𝓀 𝓀) ε (cappedTopSA θ)

/-- Canonical isomorphism identifying capped `rightKanPHTAngular` on `𝔻²` at `northDir` with
`intervalModule 𝓀 Set.univ` across `Θ = [-π, 0]`. -/
def rightKanPHTAngularDiskNorthIso (𝓀 : Type u) [Field 𝓀] :
    rightKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
      0 sixthRootSample northDir ≅
    CategoryTheory.intervalModule 𝓀 (Set.univ : Set ↥angularInterval) :=
  isoIntervalModuleOfAugmentation 𝓀 _ Set.univ (fun _ h ↦ (h (Set.mem_univ _)).elim)
    (fun θ _ ↦ cappedRightKanAugmentIso 𝓀 θ)
    (fun f _ _ ↦ cappedRightKanAugment_naturality 𝓀 f)

/-- Canonical isomorphism identifying capped `centerKanPHTAngular` on `𝔻²` at `northDir` with
`intervalModule 𝓀 [-5π/6, 0]`. -/
def centerKanPHTAngularDiskNorthIso (𝓀 : Type u) [Field 𝓀] :
    centerKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
      0 sixthRootSample northDir ≅
    CategoryTheory.intervalModule 𝓀 angIccNegFivePiDivSixTop := by
  let Cen := centerKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
    0 sixthRootSample northDir
  let Lan := leftKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
    0 sixthRootSample northDir
  let Ran := rightKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
    0 sixthRootSample northDir
  let G := phtGeodesicSubspaceFunctor 𝓀
    (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0 sixthRootSample
  let η := phtGeodesicSubspaceDisk₀Iso 𝓀 sixthRootSample
  let S := cappedSliceFunctor (Y := GeodesicSphere 2) (X := angularInterval) ⟨northDir⟩
  let toR := centerToRightKanNatTrans cappedNorthL G
  let toL := leftToCenterKanNatTrans cappedNorthL G
  let lToR := leftToRightKanNatTrans cappedNorthL G
  have hOut : ∀ θ : ↥angularInterval, θ ∉ angIccNegFivePiDivSixTop → Limits.IsZero (Cen.obj θ) :=
    fun θ hθ ↦ by
      have hlt : (θ : ℝ) < -5 * Real.pi / 6 := by
        simpa [mem_angIccNegFivePiDivSixTop] using hθ
      have hZeroL : Limits.IsZero (Lan.obj θ) := by
        have hbot : -Real.pi ≤ (θ : ℝ) := θ.2.1
        have hlt0 : (θ : ℝ) < 0 := by linarith [Real.pi_pos]
        have hemp := isEmpty_costructuredArrow_of_lt_dist (by linarith [Real.pi_pos])
          (geodesicSpherePreimage sixthRootSample) ⟨northDir⟩ θ
          (by simpa [sSup_angularInterval] using hlt0) (fun v ↦ by
            obtain ⟨k, hk⟩ := v.2
            rw [dist_geodesicSphere, ← hk]
            linarith [pi_div_six_le_geodesicSphereDist_sixthRootDir_northDir k])
        exact isZero_of_id_eq_zero_rc <| Limits.colimit.hom_ext fun g ↦ (hemp.false g).elim
      exact isZero_image_of_isZero_src (lToR.app (S.obj θ)) hZeroL
  let isoIn : ∀ θ ∈ angIccNegFivePiDivSixTop, Cen.obj θ ≅ ModuleCat.of 𝓀 𝓀 := fun θ hθ ↦ by
    have h56 : -5 * Real.pi / 6 ≤ (θ : ℝ) := mem_angIccNegFivePiDivSixTop.mp hθ
    let augR : Ran.obj θ ⟶ ModuleCat.of 𝓀 𝓀 := cappedRightKanAugment 𝓀 θ
    let toR_θ : Cen.obj θ ⟶ Ran.obj θ := toR.app (S.obj θ)
    let toL_θ : Limits.colimit (CostructuredArrow.proj cappedNorthL (S.obj θ) ⋙ G) ⟶
        Cen.obj θ := toL.app (S.obj θ)
    let lToR_θ : Limits.colimit (CostructuredArrow.proj cappedNorthL (S.obj θ) ⋙ G) ⟶
        Ran.obj θ := lToR.app (S.obj θ)
    let augC : Cen.obj θ ⟶ ModuleCat.of 𝓀 𝓀 := toR_θ ≫ augR
    have hι_mono : Mono toR_θ :=
      inferInstanceAs (Mono (Limits.image.ι (lToR.app (S.obj θ))))
    have haug_iso : IsIso augR := (cappedRightKanAugmentIso 𝓀 θ).isIso_hom
    have haug_mono : Mono augR := @IsIso.mono_of_iso _ _ _ _ augR haug_iso
    have hmono : Mono augC :=
      ⟨fun u v huv ↦ hι_mono.right_cancellation u v
        (haug_mono.right_cancellation (u ≫ toR_θ) (v ≫ toR_θ)
          ((Category.assoc u toR_θ augR).symm.trans (huv.trans (Category.assoc v toR_θ augR))))⟩
    let c_minus : CostructuredArrow cappedNorthL (S.obj θ) :=
      CostructuredArrow.mk
        (Y := (⟨sixthRootGeodesicSample 1, ⟨(θ : ℝ) - Real.pi / 6,
          ⟨by linarith, by linarith [Real.pi_pos, θ.2.2]⟩⟩⟩ :
            CappedSpaceTime ↥(geodesicSpherePreimage sixthRootSample) angularInterval))
        (homOfLE (Or.inl (by
          change ((θ : ℝ) - Real.pi / 6) +
            dist (sixthRootGeodesicSample 1).1 ⟨northDir⟩ ≤ (θ : ℝ)
          rw [dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir,
            geodesicSphereDist_sixthRootDir_one_northDir]; linarith)))
    let ιc := Limits.colimit.ι (CostructuredArrow.proj cappedNorthL (S.obj θ) ⋙ G) c_minus
    have hfac : toL_θ ≫ toR_θ = lToR_θ := Limits.image.fac (lToR.app (S.obj θ))
    have heval : ιc ≫ lToR_θ ≫ augR = η.hom.app c_minus.left := by
      have hcol := colimit_ι_leftToRightKanNatTrans_limit_π_assoc cappedNorthL G (S.obj θ)
        c_minus (cappedTopSA θ) (η.hom.app (cappedTopSA θ).right)
      have hnat := η.hom.naturality (cappedNorthL.preimage (c_minus.hom ≫ (cappedTopSA θ).hom))
      dsimp only [Functor.comp_obj, Functor.const_obj_obj, Functor.const_obj_map] at hnat
      rw [Category.comp_id] at hnat
      exact hcol.trans hnat
    have hcomp : (ιc ≫ toL_θ) ≫ augC = η.hom.app c_minus.left :=
      (Category.assoc ιc toL_θ augC).trans
        ((congrArg (ιc ≫ ·)
          ((Category.assoc toL_θ toR_θ augR).symm.trans (congrArg (· ≫ augR) hfac))).trans heval)
    have hepi : Epi augC := epi_of_epi_fac hcomp
    have haug_isoC : IsIso augC := @isIso_of_mono_of_epi _ _ _ _ _ augC hmono hepi
    exact @asIso _ _ _ _ augC haug_isoC
  refine isoIntervalModuleOfAugmentation 𝓀 Cen angIccNegFivePiDivSixTop hOut isoIn
    (fun f _ _ ↦ ?_)
  have hnatR : Cen.map f ≫ toR.app (S.obj _) = toR.app (S.obj _) ≫ Ran.map f := by
    exact toR.naturality (S.map f)
  have haugNat : Ran.map f ≫ cappedRightKanAugment 𝓀 _ = cappedRightKanAugment 𝓀 _ :=
    cappedRightKanAugment_naturality 𝓀 f
  dsimp only [isoIn]
  exact (Category.assoc (Cen.map f) (toR.app (S.obj _)) _).symm.trans
    ((congrArg (· ≫ cappedRightKanAugment 𝓀 _) hnatR).trans
      ((Category.assoc (toR.app (S.obj _)) (Ran.map f) _).trans
        (congrArg (toR.app (S.obj _) ≫ ·) haugNat)))

end CappedKanBarcodes

end

end Papers.arxiv_2507_22816
