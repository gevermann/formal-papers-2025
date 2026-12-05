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

public import Papers.arxiv_2507_22816.DiskExamples
public import TauCeti.CategoryTheory.Preadditive.Indecomposable

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.IsConnected

/-!
# Left Kan Barcode Decomposition of $\mathbb{D}^2$ at the North Pole

This module defines the $\Theta = [-\pi, 0]$ benchmark subintervals and proves the complete left
Kan barcode decomposition of $\mathrm{PHT}_0^\Theta(\mathbb{D}^2)$ from the six equidistant
directions $A_6$ at $w = e^{i\pi/2}$ (`[-5π/6, 0] ⊕ [-5π/6, -π/2)`), following Section 3.3 and
Example 3.9 of Shreya Arya and Justin Curry, *Kan Approximations of the Persistent Homology
Transform* (`arXiv:2507.22816`). Right Kan, center Kan, regular hexagon $\widehat{M}$, and
direction-wise benchmark decompositions are developed in
`Papers.arxiv_2507_22816.RightAndCenterKanBarcodes` and
`Papers.arxiv_2507_22816.HexagonAndDirectionBenchmarks`.

## Main declarations

- `Papers.arxiv_2507_22816.angIccNegFivePiDivSixTop`,
  `Papers.arxiv_2507_22816.angIcoNegFivePiDivSixNegPiDivTwo`,
  `Papers.arxiv_2507_22816.angIccNegPiNegPiDivSix`,
  `Papers.arxiv_2507_22816.angIocNegPiDivTwoNegPiDivSix`,
  `Papers.arxiv_2507_22816.angIccNegFivePiDivSixNegPiDivSix`: benchmark barcode subintervals of
  `angularInterval = [-π, 0]`.
- `Papers.arxiv_2507_22816.diskLeftKanAugment`: canonical cocone augmentation from
  `leftKanPHTAngular` on $\mathbb{D}^2$ to `ModuleCat.of 𝓀 𝓀`.
- `Papers.arxiv_2507_22816.leftKanPHTAngularDiskNorthIso`: full barcode decomposition
  `intervalModule 𝓀 [-5π/6, 0] ⊞ intervalModule 𝓀 [-5π/6, -π/2)`.

## Source correspondence

- Section 3.3, Examples 3.8 & 3.9 (`\label{ex:right-Kan-disc}`,
  lines 709–728): `leftKanPHTAngularDiskNorthIso` and barcode subintervals.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2507_22816

noncomputable section

universe u

/-! ### Section 4: Angular Barcode Intervals and Natural Isomorphism Helpers -/

/-- The closed interval `[-5π/6, 0]` in `↥angularInterval`. -/
def angIccNegFivePiDivSixTop : Set ↥angularInterval :=
  Set.Icc angNegFivePiDivSix angularTop

/-- The half-open interval `[-5π/6, -π/2)` in `↥angularInterval`. -/
def angIcoNegFivePiDivSixNegPiDivTwo : Set ↥angularInterval :=
  Set.Ico angNegFivePiDivSix angNegPiDivTwo

/-- The closed interval `[-π, -π/6]` in `↥angularInterval`. -/
def angIccNegPiNegPiDivSix : Set ↥angularInterval :=
  Set.Icc angNegPi angNegPiDivSix

/-- The half-open interval `(-π/2, -π/6]` in `↥angularInterval`. -/
def angIocNegPiDivTwoNegPiDivSix : Set ↥angularInterval :=
  Set.Ioc angNegPiDivTwo angNegPiDivSix

/-- The closed interval `[-5π/6, -π/6]` in `↥angularInterval`. -/
def angIccNegFivePiDivSixNegPiDivSix : Set ↥angularInterval :=
  Set.Icc angNegFivePiDivSix angNegPiDivSix

/-- Order-connectedness of `angIccNegFivePiDivSixTop`. -/
instance instOrdConnectedAngIccNegFivePiDivSixTop :
    angIccNegFivePiDivSixTop.OrdConnected := Set.ordConnected_Icc
/-- Order-connectedness of `angIcoNegFivePiDivSixNegPiDivTwo`. -/
instance instOrdConnectedAngIcoNegFivePiDivSixNegPiDivTwo :
    angIcoNegFivePiDivSixNegPiDivTwo.OrdConnected := Set.ordConnected_Ico
/-- Order-connectedness of `angIccNegPiNegPiDivSix`. -/
instance instOrdConnectedAngIccNegPiNegPiDivSix :
    angIccNegPiNegPiDivSix.OrdConnected := Set.ordConnected_Icc
/-- Order-connectedness of `angIocNegPiDivTwoNegPiDivSix`. -/
instance instOrdConnectedAngIocNegPiDivTwoNegPiDivSix :
    angIocNegPiDivTwoNegPiDivSix.OrdConnected := Set.ordConnected_Ioc
/-- Order-connectedness of `angIccNegFivePiDivSixNegPiDivSix`. -/
instance instOrdConnectedAngIccNegFivePiDivSixNegPiDivSix :
    angIccNegFivePiDivSixNegPiDivSix.OrdConnected := Set.ordConnected_Icc

@[simp] lemma mem_angIccNegFivePiDivSixTop {θ : ↥angularInterval} :
    θ ∈ angIccNegFivePiDivSixTop ↔ -5 * Real.pi / 6 ≤ (θ : ℝ) := by
  change (-5 * Real.pi / 6 ≤ (θ : ℝ) ∧ (θ : ℝ) ≤ 0) ↔ -5 * Real.pi / 6 ≤ (θ : ℝ)
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, θ.2.2⟩⟩

@[simp] lemma mem_angIcoNegFivePiDivSixNegPiDivTwo {θ : ↥angularInterval} :
    θ ∈ angIcoNegFivePiDivSixNegPiDivTwo ↔
      -5 * Real.pi / 6 ≤ (θ : ℝ) ∧ (θ : ℝ) < -Real.pi / 2 := Iff.rfl

@[simp] lemma mem_angIccNegPiNegPiDivSix {θ : ↥angularInterval} :
    θ ∈ angIccNegPiNegPiDivSix ↔ (θ : ℝ) ≤ -Real.pi / 6 := by
  change (-Real.pi ≤ (θ : ℝ) ∧ (θ : ℝ) ≤ -Real.pi / 6) ↔ (θ : ℝ) ≤ -Real.pi / 6
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨θ.2.1, h⟩⟩

@[simp] lemma mem_angIocNegPiDivTwoNegPiDivSix {θ : ↥angularInterval} :
    θ ∈ angIocNegPiDivTwoNegPiDivSix ↔
      -Real.pi / 2 < (θ : ℝ) ∧ (θ : ℝ) ≤ -Real.pi / 6 := Iff.rfl

@[simp] lemma mem_angIccNegFivePiDivSixNegPiDivSix {θ : ↥angularInterval} :
    θ ∈ angIccNegFivePiDivSixNegPiDivSix ↔
      -5 * Real.pi / 6 ≤ (θ : ℝ) ∧ (θ : ℝ) ≤ -Real.pi / 6 := Iff.rfl

private lemma isZero_of_id_eq_zero_db {C : Type*} [Category* C] [Limits.HasZeroMorphisms C]
    {X : C} (h0 : (𝟙 X : X ⟶ X) = 0) : Limits.IsZero X :=
  ⟨fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by change f = 0; rw [← Category.id_comp f, h0, Limits.zero_comp]⟩⟩,
    fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by change f = 0; rw [← Category.comp_id f, h0, Limits.comp_zero]⟩⟩⟩

private lemma isZero_colimit_of_forall_isZero_db {J : Type} [SmallCategory J] {C : Type*}
    [Category* C] [Limits.HasZeroMorphisms C] [Limits.HasColimitsOfSize.{0, 0} C] (D : J ⥤ C)
    (hD : ∀ j : J, Limits.IsZero (D.obj j)) : Limits.IsZero (Limits.colimit D) :=
  isZero_of_id_eq_zero_db <| Limits.colimit.hom_ext fun j ↦ by
    rw [Category.comp_id, Limits.comp_zero]; exact (hD j).eq_of_src _ _

private lemma isZero_limit_of_forall_isZero_db {J : Type} [SmallCategory J] {C : Type*}
    [Category* C] [Limits.HasZeroMorphisms C] [Limits.HasLimitsOfSize.{0, 0} C] (D : J ⥤ C)
    (hD : ∀ j : J, Limits.IsZero (D.obj j)) : Limits.IsZero (Limits.limit D) :=
  isZero_of_id_eq_zero_db <| Limits.limit.hom_ext fun j ↦ by
    rw [Category.id_comp, Limits.zero_comp]; exact (hD j).eq_of_tgt _ _

private lemma diskGeodesicCone_le_iff {A : Set (SphereDir 2)}
    {p q : CappedSpaceTime ↥(geodesicSpherePreimage A) angularInterval}
    (hq : (q.param : ℝ) < 0) :
    p ≤ q ↔ (p.param : ℝ) + geodesicSphereDist p.dir.1.toSphereDir q.dir.1.toSphereDir ≤
      (q.param : ℝ) := by
  rw [CappedSpaceTime.le_iff_of_isCappedInterval isCappedInterval_angularInterval,
    sSup_angularInterval]
  simp only [Subtype.dist_eq, dist_geodesicSphere]
  exact ⟨fun h ↦ h.resolve_right hq.ne, Or.inl⟩

/-! ### Left Kan Extension Barcode of `𝔻²` at `northDir` (`[-5π/6, 0] ⊕ [-5π/6, -π/2)`) -/

private lemma disk_leftKan_pastCone_empty (θ : ↥angularInterval) (hθ : (θ : ℝ) < -5 * Real.pi / 6) :
    IsEmpty (CostructuredArrow
      (cappedSpaceTimeIncl (geodesicSpherePreimage sixthRootSample) angularInterval)
      ⟨⟨northDir⟩, θ⟩) where
  false g := by
    have hpi := Real.pi_pos
    have hθ_lt : (θ : ℝ) < 0 := by linarith
    have hle : (g.left.param : ℝ) + geodesicSphereDist g.left.dir.1.toSphereDir northDir ≤
        (θ : ℝ) := by
      rcases (CappedSpaceTime.le_iff_of_isCappedInterval isCappedInterval_angularInterval).mp
        g.hom.le with h | htop
      · simpa [dist_geodesicSphere] using h
      · rw [sSup_angularInterval] at htop; exact False.elim (hθ_lt.ne htop)
    obtain ⟨k, hk⟩ := g.left.dir.2
    rw [← hk] at hle
    have hmin := pi_div_six_le_geodesicSphereDist_sixthRootDir_northDir k
    linarith [g.left.param.2.1]

private lemma disk_leftKan_isZero_of_lt (𝓀 : Type u) [Field 𝓀] (θ : ↥angularInterval)
    (hθ : (θ : ℝ) < -5 * Real.pi / 6) :
    Limits.IsZero ((leftKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
      0 sixthRootSample northDir).obj θ) := by
  have hemp := disk_leftKan_pastCone_empty θ hθ
  exact isZero_colimit_of_forall_isZero_db _ fun g ↦ (hemp.false g).elim

private lemma disk_leftKan_split_regime (θ : ↥angularInterval)
    (hlo : -5 * Real.pi / 6 ≤ (θ : ℝ)) (hhi : (θ : ℝ) < -Real.pi / 2) :
    let v₁ := sixthRootGeodesicSample 1
    let v₂ := sixthRootGeodesicSample 2
    v₁ ≠ v₂ ∧
    dist v₁.1 ⟨northDir⟩ ≤ (θ : ℝ) - (-Real.pi) ∧
    dist v₂.1 ⟨northDir⟩ ≤ (θ : ℝ) - (-Real.pi) ∧
    (∀ v : ↥(geodesicSpherePreimage sixthRootSample),
      dist v.1 ⟨northDir⟩ ≤ (θ : ℝ) - (-Real.pi) → v = v₁ ∨ v = v₂) ∧
    (θ : ℝ) - (-Real.pi) < dist v₁.1 v₂.1 + dist v₂.1 ⟨northDir⟩ ∧
    (θ : ℝ) - (-Real.pi) < dist v₁.1 v₂.1 + dist v₁.1 ⟨northDir⟩ := by
  have hpi := Real.pi_pos
  refine ⟨fun h ↦ sixthRootDir_one_ne_two (congrArg (fun z ↦ z.1.toSphereDir) h),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir,
      geodesicSphereDist_sixthRootDir_one_northDir]; linarith
  · rw [dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir,
      geodesicSphereDist_sixthRootDir_two_northDir]; linarith
  · intro v hv
    obtain ⟨k, hk⟩ := v.2
    rw [dist_geodesicSphere, ← hk] at hv
    rcases fin6_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [geodesicSphereDist_sixthRootDir_zero_northDir] at hv; linarith
    · left; exact Subtype.ext (GeodesicSphere.ext hk.symm)
    · right; exact Subtype.ext (GeodesicSphere.ext hk.symm)
    · rw [geodesicSphereDist_sixthRootDir_three_northDir] at hv; linarith
    · rw [geodesicSphereDist_sixthRootDir_four_northDir] at hv; linarith
    · rw [geodesicSphereDist_sixthRootDir_five_northDir] at hv; linarith
  · rw [dist_geodesicSphere, dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir,
      sixthRootGeodesicSample_coe_toSphereDir, geodesicSphereDist_sixthRootDir_one_two,
      geodesicSphereDist_sixthRootDir_two_northDir]; linarith
  · rw [dist_geodesicSphere, dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir,
      sixthRootGeodesicSample_coe_toSphereDir, geodesicSphereDist_sixthRootDir_one_two,
      geodesicSphereDist_sixthRootDir_one_northDir]; linarith

private lemma disk_leftKan_conn_regime (θ : ↥angularInterval)
    (hlo : -Real.pi / 2 ≤ (θ : ℝ)) (hhi : (θ : ℝ) < 0) :
    IsConnected (CostructuredArrow
      (cappedSpaceTimeIncl (geodesicSpherePreimage sixthRootSample) angularInterval)
      ⟨⟨northDir⟩, θ⟩) := by
  have hpi := Real.pi_pos
  let L := cappedSpaceTimeIncl (geodesicSpherePreimage sixthRootSample) angularInterval
  let P₁ : ↥(pastLightConeSet (geodesicSpherePreimage sixthRootSample) angularInterval
      ⟨northDir⟩ θ) :=
    ⟨⟨sixthRootGeodesicSample 1, ⟨(θ : ℝ) - Real.pi / 6, ⟨by linarith, by linarith⟩⟩⟩, by
      simp only [mem_pastLightConeSet_iff, dist_geodesicSphere,
        sixthRootGeodesicSample_coe_toSphereDir, geodesicSphereDist_sixthRootDir_one_northDir]
      linarith⟩
  let P₂ : ↥(pastLightConeSet (geodesicSpherePreimage sixthRootSample) angularInterval
      ⟨northDir⟩ θ) :=
    ⟨⟨sixthRootGeodesicSample 2, ⟨(θ : ℝ) - Real.pi / 6, ⟨by linarith, by linarith⟩⟩⟩, by
      simp only [mem_pastLightConeSet_iff, dist_geodesicSphere,
        sixthRootGeodesicSample_coe_toSphereDir, geodesicSphereDist_sixthRootDir_two_northDir]
      linarith⟩
  let PL : ↥(pastLightConeSet (geodesicSpherePreimage sixthRootSample) angularInterval
      ⟨northDir⟩ θ) :=
    ⟨⟨sixthRootGeodesicSample 1, ⟨(θ : ℝ) - Real.pi / 2, ⟨by linarith, by linarith⟩⟩⟩, by
      simp only [mem_pastLightConeSet_iff, dist_geodesicSphere,
        sixthRootGeodesicSample_coe_toSphereDir, geodesicSphereDist_sixthRootDir_one_northDir]
      linarith⟩
  have hPL_P1 : PL ≤ P₁ := by
    change PL.1 ≤ P₁.1
    rw [diskGeodesicCone_le_iff (by change (θ : ℝ) - Real.pi / 6 < 0; linarith)]
    change (θ : ℝ) - Real.pi / 2 + geodesicSphereDist (sixthRootDir 1) (sixthRootDir 1) ≤
      (θ : ℝ) - Real.pi / 6
    rw [geodesicSphereDist_self]; linarith
  have hPL_P2 : PL ≤ P₂ := by
    change PL.1 ≤ P₂.1
    rw [diskGeodesicCone_le_iff (by change (θ : ℝ) - Real.pi / 6 < 0; linarith)]
    change (θ : ℝ) - Real.pi / 2 + geodesicSphereDist (sixthRootDir 1) (sixthRootDir 2) ≤
      (θ : ℝ) - Real.pi / 6
    rw [geodesicSphereDist_sixthRootDir_one_two]; linarith
  have hConeConn : IsConnected ↥(pastLightConeSet (geodesicSpherePreimage sixthRootSample)
      angularInterval ⟨northDir⟩ θ) := by
    have : Nonempty ↥(pastLightConeSet (geodesicSpherePreimage sixthRootSample) angularInterval
        ⟨northDir⟩ θ) := ⟨P₁⟩
    refine IsConnected.of_constant_of_preserves_morphisms fun {α} F hF u v ↦ ?_
    have to_P1 : ∀ x : ↥(pastLightConeSet (geodesicSpherePreimage sixthRootSample) angularInterval
        ⟨northDir⟩ θ), F x = F P₁ := fun x ↦ by
      obtain ⟨k, hk⟩ := x.1.dir.2
      have hx_cone : (x.1.param : ℝ) + geodesicSphereDist (sixthRootDir k) northDir ≤ (θ : ℝ) := by
        have h := x.2
        simp only [mem_pastLightConeSet_iff, dist_geodesicSphere, ← hk] at h
        exact h
      have hx_le_P1 : ∀ (hk1 : x.1 ≤ P₁.1), F x = F P₁ := fun hk1 ↦
        hF (homOfLE (Subtype.coe_le_coe.mp hk1) : x ⟶ P₁)
      have hx_le_P2 : ∀ (hk2 : x.1 ≤ P₂.1), F x = F P₁ := fun hk2 ↦
        (hF (homOfLE (Subtype.coe_le_coe.mp hk2) : x ⟶ P₂)).trans
          ((hF (homOfLE (Subtype.coe_le_coe.mp hPL_P2) : PL ⟶ P₂)).symm.trans
            (hF (homOfLE (Subtype.coe_le_coe.mp hPL_P1) : PL ⟶ P₁)))
      rcases fin6_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl
      · refine hx_le_P1 ((diskGeodesicCone_le_iff
          (by change (θ : ℝ) - Real.pi / 6 < 0; linarith)).mpr ?_)
        change (x.1.param : ℝ) + geodesicSphereDist x.1.dir.1.toSphereDir (sixthRootDir 1) ≤
          (θ : ℝ) - Real.pi / 6
        rw [← hk, geodesicSphereDist_sixthRootDir_zero_one]
        rw [geodesicSphereDist_sixthRootDir_zero_northDir] at hx_cone; linarith
      · refine hx_le_P1 ((diskGeodesicCone_le_iff
          (by change (θ : ℝ) - Real.pi / 6 < 0; linarith)).mpr ?_)
        change (x.1.param : ℝ) + geodesicSphereDist x.1.dir.1.toSphereDir (sixthRootDir 1) ≤
          (θ : ℝ) - Real.pi / 6
        rw [← hk, geodesicSphereDist_self]
        rw [geodesicSphereDist_sixthRootDir_one_northDir] at hx_cone; linarith
      · refine hx_le_P2 ((diskGeodesicCone_le_iff
          (by change (θ : ℝ) - Real.pi / 6 < 0; linarith)).mpr ?_)
        change (x.1.param : ℝ) + geodesicSphereDist x.1.dir.1.toSphereDir (sixthRootDir 2) ≤
          (θ : ℝ) - Real.pi / 6
        rw [← hk, geodesicSphereDist_self]
        rw [geodesicSphereDist_sixthRootDir_two_northDir] at hx_cone; linarith
      · refine hx_le_P2 ((diskGeodesicCone_le_iff
          (by change (θ : ℝ) - Real.pi / 6 < 0; linarith)).mpr ?_)
        change (x.1.param : ℝ) + geodesicSphereDist x.1.dir.1.toSphereDir (sixthRootDir 2) ≤
          (θ : ℝ) - Real.pi / 6
        rw [← hk, geodesicSphereDist_sixthRootDir_three_two]
        rw [geodesicSphereDist_sixthRootDir_three_northDir] at hx_cone; linarith
      · refine hx_le_P2 ((diskGeodesicCone_le_iff
          (by change (θ : ℝ) - Real.pi / 6 < 0; linarith)).mpr ?_)
        change (x.1.param : ℝ) + geodesicSphereDist x.1.dir.1.toSphereDir (sixthRootDir 2) ≤
          (θ : ℝ) - Real.pi / 6
        rw [← hk, geodesicSphereDist_sixthRootDir_four_two]
        rw [geodesicSphereDist_sixthRootDir_four_northDir] at hx_cone; linarith
      · refine hx_le_P1 ((diskGeodesicCone_le_iff
          (by change (θ : ℝ) - Real.pi / 6 < 0; linarith)).mpr ?_)
        change (x.1.param : ℝ) + geodesicSphereDist x.1.dir.1.toSphereDir (sixthRootDir 1) ≤
          (θ : ℝ) - Real.pi / 6
        rw [← hk, geodesicSphereDist_sixthRootDir_five_one]
        rw [geodesicSphereDist_sixthRootDir_five_northDir] at hx_cone; linarith
    exact (to_P1 u).trans (to_P1 v).symm
  let eqv := costructuredArrowEquivPastLightCone isCappedInterval_angularInterval
    (geodesicSpherePreimage sixthRootSample) ⟨northDir⟩ θ
    (by simpa [sSup_angularInterval] using hhi)
  exact isConnected_of_equivalent eqv.symm

private lemma disk_leftKan_conn_top :
    IsConnected (CostructuredArrow
      (cappedSpaceTimeIncl (geodesicSpherePreimage sixthRootSample) angularInterval)
      ⟨⟨northDir⟩, angularTop⟩) := by
  let topDir : CappedSpaceTime ↥(geodesicSpherePreimage sixthRootSample) angularInterval :=
    ⟨sixthRootGeodesicSample 1, angularTop⟩
  have hleTop : ∀ p : CappedSpaceTime (GeodesicSphere 2) angularInterval,
      p ≤ ⟨⟨northDir⟩, angularTop⟩ := fun p ↦ by
    rw [show angularTop = ⟨sSup angularInterval, isCappedInterval_angularInterval.sSup_mem⟩ from
      Subtype.ext sSup_angularInterval.symm]
    exact CappedSpaceTime.le_top isCappedInterval_angularInterval p ⟨northDir⟩
  let gTop : CostructuredArrow
      (cappedSpaceTimeIncl (geodesicSpherePreimage sixthRootSample) angularInterval)
      ⟨⟨northDir⟩, angularTop⟩ :=
    CostructuredArrow.mk (Y := topDir) (homOfLE (hleTop _))
  have : Nonempty (CostructuredArrow
      (cappedSpaceTimeIncl (geodesicSpherePreimage sixthRootSample) angularInterval)
      ⟨⟨northDir⟩, angularTop⟩) := ⟨gTop⟩
  refine IsConnected.of_constant_of_preserves_morphisms fun {α} F hF u v ↦ ?_
  have to_top : ∀ w : CostructuredArrow
      (cappedSpaceTimeIncl (geodesicSpherePreimage sixthRootSample) angularInterval)
      ⟨⟨northDir⟩, angularTop⟩, F w = F gTop := fun w ↦ by
    have hle : w.left ≤ topDir := by
      have htop : (⟨sixthRootGeodesicSample 1,
          ⟨sSup angularInterval, isCappedInterval_angularInterval.sSup_mem⟩⟩ :
          CappedSpaceTime ↥(geodesicSpherePreimage sixthRootSample) angularInterval) = topDir := by
        ext <;> simp [topDir]
      rw [← htop]
      exact CappedSpaceTime.le_top isCappedInterval_angularInterval _ _
    exact hF (CostructuredArrow.homMk (homOfLE hle) (Subsingleton.elim _ _))
  exact (to_top u).trans (to_top v).symm

/-- Canonical cocone map from `leftKanPHTAngular ... northDir` to `ModuleCat.of 𝓀 𝓀`. -/
def diskLeftKanAugment (𝓀 : Type u) [Field 𝓀] (θ : ↥angularInterval) :
    (leftKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
      0 sixthRootSample northDir).obj θ ⟶ ModuleCat.of 𝓀 𝓀 :=
  Limits.colimit.desc _
    { pt := ModuleCat.of 𝓀 𝓀
      ι :=
        { app := fun g ↦ (phtGeodesicSubspaceDisk₀Iso 𝓀 sixthRootSample).hom.app g.left
          naturality := fun {g g'} f ↦ by
            dsimp only [Functor.comp_obj, Functor.const_obj_obj, Functor.const_obj_map]
            rw [Category.comp_id]
            exact (phtGeodesicSubspaceDisk₀Iso 𝓀 sixthRootSample).hom.naturality f.left } }

private lemma diskLeftKanAugment_naturality (𝓀 : Type u) [Field 𝓀]
    {θ₁ θ₂ : ↥angularInterval} (f : θ₁ ⟶ θ₂) :
    (leftKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
      0 sixthRootSample northDir).map f ≫ diskLeftKanAugment 𝓀 θ₂ =
      diskLeftKanAugment 𝓀 θ₁ := by
  apply Limits.colimit.hom_ext fun g ↦ ?_
  let L := cappedSpaceTimeIncl (geodesicSpherePreimage sixthRootSample) angularInterval
  let S := cappedSliceFunctor (Y := GeodesicSphere 2) (X := angularInterval) ⟨northDir⟩
  let G := phtGeodesicSubspaceFunctor 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
    0 sixthRootSample
  let ι₁ : G.obj g.left ⟶ (leftKanPHTAngular 𝓀
      (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0 sixthRootSample northDir).obj θ₁ :=
    Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ₁) ⋙ G) g
  have hpre : ι₁ ≫ (leftKanPHTAngular 𝓀
      (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0 sixthRootSample northDir).map f =
      Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ₂) ⋙ G)
        ((CostructuredArrow.map (S.map f)).obj g) := Limits.colimit.ι_desc _ g
  have haug₁ : ι₁ ≫ diskLeftKanAugment 𝓀 θ₁ =
      (phtGeodesicSubspaceDisk₀Iso 𝓀 sixthRootSample).hom.app g.left :=
    Limits.colimit.ι_desc _ g
  have haug₂ : Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ₂) ⋙ G)
        ((CostructuredArrow.map (S.map f)).obj g) ≫ diskLeftKanAugment 𝓀 θ₂ =
      (phtGeodesicSubspaceDisk₀Iso 𝓀 sixthRootSample).hom.app g.left :=
    Limits.colimit.ι_desc _ ((CostructuredArrow.map (S.map f)).obj g)
  calc ι₁ ≫ ((leftKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
        0 sixthRootSample northDir).map f ≫ diskLeftKanAugment 𝓀 θ₂)
      = (ι₁ ≫ (leftKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
          0 sixthRootSample northDir).map f) ≫ diskLeftKanAugment 𝓀 θ₂ :=
        (Category.assoc _ _ _).symm
    _ = Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ₂) ⋙ G)
          ((CostructuredArrow.map (S.map f)).obj g) ≫ diskLeftKanAugment 𝓀 θ₂ :=
        congrArg (· ≫ diskLeftKanAugment 𝓀 θ₂) hpre
    _ = (phtGeodesicSubspaceDisk₀Iso 𝓀 sixthRootSample).hom.app g.left := haug₂
    _ = ι₁ ≫ diskLeftKanAugment 𝓀 θ₁ := haug₁.symm

/-- Canonical isomorphism identifying the degree-`0` angular left Kan extension on `𝔻²` from
`sixthRootSample` at `northDir` with the direct sum `intervalModule 𝓀 [-5π/6, 0] ⊞
intervalModule 𝓀 [-5π/6, -π/2)`. -/
def leftKanPHTAngularDiskNorthIso (𝓀 : Type u) [Field 𝓀] :
    leftKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
      0 sixthRootSample northDir ≅
    CategoryTheory.intervalModule 𝓀 angIccNegFivePiDivSixTop ⊞
      CategoryTheory.intervalModule 𝓀 angIcoNegFivePiDivSixNegPiDivTwo := by
  classical
  let Lan := leftKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
    0 sixthRootSample northDir
  let M₁ := CategoryTheory.intervalModule 𝓀 angIccNegFivePiDivSixTop
  let M₂ := CategoryTheory.intervalModule 𝓀 angIcoNegFivePiDivSixNegPiDivTwo
  let K := ModuleCat.of 𝓀 𝓀
  let G := phtGeodesicSubspaceFunctor 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
    0 sixthRootSample
  let L := cappedSpaceTimeIncl (geodesicSpherePreimage sixthRootSample) angularInterval
  let S := cappedSliceFunctor (Y := GeodesicSphere 2) (X := angularInterval) ⟨northDir⟩
  let ηDisk := phtGeodesicSubspaceDisk₀Iso 𝓀 sixthRootSample
  let conePt1 : ∀ (θ : ↥angularInterval) (hlo : -5 * Real.pi / 6 ≤ (θ : ℝ)),
      CostructuredArrow L (S.obj θ) := fun θ hlo ↦
    CostructuredArrow.mk
      (Y := (⟨sixthRootGeodesicSample 1, ⟨(θ : ℝ) - Real.pi / 6,
        ⟨by linarith, by linarith [Real.pi_pos, θ.2.2]⟩⟩⟩ : GeodesicSpaceTime sixthRootSample))
      (homOfLE (Or.inl (by
        change ((θ : ℝ) - Real.pi / 6) +
          dist (sixthRootGeodesicSample 1).1 ⟨northDir⟩ ≤ (θ : ℝ)
        rw [dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir,
          geodesicSphereDist_sixthRootDir_one_northDir]; linarith)))
  let conePt2 : ∀ (θ : ↥angularInterval) (hlo : -5 * Real.pi / 6 ≤ (θ : ℝ)),
      CostructuredArrow L (S.obj θ) := fun θ hlo ↦
    CostructuredArrow.mk
      (Y := (⟨sixthRootGeodesicSample 2, ⟨(θ : ℝ) - Real.pi / 6,
        ⟨by linarith, by linarith [Real.pi_pos, θ.2.2]⟩⟩⟩ : GeodesicSpaceTime sixthRootSample))
      (homOfLE (Or.inl (by
        change ((θ : ℝ) - Real.pi / 6) +
          dist (sixthRootGeodesicSample 2).1 ⟨northDir⟩ ≤ (θ : ℝ)
        rw [dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir,
          geodesicSphereDist_sixthRootDir_two_northDir]; linarith)))
  have hConeDir : ∀ (θ : ↥angularInterval) (hhi : (θ : ℝ) < -Real.pi / 2)
      (g : CostructuredArrow L (S.obj θ)),
      g.left.dir = sixthRootGeodesicSample 1 ∨ g.left.dir = sixthRootGeodesicSample 2 :=
    fun θ hhi g ↦ by
      have hθ_lt : (θ : ℝ) < 0 := by linarith [Real.pi_pos]
      have hg_le : (g.left.param : ℝ) + geodesicSphereDist g.left.dir.1.toSphereDir northDir ≤
          (θ : ℝ) := by
        rcases (CappedSpaceTime.le_iff_of_isCappedInterval isCappedInterval_angularInterval).mp
          g.hom.le with h | htop
        · change (g.left.param : ℝ) + dist g.left.dir.1 ⟨northDir⟩ ≤ (θ : ℝ) at h
          rwa [dist_geodesicSphere] at h
        · rw [sSup_angularInterval] at htop; exact False.elim (hθ_lt.ne htop)
      obtain ⟨k, hk⟩ := g.left.dir.2
      rw [← hk] at hg_le
      have hpi := Real.pi_pos
      rcases fin6_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [geodesicSphereDist_sixthRootDir_zero_northDir] at hg_le; linarith [g.left.param.2.1]
      · left; exact Subtype.ext (GeodesicSphere.ext hk.symm)
      · right; exact Subtype.ext (GeodesicSphere.ext hk.symm)
      · rw [geodesicSphereDist_sixthRootDir_three_northDir] at hg_le; linarith [g.left.param.2.1]
      · rw [geodesicSphereDist_sixthRootDir_four_northDir] at hg_le; linarith [g.left.param.2.1]
      · rw [geodesicSphereDist_sixthRootDir_five_northDir] at hg_le; linarith [g.left.param.2.1]
  have hNoCross : ∀ (θ : ↥angularInterval) (hhi : (θ : ℝ) < -Real.pi / 2)
      {g g' : CostructuredArrow L (S.obj θ)} (_ : g ⟶ g'),
      g.left.dir = g'.left.dir := fun θ hhi {g g'} f ↦ by
    have hpi := Real.pi_pos
    have hβ : (θ : ℝ) < 0 := by linarith
    obtain ⟨_, _, _, _, hgap₁, hgap₂⟩ :=
      disk_leftKan_split_regime θ (by
        have hg_le : (g.left.param : ℝ) + dist g.left.dir.1 ⟨northDir⟩ ≤ (θ : ℝ) := by
          rcases (CappedSpaceTime.le_iff_of_isCappedInterval isCappedInterval_angularInterval).mp
            g.hom.le with h | htop
          · exact h
          · rw [sSup_angularInterval] at htop; exact False.elim (hβ.ne htop)
        have hmin := pi_div_six_le_geodesicSphereDist_sixthRootDir_northDir g.left.dir.2.choose
        rw [dist_geodesicSphere, ← g.left.dir.2.choose_spec] at hg_le
        linarith [g.left.param.2.1]) hhi
    rcases hConeDir θ hhi g with hg | hg <;> rcases hConeDir θ hhi g' with hg' | hg'
    · exact hg.trans hg'.symm
    · exact False.elim ((isEmpty_hom_between_fibers_of_gap
        (by linarith : (-Real.pi : ℝ) ≤ 0) (geodesicSpherePreimage sixthRootSample)
        ⟨northDir⟩ θ hβ hgap₁ g g' hg hg').false f)
    · have hgap₂' : (θ : ℝ) - (-Real.pi) <
          dist (sixthRootGeodesicSample 2).1 (sixthRootGeodesicSample 1).1 +
            dist (sixthRootGeodesicSample 1).1 ⟨northDir⟩ := by
        rwa [dist_comm (sixthRootGeodesicSample 2).1 (sixthRootGeodesicSample 1).1]
      exact False.elim ((isEmpty_hom_between_fibers_of_gap
        (by linarith : (-Real.pi : ℝ) ≤ 0) (geodesicSpherePreimage sixthRootSample)
        ⟨northDir⟩ θ hβ hgap₂' g g' hg hg').false f)
    · exact hg.trans hg'.symm
  let splitCocone : ∀ (θ : ↥angularInterval) (hhi : (θ : ℝ) < -Real.pi / 2),
      Limits.Cocone (CostructuredArrow.proj L (S.obj θ) ⋙ G) := fun θ hhi ↦
    { pt := K
      ι :=
        { app := fun g ↦
            if g.left.dir = sixthRootGeodesicSample 1 then ηDisk.hom.app g.left else 0
          naturality := fun {g g'} f ↦ by
            dsimp only [Functor.comp_obj, Functor.const_obj_obj, Functor.const_obj_map]
            rw [Category.comp_id]
            have hgg' := hNoCross θ hhi f
            by_cases hg : g.left.dir = sixthRootGeodesicSample 1
            · have hg' : g'.left.dir = sixthRootGeodesicSample 1 := hgg' ▸ hg
              simp only [hg, hg', ↓reduceIte]
              exact ηDisk.hom.naturality f.left
            · have hg' : g'.left.dir ≠ sixthRootGeodesicSample 1 := fun h ↦ hg (hgg'.trans h)
              simp only [hg, hg', ↓reduceIte, Limits.comp_zero] } }
  let diskLeftKanSplitDiff : ∀ θ : ↥angularInterval, Lan.obj θ ⟶ K := fun θ ↦
    if hhi : (θ : ℝ) < -Real.pi / 2 then Limits.colimit.desc _ (splitCocone θ hhi) else 0
  have hDiff_nat : ∀ {θ₁ θ₂ : ↥angularInterval} (f : θ₁ ⟶ θ₂),
      Lan.map f ≫ diskLeftKanSplitDiff θ₂ =
        if h₂ : (θ₂ : ℝ) < -Real.pi / 2 then diskLeftKanSplitDiff θ₁ else 0 :=
    fun {θ₁ θ₂} f ↦ by
      by_cases h₂ : (θ₂ : ℝ) < -Real.pi / 2
      · have h₁ : (θ₁ : ℝ) < -Real.pi / 2 := (Subtype.coe_le_coe.mpr f.le).trans_lt h₂
        simp only [h₂, h₁, ↓reduceDIte, diskLeftKanSplitDiff]
        apply Limits.colimit.hom_ext fun g ↦ ?_
        let ι₁ : G.obj g.left ⟶ Lan.obj θ₁ :=
          Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ₁) ⋙ G) g
        let d₁ : Lan.obj θ₁ ⟶ K := Limits.colimit.desc _ (splitCocone θ₁ h₁)
        let d₂ : Lan.obj θ₂ ⟶ K := Limits.colimit.desc _ (splitCocone θ₂ h₂)
        have hpre : ι₁ ≫ Lan.map f =
            Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ₂) ⋙ G)
              ((CostructuredArrow.map (S.map f)).obj g) := Limits.colimit.ι_desc _ g
        have hι₁ : ι₁ ≫ d₁ = (splitCocone θ₁ h₁).ι.app g := Limits.colimit.ι_desc _ g
        have hι₂ : Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ₂) ⋙ G)
              ((CostructuredArrow.map (S.map f)).obj g) ≫ d₂ =
            (splitCocone θ₁ h₁).ι.app g := Limits.colimit.ι_desc _ _
        calc ι₁ ≫ (Lan.map f ≫ d₂)
            = (ι₁ ≫ Lan.map f) ≫ d₂ := (Category.assoc _ _ _).symm
          _ = Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ₂) ⋙ G)
                ((CostructuredArrow.map (S.map f)).obj g) ≫ d₂ := congrArg (· ≫ d₂) hpre
          _ = (splitCocone θ₁ h₁).ι.app g := hι₂
          _ = ι₁ ≫ d₁ := hι₁.symm
      · simp only [h₂, ↓reduceDIte, diskLeftKanSplitDiff]
        rw [Limits.comp_zero]
  let p₁ : Lan ⟶ M₁ :=
    { app := fun θ ↦ if hθ : θ ∈ angIccNegFivePiDivSixTop then
          diskLeftKanAugment 𝓀 θ ≫ (CategoryTheory.intervalModuleObjIso 𝓀 hθ).inv
        else 0
      naturality := fun {θ₁ θ₂} f ↦ by
        by_cases h₁ : θ₁ ∈ angIccNegFivePiDivSixTop
        · have h₂ : θ₂ ∈ angIccNegFivePiDivSixTop := by
            rw [mem_angIccNegFivePiDivSixTop] at h₁ ⊢
            exact h₁.trans (Subtype.coe_le_coe.mpr f.le)
          simp only [h₁, h₂, ↓reduceDIte]
          rw [← Category.assoc, diskLeftKanAugment_naturality 𝓀 f, Category.assoc]
          congr 1
          rw [CategoryTheory.intervalModuleObjIso_inv, CategoryTheory.intervalModuleObjIso_inv]
          refine ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
          exact (CategoryTheory.intervalModule_map_symm_apply 𝓀 f h₁ h₂ r).symm
        · exact (disk_leftKan_isZero_of_lt 𝓀 θ₁ (by
            simpa [mem_angIccNegFivePiDivSixTop] using h₁)).eq_of_src _ _ }
  let p₂ : Lan ⟶ M₂ :=
    { app := fun θ ↦ if hθ : θ ∈ angIcoNegFivePiDivSixNegPiDivTwo then
          diskLeftKanSplitDiff θ ≫ (CategoryTheory.intervalModuleObjIso 𝓀 hθ).inv
        else 0
      naturality := fun {θ₁ θ₂} f ↦ by
        by_cases h₁ : θ₁ ∈ angIcoNegFivePiDivSixNegPiDivTwo
        · by_cases h₂ : θ₂ ∈ angIcoNegFivePiDivSixNegPiDivTwo
          · have hhi₂ : (θ₂ : ℝ) < -Real.pi / 2 :=
              (mem_angIcoNegFivePiDivSixNegPiDivTwo.mp h₂).2
            simp only [h₁, h₂, ↓reduceDIte]
            rw [← Category.assoc, hDiff_nat f]
            split_ifs
            rw [Category.assoc]
            congr 1
            rw [CategoryTheory.intervalModuleObjIso_inv, CategoryTheory.intervalModuleObjIso_inv]
            refine ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
            exact (CategoryTheory.intervalModule_map_symm_apply 𝓀 f h₁ h₂ r).symm
          · simp only [h₁, h₂, ↓reduceDIte]
            exact (CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 h₂).eq_of_tgt _ _
        · simp only [h₁, ↓reduceDIte, Limits.zero_comp]
          by_cases h₂ : θ₂ ∈ angIcoNegFivePiDivSixNegPiDivTwo
          · have hlt₁ : (θ₁ : ℝ) < -5 * Real.pi / 6 := by
              by_contra hge
              push Not at hge
              exact h₁ ⟨hge, (Subtype.coe_le_coe.mpr f.le).trans_lt
                (mem_angIcoNegFivePiDivSixNegPiDivTwo.mp h₂).2⟩
            exact (disk_leftKan_isZero_of_lt 𝓀 θ₁ hlt₁).eq_of_src _ _
          · exact (CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 h₂).eq_of_tgt _ _ }
  let Φ : Lan ⟶ M₁ ⊞ M₂ := Limits.biprod.lift p₁ p₂
  have hΦ_app : ∀ θ : ↥angularInterval, IsIso (Φ.app θ) := fun θ ↦ by
    have hpi := Real.pi_pos
    let fstθ : (M₁ ⊞ M₂).obj θ ⟶ M₁.obj θ := (Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁).app θ
    let sndθ : (M₁ ⊞ M₂).obj θ ⟶ M₂.obj θ := (Limits.biprod.snd : M₁ ⊞ M₂ ⟶ M₂).app θ
    let inlθ : M₁.obj θ ⟶ (M₁ ⊞ M₂).obj θ := (Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂).app θ
    let inrθ : M₂.obj θ ⟶ (M₁ ⊞ M₂).obj θ := (Limits.biprod.inr : M₂ ⟶ M₁ ⊞ M₂).app θ
    have htotal : fstθ ≫ inlθ + sndθ ≫ inrθ = 𝟙 ((M₁ ⊞ M₂).obj θ) :=
      congrArg (fun η : M₁ ⊞ M₂ ⟶ M₁ ⊞ M₂ ↦ η.app θ)
        (Limits.biprod.total (X := M₁) (Y := M₂))
    have hΦ_fst : Φ.app θ ≫ fstθ = p₁.app θ :=
      congrArg (fun η : Lan ⟶ M₁ ↦ η.app θ) (Limits.biprod.lift_fst p₁ p₂)
    have hΦ_snd : Φ.app θ ≫ sndθ = p₂.app θ :=
      congrArg (fun η : Lan ⟶ M₂ ↦ η.app θ) (Limits.biprod.lift_snd p₁ p₂)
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
    rcases lt_or_ge (θ : ℝ) (-5 * Real.pi / 6) with hlt | hge1
    · have hZeroL : Limits.IsZero (Lan.obj θ) := disk_leftKan_isZero_of_lt 𝓀 θ hlt
      have h1 : θ ∉ angIccNegFivePiDivSixTop := by
        simp only [mem_angIccNegFivePiDivSixTop]; linarith
      have h2 : θ ∉ angIcoNegFivePiDivSixNegPiDivTwo := by
        simp only [mem_angIcoNegFivePiDivSixNegPiDivTwo]; intro h; linarith
      have hZero1 : Limits.IsZero (M₁.obj θ) :=
        CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 h1
      have hZero2 : Limits.IsZero (M₂.obj θ) :=
        CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 h2
      refine ⟨⟨0, hZeroL.eq_of_src _ _, ?_⟩⟩
      exact hom_eq_of_fst_snd (hZero1.eq_of_tgt _ _) (hZero2.eq_of_tgt _ _)
    · rcases lt_or_ge (θ : ℝ) (-Real.pi / 2) with hlt2 | hge2
      · have h1 : θ ∈ angIccNegFivePiDivSixTop := mem_angIccNegFivePiDivSixTop.mpr hge1
        have h2 : θ ∈ angIcoNegFivePiDivSixNegPiDivTwo := ⟨hge1, hlt2⟩
        let e₁ := CategoryTheory.intervalModuleObjIso 𝓀 h1
        let e₂ := CategoryTheory.intervalModuleObjIso 𝓀 h2
        let ιc₁ : G.obj (conePt1 θ hge1).left ⟶ Lan.obj θ :=
          Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ) ⋙ G) (conePt1 θ hge1)
        let ιc₂ : G.obj (conePt2 θ hge1).left ⟶ Lan.obj θ :=
          Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ) ⋙ G) (conePt2 θ hge1)
        let c₁ : K ⟶ Lan.obj θ := ηDisk.inv.app (conePt1 θ hge1).left ≫ ιc₁
        let c₂ : K ⟶ Lan.obj θ := ηDisk.inv.app (conePt2 θ hge1).left ≫ ιc₂
        have hc₁_aug : c₁ ≫ diskLeftKanAugment 𝓀 θ = 𝟙 K := by
          change (ηDisk.inv.app (conePt1 θ hge1).left ≫
              Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ) ⋙ G) (conePt1 θ hge1)) ≫
            diskLeftKanAugment 𝓀 θ = 𝟙 K
          dsimp only [diskLeftKanAugment]
          rw [Category.assoc, Limits.colimit.ι_desc]
          exact ηDisk.inv_hom_id_app _
        have hc₂_aug : c₂ ≫ diskLeftKanAugment 𝓀 θ = 𝟙 K := by
          change (ηDisk.inv.app (conePt2 θ hge1).left ≫
              Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ) ⋙ G) (conePt2 θ hge1)) ≫
            diskLeftKanAugment 𝓀 θ = 𝟙 K
          dsimp only [diskLeftKanAugment]
          rw [Category.assoc, Limits.colimit.ι_desc]
          exact ηDisk.inv_hom_id_app _
        have hι_diff : ∀ g : CostructuredArrow L (S.obj θ),
            (Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ) ⋙ G) g :
              G.obj g.left ⟶ Lan.obj θ) ≫ diskLeftKanSplitDiff θ =
              (splitCocone θ hlt2).ι.app g := fun g ↦ by
          have hdiff : diskLeftKanSplitDiff θ =
              Limits.colimit.desc (CostructuredArrow.proj L (S.obj θ) ⋙ G)
                (splitCocone θ hlt2) := by
            dsimp only [diskLeftKanSplitDiff]; exact dite_eq_left hlt2
          exact (congrArg (fun m : Lan.obj θ ⟶ K ↦
              (Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ) ⋙ G) g :
                G.obj g.left ⟶ Lan.obj θ) ≫ m) hdiff).trans
            (Limits.colimit.ι_desc (splitCocone θ hlt2) g)
        have hc₁_diff : c₁ ≫ diskLeftKanSplitDiff θ = 𝟙 K := by
          have happ : (splitCocone θ hlt2).ι.app (conePt1 θ hge1) =
              ηDisk.hom.app (conePt1 θ hge1).left := by
            dsimp only [splitCocone]; exact ite_eq_left rfl
          exact (Category.assoc _ _ _).trans
            ((congrArg (ηDisk.inv.app (conePt1 θ hge1).left ≫ ·)
              ((hι_diff (conePt1 θ hge1)).trans happ)).trans (ηDisk.inv_hom_id_app _))
        have hc₂_diff : c₂ ≫ diskLeftKanSplitDiff θ = 0 := by
          have hne : (conePt2 θ hge1).left.dir ≠ sixthRootGeodesicSample 1 := fun h ↦
            sixthRootDir_one_ne_two (congrArg (fun z ↦ z.1.toSphereDir) h).symm
          have happ : (splitCocone θ hlt2).ι.app (conePt2 θ hge1) = 0 := by
            dsimp only [splitCocone]; exact ite_eq_right hne
          exact (Category.assoc _ _ _).trans
            ((congrArg (ηDisk.inv.app (conePt2 θ hge1).left ≫ ·)
              ((hι_diff (conePt2 θ hge1)).trans happ)).trans Limits.comp_zero)
        let invθ : (M₁ ⊞ M₂).obj θ ⟶ Lan.obj θ :=
          fstθ ≫ e₁.hom ≫ c₂ + sndθ ≫ e₂.hom ≫ (c₁ - c₂)
        have hcol_g : ∀ g : CostructuredArrow L (S.obj θ),
            Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ) ⋙ G) g ≫
              (Φ.app θ ≫ invθ) =
              Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ) ⋙ G) g := fun g ↦ by
          let ιg : G.obj g.left ⟶ Lan.obj θ :=
            Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ) ⋙ G) g
          have hstep : ιg ≫ (Φ.app θ ≫ invθ) =
              (ιg ≫ p₁.app θ) ≫ e₁.hom ≫ c₂ + (ιg ≫ p₂.app θ) ≫ e₂.hom ≫ (c₁ - c₂) := by
            dsimp only [invθ]
            rw [Preadditive.comp_add, Preadditive.comp_add,
              ← Category.assoc (Φ.app θ) fstθ, hΦ_fst,
              ← Category.assoc (Φ.app θ) sndθ, hΦ_snd,
              ← Category.assoc ιg (p₁.app θ), ← Category.assoc ιg (p₂.app θ)]
          have hp₁_eq : p₁.app θ = diskLeftKanAugment 𝓀 θ ≫ e₁.inv := by
            dsimp only [p₁, e₁]; exact dite_eq_left h1
          have hp₂_eq : p₂.app θ = diskLeftKanSplitDiff θ ≫ e₂.inv := by
            dsimp only [p₂, e₂]; exact dite_eq_left h2
          have hg_aug : ιg ≫ diskLeftKanAugment 𝓀 θ = ηDisk.hom.app g.left := by
            dsimp only [ιg, diskLeftKanAugment]; exact Limits.colimit.ι_desc _ g
          have hg_le : (g.left.param : ℝ) + dist g.left.dir.1 ⟨northDir⟩ ≤ (θ : ℝ) := by
            rcases (CappedSpaceTime.le_iff_of_isCappedInterval isCappedInterval_angularInterval).mp
              g.hom.le with h | htop
            · exact h
            · rw [sSup_angularInterval] at htop
              change (θ : ℝ) = 0 at htop
              exact False.elim (by linarith)
          have hm1 : ∀ (hg1 : g.left.dir = sixthRootGeodesicSample 1),
              g.left ≤ (conePt1 θ hge1).left := fun hg1 ↦ Or.inl <| by
            change (g.left.param : ℝ) + dist g.left.dir.1 (sixthRootGeodesicSample 1).1 ≤
              (θ : ℝ) - Real.pi / 6
            rw [hg1, dist_self, add_zero]
            rw [dist_geodesicSphere, hg1, sixthRootGeodesicSample_coe_toSphereDir,
              geodesicSphereDist_sixthRootDir_one_northDir] at hg_le
            linarith
          have hm2 : ∀ (hg2 : g.left.dir = sixthRootGeodesicSample 2),
              g.left ≤ (conePt2 θ hge1).left := fun hg2 ↦ Or.inl <| by
            change (g.left.param : ℝ) + dist g.left.dir.1 (sixthRootGeodesicSample 2).1 ≤
              (θ : ℝ) - Real.pi / 6
            rw [hg2, dist_self, add_zero]
            rw [dist_geodesicSphere, hg2, sixthRootGeodesicSample_coe_toSphereDir,
              geodesicSphereDist_sixthRootDir_two_northDir] at hg_le
            linarith
          change ιg ≫ (Φ.app θ ≫ invθ) = ιg
          rw [hstep, hp₁_eq, hp₂_eq,
            ← Category.assoc ιg (diskLeftKanAugment 𝓀 θ),
            ← Category.assoc ιg (diskLeftKanSplitDiff θ),
            Category.assoc (ιg ≫ diskLeftKanAugment 𝓀 θ) e₁.inv, e₁.inv_hom_id_assoc,
            Category.assoc (ιg ≫ diskLeftKanSplitDiff θ) e₂.inv, e₂.inv_hom_id_assoc,
            hg_aug]
          rcases hConeDir θ hlt2 g with hg1 | hg2
          · have hg_diff : ιg ≫ diskLeftKanSplitDiff θ = ηDisk.hom.app g.left := by
              rw [show ιg ≫ diskLeftKanSplitDiff θ = (splitCocone θ hlt2).ι.app g from hι_diff g]
              dsimp only [splitCocone]
              exact ite_eq_left hg1
            rw [hg_diff, Preadditive.comp_sub, add_sub_cancel]
            let φ : g ⟶ conePt1 θ hge1 :=
              CostructuredArrow.homMk (homOfLE (hm1 hg1)) (Subsingleton.elim _ _)
            have hnat := ηDisk.hom.naturality φ.left
            dsimp at hnat; rw [Category.comp_id] at hnat
            have hcolw : G.map φ.left ≫ ιc₁ = ιg :=
              Limits.colimit.w (CostructuredArrow.proj L (S.obj θ) ⋙ G) φ
            have hstep1 : (ηDisk.hom.app g.left : G.obj g.left ⟶ K) ≫ c₁ =
                G.map φ.left ≫ ((ηDisk.hom.app (conePt1 θ hge1).left ≫
                  ηDisk.inv.app (conePt1 θ hge1).left) ≫ ιc₁) := by
              rw [← Category.assoc, ← Category.assoc, Category.assoc (G.map φ.left), ← hnat]; rfl
            rw [hstep1, ηDisk.hom_inv_id_app, Category.id_comp]
            exact hcolw
          · have hne1 : g.left.dir ≠ sixthRootGeodesicSample 1 := by
              rw [hg2]
              exact fun h ↦ sixthRootDir_one_ne_two (congrArg (fun z ↦ z.1.toSphereDir) h).symm
            have hg_diff : ιg ≫ diskLeftKanSplitDiff θ = 0 := by
              rw [show ιg ≫ diskLeftKanSplitDiff θ = (splitCocone θ hlt2).ι.app g from hι_diff g]
              dsimp only [splitCocone]
              exact ite_eq_right hne1
            rw [hg_diff, Limits.zero_comp, add_zero]
            let φ : g ⟶ conePt2 θ hge1 :=
              CostructuredArrow.homMk (homOfLE (hm2 hg2)) (Subsingleton.elim _ _)
            have hnat := ηDisk.hom.naturality φ.left
            dsimp at hnat; rw [Category.comp_id] at hnat
            have hcolw : G.map φ.left ≫ ιc₂ = ιg :=
              Limits.colimit.w (CostructuredArrow.proj L (S.obj θ) ⋙ G) φ
            have hstep2 : (ηDisk.hom.app g.left : G.obj g.left ⟶ K) ≫ c₂ =
                G.map φ.left ≫ ((ηDisk.hom.app (conePt2 θ hge1).left ≫
                  ηDisk.inv.app (conePt2 θ hge1).left) ≫ ιc₂) := by
              rw [← Category.assoc, ← Category.assoc, Category.assoc (G.map φ.left), ← hnat]; rfl
            rw [hstep2, ηDisk.hom_inv_id_app, Category.id_comp]
            exact hcolw
        refine ⟨⟨invθ, Limits.colimit.hom_ext hcol_g, ?_⟩⟩
        refine hom_eq_of_fst_snd ?_ ?_
        · rw [Category.assoc, hΦ_fst, Category.id_comp]
          have hp₁_eq : p₁.app θ = diskLeftKanAugment 𝓀 θ ≫ e₁.inv := by
            dsimp only [p₁, e₁]; exact dite_eq_left h1
          have hleft1 : (e₁.hom ≫ c₂) ≫ (diskLeftKanAugment 𝓀 θ ≫ e₁.inv) = 𝟙 (M₁.obj θ) := by
            rw [Category.assoc, ← Category.assoc c₂, hc₂_aug, Category.id_comp, Iso.hom_inv_id]
          have hright1 : (e₂.hom ≫ (c₁ - c₂)) ≫ (diskLeftKanAugment 𝓀 θ ≫ e₁.inv) = 0 := by
            rw [Category.assoc, ← Category.assoc (c₁ - c₂), Preadditive.sub_comp, hc₁_aug, hc₂_aug,
              sub_self, Limits.zero_comp, Limits.comp_zero]
          dsimp only [invθ]
          rw [hp₁_eq, Preadditive.add_comp, Category.assoc fstθ, hleft1, Category.assoc sndθ,
            hright1, Category.comp_id, Limits.comp_zero, add_zero]
        · rw [Category.assoc, hΦ_snd, Category.id_comp]
          have hp₂_eq : p₂.app θ = diskLeftKanSplitDiff θ ≫ e₂.inv := by
            dsimp only [p₂, e₂]; exact dite_eq_left h2
          have hleft2 : (e₁.hom ≫ c₂) ≫ (diskLeftKanSplitDiff θ ≫ e₂.inv) = 0 := by
            rw [Category.assoc, ← Category.assoc c₂, hc₂_diff, Limits.zero_comp, Limits.comp_zero]
          have hright2 : (e₂.hom ≫ (c₁ - c₂)) ≫ (diskLeftKanSplitDiff θ ≫ e₂.inv) =
              𝟙 (M₂.obj θ) := by
            rw [Category.assoc, ← Category.assoc (c₁ - c₂), Preadditive.sub_comp, hc₁_diff,
              hc₂_diff, sub_zero, Category.id_comp, Iso.hom_inv_id]
          dsimp only [invθ]
          rw [hp₂_eq, Preadditive.add_comp, Category.assoc fstθ, hleft2, Category.assoc sndθ,
            hright2, Limits.comp_zero, zero_add, Category.comp_id]
      · have h1 : θ ∈ angIccNegFivePiDivSixTop :=
          mem_angIccNegFivePiDivSixTop.mpr (by linarith)
        have h2 : θ ∉ angIcoNegFivePiDivSixNegPiDivTwo := by
          simp only [mem_angIcoNegFivePiDivSixNegPiDivTwo]; intro _; linarith
        have hZero2 : Limits.IsZero (M₂.obj θ) :=
          CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 h2
        have : IsConnected (CostructuredArrow L (S.obj θ)) := by
          rcases lt_or_ge (θ : ℝ) 0 with hlt0 | hge0
          · exact disk_leftKan_conn_regime θ hge2 hlt0
          · have htop : θ = angularTop := Subtype.ext (le_antisymm θ.2.2 hge0)
            subst htop; exact disk_leftKan_conn_top
        let e₁ := CategoryTheory.intervalModuleObjIso 𝓀 h1
        let c₁ : K ⟶ Lan.obj θ :=
          ηDisk.inv.app (conePt1 θ hge1).left ≫
            Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ) ⋙ G) (conePt1 θ hge1)
        let invθ : (M₁ ⊞ M₂).obj θ ⟶ Lan.obj θ := fstθ ≫ e₁.hom ≫ c₁
        have hc₁_aug : c₁ ≫ diskLeftKanAugment 𝓀 θ = 𝟙 K := by
          change (ηDisk.inv.app (conePt1 θ hge1).left ≫
              Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ) ⋙ G) (conePt1 θ hge1)) ≫
            diskLeftKanAugment 𝓀 θ = 𝟙 K
          dsimp only [diskLeftKanAugment]
          rw [Category.assoc, Limits.colimit.ι_desc]
          exact ηDisk.inv_hom_id_app _
        have hcol_g : ∀ g : CostructuredArrow L (S.obj θ),
            Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ) ⋙ G) g ≫
              (Φ.app θ ≫ invθ) =
              Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ) ⋙ G) g := fun g ↦ by
          let ιg : G.obj g.left ⟶ Lan.obj θ :=
            Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ) ⋙ G) g
          have hp₁_eq : p₁.app θ = diskLeftKanAugment 𝓀 θ ≫ e₁.inv := by
            dsimp only [p₁, e₁]; split_ifs; rfl
          have hg_aug : ιg ≫ diskLeftKanAugment 𝓀 θ = ηDisk.hom.app g.left := by
            dsimp only [ιg, diskLeftKanAugment]; exact Limits.colimit.ι_desc _ g
          let hι : CostructuredArrow L (S.obj θ) → (K ⟶ Lan.obj θ) := fun w ↦
            ηDisk.inv.app w.left ≫ Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ) ⋙ G) w
          have hconst : hι g = hι (conePt1 θ hge1) := by
            refine constant_of_preserves_morphisms hι (fun {w₁ w₂} φ ↦ ?_) g (conePt1 θ hge1)
            have hnat := ηDisk.inv.naturality φ.left
            dsimp at hnat; rw [Category.id_comp] at hnat
            have hcolw : G.map φ.left ≫
                Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ) ⋙ G) w₂ =
                Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ) ⋙ G) w₁ :=
              Limits.colimit.w (CostructuredArrow.proj L (S.obj θ) ⋙ G) φ
            change ηDisk.inv.app w₁.left ≫
                Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ) ⋙ G) w₁ =
              ηDisk.inv.app w₂.left ≫
                Limits.colimit.ι (CostructuredArrow.proj L (S.obj θ) ⋙ G) w₂
            rw [hnat, Category.assoc]
            exact congrArg (ηDisk.inv.app w₁.left ≫ ·) hcolw.symm
          change ιg ≫ (Φ.app θ ≫ invθ) = ιg
          calc ιg ≫ (Φ.app θ ≫ invθ)
              = (ιg ≫ (Φ.app θ ≫ fstθ)) ≫ e₁.hom ≫ c₁ := by
                dsimp only [invθ]; simp only [Category.assoc]
            _ = (ιg ≫ diskLeftKanAugment 𝓀 θ) ≫ e₁.inv ≫ e₁.hom ≫ c₁ := by
                rw [hΦ_fst, hp₁_eq]; simp only [Category.assoc]
            _ = (ηDisk.hom.app g.left : G.obj g.left ⟶ K) ≫ hι (conePt1 θ hge1) := by
                rw [hg_aug, e₁.inv_hom_id_assoc]
            _ = (ηDisk.hom.app g.left : G.obj g.left ⟶ K) ≫ hι g := by
                rw [← hconst]
            _ = ιg := by
                change (ηDisk.hom.app g.left ≫ ηDisk.inv.app g.left) ≫ ιg = ιg
                rw [ηDisk.hom_inv_id_app, Category.id_comp]
        refine ⟨⟨invθ, Limits.colimit.hom_ext hcol_g, ?_⟩⟩
        refine hom_eq_of_fst_snd ?_ (hZero2.eq_of_tgt _ _)
        rw [Category.assoc, hΦ_fst, Category.id_comp]
        have hp₁_eq : p₁.app θ = diskLeftKanAugment 𝓀 θ ≫ e₁.inv := by
          dsimp only [p₁, e₁]; split_ifs; rfl
        dsimp only [invθ]; rw [hp₁_eq]
        rw [Category.assoc, Category.assoc, ← Category.assoc c₁, hc₁_aug, Category.id_comp,
          Iso.hom_inv_id, Category.comp_id]
  have : IsIso Φ := NatIso.isIso_of_isIso_app Φ
  exact asIso Φ

end

end Papers.arxiv_2507_22816
