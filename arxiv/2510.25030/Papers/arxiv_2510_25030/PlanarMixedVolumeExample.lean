module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daoji Huang, June Huh, Daniel Soskin,
   Botong Wang, "Bounded ratios for Lorentzian matrices", arXiv:2510.25030,
   https://arxiv.org/abs/2510.25030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25030.Pentagonal
public import PaperLib.Geometry.Convex.MixedVolume.PlanarSteinerPerimeter
public import PaperLib.Geometry.Convex.SupportFunction

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! # Planar Mixed-Volume Inequality from the Pentagonal Inequality

This module formalizes the planar convex-body example from Section 1 of
*Bounded ratios for Lorentzian matrices* (`arXiv:2510.25030v3`,
`BoundedRatios_revision.tex`, lines 343--350):

1. **Planar mixed-volume matrices are Lorentzian**
   (`planarMixedVolumeMatrix`, `isLorentzian_planarMixedVolumeMatrix`):
   for `P : Fin n → ConvexBody (EuclideanSpace ℝ (Fin 2))`, the symmetric matrix
   `(planarMixedVolume (P i) (P j))` is Lorentzian, proved from
   `ConvexBody.planarMixedVolume_aleksandrovFenchel` via polarization and disk perturbation.
2. **Mixed areas of unit segments, the unit disk, and planar convex bodies**:
   - `unitSegment`: a unit-length line segment centered at `c` with direction `u`.
   - `mixedVolume_unitSegment_self`, `mixedVolume_unitSegment_unitBall`,
     `mixedVolume_unitBall_body`, `mixedVolume_unitSegment_pair`, `mixedVolume_unitSegment_body`.
3. **Main geometric inequalities and concrete equiangular witnesses**:
   - `planar_area_mul_perimeter_le_of_equiangular` (with `A.cauchyPerimeter`), plus
     `planar_area_mul_perimeter_le_of_equiangular_perimeter` and
     `planar_area_mul_perimeter_le_of_equiangular_hausdorff` for convex bodies with nonempty
     interior using `TauCeti.perimeter` and `μHE[1] (frontier (A : Set _))`.
   - `equiangularDir`, `equiangularNormal`, `planar_area_mul_perimeter_le_equilateral`, and
     `planar_area_mul_perimeter_le_equilateral_unitBall`: non-vacuous unit-disk witnesses.

All results are proved under standard Lean axioms.

## Source correspondence

- Section 1 (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`, lines 343--350):
  `planarMixedVolumeMatrix`, `isLorentzian_planarMixedVolumeMatrix`,
  `planar_area_mul_perimeter_le_of_equiangular`,
  `planar_area_mul_perimeter_le_of_equiangular_perimeter`,
  `planar_area_mul_perimeter_le_of_equiangular_hausdorff`,
  `planar_area_mul_perimeter_le_equilateral`,
  `planar_area_mul_perimeter_le_equilateral_unitBall`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_25030

open Filter Matrix MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### Part 1: Planar Mixed-Volume Matrices Are Lorentzian -/

/-- The `n × n` matrix of pairwise planar mixed areas `ConvexBody.planarMixedVolume (P i) (P j)`
associated to a family of planar convex bodies `P : Fin n → ConvexBody (EuclideanSpace ℝ (Fin 2))`.
-/
noncomputable def planarMixedVolumeMatrix {n : ℕ}
    (P : Fin n → ConvexBody (EuclideanSpace ℝ (Fin 2))) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ConvexBody.planarMixedVolume (P i) (P j)

/-- Definitional unfolding of `planarMixedVolumeMatrix`. -/
theorem planarMixedVolumeMatrix_def {n : ℕ}
    (P : Fin n → ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    planarMixedVolumeMatrix P = Matrix.of fun i j ↦ ConvexBody.planarMixedVolume (P i) (P j) :=
  by rfl

/-- Entry evaluation for `planarMixedVolumeMatrix`. -/
@[simp]
theorem planarMixedVolumeMatrix_apply {n : ℕ}
    (P : Fin n → ConvexBody (EuclideanSpace ℝ (Fin 2))) (i j : Fin n) :
    planarMixedVolumeMatrix P i j = ConvexBody.planarMixedVolume (P i) (P j) :=
  by rfl

private lemma planarMixedVolume_sum_left {ι : Type*} (s : Finset ι)
    (F : ι → ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    ConvexBody.planarMixedVolume (∑ i ∈ s, F i) L =
      ∑ i ∈ s, ConvexBody.planarMixedVolume (F i) L := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ConvexBody.planarMixedVolume_zero_left]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, ConvexBody.planarMixedVolume_add_left, ih]

private lemma planarMixedVolume_sum_smul_left {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (F : ι → ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    ConvexBody.planarMixedVolume (∑ i ∈ s, w i • F i) L =
      ∑ i ∈ s, w i * ConvexBody.planarMixedVolume (F i) L := by
  rw [planarMixedVolume_sum_left]
  exact Finset.sum_congr rfl fun i hi ↦ ConvexBody.planarMixedVolume_smul_left (hw i hi) _ L

private lemma planarMixedVolume_sum_smul_right {ι : Type*} (s : Finset ι)
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (w : ι → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j)
    (F : ι → ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    ConvexBody.planarMixedVolume K (∑ j ∈ s, w j • F j) =
      ∑ j ∈ s, w j * ConvexBody.planarMixedVolume K (F j) := by
  rw [ConvexBody.planarMixedVolume_comm, planarMixedVolume_sum_smul_left s w hw F K]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [ConvexBody.planarMixedVolume_comm (F j) K]

private lemma planarMixedVolume_sum_smul_pair {ι : Type*} (s t : Finset ι) (w v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ j ∈ t, 0 ≤ v j)
    (F : ι → ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    ConvexBody.planarMixedVolume (∑ i ∈ s, w i • F i) (∑ j ∈ t, v j • F j) =
      ∑ i ∈ s, ∑ j ∈ t, w i * v j * ConvexBody.planarMixedVolume (F i) (F j) := by
  rw [planarMixedVolume_sum_smul_left s w hw]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [planarMixedVolume_sum_smul_right t (F i) v hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Every planar mixed-volume matrix `planarMixedVolumeMatrix P` is Lorentzian. -/
theorem isLorentzian_planarMixedVolumeMatrix {n : ℕ}
    (P : Fin n → ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    IsLorentzian (planarMixedVolumeMatrix P) := by
  have hSymm : (planarMixedVolumeMatrix P).IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    rw [planarMixedVolumeMatrix_apply, planarMixedVolumeMatrix_apply]
    exact ConvexBody.planarMixedVolume_comm (P j) (P i)
  have hNonneg : ∀ i j, 0 ≤ planarMixedVolumeMatrix P i j := fun i j ↦
    ConvexBody.planarMixedVolume_nonneg (P i) (P j)
  rw [isLorentzian_iff_exists_linearMap_nonpos hSymm hNonneg]
  let Q : ConvexBody (EuclideanSpace ℝ (Fin 2)) := ConvexBody.closedBall 0 1 zero_le_one
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i : Fin n, x i * ConvexBody.planarMixedVolume (P i) Q
      map_add' := fun x y ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum, Pi.smul_apply, mul_assoc] }
  refine ⟨φ, fun x hφ ↦ ?_⟩
  classical
  let Ipos : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 ≤ x i
  let Ineg : Finset (Fin n) := Finset.univ.filter fun i ↦ x i < 0
  let A : ConvexBody (EuclideanSpace ℝ (Fin 2)) := ∑ i ∈ Ipos, x i • P i
  let B : ConvexBody (EuclideanSpace ℝ (Fin 2)) := ∑ i ∈ Ineg, (-x i) • P i
  have hIneg_eq : Ineg = Finset.univ.filter fun i ↦ ¬(0 ≤ x i) := by
    ext i; simp only [Ineg, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  have hsplit (f : Fin n → ℝ) : ∑ i : Fin n, f i = (∑ i ∈ Ipos, f i) + (∑ i ∈ Ineg, f i) := by
    dsimp only [Ipos]; rw [hIneg_eq]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 ≤ x i) f).symm
  have hAQ := planarMixedVolume_sum_smul_left Ipos x (fun _ hi ↦ (Finset.mem_filter.mp hi).2) P Q
  have hBQ := planarMixedVolume_sum_smul_left Ineg (fun i ↦ -x i)
    (fun _ hi ↦ neg_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hi).2)) P Q
  have hAQ_eq_BQ : ConvexBody.planarMixedVolume A Q = ConvexBody.planarMixedVolume B Q := by
    have hφ0 : ∑ i : Fin n, x i * ConvexBody.planarMixedVolume (P i) Q = 0 := hφ
    rw [hsplit (fun i ↦ x i * ConvexBody.planarMixedVolume (P i) Q)] at hφ0
    have hneg : ∑ i ∈ Ineg, (-x i) * ConvexBody.planarMixedVolume (P i) Q =
        -∑ i ∈ Ineg, x i * ConvexBody.planarMixedVolume (P i) Q := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    change ConvexBody.planarMixedVolume (∑ i ∈ Ipos, x i • P i) Q =
      ConvexBody.planarMixedVolume (∑ i ∈ Ineg, (-x i) • P i) Q
    linarith [hAQ, hBQ, hφ0, hneg]
  set a := ConvexBody.planarMixedVolume A A
  set b := ConvexBody.planarMixedVolume B B
  set m := ConvexBody.planarMixedVolume A B
  set c := ConvexBody.planarMixedVolume A Q
  have ha_eq :
      a = ∑ i ∈ Ipos, ∑ j ∈ Ipos, x i * x j * ConvexBody.planarMixedVolume (P i) (P j) :=
    planarMixedVolume_sum_smul_pair Ipos Ipos x x
      (fun _ hi ↦ (Finset.mem_filter.mp hi).2) (fun _ hj ↦ (Finset.mem_filter.mp hj).2) P
  have hb_eq :
      b = ∑ i ∈ Ineg, ∑ j ∈ Ineg, x i * x j * ConvexBody.planarMixedVolume (P i) (P j) := by
    rw [show b = ConvexBody.planarMixedVolume B B from rfl,
      planarMixedVolume_sum_smul_pair Ineg Ineg (fun i ↦ -x i) (fun j ↦ -x j)
        (fun _ hi ↦ neg_nonneg.mpr (Finset.mem_filter.mp hi).2.le)
        (fun _ hj ↦ neg_nonneg.mpr (Finset.mem_filter.mp hj).2.le) P]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hm_eq :
      m = -∑ i ∈ Ipos, ∑ j ∈ Ineg, x i * x j * ConvexBody.planarMixedVolume (P i) (P j) := by
    rw [show m = ConvexBody.planarMixedVolume A B from rfl,
      planarMixedVolume_sum_smul_pair Ipos Ineg x (fun j ↦ -x j)
        (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
        (fun _ hj ↦ neg_nonneg.mpr (Finset.mem_filter.mp hj).2.le) P, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hm_eq' :
      m = -∑ i ∈ Ineg, ∑ j ∈ Ipos, x i * x j * ConvexBody.planarMixedVolume (P i) (P j) := by
    rw [hm_eq, Finset.sum_comm]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [ConvexBody.planarMixedVolume_comm (P j) (P i), mul_comm (x j) (x i)]
  have hquad : dotProduct x (planarMixedVolumeMatrix P *ᵥ x) = a - 2 * m + b := by
    have hdot : dotProduct x (planarMixedVolumeMatrix P *ᵥ x) =
        ∑ i : Fin n, ∑ j : Fin n, x i * x j * ConvexBody.planarMixedVolume (P i) (P j) := by
      simp only [dotProduct, mulVec, planarMixedVolumeMatrix_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsplit_inner (i : Fin n) :
        ∑ j : Fin n, x i * x j * ConvexBody.planarMixedVolume (P i) (P j) =
          (∑ j ∈ Ipos, x i * x j * ConvexBody.planarMixedVolume (P i) (P j)) +
          (∑ j ∈ Ineg, x i * x j * ConvexBody.planarMixedVolume (P i) (P j)) := hsplit _
    rw [hdot, hsplit fun i ↦ ∑ j : Fin n, x i * x j * ConvexBody.planarMixedVolume (P i) (P j)]
    simp_rw [hsplit_inner, Finset.sum_add_distrib]
    linarith [ha_eq, hb_eq, hm_eq, hm_eq']
  have hQQ : ConvexBody.planarMixedVolume Q Q = Real.pi := by
    dsimp only [Q]; rw [ConvexBody.planarMixedVolume_closedBall_self 0 zero_le_one, one_pow,
      mul_one]
  have hexp (X Y : ConvexBody (EuclideanSpace ℝ (Fin 2)))
      (hXQ : ConvexBody.planarMixedVolume X Q = c)
      (hYQ : ConvexBody.planarMixedVolume Y Q = c) {t : ℝ} (ht0 : 0 ≤ t) :
      ConvexBody.planarMixedVolume (X + t • Q) (Y + t • Q) =
        ConvexBody.planarMixedVolume X Y + (2 * c * t + Real.pi * t ^ 2) := by
    simp only [ConvexBody.planarMixedVolume_add_left, ConvexBody.planarMixedVolume_add_right,
      ConvexBody.planarMixedVolume_smul_left ht0, ConvexBody.planarMixedVolume_smul_right ht0,
      ConvexBody.planarMixedVolume_comm Q Y, hXQ, hYQ, hQQ]
    ring
  have hdiv : ∀ᶠ t : ℝ in atTop,
      0 ≤ (m ^ 2 - a * b) / t ^ 2 + (2 * m - a - b) * (2 * c / t + Real.pi) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun t ht1 ↦ ?_⟩
    have ht : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have haf := ConvexBody.planarMixedVolume_aleksandrovFenchel (A + t • Q) (B + t • Q)
    rw [hexp A A rfl rfl ht.le, hexp B B hAQ_eq_BQ.symm hAQ_eq_BQ.symm ht.le,
      hexp A B rfl hAQ_eq_BQ.symm ht.le] at haf
    have hstep := div_nonneg (show 0 ≤ (m ^ 2 - a * b) +
      (2 * m - a - b) * (2 * c * t + Real.pi * t ^ 2) by linarith) (sq_nonneg t)
    have hEq : ((m ^ 2 - a * b) + (2 * m - a - b) * (2 * c * t + Real.pi * t ^ 2)) / t ^ 2 =
        (m ^ 2 - a * b) / t ^ 2 + (2 * m - a - b) * (2 * c / t + Real.pi) := by
      field_simp [ht.ne']
    linarith
  have ht_inv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun t : ℝ ↦
      (m ^ 2 - a * b) / t ^ 2 + (2 * m - a - b) * (2 * c / t + Real.pi))
      atTop (𝓝 ((2 * m - a - b) * Real.pi)) := by
    have h1 : Tendsto (fun t : ℝ ↦ (m ^ 2 - a * b) / t ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, inv_pow] using tendsto_const_nhds.mul (ht_inv.pow 2)
    have h2 : Tendsto (fun t : ℝ ↦ 2 * c / t) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul ht_inv
    simpa using h1.add (tendsto_const_nhds.mul (h2.add tendsto_const_nhds))
  have hdiff_nn : 0 ≤ 2 * m - a - b :=
    nonneg_of_mul_nonneg_left (ge_of_tendsto hlim hdiv) Real.pi_pos
  linarith

/-! ### Part 2: Mixed Areas of Unit Segments, the Unit Disk, and Planar Bodies -/

/-- A unit-length line segment centered at `c` with direction `u` in `EuclideanSpace ℝ (Fin 2)`,
consisting of `{c + s • u | s ∈ [-1 / 2, 1 / 2]}`. -/
noncomputable def unitSegment (c u : EuclideanSpace ℝ (Fin 2)) :
    ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := (fun s : ℝ ↦ c + s • u) '' Set.Icc (-1 / 2 : ℝ) (1 / 2)
  convex' := by
    have himg : (fun s : ℝ ↦ c + s • u) '' Set.Icc (-1 / 2 : ℝ) (1 / 2) =
        c +ᵥ ((fun s : ℝ ↦ s • u) '' Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
      ext x; simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨s • u, ⟨s, hs, rfl⟩, h⟩, fun ⟨_, ⟨s, hs, rfl⟩, h⟩ ↦ ⟨s, hs, h⟩⟩
    rw [himg]
    exact ((convex_Icc (-1 / 2 : ℝ) (1 / 2)).linear_image
      (LinearMap.toSpanSingleton ℝ _ u)).translate c
  isCompact' := (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)).image
    (continuous_const.add (continuous_id.smul continuous_const))
  nonempty' := ⟨c, 0, ⟨by norm_num, by norm_num⟩, by simp⟩

/-- Definitional unfolding of `unitSegment`. -/
theorem unitSegment_def (c u : EuclideanSpace ℝ (Fin 2)) :
    (unitSegment c u : Set (EuclideanSpace ℝ (Fin 2))) =
      (fun s : ℝ ↦ c + s • u) '' Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
  by rfl

/-- Underlying set of `unitSegment c u`. -/
@[simp]
theorem coe_unitSegment (c u : EuclideanSpace ℝ (Fin 2)) :
    (unitSegment c u : Set (EuclideanSpace ℝ (Fin 2))) =
      (fun s : ℝ ↦ c + s • u) '' Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
  by rfl

/-- Membership criterion for `unitSegment c u`. -/
@[simp]
theorem mem_unitSegment {c u x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSegment c u ↔ ∃ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), c + s • u = x :=
  Iff.rfl

private lemma unitSegment_eq_translateBody (c u : EuclideanSpace ℝ (Fin 2)) :
    unitSegment c u = (unitSegment 0 u).translateBody c := by
  apply ConvexBody.ext; ext x
  simp only [coe_unitSegment, ConvexBody.coe_translateBody, Set.mem_vadd_set, vadd_eq_add,
    Set.mem_image, zero_add]
  exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨s • u, ⟨s, hs, rfl⟩, h⟩, fun ⟨_, ⟨s, hs, rfl⟩, h⟩ ↦ ⟨s, hs, h⟩⟩

/-- The self-mixed area (twice the area) of any unit line segment vanishes. -/
theorem mixedVolume_unitSegment_self (c u : EuclideanSpace ℝ (Fin 2)) :
    ConvexBody.planarMixedVolume (unitSegment c u) (unitSegment c u) = 0 := by
  rw [unitSegment_eq_translateBody c u, ConvexBody.planarMixedVolume_translateBody_left,
    ConvexBody.planarMixedVolume_translateBody_right, ConvexBody.planarMixedVolume_self,
    measureReal_def]
  have hsub : ((unitSegment 0 u : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (ℝ ∙ u : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx; rcases mem_unitSegment.mp hx with ⟨s, _, rfl⟩
    rw [zero_add]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  have hne_top : (ℝ ∙ u : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ := fun htop ↦ by
    by_cases hu : u = 0
    · subst hu; have hrank : Module.finrank ℝ (ℝ ∙ (0 : EuclideanSpace ℝ (Fin 2))) = 0 := by simp
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hrank; omega
    · have hrank := finrank_span_singleton (K := ℝ) hu
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hrank; omega
  rw [measure_mono_null hsub (Measure.addHaar_submodule volume (ℝ ∙ u) hne_top),
    ENNReal.toReal_zero]

private lemma innerSupportFun_unitSegment_zero (u v : EuclideanSpace ℝ (Fin 2)) :
    (unitSegment 0 u).innerSupportFun v = (1 / 2 : ℝ) * |⟪u, v⟫| := by
  refine le_antisymm ?_ ?_
  · refine (unitSegment 0 u).innerSupportFun_le_iff.mpr fun x hx ↦ ?_
    rcases mem_unitSegment.mp hx with ⟨s, ⟨hs1, hs2⟩, rfl⟩
    rw [zero_add, real_inner_smul_left]
    calc s * ⟪u, v⟫ ≤ |s * ⟪u, v⟫| := le_abs_self _
      _ = |s| * |⟪u, v⟫| := abs_mul s _
      _ ≤ (1 / 2 : ℝ) * |⟪u, v⟫| :=
        mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, hs2⟩) (abs_nonneg _)
  · rcases le_total 0 ⟪u, v⟫ with h | h
    · rw [abs_of_nonneg h, show (1 / 2 : ℝ) * ⟪u, v⟫ = ⟪(1 / 2 : ℝ) • u, v⟫ by
        rw [real_inner_smul_left]]
      exact (unitSegment 0 u).inner_le_innerSupportFun v
        (mem_unitSegment.mpr ⟨1 / 2, ⟨by norm_num, le_rfl⟩, zero_add _⟩)
    · rw [abs_of_nonpos h, show (1 / 2 : ℝ) * (-⟪u, v⟫) = ⟪(-1 / 2 : ℝ) • u, v⟫ by
        rw [real_inner_smul_left]; ring]
      exact (unitSegment 0 u).inner_le_innerSupportFun v
        (mem_unitSegment.mpr ⟨-1 / 2, ⟨le_rfl, by norm_num⟩, zero_add _⟩)

private lemma integral_abs_cos_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| = 4 := by
  have hi (a b : ℝ) : IntervalIntegrable (fun θ : ℝ ↦ |Real.cos θ|) volume a b :=
    Real.continuous_cos.abs.intervalIntegrable a b
  have h3pi2 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ|) +
      (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ|) +
      (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ|) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hi 0 (Real.pi / 2)).trans (hi (Real.pi / 2) (3 * Real.pi / 2)))
        (hi (3 * Real.pi / 2) (2 * Real.pi)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hi 0 (Real.pi / 2)) (hi (Real.pi / 2) (3 * Real.pi / 2))]
  have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| = 1 := by
    rw [intervalIntegral.integral_congr (g := Real.cos) fun θ hθ ↦ by
      rw [Set.uIcc_of_le (by positivity)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩),
      integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have h2 : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ| = 2 := by
    rw [intervalIntegral.integral_congr (g := fun θ ↦ -Real.cos θ) fun θ hθ ↦ by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])),
      intervalIntegral.integral_neg, integral_cos, h3pi2, Real.sin_pi_div_two]
    ring
  have h3 : ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ| = 1 := by
    rw [intervalIntegral.integral_congr (g := Real.cos) fun θ hθ ↦ by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        have hcos : 0 ≤ Real.cos θ := by
          rw [← Real.cos_sub_two_pi]
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
        exact abs_of_nonneg hcos,
      integral_cos, Real.sin_two_pi, h3pi2]
    ring
  rw [hsplit, h1, h2, h3]; norm_num

/-- The mixed area of a unit segment and the unit disk equals `1`. -/
theorem mixedVolume_unitSegment_unitBall (c : EuclideanSpace ℝ (Fin 2))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ConvexBody.planarMixedVolume (unitSegment c u)
      (ConvexBody.closedBall 0 1 zero_le_one) = 1 := by
  rw [ConvexBody.planarMixedVolume_body_closedBall (unitSegment c u) 0 zero_le_one,
    unitSegment_eq_translateBody c u, ConvexBody.cauchyPerimeter_translateBody,
    ConvexBody.cauchyPerimeter_eq_half_integral_width]
  obtain ⟨α, rfl⟩ := ConvexBody.exists_planarDir_of_norm_eq_one hu
  have hw (θ : ℝ) :
      (unitSegment 0 (ConvexBody.planarDir α)).width
          (InnerProductSpace.toDual ℝ _ (ConvexBody.planarDir θ)) = |Real.cos (θ - α)| := by
    rw [ConvexBody.width_def, ← map_neg, ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ← ConvexBody.innerSupportFun_eq_supportFun_toDual, innerSupportFun_unitSegment_zero,
      innerSupportFun_unitSegment_zero, inner_neg_right, abs_neg]
    have hcos : ⟪ConvexBody.planarDir α, ConvexBody.planarDir θ⟫ = Real.cos (θ - α) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      simp only [ConvexBody.planarDir_apply_zero, ConvexBody.planarDir_apply_one]
      rw [Real.cos_sub]
    rw [hcos]; ring
  simp_rw [hw]
  have hper : Function.Periodic (fun θ : ℝ ↦ |Real.cos θ|) (2 * Real.pi) := fun θ ↦ by
    dsimp only; rw [Real.cos_add_two_pi]
  have hp := hper.intervalIntegral_add_eq (0 - α) 0
  rw [zero_add, show 0 - α + 2 * Real.pi = 2 * Real.pi - α by ring] at hp
  rw [intervalIntegral.integral_comp_sub_right (fun θ : ℝ ↦ |Real.cos θ|) α, hp,
    integral_abs_cos_two_pi]
  norm_num

/-- The mixed area of the unit disk and a planar convex body `A` equals half the Cauchy perimeter
`A.cauchyPerimeter`. -/
theorem mixedVolume_unitBall_body (A : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    ConvexBody.planarMixedVolume (ConvexBody.closedBall 0 1 zero_le_one) A =
      (1 / 2 : ℝ) * A.cauchyPerimeter :=
  ConvexBody.planarMixedVolume_closedBall_body 0 zero_le_one A

/-- The mixed area of two unit segments whose unit directions satisfy `|⟪u₁, u₂⟫| = 1 / 2`
equals `√3 / 4`. -/
theorem mixedVolume_unitSegment_pair (c₁ c₂ : EuclideanSpace ℝ (Fin 2))
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hinner : |⟪u₁, u₂⟫| = 1 / 2) :
    ConvexBody.planarMixedVolume (unitSegment c₁ u₁) (unitSegment c₂ u₂) = Real.sqrt 3 / 4 := by
  let S₁ := unitSegment c₁ u₁; let S₂ := unitSegment c₂ u₂
  have hmv_sum :
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real ((S₁ + S₂ : ConvexBody _) : Set _) =
        2 * ConvexBody.planarMixedVolume S₁ S₂ := by
    rw [ConvexBody.planarMixedVolume_def, ← ConvexBody.planarMixedVolume_self S₁,
      ← ConvexBody.planarMixedVolume_self S₂, mixedVolume_unitSegment_self,
      mixedVolume_unitSegment_self]
    ring
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y ↦ y 0 • u₁ + y 1 • u₂
      map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r x ↦ by
        change (r * x 0) • u₁ + (r * x 1) • u₂ = r • (x 0 • u₁ + x 1 • u₂)
        rw [smul_add, smul_smul, smul_smul] }
  let boxSet : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)
  let box : Set (EuclideanSpace ℝ (Fin 2)) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' boxSet
  have hmem_box (y : EuclideanSpace ℝ (Fin 2)) :
      y ∈ box ↔ y 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ y 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    simp only [box, boxSet, Set.mem_preimage, Set.mem_univ_pi, MeasurableEquiv.coe_toLp_symm]
    exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun h i ↦ by fin_cases i <;> [exact h.1; exact h.2]⟩
  have hS_eq : ((S₁ + S₂ : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) =
      (c₁ + c₂) +ᵥ (T '' box) := by
    ext x; rw [ConvexBody.coe_add, Set.mem_add, Set.mem_vadd_set]; constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases mem_unitSegment.mp ha with ⟨s₁, hs₁, rfl⟩
      rcases mem_unitSegment.mp hb with ⟨s₂, hs₂, rfl⟩
      refine ⟨T (WithLp.toLp 2 ![s₁, s₂]), ⟨WithLp.toLp 2 ![s₁, s₂],
        (hmem_box _).mpr ⟨hs₁, hs₂⟩, rfl⟩, ?_⟩
      change (c₁ + c₂) + (s₁ • u₁ + s₂ • u₂) = c₁ + s₁ • u₁ + (c₂ + s₂ • u₂); abel
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨hy0, hy1⟩ := (hmem_box y).mp hy
      refine ⟨c₁ + y 0 • u₁, mem_unitSegment.mpr ⟨y 0, hy0, rfl⟩,
        c₂ + y 1 • u₂, mem_unitSegment.mpr ⟨y 1, hy1, rfl⟩, ?_⟩
      change c₁ + y 0 • u₁ + (c₂ + y 1 • u₂) = (c₁ + c₂) +ᵥ (y 0 • u₁ + y 1 • u₂)
      rw [vadd_eq_add]; abel
  have hIcc : volume (Set.Icc (-1 / 2 : ℝ) (1 / 2)) = 1 := by
    rw [Real.volume_Icc, show (1 / 2 : ℝ) - (-1 / 2) = 1 by ring, ENNReal.ofReal_one]
  have hvol_box : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real box = 1 := by
    dsimp only [box, boxSet]
    rw [Measure.real, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
        (Fin 2)).measure_preimage_equiv, MeasureTheory.volume_pi_pi]
    simp only [hIcc, Fin.prod_univ_two, mul_one, ENNReal.toReal_one]
  have hvol_S : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      ((S₁ + S₂ : ConvexBody _) : Set _) = |LinearMap.det T| := by
    rw [hS_eq, Measure.real, measure_vadd, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), ← Measure.real, hvol_box, mul_one]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let A : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix b b T
  have hA_col (j : Fin 2) (u : EuclideanSpace ℝ (Fin 2))
      (hTu : T (EuclideanSpace.single j (1 : ℝ)) = u) (i : Fin 2) : A i j = u i := by
    dsimp only [A]
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    change (T (EuclideanSpace.single j (1 : ℝ))) i = u i; rw [hTu]
  have hA0 := hA_col 0 u₁ (by
    dsimp only [T]
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 • u₁ +
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 • u₂ = u₁
    simp)
  have hA1 := hA_col 1 u₂ (by
    dsimp only [T]
    change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 • u₁ +
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 • u₂ = u₂
    simp)
  have hnorm_sq (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) : u 0 * u 0 + u 1 * u 1 = 1 := by
    have h := real_inner_self_eq_norm_sq u
    rwa [hu, one_pow, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two] at h
  have hdot : u₂ 0 * u₁ 0 + u₂ 1 * u₁ 1 = ⟪u₁, u₂⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  have hdet_sq : LinearMap.det T ^ 2 = 3 / 4 := by
    rw [← LinearMap.det_toMatrix b T, Matrix.det_fin_two]
    change (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 = 3 / 4
    rw [hA0 0, hA1 1, hA0 1, hA1 0]
    have hlag : (u₁ 0 * u₂ 1 - u₂ 0 * u₁ 1) ^ 2 =
        (u₁ 0 * u₁ 0 + u₁ 1 * u₁ 1) * (u₂ 0 * u₂ 0 + u₂ 1 * u₂ 1) -
          (u₂ 0 * u₁ 0 + u₂ 1 * u₁ 1) ^ 2 := by ring
    rw [hlag, hnorm_sq u₁ hu₁, hnorm_sq u₂ hu₂, hdot, ← sq_abs, hinner]; norm_num
  have hdet_abs : |LinearMap.det T| = Real.sqrt 3 / 2 := by
    rw [← Real.sqrt_sq_eq_abs, hdet_sq, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hvol_S, hdet_abs] at hmv_sum; linarith

/-- The mixed area of a unit segment with direction `u` (`‖u‖ = 1`) and a planar convex body `A`
equals `(1 / 2) * A.width (toDual n)` for any unit vector `n` perpendicular to `u`. -/
theorem mixedVolume_unitSegment_body (c : EuclideanSpace ℝ (Fin 2))
    {u n : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : ⟪u, n⟫ = 0)
    (A : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    ConvexBody.planarMixedVolume (unitSegment c u) A =
      (1 / 2 : ℝ) * A.width (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) n) := by
  rw [unitSegment_eq_translateBody c u, ConvexBody.planarMixedVolume_translateBody_left,
    ConvexBody.planarMixedVolume_def, add_comm]
  let E₂ := EuclideanSpace ℝ (Fin 2); let v : Fin 2 → E₂ := ![n, u]
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> dsimp [v]
    · simp [hn]
    · simp [real_inner_comm, hun]
    · simp [hun]
    · simp [hu]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin,
      finrank_euclideanSpace_fin]
  let b : OrthonormalBasis (Fin 2) ℝ E₂ := OrthonormalBasis.mk hon hsp
  let eME : (ℝ × ℝ) ≃ᵐ E₂ :=
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have mp_e : MeasurePreserving eME volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
  let e : (ℝ × ℝ) ≃ᵐ E₂ := eME.trans b.repr.symm.toMeasurableEquiv
  have mp : MeasurePreserving e volume volume := b.measurePreserving_repr_symm.comp mp_e
  have hb0 : b 0 = n := by dsimp only [b]; rw [OrthonormalBasis.coe_mk]; rfl
  have hb1 : b 1 = u := by dsimp only [b]; rw [OrthonormalBasis.coe_mk]; rfl
  have he_apply (s t : ℝ) : e (s, t) = s • n + t • u := by
    have he_eq : e (s, t) = b.repr.symm (WithLp.toLp 2 ![s, t]) := by
      simp only [e, eME, MeasurableEquiv.trans_apply, LinearIsometryEquiv.coe_toMeasurableEquiv]
      congr 1
    rw [he_eq, ← b.sum_repr_symm, Fin.sum_univ_two, hb0, hb1]
    change (WithLp.toLp 2 ![s, t]) 0 • n + (WithLp.toLp 2 ![s, t]) 1 • u = s • n + t • u
    rfl
  let As (s : ℝ) : Set ℝ := Prod.mk s ⁻¹' (e ⁻¹' (A : Set E₂))
  let Ss (s : ℝ) : Set ℝ := Prod.mk s ⁻¹' (e ⁻¹' ((A + unitSegment 0 u : ConvexBody E₂) : Set E₂))
  have hmem_As (s t : ℝ) : t ∈ As s ↔ s • n + t • u ∈ A := by
    simp only [As, Set.mem_preimage, he_apply, SetLike.mem_coe]
  have hmem_Ss (s t : ℝ) : t ∈ Ss s ↔ s • n + t • u ∈ (A + unitSegment 0 u : ConvexBody E₂) := by
    simp only [Ss, Set.mem_preimage, he_apply, SetLike.mem_coe]
  have hSs_eq (s : ℝ) : Ss s = As s + Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    ext t; rw [hmem_Ss, Set.mem_add]; constructor
    · intro ht
      rw [← SetLike.mem_coe, ConvexBody.coe_add, Set.mem_add] at ht
      rcases ht with ⟨a, ha, y, hy, hay⟩
      rcases mem_unitSegment.mp hy with ⟨r, hr, rfl⟩; rw [zero_add] at hay
      have ha_eq : s • n + (t - r) • u = a := by
        rw [sub_smul]
        calc s • n + (t • u - r • u) = (s • n + t • u) - r • u := by abel
          _ = (a + r • u) - r • u := by rw [hay]
          _ = a := add_sub_cancel_right a _
      exact ⟨t - r, (hmem_As s (t - r)).mpr (ha_eq ▸ ha), r, hr, sub_add_cancel t r⟩
    · rintro ⟨t₀, ht₀, r, hr, rfl⟩
      rw [← SetLike.mem_coe, ConvexBody.coe_add, Set.mem_add]
      refine ⟨s • n + t₀ • u, (hmem_As s t₀).mp ht₀, r • u,
        mem_unitSegment.mpr ⟨r, hr, zero_add _⟩, ?_⟩
      rw [add_smul]; abel
  let In : Set ℝ := Set.Icc (-A.innerSupportFun (-n)) (A.innerSupportFun n)
  have hAs_ne_iff (s : ℝ) : (As s).Nonempty ↔ s ∈ In := by
    constructor
    · rintro ⟨t, ht⟩
      have hx : s • n + t • u ∈ A := (hmem_As s t).mp ht
      have hxn : ⟪s • n + t • u, n⟫ = s := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hn, hun]; ring
      exact ⟨by linarith [(by rw [inner_neg_right, hxn] : ⟪s • n + t • u, -n⟫ = -s) ▸
        A.inner_le_innerSupportFun (-n) hx], hxn ▸ A.inner_le_innerSupportFun n hx⟩
    · intro hs
      obtain ⟨x₁, hx₁, hmax⟩ := A.exists_mem_inner_eq_innerSupportFun n
      obtain ⟨x₂, hx₂, hmin⟩ := A.exists_mem_inner_eq_innerSupportFun (-n)
      rw [inner_neg_right] at hmin
      let projN : E₂ →ₗ[ℝ] ℝ := (InnerProductSpace.toDual ℝ E₂ n).toLinearMap
      have hprojN (x : E₂) : projN x = ⟪x, n⟫ := by
        simp only [projN, ContinuousLinearMap.coe_coe, InnerProductSpace.toDual_apply_apply,
          real_inner_comm]
      obtain ⟨x, hxA, hxs⟩ := (A.convex.linear_image projN).ordConnected.out
        ⟨x₂, hx₂, by rw [hprojN]; linarith⟩ ⟨x₁, hx₁, by rw [hprojN, hmax]⟩ hs
      rw [hprojN] at hxs
      have hx_exp : x = s • n + ⟪x, u⟫ • u := by
        have hsum := (b.sum_repr x).symm
        rw [Fin.sum_univ_two, b.repr_apply_apply, b.repr_apply_apply, hb0, hb1] at hsum
        have hn_eq : ⟪n, x⟫ = s := by rw [real_inner_comm]; exact hxs
        have hu_eq : ⟪u, x⟫ = ⟪x, u⟫ := real_inner_comm x u
        rw [hn_eq, hu_eq] at hsum; exact hsum
      exact ⟨⟪x, u⟫, (hmem_As s ⟪x, u⟫).mpr (hx_exp ▸ hxA)⟩
  have hvol_slice (s : ℝ) :
      (volume : Measure ℝ) (Ss s) =
        (volume : Measure ℝ) (As s) + In.indicator (fun _ ↦ (1 : ℝ≥0∞)) s := by
    by_cases hs : s ∈ In
    · have hne : (As s).Nonempty := (hAs_ne_iff s).mpr hs
      have hconv : Convex ℝ (As s) := fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
        rw [hmem_As] at ht₁ ht₂ ⊢
        have hlin : s • n + (a • t₁ + b • t₂) • u =
            a • (s • n + t₁ • u) + b • (s • n + t₂ • u) := by
          simp only [smul_eq_mul]
          calc s • n + (a * t₁ + b * t₂) • u
              = (a + b) • (s • n) + (a * t₁ + b * t₂) • u := by rw [hab, one_smul]
            _ = (a * s) • n + (b * s) • n + ((a * t₁) • u + (b * t₂) • u) := by
              rw [add_smul, add_smul, smul_smul, smul_smul]
            _ = _ := by
              rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]; abel
        rw [hlin]; exact A.convex ht₁ ht₂ ha hb hab
      have hcomp : IsCompact (As s) := by
        have hclosed : IsClosed (As s) := by
          rw [show As s = (fun t : ℝ ↦ s • n + t • u) ⁻¹' (A : Set E₂) from
            Set.ext fun t ↦ hmem_As s t]
          exact A.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
        obtain ⟨R, hR⟩ := A.isCompact.isBounded.subset_closedBall (0 : E₂)
        refine Metric.isCompact_of_isClosed_isBounded hclosed
          ((Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R + ‖s • n‖)).subset fun t ht ↦ ?_)
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        have h1 : ‖s • n + t • u‖ ≤ R := mem_closedBall_zero_iff.mp (hR ((hmem_As s t).mp ht))
        have h2 : |t| = ‖t • u‖ := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
        have h3 : ‖t • u‖ ≤ ‖s • n + t • u‖ + ‖s • n‖ := by
          simpa only [add_sub_cancel_left] using norm_sub_le (s • n + t • u) (s • n)
        linarith
      let a₀ := sInf (As s); let b₀ := sSup (As s)
      obtain ⟨t₀, ht₀⟩ := hne
      have hne' : (As s).Nonempty := ⟨t₀, ht₀⟩
      have hle : a₀ ≤ b₀ := (csInf_le hcomp.bddBelow ht₀).trans (le_csSup hcomp.bddAbove ht₀)
      have hIcc_As : As s = Set.Icc a₀ b₀ := Set.Subset.antisymm
        (fun t ht ↦ ⟨csInf_le hcomp.bddBelow ht, le_csSup hcomp.bddAbove ht⟩)
        (hconv.ordConnected.out (hcomp.sInf_mem hne') (hcomp.sSup_mem hne'))
      have hsumIcc : Set.Icc a₀ b₀ + Set.Icc (-1 / 2 : ℝ) (1 / 2) =
          Set.Icc (a₀ - 1 / 2) (b₀ + 1 / 2) := by
        ext t; rw [Set.mem_add]; constructor
        · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
        · rintro ⟨ht1, ht2⟩; let x := min b₀ (max a₀ t)
          have h_lo : t - 1 / 2 ≤ x :=
            le_min (by linarith) ((by linarith : t - 1 / 2 ≤ t).trans (le_max_right a₀ t))
          have h_hi : x ≤ t + 1 / 2 :=
            (min_le_right b₀ (max a₀ t)).trans (max_le (by linarith) (by linarith))
          exact ⟨x, ⟨le_min hle (le_max_left _ _), min_le_left _ _⟩,
            t - x, ⟨by linarith, by linarith⟩, by ring⟩
      rw [Set.indicator_of_mem hs, hSs_eq, hIcc_As, hsumIcc, Real.volume_Icc, Real.volume_Icc,
        show (b₀ + 1 / 2) - (a₀ - 1 / 2) = (b₀ - a₀) + 1 by ring,
        ENNReal.ofReal_add (sub_nonneg.mpr hle) zero_le_one, ENNReal.ofReal_one]
    · have hempty : As s = ∅ := Set.not_nonempty_iff_eq_empty.mp (mt (hAs_ne_iff s).mp hs)
      rw [Set.indicator_of_notMem hs, hSs_eq, hempty, Set.empty_add, measure_empty, add_zero]
  have hmeas (K : ConvexBody E₂) : MeasurableSet (e ⁻¹' (K : Set E₂)) :=
    K.isCompact.isClosed.measurableSet.preimage e.measurable
  have hvol_pre (K : ConvexBody E₂) : (volume : Measure E₂) (K : Set E₂) =
      ∫⁻ s : ℝ, (volume : Measure ℝ) (Prod.mk s ⁻¹' (e ⁻¹' (K : Set E₂))) := by
    rw [← mp.measure_preimage_equiv (K : Set E₂), Measure.volume_eq_prod ℝ ℝ,
      Measure.prod_apply (hmeas K)]
  have hIn_vol : (∫⁻ s : ℝ, In.indicator (fun _ ↦ (1 : ℝ≥0∞)) s) =
      ENNReal.ofReal (A.width (InnerProductSpace.toDual ℝ E₂ n)) := by
    change (∫⁻ s : ℝ, In.indicator 1 s) = _
    rw [lintegral_indicator_one measurableSet_Icc]
    rw [Real.volume_Icc, sub_neg_eq_add, A.innerSupportFun_eq_supportFun_toDual n,
      A.innerSupportFun_eq_supportFun_toDual (-n), map_neg, ConvexBody.width_def]
  have hvol_eq : (volume : Measure E₂) ((A + unitSegment 0 u : ConvexBody E₂) : Set E₂) =
      (volume : Measure E₂) (A : Set E₂) +
        ENNReal.ofReal (A.width (InnerProductSpace.toDual ℝ E₂ n)) := by
    rw [hvol_pre (A + unitSegment 0 u), hvol_pre A]
    change (∫⁻ s : ℝ, (volume : Measure ℝ) (Ss s)) = _
    simp_rw [hvol_slice]
    rw [lintegral_add_left (measurable_measure_prodMk_left (hmeas A)), hIn_vol]
  have hvol_real_eq :
      (volume : Measure E₂).real ((A + unitSegment 0 u : ConvexBody E₂) : Set E₂) =
        (volume : Measure E₂).real (A : Set E₂) + A.width (InnerProductSpace.toDual ℝ E₂ n) := by
    rw [measureReal_def, measureReal_def, hvol_eq,
      ENNReal.toReal_add A.isCompact.measure_lt_top.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (A.width_nonneg _)]
  have hseg0 : (volume : Measure E₂).real ((unitSegment 0 u : ConvexBody _) : Set E₂) = 0 := by
    rw [← ConvexBody.planarMixedVolume_self (unitSegment 0 u)]
    exact mixedVolume_unitSegment_self 0 u
  rw [hvol_real_eq, hseg0]; ring

/-! ### Part 3: Planar Area-Perimeter-Width Inequality and Equiangular Witnesses -/

/-- Main planar Section 1 example (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex:343-350`):
for any three equiangular unit directions `u : Fin 3 → EuclideanSpace ℝ (Fin 2)`
(`‖u i‖ = 1`, `|⟪u i, u j⟫| = 1 / 2` for `i ≠ j`) with perpendicular unit normals `n i`, and any
planar convex body `A : ConvexBody (EuclideanSpace ℝ (Fin 2))`,
`Area(A) * A.cauchyPerimeter ≤ (64 / (3 * √3 * π)) * w₀ * w₁ * w₂`. -/
theorem planar_area_mul_perimeter_le_of_equiangular
    (u c n : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hu : ∀ i, ‖u i‖ = 1)
    (hequi : ∀ i j, i ≠ j → |⟪u i, u j⟫| = 1 / 2)
    (hn : ∀ i, ‖n i‖ = 1 ∧ ⟪u i, n i⟫ = 0)
    (A : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (A : Set _) * A.cauchyPerimeter ≤
      (64 / (3 * Real.sqrt 3 * Real.pi)) *
        (A.width (InnerProductSpace.toDual ℝ _ (n 0)) *
         A.width (InnerProductSpace.toDual ℝ _ (n 1)) *
         A.width (InnerProductSpace.toDual ℝ _ (n 2))) := by
  let Δ : Fin 5 → ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
    ![unitSegment (c 0) (u 0), unitSegment (c 1) (u 1), unitSegment (c 2) (u 2),
      ConvexBody.closedBall 0 1 zero_le_one, A]
  let M := planarMixedVolumeMatrix Δ
  have hM : M ∈ lorentzianSet 5 := isLorentzian_planarMixedVolumeMatrix Δ
  have hpent := pentagonal_inequality hM 0 1 2 3 4
  have h01 : M 0 1 = Real.sqrt 3 / 4 :=
    mixedVolume_unitSegment_pair (c 0) (c 1) (hu 0) (hu 1) (hequi 0 1 (by decide))
  have h02 : M 0 2 = Real.sqrt 3 / 4 :=
    mixedVolume_unitSegment_pair (c 0) (c 2) (hu 0) (hu 2) (hequi 0 2 (by decide))
  have h12 : M 1 2 = Real.sqrt 3 / 4 :=
    mixedVolume_unitSegment_pair (c 1) (c 2) (hu 1) (hu 2) (hequi 1 2 (by decide))
  have h33 : M 3 3 = Real.pi := by
    change ConvexBody.planarMixedVolume
        (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one)
        (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one) = Real.pi
    rw [ConvexBody.planarMixedVolume_closedBall_self 0 zero_le_one, one_pow, mul_one]
  have h34 : M 3 4 = (1 / 2 : ℝ) * A.cauchyPerimeter := mixedVolume_unitBall_body A
  have h44 : M 4 4 = (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (A : Set _) := by
    change ConvexBody.planarMixedVolume A A = _; rw [ConvexBody.planarMixedVolume_self]
  have h03 : M 0 3 = 1 := mixedVolume_unitSegment_unitBall (c 0) (hu 0)
  have h13 : M 1 3 = 1 := mixedVolume_unitSegment_unitBall (c 1) (hu 1)
  have h23 : M 2 3 = 1 := mixedVolume_unitSegment_unitBall (c 2) (hu 2)
  have h04 : M 0 4 = (1 / 2 : ℝ) * A.width (InnerProductSpace.toDual ℝ _ (n 0)) :=
    mixedVolume_unitSegment_body (c 0) (hu 0) (hn 0).1 (hn 0).2 A
  have h14 : M 1 4 = (1 / 2 : ℝ) * A.width (InnerProductSpace.toDual ℝ _ (n 1)) :=
    mixedVolume_unitSegment_body (c 1) (hu 1) (hn 1).1 (hn 1).2 A
  have h24 : M 2 4 = (1 / 2 : ℝ) * A.width (InnerProductSpace.toDual ℝ _ (n 2)) :=
    mixedVolume_unitSegment_body (c 2) (hu 2) (hn 2).1 (hn 2).2 A
  rw [h01, h02, h12, h33, h34, h44, h03, h13, h23, h04, h14, h24] at hpent
  have hsqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hconst_pos : 0 < 3 * Real.sqrt 3 * Real.pi := by positivity
  have hlhs : (Real.sqrt 3 / 4) * (Real.sqrt 3 / 4) * (Real.sqrt 3 / 4) * Real.pi *
      ((1 / 2 : ℝ) * A.cauchyPerimeter) *
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (A : Set _) =
      (3 * Real.sqrt 3 * Real.pi / 128) *
        ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (A : Set _) *
          A.cauchyPerimeter) := by
    calc _ = (Real.sqrt 3 * Real.sqrt 3 * Real.sqrt 3 * Real.pi / 128) *
          ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (A : Set _) *
            A.cauchyPerimeter) := by ring
      _ = _ := by rw [hsqrt3_sq]
  rw [hlhs] at hpent
  have hmul := mul_le_mul_of_nonneg_left hpent
    (show 0 ≤ 128 / (3 * Real.sqrt 3 * Real.pi) by positivity)
  have hcancel : (128 / (3 * Real.sqrt 3 * Real.pi)) * (3 * Real.sqrt 3 * Real.pi / 128) = 1 := by
    field_simp [hconst_pos.ne']
  rw [← mul_assoc, hcancel, one_mul] at hmul
  refine hmul.trans_eq ?_; ring

/-- De Giorgi perimeter version of `planar_area_mul_perimeter_le_of_equiangular` for planar
convex bodies `A` with nonempty interior. -/
theorem planar_area_mul_perimeter_le_of_equiangular_perimeter
    (u c n : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hu : ∀ i, ‖u i‖ = 1)
    (hequi : ∀ i j, i ≠ j → |⟪u i, u j⟫| = 1 / 2)
    (hn : ∀ i, ‖n i‖ = 1 ∧ ⟪u i, n i⟫ = 0)
    {A : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hAi : (interior (A : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (A : Set _) *
        (TauCeti.perimeter volume
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) (A : Set _)).toReal ≤
      (64 / (3 * Real.sqrt 3 * Real.pi)) *
        (A.width (InnerProductSpace.toDual ℝ _ (n 0)) *
         A.width (InnerProductSpace.toDual ℝ _ (n 1)) *
         A.width (InnerProductSpace.toDual ℝ _ (n 2))) := by
  rw [← ConvexBody.cauchyPerimeter_eq_perimeter_toReal hAi]
  exact planar_area_mul_perimeter_le_of_equiangular u c n hu hequi hn A

/-- One-dimensional boundary Hausdorff-measure version of
`planar_area_mul_perimeter_le_of_equiangular` for planar convex bodies `A` with nonempty
interior. -/
theorem planar_area_mul_perimeter_le_of_equiangular_hausdorff
    (u c n : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hu : ∀ i, ‖u i‖ = 1)
    (hequi : ∀ i j, i ≠ j → |⟪u i, u j⟫| = 1 / 2)
    (hn : ∀ i, ‖n i‖ = 1 ∧ ⟪u i, n i⟫ = 0)
    {A : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hAi : (interior (A : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (A : Set _) *
        ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (frontier (A : Set _))).toReal ≤
      (64 / (3 * Real.sqrt 3 * Real.pi)) *
        (A.width (InnerProductSpace.toDual ℝ _ (n 0)) *
         A.width (InnerProductSpace.toDual ℝ _ (n 1)) *
         A.width (InnerProductSpace.toDual ℝ _ (n 2))) := by
  rw [← ConvexBody.cauchyPerimeter_eq_euclideanHausdorffMeasure_frontier hAi]
  exact planar_area_mul_perimeter_le_of_equiangular u c n hu hequi hn A

/-- Concrete equiangular triple of unit directions in `ℝ²` at mutual angles `2π / 3`. -/
noncomputable def equiangularDir : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2],
    WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2]]

/-- Definitional unfolding of `equiangularDir`. -/
theorem equiangularDir_def :
    equiangularDir =
      ![WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2],
        WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2]] :=
  by rfl

/-- Concrete unit normals perpendicular to `equiangularDir`. -/
noncomputable def equiangularNormal : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 1],
    WithLp.toLp 2 ![-Real.sqrt 3 / 2, -1 / 2],
    WithLp.toLp 2 ![Real.sqrt 3 / 2, -1 / 2]]

/-- Definitional unfolding of `equiangularNormal`. -/
theorem equiangularNormal_def :
    equiangularNormal =
      ![WithLp.toLp 2 ![0, 1],
        WithLp.toLp 2 ![-Real.sqrt 3 / 2, -1 / 2],
        WithLp.toLp 2 ![Real.sqrt 3 / 2, -1 / 2]] :=
  by rfl

private lemma norm_toLp_finTwo {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ‖WithLp.toLp 2 ![x, y]‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  change ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1
  rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
  exact h

/-- Every vector in `equiangularDir` has unit norm. -/
theorem norm_equiangularDir (i : Fin 3) : ‖equiangularDir i‖ = 1 := by
  rw [equiangularDir_def]; fin_cases i
  · exact norm_toLp_finTwo (by norm_num)
  · exact norm_toLp_finTwo (by ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num)
  · exact norm_toLp_finTwo (by ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num)

/-- Distinct vectors in `equiangularDir` satisfy `|⟪u_i, u_j⟫| = 1 / 2`. -/
theorem abs_inner_equiangularDir {i j : Fin 3} (hij : i ≠ j) :
    |⟪equiangularDir i, equiangularDir j⟫| = 1 / 2 := by
  rw [equiangularDir_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · change |(-1 / 2 : ℝ) * 1 + (Real.sqrt 3 / 2) * 0| = 1 / 2; norm_num
  · change |(-1 / 2 : ℝ) * 1 + (-Real.sqrt 3 / 2) * 0| = 1 / 2; norm_num
  · change |(1 : ℝ) * (-1 / 2) + 0 * (Real.sqrt 3 / 2)| = 1 / 2; norm_num
  · exact absurd rfl hij
  · change |(-1 / 2 : ℝ) * (-1 / 2) + (-Real.sqrt 3 / 2) * (Real.sqrt 3 / 2)| = 1 / 2
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  · change |(1 : ℝ) * (-1 / 2) + 0 * (-Real.sqrt 3 / 2)| = 1 / 2; norm_num
  · change |(-1 / 2 : ℝ) * (-1 / 2) + (Real.sqrt 3 / 2) * (-Real.sqrt 3 / 2)| = 1 / 2
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  · exact absurd rfl hij

/-- Every vector in `equiangularNormal` has unit norm. -/
theorem norm_equiangularNormal (i : Fin 3) : ‖equiangularNormal i‖ = 1 := by
  rw [equiangularNormal_def]; fin_cases i
  · exact norm_toLp_finTwo (by norm_num)
  · exact norm_toLp_finTwo (by ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num)
  · exact norm_toLp_finTwo (by ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num)

/-- Each `equiangularNormal i` is orthogonal to `equiangularDir i`. -/
theorem inner_equiangularDir_equiangularNormal (i : Fin 3) :
    ⟪equiangularDir i, equiangularNormal i⟫ = 0 := by
  rw [equiangularDir_def, equiangularNormal_def, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_two]
  fin_cases i
  · change (0 : ℝ) * 1 + 1 * 0 = 0; ring
  · change (-Real.sqrt 3 / 2) * (-1 / 2) + (-1 / 2) * (Real.sqrt 3 / 2) = 0; ring
  · change (Real.sqrt 3 / 2) * (-1 / 2) + (-1 / 2) * (-Real.sqrt 3 / 2) = 0; ring

/-- Concrete non-vacuous specialization of `planar_area_mul_perimeter_le_of_equiangular` to the
canonical equiangular directions `equiangularDir` and perpendicular normals `equiangularNormal`. -/
theorem planar_area_mul_perimeter_le_equilateral
    (A : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (A : Set _) * A.cauchyPerimeter ≤
      (64 / (3 * Real.sqrt 3 * Real.pi)) *
        (A.width (InnerProductSpace.toDual ℝ _ (equiangularNormal 0)) *
         A.width (InnerProductSpace.toDual ℝ _ (equiangularNormal 1)) *
         A.width (InnerProductSpace.toDual ℝ _ (equiangularNormal 2))) :=
  planar_area_mul_perimeter_le_of_equiangular equiangularDir (fun _ ↦ 0) equiangularNormal
    norm_equiangularDir (fun _ _ hij ↦ abs_inner_equiangularDir hij)
    (fun i ↦ ⟨norm_equiangularNormal i, inner_equiangularDir_equiangularNormal i⟩) A

/-- Concrete nonempty-interior witness for `planar_area_mul_perimeter_le_of_equiangular_perimeter`
and `planar_area_mul_perimeter_le_of_equiangular_hausdorff` on the planar unit disk
`ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one`. -/
theorem planar_area_mul_perimeter_le_equilateral_unitBall :
    let B : ConvexBody (EuclideanSpace ℝ (Fin 2)) := ConvexBody.closedBall 0 1 zero_le_one
    (interior (B : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (B : Set _) *
        (TauCeti.perimeter volume
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) (B : Set _)).toReal ≤
      (64 / (3 * Real.sqrt 3 * Real.pi)) *
        (B.width (InnerProductSpace.toDual ℝ _ (equiangularNormal 0)) *
         B.width (InnerProductSpace.toDual ℝ _ (equiangularNormal 1)) *
         B.width (InnerProductSpace.toDual ℝ _ (equiangularNormal 2))) ∧
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (B : Set _) *
        ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (frontier (B : Set _))).toReal ≤
      (64 / (3 * Real.sqrt 3 * Real.pi)) *
        (B.width (InnerProductSpace.toDual ℝ _ (equiangularNormal 0)) *
         B.width (InnerProductSpace.toDual ℝ _ (equiangularNormal 1)) *
         B.width (InnerProductSpace.toDual ℝ _ (equiangularNormal 2))) := by
  let B : ConvexBody (EuclideanSpace ℝ (Fin 2)) := ConvexBody.closedBall 0 1 zero_le_one
  have hBi : (interior (B : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    ⟨0, ConvexBody.mem_interior_closedBall_self 0 one_pos⟩
  refine ⟨hBi,
    planar_area_mul_perimeter_le_of_equiangular_perimeter equiangularDir (fun _ ↦ 0)
      equiangularNormal norm_equiangularDir (fun _ _ hij ↦ abs_inner_equiangularDir hij)
      (fun i ↦ ⟨norm_equiangularNormal i, inner_equiangularDir_equiangularNormal i⟩) hBi,
    planar_area_mul_perimeter_le_of_equiangular_hausdorff equiangularDir (fun _ ↦ 0)
      equiangularNormal norm_equiangularDir (fun _ _ hij ↦ abs_inner_equiangularDir hij)
      (fun i ↦ ⟨norm_equiangularNormal i, inner_equiangularDir_equiangularNormal i⟩) hBi⟩

end Papers.arxiv_2510_25030
