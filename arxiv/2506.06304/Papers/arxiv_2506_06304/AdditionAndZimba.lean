module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoya Kise, Takesa Uehara, Takashi
   Shinzato, "Trigonometric Ratios Can Prove the Pythagorean Theorem", arXiv:2506.06304 (v1),
   https://arxiv.org/abs/2506.06304v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Analysis.Convex.Side
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Papers.arxiv_2506_06304.EuclideanAltitude

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Appendix: Addition/Subtraction Formulas and Zimba's Pythagorean Identity Proof

This module formalizes the geometric derivations in the Appendix (including Footnotes 2 and 3)
of Kise, Uehara, and Shinzato, "Trigonometric Ratios Can Prove the Pythagorean Theorem"
(`arXiv:2506.06304v1`). All derivations follow the paper's noncircular geometric arguments without
invoking `Real.sin_add`, `Real.cos_add`, `Real.sin_sub`, `Real.cos_sub`,
`Real.sin_sq_add_cos_sq`, `Real.cos_sq_add_sin_sq`, or `Real.one_add_tan_sq`, and use only
standard Lean axioms.

## Main declarations

* `inv_cos_sq_eq_one_add_tan_sq_from_fig6`, `exists_fig6_configuration`,
  `inv_cos_sq_eq_one_add_tan_sq_of_mem_Ioo`: Geometric proof of $1 / \cos^2 \alpha = 1 + \tan^2
  \alpha$ for acute $\alpha$ via the altitude of a right triangle.
* `exists_fig4_configuration`, `sin_add_from_fig4`, `cos_add_from_fig4`,
  `sin_add_of_mem_Ioo`, `cos_add_of_mem_Ioo`: Geometric proofs of the angle-addition formulas for
  sine and cosine via the laws of sines and cosines.
* `exists_fig5_configuration`, `sin_sub_from_fig5`, `cos_sub_from_fig5`,
  `sin_sub_of_mem_Ioo`, `cos_sub_of_mem_Ioo`: Geometric proofs of the angle-subtraction formulas
  for sine and cosine for $0 < \beta < \alpha < \pi / 2$.
* `exists_fig7_configuration`, `zimba_area_and_eq5_from_fig7`, `zimba_eq5_of_mem_Ioo`,
  `cos_sq_add_sin_sq_of_mem_Ioo_from_zimba`, `cos_sq_add_sin_sq_from_zimba`: Zimba's cyclic
  quadrilateral proof of Eq. (5) and $1 = \cos^2 \theta + \sin^2 \theta$.

## Source correspondence

* `pythagorean_maa_eng.tex` (`arXiv:2506.06304v1`):
  - Appendix Footnote 2: `inv_cos_sq_eq_one_add_tan_sq_from_fig6`,
    `exists_fig6_configuration`, `inv_cos_sq_eq_one_add_tan_sq_of_mem_Ioo`.
  - Appendix Part 1: `exists_fig4_configuration`,
    `sin_add_from_fig4`, `cos_add_from_fig4`, `sin_add_of_mem_Ioo`, `cos_add_of_mem_Ioo`.
  - Appendix Part 2: `exists_fig5_configuration`, `sin_sub_from_fig5`,
    `cos_sub_from_fig5`, `sin_sub_of_mem_Ioo`, `cos_sub_of_mem_Ioo`.
  - Appendix Footnote 3: `exists_fig7_configuration`,
    `zimba_area_and_eq5_from_fig7`, `zimba_eq5_of_mem_Ioo`,
    `cos_sq_add_sin_sq_of_mem_Ioo_from_zimba`, `cos_sq_add_sin_sq_from_zimba`.

## Formalization Notes

* In `pythagorean_maa_eng.tex` at the start of the subtraction-formula derivation (`L439`), the
  text writes "As shown in Fig. 6" (`\zu{Fig6}`), which is a cross-reference typo for Fig. 5
  (`\zu{Fig5}`); Fig. 6 illustrates $1 / \cos^2 \alpha = 1 + \tan^2 \alpha$ while Fig. 5
  illustrates the subtraction formulas. The mathematical statements are unaffected.
-/

public section

namespace Papers.arxiv_2506_06304

open AffineSubspace EuclideanGeometry InnerProductGeometry
open scoped EuclideanGeometry Real RealInnerProductSpace

section PlanarLineMapHelpers

private lemma planarPt_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma lineMap_planarPt (x₁ y₁ x₂ y₂ t : ℝ) :
    AffineMap.lineMap (planarPt x₁ y₁) (planarPt x₂ y₂) t =
      planarPt ((1 - t) * x₁ + t * x₂) ((1 - t) * y₁ + t * y₂) := by
  refine planarPt_ext ?_ ?_
  · simp [AffineMap.lineMap_apply_module]
  · simp [AffineMap.lineMap_apply_module]

end PlanarLineMapHelpers

section Footnote2SecantIdentity

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Geometric proof of `1 / Real.cos α ^ 2 = 1 + Real.tan α ^ 2` from the configuration of Fig. 6
(Appendix Footnote 2): in right triangle `ABD` with `∠ B A D = π / 2`,
`C = lineAltitudeFoot B A D` is the foot of the perpendicular from `A` to `BD`, `dist B C = 1`,
and `∠ A B C = α`. -/
theorem inv_cos_sq_eq_one_add_tan_sq_from_fig6 {A B D : P} {α : ℝ}
    (hBAD : ∠ B A D = Real.pi / 2) (hAB : A ≠ B) (hAD : A ≠ D)
    (hBC : dist B (lineAltitudeFoot B A D) = 1)
    (hα : ∠ A B (lineAltitudeFoot B A D) = α) :
    let C : P := lineAltitudeFoot B A D
    Sbtw ℝ B C D ∧
      ∠ A C B = Real.pi / 2 ∧
      ∠ A C D = Real.pi / 2 ∧
      0 < α ∧ α < Real.pi / 2 ∧
      dist A C = Real.tan α ∧
      dist A B = 1 / Real.cos α ∧
      ∠ D A C = α ∧
      dist C D = Real.tan α ^ 2 ∧
      dist B D = 1 + Real.tan α ^ 2 ∧
      Real.cos α = dist A B / dist B D ∧
      1 / Real.cos α ^ 2 = 1 + Real.tan α ^ 2 := by
  let C : P := lineAltitudeFoot B A D
  have hnc_BAD : ¬Collinear ℝ ({B, A, D} : Set P) := by
    rw [Set.pair_comm A D]
    exact not_collinear_of_angle_eq_pi_div_two hBAD hAB.symm hAD.symm
  obtain ⟨_, hDBA_lt, _, hBDA_lt⟩ :=
    angle_pos_and_lt_pi_div_two_of_right hBAD hAB.symm hAD.symm
  have hABD_lt : ∠ A B D < Real.pi / 2 := by
    rw [EuclideanGeometry.angle_comm]
    exact hDBA_lt
  obtain ⟨hSbtw, hBCA, hACD, hBC_ne, hCD_ne, hAC_ne, _, _, hABC_eq, hADC_eq, hBD_sum⟩ :=
    sbtw_orthogonalProjection_of_acute hnc_BAD hABD_lt hBDA_lt
  change Sbtw ℝ B C D at hSbtw
  change ∠ B C A = Real.pi / 2 at hBCA
  change ∠ A C D = Real.pi / 2 at hACD
  change B ≠ C at hBC_ne
  change C ≠ D at hCD_ne
  change A ≠ C at hAC_ne
  change ∠ A B C = ∠ A B D at hABC_eq
  change ∠ A D C = ∠ B D A at hADC_eq
  change dist B C + dist C D = dist B D at hBD_sum
  have hACB : ∠ A C B = Real.pi / 2 := by
    rw [EuclideanGeometry.angle_comm]
    exact hBCA
  obtain ⟨_, _, hα_pos, hα_lt⟩ := angle_pos_and_lt_pi_div_two_of_right hACB hAC_ne hBC_ne
  rw [hα] at hα_pos hα_lt
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩
  have htan_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
  have hAC_dist : dist A C = Real.tan α := by
    have htan := tan_angle_of_angle_eq_pi_div_two hACB
    rw [EuclideanGeometry.angle_comm C B A, hα, hBC, div_one] at htan
    exact htan.symm
  have hAB_dist : dist A B = 1 / Real.cos α := by
    have hdiv := dist_div_cos_angle_of_angle_eq_pi_div_two hACB (Or.inr hBC_ne)
    rw [EuclideanGeometry.angle_comm C B A, hα, hBC] at hdiv
    exact hdiv.symm
  have hDAC : ∠ D A C = α := by
    have hsum_BAD := angle_add_angle_eq_pi_div_two_of_right hBAD hAB.symm hAD.symm
    have hsum_ACD := angle_add_angle_eq_pi_div_two_of_right hACD hAC_ne hCD_ne.symm
    rw [EuclideanGeometry.angle_comm D B A, ← hABC_eq, hα] at hsum_BAD
    rw [hADC_eq] at hsum_ACD
    linarith
  have hCD_dist : dist C D = Real.tan α ^ 2 := by
    have hDCA : ∠ D C A = Real.pi / 2 := by
      rw [EuclideanGeometry.angle_comm]
      exact hACD
    have htan := tan_angle_of_angle_eq_pi_div_two hDCA
    rw [EuclideanGeometry.angle_comm C A D, hDAC, hAC_dist, dist_comm D C] at htan
    have htan_mul := congrArg (· * Real.tan α) htan
    rw [div_mul_cancel₀ _ htan_pos.ne', ← sq] at htan_mul
    exact htan_mul.symm
  have hBD_dist : dist B D = 1 + Real.tan α ^ 2 := by
    rw [← hBD_sum, hBC, hCD_dist]
  have hcos_eq : Real.cos α = dist A B / dist B D := by
    have hDAB : ∠ D A B = Real.pi / 2 := by
      rw [EuclideanGeometry.angle_comm]
      exact hBAD
    have hcos := cos_angle_of_angle_eq_pi_div_two hDAB
    rw [← hABC_eq, hα, dist_comm B A, dist_comm D B] at hcos
    exact hcos
  have hid : 1 / Real.cos α ^ 2 = 1 + Real.tan α ^ 2 := by
    have h1 : Real.cos α = (1 / Real.cos α) / (1 + Real.tan α ^ 2) := by
      rw [← hAB_dist, ← hBD_dist, hcos_eq]
    have hden : (1 + Real.tan α ^ 2) ≠ 0 := by positivity
    field_simp [hcos_pos.ne', hden] at h1 ⊢
    linarith
  exact ⟨hSbtw, hACB, hACD, hα_pos, hα_lt, hAC_dist, hAB_dist, hDAC, hCD_dist, hBD_dist,
    hcos_eq, hid⟩

/-- Existence of the Fig. 6 configuration in `EuclideanSpace ℝ (Fin 2)` for any `0 < α < π / 2`.
Constructed explicitly without invoking `cos² α + sin² α = 1` or `1 + tan² α = 1 / cos² α`. -/
theorem exists_fig6_configuration {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    ∃ A B D : EuclideanSpace ℝ (Fin 2),
      let C : EuclideanSpace ℝ (Fin 2) := lineAltitudeFoot B A D
      ∠ B A D = Real.pi / 2 ∧
        A ≠ B ∧
        A ≠ D ∧
        dist B C = 1 ∧
        ∠ A B C = α ∧
        Sbtw ℝ B C D := by
  have htan_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα₀ hα₁
  let B : EuclideanSpace ℝ (Fin 2) := planarPt 0 0
  let C₀ : EuclideanSpace ℝ (Fin 2) := planarPt 1 0
  let A : EuclideanSpace ℝ (Fin 2) := planarPt 1 (Real.tan α)
  let D : EuclideanSpace ℝ (Fin 2) := planarPt (1 + Real.tan α ^ 2) 0
  have hBD_ne : B ≠ D := by
    rw [ne_eq, planarPt_inj]
    rintro ⟨h0, -⟩
    nlinarith [sq_nonneg (Real.tan α)]
  have hpos : 0 < 1 + Real.tan α ^ 2 := by positivity
  have hfoot : lineAltitudeFoot B A D = C₀ := by
    rw [lineAltitudeFoot_eq_lineMap hBD_ne]
    have hnum : ⟪A -ᵥ B, D -ᵥ B⟫ = 1 + Real.tan α ^ 2 := by
      rw [inner_vsub_planarPt]
      ring
    have hden : ‖D -ᵥ B‖ ^ 2 = (1 + Real.tan α ^ 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_vsub_planarPt]
      ring
    rw [hnum, hden, lineMap_planarPt, planarPt_inj]
    constructor
    · field_simp [hpos.ne']
      ring
    · ring
  have hBAD : ∠ B A D = Real.pi / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      inner_vsub_planarPt]
    ring
  have hAB : A ≠ B := by
    rw [ne_eq, planarPt_inj]
    rintro ⟨h0, -⟩
    norm_num at h0
  have hAD : A ≠ D := by
    rw [ne_eq, planarPt_inj]
    rintro ⟨-, h1⟩
    linarith
  have hBC : dist B C₀ = 1 := by
    rw [dist_planarPt_eq]
    norm_num
  have hACB : ∠ A C₀ B = Real.pi / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      inner_vsub_planarPt]
    ring
  have hAC₀_dist : dist A C₀ = Real.tan α := by
    rw [dist_planarPt_eq]
    have hsq : (1 - 1) ^ 2 + (Real.tan α - 0) ^ 2 = Real.tan α ^ 2 := by ring
    rw [hsq, Real.sqrt_sq htan_pos.le]
  have hBC_ne : B ≠ C₀ := by
    rw [ne_eq, planarPt_inj]
    rintro ⟨h0, -⟩
    norm_num at h0
  have hABC : ∠ A B C₀ = α := by
    rw [EuclideanGeometry.angle_comm, angle_eq_arctan_of_angle_eq_pi_div_two hACB hBC_ne,
      hAC₀_dist, hBC, div_one]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) hα₁
  have hSbtw : Sbtw ℝ B C₀ D := by
    have hC_eq : C₀ = AffineMap.lineMap B D (1 / (1 + Real.tan α ^ 2)) := by
      rw [lineMap_planarPt, planarPt_inj]
      constructor
      · field_simp [hpos.ne']
        ring
      · ring
    rw [hC_eq]
    refine sbtw_lineMap_iff.mpr ⟨hBD_ne, div_pos one_pos hpos, (div_lt_one hpos).mpr ?_⟩
    nlinarith [sq_pos_of_pos htan_pos]
  refine ⟨A, B, D, ?_⟩
  dsimp only
  rw [hfoot]
  exact ⟨hBAD, hAB, hAD, hBC, hABC, hSbtw⟩

/-- Pure trigonometric identity `1 / Real.cos α ^ 2 = 1 + Real.tan α ^ 2` for `0 < α < π / 2`,
derived geometrically from Fig. 6 without `Real.sin_sq_add_cos_sq` or `Real.one_add_tan_sq`. -/
theorem inv_cos_sq_eq_one_add_tan_sq_of_mem_Ioo {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    1 / Real.cos α ^ 2 = 1 + Real.tan α ^ 2 := by
  obtain ⟨A, B, D, hBAD, hAB, hAD, hBC, hABC, _⟩ := exists_fig6_configuration hα₀ hα₁
  exact (inv_cos_sq_eq_one_add_tan_sq_from_fig6 hBAD hAB hAD hBC hABC).2.2.2.2.2.2.2.2.2.2.2

end Footnote2SecantIdentity

section AppendixAdditionFormulas

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private theorem fig4_geometry {A B D : P} {α β : ℝ}
    (hnc : ¬Collinear ℝ ({A, B, D} : Set P))
    (hBAD : ∠ B A D < Real.pi / 2) (hADB : ∠ A D B < Real.pi / 2)
    (hBC : dist B (lineAltitudeFoot A B D) = 1)
    (hα : ∠ A B (lineAltitudeFoot A B D) = α)
    (hβ : ∠ D B (lineAltitudeFoot A B D) = β) :
    let C : P := lineAltitudeFoot A B D
    Sbtw ℝ A C D ∧ ∠ A C B = Real.pi / 2 ∧ ∠ B C D = Real.pi / 2 ∧
      0 < α ∧ α < Real.pi / 2 ∧ 0 < β ∧ β < Real.pi / 2 ∧
      ∠ A B D = α + β ∧ ∠ B A D = Real.pi / 2 - α ∧ ∠ A D B = Real.pi / 2 - β ∧
      dist A C = Real.tan α ∧ dist C D = Real.tan β ∧ dist A D = Real.tan α + Real.tan β ∧
      dist A B = 1 / Real.cos α ∧ dist B D = 1 / Real.cos β := by
  let C : P := lineAltitudeFoot A B D
  obtain ⟨hSbtw, hACB, hBCD, hAC_ne, hCD_ne, hBC_ne, _, _, hBAC_eq, hBDC_eq, hAD_sum⟩ :=
    sbtw_orthogonalProjection_of_acute hnc hBAD hADB
  change Sbtw ℝ A C D at hSbtw
  change ∠ A C B = Real.pi / 2 at hACB
  change ∠ B C D = Real.pi / 2 at hBCD
  change A ≠ C at hAC_ne
  change C ≠ D at hCD_ne
  change B ≠ C at hBC_ne
  change ∠ B A C = ∠ B A D at hBAC_eq
  change ∠ B D C = ∠ A D B at hBDC_eq
  change dist A C + dist C D = dist A D at hAD_sum
  obtain ⟨_, _, hα_pos, hα_lt⟩ := angle_pos_and_lt_pi_div_two_of_right hACB hAC_ne hBC_ne
  rw [hα] at hα_pos hα_lt
  have hDCB : ∠ D C B = Real.pi / 2 := by
    rw [EuclideanGeometry.angle_comm]
    exact hBCD
  obtain ⟨_, _, hβ_pos, hβ_lt⟩ := angle_pos_and_lt_pi_div_two_of_right hDCB hCD_ne.symm hBC_ne
  rw [hβ] at hβ_pos hβ_lt
  have hABD : ∠ A B D = α + β := by
    have hsum := angle_add_angle_eq_of_sbtw (p := B) hSbtw
    rw [hα, EuclideanGeometry.angle_comm C B D, hβ] at hsum
    exact hsum.symm
  have hBAD_eq : ∠ B A D = Real.pi / 2 - α := by
    have hsum := angle_add_angle_eq_pi_div_two_of_right hACB hAC_ne hBC_ne
    rw [hBAC_eq, hα] at hsum
    linarith
  have hADB_eq : ∠ A D B = Real.pi / 2 - β := by
    have hsum := angle_add_angle_eq_pi_div_two_of_right hDCB hCD_ne.symm hBC_ne
    rw [hBDC_eq, hβ] at hsum
    linarith
  have hAC_dist : dist A C = Real.tan α := by
    have htan := tan_angle_of_angle_eq_pi_div_two hACB
    rw [EuclideanGeometry.angle_comm C B A, hα, hBC, div_one] at htan
    exact htan.symm
  have hCD_dist : dist C D = Real.tan β := by
    have htan := tan_angle_of_angle_eq_pi_div_two hDCB
    rw [EuclideanGeometry.angle_comm C B D, hβ, hBC, div_one, dist_comm D C] at htan
    exact htan.symm
  have hAD_dist : dist A D = Real.tan α + Real.tan β := by
    rw [← hAD_sum, hAC_dist, hCD_dist]
  have hAB_dist : dist A B = 1 / Real.cos α := by
    have hdiv := dist_div_cos_angle_of_angle_eq_pi_div_two hACB (Or.inr hBC_ne)
    rw [EuclideanGeometry.angle_comm C B A, hα, hBC] at hdiv
    exact hdiv.symm
  have hBD_dist : dist B D = 1 / Real.cos β := by
    have hdiv := dist_div_cos_angle_of_angle_eq_pi_div_two hDCB (Or.inr hBC_ne)
    rw [EuclideanGeometry.angle_comm C B D, hβ, hBC, dist_comm D B] at hdiv
    exact hdiv.symm
  exact ⟨hSbtw, hACB, hBCD, hα_pos, hα_lt, hβ_pos, hβ_lt, hABD, hBAD_eq, hADB_eq,
    hAC_dist, hCD_dist, hAD_dist, hAB_dist, hBD_dist⟩

/-- Existence of the Fig. 4 configuration in `EuclideanSpace ℝ (Fin 2)` for any
`0 < α < π / 2` and `0 < β < π / 2`. -/
theorem exists_fig4_configuration {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    ∃ A B D : EuclideanSpace ℝ (Fin 2),
      let C : EuclideanSpace ℝ (Fin 2) := lineAltitudeFoot A B D
      ¬Collinear ℝ ({A, B, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ∠ B A D < Real.pi / 2 ∧ ∠ A D B < Real.pi / 2 ∧
        Sbtw ℝ A C D ∧ dist B C = 1 ∧ ∠ A C B = Real.pi / 2 ∧ ∠ B C D = Real.pi / 2 ∧
        ∠ A B C = α ∧ ∠ D B C = β ∧ ∠ A B D = α + β ∧
        ∠ B A D = Real.pi / 2 - α ∧ ∠ A D B = Real.pi / 2 - β ∧
        dist A C = Real.tan α ∧ dist C D = Real.tan β ∧ dist A D = Real.tan α + Real.tan β ∧
        dist A B = 1 / Real.cos α ∧ dist B D = 1 / Real.cos β := by
  have htanα : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα₀ hα₁
  have htanβ : 0 < Real.tan β := Real.tan_pos_of_pos_of_lt_pi_div_two hβ₀ hβ₁
  let C₀ : EuclideanSpace ℝ (Fin 2) := planarPt 0 0
  let B : EuclideanSpace ℝ (Fin 2) := planarPt 0 1
  let A : EuclideanSpace ℝ (Fin 2) := planarPt (-Real.tan α) 0
  let D : EuclideanSpace ℝ (Fin 2) := planarPt (Real.tan β) 0
  have hAD_ne : A ≠ D := by
    rw [ne_eq, planarPt_inj]
    rintro ⟨h0, -⟩
    linarith
  have hsum_pos : 0 < Real.tan α + Real.tan β := by positivity
  have hfoot : lineAltitudeFoot A B D = C₀ := by
    rw [lineAltitudeFoot_eq_lineMap hAD_ne]
    have hnum : ⟪B -ᵥ A, D -ᵥ A⟫ = Real.tan α * (Real.tan α + Real.tan β) := by
      rw [inner_vsub_planarPt]
      ring
    have hden : ‖D -ᵥ A‖ ^ 2 = (Real.tan α + Real.tan β) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_vsub_planarPt]
      ring
    rw [hnum, hden, lineMap_planarPt]
    dsimp only [C₀]
    rw [planarPt_inj]
    constructor
    · field_simp [hsum_pos.ne']
      ring
    · ring
  have hSbtw₀ : Sbtw ℝ A C₀ D := by
    have hC_eq : C₀ = AffineMap.lineMap A D (Real.tan α / (Real.tan α + Real.tan β)) := by
      rw [lineMap_planarPt]
      dsimp only [C₀]
      rw [planarPt_inj]
      constructor
      · field_simp [hsum_pos.ne']
        ring
      · ring
    rw [hC_eq]
    exact sbtw_lineMap_iff.mpr
      ⟨hAD_ne, div_pos htanα hsum_pos, (div_lt_one hsum_pos).mpr (by linarith)⟩
  have hACB : ∠ A C₀ B = Real.pi / 2 := angle_planarPt_axes (-Real.tan α) 1
  have hDCB : ∠ D C₀ B = Real.pi / 2 := angle_planarPt_axes (Real.tan β) 1
  have hAC₀_ne : A ≠ C₀ := hSbtw₀.left_ne
  have hDC₀_ne : D ≠ C₀ := hSbtw₀.ne_right.symm
  have hBC₀_ne : B ≠ C₀ := by
    rw [ne_eq, planarPt_inj]
    rintro ⟨-, h1⟩
    norm_num at h1
  have hBC : dist B C₀ = 1 := by
    rw [dist_planarPt_eq]
    norm_num
  have hAC₀_dist : dist A C₀ = Real.tan α := by
    rw [dist_planarPt_eq]
    have hsq : (-Real.tan α - 0) ^ 2 + (0 - 0) ^ 2 = Real.tan α ^ 2 := by ring
    rw [hsq, Real.sqrt_sq htanα.le]
  have hDC₀_dist : dist D C₀ = Real.tan β := by
    rw [dist_planarPt_eq]
    have hsq : (Real.tan β - 0) ^ 2 + (0 - 0) ^ 2 = Real.tan β ^ 2 := by ring
    rw [hsq, Real.sqrt_sq htanβ.le]
  have hα_eq : ∠ A B C₀ = α := by
    rw [EuclideanGeometry.angle_comm, angle_eq_arctan_of_angle_eq_pi_div_two hACB hBC₀_ne,
      hAC₀_dist, hBC, div_one]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) hα₁
  have hβ_eq : ∠ D B C₀ = β := by
    rw [EuclideanGeometry.angle_comm, angle_eq_arctan_of_angle_eq_pi_div_two hDCB hBC₀_ne,
      hDC₀_dist, hBC, div_one]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) hβ₁
  have hBAD_lt : ∠ B A D < Real.pi / 2 := by
    rw [← hSbtw₀.angle_eq_right B]
    have hsum := angle_add_angle_eq_pi_div_two_of_right hACB hAC₀_ne hBC₀_ne
    rw [hα_eq] at hsum
    linarith
  have hADB_lt : ∠ A D B < Real.pi / 2 := by
    rw [EuclideanGeometry.angle_comm, ← hSbtw₀.symm.angle_eq_right B]
    have hsum := angle_add_angle_eq_pi_div_two_of_right hDCB hDC₀_ne hBC₀_ne
    rw [hβ_eq] at hsum
    linarith
  have hnc : ¬Collinear ℝ ({A, B, D} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have harea : stdPlaneOrientation.areaForm (B -ᵥ A) (D -ᵥ A) ≠ 0 := by
      simp only [stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply,
        planarPt_apply_zero, planarPt_apply_one, A, B, D]
      linarith
    exact affineIndependent_iff_not_collinear_set.mp
      ((stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent A B D).mp harea)
  have hBC_f : dist B (lineAltitudeFoot A B D) = 1 := by rw [hfoot]; exact hBC
  have hα_f : ∠ A B (lineAltitudeFoot A B D) = α := by rw [hfoot]; exact hα_eq
  have hβ_f : ∠ D B (lineAltitudeFoot A B D) = β := by rw [hfoot]; exact hβ_eq
  obtain ⟨_, _, _, _, _, _, _, hABD, hBAD_eq, hADB_eq, hAC_d, hCD_d, hAD_d, hAB_d, hBD_d⟩ :=
    fig4_geometry hnc hBAD_lt hADB_lt hBC_f hα_f hβ_f
  refine ⟨A, B, D, ?_⟩
  dsimp only
  rw [hfoot] at hAC_d hCD_d ⊢
  exact ⟨hnc, hBAD_lt, hADB_lt, hSbtw₀, hBC, hACB,
    by rw [EuclideanGeometry.angle_comm]; exact hDCB,
    hα_eq, hβ_eq, hABD, hBAD_eq, hADB_eq, hAC_d, hCD_d, hAD_d, hAB_d, hBD_d⟩

/-- Geometric proof of the sine addition formula `Real.sin (α + β) = ...` from Fig. 4
(Appendix Part 1) via the law of sines in triangle `ABD`. -/
theorem sin_add_from_fig4 {A B D : P} {α β : ℝ}
    (hnc : ¬Collinear ℝ ({A, B, D} : Set P))
    (hBAD : ∠ B A D < Real.pi / 2) (hADB : ∠ A D B < Real.pi / 2)
    (hBC : dist B (lineAltitudeFoot A B D) = 1)
    (hα : ∠ A B (lineAltitudeFoot A B D) = α)
    (hβ : ∠ D B (lineAltitudeFoot A B D) = β) :
    0 < α ∧ α < Real.pi / 2 ∧ 0 < β ∧ β < Real.pi / 2 ∧
      ∠ A B D = α + β ∧
      dist A D = Real.tan α + Real.tan β ∧
      dist A B = 1 / Real.cos α ∧
      dist B D = 1 / Real.cos β ∧
      dist A D / Real.sin (α + β) = dist A B / Real.sin (Real.pi / 2 - β) ∧
      dist A B / Real.sin (Real.pi / 2 - β) = dist B D / Real.sin (Real.pi / 2 - α) ∧
      Real.sin (α + β) = Real.sin α * Real.cos β + Real.cos α * Real.sin β := by
  obtain ⟨_, _, _, hα₀, hα₁, hβ₀, hβ₁, hABD, hBAD_eq, hADB_eq, _, _, hAD_d, hAB_d, hBD_d⟩ :=
    fig4_geometry hnc hBAD hADB hBC hα hβ
  have hcosα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₁⟩
  have hcosβ : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ₁⟩
  have hsin_pos : 0 < Real.sin (α + β) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hlaw1 := sin_angle_mul_dist_eq_sin_angle_mul_dist A B D
  rw [hABD, EuclideanGeometry.angle_comm D A B, hBAD_eq, dist_comm D A] at hlaw1
  have hlaw3 := sin_angle_mul_dist_eq_sin_angle_mul_dist A D B
  rw [hADB_eq, hBAD_eq, dist_comm D B, dist_comm B A] at hlaw3
  have hprop1 : dist A D / Real.sin (α + β) = dist A B / Real.sin (Real.pi / 2 - β) := by
    have hs1 : Real.sin (Real.pi / 2 - α) = Real.cos α := Real.sin_pi_div_two_sub α
    have hs2 : Real.sin (Real.pi / 2 - β) = Real.cos β := Real.sin_pi_div_two_sub β
    have hmul : Real.sin (α + β) * dist A B = Real.sin (Real.pi / 2 - β) * dist A D := by
      have h12 : Real.sin (Real.pi / 2 - β) * Real.sin (α + β) * dist B D =
          Real.sin (Real.pi / 2 - α) * Real.sin (α + β) * dist A B := by
        linear_combination Real.sin (α + β) * hlaw3
      have h13 : Real.sin (Real.pi / 2 - β) * Real.sin (α + β) * dist B D =
          Real.sin (Real.pi / 2 - β) * Real.sin (Real.pi / 2 - α) * dist A D := by
        linear_combination Real.sin (Real.pi / 2 - β) * hlaw1
      have hcos_ne : Real.sin (Real.pi / 2 - α) ≠ 0 := by rw [hs1]; exact hcosα.ne'
      exact mul_left_cancel₀ hcos_ne (by linarith)
    have hs2_ne : Real.sin (Real.pi / 2 - β) ≠ 0 := by rw [hs2]; exact hcosβ.ne'
    rw [div_eq_div_iff hsin_pos.ne' hs2_ne]
    linarith
  have hprop2 :
      dist A B / Real.sin (Real.pi / 2 - β) = dist B D / Real.sin (Real.pi / 2 - α) := by
    have hs1 : Real.sin (Real.pi / 2 - α) = Real.cos α := Real.sin_pi_div_two_sub α
    have hs2 : Real.sin (Real.pi / 2 - β) = Real.cos β := Real.sin_pi_div_two_sub β
    rw [div_eq_div_iff (by rw [hs2]; exact hcosβ.ne') (by rw [hs1]; exact hcosα.ne')]
    linarith [hlaw3]
  have hsin_add : Real.sin (α + β) = Real.sin α * Real.cos β + Real.cos α * Real.sin β := by
    have hsin_pi : Real.sin (Real.pi / 2 - α) = Real.cos α := Real.sin_pi_div_two_sub α
    rw [hBD_d, hAD_d, hsin_pi] at hlaw1
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at hlaw1
    field_simp [hcosα.ne', hcosβ.ne'] at hlaw1 ⊢
    linarith
  exact ⟨hα₀, hα₁, hβ₀, hβ₁, hABD, hAD_d, hAB_d, hBD_d, hprop1, hprop2, hsin_add⟩

/-- Geometric proof of the cosine addition formula `Real.cos (α + β) = ...` from Fig. 4
(Appendix Part 1) via the law of cosines in triangle `ABD` and `inv_cos_sq_eq_one_add_tan_sq`. -/
theorem cos_add_from_fig4 {A B D : P} {α β : ℝ}
    (hnc : ¬Collinear ℝ ({A, B, D} : Set P))
    (hBAD : ∠ B A D < Real.pi / 2) (hADB : ∠ A D B < Real.pi / 2)
    (hBC : dist B (lineAltitudeFoot A B D) = 1)
    (hα : ∠ A B (lineAltitudeFoot A B D) = α)
    (hβ : ∠ D B (lineAltitudeFoot A B D) = β) :
    Real.cos (α + β) = (dist A B ^ 2 + dist B D ^ 2 - dist A D ^ 2) / (2 * dist A B * dist B D) ∧
      Real.cos (α + β) =
        (Real.cos α * Real.cos β / 2) *
          (1 / Real.cos α ^ 2 + 1 / Real.cos β ^ 2 - (Real.tan α + Real.tan β) ^ 2) ∧
      Real.cos (α + β) = Real.cos α * Real.cos β - Real.sin α * Real.sin β := by
  obtain ⟨_, _, _, hα₀, hα₁, hβ₀, hβ₁, hABD, _, _, _, _, hAD_d, hAB_d, hBD_d⟩ :=
    fig4_geometry hnc hBAD hADB hBC hα hβ
  have hcosα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₁⟩
  have hcosβ : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ₁⟩
  have hAB_pos : 0 < dist A B := by rw [hAB_d]; positivity
  have hBD_pos : 0 < dist B D := by rw [hBD_d]; positivity
  have hloc := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle A B D
  rw [hABD, dist_comm D B] at hloc
  have hden_ne : 2 * dist A B * dist B D ≠ 0 := by positivity
  have hstep1 : Real.cos (α + β) =
      (dist A B ^ 2 + dist B D ^ 2 - dist A D ^ 2) / (2 * dist A B * dist B D) := by
    rw [eq_div_iff hden_ne]
    nlinarith
  have hstep2 : Real.cos (α + β) = (Real.cos α * Real.cos β / 2) *
      (1 / Real.cos α ^ 2 + 1 / Real.cos β ^ 2 - (Real.tan α + Real.tan β) ^ 2) := by
    rw [hstep1, hAB_d, hBD_d, hAD_d]
    field_simp [hcosα.ne', hcosβ.ne']
  have hsecα : 1 / Real.cos α ^ 2 = 1 + Real.tan α ^ 2 :=
    inv_cos_sq_eq_one_add_tan_sq_of_mem_Ioo hα₀ hα₁
  have hsecβ : 1 / Real.cos β ^ 2 = 1 + Real.tan β ^ 2 :=
    inv_cos_sq_eq_one_add_tan_sq_of_mem_Ioo hβ₀ hβ₁
  have hstep3 : Real.cos (α + β) = Real.cos α * Real.cos β - Real.sin α * Real.sin β := by
    rw [hstep2, hsecα, hsecβ, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hcosα.ne', hcosβ.ne']
    ring
  exact ⟨hstep1, hstep2, hstep3⟩

/-- Angle-addition formula for sine on `(0, π / 2)` proved geometrically via Fig. 4. -/
theorem sin_add_of_mem_Ioo {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    Real.sin (α + β) = Real.sin α * Real.cos β + Real.cos α * Real.sin β := by
  obtain ⟨A, B, D, hnc, hBAD, hADB, _, hBC, _, _, hα, hβ, _⟩ :=
    exists_fig4_configuration hα₀ hα₁ hβ₀ hβ₁
  exact (sin_add_from_fig4 hnc hBAD hADB hBC hα hβ).2.2.2.2.2.2.2.2.2.2

/-- Angle-addition formula for cosine on `(0, π / 2)` proved geometrically via Fig. 4. -/
theorem cos_add_of_mem_Ioo {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    Real.cos (α + β) = Real.cos α * Real.cos β - Real.sin α * Real.sin β := by
  obtain ⟨A, B, D, hnc, hBAD, hADB, _, hBC, _, _, hα, hβ, _⟩ :=
    exists_fig4_configuration hα₀ hα₁ hβ₀ hβ₁
  exact (cos_add_from_fig4 hnc hBAD hADB hBC hα hβ).2.2

end AppendixAdditionFormulas

section AppendixSubtractionFormulas

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private theorem fig5_geometry {A B C D : P} {α β : ℝ}
    (hACB : ∠ A C B = Real.pi / 2) (hBC : dist B C = 1) (hα : ∠ A B C = α)
    (hD : Wbtw ℝ A D C) (hβ₀ : 0 < β) (hβα : β < α) (hβ : ∠ D B C = β) :
    Sbtw ℝ A D C ∧ α < Real.pi / 2 ∧ ¬Collinear ℝ ({A, B, D} : Set P) ∧
      ∠ D C B = Real.pi / 2 ∧ ∠ A B D = α - β ∧
      dist A B = 1 / Real.cos α ∧ dist B D = 1 / Real.cos β ∧
      dist A C = Real.tan α ∧ dist C D = Real.tan β ∧ dist A D = Real.tan α - Real.tan β ∧
      ∠ B A D = Real.pi / 2 - α ∧ ∠ B D A = Real.pi / 2 + β := by
  have hBC_ne : B ≠ C := by
    intro h
    rw [h, dist_self] at hBC
    norm_num at hBC
  have hAC_ne : A ≠ C := by
    intro h
    rw [h, EuclideanGeometry.angle,
      InnerProductGeometry.angle_self (vsub_ne_zero.mpr hBC_ne.symm)] at hα
    linarith
  have hDC_ne : D ≠ C := by
    intro h
    rw [h, EuclideanGeometry.angle,
      InnerProductGeometry.angle_self (vsub_ne_zero.mpr hBC_ne.symm)] at hβ
    linarith
  have hDA_ne : D ≠ A := by
    intro h
    rw [h, hα] at hβ
    linarith
  have hSbtw : Sbtw ℝ A D C := ⟨hD, hDA_ne, hDC_ne⟩
  obtain ⟨_, _, _, hα_lt⟩ := angle_pos_and_lt_pi_div_two_of_right hACB hAC_ne hBC_ne
  rw [hα] at hα_lt
  have hDCB : ∠ D C B = Real.pi / 2 := by
    rw [EuclideanGeometry.angle_comm, hSbtw.symm.angle_eq_right B, EuclideanGeometry.angle_comm]
    exact hACB
  have hABD : ∠ A B D = α - β := by
    have hsum := angle_add_angle_eq_of_sbtw (p := B) hSbtw
    rw [hβ, hα] at hsum
    linarith
  have hAB_dist : dist A B = 1 / Real.cos α := by
    have hdiv := dist_div_cos_angle_of_angle_eq_pi_div_two hACB (Or.inr hBC_ne)
    rw [EuclideanGeometry.angle_comm C B A, hα, hBC] at hdiv
    exact hdiv.symm
  have hBD_dist : dist B D = 1 / Real.cos β := by
    have hdiv := dist_div_cos_angle_of_angle_eq_pi_div_two hDCB (Or.inr hBC_ne)
    rw [EuclideanGeometry.angle_comm C B D, hβ, hBC, dist_comm D B] at hdiv
    exact hdiv.symm
  have hAC_dist : dist A C = Real.tan α := by
    have htan := tan_angle_of_angle_eq_pi_div_two hACB
    rw [EuclideanGeometry.angle_comm C B A, hα, hBC, div_one] at htan
    exact htan.symm
  have hCD_dist : dist C D = Real.tan β := by
    have htan := tan_angle_of_angle_eq_pi_div_two hDCB
    rw [EuclideanGeometry.angle_comm C B D, hβ, hBC, div_one, dist_comm D C] at htan
    exact htan.symm
  have hAD_dist : dist A D = Real.tan α - Real.tan β := by
    have hpi := dist_eq_add_dist_of_angle_eq_pi hSbtw.angle₁₂₃_eq_pi
    rw [hAC_dist, hCD_dist] at hpi
    linarith
  have hBAD : ∠ B A D = Real.pi / 2 - α := by
    rw [hSbtw.angle_eq_right B]
    have hsum := angle_add_angle_eq_pi_div_two_of_right hACB hAC_ne hBC_ne
    rw [hα] at hsum
    linarith
  have hBDA : ∠ B D A = Real.pi / 2 + β := by
    have hpi : ∠ A D C = Real.pi := hSbtw.angle₁₂₃_eq_pi
    have hadd := InnerProductGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (B -ᵥ D) hpi
    change ∠ A D B + ∠ C D B = Real.pi at hadd
    have hsum := angle_add_angle_eq_pi_div_two_of_right hDCB hDC_ne hBC_ne
    rw [hβ] at hsum
    rw [EuclideanGeometry.angle_comm A D B, EuclideanGeometry.angle_comm C D B] at hadd
    linarith
  have hnc : ¬Collinear ℝ ({A, B, D} : Set P) := by
    have hnc_ABC := not_collinear_of_angle_eq_pi_div_two hACB hAC_ne hBC_ne
    have hnc_DBC := not_collinear_of_angle_eq_pi_div_two hDCB hDC_ne hBC_ne
    have hAB_ne : A ≠ B := ne₁₂_of_not_collinear hnc_ABC
    have hDB_ne : D ≠ B := ne₁₂_of_not_collinear hnc_DBC
    intro hcol
    rw [collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi] at hcol
    rcases hcol with h | h | h | h
    · exact hAB_ne h
    · exact hDB_ne h
    · linarith
    · linarith [Real.pi_pos]
  exact ⟨hSbtw, hα_lt, hnc, hDCB, hABD, hAB_dist, hBD_dist, hAC_dist, hCD_dist, hAD_dist,
    hBAD, hBDA⟩

/-- Existence of the Fig. 5 configuration in `EuclideanSpace ℝ (Fin 2)` for any
`0 < β < α < π / 2`. -/
theorem exists_fig5_configuration {α β : ℝ}
    (hβ₀ : 0 < β) (hβα : β < α) (hα₁ : α < Real.pi / 2) :
    ∃ A B C D : EuclideanSpace ℝ (Fin 2),
      ∠ A C B = Real.pi / 2 ∧ dist B C = 1 ∧ ∠ A B C = α ∧ Sbtw ℝ A D C ∧ ∠ D B C = β ∧
        ∠ A B D = α - β ∧ dist A B = 1 / Real.cos α ∧ dist B D = 1 / Real.cos β ∧
        dist A C = Real.tan α ∧ dist C D = Real.tan β ∧ dist A D = Real.tan α - Real.tan β ∧
        ∠ B A D = Real.pi / 2 - α ∧ ∠ B D A = Real.pi / 2 + β := by
  have hα₀ : 0 < α := lt_trans hβ₀ hβα
  have hβ₁ : β < Real.pi / 2 := lt_trans hβα hα₁
  have htanβ : 0 < Real.tan β := Real.tan_pos_of_pos_of_lt_pi_div_two hβ₀ hβ₁
  have htanα : Real.tan β < Real.tan α :=
    Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hβ₁⟩
      ⟨by linarith [Real.pi_pos], hα₁⟩ hβα
  let C : EuclideanSpace ℝ (Fin 2) := planarPt 0 0
  let B : EuclideanSpace ℝ (Fin 2) := planarPt 0 1
  let A : EuclideanSpace ℝ (Fin 2) := planarPt (-Real.tan α) 0
  let D : EuclideanSpace ℝ (Fin 2) := planarPt (-Real.tan β) 0
  have hACB : ∠ A C B = Real.pi / 2 := angle_planarPt_axes (-Real.tan α) 1
  have hDCB : ∠ D C B = Real.pi / 2 := angle_planarPt_axes (-Real.tan β) 1
  have hBC : dist B C = 1 := by
    rw [dist_planarPt_eq]
    norm_num
  have hBC_ne : B ≠ C := by
    rw [ne_eq, planarPt_inj]
    rintro ⟨-, h1⟩
    norm_num at h1
  have hAC_dist : dist A C = Real.tan α := by
    rw [dist_planarPt_eq]
    have hsq : (-Real.tan α - 0) ^ 2 + (0 - 0) ^ 2 = Real.tan α ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by linarith)]
  have hDC_dist : dist D C = Real.tan β := by
    rw [dist_planarPt_eq]
    have hsq : (-Real.tan β - 0) ^ 2 + (0 - 0) ^ 2 = Real.tan β ^ 2 := by ring
    rw [hsq, Real.sqrt_sq htanβ.le]
  have hα_eq : ∠ A B C = α := by
    rw [EuclideanGeometry.angle_comm, angle_eq_arctan_of_angle_eq_pi_div_two hACB hBC_ne,
      hAC_dist, hBC, div_one]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) hα₁
  have hβ_eq : ∠ D B C = β := by
    rw [EuclideanGeometry.angle_comm, angle_eq_arctan_of_angle_eq_pi_div_two hDCB hBC_ne,
      hDC_dist, hBC, div_one]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) hβ₁
  have hAC_ne : A ≠ C := by
    rw [ne_eq, planarPt_inj]
    rintro ⟨h0, -⟩
    linarith
  have htanα_pos : 0 < Real.tan α := by linarith
  have hSbtw : Sbtw ℝ A D C := by
    have hD_eq : D = AffineMap.lineMap A C ((Real.tan α - Real.tan β) / Real.tan α) := by
      rw [lineMap_planarPt]
      dsimp only [D]
      rw [planarPt_inj]
      constructor
      · field_simp [htanα_pos.ne']
        ring
      · ring
    rw [hD_eq]
    exact sbtw_lineMap_iff.mpr
      ⟨hAC_ne, div_pos (by linarith) htanα_pos, (div_lt_one htanα_pos).mpr (by linarith)⟩
  obtain ⟨_, _, _, _, hABD, hAB_d, hBD_d, hAC_d, hCD_d, hAD_d, hBAD, hBDA⟩ :=
    fig5_geometry hACB hBC hα_eq hSbtw.wbtw hβ₀ hβα hβ_eq
  exact ⟨A, B, C, D, hACB, hBC, hα_eq, hSbtw, hβ_eq, hABD, hAB_d, hBD_d, hAC_d, hCD_d, hAD_d,
    hBAD, hBDA⟩

/-- Geometric proof of the sine subtraction formula `Real.sin (α - β) = ...` from Fig. 5
(Appendix Part 2) via the law of sines in triangle `ABD`. -/
theorem sin_sub_from_fig5 {A B C D : P} {α β : ℝ}
    (hACB : ∠ A C B = Real.pi / 2) (hBC : dist B C = 1) (hα : ∠ A B C = α)
    (hD : Wbtw ℝ A D C) (hβ₀ : 0 < β) (hβα : β < α) (hβ : ∠ D B C = β) :
    Sbtw ℝ A D C ∧ α < Real.pi / 2 ∧
      ∠ A B D = α - β ∧
      dist A B = 1 / Real.cos α ∧ dist B D = 1 / Real.cos β ∧
      dist A C = Real.tan α ∧ dist C D = Real.tan β ∧ dist A D = Real.tan α - Real.tan β ∧
      ∠ B A D = Real.pi / 2 - α ∧ ∠ B D A = Real.pi / 2 + β ∧
      dist A D / Real.sin (α - β) = dist B D / Real.sin (Real.pi / 2 - α) ∧
      dist B D / Real.sin (Real.pi / 2 - α) = dist A B / Real.sin (Real.pi / 2 + β) ∧
      Real.sin (α - β) = Real.sin α * Real.cos β - Real.cos α * Real.sin β := by
  obtain ⟨hSbtw, hα₁, _, _, hABD, hAB_d, hBD_d, hAC_d, hCD_d, hAD_d, hBAD, hBDA⟩ :=
    fig5_geometry hACB hBC hα hD hβ₀ hβα hβ
  have hα₀ : 0 < α := lt_trans hβ₀ hβα
  have hβ₁ : β < Real.pi / 2 := lt_trans hβα hα₁
  have hcosα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₁⟩
  have hcosβ : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ₁⟩
  have hsin_sub_pos : 0 < Real.sin (α - β) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hs1 : Real.sin (Real.pi / 2 - α) = Real.cos α := Real.sin_pi_div_two_sub α
  have hs2 : Real.sin (Real.pi / 2 + β) = Real.cos β := by
    rw [add_comm, Real.sin_add_pi_div_two]
  have hlaw1 := sin_angle_mul_dist_eq_sin_angle_mul_dist A B D
  rw [hABD, EuclideanGeometry.angle_comm D A B, hBAD, dist_comm D A] at hlaw1
  have hlaw2 := sin_angle_mul_dist_eq_sin_angle_mul_dist A D B
  rw [EuclideanGeometry.angle_comm A D B, hBDA, hBAD, dist_comm D B, dist_comm B A] at hlaw2
  have hprop1 : dist A D / Real.sin (α - β) = dist B D / Real.sin (Real.pi / 2 - α) := by
    rw [div_eq_div_iff hsin_sub_pos.ne' (by rw [hs1]; exact hcosα.ne')]
    linarith
  have hprop2 :
      dist B D / Real.sin (Real.pi / 2 - α) = dist A B / Real.sin (Real.pi / 2 + β) := by
    rw [div_eq_div_iff (by rw [hs1]; exact hcosα.ne') (by rw [hs2]; exact hcosβ.ne')]
    linarith
  have hsin_sub : Real.sin (α - β) = Real.sin α * Real.cos β - Real.cos α * Real.sin β := by
    rw [hBD_d, hAD_d, hs1] at hlaw1
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at hlaw1
    field_simp [hcosα.ne', hcosβ.ne'] at hlaw1 ⊢
    linarith
  exact ⟨hSbtw, hα₁, hABD, hAB_d, hBD_d, hAC_d, hCD_d, hAD_d, hBAD, hBDA, hprop1, hprop2,
    hsin_sub⟩

/-- Geometric proof of the cosine subtraction formula `Real.cos (α - β) = ...` from Fig. 5
(Appendix Part 2) via the law of cosines in triangle `ABD` and `inv_cos_sq_eq_one_add_tan_sq`. -/
theorem cos_sub_from_fig5 {A B C D : P} {α β : ℝ}
    (hACB : ∠ A C B = Real.pi / 2) (hBC : dist B C = 1) (hα : ∠ A B C = α)
    (hD : Wbtw ℝ A D C) (hβ₀ : 0 < β) (hβα : β < α) (hβ : ∠ D B C = β) :
    Real.cos (α - β) = (dist A B ^ 2 + dist B D ^ 2 - dist A D ^ 2) / (2 * dist A B * dist B D) ∧
      Real.cos (α - β) =
        (Real.cos α * Real.cos β / 2) *
          (1 / Real.cos α ^ 2 + 1 / Real.cos β ^ 2 - (Real.tan α - Real.tan β) ^ 2) ∧
      Real.cos (α - β) = Real.cos α * Real.cos β + Real.sin α * Real.sin β := by
  obtain ⟨_, hα₁, _, _, hABD, hAB_d, hBD_d, _, _, hAD_d, _, _⟩ :=
    fig5_geometry hACB hBC hα hD hβ₀ hβα hβ
  have hα₀ : 0 < α := lt_trans hβ₀ hβα
  have hβ₁ : β < Real.pi / 2 := lt_trans hβα hα₁
  have hcosα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₁⟩
  have hcosβ : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ₁⟩
  have hAB_pos : 0 < dist A B := by rw [hAB_d]; positivity
  have hBD_pos : 0 < dist B D := by rw [hBD_d]; positivity
  have hloc := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle A B D
  rw [hABD, dist_comm D B] at hloc
  have hden_ne : 2 * dist A B * dist B D ≠ 0 := by positivity
  have hstep1 : Real.cos (α - β) =
      (dist A B ^ 2 + dist B D ^ 2 - dist A D ^ 2) / (2 * dist A B * dist B D) := by
    rw [eq_div_iff hden_ne]
    nlinarith
  have hstep2 : Real.cos (α - β) = (Real.cos α * Real.cos β / 2) *
      (1 / Real.cos α ^ 2 + 1 / Real.cos β ^ 2 - (Real.tan α - Real.tan β) ^ 2) := by
    rw [hstep1, hAB_d, hBD_d, hAD_d]
    field_simp [hcosα.ne', hcosβ.ne']
  have hsecα : 1 / Real.cos α ^ 2 = 1 + Real.tan α ^ 2 :=
    inv_cos_sq_eq_one_add_tan_sq_of_mem_Ioo hα₀ hα₁
  have hsecβ : 1 / Real.cos β ^ 2 = 1 + Real.tan β ^ 2 :=
    inv_cos_sq_eq_one_add_tan_sq_of_mem_Ioo hβ₀ hβ₁
  have hstep3 : Real.cos (α - β) = Real.cos α * Real.cos β + Real.sin α * Real.sin β := by
    rw [hstep2, hsecα, hsecβ, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hcosα.ne', hcosβ.ne']
    ring
  exact ⟨hstep1, hstep2, hstep3⟩

/-- Angle-subtraction formula for sine (`0 < β < α < π / 2`) proved geometrically via Fig. 5. -/
theorem sin_sub_of_mem_Ioo {α β : ℝ}
    (hβ₀ : 0 < β) (hβα : β < α) (hα₁ : α < Real.pi / 2) :
    Real.sin (α - β) = Real.sin α * Real.cos β - Real.cos α * Real.sin β := by
  obtain ⟨A, B, C, D, hACB, hBC, hα, hSbtw, hβ, _⟩ := exists_fig5_configuration hβ₀ hβα hα₁
  exact (sin_sub_from_fig5 hACB hBC hα hSbtw.wbtw hβ₀ hβα hβ).2.2.2.2.2.2.2.2.2.2.2.2

/-- Angle-subtraction formula for cosine (`0 < β < α < π / 2`) proved geometrically via Fig. 5. -/
theorem cos_sub_of_mem_Ioo {α β : ℝ}
    (hβ₀ : 0 < β) (hβα : β < α) (hα₁ : α < Real.pi / 2) :
    Real.cos (α - β) = Real.cos α * Real.cos β + Real.sin α * Real.sin β := by
  obtain ⟨A, B, C, D, hACB, hBC, hα, hSbtw, hβ, _⟩ := exists_fig5_configuration hβ₀ hβα hα₁
  exact (cos_sub_from_fig5 hACB hBC hα hSbtw.wbtw hβ₀ hβα hβ).2.2

end AppendixSubtractionFormulas

section Footnote3ZimbaProof

private lemma sOppSide_cone_decomp {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace P] [NormedAddTorsor E P] {A C B D : P}
    (hAC : A ≠ C) (hOpp : line[ℝ, A, C].SOppSide B D)
    (hBAC : ∠ B A C < Real.pi / 2) (hDAC : ∠ D A C < Real.pi / 2) :
    ∃ (lam₁ lam₂ mu : ℝ) (M : P),
      0 < lam₁ ∧ 0 < lam₂ ∧ 0 < mu ∧
      Sbtw ℝ B M D ∧
      M -ᵥ A = mu • (C -ᵥ A) ∧
      mu • (C -ᵥ A) = lam₁ • (B -ᵥ A) + lam₂ • (D -ᵥ A) := by
  obtain ⟨hB_not, hD_not, p₂, hp₂, hray⟩ :=
    (AffineSubspace.sOppSide_iff_exists_left (left_mem_affineSpan_pair ℝ A C)).mp hOpp
  have hBA : B ≠ A := fun h ↦ hB_not (h ▸ left_mem_affineSpan_pair ℝ A C)
  have hp₂D : p₂ ≠ D := fun h ↦ hD_not (h ▸ hp₂)
  have hBD : B ≠ D := by
    intro h
    rw [h] at hOpp
    exact AffineSubspace.not_sOppSide_self _ _ hOpp
  obtain ⟨c₁, c₂, hc₁, hc₂, hc_eq⟩ :=
    hray.exists_pos (vsub_ne_zero.mpr hBA) (vsub_ne_zero.mpr hp₂D)
  have hp₂_dir : p₂ -ᵥ A ∈ (line[ℝ, A, C]).direction :=
    AffineSubspace.vsub_mem_direction hp₂ (left_mem_affineSpan_pair ℝ A C)
  rw [direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton] at hp₂_dir
  obtain ⟨r, hr⟩ := hp₂_dir
  have hlin : c₁ • (B -ᵥ A) + c₂ • (D -ᵥ A) = (c₂ * r) • (C -ᵥ A) := by
    have hp₂D_eq : p₂ -ᵥ D = r • (C -ᵥ A) - (D -ᵥ A) := by
      rw [hr, vsub_sub_vsub_cancel_right]
    rw [hp₂D_eq, smul_sub] at hc_eq
    rw [hc_eq, sub_add_cancel, mul_smul]
  have hinner_B : 0 < ⟪B -ᵥ A, C -ᵥ A⟫ := by
    have hnot := (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle
      (x := B -ᵥ A) (y := C -ᵥ A)).not
    change ¬⟪B -ᵥ A, C -ᵥ A⟫ ≤ 0 ↔ ¬Real.pi / 2 ≤ ∠ B A C at hnot
    linarith [hnot.mpr (not_le_of_gt hBAC)]
  have hinner_D : 0 < ⟪D -ᵥ A, C -ᵥ A⟫ := by
    have hnot := (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle
      (x := D -ᵥ A) (y := C -ᵥ A)).not
    change ¬⟪D -ᵥ A, C -ᵥ A⟫ ≤ 0 ↔ ¬Real.pi / 2 ≤ ∠ D A C at hnot
    linarith [hnot.mpr (not_le_of_gt hDAC)]
  have hCA_norm : 0 < ‖C -ᵥ A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr hAC.symm))
  have hr_pos : 0 < r := by
    have hdot := congrArg (⟪·, C -ᵥ A⟫) hlin
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hdot
    have hlhs : 0 < c₁ * ⟪B -ᵥ A, C -ᵥ A⟫ + c₂ * ⟪D -ᵥ A, C -ᵥ A⟫ := by positivity
    by_contra! hr_le
    have hrhs : c₂ * r * ‖C -ᵥ A‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc₂.le hr_le) hCA_norm.le
    linarith
  have hsum : 0 < c₁ + c₂ := by linarith
  let lam₁ := c₁ / (c₁ + c₂)
  let lam₂ := c₂ / (c₁ + c₂)
  let mu := (c₂ * r) / (c₁ + c₂)
  let M := AffineMap.lineMap B D lam₂
  have hlam₁ : 0 < lam₁ := div_pos hc₁ hsum
  have hlam₂ : 0 < lam₂ := div_pos hc₂ hsum
  have hlam₂_lt : lam₂ < 1 := (div_lt_one hsum).mpr (by linarith)
  have hmu : 0 < mu := div_pos (mul_pos hc₂ hr_pos) hsum
  have hM_sbtw : Sbtw ℝ B M D := sbtw_lineMap_iff.mpr ⟨hBD, hlam₂, hlam₂_lt⟩
  have hM_comb : M -ᵥ A = lam₁ • (B -ᵥ A) + lam₂ • (D -ᵥ A) := by
    dsimp [M, lam₁, lam₂]
    have h1 : (1 : ℝ) - c₂ / (c₁ + c₂) = c₁ / (c₁ + c₂) := by
      field_simp [hsum.ne']
      ring
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right D B A]
    calc
      (c₂ / (c₁ + c₂)) • ((D -ᵥ A) - (B -ᵥ A)) + (B -ᵥ A)
        = (1 - c₂ / (c₁ + c₂)) • (B -ᵥ A) + (c₂ / (c₁ + c₂)) • (D -ᵥ A) := by
          rw [smul_sub, sub_smul, one_smul]
          abel
      _ = (c₁ / (c₁ + c₂)) • (B -ᵥ A) + (c₂ / (c₁ + c₂)) • (D -ᵥ A) := by rw [h1]
  have hcone : mu • (C -ᵥ A) = lam₁ • (B -ᵥ A) + lam₂ • (D -ᵥ A) := by
    dsimp [mu, lam₁, lam₂]
    have hinv := congrArg ((c₁ + c₂)⁻¹ • ·) hlin
    rw [smul_add, smul_smul, smul_smul, smul_smul] at hinv
    simpa only [div_eq_inv_mul] using hinv.symm
  exact ⟨lam₁, lam₂, mu, M, hlam₁, hlam₂, hmu, hM_sbtw, hM_comb.trans hcone.symm, hcone⟩

private lemma same_sign_abs_add {x y : ℝ} (h : 0 ≤ x * y) : |x + y| = |x| + |y| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hy : y ≤ 0 := by nlinarith
    rw [abs_of_nonpos (add_nonpos hx.le hy), abs_of_neg hx, abs_of_nonpos hy]
    ring
  · simp
  · have hy : 0 ≤ y := by nlinarith
    rw [abs_of_nonneg (add_nonneg hx.le hy), abs_of_pos hx, abs_of_nonneg hy]

/-- Existence of the Fig. 7 cyclic quadrilateral configuration in `EuclideanSpace ℝ (Fin 2)` for
any `0 < α < π / 2` and `0 < β < π / 2`, constructed explicitly without invoking
`Real.cos_sq_add_sin_sq` or `Real.sin_sq_add_cos_sq`. -/
theorem exists_fig7_configuration {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    ∃ A B C D : EuclideanSpace ℝ (Fin 2),
      let s : Sphere (EuclideanSpace ℝ (Fin 2)) := Sphere.ofDiameter A C
      s.radius = 1 / 2 ∧ dist A C = 1 ∧
        A ∈ s ∧ B ∈ s ∧ C ∈ s ∧ D ∈ s ∧
        Concyclic ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ∠ A B C = Real.pi / 2 ∧ ∠ A D C = Real.pi / 2 ∧
        line[ℝ, A, C].SOppSide B D ∧
        ∠ B A C = α ∧ ∠ D A C = β ∧
        dist A B = Real.cos α ∧ dist B C = Real.sin α ∧
        dist A D = Real.cos β ∧ dist C D = Real.sin β := by
  have htanα : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα₀ hα₁
  have htanβ : 0 < Real.tan β := Real.tan_pos_of_pos_of_lt_pi_div_two hβ₀ hβ₁
  let A : EuclideanSpace ℝ (Fin 2) := planarPt 0 0
  let C : EuclideanSpace ℝ (Fin 2) := planarPt 1 0
  let M : EuclideanSpace ℝ (Fin 2) := planarPt 1 (Real.tan α)
  let N : EuclideanSpace ℝ (Fin 2) := planarPt 1 (-Real.tan β)
  let B : EuclideanSpace ℝ (Fin 2) := lineAltitudeFoot A C M
  let D : EuclideanSpace ℝ (Fin 2) := lineAltitudeFoot A C N
  have hAC_dist : dist A C = 1 := by
    rw [dist_planarPt_eq]
    norm_num
  have hAC_ne : A ≠ C := by
    intro h
    rw [h, dist_self] at hAC_dist
    norm_num at hAC_dist
  have hAM_ne : A ≠ M := by
    rw [ne_eq, planarPt_inj]
    rintro ⟨h0, -⟩
    norm_num at h0
  have hAN_ne : A ≠ N := by
    rw [ne_eq, planarPt_inj]
    rintro ⟨h0, -⟩
    norm_num at h0
  let t : ℝ := 1 / (1 + Real.tan α ^ 2)
  let s₀ : ℝ := 1 / (1 + Real.tan β ^ 2)
  have ht_pos : 0 < t := div_pos one_pos (by positivity)
  have ht_lt : t < 1 := (div_lt_one (by positivity)).mpr (by nlinarith [sq_pos_of_pos htanα])
  have hs₀_pos : 0 < s₀ := div_pos one_pos (by positivity)
  have hs₀_lt : s₀ < 1 := (div_lt_one (by positivity)).mpr (by nlinarith [sq_pos_of_pos htanβ])
  have hB_eq : B = AffineMap.lineMap A M t := by
    dsimp only [B]
    rw [lineAltitudeFoot_eq_lineMap hAM_ne]
    have hnum : ⟪C -ᵥ A, M -ᵥ A⟫ = 1 := by
      rw [inner_vsub_planarPt]
      ring
    have hden : ‖M -ᵥ A‖ ^ 2 = 1 + Real.tan α ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_vsub_planarPt]
      ring
    rw [hnum, hden]
  have hD_eq : D = AffineMap.lineMap A N s₀ := by
    dsimp only [D]
    rw [lineAltitudeFoot_eq_lineMap hAN_ne]
    have hnum : ⟪C -ᵥ A, N -ᵥ A⟫ = 1 := by
      rw [inner_vsub_planarPt]
      ring
    have hden : ‖N -ᵥ A‖ ^ 2 = 1 + Real.tan β ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_vsub_planarPt]
      ring
    rw [hnum, hden]
  have hB_sbtw : Sbtw ℝ A B M := by
    rw [hB_eq]
    exact sbtw_lineMap_iff.mpr ⟨hAM_ne, ht_pos, ht_lt⟩
  have hD_sbtw : Sbtw ℝ A D N := by
    rw [hD_eq]
    exact sbtw_lineMap_iff.mpr ⟨hAN_ne, hs₀_pos, hs₀_lt⟩
  have hB_one : B 1 = t * Real.tan α := by
    rw [hB_eq]
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      planarPt_apply_one, A, M]
    ring
  have hD_one : D 1 = -(s₀ * Real.tan β) := by
    rw [hD_eq]
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      planarPt_apply_one, A, N]
    ring
  have hline_one : ∀ X ∈ line[ℝ, A, C], X 1 = 0 := by
    intro X hX
    have hdir : X -ᵥ A ∈ (line[ℝ, A, C]).direction :=
      AffineSubspace.vsub_mem_direction hX (left_mem_affineSpan_pair ℝ A C)
    rw [direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton] at hdir
    obtain ⟨r, hr⟩ := hdir
    have hX1 := congrArg (· 1) hr
    simp only [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply, planarPt_apply_one,
      A, C] at hX1
    linarith
  have hB_not : B ∉ line[ℝ, A, C] := fun h ↦ by
    have h0 := hline_one B h
    rw [hB_one] at h0
    nlinarith
  have hD_not : D ∉ line[ℝ, A, C] := fun h ↦ by
    have h0 := hline_one D h
    rw [hD_one] at h0
    nlinarith
  have hOpp : line[ℝ, A, C].SOppSide B D := by
    let p₁ := AffineMap.lineMap A C t
    let p₂ := AffineMap.lineMap A C s₀
    have hp₁ : p₁ ∈ line[ℝ, A, C] := AffineMap.lineMap_mem_affineSpan_pair t A C
    have hp₂ : p₂ ∈ line[ℝ, A, C] := AffineMap.lineMap_mem_affineSpan_pair s₀ A C
    have h1 : B -ᵥ p₁ = (t * Real.tan α) • planarPt 0 1 := by
      refine planarPt_ext ?_ ?_
      · simp [p₁, hB_eq, vsub_eq_sub, lineMap_planarPt, A, C, M]
      · simp [p₁, hB_eq, vsub_eq_sub, lineMap_planarPt, A, C, M]
    have h2 : D -ᵥ p₂ = (-(s₀ * Real.tan β)) • planarPt 0 1 := by
      refine planarPt_ext ?_ ?_
      · simp [p₂, hD_eq, vsub_eq_sub, lineMap_planarPt, A, C, N]
      · simp [p₂, hD_eq, vsub_eq_sub, lineMap_planarPt, A, C, N]
    have hneg : (t * Real.tan α) * -(s₀ * Real.tan β) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht_pos.le htanα.le)
        (neg_nonpos.mpr (mul_nonneg hs₀_pos.le htanβ.le))
    exact AffineSubspace.sOppSide_of_vsub_eq_smul hp₁ hp₂ h1 h2 hneg hB_not hD_not
  have hABC : ∠ A B C = Real.pi / 2 :=
    angle_lineAltitudeFoot_eq_pi_div_two A C M (left_mem_affineSpan_pair ℝ A M)
  have hADC : ∠ A D C = Real.pi / 2 :=
    angle_lineAltitudeFoot_eq_pi_div_two A C N (left_mem_affineSpan_pair ℝ A N)
  have hB_mem : B ∈ Sphere.ofDiameter A C :=
    Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter.mp hABC
  have hD_mem : D ∈ Sphere.ofDiameter A C :=
    Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter.mp hADC
  have hdiam := Sphere.isDiameter_ofDiameter A C
  have hrad : (Sphere.ofDiameter A C).radius = 1 / 2 := by
    rw [← hdiam.dist_left_right_div_two, hAC_dist]
  have hconc : Concyclic ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨cospherical_iff_exists_sphere.mpr ⟨Sphere.ofDiameter A C, ?_⟩,
      coplanar_of_fact_finrank_eq_two _⟩
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hdiam.left_mem
    · exact hB_mem
    · exact hdiam.right_mem
    · exact hD_mem
  have hMCA : ∠ M C A = Real.pi / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      inner_vsub_planarPt]
    ring
  have hNCA : ∠ N C A = Real.pi / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      inner_vsub_planarPt]
    ring
  have hMC_dist : dist M C = Real.tan α := by
    rw [dist_planarPt_eq]
    have hsq : (1 - 1) ^ 2 + (Real.tan α - 0) ^ 2 = Real.tan α ^ 2 := by ring
    rw [hsq, Real.sqrt_sq htanα.le]
  have hNC_dist : dist N C = Real.tan β := by
    rw [dist_planarPt_eq]
    have hsq : (1 - 1) ^ 2 + (-Real.tan β - 0) ^ 2 = Real.tan β ^ 2 := by ring
    rw [hsq, Real.sqrt_sq htanβ.le]
  have hBAC : ∠ B A C = α := by
    rw [hB_sbtw.angle_eq_left C, EuclideanGeometry.angle_comm,
      angle_eq_arctan_of_angle_eq_pi_div_two hMCA hAC_ne, hMC_dist, hAC_dist, div_one]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) hα₁
  have hDAC : ∠ D A C = β := by
    rw [hD_sbtw.angle_eq_left C, EuclideanGeometry.angle_comm,
      angle_eq_arctan_of_angle_eq_pi_div_two hNCA hAC_ne, hNC_dist, hAC_dist, div_one]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) hβ₁
  have hAB_dist : dist A B = Real.cos α := by
    have hCBA : ∠ C B A = Real.pi / 2 := by rw [EuclideanGeometry.angle_comm]; exact hABC
    have hcos := cos_angle_mul_dist_of_angle_eq_pi_div_two hCBA
    rw [hBAC, dist_comm C A, hAC_dist, mul_one] at hcos
    exact hcos.symm
  have hBC_dist : dist B C = Real.sin α := by
    have hCBA : ∠ C B A = Real.pi / 2 := by rw [EuclideanGeometry.angle_comm]; exact hABC
    have hsin := sin_angle_mul_dist_of_angle_eq_pi_div_two hCBA
    rw [hBAC, dist_comm C A, hAC_dist, mul_one, dist_comm C B] at hsin
    exact hsin.symm
  have hAD_dist : dist A D = Real.cos β := by
    have hCDA : ∠ C D A = Real.pi / 2 := by rw [EuclideanGeometry.angle_comm]; exact hADC
    have hcos := cos_angle_mul_dist_of_angle_eq_pi_div_two hCDA
    rw [hDAC, dist_comm C A, hAC_dist, mul_one] at hcos
    exact hcos.symm
  have hCD_dist : dist C D = Real.sin β := by
    have hCDA : ∠ C D A = Real.pi / 2 := by rw [EuclideanGeometry.angle_comm]; exact hADC
    have hsin := sin_angle_mul_dist_of_angle_eq_pi_div_two hCDA
    rw [hDAC, dist_comm C A, hAC_dist, mul_one] at hsin
    exact hsin.symm
  exact ⟨A, B, C, D, hrad, hAC_dist, hdiam.left_mem, hB_mem, hdiam.right_mem, hD_mem, hconc,
    hABC, hADC, hOpp, hBAC, hDAC, hAB_dist, hBC_dist, hAD_dist, hCD_dist⟩

/-- Zimba's cyclic-quadrilateral area comparison and Eq. (5) from Fig. 7 (Appendix Footnote 3),
proved using `Polygon.signedArea` and `sin_add_of_mem_Ioo` without `Real.sin_add`,
`Real.sin_sq_add_cos_sq`, or `Real.cos_sq_add_sin_sq`. -/
theorem zimba_area_and_eq5_from_fig7 {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hdim : Fact (Module.finrank ℝ E = 2)) [MetricSpace P] [NormedAddTorsor E P]
    (o : Orientation ℝ E (Fin 2)) {A B C D : P} {α β : ℝ}
    (hAC : dist A C = 1) (hB : B ∈ Sphere.ofDiameter A C) (hD : D ∈ Sphere.ofDiameter A C)
    (hOpp : line[ℝ, A, C].SOppSide B D) (hα : ∠ B A C = α) (hβ : ∠ D A C = β) :
    0 < α ∧ α < Real.pi / 2 ∧ 0 < β ∧ β < Real.pi / 2 ∧
      (Sphere.ofDiameter A C).radius = 1 / 2 ∧ Concyclic ({A, B, C, D} : Set P) ∧
      ∠ A B C = Real.pi / 2 ∧ ∠ A D C = Real.pi / 2 ∧
      dist A B = Real.cos α ∧ dist B C = Real.sin α ∧
      dist A D = Real.cos β ∧ dist C D = Real.sin β ∧
      ∠ B A D = α + β ∧ ∠ B C D = Real.pi - α - β ∧
      let quad : Polygon P 4 := ⟨![A, D, C, B]⟩
      |quad.signedArea o| = (1 / 2) * dist A B * dist B C + (1 / 2) * dist A D * dist C D ∧
      |quad.signedArea o| =
        (1 / 2) * dist A B * dist A D * Real.sin (α + β) +
          (1 / 2) * dist B C * dist C D * Real.sin (Real.pi - α - β) ∧
      0 = Real.sin α * Real.cos α * (Real.cos β ^ 2 + Real.sin β ^ 2 - 1) +
        Real.sin β * Real.cos β * (Real.cos α ^ 2 + Real.sin α ^ 2 - 1) := by
  have hAC_ne : A ≠ C := by
    intro h
    rw [h, dist_self] at hAC
    norm_num at hAC
  have hB_not : B ∉ line[ℝ, A, C] := hOpp.left_notMem
  have hD_not : D ∉ line[ℝ, A, C] := hOpp.right_notMem
  have hAB_ne : A ≠ B := fun h ↦ hB_not (h ▸ left_mem_affineSpan_pair ℝ A C)
  have hCB_ne : C ≠ B := fun h ↦ hB_not (h ▸ right_mem_affineSpan_pair ℝ A C)
  have hAD_ne : A ≠ D := fun h ↦ hD_not (h ▸ left_mem_affineSpan_pair ℝ A C)
  have hCD_ne : C ≠ D := fun h ↦ hD_not (h ▸ right_mem_affineSpan_pair ℝ A C)
  have hABC : ∠ A B C = Real.pi / 2 :=
    Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter.mpr hB
  have hADC : ∠ A D C = Real.pi / 2 :=
    Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter.mpr hD
  have hdiam := Sphere.isDiameter_ofDiameter A C
  have hrad : (Sphere.ofDiameter A C).radius = 1 / 2 := by
    rw [← hdiam.dist_left_right_div_two, hAC]
  have hconc : Concyclic ({A, B, C, D} : Set P) := by
    refine ⟨cospherical_iff_exists_sphere.mpr ⟨Sphere.ofDiameter A C, ?_⟩,
      coplanar_of_fact_finrank_eq_two _⟩
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hdiam.left_mem
    · exact hB
    · exact hdiam.right_mem
    · exact hD
  obtain ⟨hα₀, hα₁, _, _⟩ := angle_pos_and_lt_pi_div_two_of_right hABC hAB_ne hCB_ne
  rw [EuclideanGeometry.angle_comm C A B, hα] at hα₀ hα₁
  obtain ⟨hβ₀, hβ₁, _, _⟩ := angle_pos_and_lt_pi_div_two_of_right hADC hAD_ne hCD_ne
  rw [EuclideanGeometry.angle_comm C A D, hβ] at hβ₀ hβ₁
  have hBCA : ∠ B C A = Real.pi / 2 - α := by
    have hsum := angle_add_angle_eq_pi_div_two_of_right hABC hAB_ne hCB_ne
    rw [EuclideanGeometry.angle_comm C A B, hα, EuclideanGeometry.angle_comm A C B] at hsum
    linarith
  have hDCA : ∠ D C A = Real.pi / 2 - β := by
    have hsum := angle_add_angle_eq_pi_div_two_of_right hADC hAD_ne hCD_ne
    rw [EuclideanGeometry.angle_comm C A D, hβ, EuclideanGeometry.angle_comm A C D] at hsum
    linarith
  have hAB_dist : dist A B = Real.cos α := by
    have hCBA : ∠ C B A = Real.pi / 2 := by rw [EuclideanGeometry.angle_comm]; exact hABC
    have hcos := cos_angle_mul_dist_of_angle_eq_pi_div_two hCBA
    rw [hα, dist_comm C A, hAC, mul_one] at hcos
    exact hcos.symm
  have hBC_dist : dist B C = Real.sin α := by
    have hCBA : ∠ C B A = Real.pi / 2 := by rw [EuclideanGeometry.angle_comm]; exact hABC
    have hsin := sin_angle_mul_dist_of_angle_eq_pi_div_two hCBA
    rw [hα, dist_comm C A, hAC, mul_one, dist_comm C B] at hsin
    exact hsin.symm
  have hAD_dist : dist A D = Real.cos β := by
    have hCDA : ∠ C D A = Real.pi / 2 := by rw [EuclideanGeometry.angle_comm]; exact hADC
    have hcos := cos_angle_mul_dist_of_angle_eq_pi_div_two hCDA
    rw [hβ, dist_comm C A, hAC, mul_one] at hcos
    exact hcos.symm
  have hCD_dist : dist C D = Real.sin β := by
    have hCDA : ∠ C D A = Real.pi / 2 := by rw [EuclideanGeometry.angle_comm]; exact hADC
    have hsin := sin_angle_mul_dist_of_angle_eq_pi_div_two hCDA
    rw [hβ, dist_comm C A, hAC, mul_one] at hsin
    exact hsin.symm
  obtain ⟨lam₁, lam₂, mu, M, hlam₁, hlam₂, hmu, hM_sbtw, hMA, hconeA⟩ :=
    sOppSide_cone_decomp hAC_ne hOpp (by rw [hα]; exact hα₁) (by rw [hβ]; exact hβ₁)
  have hOppC : line[ℝ, C, A].SOppSide B D := by
    rwa [Set.pair_comm C A]
  obtain ⟨lam₁', lam₂', mu', M', hlam₁', hlam₂', hmu', hM'_sbtw, hMC, hconeC⟩ :=
    sOppSide_cone_decomp hAC_ne.symm hOppC (by rw [hBCA]; linarith) (by rw [hDCA]; linarith)
  have hBAD : ∠ B A D = α + β := by
    have hrayA : SameRay ℝ (M -ᵥ A) (C -ᵥ A) := by
      rw [hMA]
      exact SameRay.sameRay_pos_smul_left (C -ᵥ A) hmu
    have hadd := angle_add_angle_eq_of_sbtw_of_sameRay hM_sbtw hrayA hAC_ne.symm
    rw [hα, EuclideanGeometry.angle_comm C A D, hβ] at hadd
    exact hadd.symm
  have hBCD : ∠ B C D = Real.pi - α - β := by
    have hrayC : SameRay ℝ (M' -ᵥ C) (A -ᵥ C) := by
      rw [hMC]
      exact SameRay.sameRay_pos_smul_left (A -ᵥ C) hmu'
    have hadd := angle_add_angle_eq_of_sbtw_of_sameRay hM'_sbtw hrayC hAC_ne
    rw [hBCA, EuclideanGeometry.angle_comm A C D, hDCA] at hadd
    linarith
  let quad : Polygon P 4 := ⟨![A, D, C, B]⟩
  let a₁ := o.areaForm (D -ᵥ A) (C -ᵥ A)
  let a₂ := o.areaForm (C -ᵥ A) (B -ᵥ A)
  let b₁ := o.areaForm (D -ᵥ A) (B -ᵥ A)
  let b₂ := o.areaForm (B -ᵥ C) (D -ᵥ C)
  have hquad_AC : quad.signedArea o = 2⁻¹ * (a₁ + a₂) := by
    rw [Polygon.signedArea_four_eq_diag]
    have hq20 : quad 2 -ᵥ quad 0 = C -ᵥ A := rfl
    have hq31 : quad 3 -ᵥ quad 1 = (B -ᵥ A) - (D -ᵥ A) :=
      (vsub_sub_vsub_cancel_right B D A).symm
    rw [hq20, hq31, map_sub, Orientation.areaForm_swap o (C -ᵥ A) (D -ᵥ A)]
    dsimp only [a₁, a₂]
    ring
  have hquad_DB : quad.signedArea o = 2⁻¹ * (b₁ + b₂) := by
    have hsum_ab : b₂ = a₁ + a₂ - b₁ := by
      dsimp only [b₂, a₁, a₂, b₁]
      have hBC_v : B -ᵥ C = (B -ᵥ A) - (C -ᵥ A) := (vsub_sub_vsub_cancel_right B C A).symm
      have hDC_v : D -ᵥ C = (D -ᵥ A) - (C -ᵥ A) := (vsub_sub_vsub_cancel_right D C A).symm
      rw [hBC_v, hDC_v]
      simp only [map_sub, LinearMap.sub_apply, Orientation.areaForm_apply_self]
      rw [Orientation.areaForm_swap o (B -ᵥ A) (D -ᵥ A),
        Orientation.areaForm_swap o (B -ᵥ A) (C -ᵥ A),
        Orientation.areaForm_swap o (C -ᵥ A) (D -ᵥ A)]
      ring
    rw [hquad_AC, hsum_ab]
    ring
  have hrel1 : mu * a₁ = lam₁ * b₁ := by
    dsimp only [a₁, b₁]
    rw [← smul_eq_mul, ← map_smul, hconeA, map_add, map_smul, map_smul,
      Orientation.areaForm_apply_self, smul_zero, add_zero, smul_eq_mul]
  have hrel2 : mu * a₂ = lam₂ * b₁ := by
    dsimp only [a₂, b₁]
    rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, hconeA, map_add, LinearMap.add_apply,
      map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
      Orientation.areaForm_apply_self, smul_zero, zero_add, smul_eq_mul]
  have hrelC : mu' * a₂ = lam₂' * b₂ := by
    dsimp only [a₂, b₂]
    have ha₂_eq : o.areaForm (C -ᵥ A) (B -ᵥ A) = o.areaForm (B -ᵥ C) (A -ᵥ C) := by
      have h1 : B -ᵥ C = (B -ᵥ A) - (C -ᵥ A) := (vsub_sub_vsub_cancel_right B C A).symm
      have h2 : A -ᵥ C = -(C -ᵥ A) := (neg_vsub_eq_vsub_rev C A).symm
      rw [h1, h2, map_sub, LinearMap.sub_apply, map_neg, map_neg,
        Orientation.areaForm_apply_self, neg_zero, sub_zero,
        Orientation.areaForm_swap o (B -ᵥ A) (C -ᵥ A), neg_neg]
    rw [ha₂_eq, ← smul_eq_mul, ← map_smul, hconeC, map_add, map_smul, map_smul,
      Orientation.areaForm_apply_self, smul_zero, zero_add, smul_eq_mul]
  have ha_mul : 0 ≤ a₁ * a₂ := by
    have hsq : mu ^ 2 * (a₁ * a₂) = (lam₁ * lam₂) * b₁ ^ 2 := by
      calc
        mu ^ 2 * (a₁ * a₂) = (mu * a₁) * (mu * a₂) := by ring
        _ = (lam₁ * b₁) * (lam₂ * b₁) := by rw [hrel1, hrel2]
        _ = (lam₁ * lam₂) * b₁ ^ 2 := by ring
    have hrhs : 0 ≤ (lam₁ * lam₂) * b₁ ^ 2 := by positivity
    nlinarith [sq_pos_of_pos hmu]
  have hb_mul : 0 ≤ b₁ * b₂ := by
    have hsq : (lam₂ * lam₂') * (b₁ * b₂) = (mu * mu') * a₂ ^ 2 := by
      calc
        (lam₂ * lam₂') * (b₁ * b₂) = (lam₂ * b₁) * (lam₂' * b₂) := by ring
        _ = (mu * a₂) * (mu' * a₂) := by rw [← hrel2, ← hrelC]
        _ = (mu * mu') * a₂ ^ 2 := by ring
    have hrhs : 0 ≤ (mu * mu') * a₂ ^ 2 := by positivity
    nlinarith [mul_pos hlam₂ hlam₂']
  have ha₁_area : 2⁻¹ * |a₁| = (1 / 2) * dist A D * dist C D := by
    have ha₁_eq : a₁ = o.areaForm (C -ᵥ D) (A -ᵥ D) := by
      dsimp only [a₁]
      have h1 : D -ᵥ A = -(A -ᵥ D) := (neg_vsub_eq_vsub_rev A D).symm
      have h2 : C -ᵥ A = (C -ᵥ D) - (A -ᵥ D) := (vsub_sub_vsub_cancel_right C A D).symm
      rw [h1, h2, map_neg, LinearMap.neg_apply, map_sub, Orientation.areaForm_apply_self,
        sub_zero, Orientation.areaForm_swap o (A -ᵥ D) (C -ᵥ D), neg_neg]
    rw [ha₁_eq, o.abs_areaForm_eq_norm_mul_norm_mul_sin_angle]
    change 2⁻¹ * (‖C -ᵥ D‖ * ‖A -ᵥ D‖ * Real.sin (∠ C D A)) = _
    rw [← dist_eq_norm_vsub E C D, ← dist_eq_norm_vsub E A D, EuclideanGeometry.angle_comm,
      hADC, Real.sin_pi_div_two, mul_one, dist_comm C D]
    ring
  have ha₂_area : 2⁻¹ * |a₂| = (1 / 2) * dist A B * dist B C := by
    have ha₂_eq : a₂ = o.areaForm (A -ᵥ B) (C -ᵥ B) := by
      dsimp only [a₂]
      have h1 : C -ᵥ A = (C -ᵥ B) - (A -ᵥ B) := (vsub_sub_vsub_cancel_right C A B).symm
      have h2 : B -ᵥ A = -(A -ᵥ B) := (neg_vsub_eq_vsub_rev A B).symm
      rw [h1, h2, map_sub, LinearMap.sub_apply, map_neg, map_neg,
        Orientation.areaForm_apply_self, neg_zero, sub_zero,
        Orientation.areaForm_swap o (C -ᵥ B) (A -ᵥ B), neg_neg]
    rw [ha₂_eq, o.abs_areaForm_eq_norm_mul_norm_mul_sin_angle]
    change 2⁻¹ * (‖A -ᵥ B‖ * ‖C -ᵥ B‖ * Real.sin (∠ A B C)) = _
    rw [← dist_eq_norm_vsub E A B, ← dist_eq_norm_vsub E C B, hABC, Real.sin_pi_div_two,
      mul_one, dist_comm C B]
    ring
  have hb₁_area : 2⁻¹ * |b₁| = (1 / 2) * dist A B * dist A D * Real.sin (α + β) := by
    dsimp only [b₁]
    rw [o.abs_areaForm_eq_norm_mul_norm_mul_sin_angle]
    change 2⁻¹ * (‖D -ᵥ A‖ * ‖B -ᵥ A‖ * Real.sin (∠ D A B)) = _
    rw [← dist_eq_norm_vsub E D A, ← dist_eq_norm_vsub E B A, EuclideanGeometry.angle_comm,
      hBAD, dist_comm D A, dist_comm B A]
    ring
  have hb₂_area : 2⁻¹ * |b₂| = (1 / 2) * dist B C * dist C D * Real.sin (Real.pi - α - β) := by
    dsimp only [b₂]
    rw [o.abs_areaForm_eq_norm_mul_norm_mul_sin_angle]
    change 2⁻¹ * (‖B -ᵥ C‖ * ‖D -ᵥ C‖ * Real.sin (∠ B C D)) = _
    rw [← dist_eq_norm_vsub E B C, ← dist_eq_norm_vsub E D C, hBCD, dist_comm D C]
    ring
  have hS1 : |quad.signedArea o| =
      (1 / 2) * dist A B * dist B C + (1 / 2) * dist A D * dist C D := by
    rw [hquad_AC, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹),
      same_sign_abs_add ha_mul, mul_add, ha₁_area, ha₂_area, add_comm]
  have hS2 : |quad.signedArea o| =
      (1 / 2) * dist A B * dist A D * Real.sin (α + β) +
        (1 / 2) * dist B C * dist C D * Real.sin (Real.pi - α - β) := by
    rw [hquad_DB, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹),
      same_sign_abs_add hb_mul, mul_add, hb₁_area, hb₂_area]
  have heq5 : 0 = Real.sin α * Real.cos α * (Real.cos β ^ 2 + Real.sin β ^ 2 - 1) +
      Real.sin β * Real.cos β * (Real.cos α ^ 2 + Real.sin α ^ 2 - 1) := by
    have harea_eq : (1 / 2) * dist A B * dist B C + (1 / 2) * dist A D * dist C D =
        (1 / 2) * dist A B * dist A D * Real.sin (α + β) +
          (1 / 2) * dist B C * dist C D * Real.sin (Real.pi - α - β) :=
      hS1.symm.trans hS2
    have hsin_pi : Real.sin (Real.pi - α - β) = Real.sin (α + β) := by
      rw [sub_sub, Real.sin_pi_sub]
    rw [hAB_dist, hBC_dist, hAD_dist, hCD_dist, hsin_pi,
      sin_add_of_mem_Ioo hα₀ hα₁ hβ₀ hβ₁] at harea_eq
    linarith
  exact ⟨hα₀, hα₁, hβ₀, hβ₁, hrad, hconc, hABC, hADC, hAB_dist, hBC_dist, hAD_dist, hCD_dist,
    hBAD, hBCD, hS1, hS2, heq5⟩

/-- Eq. (5) from Appendix Footnote 3 for any `0 < α < π / 2` and `0 < β < π / 2`, derived from
Zimba's cyclic quadrilateral construction without `Real.sin_add` or `Real.sin_sq_add_cos_sq`. -/
theorem zimba_eq5_of_mem_Ioo {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    0 = Real.sin α * Real.cos α * (Real.cos β ^ 2 + Real.sin β ^ 2 - 1) +
      Real.sin β * Real.cos β * (Real.cos α ^ 2 + Real.sin α ^ 2 - 1) := by
  obtain ⟨A, B, C, D, _, hAC, _, hB, _, hD, _, _, _, hOpp, hα, hβ, _⟩ :=
    exists_fig7_configuration hα₀ hα₁ hβ₀ hβ₁
  exact (zimba_area_and_eq5_from_fig7 instFactFinrankEuclideanSpaceFinTwo
    stdPlaneOrientation hAC hB hD hOpp hα hβ
    ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Pythagorean identity `1 = Real.cos θ ^ 2 + Real.sin θ ^ 2` for `0 < θ < π / 2`, derived from
Zimba's Eq. (5) at `α = β = θ`. -/
theorem cos_sq_add_sin_sq_of_mem_Ioo_from_zimba {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) :
    1 = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
  have heq5 := zimba_eq5_of_mem_Ioo hθ₀ hθ₁ hθ₀ hθ₁
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
  have hfac : 2 * Real.sin θ * Real.cos θ * (Real.cos θ ^ 2 + Real.sin θ ^ 2 - 1) = 0 := by
    linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exfalso
    nlinarith
  · linarith

/-- Pythagorean identity `1 = Real.cos θ ^ 2 + Real.sin θ ^ 2` for all `θ : ℝ`, derived from
Zimba's cyclic quadrilateral identity on `(0, π / 2)` together with endpoint values,
reflection across `π / 2`, and `π`-periodicity of `cos² + sin²`. -/
theorem cos_sq_add_sin_sq_from_zimba (θ : ℝ) :
    1 = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
  have hhalf : ∀ x : ℝ, 0 ≤ x → x < Real.pi → 1 = Real.cos x ^ 2 + Real.sin x ^ 2 := by
    intro x hx₀ hxπ
    rcases eq_or_lt_of_le hx₀ with rfl | hx_pos
    · norm_num [Real.cos_zero, Real.sin_zero]
    · rcases lt_trichotomy x (Real.pi / 2) with hx_lt | rfl | hx_gt
      · exact cos_sq_add_sin_sq_of_mem_Ioo_from_zimba hx_pos hx_lt
      · norm_num [Real.cos_pi_div_two, Real.sin_pi_div_two]
      · have hpi_pos : 0 < Real.pi - x := by linarith
        have hpi_lt : Real.pi - x < Real.pi / 2 := by linarith
        have hsub := cos_sq_add_sin_sq_of_mem_Ioo_from_zimba hpi_pos hpi_lt
        rw [Real.cos_pi_sub x, Real.sin_pi_sub x] at hsub
        simpa only [neg_sq] using hsub
  have hshift_nat : ∀ (n : ℕ) (x : ℝ),
      Real.cos (x + n * Real.pi) ^ 2 + Real.sin (x + n * Real.pi) ^ 2 =
        Real.cos x ^ 2 + Real.sin x ^ 2 := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have harg : x + ((n + 1 : ℕ) : ℝ) * Real.pi = (x + n * Real.pi) + Real.pi := by
        push_cast; ring
      rw [harg, Real.cos_add_pi, Real.sin_add_pi, neg_sq, neg_sq, ih]
  have hshift : ∀ (k : ℤ) (x : ℝ),
      Real.cos (x + k * Real.pi) ^ 2 + Real.sin (x + k * Real.pi) ^ 2 =
        Real.cos x ^ 2 + Real.sin x ^ 2 := by
    intro k x
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · rw [Int.cast_natCast]
      exact hshift_nat n x
    · have hback : (x + ((-n : ℤ) : ℝ) * Real.pi) + n * Real.pi = x := by
        push_cast; ring
      have h := hshift_nat n (x + ((-n : ℤ) : ℝ) * Real.pi)
      rw [hback] at h
      exact h.symm
  let k : ℤ := ⌊θ / Real.pi⌋
  let x : ℝ := θ - k * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx₀ : 0 ≤ x := by
    dsimp [x, k]
    have hle : (⌊θ / Real.pi⌋ : ℝ) ≤ θ / Real.pi := Int.floor_le _
    nlinarith [(le_div_iff₀ hpi).mp hle]
  have hxπ : x < Real.pi := by
    dsimp [x, k]
    have hlt : θ / Real.pi < (⌊θ / Real.pi⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    nlinarith [(div_lt_iff₀ hpi).mp hlt]
  have hθ_eq : θ = x + k * Real.pi := by dsimp [x]; ring
  rw [hθ_eq, hshift k x]
  exact hhalf x hx₀ hxπ

end Footnote3ZimbaProof

end Papers.arxiv_2506_06304
