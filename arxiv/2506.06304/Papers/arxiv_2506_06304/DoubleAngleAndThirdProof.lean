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

public import PaperLib.Geometry.Euclidean.AngleBisector
public import PaperLib.Geometry.Polygon.SignedArea
public import Papers.arxiv_2506_06304.EuclideanAltitude

import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Double-Angle Derivations, Footnote 1 Errata, and the Third Proof

Formalization of Sections 4 and 5 and Footnote 1 (Figures 2 and 3) of Kise, Uehara, and Shinzato,
"Trigonometric Ratios Can Prove the Pythagorean Theorem" (`arXiv:2506.06304v1`). All results use
only standard Lean axioms.

## Main declarations

* `tan_two_mul_of_eq6_eq7`, `fig2_geometry`, `fig2_eq6_eq7`, `exists_fig2_configuration`,
  `tan_two_mul_from_bisector`: Geometric derivation of Eq. (6), Eq. (7), and the tangent
  double-angle formula from the angle-bisector construction of Figure 2 without invoking
  `Real.tan_two_mul` or `Real.sin_sq_add_cos_sq`.
* `sin_cos_two_mul_from_fig3`, `exists_fig3_configuration`, `sin_cos_two_mul_of_mem_Ioo`:
  Repaired Figure 3 construction and geometric derivation of the sine and cosine double-angle
  formulas without invoking `Real.sin_two_mul` or `Real.cos_two_mul`.
* `errata_fn1_ab_ne_ad`, `errata_fn1_d_not_on_bc`, `errata_fn1_no_d_on_bc`,
  `errata_fn1_planar_witness`: Genuine-carrier counterexamples and impossibility results for the
  two typographical misstatements in Footnote 1 (`D` placed on `BC` instead of `AC`, and
  `AB = AD` written instead of `BD = AD`).
* `fig2_not_collinear_adb`, `fig2_triangle_volume_eq`, `fig2_planar_signedArea_eq`,
  `tan_eq_sin_two_mul_div_one_add_cos_two_mul_from_fig2`,
  `tan_eq_sin_two_mul_div_one_add_cos_two_mul`: Area derivation via `Affine.Triangle.volume` and
  `Polygon.signedArea` of `tan θ = sin (2 * θ) / (1 + cos (2 * θ))`.
* `pythagorean_third_proof_alg`, `pythagorean_third_proof_of_fig1`, `pythagorean_third_proof`:
  Third proof of the Pythagorean theorem on Figure 1 and for arbitrary nondegenerate right
  triangles, without invoking Mathlib's Pythagorean theorem.

## Source correspondence

* `pythagorean_maa_eng.tex` (`arXiv:2506.06304v1`):
  - Section 4:
    `tan_two_mul_of_eq6_eq7`, `fig2_geometry`, `fig2_eq6_eq7`, `exists_fig2_configuration`,
    `tan_two_mul_from_bisector`.
  - Footnote 1: `sin_cos_two_mul_from_fig3`, `exists_fig3_configuration`,
    `sin_cos_two_mul_of_mem_Ioo`, `errata_fn1_ab_ne_ad`, `errata_fn1_d_not_on_bc`,
    `errata_fn1_no_d_on_bc`, `errata_fn1_planar_witness`.
  - Section 5: `fig2_not_collinear_adb`, `fig2_triangle_volume_eq`,
    `fig2_planar_signedArea_eq`, `tan_eq_sin_two_mul_div_one_add_cos_two_mul_from_fig2`,
    `tan_eq_sin_two_mul_div_one_add_cos_two_mul`, `pythagorean_third_proof_alg`,
    `pythagorean_third_proof_of_fig1`, `pythagorean_third_proof`.

## Formalization Notes

* Footnote 1 (`pythagorean_maa_eng.tex:265-266`): places `D` on side `BC` instead of side `AC`
  (`errata_fn1_d_not_on_bc`, `errata_fn1_no_d_on_bc`) and writes `AB = AD` instead of `BD = AD`
  (`errata_fn1_ab_ne_ad`, `errata_fn1_planar_witness`).
-/

public section

namespace Papers.arxiv_2506_06304

open AffineSubspace EuclideanGeometry InnerProductGeometry
open scoped EuclideanGeometry Real RealInnerProductSpace

private lemma not_collinear_left_of_sbtw_right {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {A B C D : P}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P)) (hADC : Sbtw ℝ A D C) :
    ¬Collinear ℝ ({A, B, D} : Set P) := by
  intro hc
  have hC_mem : C ∈ affineSpan ℝ ({A, B, D} : Set P) := by
    have hle : line[ℝ, A, D] ≤ affineSpan ℝ ({A, B, D} : Set P) := by
      refine affineSpan_mono ℝ ?_
      simp [Set.insert_subset_iff]
    exact hle hADC.right_mem_affineSpan
  have hc_ins : Collinear ℝ (insert C ({A, B, D} : Set P)) :=
    (collinear_insert_iff_of_mem_affineSpan hC_mem).mpr hc
  exact hnc (hc_ins.subset (by simp [Set.insert_subset_iff]))

section TangentDoubleAngle

variable {V : Type*} {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Algebraic elimination of `y` between Eq. (6) `T = (y + 1) * t` and Eq. (7)
`T = (y - 1) / t`, yielding `T = 2 * t / (1 - t ^ 2)`. -/
theorem tan_two_mul_of_eq6_eq7 {T y t : ℝ} (h6 : T = (y + 1) * t)
    (h7 : T = (y - 1) / t) (ht : t ≠ 0) (h1t : 1 - t ^ 2 ≠ 0) :
    T = 2 * t / (1 - t ^ 2) := by
  have hmul : T * (1 - t ^ 2) = 2 * t := by
    calc
      T * (1 - t ^ 2) = T - t ^ 2 * T := by ring
      _ = (y + 1) * t - t ^ 2 * ((y - 1) / t) := by rw [← h6, ← h7]
      _ = 2 * t := by
        field_simp
        ring
  exact (eq_div_iff h1t).mpr hmul

/-- Geometric properties of the Figure 2 angle-bisector construction in Section 4: given right
triangle `ABC` (`∠ A C B = π / 2`, `dist B C = 1`, `∠ C B A = 2 * θ` with `0 < θ < π / 4`),
bisector foot `D = angleBisectorPoint B A C`, and altitude foot `E = lineAltitudeFoot A D B`,
establishes strict betweenness, congruence of `BCD` and `BED`, similarity of `AED` and `ACB`,
and all side-length relations without invoking `Real.tan_two_mul` or `Real.sin_sq_add_cos_sq`. -/
theorem fig2_geometry {A B C : P} {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 4)
    (hACB : ∠ A C B = Real.pi / 2) (hBC_one : dist B C = 1) (hCBA : ∠ C B A = 2 * θ) :
    let D : P := EuclideanGeometry.angleBisectorPoint B A C
    let E : P := lineAltitudeFoot A D B
    A ≠ C ∧ B ≠ C ∧
      ¬Collinear ℝ ({A, B, C} : Set P) ∧
      ¬Collinear ℝ ({A, B, D} : Set P) ∧
      Sbtw ℝ A D C ∧ Sbtw ℝ A E B ∧
      ∠ B C D = Real.pi / 2 ∧ ∠ A E D = Real.pi / 2 ∧ ∠ B E D = Real.pi / 2 ∧
      ∠ C B D = θ ∧ ∠ D B A = θ ∧ ∠ A D E = 2 * θ ∧
      dist C D = Real.tan θ ∧ dist A D = dist A B * Real.tan θ ∧
      dist A C = (dist A B + 1) * Real.tan θ ∧
      dist B E = 1 ∧ dist E D = Real.tan θ ∧
      dist A E = dist A B - 1 ∧ 1 < dist A B := by
  intro D E
  have hBC : B ≠ C := dist_ne_zero.mp (by rw [hBC_one]; exact one_ne_zero)
  have hAC : A ≠ C := by
    rintro rfl
    rw [angle_self_of_ne hBC.symm] at hCBA
    linarith
  have hnc : ¬Collinear ℝ ({A, B, C} : Set P) :=
    not_collinear_of_angle_eq_pi_div_two hACB hAC hBC
  have hnc_BAC : ¬Collinear ℝ ({B, A, C} : Set P) := by
    rwa [Set.insert_comm]
  have hD : Sbtw ℝ A D C := sbtw_angleBisectorPoint_of_not_collinear hnc_BAC
  have hnc_ABD : ¬Collinear ℝ ({A, B, D} : Set P) :=
    not_collinear_left_of_sbtw_right hnc hD
  have hnc_ADB : ¬Collinear ℝ ({A, D, B} : Set P) := by
    intro hc
    exact hnc_ABD (hc.subset (by simp [Set.insert_subset_iff]))
  have hABC_ang : ∠ A B C = 2 * θ := by
    rw [EuclideanGeometry.angle_comm, hCBA]
  have hABD : ∠ A B D = θ := by
    rw [angle_angleBisectorPoint_left hnc_BAC, hABC_ang]
    ring
  have hDBC : ∠ D B C = θ := by
    rw [angle_angleBisectorPoint_right hnc_BAC, hABC_ang]
    ring
  have hDCB : ∠ D C B = Real.pi / 2 := by
    rw [hD.symm.angle_eq_left B, hACB]
  have hBCD : ∠ B C D = Real.pi / 2 := by
    rw [EuclideanGeometry.angle_comm, hDCB]
  have hCD : dist C D = Real.tan θ := by
    have htan := tan_angle_of_angle_eq_pi_div_two hDCB
    rw [EuclideanGeometry.angle_comm C B D, hDBC, hBC_one, div_one, dist_comm] at htan
    exact htan.symm
  have hAD_eq : dist A D = dist A B * Real.tan θ := by
    have hbis := dist_mul_dist_eq_of_angle_eq_of_sbtw hnc_BAC hD (hABD.trans hDBC.symm)
    rw [dist_comm B A, dist_comm D C, hCD, hBC_one, one_mul] at hbis
    exact hbis.symm
  have hAC_eq : dist A C = (dist A B + 1) * Real.tan θ := by
    have hsum := dist_eq_add_dist_of_angle_eq_pi hD.angle₁₂₃_eq_pi
    rw [hAD_eq, hCD] at hsum
    linarith
  have hBAD_eq : ∠ B A D = ∠ B A C := hD.angle_eq_right B
  have hDAB_lt : ∠ D A B < Real.pi / 2 := by
    rw [EuclideanGeometry.angle_comm, hBAD_eq]
    exact (angle_pos_and_lt_pi_div_two_of_right hACB hAC hBC).2.1
  have hABD_lt : ∠ A B D < Real.pi / 2 := by
    rw [hABD]
    linarith [Real.pi_pos]
  obtain ⟨hE_sbtw, hAED, hDEB, hAE_ne, hEB_ne, hDE_ne, -, -, hDAE, hDBE, hdist_AB⟩ :=
    sbtw_orthogonalProjection_of_acute hnc_ADB hDAB_lt hABD_lt
  change Sbtw ℝ A E B at hE_sbtw
  change ∠ A E D = Real.pi / 2 at hAED
  change ∠ D E B = Real.pi / 2 at hDEB
  change A ≠ E at hAE_ne
  change D ≠ E at hDE_ne
  change ∠ D A E = ∠ D A B at hDAE
  change ∠ D B E = ∠ A B D at hDBE
  change dist A E + dist E B = dist A B at hdist_AB
  have hBED : ∠ B E D = Real.pi / 2 := by
    rw [EuclideanGeometry.angle_comm, hDEB]
  have hBE : dist B E = 1 := by
    have h1 := cos_angle_mul_dist_of_angle_eq_pi_div_two hDCB
    have h2 := cos_angle_mul_dist_of_angle_eq_pi_div_two hDEB
    rw [EuclideanGeometry.angle_comm C B D, hDBC, hBC_one] at h1
    rw [EuclideanGeometry.angle_comm E B D, hDBE, hABD] at h2
    linarith
  have hED : dist E D = Real.tan θ := by
    have h1 := sin_angle_mul_dist_of_angle_eq_pi_div_two hDCB
    have h2 := sin_angle_mul_dist_of_angle_eq_pi_div_two hDEB
    rw [EuclideanGeometry.angle_comm C B D, hDBC, dist_comm D C, hCD] at h1
    rw [EuclideanGeometry.angle_comm E B D, hDBE, hABD, dist_comm D E] at h2
    linarith
  have hAE_eq : dist A E = dist A B - 1 := by
    rw [dist_comm E B, hBE] at hdist_AB
    linarith
  have hAB_gt : 1 < dist A B := by
    have hAE_pos : 0 < dist A E := dist_pos.mpr hAE_ne
    linarith
  have hADE : ∠ A D E = 2 * θ := by
    have hsum1 := angle_add_angle_eq_pi_div_two_of_right hAED hAE_ne hDE_ne
    have hsum2 := angle_add_angle_eq_pi_div_two_of_right hACB hAC hBC
    have hEAD : ∠ E A D = ∠ B A C := by
      rw [EuclideanGeometry.angle_comm, hDAE, EuclideanGeometry.angle_comm, hBAD_eq]
    rw [EuclideanGeometry.angle_comm D A E, hEAD] at hsum1
    rw [EuclideanGeometry.angle_comm A B C, hCBA] at hsum2
    linarith
  refine ⟨hAC, hBC, hnc, hnc_ABD, hD, hE_sbtw, hBCD, hAED, hBED, ?_, ?_, hADE,
    hCD, hAD_eq, hAC_eq, hBE, hED, hAE_eq, hAB_gt⟩
  · rw [EuclideanGeometry.angle_comm, hDBC]
  · rw [EuclideanGeometry.angle_comm, hABD]

/-- Section 4 Equations (6) and (7) in the Figure 2 configuration:
`tan (2 * θ) = dist A C / dist B C = (dist A B + 1) * tan θ` and
`tan (2 * θ) = dist A E / dist E D = (dist A B - 1) / tan θ`, proved without invoking
`Real.tan_two_mul` or `Real.sin_sq_add_cos_sq`. -/
theorem fig2_eq6_eq7 {A B C : P} {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 4)
    (hACB : ∠ A C B = Real.pi / 2) (hBC_one : dist B C = 1) (hCBA : ∠ C B A = 2 * θ) :
    let D : P := EuclideanGeometry.angleBisectorPoint B A C
    let E : P := lineAltitudeFoot A D B
    Real.tan (2 * θ) = dist A C / dist B C ∧
      Real.tan (2 * θ) = (dist A B + 1) * Real.tan θ ∧
      Real.tan (2 * θ) = dist A E / dist E D ∧
      Real.tan (2 * θ) = (dist A B - 1) / Real.tan θ := by
  intro D E
  obtain ⟨-, -, -, -, -, -, -, hAED, -, -, -, hADE, -, -, hAC_eq, -, hED, hAE_eq, -⟩ :=
    fig2_geometry hθ_pos hθ_lt hACB hBC_one hCBA
  have h6_geom : Real.tan (2 * θ) = dist A C / dist B C := by
    have htan := tan_angle_of_angle_eq_pi_div_two hACB
    rw [hCBA] at htan
    exact htan
  have h6 : Real.tan (2 * θ) = (dist A B + 1) * Real.tan θ := by
    rw [h6_geom, hAC_eq, hBC_one, div_one]
  have h7_geom : Real.tan (2 * θ) = dist A E / dist E D := by
    have htan := tan_angle_of_angle_eq_pi_div_two hAED
    rw [EuclideanGeometry.angle_comm E D A, hADE, dist_comm D E] at htan
    exact htan
  have h7 : Real.tan (2 * θ) = (dist A B - 1) / Real.tan θ := by
    rw [h7_geom, hAE_eq, hED]
  exact ⟨h6_geom, h6, h7_geom, h7⟩

/-- Existence of the planar Figure 2 configuration in `EuclideanSpace ℝ (Fin 2)` for every
`θ ∈ (0, π / 4)`. -/
theorem exists_fig2_configuration {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 4) :
    ∃ A B C D E : EuclideanSpace ℝ (Fin 2),
      ∠ A C B = Real.pi / 2 ∧
        dist B C = 1 ∧
        ∠ C B A = 2 * θ ∧
        A ≠ C ∧
        B ≠ C ∧
        D = EuclideanGeometry.angleBisectorPoint B A C ∧
        E = lineAltitudeFoot A D B ∧
        Sbtw ℝ A D C ∧
        Sbtw ℝ A E B := by
  obtain ⟨A, B, C, hACB, hBC_one, hABC, hAC, hBC, -, -⟩ :=
    exists_rightTriangle_with_leg_one_angle (α := 2 * θ) (by linarith) (by linarith)
  have hCBA : ∠ C B A = 2 * θ := by
    rw [EuclideanGeometry.angle_comm, hABC]
  obtain ⟨-, -, -, -, hD, hE, -⟩ := fig2_geometry hθ_pos hθ_lt hACB hBC_one hCBA
  exact ⟨A, B, C, EuclideanGeometry.angleBisectorPoint B A C,
    lineAltitudeFoot A (EuclideanGeometry.angleBisectorPoint B A C) B,
    hACB, hBC_one, hCBA, hAC, hBC, rfl, rfl, hD, hE⟩

/-- Tangent double-angle formula `tan (2 * θ) = 2 * tan θ / (1 - tan θ ^ 2)` for `0 < θ < π / 4`,
proved solely from the Section 4 angle-bisector construction without invoking `Real.tan_two_mul`
or `Real.sin_sq_add_cos_sq`. -/
theorem tan_two_mul_from_bisector {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 4) :
    Real.tan (2 * θ) = (2 * Real.tan θ) / (1 - Real.tan θ ^ 2) := by
  obtain ⟨A, B, C, -, -, hACB, hBC_one, hCBA, -, -, -, -, -, -⟩ :=
    exists_fig2_configuration hθ_pos hθ_lt
  obtain ⟨-, h6, -, h7⟩ := fig2_eq6_eq7 hθ_pos hθ_lt hACB hBC_one hCBA
  have htan_pos : 0 < Real.tan θ :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos (by linarith [Real.pi_pos])
  have htan_lt : Real.tan θ < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hθ_pos.le (by linarith [Real.pi_pos]) hθ_lt
  have h1t : 1 - Real.tan θ ^ 2 ≠ 0 := by
    nlinarith
  exact tan_two_mul_of_eq6_eq7 h6 h7 htan_pos.ne' h1t

end TangentDoubleAngle

section Footnote1AndErrata

variable {V : Type*} {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Repaired Footnote 1 (Figure 3) derivation of the sine and cosine double-angle formulas:
given right triangle `ABC` (`∠ A C B = π / 2`, `∠ B A C = θ` with `0 < θ < π / 4`), point `D` on
leg `AC` (`Sbtw ℝ A D C`, `dist A D = 1`, `∠ A B D = θ`), and altitude foot
`E = lineAltitudeFoot A D B`, proves `dist B D = 1`, `∠ B D C = 2 * θ`, `dist B C = sin (2 * θ)`,
`dist C D = cos (2 * θ)`, `dist A E = cos θ`, `dist A B = 2 * cos θ`,
`sin (2 * θ) = 2 * sin θ * cos θ`, and `cos (2 * θ) = 2 * cos θ ^ 2 - 1` without invoking
`Real.sin_two_mul` or `Real.cos_two_mul`. -/
theorem sin_cos_two_mul_from_fig3 {A B C D : P} {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 4)
    (hACB : ∠ A C B = Real.pi / 2) (hBAC : ∠ B A C = θ)
    (hADC : Sbtw ℝ A D C) (hAD : dist A D = 1) (hABD : ∠ A B D = θ) :
    let E : P := lineAltitudeFoot A D B
    Sbtw ℝ A E B ∧ ∠ A E D = Real.pi / 2 ∧ ∠ B E D = Real.pi / 2 ∧
      dist B D = dist A D ∧ dist B D = 1 ∧ ∠ B D C = 2 * θ ∧
      dist B C = Real.sin (2 * θ) ∧ dist C D = Real.cos (2 * θ) ∧
      dist A E = Real.cos θ ∧ dist E B = Real.cos θ ∧ dist A B = 2 * Real.cos θ ∧
      Real.sin θ = Real.sin (2 * θ) / (2 * Real.cos θ) ∧
      Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ ∧
      Real.cos θ = (1 + Real.cos (2 * θ)) / (2 * Real.cos θ) ∧
      Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := by
  intro E
  have hAC : A ≠ C := hADC.left_ne_right
  have hBC : B ≠ C := by
    rintro rfl
    rw [angle_self_of_ne hAC.symm] at hBAC
    linarith
  have hnc : ¬Collinear ℝ ({A, B, C} : Set P) :=
    not_collinear_of_angle_eq_pi_div_two hACB hAC hBC
  have hnc_ABD : ¬Collinear ℝ ({A, B, D} : Set P) :=
    not_collinear_left_of_sbtw_right hnc hADC
  have hnc_ADB : ¬Collinear ℝ ({A, D, B} : Set P) := by
    intro hc
    exact hnc_ABD (hc.subset (by simp [Set.insert_subset_iff]))
  have hBAD : ∠ B A D = θ := by
    rw [hADC.angle_eq_right B, hBAC]
  have hBD_eq : dist B D = dist A D := by
    have hang_eq : ∠ D A B = ∠ D B A := by
      rw [EuclideanGeometry.angle_comm D A B, EuclideanGeometry.angle_comm D B A, hBAD, hABD]
    have hpi : ∠ A D B ≠ Real.pi := angle_ne_pi_of_not_collinear hnc_ADB
    rw [dist_comm B D, dist_comm A D]
    exact (dist_eq_of_angle_eq_angle_of_angle_ne_pi hang_eq hpi).symm
  have hBD : dist B D = 1 := hBD_eq.trans hAD
  have hBDC : ∠ B D C = 2 * θ := by
    have hext := exterior_angle_eq_angle_add_angle (p₃ := B) C hADC.symm
    rw [EuclideanGeometry.angle_comm D B A, hABD, hBAD] at hext
    linarith
  have hBCD : ∠ B C D = Real.pi / 2 := by
    rw [EuclideanGeometry.angle_comm, hADC.symm.angle_eq_left B, hACB]
  have hBC_sin : dist B C = Real.sin (2 * θ) := by
    have hsin := sin_angle_of_angle_eq_pi_div_two hBCD (Or.inl hBC)
    rw [EuclideanGeometry.angle_comm C D B, hBDC, hBD, div_one] at hsin
    exact hsin.symm
  have hCD_cos : dist C D = Real.cos (2 * θ) := by
    have hcos := cos_angle_of_angle_eq_pi_div_two hBCD
    rw [EuclideanGeometry.angle_comm C D B, hBDC, dist_comm D C, hBD, div_one] at hcos
    exact hcos.symm
  have hDAB_lt : ∠ D A B < Real.pi / 2 := by
    rw [EuclideanGeometry.angle_comm, hBAD]
    linarith [Real.pi_pos]
  have hABD_lt : ∠ A B D < Real.pi / 2 := by
    rw [hABD]
    linarith [Real.pi_pos]
  obtain ⟨hE_sbtw, hAED, hDEB, -, -, -, -, -, hDAE, hDBE, hdist_AB⟩ :=
    sbtw_orthogonalProjection_of_acute hnc_ADB hDAB_lt hABD_lt
  change Sbtw ℝ A E B at hE_sbtw
  change ∠ A E D = Real.pi / 2 at hAED
  change ∠ D E B = Real.pi / 2 at hDEB
  change ∠ D A E = ∠ D A B at hDAE
  change ∠ D B E = ∠ A B D at hDBE
  change dist A E + dist E B = dist A B at hdist_AB
  have hBED : ∠ B E D = Real.pi / 2 := by
    rw [EuclideanGeometry.angle_comm, hDEB]
  have hAE_cos : dist A E = Real.cos θ := by
    have hDEA : ∠ D E A = Real.pi / 2 := by
      rw [EuclideanGeometry.angle_comm, hAED]
    have hcos := cos_angle_of_angle_eq_pi_div_two hDEA
    rw [EuclideanGeometry.angle_comm E A D, hDAE, EuclideanGeometry.angle_comm D A B, hBAD,
      dist_comm D A, hAD, div_one] at hcos
    exact hcos.symm
  have hEB_cos : dist E B = Real.cos θ := by
    have hcos := cos_angle_of_angle_eq_pi_div_two hDEB
    rw [EuclideanGeometry.angle_comm E B D, hDBE, hABD, dist_comm B E, dist_comm D B, hBD,
      div_one] at hcos
    exact hcos.symm
  have hAB_cos : dist A B = 2 * Real.cos θ := by
    rw [← hdist_AB, hAE_cos, hEB_cos]
    ring
  have hsin_ratio : Real.sin θ = Real.sin (2 * θ) / (2 * Real.cos θ) := by
    have hBCA : ∠ B C A = Real.pi / 2 := by
      rw [EuclideanGeometry.angle_comm, hACB]
    have hsin := sin_angle_of_angle_eq_pi_div_two hBCA (Or.inl hBC)
    rw [EuclideanGeometry.angle_comm C A B, hBAC, hBC_sin, dist_comm B A, hAB_cos] at hsin
    exact hsin
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h2cos_ne : 2 * Real.cos θ ≠ 0 := by linarith
  have hsin_double : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := by
    have hmul := (eq_div_iff h2cos_ne).mp hsin_ratio
    linarith
  have hAC_sum : dist A C = 1 + Real.cos (2 * θ) := by
    have hsum := dist_eq_add_dist_of_angle_eq_pi hADC.angle₁₂₃_eq_pi
    rw [hAD, hCD_cos] at hsum
    exact hsum
  have hcos_ratio : Real.cos θ = (1 + Real.cos (2 * θ)) / (2 * Real.cos θ) := by
    have hBCA : ∠ B C A = Real.pi / 2 := by
      rw [EuclideanGeometry.angle_comm, hACB]
    have hcos := cos_angle_of_angle_eq_pi_div_two hBCA
    rw [EuclideanGeometry.angle_comm C A B, hBAC, hAC_sum, dist_comm B A, hAB_cos] at hcos
    exact hcos
  have hcos_double : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := by
    have hmul := (eq_div_iff h2cos_ne).mp hcos_ratio
    linarith
  exact ⟨hE_sbtw, hAED, hBED, hBD_eq, hBD, hBDC, hBC_sin, hCD_cos, hAE_cos, hEB_cos,
    hAB_cos, hsin_ratio, hsin_double, hcos_ratio, hcos_double⟩

/-- Existence of the repaired Figure 3 configuration in `EuclideanSpace ℝ (Fin 2)` for every
`θ ∈ (0, π / 4)`, constructed without invoking `Real.sin_two_mul`, `Real.cos_two_mul`, or
`Real.sin_sq_add_cos_sq`. -/
theorem exists_fig3_configuration {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 4) :
    ∃ A B C D E : EuclideanSpace ℝ (Fin 2),
      ∠ A C B = Real.pi / 2 ∧
        ∠ B A C = θ ∧
        Sbtw ℝ A D C ∧
        dist A D = 1 ∧
        ∠ A B D = θ ∧
        E = lineAltitudeFoot A D B := by
  let t : ℝ := Real.tan (Real.pi / 2 - 2 * θ) * Real.tan θ
  have htanθ_pos : 0 < Real.tan θ :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos (by linarith [Real.pi_pos])
  have htan2_pos : 0 < Real.tan (Real.pi / 2 - 2 * θ) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith [Real.pi_pos])
  have htan2_lt : Real.tan (Real.pi / 2 - 2 * θ) < (Real.tan θ)⁻¹ := by
    rw [← Real.tan_pi_div_two_sub]
    exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith [Real.pi_pos])
      (by linarith)
  have ht_pos : 0 < t := mul_pos htan2_pos htanθ_pos
  have ht_lt : t < 1 := by
    calc
      t = Real.tan (Real.pi / 2 - 2 * θ) * Real.tan θ := rfl
      _ < (Real.tan θ)⁻¹ * Real.tan θ := mul_lt_mul_of_pos_right htan2_lt htanθ_pos
      _ = 1 := inv_mul_cancel₀ htanθ_pos.ne'
  let C' : EuclideanSpace ℝ (Fin 2) := planarPt 0 0
  let A' : EuclideanSpace ℝ (Fin 2) := planarPt (-1) 0
  let B' : EuclideanSpace ℝ (Fin 2) := planarPt 0 (Real.tan θ)
  let D' : EuclideanSpace ℝ (Fin 2) := planarPt (-t) 0
  have hA'C'_ne : A' ≠ C' := by
    rw [ne_eq, planarPt_inj]
    rintro ⟨h, -⟩
    norm_num at h
  have hB'C'_ne : B' ≠ C' := by
    rw [ne_eq, planarPt_inj]
    rintro ⟨-, h⟩
    linarith
  have hD'_lineMap : D' = AffineMap.lineMap A' C' (1 - t) := by
    ext i
    fin_cases i <;>
      dsimp [D', A', C'] <;>
      simp [AffineMap.lineMap_apply_module, planarPt_apply]
  have hSbtw' : Sbtw ℝ A' D' C' := by
    rw [hD'_lineMap, sbtw_lineMap_iff]
    exact ⟨hA'C'_ne, ⟨by linarith, by linarith⟩⟩
  have hACB' : ∠ A' C' B' = Real.pi / 2 := angle_planarPt_axes (-1) (Real.tan θ)
  have hA'C'_dist : dist A' C' = 1 := by
    rw [dist_planarPt_eq]
    norm_num
  have hB'C'_dist : dist B' C' = Real.tan θ := by
    rw [dist_planarPt_eq]
    simp [Real.sqrt_sq htanθ_pos.le]
  have hBAC' : ∠ B' A' C' = θ := by
    have hBCA' : ∠ B' C' A' = Real.pi / 2 := by
      rw [EuclideanGeometry.angle_comm, hACB']
    rw [EuclideanGeometry.angle_comm, angle_eq_arctan_of_angle_eq_pi_div_two hBCA' hA'C'_ne,
      hB'C'_dist, hA'C'_dist, div_one]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hDCB' : ∠ D' C' B' = Real.pi / 2 := angle_planarPt_axes (-t) (Real.tan θ)
  have hD'C'_dist : dist D' C' = t := by
    rw [dist_planarPt_eq]
    simp [Real.sqrt_sq ht_pos.le]
  have hDBC' : ∠ D' B' C' = Real.pi / 2 - 2 * θ := by
    rw [EuclideanGeometry.angle_comm, angle_eq_arctan_of_angle_eq_pi_div_two hDCB' hB'C'_ne,
      hD'C'_dist, hB'C'_dist]
    have hdiv : t / Real.tan θ = Real.tan (Real.pi / 2 - 2 * θ) := by
      dsimp [t]
      exact mul_div_cancel_right₀ _ htanθ_pos.ne'
    rw [hdiv]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hABC' : ∠ A' B' C' = Real.pi / 2 - θ := by
    have hsum := angle_add_angle_eq_pi_div_two_of_right hACB' hA'C'_ne hB'C'_ne
    linarith
  have hABD' : ∠ A' B' D' = θ := by
    have hadd := angle_add_angle_eq_of_sbtw hSbtw' (p := B')
    linarith
  have hA'D'_pos : 0 < dist A' D' := dist_pos.mpr hSbtw'.left_ne
  let s : ℝ := (dist A' D')⁻¹
  have hs_pos : 0 < s := inv_pos.mpr hA'D'_pos
  let f := AffineMap.homothety C' s
  refine ⟨f A', f B', f C', f D', lineAltitudeFoot (f A') (f D') (f B'), ?_, ?_, ?_, ?_, ?_, rfl⟩
  · rw [angle_homothety C' A' C' B' hs_pos.ne', hACB']
  · rw [angle_homothety C' B' A' C' hs_pos.ne', hBAC']
  · exact (AffineMap.homothety_injective C' hs_pos.ne').sbtw_map_iff.mpr hSbtw'
  · rw [dist_homothety, Real.norm_of_nonneg hs_pos.le, inv_mul_cancel₀ hA'D'_pos.ne']
  · rw [angle_homothety C' A' B' D' hs_pos.ne', hABD']

/-- Sine and cosine double-angle identities for `0 < θ < π / 4`, proved from the repaired
Figure 3 construction without invoking `Real.sin_two_mul` or `Real.cos_two_mul`. -/
theorem sin_cos_two_mul_of_mem_Ioo {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 4) :
    Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ ∧
      Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := by
  obtain ⟨A, B, C, D, -, hACB, hBAC, hADC, hAD, hABD, -⟩ :=
    exists_fig3_configuration hθ_pos hθ_lt
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsin, -, hcos⟩ :=
    sin_cos_two_mul_from_fig3 hθ_pos hθ_lt hACB hBAC hADC hAD hABD
  exact ⟨hsin, hcos⟩

/-- Footnote 1 erratum (`pythagorean_maa_eng.tex:266`): under the Figure 3 standing assumptions,
triangle `ABD` has `BD = AD = 1`, whereas `AB = 2 * cos θ > 1`, so `AB ≠ AD`. -/
theorem errata_fn1_ab_ne_ad {A B C D : P} {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 4)
    (hACB : ∠ A C B = Real.pi / 2) (hBAC : ∠ B A C = θ)
    (hADC : Sbtw ℝ A D C) (hABD : ∠ A B D = θ) (hAD : dist A D = 1) :
    dist A B = 2 * Real.cos θ ∧ 1 < dist A B ∧ dist A B ≠ dist A D := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hAB, -⟩ :=
    sin_cos_two_mul_from_fig3 hθ_pos hθ_lt hACB hBAC hADC hAD hABD
  have hcos_gt : √2 / 2 < Real.cos θ := by
    rw [← Real.cos_pi_div_four]
    exact Real.strictAntiOn_cos ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_lt
  have hAB_gt : 1 < dist A B := by
    have hsqrt : (1 : ℝ) < √2 := Real.one_lt_sqrt_two
    linarith
  have hne : dist A B ≠ dist A D := by
    rw [hAD]
    exact hAB_gt.ne'
  exact ⟨hAB, hAB_gt, hne⟩

/-- Footnote 1 erratum (`pythagorean_maa_eng.tex:265`): in Figure 3 (`D` strictly between `A` and
`C` with `∠ A C B = π / 2` and `∠ B A C = θ > 0`), `D` cannot lie on segment `BC`. -/
theorem errata_fn1_d_not_on_bc {A B C D : P} {θ : ℝ}
    (hθ_pos : 0 < θ) (hACB : ∠ A C B = Real.pi / 2) (hBAC : ∠ B A C = θ)
    (hADC : Sbtw ℝ A D C) :
    ¬Wbtw ℝ B D C := by
  intro hBDC
  have hAC : A ≠ C := hADC.left_ne_right
  have hBC : B ≠ C := by
    rintro rfl
    rw [angle_self_of_ne hAC.symm] at hBAC
    linarith
  have hnc : ¬Collinear ℝ ({A, B, C} : Set P) :=
    not_collinear_of_angle_eq_pi_div_two hACB hAC hBC
  have hle : line[ℝ, C, D] ≤ line[ℝ, B, C] :=
    affineSpan_le.mpr (Set.insert_subset_iff.mpr
      ⟨right_mem_affineSpan_pair ℝ B C, Set.singleton_subset_iff.mpr hBDC.mem_affineSpan⟩)
  have hA_mem : A ∈ line[ℝ, B, C] := hle hADC.symm.right_mem_affineSpan
  exact hnc (collinear_insert_of_mem_affineSpan_pair hA_mem)

/-- Footnote 1 erratum (`pythagorean_maa_eng.tex:265`): literally placing `D` on side `BC`
(`Wbtw ℝ B D C`) with `∠ A C B = π / 2`, `∠ B A C = θ`, `∠ A B D = θ`, and `0 < θ < π / 4` is
impossible. -/
theorem errata_fn1_no_d_on_bc {A B C D : P} {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 4)
    (hACB : ∠ A C B = Real.pi / 2) (hBAC : ∠ B A C = θ)
    (hBDC : Wbtw ℝ B D C) (hABD : ∠ A B D = θ) :
    False := by
  have hDB : D ≠ B := by
    rintro rfl
    rw [angle_self_right] at hABD
    linarith [Real.pi_pos]
  have hAC : A ≠ C := by
    rintro rfl
    rw [angle_self_right] at hBAC
    linarith [Real.pi_pos]
  have hBC : B ≠ C := by
    rintro rfl
    obtain ⟨a, -, ha⟩ := hBDC
    rw [AffineMap.lineMap_same] at ha
    exact hDB ha.symm
  have hABC : ∠ A B C = θ := by
    rw [← hBDC.angle_eq_right A hDB, hABD]
  have hsum := angle_add_angle_eq_pi_div_two_of_right hACB hAC hBC
  linarith [Real.pi_pos]

/-- Concrete planar witness at `θ = π / 6` showing non-vacuity of the Figure 3 configuration and
both Footnote 1 errata statements (`dist A B ≠ dist A D` and `¬Wbtw ℝ B D C`). -/
theorem errata_fn1_planar_witness :
    ∃ A B C D : EuclideanSpace ℝ (Fin 2),
      ∠ A C B = Real.pi / 2 ∧
        ∠ B A C = Real.pi / 6 ∧
        Sbtw ℝ A D C ∧
        dist A D = 1 ∧
        ∠ A B D = Real.pi / 6 ∧
        dist A B = 2 * Real.cos (Real.pi / 6) ∧
        1 < dist A B ∧
        dist A B ≠ dist A D ∧
        ¬Wbtw ℝ B D C := by
  have hpos : (0 : ℝ) < Real.pi / 6 := by positivity
  have hlt : Real.pi / 6 < Real.pi / 4 := by linarith [Real.pi_pos]
  obtain ⟨A, B, C, D, -, hACB, hBAC, hADC, hAD, hABD, -⟩ :=
    exists_fig3_configuration hpos hlt
  obtain ⟨hAB, h1, hne⟩ := errata_fn1_ab_ne_ad hpos hlt hACB hBAC hADC hABD hAD
  have hnot := errata_fn1_d_not_on_bc hpos hACB hBAC hADC
  exact ⟨A, B, C, D, hACB, hBAC, hADC, hAD, hABD, hAB, h1, hne, hnot⟩

end Footnote1AndErrata

section AreaIdentityAndThirdProof

variable {V : Type*} {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Noncollinearity of `{A, D, B}` in the Figure 2 configuration. -/
theorem fig2_not_collinear_adb {A B C : P} {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 4)
    (hACB : ∠ A C B = Real.pi / 2) (hBC_one : dist B C = 1) (hCBA : ∠ C B A = 2 * θ) :
    ¬Collinear ℝ ({A, EuclideanGeometry.angleBisectorPoint B A C, B} : Set P) := by
  intro hc
  obtain ⟨-, -, -, hnc_ABD, -⟩ := fig2_geometry hθ_pos hθ_lt hACB hBC_one hCBA
  exact hnc_ABD (hc.subset (by simp [Set.insert_subset_iff]))

/-- Section 5 coordinate-free area identity for triangle `ADB` in Figure 2 via
`Affine.Triangle.volume`:
`area(ADB) = (1 / 2) * dist B C * dist A D = (1 / 2) * dist A B * dist E D`. -/
theorem fig2_triangle_volume_eq {A B C : P} {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 4)
    (hACB : ∠ A C B = Real.pi / 2) (hBC_one : dist B C = 1) (hCBA : ∠ C B A = 2 * θ) :
    let D : P := EuclideanGeometry.angleBisectorPoint B A C
    let E : P := lineAltitudeFoot A D B
    let t : Affine.Triangle ℝ P :=
      ⟨![A, D, B], affineIndependent_iff_not_collinear_set.mpr
        (fig2_not_collinear_adb hθ_pos hθ_lt hACB hBC_one hCBA)⟩
    t.volume = (1 / 2) * dist B C * dist A D ∧
      t.volume = (1 / 2) * dist A B * dist E D := by
  intro D E t
  obtain ⟨-, hBC, -, hnc_ABD, hD, hE_sbtw, -, -, hBED, -, -, -, -, -, -, -, hED, -, -⟩ :=
    fig2_geometry hθ_pos hθ_lt hACB hBC_one hCBA
  have h1 : t.volume = (1 / 2) * dist B C * dist A D := by
    have hvol := t.volume_eq_mul_sin (i₁ := 2) (i₂ := 0) (i₃ := 1)
      (by decide) (by decide) (by decide)
    have hpts : t.points 2 = B ∧ t.points 0 = A ∧ t.points 1 = D := ⟨rfl, rfl, rfl⟩
    rw [hpts.1, hpts.2.1, hpts.2.2] at hvol
    have hBCA : ∠ B C A = Real.pi / 2 := by
      rw [EuclideanGeometry.angle_comm, hACB]
    have hsin := sin_angle_of_angle_eq_pi_div_two hBCA (Or.inl hBC)
    rw [EuclideanGeometry.angle_comm C A B, ← hD.angle_eq_right B] at hsin
    change Real.sin (∠ B A D) = dist B C / dist B A at hsin
    have hAB_ne : B ≠ A := by
      rintro rfl
      rw [angle_self_right] at hCBA
      linarith [Real.pi_pos]
    have hmul : dist B A * Real.sin (∠ B A D) = dist B C := by
      rw [hsin, mul_div_cancel₀ _ (dist_ne_zero.mpr hAB_ne)]
    calc
      t.volume = 2⁻¹ * (dist B A * Real.sin (∠ B A D)) * dist A D := by
        rw [hvol]
        ring
      _ = (1 / 2) * dist B C * dist A D := by
        rw [hmul]
        ring
  have h2 : t.volume = (1 / 2) * dist A B * dist E D := by
    have hvol := t.volume_eq_mul_sin (i₁ := 1) (i₂ := 2) (i₃ := 0)
      (by decide) (by decide) (by decide)
    have hpts : t.points 1 = D ∧ t.points 2 = B ∧ t.points 0 = A := ⟨rfl, rfl, rfl⟩
    rw [hpts.1, hpts.2.1, hpts.2.2] at hvol
    have hDEB : ∠ D E B = Real.pi / 2 := by
      rw [EuclideanGeometry.angle_comm, hBED]
    have hDE_ne : D ≠ E := by
      intro h
      have htan_pos := Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos (by linarith [Real.pi_pos])
      change dist E D = Real.tan θ at hED
      rw [h, dist_self] at hED
      exact htan_pos.ne' hED.symm
    have hsin := sin_angle_of_angle_eq_pi_div_two hDEB (Or.inl hDE_ne)
    have hEBD : ∠ E B D = ∠ D B A := by
      rw [EuclideanGeometry.angle_comm E B D]
      exact hE_sbtw.symm.angle_eq_right D
    rw [hEBD] at hsin
    have hDB_ne : D ≠ B := (ne₂₃_of_not_collinear hnc_ABD).symm
    have hmul : dist D B * Real.sin (∠ D B A) = dist E D := by
      rw [hsin, mul_div_cancel₀ _ (dist_ne_zero.mpr hDB_ne), dist_comm D E]
    calc
      t.volume = 2⁻¹ * dist B A * (dist D B * Real.sin (∠ D B A)) := by
        rw [hvol]
        ring
      _ = (1 / 2) * dist A B * dist E D := by
        rw [hmul, dist_comm B A]
        ring
  exact ⟨h1, h2⟩

/-- Section 5 planar oriented area of triangle `ADB` in Figure 2 using `Polygon.signedArea` and
`EuclideanGeometry.stdPlaneOrientation`. -/
theorem fig2_planar_signedArea_eq {A B C : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 4)
    (hACB : ∠ A C B = Real.pi / 2) (hBC_one : dist B C = 1) (hCBA : ∠ C B A = 2 * θ) :
    let D : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.angleBisectorPoint B A C
    let E : EuclideanSpace ℝ (Fin 2) := lineAltitudeFoot A D B
    let poly : Polygon (EuclideanSpace ℝ (Fin 2)) 3 := ⟨![A, D, B]⟩
    |poly.signedArea EuclideanGeometry.stdPlaneOrientation| = (1 / 2) * dist B C * dist A D ∧
      |poly.signedArea EuclideanGeometry.stdPlaneOrientation| =
        (1 / 2) * dist A B * dist E D := by
  intro D E poly
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨![A, D, B], affineIndependent_iff_not_collinear_set.mpr
      (fig2_not_collinear_adb hθ_pos hθ_lt hACB hBC_one hCBA)⟩
  have hpoly : t.toPolygon = poly := rfl
  rw [← hpoly, t.abs_signedArea_toPolygon_eq_volume EuclideanGeometry.stdPlaneOrientation]
  exact fig2_triangle_volume_eq hθ_pos hθ_lt hACB hBC_one hCBA

/-- Section 5 Figure 2 derivation of `tan θ = sin (2 * θ) / (1 + cos (2 * θ))` from the area
identity `(1 / 2) * dist B C * dist A D = (1 / 2) * dist A B * dist E D`, without invoking
double-angle formulas or `sin² + cos² = 1`. -/
theorem tan_eq_sin_two_mul_div_one_add_cos_two_mul_from_fig2 {A B C : P} {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 4)
    (hACB : ∠ A C B = Real.pi / 2) (hBC_one : dist B C = 1) (hCBA : ∠ C B A = 2 * θ) :
    let D : P := EuclideanGeometry.angleBisectorPoint B A C
    dist A C = Real.tan (2 * θ) ∧
      dist A B = 1 / Real.cos (2 * θ) ∧
      dist A D = Real.tan (2 * θ) - Real.tan θ ∧
      Real.tan θ / Real.cos (2 * θ) = Real.tan (2 * θ) - Real.tan θ ∧
      Real.tan θ = Real.sin (2 * θ) / (1 + Real.cos (2 * θ)) := by
  intro D
  obtain ⟨-, hBC, -, -, hD, -, -, -, -, -, -, -, hCD, -, -, -, hED, -, -⟩ :=
    fig2_geometry hθ_pos hθ_lt hACB hBC_one hCBA
  have hAC_tan : dist A C = Real.tan (2 * θ) := by
    have htan := tan_angle_of_angle_eq_pi_div_two hACB
    rw [hCBA, hBC_one, div_one] at htan
    exact htan.symm
  have hAB_cos : dist A B = 1 / Real.cos (2 * θ) := by
    have hdiv := dist_div_cos_angle_of_angle_eq_pi_div_two hACB (Or.inr hBC)
    rw [hCBA, hBC_one] at hdiv
    exact hdiv.symm
  have hAD_sub : dist A D = Real.tan (2 * θ) - Real.tan θ := by
    have hsum := dist_eq_add_dist_of_angle_eq_pi hD.angle₁₂₃_eq_pi
    rw [hAC_tan, hCD] at hsum
    linarith
  obtain ⟨hv1, hv2⟩ := fig2_triangle_volume_eq hθ_pos hθ_lt hACB hBC_one hCBA
  have harea : Real.tan θ / Real.cos (2 * θ) = Real.tan (2 * θ) - Real.tan θ := by
    have heq := hv2.symm.trans hv1
    rw [hBC_one, hAD_sub, hAB_cos, hED] at heq
    calc
      Real.tan θ / Real.cos (2 * θ) = 2 * (1 / 2 * (1 / Real.cos (2 * θ)) * Real.tan θ) := by
        ring
      _ = 2 * (1 / 2 * 1 * (Real.tan (2 * θ) - Real.tan θ)) := by rw [heq]
      _ = Real.tan (2 * θ) - Real.tan θ := by ring
  have hcos2_pos : 0 < Real.cos (2 * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hone_add_ne : 1 + Real.cos (2 * θ) ≠ 0 := by linarith
  have hident : Real.tan θ = Real.sin (2 * θ) / (1 + Real.cos (2 * θ)) := by
    rw [Real.tan_eq_sin_div_cos (2 * θ)] at harea
    have hmul : Real.tan θ * (1 + Real.cos (2 * θ)) = Real.sin (2 * θ) := by
      have hcleared : Real.tan θ = Real.sin (2 * θ) - Real.tan θ * Real.cos (2 * θ) := by
        calc
          Real.tan θ = (Real.tan θ / Real.cos (2 * θ)) * Real.cos (2 * θ) := by
            rw [div_mul_cancel₀ _ hcos2_pos.ne']
          _ = (Real.sin (2 * θ) / Real.cos (2 * θ) - Real.tan θ) * Real.cos (2 * θ) := by
            rw [harea]
          _ = Real.sin (2 * θ) - Real.tan θ * Real.cos (2 * θ) := by
            field_simp [hcos2_pos.ne']
      linarith
    exact (eq_div_iff hone_add_ne).mpr hmul
  exact ⟨hAC_tan, hAB_cos, hAD_sub, harea, hident⟩

/-- Half-angle tangent identity `tan θ = sin (2 * θ) / (1 + cos (2 * θ))` for `0 < θ < π / 4`,
proved from the Section 5 Figure 2 area derivation. -/
theorem tan_eq_sin_two_mul_div_one_add_cos_two_mul {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 4) :
    Real.tan θ = Real.sin (2 * θ) / (1 + Real.cos (2 * θ)) := by
  obtain ⟨A, B, C, -, -, hACB, hBC_one, hCBA, -⟩ :=
    exists_fig2_configuration hθ_pos hθ_lt
  exact (tan_eq_sin_two_mul_div_one_add_cos_two_mul_from_fig2
    hθ_pos hθ_lt hACB hBC_one hCBA).2.2.2.2

/-- Algebraic step of the Third Proof: clearing denominators in
`(c - b) / a = (a / c) / (1 + b / c)` for `0 < a`, `0 < c`, `0 < b + c` yields
`c ^ 2 = a ^ 2 + b ^ 2`. -/
theorem pythagorean_third_proof_alg {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (hbc : 0 < b + c)
    (heq : (c - b) / a = (a / c) / (1 + b / c)) :
    c ^ 2 = a ^ 2 + b ^ 2 := by
  have h1 : 1 + b / c ≠ 0 := by
    have hdiv : 1 + b / c = (b + c) / c := by
      field_simp [hc.ne']
      ring
    rw [hdiv]
    exact div_ne_zero hbc.ne' hc.ne'
  have hcb : c + b ≠ 0 := by linarith
  have hmul : (c - b) * (c + b) = a * a := by
    calc
      (c - b) * (c + b) = ((c - b) / a) * a * c * (1 + b / c) := by
        field_simp [ha.ne', hc.ne']
      _ = ((a / c) / (1 + b / c)) * a * c * (1 + b / c) := by rw [heq]
      _ = a * a := by
        field_simp [hc.ne', h1, hcb]
  linarith

/-- Third Proof of the Pythagorean Theorem on the Figure 1 isosceles configuration:
given isosceles `ABD` with `dist A B = dist A D`, `∠ B A D < π / 2`, noncollinear `A, B, D`, and
perpendicular foot `C = lineAltitudeFoot A B D`, derives `sin (2 * θ) = a / c`,
`cos (2 * θ) = b / c`, `tan θ = (c - b) / a`, substitutes into
`tan θ = sin (2 * θ) / (1 + cos (2 * θ))`, and concludes `c ^ 2 = a ^ 2 + b ^ 2` without invoking
Mathlib's Pythagorean theorem. -/
theorem pythagorean_third_proof_of_fig1 {A B C D : P}
    (hAB_AD : dist A B = dist A D) (hBAD : ∠ B A D < Real.pi / 2)
    (hnc : ¬Collinear ℝ ({A, B, D} : Set P)) (hC : C = lineAltitudeFoot A B D) :
    let θ : ℝ := ∠ B A D / 2
    0 < θ ∧ θ < Real.pi / 4 ∧
      ∠ A C B = Real.pi / 2 ∧ ∠ B C D = Real.pi / 2 ∧ Sbtw ℝ A C D ∧
      ∠ B A C = 2 * θ ∧ ∠ D B C = θ ∧ dist C D = dist A B - dist C A ∧
      Real.sin (2 * θ) = dist B C / dist A B ∧
      Real.cos (2 * θ) = dist C A / dist A B ∧
      Real.tan θ = (dist A B - dist C A) / dist B C ∧
      (dist A B - dist C A) / dist B C =
        (dist B C / dist A B) / (1 + dist C A / dist A B) ∧
      dist A B ^ 2 = dist B C ^ 2 + dist C A ^ 2 := by
  intro θ
  have hnc_BAD : ¬Collinear ℝ ({B, A, D} : Set P) := by
    intro hc
    exact hnc (hc.subset (by simp [Set.insert_subset_iff]))
  have hBAD_pos : 0 < ∠ B A D := angle_pos_of_not_collinear hnc_BAD
  have hθ_pos : 0 < θ := by
    dsimp [θ]
    linarith
  have hθ_lt : θ < Real.pi / 4 := by
    dsimp [θ]
    linarith
  have hADB_ABD : ∠ A D B = ∠ A B D := (angle_eq_angle_of_dist_eq hAB_AD).symm
  have hsum_ABD := angle_add_angle_add_angle_eq_pi D (ne₁₂_of_not_collinear hnc).symm
  rw [EuclideanGeometry.angle_comm B D A, EuclideanGeometry.angle_comm D A B] at hsum_ABD
  have hADB_eq : ∠ A D B = Real.pi / 2 - θ := by
    dsimp [θ]
    linarith
  have hADB_lt : ∠ A D B < Real.pi / 2 := by
    rw [hADB_eq]
    linarith
  obtain ⟨hSbtw, hACB, hBCD, hAC, hCD_ne, hBC, -, hnc_DBC, hBAC_eq, hBDC_eq, hdist_sum⟩ :=
    sbtw_orthogonalProjection_of_acute hnc hBAD hADB_lt
  rw [← hC] at hSbtw hACB hBCD hAC hCD_ne hBC hnc_DBC hBAC_eq hBDC_eq hdist_sum
  have hBAC_2θ : ∠ B A C = 2 * θ := by
    dsimp [θ]
    linarith
  have hDBC_θ : ∠ D B C = θ := by
    have hsum_DBC := angle_add_angle_eq_pi_div_two_of_right hBCD hBC hCD_ne.symm
    rw [hBDC_eq, hADB_eq] at hsum_DBC
    linarith
  have hCD_sub : dist C D = dist A B - dist C A := by
    rw [hAB_AD, dist_comm C A]
    linarith
  have hsin_2θ : Real.sin (2 * θ) = dist B C / dist A B := by
    have hBCA : ∠ B C A = Real.pi / 2 := by
      rw [EuclideanGeometry.angle_comm, hACB]
    have hsin := sin_angle_of_angle_eq_pi_div_two hBCA (Or.inl hBC)
    rw [EuclideanGeometry.angle_comm C A B, hBAC_2θ, dist_comm B A] at hsin
    exact hsin
  have hcos_2θ : Real.cos (2 * θ) = dist C A / dist A B := by
    have hBCA : ∠ B C A = Real.pi / 2 := by
      rw [EuclideanGeometry.angle_comm, hACB]
    have hcos := cos_angle_of_angle_eq_pi_div_two hBCA
    rw [EuclideanGeometry.angle_comm C A B, hBAC_2θ, dist_comm A C, dist_comm B A] at hcos
    exact hcos
  have htan_θ : Real.tan θ = (dist A B - dist C A) / dist B C := by
    have hDCB : ∠ D C B = Real.pi / 2 := by
      rw [EuclideanGeometry.angle_comm, hBCD]
    have htan := tan_angle_of_angle_eq_pi_div_two hDCB
    rw [EuclideanGeometry.angle_comm C B D, hDBC_θ, dist_comm D C, hCD_sub] at htan
    exact htan
  have hident := tan_eq_sin_two_mul_div_one_add_cos_two_mul hθ_pos hθ_lt
  have hsub_eq : (dist A B - dist C A) / dist B C =
      (dist B C / dist A B) / (1 + dist C A / dist A B) := by
    rw [← htan_θ, ← hsin_2θ, ← hcos_2θ]
    exact hident
  have ha_pos : 0 < dist B C := dist_pos.mpr hBC
  have hb_pos : 0 < dist C A := dist_pos.mpr hAC.symm
  have hc_pos : 0 < dist A B := dist_pos.mpr (ne₁₂_of_not_collinear hnc)
  have hpyth := pythagorean_third_proof_alg ha_pos hc_pos (add_pos hb_pos hc_pos) hsub_eq
  exact ⟨hθ_pos, hθ_lt, hACB, hBCD, hSbtw, hBAC_2θ, hDBC_θ, hCD_sub, hsin_2θ, hcos_2θ,
    htan_θ, hsub_eq, hpyth⟩

/-- Third Proof of the Pythagorean Theorem for an arbitrary nondegenerate right triangle `ABC`
(`∠ A C B = π / 2`, `A ≠ C`, `B ≠ C`): extends leg `AC` to `D` with `dist A D = dist A B`
using `dist_lt_hypotenuse_of_right`, verifies `C = lineAltitudeFoot A B D`, and applies the
Section 5 Figure 1 derivation without invoking Mathlib's Pythagorean theorem. -/
theorem pythagorean_third_proof {A B C : P} (hC : ∠ A C B = Real.pi / 2)
    (hAC : A ≠ C) (hBC : B ≠ C) :
    dist A B ^ 2 = dist B C ^ 2 + dist C A ^ 2 := by
  have hnc : ¬Collinear ℝ ({A, B, C} : Set P) :=
    not_collinear_of_angle_eq_pi_div_two hC hAC hBC
  have hb_pos : 0 < dist C A := dist_pos.mpr hAC.symm
  have hc_pos : 0 < dist A B := dist_pos.mpr (ne₁₂_of_not_collinear hnc)
  have hCA_lt_AB : dist C A < dist A B := (dist_lt_hypotenuse_of_right hC hAC hBC).1
  let b : ℝ := dist C A
  let c : ℝ := dist A B
  let D : P := AffineMap.lineMap A C (c / b)
  have hcb_pos : 0 < c / b := div_pos hc_pos hb_pos
  have hDvsub : D -ᵥ A = (c / b) • (C -ᵥ A) := by
    simp only [D, AffineMap.lineMap_apply, vadd_vsub]
  have hAD_ne : A ≠ D := by
    intro h
    have h0 : D -ᵥ A = (0 : V) := vsub_eq_zero_iff_eq.mpr h.symm
    rw [hDvsub, smul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact hcb_pos.ne' h0
    · exact hAC (vsub_eq_zero_iff_eq.mp h0).symm
  have hAB_AD : dist A B = dist A D := by
    rw [dist_comm A D, dist_eq_norm_vsub V D A, hDvsub, norm_smul, Real.norm_of_nonneg hcb_pos.le,
      ← dist_eq_norm_vsub V C A]
    change c = (c / b) * b
    rw [div_mul_cancel₀ _ hb_pos.ne']
  have hC_lineMap : C = AffineMap.lineMap A D (b / c) := by
    have hmul : b / c * (c / b) = 1 := by
      rw [div_mul_div_comm, mul_comm b c, div_self (mul_ne_zero hc_pos.ne' hb_pos.ne')]
    rw [AffineMap.lineMap_apply, hDvsub, smul_smul, hmul, one_smul, vsub_vadd]
  have hSbtw : Sbtw ℝ A C D := by
    rw [hC_lineMap, sbtw_lineMap_iff]
    exact ⟨hAD_ne, div_pos hb_pos hc_pos, (div_lt_one hc_pos).mpr hCA_lt_AB⟩
  have hnc_ABD : ¬Collinear ℝ ({A, B, D} : Set P) := by
    intro hc
    have hC_mem : C ∈ affineSpan ℝ ({A, B, D} : Set P) := by
      have hle : line[ℝ, A, D] ≤ affineSpan ℝ ({A, B, D} : Set P) := by
        refine affineSpan_mono ℝ ?_
        simp [Set.insert_subset_iff]
      rw [hC_lineMap]
      exact hle (AffineMap.lineMap_mem_affineSpan_pair (b / c) A D)
    have hc_ins : Collinear ℝ (insert C ({A, B, D} : Set P)) :=
      (collinear_insert_iff_of_mem_affineSpan hC_mem).mpr hc
    exact hnc (hc_ins.subset (by simp [Set.insert_subset_iff]))
  have hBAD_lt : ∠ B A D < Real.pi / 2 := by
    rw [← hSbtw.angle_eq_right B]
    exact (angle_pos_and_lt_pi_div_two_of_right hC hAC hBC).2.1
  have hC_foot : C = lineAltitudeFoot A B D := by
    rw [lineAltitudeFoot_eq_lineMap hAD_ne]
    have horth : ⟪B -ᵥ C, C -ᵥ A⟫ = 0 := by
      have hinner := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two
        (A -ᵥ C) (B -ᵥ C)).mpr hC
      rw [← neg_vsub_eq_vsub_rev C A, inner_neg_left, neg_eq_zero, real_inner_comm] at hinner
      exact hinner
    have hnum : ⟪B -ᵥ A, D -ᵥ A⟫ = (c / b) * b ^ 2 := by
      have hsub : B -ᵥ A = (B -ᵥ C) + (C -ᵥ A) := (vsub_add_vsub_cancel B C A).symm
      rw [hsub, hDvsub, inner_smul_right, inner_add_left, horth, zero_add,
        real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V C A]
    have hden : ‖D -ᵥ A‖ ^ 2 = (c / b) ^ 2 * b ^ 2 := by
      rw [hDvsub, norm_smul, Real.norm_of_nonneg hcb_pos.le, mul_pow, ← dist_eq_norm_vsub V C A]
    have hratio : ⟪B -ᵥ A, D -ᵥ A⟫ / ‖D -ᵥ A‖ ^ 2 = b / c := by
      rw [hnum, hden]
      field_simp [hb_pos.ne', hc_pos.ne']
    rw [hratio, ← hC_lineMap]
  exact (pythagorean_third_proof_of_fig1 hAB_AD hBAD_lt hnc_ABD hC_foot).2.2.2.2.2.2.2.2.2.2.2.2

end AreaIdentityAndThirdProof

end Papers.arxiv_2506_06304
