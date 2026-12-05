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

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
public import Papers.arxiv_2506_06304.EuclideanAltitude

import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Geometry.Euclidean.Triangle
import Papers.arxiv_2506_06304.DoubleAngleAndThirdProof
import Papers.arxiv_2506_06304.FirstSecondProofs

/-!
# Exercise: Figure 8 Construction, Sum-to-Product, and Third Pythagorean Derivation

Formalization of the Exercise section of Kise, Uehara, and Shinzato,
"Trigonometric Ratios Can Prove the Pythagorean Theorem" (`arXiv:2506.06304v1`). All results use
only standard Lean axioms and do not invoke Mathlib's Pythagorean theorem or
`Real.sin_sq_add_cos_sq`.

## Main declarations

* `exists_fig8_configuration`, `fig8_geometry`: Explicit planar construction of the Figure 8
  configuration in `EuclideanSpace ℝ (Fin 2)` for every `θ ∈ (0, π / 6)` and derived angle and
  side-length identities (`AE = EB = cos θ`, `DE = sin θ`, `BF`, `DF`).
* `exercise_part1`: Derivation of `dist B F = sin (2 * θ) / sin (3 * θ)` and
  `dist D F = sin θ / sin (3 * θ)` via the law of sines in triangle `DBF`.
* `exercise_part2_from_fig8`, `exercise_part2`: Proof of
  `sin (3 * θ) + sin θ = 2 * cos θ * sin (2 * θ)` for `0 < θ < π / 6` via `exercise_part1` and
  the law of sines in triangle `ABF`.
* `exercise_part3_alg`, `exercise_part3_of_fig1`, `exercise_part3_of_rightTriangle`: Part (3)
  derivation of `c ^ 2 = a ^ 2 + b ^ 2` from `sin (2 * θ) = a / c`, `cos (2 * θ) = b / c`, and
  `tan θ = (c - b) / a` via `tan θ = sin (2 * θ) / (1 + cos (2 * θ))`, applied to Figure 1 and to
  arbitrary nondegenerate right triangles.
* `fig8_pi_div_12_witness`: Concrete planar witness at `θ = π / 12` demonstrating joint
  satisfiability of the Figure 8 hypotheses and explicit lengths `BC = 1 / 2`, `CD = √3 / 2`, and
  `BF = √2 / 2`.

## Source correspondence

* `pythagorean_maa_eng.tex` (`arXiv:2506.06304v1`):
  - Exercise: `exists_fig8_configuration`, `fig8_geometry`, `exercise_part1`,
    `exercise_part2_from_fig8`, `exercise_part2`, `exercise_part3_alg`, `exercise_part3_of_fig1`,
    `exercise_part3_of_rightTriangle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_06304

open AffineSubspace EuclideanGeometry InnerProductGeometry
open scoped EuclideanGeometry Real RealInnerProductSpace

section ExerciseFig8

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Exercise Part (1): in the Figure 8 configuration (`0 < θ < π / 6`,
`Sbtw ℝ D F C`, `dist B D = 1`, `∠ D B F = θ`, `∠ B D F = 2 * θ`, `∠ B F C = 3 * θ`), the law of
sines in triangle `DBF` yields `dist B F = Real.sin (2 * θ) / Real.sin (3 * θ)` and
`dist D F = Real.sin θ / Real.sin (3 * θ)`. -/
theorem exercise_part1 {B C D F : P} {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 6)
    (hDFC : Sbtw ℝ D F C) (hBD : dist B D = 1)
    (hDBF : ∠ D B F = θ) (hBDF : ∠ B D F = 2 * θ) (hBFC : ∠ B F C = 3 * θ) :
    dist B F = Real.sin (2 * θ) / Real.sin (3 * θ) ∧
      dist D F = Real.sin θ / Real.sin (3 * θ) := by
  have hsin3_pos : 0 < Real.sin (3 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hBFD : ∠ B F D = Real.pi - 3 * θ := by
    have hpi : ∠ D F C = Real.pi := hDFC.angle₁₂₃_eq_pi
    have hadd := InnerProductGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (B -ᵥ F) hpi
    change ∠ D F B + ∠ C F B = Real.pi at hadd
    rw [EuclideanGeometry.angle_comm D F B, EuclideanGeometry.angle_comm C F B, hBFC] at hadd
    linarith
  have hsin_BFD : Real.sin (∠ B F D) = Real.sin (3 * θ) := by
    rw [hBFD, Real.sin_pi_sub]
  have hBF : dist B F = Real.sin (2 * θ) / Real.sin (3 * θ) := by
    have hlaw := sin_angle_mul_dist_eq_sin_angle_mul_dist F D B
    rw [EuclideanGeometry.angle_comm F D B, hBDF, dist_comm D B, hBD, mul_one, hsin_BFD] at hlaw
    exact (eq_div_iff hsin3_pos.ne').mpr (by linarith)
  have hDF : dist D F = Real.sin θ / Real.sin (3 * θ) := by
    have hlaw := sin_angle_mul_dist_eq_sin_angle_mul_dist B F D
    rw [hBFD, Real.sin_pi_sub, dist_comm F D, hDBF, dist_comm D B, hBD, mul_one] at hlaw
    exact (eq_div_iff hsin3_pos.ne').mpr (by linarith)
  exact ⟨hBF, hDF⟩

/-- Exercise Part (2): from the Figure 8 assumptions, combining `exercise_part1`
with the law of sines in triangle `ABF` establishes
`Real.sin (3 * θ) + Real.sin θ = 2 * Real.cos θ * Real.sin (2 * θ)`. -/
theorem exercise_part2_from_fig8 {A B C D F : P} {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 6)
    (hADF : Sbtw ℝ A D F) (hDFC : Sbtw ℝ D F C)
    (hAD : dist A D = 1) (hBD : dist B D = 1)
    (hABD : ∠ A B D = θ) (hDBF : ∠ D B F = θ)
    (hBDF : ∠ B D F = 2 * θ) (hBFC : ∠ B F C = 3 * θ)
    (hAB : dist A B = 2 * Real.cos θ) :
    Real.sin (3 * θ) + Real.sin θ = 2 * Real.cos θ * Real.sin (2 * θ) := by
  have hsin3_pos : 0 < Real.sin (3 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  obtain ⟨_, hDF⟩ := exercise_part1 hθ₀ hθ₁ hDFC hBD hDBF hBDF hBFC
  have hAF : dist A F = 1 + Real.sin θ / Real.sin (3 * θ) := by
    have hsum := dist_eq_add_dist_of_angle_eq_pi hADF.angle₁₂₃_eq_pi
    rw [hAD, dist_comm F D, hDF] at hsum
    exact hsum
  have hABF : ∠ A B F = 2 * θ := by
    have hadd := angle_add_angle_eq_of_sbtw hADF (p := B)
    rw [hABD, hDBF] at hadd
    linarith
  have hBFA : ∠ B F A = Real.pi - 3 * θ := by
    have hadd := InnerProductGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (B -ᵥ F)
      hDFC.angle₁₂₃_eq_pi
    change ∠ D F B + ∠ C F B = Real.pi at hadd
    rw [EuclideanGeometry.angle_comm D F B, EuclideanGeometry.angle_comm C F B, hBFC,
      hADF.symm.angle_eq_right B] at hadd
    linarith
  have hlaw := sin_angle_mul_dist_eq_sin_angle_mul_dist B F A
  rw [hBFA, Real.sin_pi_sub, dist_comm F A, hAF, hABF, hAB] at hlaw
  have hcleared : Real.sin (3 * θ) * (1 + Real.sin θ / Real.sin (3 * θ)) =
      Real.sin (3 * θ) + Real.sin θ := by
    field_simp [hsin3_pos.ne']
  linarith

/-- Explicit planar construction of the Figure 8 configuration in `EuclideanSpace ℝ (Fin 2)` for
every `θ ∈ (0, π / 6)`, reusing `exists_fig3_configuration` and placing `F` on segment `DC` at
distance `Real.sin (2 * θ) / Real.tan (3 * θ)` from `C`. Constructed without invoking Mathlib's
Pythagorean theorem or `Real.sin_sq_add_cos_sq`. -/
theorem exists_fig8_configuration {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 6) :
    ∃ A B C D E F : EuclideanSpace ℝ (Fin 2),
      ∠ A C B = Real.pi / 2 ∧
        ∠ B A C = θ ∧
        Sbtw ℝ A D F ∧
        Sbtw ℝ D F C ∧
        dist A D = 1 ∧
        dist B D = 1 ∧
        ∠ A B D = θ ∧
        ∠ D B F = θ ∧
        ∠ B D F = 2 * θ ∧
        ∠ B F C = 3 * θ ∧
        E = lineAltitudeFoot A D B ∧
        ∠ A E D = Real.pi / 2 ∧
        dist A B = 2 * Real.cos θ ∧
        dist B C = Real.sin (2 * θ) ∧
        dist C D = Real.cos (2 * θ) := by
  have hθ_lt_pi4 : θ < Real.pi / 4 := by linarith [Real.pi_pos]
  obtain ⟨A, B, C, D, E, hACB, hBAC, hADC, hAD, hABD, hE⟩ :=
    exists_fig3_configuration hθ₀ hθ_lt_pi4
  obtain ⟨_, hAED_foot, _, _, hBD, hBDC, hBC, hCD, _, _, hAB, _⟩ :=
    sin_cos_two_mul_from_fig3 hθ₀ hθ_lt_pi4 hACB hBAC hADC hAD hABD
  have hAED : ∠ A E D = Real.pi / 2 := by
    rw [hE]
    exact hAED_foot
  have hcos2_pos : 0 < Real.cos (2 * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have htan2_pos : 0 < Real.tan (2 * θ) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith [Real.pi_pos])
  have htan3_pos : 0 < Real.tan (3 * θ) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have htan_lt : Real.tan (2 * θ) < Real.tan (3 * θ) :=
    Real.strictMonoOn_tan ⟨by linarith, by linarith [Real.pi_pos]⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  let u : ℝ := Real.sin (2 * θ) / (Real.cos (2 * θ) * Real.tan (3 * θ))
  have hu_eq : u = Real.tan (2 * θ) / Real.tan (3 * θ) := by
    dsimp [u]
    rw [Real.tan_eq_sin_div_cos (2 * θ), div_div, mul_comm (Real.cos (2 * θ)) (Real.tan (3 * θ))]
  have hu_pos : 0 < u := by
    rw [hu_eq]
    exact div_pos htan2_pos htan3_pos
  have hu_lt : u < 1 := by
    rw [hu_eq]
    exact (div_lt_one htan3_pos).mpr htan_lt
  let F : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap C D u
  have hCD_ne : C ≠ D := hADC.ne_right.symm
  have hCFD : Sbtw ℝ C F D := sbtw_lineMap_iff.mpr ⟨hCD_ne, hu_pos, hu_lt⟩
  have hDFC : Sbtw ℝ D F C := hCFD.symm
  have hADF : Sbtw ℝ A D F := hADC.trans_right_left hDFC
  have hCF_dist : dist C F = Real.sin (2 * θ) / Real.tan (3 * θ) := by
    dsimp [F]
    rw [dist_comm C (AffineMap.lineMap C D u), dist_lineMap_left, Real.norm_of_nonneg hu_pos.le,
      hCD]
    dsimp [u]
    field_simp [hcos2_pos.ne', htan3_pos.ne']
  have hBCF : ∠ B C F = Real.pi / 2 := by
    rw [EuclideanGeometry.angle_comm B C F, hDFC.symm.angle_eq_left B, hADC.symm.angle_eq_left B,
      hACB]
  have hFC_ne : F ≠ C := hDFC.ne_right
  have hsin2_pos : 0 < Real.sin (2 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hBFC : ∠ B F C = 3 * θ := by
    rw [EuclideanGeometry.angle_comm, angle_eq_arctan_of_angle_eq_pi_div_two hBCF hFC_ne,
      dist_comm F C, hBC, hCF_dist]
    have hdiv : Real.sin (2 * θ) / (Real.sin (2 * θ) / Real.tan (3 * θ)) = Real.tan (3 * θ) := by
      field_simp [hsin2_pos.ne', htan3_pos.ne']
    rw [hdiv]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith)
  have hBDF : ∠ B D F = 2 * θ := by
    rw [hDFC.angle_eq_right B, hBDC]
  have hDBF : ∠ D B F = θ := by
    have hsum := angle_add_angle_add_angle_eq_pi B hDFC.left_ne
    have hBFD : ∠ B F D = Real.pi - 3 * θ := by
      have hadd := InnerProductGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (B -ᵥ F)
        hDFC.angle₁₂₃_eq_pi
      change ∠ D F B + ∠ C F B = Real.pi at hadd
      rw [EuclideanGeometry.angle_comm D F B, EuclideanGeometry.angle_comm C F B, hBFC] at hadd
      linarith
    rw [EuclideanGeometry.angle_comm F D B, hBDF, hBFD] at hsum
    linarith
  exact ⟨A, B, C, D, E, F, hACB, hBAC, hADF, hDFC, hAD, hBD, hABD, hDBF, hBDF, hBFC, hE, hAED,
    hAB, hBC, hCD⟩

/-- Derived geometric identities of the Figure 8 configuration, including all
edge and altitude-segment labels `AE = EB = cos θ`, `DE = sin θ`, `BC = sin (2 * θ)`,
`CD = cos (2 * θ)`, `BF = sin (2 * θ) / sin (3 * θ)`, and `DF = sin θ / sin (3 * θ)`. -/
theorem fig8_geometry {A B C D F : P} {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 6)
    (hACB : ∠ A C B = Real.pi / 2) (hBAC : ∠ B A C = θ)
    (hADF : Sbtw ℝ A D F) (hDFC : Sbtw ℝ D F C)
    (hAD : dist A D = 1) (hABD : ∠ A B D = θ) (hDBF : ∠ D B F = θ) :
    let E : P := lineAltitudeFoot A D B
    Sbtw ℝ A D C ∧ Sbtw ℝ A F C ∧ Sbtw ℝ A E B ∧
      ∠ A E D = Real.pi / 2 ∧ ∠ B E D = Real.pi / 2 ∧
      dist B D = 1 ∧ ∠ B D F = 2 * θ ∧ ∠ B F C = 3 * θ ∧
      dist A E = Real.cos θ ∧ dist E B = Real.cos θ ∧
      dist A B = 2 * Real.cos θ ∧ dist D E = Real.sin θ ∧
      dist B C = Real.sin (2 * θ) ∧ dist C D = Real.cos (2 * θ) ∧
      dist B F = Real.sin (2 * θ) / Real.sin (3 * θ) ∧
      dist D F = Real.sin θ / Real.sin (3 * θ) := by
  intro E
  have hθ_lt_pi4 : θ < Real.pi / 4 := by linarith [Real.pi_pos]
  have hADC : Sbtw ℝ A D C := hADF.trans_expand_left hDFC
  have hAFC : Sbtw ℝ A F C := hADF.trans_expand_right hDFC
  obtain ⟨hE_sbtw, hAED, hBED, _, hBD, hBDC, hBC, hCD, hAE, hEB, hAB, _⟩ :=
    sin_cos_two_mul_from_fig3 hθ₀ hθ_lt_pi4 hACB hBAC hADC hAD hABD
  have hBDF : ∠ B D F = 2 * θ := by
    rw [hDFC.angle_eq_right B, hBDC]
  have hBFC : ∠ B F C = 3 * θ := by
    have hsum := angle_add_angle_add_angle_eq_pi B hDFC.left_ne
    have hBFD : ∠ B F D = Real.pi - 3 * θ := by
      rw [EuclideanGeometry.angle_comm F D B, hBDF, hDBF] at hsum
      linarith
    have hadd := InnerProductGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (B -ᵥ F)
      hDFC.angle₁₂₃_eq_pi
    change ∠ D F B + ∠ C F B = Real.pi at hadd
    rw [EuclideanGeometry.angle_comm D F B, EuclideanGeometry.angle_comm C F B, hBFD] at hadd
    linarith
  have hDE : dist D E = Real.sin θ := by
    have hDEA : ∠ D E A = Real.pi / 2 := by
      rw [EuclideanGeometry.angle_comm]
      exact hAED
    have hsin := sin_angle_of_angle_eq_pi_div_two hDEA (Or.inr hE_sbtw.left_ne)
    have hEAD : ∠ E A D = θ := by
      rw [EuclideanGeometry.angle_comm, hE_sbtw.angle_eq_right D,
        EuclideanGeometry.angle_comm D A B, hADC.angle_eq_right B, hBAC]
    rw [hEAD, dist_comm D A, hAD, div_one] at hsin
    exact hsin.symm
  obtain ⟨hBF, hDF⟩ := exercise_part1 hθ₀ hθ₁ hDFC hBD hDBF hBDF hBFC
  exact ⟨hADC, hAFC, hE_sbtw, hAED, hBED, hBD, hBDF, hBFC, hAE, hEB, hAB, hDE, hBC, hCD,
    hBF, hDF⟩

/-- Exercise Part (2): `Real.sin (3 * θ) + Real.sin θ = 2 * Real.cos θ *
Real.sin (2 * θ)` for all `0 < θ < π / 6`, proved via `exists_fig8_configuration` and
`exercise_part2_from_fig8`. -/
theorem exercise_part2 {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 6) :
    Real.sin (3 * θ) + Real.sin θ = 2 * Real.cos θ * Real.sin (2 * θ) := by
  obtain ⟨A, B, C, D, E, F, _, _, hADF, hDFC, hAD, hBD, hABD, hDBF, hBDF, hBFC,
    _, _, hAB, _⟩ := exists_fig8_configuration hθ₀ hθ₁
  exact exercise_part2_from_fig8 hθ₀ hθ₁ hADF hDFC hAD hBD hABD hDBF hBDF hBFC hAB

end ExerciseFig8

section ExercisePart3

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Exercise Part (3), algebraic step: for `0 < θ < π / 4` (in
particular for `0 < θ < π / 6` as in Fig. 8), substituting `Real.sin (2 * θ) = a / c`,
`Real.cos (2 * θ) = b / c`, and `Real.tan θ = (c - b) / a` into
`Real.tan θ = Real.sin (2 * θ) / (1 + Real.cos (2 * θ))` yields `c ^ 2 = a ^ 2 + b ^ 2` without
invoking Mathlib's Pythagorean theorem or `Real.sin_sq_add_cos_sq`. -/
theorem exercise_part3_alg {a b c θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 4)
    (ha : 0 < a) (hc : 0 < c) (hbc : 0 < b + c)
    (hsin : Real.sin (2 * θ) = a / c)
    (hcos : Real.cos (2 * θ) = b / c)
    (htan : Real.tan θ = (c - b) / a) :
    c ^ 2 = a ^ 2 + b ^ 2 := by
  have hident := tan_eq_sin_two_mul_div_one_add_cos_two_mul hθ₀ hθ₁
  rw [htan, hsin, hcos] at hident
  exact pythagorean_third_proof_alg ha hc hbc hident

/-- Exercise Part (3) on the Figure 1 isosceles triangle `ABD` (`dist A B = dist A D`,
`∠ B A D < π / 2`, `C = lineAltitudeFoot A B D`, `θ = ∠ B A D / 2`): derives
`Real.sin (2 * θ) = dist B C / dist A B`, `Real.cos (2 * θ) = dist C A / dist A B`,
`Real.tan θ = (dist A B - dist C A) / dist B C`, and `dist A B ^ 2 = dist B C ^ 2 + dist C A ^ 2`
via `exercise_part3_alg`. -/
theorem exercise_part3_of_fig1 {A B D : P}
    (hnc : ¬Collinear ℝ ({A, B, D} : Set P)) (hiso : dist A B = dist A D)
    (hBAD : ∠ B A D < Real.pi / 2) :
    let C : P := lineAltitudeFoot A B D
    let θ : ℝ := ∠ B A D / 2
    Real.sin (2 * θ) = dist B C / dist A B ∧
      Real.cos (2 * θ) = dist C A / dist A B ∧
      Real.tan θ = (dist A B - dist C A) / dist B C ∧
      dist A B ^ 2 = dist B C ^ 2 + dist C A ^ 2 := by
  intro C θ
  obtain ⟨hBAD_pos, _⟩ := fig1_base_angles hnc hiso hBAD
  have hθ₀ : 0 < θ := by dsimp [θ]; linarith
  have hθ₁ : θ < Real.pi / 4 := by dsimp [θ]; linarith
  obtain ⟨_, hACB, _, hAC, _, hBC, _, _, hBAC, _, _, _⟩ :=
    fig1_altitude_geometry hnc hiso hBAD
  change ∠ A C B = Real.pi / 2 at hACB
  change A ≠ C at hAC
  change B ≠ C at hBC
  change ∠ B A C = ∠ B A D at hBAC
  have hBCA : ∠ B C A = Real.pi / 2 := by
    rw [EuclideanGeometry.angle_comm]
    exact hACB
  have h2θ : 2 * θ = ∠ B A D := by dsimp [θ]; ring
  have hsin : Real.sin (2 * θ) = dist B C / dist A B := by
    have h := sin_angle_of_angle_eq_pi_div_two hBCA (Or.inl hBC)
    rw [EuclideanGeometry.angle_comm C A B, hBAC, ← h2θ, dist_comm B A] at h
    exact h
  have hcos : Real.cos (2 * θ) = dist C A / dist A B := by
    have h := cos_angle_of_angle_eq_pi_div_two hBCA
    rw [EuclideanGeometry.angle_comm C A B, hBAC, ← h2θ, dist_comm A C, dist_comm B A] at h
    exact h
  have htan : Real.tan θ = (dist A B - dist C A) / dist B C :=
    fig1_tan_subtriangle_dbc hnc hiso hBAD
  have ha_pos : 0 < dist B C := dist_pos.mpr hBC
  have hb_pos : 0 < dist C A := dist_pos.mpr hAC.symm
  have hc_pos : 0 < dist A B := dist_pos.mpr (ne₁₂_of_not_collinear hnc)
  have hpyth := exercise_part3_alg hθ₀ hθ₁ ha_pos hc_pos (add_pos hb_pos hc_pos) hsin hcos htan
  exact ⟨hsin, hcos, htan, hpyth⟩

/-- Exercise Part (3) for an arbitrary nondegenerate right triangle `ABC` (`∠ A C B = π / 2`,
`A ≠ C`, `B ≠ C`) with `2 * θ = ∠ B A C`: extending `AC` to `D` via
`fig1_extension_of_rightTriangle` and applying `exercise_part3_of_fig1` yields
`Real.sin (2 * θ) = dist B C / dist A B`, `Real.cos (2 * θ) = dist C A / dist A B`,
`Real.tan θ = (dist A B - dist C A) / dist B C`, and `dist A B ^ 2 = dist B C ^ 2 + dist C A ^ 2`
without invoking Mathlib's Pythagorean theorem. -/
theorem exercise_part3_of_rightTriangle {A B C : P} {θ : ℝ}
    (hC : ∠ A C B = Real.pi / 2) (hAC : A ≠ C) (hBC : B ≠ C)
    (hθ : 2 * θ = ∠ B A C) :
    Real.sin (2 * θ) = dist B C / dist A B ∧
      Real.cos (2 * θ) = dist C A / dist A B ∧
      Real.tan θ = (dist A B - dist C A) / dist B C ∧
      dist A B ^ 2 = dist B C ^ 2 + dist C A ^ 2 := by
  obtain ⟨hnc_ABD, hiso, hBAD_lt, hfoot, hSbtw⟩ :=
    fig1_extension_of_rightTriangle hC hAC hBC
  have hres := exercise_part3_of_fig1 hnc_ABD hiso hBAD_lt
  dsimp only at hres
  have hhalf : ∠ B A (AffineMap.lineMap A C (dist A B / dist A C)) / 2 = θ := by
    rw [← hSbtw.angle_eq_right B, ← hθ]
    ring
  rw [hfoot, hhalf] at hres
  exact hres

end ExercisePart3

section PlanarWitness

/-- Concrete planar witness at `θ = π / 12` showing joint satisfiability of all Figure 8
hypotheses and evaluating `BC = 1 / 2`, `CD = √3 / 2`, `BF = √2 / 2`,
`DF = √2 * Real.sin (Real.pi / 12)`, and
`Real.sin (Real.pi / 4) + Real.sin (Real.pi / 12) = 2 * Real.cos (Real.pi / 12) * (1 / 2)`
(with `Real.sin (Real.pi / 6) = 1 / 2`). -/
theorem fig8_pi_div_12_witness :
    ∃ A B C D E F : EuclideanSpace ℝ (Fin 2),
      ∠ A C B = Real.pi / 2 ∧
        ∠ B A C = Real.pi / 12 ∧
        Sbtw ℝ A D F ∧
        Sbtw ℝ D F C ∧
        dist A D = 1 ∧
        dist B D = 1 ∧
        ∠ A B D = Real.pi / 12 ∧
        ∠ D B F = Real.pi / 12 ∧
        ∠ B D F = Real.pi / 6 ∧
        ∠ B F C = Real.pi / 4 ∧
        E = lineAltitudeFoot A D B ∧
        ∠ A E D = Real.pi / 2 ∧
        dist B C = 1 / 2 ∧
        dist C D = √3 / 2 ∧
        dist B F = √2 / 2 ∧
        dist D F = √2 * Real.sin (Real.pi / 12) ∧
        Real.sin (Real.pi / 4) + Real.sin (Real.pi / 12) =
          2 * Real.cos (Real.pi / 12) * Real.sin (Real.pi / 6) := by
  have hpos : (0 : ℝ) < Real.pi / 12 := by positivity
  have hlt : Real.pi / 12 < Real.pi / 6 := by linarith [Real.pi_pos]
  obtain ⟨A, B, C, D, E, F, hACB, hBAC, hADF, hDFC, hAD, hBD, hABD, hDBF, hBDF, hBFC, hE, hAED,
    _, hBC, hCD⟩ := exists_fig8_configuration hpos hlt
  obtain ⟨hBF, hDF⟩ := exercise_part1 hpos hlt hDFC hBD hDBF hBDF hBFC
  have hid := exercise_part2 hpos hlt
  have h2 : 2 * (Real.pi / 12) = Real.pi / 6 := by ring
  have h3 : 3 * (Real.pi / 12) = Real.pi / 4 := by ring
  rw [h2] at hBDF hBC hCD hBF hid
  rw [h3] at hBFC hBF hDF hid
  rw [Real.sin_pi_div_six] at hBC hBF
  rw [Real.cos_pi_div_six] at hCD
  rw [Real.sin_pi_div_four] at hBF hDF
  have hBF' : dist B F = √2 / 2 := by
    rw [hBF]
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  have hDF' : dist D F = √2 * Real.sin (Real.pi / 12) := by
    rw [hDF]
    have hsq : (√2 : ℝ) ^ 2 = 2 := by norm_num
    field_simp
    rw [hsq]
  exact ⟨A, B, C, D, E, F, hACB, hBAC, hADF, hDFC, hAD, hBD, hABD, hDBF, hBDF, hBFC, hE, hAED,
    hBC, hCD, hBF', hDF', hid⟩

end PlanarWitness

end Papers.arxiv_2506_06304
