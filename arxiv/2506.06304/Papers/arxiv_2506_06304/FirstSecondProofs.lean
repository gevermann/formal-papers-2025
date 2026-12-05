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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
public import Mathlib.Geometry.Euclidean.Triangle
public import Papers.arxiv_2506_06304.EuclideanAltitude

import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# First and Second Noncircular Proofs of the Pythagorean Theorem

This module formalizes Sections 2 and 3 (together with the Figure 1 isosceles-triangle
construction) of Kise, Uehara, and Shinzato, "Trigonometric Ratios Can Prove the Pythagorean
Theorem" (`arXiv:2506.06304v1`). Both proofs establish $c^2 = a^2 + b^2$ for any right-angled
triangle $ABC$ ($\angle ACB = \pi / 2$) without invoking Mathlib's Pythagorean theorem or
$1 = \cos^2 \theta + \sin^2 \theta$. All results use only standard Lean axioms.

## Main declarations

* `fig1_base_angles`, `fig1_altitude_geometry`, `fig1_tan_subtriangle_dbc`,
  `fig1_extension_of_rightTriangle`: Geometry and extension construction for the Figure 1
  isosceles triangle $ABD$ ($AB = AD$, $\angle BAD < \pi / 2$) and altitude foot $C$ on $AD$.
* `fig1_isosceles_angles_and_tan`, `pythagorean_of_fig1_eq2`, `fig1_first_proof`,
  `pythagorean_first_proof`, `pythagorean_first_proof_isosceles_right`: Section 2 First Proof
  via the tangent double-angle formula (`Real.tan_two_mul`) and cross-multiplication of Eq. (2),
  including explicit verification of the isosceles right-triangle case $a = b$.
* `fig1_bisector_second_proof`, `pythagorean_second_proof`: Section 3 Second Proof via the
  interior angle bisector $E$ on $BC$, similar right triangles $EAC$ and $DBC$, and the
  Angle-Bisector Theorem (`EuclideanGeometry.dist_mul_dist_eq_of_angle_eq_of_sbtw`).
* `fig1_345_witness`, `fig1_isosceles_right_witness`: Concrete 2D planar witnesses in
  `EuclideanSpace ℝ (Fin 2)` demonstrating joint satisfiability of all Figure 1 hypotheses.

## Source correspondence

* `pythagorean_maa_eng.tex` (`arXiv:2506.06304v1`):
  - Section 2: `fig1_base_angles`,
    `fig1_altitude_geometry`, `fig1_isosceles_angles_and_tan`, `pythagorean_of_fig1_eq2`,
    `fig1_first_proof`, `pythagorean_first_proof`, `pythagorean_first_proof_isosceles_right`.
  - Section 3: `fig1_bisector_second_proof`, `pythagorean_second_proof`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_06304

open AffineSubspace EuclideanGeometry InnerProductGeometry
open scoped EuclideanGeometry Real RealInnerProductSpace

section Fig1Geometry

variable {V : Type*} {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Base-angle identities for an acute-apex isosceles triangle `ABD` (`AB = AD`,
`∠ B A D < π / 2`): `0 < ∠ B A D`, `∠ A D B = ∠ A B D = π / 2 - ∠ B A D / 2`, and
`0 < ∠ A D B < π / 2`. -/
theorem fig1_base_angles {A B D : P}
    (hnc : ¬Collinear ℝ ({A, B, D} : Set P)) (hiso : dist A B = dist A D)
    (hBAD : ∠ B A D < Real.pi / 2) :
    0 < ∠ B A D ∧
      ∠ A D B = ∠ A B D ∧
      ∠ A D B = Real.pi / 2 - ∠ B A D / 2 ∧
      0 < ∠ A D B ∧
      ∠ A D B < Real.pi / 2 := by
  have hnc' : ¬Collinear ℝ ({B, A, D} : Set P) := by
    rwa [Set.insert_comm]
  have hBAD_pos : 0 < ∠ B A D := angle_pos_of_not_collinear hnc'
  have hbase : ∠ A B D = ∠ A D B := angle_eq_angle_of_dist_eq hiso
  have hBA : B ≠ A := (ne₁₂_of_not_collinear hnc).symm
  have hsum : ∠ A B D + ∠ B D A + ∠ D A B = Real.pi :=
    angle_add_angle_add_angle_eq_pi D hBA
  rw [hbase, EuclideanGeometry.angle_comm B D A, EuclideanGeometry.angle_comm D A B] at hsum
  have hADB_eq : ∠ A D B = Real.pi / 2 - ∠ B A D / 2 := by linarith
  have hADB_pos : 0 < ∠ A D B := by linarith
  have hADB_lt : ∠ A D B < Real.pi / 2 := by linarith
  exact ⟨hBAD_pos, hbase.symm, hADB_eq, hADB_pos, hADB_lt⟩

/-- Altitude geometry for Figure 1: dropping the perpendicular from `B` to `AD` at
`C = lineAltitudeFoot A B D` yields `Sbtw ℝ A C D`, right triangles `ABC` and `DBC`,
`dist C D = dist A B - dist C A`, and `∠ D B C = ∠ B A D / 2`. -/
theorem fig1_altitude_geometry {A B D : P}
    (hnc : ¬Collinear ℝ ({A, B, D} : Set P)) (hiso : dist A B = dist A D)
    (hBAD : ∠ B A D < Real.pi / 2) :
    let C : P := lineAltitudeFoot A B D
    Sbtw ℝ A C D ∧
      ∠ A C B = Real.pi / 2 ∧
      ∠ B C D = Real.pi / 2 ∧
      A ≠ C ∧
      C ≠ D ∧
      B ≠ C ∧
      ¬Collinear ℝ ({A, B, C} : Set P) ∧
      ¬Collinear ℝ ({D, B, C} : Set P) ∧
      ∠ B A C = ∠ B A D ∧
      ∠ B D C = ∠ A D B ∧
      dist C D = dist A B - dist C A ∧
      ∠ D B C = ∠ B A D / 2 := by
  obtain ⟨_, _, hADB_eq, _, hADB_lt⟩ := fig1_base_angles hnc hiso hBAD
  let C : P := lineAltitudeFoot A B D
  obtain ⟨hSbtw, hACB, hBCD, hAC, hCD, hBC, hnc_ABC, hnc_DBC, hBAC, hBDC, hdist⟩ :=
    sbtw_orthogonalProjection_of_acute hnc hBAD hADB_lt
  have hCD_eq : dist C D = dist A B - dist C A := by
    rw [dist_comm A C] at hdist
    linarith
  have hDBC : ∠ D B C = ∠ B A D / 2 := by
    have hDCB : ∠ D C B = Real.pi / 2 := by
      rw [EuclideanGeometry.angle_comm, hBCD]
    have hsum := angle_add_angle_eq_pi_div_two_of_right hDCB hCD.symm hBC
    rw [hBDC, hADB_eq] at hsum
    linarith
  exact ⟨hSbtw, hACB, hBCD, hAC, hCD, hBC, hnc_ABC, hnc_DBC, hBAC, hBDC, hCD_eq, hDBC⟩

/-- Tangent ratio in the sub-triangle `DBC` of Figure 1:
`Real.tan (∠ B A D / 2) = (dist A B - dist C A) / dist B C`. -/
theorem fig1_tan_subtriangle_dbc {A B D : P}
    (hnc : ¬Collinear ℝ ({A, B, D} : Set P)) (hiso : dist A B = dist A D)
    (hBAD : ∠ B A D < Real.pi / 2) :
    let C : P := lineAltitudeFoot A B D
    Real.tan (∠ B A D / 2) = (dist A B - dist C A) / dist B C := by
  let C : P := lineAltitudeFoot A B D
  obtain ⟨_, _, hBCD, _, _, _, _, _, _, _, hCD_eq, hDBC⟩ :=
    fig1_altitude_geometry hnc hiso hBAD
  have hDCB : ∠ D C B = Real.pi / 2 := by
    rw [EuclideanGeometry.angle_comm, hBCD]
  have htan := tan_angle_of_angle_eq_pi_div_two hDCB
  rw [EuclideanGeometry.angle_comm C B D, hDBC, dist_comm D, hCD_eq] at htan
  exact htan

/-- Extending leg `AC` of any right triangle `ABC` (`∠ A C B = π / 2`, `A ≠ C`, `B ≠ C`) past
`C` to `D = AffineMap.lineMap A C (dist A B / dist A C)` produces a Figure 1 isosceles triangle
`ABD` whose altitude foot from `B` to `AD` is `C`. -/
theorem fig1_extension_of_rightTriangle {A B C : P}
    (hC : ∠ A C B = Real.pi / 2) (hAC : A ≠ C) (hBC : B ≠ C) :
    let D : P := AffineMap.lineMap A C (dist A B / dist A C)
    ¬Collinear ℝ ({A, B, D} : Set P) ∧
      dist A B = dist A D ∧
      ∠ B A D < Real.pi / 2 ∧
      lineAltitudeFoot A B D = C ∧
      Sbtw ℝ A C D := by
  let t : ℝ := dist A B / dist A C
  let D : P := AffineMap.lineMap A C t
  have hCA_pos : 0 < dist A C := dist_pos.mpr hAC
  obtain ⟨hCA_lt, _⟩ := dist_lt_hypotenuse_of_right hC hAC hBC
  rw [dist_comm C A] at hCA_lt
  have ht_gt : 1 < t := (one_lt_div hCA_pos).mpr hCA_lt
  have ht_pos : 0 < t := by linarith
  have hAD_dist : dist A B = dist A D := by
    dsimp [D]
    rw [dist_comm A (AffineMap.lineMap A C t), dist_lineMap_left, Real.norm_of_nonneg ht_pos.le]
    dsimp [t]
    rw [div_mul_cancel₀ _ hCA_pos.ne']
  have hAD_ne : A ≠ D := by
    intro h
    rw [← h, dist_self] at hAD_dist
    linarith [hCA_pos]
  have hDvsub : D -ᵥ A = t • (C -ᵥ A) := by
    dsimp [D]
    rw [AffineMap.lineMap_apply, vadd_vsub]
  have hCvsub : C = AffineMap.lineMap A D t⁻¹ := by
    rw [AffineMap.lineMap_apply, hDvsub, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul,
      vsub_vadd]
  have hSbtw : Sbtw ℝ A C D := by
    rw [hCvsub, sbtw_lineMap_iff]
    exact ⟨hAD_ne, inv_pos.mpr ht_pos, inv_lt_one_of_one_lt₀ ht_gt⟩
  have hnc_ABC : ¬Collinear ℝ ({A, B, C} : Set P) :=
    not_collinear_of_angle_eq_pi_div_two hC hAC hBC
  have hnc_ABD : ¬Collinear ℝ ({A, B, D} : Set P) := by
    intro hcol
    have hC_mem : C ∈ affineSpan ℝ ({A, B, D} : Set P) := by
      have hle : line[ℝ, A, D] ≤ affineSpan ℝ ({A, B, D} : Set P) := by
        refine affineSpan_mono ℝ ?_
        intro x hx
        rcases hx with rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
      exact hle hSbtw.wbtw.mem_affineSpan
    have hcol_ins : Collinear ℝ (insert C ({A, B, D} : Set P)) :=
      (collinear_insert_iff_of_mem_affineSpan hC_mem).mpr hcol
    refine hnc_ABC (hcol_ins.subset ?_)
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact Set.mem_insert _ _
  have hBAD_lt : ∠ B A D < Real.pi / 2 := by
    rw [← hSbtw.angle_eq_right B]
    exact (angle_pos_and_lt_pi_div_two_of_right hC hAC hBC).2.1
  have hfoot : lineAltitudeFoot A B D = C := by
    have hC_mem : C -ᵥ A ∈ (line[ℝ, A, D]).direction :=
      AffineSubspace.vsub_mem_direction hSbtw.wbtw.mem_affineSpan
        (left_mem_affineSpan_pair ℝ A D)
    have hBC_orth : B -ᵥ C ∈ (line[ℝ, A, D]).directionᗮ := by
      rw [direction_affineSpan, vectorSpan_pair_rev,
        Submodule.mem_orthogonal_singleton_iff_inner_left, hDvsub, real_inner_smul_right]
      have hinner0 : ⟪A -ᵥ C, B -ᵥ C⟫ = 0 := by
        rw [InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
        exact hC
      have hinner1 : ⟪C -ᵥ A, B -ᵥ C⟫ = 0 := by
        rw [← neg_vsub_eq_vsub_rev A C, inner_neg_left, hinner0, neg_zero]
      rw [real_inner_comm, hinner1, mul_zero]
    have hadd : B -ᵥ A = (C -ᵥ A) + (B -ᵥ C) := by
      rw [add_comm, vsub_add_vsub_cancel]
    rw [lineAltitudeFoot_def, hadd, map_add, Submodule.starProjection_eq_self_iff.mpr hC_mem,
      (Submodule.starProjection_apply_eq_zero_iff _).mpr hBC_orth, add_zero, vsub_vadd]
  exact ⟨hnc_ABD, hAD_dist, hBAD_lt, hfoot, hSbtw⟩

end Fig1Geometry

section FirstProof

variable {V : Type*} {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Section 2 (Figure 1, Eq. 2): In an acute-apex isosceles triangle `ABD` with
`C = lineAltitudeFoot A B D`, `a = dist B C`, `b = dist C A`, `c = dist A B`, and
`θ = ∠ B A D / 2`, we have `Real.tan (2 * θ) = a / b`, `Real.tan θ = (c - b) / a`,
`0 < 1 - ((c - b) / a) ^ 2`, and Eq. (2):
`a / b = 2 * ((c - b) / a) / (1 - ((c - b) / a) ^ 2)`. -/
theorem fig1_isosceles_angles_and_tan {A B D : P}
    (hnc : ¬Collinear ℝ ({A, B, D} : Set P)) (hiso : dist A B = dist A D)
    (hBAD : ∠ B A D < Real.pi / 2) :
    let C : P := lineAltitudeFoot A B D
    let a : ℝ := dist B C
    let b : ℝ := dist C A
    let c : ℝ := dist A B
    let θ : ℝ := ∠ B A D / 2
    ∠ A D B < Real.pi / 2 ∧
      Sbtw ℝ A C D ∧
      ∠ A C B = Real.pi / 2 ∧
      ∠ B C D = Real.pi / 2 ∧
      dist C D = c - b ∧
      ∠ D B C = θ ∧
      Real.tan (2 * θ) = a / b ∧
      Real.tan θ = (c - b) / a ∧
      0 < 1 - ((c - b) / a) ^ 2 ∧
      a / b = 2 * ((c - b) / a) / (1 - ((c - b) / a) ^ 2) := by
  obtain ⟨hBAD_pos, _, _, _, hADB_lt⟩ := fig1_base_angles hnc hiso hBAD
  obtain ⟨hSbtw, hACB, hBCD, _, _, _, _, _, hBAC, _, hCD_eq, hDBC⟩ :=
    fig1_altitude_geometry hnc hiso hBAD
  let C : P := lineAltitudeFoot A B D
  let a : ℝ := dist B C
  let b : ℝ := dist C A
  let c : ℝ := dist A B
  let θ : ℝ := ∠ B A D / 2
  have htan2 : Real.tan (2 * θ) = a / b := by
    have hBCA : ∠ B C A = Real.pi / 2 := by
      rw [EuclideanGeometry.angle_comm, hACB]
    have htan := tan_angle_of_angle_eq_pi_div_two hBCA
    rw [EuclideanGeometry.angle_comm C A B, hBAC, dist_comm A C] at htan
    have h2 : 2 * θ = ∠ B A D := by dsimp [θ]; ring
    rw [h2]
    exact htan
  have htan1 : Real.tan θ = (c - b) / a :=
    fig1_tan_subtriangle_dbc hnc hiso hBAD
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  have hθ_lt : θ < Real.pi / 4 := by dsimp [θ]; linarith
  have htan_pos : 0 < Real.tan θ :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos (by linarith [Real.pi_pos])
  have htan_lt : Real.tan θ < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hθ_pos.le (by linarith [Real.pi_pos]) hθ_lt
  have htan_sq_lt : Real.tan θ ^ 2 < 1 := by nlinarith
  have hdenom_pos : 0 < 1 - ((c - b) / a) ^ 2 := by
    rw [← htan1]
    linarith
  have heq2 : a / b = 2 * ((c - b) / a) / (1 - ((c - b) / a) ^ 2) := by
    rw [← htan2, ← htan1, Real.tan_two_mul]
  exact ⟨hADB_lt, hSbtw, hACB, hBCD, hCD_eq, hDBC, htan2, htan1, hdenom_pos, heq2⟩

/-- Cross-multiplying Eq. (2) yields `c ^ 2 = a ^ 2 + b ^ 2`. -/
theorem pythagorean_of_fig1_eq2 {a b c : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hdenom : 1 - ((c - b) / a) ^ 2 ≠ 0)
    (heq2 : a / b = 2 * ((c - b) / a) / (1 - ((c - b) / a) ^ 2)) :
    c ^ 2 = a ^ 2 + b ^ 2 := by
  have hmul : a * (1 - ((c - b) / a) ^ 2) = 2 * ((c - b) / a) * b := by
    exact (div_eq_div_iff hb hdenom).mp heq2
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hclear : a * (a ^ 2 - (c - b) ^ 2) = 2 * a * b * (c - b) := by
    have h := congrArg (· * a ^ 2) hmul
    field_simp [ha, ha2] at h ⊢
    linarith
  have hsub : a ^ 2 - (c - b) ^ 2 = 2 * b * (c - b) := by
    apply mul_left_cancel₀ ha
    linarith
  linarith

/-- Section 2 (First Proof) in the Figure 1 isosceles triangle `ABD`:
`dist A B ^ 2 = dist B C ^ 2 + dist C A ^ 2` for `C = lineAltitudeFoot A B D`. -/
theorem fig1_first_proof {A B D : P}
    (hnc : ¬Collinear ℝ ({A, B, D} : Set P)) (hiso : dist A B = dist A D)
    (hBAD : ∠ B A D < Real.pi / 2) :
    let C : P := lineAltitudeFoot A B D
    dist A B ^ 2 = dist B C ^ 2 + dist C A ^ 2 := by
  obtain ⟨_, _, _, hAC, _, hBC, _, _, _, _, _, _⟩ := fig1_altitude_geometry hnc hiso hBAD
  obtain ⟨_, _, _, _, _, _, _, _, hdenom_pos, heq2⟩ :=
    fig1_isosceles_angles_and_tan hnc hiso hBAD
  exact pythagorean_of_fig1_eq2 (dist_ne_zero.mpr hBC) (dist_ne_zero.mpr hAC.symm)
    hdenom_pos.ne' heq2

/-- **First Proof of the Pythagorean Theorem** (Section 2): for any right triangle `ABC` with
`∠ A C B = π / 2`, `A ≠ C`, and `B ≠ C`, extending `AC` to `D` with `dist A D = dist A B` and
applying the tangent double-angle formula yields `dist A B ^ 2 = dist B C ^ 2 + dist C A ^ 2`. -/
theorem pythagorean_first_proof {A B C : P}
    (hC : ∠ A C B = Real.pi / 2) (hAC : A ≠ C) (hBC : B ≠ C) :
    dist A B ^ 2 = dist B C ^ 2 + dist C A ^ 2 := by
  obtain ⟨hnc_ABD, hiso, hBAD_lt, hfoot, _⟩ :=
    fig1_extension_of_rightTriangle hC hAC hBC
  have hpyth := fig1_first_proof hnc_ABD hiso hBAD_lt
  dsimp only at hpyth
  rwa [hfoot] at hpyth

/-- Section 2 corollary covering the isosceles right-triangle case `a = b`
(`dist B C = dist C A`), where `∠ B A C = ∠ A B C = π / 4`, `θ = π / 8`, and
`c ^ 2 = 2 * a ^ 2`. -/
theorem pythagorean_first_proof_isosceles_right {A B C : P}
    (hC : ∠ A C B = Real.pi / 2) (hAC : A ≠ C) (hBC : B ≠ C)
    (hab : dist B C = dist C A) :
    dist A B ^ 2 = 2 * dist B C ^ 2 ∧
      ∠ B A C = Real.pi / 4 ∧
      ∠ A B C = Real.pi / 4 ∧
      Real.tan (Real.pi / 8) = (dist A B - dist C A) / dist B C := by
  have hpyth := pythagorean_first_proof hC hAC hBC
  have hsq : dist A B ^ 2 = 2 * dist B C ^ 2 := by
    rw [hpyth, hab]
    ring
  have hiso_C : dist C A = dist C B := by
    rw [dist_comm C B, hab]
  have hang_eq : ∠ B A C = ∠ A B C := by
    have h := angle_eq_angle_of_dist_eq hiso_C
    rw [EuclideanGeometry.angle_comm C A B, EuclideanGeometry.angle_comm C B A] at h
    exact h
  have hsum : ∠ B A C + ∠ A B C = Real.pi / 2 :=
    angle_add_angle_eq_pi_div_two_of_right hC hAC hBC
  have hBAC : ∠ B A C = Real.pi / 4 := by linarith
  have hABC : ∠ A B C = Real.pi / 4 := by linarith
  obtain ⟨hnc_ABD, hiso, hBAD_lt, hfoot, hSbtw⟩ :=
    fig1_extension_of_rightTriangle hC hAC hBC
  have hBAD_eq : ∠ B A (AffineMap.lineMap A C (dist A B / dist A C)) = Real.pi / 4 := by
    rw [← hSbtw.angle_eq_right B, hBAC]
  have htan := fig1_tan_subtriangle_dbc hnc_ABD hiso hBAD_lt
  dsimp only at htan
  rw [hfoot, hBAD_eq] at htan
  have hpi8 : Real.pi / 4 / 2 = Real.pi / 8 := by ring
  rw [hpi8] at htan
  exact ⟨hsq, hBAC, hABC, htan⟩

end FirstProof

section SecondProof

variable {V : Type*} {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Section 3 (Second Proof) in the Figure 1 isosceles triangle `ABD`: letting `E` be the
interior angle-bisector point `angleBisectorPoint A B C` on side `BC`, the right triangles `EAC`
and `DBC` are similar (`∠ E A C = ∠ D B C = θ`), the Angle-Bisector Theorem gives
`dist E C = a * b / (b + c)`, and equating `Real.tan θ = a / (b + c)` with
`Real.tan θ = (c - b) / a` yields `c ^ 2 = a ^ 2 + b ^ 2` without double-angle identities. -/
theorem fig1_bisector_second_proof {A B D : P}
    (hnc : ¬Collinear ℝ ({A, B, D} : Set P)) (hiso : dist A B = dist A D)
    (hBAD : ∠ B A D < Real.pi / 2) :
    let C : P := lineAltitudeFoot A B D
    let E : P := EuclideanGeometry.angleBisectorPoint A B C
    let a : ℝ := dist B C
    let b : ℝ := dist C A
    let c : ℝ := dist A B
    let θ : ℝ := ∠ B A D / 2
    Sbtw ℝ B E C ∧
      ∠ A C E = Real.pi / 2 ∧
      ∠ B C D = Real.pi / 2 ∧
      ∠ E A C = θ ∧
      ∠ D B C = θ ∧
      ∠ A E C = ∠ B D C ∧
      dist A B * dist E C = dist A C * dist B E ∧
      dist E C + dist B E = a ∧
      dist E C = a * b / (b + c) ∧
      dist B E = a * c / (b + c) ∧
      Real.tan θ = dist E C / b ∧
      Real.tan θ = a / (b + c) ∧
      Real.tan θ = (c - b) / a ∧
      c ^ 2 = a ^ 2 + b ^ 2 := by
  obtain ⟨_, _, hADB_eq, _, _⟩ := fig1_base_angles hnc hiso hBAD
  obtain ⟨_, hACB, hBCD, hAC, _, hBC, hnc_ABC, _, hBAC, hBDC, _, hDBC⟩ :=
    fig1_altitude_geometry hnc hiso hBAD
  let C : P := lineAltitudeFoot A B D
  let E : P := EuclideanGeometry.angleBisectorPoint A B C
  let a : ℝ := dist B C
  let b : ℝ := dist C A
  let c : ℝ := dist A B
  let θ : ℝ := ∠ B A D / 2
  have hE_sbtw : Sbtw ℝ B E C := sbtw_angleBisectorPoint_of_not_collinear hnc_ABC
  have hE_bis : ∠ B A E = ∠ E A C := angle_angleBisectorPoint_eq hnc_ABC
  have hEAC : ∠ E A C = θ := by
    rw [angle_angleBisectorPoint_right hnc_ABC, hBAC]
  have hECA : ∠ E C A = Real.pi / 2 := by
    rw [hE_sbtw.symm.angle_eq_left A, EuclideanGeometry.angle_comm, hACB]
  have hACE : ∠ A C E = Real.pi / 2 := by
    rw [EuclideanGeometry.angle_comm, hECA]
  have hAEC_eq : ∠ A E C = ∠ B D C := by
    have hsum_EAC := angle_add_angle_eq_pi_div_two_of_right hACE hAC hE_sbtw.ne_right
    rw [hEAC] at hsum_EAC
    dsimp [θ] at hsum_EAC
    rw [hBDC, hADB_eq]
    linarith
  have hbis_mul : dist A B * dist E C = dist A C * dist B E :=
    dist_mul_dist_eq_of_angle_eq_of_sbtw hnc_ABC hE_sbtw hE_bis
  have hsum_BC : dist E C + dist B E = a := by
    have hpi := dist_eq_add_dist_of_angle_eq_pi hE_sbtw.angle₁₂₃_eq_pi
    rw [dist_comm E C]
    linarith
  have ha_pos : 0 < a := dist_pos.mpr hBC
  have hb_pos : 0 < b := dist_pos.mpr hAC.symm
  have hc_pos : 0 < c := dist_pos.mpr (ne₁₂_of_not_collinear hnc)
  have hbc_pos : 0 < b + c := add_pos hb_pos hc_pos
  have hEC_eq : dist E C = a * b / (b + c) := by
    have hmul : dist E C * (b + c) = a * b := by
      have hbis' : c * dist E C = b * dist B E := by
        dsimp [b, c]
        rw [dist_comm C A]
        exact hbis_mul
      calc
        dist E C * (b + c) = b * dist E C + c * dist E C := by ring
        _ = b * dist E C + b * dist B E := by rw [hbis']
        _ = b * (dist E C + dist B E) := by ring
        _ = a * b := by rw [hsum_BC]; ring
    exact (eq_div_iff hbc_pos.ne').mpr hmul
  have hBE_eq : dist B E = a * c / (b + c) := by
    rw [eq_div_iff hbc_pos.ne']
    have h : dist B E = a - dist E C := by linarith
    rw [h, hEC_eq]
    field_simp [hbc_pos.ne']
    ring
  have htan_EC : Real.tan θ = dist E C / b := by
    have htan := tan_angle_of_angle_eq_pi_div_two hECA
    rw [EuclideanGeometry.angle_comm C A E, hEAC, dist_comm A C] at htan
    exact htan
  have htan_abc : Real.tan θ = a / (b + c) := by
    rw [htan_EC, hEC_eq]
    field_simp [hb_pos.ne', hbc_pos.ne']
  have htan_dbc : Real.tan θ = (c - b) / a :=
    fig1_tan_subtriangle_dbc hnc hiso hBAD
  have hpyth : c ^ 2 = a ^ 2 + b ^ 2 := by
    have hratio : a / (b + c) = (c - b) / a := htan_abc.symm.trans htan_dbc
    have hmul := (div_eq_div_iff hbc_pos.ne' ha_pos.ne').mp hratio
    linarith
  exact ⟨hE_sbtw, hACE, hBCD, hEAC, hDBC, hAEC_eq, hbis_mul, hsum_BC, hEC_eq, hBE_eq, htan_EC,
    htan_abc, htan_dbc, hpyth⟩

/-- **Second Proof of the Pythagorean Theorem** (Section 3): for any right triangle `ABC` with
`∠ A C B = π / 2`, `A ≠ C`, and `B ≠ C`, extending `AC` to `D` with `dist A D = dist A B` and
equating the expressions for `tan θ` from the angle bisector `E` and right triangle `DBC`
yields `dist A B ^ 2 = dist B C ^ 2 + dist C A ^ 2`. -/
theorem pythagorean_second_proof {A B C : P}
    (hC : ∠ A C B = Real.pi / 2) (hAC : A ≠ C) (hBC : B ≠ C) :
    dist A B ^ 2 = dist B C ^ 2 + dist C A ^ 2 := by
  obtain ⟨hnc_ABD, hiso, hBAD_lt, hfoot, _⟩ :=
    fig1_extension_of_rightTriangle hC hAC hBC
  have hres := fig1_bisector_second_proof hnc_ABD hiso hBAD_lt
  dsimp only at hres
  rw [hfoot] at hres
  exact hres.2.2.2.2.2.2.2.2.2.2.2.2.2

end SecondProof

section PlanarWitness

private lemma dist_planarPt_eq_of_sq {x₁ y₁ x₂ y₂ r : ℝ} (hr : 0 ≤ r)
    (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = r ^ 2) :
    dist (planarPt x₁ y₁) (planarPt x₂ y₂) = r := by
  rw [dist_planarPt_eq, h, Real.sqrt_sq hr]

/-- Joint-satisfiability planar witness for Figure 1 on the `(3, 4, 5)` right triangle:
`A = (0, 3)`, `B = (4, 0)`, `C = (0, 0)`, `D = (0, -2)`, and `E = (3 / 2, 0)` satisfy all
hypotheses of `fig1_isosceles_angles_and_tan` and `fig1_bisector_second_proof`, with `a = 4`,
`b = 3`, `c = 5`, `c - b = 2`, `EC = 3 / 2`, `tan (2θ) = 4 / 3`, and `tan θ = 1 / 2`. -/
theorem fig1_345_witness :
    let A : EuclideanSpace ℝ (Fin 2) := planarPt 0 3
    let B : EuclideanSpace ℝ (Fin 2) := planarPt 4 0
    let C : EuclideanSpace ℝ (Fin 2) := planarPt 0 0
    let D : EuclideanSpace ℝ (Fin 2) := planarPt 0 (-2)
    let E : EuclideanSpace ℝ (Fin 2) := planarPt (3 / 2) 0
    ¬Collinear ℝ ({A, B, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      dist A B = dist A D ∧
      ∠ B A D < Real.pi / 2 ∧
      lineAltitudeFoot A B D = C ∧
      EuclideanGeometry.angleBisectorPoint A B C = E ∧
      dist B C = 4 ∧
      dist C A = 3 ∧
      dist A B = 5 ∧
      dist C D = 2 ∧
      dist E C = 3 / 2 ∧
      Real.tan (∠ B A D) = 4 / 3 ∧
      Real.tan (∠ B A D / 2) = 1 / 2 := by
  let A : EuclideanSpace ℝ (Fin 2) := planarPt 0 3
  let B : EuclideanSpace ℝ (Fin 2) := planarPt 4 0
  let C : EuclideanSpace ℝ (Fin 2) := planarPt 0 0
  let D : EuclideanSpace ℝ (Fin 2) := planarPt 0 (-2)
  let E : EuclideanSpace ℝ (Fin 2) := planarPt (3 / 2) 0
  have hC : ∠ A C B = Real.pi / 2 := by
    rw [EuclideanGeometry.angle_comm]
    exact angle_planarPt_axes 4 3
  have hAC : A ≠ C := by
    intro h
    have h1 := (planarPt_inj.mp h).2
    norm_num at h1
  have hBC : B ≠ C := by
    intro h
    have h0 := (planarPt_inj.mp h).1
    norm_num at h0
  have hBC_dist : dist B C = 4 :=
    dist_planarPt_eq_of_sq (by norm_num) (by norm_num)
  have hCA_dist : dist C A = 3 :=
    dist_planarPt_eq_of_sq (by norm_num) (by norm_num)
  have hAB_dist : dist A B = 5 :=
    dist_planarPt_eq_of_sq (by norm_num) (by norm_num)
  have hAD_dist : dist A D = 5 :=
    dist_planarPt_eq_of_sq (by norm_num) (by norm_num)
  have hCD_dist : dist C D = 2 :=
    dist_planarPt_eq_of_sq (by norm_num) (by norm_num)
  have hEC_dist : dist E C = 3 / 2 :=
    dist_planarPt_eq_of_sq (by norm_num) (by norm_num)
  have hD_eq : D = AffineMap.lineMap A C (dist A B / dist A C) := by
    rw [hAB_dist, dist_comm A C, hCA_dist]
    ext i
    (fin_cases i <;> simp [A, C, D, AffineMap.lineMap_apply_module]); norm_num
  obtain ⟨hnc_ABD, _, hBAD_lt, hfoot, _⟩ :=
    fig1_extension_of_rightTriangle hC hAC hBC
  rw [← hD_eq] at hnc_ABD hBAD_lt hfoot
  have hE_eq : EuclideanGeometry.angleBisectorPoint A B C = E := by
    rw [angleBisectorPoint_def, hAB_dist, dist_comm A C, hCA_dist]
    ext i
    (fin_cases i <;> simp [B, C, E, AffineMap.lineMap_apply_module]); norm_num
  obtain ⟨_, _, _, _, _, _, htan2, htan1, _, _⟩ :=
    fig1_isosceles_angles_and_tan hnc_ABD (hAB_dist.trans hAD_dist.symm) hBAD_lt
  rw [hfoot, hBC_dist, hCA_dist] at htan2
  rw [hfoot, hBC_dist, hCA_dist, hAB_dist] at htan1
  have htan2' : Real.tan (∠ B A D) = 4 / 3 := by
    have h2 : 2 * (∠ B A D / 2) = ∠ B A D := by ring
    rw [← h2]
    exact htan2
  have htan1' : Real.tan (∠ B A D / 2) = 1 / 2 := by
    rw [htan1]
    norm_num
  exact ⟨hnc_ABD, hAB_dist.trans hAD_dist.symm, hBAD_lt, hfoot, hE_eq, hBC_dist, hCA_dist,
    hAB_dist, hCD_dist, hEC_dist, htan2', htan1'⟩

/-- Joint-satisfiability planar witness for the isosceles right-triangle case `a = b = 1`:
`A = (0, 1)`, `B = (1, 0)`, `C = (0, 0)`, and `D = (0, 1 - √2)` satisfy all Figure 1
hypotheses, with `dist B C = dist C A = 1`, `dist A B = dist A D = √2`, `∠ B A D = π / 4`, and
`Real.tan (π / 8) = √2 - 1`. -/
theorem fig1_isosceles_right_witness :
    let A : EuclideanSpace ℝ (Fin 2) := planarPt 0 1
    let B : EuclideanSpace ℝ (Fin 2) := planarPt 1 0
    let C : EuclideanSpace ℝ (Fin 2) := planarPt 0 0
    let D : EuclideanSpace ℝ (Fin 2) := planarPt 0 (1 - √2)
    ¬Collinear ℝ ({A, B, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      dist A B = dist A D ∧
      ∠ B A D < Real.pi / 2 ∧
      lineAltitudeFoot A B D = C ∧
      dist B C = 1 ∧
      dist C A = 1 ∧
      dist A B = √2 ∧
      ∠ B A D = Real.pi / 4 ∧
      Real.tan (Real.pi / 8) = √2 - 1 := by
  let A : EuclideanSpace ℝ (Fin 2) := planarPt 0 1
  let B : EuclideanSpace ℝ (Fin 2) := planarPt 1 0
  let C : EuclideanSpace ℝ (Fin 2) := planarPt 0 0
  let D : EuclideanSpace ℝ (Fin 2) := planarPt 0 (1 - √2)
  have hC : ∠ A C B = Real.pi / 2 := by
    rw [EuclideanGeometry.angle_comm]
    exact angle_planarPt_axes 1 1
  have hAC : A ≠ C := by
    intro h
    have h1 := (planarPt_inj.mp h).2
    norm_num at h1
  have hBC : B ≠ C := by
    intro h
    have h0 := (planarPt_inj.mp h).1
    norm_num at h0
  have hBC_dist : dist B C = 1 :=
    dist_planarPt_eq_of_sq (by norm_num) (by norm_num)
  have hCA_dist : dist C A = 1 :=
    dist_planarPt_eq_of_sq (by norm_num) (by norm_num)
  have hAB_dist : dist A B = √2 := by
    rw [dist_planarPt_eq]
    norm_num
  have hAD_dist : dist A D = √2 := by
    rw [dist_planarPt_eq]
    have hsq : (0 - 0 : ℝ) ^ 2 + (1 - (1 - √2)) ^ 2 = (√2) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hD_eq : D = AffineMap.lineMap A C (dist A B / dist A C) := by
    rw [hAB_dist, dist_comm A C, hCA_dist, div_one]
    ext i
    fin_cases i <;> simp [A, C, D, AffineMap.lineMap_apply_module]
  obtain ⟨hnc_ABD, _, hBAD_lt, hfoot, hSbtw⟩ :=
    fig1_extension_of_rightTriangle hC hAC hBC
  rw [← hD_eq] at hnc_ABD hBAD_lt hfoot hSbtw
  obtain ⟨_, hBAC, _, htan_pi8⟩ :=
    pythagorean_first_proof_isosceles_right hC hAC hBC (hBC_dist.trans hCA_dist.symm)
  have hBAD_eq : ∠ B A D = Real.pi / 4 := by
    rw [← hSbtw.angle_eq_right B, hBAC]
  rw [hAB_dist, hCA_dist, hBC_dist, div_one] at htan_pi8
  exact ⟨hnc_ABD, hAB_dist.trans hAD_dist.symm, hBAD_lt, hfoot, hBC_dist, hCA_dist, hAB_dist,
    hBAD_eq, htan_pi8⟩

end PlanarWitness

end Papers.arxiv_2506_06304
