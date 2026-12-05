module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nathanael Chang, "Dissecting Circles
   to Prove a Square: A Novel Geometric Proof of the Pythagorean Theorem Using Circular Segments
   and Area Decomposition", arXiv:2507.02896 (v1), https://arxiv.org/abs/2507.02896. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02896.AreaDecomposition

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Main Pythagorean Theorems, Similarity Proof, Non-Vacuity Witness, and Errata Counterexamples

This module completes the formalization of Luca Nathanael Chang's preprint `arXiv:2507.02896v1`
by deriving the area expansion for `[S_c]` (Section 6.2, Equations (12)–(19)), proving the
Pythagorean theorem `a ^ 2 + b ^ 2 = c ^ 2` via circular-segment area decomposition (Section 6.3,
Equations (20)–(26)) and via the non-trigonometric similarity method (Section 7.2,
Equations (27)–(30)), instantiating the construction on the paper's 3-4-5 right triangle
(`Figures 1–11`), and providing explicit counterexamples to the literal statements of Lemma 6.1
and Lemma 6.2.

## Main declarations

* `semicircleC_area_expansion`: Section 6.2 algebraic expansion (Equations (12)–(19))
  `volume.real (semicircleC A B C) =`
  `π * c ^ 2 / 8 - a * b / 2 + a * b * (a ^ 2 + b ^ 2) / (2 * c ^ 2)`.
* `pythagorean_from_area_decomposition`: Section 6.3 main theorem (Equations (20)–(26))
  `dist B C ^ 2 + dist A C ^ 2 = dist A B ^ 2` for non-degenerate right triangles.
* `pythagorean_theorem`: general Pythagorean theorem `dist B C ^ 2 + dist A C ^ 2 = dist A B ^ 2`
  for all right triangles `∠ A C B = π / 2` in `EuclideanSpace ℝ (Fin 2)`.
* `pythagorean_via_similarity`: Section 7.2 non-trigonometric similarity proof
  (Equations (27)–(30)) deriving `dist B C ^ 2 + dist A C ^ 2 = dist A B ^ 2` from
  `area_decomposition_eq` and
  `measureReal_regionA_via_similarity`–`measureReal_regionF_via_similarity`.
* `triangle345_A`, `triangle345_B`, `triangle345_C`, `triangle345_right`, `triangle345_dist_BC`,
  `triangle345_dist_AC`, `triangle345_dist_AB`, `triangle345_pointG`,
  `exists_nondegenerate_right_triangle_witness`: non-vacuity witness `(0, 4)`, `(3, 0)`, `(0, 0)`
  from Figures 1–11 with verified distances `3, 4, 5`, `pointG = (48/25, 36/25)`, and joint
  standing-hypothesis witness `exists_nondegenerate_right_triangle_witness`.
* `erratum_lemma_6_1_counterexample`, `erratum_lemma_6_1_union_counterexample`,
  `erratum_lemma_6_2_counterexample`, `erratum_lemma_6_2_pos_measure_overlap`: compiling
  counterexamples documented in `README.md#formalization-notes`.

## Source correspondence

* Section 6.1 (`Formal Area Decomposition`, Equation (12), used via `area_decomposition_eq`).
* Section 6.2 (`Derivation of the Area [S_c]`, Equations (13)–(19)).
* Section 6.3 (`The Final Stretch`, Equations (20)–(26)).
* Section 7.2 (`Another Method`, Equations (27)–(30)).
* Figures 1–11 (`(C, B, A) = ((0,0), (3,0), (0,4))`).

## Formalization Notes

* `erratum_lemma_6_1_counterexample`, `erratum_lemma_6_1_union_counterexample`,
  `erratum_lemma_6_2_counterexample`, and `erratum_lemma_6_2_pos_measure_overlap` witness the
  inaccuracies in Lemma 6.1 and Lemma 6.2 documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2507_02896

open MeasureTheory Set
open scoped EuclideanGeometry InnerProductSpace Real

/-! ### Section 6.2 & Section 6.3: Area Derivation and Pythagorean Theorem -/

/-- **Section 6.2 Area Expansion (Equations (12)–(19))**: expanding `[S_c]` via
`[S_a] + [S_b] + [A] + [B] - [C] - [D] - [E] - [F]` (Equation (12)) and simplifying
Equations (13)–(19) eliminates `theta A B C` and yields
`π * c ^ 2 / 8 - a * b / 2 + a * b * (a ^ 2 + b ^ 2) / (2 * c ^ 2)`. -/
theorem semicircleC_area_expansion {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (semicircleC A B C) =
      π * dist A B ^ 2 / 8 - dist B C * dist A C / 2 +
        dist B C * dist A C * (dist B C ^ 2 + dist A C ^ 2) / (2 * dist A B ^ 2) := by
  have hc : dist A B ≠ 0 := (dist_A_B_pos h_right h_a).ne'
  rw [area_decomposition_eq h_right h_a h_b,
    measureReal_semicircleA, measureReal_semicircleB,
    measureReal_regionA h_right h_a h_b, measureReal_regionB h_right h_a h_b,
    measureReal_regionC h_right h_a h_b, measureReal_regionD h_right h_a h_b,
    measureReal_regionE h_right h_a h_b, measureReal_regionF h_right h_a h_b]
  field_simp [hc]
  ring

/-- **Section 6.3 Main Theorem (`The Final Stretch`, Equations (20)–(26))**: equating
`volume.real (semicircleC A B C) = π * c ^ 2 / 8` with `semicircleC_area_expansion` cancels
`π * c ^ 2 / 8` and divides by `a * b / (2 * c ^ 2)` to yield `a ^ 2 + b ^ 2 = c ^ 2`. -/
theorem pythagorean_from_area_decomposition {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    dist B C ^ 2 + dist A C ^ 2 = dist A B ^ 2 := by
  have hc : 0 < dist A B := dist_A_B_pos h_right h_a
  have h1 : π * dist A B ^ 2 / 8 =
      π * dist A B ^ 2 / 8 - dist B C * dist A C / 2 +
        dist B C * dist A C * (dist B C ^ 2 + dist A C ^ 2) / (2 * dist A B ^ 2) :=
    (measureReal_semicircleC A B C).symm.trans (semicircleC_area_expansion h_right h_a h_b)
  have h2 : dist B C * dist A C * (dist B C ^ 2 + dist A C ^ 2) / (2 * dist A B ^ 2) =
      dist B C * dist A C / 2 := by linarith
  field_simp [hc.ne'] at h2
  exact h2

/-- **Pythagorean Theorem for Arbitrary Right Triangles**: for any `A, B, C` in
`EuclideanSpace ℝ (Fin 2)` with `∠ A C B = π / 2` (including degenerate triangles),
`dist B C ^ 2 + dist A C ^ 2 = dist A B ^ 2`. -/
theorem pythagorean_theorem {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2) :
    dist B C ^ 2 + dist A C ^ 2 = dist A B ^ 2 := by
  rcases (dist_nonneg (x := B) (y := C)).eq_or_lt with ha0 | h_a
  · have hBC : B = C := dist_eq_zero.mp ha0.symm
    rw [hBC, dist_self, dist_comm A C]
    ring
  · rcases (dist_nonneg (x := A) (y := C)).eq_or_lt with hb0 | h_b
    · have hAC : A = C := dist_eq_zero.mp hb0.symm
      rw [hAC, dist_self, dist_comm B C]
      ring
    · exact pythagorean_from_area_decomposition h_right h_a h_b

/-! ### Section 7.2: Non-Trigonometric Similarity Proof -/

/-- **Section 7.2 Alternative Proof (`Another Method`, Equations (27)–(30))**: derives
`a ^ 2 + b ^ 2 = c ^ 2` directly from `area_decomposition_eq` using only the similarity-based
region area formulas `measureReal_regionA_via_similarity`–`measureReal_regionF_via_similarity`
(built from Equations (27)–(30) without `sin` or `cos`). -/
theorem pythagorean_via_similarity {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    dist B C ^ 2 + dist A C ^ 2 = dist A B ^ 2 := by
  have hc : 0 < dist A B := dist_A_B_pos h_right h_a
  have h_decomp := area_decomposition_eq h_right h_a h_b
  rw [measureReal_semicircleC, measureReal_semicircleA, measureReal_semicircleB,
    measureReal_regionA_via_similarity h_right h_a h_b,
    measureReal_regionB_via_similarity h_right h_a h_b,
    measureReal_regionC_via_similarity h_right h_a h_b,
    measureReal_regionD_via_similarity h_right h_a h_b,
    measureReal_regionE_via_similarity h_right h_a h_b,
    measureReal_regionF_via_similarity h_right h_a h_b] at h_decomp
  field_simp [hc.ne'] at h_decomp
  have h_mul :
      16 * dist B C * dist A C * (dist B C ^ 2 + dist A C ^ 2) =
        16 * dist B C * dist A C * dist A B ^ 2 := by
    linear_combination -h_decomp
  exact mul_left_cancel₀ (by positivity) h_mul

/-! ### Non-Vacuity Witness (3-4-5 Right Triangle from Figures 1–11) -/

/-- Vertex `A = (0, 4)` of the 3-4-5 right triangle depicted in Figures 1–11. -/
noncomputable def triangle345_A : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.planarPoint 0 4

/-- Vertex `B = (3, 0)` of the 3-4-5 right triangle depicted in Figures 1–11. -/
noncomputable def triangle345_B : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.planarPoint 3 0

/-- Right-angle vertex `C = (0, 0)` of the 3-4-5 right triangle depicted in Figures 1–11. -/
noncomputable def triangle345_C : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.planarPoint 0 0

theorem triangle345_right : ∠ triangle345_A triangle345_C triangle345_B = π / 2 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  simp [triangle345_A, triangle345_B, triangle345_C, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]

theorem triangle345_dist_BC : dist triangle345_B triangle345_C = 3 := by
  rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2]
  simp [triangle345_B, triangle345_C, EuclideanGeometry.planarPoint_apply_zero,
    EuclideanGeometry.planarPoint_apply_one]

theorem triangle345_dist_AC : dist triangle345_A triangle345_C = 4 := by
  rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2]
  simp [triangle345_A, triangle345_C, EuclideanGeometry.planarPoint_apply_zero,
    EuclideanGeometry.planarPoint_apply_one]

theorem triangle345_dist_AB : dist triangle345_A triangle345_B = 5 := by
  have hpyth := pythagorean_from_area_decomposition triangle345_right
    (by rw [triangle345_dist_BC]; norm_num) (by rw [triangle345_dist_AC]; norm_num)
  rw [triangle345_dist_BC, triangle345_dist_AC] at hpyth
  nlinarith [dist_nonneg (x := triangle345_A) (y := triangle345_B)]

theorem triangle345_pointG :
    pointG triangle345_A triangle345_B triangle345_C =
      EuclideanGeometry.planarPoint (48 / 25) (36 / 25) := by
  have hAB : ⟪triangle345_B -ᵥ triangle345_A, triangle345_B -ᵥ triangle345_A⟫_ℝ = 25 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub', triangle345_dist_AB]
    norm_num
  ext i
  fin_cases i
  · rw [pointG_def, hAB, AffineMap.lineMap_apply]
    simp [triangle345_A, triangle345_B, triangle345_C, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
    norm_num
  · rw [pointG_def, hAB, AffineMap.lineMap_apply]
    simp [triangle345_A, triangle345_B, triangle345_C, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
    norm_num

/-- Joint standing-hypothesis non-vacuity witness: the 3-4-5 right triangle
`(A, B, C) = ((0, 4), (3, 0), (0, 0))` satisfies `∠ A C B = π / 2`, `0 < dist B C`,
`0 < dist A C`, and `dist B C ≤ dist A C`. -/
theorem exists_nondegenerate_right_triangle_witness :
    ∃ A B C : EuclideanSpace ℝ (Fin 2),
      ∠ A C B = π / 2 ∧ 0 < dist B C ∧ 0 < dist A C ∧ dist B C ≤ dist A C := by
  refine ⟨triangle345_A, triangle345_B, triangle345_C, triangle345_right, ?_, ?_, ?_⟩
  · rw [triangle345_dist_BC]; norm_num
  · rw [triangle345_dist_AC]; norm_num
  · rw [triangle345_dist_BC, triangle345_dist_AC]; norm_num

/-! ### Compiling Counterexamples for Compiled Source Discrepancies
(`README.md#formalization-notes`) -/

private lemma triangle345_area_AGC :
    volume.real (convexHull ℝ ({triangle345_A,
      pointG triangle345_A triangle345_B triangle345_C, triangle345_C} :
        Set (EuclideanSpace ℝ (Fin 2)))) = 96 / 25 := by
  have ha : 0 < dist triangle345_B triangle345_C := by rw [triangle345_dist_BC]; norm_num
  rw [measureReal_convexHull_right_triangle
    (angle_A_G_C_eq_pi_div_two triangle345_A triangle345_B triangle345_C),
    dist_comm (pointG triangle345_A triangle345_B triangle345_C) triangle345_C,
    dist_A_pointG_eq triangle345_right ha, dist_C_pointG_eq triangle345_right ha,
    triangle345_dist_BC, triangle345_dist_AC, triangle345_dist_AB]
  norm_num

/-- **Counterexample to literal Lemma 6.1 (`Region A Congruence`)**: on the paper's 3-4-5 right
triangle `(A, B, C) = ((0, 4), (3, 0), (0, 0))`, the area of `regionA` on `circleD` is
non-negative (`≥ 0`), whereas `[C] + [D] - [△ A G C] = 2 * π - 192 / 25 < 0`, so the two
quantities cannot be equal. -/
theorem erratum_lemma_6_1_counterexample :
    volume.real (regionA triangle345_A triangle345_B triangle345_C) ≠
      volume.real (regionC triangle345_A triangle345_B triangle345_C) +
        volume.real (regionD triangle345_A triangle345_B triangle345_C) -
        volume.real (convexHull ℝ ({triangle345_A,
          pointG triangle345_A triangle345_B triangle345_C, triangle345_C} :
            Set (EuclideanSpace ℝ (Fin 2)))) := by
  have ha : 0 < dist triangle345_B triangle345_C := by rw [triangle345_dist_BC]; norm_num
  have hb : 0 < dist triangle345_A triangle345_C := by rw [triangle345_dist_AC]; norm_num
  have htri := triangle345_area_AGC
  have hCD := repaired_lemma_6_1_regionCD_sum triangle345_right ha hb
  rw [triangle345_dist_BC, triangle345_dist_AC, triangle345_dist_AB] at hCD
  ring_nf at hCD
  have hA_nn : 0 ≤ volume.real (regionA triangle345_A triangle345_B triangle345_C) :=
    measureReal_nonneg
  have hpi : π < 3.15 := Real.pi_lt_d2
  intro heq
  linarith

/-- **Union counterexample to literal Lemma 6.1 (`Region A Congruence`)**: matching the literal
wording (*"union of the two circular segments bounded by AG and CG minus the area of △AGC"*), on
the 3-4-5 right triangle `[C ∪ D] - [△ A G C] = 2 * π - 192 / 25 < 0` whereas
`[regionA] ≥ 0`. -/
theorem erratum_lemma_6_1_union_counterexample :
    volume.real (regionA triangle345_A triangle345_B triangle345_C) ≠
      volume.real (regionC triangle345_A triangle345_B triangle345_C ∪
        regionD triangle345_A triangle345_B triangle345_C) -
        volume.real (convexHull ℝ ({triangle345_A,
          pointG triangle345_A triangle345_B triangle345_C, triangle345_C} :
            Set (EuclideanSpace ℝ (Fin 2)))) := by
  have ha : 0 < dist triangle345_B triangle345_C := by rw [triangle345_dist_BC]; norm_num
  have hb : 0 < dist triangle345_A triangle345_C := by rw [triangle345_dist_AC]; norm_num
  have htri := triangle345_area_AGC
  have hCD := repaired_lemma_6_1_union triangle345_right ha hb
  rw [triangle345_dist_BC, triangle345_dist_AC, triangle345_dist_AB] at hCD
  ring_nf at hCD
  have hA_nn : 0 ≤ volume.real (regionA triangle345_A triangle345_B triangle345_C) :=
    measureReal_nonneg
  have hpi : π < 3.15 := Real.pi_lt_d2
  intro heq
  linarith

/-- **Counterexample to literal Lemma 6.2 (`Region Partition Exhaustiveness`)**: on the 3-4-5
right triangle `(A, B, C) = ((0, 4), (3, 0), (0, 0))`, the leg semicircles `semicircleA` and
`semicircleB` are not disjoint—they overlap in the lens bounded by `CG`, containing for example
the point `(1/2, 1/2)`. -/
theorem erratum_lemma_6_2_counterexample :
    ¬Disjoint (semicircleA triangle345_A triangle345_B triangle345_C)
      (semicircleB triangle345_A triangle345_B triangle345_C) := by
  have ha : 0 < dist triangle345_B triangle345_C := by rw [triangle345_dist_BC]; norm_num
  have hb : 0 < dist triangle345_A triangle345_C := by rw [triangle345_dist_AC]; norm_num
  have hx : legCoordX triangle345_B triangle345_C
      (EuclideanGeometry.planarPoint (1 / 2) (1 / 2)) = 1 / 2 := by
    rw [legCoordX_def, legUnitX_def, triangle345_dist_BC]
    simp [triangle345_B, triangle345_C, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
  have hy : legCoordY triangle345_A triangle345_C
      (EuclideanGeometry.planarPoint (1 / 2) (1 / 2)) = 1 / 2 := by
    rw [legCoordY_def, legUnitY_def, triangle345_dist_AC]
    simp [triangle345_A, triangle345_C, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
  rw [Set.not_disjoint_iff]
  refine ⟨EuclideanGeometry.planarPoint (1 / 2) (1 / 2), ?_, ?_⟩
  · rw [mem_semicircleA_iff triangle345_right ha hb, triangle345_dist_BC, hx, hy]
    norm_num
  · rw [mem_semicircleB_iff triangle345_right ha hb, triangle345_dist_AC, hx, hy]
    norm_num

/-- **Positive-measure overlap counterexample to literal Lemma 6.2**: on the 3-4-5 right
triangle `(A, B, C) = ((0, 4), (3, 0), (0, 0))`, the open disk `Metric.ball (1/2, 1/2) (1/10)`
lies inside `semicircleA ∩ semicircleB`, so `semicircleA` and `semicircleB` fail to be disjoint
even up to Lebesgue null sets. -/
theorem erratum_lemma_6_2_pos_measure_overlap :
    0 < volume.real (semicircleA triangle345_A triangle345_B triangle345_C ∩
      semicircleB triangle345_A triangle345_B triangle345_C) := by
  have ha : 0 < dist triangle345_B triangle345_C := by rw [triangle345_dist_BC]; norm_num
  have hb : 0 < dist triangle345_A triangle345_C := by rw [triangle345_dist_AC]; norm_num
  set c : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.planarPoint (1 / 2) (1 / 2)
  have hx : ∀ p, legCoordX triangle345_B triangle345_C p = p 0 := by
    intro p
    rw [legCoordX_def, legUnitX_def, triangle345_dist_BC]
    simp [triangle345_B, triangle345_C, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
  have hy : ∀ p, legCoordY triangle345_A triangle345_C p = p 1 := by
    intro p
    rw [legCoordY_def, legUnitY_def, triangle345_dist_AC]
    simp [triangle345_A, triangle345_C, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
  have hsub : Metric.ball c (1 / 10) ⊆
      semicircleA triangle345_A triangle345_B triangle345_C ∩
        semicircleB triangle345_A triangle345_B triangle345_C := by
    intro p hp
    rw [Metric.mem_ball] at hp
    have hsq : dist p c ^ 2 < (1 / 10 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hp dist_nonneg (by norm_num)
    rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2] at hsq
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, c,
      EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one] at hsq
    have hx0 : 2 / 5 ≤ p 0 := by nlinarith [sq_nonneg (p 1 - 1 / 2)]
    have hx1 : p 0 ≤ 3 / 5 := by nlinarith [sq_nonneg (p 1 - 1 / 2)]
    have hy0 : 2 / 5 ≤ p 1 := by nlinarith [sq_nonneg (p 0 - 1 / 2)]
    have hy1 : p 1 ≤ 3 / 5 := by nlinarith [sq_nonneg (p 0 - 1 / 2)]
    refine ⟨?_, ?_⟩
    · rw [mem_semicircleA_iff triangle345_right ha hb, triangle345_dist_BC, hx p, hy p]
      exact ⟨by nlinarith, by linarith⟩
    · rw [mem_semicircleB_iff triangle345_right ha hb, triangle345_dist_AC, hx p, hy p]
      exact ⟨by nlinarith, by linarith⟩
  have hball_pos : 0 < volume (Metric.ball c (1 / 10)) :=
    Metric.measure_ball_pos volume c (by norm_num)
  have hinter_pos : 0 < volume (semicircleA triangle345_A triangle345_B triangle345_C ∩
      semicircleB triangle345_A triangle345_B triangle345_C) :=
    lt_of_lt_of_le hball_pos (measure_mono hsub)
  have hcomp : IsCompact (semicircleA triangle345_A triangle345_B triangle345_C) := by
    rw [semicircleA_def, semicircle_eq_circularSegment_pi]
    exact isCompact_circularSegment _ _ _ _
  have hinter_ne_top : volume (semicircleA triangle345_A triangle345_B triangle345_C ∩
      semicircleB triangle345_A triangle345_B triangle345_C) ≠ ⊤ :=
    ne_top_of_le_ne_top hcomp.measure_lt_top.ne (measure_mono Set.inter_subset_left)
  rw [MeasureTheory.measureReal_def]
  exact ENNReal.toReal_pos hinter_pos.ne' hinter_ne_top

end Papers.arxiv_2507_02896
