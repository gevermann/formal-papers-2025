module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Roychowdhury, "Optimal
   Quantization on Spherical Surfaces: Continuous and Discrete Models -- A Beginner-Friendly
   Expository Study", arXiv:2511.05099, https://arxiv.org/abs/2511.05099. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05099.MeasureScalingAndDirac
public import Papers.arxiv_2511_05099.SphericalCurves

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Worked Examples of Continuous and Discrete Spherical Quantization (Examples 8.1–8.4)

Formalization of Examples 8.1–8.4 in Section 8 of Mrinal Kanti Roychowdhury, *Optimal
Quantization on Spherical Surfaces: Continuous and Discrete Models -- A Beginner-Friendly
Expository Study* (`arXiv:2511.05099`, staged TeX dated 2025-12-24), and the counterexample to
Theorem 6.2.3(ii), verified with standard Lean axioms. Shared radial projection onto
`GeodesicUnitSphere`, metric scaling invariance, finite Dirac-sum integration lemmas, and
`discreteUniformArc*` measures live in `MeasureScalingAndDirac`.

## Main declarations

* **Examples 8.1–8.4 (curves and discrete arcs)**: `example_equator_three`,
  `example_smallCircle_pi_div_three_four`, `example_greatArc_pi_two`,
  `example_discreteArc_nine_three`, and `erratum_thm_discrete_arc_nine_three`.

## Source correspondence

* **Example 8.1**: `example_equator_three` (equator `Γ`, `n = 3`, `V_3 = π ^ 2 / 27`, optimal
  codebook and Voronoi cells on `uniformEquatorMeasure`).
* **Example 8.2**: `example_smallCircle_pi_div_three_four` (latitude `π / 3`, `n = 4`,
  `V_4 = π ^ 2 / 192`, optimal codebook and Voronoi cells on `uniformSmallCircleMeasure`).
* **Example 8.3**: `example_greatArc_pi_two` (great arc of length `π`, `n = 2`,
  `V_2 = π ^ 2 / 48`).
* **Example 8.4 & Theorem 6.2.3(ii)**: `example_discreteArc_nine_three` and
  `erratum_thm_discrete_arc_nine_three`.

## Formalization Notes

* **Theorem 6.2.3(ii) (`erratum_thm_discrete_arc_nine_three`)**: For `m = 9` equally spaced
  points spanning an arc of length `L > 0` with `n = 3` clusters, the adjacent spacing is
  `L / (m - 1) = L / 8`, giving `V_3 = L ^ 2 / 96`, whereas substituting `k * L / m = k * L / 9`
  in Theorem 6.2.3(ii) yields `2 * L ^ 2 / 243 ≠ L ^ 2 / 96`.
-/

public section
noncomputable section

namespace Papers.arxiv_2511_05099

open Filter Metric MeasureTheory Set
open EuclideanGeometry (curveArcLength)
open scoped ENNReal NNReal Topology InnerProductSpace Real
open scoped Papers.arxiv_2511_05099

/-! ### 1. Worked Examples 8.1–8.4 (One-Dimensional Geodesic Curves and Discrete Arcs) -/

/-- **Example 8.1 (Equator `Γ` with `n = 3`)**: on the unit equator `GeodesicEquator 1 one_pos`
of total arc length `2 * π`, the `3` equally spaced codepoints `c₀, c₁, c₂` at longitudes `0`,
`2 * π / 3`, `4 * π / 3` lie on `equatorSet 1` at pairwise intrinsic and ambient spherical distance
`2 * π / 3`, form an optimal `3`-mean codebook for `uniformEquatorMeasure one_pos` with Voronoi
cells of length `2 * π / 3` centered at the codepoints, and achieve quantization error
`(2 * π) ^ 2 / (12 * 3 ^ 2) = 4 * π ^ 2 / 108 = π ^ 2 / 27`, minimizing the `3`-cell uniform
distortion over all partitions `h₁ + h₂ + h₃ = 2 * π`. -/
theorem example_equator_three :
    let _ := Classical.decEq (GeodesicEquator 1 one_pos)
    let P := uniformEquatorMeasure one_pos
    let c₀ := equatorPoint one_pos 0
    let c₁ := equatorPoint one_pos (2 * π / 3)
    let c₂ := equatorPoint one_pos (4 * π / 3)
    let αOpt : Finset (GeodesicEquator 1 one_pos) := {c₀, c₁, c₂}
    curveArcLength (fun θ ↦ geographicalCoordVec 1 0 θ) 0 (2 * π) = 2 * π ∧
    (c₀.1.val ∈ equatorSet 1 ∧ c₁.1.val ∈ equatorSet 1 ∧ c₂.1.val ∈ equatorSet 1) ∧
    (dist c₀ c₁ = 2 * π / 3 ∧ dist c₁ c₂ = 2 * π / 3 ∧ dist c₂ c₀ = 2 * π / 3) ∧
    (sphericalDist 1 c₀.1.val c₁.1.val = 2 * π / 3 ∧
      sphericalDist 1 c₁.1.val c₂.1.val = 2 * π / 3 ∧
      sphericalDist 1 c₂.1.val c₀.1.val = 2 * π / 3) ∧
    ProbabilityTheory.IsOptimalNMeans 3 P αOpt ∧
    (∀ k : Fin 3,
      ProbabilityTheory.voronoiRegion αOpt (equatorPoint one_pos ((k : ℝ) * (2 * π / 3))) =
        equatorIsometryEquiv one_pos '' ((fun t : ℝ ↦ (t : AddCircle (2 * π * 1))) ''
          {t : ℝ | |t - (k : ℝ) * (2 * π / 3)| ≤ π / 3})) ∧
    ProbabilityTheory.quantizationError 3 P = (2 * π) ^ 2 / (12 * 3 ^ 2) ∧
    ProbabilityTheory.quantizationError 3 P = 4 * π ^ 2 / 108 ∧
    ProbabilityTheory.quantizationError 3 P = π ^ 2 / 27 ∧
    (3 : ℝ) * ((1 / (2 * π)) *
      (∫ s in (-π / 3)..(π / 3), (s - 0) ^ 2 * (1 : ℝ))) = (2 * π) ^ 2 / (12 * 3 ^ 2) ∧
    (2 * π) ^ 2 / (12 * 3 ^ 2) = π ^ 2 / 27 ∧
    ∀ h₁ h₂ h₃ : ℝ, 0 ≤ h₁ → 0 ≤ h₂ → 0 ≤ h₃ → h₁ + h₂ + h₃ = 2 * π →
      π ^ 2 / 27 ≤ (h₁ ^ 3 + h₂ ^ 3 + h₃ ^ 3) / (12 * (2 * π)) := by
  intro _ P c₀ c₁ c₂ αOpt
  have hlen : curveArcLength (fun θ ↦ geographicalCoordVec 1 0 θ) 0 (2 * π) = 2 * π := by
    simpa using curveArcLength_equator zero_le_one
  have hc₀ : c₀.1.val ∈ equatorSet 1 := c₀.2
  have hc₁ : c₁.1.val ∈ equatorSet 1 := c₁.2
  have hc₂ : c₂.1.val ∈ equatorSet 1 := c₂.2
  have hsd₀₁ : sphericalDist 1 c₀.1.val c₁.1.val = 2 * π / 3 := by
    simp only [c₀, c₁, equatorPoint_val]
    rw [sphericalDist_geographicalCoord zero_lt_one]
    have hcos : Real.cos (0 - 2 * π / 3) = Real.cos (2 * π / 3) := by
      rw [zero_sub, Real.cos_neg]
    simp only [one_mul, Real.sin_zero, zero_mul, Real.cos_zero, zero_add, hcos]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  have hsd₁₂ : sphericalDist 1 c₁.1.val c₂.1.val = 2 * π / 3 := by
    simp only [c₁, c₂, equatorPoint_val]
    rw [sphericalDist_geographicalCoord zero_lt_one]
    have hcos : Real.cos (2 * π / 3 - 4 * π / 3) = Real.cos (2 * π / 3) := by
      rw [show 2 * π / 3 - 4 * π / 3 = -(2 * π / 3) by ring, Real.cos_neg]
    simp only [one_mul, Real.sin_zero, zero_mul, Real.cos_zero, zero_add, hcos]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  have hsd₂₀ : sphericalDist 1 c₂.1.val c₀.1.val = 2 * π / 3 := by
    simp only [c₂, c₀, equatorPoint_val]
    rw [sphericalDist_geographicalCoord zero_lt_one]
    have hcos : Real.cos (4 * π / 3 - 0) = Real.cos (2 * π / 3) := by
      rw [sub_zero, show 4 * π / 3 = 2 * π - 2 * π / 3 by ring, Real.cos_two_pi_sub]
    simp only [one_mul, Real.sin_zero, zero_mul, Real.cos_zero, zero_add, hcos]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  have hstr := thm_equator_structure one_pos (by norm_num : 1 ≤ 3)
  have hvn := thm_equator_Vn one_pos (by norm_num : 1 ≤ 3)
  have hpt : ∀ k : Fin 3, equatorIsometryEquiv one_pos
      ((0 + (k : ℝ) * (2 * π * 1) / (3 : ℝ) : ℝ) : AddCircle (2 * π * 1)) =
      equatorPoint one_pos ((k : ℝ) * (2 * π / 3)) := fun k ↦ by
    rw [equatorPoint_def]; congr 2; ring
  have hα_eq : αOpt = Finset.univ.image fun k : Fin 3 ↦ equatorIsometryEquiv one_pos
      ((0 + (k : ℝ) * (2 * π * 1) / (3 : ℝ) : ℝ) : AddCircle (2 * π * 1)) := by
    simp_rw [hpt]
    ext x
    simp only [αOpt, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, congrArg (equatorPoint one_pos) (by norm_num)⟩
      · exact ⟨1, congrArg (equatorPoint one_pos) (by norm_num)⟩
      · exact ⟨2, congrArg (equatorPoint one_pos) (by norm_num; ring)⟩
    · rintro ⟨k, rfl⟩
      fin_cases k
      · left; exact congrArg (equatorPoint one_pos) (by norm_num)
      · right; left; exact congrArg (equatorPoint one_pos) (by norm_num)
      · right; right; exact congrArg (equatorPoint one_pos) (by norm_num; ring)
  have hopt : ProbabilityTheory.IsOptimalNMeans 3 P αOpt :=
    (hstr.1 αOpt).2 ⟨0, hα_eq⟩
  have hvor : ∀ k : Fin 3,
      ProbabilityTheory.voronoiRegion αOpt (equatorPoint one_pos ((k : ℝ) * (2 * π / 3))) =
        equatorIsometryEquiv one_pos '' ((fun t : ℝ ↦ (t : AddCircle (2 * π * 1))) ''
          {t : ℝ | |t - (k : ℝ) * (2 * π / 3)| ≤ π / 3}) := by
    intro k
    have hk := hstr.2 0 k
    dsimp only at hk
    rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at hk
    have hset : {t : ℝ | |t - (0 + (k : ℝ) * (2 * π * 1) / (3 : ℝ))| ≤ π * 1 / (3 : ℝ)} =
        {t : ℝ | |t - (k : ℝ) * (2 * π / 3)| ≤ π / 3} := by
      ext t; simp only [mem_ofPred_eq]
      rw [show 0 + (k : ℝ) * (2 * π * 1) / (3 : ℝ) = (k : ℝ) * (2 * π / 3) by ring,
        show π * 1 / (3 : ℝ) = π / 3 by ring]
    rw [← hα_eq, hpt k, hset] at hk
    exact hk
  have herr1 : ProbabilityTheory.quantizationError 3 P = (2 * π) ^ 2 / (12 * 3 ^ 2) := by
    dsimp only [P]; rw [hvn.1]; ring
  have herr2 : ProbabilityTheory.quantizationError 3 P = 4 * π ^ 2 / 108 := by
    rw [herr1]; ring
  have herr3 : ProbabilityTheory.quantizationError 3 P = π ^ 2 / 27 := by
    rw [herr1]; ring
  have hint_cell : ∫ s in (-π / 3)..(π / 3), (s - 0) ^ 2 * (1 : ℝ) =
      (1 : ℝ) * (π / 3 - (-π / 3)) ^ 3 / 12 := by
    have hmid := (intervalWeightedSq_const_midpoint (by linarith [Real.pi_pos] : -π / 3 < π / 3)
      zero_lt_one).1
    simpa [show (-π / 3 + π / 3) / 2 = 0 by ring] using hmid
  have hval : (3 : ℝ) * ((1 / (2 * π)) *
      (∫ s in (-π / 3)..(π / 3), (s - 0) ^ 2 * (1 : ℝ))) = (2 * π) ^ 2 / (12 * 3 ^ 2) := by
    rw [hint_cell]; have hpi : π ≠ 0 := Real.pi_ne_zero; field_simp; ring
  refine ⟨hlen, ⟨hc₀, hc₁, hc₂⟩, ⟨hsd₀₁, hsd₁₂, hsd₂₀⟩, ⟨hsd₀₁, hsd₁₂, hsd₂₀⟩, hopt, hvor,
    herr1, herr2, herr3, hval, by ring, ?_⟩
  intro h₁ h₂ h₃ hh₁ hh₂ hh₃ hsum
  have hpi : 0 < π := Real.pi_pos
  have hid : 9 * (h₁ ^ 3 + h₂ ^ 3 + h₃ ^ 3) - (h₁ + h₂ + h₃) ^ 3 =
      3 * ((h₁ + h₂) * (h₁ - h₂) ^ 2 + (h₂ + h₃) * (h₂ - h₃) ^ 2 +
        (h₃ + h₁) * (h₃ - h₁) ^ 2) +
      (h₁ + h₂ + h₃) * ((h₁ - h₂) ^ 2 + (h₂ - h₃) ^ 2 + (h₃ - h₁) ^ 2) := by ring
  rw [hsum] at hid
  have hge : (2 * π) ^ 3 ≤ 9 * (h₁ ^ 3 + h₂ ^ 3 + h₃ ^ 3) := by
    nlinarith [sq_nonneg (h₁ - h₂), sq_nonneg (h₂ - h₃), sq_nonneg (h₃ - h₁)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Example 8.2 (Small circle at latitude `λ = π / 3` with `n = 4`)**:
`smallCircleLat 1 (π / 3)` is a genuine small circle with intrinsic circumference
`L_{π/3} = 2 * π * Real.cos (π / 3) = π`. On `SmallCircleArc one_pos hlam` with uniform
measure `uniformSmallCircleMeasure one_pos hlam`, the `4` equally spaced codepoints at longitudes
`0`, `π / 2`, `π`, `3 * π / 2` form an optimal `4`-mean codebook with Voronoi cells of arc length
`L_{π/3} / 4`, achieving quantization error `L_{π/3} ^ 2 / (12 * 4 ^ 2) = π ^ 2 / 192`, which
minimizes the `4`-cell uniform distortion over all partitions `h₁ + h₂ + h₃ + h₄ = π`. -/
theorem example_smallCircle_pi_div_three_four :
    let hlam : π / 3 ∈ Ioo (-π / 2) (π / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    let _ := Classical.decEq (SmallCircleArc one_pos hlam)
    let P := uniformSmallCircleMeasure one_pos hlam
    let L_lam : ℝ := 2 * π * Real.cos (π / 3)
    let αOpt : Finset (SmallCircleArc one_pos hlam) :=
      {smallCirclePoint one_pos hlam 0, smallCirclePoint one_pos hlam (π / 2),
        smallCirclePoint one_pos hlam π, smallCirclePoint one_pos hlam (3 * π / 2)}
    IsSmallCircle 1 (smallCircleLat 1 (π / 3)) ∧
    (curveArcLength (fun θ ↦ geographicalCoordVec 1 (π / 3) θ) 0 (2 * π) = L_lam ∧
      L_lam = π) ∧
    ProbabilityTheory.IsOptimalNMeans 4 P αOpt ∧
    (∀ k : Fin 4,
      ProbabilityTheory.voronoiRegion αOpt (smallCirclePoint one_pos hlam ((k : ℝ) * (π / 2))) =
        smallCircleIsometryEquiv one_pos hlam ''
          ((fun t : ℝ ↦ (t : AddCircle (2 * π * 1 * Real.cos (π / 3)))) ''
            {t : ℝ | |t - (k : ℝ) * (L_lam / 4)| ≤ L_lam / 8})) ∧
    ProbabilityTheory.quantizationError 4 P = L_lam ^ 2 / (12 * 4 ^ 2) ∧
    ProbabilityTheory.quantizationError 4 P = π ^ 2 / 192 ∧
    (4 : ℝ) * ((1 / π) *
      (∫ s in (-π / 8)..(π / 8), (s - 0) ^ 2 * (1 : ℝ))) = π ^ 2 / (12 * 4 ^ 2) ∧
    π ^ 2 / (12 * 4 ^ 2) = π ^ 2 / 192 ∧
    ∀ h₁ h₂ h₃ h₄ : ℝ, 0 ≤ h₁ → 0 ≤ h₂ → 0 ≤ h₃ → 0 ≤ h₄ →
      h₁ + h₂ + h₃ + h₄ = π →
      π ^ 2 / 192 ≤ (h₁ ^ 3 + h₂ ^ 3 + h₃ ^ 3 + h₄ ^ 3) / (12 * π) := by
  intro hlam _ P L_lam αOpt
  have hpi : 0 < π := Real.pi_pos
  have hsc : IsSmallCircle 1 (smallCircleLat 1 (π / 3)) :=
    isSmallCircle_smallCircleLat zero_lt_one hlam (by linarith)
  have hlen1 : curveArcLength (fun θ ↦ geographicalCoordVec 1 (π / 3) θ) 0 (2 * π) = L_lam := by
    simpa [L_lam] using curveArcLength_smallCircleLat zero_le_one ⟨hlam.1.le, hlam.2.le⟩
  have hlen2 : L_lam = π := by dsimp [L_lam]; rw [Real.cos_pi_div_three]; ring
  have hsm := thm_small_circle one_pos hlam (by norm_num : 1 ≤ 4)
  have hpt : ∀ k : Fin 4, smallCircleIsometryEquiv one_pos hlam
      ((0 + (k : ℝ) * (2 * π * 1 * Real.cos (π / 3)) / (4 : ℝ) : ℝ) :
        AddCircle (2 * π * 1 * Real.cos (π / 3))) =
      smallCirclePoint one_pos hlam ((k : ℝ) * (π / 2)) := fun k ↦ by
    rw [smallCirclePoint_def]; congr 2; ring
  have hα_eq : αOpt = Finset.univ.image fun k : Fin 4 ↦ smallCircleIsometryEquiv one_pos hlam
      ((0 + (k : ℝ) * (2 * π * 1 * Real.cos (π / 3)) / (4 : ℝ) : ℝ) :
        AddCircle (2 * π * 1 * Real.cos (π / 3))) := by
    simp_rw [hpt]
    ext x
    simp only [αOpt, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, congrArg (smallCirclePoint one_pos hlam) (by norm_num)⟩
      · exact ⟨1, congrArg (smallCirclePoint one_pos hlam) (by norm_num)⟩
      · exact ⟨2, congrArg (smallCirclePoint one_pos hlam) (by norm_num; ring)⟩
      · exact ⟨3, congrArg (smallCirclePoint one_pos hlam) (by norm_num; ring)⟩
    · rintro ⟨k, rfl⟩
      fin_cases k
      · left; exact congrArg (smallCirclePoint one_pos hlam) (by norm_num)
      · right; left; exact congrArg (smallCirclePoint one_pos hlam) (by norm_num)
      · right; right; left; exact congrArg (smallCirclePoint one_pos hlam) (by norm_num; ring)
      · right; right; right; exact congrArg (smallCirclePoint one_pos hlam) (by norm_num; ring)
  have hopt : ProbabilityTheory.IsOptimalNMeans 4 P αOpt := (hsm.1 αOpt).2 ⟨0, hα_eq⟩
  have hvor : ∀ k : Fin 4,
      ProbabilityTheory.voronoiRegion αOpt (smallCirclePoint one_pos hlam ((k : ℝ) * (π / 2))) =
        smallCircleIsometryEquiv one_pos hlam ''
          ((fun t : ℝ ↦ (t : AddCircle (2 * π * 1 * Real.cos (π / 3)))) ''
            {t : ℝ | |t - (k : ℝ) * (L_lam / 4)| ≤ L_lam / 8}) := by
    intro k
    have hk := hsm.2.1 0 k
    dsimp only at hk
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num] at hk
    have hset : {t : ℝ | |t - (0 + (k : ℝ) * (2 * π * 1 * Real.cos (π / 3)) / (4 : ℝ))| ≤
          2 * π * 1 * Real.cos (π / 3) / (2 * (4 : ℝ))} =
        {t : ℝ | |t - (k : ℝ) * (L_lam / 4)| ≤ L_lam / 8} := by
      ext t
      simp only [mem_ofPred_eq, L_lam]
      rw [show (0 : ℝ) + (k : ℝ) * (2 * π * 1 * Real.cos (π / 3)) / (4 : ℝ) =
          (k : ℝ) * (2 * π * Real.cos (π / 3) / 4) by ring,
        show 2 * π * 1 * Real.cos (π / 3) / (2 * (4 : ℝ)) = 2 * π * Real.cos (π / 3) / 8 by ring]
    rw [← hα_eq, hpt k, hset] at hk
    exact hk
  have herr1 : ProbabilityTheory.quantizationError 4 P = L_lam ^ 2 / (12 * 4 ^ 2) := by
    dsimp only [P, L_lam]; rw [hsm.2.2.1]; rw [Real.cos_pi_div_three]; ring
  have herr2 : ProbabilityTheory.quantizationError 4 P = π ^ 2 / 192 := by
    rw [herr1, hlen2]; ring
  have hint_cell : ∫ s in (-π / 8)..(π / 8), (s - 0) ^ 2 * (1 : ℝ) =
      (1 : ℝ) * (π / 8 - (-π / 8)) ^ 3 / 12 := by
    have hmid := (intervalWeightedSq_const_midpoint (by linarith : -π / 8 < π / 8)
      zero_lt_one).1
    simpa [show (-π / 8 + π / 8) / 2 = 0 by ring] using hmid
  have hval : (4 : ℝ) * ((1 / π) *
      (∫ s in (-π / 8)..(π / 8), (s - 0) ^ 2 * (1 : ℝ))) = π ^ 2 / (12 * 4 ^ 2) := by
    rw [hint_cell]; have hpne : π ≠ 0 := hpi.ne'; field_simp; ring
  refine ⟨hsc, ⟨hlen1, hlen2⟩, hopt, hvor, herr1, herr2, hval, by ring, ?_⟩
  intro h₁ h₂ h₃ h₄ hh₁ hh₂ hh₃ hh₄ hsum
  have h12 : (h₁ + h₂) ^ 3 ≤ 4 * (h₁ ^ 3 + h₂ ^ 3) := by
    nlinarith [sq_nonneg (h₁ - h₂), add_nonneg hh₁ hh₂]
  have h34 : (h₃ + h₄) ^ 3 ≤ 4 * (h₃ ^ 3 + h₄ ^ 3) := by
    nlinarith [sq_nonneg (h₃ - h₄), add_nonneg hh₃ hh₄]
  have h1234 : (h₁ + h₂ + h₃ + h₄) ^ 3 ≤ 4 * ((h₁ + h₂) ^ 3 + (h₃ + h₄) ^ 3) := by
    have hpos : 0 ≤ (h₁ + h₂) + (h₃ + h₄) := by linarith
    have hsq : 0 ≤ ((h₁ + h₂) - (h₃ + h₄)) ^ 2 := sq_nonneg _
    nlinarith
  rw [hsum] at h1234
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma pointSetDist_pair {M : Type*} [PseudoMetricSpace M] [DecidableEq M] (a b : M)
    (h : ({a, b} : Finset M).Nonempty) (x : M) :
    pointSetDist {a, b} h x = min (dist x a) (dist x b) := by
  rw [pointSetDist_def]
  refine le_antisymm
    (le_min (Finset.inf'_le _ (by simp)) (Finset.inf'_le _ (by simp)))
    (Finset.le_inf' h _ fun c hc ↦ ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- **Example 8.3 (Great circular arc of length `L = π` with `n = 2`)**: for the uniform
arc-length probability measure `P = (ENNReal.ofReal π)⁻¹ • volume.restrict (Set.Icc 0 π)`,
the two equal sub-arcs `[0, π / 2]` and `[π / 2, π]` of length `π / 2` have midpoints
`π / 4` and `3 * π / 4` (at distance `π / 4` from the endpoints `0` and `π`), `{π / 4, 3 * π / 4}`
is an optimal `2`-codebook, and
`ProbabilityTheory.quantizationError 2 P = π ^ 2 / (12 * 2 ^ 2) = π ^ 2 / 48`. -/
theorem example_greatArc_pi_two :
    let P : Measure ℝ := (ENNReal.ofReal π)⁻¹ • volume.restrict (Icc 0 π)
    let α : Finset ℝ := {π / 4, 3 * π / 4}
    dist (0 : ℝ) (π / 4) = π / 4 ∧
    dist π (3 * π / 4) = π / 4 ∧
    ProbabilityTheory.IsOptimalNMeans 2 P α ∧
    ProbabilityTheory.quantizationError 2 P = π ^ 2 / (12 * 2 ^ 2) ∧
    ProbabilityTheory.quantizationError 2 P = π ^ 2 / 48 := by
  intro P α
  have hpi : 0 < π := Real.pi_pos
  have hpne : π ≠ 0 := hpi.ne'
  have hα_ne : α.Nonempty := by simp [α]
  have hα_card : α.card ≤ 2 := by
    have hne : (π / 4 : ℝ) ≠ 3 * π / 4 := by linarith
    simp [α, hne]
  have hd0 : dist (0 : ℝ) (π / 4) = π / 4 := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)]
  have hd1 : dist π (3 * π / 4) = π / 4 := by
    rw [Real.dist_eq, show π - 3 * π / 4 = π / 4 by ring, abs_of_pos (by positivity)]
  have hdist_P : ∀ (β : Finset ℝ) (hβ : β.Nonempty),
      ProbabilityTheory.distortionError P β =
        (1 / π) * ∫ s in (0 : ℝ)..π, pointSetDist β hβ s ^ 2 := by
    intro β hβ
    rw [← distortionOrder_two_eq_distortionError _ β hβ, distortionOrder_def]
    simp only [P, Real.rpow_two]
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpi.le, smul_eq_mul,
      one_div, intervalIntegral.integral_of_le hpi.le, setIntegral_congr_set Ioc_ae_eq_Icc]
  have hα_dist : ProbabilityTheory.distortionError P α = π ^ 2 / 48 := by
    rw [hdist_P α hα_ne]
    have hcont : IntervalIntegrable (fun s ↦ pointSetDist α hα_ne s ^ 2) volume 0 π :=
      ((continuous_pointSetDist hα_ne).pow 2).intervalIntegrable 0 π
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
      (hcont.mono_set (by
        rw [Set.uIcc_of_le (by positivity), Set.uIcc_of_le hpi.le]
        exact Icc_subset_Icc_right (by linarith)))
      (hcont.mono_set (by
        rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hpi.le]
        exact Icc_subset_Icc_left (by linarith)))]
    have hleft : ∫ s in (0 : ℝ)..(π / 2), pointSetDist α hα_ne s ^ 2 =
        ∫ s in (0 : ℝ)..(π / 2), (s - π / 4) ^ 2 * (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at hs
      have hpt : pointSetDist α hα_ne s = |s - π / 4| := by
        dsimp only [α]
        rw [pointSetDist_pair (π / 4) (3 * π / 4) hα_ne s, Real.dist_eq, Real.dist_eq]
        exact min_eq_left (sq_le_sq.1 (by nlinarith [hs.1, hs.2]))
      rw [hpt, sq_abs, mul_one]
    have hright : ∫ s in (π / 2)..π, pointSetDist α hα_ne s ^ 2 =
        ∫ s in (π / 2)..π, (s - 3 * π / 4) ^ 2 * (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (by linarith : π / 2 ≤ π)] at hs
      have hpt : pointSetDist α hα_ne s = |s - 3 * π / 4| := by
        dsimp only [α]
        rw [pointSetDist_pair (π / 4) (3 * π / 4) hα_ne s, Real.dist_eq, Real.dist_eq]
        exact min_eq_right (sq_le_sq.1 (by nlinarith [hs.1, hs.2]))
      rw [hpt, sq_abs, mul_one]
    rw [hleft, hright]
    have hm1 :=
      (intervalWeightedSq_const_midpoint (by positivity : (0 : ℝ) < π / 2) zero_lt_one).1
    have hm2 := (intervalWeightedSq_const_midpoint (by linarith : π / 2 < π) zero_lt_one).1
    rw [show (0 + π / 2) / 2 = π / 4 by ring] at hm1
    rw [show (π / 2 + π) / 2 = 3 * π / 4 by ring] at hm2
    rw [hm1, hm2]; field_simp; ring
  have hlower :
      ∀ (β : Finset ℝ) (hβ : β.Nonempty),
        β.card ≤ 2 → π ^ 2 / 48 ≤ ProbabilityTheory.distortionError P β := by
    intro β hβ hcard
    rw [hdist_P β hβ]
    have hcases : β.card = 1 ∨ β.card = 2 := by have := hβ.card_pos; omega
    rcases hcases with h1 | h2
    · rcases Finset.card_eq_one.1 h1 with ⟨a, rfl⟩
      have hpt : ∫ s in (0 : ℝ)..π, pointSetDist {a} (Finset.singleton_nonempty a) s ^ 2 =
          ∫ s in (0 : ℝ)..π, (s - a) ^ 2 * (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp [pointSetDist_def, Real.dist_eq, sq_abs]
      rw [hpt]
      have hmin := ((intervalWeightedSq_const_midpoint hpi zero_lt_one).2 a).1
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hpi]
      have hmul : π ^ 2 / 48 * π ≤ (1 : ℝ) * (π - 0) ^ 3 / 12 := by nlinarith
      exact hmul.trans hmin
    · rcases Finset.card_eq_two.1 h2 with ⟨a, b, hab, rfl⟩
      clear hcard h2
      revert hβ
      wlog hle : a ≤ b generalizing a b
      · intro hβ
        simp only [Finset.pair_comm]
        exact this b a hab.symm (le_of_not_ge hle) (Finset.pair_comm a b ▸ hβ)
      intro hβ
      let c : ℝ := max 0 (min π ((a + b) / 2))
      have hc0 : 0 ≤ c := le_max_left _ _
      have hcpi : c ≤ π := max_le hpi.le (min_le_left _ _)
      have hcont : IntervalIntegrable (fun s ↦ pointSetDist {a, b} hβ s ^ 2) volume 0 π :=
        ((continuous_pointSetDist hβ).pow 2).intervalIntegrable 0 π
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := c)
        (hcont.mono_set (by
          rw [Set.uIcc_of_le hc0, Set.uIcc_of_le hpi.le]
          exact Icc_subset_Icc_right hcpi))
        (hcont.mono_set (by
          rw [Set.uIcc_of_le hcpi, Set.uIcc_of_le hpi.le]
          exact Icc_subset_Icc_left hc0))]
      have hleft_ge : c ^ 3 / 12 ≤ ∫ s in (0 : ℝ)..c, pointSetDist {a, b} hβ s ^ 2 := by
        rcases hc0.eq_or_lt with h0 | hc_pos
        · simp [← h0]
        · have heq : ∫ s in (0 : ℝ)..c, pointSetDist {a, b} hβ s ^ 2 =
              ∫ s in (0 : ℝ)..c, (s - a) ^ 2 * (1 : ℝ) := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [Set.uIcc_of_le hc_pos.le] at hs
            have hmin_pos : 0 < min π ((a + b) / 2) := by
              rcases max_cases (0 : ℝ) (min π ((a + b) / 2)) with ⟨h, _⟩ | ⟨h, _⟩
              · dsimp [c] at hc_pos; linarith
              · exact lt_of_lt_of_le hc_pos h.le
            have hsm : s ≤ (a + b) / 2 :=
              hs.2.trans ((max_le hmin_pos.le le_rfl).trans (min_le_right _ _))
            have hpt : pointSetDist {a, b} hβ s = |s - a| := by
              rw [pointSetDist_pair a b hβ s, Real.dist_eq, Real.dist_eq]
              exact min_eq_left (sq_le_sq.1 (by nlinarith))
            rw [hpt, sq_abs, mul_one]
          rw [heq]; simpa using ((intervalWeightedSq_const_midpoint hc_pos zero_lt_one).2 a).1
      have hright_ge : (π - c) ^ 3 / 12 ≤ ∫ s in c..π, pointSetDist {a, b} hβ s ^ 2 := by
        rcases hcpi.eq_or_lt with hpi' | hc_lt
        · simp [hpi']
        · have heq : ∫ s in c..π, pointSetDist {a, b} hβ s ^ 2 =
              ∫ s in c..π, (s - b) ^ 2 * (1 : ℝ) := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [Set.uIcc_of_le hc_lt.le] at hs
            have hlt_pi : min π ((a + b) / 2) < π :=
              lt_of_le_of_lt (le_max_right _ _) hc_lt
            have hmin_eq : min π ((a + b) / 2) = (a + b) / 2 := by
              rcases min_cases π ((a + b) / 2) with ⟨h, _⟩ | ⟨h, _⟩
              · linarith
              · exact h
            have hle_c : (a + b) / 2 ≤ c := by
              have hle_max : min π ((a + b) / 2) ≤ c := le_max_right _ _
              rwa [hmin_eq] at hle_max
            have hsm : (a + b) / 2 ≤ s := hle_c.trans hs.1
            have hpt : pointSetDist {a, b} hβ s = |s - b| := by
              rw [pointSetDist_pair a b hβ s, Real.dist_eq, Real.dist_eq]
              exact min_eq_right (sq_le_sq.1 (by nlinarith))
            rw [hpt, sq_abs, mul_one]
          rw [heq]; simpa using ((intervalWeightedSq_const_midpoint hc_lt zero_lt_one).2 b).1
      have hcube : π ^ 3 / 4 ≤ c ^ 3 + (π - c) ^ 3 := by
        nlinarith [sq_nonneg (c - π / 2)]
      rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hpi]
      nlinarith
  have hq : ProbabilityTheory.quantizationError 2 P = π ^ 2 / 48 := by
    rw [← quantErrorOrder_two_eq_quantizationError]
    refine le_antisymm ?_ ((le_quantErrorOrder_iff (by norm_num)).2 fun β hβ hcard ↦ ?_)
    · rw [quantErrorOrder_two_eq_quantizationError, ← hα_dist]
      exact ProbabilityTheory.quantizationError_le_distortionError hα_ne hα_card
    · rw [distortionOrder_two_eq_distortionError]; exact hlower β hβ hcard
  refine ⟨hd0, hd1, ProbabilityTheory.isOptimalNMeans_iff_distortionError_eq_quantizationError.2
    ⟨hα_ne, hα_card, hα_dist.trans hq.symm⟩, hq.trans (by ring), hq⟩

private lemma distortionError_discreteUniformArc_nine (L : ℝ) (γ : Finset ℝ) (hγ : γ.Nonempty) :
    ProbabilityTheory.distortionError (discreteUniformArc 9 L) γ =
      (1 / 9 : ℝ) * ∑ i : Fin 9, pointSetDist γ hγ ((i : ℝ) * L / 8) ^ 2 := by
  have heq : discreteUniformArc 9 L =
      ∑ i : Fin 9, ENNReal.ofReal (1 / 9 : ℝ) • Measure.dirac ((i : ℝ) * L / 8) := by
    rw [discreteUniformArc_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h9 : (ENNReal.ofReal ((9 : ℕ) : ℝ))⁻¹ = ENNReal.ofReal (1 / 9 : ℝ) := by
      rw [Nat.cast_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num), one_div]
    have h8 : ((9 : ℕ) : ℝ) - 1 = 8 := by norm_num
    rw [h9, h8]
  rw [heq, distortionError_finset_dirac _ _ (fun _ _ ↦ by norm_num) _ γ hγ, ← Finset.mul_sum]

private lemma distortionError_discreteUniformArcClosed_nine (L : ℝ) (γ : Finset ℝ)
    (hγ : γ.Nonempty) :
    ProbabilityTheory.distortionError (discreteUniformArcClosed 9 L) γ =
      (1 / 9 : ℝ) * ∑ i : Fin 9, pointSetDist γ hγ ((i : ℝ) * L / 9) ^ 2 := by
  have heq : discreteUniformArcClosed 9 L =
      ∑ i : Fin 9, ENNReal.ofReal (1 / 9 : ℝ) • Measure.dirac ((i : ℝ) * L / 9) := by
    rw [discreteUniformArcClosed_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h9 : (ENNReal.ofReal ((9 : ℕ) : ℝ))⁻¹ = ENNReal.ofReal (1 / 9 : ℝ) := by
      rw [Nat.cast_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num), one_div]
    rw [h9, Nat.cast_ofNat]
  rw [heq, distortionError_finset_dirac _ _ (fun _ _ ↦ by norm_num) _ γ hγ, ← Finset.mul_sum]

private lemma pointSetDist_triple {M : Type*} [PseudoMetricSpace M] [DecidableEq M] (a b c : M)
    (h : ({a, b, c} : Finset M).Nonempty) (x : M) :
    pointSetDist {a, b, c} h x = min (dist x a) (min (dist x b) (dist x c)) := by
  rw [pointSetDist_def]
  refine le_antisymm
    (le_min (Finset.inf'_le _ (by simp))
      (le_min (Finset.inf'_le _ (by simp)) (Finset.inf'_le _ (by simp))))
    (Finset.le_inf' h _ fun d hd ↦ ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · exact min_le_left _ _
  · exact (min_le_right (dist x a) _).trans (min_le_left (dist x d) (dist x c))
  · exact (min_le_right (dist x a) _).trans (min_le_right (dist x b) (dist x d))

private lemma sum_fin9_pointSetDist_three_centers {u : ℝ} (hu : 0 < u)
    {γ : Finset ℝ} (hγ : γ.Nonempty) (hγ_eq : γ = {u, 4 * u, 7 * u}) :
    ∑ i : Fin 9, pointSetDist γ hγ ((i : ℝ) * u) ^ 2 = 6 * u ^ 2 := by
  subst hγ_eq
  have hpt : ∀ k : ℝ,
      pointSetDist {u, 4 * u, 7 * u} hγ (k * u) =
        min |k - 1| (min |k - 4| |k - 7|) * u := by
    intro k
    rw [pointSetDist_triple u (4 * u) (7 * u) hγ (k * u)]
    have hd : ∀ m : ℝ, dist (k * u) (m * u) = |k - m| * u := fun m ↦ by
      rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos hu]
    have h1 : dist (k * u) u = |k - 1| * u := by simpa only [one_mul] using hd 1
    rw [h1, hd 4, hd 7, min_mul_of_nonneg _ _ hu.le, min_mul_of_nonneg _ _ hu.le]
  simp only [Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_zero, Nat.cast_one]
  norm_num only
  rw [hpt 0, hpt 1, hpt 2, hpt 3, hpt 4, hpt 5, hpt 6, hpt 7, hpt 8]
  norm_num
  ring

private lemma sum_sq_sub_le_two_card_mul_sum_sq {ι : Type*} (S : Finset ι) (g : ι → ℝ) (c : ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, (g i - g j) ^ 2 ≤ 2 * (S.card : ℝ) * ∑ i ∈ S, (g i - c) ^ 2 := by
  have hexp : ∀ i j : ι,
      (g i - g j) ^ 2 = (g i - c) ^ 2 - 2 * (g i - c) * (g j - c) + (g j - c) ^ 2 :=
    fun i j ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hcross : ∑ i ∈ S, 2 * (g i - c) * ∑ j ∈ S, (g j - c) =
      2 * (∑ i ∈ S, (g i - c)) ^ 2 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hcross]
  nlinarith [sq_nonneg (∑ i ∈ S, (g i - c))]

private lemma fin_sum_sq_sub_ge (s : ℕ) (hs : s ≤ 9) :
    (s : ℝ) ^ 2 * ((s : ℝ) ^ 2 - 1) / 6 ≤
      ∑ a : Fin s, ∑ b : Fin s, ((a : ℝ) - (b : ℝ)) ^ 2 := by
  have hint :
      ∀ n : ℕ, n ≤ 9 →
        (n : ℤ) ^ 2 * ((n : ℤ) ^ 2 - 1) ≤
          6 * ∑ a : Fin n, ∑ b : Fin n, ((a : ℤ) - (b : ℤ)) ^ 2 := by
    decide
  have hcast :
      ((s : ℝ) ^ 2 * ((s : ℝ) ^ 2 - 1)) ≤
        6 * ∑ a : Fin s, ∑ b : Fin s, ((a : ℝ) - (b : ℝ)) ^ 2 := by
    exact_mod_cast hint s hs
  linarith

private lemma fin9_subset_sum_sq_ge (S : Finset (Fin 9)) (c : ℝ) :
    (S.card : ℝ) * ((S.card : ℝ) ^ 2 - 1) / 12 ≤ ∑ i ∈ S, ((i : ℝ) - c) ^ 2 := by
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · obtain rfl := Finset.card_eq_zero.1 h0; simp
  · set s : ℕ := S.card
    let e : Fin s ≃o S := S.orderIsoOfFin rfl
    have he_diff : ∀ a b : Fin s,
        ((a : ℝ) - (b : ℝ)) ^ 2 ≤ (((e a : Fin 9) : ℝ) - ((e b : Fin 9) : ℝ)) ^ 2 := by
      have hmono : ∀ a b : Fin s,
          a ≤ b → (b : ℕ) - (a : ℕ) ≤ ((e b : Fin 9) : ℕ) - ((e a : Fin 9) : ℕ) := by
        intro a b hab
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.1 hab)
        induction k generalizing b with
        | zero => simp at hk; have : a = b := Fin.ext hk.symm; subst this; simp
        | succ k ih =>
          have hb_pos : 0 < (b : ℕ) := by omega
          let b' : Fin s := ⟨(b : ℕ) - 1, by omega⟩
          have hab' : a ≤ b' := Fin.le_iff_val_le_val.2 (by dsimp [b']; omega)
          have hb'b : b' < b := Fin.lt_def.2 (by dsimp [b']; omega)
          have heb'b : ((e b' : Fin 9) : ℕ) < ((e b : Fin 9) : ℕ) :=
            Fin.lt_def.1 (e.strictMono hb'b)
          have heab' : ((e a : Fin 9) : ℕ) ≤ ((e b' : Fin 9) : ℕ) :=
            Fin.le_iff_val_le_val.1 (e.monotone hab')
          have hb'_succ : (b' : ℕ) + 1 = (b : ℕ) := by dsimp [b']; omega
          have hih := ih b' hab' (by omega)
          omega
      intro a b
      rcases le_total a b with hab | hba
      · have hle := hmono a b hab
        have ha_le : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.2 (Fin.le_iff_val_le_val.1 hab)
        have hea_le : ((e a : Fin 9) : ℝ) ≤ ((e b : Fin 9) : ℝ) :=
          Nat.cast_le.2 (Fin.le_iff_val_le_val.1 (e.monotone hab))
        have hsub : (b : ℝ) - (a : ℝ) ≤ ((e b : Fin 9) : ℝ) - ((e a : Fin 9) : ℝ) := by
          have hcast : (((b : ℕ) - (a : ℕ) : ℕ) : ℝ) ≤
              ((((e b : Fin 9) : ℕ) - ((e a : Fin 9) : ℕ) : ℕ) : ℝ) :=
            Nat.cast_le.2 hle
          rwa [Nat.cast_sub (Fin.le_iff_val_le_val.1 hab),
            Nat.cast_sub (Fin.le_iff_val_le_val.1 (e.monotone hab))] at hcast
        nlinarith
      · have hle := hmono b a hba
        have hb_le : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.2 (Fin.le_iff_val_le_val.1 hba)
        have heb_le : ((e b : Fin 9) : ℝ) ≤ ((e a : Fin 9) : ℝ) :=
          Nat.cast_le.2 (Fin.le_iff_val_le_val.1 (e.monotone hba))
        have hsub : (a : ℝ) - (b : ℝ) ≤ ((e a : Fin 9) : ℝ) - ((e b : Fin 9) : ℝ) := by
          have hcast : (((a : ℕ) - (b : ℕ) : ℕ) : ℝ) ≤
              ((((e a : Fin 9) : ℕ) - ((e b : Fin 9) : ℕ) : ℕ) : ℝ) :=
            Nat.cast_le.2 hle
          rwa [Nat.cast_sub (Fin.le_iff_val_le_val.1 hba),
            Nat.cast_sub (Fin.le_iff_val_le_val.1 (e.monotone hba))] at hcast
        nlinarith
    have hpair_ge : (s : ℝ) ^ 2 * ((s : ℝ) ^ 2 - 1) / 6 ≤
        ∑ i ∈ S, ∑ j ∈ S, ((i : ℝ) - (j : ℝ)) ^ 2 := by
      have hreindex : ∑ i ∈ S, ∑ j ∈ S, ((i : ℝ) - (j : ℝ)) ^ 2 =
          ∑ a : Fin s, ∑ b : Fin s, (((e a : Fin 9) : ℝ) - ((e b : Fin 9) : ℝ)) ^ 2 := by
        rw [← Finset.sum_coe_sort S, ← Fintype.sum_equiv e.toEquiv]
        intro a
        rw [← Finset.sum_coe_sort S, ← Fintype.sum_equiv e.toEquiv]
        intro b
        rfl
      rw [hreindex]
      exact (fin_sum_sq_sub_ge s (by simpa [s] using S.card_le_univ)).trans
        (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ he_diff a b)
    have hdouble := sum_sq_sub_le_two_card_mul_sum_sq S (fun i : Fin 9 ↦ (i : ℝ)) c
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hpos
    rw [div_le_iff₀ (by norm_num)]
    nlinarith

private lemma distortionError_discreteUniformArc_nine_ge {L : ℝ} (hL : 0 < L)
    {γ : Finset ℝ} (hγ : γ.Nonempty) (hcard : γ.card ≤ 3) :
    L ^ 2 / 96 ≤ ProbabilityTheory.distortionError (discreteUniformArc 9 L) γ := by
  classical
  rw [distortionError_discreteUniformArc_nine L γ hγ]
  choose f hf_mem hf_eq using fun i : Fin 9 ↦ exists_mem_pointSetDist_eq hγ ((i : ℝ) * L / 8)
  let S : ℝ → Finset (Fin 9) := fun b ↦ Finset.univ.filter fun i : Fin 9 ↦ f i = b
  have hpart : ∑ i : Fin 9, pointSetDist γ hγ ((i : ℝ) * L / 8) ^ 2 =
      ∑ b ∈ γ, ∑ i ∈ S b, dist ((i : ℝ) * L / 8) b ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := γ) (fun i _ ↦ hf_mem i)]
    simp_rw [hf_eq]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.1 hi).2]
  have hcard_sum : ∑ b ∈ γ, ((S b).card : ℝ) = 9 := by
    have hnat : ∑ b ∈ γ, (S b).card = 9 := by
      have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := γ)
        (fun i _ ↦ hf_mem i)
      simpa [S] using h.symm
    exact_mod_cast hnat
  have hcubic : ∀ n : ℕ, (24 : ℝ) + 36 * ((n : ℝ) - 3) ≤ (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
    intro n
    rcases le_or_gt n 3 with hle | hgt
    · interval_cases n <;> norm_num
    · have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hgt
      have h1 : 0 ≤ ((n : ℝ) - 3) * ((n : ℝ) - 4) := by nlinarith
      have h2 : 0 ≤ (n : ℝ) + 7 := by positivity
      have hid : (n : ℝ) * ((n : ℝ) ^ 2 - 1) - (24 + 36 * ((n : ℝ) - 3)) =
          ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n : ℝ) + 7) := by ring
      nlinarith [mul_nonneg h1 h2]
  have hfiber : ∀ b ∈ γ,
      (L / 8) ^ 2 * ((24 + 36 * (((S b).card : ℝ) - 3)) / 12) ≤
        ∑ i ∈ S b, dist ((i : ℝ) * L / 8) b ^ 2 := by
    intro b _
    have hdist_eq : ∀ i : Fin 9,
        dist ((i : ℝ) * L / 8) b ^ 2 = (L / 8) ^ 2 * ((i : ℝ) - b * 8 / L) ^ 2 := by
      intro i
      rw [Real.dist_eq, sq_abs]
      have hLne : L ≠ 0 := hL.ne'
      field_simp
    simp_rw [hdist_eq, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact (div_le_div_of_nonneg_right (hcubic (S b).card) (by norm_num)).trans
      (fin9_subset_sum_sq_ge (S b) (b * 8 / L))
  have hsum_ge : 6 * (L / 8) ^ 2 ≤ ∑ i : Fin 9, pointSetDist γ hγ ((i : ℝ) * L / 8) ^ 2 := by
    rw [hpart]
    refine le_trans ?_ (Finset.sum_le_sum hfiber)
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, hcard_sum, Finset.sum_const,
      nsmul_eq_mul]
    have hγ_le : (γ.card : ℝ) ≤ 3 := Nat.cast_le.2 hcard
    nlinarith [sq_nonneg (L / 8)]
  linarith

/-- **Example 8.4 (Discrete-uniform arc: `m = 9` points, `n = 3` clusters)**: for `0 < L`,
partitioning the `9` equally spaced points `i * L / 8` (`i : Fin 9`) into three contiguous blocks
`{0, 1, 2}`, `{3, 4, 5}`, `{6, 7, 8}` centered at indices `1, 4, 7` yields the optimal
`3`-codebook `{L / 8, 4 * L / 8, 7 * L / 8}` with exact quantization error
`ProbabilityTheory.quantizationError 3 = L ^ 2 / 96` (whereas `discreteUniformArcClosed 9 L` gives
`2 * L ^ 2 / 243`), and for `m = 3 * k` (`1 ≤ k`) the balanced `3`-block distortion converges to
`L ^ 2 / (12 * 3 ^ 2) = L ^ 2 / 108` as `k → ∞`. -/
theorem example_discreteArc_nine_three {L : ℝ} (hL : 0 < L) :
    let α : Finset ℝ := {L / 8, 4 * L / 8, 7 * L / 8}
    let β : Finset ℝ := {L / 9, 4 * L / 9, 7 * L / 9}
    ProbabilityTheory.IsOptimalNMeans 3 (discreteUniformArc 9 L) α ∧
    ProbabilityTheory.quantizationError 3 (discreteUniformArc 9 L) = L ^ 2 / 96 ∧
    ProbabilityTheory.distortionError (discreteUniformArcClosed 9 L) β = 2 * L ^ 2 / 243 ∧
    Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ 2 - 1) * L ^ 2 / (12 * (3 * (k : ℝ) - 1) ^ 2))
      atTop (𝓝 (L ^ 2 / (12 * 3 ^ 2))) := by
  intro α β
  have hα : α.Nonempty := by simp [α]
  have hβ : β.Nonempty := by simp [β]
  have hα_card : α.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
  have hα_dist : ProbabilityTheory.distortionError (discreteUniformArc 9 L) α = L ^ 2 / 96 := by
    rw [distortionError_discreteUniformArc_nine L α hα]
    have hsum := sum_fin9_pointSetDist_three_centers (u := L / 8) (by positivity) hα
      (by simp only [α]; ring_nf)
    have hmul : ∀ i : Fin 9, (i : ℝ) * L / 8 = (i : ℝ) * (L / 8) := fun i ↦ by ring
    simp_rw [hmul, hsum]
    ring
  have hq : ProbabilityTheory.quantizationError 3 (discreteUniformArc 9 L) = L ^ 2 / 96 := by
    rw [← quantErrorOrder_two_eq_quantizationError]
    refine le_antisymm ?_ ((le_quantErrorOrder_iff (by norm_num)).2 fun γ hγ hcard ↦ ?_)
    · rw [quantErrorOrder_two_eq_quantizationError, ← hα_dist]
      exact ProbabilityTheory.quantizationError_le_distortionError hα hα_card
    · rw [distortionOrder_two_eq_distortionError]
      exact distortionError_discreteUniformArc_nine_ge hL hγ hcard
  have hβ_dist :
      ProbabilityTheory.distortionError (discreteUniformArcClosed 9 L) β = 2 * L ^ 2 / 243 := by
    rw [distortionError_discreteUniformArcClosed_nine L β hβ]
    have hsum := sum_fin9_pointSetDist_three_centers (u := L / 9) (by positivity) hβ
      (by simp only [β]; ring_nf)
    have hmul : ∀ i : Fin 9, (i : ℝ) * L / 9 = (i : ℝ) * (L / 9) := fun i ↦ by ring
    simp_rw [hmul, hsum]
    ring
  have htend :
      Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ 2 - 1) * L ^ 2 / (12 * (3 * (k : ℝ) - 1) ^ 2))
        atTop (𝓝 (L ^ 2 / (12 * 3 ^ 2))) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hnum : Tendsto (fun k : ℕ ↦ (1 - (((k : ℝ))⁻¹) ^ 2) * L ^ 2) atTop (𝓝 (L ^ 2)) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 - (((k : ℝ))⁻¹) ^ 2) atTop (𝓝 (1 - (0 : ℝ) ^ 2)) :=
        tendsto_const_nhds.sub (hinv.pow 2)
      have h2 := h1.mul_const (L ^ 2)
      rw [zero_pow two_ne_zero, sub_zero, one_mul] at h2
      exact h2
    have hden : Tendsto (fun k : ℕ ↦ 12 * (3 - ((k : ℝ))⁻¹) ^ 2) atTop
        (𝓝 (12 * 3 ^ 2)) := by
      have h1 : Tendsto (fun k : ℕ ↦ 3 - ((k : ℝ))⁻¹) atTop (𝓝 (3 - 0)) :=
        tendsto_const_nhds.sub hinv
      have h2 := (h1.pow 2).const_mul 12
      rwa [sub_zero] at h2
    refine (hnum.div hden (by norm_num)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [Pi.div_apply]
    field_simp
  refine ⟨ProbabilityTheory.isOptimalNMeans_iff_distortionError_eq_quantizationError.2
    ⟨hα, hα_card, hα_dist.trans hq.symm⟩, hq, hβ_dist, htend⟩

/-- **Erratum counterexample for Theorem 6.2.3(ii) (`line 1169`)**: for `0 < L`, the exact
endpoint-inclusive `m = 9, n = 3` quantization error equals `L ^ 2 / 96` and differs from
`2 * L ^ 2 / 243` obtained by substituting `k * L / m = k * L / 9` into Theorem 6.2.3(ii). -/
theorem erratum_thm_discrete_arc_nine_three {L : ℝ} (hL : 0 < L) :
    ProbabilityTheory.quantizationError 3 (discreteUniformArc 9 L) ≠ 2 * L ^ 2 / 243 ∧
      ProbabilityTheory.quantizationError 3 (discreteUniformArc 9 L) = L ^ 2 / 96 := by
  obtain ⟨_, hq, _⟩ := example_discreteArc_nine_three hL
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  exact ⟨by rw [hq]; linarith, hq⟩

end Papers.arxiv_2511_05099
end
