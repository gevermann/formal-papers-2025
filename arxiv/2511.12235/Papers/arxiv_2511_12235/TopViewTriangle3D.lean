module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Josef Simbrunner, Clemens Krenn, Martin Zach,
and Andreas Habring, "Computation of a Consistent System Matrix for Cone-beam Computed Tomography",
arXiv:2511.12235 (v1), https://arxiv.org/abs/2511.12235. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2511_12235/README.md.
-/

public import Papers.arxiv_2511_12235.TopViewTrapezoid3D

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Three-Dimensional Top-View Triangle Sub-Voxel Volumes

Exact 3D sub-voxel geometry, chopped-prism algebra, unified 8-case Lebesgue volume formula,
residual slab subtraction, and `φ → 0` singularity limit for cone-beam CT when a single detector
ray cuts an orthorhombic voxel
`[nx * a, (nx + 1) * a] × [ny * b, (ny + 1) * b] × [nz * c, (nz + 1) * c]` in a top-view triangle.

## Main declarations

- **Height factors & `eq:gi gg`**: `gVertexFactor`, `gVertexFactor_eq_vertexAngle`,
  `gVertexFactor_zero_phi_eq_gFactor`, `hFactor`, `hFactor_eq_vertexAngle`, `hFactor_zero_phi`,
  `hFactorPrinted`, `planeZ_rayX`, `top_sub_planeZ_vertex12`, `top_sub_planeZ_rayX_ny`,
  `gFactor_hFactor_linear_comb`, `errata_hFactor_ny_a_counterexample`.
- **Chopped prism & Appendix A.3**: `rayY_nx_succ_sub_ny`, `rayY_nx_succ_sub_ny_eq_vertexAngle`,
  `nx_succ_sub_rayX_ny`, `nx_succ_sub_rayX_ny_eq_vertexAngle`, `choppedPrismVol`,
  `choppedPrismVol_eq`, `choppedPrismVol_eq_unsigned_edges`, `choppedPrismVolPrinted`,
  `errata_choppedPrism_missing_sixth_counterexample`.
- **Unified 8-case volume & residual slab**: `volRelTriangle3DCoeff`, `volRelTriangle3D`,
  `volRelTriangle3DLower`, `triRegion3D`, `triSubvoxelUpper`, `triSubvoxelLower`,
  `triSubvoxelUpper_eq_inter_voxel3D`, `volume_real_triSubvoxelUpper_div`,
  `volume_real_triSubvoxelLower_div_of_neg`, `volume_real_triSubvoxelLower_div_of_pos`,
  `volRelTriangle3D_choppedPrism`, `volRelTriangle3D_tetrahedron`, `choppedPrismVol_eq_volume_real`,
  `volResTriangle3D`, `triSubvoxelSlab`, `volume_real_triSubvoxelSlab_div`.
- **Singularity limit `φ → 0` & witness**: `volRelTriangle3DPhiZero`,
  `tendsto_volRelTriangle3D_zero`, `volRelTriangle3DPhiZero_eq_vertexAngle`,
  `orthorhombic_triangle3D_witness`.

## Source correspondence

Formalizes Section III.C (`Top-view triangle`, `\label{fig:3d_cases}` (d))
and Appendix A.3 of `arXiv:2511.12235v1` under standard Lean
axioms.

## Formalization Notes

1. Appendix A.3 (first line of `h_{m_y}`): printed with `n_y a` in place of `n_y b`, disagreeing
   with the second line (vertex-angle form) and with `\label{eq:gi gg}` on orthorhombic voxels
   with `a ≠ b` and `n_y ≠ 0` (`errata_hFactor_ny_a_counterexample`).
2. Appendix A.3 (closing chopped-prism volume display): omits the prefactor `1 / 6` present in
   the opening chopped-prism formula and in `\label{eq:res vol 3d}`
   (`errata_choppedPrism_missing_sixth_counterexample`).
-/

public noncomputable section

namespace Papers.arxiv_2511_12235

open MeasureTheory Set Filter
open scoped ENNReal Real Topology

private lemma continuous_uncurry_const (k : ℝ) :
    Continuous (Function.uncurry fun _ _ : ℝ ↦ k) := continuous_const

private lemma cos_add_sin_sub (φ β : ℝ) :
    Real.cos φ * Real.cos (φ - β) + Real.sin φ * Real.sin (φ - β) = Real.cos β := by
  rw [← Real.cos_sub]; congr 1; ring

/-! ### Dimensionless height factors `gVertexFactor`, `hFactor`, clearances, and `eq:gi gg` -/

section HeightFactors

/-- Vertex dimensionless height factor `g_g` at the top-view corner
`V_{1,2} = ((nx + 1) * a, ny * b, (nz + 1) * c)`. -/
def gVertexFactor (s d a b c dz φ : ℝ) (nx ny nz mz : ℤ) : ℝ :=
  (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz) -
    (s - ((nx : ℝ) + 1) * a * Real.cos φ - (ny : ℝ) * b * Real.sin φ) / a

theorem gVertexFactor_def (s d a b c dz φ : ℝ) (nx ny nz mz : ℤ) :
    gVertexFactor s d a b c dz φ nx ny nz mz =
      (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz) -
        (s - ((nx : ℝ) + 1) * a * Real.cos φ - (ny : ℝ) * b * Real.sin φ) / a := by rfl

/-- Vertex-angle trigonometric rewrite of `gVertexFactor`. -/
theorem gVertexFactor_eq_vertexAngle {s d a b c dz φ : ℝ} {nx ny nz mz : ℤ}
    (hpos₁ : 0 < s - ny * b * Real.sin φ - nx * a * Real.cos φ)
    (hpos₂ : 0 < s - ny * b * Real.sin φ - (nx + 1) * a * Real.cos φ)
    (ha : a ≠ 0) (hy : s * Real.sin φ - ny * b ≠ 0) :
    gVertexFactor s d a b c dz φ nx ny nz mz =
      (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz) -
        (Real.cos (vertexAngle s a b φ nx ny 1) *
            Real.sin (φ - vertexAngle s a b φ nx ny 0)) /
          Real.sin (vertexAngle s a b φ nx ny 0 - vertexAngle s a b φ nx ny 1) := by
  have hnx : ((nx : ℝ) + 1) * a = (nx : ℝ) * a + a := by ring
  rw [gVertexFactor_def, vertexAngle_zero_eq, vertexAngle_one_eq, hnx]
  rw [hnx] at hpos₂
  rw [source_sub_right_eq_of_pointTopAngle_add hpos₁ hpos₂ ha hy, mul_div_cancel_left₀ _ ha]

/-- Bottom-edge dimensionless height factor `h_{my}` at `W_2 = (rayX s φ β (ny * b), ny * b)`
(using the orthorhombic voxel edge `ny * b`). -/
def hFactor (s d a b c dz φ β : ℝ) (ny nz mz : ℤ) : ℝ :=
  (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz) -
    (Real.cos β / Real.sin (φ - β)) * ((s * Real.sin φ - (ny : ℝ) * b) / a)

theorem hFactor_def (s d a b c dz φ β : ℝ) (ny nz mz : ℤ) :
    hFactor s d a b c dz φ β ny nz mz =
      (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz) -
        (Real.cos β / Real.sin (φ - β)) * ((s * Real.sin φ - (ny : ℝ) * b) / a) := by rfl

/-- Vertex-angle trigonometric rewrite of `hFactor`. -/
theorem hFactor_eq_vertexAngle {s d a b c dz φ β : ℝ} {nx ny nz mz : ℤ}
    (hpos₁ : 0 < s - ny * b * Real.sin φ - nx * a * Real.cos φ)
    (hpos₂ : 0 < s - ny * b * Real.sin φ - (nx + 1) * a * Real.cos φ) (ha : a ≠ 0) :
    hFactor s d a b c dz φ β ny nz mz =
      (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz) -
        (Real.cos β * Real.sin (φ - vertexAngle s a b φ nx ny 1) *
            Real.sin (φ - vertexAngle s a b φ nx ny 0)) /
          (Real.sin (φ - β) *
            Real.sin (vertexAngle s a b φ nx ny 0 - vertexAngle s a b φ nx ny 1)) := by
  rw [hFactor_def, sin_mul_sub_ny_eq_vertexAngle hpos₁ hpos₂ ha, mul_div_cancel_left₀ _ ha]; ring

/-- Literal printed first line of `h_{my}` in Appendix A.3 with `ny * a` in place of `ny * b`. -/
def hFactorPrinted (s d a c dz φ β : ℝ) (ny nz mz : ℤ) : ℝ :=
  (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz) -
    (Real.cos β / Real.sin (φ - β)) * ((s * Real.sin φ - (ny : ℝ) * a) / a)

theorem hFactorPrinted_def (s d a c dz φ β : ℝ) (ny nz mz : ℤ) :
    hFactorPrinted s d a c dz φ β ny nz mz =
      (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz) -
        (Real.cos β / Real.sin (φ - β)) * ((s * Real.sin φ - (ny : ℝ) * a) / a) := by rfl

/-- Round-trip inversion `rayY s φ β (rayX s φ β y) = y` whenever `cos (φ - β) ≠ 0` and
`sin (φ - β) ≠ 0`. -/
theorem rayY_rayX {s φ β y : ℝ} (hcosφβ : Real.cos (φ - β) ≠ 0) (hsinφβ : Real.sin (φ - β) ≠ 0) :
    rayY s φ β (rayX s φ β y) = y := by
  rw [rayY_def, rayX_def, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
  field_simp [hcosφβ, hsinφβ]; ring

/-- Evaluation of the slanted plane `planeZ` along `x = rayX s φ β y`. -/
theorem planeZ_rayX {s d dz φ β : ℝ} {mz : ℤ} {y : ℝ} (hsinφβ : Real.sin (φ - β) ≠ 0) :
    planeZ s d dz φ mz (rayX s φ β y) y =
      tanAlpha s d dz mz * (Real.cos β / Real.sin (φ - β)) * (s * Real.sin φ - y) := by
  rw [planeZ_def, rayX_def, Real.cot_eq_cos_div_sin, mul_assoc]; congr 1
  have h1 := cos_add_sin_sub φ β
  have h2 : s - s * Real.cos φ * Real.cos φ - y * Real.sin φ =
      (s * Real.sin φ - y) * Real.sin φ := by linear_combination -s * Real.cos_sq_add_sin_sq φ
  field_simp [hsinφβ]; linear_combination (s * Real.sin φ - y) * h1 + Real.sin (φ - β) * h2

/-- Vertical clearance `|P V_{1,2}| = (nz + 1) * c - planeZ ((nx + 1) * a) (ny * b)` in terms of
`gVertexFactor`. -/
theorem top_sub_planeZ_vertex12 {s d a b c dz φ : ℝ} {nx ny nz mz : ℤ}
    (ha : a ≠ 0) (htan : tanAlpha s d dz mz ≠ 0) :
    ((nz : ℝ) + 1) * c - planeZ s d dz φ mz (((nx : ℝ) + 1) * a) ((ny : ℝ) * b) =
      a * tanAlpha s d dz mz * gVertexFactor s d a b c dz φ nx ny nz mz := by
  rw [planeZ_def, gVertexFactor_def]; field_simp [ha, htan]

/-- Vertical clearance `|Q_2 W_2| = (nz + 1) * c - planeZ (rayX (ny * b)) (ny * b)` in terms of
`hFactor`. -/
theorem top_sub_planeZ_rayX_ny {s d a b c dz φ β : ℝ} {ny nz mz : ℤ}
    (ha : a ≠ 0) (htan : tanAlpha s d dz mz ≠ 0) (hsinφβ : Real.sin (φ - β) ≠ 0) :
    ((nz : ℝ) + 1) * c - planeZ s d dz φ mz (rayX s φ β ((ny : ℝ) * b)) ((ny : ℝ) * b) =
      a * tanAlpha s d dz mz * hFactor s d a b c dz φ β ny nz mz := by
  rw [planeZ_rayX hsinφβ, hFactor_def]; field_simp [ha, htan]

/-- Linear combination relation `\label{eq:gi gg}` connecting `gFactor`, `hFactor`, and
`gVertexFactor`. -/
theorem gFactor_hFactor_linear_comb {s d a b c dz φ β : ℝ} {nx ny nz mz : ℤ}
    (hcosβ : Real.cos β ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0) (hsinφβ : Real.sin (φ - β) ≠ 0) :
    Real.cos φ * (Real.cos (φ - β) / Real.cos β) * gFactor s d a c dz φ β nx nz mz +
        Real.sin φ * (Real.sin (φ - β) / Real.cos β) * hFactor s d a b c dz φ β ny nz mz =
      gVertexFactor s d a b c dz φ nx ny nz mz := by
  rw [gFactor_def, hFactor_def, gVertexFactor_def]
  set C := (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz)
  have h1 := cos_add_sin_sub φ β
  have h2 := Real.cos_sq_add_sin_sq φ
  have hc : Real.cos φ * (Real.cos (φ - β) / Real.cos β) +
      Real.sin φ * (Real.sin (φ - β) / Real.cos β) = 1 := by
    field_simp [hcosβ]; linarith
  have hsub : Real.cos φ * (Real.cos (φ - β) / Real.cos β) *
        ((Real.cos β / Real.cos (φ - β)) * ((s * Real.cos φ - ((nx : ℝ) + 1) * a) / a)) +
      Real.sin φ * (Real.sin (φ - β) / Real.cos β) *
        ((Real.cos β / Real.sin (φ - β)) * ((s * Real.sin φ - (ny : ℝ) * b) / a)) =
      (s - ((nx : ℝ) + 1) * a * Real.cos φ - (ny : ℝ) * b * Real.sin φ) / a := by
    have ht1 : Real.cos φ * (Real.cos (φ - β) / Real.cos β) * (Real.cos β / Real.cos (φ - β)) =
        Real.cos φ := by field_simp [hcosβ, hcosφβ]
    have ht2 : Real.sin φ * (Real.sin (φ - β) / Real.cos β) * (Real.cos β / Real.sin (φ - β)) =
        Real.sin φ := by field_simp [hcosβ, hsinφβ]
    calc Real.cos φ * (Real.cos (φ - β) / Real.cos β) *
            ((Real.cos β / Real.cos (φ - β)) * ((s * Real.cos φ - ((nx : ℝ) + 1) * a) / a)) +
          Real.sin φ * (Real.sin (φ - β) / Real.cos β) *
            ((Real.cos β / Real.sin (φ - β)) * ((s * Real.sin φ - (ny : ℝ) * b) / a))
        = Real.cos φ * ((s * Real.cos φ - ((nx : ℝ) + 1) * a) / a) +
            Real.sin φ * ((s * Real.sin φ - (ny : ℝ) * b) / a) := by
          rw [← mul_assoc, ← mul_assoc, ht1, ht2]
      _ = (s * (Real.cos φ ^ 2 + Real.sin φ ^ 2) - ((nx : ℝ) + 1) * a * Real.cos φ -
            (ny : ℝ) * b * Real.sin φ) / a := by ring
      _ = (s - ((nx : ℝ) + 1) * a * Real.cos φ - (ny : ℝ) * b * Real.sin φ) / a := by
          rw [h2, mul_one]
  linear_combination C * hc - hsub

/-- At `φ = 0`, `gVertexFactor` coincides with `gFactor` (whenever `cos β ≠ 0`). -/
theorem gVertexFactor_zero_phi_eq_gFactor {s d a b c dz β : ℝ} {nx ny nz mz : ℤ}
    (hcosβ : Real.cos β ≠ 0) :
    gVertexFactor s d a b c dz 0 nx ny nz mz = gFactor s d a c dz 0 β nx nz mz := by
  rw [gVertexFactor_def, gFactor_def, zero_sub, Real.cos_neg, div_self hcosβ, one_mul,
    Real.cos_zero, Real.sin_zero]; ring

/-- At `φ = 0`, `hFactor` simplifies to
`(c / a) * ((nz + 1) / tanAlpha) - (cos β / sin β) * ((ny * b) / a)`. -/
theorem hFactor_zero_phi (s d a b c dz β : ℝ) (ny nz mz : ℤ) :
    hFactor s d a b c dz 0 β ny nz mz =
      (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz) -
        (Real.cos β / Real.sin β) * ((ny : ℝ) * b / a) := by
  rw [hFactor_def, zero_sub, Real.sin_neg, Real.sin_zero]; ring

/-- **Verified Appendix A.3 erratum counterexample (`h_{my}` typo `ny * a` vs `ny * b`)**: on a
non-degenerate orthorhombic voxel (`a = 2, b = 3, c = 5`, `ny = 1`) satisfying all standing
cone-beam hypotheses and non-zero denominator guards, `hFactorPrinted` disagrees with the second
line (vertex-angle form) of `h_{my}` and violates `\label{eq:gi gg}`. -/
theorem errata_hFactor_ny_a_counterexample :
    ∃ (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ),
      0 < s ∧ 0 < d ∧ 0 < dz ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      0 < tanAlpha s d dz mz ∧
      β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      VoxelInSourceHalfPlane s a b φ nx ny ∧
      s * Real.sin φ - (ny : ℝ) * b ≠ 0 ∧
      Real.sin φ ≠ 0 ∧ Real.cos φ ≠ 0 ∧
      Real.cos (φ - β) ≠ 0 ∧ Real.sin (φ - β) ≠ 0 ∧
      0 < s - ny * b * Real.sin φ - nx * a * Real.cos φ ∧
      0 < s - ny * b * Real.sin φ - (nx + 1) * a * Real.cos φ ∧
      hFactorPrinted s d a c dz φ β ny nz mz ≠
        (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz) -
          (Real.cos β * Real.sin (φ - vertexAngle s a b φ nx ny 1) *
              Real.sin (φ - vertexAngle s a b φ nx ny 0)) /
            (Real.sin (φ - β) *
              Real.sin (vertexAngle s a b φ nx ny 0 - vertexAngle s a b φ nx ny 1)) ∧
      Real.cos φ * (Real.cos (φ - β) / Real.cos β) * gFactor s d a c dz φ β nx nz mz +
          Real.sin φ * (Real.sin (φ - β) / Real.cos β) *
            hFactorPrinted s d a c dz φ β ny nz mz ≠
        gVertexFactor s d a b c dz φ nx ny nz mz := by
  refine ⟨10, 5, 2, 3, 5, 3, Real.pi / 4, 0, 0, 1, 0, 3, ?_⟩
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq2_gt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have htan3 : tanAlpha 10 5 3 3 = 3 / 5 := by rw [tanAlpha_def]; norm_num
  have hβ_mem : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hvox : VoxelInSourceHalfPlane 10 2 3 (Real.pi / 4) 0 1 := by
    rw [voxelInSourceHalfPlane_def]
    intro j
    fin_cases j <;>
      simp [sourceHalfPlane_def, Real.sin_pi_div_four, Real.cos_pi_div_four] <;> linarith
  have hy_ne : 10 * Real.sin (Real.pi / 4) - ((1 : ℤ) : ℝ) * 3 ≠ 0 := by
    rw [Real.sin_pi_div_four]; push_cast; linarith
  have hsin : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hcosφβ : Real.cos (Real.pi / 4 - 0) ≠ 0 := by rw [sub_zero]; exact hcos
  have hsinφβ : Real.sin (Real.pi / 4 - 0) ≠ 0 := by rw [sub_zero]; exact hsin
  have hpos₁ : 0 < 10 - ((1 : ℤ) : ℝ) * 3 * Real.sin (Real.pi / 4) -
      ((0 : ℤ) : ℝ) * 2 * Real.cos (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]; push_cast; linarith
  have hpos₂ : 0 < 10 - ((1 : ℤ) : ℝ) * 3 * Real.sin (Real.pi / 4) -
      (((0 : ℤ) : ℝ) + 1) * 2 * Real.cos (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]; push_cast; linarith
  have hne : hFactorPrinted 10 5 2 5 3 (Real.pi / 4) 0 1 0 3 ≠
      hFactor 10 5 2 3 5 3 (Real.pi / 4) 0 1 0 3 := by
    rw [hFactorPrinted_def, hFactor_def, sub_zero, Real.cos_zero, Real.sin_pi_div_four]
    intro heq
    have hdiff : ((1 : ℝ) / (Real.sqrt 2 / 2)) * ((10 * (Real.sqrt 2 / 2) - 1 * 2) / 2) =
        ((1 : ℝ) / (Real.sqrt 2 / 2)) * ((10 * (Real.sqrt 2 / 2) - 1 * 3) / 2) := by
      push_cast at heq; linarith
    have hfac : (1 : ℝ) / (Real.sqrt 2 / 2) ≠ 0 := by positivity
    have := mul_left_cancel₀ hfac hdiff; linarith
  have hlin := gFactor_hFactor_linear_comb (s := 10) (d := 5) (a := 2) (b := 3) (c := 5) (dz := 3)
    (φ := Real.pi / 4) (β := 0) (nx := 0) (ny := 1) (nz := 0) (mz := 3)
    (by simp) hcosφβ hsinφβ
  refine ⟨by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [htan3]; norm_num, hβ_mem, hvox, hy_ne, hsin, hcos, hcosφβ, hsinφβ,
    hpos₁, hpos₂, ?_, ?_⟩
  · rw [← hFactor_eq_vertexAngle hpos₁ hpos₂ (by norm_num)]; exact hne
  · intro heq
    have hsub : Real.sin (Real.pi / 4) * (Real.sin (Real.pi / 4 - 0) / Real.cos 0) *
        (hFactorPrinted 10 5 2 5 3 (Real.pi / 4) 0 1 0 3 -
          hFactor 10 5 2 3 5 3 (Real.pi / 4) 0 1 0 3) = 0 := by linarith
    have hc : Real.sin (Real.pi / 4) * (Real.sin (Real.pi / 4 - 0) / Real.cos 0) ≠ 0 := by
      rw [sub_zero, Real.sin_pi_div_four, Real.cos_zero]; positivity
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hc))

end HeightFactors

/-! ### Top-face triangle edge lengths and Appendix A.3 chopped-prism volume -/

section ChoppedPrism

/-- Top-face edge `|V_{1,2} W_1| = rayY ((nx + 1) * a) - ny * b` in terms of
`gFactor - gVertexFactor` (`\label{eq:v11 w1}`, first line). -/
theorem rayY_nx_succ_sub_ny {s d a b c dz φ β : ℝ} {nx ny nz mz : ℤ}
    (ha : a ≠ 0) (hsin : Real.sin φ ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0) :
    rayY s φ β (((nx : ℝ) + 1) * a) - (ny : ℝ) * b =
      (a / Real.sin φ) *
        (gFactor s d a c dz φ β nx nz mz - gVertexFactor s d a b c dz φ nx ny nz mz) := by
  rw [rayY_def, Real.tan_eq_sin_div_cos, gFactor_def, gVertexFactor_def]
  have h1 := cos_add_sin_sub φ β
  have h2 := Real.cos_sq_add_sin_sq φ
  field_simp [ha, hsin, hcosφβ]
  linear_combination -(s * Real.cos φ - ((nx : ℝ) + 1) * a) * h1 +
    s * Real.cos (φ - β) * h2

/-- Vertex-angle form of `rayY ((nx + 1) * a) - ny * b` (`\label{eq:v11 w1}`, second line). -/
theorem rayY_nx_succ_sub_ny_eq_vertexAngle {s a b φ β : ℝ} {nx ny : ℤ}
    (hpos₁ : 0 < s - ny * b * Real.sin φ - nx * a * Real.cos φ)
    (hpos₂ : 0 < s - ny * b * Real.sin φ - (nx + 1) * a * Real.cos φ)
    (ha : a ≠ 0) (hy : s * Real.sin φ - ny * b ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0) :
    rayY s φ β (((nx : ℝ) + 1) * a) - (ny : ℝ) * b =
      a * ((Real.sin (φ - vertexAngle s a b φ nx ny 0) *
              Real.sin (β - vertexAngle s a b φ nx ny 1)) /
        (Real.sin (vertexAngle s a b φ nx ny 0 - vertexAngle s a b φ nx ny 1) *
          Real.cos (φ - β))) := by
  rw [rayY_def, Real.tan_eq_sin_div_cos,
    show s * Real.sin φ - (s * Real.cos φ - ((nx : ℝ) + 1) * a) *
        (Real.sin (φ - β) / Real.cos (φ - β)) - (ny : ℝ) * b =
      (s * Real.sin φ - (ny : ℝ) * b) - (s * Real.cos φ - ((nx : ℝ) + 1) * a) *
        (Real.sin (φ - β) / Real.cos (φ - β)) by ring,
    sin_mul_sub_ny_eq_vertexAngle hpos₁ hpos₂ ha,
    cos_mul_sub_nx_succ_eq_vertexAngle hpos₁ hpos₂ ha hy]
  set γ₁ := vertexAngle s a b φ nx ny 0; set γ₂ := vertexAngle s a b φ nx ny 1
  have hsin_ne : Real.sin (γ₁ - γ₂) ≠ 0 :=
    (sin_vertexAngle_zero_sub_one_ne_zero_iff hpos₁ hpos₂).mpr ⟨ha, hy⟩
  have htrig : Real.sin (φ - γ₂) * Real.cos (φ - β) - Real.cos (φ - γ₂) * Real.sin (φ - β) =
      Real.sin (β - γ₂) := by rw [← Real.sin_sub]; congr 1; ring
  field_simp [hsin_ne, hcosφβ]
  linear_combination Real.sin (φ - γ₁) * htrig

/-- Top-face edge `|V_{1,2} W_2| = (nx + 1) * a - rayX (ny * b)` in terms of
`gVertexFactor - hFactor` (`\label{eq:v11 w2}`, first line). -/
theorem nx_succ_sub_rayX_ny {s d a b c dz φ β : ℝ} {nx ny nz mz : ℤ}
    (ha : a ≠ 0) (hcos : Real.cos φ ≠ 0) (hsinφβ : Real.sin (φ - β) ≠ 0) :
    ((nx : ℝ) + 1) * a - rayX s φ β ((ny : ℝ) * b) =
      (a / Real.cos φ) *
        (gVertexFactor s d a b c dz φ nx ny nz mz - hFactor s d a b c dz φ β ny nz mz) := by
  rw [rayX_def, Real.cot_eq_cos_div_sin, gVertexFactor_def, hFactor_def]
  have h1 := cos_add_sin_sub φ β
  have h2 := Real.cos_sq_add_sin_sq φ
  field_simp [ha, hcos, hsinφβ]
  linear_combination (s * Real.sin φ - (ny : ℝ) * b) * h1 - s * Real.sin (φ - β) * h2

/-- Vertex-angle form of `(nx + 1) * a - rayX (ny * b)` (`\label{eq:v11 w2}`, second line). -/
theorem nx_succ_sub_rayX_ny_eq_vertexAngle {s a b φ β : ℝ} {nx ny : ℤ}
    (hpos₁ : 0 < s - ny * b * Real.sin φ - nx * a * Real.cos φ)
    (hpos₂ : 0 < s - ny * b * Real.sin φ - (nx + 1) * a * Real.cos φ)
    (ha : a ≠ 0) (hy : s * Real.sin φ - ny * b ≠ 0) (hsinφβ : Real.sin (φ - β) ≠ 0) :
    ((nx : ℝ) + 1) * a - rayX s φ β ((ny : ℝ) * b) =
      a * ((Real.sin (φ - vertexAngle s a b φ nx ny 0) *
              Real.sin (β - vertexAngle s a b φ nx ny 1)) /
        (Real.sin (vertexAngle s a b φ nx ny 0 - vertexAngle s a b φ nx ny 1) *
          Real.sin (φ - β))) := by
  rw [rayX_def, Real.cot_eq_cos_div_sin,
    show ((nx : ℝ) + 1) * a - (s * Real.cos φ - (s * Real.sin φ - (ny : ℝ) * b) *
        (Real.cos (φ - β) / Real.sin (φ - β))) =
      (s * Real.sin φ - (ny : ℝ) * b) * (Real.cos (φ - β) / Real.sin (φ - β)) -
        (s * Real.cos φ - ((nx : ℝ) + 1) * a) by ring,
    sin_mul_sub_ny_eq_vertexAngle hpos₁ hpos₂ ha,
    cos_mul_sub_nx_succ_eq_vertexAngle hpos₁ hpos₂ ha hy]
  set γ₁ := vertexAngle s a b φ nx ny 0; set γ₂ := vertexAngle s a b φ nx ny 1
  have hsin_ne : Real.sin (γ₁ - γ₂) ≠ 0 :=
    (sin_vertexAngle_zero_sub_one_ne_zero_iff hpos₁ hpos₂).mpr ⟨ha, hy⟩
  have htrig : Real.sin (φ - γ₂) * Real.cos (φ - β) - Real.cos (φ - γ₂) * Real.sin (φ - β) =
      Real.sin (β - γ₂) := by rw [← Real.sin_sub]; congr 1; ring
  field_simp [hsin_ne, hsinφβ]
  linear_combination Real.sin (φ - γ₁) * htrig

/-- Chopped triangular prism volume `(1 / 6) * |V_{1,2} W_1| * |V_{1,2} W_2| *
(|Q_1 W_1| + |P V_{1,2}| + |Q_2 W_2|)` from Appendix A.3. -/
def choppedPrismVol (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ) : ℝ :=
  let x₁ := ((nx : ℝ) + 1) * a; let y₀ := (ny : ℝ) * b; let z₁ := ((nz : ℝ) + 1) * c
  let w1y := rayY s φ β x₁; let w2x := rayX s φ β y₀
  (1 / 6 : ℝ) * |(w1y - y₀) * (x₁ - w2x) *
    ((z₁ - planeZ s d dz φ mz x₁ w1y) + (z₁ - planeZ s d dz φ mz x₁ y₀) +
      (z₁ - planeZ s d dz φ mz w2x y₀))|

theorem choppedPrismVol_def (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ) :
    choppedPrismVol s d a b c dz φ β nx ny nz mz =
      let x₁ := ((nx : ℝ) + 1) * a; let y₀ := (ny : ℝ) * b; let z₁ := ((nz : ℝ) + 1) * c
      let w1y := rayY s φ β x₁; let w2x := rayX s φ β y₀
      (1 / 6 : ℝ) * |(w1y - y₀) * (x₁ - w2x) *
        ((z₁ - planeZ s d dz φ mz x₁ w1y) + (z₁ - planeZ s d dz φ mz x₁ y₀) +
          (z₁ - planeZ s d dz φ mz w2x y₀))| := by rfl

/-- When all three vertical clearances are nonnegative, `choppedPrismVol` coincides with the
product of individual unsigned segment lengths `(1 / 6) * |V_{1,2} W_1| * |V_{1,2} W_2| *
(|Q_1 W_1| + |P V_{1,2}| + |Q_2 W_2|)`. -/
theorem choppedPrismVol_eq_unsigned_edges {s d a b c dz φ β : ℝ} {nx ny nz mz : ℤ}
    (hq1 : 0 ≤ ((nz : ℝ) + 1) * c -
      planeZ s d dz φ mz (((nx : ℝ) + 1) * a) (rayY s φ β (((nx : ℝ) + 1) * a)))
    (hp : 0 ≤ ((nz : ℝ) + 1) * c - planeZ s d dz φ mz (((nx : ℝ) + 1) * a) ((ny : ℝ) * b))
    (hq2 : 0 ≤ ((nz : ℝ) + 1) * c -
      planeZ s d dz φ mz (rayX s φ β ((ny : ℝ) * b)) ((ny : ℝ) * b)) :
    let x₁ := ((nx : ℝ) + 1) * a; let y₀ := (ny : ℝ) * b; let z₁ := ((nz : ℝ) + 1) * c
    let w1y := rayY s φ β x₁; let w2x := rayX s φ β y₀
    choppedPrismVol s d a b c dz φ β nx ny nz mz =
      (1 / 6 : ℝ) * |w1y - y₀| * |x₁ - w2x| *
        (|z₁ - planeZ s d dz φ mz x₁ w1y| + |z₁ - planeZ s d dz φ mz x₁ y₀| +
          |z₁ - planeZ s d dz φ mz w2x y₀|) := by
  rw [choppedPrismVol_def]; dsimp only
  rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg (add_nonneg hq1 hp) hq2),
    abs_of_nonneg hq1, abs_of_nonneg hp, abs_of_nonneg hq2]; ring

/-- Exact Appendix A.3 algebraic reduction of `choppedPrismVol` to the cubic combination of
`gFactor`, `hFactor`, and `gVertexFactor`. -/
theorem choppedPrismVol_eq {s d a b c dz φ β : ℝ} {nx ny nz mz : ℤ}
    (ha : 0 < a) (htan : tanAlpha s d dz mz ≠ 0)
    (hsin : Real.sin φ ≠ 0) (hcos : Real.cos φ ≠ 0)
    (hcosβ : Real.cos β ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0) (hsinφβ : Real.sin (φ - β) ≠ 0) :
    choppedPrismVol s d a b c dz φ β nx ny nz mz =
      (1 / 6 : ℝ) * a ^ 3 * |(tanAlpha s d dz mz / Real.sin φ) *
        ((Real.cos (φ - β) / Real.cos β) * gFactor s d a c dz φ β nx nz mz ^ 3 +
          Real.tan φ * (Real.sin (φ - β) / Real.cos β) * hFactor s d a b c dz φ β ny nz mz ^ 3 -
          (1 / Real.cos φ) * gVertexFactor s d a b c dz φ nx ny nz mz ^ 3)| := by
  set t := tanAlpha s d dz mz
  set g := gFactor s d a c dz φ β nx nz mz
  set h := hFactor s d a b c dz φ β ny nz mz
  set gg := gVertexFactor s d a b c dz φ nx ny nz mz
  set α := Real.cos φ * (Real.cos (φ - β) / Real.cos β)
  set γ := Real.sin φ * (Real.sin (φ - β) / Real.cos β)
  have hsum : α + γ = 1 := by
    dsimp [α, γ]; field_simp [hcosβ]; exact cos_add_sin_sub φ β
  have hgg : gg = α * g + γ * h :=
    (gFactor_hFactor_linear_comb hcosβ hcosφβ hsinφβ).symm
  have hpoly : (g - gg) * (gg - h) * (g + gg + h) = α * g ^ 3 + γ * h ^ 3 - gg ^ 3 := by
    rw [hgg]
    have hγ : γ = 1 - α := by linarith
    rw [hγ]; ring
  rw [choppedPrismVol_def]; dsimp only
  rw [rayY_nx_succ_sub_ny ha.ne' hsin hcosφβ, nx_succ_sub_rayX_ny ha.ne' hcos hsinφβ,
    top_sub_planeZ_rayY_nx_succ ha.ne' htan hcosφβ, top_sub_planeZ_vertex12 ha.ne' htan,
    top_sub_planeZ_rayX_ny ha.ne' htan hsinφβ]
  change (1 / 6 : ℝ) * |((a / Real.sin φ) * (g - gg)) * ((a / Real.cos φ) * (gg - h)) *
      (a * t * g + a * t * gg + a * t * h)| = _
  rw [show ((a / Real.sin φ) * (g - gg)) * ((a / Real.cos φ) * (gg - h)) *
        (a * t * g + a * t * gg + a * t * h) =
      a ^ 3 * (t / (Real.sin φ * Real.cos φ) * ((g - gg) * (gg - h) * (g + gg + h))) by ring,
    hpoly, abs_mul, abs_of_pos (pow_pos ha 3), ← mul_assoc]
  congr 2
  dsimp [α, γ]; rw [Real.tan_eq_sin_div_cos]; field_simp [hsin, hcos, hcosβ]

/-- Literal printed closing expression of Appendix A.3, missing the `1 / 6` prefactor. -/
def choppedPrismVolPrinted (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ) : ℝ :=
  a ^ 3 * |(tanAlpha s d dz mz / Real.sin φ) *
    ((Real.cos (φ - β) / Real.cos β) * gFactor s d a c dz φ β nx nz mz ^ 3 +
      Real.tan φ * (Real.sin (φ - β) / Real.cos β) * hFactor s d a b c dz φ β ny nz mz ^ 3 -
      (1 / Real.cos φ) * gVertexFactor s d a b c dz φ nx ny nz mz ^ 3)|

theorem choppedPrismVolPrinted_def (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ) :
    choppedPrismVolPrinted s d a b c dz φ β nx ny nz mz =
      a ^ 3 * |(tanAlpha s d dz mz / Real.sin φ) *
        ((Real.cos (φ - β) / Real.cos β) * gFactor s d a c dz φ β nx nz mz ^ 3 +
          Real.tan φ * (Real.sin (φ - β) / Real.cos β) * hFactor s d a b c dz φ β ny nz mz ^ 3 -
          (1 / Real.cos φ) * gVertexFactor s d a b c dz φ nx ny nz mz ^ 3)| := by rfl

end ChoppedPrism

/-! ### Unified 8-case relative volume `volRelTriangle3D`, 3D Lebesgue proof, and residual slab -/

section UnifiedTriangleVolume

/-- Coefficient-parameterized 3D top-view triangle relative volume formula
with explicit binary switches `C = (cy, cx, cg)`. -/
def volRelTriangle3DCoeff (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ) (cy cx cg : ℝ) : ℝ :=
  (1 / 6 : ℝ) * (a ^ 2 / (b * c)) * |(tanAlpha s d dz mz / Real.sin φ) *
    (cy * (Real.cos (φ - β) / Real.cos β) * gFactor s d a c dz φ β nx nz mz ^ 3 +
      cx * Real.tan φ * (Real.sin (φ - β) / Real.cos β) * hFactor s d a b c dz φ β ny nz mz ^ 3 -
      cg * (1 / Real.cos φ) * gVertexFactor s d a b c dz φ nx ny nz mz ^ 3)|

theorem volRelTriangle3DCoeff_def (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ) (cy cx cg : ℝ) :
    volRelTriangle3DCoeff s d a b c dz φ β nx ny nz mz cy cx cg =
      (1 / 6 : ℝ) * (a ^ 2 / (b * c)) * |(tanAlpha s d dz mz / Real.sin φ) *
        (cy * (Real.cos (φ - β) / Real.cos β) * gFactor s d a c dz φ β nx nz mz ^ 3 +
          cx * Real.tan φ * (Real.sin (φ - β) / Real.cos β) *
            hFactor s d a b c dz φ β ny nz mz ^ 3 -
          cg * (1 / Real.cos φ) * gVertexFactor s d a b c dz φ nx ny nz mz ^ 3)| := by rfl

/-- Unified 3D top-view triangle relative volume with sign-determined switches
`(C_y, C_x, C_g) = (posSwitch g, posSwitch h, posSwitch g_g)`. -/
def volRelTriangle3D (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ) : ℝ :=
  volRelTriangle3DCoeff s d a b c dz φ β nx ny nz mz
    (posSwitch (gFactor s d a c dz φ β nx nz mz))
    (posSwitch (hFactor s d a b c dz φ β ny nz mz))
    (posSwitch (gVertexFactor s d a b c dz φ nx ny nz mz))

theorem volRelTriangle3D_def (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ) :
    volRelTriangle3D s d a b c dz φ β nx ny nz mz =
      volRelTriangle3DCoeff s d a b c dz φ β nx ny nz mz
        (posSwitch (gFactor s d a c dz φ β nx nz mz))
        (posSwitch (hFactor s d a b c dz φ β ny nz mz))
        (posSwitch (gVertexFactor s d a b c dz φ nx ny nz mz)) := by rfl

/-- Bottom-face relative volume formula for a positive-slope slanted plane `planeZ mz` measured
upward from the voxel bottom face `z = nz * c` over the top-view triangle. -/
def volRelTriangle3DLower (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ) : ℝ :=
  volRelTriangle3DCoeff s d a b c dz φ β nx ny (nz - 1) mz
    (posSwitch (-gFactor s d a c dz φ β nx (nz - 1) mz))
    (posSwitch (-hFactor s d a b c dz φ β ny (nz - 1) mz))
    (posSwitch (-gVertexFactor s d a b c dz φ nx ny (nz - 1) mz))

theorem volRelTriangle3DLower_def (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ) :
    volRelTriangle3DLower s d a b c dz φ β nx ny nz mz =
      volRelTriangle3DCoeff s d a b c dz φ β nx ny (nz - 1) mz
        (posSwitch (-gFactor s d a c dz φ β nx (nz - 1) mz))
        (posSwitch (-hFactor s d a b c dz φ β ny (nz - 1) mz))
        (posSwitch (-gVertexFactor s d a b c dz φ nx ny (nz - 1) mz)) := by rfl

/-- General 3D region over the top-view right triangle `x ∈ [rayX (ny * b), (nx + 1) * a]`,
`y ∈ [ny * b, rayY x]`, with vertical fiber `z ∈ [z_lo x y, z_hi x y]`. -/
def triRegion3D (s a b φ β : ℝ) (nx ny : ℤ) (z_lo z_hi : ℝ → ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Icc (rayX s φ β ((ny : ℝ) * b)) (((nx : ℝ) + 1) * a) ∧
    p 1 ∈ Icc ((ny : ℝ) * b) (rayY s φ β (p 0)) ∧
    p 2 ∈ Icc (z_lo (p 0) (p 1)) (z_hi (p 0) (p 1))}

theorem triRegion3D_def (s a b φ β : ℝ) (nx ny : ℤ) (z_lo z_hi : ℝ → ℝ → ℝ) :
    triRegion3D s a b φ β nx ny z_lo z_hi =
      {p | p 0 ∈ Icc (rayX s φ β ((ny : ℝ) * b)) (((nx : ℝ) + 1) * a) ∧
        p 1 ∈ Icc ((ny : ℝ) * b) (rayY s φ β (p 0)) ∧
        p 2 ∈ Icc (z_lo (p 0) (p 1)) (z_hi (p 0) (p 1))} := by rfl

@[simp, grind =] theorem mem_triRegion3D_iff {s a b φ β : ℝ} {nx ny : ℤ}
    {z_lo z_hi : ℝ → ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ triRegion3D s a b φ β nx ny z_lo z_hi ↔
      p 0 ∈ Icc (rayX s φ β ((ny : ℝ) * b)) (((nx : ℝ) + 1) * a) ∧
      p 1 ∈ Icc ((ny : ℝ) * b) (rayY s φ β (p 0)) ∧
      p 2 ∈ Icc (z_lo (p 0) (p 1)) (z_hi (p 0) (p 1)) := by rfl

/-- Upper 3D top-view triangle sub-voxel bounded below by `planeZ mz` and above by
`z = (nz + 1) * c`. -/
def triSubvoxelUpper (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  triRegion3D s a b φ β nx ny (planeZ s d dz φ mz) (fun _ _ ↦ ((nz : ℝ) + 1) * c)

theorem triSubvoxelUpper_def (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ) :
    triSubvoxelUpper s d a b c dz φ β nx ny nz mz =
      triRegion3D s a b φ β nx ny (planeZ s d dz φ mz) (fun _ _ ↦ ((nz : ℝ) + 1) * c) := by rfl

/-- Lower 3D top-view triangle sub-voxel bounded below by `nz * c` and above by `planeZ mz`. -/
def triSubvoxelLower (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  triRegion3D s a b φ β nx ny (fun _ _ ↦ (nz : ℝ) * c) (planeZ s d dz φ mz)

theorem triSubvoxelLower_def (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ) :
    triSubvoxelLower s d a b c dz φ β nx ny nz mz =
      triRegion3D s a b φ β nx ny (fun _ _ ↦ (nz : ℝ) * c) (planeZ s d dz φ mz) := by rfl

private lemma ny_le_rayY_on_tri {s a b φ β : ℝ} {nx ny : ℤ}
    (hcosφβ : Real.cos (φ - β) ≠ 0) (hsinφβ : Real.sin (φ - β) ≠ 0)
    (hx : rayX s φ β ((ny : ℝ) * b) ≤ ((nx : ℝ) + 1) * a)
    (hy : (ny : ℝ) * b ≤ rayY s φ β (((nx : ℝ) + 1) * a)) :
    ∀ x ∈ Icc (rayX s φ β ((ny : ℝ) * b)) (((nx : ℝ) + 1) * a), (ny : ℝ) * b ≤ rayY s φ β x := by
  intro x hxmem
  have hlin : ∀ u : ℝ, rayY s φ β u - (ny : ℝ) * b =
      (u - rayX s φ β ((ny : ℝ) * b)) * Real.tan (φ - β) := fun u ↦ by
    rw [rayY_def, rayX_def, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
    field_simp [hcosφβ, hsinφβ]; ring
  rw [← sub_nonneg, hlin x]
  rcases eq_or_lt_of_le hx with heq | hlt
  · have : x = rayX s φ β ((ny : ℝ) * b) := le_antisymm (hxmem.2.trans heq.symm.le) hxmem.1
    rw [this, sub_self, zero_mul]
  · have htan : 0 ≤ Real.tan (φ - β) := by
      have h1 := sub_nonneg.mpr hy; rw [hlin] at h1
      nlinarith [sub_pos.mpr hlt]
    exact mul_nonneg (sub_nonneg.mpr hxmem.1) htan

/-- When the ray crosses the bottom face `y = ny * b` inside `[nx * a, (nx + 1) * a]` and the
front face `x = (nx + 1) * a` inside `[ny * b, (ny + 1) * b]` with `0 < tan (φ - β)`, and
`planeZ ≥ nz * c` on the triangle, `triSubvoxelUpper` is the exact intersection of `voxel3D` with
the half-spaces `y ≤ rayY x` and `planeZ x y ≤ z`. -/
theorem triSubvoxelUpper_eq_inter_voxel3D {s d a b c dz φ β : ℝ} {nx ny nz mz : ℤ}
    (hcosφβ : Real.cos (φ - β) ≠ 0) (hsinφβ : Real.sin (φ - β) ≠ 0)
    (htan_pos : 0 < Real.tan (φ - β))
    (hx_lo : (nx : ℝ) * a ≤ rayX s φ β ((ny : ℝ) * b))
    (hy_hi : rayY s φ β (((nx : ℝ) + 1) * a) ≤ ((ny : ℝ) + 1) * b)
    (hzbot : ∀ x ∈ Icc (rayX s φ β ((ny : ℝ) * b)) (((nx : ℝ) + 1) * a),
      ∀ y ∈ Icc ((ny : ℝ) * b) (rayY s φ β x), (nz : ℝ) * c ≤ planeZ s d dz φ mz x y) :
    triSubvoxelUpper s d a b c dz φ β nx ny nz mz =
      voxel3D a b c nx ny nz ∩ {p | p 1 ≤ rayY s φ β (p 0) ∧
        planeZ s d dz φ mz (p 0) (p 1) ≤ p 2} := by
  have hmono : ∀ u v : ℝ, u ≤ v → rayY s φ β u ≤ rayY s φ β v := fun u v huv ↦ by
    rw [rayY_def, rayY_def]; nlinarith
  have h0 : rayY s φ β (rayX s φ β ((ny : ℝ) * b)) = (ny : ℝ) * b := rayY_rayX hcosφβ hsinφβ
  ext p; simp only [triSubvoxelUpper_def, mem_triRegion3D_iff, mem_inter_iff, mem_voxel3D_iff,
    mem_ofPred_eq, mem_Icc]
  refine ⟨fun ⟨hx, hy, hz⟩ ↦ ⟨⟨⟨le_trans hx_lo hx.1, hx.2⟩,
      ⟨hy.1, le_trans hy.2 (le_trans (hmono _ _ hx.2) hy_hi)⟩,
      ⟨le_trans (hzbot (p 0) hx (p 1) hy) hz.1, hz.2⟩⟩, ⟨hy.2, hz.1⟩⟩,
    fun ⟨⟨⟨_, hx2⟩, ⟨hy1, _⟩, ⟨_, hz2⟩⟩, hray, hz1⟩ ↦ ?_⟩
  have hx1 : rayX s φ β ((ny : ℝ) * b) ≤ p 0 := by
    have hdiff : 0 ≤ rayY s φ β (p 0) - rayY s φ β (rayX s φ β ((ny : ℝ) * b)) := by linarith
    rw [rayY_def, rayY_def] at hdiff
    have : 0 ≤ (p 0 - rayX s φ β ((ny : ℝ) * b)) * Real.tan (φ - β) := by linarith
    nlinarith
  exact ⟨⟨hx1, hx2⟩, ⟨hy1, hray⟩, ⟨hz1, hz2⟩⟩

private lemma double_integral_tri_signed {s d a b c dz φ β σ : ℝ} {nx ny nz' mz : ℤ}
    (ha : 0 < a) (htan : 0 < tanAlpha s d dz mz) (hσ : σ ≠ 0)
    (hsin : Real.sin φ ≠ 0) (hcos : Real.cos φ ≠ 0)
    (hcosβ : Real.cos β ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0) (hsinφβ : Real.sin (φ - β) ≠ 0) :
    (∫ x in rayX s φ β ((ny : ℝ) * b)..((nx : ℝ) + 1) * a,
      ∫ y in (ny : ℝ) * b..rayY s φ β x,
        max (σ * (((nz' : ℝ) + 1) * c - planeZ s d dz φ mz x y)) 0) =
      ((1 / 6 : ℝ) * a ^ 3 * (tanAlpha s d dz mz / Real.sin φ) *
        ((Real.cos (φ - β) / Real.cos β) * (max (σ * gFactor s d a c dz φ β nx nz' mz) 0) ^ 3 +
          Real.tan φ * (Real.sin (φ - β) / Real.cos β) *
            (max (σ * hFactor s d a b c dz φ β ny nz' mz) 0) ^ 3 -
          (1 / Real.cos φ) *
            (max (σ * gVertexFactor s d a b c dz φ nx ny nz' mz) 0) ^ 3)) / σ ^ 2 := by
  set t := tanAlpha s d dz mz
  set x0 := rayX s φ β ((ny : ℝ) * b); set x1 := ((nx : ℝ) + 1) * a; set y0 := (ny : ℝ) * b
  set m1 := σ * t * (Real.cos β / Real.cos (φ - β))
  set k1 := σ * (((nz' : ℝ) + 1) * c) - m1 * (s * Real.cos φ)
  set m2 := σ * t * Real.cos φ
  set k2 := σ * (((nz' : ℝ) + 1) * c - t * (s - y0 * Real.sin φ))
  have hm1 : m1 ≠ 0 := mul_ne_zero (mul_ne_zero hσ htan.ne') (div_ne_zero hcosβ hcosφβ)
  have hm2 : m2 ≠ 0 := mul_ne_zero (mul_ne_zero hσ htan.ne') hcos
  have hinner : ∀ x : ℝ, ∫ y in y0..rayY s φ β x,
        max (σ * (((nz' : ℝ) + 1) * c - planeZ s d dz φ mz x y)) 0 =
      ((max (m1 * x + k1) 0) ^ 2 - (max (m2 * x + k2) 0) ^ 2) / (2 * (σ * t * Real.sin φ)) :=
    fun x ↦ by
      rw [show (fun y : ℝ ↦ max (σ * (((nz' : ℝ) + 1) * c - planeZ s d dz φ mz x y)) 0) =
          fun y : ℝ ↦ max (σ * t * Real.sin φ * y +
            σ * (((nz' : ℝ) + 1) * c - t * (s - x * Real.cos φ))) 0 by
        ext y; rw [planeZ_def]; congr 1; ring,
        integral_max_affine_zero (mul_ne_zero (mul_ne_zero hσ htan.ne') hsin)]
      have h1 : σ * t * Real.sin φ * rayY s φ β x +
          σ * (((nz' : ℝ) + 1) * c - t * (s - x * Real.cos φ)) = m1 * x + k1 := by
        have hp := planeZ_rayY (s := s) (d := d) (dz := dz) (φ := φ) (β := β) (mz := mz)
          (x := x) hcosφβ
        rw [planeZ_def] at hp; dsimp [m1, k1]; linear_combination -σ * hp
      have h2 : σ * t * Real.sin φ * y0 +
          σ * (((nz' : ℝ) + 1) * c - t * (s - x * Real.cos φ)) = m2 * x + k2 := by
        dsimp [m2, k2]; ring
      rw [h1, h2]
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ (max (m1 * x + k1) 0) ^ 2) volume x0 x1 :=
    (show Continuous fun x : ℝ ↦ (max (m1 * x + k1) 0) ^ 2 by fun_prop).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (max (m2 * x + k2) 0) ^ 2) volume x0 x1 :=
    (show Continuous fun x : ℝ ↦ (max (m2 * x + k2) 0) ^ 2 by fun_prop).intervalIntegrable _ _
  have h1_x1 : max (m1 * x1 + k1) 0 = a * t * max (σ * gFactor s d a c dz φ β nx nz' mz) 0 := by
    have hp := top_sub_planeZ_rayY_nx_succ (s := s) (d := d) (a := a) (c := c) (dz := dz)
      (φ := φ) (β := β) (nx := nx) (nz := nz') (mz := mz) ha.ne' htan.ne' hcosφβ
    rw [planeZ_rayY hcosφβ] at hp
    rw [show m1 * x1 + k1 = a * t * (σ * gFactor s d a c dz φ β nx nz' mz) by
        dsimp [m1, k1, x1]; linear_combination σ * hp,
      ← mul_zero (a * t), ← mul_max_of_nonneg _ _ (mul_pos ha htan).le, mul_zero]
  have h1_x0 : max (m1 * x0 + k1) 0 = a * t * max (σ * hFactor s d a b c dz φ β ny nz' mz) 0 := by
    have hp := top_sub_planeZ_rayX_ny (s := s) (d := d) (a := a) (b := b) (c := c) (dz := dz)
      (φ := φ) (β := β) (ny := ny) (nz := nz') (mz := mz) ha.ne' htan.ne' hsinφβ
    have hpy := planeZ_rayY (s := s) (d := d) (dz := dz) (φ := φ) (β := β) (mz := mz)
      (x := x0) hcosφβ
    rw [rayY_rayX hcosφβ hsinφβ] at hpy; rw [hpy] at hp
    rw [show m1 * x0 + k1 = a * t * (σ * hFactor s d a b c dz φ β ny nz' mz) by
        dsimp [m1, k1]; linear_combination σ * hp,
      ← mul_zero (a * t), ← mul_max_of_nonneg _ _ (mul_pos ha htan).le, mul_zero]
  have h2_x1 : max (m2 * x1 + k2) 0 =
      a * t * max (σ * gVertexFactor s d a b c dz φ nx ny nz' mz) 0 := by
    have hp := top_sub_planeZ_vertex12 (s := s) (d := d) (a := a) (b := b) (c := c) (dz := dz)
      (φ := φ) (nx := nx) (ny := ny) (nz := nz') (mz := mz) ha.ne' htan.ne'
    rw [planeZ_def] at hp
    rw [show m2 * x1 + k2 = a * t * (σ * gVertexFactor s d a b c dz φ nx ny nz' mz) by
        dsimp [m2, k2, x1, y0]; linear_combination σ * hp,
      ← mul_zero (a * t), ← mul_max_of_nonneg _ _ (mul_pos ha htan).le, mul_zero]
  have h2_x0 : max (m2 * x0 + k2) 0 = a * t * max (σ * hFactor s d a b c dz φ β ny nz' mz) 0 := by
    have hp := top_sub_planeZ_rayX_ny (s := s) (d := d) (a := a) (b := b) (c := c) (dz := dz)
      (φ := φ) (β := β) (ny := ny) (nz := nz') (mz := mz) ha.ne' htan.ne' hsinφβ
    rw [planeZ_def] at hp
    rw [show m2 * x0 + k2 = a * t * (σ * hFactor s d a b c dz φ β ny nz' mz) by
        dsimp [m2, k2, x0, y0]; linear_combination σ * hp,
      ← mul_zero (a * t), ← mul_max_of_nonneg _ _ (mul_pos ha htan).le, mul_zero]
  simp_rw [hinner]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hint1 hint2,
    integral_max_affine_zero_sq hm1, integral_max_affine_zero_sq hm2,
    h1_x1, h1_x0, h2_x1, h2_x0, Real.tan_eq_sin_div_cos]
  have htrig := cos_add_sin_sub φ β
  dsimp [m1, m2]
  field_simp [hσ, htan.ne', hsin, hcos, hcosβ, hcosφβ]
  linear_combination
    -6 * (max (σ * hFactor s d a b c dz φ β ny nz' mz) 0) ^ 3 * htrig

/-- **Uniform Double-FTC Triangle Volume Theorem (all 8 sign patterns)**: for every orthorhombic
voxel (`a, b, c > 0`) and positive-slope slanted plane (`tanAlpha > 0`), the exact 3D Lebesgue
volume of `triSubvoxelUpper` divided by `a * b * c` equals `volRelTriangle3D` across all 8
binary configurations of
`(posSwitch g, posSwitch h, posSwitch g_g) ∈ {0, 1}³`. -/
theorem volume_real_triSubvoxelUpper_div {s d a b c dz φ β : ℝ} {nx ny nz mz : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (htan : 0 < tanAlpha s d dz mz)
    (hsin : Real.sin φ ≠ 0) (hcos : Real.cos φ ≠ 0)
    (hcosβ : Real.cos β ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0) (hsinφβ : Real.sin (φ - β) ≠ 0)
    (hx : rayX s φ β ((ny : ℝ) * b) ≤ ((nx : ℝ) + 1) * a)
    (hy : (ny : ℝ) * b ≤ rayY s φ β (((nx : ℝ) + 1) * a)) :
    volume.real (triSubvoxelUpper s d a b c dz φ β nx ny nz mz) / (a * b * c) =
      volRelTriangle3D s d a b c dz φ β nx ny nz mz := by
  have hnn : 0 ≤ volume.real (triSubvoxelUpper s d a b c dz φ β nx ny nz mz) :=
    MeasureTheory.measureReal_nonneg
  have hray := ny_le_rayY_on_tri hcosφβ hsinφβ hx hy
  rw [triSubvoxelUpper_def, triRegion3D_def, volume_real_region3D hx continuous_const
    (continuous_rayY s φ β) (continuous_planeZ s d dz φ mz)
    (continuous_uncurry_const (((nz : ℝ) + 1) * c)) hray] at hnn ⊢
  have hI := double_integral_tri_signed (s := s) (d := d) (a := a) (b := b) (c := c) (dz := dz)
    (φ := φ) (β := β) (σ := 1) (nx := nx) (ny := ny) (nz' := nz) (mz := mz)
    ha htan one_ne_zero hsin hcos hcosβ hcosφβ hsinφβ
  simp only [one_mul, one_pow, div_one] at hI; rw [hI] at hnn ⊢
  rw [← abs_of_nonneg hnn, mul_assoc ((1 / 6 : ℝ) * a ^ 3), abs_mul,
    abs_of_pos (mul_pos (by norm_num) (pow_pos ha 3)), volRelTriangle3D_def,
    volRelTriangle3DCoeff_def]
  set g := gFactor s d a c dz φ β nx nz mz
  set h := hFactor s d a b c dz φ β ny nz mz
  set gg := gVertexFactor s d a b c dz φ nx ny nz mz
  rw [show posSwitch g * (Real.cos (φ - β) / Real.cos β) * g ^ 3 =
      (Real.cos (φ - β) / Real.cos β) * (posSwitch g * g ^ 3) by ring,
    show posSwitch h * Real.tan φ * (Real.sin (φ - β) / Real.cos β) * h ^ 3 =
      Real.tan φ * (Real.sin (φ - β) / Real.cos β) * (posSwitch h * h ^ 3) by ring,
    show posSwitch gg * (1 / Real.cos φ) * gg ^ 3 =
      (1 / Real.cos φ) * (posSwitch gg * gg ^ 3) by ring]
  simp only [posSwitch_mul_cube]; field_simp [ha.ne', hb.ne', hc.ne']

/-- Exact 3D Lebesgue volume of `triSubvoxelLower` when `tanAlpha s d dz mz < 0`, reduced to
`volRelTriangle3D` by `z ↦ -z` reflection (`nz ↦ -nz - 1`, `mz ↦ -mz`). -/
theorem volume_real_triSubvoxelLower_div_of_neg {s d a b c dz φ β : ℝ} {nx ny nz mz : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (htan : tanAlpha s d dz mz < 0)
    (hsin : Real.sin φ ≠ 0) (hcos : Real.cos φ ≠ 0)
    (hcosβ : Real.cos β ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0) (hsinφβ : Real.sin (φ - β) ≠ 0)
    (hx : rayX s φ β ((ny : ℝ) * b) ≤ ((nx : ℝ) + 1) * a)
    (hy : (ny : ℝ) * b ≤ rayY s φ β (((nx : ℝ) + 1) * a)) :
    volume.real (triSubvoxelLower s d a b c dz φ β nx ny nz mz) / (a * b * c) =
      volRelTriangle3D s d a b c dz φ β nx ny (-nz - 1) (-mz) := by
  have hray := ny_le_rayY_on_tri hcosφβ hsinφβ hx hy
  rw [show volume.real (triSubvoxelLower s d a b c dz φ β nx ny nz mz) =
      volume.real (triSubvoxelUpper s d a b c dz φ β nx ny (-nz - 1) (-mz)) by
    rw [triSubvoxelLower_def, triSubvoxelUpper_def, triRegion3D_def, triRegion3D_def,
      volume_real_region3D hx continuous_const (continuous_rayY s φ β)
        (continuous_uncurry_const ((nz : ℝ) * c)) (continuous_planeZ s d dz φ mz) hray,
      volume_real_region3D hx continuous_const (continuous_rayY s φ β)
        (continuous_planeZ s d dz φ (-mz))
        (continuous_uncurry_const ((((-nz - 1 : ℤ) : ℝ) + 1) * c)) hray]
    congr 1; ext x; congr 1; ext y
    simp only [planeZ_neg_mz, Int.cast_sub, Int.cast_neg, Int.cast_one]; congr 1; ring]
  exact volume_real_triSubvoxelUpper_div ha hb hc (by rw [tanAlpha_neg]; linarith)
    hsin hcos hcosβ hcosφβ hsinφβ hx hy

/-- Exact 3D Lebesgue volume of `triSubvoxelLower` when `0 < tanAlpha s d dz mz`, expressed via
`volRelTriangle3DLower`. -/
theorem volume_real_triSubvoxelLower_div_of_pos {s d a b c dz φ β : ℝ} {nx ny nz mz : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (htan : 0 < tanAlpha s d dz mz)
    (hsin : Real.sin φ ≠ 0) (hcos : Real.cos φ ≠ 0)
    (hcosβ : Real.cos β ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0) (hsinφβ : Real.sin (φ - β) ≠ 0)
    (hx : rayX s φ β ((ny : ℝ) * b) ≤ ((nx : ℝ) + 1) * a)
    (hy : (ny : ℝ) * b ≤ rayY s φ β (((nx : ℝ) + 1) * a)) :
    volume.real (triSubvoxelLower s d a b c dz φ β nx ny nz mz) / (a * b * c) =
      volRelTriangle3DLower s d a b c dz φ β nx ny nz mz := by
  have hnn : 0 ≤ volume.real (triSubvoxelLower s d a b c dz φ β nx ny nz mz) :=
    MeasureTheory.measureReal_nonneg
  have hray := ny_le_rayY_on_tri hcosφβ hsinφβ hx hy
  rw [triSubvoxelLower_def, triRegion3D_def, volume_real_region3D hx continuous_const
    (continuous_rayY s φ β) (continuous_uncurry_const ((nz : ℝ) * c))
    (continuous_planeZ s d dz φ mz) hray] at hnn ⊢
  have hI := double_integral_tri_signed (s := s) (d := d) (a := a) (b := b) (c := c) (dz := dz)
    (φ := φ) (β := β) (σ := -1) (nx := nx) (ny := ny) (nz' := nz - 1) (mz := mz)
    ha htan (by norm_num) hsin hcos hcosβ hcosφβ hsinφβ
  rw [show (∫ x in rayX s φ β ((ny : ℝ) * b)..((nx : ℝ) + 1) * a,
        ∫ y in (ny : ℝ) * b..rayY s φ β x, max (planeZ s d dz φ mz x y - (nz : ℝ) * c) 0) =
      ∫ x in rayX s φ β ((ny : ℝ) * b)..((nx : ℝ) + 1) * a, ∫ y in (ny : ℝ) * b..rayY s φ β x,
        max ((-1 : ℝ) * ((((nz - 1 : ℤ) : ℝ) + 1) * c - planeZ s d dz φ mz x y)) 0 by
      congr 1; ext x; congr 1; ext y; simp only [Int.cast_sub, Int.cast_one]; congr 1; ring,
    hI] at hnn ⊢
  have hnc : ∀ u : ℝ, (max (-1 * u) 0) ^ 3 = -(posSwitch (-u) * u ^ 3) := fun u ↦ by
    rw [neg_one_mul, ← posSwitch_mul_cube (-u)]; ring
  simp only [hnc, neg_one_sq, div_one] at hnn ⊢
  set t := tanAlpha s d dz mz / Real.sin φ
  set g := gFactor s d a c dz φ β nx (nz - 1) mz
  set h := hFactor s d a b c dz φ β ny (nz - 1) mz
  set gg := gVertexFactor s d a b c dz φ nx ny (nz - 1) mz
  have hsimp : (1 / 6 : ℝ) * a ^ 3 * t *
      ((Real.cos (φ - β) / Real.cos β) * -(posSwitch (-g) * g ^ 3) +
        Real.tan φ * (Real.sin (φ - β) / Real.cos β) * -(posSwitch (-h) * h ^ 3) -
        (1 / Real.cos φ) * -(posSwitch (-gg) * gg ^ 3)) =
      -((1 / 6 : ℝ) * a ^ 3 * (t * (posSwitch (-g) * (Real.cos (φ - β) / Real.cos β) * g ^ 3 +
        posSwitch (-h) * Real.tan φ * (Real.sin (φ - β) / Real.cos β) * h ^ 3 -
        posSwitch (-gg) * (1 / Real.cos φ) * gg ^ 3))) := by ring
  rw [hsimp] at hnn ⊢
  rw [← abs_of_nonneg hnn, abs_neg, abs_mul, abs_of_pos (mul_pos (by norm_num) (pow_pos ha 3)),
    volRelTriangle3DLower_def, volRelTriangle3DCoeff_def]
  dsimp only [t, g, h, gg]; field_simp [ha.ne', hb.ne', hc.ne']

/-- Specialization of `volRelTriangle3D` to the full chopped prism `C = (1, 1, 1)`. -/
theorem volRelTriangle3D_choppedPrism {s d a b c dz φ β : ℝ} {nx ny nz mz : ℤ}
    (hg : 0 < gFactor s d a c dz φ β nx nz mz)
    (hh : 0 < hFactor s d a b c dz φ β ny nz mz)
    (hgg : 0 < gVertexFactor s d a b c dz φ nx ny nz mz) :
    volRelTriangle3D s d a b c dz φ β nx ny nz mz =
      (1 / 6 : ℝ) * (a ^ 2 / (b * c)) * |(tanAlpha s d dz mz / Real.sin φ) *
        ((Real.cos (φ - β) / Real.cos β) * gFactor s d a c dz φ β nx nz mz ^ 3 +
          Real.tan φ * (Real.sin (φ - β) / Real.cos β) * hFactor s d a b c dz φ β ny nz mz ^ 3 -
          (1 / Real.cos φ) * gVertexFactor s d a b c dz φ nx ny nz mz ^ 3)| := by
  rw [volRelTriangle3D_def, volRelTriangle3DCoeff_def, posSwitch_of_pos hg, posSwitch_of_pos hh,
    posSwitch_of_pos hgg]; ring_nf

/-- Specialization of `volRelTriangle3D` to the single-tetrahedron case `C = (1, 0, 0)`. -/
theorem volRelTriangle3D_tetrahedron {s d a b c dz φ β : ℝ} {nx ny nz mz : ℤ}
    (hg : 0 < gFactor s d a c dz φ β nx nz mz)
    (hh : hFactor s d a b c dz φ β ny nz mz ≤ 0)
    (hgg : gVertexFactor s d a b c dz φ nx ny nz mz ≤ 0) :
    volRelTriangle3D s d a b c dz φ β nx ny nz mz =
      (1 / 6 : ℝ) * (a ^ 2 / (b * c)) * |(tanAlpha s d dz mz / Real.sin φ) *
        (Real.cos (φ - β) / Real.cos β) * gFactor s d a c dz φ β nx nz mz ^ 3| := by
  rw [volRelTriangle3D_def, volRelTriangle3DCoeff_def, posSwitch_of_pos hg,
    posSwitch_of_nonpos hh, posSwitch_of_nonpos hgg]; ring_nf

/-- In the chopped-prism regime (`g, h, g_g > 0`), `choppedPrismVol` equals the exact 3D Lebesgue
volume of `triSubvoxelUpper`. -/
theorem choppedPrismVol_eq_volume_real {s d a b c dz φ β : ℝ} {nx ny nz mz : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (htan : 0 < tanAlpha s d dz mz)
    (hsin : Real.sin φ ≠ 0) (hcos : Real.cos φ ≠ 0)
    (hcosβ : Real.cos β ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0) (hsinφβ : Real.sin (φ - β) ≠ 0)
    (hx : rayX s φ β ((ny : ℝ) * b) ≤ ((nx : ℝ) + 1) * a)
    (hy : (ny : ℝ) * b ≤ rayY s φ β (((nx : ℝ) + 1) * a))
    (hg : 0 < gFactor s d a c dz φ β nx nz mz)
    (hh : 0 < hFactor s d a b c dz φ β ny nz mz)
    (hgg : 0 < gVertexFactor s d a b c dz φ nx ny nz mz) :
    choppedPrismVol s d a b c dz φ β nx ny nz mz =
      volume.real (triSubvoxelUpper s d a b c dz φ β nx ny nz mz) := by
  have hvol := volume_real_triSubvoxelUpper_div (nz := nz) ha hb hc htan hsin hcos hcosβ
    hcosφβ hsinφβ hx hy
  rw [volRelTriangle3D_choppedPrism hg hh hgg] at hvol
  rw [choppedPrismVol_eq ha htan.ne' hsin hcos hcosβ hcosφβ hsinφβ]
  have habc : a * b * c ≠ 0 := by positivity
  have hvol' := (div_eq_iff habc).mp hvol
  rw [hvol']; field_simp [hb.ne', hc.ne']

/-- Residual relative volume between consecutive detector rows `mz - 1` and `mz` for a top-view
triangle. -/
def volResTriangle3D (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ) : ℝ :=
  volRelTriangle3D s d a b c dz φ β nx ny nz (mz - 1) -
    volRelTriangle3D s d a b c dz φ β nx ny nz mz

theorem volResTriangle3D_def (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ) :
    volResTriangle3D s d a b c dz φ β nx ny nz mz =
      volRelTriangle3D s d a b c dz φ β nx ny nz (mz - 1) -
        volRelTriangle3D s d a b c dz φ β nx ny nz mz := by rfl

/-- 3D top-view triangle slab between slanted planes `mz - 1` and `mz`, clipped at
`z = (nz + 1) * c`. -/
def triSubvoxelSlab (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  triRegion3D s a b φ β nx ny (planeZ s d dz φ (mz - 1))
    (fun x y ↦ min (planeZ s d dz φ mz x y) (((nz : ℝ) + 1) * c))

theorem triSubvoxelSlab_def (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ) :
    triSubvoxelSlab s d a b c dz φ β nx ny nz mz =
      triRegion3D s a b φ β nx ny (planeZ s d dz φ (mz - 1))
        (fun x y ↦ min (planeZ s d dz φ mz x y) (((nz : ℝ) + 1) * c)) := by rfl

private lemma max_sub_eq_add_max_min {z_lo z_hi z_top : ℝ} (hle : z_lo ≤ z_hi) :
    max (z_top - z_lo) 0 = max (min z_hi z_top - z_lo) 0 + max (z_top - z_hi) 0 := by
  rcases le_total z_top z_lo with h1 | h1
  · have h2 := le_trans h1 hle
    rw [min_eq_right h2, max_eq_right (sub_nonpos.mpr h1), max_eq_right (sub_nonpos.mpr h2),
      add_zero]
  · rcases le_total z_top z_hi with h2 | h2
    · rw [min_eq_right h2, max_eq_left (sub_nonneg.mpr h1), max_eq_right (sub_nonpos.mpr h2),
        add_zero]
    · rw [min_eq_left h2, max_eq_left (sub_nonneg.mpr hle), max_eq_left (sub_nonneg.mpr h1),
        max_eq_left (sub_nonneg.mpr h2)]; ring

/-- Exact 3D Lebesgue volume of `triSubvoxelSlab` divided by `a * b * c` equals `volResTriangle3D`
whenever the `mz - 1` plane lies below the `mz` plane on the triangle. -/
theorem volume_real_triSubvoxelSlab_div {s d a b c dz φ β : ℝ} {nx ny nz mz : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (htan_prev : 0 < tanAlpha s d dz (mz - 1)) (htan : 0 < tanAlpha s d dz mz)
    (hsin : Real.sin φ ≠ 0) (hcos : Real.cos φ ≠ 0)
    (hcosβ : Real.cos β ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0) (hsinφβ : Real.sin (φ - β) ≠ 0)
    (hx : rayX s φ β ((ny : ℝ) * b) ≤ ((nx : ℝ) + 1) * a)
    (hy : (ny : ℝ) * b ≤ rayY s φ β (((nx : ℝ) + 1) * a))
    (hplane : ∀ x ∈ Icc (rayX s φ β ((ny : ℝ) * b)) (((nx : ℝ) + 1) * a),
      ∀ y ∈ Icc ((ny : ℝ) * b) (rayY s φ β x),
        planeZ s d dz φ (mz - 1) x y ≤ planeZ s d dz φ mz x y) :
    volume.real (triSubvoxelSlab s d a b c dz φ β nx ny nz mz) / (a * b * c) =
      volResTriangle3D s d a b c dz φ β nx ny nz mz := by
  have hray := ny_le_rayY_on_tri hcosφβ hsinφβ hx hy
  have hc_top := continuous_uncurry_const (((nz : ℝ) + 1) * c)
  have hcz_prev := continuous_planeZ s d dz φ (mz - 1)
  have hcz_cur := continuous_planeZ s d dz φ mz
  have hadd := volume_real_region3D_add hx continuous_const (continuous_rayY s φ β) hcz_prev hc_top
    hcz_prev (show Continuous (Function.uncurry fun x y ↦
      min (planeZ s d dz φ mz x y) (((nz : ℝ) + 1) * c)) from hcz_cur.min hc_top)
    hcz_cur hc_top hray (fun x hxmem y hymem ↦ max_sub_eq_add_max_min (hplane x hxmem y hymem))
  have hslab : volume.real (triSubvoxelSlab s d a b c dz φ β nx ny nz mz) =
      volume.real (triSubvoxelUpper s d a b c dz φ β nx ny nz (mz - 1)) -
        volume.real (triSubvoxelUpper s d a b c dz φ β nx ny nz mz) := by
    rw [triSubvoxelSlab_def, triSubvoxelUpper_def, triSubvoxelUpper_def,
      triRegion3D_def, triRegion3D_def, triRegion3D_def]; linarith
  rw [hslab, sub_div,
    volume_real_triSubvoxelUpper_div ha hb hc htan_prev hsin hcos hcosβ hcosφβ hsinφβ hx hy,
    volume_real_triSubvoxelUpper_div ha hb hc htan hsin hcos hcosβ hcosφβ hsinφβ hx hy,
    volResTriangle3D_def]

end UnifiedTriangleVolume

/-! ### Singularity limit `φ → 0` for the 3D top-view triangle -/

section SingularityLimit

/-- Singularity limit formula for the 3D top-view triangle relative volume at `φ = 0` in
coordinate form (valid for all `ny`, including `ny = 0`). -/
def volRelTriangle3DPhiZero (s d a b c dz β : ℝ) (nx ny nz mz : ℤ) : ℝ :=
  let g₀ := gFactor s d a c dz 0 β nx nz mz
  let h₀ := hFactor s d a b c dz 0 β ny nz mz
  (1 / 6 : ℝ) * (a ^ 2 / (b * c)) * |tanAlpha s d dz mz *
    (posSwitch g₀ * g₀ ^ 2 *
        (Real.tan β * g₀ + 3 * (Real.tan β * ((s - ((nx : ℝ) + 1) * a) / a) - (ny : ℝ) * b / a)) -
      posSwitch h₀ * Real.tan β * h₀ ^ 3)|

theorem volRelTriangle3DPhiZero_def (s d a b c dz β : ℝ) (nx ny nz mz : ℤ) :
    volRelTriangle3DPhiZero s d a b c dz β nx ny nz mz =
      let g₀ := gFactor s d a c dz 0 β nx nz mz
      let h₀ := hFactor s d a b c dz 0 β ny nz mz
      (1 / 6 : ℝ) * (a ^ 2 / (b * c)) * |tanAlpha s d dz mz *
        (posSwitch g₀ * g₀ ^ 2 *
            (Real.tan β * g₀ +
              3 * (Real.tan β * ((s - ((nx : ℝ) + 1) * a) / a) - (ny : ℝ) * b / a)) -
          posSwitch h₀ * Real.tan β * h₀ ^ 3)| := by rfl

private lemma hasDerivAt_tri_gTerm_zero {s d a c dz β : ℝ} {nx nz mz : ℤ}
    (hcosβ : Real.cos β ≠ 0) :
    let g₀ := gFactor s d a c dz 0 β nx nz mz
    HasDerivAt (fun φ ↦ (Real.cos (φ - β) / Real.cos β) *
        (max (gFactor s d a c dz φ β nx nz mz) 0) ^ 3)
      (posSwitch g₀ * g₀ ^ 2 *
        (Real.tan β * g₀ + 3 * Real.tan β * ((s - ((nx : ℝ) + 1) * a) / a))) 0 := by
  intro g₀
  set c_const := (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz)
  set x₁ := ((nx : ℝ) + 1) * a
  have hcos0 : Real.cos (0 - β) ≠ 0 := by simpa [zero_sub, Real.cos_neg] using hcosβ
  have hd_cos : HasDerivAt (fun φ : ℝ ↦ Real.cos (φ - β)) (Real.sin β) 0 := by
    have h := (Real.hasDerivAt_cos (0 - β)).comp 0 ((hasDerivAt_id (0 : ℝ)).sub_const β)
    simpa [Function.comp_def, zero_sub, Real.sin_neg] using h
  have hd_q1 := (hd_cos.div_const (Real.cos β)).congr_deriv (Real.tan_eq_sin_div_cos β).symm
  have hd_q2 : HasDerivAt (fun φ : ℝ ↦ Real.cos β / Real.cos (φ - β)) (-Real.tan β) 0 :=
    ((hasDerivAt_const (0 : ℝ) (Real.cos β)).div hd_cos hcos0).congr_deriv (by
      rw [zero_sub, Real.cos_neg, Real.tan_eq_sin_div_cos]; field_simp [hcosβ]; ring)
  have hnum : HasDerivAt (fun φ : ℝ ↦ (s * Real.cos φ - x₁) / a) 0 0 := by
    simpa using (((Real.hasDerivAt_cos 0).const_mul s).sub_const x₁).div_const a
  have hdg : HasDerivAt (fun φ : ℝ ↦ gFactor s d a c dz φ β nx nz mz)
      (Real.tan β * ((s - x₁) / a)) 0 :=
    (((hasDerivAt_const (0 : ℝ) c_const).sub (hd_q2.mul hnum)).congr_of_eventuallyEq
      (Eventually.of_forall fun φ ↦ by
        simp only [Pi.sub_apply, Pi.mul_apply, c_const, x₁, gFactor_def])).congr_deriv
      (by simp [Real.cos_zero])
  have hcube : HasDerivAt (fun φ ↦ (max (gFactor s d a c dz φ β nx nz mz) 0) ^ 3)
      (3 * (max g₀ 0) ^ 2 * (Real.tan β * ((s - x₁) / a))) 0 := by
    have h := (hasDerivAt_max_zero_cube (gFactor s d a c dz 0 β nx nz mz)).comp 0 hdg
    exact h
  refine (hd_q1.mul hcube).congr_deriv ?_
  rw [zero_sub, Real.cos_neg, div_self hcosβ, one_mul,
    ← posSwitch_mul_cube g₀, ← posSwitch_mul_sq g₀]; ring

private lemma hasDerivAt_tri_hTerm_zero {s d a b c dz β : ℝ} {ny nz mz : ℤ}
    (hsinβ : Real.sin β ≠ 0) :
    let h₀ := hFactor s d a b c dz 0 β ny nz mz
    HasDerivAt (fun φ ↦ Real.tan φ * (Real.sin (φ - β) / Real.cos β) *
        (max (hFactor s d a b c dz φ β ny nz mz) 0) ^ 3)
      (-(posSwitch h₀ * Real.tan β * h₀ ^ 3)) 0 := by
  intro h₀
  let k : ℝ → ℝ := fun φ ↦
    (Real.sin (φ - β) / Real.cos β) * (max (hFactor s d a b c dz φ β ny nz mz) 0) ^ 3
  have hsin0 : Real.sin (0 - β) ≠ 0 := by simpa [zero_sub, Real.sin_neg] using hsinβ
  have hcont_h : ContinuousAt (fun φ : ℝ ↦ hFactor s d a b c dz φ β ny nz mz) 0 := by
    rw [show (fun φ : ℝ ↦ hFactor s d a b c dz φ β ny nz mz) = fun φ ↦
        (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz) -
          (Real.cos β / Real.sin (φ - β)) * ((s * Real.sin φ - (ny : ℝ) * b) / a) from
      funext fun φ ↦ hFactor_def s d a b c dz φ β ny nz mz]
    have h1 : ContinuousAt (fun φ : ℝ ↦ Real.cos β / Real.sin (φ - β)) 0 :=
      continuousAt_const.div
        (Real.continuous_sin.comp (continuous_id.sub continuous_const)).continuousAt hsin0
    have h2 : ContinuousAt (fun φ : ℝ ↦ (s * Real.sin φ - (ny : ℝ) * b) / a) 0 := by fun_prop
    exact continuousAt_const.sub (h1.mul h2)
  have hcont_k : ContinuousAt k 0 :=
    ((Real.continuous_sin.comp (continuous_id.sub continuous_const)).continuousAt.div_const _).mul
      ((hcont_h.max continuousAt_const).pow 3)
  have hk0 : k 0 = -(posSwitch h₀ * Real.tan β * h₀ ^ 3) := by
    dsimp [k]; rw [zero_sub, Real.sin_neg, ← posSwitch_mul_cube h₀, Real.tan_eq_sin_div_cos]; ring
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hdtan : HasDerivAt Real.tan 1 0 :=
    (((Real.hasDerivAt_sin 0).div (Real.hasDerivAt_cos 0) (by simp)).congr_deriv
      (by simp [Real.cos_zero, Real.sin_zero])).congr_of_eventuallyEq
      (Eventually.of_forall fun φ ↦ Real.tan_eq_sin_div_cos φ)
  have htan : Tendsto (fun φ : ℝ ↦ φ⁻¹ * Real.tan φ) (𝓝[≠] 0) (𝓝 1) := by
    simpa [smul_eq_mul, zero_add, Real.tan_zero, sub_zero] using hdtan.tendsto_slope_zero
  have hprod : Tendsto (fun φ : ℝ ↦ (φ⁻¹ * Real.tan φ) * k φ) (𝓝[≠] 0) (𝓝 (1 * k 0)) :=
    htan.mul (hcont_k.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ)))
  rw [one_mul, hk0] at hprod
  refine hprod.congr' (by
    filter_upwards [self_mem_nhdsWithin] with φ _
    dsimp [k]; simp only [zero_add, Real.tan_zero, zero_mul, sub_zero]; ring)

private lemma hasDerivAt_tri_ggTerm_zero {s d a b c dz β : ℝ} {nx ny nz mz : ℤ}
    (hcosβ : Real.cos β ≠ 0) :
    let g₀ := gFactor s d a c dz 0 β nx nz mz
    HasDerivAt (fun φ ↦ (1 / Real.cos φ) *
        (max (gVertexFactor s d a b c dz φ nx ny nz mz) 0) ^ 3)
      (3 * posSwitch g₀ * g₀ ^ 2 * ((ny : ℝ) * b / a)) 0 := by
  intro g₀
  set c_const := (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz)
  set x₁ := ((nx : ℝ) + 1) * a; set y₀ := (ny : ℝ) * b
  have hd_inv : HasDerivAt (fun φ : ℝ ↦ 1 / Real.cos φ) 0 0 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div (Real.hasDerivAt_cos 0) (by simp)).congr_deriv
      (by simp)
  have hd_num : HasDerivAt (fun φ : ℝ ↦ (s - x₁ * Real.cos φ - y₀ * Real.sin φ) / a)
      (-(y₀ / a)) 0 := by
    have h1 := (((hasDerivAt_const (0 : ℝ) s).sub ((Real.hasDerivAt_cos 0).const_mul x₁)).sub
      ((Real.hasDerivAt_sin 0).const_mul y₀)).div_const a
    refine h1.congr_deriv ?_; simp [Real.sin_zero, Real.cos_zero]; ring
  have hd_gg : HasDerivAt (fun φ : ℝ ↦ gVertexFactor s d a b c dz φ nx ny nz mz) (y₀ / a) 0 := by
    refine ((hasDerivAt_const (0 : ℝ) c_const).sub hd_num).congr_of_eventuallyEq
      (Eventually.of_forall fun φ ↦ (gVertexFactor_def s d a b c dz φ nx ny nz mz).symm)
      |>.congr_deriv (by ring)
  have hgg0 : gVertexFactor s d a b c dz 0 nx ny nz mz = g₀ :=
    gVertexFactor_zero_phi_eq_gFactor hcosβ
  have hcube : HasDerivAt (fun φ ↦ (max (gVertexFactor s d a b c dz φ nx ny nz mz) 0) ^ 3)
      (3 * (max g₀ 0) ^ 2 * (y₀ / a)) 0 := by
    have h := (hasDerivAt_max_zero_cube (gVertexFactor s d a b c dz 0 nx ny nz mz)).comp 0 hd_gg
    rw [hgg0] at h; exact h
  refine (hd_inv.mul hcube).congr_deriv ?_
  rw [Real.cos_zero, div_one, zero_mul, zero_add, one_mul, ← posSwitch_mul_sq g₀]; ring

/-- **Singularity limit theorem (`φ → 0`)**: as `φ → 0` through nonzero gantry angles `φ ≠ 0`,
`volRelTriangle3D` converges to `volRelTriangle3DPhiZero`, unconditionally across all 8 sign
cases (including boundary zeros `g₀ = 0` or `h₀ = 0`). -/
theorem tendsto_volRelTriangle3D_zero {s d a b c dz β : ℝ} {nx ny nz mz : ℤ}
    (hcosβ : Real.cos β ≠ 0) (hsinβ : Real.sin β ≠ 0) :
    Tendsto (fun φ ↦ volRelTriangle3D s d a b c dz φ β nx ny nz mz) (𝓝[≠] (0 : ℝ))
      (𝓝 (volRelTriangle3DPhiZero s d a b c dz β nx ny nz mz)) := by
  set g₀ := gFactor s d a c dz 0 β nx nz mz
  set h₀ := hFactor s d a b c dz 0 β ny nz mz
  let F : ℝ → ℝ := fun φ ↦
    (Real.cos (φ - β) / Real.cos β) * (max (gFactor s d a c dz φ β nx nz mz) 0) ^ 3 +
      Real.tan φ * (Real.sin (φ - β) / Real.cos β) *
        (max (hFactor s d a b c dz φ β ny nz mz) 0) ^ 3 -
      (1 / Real.cos φ) * (max (gVertexFactor s d a b c dz φ nx ny nz mz) 0) ^ 3
  let L : ℝ := posSwitch g₀ * g₀ ^ 2 *
      (Real.tan β * g₀ + 3 * (Real.tan β * ((s - ((nx : ℝ) + 1) * a) / a) - (ny : ℝ) * b / a)) -
    posSwitch h₀ * Real.tan β * h₀ ^ 3
  have hF0 : F 0 = 0 := by
    simp only [F, zero_sub, Real.cos_neg, div_self hcosβ, one_mul, Real.tan_zero, zero_mul,
      add_zero, Real.cos_zero, div_one, gVertexFactor_zero_phi_eq_gFactor hcosβ, sub_self]
  have hdF : HasDerivAt F L 0 := by
    have h1 := (hasDerivAt_tri_gTerm_zero (s := s) (d := d) (a := a) (c := c) (dz := dz)
      (β := β) (nx := nx) (nz := nz) (mz := mz) hcosβ).add
      (hasDerivAt_tri_hTerm_zero (s := s) (d := d) (a := a) (b := b) (c := c) (dz := dz)
        (β := β) (ny := ny) (nz := nz) (mz := mz) hsinβ)
    have h2 := h1.sub (hasDerivAt_tri_ggTerm_zero (s := s) (d := d) (a := a) (b := b) (c := c)
      (dz := dz) (β := β) (nx := nx) (ny := ny) (nz := nz) (mz := mz) hcosβ)
    exact h2.congr_deriv (by dsimp [L, g₀, h₀]; ring)
  have hslopeF : Tendsto (fun φ : ℝ ↦ φ⁻¹ * F φ) (𝓝[≠] 0) (𝓝 L) := by
    simpa [smul_eq_mul, zero_add, hF0, sub_zero] using hdF.tendsto_slope_zero
  have hslopeSin : Tendsto (fun φ : ℝ ↦ φ⁻¹ * Real.sin φ) (𝓝[≠] 0) (𝓝 1) := by
    simpa [smul_eq_mul, zero_add, Real.sin_zero, Real.cos_zero, sub_zero] using
      (Real.hasDerivAt_sin 0).tendsto_slope_zero
  have hdiv : Tendsto (fun φ : ℝ ↦ F φ / Real.sin φ) (𝓝[≠] 0) (𝓝 L) := by
    have hq := hslopeF.div hslopeSin one_ne_zero; rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with φ hφ
    exact mul_div_mul_left (F φ) (Real.sin φ) (inv_ne_zero hφ)
  have hmul :=
    ((hdiv.const_mul (tanAlpha s d dz mz)).abs).const_mul ((1 / 6 : ℝ) * (a ^ 2 / (b * c)))
  rw [show (1 / 6 : ℝ) * (a ^ 2 / (b * c)) * |tanAlpha s d dz mz * L| =
      volRelTriangle3DPhiZero s d a b c dz β nx ny nz mz by
    rw [volRelTriangle3DPhiZero_def]] at hmul
  refine hmul.congr fun φ ↦ ?_
  rw [volRelTriangle3D_def, volRelTriangle3DCoeff_def]
  set g := gFactor s d a c dz φ β nx nz mz
  set h := hFactor s d a b c dz φ β ny nz mz
  set gg := gVertexFactor s d a b c dz φ nx ny nz mz
  rw [show posSwitch g * (Real.cos (φ - β) / Real.cos β) * g ^ 3 =
      (Real.cos (φ - β) / Real.cos β) * (posSwitch g * g ^ 3) by ring,
    show posSwitch h * Real.tan φ * (Real.sin (φ - β) / Real.cos β) * h ^ 3 =
      Real.tan φ * (Real.sin (φ - β) / Real.cos β) * (posSwitch h * h ^ 3) by ring,
    show posSwitch gg * (1 / Real.cos φ) * gg ^ 3 =
      (1 / Real.cos φ) * (posSwitch gg * gg ^ 3) by ring]
  simp only [posSwitch_mul_cube]; dsimp [F, g, h, gg]; ring_nf

/-- Equivalence between `volRelTriangle3DPhiZero` and the printed vertex-angle form at `φ = 0`
whenever `ny * b ≠ 0` and `0 < s - nx * a`, `0 < s - (nx + 1) * a`. -/
theorem volRelTriangle3DPhiZero_eq_vertexAngle {s d a b c dz β : ℝ} {nx ny nz mz : ℤ}
    (ha : a ≠ 0) (hnyb : (ny : ℝ) * b ≠ 0) (hcosβ : Real.cos β ≠ 0)
    (hpos₁ : 0 < s - (nx : ℝ) * a) (hpos₂ : 0 < s - ((nx : ℝ) + 1) * a) :
    let g₀ := gFactor s d a c dz 0 β nx nz mz
    let h₀ := hFactor s d a b c dz 0 β ny nz mz
    let γ₁ := vertexAngle s a b 0 nx ny 0
    let γ₂ := vertexAngle s a b 0 nx ny 1
    volRelTriangle3DPhiZero s d a b c dz β nx ny nz mz =
      (1 / 6 : ℝ) * (a ^ 2 / (b * c)) * |tanAlpha s d dz mz *
        (posSwitch g₀ * g₀ ^ 2 *
            (Real.tan β * g₀ -
              3 * (Real.sin γ₁ * Real.sin (β - γ₂)) /
                (Real.sin (γ₁ - γ₂) * Real.cos β)) -
          posSwitch h₀ * Real.tan β * h₀ ^ 3)| := by
  intro g₀ h₀ γ₁ γ₂
  have hcos₁ : Real.cos γ₁ ≠ 0 := (cos_vertexAngle_pos s a b 0 nx ny 0).ne'
  have hcos₂ : Real.cos γ₂ ≠ 0 := (cos_vertexAngle_pos s a b 0 nx ny 1).ne'
  have ht1 : Real.tan γ₁ = (ny : ℝ) * b / (s - (nx : ℝ) * a) := by
    dsimp [γ₁]; rw [tan_vertexAngle_zero]; simp [Real.cos_zero, Real.sin_zero]
  have ht2 : Real.tan γ₂ = (ny : ℝ) * b / (s - ((nx : ℝ) + 1) * a) := by
    dsimp [γ₂]; rw [tan_vertexAngle_one]; simp [Real.cos_zero, Real.sin_zero]
  have hs1 : Real.sin γ₁ = Real.tan γ₁ * Real.cos γ₁ := by
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos₁]
  have hs2 : Real.sin γ₂ = Real.tan γ₂ * Real.cos γ₂ := by
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos₂]
  have hsβ : Real.sin β = Real.tan β * Real.cos β := by
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcosβ]
  have hkey : -(Real.sin γ₁ * Real.sin (β - γ₂)) / (Real.sin (γ₁ - γ₂) * Real.cos β) =
      Real.tan β * ((s - ((nx : ℝ) + 1) * a) / a) - (ny : ℝ) * b / a := by
    set d₁ := s - (nx : ℝ) * a; set d₂ := s - ((nx : ℝ) + 1) * a
    have hd₁ : d₁ ≠ 0 := hpos₁.ne'; have hd₂ : d₂ ≠ 0 := hpos₂.ne'
    have hd12 : d₁ - d₂ = a := by dsimp [d₁, d₂]; ring
    have hnum : Real.sin γ₁ * Real.sin (β - γ₂) =
        Real.cos γ₁ * Real.cos γ₂ * Real.cos β * (Real.tan γ₁ * (Real.tan β - Real.tan γ₂)) := by
      rw [Real.sin_sub, hs1, hs2, hsβ]; ring
    have hden : Real.sin (γ₁ - γ₂) * Real.cos β =
        Real.cos γ₁ * Real.cos γ₂ * Real.cos β * (Real.tan γ₁ - Real.tan γ₂) := by
      rw [Real.sin_sub, hs1, hs2]; ring
    have htdiff : Real.tan γ₁ - Real.tan γ₂ = -(a * ((ny : ℝ) * b)) / (d₁ * d₂) := by
      rw [ht1, ht2]; field_simp [hd₁, hd₂]; linear_combination -(ny : ℝ) * b * hd12
    rw [hnum, hden, neg_div,
      mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero hcos₁ hcos₂) hcosβ), htdiff, ht1, ht2]
    change -((ny : ℝ) * b / d₁ * (Real.tan β - (ny : ℝ) * b / d₂) /
        (-(a * ((ny : ℝ) * b)) / (d₁ * d₂))) = Real.tan β * (d₂ / a) - (ny : ℝ) * b / a
    have hny : (ny : ℝ) ≠ 0 := left_ne_zero_of_mul hnyb
    have hb : b ≠ 0 := right_ne_zero_of_mul hnyb
    field_simp [ha, hny, hb, hd₁, hd₂]
  rw [volRelTriangle3DPhiZero_def]; dsimp only
  congr 2; congr 1; congr 1; congr 1; congr 1
  linear_combination -3 * hkey

end SingularityLimit

/-! ### Erratum 4 counterexample and concrete orthorhombic non-vacuity witness -/

section WitnessAndErratum

/-- **Verified Appendix A.3 erratum counterexample (missing `1 / 6` factor)**: on a non-degenerate
orthorhombic voxel (`a = 2, b = 3, c = 5`, `mz = 2`) satisfying all standing cone-beam hypotheses
and sub-voxel containment (`triSubvoxelUpper = voxel3D ∩ ... ⊆ voxel3D`), all three height factors
are strictly positive so `choppedPrismVol = volume.real (triSubvoxelUpper ...) > 0`, whereas
`choppedPrismVolPrinted` equals `6 * choppedPrismVol ≠ choppedPrismVol`. -/
theorem errata_choppedPrism_missing_sixth_counterexample :
    ∃ (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ),
      0 < s ∧ 0 < d ∧ 0 < dz ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      0 < tanAlpha s d dz mz ∧
      β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      VoxelInSourceHalfPlane s a b φ nx ny ∧
      triSubvoxelUpper s d a b c dz φ β nx ny nz mz =
        voxel3D a b c nx ny nz ∩
          {p | p 1 ≤ rayY s φ β (p 0) ∧ planeZ s d dz φ mz (p 0) (p 1) ≤ p 2} ∧
      triSubvoxelUpper s d a b c dz φ β nx ny nz mz ⊆ voxel3D a b c nx ny nz ∧
      0 < gFactor s d a c dz φ β nx nz mz ∧
      0 < hFactor s d a b c dz φ β ny nz mz ∧
      0 < gVertexFactor s d a b c dz φ nx ny nz mz ∧
      0 < choppedPrismVol s d a b c dz φ β nx ny nz mz ∧
      choppedPrismVol s d a b c dz φ β nx ny nz mz =
        volume.real (triSubvoxelUpper s d a b c dz φ β nx ny nz mz) ∧
      choppedPrismVolPrinted s d a b c dz φ β nx ny nz mz =
        6 * choppedPrismVol s d a b c dz φ β nx ny nz mz ∧
      choppedPrismVolPrinted s d a b c dz φ β nx ny nz mz ≠
        choppedPrismVol s d a b c dz φ β nx ny nz mz := by
  refine ⟨10, 5, 2, 3, 5, 3, Real.pi / 4, 0, 0, 0, 0, 2, ?_⟩
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have htan2 : tanAlpha 10 5 3 2 = 2 / 5 := by rw [tanAlpha_def]; norm_num
  have hβ_mem : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hvox : VoxelInSourceHalfPlane 10 2 3 (Real.pi / 4) 0 0 := by
    rw [voxelInSourceHalfPlane_def]
    intro j
    fin_cases j <;>
      simp [sourceHalfPlane_def, Real.sin_pi_div_four, Real.cos_pi_div_four] <;> linarith
  have hrayY_all : ∀ x : ℝ, rayY 10 (Real.pi / 4) 0 x = x := fun x ↦ by
    rw [rayY_def, sub_zero, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]; ring
  have hrayX : rayX 10 (Real.pi / 4) 0 ((0 : ℤ) * (3 : ℝ)) = 0 := by
    rw [rayX_def, sub_zero, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four]
    simp
  have hrayY : rayY 10 (Real.pi / 4) 0 (((0 : ℤ) + 1) * (2 : ℝ)) = 2 := by
    rw [hrayY_all]; norm_num
  have hg : gFactor 10 5 2 5 3 (Real.pi / 4) 0 0 0 2 = 5 / 4 + Real.sqrt 2 := by
    rw [gFactor_def, htan2, sub_zero, Real.cos_zero, Real.cos_pi_div_four]
    push_cast; field_simp [hsq2_pos.ne']; nlinarith
  have hh : hFactor 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 2 = 5 / 4 := by
    rw [hFactor_def, htan2, sub_zero, Real.cos_zero, Real.sin_pi_div_four]
    push_cast; field_simp [hsq2_pos.ne']; ring
  have hgg : gVertexFactor 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 2 = 5 / 4 + Real.sqrt 2 / 2 := by
    rw [gVertexFactor_def, htan2, Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; ring
  have hg_pos : 0 < gFactor 10 5 2 5 3 (Real.pi / 4) 0 0 0 2 := by rw [hg]; linarith
  have hh_pos : 0 < hFactor 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 2 := by rw [hh]; norm_num
  have hgg_pos : 0 < gVertexFactor 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 2 := by rw [hgg]; linarith
  have hsin : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hcosφβ : Real.cos (Real.pi / 4 - 0) ≠ 0 := by rw [sub_zero]; exact hcos
  have hsinφβ : Real.sin (Real.pi / 4 - 0) ≠ 0 := by rw [sub_zero]; exact hsin
  have hinter : triSubvoxelUpper 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 2 =
      voxel3D 2 3 5 0 0 0 ∩
        {p | p 1 ≤ rayY 10 (Real.pi / 4) 0 (p 0) ∧
          planeZ 10 5 3 (Real.pi / 4) 2 (p 0) (p 1) ≤ p 2} :=
    triSubvoxelUpper_eq_inter_voxel3D hcosφβ hsinφβ
      (by rw [sub_zero, Real.tan_pi_div_four]; norm_num)
      (by rw [hrayX]; norm_num) (by rw [hrayY]; norm_num)
      (fun x hx y hy ↦ by
        rw [hrayX] at hx; rw [hrayY_all] at hy
        simp only [Int.cast_zero, zero_mul, zero_add, one_mul, mem_Icc] at hx hy
        rw [planeZ_def, htan2, Real.cos_pi_div_four, Real.sin_pi_div_four]
        push_cast; nlinarith)
  have hsub : triSubvoxelUpper 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 2 ⊆ voxel3D 2 3 5 0 0 0 := by
    rw [hinter]; exact Set.inter_subset_left
  have hcp_pos : 0 < choppedPrismVol 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 2 := by
    have hq1 := top_sub_planeZ_rayY_nx_succ (s := 10) (d := 5) (a := 2) (c := 5) (dz := 3)
      (φ := Real.pi / 4) (β := 0) (nx := 0) (nz := 0) (mz := 2) (by norm_num)
      (by rw [htan2]; norm_num) hcosφβ
    have hp := top_sub_planeZ_vertex12 (s := 10) (d := 5) (a := 2) (b := 3) (c := 5) (dz := 3)
      (φ := Real.pi / 4) (nx := 0) (ny := 0) (nz := 0) (mz := 2) (by norm_num)
      (by rw [htan2]; norm_num)
    have hq2 := top_sub_planeZ_rayX_ny (s := 10) (d := 5) (a := 2) (b := 3) (c := 5) (dz := 3)
      (φ := Real.pi / 4) (β := 0) (ny := 0) (nz := 0) (mz := 2) (by norm_num)
      (by rw [htan2]; norm_num) hsinφβ
    rw [choppedPrismVol_def]; dsimp only
    rw [hq1, hp, hq2, hrayX, hrayY, hg, hh, hgg, htan2]
    push_cast
    have hprod : 0 < (2 - 0 * 3) * ((0 + 1) * 2 - 0) *
        (2 * (2 / 5) * (5 / 4 + Real.sqrt 2) + 2 * (2 / 5) * (5 / 4 + Real.sqrt 2 / 2) +
          2 * (2 / 5) * (5 / 4)) := by positivity
    rw [abs_of_pos hprod]; linarith
  have hvol_eq : choppedPrismVol 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 2 =
      volume.real (triSubvoxelUpper 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 2) :=
    choppedPrismVol_eq_volume_real (by norm_num) (by norm_num) (by norm_num)
      (by rw [htan2]; norm_num) hsin hcos (by simp) hcosφβ hsinφβ
      (by rw [hrayX]; norm_num) (by rw [hrayY]; norm_num) hg_pos hh_pos hgg_pos
  have hprinted : choppedPrismVolPrinted 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 2 =
      6 * choppedPrismVol 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 2 := by
    rw [choppedPrismVol_eq (by norm_num) (by rw [htan2]; norm_num) hsin hcos (by simp)
      hcosφβ hsinφβ, choppedPrismVolPrinted_def]; ring
  exact ⟨by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [htan2]; norm_num, hβ_mem, hvox, hinter, hsub,
    hg_pos, hh_pos, hgg_pos, hcp_pos, hvol_eq, hprinted, by linarith⟩

/-- Concrete non-degenerate orthorhombic (`a = 2, b = 3, c = 5`, pairwise distinct) witness
jointly satisfying all standing cone-beam hypotheses, `triSubvoxelUpper ⊆ voxel3D`, mixed
height-factor signs `(g > 0, h < 0, g_g < 0)`, strict positivity of both `triSubvoxelUpper` and
`triSubvoxelSlab` 3D Lebesgue volumes, `volume_real_triSubvoxelUpper_div`, and
`volume_real_triSubvoxelSlab_div` between detector rows `mz = 2` and `mz = 3`. -/
theorem orthorhombic_triangle3D_witness :
    ∃ (s d a b c dz φ β : ℝ) (nx ny nz mz : ℤ),
      0 < s ∧ 0 < d ∧ 0 < dz ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      0 < tanAlpha s d dz (mz - 1) ∧ 0 < tanAlpha s d dz mz ∧
      β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      VoxelInSourceHalfPlane s a b φ nx ny ∧
      triSubvoxelUpper s d a b c dz φ β nx ny nz mz ⊆ voxel3D a b c nx ny nz ∧
      0 < gFactor s d a c dz φ β nx nz mz ∧
      hFactor s d a b c dz φ β ny nz mz < 0 ∧
      gVertexFactor s d a b c dz φ nx ny nz mz < 0 ∧
      0 < volume.real (triSubvoxelUpper s d a b c dz φ β nx ny nz mz) ∧
      0 < volume.real (triSubvoxelSlab s d a b c dz φ β nx ny nz mz) ∧
      volume.real (triSubvoxelUpper s d a b c dz φ β nx ny nz mz) / (a * b * c) =
        volRelTriangle3D s d a b c dz φ β nx ny nz mz ∧
      volume.real (triSubvoxelSlab s d a b c dz φ β nx ny nz mz) / (a * b * c) =
        volResTriangle3D s d a b c dz φ β nx ny nz mz := by
  refine ⟨10, 5, 2, 3, 5, 3, Real.pi / 4, 0, 0, 0, 0, 3, ?_⟩
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hβ_mem : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hvox : VoxelInSourceHalfPlane 10 2 3 (Real.pi / 4) 0 0 := by
    rw [voxelInSourceHalfPlane_def]
    intro j
    fin_cases j <;>
      simp [sourceHalfPlane_def, Real.sin_pi_div_four, Real.cos_pi_div_four] <;> linarith
  have hrayY : ∀ x : ℝ, rayY 10 (Real.pi / 4) 0 x = x := fun x ↦ by
    rw [rayY_def, sub_zero, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]; ring
  have hrayX : rayX 10 (Real.pi / 4) 0 ((0 : ℤ) * (3 : ℝ)) = 0 := by
    rw [rayX_def, sub_zero, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four]
    simp
  have htan3 : tanAlpha 10 5 3 3 = 3 / 5 := by rw [tanAlpha_def]; norm_num
  have htan2 : tanAlpha 10 5 3 (3 - 1) = 2 / 5 := by rw [tanAlpha_def]; norm_num
  have hsin : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hcosφβ : Real.cos (Real.pi / 4 - 0) ≠ 0 := by rw [sub_zero]; exact hcos
  have hsinφβ : Real.sin (Real.pi / 4 - 0) ≠ 0 := by rw [sub_zero]; exact hsin
  have hproj_pos : ∀ x ∈ Icc (rayX 10 (Real.pi / 4) 0 ((0 : ℤ) * (3 : ℝ)))
      (((0 : ℤ) + 1) * (2 : ℝ)),
      ∀ y ∈ Icc ((0 : ℤ) * (3 : ℝ)) (rayY 10 (Real.pi / 4) 0 x),
        0 ≤ 10 - x * Real.cos (Real.pi / 4) - y * Real.sin (Real.pi / 4) := fun x hx y hy ↦ by
    rw [hrayX] at hx; rw [hrayY] at hy
    simp only [Int.cast_zero, zero_mul, zero_add, one_mul, mem_Icc] at hx hy
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]; nlinarith
  have hsub : triSubvoxelUpper 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 3 ⊆ voxel3D 2 3 5 0 0 0 := by
    rw [triSubvoxelUpper_eq_inter_voxel3D hcosφβ hsinφβ
      (by rw [sub_zero, Real.tan_pi_div_four]; norm_num)
      (by rw [hrayX]; norm_num) (by rw [hrayY]; norm_num)
      (fun x hx y hy ↦ by
        rw [planeZ_def, htan3]; push_cast; linarith [hproj_pos x hx y hy])]
    exact Set.inter_subset_left
  have hg_eq : gFactor 10 5 2 5 3 (Real.pi / 4) 0 0 0 3 = Real.sqrt 2 - 5 / 6 := by
    rw [gFactor_def, htan3, sub_zero, Real.cos_zero, Real.cos_pi_div_four]
    push_cast; field_simp [hsq2_pos.ne']; nlinarith
  have hg : 0 < gFactor 10 5 2 5 3 (Real.pi / 4) 0 0 0 3 := by rw [hg_eq]; linarith
  have hh : hFactor 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 3 < 0 := by
    rw [hFactor_def, htan3, sub_zero, Real.cos_zero, Real.sin_pi_div_four]
    push_cast
    have hval : (5 / 2 : ℝ) * ((0 + 1) / (3 / 5)) -
        1 / (Real.sqrt 2 / 2) * ((10 * (Real.sqrt 2 / 2) - 0 * 3) / 2) = -5 / 6 := by
      field_simp [hsq2_pos.ne']; ring
    linarith
  have hgg : gVertexFactor 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 3 < 0 := by
    rw [gVertexFactor_def, htan3, Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; linarith
  have hx_le : rayX 10 (Real.pi / 4) 0 ((0 : ℤ) * (3 : ℝ)) ≤ (((0 : ℤ) : ℝ) + 1) * 2 := by
    rw [hrayX]; norm_num
  have hy_le : ((0 : ℤ) : ℝ) * 3 ≤ rayY 10 (Real.pi / 4) 0 ((((0 : ℤ) : ℝ) + 1) * 2) := by
    rw [hrayY]; norm_num
  have hvol_upper :
      volume.real (triSubvoxelUpper 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 3) / (2 * 3 * 5) =
        volRelTriangle3D 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 3 :=
    volume_real_triSubvoxelUpper_div (by norm_num) (by norm_num) (by norm_num)
      (by rw [htan3]; norm_num) hsin hcos (by simp) hcosφβ hsinφβ hx_le hy_le
  have hvol_slab :
      volume.real (triSubvoxelSlab 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 3) / (2 * 3 * 5) =
        volResTriangle3D 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 3 :=
    volume_real_triSubvoxelSlab_div (by norm_num) (by norm_num) (by norm_num)
      (by rw [htan2]; norm_num) (by rw [htan3]; norm_num) hsin hcos (by simp) hcosφβ hsinφβ
      hx_le hy_le (fun x hx y hy ↦ by
        rw [planeZ_def, planeZ_def, htan2, htan3]; linarith [hproj_pos x hx y hy])
  have hrel3_eq : volRelTriangle3D 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 3 =
      (2 / 75 : ℝ) * (Real.sqrt 2 - 5 / 6) ^ 3 := by
    rw [volRelTriangle3D_def, volRelTriangle3DCoeff_def,
      posSwitch_of_pos hg, posSwitch_of_nonpos hh.le, posSwitch_of_nonpos hgg.le,
      hg_eq, htan3, sub_zero, Real.cos_zero, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hinner : (3 / 5 : ℝ) / (Real.sqrt 2 / 2) *
        (1 * (Real.sqrt 2 / 2 / 1) * (Real.sqrt 2 - 5 / 6) ^ 3 +
          0 * Real.tan (Real.pi / 4) * (Real.sqrt 2 / 2 / 1) *
            hFactor 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 3 ^ 3 -
          0 * (1 / (Real.sqrt 2 / 2)) *
            gVertexFactor 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 3 ^ 3) =
        (3 / 5 : ℝ) * (Real.sqrt 2 - 5 / 6) ^ 3 := by
      field_simp [hsq2_pos.ne']; ring
    have hpos_inner : 0 < (3 / 5 : ℝ) * (Real.sqrt 2 - 5 / 6) ^ 3 := by
      have : 0 < Real.sqrt 2 - 5 / 6 := by linarith
      positivity
    rw [hinner, abs_of_pos hpos_inner]; ring
  have hrel3_pos : 0 < volRelTriangle3D 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 3 := by
    rw [hrel3_eq]; have : 0 < Real.sqrt 2 - 5 / 6 := by linarith
    positivity
  have hrel3_lt : volRelTriangle3D 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 3 < 2 / 75 := by
    rw [hrel3_eq]
    have h1 : Real.sqrt 2 - 5 / 6 < 1 := by linarith
    have h0 : 0 < Real.sqrt 2 - 5 / 6 := by linarith
    have hcub : (Real.sqrt 2 - 5 / 6) ^ 3 < 1 := by nlinarith [sq_nonneg (Real.sqrt 2 - 5 / 6)]
    linarith
  have hg2 : gFactor 10 5 2 5 3 (Real.pi / 4) 0 0 0 (3 - 1) = 5 / 4 + Real.sqrt 2 := by
    rw [gFactor_def, htan2, sub_zero, Real.cos_zero, Real.cos_pi_div_four]
    push_cast; field_simp [hsq2_pos.ne']; nlinarith
  have hh2 : hFactor 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 (3 - 1) = 5 / 4 := by
    rw [hFactor_def, htan2, sub_zero, Real.cos_zero, Real.sin_pi_div_four]
    push_cast; field_simp [hsq2_pos.ne']; ring
  have hgg2 : gVertexFactor 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 (3 - 1) = 5 / 4 + Real.sqrt 2 / 2 := by
    rw [gVertexFactor_def, htan2, Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; ring
  have hrel2_eq : volRelTriangle3D 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 (3 - 1) =
      (4 / 75 : ℝ) * (5 / 4 + Real.sqrt 2 / 2) := by
    rw [volRelTriangle3D_def, volRelTriangle3DCoeff_def,
      posSwitch_of_pos (by rw [hg2]; linarith :
        0 < gFactor 10 5 2 5 3 (Real.pi / 4) 0 0 0 (3 - 1)),
      posSwitch_of_pos (by rw [hh2]; norm_num :
        0 < hFactor 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 (3 - 1)),
      posSwitch_of_pos (by rw [hgg2]; linarith :
        0 < gVertexFactor 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 (3 - 1)),
      hg2, hh2, hgg2, htan2, sub_zero, Real.cos_zero, Real.sin_pi_div_four,
      Real.cos_pi_div_four, Real.tan_pi_div_four]
    have hinner : (2 / 5 : ℝ) / (Real.sqrt 2 / 2) *
        (1 * (Real.sqrt 2 / 2 / 1) * (5 / 4 + Real.sqrt 2) ^ 3 +
          1 * 1 * (Real.sqrt 2 / 2 / 1) * (5 / 4) ^ 3 -
          1 * (1 / (Real.sqrt 2 / 2)) * (5 / 4 + Real.sqrt 2 / 2) ^ 3) =
        (6 / 5 : ℝ) * (5 / 4 + Real.sqrt 2 / 2) := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := by nlinarith
      have hsq3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by nlinarith [pow_succ (Real.sqrt 2) 2]
      field_simp [hsq2_pos.ne']
      nlinarith
    rw [hinner, abs_of_pos (by linarith)]; ring
  have hvol_upper_pos :
      0 < volume.real (triSubvoxelUpper 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 3) := by
    have hdiv :
        0 < volume.real (triSubvoxelUpper 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 3) / (2 * 3 * 5) :=
      hvol_upper.symm ▸ hrel3_pos
    linarith
  have hvol_slab_pos :
      0 < volume.real (triSubvoxelSlab 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 3) := by
    have hres_pos : 0 < volResTriangle3D 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 3 := by
      rw [volResTriangle3D_def, hrel2_eq]; linarith
    have hdiv :
        0 < volume.real (triSubvoxelSlab 10 5 2 3 5 3 (Real.pi / 4) 0 0 0 0 3) / (2 * 3 * 5) :=
      hvol_slab.symm ▸ hres_pos
    linarith
  exact ⟨by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [htan2]; norm_num, by rw [htan3]; norm_num, hβ_mem, hvox,
    hsub, hg, hh, hgg, hvol_upper_pos, hvol_slab_pos, hvol_upper, hvol_slab⟩

end WitnessAndErratum

end Papers.arxiv_2511_12235
