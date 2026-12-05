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

public import Papers.arxiv_2511_12235.RayGeometry
public import Papers.arxiv_2511_12235.AreaFactors2D
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Three-Dimensional Top-View Trapezoid Sub-Voxel Volumes

Exact 3D sub-voxel geometry and Lebesgue volumes for cone-beam CT when two detector rays cut an
orthorhombic voxel `[nx * a, (nx + 1) * a] × [ny * b, (ny + 1) * b] × [nz * c, (nz + 1) * c]`
in a top-view trapezoid.

## Main declarations

- **Shared primitives & FTC/Fubini API**: `tanAlpha`, `planeZ`, `rayY`, `gFactor`, `fFactor`,
  `gFactor_sub_fFactor`, `gFactor_eq_vertexAngle`, `fFactor_eq_vertexAngle`, `posSwitch`,
  `integral_max_affine_zero`, `integral_max_affine_zero_sq`, `measurableSet_region3D`,
  `volume_real_region3D`.
- **3D `m_z` bounds & tetrahedron geometry**: `mz_eq_of_trajectoryPoint3D`, `detectorRowRelBounds`,
  `detectorRowRelBounds_frontEdge`, `planeTopY`, `pyramidP`, `pyramidQ`, `pyramidV`,
  `tetrahedron_vol_eq_gFactor`, `tetrahedron_vol_eq_fFactor`, `tetrahedronTop3D`,
  `volume_real_tetrahedronTop3D`.
- **Prismatoid, unified 16-case volume, Fig. 4 & `φ → 0` limit**: `prismatoidEdgeVol`,
  `prismatoid_vol_eq`, `diffTetrahedra_vol_eq`, `volRelTrapezoid3DCoeff`, `volRelTrapezoid3D`,
  `volRelTrapezoid3DLower`, `trapRegion3D`, `trapSubvoxelUpper`, `trapSubvoxelLower`,
  `volume_real_trapSubvoxelUpper_div`, `volume_real_trapSubvoxelLower_div_of_pos`,
  `volume_real_trapSubvoxelLower_div_of_neg`, `volResTrapezoid3D`, `trapSubvoxelSlab`,
  `volume_real_trapSubvoxelSlab_div`, `trapPrism3D`, `fig4_vertical_decomposition`,
  `fig4_vertical_decomposition_rel`, `volRelTrapezoid3DPhiZero`, `tendsto_volRelTrapezoid3D_zero`,
  `orthorhombic_trapezoid3D_witness`.

## Source correspondence

Formalizes Section III.C (`The Three-dimensional Case`, `Top-view trapezoid`) and Appendix A.2
(`Prismatoid`) of
`arXiv:2511.12235v1` under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2511_12235

open MeasureTheory Set Filter
open scoped ENNReal Real Topology

/-! ### Shared 3D plane, ray, factor definitions, and uniform calculus helpers -/

/-- Elevation slope `tan α_{mz} = (mz * dz) / (s + d)` for detector row `mz`. -/
def tanAlpha (s d dz : ℝ) (mz : ℤ) : ℝ := (mz : ℝ) * dz / (s + d)
theorem tanAlpha_def (s d dz : ℝ) (mz : ℤ) :
    tanAlpha s d dz mz = (mz : ℝ) * dz / (s + d) := by rfl

/-- Negating the detector row `mz` negates `tanAlpha`. -/
@[simp, grind =] theorem tanAlpha_neg (s d dz : ℝ) (mz : ℤ) :
    tanAlpha s d dz (-mz) = -tanAlpha s d dz mz := by
  simp only [tanAlpha_def, Int.cast_neg, neg_mul, neg_div]

/-- `tanAlpha s d dz mz` is strictly positive when `0 < s + d`, `0 < dz`, and `0 < mz`. -/
theorem tanAlpha_pos {s d dz : ℝ} {mz : ℤ} (hsd : 0 < s + d) (hdz : 0 < dz) (hmz : 0 < mz) :
    0 < tanAlpha s d dz mz := by
  rw [tanAlpha_def]; exact div_pos (mul_pos (Int.cast_pos.mpr hmz) hdz) hsd

/-- Slanted detector-row plane height `z(x, y) = tan α_{mz} * (s - x cos φ - y sin φ)`. -/
def planeZ (s d dz φ : ℝ) (mz : ℤ) (x y : ℝ) : ℝ :=
  tanAlpha s d dz mz * (s - x * Real.cos φ - y * Real.sin φ)
theorem planeZ_def (s d dz φ : ℝ) (mz : ℤ) (x y : ℝ) :
    planeZ s d dz φ mz x y = tanAlpha s d dz mz * (s - x * Real.cos φ - y * Real.sin φ) := by rfl

/-- Negating the detector row `mz` negates `planeZ`. -/
@[simp, grind =] theorem planeZ_neg_mz (s d dz φ : ℝ) (mz : ℤ) (x y : ℝ) :
    planeZ s d dz φ (-mz) x y = -planeZ s d dz φ mz x y := by
  simp only [planeZ_def, tanAlpha_neg, neg_mul]

/-- Every 3D trajectory point lies on the `β`-independent slanted plane `z = planeZ x y`. -/
theorem trajectoryPoint3D_apply_two_eq_planeZ {s d dz φ β : ℝ} {mz : ℤ} {lam : ℝ}
    (hsd : s + d ≠ 0) (hcosβ : Real.cos β ≠ 0) :
    trajectoryPoint3D s d dz φ β mz lam 2 =
      planeZ s d dz φ mz (trajectoryPoint3D s d dz φ β mz lam 0)
        (trajectoryPoint3D s d dz φ β mz lam 1) := by
  rw [trajectoryPoint3D_z_eq_plane hsd hcosβ, planeZ_def, tanAlpha_def, mul_comm]

/-- Every 3D trajectory point satisfies `y = rayY s φ β x` when `cos (φ - β) ≠ 0`. -/
theorem trajectoryPoint3D_apply_one_eq_rayY {s d dz φ β : ℝ} {mz : ℤ} {lam : ℝ}
    (hcosφβ : Real.cos (φ - β) ≠ 0) :
    trajectoryPoint3D s d dz φ β mz lam 1 =
      rayY s φ β (trajectoryPoint3D s d dz φ β mz lam 0) := by
  rw [rayY_def]; exact trajectoryPoint3D_y_eq_sub_tan hcosφβ

theorem continuous_rayY (s φ β : ℝ) : Continuous (rayY s φ β) := by
  rw [show rayY s φ β = fun x ↦ s * Real.sin φ - (s * Real.cos φ - x) * Real.tan (φ - β) from
    funext (rayY_def s φ β)]; fun_prop

theorem continuous_planeZ (s d dz φ : ℝ) (mz : ℤ) :
    Continuous (Function.uncurry (planeZ s d dz φ mz)) := by
  rw [show Function.uncurry (planeZ s d dz φ mz) =
      fun p : ℝ × ℝ ↦ tanAlpha s d dz mz * (s - p.1 * Real.cos φ - p.2 * Real.sin φ) by
    ext ⟨x, y⟩; exact planeZ_def s d dz φ mz x y]; fun_prop

private lemma continuous_uncurry_const (k : ℝ) :
    Continuous (Function.uncurry fun _ _ : ℝ ↦ k) := continuous_const

/-- Evaluation of the slanted plane `planeZ` along the top-view ray `y = rayY s φ β x`. -/
theorem planeZ_rayY {s d dz φ β : ℝ} {mz : ℤ} {x : ℝ} (hcosφβ : Real.cos (φ - β) ≠ 0) :
    planeZ s d dz φ mz x (rayY s φ β x) =
      tanAlpha s d dz mz * (Real.cos β / Real.cos (φ - β)) * (s * Real.cos φ - x) := by
  rw [planeZ_def, rayY_def, Real.tan_eq_sin_div_cos, mul_assoc]; congr 1
  have h1 : Real.cos φ * Real.cos (φ - β) + Real.sin φ * Real.sin (φ - β) = Real.cos β := by
    rw [← Real.cos_sub]; congr 1; ring
  have h2 : s - x * Real.cos φ - s * Real.sin φ * Real.sin φ =
      (s * Real.cos φ - x) * Real.cos φ := by linear_combination -s * Real.cos_sq_add_sin_sq φ
  field_simp [hcosφβ]; linear_combination (s * Real.cos φ - x) * h1 + Real.cos (φ - β) * h2

/-- Front-face dimensionless height factor `g_{my}` at `x = (nx + 1) * a`. -/
def gFactor (s d a c dz φ β : ℝ) (nx nz mz : ℤ) : ℝ :=
  (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz) -
    (Real.cos β / Real.cos (φ - β)) * ((s * Real.cos φ - ((nx : ℝ) + 1) * a) / a)
theorem gFactor_def (s d a c dz φ β : ℝ) (nx nz mz : ℤ) :
    gFactor s d a c dz φ β nx nz mz = (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz) -
      (Real.cos β / Real.cos (φ - β)) * ((s * Real.cos φ - ((nx : ℝ) + 1) * a) / a) := by rfl

/-- Rear-face dimensionless height factor `f_{my}` at `x = nx * a`. -/
def fFactor (s d a c dz φ β : ℝ) (nx nz mz : ℤ) : ℝ :=
  (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz) -
    (Real.cos β / Real.cos (φ - β)) * ((s * Real.cos φ - (nx : ℝ) * a) / a)
theorem fFactor_def (s d a c dz φ β : ℝ) (nx nz mz : ℤ) :
    fFactor s d a c dz φ β nx nz mz = (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz) -
      (Real.cos β / Real.cos (φ - β)) * ((s * Real.cos φ - (nx : ℝ) * a) / a) := by rfl

/-- Shifting `nx` by `-1` turns `gFactor` into `fFactor`. -/
theorem gFactor_sub_one_eq_fFactor (s d a c dz φ β : ℝ) (nx nz mz : ℤ) :
    gFactor s d a c dz φ β (nx - 1) nz mz = fFactor s d a c dz φ β nx nz mz := by
  simp only [gFactor_def, fFactor_def, Int.cast_sub, Int.cast_one, sub_add_cancel]

/-- Fundamental difference identity `g_{my} - f_{my} = cos β / cos (φ - β)`. -/
theorem gFactor_sub_fFactor {s d a c dz φ β : ℝ} {nx nz mz : ℤ} (ha : a ≠ 0) :
    gFactor s d a c dz φ β nx nz mz - fFactor s d a c dz φ β nx nz mz =
      Real.cos β / Real.cos (φ - β) := by
  rw [gFactor_def, fFactor_def]; field_simp [ha]; ring

/-- Vertex-angle trigonometric form of `gFactor`. -/
theorem gFactor_eq_vertexAngle {s d a b c dz φ β : ℝ} {nx ny nz mz : ℤ}
    (hpos₁ : 0 < s - ny * b * Real.sin φ - nx * a * Real.cos φ)
    (hpos₂ : 0 < s - ny * b * Real.sin φ - (nx + 1) * a * Real.cos φ)
    (ha : a ≠ 0) (hy : s * Real.sin φ - ny * b ≠ 0) :
    gFactor s d a c dz φ β nx nz mz =
      (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz) -
        (Real.cos β * Real.cos (φ - vertexAngle s a b φ nx ny 1) *
            Real.sin (φ - vertexAngle s a b φ nx ny 0)) /
          (Real.cos (φ - β) *
            Real.sin (vertexAngle s a b φ nx ny 0 - vertexAngle s a b φ nx ny 1)) := by
  rw [gFactor_def, cos_mul_sub_nx_succ_eq_vertexAngle hpos₁ hpos₂ ha hy,
    mul_div_cancel_left₀ _ ha]; ring

/-- Vertex-angle trigonometric form of `fFactor`. -/
theorem fFactor_eq_vertexAngle {s d a b c dz φ β : ℝ} {nx ny nz mz : ℤ}
    (hpos₁ : 0 < s - ny * b * Real.sin φ - nx * a * Real.cos φ)
    (hpos₂ : 0 < s - ny * b * Real.sin φ - (nx + 1) * a * Real.cos φ)
    (ha : a ≠ 0) (hy : s * Real.sin φ - ny * b ≠ 0) :
    fFactor s d a c dz φ β nx nz mz =
      (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz) -
        (Real.cos β * Real.cos (φ - vertexAngle s a b φ nx ny 0) *
            Real.sin (φ - vertexAngle s a b φ nx ny 1)) /
          (Real.cos (φ - β) *
            Real.sin (vertexAngle s a b φ nx ny 0 - vertexAngle s a b φ nx ny 1)) := by
  rw [fFactor_def, cos_mul_sub_nx_eq_vertexAngle hpos₁ hpos₂ ha hy,
    mul_div_cancel_left₀ _ ha]; ring

/-- Vertical clearance `(nz + 1) * c - planeZ` along ray `β` at `x = (nx + 1) * a`. -/
theorem top_sub_planeZ_rayY_nx_succ {s d a c dz φ β : ℝ} {nx nz mz : ℤ}
    (ha : a ≠ 0) (htan : tanAlpha s d dz mz ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0) :
    ((nz : ℝ) + 1) * c -
        planeZ s d dz φ mz (((nx : ℝ) + 1) * a) (rayY s φ β (((nx : ℝ) + 1) * a)) =
      a * tanAlpha s d dz mz * gFactor s d a c dz φ β nx nz mz := by
  rw [planeZ_rayY hcosφβ, gFactor_def]; field_simp [ha, htan]

/-- Vertical clearance `(nz + 1) * c - planeZ` along ray `β` at `x = nx * a`. -/
theorem top_sub_planeZ_rayY_nx {s d a c dz φ β : ℝ} {nx nz mz : ℤ}
    (ha : a ≠ 0) (htan : tanAlpha s d dz mz ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0) :
    ((nz : ℝ) + 1) * c - planeZ s d dz φ mz ((nx : ℝ) * a) (rayY s φ β ((nx : ℝ) * a)) =
      a * tanAlpha s d dz mz * fFactor s d a c dz φ β nx nz mz := by
  rw [planeZ_rayY hcosφβ, fFactor_def]; field_simp [ha, htan]

/-- Binary indicator `1` if `0 < x` and `0` otherwise, encoding `C_{g, my}` and `C_{f, my}`. -/
def posSwitch (x : ℝ) : ℝ := if 0 < x then 1 else 0
theorem posSwitch_def (x : ℝ) : posSwitch x = if 0 < x then 1 else 0 := by rfl

/-- `posSwitch x = 1` whenever `0 < x`. -/
@[simp] theorem posSwitch_of_pos {x : ℝ} (hx : 0 < x) : posSwitch x = 1 := by
  rw [posSwitch_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- `posSwitch x = 0` whenever `x ≤ 0`. -/
@[simp] theorem posSwitch_of_nonpos {x : ℝ} (hx : x ≤ 0) : posSwitch x = 0 := by
  rw [posSwitch_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

/-- `posSwitch x * x ^ 2 = (max x 0) ^ 2` for every real `x`. -/
@[simp, grind =] theorem posSwitch_mul_sq (x : ℝ) : posSwitch x * x ^ 2 = (max x 0) ^ 2 := by
  rw [posSwitch_def]; split_ifs with h
  · rw [one_mul, max_eq_left h.le]
  · rw [zero_mul, max_eq_right (not_lt.mp h), zero_pow two_ne_zero]

/-- `posSwitch x * x ^ 3 = (max x 0) ^ 3` for every real `x`. -/
@[simp, grind =] theorem posSwitch_mul_cube (x : ℝ) : posSwitch x * x ^ 3 = (max x 0) ^ 3 := by
  rw [posSwitch_def]; split_ifs with h
  · rw [one_mul, max_eq_left h.le]
  · rw [zero_mul, max_eq_right (not_lt.mp h), zero_pow (by norm_num)]

private lemma hasDerivAt_max_zero_pow_div (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (max u 0) ^ (n + 1) / ((n : ℝ) + 1)) ((max t 0) ^ n) t := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le, zero_pow hn]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds ht] with u hu; simp [max_eq_right (le_of_lt hu)])
  · rw [max_self, zero_pow hn, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Tendsto (fun u : ℝ ↦ (max u 0) ^ n / ((n : ℝ) + 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [zero_pow hn] using ((show Continuous fun u : ℝ ↦ (max u 0) ^ n / ((n : ℝ) + 1) by
        fun_prop).continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    refine hcont.congr' (by
      filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
      simp only [smul_eq_mul, zero_add, max_self, zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero]
      rcases le_or_gt u 0 with hle | hlt
      · simp [max_eq_right hle, zero_pow hn]
      · rw [max_eq_left hlt.le, pow_succ]; field_simp [hu, hn1])
  · rw [max_eq_left ht.le]
    have hd := ((hasDerivAt_pow (n + 1) t).div_const ((n : ℝ) + 1)).congr_deriv (by
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]; exact mul_div_cancel_left₀ _ hn1)
    exact hd.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with u hu; simp [max_eq_left (le_of_lt hu)])

/-- `HasDerivAt` for `u ↦ (max u 0) ^ 2 / 2` everywhere on `ℝ`. -/
private lemma hasDerivAt_max_zero_sq_div_two (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (max u 0) ^ 2 / 2) (max t 0) t := by
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hasDerivAt_max_zero_pow_div 1 one_ne_zero t

/-- `HasDerivAt` for `u ↦ (max u 0) ^ 3 / 3` everywhere on `ℝ`. -/
private lemma hasDerivAt_max_zero_cube_div_three (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (max u 0) ^ 3 / 3) ((max t 0) ^ 2) t := by
  simpa [show (2 : ℝ) + 1 = 3 by norm_num] using hasDerivAt_max_zero_pow_div 2 two_ne_zero t

/-- `HasDerivAt` for `u ↦ (max u 0) ^ 3` everywhere on `ℝ`, including at `u = 0`. -/
theorem hasDerivAt_max_zero_cube (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (max u 0) ^ 3) (3 * (max t 0) ^ 2) t :=
  ((hasDerivAt_max_zero_cube_div_three t).const_mul 3).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by ring)

private lemma integral_max_affine_pow (n : ℕ) (hn : n ≠ 0) {m : ℝ} (hm : m ≠ 0) (k u₀ u₁ : ℝ) :
    ∫ t in u₀..u₁, (max (m * t + k) 0) ^ n =
      ((max (m * u₁ + k) 0) ^ (n + 1) - (max (m * u₀ + k) 0) ^ (n + 1)) / (((n : ℝ) + 1) * m) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hderiv : ∀ t ∈ uIcc u₀ u₁,
      HasDerivAt (fun x : ℝ ↦ (max (m * x + k) 0) ^ (n + 1) / (((n : ℝ) + 1) * m))
        ((max (m * t + k) 0) ^ n) t := fun t _ ↦ by
    have haff : HasDerivAt (fun x : ℝ ↦ m * x + k) m t := by
      simpa using ((hasDerivAt_id t).const_mul m).add_const k
    have hc := ((hasDerivAt_max_zero_pow_div n hn (m * t + k)).comp t haff).div_const m
    rw [mul_div_cancel_right₀ _ hm] at hc
    exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      dsimp only [Function.comp_apply]; field_simp [hn1, hm])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((show Continuous fun t : ℝ ↦ (max (m * t + k) 0) ^ n by fun_prop).intervalIntegrable _ _)]
  ring

/-- Uniform FTC evaluation of `∫ t in u₀..u₁, max (m * t + k) 0` for any nonzero slope `m ≠ 0`. -/
theorem integral_max_affine_zero {m : ℝ} (hm : m ≠ 0) (k u₀ u₁ : ℝ) :
    ∫ t in u₀..u₁, max (m * t + k) 0 =
      ((max (m * u₁ + k) 0) ^ 2 - (max (m * u₀ + k) 0) ^ 2) / (2 * m) := by
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using integral_max_affine_pow 1 one_ne_zero hm k u₀ u₁

/-- Uniform FTC evaluation of `∫ t in u₀..u₁, (max (m * t + k) 0) ^ 2` for any `m ≠ 0`. -/
theorem integral_max_affine_zero_sq {m : ℝ} (hm : m ≠ 0) (k u₀ u₁ : ℝ) :
    ∫ t in u₀..u₁, (max (m * t + k) 0) ^ 2 =
      ((max (m * u₁ + k) 0) ^ 3 - (max (m * u₀ + k) 0) ^ 3) / (3 * m) := by
  simpa [show (2 : ℝ) + 1 = 3 by norm_num] using integral_max_affine_pow 2 two_ne_zero hm k u₀ u₁

private def euclid3EquivProd : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

private lemma volume_preserving_euclid3EquivProd :
    MeasurePreserving euclid3EquivProd volume volume :=
  ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin 3)))

/-- Measurability of a 3D fibered region bounded by continuous functions in `x`, `y`, and `z`. -/
theorem measurableSet_region3D {x₀ x₁ : ℝ} {y₁ y₂ : ℝ → ℝ} {z₁ z₂ : ℝ → ℝ → ℝ}
    (hy₁ : Continuous y₁) (hy₂ : Continuous y₂)
    (hz₁ : Continuous (Function.uncurry z₁)) (hz₂ : Continuous (Function.uncurry z₂)) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin 3) | p 0 ∈ Icc x₀ x₁ ∧
      p 1 ∈ Icc (y₁ (p 0)) (y₂ (p 0)) ∧ p 2 ∈ Icc (z₁ (p 0) (p 1)) (z₂ (p 0) (p 1))} := by
  have hc : ∀ i : Fin 3, Continuous fun p : EuclideanSpace ℝ (Fin 3) ↦ p i := fun i ↦
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ))
  have heq : {p : EuclideanSpace ℝ (Fin 3) | p 0 ∈ Icc x₀ x₁ ∧ p 1 ∈ Icc (y₁ (p 0)) (y₂ (p 0)) ∧
      p 2 ∈ Icc (z₁ (p 0) (p 1)) (z₂ (p 0) (p 1))} = {p | x₀ ≤ p 0} ∩ {p | p 0 ≤ x₁} ∩
      {p | y₁ (p 0) ≤ p 1} ∩ {p | p 1 ≤ y₂ (p 0)} ∩ {p | z₁ (p 0) (p 1) ≤ p 2} ∩
      {p | p 2 ≤ z₂ (p 0) (p 1)} := by ext p; simp [mem_Icc, and_assoc]
  rw [heq]
  exact (((((isClosed_le continuous_const (hc 0)).measurableSet.inter
    (isClosed_le (hc 0) continuous_const).measurableSet).inter
    (isClosed_le (hy₁.comp (hc 0)) (hc 1)).measurableSet).inter
    (isClosed_le (hc 1) (hy₂.comp (hc 0))).measurableSet).inter
    (isClosed_le (hz₁.comp ((hc 0).prodMk (hc 1))) (hc 2)).measurableSet).inter
    (isClosed_le (hc 2) (hz₂.comp ((hc 0).prodMk (hc 1)))).measurableSet

private lemma continuous_inner_integral {y₁ y₂ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hy₁ : Continuous y₁) (hy₂ : Continuous y₂) (hf : Continuous (Function.uncurry f)) :
    Continuous fun x : ℝ ↦ ∫ y in y₁ x..y₂ x, f x y := by
  have hreparam : ∀ x : ℝ, ∫ y in y₁ x..y₂ x, f x y =
      (y₂ x - y₁ x) * ∫ t in (0 : ℝ)..1, f x (y₁ x + t * (y₂ x - y₁ x)) := fun x ↦ by
    by_cases h : y₂ x - y₁ x = 0
    · rw [show y₁ x = y₂ x by linarith, intervalIntegral.integral_same, sub_self, zero_mul]
    · have hsub := intervalIntegral.integral_comp_mul_add
        (f := fun y ↦ f x y) (a := (0 : ℝ)) (b := 1) (c := y₂ x - y₁ x) h (y₁ x)
      rw [smul_eq_mul, show (y₂ x - y₁ x) * 1 + y₁ x = y₂ x by ring,
        show (y₂ x - y₁ x) * 0 + y₁ x = y₁ x by ring] at hsub
      rw [show (∫ t in (0 : ℝ)..1, f x (y₁ x + t * (y₂ x - y₁ x))) =
          (y₂ x - y₁ x)⁻¹ * ∫ y in y₁ x..y₂ x, f x y from
        (intervalIntegral.integral_congr fun _ _ ↦ by ring_nf).trans hsub]; field_simp [h]
  simp_rw [hreparam]
  have harg : Continuous fun p : ℝ × ℝ ↦ (p.1, y₁ p.1 + p.2 * (y₂ p.1 - y₁ p.1)) := by fun_prop
  have hcomp : Continuous (Function.uncurry fun x t : ℝ ↦ f x (y₁ x + t * (y₂ x - y₁ x))) :=
    hf.comp harg
  exact (hy₂.sub hy₁).mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp 0 1)

/-- Tonelli/Fubini formula computing `volume.real` of a continuous 3D fibered region as an
iterated interval integral. -/
theorem volume_real_region3D {x₀ x₁ : ℝ} {y₁ y₂ : ℝ → ℝ} {z₁ z₂ : ℝ → ℝ → ℝ}
    (hx : x₀ ≤ x₁) (hy₁ : Continuous y₁) (hy₂ : Continuous y₂)
    (hz₁ : Continuous (Function.uncurry z₁)) (hz₂ : Continuous (Function.uncurry z₂))
    (hy : ∀ x ∈ Icc x₀ x₁, y₁ x ≤ y₂ x) :
    volume.real {p : EuclideanSpace ℝ (Fin 3) | p 0 ∈ Icc x₀ x₁ ∧
      p 1 ∈ Icc (y₁ (p 0)) (y₂ (p 0)) ∧ p 2 ∈ Icc (z₁ (p 0) (p 1)) (z₂ (p 0) (p 1))} =
      ∫ x in x₀..x₁, ∫ y in y₁ x..y₂ x, max (z₂ x y - z₁ x y) 0 := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 0 ∈ Icc x₀ x₁ ∧
    p 1 ∈ Icc (y₁ (p 0)) (y₂ (p 0)) ∧ p 2 ∈ Icc (z₁ (p 0) (p 1)) (z₂ (p 0) (p 1))}
  let A : Set (ℝ × (ℝ × ℝ)) := {q | q.1 ∈ Icc x₀ x₁ ∧ q.2.1 ∈ Icc (y₁ q.1) (y₂ q.1) ∧
    q.2.2 ∈ Icc (z₁ q.1 q.2.1) (z₂ q.1 q.2.1)}
  have hSA : S = euclid3EquivProd ⁻¹' A := by ext p; rfl
  have hA_meas : MeasurableSet A := by
    rw [show A = euclid3EquivProd.symm ⁻¹' S by ext q; simp [hSA]]
    exact (measurableSet_region3D hy₁ hy₂ hz₁ hz₂).preimage euclid3EquivProd.symm.measurable
  have hslice : ∀ x, volume (Prod.mk x ⁻¹' A) = (Icc x₀ x₁).indicator
      (fun x ↦ ENNReal.ofReal (∫ y in y₁ x..y₂ x, max (z₂ x y - z₁ x y) 0)) x := fun x ↦ by
    by_cases hxmem : x ∈ Icc x₀ x₁
    · have hprod : volume (Prod.mk x ⁻¹' A) = ∫⁻ y, volume (Prod.mk y ⁻¹' (Prod.mk x ⁻¹' A)) :=
        Measure.prod_apply (hA_meas.preimage (measurable_const.prodMk measurable_id))
      rw [Set.indicator_of_mem hxmem, hprod]
      have hinner : ∀ y, volume (Prod.mk y ⁻¹' (Prod.mk x ⁻¹' A)) = (Icc (y₁ x) (y₂ x)).indicator
          (fun y ↦ ENNReal.ofReal (max (z₂ x y - z₁ x y) 0)) y := fun y ↦ by
        by_cases hymem : y ∈ Icc (y₁ x) (y₂ x)
        · rw [Set.indicator_of_mem hymem, show Prod.mk y ⁻¹' (Prod.mk x ⁻¹' A) =
              Icc (z₁ x y) (z₂ x y) by
              ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, hxmem, hymem, true_and],
            Real.volume_Icc]
          rcases le_or_gt (z₂ x y - z₁ x y) 0 with hle | hlt
          · rw [max_eq_right hle, ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_zero]
          · rw [max_eq_left hlt.le]
        · rw [Set.indicator_of_notMem hymem, show Prod.mk y ⁻¹' (Prod.mk x ⁻¹' A) = ∅ by
              ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                iff_false, A]
              rintro ⟨_, h, _⟩; exact hymem h, measure_empty]
      simp_rw [hinner]; rw [lintegral_indicator measurableSet_Icc]
      have hfcont : Continuous fun y ↦ max (z₂ x y - z₁ x y) 0 :=
        ((hz₂.comp (continuous_const.prodMk continuous_id)).sub
          (hz₁.comp (continuous_const.prodMk continuous_id))).max continuous_const
      rw [← ofReal_integral_eq_lintegral_ofReal hfcont.continuousOn.integrableOn_Icc
        (Eventually.of_forall fun _ ↦ le_max_right _ _),
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hy x hxmem)]
    · rw [Set.indicator_of_notMem hxmem, show Prod.mk x ⁻¹' A = ∅ by
          ext ⟨y, z⟩; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, A]
          rintro ⟨h, _, _⟩; exact hxmem h, measure_empty]
  have hFcont := continuous_inner_integral hy₁ hy₂
    (show Continuous (Function.uncurry fun x y ↦ max (z₂ x y - z₁ x y) 0) from
      (hz₂.sub hz₁).max continuous_const)
  have hFnn : 0 ≤ᵐ[volume.restrict (Icc x₀ x₁)]
      fun x ↦ ∫ y in y₁ x..y₂ x, max (z₂ x y - z₁ x y) 0 := by
    change ∀ᵐ x ∂volume.restrict (Icc x₀ x₁), 0 ≤ ∫ y in y₁ x..y₂ x, max (z₂ x y - z₁ x y) 0
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun x hxmem ↦
      intervalIntegral.integral_nonneg (hy x hxmem) fun _ _ ↦ le_max_right _ _
  have hvol : volume A = ∫⁻ x, volume (Prod.mk x ⁻¹' A) := Measure.prod_apply hA_meas
  have houter : volume S =
      ENNReal.ofReal (∫ x in x₀..x₁, ∫ y in y₁ x..y₂ x, max (z₂ x y - z₁ x y) 0) := by
    rw [hSA, volume_preserving_euclid3EquivProd.measure_preimage hA_meas.nullMeasurableSet, hvol]
    simp_rw [hslice]; rw [lintegral_indicator measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal hFcont.continuousOn.integrableOn_Icc hFnn,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  rw [Measure.real, houter, ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hx
    fun x hxmem ↦ intervalIntegral.integral_nonneg (hy x hxmem) fun _ _ ↦ le_max_right _ _)]

theorem volume_real_region3D_add {x₀ x₁ : ℝ} {y₁ y₂ : ℝ → ℝ}
    {z₁ z₂ z₃ z₄ z₅ z₆ : ℝ → ℝ → ℝ} (hx : x₀ ≤ x₁) (hy₁ : Continuous y₁) (hy₂ : Continuous y₂)
    (hc₁ : Continuous (Function.uncurry z₁)) (hc₂ : Continuous (Function.uncurry z₂))
    (hc₃ : Continuous (Function.uncurry z₃)) (hc₄ : Continuous (Function.uncurry z₄))
    (hc₅ : Continuous (Function.uncurry z₅)) (hc₆ : Continuous (Function.uncurry z₆))
    (hy : ∀ x ∈ Icc x₀ x₁, y₁ x ≤ y₂ x)
    (hpt : ∀ x ∈ Icc x₀ x₁, ∀ y ∈ Icc (y₁ x) (y₂ x),
      max (z₂ x y - z₁ x y) 0 = max (z₄ x y - z₃ x y) 0 + max (z₆ x y - z₅ x y) 0) :
    volume.real {p : EuclideanSpace ℝ (Fin 3) | p 0 ∈ Icc x₀ x₁ ∧
        p 1 ∈ Icc (y₁ (p 0)) (y₂ (p 0)) ∧ p 2 ∈ Icc (z₁ (p 0) (p 1)) (z₂ (p 0) (p 1))} =
      volume.real {p : EuclideanSpace ℝ (Fin 3) | p 0 ∈ Icc x₀ x₁ ∧
        p 1 ∈ Icc (y₁ (p 0)) (y₂ (p 0)) ∧ p 2 ∈ Icc (z₃ (p 0) (p 1)) (z₄ (p 0) (p 1))} +
      volume.real {p : EuclideanSpace ℝ (Fin 3) | p 0 ∈ Icc x₀ x₁ ∧
        p 1 ∈ Icc (y₁ (p 0)) (y₂ (p 0)) ∧ p 2 ∈ Icc (z₅ (p 0) (p 1)) (z₆ (p 0) (p 1))} := by
  rw [volume_real_region3D hx hy₁ hy₂ hc₁ hc₂ hy, volume_real_region3D hx hy₁ hy₂ hc₃ hc₄ hy,
    volume_real_region3D hx hy₁ hy₂ hc₅ hc₆ hy]
  have hf₃₄ : Continuous (Function.uncurry fun x y ↦ max (z₄ x y - z₃ x y) 0) :=
    (hc₄.sub hc₃).max continuous_const
  have hf₅₆ : Continuous (Function.uncurry fun x y ↦ max (z₆ x y - z₅ x y) 0) :=
    (hc₆.sub hc₅).max continuous_const
  have hcx : ∀ x ∈ uIcc x₀ x₁, (∫ y in y₁ x..y₂ x, max (z₂ x y - z₁ x y) 0) =
      (∫ y in y₁ x..y₂ x, max (z₄ x y - z₃ x y) 0) +
      (∫ y in y₁ x..y₂ x, max (z₆ x y - z₅ x y) 0) := fun x hxmem ↦ by
    rw [uIcc_of_le hx] at hxmem
    have h34 : Continuous fun y ↦ max (z₄ x y - z₃ x y) 0 :=
      hf₃₄.comp (continuous_const.prodMk continuous_id)
    have h56 : Continuous fun y ↦ max (z₆ x y - z₅ x y) 0 :=
      hf₅₆.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_congr fun y hym ↦ hpt x hxmem y (uIcc_of_le (hy x hxmem) ▸ hym),
      intervalIntegral.integral_add (h34.intervalIntegrable _ _) (h56.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_congr hcx, intervalIntegral.integral_add
    ((continuous_inner_integral hy₁ hy₂ hf₃₄).intervalIntegrable _ _)
    ((continuous_inner_integral hy₁ hy₂ hf₅₆).intervalIntegrable _ _)]

/-! ### Three-dimensional detector-row `m_z` index bounds -/

/-- Exact recovery of detector row index `mz` along a 3D trajectory point. -/
theorem mz_eq_of_trajectoryPoint3D {s d dz φ β : ℝ} {mz : ℤ} {lam : ℝ}
    (hsd : s + d ≠ 0) (hdz : dz ≠ 0) (hcosβ : Real.cos β ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0)
    (hx : s * Real.cos φ - trajectoryPoint3D s d dz φ β mz lam 0 ≠ 0) :
    (mz : ℝ) = ((s + d) / dz) * (Real.cos (φ - β) / Real.cos β) *
      (trajectoryPoint3D s d dz φ β mz lam 2 /
        (s * Real.cos φ - trajectoryPoint3D s d dz φ β mz lam 0)) := by
  rw [trajectoryPoint3D_z_eq_of_x hsd hcosβ hcosφβ]; field_simp [hsd, hdz, hcosβ, hcosφβ, hx]

/-- General 3D detector-row bounds derived from the trajectory `z`-relation. -/
theorem detectorRowRelBounds {s d dz φ β γ_min γ_max z_min z_max : ℝ} {mz : ℤ} {lam : ℝ}
    (hsd : 0 < s + d) (hdz : 0 < dz) (hcosβ : 0 < Real.cos β) (hcosφβ : 0 < Real.cos (φ - β))
    (hx : 0 < s * Real.cos φ - trajectoryPoint3D s d dz φ β mz lam 0)
    (hzmin_nonneg : 0 ≤ z_min) (hzlo : z_min < trajectoryPoint3D s d dz φ β mz lam 2)
    (hzhi : trajectoryPoint3D s d dz φ β mz lam 2 < z_max)
    (hγlo : Real.cos (φ - γ_min) / Real.cos γ_min ≤ Real.cos (φ - β) / Real.cos β)
    (hγhi : Real.cos (φ - β) / Real.cos β ≤ Real.cos (φ - γ_max) / Real.cos γ_max) :
    ((s + d) / dz) * (Real.cos (φ - γ_min) / Real.cos γ_min) *
        (z_min / (s * Real.cos φ - trajectoryPoint3D s d dz φ β mz lam 0)) < (mz : ℝ) ∧
      (mz : ℝ) < ((s + d) / dz) * (Real.cos (φ - γ_max) / Real.cos γ_max) *
        (z_max / (s * Real.cos φ - trajectoryPoint3D s d dz φ β mz lam 0)) := by
  have hsdz := div_pos hsd hdz; have hβpos := div_pos hcosφβ hcosβ
  have hlo := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hγlo hzmin_nonneg)
    (mul_lt_mul_of_pos_left hzlo hβpos)
  have hhi := lt_of_lt_of_le (mul_lt_mul_of_pos_left hzhi hβpos)
    (mul_le_mul_of_nonneg_right hγhi (le_of_lt (lt_trans (lt_of_le_of_lt hzmin_nonneg hzlo) hzhi)))
  rw [mz_eq_of_trajectoryPoint3D hsd.ne' hdz.ne' hcosβ.ne' hcosφβ.ne' hx.ne']
  exact ⟨by convert mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hlo hx) hsdz using 1 <;> ring,
    by convert mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hhi hx) hsdz using 1 <;> ring⟩

/-- Trigonometric rewrite of the detector-row bound along the front vertical edge
joining `V_{n, 02}` and `V_{n, 12}` at `x = (nx + 1) * a`, `y = ny * b`. -/
theorem detectorRowBound_frontEdge_eq {s d a b dz φ z : ℝ} {nx ny : ℤ}
    (hpos₁ : 0 < s - ny * b * Real.sin φ - nx * a * Real.cos φ)
    (hpos₂ : 0 < s - ny * b * Real.sin φ - (nx + 1) * a * Real.cos φ)
    (ha : a ≠ 0) (hy : s * Real.sin φ - ny * b ≠ 0)
    (hcos₂ : Real.cos (φ - vertexAngle s a b φ nx ny 1) ≠ 0) :
    ((s + d) / dz) * (Real.cos (φ - vertexAngle s a b φ nx ny 1) /
        Real.cos (vertexAngle s a b φ nx ny 1)) * (z / (s * Real.cos φ - ((nx : ℝ) + 1) * a)) =
      ((s + d) / dz) * (Real.sin (vertexAngle s a b φ nx ny 0 - vertexAngle s a b φ nx ny 1) /
        (Real.sin (φ - vertexAngle s a b φ nx ny 0) *
          Real.cos (vertexAngle s a b φ nx ny 1))) * (z / a) := by
  rw [cos_mul_sub_nx_succ_eq_vertexAngle hpos₁ hpos₂ ha hy]; field_simp [hcos₂, ha]

/-- Specialized 3D `m_z` detector-row bounds along the vertical edge between `V_{n, 02}` and
`V_{n, 12}` at `x = (nx + 1) * a`, `y = ny * b`, `z ∈ (nz * c, (nz + 1) * c)`. -/
theorem detectorRowRelBounds_frontEdge {s d a b c dz φ : ℝ} {nx ny nz mz : ℤ} {lam : ℝ}
    (hsd : 0 < s + d) (hdz : 0 < dz) (ha : a ≠ 0)
    (hpos₁ : 0 < s - ny * b * Real.sin φ - nx * a * Real.cos φ)
    (hpos₂ : 0 < s - ny * b * Real.sin φ - (nx + 1) * a * Real.cos φ)
    (hy : s * Real.sin φ - ny * b ≠ 0) (hcosφ₂ : 0 < Real.cos (φ - vertexAngle s a b φ nx ny 1))
    (hx_eq : trajectoryPoint3D s d dz φ (vertexAngle s a b φ nx ny 1) mz lam 0 =
      ((nx : ℝ) + 1) * a)
    (hx_pos : 0 < s * Real.cos φ - ((nx : ℝ) + 1) * a)
    (hzlo : (nz : ℝ) * c < trajectoryPoint3D s d dz φ (vertexAngle s a b φ nx ny 1) mz lam 2)
    (hzhi : trajectoryPoint3D s d dz φ (vertexAngle s a b φ nx ny 1) mz lam 2 <
      ((nz : ℝ) + 1) * c) :
    ((s + d) / dz) * (Real.sin (vertexAngle s a b φ nx ny 0 - vertexAngle s a b φ nx ny 1) /
        (Real.sin (φ - vertexAngle s a b φ nx ny 0) *
          Real.cos (vertexAngle s a b φ nx ny 1))) * ((nz : ℝ) * c / a) < (mz : ℝ) ∧
      (mz : ℝ) < ((s + d) / dz) *
        (Real.sin (vertexAngle s a b φ nx ny 0 - vertexAngle s a b φ nx ny 1) /
          (Real.sin (φ - vertexAngle s a b φ nx ny 0) *
            Real.cos (vertexAngle s a b φ nx ny 1))) * (((nz : ℝ) + 1) * c / a) := by
  have hcos₂ := cos_vertexAngle_pos s a b φ nx ny 1
  have hmz := mz_eq_of_trajectoryPoint3D (s := s) (d := d) (dz := dz) (φ := φ)
    (β := vertexAngle s a b φ nx ny 1) (mz := mz) (lam := lam) hsd.ne' hdz.ne' hcos₂.ne'
    hcosφ₂.ne' (by rw [hx_eq]; exact hx_pos.ne')
  rw [hx_eq] at hmz
  have hfac := mul_pos (div_pos hsd hdz) (div_pos hcosφ₂ hcos₂)
  rw [← detectorRowBound_frontEdge_eq hpos₁ hpos₂ ha hy hcosφ₂.ne',
    ← detectorRowBound_frontEdge_eq hpos₁ hpos₂ ha hy hcosφ₂.ne', hmz]
  exact ⟨mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hzlo hx_pos) hfac,
    mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hzhi hx_pos) hfac⟩

/-! ### Tetrahedron vertices `p`, `q`, `v`, algebraic volume, and 3D Lebesgue measure -/

section Tetrahedron3D

/-- Intersection line `y(x)` of `z = planeZ x y` with the top plane `z = (nz + 1) * c`. -/
def planeTopY (s d c dz φ : ℝ) (nz mz : ℤ) (x : ℝ) : ℝ :=
  s * Real.sin φ + (1 / Real.sin φ) *
    ((s * Real.cos φ - x) * Real.cos φ - ((s + d) / ((mz : ℝ) * dz)) * (((nz : ℝ) + 1) * c))

theorem planeTopY_def (s d c dz φ : ℝ) (nz mz : ℤ) (x : ℝ) :
    planeTopY s d c dz φ nz mz x = s * Real.sin φ + (1 / Real.sin φ) *
      ((s * Real.cos φ - x) * Real.cos φ - ((s + d) / ((mz : ℝ) * dz)) * (((nz : ℝ) + 1) * c)) :=
  by rfl

private lemma continuous_planeTopY (s d c dz φ : ℝ) (nz mz : ℤ) :
    Continuous (planeTopY s d c dz φ nz mz) := by
  rw [show planeTopY s d c dz φ nz mz = fun x ↦ s * Real.sin φ + (1 / Real.sin φ) *
      ((s * Real.cos φ - x) * Real.cos φ - ((s + d) / ((mz : ℝ) * dz)) * (((nz : ℝ) + 1) * c))
    from funext (planeTopY_def s d c dz φ nz mz)]; fun_prop

/-- Along `y = planeTopY x`, the slanted plane height equals the voxel top `(nz + 1) * c`. -/
theorem planeZ_planeTopY {s d c dz φ : ℝ} {nz mz : ℤ} {x : ℝ}
    (hsd : s + d ≠ 0) (hmz : mz ≠ 0) (hdz : dz ≠ 0) (hsin : Real.sin φ ≠ 0) :
    planeZ s d dz φ mz x (planeTopY s d c dz φ nz mz x) = ((nz : ℝ) + 1) * c := by
  have hmzdz : (mz : ℝ) * dz ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hmz) hdz
  rw [planeZ_def, tanAlpha_def, planeTopY_def]; field_simp [hsd, hmzdz, hsin]
  linear_combination -(mz : ℝ) * dz * s * Real.cos_sq_add_sin_sq φ

/-- Vertex `p` where the slanted plane intersects `x = (nx + 1) * a` and `z = (nz + 1) * c`. -/
def pyramidP (s d a c dz φ : ℝ) (nx nz mz : ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![((nx : ℝ) + 1) * a, planeTopY s d c dz φ nz mz (((nx : ℝ) + 1) * a),
    ((nz : ℝ) + 1) * c]

theorem pyramidP_def (s d a c dz φ : ℝ) (nx nz mz : ℤ) :
    pyramidP s d a c dz φ nx nz mz = WithLp.toLp 2 ![((nx : ℝ) + 1) * a,
      planeTopY s d c dz φ nz mz (((nx : ℝ) + 1) * a), ((nz : ℝ) + 1) * c] := by rfl

@[simp, grind =] theorem pyramidP_apply_zero (s d a c dz φ : ℝ) (nx nz mz : ℤ) :
    pyramidP s d a c dz φ nx nz mz 0 = ((nx : ℝ) + 1) * a := by rfl
@[simp, grind =] theorem pyramidP_apply_one (s d a c dz φ : ℝ) (nx nz mz : ℤ) :
    pyramidP s d a c dz φ nx nz mz 1 = planeTopY s d c dz φ nz mz (((nx : ℝ) + 1) * a) := by rfl
@[simp, grind =] theorem pyramidP_apply_two (s d a c dz φ : ℝ) (nx nz mz : ℤ) :
    pyramidP s d a c dz φ nx nz mz 2 = ((nz : ℝ) + 1) * c := by rfl

/-- `pyramidP` lies on the slanted trajectory plane `z = planeZ x y`. -/
theorem planeZ_pyramidP {s d a c dz φ : ℝ} {nx nz mz : ℤ}
    (hsd : s + d ≠ 0) (hmz : mz ≠ 0) (hdz : dz ≠ 0) (hsin : Real.sin φ ≠ 0) :
    planeZ s d dz φ mz (pyramidP s d a c dz φ nx nz mz 0) (pyramidP s d a c dz φ nx nz mz 1) =
      pyramidP s d a c dz φ nx nz mz 2 := planeZ_planeTopY hsd hmz hdz hsin

/-- Vertex `q` where the ray at angle `β` and detector row `mz` pierces `z = (nz + 1) * c`. -/
def pyramidQ (s d c dz φ β : ℝ) (nz mz : ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    s * Real.cos φ - ((s + d) / ((mz : ℝ) * dz)) * (Real.cos (φ - β) / Real.cos β) *
      (((nz : ℝ) + 1) * c),
    s * Real.sin φ - ((s + d) / ((mz : ℝ) * dz)) * (Real.sin (φ - β) / Real.cos β) *
      (((nz : ℝ) + 1) * c),
    ((nz : ℝ) + 1) * c]

theorem pyramidQ_def (s d c dz φ β : ℝ) (nz mz : ℤ) :
    pyramidQ s d c dz φ β nz mz = WithLp.toLp 2 ![
      s * Real.cos φ - ((s + d) / ((mz : ℝ) * dz)) * (Real.cos (φ - β) / Real.cos β) *
        (((nz : ℝ) + 1) * c),
      s * Real.sin φ - ((s + d) / ((mz : ℝ) * dz)) * (Real.sin (φ - β) / Real.cos β) *
        (((nz : ℝ) + 1) * c),
      ((nz : ℝ) + 1) * c] := by rfl

@[simp, grind =] theorem pyramidQ_apply_zero (s d c dz φ β : ℝ) (nz mz : ℤ) :
    pyramidQ s d c dz φ β nz mz 0 = s * Real.cos φ -
      ((s + d) / ((mz : ℝ) * dz)) * (Real.cos (φ - β) / Real.cos β) * (((nz : ℝ) + 1) * c) :=
  by rfl
@[simp, grind =] theorem pyramidQ_apply_one (s d c dz φ β : ℝ) (nz mz : ℤ) :
    pyramidQ s d c dz φ β nz mz 1 = s * Real.sin φ -
      ((s + d) / ((mz : ℝ) * dz)) * (Real.sin (φ - β) / Real.cos β) * (((nz : ℝ) + 1) * c) :=
  by rfl
@[simp, grind =] theorem pyramidQ_apply_two (s d c dz φ β : ℝ) (nz mz : ℤ) :
    pyramidQ s d c dz φ β nz mz 2 = ((nz : ℝ) + 1) * c := by rfl

/-- `pyramidQ` is a point on `trajectoryPoint3D` at `lam = -((nz + 1) * c) / (mz * dz)`. -/
theorem pyramidQ_eq_trajectoryPoint3D {s d c dz φ β : ℝ} {nz mz : ℤ}
    (hmz : mz ≠ 0) (hdz : dz ≠ 0) :
    pyramidQ s d c dz φ β nz mz =
      trajectoryPoint3D s d dz φ β mz (-(((nz : ℝ) + 1) * c) / ((mz : ℝ) * dz)) := by
  have hmzdz : (mz : ℝ) * dz ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hmz) hdz
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, pyramidQ_apply_zero, trajectoryPoint3D_apply_zero]
    field_simp [hmzdz]; ring
  · simp only [Fin.mk_one, Fin.isValue, pyramidQ_apply_one, trajectoryPoint3D_apply_one]
    field_simp [hmzdz]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, pyramidQ_apply_two, trajectoryPoint3D_apply_two]
    field_simp [hmzdz]

/-- `pyramidQ` lies on the top-view ray `y = rayY s φ β x`. -/
theorem pyramidQ_on_rayY {s d c dz φ β : ℝ} {nz mz : ℤ}
    (hmz : mz ≠ 0) (hdz : dz ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0) :
    pyramidQ s d c dz φ β nz mz 1 = rayY s φ β (pyramidQ s d c dz φ β nz mz 0) := by
  rw [pyramidQ_eq_trajectoryPoint3D hmz hdz]; exact trajectoryPoint3D_apply_one_eq_rayY hcosφβ

/-- `pyramidQ` lies on the slanted trajectory plane `z = planeZ x y`. -/
theorem planeZ_pyramidQ {s d c dz φ β : ℝ} {nz mz : ℤ}
    (hsd : s + d ≠ 0) (hmz : mz ≠ 0) (hdz : dz ≠ 0) (hcosβ : Real.cos β ≠ 0) :
    planeZ s d dz φ mz (pyramidQ s d c dz φ β nz mz 0) (pyramidQ s d c dz φ β nz mz 1) =
      pyramidQ s d c dz φ β nz mz 2 := by
  rw [pyramidQ_eq_trajectoryPoint3D hmz hdz]
  exact (trajectoryPoint3D_apply_two_eq_planeZ hsd hcosβ).symm

/-- Vertex `v` where the ray at angle `β` and detector row `mz` pierces `x = (nx + 1) * a`. -/
def pyramidV (s d a dz φ β : ℝ) (nx mz : ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![((nx : ℝ) + 1) * a, rayY s φ β (((nx : ℝ) + 1) * a),
    tanAlpha s d dz mz * (Real.cos β / Real.cos (φ - β)) * (s * Real.cos φ - ((nx : ℝ) + 1) * a)]

theorem pyramidV_def (s d a dz φ β : ℝ) (nx mz : ℤ) :
    pyramidV s d a dz φ β nx mz = WithLp.toLp 2 ![((nx : ℝ) + 1) * a,
      rayY s φ β (((nx : ℝ) + 1) * a), tanAlpha s d dz mz * (Real.cos β / Real.cos (φ - β)) *
        (s * Real.cos φ - ((nx : ℝ) + 1) * a)] := by rfl

@[simp, grind =] theorem pyramidV_apply_zero (s d a dz φ β : ℝ) (nx mz : ℤ) :
    pyramidV s d a dz φ β nx mz 0 = ((nx : ℝ) + 1) * a := by rfl
@[simp, grind =] theorem pyramidV_apply_one (s d a dz φ β : ℝ) (nx mz : ℤ) :
    pyramidV s d a dz φ β nx mz 1 = rayY s φ β (((nx : ℝ) + 1) * a) := by rfl
@[simp, grind =] theorem pyramidV_apply_two (s d a dz φ β : ℝ) (nx mz : ℤ) :
    pyramidV s d a dz φ β nx mz 2 = tanAlpha s d dz mz * (Real.cos β / Real.cos (φ - β)) *
      (s * Real.cos φ - ((nx : ℝ) + 1) * a) := by rfl

/-- `pyramidV` lies on the top-view ray `y = rayY s φ β x`. -/
theorem pyramidV_on_rayY (s d a dz φ β : ℝ) (nx mz : ℤ) :
    pyramidV s d a dz φ β nx mz 1 = rayY s φ β (pyramidV s d a dz φ β nx mz 0) := by rfl

/-- `pyramidV` lies on the slanted trajectory plane `z = planeZ x y`. -/
theorem planeZ_pyramidV {s d a dz φ β : ℝ} {nx mz : ℤ} (hcosφβ : Real.cos (φ - β) ≠ 0) :
    planeZ s d dz φ mz (pyramidV s d a dz φ β nx mz 0) (pyramidV s d a dz φ β nx mz 1) =
      pyramidV s d a dz φ β nx mz 2 := planeZ_rayY hcosφβ

/-- Horizontal edge length `(nx + 1) * a - q_x` in terms of `gFactor`. -/
theorem nx_succ_mul_sub_pyramidQ_zero {s d a c dz φ β : ℝ} {nx nz mz : ℤ}
    (ha : a ≠ 0) (hmz : mz ≠ 0) (hdz : dz ≠ 0)
    (hcosβ : Real.cos β ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0) :
    ((nx : ℝ) + 1) * a - pyramidQ s d c dz φ β nz mz 0 =
      a * (Real.cos (φ - β) / Real.cos β) * gFactor s d a c dz φ β nx nz mz := by
  have hmzdz : (mz : ℝ) * dz ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hmz) hdz
  rw [pyramidQ_apply_zero, gFactor_def, tanAlpha_def]; field_simp [ha, hmzdz, hcosβ, hcosφβ]; ring

/-- Transverse edge length `v_y - p_y` in terms of `gFactor`. -/
theorem pyramidV_one_sub_pyramidP_one {s d a c dz φ β : ℝ} {nx nz mz : ℤ}
    (ha : a ≠ 0) (hmz : mz ≠ 0) (hdz : dz ≠ 0)
    (hsin : Real.sin φ ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0) :
    pyramidV s d a dz φ β nx mz 1 - pyramidP s d a c dz φ nx nz mz 1 =
      a * (1 / Real.sin φ) * gFactor s d a c dz φ β nx nz mz := by
  have hmzdz : (mz : ℝ) * dz ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hmz) hdz
  rw [pyramidV_apply_one, rayY_def, Real.tan_eq_sin_div_cos, pyramidP_apply_one, planeTopY_def,
    gFactor_def, tanAlpha_def]
  have htrig : Real.cos φ * Real.cos (φ - β) + Real.sin φ * Real.sin (φ - β) = Real.cos β := by
    rw [← Real.cos_sub]; congr 1; ring
  field_simp [ha, hmzdz, hsin, hcosφβ]
  linear_combination -(mz : ℝ) * dz * (s * Real.cos φ - ((nx : ℝ) + 1) * a) * htrig

/-- Vertical edge length `(nz + 1) * c - v_z` in terms of `gFactor`. -/
theorem nz_succ_mul_sub_pyramidV_two {s d a c dz φ β : ℝ} {nx nz mz : ℤ}
    (ha : a ≠ 0) (htan : tanAlpha s d dz mz ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0) :
    ((nz : ℝ) + 1) * c - pyramidV s d a dz φ β nx mz 2 =
      a * tanAlpha s d dz mz * gFactor s d a c dz φ β nx nz mz := by
  rw [← planeZ_pyramidV hcosφβ, pyramidV_apply_zero, pyramidV_apply_one]
  exact top_sub_planeZ_rayY_nx_succ ha htan hcosφβ

/-- Algebraic tetrahedron volume formula at the front face `x = (nx + 1) * a`. -/
theorem tetrahedron_vol_eq_gFactor {s d a c dz φ β : ℝ} {nx nz mz : ℤ}
    (ha : 0 < a) (hsd : s + d ≠ 0) (hmz : mz ≠ 0) (hdz : dz ≠ 0)
    (hsin : Real.sin φ ≠ 0) (hcosβ : Real.cos β ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0) :
    (1 / 6 : ℝ) * |(((nx : ℝ) + 1) * a - pyramidQ s d c dz φ β nz mz 0) *
        (pyramidV s d a dz φ β nx mz 1 - pyramidP s d a c dz φ nx nz mz 1) *
        (((nz : ℝ) + 1) * c - pyramidV s d a dz φ β nx mz 2)| =
      (1 / 6 : ℝ) * a ^ 3 * |(tanAlpha s d dz mz / Real.sin φ) *
        (Real.cos (φ - β) / Real.cos β) * gFactor s d a c dz φ β nx nz mz ^ 3| := by
  have htan : tanAlpha s d dz mz ≠ 0 := by
    rw [tanAlpha_def]; exact div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hmz) hdz) hsd
  set g := gFactor s d a c dz φ β nx nz mz; set t := tanAlpha s d dz mz
  rw [nx_succ_mul_sub_pyramidQ_zero ha.ne' hmz hdz hcosβ hcosφβ,
    pyramidV_one_sub_pyramidP_one ha.ne' hmz hdz hsin hcosφβ,
    nz_succ_mul_sub_pyramidV_two ha.ne' htan hcosφβ,
    show (a * (Real.cos (φ - β) / Real.cos β) * g) * (a * (1 / Real.sin φ) * g) * (a * t * g) =
      a ^ 3 * ((t / Real.sin φ) * (Real.cos (φ - β) / Real.cos β) * g ^ 3) by ring,
    abs_mul, abs_of_pos (pow_pos ha 3)]; ring

/-- Algebraic tetrahedron volume formula at the rear face `x = nx * a` in terms of `fFactor`. -/
theorem tetrahedron_vol_eq_fFactor {s d a c dz φ β : ℝ} {nx nz mz : ℤ}
    (ha : 0 < a) (hsd : s + d ≠ 0) (hmz : mz ≠ 0) (hdz : dz ≠ 0)
    (hsin : Real.sin φ ≠ 0) (hcosβ : Real.cos β ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0) :
    (1 / 6 : ℝ) * |((nx : ℝ) * a - pyramidQ s d c dz φ β nz mz 0) *
        (pyramidV s d a dz φ β (nx - 1) mz 1 - pyramidP s d a c dz φ (nx - 1) nz mz 1) *
        (((nz : ℝ) + 1) * c - pyramidV s d a dz φ β (nx - 1) mz 2)| =
      (1 / 6 : ℝ) * a ^ 3 * |(tanAlpha s d dz mz / Real.sin φ) *
        (Real.cos (φ - β) / Real.cos β) * fFactor s d a c dz φ β nx nz mz ^ 3| := by
  have h := tetrahedron_vol_eq_gFactor (s := s) (d := d) (a := a) (c := c) (dz := dz)
    (φ := φ) (β := β) (nx := nx - 1) (nz := nz) (mz := mz) ha hsd hmz hdz hsin hcosβ hcosφβ
  rw [gFactor_sub_one_eq_fFactor] at h
  simpa only [Int.cast_sub, Int.cast_one, sub_add_cancel] using h

/-- 3D tetrahedron enclosed by `x ≤ (nx + 1) * a`, `y ≤ rayY x`, `planeZ x y ≤ z ≤ (nz + 1) * c`. -/
def tetrahedronTop3D (s d a c dz φ β : ℝ) (nx nz mz : ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ≤ ((nx : ℝ) + 1) * a ∧ p 1 ≤ rayY s φ β (p 0) ∧
    planeZ s d dz φ mz (p 0) (p 1) ≤ p 2 ∧ p 2 ≤ ((nz : ℝ) + 1) * c}

theorem tetrahedronTop3D_def (s d a c dz φ β : ℝ) (nx nz mz : ℤ) :
    tetrahedronTop3D s d a c dz φ β nx nz mz = {p | p 0 ≤ ((nx : ℝ) + 1) * a ∧
      p 1 ≤ rayY s φ β (p 0) ∧ planeZ s d dz φ mz (p 0) (p 1) ≤ p 2 ∧ p 2 ≤ ((nz : ℝ) + 1) * c} :=
  by rfl

@[simp, grind =] theorem mem_tetrahedronTop3D_iff {s d a c dz φ β : ℝ} {nx nz mz : ℤ}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ tetrahedronTop3D s d a c dz φ β nx nz mz ↔
      p 0 ≤ ((nx : ℝ) + 1) * a ∧ p 1 ≤ rayY s φ β (p 0) ∧
      planeZ s d dz φ mz (p 0) (p 1) ≤ p 2 ∧ p 2 ≤ ((nz : ℝ) + 1) * c := by rfl

private lemma top_sub_planeZ_eq_mul_sub_planeTopY {s d c dz φ : ℝ} {nz mz : ℤ} {x y : ℝ}
    (hsd : s + d ≠ 0) (hmz : mz ≠ 0) (hdz : dz ≠ 0) (hsin : Real.sin φ ≠ 0) :
    ((nz : ℝ) + 1) * c - planeZ s d dz φ mz x y =
      tanAlpha s d dz mz * Real.sin φ * (y - planeTopY s d c dz φ nz mz x) := by
  rw [← planeZ_planeTopY (x := x) hsd hmz hdz hsin, planeZ_def, planeZ_def]; ring

private lemma top_sub_planeZ_rayY_eq_mul_sub_q {s d c dz φ β : ℝ} {nz mz : ℤ} {x : ℝ}
    (hsd : s + d ≠ 0) (hmz : mz ≠ 0) (hdz : dz ≠ 0)
    (hcosβ : Real.cos β ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0) :
    ((nz : ℝ) + 1) * c - planeZ s d dz φ mz x (rayY s φ β x) =
      tanAlpha s d dz mz * (Real.cos β / Real.cos (φ - β)) *
        (x - pyramidQ s d c dz φ β nz mz 0) := by
  have hmzdz : (mz : ℝ) * dz ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hmz) hdz
  rw [planeZ_rayY hcosφβ, pyramidQ_apply_zero, tanAlpha_def]
  field_simp [hsd, hmzdz, hcosβ, hcosφβ]; ring

/-- The 4-half-space tetrahedron `tetrahedronTop3D` equals the fibered `Icc` region
`x ∈ [q_x, (nx + 1) * a]`, `y ∈ [planeTopY x, rayY x]`, `z ∈ [planeZ x y, (nz + 1) * c]`. -/
theorem tetrahedronTop3D_eq_region3D {s d a c dz φ β : ℝ} {nx nz mz : ℤ}
    (hsd : s + d ≠ 0) (hmz : mz ≠ 0) (hdz : dz ≠ 0)
    (htan : 0 < tanAlpha s d dz mz) (hsin : 0 < Real.sin φ)
    (hcosβ : Real.cos β ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0)
    (hcb : 0 < Real.cos β / Real.cos (φ - β)) :
    tetrahedronTop3D s d a c dz φ β nx nz mz =
      {p : EuclideanSpace ℝ (Fin 3) |
        p 0 ∈ Icc (pyramidQ s d c dz φ β nz mz 0) (((nx : ℝ) + 1) * a) ∧
        p 1 ∈ Icc (planeTopY s d c dz φ nz mz (p 0)) (rayY s φ β (p 0)) ∧
        p 2 ∈ Icc (planeZ s d dz φ mz (p 0) (p 1)) (((nz : ℝ) + 1) * c)} := by
  ext p; simp only [mem_tetrahedronTop3D_iff, mem_ofPred_eq, mem_Icc]
  refine ⟨fun ⟨hx1, hy1, hz1, hz2⟩ ↦ ?_,
    fun ⟨⟨_, hx1⟩, ⟨_, hy1⟩, ⟨hz1, hz2⟩⟩ ↦ ⟨hx1, hy1, hz1, hz2⟩⟩
  have hts := mul_pos htan hsin; have htc := mul_pos htan hcb
  have hy0 : planeTopY s d c dz φ nz mz (p 0) ≤ p 1 := by
    have hd : 0 ≤ ((nz : ℝ) + 1) * c - planeZ s d dz φ mz (p 0) (p 1) := by linarith
    rw [top_sub_planeZ_eq_mul_sub_planeTopY hsd hmz hdz hsin.ne'] at hd; nlinarith
  have hx0 : pyramidQ s d c dz φ β nz mz 0 ≤ p 0 := by
    have hd : 0 ≤ ((nz : ℝ) + 1) * c - planeZ s d dz φ mz (p 0) (rayY s φ β (p 0)) := by
      rw [top_sub_planeZ_eq_mul_sub_planeTopY hsd hmz hdz hsin.ne']
      exact mul_nonneg hts.le (by linarith)
    rw [top_sub_planeZ_rayY_eq_mul_sub_q hsd hmz hdz hcosβ hcosφβ] at hd; nlinarith
  exact ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, ⟨hz1, hz2⟩⟩

/-- Exact 3D Lebesgue volume of `tetrahedronTop3D` equals `(1/6) * a^3 *
|(tan α_{mz} / sin φ) * (cos (φ - β) / cos β) * g^3|`. -/
theorem volume_real_tetrahedronTop3D {s d a c dz φ β : ℝ} {nx nz mz : ℤ}
    (ha : 0 < a) (hsd : s + d ≠ 0) (hmz : mz ≠ 0) (hdz : dz ≠ 0)
    (htan : 0 < tanAlpha s d dz mz) (hsin : 0 < Real.sin φ)
    (hcosβ : Real.cos β ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0)
    (hcb : 0 < Real.cos β / Real.cos (φ - β))
    (hg : 0 ≤ gFactor s d a c dz φ β nx nz mz) :
    volume.real (tetrahedronTop3D s d a c dz φ β nx nz mz) =
      (1 / 6 : ℝ) * a ^ 3 * |(tanAlpha s d dz mz / Real.sin φ) *
        (Real.cos (φ - β) / Real.cos β) * gFactor s d a c dz φ β nx nz mz ^ 3| := by
  rw [tetrahedronTop3D_eq_region3D hsd hmz hdz htan hsin hcosβ hcosφβ hcb]
  set qx := pyramidQ s d c dz φ β nz mz 0; set x1 := ((nx : ℝ) + 1) * a
  set t := tanAlpha s d dz mz; set mx := t * (Real.cos β / Real.cos (φ - β))
  have hcb_inv : 0 < Real.cos (φ - β) / Real.cos β := by
    rw [show Real.cos (φ - β) / Real.cos β = (Real.cos β / Real.cos (φ - β))⁻¹ by
      field_simp [hcosβ, hcosφβ]]; exact inv_pos.mpr hcb
  have hqx_le : qx ≤ x1 := by
    have hd := nx_succ_mul_sub_pyramidQ_zero (s := s) (d := d) (a := a) (c := c) (dz := dz)
      (φ := φ) (β := β) (nx := nx) (nz := nz) (mz := mz) ha.ne' hmz hdz hcosβ hcosφβ
    have := mul_nonneg (mul_nonneg ha.le hcb_inv.le) hg; linarith
  have hy_le : ∀ x ∈ Icc qx x1, planeTopY s d c dz φ nz mz x ≤ rayY s φ β x := fun x hxmem ↦ by
    have hd : 0 ≤ ((nz : ℝ) + 1) * c - planeZ s d dz φ mz x (rayY s φ β x) := by
      rw [top_sub_planeZ_rayY_eq_mul_sub_q hsd hmz hdz hcosβ hcosφβ]
      exact mul_nonneg (mul_pos htan hcb).le (sub_nonneg.mpr hxmem.1)
    rw [top_sub_planeZ_eq_mul_sub_planeTopY hsd hmz hdz hsin.ne'] at hd
    have := mul_pos htan hsin; nlinarith
  rw [volume_real_region3D hqx_le (continuous_planeTopY s d c dz φ nz mz) (continuous_rayY s φ β)
    (continuous_planeZ s d dz φ mz) (continuous_uncurry_const (((nz : ℝ) + 1) * c)) hy_le]
  have hinner : ∀ x : ℝ, ∫ y in planeTopY s d c dz φ nz mz x..rayY s φ β x,
        max (((nz : ℝ) + 1) * c - planeZ s d dz φ mz x y) 0 =
      (max (mx * x + (-(mx * qx))) 0) ^ 2 / (2 * (t * Real.sin φ)) := fun x ↦ by
    rw [show (fun y : ℝ ↦ max (((nz : ℝ) + 1) * c - planeZ s d dz φ mz x y) 0) =
        fun y : ℝ ↦ max (t * Real.sin φ * y + (((nz : ℝ) + 1) * c - t * (s - x * Real.cos φ))) 0
      by ext y; rw [planeZ_def]; congr 1; ring,
      integral_max_affine_zero (mul_ne_zero htan.ne' hsin.ne')]
    have htop := planeZ_planeTopY (x := x) (s := s) (d := d) (c := c) (dz := dz)
      (φ := φ) (nz := nz) (mz := mz) hsd hmz hdz hsin.ne'
    have hray := top_sub_planeZ_rayY_eq_mul_sub_q (x := x) (s := s) (d := d) (c := c)
      (dz := dz) (φ := φ) (β := β) (nz := nz) (mz := mz) hsd hmz hdz hcosβ hcosφβ
    rw [planeZ_def] at htop hray
    rw [show t * Real.sin φ * planeTopY s d c dz φ nz mz x +
          (((nz : ℝ) + 1) * c - t * (s - x * Real.cos φ)) = 0 by linarith,
      show t * Real.sin φ * rayY s φ β x +
          (((nz : ℝ) + 1) * c - t * (s - x * Real.cos φ)) = mx * x + (-(mx * qx)) by
        dsimp [mx]; linarith, max_self, zero_pow two_ne_zero, sub_zero]
  simp_rw [hinner]
  rw [intervalIntegral.integral_div, integral_max_affine_zero_sq (mul_ne_zero htan.ne' hcb.ne'),
    show mx * qx + (-(mx * qx)) = 0 by ring,
    show mx * x1 + (-(mx * qx)) = a * t * gFactor s d a c dz φ β nx nz mz by
      have hd := nx_succ_mul_sub_pyramidQ_zero (s := s) (d := d) (a := a) (c := c) (dz := dz)
        (φ := φ) (β := β) (nx := nx) (nz := nz) (mz := mz) ha.ne' hmz hdz hcosβ hcosφβ
      rw [show mx * x1 + (-(mx * qx)) = mx * (x1 - qx) by ring, hd]
      dsimp [mx]; field_simp [hcosβ, hcosφβ],
    max_self, zero_pow (by norm_num), sub_zero, max_eq_left (mul_nonneg (mul_pos ha htan).le hg),
    abs_of_nonneg (mul_nonneg (mul_nonneg (div_pos htan hsin).le hcb_inv.le) (pow_nonneg hg 3))]
  field_simp [htan.ne', hsin.ne', hcosβ, hcosφβ]; ring

end Tetrahedron3D

/-! ### Prismatoid algebra chain and difference of tetrahedra -/

section PrismatoidAndDifference

private lemma rayY_diff_eq_gFactor {s d a c dz φ β₁ β₂ : ℝ} {nx nz mz : ℤ}
    (ha : a ≠ 0) (htan : tanAlpha s d dz mz ≠ 0) (hsin : Real.sin φ ≠ 0)
    (hcosφ₁ : Real.cos (φ - β₁) ≠ 0) (hcosφ₂ : Real.cos (φ - β₂) ≠ 0) :
    rayY s φ β₂ (((nx : ℝ) + 1) * a) - rayY s φ β₁ (((nx : ℝ) + 1) * a) =
      (a / Real.sin φ) *
        (gFactor s d a c dz φ β₂ nx nz mz - gFactor s d a c dz φ β₁ nx nz mz) := by
  have h1 := top_sub_planeZ_rayY_nx_succ (β := β₁) (s := s) (d := d) (a := a) (c := c)
    (dz := dz) (φ := φ) (nx := nx) (nz := nz) (mz := mz) ha htan hcosφ₁
  have h2 := top_sub_planeZ_rayY_nx_succ (β := β₂) (s := s) (d := d) (a := a) (c := c)
    (dz := dz) (φ := φ) (nx := nx) (nz := nz) (mz := mz) ha htan hcosφ₂
  rw [planeZ_def] at h1 h2; field_simp [hsin]; exact mul_left_cancel₀ htan (by linarith)

private lemma rayY_diff_eq_fFactor {s d a c dz φ β₁ β₂ : ℝ} {nx nz mz : ℤ}
    (ha : a ≠ 0) (htan : tanAlpha s d dz mz ≠ 0) (hsin : Real.sin φ ≠ 0)
    (hcosφ₁ : Real.cos (φ - β₁) ≠ 0) (hcosφ₂ : Real.cos (φ - β₂) ≠ 0) :
    rayY s φ β₂ ((nx : ℝ) * a) - rayY s φ β₁ ((nx : ℝ) * a) =
      (a / Real.sin φ) *
        (fFactor s d a c dz φ β₂ nx nz mz - fFactor s d a c dz φ β₁ nx nz mz) := by
  have h := rayY_diff_eq_gFactor (nx := nx - 1) (s := s) (d := d) (a := a) (c := c) (dz := dz)
    (φ := φ) (β₁ := β₁) (β₂ := β₂) (nz := nz) (mz := mz) ha htan hsin hcosφ₁ hcosφ₂
  rw [gFactor_sub_one_eq_fFactor, gFactor_sub_one_eq_fFactor] at h
  simpa only [Int.cast_sub, Int.cast_one, sub_add_cancel] using h

/-- Prismatoid edge-length sum from Appendix A.2 (Simpson's formula on front/rear trapezoids). -/
def prismatoidEdgeVol (s d a c dz φ β₁ β₂ : ℝ) (nx nz mz : ℤ) : ℝ :=
  let h : ℝ → ℝ → ℝ := fun β x ↦ ((nz : ℝ) + 1) * c - planeZ s d dz φ mz x (rayY s φ β x)
  let x₀ := (nx : ℝ) * a; let x₁ := ((nx : ℝ) + 1) * a
  let hm₁ := (h β₁ x₁ + h β₂ x₁) / 2; let hm₀ := (h β₁ x₀ + h β₂ x₀) / 2
  let vw₁ := rayY s φ β₂ x₁ - rayY s φ β₁ x₁; let vw₀ := rayY s φ β₂ x₀ - rayY s φ β₁ x₀
  (a / 6) * |2 * hm₁ * vw₁ + hm₁ * vw₀ + hm₀ * vw₁ + 2 * hm₀ * vw₀|

theorem prismatoidEdgeVol_def (s d a c dz φ β₁ β₂ : ℝ) (nx nz mz : ℤ) :
    prismatoidEdgeVol s d a c dz φ β₁ β₂ nx nz mz =
      let h : ℝ → ℝ → ℝ := fun β x ↦ ((nz : ℝ) + 1) * c - planeZ s d dz φ mz x (rayY s φ β x)
      let x₀ := (nx : ℝ) * a; let x₁ := ((nx : ℝ) + 1) * a
      let hm₁ := (h β₁ x₁ + h β₂ x₁) / 2; let hm₀ := (h β₁ x₀ + h β₂ x₀) / 2
      let vw₁ := rayY s φ β₂ x₁ - rayY s φ β₁ x₁; let vw₀ := rayY s φ β₂ x₀ - rayY s φ β₁ x₀
      (a / 6) * |2 * hm₁ * vw₁ + hm₁ * vw₀ + hm₀ * vw₁ + 2 * hm₀ * vw₀| := by rfl

/-- Appendix A.2 prismatoid reduction from `prismatoidEdgeVol` to `(f₁² + f₁ g₁ + g₁²) -
(f₂² + f₂ g₂ + g₂²)`. -/
theorem prismatoid_step1_eq_step2 {s d a c dz φ β₁ β₂ : ℝ} {nx nz mz : ℤ}
    (ha : 0 < a) (htan : tanAlpha s d dz mz ≠ 0) (hsin : Real.sin φ ≠ 0)
    (hcosφ₁ : Real.cos (φ - β₁) ≠ 0) (hcosφ₂ : Real.cos (φ - β₂) ≠ 0) :
    let g₁ := gFactor s d a c dz φ β₁ nx nz mz; let f₁ := fFactor s d a c dz φ β₁ nx nz mz
    let g₂ := gFactor s d a c dz φ β₂ nx nz mz; let f₂ := fFactor s d a c dz φ β₂ nx nz mz
    prismatoidEdgeVol s d a c dz φ β₁ β₂ nx nz mz =
      (1 / 6) * a ^ 3 * |(tanAlpha s d dz mz / Real.sin φ) *
        ((f₁ ^ 2 + f₁ * g₁ + g₁ ^ 2) - (f₂ ^ 2 + f₂ * g₂ + g₂ ^ 2))| := by
  intro g₁ f₁ g₂ f₂; rw [prismatoidEdgeVol_def]; dsimp only
  set t := tanAlpha s d dz mz
  rw [top_sub_planeZ_rayY_nx_succ ha.ne' htan hcosφ₁,
    top_sub_planeZ_rayY_nx_succ ha.ne' htan hcosφ₂,
    top_sub_planeZ_rayY_nx ha.ne' htan hcosφ₁, top_sub_planeZ_rayY_nx ha.ne' htan hcosφ₂,
    rayY_diff_eq_gFactor ha.ne' htan hsin hcosφ₁ hcosφ₂,
    rayY_diff_eq_fFactor ha.ne' htan hsin hcosφ₁ hcosφ₂,
    show 2 * ((a * t * g₁ + a * t * g₂) / 2) * ((a / Real.sin φ) * (g₂ - g₁)) +
        ((a * t * g₁ + a * t * g₂) / 2) * ((a / Real.sin φ) * (f₂ - f₁)) +
        ((a * t * f₁ + a * t * f₂) / 2) * ((a / Real.sin φ) * (g₂ - g₁)) +
        2 * ((a * t * f₁ + a * t * f₂) / 2) * ((a / Real.sin φ) * (f₂ - f₁)) =
      -(a ^ 2 * ((t / Real.sin φ) * ((f₁ ^ 2 + f₁ * g₁ + g₁ ^ 2) - (f₂ ^ 2 + f₂ * g₂ + g₂ ^ 2))))
      by field_simp [hsin]; ring,
    abs_neg, abs_mul, abs_of_pos (sq_pos_of_pos ha)]; ring

/-- Appendix A.2 prismatoid reduction from `(f₁² + f₁ g₁ + g₁²) - (f₂² + f₂ g₂ + g₂²)` to
`(cos(φ - β₁) / cos β₁) * (g₁³ - f₁³) - (cos(φ - β₂) / cos β₂) * (g₂³ - f₂³)`. -/
theorem prismatoid_step2_eq_step3 {s d a c dz φ β₁ β₂ : ℝ} {nx nz mz : ℤ}
    (ha : a ≠ 0) (hcos₁ : Real.cos β₁ ≠ 0) (hcos₂ : Real.cos β₂ ≠ 0)
    (hcosφ₁ : Real.cos (φ - β₁) ≠ 0) (hcosφ₂ : Real.cos (φ - β₂) ≠ 0) :
    let g₁ := gFactor s d a c dz φ β₁ nx nz mz; let f₁ := fFactor s d a c dz φ β₁ nx nz mz
    let g₂ := gFactor s d a c dz φ β₂ nx nz mz; let f₂ := fFactor s d a c dz φ β₂ nx nz mz
    (1 / 6) * a ^ 3 * |(tanAlpha s d dz mz / Real.sin φ) *
        ((f₁ ^ 2 + f₁ * g₁ + g₁ ^ 2) - (f₂ ^ 2 + f₂ * g₂ + g₂ ^ 2))| =
      (1 / 6) * a ^ 3 * |(tanAlpha s d dz mz / Real.sin φ) *
        ((Real.cos (φ - β₁) / Real.cos β₁) * (g₁ ^ 3 - f₁ ^ 3) -
          (Real.cos (φ - β₂) / Real.cos β₂) * (g₂ ^ 3 - f₂ ^ 3))| := by
  intro g₁ f₁ g₂ f₂
  have hfac : ∀ β : ℝ, Real.cos β ≠ 0 → Real.cos (φ - β) ≠ 0 →
      let g := gFactor s d a c dz φ β nx nz mz; let f := fFactor s d a c dz φ β nx nz mz
      (Real.cos (φ - β) / Real.cos β) * (g ^ 3 - f ^ 3) = f ^ 2 + f * g + g ^ 2 := fun β hc hcp ↦ by
    dsimp only; rw [show gFactor s d a c dz φ β nx nz mz ^ 3 - fFactor s d a c dz φ β nx nz mz ^ 3 =
        (gFactor s d a c dz φ β nx nz mz - fFactor s d a c dz φ β nx nz mz) *
          (fFactor s d a c dz φ β nx nz mz ^ 2 +
            fFactor s d a c dz φ β nx nz mz * gFactor s d a c dz φ β nx nz mz +
            gFactor s d a c dz φ β nx nz mz ^ 2) by ring,
      gFactor_sub_fFactor ha]; field_simp [hc, hcp]
  rw [hfac β₁ hcos₁ hcosφ₁, hfac β₂ hcos₂ hcosφ₂]

/-- Complete prismatoid volume chain from edge lengths to the cubic `(g³ - f³)` difference. -/
theorem prismatoid_vol_eq {s d a c dz φ β₁ β₂ : ℝ} {nx nz mz : ℤ}
    (ha : 0 < a) (htan : tanAlpha s d dz mz ≠ 0) (hsin : Real.sin φ ≠ 0)
    (hcos₁ : Real.cos β₁ ≠ 0) (hcos₂ : Real.cos β₂ ≠ 0)
    (hcosφ₁ : Real.cos (φ - β₁) ≠ 0) (hcosφ₂ : Real.cos (φ - β₂) ≠ 0) :
    prismatoidEdgeVol s d a c dz φ β₁ β₂ nx nz mz =
      (1 / 6) * a ^ 3 * |(tanAlpha s d dz mz / Real.sin φ) *
        ((Real.cos (φ - β₁) / Real.cos β₁) *
            (gFactor s d a c dz φ β₁ nx nz mz ^ 3 - fFactor s d a c dz φ β₁ nx nz mz ^ 3) -
          (Real.cos (φ - β₂) / Real.cos β₂) *
            (gFactor s d a c dz φ β₂ nx nz mz ^ 3 - fFactor s d a c dz φ β₂ nx nz mz ^ 3))| :=
  (prismatoid_step1_eq_step2 ha htan hsin hcosφ₁ hcosφ₂).trans
    (prismatoid_step2_eq_step3 ha.ne' hcos₁ hcos₂ hcosφ₁ hcosφ₂)

/-- Difference-of-tetrahedra volume formula when both rays intersect only the front voxel face. -/
theorem diffTetrahedra_vol_eq {s d a c dz φ β₁ β₂ : ℝ} {nx nz mz : ℤ}
    (ha : 0 < a) (htan : 0 < tanAlpha s d dz mz) (hsin : 0 < Real.sin φ)
    (hcb₁ : 0 < Real.cos (φ - β₁) / Real.cos β₁) (hcb₂ : 0 < Real.cos (φ - β₂) / Real.cos β₂)
    (hg₁ : 0 ≤ gFactor s d a c dz φ β₁ nx nz mz) (hg₂ : 0 ≤ gFactor s d a c dz φ β₂ nx nz mz) :
    abs ((1 / 6 : ℝ) * a ^ 3 * |(tanAlpha s d dz mz / Real.sin φ) *
          (Real.cos (φ - β₁) / Real.cos β₁) * gFactor s d a c dz φ β₁ nx nz mz ^ 3| -
        (1 / 6 : ℝ) * a ^ 3 * |(tanAlpha s d dz mz / Real.sin φ) *
          (Real.cos (φ - β₂) / Real.cos β₂) * gFactor s d a c dz φ β₂ nx nz mz ^ 3|) =
      (1 / 6 : ℝ) * a ^ 3 * |(tanAlpha s d dz mz / Real.sin φ) *
        ((Real.cos (φ - β₁) / Real.cos β₁) * gFactor s d a c dz φ β₁ nx nz mz ^ 3 -
          (Real.cos (φ - β₂) / Real.cos β₂) * gFactor s d a c dz φ β₂ nx nz mz ^ 3)| := by
  set t := tanAlpha s d dz mz / Real.sin φ
  set c₁ := Real.cos (φ - β₁) / Real.cos β₁; set c₂ := Real.cos (φ - β₂) / Real.cos β₂
  set g₁ := gFactor s d a c dz φ β₁ nx nz mz; set g₂ := gFactor s d a c dz φ β₂ nx nz mz
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (div_pos htan hsin).le hcb₁.le) (pow_nonneg hg₁ 3)),
    abs_of_nonneg (mul_nonneg (mul_nonneg (div_pos htan hsin).le hcb₂.le) (pow_nonneg hg₂ 3)),
    show (1 / 6 : ℝ) * a ^ 3 * (t * c₁ * g₁ ^ 3) - (1 / 6 : ℝ) * a ^ 3 * (t * c₂ * g₂ ^ 3) =
      ((1 / 6 : ℝ) * a ^ 3) * (t * (c₁ * g₁ ^ 3 - c₂ * g₂ ^ 3)) by ring,
    abs_mul, abs_of_pos (mul_pos (by norm_num) (pow_pos ha 3))]

end PrismatoidAndDifference


end Papers.arxiv_2511_12235
