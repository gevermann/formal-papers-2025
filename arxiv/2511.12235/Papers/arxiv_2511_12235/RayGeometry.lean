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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Cone-Beam X-Ray Source, Flat-Panel Detector, Ray, and Voxel Geometry

Three-dimensional and two-dimensional Euclidean geometry of a rotating cone-beam computed
tomography gantry with a point X-ray source, a flat-panel rectangular detector array, parametric
detector-corner rays, orthorhombic 3D voxels and 2D pixels, and top-view angular coordinates for
detector corners and voxel vertices.

## Main declarations

- **Rotations, source positions, detector corners, and parametric rays**:
  `rotZ3D`, `norm_rotZ3D`, `dist_rotZ3D`,
  `Papers.arxiv_2511_12235.sourcePos3D`, `Papers.arxiv_2511_12235.sourcePos2D`,
  `Papers.arxiv_2511_12235.detectorCornerInit3D`, `Papers.arxiv_2511_12235.detectorCorner3D`,
  `Papers.arxiv_2511_12235.detectorRay3D`, `Papers.arxiv_2511_12235.detectorRay3D_zero`,
  `Papers.arxiv_2511_12235.detectorRay3D_neg_one`, `Papers.arxiv_2511_12235.detectorRay2D`,
  `Papers.arxiv_2511_12235.detectorRay2D_zero`.
- **Detector top-view angle and horizontal ray length**:
  `Papers.arxiv_2511_12235.detectorAngle`, `Papers.arxiv_2511_12235.detectorAngle_mem_Ioo`,
  `Papers.arxiv_2511_12235.cos_detectorAngle_pos`, `Papers.arxiv_2511_12235.tan_detectorAngle`,
  `Papers.arxiv_2511_12235.detectorAngle_strictMono_my`,
  `detectorRayHorizLen`, `detectorRayHorizLen_eq_div_cos`,
  `detectorRay3D_eq_angular`, `detectorRay2D_eq_angular`.
- **General trajectory coordinate and angular identities**:
  `trajectoryPoint3D`, `detectorRay3D_eq_trajectoryPoint3D`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_z_eq_of_x`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_z_eq_of_y`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_z_eq_plane_expanded`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_z_eq_plane`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_x_eq_of_z`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_x_eq_of_y_z`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_y_eq_of_z`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_y_eq_of_x_z`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_x_eq_neg_sin_add_cot`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_x_eq_sub_cot`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_y_eq_sin_add_tan`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_y_eq_sub_tan`,
  `Papers.arxiv_2511_12235.tan_sub_eq_of_trajectoryPoint3D`,
  `Papers.arxiv_2511_12235.cot_sub_eq_of_trajectoryPoint3D`,
  `Papers.arxiv_2511_12235.tan_eq_of_trajectoryPoint3D`.
- **Orthorhombic voxels, pixels, vertices, and top-view vertex angles**:
  `Papers.arxiv_2511_12235.voxel3D`, `Papers.arxiv_2511_12235.measurableSet_voxel3D`,
  `Papers.arxiv_2511_12235.volume_voxel3D`, `Papers.arxiv_2511_12235.volume_real_voxel3D`,
  `Papers.arxiv_2511_12235.voxel2D`, `Papers.arxiv_2511_12235.measurableSet_voxel2D`,
  `Papers.arxiv_2511_12235.volume_voxel2D`, `Papers.arxiv_2511_12235.volume_real_voxel2D`,
  `Papers.arxiv_2511_12235.voxelVertex2D`, `Papers.arxiv_2511_12235.voxelVertex2D_mem_voxel2D`,
  `Papers.arxiv_2511_12235.voxelVertex3D`, `Papers.arxiv_2511_12235.voxelVertex3D_mem_voxel3D`,
  `Papers.arxiv_2511_12235.pointTopAngle`, `Papers.arxiv_2511_12235.sin_sub_pointTopAngle`,
  `cos_sub_pointTopAngle`, `tan_sub_pointTopAngle`,
  `cot_sub_pointTopAngle`, `inv_tan_sub_pointTopAngle`,
  `Papers.arxiv_2511_12235.cot_sub_pointTopAngle_sub_add`,
  `Papers.arxiv_2511_12235.sin_pointTopAngle_sub_add`,
  `Papers.arxiv_2511_12235.sin_mul_sub_eq_of_pointTopAngle_add`,
  `Papers.arxiv_2511_12235.cos_mul_sub_left_eq_of_pointTopAngle_add`,
  `Papers.arxiv_2511_12235.cos_mul_sub_right_eq_of_pointTopAngle_add`,
  `Papers.arxiv_2511_12235.vertexAngle`,
  `Papers.arxiv_2511_12235.tan_vertexAngle_zero`, `Papers.arxiv_2511_12235.tan_vertexAngle_one`,
  `tan_vertexAngle_two`, `tan_vertexAngle_three`,
  `Papers.arxiv_2511_12235.cot_sub_vertexAngle_zero_sub_one`,
  `Papers.arxiv_2511_12235.sin_mul_sub_ny_eq_vertexAngle`,
  `Papers.arxiv_2511_12235.cos_mul_sub_nx_eq_vertexAngle`,
  `Papers.arxiv_2511_12235.cos_mul_sub_nx_succ_eq_vertexAngle`.

## Source correspondence

Formalizes Section III.A (`Notation and Setup`) and Appendix A.1 (`Fundamental relations`) of
`arXiv:2511.12235v1`:
- `\label{eq:z rotation}`: `Papers.arxiv_2511_12235.detectorRay3D`,
  `Papers.arxiv_2511_12235.detectorRay3D_zero`, `Papers.arxiv_2511_12235.detectorRay3D_neg_one`.
- `\label{eq:beta_computation}` and angular ray parameterization:
  `Papers.arxiv_2511_12235.detectorAngle`, `Papers.arxiv_2511_12235.tan_detectorAngle`,
  `detectorRayHorizLen`, `detectorRayHorizLen_eq_div_cos`,
  `Papers.arxiv_2511_12235.detectorRay3D_eq_angular`.
- `\label{eq:z expr 1}` and $\beta$-independent $z$-plane relation:
  `Papers.arxiv_2511_12235.trajectoryPoint3D_z_eq_of_x`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_z_eq_of_y`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_z_eq_plane_expanded`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_z_eq_plane`.
- `\label{eq:x expr 1}`, `\label{eq:tan beta}`:
  `Papers.arxiv_2511_12235.trajectoryPoint3D_x_eq_of_z`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_x_eq_of_y_z`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_y_eq_of_z`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_y_eq_of_x_z`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_x_eq_neg_sin_add_cot`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_x_eq_sub_cot`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_y_eq_sin_add_tan`,
  `Papers.arxiv_2511_12235.trajectoryPoint3D_y_eq_sub_tan`,
  `Papers.arxiv_2511_12235.tan_sub_eq_of_trajectoryPoint3D`,
  `Papers.arxiv_2511_12235.tan_eq_of_trajectoryPoint3D`.
- `\label{eq:gamma_computation}`, `\label{eq:cos phi nx1 a}`:
  `Papers.arxiv_2511_12235.tan_vertexAngle_zero`, `Papers.arxiv_2511_12235.tan_vertexAngle_one`,
  `tan_vertexAngle_two`, `tan_vertexAngle_three`,
  `Papers.arxiv_2511_12235.cot_sub_vertexAngle_zero_sub_one`,
  `Papers.arxiv_2511_12235.sin_mul_sub_ny_eq_vertexAngle`,
  `Papers.arxiv_2511_12235.cos_mul_sub_nx_eq_vertexAngle`,
  `Papers.arxiv_2511_12235.cos_mul_sub_nx_succ_eq_vertexAngle` (together with horizontal-pair
  generalizations covering both bottom and top voxel edges).

## Formalization Notes

- Clerical subscript note (`arXiv:2511.12235v1`, Appendix A.1): the
  numerator factor is typeset as `\cos(\varphi - \gamma_{\mathbf{n},s,\phi})` with subscript `s`
  in place of `2`; the intended second-vertex angle `\gamma_{\mathbf{n},2,\phi}` (matching its
  application in Section III.C) is formalized in
  `Papers.arxiv_2511_12235.cos_mul_sub_nx_succ_eq_vertexAngle`.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2511_12235

open MeasureTheory Set
open scoped ENNReal Real

/-! ### Rotations, point source, detector corners, and parametric rays -/

section RotationsAndRays

/-- Counterclockwise rotation of `p : EuclideanSpace ℝ (Fin 3)` by angle `φ` around the `z`-axis. -/
def rotZ3D (φ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p 0 * Real.cos φ - p 1 * Real.sin φ,
    p 0 * Real.sin φ + p 1 * Real.cos φ, p 2]

theorem rotZ3D_def (φ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotZ3D φ p = WithLp.toLp 2 ![p 0 * Real.cos φ - p 1 * Real.sin φ,
      p 0 * Real.sin φ + p 1 * Real.cos φ, p 2] := rfl
@[simp, grind =] theorem rotZ3D_apply_zero (φ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotZ3D φ p 0 = p 0 * Real.cos φ - p 1 * Real.sin φ := rfl
@[simp, grind =] theorem rotZ3D_apply_one (φ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotZ3D φ p 1 = p 0 * Real.sin φ + p 1 * Real.cos φ := rfl
@[simp, grind =] theorem rotZ3D_apply_two (φ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotZ3D φ p 2 = p 2 := rfl

/-- Rotation around the `z`-axis by angle `0` is the identity on `EuclideanSpace ℝ (Fin 3)`. -/
@[simp] theorem rotZ3D_zero (p : EuclideanSpace ℝ (Fin 3)) : rotZ3D 0 p = p := by
  ext i; fin_cases i <;> simp

/-- Successive rotations around the `z`-axis add their angles. -/
theorem rotZ3D_add_angle (φ₁ φ₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotZ3D (φ₁ + φ₂) p = rotZ3D φ₁ (rotZ3D φ₂ p) := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, rotZ3D_apply_zero, rotZ3D_apply_one, Real.cos_add,
      Real.sin_add]; ring
  · simp only [Fin.mk_one, Fin.isValue, rotZ3D_apply_one, rotZ3D_apply_zero, Real.sin_add,
      Real.cos_add]; ring
  · rfl

/-- Rotation around the `z`-axis preserves the Euclidean norm on `EuclideanSpace ℝ (Fin 3)`. -/
@[simp] theorem norm_rotZ3D (φ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ‖rotZ3D φ p‖ = ‖p‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_three, Fin.isValue, rotZ3D_apply_zero, rotZ3D_apply_one,
    rotZ3D_apply_two, Real.norm_eq_abs, sq_abs]
  calc (p 0 * Real.cos φ - p 1 * Real.sin φ) ^ 2 +
        (p 0 * Real.sin φ + p 1 * Real.cos φ) ^ 2 + p 2 ^ 2
      = (p 0 ^ 2 + p 1 ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + p 2 ^ 2 := by ring
    _ = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring

/-- Rotation around the `z`-axis commutes with vector subtraction. -/
theorem rotZ3D_sub (φ : ℝ) (p q : EuclideanSpace ℝ (Fin 3)) :
    rotZ3D φ (p - q) = rotZ3D φ p - rotZ3D φ q := by
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.sub_apply,
      rotZ3D_apply_zero, rotZ3D_apply_one, rotZ3D_apply_two] <;> ring

/-- Rotation around the `z`-axis preserves Euclidean distance on `EuclideanSpace ℝ (Fin 3)`. -/
@[simp] theorem dist_rotZ3D (φ : ℝ) (p q : EuclideanSpace ℝ (Fin 3)) :
    dist (rotZ3D φ p) (rotZ3D φ q) = dist p q := by
  rw [dist_eq_norm, ← rotZ3D_sub, norm_rotZ3D, ← dist_eq_norm]

/-- Position `(s cos φ, s sin φ, 0)` of the point X-ray source in `ℝ³` at radius `s` and angle
`φ`. -/
def sourcePos3D (s φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![s * Real.cos φ, s * Real.sin φ, 0]

theorem sourcePos3D_def (s φ : ℝ) :
    sourcePos3D s φ = WithLp.toLp 2 ![s * Real.cos φ, s * Real.sin φ, 0] := rfl
@[simp, grind =] theorem sourcePos3D_apply_zero (s φ : ℝ) : sourcePos3D s φ 0 = s * Real.cos φ :=
  rfl
@[simp, grind =] theorem sourcePos3D_apply_one (s φ : ℝ) : sourcePos3D s φ 1 = s * Real.sin φ :=
  rfl
@[simp, grind =] theorem sourcePos3D_apply_two (s φ : ℝ) : sourcePos3D s φ 2 = 0 := rfl

/-- The rotated 3D source position equals `rotZ3D φ` applied to the initial source `(s, 0, 0)`. -/
theorem sourcePos3D_eq_rotZ3D (s φ : ℝ) :
    sourcePos3D s φ = rotZ3D φ (WithLp.toLp 2 ![s, 0, 0]) := by
  ext i; fin_cases i <;> simp

/-- The Euclidean norm of `sourcePos3D s φ` is `|s|`. -/
@[simp] theorem norm_sourcePos3D (s φ : ℝ) : ‖sourcePos3D s φ‖ = |s| := by
  rw [sourcePos3D_eq_rotZ3D, norm_rotZ3D, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, Real.sqrt_sq_eq_abs]

/-- Position `(s cos φ, s sin φ)` of the point X-ray source in `ℝ²` at radius `s` and angle `φ`. -/
def sourcePos2D (s φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![s * Real.cos φ, s * Real.sin φ]

theorem sourcePos2D_def (s φ : ℝ) :
    sourcePos2D s φ = WithLp.toLp 2 ![s * Real.cos φ, s * Real.sin φ] := rfl
@[simp, grind =] theorem sourcePos2D_apply_zero (s φ : ℝ) : sourcePos2D s φ 0 = s * Real.cos φ :=
  rfl
@[simp, grind =] theorem sourcePos2D_apply_one (s φ : ℝ) : sourcePos2D s φ 1 = s * Real.sin φ :=
  rfl

/-- The Euclidean norm of `sourcePos2D s φ` is `|s|`. -/
@[simp] theorem norm_sourcePos2D (s φ : ℝ) : ‖sourcePos2D s φ‖ = |s| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Fin.isValue, sourcePos2D_apply_zero, sourcePos2D_apply_one,
    Real.norm_eq_abs, sq_abs]
  have h : (s * Real.cos φ) ^ 2 + (s * Real.sin φ) ^ 2 = s ^ 2 := by
    linear_combination s ^ 2 * Real.cos_sq_add_sin_sq φ
  rw [h, Real.sqrt_sq_eq_abs]

/-- Unrotated 3D flat-panel detector corner `(-d, my * dy, mz * dz)` indexed by `(my, mz) ∈ ℤ²`. -/
def detectorCornerInit3D (d dy dz : ℝ) (my mz : ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-d, my * dy, mz * dz]

theorem detectorCornerInit3D_def (d dy dz : ℝ) (my mz : ℤ) :
    detectorCornerInit3D d dy dz my mz = WithLp.toLp 2 ![-d, my * dy, mz * dz] := rfl
@[simp, grind =] theorem detectorCornerInit3D_apply_zero (d dy dz : ℝ) (my mz : ℤ) :
    detectorCornerInit3D d dy dz my mz 0 = -d := rfl
@[simp, grind =] theorem detectorCornerInit3D_apply_one (d dy dz : ℝ) (my mz : ℤ) :
    detectorCornerInit3D d dy dz my mz 1 = my * dy := rfl
@[simp, grind =] theorem detectorCornerInit3D_apply_two (d dy dz : ℝ) (my mz : ℤ) :
    detectorCornerInit3D d dy dz my mz 2 = mz * dz := rfl

/-- Position of the `(my, mz)` flat-panel detector corner in `ℝ³` after gantry rotation by `φ`. -/
def detectorCorner3D (d dy dz φ : ℝ) (my mz : ℤ) : EuclideanSpace ℝ (Fin 3) :=
  rotZ3D φ (detectorCornerInit3D d dy dz my mz)

theorem detectorCorner3D_def (d dy dz φ : ℝ) (my mz : ℤ) :
    detectorCorner3D d dy dz φ my mz = rotZ3D φ (detectorCornerInit3D d dy dz my mz) := rfl
@[simp, grind =] theorem detectorCorner3D_apply_zero (d dy dz φ : ℝ) (my mz : ℤ) :
    detectorCorner3D d dy dz φ my mz 0 = -d * Real.cos φ - my * dy * Real.sin φ := rfl
@[simp, grind =] theorem detectorCorner3D_apply_one (d dy dz φ : ℝ) (my mz : ℤ) :
    detectorCorner3D d dy dz φ my mz 1 = -d * Real.sin φ + my * dy * Real.cos φ := rfl
@[simp, grind =] theorem detectorCorner3D_apply_two (d dy dz φ : ℝ) (my mz : ℤ) :
    detectorCorner3D d dy dz φ my mz 2 = mz * dz := rfl

/-- Parametric 3D ray through the rotated source `sourcePos3D s φ` and the rotated detector corner
`detectorCorner3D d dy dz φ my mz` at parameter `lam : ℝ`. -/
def detectorRay3D (s d dy dz φ : ℝ) (my mz : ℤ) (lam : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![s * Real.cos φ + lam * ((s + d) * Real.cos φ + my * dy * Real.sin φ),
    s * Real.sin φ + lam * ((s + d) * Real.sin φ - my * dy * Real.cos φ),
    lam * (-(mz : ℝ) * dz)]

theorem detectorRay3D_def (s d dy dz φ : ℝ) (my mz : ℤ) (lam : ℝ) :
    detectorRay3D s d dy dz φ my mz lam =
      WithLp.toLp 2 ![s * Real.cos φ + lam * ((s + d) * Real.cos φ + my * dy * Real.sin φ),
        s * Real.sin φ + lam * ((s + d) * Real.sin φ - my * dy * Real.cos φ),
        lam * (-(mz : ℝ) * dz)] := rfl
@[simp, grind =] theorem detectorRay3D_apply_zero (s d dy dz φ : ℝ) (my mz : ℤ) (lam : ℝ) :
    detectorRay3D s d dy dz φ my mz lam 0 =
      s * Real.cos φ + lam * ((s + d) * Real.cos φ + my * dy * Real.sin φ) := rfl
@[simp, grind =] theorem detectorRay3D_apply_one (s d dy dz φ : ℝ) (my mz : ℤ) (lam : ℝ) :
    detectorRay3D s d dy dz φ my mz lam 1 =
      s * Real.sin φ + lam * ((s + d) * Real.sin φ - my * dy * Real.cos φ) := rfl
@[simp, grind =] theorem detectorRay3D_apply_two (s d dy dz φ : ℝ) (my mz : ℤ) (lam : ℝ) :
    detectorRay3D s d dy dz φ my mz lam 2 = lam * (-(mz : ℝ) * dz) := rfl

/-- At parameter `lam = 0`, `detectorRay3D` starts at the rotated X-ray source `sourcePos3D s φ`. -/
@[simp] theorem detectorRay3D_zero (s d dy dz φ : ℝ) (my mz : ℤ) :
    detectorRay3D s d dy dz φ my mz 0 = sourcePos3D s φ := by
  ext i; fin_cases i <;> simp

/-- At parameter `lam = -1`, `detectorRay3D` reaches `detectorCorner3D d dy dz φ my mz`. -/
@[simp] theorem detectorRay3D_neg_one (s d dy dz φ : ℝ) (my mz : ℤ) :
    detectorRay3D s d dy dz φ my mz (-1) = detectorCorner3D d dy dz φ my mz := by
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, detectorRay3D_apply_zero,
      detectorRay3D_apply_one, detectorRay3D_apply_two, detectorCorner3D_apply_zero,
      detectorCorner3D_apply_one, detectorCorner3D_apply_two] <;> ring

/-- Vector-line decomposition of `detectorRay3D` in terms of `sourcePos3D` and
`detectorCorner3D`. -/
theorem detectorRay3D_eq_source_add_smul (s d dy dz φ : ℝ) (my mz : ℤ) (lam : ℝ) :
    detectorRay3D s d dy dz φ my mz lam =
      sourcePos3D s φ + lam • (sourcePos3D s φ - detectorCorner3D d dy dz φ my mz) := by
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, detectorRay3D_apply_zero,
      detectorRay3D_apply_one, detectorRay3D_apply_two, sourcePos3D_apply_zero,
      sourcePos3D_apply_one, sourcePos3D_apply_two, detectorCorner3D_apply_zero,
      detectorCorner3D_apply_one, detectorCorner3D_apply_two] <;> ring

/-- Parametric 2D ray through `sourcePos2D s φ` and the `my`-th planar detector corner. -/
def detectorRay2D (s d dy φ : ℝ) (my : ℤ) (lam : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![s * Real.cos φ + lam * ((s + d) * Real.cos φ + my * dy * Real.sin φ),
    s * Real.sin φ + lam * ((s + d) * Real.sin φ - my * dy * Real.cos φ)]

theorem detectorRay2D_def (s d dy φ : ℝ) (my : ℤ) (lam : ℝ) :
    detectorRay2D s d dy φ my lam =
      WithLp.toLp 2 ![s * Real.cos φ + lam * ((s + d) * Real.cos φ + my * dy * Real.sin φ),
        s * Real.sin φ + lam * ((s + d) * Real.sin φ - my * dy * Real.cos φ)] := rfl

@[simp, grind =] theorem detectorRay2D_apply_zero (s d dy φ : ℝ) (my : ℤ) (lam : ℝ) :
    detectorRay2D s d dy φ my lam 0 =
      s * Real.cos φ + lam * ((s + d) * Real.cos φ + my * dy * Real.sin φ) := rfl

@[simp, grind =] theorem detectorRay2D_apply_one (s d dy φ : ℝ) (my : ℤ) (lam : ℝ) :
    detectorRay2D s d dy φ my lam 1 =
      s * Real.sin φ + lam * ((s + d) * Real.sin φ - my * dy * Real.cos φ) := rfl

/-- At parameter `lam = 0`, `detectorRay2D` starts at `sourcePos2D s φ`. -/
@[simp] theorem detectorRay2D_zero (s d dy φ : ℝ) (my : ℤ) :
    detectorRay2D s d dy φ my 0 = sourcePos2D s φ := by
  ext i; fin_cases i <;> simp

/-- The `x`-coordinate of `detectorRay3D` agrees with that of `detectorRay2D`. -/
theorem detectorRay3D_zero_eq_detectorRay2D (s d dy dz φ : ℝ) (my mz : ℤ) (lam : ℝ) :
    detectorRay3D s d dy dz φ my mz lam 0 = detectorRay2D s d dy φ my lam 0 := rfl

/-- The `y`-coordinate of `detectorRay3D` agrees with that of `detectorRay2D`. -/
theorem detectorRay3D_one_eq_detectorRay2D (s d dy dz φ : ℝ) (my mz : ℤ) (lam : ℝ) :
    detectorRay3D s d dy dz φ my mz lam 1 = detectorRay2D s d dy φ my lam 1 := rfl

end RotationsAndRays

/-! ### Detector top-view angle and horizontal ray length -/

section DetectorAngle

/-- Top-view angle `β_{my} ∈ (-π / 2, π / 2)` enclosed by the central source-to-origin ray and the
ray from the source to the `my`-th detector column. -/
def detectorAngle (s d dy : ℝ) (my : ℤ) : ℝ :=
  Real.arctan ((my * dy) / (s + d))

theorem detectorAngle_def (s d dy : ℝ) (my : ℤ) :
    detectorAngle s d dy my = Real.arctan ((my * dy) / (s + d)) := rfl

/-- Every detector top-view angle lies strictly in `(-π / 2, π / 2)`. -/
theorem detectorAngle_mem_Ioo (s d dy : ℝ) (my : ℤ) :
    detectorAngle s d dy my ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  Real.arctan_mem_Ioo _

/-- The cosine of any detector top-view angle is strictly positive. -/
theorem cos_detectorAngle_pos (s d dy : ℝ) (my : ℤ) :
    0 < Real.cos (detectorAngle s d dy my) :=
  Real.cos_arctan_pos _

/-- The cosine of any detector top-view angle is nonzero. -/
theorem cos_detectorAngle_ne_zero (s d dy : ℝ) (my : ℤ) :
    Real.cos (detectorAngle s d dy my) ≠ 0 :=
  (cos_detectorAngle_pos s d dy my).ne'

/-- Tangent formula `tan β_{my} = (my * dy) / (s + d)` for the detector top-view angle. -/
@[simp, grind =] theorem tan_detectorAngle (s d dy : ℝ) (my : ℤ) :
    Real.tan (detectorAngle s d dy my) = (my * dy) / (s + d) :=
  Real.tan_arctan _

/-- For `0 < s + d` and `0 < dy`, `detectorAngle s d dy` is strictly increasing in `my`. -/
theorem detectorAngle_strictMono_my {s d dy : ℝ} (hsd : 0 < s + d) (hdy : 0 < dy) :
    StrictMono (detectorAngle s d dy) := by
  intro m₁ m₂ hm
  rw [detectorAngle_def, detectorAngle_def, Real.arctan_lt_arctan_iff]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Int.cast_lt.mpr hm) hdy) hsd

/-- Horizontal distance `L_m = √((s + d)² + (my * dy)²)` from the X-ray source to the `my`-th
detector column in the `(x, y)`-plane. -/
def detectorRayHorizLen (s d dy : ℝ) (my : ℤ) : ℝ :=
  Real.sqrt ((s + d) ^ 2 + (my * dy) ^ 2)

theorem detectorRayHorizLen_def (s d dy : ℝ) (my : ℤ) :
    detectorRayHorizLen s d dy my = Real.sqrt ((s + d) ^ 2 + (my * dy) ^ 2) := rfl

/-- `detectorRayHorizLen` is always nonnegative. -/
theorem detectorRayHorizLen_nonneg (s d dy : ℝ) (my : ℤ) :
    0 ≤ detectorRayHorizLen s d dy my :=
  Real.sqrt_nonneg _

/-- Whenever `s + d ≠ 0`, `detectorRayHorizLen s d dy my` is strictly positive. -/
theorem detectorRayHorizLen_pos {s d : ℝ} (hsd : s + d ≠ 0) (dy : ℝ) (my : ℤ) :
    0 < detectorRayHorizLen s d dy my :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hsd) (sq_nonneg _))

private lemma sqrt_one_add_detector_ratio_sq {s d : ℝ} (hsd : 0 < s + d) (dy : ℝ) (my : ℤ) :
    Real.sqrt (1 + ((my * dy) / (s + d)) ^ 2) = detectorRayHorizLen s d dy my / (s + d) := by
  have h1 : 1 + ((my * dy) / (s + d)) ^ 2 =
      ((s + d) ^ 2 + (my * dy) ^ 2) / (s + d) ^ 2 := by field_simp [hsd.ne']
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hsd.le, ← detectorRayHorizLen_def]

/-- For `0 < s + d`, `cos β_{my} = (s + d) / L_m`. -/
theorem cos_detectorAngle_eq_div {s d : ℝ} (hsd : 0 < s + d) (dy : ℝ) (my : ℤ) :
    Real.cos (detectorAngle s d dy my) = (s + d) / detectorRayHorizLen s d dy my := by
  rw [detectorAngle_def, Real.cos_arctan, sqrt_one_add_detector_ratio_sq hsd, one_div_div]

/-- For `0 < s + d`, `sin β_{my} = (my * dy) / L_m`. -/
theorem sin_detectorAngle_eq_div {s d : ℝ} (hsd : 0 < s + d) (dy : ℝ) (my : ℤ) :
    Real.sin (detectorAngle s d dy my) = (my * dy) / detectorRayHorizLen s d dy my := by
  have hL : detectorRayHorizLen s d dy my ≠ 0 := (detectorRayHorizLen_pos hsd.ne' dy my).ne'
  rw [detectorAngle_def, Real.sin_arctan, sqrt_one_add_detector_ratio_sq hsd]
  field_simp [hsd.ne', hL]

/-- For `0 < s + d`, the horizontal ray length satisfies `L_m = (s + d) / cos β_{my}`. -/
theorem detectorRayHorizLen_eq_div_cos {s d : ℝ} (hsd : 0 < s + d) (dy : ℝ) (my : ℤ) :
    detectorRayHorizLen s d dy my = (s + d) / Real.cos (detectorAngle s d dy my) := by
  have hL : detectorRayHorizLen s d dy my ≠ 0 := (detectorRayHorizLen_pos hsd.ne' dy my).ne'
  rw [cos_detectorAngle_eq_div hsd]
  field_simp [hsd.ne', hL]

/-- Angular parameterization of `detectorRay3D` in terms of `detectorRayHorizLen` and
`φ - detectorAngle s d dy my` when `0 < s + d`. -/
theorem detectorRay3D_eq_angular {s d : ℝ} (hsd : 0 < s + d) (dy dz φ : ℝ) (my mz : ℤ)
    (lam : ℝ) :
    detectorRay3D s d dy dz φ my mz lam =
      WithLp.toLp 2 ![s * Real.cos φ +
          lam * (detectorRayHorizLen s d dy my * Real.cos (φ - detectorAngle s d dy my)),
        s * Real.sin φ +
          lam * (detectorRayHorizLen s d dy my * Real.sin (φ - detectorAngle s d dy my)),
        lam * (-(mz : ℝ) * dz)] := by
  set L := detectorRayHorizLen s d dy my
  have hL : L ≠ 0 := (detectorRayHorizLen_pos hsd.ne' dy my).ne'
  have hcos : Real.cos (detectorAngle s d dy my) = (s + d) / L := cos_detectorAngle_eq_div hsd dy my
  have hsin : Real.sin (detectorAngle s d dy my) = (my * dy) / L :=
    sin_detectorAngle_eq_div hsd dy my
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, detectorRay3D_apply_zero, Matrix.cons_val_zero,
      Real.cos_sub, hcos, hsin]
    field_simp [hL]
  · simp only [Fin.mk_one, Fin.isValue, detectorRay3D_apply_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Real.sin_sub, hcos, hsin]
    field_simp [hL]
  · rfl

/-- Angular parameterization of `detectorRay2D` in terms of `detectorRayHorizLen` and
`φ - detectorAngle s d dy my` when `0 < s + d`. -/
theorem detectorRay2D_eq_angular {s d : ℝ} (hsd : 0 < s + d) (dy φ : ℝ) (my : ℤ) (lam : ℝ) :
    detectorRay2D s d dy φ my lam =
      WithLp.toLp 2 ![s * Real.cos φ +
          lam * (detectorRayHorizLen s d dy my * Real.cos (φ - detectorAngle s d dy my)),
        s * Real.sin φ +
          lam * (detectorRayHorizLen s d dy my * Real.sin (φ - detectorAngle s d dy my))] := by
  have h3 := detectorRay3D_eq_angular hsd dy 0 φ my 0 lam
  ext i; fin_cases i
  · exact congr_fun (congr_arg WithLp.ofLp h3) 0
  · exact congr_fun (congr_arg WithLp.ofLp h3) 1

end DetectorAngle

/-! ### General trajectory point relations -/

section TrajectoryRelations

/-- Point along a 3D ray from `(s cos φ, s sin φ, 0)` with arbitrary top-view angle `β` and
detector row `mz` at parameter `lam : ℝ`. -/
def trajectoryPoint3D (s d dz φ β : ℝ) (mz : ℤ) (lam : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![s * Real.cos φ + lam * (((s + d) / Real.cos β) * Real.cos (φ - β)),
    s * Real.sin φ + lam * (((s + d) / Real.cos β) * Real.sin (φ - β)),
    lam * (-(mz : ℝ) * dz)]

theorem trajectoryPoint3D_def (s d dz φ β : ℝ) (mz : ℤ) (lam : ℝ) :
    trajectoryPoint3D s d dz φ β mz lam =
      WithLp.toLp 2 ![s * Real.cos φ + lam * (((s + d) / Real.cos β) * Real.cos (φ - β)),
        s * Real.sin φ + lam * (((s + d) / Real.cos β) * Real.sin (φ - β)),
        lam * (-(mz : ℝ) * dz)] := rfl

@[simp, grind =] theorem trajectoryPoint3D_apply_zero (s d dz φ β : ℝ) (mz : ℤ) (lam : ℝ) :
    trajectoryPoint3D s d dz φ β mz lam 0 =
      s * Real.cos φ + lam * (((s + d) / Real.cos β) * Real.cos (φ - β)) := rfl

@[simp, grind =] theorem trajectoryPoint3D_apply_one (s d dz φ β : ℝ) (mz : ℤ) (lam : ℝ) :
    trajectoryPoint3D s d dz φ β mz lam 1 =
      s * Real.sin φ + lam * (((s + d) / Real.cos β) * Real.sin (φ - β)) := rfl

@[simp, grind =] theorem trajectoryPoint3D_apply_two (s d dz φ β : ℝ) (mz : ℤ) (lam : ℝ) :
    trajectoryPoint3D s d dz φ β mz lam 2 = lam * (-(mz : ℝ) * dz) := rfl

/-- For `0 < s + d`, `detectorRay3D` specializes `trajectoryPoint3D` to `β = detectorAngle`. -/
theorem detectorRay3D_eq_trajectoryPoint3D {s d : ℝ} (hsd : 0 < s + d) (dy dz φ : ℝ) (my mz : ℤ)
    (lam : ℝ) :
    detectorRay3D s d dy dz φ my mz lam =
      trajectoryPoint3D s d dz φ (detectorAngle s d dy my) mz lam := by
  rw [detectorRay3D_eq_angular hsd, detectorRayHorizLen_eq_div_cos hsd, trajectoryPoint3D_def]

/-- Expression for `z` along a trajectory in terms of `s * cos φ - x` when `s + d ≠ 0`,
`cos β ≠ 0`, and `cos (φ - β) ≠ 0`. -/
theorem trajectoryPoint3D_z_eq_of_x {s d dz φ β : ℝ} {mz : ℤ} {lam : ℝ}
    (hsd : s + d ≠ 0) (hcosβ : Real.cos β ≠ 0) (hcosφβ : Real.cos (φ - β) ≠ 0) :
    trajectoryPoint3D s d dz φ β mz lam 2 =
      ((mz * dz) / (s + d)) * (Real.cos β / Real.cos (φ - β)) *
        (s * Real.cos φ - trajectoryPoint3D s d dz φ β mz lam 0) := by
  simp only [Fin.isValue, trajectoryPoint3D_apply_two, trajectoryPoint3D_apply_zero]
  field_simp [hsd, hcosβ, hcosφβ]
  ring

/-- Expression for `z` along a trajectory in terms of `s * sin φ - y` when `s + d ≠ 0`,
`cos β ≠ 0`, and `sin (φ - β) ≠ 0`. -/
theorem trajectoryPoint3D_z_eq_of_y {s d dz φ β : ℝ} {mz : ℤ} {lam : ℝ}
    (hsd : s + d ≠ 0) (hcosβ : Real.cos β ≠ 0) (hsinφβ : Real.sin (φ - β) ≠ 0) :
    trajectoryPoint3D s d dz φ β mz lam 2 =
      ((mz * dz) / (s + d)) * (Real.cos β / Real.sin (φ - β)) *
        (s * Real.sin φ - trajectoryPoint3D s d dz φ β mz lam 1) := by
  simp only [Fin.isValue, trajectoryPoint3D_apply_two, trajectoryPoint3D_apply_one]
  field_simp [hsd, hcosβ, hsinφβ]
  ring

private lemma cos_sub_mul_cos_add_sin_sub_mul_sin (φ β : ℝ) :
    Real.cos (φ - β) * Real.cos φ + Real.sin (φ - β) * Real.sin φ = Real.cos β := by
  calc Real.cos (φ - β) * Real.cos φ + Real.sin (φ - β) * Real.sin φ
      = Real.cos φ * Real.cos (φ - β) + Real.sin φ * Real.sin (φ - β) := by ring
    _ = Real.cos (φ - (φ - β)) := (Real.cos_sub φ (φ - β)).symm
    _ = Real.cos β := by ring_nf

/-- Expanded `β`-independent plane equation for `z` along a trajectory when `s + d ≠ 0` and
`cos β ≠ 0`. -/
theorem trajectoryPoint3D_z_eq_plane_expanded {s d dz φ β : ℝ} {mz : ℤ} {lam : ℝ}
    (hsd : s + d ≠ 0) (hcosβ : Real.cos β ≠ 0) :
    trajectoryPoint3D s d dz φ β mz lam 2 =
      ((s * Real.cos φ - trajectoryPoint3D s d dz φ β mz lam 0) * Real.cos φ +
        (s * Real.sin φ - trajectoryPoint3D s d dz φ β mz lam 1) * Real.sin φ) *
        ((mz * dz) / (s + d)) := by
  have h1 : (s * Real.cos φ - trajectoryPoint3D s d dz φ β mz lam 0) * Real.cos φ +
      (s * Real.sin φ - trajectoryPoint3D s d dz φ β mz lam 1) * Real.sin φ =
      -(lam * (((s + d) / Real.cos β) * Real.cos β)) := by
    simp only [Fin.isValue, trajectoryPoint3D_apply_zero, trajectoryPoint3D_apply_one]
    linear_combination -lam * ((s + d) / Real.cos β) * cos_sub_mul_cos_add_sin_sub_mul_sin φ β
  rw [h1, div_mul_cancel₀ _ hcosβ, trajectoryPoint3D_apply_two]
  field_simp [hsd]

/-- Simplified `β`-independent plane equation `z = (s - x cos φ - y sin φ) * (mz * dz / (s + d))`
along a trajectory when `s + d ≠ 0` and `cos β ≠ 0`. -/
theorem trajectoryPoint3D_z_eq_plane {s d dz φ β : ℝ} {mz : ℤ} {lam : ℝ}
    (hsd : s + d ≠ 0) (hcosβ : Real.cos β ≠ 0) :
    trajectoryPoint3D s d dz φ β mz lam 2 =
      (s - trajectoryPoint3D s d dz φ β mz lam 0 * Real.cos φ -
        trajectoryPoint3D s d dz φ β mz lam 1 * Real.sin φ) * ((mz * dz) / (s + d)) := by
  rw [trajectoryPoint3D_z_eq_plane_expanded hsd hcosβ]
  congr 1
  linear_combination s * Real.cos_sq_add_sin_sq φ

/-- Expression for `x` along a trajectory in terms of `z` when `mz ≠ 0` and `dz ≠ 0`. -/
theorem trajectoryPoint3D_x_eq_of_z {s d dz φ β : ℝ} {mz : ℤ} {lam : ℝ}
    (hmz : mz ≠ 0) (hdz : dz ≠ 0) :
    trajectoryPoint3D s d dz φ β mz lam 0 =
      s * Real.cos φ - (Real.cos (φ - β) / Real.cos β) * ((s + d) / (mz * dz)) *
        trajectoryPoint3D s d dz φ β mz lam 2 := by
  have hmzdz : (mz : ℝ) * dz ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hmz) hdz
  simp only [Fin.isValue, trajectoryPoint3D_apply_zero, trajectoryPoint3D_apply_two]
  have hc : ((s + d) / ((mz : ℝ) * dz)) * (lam * (-(mz : ℝ) * dz)) = -(lam * (s + d)) := by
    field_simp [hmzdz]
  rw [mul_assoc, hc]
  ring

/-- Expression for `x` along a trajectory in terms of `y` and `z` when `mz ≠ 0`, `dz ≠ 0`,
`cos β ≠ 0`, and `cos φ ≠ 0`. -/
theorem trajectoryPoint3D_x_eq_of_y_z {s d dz φ β : ℝ} {mz : ℤ} {lam : ℝ}
    (hmz : mz ≠ 0) (hdz : dz ≠ 0) (hcosβ : Real.cos β ≠ 0) (hcosφ : Real.cos φ ≠ 0) :
    trajectoryPoint3D s d dz φ β mz lam 0 =
      s * Real.cos φ + (1 / Real.cos φ) *
        ((s * Real.sin φ - trajectoryPoint3D s d dz φ β mz lam 1) * Real.sin φ -
          ((s + d) / (mz * dz)) * trajectoryPoint3D s d dz φ β mz lam 2) := by
  have hmzdz : (mz : ℝ) * dz ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hmz) hdz
  have htrig : Real.cos β - Real.sin (φ - β) * Real.sin φ =
      Real.cos φ * Real.cos (φ - β) := by
    rw [← cos_sub_mul_cos_add_sin_sub_mul_sin φ β]; ring
  simp only [Fin.isValue, trajectoryPoint3D_apply_zero, trajectoryPoint3D_apply_one,
    trajectoryPoint3D_apply_two]
  have hinner :
      (s * Real.sin φ - (s * Real.sin φ + lam * (((s + d) / Real.cos β) * Real.sin (φ - β)))) *
          Real.sin φ - ((s + d) / ((mz : ℝ) * dz)) * (lam * (-(mz : ℝ) * dz)) =
        lam * ((s + d) / Real.cos β) * (Real.cos β - Real.sin (φ - β) * Real.sin φ) := by
    field_simp [hmzdz, hcosβ]; ring
  rw [hinner, htrig]
  field_simp [hcosφ, hcosβ]

/-- Expression for `y` along a trajectory in terms of `z` when `mz ≠ 0` and `dz ≠ 0`. -/
theorem trajectoryPoint3D_y_eq_of_z {s d dz φ β : ℝ} {mz : ℤ} {lam : ℝ}
    (hmz : mz ≠ 0) (hdz : dz ≠ 0) :
    trajectoryPoint3D s d dz φ β mz lam 1 =
      s * Real.sin φ - (Real.sin (φ - β) / Real.cos β) * ((s + d) / (mz * dz)) *
        trajectoryPoint3D s d dz φ β mz lam 2 := by
  have hmzdz : (mz : ℝ) * dz ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hmz) hdz
  simp only [Fin.isValue, trajectoryPoint3D_apply_one, trajectoryPoint3D_apply_two]
  have hc : ((s + d) / ((mz : ℝ) * dz)) * (lam * (-(mz : ℝ) * dz)) = -(lam * (s + d)) := by
    field_simp [hmzdz]
  rw [mul_assoc, hc]
  ring

/-- Expression for `y` along a trajectory in terms of `x` and `z` when `mz ≠ 0`, `dz ≠ 0`,
`cos β ≠ 0`, and `sin φ ≠ 0`. -/
theorem trajectoryPoint3D_y_eq_of_x_z {s d dz φ β : ℝ} {mz : ℤ} {lam : ℝ}
    (hmz : mz ≠ 0) (hdz : dz ≠ 0) (hcosβ : Real.cos β ≠ 0) (hsinφ : Real.sin φ ≠ 0) :
    trajectoryPoint3D s d dz φ β mz lam 1 =
      s * Real.sin φ + (1 / Real.sin φ) *
        ((s * Real.cos φ - trajectoryPoint3D s d dz φ β mz lam 0) * Real.cos φ -
          ((s + d) / (mz * dz)) * trajectoryPoint3D s d dz φ β mz lam 2) := by
  have hmzdz : (mz : ℝ) * dz ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hmz) hdz
  have htrig : Real.cos β - Real.cos (φ - β) * Real.cos φ =
      Real.sin φ * Real.sin (φ - β) := by
    rw [← cos_sub_mul_cos_add_sin_sub_mul_sin φ β]; ring
  simp only [Fin.isValue, trajectoryPoint3D_apply_zero, trajectoryPoint3D_apply_one,
    trajectoryPoint3D_apply_two]
  have hinner :
      (s * Real.cos φ - (s * Real.cos φ + lam * (((s + d) / Real.cos β) * Real.cos (φ - β)))) *
          Real.cos φ - ((s + d) / ((mz : ℝ) * dz)) * (lam * (-(mz : ℝ) * dz)) =
        lam * ((s + d) / Real.cos β) * (Real.cos β - Real.cos (φ - β) * Real.cos φ) := by
    field_simp [hmzdz, hcosβ]; ring
  rw [hinner, htrig]
  field_simp [hsinφ, hcosβ]

/-- Expression `x = s cos φ - (s sin φ - y) cot (φ - β)` along a trajectory when
`sin (φ - β) ≠ 0`. -/
theorem trajectoryPoint3D_x_eq_sub_cot {s d dz φ β : ℝ} {mz : ℤ} {lam : ℝ}
    (hsinφβ : Real.sin (φ - β) ≠ 0) :
    trajectoryPoint3D s d dz φ β mz lam 0 =
      s * Real.cos φ -
        (s * Real.sin φ - trajectoryPoint3D s d dz φ β mz lam 1) * Real.cot (φ - β) := by
  simp only [Fin.isValue, trajectoryPoint3D_apply_zero, trajectoryPoint3D_apply_one,
    Real.cot_eq_cos_div_sin]
  have h1 : s * Real.sin φ -
      (s * Real.sin φ + lam * (((s + d) / Real.cos β) * Real.sin (φ - β))) =
      -(lam * ((s + d) / Real.cos β) * Real.sin (φ - β)) := by ring
  rw [h1]
  calc s * Real.cos φ + lam * (((s + d) / Real.cos β) * Real.cos (φ - β))
      = s * Real.cos φ + lam * ((s + d) / Real.cos β) *
          (Real.sin (φ - β) * (Real.cos (φ - β) / Real.sin (φ - β))) := by
        rw [mul_div_cancel₀ _ hsinφβ]; ring
    _ = s * Real.cos φ -
          -(lam * ((s + d) / Real.cos β) * Real.sin (φ - β)) *
            (Real.cos (φ - β) / Real.sin (φ - β)) := by ring

private lemma sin_mul_cos_sub_sub_cos_mul_sin_sub (φ β : ℝ) :
    Real.sin φ * Real.cos (φ - β) - Real.cos φ * Real.sin (φ - β) = Real.sin β := by
  calc Real.sin φ * Real.cos (φ - β) - Real.cos φ * Real.sin (φ - β)
      = Real.sin (φ - (φ - β)) := (Real.sin_sub φ (φ - β)).symm
    _ = Real.sin β := by ring_nf

/-- Expression `x = -s (sin β / sin (φ - β)) + y cot (φ - β)` along a trajectory when
`sin (φ - β) ≠ 0`. -/
theorem trajectoryPoint3D_x_eq_neg_sin_add_cot {s d dz φ β : ℝ} {mz : ℤ} {lam : ℝ}
    (hsinφβ : Real.sin (φ - β) ≠ 0) :
    trajectoryPoint3D s d dz φ β mz lam 0 =
      -s * (Real.sin β / Real.sin (φ - β)) +
        trajectoryPoint3D s d dz φ β mz lam 1 * Real.cot (φ - β) := by
  rw [trajectoryPoint3D_x_eq_sub_cot hsinφβ, Real.cot_eq_cos_div_sin]
  field_simp [hsinφβ]
  linear_combination -s * sin_mul_cos_sub_sub_cos_mul_sin_sub φ β

/-- Expression `y = s sin φ - (s cos φ - x) tan (φ - β)` along a trajectory when
`cos (φ - β) ≠ 0`. -/
theorem trajectoryPoint3D_y_eq_sub_tan {s d dz φ β : ℝ} {mz : ℤ} {lam : ℝ}
    (hcosφβ : Real.cos (φ - β) ≠ 0) :
    trajectoryPoint3D s d dz φ β mz lam 1 =
      s * Real.sin φ -
        (s * Real.cos φ - trajectoryPoint3D s d dz φ β mz lam 0) * Real.tan (φ - β) := by
  simp only [Fin.isValue, trajectoryPoint3D_apply_zero, trajectoryPoint3D_apply_one,
    Real.tan_eq_sin_div_cos]
  have h1 : s * Real.cos φ -
      (s * Real.cos φ + lam * (((s + d) / Real.cos β) * Real.cos (φ - β))) =
      -(lam * ((s + d) / Real.cos β) * Real.cos (φ - β)) := by ring
  rw [h1]
  calc s * Real.sin φ + lam * (((s + d) / Real.cos β) * Real.sin (φ - β))
      = s * Real.sin φ + lam * ((s + d) / Real.cos β) *
          (Real.cos (φ - β) * (Real.sin (φ - β) / Real.cos (φ - β))) := by
        rw [mul_div_cancel₀ _ hcosφβ]; ring
    _ = s * Real.sin φ -
          -(lam * ((s + d) / Real.cos β) * Real.cos (φ - β)) *
            (Real.sin (φ - β) / Real.cos (φ - β)) := by ring

/-- Expression `y = s (sin β / cos (φ - β)) + x tan (φ - β)` along a trajectory when
`cos (φ - β) ≠ 0`. -/
theorem trajectoryPoint3D_y_eq_sin_add_tan {s d dz φ β : ℝ} {mz : ℤ} {lam : ℝ}
    (hcosφβ : Real.cos (φ - β) ≠ 0) :
    trajectoryPoint3D s d dz φ β mz lam 1 =
      s * (Real.sin β / Real.cos (φ - β)) +
        trajectoryPoint3D s d dz φ β mz lam 0 * Real.tan (φ - β) := by
  rw [trajectoryPoint3D_y_eq_sub_tan hcosφβ, Real.tan_eq_sin_div_cos]
  field_simp [hcosφβ]
  linear_combination s * sin_mul_cos_sub_sub_cos_mul_sin_sub φ β

/-- Slope relation `tan (φ - β) = (s sin φ - y) / (s cos φ - x)` along a trajectory whenever
`s cos φ - x ≠ 0`. -/
theorem tan_sub_eq_of_trajectoryPoint3D {s d dz φ β : ℝ} {mz : ℤ} {lam : ℝ}
    (hx : s * Real.cos φ - trajectoryPoint3D s d dz φ β mz lam 0 ≠ 0) :
    Real.tan (φ - β) =
      (s * Real.sin φ - trajectoryPoint3D s d dz φ β mz lam 1) /
        (s * Real.cos φ - trajectoryPoint3D s d dz φ β mz lam 0) := by
  simp only [Fin.isValue, trajectoryPoint3D_apply_zero, trajectoryPoint3D_apply_one] at hx ⊢
  set t := -(lam * ((s + d) / Real.cos β))
  have hx' : s * Real.cos φ -
      (s * Real.cos φ + lam * (((s + d) / Real.cos β) * Real.cos (φ - β))) =
      t * Real.cos (φ - β) := by dsimp [t]; ring
  have hy' : s * Real.sin φ -
      (s * Real.sin φ + lam * (((s + d) / Real.cos β) * Real.sin (φ - β))) =
      t * Real.sin (φ - β) := by dsimp [t]; ring
  rw [hx'] at hx
  rw [hx', hy', mul_div_mul_left _ _ (left_ne_zero_of_mul hx), ← Real.tan_eq_sin_div_cos]

/-- Reciprocal slope relation `cot (φ - β) = (s cos φ - x) / (s sin φ - y)` along a trajectory
whenever `s sin φ - y ≠ 0`. -/
theorem cot_sub_eq_of_trajectoryPoint3D {s d dz φ β : ℝ} {mz : ℤ} {lam : ℝ}
    (hy : s * Real.sin φ - trajectoryPoint3D s d dz φ β mz lam 1 ≠ 0) :
    Real.cot (φ - β) =
      (s * Real.cos φ - trajectoryPoint3D s d dz φ β mz lam 0) /
        (s * Real.sin φ - trajectoryPoint3D s d dz φ β mz lam 1) := by
  simp only [Fin.isValue, trajectoryPoint3D_apply_zero, trajectoryPoint3D_apply_one] at hy ⊢
  set t := -(lam * ((s + d) / Real.cos β))
  have hx' : s * Real.cos φ -
      (s * Real.cos φ + lam * (((s + d) / Real.cos β) * Real.cos (φ - β))) =
      t * Real.cos (φ - β) := by dsimp [t]; ring
  have hy' : s * Real.sin φ -
      (s * Real.sin φ + lam * (((s + d) / Real.cos β) * Real.sin (φ - β))) =
      t * Real.sin (φ - β) := by dsimp [t]; ring
  rw [hy'] at hy
  rw [hx', hy', mul_div_mul_left _ _ (left_ne_zero_of_mul hy), ← Real.cot_eq_cos_div_sin]

/-- Top-view angle formula `tan β = (y cos φ - x sin φ) / (s - y sin φ - x cos φ)` along a
trajectory whenever `s - y sin φ - x cos φ ≠ 0`. -/
theorem tan_eq_of_trajectoryPoint3D {s d dz φ β : ℝ} {mz : ℤ} {lam : ℝ}
    (hden : s - trajectoryPoint3D s d dz φ β mz lam 1 * Real.sin φ -
      trajectoryPoint3D s d dz φ β mz lam 0 * Real.cos φ ≠ 0) :
    Real.tan β =
      (trajectoryPoint3D s d dz φ β mz lam 1 * Real.cos φ -
        trajectoryPoint3D s d dz φ β mz lam 0 * Real.sin φ) /
      (s - trajectoryPoint3D s d dz φ β mz lam 1 * Real.sin φ -
        trajectoryPoint3D s d dz φ β mz lam 0 * Real.cos φ) := by
  simp only [Fin.isValue, trajectoryPoint3D_apply_zero, trajectoryPoint3D_apply_one] at hden ⊢
  set t := -(lam * ((s + d) / Real.cos β))
  have hnum :
      (s * Real.sin φ + lam * (((s + d) / Real.cos β) * Real.sin (φ - β))) * Real.cos φ -
        (s * Real.cos φ + lam * (((s + d) / Real.cos β) * Real.cos (φ - β))) * Real.sin φ =
      t * Real.sin β := by
    dsimp [t]
    linear_combination -lam * ((s + d) / Real.cos β) * sin_mul_cos_sub_sub_cos_mul_sin_sub φ β
  have hden' :
      s - (s * Real.sin φ + lam * (((s + d) / Real.cos β) * Real.sin (φ - β))) * Real.sin φ -
        (s * Real.cos φ + lam * (((s + d) / Real.cos β) * Real.cos (φ - β))) * Real.cos φ =
      t * Real.cos β := by
    dsimp [t]
    linear_combination -s * Real.cos_sq_add_sin_sq φ -
      lam * ((s + d) / Real.cos β) * cos_sub_mul_cos_add_sin_sub_mul_sin φ β
  rw [hden'] at hden
  rw [hnum, hden', mul_div_mul_left _ _ (left_ne_zero_of_mul hden), ← Real.tan_eq_sin_div_cos]

end TrajectoryRelations

/-! ### Orthorhombic voxels, pixels, and vertices -/

section VoxelsAndVertices

/-- Closed orthorhombic 3D voxel `[nx * a, (nx + 1) * a] × [ny * b, (ny + 1) * b] ×
[nz * c, (nz + 1) * c]` in `EuclideanSpace ℝ (Fin 3)`. -/
def voxel3D (a b c : ℝ) (nx ny nz : ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Icc (nx * a) ((nx + 1) * a) ∧
    p 1 ∈ Icc (ny * b) ((ny + 1) * b) ∧
    p 2 ∈ Icc (nz * c) ((nz + 1) * c)}

theorem voxel3D_def (a b c : ℝ) (nx ny nz : ℤ) :
    voxel3D a b c nx ny nz =
      {p | p 0 ∈ Icc (nx * a) ((nx + 1) * a) ∧
        p 1 ∈ Icc (ny * b) ((ny + 1) * b) ∧
        p 2 ∈ Icc (nz * c) ((nz + 1) * c)} := rfl

@[simp, grind =] theorem mem_voxel3D_iff {a b c : ℝ} {nx ny nz : ℤ}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ voxel3D a b c nx ny nz ↔
      p 0 ∈ Icc (nx * a) ((nx + 1) * a) ∧
      p 1 ∈ Icc (ny * b) ((ny + 1) * b) ∧
      p 2 ∈ Icc (nz * c) ((nz + 1) * c) := Iff.rfl

/-- Closed rectangular 2D pixel `[nx * a, (nx + 1) * a] × [ny * b, (ny + 1) * b]` in
`EuclideanSpace ℝ (Fin 2)`. -/
def voxel2D (a b : ℝ) (nx ny : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Icc (nx * a) ((nx + 1) * a) ∧ p 1 ∈ Icc (ny * b) ((ny + 1) * b)}

theorem voxel2D_def (a b : ℝ) (nx ny : ℤ) :
    voxel2D a b nx ny =
      {p | p 0 ∈ Icc (nx * a) ((nx + 1) * a) ∧ p 1 ∈ Icc (ny * b) ((ny + 1) * b)} := rfl

@[simp, grind =] theorem mem_voxel2D_iff {a b : ℝ} {nx ny : ℤ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ voxel2D a b nx ny ↔
      p 0 ∈ Icc (nx * a) ((nx + 1) * a) ∧ p 1 ∈ Icc (ny * b) ((ny + 1) * b) := Iff.rfl

private lemma voxel3D_eq_preimage_pi (a b c : ℝ) (nx ny nz : ℤ) :
    voxel3D a b c nx ny nz =
      (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
        (univ.pi ![Icc (nx * a) ((nx + 1) * a),
          Icc (ny * b) ((ny + 1) * b),
          Icc (nz * c) ((nz + 1) * c)]) := by
  ext p; simp [voxel3D_def, Fin.forall_fin_succ]

private lemma voxel2D_eq_preimage_pi (a b : ℝ) (nx ny : ℤ) :
    voxel2D a b nx ny =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
        (univ.pi ![Icc (nx * a) ((nx + 1) * a), Icc (ny * b) ((ny + 1) * b)]) := by
  ext p; simp [voxel2D_def, Fin.forall_fin_succ]

/-- Every orthorhombic 3D voxel is Lebesgue- and Borel-measurable. -/
theorem measurableSet_voxel3D (a b c : ℝ) (nx ny nz : ℤ) :
    MeasurableSet (voxel3D a b c nx ny nz) := by
  rw [voxel3D_eq_preimage_pi]
  refine (MeasurableSet.univ_pi fun i ↦ ?_).preimage (WithLp.measurable_ofLp 2 _)
  fin_cases i <;> exact measurableSet_Icc

/-- Every rectangular 2D pixel is Lebesgue- and Borel-measurable. -/
theorem measurableSet_voxel2D (a b : ℝ) (nx ny : ℤ) :
    MeasurableSet (voxel2D a b nx ny) := by
  rw [voxel2D_eq_preimage_pi]
  refine (MeasurableSet.univ_pi fun i ↦ ?_).preimage (WithLp.measurable_ofLp 2 _)
  fin_cases i <;> exact measurableSet_Icc

/-- Extended-real Lebesgue volume of `voxel3D a b c nx ny nz` when `0 ≤ a` and `0 ≤ b`. -/
theorem volume_voxel3D {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ) (nx ny nz : ℤ) :
    volume (voxel3D a b c nx ny nz) = ENNReal.ofReal (a * b * c) := by
  have hpi : MeasurableSet (univ.pi ![Icc ((nx : ℝ) * a) ((nx + 1) * a),
      Icc ((ny : ℝ) * b) ((ny + 1) * b), Icc ((nz : ℝ) * c) ((nz + 1) * c)]) := by
    refine MeasurableSet.univ_pi fun i ↦ ?_; fin_cases i <;> exact measurableSet_Icc
  rw [voxel3D_eq_preimage_pi,
    (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hpi.nullMeasurableSet, volume_pi_pi]
  simp only [Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.volume_Icc]
  have hxa : ((nx : ℝ) + 1) * a - nx * a = a := by ring
  have hyb : ((ny : ℝ) + 1) * b - ny * b = b := by ring
  have hzc : ((nz : ℝ) + 1) * c - nz * c = c := by ring
  rw [hxa, hyb, hzc, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (mul_nonneg ha hb)]

/-- Real-valued Lebesgue volume of `voxel3D a b c nx ny nz` equals `a * b * c` when `0 ≤ a`,
`0 ≤ b`, and `0 ≤ c`. -/
theorem volume_real_voxel3D {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (nx ny nz : ℤ) :
    volume.real (voxel3D a b c nx ny nz) = a * b * c := by
  rw [Measure.real, volume_voxel3D ha hb c,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg ha hb) hc)]

/-- Extended-real Lebesgue area of `voxel2D a b nx ny` when `0 ≤ a`. -/
theorem volume_voxel2D {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (nx ny : ℤ) :
    volume (voxel2D a b nx ny) = ENNReal.ofReal (a * b) := by
  have hpi : MeasurableSet (univ.pi ![Icc ((nx : ℝ) * a) ((nx + 1) * a),
      Icc ((ny : ℝ) * b) ((ny + 1) * b)]) := by
    refine MeasurableSet.univ_pi fun i ↦ ?_; fin_cases i <;> exact measurableSet_Icc
  rw [voxel2D_eq_preimage_pi,
    (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hpi.nullMeasurableSet, volume_pi_pi]
  simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.volume_Icc]
  have hxa : ((nx : ℝ) + 1) * a - nx * a = a := by ring
  have hyb : ((ny : ℝ) + 1) * b - ny * b = b := by ring
  rw [hxa, hyb, ← ENNReal.ofReal_mul ha]

/-- Real-valued Lebesgue area of `voxel2D a b nx ny` equals `a * b` when `0 ≤ a` and `0 ≤ b`. -/
theorem volume_real_voxel2D {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (nx ny : ℤ) :
    volume.real (voxel2D a b nx ny) = a * b := by
  rw [Measure.real, volume_voxel2D ha b, ENNReal.toReal_ofReal (mul_nonneg ha hb)]

/-- The four 2D pixel vertices `V_{n, 1} .. V_{n, 4}` (indexed by `corner : Fin 4` as `0, 1, 2, 3`
in counterclockwise order `(nx*a, ny*b)`, `((nx+1)*a, ny*b)`, `((nx+1)*a, (ny+1)*b)`,
`(nx*a, (ny+1)*b)`). -/
def voxelVertex2D (a b : ℝ) (nx ny : ℤ) (corner : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![nx * a, ny * b],
    WithLp.toLp 2 ![(nx + 1) * a, ny * b],
    WithLp.toLp 2 ![(nx + 1) * a, (ny + 1) * b],
    WithLp.toLp 2 ![nx * a, (ny + 1) * b]] corner

theorem voxelVertex2D_def (a b : ℝ) (nx ny : ℤ) (corner : Fin 4) :
    voxelVertex2D a b nx ny corner =
      ![WithLp.toLp 2 ![nx * a, ny * b],
        WithLp.toLp 2 ![(nx + 1) * a, ny * b],
        WithLp.toLp 2 ![(nx + 1) * a, (ny + 1) * b],
        WithLp.toLp 2 ![nx * a, (ny + 1) * b]] corner := rfl
@[simp, grind =] theorem voxelVertex2D_zero_apply_zero (a b : ℝ) (nx ny : ℤ) :
    voxelVertex2D a b nx ny 0 0 = nx * a := rfl
@[simp, grind =] theorem voxelVertex2D_zero_apply_one (a b : ℝ) (nx ny : ℤ) :
    voxelVertex2D a b nx ny 0 1 = ny * b := rfl
@[simp, grind =] theorem voxelVertex2D_one_apply_zero (a b : ℝ) (nx ny : ℤ) :
    voxelVertex2D a b nx ny 1 0 = (nx + 1) * a := rfl
@[simp, grind =] theorem voxelVertex2D_one_apply_one (a b : ℝ) (nx ny : ℤ) :
    voxelVertex2D a b nx ny 1 1 = ny * b := rfl
@[simp, grind =] theorem voxelVertex2D_two_apply_zero (a b : ℝ) (nx ny : ℤ) :
    voxelVertex2D a b nx ny 2 0 = (nx + 1) * a := rfl
@[simp, grind =] theorem voxelVertex2D_two_apply_one (a b : ℝ) (nx ny : ℤ) :
    voxelVertex2D a b nx ny 2 1 = (ny + 1) * b := rfl
@[simp, grind =] theorem voxelVertex2D_three_apply_zero (a b : ℝ) (nx ny : ℤ) :
    voxelVertex2D a b nx ny 3 0 = nx * a := rfl
@[simp, grind =] theorem voxelVertex2D_three_apply_one (a b : ℝ) (nx ny : ℤ) :
    voxelVertex2D a b nx ny 3 1 = (ny + 1) * b := rfl

/-- All four 2D vertices belong to `voxel2D a b nx ny` when `0 ≤ a` and `0 ≤ b`. -/
theorem voxelVertex2D_mem_voxel2D {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (nx ny : ℤ)
    (corner : Fin 4) :
    voxelVertex2D a b nx ny corner ∈ voxel2D a b nx ny := by
  fin_cases corner <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    mem_voxel2D_iff, mem_Icc, voxelVertex2D_zero_apply_zero, voxelVertex2D_zero_apply_one,
    voxelVertex2D_one_apply_zero, voxelVertex2D_one_apply_one, voxelVertex2D_two_apply_zero,
    voxelVertex2D_two_apply_one, voxelVertex2D_three_apply_zero, voxelVertex2D_three_apply_one]
  all_goals refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The eight 3D voxel vertices `V_{n, 01} .. V_{n, 04}` (`top = 0`) and `V_{n, 11} .. V_{n, 14}`
(`top = 1`), indexed by `top : Fin 2` and `corner : Fin 4`. -/
def voxelVertex3D (a b c : ℝ) (nx ny nz : ℤ) (top : Fin 2) (corner : Fin 4) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![voxelVertex2D a b nx ny corner 0,
    voxelVertex2D a b nx ny corner 1,
    ![(nz : ℝ) * c, ((nz : ℝ) + 1) * c] top]

theorem voxelVertex3D_def (a b c : ℝ) (nx ny nz : ℤ) (top : Fin 2) (corner : Fin 4) :
    voxelVertex3D a b c nx ny nz top corner =
      WithLp.toLp 2 ![voxelVertex2D a b nx ny corner 0,
        voxelVertex2D a b nx ny corner 1,
        ![(nz : ℝ) * c, ((nz : ℝ) + 1) * c] top] := rfl
@[simp, grind =] theorem voxelVertex3D_apply_zero (a b c : ℝ) (nx ny nz : ℤ) (top : Fin 2)
    (corner : Fin 4) :
    voxelVertex3D a b c nx ny nz top corner 0 = voxelVertex2D a b nx ny corner 0 := rfl
@[simp, grind =] theorem voxelVertex3D_apply_one (a b c : ℝ) (nx ny nz : ℤ) (top : Fin 2)
    (corner : Fin 4) :
    voxelVertex3D a b c nx ny nz top corner 1 = voxelVertex2D a b nx ny corner 1 := rfl
@[simp, grind =] theorem voxelVertex3D_zero_apply_two (a b c : ℝ) (nx ny nz : ℤ) (corner : Fin 4) :
    voxelVertex3D a b c nx ny nz 0 corner 2 = nz * c := rfl
@[simp, grind =] theorem voxelVertex3D_one_apply_two (a b c : ℝ) (nx ny nz : ℤ) (corner : Fin 4) :
    voxelVertex3D a b c nx ny nz 1 corner 2 = (nz + 1) * c := rfl

/-- All eight 3D vertices belong to `voxel3D a b c nx ny nz` when `0 ≤ a`, `0 ≤ b`, and `0 ≤ c`. -/
theorem voxelVertex3D_mem_voxel3D {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (nx ny nz : ℤ) (top : Fin 2) (corner : Fin 4) :
    voxelVertex3D a b c nx ny nz top corner ∈ voxel3D a b c nx ny nz := by
  have h2 := voxelVertex2D_mem_voxel2D ha hb nx ny corner
  rw [mem_voxel2D_iff] at h2
  rw [mem_voxel3D_iff, voxelVertex3D_apply_zero, voxelVertex3D_apply_one]
  refine ⟨h2.1, h2.2, ?_⟩
  fin_cases top <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
    voxelVertex3D_zero_apply_two, voxelVertex3D_one_apply_two, mem_Icc] <;>
    exact ⟨by linarith, by linarith⟩

end VoxelsAndVertices

/-! ### Top-view point and vertex angles -/

section VertexAngles

/-- Top-view angle in `(-π / 2, π / 2)` from the rotated X-ray source `(s cos φ, s sin φ)` to a
planar point `(x, y)` relative to the source-to-origin axis. -/
def pointTopAngle (s φ x y : ℝ) : ℝ :=
  Real.arctan ((y * Real.cos φ - x * Real.sin φ) / (s - y * Real.sin φ - x * Real.cos φ))

theorem pointTopAngle_def (s φ x y : ℝ) :
    pointTopAngle s φ x y =
      Real.arctan ((y * Real.cos φ - x * Real.sin φ) / (s - y * Real.sin φ - x * Real.cos φ)) :=
  rfl

/-- `pointTopAngle s φ x y` always lies in `(-π / 2, π / 2)`. -/
theorem pointTopAngle_mem_Ioo (s φ x y : ℝ) :
    pointTopAngle s φ x y ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  Real.arctan_mem_Ioo _

/-- `cos (pointTopAngle s φ x y)` is strictly positive. -/
theorem cos_pointTopAngle_pos (s φ x y : ℝ) :
    0 < Real.cos (pointTopAngle s φ x y) :=
  Real.cos_arctan_pos _

/-- Tangent of `pointTopAngle s φ x y`. -/
@[simp, grind =] theorem tan_pointTopAngle (s φ x y : ℝ) :
    Real.tan (pointTopAngle s φ x y) =
      (y * Real.cos φ - x * Real.sin φ) / (s - y * Real.sin φ - x * Real.cos φ) :=
  Real.tan_arctan _

/-- Along a trajectory with `β ∈ (-π / 2, π / 2)` and `s - y sin φ - x cos φ ≠ 0`,
`pointTopAngle` recovers `β`. -/
theorem pointTopAngle_trajectoryPoint3D {s d dz φ β : ℝ} {mz : ℤ} {lam : ℝ}
    (hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hden : s - trajectoryPoint3D s d dz φ β mz lam 1 * Real.sin φ -
      trajectoryPoint3D s d dz φ β mz lam 0 * Real.cos φ ≠ 0) :
    pointTopAngle s φ (trajectoryPoint3D s d dz φ β mz lam 0)
      (trajectoryPoint3D s d dz φ β mz lam 1) = β :=
  Real.arctan_eq_of_tan_eq (tan_eq_of_trajectoryPoint3D hden) hβ

private lemma point_rot_sq_eq (s φ x y : ℝ) :
    (s - y * Real.sin φ - x * Real.cos φ) ^ 2 + (y * Real.cos φ - x * Real.sin φ) ^ 2 =
      (s * Real.cos φ - x) ^ 2 + (s * Real.sin φ - y) ^ 2 := by
  have hcs := Real.cos_sq_add_sin_sq φ
  calc (s - y * Real.sin φ - x * Real.cos φ) ^ 2 + (y * Real.cos φ - x * Real.sin φ) ^ 2
      = (s * (Real.cos φ ^ 2 + Real.sin φ ^ 2) - y * Real.sin φ - x * Real.cos φ) ^ 2 +
          (y * Real.cos φ - x * Real.sin φ) ^ 2 := by rw [hcs, mul_one]
    _ = ((s * Real.cos φ - x) ^ 2 + (s * Real.sin φ - y) ^ 2) *
          (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    _ = (s * Real.cos φ - x) ^ 2 + (s * Real.sin φ - y) ^ 2 := by rw [hcs, mul_one]

private lemma sqrt_source_dist_pos {s φ x y : ℝ}
    (hpos : 0 < s - y * Real.sin φ - x * Real.cos φ) :
    0 < Real.sqrt ((s * Real.cos φ - x) ^ 2 + (s * Real.sin φ - y) ^ 2) := by
  rw [← point_rot_sq_eq]
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hpos) (sq_nonneg _))

private lemma sqrt_one_add_pointTopAngle_ratio_sq {s φ x y : ℝ}
    (hpos : 0 < s - y * Real.sin φ - x * Real.cos φ) :
    Real.sqrt (1 + ((y * Real.cos φ - x * Real.sin φ) /
        (s - y * Real.sin φ - x * Real.cos φ)) ^ 2) =
      Real.sqrt ((s * Real.cos φ - x) ^ 2 + (s * Real.sin φ - y) ^ 2) /
        (s - y * Real.sin φ - x * Real.cos φ) := by
  set v := s - y * Real.sin φ - x * Real.cos φ
  set u := y * Real.cos φ - x * Real.sin φ
  have h1 : 1 + (u / v) ^ 2 = (v ^ 2 + u ^ 2) / v ^ 2 := by field_simp [hpos.ne']
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hpos.le, point_rot_sq_eq]

/-- Cosine of `pointTopAngle s φ x y` in the open half-plane `0 < s - y sin φ - x cos φ`. -/
theorem cos_pointTopAngle {s φ x y : ℝ} (hpos : 0 < s - y * Real.sin φ - x * Real.cos φ) :
    Real.cos (pointTopAngle s φ x y) =
      (s - y * Real.sin φ - x * Real.cos φ) /
        Real.sqrt ((s * Real.cos φ - x) ^ 2 + (s * Real.sin φ - y) ^ 2) := by
  rw [pointTopAngle_def, Real.cos_arctan, sqrt_one_add_pointTopAngle_ratio_sq hpos, one_div_div]

/-- Sine of `pointTopAngle s φ x y` in the open half-plane `0 < s - y sin φ - x cos φ`. -/
theorem sin_pointTopAngle {s φ x y : ℝ} (hpos : 0 < s - y * Real.sin φ - x * Real.cos φ) :
    Real.sin (pointTopAngle s φ x y) =
      (y * Real.cos φ - x * Real.sin φ) /
        Real.sqrt ((s * Real.cos φ - x) ^ 2 + (s * Real.sin φ - y) ^ 2) := by
  set v := s - y * Real.sin φ - x * Real.cos φ
  set u := y * Real.cos φ - x * Real.sin φ
  set R := Real.sqrt ((s * Real.cos φ - x) ^ 2 + (s * Real.sin φ - y) ^ 2)
  have hR : R ≠ 0 := (sqrt_source_dist_pos hpos).ne'
  have hsq : Real.sqrt (1 + (u / v) ^ 2) = R / v := sqrt_one_add_pointTopAngle_ratio_sq hpos
  rw [pointTopAngle_def, Real.sin_arctan]
  change (u / v) / Real.sqrt (1 + (u / v) ^ 2) = u / R
  rw [hsq]
  field_simp [hpos.ne', hR]

/-- For any `(x, y)` with `0 < s - y sin φ - x cos φ`, `sin (φ - pointTopAngle s φ x y)` equals
`(s sin φ - y)` divided by the Euclidean distance from `(s cos φ, s sin φ)` to `(x, y)`. -/
theorem sin_sub_pointTopAngle {s φ x y : ℝ} (hpos : 0 < s - y * Real.sin φ - x * Real.cos φ) :
    Real.sin (φ - pointTopAngle s φ x y) =
      (s * Real.sin φ - y) /
        Real.sqrt ((s * Real.cos φ - x) ^ 2 + (s * Real.sin φ - y) ^ 2) := by
  rw [Real.sin_sub, cos_pointTopAngle hpos, sin_pointTopAngle hpos]
  set R := Real.sqrt ((s * Real.cos φ - x) ^ 2 + (s * Real.sin φ - y) ^ 2)
  have hnum : Real.sin φ * (s - y * Real.sin φ - x * Real.cos φ) -
      Real.cos φ * (y * Real.cos φ - x * Real.sin φ) = s * Real.sin φ - y := by
    linear_combination -y * Real.cos_sq_add_sin_sq φ
  calc Real.sin φ * ((s - y * Real.sin φ - x * Real.cos φ) / R) -
        Real.cos φ * ((y * Real.cos φ - x * Real.sin φ) / R)
      = (Real.sin φ * (s - y * Real.sin φ - x * Real.cos φ) -
          Real.cos φ * (y * Real.cos φ - x * Real.sin φ)) / R := by ring
    _ = (s * Real.sin φ - y) / R := by rw [hnum]

/-- For any `(x, y)` with `0 < s - y sin φ - x cos φ`, `cos (φ - pointTopAngle s φ x y)` equals
`(s cos φ - x)` divided by the Euclidean distance from `(s cos φ, s sin φ)` to `(x, y)`. -/
theorem cos_sub_pointTopAngle {s φ x y : ℝ} (hpos : 0 < s - y * Real.sin φ - x * Real.cos φ) :
    Real.cos (φ - pointTopAngle s φ x y) =
      (s * Real.cos φ - x) /
        Real.sqrt ((s * Real.cos φ - x) ^ 2 + (s * Real.sin φ - y) ^ 2) := by
  rw [Real.cos_sub, cos_pointTopAngle hpos, sin_pointTopAngle hpos]
  set R := Real.sqrt ((s * Real.cos φ - x) ^ 2 + (s * Real.sin φ - y) ^ 2)
  have hnum : Real.cos φ * (s - y * Real.sin φ - x * Real.cos φ) +
      Real.sin φ * (y * Real.cos φ - x * Real.sin φ) = s * Real.cos φ - x := by
    linear_combination -x * Real.cos_sq_add_sin_sq φ
  calc Real.cos φ * ((s - y * Real.sin φ - x * Real.cos φ) / R) +
        Real.sin φ * ((y * Real.cos φ - x * Real.sin φ) / R)
      = (Real.cos φ * (s - y * Real.sin φ - x * Real.cos φ) +
          Real.sin φ * (y * Real.cos φ - x * Real.sin φ)) / R := by ring
    _ = (s * Real.cos φ - x) / R := by rw [hnum]

/-- Tangent of `φ - pointTopAngle s φ x y` when `0 < s - y sin φ - x cos φ`. -/
theorem tan_sub_pointTopAngle {s φ x y : ℝ} (hpos : 0 < s - y * Real.sin φ - x * Real.cos φ) :
    Real.tan (φ - pointTopAngle s φ x y) =
      (s * Real.sin φ - y) / (s * Real.cos φ - x) := by
  rw [Real.tan_eq_sin_div_cos, sin_sub_pointTopAngle hpos, cos_sub_pointTopAngle hpos,
    div_div_div_cancel_right₀ (sqrt_source_dist_pos hpos).ne']

/-- Cotangent of `φ - pointTopAngle s φ x y` when `0 < s - y sin φ - x cos φ`. -/
theorem cot_sub_pointTopAngle {s φ x y : ℝ} (hpos : 0 < s - y * Real.sin φ - x * Real.cos φ) :
    Real.cot (φ - pointTopAngle s φ x y) =
      (s * Real.cos φ - x) / (s * Real.sin φ - y) := by
  rw [Real.cot_eq_cos_div_sin, cos_sub_pointTopAngle hpos, sin_sub_pointTopAngle hpos,
    div_div_div_cancel_right₀ (sqrt_source_dist_pos hpos).ne']

/-- Reciprocal-tangent `(tan (φ - pointTopAngle s φ x y))⁻¹` when `0 < s - y sin φ - x cos φ`. -/
theorem inv_tan_sub_pointTopAngle {s φ x y : ℝ} (hpos : 0 < s - y * Real.sin φ - x * Real.cos φ) :
    (Real.tan (φ - pointTopAngle s φ x y))⁻¹ =
      (s * Real.cos φ - x) / (s * Real.sin φ - y) := by
  rw [tan_sub_pointTopAngle hpos, inv_div]

/-! ### Generalized horizontal-pair angle identities -/

/-- Cotangent difference identity for any horizontally separated pair `(x₀, y₀)` and
`(x₀ + a, y₀)` in the open source half-plane. -/
theorem cot_sub_pointTopAngle_sub_add {s φ x₀ y₀ a : ℝ}
    (hpos₁ : 0 < s - y₀ * Real.sin φ - x₀ * Real.cos φ)
    (hpos₂ : 0 < s - y₀ * Real.sin φ - (x₀ + a) * Real.cos φ) :
    Real.cot (φ - pointTopAngle s φ x₀ y₀) -
        Real.cot (φ - pointTopAngle s φ (x₀ + a) y₀) =
      a / (s * Real.sin φ - y₀) := by
  rw [cot_sub_pointTopAngle hpos₁, cot_sub_pointTopAngle hpos₂, ← sub_div]
  congr 1; ring

/-- Sine of the difference of top-view angles for `(x₀, y₀)` and `(x₀ + a, y₀)` in the open
source half-plane. -/
theorem sin_pointTopAngle_sub_add {s φ x₀ y₀ a : ℝ}
    (hpos₁ : 0 < s - y₀ * Real.sin φ - x₀ * Real.cos φ)
    (hpos₂ : 0 < s - y₀ * Real.sin φ - (x₀ + a) * Real.cos φ) :
    Real.sin (pointTopAngle s φ x₀ y₀ - pointTopAngle s φ (x₀ + a) y₀) =
      a * (s * Real.sin φ - y₀) /
        (Real.sqrt ((s * Real.cos φ - x₀) ^ 2 + (s * Real.sin φ - y₀) ^ 2) *
          Real.sqrt ((s * Real.cos φ - (x₀ + a)) ^ 2 + (s * Real.sin φ - y₀) ^ 2)) := by
  have hang : pointTopAngle s φ x₀ y₀ - pointTopAngle s φ (x₀ + a) y₀ =
      (φ - pointTopAngle s φ (x₀ + a) y₀) - (φ - pointTopAngle s φ x₀ y₀) := by ring
  rw [hang, Real.sin_sub, sin_sub_pointTopAngle hpos₂, cos_sub_pointTopAngle hpos₁,
    cos_sub_pointTopAngle hpos₂, sin_sub_pointTopAngle hpos₁]
  set R₁ := Real.sqrt ((s * Real.cos φ - x₀) ^ 2 + (s * Real.sin φ - y₀) ^ 2)
  set R₂ := Real.sqrt ((s * Real.cos φ - (x₀ + a)) ^ 2 + (s * Real.sin φ - y₀) ^ 2)
  ring

/-- Non-vanishing characterization for `sin (pointTopAngle s φ x₀ y₀ -
pointTopAngle s φ (x₀ + a) y₀)` in the open source half-plane. -/
theorem sin_pointTopAngle_sub_add_ne_zero_iff {s φ x₀ y₀ a : ℝ}
    (hpos₁ : 0 < s - y₀ * Real.sin φ - x₀ * Real.cos φ)
    (hpos₂ : 0 < s - y₀ * Real.sin φ - (x₀ + a) * Real.cos φ) :
    Real.sin (pointTopAngle s φ x₀ y₀ - pointTopAngle s φ (x₀ + a) y₀) ≠ 0 ↔
      a ≠ 0 ∧ s * Real.sin φ - y₀ ≠ 0 := by
  rw [sin_pointTopAngle_sub_add hpos₁ hpos₂, div_ne_zero_iff, mul_ne_zero_iff]
  have hR : Real.sqrt ((s * Real.cos φ - x₀) ^ 2 + (s * Real.sin φ - y₀) ^ 2) *
      Real.sqrt ((s * Real.cos φ - (x₀ + a)) ^ 2 + (s * Real.sin φ - y₀) ^ 2) ≠ 0 :=
    mul_ne_zero (sqrt_source_dist_pos hpos₁).ne' (sqrt_source_dist_pos hpos₂).ne'
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hR⟩⟩

private lemma mul_div_sin_pointTopAngle_cancel {s φ x₀ y₀ a A : ℝ}
    (hpos₁ : 0 < s - y₀ * Real.sin φ - x₀ * Real.cos φ)
    (hpos₂ : 0 < s - y₀ * Real.sin φ - (x₀ + a) * Real.cos φ)
    (ha : a ≠ 0) (hy : s * Real.sin φ - y₀ ≠ 0) :
    a * ((A / Real.sqrt ((s * Real.cos φ - x₀) ^ 2 + (s * Real.sin φ - y₀) ^ 2)) *
        ((s * Real.sin φ - y₀) /
          Real.sqrt ((s * Real.cos φ - (x₀ + a)) ^ 2 + (s * Real.sin φ - y₀) ^ 2)) /
      Real.sin (pointTopAngle s φ x₀ y₀ - pointTopAngle s φ (x₀ + a) y₀)) = A := by
  rw [sin_pointTopAngle_sub_add hpos₁ hpos₂]
  set R₁ := Real.sqrt ((s * Real.cos φ - x₀) ^ 2 + (s * Real.sin φ - y₀) ^ 2)
  set R₂ := Real.sqrt ((s * Real.cos φ - (x₀ + a)) ^ 2 + (s * Real.sin φ - y₀) ^ 2)
  have hR₁ : R₁ ≠ 0 := (sqrt_source_dist_pos hpos₁).ne'
  have hR₂ : R₂ ≠ 0 := (sqrt_source_dist_pos hpos₂).ne'
  field_simp [ha, hy, hR₁, hR₂]

private lemma mul_div_sin_pointTopAngle_cancel_right {s φ x₀ y₀ a A : ℝ}
    (hpos₁ : 0 < s - y₀ * Real.sin φ - x₀ * Real.cos φ)
    (hpos₂ : 0 < s - y₀ * Real.sin φ - (x₀ + a) * Real.cos φ)
    (ha : a ≠ 0) (hy : s * Real.sin φ - y₀ ≠ 0) :
    a * ((A / Real.sqrt ((s * Real.cos φ - (x₀ + a)) ^ 2 + (s * Real.sin φ - y₀) ^ 2)) *
        ((s * Real.sin φ - y₀) /
          Real.sqrt ((s * Real.cos φ - x₀) ^ 2 + (s * Real.sin φ - y₀) ^ 2)) /
      Real.sin (pointTopAngle s φ x₀ y₀ - pointTopAngle s φ (x₀ + a) y₀)) = A := by
  have hswap :
      (A / Real.sqrt ((s * Real.cos φ - (x₀ + a)) ^ 2 + (s * Real.sin φ - y₀) ^ 2)) *
        ((s * Real.sin φ - y₀) /
          Real.sqrt ((s * Real.cos φ - x₀) ^ 2 + (s * Real.sin φ - y₀) ^ 2)) =
      (A / Real.sqrt ((s * Real.cos φ - x₀) ^ 2 + (s * Real.sin φ - y₀) ^ 2)) *
        ((s * Real.sin φ - y₀) /
          Real.sqrt ((s * Real.cos φ - (x₀ + a)) ^ 2 + (s * Real.sin φ - y₀) ^ 2)) := by ring
  rw [hswap]
  exact mul_div_sin_pointTopAngle_cancel hpos₁ hpos₂ ha hy

/-- Generalized vertical-offset identity `s sin φ - y₀ = a * sin (φ - γ₂) * sin (φ - γ₁) /
sin (γ₁ - γ₂)` for any `(x₀, y₀)` and `(x₀ + a, y₀)` with `a ≠ 0`. -/
theorem sin_mul_sub_eq_of_pointTopAngle_add {s φ x₀ y₀ a : ℝ}
    (hpos₁ : 0 < s - y₀ * Real.sin φ - x₀ * Real.cos φ)
    (hpos₂ : 0 < s - y₀ * Real.sin φ - (x₀ + a) * Real.cos φ) (ha : a ≠ 0) :
    s * Real.sin φ - y₀ =
      a * (Real.sin (φ - pointTopAngle s φ (x₀ + a) y₀) *
          Real.sin (φ - pointTopAngle s φ x₀ y₀) /
        Real.sin (pointTopAngle s φ x₀ y₀ - pointTopAngle s φ (x₀ + a) y₀)) := by
  by_cases hy : s * Real.sin φ - y₀ = 0
  · rw [sin_sub_pointTopAngle hpos₂, hy, zero_div, zero_mul, zero_div, mul_zero]
  · rw [mul_comm (Real.sin (φ - pointTopAngle s φ (x₀ + a) y₀)),
      sin_sub_pointTopAngle hpos₁, sin_sub_pointTopAngle hpos₂,
      mul_div_sin_pointTopAngle_cancel hpos₁ hpos₂ ha hy]

/-- Generalized left horizontal-offset identity `s cos φ - x₀ = a * sin (φ - γ₂) * cos (φ - γ₁) /
sin (γ₁ - γ₂)` for `(x₀, y₀)` and `(x₀ + a, y₀)` with `a ≠ 0` and `s sin φ - y₀ ≠ 0`. -/
theorem cos_mul_sub_left_eq_of_pointTopAngle_add {s φ x₀ y₀ a : ℝ}
    (hpos₁ : 0 < s - y₀ * Real.sin φ - x₀ * Real.cos φ)
    (hpos₂ : 0 < s - y₀ * Real.sin φ - (x₀ + a) * Real.cos φ)
    (ha : a ≠ 0) (hy : s * Real.sin φ - y₀ ≠ 0) :
    s * Real.cos φ - x₀ =
      a * (Real.sin (φ - pointTopAngle s φ (x₀ + a) y₀) *
          Real.cos (φ - pointTopAngle s φ x₀ y₀) /
        Real.sin (pointTopAngle s φ x₀ y₀ - pointTopAngle s φ (x₀ + a) y₀)) := by
  rw [mul_comm (Real.sin (φ - pointTopAngle s φ (x₀ + a) y₀)),
    cos_sub_pointTopAngle hpos₁, sin_sub_pointTopAngle hpos₂,
    mul_div_sin_pointTopAngle_cancel hpos₁ hpos₂ ha hy]

/-- Generalized right horizontal-offset identity `s cos φ - (x₀ + a) = a * cos (φ - γ₂) *
sin (φ - γ₁) / sin (γ₁ - γ₂)` for `(x₀, y₀)` and `(x₀ + a, y₀)` with `a ≠ 0` and
`s sin φ - y₀ ≠ 0`. -/
theorem cos_mul_sub_right_eq_of_pointTopAngle_add {s φ x₀ y₀ a : ℝ}
    (hpos₁ : 0 < s - y₀ * Real.sin φ - x₀ * Real.cos φ)
    (hpos₂ : 0 < s - y₀ * Real.sin φ - (x₀ + a) * Real.cos φ)
    (ha : a ≠ 0) (hy : s * Real.sin φ - y₀ ≠ 0) :
    s * Real.cos φ - (x₀ + a) =
      a * (Real.cos (φ - pointTopAngle s φ (x₀ + a) y₀) *
          Real.sin (φ - pointTopAngle s φ x₀ y₀) /
        Real.sin (pointTopAngle s φ x₀ y₀ - pointTopAngle s φ (x₀ + a) y₀)) := by
  rw [cos_sub_pointTopAngle hpos₂, sin_sub_pointTopAngle hpos₁,
    mul_div_sin_pointTopAngle_cancel_right hpos₁ hpos₂ ha hy]

/-- Generalized projected source-distance identity `s - x₀ cos φ - y₀ sin φ = a * cos γ₁ *
sin (φ - γ₂) / sin (γ₁ - γ₂)` for `(x₀, y₀)` and `(x₀ + a, y₀)`. -/
theorem source_sub_left_eq_of_pointTopAngle_add {s φ x₀ y₀ a : ℝ}
    (hpos₁ : 0 < s - y₀ * Real.sin φ - x₀ * Real.cos φ)
    (hpos₂ : 0 < s - y₀ * Real.sin φ - (x₀ + a) * Real.cos φ)
    (ha : a ≠ 0) (hy : s * Real.sin φ - y₀ ≠ 0) :
    s - x₀ * Real.cos φ - y₀ * Real.sin φ =
      a * (Real.cos (pointTopAngle s φ x₀ y₀) *
          Real.sin (φ - pointTopAngle s φ (x₀ + a) y₀) /
        Real.sin (pointTopAngle s φ x₀ y₀ - pointTopAngle s φ (x₀ + a) y₀)) := by
  rw [cos_pointTopAngle hpos₁, sin_sub_pointTopAngle hpos₂,
    mul_div_sin_pointTopAngle_cancel hpos₁ hpos₂ ha hy]
  ring

/-- Generalized projected source-distance identity `s - (x₀ + a) cos φ - y₀ sin φ = a * cos γ₂ *
sin (φ - γ₁) / sin (γ₁ - γ₂)` for `(x₀, y₀)` and `(x₀ + a, y₀)`. -/
theorem source_sub_right_eq_of_pointTopAngle_add {s φ x₀ y₀ a : ℝ}
    (hpos₁ : 0 < s - y₀ * Real.sin φ - x₀ * Real.cos φ)
    (hpos₂ : 0 < s - y₀ * Real.sin φ - (x₀ + a) * Real.cos φ)
    (ha : a ≠ 0) (hy : s * Real.sin φ - y₀ ≠ 0) :
    s - (x₀ + a) * Real.cos φ - y₀ * Real.sin φ =
      a * (Real.cos (pointTopAngle s φ (x₀ + a) y₀) *
          Real.sin (φ - pointTopAngle s φ x₀ y₀) /
        Real.sin (pointTopAngle s φ x₀ y₀ - pointTopAngle s φ (x₀ + a) y₀)) := by
  rw [cos_pointTopAngle hpos₂, sin_sub_pointTopAngle hpos₁,
    mul_div_sin_pointTopAngle_cancel_right hpos₁ hpos₂ ha hy]
  ring

/-- Grid-aligned horizontal-pair cotangent difference for `(nx * a, y₀)` and `((nx + 1) * a, y₀)`
at arbitrary vertical coordinate `y₀`. -/
theorem cot_sub_pointTopAngle_nx_sub_succ {s a φ y₀ : ℝ} {nx : ℤ}
    (hpos₁ : 0 < s - y₀ * Real.sin φ - nx * a * Real.cos φ)
    (hpos₂ : 0 < s - y₀ * Real.sin φ - (nx + 1) * a * Real.cos φ) :
    Real.cot (φ - pointTopAngle s φ (nx * a) y₀) -
        Real.cot (φ - pointTopAngle s φ ((nx + 1) * a) y₀) =
      a / (s * Real.sin φ - y₀) := by
  have hnx : ((nx : ℝ) + 1) * a = nx * a + a := by ring
  rw [hnx] at hpos₂ ⊢
  exact cot_sub_pointTopAngle_sub_add hpos₁ hpos₂

/-- Grid-aligned vertical-offset identity for `(nx * a, y₀)` and `((nx + 1) * a, y₀)` at arbitrary
`y₀` when `a ≠ 0`. -/
theorem sin_mul_sub_eq_of_pointTopAngle_nx {s a φ y₀ : ℝ} {nx : ℤ}
    (hpos₁ : 0 < s - y₀ * Real.sin φ - nx * a * Real.cos φ)
    (hpos₂ : 0 < s - y₀ * Real.sin φ - (nx + 1) * a * Real.cos φ) (ha : a ≠ 0) :
    s * Real.sin φ - y₀ =
      a * (Real.sin (φ - pointTopAngle s φ ((nx + 1) * a) y₀) *
          Real.sin (φ - pointTopAngle s φ (nx * a) y₀) /
        Real.sin (pointTopAngle s φ (nx * a) y₀ - pointTopAngle s φ ((nx + 1) * a) y₀)) := by
  have hnx : ((nx : ℝ) + 1) * a = nx * a + a := by ring
  rw [hnx] at hpos₂ ⊢
  exact sin_mul_sub_eq_of_pointTopAngle_add hpos₁ hpos₂ ha

/-- Grid-aligned left horizontal-offset identity for `(nx * a, y₀)` and `((nx + 1) * a, y₀)` at
arbitrary `y₀` when `a ≠ 0` and `s sin φ - y₀ ≠ 0`. -/
theorem cos_mul_sub_left_eq_of_pointTopAngle_nx {s a φ y₀ : ℝ} {nx : ℤ}
    (hpos₁ : 0 < s - y₀ * Real.sin φ - nx * a * Real.cos φ)
    (hpos₂ : 0 < s - y₀ * Real.sin φ - (nx + 1) * a * Real.cos φ)
    (ha : a ≠ 0) (hy : s * Real.sin φ - y₀ ≠ 0) :
    s * Real.cos φ - nx * a =
      a * (Real.sin (φ - pointTopAngle s φ ((nx + 1) * a) y₀) *
          Real.cos (φ - pointTopAngle s φ (nx * a) y₀) /
        Real.sin (pointTopAngle s φ (nx * a) y₀ - pointTopAngle s φ ((nx + 1) * a) y₀)) := by
  have hnx : ((nx : ℝ) + 1) * a = nx * a + a := by ring
  rw [hnx] at hpos₂ ⊢
  exact cos_mul_sub_left_eq_of_pointTopAngle_add hpos₁ hpos₂ ha hy

/-- Grid-aligned right horizontal-offset identity for `(nx * a, y₀)` and `((nx + 1) * a, y₀)` at
arbitrary `y₀` when `a ≠ 0` and `s sin φ - y₀ ≠ 0`. -/
theorem cos_mul_sub_right_eq_of_pointTopAngle_nx {s a φ y₀ : ℝ} {nx : ℤ}
    (hpos₁ : 0 < s - y₀ * Real.sin φ - nx * a * Real.cos φ)
    (hpos₂ : 0 < s - y₀ * Real.sin φ - (nx + 1) * a * Real.cos φ)
    (ha : a ≠ 0) (hy : s * Real.sin φ - y₀ ≠ 0) :
    s * Real.cos φ - (nx + 1) * a =
      a * (Real.cos (φ - pointTopAngle s φ ((nx + 1) * a) y₀) *
          Real.sin (φ - pointTopAngle s φ (nx * a) y₀) /
        Real.sin (pointTopAngle s φ (nx * a) y₀ - pointTopAngle s φ ((nx + 1) * a) y₀)) := by
  have hnx : ((nx : ℝ) + 1) * a = nx * a + a := by ring
  rw [hnx] at hpos₂ ⊢
  exact cos_mul_sub_right_eq_of_pointTopAngle_add hpos₁ hpos₂ ha hy

/-! ### Voxel vertex angles `\gamma_{n, j, φ}` and edge relations -/

/-- Top-view angle `γ_{n, j, φ} ∈ (-π / 2, π / 2)` from the rotated X-ray source to the `corner`-th
vertex (`0, 1, 2, 3` corresponding to `j = 1, 2, 3, 4`) of voxel `(nx, ny)`. -/
def vertexAngle (s a b φ : ℝ) (nx ny : ℤ) (corner : Fin 4) : ℝ :=
  pointTopAngle s φ (voxelVertex2D a b nx ny corner 0) (voxelVertex2D a b nx ny corner 1)

theorem vertexAngle_def (s a b φ : ℝ) (nx ny : ℤ) (corner : Fin 4) :
    vertexAngle s a b φ nx ny corner =
      pointTopAngle s φ (voxelVertex2D a b nx ny corner 0) (voxelVertex2D a b nx ny corner 1) :=
  rfl

/-- Every voxel vertex angle lies in `(-π / 2, π / 2)`. -/
theorem vertexAngle_mem_Ioo (s a b φ : ℝ) (nx ny : ℤ) (corner : Fin 4) :
    vertexAngle s a b φ nx ny corner ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  pointTopAngle_mem_Ioo _ _ _ _

/-- The cosine of every voxel vertex angle is strictly positive. -/
theorem cos_vertexAngle_pos (s a b φ : ℝ) (nx ny : ℤ) (corner : Fin 4) :
    0 < Real.cos (vertexAngle s a b φ nx ny corner) :=
  cos_pointTopAngle_pos _ _ _ _

theorem vertexAngle_zero_eq (s a b φ : ℝ) (nx ny : ℤ) :
    vertexAngle s a b φ nx ny 0 = pointTopAngle s φ (nx * a) (ny * b) := rfl

theorem vertexAngle_one_eq (s a b φ : ℝ) (nx ny : ℤ) :
    vertexAngle s a b φ nx ny 1 = pointTopAngle s φ ((nx + 1) * a) (ny * b) := rfl

theorem vertexAngle_two_eq (s a b φ : ℝ) (nx ny : ℤ) :
    vertexAngle s a b φ nx ny 2 = pointTopAngle s φ ((nx + 1) * a) ((ny + 1) * b) := rfl

theorem vertexAngle_three_eq (s a b φ : ℝ) (nx ny : ℤ) :
    vertexAngle s a b φ nx ny 3 = pointTopAngle s φ (nx * a) ((ny + 1) * b) := rfl

/-- Tangent formula for the first vertex angle `γ_{n, 1, φ}` (`corner = 0`). -/
@[simp, grind =] theorem tan_vertexAngle_zero (s a b φ : ℝ) (nx ny : ℤ) :
    Real.tan (vertexAngle s a b φ nx ny 0) =
      (ny * b * Real.cos φ - nx * a * Real.sin φ) /
        (s - ny * b * Real.sin φ - nx * a * Real.cos φ) := Real.tan_arctan _

/-- Tangent formula for the second vertex angle `γ_{n, 2, φ}` (`corner = 1`). -/
@[simp, grind =] theorem tan_vertexAngle_one (s a b φ : ℝ) (nx ny : ℤ) :
    Real.tan (vertexAngle s a b φ nx ny 1) =
      (ny * b * Real.cos φ - (nx + 1) * a * Real.sin φ) /
        (s - ny * b * Real.sin φ - (nx + 1) * a * Real.cos φ) := Real.tan_arctan _

/-- Tangent formula for the third vertex angle `γ_{n, 3, φ}` (`corner = 2`). -/
@[simp, grind =] theorem tan_vertexAngle_two (s a b φ : ℝ) (nx ny : ℤ) :
    Real.tan (vertexAngle s a b φ nx ny 2) =
      ((ny + 1) * b * Real.cos φ - (nx + 1) * a * Real.sin φ) /
        (s - (ny + 1) * b * Real.sin φ - (nx + 1) * a * Real.cos φ) := Real.tan_arctan _

/-- Tangent formula for the fourth vertex angle `γ_{n, 4, φ}` (`corner = 3`). -/
@[simp, grind =] theorem tan_vertexAngle_three (s a b φ : ℝ) (nx ny : ℤ) :
    Real.tan (vertexAngle s a b φ nx ny 3) =
      ((ny + 1) * b * Real.cos φ - nx * a * Real.sin φ) /
        (s - (ny + 1) * b * Real.sin φ - nx * a * Real.cos φ) := Real.tan_arctan _

/-- Cotangent difference `cot (φ - γ_{n, 1, φ}) - cot (φ - γ_{n, 2, φ}) = a / (s sin φ - ny * b)`
for the bottom horizontal edge of voxel `(nx, ny)`. -/
theorem cot_sub_vertexAngle_zero_sub_one {s a b φ : ℝ} {nx ny : ℤ}
    (hpos₁ : 0 < s - ny * b * Real.sin φ - nx * a * Real.cos φ)
    (hpos₂ : 0 < s - ny * b * Real.sin φ - (nx + 1) * a * Real.cos φ) :
    Real.cot (φ - vertexAngle s a b φ nx ny 0) -
        Real.cot (φ - vertexAngle s a b φ nx ny 1) =
      a / (s * Real.sin φ - ny * b) :=
  cot_sub_pointTopAngle_nx_sub_succ hpos₁ hpos₂

/-- Cotangent difference `cot (φ - γ_{n, 4, φ}) - cot (φ - γ_{n, 3, φ}) =
a / (s sin φ - (ny + 1) * b)` for the top horizontal edge of voxel `(nx, ny)`. -/
theorem cot_sub_vertexAngle_three_sub_two {s a b φ : ℝ} {nx ny : ℤ}
    (hpos₄ : 0 < s - (ny + 1) * b * Real.sin φ - nx * a * Real.cos φ)
    (hpos₃ : 0 < s - (ny + 1) * b * Real.sin φ - (nx + 1) * a * Real.cos φ) :
    Real.cot (φ - vertexAngle s a b φ nx ny 3) -
        Real.cot (φ - vertexAngle s a b φ nx ny 2) =
      a / (s * Real.sin φ - (ny + 1) * b) :=
  cot_sub_pointTopAngle_nx_sub_succ hpos₄ hpos₃

/-- Non-vanishing characterization for `sin (γ_{n, 1, φ} - γ_{n, 2, φ})`. -/
theorem sin_vertexAngle_zero_sub_one_ne_zero_iff {s a b φ : ℝ} {nx ny : ℤ}
    (hpos₁ : 0 < s - ny * b * Real.sin φ - nx * a * Real.cos φ)
    (hpos₂ : 0 < s - ny * b * Real.sin φ - (nx + 1) * a * Real.cos φ) :
    Real.sin (vertexAngle s a b φ nx ny 0 - vertexAngle s a b φ nx ny 1) ≠ 0 ↔
      a ≠ 0 ∧ s * Real.sin φ - ny * b ≠ 0 := by
  have hnx : ((nx : ℝ) + 1) * a = nx * a + a := by ring
  rw [vertexAngle_zero_eq, vertexAngle_one_eq, hnx]
  rw [hnx] at hpos₂
  exact sin_pointTopAngle_sub_add_ne_zero_iff hpos₁ hpos₂

/-- Vertical source-offset relation `s sin φ - ny * b = a * sin (φ - γ_{n, 2, φ}) *
sin (φ - γ_{n, 1, φ}) / sin (γ_{n, 1, φ} - γ_{n, 2, φ})` when `a ≠ 0`. -/
theorem sin_mul_sub_ny_eq_vertexAngle {s a b φ : ℝ} {nx ny : ℤ}
    (hpos₁ : 0 < s - ny * b * Real.sin φ - nx * a * Real.cos φ)
    (hpos₂ : 0 < s - ny * b * Real.sin φ - (nx + 1) * a * Real.cos φ) (ha : a ≠ 0) :
    s * Real.sin φ - ny * b =
      a * (Real.sin (φ - vertexAngle s a b φ nx ny 1) *
          Real.sin (φ - vertexAngle s a b φ nx ny 0) /
        Real.sin (vertexAngle s a b φ nx ny 0 - vertexAngle s a b φ nx ny 1)) :=
  sin_mul_sub_eq_of_pointTopAngle_nx hpos₁ hpos₂ ha

/-- Top-edge vertical source-offset relation `s sin φ - (ny + 1) * b = a * sin (φ - γ_{n, 3, φ}) *
sin (φ - γ_{n, 4, φ}) / sin (γ_{n, 4, φ} - γ_{n, 3, φ})` when `a ≠ 0`. -/
theorem sin_mul_sub_ny_succ_eq_vertexAngle {s a b φ : ℝ} {nx ny : ℤ}
    (hpos₄ : 0 < s - (ny + 1) * b * Real.sin φ - nx * a * Real.cos φ)
    (hpos₃ : 0 < s - (ny + 1) * b * Real.sin φ - (nx + 1) * a * Real.cos φ) (ha : a ≠ 0) :
    s * Real.sin φ - (ny + 1) * b =
      a * (Real.sin (φ - vertexAngle s a b φ nx ny 2) *
          Real.sin (φ - vertexAngle s a b φ nx ny 3) /
        Real.sin (vertexAngle s a b φ nx ny 3 - vertexAngle s a b φ nx ny 2)) :=
  sin_mul_sub_eq_of_pointTopAngle_nx hpos₄ hpos₃ ha

/-- Left horizontal source-offset relation `s cos φ - nx * a = a * sin (φ - γ_{n, 2, φ}) *
cos (φ - γ_{n, 1, φ}) / sin (γ_{n, 1, φ} - γ_{n, 2, φ})` when `a ≠ 0` and
`s sin φ - ny * b ≠ 0`. -/
theorem cos_mul_sub_nx_eq_vertexAngle {s a b φ : ℝ} {nx ny : ℤ}
    (hpos₁ : 0 < s - ny * b * Real.sin φ - nx * a * Real.cos φ)
    (hpos₂ : 0 < s - ny * b * Real.sin φ - (nx + 1) * a * Real.cos φ)
    (ha : a ≠ 0) (hy : s * Real.sin φ - ny * b ≠ 0) :
    s * Real.cos φ - nx * a =
      a * (Real.sin (φ - vertexAngle s a b φ nx ny 1) *
          Real.cos (φ - vertexAngle s a b φ nx ny 0) /
        Real.sin (vertexAngle s a b φ nx ny 0 - vertexAngle s a b φ nx ny 1)) :=
  cos_mul_sub_left_eq_of_pointTopAngle_nx hpos₁ hpos₂ ha hy

/-- Right horizontal source-offset relation `s cos φ - (nx + 1) * a = a * cos (φ - γ_{n, 2, φ}) *
sin (φ - γ_{n, 1, φ}) / sin (γ_{n, 1, φ} - γ_{n, 2, φ})` when `a ≠ 0` and
`s sin φ - ny * b ≠ 0`. -/
theorem cos_mul_sub_nx_succ_eq_vertexAngle {s a b φ : ℝ} {nx ny : ℤ}
    (hpos₁ : 0 < s - ny * b * Real.sin φ - nx * a * Real.cos φ)
    (hpos₂ : 0 < s - ny * b * Real.sin φ - (nx + 1) * a * Real.cos φ)
    (ha : a ≠ 0) (hy : s * Real.sin φ - ny * b ≠ 0) :
    s * Real.cos φ - (nx + 1) * a =
      a * (Real.cos (φ - vertexAngle s a b φ nx ny 1) *
          Real.sin (φ - vertexAngle s a b φ nx ny 0) /
        Real.sin (vertexAngle s a b φ nx ny 0 - vertexAngle s a b φ nx ny 1)) :=
  cos_mul_sub_right_eq_of_pointTopAngle_nx hpos₁ hpos₂ ha hy

/-- Top-edge left horizontal source-offset relation `s cos φ - nx * a = a * sin (φ - γ_{n, 3, φ}) *
cos (φ - γ_{n, 4, φ}) / sin (γ_{n, 4, φ} - γ_{n, 3, φ})` when `a ≠ 0` and
`s sin φ - (ny + 1) * b ≠ 0`. -/
theorem cos_mul_sub_nx_eq_vertexAngle_top {s a b φ : ℝ} {nx ny : ℤ}
    (hpos₄ : 0 < s - (ny + 1) * b * Real.sin φ - nx * a * Real.cos φ)
    (hpos₃ : 0 < s - (ny + 1) * b * Real.sin φ - (nx + 1) * a * Real.cos φ)
    (ha : a ≠ 0) (hy : s * Real.sin φ - (ny + 1) * b ≠ 0) :
    s * Real.cos φ - nx * a =
      a * (Real.sin (φ - vertexAngle s a b φ nx ny 2) *
          Real.cos (φ - vertexAngle s a b φ nx ny 3) /
        Real.sin (vertexAngle s a b φ nx ny 3 - vertexAngle s a b φ nx ny 2)) :=
  cos_mul_sub_left_eq_of_pointTopAngle_nx hpos₄ hpos₃ ha hy

/-- Top-edge right horizontal source-offset relation `s cos φ - (nx + 1) * a =
a * cos (φ - γ_{n, 3, φ}) * sin (φ - γ_{n, 4, φ}) / sin (γ_{n, 4, φ} - γ_{n, 3, φ})` when `a ≠ 0`
and `s sin φ - (ny + 1) * b ≠ 0`. -/
theorem cos_mul_sub_nx_succ_eq_vertexAngle_top {s a b φ : ℝ} {nx ny : ℤ}
    (hpos₄ : 0 < s - (ny + 1) * b * Real.sin φ - nx * a * Real.cos φ)
    (hpos₃ : 0 < s - (ny + 1) * b * Real.sin φ - (nx + 1) * a * Real.cos φ)
    (ha : a ≠ 0) (hy : s * Real.sin φ - (ny + 1) * b ≠ 0) :
    s * Real.cos φ - (nx + 1) * a =
      a * (Real.cos (φ - vertexAngle s a b φ nx ny 2) *
          Real.sin (φ - vertexAngle s a b φ nx ny 3) /
        Real.sin (vertexAngle s a b φ nx ny 3 - vertexAngle s a b φ nx ny 2)) :=
  cos_mul_sub_right_eq_of_pointTopAngle_nx hpos₄ hpos₃ ha hy

end VertexAngles

end Papers.arxiv_2511_12235
