module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Moreno Pintore and Bruno Després,
"A 3D Machine Learning based Volume Of Fluid scheme without explicit interface reconstruction",
arXiv:2507.05218 (v1), https://arxiv.org/abs/2507.05218. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Synthetic Training Geometries, Spherical Sampling, and 3D Parameterizations

Formalization of the synthetic fluid interface geometries, Archimedes cylinder-to-sphere
sampling, Fibonacci spiral sphere discretization, 3D Euler rotation matrices, normalized central
cell and stencil cube, parametric one-, two-, and three-plane half-space intersections,
parametric ellipsoids, convex-hull ellipsoid polytopes, Appendix A ellipsoid scaling endpoints,
and fluid-interchange non-convexity from Section 2.2 and Appendix A (`\label{sec:params}`) of
Moreno Pintore and Bruno Després, *A 3D Machine Learning based Volume Of Fluid scheme without
explicit interface reconstruction* (`arXiv:2507.05218v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations and source correspondence

- **Appendix A, Remark A.1 (`\label{rem:sphere_sampl}`, lines 1249–1261)**:
  `archimedesCylinderMap`, `archimedesCylinderMap_mem_cylinder`, `archimedesCylinderToSphere`,
  `archimedesSphereMap`, `archimedesSphereMap_eq_cylinderToSphere`, `sum_sq_archimedesSphereMap`,
  `surjOn_archimedesSphereMap`, `archimedesSphereMap_two_mem_Icc_iff`.
- **Section 2.2, Remark 2.2 (`\label{rem:fibonacci}`, lines 339–362)**:
  `goldenRatio_eq_sqrt_five_add_one_div_two`, `fibonacciPhi`, `fibonacciTheta`,
  `fibonacciSpherePoint`, `fibonacciZ_mem_Ioo`, `fibonacciSpherePoint_eq_archimedes`,
  `sum_sq_fibonacciSpherePoint`, `ellipsoidAffineMap`,
  `ellipsoidAffineMap_fibonacci_mem_boundary`, `fibonacciEllipsoidPolytope`,
  `convex_fibonacciEllipsoidPolytope`, `convex_cartesianCell_inter_fibonacciEllipsoidPolytope`,
  `convex_normalizedCentralCell_inter_fibonacciEllipsoidPolytope`,
  `fibonacciEllipsoidPolytope_subset_closedEllipsoid`.
- **Appendix A, 3D Euler rotations (`\label{sec:params}`, lines 1291–1314)**: `rotX`, `rotY`,
  `rotZ`, `eulerRot`, `rotX_transpose_mul_self`, `rotY_transpose_mul_self`,
  `rotZ_transpose_mul_self`, `det_rotX`, `det_rotY`, `det_rotZ`, `eulerRot_zero`,
  `eulerRot_transpose_mul_self`, `det_eulerRot`, `eulerRot_mulVec_dotProduct`,
  `eulerRot_mulVec_sum_sq`.
- **Section 2.2 (lines 240–341) & Appendix A (lines 1245, 1265–1345)**: `normalizedCentralCell`,
  `volume_normalizedCentralCell`, `convex_normalizedCentralCell`, `normalizedStencilCube`,
  `normalizedCentralCell_subset_normalizedStencilCube`, `convex_normalizedStencilCube`,
  `halfSpace`, `convex_halfSpace`, `onePlaneHalfSpace`, `convex_onePlaneHalfSpace`,
  `onePlaneHalfSpace_coexistence_normalizedCentralCell`,
  `normalizedCentralCell_subset_onePlaneHalfSpace_one`, `twoPlaneRegion`, `convex_twoPlaneRegion`,
  `twoPlaneTranslation`, `twoPlaneTranslation_zero`,
  `twoPlaneTranslation_mem_normalizedCentralCell`, `twoPlaneParamRegion`,
  `convex_twoPlaneParamRegion`, `twoPlane_intersectionLine_on_planes`, `threePlaneRegion`,
  `convex_threePlaneRegion`, `threePlaneParamRegion`, `convex_threePlaneParamRegion`,
  `threePlaneParamRegion_centralCell_nonempty_witness`, `ellipsoidInterior`,
  `center_mem_ellipsoidInterior`, `convex_ellipsoidInterior`, `ellipsoidParamRadius`,
  `ellipsoidParamBox`, `ellipsoidEnclosingScale`,
  `normalizedCentralCell_subset_ellipsoidInterior_enclosingScale`, `ellipsoidTangentScale`,
  `disjoint_ellipsoidInterior_tangentScale_normalizedCentralCell`,
  `ellipsoidTangentScale_clampedPoint_mem_boundary`, `not_convex_compl_ellipsoidInterior`,
  `not_convex_compl_twoPlaneRegion_witness`, `not_convex_compl_threePlaneRegion_witness`.
-/

public section

namespace Papers.arxiv_2507_05218

open MeasureTheory Set
open scoped Matrix

/-! ### 1. Archimedes Cylinder-to-Sphere Parameterization -/
section ArchimedesSphere

/-- Parametric map `(θ₁, θ₂) ↦ (cos θ₁, sin θ₁, θ₂)` onto the unit cylinder of height `2`. -/
noncomputable def archimedesCylinderMap (θ₁ θ₂ : ℝ) : Fin 3 → ℝ := ![Real.cos θ₁, Real.sin θ₁, θ₂]
lemma archimedesCylinderMap_def (θ₁ θ₂ : ℝ) :
    archimedesCylinderMap θ₁ θ₂ = ![Real.cos θ₁, Real.sin θ₁, θ₂] := by rfl
@[simp, grind =] lemma archimedesCylinderMap_zero (θ₁ θ₂ : ℝ) :
    archimedesCylinderMap θ₁ θ₂ 0 = Real.cos θ₁ := by rfl
@[simp, grind =] lemma archimedesCylinderMap_one (θ₁ θ₂ : ℝ) :
    archimedesCylinderMap θ₁ θ₂ 1 = Real.sin θ₁ := by rfl
@[simp, grind =] lemma archimedesCylinderMap_two (θ₁ θ₂ : ℝ) :
    archimedesCylinderMap θ₁ θ₂ 2 = θ₂ := by rfl
/-- On `θ₂ ∈ [-1, 1]`, `archimedesCylinderMap` satisfies `a^2 + b^2 = 1` and `c ∈ [-1, 1]`. -/
theorem archimedesCylinderMap_mem_cylinder (θ₁ : ℝ) {θ₂ : ℝ} (hθ₂ : θ₂ ∈ Set.Icc (-1 : ℝ) 1) :
    archimedesCylinderMap θ₁ θ₂ 0 ^ 2 + archimedesCylinderMap θ₁ θ₂ 1 ^ 2 = 1 ∧
      archimedesCylinderMap θ₁ θ₂ 2 ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.cos_sq_add_sin_sq θ₁, hθ₂⟩
/-- Radial projection `(a, b, c) ↦ (√(1 - c²) a, √(1 - c²) b, c)` from cylinder to unit sphere. -/
noncomputable def archimedesCylinderToSphere (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt (1 - p 2 ^ 2) * p 0, Real.sqrt (1 - p 2 ^ 2) * p 1, p 2]
lemma archimedesCylinderToSphere_def (p : Fin 3 → ℝ) : archimedesCylinderToSphere p =
    ![Real.sqrt (1 - p 2 ^ 2) * p 0, Real.sqrt (1 - p 2 ^ 2) * p 1, p 2] := by rfl
@[simp, grind =] lemma archimedesCylinderToSphere_zero (p : Fin 3 → ℝ) :
    archimedesCylinderToSphere p 0 = Real.sqrt (1 - p 2 ^ 2) * p 0 := by rfl
@[simp, grind =] lemma archimedesCylinderToSphere_one (p : Fin 3 → ℝ) :
    archimedesCylinderToSphere p 1 = Real.sqrt (1 - p 2 ^ 2) * p 1 := by rfl
@[simp, grind =] lemma archimedesCylinderToSphere_two (p : Fin 3 → ℝ) :
    archimedesCylinderToSphere p 2 = p 2 := by rfl
/-- Archimedes cylinder-to-sphere map `(θ₁, θ₂) ↦ (√(1 - θ₂²) cos θ₁, √(1 - θ₂²) sin θ₁, θ₂)`. -/
noncomputable def archimedesSphereMap (θ₁ θ₂ : ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt (1 - θ₂ ^ 2) * Real.cos θ₁, Real.sqrt (1 - θ₂ ^ 2) * Real.sin θ₁, θ₂]
lemma archimedesSphereMap_def (θ₁ θ₂ : ℝ) : archimedesSphereMap θ₁ θ₂ =
    ![Real.sqrt (1 - θ₂ ^ 2) * Real.cos θ₁, Real.sqrt (1 - θ₂ ^ 2) * Real.sin θ₁, θ₂] := by rfl
@[simp, grind =] lemma archimedesSphereMap_zero (θ₁ θ₂ : ℝ) :
    archimedesSphereMap θ₁ θ₂ 0 = Real.sqrt (1 - θ₂ ^ 2) * Real.cos θ₁ := by rfl
@[simp, grind =] lemma archimedesSphereMap_one (θ₁ θ₂ : ℝ) :
    archimedesSphereMap θ₁ θ₂ 1 = Real.sqrt (1 - θ₂ ^ 2) * Real.sin θ₁ := by rfl
@[simp, grind =] lemma archimedesSphereMap_two (θ₁ θ₂ : ℝ) :
    archimedesSphereMap θ₁ θ₂ 2 = θ₂ := by rfl
/-- `archimedesSphereMap` factors as `archimedesCylinderToSphere ∘ archimedesCylinderMap`. -/
theorem archimedesSphereMap_eq_cylinderToSphere (θ₁ θ₂ : ℝ) :
    archimedesSphereMap θ₁ θ₂ = archimedesCylinderToSphere (archimedesCylinderMap θ₁ θ₂) := by
  ext d; fin_cases d <;> simp
/-- For every `θ₁ ∈ ℝ` and `θ₂ ∈ [-1, 1]`, `archimedesSphereMap θ₁ θ₂` lies on the unit sphere. -/
theorem sum_sq_archimedesSphereMap (θ₁ : ℝ) {θ₂ : ℝ} (hθ₂ : θ₂ ∈ Set.Icc (-1 : ℝ) 1) :
    archimedesSphereMap θ₁ θ₂ 0 ^ 2 + archimedesSphereMap θ₁ θ₂ 1 ^ 2 +
      archimedesSphereMap θ₁ θ₂ 2 ^ 2 = 1 := by
  have hsub : 0 ≤ 1 - θ₂ ^ 2 := sub_nonneg.mpr (by nlinarith [hθ₂.1, hθ₂.2])
  simp only [archimedesSphereMap_zero, archimedesSphereMap_one, archimedesSphereMap_two, mul_pow,
    Real.sq_sqrt hsub]; nlinarith [Real.cos_sq_add_sin_sq θ₁]
/-- Surjectivity of `archimedesSphereMap` from `[0, 2π] × [-1, 1]` onto the unit sphere. -/
theorem surjOn_archimedesSphereMap :
    Set.SurjOn (fun p : ℝ × ℝ ↦ archimedesSphereMap p.1 p.2)
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-1 : ℝ) 1)
      {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1} := by
  intro x hx; rw [Set.mem_ofPred_eq] at hx
  have hx₂ : x 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)],
    by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩
  let z : ℂ := ⟨x 0, x 1⟩
  have hnorm : Real.sqrt (1 - x 2 ^ 2) = ‖z‖ := by
    have hsq : ‖z‖ ^ 2 = 1 - x 2 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [z, ← sq]; linarith
    rw [← hsq, Real.sqrt_sq (norm_nonneg z)]
  let θ₁ : ℝ := if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
  have hθ₁ : θ₁ ∈ Set.Icc 0 (2 * Real.pi) := by
    dsimp [θ₁]; split_ifs with harg
    · exact ⟨harg, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
  have hcs : Real.cos θ₁ = Real.cos (Complex.arg z) ∧ Real.sin θ₁ = Real.sin (Complex.arg z) := by
    dsimp [θ₁]; split_ifs <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  refine ⟨(θ₁, x 2), ⟨hθ₁, hx₂⟩, ?_⟩
  ext d; fin_cases d <;>
    simp [hnorm, hcs.1, hcs.2, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, z]
/-- Spherical-zone preimage identity: `archimedesSphereMap θ₁ θ₂ 2 ∈ [z₁, z₂] ↔ θ₂ ∈ [z₁, z₂]`. -/
theorem archimedesSphereMap_two_mem_Icc_iff (θ₁ θ₂ z₁ z₂ : ℝ) :
    archimedesSphereMap θ₁ θ₂ 2 ∈ Set.Icc z₁ z₂ ↔ θ₂ ∈ Set.Icc z₁ z₂ := by simp
end ArchimedesSphere

/-! ### 2. Fibonacci Spiral Sphere Discretization -/
section FibonacciSpiral

/-- Mathlib's `Real.goldenRatio` equals `(√5 + 1) / 2`. -/
theorem goldenRatio_eq_sqrt_five_add_one_div_two :
    Real.goldenRatio = (Real.sqrt 5 + 1) / 2 := by ring
/-- Azimuthal angle `φ_i = 2 π i / G_R` of the `i`-th Fibonacci spiral point. -/
noncomputable def fibonacciPhi (i : ℕ) : ℝ := 2 * Real.pi * (i : ℝ) / Real.goldenRatio
lemma fibonacciPhi_def (i : ℕ) :
    fibonacciPhi i = 2 * Real.pi * (i : ℝ) / Real.goldenRatio := by rfl
/-- Polar angle `θ_i = arccos(1 - (2i + 1) / N)` of the `i`-th Fibonacci spiral point. -/
noncomputable def fibonacciTheta (N i : ℕ) : ℝ :=
  Real.arccos (1 - (2 * (i : ℝ) + 1) / (N : ℝ))
lemma fibonacciTheta_def (N i : ℕ) :
    fibonacciTheta N i = Real.arccos (1 - (2 * (i : ℝ) + 1) / (N : ℝ)) := by rfl
/-- Cartesian point `[cos φ_i sin θ_i, sin φ_i sin θ_i, cos θ_i]` of the `N`-point Fibonacci
spiral on the unit sphere. -/
noncomputable def fibonacciSpherePoint (N i : ℕ) : Fin 3 → ℝ :=
  ![Real.cos (fibonacciPhi i) * Real.sin (fibonacciTheta N i),
    Real.sin (fibonacciPhi i) * Real.sin (fibonacciTheta N i), Real.cos (fibonacciTheta N i)]
lemma fibonacciSpherePoint_def (N i : ℕ) : fibonacciSpherePoint N i =
    ![Real.cos (fibonacciPhi i) * Real.sin (fibonacciTheta N i),
      Real.sin (fibonacciPhi i) * Real.sin (fibonacciTheta N i),
      Real.cos (fibonacciTheta N i)] := by rfl
@[simp, grind =] lemma fibonacciSpherePoint_zero (N i : ℕ) : fibonacciSpherePoint N i 0 =
    Real.cos (fibonacciPhi i) * Real.sin (fibonacciTheta N i) := by rfl
@[simp, grind =] lemma fibonacciSpherePoint_one (N i : ℕ) : fibonacciSpherePoint N i 1 =
    Real.sin (fibonacciPhi i) * Real.sin (fibonacciTheta N i) := by rfl
@[simp, grind =] lemma fibonacciSpherePoint_two (N i : ℕ) :
    fibonacciSpherePoint N i 2 = Real.cos (fibonacciTheta N i) := by rfl
/-- For `i < N`, the Fibonacci axial height `1 - (2i + 1) / N` lies strictly in `(-1, 1)`. -/
theorem fibonacciZ_mem_Ioo {N i : ℕ} (hi : i < N) :
    1 - (2 * (i : ℝ) + 1) / (N : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
  exact ⟨by linarith [(div_lt_iff₀ hN).mpr (show 2 * (i : ℝ) + 1 < 2 * (N : ℝ) by linarith)],
    by linarith [div_pos (by positivity : (0 : ℝ) < 2 * (i : ℝ) + 1) hN]⟩
/-- For `i < N`, `fibonacciSpherePoint N i` coincides with `archimedesSphereMap` at height
`1 - (2i + 1) / N`. -/
theorem fibonacciSpherePoint_eq_archimedes {N i : ℕ} (hi : i < N) :
    fibonacciSpherePoint N i =
      archimedesSphereMap (fibonacciPhi i) (1 - (2 * (i : ℝ) + 1) / (N : ℝ)) := by
  have hz := fibonacciZ_mem_Ioo hi
  ext d; fin_cases d
  · simp [fibonacciTheta_def, Real.sin_arccos, mul_comm]
  · simp [fibonacciTheta_def, Real.sin_arccos, mul_comm]
  · simp [fibonacciTheta_def, Real.cos_arccos hz.1.le hz.2.le]
/-- Every Fibonacci spiral point `fibonacciSpherePoint N i` (`i < N`) lies on the unit sphere. -/
theorem sum_sq_fibonacciSpherePoint {N i : ℕ} (hi : i < N) :
    fibonacciSpherePoint N i 0 ^ 2 + fibonacciSpherePoint N i 1 ^ 2 +
      fibonacciSpherePoint N i 2 ^ 2 = 1 := by
  have hz := fibonacciZ_mem_Ioo hi
  rw [fibonacciSpherePoint_eq_archimedes hi]
  exact sum_sq_archimedesSphereMap _ ⟨hz.1.le, hz.2.le⟩
end FibonacciSpiral

/-! ### 3. 3D Euler Rotation Matrices -/
section EulerRotations

/-- Elementary 3D rotation matrix around the `x`-axis by angle `θ`. -/
noncomputable def rotX (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 1, 1 => Real.cos θ | 1, 2 => -Real.sin θ
    | 2, 1 => Real.sin θ | 2, 2 => Real.cos θ | _, _ => 0
lemma rotX_def (θ : ℝ) : rotX θ = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 1, 1 => Real.cos θ | 1, 2 => -Real.sin θ
    | 2, 1 => Real.sin θ | 2, 2 => Real.cos θ | _, _ => 0 := by rfl
/-- Elementary 3D rotation matrix around the `y`-axis by angle `θ`. -/
noncomputable def rotY (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ | 0, 2 => Real.sin θ | 1, 1 => 1
    | 2, 0 => -Real.sin θ | 2, 2 => Real.cos θ | _, _ => 0
lemma rotY_def (θ : ℝ) : rotY θ = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ | 0, 2 => Real.sin θ | 1, 1 => 1
    | 2, 0 => -Real.sin θ | 2, 2 => Real.cos θ | _, _ => 0 := by rfl
/-- Elementary 3D rotation matrix around the `z`-axis by angle `θ`. -/
noncomputable def rotZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ | 1, 0 => Real.sin θ
    | 1, 1 => Real.cos θ | 2, 2 => 1 | _, _ => 0
lemma rotZ_def (θ : ℝ) : rotZ θ = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ | 1, 0 => Real.sin θ
    | 1, 1 => Real.cos θ | 2, 2 => 1 | _, _ => 0 := by rfl
/-- General 3D Euler rotation matrix `R_x(θ₂) R_y(θ₃) R_z(θ₄)`. -/
noncomputable def eulerRot (θ₂ θ₃ θ₄ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotX θ₂ * rotY θ₃ * rotZ θ₄
lemma eulerRot_def (θ₂ θ₃ θ₄ : ℝ) : eulerRot θ₂ θ₃ θ₄ = rotX θ₂ * rotY θ₃ * rotZ θ₄ := by rfl
/-- Orthogonality of `rotX θ`: `(rotX θ)ᵀ * rotX θ = 1`. -/
theorem rotX_transpose_mul_self (θ : ℝ) : (rotX θ)ᵀ * rotX θ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; simp [rotX_def]) <;>
    nlinarith [Real.cos_sq_add_sin_sq θ]
/-- Orthogonality of `rotY θ`: `(rotY θ)ᵀ * rotY θ = 1`. -/
theorem rotY_transpose_mul_self (θ : ℝ) : (rotY θ)ᵀ * rotY θ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; simp [rotY_def]) <;>
    nlinarith [Real.cos_sq_add_sin_sq θ]
/-- Orthogonality of `rotZ θ`: `(rotZ θ)ᵀ * rotZ θ = 1`. -/
theorem rotZ_transpose_mul_self (θ : ℝ) : (rotZ θ)ᵀ * rotZ θ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; simp [rotZ_def]) <;>
    nlinarith [Real.cos_sq_add_sin_sq θ]
/-- Determinant `1` of `rotX θ`. -/
@[simp] theorem det_rotX (θ : ℝ) : (rotX θ).det = 1 := by
  rw [Matrix.det_fin_three]; simp [rotX_def]; linarith [Real.cos_sq_add_sin_sq θ]
/-- Determinant `1` of `rotY θ`. -/
@[simp] theorem det_rotY (θ : ℝ) : (rotY θ).det = 1 := by
  rw [Matrix.det_fin_three]; simp [rotY_def]; linarith [Real.cos_sq_add_sin_sq θ]
/-- Determinant `1` of `rotZ θ`. -/
@[simp] theorem det_rotZ (θ : ℝ) : (rotZ θ).det = 1 := by
  rw [Matrix.det_fin_three]; simp [rotZ_def]; linarith [Real.cos_sq_add_sin_sq θ]
/-- At zero Euler angles `(0, 0, 0)`, `eulerRot 0 0 0 = 1`. -/
@[simp] theorem eulerRot_zero : eulerRot 0 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eulerRot_def, rotX_def, rotY_def, rotZ_def, Matrix.mul_apply, Fin.sum_univ_three]
/-- Orthogonality of `eulerRot θ₂ θ₃ θ₄`: `(eulerRot θ₂ θ₃ θ₄)ᵀ * eulerRot θ₂ θ₃ θ₄ = 1`. -/
theorem eulerRot_transpose_mul_self (θ₂ θ₃ θ₄ : ℝ) :
    (eulerRot θ₂ θ₃ θ₄)ᵀ * eulerRot θ₂ θ₃ θ₄ = 1 := by
  rw [eulerRot_def, Matrix.transpose_mul, Matrix.transpose_mul]
  calc (rotZ θ₄)ᵀ * ((rotY θ₃)ᵀ * (rotX θ₂)ᵀ) * (rotX θ₂ * rotY θ₃ * rotZ θ₄)
      = (rotZ θ₄)ᵀ * ((rotY θ₃)ᵀ * ((rotX θ₂)ᵀ * rotX θ₂) * rotY θ₃) * rotZ θ₄ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [rotX_transpose_mul_self, Matrix.mul_one, rotY_transpose_mul_self,
        Matrix.mul_one, rotZ_transpose_mul_self]
/-- Determinant `1` of `eulerRot θ₂ θ₃ θ₄`. -/
@[simp] theorem det_eulerRot (θ₂ θ₃ θ₄ : ℝ) : (eulerRot θ₂ θ₃ θ₄).det = 1 := by
  rw [eulerRot_def, Matrix.det_mul, Matrix.det_mul, det_rotX, det_rotY, det_rotZ]; ring
/-- `eulerRot` preserves the Euclidean dot product on `Fin 3 → ℝ`. -/
theorem eulerRot_mulVec_dotProduct (θ₂ θ₃ θ₄ : ℝ) (u v : Fin 3 → ℝ) :
    (eulerRot θ₂ θ₃ θ₄).mulVec u ⬝ᵥ (eulerRot θ₂ θ₃ θ₄).mulVec v = u ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    eulerRot_transpose_mul_self, Matrix.one_mulVec]
/-- Multiplying a vector by `eulerRot` preserves its squared Euclidean norm. -/
theorem eulerRot_mulVec_sum_sq (θ₂ θ₃ θ₄ : ℝ) (v : Fin 3 → ℝ) :
    ((eulerRot θ₂ θ₃ θ₄).mulVec v) 0 ^ 2 + ((eulerRot θ₂ θ₃ θ₄).mulVec v) 1 ^ 2 +
      ((eulerRot θ₂ θ₃ θ₄).mulVec v) 2 ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  simpa [dotProduct, Fin.sum_univ_three, sq] using eulerRot_mulVec_dotProduct θ₂ θ₃ θ₄ v v
end EulerRotations

/-! ### 4. Normalized Cells and Parametric Synthetic Fluid Regions -/
section ParametricRegions

/-- Normalized open central cell `(-1/2, 1/2)^3` centered at the origin with unit edge length. -/
def normalizedCentralCell : Set (Fin 3 → ℝ) := {x | ∀ d : Fin 3, |x d| < 1 / 2}
lemma normalizedCentralCell_def :
    normalizedCentralCell = {x : Fin 3 → ℝ | ∀ d : Fin 3, |x d| < 1 / 2} := by rfl
@[simp, grind =] lemma mem_normalizedCentralCell_iff (x : Fin 3 → ℝ) :
    x ∈ normalizedCentralCell ↔ ∀ d : Fin 3, |x d| < 1 / 2 := by rfl
private lemma normalizedCentralCell_eq_pi :
    normalizedCentralCell = Set.univ.pi fun _ : Fin 3 ↦ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
  ext x; simp [abs_lt]
/-- Exact Lebesgue volume `1` of `normalizedCentralCell`. -/
theorem volume_normalizedCentralCell : MeasureTheory.volume normalizedCentralCell = 1 := by
  rw [normalizedCentralCell_eq_pi, Real.volume_pi_Ioo]; norm_num
/-- `normalizedCentralCell` is convex. -/
theorem convex_normalizedCentralCell : Convex ℝ normalizedCentralCell := by
  rw [normalizedCentralCell_eq_pi]; exact convex_pi fun _ _ ↦ convex_Ioo _ _
/-- Closed normalized stencil cube `[-m - 1/2, m + 1/2]^3` of integer margin `m`. -/
def normalizedStencilCube (m : ℕ) : Set (Fin 3 → ℝ) :=
  {x | ∀ d : Fin 3, x d ∈ Set.Icc (-(m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)}
lemma normalizedStencilCube_def (m : ℕ) : normalizedStencilCube m =
    {x : Fin 3 → ℝ | ∀ d : Fin 3, x d ∈ Set.Icc (-(m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)} := by rfl
@[simp, grind =] lemma mem_normalizedStencilCube_iff (m : ℕ) (x : Fin 3 → ℝ) :
    x ∈ normalizedStencilCube m ↔
      ∀ d : Fin 3, x d ∈ Set.Icc (-(m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) := by rfl
/-- `normalizedCentralCell` lies inside `normalizedStencilCube m` for every stencil margin `m`. -/
theorem normalizedCentralCell_subset_normalizedStencilCube (m : ℕ) :
    normalizedCentralCell ⊆ normalizedStencilCube m := by
  intro x hx d; have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hxd := abs_lt.mp (hx d); exact ⟨by linarith, by linarith⟩
/-- `normalizedStencilCube m` is convex for every stencil margin `m`. -/
theorem convex_normalizedStencilCube (m : ℕ) : Convex ℝ (normalizedStencilCube m) := by
  rw [show normalizedStencilCube m = Set.univ.pi fun _ ↦ Set.Icc (-(m : ℝ) - 1 / 2) (m + 1 / 2)
    from Set.ext fun x ↦ by simp only [mem_normalizedStencilCube_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left]]
  exact convex_pi fun _ _ ↦ convex_Icc _ _
/-- Open affine half-space `{x : Fin 3 → ℝ | n ⬝ᵥ x - d < 0}`. -/
def halfSpace (n : Fin 3 → ℝ) (d : ℝ) : Set (Fin 3 → ℝ) := {x | n ⬝ᵥ x - d < 0}
lemma halfSpace_def (n : Fin 3 → ℝ) (d : ℝ) :
    halfSpace n d = {x : Fin 3 → ℝ | n ⬝ᵥ x - d < 0} := by rfl
@[simp, grind =] lemma mem_halfSpace_iff (n : Fin 3 → ℝ) (d : ℝ) (x : Fin 3 → ℝ) :
    x ∈ halfSpace n d ↔ n ⬝ᵥ x - d < 0 := by rfl
/-- Every open affine half-space `halfSpace n d` is convex. -/
theorem convex_halfSpace (n : Fin 3 → ℝ) (d : ℝ) : Convex ℝ (halfSpace n d) := by
  rw [convex_iff_forall_pos]; intro x hx y hy a b ha hb hab
  simp only [mem_halfSpace_iff, dotProduct_add, dotProduct_smul, smul_eq_mul] at hx hy ⊢
  linarith [mul_lt_mul_of_pos_left hx ha, mul_lt_mul_of_pos_left hy hb,
    show a * d + b * d = d by rw [← add_mul, hab, one_mul]]
/-- Parametric single-plane half-space with normal `n₁ = archimedesSphereMap θ₁ θ₂` and offset
`d₁ = θ₃ * (|n₁ 0| + |n₁ 1| + |n₁ 2|) / 2`. -/
noncomputable def onePlaneHalfSpace (θ₁ θ₂ θ₃ : ℝ) : Set (Fin 3 → ℝ) :=
  let n₁ := archimedesSphereMap θ₁ θ₂; halfSpace n₁ (θ₃ * (|n₁ 0| + |n₁ 1| + |n₁ 2|) / 2)
lemma onePlaneHalfSpace_def (θ₁ θ₂ θ₃ : ℝ) : onePlaneHalfSpace θ₁ θ₂ θ₃ =
    let n₁ := archimedesSphereMap θ₁ θ₂
    halfSpace n₁ (θ₃ * (|n₁ 0| + |n₁ 1| + |n₁ 2|) / 2) := by rfl
@[simp, grind =] lemma mem_onePlaneHalfSpace_iff (θ₁ θ₂ θ₃ : ℝ) (x : Fin 3 → ℝ) :
    x ∈ onePlaneHalfSpace θ₁ θ₂ θ₃ ↔ archimedesSphereMap θ₁ θ₂ ⬝ᵥ x -
      θ₃ * (|archimedesSphereMap θ₁ θ₂ 0| + |archimedesSphereMap θ₁ θ₂ 1| +
        |archimedesSphereMap θ₁ θ₂ 2|) / 2 < 0 := by rfl
/-- `onePlaneHalfSpace θ₁ θ₂ θ₃` is convex for all parameter triples. -/
theorem convex_onePlaneHalfSpace (θ₁ θ₂ θ₃ : ℝ) : Convex ℝ (onePlaneHalfSpace θ₁ θ₂ θ₃) :=
  convex_halfSpace _ _
private lemma l1_pos_of_sum_sq_eq_one {v : Fin 3 → ℝ} (hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    0 < |v 0| + |v 1| + |v 2| := by
  by_contra! hle; nlinarith [sq_abs (v 0), sq_abs (v 1), sq_abs (v 2), abs_nonneg (v 0),
    abs_nonneg (v 1), abs_nonneg (v 2)]
private lemma dotProduct_signVec (n : Fin 3 → ℝ) (t : ℝ) :
    n ⬝ᵥ (fun d ↦ t * (if 0 ≤ n d then (1 : ℝ) else -1)) = t * (|n 0| + |n 1| + |n 2|) := by
  have h : ∀ x : ℝ, x * (t * (if 0 ≤ x then 1 else -1)) = t * |x| := fun x ↦ by
    split_ifs with hx <;> [rw [abs_of_nonneg hx]; rw [abs_of_neg (lt_of_not_ge hx)]] <;> ring
  simp only [dotProduct, Fin.sum_univ_three, h]; ring
/-- Full central-cell coexistence for the single-plane parameterization on `θ₂ ∈ [-1, 1]` and
`θ₃ ∈ [0, 1)`: `normalizedCentralCell` intersects `onePlaneHalfSpace θ₁ θ₂ θ₃` and also contains a
point outside `closure (onePlaneHalfSpace θ₁ θ₂ θ₃)`. -/
theorem onePlaneHalfSpace_coexistence_normalizedCentralCell (θ₁ : ℝ)
    {θ₂ θ₃ : ℝ} (hθ₂ : θ₂ ∈ Set.Icc (-1 : ℝ) 1) (hθ₃ : θ₃ ∈ Set.Ico (0 : ℝ) 1) :
    (normalizedCentralCell ∩ onePlaneHalfSpace θ₁ θ₂ θ₃).Nonempty ∧
      ∃ x ∈ normalizedCentralCell, x ∉ closure (onePlaneHalfSpace θ₁ θ₂ θ₃) := by
  set n := archimedesSphereMap θ₁ θ₂
  have hl1_pos : 0 < |n 0| + |n 1| + |n 2| :=
    l1_pos_of_sum_sq_eq_one (sum_sq_archimedesSphereMap θ₁ hθ₂)
  refine ⟨⟨fun d ↦ -(1 / 4 : ℝ) * (if 0 ≤ n d then 1 else -1), fun d ↦ ?_, ?_⟩, ?_⟩
  · simp only [abs_mul, abs_neg]; split_ifs <;> norm_num
  · rw [mem_onePlaneHalfSpace_iff]
    change n ⬝ᵥ (fun d ↦ -(1 / 4 : ℝ) * (if 0 ≤ n d then 1 else -1)) -
      θ₃ * (|n 0| + |n 1| + |n 2|) / 2 < 0
    rw [dotProduct_signVec n (-(1 / 4))]
    linarith [div_nonneg (mul_nonneg hθ₃.1 hl1_pos.le) (by norm_num : (0 : ℝ) ≤ 2)]
  · let t : ℝ := (θ₃ + 1) / 4
    have ht : 0 < t ∧ t < 1 / 2 ∧ θ₃ / 2 < t :=
      ⟨by dsimp [t]; linarith [hθ₃.1], by dsimp [t]; linarith [hθ₃.2],
        by dsimp [t]; linarith [hθ₃.2]⟩
    let x : Fin 3 → ℝ := fun d ↦ t * (if 0 ≤ n d then 1 else -1)
    refine ⟨x, fun d ↦ by
      simp only [x, abs_mul, abs_of_pos ht.1]; split_ifs <;> simpa using ht.2.1, fun hmem ↦ ?_⟩
    have hpos : 0 < n ⬝ᵥ x - θ₃ * (|n 0| + |n 1| + |n 2|) / 2 := by
      rw [dotProduct_signVec n t]; nlinarith [hl1_pos, ht.2.2]
    have hclosed : IsClosed {z : Fin 3 → ℝ | n ⬝ᵥ z - θ₃ * (|n 0| + |n 1| + |n 2|) / 2 ≤ 0} :=
      isClosed_le ((by simp only [dotProduct, Fin.sum_univ_three]; fun_prop :
        Continuous fun z : Fin 3 → ℝ ↦ n ⬝ᵥ z).sub continuous_const) continuous_const
    have hle := hclosed.closure_subset_iff.mpr
      (fun z hz ↦ ((mem_onePlaneHalfSpace_iff _ _ _ _).mp hz).le) hmem
    simp only [Set.mem_ofPred_eq] at hle; linarith
/-- Boundary inclusion at `θ₃ = 1`: for `θ₂ ∈ [-1, 1]`, `normalizedCentralCell ⊆
onePlaneHalfSpace θ₁ θ₂ 1`. -/
theorem normalizedCentralCell_subset_onePlaneHalfSpace_one (θ₁ : ℝ)
    {θ₂ : ℝ} (hθ₂ : θ₂ ∈ Set.Icc (-1 : ℝ) 1) :
    normalizedCentralCell ⊆ onePlaneHalfSpace θ₁ θ₂ 1 := by
  intro x hx; set n := archimedesSphereMap θ₁ θ₂
  have hl1_pos := l1_pos_of_sum_sq_eq_one (sum_sq_archimedesSphereMap θ₁ hθ₂)
  have hle : ∀ d : Fin 3, n d * x d ≤ |n d| / 2 := fun d ↦ by
    nlinarith [le_abs_self (n d * x d), abs_mul (n d) (x d),
      mul_le_mul_of_nonneg_left (hx d).le (abs_nonneg (n d))]
  have hlt : ∀ d : Fin 3, 0 < |n d| → n d * x d < |n d| / 2 := fun d hpos ↦ by
    nlinarith [le_abs_self (n d * x d), abs_mul (n d) (x d), mul_lt_mul_of_pos_left (hx d) hpos]
  rw [mem_onePlaneHalfSpace_iff]; change n ⬝ᵥ x - 1 * (|n 0| + |n 1| + |n 2|) / 2 < 0
  simp only [dotProduct, Fin.sum_univ_three]
  rcases lt_or_eq_of_le (abs_nonneg (n 0)) with h0 | h0
  · linarith [hlt 0 h0, hle 1, hle 2]
  · rcases lt_or_eq_of_le (abs_nonneg (n 1)) with h1 | h1
    · linarith [hle 0, hlt 1 h1, hle 2]
    · linarith [hle 0, hle 1, hlt 2 (by linarith : 0 < |n 2|)]
/-- Intersection of two open affine half-spaces. -/
def twoPlaneRegion (n₁ n₂ : Fin 3 → ℝ) (d₁ d₂ : ℝ) : Set (Fin 3 → ℝ) :=
  halfSpace n₁ d₁ ∩ halfSpace n₂ d₂
lemma twoPlaneRegion_def (n₁ n₂ : Fin 3 → ℝ) (d₁ d₂ : ℝ) :
    twoPlaneRegion n₁ n₂ d₁ d₂ = halfSpace n₁ d₁ ∩ halfSpace n₂ d₂ := by rfl
@[simp, grind =] lemma mem_twoPlaneRegion_iff (n₁ n₂ : Fin 3 → ℝ) (d₁ d₂ : ℝ) (x : Fin 3 → ℝ) :
    x ∈ twoPlaneRegion n₁ n₂ d₁ d₂ ↔ n₁ ⬝ᵥ x - d₁ < 0 ∧ n₂ ⬝ᵥ x - d₂ < 0 := by rfl
/-- Every `twoPlaneRegion` is convex. -/
theorem convex_twoPlaneRegion (n₁ n₂ : Fin 3 → ℝ) (d₁ d₂ : ℝ) :
    Convex ℝ (twoPlaneRegion n₁ n₂ d₁ d₂) :=
  (convex_halfSpace n₁ d₁).inter (convex_halfSpace n₂ d₂)
/-- Parametric translation vector in the plane orthogonal to the rotated `y`-axis. -/
noncomputable def twoPlaneTranslation (θ₂ θ₃ θ₄ θ₅ θ₆ : ℝ) : Fin 3 → ℝ :=
  let v := (eulerRot θ₂ θ₃ θ₄).mulVec ![Real.cos θ₅, 0, Real.sin θ₅]
  (θ₆ / (2 * max |v 0| (max |v 1| |v 2|))) • v
lemma twoPlaneTranslation_def (θ₂ θ₃ θ₄ θ₅ θ₆ : ℝ) :
    twoPlaneTranslation θ₂ θ₃ θ₄ θ₅ θ₆ =
      let v := (eulerRot θ₂ θ₃ θ₄).mulVec ![Real.cos θ₅, 0, Real.sin θ₅]
      (θ₆ / (2 * max |v 0| (max |v 1| |v 2|))) • v := by rfl
/-- At `θ₆ = 0`, `twoPlaneTranslation` applies zero translation. -/
@[simp] theorem twoPlaneTranslation_zero (θ₂ θ₃ θ₄ θ₅ : ℝ) :
    twoPlaneTranslation θ₂ θ₃ θ₄ θ₅ 0 = 0 := by simp [twoPlaneTranslation_def]
/-- For `θ₆ ∈ [0, 1)`, `twoPlaneTranslation θ₂ θ₃ θ₄ θ₅ θ₆` lies in `normalizedCentralCell`. -/
theorem twoPlaneTranslation_mem_normalizedCentralCell (θ₂ θ₃ θ₄ θ₅ : ℝ)
    {θ₆ : ℝ} (hθ₆_nonneg : 0 ≤ θ₆) (hθ₆_lt : θ₆ < 1) :
    twoPlaneTranslation θ₂ θ₃ θ₄ θ₅ θ₆ ∈ normalizedCentralCell := by
  set v := (eulerRot θ₂ θ₃ θ₄).mulVec ![Real.cos θ₅, 0, Real.sin θ₅]
  have hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    rw [show v = (eulerRot θ₂ θ₃ θ₄).mulVec ![Real.cos θ₅, 0, Real.sin θ₅] from rfl,
      eulerRot_mulVec_sum_sq]; simp [Real.cos_sq_add_sin_sq]
  set M := max |v 0| (max |v 1| |v 2|)
  have hM_pos : 0 < M := by
    linarith [l1_pos_of_sum_sq_eq_one hsq, le_max_left |v 0| (max |v 1| |v 2|),
      (le_max_left |v 1| |v 2|).trans (le_max_right |v 0| (max |v 1| |v 2|)),
      (le_max_right |v 1| |v 2|).trans (le_max_right |v 0| (max |v 1| |v 2|))]
  intro d; have hvd : |v d| ≤ M := by fin_cases d <;> simp [M, le_max_iff]
  change |((θ₆ / (2 * M)) • v) d| < 1 / 2
  rw [Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (div_nonneg hθ₆_nonneg (by positivity : 0 ≤ 2 * M))]
  calc θ₆ / (2 * M) * |v d| ≤ θ₆ / (2 * M) * M :=
        mul_le_mul_of_nonneg_left hvd (div_nonneg hθ₆_nonneg (by positivity))
    _ = θ₆ / 2 := by field_simp [hM_pos.ne']
    _ < 1 / 2 := by linarith
/-- Parametric two-plane region in `6` parameters `(θ₁, …, θ₆)`. -/
noncomputable def twoPlaneParamRegion (θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ : ℝ) : Set (Fin 3 → ℝ) :=
  let R := eulerRot θ₂ θ₃ θ₄; let x₀ := twoPlaneTranslation θ₂ θ₃ θ₄ θ₅ θ₆
  let n₁ := R.mulVec ![0, 0, 1]; let n₂ := R.mulVec ![-Real.sin θ₁, 0, Real.cos θ₁]
  twoPlaneRegion n₁ n₂ (n₁ ⬝ᵥ x₀) (n₂ ⬝ᵥ x₀)
lemma twoPlaneParamRegion_def (θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ : ℝ) :
    twoPlaneParamRegion θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ =
      let R := eulerRot θ₂ θ₃ θ₄; let x₀ := twoPlaneTranslation θ₂ θ₃ θ₄ θ₅ θ₆
      let n₁ := R.mulVec ![0, 0, 1]; let n₂ := R.mulVec ![-Real.sin θ₁, 0, Real.cos θ₁]
      twoPlaneRegion n₁ n₂ (n₁ ⬝ᵥ x₀) (n₂ ⬝ᵥ x₀) := by rfl
/-- Every `twoPlaneParamRegion` is convex. -/
theorem convex_twoPlaneParamRegion (θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ : ℝ) :
    Convex ℝ (twoPlaneParamRegion θ₁ θ₂ θ₃ θ₄ θ₅ θ₆) := convex_twoPlaneRegion _ _ _ _
/-- Every point `x₀ + s • (R * [0, 1, 0])` along the translated rotated `y`-axis lies on both
bounding planes of `twoPlaneParamRegion`. -/
theorem twoPlane_intersectionLine_on_planes (θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ s : ℝ) :
    let R := eulerRot θ₂ θ₃ θ₄; let x₀ := twoPlaneTranslation θ₂ θ₃ θ₄ θ₅ θ₆
    let n₁ := R.mulVec ![0, 0, 1]; let n₂ := R.mulVec ![-Real.sin θ₁, 0, Real.cos θ₁]
    let p := x₀ + s • R.mulVec ![0, 1, 0]
    n₁ ⬝ᵥ p = n₁ ⬝ᵥ x₀ ∧ n₂ ⬝ᵥ p = n₂ ⬝ᵥ x₀ := by
  dsimp only; refine ⟨?_, ?_⟩ <;>
    · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, eulerRot_mulVec_dotProduct]
      simp [dotProduct, Fin.sum_univ_three]
/-- Intersection of three open affine half-spaces. -/
def threePlaneRegion (n₁ n₂ n₃ : Fin 3 → ℝ) (d₁ d₂ d₃ : ℝ) : Set (Fin 3 → ℝ) :=
  halfSpace n₁ d₁ ∩ halfSpace n₂ d₂ ∩ halfSpace n₃ d₃
lemma threePlaneRegion_def (n₁ n₂ n₃ : Fin 3 → ℝ) (d₁ d₂ d₃ : ℝ) :
    threePlaneRegion n₁ n₂ n₃ d₁ d₂ d₃ =
      halfSpace n₁ d₁ ∩ halfSpace n₂ d₂ ∩ halfSpace n₃ d₃ := by rfl
@[simp, grind =] lemma mem_threePlaneRegion_iff (n₁ n₂ n₃ : Fin 3 → ℝ) (d₁ d₂ d₃ : ℝ)
    (x : Fin 3 → ℝ) : x ∈ threePlaneRegion n₁ n₂ n₃ d₁ d₂ d₃ ↔
      (n₁ ⬝ᵥ x - d₁ < 0 ∧ n₂ ⬝ᵥ x - d₂ < 0) ∧ n₃ ⬝ᵥ x - d₃ < 0 := by rfl
/-- Every `threePlaneRegion` is convex. -/
theorem convex_threePlaneRegion (n₁ n₂ n₃ : Fin 3 → ℝ) (d₁ d₂ d₃ : ℝ) :
    Convex ℝ (threePlaneRegion n₁ n₂ n₃ d₁ d₂ d₃) :=
  ((convex_halfSpace n₁ d₁).inter (convex_halfSpace n₂ d₂)).inter (convex_halfSpace n₃ d₃)
/-- Parametric three-plane region in `9` parameters `(θ₁, …, θ₉)`, negating `d₃` whenever the
initial third half-space is disjoint from the two-plane region. -/
noncomputable def threePlaneParamRegion (θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ θ₈ θ₉ : ℝ) : Set (Fin 3 → ℝ) :=
  let R := eulerRot θ₂ θ₃ θ₄; let x₀ := twoPlaneTranslation θ₂ θ₃ θ₄ θ₅ θ₆
  let n₁ := R.mulVec ![0, 0, 1]; let n₂ := R.mulVec ![-Real.sin θ₁, 0, Real.cos θ₁]
  let n₃ := archimedesSphereMap θ₇ θ₈; let d₃₀ := θ₉ * (|n₃ 0| + |n₃ 1| + |n₃ 2|) / 2
  let d₃ := @ite ℝ (twoPlaneRegion n₁ n₂ (n₁ ⬝ᵥ x₀) (n₂ ⬝ᵥ x₀) ∩ halfSpace n₃ d₃₀).Nonempty
    (Classical.propDecidable _) d₃₀ (-d₃₀)
  threePlaneRegion n₁ n₂ n₃ (n₁ ⬝ᵥ x₀) (n₂ ⬝ᵥ x₀) d₃
lemma threePlaneParamRegion_def (θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ θ₈ θ₉ : ℝ) :
    threePlaneParamRegion θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ θ₈ θ₉ =
      let R := eulerRot θ₂ θ₃ θ₄; let x₀ := twoPlaneTranslation θ₂ θ₃ θ₄ θ₅ θ₆
      let n₁ := R.mulVec ![0, 0, 1]; let n₂ := R.mulVec ![-Real.sin θ₁, 0, Real.cos θ₁]
      let n₃ := archimedesSphereMap θ₇ θ₈; let d₃₀ := θ₉ * (|n₃ 0| + |n₃ 1| + |n₃ 2|) / 2
      let d₃ := @ite ℝ (twoPlaneRegion n₁ n₂ (n₁ ⬝ᵥ x₀) (n₂ ⬝ᵥ x₀) ∩ halfSpace n₃ d₃₀).Nonempty
        (Classical.propDecidable _) d₃₀ (-d₃₀)
      threePlaneRegion n₁ n₂ n₃ (n₁ ⬝ᵥ x₀) (n₂ ⬝ᵥ x₀) d₃ := by rfl
/-- Every `threePlaneParamRegion` is convex. -/
theorem convex_threePlaneParamRegion (θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ θ₈ θ₉ : ℝ) :
    Convex ℝ (threePlaneParamRegion θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ θ₈ θ₉) :=
  convex_threePlaneRegion _ _ _ _ _ _
/-- Nonemptiness witness for `threePlaneParamRegion` inside `normalizedCentralCell`: for every
`θ₉ ∈ (0, 1]`, `normalizedCentralCell ∩ threePlaneParamRegion (π / 2) 0 0 0 0 0 0 0 θ₉` is
nonempty. -/
theorem threePlaneParamRegion_centralCell_nonempty_witness {θ₉ : ℝ} (hθ₉_pos : 0 < θ₉)
    (hθ₉_le : θ₉ ≤ 1) :
    (normalizedCentralCell ∩ threePlaneParamRegion (Real.pi / 2) 0 0 0 0 0 0 0 θ₉).Nonempty := by
  let p : Fin 3 → ℝ := ![θ₉ / 4, 0, -(1 / 4)]
  refine ⟨p, fun d ↦ ?_, ?_⟩
  · fin_cases d
    · change |θ₉ / 4| < 1 / 2; rw [abs_of_pos (by positivity)]; linarith
    · simp [p]
    · simp [p]; norm_num
  · have hn₃ : archimedesSphereMap 0 0 = ![1, 0, 0] := by ext d; fin_cases d <;> simp
    rw [threePlaneParamRegion_def]; dsimp only; split_ifs with hne
    · rw [hn₃]; simp [p, dotProduct, Fin.sum_univ_three]; constructor <;> linarith
    · refine absurd ⟨p, ?_⟩ hne
      rw [hn₃]; simp [p, dotProduct, Fin.sum_univ_three]; constructor <;> linarith
/-- Open interior of a parametric axis-aligned ellipsoid centered at `x₀` with semi-axes
`a, b, c`. -/
def ellipsoidInterior (x₀ : Fin 3 → ℝ) (a b c : ℝ) : Set (Fin 3 → ℝ) :=
  {x | ((x 0 - x₀ 0) / a) ^ 2 + ((x 1 - x₀ 1) / b) ^ 2 + ((x 2 - x₀ 2) / c) ^ 2 - 1 < 0}
lemma ellipsoidInterior_def (x₀ : Fin 3 → ℝ) (a b c : ℝ) : ellipsoidInterior x₀ a b c =
    {x | ((x 0 - x₀ 0) / a) ^ 2 + ((x 1 - x₀ 1) / b) ^ 2 +
      ((x 2 - x₀ 2) / c) ^ 2 - 1 < 0} := by rfl
@[simp, grind =] lemma mem_ellipsoidInterior_iff (x₀ : Fin 3 → ℝ) (a b c : ℝ) (x : Fin 3 → ℝ) :
    x ∈ ellipsoidInterior x₀ a b c ↔
      ((x 0 - x₀ 0) / a) ^ 2 + ((x 1 - x₀ 1) / b) ^ 2 + ((x 2 - x₀ 2) / c) ^ 2 - 1 < 0 := by rfl
/-- The center `x₀` always belongs to `ellipsoidInterior x₀ a b c`. -/
theorem center_mem_ellipsoidInterior (x₀ : Fin 3 → ℝ) (a b c : ℝ) :
    x₀ ∈ ellipsoidInterior x₀ a b c := by simp
private lemma div_sq_convex_comb_sub_le {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hsum : t₁ + t₂ = 1) (u v c₀ s : ℝ) :
    ((t₁ * u + t₂ * v - c₀) / s) ^ 2 ≤ t₁ * ((u - c₀) / s) ^ 2 + t₂ * ((v - c₀) / s) ^ 2 := by
  have hdiff : t₁ * (u - c₀) ^ 2 + t₂ * (v - c₀) ^ 2 - (t₁ * u + t₂ * v - c₀) ^ 2 =
      t₁ * t₂ * (u - v) ^ 2 := by
    calc _ = (t₁ + t₂) * (t₁ * (u - c₀) ^ 2 + t₂ * (v - c₀) ^ 2) -
          (t₁ * u + t₂ * v - (t₁ + t₂) * c₀) ^ 2 := by rw [hsum]; ring
      _ = t₁ * t₂ * (u - v) ^ 2 := by ring
  rw [div_pow, div_pow, div_pow, mul_div_assoc', mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right
    (by linarith [mul_nonneg (mul_nonneg ht₁ ht₂) (sq_nonneg (u - v))]) (sq_nonneg s)
/-- Every parametric ellipsoid interior `ellipsoidInterior x₀ a b c` is convex. -/
theorem convex_ellipsoidInterior (x₀ : Fin 3 → ℝ) (a b c : ℝ) :
    Convex ℝ (ellipsoidInterior x₀ a b c) := by
  rw [convex_iff_forall_pos]; intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
  simp only [mem_ellipsoidInterior_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  nlinarith [div_sq_convex_comb_sub_le ht₁.le ht₂.le hsum (x 0) (y 0) (x₀ 0) a,
    div_sq_convex_comb_sub_le ht₁.le ht₂.le hsum (x 1) (y 1) (x₀ 1) b,
    div_sq_convex_comb_sub_le ht₁.le ht₂.le hsum (x 2) (y 2) (x₀ 2) c]
/-- Affine map from the unit sphere onto the ellipsoid surface centered at `x₀` with semi-axes
`a, b, c`. -/
def ellipsoidAffineMap (x₀ : Fin 3 → ℝ) (a b c : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x₀ 0 + a * u 0, x₀ 1 + b * u 1, x₀ 2 + c * u 2]
lemma ellipsoidAffineMap_def (x₀ : Fin 3 → ℝ) (a b c : ℝ) (u : Fin 3 → ℝ) :
    ellipsoidAffineMap x₀ a b c u = ![x₀ 0 + a * u 0, x₀ 1 + b * u 1, x₀ 2 + c * u 2] := by rfl
@[simp, grind =] lemma ellipsoidAffineMap_zero (x₀ : Fin 3 → ℝ) (a b c : ℝ) (u : Fin 3 → ℝ) :
    ellipsoidAffineMap x₀ a b c u 0 = x₀ 0 + a * u 0 := by rfl
@[simp, grind =] lemma ellipsoidAffineMap_one (x₀ : Fin 3 → ℝ) (a b c : ℝ) (u : Fin 3 → ℝ) :
    ellipsoidAffineMap x₀ a b c u 1 = x₀ 1 + b * u 1 := by rfl
@[simp, grind =] lemma ellipsoidAffineMap_two (x₀ : Fin 3 → ℝ) (a b c : ℝ) (u : Fin 3 → ℝ) :
    ellipsoidAffineMap x₀ a b c u 2 = x₀ 2 + c * u 2 := by rfl
/-- Every Fibonacci spiral point (`i < N`) mapped by `ellipsoidAffineMap` with nonzero semi-axes
lies on the ellipsoid boundary. -/
theorem ellipsoidAffineMap_fibonacci_mem_boundary (x₀ : Fin 3 → ℝ) {a b c : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {N i : ℕ} (hi : i < N) :
    let p := ellipsoidAffineMap x₀ a b c (fibonacciSpherePoint N i)
    ((p 0 - x₀ 0) / a) ^ 2 + ((p 1 - x₀ 1) / b) ^ 2 + ((p 2 - x₀ 2) / c) ^ 2 = 1 := by
  dsimp only; simp only [ellipsoidAffineMap_zero, ellipsoidAffineMap_one, ellipsoidAffineMap_two,
    add_sub_cancel_left]
  rw [mul_div_cancel_left₀ _ ha, mul_div_cancel_left₀ _ hb, mul_div_cancel_left₀ _ hc]
  exact sum_sq_fibonacciSpherePoint hi
/-- Convex-hull polytope of `N` affinely mapped Fibonacci spiral vertices on an ellipsoid. -/
noncomputable def fibonacciEllipsoidPolytope (x₀ : Fin 3 → ℝ) (a b c : ℝ) (N : ℕ) :
    Set (Fin 3 → ℝ) :=
  convexHull ℝ (Set.range fun i : Fin N ↦ ellipsoidAffineMap x₀ a b c (fibonacciSpherePoint N i))
lemma fibonacciEllipsoidPolytope_def (x₀ : Fin 3 → ℝ) (a b c : ℝ) (N : ℕ) :
    fibonacciEllipsoidPolytope x₀ a b c N = convexHull ℝ (Set.range fun i : Fin N ↦
      ellipsoidAffineMap x₀ a b c (fibonacciSpherePoint N i)) := by rfl
/-- Every `fibonacciEllipsoidPolytope` is convex. -/
theorem convex_fibonacciEllipsoidPolytope (x₀ : Fin 3 → ℝ) (a b c : ℝ) (N : ℕ) :
    Convex ℝ (fibonacciEllipsoidPolytope x₀ a b c N) := convex_convexHull ℝ _
/-- Intersection of any closed Cartesian cell with `fibonacciEllipsoidPolytope` is convex. -/
theorem convex_cartesianCell_inter_fibonacciEllipsoidPolytope (l u x₀ : Fin 3 → ℝ)
    (a b c : ℝ) (N : ℕ) : Convex ℝ (Set.univ.pi (fun d : Fin 3 ↦ Set.Icc (l d) (u d)) ∩
      fibonacciEllipsoidPolytope x₀ a b c N) :=
  (convex_pi fun d _ ↦ convex_Icc (l d) (u d)).inter
    (convex_fibonacciEllipsoidPolytope x₀ a b c N)
/-- Intersection of `normalizedCentralCell` with `fibonacciEllipsoidPolytope` is convex. -/
theorem convex_normalizedCentralCell_inter_fibonacciEllipsoidPolytope (x₀ : Fin 3 → ℝ)
    (a b c : ℝ) (N : ℕ) :
    Convex ℝ (normalizedCentralCell ∩ fibonacciEllipsoidPolytope x₀ a b c N) :=
  convex_normalizedCentralCell.inter (convex_fibonacciEllipsoidPolytope x₀ a b c N)
/-- For nonzero semi-axes, `fibonacciEllipsoidPolytope` is contained in the closed ellipsoid. -/
theorem fibonacciEllipsoidPolytope_subset_closedEllipsoid (x₀ : Fin 3 → ℝ) {a b c : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (N : ℕ) :
    fibonacciEllipsoidPolytope x₀ a b c N ⊆
      {x | ((x 0 - x₀ 0) / a) ^ 2 + ((x 1 - x₀ 1) / b) ^ 2 + ((x 2 - x₀ 2) / c) ^ 2 ≤ 1} := by
  refine convexHull_min (by rintro _ ⟨i, rfl⟩; exact
    (ellipsoidAffineMap_fibonacci_mem_boundary x₀ ha hb hc i.isLt).le) ?_
  rw [convex_iff_forall_pos]; intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  nlinarith [div_sq_convex_comb_sub_le ht₁.le ht₂.le hsum (x 0) (y 0) (x₀ 0) a,
    div_sq_convex_comb_sub_le ht₁.le ht₂.le hsum (x 1) (y 1) (x₀ 1) b,
    div_sq_convex_comb_sub_le ht₁.le ht₂.le hsum (x 2) (y 2) (x₀ 2) c]
/-- Half-width `√(3(m + 1/2))` of the ellipsoid center parameter box at stencil margin `m`. -/
noncomputable def ellipsoidParamRadius (m : ℕ) : ℝ := Real.sqrt (3 * ((m : ℝ) + 1 / 2))
lemma ellipsoidParamRadius_def (m : ℕ) :
    ellipsoidParamRadius m = Real.sqrt (3 * ((m : ℝ) + 1 / 2)) := by rfl
/-- Six-parameter box `[-√(3(m + 1/2)), √(3(m + 1/2))]^3 × [0, 2π] × [-1, 1] × [0, 1]` for
synthetic ellipsoids at stencil margin `m`. -/
noncomputable def ellipsoidParamBox (m : ℕ) : Set (Fin 6 → ℝ) := let r := ellipsoidParamRadius m
  {θ | θ 0 ∈ Set.Icc (-r) r ∧ θ 1 ∈ Set.Icc (-r) r ∧ θ 2 ∈ Set.Icc (-r) r ∧
    θ 3 ∈ Set.Icc 0 (2 * Real.pi) ∧ θ 4 ∈ Set.Icc (-1 : ℝ) 1 ∧ θ 5 ∈ Set.Icc (0 : ℝ) 1}
lemma ellipsoidParamBox_def (m : ℕ) : ellipsoidParamBox m = let r := ellipsoidParamRadius m
    {θ | θ 0 ∈ Set.Icc (-r) r ∧ θ 1 ∈ Set.Icc (-r) r ∧ θ 2 ∈ Set.Icc (-r) r ∧
      θ 3 ∈ Set.Icc 0 (2 * Real.pi) ∧ θ 4 ∈ Set.Icc (-1 : ℝ) 1 ∧
      θ 5 ∈ Set.Icc (0 : ℝ) 1} := by rfl
private lemma scaled_ellipsoid_sum (x x₀ u : Fin 3 → ℝ) (s : ℝ) :
    ((x 0 - x₀ 0) / (s * u 0)) ^ 2 + ((x 1 - x₀ 1) / (s * u 1)) ^ 2 +
      ((x 2 - x₀ 2) / (s * u 2)) ^ 2 = (∑ d : Fin 3, ((x d - x₀ d) / u d) ^ 2) / s ^ 2 := by
  rw [Fin.sum_univ_three]; ring
/-- Upper minimal-enclosing ray scale (`θ₆ = 1`) along semi-axis direction `u` for center `x₀`. -/
noncomputable def ellipsoidEnclosingScale (x₀ u : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ d : Fin 3, ((|x₀ d| + 1 / 2) / u d) ^ 2)
lemma ellipsoidEnclosingScale_def (x₀ u : Fin 3 → ℝ) : ellipsoidEnclosingScale x₀ u =
    Real.sqrt (∑ d : Fin 3, ((|x₀ d| + 1 / 2) / u d) ^ 2) := by rfl
/-- At ray scale `s = ellipsoidEnclosingScale x₀ u` (`u d ≠ 0`), `normalizedCentralCell` lies
inside `ellipsoidInterior x₀ (s * u 0) (s * u 1) (s * u 2)`. -/
theorem normalizedCentralCell_subset_ellipsoidInterior_enclosingScale (x₀ : Fin 3 → ℝ)
    {u : Fin 3 → ℝ} (hu : ∀ d : Fin 3, u d ≠ 0) : let s := ellipsoidEnclosingScale x₀ u
    normalizedCentralCell ⊆ ellipsoidInterior x₀ (s * u 0) (s * u 1) (s * u 2) := by
  dsimp only; intro x hx; rw [mem_ellipsoidInterior_iff]
  have hS_pos : 0 < ∑ d : Fin 3, ((|x₀ d| + 1 / 2) / u d) ^ 2 := Finset.sum_pos
    (fun d _ ↦ sq_pos_of_ne_zero (div_ne_zero (by positivity) (hu d))) Finset.univ_nonempty
  have hsum_lt : (∑ d : Fin 3, ((x d - x₀ d) / u d) ^ 2) <
      ∑ d : Fin 3, ((|x₀ d| + 1 / 2) / u d) ^ 2 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun d _ ↦ by
      have habs : |x d - x₀ d| < |x₀ d| + 1 / 2 := (abs_sub _ _).trans_lt (by linarith [hx d])
      rw [div_pow, div_pow]; exact div_lt_div_of_pos_right
        (sq_lt_sq.mpr (by rwa [abs_of_pos (by positivity : 0 < |x₀ d| + 1 / 2)]))
        (sq_pos_of_ne_zero (hu d))
  rw [scaled_ellipsoid_sum, ellipsoidEnclosingScale_def, Real.sq_sqrt hS_pos.le]
  linarith [(div_lt_one hS_pos).mpr hsum_lt]
/-- Lower boundary-contact ray scale (`θ₆ = 0`) along direction `u` for exterior center `x₀`. -/
noncomputable def ellipsoidTangentScale (x₀ u : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ d : Fin 3, ((max 0 (|x₀ d| - 1 / 2)) / u d) ^ 2)
lemma ellipsoidTangentScale_def (x₀ u : Fin 3 → ℝ) : ellipsoidTangentScale x₀ u =
    Real.sqrt (∑ d : Fin 3, ((max 0 (|x₀ d| - 1 / 2)) / u d) ^ 2) := by rfl
private lemma tangentScale_sum_pos {x₀ u : Fin 3 → ℝ} (hx₀ : ∃ d : Fin 3, 1 / 2 < |x₀ d|)
    (hu : ∀ d : Fin 3, u d ≠ 0) :
    0 < ∑ d : Fin 3, ((max 0 (|x₀ d| - 1 / 2)) / u d) ^ 2 := by
  rcases hx₀ with ⟨d₀, hd₀⟩
  have hpos : 0 < ((max 0 (|x₀ d₀| - 1 / 2)) / u d₀) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero (ne_of_gt (lt_max_of_lt_right (sub_pos.mpr hd₀))) (hu d₀))
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun d _ ↦
    sq_nonneg ((max 0 (|x₀ d| - 1 / 2)) / u d)) (Finset.mem_univ d₀))
/-- For any center `x₀` outside `[-1/2, 1/2]^3` (`∃ d, 1/2 < |x₀ d|`) and `u d ≠ 0`, the open
ellipsoid at `t = ellipsoidTangentScale x₀ u` is disjoint from `normalizedCentralCell`. -/
theorem disjoint_ellipsoidInterior_tangentScale_normalizedCentralCell {x₀ u : Fin 3 → ℝ}
    (hx₀ : ∃ d : Fin 3, 1 / 2 < |x₀ d|) (hu : ∀ d : Fin 3, u d ≠ 0) :
    let t := ellipsoidTangentScale x₀ u
    Disjoint (ellipsoidInterior x₀ (t * u 0) (t * u 1) (t * u 2)) normalizedCentralCell := by
  dsimp only; rw [Set.disjoint_left]; intro x hx_ell hx_cell
  rw [mem_ellipsoidInterior_iff] at hx_ell; have hS_pos := tangentScale_sum_pos hx₀ hu
  have hge : (∑ d : Fin 3, ((max 0 (|x₀ d| - 1 / 2)) / u d) ^ 2) ≤
      ∑ d : Fin 3, ((x d - x₀ d) / u d) ^ 2 := Finset.sum_le_sum fun d _ ↦ by
    have hle : max 0 (|x₀ d| - 1 / 2) ≤ |x d - x₀ d| := max_le (abs_nonneg _)
      (by linarith [hx_cell d, abs_sub_abs_le_abs_sub (x₀ d) (x d), abs_sub_comm (x₀ d) (x d)])
    rw [div_pow, div_pow]; exact div_le_div_of_nonneg_right
      (sq_le_sq.mpr (by rwa [abs_of_nonneg (le_max_left _ _)])) (sq_nonneg _)
  rw [scaled_ellipsoid_sum, ellipsoidTangentScale_def, Real.sq_sqrt hS_pos.le] at hx_ell
  linarith [(one_le_div hS_pos).mpr hge]
/-- For `∃ d, 1/2 < |x₀ d|` and `u d ≠ 0`, the clamped point `d ↦ max (-1/2) (min (1/2) (x₀ d))`
lies on the boundary of `[-1/2, 1/2]^3` and on the `ellipsoidTangentScale` ellipsoid surface. -/
theorem ellipsoidTangentScale_clampedPoint_mem_boundary {x₀ u : Fin 3 → ℝ}
    (hx₀ : ∃ d : Fin 3, 1 / 2 < |x₀ d|) (hu : ∀ d : Fin 3, u d ≠ 0) :
    let t := ellipsoidTangentScale x₀ u
    let p : Fin 3 → ℝ := fun d ↦ max (-(1 / 2 : ℝ)) (min (1 / 2) (x₀ d))
    (∀ d : Fin 3, p d ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) ∧ (∃ d : Fin 3, |p d| = 1 / 2) ∧
      ((p 0 - x₀ 0) / (t * u 0)) ^ 2 + ((p 1 - x₀ 1) / (t * u 1)) ^ 2 +
        ((p 2 - x₀ 2) / (t * u 2)) ^ 2 = 1 := by
  dsimp only; refine ⟨fun d ↦ ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ?_, ?_⟩
  · rcases hx₀ with ⟨d₀, hd₀⟩; refine ⟨d₀, ?_⟩; rcases lt_abs.mp hd₀ with hgt | hlt
    · rw [min_eq_left hgt.le, max_eq_right (by norm_num)]; norm_num
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; norm_num
  · have hS_pos := tangentScale_sum_pos hx₀ hu
    have hsq_eq : ∀ r : ℝ, (max (-(1 / 2 : ℝ)) (min (1 / 2) r) - r) ^ 2 =
        (max 0 (|r| - 1 / 2)) ^ 2 := fun r ↦ by
      rcases lt_or_ge r (-(1 / 2 : ℝ)) with hr1 | hr1
      · rw [min_eq_right (by linarith), max_eq_left hr1.le, abs_of_neg (by linarith),
          max_eq_right (by linarith)]; ring
      · rcases le_or_gt r (1 / 2 : ℝ) with hr2 | hr2
        · rw [min_eq_right hr2, max_eq_right hr1,
            max_eq_left (by linarith [abs_le.mpr ⟨hr1, hr2⟩])]; ring
        · rw [min_eq_left hr2.le, max_eq_right (by norm_num), abs_of_pos (by linarith),
            max_eq_right (by linarith)]; ring
    rw [scaled_ellipsoid_sum (fun d ↦ max (-(1 / 2 : ℝ)) (min (1 / 2) (x₀ d))),
      ellipsoidTangentScale_def, Real.sq_sqrt hS_pos.le]
    have heq : (∑ d : Fin 3, ((max (-(1 / 2 : ℝ)) (min (1 / 2) (x₀ d)) - x₀ d) / u d) ^ 2) =
        ∑ d : Fin 3, ((max 0 (|x₀ d| - 1 / 2)) / u d) ^ 2 :=
      Finset.sum_congr rfl fun d _ ↦ by rw [div_pow, div_pow, hsq_eq]
    rw [heq]; exact div_self hS_pos.ne'
/-- Switching the roles of the two fluids replaces a convex ellipsoid interior by its non-convex
complement for every center `x₀`, `0 < a`, and `b, c : ℝ`. -/
theorem not_convex_compl_ellipsoidInterior (x₀ : Fin 3 → ℝ) {a b c : ℝ} (ha : 0 < a) :
    ¬ Convex ℝ (ellipsoidInterior x₀ a b c)ᶜ := by
  intro hconv
  let p₁ : Fin 3 → ℝ := ![x₀ 0 + a, x₀ 1, x₀ 2]; let p₂ : Fin 3 → ℝ := ![x₀ 0 - a, x₀ 1, x₀ 2]
  have hmid : ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) ∈ (ellipsoidInterior x₀ a b c)ᶜ :=
    hconv (by simp [p₁, ha.ne']) (by simp [p₂, ha.ne']) (by norm_num) (by norm_num) (by norm_num)
  have heq : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = x₀ := by
    ext d; fin_cases d <;> simp [p₁, p₂] <;> ring
  rw [heq] at hmid; exact hmid (center_mem_ellipsoidInterior x₀ a b c)
/-- Fluid-interchange non-convexity witness for a two-plane wedge: the complement of
`twoPlaneParamRegion (π / 2) 0 0 0 0 0` is non-convex. -/
theorem not_convex_compl_twoPlaneRegion_witness :
    ¬ Convex ℝ (twoPlaneParamRegion (Real.pi / 2) 0 0 0 0 0)ᶜ := by
  intro hconv
  let p₁ : Fin 3 → ℝ := ![1, 0, 1]; let p₂ : Fin 3 → ℝ := ![-(1 / 2), 0, -2]
  have hp₁ : p₁ ∈ (twoPlaneParamRegion (Real.pi / 2) 0 0 0 0 0)ᶜ := by
    simp [twoPlaneParamRegion_def, p₁, dotProduct, Fin.sum_univ_three]
  have hp₂ : p₂ ∈ (twoPlaneParamRegion (Real.pi / 2) 0 0 0 0 0)ᶜ := by
    simp [twoPlaneParamRegion_def, p₂, dotProduct, Fin.sum_univ_three]
  apply @hconv p₁ hp₁ p₂ hp₂ (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp [twoPlaneParamRegion_def, p₁, p₂, dotProduct, Fin.sum_univ_three]; norm_num
/-- Fluid-interchange non-convexity witness for a three-plane octant: the complement of
`threePlaneRegion ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] 0 0 0` is non-convex. -/
theorem not_convex_compl_threePlaneRegion_witness :
    ¬ Convex ℝ (threePlaneRegion ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] 0 0 0)ᶜ := by
  intro hconv
  let p₁ : Fin 3 → ℝ := ![1, -2, -2]; let p₂ : Fin 3 → ℝ := ![-2, 1, -2]
  have hp₁ : p₁ ∈ (threePlaneRegion ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] 0 0 0)ᶜ := by
    simp [p₁, dotProduct, Fin.sum_univ_three]
  have hp₂ : p₂ ∈ (threePlaneRegion ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] 0 0 0)ᶜ := by
    simp [p₂, dotProduct, Fin.sum_univ_three]
  apply @hconv p₁ hp₁ p₂ hp₂ (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp [p₁, p₂, dotProduct, Fin.sum_univ_three]; norm_num
end ParametricRegions

end Papers.arxiv_2507_05218
