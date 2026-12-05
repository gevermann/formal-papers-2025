module

public import Papers.arxiv_2511_13354.FundamentalSolution

/-!
# Half-Plane Geometry, Image Correction, and Distributional Green's PDE

Geometry of the lower half-plane `ℝ²_- = {x | x₂ < 0}`, reflection `qcImagePoint`, image
correction matrix `y(x, ξ) = v*(x, qcImagePoint ξ)` (`\eqref{eq6-1}`), traction-free half-plane
Green's matrix `g* = v* + y`, off-diagonal `C^∞` smoothness, classical/distributional/set-integral
matrix Helmholtz PDEs, and fundamental-solution superposition (Section 3.2,
lines 247–268) for Tsviatko V. Rangelov, George D. Manolis, and Petia S. Dineva, *"Half-plane
Green\`s function for anti-plane elastic 1D hexagonal QCs"* (`arXiv:2511.13354`, CC0 1.0).
-/

public section

namespace Papers.arxiv_2511_13354

open Filter InnerProductSpace Laplacian Matrix MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace SchwartzMap Topology

/-! ### Lower Half-Plane, Boundary Line, and Image Reflection -/

section HalfPlaneGeometry

/-- Open lower half-plane `ℝ²_- = {x | x 1 < 0}` in `EuclideanSpace ℝ (Fin 2)`. -/
def lowerHalfPlane : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 < 0}

/-- Definitional unfolding of `lowerHalfPlane`. -/
lemma lowerHalfPlane_def : lowerHalfPlane = {x : EuclideanSpace ℝ (Fin 2) | x 1 < 0} := by rfl

/-- Membership characterization for `lowerHalfPlane`. -/
@[simp, grind =] lemma mem_lowerHalfPlane_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ lowerHalfPlane ↔ x 1 < 0 := Iff.rfl

/-- The lower half-plane `lowerHalfPlane` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_lowerHalfPlane : IsOpen lowerHalfPlane :=
  isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const

/-- The lower half-plane `lowerHalfPlane` is nonempty. -/
theorem nonempty_lowerHalfPlane : lowerHalfPlane.Nonempty :=
  ⟨Elasticity.planarRealVecMk 0 (-1), by simp⟩

/-- Boundary `{x | x 1 = 0}` of the lower half-plane `ℝ²_-`. -/
def lowerHalfPlaneBoundary : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}

/-- Definitional unfolding of `lowerHalfPlaneBoundary`. -/
lemma lowerHalfPlaneBoundary_def :
    lowerHalfPlaneBoundary = {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} := by rfl

/-- Membership characterization for `lowerHalfPlaneBoundary`. -/
@[simp, grind =] lemma mem_lowerHalfPlaneBoundary_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ lowerHalfPlaneBoundary ↔ x 1 = 0 := Iff.rfl

/-- Reflection `qcImagePoint x = (x 0, -x 1)` across the boundary `{x | x 1 = 0}`. -/
noncomputable def qcImagePoint (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Elasticity.planarRealVecMk (x 0) (-x 1)

/-- Definitional unfolding of `qcImagePoint`. -/
lemma qcImagePoint_def (x : EuclideanSpace ℝ (Fin 2)) :
    qcImagePoint x = Elasticity.planarRealVecMk (x 0) (-x 1) := by rfl

/-- First coordinate of `qcImagePoint x`. -/
@[simp, grind =] lemma qcImagePoint_zero_apply (x : EuclideanSpace ℝ (Fin 2)) :
    qcImagePoint x 0 = x 0 := by rfl

/-- Negated second coordinate of `qcImagePoint x`. -/
@[simp, grind =] lemma qcImagePoint_one_apply (x : EuclideanSpace ℝ (Fin 2)) :
    qcImagePoint x 1 = -x 1 := by rfl

/-- Involution property `qcImagePoint (qcImagePoint x) = x`. -/
@[simp] theorem qcImagePoint_involutive (x : EuclideanSpace ℝ (Fin 2)) :
    qcImagePoint (qcImagePoint x) = x := by apply Elasticity.euclideanRealFinTwo_ext <;> simp

private noncomputable def qcImageIso :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := qcImagePoint; invFun := qcImagePoint
  map_add' x y := by apply Elasticity.euclideanRealFinTwo_ext <;> simp; ring
  map_smul' c x := by apply Elasticity.euclideanRealFinTwo_ext <;> simp [mul_neg]
  left_inv := qcImagePoint_involutive; right_inv := qcImagePoint_involutive
  norm_map' x := by
    change ‖qcImagePoint x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), qcImagePoint_def,
      Elasticity.norm_sq_planarRealVecMk, neg_sq,
      ← Elasticity.norm_sq_planarRealVecMk (x 0) (x 1), Elasticity.planarRealVecMk_eta]

/-- Exact Euclidean distance `\tilde{r}` between `x` and `qcImagePoint xi`. -/
theorem norm_sub_qcImagePoint (x xi : EuclideanSpace ℝ (Fin 2)) :
    ‖x - qcImagePoint xi‖ = Real.sqrt ((x 0 - xi 0) ^ 2 + (x 1 + xi 1) ^ 2) := by
  have hdiff : x - qcImagePoint xi = Elasticity.planarRealVecMk (x 0 - xi 0) (x 1 + xi 1) := by
    apply Elasticity.euclideanRealFinTwo_ext <;> simp [sub_neg_eq_add]
  rw [← Real.sqrt_sq (norm_nonneg _), hdiff, Elasticity.norm_sq_planarRealVecMk]

/-- Symmetry of the image distance `‖x - qcImagePoint xi‖ = ‖xi - qcImagePoint x‖`. -/
theorem norm_sub_qcImagePoint_symm (x xi : EuclideanSpace ℝ (Fin 2)) :
    ‖x - qcImagePoint xi‖ = ‖xi - qcImagePoint x‖ := by
  rw [norm_sub_qcImagePoint, norm_sub_qcImagePoint]; congr 1; ring

/-- Along `x 1 = 0`, the image distance equals `‖x - xi‖`. -/
theorem norm_sub_qcImagePoint_eq_of_coord_one_eq_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 = 0) (xi : EuclideanSpace ℝ (Fin 2)) : ‖x - qcImagePoint xi‖ = ‖x - xi‖ := by
  have hmap : qcImageIso (x - qcImagePoint xi) = x - xi := by
    change qcImagePoint (x - qcImagePoint xi) = x - xi
    apply Elasticity.euclideanRealFinTwo_ext <;> simp [hx, sub_eq_add_neg]
  rw [← hmap, qcImageIso.norm_map]

/-- Any point `x` with `x 1 ≤ 0` is distinct from `qcImagePoint xi` when `xi 1 < 0`. -/
theorem ne_qcImagePoint_of_coord_one_nonpos {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x 1 ≤ 0)
    (hxi : xi 1 < 0) : x ≠ qcImagePoint xi := fun heq ↦ by
  have h1 : x 1 = qcImagePoint xi 1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  rw [qcImagePoint_one_apply] at h1; linarith

end HalfPlaneGeometry

/-! ### Image Correction Term (`\eqref{eq6-1}`) and Half-Plane Green's Matrix -/

section GreenMatrices

/-- Scalar image correction term `qcScalarFundSol a rho omega q x (qcImagePoint xi)`. -/
noncomputable def qcGreenCorrectionScalar (a rho omega : ℝ) (q : ℂ)
    (x xi : EuclideanSpace ℝ (Fin 2)) : ℂ := qcScalarFundSol a rho omega q x (qcImagePoint xi)

/-- Definitional unfolding of `qcGreenCorrectionScalar`. -/
lemma qcGreenCorrectionScalar_def (a rho omega : ℝ) (q : ℂ) (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcGreenCorrectionScalar a rho omega q x xi =
      qcScalarFundSol a rho omega q x (qcImagePoint xi) := by rfl

/-- Exchange symmetry `qcGreenCorrectionScalar a rho omega q x xi =
qcGreenCorrectionScalar a rho omega q xi x`. -/
theorem qcGreenCorrectionScalar_symm (a rho omega : ℝ) (q : ℂ) (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcGreenCorrectionScalar a rho omega q x xi = qcGreenCorrectionScalar a rho omega q xi x :=
  qcScalarFundSol_eq_of_norm_eq a rho omega q (norm_sub_qcImagePoint_symm x xi)

/-- `2 × 2` image correction matrix `y(x, ξ, ω) = v*(x, qcImagePoint ξ, ω)`. -/
noncomputable def qcGreenCorrectionMat (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  qcFundSol c44 R3 K2 rho omega x (qcImagePoint xi)

/-- Definitional unfolding of `qcGreenCorrectionMat`. -/
lemma qcGreenCorrectionMat_def (c44 R3 K2 rho omega : ℝ) (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcGreenCorrectionMat c44 R3 K2 rho omega x xi =
      qcFundSol c44 R3 K2 rho omega x (qcImagePoint xi) := by rfl

/-- Entrywise expansion of `qcGreenCorrectionMat` in terms of `qcDecoupledFundMat`. -/
theorem qcGreenCorrectionMat_apply (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    qcGreenCorrectionMat c44 R3 K2 rho omega x xi i j =
      if i = 0 then (Real.cos (qcAngle c44 R3 K2) : ℂ) *
          qcDecoupledFundMat c44 R3 K2 rho omega x (qcImagePoint xi) 0 j -
        (Real.sin (qcAngle c44 R3 K2) : ℂ) *
          qcDecoupledFundMat c44 R3 K2 rho omega x (qcImagePoint xi) 1 j
      else (Real.sin (qcAngle c44 R3 K2) : ℂ) *
          qcDecoupledFundMat c44 R3 K2 rho omega x (qcImagePoint xi) 0 j +
        (Real.cos (qcAngle c44 R3 K2) : ℂ) *
          qcDecoupledFundMat c44 R3 K2 rho omega x (qcImagePoint xi) 1 j :=
  qcFundSol_apply c44 R3 K2 rho omega x (qcImagePoint xi) i j

/-- Matrix symmetry `(qcGreenCorrectionMat c44 R3 K2 rho omega x xi).IsSymm`. -/
@[simp] theorem qcGreenCorrectionMat_isSymm (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) : (qcGreenCorrectionMat c44 R3 K2 rho omega x xi).IsSymm :=
  qcFundSol_isSymm c44 R3 K2 rho omega x (qcImagePoint xi)

/-- Exchange symmetry `qcGreenCorrectionMat c44 R3 K2 rho omega x xi =
qcGreenCorrectionMat c44 R3 K2 rho omega xi x`. -/
theorem qcGreenCorrectionMat_symm (c44 R3 K2 rho omega : ℝ) (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcGreenCorrectionMat c44 R3 K2 rho omega x xi =
      qcGreenCorrectionMat c44 R3 K2 rho omega xi x :=
  qcFundSol_eq_of_norm_eq c44 R3 K2 rho omega (norm_sub_qcImagePoint_symm x xi)

/-- First-kind Hankel closed form for `qcGreenCorrectionMat`. -/
theorem qcGreenCorrectionMat_eq_hankelH1Int (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) : qcGreenCorrectionMat c44 R3 K2 rho omega x xi =
    (let a1 := qcEigenvaluePos c44 R3 K2; let a2 := qcEigenvalueNeg c44 R3 K2
    let psi := qcAngle c44 R3 K2
    let p1 := (Complex.I / (4 * (a1 : ℂ))) * Complex.hankelH1Int 0
      (qcWaveNumber a1 rho omega * ‖x - qcImagePoint xi‖)
    let p2 := (Complex.I / (4 * (a2 : ℂ))) * Complex.hankelH1Int 0
      (qcWaveNumber a2 rho omega * ‖x - qcImagePoint xi‖)
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (Real.cos psi : ℂ) ^ 2 * p1 +
      (Real.sin psi : ℂ) ^ 2 * p2 else (Real.cos psi : ℂ) * (Real.sin psi : ℂ) * (p1 - p2))
    else (if j = 0 then (Real.cos psi : ℂ) * (Real.sin psi : ℂ) * (p1 - p2)
      else (Real.sin psi : ℂ) ^ 2 * p1 + (Real.cos psi : ℂ) ^ 2 * p2)) :=
  qcFundSol_eq_hankelH1Int c44 R3 K2 rho omega x (qcImagePoint xi)

/-- Slit-plane Macdonald closed form for `qcGreenCorrectionMat`. -/
theorem qcGreenCorrectionMat_eq_besselKSlit {c44 R3 K2 rho omega : ℝ}
    (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ qcImagePoint xi) :
    qcGreenCorrectionMat c44 R3 K2 rho omega x xi =
      (let a1 := qcEigenvaluePos c44 R3 K2; let a2 := qcEigenvalueNeg c44 R3 K2
      let psi := qcAngle c44 R3 K2
      let p1 := (1 / (2 * Real.pi * a1 : ℂ)) * Complex.besselKSlit 0
        (-Complex.I * (qcWaveNumber a1 rho omega : ℂ) * (‖x - qcImagePoint xi‖ : ℂ))
      let p2 := (1 / (2 * Real.pi * a2 : ℂ)) * Complex.besselKSlit 0
        (-Complex.I * (qcWaveNumber a2 rho omega : ℂ) * (‖x - qcImagePoint xi‖ : ℂ))
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (Real.cos psi : ℂ) ^ 2 * p1 +
        (Real.sin psi : ℂ) ^ 2 * p2 else (Real.cos psi : ℂ) * (Real.sin psi : ℂ) * (p1 - p2))
      else (if j = 0 then (Real.cos psi : ℂ) * (Real.sin psi : ℂ) * (p1 - p2)
        else (Real.sin psi : ℂ) ^ 2 * p1 + (Real.cos psi : ℂ) ^ 2 * p2)) :=
  qcFundSol_eq_besselKSlit hpos hrho homega hx

/-- Along the boundary `x 1 = 0`, `qcGreenCorrectionMat` coincides with `qcFundSol`. -/
theorem qcGreenCorrectionMat_eq_qcFundSol_of_coord_one_eq_zero (c44 R3 K2 rho omega : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) (xi : EuclideanSpace ℝ (Fin 2)) :
    qcGreenCorrectionMat c44 R3 K2 rho omega x xi = qcFundSol c44 R3 K2 rho omega x xi :=
  qcFundSol_eq_of_norm_eq c44 R3 K2 rho omega (norm_sub_qcImagePoint_eq_of_coord_one_eq_zero hx xi)

/-- Traction-free lower half-plane Green's matrix `g*(x, ξ, ω) = v*(x, ξ, ω) + y(x, ξ, ω)`. -/
noncomputable def qcHalfPlaneGreen (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  qcFundSol c44 R3 K2 rho omega x xi + qcGreenCorrectionMat c44 R3 K2 rho omega x xi

/-- Definitional unfolding of `qcHalfPlaneGreen`. -/
lemma qcHalfPlaneGreen_def (c44 R3 K2 rho omega : ℝ) (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcHalfPlaneGreen c44 R3 K2 rho omega x xi =
      qcFundSol c44 R3 K2 rho omega x xi +
        qcGreenCorrectionMat c44 R3 K2 rho omega x xi := by rfl

/-- Entrywise evaluation of `qcHalfPlaneGreen`. -/
@[simp, grind =] lemma qcHalfPlaneGreen_apply (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    qcHalfPlaneGreen c44 R3 K2 rho omega x xi i j = qcFundSol c44 R3 K2 rho omega x xi i j +
      qcGreenCorrectionMat c44 R3 K2 rho omega x xi i j := by rfl

/-- First-kind Hankel closed form for `qcHalfPlaneGreen`. -/
theorem qcHalfPlaneGreen_eq_hankelH1Int (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) : qcHalfPlaneGreen c44 R3 K2 rho omega x xi =
    (let a1 := qcEigenvaluePos c44 R3 K2; let a2 := qcEigenvalueNeg c44 R3 K2
    let k1 := qcWaveNumber a1 rho omega; let k2 := qcWaveNumber a2 rho omega
    let psi := qcAngle c44 R3 K2
    let p1 := (Complex.I / (4 * (a1 : ℂ))) * (Complex.hankelH1Int 0 (k1 * ‖x - xi‖) +
      Complex.hankelH1Int 0 (k1 * ‖x - qcImagePoint xi‖))
    let p2 := (Complex.I / (4 * (a2 : ℂ))) * (Complex.hankelH1Int 0 (k2 * ‖x - xi‖) +
      Complex.hankelH1Int 0 (k2 * ‖x - qcImagePoint xi‖))
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (Real.cos psi : ℂ) ^ 2 * p1 +
      (Real.sin psi : ℂ) ^ 2 * p2 else (Real.cos psi : ℂ) * (Real.sin psi : ℂ) * (p1 - p2))
    else (if j = 0 then (Real.cos psi : ℂ) * (Real.sin psi : ℂ) * (p1 - p2)
      else (Real.sin psi : ℂ) ^ 2 * p1 + (Real.cos psi : ℂ) ^ 2 * p2)) := by
  ext i j
  rw [qcHalfPlaneGreen_apply, qcFundSol_eq_hankelH1Int, qcGreenCorrectionMat_eq_hankelH1Int]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Slit-plane Macdonald closed form for `qcHalfPlaneGreen`. -/
theorem qcHalfPlaneGreen_eq_besselKSlit {c44 R3 K2 rho omega : ℝ}
    (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) (hx' : x ≠ qcImagePoint xi) :
    qcHalfPlaneGreen c44 R3 K2 rho omega x xi =
      (let a1 := qcEigenvaluePos c44 R3 K2; let a2 := qcEigenvalueNeg c44 R3 K2
      let k1 := qcWaveNumber a1 rho omega; let k2 := qcWaveNumber a2 rho omega
      let psi := qcAngle c44 R3 K2
      let p1 := (1 / (2 * Real.pi * a1 : ℂ)) * (Complex.besselKSlit 0
        (-Complex.I * (k1 : ℂ) * (‖x - xi‖ : ℂ)) + Complex.besselKSlit 0
        (-Complex.I * (k1 : ℂ) * (‖x - qcImagePoint xi‖ : ℂ)))
      let p2 := (1 / (2 * Real.pi * a2 : ℂ)) * (Complex.besselKSlit 0
        (-Complex.I * (k2 : ℂ) * (‖x - xi‖ : ℂ)) + Complex.besselKSlit 0
        (-Complex.I * (k2 : ℂ) * (‖x - qcImagePoint xi‖ : ℂ)))
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (Real.cos psi : ℂ) ^ 2 * p1 +
        (Real.sin psi : ℂ) ^ 2 * p2 else (Real.cos psi : ℂ) * (Real.sin psi : ℂ) * (p1 - p2))
      else (if j = 0 then (Real.cos psi : ℂ) * (Real.sin psi : ℂ) * (p1 - p2)
        else (Real.sin psi : ℂ) ^ 2 * p1 + (Real.cos psi : ℂ) ^ 2 * p2)) := by
  ext i j; rw [qcHalfPlaneGreen_apply, qcFundSol_eq_besselKSlit hpos hrho homega hx,
    qcGreenCorrectionMat_eq_besselKSlit hpos hrho homega hx']
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Matrix symmetry `(qcHalfPlaneGreen c44 R3 K2 rho omega x xi).IsSymm`. -/
@[simp] theorem qcHalfPlaneGreen_isSymm (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) : (qcHalfPlaneGreen c44 R3 K2 rho omega x xi).IsSymm := by
  rw [qcHalfPlaneGreen_def]
  exact (qcFundSol_isSymm c44 R3 K2 rho omega x xi).add
    (qcGreenCorrectionMat_isSymm c44 R3 K2 rho omega x xi)

/-- Exchange symmetry `qcHalfPlaneGreen c44 R3 K2 rho omega x xi =
qcHalfPlaneGreen c44 R3 K2 rho omega xi x`. -/
theorem qcHalfPlaneGreen_symm (c44 R3 K2 rho omega : ℝ) (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcHalfPlaneGreen c44 R3 K2 rho omega x xi = qcHalfPlaneGreen c44 R3 K2 rho omega xi x := by
  rw [qcHalfPlaneGreen_def, qcHalfPlaneGreen_def, qcFundSol_symm, qcGreenCorrectionMat_symm]

end GreenMatrices

/-! ### Smoothness, Homogeneous PDE for `y`, and Distributional Half-Plane PDE -/

section SmoothnessAndPDE

private lemma qcMatrixHelmholtzOp_add (c44 R3 K2 rho omega : ℝ)
    {U V : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hU : ∀ i j : Fin 2, ContDiffAt ℝ 2 (fun z ↦ U z i j) x)
    (hV : ∀ i j : Fin 2, ContDiffAt ℝ 2 (fun z ↦ V z i j) x) :
    qcMatrixHelmholtzOp c44 R3 K2 rho omega (fun z ↦ U z + V z) x =
      qcMatrixHelmholtzOp c44 R3 K2 rho omega U x +
        qcMatrixHelmholtzOp c44 R3 K2 rho omega V x := by
  have hL (k j : Fin 2) : Elasticity.planarScalarLaplacian (fun y ↦ U y k j + V y k j) x =
      Elasticity.planarScalarLaplacian (fun y ↦ U y k j) x +
        Elasticity.planarScalarLaplacian (fun y ↦ V y k j) x := by
    have hf := ((hU k j).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
    have hg := ((hV k j).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
    have h2 (l : Fin 2) : Elasticity.planarPartial l (Elasticity.planarPartial l
        (fun z ↦ U z k j + V z k j)) x = Elasticity.planarPartial l (Elasticity.planarPartial l
        (fun z ↦ U z k j)) x + Elasticity.planarPartial l (Elasticity.planarPartial l
        (fun z ↦ V z k j)) x := by
      have hp : Elasticity.planarPartial l (fun z ↦ U z k j + V z k j) =ᶠ[𝓝 x] fun z ↦
          Elasticity.planarPartial l (fun w ↦ U w k j) z +
            Elasticity.planarPartial l (fun w ↦ V w k j) z := by
        filter_upwards [hf, hg] with y hyf hyg; exact Elasticity.planarPartial_add l hyf hyg
      rw [Elasticity.planarPartial_congr_nhds l hp, Elasticity.planarPartial_add l
        ((hU k j).differentiableAt_planarPartial l) ((hV k j).differentiableAt_planarPartial l)]
    rw [Elasticity.planarScalarLaplacian_def, h2 0, h2 1, Elasticity.planarScalarLaplacian_def,
      Elasticity.planarScalarLaplacian_def]; ring
  ext i j; simp only [qcMatrixHelmholtzOp_apply, Matrix.add_apply]; simp_rw [hL, Fin.sum_univ_two]
  ring

section
variable {c44 R3 K2 rho omega : ℝ}

/-- Entrywise `C^∞` smoothness of `z ↦ qcGreenCorrectionMat c44 R3 K2 rho omega z xi` on
`{x | x 1 ≤ 0}` when `xi ∈ lowerHalfPlane`. -/
theorem contDiffAt_qcGreenCorrectionMat_left (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho)
    (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x 1 ≤ 0)
    (hxi : xi ∈ lowerHalfPlane) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun z ↦ qcGreenCorrectionMat c44 R3 K2 rho omega z xi i j) x :=
  contDiffAt_qcFundSol_left hpos hrho homega
    (ne_qcImagePoint_of_coord_one_nonpos hx ((mem_lowerHalfPlane_iff xi).mp hxi)) i j

/-- Homogeneous quasicrystal matrix Helmholtz PDE `[C Δ + Γ] y(·, ξ) = 0` on `{x | x 1 ≤ 0}`
when `IsWellPosedQC c44 R3 K2`, `0 < rho`, `0 < omega`, and `xi ∈ lowerHalfPlane`. -/
theorem qcMatrixHelmholtzOp_qcGreenCorrectionMat_eq_zero (hwell : IsWellPosedQC c44 R3 K2)
    (hrho : 0 < rho) (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x 1 ≤ 0)
    (hxi : xi ∈ lowerHalfPlane) :
    qcMatrixHelmholtzOp c44 R3 K2 rho omega
      (fun z ↦ qcGreenCorrectionMat c44 R3 K2 rho omega z xi) x = 0 :=
  qcMatrixHelmholtzOp_qcFundSol_eq_zero hwell hrho homega
    (ne_qcImagePoint_of_coord_one_nonpos hx ((mem_lowerHalfPlane_iff xi).mp hxi))

/-- Column-wise homogeneous quasicrystal Helmholtz PDE for `y(·, ξ)` on `{x | x 1 ≤ 0}` when
`xi ∈ lowerHalfPlane`. -/
theorem qcHelmholtzOp_qcGreenCorrectionMat_col_eq_zero (hwell : IsWellPosedQC c44 R3 K2)
    (hrho : 0 < rho) (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x 1 ≤ 0)
    (hxi : xi ∈ lowerHalfPlane) (j : Fin 2) :
    qcHelmholtzOp c44 R3 K2 rho omega (fun z ↦ qcGreenCorrectionMat c44 R3 K2 rho omega z xi 0 j)
      (fun z ↦ qcGreenCorrectionMat c44 R3 K2 rho omega z xi 1 j) x = 0 := by
  rw [← qcMatrixHelmholtzOp_col_eq_qcHelmholtzOp,
    qcMatrixHelmholtzOp_qcGreenCorrectionMat_eq_zero hwell hrho homega hx hxi]; rfl

/-- Entrywise off-diagonal `C^∞` smoothness of `z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi` on
`{x | x 1 ≤ 0}` away from `xi` when `xi ∈ lowerHalfPlane`. -/
theorem contDiffAt_qcHalfPlaneGreen_left (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho)
    (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x 1 ≤ 0)
    (hxi : xi ∈ lowerHalfPlane) (hne : x ≠ xi) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi i j) x :=
  (contDiffAt_qcFundSol_left hpos hrho homega hne i j).add
    (contDiffAt_qcGreenCorrectionMat_left hpos hrho homega hx hxi i j)

/-- Off-diagonal classical quasicrystal matrix Helmholtz PDE `[C Δ + Γ] g*(·, ξ) = 0` on
`{x | x 1 ≤ 0}` away from `xi` when `IsWellPosedQC c44 R3 K2`, `0 < rho`, `0 < omega`, and
`xi ∈ lowerHalfPlane`. -/
theorem qcMatrixHelmholtzOp_qcHalfPlaneGreen_eq_zero (hwell : IsWellPosedQC c44 R3 K2)
    (hrho : 0 < rho) (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x 1 ≤ 0)
    (hxi : xi ∈ lowerHalfPlane) (hne : x ≠ xi) :
    qcMatrixHelmholtzOp c44 R3 K2 rho omega
      (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi) x = 0 := by
  have hV (i j : Fin 2) : ContDiffAt ℝ 2 (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi i j) x :=
    (contDiffAt_qcFundSol_left hwell.isPosDefQC hrho homega hne i j).of_le (by simp)
  have hY (i j : Fin 2) :
      ContDiffAt ℝ 2 (fun z ↦ qcGreenCorrectionMat c44 R3 K2 rho omega z xi i j) x :=
    (contDiffAt_qcGreenCorrectionMat_left hwell.isPosDefQC hrho homega hx hxi i j).of_le (by simp)
  rw [show (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi) = fun z ↦
        qcFundSol c44 R3 K2 rho omega z xi + qcGreenCorrectionMat c44 R3 K2 rho omega z xi
      by rfl,
    qcMatrixHelmholtzOp_add c44 R3 K2 rho omega hV hY,
    qcMatrixHelmholtzOp_qcFundSol_eq_zero hwell hrho homega hne,
    qcMatrixHelmholtzOp_qcGreenCorrectionMat_eq_zero hwell hrho homega hx hxi, add_zero]

/-- Column-wise off-diagonal quasicrystal Helmholtz PDE for `g*(·, ξ)` on `{x | x 1 ≤ 0}` away
from `xi` when `IsWellPosedQC c44 R3 K2`, `0 < rho`, `0 < omega`, and `xi ∈ lowerHalfPlane`. -/
theorem qcHelmholtzOp_qcHalfPlaneGreen_col_eq_zero (hwell : IsWellPosedQC c44 R3 K2)
    (hrho : 0 < rho) (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x 1 ≤ 0)
    (hxi : xi ∈ lowerHalfPlane) (hne : x ≠ xi) (j : Fin 2) :
    qcHelmholtzOp c44 R3 K2 rho omega (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi 0 j)
      (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi 1 j) x = 0 := by
  rw [← qcMatrixHelmholtzOp_col_eq_qcHelmholtzOp,
    qcMatrixHelmholtzOp_qcHalfPlaneGreen_eq_zero hwell hrho homega hx hxi hne]; rfl

/-- Superposition with a homogeneous solution (Section 3.2, line 249): adding any `C^2`
homogeneous matrix field `Y` (`[C Δ + Γ] Y(x) = 0`) to `qcFundSol c44 R3 K2 rho omega · xi`
preserves the classical off-diagonal Helmholtz PDE `[C Δ + Γ](v*(·, ξ) + Y)(x) = 0` at
`x ≠ xi`. -/
theorem qcMatrixHelmholtzOp_qcFundSol_add_eq_zero (hwell : IsWellPosedQC c44 R3 K2)
    (hrho : 0 < rho) (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi)
    {Y : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hYsmooth : ∀ i j : Fin 2, ContDiffAt ℝ 2 (fun z ↦ Y z i j) x)
    (hYhom : qcMatrixHelmholtzOp c44 R3 K2 rho omega Y x = 0) :
    qcMatrixHelmholtzOp c44 R3 K2 rho omega
      (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi + Y z) x = 0 := by
  have hV (i j : Fin 2) : ContDiffAt ℝ 2 (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi i j) x :=
    (contDiffAt_qcFundSol_left hwell.isPosDefQC hrho homega hx i j).of_le (by simp)
  rw [qcMatrixHelmholtzOp_add c44 R3 K2 rho omega hV hYsmooth,
    qcMatrixHelmholtzOp_qcFundSol_eq_zero hwell hrho homega hx, hYhom, add_zero]

private lemma integrable_qcMatrixHelmholtzOp_mul_qcFundSol (hpos : IsPosDefQC c44 R3 K2)
    (hrho : 0 < rho) (homega : 0 < omega) (xi : EuclideanSpace ℝ (Fin 2))
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (i j : Fin 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ m : Fin 2, (qcConstitutiveMatrixC c44 R3 K2
      i m * Δ (φ : _ → ℂ) x + qcFrequencyMatrixC rho omega i m * φ x) *
      qcFundSol c44 R3 K2 rho omega x xi m j) := by
  have hdec (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : Fin 2) :
      Integrable (fun x ↦ ψ x * qcDecoupledFundMat c44 R3 K2 rho omega x xi k j) := by
    simp_rw [qcDecoupledFundMat_apply]; obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact integrable_schwartz_mul_qcScalarFundSol (qcEigenvaluePos_pos hpos) hrho homega _ xi ψ
    · exact integrable_schwartz_mul_qcScalarFundSol (qcEigenvalueNeg_pos hpos) hrho homega _ xi ψ
  have hmul (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (m : Fin 2) :
      Integrable (fun x ↦ ψ x * qcFundSol c44 R3 K2 rho omega x xi m j) := by
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · exact (((hdec ψ 0).const_mul (Real.cos (qcAngle c44 R3 K2) : ℂ)).sub
          ((hdec ψ 1).const_mul (Real.sin (qcAngle c44 R3 K2) : ℂ))).congr <|
        .of_forall fun x ↦ by dsimp only; rw [qcFundSol_apply]; simp; ring
    · exact (((hdec ψ 0).const_mul (Real.sin (qcAngle c44 R3 K2) : ℂ)).add
          ((hdec ψ 1).const_mul (Real.cos (qcAngle c44 R3 K2) : ℂ))).congr <|
        .of_forall fun x ↦ by dsimp only; rw [qcFundSol_apply]; simp; ring
  have hterm (m : Fin 2) : Integrable (fun x ↦ (qcConstitutiveMatrixC c44 R3 K2 i m *
      Δ (φ : _ → ℂ) x + qcFrequencyMatrixC rho omega i m * φ x) *
      qcFundSol c44 R3 K2 rho omega x xi m j) :=
    (((hmul (Δ φ) m).const_mul (qcConstitutiveMatrixC c44 R3 K2 i m)).add
        ((hmul φ m).const_mul (qcFrequencyMatrixC rho omega i m))).congr <|
      .of_forall fun x ↦ by simp only [Pi.add_apply, SchwartzMap.laplacian_apply]; ring
  simp_rw [Fin.sum_univ_two]; exact (hterm 0).add (hterm 1)

private lemma integral_qcMatrixHelmholtzOp_add
    {U V : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    {φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)} {i j : Fin 2}
    (hU : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ m : Fin 2, (qcConstitutiveMatrixC c44
      R3 K2 i m * Δ (φ : _ → ℂ) x + qcFrequencyMatrixC rho omega i m * φ x) * U x m j))
    (hV : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ m : Fin 2, (qcConstitutiveMatrixC c44
      R3 K2 i m * Δ (φ : _ → ℂ) x + qcFrequencyMatrixC rho omega i m * φ x) * V x m j)) :
    (∫ x : EuclideanSpace ℝ (Fin 2), ∑ m : Fin 2, (qcConstitutiveMatrixC c44 R3 K2 i m *
        Δ (φ : _ → ℂ) x + qcFrequencyMatrixC rho omega i m * φ x) * (U x m j + V x m j)) =
      (∫ x, ∑ m : Fin 2, (qcConstitutiveMatrixC c44 R3 K2 i m * Δ (φ : _ → ℂ) x +
        qcFrequencyMatrixC rho omega i m * φ x) * U x m j) + (∫ x, ∑ m : Fin 2,
      (qcConstitutiveMatrixC c44 R3 K2 i m * Δ (φ : _ → ℂ) x + qcFrequencyMatrixC rho omega i m *
        φ x) * V x m j) := by
  rw [← integral_add hU hV]; congr 1; ext x; simp only [mul_add, Finset.sum_add_distrib]

/-- Distributional superposition with a homogeneous solution (Section 3.2, line 249): adding any
matrix field `Y` integrable against `Δ φ` and `φ` that satisfies the distributional homogeneous
PDE `∫ x, ∑ m, (C_{im} Δφ(x) + Γ_{im} φ(x)) Y(x)_{mj} = 0` to `qcFundSol` preserves the exact
full-plane distributional fundamental solution identity `-δ(x - ξ) I₂`. -/
theorem integral_qcMatrixHelmholtzOp_mul_qcFundSol_add (hwell : IsWellPosedQC c44 R3 K2)
    (hrho : 0 < rho) (homega : 0 < omega) (xi : EuclideanSpace ℝ (Fin 2))
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (i j : Fin 2)
    {Y : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hIntLap : ∀ m : Fin 2, Integrable (fun x ↦ Δ (φ : _ → ℂ) x * Y x m j))
    (hIntPhi : ∀ m : Fin 2, Integrable (fun x ↦ φ x * Y x m j))
    (hYhom : ∫ x : EuclideanSpace ℝ (Fin 2), ∑ m : Fin 2, (qcConstitutiveMatrixC c44 R3 K2 i m *
        Δ (φ : _ → ℂ) x + qcFrequencyMatrixC rho omega i m * φ x) * Y x m j = 0) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ∑ m : Fin 2, (qcConstitutiveMatrixC c44 R3 K2 i m *
        Δ (φ : _ → ℂ) x + qcFrequencyMatrixC rho omega i m * φ x) *
        (qcFundSol c44 R3 K2 rho omega x xi m j + Y x m j) = -(if i = j then 1 else 0) * φ xi := by
  have hYint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ m : Fin 2,
      (qcConstitutiveMatrixC c44 R3 K2 i m * Δ (φ : _ → ℂ) x +
        qcFrequencyMatrixC rho omega i m * φ x) * Y x m j) := by
    have hterm (m : Fin 2) : Integrable (fun x ↦ (qcConstitutiveMatrixC c44 R3 K2 i m *
        Δ (φ : _ → ℂ) x + qcFrequencyMatrixC rho omega i m * φ x) * Y x m j) :=
      (((hIntLap m).const_mul (qcConstitutiveMatrixC c44 R3 K2 i m)).add
        ((hIntPhi m).const_mul (qcFrequencyMatrixC rho omega i m))).congr <|
        .of_forall fun x ↦ by simp only [Pi.add_apply]; ring
    simp_rw [Fin.sum_univ_two]; exact (hterm 0).add (hterm 1)
  rw [integral_qcMatrixHelmholtzOp_add
      (integrable_qcMatrixHelmholtzOp_mul_qcFundSol hwell.isPosDefQC hrho homega xi φ i j) hYint,
    integral_qcMatrixHelmholtzOp_mul_qcFundSol hwell hrho homega xi φ i j, hYhom, add_zero]

/-- Unrestricted distributional pairing of `[C Δ + Γ] φ` against `qcHalfPlaneGreen`, yielding
`-(if i = j then 1 else 0) * (φ xi + φ (qcImagePoint xi))`. -/
theorem integral_qcMatrixHelmholtzOp_mul_qcHalfPlaneGreen (hwell : IsWellPosedQC c44 R3 K2)
    (hrho : 0 < rho) (homega : 0 < omega) (xi : EuclideanSpace ℝ (Fin 2))
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (i j : Fin 2) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ∑ m : Fin 2, (qcConstitutiveMatrixC c44 R3 K2 i m *
        Δ (φ : _ → ℂ) x + qcFrequencyMatrixC rho omega i m * φ x) *
        qcHalfPlaneGreen c44 R3 K2 rho omega x xi m j =
      -(if i = j then 1 else 0) * (φ xi + φ (qcImagePoint xi)) := by
  rw [show (fun x ↦ ∑ m : Fin 2, (qcConstitutiveMatrixC c44 R3 K2 i m * Δ (φ : _ → ℂ) x +
        qcFrequencyMatrixC rho omega i m * φ x) * qcHalfPlaneGreen c44 R3 K2 rho omega x xi m j) =
      fun x ↦ ∑ m : Fin 2, (qcConstitutiveMatrixC c44 R3 K2 i m * Δ (φ : _ → ℂ) x +
        qcFrequencyMatrixC rho omega i m * φ x) * (qcFundSol c44 R3 K2 rho omega x xi m j +
          qcFundSol c44 R3 K2 rho omega x (qcImagePoint xi) m j) by rfl,
    integral_qcMatrixHelmholtzOp_add
      (integrable_qcMatrixHelmholtzOp_mul_qcFundSol hwell.isPosDefQC hrho homega xi φ i j)
      (integrable_qcMatrixHelmholtzOp_mul_qcFundSol hwell.isPosDefQC hrho homega
        (qcImagePoint xi) φ i j),
    integral_qcMatrixHelmholtzOp_mul_qcFundSol hwell hrho homega xi φ i j,
    integral_qcMatrixHelmholtzOp_mul_qcFundSol hwell hrho homega (qcImagePoint xi) φ i j]; ring

/-- Distributional half-plane PDE under `IsWellPosedQC c44 R3 K2`, `0 < rho`, `0 < omega`:
whenever `φ (qcImagePoint xi) = 0`, pairing `[C Δ + Γ] φ` with `g*(·, ξ)` yields `-δ_{ij} φ(ξ)`. -/
theorem integral_qcMatrixHelmholtzOp_mul_qcHalfPlaneGreen_of_eq_zero
    (hwell : IsWellPosedQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {xi : EuclideanSpace ℝ (Fin 2)} {φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)}
    (hphi : φ (qcImagePoint xi) = 0) (i j : Fin 2) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ∑ m : Fin 2, (qcConstitutiveMatrixC c44 R3 K2 i m *
        Δ (φ : _ → ℂ) x + qcFrequencyMatrixC rho omega i m * φ x) *
        qcHalfPlaneGreen c44 R3 K2 rho omega x xi m j = -(if i = j then 1 else 0) * φ xi := by
  rw [integral_qcMatrixHelmholtzOp_mul_qcHalfPlaneGreen hwell hrho homega xi φ i j, hphi, add_zero]

/-- Distributional half-plane PDE under `IsWellPosedQC c44 R3 K2`, `0 < rho`, `0 < omega` for any
Schwartz test function supported inside `lowerHalfPlane` and source `xi ∈ lowerHalfPlane`. -/
theorem integral_qcMatrixHelmholtzOp_mul_qcHalfPlaneGreen_of_support_subset
    (hwell : IsWellPosedQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {xi : EuclideanSpace ℝ (Fin 2)} (hxi : xi ∈ lowerHalfPlane)
    {φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)}
    (hsupp : Function.support (φ : EuclideanSpace ℝ (Fin 2) → ℂ) ⊆ lowerHalfPlane) (i j : Fin 2) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ∑ m : Fin 2, (qcConstitutiveMatrixC c44 R3 K2 i m *
        Δ (φ : _ → ℂ) x + qcFrequencyMatrixC rho omega i m * φ x) *
        qcHalfPlaneGreen c44 R3 K2 rho omega x xi m j = -(if i = j then 1 else 0) * φ xi := by
  refine integral_qcMatrixHelmholtzOp_mul_qcHalfPlaneGreen_of_eq_zero hwell hrho homega ?_ i j
  by_contra hne
  have hmem : qcImagePoint xi ∈ lowerHalfPlane := hsupp (Function.mem_support.mpr hne)
  rw [mem_lowerHalfPlane_iff, qcImagePoint_one_apply] at hmem; rw [mem_lowerHalfPlane_iff] at hxi
  linarith

private lemma laplacian_eq_zero_of_support_subset_lowerHalfPlane
    {φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)}
    (hsupp : Function.support (φ : EuclideanSpace ℝ (Fin 2) → ℂ) ⊆ lowerHalfPlane)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ lowerHalfPlane) :
    Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x = 0 := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 < y 1}
  have hUopen : IsOpen U := isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)
  have hphiU : ∀ y ∈ U, (φ : EuclideanSpace ℝ (Fin 2) → ℂ) y = 0 := fun y hy ↦
    Function.notMem_support.mp fun hmem ↦ by
      linarith [(mem_lowerHalfPlane_iff y).mp (hsupp hmem), show 0 < y 1 from hy]
  have hlapU : ∀ y ∈ U, Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) y = 0 := fun y hy ↦ by
    have hp (l : Fin 2) : Elasticity.planarPartial l (φ : _ → ℂ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hUopen.mem_nhds hy] with z hz
      rw [Elasticity.planarPartial_congr_nhds l
        (Filter.eventuallyEq_of_mem (hUopen.mem_nhds hz) hphiU)]; simp
    rw [laplacian_eq_planarScalarLaplacian ((φ.smooth 2).contDiffAt),
      Elasticity.planarScalarLaplacian_def, Elasticity.planarPartial_congr_nhds 0 (hp 0),
      Elasticity.planarPartial_congr_nhds 1 (hp 1)]; simp
  have hx_cl : x ∈ closure U := by
    rw [Metric.mem_closure_iff]; intro ε hε
    refine ⟨x + (ε / 2) • Elasticity.planarBasis 1, ?_, ?_⟩
    · change 0 < (x + (ε / 2) • Elasticity.planarBasis 1) 1
      have hx1 : 0 ≤ x 1 := not_lt.mp ((mem_lowerHalfPlane_iff x).not.mp hx)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Elasticity.planarBasis_def,
        PiLp.single_apply, Fin.isValue, ite_true, mul_one]; linarith
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith),
        Elasticity.planarBasis_def, PiLp.norm_single, norm_one, mul_one]; linarith
  let ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := Δ φ
  have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin 2) | Δ (φ : _ → ℂ) z = 0} := by
    rw [show {z : EuclideanSpace ℝ (Fin 2) | Δ (φ : _ → ℂ) z = 0} = (⇑ψ) ⁻¹' {0} from
      Set.ext fun z ↦ by simp [ψ, SchwartzMap.laplacian_apply]]
    exact isClosed_singleton.preimage ψ.continuous
  exact hclosed.closure_subset_iff.mpr hlapU hx_cl

/-- Set-integral distributional half-plane PDE over `lowerHalfPlane` under
`IsWellPosedQC c44 R3 K2`, `0 < rho`, `0 < omega` for any Schwartz test function supported inside
`lowerHalfPlane` and source `xi ∈ lowerHalfPlane`. -/
theorem setIntegral_qcMatrixHelmholtzOp_mul_qcHalfPlaneGreen
    (hwell : IsWellPosedQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {xi : EuclideanSpace ℝ (Fin 2)} (hxi : xi ∈ lowerHalfPlane)
    {φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)}
    (hsupp : Function.support (φ : EuclideanSpace ℝ (Fin 2) → ℂ) ⊆ lowerHalfPlane) (i j : Fin 2) :
    ∫ x in lowerHalfPlane, ∑ m : Fin 2, (qcConstitutiveMatrixC c44 R3 K2 i m *
        Δ (φ : _ → ℂ) x + qcFrequencyMatrixC rho omega i m * φ x) *
        qcHalfPlaneGreen c44 R3 K2 rho omega x xi m j = -(if i = j then 1 else 0) * φ xi := by
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero,
    integral_qcMatrixHelmholtzOp_mul_qcHalfPlaneGreen_of_support_subset hwell hrho homega hxi
      hsupp i j]
  intro x hx; simp [Function.notMem_support.mp fun hmem ↦ hx (hsupp hmem),
    laplacian_eq_zero_of_support_subset_lowerHalfPlane hsupp hx]

/-- Non-vacuity of compactly supported smooth test functions inside `lowerHalfPlane`: for every
`xi ∈ lowerHalfPlane`, there exists `φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)` supported inside
`lowerHalfPlane` with `φ xi ≠ 0`. -/
theorem exists_schwartz_support_subset_lowerHalfPlane
    {xi : EuclideanSpace ℝ (Fin 2)} (hxi : xi ∈ lowerHalfPlane) :
    ∃ φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ),
      Function.support (φ : EuclideanSpace ℝ (Fin 2) → ℂ) ⊆ lowerHalfPlane ∧ φ xi ≠ 0 := by
  have hneg : 0 < -xi 1 := neg_pos.mpr ((mem_lowerHalfPlane_iff xi).mp hxi)
  let b : ContDiffBump xi := ⟨(-xi 1) / 2, -xi 1, by linarith, by linarith⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (b x : ℂ)
  have hf_supp : HasCompactSupport f := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf_cd : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp b.contDiff
  refine ⟨hf_supp.toSchwartzMap hf_cd, ?_, ?_⟩
  · intro x hx
    rw [Function.mem_support] at hx
    change f x ≠ 0 at hx
    have hbx : x ∈ Function.support (b : EuclideanSpace ℝ (Fin 2) → ℝ) :=
      Function.mem_support.mpr fun h0 ↦ hx (by simp [f, h0])
    rw [b.support_eq, Metric.mem_ball, dist_eq_norm] at hbx
    have hcoord : |x 1 - xi 1| ≤ ‖x - xi‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - xi) 1
    rw [mem_lowerHalfPlane_iff]; linarith [(abs_lt.mp (hcoord.trans_lt hbx)).2]
  · change f xi ≠ 0
    have hmem : xi ∈ Metric.closedBall xi b.rIn := by
      simp [b, dist_self, le_of_lt (by linarith : 0 < (-xi 1) / 2)]
    simp [f, b.one_of_mem_closedBall hmem]

end

end SmoothnessAndPDE

end Papers.arxiv_2511_13354
