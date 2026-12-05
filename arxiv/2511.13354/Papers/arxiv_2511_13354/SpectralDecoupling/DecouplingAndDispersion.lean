module

public import Papers.arxiv_2511_13354.SpectralDecoupling.RotationAndLimits

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Operator Decoupling, Quasicrystal Wave Dispersion, and Material Witnesses

Matrix Helmholtz operator decoupling equivalence (`\eqref{eq8}`–`\eqref{eq9}`), mode wave numbers
`k_i = √(ρ / a_i) ω` and wave speeds `c_i = √(a_i / ρ)` (Section 3.1 and Section 4.1), fast/slow
mode ordering `c₂ < c₁` and `k₁ < k₂`, and concrete `(4, 1, 3)` witnesses for Tsviatko V. Rangelov,
George D. Manolis, and Petia S. Dineva, *"Half-plane Green\`s function for anti-plane elastic 1D
hexagonal QCs"* (`arXiv:2511.13354`, CC0 1.0).
-/

public section

namespace Papers.arxiv_2511_13354

open Matrix
open scoped ContDiff Topology

/-! ### Operator Decoupling Equivalence -/

section OperatorDecoupling

/-- Decoupled `2 × 2` matrix Helmholtz operator
`[A Δ + Γ] H(x) = diag_ℂ(a₁, a₂) * (entrywise Δ H(x)) + Γ * H(x)`. -/
noncomputable def qcDecoupledHelmholtzOp (a1 a2 rho omega : ℝ)
    (H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  qcDiagMatrixC a1 a2 *
      (Matrix.of fun i j ↦ Elasticity.planarScalarLaplacian (fun y ↦ H y i j) x) +
    qcFrequencyMatrixC rho omega * H x

/-- Definitional unfolding of `qcDecoupledHelmholtzOp`. -/
lemma qcDecoupledHelmholtzOp_def (a1 a2 rho omega : ℝ)
    (H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    qcDecoupledHelmholtzOp a1 a2 rho omega H x =
      qcDiagMatrixC a1 a2 *
          (Matrix.of fun i j ↦ Elasticity.planarScalarLaplacian (fun y ↦ H y i j) x) +
        qcFrequencyMatrixC rho omega * H x := by rfl

/-- Entrywise evaluation of `qcDecoupledHelmholtzOp`. -/
@[simp, grind =] lemma qcDecoupledHelmholtzOp_apply (a1 a2 rho omega : ℝ)
    (H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    qcDecoupledHelmholtzOp a1 a2 rho omega H x i j =
      (if i = 0 then (a1 : ℂ) else (a2 : ℂ)) *
          Elasticity.planarScalarLaplacian (fun y ↦ H y i j) x +
        ((rho * omega ^ 2 : ℝ) : ℂ) * H x i j := by
  rw [qcDecoupledHelmholtzOp_def, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- The decoupled Helmholtz operator vanishes on the zero matrix field. -/
@[simp, grind =] lemma qcDecoupledHelmholtzOp_zero (a1 a2 rho omega : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    qcDecoupledHelmholtzOp a1 a2 rho omega
      (0 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) x = 0 := by
  have hp0 : Elasticity.planarPartial 0 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℂ)) = 0 :=
    funext fun _ ↦ Elasticity.planarPartial_const 0 0 _
  have hp1 : Elasticity.planarPartial 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℂ)) = 0 :=
    funext fun _ ↦ Elasticity.planarPartial_const 1 0 _
  ext i j
  simp [Elasticity.planarScalarLaplacian_def, hp0, hp1]

/-- Entrywise characterization of `qcDecoupledHelmholtzOp a1 a2 rho omega H x = 0` as four scalar
Helmholtz equations. -/
theorem qcDecoupledHelmholtzOp_eq_zero_iff (a1 a2 rho omega : ℝ)
    (H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    qcDecoupledHelmholtzOp a1 a2 rho omega H x = 0 ↔
      ∀ i j : Fin 2,
        (if i = 0 then (a1 : ℂ) else (a2 : ℂ)) *
            Elasticity.planarScalarLaplacian (fun y ↦ H y i j) x +
          ((rho * omega ^ 2 : ℝ) : ℂ) * H x i j = 0 := by
  constructor
  · intro hz i j
    simpa [qcDecoupledHelmholtzOp_apply] using congr_fun (congr_fun hz i) j
  · intro hij
    ext i j
    simpa [qcDecoupledHelmholtzOp_apply] using hij i j

private lemma matrix_map_ofReal_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma matrix_map_ofReal_transpose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (A.map Complex.ofReal)ᵀ = Aᵀ.map Complex.ofReal := by rfl

private lemma planarScalarLaplacian_const_mul_add {a b : ℂ}
    {f g : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Elasticity.planarScalarLaplacian (fun y ↦ a * f y + b * g y) x =
      a * Elasticity.planarScalarLaplacian f x + b * Elasticity.planarScalarLaplacian g x := by
  have hf_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hg_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hpart : ∀ l : Fin 2,
      Elasticity.planarPartial l (fun z ↦ a * f z + b * g z) =ᶠ[𝓝 x]
        fun z ↦ a * Elasticity.planarPartial l f z + b * Elasticity.planarPartial l g z := by
    intro l
    filter_upwards [hf_nhds, hg_nhds] with y hyf hyg
    rw [Elasticity.planarPartial_add l (hyf.const_mul a) (hyg.const_mul b),
      Elasticity.planarPartial_const_mul, Elasticity.planarPartial_const_mul]
  have hsecond : ∀ l : Fin 2,
      Elasticity.planarPartial l (Elasticity.planarPartial l (fun z ↦ a * f z + b * g z)) x =
        a * Elasticity.planarPartial l (Elasticity.planarPartial l f) x +
          b * Elasticity.planarPartial l (Elasticity.planarPartial l g) x := by
    intro l
    rw [Elasticity.planarPartial_congr_nhds l (hpart l),
      Elasticity.planarPartial_add l ((hf.differentiableAt_planarPartial l).const_mul a)
        ((hg.differentiableAt_planarPartial l).const_mul b),
      Elasticity.planarPartial_const_mul, Elasticity.planarPartial_const_mul]
  rw [Elasticity.planarScalarLaplacian_def, hsecond 0, hsecond 1,
    Elasticity.planarScalarLaplacian_def, Elasticity.planarScalarLaplacian_def]
  ring

private lemma planarScalarLaplacian_matrix_mul (M : Matrix (Fin 2) (Fin 2) ℂ)
    {H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hH : ∀ i j : Fin 2, ContDiffAt ℝ 2 (fun y ↦ H y i j) x) :
    (Matrix.of fun i j ↦ Elasticity.planarScalarLaplacian (fun y ↦ (M * H y) i j) x) =
      M * (Matrix.of fun i j ↦ Elasticity.planarScalarLaplacian (fun y ↦ H y i j) x) := by
  ext i j
  have hfun : (fun y ↦ (M * H y) i j) =
      fun y ↦ M i 0 * H y 0 j + M i 1 * H y 1 j := by
    ext y
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [Matrix.of_apply, hfun, planarScalarLaplacian_const_mul_add (hH 0 j) (hH 1 j),
    Matrix.mul_apply, Fin.sum_univ_two]
  simp

/-- Intertwining identity: applying `qcMatrixHelmholtzOp` to `y ↦ Q_ℂ(ψ) * H y` pulls
`Q_ℂ(ψ)` through the entrywise planar Laplacian. -/
theorem qcMatrixHelmholtzOp_mul_qcRotationMatrixC (c44 R3 K2 rho omega psi : ℝ)
    {H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hH : ∀ i j : Fin 2, ContDiffAt ℝ 2 (fun y ↦ H y i j) x) :
    qcMatrixHelmholtzOp c44 R3 K2 rho omega (fun y ↦ qcRotationMatrixC psi * H y) x =
      (qcConstitutiveMatrixC c44 R3 K2 * qcRotationMatrixC psi) *
          (Matrix.of fun i j ↦ Elasticity.planarScalarLaplacian (fun y ↦ H y i j) x) +
        (qcFrequencyMatrixC rho omega * qcRotationMatrixC psi) * H x := by
  rw [qcMatrixHelmholtzOp_def, planarScalarLaplacian_matrix_mul (qcRotationMatrixC psi) hH,
    Matrix.mul_assoc, Matrix.mul_assoc]

/-- Left-multiplication by `Q_ℂ(ψ)ᵀ` decouples `[C Δ + Γ](Q_ℂ(ψ) H)` into
`qcDecoupledHelmholtzOp`. -/
theorem qcRotationMatrixC_transpose_mul_qcMatrixHelmholtzOp (c44 R3 K2 rho omega psi a1 a2 : ℝ)
    (hdiag : (qcRotationMatrix psi)ᵀ * qcConstitutiveMatrix c44 R3 K2 * qcRotationMatrix psi =
      qcDiagMatrix a1 a2)
    {H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hH : ∀ i j : Fin 2, ContDiffAt ℝ 2 (fun y ↦ H y i j) x) :
    (qcRotationMatrixC psi)ᵀ *
        qcMatrixHelmholtzOp c44 R3 K2 rho omega (fun y ↦ qcRotationMatrixC psi * H y) x =
      qcDecoupledHelmholtzOp a1 a2 rho omega H x := by
  have hdiagC :
      (qcRotationMatrixC psi)ᵀ * qcConstitutiveMatrixC c44 R3 K2 * qcRotationMatrixC psi =
        qcDiagMatrixC a1 a2 := by
    rw [qcRotationMatrixC_def, qcConstitutiveMatrixC_def, qcDiagMatrixC_def,
      matrix_map_ofReal_transpose, matrix_map_ofReal_mul, matrix_map_ofReal_mul, hdiag]
  rw [qcMatrixHelmholtzOp_mul_qcRotationMatrixC c44 R3 K2 rho omega psi hH, Matrix.mul_add,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hdiagC, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    qcRotationMatrixC_transpose_mul_qcFrequencyMatrixC_mul, qcDecoupledHelmholtzOp_def]

/-- General source decoupling equivalence for any `S : Matrix (Fin 2) (Fin 2) ℂ`:
`[C Δ + Γ](Q_ℂ(ψ) H)(x) = S ↔ [A Δ + Γ] H(x) = Q_ℂ(ψ)ᵀ * S`. -/
theorem qcMatrixHelmholtzOp_mul_qcRotationMatrixC_eq_iff (c44 R3 K2 rho omega psi a1 a2 : ℝ)
    (hdiag : (qcRotationMatrix psi)ᵀ * qcConstitutiveMatrix c44 R3 K2 * qcRotationMatrix psi =
      qcDiagMatrix a1 a2)
    {H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hH : ∀ i j : Fin 2, ContDiffAt ℝ 2 (fun y ↦ H y i j) x)
    (S : Matrix (Fin 2) (Fin 2) ℂ) :
    qcMatrixHelmholtzOp c44 R3 K2 rho omega (fun y ↦ qcRotationMatrixC psi * H y) x = S ↔
      qcDecoupledHelmholtzOp a1 a2 rho omega H x = (qcRotationMatrixC psi)ᵀ * S := by
  have hdec := qcRotationMatrixC_transpose_mul_qcMatrixHelmholtzOp c44 R3 K2 rho omega psi a1 a2
    hdiag hH
  constructor
  · intro heq
    rw [← hdec, heq]
  · intro heq
    have hmul : qcRotationMatrixC psi * ((qcRotationMatrixC psi)ᵀ *
        qcMatrixHelmholtzOp c44 R3 K2 rho omega (fun y ↦ qcRotationMatrixC psi * H y) x) =
        qcRotationMatrixC psi * ((qcRotationMatrixC psi)ᵀ * S) := by
      rw [hdec, heq]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, qcRotationMatrixC_mul_transpose,
      Matrix.one_mul, Matrix.one_mul] at hmul
    exact hmul

/-- Negated-source decoupling equivalence:
`[C Δ + Γ](Q_ℂ(ψ) H)(x) = -R ↔ [A Δ + Γ] H(x) = -(Q_ℂ(ψ)ᵀ * R)`. -/
theorem qcMatrixHelmholtzOp_mul_qcRotationMatrixC_eq_neg_iff (c44 R3 K2 rho omega psi a1 a2 : ℝ)
    (hdiag : (qcRotationMatrix psi)ᵀ * qcConstitutiveMatrix c44 R3 K2 * qcRotationMatrix psi =
      qcDiagMatrix a1 a2)
    {H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hH : ∀ i j : Fin 2, ContDiffAt ℝ 2 (fun y ↦ H y i j) x)
    (R : Matrix (Fin 2) (Fin 2) ℂ) :
    qcMatrixHelmholtzOp c44 R3 K2 rho omega (fun y ↦ qcRotationMatrixC psi * H y) x = -R ↔
      qcDecoupledHelmholtzOp a1 a2 rho omega H x = -((qcRotationMatrixC psi)ᵀ * R) := by
  simpa [Matrix.mul_neg] using
    qcMatrixHelmholtzOp_mul_qcRotationMatrixC_eq_iff c44 R3 K2 rho omega psi a1 a2 hdiag hH (-R)

/-- Homogeneous decoupling equivalence:
`[C Δ + Γ](Q_ℂ(ψ) H)(x) = 0 ↔ [A Δ + Γ] H(x) = 0`. -/
theorem qcMatrixHelmholtzOp_mul_qcRotationMatrixC_eq_zero_iff (c44 R3 K2 rho omega psi a1 a2 : ℝ)
    (hdiag : (qcRotationMatrix psi)ᵀ * qcConstitutiveMatrix c44 R3 K2 * qcRotationMatrix psi =
      qcDiagMatrix a1 a2)
    {H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hH : ∀ i j : Fin 2, ContDiffAt ℝ 2 (fun y ↦ H y i j) x) :
    qcMatrixHelmholtzOp c44 R3 K2 rho omega (fun y ↦ qcRotationMatrixC psi * H y) x = 0 ↔
      qcDecoupledHelmholtzOp a1 a2 rho omega H x = 0 := by
  simpa using
    qcMatrixHelmholtzOp_mul_qcRotationMatrixC_eq_iff c44 R3 K2 rho omega psi a1 a2 hdiag hH 0

/-- Under `IsWellPosedQC c44 R3 K2`, the coupled homogeneous matrix Helmholtz system for
`Q_ℂ(ψ) H` is equivalent to the decoupled diagonal system for `H`. -/
theorem IsWellPosedQC.qcMatrixHelmholtzOp_mul_qcRotationMatrixC_eq_zero_iff
    {c44 R3 K2 : ℝ} (h : IsWellPosedQC c44 R3 K2) (rho omega : ℝ)
    {H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hH : ∀ i j : Fin 2, ContDiffAt ℝ 2 (fun y ↦ H y i j) x) :
    qcMatrixHelmholtzOp c44 R3 K2 rho omega
        (fun y ↦ qcRotationMatrixC (qcAngle c44 R3 K2) * H y) x = 0 ↔
      qcDecoupledHelmholtzOp (qcEigenvaluePos c44 R3 K2) (qcEigenvalueNeg c44 R3 K2)
        rho omega H x = 0 :=
  Papers.arxiv_2511_13354.qcMatrixHelmholtzOp_mul_qcRotationMatrixC_eq_zero_iff c44 R3 K2 rho
    omega
    (qcAngle c44 R3 K2) (qcEigenvaluePos c44 R3 K2) (qcEigenvalueNeg c44 R3 K2)
    (qcRotationMatrix_transpose_mul_qcConstitutiveMatrix_mul h) hH

/-- Under `IsWellPosedQC c44 R3 K2`, the coupled inhomogeneous matrix Helmholtz equation
`[C Δ + Γ](Q_ℂ(ψ) H)(x) = -R` is equivalent to `[A Δ + Γ] H(x) = -(Q_ℂ(ψ)ᵀ * R)`. -/
theorem IsWellPosedQC.qcMatrixHelmholtzOp_mul_qcRotationMatrixC_eq_neg_iff
    {c44 R3 K2 : ℝ} (h : IsWellPosedQC c44 R3 K2) (rho omega : ℝ)
    {H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hH : ∀ i j : Fin 2, ContDiffAt ℝ 2 (fun y ↦ H y i j) x)
    (R : Matrix (Fin 2) (Fin 2) ℂ) :
    qcMatrixHelmholtzOp c44 R3 K2 rho omega
        (fun y ↦ qcRotationMatrixC (qcAngle c44 R3 K2) * H y) x = -R ↔
      qcDecoupledHelmholtzOp (qcEigenvaluePos c44 R3 K2) (qcEigenvalueNeg c44 R3 K2)
        rho omega H x = -((qcRotationMatrixC (qcAngle c44 R3 K2))ᵀ * R) :=
  Papers.arxiv_2511_13354.qcMatrixHelmholtzOp_mul_qcRotationMatrixC_eq_neg_iff c44 R3 K2 rho omega
    (qcAngle c44 R3 K2) (qcEigenvaluePos c44 R3 K2) (qcEigenvalueNeg c44 R3 K2)
    (qcRotationMatrix_transpose_mul_qcConstitutiveMatrix_mul h) hH R

end OperatorDecoupling

/-! ### Wave Numbers, Wave Speeds, and Concrete `(4, 1, 3)` Witnesses -/

section WaveDispersion

/-- Shear mode wave number `k = √(ρ / a) * ω` associated with effective modulus `a`, density `ρ`,
and angular frequency `ω`. -/
noncomputable def qcWaveNumber (a rho omega : ℝ) : ℝ :=
  Real.sqrt (rho / a) * omega

/-- Definitional unfolding of `qcWaveNumber`. -/
lemma qcWaveNumber_def (a rho omega : ℝ) :
    qcWaveNumber a rho omega = Real.sqrt (rho / a) * omega := by rfl

/-- Zero angular frequency gives zero wave number. -/
@[simp, grind =] lemma qcWaveNumber_zero_freq (a rho : ℝ) :
    qcWaveNumber a rho 0 = 0 := by
  simp [qcWaveNumber_def]

/-- Zero density gives zero wave number. -/
@[simp, grind =] lemma qcWaveNumber_zero_density (a omega : ℝ) :
    qcWaveNumber a 0 omega = 0 := by
  simp [qcWaveNumber_def]

/-- Shear mode wave speed `c = √(a / ρ)` associated with effective modulus `a` and density `ρ`. -/
noncomputable def qcWaveSpeed (a rho : ℝ) : ℝ :=
  Real.sqrt (a / rho)

/-- Definitional unfolding of `qcWaveSpeed`. -/
lemma qcWaveSpeed_def (a rho : ℝ) :
    qcWaveSpeed a rho = Real.sqrt (a / rho) := by rfl

/-- Zero effective modulus gives zero wave speed. -/
@[simp, grind =] lemma qcWaveSpeed_zero (rho : ℝ) :
    qcWaveSpeed 0 rho = 0 := by
  simp [qcWaveSpeed_def]

/-- Strict positivity `0 < qcWaveNumber a rho omega` for `0 < a`, `0 < rho`, `0 < omega`. -/
theorem qcWaveNumber_pos {a rho omega : ℝ} (ha : 0 < a) (hrho : 0 < rho) (homega : 0 < omega) :
    0 < qcWaveNumber a rho omega := by
  rw [qcWaveNumber_def]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos hrho ha)) homega

/-- Combined radical expression `qcWaveNumber a rho omega = √(ρ * ω^2 / a)` for `0 ≤ ρ`,
`0 < a`, `0 ≤ ω`. -/
theorem qcWaveNumber_eq_sqrt_div {a rho omega : ℝ} (hrho : 0 ≤ rho) (ha : 0 < a)
    (homega : 0 ≤ omega) :
    qcWaveNumber a rho omega = Real.sqrt (rho * omega ^ 2 / a) := by
  rw [qcWaveNumber_def]
  nth_rw 1 [← Real.sqrt_sq homega]
  rw [← Real.sqrt_mul (div_nonneg hrho ha.le)]
  congr 1
  ring

/-- Elastodynamic dispersion identity `a * (qcWaveNumber a rho omega) ^ 2 = ρ * ω^2` for `0 < a`,
`0 ≤ ρ`. -/
theorem mul_qcWaveNumber_sq {a rho : ℝ} (ha : 0 < a) (hrho : 0 ≤ rho) (omega : ℝ) :
    a * qcWaveNumber a rho omega ^ 2 = rho * omega ^ 2 := by
  rw [qcWaveNumber_def, mul_pow, Real.sq_sqrt (div_nonneg hrho ha.le)]
  field_simp [ha.ne']

/-- Strict positivity `0 < qcWaveSpeed a rho` for `0 < a` and `0 < rho`. -/
theorem qcWaveSpeed_pos {a rho : ℝ} (ha : 0 < a) (hrho : 0 < rho) :
    0 < qcWaveSpeed a rho :=
  Real.sqrt_pos.mpr (div_pos ha hrho)

/-- Squared wave speed identity `(qcWaveSpeed a rho) ^ 2 = a / ρ` for `0 ≤ a` and `0 < rho`. -/
theorem qcWaveSpeed_sq {a rho : ℝ} (ha : 0 ≤ a) (hrho : 0 < rho) :
    qcWaveSpeed a rho ^ 2 = a / rho :=
  Real.sq_sqrt (div_nonneg ha hrho.le)

/-- Kinematic relation `k = ω / c` for `0 < a` and `0 < rho`. -/
theorem qcWaveNumber_eq_div_qcWaveSpeed {a rho : ℝ} (ha : 0 < a) (hrho : 0 < rho) (omega : ℝ) :
    qcWaveNumber a rho omega = omega / qcWaveSpeed a rho := by
  rw [qcWaveNumber_def, qcWaveSpeed_def, Real.sqrt_div hrho.le, Real.sqrt_div ha.le,
    div_div_eq_mul_div, mul_div_assoc, mul_comm omega]

/-- Monotonicity of wave speed in effective modulus: `a₂ < a₁ → c(a₂, ρ) < c(a₁, ρ)` when
`0 ≤ a₂` and `0 < ρ`. -/
theorem qcWaveSpeed_lt_of_lt {a1 a2 rho : ℝ} (ha2 : 0 ≤ a2) (hlt : a2 < a1) (hrho : 0 < rho) :
    qcWaveSpeed a2 rho < qcWaveSpeed a1 rho := by
  rw [qcWaveSpeed_def, qcWaveSpeed_def]
  exact Real.sqrt_lt_sqrt (div_nonneg ha2 hrho.le) (div_lt_div_of_pos_right hlt hrho)

/-- Antitonicity of wave number in effective modulus: `a₂ < a₁ → k(a₁, ρ, ω) < k(a₂, ρ, ω)`
when `0 < a₂`, `0 < ρ`, `0 < ω`. -/
theorem qcWaveNumber_lt_of_lt {a1 a2 rho omega : ℝ} (ha2 : 0 < a2) (hlt : a2 < a1)
    (hrho : 0 < rho) (homega : 0 < omega) :
    qcWaveNumber a1 rho omega < qcWaveNumber a2 rho omega := by
  rw [qcWaveNumber_def, qcWaveNumber_def]
  refine mul_lt_mul_of_pos_right ?_ homega
  exact Real.sqrt_lt_sqrt (div_nonneg hrho.le (ha2.trans hlt).le)
    (div_lt_div_of_pos_left hrho ha2 hlt)

/-- Fast vs. slow shear wave speeds `c₂ < c₁` for positive-definite quasicrystals with
`R3 ≠ 0 ∨ c44 ≠ K2`. -/
theorem qcWaveSpeed_neg_lt_pos {c44 R3 K2 rho : ℝ} (hpos : IsPosDefQC c44 R3 K2)
    (hne : R3 ≠ 0 ∨ c44 ≠ K2) (hrho : 0 < rho) :
    qcWaveSpeed (qcEigenvalueNeg c44 R3 K2) rho <
      qcWaveSpeed (qcEigenvaluePos c44 R3 K2) rho :=
  qcWaveSpeed_lt_of_lt (qcEigenvalueNeg_pos hpos).le (qcEigenvalueNeg_lt_qcEigenvaluePos hne) hrho

/-- Fast vs. slow shear wave numbers `k₁ < k₂` for positive-definite quasicrystals with
`R3 ≠ 0 ∨ c44 ≠ K2`. -/
theorem qcWaveNumber_pos_lt_neg {c44 R3 K2 rho omega : ℝ} (hpos : IsPosDefQC c44 R3 K2)
    (hne : R3 ≠ 0 ∨ c44 ≠ K2) (hrho : 0 < rho) (homega : 0 < omega) :
    qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega <
      qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega :=
  qcWaveNumber_lt_of_lt (qcEigenvalueNeg_pos hpos) (qcEigenvalueNeg_lt_qcEigenvaluePos hne)
    hrho homega

end WaveDispersion

/-! ### Concrete `(4, 1, 3)` Material Witnesses -/

section Witnesses

/-- Discriminant at the concrete well-posed witness `(4, 1, 3)` equals `5`. -/
theorem qcDiscriminant_witness : qcDiscriminant 4 1 3 = 5 := by
  rw [qcDiscriminant_def]
  norm_num

/-- Larger eigenvalue at `(4, 1, 3)` equals `(7 + √5) / 2`. -/
theorem qcEigenvaluePos_witness : qcEigenvaluePos 4 1 3 = (7 + Real.sqrt 5) / 2 := by
  rw [qcEigenvaluePos_def, qcDiscriminant_witness]
  norm_num

/-- Smaller eigenvalue at `(4, 1, 3)` equals `(7 - √5) / 2`. -/
theorem qcEigenvalueNeg_witness : qcEigenvalueNeg 4 1 3 = (7 - Real.sqrt 5) / 2 := by
  rw [qcEigenvalueNeg_def, qcDiscriminant_witness]
  norm_num

/-- Mixing angle `ψ` at `(4, 1, 3)` lies in `(0, π / 2)`. -/
theorem qcAngle_witness_mem_Ioo : qcAngle 4 1 3 ∈ Set.Ioo 0 (Real.pi / 2) :=
  isWellPosedQC_witness.qcAngle_mem_Ioo

/-- Concrete diagonalization at `(4, 1, 3)`:
`Q(ψ)ᵀ * C(4, 1, 3) * Q(ψ) = diag((7 + √5) / 2, (7 - √5) / 2)`. -/
theorem qcRotationMatrix_witness_diagonalization :
    (qcRotationMatrix (qcAngle 4 1 3))ᵀ * qcConstitutiveMatrix 4 1 3 *
        qcRotationMatrix (qcAngle 4 1 3) =
      qcDiagMatrix (qcEigenvaluePos 4 1 3) (qcEigenvalueNeg 4 1 3) :=
  qcRotationMatrix_transpose_mul_qcConstitutiveMatrix_mul isWellPosedQC_witness

/-- Concrete fast/slow wave speed hierarchy `c₂ < c₁` at `(4, 1, 3)` and `ρ = 1`. -/
theorem qcWaveSpeed_witness_lt :
    qcWaveSpeed (qcEigenvalueNeg 4 1 3) 1 < qcWaveSpeed (qcEigenvaluePos 4 1 3) 1 :=
  qcWaveSpeed_neg_lt_pos isWellPosedQC_witness.isPosDefQC (Or.inl one_ne_zero) one_pos

/-- Concrete wave number hierarchy `k₁ < k₂` at `(4, 1, 3)`, `ρ = 1`, `ω = 1`. -/
theorem qcWaveNumber_witness_lt :
    qcWaveNumber (qcEigenvaluePos 4 1 3) 1 1 < qcWaveNumber (qcEigenvalueNeg 4 1 3) 1 1 :=
  qcWaveNumber_pos_lt_neg isWellPosedQC_witness.isPosDefQC (Or.inl one_ne_zero) one_pos one_pos

/-- Concrete operator decoupling witness at `(4, 1, 3)` on the constant identity field `H = I₂`. -/
theorem qcDecoupling_witness_const (x : EuclideanSpace ℝ (Fin 2)) :
    (qcRotationMatrixC (qcAngle 4 1 3))ᵀ *
        qcMatrixHelmholtzOp 4 1 3 1 1
          (fun _ ↦ qcRotationMatrixC (qcAngle 4 1 3) * (1 : Matrix (Fin 2) (Fin 2) ℂ)) x =
      qcDecoupledHelmholtzOp (qcEigenvaluePos 4 1 3) (qcEigenvalueNeg 4 1 3) 1 1
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) x :=
  qcRotationMatrixC_transpose_mul_qcMatrixHelmholtzOp 4 1 3 1 1 (qcAngle 4 1 3)
    (qcEigenvaluePos 4 1 3) (qcEigenvalueNeg 4 1 3) qcRotationMatrix_witness_diagonalization
    (fun _ _ ↦ contDiffAt_const)

end Witnesses

end Papers.arxiv_2511_13354
