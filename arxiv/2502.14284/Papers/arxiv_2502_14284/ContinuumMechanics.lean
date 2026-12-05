module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward M. Terrell, Boyce E. Griffith, "An
   efficient and accurate semi-implicit time integration scheme for dynamics in nearly- and
   fully-incompressible hyperelastic solids", arXiv:2502.14284 (v1),
   https://arxiv.org/abs/2502.14284v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Continuum Mechanics and Hyperelastic Constitutive Laws (Section 2)

Formalizes the finite-deformation continuum mechanics kinematics, isochoric/volumetric
decomposition, modified Neo-Hookean deviatoric strain energy, quadratic and Liu volumetric
strain energies, first Piola-Kirchhoff (PK1) stress tensor, elastic moduli, wave speeds, and
Lagrangian conservation of linear momentum from Section 2
of Terrell and Griffith (`arXiv:2502.14284v1`).
-/

public section

namespace Papers.arxiv_2502_14284

open Matrix Filter Topology

/-! ### 1. Finite-Deformation Kinematics -/

/-- Deformation gradient tensor `F = I + ∇₀ U` for displacement gradient `gradU`. -/
def deformationGradient {d : ℕ} (gradU : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  1 + gradU

@[simp]
lemma deformationGradient_zero {d : ℕ} :
    deformationGradient (0 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  simp [deformationGradient]

/-- Jacobian of deformation `J = det F`. -/
def jacobian {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  F.det

@[simp]
lemma jacobian_one {d : ℕ} : jacobian (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  simp [jacobian]

/-- Isochoric deformation gradient `F̄ = J^(-1/3) F` in 3D continuum mechanics. -/
noncomputable def isochoricDefGrad {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (jacobian F) ^ (-(1 : ℝ) / 3) • F

/-- Cofactor tensor `H = (adj F)ᵀ`, satisfying `H = J F⁻ᵀ` whenever `F` is invertible. -/
def cofactorTensor {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  F.adjugateᵀ

@[simp]
lemma cofactorTensor_one {d : ℕ} :
    cofactorTensor (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  simp [cofactorTensor]

/-- Algebraic Nanson / Piola cofactor identity `H * Fᵀ = (det F) • I`. -/
theorem cofactorTensor_mul_transpose {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) :
    cofactorTensor F * Fᵀ = jacobian F • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [cofactorTensor, ← transpose_mul, Matrix.mul_adjugate, transpose_smul, transpose_one,
    jacobian]

/-- Right cofactor identity `Fᵀ * H = (det F) • I`. -/
theorem transpose_mul_cofactorTensor {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) :
    Fᵀ * cofactorTensor F = jacobian F • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [cofactorTensor, ← transpose_mul, Matrix.adjugate_mul, transpose_smul, transpose_one,
    jacobian]

/-- For invertible `F`, the cofactor tensor equals `J F⁻ᵀ`. -/
theorem cofactorTensor_eq_det_smul_inv_transpose {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (hF : IsUnit F.det) :
    cofactorTensor F = jacobian F • F⁻¹ᵀ := by
  have hinv : F⁻¹ * F = 1 := Matrix.nonsing_inv_mul F hF
  have hinvT : Fᵀ * F⁻¹ᵀ = 1 := by
    rw [← transpose_mul, hinv, transpose_one]
  calc
    cofactorTensor F = 1 * cofactorTensor F := by rw [Matrix.one_mul]
    _ = (F⁻¹ᵀ * Fᵀ) * cofactorTensor F := by
      have h1 : F⁻¹ᵀ * Fᵀ = 1 := by rw [← transpose_mul, Matrix.mul_nonsing_inv F hF, transpose_one]
      rw [h1]
    _ = F⁻¹ᵀ * (Fᵀ * cofactorTensor F) := by rw [Matrix.mul_assoc]
    _ = F⁻¹ᵀ * (jacobian F • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rw [transpose_mul_cofactorTensor]
    _ = jacobian F • (F⁻¹ᵀ * 1) := by rw [Matrix.mul_smul]
    _ = jacobian F • F⁻¹ᵀ := by rw [Matrix.mul_one]

/-- Determinant of the cofactor tensor: `det H = (det F)^(d - 1)`. -/
theorem det_cofactorTensor {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) :
    (cofactorTensor F).det = (jacobian F) ^ (d - 1) := by
  rw [cofactorTensor, det_transpose, det_adjugate, Fintype.card_fin, jacobian]

/-- In 3D with `J > 0`, the isochoric deformation gradient `F̄ = J^(-1/3) F` is unimodular. -/
theorem det_isochoricDefGrad_three (F : Matrix (Fin 3) (Fin 3) ℝ) (hJ : 0 < jacobian F) :
    (isochoricDefGrad F).det = 1 := by
  rw [isochoricDefGrad, det_smul, Fintype.card_fin]
  change ((jacobian F) ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) * jacobian F = 1
  rw [← Real.rpow_natCast ((jacobian F) ^ (-(1 : ℝ) / 3)) 3, ← Real.rpow_mul hJ.le]
  norm_num
  rw [Real.rpow_neg_one, inv_mul_cancel₀ hJ.ne']

/-! ### 2. Frobenius Contraction and Hyperelastic Strain Energies (`\ref{PK1}`–`\ref{Moduli}`) -/

/-- Frobenius double contraction `A : B = ∑_{i,j} A_{ij} B_{ij}`. -/
def frobeniusInner {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, A i j * B i j

lemma frobeniusInner_comm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A B = frobeniusInner B A := by
  simp only [frobeniusInner, mul_comm]

lemma frobeniusInner_self_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frobeniusInner A A := by
  unfold frobeniusInner
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)

lemma frobeniusInner_eq_trace_transpose_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A B = (Aᵀ * B).trace := by
  simp only [frobeniusInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]

lemma frobeniusInner_smul_left {d : ℕ} (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner (c • A) B = c * frobeniusInner A B := by
  simp only [frobeniusInner, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma frobeniusInner_smul_right {d : ℕ} (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A (c • B) = c * frobeniusInner A B := by
  rw [frobeniusInner_comm, frobeniusInner_smul_left, frobeniusInner_comm]

lemma frobeniusInner_add_left {d : ℕ} (A₁ A₂ B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner (A₁ + A₂) B = frobeniusInner A₁ B + frobeniusInner A₂ B := by
  simp only [frobeniusInner, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma frobeniusInner_sub_left {d : ℕ} (A₁ A₂ B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner (A₁ - A₂) B = frobeniusInner A₁ B - frobeniusInner A₂ B := by
  simp only [frobeniusInner, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma frobeniusInner_inv_transpose_self {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (hF : IsUnit F.det) :
    frobeniusInner F⁻¹ᵀ F = (d : ℝ) := by
  rw [frobeniusInner_eq_trace_transpose_mul, transpose_transpose,
    Matrix.nonsing_inv_mul F hF, Matrix.trace_one, Fintype.card_fin]

/-- Modified Neo-Hookean deviatoric strain energy density (Eq. 143):
`W^{dev}(F̄) = (μ / 2) (F̄ : F̄ - 3)`. -/
noncomputable def neoHookeanDevEnergy (μ : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (μ / 2) * (frobeniusInner (isochoricDefGrad F) (isochoricDefGrad F) - 3)

/-- Equivalent expanded expression `W^{dev}(F) = (μ / 2) (J^(-2/3) (F : F) - 3)` for `J > 0`. -/
theorem neoHookeanDevEnergy_eq_expanded (μ : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ)
    (hJ : 0 < jacobian F) :
    neoHookeanDevEnergy μ F =
      (μ / 2) * ((jacobian F) ^ (-(2 : ℝ) / 3) * frobeniusInner F F - 3) := by
  unfold neoHookeanDevEnergy isochoricDefGrad
  rw [frobeniusInner_smul_left, frobeniusInner_smul_right, ← mul_assoc,
    ← Real.rpow_add hJ]
  norm_num

@[simp]
theorem neoHookeanDevEnergy_one (μ : ℝ) :
    neoHookeanDevEnergy μ 1 = 0 := by
  have hJ : 0 < jacobian (1 : Matrix (Fin 3) (Fin 3) ℝ) := by simp
  rw [neoHookeanDevEnergy_eq_expanded μ 1 hJ]
  have h1 : frobeniusInner (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 = 3 := by
    rw [frobeniusInner_eq_trace_transpose_mul, transpose_one, Matrix.one_mul,
      Matrix.trace_one, Fintype.card_fin]
    norm_num
  simp [h1]

/-- Deviatoric first Piola-Kirchhoff stress tensor (Eq. 173):
`P^{dev}(F) = μ J^(-2/3) (F - (1/3)(F : F) F⁻ᵀ)`. -/
noncomputable def neoHookeanDevPK1 (μ : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (μ * (jacobian F) ^ (-(2 : ℝ) / 3)) •
    (F - ((1 / 3 : ℝ) * frobeniusInner F F) • F⁻¹ᵀ)

/-- Isochoric deviatoric orthogonality: `P^{dev}(F) : F = 0` for invertible `F` in 3D. -/
theorem neoHookeanDevPK1_frobenius_self (μ : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ)
    (hF : IsUnit F.det) :
    frobeniusInner (neoHookeanDevPK1 μ F) F = 0 := by
  unfold neoHookeanDevPK1
  rw [frobeniusInner_smul_left, frobeniusInner_sub_left, frobeniusInner_smul_left,
    frobeniusInner_inv_transpose_self F hF]
  simp only [Nat.cast_ofNat]
  ring

/-- Quadratic volumetric strain energy `W^{vol,q}(J; κ) = (κ / 2)(J - 1)^2` (Eq. 148). -/
noncomputable def quadVolEnergy (κ J : ℝ) : ℝ :=
  (κ / 2) * (J - 1) ^ 2

@[simp]
lemma quadVolEnergy_apply (κ J : ℝ) : quadVolEnergy κ J = (κ / 2) * (J - 1) ^ 2 := by
  unfold quadVolEnergy; rfl

/-- First derivative `W^{vol,q}_J(J; κ) = κ (J - 1)`. -/
def quadVolEnergyDeriv (κ J : ℝ) : ℝ :=
  κ * (J - 1)

@[simp]
lemma quadVolEnergyDeriv_apply (κ J : ℝ) : quadVolEnergyDeriv κ J = κ * (J - 1) := by
  unfold quadVolEnergyDeriv; rfl

/-- Second derivative `W^{vol,q}_{JJ}(J; κ) = κ`. -/
def quadVolEnergySecondDeriv (κ _J : ℝ) : ℝ :=
  κ

@[simp]
lemma quadVolEnergySecondDeriv_apply (κ J : ℝ) : quadVolEnergySecondDeriv κ J = κ := by
  unfold quadVolEnergySecondDeriv; rfl

theorem hasDerivAt_quadVolEnergy (κ J : ℝ) :
    HasDerivAt (quadVolEnergy κ) (quadVolEnergyDeriv κ J) J := by
  unfold quadVolEnergy quadVolEnergyDeriv
  have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 J := (hasDerivAt_id J).sub_const 1
  have h2 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2) (2 * (J - 1) ^ 1 * 1) J := h1.pow 2
  convert h2.const_mul (κ / 2) using 1
  ring

theorem hasDerivAt_quadVolEnergyDeriv (κ J : ℝ) :
    HasDerivAt (quadVolEnergyDeriv κ) (quadVolEnergySecondDeriv κ J) J := by
  unfold quadVolEnergyDeriv quadVolEnergySecondDeriv
  have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 J := (hasDerivAt_id J).sub_const 1
  convert h1.const_mul κ using 1
  ring

theorem quadVolEnergy_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (J : ℝ) :
    0 ≤ quadVolEnergy κ J := by
  unfold quadVolEnergy
  positivity

/-- Liu volumetric strain energy `W^{vol,L}(J; κ) = κ (J ln J - J + 1)` (Eq. 148). -/
noncomputable def liuVolEnergy (κ J : ℝ) : ℝ :=
  κ * (J * Real.log J - J + 1)

/-- First derivative `W^{vol,L}_J(J; κ) = κ ln J` for `J > 0`. -/
noncomputable def liuVolEnergyDeriv (κ J : ℝ) : ℝ :=
  κ * Real.log J

@[simp]
lemma liuVolEnergyDeriv_apply (κ J : ℝ) : liuVolEnergyDeriv κ J = κ * Real.log J := by
  unfold liuVolEnergyDeriv; rfl

/-- Second derivative `W^{vol,L}_{JJ}(J; κ) = κ / J` for `J > 0` (line 150). -/
noncomputable def liuVolEnergySecondDeriv (κ J : ℝ) : ℝ :=
  κ / J

@[simp]
lemma liuVolEnergySecondDeriv_apply (κ J : ℝ) : liuVolEnergySecondDeriv κ J = κ / J := by
  unfold liuVolEnergySecondDeriv; rfl

theorem hasDerivAt_liuVolEnergy (κ : ℝ) {J : ℝ} (hJ : J ≠ 0) :
    HasDerivAt (liuVolEnergy κ) (liuVolEnergyDeriv κ J) J := by
  unfold liuVolEnergy liuVolEnergyDeriv
  have hlog : HasDerivAt Real.log J⁻¹ J := Real.hasDerivAt_log hJ
  have hmul : HasDerivAt (fun x => x * Real.log x) (1 * Real.log J + J * J⁻¹) J :=
    (hasDerivAt_id J).mul hlog
  have hsub : HasDerivAt (fun x => x * Real.log x - x + 1)
      ((1 * Real.log J + J * J⁻¹) - 1) J :=
    (hmul.sub (hasDerivAt_id J)).add_const 1
  convert hsub.const_mul κ using 1
  rw [mul_inv_cancel₀ hJ]
  ring

theorem hasDerivAt_liuVolEnergyDeriv (κ : ℝ) {J : ℝ} (hJ : J ≠ 0) :
    HasDerivAt (liuVolEnergyDeriv κ) (liuVolEnergySecondDeriv κ J) J := by
  unfold liuVolEnergyDeriv liuVolEnergySecondDeriv
  convert (Real.hasDerivAt_log hJ).const_mul κ using 1
  rw [div_eq_mul_inv]

/-- Nonnegativity of Liu's volumetric energy `W^{vol,L}(J; κ) ≥ 0` for `κ ≥ 0` and `J > 0`. -/
theorem liuVolEnergy_nonneg {κ J : ℝ} (hκ : 0 ≤ κ) (hJ : 0 < J) :
    0 ≤ liuVolEnergy κ J := by
  unfold liuVolEnergy
  have hlog : 1 - J⁻¹ ≤ Real.log J := Real.one_sub_inv_le_log_of_pos hJ
  have hmul : J * (1 - J⁻¹) ≤ J * Real.log J := mul_le_mul_of_nonneg_left hlog hJ.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ hJ.ne'] at hmul
  exact mul_nonneg hκ (by linarith)

/-- Instantaneous bulk modulus `κ̃ = J W^{vol}_{JJ}` (corrected from the `κ J W^{vol}_{JJ}` typo
on line 181; cf. line 150 and Table 1). -/
def instantaneousBulkModulus (WJJ J : ℝ) : ℝ :=
  J * WJJ

@[simp]
lemma instantaneousBulkModulus_apply (WJJ J : ℝ) :
    instantaneousBulkModulus WJJ J = J * WJJ := by
  unfold instantaneousBulkModulus; rfl

/-- Liu's volumetric strain energy yields a constant instantaneous bulk modulus `κ̃ = κ`. -/
theorem instantaneousBulkModulus_liu (κ : ℝ) {J : ℝ} (hJ : J ≠ 0) :
    instantaneousBulkModulus (liuVolEnergySecondDeriv κ J) J = κ := by
  unfold instantaneousBulkModulus liuVolEnergySecondDeriv
  exact mul_div_cancel₀ κ hJ

/-- First Piola-Kirchhoff (PK1) stress tensor `P = P^{dev} + W^{vol}_J H` (Eq. `PK1`). -/
def pk1Stress {d : ℕ} (Pdev : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (WJ : ℝ → ℝ) (F : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Pdev F + WJ (jacobian F) • cofactorTensor F

/-- Mixed pressure-assisted PK1 stress `P(F, p) = P^{dev}(F) + p H(F)` (Eq. `CoLMsystem`). -/
def mixedPK1Stress {d : ℕ} (Pdev : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (F : Matrix (Fin d) (Fin d) ℝ) (p : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Pdev F + p • cofactorTensor F

theorem pk1Stress_eq_mixedPK1Stress {d : ℕ}
    (Pdev : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (WJ : ℝ → ℝ) (F : Matrix (Fin d) (Fin d) ℝ) :
    pk1Stress Pdev WJ F = mixedPK1Stress Pdev F (WJ (jacobian F)) := by
  unfold pk1Stress mixedPK1Stress
  rfl

/-! ### 3. Elastic Moduli and Wave Speeds (Eqs. `Moduli`, `eqn:bulk_wave_speed`) -/

/-- Shear modulus `μ = E / (2(1 + ν))` (corrected from `2(1 + μ)` in Eq. `Moduli`). -/
noncomputable def shearModulus (E ν : ℝ) : ℝ :=
  E / (2 * (1 + ν))

@[simp]
lemma shearModulus_apply (E ν : ℝ) : shearModulus E ν = E / (2 * (1 + ν)) := by
  unfold shearModulus; rfl

/-- Bulk modulus `κ = E / (3(1 - 2ν))` (Eq. `Moduli`). -/
noncomputable def bulkModulus (E ν : ℝ) : ℝ :=
  E / (3 * (1 - 2 * ν))

@[simp]
lemma bulkModulus_apply (E ν : ℝ) : bulkModulus E ν = E / (3 * (1 - 2 * ν)) := by
  unfold bulkModulus; rfl

/-- In the incompressible limit `ν → (1/2)⁻` with `E > 0`, `κ(E, ν) → +∞`. -/
theorem tendsto_bulkModulus_incompressible {E : ℝ} (hE : 0 < E) :
    Tendsto (bulkModulus E) (𝓝[<] (1 / 2 : ℝ)) atTop := by
  unfold bulkModulus
  have hden : Tendsto (fun ν : ℝ => 3 * (1 - 2 * ν)) (𝓝[<] (1 / 2 : ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun ν : ℝ => 3 * (1 - 2 * ν)) := by fun_prop
      have h0 : 3 * (1 - 2 * (1 / 2 : ℝ)) = 0 := by ring
      rw [← h0]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ν hν
      change ν < 1 / 2 at hν
      change 0 < 3 * (1 - 2 * ν)
      linarith
  exact Tendsto.const_mul_atTop hE (tendsto_inv_nhdsGT_zero.comp hden)

/-- Shear wave speed `c_μ = √(μ / ρ₀)` (line 177). -/
noncomputable def shearWaveSpeed (μ ρ₀ : ℝ) : ℝ :=
  Real.sqrt (μ / ρ₀)

@[simp]
lemma shearWaveSpeed_apply (μ ρ₀ : ℝ) : shearWaveSpeed μ ρ₀ = Real.sqrt (μ / ρ₀) := by
  unfold shearWaveSpeed; rfl

/-- Bulk wave speed `c_κ = √((κ̃ + (4/3)μ) / ρ₀)` (Eq. `eqn:bulk_wave_speed`). -/
noncomputable def bulkWaveSpeed (κTilde μ ρ₀ : ℝ) : ℝ :=
  Real.sqrt ((κTilde + (4 / 3 : ℝ) * μ) / ρ₀)

/-- Bulk waves travel strictly faster than shear waves whenever `κ̃ > 0`, `μ > 0`, `ρ₀ > 0`. -/
theorem shearWaveSpeed_lt_bulkWaveSpeed {κTilde μ ρ₀ : ℝ}
    (hκ : 0 < κTilde) (hμ : 0 < μ) (hρ : 0 < ρ₀) :
    shearWaveSpeed μ ρ₀ < bulkWaveSpeed κTilde μ ρ₀ := by
  unfold shearWaveSpeed bulkWaveSpeed
  apply Real.sqrt_lt_sqrt (div_nonneg hμ.le hρ.le)
  exact div_lt_div_of_pos_right (by linarith) hρ

/-! ### 4. Strong and Mixed Conservation of Linear Momentum -/

/-- Strong-form Lagrangian conservation of linear momentum (Eqs. `CoLM`, `fullCOLM`):
`ρ₀ ∂_t V = div₀(P^{dev}(U) + W^{vol}_J(J(U)) H(U)) + ρ₀ B`. -/
def StrongMomentumResidual {VSpace SSpace : Type*}
    [AddCommGroup VSpace] [Module ℝ VSpace]
    [AddCommGroup SSpace] [Module ℝ SSpace]
    (ρ₀ : ℝ) (div₀ : SSpace → VSpace)
    (Pdev : VSpace → SSpace) (WJ : ℝ → ℝ) (J : VSpace → ℝ) (H : VSpace → SSpace)
    (U Vdot B : VSpace) : VSpace :=
  ρ₀ • Vdot - (div₀ (Pdev U + WJ (J U) • H U) + ρ₀ • B)

/-- Mixed velocity-displacement-pressure Lagrangian conservation of linear momentum
(Eqs. `CoLMsystem`, `eqn:pressure`) after scaling the pressure equation by `1 / κ`. -/
structure MixedMomentumFormulation {VSpace SSpace PSpace : Type*}
    [AddCommGroup VSpace] [Module ℝ VSpace]
    [AddCommGroup SSpace] [Module ℝ SSpace]
    [AddCommGroup PSpace] [Module ℝ PSpace] where
  /-- Reference mass density `ρ₀`. -/
  ρ₀ : ℝ
  /-- Bulk modulus `κ`. -/
  κ : ℝ
  /-- Discrete or continuous reference divergence operator `∇₀ · (·)`. -/
  div₀ : SSpace → VSpace
  /-- Deviatoric PK1 stress map `U ↦ P^{dev}(U)`. -/
  Pdev : VSpace → SSpace
  /-- Cofactor-pressure coupling `(U, p) ↦ p H(U)`. -/
  cofactorPressure : VSpace → PSpace → SSpace
  /-- Volumetric pressure constitutive evaluation `U ↦ W^{vol}_J(J(U))`. -/
  volPressure : VSpace → PSpace

/-- Equivalence of strong and mixed momentum equations when `κ ≠ 0` and
`cofactorPressure U (volPressure U) = WJ (J U) • H U`. -/
theorem strong_iff_mixed_momentum {VSpace SSpace PSpace : Type*}
    [AddCommGroup VSpace] [Module ℝ VSpace]
    [AddCommGroup SSpace] [Module ℝ SSpace]
    [AddCommGroup PSpace] [Module ℝ PSpace]
    (sys : MixedMomentumFormulation (VSpace := VSpace) (SSpace := SSpace) (PSpace := PSpace))
    (hκ : sys.κ ≠ 0)
    (WJ : ℝ → ℝ) (J : VSpace → ℝ) (H : VSpace → SSpace)
    (hcouple : ∀ U, sys.cofactorPressure U (sys.volPressure U) = WJ (J U) • H U)
    (U Vdot B : VSpace) :
    StrongMomentumResidual sys.ρ₀ sys.div₀ sys.Pdev WJ J H U Vdot B = 0 ↔
      ∃ p : PSpace,
        sys.ρ₀ • Vdot = sys.div₀ (sys.Pdev U + sys.cofactorPressure U p) + sys.ρ₀ • B ∧
        sys.κ⁻¹ • p = sys.κ⁻¹ • sys.volPressure U := by
  constructor
  · intro hstrong
    refine ⟨sys.volPressure U, ?_, rfl⟩
    rw [hcouple]
    unfold StrongMomentumResidual at hstrong
    exact sub_eq_zero.mp hstrong
  · rintro ⟨p, hmom, hpress⟩
    have hp : p = sys.volPressure U := by
      have := congrArg (fun z : PSpace => sys.κ • z) hpress
      simpa [smul_smul, mul_inv_cancel₀ hκ] using this
    subst hp
    rw [hcouple] at hmom
    unfold StrongMomentumResidual
    exact sub_eq_zero.mpr hmom

end Papers.arxiv_2502_14284
