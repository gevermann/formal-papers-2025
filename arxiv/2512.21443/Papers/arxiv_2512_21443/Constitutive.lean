module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Mallikarjunaiah, "An $hp$-adaptive
   finite element framework for static cracks: The impact of pointwise density variations on
   mode I, mode II, and mixed-mode fracture", arXiv:2512.21443 (v1),
   https://arxiv.org/abs/2512.21443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Tensor Kinematics and Rajagopal Implicit Elastic Constitutive Laws

Formalization of the tensor kinematics, small-gradient linearization, implicit linear-in-stress
constitutive equations, algebraic volumetric reduction, and hyperelastic volumetric stress
potential for density-dependent elastic solids. All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- Frobenius inner product, Frobenius norm, and orthogonal deviatoric/spherical decomposition
  (`frobeniusInner`, `frobeniusNormSq`, `frobeniusNorm`, `deviatoricPart`, `sphericalPart`).
- Finite and linearized kinematic tensors (`displacementVector`, `deformationGradient`,
  `rightCauchyGreen`, `leftCauchyGreen`, `linearizedStrain`, `greenStVenantStrain`,
  `almansiHamelStrain`), symmetry, positive semidefiniteness, positive definiteness under
  invertibility, pull-back identity, and small-gradient density linearization (`det_one_add_fin2`,
  `one_add_mul_one_sub`, `linearizedMassDensity`).
- Rajagopal isotropic tensor polynomial, joint orthogonal invariants, and linearized implicit
  constitutive hierarchy (`isotropicImplicitTensorPoly`, `IsotropicJointInvariants`,
  `linearizedImplicitTensorPoly`, `SatisfiesGeneralLinearizedImplicitLaw`,
  `SatisfiesImplicitLinearStressLaw`), classical linear elasticity specialization (`lameLambda`,
  `lameMu`, `elasticComplianceE1`, `elasticComplianceE2`, `linearElastic_strain_iff_stress`),
  trace inversion (`volumetricStrainOfTraceStress`, `responsePhi1`, `responsePhi2`,
  `repairedResponsePhi2`, `critStress1`, `critStress2`), and the reduced nonlinear constitutive
  law (`constitutiveStress`, `scalarVolumetricStress`, `scalarVolumetricStressDeriv`,
  `criticalVolumetricStrain`, `strainEnergyPotential`, `strainEnergyDensity`).

## Source correspondence
- Tensor kinematics and Cauchy-Green / Green-St. Venant / Almansi-Hamel strain tensors:
  Section 2 (`hp_DDM_draft.tex`, lines 228-242).
- General isotropic implicit constitutive relation, joint invariants, and linearized polynomial
  expansion: Section 2, Eqs. (1)-(2) (`hp_DDM_draft.tex`, lines 245-262).
- Implicit linear-in-stress constitutive subclass and classical Lamé specialization:
  Section 2, Eqs. (3)-(5) (`hp_DDM_draft.tex`, lines 263-273).
- Small-gradient kinematic and mass-balance approximations:
  Section 2, Remark 1 (`hp_DDM_draft.tex`, lines 275-285).
- Trace relation, volumetric strain inversion, auxiliary response functions, critical stress
  thresholds, Figure 1 asymptotes, and reduced hyperelastic stress law:
  Section 2, Eqs. (6)-(13) and Figure 1 (`hp_DDM_draft.tex`, lines 286-331).
- Critical volumetric strain singularity and scalar volumetric stress derivative:
  Section 3, Eq. (14), Remark 2, and Proposition 1 (`hp_DDM_draft.tex`, lines 338-340,
  382-396).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_21443

open Matrix

section TensorKinematics

variable {d : ℕ}

/-- Standard Frobenius inner product `tr(Aᵀ B)` on real `d × d` matrices. -/
def frobeniusInner (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ := Matrix.trace (Aᵀ * B)

theorem frobeniusInner_def (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A B = Matrix.trace (Aᵀ * B) := by unfold frobeniusInner; rfl

theorem frobeniusInner_eq_sum (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A B = ∑ i, ∑ j, A i j * B i j := by
  simp only [frobeniusInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem frobeniusInner_symm (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A B = frobeniusInner B A := by
  rw [frobeniusInner_eq_sum, frobeniusInner_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

@[simp] theorem frobeniusInner_zero_left (B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner 0 B = 0 := by simp [frobeniusInner]

@[simp] theorem frobeniusInner_zero_right (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A 0 = 0 := by simp [frobeniusInner]

theorem frobeniusInner_add_left (A B C : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner (A + B) C = frobeniusInner A C + frobeniusInner B C := by
  simp [frobeniusInner, Matrix.transpose_add, add_mul, Matrix.trace_add]

theorem frobeniusInner_add_right (A B C : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A (B + C) = frobeniusInner A B + frobeniusInner A C := by
  simp [frobeniusInner, mul_add, Matrix.trace_add]

theorem frobeniusInner_sub_left (A B C : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner (A - B) C = frobeniusInner A C - frobeniusInner B C := by
  simp [frobeniusInner, Matrix.transpose_sub, sub_mul, Matrix.trace_sub]

theorem frobeniusInner_sub_right (A B C : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A (B - C) = frobeniusInner A B - frobeniusInner A C := by
  simp [frobeniusInner, mul_sub, Matrix.trace_sub]

theorem frobeniusInner_smul_left (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner (c • A) B = c * frobeniusInner A B := by
  simp [frobeniusInner, Matrix.transpose_smul, Matrix.trace_smul]

theorem frobeniusInner_smul_right (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A (c • B) = c * frobeniusInner A B := by
  simp [frobeniusInner, Matrix.trace_smul]

@[simp] theorem frobeniusInner_one_right (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A 1 = Matrix.trace A := by simp [frobeniusInner]

@[simp] theorem frobeniusInner_one_left (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner 1 A = Matrix.trace A := by simp [frobeniusInner]

theorem frobeniusInner_self_nonneg (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frobeniusInner A A := by
  rw [frobeniusInner_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A i j)

@[simp] theorem frobeniusInner_self_eq_zero_iff (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A A = 0 ↔ A = 0 := by
  rw [frobeniusInner_eq_sum]
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have hi : ∀ i ∈ Finset.univ, ∑ j, A i j * A i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A i j)).mp h
  ext i j
  have hj : ∀ j ∈ Finset.univ, A i j * A i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (A i j)).mp
      (hi i (Finset.mem_univ i))
  exact mul_self_eq_zero.mp (hj j (Finset.mem_univ j))

theorem frobeniusInner_sq_le (A B : Matrix (Fin d) (Fin d) ℝ) :
    (frobeniusInner A B) ^ 2 ≤ frobeniusInner A A * frobeniusInner B B := by
  by_cases hB : frobeniusInner B B = 0
  · simp [(frobeniusInner_self_eq_zero_iff B).mp hB]
  · have hBpos : 0 < frobeniusInner B B :=
      lt_of_le_of_ne (frobeniusInner_self_nonneg B) (Ne.symm hB)
    set a := frobeniusInner A A; set b := frobeniusInner A B; set c := frobeniusInner B B
    have hnonneg : 0 ≤ frobeniusInner (c • A - b • B) (c • A - b • B) :=
      frobeniusInner_self_nonneg _
    have hexp : frobeniusInner (c • A - b • B) (c • A - b • B) = c * (a * c - b ^ 2) := by
      rw [frobeniusInner_sub_left, frobeniusInner_sub_right, frobeniusInner_sub_right,
        frobeniusInner_smul_left, frobeniusInner_smul_left, frobeniusInner_smul_left,
        frobeniusInner_smul_left, frobeniusInner_smul_right, frobeniusInner_smul_right,
        frobeniusInner_smul_right, frobeniusInner_smul_right, frobeniusInner_symm B A]
      dsimp only [a, b, c]; ring
    rw [hexp] at hnonneg
    have hdiff : 0 ≤ a * c - b ^ 2 := nonneg_of_mul_nonneg_right hnonneg hBpos
    linarith

/-- Squared Frobenius norm `A : A` on real `d × d` matrices. -/
def frobeniusNormSq (A : Matrix (Fin d) (Fin d) ℝ) : ℝ := frobeniusInner A A

theorem frobeniusNormSq_def (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNormSq A = frobeniusInner A A := by unfold frobeniusNormSq; rfl

theorem frobeniusNormSq_nonneg (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frobeniusNormSq A := frobeniusInner_self_nonneg A

theorem frobeniusNormSq_add (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNormSq (A + B) =
      frobeniusNormSq A + 2 * frobeniusInner A B + frobeniusNormSq B := by
  simp only [frobeniusNormSq, frobeniusInner_add_left, frobeniusInner_add_right,
    frobeniusInner_symm B A]; ring

/-- Frobenius norm `√(A : A)` on real `d × d` matrices. -/
def frobeniusNorm (A : Matrix (Fin d) (Fin d) ℝ) : ℝ := Real.sqrt (frobeniusNormSq A)

theorem frobeniusNorm_def (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNorm A = Real.sqrt (frobeniusNormSq A) := by unfold frobeniusNorm; rfl

theorem frobeniusNorm_nonneg (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frobeniusNorm A := Real.sqrt_nonneg _

@[simp] theorem frobeniusNorm_sq (A : Matrix (Fin d) (Fin d) ℝ) :
    (frobeniusNorm A) ^ 2 = frobeniusNormSq A := Real.sq_sqrt (frobeniusNormSq_nonneg A)

@[simp] theorem frobeniusNorm_zero :
    frobeniusNorm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by simp [frobeniusNorm, frobeniusNormSq]

@[simp] theorem frobeniusNorm_eq_zero_iff (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNorm A = 0 ↔ A = 0 := by
  rw [frobeniusNorm, Real.sqrt_eq_zero (frobeniusNormSq_nonneg A), frobeniusNormSq,
    frobeniusInner_self_eq_zero_iff]

theorem frobeniusNorm_smul (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNorm (c • A) = |c| * frobeniusNorm A := by
  rw [frobeniusNorm, frobeniusNorm, frobeniusNormSq, frobeniusNormSq,
    frobeniusInner_smul_left, frobeniusInner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem frobeniusNorm_add_le (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  have hprodNonneg : 0 ≤ frobeniusNorm A * frobeniusNorm B :=
    mul_nonneg (frobeniusNorm_nonneg A) (frobeniusNorm_nonneg B)
  have hcs : frobeniusInner A B ≤ frobeniusNorm A * frobeniusNorm B := by
    have hsq : (frobeniusInner A B) ^ 2 ≤ (frobeniusNorm A * frobeniusNorm B) ^ 2 := by
      rw [mul_pow, frobeniusNorm_sq, frobeniusNorm_sq]; exact frobeniusInner_sq_le A B
    nlinarith
  have hsq : (frobeniusNorm (A + B)) ^ 2 ≤ (frobeniusNorm A + frobeniusNorm B) ^ 2 := by
    rw [frobeniusNorm_sq, frobeniusNormSq_add, add_sq, frobeniusNorm_sq, frobeniusNorm_sq]
    linarith
  nlinarith [frobeniusNorm_nonneg (A + B), frobeniusNorm_nonneg A, frobeniusNorm_nonneg B]

/-- Deviatoric (trace-free) part `A - (tr(A) / d) I` of a `d × d` tensor. -/
def deviatoricPart (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  A - (Matrix.trace A / (d : ℝ)) • 1

theorem deviatoricPart_def (A : Matrix (Fin d) (Fin d) ℝ) :
    deviatoricPart A = A - (Matrix.trace A / (d : ℝ)) • 1 := by unfold deviatoricPart; rfl

/-- Spherical (volumetric) part `(tr(A) / d) I` of a `d × d` tensor. -/
def sphericalPart (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.trace A / (d : ℝ)) • 1

theorem sphericalPart_def (A : Matrix (Fin d) (Fin d) ℝ) :
    sphericalPart A = (Matrix.trace A / (d : ℝ)) • 1 := by unfold sphericalPart; rfl

theorem deviatoricPart_add_sphericalPart (A : Matrix (Fin d) (Fin d) ℝ) :
    deviatoricPart A + sphericalPart A = A := sub_add_cancel A _

theorem trace_deviatoricPart (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (deviatoricPart A) = 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  simp [deviatoricPart, Matrix.trace_sub, Matrix.trace_smul, div_mul_cancel₀ _ hd0]

theorem frobeniusInner_deviatoric_spherical (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner (deviatoricPart A) (sphericalPart A) = 0 := by
  rw [sphericalPart, frobeniusInner_smul_right, frobeniusInner_one_right,
    trace_deviatoricPart hd A, mul_zero]

theorem frobeniusNormSq_eq_deviatoric_add_spherical (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNormSq A =
      frobeniusNormSq (deviatoricPart A) + (Matrix.trace A) ^ 2 / (d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hsplit : frobeniusNormSq A =
      frobeniusNormSq (deviatoricPart A) + frobeniusNormSq (sphericalPart A) := by
    calc frobeniusNormSq A = frobeniusNormSq (deviatoricPart A + sphericalPart A) := by
          rw [deviatoricPart_add_sphericalPart]
      _ = frobeniusNormSq (deviatoricPart A) +
            2 * frobeniusInner (deviatoricPart A) (sphericalPart A) +
            frobeniusNormSq (sphericalPart A) := frobeniusNormSq_add _ _
      _ = frobeniusNormSq (deviatoricPart A) + frobeniusNormSq (sphericalPart A) := by
          rw [frobeniusInner_deviatoric_spherical hd A]; ring
  have hsph : frobeniusNormSq (sphericalPart A) = (Matrix.trace A) ^ 2 / (d : ℝ) := by
    simp only [frobeniusNormSq, sphericalPart, frobeniusInner_smul_right, frobeniusInner_one_right,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp [hd0]
  rw [hsplit, hsph]

/-- Displacement vector `u(X) = x(X) - X` between deformed position `xPos` and reference position
`XRef` (`hp_DDM_draft.tex`, line 228). -/
def displacementVector (xPos XRef : Fin d → ℝ) : Fin d → ℝ := xPos - XRef

theorem displacementVector_def (xPos XRef : Fin d → ℝ) :
    displacementVector xPos XRef = xPos - XRef := by unfold displacementVector; rfl

@[simp] theorem displacementVector_apply (xPos XRef : Fin d → ℝ) (i : Fin d) :
    displacementVector xPos XRef i = xPos i - XRef i := by
  unfold displacementVector; rfl

/-- Deformation gradient `F = I + ∇u`. -/
def deformationGradient (gradU : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := 1 + gradU

theorem deformationGradient_def (gradU : Matrix (Fin d) (Fin d) ℝ) :
    deformationGradient gradU = 1 + gradU := by unfold deformationGradient; rfl

/-- Right Cauchy-Green stretch tensor `C = Fᵀ F`. -/
def rightCauchyGreen (F : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := Fᵀ * F

theorem rightCauchyGreen_def (F : Matrix (Fin d) (Fin d) ℝ) :
    rightCauchyGreen F = Fᵀ * F := by unfold rightCauchyGreen; rfl

/-- Left Cauchy-Green stretch tensor `B = F Fᵀ`. -/
def leftCauchyGreen (F : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := F * Fᵀ

theorem leftCauchyGreen_def (F : Matrix (Fin d) (Fin d) ℝ) :
    leftCauchyGreen F = F * Fᵀ := by unfold leftCauchyGreen; rfl

theorem rightCauchyGreen_isSymm (F : Matrix (Fin d) (Fin d) ℝ) :
    (rightCauchyGreen F).IsSymm := by simp [rightCauchyGreen, Matrix.IsSymm, Matrix.transpose_mul]

theorem leftCauchyGreen_isSymm (F : Matrix (Fin d) (Fin d) ℝ) :
    (leftCauchyGreen F).IsSymm := by simp [leftCauchyGreen, Matrix.IsSymm, Matrix.transpose_mul]

theorem rightCauchyGreen_posSemidef (F : Matrix (Fin d) (Fin d) ℝ) :
    (rightCauchyGreen F).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · simp [rightCauchyGreen, Matrix.IsHermitian, Matrix.transpose_mul]
  · simp only [rightCauchyGreen, Matrix.mul_apply, Matrix.transpose_apply, star_trivial]
    have hrewrite :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ xi * (∑ k, F k i * F k j) * xj) =
          ∑ k : Fin d, (x.sum fun i xi ↦ F k i * xi) * (x.sum fun j xj ↦ F k j * xj) := by
      simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
      have hswap1 :
          (∑ i ∈ x.support, ∑ j ∈ x.support, ∑ k : Fin d, x i * (F k i * F k j) * x j) =
            ∑ i ∈ x.support, ∑ k : Fin d, ∑ j ∈ x.support, x i * (F k i * F k j) * x j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      rw [hswap1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrewrite]; exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _

theorem leftCauchyGreen_posSemidef (F : Matrix (Fin d) (Fin d) ℝ) :
    (leftCauchyGreen F).PosSemidef := by
  simpa [leftCauchyGreen, rightCauchyGreen] using rightCauchyGreen_posSemidef Fᵀ

/-- When `det F` is invertible (`IsUnit F.det`), the right Cauchy-Green tensor `C = Fᵀ F` is
symmetric positive definite (`hp_DDM_draft.tex`, line 231). -/
theorem rightCauchyGreen_posDef {F : Matrix (Fin d) (Fin d) ℝ} (hF : IsUnit F.det) :
    (rightCauchyGreen F).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [rightCauchyGreen, Matrix.IsHermitian, Matrix.transpose_mul], fun x hx ↦ ?_⟩
  have hmul : dotProduct (star x) (rightCauchyGreen F *ᵥ x) = dotProduct (F *ᵥ x) (F *ᵥ x) := by
    rw [star_trivial, rightCauchyGreen, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  rw [hmul]
  have hFx_ne : F *ᵥ x ≠ 0 := by
    intro h0
    have hx0 : x = 0 := by
      calc x = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (F⁻¹ * F) *ᵥ x := by rw [Matrix.nonsing_inv_mul F hF]
        _ = F⁻¹ *ᵥ (F *ᵥ x) := (Matrix.mulVec_mulVec x F⁻¹ F).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    exact hx hx0
  have hsum_pos : 0 < ∑ i : Fin d, (F *ᵥ x) i * (F *ᵥ x) i := by
    by_contra hnot
    push Not at hnot
    have hzero : ∀ i ∈ Finset.univ, (F *ᵥ x) i * (F *ᵥ x) i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _).mp
        (le_antisymm hnot (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _))
    apply hFx_ne
    ext i
    exact mul_self_eq_zero.mp (hzero i (Finset.mem_univ i))
  exact hsum_pos

/-- When `det F` is invertible (`IsUnit F.det`), the left Cauchy-Green tensor `B = F Fᵀ` is
symmetric positive definite (`hp_DDM_draft.tex`, line 231). -/
theorem leftCauchyGreen_posDef {F : Matrix (Fin d) (Fin d) ℝ} (hF : IsUnit F.det) :
    (leftCauchyGreen F).PosDef := by
  have hFt : IsUnit Fᵀ.det := by simpa using hF
  simpa [leftCauchyGreen, rightCauchyGreen] using rightCauchyGreen_posDef hFt

/-- Infinitesimal (linearized) strain tensor `ε = (1 / 2) (∇u + (∇u)ᵀ)`. -/
def linearizedStrain (gradU : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (gradU + gradUᵀ)

theorem linearizedStrain_def (gradU : Matrix (Fin d) (Fin d) ℝ) :
    linearizedStrain gradU = (1 / 2 : ℝ) • (gradU + gradUᵀ) := by unfold linearizedStrain; rfl

/-- Green-St. Venant Lagrangian strain tensor `E = (1 / 2) (C - I)`. -/
def greenStVenantStrain (gradU : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (rightCauchyGreen (deformationGradient gradU) - 1)

theorem greenStVenantStrain_def (gradU : Matrix (Fin d) (Fin d) ℝ) :
    greenStVenantStrain gradU =
      (1 / 2 : ℝ) • (rightCauchyGreen (deformationGradient gradU) - 1) := by
  unfold greenStVenantStrain; rfl

theorem greenStVenantStrain_eq_expansion (gradU : Matrix (Fin d) (Fin d) ℝ) :
    greenStVenantStrain gradU =
      linearizedStrain gradU + (1 / 2 : ℝ) • (gradUᵀ * gradU) := by
  have hC : rightCauchyGreen (deformationGradient gradU) - 1 =
      (gradU + gradUᵀ) + gradUᵀ * gradU := by
    simp only [rightCauchyGreen, deformationGradient, Matrix.transpose_add, Matrix.transpose_one,
      add_mul, mul_add, one_mul, mul_one]; abel
  rw [greenStVenantStrain, hC, smul_add, linearizedStrain]

theorem linearizedStrain_isSymm (gradU : Matrix (Fin d) (Fin d) ℝ) :
    (linearizedStrain gradU).IsSymm := by
  simp [linearizedStrain, Matrix.IsSymm, Matrix.transpose_smul, add_comm]

theorem greenStVenantStrain_isSymm (gradU : Matrix (Fin d) (Fin d) ℝ) :
    (greenStVenantStrain gradU).IsSymm := by
  have hsymm := rightCauchyGreen_isSymm (deformationGradient gradU)
  simp [greenStVenantStrain, Matrix.IsSymm, Matrix.transpose_smul, hsymm.eq]

@[simp] theorem trace_linearizedStrain (gradU : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (linearizedStrain gradU) = Matrix.trace gradU := by
  simp only [linearizedStrain, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose,
    smul_eq_mul]; ring

/-- Almansi-Hamel Eulerian strain tensor `e = (1 / 2) (I - B⁻¹)`. -/
def almansiHamelStrain (F : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (1 - (leftCauchyGreen F)⁻¹)

theorem almansiHamelStrain_def (F : Matrix (Fin d) (Fin d) ℝ) :
    almansiHamelStrain F = (1 / 2 : ℝ) • (1 - (leftCauchyGreen F)⁻¹) := by
  unfold almansiHamelStrain; rfl

theorem almansiHamelStrain_isSymm (F : Matrix (Fin d) (Fin d) ℝ) :
    (almansiHamelStrain F).IsSymm := by
  have hB : (leftCauchyGreen F).IsSymm := leftCauchyGreen_isSymm F
  have hBinv : (leftCauchyGreen F)⁻¹ᵀ = (leftCauchyGreen F)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hB.eq]
  simp [almansiHamelStrain, Matrix.IsSymm, Matrix.transpose_smul, hBinv]

theorem transpose_mul_almansiHamelStrain_mul {F : Matrix (Fin d) (Fin d) ℝ}
    (hF : IsUnit F.det) :
    Fᵀ * almansiHamelStrain F * F = (1 / 2 : ℝ) • (rightCauchyGreen F - 1) := by
  have hFt : IsUnit Fᵀ.det := by simpa using hF
  have hBinv : (leftCauchyGreen F)⁻¹ = Fᵀ⁻¹ * F⁻¹ := by rw [leftCauchyGreen, Matrix.mul_inv_rev]
  have hpull : Fᵀ * (leftCauchyGreen F)⁻¹ * F = 1 := by
    calc Fᵀ * (leftCauchyGreen F)⁻¹ * F = (Fᵀ * Fᵀ⁻¹) * (F⁻¹ * F) := by rw [hBinv]; simp [mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hFt, Matrix.nonsing_inv_mul _ hF, mul_one]
  calc Fᵀ * almansiHamelStrain F * F = (1 / 2 : ℝ) • (Fᵀ * (1 - (leftCauchyGreen F)⁻¹) * F) := by
        simp [almansiHamelStrain]
    _ = (1 / 2 : ℝ) • (Fᵀ * F - Fᵀ * (leftCauchyGreen F)⁻¹ * F) := by simp [mul_sub, sub_mul]
    _ = (1 / 2 : ℝ) • (rightCauchyGreen F - 1) := by rw [hpull, rightCauchyGreen]

theorem det_one_add_fin2 (H : Matrix (Fin 2) (Fin 2) ℝ) :
    (1 + H).det = 1 + Matrix.trace H + H.det := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.trace_fin_two]; ring

theorem one_add_mul_one_sub (H : Matrix (Fin d) (Fin d) ℝ) :
    (1 + H) * (1 - H) = 1 - H * H := by simp only [add_mul, mul_sub, one_mul, mul_one]; abel

/-- Small-gradient linearized mass density `ρ_R (1 - a_* tr(∇u))`. -/
def linearizedMassDensity (ρR aStar trGradU : ℝ) : ℝ := ρR * (1 - aStar * trGradU)

theorem linearizedMassDensity_def (ρR aStar trGradU : ℝ) :
    linearizedMassDensity ρR aStar trGradU = ρR * (1 - aStar * trGradU) := by
  unfold linearizedMassDensity; rfl

end TensorKinematics

section ImplicitAndHyperelasticConstitutive

variable {d : ℕ}

/-- General isotropic Rajagopal tensor polynomial in `(T, B)` (`hp_DDM_draft.tex`, lines 250-252):
`δ₀ I + δ₁ T + δ₂ B + δ₃ T² + δ₄ B² + δ₅(T B + B T) + δ₆(T² B + B T²) + δ₇(B² T + T B²) +
δ₈(T² B² + B² T²)`. -/
def isotropicImplicitTensorPoly (δ : Fin 9 → ℝ)
    (T B : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  δ 0 • 1 + δ 1 • T + δ 2 • B + δ 3 • (T * T) + δ 4 • (B * B) +
    δ 5 • (T * B + B * T) + δ 6 • (T * T * B + B * (T * T)) +
    δ 7 • (B * B * T + T * (B * B)) + δ 8 • (T * T * (B * B) + B * B * (T * T))

theorem isotropicImplicitTensorPoly_def (δ : Fin 9 → ℝ)
    (T B : Matrix (Fin d) (Fin d) ℝ) :
    isotropicImplicitTensorPoly δ T B =
      δ 0 • 1 + δ 1 • T + δ 2 • B + δ 3 • (T * T) + δ 4 • (B * B) +
        δ 5 • (T * B + B * T) + δ 6 • (T * T * B + B * (T * T)) +
        δ 7 • (B * B * T + T * (B * B)) + δ 8 • (T * T * (B * B) + B * B * (T * T)) := by
  unfold isotropicImplicitTensorPoly; rfl

/-- When `T` and `B` are symmetric tensors, every term of `isotropicImplicitTensorPoly δ T B` is
symmetric (`hp_DDM_draft.tex`, lines 248-252). -/
theorem isotropicImplicitTensorPoly_isSymm (δ : Fin 9 → ℝ)
    {T B : Matrix (Fin d) (Fin d) ℝ} (hT : T.IsSymm) (hB : B.IsSymm) :
    (isotropicImplicitTensorPoly δ T B).IsSymm := by
  have h1 : (T * B + B * T)ᵀ = T * B + B * T := by
    simp only [Matrix.transpose_add, Matrix.transpose_mul, hT.eq, hB.eq]; exact add_comm _ _
  have h2 : (T * T * B + B * (T * T))ᵀ = T * T * B + B * (T * T) := by
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_assoc, hT.eq, hB.eq]
    exact add_comm _ _
  have h3 : (B * B * T + T * (B * B))ᵀ = B * B * T + T * (B * B) := by
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_assoc, hT.eq, hB.eq]
    exact add_comm _ _
  have h4 : (T * T * (B * B) + B * B * (T * T))ᵀ = T * T * (B * B) + B * B * (T * T) := by
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_assoc, hT.eq, hB.eq]
    exact add_comm _ _
  rw [Matrix.IsSymm, isotropicImplicitTensorPoly_def]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, h1, h2, h3, h4]
  simp only [Matrix.transpose_mul, hT.eq, hB.eq]

/-- Combined scalar density and ten joint trace invariants of `(T, B)` governing isotropic
implicit elasticity (`hp_DDM_draft.tex`, Eq. (1) and line 255). -/
@[ext]
structure IsotropicJointInvariants where
  /-- Material mass density `ρ`. -/
  rho : ℝ
  /-- First stress invariant `tr(T)`. -/
  trT : ℝ
  /-- First stretch invariant `tr(B)`. -/
  trB : ℝ
  /-- Second stress invariant `tr(T²)`. -/
  trT2 : ℝ
  /-- Second stretch invariant `tr(B²)`. -/
  trB2 : ℝ
  /-- Third stress invariant `tr(T³)`. -/
  trT3 : ℝ
  /-- Third stretch invariant `tr(B³)`. -/
  trB3 : ℝ
  /-- Mixed bilinear invariant `tr(T B)`. -/
  trTB : ℝ
  /-- Mixed stress-quadratic invariant `tr(T² B)`. -/
  trT2B : ℝ
  /-- Mixed stretch-quadratic invariant `tr(T B²)`. -/
  trTB2 : ℝ
  /-- Mixed biquadratic invariant `tr(T² B²)`. -/
  trT2B2 : ℝ

/-- Evaluation of the density and ten joint trace invariants of `(T, B)` (`hp_DDM_draft.tex`,
line 255). -/
def evalIsotropicJointInvariants (ρ : ℝ)
    (T B : Matrix (Fin d) (Fin d) ℝ) : IsotropicJointInvariants where
  rho := ρ
  trT := Matrix.trace T
  trB := Matrix.trace B
  trT2 := Matrix.trace (T * T)
  trB2 := Matrix.trace (B * B)
  trT3 := Matrix.trace (T * T * T)
  trB3 := Matrix.trace (B * B * B)
  trTB := Matrix.trace (T * B)
  trT2B := Matrix.trace (T * T * B)
  trTB2 := Matrix.trace (T * (B * B))
  trT2B2 := Matrix.trace (T * T * (B * B))

private lemma trace_orthogonal_conj {Q M : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) :
    Matrix.trace (Q * M * Qᵀ) = Matrix.trace M := by
  rw [Matrix.trace_mul_cycle, hQ, one_mul]

private lemma conj_orthogonal_mul {Q M N : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) :
    (Q * M * Qᵀ) * (Q * N * Qᵀ) = Q * (M * N) * Qᵀ := by
  calc (Q * M * Qᵀ) * (Q * N * Qᵀ) = Q * M * (Qᵀ * Q) * N * Qᵀ := by simp [Matrix.mul_assoc]
    _ = Q * (M * N) * Qᵀ := by rw [hQ, mul_one]; simp [Matrix.mul_assoc]

/-- Frame-indifference / orthogonal invariance of the joint trace invariants under simultaneous
orthogonal conjugation `(T, B) ↦ (Q T Qᵀ, Q B Qᵀ)` (`Qᵀ Q = I`). -/
theorem evalIsotropicJointInvariants_orthogonal_conj (ρ : ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1)
    (T B : Matrix (Fin d) (Fin d) ℝ) :
    evalIsotropicJointInvariants ρ (Q * T * Qᵀ) (Q * B * Qᵀ) =
      evalIsotropicJointInvariants ρ T B := by
  have hT2 := conj_orthogonal_mul hQ (M := T) (N := T)
  have hB2 := conj_orthogonal_mul hQ (M := B) (N := B)
  ext <;> simp only [evalIsotropicJointInvariants, hT2, hB2, conj_orthogonal_mul hQ,
    trace_orthogonal_conj hQ]

/-- Linearized implicit tensor polynomial `β₀ ε + β₁ I + β₂ T + β₃ T² + β₄(T ε + ε T) +
β₅(T² ε + ε T²)` (`hp_DDM_draft.tex`, Eq. (2), line 260). -/
def linearizedImplicitTensorPoly (β : Fin 6 → ℝ)
    (eps T : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  β 0 • eps + β 1 • 1 + β 2 • T + β 3 • (T * T) +
    β 4 • (T * eps + eps * T) + β 5 • (T * T * eps + eps * (T * T))

theorem linearizedImplicitTensorPoly_def (β : Fin 6 → ℝ)
    (eps T : Matrix (Fin d) (Fin d) ℝ) :
    linearizedImplicitTensorPoly β eps T =
      β 0 • eps + β 1 • 1 + β 2 • T + β 3 • (T * T) +
        β 4 • (T * eps + eps * T) + β 5 • (T * T * eps + eps * (T * T)) := by
  unfold linearizedImplicitTensorPoly; rfl

/-- General linearized implicit constitutive relation `linearizedImplicitTensorPoly β ε T = 0`
(`hp_DDM_draft.tex`, Eq. (2), `eq:general_implicit`, line 260). -/
def SatisfiesGeneralLinearizedImplicitLaw (β : Fin 6 → ℝ)
    (eps T : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  linearizedImplicitTensorPoly β eps T = 0

@[simp] theorem satisfiesGeneralLinearizedImplicitLaw_iff (β : Fin 6 → ℝ)
    (eps T : Matrix (Fin d) (Fin d) ℝ) :
    SatisfiesGeneralLinearizedImplicitLaw β eps T ↔ linearizedImplicitTensorPoly β eps T = 0 := by
  unfold SatisfiesGeneralLinearizedImplicitLaw; exact Iff.rfl

theorem linearizedImplicitTensorPoly_isSymm (β : Fin 6 → ℝ)
    {eps T : Matrix (Fin d) (Fin d) ℝ} (heps : eps.IsSymm) (hT : T.IsSymm) :
    (linearizedImplicitTensorPoly β eps T).IsSymm := by
  have h1 : (T * eps + eps * T)ᵀ = T * eps + eps * T := by
    simp only [Matrix.transpose_add, Matrix.transpose_mul, heps.eq, hT.eq]; exact add_comm _ _
  have h2 : (T * T * eps + eps * (T * T))ᵀ = T * T * eps + eps * (T * T) := by
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_assoc, heps.eq, hT.eq]
    exact add_comm _ _
  rw [Matrix.IsSymm, linearizedImplicitTensorPoly_def]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, h1, h2]
  simp only [Matrix.transpose_mul, heps.eq, hT.eq]

/-- Implicit linear-in-stress constitutive relation `(1 + a₃ tr ε) ε = E₁(1 + a₁ tr ε) T +
E₂(1 + a₂ tr ε)(tr T) I` (`hp_DDM_draft.tex`, Eq. (3), `eq:subclass_linear`, line 264). -/
def SatisfiesImplicitLinearStressLaw (a₁ a₂ a₃ E₁ E₂ : ℝ)
    (eps T : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (1 + a₃ * Matrix.trace eps) • eps =
    (E₁ * (1 + a₁ * Matrix.trace eps)) • T +
      (E₂ * (1 + a₂ * Matrix.trace eps) * Matrix.trace T) • 1

theorem satisfiesImplicitLinearStressLaw_iff (a₁ a₂ a₃ E₁ E₂ : ℝ)
    (eps T : Matrix (Fin d) (Fin d) ℝ) :
    SatisfiesImplicitLinearStressLaw a₁ a₂ a₃ E₁ E₂ eps T ↔
      (1 + a₃ * Matrix.trace eps) • eps =
        (E₁ * (1 + a₁ * Matrix.trace eps)) • T +
          (E₂ * (1 + a₂ * Matrix.trace eps) * Matrix.trace T) • 1 := by
  unfold SatisfiesImplicitLinearStressLaw; exact Iff.rfl

/-- Exact specialization of Eq. (2) (`SatisfiesGeneralLinearizedImplicitLaw`) to the linear-in-`T`
subclass Eq. (3) (`SatisfiesImplicitLinearStressLaw`) by setting `β₃ = β₄ = β₅ = 0`. -/
theorem satisfiesImplicitLinearStressLaw_iff_generalLinearized (a₁ a₂ a₃ E₁ E₂ : ℝ)
    (eps T : Matrix (Fin d) (Fin d) ℝ) :
    SatisfiesImplicitLinearStressLaw a₁ a₂ a₃ E₁ E₂ eps T ↔
      SatisfiesGeneralLinearizedImplicitLaw
        (fun i : Fin 6 ↦
          match i with
          | 0 => 1 + a₃ * Matrix.trace eps
          | 1 => -(E₂ * (1 + a₂ * Matrix.trace eps) * Matrix.trace T)
          | 2 => -(E₁ * (1 + a₁ * Matrix.trace eps))
          | _ => 0) eps T := by
  rw [satisfiesImplicitLinearStressLaw_iff, satisfiesGeneralLinearizedImplicitLaw_iff,
    linearizedImplicitTensorPoly_def]
  simp only [zero_smul, add_zero, neg_smul]
  constructor <;> intro h
  · rw [h]; abel
  · rw [← sub_eq_zero]
    calc (1 + a₃ * Matrix.trace eps) • eps -
          ((E₁ * (1 + a₁ * Matrix.trace eps)) • T +
            (E₂ * (1 + a₂ * Matrix.trace eps) * Matrix.trace T) • 1)
        = (1 + a₃ * Matrix.trace eps) • eps +
            -((E₂ * (1 + a₂ * Matrix.trace eps) * Matrix.trace T) • 1) +
            -((E₁ * (1 + a₁ * Matrix.trace eps)) • T) := by abel
      _ = 0 := h

/-- When the density-coupling coefficients vanish (`a₁ = a₂ = a₃ = 0`), Eq. (3) reduces to
classical isotropic linear elasticity `ε = E₁ T + E₂ (tr T) I` (`hp_DDM_draft.tex`, line 266). -/
@[simp] theorem satisfiesImplicitLinearStressLaw_zero_couplings_iff (E₁ E₂ : ℝ)
    (eps T : Matrix (Fin d) (Fin d) ℝ) :
    SatisfiesImplicitLinearStressLaw 0 0 0 E₁ E₂ eps T ↔
      eps = E₁ • T + (E₂ * Matrix.trace T) • 1 := by
  rw [satisfiesImplicitLinearStressLaw_iff]
  simp

/-- Classical Lamé first parameter `λ = E ν / ((1 + ν)(1 - 2 ν))`. -/
def lameLambda (E ν : ℝ) : ℝ := E * ν / ((1 + ν) * (1 - 2 * ν))

theorem lameLambda_def (E ν : ℝ) : lameLambda E ν = E * ν / ((1 + ν) * (1 - 2 * ν)) := by
  unfold lameLambda; rfl

/-- Classical shear modulus (Lamé second parameter) `μ = E / (2 (1 + ν))`. -/
def lameMu (E ν : ℝ) : ℝ := E / (2 * (1 + ν))

theorem lameMu_def (E ν : ℝ) : lameMu E ν = E / (2 * (1 + ν)) := by unfold lameMu; rfl

/-- Linear elastic compliance parameter `E₁ = (1 + ν) / E`. -/
def elasticComplianceE1 (E ν : ℝ) : ℝ := (1 + ν) / E

theorem elasticComplianceE1_def (E ν : ℝ) : elasticComplianceE1 E ν = (1 + ν) / E := by
  unfold elasticComplianceE1; rfl

/-- Linear elastic compliance parameter `E₂ = -ν / E`. -/
def elasticComplianceE2 (E ν : ℝ) : ℝ := -ν / E

theorem elasticComplianceE2_def (E ν : ℝ) : elasticComplianceE2 E ν = -ν / E := by
  unfold elasticComplianceE2; rfl

theorem elasticComplianceE1_eq_inv_two_mu (E ν : ℝ) :
    elasticComplianceE1 E ν = 1 / (2 * lameMu E ν) := by
  rw [elasticComplianceE1, lameMu]
  by_cases hE : E = 0
  · simp [hE]
  · by_cases hν : 1 + ν = 0
    · simp [hν]
    · field_simp [hE, hν]

theorem elasticComplianceE1_pos {E ν : ℝ} (hE : 0 < E) (hν : -1 < ν) :
    0 < elasticComplianceE1 E ν := div_pos (by linarith) hE

theorem elasticComplianceE2_neg {E ν : ℝ} (hE : 0 < E) (hν : 0 < ν) :
    elasticComplianceE2 E ν < 0 := div_neg_of_neg_of_pos (by linarith) hE

theorem linearElastic_strain_iff_stress {E₁ E₂ : ℝ} (hE₁ : E₁ ≠ 0)
    (hBulk : E₁ + (d : ℝ) * E₂ ≠ 0) (eps T : Matrix (Fin d) (Fin d) ℝ) :
    eps = E₁ • T + (E₂ * Matrix.trace T) • 1 ↔
      T = (1 / E₁) • eps -
        (E₂ / (E₁ * (E₁ + (d : ℝ) * E₂)) * Matrix.trace eps) • 1 := by
  constructor
  · intro heps
    have htr : Matrix.trace eps = (E₁ + (d : ℝ) * E₂) * Matrix.trace T := by
      have := congrArg Matrix.trace heps
      simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul] at this; linarith
    have htrT : Matrix.trace T = Matrix.trace eps / (E₁ + (d : ℝ) * E₂) :=
      eq_div_of_mul_eq hBulk (by linarith)
    have hscale : (1 / E₁) • eps =
        T + (E₂ / (E₁ * (E₁ + (d : ℝ) * E₂)) * Matrix.trace eps) • 1 := by
      calc (1 / E₁) • eps = (1 / E₁) • (E₁ • T + (E₂ * Matrix.trace T) • 1) := by rw [heps]
        _ = T + (E₂ / (E₁ * (E₁ + (d : ℝ) * E₂)) * Matrix.trace eps) • 1 := by
          rw [smul_add, smul_smul, smul_smul, one_div_mul_cancel hE₁, one_smul, htrT]
          congr 2; simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring
    exact eq_sub_of_add_eq hscale.symm
  · intro hT
    have htr : Matrix.trace T = Matrix.trace eps / (E₁ + (d : ℝ) * E₂) := by
      have h1 := congrArg Matrix.trace hT
      simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul] at h1
      rw [h1]; simp only [div_eq_mul_inv, _root_.mul_inv_rev]
      linear_combination (Matrix.trace eps * (E₁ + (d : ℝ) * E₂)⁻¹) * mul_inv_cancel₀ hE₁ -
        (E₁⁻¹ * Matrix.trace eps) * mul_inv_cancel₀ hBulk
    rw [htr, hT, smul_sub, smul_smul, smul_smul, mul_one_div_cancel hE₁, one_smul]
    have hc : E₁ * (E₂ / (E₁ * (E₁ + (d : ℝ) * E₂)) * Matrix.trace eps) =
        E₂ * (Matrix.trace eps / (E₁ + (d : ℝ) * E₂)) := by
      simp only [div_eq_mul_inv, _root_.mul_inv_rev]
      linear_combination (E₂ * Matrix.trace eps * (E₁ + (d : ℝ) * E₂)⁻¹) * mul_inv_cancel₀ hE₁
    rw [hc, sub_add_cancel]

theorem threeDim_lame_coefficients_of_compliance {E ν : ℝ}
    (hE : E ≠ 0) (hν1 : 1 + ν ≠ 0) :
    1 / elasticComplianceE1 E ν = 2 * lameMu E ν ∧
      -elasticComplianceE2 E ν /
        (elasticComplianceE1 E ν *
          (elasticComplianceE1 E ν + 3 * elasticComplianceE2 E ν)) = lameLambda E ν := by
  refine ⟨?_, ?_⟩
  · rw [elasticComplianceE1_eq_inv_two_mu]; field_simp [hE, hν1]
  · simp only [elasticComplianceE1, elasticComplianceE2, lameLambda]; field_simp [hE, hν1]; ring

theorem trace_implicit_linear_stress_law {a₁ a₂ a₃ E₁ E₂ : ℝ}
    {eps T : Matrix (Fin d) (Fin d) ℝ}
    (h : SatisfiesImplicitLinearStressLaw a₁ a₂ a₃ E₁ E₂ eps T) :
    (1 + a₃ * Matrix.trace eps) * Matrix.trace eps =
      (E₁ * (1 + a₁ * Matrix.trace eps) +
        (d : ℝ) * E₂ * (1 + a₂ * Matrix.trace eps)) * Matrix.trace T := by
  have htr := congrArg Matrix.trace h
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul] at htr; linarith

/-- Explicit volumetric strain `((E₁ + dim E₂) τ) / (1 + (a₃ - E₁ a₁ - dim E₂ a₂) τ)` as a
function of mean normal stress `τ = tr(T)`. -/
def volumetricStrainOfTraceStress (a₁ a₂ a₃ E₁ E₂ dim τ : ℝ) : ℝ :=
  (E₁ + dim * E₂) * τ / (1 + (a₃ - E₁ * a₁ - dim * E₂ * a₂) * τ)

theorem volumetricStrainOfTraceStress_def (a₁ a₂ a₃ E₁ E₂ dim τ : ℝ) :
    volumetricStrainOfTraceStress a₁ a₂ a₃ E₁ E₂ dim τ =
      (E₁ + dim * E₂) * τ / (1 + (a₃ - E₁ * a₁ - dim * E₂ * a₂) * τ) := by
  unfold volumetricStrainOfTraceStress; rfl

theorem volumetricStrainOfTraceStress_eq_of_linearized_trace {a₁ a₂ a₃ E₁ E₂ dim τ δ : ℝ}
    (hden : 1 + (a₃ - E₁ * a₁ - dim * E₂ * a₂) * τ ≠ 0)
    (hrel : (1 + a₃ * τ) * δ =
      (E₁ * (1 + a₁ * δ) + dim * E₂ * (1 + a₂ * δ)) * τ) :
    δ = volumetricStrainOfTraceStress a₁ a₂ a₃ E₁ E₂ dim τ := by
  rw [volumetricStrainOfTraceStress]; exact eq_div_of_mul_eq hden (by linarith)

/-- First linear-fractional pressure response function `Φ₁(τ)`. -/
def responsePhi1 (a₁ a₂ a₃ E₁ E₂ dim τ : ℝ) : ℝ :=
  (1 + (a₃ + (a₁ - a₂) * E₂ * dim) * τ) /
    ((1 + a₃ * τ) * (1 + (a₃ - E₁ * a₁ - dim * E₂ * a₂) * τ))

theorem responsePhi1_def (a₁ a₂ a₃ E₁ E₂ dim τ : ℝ) :
    responsePhi1 a₁ a₂ a₃ E₁ E₂ dim τ =
      (1 + (a₃ + (a₁ - a₂) * E₂ * dim) * τ) /
        ((1 + a₃ * τ) * (1 + (a₃ - E₁ * a₁ - dim * E₂ * a₂) * τ)) := by
  unfold responsePhi1; rfl

/-- Second linear-fractional pressure response function `Φ₂(τ)` as printed in Eq. (9b)
(`hp_DDM_draft.tex`, line 303). -/
def responsePhi2 (a₁ a₂ a₃ E₁ E₂ dim τ : ℝ) : ℝ :=
  (1 + (a₃ + (a₁ - a₂) * E₁) * τ) /
    ((1 + a₃ * τ) * (1 + (a₃ - E₁ * a₁ - dim * E₂ * a₂) * τ))

theorem responsePhi2_def (a₁ a₂ a₃ E₁ E₂ dim τ : ℝ) :
    responsePhi2 a₁ a₂ a₃ E₁ E₂ dim τ =
      (1 + (a₃ + (a₁ - a₂) * E₁) * τ) /
        ((1 + a₃ * τ) * (1 + (a₃ - E₁ * a₁ - dim * E₂ * a₂) * τ)) := by
  unfold responsePhi2; rfl

/-- Repaired second linear-fractional pressure response function `Φ₂_rep(τ)` with numerator
`1 + (a₃ - (a₁ - a₂) E₁) τ` obtained by substituting Eq. (7) into `(1 + a₃ tr T) ε =
E₁(1 + a₁ tr ε) T + E₂(1 + a₂ tr ε)(tr T) I` (see `Errata.lean` for Eq. (9b)). -/
def repairedResponsePhi2 (a₁ a₂ a₃ E₁ E₂ dim τ : ℝ) : ℝ :=
  (1 + (a₃ - (a₁ - a₂) * E₁) * τ) /
    ((1 + a₃ * τ) * (1 + (a₃ - E₁ * a₁ - dim * E₂ * a₂) * τ))

theorem repairedResponsePhi2_def (a₁ a₂ a₃ E₁ E₂ dim τ : ℝ) :
    repairedResponsePhi2 a₁ a₂ a₃ E₁ E₂ dim τ =
      (1 + (a₃ - (a₁ - a₂) * E₁) * τ) /
        ((1 + a₃ * τ) * (1 + (a₃ - E₁ * a₁ - dim * E₂ * a₂) * τ)) := by
  unfold repairedResponsePhi2; rfl

/-- First critical trace-stress threshold `T_cr1 = -1 / a₃`. -/
def critStress1 (a₃ : ℝ) : ℝ := -1 / a₃

theorem critStress1_def (a₃ : ℝ) : critStress1 a₃ = -1 / a₃ := by unfold critStress1; rfl

/-- Second critical trace-stress threshold `T_cr2 = -1 / (a₃ - E₁ a₁ - dim E₂ a₂)`. -/
def critStress2 (a₁ a₂ a₃ E₁ E₂ dim : ℝ) : ℝ := -1 / (a₃ - E₁ * a₁ - dim * E₂ * a₂)

theorem critStress2_def (a₁ a₂ a₃ E₁ E₂ dim : ℝ) :
    critStress2 a₁ a₂ a₃ E₁ E₂ dim = -1 / (a₃ - E₁ * a₁ - dim * E₂ * a₂) := by
  unfold critStress2; rfl

theorem one_add_mul_critStress1 {a₃ : ℝ} (ha₃ : a₃ ≠ 0) :
    1 + a₃ * critStress1 a₃ = 0 := by rw [critStress1]; field_simp [ha₃]; ring

theorem one_add_mul_critStress2 {a₁ a₂ a₃ E₁ E₂ dim : ℝ}
    (h : a₃ - E₁ * a₁ - dim * E₂ * a₂ ≠ 0) :
    1 + (a₃ - E₁ * a₁ - dim * E₂ * a₂) * critStress2 a₁ a₂ a₃ E₁ E₂ dim = 0 := by
  rw [critStress2]; field_simp [h]; ring

/-- Exact verification of the Figure 1 (`fig:phi1`, `hp_DDM_draft.tex`, lines 313-318) vertical
asymptotes of `responsePhi1` for `a₁ = 0.5, a₂ = 0.2, a₃ = 0.1, E₁ = 0.3, E₂ = 0.4` in dimensions
`d = 2` (`T_cr1 = -10, T_cr2 = 100/21`) and `d = 3` (`T_cr1 = -10, T_cr2 = 100/29`), together with
two-sided blow-up `|Φ₁(τ)| → +∞` as `τ → T_cr1⁺` showing `Φ₁` is unbounded and discontinuous. -/
theorem figure1_responsePhi1_asymptotes :
    critStress1 (1 / 10) = -10 ∧
      critStress2 (1 / 2) (1 / 5) (1 / 10) (3 / 10) (2 / 5) 2 = 100 / 21 ∧
      critStress2 (1 / 2) (1 / 5) (1 / 10) (3 / 10) (2 / 5) 3 = 100 / 29 ∧
      Filter.Tendsto
        (fun τ ↦ |responsePhi1 (1 / 2) (1 / 5) (1 / 10) (3 / 10) (2 / 5) 2 τ|)
        (nhdsWithin (-10 : ℝ) (Set.Ioi (-10 : ℝ))) Filter.atTop := by
  refine ⟨by rw [critStress1_def]; norm_num, by rw [critStress2_def]; norm_num,
    by rw [critStress2_def]; norm_num, ?_⟩
  let g : ℝ → ℝ := fun τ ↦ |1 + (17 / 50 : ℝ) * τ| / |1 - (21 / 100 : ℝ) * τ|
  have hg_pos : 0 < g (-10) := by dsimp only [g]; norm_num
  have hg_cont : ContinuousAt g (-10) := by
    dsimp only [g]
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hg_lim : Filter.Tendsto g (nhdsWithin (-10 : ℝ) (Set.Ioi (-10 : ℝ))) (nhds (g (-10))) :=
    hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hsub : Filter.Tendsto (fun τ : ℝ ↦ (1 / 10 : ℝ) * (τ - (-10)))
      (nhdsWithin (-10 : ℝ) (Set.Ioi (-10 : ℝ))) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun τ : ℝ ↦ (1 / 10 : ℝ) * (τ - (-10))) := by fun_prop
      simpa using (hc.tendsto (-10)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hgt : -10 < τ := hτ
      change 0 < (1 / 10 : ℝ) * (τ - (-10))
      linarith
  have hinv : Filter.Tendsto (fun τ : ℝ ↦ ((1 / 10 : ℝ) * (τ - (-10)))⁻¹)
      (nhdsWithin (-10 : ℝ) (Set.Ioi (-10 : ℝ))) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  refine (Filter.Tendsto.pos_mul_atTop hg_pos hg_lim hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hgt : -10 < τ := hτ
  have hpos : 0 < (1 / 10 : ℝ) * (τ - (-10)) := by linarith
  dsimp only [g]
  rw [responsePhi1_def]
  have hnum : (1 : ℝ) + (1 / 10 + (1 / 2 - 1 / 5) * (2 / 5) * 2) * τ =
      1 + (17 / 50 : ℝ) * τ := by ring
  have hden1 : (1 : ℝ) + (1 / 10) * τ = (1 / 10 : ℝ) * (τ - (-10)) := by ring
  have hden2 : (1 : ℝ) + (1 / 10 - (3 / 10) * (1 / 2) - 2 * (2 / 5) * (1 / 5)) * τ =
      1 - (21 / 100 : ℝ) * τ := by ring
  rw [hnum, hden1, hden2, abs_div, abs_mul, abs_of_pos hpos]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem responsePhi1_at_zero_a1_a3 {a₂ E₁ E₂ dim τ : ℝ}
    (hden : 1 - dim * E₂ * a₂ * τ ≠ 0) :
    responsePhi1 0 a₂ 0 E₁ E₂ dim τ = 1 := by
  have hnum : 1 + (0 + (0 - a₂) * E₂ * dim) * τ = 1 - dim * E₂ * a₂ * τ := by ring
  have hden' : (1 + 0 * τ) * (1 + (0 - E₁ * 0 - dim * E₂ * a₂) * τ) =
      1 - dim * E₂ * a₂ * τ := by ring
  rw [responsePhi1, hnum, hden', div_self hden]

/-- Reduced implicit constitutive relation `ε = E₁ T + E₂ (1 + β tr T) (tr T) I`. -/
def SatisfiesReducedImplicitLaw (E₁ E₂ β : ℝ)
    (eps T : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  eps = E₁ • T + (E₂ * (1 + β * Matrix.trace T) * Matrix.trace T) • 1

theorem satisfiesReducedImplicitLaw_iff (E₁ E₂ β : ℝ)
    (eps T : Matrix (Fin d) (Fin d) ℝ) :
    SatisfiesReducedImplicitLaw E₁ E₂ β eps T ↔
      eps = E₁ • T + (E₂ * (1 + β * Matrix.trace T) * Matrix.trace T) • 1 := by
  unfold SatisfiesReducedImplicitLaw; exact Iff.rfl

/-- Denominator `E₁ + dim E₂ (1 + β ξ)` appearing in the reduced nonlinear stress response. -/
def constitutiveDenom (E₁ E₂ dim β ξ : ℝ) : ℝ := E₁ + dim * E₂ * (1 + β * ξ)

theorem constitutiveDenom_def (E₁ E₂ dim β ξ : ℝ) :
    constitutiveDenom E₁ E₂ dim β ξ = E₁ + dim * E₂ * (1 + β * ξ) := by
  unfold constitutiveDenom; rfl

@[simp] theorem constitutiveDenom_zero_beta (E₁ E₂ dim ξ : ℝ) :
    constitutiveDenom E₁ E₂ dim 0 ξ = E₁ + dim * E₂ := by simp [constitutiveDenom]

/-- Volumetric response factor `ψ(δ) = (1 + β δ) / (E₁ + dim E₂ (1 + β δ))`. -/
def volumetricPsi (E₁ E₂ dim β δ : ℝ) : ℝ :=
  (1 + β * δ) / constitutiveDenom E₁ E₂ dim β δ

theorem volumetricPsi_def (E₁ E₂ dim β δ : ℝ) :
    volumetricPsi E₁ E₂ dim β δ = (1 + β * δ) / constitutiveDenom E₁ E₂ dim β δ := by
  unfold volumetricPsi; rfl

/-- Scalar volumetric stress response `h(ξ) = -E₂ (ξ + β ξ²) / (E₁ + dim E₂ (1 + β ξ))`. -/
def scalarVolumetricStress (E₁ E₂ dim β ξ : ℝ) : ℝ :=
  -E₂ * ((ξ + β * ξ ^ 2) / constitutiveDenom E₁ E₂ dim β ξ)

theorem scalarVolumetricStress_def (E₁ E₂ dim β ξ : ℝ) :
    scalarVolumetricStress E₁ E₂ dim β ξ =
      -E₂ * ((ξ + β * ξ ^ 2) / constitutiveDenom E₁ E₂ dim β ξ) := by
  unfold scalarVolumetricStress; rfl

@[simp] theorem scalarVolumetricStress_zero (E₁ E₂ dim β : ℝ) :
    scalarVolumetricStress E₁ E₂ dim β 0 = 0 := by simp [scalarVolumetricStress]

/-- Cauchy stress tensor `T(ε) = (1 / E₁) ε - E₂ ψ(tr ε) (tr ε) I`. -/
def constitutiveStress (E₁ E₂ β : ℝ)
    (eps : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / E₁) • eps -
    (E₂ * volumetricPsi E₁ E₂ (d : ℝ) β (Matrix.trace eps) * Matrix.trace eps) • 1

theorem constitutiveStress_def (E₁ E₂ β : ℝ) (eps : Matrix (Fin d) (Fin d) ℝ) :
    constitutiveStress E₁ E₂ β eps =
      (1 / E₁) • eps -
        (E₂ * volumetricPsi E₁ E₂ (d : ℝ) β (Matrix.trace eps) * Matrix.trace eps) • 1 := by
  unfold constitutiveStress; rfl

@[simp] theorem constitutiveStress_eq_add_scalarVolumetricStress (E₁ E₂ β : ℝ)
    (eps : Matrix (Fin d) (Fin d) ℝ) :
    constitutiveStress E₁ E₂ β eps =
      (1 / E₁) • eps + scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps) • 1 := by
  rw [constitutiveStress, volumetricPsi, scalarVolumetricStress, sub_eq_add_neg, ← neg_smul]
  congr 2; ring

theorem constitutiveStress_isSymm {E₁ E₂ β : ℝ} {eps : Matrix (Fin d) (Fin d) ℝ}
    (heps : eps.IsSymm) : (constitutiveStress E₁ E₂ β eps).IsSymm := by
  simp [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, heps.eq]

theorem constitutiveStress_zero (E₁ E₂ β : ℝ) :
    constitutiveStress E₁ E₂ β (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by simp

theorem constitutiveStress_beta_zero (E₁ E₂ : ℝ) (eps : Matrix (Fin d) (Fin d) ℝ) :
    constitutiveStress E₁ E₂ 0 eps =
      (1 / E₁) • eps - (E₂ / (E₁ + (d : ℝ) * E₂) * Matrix.trace eps) • 1 := by
  rw [constitutiveStress, volumetricPsi, constitutiveDenom_zero_beta, sub_eq_add_neg,
    sub_eq_add_neg, ← neg_smul, ← neg_smul]
  congr 2; ring

/-- Critical volumetric strain singularity `ξ_crit = -(E₁ + dim E₂) / (dim E₂ β)`. -/
def criticalVolumetricStrain (E₁ E₂ dim β : ℝ) : ℝ := -(E₁ + dim * E₂) / (dim * E₂ * β)

theorem criticalVolumetricStrain_def (E₁ E₂ dim β : ℝ) :
    criticalVolumetricStrain E₁ E₂ dim β = -(E₁ + dim * E₂) / (dim * E₂ * β) := by
  unfold criticalVolumetricStrain; rfl

theorem constitutiveDenom_eq_mul_sub {E₁ E₂ dim β ξ : ℝ} (h : dim * E₂ * β ≠ 0) :
    constitutiveDenom E₁ E₂ dim β ξ =
      (dim * E₂ * β) * (ξ - criticalVolumetricStrain E₁ E₂ dim β) := by
  rw [constitutiveDenom, criticalVolumetricStrain, mul_sub, mul_div_cancel₀ _ h]; ring

theorem constitutiveDenom_eq_zero_iff {E₁ E₂ dim β ξ : ℝ} (h : dim * E₂ * β ≠ 0) :
    constitutiveDenom E₁ E₂ dim β ξ = 0 ↔ ξ = criticalVolumetricStrain E₁ E₂ dim β := by
  rw [constitutiveDenom_eq_mul_sub h, mul_eq_zero, sub_eq_zero]
  exact ⟨fun h0 ↦ h0.resolve_left h, fun h0 ↦ Or.inr h0⟩

theorem criticalVolumetricStrain_neg {E₁ E₂ dim β : ℝ}
    (hE₂ : E₂ < 0) (hdim : 0 < dim) (hβ : β < 0) (hBulk : 0 < E₁ + dim * E₂) :
    criticalVolumetricStrain E₁ E₂ dim β < 0 := by
  have hprod : 0 < dim * E₂ * β := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hdim hE₂) hβ
  exact div_neg_of_neg_of_pos (by linarith) hprod

theorem constitutiveDenom_pos_of_gt_criticalVolumetricStrain {E₁ E₂ dim β ξ : ℝ}
    (hE₂ : E₂ < 0) (hdim : 0 < dim) (hβ : β < 0)
    (hξ : criticalVolumetricStrain E₁ E₂ dim β < ξ) :
    0 < constitutiveDenom E₁ E₂ dim β ξ := by
  have hprod : 0 < dim * E₂ * β := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hdim hE₂) hβ
  rw [constitutiveDenom_eq_mul_sub (ne_of_gt hprod)]
  exact mul_pos hprod (sub_pos.mpr hξ)

/-- Exact derivative `h'(ξ)` of the scalar volumetric stress response `h(ξ)`. -/
def scalarVolumetricStressDeriv (E₁ E₂ dim β ξ : ℝ) : ℝ :=
  -E₂ * ((E₁ * (1 + 2 * β * ξ) + dim * E₂ * (1 + β * ξ) ^ 2) /
    (constitutiveDenom E₁ E₂ dim β ξ) ^ 2)

theorem scalarVolumetricStressDeriv_def (E₁ E₂ dim β ξ : ℝ) :
    scalarVolumetricStressDeriv E₁ E₂ dim β ξ =
      -E₂ * ((E₁ * (1 + 2 * β * ξ) + dim * E₂ * (1 + β * ξ) ^ 2) /
        (constitutiveDenom E₁ E₂ dim β ξ) ^ 2) := by
  unfold scalarVolumetricStressDeriv; rfl

@[simp] theorem scalarVolumetricStressDeriv_zero (E₁ E₂ dim β : ℝ) :
    scalarVolumetricStressDeriv E₁ E₂ dim β 0 = -E₂ / (E₁ + dim * E₂) := by
  by_cases hBulk : E₁ + dim * E₂ = 0
  · simp [scalarVolumetricStressDeriv, constitutiveDenom, hBulk]
  · simp only [scalarVolumetricStressDeriv, constitutiveDenom, mul_zero, add_zero, one_pow,
      mul_one]; field_simp [hBulk]

private lemma hasDerivAt_constitutiveDenom (E₁ E₂ dim β ξ : ℝ) :
    HasDerivAt (fun x ↦ constitutiveDenom E₁ E₂ dim β x) (dim * E₂ * β) ξ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ E₁ + dim * E₂ * (1 + β * x)) (dim * E₂ * (β * 1)) ξ :=
    ((((hasDerivAt_id ξ).const_mul β).const_add 1).const_mul (dim * E₂)).const_add E₁
  convert h1 using 1
  · ext x; simp [constitutiveDenom]
  · ring

theorem hasDerivAt_scalarVolumetricStress {E₁ E₂ dim β ξ : ℝ}
    (hD : constitutiveDenom E₁ E₂ dim β ξ ≠ 0) :
    HasDerivAt (fun x ↦ scalarVolumetricStress E₁ E₂ dim β x)
      (scalarVolumetricStressDeriv E₁ E₂ dim β ξ) ξ := by
  have hnum : HasDerivAt (fun x : ℝ ↦ x + β * x ^ 2) (1 + β * ((2 : ℕ) * ξ ^ (2 - 1))) ξ :=
    (hasDerivAt_id ξ).add ((hasDerivAt_pow 2 ξ).const_mul β)
  have hdiv : HasDerivAt (fun x ↦ (x + β * x ^ 2) / constitutiveDenom E₁ E₂ dim β x)
      (((1 + β * ((2 : ℕ) * ξ ^ (2 - 1))) * constitutiveDenom E₁ E₂ dim β ξ -
        (ξ + β * ξ ^ 2) * (dim * E₂ * β)) / (constitutiveDenom E₁ E₂ dim β ξ) ^ 2) ξ :=
    hnum.div (hasDerivAt_constitutiveDenom E₁ E₂ dim β ξ) hD
  convert hdiv.const_mul (-E₂) using 1
  · rfl
  · unfold scalarVolumetricStressDeriv constitutiveDenom; norm_num; left; ring

private lemma hasDerivAt_log_abs {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y ↦ Real.log |y|) x⁻¹ x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · convert (hasDerivAt_abs_neg hneg).log (abs_ne_zero.mpr hx) using 1
    rw [abs_of_neg hneg]; field_simp [hx]
  · convert (hasDerivAt_abs_pos hpos).log (abs_ne_zero.mpr hx) using 1
    rw [abs_of_pos hpos]; field_simp [hx]

/-- Zero-strain-normalized volumetric strain energy potential `W_vol(ξ)` satisfying `W_vol(0) = 0`
and `W_vol'(ξ) = h(ξ)` (`hp_DDM_draft.tex`, Eq. (12)). -/
def strainEnergyPotential (E₁ E₂ dim β ξ : ℝ) : ℝ :=
  if β = 0 then -(E₂ / (2 * (E₁ + dim * E₂))) * ξ ^ 2
  else -(ξ ^ 2 / (2 * dim)) + E₁ / (dim ^ 2 * E₂ * β) * ξ -
    E₁ * (E₁ + dim * E₂) / (dim ^ 3 * E₂ ^ 2 * β ^ 2) *
      (Real.log |constitutiveDenom E₁ E₂ dim β ξ| - Real.log |E₁ + dim * E₂|)

theorem strainEnergyPotential_def (E₁ E₂ dim β ξ : ℝ) :
    strainEnergyPotential E₁ E₂ dim β ξ =
      if β = 0 then -(E₂ / (2 * (E₁ + dim * E₂))) * ξ ^ 2
      else -(ξ ^ 2 / (2 * dim)) + E₁ / (dim ^ 2 * E₂ * β) * ξ -
        E₁ * (E₁ + dim * E₂) / (dim ^ 3 * E₂ ^ 2 * β ^ 2) *
          (Real.log |constitutiveDenom E₁ E₂ dim β ξ| - Real.log |E₁ + dim * E₂|) := by
  unfold strainEnergyPotential; rfl

@[simp] theorem strainEnergyPotential_zero (E₁ E₂ dim β : ℝ) :
    strainEnergyPotential E₁ E₂ dim β 0 = 0 := by
  by_cases hβ : β = 0
  · simp [strainEnergyPotential, hβ]
  · simp [strainEnergyPotential, hβ, constitutiveDenom]

theorem hasDerivAt_strainEnergyPotential {E₁ E₂ dim β ξ : ℝ}
    (hdim : dim ≠ 0) (hE₂ : E₂ ≠ 0) (hD : constitutiveDenom E₁ E₂ dim β ξ ≠ 0) :
    HasDerivAt (fun x ↦ strainEnergyPotential E₁ E₂ dim β x)
      (scalarVolumetricStress E₁ E₂ dim β ξ) ξ := by
  by_cases hβ : β = 0
  · subst hβ
    have hBulk : E₁ + dim * E₂ ≠ 0 := by simpa using hD
    have hfn : (fun x ↦ strainEnergyPotential E₁ E₂ dim 0 x) =
        fun x ↦ -(E₂ / (2 * (E₁ + dim * E₂))) * x ^ 2 := by
      ext x; simp [strainEnergyPotential]
    rw [hfn]
    convert (hasDerivAt_pow 2 ξ).const_mul (-(E₂ / (2 * (E₁ + dim * E₂)))) using 1
    simp only [scalarVolumetricStress, constitutiveDenom_zero_beta, zero_mul, add_zero]
    norm_num; field_simp [hBulk]
  · have hfn : (fun x ↦ strainEnergyPotential E₁ E₂ dim β x) = fun x ↦
        -(x ^ 2 / (2 * dim)) + E₁ / (dim ^ 2 * E₂ * β) * x -
          E₁ * (E₁ + dim * E₂) / (dim ^ 3 * E₂ ^ 2 * β ^ 2) *
            (Real.log |constitutiveDenom E₁ E₂ dim β x| - Real.log |E₁ + dim * E₂|) := by
      ext x; simp [strainEnergyPotential, hβ]
    rw [hfn]
    have hq : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / (2 * dim))) (-(ξ / dim)) ξ := by
      convert ((hasDerivAt_pow 2 ξ).div_const (2 * dim)).neg using 1
      norm_num; field_simp [hdim]
    have hl : HasDerivAt (fun x : ℝ ↦ E₁ / (dim ^ 2 * E₂ * β) * x)
        (E₁ / (dim ^ 2 * E₂ * β)) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (E₁ / (dim ^ 2 * E₂ * β))
    have hlogD : HasDerivAt
        (fun x : ℝ ↦ Real.log |constitutiveDenom E₁ E₂ dim β x| - Real.log |E₁ + dim * E₂|)
        ((constitutiveDenom E₁ E₂ dim β ξ)⁻¹ * (dim * E₂ * β)) ξ := by
      simpa using (HasDerivAt.comp ξ (hasDerivAt_log_abs hD)
        (hasDerivAt_constitutiveDenom E₁ E₂ dim β ξ)).sub_const (Real.log |E₁ + dim * E₂|)
    convert (hq.add hl).sub (hlogD.const_mul _) using 1
    unfold scalarVolumetricStress constitutiveDenom
    have hD1 : E₁ + dim * E₂ * (1 + β * ξ) ≠ 0 := hD
    have hK : dim ^ 3 * E₂ ^ 2 * β ^ 2 * (E₁ + dim * E₂ * (1 + β * ξ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hdim) (pow_ne_zero 2 hE₂))
        (pow_ne_zero 2 hβ)) hD1
    apply mul_right_cancel₀ hK
    have ha : -(ξ / dim) * (dim ^ 3 * E₂ ^ 2 * β ^ 2 * (E₁ + dim * E₂ * (1 + β * ξ))) =
        -ξ * dim ^ 2 * E₂ ^ 2 * β ^ 2 * (E₁ + dim * E₂ * (1 + β * ξ)) := by
      have : -(ξ / dim) * dim = -ξ := by rw [neg_mul, div_mul_cancel₀ _ hdim]
      calc -(ξ / dim) * (dim ^ 3 * E₂ ^ 2 * β ^ 2 * (E₁ + dim * E₂ * (1 + β * ξ))) =
          (-(ξ / dim) * dim) * (dim ^ 2 * E₂ ^ 2 * β ^ 2 * (E₁ + dim * E₂ * (1 + β * ξ))) := by ring
        _ = -ξ * dim ^ 2 * E₂ ^ 2 * β ^ 2 * (E₁ + dim * E₂ * (1 + β * ξ)) := by rw [this]; ring
    have hb : E₁ / (dim ^ 2 * E₂ * β) *
        (dim ^ 3 * E₂ ^ 2 * β ^ 2 * (E₁ + dim * E₂ * (1 + β * ξ))) =
        E₁ * dim * E₂ * β * (E₁ + dim * E₂ * (1 + β * ξ)) := by
      have hden : dim ^ 2 * E₂ * β ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hdim) hE₂) hβ
      calc E₁ / (dim ^ 2 * E₂ * β) * (dim ^ 3 * E₂ ^ 2 * β ^ 2 * (E₁ + dim * E₂ * (1 + β * ξ))) =
          (E₁ / (dim ^ 2 * E₂ * β) * (dim ^ 2 * E₂ * β)) *
            (dim * E₂ * β * (E₁ + dim * E₂ * (1 + β * ξ))) := by ring
        _ = E₁ * dim * E₂ * β * (E₁ + dim * E₂ * (1 + β * ξ)) := by
          rw [div_mul_cancel₀ _ hden]; ring
    have hc : E₁ * (E₁ + dim * E₂) / (dim ^ 3 * E₂ ^ 2 * β ^ 2) *
        ((E₁ + dim * E₂ * (1 + β * ξ))⁻¹ * (dim * E₂ * β)) *
        (dim ^ 3 * E₂ ^ 2 * β ^ 2 * (E₁ + dim * E₂ * (1 + β * ξ))) =
        E₁ * (E₁ + dim * E₂) * dim * E₂ * β := by
      have hden : dim ^ 3 * E₂ ^ 2 * β ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hdim) (pow_ne_zero 2 hE₂)) (pow_ne_zero 2 hβ)
      calc E₁ * (E₁ + dim * E₂) / (dim ^ 3 * E₂ ^ 2 * β ^ 2) *
          ((E₁ + dim * E₂ * (1 + β * ξ))⁻¹ * (dim * E₂ * β)) *
          (dim ^ 3 * E₂ ^ 2 * β ^ 2 * (E₁ + dim * E₂ * (1 + β * ξ))) =
          (E₁ * (E₁ + dim * E₂) / (dim ^ 3 * E₂ ^ 2 * β ^ 2) * (dim ^ 3 * E₂ ^ 2 * β ^ 2)) *
            ((E₁ + dim * E₂ * (1 + β * ξ))⁻¹ * (E₁ + dim * E₂ * (1 + β * ξ))) *
            (dim * E₂ * β) := by ring
        _ = E₁ * (E₁ + dim * E₂) * dim * E₂ * β := by
          rw [div_mul_cancel₀ _ hden, inv_mul_cancel₀ hD1]; ring
    have hrhs : -E₂ * ((ξ + β * ξ ^ 2) / (E₁ + dim * E₂ * (1 + β * ξ))) *
        (dim ^ 3 * E₂ ^ 2 * β ^ 2 * (E₁ + dim * E₂ * (1 + β * ξ))) =
        -E₂ * (ξ + β * ξ ^ 2) * dim ^ 3 * E₂ ^ 2 * β ^ 2 := by
      calc -E₂ * ((ξ + β * ξ ^ 2) / (E₁ + dim * E₂ * (1 + β * ξ))) *
          (dim ^ 3 * E₂ ^ 2 * β ^ 2 * (E₁ + dim * E₂ * (1 + β * ξ))) =
          -E₂ * ((ξ + β * ξ ^ 2) / (E₁ + dim * E₂ * (1 + β * ξ)) *
            (E₁ + dim * E₂ * (1 + β * ξ))) * (dim ^ 3 * E₂ ^ 2 * β ^ 2) := by ring
        _ = -E₂ * (ξ + β * ξ ^ 2) * dim ^ 3 * E₂ ^ 2 * β ^ 2 := by rw [div_mul_cancel₀ _ hD1]; ring
    rw [sub_mul, add_mul, ha, hb, hc, hrhs]; ring

/-- Total hyperelastic strain energy density `W(ε) = (1 / (2 E₁)) (ε : ε) + W_vol(tr ε)`. -/
def strainEnergyDensity (E₁ E₂ β : ℝ) (eps : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / (2 * E₁)) * frobeniusNormSq eps +
    strainEnergyPotential E₁ E₂ (d : ℝ) β (Matrix.trace eps)

theorem strainEnergyDensity_def (E₁ E₂ β : ℝ) (eps : Matrix (Fin d) (Fin d) ℝ) :
    strainEnergyDensity E₁ E₂ β eps =
      (1 / (2 * E₁)) * frobeniusNormSq eps +
        strainEnergyPotential E₁ E₂ (d : ℝ) β (Matrix.trace eps) := by
  unfold strainEnergyDensity; rfl

@[simp] theorem strainEnergyDensity_zero (E₁ E₂ β : ℝ) :
    strainEnergyDensity E₁ E₂ β (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [strainEnergyDensity, frobeniusNormSq]

theorem hasDerivAt_strainEnergyDensity_line {E₁ E₂ β : ℝ} (hd : 0 < d) (hE₁ : E₁ ≠ 0)
    (hE₂ : E₂ ≠ 0) {eps eta : Matrix (Fin d) (Fin d) ℝ}
    (hD : constitutiveDenom E₁ E₂ (d : ℝ) β (Matrix.trace eps) ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ strainEnergyDensity E₁ E₂ β (eps + t • eta))
      (frobeniusInner (constitutiveStress E₁ E₂ β eps) eta) 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hnorm : ∀ t : ℝ, frobeniusNormSq (eps + t • eta) =
      frobeniusNormSq eps + 2 * frobeniusInner eps eta * t + frobeniusNormSq eta * t ^ 2 := by
    intro t; rw [frobeniusNormSq_add, frobeniusInner_smul_right]
    simp only [frobeniusNormSq, frobeniusInner_smul_left, frobeniusInner_smul_right]; ring
  have hquad : HasDerivAt (fun t : ℝ ↦ (1 / (2 * E₁)) * frobeniusNormSq (eps + t • eta))
      ((1 / E₁) * frobeniusInner eps eta) 0 := by
    simp_rw [hnorm]
    have hpoly : HasDerivAt (fun t : ℝ ↦
        frobeniusNormSq eps + 2 * frobeniusInner eps eta * t + frobeniusNormSq eta * t ^ 2)
        (2 * frobeniusInner eps eta * 1 +
          frobeniusNormSq eta * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul (2 * frobeniusInner eps eta)).const_add
        (frobeniusNormSq eps)).add ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (frobeniusNormSq eta))
    convert hpoly.const_mul (1 / (2 * E₁)) using 1; norm_num; field_simp [hE₁]
  have htr : (fun t : ℝ ↦ Matrix.trace (eps + t • eta)) =
      fun t : ℝ ↦ Matrix.trace eps + Matrix.trace eta * t := by
    ext t; simp [Matrix.trace_add, Matrix.trace_smul, mul_comm]
  have htrDeriv : HasDerivAt (fun t : ℝ ↦ Matrix.trace (eps + t • eta))
      (Matrix.trace eta) 0 := by
    rw [htr]
    convert ((hasDerivAt_id (0 : ℝ)).const_mul (Matrix.trace eta)).const_add
      (Matrix.trace eps) using 1
    · rfl
    · ring
  have hD0 : constitutiveDenom E₁ E₂ (d : ℝ) β (Matrix.trace (eps + (0 : ℝ) • eta)) ≠ 0 := by
    simpa using hD
  have hvol : HasDerivAt
      (fun t : ℝ ↦ strainEnergyPotential E₁ E₂ (d : ℝ) β (Matrix.trace (eps + t • eta)))
      (scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps) * Matrix.trace eta) 0 := by
    simpa [Function.comp_def] using
      HasDerivAt.comp (0 : ℝ) (hasDerivAt_strainEnergyPotential hd0 hE₂ hD0) htrDeriv
  have hsum : HasDerivAt (fun t : ℝ ↦ (1 / (2 * E₁)) * frobeniusNormSq (eps + t • eta) +
      strainEnergyPotential E₁ E₂ (d : ℝ) β (Matrix.trace (eps + t • eta)))
      ((1 / E₁) * frobeniusInner eps eta +
        scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps) * Matrix.trace eta) 0 :=
    hquad.add hvol
  convert hsum using 1
  · rfl
  · rw [constitutiveStress_eq_add_scalarVolumetricStress, frobeniusInner_add_left,
      frobeniusInner_smul_left, frobeniusInner_smul_left, frobeniusInner_one_left]

/-- Exact rational decomposition of the effective volumetric tangent modulus
`1 / E₁ + dim * h'(ξ) = (1 - E₁) / E₁ + E₁ * (E₁ + dim * E₂) / D(ξ) ^ 2`. -/
theorem one_div_add_dim_mul_scalarVolumetricStressDeriv {E₁ E₂ dim β ξ : ℝ}
    (hE₁ : E₁ ≠ 0) (hD : constitutiveDenom E₁ E₂ dim β ξ ≠ 0) :
    1 / E₁ + dim * scalarVolumetricStressDeriv E₁ E₂ dim β ξ =
      (1 - E₁) / E₁ + E₁ * (E₁ + dim * E₂) / (constitutiveDenom E₁ E₂ dim β ξ) ^ 2 := by
  rw [scalarVolumetricStressDeriv_def, constitutiveDenom_def]
  rw [constitutiveDenom_def] at hD
  have hD2 : (E₁ + dim * E₂ * (1 + β * ξ)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  field_simp [hE₁, hD2]; ring

private lemma abs_le_max_abs_of_mem_Icc {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    |x| ≤ max |a| |b| :=
  abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
    le_trans hx.2 (le_trans (le_abs_self b) (le_max_right |a| |b|))⟩

/-- Uniform pointwise bound on `|scalarVolumetricStress E₁ E₂ dim β ξ|` over any closed strain
interval `[ξMin, ξMax]` where the constitutive denominator is bounded below by `DMin > 0`. -/
theorem abs_scalarVolumetricStress_le {E₁ E₂ dim β ξMin ξMax DMin ξ : ℝ}
    (hDMin : 0 < DMin) (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ dim β t)
    (hξ : ξ ∈ Set.Icc ξMin ξMax) :
    |scalarVolumetricStress E₁ E₂ dim β ξ| ≤
      |E₂| * ((max |ξMin| |ξMax| + |β| * (max |ξMin| |ξMax|) ^ 2) / DMin) := by
  set R : ℝ := max |ξMin| |ξMax|
  have hξ_abs : |ξ| ≤ R := abs_le_max_abs_of_mem_Icc hξ
  have hR_nonneg : 0 ≤ R := le_trans (abs_nonneg ξ) hξ_abs
  have hD_pos : 0 < constitutiveDenom E₁ E₂ dim β ξ := lt_of_lt_of_le hDMin (hDen ξ hξ)
  rw [scalarVolumetricStress_def, abs_mul, abs_neg, abs_div, abs_of_pos hD_pos]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg E₂)
  have hnum : |ξ + β * ξ ^ 2| ≤ R + |β| * R ^ 2 := by
    calc |ξ + β * ξ ^ 2| ≤ |ξ| + |β * ξ ^ 2| := abs_add_le _ _
      _ = |ξ| + |β| * |ξ| ^ 2 := by rw [abs_mul, abs_pow]
      _ ≤ R + |β| * R ^ 2 := add_le_add hξ_abs
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg ξ) hξ_abs 2) (abs_nonneg β))
  exact div_le_div₀ (by positivity) hnum hDMin (hDen ξ hξ)

/-- Uniform pointwise bound on `|scalarVolumetricStressDeriv E₁ E₂ dim β ξ|` over any closed
strain interval `[ξMin, ξMax]` where `0 < DMin ≤ constitutiveDenom E₁ E₂ dim β t`. -/
theorem abs_scalarVolumetricStressDeriv_le {E₁ E₂ dim β ξMin ξMax DMin ξ : ℝ}
    (hDMin : 0 < DMin) (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ dim β t)
    (hξ : ξ ∈ Set.Icc ξMin ξMax) :
    |scalarVolumetricStressDeriv E₁ E₂ dim β ξ| ≤
      |E₂| * ((|E₁| * (1 + 2 * |β| * max |ξMin| |ξMax|) +
        |dim| * |E₂| * (1 + |β| * max |ξMin| |ξMax|) ^ 2) / DMin ^ 2) := by
  set R : ℝ := max |ξMin| |ξMax|
  have hξ_abs : |ξ| ≤ R := abs_le_max_abs_of_mem_Icc hξ
  have hR_nonneg : 0 ≤ R := le_trans (abs_nonneg ξ) hξ_abs
  have hD_pos : 0 < constitutiveDenom E₁ E₂ dim β ξ := lt_of_lt_of_le hDMin (hDen ξ hξ)
  rw [scalarVolumetricStressDeriv_def, abs_mul, abs_neg, abs_div, abs_pow, abs_of_pos hD_pos]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg E₂)
  have h1 : |1 + 2 * β * ξ| ≤ 1 + 2 * |β| * R := by
    calc |1 + 2 * β * ξ| ≤ |(1 : ℝ)| + |2 * β * ξ| := abs_add_le _ _
      _ = 1 + 2 * |β| * |ξ| := by
          rw [abs_one, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 1 + 2 * |β| * R := by nlinarith [abs_nonneg β]
  have h2 : |1 + β * ξ| ≤ 1 + |β| * R := by
    calc |1 + β * ξ| ≤ |(1 : ℝ)| + |β * ξ| := abs_add_le _ _
      _ = 1 + |β| * |ξ| := by rw [abs_one, abs_mul]
      _ ≤ 1 + |β| * R := by nlinarith [abs_nonneg β]
  have hnum : |E₁ * (1 + 2 * β * ξ) + dim * E₂ * (1 + β * ξ) ^ 2| ≤
      |E₁| * (1 + 2 * |β| * R) + |dim| * |E₂| * (1 + |β| * R) ^ 2 := by
    calc |E₁ * (1 + 2 * β * ξ) + dim * E₂ * (1 + β * ξ) ^ 2|
        ≤ |E₁ * (1 + 2 * β * ξ)| + |dim * E₂ * (1 + β * ξ) ^ 2| := abs_add_le _ _
      _ = |E₁| * |1 + 2 * β * ξ| + |dim| * |E₂| * |1 + β * ξ| ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_pow]
      _ ≤ |E₁| * (1 + 2 * |β| * R) + |dim| * |E₂| * (1 + |β| * R) ^ 2 := by
          have h1' := mul_le_mul_of_nonneg_left h1 (abs_nonneg E₁)
          have h2' := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) h2 2) (mul_nonneg (abs_nonneg dim) (abs_nonneg E₂))
          linarith
  exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hDMin)
    (pow_le_pow_left₀ hDMin.le (hDen ξ hξ) 2)

/-- Two-sided elliptic bounds on the effective volumetric modulus `1 / E₁ + dim * h'(ξ)` when
`0 < E₁`, `0 < E₁ + dim * E₂`, and `0 < DMin ≤ constitutiveDenom E₁ E₂ dim β ξ ≤ DMax`. -/
theorem one_div_add_dim_mul_scalarVolumetricStressDeriv_bounds
    {E₁ E₂ dim β ξMin ξMax DMin DMax ξ : ℝ}
    (hE₁ : 0 < E₁) (hBulk : 0 < E₁ + dim * E₂) (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax,
      DMin ≤ constitutiveDenom E₁ E₂ dim β t ∧ constitutiveDenom E₁ E₂ dim β t ≤ DMax)
    (hξ : ξ ∈ Set.Icc ξMin ξMax) :
    (1 - E₁) / E₁ + E₁ * (E₁ + dim * E₂) / DMax ^ 2 ≤
        1 / E₁ + dim * scalarVolumetricStressDeriv E₁ E₂ dim β ξ ∧
      1 / E₁ + dim * scalarVolumetricStressDeriv E₁ E₂ dim β ξ ≤
        (1 - E₁) / E₁ + E₁ * (E₁ + dim * E₂) / DMin ^ 2 := by
  obtain ⟨hlo, hhi⟩ := hDen ξ hξ
  have hD_pos : 0 < constitutiveDenom E₁ E₂ dim β ξ := lt_of_lt_of_le hDMin hlo
  rw [one_div_add_dim_mul_scalarVolumetricStressDeriv hE₁.ne' hD_pos.ne']
  have hnum_nonneg : 0 ≤ E₁ * (E₁ + dim * E₂) := mul_nonneg hE₁.le hBulk.le
  refine ⟨add_le_add le_rfl ?_, add_le_add le_rfl ?_⟩
  · exact div_le_div_of_nonneg_left hnum_nonneg (sq_pos_of_pos hD_pos)
      (pow_le_pow_left₀ hD_pos.le hhi 2)
  · exact div_le_div_of_nonneg_left hnum_nonneg (sq_pos_of_pos hDMin)
      (pow_le_pow_left₀ hDMin.le hlo 2)

/-- In the physical softening regime `E₂ < 0`, `β < 0`, `0 < dim`, any closed strain interval
`[ξMin, ξMax]` strictly above the negative critical strain `criticalVolumetricStrain` has strictly
positive constitutive denominator bounded between its endpoint values. -/
theorem constitutiveDenom_mem_Icc_of_gt_criticalVolumetricStrain
    {E₁ E₂ dim β ξMin ξMax ξ : ℝ} (hE₂ : E₂ < 0) (hdim : 0 < dim) (hβ : β < 0)
    (hcrit : criticalVolumetricStrain E₁ E₂ dim β < ξMin) (hξ : ξ ∈ Set.Icc ξMin ξMax) :
    0 < constitutiveDenom E₁ E₂ dim β ξMin ∧
      constitutiveDenom E₁ E₂ dim β ξMin ≤ constitutiveDenom E₁ E₂ dim β ξ ∧
      constitutiveDenom E₁ E₂ dim β ξ ≤ constitutiveDenom E₁ E₂ dim β ξMax := by
  have hprod : 0 < dim * E₂ * β := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hdim hE₂) hβ
  refine ⟨constitutiveDenom_pos_of_gt_criticalVolumetricStrain hE₂ hdim hβ hcrit, ?_, ?_⟩
  · rw [constitutiveDenom_def, constitutiveDenom_def]; nlinarith [hξ.1]
  · rw [constitutiveDenom_def, constitutiveDenom_def]; nlinarith [hξ.2]

end ImplicitAndHyperelasticConstitutive

end Papers.arxiv_2512_21443
