module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo G. de Diego, Georg Stadler,
   "Learning parameter-dependent shear viscosity from data, with application to sea and land
   ice", arXiv:2511.10452, https://arxiv.org/abs/2511.10452. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.PlaneVoigt
public import PaperLib.Analysis.Elasticity.TensorInvariants
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Isotropic Rheology and Thermodynamic Dissipativity

Formalization of Section 2 and Subsection 2.1 of Gonzalo G. de Diego and Georg Stadler,
*"Learning parameter-dependent shear viscosity from data, with application to sea and land ice"*,
`arXiv:2511.10452`, under standard Lean axioms.

## Main declarations

- **2D continuum kinematics and symmetric tensor invariants**:
  `VelocityField2`, `velocityGrad2`, `divergence2`, `strainRate2`, `deviatoric2`,
  `devStrainRate2`, `tensorHalfNorm2`, `principalInvariants2`, `doubleContract2`,
  `canonicalSymm2`, `canonicalVelocity2`, `isSymm_strainRate2`,
  `trace_strainRate2_eq_divergence2`, `deviatoric2_eq_deviatoric`,
  `deviatoric2_conj_orthogonal`, `tensorHalfNorm2_deviatoric2_of_isSymm`,
  `principalInvariants2_conj_orthogonal`, `principalInvariants2_surjective_symm`,
  `principalInvariants2_surjective_velocity`, `doubleContract2_self_eq_two_mul_tensorHalfNorm2_sq`,
  and `doubleContract2_deviatoric2_self`.
- **Isotropic 2D rheology representation theorem (Gurtin [1982, §37])**:
  `IsSymmConstitutive2`, `IsIsotropic2`, `cauchyStress2`, `isotropicModel2`,
  `isIsotropic2_iff_exists_psi`, `isotropicModel2_eq_iff`,
  `isotropicModel2_zero_eq_zero_iff`, `newtonianModel2`,
  `newtonianModel2_eq_applyMatrix_isotropicElasticity`, `isLinear_isIsotropic2_iff`,
  `linearMap_isIsotropic2_iff`, `isLinear_isotropicModel2_iff`, and
  `isLinear_isotropicModel2_psi_iff`.
- **Thermodynamic dissipativity and statement discrepancy analysis**:
  `dissipation_isotropicModel2_eq`, `dissipation_isotropicModel2_strainRate2_eq`,
  `dissipation_nonneg_of_psi_nonneg`, `psi1_zero_shear_nonneg_of_forall_dissipative`,
  `psi2_incompressible_nonneg_of_forall_dissipative`, `dissipation_decoupled_iff`,
  `dissipation_decoupled_continuous_iff`, `psi2_nonneg_of_convex_potential`,
  `dissipation_eq298_factor_two_counterexample`, `dissipation_coupled_eq304_counterexample`, and
  `dissipation_coupled_psi2_neg_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2511.10452`), Section 2 and Subsection 2.1
  (lines 154–252 and 289–306):
  - Strain-rate tensor `\bD\bu`, trace `\tr \bD\bu = \nabla\cdot\bu`, deviatoric part `\dev \bA`,
    `|\bA|^2 = 1/2 \tr(\bA^2)`, and principal invariants `\iota_{\bA} = (\tr \bA, |\dev \bA|)`
    (lines 169–241).
  - Cauchy stress `\bsigma = -p \bI + \Cc(\bD\bu)`, equilibrium condition `\Cc(0) = 0`, orthogonal
    isotropy `\Cc(\bO \bA \bO^\top) = \bO \Cc(\bA) \bO^\top`, and 2D representation
    `\Cc(\bA) = \psi_1(\iota_{\bA}) \bI + \psi_2(\iota_{\bA}) \dev \bA` citing Gurtin [1982,
    Section 37] (lines 179–244).
  - Compressible Newtonian fluid characterization `\bsigma = -p \bI + \zeta (\tr \bD\bu)\bI + 2\eta
    \bS\bu` (lines 245–251).
  - Dissipative stress condition `\Cc(\bD\bu) : \bD\bu \ge 0` and its invariant decompositions
    (lines 289–306).

## Formalization Notes

Two exact mathematical discrepancies in the compiled invariant dissipation formulas of Subsection
2.1 are formalized:
1. Under the paper's norm convention `|B|^2 = (1 / 2) tr(B^2)` and representation
   `C(A) = \psi_1(\iota_A) I + \psi_2(\iota_A) dev(A)`, the true contraction is
   `C(Du) : Du = \psi_1(\iota_{Du}) (\nabla \cdot u) + 2 \psi_2(\iota_{Du}) |Su|^2`, whereas the
   compiled inequality omits the factor of `2`. `dissipation_eq298_factor_two_counterexample`
   exhibits `C^\infty` linear velocity fields and smooth constitutive coefficients where the two
   expressions have opposite signs.
2. When `\psi_1` and `\psi_2` depend jointly on both invariants `(\tr Du, |Su|)`, universal
   dissipativity `C(Du) : Du \ge 0` (even together with `\Cc(0) = 0` and a `C^\infty` strictly
   convex potential `j` satisfying the gradient equations) does not imply `\psi_1(\iota_{Du})
   (\nabla \cdot u) \ge 0` (`dissipation_coupled_eq304_counterexample`), and without a convex
   potential it does not imply `\psi_2(\iota_{Du}) \ge 0` either
   (`dissipation_coupled_psi2_neg_counterexample`). The claimed equivalence holds on the decoupled
   axes `s = 0` and `t = 0` and globally when `\psi_1` depends only on `\tr Du` and `\psi_2` only
   on `|Su|` (`dissipation_decoupled_iff`), while `\psi_2(t, s) \ge 0` for `s > 0` does follow
   from convexity of `j(t, \cdot)` (`psi2_nonneg_of_convex_potential`).
-/

@[expose] public section

namespace Papers.arxiv_2511_10452

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. 2D Continuum Kinematics and Symmetric Tensor Invariants -/

section Kinematics2D

/-- Planar Eulerian velocity field on two-dimensional Euclidean space. -/
abbrev VelocityField2 := EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)

/-- Spatial velocity gradient matrix `∇u(x)` in the standard orthonormal coordinates of `ℝ²`. -/
noncomputable def velocityGrad2 (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.deformationMatrix u x

theorem velocityGrad2_def (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) :
    velocityGrad2 u x = Matrix.deformationMatrix u x := rfl

theorem velocityGrad2_eq_toEuclideanLin_symm (u : VelocityField2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    velocityGrad2 u x =
      Matrix.toEuclideanLin.symm
        ((fderiv ℝ u x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) :=
  Matrix.deformationMatrix_def u x

@[simp, grind =]
theorem velocityGrad2_apply (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    velocityGrad2 u x i j = fderiv ℝ u x (EuclideanSpace.single j 1) i := by
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
    (Matrix.deformationMatrix_mulVec u x (EuclideanSpace.single j 1))
  fin_cases j <;>
    simpa [velocityGrad2_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, PiLp.ofLp_single] using h

theorem velocityGrad2_eq_toMatrix (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) :
    velocityGrad2 u x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        ((fderiv ℝ u x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) := by
  ext i j; simp [velocityGrad2_apply, LinearMap.toMatrix_apply]

/-- For a differentiable velocity field, each entry of `velocityGrad2 u x` equals the partial
directional derivative of the `i`-th velocity component along the `j`-th standard basis vector. -/
theorem velocityGrad2_apply_eq_fderiv_coord {u : VelocityField2}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u x) (i j : Fin 2) :
    velocityGrad2 u x i j = fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) := by
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) (u x) :=
    PiLp.hasFDerivAt_apply 2 (u x) i
  have hf : fderiv ℝ (fun y ↦ u y i) x =
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).comp (fderiv ℝ u x) :=
    (hproj.comp x hu.hasFDerivAt).fderiv
  rw [velocityGrad2_apply, hf]; rfl

@[simp, grind =] theorem velocityGrad2_zero (x : EuclideanSpace ℝ (Fin 2)) :
    velocityGrad2 (0 : VelocityField2) x = 0 := by ext i j; simp
theorem velocityGrad2_const (c x : EuclideanSpace ℝ (Fin 2)) :
    velocityGrad2 (fun _ ↦ c) x = 0 := by ext i j; simp
theorem velocityGrad2_affine (A : Matrix (Fin 2) (Fin 2) ℝ) (c x : EuclideanSpace ℝ (Fin 2)) :
    velocityGrad2 (fun y ↦ A.toEuclideanLin y + c) x = A :=
  Matrix.deformationMatrix_affine A c x
@[simp, grind =] theorem velocityGrad2_toEuclideanLin (A : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : velocityGrad2 (fun y ↦ A.toEuclideanLin y) x = A := by
  simpa only [add_zero] using velocityGrad2_affine A 0 x

theorem contDiff_toEuclideanLin (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ A.toEuclideanLin y) := by
  change ContDiff ℝ ⊤ ⇑(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A)
  exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A).contDiff

theorem differentiable_toEuclideanLin (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ A.toEuclideanLin y) :=
  (contDiff_toEuclideanLin A).differentiable (by simp)

/-- Spatial divergence `∇ · u = tr(∇u)` of a 2D velocity field. -/
noncomputable def divergence2 (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (velocityGrad2 u x).trace

theorem divergence2_def (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) :
    divergence2 u x = (velocityGrad2 u x).trace := rfl
theorem divergence2_eq_sum (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) :
    divergence2 u x = velocityGrad2 u x 0 0 + velocityGrad2 u x 1 1 := by
  simp [divergence2_def, Matrix.trace, Fin.sum_univ_two]
theorem divergence2_eq_partial_sum {u : VelocityField2} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) :
    divergence2 u x =
      fderiv ℝ (fun y ↦ u y 0) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ u y 1) x (EuclideanSpace.single 1 1) := by
  rw [divergence2_eq_sum, velocityGrad2_apply_eq_fderiv_coord hu 0 0,
    velocityGrad2_apply_eq_fderiv_coord hu 1 1]
@[simp, grind =] theorem divergence2_toEuclideanLin (A : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : divergence2 (fun y ↦ A.toEuclideanLin y) x = A.trace := by
  rw [divergence2_def, velocityGrad2_toEuclideanLin]

/-- Symmetric Eulerian strain-rate tensor `(1 / 2) (∇u + ∇uᵀ)`. -/
noncomputable def strainRate2 (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.infinitesimalStrain (velocityGrad2 u x)

theorem strainRate2_def (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) :
    strainRate2 u x = (1 / 2 : ℝ) • (velocityGrad2 u x + (velocityGrad2 u x)ᵀ) :=
  Matrix.infinitesimalStrain_def (velocityGrad2 u x)
theorem strainRate2_eq_infinitesimalStrain (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) :
    strainRate2 u x = Matrix.infinitesimalStrain (velocityGrad2 u x) := rfl
@[simp, grind =] theorem strainRate2_apply (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2))
    (i j : Fin 2) :
    strainRate2 u x i j = (1 / 2 : ℝ) * (velocityGrad2 u x i j + velocityGrad2 u x j i) :=
  Matrix.infinitesimalStrain_apply (velocityGrad2 u x) i j

/-- The strain-rate tensor `strainRate2 u x` is symmetric. -/
theorem isSymm_strainRate2 (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) :
    (strainRate2 u x).IsSymm := Matrix.isSymm_infinitesimalStrain (velocityGrad2 u x)
theorem strainRate2_mem_symmMatrix2 (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) :
    strainRate2 u x ∈ Elasticity.SymmMatrix2 :=
  Elasticity.mem_symmMatrix2_iff.mpr (isSymm_strainRate2 u x)

/-- Trace of the strain-rate tensor equals the spatial divergence. -/
@[simp, grind =] theorem trace_strainRate2_eq_divergence2 (u : VelocityField2)
    (x : EuclideanSpace ℝ (Fin 2)) : (strainRate2 u x).trace = divergence2 u x :=
  Matrix.trace_infinitesimalStrain (velocityGrad2 u x)
theorem strainRate2_toEuclideanLin (A : Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    strainRate2 (fun y ↦ A.toEuclideanLin y) x = Matrix.infinitesimalStrain A := by
  rw [strainRate2_eq_infinitesimalStrain, velocityGrad2_toEuclideanLin]
theorem strainRate2_toEuclideanLin_of_isSymm {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (x : EuclideanSpace ℝ (Fin 2)) : strainRate2 (fun y ↦ A.toEuclideanLin y) x = A := by
  rw [strainRate2_toEuclideanLin, Matrix.infinitesimalStrain_eq_self_of_isSymm hA]

/-- Two-dimensional deviatoric part `A - (1 / 2) tr(A) I` of a `2 × 2` real matrix. -/
noncomputable def deviatoric2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  A - (1 / 2 : ℝ) • A.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem deviatoric2_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    deviatoric2 A = A - (1 / 2 : ℝ) • A.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Exact identification of `deviatoric2` with the 2D specialization of `Elasticity.deviatoric`. -/
theorem deviatoric2_eq_deviatoric (A : Matrix (Fin 2) (Fin 2) ℝ) :
    deviatoric2 A = Elasticity.deviatoric A := by
  rw [deviatoric2_def, Elasticity.deviatoric_def]; norm_num

@[simp, grind =] theorem deviatoric2_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    deviatoric2 A i j = A i j - (1 / 2 : ℝ) * A.trace * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  simp only [deviatoric2_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
theorem deviatoric2_apply_00 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    deviatoric2 A 0 0 = (A 0 0 - A 1 1) / 2 := by
  simp [deviatoric2_apply, Matrix.trace, Fin.sum_univ_two]; ring
theorem deviatoric2_apply_11 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    deviatoric2 A 1 1 = -(A 0 0 - A 1 1) / 2 := by
  simp [deviatoric2_apply, Matrix.trace, Fin.sum_univ_two]; ring
theorem deviatoric2_apply_01 (A : Matrix (Fin 2) (Fin 2) ℝ) : deviatoric2 A 0 1 = A 0 1 := by
  simp [deviatoric2_apply]
theorem deviatoric2_apply_10 (A : Matrix (Fin 2) (Fin 2) ℝ) : deviatoric2 A 1 0 = A 1 0 := by
  simp [deviatoric2_apply]

@[simp, grind =] theorem deviatoric2_zero : deviatoric2 (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  rw [deviatoric2_eq_deviatoric, Elasticity.deviatoric_zero]
@[simp, grind =] theorem deviatoric2_one : deviatoric2 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  rw [deviatoric2_eq_deviatoric, Elasticity.deviatoric_one]
theorem deviatoric2_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    deviatoric2 (A + B) = deviatoric2 A + deviatoric2 B := by
  simp only [deviatoric2_eq_deviatoric, Elasticity.deviatoric_add]
theorem deviatoric2_sub (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    deviatoric2 (A - B) = deviatoric2 A - deviatoric2 B := by
  simp only [deviatoric2_eq_deviatoric, Elasticity.deviatoric_sub]
theorem deviatoric2_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    deviatoric2 (c • A) = c • deviatoric2 A := by
  simp only [deviatoric2_eq_deviatoric, Elasticity.deviatoric_smul]
theorem deviatoric2_transpose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    deviatoric2 Aᵀ = (deviatoric2 A)ᵀ := by
  simp only [deviatoric2_eq_deviatoric, Elasticity.deviatoric_transpose]
theorem deviatoric2_add_smul_one (A : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    deviatoric2 (A + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = deviatoric2 A := by
  simp only [deviatoric2_eq_deviatoric, Elasticity.deviatoric_add_smul_one]

/-- The 2D deviatoric part of any matrix is trace-free. -/
@[simp, grind =] theorem trace_deviatoric2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (deviatoric2 A).trace = 0 := by rw [deviatoric2_eq_deviatoric, Elasticity.trace_deviatoric]

/-- The 2D deviatoric part of a symmetric matrix is symmetric. -/
theorem isSymm_deviatoric2 {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    (deviatoric2 A).IsSymm := by
  rw [deviatoric2_eq_deviatoric]; exact Elasticity.isSymm_deviatoric hA

/-- Idempotence of the 2D deviatoric projection. -/
@[simp, grind =] theorem deviatoric2_deviatoric2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    deviatoric2 (deviatoric2 A) = deviatoric2 A := by
  simp only [deviatoric2_eq_deviatoric, Elasticity.deviatoric_deviatoric]
theorem deviatoric2_eq_self_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    deviatoric2 A = A ↔ A.trace = 0 := by
  rw [deviatoric2_eq_deviatoric, Elasticity.deviatoric_eq_self_iff]

/-- Orthogonal frame equivariance of `deviatoric2`. -/
theorem deviatoric2_conj_orthogonal {O : Matrix (Fin 2) (Fin 2) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    deviatoric2 (O * A * Oᵀ) = O * deviatoric2 A * Oᵀ := by
  simp only [deviatoric2_eq_deviatoric, Elasticity.deviatoric_conj_orthogonal hO]

theorem eq_half_trace_add_deviatoric2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A = ((1 / 2 : ℝ) * A.trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + deviatoric2 A := by
  rw [deviatoric2_def, smul_smul, add_sub_cancel]

/-- Deviatoric part of the 2D strain-rate tensor. -/
noncomputable def devStrainRate2 (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ := deviatoric2 (strainRate2 u x)

theorem devStrainRate2_def (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) :
    devStrainRate2 u x = deviatoric2 (strainRate2 u x) := rfl
theorem isSymm_devStrainRate2 (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) :
    (devStrainRate2 u x).IsSymm := isSymm_deviatoric2 (isSymm_strainRate2 u x)
@[simp, grind =] theorem trace_devStrainRate2 (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) :
    (devStrainRate2 u x).trace = 0 := trace_deviatoric2 (strainRate2 u x)

end Kinematics2D

/-! ### 2. Scaled Tensor Norm, Principal Invariants, and Double Contraction -/

section InvariantsAndContraction2D

/-- Scaled symmetric tensor norm `|A| = √((1 / 2) tr(A²))`. -/
noncomputable def tensorHalfNorm2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt ((1 / 2 : ℝ) * (A * A).trace)

theorem tensorHalfNorm2_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    tensorHalfNorm2 A = Real.sqrt ((1 / 2 : ℝ) * (A * A).trace) := rfl
theorem tensorHalfNorm2_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ tensorHalfNorm2 A :=
  Real.sqrt_nonneg _
@[simp, grind =] theorem tensorHalfNorm2_zero :
    tensorHalfNorm2 (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by simp [tensorHalfNorm2_def]
@[simp, grind =] theorem tensorHalfNorm2_neg (A : Matrix (Fin 2) (Fin 2) ℝ) :
    tensorHalfNorm2 (-A) = tensorHalfNorm2 A := by simp [tensorHalfNorm2_def]
@[simp, grind =] theorem tensorHalfNorm2_transpose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    tensorHalfNorm2 Aᵀ = tensorHalfNorm2 A := by
  rw [tensorHalfNorm2_def, tensorHalfNorm2_def, ← Matrix.transpose_mul, Matrix.trace_transpose]

/-- For every symmetric `2 × 2` matrix `A`, `|A|² = (1 / 2) tr(A²)`. -/
theorem tensorHalfNorm2_sq_of_isSymm {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    tensorHalfNorm2 A ^ 2 = (1 / 2 : ℝ) * (A * A).trace := by
  rw [tensorHalfNorm2_def, Real.sq_sqrt]
  rw [Elasticity.trace_mul_self_eq_frobenius_norm_sq hA]; positivity

/-- For every symmetric `2 × 2` matrix `A`, `|A|² = (1 / 2) ‖A‖_F²`. -/
theorem tensorHalfNorm2_sq_eq_half_frobenius {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    tensorHalfNorm2 A ^ 2 = (1 / 2 : ℝ) * ‖A‖ ^ 2 := by
  rw [tensorHalfNorm2_sq_of_isSymm hA, Elasticity.trace_mul_self_eq_frobenius_norm_sq hA]

theorem tensorHalfNorm2_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    tensorHalfNorm2 (c • A) = |c| * tensorHalfNorm2 A := by
  rw [tensorHalfNorm2_def, tensorHalfNorm2_def, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have hmul : (1 / 2 : ℝ) * (c * (c * (A * A).trace)) =
      c ^ 2 * ((1 / 2 : ℝ) * (A * A).trace) := by ring
  rw [hmul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Exact link between `tensorHalfNorm2 (deviatoric2 A)` and `Elasticity.deviatoricInvariant2`. -/
theorem tensorHalfNorm2_deviatoric2_eq_sqrt_deviatoricInvariant2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    tensorHalfNorm2 (deviatoric2 A) = Real.sqrt (Elasticity.deviatoricInvariant2 A) := by
  rw [tensorHalfNorm2_def, Elasticity.deviatoricInvariant2_def, deviatoric2_eq_deviatoric]

/-- Explicit entrywise formula for `|dev A|²` on symmetric `2 × 2` matrices. -/
theorem tensorHalfNorm2_deviatoric2_sq_of_isSymm {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    tensorHalfNorm2 (deviatoric2 A) ^ 2 = ((A 0 0 - A 1 1) / 2) ^ 2 + A 0 1 ^ 2 := by
  rw [tensorHalfNorm2_sq_of_isSymm (isSymm_deviatoric2 hA)]
  have h10 : A 1 0 = A 0 1 := hA.apply 0 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    deviatoric2_apply_00, deviatoric2_apply_11, deviatoric2_apply_01, deviatoric2_apply_10, h10]
  ring

/-- Explicit entrywise formula for `|dev A|` on symmetric `2 × 2` matrices. -/
theorem tensorHalfNorm2_deviatoric2_of_isSymm {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    tensorHalfNorm2 (deviatoric2 A) = Real.sqrt (((A 0 0 - A 1 1) / 2) ^ 2 + A 0 1 ^ 2) := by
  rw [← Real.sqrt_sq (tensorHalfNorm2_nonneg (deviatoric2 A)),
    tensorHalfNorm2_deviatoric2_sq_of_isSymm hA]

/-- Definiteness of `tensorHalfNorm2` on symmetric `2 × 2` matrices. -/
theorem tensorHalfNorm2_eq_zero_iff {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    tensorHalfNorm2 A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hsq : tensorHalfNorm2 A ^ 2 = 0 := by rw [h]; ring
    rw [tensorHalfNorm2_sq_eq_half_frobenius hA] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  · rintro rfl; exact tensorHalfNorm2_zero

/-- Definiteness of `|dev A|` on symmetric `2 × 2` matrices. -/
theorem tensorHalfNorm2_deviatoric2_eq_zero_iff {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    tensorHalfNorm2 (deviatoric2 A) = 0 ↔ deviatoric2 A = 0 :=
  tensorHalfNorm2_eq_zero_iff (isSymm_deviatoric2 hA)

private lemma orthogonal_transpose_mul_self_2 {O : Matrix (Fin 2) (Fin 2) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin 2) ℝ) : Oᵀ * O = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff'.mp hO)

private lemma orthogonal_mul_transpose_self_2 {O : Matrix (Fin 2) (Fin 2) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin 2) ℝ) : O * Oᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff.mp hO)

/-- Orthogonal similarity invariance of `tensorHalfNorm2`. -/
theorem tensorHalfNorm2_conj_orthogonal {O : Matrix (Fin 2) (Fin 2) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    tensorHalfNorm2 (O * A * Oᵀ) = tensorHalfNorm2 A := by
  have hOO : Oᵀ * O = 1 := orthogonal_transpose_mul_self_2 hO
  have hsq : (O * A * Oᵀ) * (O * A * Oᵀ) = O * (A * A) * Oᵀ := by
    calc (O * A * Oᵀ) * (O * A * Oᵀ)
        = O * A * (Oᵀ * O) * A * Oᵀ := by simp only [Matrix.mul_assoc]
      _ = O * (A * A) * Oᵀ := by rw [hOO, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [tensorHalfNorm2_def, tensorHalfNorm2_def, hsq, Matrix.trace_mul_cycle, hOO, Matrix.one_mul]

/-- Principal invariants `(tr A, |dev A|)` of a `2 × 2` real matrix. -/
noncomputable def principalInvariants2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ × ℝ :=
  (A.trace, tensorHalfNorm2 (deviatoric2 A))

theorem principalInvariants2_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    principalInvariants2 A = (A.trace, tensorHalfNorm2 (deviatoric2 A)) := rfl
@[simp, grind =] theorem principalInvariants2_fst (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (principalInvariants2 A).1 = A.trace := rfl
@[simp, grind =] theorem principalInvariants2_snd (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (principalInvariants2 A).2 = tensorHalfNorm2 (deviatoric2 A) := rfl
@[simp, grind =] theorem principalInvariants2_zero :
    principalInvariants2 (0 : Matrix (Fin 2) (Fin 2) ℝ) = (0, 0) := by
  simp [principalInvariants2_def]
theorem principalInvariants2_snd_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ (principalInvariants2 A).2 := tensorHalfNorm2_nonneg (deviatoric2 A)

/-- Orthogonal similarity invariance of the principal invariants `(tr A, |dev A|)`. -/
theorem principalInvariants2_conj_orthogonal {O : Matrix (Fin 2) (Fin 2) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    principalInvariants2 (O * A * Oᵀ) = principalInvariants2 A := by
  have hOO : Oᵀ * O = 1 := orthogonal_transpose_mul_self_2 hO
  have htr : (O * A * Oᵀ).trace = A.trace := by rw [Matrix.trace_mul_cycle, hOO, Matrix.one_mul]
  rw [principalInvariants2_def, principalInvariants2_def, htr, deviatoric2_conj_orthogonal hO,
    tensorHalfNorm2_conj_orthogonal hO]

/-- Canonical diagonal symmetric `2 × 2` matrix with trace `t` and deviatoric scale `s`. -/
noncomputable def canonicalSymm2 (t s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![t / 2 + s, 0], ![0, t / 2 - s]]

theorem canonicalSymm2_def (t s : ℝ) :
    canonicalSymm2 t s = Matrix.of ![![t / 2 + s, 0], ![0, t / 2 - s]] := rfl
@[simp, grind =] theorem canonicalSymm2_apply_00 (t s : ℝ) :
    canonicalSymm2 t s 0 0 = t / 2 + s := rfl
@[simp, grind =] theorem canonicalSymm2_apply_01 (t s : ℝ) : canonicalSymm2 t s 0 1 = 0 := rfl
@[simp, grind =] theorem canonicalSymm2_apply_10 (t s : ℝ) : canonicalSymm2 t s 1 0 = 0 := rfl
@[simp, grind =] theorem canonicalSymm2_apply_11 (t s : ℝ) :
    canonicalSymm2 t s 1 1 = t / 2 - s := rfl
theorem isSymm_canonicalSymm2 (t s : ℝ) : (canonicalSymm2 t s).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp, grind =] theorem trace_canonicalSymm2 (t s : ℝ) : (canonicalSymm2 t s).trace = t := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, canonicalSymm2_apply_00,
    canonicalSymm2_apply_11]; ring
theorem deviatoric2_canonicalSymm2 (t s : ℝ) :
    deviatoric2 (canonicalSymm2 t s) = s • Matrix.of ![![1, 0], ![0, -1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [deviatoric2_apply, trace_canonicalSymm2] <;> ring
theorem tensorHalfNorm2_deviatoric2_canonicalSymm2 {t s : ℝ} (hs : 0 ≤ s) :
    tensorHalfNorm2 (deviatoric2 (canonicalSymm2 t s)) = s := by
  rw [tensorHalfNorm2_deviatoric2_of_isSymm (isSymm_canonicalSymm2 t s)]
  simp only [canonicalSymm2_apply_00, canonicalSymm2_apply_11, canonicalSymm2_apply_01]
  have hsq : ((t / 2 + s - (t / 2 - s)) / 2) ^ 2 + (0 : ℝ) ^ 2 = s ^ 2 := by ring
  rw [hsq, Real.sqrt_sq hs]
@[simp, grind =] theorem principalInvariants2_canonicalSymm2 {t s : ℝ} (hs : 0 ≤ s) :
    principalInvariants2 (canonicalSymm2 t s) = (t, s) := by
  rw [principalInvariants2_def, trace_canonicalSymm2, tensorHalfNorm2_deviatoric2_canonicalSymm2 hs]

/-- Smooth linear velocity field whose strain-rate everywhere equals `canonicalSymm2 t s`. -/
noncomputable def canonicalVelocity2 (t s : ℝ) : VelocityField2 :=
  fun y ↦ (canonicalSymm2 t s).toEuclideanLin y

theorem contDiff_canonicalVelocity2 (t s : ℝ) : ContDiff ℝ ⊤ (canonicalVelocity2 t s) :=
  contDiff_toEuclideanLin (canonicalSymm2 t s)
theorem differentiable_canonicalVelocity2 (t s : ℝ) :
    Differentiable ℝ (canonicalVelocity2 t s) :=
  differentiable_toEuclideanLin (canonicalSymm2 t s)
@[simp, grind =] theorem strainRate2_canonicalVelocity2 (t s : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    strainRate2 (canonicalVelocity2 t s) x = canonicalSymm2 t s :=
  strainRate2_toEuclideanLin_of_isSymm (isSymm_canonicalSymm2 t s) x
@[simp, grind =] theorem divergence2_canonicalVelocity2 (t s : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : divergence2 (canonicalVelocity2 t s) x = t := by
  rw [← trace_strainRate2_eq_divergence2, strainRate2_canonicalVelocity2, trace_canonicalSymm2]
@[grind =] theorem principalInvariants2_strainRate2_canonicalVelocity2 {t s : ℝ}
    (hs : 0 ≤ s) (x : EuclideanSpace ℝ (Fin 2)) :
    principalInvariants2 (strainRate2 (canonicalVelocity2 t s) x) = (t, s) := by
  rw [strainRate2_canonicalVelocity2, principalInvariants2_canonicalSymm2 hs]

/-- Surjectivity of `principalInvariants2` from symmetric `2 × 2` matrices onto `ℝ × ℝ_{\ge 0}`. -/
theorem principalInvariants2_surjective_symm (p : ℝ × ℝ) (hp : 0 ≤ p.2) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ principalInvariants2 A = p :=
  ⟨canonicalSymm2 p.1 p.2, isSymm_canonicalSymm2 p.1 p.2,
    by simpa using principalInvariants2_canonicalSymm2 (t := p.1) hp⟩

/-- Every pair `(t, s) ∈ ℝ × ℝ_{\ge 0}` is realized everywhere by a smooth linear velocity
field. -/
theorem principalInvariants2_surjective_velocity (p : ℝ × ℝ) (hp : 0 ≤ p.2) :
    ∃ u : VelocityField2, ContDiff ℝ ⊤ u ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), principalInvariants2 (strainRate2 u x) = p :=
  ⟨canonicalVelocity2 p.1 p.2, contDiff_canonicalVelocity2 p.1 p.2, fun x ↦ by
    simpa using principalInvariants2_strainRate2_canonicalVelocity2 (t := p.1) hp x⟩

/-- Matrix double contraction `A : B = ∑ i j, A i j * B i j`. -/
def doubleContract2 (A B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, A i j * B i j

theorem doubleContract2_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    doubleContract2 A B = ∑ i : Fin 2, ∑ j : Fin 2, A i j * B i j := rfl
theorem doubleContract2_eq_frobenius_inner (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    doubleContract2 A B = ⟪A, B⟫_ℝ := (Matrix.frobenius_real_inner_eq_sum_mul A B).symm
theorem doubleContract2_eq_trace_transpose_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    doubleContract2 A B = (Aᵀ * B).trace := by
  rw [doubleContract2_eq_frobenius_inner, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
theorem doubleContract2_eq_trace_mul_of_isSymm {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (B : Matrix (Fin 2) (Fin 2) ℝ) : doubleContract2 A B = (A * B).trace := by
  rw [doubleContract2_eq_trace_transpose_mul, hA.eq]
theorem doubleContract2_comm (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    doubleContract2 A B = doubleContract2 B A := by
  rw [doubleContract2_eq_frobenius_inner, doubleContract2_eq_frobenius_inner, real_inner_comm]
@[simp, grind =] theorem doubleContract2_zero_left (B : Matrix (Fin 2) (Fin 2) ℝ) :
    doubleContract2 0 B = 0 := by simp [doubleContract2_def]
@[simp, grind =] theorem doubleContract2_zero_right (A : Matrix (Fin 2) (Fin 2) ℝ) :
    doubleContract2 A 0 = 0 := by simp [doubleContract2_def]
theorem doubleContract2_add_left (A₁ A₂ B : Matrix (Fin 2) (Fin 2) ℝ) :
    doubleContract2 (A₁ + A₂) B = doubleContract2 A₁ B + doubleContract2 A₂ B := by
  simp only [doubleContract2_eq_frobenius_inner, inner_add_left]
theorem doubleContract2_add_right (A B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    doubleContract2 A (B₁ + B₂) = doubleContract2 A B₁ + doubleContract2 A B₂ := by
  simp only [doubleContract2_eq_frobenius_inner, inner_add_right]
theorem doubleContract2_sub_left (A₁ A₂ B : Matrix (Fin 2) (Fin 2) ℝ) :
    doubleContract2 (A₁ - A₂) B = doubleContract2 A₁ B - doubleContract2 A₂ B := by
  simp only [doubleContract2_eq_frobenius_inner, inner_sub_left]
theorem doubleContract2_sub_right (A B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    doubleContract2 A (B₁ - B₂) = doubleContract2 A B₁ - doubleContract2 A B₂ := by
  simp only [doubleContract2_eq_frobenius_inner, inner_sub_right]
theorem doubleContract2_smul_left (c : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    doubleContract2 (c • A) B = c * doubleContract2 A B := by
  rw [doubleContract2_eq_frobenius_inner, doubleContract2_eq_frobenius_inner,
    Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]
theorem doubleContract2_smul_right (A : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℝ) : doubleContract2 A (c • B) = c * doubleContract2 A B := by
  rw [doubleContract2_comm, doubleContract2_smul_left, doubleContract2_comm]
@[simp, grind =] theorem doubleContract2_one_left (A : Matrix (Fin 2) (Fin 2) ℝ) :
    doubleContract2 1 A = A.trace := by
  rw [doubleContract2_eq_trace_transpose_mul, Matrix.transpose_one, Matrix.one_mul]
@[simp, grind =] theorem doubleContract2_one_right (A : Matrix (Fin 2) (Fin 2) ℝ) :
    doubleContract2 A 1 = A.trace := by rw [doubleContract2_comm, doubleContract2_one_left]

/-- Orthogonal invariance of the 2D double contraction. -/
theorem doubleContract2_conj_orthogonal {O : Matrix (Fin 2) (Fin 2) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    doubleContract2 (O * A * Oᵀ) (O * B * Oᵀ) = doubleContract2 A B := by
  have hOO : Oᵀ * O = 1 := orthogonal_transpose_mul_self_2 hO
  rw [doubleContract2_eq_trace_transpose_mul, doubleContract2_eq_trace_transpose_mul]
  have hmul : (O * A * Oᵀ)ᵀ * (O * B * Oᵀ) = O * (Aᵀ * B) * Oᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc O * (Aᵀ * Oᵀ) * (O * B * Oᵀ)
        = O * Aᵀ * (Oᵀ * O) * B * Oᵀ := by simp only [Matrix.mul_assoc]
      _ = O * (Aᵀ * B) * Oᵀ := by rw [hOO, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_cycle, hOO, Matrix.one_mul]

/-- Spherical-deviatoric orthogonality in `doubleContract2`: `dev(A) : dev(B) = dev(A) : B`. -/
theorem doubleContract2_deviatoric2_right (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    doubleContract2 (deviatoric2 A) (deviatoric2 B) = doubleContract2 (deviatoric2 A) B := by
  rw [doubleContract2_eq_frobenius_inner, doubleContract2_eq_frobenius_inner,
    deviatoric2_eq_deviatoric, deviatoric2_eq_deviatoric,
    ← Elasticity.frobenius_inner_deviatoric_left]

theorem doubleContract2_deviatoric2_left (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    doubleContract2 (deviatoric2 A) (deviatoric2 B) = doubleContract2 A (deviatoric2 B) := by
  rw [doubleContract2_comm, doubleContract2_deviatoric2_right, doubleContract2_comm]

/-- For symmetric `2 × 2` matrices, `A : A = 2 |A|²` under `|A|² = (1 / 2) tr(A²)`. -/
theorem doubleContract2_self_eq_two_mul_tensorHalfNorm2_sq {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsSymm) : doubleContract2 A A = 2 * tensorHalfNorm2 A ^ 2 := by
  rw [doubleContract2_eq_trace_mul_of_isSymm hA, tensorHalfNorm2_sq_of_isSymm hA]; ring

/-- For symmetric `2 × 2` matrices, `dev(A) : A = 2 |dev(A)|²`. -/
theorem doubleContract2_deviatoric2_self {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    doubleContract2 (deviatoric2 A) A = 2 * tensorHalfNorm2 (deviatoric2 A) ^ 2 := by
  rw [← doubleContract2_deviatoric2_right,
    doubleContract2_self_eq_two_mul_tensorHalfNorm2_sq (isSymm_deviatoric2 hA)]

end InvariantsAndContraction2D

/-! ### 3. Isotropic 2D Rheology Representation Theorem and Newtonian Fluids -/

section IsotropyRepresentation2D

/-- Predicate asserting that a constitutive map preserves symmetry of `2 × 2` matrices. -/
def IsSymmConstitutive2 (C : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm → (C A).IsSymm

theorem isSymmConstitutive2_def (C : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    IsSymmConstitutive2 C = ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm → (C A).IsSymm := rfl
@[simp, grind =] theorem isSymmConstitutive2_iff
    {C : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ} :
    IsSymmConstitutive2 C ↔ ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm → (C A).IsSymm := Iff.rfl

/-- Orthogonal isotropy (frame-indifference) of a 2D constitutive response `C` on symmetric
matrices. -/
def IsIsotropic2 (C : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ O ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
    ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm → C (O * A * Oᵀ) = O * C A * Oᵀ

theorem isIsotropic2_def (C : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    IsIsotropic2 C = ∀ O ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
      ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm → C (O * A * Oᵀ) = O * C A * Oᵀ := rfl
@[simp, grind =] theorem isIsotropic2_iff
    {C : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ} :
    IsIsotropic2 C ↔ ∀ O ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
      ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm → C (O * A * Oᵀ) = O * C A * Oᵀ := Iff.rfl

/-- Cauchy stress tensor `-p I + C(A)` with equilibrium pressure `p` and viscous part `C`. -/
noncomputable def cauchyStress2 (p : ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-p) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + C A

theorem cauchyStress2_def (p : ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    cauchyStress2 p C A = (-p) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + C A := rfl

/-- Zero-strain-rate equilibrium pressure condition `-p I + C(0) = -p I ↔ C(0) = 0`. -/
theorem cauchyStress2_zero_eq_neg_smul_one_iff (p : ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    cauchyStress2 p C 0 = (-p) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ↔ C 0 = 0 := by
  simp [cauchyStress2_def]

/-- Invariant constitutive law `ψ₁(tr A, |dev A|) I + ψ₂(tr A, |dev A|) dev(A)`. -/
noncomputable def isotropicModel2 (ψ₁ ψ₂ : ℝ × ℝ → ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ψ₁ (principalInvariants2 A) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    ψ₂ (principalInvariants2 A) • deviatoric2 A

theorem isotropicModel2_def (ψ₁ ψ₂ : ℝ × ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    isotropicModel2 ψ₁ ψ₂ A =
      ψ₁ (principalInvariants2 A) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        ψ₂ (principalInvariants2 A) • deviatoric2 A := rfl

theorem isSymmConstitutive2_isotropicModel2 (ψ₁ ψ₂ : ℝ × ℝ → ℝ) :
    IsSymmConstitutive2 (isotropicModel2 ψ₁ ψ₂) := fun _ hA ↦
  (isSymm_one.smul _).add ((isSymm_deviatoric2 hA).smul _)

theorem isIsotropic2_isotropicModel2 (ψ₁ ψ₂ : ℝ × ℝ → ℝ) :
    IsIsotropic2 (isotropicModel2 ψ₁ ψ₂) := by
  intro O hO A _
  have hOO : O * Oᵀ = 1 := orthogonal_mul_transpose_self_2 hO
  rw [isotropicModel2_def, isotropicModel2_def, principalInvariants2_conj_orthogonal hO,
    deviatoric2_conj_orthogonal hO, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hOO]

theorem isotropicModel2_canonicalSymm2 {ψ₁ ψ₂ : ℝ × ℝ → ℝ} {t s : ℝ} (hs : 0 ≤ s) :
    isotropicModel2 ψ₁ ψ₂ (canonicalSymm2 t s) =
      ψ₁ (t, s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        ψ₂ (t, s) • (s • Matrix.of ![![1, 0], ![0, -1]]) := by
  rw [isotropicModel2_def, principalInvariants2_canonicalSymm2 hs, deviatoric2_canonicalSymm2]

/-- Equilibrium pressure condition on `isotropicModel2`: `isotropicModel2 ψ₁ ψ₂ 0 = 0 ↔
ψ₁ (0, 0) = 0`. -/
theorem isotropicModel2_zero_eq_zero_iff (ψ₁ ψ₂ : ℝ × ℝ → ℝ) :
    isotropicModel2 ψ₁ ψ₂ 0 = 0 ↔ ψ₁ (0, 0) = 0 := by
  rw [isotropicModel2_def, principalInvariants2_zero, deviatoric2_zero, smul_zero, add_zero,
    smul_eq_zero]
  simp [one_ne_zero]

/-- Identifiability of `(ψ₁, ψ₂)`: two isotropic models agree on symmetric matrices iff `ψ₁`
agrees on `ℝ × ℝ_{\ge 0}` and `ψ₂` agrees on `ℝ × ℝ_{> 0}`. -/
theorem isotropicModel2_eq_iff {ψ₁ ψ₂ φ₁ φ₂ : ℝ × ℝ → ℝ} :
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm →
      isotropicModel2 ψ₁ ψ₂ A = isotropicModel2 φ₁ φ₂ A) ↔
      (∀ t s : ℝ, 0 ≤ s → ψ₁ (t, s) = φ₁ (t, s)) ∧
        (∀ t s : ℝ, 0 < s → ψ₂ (t, s) = φ₂ (t, s)) := by
  constructor
  · intro h
    have h1 : ∀ t s : ℝ, 0 ≤ s → ψ₁ (t, s) = φ₁ (t, s) := fun t s hs ↦ by
      have htr := congrArg Matrix.trace (h (canonicalSymm2 t s) (isSymm_canonicalSymm2 t s))
      simp only [isotropicModel2_canonicalSymm2 hs, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul] at htr
      have htrE : (Matrix.of ![![(1 : ℝ), 0], ![0, -1]]).trace = 0 := by
        simp [Matrix.trace, Fin.sum_univ_two]
      rw [htrE] at htr; linarith
    refine ⟨h1, fun t s hs ↦ ?_⟩
    have h00 := congrFun (congrFun (h (canonicalSymm2 t s) (isSymm_canonicalSymm2 t s)) 0) 0
    simp only [isotropicModel2_canonicalSymm2 hs.le, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul,
      h1 t s hs.le] at h00
    exact mul_right_cancel₀ hs.ne' (by linarith)
  · rintro ⟨h1, h2⟩ A hA
    have hs : 0 ≤ tensorHalfNorm2 (deviatoric2 A) := tensorHalfNorm2_nonneg (deviatoric2 A)
    rw [isotropicModel2_def, isotropicModel2_def, principalInvariants2_def]
    rcases eq_or_lt_of_le hs with hzero | hpos
    · have hdev : deviatoric2 A = 0 := (tensorHalfNorm2_deviatoric2_eq_zero_iff hA).mp hzero.symm
      rw [hdev, smul_zero, smul_zero, add_zero, add_zero, tensorHalfNorm2_zero]
      exact congrArg (· • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (h1 A.trace 0 le_rfl)
    · rw [h1 A.trace (tensorHalfNorm2 (deviatoric2 A)) hs,
        h2 A.trace (tensorHalfNorm2 (deviatoric2 A)) hpos]

private def reflectX2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
private def swap2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
private def rotPiHalf2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]

private lemma reflectX2_mem_orthogonal : reflectX2 ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [reflectX2, Matrix.mul_apply, Fin.sum_univ_two]
private lemma swap2_mem_orthogonal : swap2 ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [swap2, Matrix.mul_apply, Fin.sum_univ_two]
private lemma rotPiHalf2_mem_orthogonal : rotPiHalf2 ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotPiHalf2, Matrix.mul_apply, Fin.sum_univ_two]
private lemma reflectX2_conj_canonicalSymm2 (t s : ℝ) :
    reflectX2 * canonicalSymm2 t s * reflectX2ᵀ = canonicalSymm2 t s := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [reflectX2, canonicalSymm2, Matrix.mul_apply, Fin.sum_univ_two]
private lemma swap2_conj_canonicalSymm2_zero (t : ℝ) :
    swap2 * canonicalSymm2 t 0 * swap2ᵀ = canonicalSymm2 t 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swap2, canonicalSymm2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma exists_orthogonal_diag_canonicalSymm2 {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsSymm) (hs : 0 < tensorHalfNorm2 (deviatoric2 A)) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
      Q * canonicalSymm2 A.trace (tensorHalfNorm2 (deviatoric2 A)) * Qᵀ = A := by
  set t : ℝ := A.trace
  set s : ℝ := tensorHalfNorm2 (deviatoric2 A)
  set a : ℝ := (A 0 0 - A 1 1) / 2
  set b : ℝ := A 0 1
  have hab : a ^ 2 + b ^ 2 = s ^ 2 := (tensorHalfNorm2_deviatoric2_sq_of_isSymm hA).symm
  have habs : |a| ≤ s := abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [sq_nonneg b]) hs.le)
  have h1p : 0 ≤ (1 + a / s) / 2 := by
    have : -1 ≤ a / s := by rw [le_div_iff₀ hs]; linarith [(abs_le.mp habs).1]
    linarith
  have h1m : 0 ≤ (1 - a / s) / 2 := by
    have : a / s ≤ 1 := by rw [div_le_one hs]; exact (abs_le.mp habs).2
    linarith
  let c : ℝ := Real.sqrt ((1 + a / s) / 2)
  let sg : ℝ := if 0 ≤ b then 1 else -1
  let d : ℝ := sg * Real.sqrt ((1 - a / s) / 2)
  have hc2 : c ^ 2 = (1 + a / s) / 2 := Real.sq_sqrt h1p
  have hsg2 : sg ^ 2 = 1 := by dsimp only [sg]; split_ifs <;> norm_num
  have hd2 : d ^ 2 = (1 - a / s) / 2 := by
    dsimp only [d]; rw [mul_pow, hsg2, one_mul, Real.sq_sqrt h1m]
  have hcd_sum : c ^ 2 + d ^ 2 = 1 := by linarith
  have hcd_sub : c ^ 2 - d ^ 2 = a / s := by linarith
  have hprod : ((1 + a / s) / 2) * ((1 - a / s) / 2) = (b / (2 * s)) ^ 2 := by
    field_simp [hs.ne']; linarith [hab]
  have hsqrt_prod : c * Real.sqrt ((1 - a / s) / 2) = |b| / (2 * s) := by
    dsimp only [c]
    rw [← Real.sqrt_mul h1p, hprod, Real.sqrt_sq_eq_abs, abs_div,
      abs_of_pos (show (0 : ℝ) < 2 * s by linarith)]
  have hsg_abs : sg * |b| = b := by
    dsimp only [sg]; split_ifs with hb
    · rw [one_mul, abs_of_nonneg hb]
    · push Not at hb; rw [abs_of_neg hb]; ring
  have h2cd : 2 * c * d = b / s := by
    calc 2 * c * d = 2 * sg * (c * Real.sqrt ((1 - a / s) / 2)) := by dsimp only [d]; ring
      _ = 2 * sg * (|b| / (2 * s)) := by rw [hsqrt_prod]
      _ = (sg * |b|) / s := by field_simp [hs.ne']
      _ = b / s := by rw [hsg_abs]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c, -d], ![d, c]]
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, Matrix.one_apply]
    · calc c * c + (-d) * (-d) = c ^ 2 + d ^ 2 := by ring
        _ = 1 := hcd_sum
    · simp; ring
    · simp; ring
    · calc d * d + c * c = c ^ 2 + d ^ 2 := by ring
        _ = 1 := hcd_sum
  refine ⟨Q, hQ, ?_⟩
  have ht : t = A 0 0 + A 1 1 := by simp [t, Matrix.trace, Fin.sum_univ_two]
  have hA00 : A 0 0 = t / 2 + a := by dsimp only [a]; linarith
  have hA11 : A 1 1 = t / 2 - a := by dsimp only [a]; linarith
  have hA10 : A 1 0 = b := hA.apply 0 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Q, canonicalSymm2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  · calc (c * (t / 2 + s) + -d * 0) * c + (c * 0 + -d * (t / 2 - s)) * -d
        = (c ^ 2 + d ^ 2) * (t / 2) + (c ^ 2 - d ^ 2) * s := by ring
      _ = t / 2 + (a / s) * s := by rw [hcd_sum, hcd_sub, one_mul]
      _ = A 0 0 := by rw [div_mul_cancel₀ _ hs.ne', hA00]
  · calc (c * (t / 2 + s) + -d * 0) * d + (c * 0 + -d * (t / 2 - s)) * c
        = (2 * c * d) * s := by ring
      _ = A 0 1 := by rw [h2cd, div_mul_cancel₀ _ hs.ne']
  · calc (d * (t / 2 + s) + c * 0) * c + (d * 0 + c * (t / 2 - s)) * -d
        = (2 * c * d) * s := by ring
      _ = A 1 0 := by rw [h2cd, div_mul_cancel₀ _ hs.ne', hA10]
  · calc (d * (t / 2 + s) + c * 0) * d + (d * 0 + c * (t / 2 - s)) * c
        = (c ^ 2 + d ^ 2) * (t / 2) - (c ^ 2 - d ^ 2) * s := by ring
      _ = t / 2 - (a / s) * s := by rw [hcd_sum, hcd_sub, one_mul]
      _ = A 1 1 := by rw [div_mul_cancel₀ _ hs.ne', hA11]

/-- Two-dimensional isotropic rheology representation theorem: a symmetric constitutive map `C` is
orthogonally isotropic iff it has the representation
`C(A) = ψ₁(tr A, |dev A|) I + ψ₂(tr A, |dev A|) dev(A)`. -/
theorem isIsotropic2_iff_exists_psi
    {C : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hCsymm : IsSymmConstitutive2 C) :
    IsIsotropic2 C ↔ ∃ ψ₁ ψ₂ : ℝ × ℝ → ℝ,
      ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm → C A = isotropicModel2 ψ₁ ψ₂ A := by
  constructor
  · intro hCiso
    let ψ₁ : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * (C (canonicalSymm2 p.1 (max p.2 0))).trace
    let ψ₂ : ℝ × ℝ → ℝ := fun p ↦
      if p.2 ≤ 0 then 0
      else ((C (canonicalSymm2 p.1 p.2)) 0 0 - (C (canonicalSymm2 p.1 p.2)) 1 1) / (2 * p.2)
    have hdiag : ∀ t s : ℝ, 0 ≤ s →
        C (canonicalSymm2 t s) = isotropicModel2 ψ₁ ψ₂ (canonicalSymm2 t s) := fun t s hs ↦ by
      let D := canonicalSymm2 t s
      have hD : D.IsSymm := isSymm_canonicalSymm2 t s
      have hMD : (C D).IsSymm := hCsymm D hD
      have hR := hCiso reflectX2 reflectX2_mem_orthogonal D hD
      rw [reflectX2_conj_canonicalSymm2] at hR
      have hR01 := congrFun (congrFun hR 0) 1
      have hM01 : C D 0 1 = 0 := by
        simp only [reflectX2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hR01
        linarith
      have hM10 : C D 1 0 = 0 := by rw [hMD.apply 0 1, hM01]
      rw [isotropicModel2_canonicalSymm2 hs]
      rcases eq_or_lt_of_le hs with rfl | hpos
      · have hS := hCiso swap2 swap2_mem_orthogonal (canonicalSymm2 t 0) (isSymm_canonicalSymm2 t 0)
        rw [swap2_conj_canonicalSymm2_zero] at hS
        have hS00 := congrFun (congrFun hS 0) 0
        have hM11 : C D 1 1 = C D 0 0 := by
          simp only [swap2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hS00
          simpa [D] using hS00.symm
        have hψ₁ : ψ₁ (t, 0) = C D 0 0 := by
          dsimp only [ψ₁]
          rw [max_self, show (C (canonicalSymm2 t 0)).trace = C D 0 0 + C D 1 1 by
            simp [D, Matrix.trace, Fin.sum_univ_two], hM11]; ring
        ext i j; fin_cases i <;> fin_cases j <;> simp [D, hψ₁, hM01, hM10, hM11]
      · have hψ₁ : ψ₁ (t, s) = (C D 0 0 + C D 1 1) / 2 := by
          dsimp only [ψ₁]; rw [max_eq_left hs, show (C (canonicalSymm2 t s)).trace = C D 0 0 +
            C D 1 1 by simp [D, Matrix.trace, Fin.sum_univ_two]]; ring
        have hψ₂ : ψ₂ (t, s) = (C D 0 0 - C D 1 1) / (2 * s) := by
          dsimp only [ψ₂]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpos)
        ext i j; fin_cases i <;> fin_cases j
        · change C D 0 0 = ψ₁ (t, s) * (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
              ψ₂ (t, s) * (s * (Matrix.of ![![(1 : ℝ), 0], ![0, -1]]) 0 0)
          rw [hψ₁, hψ₂]; simp; field_simp [hpos.ne']; ring
        · change C D 0 1 = _; simp [hM01]
        · change C D 1 0 = _; simp [hM10]
        · change C D 1 1 = ψ₁ (t, s) * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 +
              ψ₂ (t, s) * (s * (Matrix.of ![![(1 : ℝ), 0], ![0, -1]]) 1 1)
          rw [hψ₁, hψ₂]; simp; field_simp [hpos.ne']; ring
    refine ⟨ψ₁, ψ₂, fun A hA ↦ ?_⟩
    set t : ℝ := A.trace
    set s : ℝ := tensorHalfNorm2 (deviatoric2 A)
    have hs : 0 ≤ s := tensorHalfNorm2_nonneg (deviatoric2 A)
    rcases eq_or_lt_of_le hs with hzero | hpos
    · have hdev : deviatoric2 A = 0 := (tensorHalfNorm2_deviatoric2_eq_zero_iff hA).mp hzero.symm
      have hA_eq : A = canonicalSymm2 t 0 := by
        calc A = ((1 / 2 : ℝ) * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + deviatoric2 A :=
            eq_half_trace_add_deviatoric2 A
          _ = canonicalSymm2 t 0 := by
            rw [hdev, add_zero]; ext i j; fin_cases i <;> fin_cases j <;>
              simp [canonicalSymm2] <;> ring
      rw [hA_eq]; exact hdiag t 0 le_rfl
    · rcases exists_orthogonal_diag_canonicalSymm2 hA hpos with ⟨Q, hQ, hQA⟩
      have hiso_mod := isIsotropic2_isotropicModel2 ψ₁ ψ₂ Q hQ (canonicalSymm2 t s)
        (isSymm_canonicalSymm2 t s)
      calc C A = Q * C (canonicalSymm2 t s) * Qᵀ := by
            rw [← hQA, hCiso Q hQ (canonicalSymm2 t s) (isSymm_canonicalSymm2 t s)]
        _ = Q * isotropicModel2 ψ₁ ψ₂ (canonicalSymm2 t s) * Qᵀ := by rw [hdiag t s hs]
        _ = isotropicModel2 ψ₁ ψ₂ A := by rw [← hiso_mod, hQA]
  · rintro ⟨ψ₁, ψ₂, hrep⟩ O hO A hA
    rw [hrep (O * A * Oᵀ) (Elasticity.isSymm_conj_orthogonal hA), hrep A hA]
    exact isIsotropic2_isotropicModel2 ψ₁ ψ₂ O hO A hA

/-- Compressible Newtonian constitutive tensor `(ζ tr A) I + 2 η dev(A)`. -/
noncomputable def newtonianModel2 (ζ η : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (ζ * A.trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * η) • deviatoric2 A

theorem newtonianModel2_def (ζ η : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    newtonianModel2 ζ η A =
      (ζ * A.trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * η) • deviatoric2 A := rfl
theorem newtonianModel2_eq_isotropicModel2 (ζ η : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    newtonianModel2 ζ η A = isotropicModel2 (fun p ↦ ζ * p.1) (fun _ ↦ 2 * η) A := by
  simp [newtonianModel2_def, isotropicModel2_def]

/-- Exact agreement between `newtonianModel2 ζ η` and `Elasticity.isotropicElasticity ζ η` on
symmetric `2 × 2` matrices. -/
theorem newtonianModel2_eq_applyMatrix_isotropicElasticity (ζ η : ℝ)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    newtonianModel2 ζ η A = Elasticity.applyMatrix (Elasticity.isotropicElasticity ζ η) A := by
  rw [Elasticity.isotropicElasticity_apply_symm_eq ζ η hA, newtonianModel2_def,
    deviatoric2_eq_deviatoric]

/-- An `ℝ`-linear symmetric constitutive map on symmetric `2 × 2` matrices is isotropic iff it is
the compressible Newtonian law `(ζ tr A) I + 2 η dev(A)` for some bulk and shear viscosities
`ζ, η : ℝ`. -/
theorem isLinear_isIsotropic2_iff
    {C : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hCsymm : IsSymmConstitutive2 C) :
    (IsIsotropic2 C ∧
      (∀ A B : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm → B.IsSymm → C (A + B) = C A + C B) ∧
      (∀ (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ), A.IsSymm → C (r • A) = r • C A)) ↔
      ∃ ζ η : ℝ, ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm → C A = newtonianModel2 ζ η A := by
  constructor
  · rintro ⟨hCiso, hCadd, hCsmul⟩
    rcases (isIsotropic2_iff_exists_psi hCsymm).mp hCiso with ⟨ψ₁, ψ₂, hrep⟩
    let E₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
    have hE₁_symm : E₁.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hE₁_tr : E₁.trace = 0 := by simp [E₁, Matrix.trace, Fin.sum_univ_two]
    have hE₁_dev : deviatoric2 E₁ = E₁ := deviatoric2_eq_self_iff.mpr hE₁_tr
    have hE₁_inv : principalInvariants2 E₁ = (0, 1) := by
      rw [principalInvariants2_def, hE₁_tr, tensorHalfNorm2_deviatoric2_of_isSymm hE₁_symm]
      simp [E₁]
    have hrotE₁ : rotPiHalf2 * E₁ * rotPiHalf2ᵀ = (-1 : ℝ) • E₁ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotPiHalf2, E₁, Matrix.mul_apply, Fin.sum_univ_two]
    have hCE₁_eq : C E₁ = ψ₂ (0, 1) • E₁ := by
      have h1 : C ((-1 : ℝ) • E₁) = -C E₁ := by rw [hCsmul (-1) E₁ hE₁_symm, neg_one_smul]
      have h2 := hCiso rotPiHalf2 rotPiHalf2_mem_orthogonal E₁ hE₁_symm
      rw [hrotE₁, h1] at h2
      have hCE₁ := hrep E₁ hE₁_symm
      rw [isotropicModel2_def, hE₁_inv, hE₁_dev] at hCE₁
      have hrot1 : rotPiHalf2 * (1 : Matrix (Fin 2) (Fin 2) ℝ) * rotPiHalf2ᵀ = 1 := by
        rw [Matrix.mul_one]; exact orthogonal_mul_transpose_self_2 rotPiHalf2_mem_orthogonal
      have hrot_CE₁ : rotPiHalf2 * C E₁ * rotPiHalf2ᵀ =
          ψ₁ (0, 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - ψ₂ (0, 1) • E₁ := by
        rw [hCE₁, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, hrot1, hrotE₁, neg_one_smul, smul_neg, sub_eq_add_neg]
      have htr_neg := congrArg Matrix.trace h2
      rw [hrot_CE₁, hCE₁] at htr_neg
      simp only [Matrix.trace_neg, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_one, hE₁_tr, smul_eq_mul, mul_zero, add_zero, sub_zero, Fintype.card_fin,
        Nat.cast_ofNat] at htr_neg
      have hψ₁01 : ψ₁ (0, 1) = 0 := by linarith
      rw [hCE₁, hψ₁01, zero_smul, zero_add]
    let ζ : ℝ := ψ₁ (2, 0) / 2
    let η : ℝ := ψ₂ (0, 1) / 2
    refine ⟨ζ, η, fun A hA ↦ ?_⟩
    have hC_one : C (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        ψ₁ (2, 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have hinv1 : principalInvariants2 (1 : Matrix (Fin 2) (Fin 2) ℝ) = (2, 0) := by
        simp [principalInvariants2_def]
      rw [hrep 1 isSymm_one, isotropicModel2_def, hinv1, deviatoric2_one, smul_zero, add_zero]
    have hC_sph : C (((1 / 2 : ℝ) * A.trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        (ζ * A.trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hCsmul _ 1 isSymm_one, hC_one, smul_smul]; congr 1; dsimp only [ζ]; ring
    have hC_dev : C (deviatoric2 A) = (2 * η) • deviatoric2 A := by
      set D := deviatoric2 A
      have hD_symm : D.IsSymm := isSymm_deviatoric2 hA
      have hD_tr : D.trace = 0 := trace_deviatoric2 A
      have hD_dev : deviatoric2 D = D := deviatoric2_deviatoric2 A
      set s : ℝ := tensorHalfNorm2 (deviatoric2 D)
      rcases eq_or_lt_of_le (tensorHalfNorm2_nonneg (deviatoric2 D)) with hzero | hpos
      · have hD0 : D = 0 := by
          have := (tensorHalfNorm2_deviatoric2_eq_zero_iff hD_symm).mp hzero.symm
          rwa [hD_dev] at this
        have hC0 : C (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by simpa using hCsmul 0 1 isSymm_one
        rw [hD0, hC0, smul_zero]
      · rcases exists_orthogonal_diag_canonicalSymm2 hD_symm hpos with ⟨Q, hQ, hQD⟩
        have hcan : canonicalSymm2 D.trace s = s • E₁ := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [canonicalSymm2, E₁, hD_tr]
        rw [hcan] at hQD
        calc C D = Q * C (s • E₁) * Qᵀ := by rw [← hQD, hCiso Q hQ (s • E₁) (hE₁_symm.smul s)]
          _ = Q * (s • (ψ₂ (0, 1) • E₁)) * Qᵀ := by rw [hCsmul s E₁ hE₁_symm, hCE₁_eq]
          _ = (2 * η) • D := by
              rw [smul_comm s (ψ₂ (0, 1)) E₁, Matrix.mul_smul, Matrix.smul_mul, hQD]
              congr 1; dsimp only [η]; ring
    conv_lhs => rw [eq_half_trace_add_deviatoric2 A]
    rw [hCadd _ _ (isSymm_one.smul _) (isSymm_deviatoric2 hA), hC_sph, hC_dev, newtonianModel2_def]
  · rintro ⟨ζ, η, hrep⟩
    have hiso : IsIsotropic2 C := (isIsotropic2_iff_exists_psi hCsymm).mpr
      ⟨fun p ↦ ζ * p.1, fun _ ↦ 2 * η, fun A hA ↦ by
        rw [hrep A hA, newtonianModel2_eq_isotropicModel2]⟩
    refine ⟨hiso, fun A B hA hB ↦ ?_, fun r A hA ↦ ?_⟩
    · rw [hrep (A + B) (hA.add hB), hrep A hA, hrep B hB, newtonianModel2_def,
        newtonianModel2_def, newtonianModel2_def, Matrix.trace_add, deviatoric2_add, mul_add,
        add_smul, smul_add]; abel
    · rw [hrep (r • A) (hA.smul r), hrep A hA, newtonianModel2_def, newtonianModel2_def,
        Matrix.trace_smul, smul_eq_mul, deviatoric2_smul, smul_add, smul_smul, smul_smul,
        smul_smul]
      congr 1 <;> congr 1 <;> ring

/-- Bundled `ℝ`-linear map corollary: any symmetric isotropic `LinearMap` on `2 × 2` matrices is
a compressible Newtonian law `(ζ tr A) I + 2 η dev(A)`. -/
theorem linearMap_isIsotropic2_iff
    {C : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (hCsymm : IsSymmConstitutive2 C) :
    IsIsotropic2 C ↔
      ∃ ζ η : ℝ, ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm → C A = newtonianModel2 ζ η A := by
  simpa only [map_add, map_smul, implies_true, and_true] using isLinear_isIsotropic2_iff hCsymm

/-- Linear-in-`A` characterization of `isotropicModel2` as a compressible Newtonian fluid. -/
theorem isLinear_isotropicModel2_iff (ψ₁ ψ₂ : ℝ × ℝ → ℝ) :
    ((∀ A B : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm → B.IsSymm →
        isotropicModel2 ψ₁ ψ₂ (A + B) = isotropicModel2 ψ₁ ψ₂ A + isotropicModel2 ψ₁ ψ₂ B) ∧
      (∀ (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ), A.IsSymm →
        isotropicModel2 ψ₁ ψ₂ (r • A) = r • isotropicModel2 ψ₁ ψ₂ A)) ↔
      ∃ ζ η : ℝ, ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm →
        isotropicModel2 ψ₁ ψ₂ A = newtonianModel2 ζ η A := by
  simpa only [isIsotropic2_isotropicModel2 ψ₁ ψ₂, true_and] using
    isLinear_isIsotropic2_iff (isSymmConstitutive2_isotropicModel2 ψ₁ ψ₂)

/-- Equivalent coefficient-level characterization of linear isotropic rheologies: `ψ₁(t, s) = ζ t`
on `ℝ × ℝ_{\ge 0}` and `ψ₂(t, s) = 2 η` on `ℝ × ℝ_{> 0}`. -/
theorem isLinear_isotropicModel2_psi_iff (ψ₁ ψ₂ : ℝ × ℝ → ℝ) :
    ((∀ A B : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm → B.IsSymm →
        isotropicModel2 ψ₁ ψ₂ (A + B) = isotropicModel2 ψ₁ ψ₂ A + isotropicModel2 ψ₁ ψ₂ B) ∧
      (∀ (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ), A.IsSymm →
        isotropicModel2 ψ₁ ψ₂ (r • A) = r • isotropicModel2 ψ₁ ψ₂ A)) ↔
      ∃ ζ η : ℝ, (∀ t s : ℝ, 0 ≤ s → ψ₁ (t, s) = ζ * t) ∧
        (∀ t s : ℝ, 0 < s → ψ₂ (t, s) = 2 * η) := by
  rw [isLinear_isotropicModel2_iff]
  constructor
  · rintro ⟨ζ, η, h⟩
    have heq : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm →
        isotropicModel2 ψ₁ ψ₂ A = isotropicModel2 (fun p ↦ ζ * p.1) (fun _ ↦ 2 * η) A :=
      fun A hA ↦ by rw [h A hA, newtonianModel2_eq_isotropicModel2]
    exact ⟨ζ, η, isotropicModel2_eq_iff.mp heq⟩
  · rintro ⟨ζ, η, h1, h2⟩
    refine ⟨ζ, η, fun A hA ↦ ?_⟩
    rw [newtonianModel2_eq_isotropicModel2]
    exact (isotropicModel2_eq_iff.mpr ⟨h1, h2⟩) A hA

end IsotropyRepresentation2D

/-! ### 4. Thermodynamic Dissipativity and Invariant Discrepancy Analysis -/

section Dissipativity2D

/-- Exact algebraic contraction identity for the viscous stress power `C(A) : A` on symmetric
`2 × 2` matrices: note the exact factor `2` in `2 * ψ₂(ι_A) |dev A|²`. -/
theorem dissipation_isotropicModel2_eq (ψ₁ ψ₂ : ℝ × ℝ → ℝ)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    doubleContract2 (isotropicModel2 ψ₁ ψ₂ A) A =
      ψ₁ (principalInvariants2 A) * A.trace +
        2 * ψ₂ (principalInvariants2 A) * tensorHalfNorm2 (deviatoric2 A) ^ 2 := by
  rw [isotropicModel2_def, doubleContract2_add_left, doubleContract2_smul_left,
    doubleContract2_smul_left, doubleContract2_one_left, doubleContract2_deviatoric2_self hA]
  ring

/-- Velocity-field form of the exact viscous dissipation identity at `x`. -/
theorem dissipation_isotropicModel2_strainRate2_eq (ψ₁ ψ₂ : ℝ × ℝ → ℝ)
    (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) :
    doubleContract2 (isotropicModel2 ψ₁ ψ₂ (strainRate2 u x)) (strainRate2 u x) =
      ψ₁ (principalInvariants2 (strainRate2 u x)) * divergence2 u x +
        2 * ψ₂ (principalInvariants2 (strainRate2 u x)) *
          tensorHalfNorm2 (devStrainRate2 u x) ^ 2 := by
  rw [dissipation_isotropicModel2_eq ψ₁ ψ₂ (isSymm_strainRate2 u x),
    trace_strainRate2_eq_divergence2, devStrainRate2_def]

/-- Sufficiency direction of the pointwise invariant dissipation criterion. -/
theorem dissipation_nonneg_of_psi_nonneg {ψ₁ ψ₂ : ℝ × ℝ → ℝ} {u : VelocityField2}
    {x : EuclideanSpace ℝ (Fin 2)}
    (h1 : 0 ≤ ψ₁ (principalInvariants2 (strainRate2 u x)) * divergence2 u x)
    (h2 : 0 ≤ ψ₂ (principalInvariants2 (strainRate2 u x))) :
    0 ≤ doubleContract2 (isotropicModel2 ψ₁ ψ₂ (strainRate2 u x)) (strainRate2 u x) := by
  rw [dissipation_isotropicModel2_strainRate2_eq]
  have hdev : 0 ≤ 2 * ψ₂ (principalInvariants2 (strainRate2 u x)) *
      tensorHalfNorm2 (devStrainRate2 u x) ^ 2 := by positivity
  linarith

/-- Universal dissipativity implies `0 ≤ ψ₁ (t, 0) * t` on the purely volumetric axis `s = 0`. -/
theorem psi1_zero_shear_nonneg_of_forall_dissipative {ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    (hdiss : ∀ u : VelocityField2, Differentiable ℝ u → ∀ x : EuclideanSpace ℝ (Fin 2),
      0 ≤ doubleContract2 (isotropicModel2 ψ₁ ψ₂ (strainRate2 u x)) (strainRate2 u x))
    (t : ℝ) : 0 ≤ ψ₁ (t, 0) * t := by
  have h := hdiss (canonicalVelocity2 t 0) (differentiable_canonicalVelocity2 t 0) 0
  rw [dissipation_isotropicModel2_strainRate2_eq, devStrainRate2_def,
    strainRate2_canonicalVelocity2, principalInvariants2_canonicalSymm2 le_rfl,
    divergence2_canonicalVelocity2, tensorHalfNorm2_deviatoric2_canonicalSymm2 le_rfl] at h
  linarith

/-- Universal dissipativity implies `0 ≤ ψ₂ (0, s)` for every `s > 0` on the incompressible
pure-shear axis `t = 0`. -/
theorem psi2_incompressible_nonneg_of_forall_dissipative {ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    (hdiss : ∀ u : VelocityField2, Differentiable ℝ u → ∀ x : EuclideanSpace ℝ (Fin 2),
      0 ≤ doubleContract2 (isotropicModel2 ψ₁ ψ₂ (strainRate2 u x)) (strainRate2 u x))
    {s : ℝ} (hs : 0 < s) : 0 ≤ ψ₂ (0, s) := by
  have h := hdiss (canonicalVelocity2 0 s) (differentiable_canonicalVelocity2 0 s) 0
  rw [dissipation_isotropicModel2_strainRate2_eq, devStrainRate2_def,
    strainRate2_canonicalVelocity2, principalInvariants2_canonicalSymm2 hs.le,
    divergence2_canonicalVelocity2, tensorHalfNorm2_deviatoric2_canonicalSymm2 hs.le] at h
  have hsq : 0 < 2 * s ^ 2 := by positivity
  nlinarith

/-- Sharp repaired equivalence when `ψ₁` depends only on `tr(Du)` and `ψ₂` depends only on
`|dev(Du)|`: universal dissipativity holds iff `0 ≤ ψ₁(t) * t` for all `t` and `0 ≤ ψ₂(s)` for
all `s > 0`. -/
theorem dissipation_decoupled_iff (ψ₁_tr ψ₂_dev : ℝ → ℝ) :
    (∀ u : VelocityField2, Differentiable ℝ u → ∀ x : EuclideanSpace ℝ (Fin 2),
      0 ≤ doubleContract2
        (isotropicModel2 (fun p ↦ ψ₁_tr p.1) (fun p ↦ ψ₂_dev p.2) (strainRate2 u x))
        (strainRate2 u x)) ↔
      (∀ t : ℝ, 0 ≤ ψ₁_tr t * t) ∧ (∀ s : ℝ, 0 < s → 0 ≤ ψ₂_dev s) := by
  constructor
  · intro hdiss
    exact ⟨fun t ↦ psi1_zero_shear_nonneg_of_forall_dissipative hdiss t,
      fun s hs ↦ psi2_incompressible_nonneg_of_forall_dissipative hdiss hs⟩
  · rintro ⟨h1, h2⟩ u _ x
    rw [dissipation_isotropicModel2_strainRate2_eq]
    have htr : 0 ≤ ψ₁_tr (divergence2 u x) * divergence2 u x := h1 (divergence2 u x)
    have hdev : 0 ≤ 2 * ψ₂_dev (tensorHalfNorm2 (devStrainRate2 u x)) *
        tensorHalfNorm2 (devStrainRate2 u x) ^ 2 := by
      rcases eq_or_lt_of_le (tensorHalfNorm2_nonneg (devStrainRate2 u x)) with hzero | hpos
      · rw [← hzero]; norm_num
      · have := h2 _ hpos; positivity
    simpa [principalInvariants2_def, trace_strainRate2_eq_divergence2, devStrainRate2_def] using
      add_nonneg htr hdev

/-- If in addition `ψ₂_dev` is continuous at `0`, the decoupled equivalence extends to `s = 0`. -/
theorem dissipation_decoupled_continuous_iff {ψ₁_tr ψ₂_dev : ℝ → ℝ}
    (hcont : ContinuousAt ψ₂_dev 0) :
    (∀ u : VelocityField2, Differentiable ℝ u → ∀ x : EuclideanSpace ℝ (Fin 2),
      0 ≤ doubleContract2
        (isotropicModel2 (fun p ↦ ψ₁_tr p.1) (fun p ↦ ψ₂_dev p.2) (strainRate2 u x))
        (strainRate2 u x)) ↔
      (∀ t : ℝ, 0 ≤ ψ₁_tr t * t) ∧ (∀ s : ℝ, 0 ≤ s → 0 ≤ ψ₂_dev s) := by
  rw [dissipation_decoupled_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun s hs ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun s hs ↦ h2 s hs.le⟩⟩
  rcases eq_or_lt_of_le hs with rfl | hpos
  · exact ge_of_tendsto (hcont.continuousWithinAt (s := Set.Ioi 0))
      (eventually_nhdsWithin_of_forall fun y (hy : y ∈ Set.Ioi 0) ↦ h2 y hy)
  · exact h2 s hpos

/-- Convexity of a dissipation potential `j(t, ·)` on `[0, ∞)` together with
`∂_s j(t, s) = ψ₂(t, s) s` automatically enforces `0 ≤ ψ₂(t, s)` for all `s > 0`. -/
theorem psi2_nonneg_of_convex_potential {j ψ₂ : ℝ × ℝ → ℝ} {t : ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) (fun r ↦ j (t, r)))
    (hderiv : ∀ r : ℝ, 0 ≤ r → HasDerivAt (fun s ↦ j (t, s)) (ψ₂ (t, r) * r) r)
    {s : ℝ} (hs : 0 < s) : 0 ≤ ψ₂ (t, s) := by
  have hmono := hconv.monotoneOn_deriv (fun r hr ↦ (hderiv r hr).differentiableAt)
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs.le hs.le
  rw [(hderiv 0 le_rfl).deriv, (hderiv s hs.le).deriv, mul_zero] at hle
  nlinarith

/-- Concrete `C^∞` linear velocity-field counterexamples demonstrating both sign-flip directions
between the true dissipation `C(Du) : Du` and the un-doubled invariant form
`ψ₁(ι_{Du}) (∇ · u) + ψ₂(ι_{Du}) |Su|²`, while satisfying `C(0) = 0`. -/
theorem dissipation_eq298_factor_two_counterexample :
    (∃ (ψ₁ ψ₂ : ℝ × ℝ → ℝ) (u : VelocityField2),
      ContDiff ℝ ⊤ u ∧ isotropicModel2 ψ₁ ψ₂ 0 = 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        0 < doubleContract2 (isotropicModel2 ψ₁ ψ₂ (strainRate2 u x)) (strainRate2 u x) ∧
        ψ₁ (principalInvariants2 (strainRate2 u x)) * divergence2 u x +
          ψ₂ (principalInvariants2 (strainRate2 u x)) *
            tensorHalfNorm2 (devStrainRate2 u x) ^ 2 < 0) ∧
    (∃ (ψ₁ ψ₂ : ℝ × ℝ → ℝ) (u : VelocityField2),
      ContDiff ℝ ⊤ u ∧ isotropicModel2 ψ₁ ψ₂ 0 = 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        doubleContract2 (isotropicModel2 ψ₁ ψ₂ (strainRate2 u x)) (strainRate2 u x) < 0 ∧
        0 < ψ₁ (principalInvariants2 (strainRate2 u x)) * divergence2 u x +
          ψ₂ (principalInvariants2 (strainRate2 u x)) *
            tensorHalfNorm2 (devStrainRate2 u x) ^ 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let u : VelocityField2 := fun y ↦ A.toEuclideanLin y
  have hu : ContDiff ℝ ⊤ u := contDiff_toEuclideanLin A
  have hDu : ∀ x : EuclideanSpace ℝ (Fin 2),
      strainRate2 u x = Matrix.of ![![1, 1 / 2], ![1 / 2, 1]] := fun x ↦ by
    change strainRate2 (fun y ↦ A.toEuclideanLin y) x = _
    rw [strainRate2_toEuclideanLin]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.infinitesimalStrain_apply, A] <;> norm_num
  have hdiv : ∀ x : EuclideanSpace ℝ (Fin 2), divergence2 u x = 2 := fun x ↦ by
    rw [← trace_strainRate2_eq_divergence2, hDu x]; simp [Matrix.trace, Fin.sum_univ_two]; norm_num
  have hdev_sq : ∀ x : EuclideanSpace ℝ (Fin 2),
      tensorHalfNorm2 (devStrainRate2 u x) ^ 2 = 1 / 4 := fun x ↦ by
    rw [devStrainRate2_def, tensorHalfNorm2_deviatoric2_sq_of_isSymm (isSymm_strainRate2 u x),
      hDu x]; norm_num
  have hdev_norm : ∀ x : EuclideanSpace ℝ (Fin 2),
      tensorHalfNorm2 (devStrainRate2 u x) = 1 / 2 := fun x ↦ by
    rw [← Real.sqrt_sq (tensorHalfNorm2_nonneg (devStrainRate2 u x)), hdev_sq x,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hinv : ∀ x : EuclideanSpace ℝ (Fin 2),
      principalInvariants2 (strainRate2 u x) = (2, 1 / 2) := fun x ↦ by
    rw [principalInvariants2_def, trace_strainRate2_eq_divergence2, hdiv x, ← devStrainRate2_def,
      hdev_norm x]
  refine ⟨⟨fun p ↦ -p.1 / 8, fun _ ↦ 3 / 2, u, hu,
      (isotropicModel2_zero_eq_zero_iff _ _).mpr (by norm_num), fun x ↦ ?_⟩,
    ⟨fun p ↦ p.1 / 8, fun _ ↦ -3 / 2, u, hu,
      (isotropicModel2_zero_eq_zero_iff _ _).mpr (by norm_num), fun x ↦ ?_⟩⟩ <;>
    · rw [dissipation_isotropicModel2_strainRate2_eq, hinv x, hdiv x, hdev_sq x]; norm_num

private noncomputable def bumpA (t : ℝ) : ℝ := t / (1 + t ^ 2)
private noncomputable def bumpA' (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2) ^ 2
private noncomputable def bumpA'' (t : ℝ) : ℝ := 2 * t * (t ^ 2 - 3) / (1 + t ^ 2) ^ 3
private noncomputable def bumpB (s : ℝ) : ℝ := s ^ 2 / (1 + s ^ 2)
private noncomputable def bumpB' (s : ℝ) : ℝ := 2 * s / (1 + s ^ 2) ^ 2
private noncomputable def bumpB'' (s : ℝ) : ℝ := 2 * (1 - 3 * s ^ 2) / (1 + s ^ 2) ^ 3

private lemma one_add_sq_pos (r : ℝ) : 0 < 1 + r ^ 2 := by positivity
private lemma one_add_sq_ne_zero (r : ℝ) : 1 + r ^ 2 ≠ 0 := (one_add_sq_pos r).ne'

private lemma hasDerivAt_one_add_sq (r : ℝ) : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * r) r := by
  convert (hasDerivAt_pow 2 r).const_add 1 using 1; ring
private lemma hasDerivAt_one_add_sq_sq (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ 2) (4 * r * (1 + r ^ 2)) r := by
  convert (hasDerivAt_one_add_sq r).fun_pow 2 using 1; ring

private lemma hasDerivAt_bumpA (t : ℝ) : HasDerivAt bumpA (bumpA' t) t := by
  have hd : (1 * (1 + t ^ 2) - t * (2 * t)) / (1 + t ^ 2) ^ 2 = bumpA' t := by
    rw [bumpA']; field_simp [one_add_sq_ne_zero t]; ring
  rw [← hd]
  exact (hasDerivAt_id' t).fun_div (hasDerivAt_one_add_sq t) (one_add_sq_ne_zero t)

private lemma hasDerivAt_bumpA' (t : ℝ) : HasDerivAt bumpA' (bumpA'' t) t := by
  have hnum : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (-(2 * t)) t := by
    convert (hasDerivAt_pow 2 t).const_sub 1 using 1; ring
  have hd : (-(2 * t) * (1 + t ^ 2) ^ 2 - (1 - t ^ 2) * (4 * t * (1 + t ^ 2))) /
      ((1 + t ^ 2) ^ 2) ^ 2 = bumpA'' t := by
    rw [bumpA'']; field_simp [one_add_sq_ne_zero t]; ring
  rw [← hd]
  exact hnum.fun_div (hasDerivAt_one_add_sq_sq t) (pow_ne_zero 2 (one_add_sq_ne_zero t))

private lemma hasDerivAt_bumpB (s : ℝ) : HasDerivAt bumpB (bumpB' s) s := by
  have hnum : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
    convert hasDerivAt_pow 2 s using 1; ring
  have hd : (2 * s * (1 + s ^ 2) - s ^ 2 * (2 * s)) / (1 + s ^ 2) ^ 2 = bumpB' s := by
    rw [bumpB']; field_simp [one_add_sq_ne_zero s]; ring
  rw [← hd]
  exact hnum.fun_div (hasDerivAt_one_add_sq s) (one_add_sq_ne_zero s)

private lemma hasDerivAt_bumpB' (s : ℝ) : HasDerivAt bumpB' (bumpB'' s) s := by
  have hnum : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by
    convert (hasDerivAt_id' s).const_mul 2 using 1; ring
  have hd : (2 * (1 + s ^ 2) ^ 2 - 2 * s * (4 * s * (1 + s ^ 2))) /
      ((1 + s ^ 2) ^ 2) ^ 2 = bumpB'' s := by
    rw [bumpB'']; field_simp [one_add_sq_ne_zero s]; ring
  rw [← hd]
  exact hnum.fun_div (hasDerivAt_one_add_sq_sq s) (pow_ne_zero 2 (one_add_sq_ne_zero s))

private lemma abs_bumpA_le (t : ℝ) : |bumpA t| ≤ 1 / 2 := by
  rw [bumpA, abs_div, abs_of_pos (one_add_sq_pos t), div_le_iff₀ (one_add_sq_pos t)]
  nlinarith [sq_nonneg (1 - |t|), sq_abs t]
private lemma abs_bumpA'_le (t : ℝ) : |bumpA' t| ≤ 1 := by
  rw [bumpA', abs_div, abs_of_pos (pow_pos (one_add_sq_pos t) 2),
    div_le_one (pow_pos (one_add_sq_pos t) 2)]
  have h1 : |1 - t ^ 2| ≤ 1 + t ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
  nlinarith [sq_nonneg t]
private lemma abs_bumpA''_le (t : ℝ) : |bumpA'' t| ≤ 3 := by
  rw [bumpA'', abs_div, abs_of_pos (pow_pos (one_add_sq_pos t) 3),
    div_le_iff₀ (pow_pos (one_add_sq_pos t) 3)]
  have h2t : |2 * t| ≤ 1 + t ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]; nlinarith [sq_nonneg (1 - |t|), sq_abs t]
  have h3t : |t ^ 2 - 3| ≤ 3 * (1 + t ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
  have hmul : |2 * t * (t ^ 2 - 3)| ≤ (1 + t ^ 2) * (3 * (1 + t ^ 2)) := by
    rw [abs_mul]; exact mul_le_mul h2t h3t (abs_nonneg _) (one_add_sq_pos t).le
  have hpow : (1 + t ^ 2) ^ 2 ≤ (1 + t ^ 2) ^ 3 :=
    le_mul_of_one_le_right (sq_nonneg _) (by linarith [sq_nonneg t])
  nlinarith
private lemma bumpB_nonneg (s : ℝ) : 0 ≤ bumpB s := by dsimp only [bumpB]; positivity
private lemma bumpB_le_one (s : ℝ) : bumpB s ≤ 1 := by
  rw [bumpB, div_le_one (one_add_sq_pos s)]; linarith
private lemma bumpB_le_half_self {s : ℝ} (hs : 0 ≤ s) : bumpB s ≤ s / 2 := by
  rw [bumpB, div_le_div_iff₀ (one_add_sq_pos s) (by norm_num)]
  nlinarith [mul_nonneg hs (sq_nonneg (s - 1))]
private lemma abs_bumpB'_le (s : ℝ) : |bumpB' s| ≤ 1 := by
  rw [bumpB', abs_div, abs_of_pos (pow_pos (one_add_sq_pos s) 2),
    div_le_one (pow_pos (one_add_sq_pos s) 2), abs_mul, abs_of_nonneg (by norm_num)]
  nlinarith [sq_nonneg (1 - |s|), sq_abs s, sq_nonneg s]
private lemma abs_bumpB''_le (s : ℝ) : |bumpB'' s| ≤ 6 := by
  rw [bumpB'', abs_div, abs_of_pos (pow_pos (one_add_sq_pos s) 3),
    div_le_iff₀ (pow_pos (one_add_sq_pos s) 3)]
  have hnum : |2 * (1 - 3 * s ^ 2)| ≤ 6 * (1 + s ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
  have hpow : 1 + s ^ 2 ≤ (1 + s ^ 2) ^ 3 := by
    calc 1 + s ^ 2 ≤ (1 + s ^ 2) * (1 + s ^ 2) ^ 2 :=
          le_mul_of_one_le_right (one_add_sq_pos s).le (by nlinarith [sq_nonneg s])
      _ = (1 + s ^ 2) ^ 3 := by ring
  linarith

private noncomputable def coupledPotential (p : ℝ × ℝ) : ℝ :=
  10 * p.1 ^ 2 + 10 * p.2 ^ 2 - bumpA p.1 * bumpB p.2
private noncomputable def coupledPsi1 (p : ℝ × ℝ) : ℝ := 20 * p.1 - bumpA' p.1 * bumpB p.2
private noncomputable def coupledPsi2 (p : ℝ × ℝ) : ℝ :=
  20 - 2 * p.1 / ((1 + p.1 ^ 2) * (1 + p.2 ^ 2) ^ 2)

private lemma strictConvexOn_coupledPotential : StrictConvexOn ℝ Set.univ coupledPotential := by
  refine ⟨convex_univ, fun p _ q _ hpq a b ha hb hab ↦ ?_⟩
  let u : ℝ := q.1 - p.1
  let v : ℝ := q.2 - p.2
  have huv_pos : 0 < u ^ 2 + v ^ 2 := by
    by_contra hle; push Not at hle
    exact hpq (Prod.ext (by nlinarith [sq_nonneg u, sq_nonneg v])
      (by nlinarith [sq_nonneg u, sq_nonneg v]))
  let α : ℝ → ℝ := fun r ↦ p.1 + r * u
  let β : ℝ → ℝ := fun r ↦ p.2 + r * v
  let f : ℝ → ℝ := fun r ↦ coupledPotential (α r, β r)
  let f' : ℝ → ℝ := fun r ↦ 20 * α r * u + 20 * β r * v -
    (u * bumpA' (α r) * bumpB (β r) + bumpA (α r) * (v * bumpB' (β r)))
  let f'' : ℝ → ℝ := fun r ↦ 20 * u ^ 2 + 20 * v ^ 2 -
    (u ^ 2 * bumpA'' (α r) * bumpB (β r) + 2 * u * v * bumpA' (α r) * bumpB' (β r) +
      v ^ 2 * bumpA (α r) * bumpB'' (β r))
  have hα : ∀ r : ℝ, HasDerivAt α u r := fun r ↦ by
    change HasDerivAt (fun x ↦ p.1 + x * u) u r
    convert (hasDerivAt_const r p.1).fun_add ((hasDerivAt_id' r).fun_mul (hasDerivAt_const r u))
      using 1; ring
  have hβ : ∀ r : ℝ, HasDerivAt β v r := fun r ↦ by
    change HasDerivAt (fun x ↦ p.2 + x * v) v r
    convert (hasDerivAt_const r p.2).fun_add ((hasDerivAt_id' r).fun_mul (hasDerivAt_const r v))
      using 1; ring
  have hf1 : ∀ r : ℝ, HasDerivAt f (f' r) r := fun r ↦ by
    have h1 : HasDerivAt (fun x ↦ 10 * α x ^ 2) (20 * α r * u) r := by
      convert (((hα r).fun_pow 2).const_mul 10) using 1; ring
    have h2 : HasDerivAt (fun x ↦ 10 * β x ^ 2) (20 * β r * v) r := by
      convert (((hβ r).fun_pow 2).const_mul 10) using 1; ring
    have hA : HasDerivAt (fun x ↦ bumpA (α x)) (bumpA' (α r) * u) r :=
      (hasDerivAt_bumpA (α r)).comp r (hα r)
    have hB : HasDerivAt (fun x ↦ bumpB (β x)) (bumpB' (β r) * v) r :=
      (hasDerivAt_bumpB (β r)).comp r (hβ r)
    change HasDerivAt (fun x ↦ 10 * α x ^ 2 + 10 * β x ^ 2 - bumpA (α x) * bumpB (β x)) (f' r) r
    convert (h1.fun_add h2).fun_sub (hA.fun_mul hB) using 1; dsimp only [f']; ring
  have hf2 : ∀ r : ℝ, HasDerivAt f' (f'' r) r := fun r ↦ by
    have h1 : HasDerivAt (fun x ↦ 20 * α x * u) (20 * u ^ 2) r := by
      convert (((hα r).const_mul 20).mul_const u) using 1; ring
    have h2 : HasDerivAt (fun x ↦ 20 * β x * v) (20 * v ^ 2) r := by
      convert (((hβ r).const_mul 20).mul_const v) using 1; ring
    have hA := (hasDerivAt_bumpA (α r)).comp r (hα r)
    have hA' := (hasDerivAt_bumpA' (α r)).comp r (hα r)
    have hB := (hasDerivAt_bumpB (β r)).comp r (hβ r)
    have hB' := (hasDerivAt_bumpB' (β r)).comp r (hβ r)
    have hderiv := (h1.fun_add h2).fun_sub
      (((hA'.const_mul u).fun_mul hB).fun_add (hA.fun_mul (hB'.const_mul v)))
    have hd : (20 * u ^ 2 + 20 * v ^ 2 -
        ((u * (bumpA'' (α r) * u) * bumpB (β r) + u * bumpA' (α r) * (bumpB' (β r) * v)) +
          (bumpA' (α r) * u * (v * bumpB' (β r)) + bumpA (α r) * (v * (bumpB'' (β r) * v))))) =
        f'' r := by
      dsimp only [f'']; ring
    change HasDerivAt (fun x ↦ 20 * α x * u + 20 * β x * v -
      (u * bumpA' (α x) * bumpB (β x) + bumpA (α x) * (v * bumpB' (β x)))) (f'' r) r
    rw [← hd]; exact hderiv
  have hf_d2 : ∀ r : ℝ, 0 < (deriv^[2] f) r := fun r ↦ by
    have hderiv_f : deriv f = f' := funext fun x ↦ (hf1 x).deriv
    change 0 < deriv (deriv f) r; rw [hderiv_f, (hf2 r).deriv]
    have hBnn : 0 ≤ bumpB (β r) := bumpB_nonneg (β r)
    have ht1 : |u ^ 2 * bumpA'' (α r) * bumpB (β r)| ≤ 3 * u ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_nonneg hBnn]
      calc u ^ 2 * |bumpA'' (α r)| * bumpB (β r) ≤ u ^ 2 * 3 * 1 := by
            gcongr; exacts [abs_bumpA''_le (α r), bumpB_le_one (β r)]
        _ = 3 * u ^ 2 := by ring
    have ht2 : |2 * u * v * bumpA' (α r) * bumpB' (β r)| ≤ u ^ 2 + v ^ 2 := by
      have hprod : |bumpA' (α r) * bumpB' (β r)| ≤ 1 := by
        rw [abs_mul]; have := abs_bumpA'_le (α r); have := abs_bumpB'_le (β r)
        nlinarith [abs_nonneg (bumpA' (α r)), abs_nonneg (bumpB' (β r))]
      have h2uv : |2 * u * v| ≤ u ^ 2 + v ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
        nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
      calc |2 * u * v * bumpA' (α r) * bumpB' (β r)|
          = |2 * u * v| * |bumpA' (α r) * bumpB' (β r)| := by rw [← abs_mul]; ring_nf
        _ ≤ (u ^ 2 + v ^ 2) * 1 := mul_le_mul h2uv hprod (abs_nonneg _) (by positivity)
        _ = u ^ 2 + v ^ 2 := mul_one _
    have ht3 : |v ^ 2 * bumpA (α r) * bumpB'' (β r)| ≤ 3 * v ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg v)]
      calc v ^ 2 * |bumpA (α r)| * |bumpB'' (β r)| ≤ v ^ 2 * (1 / 2) * 6 := by
            gcongr; exacts [abs_bumpA_le (α r), abs_bumpB''_le (β r)]
        _ = 3 * v ^ 2 := by ring
    dsimp only [f'']; linarith [(abs_le.mp ht1).2, (abs_le.mp ht2).2, (abs_le.mp ht3).2]
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun r ↦ (hf1 r).continuousAt
  have hsc := (strictConvexOn_univ_of_deriv2_pos hf_cont hf_d2).2
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (by norm_num) ha hb hab
  have ha_eq : a = 1 - b := by linarith
  have hpt : a • p + b • q = (α (a • 0 + b • 1), β (a • 0 + b • 1)) := by
    rw [ha_eq]; ext <;> simp [α, β, u, v] <;> ring
  have hf0 : f 0 = coupledPotential p := by simp [f, α, β]
  have hf1_val : f 1 = coupledPotential q := by
    simp only [f, α, β, u, v, one_mul]; congr 1; ext <;> ring
  rw [hpt]; simpa only [f, hf0, hf1_val, smul_eq_mul] using hsc

private lemma coupled_dissipation_bound (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (79 / 4 : ℝ) * t ^ 2 - (1 / 4 : ℝ) * s ^ 2 ≤ coupledPsi1 (t, s) * t ∧
      19 ≤ coupledPsi2 (t, s) := by
  have hcross : |t * (bumpA' t * bumpB s)| ≤ (1 / 4 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * s ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (bumpB_nonneg s)]
    have hprod : |bumpA' t| * bumpB s ≤ 1 * (s / 2) :=
      mul_le_mul (abs_bumpA'_le t) (bumpB_le_half_self hs) (bumpB_nonneg s) zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left hprod (abs_nonneg t), sq_nonneg (|t| - s), sq_abs t]
  have hexp : coupledPsi1 (t, s) * t = 20 * t ^ 2 - t * (bumpA' t * bumpB s) := by
    dsimp only [coupledPsi1]; ring
  refine ⟨by linarith [hexp, (abs_le.mp hcross).2], ?_⟩
  dsimp only [coupledPsi2]
  set q : ℝ := 2 * t / ((1 + t ^ 2) * (1 + s ^ 2) ^ 2)
  have hden_pos : 0 < (1 + t ^ 2) * (1 + s ^ 2) ^ 2 := by positivity
  have hbound : q ≤ 1 := by
    dsimp only [q]; rw [div_le_one hden_pos]
    have h2t : 2 * t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (1 - t)]
    have h1s : 1 ≤ (1 + s ^ 2) ^ 2 := by nlinarith [sq_nonneg s]
    nlinarith [one_add_sq_pos t]
  rw [show (19 : ℝ) = 20 - 1 by norm_num]
  exact sub_le_sub_left hbound 20

/-- Even when `C(0) = 0`, `C` is generated by a globally strictly convex `C^∞` potential `j`
satisfying `∂_t j = ψ₁` and `∂_s j = ψ₂ s`, and both `C(Du) : Du ≥ 0` and the un-doubled
invariant inequality hold for every differentiable velocity field `u`, the decoupled condition
`ψ₁(ι_{Du})(∇ · u) ≥ 0` can fail on a `C^∞` linear velocity field. -/
theorem dissipation_coupled_eq304_counterexample :
    ∃ (j ψ₁ ψ₂ : ℝ × ℝ → ℝ),
      ContDiff ℝ ⊤ j ∧ StrictConvexOn ℝ Set.univ j ∧
      (∀ t s : ℝ, HasDerivAt (fun r ↦ j (r, s)) (ψ₁ (t, s)) t) ∧
      (∀ t s : ℝ, HasDerivAt (fun r ↦ j (t, r)) (ψ₂ (t, s) * s) s) ∧
      isotropicModel2 ψ₁ ψ₂ 0 = 0 ∧
      (∀ u : VelocityField2, Differentiable ℝ u → ∀ x : EuclideanSpace ℝ (Fin 2),
        0 ≤ doubleContract2 (isotropicModel2 ψ₁ ψ₂ (strainRate2 u x)) (strainRate2 u x)) ∧
      (∀ u : VelocityField2, Differentiable ℝ u → ∀ x : EuclideanSpace ℝ (Fin 2),
        0 ≤ ψ₁ (principalInvariants2 (strainRate2 u x)) * divergence2 u x +
          ψ₂ (principalInvariants2 (strainRate2 u x)) *
            tensorHalfNorm2 (devStrainRate2 u x) ^ 2) ∧
      (∃ u : VelocityField2, ContDiff ℝ ⊤ u ∧ ∀ x : EuclideanSpace ℝ (Fin 2),
        ψ₁ (principalInvariants2 (strainRate2 u x)) * divergence2 u x < 0) := by
  refine ⟨coupledPotential, coupledPsi1, coupledPsi2, ?_, strictConvexOn_coupledPotential,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_const.mul (contDiff_fst.pow 2)).add
      (contDiff_const.mul (contDiff_snd.pow 2))).sub
      ((contDiff_fst.div (contDiff_const.add (contDiff_fst.pow 2))
        fun p ↦ one_add_sq_ne_zero p.1).mul
        ((contDiff_snd.pow 2).div (contDiff_const.add (contDiff_snd.pow 2))
          fun p ↦ one_add_sq_ne_zero p.2))
  · intro t s
    change HasDerivAt (fun r : ℝ ↦ 10 * r ^ 2 + 10 * s ^ 2 - bumpA r * bumpB s) _ t
    have h1 : HasDerivAt (fun r : ℝ ↦ 10 * r ^ 2 + 10 * s ^ 2) (20 * t) t := by
      convert (((hasDerivAt_pow 2 t).const_mul 10).add_const (10 * s ^ 2)) using 1; ring
    convert h1.fun_sub ((hasDerivAt_bumpA t).mul_const (bumpB s)) using 1; rfl
  · intro t s
    change HasDerivAt (fun r : ℝ ↦ 10 * t ^ 2 + 10 * r ^ 2 - bumpA t * bumpB r) _ s
    have h1 : HasDerivAt (fun r : ℝ ↦ 10 * t ^ 2 + 10 * r ^ 2) (20 * s) s := by
      convert (((hasDerivAt_pow 2 s).const_mul 10).const_add (10 * t ^ 2)) using 1; ring
    convert h1.fun_sub ((hasDerivAt_bumpB s).const_mul (bumpA t)) using 1
    rw [coupledPsi2, bumpA, bumpB']; field_simp [one_add_sq_ne_zero t, one_add_sq_ne_zero s]
  · rw [isotropicModel2_zero_eq_zero_iff]; simp [coupledPsi1, bumpB]
  · intro u _ x
    rw [dissipation_isotropicModel2_strainRate2_eq, devStrainRate2_def,
      principalInvariants2_def, trace_strainRate2_eq_divergence2]
    set s := tensorHalfNorm2 (deviatoric2 (strainRate2 u x))
    rcases coupled_dissipation_bound (divergence2 u x) (tensorHalfNorm2_nonneg _) with ⟨h1, hψ₂⟩
    have h2 : 38 * s ^ 2 ≤ 2 * coupledPsi2 (divergence2 u x, s) * s ^ 2 := by
      nlinarith [sq_nonneg s]
    linarith [sq_nonneg (divergence2 u x), sq_nonneg s]
  · intro u _ x
    rw [devStrainRate2_def, principalInvariants2_def, trace_strainRate2_eq_divergence2]
    set s := tensorHalfNorm2 (deviatoric2 (strainRate2 u x))
    rcases coupled_dissipation_bound (divergence2 u x) (tensorHalfNorm2_nonneg _) with ⟨h1, hψ₂⟩
    have h2 : 19 * s ^ 2 ≤ coupledPsi2 (divergence2 u x, s) * s ^ 2 := by nlinarith [sq_nonneg s]
    linarith [sq_nonneg (divergence2 u x), sq_nonneg s]
  · refine ⟨canonicalVelocity2 (1 / 100) 1, contDiff_canonicalVelocity2 (1 / 100) 1, fun x ↦ ?_⟩
    rw [strainRate2_canonicalVelocity2, principalInvariants2_canonicalSymm2 zero_le_one,
      divergence2_canonicalVelocity2]
    norm_num [coupledPsi1, bumpA', bumpB]

/-- Without a convex potential, universal dissipativity (even together with `C(0) = 0` and the
un-doubled invariant inequality) does not imply `ψ₂(ι_{Du}) ≥ 0` when `ψ₂` depends on `tr Du`. -/
theorem dissipation_coupled_psi2_neg_counterexample :
    ∃ (ψ₁ ψ₂ : ℝ × ℝ → ℝ), isotropicModel2 ψ₁ ψ₂ 0 = 0 ∧
      (∀ u : VelocityField2, Differentiable ℝ u → ∀ x : EuclideanSpace ℝ (Fin 2),
        0 ≤ doubleContract2 (isotropicModel2 ψ₁ ψ₂ (strainRate2 u x)) (strainRate2 u x)) ∧
      (∀ u : VelocityField2, Differentiable ℝ u → ∀ x : EuclideanSpace ℝ (Fin 2),
        0 ≤ ψ₁ (principalInvariants2 (strainRate2 u x)) * divergence2 u x +
          ψ₂ (principalInvariants2 (strainRate2 u x)) *
            tensorHalfNorm2 (devStrainRate2 u x) ^ 2) ∧
      (∃ u : VelocityField2, ContDiff ℝ ⊤ u ∧ ∀ x : EuclideanSpace ℝ (Fin 2),
        ψ₂ (principalInvariants2 (strainRate2 u x)) < 0) := by
  let ψ₁ : ℝ × ℝ → ℝ := fun p ↦ p.1
  let ψ₂ : ℝ × ℝ → ℝ := fun p ↦ -(p.1 ^ 2) / (4 * (1 + p.2 ^ 2))
  have hbound : ∀ t s : ℝ, -(t ^ 2 / 4) ≤ ψ₂ (t, s) * s ^ 2 := fun t s ↦ by
    have hden : 0 < 1 + s ^ 2 := one_add_sq_pos s
    have hle : s ^ 2 / (1 + s ^ 2) ≤ 1 := by rw [div_le_one hden]; linarith
    have hmul : ψ₂ (t, s) * s ^ 2 = -(t ^ 2 / 4) * (s ^ 2 / (1 + s ^ 2)) := by
      dsimp only [ψ₂]; field_simp [hden.ne']
    rw [hmul]; nlinarith [sq_nonneg t]
  refine ⟨ψ₁, ψ₂, (isotropicModel2_zero_eq_zero_iff ψ₁ ψ₂).mpr rfl, ?_, ?_, ?_⟩
  · intro u _ x
    rw [dissipation_isotropicModel2_strainRate2_eq, devStrainRate2_def,
      principalInvariants2_def, trace_strainRate2_eq_divergence2]
    have hb := hbound (divergence2 u x) (tensorHalfNorm2 (deviatoric2 (strainRate2 u x)))
    dsimp only [ψ₁] at *; linarith [sq_nonneg (divergence2 u x)]
  · intro u _ x
    rw [devStrainRate2_def, principalInvariants2_def, trace_strainRate2_eq_divergence2]
    have hb := hbound (divergence2 u x) (tensorHalfNorm2 (deviatoric2 (strainRate2 u x)))
    dsimp only [ψ₁] at *; linarith [sq_nonneg (divergence2 u x)]
  · refine ⟨canonicalVelocity2 1 1, contDiff_canonicalVelocity2 1 1, fun x ↦ ?_⟩
    rw [strainRate2_canonicalVelocity2, principalInvariants2_canonicalSymm2 zero_le_one]
    norm_num [ψ₂]

end Dissipativity2D

end Papers.arxiv_2511_10452
