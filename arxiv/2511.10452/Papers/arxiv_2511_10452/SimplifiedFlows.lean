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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2511_10452.Isotropy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simplified Flow Configurations and Reduced Dissipation Potential

Formalization of Subsection 2.2 (lines 316–374) of Gonzalo G. de Diego and Georg Stadler,
*"Learning parameter-dependent shear viscosity from data, with application to sea and land ice"*,
`arXiv:2511.10452`, under standard Lean axioms.

## Main declarations

- **1D horizontal shear flow**: `effectiveShearViscosity`, `shearVelocity2`,
  `hasFDerivAt_shearVelocity2`, `velocityGrad2_shearVelocity2`, `divergence2_shearVelocity2`,
  `strainRate2_shearVelocity2`, `devStrainRate2_shearVelocity2`,
  `tensorHalfNorm2_devStrainRate2_shearVelocity2`,
  `principalInvariants2_strainRate2_shearVelocity2`, `cauchyStress2_shearVelocity2_apply_01`,
  `cauchyStress2_shearVelocity2_apply_10`, `cauchyStress2_shearVelocity2_apply_00`,
  `cauchyStress2_shearVelocity2_apply_11`, `matrixDiv2`, `scalarGrad2`, `convectiveAccel2`,
  `materialDeriv2`, `convectiveAccel2_shearVelocity2_eq_zero`, `materialDeriv2_shearVelocity2`,
  `momentumBalance_shearVelocity2_iff`.
- **2D incompressible flow reduction**: `devStrainRate2_eq_strainRate2_of_divergence2_eq_zero`,
  `principalInvariants2_of_divergence2_eq_zero`, `hydrostaticPressure2`,
  `hydrostaticPressure2_cauchyStress2_of_divergence2_eq_zero`,
  `cauchyStress2_eq_hydrostatic_add_effectiveShear_of_divergence2_eq_zero`,
  `matrixDiv2_neg_smul_one_eq_neg_scalarGrad2`, `momentumBalance_incompressible_eq`.
- **Reduced dissipation potential**: `reducedDissipationPotential`,
  `hasDerivAt_reducedDissipationPotential_of_pos`, `hasDerivWithinAt_reducedDissipationPotential`,
  `hasDerivAt_reducedDissipationPotential`, `continuousOn_reducedDissipationPotential`,
  `strictConvexOn_reducedDissipationPotential_iff_strictMonoOn`,
  `reducedDissipationPotential_nonneg`, `effectiveShearViscosity_nonneg_of_forall_dissipative`,
  `effectiveShearViscosity_nonneg_of_forall_dissipative_continuousAt`,
  `hasDerivAt_comp_half_abs_reducedDissipationPotential`,
  `reducedDissipation_eq363_factor_two_counterexample`.

## Formalization Notes

- **Factor-of-2 convention in eq. (363) vs. eq. (335)**: Under `|A|^2 = (1 / 2) tr(A^2)` (line 227),
  for 1D shear flow `|Su| = (1 / 2) |∂_y u|` and `(d/dε)|_{ε=0} j_red((1/2)|u' + ε v'|) =
  (1 / 4) ψ((1 / 2)|u'|) u' v'`. Thus `j_red(|Su|) = ∫_0^{|Su|} ψ(s) s ds` gives a first
  variation of `-(1 / 4) (ψ((1 / 2)|u'|) u')'` instead of `-(1 / 2) (ψ((1 / 2)|u'|) u')'`
  (eq. 335), requiring `2 ∫_0^{|Su|} ψ(s) s ds`. Witnessed by
  `reducedDissipation_eq363_factor_two_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2511_10452

open MeasureTheory Set Topology Filter
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 4. Simplified Configurations: 1D Shear Flow and 2D Incompressible Flow -/

section SimplifiedConfigurations

/-- Effective shear viscosity `ψ(s) := ψ₂(0, s)` for trace-free strain rates. -/
def effectiveShearViscosity (ψ₂ : ℝ × ℝ → ℝ) (s : ℝ) : ℝ := ψ₂ (0, s)

theorem effectiveShearViscosity_def (ψ₂ : ℝ × ℝ → ℝ) (s : ℝ) :
    effectiveShearViscosity ψ₂ s = ψ₂ (0, s) := rfl

@[simp, grind =]
theorem effectiveShearViscosity_apply (ψ₂ : ℝ × ℝ → ℝ) (s : ℝ) :
    effectiveShearViscosity ψ₂ s = ψ₂ (0, s) := rfl

/-- Planar 1D horizontal shear velocity field `(x₀, x₁) ↦ (u(x₁), 0)`. -/
noncomputable def shearVelocity2 (u : ℝ → ℝ) : VelocityField2 := fun x ↦ !₂[u (x 1), 0]

theorem shearVelocity2_def (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearVelocity2 u x = !₂[u (x 1), 0] := rfl

@[simp, grind =]
theorem shearVelocity2_apply_zero (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearVelocity2 u x 0 = u (x 1) := rfl

@[simp, grind =]
theorem shearVelocity2_apply_one (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearVelocity2 u x 1 = 0 := rfl

/-- Fréchet derivative of `shearVelocity2 u` at `x` when `u` is differentiable at `x 1`. -/
theorem hasFDerivAt_shearVelocity2 {u : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u (x 1)) :
    HasFDerivAt (shearVelocity2 u)
      (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)
        (EuclideanSpace.single (0 : Fin 2) (deriv u (x 1)))) x := by
  rw [show ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)
        (EuclideanSpace.single (0 : Fin 2) (deriv u (x 1))) =
      (deriv u (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) by
    ext v i; fin_cases i <;> simp [EuclideanSpace.single, smul_eq_mul, mul_comm]]
  rw [show shearVelocity2 u = fun z : EuclideanSpace ℝ (Fin 2) ↦
      u (z 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) by
    ext z i; fin_cases i <;> simp [shearVelocity2_def, PiLp.smul_apply, EuclideanSpace.single]]
  exact (hu.hasDerivAt.comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt).smul_const
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

/-- Spatial velocity gradient of `shearVelocity2 u`. -/
theorem velocityGrad2_shearVelocity2 {u : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u (x 1)) :
    velocityGrad2 (shearVelocity2 u) x = Matrix.of ![![0, deriv u (x 1)], ![0, 0]] := by
  ext i j; rw [velocityGrad2_apply, (hasFDerivAt_shearVelocity2 hu).fderiv]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single]

/-- Spatial divergence of `shearVelocity2 u` vanishes: `∇ · (u(y), 0) = 0`. -/
theorem divergence2_shearVelocity2 {u : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u (x 1)) : divergence2 (shearVelocity2 u) x = 0 := by
  rw [divergence2_eq_sum, velocityGrad2_shearVelocity2 hu]; simp

/-- Symmetric strain-rate tensor of `shearVelocity2 u`. -/
theorem strainRate2_shearVelocity2 {u : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u (x 1)) :
    strainRate2 (shearVelocity2 u) x =
      Matrix.of ![![0, (1 / 2 : ℝ) * deriv u (x 1)], ![(1 / 2 : ℝ) * deriv u (x 1), 0]] := by
  ext i j; rw [strainRate2_apply, velocityGrad2_shearVelocity2 hu]
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- Deviatoric strain-rate tensor coincides with `strainRate2` for 1D horizontal shear flow. -/
theorem devStrainRate2_shearVelocity2 {u : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u (x 1)) :
    devStrainRate2 (shearVelocity2 u) x = strainRate2 (shearVelocity2 u) x := by
  rw [devStrainRate2_def, deviatoric2_eq_self_iff, trace_strainRate2_eq_divergence2,
    divergence2_shearVelocity2 hu]

/-- Scaled deviatoric strain-rate norm `|S u| = (1 / 2) |∂_y u|` for 1D horizontal shear flow. -/
theorem tensorHalfNorm2_devStrainRate2_shearVelocity2 {u : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u (x 1)) :
    tensorHalfNorm2 (devStrainRate2 (shearVelocity2 u) x) = (1 / 2 : ℝ) * |deriv u (x 1)| := by
  rw [devStrainRate2_def, tensorHalfNorm2_deviatoric2_of_isSymm (isSymm_strainRate2 _ _),
    strainRate2_shearVelocity2 hu]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, zero_div,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)]

/-- Principal invariants `ι_{Du} = (0, (1 / 2) |∂_y u|)` for 1D horizontal shear flow. -/
theorem principalInvariants2_strainRate2_shearVelocity2 {u : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u (x 1)) :
    principalInvariants2 (strainRate2 (shearVelocity2 u) x) =
      (0, (1 / 2 : ℝ) * |deriv u (x 1)|) := by
  rw [principalInvariants2_def, trace_strainRate2_eq_divergence2, divergence2_shearVelocity2 hu,
    ← devStrainRate2_def, tensorHalfNorm2_devStrainRate2_shearVelocity2 hu]

/-- Off-diagonal shear stress `σ_{01} = (1 / 2) ψ((1 / 2) |∂_y u|) ∂_y u` in 1D shear flow. -/
theorem cauchyStress2_shearVelocity2_apply_01 (ψ₁ ψ₂ : ℝ × ℝ → ℝ) {p u : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u (x 1)) :
    cauchyStress2 (p (x 1)) (isotropicModel2 ψ₁ ψ₂) (strainRate2 (shearVelocity2 u) x) 0 1 =
      (1 / 2 : ℝ) * effectiveShearViscosity ψ₂ ((1 / 2 : ℝ) * |deriv u (x 1)|) *
        deriv u (x 1) := by
  rw [cauchyStress2_def, isotropicModel2_def, principalInvariants2_strainRate2_shearVelocity2 hu,
    ← devStrainRate2_def, devStrainRate2_shearVelocity2 hu, strainRate2_shearVelocity2 hu]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne Fin.zero_ne_one, smul_eq_mul,
    mul_zero, zero_add, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    effectiveShearViscosity_apply]; ring

/-- Off-diagonal shear stress `σ_{10}` equals `σ_{01}` in 1D shear flow. -/
theorem cauchyStress2_shearVelocity2_apply_10 (ψ₁ ψ₂ : ℝ × ℝ → ℝ) {p u : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u (x 1)) :
    cauchyStress2 (p (x 1)) (isotropicModel2 ψ₁ ψ₂) (strainRate2 (shearVelocity2 u) x) 1 0 =
      (1 / 2 : ℝ) * effectiveShearViscosity ψ₂ ((1 / 2 : ℝ) * |deriv u (x 1)|) *
        deriv u (x 1) := by
  rw [cauchyStress2_def, isotropicModel2_def, principalInvariants2_strainRate2_shearVelocity2 hu,
    ← devStrainRate2_def, devStrainRate2_shearVelocity2 hu, strainRate2_shearVelocity2 hu]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne Fin.zero_ne_one.symm,
    smul_eq_mul, mul_zero, zero_add, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    effectiveShearViscosity_apply]; ring

/-- First normal stress `σ_{00} = -p(y) + ψ₁(0, (1 / 2) |∂_y u|)` in 1D shear flow. -/
theorem cauchyStress2_shearVelocity2_apply_00 (ψ₁ ψ₂ : ℝ × ℝ → ℝ) {p u : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u (x 1)) :
    cauchyStress2 (p (x 1)) (isotropicModel2 ψ₁ ψ₂) (strainRate2 (shearVelocity2 u) x) 0 0 =
      -p (x 1) + ψ₁ (0, (1 / 2 : ℝ) * |deriv u (x 1)|) := by
  rw [cauchyStress2_def, isotropicModel2_def, principalInvariants2_strainRate2_shearVelocity2 hu,
    ← devStrainRate2_def, devStrainRate2_shearVelocity2 hu, strainRate2_shearVelocity2 hu]; simp

/-- Second normal stress `σ_{11} = -p(y) + ψ₁(0, (1 / 2) |∂_y u|)` in 1D shear flow. -/
theorem cauchyStress2_shearVelocity2_apply_11 (ψ₁ ψ₂ : ℝ × ℝ → ℝ) {p u : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u (x 1)) :
    cauchyStress2 (p (x 1)) (isotropicModel2 ψ₁ ψ₂) (strainRate2 (shearVelocity2 u) x) 1 1 =
      -p (x 1) + ψ₁ (0, (1 / 2 : ℝ) * |deriv u (x 1)|) := by
  rw [cauchyStress2_def, isotropicModel2_def, principalInvariants2_strainRate2_shearVelocity2 hu,
    ← devStrainRate2_def, devStrainRate2_shearVelocity2 hu, strainRate2_shearVelocity2 hu]; simp

/-- Spatial row-divergence `(∇ · σ)_i = ∑_j ∂_j σ_{ij}` of a 2D tensor field `σ`. -/
noncomputable def matrixDiv2 (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[∑ j : Fin 2, fderiv ℝ (fun z ↦ σ z 0 j) x (EuclideanSpace.single j 1),
    ∑ j : Fin 2, fderiv ℝ (fun z ↦ σ z 1 j) x (EuclideanSpace.single j 1)]

@[simp, grind =]
theorem matrixDiv2_apply (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    matrixDiv2 σ x i = ∑ j : Fin 2, fderiv ℝ (fun z ↦ σ z i j) x (EuclideanSpace.single j 1) := by
  fin_cases i <;> rfl

/-- Spatial gradient `(∇φ)_i = ∂_i φ` of a scalar field `φ : ℝ² → ℝ`. -/
noncomputable def scalarGrad2 (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[fderiv ℝ φ x (EuclideanSpace.single 0 1), fderiv ℝ φ x (EuclideanSpace.single 1 1)]

@[simp, grind =]
theorem scalarGrad2_apply (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : scalarGrad2 φ x i = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  fin_cases i <;> rfl

/-- Eulerian convective acceleration `(u · ∇) u = (fderiv ℝ u x)(u x)`. -/
noncomputable def convectiveAccel2 (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := fderiv ℝ u x (u x)

theorem convectiveAccel2_apply (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    convectiveAccel2 u x i = ∑ j : Fin 2, u x j * velocityGrad2 u x i j := by
  rw [convectiveAccel2, ← Matrix.deformationMatrix_mulVec u x (u x), ← velocityGrad2_def]
  simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> ring

/-- Material time derivative `Du/Dt = ∂_t u + (u · ∇) u`. -/
noncomputable def materialDeriv2 (u : ℝ → VelocityField2) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  deriv (fun τ : ℝ ↦ u τ x) t + convectiveAccel2 (u t) x

/-- Convective acceleration `(u · ∇) u` vanishes identically for 1D horizontal shear flow. -/
theorem convectiveAccel2_shearVelocity2_eq_zero {u : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u (x 1)) : convectiveAccel2 (shearVelocity2 u) x = 0 := by
  ext i; rw [convectiveAccel2_apply, Fin.sum_univ_two, velocityGrad2_shearVelocity2 hu]
  fin_cases i <;> simp

/-- Material derivative `Du/Dt` for time-dependent 1D horizontal shear flow reduces to
`(∂_t u(x₁, t), 0)`. -/
theorem materialDeriv2_shearVelocity2 {u : ℝ → ℝ → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu_t : DifferentiableAt ℝ (fun τ : ℝ ↦ u (x 1) τ) t)
    (hu_y : DifferentiableAt ℝ (fun y : ℝ ↦ u y t) (x 1)) :
    materialDeriv2 (fun τ ↦ shearVelocity2 (fun y ↦ u y τ)) t x =
      EuclideanSpace.single (0 : Fin 2) (deriv (fun τ : ℝ ↦ u (x 1) τ) t) := by
  have hd : HasDerivAt (fun τ : ℝ ↦ shearVelocity2 (fun y ↦ u y τ) x)
      (EuclideanSpace.single (0 : Fin 2) (deriv (fun τ : ℝ ↦ u (x 1) τ) t)) t := by
    rw [show (fun τ : ℝ ↦ shearVelocity2 (fun y ↦ u y τ) x) =
        fun τ ↦ u (x 1) τ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) by
      ext τ i; fin_cases i <;> simp [shearVelocity2_def, PiLp.smul_apply, EuclideanSpace.single]]
    convert hu_t.hasDerivAt.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) using 1
    ext i; fin_cases i <;> simp [PiLp.smul_apply, EuclideanSpace.single]
  rw [materialDeriv2, hd.deriv, convectiveAccel2_shearVelocity2_eq_zero hu_y, add_zero]

private lemma differentiableAt_comp_proj1_iff (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z 1)) x ↔
      DifferentiableAt ℝ g (x 1) := by
  refine ⟨fun hd ↦ ?_, fun hg ↦
    hg.comp x (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).differentiableAt⟩
  let lift : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ x 0 • EuclideanSpace.single (0 : Fin 2) 1 + r • EuclideanSpace.single (1 : Fin 2) 1
  have hlift : DifferentiableAt ℝ lift (x 1) :=
    (differentiableAt_const _).add (differentiableAt_id.smul_const _)
  have hlift_val : lift (x 1) = x := by
    ext i; fin_cases i <;> simp [lift, EuclideanSpace.single]
  rw [← hlift_val] at hd
  exact (hd.comp (x 1) hlift).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
    dsimp only [Function.comp_apply, lift]; simp [PiLp.add_apply, PiLp.smul_apply,
      EuclideanSpace.single])

private lemma fderiv_comp_proj1_single0 (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z 1)) x (EuclideanSpace.single 0 1) = 0 := by
  by_cases hg : DifferentiableAt ℝ g (x 1)
  · change fderiv ℝ (g ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)) x
      (EuclideanSpace.single 0 1) = 0
    rw [(hg.hasDerivAt.comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt).fderiv]; simp
  · rw [fderiv_zero_of_not_differentiableAt ((differentiableAt_comp_proj1_iff g x).not.mpr hg)]
    simp

private lemma fderiv_comp_proj1_single1 (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z 1)) x (EuclideanSpace.single 1 1) =
      deriv g (x 1) := by
  by_cases hg : DifferentiableAt ℝ g (x 1)
  · change fderiv ℝ (g ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)) x
      (EuclideanSpace.single 1 1) = deriv g (x 1)
    rw [(hg.hasDerivAt.comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt).fderiv]; simp
  · rw [fderiv_zero_of_not_differentiableAt ((differentiableAt_comp_proj1_iff g x).not.mpr hg),
      deriv_zero_of_not_differentiableAt hg]; simp

/-- **Exact reduction of the 2D momentum balance equation for 1D horizontal shear flow** to the
coupled 1D shear-stress equation and vertical equilibrium constraint. -/
theorem momentumBalance_shearVelocity2_iff (ρ : ℝ) (ψ₁ ψ₂ : ℝ × ℝ → ℝ) (p u f : ℝ → ℝ → ℝ)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu_t : DifferentiableAt ℝ (fun τ : ℝ ↦ u (x 1) τ) t)
    (hu_y : ∀ y : ℝ, DifferentiableAt ℝ (fun z : ℝ ↦ u z t) y) :
    let u_field : ℝ → VelocityField2 := fun τ ↦ shearVelocity2 (fun y ↦ u y τ)
    let σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦
      cauchyStress2 (p (z 1) t) (isotropicModel2 ψ₁ ψ₂) (strainRate2 (u_field t) z)
    (ρ • materialDeriv2 u_field t x - matrixDiv2 σ x =
        EuclideanSpace.single (0 : Fin 2) (f (x 1) t)) ↔
      (ρ * deriv (fun τ : ℝ ↦ u (x 1) τ) t -
        (1 / 2 : ℝ) * deriv (fun y' : ℝ ↦
          effectiveShearViscosity ψ₂ ((1 / 2 : ℝ) * |deriv (fun z : ℝ ↦ u z t) y'|) *
            deriv (fun z : ℝ ↦ u z t) y') (x 1) = f (x 1) t) ∧
      deriv (fun y' : ℝ ↦ ψ₁ (0, (1 / 2 : ℝ) * |deriv (fun z : ℝ ↦ u z t) y'|) - p y' t)
        (x 1) = 0 := by
  intro u_field σ
  have hmat := materialDeriv2_shearVelocity2 hu_t (hu_y (x 1))
  have hσ00 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ σ z 0 0) = fun z ↦
      -p (z 1) t + ψ₁ (0, (1 / 2 : ℝ) * |deriv (fun r : ℝ ↦ u r t) (z 1)|) := by
    ext z; exact cauchyStress2_shearVelocity2_apply_00 ψ₁ ψ₂ (p := fun y ↦ p y t) (hu_y (z 1))
  have hσ01 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ σ z 0 1) = fun z ↦
      (1 / 2 : ℝ) * effectiveShearViscosity ψ₂ ((1 / 2 : ℝ) * |deriv (fun r : ℝ ↦ u r t) (z 1)|) *
        deriv (fun r : ℝ ↦ u r t) (z 1) := by
    ext z; exact cauchyStress2_shearVelocity2_apply_01 ψ₁ ψ₂ (p := fun y ↦ p y t) (hu_y (z 1))
  have hσ10 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ σ z 1 0) = fun z ↦
      (1 / 2 : ℝ) * effectiveShearViscosity ψ₂ ((1 / 2 : ℝ) * |deriv (fun r : ℝ ↦ u r t) (z 1)|) *
        deriv (fun r : ℝ ↦ u r t) (z 1) := by
    ext z; exact cauchyStress2_shearVelocity2_apply_10 ψ₁ ψ₂ (p := fun y ↦ p y t) (hu_y (z 1))
  have hσ11 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ σ z 1 1) = fun z ↦
      ψ₁ (0, (1 / 2 : ℝ) * |deriv (fun r : ℝ ↦ u r t) (z 1)|) - p (z 1) t := by
    ext z; dsimp only [σ, u_field]
    rw [cauchyStress2_shearVelocity2_apply_11 ψ₁ ψ₂ (p := fun y ↦ p y t) (hu_y (z 1))]; ring
  have hdiv0 : matrixDiv2 σ x 0 =
      (1 / 2 : ℝ) * deriv (fun y' : ℝ ↦
        effectiveShearViscosity ψ₂ ((1 / 2 : ℝ) * |deriv (fun z : ℝ ↦ u z t) y'|) *
          deriv (fun z : ℝ ↦ u z t) y') (x 1) := by
    rw [matrixDiv2_apply, Fin.sum_univ_two, hσ00, hσ01,
      fderiv_comp_proj1_single0 (fun y' ↦ -p y' t +
        ψ₁ (0, (1 / 2 : ℝ) * |deriv (fun r : ℝ ↦ u r t) y'|)) x,
      zero_add,
      fderiv_comp_proj1_single1 (fun y' ↦ (1 / 2 : ℝ) *
        effectiveShearViscosity ψ₂ ((1 / 2 : ℝ) * |deriv (fun r : ℝ ↦ u r t) y'|) *
          deriv (fun r : ℝ ↦ u r t) y') x,
      show (fun y' : ℝ ↦ (1 / 2 : ℝ) *
        effectiveShearViscosity ψ₂ ((1 / 2 : ℝ) * |deriv (fun z : ℝ ↦ u z t) y'|) *
          deriv (fun z : ℝ ↦ u z t) y') =
        fun y' ↦ (1 / 2 : ℝ) * (effectiveShearViscosity ψ₂
          ((1 / 2 : ℝ) * |deriv (fun z : ℝ ↦ u z t) y'|) *
            deriv (fun z : ℝ ↦ u z t) y') by ext y'; ring, deriv_const_mul_field]
  have hdiv1 : matrixDiv2 σ x 1 =
      deriv (fun y' : ℝ ↦ ψ₁ (0, (1 / 2 : ℝ) * |deriv (fun z : ℝ ↦ u z t) y'|) - p y' t)
        (x 1) := by
    rw [matrixDiv2_apply, Fin.sum_univ_two, hσ10, hσ11,
      fderiv_comp_proj1_single0 (fun y' ↦ (1 / 2 : ℝ) *
        effectiveShearViscosity ψ₂ ((1 / 2 : ℝ) * |deriv (fun r : ℝ ↦ u r t) y'|) *
          deriv (fun r : ℝ ↦ u r t) y') x,
      zero_add,
      fderiv_comp_proj1_single1 (fun y' ↦
        ψ₁ (0, (1 / 2 : ℝ) * |deriv (fun r : ℝ ↦ u r t) y'|) - p y' t) x]
  rw [PiLp.ext_iff]
  have hmat0 : (materialDeriv2 u_field t x) 0 = deriv (fun τ : ℝ ↦ u (x 1) τ) t := by
    simpa [u_field] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hmat
  have hmat1 : (materialDeriv2 u_field t x) 1 = 0 := by
    simpa [u_field] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hmat
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hmat0, hmat1, hdiv0, hdiv1,
      EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, ↓reduceIte] at h0 h1
    change ρ * deriv (fun τ ↦ u (x 1) τ) t - 1 / 2 * deriv _ (x 1) = f (x 1) t at h0
    change ρ * 0 - deriv _ (x 1) = (if (1 : Fin 2) = 0 then f (x 1) t else 0) at h1
    split_ifs at h1 with h10'
    · exact absurd h10' (by decide)
    · exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h1⟩ i; fin_cases i
    · simp only [Fin.zero_eta]
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hmat0, hdiv0, EuclideanSpace.single,
        PiLp.ofLp_single]
      simp only [Pi.single_apply, ↓reduceIte]; exact h0
    · simp only [Fin.mk_one]
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hmat1, hdiv1, EuclideanSpace.single,
        PiLp.ofLp_single]
      simp only [Pi.single_apply]
      split_ifs with h10'
      · exact absurd h10' (by decide)
      · linarith [h1]

/-- In 2D incompressible flow (`∇ · u = 0`), `dev(Du) = Du`. -/
theorem devStrainRate2_eq_strainRate2_of_divergence2_eq_zero {u : VelocityField2}
    {x : EuclideanSpace ℝ (Fin 2)} (hdiv : divergence2 u x = 0) :
    devStrainRate2 u x = strainRate2 u x := by
  rw [devStrainRate2_def, deviatoric2_eq_self_iff, trace_strainRate2_eq_divergence2, hdiv]

/-- In 2D incompressible flow (`∇ · u = 0`), `ι_{Du} = (0, |Su|)`. -/
theorem principalInvariants2_of_divergence2_eq_zero {u : VelocityField2}
    {x : EuclideanSpace ℝ (Fin 2)} (hdiv : divergence2 u x = 0) :
    principalInvariants2 (strainRate2 u x) = (0, tensorHalfNorm2 (devStrainRate2 u x)) := by
  rw [principalInvariants2_def, trace_strainRate2_eq_divergence2, hdiv, devStrainRate2_def]

/-- Hydrostatic pressure `p̂ = -(1 / 2) tr σ` of a 2D Cauchy stress tensor `σ`. -/
noncomputable def hydrostaticPressure2 (σ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  -(1 / 2 : ℝ) * σ.trace

/-- In 2D incompressible flow, `p̂ = -(1 / 2) tr σ = p - ψ₁(0, |Su|)`. -/
theorem hydrostaticPressure2_cauchyStress2_of_divergence2_eq_zero (p : ℝ) (ψ₁ ψ₂ : ℝ × ℝ → ℝ)
    {u : VelocityField2} {x : EuclideanSpace ℝ (Fin 2)} (hdiv : divergence2 u x = 0) :
    hydrostaticPressure2 (cauchyStress2 p (isotropicModel2 ψ₁ ψ₂) (strainRate2 u x)) =
      p - ψ₁ (0, tensorHalfNorm2 (devStrainRate2 u x)) := by
  rw [hydrostaticPressure2, cauchyStress2_def, isotropicModel2_def,
    principalInvariants2_of_divergence2_eq_zero hdiv, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
    trace_deviatoric2, Fintype.card_fin]
  simp only [Nat.cast_ofNat, smul_eq_mul, mul_zero, add_zero]; ring

/-- In 2D incompressible flow, `σ = -p̂ I + ψ(|Su|) Su` where `p̂ = p - ψ₁(0, |Su|)` and
`ψ = effectiveShearViscosity ψ₂`. -/
theorem cauchyStress2_eq_hydrostatic_add_effectiveShear_of_divergence2_eq_zero (p : ℝ)
    (ψ₁ ψ₂ : ℝ × ℝ → ℝ) {u : VelocityField2} {x : EuclideanSpace ℝ (Fin 2)}
    (hdiv : divergence2 u x = 0) :
    cauchyStress2 p (isotropicModel2 ψ₁ ψ₂) (strainRate2 u x) =
      (-hydrostaticPressure2 (cauchyStress2 p (isotropicModel2 ψ₁ ψ₂) (strainRate2 u x))) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        effectiveShearViscosity ψ₂ (tensorHalfNorm2 (devStrainRate2 u x)) •
          devStrainRate2 u x := by
  rw [hydrostaticPressure2_cauchyStress2_of_divergence2_eq_zero p ψ₁ ψ₂ hdiv,
    cauchyStress2_def, isotropicModel2_def, principalInvariants2_of_divergence2_eq_zero hdiv,
    devStrainRate2_def, effectiveShearViscosity_apply]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Spatial divergence of `-φ I` equals `-∇φ`. -/
theorem matrixDiv2_neg_smul_one_eq_neg_scalarGrad2 {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    matrixDiv2 (fun z ↦ (-φ z) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x = -scalarGrad2 φ x := by
  ext i
  rw [matrixDiv2_apply, Fin.sum_univ_two, PiLp.neg_apply, scalarGrad2_apply]
  fin_cases i
  · have h01 : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ((-φ z) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1) = fun _ ↦ 0 := by ext z; simp
    have h00 : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ((-φ z) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0) = -φ := by ext z; simp
    change (fderiv ℝ (fun z ↦ ((-φ z) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0) x)
        (EuclideanSpace.single 0 1) +
      (fderiv ℝ (fun z ↦ ((-φ z) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1) x)
        (EuclideanSpace.single 1 1) =
      -(fderiv ℝ φ x) (EuclideanSpace.single 0 1)
    rw [h01, h00, fderiv_neg]
    simp
  · have h10 : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ((-φ z) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 0) = fun _ ↦ 0 := by ext z; simp
    have h11 : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ((-φ z) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1) = -φ := by ext z; simp
    change (fderiv ℝ (fun z ↦ ((-φ z) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 0) x)
        (EuclideanSpace.single 0 1) +
      (fderiv ℝ (fun z ↦ ((-φ z) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1) x)
        (EuclideanSpace.single 1 1) =
      -(fderiv ℝ φ x) (EuclideanSpace.single 1 1)
    rw [h10, h11, fderiv_neg]
    simp

/-- **Incompressible momentum balance reduction (`∇ · u = 0`):** substituting
`σ = -p̂ I + ψ(|Su|) Su` eliminates `ψ₁` and rewrites `ρ Du/Dt - ∇ · σ = f(u)` as
`ρ Du/Dt - ∇ · (ψ(|Su|) Su) + ∇p̂ = f(u)`. -/
theorem momentumBalance_incompressible_eq (ρ : ℝ) (ψ₁ ψ₂ : ℝ × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 2) → ℝ) (u : ℝ → VelocityField2)
    (f : VelocityField2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hdiv : ∀ z : EuclideanSpace ℝ (Fin 2), divergence2 (u t) z = 0)
    (hp_diff : DifferentiableAt ℝ
      (fun z ↦ p z - ψ₁ (0, tensorHalfNorm2 (devStrainRate2 (u t) z))) x)
    (hS_diff : ∀ i j : Fin 2, DifferentiableAt ℝ (fun z ↦
      (effectiveShearViscosity ψ₂ (tensorHalfNorm2 (devStrainRate2 (u t) z)) •
        devStrainRate2 (u t) z) i j) x) :
    let σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun z ↦ cauchyStress2 (p z) (isotropicModel2 ψ₁ ψ₂) (strainRate2 (u t) z)
    let p_hat : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ hydrostaticPressure2 (σ z)
    let S_visc : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun z ↦ effectiveShearViscosity ψ₂ (tensorHalfNorm2 (devStrainRate2 (u t) z)) •
        devStrainRate2 (u t) z
    (ρ • materialDeriv2 u t x - matrixDiv2 σ x = f (u t) x) ↔
      (ρ • materialDeriv2 u t x - matrixDiv2 S_visc x + scalarGrad2 p_hat x = f (u t) x) := by
  intro σ p_hat S_visc
  have hp_hat_eq : p_hat = fun z ↦ p z - ψ₁ (0, tensorHalfNorm2 (devStrainRate2 (u t) z)) := by
    ext z; exact hydrostaticPressure2_cauchyStress2_of_divergence2_eq_zero (p z) ψ₁ ψ₂ (hdiv z)
  have hσ_eq : σ = fun z ↦ (-p_hat z) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + S_visc z := by
    ext z i j
    exact congrFun (congrFun
      (cauchyStress2_eq_hydrostatic_add_effectiveShear_of_divergence2_eq_zero
        (p z) ψ₁ ψ₂ (hdiv z)) i) j
  have hp_hat_diff : DifferentiableAt ℝ p_hat x := hp_hat_eq ▸ hp_diff
  have hdiv_split : matrixDiv2 σ x = -scalarGrad2 p_hat x + matrixDiv2 S_visc x := by
    rw [hσ_eq]
    ext i; rw [PiLp.add_apply, PiLp.neg_apply, matrixDiv2_apply, scalarGrad2_apply]
    have hsum : (∑ j : Fin 2,
        fderiv ℝ (fun z ↦ ((-p_hat z) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + S_visc z) i j) x
          (EuclideanSpace.single j 1)) =
        (∑ j : Fin 2, fderiv ℝ (fun z ↦ ((-p_hat z) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j) x
          (EuclideanSpace.single j 1)) +
        ∑ j : Fin 2, fderiv ℝ (fun z ↦ S_visc z i j) x (EuclideanSpace.single j 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd1 : DifferentiableAt ℝ
          (fun z ↦ ((-p_hat z) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j) x := by
        have h_mul : DifferentiableAt ℝ
            (fun z : EuclideanSpace ℝ (Fin 2) ↦ -p_hat z * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) x :=
          hp_hat_diff.neg.mul_const _
        simpa only [Matrix.smul_apply, smul_eq_mul] using h_mul
      have hfn : (fun z ↦ ((-p_hat z) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + S_visc z) i j) =
          (fun z ↦ ((-p_hat z) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j) +
            fun z ↦ S_visc z i j := rfl
      rw [hfn, fderiv_add hd1 (hS_diff i j), add_apply]
    rw [hsum, ← matrixDiv2_apply, ← matrixDiv2_apply, matrixDiv2_neg_smul_one_eq_neg_scalarGrad2,
      PiLp.neg_apply, scalarGrad2_apply]
  rw [hdiv_split]
  have hvec : ρ • materialDeriv2 u t x - (-scalarGrad2 p_hat x + matrixDiv2 S_visc x) =
      ρ • materialDeriv2 u t x - matrixDiv2 S_visc x + scalarGrad2 p_hat x := by abel
  rw [hvec]

end SimplifiedConfigurations

/-! ### 5. Reduced Potential of Dissipation and Strict Convexity Equivalence -/

section ReducedDissipationPotential

/-- Reduced dissipation potential `j_red(r) = ∫ s in 0..r, ψ(s) * s`. -/
noncomputable def reducedDissipationPotential (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, ψ s * s

theorem reducedDissipationPotential_def (ψ : ℝ → ℝ) (r : ℝ) :
    reducedDissipationPotential ψ r = ∫ s in (0 : ℝ)..r, ψ s * s := rfl

@[simp, grind =]
theorem reducedDissipationPotential_zero (ψ : ℝ → ℝ) :
    reducedDissipationPotential ψ 0 = 0 := by
  simp [reducedDissipationPotential_def]

/-- At any `r > 0`, `reducedDissipationPotential ψ` has derivative `ψ r * r` when `ψ` is
continuous on `[0, ∞)`. -/
theorem hasDerivAt_reducedDissipationPotential_of_pos {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Ici 0)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (reducedDissipationPotential ψ) (ψ r * r) r := by
  have hcont : ContinuousOn (fun s : ℝ ↦ ψ s * s) (Set.Ici 0) := hψ.mul continuousOn_id
  exact intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono (Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc hr.le)
    ((hcont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi r hr)
    (hcont.continuousAt (Ici_mem_nhds hr))

/-- Fundamental Theorem of Calculus for `reducedDissipationPotential` on `[0, ∞)` when `ψ` is
continuous on `[0, ∞)`. -/
theorem hasDerivWithinAt_reducedDissipationPotential {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Ici 0)) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivWithinAt (reducedDissipationPotential ψ) (ψ r * r) (Set.Ici 0) r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp only [mul_zero]
    rw [hasDerivWithinAt_iff_isLittleO]
    simp only [sub_zero, reducedDissipationPotential_zero]
    obtain ⟨M, hM_pos, δ, hδ, hM⟩ : ∃ M > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ s ∈ Set.Icc (0 : ℝ) δ, |ψ s| ≤ M := by
      obtain ⟨δ₁, hδ₁, hδ_lt⟩ := Metric.continuousWithinAt_iff.mp (hψ 0 (mem_Ici.mpr le_rfl))
        1 zero_lt_one
      refine ⟨|ψ 0| + 1, by positivity, δ₁ / 2, half_pos hδ₁, fun s ⟨hs0, hsδ⟩ ↦ ?_⟩
      have hdist := hδ_lt (mem_Ici.mpr hs0)
        (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]; linarith)
      rw [Real.dist_eq] at hdist
      linarith [abs_sub_abs_le_abs_sub (ψ s) (ψ 0)]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hδ (div_pos hc hM_pos))),
      self_mem_nhdsWithin] with s (hs_lt : s < min δ (c / M)) (hs0 : 0 ≤ s)
    have hnorm : ‖reducedDissipationPotential ψ s‖ ≤ M * s ^ 2 := by
      rw [Real.norm_eq_abs, reducedDissipationPotential_def]
      calc |∫ t in (0 : ℝ)..s, ψ t * t|
          ≤ ∫ t in (0 : ℝ)..s, |ψ t * t| :=
            intervalIntegral.abs_integral_le_integral_abs hs0
        _ ≤ ∫ t in (0 : ℝ)..s, M * s := by
            refine intervalIntegral.integral_mono_on hs0 ?_ ?_ fun t ⟨ht0, hts⟩ ↦ ?_
            · exact ((hψ.mul continuousOn_id).abs.mono
                Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hs0
            · exact intervalIntegrable_const
            · rw [abs_mul, abs_of_nonneg ht0]
              exact mul_le_mul (hM t ⟨ht0, hts.trans (hs_lt.trans_le (min_le_left _ _)).le⟩)
                hts ht0 (by positivity)
        _ = M * s ^ 2 := by
            simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    have hMs : M * s ≤ c := by
      rw [mul_comm]
      exact (le_div_iff₀ hM_pos).mp (hs_lt.trans_le (min_le_right _ _)).le
    simp only [smul_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs0]
    exact hnorm.trans (by nlinarith)
  · exact (hasDerivAt_reducedDissipationPotential_of_pos hψ hpos).hasDerivWithinAt

/-- On all of `ℝ`, `reducedDissipationPotential ψ` has derivative `ψ r * r` when `ψ` is
continuous. -/
theorem hasDerivAt_reducedDissipationPotential {ψ : ℝ → ℝ} (hψ : Continuous ψ) (r : ℝ) :
    HasDerivAt (reducedDissipationPotential ψ) (ψ r * r) r :=
  intervalIntegral.integral_hasDerivAt_right ((hψ.mul continuous_id).intervalIntegrable 0 r)
    ((hψ.mul continuous_id).stronglyMeasurableAtFilter _ _) (hψ.mul continuous_id).continuousAt

/-- Continuity of `reducedDissipationPotential ψ` on `[0, ∞)`. -/
theorem continuousOn_reducedDissipationPotential {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Ici 0)) :
    ContinuousOn (reducedDissipationPotential ψ) (Set.Ici 0) := fun _ hr ↦
  (hasDerivWithinAt_reducedDissipationPotential hψ hr).continuousWithinAt

/-- **Exact strict convexity equivalence for the reduced dissipation potential on `[0, ∞)`:**
`r ↦ ∫_0^r ψ(s) s ds` is strictly convex on `[0, ∞)` iff `s ↦ ψ(s) * s` is strictly increasing on
`[0, ∞)`. -/
theorem strictConvexOn_reducedDissipationPotential_iff_strictMonoOn {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Ici 0)) :
    StrictConvexOn ℝ (Set.Ici 0) (reducedDissipationPotential ψ) ↔
      StrictMonoOn (fun s : ℝ ↦ ψ s * s) (Set.Ici 0) := by
  let g := reducedDissipationPotential ψ; let g' : ℝ → ℝ := fun s ↦ ψ s * s
  constructor
  · intro hconv x hx y hy hxy
    let p : ℝ := (2 / 3 : ℝ) * x + (1 / 3 : ℝ) * y
    let q : ℝ := (1 / 3 : ℝ) * x + (2 / 3 : ℝ) * y
    have hxp : x < p := by dsimp [p]; linarith
    have hpq : p < q := by dsimp [p, q]; linarith
    have hqy : q < y := by dsimp [q]; linarith
    have hp_mem : p ∈ Set.Ici (0 : ℝ) := mem_Ici.mpr (by linarith [mem_Ici.mp hx, hxp])
    have hq_mem : q ∈ Set.Ici (0 : ℝ) := mem_Ici.mpr (by linarith [mem_Ici.mp hx, hxp, hpq])
    have hgx_le : g' x ≤ (g p - g x) / (p - x) := by
      have hdx := hasDerivWithinAt_iff_tendsto_slope.mp
        (hasDerivWithinAt_reducedDissipationPotential hψ hx)
      have hmap : Tendsto (fun t : ℝ ↦ t) (𝓝[Set.Ioi x] x) (𝓝[Set.Ici 0 \ {x}] x) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_id.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun t (ht : x < t) ↦
            ⟨mem_Ici.mpr (by linarith [mem_Ici.mp hx]), ne_of_gt ht⟩)
      have hslope_lim : Tendsto (fun t : ℝ ↦ (g t - g x) / (t - x)) (𝓝[Set.Ioi x] x) (𝓝 (g' x)) :=
        (hdx.comp hmap).congr' (Eventually.of_forall fun t ↦ by
          simp [slope, vsub_eq_sub, div_eq_inv_mul, g])
      refine le_of_tendsto hslope_lim ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hxp)] with t hxt htp
      let θ : ℝ := (t - x) / (p - x)
      have hcomb : (1 - θ) • x + θ • p = t := by
        simp only [smul_eq_mul, θ]; field_simp [(sub_pos.mpr hxp).ne']; ring
      have hle := hconv.convexOn.2 hx hp_mem
        (sub_nonneg.mpr ((div_lt_one (sub_pos.mpr hxp)).mpr (sub_lt_sub_right htp x)).le)
        (div_pos (sub_pos.mpr hxt) (sub_pos.mpr hxp)).le (by ring)
      rw [hcomb] at hle; simp only [smul_eq_mul] at hle
      rw [div_le_div_iff₀ (sub_pos.mpr hxt) (sub_pos.mpr hxp)]
      have hmul := mul_le_mul_of_nonneg_right (show g t - g x ≤ θ * (g p - g x) by linarith)
        (sub_pos.mpr hxp).le
      dsimp only [θ] at hmul
      rw [mul_right_comm ((t - x) / (p - x)), div_mul_cancel₀ _ (sub_pos.mpr hxp).ne'] at hmul
      nlinarith
    have hsc1 := hconv.2 hx hq_mem (hxp.trans hpq).ne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hsc2 := hconv.2 hp_mem hy (hpq.trans hqy).ne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • q = p by simp only [smul_eq_mul, p, q]; ring] at hsc1
    rw [show (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • y = q by simp only [smul_eq_mul, p, q]; ring] at hsc2
    have hsl1 : (g p - g x) / (p - x) < (g q - g p) / (q - p) := by
      rw [show q - p = p - x by dsimp [p, q]; ring, div_lt_div_iff_of_pos_right (sub_pos.mpr hxp)]
      simp only [smul_eq_mul] at hsc1; linarith
    have hsl2 : (g q - g p) / (q - p) < (g y - g q) / (y - q) := by
      rw [show y - q = q - p by dsimp [p, q]; ring, div_lt_div_iff_of_pos_right (sub_pos.mpr hpq)]
      simp only [smul_eq_mul] at hsc2; linarith
    have hgy_ge : (g y - g q) / (y - q) ≤ g' y := by
      have hdy := hasDerivWithinAt_iff_tendsto_slope.mp
        (hasDerivWithinAt_reducedDissipationPotential hψ hy)
      have hmap : Tendsto (fun t : ℝ ↦ t) (𝓝[Set.Iio y] y) (𝓝[Set.Ici 0 \ {y}] y) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hqy)] with
          t hty (hqt : q < t)
        exact ⟨mem_Ici.mpr (by linarith [mem_Ici.mp hq_mem]), ne_of_lt hty⟩
      have hslope_lim : Tendsto (fun t : ℝ ↦ (g t - g y) / (t - y)) (𝓝[Set.Iio y] y) (𝓝 (g' y)) :=
        (hdy.comp hmap).congr' (Eventually.of_forall fun t ↦ by
          simp [slope, vsub_eq_sub, div_eq_inv_mul, g])
      refine ge_of_tendsto hslope_lim ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hqy)] with t hty hqt
      let θ : ℝ := (y - t) / (y - q)
      have hcomb : θ • q + (1 - θ) • y = t := by
        simp only [smul_eq_mul, θ]; field_simp [(sub_pos.mpr hqy).ne']; ring
      have hle := hconv.convexOn.2 hq_mem hy (div_pos (sub_pos.mpr hty) (sub_pos.mpr hqy)).le
        (sub_nonneg.mpr ((div_lt_one (sub_pos.mpr hqy)).mpr (sub_lt_sub_left hqt y)).le) (by ring)
      rw [hcomb] at hle; simp only [smul_eq_mul] at hle
      rw [show (g t - g y) / (t - y) = (g y - g t) / (y - t) by rw [← neg_div_neg_eq]; ring,
        div_le_div_iff₀ (sub_pos.mpr hqy) (sub_pos.mpr hty)]
      have hmul := mul_le_mul_of_nonneg_right (show θ * (g y - g q) ≤ g y - g t by linarith)
        (sub_pos.mpr hqy).le
      dsimp only [θ] at hmul
      rw [mul_right_comm ((y - t) / (y - q)), div_mul_cancel₀ _ (sub_pos.mpr hqy).ne'] at hmul
      nlinarith
    exact hgx_le.trans_lt (hsl1.trans (hsl2.trans_le hgy_ge))
  · intro hmono
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0)
      (continuousOn_reducedDissipationPotential hψ) ?_
    rw [interior_Ici]
    intro x hx y hy hxy
    rw [(hasDerivAt_reducedDissipationPotential_of_pos hψ hx).deriv,
      (hasDerivAt_reducedDissipationPotential_of_pos hψ hy).deriv]
    exact hmono (Ioi_subset_Ici_self hx) (Ioi_subset_Ici_self hy) hxy

/-- Nonnegativity of `reducedDissipationPotential ψ r` for `r ≥ 0` whenever `ψ ≥ 0` on `(0, ∞)`. -/
theorem reducedDissipationPotential_nonneg {ψ : ℝ → ℝ} (hψ : ∀ s : ℝ, 0 < s → 0 ≤ ψ s)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ reducedDissipationPotential ψ r := by
  rw [reducedDissipationPotential_def]
  refine intervalIntegral.integral_nonneg hr fun s hs ↦ ?_
  rcases eq_or_lt_of_le hs.1 with rfl | hpos
  · simp
  · exact mul_nonneg (hψ s hpos) hs.1

/-- Universal dissipativity forces `effectiveShearViscosity ψ₂ s ≥ 0` for `s > 0`. -/
theorem effectiveShearViscosity_nonneg_of_forall_dissipative {ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    (hdiss : ∀ u : VelocityField2, Differentiable ℝ u → ∀ x : EuclideanSpace ℝ (Fin 2),
      0 ≤ doubleContract2 (isotropicModel2 ψ₁ ψ₂ (strainRate2 u x)) (strainRate2 u x))
    {s : ℝ} (hs : 0 < s) : 0 ≤ effectiveShearViscosity ψ₂ s :=
  psi2_incompressible_nonneg_of_forall_dissipative hdiss hs

/-- Under continuity at `0`, universal dissipativity extends `effectiveShearViscosity ψ₂ ≥ 0` to
`[0, ∞)`. -/
theorem effectiveShearViscosity_nonneg_of_forall_dissipative_continuousAt {ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    (hcont : ContinuousAt (effectiveShearViscosity ψ₂) 0)
    (hdiss : ∀ u : VelocityField2, Differentiable ℝ u → ∀ x : EuclideanSpace ℝ (Fin 2),
      0 ≤ doubleContract2 (isotropicModel2 ψ₁ ψ₂ (strainRate2 u x)) (strainRate2 u x))
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ effectiveShearViscosity ψ₂ s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · exact ge_of_tendsto (hcont.continuousWithinAt (s := Set.Ioi 0))
      (eventually_nhdsWithin_of_forall fun y (hy : y ∈ Set.Ioi 0) ↦
        effectiveShearViscosity_nonneg_of_forall_dissipative hdiss hy)
  · exact effectiveShearViscosity_nonneg_of_forall_dissipative hdiss hpos

/-- **First variation of the 1D reduced shear potential `ε ↦ c * j_red((1/2)|u' + ε v'|)` at
`ε = 0` (including `u' = 0`).** -/
theorem hasDerivAt_comp_half_abs_reducedDissipationPotential {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Ici 0)) (c a b : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ c * reducedDissipationPotential ψ ((1 / 2 : ℝ) * |a + ε * b|))
      ((c / 4 : ℝ) * ψ ((1 / 2 : ℝ) * |a|) * a * b) 0 := by
  by_cases ha : a = 0
  · subst ha; simp only [zero_add, abs_zero, mul_zero, zero_mul]
    let g := reducedDissipationPotential ψ
    have hg0 : g 0 = 0 := reducedDissipationPotential_zero ψ
    have h0_slope := hasDerivWithinAt_iff_tendsto_slope.mp
      (by simpa only [mul_zero] using hasDerivWithinAt_reducedDissipationPotential hψ le_rfl)
    have hslope_lim : Tendsto (fun ε : ℝ ↦ slope g 0 ((1 / 2 : ℝ) * |ε * b|)) (𝓝[≠] 0) (𝓝 0) := by
      by_cases hb : b = 0
      · simp [hb, slope]
      · have hmap' : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * |ε * b|)
            (𝓝[≠] 0) (𝓝[Set.Ici 0 \ {0}] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · simpa only [zero_mul, abs_zero, mul_zero] using
              (Continuous.tendsto (by fun_prop : Continuous fun t : ℝ ↦ (1 / 2 : ℝ) * |t * b|)
                (0 : ℝ)).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with ε hε
            exact ⟨mem_Ici.mpr (by positivity), mul_ne_zero (by norm_num) (abs_ne_zero.mpr
              (mul_ne_zero hε hb))⟩
        exact h0_slope.comp hmap'
    have hprod : Tendsto (fun ε : ℝ ↦ (c * (1 / 2 : ℝ) * |b|) * (|ε| / ε) *
        slope g 0 ((1 / 2 : ℝ) * |ε * b|)) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using hslope_lim.norm.const_mul (|c| * |b|))
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hq : |(|ε| / ε)| = 1 := by
        rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr hε)]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num),
        abs_abs, hq, mul_one, Real.norm_eq_abs]
      have hle : |c| * (1 / 2 : ℝ) * |b| ≤ |c| * |b| := by nlinarith [abs_nonneg c, abs_nonneg b]
      have hmul := mul_le_mul_of_nonneg_right hle (abs_nonneg (slope g 0 ((1 / 2 : ℝ) * |ε * b|)))
      simpa only [one_div, abs_mul] using hmul
    rw [hasDerivAt_iff_tendsto_slope]
    refine hprod.congr' (Eventually.of_forall fun ε ↦ ?_)
    by_cases hε : ε = 0
    · simp [hε]
    · by_cases hb : b = 0
      · simp [hb, slope]
      · simp only [slope, vsub_eq_sub, sub_zero, hg0, smul_eq_mul, abs_mul]
        dsimp only [g]
        simp only [abs_zero, zero_mul, mul_zero, reducedDissipationPotential_zero, sub_zero]
        field_simp [hε, mul_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0)
          (mul_ne_zero (abs_ne_zero.mpr hε) (abs_ne_zero.mpr hb))]
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    have hdiff_abs : HasDerivAt (fun ε : ℝ ↦ (1 / 2 : ℝ) * |a + ε * b|)
        ((1 / 2 : ℝ) * (a / |a|) * b) 0 := by
      have hl : HasDerivAt (fun ε : ℝ ↦ a + ε * b) b 0 := by
        convert ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a using 1; ring
      have hsq_ne : (a + (0 : ℝ) * b) ^ 2 ≠ 0 := by
        simpa only [zero_mul, add_zero] using pow_ne_zero 2 ha
      have hsq : HasDerivAt (fun ε : ℝ ↦ Real.sqrt ((a + ε * b) ^ 2))
          ((2 * a * b) / (2 * |a|)) 0 := by
        convert (by convert (hl.pow 2) using 1; ring :
            HasDerivAt (fun ε : ℝ ↦ (a + ε * b) ^ 2) (2 * a * b) 0).sqrt hsq_ne using 1
        simp only [zero_mul, add_zero, Real.sqrt_sq_eq_abs, div_eq_mul_inv]
      rw [show (fun ε : ℝ ↦ (1 / 2 : ℝ) * |a + ε * b|) =
          fun ε ↦ (1 / 2 : ℝ) * Real.sqrt ((a + ε * b) ^ 2) by ext ε; rw [Real.sqrt_sq_eq_abs]]
      convert hsq.const_mul (1 / 2 : ℝ) using 1; field_simp [ha_pos.ne']
    have hr0 : (0 : ℝ) < (1 / 2 : ℝ) * |a + (0 : ℝ) * b| := by
      simpa only [zero_mul, add_zero] using mul_pos (by norm_num : (0 : ℝ) < 1 / 2) ha_pos
    have hc := ((hasDerivAt_reducedDissipationPotential_of_pos hψ hr0).comp 0 hdiff_abs).const_mul c
    change HasDerivAt (fun ε : ℝ ↦ c * reducedDissipationPotential ψ ((1 / 2 : ℝ) * |a + ε * b|))
      _ 0 at hc
    refine hc.congr_deriv ?_
    simp only [zero_mul, add_zero]
    field_simp [ha_pos.ne']; ring

private lemma integral_quad_bubble_01 : ∫ r in (0 : ℝ)..1, r * (1 - r) = 1 / 6 := by
  have hG : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - y ^ 3 / 3) (r * (1 - r)) r := fun r _ ↦ by
    convert ((hasDerivAt_pow 2 r).div_const 2).sub ((hasDerivAt_pow 3 r).div_const 3) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num

private lemma integral_one_sub_two_sq_01 : ∫ r in (0 : ℝ)..1, (1 - 2 * r) ^ 2 = 1 / 3 := by
  have hG : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ -(1 / 6 : ℝ) * (1 - 2 * y) ^ 3) ((1 - 2 * r) ^ 2) r :=
    fun r _ ↦ by
      have hl : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2) r := by
        convert (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).const_mul 2) using 1; ring
      convert (hl.pow 3).const_mul (-(1 / 6 : ℝ)) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num


private lemma hasDerivAt_poiseuille_coord (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z * (1 - z)) ((1 / 2 : ℝ) * (1 - 2 * y)) y := by
  rw [show (fun z : ℝ ↦ (1 / 2 : ℝ) * z * (1 - z)) = fun z ↦ (1 / 2 : ℝ) * z - (1 / 2 : ℝ) * z ^ 2
    by ext z; ring]
  convert ((hasDerivAt_id' y).const_mul (1 / 2 : ℝ)).sub
    ((hasDerivAt_pow 2 y).const_mul (1 / 2 : ℝ)) using 1; ring


/-- **Counterexample for the factor-of-2 discrepancy in the reduced dissipation potential.** -/
theorem reducedDissipation_eq363_factor_two_counterexample :
    let ψ : ℝ → ℝ := fun _ ↦ 2
    let u_exact : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * y * (1 - y)
    let v : ℝ → ℝ := fun y ↦ y * (1 - y)
    let J_lit : (ℝ → ℝ) → ℝ := fun w ↦
      ∫ y in (0 : ℝ)..1, (reducedDissipationPotential ψ ((1 / 2 : ℝ) * |deriv w y|) - w y)
    (∀ y : ℝ, -(1 / 2 : ℝ) * deriv (fun z ↦ ψ ((1 / 2 : ℝ) * |deriv u_exact z|) *
        deriv u_exact z) y = 1) ∧
      HasDerivAt (fun ε : ℝ ↦ J_lit (fun y ↦ u_exact y + ε * v y)) (-(1 / 12 : ℝ)) 0 ∧
      J_lit (fun y ↦ 2 * u_exact y) < J_lit u_exact := by
  intro ψ u_exact v J_lit
  have hud : ∀ y : ℝ, deriv u_exact y = (1 / 2 : ℝ) * (1 - 2 * y) :=
    fun y ↦ (hasDerivAt_poiseuille_coord y).deriv
  have hred : ∀ r : ℝ, reducedDissipationPotential ψ r = r ^ 2 := fun r ↦ by
    rw [reducedDissipationPotential_def]
    have hG : ∀ s ∈ Set.uIcc (0 : ℝ) r, HasDerivAt (fun x : ℝ ↦ x ^ 2) (ψ s * s) s :=
      fun s _ ↦ by convert hasDerivAt_pow 2 s using 1; dsimp [ψ]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      (Continuous.intervalIntegrable (by dsimp [ψ]; fun_prop) 0 r)]; ring
  have hJ_poly : ∀ ε : ℝ, J_lit (fun y ↦ u_exact y + ε * v y) =
      -(1 / 16 : ℝ) + ε * -(1 / 12 : ℝ) + ε ^ 2 * (1 / 12 : ℝ) := fun ε ↦ by
    have hderiv_sum : ∀ y : ℝ, deriv (fun z ↦ u_exact z + ε * v z) y =
        (1 / 2 + ε) * (1 - 2 * y) := fun y ↦ by
      have hd2 : HasDerivAt v (1 - 2 * y) y := by
        rw [show v = fun z : ℝ ↦ z - z ^ 2 by ext z; dsimp [v]; ring]
        convert (hasDerivAt_id' y).sub (hasDerivAt_pow 2 y) using 1; ring
      have hd1 : HasDerivAt u_exact ((1 / 2 : ℝ) * (1 - 2 * y)) y := hasDerivAt_poiseuille_coord y
      have hsum : HasDerivAt (fun z ↦ u_exact z + ε * v z) ((1 / 2 + ε) * (1 - 2 * y)) y := by
        convert hd1.add (hd2.const_mul ε) using 1; ring
      exact hsum.deriv
    have hintegrand : ∀ y : ℝ,
        reducedDissipationPotential ψ ((1 / 2 : ℝ) * |deriv (fun z ↦ u_exact z + ε * v z) y|) -
          (u_exact y + ε * v y) =
        ((1 / 16 : ℝ) * (1 - 2 * y) ^ 2 - (1 / 2 : ℝ) * (y * (1 - y))) +
          ε * ((1 / 4 : ℝ) * (1 - 2 * y) ^ 2 - y * (1 - y)) +
          ε ^ 2 * ((1 / 4 : ℝ) * (1 - 2 * y) ^ 2) := fun y ↦ by
      rw [hred, hderiv_sum y, mul_pow, sq_abs]; dsimp only [u_exact, v]; ring
    have hI0 : ∫ y in (0 : ℝ)..1,
        ((1 / 16 : ℝ) * (1 - 2 * y) ^ 2 - (1 / 2 : ℝ) * (y * (1 - y))) = -(1 / 16 : ℝ) := by
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_one_sub_two_sq_01, integral_quad_bubble_01]; norm_num
    have hI1 : ∫ y in (0 : ℝ)..1, ((1 / 4 : ℝ) * (1 - 2 * y) ^ 2 - y * (1 - y)) =
        -(1 / 12 : ℝ) := by
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_const_mul, integral_one_sub_two_sq_01, integral_quad_bubble_01]
      norm_num
    have hI2 : ∫ y in (0 : ℝ)..1, (1 / 4 : ℝ) * (1 - 2 * y) ^ 2 = 1 / 12 := by
      rw [intervalIntegral.integral_const_mul, integral_one_sub_two_sq_01]; norm_num
    dsimp only [J_lit]; simp_rw [hintegrand]
    rw [intervalIntegral.integral_add
      ((Continuous.intervalIntegrable (by fun_prop) 0 1).add
        ((Continuous.intervalIntegrable (by fun_prop) 0 1).const_mul ε))
      ((Continuous.intervalIntegrable (by fun_prop) 0 1).const_mul (ε ^ 2)),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
        ((Continuous.intervalIntegrable (by fun_prop) 0 1).const_mul ε),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hI0, hI1, hI2]
  refine ⟨fun y ↦ ?_, ?_, ?_⟩
  · rw [show (fun z : ℝ ↦ ψ ((1 / 2 : ℝ) * |deriv u_exact z|) * deriv u_exact z) =
        fun z ↦ 1 - 2 * z by ext z; dsimp [ψ]; rw [hud z]; ring]
    have hd : HasDerivAt (fun z : ℝ ↦ 1 - 2 * z) (-2) y := by
      convert (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id' y).const_mul 2) using 1; ring
    rw [hd.deriv]; norm_num
  · simp_rw [hJ_poly]
    have h1 : HasDerivAt (fun ε : ℝ ↦ -(1 / 16 : ℝ) + ε * -(1 / 12 : ℝ)) (-(1 / 12 : ℝ)) 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).mul_const (-(1 / 12 : ℝ))).const_add (-(1 / 16 : ℝ))
        using 1; ring
    have h2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * (1 / 12 : ℝ)) 0 0 := by
      convert (hasDerivAt_pow 2 (0 : ℝ)).mul_const (1 / 12 : ℝ) using 1; ring
    convert h1.add h2 using 1; ring
  · have h2eq : (fun y ↦ 2 * u_exact y) = fun y ↦ u_exact y + (1 / 2 : ℝ) * v y := by
      ext y; dsimp [u_exact, v]; ring
    have h0eq : u_exact = fun y ↦ u_exact y + (0 : ℝ) * v y := by ext y; ring
    rw [h2eq]
    calc J_lit (fun y ↦ u_exact y + (1 / 2 : ℝ) * v y)
        < J_lit (fun y ↦ u_exact y + (0 : ℝ) * v y) := by rw [hJ_poly (1 / 2), hJ_poly 0]; norm_num
      _ = J_lit u_exact := by rw [← h0eq]

end ReducedDissipationPotential


end Papers.arxiv_2511_10452
