module
/- Source paper attribution (adapted work):
   Title: Observability on the classes of non-nilpotent solvable three-dimensional Lie groups
   Creators: Victor Ayala, Thiago Matheus Cavalheiro, Alexandre José Santana
   Source: arXiv:2503.19899v1 (2025-03-25), https://arxiv.org/abs/2503.19899
   Copyright: Copyright © 2025 Victor Ayala, Thiago Matheus Cavalheiro, Alexandre José Santana
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Geometry.Lie.Exponential.OneParameter

/-!
# Planar Canonical Matrices and Non-Nilpotent Solvable 3D Lie Algebras

This module formalizes planar $2 \times 2$ canonical matrices, closed-form matrix exponentials,
$\mathrm{GL}_2(\mathbb{R})$ similarity invariants and spectral obstructions, the two-dimensional
non-abelian affine Lie algebra $\mathfrak{r}_2(\mathbb{R})$, and the five Onishchik–Vinberg classes
of non-nilpotent solvable three-dimensional real Lie algebras
($\mathfrak{r}_2, \mathfrak{r}_3, \mathfrak{r}_{3,\lambda}, \mathfrak{r}'_{3,\lambda},
\mathfrak{e}$) realized as semidirect sums $\mathbb{R} \ltimes_\theta \mathbb{R}^2$, together with
their solvability, non-nilpotency, commutant classification, and Lie derivation classification from
Section 3 of Ayala, Cavalheiro, and Santana (`arXiv:2503.19899v1`).

## Main declarations

* `diagMat2`, `jordanMat2`, `lowerJordanMat2`, `rotScaleMat2`, `thetaR2`, `thetaR3`,
  `thetaR3Lambda`, `thetaR3LambdaPrime`, `thetaE`: planar $2 \times 2$ canonical matrices and
  the five structure matrices.
* `contDiff_exp_smul_matrix_elem`, `hasDerivAt_exp_smul_matrix_elem`, `exp_add_smul_matrix`,
  `exp_smul_diagMat2`, `exp_smul_jordanMat2`, `exp_smul_lowerJordanMat2`, `exp_smul_rotScaleMat2`,
  `exp_smul_thetaR2`, `exp_smul_thetaR3`, `exp_smul_thetaR3Lambda`, `exp_smul_thetaR3LambdaPrime`,
  `exp_smul_thetaE`: entrywise smoothness and derivatives, one-parameter homomorphism law, and
  closed-form matrix exponentials.
* `IsSimilarGL2`, `equivalence_isSimilarGL2`, `det_eq_of_isSimilarGL2`, `trace_eq_of_isSimilarGL2`,
  `isSimilarGL2_lowerJordanMat2_jordanMat2`, `det_pos_of_isSimilarGL2_rotScaleMat2`,
  `isUnit_det_of_isSimilarGL2_rotScaleMat2`, `mulVec_ne_smul_of_isSimilarGL2_rotScaleMat2`,
  `apply_zero_one_ne_zero_of_isSimilarGL2_rotScaleMat2`,
  `apply_one_zero_ne_zero_of_isSimilarGL2_rotScaleMat2`, `not_isSimilarGL2_diagMat2_rotScaleMat2`,
  `not_isSimilarGL2_diagMat2_jordanMat2`: $\mathrm{GL}_2(\mathbb{R})$ similarity, spectral
  invariants, and non-similarity obstructions between planar canonical forms.
* `R2LieAlg2D`, `R2LieAlg2D.not_isNilpotent`, `SemidirectLieAlg3D`, `R₂LieAlg`, `R₃LieAlg`,
  `R₃LambdaLieAlg`, `R₃LambdaPrimeLieAlg`, `ELieAlg`, `instIsSolvableSemidirectLieAlg3D`,
  `not_isNilpotent_semidirectLieAlg3D_of_not_isNilpotent`, `commute_thetaR2_iff`,
  `commute_thetaR3_iff`, `commute_thetaR3Lambda_iff_of_ne_one`, `commute_thetaR3Lambda_one`,
  `commute_thetaR3LambdaPrime_iff`, `commute_thetaE_iff`, `semidirectLinearEnd`,
  `semidirectLinearEnd_inl`, `semidirectLinearEnd_inr_one`,
  `isLieDerivation_semidirectLinearEnd_iff`, `mkSemidirectLieDerivation`,
  `existsUnique_semidirectLieDerivation`: the 2D and five 3D solvable non-nilpotent Lie algebras,
  commutants, and Lie derivation classification.

## Source correspondence

* `arXiv:2503.19899v1`, Section 3 (lines 293–320): the five Onishchik–Vinberg classes
  $\mathfrak{r}_2, \mathfrak{r}_3, \mathfrak{r}_{3,\lambda}, \mathfrak{r}'_{3,\lambda},
  \mathfrak{e}$ (`SemidirectLieAlg3D`, `instIsSolvableSemidirectLieAlg3D`,
  `not_isNilpotent_*LieAlg`).
* `arXiv:2503.19899v1`, Section 3.1 (lines 334–343): Lie derivations via $[\mathcal{D}^*, \theta]
  = 0$ (`isLieDerivation_semidirectLinearEnd_iff`, `existsUnique_semidirectLieDerivation`).
* `arXiv:2503.19899v1`, Section 3.2 (lines 393–395 and 486–506, including Eq. (10)):
  $\mathfrak{r}_2(\mathbb{R})$ (`R2LieAlg2D`) and planar $\mathrm{GL}_2(\mathbb{R})$ conjugacy
  classes (`IsSimilarGL2`, `not_isSimilarGL2_diagMat2_rotScaleMat2`,
  `not_isSimilarGL2_diagMat2_jordanMat2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_19899

open LieGroup
open scoped ContDiff Matrix

noncomputable section

/-! ### 1. Planar $2 \times 2$ Canonical Matrices and Closed-Form Exponentials -/

/-- Planar $2 \times 2$ real diagonal matrix with diagonal entries `lam` and `mu`. -/
def diagMat2 (lam mu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![lam, 0], ![0, mu]]
theorem diagMat2_def (lam mu : ℝ) : diagMat2 lam mu = Matrix.of ![![lam, 0], ![0, mu]] := by rfl
@[simp, grind =] theorem diagMat2_zero_zero (lam mu : ℝ) : diagMat2 lam mu 0 0 = lam := by rfl
@[simp, grind =] theorem diagMat2_zero_one (lam mu : ℝ) : diagMat2 lam mu 0 1 = 0 := by rfl
@[simp, grind =] theorem diagMat2_one_zero (lam mu : ℝ) : diagMat2 lam mu 1 0 = 0 := by rfl
@[simp, grind =] theorem diagMat2_one_one (lam mu : ℝ) : diagMat2 lam mu 1 1 = mu := by rfl

/-- Planar $2 \times 2$ upper Jordan block with eigenvalue `lam` and superdiagonal `1`. -/
def jordanMat2 (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![lam, 1], ![0, lam]]
theorem jordanMat2_def (lam : ℝ) : jordanMat2 lam = Matrix.of ![![lam, 1], ![0, lam]] := by rfl
@[simp, grind =] theorem jordanMat2_zero_zero (lam : ℝ) : jordanMat2 lam 0 0 = lam := by rfl
@[simp, grind =] theorem jordanMat2_zero_one (lam : ℝ) : jordanMat2 lam 0 1 = 1 := by rfl
@[simp, grind =] theorem jordanMat2_one_zero (lam : ℝ) : jordanMat2 lam 1 0 = 0 := by rfl
@[simp, grind =] theorem jordanMat2_one_one (lam : ℝ) : jordanMat2 lam 1 1 = lam := by rfl

/-- Planar $2 \times 2$ lower Jordan block with eigenvalue `lam` and subdiagonal `1`. -/
def lowerJordanMat2 (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![lam, 0], ![1, lam]]
theorem lowerJordanMat2_def (lam : ℝ) :
    lowerJordanMat2 lam = Matrix.of ![![lam, 0], ![1, lam]] := by rfl
@[simp, grind =] theorem lowerJordanMat2_zero_zero (lam : ℝ) :
    lowerJordanMat2 lam 0 0 = lam := by rfl
@[simp, grind =] theorem lowerJordanMat2_zero_one (lam : ℝ) : lowerJordanMat2 lam 0 1 = 0 := by rfl
@[simp, grind =] theorem lowerJordanMat2_one_zero (lam : ℝ) : lowerJordanMat2 lam 1 0 = 1 := by rfl
@[simp, grind =] theorem lowerJordanMat2_one_one (lam : ℝ) : lowerJordanMat2 lam 1 1 = lam := by rfl

/-- Planar $2 \times 2$ rotation-scaling matrix with diagonal `a` and skew part `b`. -/
def rotScaleMat2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, -b], ![b, a]]
theorem rotScaleMat2_def (a b : ℝ) : rotScaleMat2 a b = Matrix.of ![![a, -b], ![b, a]] := by rfl
@[simp, grind =] theorem rotScaleMat2_zero_zero (a b : ℝ) : rotScaleMat2 a b 0 0 = a := by rfl
@[simp, grind =] theorem rotScaleMat2_zero_one (a b : ℝ) : rotScaleMat2 a b 0 1 = -b := by rfl
@[simp, grind =] theorem rotScaleMat2_one_zero (a b : ℝ) : rotScaleMat2 a b 1 0 = b := by rfl
@[simp, grind =] theorem rotScaleMat2_one_one (a b : ℝ) : rotScaleMat2 a b 1 1 = a := by rfl

/-- Structure matrix $\theta = \mathrm{diag}(0, 1)$ of $\mathfrak{r}_2$. -/
def thetaR2 : Matrix (Fin 2) (Fin 2) ℝ := diagMat2 0 1
theorem thetaR2_def : thetaR2 = diagMat2 0 1 := by rfl
@[simp, grind =] theorem thetaR2_zero_zero : thetaR2 0 0 = 0 := by rfl
@[simp, grind =] theorem thetaR2_zero_one : thetaR2 0 1 = 0 := by rfl
@[simp, grind =] theorem thetaR2_one_zero : thetaR2 1 0 = 0 := by rfl
@[simp, grind =] theorem thetaR2_one_one : thetaR2 1 1 = 1 := by rfl

/-- Structure matrix $\theta = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$ of $\mathfrak{r}_3$. -/
def thetaR3 : Matrix (Fin 2) (Fin 2) ℝ := jordanMat2 1
theorem thetaR3_def : thetaR3 = jordanMat2 1 := by rfl
@[simp, grind =] theorem thetaR3_zero_zero : thetaR3 0 0 = 1 := by rfl
@[simp, grind =] theorem thetaR3_zero_one : thetaR3 0 1 = 1 := by rfl
@[simp, grind =] theorem thetaR3_one_zero : thetaR3 1 0 = 0 := by rfl
@[simp, grind =] theorem thetaR3_one_one : thetaR3 1 1 = 1 := by rfl

/-- Structure matrix $\theta = \mathrm{diag}(1, \lambda)$ of $\mathfrak{r}_{3,\lambda}$. -/
def thetaR3Lambda (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := diagMat2 1 lam
theorem thetaR3Lambda_def (lam : ℝ) : thetaR3Lambda lam = diagMat2 1 lam := by rfl
@[simp, grind =] theorem thetaR3Lambda_zero_zero (lam : ℝ) : thetaR3Lambda lam 0 0 = 1 := by rfl
@[simp, grind =] theorem thetaR3Lambda_zero_one (lam : ℝ) : thetaR3Lambda lam 0 1 = 0 := by rfl
@[simp, grind =] theorem thetaR3Lambda_one_zero (lam : ℝ) : thetaR3Lambda lam 1 0 = 0 := by rfl
@[simp, grind =] theorem thetaR3Lambda_one_one (lam : ℝ) : thetaR3Lambda lam 1 1 = lam := by rfl

/-- Structure matrix $\theta = \begin{bmatrix} \lambda & -1 \\ 1 & \lambda \end{bmatrix}$ of
$\mathfrak{r}'_{3,\lambda}$. -/
def thetaR3LambdaPrime (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := rotScaleMat2 lam 1
theorem thetaR3LambdaPrime_def (lam : ℝ) : thetaR3LambdaPrime lam = rotScaleMat2 lam 1 := by rfl
@[simp, grind =] theorem thetaR3LambdaPrime_zero_zero (lam : ℝ) :
    thetaR3LambdaPrime lam 0 0 = lam := by rfl
@[simp, grind =] theorem thetaR3LambdaPrime_zero_one (lam : ℝ) :
    thetaR3LambdaPrime lam 0 1 = -1 := by rfl
@[simp, grind =] theorem thetaR3LambdaPrime_one_zero (lam : ℝ) :
    thetaR3LambdaPrime lam 1 0 = 1 := by rfl
@[simp, grind =] theorem thetaR3LambdaPrime_one_one (lam : ℝ) :
    thetaR3LambdaPrime lam 1 1 = lam := by rfl

/-- Structure matrix $\theta = \begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix}$ of $\mathfrak{e}$. -/
@[expose] def thetaE : Matrix (Fin 2) (Fin 2) ℝ := thetaR3LambdaPrime 0
theorem thetaE_def : thetaE = rotScaleMat2 0 1 := by rfl
@[simp, grind =] theorem thetaE_zero_zero : thetaE 0 0 = 0 := by rfl
@[simp, grind =] theorem thetaE_zero_one : thetaE 0 1 = -1 := by rfl
@[simp, grind =] theorem thetaE_one_zero : thetaE 1 0 = 1 := by rfl
@[simp, grind =] theorem thetaE_one_one : thetaE 1 1 = 0 := by rfl

private theorem mat2_ext {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

section OperatorHelpers

open scoped Matrix.Norms.Operator
attribute [local instance] TauCeti.normedAlgebraRatOfReal

private def mat2EquivPiLp : Matrix (Fin 2) (Fin 2) ℝ ≃L[ℝ] (Fin 2 → PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
  { toLinearEquiv :=
      { toFun := fun A i ↦ WithLp.toLp 1 (fun j ↦ A i j)
        invFun := fun g ↦ Matrix.of fun i j ↦ g i j
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    continuous_toFun := continuous_pi fun i ↦
      (PiLp.continuous_toLp 1 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun j ↦ continuous_id.matrix_elem i j)
    continuous_invFun := continuous_matrix fun i j ↦
      (PiLp.continuous_apply 1 (fun _ : Fin 2 ↦ ℝ) j).comp (continuous_apply i) }

private theorem exp_smul_eq_of_oneParam (M : Matrix (Fin 2) (Fin 2) ℝ)
    (F : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (h0 : F 0 = 1)
    (hadd : ∀ s t : ℝ, F (s + t) = F s * F t)
    (hcont : ∀ i j : Fin 2, Continuous (fun t : ℝ ↦ F t i j))
    (hderiv : ∀ i j : Fin 2, HasDerivAt (fun t : ℝ ↦ F t i j) (M i j) 0)
    (s : ℝ) : NormedSpace.exp (s • M) = F s := by
  let fu : ℝ → (Matrix (Fin 2) (Fin 2) ℝ)ˣ := fun t ↦
    { val := F t, inv := F (-t)
      val_inv := by rw [← hadd, add_neg_cancel, h0]
      inv_val := by rw [← hadd, neg_add_cancel, h0] }
  have hF_cont : Continuous F := continuous_matrix fun i j ↦ hcont i j
  let φ : ContinuousMonoidHom (Multiplicative ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
    { toFun := fun t ↦ fu (Multiplicative.toAdd t)
      map_one' := Units.ext (by simpa [fu] using h0)
      map_mul' := fun a b ↦ Units.ext (by simpa [fu] using hadd _ _)
      continuous_toFun := Units.continuous_iff.mpr
        ⟨hF_cont.comp continuous_toAdd, hF_cont.comp continuous_toAdd.neg⟩ }
  have hg : HasDerivAt (fun t : ℝ ↦ mat2EquivPiLp (F t)) (mat2EquivPiLp M) 0 :=
    hasFDerivAt_pi'.mpr fun i ↦
      (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
        0 (hasFDerivAt_pi'.mpr fun j ↦ hderiv i j)
  have hφ_deriv : HasDerivAt (fun t : ℝ ↦ (φ (Multiplicative.ofAdd t) :
      Matrix (Fin 2) (Fin 2) ℝ)) M 0 :=
    mat2EquivPiLp.symm.hasFDerivAt.comp_hasDerivAt 0 hg
  have heq := TauCeti.continuousMonoidHom_eq_expUnitHom_of_hasDerivAt φ M hφ_deriv
  have h1 := DFunLike.congr_fun heq (Multiplicative.ofAdd s)
  have h2 : F s = (TauCeti.expUnit (s • M) : Matrix (Fin 2) (Fin 2) ℝ) :=
    (congrArg Units.val h1).trans (congrArg Units.val (TauCeti.expUnitHom_apply M s))
  exact (TauCeti.expUnit_coe (s • M)).symm.trans h2.symm

/-- Entrywise $C^\infty$ smoothness of the matrix exponential curve `t ↦ NormedSpace.exp (t • θ)`
for any planar $2 \times 2$ real matrix `θ`. -/
theorem contDiff_exp_smul_matrix_elem (θ : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ NormedSpace.exp (t • θ) i j) :=
  ({ toLinearMap := Matrix.entryLinearMap ℝ ℝ i j
     cont := continuous_id.matrix_elem i j } : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ).contDiff.comp
    ((TauCeti.contDiff_exp_smul θ).of_le le_top)

/-- Entrywise time derivative of the matrix exponential curve `r ↦ NormedSpace.exp (r • θ) i j`
at `s : ℝ`. -/
theorem hasDerivAt_exp_smul_matrix_elem (θ : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ)
    (i j : Fin 2) :
    HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • θ) i j)
      ((NormedSpace.exp (s • θ) * θ) i j) s := by
  let proj : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    { toLinearMap := Matrix.entryLinearMap ℝ ℝ i j, cont := continuous_id.matrix_elem i j }
  exact proj.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const (𝕂 := ℝ) θ s)

end OperatorHelpers

/-- One-parameter homomorphism law `exp((s + t) • θ) = exp(s • θ) * exp(t • θ)` for planar
$2 \times 2$ real matrices. -/
theorem exp_add_smul_matrix (θ : Matrix (Fin 2) (Fin 2) ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • θ) = NormedSpace.exp (s • θ) * NormedSpace.exp (t • θ) := by
  rw [add_smul]; exact Matrix.exp_add_of_commute _ _ (((Commute.refl θ).smul_left s).smul_right t)

/-- Closed-form matrix exponential of a scaled planar diagonal matrix `s • diagMat2 lam mu`. -/
theorem exp_smul_diagMat2 (s lam mu : ℝ) :
    NormedSpace.exp (s • diagMat2 lam mu) =
      diagMat2 (Real.exp (s * lam)) (Real.exp (s * mu)) := by
  refine exp_smul_eq_of_oneParam (diagMat2 lam mu)
    (fun t ↦ diagMat2 (Real.exp (t * lam)) (Real.exp (t * mu)))
    (mat2_ext (by simp) (by simp) (by simp) (by simp))
    (fun u v ↦ mat2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul, Real.exp_add])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul, Real.exp_add]))
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp [diagMat2] <;> fun_prop) (fun i j ↦ ?_) s
  fin_cases i <;> fin_cases j
  · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const lam).exp
  · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const mu).exp

/-- Closed-form matrix exponential of a scaled upper Jordan block `s • jordanMat2 lam`. -/
theorem exp_smul_jordanMat2 (s lam : ℝ) :
    NormedSpace.exp (s • jordanMat2 lam) =
      Matrix.of ![![Real.exp (s * lam), s * Real.exp (s * lam)], ![0, Real.exp (s * lam)]] := by
  refine exp_smul_eq_of_oneParam (jordanMat2 lam)
    (fun t ↦ Matrix.of
      ![![Real.exp (t * lam), t * Real.exp (t * lam)], ![0, Real.exp (t * lam)]])
    (mat2_ext (by simp) (by simp) (by simp) (by simp))
    (fun u v ↦ mat2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul, Real.exp_add])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul, Real.exp_add]; ring)
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul, Real.exp_add]))
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop) (fun i j ↦ ?_) s
  fin_cases i <;> fin_cases j
  · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const lam).exp
  · simpa using (hasDerivAt_id (0 : ℝ)).fun_mul (((hasDerivAt_id (0 : ℝ)).mul_const lam).exp)
  · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const lam).exp

/-- Closed-form matrix exponential of a scaled lower Jordan block `s • lowerJordanMat2 lam`. -/
theorem exp_smul_lowerJordanMat2 (s lam : ℝ) :
    NormedSpace.exp (s • lowerJordanMat2 lam) =
      Matrix.of ![![Real.exp (s * lam), 0], ![s * Real.exp (s * lam), Real.exp (s * lam)]] := by
  refine exp_smul_eq_of_oneParam (lowerJordanMat2 lam)
    (fun t ↦ Matrix.of
      ![![Real.exp (t * lam), 0], ![t * Real.exp (t * lam), Real.exp (t * lam)]])
    (mat2_ext (by simp) (by simp) (by simp) (by simp))
    (fun u v ↦ mat2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul, Real.exp_add])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul, Real.exp_add]; ring)
      (by simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul, Real.exp_add]))
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop) (fun i j ↦ ?_) s
  fin_cases i <;> fin_cases j
  · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const lam).exp
  · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa using (hasDerivAt_id (0 : ℝ)).fun_mul (((hasDerivAt_id (0 : ℝ)).mul_const lam).exp)
  · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const lam).exp

/-- Closed-form matrix exponential of a scaled rotation-scaling matrix `s • rotScaleMat2 a b`. -/
theorem exp_smul_rotScaleMat2 (s a b : ℝ) :
    NormedSpace.exp (s • rotScaleMat2 a b) =
      Real.exp (s * a) • rotScaleMat2 (Real.cos (s * b)) (Real.sin (s * b)) := by
  refine exp_smul_eq_of_oneParam (rotScaleMat2 a b)
    (fun t ↦ Real.exp (t * a) • rotScaleMat2 (Real.cos (t * b)) (Real.sin (t * b)))
    (mat2_ext (by simp) (by simp) (by simp) (by simp))
    (fun u v ↦ by
      refine mat2_ext ?_ ?_ ?_ ?_ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul, Real.exp_add,
          Real.cos_add, Real.sin_add] <;> ring)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp [rotScaleMat2] <;> fun_prop)
    (fun i j ↦ ?_) s
  fin_cases i <;> fin_cases j
  · simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a).exp).fun_mul
      (((hasDerivAt_id (0 : ℝ)).mul_const b).cos)
  · simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a).exp).fun_mul
      (((hasDerivAt_id (0 : ℝ)).mul_const b).sin.neg)
  · simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a).exp).fun_mul
      (((hasDerivAt_id (0 : ℝ)).mul_const b).sin)
  · simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a).exp).fun_mul
      (((hasDerivAt_id (0 : ℝ)).mul_const b).cos)

/-- Closed-form matrix exponential `exp (s • thetaR2) = diagMat2 1 (exp s)`. -/
theorem exp_smul_thetaR2 (s : ℝ) :
    NormedSpace.exp (s • thetaR2) = diagMat2 1 (Real.exp s) := by
  rw [thetaR2_def, exp_smul_diagMat2]; simp

/-- Closed-form matrix exponential `exp (s • thetaR3)` of the $\mathfrak{r}_3$ structure matrix. -/
theorem exp_smul_thetaR3 (s : ℝ) :
    NormedSpace.exp (s • thetaR3) =
      Matrix.of ![![Real.exp s, s * Real.exp s], ![0, Real.exp s]] := by
  rw [thetaR3_def, exp_smul_jordanMat2]; simp

/-- Closed-form matrix exponential `exp (s • thetaR3Lambda lam)`. -/
theorem exp_smul_thetaR3Lambda (s lam : ℝ) :
    NormedSpace.exp (s • thetaR3Lambda lam) = diagMat2 (Real.exp s) (Real.exp (s * lam)) := by
  rw [thetaR3Lambda_def, exp_smul_diagMat2]; simp

/-- Closed-form matrix exponential `exp (s • thetaR3LambdaPrime lam)`. -/
theorem exp_smul_thetaR3LambdaPrime (s lam : ℝ) :
    NormedSpace.exp (s • thetaR3LambdaPrime lam) =
      Real.exp (s * lam) • rotScaleMat2 (Real.cos s) (Real.sin s) := by
  rw [thetaR3LambdaPrime_def, exp_smul_rotScaleMat2]; simp

/-- Closed-form matrix exponential `exp (s • thetaE)` of the $\mathfrak{e}$ structure matrix. -/
theorem exp_smul_thetaE (s : ℝ) :
    NormedSpace.exp (s • thetaE) = rotScaleMat2 (Real.cos s) (Real.sin s) := by
  rw [thetaE_def, exp_smul_rotScaleMat2]; simp

/-! ### 2. Similarity in $\mathrm{GL}_2(\mathbb{R})$ and Spectral Invariants -/

/-- Two planar $2 \times 2$ real matrices `A` and `B` are similar in $\mathrm{GL}_2(\mathbb{R})$ if
`P * A * P⁻¹ = B` for some invertible matrix `P : Matrix.GeneralLinearGroup (Fin 2) ℝ`. -/
def IsSimilarGL2 (A B : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ P : Matrix.GeneralLinearGroup (Fin 2) ℝ, P.val * A * P⁻¹.val = B

theorem isSimilarGL2_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    IsSimilarGL2 A B =
      ∃ P : Matrix.GeneralLinearGroup (Fin 2) ℝ, P.val * A * P⁻¹.val = B := by rfl

@[grind =] theorem isSimilarGL2_iff {A B : Matrix (Fin 2) (Fin 2) ℝ} :
    IsSimilarGL2 A B ↔
      ∃ P : Matrix.GeneralLinearGroup (Fin 2) ℝ, P.val * A * P⁻¹.val = B := Iff.rfl

/-- Similarity in $\mathrm{GL}_2(\mathbb{R})$ is reflexive. -/
theorem isSimilarGL2_refl (A : Matrix (Fin 2) (Fin 2) ℝ) : IsSimilarGL2 A A := ⟨1, by simp⟩

/-- Similarity in $\mathrm{GL}_2(\mathbb{R})$ is symmetric. -/
theorem IsSimilarGL2.symm {A B : Matrix (Fin 2) (Fin 2) ℝ} (h : IsSimilarGL2 A B) :
    IsSimilarGL2 B A := by obtain ⟨P, rfl⟩ := h; exact ⟨P⁻¹, by simp [Matrix.mul_assoc]⟩

/-- Similarity in $\mathrm{GL}_2(\mathbb{R})$ is transitive. -/
theorem IsSimilarGL2.trans {A B C : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : IsSimilarGL2 A B) (hBC : IsSimilarGL2 B C) : IsSimilarGL2 A C := by
  obtain ⟨P, rfl⟩ := hAB; obtain ⟨Q, rfl⟩ := hBC
  exact ⟨Q * P, by simp [mul_inv_rev, Matrix.mul_assoc]⟩

/-- `IsSimilarGL2` is an equivalence relation on $2 \times 2$ real matrices. -/
theorem equivalence_isSimilarGL2 : Equivalence IsSimilarGL2 :=
  ⟨isSimilarGL2_refl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- Matrices similar in $\mathrm{GL}_2(\mathbb{R})$ have equal determinants. -/
theorem det_eq_of_isSimilarGL2 {A B : Matrix (Fin 2) (Fin 2) ℝ} (h : IsSimilarGL2 A B) :
    A.det = B.det := by
  obtain ⟨P, rfl⟩ := h
  have hP : P.val.det * P⁻¹.val.det = 1 := by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  calc A.det = (P.val.det * P⁻¹.val.det) * A.det := by rw [hP, one_mul]
    _ = (P.val * A * P⁻¹.val).det := by simp [Matrix.det_mul]; ring

/-- Matrices similar in $\mathrm{GL}_2(\mathbb{R})$ have equal traces. -/
theorem trace_eq_of_isSimilarGL2 {A B : Matrix (Fin 2) (Fin 2) ℝ} (h : IsSimilarGL2 A B) :
    A.trace = B.trace := by
  obtain ⟨P, rfl⟩ := h
  rw [Matrix.trace_mul_comm (P.val * A) P⁻¹.val, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- Every lower Jordan block `lowerJordanMat2 lam` is $\mathrm{GL}_2(\mathbb{R})$-similar to the
corresponding upper Jordan block `jordanMat2 lam`. -/
theorem isSimilarGL2_lowerJordanMat2_jordanMat2 (lam : ℝ) :
    IsSimilarGL2 (lowerJordanMat2 lam) (jordanMat2 lam) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hS : S * S = 1 := by
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨S, S, hS, hS⟩, ?_⟩
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp [S, lowerJordanMat2, jordanMat2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Any matrix similar in $\mathrm{GL}_2(\mathbb{R})$ to `rotScaleMat2 a b` with `b ≠ 0` has
strictly positive determinant. -/
theorem det_pos_of_isSimilarGL2_rotScaleMat2 {A : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hsim : IsSimilarGL2 A (rotScaleMat2 a b)) (hb : b ≠ 0) : 0 < A.det := by
  rw [det_eq_of_isSimilarGL2 hsim, show (rotScaleMat2 a b).det = a ^ 2 + b ^ 2 by
    rw [Matrix.det_fin_two]; simp [rotScaleMat2]; ring]
  positivity

/-- Any matrix similar in $\mathrm{GL}_2(\mathbb{R})$ to `rotScaleMat2 a b` with `b ≠ 0` has unit
determinant. -/
theorem isUnit_det_of_isSimilarGL2_rotScaleMat2 {A : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hsim : IsSimilarGL2 A (rotScaleMat2 a b)) (hb : b ≠ 0) : IsUnit A.det :=
  isUnit_iff_ne_zero.mpr (det_pos_of_isSimilarGL2_rotScaleMat2 hsim hb).ne'

/-- Any matrix similar in $\mathrm{GL}_2(\mathbb{R})$ to `rotScaleMat2 a b` with `b ≠ 0` has no
real eigenvectors. -/
theorem mulVec_ne_smul_of_isSimilarGL2_rotScaleMat2 {A : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hsim : IsSimilarGL2 A (rotScaleMat2 a b)) (hb : b ≠ 0)
    (v : Fin 2 → ℝ) (hv : v ≠ 0) (μ : ℝ) : A *ᵥ v ≠ μ • v := by
  intro heig; obtain ⟨P, hP⟩ := hsim
  let w : Fin 2 → ℝ := P.val *ᵥ v
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv <| by
    calc v = (P⁻¹.val * P.val) *ᵥ v := by rw [Units.inv_mul, Matrix.one_mulVec]
      _ = P⁻¹.val *ᵥ w := (Matrix.mulVec_mulVec v P⁻¹.val P.val).symm
      _ = 0 := by rw [hw0, Matrix.mulVec_zero]
  have hw_eig : rotScaleMat2 a b *ᵥ w = μ • w := by
    rw [← hP]
    calc (P.val * A * P⁻¹.val) *ᵥ (P.val *ᵥ v)
        = (P.val * A * (P⁻¹.val * P.val)) *ᵥ v := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = P.val *ᵥ (A *ᵥ v) := by rw [Units.inv_mul, Matrix.mul_one, Matrix.mulVec_mulVec]
      _ = μ • w := by rw [heig, Matrix.mulVec_smul]
  have h0 : a * w 0 - b * w 1 = μ * w 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using congrFun hw_eig 0
  have h1 : b * w 0 + a * w 1 = μ * w 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hw_eig 1
  have hsq : w 0 ^ 2 + w 1 ^ 2 = 0 :=
    (mul_eq_zero.mp (by linear_combination -w 1 * h0 + w 0 * h1 :
      b * (w 0 ^ 2 + w 1 ^ 2) = 0)).resolve_left hb
  refine hw_ne (funext fun i ↦ ?_)
  fin_cases i
  · change w 0 = 0; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  · change w 1 = 0; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]

/-- Any matrix similar in $\mathrm{GL}_2(\mathbb{R})$ to `rotScaleMat2 a b` with `b ≠ 0` has
nonzero `(0, 1)` entry. -/
theorem apply_zero_one_ne_zero_of_isSimilarGL2_rotScaleMat2 {A : Matrix (Fin 2) (Fin 2) ℝ}
    {a b : ℝ} (hsim : IsSimilarGL2 A (rotScaleMat2 a b)) (hb : b ≠ 0) : A 0 1 ≠ 0 := fun h01 ↦
  mulVec_ne_smul_of_isSimilarGL2_rotScaleMat2 hsim hb ![0, 1]
    (fun h ↦ one_ne_zero (congrFun h 1)) (A 1 1)
    (funext fun i ↦ by fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01])

/-- Any matrix similar in $\mathrm{GL}_2(\mathbb{R})$ to `rotScaleMat2 a b` with `b ≠ 0` has
nonzero `(1, 0)` entry. -/
theorem apply_one_zero_ne_zero_of_isSimilarGL2_rotScaleMat2 {A : Matrix (Fin 2) (Fin 2) ℝ}
    {a b : ℝ} (hsim : IsSimilarGL2 A (rotScaleMat2 a b)) (hb : b ≠ 0) : A 1 0 ≠ 0 := fun h10 ↦
  mulVec_ne_smul_of_isSimilarGL2_rotScaleMat2 hsim hb ![1, 0]
    (fun h ↦ one_ne_zero (congrFun h 0)) (A 0 0)
    (funext fun i ↦ by fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10])

/-- No planar diagonal matrix `diagMat2 lam mu` is similar in $\mathrm{GL}_2(\mathbb{R})$ to a
rotation-scaling matrix `rotScaleMat2 a b` with `b ≠ 0`. -/
theorem not_isSimilarGL2_diagMat2_rotScaleMat2 (lam mu a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    ¬ IsSimilarGL2 (diagMat2 lam mu) (rotScaleMat2 a b) := fun hsim ↦
  mulVec_ne_smul_of_isSimilarGL2_rotScaleMat2 hsim hb ![1, 0]
    (fun h ↦ one_ne_zero (congrFun h 0)) lam
    (funext fun i ↦ by fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])

/-- No planar diagonal matrix `diagMat2 lam mu` is similar in $\mathrm{GL}_2(\mathbb{R})$ to an
upper Jordan block `jordanMat2 ν`. -/
theorem not_isSimilarGL2_diagMat2_jordanMat2 (lam mu ν : ℝ) :
    ¬ IsSimilarGL2 (diagMat2 lam mu) (jordanMat2 ν) := fun hsim ↦ by
  have htr := trace_eq_of_isSimilarGL2 hsim
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at htr
  simp only [diagMat2_zero_zero, diagMat2_one_one, jordanMat2_zero_zero,
    jordanMat2_one_one] at htr
  have hdet := det_eq_of_isSimilarGL2 hsim
  rw [Matrix.det_fin_two, Matrix.det_fin_two] at hdet
  simp only [diagMat2_zero_zero, diagMat2_one_one, diagMat2_zero_one, diagMat2_one_zero,
    jordanMat2_zero_zero, jordanMat2_one_one, jordanMat2_zero_one, jordanMat2_one_zero,
    mul_zero, sub_zero] at hdet
  have hsq : (lam - ν) ^ 2 = 0 := by linear_combination lam * htr - hdet
  have hlam : lam = ν := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hsq)
  have hmu : mu = ν := by linarith
  have hdiag : diagMat2 lam mu = ν • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    mat2_ext (by simp [hlam]) (by simp) (by simp) (by simp [hmu])
  obtain ⟨P, hP⟩ := hsim
  rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Units.mul_inv] at hP
  have h01 := congrArg (fun X ↦ X 0 1) hP
  simp only [Matrix.smul_apply, Matrix.one_apply_ne Fin.zero_ne_one, smul_zero,
    jordanMat2_zero_one] at h01
  exact zero_ne_one h01

/-! ### 3. The Five 3D Non-Nilpotent Solvable Lie Algebras and Derivation Classification -/

/-- The two-dimensional non-abelian affine Lie algebra $\mathfrak{r}_2(\mathbb{R})$ on `ℝ × ℝ`,
with Lie bracket $[(t, x), (s, y)] = (0, t y - s x)$. -/
@[expose] def R2LieAlg2D : Type := ℝ × ℝ

namespace R2LieAlg2D

/-- Coordinate equivalence `R2LieAlg2D ≃ ℝ × ℝ`. -/
@[expose] def toProd : R2LieAlg2D ≃ ℝ × ℝ := Equiv.refl _
/-- Construct an element of `R2LieAlg2D` from coordinates `(t, x)`. -/
def mk (t x : ℝ) : R2LieAlg2D := toProd.symm (t, x)
/-- First coordinate of an element of `R2LieAlg2D`. -/
def t (p : R2LieAlg2D) : ℝ := (toProd p).1
/-- Second coordinate of an element of `R2LieAlg2D`. -/
def x (p : R2LieAlg2D) : ℝ := (toProd p).2

theorem mk_def (t x : ℝ) : mk t x = toProd.symm (t, x) := by rfl
@[simp, grind =] theorem t_mk (a b : ℝ) : (mk a b).t = a := by rfl
@[simp, grind =] theorem x_mk (a b : ℝ) : (mk a b).x = b := by rfl
@[simp, grind =] theorem toProd_mk (a b : ℝ) : toProd (mk a b) = (a, b) := by rfl

@[ext] theorem ext {p q : R2LieAlg2D} (ht : p.t = q.t) (hx : p.x = q.x) : p = q :=
  toProd.injective (Prod.ext ht hx)

/-- Coordinatewise additive commutative group structure on `R2LieAlg2D`. -/
instance : AddCommGroup R2LieAlg2D := toProd.addCommGroup
/-- Coordinatewise real vector space structure on `R2LieAlg2D`. -/
instance : Module ℝ R2LieAlg2D :=
  { toProd with map_add' _ _ := rfl : R2LieAlg2D ≃+ ℝ × ℝ }.module ℝ
/-- Affine Lie bracket `⁅p, q⁆ = (0, p.t * q.x - q.t * p.x)` on `R2LieAlg2D`. -/
instance : Bracket R2LieAlg2D R2LieAlg2D := ⟨fun p q ↦ mk 0 (p.t * q.x - q.t * p.x)⟩

@[simp, grind =] theorem t_zero : (0 : R2LieAlg2D).t = 0 := by rfl
@[simp, grind =] theorem x_zero : (0 : R2LieAlg2D).x = 0 := by rfl
@[simp, grind =] theorem t_add (p q : R2LieAlg2D) : (p + q).t = p.t + q.t := by rfl
@[simp, grind =] theorem x_add (p q : R2LieAlg2D) : (p + q).x = p.x + q.x := by rfl
@[simp, grind =] theorem t_sub (p q : R2LieAlg2D) : (p - q).t = p.t - q.t := by rfl
@[simp, grind =] theorem x_sub (p q : R2LieAlg2D) : (p - q).x = p.x - q.x := by rfl
@[simp, grind =] theorem t_neg (p : R2LieAlg2D) : (-p).t = -p.t := by rfl
@[simp, grind =] theorem x_neg (p : R2LieAlg2D) : (-p).x = -p.x := by rfl
@[simp, grind =] theorem t_smul (c : ℝ) (p : R2LieAlg2D) : (c • p).t = c * p.t := by rfl
@[simp, grind =] theorem x_smul (c : ℝ) (p : R2LieAlg2D) : (c • p).x = c * p.x := by rfl
@[grind =] theorem lie_def (p q : R2LieAlg2D) :
    ⁅p, q⁆ = mk 0 (p.t * q.x - q.t * p.x) := by rfl
@[simp, grind =] theorem t_lie (p q : R2LieAlg2D) : ⁅p, q⁆.t = 0 := by rfl
@[simp, grind =] theorem x_lie (p q : R2LieAlg2D) :
    ⁅p, q⁆.x = p.t * q.x - q.t * p.x := by rfl

/-- `R2LieAlg2D` is a Lie ring under `⁅p, q⁆ = (0, p.t * q.x - q.t * p.x)`. -/
instance : LieRing R2LieAlg2D where
  add_lie _ _ _ := by ext; (· simp); simp; ring
  lie_add _ _ _ := by ext; (· simp); simp; ring
  lie_self _ := by ext <;> simp
  leibniz_lie _ _ _ := by ext; (· simp); simp; ring

/-- `R2LieAlg2D` is a real Lie algebra. -/
instance : LieAlgebra ℝ R2LieAlg2D where
  lie_smul _ _ _ := by ext; (· simp); simp; ring

/-- `R2LieAlg2D` is solvable. -/
instance : LieAlgebra.IsSolvable R2LieAlg2D := by
  refine LieAlgebra.IsSolvable.mk (R := ℝ) (k := 2) (eq_bot_iff.mpr fun p hp ↦ ?_)
  let tLin : R2LieAlg2D →ₗ[ℝ] ℝ :=
    { toFun := t, map_add' := t_add, map_smul' := fun c q ↦ by simp [t_smul] }
  have hle1 : LieAlgebra.derivedSeries ℝ R2LieAlg2D 1 ≤
      ({ toSubmodule := LinearMap.ker tLin, lie_mem := fun {a b} _ ↦ t_lie a b } :
        LieIdeal ℝ R2LieAlg2D) := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    exact fun a _ b _ ↦ t_lie a b
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    ← LieAlgebra.derivedSeries_def] at hp
  have hle2 : ⁅LieAlgebra.derivedSeries ℝ R2LieAlg2D 1,
      LieAlgebra.derivedSeries ℝ R2LieAlg2D 1⁆ ≤ ⊥ := by
    rw [LieSubmodule.lie_le_iff]; intro a ha b hb
    have hat : a.t = 0 := hle1 ha; have hbt : b.t = 0 := hle1 hb
    rw [LieSubmodule.mem_bot]; ext <;> simp [hat, hbt]
  exact hle2 hp

/-- `R2LieAlg2D` is not nilpotent. -/
theorem not_isNilpotent : ¬ LieRing.IsNilpotent R2LieAlg2D := fun hnil ↦ by
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff ℝ R2LieAlg2D R2LieAlg2D).mp hnil
  have hmem : ∀ n : ℕ,
      mk 0 1 ∈ LieModule.lowerCentralSeries ℝ R2LieAlg2D R2LieAlg2D n := fun n ↦ by
    induction n with
    | zero => exact LieSubmodule.mem_top _
    | succ n ih =>
      rw [show mk 0 1 = ⁅mk 1 0, mk 0 1⁆ by ext <;> simp, LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (mk 1 0)) ih
  have hm := hmem k; rw [hk, LieSubmodule.mem_bot] at hm; exact one_ne_zero (congrArg x hm)

end R2LieAlg2D

section SemidirectLieAlg

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem pi2_lie_eq_zero (u v : Fin 2 → ℝ) : ⁅u, v⁆ = 0 :=
  funext fun i ↦ show u i * v i - v i * u i = 0 by ring

private theorem real_lie_eq_zero (s t : ℝ) : ⁅s, t⁆ = 0 := show s * t - t * s = 0 by ring

/-- Derivation of the abelian Lie algebra `Fin 2 → ℝ` given by left multiplication by `θ`. -/
def thetaLieDerivation (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    LieDerivation ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) where
  toLinearMap := Matrix.mulVecLin θ
  leibniz' u v := by rw [pi2_lie_eq_zero u v, map_zero, pi2_lie_eq_zero, pi2_lie_eq_zero, sub_zero]

@[simp, grind =] theorem thetaLieDerivation_apply (θ : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    thetaLieDerivation θ v = θ *ᵥ v := by rfl

/-- Lie algebra homomorphism `ℝ →ₗ⁅ℝ⁆ LieDerivation ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)` sending `1 : ℝ`
to `v ↦ θ *ᵥ v`. -/
def thetaLieDerivationHom (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    ℝ →ₗ⁅ℝ⁆ LieDerivation ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) where
  toLinearMap := LinearMap.toSpanSingleton ℝ _ (thetaLieDerivation θ)
  map_lie' {s t} := by
    ext v i; rw [real_lie_eq_zero s t]
    change (0 • thetaLieDerivation θ) v i =
      ⁅s • thetaLieDerivation θ, t • thetaLieDerivation θ⁆ v i
    rw [zero_smul, LieDerivation.zero_apply, Pi.zero_apply, LieDerivation.commutator_apply,
      Pi.sub_apply, LieDerivation.smul_apply, LieDerivation.smul_apply,
      thetaLieDerivation_apply, thetaLieDerivation_apply,
      LieDerivation.smul_apply, LieDerivation.smul_apply,
      thetaLieDerivation_apply, thetaLieDerivation_apply]
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring

@[simp, grind =] theorem thetaLieDerivationHom_apply (θ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ)
    (v : Fin 2 → ℝ) : thetaLieDerivationHom θ t v = t • (θ *ᵥ v) := by rfl

/-- The three-dimensional semidirect-sum real Lie algebra
$\mathfrak{g}_\theta = \mathbb{R} \ltimes_\theta \mathbb{R}^2$. -/
abbrev SemidirectLieAlg3D (θ : Matrix (Fin 2) (Fin 2) ℝ) :=
  LieAlgebra.SemiDirectSum (Fin 2 → ℝ) ℝ (thetaLieDerivationHom θ)

/-- The Lie algebra $\mathfrak{r}_2 = \mathbb{R} \ltimes_{\theta_{R_2}} \mathbb{R}^2$. -/
abbrev R₂LieAlg := SemidirectLieAlg3D thetaR2
/-- The Lie algebra $\mathfrak{r}_3 = \mathbb{R} \ltimes_{\theta_{R_3}} \mathbb{R}^2$. -/
abbrev R₃LieAlg := SemidirectLieAlg3D thetaR3
/-- The Lie algebra $\mathfrak{r}_{3,\lambda}$. -/
abbrev R₃LambdaLieAlg (lam : ℝ) := SemidirectLieAlg3D (thetaR3Lambda lam)
/-- The Lie algebra $\mathfrak{r}'_{3,\lambda}$. -/
abbrev R₃LambdaPrimeLieAlg (lam : ℝ) := SemidirectLieAlg3D (thetaR3LambdaPrime lam)
/-- The Euclidean motion Lie algebra $\mathfrak{e}$. -/
abbrev ELieAlg := SemidirectLieAlg3D thetaE

/-- Canonical Lie inclusion `v ↦ ⟨v, 0⟩` of `Fin 2 → ℝ` into `SemidirectLieAlg3D θ`. -/
def semidirectInl (θ : Matrix (Fin 2) (Fin 2) ℝ) : (Fin 2 → ℝ) →ₗ⁅ℝ⁆ SemidirectLieAlg3D θ :=
  LieAlgebra.SemiDirectSum.inl (thetaLieDerivationHom θ)

/-- Canonical Lie inclusion `t ↦ ⟨0, t⟩` of `ℝ` into `SemidirectLieAlg3D θ`. -/
def semidirectInr (θ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ →ₗ⁅ℝ⁆ SemidirectLieAlg3D θ :=
  LieAlgebra.SemiDirectSum.inr (thetaLieDerivationHom θ)

@[simp, grind =] theorem semidirectInl_apply (θ : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    semidirectInl θ v = ⟨v, 0⟩ := by rfl
@[simp, grind =] theorem semidirectInr_apply (θ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    semidirectInr θ t = ⟨0, t⟩ := by rfl

/-- Explicit Lie bracket formula in `SemidirectLieAlg3D θ`:
`⁅⟨u, s⟩, ⟨v, t⟩⁆ = ⟨s • (θ *ᵥ v) - t • (θ *ᵥ u), 0⟩`. -/
theorem lie_semidirectLieAlg3D_mk (θ : Matrix (Fin 2) (Fin 2) ℝ) (x y : SemidirectLieAlg3D θ) :
    ⁅x, y⁆ = ⟨x.right • (θ *ᵥ y.left) - y.right • (θ *ᵥ x.left), 0⟩ := by
  rw [LieAlgebra.SemiDirectSum.lie_eq_mk, pi2_lie_eq_zero, real_lie_eq_zero, zero_add]; rfl

/-- Every three-dimensional semidirect Lie algebra `SemidirectLieAlg3D θ` is solvable. -/
instance instIsSolvableSemidirectLieAlg3D (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    LieAlgebra.IsSolvable (SemidirectLieAlg3D θ) := by
  refine LieAlgebra.IsSolvable.mk (R := ℝ) (k := 2) (eq_bot_iff.mpr fun z hz ↦ ?_)
  have hle1 : LieAlgebra.derivedSeries ℝ (SemidirectLieAlg3D θ) 1 ≤
      (LieAlgebra.SemiDirectSum.projr (thetaLieDerivationHom θ)).ker := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    intro a _ b _
    rw [LieHom.mem_ker, LieAlgebra.SemiDirectSum.projr_mk, lie_semidirectLieAlg3D_mk]
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    ← LieAlgebra.derivedSeries_def] at hz
  have hle2 : ⁅LieAlgebra.derivedSeries ℝ (SemidirectLieAlg3D θ) 1,
      LieAlgebra.derivedSeries ℝ (SemidirectLieAlg3D θ) 1⁆ ≤ ⊥ := by
    rw [LieSubmodule.lie_le_iff]; intro a ha b hb
    have har : a.right = 0 := hle1 ha; have hbr : b.right = 0 := hle1 hb
    rw [LieSubmodule.mem_bot, lie_semidirectLieAlg3D_mk, har, hbr]; simp
  exact hle2 hz

private theorem lowerCentralSeries_mem_pow_mulVec (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (v : Fin 2 → ℝ) (k : ℕ) :
    semidirectInl θ ((θ ^ k) *ᵥ v) ∈
      LieModule.lowerCentralSeries ℝ (SemidirectLieAlg3D θ) (SemidirectLieAlg3D θ) k := by
  induction k generalizing v with
  | zero => exact LieSubmodule.mem_top _
  | succ k ih =>
    have hbr : ⁅semidirectInr θ 1, semidirectInl θ ((θ ^ k) *ᵥ v)⁆ =
        semidirectInl θ ((θ ^ (k + 1)) *ᵥ v) := by
      rw [semidirectInr_apply, semidirectInl_apply, lie_semidirectLieAlg3D_mk]
      ext; (· simp [pow_succ', Matrix.mulVec_mulVec]); rfl
    rw [← hbr, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (ih v)

/-- Whenever `θ` is not nilpotent, `SemidirectLieAlg3D θ` is not nilpotent. -/
theorem not_isNilpotent_semidirectLieAlg3D_of_not_isNilpotent
    {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : ¬ IsNilpotent θ) :
    ¬ LieModule.IsNilpotent (SemidirectLieAlg3D θ) (SemidirectLieAlg3D θ) := fun hnil ↦ by
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff ℝ
    (SemidirectLieAlg3D θ) (SemidirectLieAlg3D θ)).mp hnil
  refine hθ ⟨k, Matrix.ext fun i j ↦ ?_⟩
  have hmem := lowerCentralSeries_mem_pow_mulVec θ (Pi.single j 1) k
  rw [hk, LieSubmodule.mem_bot] at hmem
  simpa [Matrix.mulVec_single, mul_one] using
    congrFun (congrArg LieAlgebra.SemiDirectSum.left hmem) i

private theorem trace_eq_zero_and_det_eq_zero_of_isNilpotent
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsNilpotent M) : M.trace = 0 ∧ M.det = 0 := by
  obtain ⟨k, hk⟩ := hM
  cases k with
  | zero =>
    have h10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := by rw [← pow_zero M, hk]; rfl
    exact (one_ne_zero h10).elim
  | succ k =>
    have hdet : M.det = 0 := (pow_eq_zero_iff (Nat.succ_ne_zero k)).mp <| by
      rw [← Matrix.det_pow, hk, Matrix.det_fin_two]; simp
    have hdet0 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by rwa [Matrix.det_fin_two] at hdet
    have hsq : M ^ 2 = M.trace • M := by
      refine mat2_ext ?_ ?_ ?_ ?_ <;>
        (rw [sq]; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
          Matrix.smul_apply, smul_eq_mul]; nlinarith [hdet0])
    refine ⟨?_, hdet⟩
    by_contra htr
    have hpow_tr : ∀ n : ℕ, M ^ (n + 1) = (M.trace ^ n) • M := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, Matrix.smul_mul, ← sq, hsq, smul_smul, ← pow_succ]
    have hM0 : M ≠ 0 := fun h0 ↦ htr (by rw [h0, Matrix.trace_zero])
    exact hM0 ((smul_eq_zero.mp (hpow_tr k ▸ hk)).resolve_left (pow_ne_zero k htr))

/-- `thetaR2` is not nilpotent. -/
theorem not_isNilpotent_thetaR2 : ¬ IsNilpotent thetaR2 := fun h ↦ by
  have htr := (trace_eq_zero_and_det_eq_zero_of_isNilpotent h).1
  rw [Matrix.trace_fin_two] at htr; norm_num [thetaR2] at htr

/-- `thetaR3` is not nilpotent. -/
theorem not_isNilpotent_thetaR3 : ¬ IsNilpotent thetaR3 := fun h ↦ by
  have hdet := (trace_eq_zero_and_det_eq_zero_of_isNilpotent h).2
  rw [Matrix.det_fin_two] at hdet; norm_num [thetaR3] at hdet

/-- `thetaR3Lambda lam` is not nilpotent for every `lam : ℝ`. -/
theorem not_isNilpotent_thetaR3Lambda (lam : ℝ) : ¬ IsNilpotent (thetaR3Lambda lam) := fun h ↦ by
  obtain ⟨htr, hdet⟩ := trace_eq_zero_and_det_eq_zero_of_isNilpotent h
  rw [Matrix.trace_fin_two] at htr; rw [Matrix.det_fin_two] at hdet
  simp only [thetaR3Lambda_zero_zero, thetaR3Lambda_one_one, thetaR3Lambda_zero_one,
    thetaR3Lambda_one_zero] at htr hdet; linarith

/-- `thetaR3LambdaPrime lam` is not nilpotent for every `lam : ℝ`. -/
theorem not_isNilpotent_thetaR3LambdaPrime (lam : ℝ) :
    ¬ IsNilpotent (thetaR3LambdaPrime lam) := fun h ↦ by
  have hdet := (trace_eq_zero_and_det_eq_zero_of_isNilpotent h).2
  rw [Matrix.det_fin_two] at hdet
  simp only [thetaR3LambdaPrime_zero_zero, thetaR3LambdaPrime_one_one,
    thetaR3LambdaPrime_zero_one, thetaR3LambdaPrime_one_zero] at hdet; nlinarith [sq_nonneg lam]

/-- `thetaE` is not nilpotent. -/
theorem not_isNilpotent_thetaE : ¬ IsNilpotent thetaE := fun h ↦ by
  have hdet := (trace_eq_zero_and_det_eq_zero_of_isNilpotent h).2
  rw [Matrix.det_fin_two] at hdet; norm_num [thetaE] at hdet

/-- The Lie algebra $\mathfrak{r}_2$ (`R₂LieAlg`) is not nilpotent. -/
theorem not_isNilpotent_r2LieAlg : ¬ LieModule.IsNilpotent R₂LieAlg R₂LieAlg :=
  not_isNilpotent_semidirectLieAlg3D_of_not_isNilpotent not_isNilpotent_thetaR2

/-- The Lie algebra $\mathfrak{r}_3$ (`R₃LieAlg`) is not nilpotent. -/
theorem not_isNilpotent_r3LieAlg : ¬ LieModule.IsNilpotent R₃LieAlg R₃LieAlg :=
  not_isNilpotent_semidirectLieAlg3D_of_not_isNilpotent not_isNilpotent_thetaR3

/-- The Lie algebra $\mathfrak{r}_{3,\lambda}$ (`R₃LambdaLieAlg lam`) is not nilpotent. -/
theorem not_isNilpotent_r3LambdaLieAlg (lam : ℝ) :
    ¬ LieModule.IsNilpotent (R₃LambdaLieAlg lam) (R₃LambdaLieAlg lam) :=
  not_isNilpotent_semidirectLieAlg3D_of_not_isNilpotent (not_isNilpotent_thetaR3Lambda lam)

/-- The Lie algebra $\mathfrak{r}'_{3,\lambda}$ (`R₃LambdaPrimeLieAlg lam`) is not nilpotent. -/
theorem not_isNilpotent_r3LambdaPrimeLieAlg (lam : ℝ) :
    ¬ LieModule.IsNilpotent (R₃LambdaPrimeLieAlg lam) (R₃LambdaPrimeLieAlg lam) :=
  not_isNilpotent_semidirectLieAlg3D_of_not_isNilpotent (not_isNilpotent_thetaR3LambdaPrime lam)

/-- The Euclidean Lie algebra $\mathfrak{e}$ (`ELieAlg`) is not nilpotent. -/
theorem not_isNilpotent_eLieAlg : ¬ LieModule.IsNilpotent ELieAlg ELieAlg :=
  not_isNilpotent_semidirectLieAlg3D_of_not_isNilpotent not_isNilpotent_thetaE

/-- A $2 \times 2$ real matrix commutes with `thetaR2` iff it is diagonal. -/
theorem commute_thetaR2_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Commute M thetaR2 ↔ ∃ a d : ℝ, M = diagMat2 a d := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · change M * thetaR2 = thetaR2 * M at h
    have h01 : M 0 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun X ↦ X 0 1) h
    have h10 : M 1 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using (congrArg (fun X ↦ X 1 0) h).symm
    exact ⟨M 0 0, M 1 1, mat2_ext rfl h01 h10 rfl⟩
  · rintro ⟨a, d, rfl⟩; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- A $2 \times 2$ real matrix commutes with `thetaR3` iff it is upper triangular with equal
diagonal entries. -/
theorem commute_thetaR3_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Commute M thetaR3 ↔ ∃ a b : ℝ, M = Matrix.of ![![a, b], ![0, a]] := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · change M * thetaR3 = thetaR3 * M at h
    have h00 : M 0 0 = M 0 0 + M 1 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun X ↦ X 0 0) h
    have h01 : M 0 0 + M 0 1 = M 0 1 + M 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun X ↦ X 0 1) h
    exact ⟨M 0 0, M 0 1, mat2_ext rfl rfl (show M 1 0 = 0 by linarith)
      (show M 1 1 = M 0 0 by linarith)⟩
  · rintro ⟨a, b, rfl⟩
    exact mat2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- For `lam ≠ 1`, a $2 \times 2$ real matrix commutes with `thetaR3Lambda lam` iff it is
diagonal. -/
theorem commute_thetaR3Lambda_iff_of_ne_one {lam : ℝ} (hlam : lam ≠ 1)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Commute M (thetaR3Lambda lam) ↔ ∃ a d : ℝ, M = diagMat2 a d := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · change M * thetaR3Lambda lam = thetaR3Lambda lam * M at h
    have h01 : M 0 1 * lam = M 0 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun X ↦ X 0 1) h
    have h10 : M 1 0 = lam * M 1 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun X ↦ X 1 0) h
    have hne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
    have hm01 : M 0 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination h01 : M 0 1 * (lam - 1) = 0)).resolve_right hne
    have hm10 : M 1 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination -h10 : M 1 0 * (lam - 1) = 0)).resolve_right hne
    exact ⟨M 0 0, M 1 1, mat2_ext rfl hm01 hm10 rfl⟩
  · rintro ⟨a, d, rfl⟩
    exact mat2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)

/-- Every $2 \times 2$ real matrix commutes with `thetaR3Lambda 1`. -/
theorem commute_thetaR3Lambda_one (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Commute M (thetaR3Lambda 1) := by
  rw [show thetaR3Lambda 1 = 1 from mat2_ext rfl rfl rfl rfl]; exact Commute.one_right M

/-- A $2 \times 2$ real matrix commutes with `thetaR3LambdaPrime lam` iff it has the form
`rotScaleMat2 a b`. -/
theorem commute_thetaR3LambdaPrime_iff (lam : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Commute M (thetaR3LambdaPrime lam) ↔ ∃ a b : ℝ, M = rotScaleMat2 a b := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · change M * thetaR3LambdaPrime lam = thetaR3LambdaPrime lam * M at h
    have h00 : M 0 0 * lam + M 0 1 = lam * M 0 0 - M 1 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg] using congrArg (fun X ↦ X 0 0) h
    have h01 : -M 0 0 + M 0 1 * lam = lam * M 0 1 - M 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg] using congrArg (fun X ↦ X 0 1) h
    exact ⟨M 0 0, M 1 0, mat2_ext rfl (by rw [rotScaleMat2_zero_one]; linarith) rfl
      (by rw [rotScaleMat2_one_one]; linarith)⟩
  · rintro ⟨a, b, rfl⟩
    refine mat2_ext ?_ ?_ ?_ ?_ <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)

/-- A $2 \times 2$ real matrix commutes with `thetaE` iff it has the form `rotScaleMat2 a b`. -/
theorem commute_thetaE_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Commute M thetaE ↔ ∃ a b : ℝ, M = rotScaleMat2 a b :=
  commute_thetaR3LambdaPrime_iff 0 M

/-- Linear endomorphism of `SemidirectLieAlg3D θ` sending `⟨v, t⟩` to `⟨Dstar *ᵥ v + t • ξ, 0⟩`. -/
def semidirectLinearEnd (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    SemidirectLieAlg3D θ →ₗ[ℝ] SemidirectLieAlg3D θ where
  toFun z := ⟨Dstar *ᵥ z.left + z.right • ξ, 0⟩
  map_add' x y := by
    ext i
    · simp only [LieAlgebra.SemiDirectSum.add_eq_mk, Matrix.mulVec_add, add_smul, Pi.add_apply]
      ring
    · simp
  map_smul' c x := by ext <;> simp [Matrix.mulVec_smul, smul_add, mul_smul]

@[simp, grind =] theorem semidirectLinearEnd_apply (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin 2 → ℝ) (z : SemidirectLieAlg3D θ) :
    semidirectLinearEnd θ Dstar ξ z = ⟨Dstar *ᵥ z.left + z.right • ξ, 0⟩ := by rfl

/-- `semidirectLinearEnd θ Dstar ξ` acts on `semidirectInl θ v` by left multiplication by
`Dstar`. -/
theorem semidirectLinearEnd_inl (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ v : Fin 2 → ℝ) :
    semidirectLinearEnd θ Dstar ξ (semidirectInl θ v) = semidirectInl θ (Dstar *ᵥ v) := by
  ext <;> simp

/-- `semidirectLinearEnd θ Dstar ξ` sends the scalar generator `semidirectInr θ 1` to
`semidirectInl θ ξ`. -/
theorem semidirectLinearEnd_inr_one (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    semidirectLinearEnd θ Dstar ξ (semidirectInr θ 1) = semidirectInl θ ξ := by
  ext <;> simp

/-- `semidirectLinearEnd θ Dstar ξ` satisfies the Leibniz derivation rule iff `Commute Dstar θ`. -/
theorem isLieDerivation_semidirectLinearEnd_iff (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin 2 → ℝ) :
    (∀ x y : SemidirectLieAlg3D θ,
      semidirectLinearEnd θ Dstar ξ ⁅x, y⁆ =
        ⁅semidirectLinearEnd θ Dstar ξ x, y⁆ + ⁅x, semidirectLinearEnd θ Dstar ξ y⁆) ↔
      Commute Dstar θ := by
  refine ⟨fun hleib ↦ ?_, fun hcomm x y ↦ ?_⟩
  · change Dstar * θ = θ * Dstar; ext i j
    have h := hleib (semidirectInr θ 1) (semidirectInl θ (Pi.single j 1))
    simp only [semidirectInl_apply, semidirectInr_apply, lie_semidirectLieAlg3D_mk,
      semidirectLinearEnd_apply, one_smul, zero_smul, sub_zero, add_zero, Matrix.mulVec_zero,
      zero_add, LieAlgebra.SemiDirectSum.add_eq_mk] at h
    have hleft : (Dstar *ᵥ (θ *ᵥ Pi.single j 1)) i = (θ *ᵥ (Dstar *ᵥ Pi.single j 1)) i :=
      congrFun (congrArg LieAlgebra.SemiDirectSum.left h) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hleft
    simpa [Matrix.mulVec_single] using hleft
  · change Dstar * θ = θ * Dstar at hcomm
    simp only [lie_semidirectLieAlg3D_mk, semidirectLinearEnd_apply, zero_smul, add_zero,
      LieAlgebra.SemiDirectSum.add_eq_mk, sub_zero, zero_sub]
    ext i
    · simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hcomm,
        Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rfl

/-- Bundled `LieDerivation` on `SemidirectLieAlg3D θ` from `Dstar` commuting with `θ` and `ξ`. -/
def mkSemidirectLieDerivation (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ)
    (hcomm : Commute Dstar θ) (ξ : Fin 2 → ℝ) :
    LieDerivation ℝ (SemidirectLieAlg3D θ) (SemidirectLieAlg3D θ) where
  toLinearMap := semidirectLinearEnd θ Dstar ξ
  leibniz' a b := by
    rw [(isLieDerivation_semidirectLinearEnd_iff θ Dstar ξ).mpr hcomm a b,
      ← lie_skew b (semidirectLinearEnd θ Dstar ξ a), sub_neg_eq_add, add_comm]

@[simp, grind =] theorem mkSemidirectLieDerivation_apply (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ)
    (hcomm : Commute Dstar θ) (ξ : Fin 2 → ℝ) (z : SemidirectLieAlg3D θ) :
    mkSemidirectLieDerivation θ Dstar hcomm ξ z = ⟨Dstar *ᵥ z.left + z.right • ξ, 0⟩ := by rfl

/-- Every derivation of `SemidirectLieAlg3D θ` (for any non-nilpotent `θ`) is uniquely of the form
`mkSemidirectLieDerivation θ Dstar hcomm ξ` with `Commute Dstar θ`. -/
theorem existsUnique_semidirectLieDerivation {θ : Matrix (Fin 2) (Fin 2) ℝ}
    (hθ : ¬ IsNilpotent θ)
    (D : LieDerivation ℝ (SemidirectLieAlg3D θ) (SemidirectLieAlg3D θ)) :
    ∃! p : Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ),
      ∃ hcomm : Commute p.1 θ, D = mkSemidirectLieDerivation θ p.1 hcomm p.2 := by
  have hright_inl : ∀ v : Fin 2 → ℝ, (D (semidirectInl θ v)).right = 0 := by
    have hright_im : ∀ w : Fin 2 → ℝ, (D (semidirectInl θ (θ *ᵥ w))).right = 0 := fun w ↦ by
      have hbr : semidirectInl θ (θ *ᵥ w) = ⁅semidirectInr θ 1, semidirectInl θ w⁆ := by
        rw [semidirectInr_apply, semidirectInl_apply, lie_semidirectLieAlg3D_mk]; ext <;> simp
      rw [hbr, D.apply_lie_eq_add, LieAlgebra.SemiDirectSum.add_eq_mk,
        lie_semidirectLieAlg3D_mk, lie_semidirectLieAlg3D_mk]; simp
    have hrel : ∀ u v : Fin 2 → ℝ,
        (D (semidirectInl θ v)).right • (θ *ᵥ u) = (D (semidirectInl θ u)).right • (θ *ᵥ v) := by
      intro u v
      have h0 : ⁅semidirectInl θ u, semidirectInl θ v⁆ = 0 := by
        rw [semidirectInl_apply, semidirectInl_apply, lie_semidirectLieAlg3D_mk]; ext <;> simp
      have hd := congrArg (fun z : SemidirectLieAlg3D θ ↦ z.left)
        (D.apply_lie_eq_add (semidirectInl θ u) (semidirectInl θ v))
      rw [h0, map_zero] at hd
      simp only [LieAlgebra.SemiDirectSum.zero_eq_mk, LieAlgebra.SemiDirectSum.add_eq_mk,
        semidirectInl_apply, lie_semidirectLieAlg3D_mk, zero_smul, zero_sub, sub_zero] at hd
      ext i; have hdi := congrFun hd i
      simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hdi
      simp only [semidirectInl_apply, Pi.smul_apply, smul_eq_mul]; linarith
    have hw : ∃ w : Fin 2 → ℝ, (θ ^ 2) *ᵥ w ≠ 0 := by
      by_contra hall; push Not at hall; refine hθ ⟨2, Matrix.ext fun i j ↦ ?_⟩
      simpa [Matrix.mulVec_single, mul_one] using congrFun (hall (Pi.single j 1)) i
    obtain ⟨w, hw_ne⟩ := hw
    have hw_θ2 : θ *ᵥ (θ *ᵥ w) ≠ 0 := by rwa [sq, ← Matrix.mulVec_mulVec] at hw_ne
    intro v; have hr := hrel (θ *ᵥ w) v; rw [hright_im w, zero_smul] at hr
    exact (smul_eq_zero.mp hr).resolve_right hw_θ2
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ (D (semidirectInl θ v)).left
      map_add' := fun u v ↦ by
        change (D (semidirectInl θ (u + v))).left = (D _ + D _).left; rw [map_add, map_add]
      map_smul' := fun c v ↦ by
        change (D (semidirectInl θ (c • v))).left = (c • D _).left; rw [map_smul, map_smul] }
  let M : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix' L
  have hM_mul : ∀ v : Fin 2 → ℝ, M *ᵥ v = L v := fun v ↦ by
    change Matrix.toLin' (LinearMap.toMatrix' L) v = L v; rw [Matrix.toLin'_toMatrix']
  have hright_inr : (D (semidirectInr θ 1)).right = 0 := by
    set c : ℝ := (D (semidirectInr θ 1)).right
    have hL : ∀ v : Fin 2 → ℝ, L (θ *ᵥ v) = θ *ᵥ L v + c • (θ *ᵥ v) := fun v ↦ by
      have hbr : ⁅semidirectInr θ 1, semidirectInl θ v⁆ = semidirectInl θ (θ *ᵥ v) := by
        rw [semidirectInr_apply, semidirectInl_apply, lie_semidirectLieAlg3D_mk]; ext <;> simp
      have hd := congrArg LieAlgebra.SemiDirectSum.left
        (D.apply_lie_eq_add (semidirectInr θ 1) (semidirectInl θ v))
      rw [hbr, LieAlgebra.SemiDirectSum.add_eq_mk, lie_semidirectLieAlg3D_mk,
        lie_semidirectLieAlg3D_mk] at hd
      simpa [L, c, hright_inl v] using hd
    have hmat : M * θ - θ * M = c • θ := Matrix.ext fun i j ↦ by
      have hv := congrFun (hL (Pi.single j 1)) i
      simp only [← hM_mul, Pi.add_apply, Pi.smul_apply] at hv
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hv
      have h1 : ((M * θ) *ᵥ Pi.single j (1 : ℝ)) i = (M * θ) i j := by simp [Matrix.mulVec_single]
      have h2 : ((θ * M) *ᵥ Pi.single j (1 : ℝ)) i = (θ * M) i j := by simp [Matrix.mulVec_single]
      have h3 : (θ *ᵥ Pi.single j (1 : ℝ)) i = θ i j := by simp [Matrix.mulVec_single]
      rw [h1, h2, h3] at hv
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hv ⊢; linarith
    have htr1 : c * θ.trace = 0 := by
      have ht := congrArg Matrix.trace hmat
      rwa [Matrix.trace_sub, Matrix.trace_mul_comm M θ, sub_self, Matrix.trace_smul,
        smul_eq_mul, eq_comm] at ht
    have hmat2 : M * (θ * θ) - θ * (M * θ) = c • (θ * θ) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul, hmat, Matrix.smul_mul]
    have htr2 : c * (θ * θ).trace = 0 := by
      have ht := congrArg Matrix.trace hmat2
      rwa [Matrix.trace_sub, Matrix.trace_mul_comm θ (M * θ), ← Matrix.mul_assoc, sub_self,
        Matrix.trace_smul, smul_eq_mul, eq_comm] at ht
    by_contra hc
    have hθ_tr : θ 0 0 + θ 1 1 = 0 := by
      simpa [Matrix.trace_fin_two] using (mul_eq_zero.mp htr1).resolve_left hc
    have hθ2_tr : (θ 0 0 * θ 0 0 + θ 0 1 * θ 1 0) + (θ 1 0 * θ 0 1 + θ 1 1 * θ 1 1) = 0 := by
      simpa [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] using
        (mul_eq_zero.mp htr2).resolve_left hc
    have hdet0 : θ 0 0 * θ 1 1 - θ 0 1 * θ 1 0 = 0 := by nlinarith
    refine hθ ⟨2, mat2_ext ?_ ?_ ?_ ?_⟩
    · rw [sq]; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]; nlinarith
    · rw [sq]; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
      linear_combination θ 0 1 * hθ_tr
    · rw [sq]; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
      linear_combination θ 1 0 * hθ_tr
    · rw [sq]; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]; nlinarith
  let ξ : Fin 2 → ℝ := (D (semidirectInr θ 1)).left
  have hD_apply : ∀ z : SemidirectLieAlg3D θ, D z = semidirectLinearEnd θ M ξ z := fun z ↦ by
    conv_lhs => rw [show z = semidirectInl θ z.left + z.right • semidirectInr θ 1 by ext <;> simp]
    rw [map_add, map_smul, show D (semidirectInl θ z.left) = ⟨M *ᵥ z.left, 0⟩ from
      LieAlgebra.SemiDirectSum.ext (hM_mul z.left).symm (hright_inl z.left),
      show D (semidirectInr θ 1) = ⟨ξ, 0⟩ from LieAlgebra.SemiDirectSum.ext rfl hright_inr]
    ext <;> simp
  have hcomm : Commute M θ := (isLieDerivation_semidirectLinearEnd_iff θ M ξ).mp fun x y ↦ by
    rw [← hD_apply, ← hD_apply, ← hD_apply, D.apply_lie_eq_add, add_comm]
  refine ⟨(M, ξ), ⟨hcomm, LieDerivation.ext hD_apply⟩, fun ⟨N, η⟩ ⟨_, hDN⟩ ↦ Prod.ext ?_ ?_⟩
  · ext i j
    have hv := congrArg (fun f : LieDerivation ℝ (SemidirectLieAlg3D θ) (SemidirectLieAlg3D θ) ↦
      (f (semidirectInl θ (Pi.single j 1))).left i) hDN
    have hD_col : (D (semidirectInl θ (Pi.single j 1))).left i = M i j := by
      simpa [L, Matrix.mulVec_single] using congrFun (hM_mul (Pi.single j 1)).symm i
    have hv' : (D (semidirectInl θ (Pi.single j 1))).left i = N i j := by
      simpa [mkSemidirectLieDerivation, Matrix.mulVec_single] using hv
    exact hv'.symm.trans hD_col
  · ext i
    have hv := congrArg (fun f : LieDerivation ℝ (SemidirectLieAlg3D θ) (SemidirectLieAlg3D θ) ↦
      (f (semidirectInr θ 1)).left i) hDN
    simpa [mkSemidirectLieDerivation, ξ] using hv.symm

end SemidirectLieAlg

end
end Papers.arxiv_2503_19899
