module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Dione, "Stabilization of the
   Gradient Method for Solving Linear Algebraic Systems -- A Method Related to the Normal
   Equation", arXiv:2506.00702 (v1), https://arxiv.org/abs/2506.00702. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_00702/README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# Stabilization of the Gradient Method

This module formalizes Section 1 and Section 2.1 of Ibrahima Dione,
*Stabilization of the Gradient Method for Solving Linear Algebraic Systems — A Method Related to
the Normal Equation* (`arXiv:2506.00702v1`), under standard Lean axioms on canonical
finite-dimensional Euclidean carriers (`EuclideanSpace ℝ (Fin n)` and `Matrix (Fin n) (Fin n) ℝ`).

## Main declarations

- **Linear system & exact solution**:
  `Papers.arxiv_2506_00702.exactSol`, `Papers.arxiv_2506_00702.toEuclideanLin_exactSol`,
  `Papers.arxiv_2506_00702.toEuclideanLin_eq_iff_eq_exactSol`,
  `Papers.arxiv_2506_00702.existsUnique_toEuclideanLin_eq`,
  `Papers.arxiv_2506_00702.linearResidual_exactSol`.
- **Standard gradient method, matrix splitting & symmetric quadratic functional**:
  `Papers.arxiv_2506_00702.gradientStep`, `Papers.arxiv_2506_00702.gradientIter`,
  `Papers.arxiv_2506_00702.gradientStep_exactSol`, `Papers.arxiv_2506_00702.gradM`,
  `Papers.arxiv_2506_00702.gradN`, `Papers.arxiv_2506_00702.isMatrixSplitting_grad`,
  `Papers.arxiv_2506_00702.toEuclideanLin_gradM_gradientStep`,
  `Papers.arxiv_2506_00702.splittingIterMatrix_grad`,
  `Papers.arxiv_2506_00702.quadEnergy`, `Papers.arxiv_2506_00702.hasGradientAt_quadEnergy`,
  `Papers.arxiv_2506_00702.gradient_quadEnergy`.
- **Variational formulation & stabilized gradient method**:
  `Papers.arxiv_2506_00702.stepFunctional`,
  `Papers.arxiv_2506_00702.stepFunctional_sub_gradientStep`,
  `Papers.arxiv_2506_00702.hasGradientAt_stepFunctional`,
  `Papers.arxiv_2506_00702.isMinOn_stepFunctional_univ_iff`,
  `Papers.arxiv_2506_00702.constraintSet`, `Papers.arxiv_2506_00702.regStepFunctional`,
  `Papers.arxiv_2506_00702.stabPrecond`, `Papers.arxiv_2506_00702.stabRem`,
  `Papers.arxiv_2506_00702.stabRhs`, `Papers.arxiv_2506_00702.isSymm_stabPrecond`,
  `Papers.arxiv_2506_00702.posDef_stabPrecond`, `Papers.arxiv_2506_00702.isUnit_stabPrecond`,
  `Papers.arxiv_2506_00702.stabGradStep`, `Papers.arxiv_2506_00702.stabGradIter`,
  `Papers.arxiv_2506_00702.hasGradientAt_regStepFunctional`,
  `Papers.arxiv_2506_00702.regStepFunctional_sub_stabGradStep`,
  `Papers.arxiv_2506_00702.isMinOn_regStepFunctional_univ_iff`,
  `Papers.arxiv_2506_00702.gradient_regStepFunctional_eq_zero_iff`,
  `Papers.arxiv_2506_00702.norm_linearResidual_stabGradStep_anti`,
  `Papers.arxiv_2506_00702.norm_linearResidual_stabGradStep_strictAnti_of_ne`.

## Source correspondence

Corresponds to `Main_File.tex` (`arXiv:2506.00702v1`),
lines 86–168:
- Section 1, `\eqref{Eq1}` (lines 88–91): `exactSol`, `toEuclideanLin_exactSol`,
  `toEuclideanLin_eq_iff_eq_exactSol`, `existsUnique_toEuclideanLin_eq`,
  `linearResidual_exactSol`.
- Section 1, `\eqref{Eq2}`, `\eqref{LIM1}`, quadratic energy $J$ (lines 95–107):
  `gradientStep`, `gradientIter`, `gradM`, `gradN`, `isMatrixSplitting_grad`,
  `toEuclideanLin_gradM_gradientStep`, `splittingIterMatrix_grad`, `quadEnergy`,
  `hasGradientAt_quadEnergy`, `gradient_quadEnergy`.
- Section 2.1, `\eqref{Eq4}`–`\eqref{EqP1Gen}` and Remark 1 (lines 129–168):
  `stepFunctional`, `stepFunctional_sub_gradientStep`, `hasGradientAt_stepFunctional`,
  `isMinOn_stepFunctional_univ_iff`, `constraintSet`, `constraintSet_eq_singleton`,
  `isMinOn_stepFunctional_constraintSet_iff`, `regStepFunctional`, `stabPrecond`, `stabRem`,
  `stabRhs`, `isSymm_stabPrecond`, `posDef_stabPrecond`, `isUnit_stabPrecond`,
  `isUnit_det_stabPrecond`, `stabPrecond_sub_stabRem`, `stabRhs_eq_toEuclideanLin`,
  `stabGradStep`, `stabGradIter`, `toEuclideanLin_stabPrecond_eq_iff`,
  `hasGradientAt_regStepFunctional`, `regStepFunctional_sub_stabGradStep`,
  `isMinOn_regStepFunctional_univ_iff`, `gradient_regStepFunctional_eq_zero_iff`,
  `norm_linearResidual_stabGradStep_anti`, `norm_linearResidual_stabGradStep_strictAnti_of_ne`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2506_00702

/-! ### 1. Linear System and Exact Solution (`\eqref{Eq1}`) -/

/-- Exact solution vector $x^\star = A^{-1} b$ of the square linear system $A x = b$ on
$\mathbb{R}^n$. -/
noncomputable def exactSol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  A⁻¹.toEuclideanLin b

/-- Definitional expansion of `exactSol`. -/
theorem exactSol_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    exactSol A b = A⁻¹.toEuclideanLin b := by rfl

/-- Underlying coordinate vector of `exactSol`. -/
@[simp, grind =]
theorem ofLp_exactSol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    (exactSol A b).ofLp = A⁻¹ *ᵥ b.ofLp := by rfl

/-- For a zero right-hand side, `exactSol A 0 = 0`. -/
@[simp, grind =]
theorem exactSol_zero_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : exactSol A 0 = 0 := by
  simp [exactSol_def]

/-- For the identity matrix, `exactSol 1 b = b`. -/
@[simp, grind =]
theorem exactSol_one {n : ℕ} (b : EuclideanSpace ℝ (Fin n)) : exactSol 1 b = b := by
  apply WithLp.ofLp_injective 2; simp [ofLp_exactSol]

/-- When `A` is nonsingular, `exactSol A b` solves `A.toEuclideanLin x = b`. -/
@[simp, grind =]
theorem toEuclideanLin_exactSol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ (Fin n)) : A.toEuclideanLin (exactSol A b) = b := by
  apply WithLp.ofLp_injective 2
  change A *ᵥ (A⁻¹ *ᵥ b.ofLp) = b.ofLp
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA),
    Matrix.one_mulVec]

/-- When `A` is nonsingular, `exactSol A` is left-inverse to `A.toEuclideanLin`. -/
@[simp, grind =]
theorem exactSol_toEuclideanLin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (x : EuclideanSpace ℝ (Fin n)) : exactSol A (A.toEuclideanLin x) = x := by
  apply WithLp.ofLp_injective 2
  change A⁻¹ *ᵥ (A *ᵥ x.ofLp) = x.ofLp
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA),
    Matrix.one_mulVec]

/-- Characterization of solutions to $A x = b$ for nonsingular $A$: $A x = b \iff x = A^{-1} b$. -/
theorem toEuclideanLin_eq_iff_eq_exactSol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {x b : EuclideanSpace ℝ (Fin n)} : A.toEuclideanLin x = b ↔ x = exactSol A b :=
  ⟨fun hx ↦ by rw [← hx, exactSol_toEuclideanLin hA],
   fun hx ↦ by rw [hx, toEuclideanLin_exactSol hA]⟩

/-- Unique solvability of the linear system $A x = b$ for nonsingular $A$. -/
theorem existsUnique_toEuclideanLin_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ (Fin n)) : ∃! x : EuclideanSpace ℝ (Fin n), A.toEuclideanLin x = b :=
  ⟨exactSol A b, toEuclideanLin_exactSol hA b,
   fun _ hx ↦ (toEuclideanLin_eq_iff_eq_exactSol hA).mp hx⟩

/-- When `A` is nonsingular, `A.linearResidual b` vanishes at `exactSol A b`. -/
@[simp, grind =]
theorem linearResidual_exactSol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ (Fin n)) : A.linearResidual b (exactSol A b) = 0 := by
  rw [Matrix.linearResidual_eq_zero_iff, toEuclideanLin_exactSol hA]

/-- Expresses the linear residual `b - A x` as `A (x^\star - x)` when `A` is nonsingular. -/
theorem linearResidual_eq_toEuclideanLin_exactSol_sub {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (b x : EuclideanSpace ℝ (Fin n)) :
    A.linearResidual b x = A.toEuclideanLin (exactSol A b - x) :=
  A.linearResidual_sub_of_toEuclideanLin_eq (toEuclideanLin_exactSol hA b) x

/-! ### 2. Standard Gradient Method, Matrix Splitting, and Quadratic Energy
(`\eqref{Eq2}`, `\eqref{LIM1}`) -/

/-- Single step $x \mapsto x - \alpha (A x - b)$ of the standard gradient method for $A x = b$. -/
noncomputable def gradientStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x - α • (A.toEuclideanLin x - b)

/-- Definitional expansion of `gradientStep`. -/
theorem gradientStep_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradientStep A b α x = x - α • (A.toEuclideanLin x - b) := by rfl

/-- At zero stepsize $\alpha = 0$, `gradientStep` leaves the iterate unchanged. -/
@[simp, grind =]
theorem gradientStep_zero_stepsize {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) : gradientStep A b 0 x = x := by simp [gradientStep_def]

/-- Evaluating `gradientStep` at the zero vector yields $\alpha b$. -/
@[simp, grind =]
theorem gradientStep_zero_vec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) : gradientStep A b α 0 = α • b := by
  simp [gradientStep_def]

/-- Variable-stepsize standard gradient iteration $x^{[k+1]} = x^{[k]} - \alpha_k (A x^{[k]} - b)$
starting from $x^{[0]} = x_0$. -/
noncomputable def gradientIter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => gradientStep A b (α k) (gradientIter A b α x₀ k)

/-- Initial iterate `gradientIter A b α x₀ 0 = x₀`. -/
@[simp, grind =]
theorem gradientIter_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : gradientIter A b α x₀ 0 = x₀ := by rfl

/-- One-step recurrence for `gradientIter`. -/
@[simp, grind =]
theorem gradientIter_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    gradientIter A b α x₀ (k + 1) = gradientStep A b (α k) (gradientIter A b α x₀ k) := by rfl

/-- Fixed-point consistency of `gradientStep` at any solution $x^\star$ of $A x^\star = b$. -/
theorem gradientStep_exactSol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x_star : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x_star = b) (α : ℝ) :
    gradientStep A b α x_star = x_star := by
  rw [gradientStep_def, hx, sub_self, smul_zero, sub_zero]

/-- Fixed-point consistency of `gradientStep` at `exactSol A b` when `A` is nonsingular. -/
@[simp, grind =]
theorem gradientStep_apply_exactSol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) : gradientStep A b α (exactSol A b) = exactSol A b :=
  gradientStep_exactSol (toEuclideanLin_exactSol hA b) α

/-- Affine operator representation $x - \alpha (A x - b) = (I - \alpha A) x + \alpha b$. -/
theorem gradientStep_eq_one_sub_smul_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradientStep A b α x = (1 - α • A).toEuclideanLin x + α • b := by
  apply WithLp.ofLp_injective 2
  ext i
  simp only [gradientStep_def, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
    Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Coordinatewise bridge between `gradientStep` on `EuclideanSpace` and `Matrix.richardsonStep`. -/
@[simp, grind =]
theorem ofLp_gradientStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (gradientStep A b α x).ofLp = A.richardsonStep α b.ofLp x.ofLp := by
  ext i
  simp only [gradientStep_def, Matrix.richardsonStep_def, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Matrix.toLpLin_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Preconditioner matrix $M_\alpha = \alpha^{-1} I$ in the standard gradient splitting. -/
noncomputable def gradM (n : ℕ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional expansion of `gradM`. -/
theorem gradM_def (n : ℕ) (α : ℝ) :
    gradM n α = α⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Remainder matrix $N_\alpha = \alpha^{-1} I - A$ in the splitting $A = M_\alpha - N_\alpha$
of the standard gradient method. -/
noncomputable def gradN {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  α⁻¹ • 1 - A

/-- Definitional expansion of `gradN`. -/
theorem gradN_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    gradN A α = α⁻¹ • 1 - A := by rfl

/-- For $\alpha \neq 0$, `(gradM n α, gradN A α)` is a nonsingular matrix splitting of `A`. -/
theorem isMatrixSplitting_grad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {α : ℝ} (hα : α ≠ 0) :
    A.IsMatrixSplitting (gradM n α) (gradN A α) :=
  A.isMatrixSplitting_richardson hα

/-- Splitting form $M_\alpha x^{[k+1]} = N_\alpha x^{[k]} + b$ of the standard gradient step for
$\alpha \neq 0$. -/
theorem toEuclideanLin_gradM_gradientStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    (gradM n α).toEuclideanLin (gradientStep A b α x) = (gradN A α).toEuclideanLin x + b := by
  apply WithLp.ofLp_injective 2
  ext i
  simp only [gradM_def, gradN_def, gradientStep_def, WithLp.ofLp_add, WithLp.ofLp_sub,
    WithLp.ofLp_smul, Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  calc
    α⁻¹ * (x.ofLp i - α * ((A *ᵥ x.ofLp) i - b.ofLp i))
        = α⁻¹ * x.ofLp i - (α⁻¹ * α) * ((A *ᵥ x.ofLp) i - b.ofLp i) := by ring
    _ = α⁻¹ * x.ofLp i - (A *ᵥ x.ofLp) i + b.ofLp i := by rw [inv_mul_cancel₀ hα]; ring

/-- For $\alpha \neq 0$, the stationary iteration matrix $M_\alpha^{-1} N_\alpha$ equals
$I - \alpha A$. -/
theorem splittingIterMatrix_grad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {α : ℝ} (hα : α ≠ 0) :
    Matrix.splittingIterMatrix (gradM n α) (gradN A α) = 1 - α • A :=
  A.splittingIterMatrix_richardson hα

/-- Symmetric quadratic energy functional
$J(x) = \frac{1}{2}\langle A x, x\rangle - \langle b, x\rangle$ underlying steepest descent when
$A$ is symmetric. -/
noncomputable def quadEnergy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪A.toEuclideanLin x, x⟫_ℝ - ⟪b, x⟫_ℝ

/-- Definitional expansion of `quadEnergy`. -/
theorem quadEnergy_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    quadEnergy A b x = (1 / 2 : ℝ) * ⟪A.toEuclideanLin x, x⟫_ℝ - ⟪b, x⟫_ℝ := by rfl

/-- At the origin, `quadEnergy A b 0 = 0`. -/
@[simp, grind =]
theorem quadEnergy_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    quadEnergy A b 0 = 0 := by simp [quadEnergy_def]

private lemma inner_toEuclideanLin_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪A.toEuclideanLin u, v⟫_ℝ = ⟪u, Aᵀ.toEuclideanLin v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma toEuclideanLin_mul_apply {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2
  change (M * N) *ᵥ v.ofLp = M *ᵥ (N *ᵥ v.ofLp)
  rw [Matrix.mulVec_mulVec]

private lemma norm_toEuclideanLin_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  have h := A.l2_opNorm_mulVec v
  have heq : (EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ v.ofLp) = A.toEuclideanLin v := rfl
  rwa [heq] at h

private lemma isLittleO_nhds_zero_of_norm_le_mul_sq {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ h, ‖g h‖ ≤ C * ‖h‖ ^ 2) :
    g =o[nhds 0] fun h ↦ h := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · exact Filter.Eventually.of_forall fun h ↦
      (hg h).trans (by rw [zero_mul]; exact mul_nonneg hc.le (norm_nonneg h))
  · filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) (div_pos hc hCpos)]
      with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hlt := mul_lt_mul_of_pos_left hh hCpos
    rw [mul_div_cancel₀ c hCpos.ne'] at hlt
    calc
      ‖g h‖ ≤ C * ‖h‖ ^ 2 := hg h
      _ = (C * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hlt.le (norm_nonneg h)

/-- When $A$ is symmetric, $J(x) = \frac{1}{2}\langle A x, x\rangle - \langle b, x\rangle$ has
gradient $A x - b$ at every $x \in \mathbb{R}^n$. -/
theorem hasGradientAt_quadEnergy {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (b x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadEnergy A b) (A.toEuclideanLin x - b) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hquad : (fun h ↦ quadEnergy A b (x + h) - quadEnergy A b x -
      ⟪A.toEuclideanLin x - b, h⟫_ℝ) =
      fun h ↦ (1 / 2 : ℝ) * ⟪A.toEuclideanLin h, h⟫_ℝ := by
    funext h
    have hsym : ⟪A.toEuclideanLin h, x⟫_ℝ = ⟪A.toEuclideanLin x, h⟫_ℝ := by
      rw [inner_toEuclideanLin_left, hA.eq, real_inner_comm]
    simp only [quadEnergy_def, map_add, inner_add_left, inner_add_right, inner_sub_left, hsym]
    ring
  rw [hquad]
  refine isLittleO_nhds_zero_of_norm_le_mul_sq (C := (1 / 2 : ℝ) * ‖A‖) (by positivity) fun h ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← Real.norm_eq_abs]
  calc
    (1 / 2 : ℝ) * ‖⟪A.toEuclideanLin h, h⟫_ℝ‖
        ≤ (1 / 2 : ℝ) * (‖A.toEuclideanLin h‖ * ‖h‖) := by gcongr; exact norm_inner_le_norm _ _
    _ ≤ (1 / 2 : ℝ) * ((‖A‖ * ‖h‖) * ‖h‖) := by gcongr; exact norm_toEuclideanLin_le A h
    _ = ((1 / 2 : ℝ) * ‖A‖) * ‖h‖ ^ 2 := by ring

/-- When $A$ is symmetric, $\nabla J(x) = A x - b$. -/
@[simp, grind =]
theorem gradient_quadEnergy {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (b x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadEnergy A b) x = A.toEuclideanLin x - b :=
  (hasGradientAt_quadEnergy hA b x).gradient

/-! ### 3. Variational Formulation and Stabilized Gradient Method
(`\eqref{Eq4}`–`\eqref{EqP1Gen}`, Remark 1) -/

/-- Proximal linearized step functional
$\mathcal{F}(x) = \frac{1}{2}\|x - x^{[k]}\|^2 + \alpha \langle A x^{[k]} - b, x - x^{[k]}\rangle$
whose unconstrained minimizer produces `gradientStep`. -/
noncomputable def stepFunctional {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) (xk x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖x - xk‖ ^ 2 + α * ⟪A.toEuclideanLin xk - b, x - xk⟫_ℝ

/-- Definitional expansion of `stepFunctional`. -/
theorem stepFunctional_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (α : ℝ) (xk x : EuclideanSpace ℝ (Fin n)) :
    stepFunctional A b α xk x =
      (1 / 2 : ℝ) * ‖x - xk‖ ^ 2 + α * ⟪A.toEuclideanLin xk - b, x - xk⟫_ℝ := by rfl

/-- Evaluating `stepFunctional` at $x = x^{[k]}$ gives $0$. -/
@[simp, grind =]
theorem stepFunctional_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (α : ℝ) (xk : EuclideanSpace ℝ (Fin n)) : stepFunctional A b α xk xk = 0 := by
  simp [stepFunctional_def]

private lemma stepFunctional_taylor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) (xk x h : EuclideanSpace ℝ (Fin n)) :
    stepFunctional A b α xk (x + h) - stepFunctional A b α xk x -
      ⟪(x - xk) + α • (A.toEuclideanLin xk - b), h⟫_ℝ = (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
  have hsub : x + h - xk = (x - xk) + h := by abel
  simp only [stepFunctional_def, hsub, norm_add_sq_real, inner_add_left, inner_add_right,
    inner_smul_left, RCLike.conj_to_real]
  ring

/-- Exact square-completion identity relating `stepFunctional` at `x` to its value at
`gradientStep A b α xk`. -/
theorem stepFunctional_sub_gradientStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) (xk x : EuclideanSpace ℝ (Fin n)) :
    stepFunctional A b α xk x - stepFunctional A b α xk (gradientStep A b α xk) =
      (1 / 2 : ℝ) * ‖x - gradientStep A b α xk‖ ^ 2 := by
  set y := gradientStep A b α xk
  have hy : (y - xk) + α • (A.toEuclideanLin xk - b) = 0 := by simp [y, gradientStep_def]
  have ht := stepFunctional_taylor A b α xk y (x - y)
  rwa [add_sub_cancel, hy, inner_zero_left, sub_zero] at ht

/-- Gradient of the proximal linearized step functional $\mathcal{F}$ at $x$. -/
theorem hasGradientAt_stepFunctional {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) (xk x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (stepFunctional A b α xk) ((x - xk) + α • (A.toEuclideanLin xk - b)) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  simp_rw [stepFunctional_taylor]
  refine isLittleO_nhds_zero_of_norm_le_mul_sq (C := 1 / 2) (by norm_num) fun h ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- Closed-form `gradient` of `stepFunctional`. -/
@[simp, grind =]
theorem gradient_stepFunctional {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) (xk x : EuclideanSpace ℝ (Fin n)) :
    gradient (stepFunctional A b α xk) x = (x - xk) + α • (A.toEuclideanLin xk - b) :=
  (hasGradientAt_stepFunctional A b α xk x).gradient

/-- Unique unconstrained global minimization of `stepFunctional` over $\mathbb{R}^n$. -/
theorem isMinOn_stepFunctional_univ_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) (xk y : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (stepFunctional A b α xk) Set.univ y ↔ y = gradientStep A b α xk := by
  rw [isMinOn_iff]
  constructor
  · intro hmin
    have hle := hmin (gradientStep A b α xk) trivial
    have hsq := stepFunctional_sub_gradientStep A b α xk y
    have hzero : ‖y - gradientStep A b α xk‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  · rintro rfl x _
    have hsq := stepFunctional_sub_gradientStep A b α xk x
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖x - gradientStep A b α xk‖ ^ 2 := by positivity
    linarith

/-- Affine solution constraint set $\mathbf{K} = \{x \in \mathbb{R}^n \mid A x = b\}$. -/
def constraintSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | A.toEuclideanLin x = b}

/-- Definitional expansion of `constraintSet`. -/
theorem constraintSet_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    constraintSet A b = {x | A.toEuclideanLin x = b} := by rfl

/-- Membership characterization for `constraintSet`. -/
@[simp, grind =]
theorem mem_constraintSet_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x : EuclideanSpace ℝ (Fin n)} : x ∈ constraintSet A b ↔ A.toEuclideanLin x = b :=
  Iff.rfl

/-- When $A$ is nonsingular, $\mathbf{K}$ collapses to `{exactSol A b}`. -/
theorem constraintSet_eq_singleton {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ (Fin n)) : constraintSet A b = {exactSol A b} := by
  ext x; simp [toEuclideanLin_eq_iff_eq_exactSol hA]

/-- When $A$ is nonsingular, minimizing $\mathcal{F}$ over $\mathbf{K}$ uniquely selects
`exactSol A b`. -/
theorem isMinOn_stepFunctional_constraintSet_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) (xk y : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (stepFunctional A b α xk) (constraintSet A b) y ∧ y ∈ constraintSet A b ↔
      y = exactSol A b := by
  rw [constraintSet_eq_singleton hA, isMinOn_iff]
  exact ⟨fun h ↦ Set.mem_singleton_iff.mp h.2,
    fun hy ↦ ⟨fun x hx ↦ by rw [hy, Set.mem_singleton_iff.mp hx], Set.mem_singleton_iff.mpr hy⟩⟩

/-- Residual-regularized step functional
$\mathcal{F}_\gamma(x) = \mathcal{F}(x) + \frac{\gamma}{2}\|A x - b\|^2$. -/
noncomputable def regStepFunctional {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α γ : ℝ) (xk x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  stepFunctional A b α xk x + (γ / 2) * ‖A.toEuclideanLin x - b‖ ^ 2

/-- Definitional expansion of `regStepFunctional`. -/
theorem regStepFunctional_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α γ : ℝ) (xk x : EuclideanSpace ℝ (Fin n)) :
    regStepFunctional A b α γ xk x =
      stepFunctional A b α xk x + (γ / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 := by rfl

/-- At $\gamma = 0$, `regStepFunctional` reduces to `stepFunctional`. -/
@[simp, grind =]
theorem regStepFunctional_zero_gamma {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) (xk x : EuclideanSpace ℝ (Fin n)) :
    regStepFunctional A b α 0 xk x = stepFunctional A b α xk x := by simp [regStepFunctional_def]

/-- Stabilization preconditioner matrix $M_\gamma = I + \gamma A^T A$. -/
def stabPrecond {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + γ • (Aᵀ * A)

/-- Definitional expansion of `stabPrecond`. -/
theorem stabPrecond_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    stabPrecond A γ = 1 + γ • (Aᵀ * A) := by rfl

/-- At $\gamma = 0$, `stabPrecond A 0 = 1`. -/
@[simp, grind =]
theorem stabPrecond_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : stabPrecond A 0 = 1 := by
  simp [stabPrecond_def]

/-- Remainder matrix $N_k = I - \alpha A$ of the stabilized gradient scheme. -/
def stabRem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - α • A

/-- Definitional expansion of `stabRem`. -/
theorem stabRem_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    stabRem A α = 1 - α • A := by rfl

/-- At $\alpha = 0$, `stabRem A 0 = 1`. -/
@[simp, grind =]
theorem stabRem_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : stabRem A 0 = 1 := by
  simp [stabRem_def]

/-- Right-hand side vector $c_{(\gamma, k)} = \alpha b + \gamma A^T b$ of the stabilized scheme. -/
noncomputable def stabRhs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α γ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  α • b + γ • (Matrix.transpose A).toEuclideanLin b

/-- Definitional expansion of `stabRhs`. -/
theorem stabRhs_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (α γ : ℝ) : stabRhs A b α γ = α • b + γ • Aᵀ.toEuclideanLin b := by rfl

/-- For a zero right-hand side, `stabRhs A 0 α γ = 0`. -/
@[simp, grind =]
theorem stabRhs_zero_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α γ : ℝ) :
    stabRhs A 0 α γ = 0 := by simp [stabRhs_def]

/-- At $\gamma = 0$, `stabRhs A b α 0 = α • b`. -/
@[simp, grind =]
theorem stabRhs_zero_gamma {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) : stabRhs A b α 0 = α • b := by simp [stabRhs_def]

/-- For every matrix $A$ and every $\gamma \in \mathbb{R}$, $M_\gamma = I + \gamma A^T A$ is
symmetric. -/
theorem isSymm_stabPrecond {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    (stabPrecond A γ).IsSymm := by
  rw [Matrix.IsSymm, stabPrecond_def, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- For every matrix $A$ and every $\gamma > 0$ (without symmetry or nonsingularity of $A$),
$M_\gamma = I + \gamma A^T A$ is symmetric positive definite. -/
theorem posDef_stabPrecond {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (stabPrecond A γ).PosDef := by
  rw [stabPrecond_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.one.add_posSemidef
    ((Matrix.posSemidef_conjTranspose_mul_self A).smul hγ.le)

/-- For every matrix $A$ and every $\gamma > 0$, $M_\gamma = I + \gamma A^T A$ is invertible. -/
theorem isUnit_stabPrecond {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    IsUnit (stabPrecond A γ) :=
  (posDef_stabPrecond A hγ).isUnit

/-- For every matrix $A$ and every $\gamma > 0$, $\det(I + \gamma A^T A)$ is a unit in
$\mathbb{R}$. -/
theorem isUnit_det_stabPrecond {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    IsUnit (stabPrecond A γ).det :=
  (stabPrecond A γ).isUnit_iff_isUnit_det.mp (isUnit_stabPrecond A hγ)

/-- Preconditioned splitting difference identity $M_\gamma - N_k = (\alpha I + \gamma A^T) A$. -/
theorem stabPrecond_sub_stabRem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α γ : ℝ) :
    stabPrecond A γ - stabRem A α = (α • 1 + γ • Aᵀ) * A := by
  ext i j
  simp only [stabPrecond_def, stabRem_def, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Preconditioned right-hand side identity $c_{(\gamma, k)} = (\alpha I + \gamma A^T) b$. -/
theorem stabRhs_eq_toEuclideanLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α γ : ℝ) :
    stabRhs A b α γ = (α • 1 + γ • Aᵀ).toEuclideanLin b := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [stabRhs_def]

/-- Single step $x_\gamma^{[k]} \mapsto M_\gamma^{-1} (N_k x_\gamma^{[k]} + c_{(\gamma, k)})$ of
the stabilized gradient method. -/
noncomputable def stabGradStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α γ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (stabPrecond A γ)⁻¹.toEuclideanLin ((stabRem A α).toEuclideanLin xk + stabRhs A b α γ)

/-- Definitional expansion of `stabGradStep`. -/
theorem stabGradStep_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (α γ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    stabGradStep A b α γ xk =
      (stabPrecond A γ)⁻¹.toEuclideanLin ((stabRem A α).toEuclideanLin xk + stabRhs A b α γ) := by
  rfl

/-- Stabilized gradient iteration starting from $x_\gamma^{[0]} = x_0$. -/
noncomputable def stabGradIter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => stabGradStep A b (α k) γ (stabGradIter A b α γ x₀ k)

/-- Initial iterate `stabGradIter A b α γ x₀ 0 = x₀`. -/
@[simp, grind =]
theorem stabGradIter_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    stabGradIter A b α γ x₀ 0 = x₀ := by rfl

/-- One-step recurrence for `stabGradIter`. -/
@[simp, grind =]
theorem stabGradIter_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    stabGradIter A b α γ x₀ (k + 1) = stabGradStep A b (α k) γ (stabGradIter A b α γ x₀ k) := by
  rfl

/-- For $\gamma > 0$, `stabGradStep` satisfies $M_\gamma x_\gamma^{[k+1]} = N_k x_\gamma^{[k]} +
c_{(\gamma, k)}$. -/
@[simp, grind =]
theorem toEuclideanLin_stabPrecond_stabGradStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (xk : EuclideanSpace ℝ (Fin n)) :
    (stabPrecond A γ).toEuclideanLin (stabGradStep A b α γ xk) =
      (stabRem A α).toEuclideanLin xk + stabRhs A b α γ := by
  simpa only [stabGradStep_def, exactSol_def] using
    toEuclideanLin_exactSol (isUnit_stabPrecond A hγ)
      ((stabRem A α).toEuclideanLin xk + stabRhs A b α γ)

/-- Equivalence between $M_\gamma y = N_k x_\gamma^{[k]} + c_{(\gamma, k)}$ and
$y = \mathrm{stabGradStep}(x_\gamma^{[k]})$ for $\gamma > 0$. -/
theorem toEuclideanLin_stabPrecond_eq_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (xk y : EuclideanSpace ℝ (Fin n)) :
    (stabPrecond A γ).toEuclideanLin y = (stabRem A α).toEuclideanLin xk + stabRhs A b α γ ↔
      y = stabGradStep A b α γ xk := by
  simpa only [stabGradStep_def, exactSol_def] using
    toEuclideanLin_eq_iff_eq_exactSol (isUnit_stabPrecond A hγ) (x := y)
      (b := (stabRem A α).toEuclideanLin xk + stabRhs A b α γ)

/-- Fixed-point consistency of `stabGradStep` at any solution $A x^\star = b$ when $\gamma > 0$. -/
theorem stabGradStep_of_toEuclideanLin_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x_star : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x_star = b)
    (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    stabGradStep A b α γ x_star = x_star := by
  symm
  rw [← toEuclideanLin_stabPrecond_eq_iff A b α hγ x_star x_star, stabRhs_eq_toEuclideanLin,
    ← hx, ← toEuclideanLin_mul_apply, ← stabPrecond_sub_stabRem A α γ]
  apply WithLp.ofLp_injective 2
  simp

/-- Fixed-point consistency of `stabGradStep` at `exactSol A b` when $A$ is nonsingular and
$\gamma > 0$. -/
@[simp, grind =]
theorem stabGradStep_exactSol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    stabGradStep A b α γ (exactSol A b) = exactSol A b :=
  stabGradStep_of_toEuclideanLin_eq (toEuclideanLin_exactSol hA b) α hγ

/-- One-step error recurrence $x_\gamma^{[k+1]} - x^\star = M_\gamma^{-1} N_k
(x_\gamma^{[k]} - x^\star)$ for any solution $A x^\star = b$ when $\gamma > 0$. -/
theorem stabGradStep_sub_of_toEuclideanLin_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x_star : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x_star = b)
    (α : ℝ) {γ : ℝ} (hγ : 0 < γ) (xk : EuclideanSpace ℝ (Fin n)) :
    stabGradStep A b α γ xk - x_star =
      ((stabPrecond A γ)⁻¹ * stabRem A α).toEuclideanLin (xk - x_star) := by
  conv_lhs => rw [← stabGradStep_of_toEuclideanLin_eq hx α hγ]
  rw [stabGradStep_def, stabGradStep_def, ← map_sub, add_sub_add_right_eq_sub, ← map_sub,
    toEuclideanLin_mul_apply]

/-- At $\gamma = 0$, `stabGradStep` recovers `gradientStep`. -/
@[simp, grind =]
theorem stabGradStep_zero_gamma {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    stabGradStep A b α 0 xk = gradientStep A b α xk := by
  rw [stabGradStep_def, stabPrecond_zero, inv_one, stabRem_def, stabRhs_zero_gamma,
    gradientStep_eq_one_sub_smul_add]
  apply WithLp.ofLp_injective 2; simp

/-- At $\gamma = 0$, `stabGradIter` recovers `gradientIter`. -/
@[simp, grind =]
theorem stabGradIter_zero_gamma {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    stabGradIter A b α 0 x₀ = gradientIter A b α x₀ := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => rw [stabGradIter_succ, gradientIter_succ, ih, stabGradStep_zero_gamma]

private lemma regStepFunctional_taylor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α γ : ℝ) (xk x h : EuclideanSpace ℝ (Fin n)) :
    regStepFunctional A b α γ xk (x + h) - regStepFunctional A b α γ xk x -
      ⟪(stabPrecond A γ).toEuclideanLin x -
        ((stabRem A α).toEuclideanLin xk + stabRhs A b α γ), h⟫_ℝ =
      (1 / 2 : ℝ) * ‖h‖ ^ 2 + (γ / 2) * ‖A.toEuclideanLin h‖ ^ 2 := by
  have hstep := stepFunctional_taylor A b α xk x h
  have hres_sub : A.toEuclideanLin (x + h) - b = (A.toEuclideanLin x - b) + A.toEuclideanLin h := by
    rw [map_add]; abel
  have hinner_adj : ⟪A.toEuclideanLin x - b, A.toEuclideanLin h⟫_ℝ =
      ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin x - b), h⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_left, real_inner_comm]
  have hres_sq : ‖A.toEuclideanLin (x + h) - b‖ ^ 2 - ‖A.toEuclideanLin x - b‖ ^ 2 =
      2 * ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin x - b), h⟫_ℝ + ‖A.toEuclideanLin h‖ ^ 2 := by
    rw [hres_sub, norm_add_sq_real, hinner_adj]
    ring
  have hgrad_vec : (stabPrecond A γ).toEuclideanLin x -
      ((stabRem A α).toEuclideanLin xk + stabRhs A b α γ) =
      ((x - xk) + α • (A.toEuclideanLin xk - b)) +
        γ • Aᵀ.toEuclideanLin (A.toEuclideanLin x - b) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [stabPrecond_def, stabRem_def, stabRhs_def, WithLp.ofLp_sub, WithLp.ofLp_add,
      WithLp.ofLp_smul, Matrix.toLpLin_apply, Matrix.add_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_sub,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdiff : regStepFunctional A b α γ xk (x + h) - regStepFunctional A b α γ xk x =
      (stepFunctional A b α xk (x + h) - stepFunctional A b α xk x) +
        (γ / 2) * (‖A.toEuclideanLin (x + h) - b‖ ^ 2 - ‖A.toEuclideanLin x - b‖ ^ 2) := by
    simp only [regStepFunctional_def]; ring
  rw [hdiff, hres_sq, hgrad_vec, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  linarith

/-- First-order derivative of $\mathcal{F}_\gamma$: its gradient at $x$ equals
$M_\gamma x - (N_k x^{[k]} + c_{(\gamma, k)})$. -/
theorem hasGradientAt_regStepFunctional {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α γ : ℝ) (xk x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (regStepFunctional A b α γ xk)
      ((stabPrecond A γ).toEuclideanLin x -
        ((stabRem A α).toEuclideanLin xk + stabRhs A b α γ)) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  simp_rw [regStepFunctional_taylor]
  refine isLittleO_nhds_zero_of_norm_le_mul_sq
    (C := 1 / 2 + (|γ| / 2) * ‖A‖ ^ 2) (by positivity) fun h ↦ ?_
  have ht1 : |(1 / 2 : ℝ) * ‖h‖ ^ 2| = (1 / 2 : ℝ) * ‖h‖ ^ 2 := abs_of_nonneg (by positivity)
  have ht2 : |(γ / 2) * ‖A.toEuclideanLin h‖ ^ 2| = (|γ| / 2) * ‖A.toEuclideanLin h‖ ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg ‖A.toEuclideanLin h‖)]
  rw [Real.norm_eq_abs]
  calc
    |(1 / 2 : ℝ) * ‖h‖ ^ 2 + (γ / 2) * ‖A.toEuclideanLin h‖ ^ 2|
        ≤ |(1 / 2 : ℝ) * ‖h‖ ^ 2| + |(γ / 2) * ‖A.toEuclideanLin h‖ ^ 2| := abs_add_le _ _
    _ = (1 / 2 : ℝ) * ‖h‖ ^ 2 + (|γ| / 2) * ‖A.toEuclideanLin h‖ ^ 2 := by rw [ht1, ht2]
    _ ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 + (|γ| / 2) * (‖A‖ * ‖h‖) ^ 2 := by
          gcongr; exact norm_toEuclideanLin_le A h
    _ = (1 / 2 + (|γ| / 2) * ‖A‖ ^ 2) * ‖h‖ ^ 2 := by ring

/-- Closed-form `gradient` of `regStepFunctional`. -/
@[simp, grind =]
theorem gradient_regStepFunctional {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α γ : ℝ) (xk x : EuclideanSpace ℝ (Fin n)) :
    gradient (regStepFunctional A b α γ xk) x =
      (stabPrecond A γ).toEuclideanLin x -
        ((stabRem A α).toEuclideanLin xk + stabRhs A b α γ) :=
  (hasGradientAt_regStepFunctional A b α γ xk x).gradient

/-- Exact quadratic excess identity for $\mathcal{F}_\gamma$ around `stabGradStep A b α γ xk` when
$\gamma > 0$. -/
theorem regStepFunctional_sub_stabGradStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (xk x : EuclideanSpace ℝ (Fin n)) :
    regStepFunctional A b α γ xk x - regStepFunctional A b α γ xk (stabGradStep A b α γ xk) =
      (1 / 2 : ℝ) * ‖x - stabGradStep A b α γ xk‖ ^ 2 +
        (γ / 2) * ‖A.toEuclideanLin (x - stabGradStep A b α γ xk)‖ ^ 2 := by
  set y := stabGradStep A b α γ xk
  have ht := regStepFunctional_taylor A b α γ xk y (x - y)
  rwa [add_sub_cancel, toEuclideanLin_stabPrecond_stabGradStep A b α hγ xk, sub_self,
    inner_zero_left, sub_zero] at ht

/-- For $\gamma > 0$, `stabGradStep A b α γ xk` is the unique global minimizer of
`regStepFunctional A b α γ xk` over $\mathbb{R}^n$. -/
theorem isMinOn_regStepFunctional_univ_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (xk y : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (regStepFunctional A b α γ xk) Set.univ y ↔ y = stabGradStep A b α γ xk := by
  rw [isMinOn_iff]
  constructor
  · intro hmin
    have hle := hmin (stabGradStep A b α γ xk) trivial
    have hex := regStepFunctional_sub_stabGradStep A b α hγ xk y
    have hnonneg_res : 0 ≤ (γ / 2) * ‖A.toEuclideanLin (y - stabGradStep A b α γ xk)‖ ^ 2 := by
      positivity
    have hsq_zero : ‖y - stabGradStep A b α γ xk‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))
  · rintro rfl x _
    have hex := regStepFunctional_sub_stabGradStep A b α hγ xk x
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖x - stabGradStep A b α γ xk‖ ^ 2 +
        (γ / 2) * ‖A.toEuclideanLin (x - stabGradStep A b α γ xk)‖ ^ 2 := by positivity
    linarith

/-- For $\gamma > 0$, $\nabla \mathcal{F}_\gamma(y) = 0$ if and only if
$y = \mathrm{stabGradStep}(x^{[k]})$. -/
theorem gradient_regStepFunctional_eq_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (xk y : EuclideanSpace ℝ (Fin n)) :
    gradient (regStepFunctional A b α γ xk) y = 0 ↔ y = stabGradStep A b α γ xk := by
  rw [gradient_regStepFunctional, sub_eq_zero, toEuclideanLin_stabPrecond_eq_iff A b α hγ xk y]

private lemma norm_toEuclideanLin_sub_eq_norm_linearResidual {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b y : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin y - b‖ = ‖A.linearResidual b y‖ := by
  rw [Matrix.linearResidual_def, norm_sub_rev]

/-- Variational residual monotonicity for the stabilized gradient step: increasing the
stabilization parameter $0 < \gamma_1 \le \gamma_2$ monotonically reduces the Euclidean residual
norm $\|A x_{\gamma}^{[k+1]} - b\|_2$. -/
theorem norm_linearResidual_stabGradStep_anti {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b xk : EuclideanSpace ℝ (Fin n)) (α : ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) :
    ‖A.linearResidual b (stabGradStep A b α γ₂ xk)‖ ≤
      ‖A.linearResidual b (stabGradStep A b α γ₁ xk)‖ := by
  rcases eq_or_lt_of_le hγ with rfl | hlt
  · exact le_rfl
  · set y₁ := stabGradStep A b α γ₁ xk
    set y₂ := stabGradStep A b α γ₂ xk
    have hγ₂ : 0 < γ₂ := hγ₁.trans hlt
    have hmin₁ := isMinOn_iff.mp ((isMinOn_regStepFunctional_univ_iff A b α hγ₁ xk y₁).mpr rfl)
      y₂ trivial
    have hmin₂ := isMinOn_iff.mp ((isMinOn_regStepFunctional_univ_iff A b α hγ₂ xk y₂).mpr rfl)
      y₁ trivial
    simp only [regStepFunctional_def] at hmin₁ hmin₂
    have hfact : (γ₂ - γ₁) * (‖A.toEuclideanLin y₂ - b‖ ^ 2 - ‖A.toEuclideanLin y₁ - b‖ ^ 2) =
        2 * (((γ₁ / 2) * ‖A.toEuclideanLin y₁ - b‖ ^ 2 +
            (γ₂ / 2) * ‖A.toEuclideanLin y₂ - b‖ ^ 2) -
          ((γ₁ / 2) * ‖A.toEuclideanLin y₂ - b‖ ^ 2 +
            (γ₂ / 2) * ‖A.toEuclideanLin y₁ - b‖ ^ 2)) := by ring
    have hsum : (γ₂ - γ₁) * (‖A.toEuclideanLin y₂ - b‖ ^ 2 - ‖A.toEuclideanLin y₁ - b‖ ^ 2) ≤
        0 := by
      linarith
    have hdiff_pos : 0 < γ₂ - γ₁ := sub_pos.mpr hlt
    have hsq_le : ‖A.toEuclideanLin y₂ - b‖ ^ 2 ≤ ‖A.toEuclideanLin y₁ - b‖ ^ 2 := by
      nlinarith
    rw [norm_toEuclideanLin_sub_eq_norm_linearResidual,
      norm_toEuclideanLin_sub_eq_norm_linearResidual] at hsq_le
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le

/-- Strict variational residual monotonicity for the stabilized gradient step: whenever
$0 < \gamma_1 < \gamma_2$ and the two stabilized iterates differ, the Euclidean residual norm
strictly decreases. -/
theorem norm_linearResidual_stabGradStep_strictAnti_of_ne {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b xk : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂)
    (hne : stabGradStep A b α γ₁ xk ≠ stabGradStep A b α γ₂ xk) :
    ‖A.linearResidual b (stabGradStep A b α γ₂ xk)‖ <
      ‖A.linearResidual b (stabGradStep A b α γ₁ xk)‖ := by
  set y₁ := stabGradStep A b α γ₁ xk
  set y₂ := stabGradStep A b α γ₂ xk
  have hγ₂ : 0 < γ₂ := hγ₁.trans hγ
  have hex₁ := regStepFunctional_sub_stabGradStep A b α hγ₁ xk y₂
  have hex₂ := regStepFunctional_sub_stabGradStep A b α hγ₂ xk y₁
  change regStepFunctional A b α γ₁ xk y₂ - regStepFunctional A b α γ₁ xk y₁ =
      (1 / 2 : ℝ) * ‖y₂ - y₁‖ ^ 2 + (γ₁ / 2) * ‖A.toEuclideanLin (y₂ - y₁)‖ ^ 2 at hex₁
  change regStepFunctional A b α γ₂ xk y₁ - regStepFunctional A b α γ₂ xk y₂ =
      (1 / 2 : ℝ) * ‖y₁ - y₂‖ ^ 2 + (γ₂ / 2) * ‖A.toEuclideanLin (y₁ - y₂)‖ ^ 2 at hex₂
  have hnorm_pos : 0 < ‖y₂ - y₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hq₁ : 0 < (1 / 2 : ℝ) * ‖y₂ - y₁‖ ^ 2 + (γ₁ / 2) * ‖A.toEuclideanLin (y₂ - y₁)‖ ^ 2 := by
    positivity
  have hq₂ : 0 < (1 / 2 : ℝ) * ‖y₁ - y₂‖ ^ 2 + (γ₂ / 2) * ‖A.toEuclideanLin (y₁ - y₂)‖ ^ 2 := by
    have hnorm_pos' : 0 < ‖y₁ - y₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    positivity
  have hlt₁ : regStepFunctional A b α γ₁ xk y₁ < regStepFunctional A b α γ₁ xk y₂ := by linarith
  have hlt₂ : regStepFunctional A b α γ₂ xk y₂ < regStepFunctional A b α γ₂ xk y₁ := by linarith
  simp only [regStepFunctional_def] at hlt₁ hlt₂
  have hfact : (γ₂ - γ₁) * (‖A.toEuclideanLin y₂ - b‖ ^ 2 - ‖A.toEuclideanLin y₁ - b‖ ^ 2) =
      2 * (((γ₁ / 2) * ‖A.toEuclideanLin y₁ - b‖ ^ 2 +
          (γ₂ / 2) * ‖A.toEuclideanLin y₂ - b‖ ^ 2) -
        ((γ₁ / 2) * ‖A.toEuclideanLin y₂ - b‖ ^ 2 +
          (γ₂ / 2) * ‖A.toEuclideanLin y₁ - b‖ ^ 2)) := by ring
  have hsum : (γ₂ - γ₁) * (‖A.toEuclideanLin y₂ - b‖ ^ 2 - ‖A.toEuclideanLin y₁ - b‖ ^ 2) <
      0 := by
    linarith
  have hdiff_pos : 0 < γ₂ - γ₁ := sub_pos.mpr hγ
  have hsq_lt : ‖A.toEuclideanLin y₂ - b‖ ^ 2 < ‖A.toEuclideanLin y₁ - b‖ ^ 2 := by
    nlinarith
  rw [norm_toEuclideanLin_sub_eq_norm_linearResidual,
    norm_toEuclideanLin_sub_eq_norm_linearResidual] at hsq_lt
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_lt

end Papers.arxiv_2506_00702
