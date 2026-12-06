module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renjie Ding, Dongling Wang, "Random Greedy
   Fast Block Kaczmarz Method for Solving Large-Scale Nonlinear Systems", arXiv:2508.09596 (v1),
   https://arxiv.org/abs/2508.09596. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2508_09596.Convergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Non-Vacuity Witness and Section 3 Benchmark Systems for RGFBK (`arXiv:2508.09596v1`)

This module formalizes two complementary parts for Renjie Ding and Dongling Wang, *"Random Greedy
Fast Block Kaczmarz Method for Solving Large-Scale Nonlinear Systems"* (`arXiv:2508.09596v1`,
`AML25.tex`):

1. A genuine nonlinear overdetermined $3 \times 2$ benchmark system `nonlinearSystem3x2`
   satisfying all standing assumptions of Assumption 2.1 (`StandingAssumptions`) with explicit
   uniform condition-number bounds on both the full Jacobian and every $2$-row block Jacobian,
   providing non-vacuity instantiations of both headline convergence theorems in
   `Papers.arxiv_2508_09596.Convergence`.
2. The stopping criterion and the two Section 3 nonlinear test problems: the discrete
   Chandrasekhar H-equation (Example 3.1, Eq. (12)) and the Broyden tridiagonal
   function (Example 3.2), together with their basic regularity and initial-residual identities.

All proofs rely only on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_09596.nonlinearSystem3x2`,
  `Papers.arxiv_2508_09596.nonlinearSystem3x2_zero`,
  `Papers.arxiv_2508_09596.nonlinearSystem3x2_not_additive`,
  `Papers.arxiv_2508_09596.standingAssumptions_nonlinearSystem3x2`,
  `Papers.arxiv_2508_09596.matrixCondNum_jacobianMatrix_nonlinearSystem3x2_le`,
  `Papers.arxiv_2508_09596.rank_blockJacobian_nonlinearSystem3x2_of_card_two`:
  genuine nonlinear $3 \times 2$ system satisfying Assumption 2.1 with $\eta = 1/4$,
  $\varepsilon = 1$, $\kappa(F'(x)) \le 4$, and full column rank with $\kappa(F'_I(x)) \le 8$ on
  every $2$-row block $I$.
* `Papers.arxiv_2508_09596.nonvacuity_theorem_2_1_converges_in_expectation`,
  `Papers.arxiv_2508_09596.nonvacuity_theorem_2_1_standingAssumptions`,
  `Papers.arxiv_2508_09596.nonvacuity_theorem_2_1_block_fullRank`:
  non-vacuity instantiations of the end-to-end Theorem 2.1 convergence results at optimal
  relaxation $\gamma = 1 - \eta = 3/4$.
* `Papers.arxiv_2508_09596.stoppingTolerance`,
  `Papers.arxiv_2508_09596.stoppingTolerance_pos`:
  Section 3 stopping threshold $\mathrm{RES} = 10^{-6} + 10^{-8}\|r_0\|_2$.
* `Papers.arxiv_2508_09596.chandrasekharNode`,
  `Papers.arxiv_2508_09596.chandrasekharResidual`,
  `Papers.arxiv_2508_09596.chandrasekharResidual_zero`,
  `Papers.arxiv_2508_09596.norm_chandrasekharResidual_zero_sq`:
  Example 3.1 discrete Chandrasekhar H-equation (`AML25.tex` Lines 293–309).
* `Papers.arxiv_2508_09596.broydenTridiagonal`,
  `Papers.arxiv_2508_09596.broydenTridiagonal_first`,
  `Papers.arxiv_2508_09596.broydenTridiagonal_interior`,
  `Papers.arxiv_2508_09596.broydenTridiagonal_last`,
  `Papers.arxiv_2508_09596.broydenTridiagonal_contDiff`,
  `Papers.arxiv_2508_09596.broydenTridiagonal_neg_ones_interior`:
  Example 3.2 Broyden tridiagonal function (`AML25.tex` Lines 367–379).

## Source correspondence

* `AML25.tex`, Section 2 (Lines 161–263):
  - Non-vacuity witness for Assumption 2.1 and Theorem 2.1 ->
    `nonlinearSystem3x2`, `standingAssumptions_nonlinearSystem3x2`,
    `nonvacuity_theorem_2_1_converges_in_expectation`,
    `nonvacuity_theorem_2_1_standingAssumptions`, `nonvacuity_theorem_2_1_block_fullRank`
* `AML25.tex`, Section 3 (Lines 286–379):
  - Stopping criterion (Lines 286–289) -> `stoppingTolerance`, `stoppingTolerance_pos`
  - Example 3.1, Eq. (12) (Lines 293–309) -> `chandrasekharNode`,
    `chandrasekharResidual`, `chandrasekharResidual_zero`, `norm_chandrasekharResidual_zero_sq`
  - Example 3.2 (Lines 367–379) -> `broydenTridiagonal`, `broydenTridiagonal_first`,
    `broydenTridiagonal_interior`, `broydenTridiagonal_last`, `broydenTridiagonal_contDiff`,
    `broydenTridiagonal_neg_ones_interior`
-/

public section

open scoped InnerProductSpace Matrix BigOperators

namespace Papers.arxiv_2508_09596

/-! ### 1. Non-Vacuity Witness: Genuine Nonlinear Overdetermined System (`m = 3, n = 2`) -/

section NonlinearWitness

/-- Genuine nonlinear overdetermined system $F : \mathbb{R}^2 \to \mathbb{R}^3$ given by
$F(x_0, x_1) = (x_0 + \frac{1}{4}\arctan x_0,\; x_1 + \frac{1}{4}\arctan x_1,\; x_0 + x_1)$. -/
@[nolint defsWithUnderscore]
noncomputable def nonlinearSystem3x2 (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0 + (1 / 4 : ℝ) * Real.arctan (x 0),
    x 1 + (1 / 4 : ℝ) * Real.arctan (x 1), x 0 + x 1]

/-- Definitional expansion of `nonlinearSystem3x2`. -/
theorem nonlinearSystem3x2_def (x : EuclideanSpace ℝ (Fin 2)) :
    nonlinearSystem3x2 x =
      WithLp.toLp 2 ![x 0 + (1 / 4 : ℝ) * Real.arctan (x 0),
        x 1 + (1 / 4 : ℝ) * Real.arctan (x 1), x 0 + x 1] := by rfl

/-- Coordinate evaluation of `nonlinearSystem3x2`. -/
@[simp]
theorem nonlinearSystem3x2_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    nonlinearSystem3x2 x i =
      ![x 0 + (1 / 4 : ℝ) * Real.arctan (x 0),
        x 1 + (1 / 4 : ℝ) * Real.arctan (x 1), x 0 + x 1] i := by rfl

/-- The origin $0 \in \mathbb{R}^2$ is a root of `nonlinearSystem3x2`. -/
theorem nonlinearSystem3x2_zero : nonlinearSystem3x2 0 = 0 := by
  ext i
  fin_cases i <;> simp [nonlinearSystem3x2_apply]

/-- `nonlinearSystem3x2` is genuinely nonlinear (not additive). -/
theorem nonlinearSystem3x2_not_additive :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      nonlinearSystem3x2 (x + y) ≠ nonlinearSystem3x2 x + nonlinearSystem3x2 y := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  refine ⟨x, x, fun h ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  simp only [PiLp.add_apply, nonlinearSystem3x2_apply, Matrix.cons_val_zero, x] at h0
  have hsum : (1 : ℝ) + 1 = 2 := by norm_num
  rw [hsum, Real.arctan_one] at h0
  have hlt : Real.arctan 2 < Real.pi / 2 := Real.arctan_lt_pi_div_two 2
  linarith

private noncomputable def arctanScalar (t : ℝ) : ℝ :=
  t + (1 / 4 : ℝ) * Real.arctan t

private noncomputable def arctanScalarDeriv (t : ℝ) : ℝ :=
  1 + (1 / 4 : ℝ) * (1 / (1 + t ^ 2))

private lemma hasDerivAt_arctanScalar (t : ℝ) :
    HasDerivAt arctanScalar (arctanScalarDeriv t) t :=
  (hasDerivAt_id t).add ((Real.hasDerivAt_arctan t).const_mul (1 / 4 : ℝ))

private lemma one_le_arctanScalarDeriv (t : ℝ) : 1 ≤ arctanScalarDeriv t := by
  unfold arctanScalarDeriv
  have hpos : 0 < 1 / (1 + t ^ 2) := by positivity
  linarith

private lemma arctanScalarDeriv_le_five_fourths (t : ℝ) :
    arctanScalarDeriv t ≤ 5 / 4 := by
  unfold arctanScalarDeriv
  have hle : 1 / (1 + t ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [sq_nonneg t]
  linarith

private lemma contDiff_arctanScalar : ContDiff ℝ 1 arctanScalar := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_arctanScalar t).differentiableAt, ?_⟩
  have hderiv : deriv arctanScalar = arctanScalarDeriv := by
    ext t
    exact (hasDerivAt_arctanScalar t).deriv
  rw [hderiv]
  unfold arctanScalarDeriv
  refine continuous_const.add (continuous_const.mul ?_)
  exact continuous_const.div (continuous_const.add (continuous_pow 2)) (fun t ↦ by positivity)

private lemma arctanScalar_tangential_bound (a b : ℝ) :
    |arctanScalar a - arctanScalar b - arctanScalarDeriv a * (a - b)| ≤
      (1 / 4 : ℝ) * |arctanScalar a - arctanScalar b| := by
  have hbound : ∀ ξ : ℝ,
      arctanScalar a - arctanScalar b = arctanScalarDeriv ξ * (a - b) →
      |arctanScalar a - arctanScalar b - arctanScalarDeriv a * (a - b)| ≤
        (1 / 4 : ℝ) * |arctanScalar a - arctanScalar b| := by
    intro ξ hdiff
    have hgap : |arctanScalarDeriv ξ - arctanScalarDeriv a| ≤
        (1 / 4 : ℝ) * |arctanScalarDeriv ξ| := by
      have hξ1 := one_le_arctanScalarDeriv ξ
      have hξ2 := arctanScalarDeriv_le_five_fourths ξ
      have ha1 := one_le_arctanScalarDeriv a
      have ha2 := arctanScalarDeriv_le_five_fourths a
      rw [abs_of_nonneg (by linarith : 0 ≤ arctanScalarDeriv ξ), abs_le]
      constructor <;> linarith
    have hrew : arctanScalar a - arctanScalar b - arctanScalarDeriv a * (a - b) =
        (arctanScalarDeriv ξ - arctanScalarDeriv a) * (a - b) := by
      rw [hdiff]; ring
    rw [hrew, hdiff, abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hgap (abs_nonneg _)
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope arctanScalar arctanScalarDeriv hab
      contDiff_arctanScalar.continuous.continuousOn (fun t _ ↦ hasDerivAt_arctanScalar t)
    refine hbound ξ ?_
    have hmul : arctanScalarDeriv ξ * (b - a) = arctanScalar b - arctanScalar a :=
      (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hξ
    linarith
  · simp
  · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope arctanScalar arctanScalarDeriv hba
      contDiff_arctanScalar.continuous.continuousOn (fun t _ ↦ hasDerivAt_arctanScalar t)
    exact hbound ξ ((eq_div_iff (sub_ne_zero.mpr hba.ne')).mp hξ).symm

private noncomputable def proj2CLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private noncomputable def embed3CLM (i : Fin 3) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (WithLp.toLp 2 (fun j : Fin 3 ↦ if j = i then (1 : ℝ) else 0))

private lemma nonlinearSystem3x2_eq_sum :
    nonlinearSystem3x2 = fun x ↦
      embed3CLM 0 (arctanScalar (proj2CLM 0 x)) +
      embed3CLM 1 (arctanScalar (proj2CLM 1 x)) +
      embed3CLM 2 (proj2CLM 0 x + proj2CLM 1 x) := by
  ext x i
  fin_cases i <;>
    simp [nonlinearSystem3x2_apply, embed3CLM, proj2CLM, arctanScalar]

private lemma contDiff_nonlinearSystem3x2 : ContDiff ℝ 1 nonlinearSystem3x2 := by
  rw [nonlinearSystem3x2_eq_sum]
  have h0 : ContDiff ℝ 1 (fun x ↦ embed3CLM 0 (arctanScalar (proj2CLM 0 x))) :=
    (embed3CLM 0).contDiff.comp (contDiff_arctanScalar.comp (proj2CLM 0).contDiff)
  have h1 : ContDiff ℝ 1 (fun x ↦ embed3CLM 1 (arctanScalar (proj2CLM 1 x))) :=
    (embed3CLM 1).contDiff.comp (contDiff_arctanScalar.comp (proj2CLM 1).contDiff)
  have h2 : ContDiff ℝ 1 (fun x ↦ embed3CLM 2 (proj2CLM 0 x + proj2CLM 1 x)) :=
    (embed3CLM 2).contDiff.comp ((proj2CLM 0).contDiff.add (proj2CLM 1).contDiff)
  exact (h0.add h1).add h2

private noncomputable def nonlinearSystem3x2FDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (embed3CLM 0).comp
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (arctanScalarDeriv (x 0))).comp (proj2CLM 0)) +
    (embed3CLM 1).comp
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (arctanScalarDeriv (x 1))).comp (proj2CLM 1)) +
    (embed3CLM 2).comp (proj2CLM 0 + proj2CLM 1)

private lemma hasFDerivAt_nonlinearSystem3x2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt nonlinearSystem3x2 (nonlinearSystem3x2FDeriv x) x := by
  rw [nonlinearSystem3x2_eq_sum]
  have h0_in : HasFDerivAt (fun y ↦ arctanScalar (proj2CLM 0 y))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (arctanScalarDeriv (x 0))).comp (proj2CLM 0)) x :=
    (hasDerivAt_arctanScalar (proj2CLM 0 x)).hasFDerivAt.comp x (proj2CLM 0).hasFDerivAt
  have h0 : HasFDerivAt (fun y ↦ embed3CLM 0 (arctanScalar (proj2CLM 0 y)))
      ((embed3CLM 0).comp
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (arctanScalarDeriv (x 0))).comp (proj2CLM 0))) x :=
    (embed3CLM 0).hasFDerivAt.comp x h0_in
  have h1_in : HasFDerivAt (fun y ↦ arctanScalar (proj2CLM 1 y))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (arctanScalarDeriv (x 1))).comp (proj2CLM 1)) x :=
    (hasDerivAt_arctanScalar (proj2CLM 1 x)).hasFDerivAt.comp x (proj2CLM 1).hasFDerivAt
  have h1 : HasFDerivAt (fun y ↦ embed3CLM 1 (arctanScalar (proj2CLM 1 y)))
      ((embed3CLM 1).comp
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (arctanScalarDeriv (x 1))).comp (proj2CLM 1))) x :=
    (embed3CLM 1).hasFDerivAt.comp x h1_in
  have h2 : HasFDerivAt (fun y ↦ embed3CLM 2 (proj2CLM 0 y + proj2CLM 1 y))
      ((embed3CLM 2).comp (proj2CLM 0 + proj2CLM 1)) x :=
    (embed3CLM 2).hasFDerivAt.comp x ((proj2CLM 0).hasFDerivAt.add (proj2CLM 1).hasFDerivAt)
  exact (h0.add h1).add h2

private lemma fderiv_nonlinearSystem3x2_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ nonlinearSystem3x2 x v 0 = arctanScalarDeriv (x 0) * v 0 ∧
    fderiv ℝ nonlinearSystem3x2 x v 1 = arctanScalarDeriv (x 1) * v 1 ∧
    fderiv ℝ nonlinearSystem3x2 x v 2 = v 0 + v 1 := by
  rw [(hasFDerivAt_nonlinearSystem3x2 x).fderiv]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [nonlinearSystem3x2FDeriv, embed3CLM, proj2CLM, mul_comm]

private lemma jacobianMatrix_nonlinearSystem3x2_eq (x : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix nonlinearSystem3x2 x =
      !![arctanScalarDeriv (x 0), 0; 0, arctanScalarDeriv (x 1); 1, 1] := by
  apply Matrix.toEuclideanLin.injective
  rw [jacobianMatrix_toEuclideanLin]
  ext v i
  have hfd := fderiv_nonlinearSystem3x2_apply x v
  change fderiv ℝ nonlinearSystem3x2 x v i =
    ∑ j : Fin 2, (!![arctanScalarDeriv (x 0), 0; 0, arctanScalarDeriv (x 1); 1, 1] :
      Matrix (Fin 3) (Fin 2) ℝ) i j * v j
  fin_cases i
  · simp [Fin.sum_univ_two, hfd.1]
  · simp [Fin.sum_univ_two, hfd.2.1]
  · simp [Fin.sum_univ_two, hfd.2.2]

private lemma rank_and_condNum_of_fin2_bounds {I : Type*} [Fintype I]
    (B : Matrix I (Fin 2) ℝ) {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hlb : ∀ v : EuclideanSpace ℝ (Fin 2), c ^ 2 * ‖v‖ ^ 2 ≤ ‖B.toEuclideanLin v‖ ^ 2)
    (hub : ∀ v : EuclideanSpace ℝ (Fin 2), ‖B.toEuclideanLin v‖ ^ 2 ≤ M ^ 2 * ‖v‖ ^ 2) :
    B.rank = 2 ∧ matrixCondNum B ≤ M / c := by
  have hlb1 : ∀ v : EuclideanSpace ℝ (Fin 2), c * ‖v‖ ≤ ‖B.toEuclideanLin v‖ := by
    intro v
    have hsq := hlb v
    rw [← mul_pow] at hsq
    nlinarith [mul_nonneg hc.le (norm_nonneg v), norm_nonneg (B.toEuclideanLin v)]
  have hub1 : ∀ v : EuclideanSpace ℝ (Fin 2), ‖B.toEuclideanLin v‖ ≤ M * ‖v‖ := by
    intro v
    have hsq := hub v
    rw [← mul_pow] at hsq
    nlinarith [mul_nonneg hM (norm_nonneg v), norm_nonneg (B.toEuclideanLin v)]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨1, by omega⟩
  have hsv1_ge : c ≤ B.singularValue 1 := by
    have hv_norm : ‖B.toEuclideanLin.rightSingularBasis idx‖ = 1 :=
      B.toEuclideanLin.rightSingularBasis.orthonormal.1 idx
    have happly := hlb1 (B.toEuclideanLin.rightSingularBasis idx)
    rw [hv_norm, mul_one, LinearMap.norm_apply_rightSingularBasis] at happly
    simpa [Matrix.singularValue_def, idx] using happly
  have hrank_ge : 2 ≤ B.rank := by
    have hlt : 1 < B.rank := (Matrix.singularValue_pos_iff B 1).mp (lt_of_lt_of_le hc hsv1_ge)
    omega
  have hrank_le : B.rank ≤ 2 := by
    simpa using Matrix.rank_le_card_width B
  have hrank : B.rank = 2 := le_antisymm hrank_le hrank_ge
  have hσmin : c ≤ sigmaMin B := by
    rw [sigmaMin_def, hrank]
    exact hsv1_ge
  have hσmax : sigmaMax B ≤ M := by
    rw [sigmaMax_def]
    exact (Matrix.spectralNorm_le_iff hM).mpr hub1
  exact ⟨hrank, by rw [matrixCondNum_def]; exact div_le_div₀ hM hσmax hc hσmin⟩

private lemma norm_sq_jacobian_nonlinearSystem3x2 (x v : EuclideanSpace ℝ (Fin 2)) :
    ‖(jacobianMatrix nonlinearSystem3x2 x).toEuclideanLin v‖ ^ 2 =
      (arctanScalarDeriv (x 0) * v 0) ^ 2 +
      (arctanScalarDeriv (x 1) * v 1) ^ 2 +
      (v 0 + v 1) ^ 2 := by
  rw [jacobianMatrix_toEuclideanLin, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hfd := fderiv_nonlinearSystem3x2_apply x v
  simp only [ContinuousLinearMap.coe_coe, Real.norm_eq_abs, sq_abs, hfd.1, hfd.2.1, hfd.2.2]

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma arctanScalarDeriv_mul_sq_bounds (t u : ℝ) :
    u ^ 2 ≤ (arctanScalarDeriv t * u) ^ 2 ∧
      (arctanScalarDeriv t * u) ^ 2 ≤ (25 / 16 : ℝ) * u ^ 2 := by
  have h1 := one_le_arctanScalarDeriv t
  have h2 := arctanScalarDeriv_le_five_fourths t
  have hsq1 : 1 ≤ arctanScalarDeriv t ^ 2 := by nlinarith
  have hsq2 : arctanScalarDeriv t ^ 2 ≤ 25 / 16 := by nlinarith
  rw [mul_pow]
  exact ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg u]⟩

private lemma jacobian_nonlinearSystem3x2_bounds (x : EuclideanSpace ℝ (Fin 2)) :
    (jacobianMatrix nonlinearSystem3x2 x).rank = 2 ∧
      matrixCondNum (jacobianMatrix nonlinearSystem3x2 x) ≤ 2 := by
  have h := rank_and_condNum_of_fin2_bounds (jacobianMatrix nonlinearSystem3x2 x)
    (c := 1) (M := 2) (by norm_num) (by norm_num)
    (fun v ↦ by
      rw [norm_sq_jacobian_nonlinearSystem3x2, norm_sq_fin2]
      have ha := (arctanScalarDeriv_mul_sq_bounds (x 0) (v 0)).1
      have hb := (arctanScalarDeriv_mul_sq_bounds (x 1) (v 1)).1
      nlinarith [sq_nonneg (v 0 + v 1)])
    (fun v ↦ by
      rw [norm_sq_jacobian_nonlinearSystem3x2, norm_sq_fin2]
      have ha := (arctanScalarDeriv_mul_sq_bounds (x 0) (v 0)).2
      have hb := (arctanScalarDeriv_mul_sq_bounds (x 1) (v 1)).2
      nlinarith [sq_nonneg (v 0 - v 1)])
  simpa using h

/-- `nonlinearSystem3x2` satisfies all standing assumptions (`StandingAssumptions`) globally on
`Set.univ` with tangential cone constant $\eta = 1/4 < 1/2$ and row-norm lower bound
$\varepsilon = 1$. -/
theorem standingAssumptions_nonlinearSystem3x2 :
    StandingAssumptions nonlinearSystem3x2 Set.univ (fun _ ↦ 1 / 4) (1 / 4) 1 := by
  rw [standingAssumptions_iff, localTangentialCone_iff, rowBoundedFullRankJacobian_iff]
  refine ⟨⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl, by norm_num, by norm_num, ?_⟩,
    isClosed_univ, contDiff_nonlinearSystem3x2, by norm_num, ?_, ?_⟩
  · intro i x₁ x₂
    have hfd := fderiv_nonlinearSystem3x2_apply x₁ (x₁ - x₂)
    fin_cases i
    · change |arctanScalar (x₁ 0) - arctanScalar (x₂ 0) -
          fderiv ℝ nonlinearSystem3x2 x₁ (x₁ - x₂) 0| ≤
        (1 / 4 : ℝ) * |arctanScalar (x₁ 0) - arctanScalar (x₂ 0)|
      rw [hfd.1, PiLp.sub_apply]
      exact arctanScalar_tangential_bound (x₁ 0) (x₂ 0)
    · change |arctanScalar (x₁ 1) - arctanScalar (x₂ 1) -
          fderiv ℝ nonlinearSystem3x2 x₁ (x₁ - x₂) 1| ≤
        (1 / 4 : ℝ) * |arctanScalar (x₁ 1) - arctanScalar (x₂ 1)|
      rw [hfd.2.1, PiLp.sub_apply]
      exact arctanScalar_tangential_bound (x₁ 1) (x₂ 1)
    · change |x₁ 0 + x₁ 1 - (x₂ 0 + x₂ 1) -
          fderiv ℝ nonlinearSystem3x2 x₁ (x₁ - x₂) 2| ≤
        (1 / 4 : ℝ) * |x₁ 0 + x₁ 1 - (x₂ 0 + x₂ 1)|
      rw [hfd.2.2, PiLp.sub_apply, PiLp.sub_apply]
      have h0 : x₁ 0 + x₁ 1 - (x₂ 0 + x₂ 1) - (x₁ 0 - x₂ 0 + (x₁ 1 - x₂ 1)) = 0 := by ring
      rw [h0, abs_zero]
      exact mul_nonneg (by norm_num) (abs_nonneg _)
  · intro x _ i
    have hsq : (1 : ℝ) ^ 2 ≤ ‖jacobianRow nonlinearSystem3x2 x i‖ ^ 2 := by
      rw [jacobianRow_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        jacobianMatrix_nonlinearSystem3x2_eq]
      have ha1 := one_le_arctanScalarDeriv (x 0)
      have hb1 := one_le_arctanScalarDeriv (x 1)
      fin_cases i <;>
        simp [Real.norm_eq_abs, sq_abs] <;>
        nlinarith [le_abs_self (arctanScalarDeriv (x 0)), le_abs_self (arctanScalarDeriv (x 1))]
    nlinarith [norm_nonneg (jacobianRow nonlinearSystem3x2 x i)]
  · intro x _
    exact (jacobian_nonlinearSystem3x2_bounds x).1

/-- Uniform condition-number bound $\kappa(F'(x)) \le 4$ on the full Jacobian of
`nonlinearSystem3x2`. -/
theorem matrixCondNum_jacobianMatrix_nonlinearSystem3x2_le (x : EuclideanSpace ℝ (Fin 2)) :
    matrixCondNum (jacobianMatrix nonlinearSystem3x2 x) ≤ 4 :=
  (jacobian_nonlinearSystem3x2_bounds x).2.trans (by norm_num)

/-- Every $2$-row block Jacobian $F'_I(x)$ ($|I| = 2$) of `nonlinearSystem3x2` has full column
rank $2$ and uniformly bounded condition number $\kappa(F'_I(x)) \le 8$. -/
theorem rank_blockJacobian_nonlinearSystem3x2_of_card_two (x : EuclideanSpace ℝ (Fin 2))
    {I : Finset (Fin 3)} (hI : I.card = 2) :
    (blockJacobian nonlinearSystem3x2 x I).rank = 2 ∧
      matrixCondNum (blockJacobian nonlinearSystem3x2 x I) ≤ 8 := by
  have hcompl_card : Iᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hI]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcompl_card
  have hI_eq : I = Finset.univ.erase k := by
    ext j
    have hmem : j ∈ Iᶜ ↔ j = k := by rw [hk, Finset.mem_singleton]
    simp only [Finset.mem_compl] at hmem
    simp [Finset.mem_erase, ← hmem]
  have hub : ∀ v : EuclideanSpace ℝ (Fin 2),
      ‖(blockJacobian nonlinearSystem3x2 x I).toEuclideanLin v‖ ^ 2 ≤ (2 : ℝ) ^ 2 * ‖v‖ ^ 2 := by
    intro v
    rw [blockJacobian_def, rowSubmatrix_toEuclideanLin_apply]
    refine (norm_subvector_sq_le _ I).trans ?_
    rw [norm_sq_jacobian_nonlinearSystem3x2, norm_sq_fin2]
    have ha := (arctanScalarDeriv_mul_sq_bounds (x 0) (v 0)).2
    have hb := (arctanScalarDeriv_mul_sq_bounds (x 1) (v 1)).2
    nlinarith [sq_nonneg (v 0 - v 1)]
  have hlb : ∀ v : EuclideanSpace ℝ (Fin 2),
      (1 / 2 : ℝ) ^ 2 * ‖v‖ ^ 2 ≤
        ‖(blockJacobian nonlinearSystem3x2 x I).toEuclideanLin v‖ ^ 2 := by
    intro v
    rw [blockJacobian_def, rowSubmatrix_toEuclideanLin_apply, norm_subvector_sq_eq,
      jacobianMatrix_toEuclideanLin, norm_sq_fin2]
    have hfd := fderiv_nonlinearSystem3x2_apply x v
    have ha := (arctanScalarDeriv_mul_sq_bounds (x 0) (v 0)).1
    have hb := (arctanScalarDeriv_mul_sq_bounds (x 1) (v 1)).1
    fin_cases k
    · have hset : I = {1, 2} := by rw [hI_eq]; decide
      rw [hset, Finset.sum_pair (by decide)]
      simp only [ContinuousLinearMap.coe_coe, hfd.2.1, hfd.2.2]
      nlinarith [sq_nonneg (3 * v 0 + 4 * v 1)]
    · have hset : I = {0, 2} := by rw [hI_eq]; decide
      rw [hset, Finset.sum_pair (by decide)]
      simp only [ContinuousLinearMap.coe_coe, hfd.1, hfd.2.2]
      nlinarith [sq_nonneg (3 * v 1 + 4 * v 0)]
    · have hset : I = {0, 1} := by rw [hI_eq]; decide
      rw [hset, Finset.sum_pair (by decide)]
      simp only [ContinuousLinearMap.coe_coe, hfd.1, hfd.2.1]
      nlinarith
  have hres := rank_and_condNum_of_fin2_bounds (blockJacobian nonlinearSystem3x2 x I)
    (c := 1 / 2) (M := 2) (by norm_num) (by norm_num) hlb hub
  exact ⟨hres.1, hres.2.trans (by norm_num)⟩

/-- **Non-vacuity witness for `theorem_2_1_converges_in_expectation`**: instantiating
the `κ_bar`-free Theorem 2.1 convergence theorem on `nonlinearSystem3x2` with $\alpha = 2$,
$\beta = 1$, and optimal relaxation $\gamma = 1 - \eta = 3/4$ yields linear contraction and
convergence in expectation to $x_* = 0$ from any $x_0 \in \mathbb{R}^2$. -/
theorem nonvacuity_theorem_2_1_converges_in_expectation (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      (∀ k, expectedIterErrorSq nonlinearSystem3x2 (3 / 4) 2 1 0 (k + 1) x₀ ≤
        ρ * expectedIterErrorSq nonlinearSystem3x2 (3 / 4) 2 1 0 k x₀) ∧
      (∀ k, expectedIterErrorSq nonlinearSystem3x2 (3 / 4) 2 1 0 k x₀ ≤
        ρ ^ k * ‖x₀ - 0‖ ^ 2) ∧
      Filter.Tendsto
        (fun k ↦ expectedIterErrorSq nonlinearSystem3x2 (3 / 4) 2 1 0 k x₀)
        Filter.atTop (nhds 0) :=
  theorem_2_1_converges_in_expectation
    standingAssumptions_nonlinearSystem3x2 (Set.mem_univ 0)
    nonlinearSystem3x2_zero (x₀ := x₀)
    (by omega) (α := 2) (β := 1) (by omega) (by omega) (by omega)
    (γ := 3 / 4) (by norm_num)

/-- **Non-vacuity witness for `theorem_2_1_converges_in_expectation_of_standingAssumptions`**:
instantiating Theorem 2.1 under Assumption 2.1 alone on `nonlinearSystem3x2` with
$\alpha = 2$, $\beta = 1$, and optimal relaxation $\gamma = 1 - \eta = 3/4$ yields explicit
linear contraction and convergence in expectation to $x_* = 0$ from any $x_0 \in \mathbb{R}^2$. -/
theorem nonvacuity_theorem_2_1_standingAssumptions (x₀ : EuclideanSpace ℝ (Fin 2)) :
    let ρ :=
      1 - ((1 : ℝ) / (3 : ℝ)) *
        ((2 * (3 / 4 : ℝ) * (1 - 1 / 4) - (3 / 4 : ℝ) ^ 2) /
          ((1 + (1 / 4 : ℝ)) ^ 2 * (4 : ℝ) ^ 2))
    ρ ∈ Set.Ico 0 1 ∧
      (∀ k, expectedIterErrorSq nonlinearSystem3x2 (3 / 4) 2 1 0 (k + 1) x₀ ≤
        ρ * expectedIterErrorSq nonlinearSystem3x2 (3 / 4) 2 1 0 k x₀) ∧
      (∀ k, expectedIterErrorSq nonlinearSystem3x2 (3 / 4) 2 1 0 k x₀ ≤
        ρ ^ k * ‖x₀ - 0‖ ^ 2) ∧
      Filter.Tendsto
        (fun k ↦ expectedIterErrorSq nonlinearSystem3x2 (3 / 4) 2 1 0 k x₀)
        Filter.atTop (nhds 0) := by
  have h := theorem_2_1_converges_in_expectation_of_standingAssumptions
    standingAssumptions_nonlinearSystem3x2 (Set.mem_univ 0)
    nonlinearSystem3x2_zero (x₀ := x₀)
    (by omega) (α := 2) (β := 1) (by omega) (by omega) (by omega)
    (γ := 3 / 4) (by norm_num)
    (κ_bar := 4) (by norm_num)
    (fun x _ ↦ matrixCondNum_jacobianMatrix_nonlinearSystem3x2_le x)
  simpa only [Nat.cast_one, Nat.cast_ofNat] using h

/-- **Non-vacuity witness for `theorem_2_1_converges_in_expectation_block_fullRank`**:
instantiating Theorem 2.1 in the full-column-rank block regime on `nonlinearSystem3x2` with
$\alpha = 3$, $\beta = 2$, and optimal relaxation $\gamma = 1 - \eta = 3/4$ yields explicit
linear contraction and convergence in expectation to $x_* = 0$ from any $x_0 \in \mathbb{R}^2$. -/
theorem nonvacuity_theorem_2_1_block_fullRank (x₀ : EuclideanSpace ℝ (Fin 2)) :
    let ρ := convergenceRateFactor (1 / 4) ((8 : ℝ) ^ 2) (3 / 4)
    ρ ∈ Set.Ico 0 1 ∧
      (∀ k, expectedIterErrorSq nonlinearSystem3x2 (3 / 4) 3 2 0 (k + 1) x₀ ≤
        ρ * expectedIterErrorSq nonlinearSystem3x2 (3 / 4) 3 2 0 k x₀) ∧
      (∀ k, expectedIterErrorSq nonlinearSystem3x2 (3 / 4) 3 2 0 k x₀ ≤
        ρ ^ k * ‖x₀ - 0‖ ^ 2) ∧
      Filter.Tendsto
        (fun k ↦ expectedIterErrorSq nonlinearSystem3x2 (3 / 4) 3 2 0 k x₀)
        Filter.atTop (nhds 0) := by
  have hcard : ∀ (x : EuclideanSpace ℝ (Fin 2)),
      ∀ I ∈ greedyRealizations (nonlinearSystem3x2 x) 3 2, I.card = 2 := by
    intro x I hI
    rw [greedyRealizations_def, Finset.mem_image] at hI
    rcases hI with ⟨J, hJ, rfl⟩
    rw [mem_sampleSpace_iff] at hJ
    exact card_greedyBlock (nonlinearSystem3x2 x) (by omega)
  refine theorem_2_1_converges_in_expectation_block_fullRank
    ((standingAssumptions_def _ _ _ _ _).mp standingAssumptions_nonlinearSystem3x2).1
    nonlinearSystem3x2_zero
    (by omega) (by omega) (by norm_num)
    (fun x _ I hI ↦ (rank_blockJacobian_nonlinearSystem3x2_of_card_two x (hcard x I hI)).1)
    (by norm_num)
    (fun x _ ↦ ?_)
  rw [stochasticGreedyCondNum_eq_sup' (jacobianMatrix nonlinearSystem3x2 x)
    (nonlinearSystem3x2 x) (by omega)]
  refine Finset.sup'_le _ _ fun I hI ↦ ?_
  rw [← blockJacobian_def]
  exact (rank_blockJacobian_nonlinearSystem3x2_of_card_two x (hcard x I hI)).2

end NonlinearWitness

/-! ### 2. Section 3 Stopping Criterion (`AML25.tex` Lines 286–289) -/

section StoppingCriterion

/-- The stopping tolerance $\mathrm{RES} = 10^{-6} + 10^{-8}\|r_0\|_2$ adopted in all numerical
experiments (`AML25.tex` Lines 286–289). -/
@[nolint defsWithUnderscore]
noncomputable def stoppingTolerance {m : ℕ} (r₀ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (10 : ℝ) ^ (-6 : ℤ) + (10 : ℝ) ^ (-8 : ℤ) * ‖r₀‖

/-- Definitional expansion of `stoppingTolerance`. -/
theorem stoppingTolerance_def {m : ℕ} (r₀ : EuclideanSpace ℝ (Fin m)) :
    stoppingTolerance r₀ = (10 : ℝ) ^ (-6 : ℤ) + (10 : ℝ) ^ (-8 : ℤ) * ‖r₀‖ := by rfl

/-- The stopping tolerance $\mathrm{RES}$ is strictly positive for any initial residual $r_0$. -/
theorem stoppingTolerance_pos {m : ℕ} (r₀ : EuclideanSpace ℝ (Fin m)) :
    0 < stoppingTolerance r₀ := by
  rw [stoppingTolerance_def]
  have h1 : (0 : ℝ) < (10 : ℝ) ^ (-6 : ℤ) := by positivity
  have h2 : (0 : ℝ) ≤ (10 : ℝ) ^ (-8 : ℤ) * ‖r₀‖ := by positivity
  linarith

end StoppingCriterion

/-! ### 3. Example 3.1: Discrete Chandrasekhar H-Equation (`AML25.tex` Lines 293–309) -/

section Chandrasekhar

/-- Composite midpoint quadrature node $\mu_i = (i + 1/2)/N$ ($0$-indexed `i : Fin N`,
corresponding to 1-indexed $(k - 1/2)/N$ for $k = i + 1$; `AML25.tex` Line 305). -/
@[nolint defsWithUnderscore]
noncomputable def chandrasekharNode (N : ℕ) (i : Fin N) : ℝ :=
  ((i : ℝ) + 1 / 2) / (N : ℝ)

/-- Definitional expansion of `chandrasekharNode`. -/
theorem chandrasekharNode_def (N : ℕ) (i : Fin N) :
    chandrasekharNode N i = ((i : ℝ) + 1 / 2) / (N : ℝ) := by rfl

/-- Every quadrature node $\mu_i$ is strictly positive. -/
theorem chandrasekharNode_pos {N : ℕ} (i : Fin N) : 0 < chandrasekharNode N i := by
  rw [chandrasekharNode_def]
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hnum : (0 : ℝ) < (i : ℝ) + 1 / 2 := by positivity
  exact div_pos hnum hN

/-- Every quadrature node $\mu_i$ lies strictly below $1$. -/
theorem chandrasekharNode_lt_one {N : ℕ} (i : Fin N) : chandrasekharNode N i < 1 := by
  rw [chandrasekharNode_def]
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  rw [div_lt_one hN]
  have hi : ((i : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt i.isLt
  linarith

/-- Residual map $F : \mathbb{R}^N \to \mathbb{R}^N$ of the discrete Chandrasekhar H-equation
(Example 3.1, `AML25.tex` Lines 306–308, Eq. (12)):
$F_i(x) = x_i - (1 - \frac{c}{2N}\sum_{j=1}^N \frac{\mu_i x_j}{\mu_i + \mu_j})^{-1}$. -/
@[nolint defsWithUnderscore]
noncomputable def chandrasekharResidual (N : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦
    x i - (1 - (c / (2 * (N : ℝ))) *
      ∑ j : Fin N, chandrasekharNode N i * x j /
        (chandrasekharNode N i + chandrasekharNode N j))⁻¹)

/-- Definitional expansion of `chandrasekharResidual`. -/
theorem chandrasekharResidual_def (N : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    chandrasekharResidual N c x =
      WithLp.toLp 2 (fun i : Fin N ↦
        x i - (1 - (c / (2 * (N : ℝ))) *
          ∑ j : Fin N, chandrasekharNode N i * x j /
            (chandrasekharNode N i + chandrasekharNode N j))⁻¹) := by rfl

/-- Coordinate evaluation of `chandrasekharResidual`. -/
@[simp]
theorem chandrasekharResidual_apply (N : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    chandrasekharResidual N c x i =
      x i - (1 - (c / (2 * (N : ℝ))) *
        ∑ j : Fin N, chandrasekharNode N i * x j /
          (chandrasekharNode N i + chandrasekharNode N j))⁻¹ := by rfl

/-- At the paper's initial iterate $x_0 = 0$ (`AML25.tex` Line 309), every residual component of
the discrete Chandrasekhar H-equation equals $-1$. -/
theorem chandrasekharResidual_zero (N : ℕ) (c : ℝ) (i : Fin N) :
    chandrasekharResidual N c 0 i = -1 := by
  simp [chandrasekharResidual_apply]

/-- At the initial iterate $x_0 = 0$, the squared Euclidean norm of the Chandrasekhar residual is
$\|F(0)\|_2^2 = N$. -/
theorem norm_chandrasekharResidual_zero_sq (N : ℕ) (c : ℝ) :
    ‖chandrasekharResidual N c 0‖ ^ 2 = (N : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

end Chandrasekhar

/-! ### 4. Example 3.2: Broyden Tridiagonal Function (`AML25.tex` Lines 367–379) -/

section BroydenTridiagonal

/-- The **Broyden tridiagonal function** $F : \mathbb{R}^m \to \mathbb{R}^m$ (Example 3.2,
`AML25.tex` Lines 367–378), written in $0$-indexed coordinates `k : Fin m`. -/
@[nolint defsWithUnderscore]
noncomputable def broydenTridiagonal {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun k : Fin m ↦
    x k * ((1 / 2 : ℝ) * x k - 3) +
      (if h : 0 < k.1 then x ⟨k.1 - 1, by omega⟩ else 0) +
      (if h : k.1 + 1 < m then 2 * x ⟨k.1 + 1, h⟩ else 0) - 1)

/-- Definitional expansion of `broydenTridiagonal`. -/
theorem broydenTridiagonal_def {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    broydenTridiagonal x =
      WithLp.toLp 2 (fun k : Fin m ↦
        x k * ((1 / 2 : ℝ) * x k - 3) +
          (if h : 0 < k.1 then x ⟨k.1 - 1, by omega⟩ else 0) +
          (if h : k.1 + 1 < m then 2 * x ⟨k.1 + 1, h⟩ else 0) - 1) := by rfl

/-- Coordinate evaluation of `broydenTridiagonal`. -/
@[simp]
theorem broydenTridiagonal_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    broydenTridiagonal x k =
      x k * ((1 / 2 : ℝ) * x k - 3) +
        (if h : 0 < k.1 then x ⟨k.1 - 1, by omega⟩ else 0) +
        (if h : k.1 + 1 < m then 2 * x ⟨k.1 + 1, h⟩ else 0) - 1 := by rfl

/-- First coordinate ($k = 1$ in 1-indexed notation) of the Broyden tridiagonal function
(`AML25.tex` Line 372). -/
theorem broydenTridiagonal_first {m : ℕ} (hm : 2 ≤ m) (x : EuclideanSpace ℝ (Fin m)) :
    broydenTridiagonal x ⟨0, by omega⟩ =
      x ⟨0, by omega⟩ * ((1 / 2 : ℝ) * x ⟨0, by omega⟩ - 3) + 2 * x ⟨1, by omega⟩ - 1 := by
  have h1 : (0 : ℕ) + 1 < m := by omega
  simp [broydenTridiagonal_apply, h1]

/-- Interior coordinate ($1 < k < m$ in 1-indexed notation) of the Broyden tridiagonal function
(`AML25.tex` Line 373). -/
theorem broydenTridiagonal_interior {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (k : Fin m)
    (hk0 : 0 < k.1) (hkm : k.1 + 1 < m) :
    broydenTridiagonal x k =
      x k * ((1 / 2 : ℝ) * x k - 3) + x ⟨k.1 - 1, by omega⟩ + 2 * x ⟨k.1 + 1, hkm⟩ - 1 := by
  simp [broydenTridiagonal_apply, hk0, hkm]

/-- Last coordinate ($k = m$ in 1-indexed notation) of the Broyden tridiagonal function
(`AML25.tex` Line 374). -/
theorem broydenTridiagonal_last {m : ℕ} (hm : 2 ≤ m) (x : EuclideanSpace ℝ (Fin m)) :
    broydenTridiagonal x ⟨m - 1, by omega⟩ =
      x ⟨m - 1, by omega⟩ * ((1 / 2 : ℝ) * x ⟨m - 1, by omega⟩ - 3) - 1 +
        x ⟨m - 2, by omega⟩ := by
  have h0 : 0 < m - 1 := by omega
  have hnot : ¬ (m - 1 + 1 < m) := by omega
  have hsub : (⟨m - 1 - 1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ := by
    ext; dsimp; omega
  simp only [broydenTridiagonal_apply, h0, ↓reduceDIte, hnot, add_zero, hsub]
  ring

/-- The Broyden tridiagonal function is continuously differentiable ($C^1$) on $\mathbb{R}^m$. -/
theorem broydenTridiagonal_contDiff (m : ℕ) :
    ContDiff ℝ 1 (broydenTridiagonal (m := m)) := by
  have hcomp : broydenTridiagonal (m := m) =
      (EuclideanSpace.equiv (Fin m) ℝ).symm ∘
        (fun x k ↦
          x k * ((1 / 2 : ℝ) * x k - 3) +
            (if h : 0 < k.1 then x ⟨k.1 - 1, by omega⟩ else 0) +
            (if h : k.1 + 1 < m then 2 * x ⟨k.1 + 1, h⟩ else 0) - 1) := by
    ext x k
    rfl
  rw [hcomp]
  refine (EuclideanSpace.equiv (Fin m) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k ↦ ?_)
  have hcoord : ∀ j : Fin m, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin m) ↦ x j) := fun j ↦
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff
  have hdiag : ContDiff ℝ 1
      (fun x : EuclideanSpace ℝ (Fin m) ↦ x k * ((1 / 2 : ℝ) * x k - 3)) :=
    (hcoord k).mul ((contDiff_const.mul (hcoord k)).sub contDiff_const)
  have hprev : ContDiff ℝ 1
      (fun x : EuclideanSpace ℝ (Fin m) ↦ if h : 0 < k.1 then x ⟨k.1 - 1, by omega⟩ else 0) := by
    by_cases h : 0 < k.1
    · simpa [h] using hcoord ⟨k.1 - 1, by omega⟩
    · simpa [h] using (contDiff_const : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin m) ↦ (0 : ℝ)))
  have hnext : ContDiff ℝ 1
      (fun x : EuclideanSpace ℝ (Fin m) ↦
        if h : k.1 + 1 < m then 2 * x ⟨k.1 + 1, h⟩ else 0) := by
    by_cases h : k.1 + 1 < m
    · simpa [h] using contDiff_const.mul (hcoord ⟨k.1 + 1, h⟩)
    · simpa [h] using (contDiff_const : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin m) ↦ (0 : ℝ)))
  exact ((hdiag.add hprev).add hnext).sub contDiff_const

/-- Evaluation of the Broyden tridiagonal residual at the paper's initial iterate
$x_0 = (-1, \dots, -1) \in \mathbb{R}^m$ (`AML25.tex` Line 379) on every interior coordinate
$1 < k < m$: $F_k(x_0) = -1/2$. -/
theorem broydenTridiagonal_neg_ones_interior {m : ℕ} (k : Fin m)
    (hk0 : 0 < k.1) (hkm : k.1 + 1 < m) :
    broydenTridiagonal (WithLp.toLp 2 (fun _ : Fin m ↦ (-1 : ℝ))) k = -1 / 2 := by
  rw [broydenTridiagonal_interior _ k hk0 hkm]
  change (-1 : ℝ) * ((1 / 2 : ℝ) * (-1) - 3) + (-1) + 2 * (-1) - 1 = -1 / 2
  norm_num

end BroydenTridiagonal

end Papers.arxiv_2508_09596
