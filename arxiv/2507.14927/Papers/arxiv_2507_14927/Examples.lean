module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lubomir Markov, "A New Generalization of
   the Liouville-Jacobi Identity", arXiv:2507.14927, https://arxiv.org/abs/2507.14927. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14927.GeneralIdentity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Witnesses for the General Liouville–Jacobi Identity

Constructs explicit `2 × 2` real matrix differential equations on `[0, ∞)` with nonzero left
coefficient `A(t)`, nonzero right coefficient `B(t)`, and nonzero forcing term `F(t)` to verify
joint satisfiability of the hypotheses of Theorem 1 (`left_nonhomogeneous_liouville_jacobi`),
equation (2) (`twoSided_homogeneous_liouville_jacobi`), Theorem 2
(`general_liouville_jacobi_identity`), and Theorem 3 (`general_liouville_jacobi_invertible`) in
invertible diagonal, invertible non-commuting upper-triangular, left-nonhomogeneous, two-sided
homogeneous, and singular regimes.

## Main declarations

* `Papers.arxiv_2507_14927.diagTwo` and `Papers.arxiv_2507_14927.diagTwo_eq_diagonal`:
  diagonal `2 × 2` real matrix helper backed by Mathlib's `Matrix.diagonal ![d₀, d₁]`.
* `Papers.arxiv_2507_14927.nonsingularWitness_isSolution`: verifies that
  `X(t) = diag(2 - exp(-t), exp(3t))` solves `X'(t) + A(t) X(t) + X(t) B(t) = F(t)` on `[0, ∞)`
  with `A(t) = diag(1, 2)`, `B(t) = diag(0, 1)`, and `F(t) = diag(2, 6 exp(3t))`.
* `Papers.arxiv_2507_14927.exists_joint_nonsingular_witness`: proves that all hypotheses of
  `general_liouville_jacobi_identity` and `general_liouville_jacobi_invertible` hold jointly on a
  non-degenerate diagonal two-sided nonhomogeneous system.
* `Papers.arxiv_2507_14927.exists_joint_noncommuting_witness`: proves joint satisfiability on an
  invertible upper-triangular system on `[0, ∞)` where `A(0) X(0) ≠ X(0) A(0)`,
  `X(0) B(0) ≠ B(0) X(0)`, and `tr(X#(0) F(0)) ≠ 0`, verifying both Theorem 2 and Theorem 3
  (including the logarithmic-derivative quotient identity).
* `Papers.arxiv_2507_14927.exists_left_nonhomogeneous_witness`: proves joint satisfiability of
  Theorem 1 (`left_nonhomogeneous_liouville_jacobi`) on `[0, ∞)` with `A(0) ≠ 0`, `F(0) ≠ 0`, and
  nonzero row-replacement determinant sum `D_{X,F}(0) ≠ 0`.
* `Papers.arxiv_2507_14927.exists_twoSided_homogeneous_witness`: proves joint satisfiability of
  equation (2) (`twoSided_homogeneous_liouville_jacobi`) on a non-commuting upper-triangular
  system on `[0, ∞)` with `A(0) ≠ 0`, `B(0) ≠ 0`, `det X(0) ≠ 0`, `A(0) X(0) ≠ X(0) A(0)`, and
  `X(0) B(0) ≠ B(0) X(0)`.
* `Papers.arxiv_2507_14927.singularWitness_satisfies_general_identity`: explicit non-zero
  singular `2 × 2` solution on `[0, ∞)` (`det X(t) = 0`) satisfying all hypotheses of
  `general_liouville_jacobi_identity`.

## Source correspondence

* Illustrative intended-domain sanity checks for equation (2), Theorem 1 (equation (4)),
  Theorem 2 (equation (5)), and Theorem 3 (equations (6)–(7)) of
  `NEW_GENERALIZED_LIOUVILLE-JACOBI_Lubomir_Markov.TEX`.

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped Matrix.Norms.Operator

namespace Papers.arxiv_2507_14927

/-- Diagonal `2 × 2` real matrix builder `diag(d₀, d₁)`. -/
@[expose] def diagTwo (d₀ d₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![d₀, d₁]

/-- `diagTwo d₀ d₁` is definitionally `Matrix.diagonal ![d₀, d₁]`. -/
theorem diagTwo_eq_diagonal (d₀ d₁ : ℝ) :
    diagTwo d₀ d₁ = Matrix.diagonal ![d₀, d₁] :=
  rfl

@[simp]
theorem diagTwo_apply (d₀ d₁ : ℝ) (i j : Fin 2) :
    diagTwo d₀ d₁ i j = if i = j then (if i = 0 then d₀ else d₁) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [diagTwo_eq_diagonal]

@[simp]
theorem det_diagTwo (d₀ d₁ : ℝ) : (diagTwo d₀ d₁).det = d₀ * d₁ := by
  simp [diagTwo_eq_diagonal]

@[simp]
theorem trace_diagTwo (d₀ d₁ : ℝ) : (diagTwo d₀ d₁).trace = d₀ + d₁ := by
  simp [diagTwo_eq_diagonal]

theorem mul_diagTwo (a₀ a₁ b₀ b₁ : ℝ) :
    diagTwo a₀ a₁ * diagTwo b₀ b₁ = diagTwo (a₀ * b₀) (a₁ * b₁) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagTwo_eq_diagonal]

theorem add_diagTwo (a₀ a₁ b₀ b₁ : ℝ) :
    diagTwo a₀ a₁ + diagTwo b₀ b₁ = diagTwo (a₀ + b₀) (a₁ + b₁) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagTwo_eq_diagonal]

theorem sub_diagTwo (a₀ a₁ b₀ b₁ : ℝ) :
    diagTwo a₀ a₁ - diagTwo b₀ b₁ = diagTwo (a₀ - b₀) (a₁ - b₁) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagTwo_eq_diagonal]

private lemma diagTwo_eq_smul_add (d₀ d₁ : ℝ) :
    diagTwo d₀ d₁ = d₀ • diagTwo 1 0 + d₁ • diagTwo 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagTwo_eq_diagonal]

private lemma hasDerivAt_diagTwo {f₀ f₁ : ℝ → ℝ} {f₀' f₁' t : ℝ}
    (hf₀ : HasDerivAt f₀ f₀' t) (hf₁ : HasDerivAt f₁ f₁' t) :
    HasDerivAt (fun s ↦ diagTwo (f₀ s) (f₁ s)) (diagTwo f₀' f₁') t := by
  have heq : (fun s ↦ diagTwo (f₀ s) (f₁ s)) =
      fun s ↦ f₀ s • diagTwo 1 0 + f₁ s • diagTwo 0 1 :=
    funext fun s ↦ diagTwo_eq_smul_add (f₀ s) (f₁ s)
  rw [heq, diagTwo_eq_smul_add f₀' f₁']
  exact (hf₀.smul_const (diagTwo 1 0)).add (hf₁.smul_const (diagTwo 0 1))

private lemma continuous_diagTwo {f₀ f₁ : ℝ → ℝ} (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) :
    Continuous (fun s ↦ diagTwo (f₀ s) (f₁ s)) := by
  have heq : (fun s ↦ diagTwo (f₀ s) (f₁ s)) =
      fun s ↦ f₀ s • diagTwo 1 0 + f₁ s • diagTwo 0 1 :=
    funext fun s ↦ diagTwo_eq_smul_add (f₀ s) (f₁ s)
  rw [heq]
  exact (hf₀.smul continuous_const).add (hf₁.smul continuous_const)

private lemma matrixTwo_eq_smul (a b c d : ℝ) :
    !![a, b; c, d] =
      a • !![(1 : ℝ), 0; 0, 0] + b • !![0, 1; 0, 0] +
        c • !![0, 0; 1, 0] + d • !![0, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma hasDerivAt_matrixTwo {f₀₀ f₀₁ f₁₀ f₁₁ : ℝ → ℝ} {f₀₀' f₀₁' f₁₀' f₁₁' t : ℝ}
    (h₀₀ : HasDerivAt f₀₀ f₀₀' t) (h₀₁ : HasDerivAt f₀₁ f₀₁' t)
    (h₁₀ : HasDerivAt f₁₀ f₁₀' t) (h₁₁ : HasDerivAt f₁₁ f₁₁' t) :
    HasDerivAt (fun s ↦ !![f₀₀ s, f₀₁ s; f₁₀ s, f₁₁ s])
      !![f₀₀', f₀₁'; f₁₀', f₁₁'] t := by
  have heq : (fun s ↦ !![f₀₀ s, f₀₁ s; f₁₀ s, f₁₁ s]) =
      fun s ↦ f₀₀ s • !![(1 : ℝ), 0; 0, 0] + f₀₁ s • !![0, 1; 0, 0] +
        f₁₀ s • !![0, 0; 1, 0] + f₁₁ s • !![0, 0; 0, 1] :=
    funext fun s ↦ matrixTwo_eq_smul (f₀₀ s) (f₀₁ s) (f₁₀ s) (f₁₁ s)
  rw [heq, matrixTwo_eq_smul f₀₀' f₀₁' f₁₀' f₁₁']
  exact (((h₀₀.smul_const _).add (h₀₁.smul_const _)).add
    (h₁₀.smul_const _)).add (h₁₁.smul_const _)

private lemma continuous_matrixTwo {f₀₀ f₀₁ f₁₀ f₁₁ : ℝ → ℝ}
    (h₀₀ : Continuous f₀₀) (h₀₁ : Continuous f₀₁)
    (h₁₀ : Continuous f₁₀) (h₁₁ : Continuous f₁₁) :
    Continuous (fun s ↦ !![f₀₀ s, f₀₁ s; f₁₀ s, f₁₁ s]) := by
  have heq : (fun s ↦ !![f₀₀ s, f₀₁ s; f₁₀ s, f₁₁ s]) =
      fun s ↦ f₀₀ s • !![(1 : ℝ), 0; 0, 0] + f₀₁ s • !![0, 1; 0, 0] +
        f₁₀ s • !![0, 0; 1, 0] + f₁₁ s • !![0, 0; 0, 1] :=
    funext fun s ↦ matrixTwo_eq_smul (f₀₀ s) (f₀₁ s) (f₁₀ s) (f₁₁ s)
  rw [heq]
  exact (((h₀₀.smul continuous_const).add (h₀₁.smul continuous_const)).add
    (h₁₀.smul continuous_const)).add (h₁₁.smul continuous_const)

private lemma hasDerivAt_exp_const_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  have h := ((hasDerivAt_id t).const_mul c).exp
  simpa [mul_comm] using h

/-- Left coefficient `A(t) = diag(1, 2)` for the concrete `2 × 2` witness. -/
def witnessLeftCoeff (_t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagTwo 1 2

/-- Right coefficient `B(t) = diag(0, 1)` for the concrete `2 × 2` witness. -/
def witnessRightCoeff (_t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagTwo 0 1

/-- Nonhomogeneous forcing `F(t) = diag(2, 6 exp(3t))` for the nonsingular witness. -/
noncomputable def nonsingularWitnessForcing (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagTwo 2 (6 * Real.exp (3 * t))

/-- Explicit invertible solution `X(t) = diag(2 - exp(-t), exp(3t))` on `[0, ∞)`. -/
noncomputable def nonsingularWitnessSolution (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagTwo (2 - Real.exp (-t)) (Real.exp (3 * t))

/-- `nonsingularWitnessSolution` solves `X'(t) + A(t) X(t) + X(t) B(t) = F(t)` on `[0, ∞)`. -/
theorem nonsingularWitness_isSolution :
    IsTwoSidedLinearMatrixSolution (Ici (0 : ℝ)) witnessLeftCoeff witnessRightCoeff
      nonsingularWitnessForcing nonsingularWitnessSolution := by
  intro t _
  have hd₀ : HasDerivAt (fun s ↦ 2 - Real.exp (-s)) (Real.exp (-t)) t := by
    have h1 := ((hasDerivAt_neg t).exp).const_sub 2
    simpa using h1
  have hmat := hasDerivAt_diagTwo hd₀ (hasDerivAt_exp_const_mul 3 t)
  have hrhs :
      diagTwo (Real.exp (-t)) (3 * Real.exp (3 * t)) =
        nonsingularWitnessForcing t - witnessLeftCoeff t * nonsingularWitnessSolution t -
          nonsingularWitnessSolution t * witnessRightCoeff t := by
    simp only [nonsingularWitnessForcing, witnessLeftCoeff, witnessRightCoeff,
      nonsingularWitnessSolution, mul_diagTwo, sub_diagTwo]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  exact (hrhs ▸ hmat).hasDerivWithinAt

/-- `nonsingularWitnessSolution t` is invertible for every `t ∈ [0, ∞)`. -/
theorem nonsingularWitness_isUnit {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    IsUnit (nonsingularWitnessSolution t) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  refine Ne.isUnit ?_
  rw [nonsingularWitnessSolution, det_diagTwo]
  have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp ht])
  have hpos₁ : 0 < 2 - Real.exp (-t) := by linarith
  have hpos₂ : 0 < Real.exp (3 * t) := Real.exp_pos (3 * t)
  exact mul_ne_zero hpos₁.ne' hpos₂.ne'

/-- **Joint intended-domain non-vacuity check** for Theorem 2 (`general_liouville_jacobi_identity`)
and Theorem 3 (`general_liouville_jacobi_invertible`) with nonzero `A`, nonzero `B`, and nonzero `F`
on `[0, ∞)`. -/
theorem exists_joint_nonsingular_witness :
    ∃ (J : Set ℝ) (A B F X : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      J.OrdConnected ∧ ContinuousOn A J ∧ ContinuousOn B J ∧ ContinuousOn F J ∧
        IsTwoSidedLinearMatrixSolution J A B F X ∧
        (∀ s ∈ J, IsUnit (X s)) ∧
        A 0 ≠ 0 ∧ B 0 ≠ 0 ∧ F 0 ≠ 0 ∧
        (X 1).det =
          (X 0).det * Real.exp (∫ s in (0 : ℝ)..1, ((X s)⁻¹ * F s - (A s + B s)).trace) := by
  have hFcont : ContinuousOn nonsingularWitnessForcing (Ici (0 : ℝ)) := by
    refine (continuous_diagTwo continuous_const ?_).continuousOn
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  refine ⟨Ici 0, witnessLeftCoeff, witnessRightCoeff, nonsingularWitnessForcing,
    nonsingularWitnessSolution, ordConnected_Ici, continuousOn_const, continuousOn_const,
    hFcont, nonsingularWitness_isSolution, fun s hs ↦ nonsingularWitness_isUnit hs,
    ?_, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [witnessLeftCoeff] at h00
  · intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [witnessRightCoeff] at h11
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [nonsingularWitnessForcing] at h00
  · exact general_liouville_jacobi_invertible ordConnected_Ici continuousOn_const
      continuousOn_const hFcont nonsingularWitness_isSolution
      (fun s hs ↦ nonsingularWitness_isUnit hs) self_mem_Ici (by norm_num)

/-- **Joint non-commuting intended-domain witness** for Theorem 2
(`general_liouville_jacobi_identity`) and Theorem 3 (`general_liouville_jacobi_invertible` and
`deriv_det_div_det_of_isUnit`) on `[0, ∞)` with upper-triangular `X(t)` satisfying
`A(0) X(0) ≠ X(0) A(0)`, `X(0) B(0) ≠ B(0) X(0)`, and `tr(X#(0) F(0)) ≠ 0`. -/
theorem exists_joint_noncommuting_witness :
    ∃ (J : Set ℝ) (A B F X : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      J.OrdConnected ∧ ContinuousOn A J ∧ ContinuousOn B J ∧ ContinuousOn F J ∧
        IsTwoSidedLinearMatrixSolution J A B F X ∧
        (∀ s ∈ J, IsUnit (X s)) ∧
        A 0 ≠ 0 ∧ B 0 ≠ 0 ∧ F 0 ≠ 0 ∧
        A 0 * X 0 ≠ X 0 * A 0 ∧ X 0 * B 0 ≠ B 0 * X 0 ∧
        ((X 0).adjugate * F 0).trace ≠ 0 ∧
        (X 1).det =
          Real.exp (-∫ ξ in (0 : ℝ)..1, (A ξ + B ξ).trace) *
            ((∫ s in (0 : ℝ)..1,
                ((X s).adjugate * F s).trace *
                  Real.exp (∫ ξ in (0 : ℝ)..s, (A ξ + B ξ).trace)) +
              (X 0).det) ∧
        (X 1).det =
          (X 0).det * Real.exp (∫ s in (0 : ℝ)..1, ((X s)⁻¹ * F s - (A s + B s)).trace) ∧
        deriv (fun s ↦ (X s).det) 1 / (X 1).det =
          ((X 1)⁻¹ * F 1).trace - (A 1 + B 1).trace := by
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![1, 0; 0, 0]
  let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, 0; 0, 1]
  let X : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ !![Real.exp t, Real.exp (2 * t); 0, Real.exp (2 * t)]
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ !![2 * Real.exp t, 4 * Real.exp (2 * t); 0, 3 * Real.exp (2 * t)]
  have hderiv : ∀ t : ℝ, HasDerivAt X (F t - A t * X t - X t * B t) t := by
    intro t
    have hmat := hasDerivAt_matrixTwo (Real.hasDerivAt_exp t) (hasDerivAt_exp_const_mul 2 t)
      (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_exp_const_mul 2 t)
    have hrhs : !![Real.exp t, 2 * Real.exp (2 * t); 0, 2 * Real.exp (2 * t)] =
        F t - A t * X t - X t * B t := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, B, X, F] <;> ring
    exact hrhs ▸ hmat
  have hsol : IsTwoSidedLinearMatrixSolution (Ici (0 : ℝ)) A B F X :=
    fun t _ ↦ (hderiv t).hasDerivWithinAt
  have hFcont : ContinuousOn F (Ici (0 : ℝ)) := by
    refine (continuous_matrixTwo
      (continuous_const.mul Real.continuous_exp)
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      continuous_const
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
  have hunit : ∀ s ∈ Ici (0 : ℝ), IsUnit (X s) := by
    intro s _
    rw [Matrix.isUnit_iff_isUnit_det]
    refine Ne.isUnit ?_
    have hdet : (X s).det = Real.exp s * Real.exp (2 * s) := by
      simp [X, Matrix.det_fin_two]
    rw [hdet]
    exact mul_ne_zero (Real.exp_ne_zero s) (Real.exp_ne_zero (2 * s))
  refine ⟨Ici 0, A, B, F, X, ordConnected_Ici, continuousOn_const, continuousOn_const, hFcont,
    hsol, hunit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [A] at h00
  · intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [B] at h11
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [F] at h00
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [A, X] at h01
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [X, B] at h01
  · have htr : ((X 0).adjugate * F 0).trace = 5 := by
      simp [X, F, Matrix.trace_fin_two, Matrix.adjugate_fin_two]
      norm_num
    rw [htr]
    norm_num
  · exact general_liouville_jacobi_identity ordConnected_Ici continuousOn_const
      continuousOn_const hFcont hsol self_mem_Ici (by norm_num)
  · exact general_liouville_jacobi_invertible ordConnected_Ici continuousOn_const
      continuousOn_const hFcont hsol hunit self_mem_Ici (by norm_num)
  · exact deriv_det_div_det_of_isUnit (hderiv 1) (hunit 1 (by norm_num))

/-- **Joint intended-domain witness for Theorem 1 (`left_nonhomogeneous_liouville_jacobi`)** on
`[0, ∞)` with `A(0) ≠ 0`, `F(0) ≠ 0`, and nonzero row-replacement determinant sum
`rowReplacementDetSum (X 0) (F 0) ≠ 0`. -/
theorem exists_left_nonhomogeneous_witness :
    ∃ (J : Set ℝ) (A F X : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      J.OrdConnected ∧ ContinuousOn A J ∧ ContinuousOn F J ∧
        (∀ t ∈ J, HasDerivWithinAt X (F t - A t * X t) J t) ∧
        A 0 ≠ 0 ∧ F 0 ≠ 0 ∧ rowReplacementDetSum (X 0) (F 0) ≠ 0 ∧
        (X 1).det =
          Real.exp (-∫ ξ in (0 : ℝ)..1, (A ξ).trace) *
            ((∫ s in (0 : ℝ)..1,
                rowReplacementDetSum (X s) (F s) * Real.exp (∫ ξ in (0 : ℝ)..s, (A ξ).trace)) +
              (X 0).det) := by
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![1, 0; 0, 0]
  let X : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ !![Real.exp t, Real.exp (2 * t); 0, Real.exp (2 * t)]
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ !![2 * Real.exp t, 3 * Real.exp (2 * t); 0, 2 * Real.exp (2 * t)]
  have hsol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt X (F t - A t * X t) (Ici (0 : ℝ)) t := by
    intro t _
    have hmat := hasDerivAt_matrixTwo (Real.hasDerivAt_exp t) (hasDerivAt_exp_const_mul 2 t)
      (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_exp_const_mul 2 t)
    have hrhs : !![Real.exp t, 2 * Real.exp (2 * t); 0, 2 * Real.exp (2 * t)] =
        F t - A t * X t := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, X, F] <;> ring
    exact (hrhs ▸ hmat).hasDerivWithinAt
  have hFcont : ContinuousOn F (Ici (0 : ℝ)) := by
    refine (continuous_matrixTwo
      (continuous_const.mul Real.continuous_exp)
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      continuous_const
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
  refine ⟨Ici 0, A, F, X, ordConnected_Ici, continuousOn_const, hFcont, hsol,
    ?_, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [A] at h00
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [F] at h00
  · rw [rowReplacementDetSum_eq_trace_adjugate_mul]
    have htr : ((X 0).adjugate * F 0).trace = 4 := by
      simp [X, F, Matrix.trace_fin_two, Matrix.adjugate_fin_two]
      norm_num
    rw [htr]
    norm_num
  · exact left_nonhomogeneous_liouville_jacobi ordConnected_Ici continuousOn_const hFcont hsol
      self_mem_Ici (by norm_num)

/-- **Joint intended-domain witness for equation (2) (`twoSided_homogeneous_liouville_jacobi`)**
on `[0, ∞)` with non-commuting upper-triangular `X(t)` satisfying `A(0) ≠ 0`, `B(0) ≠ 0`,
`det X(0) ≠ 0`, `A(0) X(0) ≠ X(0) A(0)`, and `X(0) B(0) ≠ B(0) X(0)`. -/
theorem exists_twoSided_homogeneous_witness :
    ∃ (J : Set ℝ) (A B X : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      J.OrdConnected ∧ ContinuousOn A J ∧ ContinuousOn B J ∧
        (∀ t ∈ J, HasDerivWithinAt X (-(A t * X t + X t * B t)) J t) ∧
        A 0 ≠ 0 ∧ B 0 ≠ 0 ∧ (X 0).det ≠ 0 ∧
        A 0 * X 0 ≠ X 0 * A 0 ∧ X 0 * B 0 ≠ B 0 * X 0 ∧
        (X 1).det = (X 0).det * Real.exp (-∫ ξ in (0 : ℝ)..1, (A ξ + B ξ).trace) := by
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![1, 0; 0, 0]
  let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, 0; 0, 2]
  let X : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ !![Real.exp (-t), Real.exp (-3 * t); 0, Real.exp (-2 * t)]
  have hsol : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt X (-(A t * X t + X t * B t)) (Ici (0 : ℝ)) t := by
    intro t _
    have hd₀₀ : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hmat := hasDerivAt_matrixTwo hd₀₀ (hasDerivAt_exp_const_mul (-3) t)
      (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_exp_const_mul (-2) t)
    have hrhs : !![-Real.exp (-t), -3 * Real.exp (-3 * t); 0, -2 * Real.exp (-2 * t)] =
        -(A t * X t + X t * B t) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, B, X] <;> ring
    exact (hrhs ▸ hmat).hasDerivWithinAt
  refine ⟨Ici 0, A, B, X, ordConnected_Ici, continuousOn_const, continuousOn_const, hsol,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [A] at h00
  · intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [B] at h11
  · have hdet : (X 0).det = 1 := by
      simp [X, Matrix.det_fin_two]
    rw [hdet]
    norm_num
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [A, X] at h01
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [X, B] at h01
  · exact twoSided_homogeneous_liouville_jacobi ordConnected_Ici continuousOn_const
      continuousOn_const hsol self_mem_Ici (by norm_num)

/-- Nonhomogeneous forcing `F(t) = diag(1, 0)` for the singular witness. -/
def singularWitnessForcing (_t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagTwo 1 0

/-- Explicit non-zero singular solution `X(t) = diag(1 - exp(-t), 0)` (`det X(t) = 0`) on
`[0, ∞)`. -/
noncomputable def singularWitnessSolution (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagTwo (1 - Real.exp (-t)) 0

/-- `singularWitnessSolution` solves `X'(t) + A(t) X(t) + X(t) B(t) = F(t)` on `[0, ∞)` and
satisfies Theorem 2 (`general_liouville_jacobi_identity`) despite being singular everywhere. -/
theorem singularWitness_satisfies_general_identity {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    IsTwoSidedLinearMatrixSolution (Ici (0 : ℝ)) witnessLeftCoeff witnessRightCoeff
      singularWitnessForcing singularWitnessSolution ∧
      (singularWitnessSolution t).det =
        Real.exp (-∫ ξ in (0 : ℝ)..t, (witnessLeftCoeff ξ + witnessRightCoeff ξ).trace) *
          ((∫ s in (0 : ℝ)..t,
              ((singularWitnessSolution s).adjugate * singularWitnessForcing s).trace *
                Real.exp (∫ ξ in (0 : ℝ)..s, (witnessLeftCoeff ξ + witnessRightCoeff ξ).trace)) +
            (singularWitnessSolution 0).det) := by
  have hsol : IsTwoSidedLinearMatrixSolution (Ici (0 : ℝ)) witnessLeftCoeff witnessRightCoeff
      singularWitnessForcing singularWitnessSolution := by
    intro s _
    have hd₀ : HasDerivAt (fun u ↦ 1 - Real.exp (-u)) (Real.exp (-s)) s := by
      have h1 := ((hasDerivAt_neg s).exp).const_sub 1
      simpa using h1
    have hmat := hasDerivAt_diagTwo hd₀ (hasDerivAt_const s (0 : ℝ))
    have hrhs :
        diagTwo (Real.exp (-s)) 0 =
          singularWitnessForcing s - witnessLeftCoeff s * singularWitnessSolution s -
            singularWitnessSolution s * witnessRightCoeff s := by
      simp only [singularWitnessForcing, witnessLeftCoeff, witnessRightCoeff,
        singularWitnessSolution, mul_diagTwo, sub_diagTwo]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    exact (hrhs ▸ hmat).hasDerivWithinAt
  exact ⟨hsol, general_liouville_jacobi_identity ordConnected_Ici continuousOn_const
    continuousOn_const continuousOn_const hsol self_mem_Ici ht⟩

end Papers.arxiv_2507_14927
