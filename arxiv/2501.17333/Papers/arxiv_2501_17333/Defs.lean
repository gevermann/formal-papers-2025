module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anran Li, John P. Swensen, Mehdi
   Hosseinzadeh, "A Guaranteed-Stable Neural Network Approach for Optimal Control of Nonlinear
   Systems", arXiv:2501.17333, https://arxiv.org/abs/2501.17333. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.MetricEquivalence
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Problem Setting, Weighted Matrix Seminorms, and Discrete Contraction Recurrences

Core definitions and foundational lemmas for the formalization of
"A Guaranteed-Stable Neural Network Approach for Optimal Control of Nonlinear Systems"
(`arXiv:2501.17333`):

1. **Weighted quadratic matrix norm and Footnote 2 perturbations**: `absWeightedNorm`
   ($\lVert x\rVert_Q = \sqrt{\lvert x^\top Q x\rvert}$), bridging to canonical
   `Matrix.weightedNorm` when `Q.PosSemidef`, spectral operator-norm bounds, symmetric eigenvalue
   sandwiches, triangle inequality under `PosSemidef`, and the general matrix-sum/difference bounds
   of Footnote 2.
2. **Discrete-time affine nonlinear system and one-step predictive optimization**:
   `closedLoopStep`, `closedLoopTraj` (via `Dynamics.stateRollout`), Jacobian linearization
   `linearizedA`, stabilizability `IsStabilizableOn` (via `Matrix.IsStabilizable`), input-gain
   Lipschitz continuity, steady-state admissibility (`IsSteadyStatePair`, `IsAdmissibleRef`),
   Lyapunov function `lyapunovV`, one-step predicted state `oneStepState`, quadratic stage cost
   `oneStepCost`, and feasibility/optimality (`IsOneStepFeasible`, `IsOneStepOptimal`,
   `IsOneStepOptimalOn`).
3. **Discrete-time affine contraction recurrence**: exponential convergence, monotone sublevel
   preservation, and asymptotic ultimate bounds for sequences satisfying
   $v(t+1) \le \rho v(t) + \alpha$.

## Main declarations

* `absWeightedNorm`, `absWeightedNorm_eq_weightedNorm_of_posSemidef`, `absWeightedNorm_add_le`,
  `sub_absWeightedNorm_le_add`, `absWeightedNorm_le_sqrt_l2OpNorm_mul_norm`,
  `absWeightedNorm_add_vec_le_of_posSemidef`.
* `closedLoopStep`, `closedLoopTraj`, `linearizedA`, `linearizedA_toEuclideanLin`,
  `IsStabilizableOn`, `IsSteadyStatePair`, `IsAdmissibleRef`, `lyapunovV`, `oneStepState`,
  `oneStepCost`, `IsOneStepFeasible`, `IsOneStepOptimal`, `IsOneStepOptimalOn`.
* `affine_seq_bound`, `affine_seq_sublevel_invariant`, `affine_seq_eventually_le`.

## Source correspondence

* `paper.tex`:
  - Section 1 (`Notation`, line 104): `absWeightedNorm`, eigenvalue and positive-definiteness
    conventions.
  - Section 2 (`\label{sec:PS}`, `\eqref{eq:system}`, `\eqref{eq:SSconfiguration}`,
    `\eqref{eq:OptimizationProblemMain}`): `closedLoopStep`, `closedLoopTraj`, `linearizedA`,
    `IsStabilizableOn`, `IsSteadyStatePair`, `IsAdmissibleRef`, `lyapunovV`, `oneStepState`,
    `oneStepCost`, `IsOneStepFeasible`, `IsOneStepOptimal`.
  - Section 4 (`\label{theorem:NNControl}`, Footnote 2 at line 532): `absWeightedNorm_add_le`,
    `sub_absWeightedNorm_le_add`, `absWeightedNorm_le_sqrt_l2OpNorm_mul_norm`,
    `absWeightedNorm_add_vec_le_of_posSemidef`.

## Formalization notes

* Unconstrained `P.PosDef` in `\eqref{eq:OptimizationProblemMain}` can leave the infimum of
  `oneStepCost` unattained (`Papers/arxiv_2501_17333/Errata.lean`); `IsOneStepOptimalOn` captures
  lower-bounded PSD cones `eps • 1 ≤ P` ensuring well-posedness.
-/

public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_17333

/-! ### Weighted Quadratic Matrix Norms and Footnote 2 Inequalities -/

section WeightedMatrixNorm

/-- Weighted quadratic functional `‖x‖_Q = √|⟪x, Q x⟫|` for an arbitrary square matrix `Q` on
`EuclideanSpace ℝ (Fin n)`. When `Q.PosSemidef`, this coincides with `Matrix.weightedNorm Q x`. -/
@[expose] noncomputable def absWeightedNorm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt |⟪x, Q.toEuclideanLin x⟫_ℝ|

/-- Definitional unfolding of `absWeightedNorm`. -/
theorem absWeightedNorm_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    absWeightedNorm Q x = Real.sqrt |⟪x, Q.toEuclideanLin x⟫_ℝ| := rfl

/-- Nonnegativity of `absWeightedNorm`. -/
theorem absWeightedNorm_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ absWeightedNorm Q x :=
  Real.sqrt_nonneg _

/-- Squared `absWeightedNorm` equals `|⟪x, Q x⟫|`. -/
@[simp]
theorem absWeightedNorm_sq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    absWeightedNorm Q x ^ 2 = |⟪x, Q.toEuclideanLin x⟫_ℝ| := by
  rw [absWeightedNorm_def, Real.sq_sqrt (abs_nonneg _)]

/-- Evaluation of `absWeightedNorm` at zero. -/
@[simp]
theorem absWeightedNorm_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    absWeightedNorm Q 0 = 0 := by
  simp [absWeightedNorm_def]

/-- Evaluation of `absWeightedNorm` at the identity matrix equals the Euclidean norm. -/
@[simp]
theorem absWeightedNorm_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    absWeightedNorm (1 : Matrix (Fin n) (Fin n) ℝ) x = ‖x‖ := by
  rw [absWeightedNorm_def, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Symmetry of `absWeightedNorm` under vector negation. -/
@[simp]
theorem absWeightedNorm_neg_vec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    absWeightedNorm Q (-x) = absWeightedNorm Q x := by
  simp [absWeightedNorm_def]

/-- Scaling of `absWeightedNorm` under scalar multiplication of the vector. -/
@[simp]
theorem absWeightedNorm_smul_vec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    absWeightedNorm Q (c • x) = |c| * absWeightedNorm Q x := by
  rw [absWeightedNorm_def, map_smul, inner_smul_left, inner_smul_right, conj_trivial,
    show c * (c * ⟪x, Q.toEuclideanLin x⟫_ℝ) = c ^ 2 * ⟪x, Q.toEuclideanLin x⟫_ℝ by ring,
    abs_mul, abs_of_nonneg (sq_nonneg c), Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    absWeightedNorm_def]

/-- Bridge between `absWeightedNorm` and canonical `Matrix.weightedNorm` for `PosSemidef`
matrices. -/
theorem absWeightedNorm_eq_weightedNorm_of_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    absWeightedNorm Q x = Matrix.weightedNorm Q x := by
  have hnn : 0 ≤ ⟪x, Q.toEuclideanLin x⟫_ℝ := by
    rw [← Matrix.weightedNorm_sq_of_posSemidef hQ x]
    exact sq_nonneg _
  rw [absWeightedNorm_def, abs_of_nonneg hnn, Matrix.weightedNorm_def]

/-- Triangle inequality for `absWeightedNorm` when `Q` is positive semidefinite. -/
theorem absWeightedNorm_add_vec_le_of_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (x y : EuclideanSpace ℝ (Fin n)) :
    absWeightedNorm Q (x + y) ≤ absWeightedNorm Q x + absWeightedNorm Q y := by
  simp only [absWeightedNorm_eq_weightedNorm_of_posSemidef hQ]
  exact Matrix.weightedNorm_add_le_of_posSemidef hQ x y

/-- Reverse triangle inequality for `absWeightedNorm` when `Q` is positive semidefinite. -/
theorem abs_absWeightedNorm_sub_le_of_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (x y : EuclideanSpace ℝ (Fin n)) :
    |absWeightedNorm Q x - absWeightedNorm Q y| ≤ absWeightedNorm Q (x - y) := by
  rw [abs_le]
  constructor
  · have h := absWeightedNorm_add_vec_le_of_posSemidef hQ x (y - x)
    have hneg : absWeightedNorm Q (y - x) = absWeightedNorm Q (x - y) := by
      rw [← neg_sub x y, absWeightedNorm_neg_vec]
    rw [show x + (y - x) = y by abel, hneg] at h
    linarith
  · have h := absWeightedNorm_add_vec_le_of_posSemidef hQ (x - y) y
    rw [sub_add_cancel] at h
    linarith

/-- Footnote 2 upper bound: `‖z‖_{Q₁ + Q₂} ≤ ‖z‖_{Q₁} + ‖z‖_{Q₂}` for arbitrary square matrices
`Q₁` and `Q₂`. -/
theorem absWeightedNorm_add_le {n : ℕ} (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    absWeightedNorm (Q₁ + Q₂) z ≤ absWeightedNorm Q₁ z + absWeightedNorm Q₂ z := by
  rw [absWeightedNorm_def, map_add, LinearMap.add_apply, inner_add_right]
  refine (Real.sqrt_le_sqrt (abs_add_le _ _)).trans ?_
  have hsq :
      |⟪z, Q₁.toEuclideanLin z⟫_ℝ| + |⟪z, Q₂.toEuclideanLin z⟫_ℝ| ≤
        (absWeightedNorm Q₁ z + absWeightedNorm Q₂ z) ^ 2 := by
    have h1 := absWeightedNorm_nonneg Q₁ z
    have h2 := absWeightedNorm_nonneg Q₂ z
    have hsq1 : absWeightedNorm Q₁ z ^ 2 = |⟪z, Q₁.toEuclideanLin z⟫_ℝ| := absWeightedNorm_sq Q₁ z
    have hsq2 : absWeightedNorm Q₂ z ^ 2 = |⟪z, Q₂.toEuclideanLin z⟫_ℝ| := absWeightedNorm_sq Q₂ z
    nlinarith [mul_nonneg h1 h2]
  exact (Real.sqrt_le_sqrt hsq).trans
    (by rw [Real.sqrt_sq (add_nonneg (absWeightedNorm_nonneg Q₁ z) (absWeightedNorm_nonneg Q₂ z))])

/-- Footnote 2 lower bound: `‖z‖_{Q₁} - ‖z‖_{Q₂} ≤ ‖z‖_{Q₁ + Q₂}` for arbitrary square matrices
`Q₁` and `Q₂`. -/
theorem sub_absWeightedNorm_le_add {n : ℕ} (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    absWeightedNorm Q₁ z - absWeightedNorm Q₂ z ≤ absWeightedNorm (Q₁ + Q₂) z := by
  have h := absWeightedNorm_add_le (Q₁ + Q₂) (-Q₂) z
  have hadd : (Q₁ + Q₂) + (-Q₂) = Q₁ := add_neg_cancel_right Q₁ Q₂
  have hneg : absWeightedNorm (-Q₂) z = absWeightedNorm Q₂ z := by
    simp [absWeightedNorm_def]
  rw [hadd, hneg] at h
  linarith

/-- Footnote 2 operator-norm bound: `‖z‖_Q ≤ √‖Q‖ * ‖z‖` with respect to the Euclidean `ℓ₂`
operator norm `‖Q‖`. -/
theorem absWeightedNorm_le_sqrt_l2OpNorm_mul_norm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    absWeightedNorm Q z ≤ Real.sqrt ‖Q‖ * ‖z‖ := by
  rw [absWeightedNorm_def]
  have hcs : |⟪z, Q.toEuclideanLin z⟫_ℝ| ≤ ‖Q‖ * ‖z‖ ^ 2 := by
    calc |⟪z, Q.toEuclideanLin z⟫_ℝ|
        ≤ ‖z‖ * ‖Q.toEuclideanLin z‖ := abs_real_inner_le_norm z (Q.toEuclideanLin z)
      _ ≤ ‖z‖ * (‖Q‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le Q z) (norm_nonneg z)
      _ = ‖Q‖ * ‖z‖ ^ 2 := by ring
  refine (Real.sqrt_le_sqrt hcs).trans ?_
  rw [Real.sqrt_mul (norm_nonneg Q), Real.sqrt_sq (norm_nonneg z)]

/-- Upper quadratic eigenvalue bound for a positive-semidefinite matrix:
`‖z‖_P ≤ √(λ_max(P)) * ‖z‖`. -/
theorem absWeightedNorm_le_sqrt_maxEigenvalue_mul_norm {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (z : EuclideanSpace ℝ (Fin n)) :
    absWeightedNorm P z ≤ Real.sqrt hP.isHermitian.maxEigenvalue * ‖z‖ := by
  simpa only [hP.l2_opNorm_eq_maxEigenvalue] using absWeightedNorm_le_sqrt_l2OpNorm_mul_norm P z

/-- Lower quadratic eigenvalue bound for a positive-semidefinite matrix:
`√(λ_min(P)) * ‖z‖ ≤ ‖z‖_P`. -/
theorem sqrt_minEigenvalue_mul_norm_le_absWeightedNorm {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (z : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt hP.isHermitian.minEigenvalue * ‖z‖ ≤ absWeightedNorm P z := by
  have hmin_nn : 0 ≤ hP.isHermitian.minEigenvalue :=
    hP.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hP
  have hinner : hP.isHermitian.minEigenvalue * ‖z‖ ^ 2 ≤ ⟪z, P.toEuclideanLin z⟫_ℝ := by
    simpa only [RCLike.re_to_real] using hP.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner z
  have hsq : (Real.sqrt hP.isHermitian.minEigenvalue * ‖z‖) ^ 2 ≤ absWeightedNorm P z ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hmin_nn, absWeightedNorm_sq,
      abs_of_nonneg (by rw [← Matrix.weightedNorm_sq_of_posSemidef hP z]; exact sq_nonneg _)]
    exact hinner
  nlinarith [absWeightedNorm_nonneg P z, mul_nonneg (Real.sqrt_nonneg hP.isHermitian.minEigenvalue)
    (norm_nonneg z)]

/-- Two-sided norm sandwich for a positive-semidefinite matrix `P` whose spectrum lies in
`[λ̲, λ̄]`: `√λ̲ * ‖z‖ ≤ ‖z‖_P ≤ √λ̄ * ‖z‖`. -/
theorem absWeightedNorm_sandwich {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) {lamMin lamMax : ℝ} (hlo : lamMin ≤ hP.isHermitian.minEigenvalue)
    (hhi : hP.isHermitian.maxEigenvalue ≤ lamMax) (z : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt lamMin * ‖z‖ ≤ absWeightedNorm P z ∧
      absWeightedNorm P z ≤ Real.sqrt lamMax * ‖z‖ := by
  constructor
  · exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlo) (norm_nonneg z)).trans
      (sqrt_minEigenvalue_mul_norm_le_absWeightedNorm hP z)
  · exact (absWeightedNorm_le_sqrt_maxEigenvalue_mul_norm hP z).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hhi) (norm_nonneg z))

end WeightedMatrixNorm

/-! ### Discrete-Time System, Linearization, and One-Step Predictive Control -/

section ProblemSetting

/-- One step of the discrete-time affine nonlinear system `\eqref{eq:system}`:
`x⁺ = f(x) + g(x) u`. -/
@[expose] noncomputable def closedLoopStep {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin n) :=
  f x + (g x).toEuclideanLin u

/-- Definitional unfolding of `closedLoopStep`. -/
theorem closedLoopStep_def {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin q)) :
    closedLoopStep f g x u = f x + (g x).toEuclideanLin u := rfl

/-- Closed-loop state trajectory of `\eqref{eq:system}` from initial state `x₀` under input
sequence `u : ℕ → EuclideanSpace ℝ (Fin q)`, built via canonical `Dynamics.stateRollout`. -/
@[expose] noncomputable def closedLoopTraj {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin q)) :
    ℕ → EuclideanSpace ℝ (Fin n) :=
  Dynamics.stateRollout (fun _ x v ↦ closedLoopStep f g x v) x₀ u

/-- Initial state of `closedLoopTraj`. -/
@[simp]
theorem closedLoopTraj_zero {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin q)) :
    closedLoopTraj f g x₀ u 0 = x₀ := rfl

/-- Step recurrence of `closedLoopTraj`. -/
@[simp]
theorem closedLoopTraj_succ {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin q)) (t : ℕ) :
    closedLoopTraj f g x₀ u (t + 1) =
      f (closedLoopTraj f g x₀ u t) + (g (closedLoopTraj f g x₀ u t)).toEuclideanLin (u t) :=
  rfl

/-- Jacobian linearization matrix `A(x) = ∂f/∂x(x)` in the standard orthonormal basis of
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def linearizedA {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ f x).toLinearMap

/-- Definitional unfolding of `linearizedA`. -/
theorem linearizedA_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    linearizedA f x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ f x).toLinearMap := rfl

/-- The Euclidean linear map induced by `linearizedA f x` coincides with `fderiv ℝ f x`. -/
@[simp]
theorem linearizedA_toEuclideanLin {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (linearizedA f x).toEuclideanLin = (fderiv ℝ f x).toLinearMap := by
  rw [linearizedA_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simp only [Matrix.toLin_toMatrix]

/-- Pointwise stabilizability of the linearized system `(∂f/∂x(x), g(x))` across the operating
region `𝕏`, expressed via canonical `Matrix.IsStabilizable`. -/
@[expose] def IsStabilizableOn {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (𝕏 : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ 𝕏, Matrix.IsStabilizable (linearizedA f x) (g x)

/-- Characterization of `IsStabilizableOn`. -/
@[simp]
theorem isStabilizableOn_iff {n q : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ}
    {𝕏 : Set (EuclideanSpace ℝ (Fin n))} :
    IsStabilizableOn f g 𝕏 ↔ ∀ x ∈ 𝕏, Matrix.IsStabilizable (linearizedA f x) (g x) :=
  Iff.rfl

/-- `g` is `μg`-Lipschitz continuous on `𝕏` with respect to the Euclidean `ℓ₂` operator norm
on `Matrix (Fin n) (Fin q) ℝ`. -/
@[expose] def IsInputGainLipschitzOn {n q : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (𝕏 : Set (EuclideanSpace ℝ (Fin n))) (μg : ℝ) : Prop :=
  0 ≤ μg ∧ ∀ x ∈ 𝕏, ∀ y ∈ 𝕏, ‖g x - g y‖ ≤ μg * ‖x - y‖

/-- Characterization of `IsInputGainLipschitzOn`. -/
@[simp]
theorem isInputGainLipschitzOn_iff {n q : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ}
    {𝕏 : Set (EuclideanSpace ℝ (Fin n))} {μg : ℝ} :
    IsInputGainLipschitzOn g 𝕏 μg ↔
      0 ≤ μg ∧ ∀ x ∈ 𝕏, ∀ y ∈ 𝕏, ‖g x - g y‖ ≤ μg * ‖x - y‖ :=
  Iff.rfl

/-- Operator-norm triangle bound for `g(x)` from `IsInputGainLipschitzOn`. -/
theorem l2OpNorm_inputGain_le {n q : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ}
    {𝕏 : Set (EuclideanSpace ℝ (Fin n))} {μg : ℝ}
    (hg : IsInputGainLipschitzOn g 𝕏 μg) {x xBar : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ 𝕏) (hxBar : xBar ∈ 𝕏) :
    ‖g x‖ ≤ ‖g xBar‖ + μg * ‖x - xBar‖ := by
  have hlip : ‖g x - g xBar‖ ≤ μg * ‖x - xBar‖ := hg.2 x hx xBar hxBar
  calc ‖g x‖ = ‖(g x - g xBar) + g xBar‖ := by rw [sub_add_cancel]
    _ ≤ ‖g x - g xBar‖ + ‖g xBar‖ := norm_add_le _ _
    _ ≤ μg * ‖x - xBar‖ + ‖g xBar‖ := add_le_add hlip le_rfl
    _ = ‖g xBar‖ + μg * ‖x - xBar‖ := add_comm _ _

/-- Steady-state equilibrium relation `\eqref{eq:SSconfiguration}` for reference `r`. -/
@[expose] def IsSteadyStatePair {n q m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin m))
    (r : EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin q)) : Prop :=
  xBar = f xBar + (g xBar).toEuclideanLin uBar ∧ r = h xBar uBar

/-- Characterization of `IsSteadyStatePair`. -/
@[simp]
theorem isSteadyStatePair_iff {n q m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin m)}
    {r : EuclideanSpace ℝ (Fin m)}
    {xBar : EuclideanSpace ℝ (Fin n)} {uBar : EuclideanSpace ℝ (Fin q)} :
    IsSteadyStatePair f g h r xBar uBar ↔
      xBar = f xBar + (g xBar).toEuclideanLin uBar ∧ r = h xBar uBar :=
  Iff.rfl

/-- A reference `r` is steady-state admissible in `𝕏` via `(xBar, uBar)` if
`IsSteadyStatePair f g h r xBar uBar` and `xBar ∈ 𝕏`. -/
@[expose] def IsAdmissibleRef {n q m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin m))
    (𝕏 : Set (EuclideanSpace ℝ (Fin n))) (r : EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin q)) : Prop :=
  IsSteadyStatePair f g h r xBar uBar ∧ xBar ∈ 𝕏

/-- Characterization of `IsAdmissibleRef`. -/
@[simp]
theorem isAdmissibleRef_iff {n q m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin m)}
    {𝕏 : Set (EuclideanSpace ℝ (Fin n))} {r : EuclideanSpace ℝ (Fin m)}
    {xBar : EuclideanSpace ℝ (Fin n)} {uBar : EuclideanSpace ℝ (Fin q)} :
    IsAdmissibleRef f g h 𝕏 r xBar uBar ↔
      (xBar = f xBar + (g xBar).toEuclideanLin uBar ∧ r = h xBar uBar) ∧ xBar ∈ 𝕏 :=
  Iff.rfl

/-- Lyapunov candidate function `V(x, r, P) = ‖x - xBar‖_P`. -/
@[expose] noncomputable def lyapunovV {n : ℕ}
    (x xBar : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  absWeightedNorm P (x - xBar)

/-- Definitional unfolding of `lyapunovV`. -/
theorem lyapunovV_def {n : ℕ}
    (x xBar : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ) :
    lyapunovV x xBar P = absWeightedNorm P (x - xBar) := rfl

/-- Nonnegativity of `lyapunovV`. -/
theorem lyapunovV_nonneg {n : ℕ}
    (x xBar : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ lyapunovV x xBar P :=
  absWeightedNorm_nonneg P (x - xBar)

/-- One-step-ahead linearized prediction `x⁺ = A(x) x + B(x) u` (`\eqref{eq:Constraint1}`). -/
@[expose] noncomputable def oneStepState {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin n) :=
  (linearizedA f x).toEuclideanLin x + (g x).toEuclideanLin u

/-- Definitional unfolding of `oneStepState`. -/
theorem oneStepState_def {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin q)) :
    oneStepState f g x u = (linearizedA f x).toEuclideanLin x + (g x).toEuclideanLin u := rfl

/-- Difference between the true nonlinear step `closedLoopStep` and the linearized prediction
`oneStepState` equals the linearization remainder `f(x) - (fderiv ℝ f x) x`. -/
theorem closedLoopStep_sub_oneStepState {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin q)) :
    closedLoopStep f g x u - oneStepState f g x u =
      f x - (linearizedA f x).toEuclideanLin x := by
  rw [closedLoopStep_def, oneStepState_def]
  abel

/-- Objective function `J(x, r, u, P)` of `\eqref{eq:OptimizationProblemMain}`. -/
@[expose] noncomputable def oneStepCost {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin q) (Fin q) ℝ)
    (x xBar : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin q)) (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  absWeightedNorm Qx (oneStepState f g x u - xBar) ^ 2 +
    absWeightedNorm Qu (u - uBar) ^ 2 +
    lyapunovV x xBar P ^ 2

/-- Definitional unfolding of `oneStepCost`. -/
theorem oneStepCost_def {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin q) (Fin q) ℝ)
    (x xBar : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin q)) (P : Matrix (Fin n) (Fin n) ℝ) :
    oneStepCost f g Qx Qu x xBar uBar u P =
      absWeightedNorm Qx (oneStepState f g x u - xBar) ^ 2 +
        absWeightedNorm Qu (u - uBar) ^ 2 +
        lyapunovV x xBar P ^ 2 := rfl

/-- Nonnegativity of `oneStepCost`. -/
theorem oneStepCost_nonneg {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin q) (Fin q) ℝ)
    (x xBar : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin q)) (P : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ oneStepCost f g Qx Qu x xBar uBar u P := by
  rw [oneStepCost_def]
  positivity

/-- Feasibility predicate for `\eqref{eq:Constraint2}` and `\eqref{eq:Constraint3}`:
`P ≻ 0` and `V(x⁺, r, P) - V(x, r, P) ≤ -θ ‖x - xBar‖`. -/
@[expose] def IsOneStepFeasible {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (θ : ℝ) (x xBar : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin q)) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.PosDef ∧
    lyapunovV (oneStepState f g x u) xBar P - lyapunovV x xBar P ≤ -θ * ‖x - xBar‖

/-- Characterization of `IsOneStepFeasible`. -/
@[simp]
theorem isOneStepFeasible_iff {n q : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ}
    {θ : ℝ} {x xBar : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin q)} {P : Matrix (Fin n) (Fin n) ℝ} :
    IsOneStepFeasible f g θ x xBar u P ↔
      P.PosDef ∧
        lyapunovV (oneStepState f g x u) xBar P - lyapunovV x xBar P ≤ -θ * ‖x - xBar‖ :=
  Iff.rfl

/-- Global optimality of `(uStar, PStar)` for `\eqref{eq:OptimizationProblemMain}` over all
feasible `(u, P)` with `P ≻ 0`. -/
@[expose] def IsOneStepOptimal {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin q) (Fin q) ℝ)
    (θ : ℝ) (x xBar : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin q))
    (uStar : EuclideanSpace ℝ (Fin q)) (PStar : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsOneStepFeasible f g θ x xBar uStar PStar ∧
    ∀ u P, IsOneStepFeasible f g θ x xBar u P →
      oneStepCost f g Qx Qu x xBar uBar uStar PStar ≤ oneStepCost f g Qx Qu x xBar uBar u P

/-- Characterization of `IsOneStepOptimal`. -/
@[simp]
theorem isOneStepOptimal_iff {n q : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ}
    {Qx : Matrix (Fin n) (Fin n) ℝ} {Qu : Matrix (Fin q) (Fin q) ℝ}
    {θ : ℝ} {x xBar : EuclideanSpace ℝ (Fin n)} {uBar : EuclideanSpace ℝ (Fin q)}
    {uStar : EuclideanSpace ℝ (Fin q)} {PStar : Matrix (Fin n) (Fin n) ℝ} :
    IsOneStepOptimal f g Qx Qu θ x xBar uBar uStar PStar ↔
      IsOneStepFeasible f g θ x xBar uStar PStar ∧
        ∀ u P, IsOneStepFeasible f g θ x xBar u P →
          oneStepCost f g Qx Qu x xBar uBar uStar PStar ≤ oneStepCost f g Qx Qu x xBar uBar u P :=
  Iff.rfl

/-- Restricted optimality of `(uStar, PStar)` over `P ∈ PSet` (for example the lower-bounded
positive-definite cone `PSet = {P | eps • 1 ≤ P}`). -/
@[expose] def IsOneStepOptimalOn {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin q) (Fin q) ℝ)
    (θ : ℝ) (PSet : Set (Matrix (Fin n) (Fin n) ℝ))
    (x xBar : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin q))
    (uStar : EuclideanSpace ℝ (Fin q)) (PStar : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  PStar ∈ PSet ∧ IsOneStepFeasible f g θ x xBar uStar PStar ∧
    ∀ u P, P ∈ PSet → IsOneStepFeasible f g θ x xBar u P →
      oneStepCost f g Qx Qu x xBar uBar uStar PStar ≤ oneStepCost f g Qx Qu x xBar uBar u P

/-- Characterization of `IsOneStepOptimalOn`. -/
@[simp]
theorem isOneStepOptimalOn_iff {n q : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ}
    {Qx : Matrix (Fin n) (Fin n) ℝ} {Qu : Matrix (Fin q) (Fin q) ℝ}
    {θ : ℝ} {PSet : Set (Matrix (Fin n) (Fin n) ℝ)}
    {x xBar : EuclideanSpace ℝ (Fin n)} {uBar : EuclideanSpace ℝ (Fin q)}
    {uStar : EuclideanSpace ℝ (Fin q)} {PStar : Matrix (Fin n) (Fin n) ℝ} :
    IsOneStepOptimalOn f g Qx Qu θ PSet x xBar uBar uStar PStar ↔
      PStar ∈ PSet ∧ IsOneStepFeasible f g θ x xBar uStar PStar ∧
        ∀ u P, P ∈ PSet → IsOneStepFeasible f g θ x xBar u P →
          oneStepCost f g Qx Qu x xBar uBar uStar PStar ≤
            oneStepCost f g Qx Qu x xBar uBar u P :=
  Iff.rfl

end ProblemSetting

/-! ### Discrete-Time Affine Contraction Recurrence -/

section AffineContraction

/-- Explicit geometric bound for sequences satisfying `v (t + 1) ≤ ρ * v t + α` with
`0 ≤ ρ < 1`:
`v t ≤ ρ ^ t * v 0 + (α / (1 - ρ)) * (1 - ρ ^ t)`. -/
theorem affine_seq_bound {v : ℕ → ℝ} {ρ α : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hstep : ∀ t, v (t + 1) ≤ ρ * v t + α) :
    ∀ t : ℕ, v t ≤ ρ ^ t * v 0 + (α / (1 - ρ)) * (1 - ρ ^ t) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have hmul : ρ * v t ≤ ρ * (ρ ^ t * v 0 + (α / (1 - ρ)) * (1 - ρ ^ t)) :=
      mul_le_mul_of_nonneg_left ih hρ0
    have halg : ρ * (ρ ^ t * v 0 + (α / (1 - ρ)) * (1 - ρ ^ t)) + α =
        ρ ^ (t + 1) * v 0 + (α / (1 - ρ)) * (1 - ρ ^ (t + 1)) := by
      have hne : 1 - ρ ≠ 0 := h1ρ.ne'
      field_simp
      ring
    exact (hstep t).trans (by linarith)

/-- Sublevel invariance for `v (t + 1) ≤ ρ * v t + α`: if `0 ≤ ρ < 1`, `α / (1 - ρ) ≤ R`, and
`v t₀ ≤ R`, then `v (t₀ + k) ≤ R` for all `k`. -/
theorem affine_seq_sublevel_invariant {v : ℕ → ℝ} {ρ α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hR : α / (1 - ρ) ≤ R) (hstep : ∀ t, v (t + 1) ≤ ρ * v t + α)
    {t₀ : ℕ} (ht₀ : v t₀ ≤ R) :
    ∀ k : ℕ, v (t₀ + k) ≤ R := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hαR : ρ * R + α ≤ R := by
    have hmul : α ≤ R * (1 - ρ) := (div_le_iff₀ h1ρ).mp hR
    linarith
  intro k
  induction k with
  | zero => simpa using ht₀
  | succ k ih =>
    rw [← Nat.add_assoc]
    calc v (t₀ + k + 1) ≤ ρ * v (t₀ + k) + α := hstep (t₀ + k)
      _ ≤ ρ * R + α := add_le_add (mul_le_mul_of_nonneg_left ih hρ0) le_rfl
      _ ≤ R := hαR

/-- Global uniform upper bound from `affine_seq_bound`: for `0 ≤ ρ < 1`,
`v t ≤ max (v 0) (α / (1 - ρ))` for all `t`. -/
theorem affine_seq_le_max {v : ℕ → ℝ} {ρ α : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hstep : ∀ t, v (t + 1) ≤ ρ * v t + α) (t : ℕ) :
    v t ≤ max (v 0) (α / (1 - ρ)) := by
  have hpow0 : 0 ≤ ρ ^ t := pow_nonneg hρ0 t
  have hpow1 : ρ ^ t ≤ 1 := pow_le_one₀ hρ0 hρ1.le
  have hbound := affine_seq_bound hρ0 hρ1 hstep t
  have hm1 : v 0 ≤ max (v 0) (α / (1 - ρ)) := le_max_left _ _
  have hm2 : α / (1 - ρ) ≤ max (v 0) (α / (1 - ρ)) := le_max_right _ _
  calc v t ≤ ρ ^ t * v 0 + (α / (1 - ρ)) * (1 - ρ ^ t) := hbound
    _ ≤ ρ ^ t * max (v 0) (α / (1 - ρ)) + max (v 0) (α / (1 - ρ)) * (1 - ρ ^ t) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hm1 hpow0)
          (mul_le_mul_of_nonneg_right hm2 (sub_nonneg.mpr hpow1))
    _ = max (v 0) (α / (1 - ρ)) := by ring

/-- Eventual asymptotic convergence of `v t` into any `ε`-neighborhood of the fixed point
`α / (1 - ρ)`. -/
theorem affine_seq_eventually_le {v : ℕ → ℝ} {ρ α ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε : 0 < ε) (hstep : ∀ t, v (t + 1) ≤ ρ * v t + α) :
    ∀ᶠ t in atTop, v t ≤ α / (1 - ρ) + ε := by
  have hlim : Tendsto (fun t : ℕ ↦ ρ ^ t * v 0 + (α / (1 - ρ)) * (1 - ρ ^ t))
      atTop (𝓝 (0 * v 0 + (α / (1 - ρ)) * (1 - 0))) := by
    have hp : Tendsto (fun t : ℕ ↦ ρ ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    exact (hp.mul_const (v 0)).add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hp))
  have hev : ∀ᶠ t in atTop,
      ρ ^ t * v 0 + (α / (1 - ρ)) * (1 - ρ ^ t) ≤ α / (1 - ρ) + ε := by
    have hlt : 0 * v 0 + (α / (1 - ρ)) * (1 - 0) < α / (1 - ρ) + ε := by linarith
    filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with t ht
    exact ht.le
  filter_upwards [hev] with t ht
  exact (affine_seq_bound hρ0 hρ1 hstep t).trans ht

/-- When `1 ≤ c`, any nonnegative sequence satisfying `v (t + 1) ≤ v t + α - c * v t` enters
`[0, α]` in one step (`v (t + 1) ≤ α` for all `t`). -/
theorem affine_seq_one_step_of_ge_one {v : ℕ → ℝ} {c α : ℝ} (hc : 1 ≤ c)
    (hv : ∀ t, 0 ≤ v t) (hstep : ∀ t, v (t + 1) ≤ v t + α - c * v t) (t : ℕ) :
    v (t + 1) ≤ α := by
  have hle := hstep t
  have hmul : 0 ≤ (c - 1) * v t := mul_nonneg (sub_nonneg.mpr hc) (hv t)
  linarith

end AffineContraction

end Papers.arxiv_2501_17333
