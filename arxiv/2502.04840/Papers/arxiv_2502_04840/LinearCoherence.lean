module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Otto, Jannis Kurtz, S. Ilker Birbil,
   "Coherent Local Explanations for Mathematical Optimization", arXiv:2502.04840,
   https://arxiv.org/abs/2502.04840. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2502_04840.Coherence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Guaranteed Objective Coherence in the Linear Case, Applications, and Stability Indices

Formalizes the guaranteed objective coherence theorem for independent weighted least-squares
linear predictors under a fixed linear objective, the two-variable linear programming
feasibility-incoherence example from Section 1, the parametric shortest path and capacitated
vehicle routing formulations from Appendix A.1, and the feature stability index from Appendix A.3
of Otto, Kurtz, and Birbil (`arXiv:2502.04840`).

## Main declarations

* `weightedLeastSquaresObj`, `designMatrix`, `weightMatrix`, `weightedGramMatrix`,
  `wlsEstimator`: weighted least-squares regression objective, design/weight matrices, Gram
  matrix $\Theta^\top W \Theta$, and closed-form estimator
  $(\Theta^\top W \Theta)^{-1} \Theta^\top W y$.
* `wlsEstimator_isMinOn`, `wlsEstimator_unique_minimizer`: global optimality and uniqueness of the
  weighted least-squares estimator when $\Theta^\top W \Theta$ is invertible and $w^i \ge 0$.
* `provably_coherent_weights`, `provably_coherent`: guaranteed objective coherence
  $f(g_x(\theta; \beta^*); \theta) = g_f(\theta; \beta^*)$ for all $\theta$ when the objective
  $f(x; \theta) = \hat{c}^\top x$ is fixed and linear.
* `introProblem`, `introLinearSurrogate_isObjectiveCoherent`,
  `introLinearSurrogate_not_isFeasibilityCoherent`, `introProblem_optimal_at_nominal`: Section 1
  two-variable linear programming example demonstrating feasibility incoherence despite objective
  coherence.
* `SPPInstance`, `sppConstraintViolation`, `convexOn_sppCoherenceRegularizer`: parametric shortest
  path problem (`eqn:SPP-theta-app`) and convexity of its CLEMO coherence regularizer.
* `CVRPInstance`, `cvrpMTZFeasible`: Miller–Tucker–Zemlin formulation of the capacitated vehicle
  routing problem (`eqn:CVRP-app`), together with counterexamples documenting printed index typos.
* `concordance`, `kFSI`, `fsi`: $(k, j)$-concordance and feature stability indices (`sec:KP_app`).

## Source correspondence

* Section 1 (`sec:Introduction`): two-variable linear programming example (lines 134–148).
* Section 3 (`sec:Methodology`): guaranteed objective coherence in the linear case (lines 299–307).
* Appendix A.1 (`sec:app`): parametric shortest path (`eqn:SPP-theta-app`) and CVRP-MTZ
  (`eqn:CVRP-app`).
* Appendix A.3 (`sec:app3`): Theorem (`thm:provably_coherent`).
* Appendix A.4 (`sec:KP_app`): $(k, j)$-concordance and feature stability index (`FSI`).

## Formalization Notes

Appendix A.1 (`eqn:CVRP-app`) contains two typographical discrepancies in `arXiv:2502.04840`:
(1) the Miller–Tucker–Zemlin inequality is printed as $u_j - u_j + M x_{jk} \le M - d_k$ instead of
$u_j - u_k + M x_{jk} \le M - d_k$, and (2) the depot degree constraints are printed with index $1$
($x_{1k}, x_{j1}$) instead of depot index $0$ ($x_{0k}, x_{j0}$). Both discrepancies are formally
demonstrated by `cvrp_printed_mtz_forbids_client_arcs` and `cvrp_printed_depot_index_infeasible`.
-/

@[expose] public section

namespace Papers.arxiv_2502_04840

open scoped Matrix

/-! ### Weighted Least Squares and Guaranteed Objective Coherence -/

/-- Weighted least-squares objective $\sum_{i \in I} w^i (y_i - \beta^\top \theta^i)^2$. -/
def weightedLeastSquaresObj {I D : Type*} [Fintype I] [Fintype D]
    (θs : I → (D → ℝ)) (w : I → ℝ) (y : I → ℝ) (β : D → ℝ) : ℝ :=
  ∑ i : I, w i * (y i - β ⬝ᵥ θs i) ^ 2

/-- Sample design matrix $\Theta \in \mathbb{R}^{I \times D}$ whose $i$-th row is $\theta^i$. -/
def designMatrix {I D : Type*} (θs : I → (D → ℝ)) : Matrix I D ℝ :=
  Matrix.of θs

/-- Diagonal sample weight matrix $W = \mathrm{diag}(w) \in \mathbb{R}^{I \times I}$. -/
def weightMatrix {I : Type*} [DecidableEq I] (w : I → ℝ) : Matrix I I ℝ :=
  Matrix.diagonal w

/-- Weighted Gram matrix $\Theta^\top W \Theta \in \mathbb{R}^{D \times D}$. -/
def weightedGramMatrix {I D : Type*} [Fintype I] [DecidableEq I]
    (θs : I → (D → ℝ)) (w : I → ℝ) : Matrix D D ℝ :=
  (designMatrix θs)ᵀ * weightMatrix w * designMatrix θs

/-- Closed-form weighted least-squares estimator
$\beta^*(y) = (\Theta^\top W \Theta)^{-1} \Theta^\top W y$. -/
noncomputable def wlsEstimator {I D : Type*} [Fintype I] [DecidableEq I]
    [Fintype D] [DecidableEq D]
    (θs : I → (D → ℝ)) (w : I → ℝ) (y : I → ℝ) : D → ℝ :=
  (weightedGramMatrix θs w)⁻¹ *ᵥ ((designMatrix θs)ᵀ *ᵥ (weightMatrix w *ᵥ y))

private lemma designMatrix_mulVec_apply {I D : Type*} [Fintype D]
    (θs : I → (D → ℝ)) (β : D → ℝ) (i : I) :
    (designMatrix θs *ᵥ β) i = β ⬝ᵥ θs i := by
  simp [designMatrix, Matrix.mulVec, dotProduct, mul_comm]

private lemma designMatrix_transpose_mulVec_apply {I D : Type*} [Fintype I]
    (θs : I → (D → ℝ)) (z : I → ℝ) (d : D) :
    ((designMatrix θs)ᵀ *ᵥ z) d = ∑ i : I, z i * θs i d := by
  simp [designMatrix, Matrix.mulVec, dotProduct, mul_comm]

private lemma weightMatrix_mulVec_apply {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (z : I → ℝ) (i : I) :
    (weightMatrix w *ᵥ z) i = w i * z i := by
  simp [weightMatrix, Matrix.mulVec_diagonal]

private lemma weightedGramMatrix_mulVec_apply {I D : Type*} [Fintype I] [DecidableEq I]
    [Fintype D] (θs : I → (D → ℝ)) (w : I → ℝ) (β : D → ℝ) (d : D) :
    (weightedGramMatrix θs w *ᵥ β) d = ∑ i : I, w i * (β ⬝ᵥ θs i) * θs i d := by
  rw [weightedGramMatrix, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [designMatrix_transpose_mulVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightMatrix_mulVec_apply, designMatrix_mulVec_apply]

private lemma dotProduct_weightedGramMatrix_mulVec {I D : Type*} [Fintype I] [DecidableEq I]
    [Fintype D] (θs : I → (D → ℝ)) (w : I → ℝ) (δ β : D → ℝ) :
    δ ⬝ᵥ (weightedGramMatrix θs w *ᵥ β) =
      ∑ i : I, w i * (β ⬝ᵥ θs i) * (δ ⬝ᵥ θs i) := by
  simp only [dotProduct, weightedGramMatrix_mulVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring

private lemma dotProduct_transpose_weight_mulVec {I D : Type*} [Fintype I] [DecidableEq I]
    [Fintype D] (θs : I → (D → ℝ)) (w : I → ℝ) (y : I → ℝ) (δ : D → ℝ) :
    δ ⬝ᵥ ((designMatrix θs)ᵀ *ᵥ (weightMatrix w *ᵥ y)) =
      ∑ i : I, w i * y i * (δ ⬝ᵥ θs i) := by
  simp only [dotProduct, designMatrix_transpose_mulVec_apply, weightMatrix_mulVec_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring

/-- Normal equations satisfied by the closed-form weighted least-squares estimator when
$\Theta^\top W \Theta$ is invertible. -/
theorem wlsEstimator_normal_eq {I D : Type*} [Fintype I] [DecidableEq I]
    [Fintype D] [DecidableEq D]
    (θs : I → (D → ℝ)) (w : I → ℝ) (y : I → ℝ)
    (hG : IsUnit (weightedGramMatrix θs w).det) :
    weightedGramMatrix θs w *ᵥ wlsEstimator θs w y =
      (designMatrix θs)ᵀ *ᵥ (weightMatrix w *ᵥ y) := by
  unfold wlsEstimator
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]

/-- Residual orthogonality for the weighted least-squares estimator: for every direction $\delta$,
$\sum_i w^i (y_i - (\beta^*(y))^\top \theta^i)(\delta^\top \theta^i) = 0$. -/
theorem wlsEstimator_residual_orthogonal {I D : Type*} [Fintype I] [DecidableEq I]
    [Fintype D] [DecidableEq D]
    (θs : I → (D → ℝ)) (w : I → ℝ) (y : I → ℝ)
    (hG : IsUnit (weightedGramMatrix θs w).det) (δ : D → ℝ) :
    ∑ i : I, w i * (y i - wlsEstimator θs w y ⬝ᵥ θs i) * (δ ⬝ᵥ θs i) = 0 := by
  have hnorm := congrArg (fun v ↦ δ ⬝ᵥ v) (wlsEstimator_normal_eq θs w y hG)
  rw [dotProduct_weightedGramMatrix_mulVec, dotProduct_transpose_weight_mulVec] at hnorm
  have hsub :
      ∑ i : I, w i * (y i - wlsEstimator θs w y ⬝ᵥ θs i) * (δ ⬝ᵥ θs i) =
        (∑ i : I, w i * y i * (δ ⬝ᵥ θs i)) -
          (∑ i : I, w i * (wlsEstimator θs w y ⬝ᵥ θs i) * (δ ⬝ᵥ θs i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsub, hnorm, sub_self]

/-- Exact quadratic decomposition of the weighted least-squares objective around the estimator
$\beta^*(y)$. -/
theorem wls_objective_sub_minimizer {I D : Type*} [Fintype I] [DecidableEq I]
    [Fintype D] [DecidableEq D]
    (θs : I → (D → ℝ)) (w : I → ℝ) (y : I → ℝ)
    (hG : IsUnit (weightedGramMatrix θs w).det) (β : D → ℝ) :
    weightedLeastSquaresObj θs w y β =
      weightedLeastSquaresObj θs w y (wlsEstimator θs w y) +
        ∑ i : I, w i * ((β - wlsEstimator θs w y) ⬝ᵥ θs i) ^ 2 := by
  let βStar := wlsEstimator θs w y
  let δ := β - βStar
  have horth := wlsEstimator_residual_orthogonal θs w y hG δ
  unfold weightedLeastSquaresObj
  have hexpand : ∀ i : I,
      w i * (y i - β ⬝ᵥ θs i) ^ 2 =
        w i * (y i - βStar ⬝ᵥ θs i) ^ 2 + w i * (δ ⬝ᵥ θs i) ^ 2 -
          2 * (w i * (y i - βStar ⬝ᵥ θs i) * (δ ⬝ᵥ θs i)) := by
    intro i
    have hdot : β ⬝ᵥ θs i = βStar ⬝ᵥ θs i + δ ⬝ᵥ θs i := by
      simp [δ, sub_dotProduct]
    rw [hdot]
    ring
  calc
    ∑ i : I, w i * (y i - β ⬝ᵥ θs i) ^ 2
      = ∑ i : I, (w i * (y i - βStar ⬝ᵥ θs i) ^ 2 + w i * (δ ⬝ᵥ θs i) ^ 2 -
          2 * (w i * (y i - βStar ⬝ᵥ θs i) * (δ ⬝ᵥ θs i))) :=
        Finset.sum_congr rfl fun i _ ↦ hexpand i
    _ = (∑ i : I, w i * (y i - βStar ⬝ᵥ θs i) ^ 2) +
          (∑ i : I, w i * (δ ⬝ᵥ θs i) ^ 2) -
          2 * (∑ i : I, w i * (y i - βStar ⬝ᵥ θs i) * (δ ⬝ᵥ θs i)) := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = weightedLeastSquaresObj θs w y βStar + ∑ i : I, w i * (δ ⬝ᵥ θs i) ^ 2 := by
        rw [horth]
        simp [weightedLeastSquaresObj, βStar]

/-- Global optimality of $\beta^*(y)$ for the weighted least-squares problem when $w^i \ge 0$
and $\Theta^\top W \Theta$ is invertible. -/
theorem wlsEstimator_isMinOn {I D : Type*} [Fintype I] [DecidableEq I]
    [Fintype D] [DecidableEq D]
    (θs : I → (D → ℝ)) (w : I → ℝ) (hw : ∀ i : I, 0 ≤ w i) (y : I → ℝ)
    (hG : IsUnit (weightedGramMatrix θs w).det) :
    IsMinOn (weightedLeastSquaresObj θs w y) Set.univ (wlsEstimator θs w y) := by
  intro β _
  change weightedLeastSquaresObj θs w y (wlsEstimator θs w y) ≤
    weightedLeastSquaresObj θs w y β
  rw [wls_objective_sub_minimizer θs w y hG β]
  have hnonneg : 0 ≤ ∑ i : I, w i * ((β - wlsEstimator θs w y) ⬝ᵥ θs i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
  linarith

/-- Uniqueness of the weighted least-squares minimizer $\beta^*(y)$ when $w^i \ge 0$ and
$\Theta^\top W \Theta$ is invertible. -/
theorem wlsEstimator_unique_minimizer {I D : Type*} [Fintype I] [DecidableEq I]
    [Fintype D] [DecidableEq D]
    (θs : I → (D → ℝ)) (w : I → ℝ) (hw : ∀ i : I, 0 ≤ w i) (y : I → ℝ)
    (hG : IsUnit (weightedGramMatrix θs w).det) {β : D → ℝ}
    (hmin : weightedLeastSquaresObj θs w y β ≤
      weightedLeastSquaresObj θs w y (wlsEstimator θs w y)) :
    β = wlsEstimator θs w y := by
  rw [wls_objective_sub_minimizer θs w y hG β] at hmin
  let δ := β - wlsEstimator θs w y
  have hsum_le : ∑ i : I, w i * (δ ⬝ᵥ θs i) ^ 2 ≤ 0 := by linarith
  have hsum_eq : ∑ i : I, w i * (δ ⬝ᵥ θs i) ^ 2 = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)] at hsum_eq
  have hgram_zero : weightedGramMatrix θs w *ᵥ δ = 0 := by
    ext d
    rw [weightedGramMatrix_mulVec_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := hsum_eq i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hwi | hsq
    · simp [hwi]
    · have hdot : δ ⬝ᵥ θs i = 0 := sq_eq_zero_iff.mp hsq
      simp [hdot]
  have hδ : δ = 0 := by
    calc
      δ = (1 : Matrix D D ℝ) *ᵥ δ := (Matrix.one_mulVec δ).symm
      _ = ((weightedGramMatrix θs w)⁻¹ * weightedGramMatrix θs w) *ᵥ δ := by
        rw [Matrix.nonsing_inv_mul _ hG]
      _ = (weightedGramMatrix θs w)⁻¹ *ᵥ (weightedGramMatrix θs w *ᵥ δ) := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hgram_zero, Matrix.mulVec_zero]
  exact sub_eq_zero.mp hδ

/-- Linearity of the weighted least-squares estimator in the target vector $y$. -/
theorem wlsEstimator_linear {I J D : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype D] [DecidableEq D]
    (θs : I → (D → ℝ)) (w : I → ℝ) (c : J → ℝ) (yVar : J → (I → ℝ)) :
    wlsEstimator θs w (∑ j : J, c j • yVar j) =
      ∑ j : J, c j • wlsEstimator θs w (yVar j) := by
  unfold wlsEstimator
  rw [Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- **Guaranteed Objective Coherence in the Linear Case**: when the objective function
$f(x; \theta) = \hat{c}^\top x$ is fixed and linear and the weighted Gram matrix
$\Theta^\top W \Theta$ is invertible, the independent weighted least-squares estimators satisfy
$\beta_f^* = \sum_{j \in J} \hat{c}_j \beta_{x_j}^*$. -/
theorem provably_coherent_weights {I J D : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype D] [DecidableEq D]
    (θs : I → (D → ℝ)) (w : I → ℝ) (cHat : J → ℝ) (xSample : I → (J → ℝ)) :
    let yObj : I → ℝ := fun i ↦ cHat ⬝ᵥ xSample i
    let yVar : J → (I → ℝ) := fun j i ↦ xSample i j
    wlsEstimator θs w yObj = ∑ j : J, cHat j • wlsEstimator θs w (yVar j) := by
  intro yObj yVar
  have hy : yObj = ∑ j : J, cHat j • yVar j := by
    ext i
    simp [yObj, yVar, dotProduct, Finset.sum_apply]
  rw [hy]
  exact wlsEstimator_linear θs w cHat yVar

/-- **Guaranteed Objective Coherence for All Parameters**: under a fixed linear objective
$f(x; \theta) = \hat{c}^\top x$ and invertible weighted Gram matrix $\Theta^\top W \Theta$, the
linear surrogate built from the independent weighted least-squares estimators satisfies the
objective coherence condition $f(g_x(\theta; \beta^*); \theta) = g_f(\theta; \beta^*)$ for every
parameter vector $\theta \in \mathbb{R}^D$. -/
theorem provably_coherent {I J D : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype D] [DecidableEq D]
    (θs : I → (D → ℝ)) (w : I → ℝ) (cHat : J → ℝ) (xSample : I → (J → ℝ))
    (θ : D → ℝ) :
    let yObj : I → ℝ := fun i ↦ cHat ⬝ᵥ xSample i
    let yVar : J → (I → ℝ) := fun j i ↦ xSample i j
    let βStar : LinearSurrogateParams J D :=
      (wlsEstimator θs w yObj, fun j ↦ wlsEstimator θs w (yVar j))
    IsObjectiveCoherent (fun x _ ↦ cHat ⬝ᵥ x) (linearSurrogate βStar) θ := by
  intro yObj yVar βStar
  dsimp only [βStar]
  rw [isObjectiveCoherent_iff, linearSurrogate_predObj,
    provably_coherent_weights θs w cHat xSample]
  simp only [linearSurrogate_predVar, dotProduct, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### Section 1 Counterexample: Objective Coherence Without Feasibility Coherence -/

/-- The parameterized two-variable linear program from Section 1:
$\min \{-(x_1 + x_2) \mid 4 x_1 + a_{12} x_2 \le 10, \; x_1 \ge 0, \; x_2 \ge 0\}$
(equivalently $\max \{x_1 + x_2\}$). -/
def introProblem : OptimizationProblem (Fin 2) (Fin 1 → ℝ) where
  objective x _ := -(x 0 + x 1)
  feasibleSet a := {x : Fin 2 → ℝ | 4 * x 0 + a 0 * x 1 ≤ 10 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1}

/-- Nominal parameter $a_{12} = 4.1$ in the Section 1 example. -/
noncomputable def introNominalParam : Fin 1 → ℝ := fun _ ↦ (41 : ℝ) / 10

/-- Independent linear surrogate predictors $x_1^*(a_{12}) = 0.11 a_{12}$,
$x_2^*(a_{12}) = 0.59 a_{12}$, and $f^*(a_{12}) = -0.70 a_{12}$. -/
noncomputable def introLinearParams : LinearSurrogateParams (Fin 2) (Fin 1) :=
  (fun _ ↦ -(7 : ℝ) / 10,
    fun j _ ↦ if j = 0 then (11 : ℝ) / 100 else (59 : ℝ) / 100)

/-- The Section 1 linear surrogate is objective-coherent for all parameter values $a_{12}$. -/
theorem introLinearSurrogate_isObjectiveCoherent (a : Fin 1 → ℝ) :
    IsObjectiveCoherent introProblem.objective (linearSurrogate introLinearParams) a := by
  rw [isObjectiveCoherent_iff]
  simp [introProblem, introLinearParams, dotProduct]
  ring

/-- At the nominal parameter $a_{12} = 4.1$, the Section 1 linear surrogate predicts
$4 x_1^* + 4.1 x_2^* = 11.7219 > 10$ and therefore violates feasibility coherence. -/
theorem introLinearSurrogate_not_isFeasibilityCoherent :
    ¬ IsFeasibilityCoherent introProblem.feasibleSet
        (linearSurrogate introLinearParams) introNominalParam := by
  rw [isFeasibilityCoherent_iff]
  simp only [introProblem, introLinearParams, introNominalParam, linearSurrogate_predVar,
    Set.mem_ofPred_eq, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, ↓reduceIte, one_ne_zero]
  norm_num

/-- At $a_{12} = 4.1$, the point $x^* = (2.5, 0)$ is feasible and achieves the global minimum
objective value $-2.5$ (i.e., maximum $x_1 + x_2 = 2.5$). -/
theorem introProblem_optimal_at_nominal :
    let xStar : Fin 2 → ℝ := ![5 / 2, 0]
    xStar ∈ introProblem.feasibleSet introNominalParam ∧
      ∀ x ∈ introProblem.feasibleSet introNominalParam,
        introProblem.objective xStar introNominalParam ≤
          introProblem.objective x introNominalParam := by
  intro xStar
  refine ⟨?_, ?_⟩
  · simp [xStar, introProblem, introNominalParam]
    norm_num
  · intro x hx
    simp only [introProblem, introNominalParam, Set.mem_ofPred_eq] at hx
    simp only [xStar, introProblem, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith

/-! ### Appendix A.1 Optimization Formulations and Appendix A.3 Stability Index -/

/-- Parametric shortest path problem $\mathrm{SPP}$-$\theta$ on a directed graph $(V, E)$ with
baseline costs $c$, perturbation costs $\tilde{c}$, source $s$, and sink $t$. -/
structure SPPInstance (V E : Type*) where
  /-- Tail vertex of each directed edge. -/
  src : E → V
  /-- Head vertex of each directed edge. -/
  dst : E → V
  /-- Source vertex $s$. -/
  source : V
  /-- Terminal vertex $t$. -/
  sink : V
  /-- Nominal edge costs $c$. -/
  baseCost : E → ℝ
  /-- Perturbation edge costs $\tilde{c}$. -/
  pertCost : E → ℝ

/-- Parametric shortest path linear objective $\sum_{e \in E} (c_e + \theta \tilde{c}_e) x_e$. -/
def sppObjective {V E : Type*} [Fintype E]
    (inst : SPPInstance V E) (x : E → ℝ) (θ : Fin 1 → ℝ) : ℝ :=
  ∑ e : E, (inst.baseCost e + θ 0 * inst.pertCost e) * x e

/-- Net flow out of vertex $v$ for edge vector $x : E \to \mathbb{R}$. -/
def sppNetOutflow {V E : Type*} [Fintype E] [DecidableEq V]
    (inst : SPPInstance V E) (x : E → ℝ) (v : V) : ℝ :=
  (∑ e : E, if inst.src e = v then x e else 0) -
    (∑ e : E, if inst.dst e = v then x e else 0)

/-- Required net outflow at vertex $v$: $+1$ at source, $-1$ at sink, $0$ otherwise
(for $s \neq t$). -/
def sppFlowSupply {V E : Type*} [DecidableEq V]
    (inst : SPPInstance V E) (v : V) : ℝ :=
  if v = inst.source then 1 else if v = inst.sink then -1 else 0

/-- LP relaxation constraint-violation penalty for $\mathrm{SPP}$-$\theta$, summing upper and lower
violations of flow conservation at every vertex and box bounds $0 \le x_e \le 1$. -/
def sppConstraintViolation {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (inst : SPPInstance V E) (x : E → ℝ) (_ : Fin 1 → ℝ) : ℝ :=
  (∑ v : V,
    (max 0 (sppNetOutflow inst x v - sppFlowSupply inst v) +
      max 0 (sppFlowSupply inst v - sppNetOutflow inst x v))) +
  (∑ e : E, (max 0 (-x e) + max 0 (x e - 1)))

private lemma convexOn_add_fun' {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {f g : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) :
    ConvexOn ℝ Set.univ (fun x : E ↦ f x + g x) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have h1 := hf.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have h2 := hg.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at h1 h2 ⊢
    linarith⟩

private lemma convexOn_finset_sum' {E ι : Type*} [AddCommMonoid E] [SMul ℝ E]
    (s : Finset ι) {g : ι → E → ℝ} (hg : ∀ i ∈ s, ConvexOn ℝ Set.univ (g i)) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (convexOn_const (0 : ℝ) convex_univ : ConvexOn ℝ Set.univ (fun _ : E ↦ (0 : ℝ)))
  | @insert a s ha ih =>
    have ha' : ConvexOn ℝ Set.univ (g a) := hg a (Finset.mem_insert_self a s)
    have hs' : ConvexOn ℝ Set.univ (fun x : E ↦ ∑ i ∈ s, g i x) :=
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using convexOn_add_fun' ha' hs'

private lemma convexOn_max_zero_affine {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (φ : E → ℝ) (hφ : ∀ (x y : E) (a b : ℝ), φ (a • x + b • y) = a * φ x + b * φ y)
    (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : E ↦ max 0 (φ x + c)) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have hlin := hφ x y a b
    simp only [smul_eq_mul]
    refine max_le ?_ ?_
    · exact add_nonneg (mul_nonneg ha (le_max_left 0 _)) (mul_nonneg hb (le_max_left 0 _))
    · have hx : φ x + c ≤ max 0 (φ x + c) := le_max_right 0 _
      have hy : φ y + c ≤ max 0 (φ y + c) := le_max_right 0 _
      have h2 : φ (a • x + b • y) + c = a * (φ x + c) + b * (φ y + c) := by
        rw [hlin]
        calc
          a * φ x + b * φ y + c = a * φ x + b * φ y + (a + b) * c := by rw [hab, one_mul]
          _ = a * (φ x + c) + b * (φ y + c) := by ring
      rw [h2]
      nlinarith⟩

private lemma sppNetOutflow_linear {V E : Type*} [Fintype E] [DecidableEq V]
    (inst : SPPInstance V E) (v : V) (x y : E → ℝ) (a b : ℝ) :
    sppNetOutflow inst (a • x + b • y) v =
      a * sppNetOutflow inst x v + b * sppNetOutflow inst y v := by
  unfold sppNetOutflow
  have hs1 : (∑ e : E, if inst.src e = v then (a • x + b • y) e else 0) =
      a * (∑ e : E, if inst.src e = v then x e else 0) +
        b * (∑ e : E, if inst.src e = v then y e else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hs2 : (∑ e : E, if inst.dst e = v then (a • x + b • y) e else 0) =
      a * (∑ e : E, if inst.dst e = v then x e else 0) +
        b * (∑ e : E, if inst.dst e = v then y e else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hs1, hs2]
  ring

/-- Convexity of the CLEMO coherence regularizer for the parametric shortest path LP relaxation
as a consequence of `convexOn_coherenceRegularizer`. -/
theorem convexOn_sppCoherenceRegularizer {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (inst : SPPInstance V E) {lamC1 lamC2 : ℝ} (hlam1 : 0 ≤ lamC1) (hlam2 : 0 ≤ lamC2)
    (θ : Fin 1 → ℝ) :
    ConvexOn ℝ Set.univ
      (fun β : LinearSurrogateParams E (Fin 1) ↦
        coherenceRegularizer (sppObjective inst) (sppConstraintViolation inst)
          lamC1 lamC2 (linearSurrogate β) θ) := by
  refine convexOn_coherenceRegularizer (sppObjective inst) (sppConstraintViolation inst)
    hlam1 hlam2 θ ?_ ?_
  · refine ⟨
      { toFun := fun x ↦ sppObjective inst x θ
        linear :=
          { toFun := fun x ↦ sppObjective inst x θ
            map_add' := fun x y ↦ by
              simp [sppObjective, mul_add, Finset.sum_add_distrib]
            map_smul' := fun r x ↦ by
              simp only [sppObjective, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ ↦ by ring }
        map_vadd' := fun p v ↦ by
          simp [sppObjective, mul_add, Finset.sum_add_distrib, add_comm] },
      fun _ ↦ rfl⟩
  · have hv : ∀ v ∈ (Finset.univ : Finset V),
        ConvexOn ℝ Set.univ
          (fun x : E → ℝ ↦
            max 0 (sppNetOutflow inst x v - sppFlowSupply inst v) +
              max 0 (sppFlowSupply inst v - sppNetOutflow inst x v)) := by
      intro v _
      have hc1 : ConvexOn ℝ Set.univ
          (fun x : E → ℝ ↦ max 0 (sppNetOutflow inst x v - sppFlowSupply inst v)) := by
        simpa [sub_eq_add_neg] using
          convexOn_max_zero_affine (fun x ↦ sppNetOutflow inst x v)
            (sppNetOutflow_linear inst v) (-sppFlowSupply inst v)
      have hc2 : ConvexOn ℝ Set.univ
          (fun x : E → ℝ ↦ max 0 (sppFlowSupply inst v - sppNetOutflow inst x v)) := by
        have h := convexOn_max_zero_affine (fun x ↦ -sppNetOutflow inst x v)
          (fun x y a b ↦ by rw [sppNetOutflow_linear]; ring) (sppFlowSupply inst v)
        simpa [sub_eq_add_neg, add_comm] using h
      exact convexOn_add_fun' hc1 hc2
    have he : ∀ e ∈ (Finset.univ : Finset E),
        ConvexOn ℝ Set.univ (fun x : E → ℝ ↦ max 0 (-x e) + max 0 (x e - 1)) := by
      intro e _
      have hc1 : ConvexOn ℝ Set.univ (fun x : E → ℝ ↦ max 0 (-x e)) := by
        simpa using convexOn_max_zero_affine (fun x : E → ℝ ↦ -x e)
          (fun x y a b ↦ by simp [smul_eq_mul]; ring) 0
      have hc2 : ConvexOn ℝ Set.univ (fun x : E → ℝ ↦ max 0 (x e - 1)) := by
        simpa [sub_eq_add_neg] using convexOn_max_zero_affine (fun x : E → ℝ ↦ x e)
          (fun x y a b ↦ by simp [smul_eq_mul]) (-1)
      exact convexOn_add_fun' hc1 hc2
    exact convexOn_add_fun' (convexOn_finset_sum' Finset.univ hv)
      (convexOn_finset_sum' Finset.univ he)

/-- Capacitated Vehicle Routing Problem (CVRP) instance with $n$ clients, depot $0$,
$m$ vehicles, vehicle capacity $M$, client demands $d$, and arc costs $c$. -/
structure CVRPInstance (n : ℕ) where
  /-- Number of available vehicles $m$. -/
  numVehicles : ℕ
  /-- Vehicle capacity $M$. -/
  capacity : ℝ
  /-- Demand $d_j$ of each client $j \in \{0, \dots, n-1\}$. -/
  demand : Fin n → ℝ
  /-- Travel cost $c_{ab}$ on arc $(a, b)$ over $\{0\} \cup \{1, \dots, n\}$. -/
  cost : Fin (n + 1) → Fin (n + 1) → ℝ

/-- Corrected Miller–Tucker–Zemlin feasible set for CVRP (with depot $0$, client indices
`j.succ`, and subtour-elimination constraints $u_j - u_k + M x_{jk} \le M - d_k$). -/
def cvrpMTZFeasible {n : ℕ} (inst : CVRPInstance n)
    (x : Fin (n + 1) → Fin (n + 1) → ℝ) (u : Fin n → ℝ) : Prop :=
  (∑ k : Fin n, x 0 k.succ) ≤ inst.numVehicles ∧
  (∑ j : Fin n, x j.succ 0) ≤ inst.numVehicles ∧
  1 ≤ (∑ k : Fin n, x 0 k.succ) ∧
  1 ≤ (∑ j : Fin n, x j.succ 0) ∧
  (∀ j : Fin n, (∑ k : Fin (n + 1), if k ≠ j.succ then x j.succ k else 0) = 1) ∧
  (∀ k : Fin n, (∑ j : Fin (n + 1), if j ≠ k.succ then x j k.succ else 0) = 1) ∧
  (∀ j k : Fin n, j ≠ k →
    u j - u k + inst.capacity * x j.succ k.succ ≤ inst.capacity - inst.demand k) ∧
  (∀ j : Fin n, inst.demand j ≤ u j ∧ u j ≤ inst.capacity) ∧
  (∀ a b : Fin (n + 1), a ≠ b → (x a b = 0 ∨ x a b = 1))

/-- Discrepancy witness 1 for Appendix A.1 (`eqn:CVRP-app`): the printed MTZ inequality
$u_j - u_j + M x_{jk} \le M - d_k$ reduces to $M x_{jk} \le M - d_k$, which forces
$x_{jk} = 0$ for every pair of distinct clients whenever $d_k > 0$ and $x_{jk} \in \{0, 1\}$. -/
theorem cvrp_printed_mtz_forbids_client_arcs {M dk xjk uj : ℝ}
    (hdk : 0 < dk) (hx : xjk = 0 ∨ xjk = 1)
    (hprinted : uj - uj + M * xjk ≤ M - dk) :
    xjk = 0 := by
  rcases hx with rfl | rfl
  · rfl
  · linarith

/-- Discrepancy witness 2 for Appendix A.1 (`eqn:CVRP-app`): on a 2-client, 1-vehicle CVRP
instance with unit demands and capacity $M = 2$, the unique tour $0 \to 1 \to 2 \to 0$ is
valid in `cvrpMTZFeasible`, whereas the printed depot constraint $\sum_{j=1}^2 x_{j1} \ge 1$
fails because no client-to-client arc enters client $1$. -/
theorem cvrp_printed_depot_index_infeasible :
    let inst : CVRPInstance 2 :=
      { numVehicles := 1
        capacity := 2
        demand := fun _ ↦ 1
        cost := fun _ _ ↦ 1 }
    let x : Fin 3 → Fin 3 → ℝ := fun a b ↦
      if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 1 else 0
    let u : Fin 2 → ℝ := ![1, 2]
    cvrpMTZFeasible inst x u ∧ ¬ (1 ≤ ∑ j : Fin 2, x j.succ 1) := by
  intro inst x u
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_two]; simp [inst, x]
    · rw [Fin.sum_univ_two]; simp [inst, x]
    · rw [Fin.sum_univ_two]; simp [x]
    · rw [Fin.sum_univ_two]; simp [x]
    · intro j
      fin_cases j <;> simp [x, Fin.sum_univ_three]
    · intro k
      fin_cases k <;> simp [x, Fin.sum_univ_three]
    · intro j k hjk
      fin_cases j <;> fin_cases k <;> simp_all [inst, x, u]; norm_num
    · intro j
      fin_cases j <;> simp [inst, u]
    · intro a b _
      fin_cases a <;> fin_cases b <;> simp [x]
  · rw [Fin.sum_univ_two]; simp [x]

/-- $(k, j)$-concordance between two top-$k$ feature sets $S_1, S_2$:
$|S_1 \cap S_2| / k$. -/
noncomputable def concordance {D : Type*} [DecidableEq D]
    (k : ℕ) (S₁ S₂ : Finset D) : ℝ :=
  ((S₁ ∩ S₂).card : ℝ) / (k : ℝ)

theorem concordance_nonneg {D : Type*} [DecidableEq D]
    (k : ℕ) (S₁ S₂ : Finset D) :
    0 ≤ concordance k S₁ S₂ := by
  unfold concordance
  positivity

theorem concordance_le_one {D : Type*} [DecidableEq D]
    {k : ℕ} (hk : 0 < k) {S₁ S₂ : Finset D} (hS₁ : S₁.card ≤ k) :
    concordance k S₁ S₂ ≤ 1 := by
  unfold concordance
  rw [div_le_one (Nat.cast_pos.mpr hk)]
  exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_left) hS₁

/-- $k$-Feature Stability Index ($k$-FSI), averaging $(k, j)$-concordance across all pairs of
$R$ resampled models and all $C$ explained components. -/
noncomputable def kFSI {R C D : Type*} [Fintype R] [Fintype C] [DecidableEq D]
    (k : ℕ) (topFeatures : R → C → Finset D) : ℝ :=
  (∑ r₁ : R, ∑ r₂ : R, ∑ c : C, concordance k (topFeatures r₁ c) (topFeatures r₂ c)) /
    ((Fintype.card R * Fintype.card R * Fintype.card C : ℕ) : ℝ)

/-- Feature Stability Index ($\mathrm{FSI} = \sum_{k=1}^5 k\text{-FSI}$), bounded in $[0, 5]$. -/
noncomputable def fsi {R C D : Type*} [Fintype R] [Fintype C] [DecidableEq D]
    (topFeatures : Fin 5 → R → C → Finset D) : ℝ :=
  ∑ k : Fin 5, kFSI (k.val + 1) (topFeatures k)

theorem fsi_nonneg {R C D : Type*} [Fintype R] [Fintype C] [DecidableEq D]
    (topFeatures : Fin 5 → R → C → Finset D) :
    0 ≤ fsi topFeatures := by
  refine Finset.sum_nonneg fun k _ ↦ div_nonneg ?_ (Nat.cast_nonneg _)
  refine Finset.sum_nonneg fun r₁ _ ↦ Finset.sum_nonneg fun r₂ _ ↦ Finset.sum_nonneg fun c _ ↦ ?_
  exact concordance_nonneg _ _ _

theorem fsi_le_five {R C D : Type*} [Fintype R] [Fintype C] [DecidableEq D]
    (topFeatures : Fin 5 → R → C → Finset D)
    (hcard : ∀ (k : Fin 5) (r : R) (c : C), (topFeatures k r c).card ≤ k.val + 1) :
    fsi topFeatures ≤ 5 := by
  have hk_le : ∀ k : Fin 5, kFSI (k.val + 1) (topFeatures k) ≤ 1 := by
    intro k
    unfold kFSI
    by_cases hdenom : Fintype.card R * Fintype.card R * Fintype.card C = 0
    · simp [hdenom]
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdenom))]
      have hsum :
          (∑ r₁ : R, ∑ r₂ : R, ∑ c : C,
            concordance (k.val + 1) (topFeatures k r₁ c) (topFeatures k r₂ c)) ≤
          ∑ _r₁ : R, ∑ _r₂ : R, ∑ _c : C, (1 : ℝ) := by
        refine Finset.sum_le_sum fun r₁ _ ↦ Finset.sum_le_sum fun r₂ _ ↦
          Finset.sum_le_sum fun c _ ↦ ?_
        exact concordance_le_one (Nat.succ_pos _) (hcard k r₁ c)
      simpa [Nat.cast_mul, mul_assoc] using hsum
  calc
    fsi topFeatures ≤ ∑ _k : Fin 5, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hk_le k
    _ = 5 := by norm_num

end Papers.arxiv_2502_04840
