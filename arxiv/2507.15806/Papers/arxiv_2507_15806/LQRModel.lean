module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Verma, Aritra Mitra, Lintao Ye,
   Vijay Gupta, "Power-Constrained Policy Gradient Methods for LQR", arXiv:2507.15806,
   https://arxiv.org/abs/2507.15806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import PaperLib.Optimization.Control.Controllability.Gramian
public import PaperLib.Optimization.Control.Controllability.Hautus
public import PaperLib.Optimization.Control.Controllability.OutputFeedback
public import PaperLib.Optimization.Control.Controllability.Steering
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.Riccati.Doubling
public import PaperLib.Optimization.Control.Riccati.FiniteHorizon
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Matrix.Order

/-!
# Infinite-Horizon LQR Rollout, Cost, Optimal Policy, and Fréchet Policy Gradient

This module formalizes the infinite-horizon discrete-time stochastic linear-quadratic regulator
(LQR) model, stationary state covariance and policy cost-to-go Lyapunov equations, ergodic
time-average stage-cost convergence, global optimality of the stabilizing DARE feedback policy,
isometric Frobenius–Euclidean vectorization, exact scalar and matrix policy cost-difference
identities, openness of the set of Schur-stabilizing static gains, and exact Euclidean Fréchet
differentiability of the LQR objective, proved in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2507_15806.closedLoopMatrix`, `Papers.arxiv_2507_15806.ltiStateTrajectory`,
  `Papers.arxiv_2507_15806.lqrStateCov`, `Papers.arxiv_2507_15806.lqrPolicyCostMatrix`,
  `Papers.arxiv_2507_15806.lqrCost`: closed-loop matrix, stochastic state rollout, stationary
  state covariance, policy cost-to-go matrix, and static state-feedback LQR objective.
- `Papers.arxiv_2507_15806.lqrStateCov_posDef`,
  `Papers.arxiv_2507_15806.lqrStateCov_eq_add_mul_transpose`,
  `Papers.arxiv_2507_15806.eq_lqrStateCov_of_eq_add_mul_transpose`,
  `Papers.arxiv_2507_15806.lqrPolicyCostMatrix_eq_add_transpose_mul`,
  `Papers.arxiv_2507_15806.lqrCost_eq_trace_lqrPolicyCostMatrix`,
  `Papers.arxiv_2507_15806.tendsto_ergodic_stageCost_lqrCost`: positive-definite dual Lyapunov
  characterization, primal Lyapunov equation, dual trace representation, and ergodic time-average
  expected stage-cost convergence.
- `Papers.arxiv_2507_15806.lqrOptCostMatrix`, `Papers.arxiv_2507_15806.lqrOptPolicy`,
  `Papers.arxiv_2507_15806.lqrOptValue`,
  `Papers.arxiv_2507_15806.isSchurStable_closedLoopMatrix_lqrOptPolicy`,
  `Papers.arxiv_2507_15806.lqrCost_nonneg`,
  `Papers.arxiv_2507_15806.lqrOptValue_le_lqrCost`: optimal DARE cost matrix, optimal gain under
  positive feedback convention $u_t = K x_t$, and global optimality among stabilizing controllers.
- `Papers.arxiv_2507_15806.vecMatrixEquiv`, `Papers.arxiv_2507_15806.lqrNaturalGrad`,
  `Papers.arxiv_2507_15806.lqrGrad`,
  `Papers.arxiv_2507_15806.steinLinearMap_lqrPolicyCostMatrix_sub`,
  `Papers.arxiv_2507_15806.lqrCost_sub_lqrCost`,
  `Papers.arxiv_2507_15806.isOpen_setOf_isSchurStable_closedLoopMatrix`,
  `Papers.arxiv_2507_15806.hasFDerivAt_lqrCost_vec`: isometric Frobenius–Euclidean vectorization,
  cost-difference identities, openness of stabilizing policies, and Fréchet differentiability.

## Source correspondence

- `arXiv:2507.15806v1`, Section II, Eq. (1):
  `closedLoopMatrix`, `ltiStateTrajectory`, `lqrStateCov`, `lqrPolicyCostMatrix`, `lqrCost`,
  `tendsto_ergodic_stageCost_lqrCost`, `lqrOptPolicy`, `lqrOptValue`, `lqrOptValue_le_lqrCost`,
  `vecMatrixEquiv`, `lqrGrad`, `hasFDerivAt_lqrCost_vec`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology Matrix InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2507_15806

/-! ### Private matrix trace, positivity, and Cesàro helpers -/

section PrivateHelpers

private lemma posSemidef_of_isSymm_of_quad_nonneg {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.IsSymm) (h : ∀ x : Fin k → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma quad_nonneg_of_posSemidef {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosSemidef) (x : Fin k → ℝ) : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x

private lemma posSemidef_transpose_mul_mul {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_mul_transpose_mul {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ)
    {S : Matrix (Fin l) (Fin l) ℝ} (hS : S.PosSemidef) : (M * S * Mᵀ).PosSemidef := by
  simpa using posSemidef_transpose_mul_mul Mᵀ hS

private lemma isSymm_transpose_mul_mul {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq,
    Matrix.mul_assoc]

private lemma trace_transpose_mul_self_eq_norm_sq {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) :
    (Mᵀ * M).trace = ‖M‖ ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin k, ∑ j : Fin l, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trace_mul_transpose_self_eq_norm_sq {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) :
    (M * Mᵀ).trace = ‖M‖ ^ 2 := by
  rw [Matrix.trace_mul_comm, trace_transpose_mul_self_eq_norm_sq]

private lemma trace_mul_nonneg_of_posSemidef {k : ℕ} {P Q : Matrix (Fin k) (Fin k) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace := by
  open scoped MatrixOrder in
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have htr : (star S * S * Q).trace = (S * Q * Sᴴ).trace := by
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm (Sᴴ)]
  rw [htr]
  exact (hQ.mul_mul_conjTranspose_same S).trace_nonneg

private lemma trace_mul_mono_left {k : ℕ} {P₁ P₂ Q : Matrix (Fin k) (Fin k) ℝ}
    (h12 : (P₂ - P₁).PosSemidef) (hQ : Q.PosSemidef) :
    (P₁ * Q).trace ≤ (P₂ * Q).trace := by
  have h0 := trace_mul_nonneg_of_posSemidef h12 hQ
  rw [Matrix.sub_mul, Matrix.trace_sub] at h0
  linarith

private lemma trace_mul_mono_right {k : ℕ} {P Q₁ Q₂ : Matrix (Fin k) (Fin k) ℝ}
    (hP : P.PosSemidef) (h12 : (Q₂ - Q₁).PosSemidef) :
    (P * Q₁).trace ≤ (P * Q₂).trace := by
  rw [Matrix.trace_mul_comm P Q₁, Matrix.trace_mul_comm P Q₂]
  exact trace_mul_mono_left h12 hP

private lemma abs_trace_mul_le_norm {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℝ)
    (B : Matrix (Fin l) (Fin k) ℝ) : |(A * B).trace| ≤ ‖A‖ * ‖B‖ := by
  have htr : (A * B).trace = ∑ p : Fin k × Fin l, A p.1 p.2 * B p.2 p.1 := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    rfl
  let u : EuclideanSpace ℝ (Fin k × Fin l) := WithLp.toLp 2 (fun p ↦ A p.1 p.2)
  let v : EuclideanSpace ℝ (Fin k × Fin l) := WithLp.toLp 2 (fun p ↦ B p.2 p.1)
  have hu : ‖u‖ = ‖A‖ := by
    rw [PiLp.norm_eq_of_L2, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1; rw [← Finset.univ_product_univ, Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (Real.rpow_two _).symm
  have hv : ‖v‖ = ‖B‖ := by
    rw [PiLp.norm_eq_of_L2, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1; rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (Real.rpow_two _).symm
  have hin : ⟪u, v⟫_ℝ = (A * B).trace := by
    rw [PiLp.inner_apply, htr]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [u, v, mul_comm]
  rw [← hin, ← hu, ← hv]
  exact abs_real_inner_le_norm u v

private lemma frobenius_norm_pow_le {k : ℕ} (X : Matrix (Fin k) (Fin k) ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hX : ‖X‖ ≤ r) : ∀ q : ℕ, q ≠ 0 → ‖X ^ q‖ ≤ r ^ q := by
  intro q hq
  induction q with
  | zero => exact absurd rfl hq
  | succ q ih =>
    cases q with
    | zero => simpa using hX
    | succ q =>
      rw [pow_succ, pow_succ]
      calc ‖X ^ (q + 1) * X‖ ≤ ‖X ^ (q + 1)‖ * ‖X‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ r ^ (q + 1) * r := mul_le_mul (ih (Nat.succ_ne_zero q)) hX (norm_nonneg _)
            (pow_nonneg hr _)

private lemma memLp_finsetSum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ENNReal} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hadd := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have heq : (f a + fun ω ↦ ∑ i ∈ s, f i ω) = fun ω ↦ ∑ i ∈ insert a s, f i ω := by
      ext ω; simp [Pi.add_apply, Finset.sum_insert ha]
    rwa [heq] at hadd

private lemma tendsto_cesaro_real {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, a t) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ha (ε / 2) (half_pos hε)
  let C : ℝ := ∑ t ∈ Finset.range N, |a t - L|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨M, hM⟩ := exists_nat_gt (max (N : ℝ) (2 * C / ε))
  refine ⟨M + 1, fun T hT ↦ ?_⟩
  have hT_pos_nat : 0 < T := Nat.lt_of_lt_of_le (Nat.succ_pos M) hT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos_nat
  have hM_lt : (M : ℝ) < T := by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self M) hT
  have hNT : N ≤ T := by
    have hNM : (N : ℝ) < M := lt_of_le_of_lt (le_max_left _ _) hM
    exact Nat.le_of_lt (by exact_mod_cast lt_trans hNM hM_lt)
  have h2C : 2 * C / ε < T := lt_trans (lt_of_le_of_lt (le_max_right _ _) hM) hM_lt
  have hCT : C / (T : ℝ) < ε / 2 := by
    have h1 : 2 * C < (T : ℝ) * ε := (div_lt_iff₀ hε).mp h2C
    rw [div_lt_iff₀ hT_pos]; linarith
  have hdiff : (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, a t) - L =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (a t - L) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hT_pos.ne']
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (one_div_pos.mpr hT_pos)]
  have hsplit : ∑ t ∈ Finset.range T, (a t - L) =
      (∑ t ∈ Finset.range N, (a t - L)) + ∑ t ∈ Finset.Ico N T, (a t - L) :=
    (Finset.sum_range_add_sum_Ico _ hNT).symm
  have hsum_abs : |∑ t ∈ Finset.range T, (a t - L)| ≤ C + (T - N : ℕ) * (ε / 2) := by
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ Finset.Ico N T, |a t - L|
        ≤ ∑ _t ∈ Finset.Ico N T, (ε / 2) :=
          Finset.sum_le_sum fun t ht ↦ (hN t (Finset.mem_Ico.mp ht).1).le
      _ = (T - N : ℕ) * (ε / 2) := by simp
  have htail : ((T - N : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.sub_le T N
  calc (1 / (T : ℝ)) * |∑ t ∈ Finset.range T, (a t - L)|
      ≤ (1 / (T : ℝ)) * (C + (T : ℝ) * (ε / 2)) := by
        gcongr
        exact hsum_abs.trans (by gcongr)
    _ = C / (T : ℝ) + ε / 2 := by field_simp [hT_pos.ne']
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

end PrivateHelpers

/-! ### Section 1: Closed-loop rollout, stationary covariance, cost-to-go, and ergodic LQR cost -/

section RolloutAndCost

variable {n m : ℕ}

/-- Closed-loop state transition matrix $A + B K$ under static linear feedback $u_t = K x_t$. -/
def closedLoopMatrix (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A + B * K

/-- Definitional formula for `closedLoopMatrix`. -/
theorem closedLoopMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    closedLoopMatrix A B K = A + B * K := rfl

@[simp, grind =]
lemma closedLoopMatrix_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    closedLoopMatrix A B K i j = (A + B * K) i j := rfl

/-- Closed-loop discrete-time LTI state trajectory $x_0 = 0$, $x_{t+1} = (A + B K) x_t + w_t$
driven by additive disturbance sequence $w : \mathbb{N} \to \mathrm{Fin}\,n \to \mathbb{R}$. -/
def ltiStateTrajectory (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (w : ℕ → Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => 0
  | t + 1 => closedLoopMatrix A B K *ᵥ ltiStateTrajectory A B K w t + w t

/-- Structural recursion formula for `ltiStateTrajectory`. -/
theorem ltiStateTrajectory_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (w : ℕ → Fin n → ℝ) :
    ltiStateTrajectory A B K w =
      Nat.rec 0 (fun t xt ↦ closedLoopMatrix A B K *ᵥ xt + w t) := by
  funext t; induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun xt ↦ closedLoopMatrix A B K *ᵥ xt + w t) ih

@[simp, grind =]
lemma ltiStateTrajectory_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (w : ℕ → Fin n → ℝ) :
    ltiStateTrajectory A B K w 0 = 0 := rfl

@[simp, grind =]
lemma ltiStateTrajectory_succ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (w : ℕ → Fin n → ℝ) (t : ℕ) :
    ltiStateTrajectory A B K w (t + 1) =
      closedLoopMatrix A B K *ᵥ ltiStateTrajectory A B K w t + w t := rfl

/-- Stationary state covariance matrix $\Sigma_K = \sum_{k=0}^\infty (A + B K)^k \Sigma_w
((A + B K)^\top)^k$ under static state feedback $u_t = K x_t$. -/
noncomputable def lqrStateCov (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Sigma_w : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.steinSeries (closedLoopMatrix A B K)ᵀ Sigma_w

/-- Definitional formula for `lqrStateCov`. -/
theorem lqrStateCov_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Sigma_w : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    lqrStateCov A B Sigma_w K = Matrix.steinSeries (closedLoopMatrix A B K)ᵀ Sigma_w := rfl

/-- Infinite-horizon policy cost-to-go matrix $P_K = \sum_{k=0}^\infty ((A + B K)^\top)^k
(Q + K^\top R K) (A + B K)^k$ under static state feedback $u_t = K x_t$. -/
noncomputable def lqrPolicyCostMatrix (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.steinSeries (closedLoopMatrix A B K) (Q + Kᵀ * R * K)

/-- Definitional formula for `lqrPolicyCostMatrix`. -/
theorem lqrPolicyCostMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    lqrPolicyCostMatrix A B Q R K =
      Matrix.steinSeries (closedLoopMatrix A B K) (Q + Kᵀ * R * K) := rfl

/-- Infinite-horizon ergodic LQR objective $J(K) = \mathrm{tr}((Q + K^\top R K) \Sigma_K)$. -/
noncomputable def lqrCost (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Sigma_w : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ((Q + Kᵀ * R * K) * lqrStateCov A B Sigma_w K).trace

/-- Definitional formula for `lqrCost`. -/
theorem lqrCost_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Sigma_w : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    lqrCost A B Q R Sigma_w K = ((Q + Kᵀ * R * K) * lqrStateCov A B Sigma_w K).trace := rfl

/-- Positive definiteness of `lqrStateCov A B Sigma_w K` when `closedLoopMatrix A B K` is Schur
stable and `Sigma_w` is positive definite. -/
theorem lqrStateCov_posDef {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Sigma_w : Matrix (Fin n) (Fin n) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hK : (closedLoopMatrix A B K).IsSchurStable) (hSw : Sigma_w.PosDef) :
    (lqrStateCov A B Sigma_w K).PosDef :=
  hK.transpose.posDef_steinSeries hSw

/-- Dual discrete Lyapunov fixed-point equation $\Sigma_K = \Sigma_w + (A + B K)\,\Sigma_K\,
(A + B K)^\top$ for any Schur-stable gain `K`. -/
theorem lqrStateCov_eq_add_mul_transpose {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (Sigma_w : Matrix (Fin n) (Fin n) ℝ)
    {K : Matrix (Fin m) (Fin n) ℝ} (hK : (closedLoopMatrix A B K).IsSchurStable) :
    lqrStateCov A B Sigma_w K =
      Sigma_w + closedLoopMatrix A B K * lqrStateCov A B Sigma_w K * (closedLoopMatrix A B K)ᵀ := by
  have hst := hK.transpose.steinLinearMap_steinSeries Sigma_w
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, ← lqrStateCov_def,
    sub_eq_iff_eq_add] at hst
  exact hst

/-- Uniqueness of solutions to the dual discrete Lyapunov equation $\Sigma = \Sigma_w +
(A + B K)\,\Sigma\,(A + B K)^\top$ when `closedLoopMatrix A B K` is Schur stable. -/
theorem eq_lqrStateCov_of_eq_add_mul_transpose {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Sigma_w S : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} (hK : (closedLoopMatrix A B K).IsSchurStable)
    (hS : S = Sigma_w + closedLoopMatrix A B K * S * (closedLoopMatrix A B K)ᵀ) :
    S = lqrStateCov A B Sigma_w K := by
  refine hK.transpose.eq_steinSeries_of_steinLinearMap_eq ?_
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, sub_eq_iff_eq_add]
  exact hS

/-- Primal discrete Lyapunov fixed-point equation $P_K = (Q + K^\top R K) + (A + B K)^\top P_K
(A + B K)$ for any Schur-stable gain `K`. -/
theorem lqrPolicyCostMatrix_eq_add_transpose_mul {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) {K : Matrix (Fin m) (Fin n) ℝ}
    (hK : (closedLoopMatrix A B K).IsSchurStable) :
    lqrPolicyCostMatrix A B Q R K =
      (Q + Kᵀ * R * K) +
        (closedLoopMatrix A B K)ᵀ * lqrPolicyCostMatrix A B Q R K * closedLoopMatrix A B K := by
  have hst := hK.steinLinearMap_steinSeries (Q + Kᵀ * R * K)
  rw [Matrix.steinLinearMap_apply, ← lqrPolicyCostMatrix_def, sub_eq_iff_eq_add] at hst
  exact hst

/-- Dual trace representation $J(K) = \mathrm{tr}(P_K \Sigma_w)$ of the infinite-horizon LQR cost
for any Schur-stable gain `K`. -/
theorem lqrCost_eq_trace_lqrPolicyCostMatrix {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Sigma_w : Matrix (Fin n) (Fin n) ℝ)
    {K : Matrix (Fin m) (Fin n) ℝ} (hK : (closedLoopMatrix A B K).IsSchurStable) :
    lqrCost A B Q R Sigma_w K = (lqrPolicyCostMatrix A B Q R K * Sigma_w).trace := by
  let M := closedLoopMatrix A B K
  let PK := lqrPolicyCostMatrix A B Q R K
  let SK := lqrStateCov A B Sigma_w K
  have hSw : Sigma_w = SK - M * SK * Mᵀ := by
    have h := hK.transpose.steinLinearMap_steinSeries Sigma_w
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose] at h
    exact h.symm
  have hQK : Q + Kᵀ * R * K = PK - Mᵀ * PK * M :=
    (hK.steinLinearMap_steinSeries (Q + Kᵀ * R * K)).symm
  rw [lqrCost_def]
  change ((Q + Kᵀ * R * K) * SK).trace = (PK * Sigma_w).trace
  rw [hQK, hSw, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  congr 1
  rw [Matrix.mul_assoc (Mᵀ * PK) M SK, Matrix.mul_assoc (Mᵀ) PK (M * SK),
    Matrix.trace_mul_comm (Mᵀ), ← Matrix.mul_assoc PK (M * SK) (Mᵀ), ← Matrix.mul_assoc]

/-- **Ergodic time-average characterization of the LQR objective**: on any probability space with
zero-mean pairwise uncorrelated $L^2$ disturbances of constant covariance $\Sigma_w$, the expected
finite-horizon average stage cost under a Schur-stable static gain `K` converges as $T \to \infty$
to `lqrCost A B Q R Sigma_w K`. -/
theorem tendsto_ergodic_stageCost_lqrCost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    {Sigma_w : Matrix (Fin n) (Fin n) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hK : (closedLoopMatrix A B K).IsSchurStable) {w : ℕ → Ω → Fin n → ℝ}
    (hw_mem : ∀ t i, MemLp (fun ω ↦ w t ω i) 2 P)
    (hw_mean : ∀ t, ProbabilityTheory.vecMean P (w t) = 0)
    (hw_uncorr : ∀ {s t : ℕ}, s ≠ t → ProbabilityTheory.IsVecUncorrelated P (w s) (w t))
    (hw_cov : ∀ t, ProbabilityTheory.vecCov P (w t) = Sigma_w) :
    Tendsto (fun T : ℕ ↦
      (1 / (T : ℝ)) * ∫ ω,
        (∑ t ∈ Finset.range T,
          (ltiStateTrajectory A B K (fun s ↦ w s ω) t ⬝ᵥ
              (Q *ᵥ ltiStateTrajectory A B K (fun s ↦ w s ω) t) +
            (K *ᵥ ltiStateTrajectory A B K (fun s ↦ w s ω) t) ⬝ᵥ
              (R *ᵥ (K *ᵥ ltiStateTrajectory A B K (fun s ↦ w s ω) t)))) ∂P)
      atTop (𝓝 (lqrCost A B Q R Sigma_w K)) := by
  let M := closedLoopMatrix A B K
  let x : ℕ → Ω → Fin n → ℝ := fun t ω ↦ ltiStateTrajectory A B K (fun s ↦ w s ω) t
  have hx_props : ∀ t : ℕ, (∀ i, MemLp (fun ω ↦ x t ω i) 2 P) ∧
      ProbabilityTheory.vecMean P (x t) = 0 ∧
      (∀ r, t ≤ r → ProbabilityTheory.IsVecUncorrelated P (x t) (w r)) := by
    intro t; induction t with
    | zero =>
      refine ⟨fun i ↦ ?_, ?_, fun r _ ↦ ?_⟩
      · simp [x]
      · ext i; simp [x, ProbabilityTheory.vecMean_apply]
      · exact ProbabilityTheory.isVecUncorrelated_const_left 0 (w r)
    | succ t ih =>
      obtain ⟨hxt, hmean, horth⟩ := ih
      have hMx_mem : ∀ i, MemLp (fun ω ↦ (M *ᵥ x t ω) i) 2 P := fun i ↦ by
        have hfn : (fun ω ↦ (M *ᵥ x t ω) i) = fun ω ↦ ∑ a : Fin n, M i a * x t ω a := by
          ext ω; simp [Matrix.mulVec, dotProduct]
        rw [hfn]
        exact memLp_finsetSum Finset.univ fun a _ ↦ (hxt a).const_mul (M i a)
      refine ⟨fun i ↦ ?_, ?_, fun r htr ↦ ?_⟩
      · have hadd := (hMx_mem i).add (hw_mem t i)
        have heq : ((fun ω ↦ (M *ᵥ x t ω) i) + fun ω ↦ w t ω i) = fun ω ↦ x (t + 1) ω i := by
          ext ω; rfl
        rwa [heq] at hadd
      · ext i
        rw [ProbabilityTheory.vecMean_apply, Pi.zero_apply]
        change ∫ ω, ((M *ᵥ x t ω) i + w t ω i) ∂P = 0
        have hw_i : ∫ ω, w t ω i ∂P = 0 := by
          have := congr_fun (hw_mean t) i
          rwa [ProbabilityTheory.vecMean_apply, Pi.zero_apply] at this
        rw [integral_add ((hMx_mem i).integrable one_le_two) ((hw_mem t i).integrable one_le_two),
          hw_i, add_zero]
        have hfn : (fun ω ↦ (M *ᵥ x t ω) i) = fun ω ↦ ∑ a : Fin n, M i a * x t ω a := by
          ext ω; simp [Matrix.mulVec, dotProduct]
        rw [hfn, integral_finsetSum Finset.univ fun a _ ↦
          ((hxt a).integrable one_le_two).const_mul (M i a)]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hxa : ∫ ω, x t ω a ∂P = 0 := by
          have := congr_fun hmean a
          rwa [ProbabilityTheory.vecMean_apply, Pi.zero_apply] at this
        rw [integral_const_mul, hxa, mul_zero]
      · have hne : t ≠ r := Nat.ne_of_lt (Nat.lt_of_succ_le htr)
        have hunM := ProbabilityTheory.isVecUncorrelated_mulVec_left hxt (hw_mem r)
          (horth r (Nat.le_of_succ_le htr)) M
        exact ProbabilityTheory.isVecUncorrelated_add_left hMx_mem (hw_mem t) (hw_mem r)
          hunM (hw_uncorr hne)
  have hx_mem : ∀ t i, MemLp (fun ω ↦ x t ω i) 2 P := fun t ↦ (hx_props t).1
  have hx_mean : ∀ t, ProbabilityTheory.vecMean P (x t) = 0 := fun t ↦ (hx_props t).2.1
  have hx_cov : ∀ t : ℕ,
      ProbabilityTheory.vecCov P (x t) =
        ∑ k ∈ Finset.range t, ((M ^ k) * Sigma_w * (Mᵀ ^ k)) := by
    intro t; induction t with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      exact ProbabilityTheory.vecCov_zero P
    | succ t ih =>
      have hMx_mem : ∀ i, MemLp (fun ω ↦ (M *ᵥ x t ω) i) 2 P := fun i ↦ by
        have hfn : (fun ω ↦ (M *ᵥ x t ω) i) = fun ω ↦ ∑ a : Fin n, M i a * x t ω a := by
          ext ω; simp [Matrix.mulVec, dotProduct]
        rw [hfn]
        exact memLp_finsetSum Finset.univ fun a _ ↦ (hx_mem t a).const_mul (M i a)
      have hunM := ProbabilityTheory.isVecUncorrelated_mulVec_left (hx_mem t) (hw_mem t)
        ((hx_props t).2.2 t le_rfl) M
      change ProbabilityTheory.vecCov P (fun ω ↦ M *ᵥ x t ω + w t ω) = _
      rw [ProbabilityTheory.vecCov_add_of_isVecUncorrelated hMx_mem (hw_mem t) hunM,
        ProbabilityTheory.vecCov_mulVec M (hx_mem t), ih, hw_cov t,
        Finset.sum_range_succ', pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_sum, Matrix.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ' M k, pow_succ (Mᵀ) k]
      simp only [Matrix.mul_assoc]
  let QK := Q + Kᵀ * R * K
  let stage : ℕ → Ω → ℝ := fun t ω ↦
    x t ω ⬝ᵥ (Q *ᵥ x t ω) + (K *ᵥ x t ω) ⬝ᵥ (R *ᵥ (K *ᵥ x t ω))
  have hstage_eq : ∀ t ω, stage t ω = x t ω ⬝ᵥ (QK *ᵥ x t ω) := fun t ω ↦ by
    dsimp only [stage, QK]
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (x t ω) (Kᵀ), Matrix.vecMul_transpose]
  have hstage_int : ∀ t : ℕ, Integrable (stage t) P := fun t ↦ by
    have hpt : stage t = fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, QK i j * (x t ω j * x t ω i) := by
      ext ω; rw [hstage_eq t ω]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpt]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        ((hx_mem t j).integrable_mul (hx_mem t i)).const_mul (QK i j)
  have hstage_exp : ∀ t : ℕ, ∫ ω, stage t ω ∂P =
      (QK * ∑ k ∈ Finset.range t, ((Mᵀᵀ ^ k) * Sigma_w * (Mᵀ ^ k))).trace := fun t ↦ by
    simp_rw [hstage_eq t]
    rw [ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add QK (hx_mem t),
      hx_mean t, Matrix.mulVec_zero, dotProduct_zero, add_zero, hx_cov t,
      Matrix.transpose_transpose]
  have hlim_cov : Tendsto
      (fun t : ℕ ↦ ∑ k ∈ Finset.range t, ((Mᵀᵀ ^ k) * Sigma_w * (Mᵀ ^ k)))
      atTop (𝓝 (lqrStateCov A B Sigma_w K)) :=
    (hK.transpose.hasSum_steinSeries Sigma_w).tendsto_sum_nat
  have hlim_stage : Tendsto (fun t : ℕ ↦ ∫ ω, stage t ω ∂P)
      atTop (𝓝 (lqrCost A B Q R Sigma_w K)) := by
    simp_rw [hstage_exp]
    have hcont : Continuous fun S : Matrix (Fin n) (Fin n) ℝ ↦ (QK * S).trace := by fun_prop
    exact (hcont.tendsto (lqrStateCov A B Sigma_w K)).comp hlim_cov
  refine (tendsto_cesaro_real hlim_stage).congr fun T ↦ ?_
  rw [← integral_finsetSum (Finset.range T) fun t _ ↦ hstage_int t]

end RolloutAndCost

/-! ### Section 2: Optimal controller, Frobenius vectorization, cost difference, and gradient -/

section OptimalAndGradient

variable {n m : ℕ}

/-- Infinite-horizon optimal DARE cost-to-go matrix $P^\star = \lim_{k \to \infty}
\mathcal{T}_{A, B, Q, R}^k(0)$. -/
noncomputable def lqrOptCostMatrix (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0)

/-- Definitional formula for `lqrOptCostMatrix`. -/
theorem lqrOptCostMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    lqrOptCostMatrix A B Q R = Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0) := rfl

/-- Optimal static state-feedback gain $K^\star = -(R + B^\top P^\star B)^{-1} B^\top P^\star A$
under the positive feedback convention $u_t = K^\star x_t$. -/
noncomputable def lqrOptPolicy (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  -Matrix.lqrGain A B R (lqrOptCostMatrix A B Q R)

/-- Definitional formula for `lqrOptPolicy`. -/
theorem lqrOptPolicy_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    lqrOptPolicy A B Q R = -Matrix.lqrGain A B R (lqrOptCostMatrix A B Q R) := rfl

/-- Optimal infinite-horizon LQR objective value $J^\star = J(K^\star)$. -/
noncomputable def lqrOptValue (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Sigma_w : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  lqrCost A B Q R Sigma_w (lqrOptPolicy A B Q R)

/-- Definitional formula for `lqrOptValue`. -/
theorem lqrOptValue_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Sigma_w : Matrix (Fin n) (Fin n) ℝ) :
    lqrOptValue A B Q R Sigma_w = lqrCost A B Q R Sigma_w (lqrOptPolicy A B Q R) := rfl

private lemma isStabilizingDARE_lqrOptCostMatrix {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hctrl : Matrix.IsControllable A B)
    (hQ : Q.PosDef) (hR : R.PosDef) :
    Matrix.IsStabilizingDARE A B Q R (lqrOptCostMatrix A B Q R) := by
  open scoped MatrixOrder in
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hQ ⊢
  have hobs : Matrix.IsObservable A S := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 : S *ᵥ x = 0 := by simpa using hx 0
    have hq : x ⬝ᵥ ((Sᵀ * S) *ᵥ x) = 0 := by
      rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero, dotProduct_zero]
    by_contra hx_ne
    exact (hQ.dotProduct_mulVec_pos hx_ne).ne' (by simpa using hq)
  exact Matrix.isStabilizingDARE_loewnerLim_riccatiIter hR hctrl.isStabilizable hobs.isDetectable

/-- Under controllability of `(A, B)` and positive definiteness of `Q` and `R`, the optimal
feedback gain `lqrOptPolicy A B Q R` yields a Schur-stable closed-loop matrix. -/
theorem isSchurStable_closedLoopMatrix_lqrOptPolicy {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hctrl : Matrix.IsControllable A B)
    (hQ : Q.PosDef) (hR : R.PosDef) :
    (closedLoopMatrix A B (lqrOptPolicy A B Q R)).IsSchurStable := by
  have hdare := isStabilizingDARE_lqrOptCostMatrix hctrl hQ hR
  have hcl : closedLoopMatrix A B (lqrOptPolicy A B Q R) =
      A - B * Matrix.lqrGain A B R (lqrOptCostMatrix A B Q R) := by
    rw [closedLoopMatrix_def, lqrOptPolicy_def, Matrix.mul_neg, sub_eq_add_neg]
  rw [hcl]
  exact (Matrix.isStabilizingDARE_iff.mp hdare).2.2

/-- Nonnegativity of `lqrCost A B Q R Sigma_w K` for any Schur-stable gain `K` when
$Q \succeq 0$, $R \succeq 0$, and $\Sigma_w \succeq 0$. -/
theorem lqrCost_nonneg {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {Sigma_w : Matrix (Fin n) (Fin n) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hSw : Sigma_w.PosSemidef)
    (hK : (closedLoopMatrix A B K).IsSchurStable) :
    0 ≤ lqrCost A B Q R Sigma_w K := by
  rw [lqrCost_def]
  exact trace_mul_nonneg_of_posSemidef (hQ.add (posSemidef_transpose_mul_mul K hR))
    (hK.transpose.posSemidef_steinSeries hSw)

/-- Linear equivalence identifying `Matrix (Fin m) (Fin n) ℝ` (equipped with the Frobenius norm)
with the Euclidean space `EuclideanSpace ℝ (Fin m × Fin n)`. -/
def vecMatrixEquiv (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin n) where
  toFun K := WithLp.toLp 2 (fun p : Fin m × Fin n ↦ K p.1 p.2)
  invFun v := Matrix.of (fun i j ↦ (WithLp.ofLp v) (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma vecMatrixEquiv_apply (m n : ℕ) (K : Matrix (Fin m) (Fin n) ℝ) (p : Fin m × Fin n) :
    (vecMatrixEquiv m n K).ofLp p = K p.1 p.2 := rfl

@[simp, grind =]
lemma vecMatrixEquiv_symm_apply (m n : ℕ) (v : EuclideanSpace ℝ (Fin m × Fin n))
    (i : Fin m) (j : Fin n) :
    (vecMatrixEquiv m n).symm v i j = v.ofLp (i, j) := rfl

/-- `vecMatrixEquiv m n` is a norm isometry between the Frobenius matrix norm and the Euclidean
$L^2$ norm. -/
@[simp]
theorem norm_vecMatrixEquiv (m n : ℕ) (K : Matrix (Fin m) (Fin n) ℝ) :
    ‖vecMatrixEquiv m n K‖ = ‖K‖ := by
  rw [PiLp.norm_eq_of_L2, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  rw [← Finset.univ_product_univ, Finset.sum_product]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (Real.rpow_two _).symm

@[simp]
theorem norm_vecMatrixEquiv_symm (m n : ℕ) (v : EuclideanSpace ℝ (Fin m × Fin n)) :
    ‖(vecMatrixEquiv m n).symm v‖ = ‖v‖ := by
  simpa using (norm_vecMatrixEquiv m n ((vecMatrixEquiv m n).symm v)).symm

/-- Euclidean inner product identity $\langle \mathrm{vec}(K_1), \mathrm{vec}(K_2) \rangle =
\mathrm{tr}(K_1^\top K_2)$. -/
theorem inner_vecMatrixEquiv (m n : ℕ) (K₁ K₂ : Matrix (Fin m) (Fin n) ℝ) :
    ⟪vecMatrixEquiv m n K₁, vecMatrixEquiv m n K₂⟫_ℝ = (K₁ᵀ * K₂).trace := by
  rw [PiLp.inner_apply, ← Finset.univ_product_univ, Finset.sum_product]
  simp only [vecMatrixEquiv_apply, RCLike.inner_apply, conj_trivial, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Natural policy-gradient factor $E_K = R K + B^\top P_K (A + B K)$. -/
noncomputable def lqrNaturalGrad (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  R * K + Bᵀ * lqrPolicyCostMatrix A B Q R K * closedLoopMatrix A B K

/-- Definitional formula for `lqrNaturalGrad`. -/
theorem lqrNaturalGrad_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    lqrNaturalGrad A B Q R K =
      R * K + Bᵀ * lqrPolicyCostMatrix A B Q R K * closedLoopMatrix A B K := rfl

/-- Exact Euclidean policy gradient matrix $\nabla J(K) = 2 E_K \Sigma_K = 2 (R K +
B^\top P_K (A + B K)) \Sigma_K$. -/
noncomputable def lqrGrad (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Sigma_w : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  (2 : ℝ) • (lqrNaturalGrad A B Q R K * lqrStateCov A B Sigma_w K)

/-- Definitional formula for `lqrGrad`. -/
theorem lqrGrad_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Sigma_w : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    lqrGrad A B Q R Sigma_w K =
      (2 : ℝ) • (lqrNaturalGrad A B Q R K * lqrStateCov A B Sigma_w K) := rfl

/-- **Matrix policy cost-difference identity**: for any two Schur-stable feedback gains `K` and
`K'` with $\Delta = K' - K$, the cost-to-go difference $P_{K'} - P_K$ satisfies Stein's equation
along $A + B K'$ with right-hand side $\Delta^\top E_K + E_K^\top \Delta + \Delta^\top (R +
B^\top P_K B) \Delta$. -/
theorem steinLinearMap_lqrPolicyCostMatrix_sub {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {K K' : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm)
    (hK : (closedLoopMatrix A B K).IsSchurStable)
    (hK' : (closedLoopMatrix A B K').IsSchurStable) :
    let Δ := K' - K
    let PK := lqrPolicyCostMatrix A B Q R K
    let EK := lqrNaturalGrad A B Q R K
    Matrix.steinLinearMap (closedLoopMatrix A B K')
        (lqrPolicyCostMatrix A B Q R K' - PK) =
      Δᵀ * EK + EKᵀ * Δ + Δᵀ * Matrix.lqrControlHessian B R PK * Δ := by
  intro Δ PK EK
  let M := closedLoopMatrix A B K
  let M' := closedLoopMatrix A B K'
  have hPK_symm : PK.IsSymm := hK.isSymm_steinSeries (hQ.add (isSymm_transpose_mul_mul K hR))
  have hK'_eq : K' = K + Δ := (add_sub_cancel K K').symm
  have hM'_eq : M' = M + B * Δ := by
    dsimp only [M', M, closedLoopMatrix]; rw [hK'_eq, Matrix.mul_add, add_assoc]
  have hEK_tr : EKᵀ = Kᵀ * R + Mᵀ * PK * B := by
    dsimp only [EK, lqrNaturalGrad, PK, M]
    rw [Matrix.transpose_add, Matrix.transpose_mul, hR.eq, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hPK_symm.eq, Matrix.mul_assoc]
  have h1 : Matrix.steinLinearMap M' (lqrPolicyCostMatrix A B Q R K') = Q + K'ᵀ * R * K' :=
    hK'.steinLinearMap_steinSeries (Q + K'ᵀ * R * K')
  have h2 : Q = PK - Kᵀ * R * K - Mᵀ * PK * M := by
    have hst := hK.steinLinearMap_steinSeries (Q + Kᵀ * R * K)
    rw [Matrix.steinLinearMap_apply] at hst
    have hPK1 : PK - Mᵀ * PK * M = Q + Kᵀ * R * K := hst
    calc Q = (Q + Kᵀ * R * K) - Kᵀ * R * K := (add_sub_cancel_right _ _).symm
      _ = (PK - Mᵀ * PK * M) - Kᵀ * R * K := by rw [← hPK1]
      _ = PK - Kᵀ * R * K - Mᵀ * PK * M := sub_right_comm _ _ _
  rw [map_sub, h1, Matrix.steinLinearMap_apply, h2, hEK_tr]
  change (PK - Kᵀ * R * K - Mᵀ * PK * M + K'ᵀ * R * K') - (PK - M'ᵀ * PK * M') = _
  rw [Matrix.lqrControlHessian_def]
  dsimp only [EK, lqrNaturalGrad, PK, M]
  rw [hM'_eq, hK'_eq]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc]
  abel

/-- **Scalar policy cost-difference lemma**: for any two Schur-stable feedback gains `K` and `K'`
with $\Delta = K' - K$, $J(K') - J(K) = 2\,\mathrm{tr}(\Sigma_{K'} \Delta^\top E_K) +
\mathrm{tr}(\Sigma_{K'} \Delta^\top (R + B^\top P_K B) \Delta)$. -/
theorem lqrCost_sub_lqrCost {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {Sigma_w : Matrix (Fin n) (Fin n) ℝ} {K K' : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hSw : Sigma_w.IsSymm)
    (hK : (closedLoopMatrix A B K).IsSchurStable)
    (hK' : (closedLoopMatrix A B K').IsSchurStable) :
    let Δ := K' - K
    let PK := lqrPolicyCostMatrix A B Q R K
    let EK := lqrNaturalGrad A B Q R K
    let SK' := lqrStateCov A B Sigma_w K'
    lqrCost A B Q R Sigma_w K' - lqrCost A B Q R Sigma_w K =
      2 * (SK' * Δᵀ * EK).trace +
        (SK' * Δᵀ * Matrix.lqrControlHessian B R PK * Δ).trace := by
  intro Δ PK EK SK'
  let M' := closedLoopMatrix A B K'
  let dP := lqrPolicyCostMatrix A B Q R K' - PK
  have hSK'_symm : SK'.IsSymm := hK'.transpose.isSymm_steinSeries hSw
  have hSw_eq : Sigma_w = SK' - M' * SK' * M'ᵀ := by
    have h := hK'.transpose.steinLinearMap_steinSeries Sigma_w
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose] at h
    exact h.symm
  rw [lqrCost_eq_trace_lqrPolicyCostMatrix Q R Sigma_w hK',
    lqrCost_eq_trace_lqrPolicyCostMatrix Q R Sigma_w hK, ← Matrix.trace_sub, ← Matrix.sub_mul]
  change (dP * Sigma_w).trace = _
  rw [hSw_eq, Matrix.mul_sub, Matrix.trace_sub]
  have hcyc : (dP * (M' * SK' * M'ᵀ)).trace = ((M'ᵀ * dP * M') * SK').trace := by
    rw [← Matrix.mul_assoc dP (M' * SK') (M'ᵀ), Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hcyc, ← Matrix.trace_sub, ← Matrix.sub_mul]
  change (Matrix.steinLinearMap M' dP * SK').trace = _
  rw [steinLinearMap_lqrPolicyCostMatrix_sub hQ hR hK hK']
  simp only [Matrix.add_mul, Matrix.trace_add]
  have htr_eq : (EKᵀ * Δ * SK').trace = (SK' * Δᵀ * EK).trace := by
    have h1 := Matrix.trace_transpose (EKᵀ * Δ * SK')
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hSK'_symm.eq,
      ← Matrix.mul_assoc] at h1
    exact h1.symm
  have htr1 : (Δᵀ * EK * SK').trace = (SK' * Δᵀ * EK).trace := by
    rw [Matrix.mul_assoc (Δᵀ) EK SK', Matrix.trace_mul_comm (Δᵀ) (EK * SK'),
      Matrix.mul_assoc EK SK' (Δᵀ), Matrix.trace_mul_comm EK (SK' * Δᵀ), Matrix.mul_assoc]
  have htr2 : (Δᵀ * Matrix.lqrControlHessian B R PK * Δ * SK').trace =
      (SK' * Δᵀ * Matrix.lqrControlHessian B R PK * Δ).trace := by
    rw [Matrix.trace_mul_comm _ SK', ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [htr_eq, htr1, htr2]
  ring

/-- Global optimality of `lqrOptPolicy A B Q R` among all Schur-stable state-feedback gains `K`:
`lqrOptValue A B Q R Sigma_w ≤ lqrCost A B Q R Sigma_w K`. -/
theorem lqrOptValue_le_lqrCost {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {Sigma_w : Matrix (Fin n) (Fin n) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hctrl : Matrix.IsControllable A B) (hQ : Q.PosDef) (hR : R.PosDef)
    (hSw : Sigma_w.PosSemidef) (hK : (closedLoopMatrix A B K).IsSchurStable) :
    lqrOptValue A B Q R Sigma_w ≤ lqrCost A B Q R Sigma_w K := by
  let Pstar := lqrOptCostMatrix A B Q R
  let Kstar := lqrOptPolicy A B Q R
  obtain ⟨hP_psd, hdare, _⟩ :=
    Matrix.isStabilizingDARE_iff.mp (isStabilizingDARE_lqrOptCostMatrix hctrl hQ hR)
  have hKstar_stab : (closedLoopMatrix A B Kstar).IsSchurStable :=
    isSchurStable_closedLoopMatrix_lqrOptPolicy hctrl hQ hR
  have hPKstar : lqrPolicyCostMatrix A B Q R Kstar = Pstar := by
    have hstein := Matrix.steinLinearMap_of_dare hQ.posSemidef hR hP_psd hdare
    have hcl : A - B * Matrix.lqrGain A B R Pstar = closedLoopMatrix A B Kstar := by
      dsimp only [Kstar, lqrOptPolicy, Pstar, closedLoopMatrix]
      rw [Matrix.mul_neg, sub_eq_add_neg]
    have hquad : (Matrix.lqrGain A B R Pstar)ᵀ * R * Matrix.lqrGain A B R Pstar =
        Kstarᵀ * R * Kstar := by
      simp [Kstar, lqrOptPolicy, Pstar]
    rw [hcl, hquad] at hstein
    exact (hKstar_stab.eq_steinSeries_of_steinLinearMap_eq hstein).symm
  have hEKstar : lqrNaturalGrad A B Q R Kstar = 0 := by
    rw [lqrNaturalGrad_def, hPKstar]
    dsimp only [closedLoopMatrix, Kstar, lqrOptPolicy, Pstar]
    have hS : (R + Bᵀ * Pstar * B) * Matrix.lqrGain A B R Pstar = Bᵀ * Pstar * A :=
      Matrix.lqrControlHessian_mul_lqrGain A B (Matrix.isUnit_lqrControlHessian B hR hP_psd)
    calc R * -Matrix.lqrGain A B R Pstar +
          Bᵀ * Pstar * (A + B * -Matrix.lqrGain A B R Pstar)
        = Bᵀ * Pstar * A - (R + Bᵀ * Pstar * B) * Matrix.lqrGain A B R Pstar := by
          simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          abel
      _ = 0 := by rw [hS, sub_self]
  have hdiff := lqrCost_sub_lqrCost hQ.isHermitian.isSymm hR.isHermitian.isSymm
    hSw.isHermitian.isSymm hKstar_stab hK
  dsimp only at hdiff
  rw [hEKstar, Matrix.mul_zero, Matrix.trace_zero, mul_zero, zero_add, hPKstar] at hdiff
  have hSK_psd : (lqrStateCov A B Sigma_w K).PosSemidef :=
    hK.transpose.posSemidef_steinSeries hSw
  have hH_psd : ((K - Kstar)ᵀ * Matrix.lqrControlHessian B R Pstar * (K - Kstar)).PosSemidef :=
    posSemidef_transpose_mul_mul (K - Kstar)
      (Matrix.posDef_lqrControlHessian B hR hP_psd).posSemidef
  have htr_eq : (lqrStateCov A B Sigma_w K * (K - Kstar)ᵀ *
        Matrix.lqrControlHessian B R Pstar * (K - Kstar)).trace =
      (lqrStateCov A B Sigma_w K *
        ((K - Kstar)ᵀ * Matrix.lqrControlHessian B R Pstar * (K - Kstar))).trace := by
    simp only [Matrix.mul_assoc]
  rw [lqrOptValue_def]
  have hnn := trace_mul_nonneg_of_posSemidef hSK_psd hH_psd
  rw [← htr_eq] at hnn
  linarith

private lemma tendsto_matrix_zero_of_norm {p q : ℕ} {ι : Type*} {l : Filter ι}
    {f : ι → Matrix (Fin p) (Fin q) ℝ} (h : Tendsto (fun k ↦ ‖f k‖) l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin p × Fin q) ↦
      (vecMatrixEquiv p q).symm v) :=
    LinearMap.continuous_of_finiteDimensional (vecMatrixEquiv p q).symm.toLinearMap
  have hvec : Tendsto (fun k ↦ vecMatrixEquiv p q (f k)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_vecMatrixEquiv] using h
  have h0 := (hcont.tendsto 0).comp hvec
  rw [map_zero] at h0
  exact h0.congr fun k ↦ LinearEquiv.symm_apply_apply _ (f k)

private lemma continuous_frobenius_norm (p q : ℕ) :
    Continuous (fun M : Matrix (Fin p) (Fin q) ℝ ↦ ‖M‖) := by
  have heq : (fun M : Matrix (Fin p) (Fin q) ℝ ↦ ‖M‖) =
      fun M ↦ ‖vecMatrixEquiv p q M‖ := funext fun M ↦ (norm_vecMatrixEquiv p q M).symm
  rw [heq]
  exact continuous_norm.comp
    (LinearMap.continuous_of_finiteDimensional (vecMatrixEquiv p q).toLinearMap)

private lemma exists_linear_frobenius_bound (L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ]
    Matrix (Fin n) (Fin n) ℝ) :
    ∃ C > 0, ∀ X : Matrix (Fin n) (Fin n) ℝ, ‖L X‖ ≤ C * ‖X‖ := by
  let Lvec : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
    LinearMap.toContinuousLinearMap
      ((vecMatrixEquiv n n).toLinearMap.comp (L.comp (vecMatrixEquiv n n).symm.toLinearMap))
  refine ⟨‖Lvec‖ + 1, by positivity, fun X ↦ ?_⟩
  have h1 := Lvec.le_opNorm (vecMatrixEquiv n n X)
  have hL : Lvec (vecMatrixEquiv n n X) = vecMatrixEquiv n n (L X) := by
    simp [Lvec]
  rw [hL, norm_vecMatrixEquiv, norm_vecMatrixEquiv] at h1
  exact h1.trans (by gcongr; linarith)

private lemma isOpen_isSchurStable :
    IsOpen {M : Matrix (Fin n) (Fin n) ℝ | M.IsSchurStable} := by
  by_cases hn : Nonempty (Fin n)
  · rw [isOpen_iff_mem_nhds]
    intro M hM
    obtain ⟨C, hC, γ, hγ, hpow⟩ :
        ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖M ^ k‖ ≤ C * γ ^ k := by
      obtain ⟨M₀, hM₀, γ, hγ, hb⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hM
      refine ⟨(n + 1 : ℝ) * M₀, by positivity, γ, hγ, fun k ↦ ?_⟩
      have hent : ∀ i j : Fin n, ‖(M ^ k) i j‖ ≤ M₀ * γ ^ k := fun i j ↦ by
        let ej : Fin n → ℝ := Pi.single j 1
        have hej : ‖WithLp.toLp 2 ej‖ = 1 := by
          rw [PiLp.norm_eq_of_L2]; simp [ej, Pi.single_apply]
        have hcol : (M ^ k) *ᵥ ej = fun a ↦ (M ^ k) a j := by ext a; simp [ej]
        have hij : ‖(M ^ k) i j‖ ≤ ‖WithLp.toLp 2 ((M ^ k) *ᵥ ej)‖ := by
          simpa [hcol] using PiLp.norm_apply_le (WithLp.toLp 2 ((M ^ k) *ᵥ ej)) i
        exact hij.trans ((hb k ej).trans_eq (by rw [hej, mul_one]))
      have hsq : ‖M ^ k‖ ^ 2 ≤ ((n : ℝ) * (M₀ * γ ^ k)) ^ 2 := by
        have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖(M ^ k) i j‖ ^ (2 : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
        rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
        simp only [Real.rpow_two]
        calc (∑ i : Fin n, ∑ j : Fin n, ‖(M ^ k) i j‖ ^ 2)
            ≤ ∑ _i : Fin n, ∑ _j : Fin n, (M₀ * γ ^ k) ^ 2 := by
              gcongr with i _ j _; exact hent i j
          _ = (n : ℝ) * (n : ℝ) * (M₀ * γ ^ k) ^ 2 := by simp [mul_assoc]
          _ ≤ ((n : ℝ) * (M₀ * γ ^ k)) ^ 2 := by ring_nf; linarith
      have hMg : 0 ≤ M₀ * γ ^ k := by have := hγ.1; positivity
      calc ‖M ^ k‖ ≤ (n : ℝ) * (M₀ * γ ^ k) := le_of_sq_le_sq hsq (by positivity)
        _ ≤ ((n : ℝ) + 1) * (M₀ * γ ^ k) := by nlinarith
        _ = ((n + 1 : ℝ) * M₀) * γ ^ k := by ring
    have hlim0 : Tendsto (fun k : ℕ ↦ C * γ ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul C
    obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.mp hlim0) (1 / 4) (by norm_num)
    let k₁ := k₀ + 1
    have hk₁_pos : 0 < k₁ := Nat.succ_pos k₀
    have hMk₁ : ‖M ^ k₁‖ < 1 / 4 := by
      have hk := hk₀ k₁ (Nat.le_succ k₀)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := hγ.1; positivity)] at hk
      exact (hpow k₁).trans_lt hk
    have hpow_cont : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦ ‖X ^ k₁ - M ^ k₁‖) :=
      (continuous_frobenius_norm n n).comp ((continuous_pow k₁).sub continuous_const)
    have hnhds : ∀ᶠ X : Matrix (Fin n) (Fin n) ℝ in 𝓝 M, ‖X ^ k₁ - M ^ k₁‖ < 1 / 4 := by
      have h0 : ‖M ^ k₁ - M ^ k₁‖ < (1 / 4 : ℝ) := by rw [sub_self, norm_zero]; norm_num
      exact (isOpen_gt' (1 / 4 : ℝ)).preimage hpow_cont |>.mem_nhds h0
    filter_upwards [hnhds] with X hX
    have hXk₁ : ‖X ^ k₁‖ ≤ 1 / 2 := by
      have htri : ‖X ^ k₁‖ ≤ ‖X ^ k₁ - M ^ k₁‖ + ‖M ^ k₁‖ := norm_le_norm_sub_add _ _
      linarith
    change X.IsSchurStable
    rw [Matrix.isSchurStable_iff]
    refine tendsto_matrix_zero_of_norm ?_
    let Bmax : ℝ := 1 + ∑ r ∈ Finset.range k₁, ‖X ^ r‖
    have hB_pos : 0 < Bmax := by
      have : 0 ≤ ∑ r ∈ Finset.range k₁, ‖X ^ r‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      dsimp [Bmax]; linarith
    have hbound_div : ∀ k : ℕ, k₁ ≤ k → ‖X ^ k‖ ≤ Bmax * (1 / 2 : ℝ) ^ (k / k₁) := by
      intro k hk
      have hq_ne : k / k₁ ≠ 0 := Nat.ne_of_gt (Nat.div_pos hk hk₁_pos)
      have hpow_split : X ^ k = (X ^ k₁) ^ (k / k₁) * X ^ (k % k₁) := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [hpow_split]
      have hrem : ‖X ^ (k % k₁)‖ ≤ Bmax := by
        have hle := Finset.single_le_sum (fun r _ ↦ norm_nonneg (X ^ r))
          (Finset.mem_range.mpr (Nat.mod_lt k hk₁_pos))
        dsimp [Bmax]; linarith
      calc ‖(X ^ k₁) ^ (k / k₁) * X ^ (k % k₁)‖
          ≤ ‖(X ^ k₁) ^ (k / k₁)‖ * ‖X ^ (k % k₁)‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (1 / 2 : ℝ) ^ (k / k₁) * Bmax :=
            mul_le_mul (frobenius_norm_pow_le (X ^ k₁) (by norm_num) hXk₁ _ hq_ne)
              hrem (norm_nonneg _) (by positivity)
        _ = Bmax * (1 / 2 : ℝ) ^ (k / k₁) := mul_comm _ _
    have hdiv_top : Tendsto (fun k : ℕ ↦ k / k₁) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b * k₁, fun k hk ↦
        (Nat.le_div_iff_mul_le hk₁_pos).mpr hk⟩
    have hpow_zero : Tendsto (fun q : ℕ ↦ (1 / 2 : ℝ) ^ q) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hrhs : Tendsto (fun k : ℕ ↦ Bmax * (1 / 2 : ℝ) ^ (k / k₁)) atTop (𝓝 0) := by
      simpa using (hpow_zero.comp hdiv_top).const_mul Bmax
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop k₁).mono hbound_div) hrhs
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    have heq : {M : Matrix (Fin n) (Fin n) ℝ | M.IsSchurStable} = Set.univ :=
      Set.eq_univ_of_forall fun M ↦ Matrix.isSchurStable_of_isEmpty M
    rw [heq]; exact isOpen_univ

/-- The set of static state-feedback gains `K` rendering `closedLoopMatrix A B K` Schur stable is
open in `Matrix (Fin m) (Fin n) ℝ`. -/
theorem isOpen_setOf_isSchurStable_closedLoopMatrix (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    IsOpen {K : Matrix (Fin m) (Fin n) ℝ | (closedLoopMatrix A B K).IsSchurStable} := by
  have hcont : Continuous (closedLoopMatrix A B) :=
    continuous_const.add (continuous_const.matrix_mul continuous_id)
  exact isOpen_isSchurStable.preimage hcont

private lemma continuousAt_steinSeries {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.IsSchurStable)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    ContinuousAt (fun M : Matrix (Fin n) (Fin n) ℝ ↦ Matrix.steinSeries M W) M₀ := by
  let P₀ := Matrix.steinSeries M₀ W
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_linear_frobenius_bound hM₀.steinLinearEquiv.symm.toLinearMap
  change Tendsto (fun M ↦ Matrix.steinSeries M W) (𝓝 M₀) (𝓝 P₀)
  have hsub_iff : Tendsto (fun M ↦ Matrix.steinSeries M W - P₀) (𝓝 M₀) (𝓝 0) →
      Tendsto (fun M ↦ Matrix.steinSeries M W) (𝓝 M₀) (𝓝 P₀) := fun h ↦ by
    simpa using h.add_const P₀
  refine hsub_iff (tendsto_matrix_zero_of_norm ?_)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C₁ : ℝ := C₀ * (2 * ‖M₀‖ + 2)
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  let δ : ℝ := min 1 (min (1 / (2 * C₁)) (ε / (2 * C₁ * (‖P₀‖ + 1))))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hnorm_cont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ‖M - M₀‖) :=
    (continuous_frobenius_norm n n).comp (continuous_id.sub continuous_const)
  have hball : ∀ᶠ M : Matrix (Fin n) (Fin n) ℝ in 𝓝 M₀, ‖M - M₀‖ < δ := by
    have h0 : ‖M₀ - M₀‖ < δ := by rwa [sub_self, norm_zero]
    exact (isOpen_gt' δ).preimage hnorm_cont |>.mem_nhds h0
  filter_upwards [isOpen_isSchurStable.mem_nhds hM₀, hball] with M hMs hM
  have hM_1 : ‖M - M₀‖ < 1 := hM.trans_le (min_le_left _ _)
  have hM_half : ‖M - M₀‖ < 1 / (2 * C₁) :=
    hM.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hM_ε : ‖M - M₀‖ < ε / (2 * C₁ * (‖P₀‖ + 1)) :=
    hM.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let PM := Matrix.steinSeries M W
  have hid : Matrix.steinLinearMap M₀ (PM - P₀) =
      (M - M₀)ᵀ * PM * M + M₀ᵀ * PM * (M - M₀) := by
    have h1 := hMs.steinLinearMap_steinSeries W
    have h2 := hM₀.steinLinearMap_steinSeries W
    rw [Matrix.steinLinearMap_apply] at h1 h2 ⊢
    dsimp only [PM, P₀]
    have hW1 : PM - Mᵀ * PM * M = P₀ - M₀ᵀ * P₀ * M₀ := h1.trans h2.symm
    calc (PM - P₀) - M₀ᵀ * (PM - P₀) * M₀
        = (PM - Mᵀ * PM * M) - (P₀ - M₀ᵀ * P₀ * M₀) + (Mᵀ * PM * M - M₀ᵀ * PM * M₀) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
      _ = (M - M₀)ᵀ * PM * M + M₀ᵀ * PM * (M - M₀) := by
          rw [hW1, sub_self, zero_add]
          simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
          abel
  have heq_Tinv : PM - P₀ =
      hM₀.steinLinearEquiv.symm ((M - M₀)ᵀ * PM * M + M₀ᵀ * PM * (M - M₀)) := by
    have hap : hM₀.steinLinearEquiv (PM - P₀) = Matrix.steinLinearMap M₀ (PM - P₀) := rfl
    rw [← hid, ← hap, hM₀.steinLinearEquiv.symm_apply_apply]
  have hM_norm : ‖M‖ ≤ ‖M₀‖ + 1 := by
    have := norm_le_norm_sub_add M M₀; linarith
  have hterm1 : ‖(M - M₀)ᵀ * PM * M‖ ≤ ‖M - M₀‖ * ‖PM‖ * (‖M₀‖ + 1) := by
    calc ‖(M - M₀)ᵀ * PM * M‖ ≤ ‖(M - M₀)ᵀ * PM‖ * ‖M‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖(M - M₀)ᵀ‖ * ‖PM‖) * ‖M‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg M)
      _ = ‖M - M₀‖ * ‖PM‖ * ‖M‖ := by rw [Matrix.frobenius_norm_transpose]
      _ ≤ ‖M - M₀‖ * ‖PM‖ * (‖M₀‖ + 1) :=
          mul_le_mul_of_nonneg_left hM_norm (by positivity)
  have hterm2 : ‖M₀ᵀ * PM * (M - M₀)‖ ≤ ‖M₀‖ * ‖PM‖ * ‖M - M₀‖ := by
    calc ‖M₀ᵀ * PM * (M - M₀)‖ ≤ ‖M₀ᵀ * PM‖ * ‖M - M₀‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖M₀ᵀ‖ * ‖PM‖) * ‖M - M₀‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ = ‖M₀‖ * ‖PM‖ * ‖M - M₀‖ := by rw [Matrix.frobenius_norm_transpose]
  have hdiff_le : ‖PM - P₀‖ ≤ C₁ * ‖M - M₀‖ * ‖PM‖ := by
    rw [heq_Tinv]
    calc ‖hM₀.steinLinearEquiv.symm ((M - M₀)ᵀ * PM * M + M₀ᵀ * PM * (M - M₀))‖
        ≤ C₀ * ‖(M - M₀)ᵀ * PM * M + M₀ᵀ * PM * (M - M₀)‖ := hC₀ _
      _ ≤ C₀ * (‖(M - M₀)ᵀ * PM * M‖ + ‖M₀ᵀ * PM * (M - M₀)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hC₀_pos.le
      _ ≤ C₀ * (‖M - M₀‖ * ‖PM‖ * (‖M₀‖ + 1) + ‖M₀‖ * ‖PM‖ * ‖M - M₀‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC₀_pos.le
      _ = C₀ * (2 * ‖M₀‖ + 1) * ‖M - M₀‖ * ‖PM‖ := by ring
      _ ≤ C₁ * ‖M - M₀‖ * ‖PM‖ := by
          dsimp [C₁]
          have : 0 ≤ C₀ * ‖M - M₀‖ * ‖PM‖ := by positivity
          nlinarith
  have hC₁_half : C₁ * ‖M - M₀‖ ≤ 1 / 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * C₁)).mp hM_half
    linarith
  have hPM_le : ‖PM‖ ≤ 2 * (‖P₀‖ + 1) := by
    have htri : ‖PM‖ ≤ ‖PM - P₀‖ + ‖P₀‖ := norm_le_norm_sub_add PM P₀
    have h1 : ‖PM - P₀‖ ≤ (1 / 2) * ‖PM‖ :=
      hdiff_le.trans (mul_le_mul_of_nonneg_right hC₁_half (norm_nonneg PM))
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  calc ‖PM - P₀‖ ≤ C₁ * ‖M - M₀‖ * (2 * (‖P₀‖ + 1)) :=
        hdiff_le.trans (mul_le_mul_of_nonneg_left hPM_le (by positivity))
    _ = (2 * C₁ * (‖P₀‖ + 1)) * ‖M - M₀‖ := by ring
    _ < (2 * C₁ * (‖P₀‖ + 1)) * (ε / (2 * C₁ * (‖P₀‖ + 1))) :=
        mul_lt_mul_of_pos_left hM_ε (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- **Exact Euclidean Fréchet differentiability of the LQR objective**: at every Schur-stable gain
`K` (with symmetric `Q`, `R`, `Sigma_w`), the vectorized LQR objective on
`EuclideanSpace ℝ (Fin m × Fin n)` is Fréchet differentiable with Riesz gradient
`vecMatrixEquiv m n (lqrGrad A B Q R Sigma_w K)`. -/
theorem hasFDerivAt_lqrCost_vec {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {Sigma_w : Matrix (Fin n) (Fin n) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hSw : Sigma_w.IsSymm)
    (hK : (closedLoopMatrix A B K).IsSchurStable) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m × Fin n) ↦
        lqrCost A B Q R Sigma_w ((vecMatrixEquiv m n).symm x))
      (innerSL ℝ (vecMatrixEquiv m n (lqrGrad A B Q R Sigma_w K)))
      (vecMatrixEquiv m n K) := by
  let x₀ := vecMatrixEquiv m n K
  let G := lqrGrad A B Q R Sigma_w K
  let PK := lqrPolicyCostMatrix A B Q R K
  let EK := lqrNaturalGrad A B Q R K
  let SK := lqrStateCov A B Sigma_w K
  let HK := Matrix.lqrControlHessian B R PK
  have hSK_symm : SK.IsSymm := hK.transpose.isSymm_steinSeries hSw
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont_SK : ContinuousAt (fun x : EuclideanSpace ℝ (Fin m × Fin n) ↦
      lqrStateCov A B Sigma_w ((vecMatrixEquiv m n).symm x)) x₀ := by
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin m × Fin n) ↦
        (vecMatrixEquiv m n).symm x) :=
      LinearMap.continuous_of_finiteDimensional (vecMatrixEquiv m n).symm.toLinearMap
    have hc1 : Continuous (fun K' : Matrix (Fin m) (Fin n) ℝ ↦ (closedLoopMatrix A B K')ᵀ) :=
      (continuous_const.add (continuous_const.matrix_mul continuous_id)).matrix_transpose
    have hc_mat : ContinuousAt (lqrStateCov A B Sigma_w) K :=
      ContinuousAt.comp (g := fun M ↦ Matrix.steinSeries M Sigma_w)
        (continuousAt_steinSeries hK.transpose Sigma_w) hc1.continuousAt
    have hx₀ : (vecMatrixEquiv m n).symm x₀ = K := LinearEquiv.symm_apply_apply _ K
    exact ContinuousAt.comp (g := lqrStateCov A B Sigma_w)
      (by rwa [hx₀]) hc0.continuousAt
  let δ₁ : ℝ := c / (4 * (‖EK‖ + 1))
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hnhds_SK : ∀ᶠ x in 𝓝 x₀,
      ‖lqrStateCov A B Sigma_w ((vecMatrixEquiv m n).symm x) - SK‖ < δ₁ := by
    have hnorm_c : Continuous (fun S : Matrix (Fin n) (Fin n) ℝ ↦ ‖S - SK‖) :=
      (continuous_frobenius_norm n n).comp (continuous_id.sub continuous_const)
    have hcont_err : ContinuousAt
        (fun x ↦ ‖lqrStateCov A B Sigma_w ((vecMatrixEquiv m n).symm x) - SK‖) x₀ :=
      ContinuousAt.comp (g := fun S : Matrix (Fin n) (Fin n) ℝ ↦ ‖S - SK‖)
        hnorm_c.continuousAt hcont_SK
    have hx₀ : (vecMatrixEquiv m n).symm x₀ = K := LinearEquiv.symm_apply_apply _ K
    have h0 : ‖lqrStateCov A B Sigma_w ((vecMatrixEquiv m n).symm x₀) - SK‖ < δ₁ := by
      rw [hx₀]; change ‖SK - SK‖ < δ₁; rwa [sub_self, norm_zero]
    exact hcont_err.eventually (gt_mem_nhds h0)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhds_iff.mp hnhds_SK
  have hopen_vec : IsOpen {x : EuclideanSpace ℝ (Fin m × Fin n) |
      (closedLoopMatrix A B ((vecMatrixEquiv m n).symm x)).IsSchurStable} :=
    (isOpen_setOf_isSchurStable_closedLoopMatrix A B).preimage
      (LinearMap.continuous_of_finiteDimensional (vecMatrixEquiv m n).symm.toLinearMap)
  have hx₀_mem : x₀ ∈ {x : EuclideanSpace ℝ (Fin m × Fin n) |
      (closedLoopMatrix A B ((vecMatrixEquiv m n).symm x)).IsSchurStable} := by
    change (closedLoopMatrix A B ((vecMatrixEquiv m n).symm x₀)).IsSchurStable
    rwa [LinearEquiv.symm_apply_apply]
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhds_iff.mp (hopen_vec.mem_nhds hx₀_mem)
  let r₃ : ℝ := c / (2 * ((‖SK‖ + δ₁) * (‖HK‖ + 1)))
  have hden_pos : 0 < (‖SK‖ + δ₁) * (‖HK‖ + 1) := by positivity
  have hr₃_pos : 0 < r₃ := by dsimp [r₃]; positivity
  rw [Metric.eventually_nhds_iff]
  refine ⟨min (min r₁ r₂) r₃, by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  let Δ : Matrix (Fin m) (Fin n) ℝ := (vecMatrixEquiv m n).symm h
  have hΔ_norm : ‖Δ‖ = ‖h‖ := norm_vecMatrixEquiv_symm m n h
  have hK₀ : (vecMatrixEquiv m n).symm x₀ = K := LinearEquiv.symm_apply_apply _ K
  have hK'x : (vecMatrixEquiv m n).symm (x₀ + h) = K + Δ := by
    rw [map_add, hK₀]
  have hdist : dist (x₀ + h) x₀ = ‖h‖ := by rw [dist_eq_norm, add_sub_cancel_left]
  have hh_r₂ : dist (x₀ + h) x₀ < r₂ := by
    rw [hdist]
    exact lt_of_lt_of_le hh (le_trans (min_le_left _ _) (min_le_right _ _))
  have hh_r₁ : dist (x₀ + h) x₀ < r₁ := by
    rw [hdist]
    exact lt_of_lt_of_le hh (le_trans (min_le_left _ _) (min_le_left _ _))
  have hstab' : (closedLoopMatrix A B (K + Δ)).IsSchurStable := by
    have hm := hr₂ (Metric.mem_ball.mpr hh_r₂)
    change (closedLoopMatrix A B ((vecMatrixEquiv m n).symm (x₀ + h))).IsSchurStable at hm
    rwa [hK'x] at hm
  have hdSK : ‖lqrStateCov A B Sigma_w (K + Δ) - SK‖ < δ₁ := by
    have hm := hr₁ (Metric.mem_ball.mpr hh_r₁)
    change ‖lqrStateCov A B Sigma_w ((vecMatrixEquiv m n).symm (x₀ + h)) - SK‖ < δ₁ at hm
    rwa [hK'x] at hm
  have hh_r₃ : ‖h‖ ≤ r₃ := hh.le.trans (min_le_right _ _)
  have hdiff := lqrCost_sub_lqrCost hQ hR hSw hK hstab'
  dsimp only at hdiff
  rw [add_sub_cancel_left] at hdiff
  have hlin : innerSL ℝ (vecMatrixEquiv m n G) h = 2 * (SK * Δᵀ * EK).trace := by
    have hh_eq : h = vecMatrixEquiv m n Δ := (LinearEquiv.apply_symm_apply _ h).symm
    rw [innerSL_apply_apply, hh_eq, inner_vecMatrixEquiv]
    dsimp only [G, lqrGrad, EK, SK]
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.transpose_mul, hSK_symm.eq]
    congr 1
    calc (SK * EKᵀ * Δ).trace
        = (SK * (EKᵀ * Δ)).trace := by rw [Matrix.mul_assoc]
      _ = (EKᵀ * Δ * SK).trace := by rw [Matrix.trace_mul_comm SK, Matrix.mul_assoc]
      _ = (EKᵀ * (Δ * SK)).trace := by rw [Matrix.mul_assoc]
      _ = (Δ * SK * EKᵀ).trace := by rw [Matrix.trace_mul_comm (EKᵀ), Matrix.mul_assoc]
      _ = (EK * SK * Δᵀ).trace := by
          have h1 := Matrix.trace_transpose (Δ * SK * EKᵀ)
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            hSK_symm.eq, ← Matrix.mul_assoc] at h1
          exact h1.symm
      _ = (SK * Δᵀ * EK).trace := by
          rw [Matrix.mul_assoc EK SK (Δᵀ), Matrix.trace_mul_comm EK (SK * Δᵀ), Matrix.mul_assoc]
  change ‖lqrCost A B Q R Sigma_w ((vecMatrixEquiv m n).symm (x₀ + h)) -
      lqrCost A B Q R Sigma_w ((vecMatrixEquiv m n).symm x₀) -
      innerSL ℝ (vecMatrixEquiv m n G) h‖ ≤ c * ‖h‖
  rw [hK'x, hK₀, hlin]
  have herr : lqrCost A B Q R Sigma_w (K + Δ) - lqrCost A B Q R Sigma_w K -
        2 * (SK * Δᵀ * EK).trace =
      2 * ((lqrStateCov A B Sigma_w (K + Δ) - SK) * (Δᵀ * EK)).trace +
        ((lqrStateCov A B Sigma_w (K + Δ) * Δᵀ) * (HK * Δ)).trace := by
    rw [hdiff]
    simp only [HK, PK, EK, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
    ring
  rw [herr, Real.norm_eq_abs]
  have hSK'_norm : ‖lqrStateCov A B Sigma_w (K + Δ)‖ ≤ ‖SK‖ + δ₁ := by
    have htri := norm_le_norm_sub_add (lqrStateCov A B Sigma_w (K + Δ)) SK
    linarith
  have ht1 : |2 * ((lqrStateCov A B Sigma_w (K + Δ) - SK) * (Δᵀ * EK)).trace| ≤
      (c / 2) * ‖h‖ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul1 : ‖lqrStateCov A B Sigma_w (K + Δ) - SK‖ * ‖Δᵀ * EK‖ ≤
        δ₁ * (‖Δᵀ‖ * ‖EK‖) :=
      mul_le_mul hdSK.le (Matrix.frobenius_norm_mul _ _) (norm_nonneg _) hδ₁_pos.le
    calc 2 * |((lqrStateCov A B Sigma_w (K + Δ) - SK) * (Δᵀ * EK)).trace|
        ≤ 2 * (‖lqrStateCov A B Sigma_w (K + Δ) - SK‖ * ‖Δᵀ * EK‖) :=
          mul_le_mul_of_nonneg_left (abs_trace_mul_le_norm _ _) (by norm_num)
      _ ≤ 2 * (δ₁ * (‖Δᵀ‖ * ‖EK‖)) := mul_le_mul_of_nonneg_left hmul1 (by norm_num)
      _ = 2 * δ₁ * ‖EK‖ * ‖h‖ := by rw [Matrix.frobenius_norm_transpose, hΔ_norm]; ring
      _ ≤ 2 * δ₁ * (‖EK‖ + 1) * ‖h‖ := by gcongr; linarith
      _ = (c / 2) * ‖h‖ := by
          dsimp [δ₁]; have : ‖EK‖ + 1 ≠ 0 := by positivity
          field_simp; ring
  have ht2 : |((lqrStateCov A B Sigma_w (K + Δ) * Δᵀ) * (HK * Δ)).trace| ≤ (c / 2) * ‖h‖ := by
    have hm1 : ‖lqrStateCov A B Sigma_w (K + Δ) * Δᵀ‖ ≤ (‖SK‖ + δ₁) * ‖h‖ := by
      calc ‖lqrStateCov A B Sigma_w (K + Δ) * Δᵀ‖
          ≤ ‖lqrStateCov A B Sigma_w (K + Δ)‖ * ‖Δᵀ‖ := Matrix.frobenius_norm_mul _ _
        _ = ‖lqrStateCov A B Sigma_w (K + Δ)‖ * ‖h‖ := by
            rw [Matrix.frobenius_norm_transpose, hΔ_norm]
        _ ≤ (‖SK‖ + δ₁) * ‖h‖ := mul_le_mul_of_nonneg_right hSK'_norm (norm_nonneg h)
    have hm2 : ‖HK * Δ‖ ≤ (‖HK‖ + 1) * ‖h‖ := by
      calc ‖HK * Δ‖ ≤ ‖HK‖ * ‖Δ‖ := Matrix.frobenius_norm_mul _ _
        _ = ‖HK‖ * ‖h‖ := by rw [hΔ_norm]
        _ ≤ (‖HK‖ + 1) * ‖h‖ := by gcongr; linarith
    calc |((lqrStateCov A B Sigma_w (K + Δ) * Δᵀ) * (HK * Δ)).trace|
        ≤ ‖lqrStateCov A B Sigma_w (K + Δ) * Δᵀ‖ * ‖HK * Δ‖ := abs_trace_mul_le_norm _ _
      _ ≤ ((‖SK‖ + δ₁) * ‖h‖) * ((‖HK‖ + 1) * ‖h‖) :=
          mul_le_mul hm1 hm2 (norm_nonneg _) (by positivity)
      _ = ((‖SK‖ + δ₁) * (‖HK‖ + 1) * ‖h‖) * ‖h‖ := by ring
      _ ≤ ((‖SK‖ + δ₁) * (‖HK‖ + 1) * r₃) * ‖h‖ := by gcongr
      _ = (c / 2) * ‖h‖ := by
          dsimp [r₃]; have : (‖SK‖ + δ₁) * (‖HK‖ + 1) ≠ 0 := hden_pos.ne'
          field_simp
  calc |2 * ((lqrStateCov A B Sigma_w (K + Δ) - SK) * (Δᵀ * EK)).trace +
          ((lqrStateCov A B Sigma_w (K + Δ) * Δᵀ) * (HK * Δ)).trace|
      ≤ |2 * ((lqrStateCov A B Sigma_w (K + Δ) - SK) * (Δᵀ * EK)).trace| +
          |((lqrStateCov A B Sigma_w (K + Δ) * Δᵀ) * (HK * Δ)).trace| := abs_add_le _ _
    _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := add_le_add ht1 ht2
    _ = c * ‖h‖ := by ring

end OptimalAndGradient

end Papers.arxiv_2507_15806
