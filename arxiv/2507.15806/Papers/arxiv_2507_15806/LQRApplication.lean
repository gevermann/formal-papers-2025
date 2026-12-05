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

public import Papers.arxiv_2507_15806.LQRLandscape
public import Papers.arxiv_2507_15806.LocalPAGD

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power-Constrained Policy Gradient Convergence for Infinite-Horizon LQR

This module formalizes in Lean with standard axioms the matrix-space analog encoder-channel-decoder
architecture and Power-Allocated Gradient Descent (`PAGD`) rollout for the infinite-horizon
discrete-time Linear Quadratic Regulator (LQR), connects matrix feedback gains isometrically to
`EuclideanSpace ℝ (Fin (m * n))`, proves almost-sure stabilizing sublevel invariance, average
transmit-power feasibility, and the sharp Constant-then-Geometric (`CtG`) terminal-policy
suboptimality bound, and provides both a controllable scalar LQR counterexample to the unsquared
geometric-tail formula and a joint controllable two-dimensional LQR witness.

## Main declarations

* `Papers.arxiv_2507_15806.flatMatrixEquiv`,
  `Papers.arxiv_2507_15806.hasFDerivAt_lqrCost_flat`: isometric flat-vectorization equivalence
  `Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m * n))` and Fréchet gradient bridge.
* `Papers.arxiv_2507_15806.lqrPagdEncode`, `Papers.arxiv_2507_15806.lqrPagdDecode`,
  `Papers.arxiv_2507_15806.lqrPagdStep`, `Papers.arxiv_2507_15806.lqrPagdIter`,
  `Papers.arxiv_2507_15806.lqrPagdFinIter`,
  `Papers.arxiv_2507_15806.flatMatrixEquiv_lqrPagdFinIter`: matrix-space `PAGD` rollout and exact
  equivariance with Euclidean `pagdFinIter`.
* `Papers.arxiv_2507_15806.IsZeroMeanBoundedVarMatrixNoise`,
  `Papers.arxiv_2507_15806.IsAlmostSurelyBoundedMatrixNoise`,
  `Papers.arxiv_2507_15806.matrixRademacherNoise`: matrix channel noise predicates, flat
  equivalences, and symmetric matrix Rademacher noise.
* `Papers.arxiv_2507_15806.thm_lqr_pagd`,
  `Papers.arxiv_2507_15806.thm_lqr_pagd_prob_mem_sublevelSet_eq_one`,
  `Papers.arxiv_2507_15806.thm_lqr_pagd_avg_encode_power_le`: almost-sure stabilizing sublevel
  invariance, average transmit-power bound, and sharp terminal-iterate expected LQR suboptimality
  bound under `CtG` power allocation.
* `Papers.arxiv_2507_15806.counterexample_lqr_pagd_unsquared_bound`: controllable LQR witness
  showing that omitting the square on the geometric-phase sum violates the terminal bound.
* `Papers.arxiv_2507_15806.exists_nonvacuous_lqr_pagd_witness`: joint non-vacuous controllable
  two-state, two-input LQR `PAGD` witness with strictly positive initial suboptimality and noise.

## Source correspondence

* `arXiv:2507.15806v1`, Section II, Assumptions 1–2: `lqrPagdEncode`, `lqrPagdDecode`,
  `lqrPagdStep`, `lqrPagdIter`, `lqrPagdFinIter`, `IsZeroMeanBoundedVarMatrixNoise`,
  `IsAlmostSurelyBoundedMatrixNoise`.
* `arXiv:2507.15806v1`, Section IV, Problem 1, Theorem 6 (see `README.md` Formalization Notes for
  the terminal index $K_T$ and restored square exponent): `thm_lqr_pagd`,
  `thm_lqr_pagd_prob_mem_sublevelSet_eq_one`, `thm_lqr_pagd_avg_encode_power_le`,
  `exists_nonvacuous_lqr_pagd_witness`, `counterexample_lqr_pagd_unsquared_bound`.
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped Matrix RealInnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2507_15806

/-! ### Section 1: Isometric Flat-Vectorization Bridge -/

/-- Linear equivalence identifying `Matrix (Fin m) (Fin n) ℝ` (equipped with the Frobenius norm)
with `EuclideanSpace ℝ (Fin (m * n))` via `finProdFinEquiv`. -/
def flatMatrixEquiv (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m * n)) where
  toFun K := WithLp.toLp 2 fun k : Fin (m * n) ↦
    K (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun v := Matrix.of fun i j ↦ v.ofLp (finProdFinEquiv (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv K := Matrix.ext fun i j ↦ by
    change K (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = K i j
    rw [finProdFinEquiv.symm_apply_apply]
  right_inv v := by
    ext k; change v.ofLp (finProdFinEquiv (finProdFinEquiv.symm k)) = v.ofLp k
    rw [finProdFinEquiv.apply_symm_apply]
/-- Coordinate evaluation of `flatMatrixEquiv m n K`. -/
@[simp, grind =] theorem flatMatrixEquiv_apply (m n : ℕ) (K : Matrix (Fin m) (Fin n) ℝ)
    (k : Fin (m * n)) : (flatMatrixEquiv m n K).ofLp k =
      K (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl
/-- Coordinate evaluation of `flatMatrixEquiv m n K` at `finProdFinEquiv (i, j)`. -/
@[grind =] theorem flatMatrixEquiv_apply_finProdFinEquiv (m n : ℕ)
    (K : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (flatMatrixEquiv m n K).ofLp (finProdFinEquiv (i, j)) = K i j := by
  rw [flatMatrixEquiv_apply, finProdFinEquiv.symm_apply_apply]
/-- Matrix entry evaluation of `(flatMatrixEquiv m n).symm v`. -/
@[simp, grind =] theorem flatMatrixEquiv_symm_apply (m n : ℕ)
    (v : EuclideanSpace ℝ (Fin (m * n))) (i : Fin m) (j : Fin n) :
    (flatMatrixEquiv m n).symm v i j = v.ofLp (finProdFinEquiv (i, j)) := rfl
/-- `flatMatrixEquiv m n` is a norm isometry between the Frobenius matrix norm and the Euclidean
$L^2$ norm on `EuclideanSpace ℝ (Fin (m * n))`. -/
@[simp] theorem norm_flatMatrixEquiv (m n : ℕ) (K : Matrix (Fin m) (Fin n) ℝ) :
    ‖flatMatrixEquiv m n K‖ = ‖K‖ := by
  rw [← norm_vecMatrixEquiv m n K, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  exact congrArg Real.sqrt
    (Equiv.sum_comp finProdFinEquiv.symm fun p : Fin m × Fin n ↦ ‖K p.1 p.2‖ ^ 2)
/-- `(flatMatrixEquiv m n).symm` preserves norms between `EuclideanSpace ℝ (Fin (m * n))` and
`Matrix (Fin m) (Fin n) ℝ`. -/
@[simp] theorem norm_flatMatrixEquiv_symm (m n : ℕ) (v : EuclideanSpace ℝ (Fin (m * n))) :
    ‖(flatMatrixEquiv m n).symm v‖ = ‖v‖ := by
  simpa using (norm_flatMatrixEquiv m n ((flatMatrixEquiv m n).symm v)).symm
/-- Euclidean inner product identity $\langle \mathrm{flat}(K_1), \mathrm{flat}(K_2) \rangle =
\mathrm{tr}(K_1^\top K_2)$. -/
theorem inner_flatMatrixEquiv (m n : ℕ) (K₁ K₂ : Matrix (Fin m) (Fin n) ℝ) :
    ⟪flatMatrixEquiv m n K₁, flatMatrixEquiv m n K₂⟫ = (K₁ᵀ * K₂).trace := by
  rw [← inner_vecMatrixEquiv m n K₁ K₂, PiLp.inner_apply, PiLp.inner_apply]
  exact Equiv.sum_comp finProdFinEquiv.symm fun p : Fin m × Fin n ↦ ⟪K₁ p.1 p.2, K₂ p.1 p.2⟫
private noncomputable def flatToVecCLE (m n : ℕ) :
    EuclideanSpace ℝ (Fin (m * n)) ≃L[ℝ] EuclideanSpace ℝ (Fin m × Fin n) :=
  LinearEquiv.toContinuousLinearEquiv ((flatMatrixEquiv m n).symm.trans (vecMatrixEquiv m n))
/-- Exact Euclidean Fréchet differentiability of the flat-vectorized LQR cost on
`EuclideanSpace ℝ (Fin (m * n))` at every Schur-stable feedback gain `K`. -/
theorem hasFDerivAt_lqrCost_flat {n m : ℕ} {A Q Sigma_w : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hSw : Sigma_w.IsSymm)
    (hK : (closedLoopMatrix A B K).IsSchurStable) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (m * n)) ↦
        lqrCost A B Q R Sigma_w ((flatMatrixEquiv m n).symm x))
      (innerSL ℝ (flatMatrixEquiv m n (lqrGrad A B Q R Sigma_w K))) (flatMatrixEquiv m n K) := by
  let e := flatToVecCLE m n
  have heK : e (flatMatrixEquiv m n K) = vecMatrixEquiv m n K := by simp [e, flatToVecCLE]
  have hf_vec := hasFDerivAt_lqrCost_vec hQ hR hSw hK; rw [← heK] at hf_vec
  have hcomp := hf_vec.comp (flatMatrixEquiv m n K) e.hasFDerivAt
  have hfn : (fun x : EuclideanSpace ℝ (Fin m × Fin n) ↦
      lqrCost A B Q R Sigma_w ((vecMatrixEquiv m n).symm x)) ∘ e =
      fun x : EuclideanSpace ℝ (Fin (m * n)) ↦
        lqrCost A B Q R Sigma_w ((flatMatrixEquiv m n).symm x) := by ext x; simp [e, flatToVecCLE]
  have hlin : (innerSL ℝ (vecMatrixEquiv m n (lqrGrad A B Q R Sigma_w K))).comp
      e.toContinuousLinearMap = innerSL ℝ (flatMatrixEquiv m n (lqrGrad A B Q R Sigma_w K)) := by
    ext h; change ⟪vecMatrixEquiv m n (lqrGrad A B Q R Sigma_w K), e h⟫ =
      ⟪flatMatrixEquiv m n (lqrGrad A B Q R Sigma_w K), h⟫
    have hh : h = flatMatrixEquiv m n ((flatMatrixEquiv m n).symm h) :=
      (LinearEquiv.apply_symm_apply _ h).symm
    have heh : e h = vecMatrixEquiv m n ((flatMatrixEquiv m n).symm h) := by simp [e, flatToVecCLE]
    rw [heh, inner_vecMatrixEquiv]; nth_rw 2 [hh]; rw [inner_flatMatrixEquiv]
  rwa [hfn, hlin] at hcomp

/-! ### Section 2: Matrix-Space Analog PAGD Rollout and Matrix Channel Noise -/

/-- Matrix-space analog transmitter encoding $\mathrm{enc}(M) = (\sigma_t / G) M$. -/
noncomputable def lqrPagdEncode (m n : ℕ) (σ_t G : ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ := (σ_t / G) • M
/-- Matrix-space analog receiver decoding $\mathrm{dec}(Y) = (G / \sigma_t) Y$. -/
noncomputable def lqrPagdDecode (m n : ℕ) (σ_t G : ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ := (G / σ_t) • Y
/-- Single matrix-space `PAGD` policy update step
$K - \eta\,\mathrm{dec}(\mathrm{enc}(\nabla J(K)) + N_t)$. -/
noncomputable def lqrPagdStep (m n : ℕ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (η G σ_t : ℝ) (K N_t : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  K - η • lqrPagdDecode m n σ_t G (lqrPagdEncode m n σ_t G (grad K) + N_t)
/-- Infinite-horizon matrix-space `PAGD` policy sequence generated by power schedule `σ : ℕ → ℝ`,
initial policy `K₀`, and additive matrix channel noise `noise : ℕ → Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def lqrPagdIter (m n : ℕ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (η G : ℝ) (σ : ℕ → ℝ) (K₀ : Matrix (Fin m) (Fin n) ℝ)
    (noise : ℕ → Matrix (Fin m) (Fin n) ℝ) : ℕ → Matrix (Fin m) (Fin n) ℝ
  | 0 => K₀
  | t + 1 => lqrPagdStep m n grad η G (σ t) (lqrPagdIter m n grad η G σ K₀ noise t) (noise t)
/-- Finite-horizon matrix-space `PAGD` policy sequence associated with a horizon-`T` power schedule
`σ : Fin T → ℝ` (extended by zero past `T`), so `lqrPagdFinIter ... T` is the terminal policy
$K_T$. -/
noncomputable def lqrPagdFinIter (m n T : ℕ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (η G : ℝ) (σ : Fin T → ℝ) (K₀ : Matrix (Fin m) (Fin n) ℝ)
    (noise : ℕ → Matrix (Fin m) (Fin n) ℝ) : ℕ → Matrix (Fin m) (Fin n) ℝ :=
  lqrPagdIter m n grad η G (fun t ↦ if h : t < T then σ ⟨t, h⟩ else 0) K₀ noise

section MatrixRolloutEqs
variable (m n T : ℕ) (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
  (η G σ_t : ℝ) (σ_nat : ℕ → ℝ) (σ : Fin T → ℝ)
  (M Y K₀ K N_t : Matrix (Fin m) (Fin n) ℝ) (ns : ℕ → Matrix (Fin m) (Fin n) ℝ)
/-- Unfolding identity for `lqrPagdEncode`. -/
theorem lqrPagdEncode_def : lqrPagdEncode m n σ_t G M = (σ_t / G) • M := rfl
/-- Encoding the zero matrix yields zero. -/
@[simp, grind =] theorem lqrPagdEncode_zero : lqrPagdEncode m n σ_t G 0 = 0 := by
  simp [lqrPagdEncode]
/-- Unfolding identity for `lqrPagdDecode`. -/
theorem lqrPagdDecode_def : lqrPagdDecode m n σ_t G Y = (G / σ_t) • Y := rfl
/-- Decoding the zero matrix yields zero. -/
@[simp, grind =] theorem lqrPagdDecode_zero : lqrPagdDecode m n σ_t G 0 = 0 := by
  simp [lqrPagdDecode]
/-- Unfolding identity for `lqrPagdStep`. -/
theorem lqrPagdStep_def : lqrPagdStep m n grad η G σ_t K N_t =
    K - η • lqrPagdDecode m n σ_t G (lqrPagdEncode m n σ_t G (grad K) + N_t) := rfl
/-- Structural recursion identity for `lqrPagdIter`. -/
theorem lqrPagdIter_def : lqrPagdIter m n grad η G σ_nat K₀ ns =
    Nat.rec K₀ (fun t Kt ↦ lqrPagdStep m n grad η G (σ_nat t) Kt (ns t)) := by
  funext t; induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun Kt ↦ lqrPagdStep m n grad η G (σ_nat t) Kt (ns t)) ih
/-- Initial condition `lqrPagdIter ... 0 = K₀`. -/
@[simp, grind =] theorem lqrPagdIter_zero : lqrPagdIter m n grad η G σ_nat K₀ ns 0 = K₀ := rfl
/-- One-step recursion for `lqrPagdIter`. -/
@[simp, grind =] theorem lqrPagdIter_succ (t : ℕ) : lqrPagdIter m n grad η G σ_nat K₀ ns (t + 1) =
    lqrPagdStep m n grad η G (σ_nat t) (lqrPagdIter m n grad η G σ_nat K₀ ns t) (ns t) := rfl
/-- Unfolding identity for `lqrPagdFinIter`. -/
theorem lqrPagdFinIter_def : lqrPagdFinIter m n T grad η G σ K₀ ns =
    lqrPagdIter m n grad η G (fun t ↦ if h : t < T then σ ⟨t, h⟩ else 0) K₀ ns := rfl
/-- Initial condition `lqrPagdFinIter ... 0 = K₀`. -/
@[simp, grind =] theorem lqrPagdFinIter_zero : lqrPagdFinIter m n T grad η G σ K₀ ns 0 = K₀ := rfl
/-- For `t < T`, `lqrPagdFinIter` advances via `lqrPagdStep` with power coefficient `σ ⟨t, ht⟩`. -/
@[simp, grind =] theorem lqrPagdFinIter_succ_of_lt {t : ℕ} (ht : t < T) :
    lqrPagdFinIter m n T grad η G σ K₀ ns (t + 1) =
      lqrPagdStep m n grad η G (σ ⟨t, ht⟩) (lqrPagdFinIter m n T grad η G σ K₀ ns t) (ns t) := by
  simp [lqrPagdFinIter, ht]
/-- Equivariance of `lqrPagdEncode` and `pagdEncode` under `flatMatrixEquiv`. -/
theorem flatMatrixEquiv_lqrPagdEncode : flatMatrixEquiv m n (lqrPagdEncode m n σ_t G M) =
    pagdEncode (m * n) σ_t G (flatMatrixEquiv m n M) := by
  rw [lqrPagdEncode_def, pagdEncode_def, map_smul]
/-- Equivariance of `lqrPagdDecode` and `pagdDecode` under `flatMatrixEquiv`. -/
theorem flatMatrixEquiv_lqrPagdDecode : flatMatrixEquiv m n (lqrPagdDecode m n σ_t G Y) =
    pagdDecode (m * n) σ_t G (flatMatrixEquiv m n Y) := by
  rw [lqrPagdDecode_def, pagdDecode_def, map_smul]
/-- Equivariance of `lqrPagdStep` and `pagdStep` under `flatMatrixEquiv`. -/
theorem flatMatrixEquiv_lqrPagdStep : flatMatrixEquiv m n (lqrPagdStep m n grad η G σ_t K N_t) =
    pagdStep (m * n) (fun x ↦ flatMatrixEquiv m n (grad ((flatMatrixEquiv m n).symm x)))
      η G σ_t (flatMatrixEquiv m n K) (flatMatrixEquiv m n N_t) := by
  rw [lqrPagdStep_def, pagdStep_def, map_sub, map_smul, flatMatrixEquiv_lqrPagdDecode, map_add,
    flatMatrixEquiv_lqrPagdEncode, LinearEquiv.symm_apply_apply]
/-- Equivariance of `lqrPagdIter` and `pagdIter` under `flatMatrixEquiv`. -/
theorem flatMatrixEquiv_lqrPagdIter (t : ℕ) :
    flatMatrixEquiv m n (lqrPagdIter m n grad η G σ_nat K₀ ns t) =
      pagdIter (m * n) (fun x ↦ flatMatrixEquiv m n (grad ((flatMatrixEquiv m n).symm x)))
        η G σ_nat (flatMatrixEquiv m n K₀) (fun s ↦ flatMatrixEquiv m n (ns s)) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [lqrPagdIter_succ, pagdIter_succ, flatMatrixEquiv_lqrPagdStep, ih]
/-- Exact equivariance between matrix-space `lqrPagdFinIter` and Euclidean `pagdFinIter`. -/
theorem flatMatrixEquiv_lqrPagdFinIter (t : ℕ) :
    flatMatrixEquiv m n (lqrPagdFinIter m n T grad η G σ K₀ ns t) =
      pagdFinIter (m * n) T (fun x ↦ flatMatrixEquiv m n (grad ((flatMatrixEquiv m n).symm x)))
        η G σ (flatMatrixEquiv m n K₀) (fun s ↦ flatMatrixEquiv m n (ns s)) t := by
  rw [lqrPagdFinIter_def, pagdFinIter_def, flatMatrixEquiv_lqrPagdIter]
end MatrixRolloutEqs

/-- Decoded matrix update rule $K_{t+1} = K_t - \eta (\nabla J(K_t) + \frac{G}{\sigma_t} N_t)$
when $G \ne 0$ and $\sigma_t \ne 0$. -/
theorem lqrPagdStep_eq {m n : ℕ} (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (η : ℝ) {G σ_t : ℝ} (hG : G ≠ 0) (hσ : σ_t ≠ 0) (K N_t : Matrix (Fin m) (Fin n) ℝ) :
    lqrPagdStep m n grad η G σ_t K N_t = K - η • (grad K + (G / σ_t) • N_t) := by
  rw [lqrPagdStep_def, lqrPagdDecode_def, lqrPagdEncode_def, smul_add, smul_smul,
    show G / σ_t * (σ_t / G) = 1 by field_simp, one_smul]
/-- Independent zero-mean matrix channel noise sequence $\{N_t\}_{t \ge 0}$ with Frobenius second
moment $\mathbb{E}[\|N_t\|_F^2] = \sigma_N^2$. -/
def IsZeroMeanBoundedVarMatrixNoise (m n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) (noise : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ) (σ_N : ℝ) : Prop :=
  0 ≤ σ_N ∧ iIndepFun (fun t ω (i : Fin m) (j : Fin n) ↦ noise t ω i j) μP ∧
    (∀ t : ℕ, MemLp (fun ω ↦ flatMatrixEquiv m n (noise t ω)) 2 μP) ∧
    (∀ (t : ℕ) (i : Fin m) (j : Fin n), ∫ ω, noise t ω i j ∂μP = 0) ∧
    ∀ t : ℕ, ∫ ω, ‖noise t ω‖ ^ 2 ∂μP = σ_N ^ 2
/-- Unfolding identity for `IsZeroMeanBoundedVarMatrixNoise`. -/
theorem isZeroMeanBoundedVarMatrixNoise_def (m n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) (noise : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ) (σ_N : ℝ) :
    IsZeroMeanBoundedVarMatrixNoise m n μP noise σ_N =
      (0 ≤ σ_N ∧ iIndepFun (fun t ω (i : Fin m) (j : Fin n) ↦ noise t ω i j) μP ∧
        (∀ t : ℕ, MemLp (fun ω ↦ flatMatrixEquiv m n (noise t ω)) 2 μP) ∧
        (∀ (t : ℕ) (i : Fin m) (j : Fin n), ∫ ω, noise t ω i j ∂μP = 0) ∧
        ∀ t : ℕ, ∫ ω, ‖noise t ω‖ ^ 2 ∂μP = σ_N ^ 2) := rfl
/-- Equivalence unfolding `IsZeroMeanBoundedVarMatrixNoise`. -/
@[simp, grind =] theorem isZeroMeanBoundedVarMatrixNoise_iff {m n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μP : Measure Ω} {noise : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {σ_N : ℝ} :
    IsZeroMeanBoundedVarMatrixNoise m n μP noise σ_N ↔
      0 ≤ σ_N ∧ iIndepFun (fun t ω (i : Fin m) (j : Fin n) ↦ noise t ω i j) μP ∧
        (∀ t : ℕ, MemLp (fun ω ↦ flatMatrixEquiv m n (noise t ω)) 2 μP) ∧
        (∀ (t : ℕ) (i : Fin m) (j : Fin n), ∫ ω, noise t ω i j ∂μP = 0) ∧
        ∀ t : ℕ, ∫ ω, ‖noise t ω‖ ^ 2 ∂μP = σ_N ^ 2 := Iff.rfl
/-- Any measure supporting `IsZeroMeanBoundedVarMatrixNoise` is a probability measure. -/
theorem IsZeroMeanBoundedVarMatrixNoise.isProbabilityMeasure {m n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μP : Measure Ω} {noise : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {σ_N : ℝ}
    (h : IsZeroMeanBoundedVarMatrixNoise m n μP noise σ_N) : IsProbabilityMeasure μP :=
  h.2.1.isProbabilityMeasure
private lemma measurable_entryToFlat (m n : ℕ) :
    Measurable fun M : Fin m → Fin n → ℝ ↦ flatMatrixEquiv m n (Matrix.of M) := by
  have hc : Continuous fun (M : Fin m → Fin n → ℝ) (k : Fin (m * n)) ↦
      M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 :=
    continuous_pi fun k ↦ (continuous_apply (finProdFinEquiv.symm k).2).comp
      (continuous_apply (finProdFinEquiv.symm k).1)
  exact ((PiLp.continuous_toLp 2 _).comp hc).measurable
private lemma measurable_flatToEntry (m n : ℕ) :
    Measurable fun v : EuclideanSpace ℝ (Fin (m * n)) ↦
      fun (i : Fin m) (j : Fin n) ↦ (flatMatrixEquiv m n).symm v i j :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    ((continuous_apply (finProdFinEquiv (i, j))).comp (PiLp.continuous_ofLp 2 _)).measurable
/-- Exact equivalence between `IsZeroMeanBoundedVarMatrixNoise m n` and Euclidean
`IsZeroMeanBoundedVarNoise (m * n)` under `flatMatrixEquiv m n`. -/
theorem isZeroMeanBoundedVarMatrixNoise_iff_flat (m n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) (noise : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ) (σ_N : ℝ) :
    IsZeroMeanBoundedVarMatrixNoise m n μP noise σ_N ↔
      IsZeroMeanBoundedVarNoise (m * n) μP (fun t ω ↦ flatMatrixEquiv m n (noise t ω)) σ_N := by
  rw [isZeroMeanBoundedVarMatrixNoise_iff, isZeroMeanBoundedVarNoise_iff]
  refine and_congr_right fun _ ↦ ?_
  have hindep_iff : iIndepFun (fun t ω (i : Fin m) (j : Fin n) ↦ noise t ω i j) μP ↔
      iIndepFun (fun t ω ↦ flatMatrixEquiv m n (noise t ω)) μP := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hc := h.comp (fun _ M ↦ flatMatrixEquiv m n (Matrix.of M))
        (fun _ ↦ measurable_entryToFlat m n)
      rwa [show (fun t ↦ (fun M ↦ flatMatrixEquiv m n (Matrix.of M)) ∘
          fun ω (i : Fin m) (j : Fin n) ↦ noise t ω i j) =
          fun t ω ↦ flatMatrixEquiv m n (noise t ω) by ext t ω k; rfl] at hc
    · have hc := h.comp (fun _ v (i : Fin m) (j : Fin n) ↦ (flatMatrixEquiv m n).symm v i j)
        (fun _ ↦ measurable_flatToEntry m n)
      rwa [show (fun t ↦ (fun v (i : Fin m) (j : Fin n) ↦ (flatMatrixEquiv m n).symm v i j) ∘
          fun ω ↦ flatMatrixEquiv m n (noise t ω)) =
          fun t ω (i : Fin m) (j : Fin n) ↦ noise t ω i j by
        ext t ω i j
        change (flatMatrixEquiv m n).symm (flatMatrixEquiv m n (noise t ω)) i j = noise t ω i j
        rw [LinearEquiv.symm_apply_apply]] at hc
  refine ⟨fun ⟨hind, hLp, hmean, hvar⟩ ↦ ?_, fun ⟨hind, hLp, hmean, hvar⟩ ↦ ?_⟩
  · have := hind.isProbabilityMeasure
    refine ⟨hindep_iff.mp hind, hLp, fun t ↦ ?_, fun t ↦ by simpa using hvar t⟩
    ext k; let proj_k : EuclideanSpace ℝ (Fin (m * n)) →L[ℝ] ℝ := EuclideanSpace.proj k
    change proj_k (∫ ω, flatMatrixEquiv m n (noise t ω) ∂μP) = 0
    rw [← proj_k.integral_comp_comm ((hLp t).integrable one_le_two)]
    exact hmean t (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  · have := hind.isProbabilityMeasure
    refine ⟨hindep_iff.mpr hind, hLp, fun t i j ↦ ?_, fun t ↦ by simpa using hvar t⟩
    let proj_ij : EuclideanSpace ℝ (Fin (m * n)) →L[ℝ] ℝ :=
      EuclideanSpace.proj (finProdFinEquiv (i, j))
    have hcomm := proj_ij.integral_comp_comm ((hLp t).integrable one_le_two)
    rw [show (fun ω ↦ proj_ij (flatMatrixEquiv m n (noise t ω))) = fun ω ↦ noise t ω i j by
      ext ω; simp [proj_ij]] at hcomm
    rw [hcomm, hmean t, map_zero]
/-- Almost-sure matrix channel noise Frobenius norm bound $\|N_t\|_F \le \Delta$ ($\Delta \ge 0$)
for $0 \le t < T$. -/
def IsAlmostSurelyBoundedMatrixNoise (m n T : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) (noise : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ) (Δ : ℝ) : Prop :=
  0 ≤ Δ ∧ ∀ t < T, ∀ᵐ ω ∂μP, ‖noise t ω‖ ≤ Δ
/-- Unfolding identity for `IsAlmostSurelyBoundedMatrixNoise`. -/
theorem isAlmostSurelyBoundedMatrixNoise_def (m n T : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) (noise : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ) (Δ : ℝ) :
    IsAlmostSurelyBoundedMatrixNoise m n T μP noise Δ =
      (0 ≤ Δ ∧ ∀ t < T, ∀ᵐ ω ∂μP, ‖noise t ω‖ ≤ Δ) := rfl
/-- Equivalence unfolding `IsAlmostSurelyBoundedMatrixNoise`. -/
@[simp, grind =] theorem isAlmostSurelyBoundedMatrixNoise_iff {m n T : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μP : Measure Ω} {noise : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {Δ : ℝ} :
    IsAlmostSurelyBoundedMatrixNoise m n T μP noise Δ ↔
      0 ≤ Δ ∧ ∀ t < T, ∀ᵐ ω ∂μP, ‖noise t ω‖ ≤ Δ := Iff.rfl
/-- Exact equivalence between `IsAlmostSurelyBoundedMatrixNoise m n T` and Euclidean
`IsAlmostSurelyBoundedNoise (m * n) T` under `flatMatrixEquiv m n`. -/
theorem isAlmostSurelyBoundedMatrixNoise_iff_flat (m n T : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) (noise : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ) (Δ : ℝ) :
    IsAlmostSurelyBoundedMatrixNoise m n T μP noise Δ ↔
      IsAlmostSurelyBoundedNoise (m * n) T μP
        (fun t ω ↦ flatMatrixEquiv m n (noise t ω)) Δ := by
  simp [isAlmostSurelyBoundedMatrixNoise_iff, isAlmostSurelyBoundedNoise_iff]
/-- Symmetric matrix Rademacher noise sequence $N_t(\omega) = \pm M_0$ on
`Matrix (Fin m) (Fin n) ℝ`. -/
def matrixRademacherNoise (m n : ℕ) (M₀ : Matrix (Fin m) (Fin n) ℝ)
    (t : ℕ) (ω : RademacherSpace) : Matrix (Fin m) (Fin n) ℝ := if ω t then M₀ else -M₀
/-- Unfolding identity for `matrixRademacherNoise`. -/
theorem matrixRademacherNoise_def (m n : ℕ) (M₀ : Matrix (Fin m) (Fin n) ℝ)
    (t : ℕ) (ω : RademacherSpace) :
    matrixRademacherNoise m n M₀ t ω = if ω t then M₀ else -M₀ := rfl
/-- Pointwise constant Frobenius norm `‖matrixRademacherNoise m n M₀ t ω‖ = ‖M₀‖`. -/
@[simp, grind =] theorem norm_matrixRademacherNoise (m n : ℕ) (M₀ : Matrix (Fin m) (Fin n) ℝ)
    (t : ℕ) (ω : RademacherSpace) : ‖matrixRademacherNoise m n M₀ t ω‖ = ‖M₀‖ := by
  rw [matrixRademacherNoise_def]; split_ifs <;> simp
/-- Equivariance of `matrixRademacherNoise` and `rademacherNoise` under `flatMatrixEquiv`. -/
theorem flatMatrixEquiv_matrixRademacherNoise (m n : ℕ) (M₀ : Matrix (Fin m) (Fin n) ℝ)
    (t : ℕ) (ω : RademacherSpace) : flatMatrixEquiv m n (matrixRademacherNoise m n M₀ t ω) =
      rademacherNoise (m * n) (flatMatrixEquiv m n M₀) t ω := by
  rw [matrixRademacherNoise_def, rademacherNoise_def]; split_ifs <;> simp
/-- `matrixRademacherNoise m n M₀` satisfies `IsZeroMeanBoundedVarMatrixNoise` on
`rademacherMeasure` with standard deviation `‖M₀‖`. -/
theorem isZeroMeanBoundedVarMatrixNoise_matrixRademacherNoise (m n : ℕ)
    (M₀ : Matrix (Fin m) (Fin n) ℝ) : IsZeroMeanBoundedVarMatrixNoise m n rademacherMeasure
      (matrixRademacherNoise m n M₀) ‖M₀‖ := by
  rw [isZeroMeanBoundedVarMatrixNoise_iff_flat]
  simpa only [flatMatrixEquiv_matrixRademacherNoise, norm_flatMatrixEquiv] using
    isZeroMeanBoundedVarNoise_rademacherNoise (m * n) (flatMatrixEquiv m n M₀)
/-- `matrixRademacherNoise m n M₀` satisfies `IsAlmostSurelyBoundedMatrixNoise` on
`rademacherMeasure` with bound `‖M₀‖`. -/
theorem isAlmostSurelyBoundedMatrixNoise_matrixRademacherNoise (m n T : ℕ)
    (M₀ : Matrix (Fin m) (Fin n) ℝ) : IsAlmostSurelyBoundedMatrixNoise m n T rademacherMeasure
      (matrixRademacherNoise m n M₀) ‖M₀‖ :=
  ⟨norm_nonneg M₀,
    fun t _ ↦ Eventually.of_forall fun ω ↦ (norm_matrixRademacherNoise m n M₀ t ω).le⟩

/-! ### Section 3: Main LQR Policy-Gradient Convergence Theorem -/

section MainLQRTheorem

variable {n m T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
  {Sigma_w : Matrix (Fin n) (Fin n) ℝ} {β₀ β₁ σ_w ψ J_bar η Pavg σ_N Δ : ℝ}
  {K₀ : Matrix (Fin m) (Fin n) ℝ} {noise : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}

private lemma lqr_pl_le_smooth [NeZero n]
    (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar) :
    lqrPLConst β₀ σ_w J_bar ≤ lqrSmoothConst n β₀ σ_w ψ J_bar := by
  have hn : 0 < n := NeZero.pos n
  have hζ2 : 2 ≤ lqrZeta β₀ σ_w J_bar := two_le_lqrZeta_of_nonempty hn hP
  rcases (isLQRParamBound_iff A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar).mp hP with
    ⟨_, hβ₀, hβ01, hβ1_1, _, hψ, hJ, _⟩
  have hβ₀_le1 : β₀ ≤ 1 := hβ01.trans hβ1_1
  have hn_sqrt : (1 : ℝ) ≤ √(n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))
  have hζ4 : (16 : ℝ) ≤ lqrZeta β₀ σ_w J_bar ^ 4 :=
    (by norm_num : (16 : ℝ) = 2 ^ 4).trans_le (pow_le_pow_left₀ (by norm_num) hζ2 4)
  have hζ8 : (1 : ℝ) ≤ lqrZeta β₀ σ_w J_bar ^ 8 :=
    (by norm_num : (1 : ℝ) ≤ 2 ^ 8).trans (pow_le_pow_left₀ (by norm_num) hζ2 8)
  have hμ_le : lqrPLConst β₀ σ_w J_bar ≤ 2 * J_bar := by
    rw [lqrPLConst_def]; exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  refine hμ_le.trans ?_
  rw [lqrSmoothConst_def, le_div_iff₀ hβ₀]
  have hprod : (1 : ℝ) ≤ √(n : ℝ) * ψ ^ 2 * lqrZeta β₀ σ_w J_bar ^ 8 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hn_sqrt (by nlinarith only [hψ])) hζ8
  have hmul : 112 * J_bar ≤ 112 * √(n : ℝ) * J_bar * ψ ^ 2 * lqrZeta β₀ σ_w J_bar ^ 8 :=
    ((mul_one (112 * J_bar)).symm.trans_le
      (mul_le_mul_of_nonneg_left hprod (by positivity))).trans_eq (by ring)
  nlinarith

private lemma lqr_flat_domain_bridge [NeZero n]
    (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar)
    (hK₀ : K₀ ∈ lqrSublevelSet A B Q R Sigma_w J_bar) :
    let f_flat : EuclideanSpace ℝ (Fin (m * n)) → ℝ :=
      fun x ↦ lqrCost A B Q R Sigma_w ((flatMatrixEquiv m n).symm x)
    let grad_flat : EuclideanSpace ℝ (Fin (m * n)) → EuclideanSpace ℝ (Fin (m * n)) :=
      fun x ↦ flatMatrixEquiv m n (lqrGrad A B Q R Sigma_w ((flatMatrixEquiv m n).symm x))
    let S : Set (EuclideanSpace ℝ (Fin (m * n))) :=
      {x | (closedLoopMatrix A B ((flatMatrixEquiv m n).symm x)).IsSchurStable}
    let X : Set (EuclideanSpace ℝ (Fin (m * n))) :=
      {x | (flatMatrixEquiv m n).symm x ∈ lqrSublevelSet A B Q R Sigma_w J_bar}
    let x_star : EuclideanSpace ℝ (Fin (m * n)) := flatMatrixEquiv m n (lqrOptPolicy A B Q R)
    let x₀ : EuclideanSpace ℝ (Fin (m * n)) := flatMatrixEquiv m n K₀
    let G := lqrGradBound β₀ σ_w ψ J_bar
    let D := lqrSmoothRadius β₀ σ_w ψ J_bar
    let L := lqrSmoothConst n β₀ σ_w ψ J_bar
    let μ := lqrPLConst β₀ σ_w J_bar
    (∀ x, x ∈ X ↔ x ∈ S ∧ f_flat x ≤ J_bar) ∧
      (∀ x ∈ X, ∀ y, ‖y - x‖ ≤ D → y ∈ S) ∧ 0 < J_bar ∧ (∀ x ∈ S, f_flat x_star ≤ f_flat x) ∧
      IsLocallySmoothOn (m * n) L D X f_flat grad_flat ∧
      SatisfiesPL (m * n) μ (f_flat x_star) X f_flat grad_flat ∧
      HasBoundedGradOn (m * n) G X grad_flat ∧ x₀ ∈ X ∧
      f_flat x_star + max (f_flat x₀ - f_flat x_star) (J_bar / 4) ≤ J_bar := by
  intro f_flat grad_flat S X x_star x₀ G D L μ
  have hn : 0 < n := NeZero.pos n
  have hζ_pos : 0 < lqrZeta β₀ σ_w J_bar := by linarith [two_le_lqrZeta_of_nonempty hn hP]
  have hP_copy := hP
  rcases (isLQRParamBound_iff A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar).mp hP with
    ⟨hctrl, hβ₀, _, _, hσ, hψ, hJ, hR_symm, hR_lo, _, hQ_symm, hQ_lo, _, hSw_symm, hSw_lo,
      _, hJstar⟩
  have hQ_pd := posDef_of_sub_smul_one_posSemidef hQ_symm hβ₀ hQ_lo
  have hR_pd := posDef_of_sub_smul_one_posSemidef hR_symm hβ₀ hR_lo
  have hSw_psd := posSemidef_of_sub_smul_one_posSemidef hSw_symm (sq_pos_of_pos hσ) hSw_lo
  have hX : ∀ x, x ∈ X ↔ x ∈ S ∧ f_flat x ≤ J_bar := fun x ↦
    mem_lqrSublevelSet_iff A B Q R Sigma_w J_bar ((flatMatrixEquiv m n).symm x)
  have hSD : ∀ x ∈ X, ∀ y, ‖y - x‖ ≤ D → y ∈ S := fun x hx y hdist ↦
    isSchurStable_of_norm_sub_le_lqrSmoothRadius hP_copy hx
      (by rwa [← map_sub, norm_flatMatrixEquiv_symm])
  have hf_star : f_flat x_star = lqrOptValue A B Q R Sigma_w := by
    dsimp only [f_flat, x_star]; rw [LinearEquiv.symm_apply_apply, ← lqrOptValue_def]
  have hmin : ∀ x ∈ S, f_flat x_star ≤ f_flat x := fun x hx ↦
    hf_star ▸ lqrOptValue_le_lqrCost hctrl hQ_pd hR_pd hSw_psd hx
  have hL_pos : 0 < L := by
    dsimp only [L]; rw [lqrSmoothConst_def]
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  have hD_pos : 0 < D := by dsimp only [D]; rw [lqrSmoothRadius_def]; positivity
  have hsmooth : IsLocallySmoothOn (m * n) L D X f_flat grad_flat := by
    rw [isLocallySmoothOn_iff]
    refine ⟨hL_pos, hD_pos, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
    · have hf := hasFDerivAt_lqrCost_flat hQ_symm hR_symm hSw_symm (hSD x hx y hy)
      rwa [LinearEquiv.apply_symm_apply] at hf
    · have hlip := norm_lqrGrad_sub_le_lqrSmoothConst hP_copy hx
        (by rwa [← map_sub, norm_flatMatrixEquiv_symm])
      dsimp only [grad_flat]
      rw [norm_sub_rev, ← map_sub, norm_flatMatrixEquiv, norm_sub_rev (x : _)]
      exact hlip.trans_eq (by rw [← map_sub, norm_flatMatrixEquiv_symm])
  have hμ_pos : 0 < μ := by dsimp only [μ]; rw [lqrPLConst_def]; positivity
  have hPL : SatisfiesPL (m * n) μ (f_flat x_star) X f_flat grad_flat := by
    rw [satisfiesPL_iff]; refine ⟨hμ_pos, fun x hx ↦ ?_⟩
    have hpl_mat := lqrPLConst_mul_sub_le_norm_lqrGrad_sq hP_copy hx
    rw [hf_star]; dsimp only [f_flat, grad_flat]
    rw [norm_flatMatrixEquiv, one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * μ)]
    linarith
  have hG_pos : 0 < G := by dsimp only [G]; rw [lqrGradBound_def]; positivity
  have hbdd : HasBoundedGradOn (m * n) G X grad_flat := by
    rw [hasBoundedGradOn_iff]; refine ⟨hG_pos, fun x hx ↦ ?_⟩
    dsimp only [grad_flat]; rw [norm_flatMatrixEquiv]
    exact norm_lqrGrad_le_lqrGradBound hP_copy hx
  have hx₀ : x₀ ∈ X := by
    dsimp only [X, x₀]; rwa [Set.mem_ofPred_eq, LinearEquiv.symm_apply_apply]
  have hinit : f_flat x_star + max (f_flat x₀ - f_flat x_star) (J_bar / 4) ≤ J_bar := by
    have hfx₀ : f_flat x₀ = lqrCost A B Q R Sigma_w K₀ := by
      dsimp only [f_flat, x₀]; rw [LinearEquiv.symm_apply_apply]
    have hK₀_cost := ((mem_lqrSublevelSet_iff A B Q R Sigma_w J_bar K₀).mp hK₀).2
    rw [hf_star, hfx₀]
    rcases le_total (lqrCost A B Q R Sigma_w K₀ - lqrOptValue A B Q R Sigma_w) (J_bar / 4) with
      hle | hle
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hle]; linarith
  exact ⟨hX, hSD, hJ, hmin, hsmooth, hPL, hbdd, hx₀, hinit⟩

private lemma lqr_mul_lt_one {μ L D G η : ℝ} (hL : 0 < L) (hμL : μ ≤ L) (hη0 : 0 < η)
    (hη_ub : η < min (D / G) (1 / (4 * L))) : μ * η < 1 := by
  have h1 := mul_lt_mul_of_pos_left (lt_of_lt_of_le hη_ub (min_le_right _ _)) hL
  have h2 : L * (1 / (4 * L)) = 1 / 4 := by have := hL.ne'; field_simp
  nlinarith [mul_le_mul_of_nonneg_right hμL hη0.le]

/-- **Power-constrained policy gradient convergence for LQR (`CtG` allocation)**: for any nonempty
controllable LQR system satisfying `IsLQRParamBound`, any stabilizing initial gain
$K_0 \in \mathcal{K}(\bar{J})$, channel noise satisfying `IsZeroMeanBoundedVarMatrixNoise` and
`IsAlmostSurelyBoundedMatrixNoise`, step-size $0 < \eta < \min(D / G, 1 / (4L))$, and average power
budget $\sigma_{\mathrm{lb}}^2 \le \bar{\sigma}_p^2$ ($\bar{\sigma}_p^2 > 0$), all matrix `PAGD`
iterates $K_t$ ($t \le T$) remain almost surely in the stabilizing sublevel set
$\mathcal{K}(\bar{J})$ and the expected terminal policy suboptimality $\mathbb{E}[J(K_T) - J^\star]$
satisfies the sharp `CtG` water-filling bound (with the square restored on the geometric-phase
sum). -/
theorem thm_lqr_pagd [NeZero n] [NeZero T]
    (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar)
    (hK₀ : K₀ ∈ lqrSublevelSet A B Q R Sigma_w J_bar)
    (hnoise : IsZeroMeanBoundedVarMatrixNoise m n μP noise σ_N)
    (hbdd_noise : IsAlmostSurelyBoundedMatrixNoise m n T μP noise Δ)
    (hη0 : 0 < η)
    (hη_ub : η < min (lqrSmoothRadius β₀ σ_w ψ J_bar / lqrGradBound β₀ σ_w ψ J_bar)
      (1 / (4 * lqrSmoothConst n β₀ σ_w ψ J_bar)))
    (hPavg : 0 < Pavg)
    (hbudget : localPowerLowerBoundSq (lqrGradBound β₀ σ_w ψ J_bar) Δ η
      (lqrSmoothRadius β₀ σ_w ψ J_bar) (lqrPLConst β₀ σ_w J_bar) J_bar ≤ Pavg) :
    let G := lqrGradBound β₀ σ_w ψ J_bar; let D := lqrSmoothRadius β₀ σ_w ψ J_bar
    let L := lqrSmoothConst n β₀ σ_w ψ J_bar; let μ := lqrPLConst β₀ σ_w J_bar
    let σ_lb := localPowerLowerBound G Δ η D μ J_bar; let σ := ctgPower T Pavg μ η σ_lb
    let tsw := ctgSwitchIdx T Pavg μ η σ_lb; let γ := contrFactor μ η
    (∀ᵐ ω ∂μP, ∀ t ≤ T,
        lqrPagdFinIter m n T (lqrGrad A B Q R Sigma_w) η G σ K₀ (fun s ↦ noise s ω) t ∈
          lqrSublevelSet A B Q R Sigma_w J_bar) ∧
      ∫ ω, (lqrCost A B Q R Sigma_w
          (lqrPagdFinIter m n T (lqrGrad A B Q R Sigma_w) η G σ K₀ (fun s ↦ noise s ω) T) -
            lqrOptValue A B Q R Sigma_w) ∂μP ≤
        (1 - μ * η) ^ T * (lqrCost A B Q R Sigma_w K₀ - lqrOptValue A B Q R Sigma_w) +
          L * G ^ 2 * η ^ 2 * σ_N ^ 2 *
            ((∑ t ∈ Finset.Iio tsw, γ ^ (2 * (T - (t : ℕ) - 1))) / σ_lb ^ 2 +
              (∑ t ∈ Finset.Ici tsw, γ ^ (T - (t : ℕ) - 1)) ^ 2 /
                ((T : ℝ) * Pavg - (tsw : ℝ) * σ_lb ^ 2)) := by
  intro G D L μ σ_lb σ tsw γ
  obtain ⟨hX, hSD, hJ, hmin, hsmooth, hPL, hbdd, hx₀, hinit⟩ := lqr_flat_domain_bridge hP hK₀
  have hdom := local_pagd_on_domain hX hSD hJ hmin hsmooth hPL hbdd
    ((isZeroMeanBoundedVarMatrixNoise_iff_flat m n μP noise σ_N).mp hnoise)
    ((isAlmostSurelyBoundedMatrixNoise_iff_flat m n T μP noise Δ).mp hbdd_noise)
    hη0 hη_ub (lqr_mul_lt_one hsmooth.1 (lqr_pl_le_smooth hP) hη0 hη_ub) hPavg hbudget hx₀ hinit
  dsimp only at hdom
  refine ⟨?_, ?_⟩
  · filter_upwards [hdom.1] with ω hω t ht
    have hm := hω t ht; rw [← flatMatrixEquiv_lqrPagdFinIter] at hm
    change (flatMatrixEquiv m n).symm (flatMatrixEquiv m n _) ∈ lqrSublevelSet A B Q R Sigma_w J_bar
      at hm
    rwa [LinearEquiv.symm_apply_apply] at hm
  · have hbound := hdom.2
    simp only [← flatMatrixEquiv_lqrPagdFinIter, LinearEquiv.symm_apply_apply,
      ← lqrOptValue_def] at hbound
    exact hbound

private lemma prob_eq_one_of_ae_mem [IsProbabilityMeasure μP] {p : Ω → Prop}
    (h : ∀ᵐ ω ∂μP, p ω) : μP {ω | p ω} = 1 := by
  have hc : μP {ω | p ω}ᶜ = 0 := ae_iff.mp h
  exact le_antisymm prob_le_one
    (by simpa [hc] using measure_univ_le_add_compl (μ := μP) (s := {ω | p ω}))

/-- Literal probability-one stabilizing sublevel invariance
$\mu_P(\{\omega : K_t(\omega) \in \mathcal{K}(\bar{J})\}) = 1$ for every $t \le T$ under the
hypotheses of `thm_lqr_pagd`. -/
theorem thm_lqr_pagd_prob_mem_sublevelSet_eq_one [NeZero n] [NeZero T]
    (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar)
    (hK₀ : K₀ ∈ lqrSublevelSet A B Q R Sigma_w J_bar)
    (hnoise : IsZeroMeanBoundedVarMatrixNoise m n μP noise σ_N)
    (hbdd_noise : IsAlmostSurelyBoundedMatrixNoise m n T μP noise Δ)
    (hη0 : 0 < η)
    (hη_ub : η < min (lqrSmoothRadius β₀ σ_w ψ J_bar / lqrGradBound β₀ σ_w ψ J_bar)
      (1 / (4 * lqrSmoothConst n β₀ σ_w ψ J_bar)))
    (hPavg : 0 < Pavg)
    (hbudget : localPowerLowerBoundSq (lqrGradBound β₀ σ_w ψ J_bar) Δ η
      (lqrSmoothRadius β₀ σ_w ψ J_bar) (lqrPLConst β₀ σ_w J_bar) J_bar ≤ Pavg) :
    let G := lqrGradBound β₀ σ_w ψ J_bar; let D := lqrSmoothRadius β₀ σ_w ψ J_bar
    let μ := lqrPLConst β₀ σ_w J_bar; let σ_lb := localPowerLowerBound G Δ η D μ J_bar
    let σ := ctgPower T Pavg μ η σ_lb
    ∀ t ≤ T, μP {ω |
      lqrPagdFinIter m n T (lqrGrad A B Q R Sigma_w) η G σ K₀ (fun s ↦ noise s ω) t ∈
        lqrSublevelSet A B Q R Sigma_w J_bar} = 1 := by
  intro G D μ σ_lb σ t ht; have := hnoise.isProbabilityMeasure
  have hae := (thm_lqr_pagd hP hK₀ hnoise hbdd_noise hη0 hη_ub hPavg hbudget).1
  exact prob_eq_one_of_ae_mem (by filter_upwards [hae] with ω hω using hω t ht)

/-- Average expected transmitted matrix-signal power bound
$\frac{1}{T}\sum_{t=0}^{T-1} \mathbb{E}[\|\mathrm{enc}(\nabla J(K_t))\|_F^2] \le \bar{\sigma}_p^2$
under the hypotheses of `thm_lqr_pagd`. -/
theorem thm_lqr_pagd_avg_encode_power_le [NeZero n] [NeZero T]
    (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar)
    (hK₀ : K₀ ∈ lqrSublevelSet A B Q R Sigma_w J_bar)
    (hnoise : IsZeroMeanBoundedVarMatrixNoise m n μP noise σ_N)
    (hbdd_noise : IsAlmostSurelyBoundedMatrixNoise m n T μP noise Δ)
    (hη0 : 0 < η)
    (hη_ub : η < min (lqrSmoothRadius β₀ σ_w ψ J_bar / lqrGradBound β₀ σ_w ψ J_bar)
      (1 / (4 * lqrSmoothConst n β₀ σ_w ψ J_bar)))
    (hPavg : 0 < Pavg)
    (hbudget : localPowerLowerBoundSq (lqrGradBound β₀ σ_w ψ J_bar) Δ η
      (lqrSmoothRadius β₀ σ_w ψ J_bar) (lqrPLConst β₀ σ_w J_bar) J_bar ≤ Pavg) :
    let G := lqrGradBound β₀ σ_w ψ J_bar; let D := lqrSmoothRadius β₀ σ_w ψ J_bar
    let μ := lqrPLConst β₀ σ_w J_bar; let σ_lb := localPowerLowerBound G Δ η D μ J_bar
    let σ := ctgPower T Pavg μ η σ_lb
    (∑ t : Fin T, ∫ ω, ‖lqrPagdEncode m n (σ t) G
      (lqrGrad A B Q R Sigma_w
        (lqrPagdFinIter m n T (lqrGrad A B Q R Sigma_w) η G σ K₀ (fun s ↦ noise s ω) (t : ℕ)))‖ ^ 2
          ∂μP) / (T : ℝ) ≤ Pavg := by
  intro G D μ σ_lb σ
  obtain ⟨hX, hSD, hJ, _, hsmooth, hPL, hbdd, hx₀, hinit⟩ := lqr_flat_domain_bridge hP hK₀
  have hpwr := local_pagd_on_domain_avg_encode_power_le hX hSD hJ hsmooth hPL hbdd
    ((isZeroMeanBoundedVarMatrixNoise_iff_flat m n μP noise σ_N).mp hnoise)
    ((isAlmostSurelyBoundedMatrixNoise_iff_flat m n T μP noise Δ).mp hbdd_noise)
    hη0 hη_ub (lqr_mul_lt_one hsmooth.1 (lqr_pl_le_smooth hP) hη0 hη_ub) hPavg hbudget hx₀ hinit
  dsimp only at hpwr
  refine (le_of_eq ?_).trans hpwr
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [G, D, μ, σ_lb, σ]
  rw [← norm_flatMatrixEquiv, flatMatrixEquiv_lqrPagdEncode, ← flatMatrixEquiv_lqrPagdFinIter,
    LinearEquiv.symm_apply_apply]

end MainLQRTheorem

/-! ### Section 4: Controllable LQR Counterexample to the Unsquared Geometric-Tail Formula -/

section CounterexampleUnsquaredLQR

private abbrev M1 := Matrix (Fin 1) (Fin 1) ℝ

private lemma one_sub_mul_le_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * x ≤ (1 - x) ^ k
  | 0 => by simp
  | k + 1 => by
      have hmul := mul_le_mul_of_nonneg_right (one_sub_mul_le_pow hx0 hx1 k) (sub_nonneg.mpr hx1)
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)]

private lemma sq_le_quarter_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : x ^ 2 ≤ 1 / 4 := by
  have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rwa [sq_abs, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at h

private lemma matrix_fin_one_eq_smul (M : M1) : M = (M 0 0) • (1 : M1) := by
  ext i j; fin_cases i; fin_cases j; simp

private lemma norm_one_matrix_fin_one : ‖(1 : M1)‖ = 1 := by
  have hsq : ‖(1 : M1)‖ ^ 2 = 1 := by rw [← trace_transpose_mul_self_eq_norm_sq]; simp
  nlinarith [norm_nonneg (1 : M1)]

private lemma scalar_lqr_closed_forms {k : ℝ} (hk : |k| < 1) :
    (closedLoopMatrix (0 : M1) (1 : M1) (k • (1 : M1))).IsSchurStable ∧
      lqrCost (0 : M1) (1 : M1) 1 1 1 (k • (1 : M1)) = (1 + k ^ 2) / (1 - k ^ 2) ∧
      lqrGrad (0 : M1) (1 : M1) 1 1 1 (k • (1 : M1)) = (4 * k / (1 - k ^ 2) ^ 2) • (1 : M1) := by
  have hk2 : k ^ 2 < 1 := by simpa using sq_lt_sq.mpr (by simpa using hk : |k| < |1|)
  have hden : 1 - k ^ 2 ≠ 0 := by linarith
  have hcl : closedLoopMatrix (0 : M1) (1 : M1) (k • (1 : M1)) = k • 1 := by
    rw [closedLoopMatrix_def]; simp
  have hstab : (closedLoopMatrix (0 : M1) (1 : M1) (k • (1 : M1))).IsSchurStable := by
    rw [hcl]; exact Matrix.isSchurStable_smul_one (by simpa [Real.norm_eq_abs] using hk)
  have hSK : lqrStateCov (0 : M1) (1 : M1) 1 (k • (1 : M1)) = (1 / (1 - k ^ 2)) • 1 := by
    refine (eq_lqrStateCov_of_eq_add_mul_transpose hstab ?_).symm
    rw [hcl, Matrix.transpose_smul, Matrix.transpose_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    ext i j; fin_cases i; fin_cases j; simp; field_simp; ring
  have hPK : lqrPolicyCostMatrix (0 : M1) (1 : M1) 1 1 (k • (1 : M1)) =
      ((1 + k ^ 2) / (1 - k ^ 2)) • 1 := by
    refine (hstab.eq_steinSeries_of_steinLinearMap_eq ?_).symm
    rw [hcl, Matrix.steinLinearMap_apply]
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul]
    ext i j; fin_cases i; fin_cases j; simp; field_simp
  have hcost : lqrCost (0 : M1) (1 : M1) 1 1 1 (k • (1 : M1)) = (1 + k ^ 2) / (1 - k ^ 2) := by
    rw [lqrCost_eq_trace_lqrPolicyCostMatrix 1 1 1 hstab, hPK]; simp
  have hEK : lqrNaturalGrad (0 : M1) (1 : M1) 1 1 (k • (1 : M1)) =
      (2 * k / (1 - k ^ 2)) • 1 := by
    rw [lqrNaturalGrad_def, hPK, hcl]
    simp only [Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    ext i j; fin_cases i; fin_cases j; simp; field_simp; ring
  have hgrad : lqrGrad (0 : M1) (1 : M1) 1 1 1 (k • (1 : M1)) =
      (4 * k / (1 - k ^ 2) ^ 2) • 1 := by
    rw [lqrGrad_def, hEK, hSK]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    congr 1; field_simp; ring
  exact ⟨hstab, hcost, hgrad⟩

private lemma scalar_lqr_optValue_eq_one : lqrOptValue (0 : M1) (1 : M1) 1 1 1 = 1 := by
  have hctrl : Matrix.IsControllable (0 : M1) (1 : M1) := by
    rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
    intro x hx; simpa using hx 0
  obtain ⟨h0_stab, hJ0, _⟩ := scalar_lqr_closed_forms (k := 0) (by norm_num)
  simp only [zero_smul] at h0_stab hJ0
  have hle1 : lqrOptValue (0 : M1) (1 : M1) 1 1 1 ≤ 1 :=
    (lqrOptValue_le_lqrCost hctrl Matrix.PosDef.one Matrix.PosDef.one
      Matrix.PosSemidef.one h0_stab).trans_eq (by simpa using hJ0)
  have hKstar_stab :
      (closedLoopMatrix (0 : M1) (1 : M1) (lqrOptPolicy (0 : M1) (1 : M1) 1 1)).IsSchurStable :=
    isSchurStable_closedLoopMatrix_lqrOptPolicy hctrl Matrix.PosDef.one Matrix.PosDef.one
  let SKstar := lqrStateCov (0 : M1) (1 : M1) 1 (lqrOptPolicy (0 : M1) (1 : M1) 1 1)
  have hSKstar_psd : SKstar.PosSemidef :=
    hKstar_stab.transpose.posSemidef_steinSeries Matrix.PosSemidef.one
  have hSK00 : 1 ≤ SKstar 0 0 := by
    let M := closedLoopMatrix (0 : M1) (1 : M1) (lqrOptPolicy (0 : M1) (1 : M1) 1 1)
    have hq := (posSemidef_transpose_mul_mul Mᵀ hSKstar_psd).dotProduct_mulVec_nonneg
      (fun _ : Fin 1 ↦ (1 : ℝ))
    have hnn : 0 ≤ (M * SKstar * Mᵀ) 0 0 := by simpa [Matrix.mulVec, dotProduct] using hq
    have h00 := congr_fun (congr_fun (lqrStateCov_eq_add_mul_transpose 1 hKstar_stab) 0) 0
    change SKstar 0 0 = (1 : M1) 0 0 + (M * SKstar * Mᵀ) 0 0 at h00
    simp only [Matrix.one_apply_eq] at h00; linarith
  refine le_antisymm hle1 ?_; rw [lqrOptValue_def, lqrCost_def]
  let Kstar := lqrOptPolicy (0 : M1) (1 : M1) 1 1
  change 1 ≤ (((1 : M1) + Kstarᵀ * 1 * Kstar) * SKstar).trace
  have htr : (((1 : M1) + Kstarᵀ * 1 * Kstar) * SKstar).trace =
      (1 + (Kstar 0 0) ^ 2) * SKstar 0 0 := by
    simp only [Matrix.trace, Finset.univ_unique, Fin.default_eq_zero, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.transpose_apply,
      Finset.sum_singleton, mul_one]; ring
  rw [htr]; nlinarith [sq_nonneg (Kstar 0 0)]

private lemma quadGrad_pagdFinIter_one_norm_sq_integral {T : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    {η' G' σ_N : ℝ} {σ : Fin T → ℝ} {noise : ℕ → Ω → EuclideanSpace ℝ (Fin 1)}
    (hG' : 0 < G') (hσ : ∀ t : Fin T, 0 < σ t) (hnoise : IsZeroMeanBoundedVarNoise 1 μP noise σ_N) :
    ∫ ω, ‖pagdFinIter 1 T (quadGrad 1) η' G' σ 0 (fun s ↦ noise s ω) T‖ ^ 2 ∂μP =
      ∑ t : Fin T, (1 - η') ^ (2 * (T - 1 - (t : ℕ))) * ((G' * η') ^ 2 * σ_N ^ 2 / (σ t) ^ 2) := by
  have := hnoise.isProbabilityMeasure
  have hmeas_qg : Measurable (quadGrad 1) := (isSmoothObjective_quadObj 1).measurable_grad
  have hqg_eq : ∀ x : EuclideanSpace ℝ (Fin 1), quadGrad 1 x = x := fun _ ↦ rfl
  let X_iter : ℕ → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun k ω ↦ pagdFinIter 1 T (quadGrad 1) η' G' σ 0 (fun s ↦ noise s ω) k
  have hLp : ∀ k ≤ T, MemLp (X_iter k) 2 μP := by
    intro k hk; induction k with
    | zero => exact memLp_const 0
    | succ k ih =>
        have hk_lt : k < T := Nat.lt_of_succ_le hk
        rw [show X_iter (k + 1) = fun ω ↦
            (1 - η') • X_iter k ω - (G' * η' / σ ⟨k, hk_lt⟩) • noise k ω by
          ext ω i; dsimp only [X_iter]
          rw [pagdFinIter_succ_of_lt _ _ _ _ _ _ _ _ hk_lt,
            pagdStep_eq (quadGrad 1) η' hG'.ne' (hσ ⟨k, hk_lt⟩).ne', hqg_eq]
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring]
        exact ((ih hk_lt.le).const_smul (1 - η')).sub
          ((hnoise.2.2.1 k).const_smul (G' * η' / σ ⟨k, hk_lt⟩))
  let b : ℕ → ℝ := fun j ↦ (G' * η') ^ 2 * σ_N ^ 2 / (if hj : j < T then σ ⟨j, hj⟩ else 1) ^ 2
  have hunroll : ∀ k ≤ T, ∫ ω, ‖X_iter k ω‖ ^ 2 ∂μP =
      ∑ j ∈ Finset.range k, ((1 - η') ^ 2) ^ (k - 1 - j) * b j := by
    intro k hk; induction k with
    | zero => simp [X_iter]
    | succ k ih =>
        have hk_lt : k < T := Nat.lt_of_succ_le hk; let c : ℝ := G' * η' / σ ⟨k, hk_lt⟩
        have hstep_pt : ∀ ω, ‖X_iter (k + 1) ω‖ ^ 2 =
            (1 - η') ^ 2 * ‖X_iter k ω‖ ^ 2 - 2 * (1 - η') * c * ⟪X_iter k ω, noise k ω⟫ +
              c ^ 2 * ‖noise k ω‖ ^ 2 := fun ω ↦ by
          have hv : X_iter (k + 1) ω = (1 - η') • X_iter k ω - c • noise k ω := by
            ext i; dsimp only [X_iter, c]
            rw [pagdFinIter_succ_of_lt _ _ _ _ _ _ _ _ hk_lt,
              pagdStep_eq (quadGrad 1) η' hG'.ne' (hσ ⟨k, hk_lt⟩).ne', hqg_eq]
            simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hv, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring
        have hLp_k := hLp k hk_lt.le
        have hint_Xsq := (memLp_two_iff_integrable_sq_norm hLp_k.aestronglyMeasurable).mp hLp_k
        have hindep :=
          indepFun_pagdFinIter_noise hmeas_qg η' G' σ 0 hnoise.2.1 hnoise.aemeasurable k
        have hint_Xk := hLp_k.integrable one_le_two; have hint_Nk := hnoise.integrable k
        have hmean0 := integral_inner_eq_zero_of_indepFun hindep hint_Xk hint_Nk (hnoise.2.2.2.1 k)
        have ha : Integrable (fun ω ↦ (1 - η') ^ 2 * ‖X_iter k ω‖ ^ 2) μP := hint_Xsq.const_mul _
        have hb : Integrable (fun ω ↦ 2 * (1 - η') * c * ⟪X_iter k ω, noise k ω⟫) μP :=
          (hindep.integrable_bilin hint_Xk hint_Nk (innerSL ℝ)).const_mul _
        have hab : Integrable (fun ω ↦ (1 - η') ^ 2 * ‖X_iter k ω‖ ^ 2 -
            2 * (1 - η') * c * ⟪X_iter k ω, noise k ω⟫) μP := ha.sub hb
        have hc_int : Integrable (fun ω ↦ c ^ 2 * ‖noise k ω‖ ^ 2) μP :=
          (hnoise.integrable_norm_sq k).const_mul _
        rw [show (fun ω ↦ ‖X_iter (k + 1) ω‖ ^ 2) = fun ω ↦
            ((1 - η') ^ 2 * ‖X_iter k ω‖ ^ 2 - 2 * (1 - η') * c * ⟪X_iter k ω, noise k ω⟫) +
              c ^ 2 * ‖noise k ω‖ ^ 2 by ext ω; exact hstep_pt ω,
          integral_add hab hc_int, integral_sub ha hb, integral_const_mul, integral_const_mul,
          integral_const_mul, hmean0, mul_zero, sub_zero, hnoise.2.2.2.2 k, ih hk_lt.le]
        simp only [Nat.add_sub_cancel]
        rw [Finset.sum_range_succ, Finset.mul_sum, Nat.sub_self, pow_zero, one_mul]
        change _ + c ^ 2 * σ_N ^ 2 = _ + b k
        rw [show c ^ 2 * σ_N ^ 2 = b k by simp only [c, b, hk_lt, ↓reduceDIte]; ring]
        exact congrArg (· + b k) (Finset.sum_congr rfl fun j hj ↦ by
          have := Finset.mem_range.mp hj; rw [show k - j = (k - 1 - j) + 1 by omega]; ring)
  rw [hunroll T le_rfl, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; simp [b, t.isLt, pow_mul]

private lemma cubic_grad_perturbation_le {x B₁ : ℝ} (hx : |x| ≤ B₁) (hB₁ : B₁ ≤ 1 / 2) :
    |4 * x / (1 - x ^ 2) ^ 2 - 4 * x| ≤ 16 * B₁ ^ 3 := by
  have hx2 : x ^ 2 ≤ 1 / 4 := sq_le_quarter_of_abs_le_half (hx.trans hB₁)
  have hden_ge : 1 / 2 ≤ (1 - x ^ 2) ^ 2 := by nlinarith [sq_nonneg x]
  have hden_pos : 0 < (1 - x ^ 2) ^ 2 := by linarith
  have hnum_pos : 0 ≤ 2 - x ^ 2 := by linarith
  have hid : 4 * x / (1 - x ^ 2) ^ 2 - 4 * x = 4 * x ^ 3 * (2 - x ^ 2) / (1 - x ^ 2) ^ 2 := by
    have : 1 - x ^ 2 ≠ 0 := by linarith [sq_nonneg x]
    field_simp; ring
  rw [hid, abs_div, abs_of_pos hden_pos, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_pow, abs_of_nonneg hnum_pos, div_le_iff₀ hden_pos]
  have hx3 : |x| ^ 3 ≤ B₁ ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hx 3
  have hB3_nn : 0 ≤ B₁ ^ 3 := pow_nonneg ((abs_nonneg x).trans hx) 3
  calc 4 * |x| ^ 3 * (2 - x ^ 2)
      ≤ 4 * B₁ ^ 3 * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hx3 (by norm_num))
        (by linarith [sq_nonneg x]) hnum_pos (by positivity)
    _ = 16 * B₁ ^ 3 * (1 / 2) := by ring
    _ ≤ 16 * B₁ ^ 3 * (1 - x ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hden_ge (by positivity)

private lemma scalar_lqr_traj_lower_bound {T : ℕ} {η G Δ : ℝ} {σ : Fin T → ℝ}
    (hT_pos : (0 : ℝ) < (T : ℝ)) (hη_pos : 0 < η) (hη8 : η * 8 ≤ 1)
    (hG_pos : 0 < G) (hΔ_pos : 0 < Δ) (hσ_half : ∀ t : Fin T, 1 / 2 ≤ σ t)
    (hB₁_half : (T : ℝ) * (2 * G * η * Δ) ≤ 1 / 2) :
    let noise := matrixRademacherNoise 1 1 (Δ • (1 : M1))
    let B₁ := (T : ℝ) * (2 * G * η * Δ)
    2 * (∑ t : Fin T, (1 - 4 * η) ^ (2 * (T - 1 - (t : ℕ))) *
          (G ^ 2 * η ^ 2 * Δ ^ 2 / (σ t) ^ 2)) - 64 * (T : ℝ) * η * B₁ ^ 4 ≤
      ∫ ω, (lqrCost (0 : M1) (1 : M1) 1 1 1
        (lqrPagdFinIter 1 1 T (lqrGrad (0 : M1) (1 : M1) 1 1 1) η G σ 0 (fun s ↦ noise s ω) T) -
          lqrOptValue (0 : M1) (1 : M1) 1 1 1) ∂rademacherMeasure := by
  intro noise B₁; let stepB : ℝ := 2 * G * η * Δ
  have hstepB_pos : 0 < stepB := by dsimp only [stepB]; positivity
  have hB₁_pos : 0 < B₁ := mul_pos hT_pos hstepB_pos
  have hσ_pos : ∀ t : Fin T, 0 < σ t := fun t ↦ (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hσ_half t)
  have hnorm_M₀ : ‖Δ • (1 : M1)‖ = Δ := by
    rw [norm_smul, norm_one_matrix_fin_one, Real.norm_of_nonneg hΔ_pos.le, mul_one]
  let noise_flat : ℕ → RademacherSpace → EuclideanSpace ℝ (Fin 1) :=
    fun s ω ↦ flatMatrixEquiv 1 1 (noise s ω)
  have hnf_var : IsZeroMeanBoundedVarNoise 1 rademacherMeasure noise_flat Δ := by
    have hv := isZeroMeanBoundedVarMatrixNoise_matrixRademacherNoise 1 1 (Δ • (1 : M1))
    rw [hnorm_M₀] at hv
    exact (isZeroMeanBoundedVarMatrixNoise_iff_flat 1 1 rademacherMeasure noise Δ).mp hv
  let u_vec : ℕ → RademacherSpace → EuclideanSpace ℝ (Fin 1) :=
    fun k ω ↦ pagdFinIter 1 T (quadGrad 1) (4 * η) (G / 4) σ 0 (fun s ↦ noise_flat s ω) k
  let u : ℕ → RademacherSpace → ℝ := fun k ω ↦ (u_vec k ω).ofLp 0
  let K_iter : ℕ → RademacherSpace → M1 :=
    fun k ω ↦ lqrPagdFinIter 1 1 T (lqrGrad (0 : M1) (1 : M1) 1 1 1) η G σ 0 (fun s ↦ noise s ω) k
  let k_sc : ℕ → RademacherSpace → ℝ := fun k ω ↦ K_iter k ω 0 0
  have hu_int_sq : ∫ ω, (u T ω) ^ 2 ∂rademacherMeasure =
      ∑ t : Fin T, (1 - 4 * η) ^ (2 * (T - 1 - (t : ℕ))) * (G ^ 2 * η ^ 2 * Δ ^ 2 / (σ t) ^ 2) := by
    simp_rw [show ∀ ω, (u T ω) ^ 2 = ‖u_vec T ω‖ ^ 2 from fun ω ↦ by
      rw [PiLp.norm_sq_eq_of_L2]; simp [u]]
    rw [quadGrad_pagdFinIter_one_norm_sq_integral (by positivity) hσ_pos hnf_var]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hstep_noise_le : ∀ (t : ℕ) (ht : t < T) (ω : RademacherSpace),
      |(G * η / σ ⟨t, ht⟩) * noise t ω 0 0| ≤ stepB := fun t ht ω ↦ by
    have hn_abs : |noise t ω 0 0| = Δ := by
      dsimp only [noise]; rw [matrixRademacherNoise_def]; split_ifs <;> simp [abs_of_pos hΔ_pos]
    have hdiv_le : G * η / σ ⟨t, ht⟩ ≤ 2 * G * η := (div_le_iff₀ (hσ_pos ⟨t, ht⟩)).mpr
      ((show G * η = (2 * G * η) * (1 / 2) by ring).trans_le
        (mul_le_mul_of_nonneg_left (hσ_half ⟨t, ht⟩) (by positivity)))
    rw [abs_mul, hn_abs, abs_of_pos (div_pos (mul_pos hG_pos hη_pos) (hσ_pos ⟨t, ht⟩))]
    exact mul_le_mul_of_nonneg_right hdiv_le hΔ_pos.le
  have hu_rec : ∀ (t : ℕ) (ht : t < T) (ω : RademacherSpace),
      u (t + 1) ω = (1 - 4 * η) * u t ω - (G * η / σ ⟨t, ht⟩) * noise t ω 0 0 := fun t ht ω ↦ by
    dsimp only [u, u_vec]; rw [pagdFinIter_succ_of_lt _ _ _ _ _ _ _ _ ht,
      pagdStep_eq (quadGrad 1) (4 * η) (by positivity) (hσ_pos ⟨t, ht⟩).ne']
    have hn0 : (noise_flat t ω).ofLp 0 = noise t ω 0 0 := rfl
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hn0]
    change (u_vec t ω).ofLp 0 - 4 * η * ((u_vec t ω).ofLp 0 +
      G / 4 / σ ⟨t, ht⟩ * noise t ω 0 0) = _; ring
  have h14_abs : |1 - 4 * η| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hu_bound : ∀ (t : ℕ), t ≤ T → ∀ ω, |u t ω| ≤ (t : ℝ) * stepB := by
    intro t ht; induction t with
    | zero => intro ω; simp [u, u_vec]
    | succ t ih =>
        intro ω; have ht_lt : t < T := Nat.lt_of_succ_le ht; rw [hu_rec t ht_lt ω]
        have hterm1 : |(1 - 4 * η) * u t ω| ≤ (t : ℝ) * stepB := by
          rw [abs_mul]
          simpa using mul_le_mul h14_abs (ih ht_lt.le ω) (abs_nonneg _) zero_le_one
        exact (abs_sub _ _).trans ((add_le_add hterm1 (hstep_noise_le t ht_lt ω)).trans_eq
          (by push_cast; ring))
  have hk_step_eq : ∀ (t : ℕ) (ht : t < T) (ω : RademacherSpace), |k_sc t ω| < 1 →
      k_sc (t + 1) ω = k_sc t ω - η * (4 * k_sc t ω / (1 - (k_sc t ω) ^ 2) ^ 2) -
        (G * η / σ ⟨t, ht⟩) * noise t ω 0 0 := fun t ht ω hk_lt1 ↦ by
    obtain ⟨_, _, hgrad_k⟩ := scalar_lqr_closed_forms hk_lt1; dsimp only [k_sc, K_iter]
    rw [lqrPagdFinIter_succ_of_lt _ _ _ _ _ _ _ _ _ ht,
      lqrPagdStep_eq _ η hG_pos.ne' (hσ_pos ⟨t, ht⟩).ne']
    change (K_iter t ω - η • (lqrGrad (0 : M1) (1 : M1) 1 1 1 (K_iter t ω) +
      (G / σ ⟨t, ht⟩) • noise t ω)) 0 0 = _
    rw [matrix_fin_one_eq_smul (K_iter t ω), hgrad_k]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]; ring
  have hk_bound : ∀ (t : ℕ), t ≤ T → ∀ ω, |k_sc t ω| ≤ (t : ℝ) * stepB := by
    intro t ht; induction t with
    | zero => intro ω; simp [k_sc, K_iter]
    | succ t ih =>
        intro ω; have ht_lt : t < T := Nat.lt_of_succ_le ht
        have hkt_le : |k_sc t ω| ≤ 1 / 2 := (ih ht_lt.le ω).trans
          ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht_lt.le) hstepB_pos.le).trans hB₁_half)
        rw [hk_step_eq t ht_lt ω (hkt_le.trans_lt (by norm_num))]
        let ck : ℝ := 4 / (1 - (k_sc t ω) ^ 2) ^ 2
        have hkt2 := sq_le_quarter_of_abs_le_half hkt_le
        have hden_ge : 1 / 2 ≤ (1 - (k_sc t ω) ^ 2) ^ 2 := by nlinarith [sq_nonneg (k_sc t ω)]
        have hck_pos : 0 < ck := by dsimp only [ck]; positivity
        have hck_le8 : ck ≤ 8 := by dsimp only [ck]; rw [div_le_iff₀ (by linarith)]; linarith
        have hηck_le : η * ck ≤ 1 := (mul_le_mul_of_nonneg_left hck_le8 hη_pos.le).trans hη8
        have h1_ck : |1 - η * ck| ≤ 1 := abs_le.mpr ⟨by linarith, by nlinarith⟩
        rw [show k_sc t ω - η * (4 * k_sc t ω / (1 - (k_sc t ω) ^ 2) ^ 2) -
              (G * η / σ ⟨t, ht_lt⟩) * noise t ω 0 0 =
            (1 - η * ck) * k_sc t ω - (G * η / σ ⟨t, ht_lt⟩) * noise t ω 0 0 by dsimp [ck]; ring]
        have hterm1 : |(1 - η * ck) * k_sc t ω| ≤ (t : ℝ) * stepB := by
          rw [abs_mul]
          simpa using mul_le_mul h1_ck (ih ht_lt.le ω) (abs_nonneg _) zero_le_one
        exact (abs_sub _ _).trans ((add_le_add hterm1 (hstep_noise_le t ht_lt ω)).trans_eq
          (by push_cast; ring))
  have hdiff_bound : ∀ (t : ℕ), t ≤ T → ∀ ω, |k_sc t ω - u t ω| ≤ (t : ℝ) * (16 * η * B₁ ^ 3) := by
    intro t ht; induction t with
    | zero => intro ω; simp [k_sc, K_iter, u, u_vec]
    | succ t ih =>
        intro ω; have ht_lt : t < T := Nat.lt_of_succ_le ht
        have hkt_B₁ : |k_sc t ω| ≤ B₁ := (hk_bound t ht_lt.le ω).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht_lt.le) hstepB_pos.le)
        rw [hk_step_eq t ht_lt ω ((hkt_B₁.trans hB₁_half).trans_lt (by norm_num)),
          hu_rec t ht_lt ω, show (k_sc t ω - η * (4 * k_sc t ω / (1 - (k_sc t ω) ^ 2) ^ 2) -
              (G * η / σ ⟨t, ht_lt⟩) * noise t ω 0 0) -
            ((1 - 4 * η) * u t ω - (G * η / σ ⟨t, ht_lt⟩) * noise t ω 0 0) =
            (1 - 4 * η) * (k_sc t ω - u t ω) -
              η * (4 * k_sc t ω / (1 - (k_sc t ω) ^ 2) ^ 2 - 4 * k_sc t ω) by ring]
        have hterm1 : |(1 - 4 * η) * (k_sc t ω - u t ω)| ≤ (t : ℝ) * (16 * η * B₁ ^ 3) := by
          rw [abs_mul]
          simpa using mul_le_mul h14_abs (ih ht_lt.le ω) (abs_nonneg _) zero_le_one
        have hterm2 : |η * (4 * k_sc t ω / (1 - (k_sc t ω) ^ 2) ^ 2 - 4 * k_sc t ω)| ≤
            η * (16 * B₁ ^ 3) := by
          rw [abs_mul, abs_of_pos hη_pos]
          exact mul_le_mul_of_nonneg_left (cubic_grad_perturbation_le hkt_B₁ hB₁_half) hη_pos.le
        exact (abs_sub _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by push_cast; ring))
  have hk_meas : ∀ (t : ℕ), t ≤ T → Measurable (k_sc t) := by
    intro t ht; induction t with
    | zero => rw [show k_sc 0 = fun _ ↦ 0 by ext ω; simp [k_sc, K_iter]]; exact measurable_const
    | succ t ih =>
        have ht_lt : t < T := Nat.lt_of_succ_le ht; have hm_t := ih ht_lt.le
        rw [show k_sc (t + 1) = fun ω ↦
            k_sc t ω - η * (4 * k_sc t ω / (1 - (k_sc t ω) ^ 2) ^ 2) -
              (G * η / σ ⟨t, ht_lt⟩) * (if ω t then Δ else -Δ) by
          ext ω; have hkt_B₁ : |k_sc t ω| ≤ B₁ := (hk_bound t ht_lt.le ω).trans
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht_lt.le) hstepB_pos.le)
          rw [hk_step_eq t ht_lt ω ((hkt_B₁.trans hB₁_half).trans_lt (by norm_num))]
          congr 2; dsimp only [noise]; rw [matrixRademacherNoise_def]; split_ifs <;> simp]
        have hm_coin : Measurable (fun ω : RademacherSpace ↦ if ω t then Δ else -Δ) :=
          (measurable_of_countable fun b : Bool ↦ if b then Δ else -Δ).comp (measurable_pi_apply t)
        exact (hm_t.sub (((hm_t.const_mul 4).div
          ((measurable_const.sub (hm_t.pow_const 2)).pow_const 2)).const_mul η)).sub
          (hm_coin.const_mul _)
  let gapFn : RademacherSpace → ℝ := fun ω ↦
    lqrCost (0 : M1) (1 : M1) 1 1 1 (K_iter T ω) - lqrOptValue (0 : M1) (1 : M1) 1 1 1
  have hgap_eq : ∀ ω, gapFn ω = 2 * (k_sc T ω) ^ 2 / (1 - (k_sc T ω) ^ 2) := fun ω ↦ by
    have hkT_half : |k_sc T ω| ≤ 1 / 2 := (hk_bound T le_rfl ω).trans hB₁_half
    obtain ⟨_, hcost_k, _⟩ := scalar_lqr_closed_forms (hkT_half.trans_lt (by norm_num))
    dsimp only [gapFn]
    rw [matrix_fin_one_eq_smul (K_iter T ω), hcost_k, scalar_lqr_optValue_eq_one]
    have : 1 - (k_sc T ω) ^ 2 ≠ 0 := by linarith [sq_le_quarter_of_abs_le_half hkT_half]
    field_simp; ring
  have hint_gap : Integrable gapFn rademacherMeasure := by
    have hmT := hk_meas T le_rfl
    have hm_gap : Measurable gapFn := (funext hgap_eq) ▸
      (((hmT.pow_const 2).const_mul 2).div (measurable_const.sub (hmT.pow_const 2)))
    refine Integrable.of_bound hm_gap.aestronglyMeasurable 4 (Eventually.of_forall fun ω ↦ ?_)
    have hkT2 := sq_le_quarter_of_abs_le_half ((hk_bound T le_rfl ω).trans hB₁_half)
    rw [hgap_eq ω, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (by linarith)),
      div_le_iff₀ (by linarith)]; linarith
  have hint_2u2 : Integrable (fun ω ↦ 2 * (u T ω) ^ 2) rademacherMeasure := by
    have hm_proj : Measurable (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) :=
      ((continuous_apply (0 : Fin 1)).comp (PiLp.continuous_ofLp 2 _)).measurable
    have hae_2u2 := ((hm_proj.comp_aemeasurable
      (aemeasurable_pagdFinIter (isSmoothObjective_quadObj 1).measurable_grad
        (4 * η) (G / 4) σ 0 hnf_var.aemeasurable T)).pow_const 2).const_mul 2
    refine Integrable.of_bound hae_2u2.aestronglyMeasurable (2 * B₁ ^ 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hu2 := pow_le_pow_left₀ (abs_nonneg _) (hu_bound T le_rfl ω) 2
    rw [sq_abs] at hu2; exact mul_le_mul_of_nonneg_left hu2 (by norm_num)
  have hpt_lower : ∀ ω, 2 * (u T ω) ^ 2 - 64 * (T : ℝ) * η * B₁ ^ 4 ≤ gapFn ω := fun ω ↦ by
    rw [hgap_eq ω]
    have hkT2 := sq_le_quarter_of_abs_le_half ((hk_bound T le_rfl ω).trans hB₁_half)
    have hdiv_ge : 2 * (k_sc T ω) ^ 2 ≤ 2 * (k_sc T ω) ^ 2 / (1 - (k_sc T ω) ^ 2) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (k_sc T ω)]
    let d : ℝ := k_sc T ω - u T ω
    have hprod_abs : |u T ω * d| ≤ 16 * (T : ℝ) * η * B₁ ^ 4 := by
      rw [abs_mul]; exact (mul_le_mul (hu_bound T le_rfl ω) (hdiff_bound T le_rfl ω)
        (abs_nonneg _) hB₁_pos.le).trans_eq (by ring)
    have hprod_ge : -(16 * (T : ℝ) * η * B₁ ^ 4) ≤ u T ω * d := (abs_le.mp hprod_abs).1
    have hsq_id : (k_sc T ω) ^ 2 = (u T ω) ^ 2 + 2 * (u T ω * d) + d ^ 2 := by dsimp [d]; ring
    nlinarith [sq_nonneg d]
  have hint_sub : Integrable (fun ω ↦ 2 * (u T ω) ^ 2 - 64 * (T : ℝ) * η * B₁ ^ 4)
      rademacherMeasure := hint_2u2.sub (integrable_const _)
  have hint_mono := integral_mono hint_sub hint_gap hpt_lower
  rw [integral_sub hint_2u2 (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul, hu_int_sq] at hint_mono
  exact hint_mono

private lemma counterexample_lqr_pagd_of_params {T : ℕ} [NeZero T] {η Δ : ℝ}
    (hT : (T : ℝ) = 100000) (hη : η = (1 / 1000 : ℝ) ^ 2 / 10) (hΔ : Δ = (1 / 1000 : ℝ) ^ 7) :
    let noise := matrixRademacherNoise 1 1 (Δ • (1 : M1))
    let G := lqrGradBound 1 1 1 4; let D := lqrSmoothRadius 1 1 1 4
    let L := lqrSmoothConst 1 1 1 1 4; let μ := lqrPLConst 1 1 4
    let σ_lb := localPowerLowerBound G Δ η D μ 4; let σ := ctgPower T 1 μ η σ_lb
    let tsw := ctgSwitchIdx T 1 μ η σ_lb; let γ := contrFactor μ η
    IsLQRParamBound (0 : M1) (1 : M1) 1 1 1 1 1 1 1 4 ∧
      (0 : M1) ∈ lqrSublevelSet (0 : M1) (1 : M1) 1 1 1 4 ∧
      IsZeroMeanBoundedVarMatrixNoise 1 1 rademacherMeasure noise Δ ∧
      IsAlmostSurelyBoundedMatrixNoise 1 1 T rademacherMeasure noise Δ ∧
      0 < η ∧ η < min (D / G) (1 / (4 * L)) ∧ (0 : ℝ) < 1 ∧
      localPowerLowerBoundSq G Δ η D μ 4 ≤ 1 ∧
      (1 - μ * η) ^ T * (lqrCost (0 : M1) (1 : M1) 1 1 1 0 - lqrOptValue (0 : M1) (1 : M1) 1 1 1) +
        L * G ^ 2 * η ^ 2 * Δ ^ 2 *
          ((∑ t ∈ Finset.Iio tsw, γ ^ (2 * (T - (t : ℕ) - 1))) / σ_lb ^ 2 +
            (∑ t ∈ Finset.Ici tsw, γ ^ (T - (t : ℕ) - 1)) /
              ((T : ℝ) * 1 - (tsw : ℝ) * σ_lb ^ 2)) <
        ∫ ω, (lqrCost (0 : M1) (1 : M1) 1 1 1
          (lqrPagdFinIter 1 1 T (lqrGrad (0 : M1) (1 : M1) 1 1 1) η G σ 0
            (fun s ↦ noise s ω) T) -
            lqrOptValue (0 : M1) (1 : M1) 1 1 1) ∂rademacherMeasure := by
  intro noise G D L μ σ_lb σ tsw γ
  have hT_pos : (0 : ℝ) < (T : ℝ) := by rw [hT]; norm_num
  have hη_pos : 0 < η := by rw [hη]; norm_num
  have hΔ_pos : 0 < Δ := by rw [hΔ]; positivity
  have hctrl : Matrix.IsControllable (0 : M1) (1 : M1) := by
    rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
    intro x hx; simpa using hx 0
  have hopt1 : lqrOptValue (0 : M1) (1 : M1) 1 1 1 = 1 := scalar_lqr_optValue_eq_one
  obtain ⟨h0_stab, hJ0, _⟩ := scalar_lqr_closed_forms (k := 0) (by norm_num)
  simp only [zero_smul] at h0_stab hJ0
  have hJ0_one : lqrCost (0 : M1) (1 : M1) 1 1 1 0 = 1 := by rw [hJ0]; norm_num
  have hP : IsLQRParamBound (0 : M1) (1 : M1) 1 1 1 1 1 1 1 4 := by
    rw [isLQRParamBound_iff]
    refine ⟨hctrl, zero_lt_one, le_rfl, le_rfl, zero_lt_one, le_rfl, by norm_num,
      Matrix.isSymm_one, by simpa using Matrix.PosSemidef.zero,
      by simpa using Matrix.PosSemidef.zero, Matrix.isSymm_one,
      by simpa using Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.zero,
      Matrix.isSymm_one, by simpa using Matrix.PosSemidef.zero,
      by simp [norm_one_matrix_fin_one], by rw [hopt1]; norm_num⟩
  have hK₀_mem : (0 : M1) ∈ lqrSublevelSet (0 : M1) (1 : M1) 1 1 1 4 :=
    (mem_lqrSublevelSet_iff _ _ _ _ _ _ _).mpr ⟨h0_stab, by rw [hJ0_one]; norm_num⟩
  have hnorm_M₀ : ‖Δ • (1 : M1)‖ = Δ := by
    rw [norm_smul, norm_one_matrix_fin_one, Real.norm_of_nonneg hΔ_pos.le, mul_one]
  have hnoise_var : IsZeroMeanBoundedVarMatrixNoise 1 1 rademacherMeasure noise Δ := by
    simpa only [noise, hnorm_M₀] using
      isZeroMeanBoundedVarMatrixNoise_matrixRademacherNoise 1 1 (Δ • (1 : M1))
  have hnoise_bdd : IsAlmostSurelyBoundedMatrixNoise 1 1 T rademacherMeasure noise Δ := by
    simpa only [noise, hnorm_M₀] using
      isAlmostSurelyBoundedMatrixNoise_matrixRademacherNoise 1 1 T (Δ • (1 : M1))
  have hζ_val : lqrZeta 1 1 4 = 2 := by
    rw [lqrZeta_def, show (4 : ℝ) / (1 * 1 ^ 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hG_sq : G ^ 2 = 1280 := by
    dsimp only [G]; rw [lqrGradBound_def, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hG_pos : 0 < G := by dsimp only [G]; rw [lqrGradBound_def]; positivity
  have hG_lt36 : G < 36 := by nlinarith [hG_sq, hG_pos]
  have hD_val : D = 1 / 8 := by dsimp only [D]; rw [lqrSmoothRadius_def, hζ_val]; norm_num
  have hL_val : L = 114688 := by dsimp only [L]; rw [lqrSmoothConst_def, hζ_val]; norm_num
  have hμ_val : μ = 1 / 2 := by dsimp only [μ]; rw [lqrPLConst_def, hζ_val]; norm_num
  have hη_ub : η < min (D / G) (1 / (4 * L)) := by
    refine lt_min ?_ (by rw [hL_val, hη]; norm_num)
    rw [lt_div_iff₀ hG_pos, hD_val]; have : η * 36 < 1 / 8 := by rw [hη]; norm_num
    nlinarith
  have hDG_ge : 1 / 10 ≤ D - G * η := by
    rw [hD_val]; have : 36 * η < 1 / 40 := by rw [hη]; norm_num
    nlinarith
  have hlb_sq_val : localPowerLowerBoundSq G Δ η D μ 4 = 1280 * Δ ^ 2 := by
    rw [localPowerLowerBoundSq_def, hG_sq, hμ_val]
    have h2 : (2 : ℝ) / (1 / 2 * 4) = 1 := by norm_num
    have h1 : η ^ 2 / (D - G * η) ^ 2 ≤ 1 := (div_le_one (by positivity : 0 < (D - G * η) ^ 2)).mpr
      (pow_le_pow_left₀ hη_pos.le ((by rw [hη]; norm_num : η ≤ 1 / 10).trans hDG_ge) 2)
    rw [h2, max_eq_right h1, mul_one]
  have hΔ_le_milli : Δ ≤ 1 / 1000 := by
    rw [hΔ]; simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num)
      (by norm_num : 1 ≤ 7)
  have hσ_lb_sq : σ_lb ^ 2 = 1280 * Δ ^ 2 := by
    dsimp only [σ_lb]; rw [sq_localPowerLowerBound, hlb_sq_val]
  have hbudget : localPowerLowerBoundSq G Δ η D μ 4 ≤ 1 := by
    have hΔ2 : Δ ^ 2 ≤ 1 / 1000000 :=
      (pow_le_pow_left₀ hΔ_pos.le hΔ_le_milli 2).trans_eq (by norm_num)
    rw [hlb_sq_val]; linarith
  have hfeas_P : σ_lb ^ 2 ≤ 1 := by rwa [sq_localPowerLowerBound]
  have hμη_lt : μ * η < 1 := by rw [hμ_val, hη]; norm_num
  have hγ0 : 0 < γ := contrFactor_pos hμη_lt
  have hγ1 : γ < 1 := contrFactor_lt_one (by rw [hμ_val]; norm_num) hη_pos
  have hγ_T1 : 1 / 2 ≤ γ ^ (T - 1) := by
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ (γ ^ (T - 1)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, contrFactor_sq hμη_lt.le]
      have hbern := one_sub_mul_le_pow (mul_nonneg (by rw [hμ_val]; norm_num) hη_pos.le)
        hμη_lt.le (T - 1)
      have hcast : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T 1
      have hprod : ((T - 1 : ℕ) : ℝ) * (μ * η) ≤ 1 / 200 :=
        (mul_le_mul_of_nonneg_right hcast (by positivity)).trans_eq
          (by rw [hT, hμ_val, hη]; norm_num)
      exact (by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1 - 1 / 200).trans
        ((sub_le_sub_left hprod 1).trans hbern)
    exact le_of_sq_le_sq hsq (pow_nonneg hγ0.le _)
  have htsw : tsw = 0 := by
    dsimp only [tsw]; rw [ctgSwitchIdx_eq_iff hγ0 hγ1 one_pos hfeas_P 0]
    refine ⟨?_, fun t ht ↦ absurd ht (Fin.not_lt_zero t)⟩
    have hgeom : (1 - γ ^ T) / (1 - γ) = ∑ k ∈ Finset.range T, γ ^ k := by
      rw [div_eq_iff (sub_pos.mpr hγ1).ne']; linarith [geom_sum_mul_neg γ T]
    have hsum_leT : ∑ k ∈ Finset.range T, γ ^ k ≤ (T : ℝ) :=
      (Finset.sum_le_sum fun k _ ↦ pow_le_one₀ hγ0.le hγ1.le).trans_eq (by simp)
    simp only [Fin.val_zero, Nat.sub_zero, Nat.cast_zero, zero_mul, sub_zero]
    change ((1 - γ ^ T) / (1 - γ)) * (σ_lb ^ 2 / ((T : ℝ) * 1)) ≤ γ ^ (T - 1)
    rw [hgeom, mul_one]
    have h1 : (∑ k ∈ Finset.range T, γ ^ k) * (σ_lb ^ 2 / (T : ℝ)) ≤ σ_lb ^ 2 :=
      (mul_le_mul_of_nonneg_right hsum_leT (div_nonneg (sq_nonneg _) hT_pos.le)).trans_eq
        (mul_div_cancel₀ _ hT_pos.ne')
    have hσ_lt : σ_lb ^ 2 < 1 / 10 := by
      have hΔ2 : Δ ^ 2 ≤ 1 / 1000000 :=
        (pow_le_pow_left₀ hΔ_pos.le hΔ_le_milli 2).trans_eq (by norm_num)
      rw [hσ_lb_sq]; linarith
    linarith
  refine ⟨hP, hK₀_mem, hnoise_var, hnoise_bdd, hη_pos, hη_ub, one_pos, hbudget, ?_⟩
  let S : ℝ := ∑ t : Fin T, γ ^ (T - 1 - (t : ℕ))
  have hS_pos : 0 < S := Finset.sum_pos (fun _ _ ↦ pow_pos hγ0 _) Finset.univ_nonempty
  have hS_le_T : S ≤ (T : ℝ) :=
    (Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ hγ0.le hγ1.le).trans_eq (by simp)
  have hS_ge_half : (T : ℝ) * (1 / 2) ≤ S :=
    (by simp : (T : ℝ) * (1 / 2) = ∑ _t : Fin T, (1 / 2 : ℝ)).trans_le
      (Finset.sum_le_sum fun t _ ↦
        hγ_T1.trans (pow_le_pow_of_le_one hγ0.le hγ1.le (Nat.sub_le (T - 1) (t : ℕ))))
  have hST_ge : 1 / 2 ≤ S / (T : ℝ) := by rw [le_div_iff₀ hT_pos]; linarith
  have hIio0 : Finset.Iio (0 : Fin T) = ∅ := by ext t; simp
  have hIci0 : Finset.Ici (0 : Fin T) = Finset.univ := by ext t; simp
  have hrhs_eq :
      (1 - μ * η) ^ T * (lqrCost (0 : M1) (1 : M1) 1 1 1 0 - lqrOptValue (0 : M1) (1 : M1) 1 1 1) +
        L * G ^ 2 * η ^ 2 * Δ ^ 2 *
          ((∑ t ∈ Finset.Iio tsw, γ ^ (2 * (T - (t : ℕ) - 1))) / σ_lb ^ 2 +
            (∑ t ∈ Finset.Ici tsw, γ ^ (T - (t : ℕ) - 1)) /
              ((T : ℝ) * 1 - (tsw : ℝ) * σ_lb ^ 2)) =
        114688 * G ^ 2 * η ^ 2 * Δ ^ 2 * (S / (T : ℝ)) := by
    have hsum_S : ∑ t ∈ Finset.Ici (0 : Fin T), γ ^ (T - (t : ℕ) - 1) = S := by
      rw [hIci0]; exact Finset.sum_congr rfl fun t _ ↦ by rw [Nat.sub_right_comm T (t : ℕ) 1]
    rw [hJ0_one, hopt1, sub_self, mul_zero, zero_add, htsw, hIio0, hsum_S, Finset.sum_empty,
      zero_div, zero_add, hL_val]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero, mul_one]
  have hσ_pos : ∀ t : Fin T, 0 < σ t := ctgPower_pos hγ0 one_pos hfeas_P
  have hσ_bounds : ∀ t : Fin T, 1 / 2 ≤ σ t ∧ S / (T : ℝ) ≤ 1 / (σ t) ^ 2 := fun t ↦ by
    have hsq : (σ t) ^ 2 = (γ ^ (T - 1 - (t : ℕ)) / S) * (T : ℝ) := by
      have hge0 : ctgSwitchIdx T 1 μ η σ_lb ≤ t := by change tsw ≤ t; rw [htsw]; exact Fin.zero_le t
      have h2 := ctgPowerSq_of_le hγ0 one_pos hfeas_P hge0; dsimp only at h2
      have hsum_denom : ∑ ℓ ∈ Finset.Ici (ctgSwitchIdx T 1 μ η σ_lb),
          (contrFactor μ η) ^ (T - 1 - (ℓ : ℕ)) = S := by
        change ∑ ℓ ∈ Finset.Ici tsw, γ ^ (T - 1 - (ℓ : ℕ)) = S; rw [htsw, hIci0]
      have hres : (T : ℝ) * 1 - (ctgSwitchIdx T 1 μ η σ_lb : ℝ) * σ_lb ^ 2 = (T : ℝ) := by
        change (T : ℝ) * 1 - (tsw : ℝ) * σ_lb ^ 2 = (T : ℝ); rw [htsw]; simp
      change (ctgPower T 1 μ η σ_lb t) ^ 2 = _
      rw [sq_ctgPower hγ0 one_pos hfeas_P t, h2, hsum_denom, hres]
    have hpow_ge : 1 / 2 ≤ γ ^ (T - 1 - (t : ℕ)) :=
      hγ_T1.trans (pow_le_pow_of_le_one hγ0.le hγ1.le (Nat.sub_le (T - 1) (t : ℕ)))
    have hsq_ge : (1 / 2 : ℝ) ^ 2 ≤ (σ t) ^ 2 := by
      rw [hsq]
      have hdiv_ge : (1 / 2) / (T : ℝ) ≤ γ ^ (T - 1 - (t : ℕ)) / S :=
        (div_le_div_of_nonneg_left (by norm_num) hS_pos hS_le_T).trans
          (div_le_div_of_nonneg_right hpow_ge hS_pos.le)
      exact (by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1 / 2).trans
        ((div_mul_cancel₀ _ hT_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_right hdiv_ge hT_pos.le))
    have hsq_le : (σ t) ^ 2 ≤ (T : ℝ) / S := by
      rw [hsq]
      exact (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_one₀ hγ0.le hγ1.le) hS_pos.le) hT_pos.le).trans_eq
          (one_div S ▸ by ring)
    refine ⟨le_of_sq_le_sq hsq_ge (hσ_pos t).le, ?_⟩
    rw [div_le_div_iff₀ hT_pos (pow_pos (hσ_pos t) 2)]
    have hm := mul_le_mul_of_nonneg_left hsq_le hS_pos.le
    rw [mul_div_cancel₀ _ hS_pos.ne'] at hm; linarith
  let B₁ : ℝ := (T : ℝ) * (2 * G * η * Δ)
  have hB₁_pos : 0 < B₁ := by dsimp only [B₁]; positivity
  have hB₁_lt_Δ : B₁ < Δ := by
    have hcoeff : (T : ℝ) * (2 * G * η) < 1 := by
      have : (T : ℝ) * (2 * 36 * η) < 1 := by rw [hT, hη]; norm_num
      nlinarith
    exact ((show B₁ = ((T : ℝ) * (2 * G * η)) * Δ by dsimp only [B₁]; ring).trans_lt
      (mul_lt_mul_of_pos_right hcoeff hΔ_pos)).trans_eq (one_mul Δ)
  have htraj := scalar_lqr_traj_lower_bound hT_pos hη_pos (by rw [hη]; norm_num) hG_pos hΔ_pos
    (fun t ↦ (hσ_bounds t).1) (hB₁_lt_Δ.le.trans (hΔ_le_milli.trans (by norm_num)))
  dsimp only at htraj
  have hu_sum_ge : 184000 * G ^ 2 * η ^ 2 * Δ ^ 2 * (S / (T : ℝ)) ≤
      2 * ∑ t : Fin T, (1 - 4 * η) ^ (2 * (T - 1 - (t : ℕ))) *
        (G ^ 2 * η ^ 2 * Δ ^ 2 / (σ t) ^ 2) := by
    have hterm_ge : ∀ t : Fin T, (92 / 100) * G ^ 2 * η ^ 2 * Δ ^ 2 * (S / (T : ℝ)) ≤
        (1 - 4 * η) ^ (2 * (T - 1 - (t : ℕ))) * (G ^ 2 * η ^ 2 * Δ ^ 2 / (σ t) ^ 2) := fun t ↦ by
      have hpow_ge : 92 / 100 ≤ (1 - 4 * η) ^ (2 * (T - 1 - (t : ℕ))) := by
        have hbern := one_sub_mul_le_pow (by positivity : 0 ≤ 4 * η)
          (by rw [hη]; norm_num : 4 * η ≤ 1) (2 * (T - 1 - (t : ℕ)))
        have hle_2T : ((2 * (T - 1 - (t : ℕ)) : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left 2 ((Nat.sub_le _ _).trans (Nat.sub_le T 1))
        have hmul_le : ((2 * (T - 1 - (t : ℕ)) : ℕ) : ℝ) * (4 * η) ≤ 8 / 100 :=
          (mul_le_mul_of_nonneg_right hle_2T (by positivity)).trans_eq (by rw [hT, hη]; norm_num)
        exact (by norm_num : (92 / 100 : ℝ) = 1 - 8 / 100).trans_le
          ((sub_le_sub_left hmul_le 1).trans hbern)
      have hnn1 : 0 ≤ G ^ 2 * η ^ 2 * Δ ^ 2 * (S / (T : ℝ)) :=
        mul_nonneg (by positivity) (div_nonneg hS_pos.le hT_pos.le)
      calc (92 / 100) * G ^ 2 * η ^ 2 * Δ ^ 2 * (S / (T : ℝ))
          = (92 / 100) * (G ^ 2 * η ^ 2 * Δ ^ 2 * (S / (T : ℝ))) := by ring
        _ ≤ (1 - 4 * η) ^ (2 * (T - 1 - (t : ℕ))) *
              (G ^ 2 * η ^ 2 * Δ ^ 2 * (1 / (σ t) ^ 2)) :=
            mul_le_mul hpow_ge (mul_le_mul_of_nonneg_left (hσ_bounds t).2 (by positivity))
              hnn1 (pow_nonneg (by rw [hη]; norm_num) _)
        _ = (1 - 4 * η) ^ (2 * (T - 1 - (t : ℕ))) *
              (G ^ 2 * η ^ 2 * Δ ^ 2 / (σ t) ^ 2) := by ring
    calc 184000 * G ^ 2 * η ^ 2 * Δ ^ 2 * (S / (T : ℝ))
        = 2 * ((T : ℝ) * ((92 / 100) * G ^ 2 * η ^ 2 * Δ ^ 2 * (S / (T : ℝ)))) := by rw [hT]; ring
      _ = 2 * ∑ _t : Fin T, ((92 / 100) * G ^ 2 * η ^ 2 * Δ ^ 2 * (S / (T : ℝ))) := by simp
      _ ≤ 2 * ∑ t : Fin T, (1 - 4 * η) ^ (2 * (T - 1 - (t : ℕ))) *
            (G ^ 2 * η ^ 2 * Δ ^ 2 / (σ t) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hterm_ge t) (by norm_num)
  have herr_small : 64 * (T : ℝ) * η * B₁ ^ 4 <
      69312 * G ^ 2 * η ^ 2 * Δ ^ 2 * (S / (T : ℝ)) := by
    have hB4 : B₁ ^ 4 < Δ ^ 4 := pow_lt_pow_left₀ hB₁_lt_Δ hB₁_pos.le (by norm_num)
    have h64 : 64 * (T : ℝ) * η < 1 := by rw [hT, hη]; norm_num
    have hlhs_lt : 64 * (T : ℝ) * η * B₁ ^ 4 < Δ ^ 2 * Δ ^ 2 :=
      (mul_lt_mul h64 hB4.le (pow_pos hB₁_pos 4) zero_le_one).trans_eq (by ring)
    have hΔ_le2 : Δ ≤ (1 / 1000 : ℝ) ^ 2 := by
      rw [hΔ]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num : 2 ≤ 7)
    have hΔ2_lt : Δ ^ 2 < 34656 * G ^ 2 * η ^ 2 :=
      (pow_le_pow_left₀ hΔ_pos.le hΔ_le2 2).trans_lt (by rw [hG_sq, hη]; norm_num)
    have hrhs_ge : 34656 * G ^ 2 * η ^ 2 * Δ ^ 2 ≤
        69312 * G ^ 2 * η ^ 2 * Δ ^ 2 * (S / (T : ℝ)) :=
      (show 34656 * G ^ 2 * η ^ 2 * Δ ^ 2 = 69312 * G ^ 2 * η ^ 2 * Δ ^ 2 * (1 / 2) by ring)
        |>.trans_le (mul_le_mul_of_nonneg_left hST_ge (by positivity))
    exact hlhs_lt.trans ((mul_lt_mul_of_pos_right hΔ2_lt (sq_pos_of_pos hΔ_pos)).trans_le hrhs_ge)
  rw [hrhs_eq]; linarith [hu_sum_ge, herr_small, htraj]

/-- **Controllable LQR counterexample to the unsquared geometric-tail formula**: on the genuine
controllable scalar LQR system $A = 0$, $B = 1$, $Q = 1$, $R = 1$, $\Sigma_w = 1$ with parameters
$\beta_0 = \beta_1 = \sigma_w = \psi = 1$, $\bar{J} = 4$, initial policy $K_0 = 0$, average power
budget $\bar{\sigma}_p^2 = 1$, horizon $T = 100000$, step-size $\eta = 10^{-7}$, and symmetric
matrix Rademacher noise of radius $\Delta = \sigma_N = 10^{-21}$, every hypothesis of
`thm_lqr_pagd` holds, yet the printed bound omitting the square on
$\sum_{t = t_{\mathrm{switch}}}^{T-1} \gamma_{\mu\eta}^{T-t-1}$ fails strictly. -/
theorem counterexample_lqr_pagd_unsquared_bound :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0; let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1; let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Sigma_w : Matrix (Fin 1) (Fin 1) ℝ := 1
    let β₀ : ℝ := 1; let β₁ : ℝ := 1; let σ_w : ℝ := 1; let ψ : ℝ := 1; let J_bar : ℝ := 4
    let K₀ : Matrix (Fin 1) (Fin 1) ℝ := 0; let T : ℕ := 100000; let Pavg : ℝ := 1
    let η : ℝ := (1 / 1000 : ℝ) ^ 2 / 10; let Δ : ℝ := (1 / 1000 : ℝ) ^ 7; let σ_N : ℝ := Δ
    let noise := matrixRademacherNoise 1 1 (Δ • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    let G := lqrGradBound β₀ σ_w ψ J_bar; let D := lqrSmoothRadius β₀ σ_w ψ J_bar
    let L := lqrSmoothConst 1 β₀ σ_w ψ J_bar; let μ := lqrPLConst β₀ σ_w J_bar
    let σ_lb := localPowerLowerBound G Δ η D μ J_bar; let σ := ctgPower T Pavg μ η σ_lb
    let tsw := ctgSwitchIdx T Pavg μ η σ_lb; let γ := contrFactor μ η
    IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar ∧
      K₀ ∈ lqrSublevelSet A B Q R Sigma_w J_bar ∧
      IsZeroMeanBoundedVarMatrixNoise 1 1 rademacherMeasure noise σ_N ∧
      IsAlmostSurelyBoundedMatrixNoise 1 1 T rademacherMeasure noise Δ ∧
      0 < η ∧ η < min (D / G) (1 / (4 * L)) ∧ 0 < Pavg ∧
      localPowerLowerBoundSq G Δ η D μ J_bar ≤ Pavg ∧
      (1 - μ * η) ^ T * (lqrCost A B Q R Sigma_w K₀ - lqrOptValue A B Q R Sigma_w) +
        L * G ^ 2 * η ^ 2 * σ_N ^ 2 *
          ((∑ t ∈ Finset.Iio tsw, γ ^ (2 * (T - (t : ℕ) - 1))) / σ_lb ^ 2 +
            (∑ t ∈ Finset.Ici tsw, γ ^ (T - (t : ℕ) - 1)) /
              ((T : ℝ) * Pavg - (tsw : ℝ) * σ_lb ^ 2)) <
        ∫ ω, (lqrCost A B Q R Sigma_w
          (lqrPagdFinIter 1 1 T (lqrGrad A B Q R Sigma_w) η G σ K₀ (fun s ↦ noise s ω) T) -
            lqrOptValue A B Q R Sigma_w) ∂rademacherMeasure :=
  counterexample_lqr_pagd_of_params (T := 100000) (by norm_num) rfl rfl

end CounterexampleUnsquaredLQR

/-! ### Section 5: Joint Non-Vacuous Controllable Two-State LQR PAGD Witness -/

/-- **Joint non-vacuity witness for `thm_lqr_pagd` on a controllable two-state, two-input LQR
system**: there exist controllable $2 \times 2$ LQR matrices $(A, B, Q, R, \Sigma_w)$, positive
parameters $(\beta_0, \beta_1, \sigma_w, \psi, \bar{J})$, a non-optimal stabilizing initial policy
$K_0 \in \mathcal{K}(\bar{J})$ with $J^\star < J(K_0)$, non-zero symmetric matrix Rademacher
channel noise ($\sigma_N = \Delta > 0$) over horizon $T = 2$, step-size $\eta$, and power budget
$\bar{\sigma}_p^2$ simultaneously satisfying every hypothesis of `thm_lqr_pagd` together with
almost-sure sublevel invariance, average transmit-power feasibility, and the sharp `CtG`
suboptimality bound. -/
theorem exists_nonvacuous_lqr_pagd_witness :
    ∃ (A B Q R Sigma_w K₀ M₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (β₀ β₁ σ_w ψ J_bar η Pavg σ_N Δ : ℝ),
      let noise := matrixRademacherNoise 2 2 M₀
      let G := lqrGradBound β₀ σ_w ψ J_bar; let D := lqrSmoothRadius β₀ σ_w ψ J_bar
      let L := lqrSmoothConst 2 β₀ σ_w ψ J_bar; let μ := lqrPLConst β₀ σ_w J_bar
      let σ_lb := localPowerLowerBound G Δ η D μ J_bar; let σ := ctgPower 2 Pavg μ η σ_lb
      let tsw := ctgSwitchIdx 2 Pavg μ η σ_lb; let γ := contrFactor μ η
      IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar ∧
        K₀ ∈ lqrSublevelSet A B Q R Sigma_w J_bar ∧
        lqrOptValue A B Q R Sigma_w < lqrCost A B Q R Sigma_w K₀ ∧ 0 < σ_N ∧
        IsZeroMeanBoundedVarMatrixNoise 2 2 rademacherMeasure noise σ_N ∧
        IsAlmostSurelyBoundedMatrixNoise 2 2 2 rademacherMeasure noise Δ ∧
        0 < η ∧ η < min (D / G) (1 / (4 * L)) ∧ 0 < Pavg ∧
        localPowerLowerBoundSq G Δ η D μ J_bar ≤ Pavg ∧
        (∀ᵐ ω ∂rademacherMeasure, ∀ t ≤ 2,
          lqrPagdFinIter 2 2 2 (lqrGrad A B Q R Sigma_w) η G σ K₀ (fun s ↦ noise s ω) t ∈
            lqrSublevelSet A B Q R Sigma_w J_bar) ∧
        ((∑ t : Fin 2, ∫ ω, ‖lqrPagdEncode 2 2 (σ t) G
          (lqrGrad A B Q R Sigma_w
            (lqrPagdFinIter 2 2 2 (lqrGrad A B Q R Sigma_w) η G σ K₀
              (fun s ↦ noise s ω) (t : ℕ)))‖ ^ 2 ∂rademacherMeasure) / (2 : ℝ) ≤ Pavg) ∧
        ∫ ω, (lqrCost A B Q R Sigma_w
            (lqrPagdFinIter 2 2 2 (lqrGrad A B Q R Sigma_w) η G σ K₀ (fun s ↦ noise s ω) 2) -
              lqrOptValue A B Q R Sigma_w) ∂rademacherMeasure ≤
          (1 - μ * η) ^ 2 * (lqrCost A B Q R Sigma_w K₀ - lqrOptValue A B Q R Sigma_w) +
            L * G ^ 2 * η ^ 2 * σ_N ^ 2 *
              ((∑ t ∈ Finset.Iio tsw, γ ^ (2 * (2 - (t : ℕ) - 1))) / σ_lb ^ 2 +
                (∑ t ∈ Finset.Ici tsw, γ ^ (2 - (t : ℕ) - 1)) ^ 2 /
                  ((2 : ℝ) * Pavg - (tsw : ℝ) * σ_lb ^ 2)) := by
  obtain ⟨A, B, Q, R, Sigma_w, β₀, β₁, σ_w, ψ, J_bar, K₀, hP, hK₀, hgap⟩ :=
    exists_isLQRParamBound_fin_two
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let σ_N : ℝ := ‖M₀‖; let Δ : ℝ := ‖M₀‖
  let G := lqrGradBound β₀ σ_w ψ J_bar; let D := lqrSmoothRadius β₀ σ_w ψ J_bar
  let L := lqrSmoothConst 2 β₀ σ_w ψ J_bar; let μ := lqrPLConst β₀ σ_w J_bar
  let η : ℝ := (1 / 2) * min (D / G) (1 / (4 * L))
  let Pavg : ℝ := localPowerLowerBoundSq G Δ η D μ J_bar + 1
  have hM₀_ne : M₀ ≠ 0 := fun h0 ↦ by have := congr_fun (congr_fun h0 0) 0; simp [M₀] at this
  have hσ_N_pos : 0 < σ_N := norm_pos_iff.mpr hM₀_ne
  obtain ⟨_, _, _, _, hsmooth, _, hbdd, _, _⟩ := lqr_flat_domain_bridge hP hK₀
  have hL_pos : 0 < L := hsmooth.1
  have hmin_pos : 0 < min (D / G) (1 / (4 * L)) :=
    lt_min (div_pos hsmooth.2.1 hbdd.1) (by positivity)
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη_ub : η < min (D / G) (1 / (4 * L)) := by dsimp only [η]; linarith
  have hPavg : 0 < Pavg := by
    dsimp only [Pavg]; linarith [localPowerLowerBoundSq_nonneg G Δ η D μ J_bar]
  have hbudget : localPowerLowerBoundSq G Δ η D μ J_bar ≤ Pavg := by dsimp only [Pavg]; linarith
  have hnoise := isZeroMeanBoundedVarMatrixNoise_matrixRademacherNoise 2 2 M₀
  have hbdd_noise := isAlmostSurelyBoundedMatrixNoise_matrixRademacherNoise 2 2 2 M₀
  have hmain := thm_lqr_pagd (T := 2) hP hK₀ hnoise hbdd_noise hη0 hη_ub hPavg hbudget
  have hpwr := thm_lqr_pagd_avg_encode_power_le (T := 2) hP hK₀ hnoise hbdd_noise
    hη0 hη_ub hPavg hbudget
  exact ⟨A, B, Q, R, Sigma_w, K₀, M₀, β₀, β₁, σ_w, ψ, J_bar, η, Pavg, σ_N, Δ,
    hP, hK₀, hgap, hσ_N_pos, hnoise, hbdd_noise, hη0, hη_ub, hPavg, hbudget,
    hmain.1, hpwr, hmain.2⟩

end Papers.arxiv_2507_15806
