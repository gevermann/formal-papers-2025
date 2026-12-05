module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Wu, Chao Ning, "Distributionally
   Robust Model Predictive Control with Mixture of Gaussian Processes", arXiv:2502.05448 (v1),
   https://arxiv.org/abs/2502.05448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import Papers.arxiv_2502_05448.SOCPReformulation
public import Papers.arxiv_2502_05448.TubeMPC

import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# MoGP-DR-MPC Optimization, Recursive Feasibility, and Closed-Loop Stability

This module formalizes Sections IV.B–C and V of Jingyi Wu and Chao Ning,
*Distributionally Robust Model Predictive Control with Mixture of Gaussian Processes*
(`arXiv:2502.05448v1`), under standard Lean axioms:

1. **$\mathrm{MoGP\text{-}DR\text{-}MPC}$ optimization problems $\mathscr{P}(x_t)$ and
   $\mathscr{P}_{MoDR}(x_t)$ and Weierstrass attainment**: nominal rollout `nominalRollout`,
   quadratic stage/terminal form `quadForm`, finite-horizon objective `mpcCost`, one-step
   nominal-plus-error prediction `oneStepMeanState`, feasibility predicates `IsMPCFeasible`
   ($\mathscr{P}(x_t)$) and `IsMoDRMPCFeasible` ($\mathscr{P}_{MoDR}(x_t)$) parameterized directly
   by the state-dependent MoGP mode counts $M_\tau(x)$, gating weights $\gamma_{\tau,j}(x)$,
   predictive means $\mu_{\tau,j}(x)$, and variances $\Sigma_{\tau,j}(x)$, exact equivalence via
   Theorem 1 (`isMPCFeasible_iff_isMoDRMPCFeasible`), compactness of the feasible plan set
   (`isCompact_isMoDRMPCFeasibleSet`), and Weierstrass existence of optimal plans
   (`exists_optimal_modrMPC`).
2. **Recursive feasibility (Theorem 2)**: shifted candidate plan `shiftedMPCPlan`
   ($\Lambda_{t+1} = [s_{1|t}^*, v_{1|t}^*, \dots, K s_{N|t}^*]$), `recursive_feasibility` showing
   that $\Lambda_{t+1}$ is feasible for $\mathscr{P}_{MoDR}(x_{t+1})$ for every disturbance
   realization $w_t \in \mathbb{W}$ and updated state-dependent MoGP parameters at $x_{t+1}$, and
   closed-loop trajectory induction (`closedLoopTraj`, `recursive_feasibility_closedLoop`).
3. **Closed-loop stability (Theorem 3)**: existence and uniqueness of a strictly positive
   definite stabilizing DARE solution $P \succ 0$
   (`existsUnique_posDef_isStabilizingDARE_of_posDef`),
   Riccati Lyapunov decrease (`lyapunov_decrease_of_isStabilizingDARE`), exact shifted-cost
   identity (`mpcCost_shiftedMPCPlan`), monotone cost descent
   $J_{t+1}^* + \|s_{0|t}^*\|_Q^2 + \|v_{0|t}^*\|_R^2 \le J_t^*$ (`optimal_mpcCost_succ_le`),
   telescoping partial-sum bound (`sum_stageCost_le_optimal_mpcCost_sub`), summability of stage
   costs (`summable_optimal_stageCost`), and asymptotic convergence $\lim_{t \to \infty} s_{0|t}^* =
   0$, $\lim_{t \to \infty} v_{0|t}^* = 0$, $x_t - s_{0|t}^* \in \mathcal{Z}$, and
   $\lim_{t \to \infty} \mathrm{dist}(x_t, \mathcal{Z}) = 0$ (`closed_loop_stability`).

## Main declarations

- `Papers.arxiv_2502_05448.MPCPlan`, `Papers.arxiv_2502_05448.nominalRollout`,
  `Papers.arxiv_2502_05448.quadForm`, `Papers.arxiv_2502_05448.mpcCost`,
  `Papers.arxiv_2502_05448.oneStepMeanState`, `Papers.arxiv_2502_05448.IsMPCFeasible`,
  `Papers.arxiv_2502_05448.IsMoDRMPCFeasible`,
  `Papers.arxiv_2502_05448.isMPCFeasible_iff_isMoDRMPCFeasible`,
  `Papers.arxiv_2502_05448.isCompact_isMoDRMPCFeasibleSet`,
  `Papers.arxiv_2502_05448.exists_optimal_modrMPC`.
- `Papers.arxiv_2502_05448.shiftedMPCPlan`, `Papers.arxiv_2502_05448.recursive_feasibility`,
  `Papers.arxiv_2502_05448.closedLoopTraj`,
  `Papers.arxiv_2502_05448.recursive_feasibility_closedLoop`.
- `Papers.arxiv_2502_05448.existsUnique_posDef_isStabilizingDARE_of_posDef`,
  `Papers.arxiv_2502_05448.lyapunov_decrease_of_isStabilizingDARE`,
  `Papers.arxiv_2502_05448.mpcCost_shiftedMPCPlan`,
  `Papers.arxiv_2502_05448.optimal_mpcCost_succ_le`,
  `Papers.arxiv_2502_05448.sum_stageCost_le_optimal_mpcCost_sub`,
  `Papers.arxiv_2502_05448.summable_optimal_stageCost`,
  `Papers.arxiv_2502_05448.closed_loop_stability`.

## Source correspondence

Corresponds to Sections IV.B–C and V of `main.tex`
(`arXiv:2502.05448v1`):

- Section IV.B (`\label{problem}`, lines 272–290): `MPCPlan`, `nominalRollout`, `quadForm`,
  `mpcCost`, `oneStepMeanState`, `IsMPCFeasible`.
- Section IV.C (`\label{final_problem}`, lines 421–444): `IsMoDRMPCFeasible`,
  `isMPCFeasible_iff_isMoDRMPCFeasible`, `isCompact_isMoDRMPCFeasibleSet`,
  `exists_optimal_modrMPC`.
- Section V, Theorem 2 (`\label{recursive_feasibilty}`, lines 451–458): `shiftedMPCPlan`,
  `recursive_feasibility`, `closedLoopTraj`, `recursive_feasibility_closedLoop`.
- Section V, Theorem 3 (`\label{closed-loop stability}`, lines 462–494):
  `existsUnique_posDef_isStabilizingDARE_of_posDef`, `lyapunov_decrease_of_isStabilizingDARE`,
  `mpcCost_shiftedMPCPlan`, `optimal_mpcCost_succ_le`, `sum_stageCost_le_optimal_mpcCost_sub`,
  `summable_optimal_stageCost`, `closed_loop_stability`.

## Formalization Notes

See `README.md#formalization-notes` for the sign-and-inequality-reversal slip in the
telescoping step of the proof of Theorem 3 (`main.tex` line 493); `optimal_mpcCost_succ_le` and
`sum_stageCost_le_optimal_mpcCost_sub` establish the sharp monotone descent inequality
$\sum_{t=0}^{T-1} (\|s_{0|t}^*\|_Q^2 + \|v_{0|t}^*\|_R^2) \le J_0^* - J_T^* \le J_0^*$ from which
Theorem 3 follows.
-/

@[expose] public section

namespace Papers.arxiv_2502_05448

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. State-Dependent MoGP-DR-MPC Problems and Weierstrass Attainment -/

section MPCFormulation

/-- Decision variables `(s₀, v)` of the $N$-step tube MPC problems $\mathscr{P}(x_t)$ and
$\mathscr{P}_{MoDR}(x_t)$. -/
abbrev MPCPlan (n m N : ℕ) :=
  EuclideanSpace ℝ (Fin n) × (Fin N → EuclideanSpace ℝ (Fin m))

/-- Nominal predicted state trajectory $s_{k+1|t} = A s_{k|t} + B v_{k|t}$ for $k = 0, \dots, N-1$
starting from $s_{0|t} = s_0$. -/
def nominalRollout {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (s₀ : EuclideanSpace ℝ (Fin n)) (v : Fin N → EuclideanSpace ℝ (Fin m)) :
    Fin (N + 1) → EuclideanSpace ℝ (Fin n) :=
  Fin.induction s₀ (fun k sk ↦ nominalStep A B sk (v k))

/-- Definitional unfolding of `nominalRollout`. -/
theorem nominalRollout_def {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (s₀ : EuclideanSpace ℝ (Fin n))
    (v : Fin N → EuclideanSpace ℝ (Fin m)) :
    nominalRollout A B s₀ v = Fin.induction s₀ (fun k sk ↦ nominalStep A B sk (v k)) := rfl

@[simp]
theorem nominalRollout_zero {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (s₀ : EuclideanSpace ℝ (Fin n))
    (v : Fin N → EuclideanSpace ℝ (Fin m)) :
    nominalRollout A B s₀ v 0 = s₀ := rfl

@[simp]
theorem nominalRollout_succ {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (s₀ : EuclideanSpace ℝ (Fin n))
    (v : Fin N → EuclideanSpace ℝ (Fin m)) (k : Fin N) :
    nominalRollout A B s₀ v k.succ =
      nominalStep A B (nominalRollout A B s₀ v k.castSucc) (v k) := by
  simp [nominalRollout]

theorem continuous_nominalRollout {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (k : Fin (N + 1)) :
    Continuous (fun p : MPCPlan n m N ↦ nominalRollout A B p.1 p.2 k) := by
  induction k using Fin.induction with
  | zero => exact continuous_fst
  | succ k ih =>
    have hstep : Continuous (fun p : MPCPlan n m N ↦
        matMulVecEuc A (nominalRollout A B p.1 p.2 k.castSucc) + matMulVecEuc B (p.2 k)) :=
      ((continuous_matMulVecEuc A).comp ih).add
        ((continuous_matMulVecEuc B).comp ((continuous_apply k).comp continuous_snd))
    simpa only [nominalRollout_succ, nominalStep_def] using hstep

theorem nominalRollout_linear {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (a b : ℝ)
    (s₁ s₂ : EuclideanSpace ℝ (Fin n)) (v₁ v₂ : Fin N → EuclideanSpace ℝ (Fin m))
    (k : Fin (N + 1)) :
    nominalRollout A B (a • s₁ + b • s₂) (a • v₁ + b • v₂) k =
      a • nominalRollout A B s₁ v₁ k + b • nominalRollout A B s₂ v₂ k := by
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    simp only [nominalRollout_succ, ih, nominalStep_def, Pi.add_apply, Pi.smul_apply,
      matMulVecEuc_add, matMulVecEuc_smul, smul_add]
    abel

/-- Weighted quadratic form $\|x\|_M^2 = x^\top M x$ on `EuclideanSpace ℝ (Fin p)`. -/
def quadForm {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)

/-- Definitional unfolding of `quadForm`. -/
theorem quadForm_def {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    quadForm M x = x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := rfl

@[simp]
theorem quadForm_zero {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    quadForm M 0 = 0 := by simp [quadForm]

theorem quadForm_nonneg {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ (Fin p)) :
    0 ≤ quadForm M x := by
  simpa [quadForm] using hM.dotProduct_mulVec_nonneg x.ofLp

theorem quadForm_pos {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosDef)
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ≠ 0) :
    0 < quadForm M x := by
  apply hM.dotProduct_mulVec_pos
  intro hzero
  apply hx
  ext j
  exact congrFun hzero j

theorem quadForm_ge_mul_norm_sq {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin p), c * ‖x‖ ^ 2 ≤ quadForm M x := by
  obtain ⟨c, _, hc, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ M) continuous_const fun _ ↦ hM
  refine ⟨c, hc, fun x ↦ ?_⟩
  simpa [quadForm, Matrix.toQuadraticForm'_apply] using (hbds () x).1

theorem continuous_quadForm {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    Continuous (quadForm M) := by
  have heq : quadForm M = fun x : EuclideanSpace ℝ (Fin p) ↦ inner ℝ x (matMulVecEuc M x) := by
    ext x
    simp [quadForm, PiLp.inner_apply, dotProduct, mul_comm]
  rw [heq]
  exact continuous_id.inner (continuous_matMulVecEuc M)

private lemma dotProduct_mulVec_comm_of_isSymm {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsSymm) (u v : Fin p → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [← hM.eq, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm, hM.eq]

theorem convexOn_quadForm {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef) :
    ConvexOn ℝ Set.univ (quadForm M) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsymm : M.IsSymm := hM.isHermitian.isSymm
  have hexpand :
      a * quadForm M x + b * quadForm M y - quadForm M (a • x + b • y) =
        a * b * quadForm M (x - y) := by
    dsimp [quadForm]
    change a * (x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)) + b * (y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) -
        ((a • x.ofLp + b • y.ofLp) ⬝ᵥ (M *ᵥ (a • x.ofLp + b • y.ofLp))) =
      a * b * ((x.ofLp - y.ofLp) ⬝ᵥ (M *ᵥ (x.ofLp - y.ofLp)))
    have hxy : y.ofLp ⬝ᵥ (M *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) :=
      dotProduct_mulVec_comm_of_isSymm hsymm y.ofLp x.ofLp
    have hplus : (a • x.ofLp + b • y.ofLp) ⬝ᵥ (M *ᵥ (a • x.ofLp + b • y.ofLp)) =
        a * (a * (x.ofLp ⬝ᵥ (M *ᵥ x.ofLp))) + 2 * (a * (b * (x.ofLp ⬝ᵥ (M *ᵥ y.ofLp)))) +
          b * (b * (y.ofLp ⬝ᵥ (M *ᵥ y.ofLp))) := by
      simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, smul_dotProduct,
        Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hxy]
      ring
    have hminus : (x.ofLp - y.ofLp) ⬝ᵥ (M *ᵥ (x.ofLp - y.ofLp)) =
        x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) - 2 * (x.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) + y.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
      simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hxy]
      ring
    rw [hplus, hminus]
    have ha' : a - a ^ 2 = a * b := by
      calc a - a ^ 2 = a * (1 - a) := by ring
        _ = a * b := by rw [← hab]; ring
    have hb' : b - b ^ 2 = a * b := by
      calc b - b ^ 2 = b * (1 - b) := by ring
        _ = a * b := by rw [← hab]; ring
    calc a * (x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)) + b * (y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) -
            (a * (a * (x.ofLp ⬝ᵥ (M *ᵥ x.ofLp))) + 2 * (a * (b * (x.ofLp ⬝ᵥ (M *ᵥ y.ofLp)))) +
              b * (b * (y.ofLp ⬝ᵥ (M *ᵥ y.ofLp))))
        = (a - a ^ 2) * (x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)) - 2 * (a * b) * (x.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) +
            (b - b ^ 2) * (y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) := by ring
      _ = (a * b) * (x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)) - 2 * (a * b) * (x.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) +
            (a * b) * (y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) := by rw [ha', hb']
      _ = a * b * (x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) - 2 * (x.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) +
            y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) := by ring
  have hdiff : 0 ≤ a * b * quadForm M (x - y) :=
    mul_nonneg (mul_nonneg ha hb) (quadForm_nonneg hM (x - y))
  simpa only [smul_eq_mul] using (by linarith : quadForm M (a • x + b • y) ≤
    a * quadForm M x + b * quadForm M y)

/-- Finite-horizon MPC quadratic objective
$J_N(s_0, \mathbf{v}) = \sum_{k=0}^{N-1} (\|s_k\|_Q^2 + \|v_k\|_R^2) + \|s_N\|_P^2$. -/
def mpcCost {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (s₀ : EuclideanSpace ℝ (Fin n))
    (v : Fin N → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ k : Fin N,
      (quadForm Q (nominalRollout A B s₀ v k.castSucc) + quadForm R (v k))) +
    quadForm P (nominalRollout A B s₀ v (Fin.last N))

/-- Definitional unfolding of `mpcCost`. -/
theorem mpcCost_def {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (s₀ : EuclideanSpace ℝ (Fin n))
    (v : Fin N → EuclideanSpace ℝ (Fin m)) :
    mpcCost A B Q R P s₀ v =
      (∑ k : Fin N,
          (quadForm Q (nominalRollout A B s₀ v k.castSucc) + quadForm R (v k))) +
        quadForm P (nominalRollout A B s₀ v (Fin.last N)) := rfl

theorem mpcCost_nonneg {n m N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef)
    (s₀ : EuclideanSpace ℝ (Fin n)) (v : Fin N → EuclideanSpace ℝ (Fin m)) :
    0 ≤ mpcCost A B Q R P s₀ v :=
  add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (quadForm_nonneg hQ _) (quadForm_nonneg hR _))
    (quadForm_nonneg hP _)

theorem continuous_mpcCost {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun p : MPCPlan n m N ↦ mpcCost A B Q R P p.1 p.2) := by
  dsimp [mpcCost]
  refine Continuous.add ?_ ((continuous_quadForm P).comp (continuous_nominalRollout A B _))
  have hsum : ∀ s : Finset (Fin N), Continuous (fun p : MPCPlan n m N ↦
      ∑ k ∈ s, (quadForm Q (nominalRollout A B p.1 p.2 k.castSucc) + quadForm R (p.2 k))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact (((continuous_quadForm Q).comp (continuous_nominalRollout A B k.castSucc)).add
        ((continuous_quadForm R).comp ((continuous_apply k).comp continuous_snd))).add ih
  exact hsum Finset.univ

/-- One-step nominal-plus-error state prediction $z_{1|t} = s_{1|t} + (A + BK)(x_t - s_{0|t})$
entering the DR-CVaR and SOCP constraints. -/
def oneStepMeanState {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (hN : 1 ≤ N) (x_t : EuclideanSpace ℝ (Fin n))
    (plan : MPCPlan n m N) : EuclideanSpace ℝ (Fin n) :=
  nominalRollout A B plan.1 plan.2 ⟨1, Nat.lt_succ_of_le hN⟩ +
    matMulVecEuc (A + B * K) (x_t - plan.1)

/-- Definitional unfolding of `oneStepMeanState`. -/
theorem oneStepMeanState_def {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (hN : 1 ≤ N)
    (x_t : EuclideanSpace ℝ (Fin n)) (plan : MPCPlan n m N) :
    oneStepMeanState A B K hN x_t plan =
      nominalRollout A B plan.1 plan.2 ⟨1, Nat.lt_succ_of_le hN⟩ +
        matMulVecEuc (A + B * K) (x_t - plan.1) := rfl

theorem continuous_oneStepMeanState {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (hN : 1 ≤ N)
    (x_t : EuclideanSpace ℝ (Fin n)) :
    Continuous (oneStepMeanState A B K hN x_t) :=
  (continuous_nominalRollout A B _).add
    ((continuous_matMulVecEuc (A + B * K)).comp (continuous_const.sub continuous_fst))

/-- Feasibility of the original DR-CVaR MPC problem $\mathscr{P}(x_t)$ (`\label{problem}`,
lines 273–288). -/
def IsMPCFeasible {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (𝕌 : Set (EuclideanSpace ℝ (Fin m))) (w₁ w₂ : EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Fin n → ℕ)
    (γ μ sigma : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n), Fin (M x τ) → ℝ)
    (hN : 1 ≤ N) (x_t : EuclideanSpace ℝ (Fin n)) (plan : MPCPlan n m N) : Prop :=
  let 𝒵 := mRPISet A B K (boxSet w₁ w₂)
  let z₁ := oneStepMeanState A B K hN x_t plan
  x_t - plan.1 ∈ 𝒵 ∧
    (∀ (i : Fin 2) (τ : Fin n),
      SatisfiesDRCVaRConstraint (z₁.ofLp τ) (if i = 0 then x₁.ofLp τ else x₂.ofLp τ) ε i
        (γ x_t τ) (coordInterval w₁ w₂ τ) (μ x_t τ) (sigma x_t τ)) ∧
    (∀ k : Fin (N + 1), 2 ≤ k.1 → k.1 < N →
      nominalRollout A B plan.1 plan.2 k ∈ pontryaginDiff (boxSet x₁ x₂) 𝒵) ∧
    (∀ k : Fin N, plan.2 k ∈ pontryaginDiff 𝕌 (matMulVecEuc K '' 𝒵)) ∧
    nominalRollout A B plan.1 plan.2 (Fin.last N) ∈ terminalSet A B K (boxSet x₁ x₂) 𝕌 𝒵

/-- Definitional unfolding of `IsMPCFeasible`. -/
theorem isMPCFeasible_def {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (𝕌 : Set (EuclideanSpace ℝ (Fin m)))
    (w₁ w₂ : EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Fin n → ℕ)
    (γ μ sigma : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n), Fin (M x τ) → ℝ)
    (hN : 1 ≤ N) (x_t : EuclideanSpace ℝ (Fin n)) (plan : MPCPlan n m N) :
    IsMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x_t plan =
      (let 𝒵 := mRPISet A B K (boxSet w₁ w₂)
      let z₁ := oneStepMeanState A B K hN x_t plan
      x_t - plan.1 ∈ 𝒵 ∧
        (∀ (i : Fin 2) (τ : Fin n),
          SatisfiesDRCVaRConstraint (z₁.ofLp τ) (if i = 0 then x₁.ofLp τ else x₂.ofLp τ) ε i
            (γ x_t τ) (coordInterval w₁ w₂ τ) (μ x_t τ) (sigma x_t τ)) ∧
        (∀ k : Fin (N + 1), 2 ≤ k.1 → k.1 < N →
          nominalRollout A B plan.1 plan.2 k ∈ pontryaginDiff (boxSet x₁ x₂) 𝒵) ∧
        (∀ k : Fin N, plan.2 k ∈ pontryaginDiff 𝕌 (matMulVecEuc K '' 𝒵)) ∧
        nominalRollout A B plan.1 plan.2 (Fin.last N) ∈
          terminalSet A B K (boxSet x₁ x₂) 𝕌 𝒵) := rfl

/-- Feasibility of the reformulated tractable MoGP-DR-MPC problem $\mathscr{P}_{MoDR}(x_t)$
(`\label{final_problem}`, lines 422–438). -/
def IsMoDRMPCFeasible {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (𝕌 : Set (EuclideanSpace ℝ (Fin m))) (w₁ w₂ : EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Fin n → ℕ)
    (γ μ sigma : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n), Fin (M x τ) → ℝ)
    (hN : 1 ≤ N) (x_t : EuclideanSpace ℝ (Fin n)) (plan : MPCPlan n m N) : Prop :=
  let 𝒵 := mRPISet A B K (boxSet w₁ w₂)
  let z₁ := oneStepMeanState A B K hN x_t plan
  let socpLowerMargin : Fin n → ℝ := fun τ ↦
    socpTighteningMargin (w₁.ofLp τ) (w₂.ofLp τ) ε 0 (γ x_t τ) (μ x_t τ) (sigma x_t τ)
  let socpUpperMargin : Fin n → ℝ := fun τ ↦
    socpTighteningMargin (w₁.ofLp τ) (w₂.ofLp τ) ε 1 (γ x_t τ) (μ x_t τ) (sigma x_t τ)
  x_t - plan.1 ∈ 𝒵 ∧
    z₁ ∈ boxSet (x₁ + WithLp.toLp 2 socpLowerMargin) (x₂ - WithLp.toLp 2 socpUpperMargin) ∧
    (∀ k : Fin (N + 1), 2 ≤ k.1 → k.1 < N →
      nominalRollout A B plan.1 plan.2 k ∈ pontryaginDiff (boxSet x₁ x₂) 𝒵) ∧
    (∀ k : Fin N, plan.2 k ∈ pontryaginDiff 𝕌 (matMulVecEuc K '' 𝒵)) ∧
    nominalRollout A B plan.1 plan.2 (Fin.last N) ∈ terminalSet A B K (boxSet x₁ x₂) 𝕌 𝒵

/-- Definitional unfolding of `IsMoDRMPCFeasible`. -/
theorem isMoDRMPCFeasible_def {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (𝕌 : Set (EuclideanSpace ℝ (Fin m)))
    (w₁ w₂ : EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Fin n → ℕ)
    (γ μ sigma : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n), Fin (M x τ) → ℝ)
    (hN : 1 ≤ N) (x_t : EuclideanSpace ℝ (Fin n)) (plan : MPCPlan n m N) :
    IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x_t plan =
      (let 𝒵 := mRPISet A B K (boxSet w₁ w₂)
      let z₁ := oneStepMeanState A B K hN x_t plan
      let socpLowerMargin : Fin n → ℝ := fun τ ↦
        socpTighteningMargin (w₁.ofLp τ) (w₂.ofLp τ) ε 0 (γ x_t τ) (μ x_t τ) (sigma x_t τ)
      let socpUpperMargin : Fin n → ℝ := fun τ ↦
        socpTighteningMargin (w₁.ofLp τ) (w₂.ofLp τ) ε 1 (γ x_t τ) (μ x_t τ) (sigma x_t τ)
      x_t - plan.1 ∈ 𝒵 ∧
        z₁ ∈ boxSet (x₁ + WithLp.toLp 2 socpLowerMargin) (x₂ - WithLp.toLp 2 socpUpperMargin) ∧
        (∀ k : Fin (N + 1), 2 ≤ k.1 → k.1 < N →
          nominalRollout A B plan.1 plan.2 k ∈ pontryaginDiff (boxSet x₁ x₂) 𝒵) ∧
        (∀ k : Fin N, plan.2 k ∈ pontryaginDiff 𝕌 (matMulVecEuc K '' 𝒵)) ∧
        nominalRollout A B plan.1 plan.2 (Fin.last N) ∈
          terminalSet A B K (boxSet x₁ x₂) 𝕌 𝒵) := rfl

/-- **Equivalence of $\mathscr{P}(x_t)$ and $\mathscr{P}_{MoDR}(x_t)$ via Theorem 1**: for every
risk tolerance $\varepsilon \in (0, 1)$ and state-dependent MoGP parameters, a plan is feasible for
$\mathscr{P}(x_t)$ if and only if it is feasible for $\mathscr{P}_{MoDR}(x_t)$. -/
theorem isMPCFeasible_iff_isMoDRMPCFeasible {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (𝕌 : Set (EuclideanSpace ℝ (Fin m)))
    (w₁ w₂ : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {M : EuclideanSpace ℝ (Fin n) → Fin n → ℕ}
    {γ μ sigma : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n), Fin (M x τ) → ℝ}
    (hγ : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)), 0 ≤ γ x τ j)
    (hγ_sum : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n), ∑ j : Fin (M x τ), γ x τ j = 1)
    (hμ : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)),
      μ x τ j ∈ coordInterval w₁ w₂ τ)
    (hsigma : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)), 0 ≤ sigma x τ j)
    (hN : 1 ≤ N) (x_t : EuclideanSpace ℝ (Fin n)) (plan : MPCPlan n m N) :
    IsMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x_t plan ↔
      IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x_t plan := by
  dsimp [IsMPCFeasible, IsMoDRMPCFeasible]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact forall_satisfiesDRCVaRConstraint_iff_mem_boxSet hε
    (hγ x_t) (hγ_sum x_t) (hμ x_t) (hsigma x_t)

/-- Compactness of the feasible set of $\mathscr{P}_{MoDR}(x_t)$ when $A + BK$ is Schur stable,
$\mathbb{W}$ is nonempty, and $\mathbb{U}$ is compact. -/
theorem isCompact_isMoDRMPCFeasibleSet {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) {𝕌 : Set (EuclideanSpace ℝ (Fin m))}
    {w₁ w₂ : EuclideanSpace ℝ (Fin n)} (hAK : (A + B * K).IsSchurStable)
    (hw_ne : (boxSet w₁ w₂).Nonempty) (hU : IsCompact 𝕌) (ε : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Fin n → ℕ)
    (γ μ sigma : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n), Fin (M x τ) → ℝ)
    (hN : 1 ≤ N) (x_t : EuclideanSpace ℝ (Fin n)) :
    IsCompact {plan : MPCPlan n m N |
      IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x_t plan} := by
  let 𝒵 := mRPISet A B K (boxSet w₁ w₂)
  have hZ_comp : IsCompact 𝒵 := isCompact_mRPISet hAK (isCompact_boxSet w₁ w₂)
  have hZ_ne : 𝒵.Nonempty := nonempty_mRPISet A B K hw_ne
  let U_tight : Set (EuclideanSpace ℝ (Fin m)) := pontryaginDiff 𝕌 (matMulVecEuc K '' 𝒵)
  have hU_tight : IsCompact U_tight :=
    isCompact_pontryaginDiff (hZ_ne.image (matMulVecEuc K)) hU
  have hAmb : IsCompact
      (((fun s₀ ↦ x_t - s₀) ⁻¹' 𝒵) ×ˢ (Set.pi Set.univ fun _ : Fin N ↦ U_tight)) :=
    ((Homeomorph.subLeft x_t).isCompact_preimage.mpr hZ_comp).prod
      (isCompact_univ_pi fun _ ↦ hU_tight)
  have hsub : {plan : MPCPlan n m N |
      IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x_t plan} ⊆
      ((fun s₀ ↦ x_t - s₀) ⁻¹' 𝒵) ×ˢ (Set.pi Set.univ fun _ : Fin N ↦ U_tight) := by
    rintro ⟨s₀, v⟩ hfeas
    exact ⟨hfeas.1, fun k _ ↦ hfeas.2.2.2.1 k⟩
  have hclosed : IsClosed {plan : MPCPlan n m N |
      IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x_t plan} := by
    let socpLowerMargin : Fin n → ℝ := fun τ ↦
      socpTighteningMargin (w₁.ofLp τ) (w₂.ofLp τ) ε 0 (γ x_t τ) (μ x_t τ) (sigma x_t τ)
    let socpUpperMargin : Fin n → ℝ := fun τ ↦
      socpTighteningMargin (w₁.ofLp τ) (w₂.ofLp τ) ε 1 (γ x_t τ) (μ x_t τ) (sigma x_t τ)
    have heq : {plan : MPCPlan n m N |
          IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x_t plan} =
        ((fun p : MPCPlan n m N ↦ x_t - p.1) ⁻¹' 𝒵) ∩
        ((oneStepMeanState A B K hN x_t) ⁻¹'
          boxSet (x₁ + WithLp.toLp 2 socpLowerMargin) (x₂ - WithLp.toLp 2 socpUpperMargin)) ∩
        (⋂ k : Fin (N + 1), ⋂ (_ : 2 ≤ k.1), ⋂ (_ : k.1 < N),
          ((fun p : MPCPlan n m N ↦ nominalRollout A B p.1 p.2 k) ⁻¹'
            pontryaginDiff (boxSet x₁ x₂) 𝒵)) ∩
        (⋂ k : Fin N, ((fun p : MPCPlan n m N ↦ p.2 k) ⁻¹' U_tight)) ∩
        ((fun p : MPCPlan n m N ↦ nominalRollout A B p.1 p.2 (Fin.last N)) ⁻¹'
          terminalSet A B K (boxSet x₁ x₂) 𝕌 𝒵) := by
      ext ⟨s₀, v⟩
      simp [IsMoDRMPCFeasible, 𝒵, U_tight, socpLowerMargin, socpUpperMargin, and_assoc]
    rw [heq]
    refine ((((hZ_comp.isClosed.preimage (continuous_const.sub continuous_fst)).inter
      ((isClosed_boxSet _ _).preimage (continuous_oneStepMeanState A B K hN x_t))).inter ?_).inter
      ?_).inter ?_
    · exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        (isClosed_pontryaginDiff (isClosed_boxSet x₁ x₂)).preimage (continuous_nominalRollout A B k)
    · exact isClosed_iInter fun k ↦ hU_tight.isClosed.preimage
        ((continuous_apply k).comp continuous_snd)
    · exact (isClosed_terminalSet A B K 𝒵 (isClosed_boxSet x₁ x₂) hU.isClosed).preimage
        (continuous_nominalRollout A B (Fin.last N))
  exact hAmb.of_isClosed_subset hclosed hsub

/-- **Weierstrass existence of an optimal solution $\Lambda_t^* = (s_{0|t}^*, \mathbf{v}_t^*)$**:
whenever $\mathscr{P}_{MoDR}(x_t)$ is feasible, $A + BK$ is Schur stable, $\mathbb{W}$ is
nonempty, and $\mathbb{U}$ is compact, there exists a feasible plan minimizing `mpcCost`. -/
theorem exists_optimal_modrMPC {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    {𝕌 : Set (EuclideanSpace ℝ (Fin m))} {w₁ w₂ : EuclideanSpace ℝ (Fin n)}
    (hAK : (A + B * K).IsSchurStable) (hw_ne : (boxSet w₁ w₂).Nonempty)
    (hU : IsCompact 𝕌) (ε : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Fin n → ℕ)
    (γ μ sigma : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n), Fin (M x τ) → ℝ)
    (hN : 1 ≤ N) (x_t : EuclideanSpace ℝ (Fin n))
    (hfeas_ne : ∃ plan : MPCPlan n m N,
      IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x_t plan) :
    ∃ planStar : MPCPlan n m N,
      IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x_t planStar ∧
        ∀ plan : MPCPlan n m N,
          IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x_t plan →
          mpcCost A B Q R P planStar.1 planStar.2 ≤ mpcCost A B Q R P plan.1 plan.2 := by
  let S : Set (MPCPlan n m N) :=
    {plan | IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x_t plan}
  have hS_comp : IsCompact S :=
    isCompact_isMoDRMPCFeasibleSet A B K x₁ x₂ hAK hw_ne hU ε M γ μ sigma hN x_t
  obtain ⟨planStar, hmem, hmin⟩ :=
    hS_comp.exists_isMinOn hfeas_ne (continuous_mpcCost A B Q R P).continuousOn
  exact ⟨planStar, hmem, fun plan hplan ↦ hmin hplan⟩

end MPCFormulation

/-! ### 2. Theorem 2: Recursive Feasibility -/

section RecursiveFeasibility

/-- Shifted candidate MPC plan $\Lambda_{t+1} = [s_{1|t}^*, v_{1|t}^*, \dots, K s_{N|t}^*]$
used in the proofs of Theorems 2 and 3 (`main.tex` line 455). -/
def shiftedMPCPlan {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (hN : 1 ≤ N) (plan : MPCPlan n m N) : MPCPlan n m N :=
  ⟨nominalRollout A B plan.1 plan.2 ⟨1, Nat.lt_succ_of_le hN⟩,
    fun k ↦ if hk : k.1 + 1 < N then plan.2 ⟨k.1 + 1, hk⟩
      else matMulVecEuc K (nominalRollout A B plan.1 plan.2 (Fin.last N))⟩

/-- Definitional unfolding of `shiftedMPCPlan`. -/
theorem shiftedMPCPlan_def {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (hN : 1 ≤ N)
    (plan : MPCPlan n m N) :
    shiftedMPCPlan A B K hN plan =
      ⟨nominalRollout A B plan.1 plan.2 ⟨1, Nat.lt_succ_of_le hN⟩,
        fun k ↦ if hk : k.1 + 1 < N then plan.2 ⟨k.1 + 1, hk⟩
          else matMulVecEuc K (nominalRollout A B plan.1 plan.2 (Fin.last N))⟩ := rfl

theorem shiftedMPCPlan_v_of_lt {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (hN : 1 ≤ N)
    (plan : MPCPlan n m N) (k : Fin N) (hk : k.1 + 1 < N) :
    (shiftedMPCPlan A B K hN plan).2 k = plan.2 ⟨k.1 + 1, hk⟩ :=
  dite_eq_left hk

theorem shiftedMPCPlan_v_of_not_lt {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (hN : 1 ≤ N)
    (plan : MPCPlan n m N) (k : Fin N) (hk : ¬ (k.1 + 1 < N)) :
    (shiftedMPCPlan A B K hN plan).2 k =
      matMulVecEuc K (nominalRollout A B plan.1 plan.2 (Fin.last N)) :=
  dite_eq_right hk

private lemma nominalRollout_shiftedMPCPlan_nat {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (hN : 1 ≤ N)
    (plan : MPCPlan n m N) (k : ℕ) (hk : k < N) :
    nominalRollout A B (shiftedMPCPlan A B K hN plan).1 (shiftedMPCPlan A B K hN plan).2
        ⟨k, Nat.lt_succ_of_lt hk⟩ =
      nominalRollout A B plan.1 plan.2 ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_lt hk
    let j : Fin N := ⟨k, hkN⟩
    have hj_succ : (⟨k + 1, Nat.lt_succ_of_lt hk⟩ : Fin (N + 1)) = j.succ := rfl
    let j1 : Fin N := ⟨k + 1, hk⟩
    have hj1_succ : (⟨k + 1 + 1, Nat.succ_lt_succ hk⟩ : Fin (N + 1)) = j1.succ := rfl
    rw [hj_succ, nominalRollout_succ, hj1_succ, nominalRollout_succ]
    change nominalStep A B
      (nominalRollout A B (shiftedMPCPlan A B K hN plan).1 (shiftedMPCPlan A B K hN plan).2
        ⟨k, Nat.lt_succ_of_lt hkN⟩) ((shiftedMPCPlan A B K hN plan).2 j) =
      nominalStep A B (nominalRollout A B plan.1 plan.2 ⟨k + 1, Nat.succ_lt_succ hkN⟩)
        (plan.2 j1)
    rw [ih hkN, shiftedMPCPlan_v_of_lt A B K hN plan j hk]

theorem nominalRollout_shiftedMPCPlan_of_lt {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (hN : 1 ≤ N)
    (plan : MPCPlan n m N) (k : Fin (N + 1)) (hk : k.1 < N) :
    nominalRollout A B (shiftedMPCPlan A B K hN plan).1 (shiftedMPCPlan A B K hN plan).2 k =
      nominalRollout A B plan.1 plan.2 ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ :=
  nominalRollout_shiftedMPCPlan_nat A B K hN plan k.1 hk

theorem nominalRollout_shiftedMPCPlan_last {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (hN : 1 ≤ N)
    (plan : MPCPlan n m N) :
    nominalRollout A B (shiftedMPCPlan A B K hN plan).1 (shiftedMPCPlan A B K hN plan).2
        (Fin.last N) =
      matMulVecEuc (A + B * K) (nominalRollout A B plan.1 plan.2 (Fin.last N)) := by
  let jLast : Fin N := ⟨N - 1, by omega⟩
  have hlast_eq : (Fin.last N : Fin (N + 1)) = jLast.succ := by
    ext; simp [jLast]; omega
  conv_lhs => rw [hlast_eq, nominalRollout_succ]
  have hcast_lt : jLast.castSucc.1 < N := by simp [jLast]; omega
  rw [nominalRollout_shiftedMPCPlan_of_lt A B K hN plan jLast.castSucc hcast_lt]
  have hcast_eq : (⟨jLast.castSucc.1 + 1, Nat.succ_lt_succ hcast_lt⟩ : Fin (N + 1)) =
      Fin.last N := by
    ext; simp [jLast]; omega
  have hnot : ¬ (jLast.1 + 1 < N) := by simp [jLast]; omega
  rw [hcast_eq, shiftedMPCPlan_v_of_not_lt A B K hN plan jLast hnot, nominalStep_matMulVecEuc_eq]

/-- **Theorem 2 (`\label{recursive_feasibilty}`, Recursive Feasibility)**:
If problem $\mathscr{P}_{MoDR}(x_t)$ is feasible at state $x_t$, then under the tube control law
$u_t = K(x_t - s_{0|t}) + v_{0|t}$ and any disturbance realization $w_t \in \mathbb{W}$, the
shifted candidate plan $\Lambda_{t+1} = [s_{1|t}, v_{1|t}, \dots, K s_{N|t}]$ is feasible for
$\mathscr{P}_{MoDR}(x_{t+1})$ (and hence for $\mathscr{P}(x_{t+1})$) with respect to the
updated state-dependent MoGP ambiguity set at $x_{t+1} = A x_t + B u_t + w_t$. -/
theorem recursive_feasibility {n m N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {𝕌 : Set (EuclideanSpace ℝ (Fin m))}
    {w₁ w₂ : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hw_ne : (boxSet w₁ w₂).Nonempty)
    (hAK : (A + B * K).IsSchurStable)
    {M : EuclideanSpace ℝ (Fin n) → Fin n → ℕ}
    {γ μ sigma : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n), Fin (M x τ) → ℝ}
    (hγ : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)), 0 ≤ γ x τ j)
    (hγ_sum : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n), ∑ j : Fin (M x τ), γ x τ j = 1)
    (hμ : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)),
      μ x τ j ∈ coordInterval w₁ w₂ τ)
    (hsigma : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)), 0 ≤ sigma x τ j)
    (hN : 1 ≤ N) {x_t w_t : EuclideanSpace ℝ (Fin n)} (hw_t : w_t ∈ boxSet w₁ w₂)
    {plan : MPCPlan n m N}
    (hfeas : IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x_t plan) :
    let u_t := tubeControl K x_t plan.1 (plan.2 ⟨0, hN⟩)
    let x_next := actualStep A B x_t u_t w_t
    IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x_next
      (shiftedMPCPlan A B K hN plan) := by
  intro u_t x_next
  set 𝒵 := mRPISet A B K (boxSet w₁ w₂)
  have hW_comp : IsCompact (boxSet w₁ w₂) := isCompact_boxSet w₁ w₂
  rcases hfeas with ⟨he_t, _, hs_mid, hv_mid, hs_term⟩
  have hs₁_eq : nominalRollout A B plan.1 plan.2 ⟨1, Nat.lt_succ_of_le hN⟩ =
      nominalStep A B plan.1 (plan.2 ⟨0, hN⟩) := by
    have hidx : (⟨1, Nat.lt_succ_of_le hN⟩ : Fin (N + 1)) = (⟨0, hN⟩ : Fin N).succ := rfl
    rw [hidx, nominalRollout_succ]
    rfl
  have he_next : x_next - (shiftedMPCPlan A B K hN plan).1 ∈ 𝒵 := by
    have hdiff : x_next - (shiftedMPCPlan A B K hN plan).1 =
        errorStep A B K (x_t - plan.1) w_t := by
      dsimp [x_next, u_t, shiftedMPCPlan]
      rw [hs₁_eq]
      exact actualStep_tubeControl_sub_nominalStep A B K x_t plan.1 w_t (plan.2 ⟨0, hN⟩)
    rw [hdiff]
    exact errorStep_mem_mRPISet hAK hW_comp he_t hw_t
  have hs₁_next_tight :
      nominalRollout A B (shiftedMPCPlan A B K hN plan).1 (shiftedMPCPlan A B K hN plan).2
        ⟨1, Nat.lt_succ_of_le hN⟩ ∈ pontryaginDiff (boxSet x₁ x₂) 𝒵 := by
    by_cases hN2 : 2 ≤ N
    · have h1_lt : (⟨1, Nat.lt_succ_of_le hN⟩ : Fin (N + 1)).1 < N := hN2
      rw [nominalRollout_shiftedMPCPlan_of_lt A B K hN plan ⟨1, Nat.lt_succ_of_le hN⟩ h1_lt]
      by_cases hN3 : 2 < N
      · exact hs_mid ⟨2, Nat.succ_lt_succ hN2⟩ le_rfl hN3
      · have hNeq2 : N = 2 := by omega
        have hlast : (⟨1 + 1, Nat.succ_lt_succ h1_lt⟩ : Fin (N + 1)) = Fin.last N := by
          ext; dsimp; omega
        rw [hlast]
        exact terminalSet_subset_pontryaginDiff A B K (boxSet x₁ x₂) 𝕌 𝒵 hs_term
    · have hNeq1 : N = 1 := by omega
      have hlast : (⟨1, Nat.lt_succ_of_le hN⟩ : Fin (N + 1)) = Fin.last N := by
        ext; dsimp; omega
      rw [hlast, nominalRollout_shiftedMPCPlan_last]
      exact terminalSet_subset_pontryaginDiff A B K (boxSet x₁ x₂) 𝕌 𝒵
        (matMulVecEuc_add_mul_mem_terminalSet hs_term)
  refine ⟨he_next, ?_, ?_, ?_, ?_⟩
  · refine mem_socpTightenedBox_of_forall_add_mem_boxSet hw_ne hε
      (hγ x_next) (hγ_sum x_next) (hμ x_next) (hsigma x_next) ?_
    intro w' hw'
    have herr_mem : matMulVecEuc (A + B * K)
        (x_next - (shiftedMPCPlan A B K hN plan).1) + w' ∈ 𝒵 := by
      rw [← errorStep_def]
      exact errorStep_mem_mRPISet hAK hW_comp he_next hw'
    have hassoc :
        oneStepMeanState A B K hN x_next (shiftedMPCPlan A B K hN plan) + w' =
          nominalRollout A B (shiftedMPCPlan A B K hN plan).1
            (shiftedMPCPlan A B K hN plan).2 ⟨1, Nat.lt_succ_of_le hN⟩ +
            (matMulVecEuc (A + B * K) (x_next - (shiftedMPCPlan A B K hN plan).1) + w') := by
      dsimp [oneStepMeanState]; abel
    rw [hassoc]
    exact add_mem_of_mem_pontryaginDiff hs₁_next_tight herr_mem
  · intro k hk2 hkN
    rw [nominalRollout_shiftedMPCPlan_of_lt A B K hN plan k hkN]
    by_cases hk1N : k.1 + 1 < N
    · have hk2' : 2 ≤ (⟨k.1 + 1, Nat.succ_lt_succ hkN⟩ : Fin (N + 1)).1 := by dsimp; omega
      exact hs_mid ⟨k.1 + 1, Nat.succ_lt_succ hkN⟩ hk2' hk1N
    · have hlast : (⟨k.1 + 1, Nat.succ_lt_succ hkN⟩ : Fin (N + 1)) = Fin.last N := by
        ext; dsimp; omega
      rw [hlast]
      exact terminalSet_subset_pontryaginDiff A B K (boxSet x₁ x₂) 𝕌 𝒵 hs_term
  · intro k
    by_cases hk : k.1 + 1 < N
    · rw [shiftedMPCPlan_v_of_lt A B K hN plan k hk]; exact hv_mid ⟨k.1 + 1, hk⟩
    · rw [shiftedMPCPlan_v_of_not_lt A B K hN plan k hk]
      exact matMulVecEuc_mem_pontryaginDiff_of_mem_terminalSet hs_term
  · rw [nominalRollout_shiftedMPCPlan_last]
    exact matMulVecEuc_add_mul_mem_terminalSet hs_term

/-- Closed-loop state trajectory generated by a receding-horizon MPC policy `policy` and an
unknown disturbance realization sequence `w : ℕ → EuclideanSpace ℝ (Fin n)`. -/
def closedLoopTraj {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (hN : 1 ≤ N)
    (policy : EuclideanSpace ℝ (Fin n) → MPCPlan n m N)
    (x₀ : EuclideanSpace ℝ (Fin n)) (w : ℕ → EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | t + 1 =>
    let x_t := closedLoopTraj A B K hN policy x₀ w t
    let plan_t := policy x_t
    actualStep A B x_t (tubeControl K x_t plan_t.1 (plan_t.2 ⟨0, hN⟩)) (w t)

/-- Definitional unfolding of `closedLoopTraj` at `0`. -/
theorem closedLoopTraj_def_zero {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (hN : 1 ≤ N)
    (policy : EuclideanSpace ℝ (Fin n) → MPCPlan n m N)
    (x₀ : EuclideanSpace ℝ (Fin n)) (w : ℕ → EuclideanSpace ℝ (Fin n)) :
    closedLoopTraj A B K hN policy x₀ w 0 = x₀ := rfl

@[simp]
theorem closedLoopTraj_zero {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (hN : 1 ≤ N)
    (policy : EuclideanSpace ℝ (Fin n) → MPCPlan n m N)
    (x₀ : EuclideanSpace ℝ (Fin n)) (w : ℕ → EuclideanSpace ℝ (Fin n)) :
    closedLoopTraj A B K hN policy x₀ w 0 = x₀ := rfl

@[simp]
theorem closedLoopTraj_succ {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (hN : 1 ≤ N)
    (policy : EuclideanSpace ℝ (Fin n) → MPCPlan n m N)
    (x₀ : EuclideanSpace ℝ (Fin n)) (w : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    closedLoopTraj A B K hN policy x₀ w (t + 1) =
      let x_t := closedLoopTraj A B K hN policy x₀ w t
      let plan_t := policy x_t
      actualStep A B x_t (tubeControl K x_t plan_t.1 (plan_t.2 ⟨0, hN⟩)) (w t) := rfl

/-- Multi-step closed-loop recursive feasibility and hard input constraint satisfaction along any
feasible receding-horizon MPC policy and bounded disturbance sequence `w t ∈ boxSet w₁ w₂`. -/
theorem recursive_feasibility_closedLoop {n m N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {𝕌 : Set (EuclideanSpace ℝ (Fin m))}
    {w₁ w₂ : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hw_ne : (boxSet w₁ w₂).Nonempty)
    (hAK : (A + B * K).IsSchurStable)
    {M : EuclideanSpace ℝ (Fin n) → Fin n → ℕ}
    {γ μ sigma : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n), Fin (M x τ) → ℝ}
    (hγ : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)), 0 ≤ γ x τ j)
    (hγ_sum : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n), ∑ j : Fin (M x τ), γ x τ j = 1)
    (hμ : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)),
      μ x τ j ∈ coordInterval w₁ w₂ τ)
    (hsigma : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)), 0 ≤ sigma x τ j)
    (hN : 1 ≤ N) (policy : EuclideanSpace ℝ (Fin n) → MPCPlan n m N)
    (hpolicy : ∀ x : EuclideanSpace ℝ (Fin n),
      (∃ plan, IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x plan) →
      IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x (policy x))
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : ∃ plan, IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x₀ plan)
    {w : ℕ → EuclideanSpace ℝ (Fin n)} (hw : ∀ t : ℕ, w t ∈ boxSet w₁ w₂) :
    ∀ t : ℕ,
      IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN
        (closedLoopTraj A B K hN policy x₀ w t)
        (policy (closedLoopTraj A B K hN policy x₀ w t)) ∧
      tubeControl K (closedLoopTraj A B K hN policy x₀ w t)
        (policy (closedLoopTraj A B K hN policy x₀ w t)).1
        ((policy (closedLoopTraj A B K hN policy x₀ w t)).2 ⟨0, hN⟩) ∈ 𝕌 := by
  have hfeas_all : ∀ t : ℕ,
      IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN
        (closedLoopTraj A B K hN policy x₀ w t)
        (policy (closedLoopTraj A B K hN policy x₀ w t)) := by
    intro t
    induction t with
    | zero => exact hpolicy x₀ hx₀
    | succ t ih =>
      exact hpolicy _ ⟨shiftedMPCPlan A B K hN (policy (closedLoopTraj A B K hN policy x₀ w t)),
        recursive_feasibility hε hw_ne hAK hγ hγ_sum hμ hsigma hN (hw t) ih⟩
  intro t
  refine ⟨hfeas_all t, ?_⟩
  rcases hfeas_all t with ⟨he, _, _, hv, _⟩
  rw [tubeControl_def, add_comm]
  exact add_mem_of_mem_pontryaginDiff (hv ⟨0, hN⟩) ⟨_, he, rfl⟩

end RecursiveFeasibility

/-! ### 3. Theorem 3: DARE Lyapunov Descent and Closed-Loop Stability -/

section ClosedLoopStability

/-- Existence and uniqueness of a strictly positive definite stabilizing DARE solution $P \succ 0$
for any stabilizable pair $(A, B)$ and positive definite weight matrices $Q \succ 0, R \succ 0$. -/
theorem existsUnique_posDef_isStabilizingDARE_of_posDef {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hstab : Matrix.IsStabilizable A B) :
    ∃! P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ Matrix.IsStabilizingDARE A B Q R P := by
  obtain ⟨μ, _, hμ_pos, _, hQμ⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ Q) continuous_const fun _ ↦ hQ
  have hQ_sub : (Q - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr
        (hQ.isHermitian.isSymm.sub (Matrix.isSymm_one.smul μ))) fun x ↦ ?_
    have hnorm_sq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 = x ⬝ᵥ x := by
      simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
    have hlo : μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) := by
      simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hQμ () (WithLp.toLp 2 x)).1
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg]
      using hlo
  let C : Matrix (Fin n) (Fin n) ℝ := √μ • 1
  have hsqrt_ne : √μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
  have hCTC : Cᵀ * C = μ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp only [C, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    have hterm : ∀ k : Fin n,
        (√μ * if k = i then (1 : ℝ) else 0) * (√μ * if k = j then (1 : ℝ) else 0) =
          if k = i then (μ * if i = j then (1 : ℝ) else 0) else 0 := fun k ↦ by
      split_ifs with h1 h2 h2 <;> simp_all [Real.mul_self_sqrt hμ_pos.le]
    simp_rw [hterm]
    simp
  set Pstar := Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0)
  obtain ⟨hPstar_psd, hdare⟩ := Matrix.riccatiStep_loewnerLim_riccatiIter hQ.posSemidef hR hstab
  set Kstar := Matrix.lqrGain A B R Pstar
  set Astar := A - B * Kstar
  have hobsC : Matrix.IsObservable Astar C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := hx 0
    rw [pow_zero, Matrix.mul_one] at h0
    dsimp [C] at h0
    rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h0
    exact (smul_eq_zero.mp h0).resolve_left hsqrt_ne
  have hstein := Matrix.steinLinearMap_of_dare hQ.posSemidef hR hPstar_psd hdare
  have hsteinC : (Matrix.steinLinearMap Astar Pstar - Cᵀ * C).PosSemidef := by
    have hdiff : Matrix.steinLinearMap Astar Pstar - Cᵀ * C =
        (Q - μ • 1) + Kstarᵀ * R * Kstar := by
      rw [hstein, hCTC]; abel
    rw [hdiff]
    refine hQ_sub.add ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hR.posSemidef.conjTranspose_mul_mul_same Kstar
  have hAstar_stab : Astar.IsSchurStable :=
    Matrix.isSchurStable_of_posSemidef_steinLinearMap_sub_of_isDetectable
      hPstar_psd hsteinC hobsC.isDetectable
  have hPstar_pos : Pstar.PosDef :=
    Matrix.posDef_of_isSchurStable_of_posSemidef_steinLinearMap_sub_of_isObservable
      hAstar_stab hPstar_psd hsteinC hobsC
  have hPstar_dare : Matrix.IsStabilizingDARE A B Q R Pstar := ⟨hPstar_psd, hdare, hAstar_stab⟩
  exact ⟨Pstar, ⟨hPstar_pos, hPstar_dare⟩, fun P ⟨_, hPdare⟩ ↦
    Matrix.eq_of_isStabilizingDARE hQ.posSemidef hR hPdare hPstar_dare⟩

/-- **DARE Lyapunov identity (`main.tex` line 482)**: when $P$ is a stabilizing DARE solution
for $(A, B, Q, R)$ and $K = -\mathrm{lqrGain}\ A\ B\ R\ P$, the closed-loop matrix $A + BK$ is
Schur stable and $\|s\|_Q^2 + \|K s\|_R^2 + \|(A + BK)s\|_P^2 = \|s\|_P^2$ for all
$s \in \mathbb{R}^n$. -/
theorem lyapunov_decrease_of_isStabilizingDARE {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hR : R.PosDef) (hP : Matrix.IsStabilizingDARE A B Q R P)
    (hK : K = -Matrix.lqrGain A B R P) :
    (A + B * K).IsSchurStable ∧
      ∀ s : EuclideanSpace ℝ (Fin n),
        quadForm Q s + quadForm R (matMulVecEuc K s) + quadForm P (matMulVecEuc (A + B * K) s) =
          quadForm P s := by
  have hAK_eq : A + B * K = A - B * Matrix.lqrGain A B R P := by
    rw [hK, Matrix.mul_neg, sub_eq_add_neg]
  refine ⟨hAK_eq ▸ hP.2.2, fun s ↦ ?_⟩
  have hcomp := Matrix.lqr_step_completion_of_squares A B Q hR hP.1 s.ofLp
    (-(Matrix.lqrGain A B R P *ᵥ s.ofLp))
  rw [hP.2.1, neg_add_cancel, Matrix.mulVec_zero, dotProduct_zero, add_zero] at hcomp
  have hu_eq : K *ᵥ s.ofLp = -(Matrix.lqrGain A B R P *ᵥ s.ofLp) := by
    rw [hK, Matrix.neg_mulVec]
  have hs_next_eq : (A + B * K) *ᵥ s.ofLp =
      A *ᵥ s.ofLp + B *ᵥ (-(Matrix.lqrGain A B R P *ᵥ s.ofLp)) := by
    rw [hAK_eq, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_neg, sub_eq_add_neg]
  dsimp [quadForm]
  rw [hu_eq, hs_next_eq]
  exact hcomp

/-- Exact shifted-plan cost identity relating `mpcCost` of `shiftedMPCPlan` to `mpcCost` of
`plan` and the terminal Riccati increment (`main.tex` lines 475–490). -/
theorem mpcCost_shiftedMPCPlan {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hN : 1 ≤ N) (plan : MPCPlan n m N) :
    let plan' := shiftedMPCPlan A B K hN plan
    let s_N := nominalRollout A B plan.1 plan.2 (Fin.last N)
    mpcCost A B Q R P plan'.1 plan'.2 +
        (quadForm Q plan.1 + quadForm R (plan.2 ⟨0, hN⟩)) =
      mpcCost A B Q R P plan.1 plan.2 +
        (quadForm Q s_N + quadForm R (matMulVecEuc K s_N) +
          quadForm P (matMulVecEuc (A + B * K) s_N) - quadForm P s_N) := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
  intro plan' s_N
  have hsum_orig :
      (∑ k : Fin (M + 1),
          (quadForm Q (nominalRollout A B plan.1 plan.2 k.castSucc) + quadForm R (plan.2 k))) =
        (quadForm Q plan.1 + quadForm R (plan.2 ⟨0, hN⟩)) +
          ∑ j : Fin M,
            (quadForm Q (nominalRollout A B plan.1 plan.2 j.succ.castSucc) +
              quadForm R (plan.2 j.succ)) := by
    rw [Fin.sum_univ_succ]; rfl
  have hsum_shift :
      (∑ k : Fin (M + 1),
          (quadForm Q (nominalRollout A B plan'.1 plan'.2 k.castSucc) + quadForm R (plan'.2 k))) =
        (∑ j : Fin M,
          (quadForm Q (nominalRollout A B plan'.1 plan'.2 j.castSucc.castSucc) +
            quadForm R (plan'.2 j.castSucc))) +
          (quadForm Q (nominalRollout A B plan'.1 plan'.2 (Fin.last M).castSucc) +
            quadForm R (plan'.2 (Fin.last M))) := by
    rw [Fin.sum_univ_castSucc]
  have hmid :
      (∑ j : Fin M,
          (quadForm Q (nominalRollout A B plan'.1 plan'.2 j.castSucc.castSucc) +
            quadForm R (plan'.2 j.castSucc))) =
        ∑ j : Fin M,
          (quadForm Q (nominalRollout A B plan.1 plan.2 j.succ.castSucc) +
            quadForm R (plan.2 j.succ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_lt : j.castSucc.castSucc.1 < M + 1 := by simp
    have hs_eq : nominalRollout A B plan'.1 plan'.2 j.castSucc.castSucc =
        nominalRollout A B plan.1 plan.2 j.succ.castSucc := by
      rw [nominalRollout_shiftedMPCPlan_of_lt A B K hN plan j.castSucc.castSucc hj_lt]; rfl
    have hk1 : j.castSucc.1 + 1 < M + 1 := by simp
    have hv_eq : plan'.2 j.castSucc = plan.2 j.succ :=
      shiftedMPCPlan_v_of_lt A B K hN plan j.castSucc hk1
    rw [hs_eq, hv_eq]
  have hlast_s : nominalRollout A B plan'.1 plan'.2 (Fin.last M).castSucc = s_N := by
    have hlt : (Fin.last M).castSucc.1 < M + 1 := by simp
    rw [nominalRollout_shiftedMPCPlan_of_lt A B K hN plan (Fin.last M).castSucc hlt]; rfl
  have hlast_v : plan'.2 (Fin.last M) = matMulVecEuc K s_N := by
    have hnot : ¬ ((Fin.last M).1 + 1 < M + 1) := by simp
    exact shiftedMPCPlan_v_of_not_lt A B K hN plan (Fin.last M) hnot
  have hterm_s : nominalRollout A B plan'.1 plan'.2 (Fin.last (M + 1)) =
      matMulVecEuc (A + B * K) s_N :=
    nominalRollout_shiftedMPCPlan_last A B K hN plan
  dsimp [mpcCost]
  rw [hsum_shift, hmid, hlast_s, hlast_v, hterm_s, hsum_orig]
  change (∑ j : Fin M, (quadForm Q (nominalRollout A B plan.1 plan.2 j.succ.castSucc) +
      quadForm R (plan.2 j.succ))) + (quadForm Q s_N + quadForm R (matMulVecEuc K s_N)) +
      quadForm P (matMulVecEuc (A + B * K) s_N) +
      (quadForm Q plan.1 + quadForm R (plan.2 ⟨0, hN⟩)) =
    (quadForm Q plan.1 + quadForm R (plan.2 ⟨0, hN⟩) +
      ∑ j : Fin M, (quadForm Q (nominalRollout A B plan.1 plan.2 j.succ.castSucc) +
        quadForm R (plan.2 j.succ))) + quadForm P s_N +
      (quadForm Q s_N + quadForm R (matMulVecEuc K s_N) +
        quadForm P (matMulVecEuc (A + B * K) s_N) - quadForm P s_N)
  ring

/-- **One-step optimal cost descent
($J_{t+1}^* + \|s_{0|t}^*\|_Q^2 + \|v_{0|t}^*\|_R^2 \le J_t^*$)**:
sharp monotone Lyapunov descent inequality for the optimal value function of
$\mathscr{P}_{MoDR}(x_t)$ (correcting the sign/direction slip in `main.tex` line 493). -/
theorem optimal_mpcCost_succ_le {n m N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    {𝕌 : Set (EuclideanSpace ℝ (Fin m))} {w₁ w₂ : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hw_ne : (boxSet w₁ w₂).Nonempty)
    (hR : R.PosDef) (hP : Matrix.IsStabilizingDARE A B Q R P)
    (hK : K = -Matrix.lqrGain A B R P)
    {M : EuclideanSpace ℝ (Fin n) → Fin n → ℕ}
    {γ μ sigma : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n), Fin (M x τ) → ℝ}
    (hγ : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)), 0 ≤ γ x τ j)
    (hγ_sum : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n), ∑ j : Fin (M x τ), γ x τ j = 1)
    (hμ : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)),
      μ x τ j ∈ coordInterval w₁ w₂ τ)
    (hsigma : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)), 0 ≤ sigma x τ j)
    (hN : 1 ≤ N) {x_t w_t : EuclideanSpace ℝ (Fin n)} (hw_t : w_t ∈ boxSet w₁ w₂)
    {plan_t plan_next : MPCPlan n m N}
    (hfeas_t : IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x_t plan_t)
    (hopt_next : ∀ plan : MPCPlan n m N,
      IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN
        (actualStep A B x_t (tubeControl K x_t plan_t.1 (plan_t.2 ⟨0, hN⟩)) w_t) plan →
      mpcCost A B Q R P plan_next.1 plan_next.2 ≤ mpcCost A B Q R P plan.1 plan.2) :
    mpcCost A B Q R P plan_next.1 plan_next.2 +
        (quadForm Q plan_t.1 + quadForm R (plan_t.2 ⟨0, hN⟩)) ≤
      mpcCost A B Q R P plan_t.1 plan_t.2 := by
  obtain ⟨hAK, hlyap⟩ := lyapunov_decrease_of_isStabilizingDARE hR hP hK
  have hshift_feas := recursive_feasibility hε hw_ne hAK hγ hγ_sum hμ hsigma hN hw_t hfeas_t
  have hle_shift := hopt_next (shiftedMPCPlan A B K hN plan_t) hshift_feas
  have hcost_shift := mpcCost_shiftedMPCPlan A B K Q R P hN plan_t
  have hterm_eq := hlyap (nominalRollout A B plan_t.1 plan_t.2 (Fin.last N))
  linarith

/-- Telescoping partial-sum bound $\sum_{t=0}^{T-1} (\|s_{0|t}^*\|_Q^2 + \|v_{0|t}^*\|_R^2) \le
J_0^* - J_T^* \le J_0^*$ along any optimal closed-loop trajectory. -/
theorem sum_stageCost_le_optimal_mpcCost_sub {n m N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    {𝕌 : Set (EuclideanSpace ℝ (Fin m))} {w₁ w₂ : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hw_ne : (boxSet w₁ w₂).Nonempty)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : Matrix.IsStabilizingDARE A B Q R P)
    (hK : K = -Matrix.lqrGain A B R P)
    {M : EuclideanSpace ℝ (Fin n) → Fin n → ℕ}
    {γ μ sigma : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n), Fin (M x τ) → ℝ}
    (hγ : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)), 0 ≤ γ x τ j)
    (hγ_sum : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n), ∑ j : Fin (M x τ), γ x τ j = 1)
    (hμ : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)),
      μ x τ j ∈ coordInterval w₁ w₂ τ)
    (hsigma : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)), 0 ≤ sigma x τ j)
    (hN : 1 ≤ N) (policy : EuclideanSpace ℝ (Fin n) → MPCPlan n m N)
    (hpolicy_opt : ∀ x : EuclideanSpace ℝ (Fin n),
      (∃ plan, IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x plan) →
      IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x (policy x) ∧
        ∀ plan, IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x plan →
          mpcCost A B Q R P (policy x).1 (policy x).2 ≤ mpcCost A B Q R P plan.1 plan.2)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : ∃ plan, IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x₀ plan)
    {w : ℕ → EuclideanSpace ℝ (Fin n)} (hw : ∀ t : ℕ, w t ∈ boxSet w₁ w₂)
    (T : ℕ) :
    let x := closedLoopTraj A B K hN policy x₀ w
    let J := fun t : ℕ ↦ mpcCost A B Q R P (policy (x t)).1 (policy (x t)).2
    (∑ t ∈ Finset.range T,
        (quadForm Q (policy (x t)).1 + quadForm R ((policy (x t)).2 ⟨0, hN⟩))) ≤
      J 0 - J T ∧ J 0 - J T ≤ J 0 := by
  intro x J
  obtain ⟨hAK, _⟩ := lyapunov_decrease_of_isStabilizingDARE hR hP hK
  have hfeas_all := recursive_feasibility_closedLoop hε hw_ne hAK hγ hγ_sum hμ hsigma hN policy
    (fun z hz ↦ (hpolicy_opt z hz).1) hx₀ hw
  have hstep : ∀ t : ℕ,
      J (t + 1) + (quadForm Q (policy (x t)).1 + quadForm R ((policy (x t)).2 ⟨0, hN⟩)) ≤ J t := by
    intro t
    have hnext_ex : ∃ plan,
        IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN (x (t + 1)) plan :=
      ⟨_, (hfeas_all (t + 1)).1⟩
    exact optimal_mpcCost_succ_le hε hw_ne hR hP hK hγ hγ_sum hμ hsigma hN (hw t)
      (hfeas_all t).1 (hpolicy_opt (x (t + 1)) hnext_ex).2
  have hsum : (∑ t ∈ Finset.range T,
      (quadForm Q (policy (x t)).1 + quadForm R ((policy (x t)).2 ⟨0, hN⟩))) ≤ J 0 - J T := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ]
      linarith [hstep T]
  have hJT : 0 ≤ J T := mpcCost_nonneg hQ hR.posSemidef hP.1 _ _
  exact ⟨hsum, by linarith⟩

/-- Summability of the closed-loop nominal stage costs $\sum_{t=0}^\infty (\|s_{0|t}^*\|_Q^2 +
\|v_{0|t}^*\|_R^2)$ along any optimal closed-loop trajectory. -/
theorem summable_optimal_stageCost {n m N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    {𝕌 : Set (EuclideanSpace ℝ (Fin m))} {w₁ w₂ : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hw_ne : (boxSet w₁ w₂).Nonempty)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : Matrix.IsStabilizingDARE A B Q R P)
    (hK : K = -Matrix.lqrGain A B R P)
    {M : EuclideanSpace ℝ (Fin n) → Fin n → ℕ}
    {γ μ sigma : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n), Fin (M x τ) → ℝ}
    (hγ : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)), 0 ≤ γ x τ j)
    (hγ_sum : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n), ∑ j : Fin (M x τ), γ x τ j = 1)
    (hμ : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)),
      μ x τ j ∈ coordInterval w₁ w₂ τ)
    (hsigma : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)), 0 ≤ sigma x τ j)
    (hN : 1 ≤ N) (policy : EuclideanSpace ℝ (Fin n) → MPCPlan n m N)
    (hpolicy_opt : ∀ x : EuclideanSpace ℝ (Fin n),
      (∃ plan, IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x plan) →
      IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x (policy x) ∧
        ∀ plan, IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x plan →
          mpcCost A B Q R P (policy x).1 (policy x).2 ≤ mpcCost A B Q R P plan.1 plan.2)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : ∃ plan, IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x₀ plan)
    {w : ℕ → EuclideanSpace ℝ (Fin n)} (hw : ∀ t : ℕ, w t ∈ boxSet w₁ w₂) :
    let x := closedLoopTraj A B K hN policy x₀ w
    Summable (fun t : ℕ ↦
      quadForm Q (policy (x t)).1 + quadForm R ((policy (x t)).2 ⟨0, hN⟩)) := by
  intro x
  refine summable_of_sum_range_le
    (c := mpcCost A B Q R P (policy (x 0)).1 (policy (x 0)).2)
    (fun t ↦ add_nonneg (quadForm_nonneg hQ _) (quadForm_nonneg hR.posSemidef _)) fun T ↦ ?_
  have h := sum_stageCost_le_optimal_mpcCost_sub hε hw_ne hQ hR hP hK hγ hγ_sum hμ hsigma hN
    policy hpolicy_opt hx₀ hw T
  exact h.1.trans h.2

/-- **Theorem 3 (`\label{closed-loop stability}`, Closed-Loop Stability)**:
If the initial problem $\mathscr{P}_{MoDR}(x_0)$ is feasible, $Q \succ 0$, $R \succ 0$, $P$ solves
the stabilizing DARE with $K = -\mathrm{lqrGain}\ A\ B\ R\ P$, and the disturbances satisfy
$w_t \in \mathbb{W}$, then along the closed-loop trajectory generated by an optimal MPC policy:
1. the optimal nominal state and control input converge asymptotically to the origin
   ($\lim_{t \to \infty} s_{0|t}^* = 0$ and $\lim_{t \to \infty} v_{0|t}^* = 0$),
2. the closed-loop tracking error remains inside the compact mRPI set $\mathcal{Z}$ for all
   $t \in \mathbb{N}$ ($x_t - s_{0|t}^* \in \mathcal{Z}$), and
3. the closed-loop system state $x_t$ asymptotically converges to the compact neighborhood
   $\mathcal{Z}$ of the origin ($\lim_{t \to \infty} \mathrm{dist}(x_t, \mathcal{Z}) = 0$). -/
theorem closed_loop_stability {n m N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    {𝕌 : Set (EuclideanSpace ℝ (Fin m))} {w₁ w₂ : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hw_ne : (boxSet w₁ w₂).Nonempty)
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : Matrix.IsStabilizingDARE A B Q R P)
    (hK : K = -Matrix.lqrGain A B R P)
    {M : EuclideanSpace ℝ (Fin n) → Fin n → ℕ}
    {γ μ sigma : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n), Fin (M x τ) → ℝ}
    (hγ : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)), 0 ≤ γ x τ j)
    (hγ_sum : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n), ∑ j : Fin (M x τ), γ x τ j = 1)
    (hμ : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)),
      μ x τ j ∈ coordInterval w₁ w₂ τ)
    (hsigma : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n) (j : Fin (M x τ)), 0 ≤ sigma x τ j)
    (hN : 1 ≤ N) (policy : EuclideanSpace ℝ (Fin n) → MPCPlan n m N)
    (hpolicy_opt : ∀ x : EuclideanSpace ℝ (Fin n),
      (∃ plan, IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x plan) →
      IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x (policy x) ∧
        ∀ plan, IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x plan →
          mpcCost A B Q R P (policy x).1 (policy x).2 ≤ mpcCost A B Q R P plan.1 plan.2)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : ∃ plan, IsMoDRMPCFeasible A B K x₁ x₂ 𝕌 w₁ w₂ ε M γ μ sigma hN x₀ plan)
    {w : ℕ → EuclideanSpace ℝ (Fin n)} (hw : ∀ t : ℕ, w t ∈ boxSet w₁ w₂) :
    let x := closedLoopTraj A B K hN policy x₀ w
    let 𝒵 := mRPISet A B K (boxSet w₁ w₂)
    Tendsto (fun t : ℕ ↦ (policy (x t)).1) atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ ↦ (policy (x t)).2 ⟨0, hN⟩) atTop (𝓝 0) ∧
      (∀ t : ℕ, x t - (policy (x t)).1 ∈ 𝒵) ∧
      Tendsto (fun t : ℕ ↦ Metric.infDist (x t) 𝒵) atTop (𝓝 0) := by
  intro x 𝒵
  obtain ⟨hAK, _⟩ := lyapunov_decrease_of_isStabilizingDARE hR hP hK
  have hfeas_all := recursive_feasibility_closedLoop hε hw_ne hAK hγ hγ_sum hμ hsigma hN policy
    (fun z hz ↦ (hpolicy_opt z hz).1) hx₀ hw
  have hsumm := summable_optimal_stageCost hε hw_ne hQ.posSemidef hR hP hK hγ hγ_sum hμ hsigma
    hN policy hpolicy_opt hx₀ hw
  have htend_stage : Tendsto (fun t : ℕ ↦
      quadForm Q (policy (x t)).1 + quadForm R ((policy (x t)).2 ⟨0, hN⟩)) atTop (𝓝 0) :=
    hsumm.tendsto_atTop_zero
  obtain ⟨cQ, hcQ, hQ_bound⟩ := quadForm_ge_mul_norm_sq hQ
  obtain ⟨cR, hcR, hR_bound⟩ := quadForm_ge_mul_norm_sq hR
  have htend_s₀ : Tendsto (fun t : ℕ ↦ (policy (x t)).1) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun t : ℕ ↦ ‖(policy (x t)).1‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
        (by simpa using htend_stage.const_mul cQ⁻¹)
      have h1 := hQ_bound (policy (x t)).1
      have h2 := quadForm_nonneg hR.posSemidef ((policy (x t)).2 ⟨0, hN⟩)
      have h3 := mul_le_mul_of_nonneg_left (by linarith : cQ * ‖(policy (x t)).1‖ ^ 2 ≤
        quadForm Q (policy (x t)).1 + quadForm R ((policy (x t)).2 ⟨0, hN⟩)) (inv_nonneg.mpr hcQ.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hcQ.ne', one_mul] at h3
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have htend_v₀ : Tendsto (fun t : ℕ ↦ (policy (x t)).2 ⟨0, hN⟩) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun t : ℕ ↦ ‖(policy (x t)).2 ⟨0, hN⟩‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
        (by simpa using htend_stage.const_mul cR⁻¹)
      have h1 := hR_bound ((policy (x t)).2 ⟨0, hN⟩)
      have h2 := quadForm_nonneg hQ.posSemidef (policy (x t)).1
      have h3 := mul_le_mul_of_nonneg_left (by linarith : cR * ‖(policy (x t)).2 ⟨0, hN⟩‖ ^ 2 ≤
        quadForm Q (policy (x t)).1 + quadForm R ((policy (x t)).2 ⟨0, hN⟩)) (inv_nonneg.mpr hcR.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hcR.ne', one_mul] at h3
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have herr_all : ∀ t : ℕ, x t - (policy (x t)).1 ∈ 𝒵 := fun t ↦ (hfeas_all t).1.1
  have htend_dist : Tendsto (fun t : ℕ ↦ Metric.infDist (x t) 𝒵) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun t ↦ ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp htend_s₀)
    have hle := Metric.infDist_le_dist_of_mem (x := x t) (herr_all t)
    have hdist : dist (x t) (x t - (policy (x t)).1) = ‖(policy (x t)).1‖ := by
      rw [dist_eq_norm, sub_sub_cancel]
    rwa [hdist] at hle
  exact ⟨htend_s₀, htend_v₀, herr_all, htend_dist⟩

end ClosedLoopStability

end Papers.arxiv_2502_05448
