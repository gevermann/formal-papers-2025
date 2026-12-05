module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darshan Gadginmath, Fabio Pasqualetti,
   "Dynamics-aware Diffusion Models for Planning and Control", arXiv:2504.00236 (v1),
   https://arxiv.org/abs/2504.00236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00236.ProjectionDenoising
public import PaperLib.Optimization.Control.Riccati.FiniteHorizon

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# 4D Discretized Double Integrator, LQR Tracking, and Waypoint-Obstacle Control

This module formalizes the experimental control testbeds from Section IV of Gadginmath and
Pasqualetti (`arXiv:2504.00236v1`) under standard Lean axioms:

1. **4D discretized double integrator (Subsection IV.A, Equation (16))**: defines the state
   transition matrix $A \in \mathbb{R}^{4 \times 4}$ and input matrix
   $B \in \mathbb{R}^{4 \times 2}$ with sampling interval $\Delta t = 0.1 = 1/10$, proves Kalman
   controllability `Matrix.IsControllable doubleIntegratorA doubleIntegratorB`, and verifies
   that the linear diffusion schedule $\beta_i = i / 1000$ ($L = 1000$) satisfies `(C1)`–`(C3)`.
2. **Finite-horizon target-tracking LQR (Subsection IV.A, Equation (17))**: defines the positive
   definite state and control weights $Q = \mathrm{diag}(10, 10, 1, 1)$ and $R = I_2$, defines
   the target-tracking cost $J_{\mathrm{LQR}}(x, u; x_{\mathrm{target}})$, connects the zero-target
   case on horizon $T = 30$ to `Matrix.lqrFiniteCost`, and verifies global optimality of the
   backward-Riccati feedback law `Matrix.lqrOptimalControl`.
3. **Waypoint tracking and collision avoidance (Subsection IV.B, Equation (18))**: defines the 2D
   planar position projection $\pi_{\mathrm{pos}}(x) = (x_0, x_1)$ and the non-convex waypoint
   tracking and circular obstacle avoidance objective $\mathcal{R}_{\mathrm{wp}}(x, u)$, and
   proves that every terminal trajectory produced by Algorithm 1 obeys the exact noiseless
   double-integrator dynamics.
4. **Joint non-vacuity**: exhibits a non-degenerate instantiation combining the 4D double
   integrator, controllability, variance schedule, positive definite LQR weights, optimal Riccati
   feedback, and Algorithm 1 trajectory admissibility.

## Main declarations

- `Papers.arxiv_2504_00236.doubleIntegratorA`, `Papers.arxiv_2504_00236.doubleIntegratorB`,
  `Papers.arxiv_2504_00236.isControllable_doubleIntegrator`
- `Papers.arxiv_2504_00236.doubleIntegratorSchedule`,
  `Papers.arxiv_2504_00236.isVarianceSchedule_doubleIntegrator`
- `Papers.arxiv_2504_00236.doubleIntegratorQ`, `Papers.arxiv_2504_00236.doubleIntegratorR`,
  `Papers.arxiv_2504_00236.posDef_doubleIntegratorQ`,
  `Papers.arxiv_2504_00236.posDef_doubleIntegratorR`
- `Papers.arxiv_2504_00236.lqrTrackingCost`,
  `Papers.arxiv_2504_00236.doubleIntegrator_lqrOptimalControl_optimal`
- `Papers.arxiv_2504_00236.planarPos`, `Papers.arxiv_2504_00236.waypointObstacleCost`,
  `Papers.arxiv_2504_00236.doubleIntegrator_algo1_exact_dynamics`
- `Papers.arxiv_2504_00236.doubleIntegrator_joint_nonvacuity`

## Source correspondence

- `main.tex` (Section IV):
  - Subsection IV.A (Equations (16)–(17)): `doubleIntegratorA`, `doubleIntegratorB`,
    `doubleIntegrator_step_eq`, `isControllable_doubleIntegrator`, `doubleIntegratorSchedule`,
    `isVarianceSchedule_doubleIntegrator`, `doubleIntegratorQ`, `doubleIntegratorR`,
    `posDef_doubleIntegratorQ`, `posDef_doubleIntegratorR`, `lqrTrackingCost`,
    `doubleIntegrator_lqrTrackingCost_zero_target`, `doubleIntegrator_lqrOptimalControl_optimal`.
  - Subsection IV.B (Equation (18)): `planarPos`, `waypointObstacleCost`,
    `waypointObstacleCost_no_obstacles_nonneg`, `doubleIntegrator_algo1_exact_dynamics`.
  - Joint intended-domain non-vacuity: `doubleIntegrator_joint_nonvacuity`.
-/

@[expose] public section

namespace Papers.arxiv_2504_00236

open scoped Matrix

/-! ### Subsection IV.A: 4D Discretized Double Integrator and Variance Schedule -/

section DoubleIntegratorModel

/-- State transition matrix $A \in \mathbb{R}^{4 \times 4}$ of the 2D double integrator
discretized with time step $\Delta t = 0.1 = 1/10$ (Equation (16)). -/
noncomputable def doubleIntegratorA : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 1 / 10, 0;
     0, 1, 0, 1 / 10;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Definitional matrix formula for `doubleIntegratorA`. -/
theorem doubleIntegratorA_def :
    doubleIntegratorA =
      !![1, 0, 1 / 10, 0;
         0, 1, 0, 1 / 10;
         0, 0, 1, 0;
         0, 0, 0, 1] := rfl

/-- Entrywise evaluation of `doubleIntegratorA`. -/
@[simp, grind =]
lemma doubleIntegratorA_apply (i j : Fin 4) :
    doubleIntegratorA i j =
      (!![1, 0, 1 / 10, 0;
          0, 1, 0, 1 / 10;
          0, 0, 1, 0;
          0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℝ) i j := rfl

/-- Control input matrix $B \in \mathbb{R}^{4 \times 2}$ of the 2D double integrator
discretized with time step $\Delta t = 0.1 = 1/10$ (Equation (16)). -/
noncomputable def doubleIntegratorB : Matrix (Fin 4) (Fin 2) ℝ :=
  !![0, 0;
     0, 0;
     1 / 10, 0;
     0, 1 / 10]

/-- Definitional matrix formula for `doubleIntegratorB`. -/
theorem doubleIntegratorB_def :
    doubleIntegratorB =
      !![0, 0;
         0, 0;
         1 / 10, 0;
         0, 1 / 10] := rfl

/-- Entrywise evaluation of `doubleIntegratorB`. -/
@[simp, grind =]
lemma doubleIntegratorB_apply (i : Fin 4) (j : Fin 2) :
    doubleIntegratorB i j =
      (!![0, 0;
          0, 0;
          1 / 10, 0;
          0, 1 / 10] : Matrix (Fin 4) (Fin 2) ℝ) i j := rfl

/-- Componentwise state transition equations of the 4D discretized double integrator: positions
advance by $\Delta t \cdot v$ and velocities advance by $\Delta t \cdot u$. -/
theorem doubleIntegrator_step_eq (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    doubleIntegratorA *ᵥ x + doubleIntegratorB *ᵥ u =
      ![x 0 + (1 / 10 : ℝ) * x 2,
        x 1 + (1 / 10 : ℝ) * x 3,
        x 2 + (1 / 10 : ℝ) * u 0,
        x 3 + (1 / 10 : ℝ) * u 1] := by
  ext i
  fin_cases i <;>
    simp [doubleIntegratorA_def, doubleIntegratorB_def, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_two]

/-- **Kalman controllability of the 4D discretized double integrator**: the pair
`(doubleIntegratorA, doubleIntegratorB)` is controllable over $\mathbb{R}$, as `B` directly
actuates velocities and `A * B` couples into positions. -/
theorem isControllable_doubleIntegrator :
    Matrix.IsControllable doubleIntegratorA doubleIntegratorB := by
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Fintype.card_fin,
    Submodule.eq_top_iff']
  intro x
  let R4 := Matrix.reachableSubmoduleUpTo doubleIntegratorA doubleIntegratorB 4
  have hv0 : (doubleIntegratorA ^ 0 * doubleIntegratorB) *ᵥ ![10, 0] ∈ R4 :=
    Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by norm_num) ![10, 0]
  have hv1 : (doubleIntegratorA ^ 0 * doubleIntegratorB) *ᵥ ![0, 10] ∈ R4 :=
    Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by norm_num) ![0, 10]
  have hp0 : (doubleIntegratorA ^ 1 * doubleIntegratorB) *ᵥ ![100, 0] ∈ R4 :=
    Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by norm_num) ![100, 0]
  have hp1 : (doubleIntegratorA ^ 1 * doubleIntegratorB) *ᵥ ![0, 100] ∈ R4 :=
    Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by norm_num) ![0, 100]
  have hdecomp :
      x = x 0 • ((doubleIntegratorA ^ 1 * doubleIntegratorB) *ᵥ ![100, 0]) +
            x 1 • ((doubleIntegratorA ^ 1 * doubleIntegratorB) *ᵥ ![0, 100]) +
            (x 2 - 10 * x 0) • ((doubleIntegratorA ^ 0 * doubleIntegratorB) *ᵥ ![10, 0]) +
            (x 3 - 10 * x 1) • ((doubleIntegratorA ^ 0 * doubleIntegratorB) *ᵥ ![0, 10]) := by
    ext i
    fin_cases i <;>
      simp [doubleIntegratorA_def, doubleIntegratorB_def] <;>
      ring
  rw [hdecomp]
  exact R4.add_mem
    (R4.add_mem
      (R4.add_mem (R4.smul_mem (x 0) hp0) (R4.smul_mem (x 1) hp1))
      (R4.smul_mem (x 2 - 10 * x 0) hv0))
    (R4.smul_mem (x 3 - 10 * x 1) hv1)

/-- Linear diffusion variance schedule $\beta_i = i / 1000$ over $L = 1000$ steps used in
Section IV. -/
noncomputable def doubleIntegratorSchedule : ℕ → ℝ :=
  linearSchedule 1000

/-- Definitional formula for `doubleIntegratorSchedule`. -/
theorem doubleIntegratorSchedule_def :
    doubleIntegratorSchedule = linearSchedule 1000 := rfl

/-- Pointwise evaluation of `doubleIntegratorSchedule`. -/
@[simp, grind =]
lemma doubleIntegratorSchedule_apply (i : ℕ) :
    doubleIntegratorSchedule i = (i : ℝ) / 1000 := by
  simp [doubleIntegratorSchedule_def, linearSchedule_def]

/-- The 1000-step linear schedule used in Section IV satisfies `(C1)`–`(C3)`. -/
theorem isVarianceSchedule_doubleIntegrator :
    IsVarianceSchedule 1000 doubleIntegratorSchedule := by
  rw [doubleIntegratorSchedule_def]
  exact isVarianceSchedule_linearSchedule (by norm_num)

end DoubleIntegratorModel

/-! ### Subsection IV.A: Finite-Horizon Target-Tracking LQR Objective -/

section LQRFormulation

/-- Diagonal state cost matrix $Q = \mathrm{diag}(10, 10, 1, 1) \in \mathbb{R}^{4 \times 4}$ from
Subsection IV.A. -/
def doubleIntegratorQ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![10, 10, 1, 1]

/-- Definitional matrix formula for `doubleIntegratorQ`. -/
theorem doubleIntegratorQ_def :
    doubleIntegratorQ = Matrix.diagonal ![10, 10, 1, 1] := rfl

/-- Entrywise evaluation of `doubleIntegratorQ`. -/
@[simp, grind =]
lemma doubleIntegratorQ_apply (i j : Fin 4) :
    doubleIntegratorQ i j = Matrix.diagonal (![10, 10, 1, 1] : Fin 4 → ℝ) i j := rfl

/-- Control cost matrix $R = I_2 \in \mathbb{R}^{2 \times 2}$ from Subsection IV.A. -/
def doubleIntegratorR : Matrix (Fin 2) (Fin 2) ℝ :=
  1

/-- Definitional matrix formula for `doubleIntegratorR`. -/
theorem doubleIntegratorR_def :
    doubleIntegratorR = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Entrywise evaluation of `doubleIntegratorR`. -/
@[simp, grind =]
lemma doubleIntegratorR_apply (i j : Fin 2) :
    doubleIntegratorR i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := rfl

/-- The state weighting matrix $Q = \mathrm{diag}(10, 10, 1, 1)$ is positive definite. -/
theorem posDef_doubleIntegratorQ : doubleIntegratorQ.PosDef := by
  rw [doubleIntegratorQ_def]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

/-- The control weighting matrix $R = I_2$ is positive definite. -/
theorem posDef_doubleIntegratorR : doubleIntegratorR.PosDef := by
  rw [doubleIntegratorR_def]
  exact Matrix.PosDef.one

/-- Finite-horizon target-tracking quadratic cost functional
$$J_{\mathrm{LQR}}(x, u; x_{\mathrm{target}}) = \sum_{t=0}^{T-1}
\left( (x(t) - x_{\mathrm{target}}) \cdot Q (x(t) - x_{\mathrm{target}}) +
u(t) \cdot R u(t) \right)$$
from Equation (17) of `main.tex`. -/
def lqrTrackingCost {n m : Type*} [Fintype n] [Fintype m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (T : ℕ)
    (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) (xTarget : n → ℝ) : ℝ :=
  ∑ t ∈ Finset.range T,
    ((x t - xTarget) ⬝ᵥ (Q *ᵥ (x t - xTarget)) + u t ⬝ᵥ (R *ᵥ u t))

/-- Definitional sum formula for `lqrTrackingCost`. -/
theorem lqrTrackingCost_def {n m : Type*} [Fintype n] [Fintype m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (T : ℕ)
    (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) (xTarget : n → ℝ) :
    lqrTrackingCost Q R T x u xTarget =
      ∑ t ∈ Finset.range T,
        ((x t - xTarget) ⬝ᵥ (Q *ᵥ (x t - xTarget)) + u t ⬝ᵥ (R *ᵥ u t)) := rfl

/-- Over horizon `0`, `lqrTrackingCost` vanishes. -/
@[simp, grind =]
lemma lqrTrackingCost_zero {n m : Type*} [Fintype n] [Fintype m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) (xTarget : n → ℝ) :
    lqrTrackingCost Q R 0 x u xTarget = 0 := by
  simp [lqrTrackingCost_def]

/-- Whenever $Q \succeq 0$ and $R \succeq 0$, `lqrTrackingCost` is nonnegative. -/
theorem lqrTrackingCost_nonneg {n m : Type*} [Fintype n] [Fintype m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (T : ℕ)
    (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) (xTarget : n → ℝ) :
    0 ≤ lqrTrackingCost Q R T x u xTarget := by
  rw [lqrTrackingCost_def]
  refine Finset.sum_nonneg fun t _ ↦ add_nonneg ?_ ?_
  · simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (x t - xTarget)
  · simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg (u t)

/-- When $x_{\mathrm{target}} = 0$ and $x$ evolves under `Matrix.controlTrajectory A B x₀ u`,
`lqrTrackingCost` coincides with `Matrix.lqrFiniteCost A B Q R 0 T x₀ u`. -/
theorem lqrTrackingCost_zero_target_eq_lqrFiniteCost {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (T : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqrTrackingCost Q R T (Matrix.controlTrajectory A B x₀ u) u 0 =
      Matrix.lqrFiniteCost A B Q R 0 T x₀ u := by
  simp [lqrTrackingCost_def, Matrix.lqrFiniteCost_def]

/-- For the 4D double integrator on horizon $T = 30$ with zero target state,
`lqrTrackingCost` equals `Matrix.lqrFiniteCost` with zero terminal matrix. -/
theorem doubleIntegrator_lqrTrackingCost_zero_target (x₀ : Fin 4 → ℝ) (u : ℕ → Fin 2 → ℝ) :
    lqrTrackingCost doubleIntegratorQ doubleIntegratorR 30
        (Matrix.controlTrajectory doubleIntegratorA doubleIntegratorB x₀ u) u 0 =
      Matrix.lqrFiniteCost doubleIntegratorA doubleIntegratorB
        doubleIntegratorQ doubleIntegratorR 0 30 x₀ u :=
  lqrTrackingCost_zero_target_eq_lqrFiniteCost
    doubleIntegratorA doubleIntegratorB doubleIntegratorQ doubleIntegratorR 30 x₀ u

/-- **Global optimality of the Riccati feedback controller on the 4D double integrator**: for
every initial state $x_0 \in \mathbb{R}^4$ and control sequence $u$, the backward-Riccati optimal
control `Matrix.lqrOptimalControl` minimizes the 30-step zero-target LQR cost. -/
theorem doubleIntegrator_lqrOptimalControl_optimal (x₀ : Fin 4 → ℝ) (u : ℕ → Fin 2 → ℝ) :
    let uStar := Matrix.lqrOptimalControl
      doubleIntegratorA doubleIntegratorB doubleIntegratorQ doubleIntegratorR 0 30 x₀
    lqrTrackingCost doubleIntegratorQ doubleIntegratorR 30
        (Matrix.controlTrajectory doubleIntegratorA doubleIntegratorB x₀ uStar) uStar 0 ≤
      lqrTrackingCost doubleIntegratorQ doubleIntegratorR 30
        (Matrix.controlTrajectory doubleIntegratorA doubleIntegratorB x₀ u) u 0 := by
  dsimp only
  rw [doubleIntegrator_lqrTrackingCost_zero_target, doubleIntegrator_lqrTrackingCost_zero_target]
  exact Matrix.lqrFiniteCost_lqrOptimalControl_le
    doubleIntegratorA doubleIntegratorB
    posDef_doubleIntegratorQ.posSemidef posDef_doubleIntegratorR Matrix.PosSemidef.zero 30 x₀ u

end LQRFormulation

/-! ### Subsection IV.B: Waypoint Tracking, Collision Avoidance, and Algorithm 1 -/

section WaypointAndObstacleAvoidance

/-- 2D planar position extraction $\pi_{\mathrm{pos}}(x) = (x_0, x_1) \in \mathbb{R}^2$ from the
4D double-integrator state vector $x = (p_x, p_y, v_x, v_y) \in \mathbb{R}^4$. -/
def planarPos (x : Fin 4 → ℝ) : Fin 2 → ℝ :=
  ![x 0, x 1]

/-- Definitional vector formula for `planarPos`. -/
theorem planarPos_def (x : Fin 4 → ℝ) : planarPos x = ![x 0, x 1] := rfl

/-- First coordinate of `planarPos`. -/
@[simp, grind =]
lemma planarPos_zero (x : Fin 4 → ℝ) : planarPos x 0 = x 0 := rfl

/-- Second coordinate of `planarPos`. -/
@[simp, grind =]
lemma planarPos_one (x : Fin 4 → ℝ) : planarPos x 1 = x 1 := rfl

/-- Non-convex waypoint tracking and circular obstacle avoidance objective
$$\mathcal{R}_{\mathrm{wp}}(x, u) = \sum_{i : \mathrm{Fin}(V+1)}
\|\pi_{\mathrm{pos}}(x(t_i)) - v_i\|^2 + \sum_{t : \mathrm{Fin}\,T} \left(
u(t) \cdot R u(t) - \sum_{j : \mathrm{Fin}\,O}
\left(\|\pi_{\mathrm{pos}}(x(t)) - o_j\| - r_j\right)^2 \right)$$
from Equation (18) of `main.tex`, using the Euclidean norm on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def waypointObstacleCost (R : Matrix (Fin 2) (Fin 2) ℝ) (T V O : ℕ)
    (tWp : Fin (V + 1) → ℕ) (v : Fin (V + 1) → Fin 2 → ℝ)
    (o : Fin O → Fin 2 → ℝ) (r : Fin O → ℝ)
    (x : ℕ → Fin 4 → ℝ) (u : ℕ → Fin 2 → ℝ) : ℝ :=
  (∑ i : Fin (V + 1), ‖WithLp.toLp 2 (planarPos (x (tWp i)) - v i)‖ ^ 2) +
    ∑ t : Fin T,
      (u t ⬝ᵥ (R *ᵥ u t) -
        ∑ j : Fin O, (‖WithLp.toLp 2 (planarPos (x t) - o j)‖ - r j) ^ 2)

/-- Definitional formula for `waypointObstacleCost`. -/
theorem waypointObstacleCost_def (R : Matrix (Fin 2) (Fin 2) ℝ) (T V O : ℕ)
    (tWp : Fin (V + 1) → ℕ) (v : Fin (V + 1) → Fin 2 → ℝ)
    (o : Fin O → Fin 2 → ℝ) (r : Fin O → ℝ)
    (x : ℕ → Fin 4 → ℝ) (u : ℕ → Fin 2 → ℝ) :
    waypointObstacleCost R T V O tWp v o r x u =
      (∑ i : Fin (V + 1), ‖WithLp.toLp 2 (planarPos (x (tWp i)) - v i)‖ ^ 2) +
        ∑ t : Fin T,
          (u t ⬝ᵥ (R *ᵥ u t) -
            ∑ j : Fin O, (‖WithLp.toLp 2 (planarPos (x t) - o j)‖ - r j) ^ 2) := rfl

/-- In the obstacle-free regime ($O = 0$) with $R \succeq 0$, `waypointObstacleCost` is
nonnegative. -/
theorem waypointObstacleCost_no_obstacles_nonneg {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R.PosSemidef) (T V : ℕ) (tWp : Fin (V + 1) → ℕ) (v : Fin (V + 1) → Fin 2 → ℝ)
    (o : Fin 0 → Fin 2 → ℝ) (r : Fin 0 → ℝ)
    (x : ℕ → Fin 4 → ℝ) (u : ℕ → Fin 2 → ℝ) :
    0 ≤ waypointObstacleCost R T V 0 tWp v o r x u := by
  rw [waypointObstacleCost_def]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun t _ ↦ ?_)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg (u t)

/-- **Exact double-integrator admissibility under Algorithm 1 (Subsection IV.B)**: for the
noiseless 4D double integrator with $L = 1000$ denoising steps and linear schedule
`doubleIntegratorSchedule`, every terminal trajectory $\tau'_0$ generated by Algorithm 1 lies in
`admissibleSubspace` and satisfies $x'_0(t + 1) = A x'_0(t) + B u'_0(t)$ for every
$t : \mathrm{Fin}\,T$. -/
theorem doubleIntegrator_algo1_exact_dynamics (T : ℕ)
    (μθ : EuclideanSpace ℝ (TrajIdx T 4 2) → ℕ → EuclideanSpace ℝ (TrajIdx T 4 2))
    (ε : ℕ → EuclideanSpace ℝ (TrajIdx T 4 2))
    (τInit : EuclideanSpace ℝ (TrajIdx T 4 2)) :
    let τ0 := knownDynamicsDenoiseIter
      doubleIntegratorA doubleIntegratorB T 1000 μθ doubleIntegratorSchedule ε τInit 1000
    τ0 ∈ admissibleSubspace doubleIntegratorA doubleIntegratorB T ∧
      ∀ t : Fin T,
        unpackState τ0.ofLp t.succ =
          doubleIntegratorA *ᵥ unpackState τ0.ofLp t.castSucc +
            doubleIntegratorB *ᵥ unpackControl τ0.ofLp t :=
  lemma_1_admissible_trajectory doubleIntegratorA doubleIntegratorB T
    (by norm_num : 0 < 1000) μθ isVarianceSchedule_doubleIntegrator ε τInit

end WaypointAndObstacleAvoidance

/-! ### Joint Non-Vacuity Verification on the Section IV System -/

section NonVacuity

/-- **Joint intended-domain non-vacuity**: exhibits a non-degenerate instantiation of the
Section IV 4D double-integrator system ($T = 30$, $L = 1000$, nonzero initial state $x_0$, linear
variance schedule, positive definite LQR weights $Q$ and $R$) simultaneously satisfying Kalman
controllability, variance schedule axioms `(C1)`–`(C3)`, positive definiteness of $(Q, R)$,
global finite-horizon LQR optimality of `Matrix.lqrOptimalControl`, and exact Algorithm 1
trajectory admissibility. -/
theorem doubleIntegrator_joint_nonvacuity :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Matrix (Fin 4) (Fin 2) ℝ)
      (Q : Matrix (Fin 4) (Fin 4) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
      (T L : ℕ) (β : ℕ → ℝ) (x₀ : Fin 4 → ℝ),
      0 < T ∧ 0 < L ∧ x₀ ≠ 0 ∧
      Matrix.IsControllable A B ∧
      IsVarianceSchedule L β ∧
      Q.PosDef ∧ R.PosDef ∧
      (∀ u : ℕ → Fin 2 → ℝ,
        let uStar := Matrix.lqrOptimalControl A B Q R 0 T x₀
        lqrTrackingCost Q R T (Matrix.controlTrajectory A B x₀ uStar) uStar 0 ≤
          lqrTrackingCost Q R T (Matrix.controlTrajectory A B x₀ u) u 0) ∧
      (∀ (μθ : EuclideanSpace ℝ (TrajIdx T 4 2) → ℕ → EuclideanSpace ℝ (TrajIdx T 4 2))
         (ε : ℕ → EuclideanSpace ℝ (TrajIdx T 4 2))
         (τInit : EuclideanSpace ℝ (TrajIdx T 4 2)),
        let τ0 := knownDynamicsDenoiseIter A B T L μθ β ε τInit L
        τ0 ∈ admissibleSubspace A B T ∧
          ∀ t : Fin T,
            unpackState τ0.ofLp t.succ =
              A *ᵥ unpackState τ0.ofLp t.castSucc + B *ᵥ unpackControl τ0.ofLp t) := by
  refine ⟨doubleIntegratorA, doubleIntegratorB, doubleIntegratorQ, doubleIntegratorR,
    30, 1000, doubleIntegratorSchedule, ![1, -1, 1 / 2, -1 / 2],
    by norm_num, by norm_num, ?_,
    isControllable_doubleIntegrator, isVarianceSchedule_doubleIntegrator,
    posDef_doubleIntegratorQ, posDef_doubleIntegratorR,
    doubleIntegrator_lqrOptimalControl_optimal ![1, -1, 1 / 2, -1 / 2],
    doubleIntegrator_algo1_exact_dynamics 30⟩
  intro hzero
  have h0 : (![1, -1, 1 / 2, -1 / 2] : Fin 4 → ℝ) 0 = (0 : Fin 4 → ℝ) 0 := congrFun hzero 0
  norm_num at h0

end NonVacuity

end Papers.arxiv_2504_00236
