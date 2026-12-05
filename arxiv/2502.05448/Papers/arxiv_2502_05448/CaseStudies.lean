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

public import Papers.arxiv_2502_05448.MPCStability
public import PaperLib.Optimization.Control.Controllability.Gramian

/-!
# Case Studies, Joint Non-Vacuity Witnesses, and Proof-Telescoping Counterexample

This module formalizes the two physical/numerical case studies of Section VI of Jingyi Wu and
Chao Ning, *Distributionally Robust Model Predictive Control with Mixture of Gaussian Processes*
(`arXiv:2502.05448v1`), together with an explicit closed-loop counterexample to the reversed
telescoping inequality in the proof of Theorem 3 (`main.tex` line 493):

1. **Section VI.A — Numerical experiment (`main.tex` lines 500–512)**: 2D double-integrator
   system $x^+ = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix} x + \begin{bmatrix} 1/2 \\ 1
   \end{bmatrix} u + w(x)$ with $\mathbb{X} = [-7, 0] \times [-3, 2]$, $\mathbb{U} = [-5, 5]$,
   $\mathbb{W} = [-4/5, 4/5]^2$, $\varepsilon = 1/5$, $Q = I_2$, $R = [1/10]$, and initial state
   $x_0 = [-5, -2]^\top$; proofs of positive definiteness of $(Q, R)$, Kalman controllability via
   the 2-step controllability Gramian (`numerical_isControllable`), and unique positive-definite
   stabilizing DARE solvability (`numerical_existsUnique_dare`).
2. **Section VI.B — Planar quadrotor system (`main.tex` lines 524–549) and joint non-vacuity
   of Theorems 1, 2, and 3**: 4D linearized planar quadrotor ($\Delta t = 1, m = 1, N = 5,
   \varepsilon = 1/5$) with $\mathbb{X} = [-4, 18] \times [-4, 4] \times [-4, 18] \times [-4, 4]$,
   $\mathbb{U} = [-7, 7]^2$, $\mathbb{W} = [-3/5, 3/5]^4$, and initial state $x_0 = [10, 0, 10,
   0]^\top$; explicit positive-definite LQR weights $(Q, R)$ and stabilizing DARE solution $P$
   (`quadrotor_isStabilizingDARE`), closed-form spectral decomposition of $(A + BK)^k$, sharp
   coordinatewise mRPI bounds $\mathcal{Z} \subseteq [-49/20, 49/20] \times [-3/2, 3/2] \times
   [-49/20, 49/20] \times [-3/2, 3/2]$ (`mem_mRPISet_quadrotor_bounds`), state-dependent 2-mode
   MoGP predictive model, explicit 5-step feasible nominal trajectory steering $[10, 0, 10, 0]^\top$
   to $0 \in \mathcal{X}_f$ (`quadrotorPlan_isMoDRMPCFeasible`), and full joint non-vacuity of
   Theorems 1, 2, and 3 on the closed-loop quadrotor system (`quadrotor_joint_theorems_witness`).
3. **Section V — Counterexample to the reversed telescoping inequality in Theorem 3's proof
   (`main.tex` line 493)**: explicit 1D controllable/stabilizable system ($A = 1, B = 1, Q = 1,
   R = 2, P = 2, K = -1/2, N = 2$, $\mathbb{X} = [-4, 4], \mathbb{U} = [-4, 4], \mathbb{W} =
   [-1/2, 1/2]$) starting at $x_0 = 2$ with disturbance $w_0 = -1/2, w_{t \ge 1} = 0$, proving
   that any optimal closed-loop trajectory has $J_0^* = 2$, $J_t^* = 0$ for all $t \ge 1$
   (so $J_0^* - J_\infty^* = 2$), while $\sum_{t=0}^\infty (\|s_{0|t}^*\|_Q^2 + \|v_{0|t}^*\|_R^2)
   = 3/2 < 2$, refuting $J_0^* - J_\infty^* \le \sum_{t=0}^\infty (\|s_{0|t}^*\|_Q^2 +
   \|v_{0|t}^*\|_R^2)$ while satisfying $\sum_{t=0}^\infty (\|s_{0|t}^*\|_Q^2 + \|v_{0|t}^*\|_R^2)
   \le J_0^* - J_\infty^*$.

## Main declarations

- `Papers.arxiv_2502_05448.numericalA`, `Papers.arxiv_2502_05448.numericalB`,
  `Papers.arxiv_2502_05448.numerical_isControllable`,
  `Papers.arxiv_2502_05448.numerical_existsUnique_dare`.
- `Papers.arxiv_2502_05448.quadrotorA`, `Papers.arxiv_2502_05448.quadrotorB`,
  `Papers.arxiv_2502_05448.quadrotorQ`, `Papers.arxiv_2502_05448.quadrotorR`,
  `Papers.arxiv_2502_05448.quadrotorP`, `Papers.arxiv_2502_05448.quadrotorK`,
  `Papers.arxiv_2502_05448.quadrotor_isStabilizingDARE`,
  `Papers.arxiv_2502_05448.mem_mRPISet_quadrotor_bounds`,
  `Papers.arxiv_2502_05448.quadrotorPlan_isMoDRMPCFeasible`,
  `Papers.arxiv_2502_05448.quadrotor_joint_theorems_witness`.
- `Papers.arxiv_2502_05448.telescopingCounterexample_refutes_paper_inequality`.

## Source correspondence

Corresponds to Section VI (`\label{numerical_system}`, lines 497–566) and the telescoping step
in the proof of Theorem 3 (`\label{closed-loop stability}`, line 493) of
`main.tex` (`arXiv:2502.05448v1`).

## Formalization Notes

`telescopingCounterexample_refutes_paper_inequality` provides the formal Lean counterexample
documented in `README.md#formalization-notes` for `main.tex` line 493.
-/

@[expose] public section

namespace Papers.arxiv_2502_05448

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Section VI.A: 2D Double-Integrator Numerical Experiment -/

section NumericalExperiment

/-- State matrix $A = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$. -/
def numericalA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]

/-- Input matrix $B = \begin{bmatrix} 1/2 \\ 1 \end{bmatrix}$. -/
def numericalB : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1 / 2], ![1]]

/-- Lower state box bound $\tilde{x}_1 = [-7, -3]^\top$ (`main.tex` line 510). -/
def numericalX1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-7, -3]

/-- Upper state box bound $\tilde{x}_2 = [0, 2]^\top$ (`main.tex` line 510). -/
def numericalX2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]

/-- Lower input box bound $[-5]$ (`main.tex` line 510). -/
def numericalU1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-5]

/-- Upper input box bound $[5]$ (`main.tex` line 510). -/
def numericalU2 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![5]

/-- Lower disturbance support bound $[-4/5, -4/5]^\top$ (`main.tex` line 510). -/
def numericalW1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-4 / 5, -4 / 5]

/-- Upper disturbance support bound $[4/5, 4/5]^\top$ (`main.tex` line 510). -/
def numericalW2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 4 / 5]

/-- Initial state $x_0 = [-5, -2]^\top$ (`main.tex` line 510). -/
def numericalX0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-5, -2]

/-- State cost weight $Q = I_2$ (`main.tex` line 510). -/
def numericalQ : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Control cost weight $R = [1/10]$ (`main.tex` line 510). -/
def numericalR : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1 / 10]]

/-- Positive definiteness of `numericalQ = I_2`. -/
theorem numericalQ_posDef : numericalQ.PosDef := Matrix.PosDef.one

/-- Positive definiteness of `numericalR = [1/10]`. -/
theorem numericalR_posDef : numericalR.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i; fin_cases j; rfl
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, numericalR,
      Matrix.of_apply, Matrix.cons_val_zero]
    have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
    have hsq : 0 < v 0 ^ 2 := sq_pos_of_ne_zero hv0
    nlinarith

/-- Explicit 2-step controllability Gramian $B B^\top + A B B^\top A^\top$ for Section VI.A. -/
theorem numerical_controllabilityGramian_two :
    Matrix.controllabilityGramian numericalA numericalB 2 = Matrix.of ![![5 / 2, 2], ![2, 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.controllabilityGramian_def, Finset.sum_range_succ, Matrix.mul_apply,
      Fin.sum_univ_two, numericalA, numericalB] <;>
    norm_num

/-- Kalman controllability of `(numericalA, numericalB)` in Section VI.A. -/
theorem numerical_isControllable : Matrix.IsControllable numericalA numericalB := by
  rw [Matrix.isControllable_iff_posDef_controllabilityGramian_card, Fintype.card_fin,
    numerical_controllabilityGramian_two]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hquad : v 0 * ((5 / 2 : ℝ) * v 0 + 2 * v 1) + v 1 * (2 * v 0 + 2 * v 1) =
        (1 / 2 : ℝ) * (v 0) ^ 2 + 2 * (v 0 + v 1) ^ 2 := by ring
    rw [hquad]
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
      have hsq : 0 < v 1 ^ 2 := sq_pos_of_ne_zero hv1
      rw [hv0]; nlinarith
    · have h1 : 0 < (1 / 2 : ℝ) * (v 0) ^ 2 := by positivity
      have h2 : 0 ≤ 2 * (v 0 + v 1) ^ 2 := by positivity
      linarith

/-- Non-degeneracy of the constraint sets and unique positive-definite stabilizing DARE
solvability for the Section VI.A numerical experiment (`main.tex` lines 502–512). -/
theorem numerical_existsUnique_dare :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ boxSet numericalX1 numericalX2 ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (boxSet numericalU1 numericalU2) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (boxSet numericalW1 numericalW2) ∧
      numericalX0 ∈ boxSet numericalX1 numericalX2 ∧
      (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃! P : Matrix (Fin 2) (Fin 2) ℝ,
        P.PosDef ∧ Matrix.IsStabilizingDARE numericalA numericalB numericalQ numericalR P := by
  refine ⟨?_, ?_, ?_, ?_, ⟨by norm_num, by norm_num⟩, ?_⟩
  · rw [mem_boxSet_iff]
    intro j; fin_cases j <;> constructor <;> norm_num [numericalX1, numericalX2]
  · rw [zero_mem_interior_boxSet_iff]
    intro j; fin_cases j; constructor <;> norm_num [numericalU1, numericalU2]
  · rw [zero_mem_interior_boxSet_iff]
    intro j; fin_cases j <;> constructor <;> norm_num [numericalW1, numericalW2]
  · rw [mem_boxSet_iff]
    intro j; fin_cases j <;> constructor <;> norm_num [numericalX0, numericalX1, numericalX2]
  · exact existsUnique_posDef_isStabilizingDARE_of_posDef
      numericalQ_posDef numericalR_posDef numerical_isControllable.isStabilizable

end NumericalExperiment

/-! ### 2. Section VI.B: 4D Planar Quadrotor Joint Non-Vacuity Witness for Theorems 1–3 -/

section QuadrotorCaseStudy

/-- 4D linearized planar quadrotor state matrix $A$ with $\Delta t = 1$ (`main.tex` line 533). -/
def quadrotorA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![1, 1, 0, 0],
      ![0, 1, 0, 0],
      ![0, 0, 1, 1],
      ![0, 0, 0, 1]]

/-- 4D linearized planar quadrotor input matrix $B$ with $\Delta t = 1, m = 1$
(`main.tex` line 533). -/
def quadrotorB : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of
    ![![1 / 2, 0],
      ![1, 0],
      ![0, 1 / 2],
      ![0, 1]]

/-- Lower safe-region bound $[-4, -4, -4, -4]^\top$ (`main.tex` lines 538–548). -/
def quadrotorX1 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![-4, -4, -4, -4]

/-- Upper safe-region bound $[18, 4, 18, 4]^\top$ (`main.tex` lines 538–548). -/
def quadrotorX2 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![18, 4, 18, 4]

/-- Lower force input bound $[-7, -7]^\top$ (`main.tex` line 537). -/
def quadrotorU1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-7, -7]

/-- Upper force input bound $[7, 7]^\top$ (`main.tex` line 537). -/
def quadrotorU2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7, 7]

/-- Lower wind disturbance bound $[-3/5, -3/5, -3/5, -3/5]^\top$ (`main.tex` line 537). -/
def quadrotorW1 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![-3 / 5, -3 / 5, -3 / 5, -3 / 5]

/-- Upper wind disturbance bound $[3/5, 3/5, 3/5, 3/5]^\top$ (`main.tex` line 537). -/
def quadrotorW2 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![3 / 5, 3 / 5, 3 / 5, 3 / 5]

/-- Initial quadrotor state $x_0 = [10, 0, 10, 0]^\top$ (`main.tex` line 525). -/
def quadrotorX0 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![10, 0, 10, 0]

/-- Positive definite LQR state weight matrix $Q \succ 0$ for the 4D quadrotor. -/
def quadrotorQ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![36, 38, 0, 0],
      ![38, 97, 0, 0],
      ![0, 0, 36, 38],
      ![0, 0, 38, 97]]

/-- Positive definite LQR control weight matrix $R \succ 0$ for the 4D quadrotor. -/
def quadrotorR : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![32, 0],
      ![0, 32]]

/-- Positive definite stabilizing DARE solution $P \succ 0$ for
`(quadrotorA, quadrotorB, quadrotorQ, quadrotorR)`. -/
def quadrotorP : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![64, 64, 0, 0],
      ![64, 144, 0, 0],
      ![0, 0, 64, 64],
      ![0, 0, 64, 144]]

/-- Optimal LQR feedback gain $K = -\mathrm{lqrGain}$ for the 4D quadrotor. -/
def quadrotorK : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of
    ![![-3 / 8, -17 / 16, 0, 0],
      ![0, 0, -3 / 8, -17 / 16]]

/-- Closed-loop matrix $A + BK$ for the 4D quadrotor. -/
def quadrotorAK : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![13 / 16, 15 / 32, 0, 0],
      ![-3 / 8, -1 / 16, 0, 0],
      ![0, 0, 13 / 16, 15 / 32],
      ![0, 0, -3 / 8, -1 / 16]]

private def quadrotorM₁ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![18 / 8, 15 / 8, 0, 0],
      ![-12 / 8, -10 / 8, 0, 0],
      ![0, 0, 18 / 8, 15 / 8],
      ![0, 0, -12 / 8, -10 / 8]]

private def quadrotorM₂ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![-10 / 8, -15 / 8, 0, 0],
      ![12 / 8, 18 / 8, 0, 0],
      ![0, 0, -10 / 8, -15 / 8],
      ![0, 0, 12 / 8, 18 / 8]]

/-- Positive definiteness of the 4D quadrotor state weight `quadrotorQ`. -/
theorem quadrotorQ_posDef : quadrotorQ.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quadrotorQ]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_four, quadrotorQ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, zero_add]
    have h9 : 9 * (v 0 * (36 * v 0 + 38 * v 1) + v 1 * (38 * v 0 + 97 * v 1) +
        (v 2 * (36 * v 2 + 38 * v 3) + v 3 * (38 * v 2 + 97 * v 3))) =
        (18 * v 0 + 19 * v 1) ^ 2 + 512 * v 1 ^ 2 +
        (18 * v 2 + 19 * v 3) ^ 2 + 512 * v 3 ^ 2 := by ring
    have hnn : 0 ≤ (18 * v 0 + 19 * v 1) ^ 2 + 512 * v 1 ^ 2 +
        (18 * v 2 + 19 * v 3) ^ 2 + 512 * v 3 ^ 2 := by positivity
    have hne : (18 * v 0 + 19 * v 1) ^ 2 + 512 * v 1 ^ 2 +
        (18 * v 2 + 19 * v 3) ^ 2 + 512 * v 3 ^ 2 ≠ 0 := by
      intro hz
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (18 * v 0 + 19 * v 1), sq_nonneg (v 3)]
      have h3 : v 3 = 0 := by nlinarith [sq_nonneg (18 * v 2 + 19 * v 3), sq_nonneg (v 1)]
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (18 * v 0 + 19 * v 1)]
      have h2 : v 2 = 0 := by nlinarith [sq_nonneg (18 * v 2 + 19 * v 3)]
      exact hv (funext fun i ↦ by fin_cases i <;> assumption)
    linarith [lt_of_le_of_ne hnn (Ne.symm hne)]

/-- Positive definiteness of the 4D quadrotor control weight `quadrotorR`. -/
theorem quadrotorR_posDef : quadrotorR.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quadrotorR]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, quadrotorR,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add]
    have hsq : v 0 * (32 * v 0) + v 1 * (32 * v 1) = 32 * (v 0 ^ 2 + v 1 ^ 2) := by ring
    rw [hsq]
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
      have hpos : 0 < v 1 ^ 2 := sq_pos_of_ne_zero hv1
      rw [hv0]; nlinarith
    · have h0 : 0 < v 0 ^ 2 := by positivity
      have h1 : 0 ≤ v 1 ^ 2 := sq_nonneg (v 1)
      linarith

/-- Positive definiteness of the 4D quadrotor DARE solution `quadrotorP`. -/
theorem quadrotorP_posDef : quadrotorP.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quadrotorP]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_four, quadrotorP,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, zero_add]
    have hsum : v 0 * (64 * v 0 + 64 * v 1) + v 1 * (64 * v 0 + 144 * v 1) +
        v 2 * (64 * v 2 + 64 * v 3) + v 3 * (64 * v 2 + 144 * v 3) =
        64 * (v 0 + v 1) ^ 2 + 80 * v 1 ^ 2 + 64 * (v 2 + v 3) ^ 2 + 80 * v 3 ^ 2 := by ring
    rw [hsum]
    have hnn : 0 ≤ 64 * (v 0 + v 1) ^ 2 + 80 * v 1 ^ 2 +
        64 * (v 2 + v 3) ^ 2 + 80 * v 3 ^ 2 := by positivity
    have hne : 64 * (v 0 + v 1) ^ 2 + 80 * v 1 ^ 2 +
        64 * (v 2 + v 3) ^ 2 + 80 * v 3 ^ 2 ≠ 0 := by
      intro hz
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 3)]
      have h3 : v 3 = 0 := by nlinarith [sq_nonneg (v 2 + v 3), sq_nonneg (v 1)]
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0 + v 1)]
      have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 2 + v 3)]
      exact hv (funext fun i ↦ by fin_cases i <;> assumption)
    exact lt_of_le_of_ne hnn (Ne.symm hne)

private lemma quadrotor_lqrControlHessian_inv :
    (Matrix.lqrControlHessian quadrotorB quadrotorR quadrotorP)⁻¹ =
      Matrix.of ![![1 / 256, 0], ![0, 1 / 256]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.lqrControlHessian_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      quadrotorB, quadrotorR, quadrotorP] <;>
    norm_num

/-- Verification that `quadrotorK` equals the negative LQR feedback gain. -/
theorem quadrotorK_eq_neg_lqrGain :
    quadrotorK = -Matrix.lqrGain quadrotorA quadrotorB quadrotorR quadrotorP := by
  ext i j
  rw [Matrix.lqrGain_def, quadrotor_lqrControlHessian_inv]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four,
      quadrotorA, quadrotorB, quadrotorP, quadrotorK] <;>
    norm_num

/-- Closed-loop state transition matrix identity
`quadrotorA + quadrotorB * quadrotorK = quadrotorAK`. -/
theorem quadrotorA_add_mul_quadrotorK :
    quadrotorA + quadrotorB * quadrotorK = quadrotorAK := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadrotorA, quadrotorB, quadrotorK, quadrotorAK] <;>
    norm_num

private lemma quadrotorM₁_add_quadrotorM₂ : quadrotorM₁ + quadrotorM₂ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadrotorM₁, quadrotorM₂] <;>
    norm_num

private lemma quadrotorAK_mul_quadrotorM₁ :
    quadrotorAK * quadrotorM₁ = (1 / 2 : ℝ) • quadrotorM₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadrotorAK, quadrotorM₁] <;>
    norm_num

private lemma quadrotorAK_mul_quadrotorM₂ :
    quadrotorAK * quadrotorM₂ = (1 / 4 : ℝ) • quadrotorM₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadrotorAK, quadrotorM₂] <;>
    norm_num

private lemma quadrotorAK_pow (k : ℕ) :
    quadrotorAK ^ k = (1 / 2 : ℝ) ^ k • quadrotorM₁ + (1 / 4 : ℝ) ^ k • quadrotorM₂ := by
  induction k with
  | zero => simp [quadrotorM₁_add_quadrotorM₂]
  | succ k ih =>
    rw [pow_succ', ih, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      quadrotorAK_mul_quadrotorM₁, quadrotorAK_mul_quadrotorM₂, smul_smul, smul_smul,
      pow_succ, pow_succ]

/-- Schur stability of the closed-loop 4D quadrotor matrix `quadrotorAK`. -/
theorem quadrotorAK_isSchurStable : quadrotorAK.IsSchurStable := by
  rw [Matrix.isSchurStable_iff]
  have h1 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k • quadrotorM₁) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).smul_const quadrotorM₁
  have h2 : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k • quadrotorM₂) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 4 : ℝ) < 1)).smul_const quadrotorM₂
  simpa [quadrotorAK_pow] using h1.add h2

/-- `quadrotorP` is the unique positive-definite stabilizing DARE solution for the 4D quadrotor. -/
theorem quadrotor_isStabilizingDARE :
    Matrix.IsStabilizingDARE quadrotorA quadrotorB quadrotorQ quadrotorR quadrotorP := by
  rw [Matrix.isStabilizingDARE_iff]
  refine ⟨quadrotorP_posDef.posSemidef, ?_, ?_⟩
  · ext i j
    rw [Matrix.riccatiStep_def, quadrotor_lqrControlHessian_inv]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
        quadrotorA, quadrotorB, quadrotorQ, quadrotorP] <;>
      norm_num
  · have heq :
        quadrotorA - quadrotorB * Matrix.lqrGain quadrotorA quadrotorB quadrotorR quadrotorP =
          quadrotorAK := by
      rw [← quadrotorA_add_mul_quadrotorK, quadrotorK_eq_neg_lqrGain,
        Matrix.mul_neg, sub_eq_add_neg]
    rw [heq]
    exact quadrotorAK_isSchurStable

private lemma abs_tsum_le_of_geom_bound {u : ℕ → ℝ} {b₀ c₁ c₂ : ℝ}
    (hb₀ : |u 0| ≤ b₀)
    (hstep : ∀ k : ℕ, |u (k + 1)| ≤ c₁ * (1 / 2 : ℝ) ^ (k + 1) + c₂ * (1 / 4 : ℝ) ^ (k + 1)) :
    |∑' k : ℕ, u k| ≤ b₀ + c₁ + c₂ / 3 := by
  have hs1 : Summable (fun k : ℕ ↦ (c₁ / 2) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (c₁ / 2)
  have hs2 : Summable (fun k : ℕ ↦ (c₂ / 4) * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (c₂ / 4)
  have hshift_le : ∀ k : ℕ,
      |u (k + 1)| ≤ (c₁ / 2) * (1 / 2 : ℝ) ^ k + (c₂ / 4) * (1 / 4 : ℝ) ^ k := fun k ↦ by
    have hk := hstep k
    have heq : c₁ * (1 / 2 : ℝ) ^ (k + 1) + c₂ * (1 / 4 : ℝ) ^ (k + 1) =
        (c₁ / 2) * (1 / 2 : ℝ) ^ k + (c₂ / 4) * (1 / 4 : ℝ) ^ k := by ring
    linarith
  have hsumm_shift : Summable (fun k : ℕ ↦ u (k + 1)) :=
    Summable.of_norm_bounded (hs1.add hs2) fun k ↦ by
      simpa [Real.norm_eq_abs] using hshift_le k
  have hsumm_all : Summable u := (summable_nat_add_iff 1).mp hsumm_shift
  rw [hsumm_all.tsum_eq_zero_add]
  have habs_norm : |∑' k : ℕ, u (k + 1)| ≤ ∑' k : ℕ, |u (k + 1)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumm_shift.norm
  have habs_shift : |∑' k : ℕ, u (k + 1)| ≤
      ∑' k : ℕ, ((c₁ / 2) * (1 / 2 : ℝ) ^ k + (c₂ / 4) * (1 / 4 : ℝ) ^ k) :=
    habs_norm.trans (hsumm_shift.abs.tsum_le_tsum hshift_le (hs1.add hs2))
  have hgeom_val : (∑' k : ℕ, ((c₁ / 2) * (1 / 2 : ℝ) ^ k + (c₂ / 4) * (1 / 4 : ℝ) ^ k)) =
      c₁ + c₂ / 3 := by
    rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num),
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  linarith [abs_add_le (u 0) (∑' k : ℕ, u (k + 1))]

/-- Sharp coordinatewise box containment of the 4D quadrotor mRPI set:
$\mathcal{Z} \subseteq [-49/20, 49/20] \times [-3/2, 3/2] \times
[-49/20, 49/20] \times [-3/2, 3/2]$. -/
theorem mem_mRPISet_quadrotor_bounds {e : EuclideanSpace ℝ (Fin 4)}
    (he : e ∈ mRPISet quadrotorA quadrotorB quadrotorK (boxSet quadrotorW1 quadrotorW2)) :
    e ∈ boxSet (WithLp.toLp 2 ![-49 / 20, -3 / 2, -49 / 20, -3 / 2])
      (WithLp.toLp 2 ![49 / 20, 3 / 2, 49 / 20, 3 / 2]) := by
  rw [mRPISet_def] at he
  obtain ⟨w, hw, rfl⟩ := he
  have hsumm : Summable (fun k : ℕ ↦ matMulVecEuc ((quadrotorA + quadrotorB * quadrotorK) ^ k)
      (w k)) :=
    summable_pow_matMulVecEuc_of_isCompact
      (quadrotorA_add_mul_quadrotorK.symm ▸ quadrotorAK_isSchurStable)
      (isCompact_boxSet quadrotorW1 quadrotorW2) hw
  have hcoord : ∀ j : Fin 4,
      (∑' k : ℕ, matMulVecEuc ((quadrotorA + quadrotorB * quadrotorK) ^ k) (w k)).ofLp j =
        ∑' k : ℕ, ((quadrotorAK ^ k) *ᵥ (w k).ofLp) j := by
    intro j
    have hmap := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).map_tsum hsumm
    simpa [quadrotorA_add_mul_quadrotorK] using hmap
  have hw_abs : ∀ (k : ℕ) (j : Fin 4), |(w k).ofLp j| ≤ 3 / 5 := by
    intro k j
    have hkj := mem_boxSet_iff.mp (hw k) j
    rw [abs_le]
    fin_cases j <;> simp [quadrotorW1, quadrotorW2] at hkj ⊢ <;> constructor <;> linarith
  have hpos_alg : ∀ (k : ℕ) {x y : ℝ}, |x| ≤ 3 / 5 → |y| ≤ 3 / 5 →
      |((1 / 2 : ℝ) ^ (k + 1) * (18 / 8) + (1 / 4 : ℝ) ^ (k + 1) * (-10 / 8)) * x +
        ((1 / 2 : ℝ) ^ (k + 1) * (15 / 8) + (1 / 4 : ℝ) ^ (k + 1) * (-15 / 8)) * y| ≤
        (99 / 40) * (1 / 2 : ℝ) ^ (k + 1) + (-15 / 8) * (1 / 4 : ℝ) ^ (k + 1) := by
    intro k x y hx hy
    have hpow_ge : (1 / 4 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (k + 1)
    have hpow_nn : 0 ≤ (1 / 4 : ℝ) ^ (k + 1) := by positivity
    set c₁ : ℝ := (1 / 2 : ℝ) ^ (k + 1) * (18 / 8) + (1 / 4 : ℝ) ^ (k + 1) * (-10 / 8)
    set c₂ : ℝ := (1 / 2 : ℝ) ^ (k + 1) * (15 / 8) + (1 / 4 : ℝ) ^ (k + 1) * (-15 / 8)
    have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; linarith
    have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; linarith
    calc |c₁ * x + c₂ * y|
        ≤ |c₁ * x| + |c₂ * y| := abs_add_le _ _
      _ = c₁ * |x| + c₂ * |y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
      _ ≤ c₁ * (3 / 5) + c₂ * (3 / 5) := by nlinarith
      _ = (99 / 40) * (1 / 2 : ℝ) ^ (k + 1) + (-15 / 8) * (1 / 4 : ℝ) ^ (k + 1) := by
          dsimp [c₁, c₂]; ring
  have hvel_alg : ∀ (k : ℕ) {x y : ℝ}, |x| ≤ 3 / 5 → |y| ≤ 3 / 5 →
      |((1 / 2 : ℝ) ^ (k + 1) * (-12 / 8) + (1 / 4 : ℝ) ^ (k + 1) * (12 / 8)) * x +
        ((1 / 2 : ℝ) ^ (k + 1) * (-10 / 8) + (1 / 4 : ℝ) ^ (k + 1) * (18 / 8)) * y| ≤
        (33 / 20) * (1 / 2 : ℝ) ^ (k + 1) + (-9 / 4) * (1 / 4 : ℝ) ^ (k + 1) := by
    intro k x y hx hy
    have hpow_ge : (1 / 4 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (k + 1)
    have hpow_nn : 0 ≤ (1 / 4 : ℝ) ^ (k + 1) := by positivity
    have hpow_18 : (18 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) ≤ 10 * (1 / 2 : ℝ) ^ (k + 1) := by
      have hk4 : (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := pow_succ' _ _
      have hk2 : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := pow_succ' _ _
      have hbase : (1 / 4 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have hnn : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
      nlinarith
    set c₁ : ℝ := (1 / 2 : ℝ) ^ (k + 1) * (-12 / 8) + (1 / 4 : ℝ) ^ (k + 1) * (12 / 8)
    set c₂ : ℝ := (1 / 2 : ℝ) ^ (k + 1) * (-10 / 8) + (1 / 4 : ℝ) ^ (k + 1) * (18 / 8)
    have hc₁ : c₁ ≤ 0 := by dsimp [c₁]; linarith
    have hc₂ : c₂ ≤ 0 := by dsimp [c₂]; linarith
    calc |c₁ * x + c₂ * y|
        ≤ |c₁ * x| + |c₂ * y| := abs_add_le _ _
      _ = (-c₁) * |x| + (-c₂) * |y| := by
          rw [abs_mul, abs_mul, abs_of_nonpos hc₁, abs_of_nonpos hc₂]
      _ ≤ (-c₁) * (3 / 5) + (-c₂) * (3 / 5) := by nlinarith
      _ = (33 / 20) * (1 / 2 : ℝ) ^ (k + 1) + (-9 / 4) * (1 / 4 : ℝ) ^ (k + 1) := by
          dsimp [c₁, c₂]; ring
  have hpos_bound : ∀ (a b : Fin 4), (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) →
      |(∑' k : ℕ, matMulVecEuc ((quadrotorA + quadrotorB * quadrotorK) ^ k) (w k)).ofLp a| ≤
        49 / 20 := by
    intro a b hab
    rw [hcoord a]
    refine (abs_tsum_le_of_geom_bound (b₀ := 3 / 5) (c₁ := 99 / 40) (c₂ := -15 / 8)
      (by simpa using hw_abs 0 a) fun k ↦ ?_).trans_eq (by norm_num)
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [quadrotorAK_pow, Matrix.add_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, quadrotorM₁, quadrotorM₂, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, add_zero, zero_add]
    · exact hpos_alg k (hw_abs (k + 1) 0) (hw_abs (k + 1) 1)
    · exact hpos_alg k (hw_abs (k + 1) 2) (hw_abs (k + 1) 3)
  have hvel_bound : ∀ (a b : Fin 4), (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) →
      |(∑' k : ℕ, matMulVecEuc ((quadrotorA + quadrotorB * quadrotorK) ^ k) (w k)).ofLp b| ≤
        3 / 2 := by
    intro a b hab
    rw [hcoord b]
    refine (abs_tsum_le_of_geom_bound (b₀ := 3 / 5) (c₁ := 33 / 20) (c₂ := -9 / 4)
      (by simpa using hw_abs 0 b) fun k ↦ ?_).trans_eq (by norm_num)
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [quadrotorAK_pow, Matrix.add_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, quadrotorM₁, quadrotorM₂, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, add_zero, zero_add]
    · exact hvel_alg k (hw_abs (k + 1) 0) (hw_abs (k + 1) 1)
    · exact hvel_alg k (hw_abs (k + 1) 2) (hw_abs (k + 1) 3)
  rw [mem_boxSet_iff]
  intro j
  fin_cases j
  · have h := abs_le.mp (hpos_bound 0 1 (Or.inl ⟨rfl, rfl⟩)); simp; constructor <;> linarith
  · have h := abs_le.mp (hvel_bound 0 1 (Or.inl ⟨rfl, rfl⟩)); simp; constructor <;> linarith
  · have h := abs_le.mp (hpos_bound 2 3 (Or.inr ⟨rfl, rfl⟩)); simp; constructor <;> linarith
  · have h := abs_le.mp (hvel_bound 2 3 (Or.inr ⟨rfl, rfl⟩)); simp; constructor <;> linarith

private lemma quadrotor_k_image_subset_box
    {e : EuclideanSpace ℝ (Fin 4)}
    (he : e ∈ mRPISet quadrotorA quadrotorB quadrotorK (boxSet quadrotorW1 quadrotorW2)) :
    matMulVecEuc quadrotorK e ∈
      boxSet (WithLp.toLp 2 ![-201 / 80, -201 / 80]) (WithLp.toLp 2 ![201 / 80, 201 / 80]) := by
  have hb := mem_boxSet_iff.mp (mem_mRPISet_quadrotor_bounds he)
  have h0 : -49 / 20 ≤ e.ofLp 0 ∧ e.ofLp 0 ≤ 49 / 20 := by simpa using hb 0
  have h1 : -3 / 2 ≤ e.ofLp 1 ∧ e.ofLp 1 ≤ 3 / 2 := by simpa using hb 1
  have h2 : -49 / 20 ≤ e.ofLp 2 ∧ e.ofLp 2 ≤ 49 / 20 := by simpa using hb 2
  have h3 : -3 / 2 ≤ e.ofLp 3 ∧ e.ofLp 3 ≤ 3 / 2 := by simpa using hb 3
  rw [mem_boxSet_iff]
  intro i
  fin_cases i <;>
    simp [ofLp_matMulVecEuc, Matrix.mulVec, dotProduct, Fin.sum_univ_four, quadrotorK] <;>
    constructor <;> linarith

/-- State-dependent 2-mode MoGP gating weights for the 4D quadrotor wind disturbance. -/
def quadrotorMoGPWeight (x : EuclideanSpace ℝ (Fin 4)) (_ : Fin 4) : Fin 2 → ℝ :=
  let α : ℝ := (max (-4) (min 18 (x.ofLp 0)) + 4) / 22
  ![α, 1 - α]

/-- Mode-specific local GP predictive means for the 4D quadrotor wind disturbance. -/
def quadrotorMoGPMean (_ : EuclideanSpace ℝ (Fin 4)) (_ : Fin 4) : Fin 2 → ℝ :=
  ![-1 / 5, 1 / 5]

/-- Mode-specific local GP predictive variances for the 4D quadrotor wind disturbance. -/
def quadrotorMoGPVar (_ : EuclideanSpace ℝ (Fin 4)) (_ : Fin 4) : Fin 2 → ℝ :=
  ![1 / 25, 1 / 25]

/-- Nonnegativity of `quadrotorMoGPWeight` across all states and modes. -/
theorem quadrotorMoGPWeight_nonneg (x : EuclideanSpace ℝ (Fin 4)) (τ : Fin 4) (j : Fin 2) :
    0 ≤ quadrotorMoGPWeight x τ j := by
  dsimp [quadrotorMoGPWeight]
  have hmin : (-4 : ℝ) ≤ max (-4) (min 18 (x.ofLp 0)) := le_max_left _ _
  have hmax : max (-4) (min 18 (x.ofLp 0)) ≤ 18 := max_le (by norm_num) (min_le_left _ _)
  fin_cases j <;> simp <;> linarith

/-- Unit simplex normalization of `quadrotorMoGPWeight`. -/
theorem quadrotorMoGPWeight_sum (x : EuclideanSpace ℝ (Fin 4)) (τ : Fin 4) :
    ∑ j : Fin 2, quadrotorMoGPWeight x τ j = 1 := by
  simp [quadrotorMoGPWeight, Fin.sum_univ_two]

/-- Support interval containment of `quadrotorMoGPMean` in
`coordInterval quadrotorW1 quadrotorW2`. -/
theorem quadrotorMoGPMean_mem (x : EuclideanSpace ℝ (Fin 4)) (τ : Fin 4) (j : Fin 2) :
    quadrotorMoGPMean x τ j ∈ coordInterval quadrotorW1 quadrotorW2 τ := by
  rw [mem_coordInterval_iff]
  fin_cases τ <;> fin_cases j <;>
    simp [quadrotorMoGPMean, quadrotorW1, quadrotorW2] <;>
    constructor <;> norm_num

/-- Nonnegativity of `quadrotorMoGPVar` across all states and modes. -/
theorem quadrotorMoGPVar_nonneg (x : EuclideanSpace ℝ (Fin 4)) (τ : Fin 4) (j : Fin 2) :
    0 ≤ quadrotorMoGPVar x τ j := by
  fin_cases j <;> simp [quadrotorMoGPVar]

/-- Bridge connecting `quadrotorMoGPWeight`, `quadrotorMoGPMean`, and `quadrotorMoGPVar` to the
Section III predictive Gaussian mixture measure `mogpPredictiveMeasure` and Section IV.A
ambiguity set `mixtureAmbiguitySet`. -/
theorem quadrotor_mogp_measure_bridge (x : EuclideanSpace ℝ (Fin 4)) (τ : Fin 4) :
    IsProbabilityMeasure (mogpPredictiveMeasure (quadrotorMoGPWeight x τ)
      (quadrotorMoGPMean x τ) (quadrotorMoGPVar x τ)) ∧
    mogpPredictiveMeasure (quadrotorMoGPWeight x τ) (quadrotorMoGPMean x τ)
      (quadrotorMoGPVar x τ) ∈
      mixtureAmbiguitySet (quadrotorMoGPWeight x τ) Set.univ
        (quadrotorMoGPMean x τ) (quadrotorMoGPVar x τ) :=
  ⟨isProbabilityMeasure_mogpPredictiveMeasure (quadrotorMoGPWeight_nonneg x τ)
      (quadrotorMoGPWeight_sum x τ) _ _,
    mogpPredictiveMeasure_mem_mixtureAmbiguitySet_univ (quadrotorMoGPWeight x τ)
      (quadrotorMoGPMean x τ) (quadrotorMoGPVar_nonneg x τ)⟩

/-- Explicit 5-step nominal control sequence steering `quadrotorX0 = [10, 0, 10, 0]ᵀ` to the
origin in $N = 5$ steps. -/
def quadrotorV : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-5 / 2, -5 / 2],
    0,
    0,
    0,
    WithLp.toLp 2 ![5 / 2, 5 / 2]]

/-- Explicit 5-step nominal tube MPC plan `(quadrotorX0, quadrotorV)` for the 4D quadrotor. -/
def quadrotorPlan : MPCPlan 4 2 5 := ⟨quadrotorX0, quadrotorV⟩

private lemma quadrotor_step_ofLp (s s' : EuclideanSpace ℝ (Fin 4))
    (v : EuclideanSpace ℝ (Fin 2))
    (h : ∀ j : Fin 4, (quadrotorA *ᵥ s.ofLp + quadrotorB *ᵥ v.ofLp) j = s'.ofLp j) :
    nominalStep quadrotorA quadrotorB s v = s' := by
  ext j; simpa [nominalStep_def, ofLp_matMulVecEuc] using h j

private lemma quadrotor_rollout_values :
    nominalRollout quadrotorA quadrotorB quadrotorX0 quadrotorV 0 =
      WithLp.toLp 2 ![10, 0, 10, 0] ∧
    nominalRollout quadrotorA quadrotorB quadrotorX0 quadrotorV 1 =
      WithLp.toLp 2 ![35 / 4, -5 / 2, 35 / 4, -5 / 2] ∧
    nominalRollout quadrotorA quadrotorB quadrotorX0 quadrotorV 2 =
      WithLp.toLp 2 ![25 / 4, -5 / 2, 25 / 4, -5 / 2] ∧
    nominalRollout quadrotorA quadrotorB quadrotorX0 quadrotorV 3 =
      WithLp.toLp 2 ![15 / 4, -5 / 2, 15 / 4, -5 / 2] ∧
    nominalRollout quadrotorA quadrotorB quadrotorX0 quadrotorV 4 =
      WithLp.toLp 2 ![5 / 4, -5 / 2, 5 / 4, -5 / 2] ∧
    nominalRollout quadrotorA quadrotorB quadrotorX0 quadrotorV (Fin.last 5) = 0 := by
  have h0 : nominalRollout quadrotorA quadrotorB quadrotorX0 quadrotorV 0 =
      WithLp.toLp 2 ![10, 0, 10, 0] := rfl
  have h1 : nominalRollout quadrotorA quadrotorB quadrotorX0 quadrotorV 1 =
      WithLp.toLp 2 ![35 / 4, -5 / 2, 35 / 4, -5 / 2] := by
    refine (congrArg (fun s ↦ nominalStep quadrotorA quadrotorB s (quadrotorV 0)) h0).trans ?_
    refine quadrotor_step_ofLp _ _ _ fun j ↦ ?_
    fin_cases j <;> simp [quadrotorA, quadrotorB, quadrotorV] <;> norm_num
  have h2 : nominalRollout quadrotorA quadrotorB quadrotorX0 quadrotorV 2 =
      WithLp.toLp 2 ![25 / 4, -5 / 2, 25 / 4, -5 / 2] := by
    refine (congrArg (fun s ↦ nominalStep quadrotorA quadrotorB s (quadrotorV 1)) h1).trans ?_
    refine quadrotor_step_ofLp _ _ _ fun j ↦ ?_
    fin_cases j <;> simp [quadrotorA, quadrotorB, quadrotorV] <;> norm_num
  have h3 : nominalRollout quadrotorA quadrotorB quadrotorX0 quadrotorV 3 =
      WithLp.toLp 2 ![15 / 4, -5 / 2, 15 / 4, -5 / 2] := by
    refine (congrArg (fun s ↦ nominalStep quadrotorA quadrotorB s (quadrotorV 2)) h2).trans ?_
    refine quadrotor_step_ofLp _ _ _ fun j ↦ ?_
    fin_cases j <;> simp [quadrotorA, quadrotorB, quadrotorV] <;> norm_num
  have h4 : nominalRollout quadrotorA quadrotorB quadrotorX0 quadrotorV 4 =
      WithLp.toLp 2 ![5 / 4, -5 / 2, 5 / 4, -5 / 2] := by
    refine (congrArg (fun s ↦ nominalStep quadrotorA quadrotorB s (quadrotorV 3)) h3).trans ?_
    refine quadrotor_step_ofLp _ _ _ fun j ↦ ?_
    fin_cases j <;> simp [quadrotorA, quadrotorB, quadrotorV] <;> norm_num
  have h5 : nominalRollout quadrotorA quadrotorB quadrotorX0 quadrotorV (Fin.last 5) = 0 := by
    refine (congrArg (fun s ↦ nominalStep quadrotorA quadrotorB s (quadrotorV 4)) h4).trans ?_
    refine quadrotor_step_ofLp _ _ _ fun j ↦ ?_
    fin_cases j <;> simp [quadrotorA, quadrotorB, quadrotorV] <;> norm_num
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-- Feasibility of `quadrotorPlan` for both $\mathscr{P}_{MoDR}(x_0)$ and $\mathscr{P}(x_0)$ on
the 4D planar quadrotor system (`main.tex` lines 524–549). -/
theorem quadrotorPlan_isMoDRMPCFeasible :
    IsMoDRMPCFeasible quadrotorA quadrotorB quadrotorK quadrotorX1 quadrotorX2
        (boxSet quadrotorU1 quadrotorU2) quadrotorW1 quadrotorW2 (1 / 5)
        (fun _ _ ↦ 2) quadrotorMoGPWeight quadrotorMoGPMean quadrotorMoGPVar
        (by norm_num) quadrotorX0 quadrotorPlan ∧
      IsMPCFeasible quadrotorA quadrotorB quadrotorK quadrotorX1 quadrotorX2
        (boxSet quadrotorU1 quadrotorU2) quadrotorW1 quadrotorW2 (1 / 5)
        (fun _ _ ↦ 2) quadrotorMoGPWeight quadrotorMoGPMean quadrotorMoGPVar
        (by norm_num) quadrotorX0 quadrotorPlan := by
  have hAK : (quadrotorA + quadrotorB * quadrotorK).IsSchurStable :=
    quadrotorA_add_mul_quadrotorK.symm ▸ quadrotorAK_isSchurStable
  have hw_ne : (boxSet quadrotorW1 quadrotorW2).Nonempty := by
    rw [nonempty_boxSet_iff]
    intro j; fin_cases j <;> norm_num [quadrotorW1, quadrotorW2]
  have hw0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ boxSet quadrotorW1 quadrotorW2 := by
    rw [mem_boxSet_iff]
    intro j; fin_cases j <;> constructor <;> norm_num [quadrotorW1, quadrotorW2]
  have hε : (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set 𝒵 := mRPISet quadrotorA quadrotorB quadrotorK (boxSet quadrotorW1 quadrotorW2)
  have hZ_sub_X : 𝒵 ⊆ boxSet quadrotorX1 quadrotorX2 := by
    intro e he
    have hb := mem_boxSet_iff.mp (mem_mRPISet_quadrotor_bounds he)
    rw [mem_boxSet_iff]; intro j; have hj := hb j
    fin_cases j <;> simp [quadrotorX1, quadrotorX2] at hj ⊢ <;> constructor <;> linarith
  have hKZ_sub_U : matMulVecEuc quadrotorK '' 𝒵 ⊆ boxSet quadrotorU1 quadrotorU2 := by
    rintro _ ⟨e, he, rfl⟩
    have hb := mem_boxSet_iff.mp (quadrotor_k_image_subset_box he)
    rw [mem_boxSet_iff]; intro j; have hj := hb j
    fin_cases j <;> simp [quadrotorU1, quadrotorU2] at hj ⊢ <;> constructor <;> linarith
  have hX_tight_sub :
      boxSet (WithLp.toLp 2 ![-31 / 20, -5 / 2, -31 / 20, -5 / 2])
        (WithLp.toLp 2 ![311 / 20, 5 / 2, 311 / 20, 5 / 2]) ⊆
        pontryaginDiff (boxSet quadrotorX1 quadrotorX2) 𝒵 := by
    intro s hs e he
    have hs_j := mem_boxSet_iff.mp hs
    have he_j := mem_boxSet_iff.mp (mem_mRPISet_quadrotor_bounds he)
    rw [mem_boxSet_iff]; intro j; have h1 := hs_j j; have h2 := he_j j
    fin_cases j <;> simp [PiLp.add_apply, quadrotorX1, quadrotorX2] at h1 h2 ⊢ <;>
      constructor <;> linarith
  have hU_tight_sub :
      boxSet (WithLp.toLp 2 ![-359 / 80, -359 / 80]) (WithLp.toLp 2 ![359 / 80, 359 / 80]) ⊆
        pontryaginDiff (boxSet quadrotorU1 quadrotorU2) (matMulVecEuc quadrotorK '' 𝒵) := by
    rintro v hv _ ⟨e, he, rfl⟩
    have hv_j := mem_boxSet_iff.mp hv
    have he_j := mem_boxSet_iff.mp (quadrotor_k_image_subset_box he)
    rw [mem_boxSet_iff]; intro j; have h1 := hv_j j; have h2 := he_j j
    fin_cases j <;> simp [PiLp.add_apply, quadrotorU1, quadrotorU2] at h1 h2 ⊢ <;>
      constructor <;> linarith
  have hmem4 : ∀ {a₀ a₁ a₂ a₃ l₀ l₁ l₂ l₃ u₀ u₁ u₂ u₃ : ℝ},
      (l₀ ≤ a₀ ∧ a₀ ≤ u₀) → (l₁ ≤ a₁ ∧ a₁ ≤ u₁) →
      (l₂ ≤ a₂ ∧ a₂ ≤ u₂) → (l₃ ≤ a₃ ∧ a₃ ≤ u₃) →
      WithLp.toLp 2 ![a₀, a₁, a₂, a₃] ∈
        boxSet (WithLp.toLp 2 ![l₀, l₁, l₂, l₃]) (WithLp.toLp 2 ![u₀, u₁, u₂, u₃]) := by
    intro a₀ a₁ a₂ a₃ l₀ l₁ l₂ l₃ u₀ u₁ u₂ u₃ h₀ h₁ h₂ h₃
    rw [mem_boxSet_iff]; intro j
    fin_cases j
    · simpa using h₀
    · simpa using h₁
    · simpa using h₂
    · simpa using h₃
  rcases quadrotor_rollout_values with ⟨_, hr1, hr2, hr3, hr4, hr5⟩
  have hmodr : IsMoDRMPCFeasible quadrotorA quadrotorB quadrotorK quadrotorX1 quadrotorX2
      (boxSet quadrotorU1 quadrotorU2) quadrotorW1 quadrotorW2 (1 / 5)
      (fun _ _ ↦ 2) quadrotorMoGPWeight quadrotorMoGPMean quadrotorMoGPVar
      (by norm_num) quadrotorX0 quadrotorPlan := by
    rw [isMoDRMPCFeasible_def]
    dsimp only [quadrotorPlan]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [sub_self]
      exact zero_mem_mRPISet quadrotorA quadrotorB quadrotorK hw0
    · refine mem_socpTightenedBox_of_forall_add_mem_boxSet hw_ne hε
        (quadrotorMoGPWeight_nonneg quadrotorX0) (quadrotorMoGPWeight_sum quadrotorX0)
        (quadrotorMoGPMean_mem quadrotorX0) (quadrotorMoGPVar_nonneg quadrotorX0) ?_
      intro w hw
      rw [oneStepMeanState_def]
      change nominalRollout quadrotorA quadrotorB quadrotorX0 quadrotorV 1 +
        matMulVecEuc (quadrotorA + quadrotorB * quadrotorK) (quadrotorX0 - quadrotorX0) + w ∈
        boxSet quadrotorX1 quadrotorX2
      rw [sub_self, matMulVecEuc_zero, add_zero, hr1]
      have hw_j := mem_boxSet_iff.mp hw
      rw [mem_boxSet_iff]; intro j; have hj := hw_j j
      fin_cases j <;>
        simp [PiLp.add_apply, quadrotorX1, quadrotorX2, quadrotorW1, quadrotorW2] at hj ⊢ <;>
        constructor <;> linarith
    · intro k hk2 hk5
      fin_cases k <;> dsimp only at hk2 hk5 ⊢
      · exact absurd hk2 (by decide)
      · exact absurd hk2 (by decide)
      · change nominalRollout quadrotorA quadrotorB quadrotorX0 quadrotorV 2 ∈ _
        rw [hr2]
        exact hX_tight_sub (hmem4 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
          ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
      · change nominalRollout quadrotorA quadrotorB quadrotorX0 quadrotorV 3 ∈ _
        rw [hr3]
        exact hX_tight_sub (hmem4 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
          ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
      · change nominalRollout quadrotorA quadrotorB quadrotorX0 quadrotorV 4 ∈ _
        rw [hr4]
        exact hX_tight_sub (hmem4 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
          ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
      · exact absurd hk5 (by decide)
    · intro k
      fin_cases k <;>
        · refine hU_tight_sub ?_
          rw [mem_boxSet_iff]; intro j
          fin_cases j <;> simp [quadrotorV] <;> constructor <;> norm_num
    · rw [hr5]
      exact zero_mem_terminalSet quadrotorA quadrotorB quadrotorK hZ_sub_X hKZ_sub_U
  exact ⟨hmodr,
    (isMPCFeasible_iff_isMoDRMPCFeasible quadrotorA quadrotorB quadrotorK quadrotorX1 quadrotorX2
      (boxSet quadrotorU1 quadrotorU2) quadrotorW1 quadrotorW2 hε quadrotorMoGPWeight_nonneg
      quadrotorMoGPWeight_sum quadrotorMoGPMean_mem quadrotorMoGPVar_nonneg
      (by norm_num) quadrotorX0 quadrotorPlan).mpr hmodr⟩

/-- **Joint Non-Vacuity Witness for Theorems 1, 2, and 3 on the 4D Planar Quadrotor (`main.tex`
lines 524–549)**: all standing and theorem-level hypotheses of Theorem 1, Weierstrass attainment,
Theorem 2 (`recursive_feasibility_closedLoop`), and Theorem 3 (`closed_loop_stability`) are
jointly satisfied on the actual 4D planar quadrotor with state-dependent 2-mode MoGP uncertainty,
producing an optimal receding-horizon policy whose closed-loop trajectory under any bounded
wind sequence $w_t \in [-3/5, 3/5]^4$ satisfies recursive feasibility, hard control bounds
$u_t \in [-7, 7]^2$, $x_t - s_{0|t}^* \in \mathcal{Z}$, $\lim_{t \to \infty} s_{0|t}^* = 0$,
$\lim_{t \to \infty} v_{0|t}^* = 0$, and $\lim_{t \to \infty} \mathrm{dist}(x_t, \mathcal{Z}) = 0$.
-/
theorem quadrotor_joint_theorems_witness :
    (0 : EuclideanSpace ℝ (Fin 4)) ∈ interior (boxSet quadrotorX1 quadrotorX2) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (boxSet quadrotorU1 quadrotorU2) ∧
      (0 : EuclideanSpace ℝ (Fin 4)) ∈ interior (boxSet quadrotorW1 quadrotorW2) ∧
      quadrotorQ.PosDef ∧
      quadrotorR.PosDef ∧
      Matrix.IsStabilizingDARE quadrotorA quadrotorB quadrotorQ quadrotorR quadrotorP ∧
      ∃ policy : EuclideanSpace ℝ (Fin 4) → MPCPlan 4 2 5,
        ∀ w : ℕ → EuclideanSpace ℝ (Fin 4),
          (∀ t : ℕ, w t ∈ boxSet quadrotorW1 quadrotorW2) →
          let x := closedLoopTraj quadrotorA quadrotorB quadrotorK (by norm_num) policy
            quadrotorX0 w
          let 𝒵 := mRPISet quadrotorA quadrotorB quadrotorK (boxSet quadrotorW1 quadrotorW2)
          (∀ t : ℕ,
            IsMoDRMPCFeasible quadrotorA quadrotorB quadrotorK quadrotorX1 quadrotorX2
              (boxSet quadrotorU1 quadrotorU2) quadrotorW1 quadrotorW2 (1 / 5)
              (fun _ _ ↦ 2) quadrotorMoGPWeight quadrotorMoGPMean quadrotorMoGPVar
              (by norm_num) (x t) (policy (x t)) ∧
            IsMPCFeasible quadrotorA quadrotorB quadrotorK quadrotorX1 quadrotorX2
              (boxSet quadrotorU1 quadrotorU2) quadrotorW1 quadrotorW2 (1 / 5)
              (fun _ _ ↦ 2) quadrotorMoGPWeight quadrotorMoGPMean quadrotorMoGPVar
              (by norm_num) (x t) (policy (x t)) ∧
            tubeControl quadrotorK (x t) (policy (x t)).1 ((policy (x t)).2 ⟨0, by norm_num⟩) ∈
              boxSet quadrotorU1 quadrotorU2) ∧
          Tendsto (fun t : ℕ ↦ (policy (x t)).1) atTop (𝓝 0) ∧
          Tendsto (fun t : ℕ ↦ (policy (x t)).2 ⟨0, by norm_num⟩) atTop (𝓝 0) ∧
          (∀ t : ℕ, x t - (policy (x t)).1 ∈ 𝒵) ∧
          Tendsto (fun t : ℕ ↦ Metric.infDist (x t) 𝒵) atTop (𝓝 0) := by
  classical
  have hAK : (quadrotorA + quadrotorB * quadrotorK).IsSchurStable :=
    quadrotorA_add_mul_quadrotorK.symm ▸ quadrotorAK_isSchurStable
  have hw_ne : (boxSet quadrotorW1 quadrotorW2).Nonempty := by
    rw [nonempty_boxSet_iff]
    intro j; fin_cases j <;> norm_num [quadrotorW1, quadrotorW2]
  have hU_comp : IsCompact (boxSet quadrotorU1 quadrotorU2) :=
    isCompact_boxSet quadrotorU1 quadrotorU2
  have hε : (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hopt_ex : ∀ x : EuclideanSpace ℝ (Fin 4),
      (∃ plan : MPCPlan 4 2 5, IsMoDRMPCFeasible quadrotorA quadrotorB quadrotorK
        quadrotorX1 quadrotorX2 (boxSet quadrotorU1 quadrotorU2) quadrotorW1 quadrotorW2
        (1 / 5) (fun _ _ ↦ 2) quadrotorMoGPWeight quadrotorMoGPMean quadrotorMoGPVar
        (by norm_num) x plan) →
      ∃ planStar : MPCPlan 4 2 5, IsMoDRMPCFeasible quadrotorA quadrotorB quadrotorK
        quadrotorX1 quadrotorX2 (boxSet quadrotorU1 quadrotorU2) quadrotorW1 quadrotorW2
        (1 / 5) (fun _ _ ↦ 2) quadrotorMoGPWeight quadrotorMoGPMean quadrotorMoGPVar
        (by norm_num) x planStar ∧
        ∀ plan : MPCPlan 4 2 5, IsMoDRMPCFeasible quadrotorA quadrotorB quadrotorK
          quadrotorX1 quadrotorX2 (boxSet quadrotorU1 quadrotorU2) quadrotorW1 quadrotorW2
          (1 / 5) (fun _ _ ↦ 2) quadrotorMoGPWeight quadrotorMoGPMean quadrotorMoGPVar
          (by norm_num) x plan →
          mpcCost quadrotorA quadrotorB quadrotorQ quadrotorR quadrotorP planStar.1 planStar.2 ≤
            mpcCost quadrotorA quadrotorB quadrotorQ quadrotorR quadrotorP plan.1 plan.2 :=
    fun x hx ↦ exists_optimal_modrMPC quadrotorA quadrotorB quadrotorK quadrotorQ quadrotorR
      quadrotorP quadrotorX1 quadrotorX2 hAK hw_ne hU_comp (1 / 5)
      (fun _ _ ↦ 2) quadrotorMoGPWeight quadrotorMoGPMean quadrotorMoGPVar (by norm_num) x hx
  let policy : EuclideanSpace ℝ (Fin 4) → MPCPlan 4 2 5 := fun x ↦
    if hx : ∃ plan : MPCPlan 4 2 5, IsMoDRMPCFeasible quadrotorA quadrotorB quadrotorK
        quadrotorX1 quadrotorX2 (boxSet quadrotorU1 quadrotorU2) quadrotorW1 quadrotorW2
        (1 / 5) (fun _ _ ↦ 2) quadrotorMoGPWeight quadrotorMoGPMean quadrotorMoGPVar
        (by norm_num) x plan then
      (hopt_ex x hx).choose
    else
      quadrotorPlan
  have hpolicy_opt : ∀ x : EuclideanSpace ℝ (Fin 4),
      (∃ plan : MPCPlan 4 2 5, IsMoDRMPCFeasible quadrotorA quadrotorB quadrotorK
        quadrotorX1 quadrotorX2 (boxSet quadrotorU1 quadrotorU2) quadrotorW1 quadrotorW2
        (1 / 5) (fun _ _ ↦ 2) quadrotorMoGPWeight quadrotorMoGPMean quadrotorMoGPVar
        (by norm_num) x plan) →
      IsMoDRMPCFeasible quadrotorA quadrotorB quadrotorK quadrotorX1 quadrotorX2
        (boxSet quadrotorU1 quadrotorU2) quadrotorW1 quadrotorW2 (1 / 5)
        (fun _ _ ↦ 2) quadrotorMoGPWeight quadrotorMoGPMean quadrotorMoGPVar
        (by norm_num) x (policy x) ∧
        ∀ plan : MPCPlan 4 2 5, IsMoDRMPCFeasible quadrotorA quadrotorB quadrotorK
          quadrotorX1 quadrotorX2 (boxSet quadrotorU1 quadrotorU2) quadrotorW1 quadrotorW2
          (1 / 5) (fun _ _ ↦ 2) quadrotorMoGPWeight quadrotorMoGPMean quadrotorMoGPVar
          (by norm_num) x plan →
          mpcCost quadrotorA quadrotorB quadrotorQ quadrotorR quadrotorP
              (policy x).1 (policy x).2 ≤
            mpcCost quadrotorA quadrotorB quadrotorQ quadrotorR quadrotorP plan.1 plan.2 := by
    intro x hx
    dsimp [policy]
    rw [dite_eq_left hx]
    exact (hopt_ex x hx).choose_spec
  have hx₀ : ∃ plan : MPCPlan 4 2 5, IsMoDRMPCFeasible quadrotorA quadrotorB quadrotorK
      quadrotorX1 quadrotorX2 (boxSet quadrotorU1 quadrotorU2) quadrotorW1 quadrotorW2
      (1 / 5) (fun _ _ ↦ 2) quadrotorMoGPWeight quadrotorMoGPMean quadrotorMoGPVar
      (by norm_num) quadrotorX0 plan :=
    ⟨quadrotorPlan, quadrotorPlan_isMoDRMPCFeasible.1⟩
  refine ⟨?_, ?_, ?_, quadrotorQ_posDef, quadrotorR_posDef, quadrotor_isStabilizingDARE,
    policy, fun w hw ↦ ?_⟩
  · rw [zero_mem_interior_boxSet_iff]
    intro j; fin_cases j <;> constructor <;> norm_num [quadrotorX1, quadrotorX2]
  · rw [zero_mem_interior_boxSet_iff]
    intro j; fin_cases j <;> constructor <;> norm_num [quadrotorU1, quadrotorU2]
  · rw [zero_mem_interior_boxSet_iff]
    intro j; fin_cases j <;> constructor <;> norm_num [quadrotorW1, quadrotorW2]
  · intro x 𝒵
    have hrec := recursive_feasibility_closedLoop hε hw_ne hAK
      quadrotorMoGPWeight_nonneg quadrotorMoGPWeight_sum quadrotorMoGPMean_mem
      quadrotorMoGPVar_nonneg (by norm_num) policy (fun z hz ↦ (hpolicy_opt z hz).1) hx₀ hw
    have hstab := closed_loop_stability hε hw_ne quadrotorQ_posDef quadrotorR_posDef
      quadrotor_isStabilizingDARE quadrotorK_eq_neg_lqrGain
      quadrotorMoGPWeight_nonneg quadrotorMoGPWeight_sum quadrotorMoGPMean_mem
      quadrotorMoGPVar_nonneg (by norm_num) policy hpolicy_opt hx₀ hw
    refine ⟨fun t ↦ ?_, hstab.1, hstab.2.1, hstab.2.2.1, hstab.2.2.2⟩
    refine ⟨(hrec t).1, ?_, (hrec t).2⟩
    exact (isMPCFeasible_iff_isMoDRMPCFeasible quadrotorA quadrotorB quadrotorK
      quadrotorX1 quadrotorX2 (boxSet quadrotorU1 quadrotorU2) quadrotorW1 quadrotorW2 hε
      quadrotorMoGPWeight_nonneg quadrotorMoGPWeight_sum quadrotorMoGPMean_mem
      quadrotorMoGPVar_nonneg (by norm_num) (x t) (policy (x t))).mpr (hrec t).1

end QuadrotorCaseStudy

/-! ### 3. Section V: Counterexample to Reversed Telescoping Inequality (`main.tex` line 493) -/

section TelescopingCounterexample

/-- Counterexample state matrix $A = [1]$. -/
def ceA : Matrix (Fin 1) (Fin 1) ℝ := 1
/-- Counterexample input matrix $B = [1]$. -/
def ceB : Matrix (Fin 1) (Fin 1) ℝ := 1
/-- Counterexample state weight $Q = [1]$. -/
def ceQ : Matrix (Fin 1) (Fin 1) ℝ := 1
/-- Counterexample input weight $R = [2]$. -/
def ceR : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
/-- Counterexample DARE terminal weight $P = [2]$. -/
def ceP : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
/-- Counterexample LQR feedback gain $K = [-1/2]$. -/
def ceK : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![-1 / 2]]
/-- Counterexample lower state box bound $[-4]$. -/
def ceX1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-4]
/-- Counterexample upper state box bound $[4]$. -/
def ceX2 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![4]
/-- Counterexample lower input box bound $[-4]$. -/
def ceU1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-4]
/-- Counterexample upper input box bound $[4]$. -/
def ceU2 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![4]
/-- Counterexample lower disturbance support bound $[-1/2]$. -/
def ceW1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1 / 2]
/-- Counterexample upper disturbance support bound $[1/2]$. -/
def ceW2 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
/-- Counterexample initial state $x_0 = [2]$. -/
def ceX0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]

/-- Counterexample disturbance realization $w_0 = [-1/2]$, $w_{t+1} = 0$. -/
def ceW : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => WithLp.toLp 2 ![-1 / 2]
  | _ + 1 => 0

/-- Counterexample 2-mode MoGP gating weights. -/
def ceWeight (_ : EuclideanSpace ℝ (Fin 1)) (_ : Fin 1) : Fin 2 → ℝ := ![1 / 2, 1 / 2]
/-- Counterexample 2-mode MoGP predictive means. -/
def ceMean (_ : EuclideanSpace ℝ (Fin 1)) (_ : Fin 1) : Fin 2 → ℝ := ![-1 / 4, 1 / 4]
/-- Counterexample 2-mode MoGP predictive variances. -/
def ceVar (_ : EuclideanSpace ℝ (Fin 1)) (_ : Fin 1) : Fin 2 → ℝ := ![1 / 16, 1 / 16]

private lemma ceA_add_mul_ceK : ceA + ceB * ceK = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j
  simp [ceA, ceB, ceK]; norm_num

private lemma ceA_add_mul_ceK_pow (k : ℕ) :
    (ceA + ceB * ceK) ^ k = (1 / 2 : ℝ) ^ k • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [ceA_add_mul_ceK, smul_pow, one_pow]

private lemma ceAK_isSchurStable : (ceA + ceB * ceK).IsSchurStable := by
  rw [Matrix.isSchurStable_iff]
  have h1 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k • (1 : Matrix (Fin 1) (Fin 1) ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)
  simpa [ceA_add_mul_ceK_pow] using h1

private lemma ceR_posDef : ceR.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i; fin_cases j; rfl
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, ceR,
      Matrix.of_apply, Matrix.cons_val_zero]
    have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
    have hsq : 0 < v 0 ^ 2 := sq_pos_of_ne_zero hv0
    nlinarith

private lemma ce_lqrControlHessian_inv :
    (Matrix.lqrControlHessian ceB ceR ceP)⁻¹ = Matrix.of ![![1 / 4]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i; fin_cases j
  simp [Matrix.lqrControlHessian_def, Matrix.mul_apply, ceB, ceR, ceP]; norm_num

private lemma ceK_eq_neg_lqrGain : ceK = -Matrix.lqrGain ceA ceB ceR ceP := by
  ext i j; fin_cases i; fin_cases j
  rw [Matrix.lqrGain_def, ce_lqrControlHessian_inv]
  simp [ceA, ceB, ceP, ceK]; norm_num

private lemma ce_isStabilizingDARE : Matrix.IsStabilizingDARE ceA ceB ceQ ceR ceP := by
  rw [Matrix.isStabilizingDARE_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i; fin_cases j; rfl
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, ceP,
        Matrix.of_apply, Matrix.cons_val_zero]
      nlinarith [sq_nonneg (v 0)]
  · ext i j; fin_cases i; fin_cases j
    rw [Matrix.riccatiStep_def, ce_lqrControlHessian_inv]
    simp [ceA, ceB, ceQ, ceP]; norm_num
  · have heq : ceA - ceB * Matrix.lqrGain ceA ceB ceR ceP = ceA + ceB * ceK := by
      rw [ceK_eq_neg_lqrGain, Matrix.mul_neg, sub_eq_add_neg]
    rw [heq]
    exact ceAK_isSchurStable

private lemma ce_mem_mRPISet_le_one {e : EuclideanSpace ℝ (Fin 1)}
    (he : e ∈ mRPISet ceA ceB ceK (boxSet ceW1 ceW2)) :
    |e.ofLp 0| ≤ 1 := by
  rw [mRPISet_def] at he
  obtain ⟨w, hw, rfl⟩ := he
  have hsumm := summable_pow_matMulVecEuc_of_isCompact ceAK_isSchurStable
    (isCompact_boxSet ceW1 ceW2) hw
  have hmap : (∑' k : ℕ, matMulVecEuc ((ceA + ceB * ceK) ^ k) (w k)).ofLp 0 =
      ∑' k : ℕ, (matMulVecEuc ((ceA + ceB * ceK) ^ k) (w k)).ofLp 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).map_tsum hsumm
  rw [hmap]
  have hterm : ∀ k : ℕ,
      (matMulVecEuc ((ceA + ceB * ceK) ^ k) (w k)).ofLp 0 =
        (1 / 2 : ℝ) ^ k * (w k).ofLp 0 := fun k ↦ by
    simp [ceA_add_mul_ceK_pow, Matrix.mulVec, dotProduct]
  simp_rw [hterm]
  have hw_abs : ∀ k : ℕ, |(w k).ofLp 0| ≤ 1 / 2 := fun k ↦ by
    have hk : -1 / 2 ≤ (w k).ofLp 0 ∧ (w k).ofLp 0 ≤ 1 / 2 := by
      simpa [ceW1, ceW2] using mem_boxSet_iff.mp (hw k) 0
    rw [abs_le]; constructor <;> linarith
  have hs_geom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2)
  have hle_k : ∀ k : ℕ, |(1 / 2 : ℝ) ^ k * (w k).ofLp 0| ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
    fun k ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have := hw_abs k
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  have hsumm_sc : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (w k).ofLp 0) :=
    Summable.of_norm_bounded hs_geom fun k ↦ by simpa [Real.norm_eq_abs] using hle_k k
  have hnorm : |∑' k : ℕ, (1 / 2 : ℝ) ^ k * (w k).ofLp 0| ≤
      ∑' k : ℕ, |(1 / 2 : ℝ) ^ k * (w k).ofLp 0| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumm_sc.norm
  calc |∑' k : ℕ, (1 / 2 : ℝ) ^ k * (w k).ofLp 0|
      ≤ ∑' k : ℕ, |(1 / 2 : ℝ) ^ k * (w k).ofLp 0| := hnorm
    _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := hsumm_sc.abs.tsum_le_tsum hle_k hs_geom
    _ = 1 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num

private lemma ce_one_mem_mRPISet :
    (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ∈
      mRPISet ceA ceB ceK (boxSet ceW1 ceW2) := by
  refine ⟨fun _ ↦ WithLp.toLp 2 ![1 / 2], fun _ ↦ ?_, ?_⟩
  · rw [mem_boxSet_iff]; intro j; fin_cases j; constructor <;> norm_num [ceW1, ceW2]
  · have hsumm := summable_pow_matMulVecEuc_of_isCompact ceAK_isSchurStable
      (isCompact_boxSet ceW1 ceW2) (w := fun _ ↦ WithLp.toLp 2 ![1 / 2]) fun _ ↦ by
        rw [mem_boxSet_iff]; intro j; fin_cases j; constructor <;> norm_num [ceW1, ceW2]
    ext j; fin_cases j
    change (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)).ofLp 0 =
      (∑' k : ℕ, matMulVecEuc ((ceA + ceB * ceK) ^ k) (WithLp.toLp 2 ![1 / 2])).ofLp 0
    have hmap : (∑' k : ℕ, matMulVecEuc ((ceA + ceB * ceK) ^ k)
        (WithLp.toLp 2 ![1 / 2])).ofLp 0 =
        ∑' k : ℕ, (matMulVecEuc ((ceA + ceB * ceK) ^ k) (WithLp.toLp 2 ![1 / 2])).ofLp 0 :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).map_tsum hsumm
    rw [hmap]
    have hterm : ∀ k : ℕ,
        (matMulVecEuc ((ceA + ceB * ceK) ^ k) (WithLp.toLp 2 ![1 / 2])).ofLp 0 =
          (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := fun k ↦ by
      simp [ceA_add_mul_ceK_pow, Matrix.mulVec, dotProduct]; ring
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    simp
    norm_num

private lemma ce_pow_half_mem_mRPISet (t : ℕ) (ht : 1 ≤ t) :
    (WithLp.toLp 2 ![(1 / 2 : ℝ) ^ t] : EuclideanSpace ℝ (Fin 1)) ∈
      mRPISet ceA ceB ceK (boxSet ceW1 ceW2) := by
  let w_seq : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ if k = 0 then WithLp.toLp 2 ![(1 / 2 : ℝ) ^ t] else 0
  refine ⟨w_seq, fun k ↦ ?_, ?_⟩
  · dsimp [w_seq]
    split_ifs
    · rw [mem_boxSet_iff]; intro j; fin_cases j
      have hle : (2 ^ t : ℝ)⁻¹ ≤ 1 / 2 := by
        simpa using pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) ht
      have hnn : 0 ≤ (2 ^ t : ℝ)⁻¹ := by positivity
      simp [ceW1, ceW2]
      constructor <;> linarith
    · rw [mem_boxSet_iff]; intro j; fin_cases j; constructor <;> norm_num [ceW1, ceW2]
  · rw [tsum_eq_single 0]
    · simp [w_seq]
    · intro k hk
      simp [w_seq, hk]

private lemma ce_mpcCost_expand (plan : MPCPlan 1 1 2) :
    let s₀ := plan.1.ofLp 0
    let v₀ := (plan.2 0).ofLp 0
    let v₁ := (plan.2 1).ofLp 0
    mpcCost ceA ceB ceQ ceR ceP plan.1 plan.2 =
      2 * s₀ ^ 2 + 4 * (v₀ + (1 / 2) * s₀) ^ 2 + 4 * (v₁ + (1 / 2) * (s₀ + v₀)) ^ 2 := by
  intro s₀ v₀ v₁
  have hr0 : nominalRollout ceA ceB plan.1 plan.2 0 = plan.1 := rfl
  have hr1 : nominalRollout ceA ceB plan.1 plan.2 1 = WithLp.toLp 2 ![s₀ + v₀] := by
    change nominalStep ceA ceB (nominalRollout ceA ceB plan.1 plan.2 0) (plan.2 0) = _
    rw [hr0, nominalStep_def, matMulVecEuc_def, matMulVecEuc_def]
    ext j; fin_cases j
    simp [ceA, ceB, s₀, v₀]
  have hr2 : nominalRollout ceA ceB plan.1 plan.2 (Fin.last 2) =
      WithLp.toLp 2 ![s₀ + v₀ + v₁] := by
    change nominalStep ceA ceB (nominalRollout ceA ceB plan.1 plan.2 1) (plan.2 1) = _
    rw [hr1, nominalStep_def, matMulVecEuc_def, matMulVecEuc_def]
    ext j; fin_cases j
    simp [ceA, ceB, v₁]
  rw [mpcCost_def, Fin.sum_univ_two]
  change (quadForm ceQ (nominalRollout ceA ceB plan.1 plan.2 0) + quadForm ceR (plan.2 0)) +
      (quadForm ceQ (nominalRollout ceA ceB plan.1 plan.2 1) + quadForm ceR (plan.2 1)) +
      quadForm ceP (nominalRollout ceA ceB plan.1 plan.2 (Fin.last 2)) = _
  rw [hr0, hr1, hr2]
  simp only [quadForm_def, Matrix.mulVec, dotProduct, Fin.sum_univ_one, ceQ, ceR, ceP,
    Matrix.of_apply, Matrix.one_apply, ↓reduceIte, one_mul, Matrix.cons_val_zero]
  dsimp [s₀, v₀, v₁]
  ring

private lemma ce_mpcCost_le_zero_imp (plan : MPCPlan 1 1 2)
    (h : mpcCost ceA ceB ceQ ceR ceP plan.1 plan.2 ≤ 0) :
    plan.1.ofLp 0 = 0 ∧ (plan.2 0).ofLp 0 = 0 := by
  have hexp := ce_mpcCost_expand plan
  dsimp only at hexp
  have hs₀ : plan.1.ofLp 0 = 0 := by
    nlinarith [sq_nonneg (plan.1.ofLp 0),
      sq_nonneg ((plan.2 0).ofLp 0 + (1 / 2) * plan.1.ofLp 0),
      sq_nonneg ((plan.2 1).ofLp 0 + (1 / 2) * (plan.1.ofLp 0 + (plan.2 0).ofLp 0))]
  have hv₀ : (plan.2 0).ofLp 0 = 0 := by
    nlinarith [sq_nonneg ((plan.2 0).ofLp 0 + (1 / 2) * plan.1.ofLp 0),
      sq_nonneg ((plan.2 1).ofLp 0 + (1 / 2) * (plan.1.ofLp 0 + (plan.2 0).ofLp 0))]
  exact ⟨hs₀, hv₀⟩

private lemma ce_actualStep_ofLp (s s_hat v w : EuclideanSpace ℝ (Fin 1)) :
    (actualStep ceA ceB s (tubeControl ceK s s_hat v) w).ofLp 0 =
      s.ofLp 0 + ((-1 / 2) * (s.ofLp 0 - s_hat.ofLp 0) + v.ofLp 0) + w.ofLp 0 := by
  simp only [actualStep_def, tubeControl_def, PiLp.add_apply, PiLp.sub_apply,
    ofLp_matMulVecEuc, Matrix.mulVec, dotProduct, Fin.sum_univ_one, ceA, ceB, ceK,
    Matrix.of_apply, Matrix.one_apply, ↓reduceIte, one_mul, Matrix.cons_val_zero]

private lemma ce_t0_plan_feasible :
    let plan₀ : MPCPlan 1 1 2 :=
      ⟨WithLp.toLp 2 ![1], ![WithLp.toLp 2 ![-1 / 2], WithLp.toLp 2 ![-1 / 4]]⟩
    IsMoDRMPCFeasible ceA ceB ceK ceX1 ceX2 (boxSet ceU1 ceU2) ceW1 ceW2 (1 / 2)
      (fun _ _ ↦ 2) ceWeight ceMean ceVar (by norm_num) ceX0 plan₀ := by
  intro plan₀
  have hw_ne : (boxSet ceW1 ceW2).Nonempty := ⟨0, by
    rw [mem_boxSet_iff]; intro j; fin_cases j; constructor <;> norm_num [ceW1, ceW2]⟩
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hγ : ∀ (x : EuclideanSpace ℝ (Fin 1)) (τ : Fin 1) (j : Fin 2), 0 ≤ ceWeight x τ j :=
    fun _ _ j ↦ by fin_cases j <;> norm_num [ceWeight]
  have hγ_sum : ∀ (x : EuclideanSpace ℝ (Fin 1)) (τ : Fin 1), ∑ j : Fin 2, ceWeight x τ j = 1 :=
    fun _ _ ↦ by simp [ceWeight, Fin.sum_univ_two]; norm_num
  have hμ : ∀ (x : EuclideanSpace ℝ (Fin 1)) (τ : Fin 1) (j : Fin 2),
      ceMean x τ j ∈ coordInterval ceW1 ceW2 τ := fun _ τ j ↦ by
    fin_cases τ; fin_cases j <;> simp [ceMean, ceW1, ceW2] <;> norm_num
  have hsigma : ∀ (x : EuclideanSpace ℝ (Fin 1)) (τ : Fin 1) (j : Fin 2), 0 ≤ ceVar x τ j :=
    fun _ _ j ↦ by fin_cases j <;> norm_num [ceVar]
  set 𝒵 := mRPISet ceA ceB ceK (boxSet ceW1 ceW2)
  have hU_tight : ∀ v : EuclideanSpace ℝ (Fin 1), |v.ofLp 0| ≤ 7 / 2 →
      v ∈ pontryaginDiff (boxSet ceU1 ceU2) (matMulVecEuc ceK '' 𝒵) := by
    rintro v hv _ ⟨e, he, rfl⟩
    have he1 := abs_le.mp (ce_mem_mRPISet_le_one he)
    have hv1 := abs_le.mp hv
    rw [mem_boxSet_iff]; intro j; fin_cases j
    simp [PiLp.add_apply, ofLp_matMulVecEuc, Matrix.mulVec, dotProduct, ceK, ceU1, ceU2]
    constructor <;> linarith
  have hr1 : nominalRollout ceA ceB plan₀.1 plan₀.2 1 = WithLp.toLp 2 ![1 / 2] := by
    change nominalStep ceA ceB plan₀.1 (plan₀.2 0) = _
    rw [nominalStep_def, matMulVecEuc_def, matMulVecEuc_def]
    ext j; fin_cases j
    simp [ceA, ceB, plan₀]; norm_num
  have hr2 : nominalRollout ceA ceB plan₀.1 plan₀.2 (Fin.last 2) = WithLp.toLp 2 ![1 / 4] := by
    change nominalStep ceA ceB (nominalRollout ceA ceB plan₀.1 plan₀.2 1) (plan₀.2 1) = _
    rw [hr1, nominalStep_def, matMulVecEuc_def, matMulVecEuc_def]
    ext j; fin_cases j
    simp [ceA, ceB, plan₀]; norm_num
  rw [isMoDRMPCFeasible_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hdiff : ceX0 - plan₀.1 = WithLp.toLp 2 ![1] := by
      ext j; fin_cases j; simp [ceX0, plan₀]; norm_num
    rw [hdiff]
    exact ce_one_mem_mRPISet
  · refine mem_socpTightenedBox_of_forall_add_mem_boxSet hw_ne hε
      (hγ ceX0) (hγ_sum ceX0) (hμ ceX0) (hsigma ceX0) ?_
    intro w hw
    have hw_j : -1 / 2 ≤ w.ofLp 0 ∧ w.ofLp 0 ≤ 1 / 2 := by
      simpa [ceW1, ceW2] using mem_boxSet_iff.mp hw 0
    rw [oneStepMeanState_def]
    change nominalRollout ceA ceB plan₀.1 plan₀.2 1 +
      matMulVecEuc (ceA + ceB * ceK) (ceX0 - plan₀.1) + w ∈ boxSet ceX1 ceX2
    rw [hr1]
    rw [mem_boxSet_iff]; intro j; fin_cases j
    simp [PiLp.add_apply, ofLp_matMulVecEuc, ceA_add_mul_ceK, Matrix.mulVec, dotProduct,
      ceX0, ceX1, ceX2, plan₀]
    constructor <;> linarith
  · intro k hk2 hkN
    fin_cases k
    · exact absurd hk2 (by decide)
    · exact absurd hk2 (by decide)
    · exact absurd hkN (by decide)
  · intro k
    fin_cases k
    · exact hU_tight _ (by simp [plan₀]; norm_num)
    · exact hU_tight _ (by simp [plan₀]; norm_num)
  · rw [hr2]
    intro i
    have hpow : matMulVecEuc ((ceA + ceB * ceK) ^ i) (WithLp.toLp 2 ![1 / 4]) =
        WithLp.toLp 2 ![(1 / 2 : ℝ) ^ i * (1 / 4)] := by
      ext j; fin_cases j
      simp [ceA_add_mul_ceK_pow, Matrix.mulVec, dotProduct]
    have hpow_le : (2 ^ i : ℝ)⁻¹ * 4⁻¹ ≤ 1 / 4 := by
      have h1 : (2 ^ i : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      linarith
    have hpow_nn : 0 ≤ (2 ^ i : ℝ)⁻¹ * 4⁻¹ := by positivity
    rw [hpow]
    refine ⟨?_, ?_⟩
    · intro e he
      have he1 := abs_le.mp (ce_mem_mRPISet_le_one he)
      rw [mem_boxSet_iff]; intro j; fin_cases j
      simp [PiLp.add_apply, ceX1, ceX2]
      constructor <;> linarith
    · refine hU_tight _ ?_
      rw [abs_le]
      simp [ofLp_matMulVecEuc, Matrix.mulVec, dotProduct, ceK]
      constructor <;> linarith

private lemma ce_zero_plan_feasible {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ mRPISet ceA ceB ceK (boxSet ceW1 ceW2)) :
    IsMoDRMPCFeasible ceA ceB ceK ceX1 ceX2 (boxSet ceU1 ceU2) ceW1 ceW2 (1 / 2)
      (fun _ _ ↦ 2) ceWeight ceMean ceVar (by norm_num) x (⟨0, 0⟩ : MPCPlan 1 1 2) := by
  have hw_ne : (boxSet ceW1 ceW2).Nonempty := ⟨0, by
    rw [mem_boxSet_iff]; intro j; fin_cases j; constructor <;> norm_num [ceW1, ceW2]⟩
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hγ : ∀ (z : EuclideanSpace ℝ (Fin 1)) (τ : Fin 1) (j : Fin 2), 0 ≤ ceWeight z τ j :=
    fun _ _ j ↦ by fin_cases j <;> norm_num [ceWeight]
  have hγ_sum : ∀ (z : EuclideanSpace ℝ (Fin 1)) (τ : Fin 1), ∑ j : Fin 2, ceWeight z τ j = 1 :=
    fun _ _ ↦ by simp [ceWeight, Fin.sum_univ_two]; norm_num
  have hμ : ∀ (z : EuclideanSpace ℝ (Fin 1)) (τ : Fin 1) (j : Fin 2),
      ceMean z τ j ∈ coordInterval ceW1 ceW2 τ := fun _ τ j ↦ by
    fin_cases τ; fin_cases j <;> simp [ceMean, ceW1, ceW2] <;> norm_num
  have hsigma : ∀ (z : EuclideanSpace ℝ (Fin 1)) (τ : Fin 1) (j : Fin 2), 0 ≤ ceVar z τ j :=
    fun _ _ j ↦ by fin_cases j <;> norm_num [ceVar]
  set 𝒵 := mRPISet ceA ceB ceK (boxSet ceW1 ceW2)
  have hZ_sub_X : 𝒵 ⊆ boxSet ceX1 ceX2 := fun e he ↦ by
    have he1 := abs_le.mp (ce_mem_mRPISet_le_one he)
    rw [mem_boxSet_iff]; intro j; fin_cases j
    simp [ceX1, ceX2]; constructor <;> linarith
  have hKZ_sub_U : matMulVecEuc ceK '' 𝒵 ⊆ boxSet ceU1 ceU2 := by
    rintro _ ⟨e, he, rfl⟩
    have he1 := abs_le.mp (ce_mem_mRPISet_le_one he)
    rw [mem_boxSet_iff]; intro j; fin_cases j
    simp [ofLp_matMulVecEuc, Matrix.mulVec, dotProduct, ceK, ceU1, ceU2]
    constructor <;> linarith
  have hr1 : nominalRollout ceA ceB (0 : EuclideanSpace ℝ (Fin 1))
      (0 : Fin 2 → EuclideanSpace ℝ (Fin 1)) 1 = 0 := by
    change nominalStep ceA ceB 0 0 = 0
    rw [nominalStep_def, matMulVecEuc_zero, matMulVecEuc_zero, add_zero]
  have hr2 : nominalRollout ceA ceB (0 : EuclideanSpace ℝ (Fin 1))
      (0 : Fin 2 → EuclideanSpace ℝ (Fin 1)) (Fin.last 2) = 0 := by
    change nominalStep ceA ceB (nominalRollout ceA ceB (0 : EuclideanSpace ℝ (Fin 1))
      (0 : Fin 2 → EuclideanSpace ℝ (Fin 1)) 1) 0 = 0
    rw [hr1, nominalStep_def, matMulVecEuc_zero, matMulVecEuc_zero, add_zero]
  rw [isMoDRMPCFeasible_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using hx
  · refine mem_socpTightenedBox_of_forall_add_mem_boxSet hw_ne hε
      (hγ x) (hγ_sum x) (hμ x) (hsigma x) ?_
    intro w hw
    have hx1 := abs_le.mp (ce_mem_mRPISet_le_one hx)
    have hw1 : -1 / 2 ≤ w.ofLp 0 ∧ w.ofLp 0 ≤ 1 / 2 := by
      simpa [ceW1, ceW2] using mem_boxSet_iff.mp hw 0
    rw [oneStepMeanState_def]
    change nominalRollout ceA ceB (0 : EuclideanSpace ℝ (Fin 1))
      (0 : Fin 2 → EuclideanSpace ℝ (Fin 1)) 1 +
      matMulVecEuc (ceA + ceB * ceK) (x - 0) + w ∈ boxSet ceX1 ceX2
    rw [hr1, sub_zero, zero_add]
    rw [mem_boxSet_iff]; intro j; fin_cases j
    simp [PiLp.add_apply, ofLp_matMulVecEuc, ceA_add_mul_ceK, Matrix.mulVec, dotProduct,
      ceX1, ceX2]
    constructor <;> linarith
  · intro k hk2 hkN
    fin_cases k
    · exact absurd hk2 (by decide)
    · exact absurd hk2 (by decide)
    · exact absurd hkN (by decide)
  · intro k
    exact zero_mem_pontryaginDiff_iff.mpr hKZ_sub_U
  · rw [hr2]
    exact zero_mem_terminalSet ceA ceB ceK hZ_sub_X hKZ_sub_U

/-- **Formal Counterexample to the Reversed Telescoping Inequality in the Proof of Theorem 3
(`main.tex` line 493)**: on a controllable, stabilizable 1D LTI system ($A = 1, B = 1, Q = 1,
R = 2, P = 2, K = -1/2, N = 2$) with compact boxes containing $0$ in their interiors
($\mathbb{X} = [-4, 4], \mathbb{U} = [-4, 4], \mathbb{W} = [-1/2, 1/2]$), non-degenerate 2-mode
MoGP uncertainty ($\varepsilon = 1/2$), initial state $x_0 = 2$, and bounded disturbance
$w_0 = -1/2, w_{t \ge 1} = 0$, every optimal receding-horizon policy satisfies $J_0^* = 2$ and
$J_t^* = 0$ for all $t \ge 1$ (so $\lim_{t \to \infty} J_t^* = J_\infty^* = 0$ and
$J_0^* - J_\infty^* = 2$), while $\sum_{t=0}^\infty (\|s_{0|t}^*\|_Q^2 + \|v_{0|t}^*\|_R^2)
= 3/2$. Thus $J_0^* - J_\infty^* \le \sum_{t=0}^\infty (\|s_{0|t}^*\|_Q^2 + \|v_{0|t}^*\|_R^2)$
is false ($2 \not\le 3/2$), whereas the corrected inequality
$\sum_{t=0}^\infty (\|s_{0|t}^*\|_Q^2 + \|v_{0|t}^*\|_R^2) \le J_0^* - J_\infty^*$ holds. -/
theorem telescopingCounterexample_refutes_paper_inequality
    (policy : EuclideanSpace ℝ (Fin 1) → MPCPlan 1 1 2)
    (hpolicy_opt : ∀ x : EuclideanSpace ℝ (Fin 1),
      (∃ plan : MPCPlan 1 1 2, IsMoDRMPCFeasible ceA ceB ceK ceX1 ceX2 (boxSet ceU1 ceU2)
        ceW1 ceW2 (1 / 2) (fun _ _ ↦ 2) ceWeight ceMean ceVar (by norm_num) x plan) →
      IsMoDRMPCFeasible ceA ceB ceK ceX1 ceX2 (boxSet ceU1 ceU2) ceW1 ceW2 (1 / 2)
        (fun _ _ ↦ 2) ceWeight ceMean ceVar (by norm_num) x (policy x) ∧
        ∀ plan : MPCPlan 1 1 2, IsMoDRMPCFeasible ceA ceB ceK ceX1 ceX2 (boxSet ceU1 ceU2)
          ceW1 ceW2 (1 / 2) (fun _ _ ↦ 2) ceWeight ceMean ceVar (by norm_num) x plan →
          mpcCost ceA ceB ceQ ceR ceP (policy x).1 (policy x).2 ≤
            mpcCost ceA ceB ceQ ceR ceP plan.1 plan.2) :
    let x := closedLoopTraj ceA ceB ceK (by norm_num) policy ceX0 ceW
    let J := fun t : ℕ ↦ mpcCost ceA ceB ceQ ceR ceP (policy (x t)).1 (policy (x t)).2
    let stage := fun t : ℕ ↦
      quadForm ceQ (policy (x t)).1 + quadForm ceR ((policy (x t)).2 ⟨0, by norm_num⟩)
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (boxSet ceX1 ceX2) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (boxSet ceU1 ceU2) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (boxSet ceW1 ceW2) ∧
      Matrix.IsStabilizingDARE ceA ceB ceQ ceR ceP ∧
      (∀ t : ℕ, ceW t ∈ boxSet ceW1 ceW2) ∧
      J 0 = 2 ∧
      Tendsto J atTop (𝓝 0) ∧
      HasSum stage (3 / 2) ∧
      ¬ (J 0 - 0 ≤ ∑' t : ℕ, stage t) ∧
      (∑' t : ℕ, stage t) ≤ J 0 - 0 := by
  intro x J stage
  have hw_all : ∀ t : ℕ, ceW t ∈ boxSet ceW1 ceW2 := fun t ↦ by
    cases t with
    | zero =>
      rw [mem_boxSet_iff]; intro j; fin_cases j; constructor <;> norm_num [ceW, ceW1, ceW2]
    | succ t =>
      rw [mem_boxSet_iff]; intro j; fin_cases j; constructor <;> norm_num [ceW, ceW1, ceW2]
  have hx₀_ex : ∃ plan : MPCPlan 1 1 2, IsMoDRMPCFeasible ceA ceB ceK ceX1 ceX2
      (boxSet ceU1 ceU2) ceW1 ceW2 (1 / 2) (fun _ _ ↦ 2) ceWeight ceMean ceVar (by norm_num)
      ceX0 plan :=
    ⟨_, ce_t0_plan_feasible⟩
  obtain ⟨hfeas0, hmin0⟩ := hpolicy_opt ceX0 hx₀_ex
  have hcost0_le : mpcCost ceA ceB ceQ ceR ceP (policy ceX0).1 (policy ceX0).2 ≤ 2 := by
    refine (hmin0 _ ce_t0_plan_feasible).trans_eq ?_
    rw [ce_mpcCost_expand]
    simp
    norm_num
  have hdiff0 : |2 - (policy ceX0).1.ofLp 0| ≤ 1 := by
    have := ce_mem_mRPISet_le_one hfeas0.1
    simpa [ceX0] using this
  have hs0_ge : 1 ≤ (policy ceX0).1.ofLp 0 := by linarith [(abs_le.mp hdiff0).2]
  have hcost0_exp := ce_mpcCost_expand (policy ceX0)
  have hpol0_s : (policy ceX0).1.ofLp 0 = 1 := by
    nlinarith [sq_nonneg ((policy ceX0).1.ofLp 0 - 1),
      sq_nonneg (((policy ceX0).2 0).ofLp 0 + (1 / 2) * (policy ceX0).1.ofLp 0),
      sq_nonneg (((policy ceX0).2 1).ofLp 0 +
        (1 / 2) * ((policy ceX0).1.ofLp 0 + ((policy ceX0).2 0).ofLp 0))]
  have hpol0_v0 : ((policy ceX0).2 0).ofLp 0 = -1 / 2 := by
    nlinarith [sq_nonneg (((policy ceX0).2 0).ofLp 0 + (1 / 2) * (policy ceX0).1.ofLp 0),
      sq_nonneg (((policy ceX0).2 1).ofLp 0 +
        (1 / 2) * ((policy ceX0).1.ofLp 0 + ((policy ceX0).2 0).ofLp 0))]
  have hJ0 : J 0 = 2 := by
    change mpcCost ceA ceB ceQ ceR ceP (policy ceX0).1 (policy ceX0).2 = 2
    nlinarith [sq_nonneg (((policy ceX0).2 1).ofLp 0 +
      (1 / 2) * ((policy ceX0).1.ofLp 0 + ((policy ceX0).2 0).ofLp 0))]
  have hstage0 : stage 0 = 3 / 2 := by
    change quadForm ceQ (policy ceX0).1 + quadForm ceR ((policy ceX0).2 0) = 3 / 2
    simp only [quadForm_def, Matrix.mulVec, dotProduct, Fin.sum_univ_one, ceQ, ceR,
      Matrix.of_apply, Matrix.one_apply, ↓reduceIte, one_mul, Matrix.cons_val_zero]
    rw [hpol0_s, hpol0_v0]
    norm_num
  have hx_succ : ∀ t : ℕ, 1 ≤ t → x t = WithLp.toLp 2 ![(1 / 2 : ℝ) ^ t] := by
    intro t ht
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, t = m + 1 := ⟨t - 1, by omega⟩
    induction m with
    | zero =>
      ext j; fin_cases j
      change (actualStep ceA ceB ceX0
        (tubeControl ceK ceX0 (policy ceX0).1 ((policy ceX0).2 0)) (ceW 0)).ofLp 0 = _
      rw [ce_actualStep_ofLp, hpol0_s, hpol0_v0]
      simp [ceX0, ceW]
      norm_num
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hxm : x (m + 1) = WithLp.toLp 2 ![(1 / 2 : ℝ) ^ (m + 1)] := ih hm1
      have hxm_mem : x (m + 1) ∈ mRPISet ceA ceB ceK (boxSet ceW1 ceW2) := by
        rw [hxm]; exact ce_pow_half_mem_mRPISet (m + 1) hm1
      obtain ⟨_, hmin_m⟩ := hpolicy_opt (x (m + 1)) ⟨⟨0, 0⟩, ce_zero_plan_feasible hxm_mem⟩
      have hcost_m_le : mpcCost ceA ceB ceQ ceR ceP (policy (x (m + 1))).1
          (policy (x (m + 1))).2 ≤ 0 := by
        refine (hmin_m ⟨0, 0⟩ (ce_zero_plan_feasible hxm_mem)).trans_eq ?_
        rw [ce_mpcCost_expand]
        simp
      obtain ⟨hpm_s, hpm_v0⟩ := ce_mpcCost_le_zero_imp _ hcost_m_le
      ext j; fin_cases j
      change (actualStep ceA ceB (x (m + 1))
        (tubeControl ceK (x (m + 1)) (policy (x (m + 1))).1 ((policy (x (m + 1))).2 0))
        (ceW (m + 1))).ofLp 0 = _
      rw [ce_actualStep_ofLp, hpm_s, hpm_v0, hxm]
      simp [ceW, pow_succ']
      ring
  have hJ_succ : ∀ t : ℕ, 1 ≤ t → J t = 0 := by
    intro t ht
    have hxt_mem : x t ∈ mRPISet ceA ceB ceK (boxSet ceW1 ceW2) := by
      rw [hx_succ t ht]; exact ce_pow_half_mem_mRPISet t ht
    obtain ⟨_, hmin_t⟩ := hpolicy_opt (x t) ⟨⟨0, 0⟩, ce_zero_plan_feasible hxt_mem⟩
    have hle : J t ≤ 0 := by
      refine (hmin_t ⟨0, 0⟩ (ce_zero_plan_feasible hxt_mem)).trans_eq ?_
      rw [ce_mpcCost_expand]; simp
    have hge : 0 ≤ J t := by
      dsimp [J]
      rw [ce_mpcCost_expand]
      positivity
    linarith
  have hstage_succ : ∀ t : ℕ, 1 ≤ t → stage t = 0 := by
    intro t ht
    have hJt := hJ_succ t ht
    dsimp [J] at hJt
    obtain ⟨hpt_s, hpt_v0⟩ := ce_mpcCost_le_zero_imp _ (le_of_eq hJt)
    dsimp [stage]
    simp only [quadForm_def, Matrix.mulVec, dotProduct, Fin.sum_univ_one, ceQ, ceR,
      Matrix.of_apply, Matrix.one_apply, ↓reduceIte, one_mul, Matrix.cons_val_zero]
    rw [hpt_s, hpt_v0]
    norm_num
  have hJ_tendsto : Tendsto J atTop (𝓝 0) :=
    tendsto_atTop_of_eventually_const (i₀ := 1) fun t ht ↦ hJ_succ t ht
  have hstage_hasSum : HasSum stage (3 / 2) := by
    have hs := hasSum_single (0 : ℕ) fun t ht ↦ hstage_succ t (Nat.pos_of_ne_zero ht)
    rwa [hstage0] at hs
  have htsum_eq : (∑' t : ℕ, stage t) = 3 / 2 := hstage_hasSum.tsum_eq
  refine ⟨?_, ?_, ?_, ce_isStabilizingDARE, hw_all, hJ0, hJ_tendsto, hstage_hasSum, ?_, ?_⟩
  · rw [zero_mem_interior_boxSet_iff]; intro j; fin_cases j; constructor <;> norm_num [ceX1, ceX2]
  · rw [zero_mem_interior_boxSet_iff]; intro j; fin_cases j; constructor <;> norm_num [ceU1, ceU2]
  · rw [zero_mem_interior_boxSet_iff]; intro j; fin_cases j; constructor <;> norm_num [ceW1, ceW2]
  · rw [hJ0, htsum_eq]; norm_num
  · rw [hJ0, htsum_eq]; norm_num

end TelescopingCounterexample

end

end Papers.arxiv_2502_05448
