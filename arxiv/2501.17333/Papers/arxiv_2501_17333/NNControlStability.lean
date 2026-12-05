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

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Optimization.Control.InvariantSet
public import Papers.arxiv_2501_17333.Defs

/-!
# Closed-Loop Stability and Tracking Performance for One-Step and NN-Based Control

Formalization of the Section 4 perturbation inequalities and repaired stability theorems
(Theorems 2.1, 2.2, and 4.2) of "A Guaranteed-Stable Neural Network Approach for Optimal Control
of Nonlinear Systems" (`arXiv:2501.17333`):

1. **Step-by-step NN perturbation and optimal-step bounds**
   (`\eqref{eq:DVNN1}`–`\eqref{eq:DVNN3}`, `\eqref{eq:UpperBound1}`, `\eqref{eq:UpperBound2}`):
   `nnDeltaV_eq`, `nnDeltaV_le_split`, `nnDeltaV_le_perturbation`, `nnInputError_weightedNorm_le`,
   `optimalStep_pred_norm_le`, `optimalStep_error_norm_le`, `optimalStep_lyapunov_descent_sameP`,
   and `optimalStep_lyapunov_descent_drift` (handling time-varying $P^\ast(t)$ via
   $\lVert P^\ast(t+1) - P^\ast(t) \rVert \le \Delta^\ast_P$).
2. **Positive-definite Weyl perturbation and affine Lyapunov descent**:
   `posDef_add_perturbation_bounds`, `nnAlpha`, `nnBeta`, `nnSigma`, `nnSigma_constP_eq`, and
   `nnDeltaV_affine_bound`.
3. **Repaired stability and tracking theorems**:
   - `nnControl_repaired_stability` (repaired Theorem 4.2): geometric contraction (or one-step
     capture), Lyapunov sublevel invariance, global uniform tracking-error bound, and asymptotic
     attractiveness of the corresponding Euclidean ball.
   - `nnControl_constMetric_positiveInvariantSet`: `Dynamics.IsPositiveInvariantSet` for
     `Matrix.weightedClosedBall PTilde xBar R` under constant metric $\tilde{P}$.
   - `theorem_2_1_repaired` and `theorem_2_1_repaired_unit` (repaired Theorem 2.1 for nominal
     one-step predictive control).
   - `theorem_2_2_repaired` (repaired Theorem 2.2: bounded tracking error and asymptotic ultimate
     bound $\vartheta > 0$).

## Main declarations

* `nnDeltaV_eq`, `nnDeltaV_le_split`, `nnDeltaV_le_perturbation`,
  `nnInputError_weightedNorm_le`, `optimalStep_pred_norm_le`, `optimalStep_error_norm_le`,
  `optimalStep_lyapunov_descent_sameP`, `optimalStep_lyapunov_descent_drift`.
* `posDef_add_perturbation_bounds`, `nnAlpha`, `nnBeta`, `nnSigma`, `nnSigma_constP_eq`,
  `nnDeltaV_affine_bound`.
* `nnControl_repaired_stability`, `nnControl_constMetric_positiveInvariantSet`,
  `theorem_2_1_repaired`, `theorem_2_1_repaired_unit`, `theorem_2_2_repaired`.

## Source correspondence

* `paper.tex`:
  - Section 2 (`\eqref{eq:TrackingPerformance1}`, lines 215–235): `theorem_2_1_repaired`,
    `theorem_2_1_repaired_unit`, `theorem_2_2_repaired`.
  - Section 4 (`\label{theorem:NNControl}`, `\eqref{eq:DVNN1}`–`\eqref{eq:sigma}`,
    lines 513–575): `nnDeltaV_eq`, `nnDeltaV_le_split`, `nnDeltaV_le_perturbation`,
    `nnInputError_weightedNorm_le`, `optimalStep_pred_norm_le`, `optimalStep_error_norm_le`,
    `optimalStep_lyapunov_descent_sameP`, `optimalStep_lyapunov_descent_drift`,
    `nnAlpha`, `nnBeta`, `nnSigma`, `nnDeltaV_affine_bound`, `nnControl_repaired_stability`,
    `nnControl_constMetric_positiveInvariantSet`.

## Formalization notes

* Detailed in `Papers/arxiv_2501_17333/README.md#formalization-notes` and
  `Papers/arxiv_2501_17333/Errata.lean`:
  1. Theorem 2.1 omits the initial state transient $x(0) - \bar{x}_r$ and the conditioning ratio
     $\sqrt{\bar{\lambda}_P / \underline{\lambda}_P}$, and states an asymptotic bound rather
     than an all-time bound (`theorem_2_1_repaired`).
  2. Line 539 evaluates the one-step descent across two different matrices $P^\ast(t+1)$ and
     $P^\ast(t)$ without accounting for the temporal drift $\lVert P^\ast(t+1) - P^\ast(t) \rVert$
     (`optimalStep_lyapunov_descent_drift`).
  3. Theorem 4.2 asserts positive invariance of a Euclidean ball rather than a Lyapunov sublevel
     ellipsoid (`Matrix.weightedClosedBall`), and its proof assumes $\Delta V(t) < 0$ outside
     $\Phi$ suffices without the discrete overshoot bound (`nnControl_repaired_stability`,
     `nnControl_constMetric_positiveInvariantSet`).
-/

public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_17333

/-! ### Step-by-Step Perturbation and One-Step Descent Inequalities -/

section PerturbationSteps

/-- Exact Lyapunov difference `\eqref{eq:DVNN1}` for one step of the perturbed NN controller
`ũ(t) = u*(t) + Δu(t)` with perturbed Lyapunov matrix `P̃(t) = P*(t) + ΔP(t)`. -/
theorem nnDeltaV_eq {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xBar : EuclideanSpace ℝ (Fin n))
    (uStar Δu : ℕ → EuclideanSpace ℝ (Fin q))
    (PStar ΔP : ℕ → Matrix (Fin n) (Fin n) ℝ) (t : ℕ)
    (hx : x (t + 1) = closedLoopStep f g (x t) (uStar t + Δu t)) :
    lyapunovV (x (t + 1)) xBar (PStar (t + 1) + ΔP (t + 1)) -
        lyapunovV (x t) xBar (PStar t + ΔP t) =
      absWeightedNorm (PStar (t + 1) + ΔP (t + 1))
          (closedLoopStep f g (x t) (uStar t + Δu t) - xBar) -
        absWeightedNorm (PStar t + ΔP t) (x t - xBar) := by
  rw [hx, lyapunovV_def, lyapunovV_def]

/-- Triangle splitting `\eqref{eq:DVNN2}` of the Lyapunov difference into the optimal-control
prediction error and the NN input-error contribution when `P*(t + 1) + ΔP(t + 1)` is positive
semidefinite. -/
theorem nnDeltaV_le_split {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xBar : EuclideanSpace ℝ (Fin n))
    (uStar Δu : ℕ → EuclideanSpace ℝ (Fin q))
    (PStar ΔP : ℕ → Matrix (Fin n) (Fin n) ℝ) (t : ℕ)
    (hPTilde : (PStar (t + 1) + ΔP (t + 1)).PosSemidef)
    (hx : x (t + 1) = closedLoopStep f g (x t) (uStar t + Δu t)) :
    lyapunovV (x (t + 1)) xBar (PStar (t + 1) + ΔP (t + 1)) -
        lyapunovV (x t) xBar (PStar t + ΔP t) ≤
      absWeightedNorm (PStar (t + 1) + ΔP (t + 1))
          (closedLoopStep f g (x t) (uStar t) - xBar) +
        absWeightedNorm (PStar (t + 1) + ΔP (t + 1)) ((g (x t)).toEuclideanLin (Δu t)) -
        absWeightedNorm (PStar t + ΔP t) (x t - xBar) := by
  rw [nnDeltaV_eq f g x xBar uStar Δu PStar ΔP t hx]
  have hvec : closedLoopStep f g (x t) (uStar t + Δu t) - xBar =
      (closedLoopStep f g (x t) (uStar t) - xBar) + (g (x t)).toEuclideanLin (Δu t) := by
    rw [closedLoopStep_def, closedLoopStep_def, map_add]
    abel
  rw [hvec]
  exact sub_le_sub_right (absWeightedNorm_add_vec_le_of_posSemidef hPTilde _ _) _

/-- Footnote 2 matrix-perturbation splitting `\eqref{eq:DVNN3}` isolating `P*(t + 1)` and
`P*(t)` from the matrix approximation error bound `‖ΔP(s)‖ ≤ ΔPBar`. -/
theorem nnDeltaV_le_perturbation {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xBar : EuclideanSpace ℝ (Fin n))
    (uStar Δu : ℕ → EuclideanSpace ℝ (Fin q))
    (PStar ΔP : ℕ → Matrix (Fin n) (Fin n) ℝ) {ΔPBar : ℝ} (t : ℕ)
    (hPTilde : (PStar (t + 1) + ΔP (t + 1)).PosSemidef)
    (hx : x (t + 1) = closedLoopStep f g (x t) (uStar t + Δu t))
    (hΔP0 : ‖ΔP t‖ ≤ ΔPBar) (hΔP1 : ‖ΔP (t + 1)‖ ≤ ΔPBar) :
    lyapunovV (x (t + 1)) xBar (PStar (t + 1) + ΔP (t + 1)) -
        lyapunovV (x t) xBar (PStar t + ΔP t) ≤
      absWeightedNorm (PStar (t + 1)) (closedLoopStep f g (x t) (uStar t) - xBar) +
        Real.sqrt ΔPBar * ‖closedLoopStep f g (x t) (uStar t) - xBar‖ +
        absWeightedNorm (PStar (t + 1) + ΔP (t + 1)) ((g (x t)).toEuclideanLin (Δu t)) -
        absWeightedNorm (PStar t) (x t - xBar) +
        Real.sqrt ΔPBar * ‖x t - xBar‖ := by
  have h1 := nnDeltaV_le_split f g x xBar uStar Δu PStar ΔP t hPTilde hx
  have h2 :
      absWeightedNorm (PStar (t + 1) + ΔP (t + 1))
          (closedLoopStep f g (x t) (uStar t) - xBar) ≤
        absWeightedNorm (PStar (t + 1)) (closedLoopStep f g (x t) (uStar t) - xBar) +
          Real.sqrt ΔPBar * ‖closedLoopStep f g (x t) (uStar t) - xBar‖ :=
    (absWeightedNorm_add_le (PStar (t + 1)) (ΔP (t + 1)) _).trans
      (add_le_add le_rfl ((absWeightedNorm_le_sqrt_l2OpNorm_mul_norm _ _).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hΔP1) (norm_nonneg _))))
  have h3 :
      absWeightedNorm (PStar t) (x t - xBar) - Real.sqrt ΔPBar * ‖x t - xBar‖ ≤
        absWeightedNorm (PStar t + ΔP t) (x t - xBar) := by
    have hlow := sub_absWeightedNorm_le_add (PStar t) (ΔP t) (x t - xBar)
    have hrem : absWeightedNorm (ΔP t) (x t - xBar) ≤ Real.sqrt ΔPBar * ‖x t - xBar‖ :=
      (absWeightedNorm_le_sqrt_l2OpNorm_mul_norm _ _).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hΔP0) (norm_nonneg _))
    linarith
  linarith

/-- Upper bound `\eqref{eq:UpperBound1}` on the weighted norm of the NN input perturbation
`g(x(t)) Δu(t)` using Lipschitz continuity of `g` on `𝕏`. -/
theorem nnInputError_weightedNorm_le {n q : ℕ} [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ}
    {𝕏 : Set (EuclideanSpace ℝ (Fin n))} {μg : ℝ}
    (hg : IsInputGainLipschitzOn g 𝕏 μg)
    {x xBar : EuclideanSpace ℝ (Fin n)} (hx : x ∈ 𝕏) (hxBar : xBar ∈ 𝕏)
    {PStar ΔP : Matrix (Fin n) (Fin n) ℝ} (hP : PStar.PosSemidef)
    {lamMax ΔPBar ΔuBar : ℝ} (hlamMax : hP.isHermitian.maxEigenvalue ≤ lamMax)
    (hΔP : ‖ΔP‖ ≤ ΔPBar) {Δu : EuclideanSpace ℝ (Fin q)} (hΔu : ‖Δu‖ ≤ ΔuBar) :
    absWeightedNorm (PStar + ΔP) ((g x).toEuclideanLin Δu) ≤
      (Real.sqrt lamMax + Real.sqrt ΔPBar) * (‖g xBar‖ + μg * ‖x - xBar‖) * ΔuBar := by
  have hΔuBar : 0 ≤ ΔuBar := (norm_nonneg Δu).trans hΔu
  have hmat : absWeightedNorm (PStar + ΔP) ((g x).toEuclideanLin Δu) ≤
      (Real.sqrt lamMax + Real.sqrt ΔPBar) * ‖(g x).toEuclideanLin Δu‖ := by
    calc absWeightedNorm (PStar + ΔP) ((g x).toEuclideanLin Δu)
        ≤ absWeightedNorm PStar ((g x).toEuclideanLin Δu) +
            absWeightedNorm ΔP ((g x).toEuclideanLin Δu) :=
          absWeightedNorm_add_le PStar ΔP _
      _ ≤ Real.sqrt lamMax * ‖(g x).toEuclideanLin Δu‖ +
            Real.sqrt ΔPBar * ‖(g x).toEuclideanLin Δu‖ :=
          add_le_add
            ((absWeightedNorm_le_sqrt_maxEigenvalue_mul_norm hP _).trans
              (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlamMax) (norm_nonneg _)))
            ((absWeightedNorm_le_sqrt_l2OpNorm_mul_norm ΔP _).trans
              (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hΔP) (norm_nonneg _)))
      _ = (Real.sqrt lamMax + Real.sqrt ΔPBar) * ‖(g x).toEuclideanLin Δu‖ := by ring
  have hvec : ‖(g x).toEuclideanLin Δu‖ ≤ (‖g xBar‖ + μg * ‖x - xBar‖) * ΔuBar := by
    calc ‖(g x).toEuclideanLin Δu‖ ≤ ‖g x‖ * ‖Δu‖ := Matrix.norm_toEuclideanLin_le (g x) Δu
      _ ≤ (‖g xBar‖ + μg * ‖x - xBar‖) * ΔuBar :=
          mul_le_mul (l2OpNorm_inputGain_le hg hx hxBar) hΔu (norm_nonneg Δu)
            (add_nonneg (norm_nonneg _) (mul_nonneg hg.1 (norm_nonneg _)))
  calc absWeightedNorm (PStar + ΔP) ((g x).toEuclideanLin Δu)
      ≤ (Real.sqrt lamMax + Real.sqrt ΔPBar) * ‖(g x).toEuclideanLin Δu‖ := hmat
    _ ≤ (Real.sqrt lamMax + Real.sqrt ΔPBar) * ((‖g xBar‖ + μg * ‖x - xBar‖) * ΔuBar) :=
        mul_le_mul_of_nonneg_left hvec (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = (Real.sqrt lamMax + Real.sqrt ΔPBar) * (‖g xBar‖ + μg * ‖x - xBar‖) * ΔuBar := by ring

/-- Euclidean norm bound on the linearized one-step prediction `oneStepState f g x uStar - xBar`
from one-step feasibility `\eqref{eq:Constraint3}` and eigenvalue bounds on `PStar`. -/
theorem optimalStep_pred_norm_le {n q : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ}
    {θ lamMin lamMax : ℝ} {x xBar : EuclideanSpace ℝ (Fin n)}
    {uStar : EuclideanSpace ℝ (Fin q)} {PStar : Matrix (Fin n) (Fin n) ℝ}
    (hfeas : IsOneStepFeasible f g θ x xBar uStar PStar) (hθ : 0 ≤ θ)
    (hlamMin0 : 0 < lamMin) (hlamMin : lamMin ≤ hfeas.1.isHermitian.minEigenvalue)
    (hlamMax : hfeas.1.isHermitian.maxEigenvalue ≤ lamMax) :
    ‖oneStepState f g x uStar - xBar‖ ≤ (Real.sqrt lamMax / Real.sqrt lamMin) * ‖x - xBar‖ := by
  have hPSD := hfeas.1.posSemidef
  have hlow := (absWeightedNorm_sandwich hPSD hlamMin hlamMax (oneStepState f g x uStar - xBar)).1
  have hup := (absWeightedNorm_sandwich hPSD hlamMin hlamMax (x - xBar)).2
  have hdec : lyapunovV (oneStepState f g x uStar) xBar PStar ≤ lyapunovV x xBar PStar := by
    have h1 := hfeas.2
    have h2 : 0 ≤ θ * ‖x - xBar‖ := mul_nonneg hθ (norm_nonneg _)
    linarith
  have hprod : Real.sqrt lamMin * ‖oneStepState f g x uStar - xBar‖ ≤
      Real.sqrt lamMax * ‖x - xBar‖ := by
    calc Real.sqrt lamMin * ‖oneStepState f g x uStar - xBar‖
        ≤ absWeightedNorm PStar (oneStepState f g x uStar - xBar) := hlow
      _ = lyapunovV (oneStepState f g x uStar) xBar PStar := rfl
      _ ≤ lyapunovV x xBar PStar := hdec
      _ = absWeightedNorm PStar (x - xBar) := rfl
      _ ≤ Real.sqrt lamMax * ‖x - xBar‖ := hup
  have hsqPos : 0 < Real.sqrt lamMin := Real.sqrt_pos.mpr hlamMin0
  rw [div_mul_eq_mul_div, le_div_iff₀ hsqPos, mul_comm]
  exact hprod

/-- Euclidean norm bound `\eqref{eq:UpperBound2}` on the true nonlinear step under the optimal
input `uStar`: `‖f(x) + g(x) u* - xBar‖ ≤ δ + (√λ̄ / √λ̲) ‖x - xBar‖`. -/
theorem optimalStep_error_norm_le {n q : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ}
    {θ δ lamMin lamMax : ℝ} {x xBar : EuclideanSpace ℝ (Fin n)}
    {uStar : EuclideanSpace ℝ (Fin q)} {PStar : Matrix (Fin n) (Fin n) ℝ}
    (hfeas : IsOneStepFeasible f g θ x xBar uStar PStar) (hθ : 0 ≤ θ)
    (hlamMin0 : 0 < lamMin) (hlamMin : lamMin ≤ hfeas.1.isHermitian.minEigenvalue)
    (hlamMax : hfeas.1.isHermitian.maxEigenvalue ≤ lamMax)
    (hlin : ‖f x - (linearizedA f x).toEuclideanLin x‖ ≤ δ) :
    ‖closedLoopStep f g x uStar - xBar‖ ≤
      δ + (Real.sqrt lamMax / Real.sqrt lamMin) * ‖x - xBar‖ := by
  have hsplit : closedLoopStep f g x uStar - xBar =
      (f x - (linearizedA f x).toEuclideanLin x) + (oneStepState f g x uStar - xBar) := by
    rw [← closedLoopStep_sub_oneStepState f g x uStar]
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans
    (add_le_add hlin (optimalStep_pred_norm_le hfeas hθ hlamMin0 hlamMin hlamMax))

/-- Same-metric one-step Lyapunov descent for the true nonlinear system under `(u*, P*)`:
`‖f(x) + g(x) u* - xBar‖_{P*} - ‖x - xBar‖_{P*} ≤ √λ̄ δ - θ ‖x - xBar‖`. -/
theorem optimalStep_lyapunov_descent_sameP {n q : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ}
    {θ δ lamMax : ℝ} {x xBar : EuclideanSpace ℝ (Fin n)}
    {uStar : EuclideanSpace ℝ (Fin q)} {PStar : Matrix (Fin n) (Fin n) ℝ}
    (hfeas : IsOneStepFeasible f g θ x xBar uStar PStar)
    (hlamMax : hfeas.1.isHermitian.maxEigenvalue ≤ lamMax)
    (hlin : ‖f x - (linearizedA f x).toEuclideanLin x‖ ≤ δ) :
    absWeightedNorm PStar (closedLoopStep f g x uStar - xBar) -
        absWeightedNorm PStar (x - xBar) ≤
      Real.sqrt lamMax * δ - θ * ‖x - xBar‖ := by
  have hPSD := hfeas.1.posSemidef
  have hsplit : closedLoopStep f g x uStar - xBar =
      (oneStepState f g x uStar - xBar) + (f x - (linearizedA f x).toEuclideanLin x) := by
    rw [← closedLoopStep_sub_oneStepState f g x uStar]
    abel
  have htri : absWeightedNorm PStar (closedLoopStep f g x uStar - xBar) ≤
      absWeightedNorm PStar (oneStepState f g x uStar - xBar) +
        absWeightedNorm PStar (f x - (linearizedA f x).toEuclideanLin x) := by
    rw [hsplit]
    exact absWeightedNorm_add_vec_le_of_posSemidef hPSD _ _
  have hrem : absWeightedNorm PStar (f x - (linearizedA f x).toEuclideanLin x) ≤
      Real.sqrt lamMax * δ :=
    (absWeightedNorm_le_sqrt_maxEigenvalue_mul_norm hPSD _).trans
      (mul_le_mul (Real.sqrt_le_sqrt hlamMax) hlin (norm_nonneg _) (Real.sqrt_nonneg _))
  have hcon : absWeightedNorm PStar (oneStepState f g x uStar - xBar) -
      absWeightedNorm PStar (x - xBar) ≤ -θ * ‖x - xBar‖ := hfeas.2
  linarith

/-- Time-varying metric one-step Lyapunov descent under `‖P*(t + 1) - P*(t)‖ ≤ ΔStarP`,
repairing the matrix-index mismatch in line 539 of `arXiv:2501.17333`. -/
theorem optimalStep_lyapunov_descent_drift {n q : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ}
    {θ δ lamMin lamMax ΔStarP : ℝ} {x xBar : EuclideanSpace ℝ (Fin n)}
    {uStar : EuclideanSpace ℝ (Fin q)} {PStar0 PStar1 : Matrix (Fin n) (Fin n) ℝ}
    (hfeas : IsOneStepFeasible f g θ x xBar uStar PStar0) (hθ : 0 ≤ θ)
    (hlamMin0 : 0 < lamMin) (hlamMin : lamMin ≤ hfeas.1.isHermitian.minEigenvalue)
    (hlamMax : hfeas.1.isHermitian.maxEigenvalue ≤ lamMax)
    (hlin : ‖f x - (linearizedA f x).toEuclideanLin x‖ ≤ δ)
    (hdrift : ‖PStar1 - PStar0‖ ≤ ΔStarP) :
    absWeightedNorm PStar1 (closedLoopStep f g x uStar - xBar) -
        absWeightedNorm PStar0 (x - xBar) ≤
      (Real.sqrt lamMax + Real.sqrt ΔStarP) * δ -
        (θ - Real.sqrt ΔStarP * (Real.sqrt lamMax / Real.sqrt lamMin)) * ‖x - xBar‖ := by
  have hmat : absWeightedNorm PStar1 (closedLoopStep f g x uStar - xBar) ≤
      absWeightedNorm PStar0 (closedLoopStep f g x uStar - xBar) +
        Real.sqrt ΔStarP * ‖closedLoopStep f g x uStar - xBar‖ := by
    have hsum : PStar1 = PStar0 + (PStar1 - PStar0) := (add_sub_cancel PStar0 PStar1).symm
    rw [hsum]
    exact (absWeightedNorm_add_le PStar0 (PStar1 - PStar0) _).trans
      (add_le_add le_rfl ((absWeightedNorm_le_sqrt_l2OpNorm_mul_norm _ _).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdrift) (norm_nonneg _))))
  have hsame := optimalStep_lyapunov_descent_sameP hfeas hlamMax hlin
  have herr := optimalStep_error_norm_le hfeas hθ hlamMin0 hlamMin hlamMax hlin
  have hmul : Real.sqrt ΔStarP * ‖closedLoopStep f g x uStar - xBar‖ ≤
      Real.sqrt ΔStarP * (δ + (Real.sqrt lamMax / Real.sqrt lamMin) * ‖x - xBar‖) :=
    mul_le_mul_of_nonneg_left herr (Real.sqrt_nonneg _)
  linarith [show (Real.sqrt lamMax + Real.sqrt ΔStarP) * δ -
      (θ - Real.sqrt ΔStarP * (Real.sqrt lamMax / Real.sqrt lamMin)) * ‖x - xBar‖ =
    Real.sqrt lamMax * δ - θ * ‖x - xBar‖ +
      Real.sqrt ΔStarP * (δ + (Real.sqrt lamMax / Real.sqrt lamMin) * ‖x - xBar‖) by ring]

end PerturbationSteps

/-! ### Weyl Spectral Perturbation and Combined Affine Lyapunov Descent -/

section AffineDescent

/-- Positive-definiteness and Weyl spectral bounds for a symmetric perturbation `P + ΔP`
whenever `P` is positive definite with `0 < lamMin ≤ λ_min(P)`, `λ_max(P) ≤ lamMax`, and
`‖ΔP‖ < lamMin`. -/
theorem posDef_add_perturbation_bounds {n : ℕ} [NeZero n]
    {P ΔP : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hΔPSymm : ΔP.IsSymm)
    {lamMin lamMax : ℝ} (hlamMin0 : 0 < lamMin)
    (hlamMin : lamMin ≤ hP.isHermitian.minEigenvalue)
    (hlamMax : hP.isHermitian.maxEigenvalue ≤ lamMax)
    (hΔP : ‖ΔP‖ < lamMin) :
    ∃ hAdd : (P + ΔP).PosDef,
      0 < lamMin - ‖ΔP‖ ∧
        lamMin - ‖ΔP‖ ≤ hAdd.isHermitian.minEigenvalue ∧
        hAdd.isHermitian.maxEigenvalue ≤ lamMax + ‖ΔP‖ := by
  have hAddH : (P + ΔP).IsHermitian :=
    hP.isHermitian.add (Matrix.isHermitian_iff_isSymm.mpr hΔPSymm)
  have hsub : ‖P - (P + ΔP)‖ = ‖ΔP‖ := by
    rw [sub_add_cancel_left, norm_neg]
  have hb : ‖ΔP‖ / lamMin < 1 := (div_lt_one hlamMin0).mpr hΔP
  have hAB : ‖P - (P + ΔP)‖ ≤ (‖ΔP‖ / lamMin) * hP.isHermitian.minEigenvalue := by
    rw [hsub, div_mul_eq_mul_div, le_div_iff₀ hlamMin0, mul_comm]
    exact (mul_le_mul_of_nonneg_right hlamMin (norm_nonneg ΔP)).trans_eq (mul_comm _ _)
  have hAdd : (P + ΔP).PosDef := hP.posDef_of_l2_opNorm_sub_le hAddH hb hAB
  have hminDiff : |hP.isHermitian.minEigenvalue - hAdd.isHermitian.minEigenvalue| ≤ ‖ΔP‖ := by
    simpa only [hsub] using hP.isHermitian.abs_minEigenvalue_sub_le_l2_opNorm hAdd.isHermitian
  have hmaxDiff : |hP.isHermitian.maxEigenvalue - hAdd.isHermitian.maxEigenvalue| ≤ ‖ΔP‖ := by
    simpa only [hsub] using hP.isHermitian.abs_maxEigenvalue_sub_le_l2_opNorm hAdd.isHermitian
  refine ⟨hAdd, sub_pos.mpr hΔP, ?_, ?_⟩
  · linarith [(abs_le.mp hminDiff).2]
  · linarith [(abs_le.mp hmaxDiff).1]

/-- Additive disturbance constant `α` in the one-step NN Lyapunov descent inequality
`ΔV(t) ≤ α - β ‖x(t) - xBar‖` (including temporal drift `ΔStarP` of `P*(t)`). -/
@[expose] noncomputable def nnAlpha (δ lamMax ΔPBar ΔuBar ΔStarP gBarNorm : ℝ) : ℝ :=
  (Real.sqrt lamMax + Real.sqrt ΔStarP + Real.sqrt ΔPBar) * δ +
    (Real.sqrt lamMax + Real.sqrt ΔPBar) * gBarNorm * ΔuBar

/-- Definitional unfolding of `nnAlpha`. -/
theorem nnAlpha_def (δ lamMax ΔPBar ΔuBar ΔStarP gBarNorm : ℝ) :
    nnAlpha δ lamMax ΔPBar ΔuBar ΔStarP gBarNorm =
      (Real.sqrt lamMax + Real.sqrt ΔStarP + Real.sqrt ΔPBar) * δ +
        (Real.sqrt lamMax + Real.sqrt ΔPBar) * gBarNorm * ΔuBar := rfl

/-- Nonnegativity of `nnAlpha` when `0 ≤ δ`, `0 ≤ ΔuBar`, and `0 ≤ gBarNorm`. -/
theorem nnAlpha_nonneg {δ lamMax ΔPBar ΔuBar ΔStarP gBarNorm : ℝ}
    (hδ : 0 ≤ δ) (hΔu : 0 ≤ ΔuBar) (hg : 0 ≤ gBarNorm) :
    0 ≤ nnAlpha δ lamMax ΔPBar ΔuBar ΔStarP gBarNorm := by
  rw [nnAlpha_def]
  have h1 : 0 ≤ Real.sqrt lamMax + Real.sqrt ΔStarP + Real.sqrt ΔPBar := by positivity
  have h2 : 0 ≤ Real.sqrt lamMax + Real.sqrt ΔPBar := by positivity
  exact add_nonneg (mul_nonneg h1 hδ) (mul_nonneg (mul_nonneg h2 hg) hΔu)

/-- Effective Euclidean decay margin `β` in the one-step NN Lyapunov descent inequality
`ΔV(t) ≤ α - β ‖x(t) - xBar‖`. -/
@[expose] noncomputable def nnBeta (θ lamMin lamMax ΔPBar ΔuBar ΔStarP μg : ℝ) : ℝ :=
  θ - Real.sqrt ΔPBar -
    (Real.sqrt ΔPBar + Real.sqrt ΔStarP) * (Real.sqrt lamMax / Real.sqrt lamMin) -
    (Real.sqrt lamMax + Real.sqrt ΔPBar) * μg * ΔuBar

/-- Definitional unfolding of `nnBeta`. -/
theorem nnBeta_def (θ lamMin lamMax ΔPBar ΔuBar ΔStarP μg : ℝ) :
    nnBeta θ lamMin lamMax ΔPBar ΔuBar ΔStarP μg =
      θ - Real.sqrt ΔPBar -
        (Real.sqrt ΔPBar + Real.sqrt ΔStarP) * (Real.sqrt lamMax / Real.sqrt lamMin) -
        (Real.sqrt lamMax + Real.sqrt ΔPBar) * μg * ΔuBar := rfl

/-- Equilibrium radius `σ = α / β` generalizing `\eqref{eq:sigma}` to time-varying `P*(t)`. -/
@[expose] noncomputable def nnSigma (θ δ lamMin lamMax ΔPBar ΔuBar ΔStarP gBarNorm μg : ℝ) : ℝ :=
  nnAlpha δ lamMax ΔPBar ΔuBar ΔStarP gBarNorm /
    nnBeta θ lamMin lamMax ΔPBar ΔuBar ΔStarP μg

/-- Definitional unfolding of `nnSigma`. -/
theorem nnSigma_def (θ δ lamMin lamMax ΔPBar ΔuBar ΔStarP gBarNorm μg : ℝ) :
    nnSigma θ δ lamMin lamMax ΔPBar ΔuBar ΔStarP gBarNorm μg =
      nnAlpha δ lamMax ΔPBar ΔuBar ΔStarP gBarNorm /
        nnBeta θ lamMin lamMax ΔPBar ΔuBar ΔStarP μg := rfl

/-- Nonnegativity of `nnSigma` when `0 ≤ nnAlpha` and `0 < nnBeta`. -/
theorem nnSigma_nonneg {θ δ lamMin lamMax ΔPBar ΔuBar ΔStarP gBarNorm μg : ℝ}
    (hα : 0 ≤ nnAlpha δ lamMax ΔPBar ΔuBar ΔStarP gBarNorm)
    (hβ : 0 < nnBeta θ lamMin lamMax ΔPBar ΔuBar ΔStarP μg) :
    0 ≤ nnSigma θ δ lamMin lamMax ΔPBar ΔuBar ΔStarP gBarNorm μg :=
  div_nonneg hα hβ.le

/-- When `P*(t)` has zero step-to-step drift (`ΔStarP = 0`), `nnSigma` reduces to the repaired
`\eqref{eq:sigma}` formula (with `1` in place of the erroneous factor `3`). -/
theorem nnSigma_constP_eq (θ δ lamMin lamMax ΔPBar ΔuBar gBarNorm μg : ℝ) :
    nnSigma θ δ lamMin lamMax ΔPBar ΔuBar 0 gBarNorm μg =
      ((Real.sqrt lamMax + Real.sqrt ΔPBar) * δ +
          (Real.sqrt lamMax + Real.sqrt ΔPBar) * gBarNorm * ΔuBar) /
        (θ - Real.sqrt ΔPBar - Real.sqrt ΔPBar * (Real.sqrt lamMax / Real.sqrt lamMin) -
          (Real.sqrt lamMax + Real.sqrt ΔPBar) * μg * ΔuBar) := by
  rw [nnSigma_def, nnAlpha_def, nnBeta_def, Real.sqrt_zero]
  ring_nf

/-- Combined one-step affine Lyapunov descent inequality:
`V(x(t + 1), r, P̃(t + 1)) - V(x(t), r, P̃(t)) ≤ α - β ‖x(t) - xBar‖`. -/
theorem nnDeltaV_affine_bound {n q : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ}
    {𝕏 : Set (EuclideanSpace ℝ (Fin n))} {μg : ℝ}
    (hg : IsInputGainLipschitzOn g 𝕏 μg)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xBar : EuclideanSpace ℝ (Fin n)}
    (hx𝕏 : ∀ t, x t ∈ 𝕏) (hxBar : xBar ∈ 𝕏)
    {uStar Δu : ℕ → EuclideanSpace ℝ (Fin q)}
    {PStar ΔP : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {θ δ lamMin lamMax ΔPBar ΔuBar ΔStarP : ℝ} (t : ℕ)
    (hfeas : IsOneStepFeasible f g θ (x t) xBar (uStar t) (PStar t)) (hθ : 0 ≤ θ)
    (hlamMin0 : 0 < lamMin) (hlamMin : lamMin ≤ hfeas.1.isHermitian.minEigenvalue)
    (hlamMax0 : hfeas.1.isHermitian.maxEigenvalue ≤ lamMax)
    (hP1 : (PStar (t + 1)).PosSemidef)
    (hlamMax1 : hP1.isHermitian.maxEigenvalue ≤ lamMax)
    (hPTilde1 : (PStar (t + 1) + ΔP (t + 1)).PosSemidef)
    (hx : x (t + 1) = closedLoopStep f g (x t) (uStar t + Δu t))
    (hlin : ‖f (x t) - (linearizedA f (x t)).toEuclideanLin (x t)‖ ≤ δ)
    (hΔP0 : ‖ΔP t‖ ≤ ΔPBar) (hΔP1 : ‖ΔP (t + 1)‖ ≤ ΔPBar)
    (hΔu : ‖Δu t‖ ≤ ΔuBar) (hdrift : ‖PStar (t + 1) - PStar t‖ ≤ ΔStarP) :
    lyapunovV (x (t + 1)) xBar (PStar (t + 1) + ΔP (t + 1)) -
        lyapunovV (x t) xBar (PStar t + ΔP t) ≤
      nnAlpha δ lamMax ΔPBar ΔuBar ΔStarP ‖g xBar‖ -
        nnBeta θ lamMin lamMax ΔPBar ΔuBar ΔStarP μg * ‖x t - xBar‖ := by
  have h1 := nnDeltaV_le_perturbation f g x xBar uStar Δu PStar ΔP t hPTilde1 hx hΔP0 hΔP1
  have h2 := optimalStep_lyapunov_descent_drift hfeas hθ hlamMin0 hlamMin hlamMax0 hlin hdrift
  have h3 := optimalStep_error_norm_le hfeas hθ hlamMin0 hlamMin hlamMax0 hlin
  have h4 := nnInputError_weightedNorm_le hg (hx𝕏 t) hxBar hP1 hlamMax1 hΔP1 hΔu
  have h3' : Real.sqrt ΔPBar * ‖closedLoopStep f g (x t) (uStar t) - xBar‖ ≤
      Real.sqrt ΔPBar * (δ + (Real.sqrt lamMax / Real.sqrt lamMin) * ‖x t - xBar‖) :=
    mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
  rw [nnAlpha_def, nnBeta_def]
  linarith [show (Real.sqrt lamMax + Real.sqrt ΔStarP + Real.sqrt ΔPBar) * δ +
      (Real.sqrt lamMax + Real.sqrt ΔPBar) * ‖g xBar‖ * ΔuBar -
      (θ - Real.sqrt ΔPBar -
        (Real.sqrt ΔPBar + Real.sqrt ΔStarP) * (Real.sqrt lamMax / Real.sqrt lamMin) -
        (Real.sqrt lamMax + Real.sqrt ΔPBar) * μg * ΔuBar) * ‖x t - xBar‖ =
    ((Real.sqrt lamMax + Real.sqrt ΔStarP) * δ -
      (θ - Real.sqrt ΔStarP * (Real.sqrt lamMax / Real.sqrt lamMin)) * ‖x t - xBar‖) +
      Real.sqrt ΔPBar * (δ + (Real.sqrt lamMax / Real.sqrt lamMin) * ‖x t - xBar‖) +
      (Real.sqrt lamMax + Real.sqrt ΔPBar) * (‖g xBar‖ + μg * ‖x t - xBar‖) * ΔuBar +
      Real.sqrt ΔPBar * ‖x t - xBar‖ by ring]

end AffineDescent

/-! ### Repaired Stability, Sublevel Invariance, and Tracking Bounds -/

section RepairedStability

private lemma lyapunov_repaired_core {n : ℕ} [NeZero n]
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xBar : EuclideanSpace ℝ (Fin n)}
    {PTilde : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hPTilde : ∀ t, (PTilde t).PosSemidef)
    {lamTildeMin lamTildeMax α β : ℝ}
    (hlamMin0 : 0 < lamTildeMin)
    (hlamMin : ∀ t, lamTildeMin ≤ (hPTilde t).isHermitian.minEigenvalue)
    (hlamMax : ∀ t, (hPTilde t).isHermitian.maxEigenvalue ≤ lamTildeMax)
    (hα0 : 0 ≤ α) (hβ0 : 0 < β)
    (hstep : ∀ t, lyapunovV (x (t + 1)) xBar (PTilde (t + 1)) -
      lyapunovV (x t) xBar (PTilde t) ≤ α - β * ‖x t - xBar‖) :
    let V : ℕ → ℝ := fun t ↦ lyapunovV (x t) xBar (PTilde t)
    let rLevel : ℝ := max α (Real.sqrt lamTildeMax * (α / β))
    (∀ (t₀ : ℕ) (R : ℝ), rLevel ≤ R → V t₀ ≤ R → ∀ k : ℕ, V (t₀ + k) ≤ R) ∧
    (∀ t : ℕ, ‖x t - xBar‖ ≤ max (V 0) rLevel / Real.sqrt lamTildeMin) ∧
    (∀ ε > 0, ∀ᶠ t in atTop, ‖x t - xBar‖ ≤ rLevel / Real.sqrt lamTildeMin + ε) ∧
    (β < Real.sqrt lamTildeMax →
      let ρ := 1 - β / Real.sqrt lamTildeMax
      (∀ t : ℕ, V t ≤ ρ ^ t * V 0 + (Real.sqrt lamTildeMax * (α / β)) * (1 - ρ ^ t)) ∧
      (∀ ε > 0, ∀ᶠ t in atTop,
        ‖x t - xBar‖ ≤ (Real.sqrt lamTildeMax / Real.sqrt lamTildeMin) * (α / β) + ε)) ∧
    (Real.sqrt lamTildeMax ≤ β →
      (∀ t : ℕ, V (t + 1) ≤ α) ∧
      (∀ ε > 0, ∀ᶠ t in atTop, ‖x t - xBar‖ ≤ α / Real.sqrt lamTildeMin + ε)) := by
  intro V rLevel
  have hlamPos : 0 < lamTildeMax := hlamMin0.trans_le
    ((hlamMin 0).trans ((hPTilde 0).isHermitian.minEigenvalue_le_maxEigenvalue.trans (hlamMax 0)))
  have hsqMinPos : 0 < Real.sqrt lamTildeMin := Real.sqrt_pos.mpr hlamMin0
  have hsqMaxPos : 0 < Real.sqrt lamTildeMax := Real.sqrt_pos.mpr hlamPos
  have hV_nonneg : ∀ t, 0 ≤ V t := fun t ↦ lyapunovV_nonneg (x t) xBar (PTilde t)
  have hV_low : ∀ t, Real.sqrt lamTildeMin * ‖x t - xBar‖ ≤ V t := fun t ↦
    (absWeightedNorm_sandwich (hPTilde t) (hlamMin t) (hlamMax t) (x t - xBar)).1
  have hV_high : ∀ t, V t ≤ Real.sqrt lamTildeMax * ‖x t - xBar‖ := fun t ↦
    (absWeightedNorm_sandwich (hPTilde t) (hlamMin t) (hlamMax t) (x t - xBar)).2
  have hnorm_le_V : ∀ t, ‖x t - xBar‖ ≤ V t / Real.sqrt lamTildeMin := fun t ↦ by
    rw [le_div_iff₀ hsqMinPos, mul_comm]
    exact hV_low t
  have hstep_V : ∀ t, V (t + 1) ≤ V t + α - (β / Real.sqrt lamTildeMax) * V t := by
    intro t
    have h1 : (β / Real.sqrt lamTildeMax) * V t ≤ β * ‖x t - xBar‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hsqMaxPos]
      calc β * V t ≤ β * (Real.sqrt lamTildeMax * ‖x t - xBar‖) :=
            mul_le_mul_of_nonneg_left (hV_high t) hβ0.le
        _ = β * ‖x t - xBar‖ * Real.sqrt lamTildeMax := by ring
    linarith [hstep t]
  by_cases hβlt : β < Real.sqrt lamTildeMax
  · set ρ : ℝ := 1 - β / Real.sqrt lamTildeMax
    have hρ0 : 0 ≤ ρ := sub_nonneg.mpr ((div_le_one hsqMaxPos).mpr hβlt.le)
    have hρ1 : ρ < 1 := sub_lt_self _ (div_pos hβ0 hsqMaxPos)
    have h1ρ : 1 - ρ = β / Real.sqrt lamTildeMax := by simp [ρ]
    have hfp : α / (1 - ρ) = Real.sqrt lamTildeMax * (α / β) := by
      rw [h1ρ]
      field_simp
    have hstep_ρ : ∀ t, V (t + 1) ≤ ρ * V t + α := by
      intro t
      have h := hstep_V t
      have hid : ρ * V t + α = V t + α - (β / Real.sqrt lamTildeMax) * V t := by
        simp only [ρ]
        ring
      linarith
    have hinv : ∀ (t₀ : ℕ) (R : ℝ), rLevel ≤ R → V t₀ ≤ R → ∀ k : ℕ, V (t₀ + k) ≤ R := by
      intro t₀ R hR ht₀ k
      have hfpR : α / (1 - ρ) ≤ R := by
        rw [hfp]
        exact (le_max_right _ _).trans hR
      exact affine_seq_sublevel_invariant hρ0 hρ1 hfpR hstep_ρ ht₀ k
    have hglob : ∀ t : ℕ, ‖x t - xBar‖ ≤ max (V 0) rLevel / Real.sqrt lamTildeMin := by
      intro t
      have hVt : V t ≤ max (V 0) rLevel := by
        have h1 := affine_seq_le_max hρ0 hρ1 hstep_ρ t
        rw [hfp] at h1
        exact h1.trans (max_le_max le_rfl (le_max_right _ _))
      exact (hnorm_le_V t).trans (div_le_div_of_nonneg_right hVt hsqMinPos.le)
    have hev_sharp : ∀ ε > 0, ∀ᶠ t in atTop,
        ‖x t - xBar‖ ≤ (Real.sqrt lamTildeMax / Real.sqrt lamTildeMin) * (α / β) + ε := by
      intro ε hε
      have hε' : 0 < ε * Real.sqrt lamTildeMin := mul_pos hε hsqMinPos
      filter_upwards [affine_seq_eventually_le hρ0 hρ1 hε' hstep_ρ] with t ht
      rw [hfp] at ht
      calc ‖x t - xBar‖ ≤ V t / Real.sqrt lamTildeMin := hnorm_le_V t
        _ ≤ (Real.sqrt lamTildeMax * (α / β) + ε * Real.sqrt lamTildeMin) /
              Real.sqrt lamTildeMin := div_le_div_of_nonneg_right ht hsqMinPos.le
        _ = (Real.sqrt lamTildeMax / Real.sqrt lamTildeMin) * (α / β) + ε := by
              have hne : Real.sqrt lamTildeMin ≠ 0 := hsqMinPos.ne'
              field_simp
    have hev : ∀ ε > 0, ∀ᶠ t in atTop, ‖x t - xBar‖ ≤ rLevel / Real.sqrt lamTildeMin + ε := by
      intro ε hε
      filter_upwards [hev_sharp ε hε] with t ht
      have hle : (Real.sqrt lamTildeMax / Real.sqrt lamTildeMin) * (α / β) ≤
          rLevel / Real.sqrt lamTildeMin := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (le_max_right _ _) hsqMinPos.le
      linarith
    refine ⟨hinv, hglob, hev, fun _ ↦ ⟨?_, hev_sharp⟩,
      fun hge ↦ False.elim (not_le_of_gt hβlt hge)⟩
    intro t
    have h := affine_seq_bound hρ0 hρ1 hstep_ρ t
    rwa [hfp] at h
  · push Not at hβlt
    have hc1 : 1 ≤ β / Real.sqrt lamTildeMax := (one_le_div hsqMaxPos).mpr hβlt
    have hcap : ∀ t : ℕ, V (t + 1) ≤ α :=
      affine_seq_one_step_of_ge_one hc1 hV_nonneg hstep_V
    have hVt_le : ∀ t : ℕ, V t ≤ max (V 0) α := by
      intro t
      cases t with
      | zero => exact le_max_left _ _
      | succ t => exact (hcap t).trans (le_max_right _ _)
    have hinv : ∀ (t₀ : ℕ) (R : ℝ), rLevel ≤ R → V t₀ ≤ R → ∀ k : ℕ, V (t₀ + k) ≤ R := by
      intro t₀ R hR ht₀ k
      cases k with
      | zero => simpa using ht₀
      | succ k =>
        rw [← Nat.add_assoc]
        exact (hcap (t₀ + k)).trans ((le_max_left _ _).trans hR)
    have hglob : ∀ t : ℕ, ‖x t - xBar‖ ≤ max (V 0) rLevel / Real.sqrt lamTildeMin := by
      intro t
      have hVt : V t ≤ max (V 0) rLevel :=
        (hVt_le t).trans (max_le_max le_rfl (le_max_left _ _))
      exact (hnorm_le_V t).trans (div_le_div_of_nonneg_right hVt hsqMinPos.le)
    have hev_sharp : ∀ ε > 0, ∀ᶠ t in atTop, ‖x t - xBar‖ ≤ α / Real.sqrt lamTildeMin + ε := by
      intro ε hε
      filter_upwards [eventually_ge_atTop 1] with t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [Nat.add_comm 1 k]
      calc ‖x (k + 1) - xBar‖ ≤ V (k + 1) / Real.sqrt lamTildeMin := hnorm_le_V (k + 1)
        _ ≤ α / Real.sqrt lamTildeMin := div_le_div_of_nonneg_right (hcap k) hsqMinPos.le
        _ ≤ α / Real.sqrt lamTildeMin + ε := le_add_of_nonneg_right hε.le
    have hev : ∀ ε > 0, ∀ᶠ t in atTop, ‖x t - xBar‖ ≤ rLevel / Real.sqrt lamTildeMin + ε := by
      intro ε hε
      filter_upwards [hev_sharp ε hε] with t ht
      have hle : α / Real.sqrt lamTildeMin ≤ rLevel / Real.sqrt lamTildeMin :=
        div_le_div_of_nonneg_right (le_max_left _ _) hsqMinPos.le
      linarith
    exact ⟨hinv, hglob, hev, fun hlt ↦ False.elim (not_lt_of_ge hβlt hlt),
      fun _ ↦ ⟨hcap, hev_sharp⟩⟩

/-- **Repaired Theorem 4.2 (`theorem:NNControl`)**: Under positive effective contraction margin
`0 < β` and uniform spectral bounds `0 < lamTildeMin ≤ λ_min(P̃(t)) ≤ λ_max(P̃(t)) ≤ lamTildeMax`
on `P̃(t) = P*(t) + ΔP(t)`:
1. Every Lyapunov sublevel set `{x | V(x, r, P̃(t)) ≤ R}` above `max α (√lamTildeMax * σ)` is
   positively invariant along the trajectory.
2. The tracking error `‖x(t) - xBar‖` is uniformly bounded for all `t ≥ 0`.
3. For every `ε > 0`, `‖x(t) - xBar‖` eventually enters and stays inside the Euclidean ball of
   radius `max α (√lamTildeMax * σ) / √lamTildeMin + ε` (with sharp geometric contraction at rate
   `ρ = 1 - β / √lamTildeMax` and asymptotic radius `(√lamTildeMax / √lamTildeMin) * σ + ε`
   whenever `β < √lamTildeMax`, and one-step capture `V(t + 1) ≤ α` whenever
   `√lamTildeMax ≤ β`). -/
theorem nnControl_repaired_stability {n q : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ}
    {𝕏 : Set (EuclideanSpace ℝ (Fin n))} {μg : ℝ}
    (hg : IsInputGainLipschitzOn g 𝕏 μg)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xBar : EuclideanSpace ℝ (Fin n)}
    (hx𝕏 : ∀ t, x t ∈ 𝕏) (hxBar : xBar ∈ 𝕏)
    {uStar Δu : ℕ → EuclideanSpace ℝ (Fin q)}
    {PStar ΔP : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {θ δ lamMin lamMax ΔPBar ΔuBar ΔStarP lamTildeMin lamTildeMax : ℝ}
    (hfeas : ∀ t, IsOneStepFeasible f g θ (x t) xBar (uStar t) (PStar t)) (hθ : 0 ≤ θ)
    (hlamMin0 : 0 < lamMin) (hlamMin : ∀ t, lamMin ≤ (hfeas t).1.isHermitian.minEigenvalue)
    (hlamMax : ∀ t, (hfeas t).1.isHermitian.maxEigenvalue ≤ lamMax)
    (hPTilde : ∀ t, (PStar t + ΔP t).PosSemidef)
    (hlamTildeMin0 : 0 < lamTildeMin)
    (hlamTildeMin : ∀ t, lamTildeMin ≤ (hPTilde t).isHermitian.minEigenvalue)
    (hlamTildeMax : ∀ t, (hPTilde t).isHermitian.maxEigenvalue ≤ lamTildeMax)
    (hx : ∀ t, x (t + 1) = closedLoopStep f g (x t) (uStar t + Δu t))
    (hlin : ∀ t, ‖f (x t) - (linearizedA f (x t)).toEuclideanLin (x t)‖ ≤ δ)
    (hΔP : ∀ t, ‖ΔP t‖ ≤ ΔPBar) (hΔu : ∀ t, ‖Δu t‖ ≤ ΔuBar)
    (hdrift : ∀ t, ‖PStar (t + 1) - PStar t‖ ≤ ΔStarP)
    (hβ : 0 < nnBeta θ lamMin lamMax ΔPBar ΔuBar ΔStarP μg) :
    let V : ℕ → ℝ := fun t ↦ lyapunovV (x t) xBar (PStar t + ΔP t)
    let α : ℝ := nnAlpha δ lamMax ΔPBar ΔuBar ΔStarP ‖g xBar‖
    let β : ℝ := nnBeta θ lamMin lamMax ΔPBar ΔuBar ΔStarP μg
    let σ : ℝ := nnSigma θ δ lamMin lamMax ΔPBar ΔuBar ΔStarP ‖g xBar‖ μg
    let rLevel : ℝ := max α (Real.sqrt lamTildeMax * σ)
    (∀ (t₀ : ℕ) (R : ℝ), rLevel ≤ R → V t₀ ≤ R → ∀ k : ℕ, V (t₀ + k) ≤ R) ∧
    (∀ t : ℕ, ‖x t - xBar‖ ≤ max (V 0) rLevel / Real.sqrt lamTildeMin) ∧
    (∀ ε > 0, ∀ᶠ t in atTop, ‖x t - xBar‖ ≤ rLevel / Real.sqrt lamTildeMin + ε) ∧
    (β < Real.sqrt lamTildeMax →
      let ρ := 1 - β / Real.sqrt lamTildeMax
      (∀ t : ℕ, V t ≤ ρ ^ t * V 0 + (Real.sqrt lamTildeMax * σ) * (1 - ρ ^ t)) ∧
      (∀ ε > 0, ∀ᶠ t in atTop,
        ‖x t - xBar‖ ≤ (Real.sqrt lamTildeMax / Real.sqrt lamTildeMin) * σ + ε)) ∧
    (Real.sqrt lamTildeMax ≤ β →
      (∀ t : ℕ, V (t + 1) ≤ α) ∧
      (∀ ε > 0, ∀ᶠ t in atTop, ‖x t - xBar‖ ≤ α / Real.sqrt lamTildeMin + ε)) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hlin 0)
  have hΔu0 : 0 ≤ ΔuBar := (norm_nonneg _).trans (hΔu 0)
  have hα0 : 0 ≤ nnAlpha δ lamMax ΔPBar ΔuBar ΔStarP ‖g xBar‖ :=
    nnAlpha_nonneg hδ0 hΔu0 (norm_nonneg _)
  have hstep : ∀ t, lyapunovV (x (t + 1)) xBar (PStar (t + 1) + ΔP (t + 1)) -
      lyapunovV (x t) xBar (PStar t + ΔP t) ≤
      nnAlpha δ lamMax ΔPBar ΔuBar ΔStarP ‖g xBar‖ -
        nnBeta θ lamMin lamMax ΔPBar ΔuBar ΔStarP μg * ‖x t - xBar‖ := fun t ↦
    nnDeltaV_affine_bound hg hx𝕏 hxBar t (hfeas t) hθ hlamMin0 (hlamMin t) (hlamMax t)
      (hfeas (t + 1)).1.posSemidef (hlamMax (t + 1)) (hPTilde (t + 1)) (hx t) (hlin t)
      (hΔP t) (hΔP (t + 1)) (hΔu t) (hdrift t)
  simpa only [nnSigma_def] using
    lyapunov_repaired_core hPTilde hlamTildeMin0 hlamTildeMin hlamTildeMax hα0 hβ hstep

/-- **Positive-invariant Lyapunov sublevel ellipsoid (`Dynamics.IsPositiveInvariantSet`)**:
when `PStar` and `ΔP` are time-invariant (`P̃ = PStar + ΔP` positive semidefinite with
`λ_max(P̃) ≤ lamTildeMax`), `β < √lamTildeMax`, `√lamTildeMax * σ ≤ R`, and
`Matrix.weightedClosedBall (PStar + ΔP) xBar R ⊆ 𝕏`, the weighted closed ball
`Matrix.weightedClosedBall (PStar + ΔP) xBar R` is positively invariant inside `𝕏` under the NN
feedback map `x ↦ closedLoopStep f g x (uStarFn x + ΔuFn x)`. -/
theorem nnControl_constMetric_positiveInvariantSet {n q : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ}
    {𝕏 : Set (EuclideanSpace ℝ (Fin n))} {μg : ℝ}
    (hg : IsInputGainLipschitzOn g 𝕏 μg)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ 𝕏)
    {uStarFn ΔuFn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)}
    {PStar ΔP : Matrix (Fin n) (Fin n) ℝ}
    {θ δ lamMin lamMax ΔPBar ΔuBar lamTildeMax R : ℝ}
    (hfeas : ∀ x ∈ 𝕏, IsOneStepFeasible f g θ x xBar (uStarFn x) PStar) (hθ : 0 ≤ θ)
    (hlamMin0 : 0 < lamMin)
    (hlamMin : ∀ x (hx : x ∈ 𝕏), lamMin ≤ (hfeas x hx).1.isHermitian.minEigenvalue)
    (hlamMax : ∀ x (hx : x ∈ 𝕏), (hfeas x hx).1.isHermitian.maxEigenvalue ≤ lamMax)
    (hPTilde : (PStar + ΔP).PosSemidef)
    (hlamTildeMax : hPTilde.isHermitian.maxEigenvalue ≤ lamTildeMax)
    (hlin : ∀ x ∈ 𝕏, ‖f x - (linearizedA f x).toEuclideanLin x‖ ≤ δ)
    (hΔP : ‖ΔP‖ ≤ ΔPBar) (hΔu : ∀ x ∈ 𝕏, ‖ΔuFn x‖ ≤ ΔuBar)
    (hβ0 : 0 < nnBeta θ lamMin lamMax ΔPBar ΔuBar 0 μg)
    (hβlt : nnBeta θ lamMin lamMax ΔPBar ΔuBar 0 μg < Real.sqrt lamTildeMax)
    (hR : Real.sqrt lamTildeMax * nnSigma θ δ lamMin lamMax ΔPBar ΔuBar 0 ‖g xBar‖ μg ≤ R)
    (hsub𝕏 : Matrix.weightedClosedBall (PStar + ΔP) xBar R ⊆ 𝕏) :
    Dynamics.IsPositiveInvariantSet
      (fun x ↦ closedLoopStep f g x (uStarFn x + ΔuFn x))
      𝕏 (Matrix.weightedClosedBall (PStar + ΔP) xBar R) := by
  refine ⟨hsub𝕏, fun x hxBall ↦ ?_⟩
  have hx𝕏 : x ∈ 𝕏 := hsub𝕏 hxBall
  have hPStar : PStar.PosSemidef := (hfeas x hx𝕏).1.posSemidef
  have hlamMaxX : hPStar.isHermitian.maxEigenvalue ≤ lamMax := hlamMax x hx𝕏
  set α := nnAlpha δ lamMax ΔPBar ΔuBar 0 ‖g xBar‖
  set β := nnBeta θ lamMin lamMax ΔPBar ΔuBar 0 μg
  have haff : absWeightedNorm (PStar + ΔP)
      (closedLoopStep f g x (uStarFn x + ΔuFn x) - xBar) -
      absWeightedNorm (PStar + ΔP) (x - xBar) ≤ α - β * ‖x - xBar‖ := by
    have hsplit : closedLoopStep f g x (uStarFn x + ΔuFn x) - xBar =
        (closedLoopStep f g x (uStarFn x) - xBar) + (g x).toEuclideanLin (ΔuFn x) := by
      rw [closedLoopStep_def, closedLoopStep_def, map_add]
      abel
    have h1 : absWeightedNorm (PStar + ΔP)
        (closedLoopStep f g x (uStarFn x + ΔuFn x) - xBar) ≤
        absWeightedNorm (PStar + ΔP) (closedLoopStep f g x (uStarFn x) - xBar) +
          absWeightedNorm (PStar + ΔP) ((g x).toEuclideanLin (ΔuFn x)) := by
      rw [hsplit]
      exact absWeightedNorm_add_vec_le_of_posSemidef hPTilde _ _
    have h2 : absWeightedNorm (PStar + ΔP) (closedLoopStep f g x (uStarFn x) - xBar) ≤
        absWeightedNorm PStar (closedLoopStep f g x (uStarFn x) - xBar) +
          Real.sqrt ΔPBar * ‖closedLoopStep f g x (uStarFn x) - xBar‖ :=
      (absWeightedNorm_add_le PStar ΔP _).trans
        (add_le_add le_rfl ((absWeightedNorm_le_sqrt_l2OpNorm_mul_norm _ _).trans
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hΔP) (norm_nonneg _))))
    have h3 : absWeightedNorm PStar (x - xBar) - Real.sqrt ΔPBar * ‖x - xBar‖ ≤
        absWeightedNorm (PStar + ΔP) (x - xBar) := by
      have hlow := sub_absWeightedNorm_le_add PStar ΔP (x - xBar)
      have hrem : absWeightedNorm ΔP (x - xBar) ≤ Real.sqrt ΔPBar * ‖x - xBar‖ :=
        (absWeightedNorm_le_sqrt_l2OpNorm_mul_norm _ _).trans
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hΔP) (norm_nonneg _))
      linarith
    have h4 := optimalStep_lyapunov_descent_sameP (hfeas x hx𝕏) hlamMaxX (hlin x hx𝕏)
    have h5 := optimalStep_error_norm_le (hfeas x hx𝕏) hθ hlamMin0 (hlamMin x hx𝕏) hlamMaxX
      (hlin x hx𝕏)
    have h5' : Real.sqrt ΔPBar * ‖closedLoopStep f g x (uStarFn x) - xBar‖ ≤
        Real.sqrt ΔPBar * (δ + (Real.sqrt lamMax / Real.sqrt lamMin) * ‖x - xBar‖) :=
      mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg _)
    have h6 := nnInputError_weightedNorm_le hg hx𝕏 hxBar hPStar hlamMaxX hΔP (hΔu x hx𝕏)
    dsimp only [α, β]
    rw [nnAlpha_def, nnBeta_def, Real.sqrt_zero]
    linarith [show (Real.sqrt lamMax + 0 + Real.sqrt ΔPBar) * δ +
        (Real.sqrt lamMax + Real.sqrt ΔPBar) * ‖g xBar‖ * ΔuBar -
        (θ - Real.sqrt ΔPBar -
          (Real.sqrt ΔPBar + 0) * (Real.sqrt lamMax / Real.sqrt lamMin) -
          (Real.sqrt lamMax + Real.sqrt ΔPBar) * μg * ΔuBar) * ‖x - xBar‖ =
      (Real.sqrt lamMax * δ - θ * ‖x - xBar‖) +
        Real.sqrt ΔPBar * (δ + (Real.sqrt lamMax / Real.sqrt lamMin) * ‖x - xBar‖) +
        (Real.sqrt lamMax + Real.sqrt ΔPBar) * (‖g xBar‖ + μg * ‖x - xBar‖) * ΔuBar +
        Real.sqrt ΔPBar * ‖x - xBar‖ by ring]
  have hlamPos : 0 < lamTildeMax := by
    have hlt0 : 0 < Real.sqrt lamTildeMax := hβ0.trans hβlt
    by_contra hle
    push Not at hle
    rw [Real.sqrt_eq_zero_of_nonpos hle] at hlt0
    exact lt_irrefl 0 hlt0
  have hsqMaxPos : 0 < Real.sqrt lamTildeMax := Real.sqrt_pos.mpr hlamPos
  have hV_le : absWeightedNorm (PStar + ΔP) (x - xBar) ≤
      Real.sqrt lamTildeMax * ‖x - xBar‖ :=
    (absWeightedNorm_le_sqrt_maxEigenvalue_mul_norm hPTilde (x - xBar)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlamTildeMax) (norm_nonneg _))
  have hβV : (β / Real.sqrt lamTildeMax) * absWeightedNorm (PStar + ΔP) (x - xBar) ≤
      β * ‖x - xBar‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hsqMaxPos]
    calc β * absWeightedNorm (PStar + ΔP) (x - xBar)
        ≤ β * (Real.sqrt lamTildeMax * ‖x - xBar‖) := mul_le_mul_of_nonneg_left hV_le hβ0.le
      _ = β * ‖x - xBar‖ * Real.sqrt lamTildeMax := by ring
  have hdistX : absWeightedNorm (PStar + ΔP) (x - xBar) ≤ R := by
    rw [Matrix.mem_weightedClosedBall_iff, Matrix.weightedDist_def,
      ← absWeightedNorm_eq_weightedNorm_of_posSemidef hPTilde, ← absWeightedNorm_neg_vec,
      neg_sub] at hxBall
    exact hxBall
  have hαR : α ≤ (β / Real.sqrt lamTildeMax) * R := by
    have h1 : Real.sqrt lamTildeMax * (α / β) ≤ R := by
      simpa only [nnSigma_def, α, β] using hR
    rw [div_mul_eq_mul_div, le_div_iff₀ hsqMaxPos]
    have h2 : Real.sqrt lamTildeMax * α ≤ R * β := by
      have hmul := mul_le_mul_of_nonneg_left h1 hβ0.le
      have hne : β ≠ 0 := hβ0.ne'
      have heq : β * (Real.sqrt lamTildeMax * (α / β)) = Real.sqrt lamTildeMax * α := by
        field_simp
      linarith
    linarith
  have hcoeff : 0 ≤ 1 - β / Real.sqrt lamTildeMax :=
    sub_nonneg.mpr ((div_le_one hsqMaxPos).mpr hβlt.le)
  rw [Matrix.mem_weightedClosedBall_iff, Matrix.weightedDist_def,
    ← absWeightedNorm_eq_weightedNorm_of_posSemidef hPTilde, ← absWeightedNorm_neg_vec, neg_sub]
  have hstep1 : absWeightedNorm (PStar + ΔP)
      (closedLoopStep f g x (uStarFn x + ΔuFn x) - xBar) ≤
      (1 - β / Real.sqrt lamTildeMax) * absWeightedNorm (PStar + ΔP) (x - xBar) + α := by
    have : (1 - β / Real.sqrt lamTildeMax) * absWeightedNorm (PStar + ΔP) (x - xBar) + α =
        absWeightedNorm (PStar + ΔP) (x - xBar) + α -
          (β / Real.sqrt lamTildeMax) * absWeightedNorm (PStar + ΔP) (x - xBar) := by ring
    linarith
  calc absWeightedNorm (PStar + ΔP) (closedLoopStep f g x (uStarFn x + ΔuFn x) - xBar)
      ≤ (1 - β / Real.sqrt lamTildeMax) * absWeightedNorm (PStar + ΔP) (x - xBar) + α := hstep1
    _ ≤ (1 - β / Real.sqrt lamTildeMax) * R + (β / Real.sqrt lamTildeMax) * R :=
        add_le_add (mul_le_mul_of_nonneg_left hdistX hcoeff) hαR
    _ = R := by ring

/-- **Repaired Theorem 2.1**: For the nominal one-step-ahead predictive control law (`Δu = 0`,
`ΔP = 0`) with step-to-step metric drift `‖P*(t + 1) - P*(t)‖ ≤ ΔStarP` and positive effective
margin `β₀ = θ - √ΔStarP * (√lamMax / √lamMin) > 0`, the tracking error `‖x(t) - xBar‖` is
uniformly bounded for all `t ≥ 0` (incorporating the initial transient `V(0)` and conditioning
ratio `√lamMax / √lamMin`) and eventually enters every `ε`-neighborhood of the repaired
asymptotic radius. -/
theorem theorem_2_1_repaired {n q : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xBar : EuclideanSpace ℝ (Fin n)}
    {uStar : ℕ → EuclideanSpace ℝ (Fin q)}
    {PStar : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {θ δ lamMin lamMax ΔStarP : ℝ}
    (hfeas : ∀ t, IsOneStepFeasible f g θ (x t) xBar (uStar t) (PStar t)) (hθ : 0 ≤ θ)
    (hlamMin0 : 0 < lamMin) (hlamMin : ∀ t, lamMin ≤ (hfeas t).1.isHermitian.minEigenvalue)
    (hlamMax : ∀ t, (hfeas t).1.isHermitian.maxEigenvalue ≤ lamMax)
    (hx : ∀ t, x (t + 1) = closedLoopStep f g (x t) (uStar t))
    (hlin : ∀ t, ‖f (x t) - (linearizedA f (x t)).toEuclideanLin (x t)‖ ≤ δ)
    (hdrift : ∀ t, ‖PStar (t + 1) - PStar t‖ ≤ ΔStarP)
    (hβ : 0 < θ - Real.sqrt ΔStarP * (Real.sqrt lamMax / Real.sqrt lamMin)) :
    let V0 := lyapunovV (x 0) xBar (PStar 0)
    let α₀ := (Real.sqrt lamMax + Real.sqrt ΔStarP) * δ
    let β₀ := θ - Real.sqrt ΔStarP * (Real.sqrt lamMax / Real.sqrt lamMin)
    let rLevel := max α₀ (Real.sqrt lamMax * (α₀ / β₀))
    (∀ t : ℕ, ‖x t - xBar‖ ≤ max V0 rLevel / Real.sqrt lamMin) ∧
    (∀ ε > 0, ∀ᶠ t in atTop, ‖x t - xBar‖ ≤ rLevel / Real.sqrt lamMin + ε) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hlin 0)
  have hα0 : 0 ≤ (Real.sqrt lamMax + Real.sqrt ΔStarP) * δ :=
    mul_nonneg (by positivity) hδ0
  have hstep : ∀ t, lyapunovV (x (t + 1)) xBar (PStar (t + 1)) -
      lyapunovV (x t) xBar (PStar t) ≤
      (Real.sqrt lamMax + Real.sqrt ΔStarP) * δ -
        (θ - Real.sqrt ΔStarP * (Real.sqrt lamMax / Real.sqrt lamMin)) * ‖x t - xBar‖ := by
    intro t
    have h1 := optimalStep_lyapunov_descent_drift (hfeas t) hθ hlamMin0 (hlamMin t) (hlamMax t)
      (hlin t) (hdrift t)
    rw [lyapunovV_def, lyapunovV_def, hx t]
    exact h1
  obtain ⟨_, hglob, hev, _, _⟩ := lyapunov_repaired_core (fun t ↦ (hfeas t).1.posSemidef)
    hlamMin0 hlamMin hlamMax hα0 hβ hstep
  exact ⟨hglob, hev⟩

/-- **Repaired Theorem 2.1 (constant isotropic metric `P*(t) = I_n`)**: When `P*(t) = 1` and
`0 < θ < 1`, the tracking error satisfies `‖x(t) - xBar‖ ≤ max ‖x(0) - xBar‖ (δ / θ)` for all
`t ≥ 0`, and for every `ε > 0` eventually `‖x(t) - xBar‖ ≤ δ / θ + ε`. -/
theorem theorem_2_1_repaired_unit {n q : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xBar : EuclideanSpace ℝ (Fin n)}
    {uStar : ℕ → EuclideanSpace ℝ (Fin q)}
    {θ δ : ℝ}
    (hfeas : ∀ t, IsOneStepFeasible f g θ (x t) xBar (uStar t) 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hx : ∀ t, x (t + 1) = closedLoopStep f g (x t) (uStar t))
    (hlin : ∀ t, ‖f (x t) - (linearizedA f (x t)).toEuclideanLin (x t)‖ ≤ δ) :
    (∀ t : ℕ, ‖x t - xBar‖ ≤ max ‖x 0 - xBar‖ (δ / θ)) ∧
    (∀ ε > 0, ∀ᶠ t in atTop, ‖x t - xBar‖ ≤ δ / θ + ε) := by
  have hstep : ∀ t, ‖x (t + 1) - xBar‖ ≤ (1 - θ) * ‖x t - xBar‖ + δ := by
    intro t
    have h1 := optimalStep_lyapunov_descent_sameP (lamMax := 1) (hfeas t)
      (by simp only [Matrix.IsHermitian.maxEigenvalue_one, le_rfl]) (hlin t)
    rw [absWeightedNorm_one, absWeightedNorm_one, ← hx t, Real.sqrt_one, one_mul] at h1
    linarith
  have hρ0 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1.le
  have hρ1 : 1 - θ < 1 := sub_lt_self 1 hθ0
  have h1ρ : 1 - (1 - θ) = θ := by ring
  refine ⟨fun t ↦ ?_, fun ε hε ↦ ?_⟩
  · have h := affine_seq_le_max (v := fun t ↦ ‖x t - xBar‖) (α := δ) hρ0 hρ1 hstep t
    rwa [h1ρ] at h
  · have h := affine_seq_eventually_le (v := fun t ↦ ‖x t - xBar‖) (α := δ) hρ0 hρ1 hε hstep
    rwa [h1ρ] at h

/-- **Repaired Theorem 2.2**: Under the hypotheses of `nnControl_repaired_stability`, the
closed-loop NN tracking error `‖x(t) - xBar‖` remains uniformly bounded at all times and there
exists `ϑ > 0` such that `‖x(t) - xBar‖ ≤ ϑ` eventually as `t → ∞`. -/
theorem theorem_2_2_repaired {n q : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ}
    {𝕏 : Set (EuclideanSpace ℝ (Fin n))} {μg : ℝ}
    (hg : IsInputGainLipschitzOn g 𝕏 μg)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xBar : EuclideanSpace ℝ (Fin n)}
    (hx𝕏 : ∀ t, x t ∈ 𝕏) (hxBar : xBar ∈ 𝕏)
    {uStar Δu : ℕ → EuclideanSpace ℝ (Fin q)}
    {PStar ΔP : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {θ δ lamMin lamMax ΔPBar ΔuBar ΔStarP lamTildeMin lamTildeMax : ℝ}
    (hfeas : ∀ t, IsOneStepFeasible f g θ (x t) xBar (uStar t) (PStar t)) (hθ : 0 ≤ θ)
    (hlamMin0 : 0 < lamMin) (hlamMin : ∀ t, lamMin ≤ (hfeas t).1.isHermitian.minEigenvalue)
    (hlamMax : ∀ t, (hfeas t).1.isHermitian.maxEigenvalue ≤ lamMax)
    (hPTilde : ∀ t, (PStar t + ΔP t).PosSemidef)
    (hlamTildeMin0 : 0 < lamTildeMin)
    (hlamTildeMin : ∀ t, lamTildeMin ≤ (hPTilde t).isHermitian.minEigenvalue)
    (hlamTildeMax : ∀ t, (hPTilde t).isHermitian.maxEigenvalue ≤ lamTildeMax)
    (hx : ∀ t, x (t + 1) = closedLoopStep f g (x t) (uStar t + Δu t))
    (hlin : ∀ t, ‖f (x t) - (linearizedA f (x t)).toEuclideanLin (x t)‖ ≤ δ)
    (hΔP : ∀ t, ‖ΔP t‖ ≤ ΔPBar) (hΔu : ∀ t, ‖Δu t‖ ≤ ΔuBar)
    (hdrift : ∀ t, ‖PStar (t + 1) - PStar t‖ ≤ ΔStarP)
    (hβ : 0 < nnBeta θ lamMin lamMax ΔPBar ΔuBar ΔStarP μg) :
    (∃ B : ℝ, ∀ t : ℕ, ‖x t - xBar‖ ≤ B) ∧
    (∃ ϑ : ℝ, 0 < ϑ ∧ ∀ᶠ t in atTop, ‖x t - xBar‖ ≤ ϑ) := by
  obtain ⟨_, hglob, hev, _, _⟩ := nnControl_repaired_stability hg hx𝕏 hxBar hfeas hθ
    hlamMin0 hlamMin hlamMax hPTilde hlamTildeMin0 hlamTildeMin hlamTildeMax hx hlin
    hΔP hΔu hdrift hβ
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hlin 0)
  have hΔu0 : 0 ≤ ΔuBar := (norm_nonneg _).trans (hΔu 0)
  have hα0 : 0 ≤ nnAlpha δ lamMax ΔPBar ΔuBar ΔStarP ‖g xBar‖ :=
    nnAlpha_nonneg hδ0 hΔu0 (norm_nonneg _)
  have hσ0 : 0 ≤ nnSigma θ δ lamMin lamMax ΔPBar ΔuBar ΔStarP ‖g xBar‖ μg :=
    nnSigma_nonneg hα0 hβ
  have hr0 : 0 ≤ max (nnAlpha δ lamMax ΔPBar ΔuBar ΔStarP ‖g xBar‖)
      (Real.sqrt lamTildeMax * nnSigma θ δ lamMin lamMax ΔPBar ΔuBar ΔStarP ‖g xBar‖ μg) /
      Real.sqrt lamTildeMin :=
    div_nonneg (le_max_of_le_left hα0) (Real.sqrt_nonneg _)
  exact ⟨⟨_, hglob⟩, ⟨_, add_pos_of_nonneg_of_pos hr0 zero_lt_one, hev 1 zero_lt_one⟩⟩

end RepairedStability

end Papers.arxiv_2501_17333
