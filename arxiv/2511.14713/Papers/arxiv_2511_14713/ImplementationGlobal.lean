module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Werner, Ning Wan, Agnieszka Miedlar,
   "nlKrylov: A Unified Framework for Nonlinear GCR-type Krylov Subspace Methods",
   arXiv:2511.14713, https://arxiv.org/abs/2511.14713. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2511_14713.NestedMethods

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Practical Implementation and Global Matrix-Valued `GL-nlKrylov` Methods

Formalizes Section 6 and Appendices A.2--A.3 of Werner, Wan, and Miedlar (`arXiv:2511.14713`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Adaptive linear/nonlinear residual switching** (`\label{sec:adaptive}`,
  `\eqref{eq:res}`--`\eqref{eq:adaptiveswitch}`): nonlinear residual $r_{j+1}^{nl} = -f(x_{j+1})$,
  linearized residual $r_{j+1}^{lin} = r_j - V_j y_j$, cosine angle deviation
  $\theta_{j+1} = 1 - \langle r_{j+1}^{nl}, r_{j+1}^{lin} \rangle /
  (\|r_{j+1}^{nl}\| \|r_{j+1}^{lin}\|)$, Cauchy--Schwarz bounds $0 \le \theta_{j+1} \le 2$, and
  exact agreement on affine systems;
- **Automatic restart ill-conditioning monitor** (`\label{sec:restart}`, `\eqref{eq:restart}`):
  scalar error-bound recurrence $w_{j+1}$, restart threshold predicate $w_{j+1} > \tau$, reset
  formulas for $(P_{j+1}, V_{j+1}, w_{j+1})$, and inductive $\ell_\infty$ rounding-error
  propagation bound;
- **Armijo--Goldstein line search** (`\label{alg:linesearch}`, `\eqref{eq:armijogoldstein}`):
  directional slope estimation, sign-corrected descent direction selection, sufficient decrease
  predicate, initial step-size update heuristic, damped linear residual, and backtracking
  termination for Fr\'echet-differentiable maps;
- **Global matrix-valued `GL-nlKrylov` framework** (`\label{sec:changematrix}`,
  `\eqref{eq:blockmatvec}`,
  `\label{alg:GLnlKrylov}`--`\label{alg:GLnlLGMRESO}`): Frobenius inner product and trace
  identity, $\Diamond$-product, block inner product, $F$-orthogonality, deflated matrix operator,
  global Arnoldi relation, `GL-nlKrylov` / `GL-nlGCR` / `GL-nlGMRESR` / `GL-nlGCRO` /
  `GL-nlLGMRESO` iterations, and isometric vectorization equivalence with `nlKrylov`.

## Main declarations

- `Papers.arxiv_2511_14713.nonlinearResidual`, `Papers.arxiv_2511_14713.linearizedResidual`,
  `Papers.arxiv_2511_14713.cosineAngleDeviation`,
  `Papers.arxiv_2511_14713.SatisfiesAdaptiveSwitch`,
  `Papers.arxiv_2511_14713.cosineAngleDeviation_nonneg`,
  `Papers.arxiv_2511_14713.cosineAngleDeviation_le_two`,
  `Papers.arxiv_2511_14713.cosineAngleDeviation_self`.
- `Papers.arxiv_2511_14713.restartConditionNext`, `Papers.arxiv_2511_14713.restartConditionSeq`,
  `Papers.arxiv_2511_14713.NeedsAutomaticRestart`, `Papers.arxiv_2511_14713.restartResetP`,
  `Papers.arxiv_2511_14713.restartResetV`, `Papers.arxiv_2511_14713.restartResetW`,
  `Papers.arxiv_2511_14713.infNorm_roundingError_le_restartConditionNext`,
  `Papers.arxiv_2511_14713.infNorm_roundingErrorSeq_le_restartConditionSeq`.
- `Papers.arxiv_2511_14713.fdDirectionalSlope`,
  `Papers.arxiv_2511_14713.chooseDescentDirection`,
  `Papers.arxiv_2511_14713.SatisfiesArmijoGoldstein`,
  `Papers.arxiv_2511_14713.nextInitialStepSize`, `Papers.arxiv_2511_14713.dampedLinearResidual`,
  `Papers.arxiv_2511_14713.exists_armijoGoldstein_backtrack`.
- `Papers.arxiv_2511_14713.frobeniusInner`, `Papers.arxiv_2511_14713.frobeniusNorm`,
  `Papers.arxiv_2511_14713.frobeniusInner_eq_trace`, `Papers.arxiv_2511_14713.diamondMul`,
  `Papers.arxiv_2511_14713.blockFrobeniusInner`, `Papers.arxiv_2511_14713.IsFOrthogonal`,
  `Papers.arxiv_2511_14713.deflatedMatrixOp`, `Papers.arxiv_2511_14713.IsGlobalArnoldiRel`,
  `Papers.arxiv_2511_14713.GLnlKrylovSubroutine`, `Papers.arxiv_2511_14713.GLnlKrylovState`,
  `Papers.arxiv_2511_14713.glNlKrylovStep`, `Papers.arxiv_2511_14713.glNlKrylovRun`,
  `Papers.arxiv_2511_14713.glNlGCRRun`, `Papers.arxiv_2511_14713.glNlGMRESRRun`,
  `Papers.arxiv_2511_14713.glNlGCRORun`, `Papers.arxiv_2511_14713.glNlLGMRESORun`,
  `Papers.arxiv_2511_14713.matVecEquiv`,
  `Papers.arxiv_2511_14713.vectorizeGLState_glNlKrylovRun`.

## Source correspondence

Read against `nlKrylov_arxiv.tex` (`arXiv:2511.14713`):

- `\label{sec:adaptive}`, `\eqref{eq:res}`, `\eqref{eq:adaptiveswitch}`: `nonlinearResidual`,
  `linearizedResidual`, `cosineAngleDeviation`, `SatisfiesAdaptiveSwitch`,
  `cosineAngleDeviation_nonneg`, `cosineAngleDeviation_le_two`, `cosineAngleDeviation_self`,
  `nonlinearResidual_eq_linearizedResidual_of_affine`.
- `\label{sec:restart}`, `\eqref{eq:restart}`: `restartConditionNext`, `restartConditionSeq`,
  `NeedsAutomaticRestart`, `restartResetP`, `restartResetV`, `restartResetW`,
  `infNorm_roundingError_le_restartConditionNext`,
  `infNorm_roundingErrorSeq_le_restartConditionSeq`.
- `\label{alg:linesearch}`, `\eqref{eq:armijogoldstein}`: `fdDirectionalSlope`,
  `chooseDescentDirection`, `SatisfiesArmijoGoldstein`, `SatisfiesArmijoGoldsteinFD`,
  `nextInitialStepSize`, `dampedLinearResidual`, `exists_armijoGoldstein_backtrack`,
  `exists_armijoGoldsteinFD_backtrack`.
- `\label{sec:changematrix}`, `\eqref{eq:blockmatvec}`,
  `\label{alg:GLnlKrylov}`--`\label{alg:GLnlLGMRESO}`: `frobeniusInner`, `frobeniusNorm`,
  `frobeniusInner_eq_trace`, `diamondMul`, `blockFrobeniusInner`, `IsFOrthogonal`,
  `deflatedMatrixOp`, `IsGlobalArnoldiRel`, `GLnlKrylovSubroutine`, `GLnlKrylovState`,
  `glNlKrylovStep`, `glNlKrylovRun`, `glNlGCRRun`, `glNlGMRESRRun`, `glNlGCRORun`,
  `glNlLGMRESORun`, `matVecEquiv`, `vectorizeGLState_glNlKrylovRun`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_14713

open scoped InnerProductSpace Matrix

section AdaptiveSwitching

variable {n s : ℕ}

/-- Nonlinear residual $r_{j+1}^{nl} = -f(x_{j+1})$ (`eq:res`). -/
def nonlinearResidual (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xNext : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := -f xNext

theorem nonlinearResidual_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xNext : EuclideanSpace ℝ (Fin n)) : nonlinearResidual f xNext = -f xNext := rfl

/-- Linearized residual $r_{j+1}^{lin} = r_j - V_j y_j$ (`eq:res`). -/
noncomputable def linearizedResidual (r : EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin n) (Fin s) ℝ) (y : EuclideanSpace ℝ (Fin s)) :
    EuclideanSpace ℝ (Fin n) := r - V.toEuclideanLin y

theorem linearizedResidual_def (r : EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin n) (Fin s) ℝ) (y : EuclideanSpace ℝ (Fin s)) :
    linearizedResidual r V y = r - V.toEuclideanLin y := rfl

/-- Cosine angle deviation $\theta_{j+1} = 1 - \langle r_{j+1}^{nl}, r_{j+1}^{lin} \rangle /
(\|r_{j+1}^{nl}\| \|r_{j+1}^{lin}\|)$ (`eq:adaptiveswitch`). -/
noncomputable def cosineAngleDeviation (rNl rLin : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 - ⟪rNl, rLin⟫_ℝ / (‖rNl‖ * ‖rLin‖)

theorem cosineAngleDeviation_def (rNl rLin : EuclideanSpace ℝ (Fin n)) :
    cosineAngleDeviation rNl rLin = 1 - ⟪rNl, rLin⟫_ℝ / (‖rNl‖ * ‖rLin‖) := rfl

/-- Adaptive switching condition $\theta_{j+1} < \theta$ (`eq:adaptiveswitch`). -/
def SatisfiesAdaptiveSwitch (rNl rLin : EuclideanSpace ℝ (Fin n)) (θ : ℝ) : Prop :=
  cosineAngleDeviation rNl rLin < θ

theorem satisfiesAdaptiveSwitch_def (rNl rLin : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    SatisfiesAdaptiveSwitch rNl rLin θ ↔ cosineAngleDeviation rNl rLin < θ := Iff.rfl

/-- By Cauchy--Schwarz, the cosine angle deviation is always nonnegative. -/
theorem cosineAngleDeviation_nonneg (rNl rLin : EuclideanSpace ℝ (Fin n)) :
    0 ≤ cosineAngleDeviation rNl rLin := by
  rw [cosineAngleDeviation_def]
  have hcs : ⟪rNl, rLin⟫_ℝ ≤ ‖rNl‖ * ‖rLin‖ := real_inner_le_norm rNl rLin
  have hdiv : ⟪rNl, rLin⟫_ℝ / (‖rNl‖ * ‖rLin‖) ≤ 1 :=
    div_le_one_of_le₀ hcs (mul_nonneg (norm_nonneg rNl) (norm_nonneg rLin))
  linarith

/-- By Cauchy--Schwarz, the cosine angle deviation never exceeds $2$ for nonzero residuals. -/
theorem cosineAngleDeviation_le_two {rNl rLin : EuclideanSpace ℝ (Fin n)}
    (hrNl : rNl ≠ 0) (hrLin : rLin ≠ 0) : cosineAngleDeviation rNl rLin ≤ 2 := by
  rw [cosineAngleDeviation_def]
  have habs : |⟪rNl, rLin⟫_ℝ| ≤ ‖rNl‖ * ‖rLin‖ := abs_real_inner_le_norm rNl rLin
  have hneg : -(‖rNl‖ * ‖rLin‖) ≤ ⟪rNl, rLin⟫_ℝ := (abs_le.mp habs).1
  have hpos : 0 < ‖rNl‖ * ‖rLin‖ := mul_pos (norm_pos_iff.mpr hrNl) (norm_pos_iff.mpr hrLin)
  have hdiv : -1 ≤ ⟪rNl, rLin⟫_ℝ / (‖rNl‖ * ‖rLin‖) := (le_div_iff₀ hpos).mpr (by linarith)
  linarith

/-- For any nonzero residual $r$, `cosineAngleDeviation r r = 0`. -/
@[simp, grind =] theorem cosineAngleDeviation_self {r : EuclideanSpace ℝ (Fin n)} (hr : r ≠ 0) :
    cosineAngleDeviation r r = 0 := by
  rw [cosineAngleDeviation_def, real_inner_self_eq_norm_sq, sq]
  have hpos : ‖r‖ * ‖r‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hr) (norm_ne_zero_iff.mpr hr)
  rw [div_self hpos, sub_self]

/-- Any nonzero residual satisfies the adaptive switch condition against itself for every
threshold $\theta > 0$. -/
theorem satisfiesAdaptiveSwitch_self_of_pos {r : EuclideanSpace ℝ (Fin n)} (hr : r ≠ 0)
    {θ : ℝ} (hθ : 0 < θ) : SatisfiesAdaptiveSwitch r r θ := by
  rw [satisfiesAdaptiveSwitch_def, cosineAngleDeviation_self hr]
  exact hθ

/-- On an affine system $f(x) = A x - b$ with $V = A P$ and $r = -f(x)$, the nonlinear residual
at $x + P y$ coincides identically with the linearized residual $r - V y$. -/
theorem nonlinearResidual_eq_linearizedResidual_of_affine
    (A : Matrix (Fin n) (Fin n) ℝ) (b x : EuclideanSpace ℝ (Fin n))
    (P V : Matrix (Fin n) (Fin s) ℝ) (hVP : V = A * P)
    (y : EuclideanSpace ℝ (Fin s)) :
    nonlinearResidual (fun z ↦ A.toEuclideanLin z - b) (x + P.toEuclideanLin y) =
      linearizedResidual (-(A.toEuclideanLin x - b)) V y := by
  rw [nonlinearResidual_def, linearizedResidual_def, map_add, hVP, toEuclideanLin_mul_apply]
  abel

/-- On an affine system $f(x) = A x - b$ with $V = A P$, whenever the next residual is nonzero
and $\theta > 0$, the adaptive switching condition holds automatically. -/
theorem satisfiesAdaptiveSwitch_of_affine
    (A : Matrix (Fin n) (Fin n) ℝ) (b x : EuclideanSpace ℝ (Fin n))
    (P V : Matrix (Fin n) (Fin s) ℝ) (hVP : V = A * P)
    (y : EuclideanSpace ℝ (Fin s))
    (hr : nonlinearResidual (fun z ↦ A.toEuclideanLin z - b) (x + P.toEuclideanLin y) ≠ 0)
    {θ : ℝ} (hθ : 0 < θ) :
    SatisfiesAdaptiveSwitch
      (nonlinearResidual (fun z ↦ A.toEuclideanLin z - b) (x + P.toEuclideanLin y))
      (linearizedResidual (-(A.toEuclideanLin x - b)) V y) θ := by
  rw [← nonlinearResidual_eq_linearizedResidual_of_affine A b x P V hVP y]
  exact satisfiesAdaptiveSwitch_self_of_pos hr hθ

end AdaptiveSwitching

section AutomaticRestart

/-- Entrywise $\ell_\infty$ norm $\|v\|_\infty = \max_i |v_i|$ on `EuclideanSpace ℝ (Fin n)`. -/
def vecInfNorm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : ℝ := ‖v.ofLp‖

theorem vecInfNorm_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : vecInfNorm v = ‖v.ofLp‖ := rfl

theorem vecInfNorm_nonneg {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ vecInfNorm v :=
  norm_nonneg v.ofLp

theorem abs_apply_le_vecInfNorm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |v i| ≤ vecInfNorm v := by
  rw [vecInfNorm_def, ← Real.norm_eq_abs]
  exact norm_le_pi_norm v.ofLp i

theorem vecInfNorm_le_of_forall {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i : Fin n, |v i| ≤ B) : vecInfNorm v ≤ B := by
  rw [vecInfNorm_def, pi_norm_le_iff_of_nonneg hB]
  intro i
  rw [Real.norm_eq_abs]
  exact h i

/-- Single-step ill-conditioning monitor recurrence
$w_{j+1} = \frac{1}{\|\widehat{v}\|}\left(C \|\widehat{p}\|_\infty +
\sum_{i=j_k}^j |\beta_i| w_i\right)$ (`eq:restart`). -/
noncomputable def restartConditionNext {s : ℕ} (C vHatNorm pHatInf : ℝ)
    (betas wWindow : Fin s → ℝ) : ℝ :=
  (C * pHatInf + ∑ i : Fin s, |betas i| * wWindow i) / vHatNorm

theorem restartConditionNext_def {s : ℕ} (C vHatNorm pHatInf : ℝ)
    (betas wWindow : Fin s → ℝ) :
    restartConditionNext C vHatNorm pHatInf betas wWindow =
      (C * pHatInf + ∑ i : Fin s, |betas i| * wWindow i) / vHatNorm := rfl

theorem restartConditionNext_nonneg {s : ℕ} {C vHatNorm pHatInf : ℝ}
    {betas wWindow : Fin s → ℝ}
    (hC : 0 ≤ C) (hp : 0 ≤ pHatInf) (hv : 0 < vHatNorm)
    (hw : ∀ i : Fin s, 0 ≤ wWindow i) :
    0 ≤ restartConditionNext C vHatNorm pHatInf betas wWindow := by
  rw [restartConditionNext_def]
  refine div_nonneg ?_ (le_of_lt hv)
  exact add_nonneg (mul_nonneg hC hp)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hw i))

/-- Full scalar ill-conditioning monitor sequence $\{w_j\}_{j \ge 0}$ with $w_0 = 0$
(`eq:restart`), where `betaSeq j` holds the MGS coefficients across `[truncStart j k, j]`. -/
noncomputable def restartConditionSeq (C : ℝ) (k : ℕ)
    (vHatNormSeq pHatInfSeq : ℕ → ℝ)
    (betaSeq : ∀ j : ℕ, Fin (windowWidth j k) → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 =>
    restartConditionNext C (vHatNormSeq (j + 1)) (pHatInfSeq (j + 1)) (betaSeq j)
      (fun c : Fin (windowWidth j k) ↦
        restartConditionSeq C k vHatNormSeq pHatInfSeq betaSeq (truncStart j k + c.1))
termination_by j => j
decreasing_by exact truncStart_add_lt_succ c.2

@[simp, grind =] theorem restartConditionSeq_zero (C : ℝ) (k : ℕ)
    (vHatNormSeq pHatInfSeq : ℕ → ℝ) (betaSeq : ∀ j : ℕ, Fin (windowWidth j k) → ℝ) :
    restartConditionSeq C k vHatNormSeq pHatInfSeq betaSeq 0 = 0 := by simp [restartConditionSeq]

@[simp, grind =] theorem restartConditionSeq_succ (C : ℝ) (k : ℕ)
    (vHatNormSeq pHatInfSeq : ℕ → ℝ) (betaSeq : ∀ j : ℕ, Fin (windowWidth j k) → ℝ) (j : ℕ) :
    restartConditionSeq C k vHatNormSeq pHatInfSeq betaSeq (j + 1) =
      restartConditionNext C (vHatNormSeq (j + 1)) (pHatInfSeq (j + 1)) (betaSeq j)
        (fun c : Fin (windowWidth j k) ↦
          restartConditionSeq C k vHatNormSeq pHatInfSeq betaSeq (truncStart j k + c.1)) := by
  rw [restartConditionSeq]

theorem restartConditionSeq_nonneg (C : ℝ) (k : ℕ)
    (vHatNormSeq pHatInfSeq : ℕ → ℝ) (betaSeq : ∀ j : ℕ, Fin (windowWidth j k) → ℝ)
    (hC : 0 ≤ C) (hp : ∀ j : ℕ, 0 ≤ pHatInfSeq (j + 1))
    (hv : ∀ j : ℕ, 0 < vHatNormSeq (j + 1)) (j : ℕ) :
    0 ≤ restartConditionSeq C k vHatNormSeq pHatInfSeq betaSeq j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => simp
    | succ m =>
      rw [restartConditionSeq_succ]
      exact restartConditionNext_nonneg hC (hp m) (hv m) fun c ↦ ih _ (truncStart_add_lt_succ c.2)

/-- Automatic restart trigger predicate $w_{j+1} > \tau$ (`sec:restart`). -/
def NeedsAutomaticRestart (w τ : ℝ) : Prop := τ < w

theorem needsAutomaticRestart_def (w τ : ℝ) : NeedsAutomaticRestart w τ ↔ τ < w := Iff.rfl

/-- Reset direction $P_{j+1} = \widehat{p} / \|J_f(x_{j+1})\widehat{p}\|$ on automatic restart
(`sec:restart`). -/
noncomputable def restartResetP {n : ℕ}
    (JfNext : Matrix (Fin n) (Fin n) ℝ) (pHat : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := ‖JfNext.toEuclideanLin pHat‖⁻¹ • pHat

theorem restartResetP_def {n : ℕ}
    (JfNext : Matrix (Fin n) (Fin n) ℝ) (pHat : EuclideanSpace ℝ (Fin n)) :
    restartResetP JfNext pHat = ‖JfNext.toEuclideanLin pHat‖⁻¹ • pHat := rfl

/-- Reset mapped direction $V_{j+1} = J_f(x_{j+1})\widehat{p} / \|J_f(x_{j+1})\widehat{p}\|$ on
automatic restart (`sec:restart`). -/
noncomputable def restartResetV {n : ℕ}
    (JfNext : Matrix (Fin n) (Fin n) ℝ) (pHat : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := ‖JfNext.toEuclideanLin pHat‖⁻¹ • JfNext.toEuclideanLin pHat

theorem restartResetV_def {n : ℕ}
    (JfNext : Matrix (Fin n) (Fin n) ℝ) (pHat : EuclideanSpace ℝ (Fin n)) :
    restartResetV JfNext pHat = ‖JfNext.toEuclideanLin pHat‖⁻¹ • JfNext.toEuclideanLin pHat := rfl

/-- Reset monitor scalar $w_{j+1} = C \|\widehat{p}\|_\infty / \|J_f(x_{j+1})\widehat{p}\|$ on
automatic restart (`sec:restart`). -/
noncomputable def restartResetW {n : ℕ} (C : ℝ)
    (JfNext : Matrix (Fin n) (Fin n) ℝ) (pHat : EuclideanSpace ℝ (Fin n)) : ℝ :=
  C * vecInfNorm pHat / ‖JfNext.toEuclideanLin pHat‖

theorem restartResetW_def {n : ℕ} (C : ℝ)
    (JfNext : Matrix (Fin n) (Fin n) ℝ) (pHat : EuclideanSpace ℝ (Fin n)) :
    restartResetW C JfNext pHat = C * vecInfNorm pHat / ‖JfNext.toEuclideanLin pHat‖ := rfl

theorem restartResetPV_eq_normalizeDirection {n : ℕ}
    (JfNext : Matrix (Fin n) (Fin n) ℝ) (pHat : EuclideanSpace ℝ (Fin n)) :
    (restartResetP JfNext pHat, restartResetV JfNext pHat) =
      normalizeDirection (pHat, JfNext.toEuclideanLin pHat) := rfl

theorem restartResetW_eq_restartConditionNext_empty {n : ℕ} (C : ℝ)
    (JfNext : Matrix (Fin n) (Fin n) ℝ) (pHat : EuclideanSpace ℝ (Fin n)) :
    restartResetW C JfNext pHat =
      restartConditionNext C ‖JfNext.toEuclideanLin pHat‖ (vecInfNorm pHat)
        (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 := by
  simp [restartResetW_def, restartConditionNext_def]

/-- Single-step rounding-error propagation bound (`[TangXHSX2024, Eq. (3.6)]`, `sec:restart`):
if $\widetilde{p}_{j+1} - p_{j+1} = \delta_{j+1} - \frac{1}{\|\widehat{v}\|} \sum_{i} \beta_i
\varepsilon_i$ with $\|\delta_{j+1}\|_\infty \le \frac{C}{\|\widehat{v}\|} \|\widehat{p}\|_\infty$
and $\|\varepsilon_i\|_\infty \le w_i$, then $\|\varepsilon_{j+1}\|_\infty \le w_{j+1}$. -/
theorem infNorm_roundingError_le_restartConditionNext {n s : ℕ}
    {C vHatNorm : ℝ} {pHat : EuclideanSpace ℝ (Fin n)} {betas wWindow : Fin s → ℝ}
    {epsWindow : Fin s → EuclideanSpace ℝ (Fin n)} {deltaNext : EuclideanSpace ℝ (Fin n)}
    (hv : 0 < vHatNorm) (hC : 0 ≤ C) (hw : ∀ i : Fin s, 0 ≤ wWindow i)
    (hdelta : vecInfNorm deltaNext ≤ (C / vHatNorm) * vecInfNorm pHat)
    (heps : ∀ i : Fin s, vecInfNorm (epsWindow i) ≤ wWindow i) :
    vecInfNorm (deltaNext - vHatNorm⁻¹ • ∑ i : Fin s, betas i • epsWindow i) ≤
      restartConditionNext C vHatNorm (vecInfNorm pHat) betas wWindow := by
  refine vecInfNorm_le_of_forall _
    (restartConditionNext_nonneg hC (vecInfNorm_nonneg pHat) hv hw) fun r ↦ ?_
  have hcoord : (deltaNext - vHatNorm⁻¹ • ∑ i : Fin s, betas i • epsWindow i) r =
      deltaNext r - vHatNorm⁻¹ * ∑ i : Fin s, betas i * epsWindow i r := by
    simp [Finset.sum_apply]
  rw [hcoord, restartConditionNext_def]
  have htri : |deltaNext r - vHatNorm⁻¹ * ∑ i : Fin s, betas i * epsWindow i r| ≤
      |deltaNext r| + |vHatNorm⁻¹ * ∑ i : Fin s, betas i * epsWindow i r| := abs_sub _ _
  have hsum : |∑ i : Fin s, betas i * epsWindow i r| ≤ ∑ i : Fin s, |betas i| * wWindow i := by
    calc |∑ i : Fin s, betas i * epsWindow i r|
        ≤ ∑ i : Fin s, |betas i * epsWindow i r| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin s, |betas i| * |epsWindow i r| :=
          Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin s, |betas i| * wWindow i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            ((abs_apply_le_vecInfNorm (epsWindow i) r).trans (heps i)) (abs_nonneg _)
  have hinv_nonneg : 0 ≤ vHatNorm⁻¹ := inv_nonneg.mpr (le_of_lt hv)
  have hscaled : |vHatNorm⁻¹ * ∑ i : Fin s, betas i * epsWindow i r| ≤
      vHatNorm⁻¹ * ∑ i : Fin s, |betas i| * wWindow i := by
    rw [abs_mul, abs_of_nonneg hinv_nonneg]; exact mul_le_mul_of_nonneg_left hsum hinv_nonneg
  have hdelta_r : |deltaNext r| ≤ (C / vHatNorm) * vecInfNorm pHat :=
    (abs_apply_le_vecInfNorm deltaNext r).trans hdelta
  have halg : (C / vHatNorm) * vecInfNorm pHat + vHatNorm⁻¹ * ∑ i : Fin s, |betas i| * wWindow i =
      (C * vecInfNorm pHat + ∑ i : Fin s, |betas i| * wWindow i) / vHatNorm := by ring
  linarith

/-- Inductive multi-step rounding-error bound: if $\varepsilon_0 = 0$ and at every step $j + 1$,
$\varepsilon_{j+1} = \delta_{j+1} - \|\widehat{v}_{j+1}\|^{-1} \sum_{c} \beta_{j,c}
\varepsilon_{j_k + c}$ with $\|\delta_{j+1}\|_\infty \le \frac{C}{\|\widehat{v}_{j+1}\|}
\|\widehat{p}_{j+1}\|_\infty$, then $\|\varepsilon_j\|_\infty \le w_j$ for all $j \ge 0$. -/
theorem infNorm_roundingErrorSeq_le_restartConditionSeq {n : ℕ}
    (C : ℝ) (k : ℕ) (vHatNormSeq : ℕ → ℝ) (pHatSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (betaSeq : ∀ j : ℕ, Fin (windowWidth j k) → ℝ)
    (deltaSeq epsSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (hC : 0 ≤ C) (hv : ∀ j : ℕ, 0 < vHatNormSeq (j + 1)) (heps0 : epsSeq 0 = 0)
    (hdelta : ∀ j : ℕ,
      vecInfNorm (deltaSeq (j + 1)) ≤ (C / vHatNormSeq (j + 1)) * vecInfNorm (pHatSeq (j + 1)))
    (hrec : ∀ j : ℕ, epsSeq (j + 1) = deltaSeq (j + 1) -
      (vHatNormSeq (j + 1))⁻¹ • ∑ c : Fin (windowWidth j k),
        betaSeq j c • epsSeq (truncStart j k + c.1)) (j : ℕ) :
    vecInfNorm (epsSeq j) ≤
      restartConditionSeq C k vHatNormSeq (fun m ↦ vecInfNorm (pHatSeq m)) betaSeq j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      rw [heps0, restartConditionSeq_zero]
      have h0 : vecInfNorm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [vecInfNorm_def]
      rw [h0]
    | succ m =>
      rw [hrec m, restartConditionSeq_succ]
      refine infNorm_roundingError_le_restartConditionNext (hv m) hC (fun c ↦ ?_) (hdelta m)
        (fun c ↦ ih _ (truncStart_add_lt_succ c.2))
      exact restartConditionSeq_nonneg C k vHatNormSeq (fun l ↦ vecInfNorm (pHatSeq l)) betaSeq
        hC (fun l ↦ vecInfNorm_nonneg _) hv _

end AutomaticRestart

section ArmijoGoldstein

variable {n s : ℕ}

/-- Finite-difference directional slope estimate
$\zeta_j^{(\ell)} = \frac{1}{\alpha} \langle r_j, f(x_j + \alpha d_j) + r_j \rangle$
(`alg:linesearch`, lines 1 and 8). -/
noncomputable def fdDirectionalSlope
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x r d : EuclideanSpace ℝ (Fin n)) (α : ℝ) : ℝ :=
  ⟪r, f (x + α • d) + r⟫_ℝ / α

theorem fdDirectionalSlope_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x r d : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    fdDirectionalSlope f x r d α = ⟪r, f (x + α • d) + r⟫_ℝ / α := rfl

/-- Sign-corrected descent direction selection (`alg:linesearch`, lines 2--4): if $\zeta < 0$,
negate both $d$ and $\zeta$; otherwise keep $(d, \zeta)$. -/
noncomputable def chooseDescentDirection (d : EuclideanSpace ℝ (Fin n)) (ζ : ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ :=
  if ζ < 0 then (-d, -ζ) else (d, ζ)

theorem chooseDescentDirection_def (d : EuclideanSpace ℝ (Fin n)) (ζ : ℝ) :
    chooseDescentDirection d ζ = if ζ < 0 then (-d, -ζ) else (d, ζ) := rfl

@[simp, grind =] theorem chooseDescentDirection_of_neg (d : EuclideanSpace ℝ (Fin n))
    {ζ : ℝ} (hζ : ζ < 0) : chooseDescentDirection d ζ = (-d, -ζ) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hζ h

@[simp, grind =] theorem chooseDescentDirection_of_nonneg (d : EuclideanSpace ℝ (Fin n))
    {ζ : ℝ} (hζ : 0 ≤ ζ) : chooseDescentDirection d ζ = (d, ζ) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hζ)

theorem chooseDescentDirection_snd_nonneg (d : EuclideanSpace ℝ (Fin n)) (ζ : ℝ) :
    0 ≤ (chooseDescentDirection d ζ).2 := by
  rw [chooseDescentDirection_def]
  split_ifs with h <;> linarith

theorem chooseDescentDirection_snd_pos (d : EuclideanSpace ℝ (Fin n)) {ζ : ℝ} (hζ : ζ ≠ 0) :
    0 < (chooseDescentDirection d ζ).2 := by
  rw [chooseDescentDirection_def]
  split_ifs with h
  · linarith
  · push Not at h
    exact lt_of_le_of_ne h (Ne.symm hζ)

theorem inner_chooseDescentDirection_linear
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (r d : EuclideanSpace ℝ (Fin n)) :
    ⟪r, L (chooseDescentDirection d ⟪r, L d⟫_ℝ).1⟫_ℝ =
      (chooseDescentDirection d ⟪r, L d⟫_ℝ).2 := by
  rw [chooseDescentDirection_def]
  split_ifs with h
  · simp [map_neg, inner_neg_right]
  · rfl

/-- Armijo--Goldstein sufficient decrease condition with explicit slope parameter $\zeta$:
$\|f(x + \alpha d)\|^2 \le \|r\|^2 - c_1 \alpha \zeta$ (`eq:armijogoldstein`, `alg:linesearch`). -/
noncomputable def SatisfiesArmijoGoldstein
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d r : EuclideanSpace ℝ (Fin n)) (c₁ α ζ : ℝ) : Prop :=
  ‖f (x + α • d)‖ ^ 2 ≤ ‖r‖ ^ 2 - c₁ * α * ζ

theorem satisfiesArmijoGoldstein_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d r : EuclideanSpace ℝ (Fin n)) (c₁ α ζ : ℝ) :
    SatisfiesArmijoGoldstein f x d r c₁ α ζ ↔
      ‖f (x + α • d)‖ ^ 2 ≤ ‖r‖ ^ 2 - c₁ * α * ζ := Iff.rfl

/-- Armijo--Goldstein sufficient decrease condition using `fdDirectionalSlope`
(`alg:linesearch`). -/
noncomputable def SatisfiesArmijoGoldsteinFD
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d r : EuclideanSpace ℝ (Fin n)) (c₁ α : ℝ) : Prop :=
  SatisfiesArmijoGoldstein f x d r c₁ α (fdDirectionalSlope f x r d α)

theorem satisfiesArmijoGoldsteinFD_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d r : EuclideanSpace ℝ (Fin n)) (c₁ α : ℝ) :
    SatisfiesArmijoGoldsteinFD f x d r c₁ α ↔
      ‖f (x + α • d)‖ ^ 2 ≤ ‖r‖ ^ 2 - c₁ * α * fdDirectionalSlope f x r d α := Iff.rfl

/-- Initial step-size update heuristic (`sec:implementation`):
$\alpha_{j+1}^{(0)} = \min\{1, 2\alpha_j^{(0)}\}$ if accepted on the first trial, and
$\alpha_j^{(0)} / 2$ otherwise. -/
noncomputable def nextInitialStepSize (α₀ : ℝ) (accepted : Bool) : ℝ :=
  if accepted then min 1 (2 * α₀) else α₀ / 2

theorem nextInitialStepSize_def (α₀ : ℝ) (accepted : Bool) :
    nextInitialStepSize α₀ accepted = if accepted then min 1 (2 * α₀) else α₀ / 2 := rfl

theorem nextInitialStepSize_pos {α₀ : ℝ} (hα₀ : 0 < α₀) (accepted : Bool) :
    0 < nextInitialStepSize α₀ accepted := by
  rw [nextInitialStepSize_def]
  cases accepted <;> simp [hα₀]

theorem nextInitialStepSize_le_one {α₀ : ℝ} (hα₀ : α₀ ≤ 1) (accepted : Bool) :
    nextInitialStepSize α₀ accepted ≤ 1 := by
  rw [nextInitialStepSize_def]
  cases accepted <;> simp
  linarith

/-- Backtracking halving step size $\alpha_j^{(\ell)} = \alpha_j^{(0)} / 2^\ell$
(`alg:linesearch`, line 7). -/
noncomputable def backtrackStepSize (α₀ : ℝ) (ℓ : ℕ) : ℝ := α₀ / (2 : ℝ) ^ ℓ

theorem backtrackStepSize_def (α₀ : ℝ) (ℓ : ℕ) :
    backtrackStepSize α₀ ℓ = α₀ / (2 : ℝ) ^ ℓ := rfl

@[simp, grind =] theorem backtrackStepSize_zero (α₀ : ℝ) :
    backtrackStepSize α₀ 0 = α₀ := by simp [backtrackStepSize_def]

@[simp, grind =] theorem backtrackStepSize_succ (α₀ : ℝ) (ℓ : ℕ) :
    backtrackStepSize α₀ (ℓ + 1) = backtrackStepSize α₀ ℓ / 2 := by
  rw [backtrackStepSize_def, backtrackStepSize_def, pow_succ, div_div]

theorem backtrackStepSize_pos {α₀ : ℝ} (hα₀ : 0 < α₀) (ℓ : ℕ) :
    0 < backtrackStepSize α₀ ℓ := div_pos hα₀ (pow_pos (by norm_num) ℓ)

/-- Damped linear residual $r_{j+1}^{lin} = r_j - \alpha_j V_j y_j$ (`sec:implementation`). -/
noncomputable def dampedLinearResidual (r : EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin n) (Fin s) ℝ) (y : EuclideanSpace ℝ (Fin s)) (α : ℝ) :
    EuclideanSpace ℝ (Fin n) := r - α • V.toEuclideanLin y

theorem dampedLinearResidual_def (r : EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin n) (Fin s) ℝ) (y : EuclideanSpace ℝ (Fin s)) (α : ℝ) :
    dampedLinearResidual r V y α = r - α • V.toEuclideanLin y := rfl

@[simp, grind =] theorem dampedLinearResidual_one (r : EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin n) (Fin s) ℝ) (y : EuclideanSpace ℝ (Fin s)) :
    dampedLinearResidual r V y 1 = linearizedResidual r V y := by
  simp [dampedLinearResidual_def, linearizedResidual_def]

@[simp, grind =] theorem dampedLinearResidual_zero (r : EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin n) (Fin s) ℝ) (y : EuclideanSpace ℝ (Fin s)) :
    dampedLinearResidual r V y 0 = r := by simp [dampedLinearResidual_def]

private lemma hasDerivAt_ray
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Jf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (d : EuclideanSpace ℝ (Fin n))
    (hf : HasFDerivAt f Jf x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • d)) (Jf d) 0 := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id 0
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using (hid.smul_const d).const_add x
  have hfx : HasFDerivAt f Jf (x + (0 : ℝ) • d) := by simpa using hf
  exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfx hline

private lemma hasDerivAt_norm_sq_ray
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Jf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x r : EuclideanSpace ℝ (Fin n)} (d : EuclideanSpace ℝ (Fin n))
    (hf : HasFDerivAt f Jf x) (hr : r = -f x) :
    HasDerivAt (fun t : ℝ ↦ ‖f (x + t • d)‖ ^ 2) (-2 * ⟪r, Jf d⟫_ℝ) 0 := by
  have h1 := HasDerivAt.norm_sq (hasDerivAt_ray d hf)
  have hfx : f (x + (0 : ℝ) • d) = -r := by simp [hr]
  rw [hfx, inner_neg_left] at h1
  convert h1 using 1
  ring

private lemma tendsto_backtrackStepSize_zero (α₀ : ℝ) :
    Filter.Tendsto (backtrackStepSize α₀) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun ℓ : ℕ ↦ ((1 / 2 : ℝ) ^ ℓ)) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul : Filter.Tendsto (fun ℓ : ℕ ↦ α₀ * ((1 / 2 : ℝ) ^ ℓ)) Filter.atTop (nhds (α₀ * 0)) :=
    hpow.const_mul α₀
  rw [mul_zero] at hmul
  refine hmul.congr fun ℓ ↦ ?_
  rw [backtrackStepSize_def, one_div, inv_pow, div_eq_mul_inv]

/-- **Armijo--Goldstein backtracking termination (`alg:linesearch`, `eq:armijogoldstein`)**:
if $f$ is Fr\'echet-differentiable at $x$ with derivative $J_f(x)$, $r = -f(x)$, $c_1 < 1$,
$\alpha_0 > 0$, and $d$ is a descent direction with $\zeta = \langle r, J_f(x) d \rangle > 0$,
then backtracking halving $\alpha = \alpha_0 / 2^\ell$ terminates at a finite index
$\ell \in \mathbb{N}$ satisfying
$\|f(x + \alpha d)\|^2 \le \|r\|^2 - c_1 \alpha \langle r, J_f(x) d \rangle$. -/
theorem exists_armijoGoldstein_backtrack
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Jf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x r d : EuclideanSpace ℝ (Fin n)} {c₁ α₀ : ℝ}
    (hf : HasFDerivAt f Jf x) (hr : r = -f x)
    (hc₁₁ : c₁ < 1) (hα₀ : 0 < α₀) (hζ : 0 < ⟪r, Jf d⟫_ℝ) :
    ∃ ℓ : ℕ, 0 < backtrackStepSize α₀ ℓ ∧
      SatisfiesArmijoGoldstein f x d r c₁ (backtrackStepSize α₀ ℓ) ⟪r, Jf d⟫_ℝ := by
  have hnsq := hasDerivAt_norm_sq_ray d hf hr
  have hlt : -2 * ⟪r, Jf d⟫_ℝ < -c₁ * ⟪r, Jf d⟫_ℝ := by nlinarith
  have hsl_nsq : Filter.Tendsto
      (fun t : ℝ ↦ t⁻¹ • (‖f (x + t • d)‖ ^ 2 - ‖f (x + (0 : ℝ) • d)‖ ^ 2))
      (nhdsWithin 0 {0}ᶜ) (nhds (-2 * ⟪r, Jf d⟫_ℝ)) := by
    simpa only [zero_add] using hasDerivAt_iff_tendsto_slope_zero.mp hnsq
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ,
      t⁻¹ • (‖f (x + t • d)‖ ^ 2 - ‖f (x + (0 : ℝ) • d)‖ ^ 2) < -c₁ * ⟪r, Jf d⟫_ℝ :=
    hsl_nsq.eventually (gt_mem_nhds hlt)
  have hbt_nhds : Filter.Tendsto (backtrackStepSize α₀) Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_backtrackStepSize_zero α₀)
      (Filter.Eventually.of_forall fun ℓ ↦ ne_of_gt (backtrackStepSize_pos hα₀ ℓ))
  obtain ⟨ℓ, hℓ⟩ := (hbt_nhds.eventually hev).exists
  have hα_pos : 0 < backtrackStepSize α₀ ℓ := backtrackStepSize_pos hα₀ ℓ
  refine ⟨ℓ, hα_pos, ?_⟩
  rw [satisfiesArmijoGoldstein_def]
  have hnorm0 : ‖f (x + (0 : ℝ) • d)‖ ^ 2 = ‖r‖ ^ 2 := by simp [hr]
  rw [hnorm0, smul_eq_mul] at hℓ
  have hmul := (mul_lt_mul_iff_of_pos_left hα_pos).mpr hℓ
  rw [mul_inv_cancel_left₀ (ne_of_gt hα_pos)] at hmul
  linarith

/-- Matrix-Jacobian corollary of `exists_armijoGoldstein_backtrack`. -/
theorem exists_armijoGoldstein_backtrack_matrix
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Jf : Matrix (Fin n) (Fin n) ℝ}
    {x r d : EuclideanSpace ℝ (Fin n)} {c₁ α₀ : ℝ}
    (hf : HasFDerivAt f Jf.toEuclideanLin.toContinuousLinearMap x) (hr : r = -f x)
    (hc₁₁ : c₁ < 1) (hα₀ : 0 < α₀) (hζ : 0 < ⟪r, Jf.toEuclideanLin d⟫_ℝ) :
    ∃ ℓ : ℕ, 0 < backtrackStepSize α₀ ℓ ∧
      SatisfiesArmijoGoldstein f x d r c₁ (backtrackStepSize α₀ ℓ) ⟪r, Jf.toEuclideanLin d⟫_ℝ := by
  have hζ' : 0 < ⟪r, Jf.toEuclideanLin.toContinuousLinearMap d⟫_ℝ := by
    simpa only [LinearMap.coe_toContinuousLinearMap'] using hζ
  simpa only [LinearMap.coe_toContinuousLinearMap'] using
    exists_armijoGoldstein_backtrack hf hr hc₁₁ hα₀ hζ'

/-- Armijo--Goldstein backtracking termination with the finite-difference directional slope
estimate `fdDirectionalSlope f x r d α` (`alg:linesearch`, lines 6--10). -/
theorem exists_armijoGoldsteinFD_backtrack
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Jf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x r d : EuclideanSpace ℝ (Fin n)} {c₁ α₀ : ℝ}
    (hf : HasFDerivAt f Jf x) (hr : r = -f x)
    (hc₁₀ : 0 < c₁) (hc₁₁ : c₁ < 1) (hα₀ : 0 < α₀) (hζ : 0 < ⟪r, Jf d⟫_ℝ) :
    ∃ ℓ : ℕ, 0 < backtrackStepSize α₀ ℓ ∧
      0 < fdDirectionalSlope f x r d (backtrackStepSize α₀ ℓ) ∧
      SatisfiesArmijoGoldsteinFD f x d r c₁ (backtrackStepSize α₀ ℓ) := by
  have hnsq := hasDerivAt_norm_sq_ray d hf hr
  have hlin : HasDerivAt (fun t : ℝ ↦ ⟪r, f (x + t • d)⟫_ℝ) ⟪r, Jf d⟫_ℝ 0 :=
    ((innerSL ℝ r).hasFDerivAt).comp_hasDerivAt (0 : ℝ) (hasDerivAt_ray d hf)
  let cMid : ℝ := (c₁ + 1) / 2
  have hcMid_gt : c₁ < cMid := by dsimp [cMid]; linarith
  have hcMid_lt : cMid < 1 := by dsimp [cMid]; linarith
  have hlt1 : -2 * ⟪r, Jf d⟫_ℝ < -cMid * ⟪r, Jf d⟫_ℝ := by nlinarith
  have hlt2 : c₁ * ⟪r, Jf d⟫_ℝ < cMid * ⟪r, Jf d⟫_ℝ := mul_lt_mul_of_pos_right hcMid_gt hζ
  have hsl_nsq : Filter.Tendsto
      (fun t : ℝ ↦ t⁻¹ • (‖f (x + t • d)‖ ^ 2 - ‖f (x + (0 : ℝ) • d)‖ ^ 2))
      (nhdsWithin 0 {0}ᶜ) (nhds (-2 * ⟪r, Jf d⟫_ℝ)) := by
    simpa only [zero_add] using hasDerivAt_iff_tendsto_slope_zero.mp hnsq
  have hsl_lin : Filter.Tendsto
      (fun t : ℝ ↦ t⁻¹ • (⟪r, f (x + t • d)⟫_ℝ - ⟪r, f (x + (0 : ℝ) • d)⟫_ℝ))
      (nhdsWithin 0 {0}ᶜ) (nhds ⟪r, Jf d⟫_ℝ) := by
    simpa only [zero_add] using hasDerivAt_iff_tendsto_slope_zero.mp hlin
  have hev1 : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ,
      t⁻¹ • (‖f (x + t • d)‖ ^ 2 - ‖f (x + (0 : ℝ) • d)‖ ^ 2) < -cMid * ⟪r, Jf d⟫_ℝ :=
    hsl_nsq.eventually (gt_mem_nhds hlt1)
  have hev2 : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ,
      0 < t⁻¹ • (⟪r, f (x + t • d)⟫_ℝ - ⟪r, f (x + (0 : ℝ) • d)⟫_ℝ) :=
    hsl_lin.eventually (lt_mem_nhds hζ)
  have hev3 : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ,
      c₁ * (t⁻¹ • (⟪r, f (x + t • d)⟫_ℝ - ⟪r, f (x + (0 : ℝ) • d)⟫_ℝ)) < cMid * ⟪r, Jf d⟫_ℝ :=
    (hsl_lin.const_mul c₁).eventually (gt_mem_nhds hlt2)
  have hbt_nhds : Filter.Tendsto (backtrackStepSize α₀) Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_backtrackStepSize_zero α₀)
      (Filter.Eventually.of_forall fun ℓ ↦ ne_of_gt (backtrackStepSize_pos hα₀ ℓ))
  obtain ⟨ℓ, hℓ1, hℓ2, hℓ3⟩ := (hbt_nhds.eventually (hev1.and (hev2.and hev3))).exists
  have hα_pos : 0 < backtrackStepSize α₀ ℓ := backtrackStepSize_pos hα₀ ℓ
  have hfd_eq : fdDirectionalSlope f x r d (backtrackStepSize α₀ ℓ) =
      (backtrackStepSize α₀ ℓ)⁻¹ •
        (⟪r, f (x + backtrackStepSize α₀ ℓ • d)⟫_ℝ - ⟪r, f (x + (0 : ℝ) • d)⟫_ℝ) := by
    have hfx : f (x + (0 : ℝ) • d) = -r := by simp [hr]
    rw [fdDirectionalSlope_def, hfx, inner_add_right, inner_neg_right, sub_neg_eq_add,
      smul_eq_mul, div_eq_inv_mul]
  refine ⟨ℓ, hα_pos, hfd_eq ▸ hℓ2, ?_⟩
  rw [satisfiesArmijoGoldsteinFD_def, hfd_eq]
  have hnorm0 : ‖f (x + (0 : ℝ) • d)‖ ^ 2 = ‖r‖ ^ 2 := by simp [hr]
  rw [hnorm0, smul_eq_mul] at hℓ1
  have hmul1 := (mul_lt_mul_iff_of_pos_left hα_pos).mpr hℓ1
  rw [mul_inv_cancel_left₀ (ne_of_gt hα_pos)] at hmul1
  have hmul3 : backtrackStepSize α₀ ℓ *
      (c₁ * ((backtrackStepSize α₀ ℓ)⁻¹ •
        (⟪r, f (x + backtrackStepSize α₀ ℓ • d)⟫_ℝ - ⟪r, f (x + (0 : ℝ) • d)⟫_ℝ))) ≤
      backtrackStepSize α₀ ℓ * (cMid * ⟪r, Jf d⟫_ℝ) :=
    mul_le_mul_of_nonneg_left (le_of_lt hℓ3) (le_of_lt hα_pos)
  linarith

end ArmijoGoldstein

section GlobalNlKrylov

open scoped Matrix.Norms.Frobenius

/-- Frobenius inner product $\langle X, Y \rangle_F = \sum_{i,j} X_{ij} Y_{ij}$ on
$\mathbb{R}^{n \times p}$ (`sec:changematrix`, `sec:globalnlkrylov`). -/
def frobeniusInner {n p : ℕ} (X Y : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin p, X i j * Y i j

theorem frobeniusInner_def {n p : ℕ} (X Y : Matrix (Fin n) (Fin p) ℝ) :
    frobeniusInner X Y = ∑ i : Fin n, ∑ j : Fin p, X i j * Y i j := rfl

/-- Trace characterization $\langle X, Y \rangle_F = \mathrm{tr}(X^T Y)$ (`sec:changematrix`). -/
theorem frobeniusInner_eq_trace {n p : ℕ} (X Y : Matrix (Fin n) (Fin p) ℝ) :
    frobeniusInner X Y = (Xᵀ * Y).trace := by
  simp only [frobeniusInner_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem frobeniusInner_comm {n p : ℕ} (X Y : Matrix (Fin n) (Fin p) ℝ) :
    frobeniusInner X Y = frobeniusInner Y X := by simp only [frobeniusInner_def, mul_comm]

theorem frobeniusInner_self_nonneg {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    0 ≤ frobeniusInner X X := by
  rw [frobeniusInner_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (X i j)

/-- Frobenius norm $\|X\|_F = \sqrt{\langle X, X \rangle_F}$ (`sec:globalnlkrylov`). -/
noncomputable def frobeniusNorm {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  Real.sqrt (frobeniusInner X X)

theorem frobeniusNorm_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    frobeniusNorm X = Real.sqrt (frobeniusInner X X) := rfl

theorem frobeniusNorm_nonneg {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : 0 ≤ frobeniusNorm X :=
  Real.sqrt_nonneg _

theorem frobeniusNorm_sq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    frobeniusNorm X ^ 2 = frobeniusInner X X := Real.sq_sqrt (frobeniusInner_self_nonneg X)

/-- $\Diamond$-product $\mathcal{U}_s \diamond \gamma = \sum_{i=1}^s \gamma_i U_i$
(`eq:blockmatvec`). -/
def diamondMul {n p s : ℕ} (U : Fin s → Matrix (Fin n) (Fin p) ℝ)
    (γ : EuclideanSpace ℝ (Fin s)) : Matrix (Fin n) (Fin p) ℝ :=
  ∑ i : Fin s, γ i • U i

theorem diamondMul_def {n p s : ℕ} (U : Fin s → Matrix (Fin n) (Fin p) ℝ)
    (γ : EuclideanSpace ℝ (Fin s)) : diamondMul U γ = ∑ i : Fin s, γ i • U i := rfl

@[simp, grind =] theorem diamondMul_zero_cols {n p : ℕ}
    (U : Fin 0 → Matrix (Fin n) (Fin p) ℝ) (γ : EuclideanSpace ℝ (Fin 0)) :
    diamondMul U γ = 0 := by simp [diamondMul_def]

/-- Block Frobenius inner product $\langle \mathcal{U}_s, W \rangle =
(\langle U_1, W \rangle, \dots, \langle U_s, W \rangle)^T \in \mathbb{R}^s$
(`sec:globalnlkrylov`). -/
noncomputable def blockFrobeniusInner {n p s : ℕ}
    (U : Fin s → Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin p) ℝ) : EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 (fun i : Fin s ↦ frobeniusInner (U i) W)

theorem blockFrobeniusInner_def {n p s : ℕ}
    (U : Fin s → Matrix (Fin n) (Fin p) ℝ) (W : Matrix (Fin n) (Fin p) ℝ) :
    blockFrobeniusInner U W = WithLp.toLp 2 (fun i : Fin s ↦ frobeniusInner (U i) W) := rfl

@[simp, grind =] theorem blockFrobeniusInner_apply {n p s : ℕ}
    (U : Fin s → Matrix (Fin n) (Fin p) ℝ) (W : Matrix (Fin n) (Fin p) ℝ) (i : Fin s) :
    blockFrobeniusInner U W i = frobeniusInner (U i) W := rfl

/-- Block Frobenius Gram matrix $\langle \mathcal{U}_s, \mathcal{U}_s \rangle \in
\mathbb{R}^{s \times s}$ (`sec:globalnlkrylov`). -/
def blockFrobeniusGram {n p s : ℕ}
    (U : Fin s → Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j ↦ frobeniusInner (U i) (U j)

theorem blockFrobeniusGram_def {n p s : ℕ}
    (U : Fin s → Matrix (Fin n) (Fin p) ℝ) :
    blockFrobeniusGram U = Matrix.of fun i j ↦ frobeniusInner (U i) (U j) := rfl

/-- $F$-orthogonality $\langle \mathcal{U}_s, \mathcal{U}_s \rangle = I_s$
(`sec:globalnlkrylov`). -/
def IsFOrthogonal {n p s : ℕ} (U : Fin s → Matrix (Fin n) (Fin p) ℝ) : Prop :=
  blockFrobeniusGram U = 1

theorem isFOrthogonal_def {n p s : ℕ} (U : Fin s → Matrix (Fin n) (Fin p) ℝ) :
    IsFOrthogonal U ↔ blockFrobeniusGram U = 1 := Iff.rfl

theorem isFOrthogonal_iff {n p s : ℕ} (U : Fin s → Matrix (Fin n) (Fin p) ℝ) :
    IsFOrthogonal U ↔
      (∀ i : Fin s, frobeniusNorm (U i) = 1) ∧
        (∀ i j : Fin s, i ≠ j → frobeniusInner (U i) (U j) = 0) := by
  rw [isFOrthogonal_def, blockFrobeniusGram_def]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hii : frobeniusInner (U i) (U i) = 1 := by simpa using congrFun (congrFun h i) i
      rw [frobeniusNorm_def, hii, Real.sqrt_one]
    · simpa [Matrix.one_apply_ne hij] using congrFun (congrFun h i) j
  · rintro ⟨hnorm, horth⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.of_apply, Matrix.one_apply_eq, ← frobeniusNorm_sq, hnorm i, one_pow]
    · rw [Matrix.of_apply, Matrix.one_apply_ne hij, horth i j hij]

/-- Deflated matrix operator
$\mathcal{A}^{\perp \mathcal{U}}(X) = \mathcal{A}(X) - \mathcal{U} \diamond
\langle \mathcal{U}, \mathcal{A}(X) \rangle$ (`sec:globalnlkrylov`). -/
noncomputable def deflatedMatrixOp {n p s : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (U : Fin s → Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  A X - diamondMul U (blockFrobeniusInner U (A X))

theorem deflatedMatrixOp_def {n p s : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (U : Fin s → Matrix (Fin n) (Fin p) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    deflatedMatrixOp A U X = A X - diamondMul U (blockFrobeniusInner U (A X)) := rfl

/-- When $\mathcal{U}$ is $F$-orthogonal, $\mathcal{A}^{\perp \mathcal{U}}(X)$ is
$F$-orthogonal to every block of $\mathcal{U}$. -/
theorem blockFrobeniusInner_deflatedMatrixOp_eq_zero {n p s : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    {U : Fin s → Matrix (Fin n) (Fin p) ℝ} (hU : IsFOrthogonal U)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    blockFrobeniusInner U (deflatedMatrixOp A U X) = 0 := by
  obtain ⟨hnorm, horth⟩ := (isFOrthogonal_iff U).mp hU
  ext i
  rw [PiLp.zero_apply, blockFrobeniusInner_apply, deflatedMatrixOp_def, diamondMul_def]
  have hsum :
      frobeniusInner (U i) (A X - ∑ k : Fin s, blockFrobeniusInner U (A X) k • U k) =
        frobeniusInner (U i) (A X) -
          ∑ k : Fin s, blockFrobeniusInner U (A X) k * frobeniusInner (U i) (U k) := by
    simp only [frobeniusInner_def, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin p)))
      (t := (Finset.univ : Finset (Fin s)))]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin s)))]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    exact mul_left_comm (U i r c) (blockFrobeniusInner U (A X) k) (U k r c)
  rw [hsum, Finset.sum_eq_single i]
  · rw [← frobeniusNorm_sq, hnorm i, one_pow, mul_one, blockFrobeniusInner_apply, sub_self]
  · intro k _ hki
    rw [horth i k (Ne.symm hki), mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Global Arnoldi relation $\mathcal{A} \mathcal{Q}_m = \mathcal{Q}_{m+1} \diamond
\underline{H}_m$ (`sec:glkrylov`). -/
def IsGlobalArnoldiRel {n p m : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (Q : Fin m → Matrix (Fin n) (Fin p) ℝ)
    (Q_ext : Fin (m + 1) → Matrix (Fin n) (Fin p) ℝ)
    (H_bar : Matrix (Fin (m + 1)) (Fin m) ℝ) : Prop :=
  ∀ c : Fin m,
    A (Q c) = diamondMul Q_ext (WithLp.toLp 2 (fun r : Fin (m + 1) ↦ H_bar r c))

theorem isGlobalArnoldiRel_def {n p m : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (Q : Fin m → Matrix (Fin n) (Fin p) ℝ)
    (Q_ext : Fin (m + 1) → Matrix (Fin n) (Fin p) ℝ)
    (H_bar : Matrix (Fin (m + 1)) (Fin m) ℝ) :
    IsGlobalArnoldiRel A Q Q_ext H_bar ↔
      ∀ c : Fin m,
        A (Q c) = diamondMul Q_ext (WithLp.toLp 2 (fun r : Fin (m + 1) ↦ H_bar r c)) := Iff.rfl

/-- Isometric column-major vectorization equivalence
$\mathrm{vec} : \mathbb{R}^{n \times p} \simeq_{\mathrm{li}} \mathbb{R}^{np}$ induced by
`finProdFinEquiv` (`sec:changematrix`, `sec:glkrylov`). -/
noncomputable def matVecEquiv (n p : ℕ) :
    Matrix (Fin n) (Fin p) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n * p)) where
  toFun X := WithLp.toLp 2 (fun idx : Fin (n * p) ↦
    X (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
  invFun x := Matrix.of fun r c ↦ x (finProdFinEquiv (r, c))
  left_inv X := by ext r c; simp
  right_inv x := by
    ext idx
    change x (finProdFinEquiv (finProdFinEquiv.symm idx)) = x idx
    rw [finProdFinEquiv.apply_symm_apply]
  map_add' X Y := by ext idx; rfl
  map_smul' a X := by ext idx; rfl
  norm_map' X := by
    rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    congr 1
    simp only [Real.rpow_two]
    change ∑ idx : Fin (n * p),
        ‖X (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2‖ ^ (2 : ℕ) =
      ∑ i : Fin n, ∑ j : Fin p, ‖X i j‖ ^ (2 : ℕ)
    rw [Fintype.sum_equiv finProdFinEquiv.symm
      (fun idx : Fin (n * p) ↦
        ‖X (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2‖ ^ (2 : ℕ))
      (fun rc : Fin n × Fin p ↦ ‖X rc.1 rc.2‖ ^ (2 : ℕ)) (fun _ ↦ rfl),
      Fintype.sum_prod_type]

@[simp, grind =] theorem matVecEquiv_apply (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ)
    (idx : Fin (n * p)) :
    matVecEquiv n p X idx = X (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := rfl

@[simp, grind =] theorem matVecEquiv_symm_apply (n p : ℕ)
    (x : EuclideanSpace ℝ (Fin (n * p))) (r : Fin n) (c : Fin p) :
    (matVecEquiv n p).symm x r c = x (finProdFinEquiv (r, c)) := rfl

theorem inner_matVecEquiv (n p : ℕ) (X Y : Matrix (Fin n) (Fin p) ℝ) :
    ⟪matVecEquiv n p X, matVecEquiv n p Y⟫_ℝ = frobeniusInner X Y := by
  simp only [PiLp.inner_apply, matVecEquiv_apply, frobeniusInner_def, RCLike.inner_apply,
    conj_trivial]
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun rc : Fin n × Fin p ↦ X rc.1 rc.2 * Y rc.1 rc.2) (fun _ ↦ mul_comm _ _),
    Fintype.sum_prod_type]

theorem norm_matVecEquiv (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) :
    ‖matVecEquiv n p X‖ = frobeniusNorm X := by
  rw [frobeniusNorm_def, ← inner_matVecEquiv, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- Matrix representation $\mathcal{M}_{\mathcal{A}} \in \mathbb{R}^{(np) \times (np)}$ of a
linear matrix operator $\mathcal{A} : \mathbb{R}^{n \times p} \to_{\mathbb{R}}
\mathbb{R}^{n \times p}$ (`sec:glkrylov`). -/
noncomputable def operatorToMatrix {n p : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin (n * p)) (Fin (n * p)) ℝ :=
  Matrix.of fun i j ↦
    matVecEquiv n p (A ((matVecEquiv n p).symm (WithLp.toLp 2 (Pi.single j 1)))) i

theorem operatorToMatrix_def {n p : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ) :
    operatorToMatrix A = Matrix.of fun i j ↦
      matVecEquiv n p (A ((matVecEquiv n p).symm (WithLp.toLp 2 (Pi.single j 1)))) i := rfl

/-- Vectorization identity $\mathrm{vec}(\mathcal{A}(X)) = \mathcal{M}_{\mathcal{A}}
\mathrm{vec}(X)$ (`sec:glkrylov`). -/
theorem toEuclideanLin_operatorToMatrix_apply {n p : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    (operatorToMatrix A).toEuclideanLin (matVecEquiv n p X) = matVecEquiv n p (A X) := by
  ext i
  rw [toEuclideanLin_coord]
  have hdecomp : matVecEquiv n p X = ∑ j : Fin (n * p),
      (matVecEquiv n p X j) • (WithLp.toLp 2 (Pi.single j (1 : ℝ)) :
        EuclideanSpace ℝ (Fin (n * p))) := by
    ext idx
    simp [Finset.sum_apply, Pi.single_apply]
  have hAX : matVecEquiv n p (A X) i =
      ∑ j : Fin (n * p), matVecEquiv n p X j *
        matVecEquiv n p (A ((matVecEquiv n p).symm (WithLp.toLp 2 (Pi.single j 1)))) i := by
    have hX : X = (matVecEquiv n p).symm (matVecEquiv n p X) :=
      ((matVecEquiv n p).symm_apply_apply X).symm
    conv_lhs => rw [hX, hdecomp, map_sum, map_sum, map_sum]
    simp [Finset.sum_apply]
  rw [hAX]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [operatorToMatrix_def, Matrix.of_apply, mul_comm]

/-- Inverse conjugation from an $(np) \times (np)$ matrix $J$ to a linear matrix operator on
$\mathbb{R}^{n \times p}$. -/
noncomputable def matrixToOperator {n p : ℕ}
    (J : Matrix (Fin (n * p)) (Fin (n * p)) ℝ) :
    Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ :=
  (matVecEquiv n p).symm.toLinearMap.comp
    (J.toEuclideanLin.comp (matVecEquiv n p).toLinearMap)

theorem matrixToOperator_operatorToMatrix {n p : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ) :
    matrixToOperator (operatorToMatrix A) = A := by
  ext X r c
  have h := toEuclideanLin_operatorToMatrix_apply A X
  have h' : (matVecEquiv n p).symm ((operatorToMatrix A).toEuclideanLin (matVecEquiv n p X)) =
      A X := by
    rw [h, (matVecEquiv n p).symm_apply_apply]
  exact congrFun (congrFun h' r) c

/-- Active window block $\mathcal{U}_j = [U_{j_k}, \dots, U_j]$ of a matrix history sequence
(`sec:glnlkrylov`). -/
def glWindowMatrix {n p : ℕ} (hist : ℕ → Matrix (Fin n) (Fin p) ℝ) (j k : ℕ) :
    Fin (windowWidth j k) → Matrix (Fin n) (Fin p) ℝ :=
  fun c ↦ hist (truncStart j k + c.1)

theorem glWindowMatrix_def {n p : ℕ} (hist : ℕ → Matrix (Fin n) (Fin p) ℝ) (j k : ℕ) :
    glWindowMatrix hist j k = fun c ↦ hist (truncStart j k + c.1) := rfl

theorem matVecEquiv_diamondMul_glWindowMatrix {n p : ℕ}
    (hist : ℕ → Matrix (Fin n) (Fin p) ℝ) (j k : ℕ)
    (y : EuclideanSpace ℝ (Fin (windowWidth j k))) :
    matVecEquiv n p (diamondMul (glWindowMatrix hist j k) y) =
      (windowMatrix (fun i ↦ matVecEquiv n p (hist i)) j k).toEuclideanLin y := by
  rw [diamondMul_def, map_sum, toEuclideanLin_windowMatrix_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, glWindowMatrix_def]

theorem blockFrobeniusInner_glWindowMatrix {n p : ℕ}
    (hist : ℕ → Matrix (Fin n) (Fin p) ℝ) (j k : ℕ) (R : Matrix (Fin n) (Fin p) ℝ) :
    blockFrobeniusInner (glWindowMatrix hist j k) R =
      (windowMatrix (fun i ↦ matVecEquiv n p (hist i)) j k)ᵀ.toEuclideanLin
        (matVecEquiv n p R) := by
  ext c
  rw [blockFrobeniusInner_apply, toEuclideanLin_transpose_windowMatrix_apply,
    inner_matVecEquiv, glWindowMatrix_def]

/-- Single global Modified Gram--Schmidt step using the Frobenius inner product
(`alg:GLnlKrylov`, lines 9--11). -/
def glMgsStep {n p : ℕ} (pHist vHist : ℕ → Matrix (Fin n) (Fin p) ℝ) (idx : ℕ)
    (pv : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ :=
  let β := frobeniusInner pv.2 (vHist idx)
  (pv.1 - β • pHist idx, pv.2 - β • vHist idx)

/-- Windowed global Modified Gram--Schmidt sweep (`alg:GLnlKrylov`, lines 9--11). -/
def glMgsWindow {n p : ℕ} (pHist vHist : ℕ → Matrix (Fin n) (Fin p) ℝ) (j k : ℕ)
    (pHat₀ vHat₀ : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ :=
  (List.finRange (windowWidth j k)).foldl
    (fun pv c ↦ glMgsStep pHist vHist (truncStart j k + c.1) pv) (pHat₀, vHat₀)

/-- Frobenius normalization of a matrix direction pair $(\widehat{P}, \widehat{V})$
(`alg:GLnlKrylov`, line 12). -/
noncomputable def glNormalizeDirection {n p : ℕ}
    (pv : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ :=
  ((frobeniusNorm pv.2)⁻¹ • pv.1, (frobeniusNorm pv.2)⁻¹ • pv.2)

private theorem matVecEquiv_glMgsStep {n p : ℕ}
    (pHist vHist : ℕ → Matrix (Fin n) (Fin p) ℝ) (idx : ℕ)
    (pv : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    (matVecEquiv n p (glMgsStep pHist vHist idx pv).1,
      matVecEquiv n p (glMgsStep pHist vHist idx pv).2) =
      mgsStep (fun i ↦ matVecEquiv n p (pHist i)) (fun i ↦ matVecEquiv n p (vHist i)) idx
        (matVecEquiv n p pv.1, matVecEquiv n p pv.2) := by
  simp [glMgsStep, mgsStep_def, inner_matVecEquiv, map_sub, map_smul]

private theorem matVecEquiv_glMgsWindow {n p : ℕ}
    (pHist vHist : ℕ → Matrix (Fin n) (Fin p) ℝ) (j k : ℕ)
    (pHat₀ vHat₀ : Matrix (Fin n) (Fin p) ℝ) :
    (matVecEquiv n p (glMgsWindow pHist vHist j k pHat₀ vHat₀).1,
      matVecEquiv n p (glMgsWindow pHist vHist j k pHat₀ vHat₀).2) =
      mgsWindow (fun i ↦ matVecEquiv n p (pHist i)) (fun i ↦ matVecEquiv n p (vHist i)) j k
        (matVecEquiv n p pHat₀) (matVecEquiv n p vHat₀) := by
  simp only [glMgsWindow, mgsWindow_def]
  have hfold : ∀ (l : List (Fin (windowWidth j k)))
      (pv : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ),
      (matVecEquiv n p
          (l.foldl (fun acc c ↦ glMgsStep pHist vHist (truncStart j k + c.1) acc) pv).1,
        matVecEquiv n p
          (l.foldl (fun acc c ↦ glMgsStep pHist vHist (truncStart j k + c.1) acc) pv).2) =
        l.foldl (fun acc c ↦ mgsStep (fun i ↦ matVecEquiv n p (pHist i))
          (fun i ↦ matVecEquiv n p (vHist i)) (truncStart j k + c.1) acc)
          (matVecEquiv n p pv.1, matVecEquiv n p pv.2) := by
    intro l
    induction l with
    | nil => intro pv; rfl
    | cons c cs ih =>
      intro pv
      simp only [List.foldl_cons]
      rw [ih, matVecEquiv_glMgsStep]
  exact hfold (List.finRange (windowWidth j k)) (pHat₀, vHat₀)

private theorem matVecEquiv_glNormalizeDirection {n p : ℕ}
    (pv : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    (matVecEquiv n p (glNormalizeDirection pv).1,
      matVecEquiv n p (glNormalizeDirection pv).2) =
      normalizeDirection (matVecEquiv n p pv.1, matVecEquiv n p pv.2) := by
  simp [glNormalizeDirection, normalizeDirection_def, ← norm_matVecEquiv, map_smul]

/-- Inner solver subroutine $\mathcal{SR}_j(R_j, L_F(X_j))$ for matrix-valued
`GL-nlKrylov(k)` (`alg:GLnlKrylov`). -/
abbrev GLnlKrylovSubroutine (n p : ℕ) :=
  ℕ → Matrix (Fin n) (Fin p) ℝ →
    (Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ) →
    Matrix (Fin n) (Fin p) ℝ

/-- State of a `GL-nlKrylov(k)` matrix iteration at outer step `step = j`
(`alg:GLnlKrylov`). -/
structure GLnlKrylovState (n p : ℕ) where
  /-- Outer iteration index $j$. -/
  step : ℕ
  /-- Current matrix iterate $X_j \in \mathbb{R}^{n \times p}$. -/
  X : Matrix (Fin n) (Fin p) ℝ
  /-- Current matrix residual $R_j \in \mathbb{R}^{n \times p}$. -/
  R : Matrix (Fin n) (Fin p) ℝ
  /-- History of matrix search directions $P_0, \dots, P_j$. -/
  pHist : ℕ → Matrix (Fin n) (Fin p) ℝ
  /-- History of mapped matrix directions $V_0, \dots, V_j$. -/
  vHist : ℕ → Matrix (Fin n) (Fin p) ℝ

/-- Initialization ($j = 0$) of `GL-nlKrylov(k)` (`alg:GLnlKrylov`, lines 1--4). -/
noncomputable def glNlKrylovInit {n p : ℕ}
    (F : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (LF : Matrix (Fin n) (Fin p) ℝ → (Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ))
    (sr : GLnlKrylovSubroutine n p) (X₀ : Matrix (Fin n) (Fin p) ℝ) :
    GLnlKrylovState n p :=
  let R₀ := -F X₀
  let pHat := sr 0 R₀ (LF X₀)
  let vHat := LF X₀ pHat
  let pv := glNormalizeDirection (pHat, vHat)
  { step := 0
    X := X₀
    R := R₀
    pHist := fun _ ↦ pv.1
    vHist := fun _ ↦ pv.2 }

/-- Single outer step $j \mapsto j + 1$ of `GL-nlKrylov(k)` (`alg:GLnlKrylov`, lines 5--14). -/
noncomputable def glNlKrylovStep {n p : ℕ}
    (F : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (LF : Matrix (Fin n) (Fin p) ℝ → (Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ))
    (sr : GLnlKrylovSubroutine n p) (k : ℕ) (st : GLnlKrylovState n p) :
    GLnlKrylovState n p :=
  let j := st.step
  let Vj := glWindowMatrix st.vHist j k
  let Pj := glWindowMatrix st.pHist j k
  let yj := blockFrobeniusInner Vj st.R
  let XNext := st.X + diamondMul Pj yj
  let RNext := -F XNext
  let pHat₀ := sr (j + 1) RNext (LF XNext)
  let vHat₀ := LF XNext pHat₀
  let pv := glNormalizeDirection (glMgsWindow st.pHist st.vHist j k pHat₀ vHat₀)
  { step := j + 1
    X := XNext
    R := RNext
    pHist := Function.update st.pHist (j + 1) pv.1
    vHist := Function.update st.vHist (j + 1) pv.2 }

/-- Sequence of `GL-nlKrylov(k)` matrix states $\{S_j\}_{j \ge 0}$ generated from $X_0$
(`alg:GLnlKrylov`). -/
noncomputable def glNlKrylovRun {n p : ℕ}
    (F : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (LF : Matrix (Fin n) (Fin p) ℝ → (Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ))
    (sr : GLnlKrylovSubroutine n p) (k : ℕ) (X₀ : Matrix (Fin n) (Fin p) ℝ) :
    ℕ → GLnlKrylovState n p
  | 0 => glNlKrylovInit F LF sr X₀
  | j + 1 => glNlKrylovStep F LF sr k (glNlKrylovRun F LF sr k X₀ j)

@[simp, grind =] theorem glNlKrylovRun_zero {n p : ℕ}
    (F : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (LF : Matrix (Fin n) (Fin p) ℝ → (Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ))
    (sr : GLnlKrylovSubroutine n p) (k : ℕ) (X₀ : Matrix (Fin n) (Fin p) ℝ) :
    glNlKrylovRun F LF sr k X₀ 0 = glNlKrylovInit F LF sr X₀ := rfl

@[simp, grind =] theorem glNlKrylovRun_succ {n p : ℕ}
    (F : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (LF : Matrix (Fin n) (Fin p) ℝ → (Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ))
    (sr : GLnlKrylovSubroutine n p) (k : ℕ) (X₀ : Matrix (Fin n) (Fin p) ℝ) (j : ℕ) :
    glNlKrylovRun F LF sr k X₀ (j + 1) =
      glNlKrylovStep F LF sr k (glNlKrylovRun F LF sr k X₀ j) := rfl

/-- Vectorization map sending a `GLnlKrylovState n p` to an `NlKrylovState (n * p)`
(`sec:changematrix`, `sec:glkrylov`). -/
noncomputable def vectorizeGLState {n p : ℕ} (st : GLnlKrylovState n p) :
    NlKrylovState (n * p) where
  step := st.step
  x := matVecEquiv n p st.X
  r := matVecEquiv n p st.R
  pHist := fun i ↦ matVecEquiv n p (st.pHist i)
  vHist := fun i ↦ matVecEquiv n p (st.vHist i)

/-- Vectorization of a matrix subroutine `GLnlKrylovSubroutine n p` to `InnerSubroutine (n * p)`. -/
noncomputable def vectorizeGLSubroutine {n p : ℕ} (sr : GLnlKrylovSubroutine n p) :
    InnerSubroutine (n * p) :=
  fun idx r J ↦ matVecEquiv n p (sr idx ((matVecEquiv n p).symm r) (matrixToOperator J))

/-- **Vectorization equivalence for `GL-nlKrylov(k)` (`sec:changematrix`, `sec:glkrylov`)**:
running `GL-nlKrylov(k)` on $F : \mathbb{R}^{n \times p} \to \mathbb{R}^{n \times p}$ with
Fr\'echet derivative $L_F$ and subroutine $\mathcal{SR}$ produces the exact isometric
vectorization of running `nlKrylov(k)` on $\mathrm{vec} \circ F \circ \mathrm{vec}^{-1}$ with
Jacobian $\mathcal{M}_{L_F}$ and vectorized subroutine. -/
theorem vectorizeGLState_glNlKrylovRun {n p : ℕ}
    (F : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (LF : Matrix (Fin n) (Fin p) ℝ → (Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ))
    (sr : GLnlKrylovSubroutine n p) (k : ℕ) (X₀ : Matrix (Fin n) (Fin p) ℝ) (j : ℕ) :
    vectorizeGLState (glNlKrylovRun F LF sr k X₀ j) =
      nlKrylovRun
        (fun x ↦ matVecEquiv n p (F ((matVecEquiv n p).symm x)))
        (fun x ↦ operatorToMatrix (LF ((matVecEquiv n p).symm x)))
        (vectorizeGLSubroutine sr) k (matVecEquiv n p X₀) j := by
  let fVec := fun x ↦ matVecEquiv n p (F ((matVecEquiv n p).symm x))
  let JfVec := fun x ↦ operatorToMatrix (LF ((matVecEquiv n p).symm x))
  let srVec := vectorizeGLSubroutine sr
  have hsr_eval : ∀ (idx : ℕ) (R X : Matrix (Fin n) (Fin p) ℝ),
      srVec idx (matVecEquiv n p R) (JfVec (matVecEquiv n p X)) =
        matVecEquiv n p (sr idx R (LF X)) := by
    intro idx R X
    simp [srVec, vectorizeGLSubroutine, JfVec, matrixToOperator_operatorToMatrix]
  have hLF_eval : ∀ (X Z : Matrix (Fin n) (Fin p) ℝ),
      (JfVec (matVecEquiv n p X)).toEuclideanLin (matVecEquiv n p Z) =
        matVecEquiv n p (LF X Z) := by
    intro X Z
    simp [JfVec, toEuclideanLin_operatorToMatrix_apply]
  induction j with
  | zero =>
    rw [glNlKrylovRun_zero, nlKrylovRun_zero]
    let p₀ := sr 0 (-F X₀) (LF X₀)
    let v₀ := LF X₀ p₀
    let pv₀ := glNormalizeDirection (p₀, v₀)
    let q₀ := srVec 0 (-fVec (matVecEquiv n p X₀)) (JfVec (matVecEquiv n p X₀))
    let w₀ := (JfVec (matVecEquiv n p X₀)).toEuclideanLin q₀
    let qw₀ := normalizeDirection (q₀, w₀)
    change (⟨0, matVecEquiv n p X₀, matVecEquiv n p (-F X₀),
      fun _ ↦ matVecEquiv n p pv₀.1, fun _ ↦ matVecEquiv n p pv₀.2⟩ : NlKrylovState (n * p)) =
      ⟨0, matVecEquiv n p X₀, -fVec (matVecEquiv n p X₀), fun _ ↦ qw₀.1, fun _ ↦ qw₀.2⟩
    have hr0 : -fVec (matVecEquiv n p X₀) = matVecEquiv n p (-F X₀) := by simp [fVec, map_neg]
    have hp0 : q₀ = matVecEquiv n p p₀ := by dsimp [q₀, p₀]; rw [hr0, hsr_eval]
    have hv0 : w₀ = matVecEquiv n p v₀ := by dsimp [w₀, v₀]; rw [hp0, hLF_eval]
    have hnorm0 := matVecEquiv_glNormalizeDirection (p₀, v₀)
    have hnorm0_1 : matVecEquiv n p pv₀.1 = qw₀.1 := by
      dsimp [pv₀, qw₀]; rw [hp0, hv0]; exact congrArg Prod.fst hnorm0
    have hnorm0_2 : matVecEquiv n p pv₀.2 = qw₀.2 := by
      dsimp [pv₀, qw₀]; rw [hp0, hv0]; exact congrArg Prod.snd hnorm0
    rw [hr0, hnorm0_1, hnorm0_2]
  | succ j ih =>
    rw [glNlKrylovRun_succ, nlKrylovRun_succ, ← ih]
    set st := glNlKrylovRun F LF sr k X₀ j
    let XNext := st.X + diamondMul (glWindowMatrix st.pHist st.step k)
      (blockFrobeniusInner (glWindowMatrix st.vHist st.step k) st.R)
    let xNext := matVecEquiv n p st.X +
      (windowMatrix (fun i ↦ matVecEquiv n p (st.pHist i)) st.step k).toEuclideanLin
        ((windowMatrix (fun i ↦ matVecEquiv n p (st.vHist i)) st.step k)ᵀ.toEuclideanLin
          (matVecEquiv n p st.R))
    let pHat := sr (st.step + 1) (-F XNext) (LF XNext)
    let vHat := LF XNext pHat
    let pvNext := glNormalizeDirection (glMgsWindow st.pHist st.vHist st.step k pHat vHat)
    let qHat := srVec (st.step + 1) (-fVec xNext) (JfVec xNext)
    let wHat := (JfVec xNext).toEuclideanLin qHat
    let qwNext := normalizeDirection (mgsWindow (fun i ↦ matVecEquiv n p (st.pHist i))
      (fun i ↦ matVecEquiv n p (st.vHist i)) st.step k qHat wHat)
    change (⟨st.step + 1, matVecEquiv n p XNext, matVecEquiv n p (-F XNext),
      fun i ↦ matVecEquiv n p (Function.update st.pHist (st.step + 1) pvNext.1 i),
      fun i ↦ matVecEquiv n p (Function.update st.vHist (st.step + 1) pvNext.2 i)⟩ :
      NlKrylovState (n * p)) =
      ⟨st.step + 1, xNext, -fVec xNext,
        Function.update (fun i ↦ matVecEquiv n p (st.pHist i)) (st.step + 1) qwNext.1,
        Function.update (fun i ↦ matVecEquiv n p (st.vHist i)) (st.step + 1) qwNext.2⟩
    have hxNext : matVecEquiv n p XNext = xNext := by
      dsimp [XNext, xNext]
      rw [map_add, matVecEquiv_diamondMul_glWindowMatrix,
        blockFrobeniusInner_glWindowMatrix st.vHist st.step k st.R]
    have hrNext : -fVec xNext = matVecEquiv n p (-F XNext) := by
      rw [← hxNext]; simp [fVec, map_neg]
    have hpNext : qHat = matVecEquiv n p pHat := by
      dsimp [qHat, pHat]; rw [hrNext, ← hxNext, hsr_eval]
    have hvNext : wHat = matVecEquiv n p vHat := by
      dsimp [wHat, vHat]; rw [hpNext, ← hxNext, hLF_eval]
    have hmgs := matVecEquiv_glMgsWindow st.pHist st.vHist st.step k pHat vHat
    have hnorm := matVecEquiv_glNormalizeDirection
      (glMgsWindow st.pHist st.vHist st.step k pHat vHat)
    have hmgs1 : matVecEquiv n p (glMgsWindow st.pHist st.vHist st.step k pHat vHat).1 =
        (mgsWindow (fun i ↦ matVecEquiv n p (st.pHist i))
          (fun i ↦ matVecEquiv n p (st.vHist i)) st.step k
          (matVecEquiv n p pHat) (matVecEquiv n p vHat)).1 := congrArg Prod.fst hmgs
    have hmgs2 : matVecEquiv n p (glMgsWindow st.pHist st.vHist st.step k pHat vHat).2 =
        (mgsWindow (fun i ↦ matVecEquiv n p (st.pHist i))
          (fun i ↦ matVecEquiv n p (st.vHist i)) st.step k
          (matVecEquiv n p pHat) (matVecEquiv n p vHat)).2 := congrArg Prod.snd hmgs
    have hnorm1 : matVecEquiv n p pvNext.1 =
        (normalizeDirection
          (matVecEquiv n p (glMgsWindow st.pHist st.vHist st.step k pHat vHat).1,
           matVecEquiv n p (glMgsWindow st.pHist st.vHist st.step k pHat vHat).2)).1 :=
      congrArg Prod.fst hnorm
    have hnorm2 : matVecEquiv n p pvNext.2 =
        (normalizeDirection
          (matVecEquiv n p (glMgsWindow st.pHist st.vHist st.step k pHat vHat).1,
           matVecEquiv n p (glMgsWindow st.pHist st.vHist st.step k pHat vHat).2)).2 :=
      congrArg Prod.snd hnorm
    have hp_val : matVecEquiv n p pvNext.1 = qwNext.1 := by
      dsimp [qwNext]; rw [hnorm1, hmgs1, hmgs2, ← hpNext, ← hvNext]
    have hv_val : matVecEquiv n p pvNext.2 = qwNext.2 := by
      dsimp [qwNext]; rw [hnorm2, hmgs1, hmgs2, ← hpNext, ← hvNext]
    have hpHist : (fun i ↦ matVecEquiv n p
        (Function.update st.pHist (st.step + 1) pvNext.1 i)) =
        Function.update (fun i ↦ matVecEquiv n p (st.pHist i)) (st.step + 1) qwNext.1 := by
      ext i; by_cases hi : i = st.step + 1
      · subst hi; simp only [Function.update_self]; exact congrFun (congrArg WithLp.ofLp hp_val) _
      · simp [hi]
    have hvHist : (fun i ↦ matVecEquiv n p
        (Function.update st.vHist (st.step + 1) pvNext.2 i)) =
        Function.update (fun i ↦ matVecEquiv n p (st.vHist i)) (st.step + 1) qwNext.2 := by
      ext i; by_cases hi : i = st.step + 1
      · subst hi; simp only [Function.update_self]; exact congrFun (congrArg WithLp.ofLp hv_val) _
      · simp [hi]
    rw [hxNext, hrNext, hpHist, hvHist]

/-- Global `GL-nlGCR(k)` subroutine $\mathcal{SR}_j(R, L) = R$ (`alg:GLnlGCR`). -/
def glNlGCRSubroutine {n p : ℕ} : GLnlKrylovSubroutine n p := fun _ R _ ↦ R

/-- Global `GL-nlGCR(k)` iteration sequence (`alg:GLnlGCR`). -/
noncomputable def glNlGCRRun {n p : ℕ}
    (F : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (LF : Matrix (Fin n) (Fin p) ℝ → (Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ))
    (k : ℕ) (X₀ : Matrix (Fin n) (Fin p) ℝ) : ℕ → GLnlKrylovState n p :=
  glNlKrylovRun F LF glNlGCRSubroutine k X₀

/-- Global GMRES($m$) iterate $\texttt{GLGMRES}(L, R, m)$ via isometric vectorization
(`sec:glkrylov`). -/
noncomputable def glGMRESIterate {n p : ℕ}
    (L : Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin p) ℝ) (m : ℕ) : Matrix (Fin n) (Fin p) ℝ :=
  (matVecEquiv n p).symm ((operatorToMatrix L).gmresIterate (matVecEquiv n p R) 0 m)

/-- Global `GL-nlGMRESR(m, k)` subroutine $\mathcal{SR}_j(R, L) = \texttt{GLGMRES}(L, R, m)$
(`alg:GLnlGMRESR`). -/
noncomputable def glNlGMRESRSubroutine {n p : ℕ} (m : ℕ) : GLnlKrylovSubroutine n p :=
  fun _ R L ↦ glGMRESIterate L R m

/-- Global `GL-nlGMRESR(m, k)` iteration sequence (`alg:GLnlGMRESR`). -/
noncomputable def glNlGMRESRRun {n p : ℕ}
    (F : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (LF : Matrix (Fin n) (Fin p) ℝ → (Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ))
    (m k : ℕ) (X₀ : Matrix (Fin n) (Fin p) ℝ) : ℕ → GLnlKrylovState n p :=
  glNlKrylovRun F LF (glNlGMRESRSubroutine m) k X₀

/-- Deflated linear matrix operator
$L^{\perp \mathcal{U}} : \mathbb{R}^{n \times p} \to_{\mathbb{R}} \mathbb{R}^{n \times p}$
(`sec:globalnlkrylov`). -/
noncomputable def deflatedLinearMap {n p s : ℕ}
    (L : Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ)
    (U : Fin s → Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ where
  toFun := deflatedMatrixOp L U
  map_add' X Y := by
    ext r c
    simp only [deflatedMatrixOp_def, diamondMul_def, blockFrobeniusInner_def,
      frobeniusInner_def, map_add, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, add_mul]; ring
  map_smul' a X := by
    ext r c
    simp only [deflatedMatrixOp_def, diamondMul_def, blockFrobeniusInner_def,
      frobeniusInner_def, map_smul, RingHom.id_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul]
    have hsum :
        (∑ i : Fin s, (∑ r' : Fin n, ∑ c' : Fin p, U i r' c' * (a * L X r' c')) * U i r c) =
          a * ∑ i : Fin s, (∑ r' : Fin n, ∑ c' : Fin p, U i r' c' * L X r' c') * U i r c := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner : (∑ r' : Fin n, ∑ c' : Fin p, U i r' c' * (a * L X r' c')) =
          a * ∑ r' : Fin n, ∑ c' : Fin p, U i r' c' * L X r' c' := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ ↦ by ring
      rw [hinner]; ring
    rw [hsum]; ring

/-- Global `GL-nlGCRO(m, k)` subroutine applying $\texttt{GLGMRES}$ to the deflated operator
$L^{\perp \mathcal{V}_j}$ and deflated residual $\widetilde{R}_{j+1} =
R_{j+1} - \mathcal{V}_j \diamond \langle \mathcal{V}_j, R_{j+1} \rangle$ (`alg:GLnlGCRO`). -/
noncomputable def glNlGCROSubroutine {n p : ℕ} (m k : ℕ) (st : GLnlKrylovState n p) :
    GLnlKrylovSubroutine n p :=
  let Vj := glWindowMatrix st.vHist st.step k
  fun _ R L ↦ glGMRESIterate (deflatedLinearMap L Vj)
    (deflatedMatrixOp (LinearMap.id : Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ)
      Vj R) m

/-- Global `GL-nlGCRO(m, k)` iteration sequence (`alg:GLnlGCRO`). -/
noncomputable def glNlGCRORun {n p : ℕ}
    (F : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (LF : Matrix (Fin n) (Fin p) ℝ → (Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ))
    (m k : ℕ) (X₀ : Matrix (Fin n) (Fin p) ℝ) : ℕ → GLnlKrylovState n p
  | 0 => glNlKrylovInit F LF (glNlGMRESRSubroutine m) X₀
  | j + 1 => glNlKrylovStep F LF (glNlGCROSubroutine m k (glNlGCRORun F LF m k X₀ j)) k
      (glNlGCRORun F LF m k X₀ j)

/-- Global augmented GMRES iterate $\texttt{GLAGMRES}(L, R, m, k, \mathcal{P}_j)$ via isometric
vectorization (`alg:GLnlLGMRESO`). -/
noncomputable def glAGMRESIterate {n p s : ℕ}
    (L : Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin n) (Fin p) ℝ) (m_s : ℕ)
    (P : Fin s → Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  let PMat : Matrix (Fin (n * p)) (Fin s) ℝ := Matrix.of fun r c ↦ matVecEquiv n p (P c) r
  (matVecEquiv n p).symm (agmresIterate (operatorToMatrix L) (matVecEquiv n p R) 0 m_s PMat)

/-- Global `GL-nlLGMRESO(m, k)` subroutine (`alg:GLnlLGMRESO`). -/
noncomputable def glNlLGMRESOSubroutine {n p : ℕ} (m k : ℕ) (st : GLnlKrylovState n p) :
    GLnlKrylovSubroutine n p :=
  fun _ R L ↦ glAGMRESIterate L R (m + k - windowWidth st.step k)
    (glWindowMatrix st.pHist st.step k)

/-- Global `GL-nlLGMRESO(m, k)` iteration sequence (`alg:GLnlLGMRESO`). -/
noncomputable def glNlLGMRESORun {n p : ℕ}
    (F : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (LF : Matrix (Fin n) (Fin p) ℝ → (Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ))
    (m k : ℕ) (X₀ : Matrix (Fin n) (Fin p) ℝ) : ℕ → GLnlKrylovState n p
  | 0 => glNlKrylovInit F LF (glNlGMRESRSubroutine (m + k)) X₀
  | j + 1 => glNlKrylovStep F LF (glNlLGMRESOSubroutine m k (glNlLGMRESORun F LF m k X₀ j)) k
      (glNlLGMRESORun F LF m k X₀ j)

/-- Vectorization equivalence for `GL-nlGCR(k)` (`alg:GLnlGCR`). -/
theorem vectorizeGLState_glNlGCRRun {n p : ℕ}
    (F : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (LF : Matrix (Fin n) (Fin p) ℝ → (Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ))
    (k : ℕ) (X₀ : Matrix (Fin n) (Fin p) ℝ) (j : ℕ) :
    vectorizeGLState (glNlGCRRun F LF k X₀ j) =
      nlGCRRun (fun x ↦ matVecEquiv n p (F ((matVecEquiv n p).symm x)))
        (fun x ↦ operatorToMatrix (LF ((matVecEquiv n p).symm x))) k (matVecEquiv n p X₀) j := by
  have hsr : vectorizeGLSubroutine (n := n) (p := p) glNlGCRSubroutine = nlGCRSubroutine := by
    ext idx r J i
    change matVecEquiv n p ((matVecEquiv n p).symm r) i = r i
    rw [(matVecEquiv n p).apply_symm_apply]
  rw [glNlGCRRun, vectorizeGLState_glNlKrylovRun, hsr]; rfl

/-- Vectorization equivalence for `GL-nlGMRESR(m, k)` (`alg:GLnlGMRESR`). -/
theorem vectorizeGLState_glNlGMRESRRun {n p : ℕ}
    (F : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (LF : Matrix (Fin n) (Fin p) ℝ → (Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ))
    (m k : ℕ) (X₀ : Matrix (Fin n) (Fin p) ℝ) (j : ℕ) :
    vectorizeGLState (glNlGMRESRRun F LF m k X₀ j) =
      nlGMRESRRun (fun x ↦ matVecEquiv n p (F ((matVecEquiv n p).symm x)))
        (fun x ↦ operatorToMatrix (LF ((matVecEquiv n p).symm x))) m k (matVecEquiv n p X₀) j := by
  have hsr : vectorizeGLSubroutine (n := n) (p := p) (glNlGMRESRSubroutine m) =
      nlGMRESRSubroutine m := by
    ext idx r J : 3
    simp only [vectorizeGLSubroutine, glNlGMRESRSubroutine, glGMRESIterate,
      nlGMRESRSubroutine_apply, (matVecEquiv n p).apply_symm_apply]
    congr 1; ext a b; simp [operatorToMatrix_def, matrixToOperator]
  rw [glNlGMRESRRun, vectorizeGLState_glNlKrylovRun, hsr]; rfl

/-- Whenever the vectorized MGS directions are nonzero up to step $j$, the windowed global basis
$\mathcal{V}_j$ of `GL-nlKrylov(k)` is $F$-orthogonal (`IsFOrthogonal`,
$\langle \mathcal{V}_j, \mathcal{V}_j \rangle = I_{n_j}$). -/
theorem glNlKrylovRun_isFOrthogonal {n p : ℕ}
    (F : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (LF : Matrix (Fin n) (Fin p) ℝ → (Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ))
    (sr : GLnlKrylovSubroutine n p) (k : ℕ) (X₀ : Matrix (Fin n) (Fin p) ℝ) (j : ℕ)
    (hnz0 : LF X₀ (sr 0 (-F X₀) (LF X₀)) ≠ 0)
    (hnz : ∀ l < j,
      let st := glNlKrylovRun F LF sr k X₀ l
      let XNext := st.X + diamondMul (glWindowMatrix st.pHist l k)
        (blockFrobeniusInner (glWindowMatrix st.vHist l k) st.R)
      let pHat := sr (l + 1) (-F XNext) (LF XNext)
      (glMgsWindow st.pHist st.vHist l k pHat (LF XNext pHat)).2 ≠ 0) :
    IsFOrthogonal (glWindowMatrix (glNlKrylovRun F LF sr k X₀ j).vHist j k) := by
  let fVec := fun x ↦ matVecEquiv n p (F ((matVecEquiv n p).symm x))
  let JfVec := fun x ↦ operatorToMatrix (LF ((matVecEquiv n p).symm x))
  let srVec := vectorizeGLSubroutine sr
  have hvec := vectorizeGLState_glNlKrylovRun F LF sr k X₀ j
  have hnz0_vec : (JfVec (matVecEquiv n p X₀)).toEuclideanLin
      (srVec 0 (-fVec (matVecEquiv n p X₀)) (JfVec (matVecEquiv n p X₀))) ≠ 0 := by
    have hr0 : -fVec (matVecEquiv n p X₀) = matVecEquiv n p (-F X₀) := by simp [fVec, map_neg]
    have hp0 : srVec 0 (-fVec (matVecEquiv n p X₀)) (JfVec (matVecEquiv n p X₀)) =
        matVecEquiv n p (sr 0 (-F X₀) (LF X₀)) := by
      rw [hr0]; simp [srVec, vectorizeGLSubroutine, JfVec, matrixToOperator_operatorToMatrix]
    have hv0 : (JfVec (matVecEquiv n p X₀)).toEuclideanLin
        (srVec 0 (-fVec (matVecEquiv n p X₀)) (JfVec (matVecEquiv n p X₀))) =
        matVecEquiv n p (LF X₀ (sr 0 (-F X₀) (LF X₀))) := by
      rw [hp0]; simp [JfVec, toEuclideanLin_operatorToMatrix_apply]
    rw [hv0]; intro h0
    exact hnz0 ((matVecEquiv n p).injective (h0.trans (map_zero _).symm))
  have horth_vec : IsOrthonormalWindow
      (nlKrylovRun fVec JfVec srVec k (matVecEquiv n p X₀) j).vHist j k := by
    refine nlKrylovRun_orthonormalWindow fVec JfVec srVec k (matVecEquiv n p X₀) j hnz0_vec
      fun l hl ↦ ?_
    have hvecl := vectorizeGLState_glNlKrylovRun F LF sr k X₀ l
    have hnl := hnz l hl
    dsimp only at hnl ⊢; rw [← hvecl]; dsimp only [vectorizeGLState]
    set st := glNlKrylovRun F LF sr k X₀ l
    have hy : (windowMatrix (fun i ↦ matVecEquiv n p (st.vHist i)) l k)ᵀ.toEuclideanLin
        (matVecEquiv n p st.R) = blockFrobeniusInner (glWindowMatrix st.vHist l k) st.R :=
      (blockFrobeniusInner_glWindowMatrix _ l k _).symm
    rw [hy, ← matVecEquiv_diamondMul_glWindowMatrix, ← map_add]
    set XNext := st.X + diamondMul (glWindowMatrix st.pHist l k)
      (blockFrobeniusInner (glWindowMatrix st.vHist l k) st.R)
    let pHat := sr (l + 1) (-F XNext) (LF XNext)
    let vHat := LF XNext pHat
    have hrNext : -fVec (matVecEquiv n p XNext) = matVecEquiv n p (-F XNext) := by
      simp [fVec, map_neg]
    have hpNext : srVec (l + 1) (-fVec (matVecEquiv n p XNext)) (JfVec (matVecEquiv n p XNext)) =
        matVecEquiv n p pHat := by
      dsimp [pHat]; rw [hrNext]
      simp [srVec, vectorizeGLSubroutine, JfVec, matrixToOperator_operatorToMatrix]
    have hmgs2 : (mgsWindow (fun i ↦ matVecEquiv n p (st.pHist i))
        (fun i ↦ matVecEquiv n p (st.vHist i)) l k
        (matVecEquiv n p pHat) (matVecEquiv n p vHat)).2 =
        matVecEquiv n p (glMgsWindow st.pHist st.vHist l k pHat vHat).2 :=
      (congrArg Prod.snd (matVecEquiv_glMgsWindow _ _ l k _ _)).symm
    rw [hpNext]
    simp only [JfVec, toEuclideanLin_operatorToMatrix_apply, (matVecEquiv n p).symm_apply_apply]
    change (mgsWindow (fun i ↦ matVecEquiv n p (st.pHist i))
      (fun i ↦ matVecEquiv n p (st.vHist i)) l k
      (matVecEquiv n p pHat) (matVecEquiv n p vHat)).2 ≠ 0
    rw [hmgs2]; intro h0
    exact hnl ((matVecEquiv n p).injective (h0.trans (map_zero _).symm))
  have hmat := horth_vec.transpose_mul_self
  rw [← hvec] at hmat
  rw [isFOrthogonal_def, blockFrobeniusGram_def]
  ext c₁ c₂
  have hentry := congrFun (congrFun hmat c₁) c₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, windowMatrix_apply,
    Matrix.of_apply, glWindowMatrix_def] at hentry ⊢
  have hsum_eq :
      (∑ x : Fin (n * p),
        matVecEquiv n p ((glNlKrylovRun F LF sr k X₀ j).vHist (truncStart j k + c₁.1)) x *
          matVecEquiv n p ((glNlKrylovRun F LF sr k X₀ j).vHist (truncStart j k + c₂.1)) x) =
        frobeniusInner
          ((glNlKrylovRun F LF sr k X₀ j).vHist (truncStart j k + c₁.1))
          ((glNlKrylovRun F LF sr k X₀ j).vHist (truncStart j k + c₂.1)) := by
    rw [← inner_matVecEquiv, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← hsum_eq]; exact hentry

end GlobalNlKrylov

end Papers.arxiv_2511_14713
