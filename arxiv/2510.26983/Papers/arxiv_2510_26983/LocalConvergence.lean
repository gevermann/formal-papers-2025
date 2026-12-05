module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine Rossella Foglia, Francesco Sergio
   Pisani, Vittorio Colao, "Limited-Memory LRSGA: An Iterative Method for Computing Nash
   Equilibria in Competitive Optimization Problems", arXiv:2510.26983,
   https://arxiv.org/abs/2510.26983. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BroydenTwoLoop
public import PaperLib.Optimization.GameTheory.SymplecticGradient
public import Papers.arxiv_2510_26983.GameSetup
public import Papers.arxiv_2510_26983.LimitedMemory
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Local Linear Convergence of Limited-Memory LRSGA

Formalization of Section 5 of Foglia, Pisani, and Colao,
*Limited-Memory LRSGA: An Iterative Method for Computing Nash Equilibria in Competitive Optimization
Problems* (`arXiv:2510.26983`), under standard Lean axioms.

## Main declarations

1. **LM-LRSGA state trajectory and matrix-free equivalence**:
   - `Papers.arxiv_2510_26983.lmLrsgaStepState`, `Papers.arxiv_2510_26983.lmLrsgaState`,
     `Papers.arxiv_2510_26983.lmLrsgaSeq`, `Papers.arxiv_2510_26983.lmLrsgaHistory`: full
     state trajectory generating iterates `w_k` and bounded-length curvature history buffers of
     length at most `ℓ`.
   - `Papers.arxiv_2510_26983.length_lmLrsgaHistory_le`,
     `Papers.arxiv_2510_26983.lmLrsgaSeq_succ_eq_twoLoopStep`,
     `Papers.arxiv_2510_26983.lmLrsgaHistory_mem_consecutive`: history length bound, exact
     equivalence between each trajectory step and the matrix-free two-loop recursion, and
     provenance of stored curvature pairs from consecutive iterates.
2. **Uniform boundedness of limited-memory mixed blocks**:
   - `Papers.arxiv_2510_26983.boundMx`, `Papers.arxiv_2510_26983.boundMy`,
     `Papers.arxiv_2510_26983.partialX_lipschitzOn_of_norm_fderiv_le`,
     `Papers.arxiv_2510_26983.partialY_lipschitzOn_of_norm_fderiv_le`,
     `Papers.arxiv_2510_26983.norm_lmBlockM_le_of_lipschitz`,
     `Papers.arxiv_2510_26983.norm_lmBlockN_le_of_lipschitz`: uniform operator-norm bounds
     `‖M_k^{(ℓ)}‖ ≤ (ℓ + 1)(L_x + |ε_x|)` and `‖N_k^{(ℓ)}‖ ≤ (ℓ + 1)(L_y + |ε_y|)` along
     trajectories remaining in `Ω`.
3. **Uniform boundedness of skew preconditioning error**:
   - `Papers.arxiv_2510_26983.boundAlpha`, `Papers.arxiv_2510_26983.deltaBound`,
     `Papers.arxiv_2510_26983.norm_lmSkewMatrix_le_of_lipschitz`,
     `Papers.arxiv_2510_26983.norm_lmSkewMatrix_sub_gameSkewPart_le`,
     `Papers.arxiv_2510_26983.deltaBound_pos`: uniform `ℓ²` operator-norm bounds on
     `\alpha_k^{(ℓ)}` and `\alpha_k^{(ℓ)} - A^*`.
4. **Local linear convergence and non-commuting game witness**:
   - `Papers.arxiv_2510_26983.lmLrsga_local_linear_convergence`,
     `Papers.arxiv_2510_26983.lmLrsga_local_linear_convergence_of_interior_nash`: existence of
     admissible stepsize thresholds `\bar{\tau}, \bar{\eta} > 0` and contraction radius `r > 0`
     guaranteeing forward invariance of `B_r(w^*)`, non-stagnation (`w_{k+1} ≠ w_k` for
     `w_0 ≠ w^*`), and geometric convergence `‖w_k - w^*‖ ≤ q^k ‖w_0 - w^*‖`.
   - `Papers.arxiv_2510_26983.exists_noncommuting_quadratic_game_convergence_witness`: concrete
     two-player quadratic game with non-commuting symmetric and skew Hessian parts
     satisfying all interior Nash equilibrium and local linear convergence guarantees.

## Source correspondence

Anchored to `Chapters/limited_katherine.tex`:
* `\eqref{eq:LM-iteration}`, `\eqref{eq:alpha-lm}`: `lmLrsgaStepState`, `lmLrsgaState`,
  `lmLrsgaSeq`, `lmLrsgaHistory`, `lmLrsgaSeq_succ_eq_twoLoopStep`,
  `lmLrsgaHistory_mem_consecutive`.
* `\label{lem:lm-bounded-MN}`: `boundMx`, `boundMy`, `norm_lmBlockM_le_of_lipschitz`,
  `norm_lmBlockN_le_of_lipschitz`.
* `\label{cor:lm-bounded-alpha}`: `boundAlpha`, `deltaBound`, `norm_lmSkewMatrix_le_of_lipschitz`,
  `norm_lmSkewMatrix_sub_gameSkewPart_le`, `deltaBound_pos`.
* `\label{thm:lm-lrsga-local-conv}`: `lmLrsga_local_linear_convergence`,
  `lmLrsga_local_linear_convergence_of_interior_nash`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped BigOperators

namespace Papers.arxiv_2510_26983

/-! ### Section 1: LM-LRSGA State Trajectory and Matrix-Free Equivalence -/

section StateTrajectory

variable {m n : ℕ}

/-- Single state transition of the LM-LRSGA iteration, advancing `(wCurr, pairs)` to
`(wNext, (pair :: pairs).take ℓ)` using `lmLrsgaMatrixStep` and `mkCurvaturePair`. -/
noncomputable def lmLrsgaStepState
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ℓ : ℕ) (εx εy η τ : ℝ)
    (state : EuclideanSpace ℝ (Fin (m + n)) × List (CurvaturePair m n)) :
    EuclideanSpace ℝ (Fin (m + n)) × List (CurvaturePair m n) :=
  let (wCurr, pairs) := state
  let wNext := lmLrsgaMatrixStep pairs η τ wCurr (gameGrad f g wCurr)
  let pair := mkCurvaturePair εx εy
    (splitLeft wCurr).ofLp (splitLeft wNext).ofLp (partialX f wCurr) (partialX f wNext)
    (splitRight wCurr).ofLp (splitRight wNext).ofLp (partialY g wCurr) (partialY g wNext)
  (wNext, (pair :: pairs).take ℓ)

/-- Definitional unfolding of `lmLrsgaStepState`. -/
theorem lmLrsgaStepState_def
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ℓ : ℕ) (εx εy η τ : ℝ)
    (wCurr : EuclideanSpace ℝ (Fin (m + n))) (pairs : List (CurvaturePair m n)) :
    lmLrsgaStepState f g ℓ εx εy η τ (wCurr, pairs) =
      let wNext := lmLrsgaMatrixStep pairs η τ wCurr (gameGrad f g wCurr)
      let pair := mkCurvaturePair εx εy
        (splitLeft wCurr).ofLp (splitLeft wNext).ofLp (partialX f wCurr) (partialX f wNext)
        (splitRight wCurr).ofLp (splitRight wNext).ofLp (partialY g wCurr) (partialY g wNext)
      (wNext, (pair :: pairs).take ℓ) :=
  rfl

/-- Full LM-LRSGA state sequence `k ↦ (w_k, pairs_k)` starting from `(w₀, [])`. -/
noncomputable def lmLrsgaState
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ℓ : ℕ) (εx εy η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin (m + n))) :
    ℕ → EuclideanSpace ℝ (Fin (m + n)) × List (CurvaturePair m n)
  | 0 => (w₀, [])
  | k + 1 => lmLrsgaStepState f g ℓ εx εy η τ (lmLrsgaState f g ℓ εx εy η τ w₀ k)

/-- Definitional unfolding of `lmLrsgaState`. -/
theorem lmLrsgaState_def
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ℓ : ℕ) (εx εy η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin (m + n))) :
    lmLrsgaState f g ℓ εx εy η τ w₀ = fun k ↦
      Nat.rec (w₀, [])
        (fun _ s ↦ lmLrsgaStepState f g ℓ εx εy η τ s) k := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [lmLrsgaState, ih]

/-- Initial state of `lmLrsgaState`. -/
@[simp]
theorem lmLrsgaState_zero
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ℓ : ℕ) (εx εy η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin (m + n))) :
    lmLrsgaState f g ℓ εx εy η τ w₀ 0 = (w₀, []) :=
  rfl

/-- Step recurrence of `lmLrsgaState`. -/
@[simp]
theorem lmLrsgaState_succ
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ℓ : ℕ) (εx εy η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin (m + n))) (k : ℕ) :
    lmLrsgaState f g ℓ εx εy η τ w₀ (k + 1) =
      lmLrsgaStepState f g ℓ εx εy η τ (lmLrsgaState f g ℓ εx εy η τ w₀ k) :=
  rfl

/-- Sequence of LM-LRSGA iterates `w_k` generated from initial point `w₀`. -/
noncomputable def lmLrsgaSeq
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ℓ : ℕ) (εx εy η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin (m + n))) (k : ℕ) : EuclideanSpace ℝ (Fin (m + n)) :=
  (lmLrsgaState f g ℓ εx εy η τ w₀ k).1

/-- Definitional unfolding of `lmLrsgaSeq`. -/
theorem lmLrsgaSeq_def
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ℓ : ℕ) (εx εy η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin (m + n))) (k : ℕ) :
    lmLrsgaSeq f g ℓ εx εy η τ w₀ k = (lmLrsgaState f g ℓ εx εy η τ w₀ k).1 :=
  rfl

/-- Initial iterate `w_0` of `lmLrsgaSeq`. -/
@[simp]
theorem lmLrsgaSeq_zero
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ℓ : ℕ) (εx εy η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin (m + n))) :
    lmLrsgaSeq f g ℓ εx εy η τ w₀ 0 = w₀ :=
  rfl

/-- Step recurrence `w_{k+1} = lmLrsgaMatrixStep pairs_k η τ w_k (gameGrad f g w_k)`. -/
@[simp]
theorem lmLrsgaSeq_succ
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ℓ : ℕ) (εx εy η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin (m + n))) (k : ℕ) :
    lmLrsgaSeq f g ℓ εx εy η τ w₀ (k + 1) =
      lmLrsgaMatrixStep (lmLrsgaState f g ℓ εx εy η τ w₀ k).2 η τ
        (lmLrsgaSeq f g ℓ εx εy η τ w₀ k)
        (gameGrad f g (lmLrsgaSeq f g ℓ εx εy η τ w₀ k)) :=
  rfl

/-- Active newest-first curvature-pair buffer `pairs_k` at iteration `k`. -/
noncomputable def lmLrsgaHistory
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ℓ : ℕ) (εx εy η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin (m + n))) (k : ℕ) : List (CurvaturePair m n) :=
  (lmLrsgaState f g ℓ εx εy η τ w₀ k).2

/-- Definitional unfolding of `lmLrsgaHistory`. -/
theorem lmLrsgaHistory_def
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ℓ : ℕ) (εx εy η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin (m + n))) (k : ℕ) :
    lmLrsgaHistory f g ℓ εx εy η τ w₀ k = (lmLrsgaState f g ℓ εx εy η τ w₀ k).2 :=
  rfl

/-- Initial curvature history `pairs_0 = []`. -/
@[simp]
theorem lmLrsgaHistory_zero
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ℓ : ℕ) (εx εy η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin (m + n))) :
    lmLrsgaHistory f g ℓ εx εy η τ w₀ 0 = [] :=
  rfl

/-- Step recurrence for `lmLrsgaHistory`. -/
@[simp]
theorem lmLrsgaHistory_succ
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ℓ : ℕ) (εx εy η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin (m + n))) (k : ℕ) :
    lmLrsgaHistory f g ℓ εx εy η τ w₀ (k + 1) =
      (mkCurvaturePair εx εy
        (splitLeft (lmLrsgaSeq f g ℓ εx εy η τ w₀ k)).ofLp
        (splitLeft (lmLrsgaSeq f g ℓ εx εy η τ w₀ (k + 1))).ofLp
        (partialX f (lmLrsgaSeq f g ℓ εx εy η τ w₀ k))
        (partialX f (lmLrsgaSeq f g ℓ εx εy η τ w₀ (k + 1)))
        (splitRight (lmLrsgaSeq f g ℓ εx εy η τ w₀ k)).ofLp
        (splitRight (lmLrsgaSeq f g ℓ εx εy η τ w₀ (k + 1))).ofLp
        (partialY g (lmLrsgaSeq f g ℓ εx εy η τ w₀ k))
        (partialY g (lmLrsgaSeq f g ℓ εx εy η τ w₀ (k + 1))) ::
        lmLrsgaHistory f g ℓ εx εy η τ w₀ k).take ℓ :=
  rfl

/-- The active curvature history length never exceeds the memory parameter `ℓ`. -/
theorem length_lmLrsgaHistory_le
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ℓ : ℕ) (εx εy η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin (m + n))) (k : ℕ) :
    (lmLrsgaHistory f g ℓ εx εy η τ w₀ k).length ≤ ℓ := by
  cases k with
  | zero => simp
  | succ k =>
    rw [lmLrsgaHistory_succ]
    exact List.length_take_le ℓ _

/-- Every step `w_{k+1}` of `lmLrsgaSeq` coincides with the matrix-free two-loop update
`lmLrsgaTwoLoopStep` applied to the active history `lmLrsgaHistory ... k`. -/
theorem lmLrsgaSeq_succ_eq_twoLoopStep
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ℓ : ℕ) (εx εy η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin (m + n))) (k : ℕ) :
    let w := lmLrsgaSeq f g ℓ εx εy η τ w₀ k
    let pairs := lmLrsgaHistory f g ℓ εx εy η τ w₀ k
    let step := lmLrsgaTwoLoopStep pairs η τ
      (splitLeft w).ofLp (splitRight w).ofLp (partialX f w) (partialY g w)
    lmLrsgaSeq f g ℓ εx εy η τ w₀ (k + 1) =
      joinVec (WithLp.toLp 2 step.1) (WithLp.toLp 2 step.2) := by
  intro w pairs step
  have h := lmLrsgaMatrixStep_eq_twoLoopStep pairs η τ w (gameGrad f g w)
  have hL : (gameGrad f g w).ofLp ∘ Fin.castAdd n = partialX f w := by
    ext i
    simp [gameGrad_def]
  have hR : (gameGrad f g w).ofLp ∘ Fin.natAdd m = partialY g w := by
    ext j
    simp [gameGrad_def]
  change lmLrsgaMatrixStep pairs η τ w (gameGrad f g w) =
    WithLp.toLp 2 (Fin.append step.1 step.2)
  rw [hL, hR] at h
  exact h

/-- Every curvature pair in `lmLrsgaHistory ... k` arises from a consecutive pair of iterates
`(w_t, w_{t+1})` with `t < k`. -/
theorem lmLrsgaHistory_mem_consecutive
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ℓ : ℕ) (εx εy η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin (m + n))) {k : ℕ} {c : CurvaturePair m n}
    (hc : c ∈ lmLrsgaHistory f g ℓ εx εy η τ w₀ k) :
    ∃ t < k,
      let w := lmLrsgaSeq f g ℓ εx εy η τ w₀ t
      let wNext := lmLrsgaSeq f g ℓ εx εy η τ w₀ (t + 1)
      c = mkCurvaturePair εx εy
        (splitLeft w).ofLp (splitLeft wNext).ofLp (partialX f w) (partialX f wNext)
        (splitRight w).ofLp (splitRight wNext).ofLp (partialY g w) (partialY g wNext) := by
  induction k with
  | zero =>
    simp at hc
  | succ k ih =>
    rw [lmLrsgaHistory_succ] at hc
    have hmem := List.mem_of_mem_take hc
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact ⟨k, Nat.lt_succ_self k, rfl⟩
    · obtain ⟨t, htk, hceq⟩ := ih htail
      exact ⟨t, Nat.lt_succ_of_lt htk, hceq⟩

end StateTrajectory

/-! ### Section 2: Uniform Boundedness of Limited-Memory Mixed Blocks -/

section MixedBlockBounds

open scoped Matrix.Norms.L2Operator

/-- Uniform operator-norm bound `C_M^x(ℓ) = (ℓ + 1)(L_x + |ε_x|)` for `M_k^{(ℓ)}`. -/
def boundMx (ℓ : ℕ) (Lx εx : ℝ) : ℝ :=
  ((ℓ + 1 : ℕ) : ℝ) * (Lx + |εx|)

/-- Uniform operator-norm bound `C_M^y(ℓ) = (ℓ + 1)(L_y + |ε_y|)` for `N_k^{(ℓ)}`. -/
def boundMy (ℓ : ℕ) (Ly εy : ℝ) : ℝ :=
  ((ℓ + 1 : ℕ) : ℝ) * (Ly + |εy|)

/-- Definitional unfolding of `boundMx`. -/
theorem boundMx_def (ℓ : ℕ) (Lx εx : ℝ) :
    boundMx ℓ Lx εx = ((ℓ + 1 : ℕ) : ℝ) * (Lx + |εx|) :=
  rfl

/-- Definitional unfolding of `boundMy`. -/
theorem boundMy_def (ℓ : ℕ) (Ly εy : ℝ) :
    boundMy ℓ Ly εy = ((ℓ + 1 : ℕ) : ℝ) * (Ly + |εy|) :=
  rfl

/-- Nonnegativity of `boundMx` when `0 ≤ Lx`. -/
theorem boundMx_nonneg (ℓ : ℕ) {Lx : ℝ} (hLx : 0 ≤ Lx) (εx : ℝ) :
    0 ≤ boundMx ℓ Lx εx := by
  rw [boundMx_def]
  positivity

/-- Positivity of `boundMx` when `0 < Lx`. -/
theorem boundMx_pos (ℓ : ℕ) {Lx : ℝ} (hLx : 0 < Lx) (εx : ℝ) :
    0 < boundMx ℓ Lx εx := by
  rw [boundMx_def]
  positivity

/-- Nonnegativity of `boundMy` when `0 ≤ Ly`. -/
theorem boundMy_nonneg (ℓ : ℕ) {Ly : ℝ} (hLy : 0 ≤ Ly) (εy : ℝ) :
    0 ≤ boundMy ℓ Ly εy := by
  rw [boundMy_def]
  positivity

/-- Positivity of `boundMy` when `0 < Ly`. -/
theorem boundMy_pos (ℓ : ℕ) {Ly : ℝ} (hLy : 0 < Ly) (εy : ℝ) :
    0 < boundMy ℓ Ly εy := by
  rw [boundMy_def]
  positivity

private noncomputable def extractLeftCLM (m n : ℕ) :
    (EuclideanSpace ℝ (Fin (m + n)) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.mkContinuous
    { toFun := fun Λ ↦ WithLp.toLp 2
        (fun i ↦ Λ (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i)))
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
    1
    (fun Λ ↦ by
      rw [one_mul]
      let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2
        (fun i ↦ Λ (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i)))
      change ‖y‖ ≤ ‖Λ‖
      by_cases hy : ‖y‖ = 0
      · rw [hy]; exact norm_nonneg Λ
      · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
        let u : EuclideanSpace ℝ (Fin (m + n)) :=
          ∑ i : Fin m, y i • EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i)
        have hu_eq : u = joinVec y 0 := by
          have hy_sum : y = ∑ i : Fin m, y i • EuclideanSpace.basisFun (Fin m) ℝ i :=
            ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr y).symm
          have hsum : u =
              joinLeftCLM m n (∑ i : Fin m, y i • EuclideanSpace.basisFun (Fin m) ℝ i) := by
            simp only [u, map_sum, map_smul, joinLeftCLM_basisFun]
          rw [hsum, ← hy_sum, joinLeftCLM_apply]
        have hu_norm : ‖u‖ = ‖y‖ := by
          rw [← sq_eq_sq₀ (norm_nonneg u) (norm_nonneg y), hu_eq, norm_sq_joinVec, norm_zero]
          ring
        have hΛu : Λ u = ‖y‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp only [u, map_sum, map_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [y, sq]
        have hle : ‖y‖ ^ 2 ≤ ‖Λ‖ * ‖y‖ := by
          calc
            ‖y‖ ^ 2 = Λ u := hΛu.symm
            _ ≤ |Λ u| := le_abs_self _
            _ ≤ ‖Λ‖ * ‖u‖ := Λ.le_opNorm u
            _ = ‖Λ‖ * ‖y‖ := by rw [hu_norm]
        exact le_of_mul_le_mul_right (by simpa [sq] using hle) hy_pos)

private lemma norm_extractLeftCLM_le_one (m n : ℕ) : ‖extractLeftCLM m n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private noncomputable def extractRightCLM (m n : ℕ) :
    (EuclideanSpace ℝ (Fin (m + n)) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun Λ ↦ WithLp.toLp 2
        (fun j ↦ Λ (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j)))
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
    1
    (fun Λ ↦ by
      rw [one_mul]
      let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
        (fun j ↦ Λ (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j)))
      change ‖y‖ ≤ ‖Λ‖
      by_cases hy : ‖y‖ = 0
      · rw [hy]; exact norm_nonneg Λ
      · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
        let u : EuclideanSpace ℝ (Fin (m + n)) :=
          ∑ j : Fin n, y j • EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j)
        have hu_eq : u = joinVec 0 y := by
          have hy_sum : y = ∑ j : Fin n, y j • EuclideanSpace.basisFun (Fin n) ℝ j :=
            ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y).symm
          have hsum : u =
              joinRightCLM m n (∑ j : Fin n, y j • EuclideanSpace.basisFun (Fin n) ℝ j) := by
            simp only [u, map_sum, map_smul, joinRightCLM_basisFun]
          rw [hsum, ← hy_sum, joinRightCLM_apply]
        have hu_norm : ‖u‖ = ‖y‖ := by
          rw [← sq_eq_sq₀ (norm_nonneg u) (norm_nonneg y), hu_eq, norm_sq_joinVec, norm_zero]
          ring
        have hΛu : Λ u = ‖y‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp only [u, map_sum, map_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [y, sq]
        have hle : ‖y‖ ^ 2 ≤ ‖Λ‖ * ‖y‖ := by
          calc
            ‖y‖ ^ 2 = Λ u := hΛu.symm
            _ ≤ |Λ u| := le_abs_self _
            _ ≤ ‖Λ‖ * ‖u‖ := Λ.le_opNorm u
            _ = ‖Λ‖ * ‖y‖ := by rw [hu_norm]
        exact le_of_mul_le_mul_right (by simpa [sq] using hle) hy_pos)

private lemma norm_extractRightCLM_le_one (m n : ℕ) : ‖extractRightCLM m n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Lipschitz bound on `partialX f` over an open convex set `Ω` from a uniform second-derivative
operator-norm bound `‖fderiv ℝ (fderiv ℝ f) w‖ ≤ Lx`. -/
theorem partialX_lipschitzOn_of_norm_fderiv_le {m n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + n)))} {f : EuclideanSpace ℝ (Fin (m + n)) → ℝ}
    {Lx : ℝ} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hf : ContDiffOn ℝ 2 f Ω)
    (hbound : ∀ w ∈ Ω, ‖fderiv ℝ (fderiv ℝ f) w‖ ≤ Lx) :
    ∀ u ∈ Ω, ∀ v ∈ Ω,
      ‖WithLp.toLp 2 (partialX f u - partialX f v)‖ ≤ Lx * ‖u - v‖ := by
  let φ : EuclideanSpace ℝ (Fin (m + n)) → EuclideanSpace ℝ (Fin m) :=
    fun w ↦ extractLeftCLM m n (fderiv ℝ f w)
  have hφ_eq : ∀ w, φ w = WithLp.toLp 2 (partialX f w) := fun _ ↦ rfl
  have hdiff : ∀ w ∈ Ω, DifferentiableAt ℝ φ w := by
    intro w hw
    have hf_at : ContDiffAt ℝ 2 f w := hf.contDiffAt (hΩ_open.mem_nhds hw)
    have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) w :=
      (hf_at.fderiv_right le_rfl).differentiableAt one_ne_zero
    exact (extractLeftCLM m n).differentiableAt.comp w hf'_diff
  have hderiv_bound : ∀ w ∈ Ω, ‖fderiv ℝ φ w‖ ≤ Lx := by
    intro w hw
    have hf_at : ContDiffAt ℝ 2 f w := hf.contDiffAt (hΩ_open.mem_nhds hw)
    have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) w :=
      (hf_at.fderiv_right le_rfl).differentiableAt one_ne_zero
    have hcomp : fderiv ℝ φ w =
        (extractLeftCLM m n).comp (fderiv ℝ (fderiv ℝ f) w) :=
      ((extractLeftCLM m n).hasFDerivAt.comp w hf'_diff.hasFDerivAt).fderiv
    rw [hcomp]
    calc
      ‖(extractLeftCLM m n).comp (fderiv ℝ (fderiv ℝ f) w)‖
        ≤ ‖extractLeftCLM m n‖ * ‖fderiv ℝ (fderiv ℝ f) w‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * Lx :=
          mul_le_mul (norm_extractLeftCLM_le_one m n) (hbound w hw) (norm_nonneg _) zero_le_one
      _ = Lx := one_mul Lx
  intro u hu v hv
  have hmv := hΩ_conv.norm_image_sub_le_of_norm_fderiv_le hdiff hderiv_bound hv hu
  simpa [hφ_eq] using hmv

/-- Lipschitz bound on `partialY g` over an open convex set `Ω` from a uniform second-derivative
operator-norm bound `‖fderiv ℝ (fderiv ℝ g) w‖ ≤ Ly`. -/
theorem partialY_lipschitzOn_of_norm_fderiv_le {m n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + n)))} {g : EuclideanSpace ℝ (Fin (m + n)) → ℝ}
    {Ly : ℝ} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hg : ContDiffOn ℝ 2 g Ω)
    (hbound : ∀ w ∈ Ω, ‖fderiv ℝ (fderiv ℝ g) w‖ ≤ Ly) :
    ∀ u ∈ Ω, ∀ v ∈ Ω,
      ‖WithLp.toLp 2 (partialY g u - partialY g v)‖ ≤ Ly * ‖u - v‖ := by
  let φ : EuclideanSpace ℝ (Fin (m + n)) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ extractRightCLM m n (fderiv ℝ g w)
  have hφ_eq : ∀ w, φ w = WithLp.toLp 2 (partialY g w) := fun _ ↦ rfl
  have hdiff : ∀ w ∈ Ω, DifferentiableAt ℝ φ w := by
    intro w hw
    have hg_at : ContDiffAt ℝ 2 g w := hg.contDiffAt (hΩ_open.mem_nhds hw)
    have hg'_diff : DifferentiableAt ℝ (fderiv ℝ g) w :=
      (hg_at.fderiv_right le_rfl).differentiableAt one_ne_zero
    exact (extractRightCLM m n).differentiableAt.comp w hg'_diff
  have hderiv_bound : ∀ w ∈ Ω, ‖fderiv ℝ φ w‖ ≤ Ly := by
    intro w hw
    have hg_at : ContDiffAt ℝ 2 g w := hg.contDiffAt (hΩ_open.mem_nhds hw)
    have hg'_diff : DifferentiableAt ℝ (fderiv ℝ g) w :=
      (hg_at.fderiv_right le_rfl).differentiableAt one_ne_zero
    have hcomp : fderiv ℝ φ w =
        (extractRightCLM m n).comp (fderiv ℝ (fderiv ℝ g) w) :=
      ((extractRightCLM m n).hasFDerivAt.comp w hg'_diff.hasFDerivAt).fderiv
    rw [hcomp]
    calc
      ‖(extractRightCLM m n).comp (fderiv ℝ (fderiv ℝ g) w)‖
        ≤ ‖extractRightCLM m n‖ * ‖fderiv ℝ (fderiv ℝ g) w‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * Ly :=
          mul_le_mul (norm_extractRightCLM_le_one m n) (hbound w hw) (norm_nonneg _) zero_le_one
      _ = Ly := one_mul Ly
  intro u hu v hv
  have hmv := hΩ_conv.norm_image_sub_le_of_norm_fderiv_le hdiff hderiv_bound hv hu
  simpa [hφ_eq] using hmv

private lemma toLp_mkCurvaturePair_sw_eq {m n : ℕ} (εx εy : ℝ)
    (w wNext : EuclideanSpace ℝ (Fin (m + n))) (gx₀ gx₁ : Fin m → ℝ) (gy₀ gy₁ : Fin n → ℝ) :
    WithLp.toLp 2 (mkCurvaturePair εx εy (splitLeft w).ofLp (splitLeft wNext).ofLp gx₀ gx₁
      (splitRight w).ofLp (splitRight wNext).ofLp gy₀ gy₁).sw = wNext - w := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Uniform `ℓ²` operator-norm bound `‖lmBlockM (lmLrsgaHistory ... k)‖ ≤ boundMx ℓ Lx εx`
whenever `partialX f` is `Lx`-Lipschitz on `Ω` (`0 ≤ Lx`) and `w_0, ..., w_k ∈ Ω`. -/
theorem norm_lmBlockM_le_of_lipschitz {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + n)))} {Lx : ℝ} (hLx_nonneg : 0 ≤ Lx)
    (hLx : ∀ u ∈ Ω, ∀ v ∈ Ω,
      ‖WithLp.toLp 2 (partialX f u - partialX f v)‖ ≤ Lx * ‖u - v‖)
    {ℓ : ℕ} {εx εy η τ : ℝ} {w₀ : EuclideanSpace ℝ (Fin (m + n))} {k : ℕ}
    (hΩ : ∀ t ≤ k, lmLrsgaSeq f g ℓ εx εy η τ w₀ t ∈ Ω) :
    ‖lmBlockM (lmLrsgaHistory f g ℓ εx εy η τ w₀ k)‖ ≤ boundMx ℓ Lx εx := by
  set pairs := lmLrsgaHistory f g ℓ εx εy η τ w₀ k
  set C : ℝ := Lx + |εx|
  have hC : 0 ≤ C := add_nonneg hLx_nonneg (abs_nonneg εx)
  have hpair : ∀ c ∈ pairs, ‖WithLp.toLp 2 c.yf‖ ≤ C * ‖WithLp.toLp 2 c.sw‖ := by
    intro c hc
    obtain ⟨t, htk, hceq⟩ := lmLrsgaHistory_mem_consecutive f g ℓ εx εy η τ w₀ hc
    dsimp only at hceq
    rw [hceq]
    set w := lmLrsgaSeq f g ℓ εx εy η τ w₀ t
    set wNext := lmLrsgaSeq f g ℓ εx εy η τ w₀ (t + 1)
    have hsw : WithLp.toLp 2 (mkCurvaturePair εx εy (splitLeft w).ofLp (splitLeft wNext).ofLp
        (partialX f w) (partialX f wNext) (splitRight w).ofLp (splitRight wNext).ofLp
        (partialY g w) (partialY g wNext)).sw = wNext - w :=
      toLp_mkCurvaturePair_sw_eq εx εy w wNext _ _ _ _
    have hgrad : ‖WithLp.toLp 2 (partialX f wNext - partialX f w)‖ ≤
        Lx * ‖WithLp.toLp 2 (mkCurvaturePair εx εy (splitLeft w).ofLp (splitLeft wNext).ofLp
          (partialX f w) (partialX f wNext) (splitRight w).ofLp (splitRight wNext).ofLp
          (partialY g w) (partialY g wNext)).sw‖ := by
      rw [hsw]
      exact hLx wNext (hΩ (t + 1) htk) w (hΩ t (Nat.le_of_lt htk))
    exact norm_mkCurvaturePair_yf_le hgrad
  have hle := l2_opNorm_lmBlockM_le hC pairs hpair
  have hlen : (pairs.length + 1 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (length_lmLrsgaHistory_le f g ℓ εx εy η τ w₀ k)
  calc
    ‖lmBlockM pairs‖ ≤ (pairs.length + 1 : ℝ) * C := hle
    _ ≤ ((ℓ + 1 : ℕ) : ℝ) * C := mul_le_mul_of_nonneg_right hlen hC
    _ = boundMx ℓ Lx εx := rfl

/-- Uniform `ℓ²` operator-norm bound `‖lmBlockN (lmLrsgaHistory ... k)‖ ≤ boundMy ℓ Ly εy`
whenever `partialY g` is `Ly`-Lipschitz on `Ω` (`0 ≤ Ly`) and `w_0, ..., w_k ∈ Ω`. -/
theorem norm_lmBlockN_le_of_lipschitz {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + n)))} {Ly : ℝ} (hLy_nonneg : 0 ≤ Ly)
    (hLy : ∀ u ∈ Ω, ∀ v ∈ Ω,
      ‖WithLp.toLp 2 (partialY g u - partialY g v)‖ ≤ Ly * ‖u - v‖)
    {ℓ : ℕ} {εx εy η τ : ℝ} {w₀ : EuclideanSpace ℝ (Fin (m + n))} {k : ℕ}
    (hΩ : ∀ t ≤ k, lmLrsgaSeq f g ℓ εx εy η τ w₀ t ∈ Ω) :
    ‖lmBlockN (lmLrsgaHistory f g ℓ εx εy η τ w₀ k)‖ ≤ boundMy ℓ Ly εy := by
  set pairs := lmLrsgaHistory f g ℓ εx εy η τ w₀ k
  set C : ℝ := Ly + |εy|
  have hC : 0 ≤ C := add_nonneg hLy_nonneg (abs_nonneg εy)
  have hpair : ∀ c ∈ pairs, ‖WithLp.toLp 2 c.yg‖ ≤ C * ‖WithLp.toLp 2 c.sw‖ := by
    intro c hc
    obtain ⟨t, htk, hceq⟩ := lmLrsgaHistory_mem_consecutive f g ℓ εx εy η τ w₀ hc
    dsimp only at hceq
    rw [hceq]
    set w := lmLrsgaSeq f g ℓ εx εy η τ w₀ t
    set wNext := lmLrsgaSeq f g ℓ εx εy η τ w₀ (t + 1)
    have hsw : WithLp.toLp 2 (mkCurvaturePair εx εy (splitLeft w).ofLp (splitLeft wNext).ofLp
        (partialX f w) (partialX f wNext) (splitRight w).ofLp (splitRight wNext).ofLp
        (partialY g w) (partialY g wNext)).sw = wNext - w :=
      toLp_mkCurvaturePair_sw_eq εx εy w wNext _ _ _ _
    have hgrad : ‖WithLp.toLp 2 (partialY g wNext - partialY g w)‖ ≤
        Ly * ‖WithLp.toLp 2 (mkCurvaturePair εx εy (splitLeft w).ofLp (splitLeft wNext).ofLp
          (partialX f w) (partialX f wNext) (splitRight w).ofLp (splitRight wNext).ofLp
          (partialY g w) (partialY g wNext)).sw‖ := by
      rw [hsw]
      exact hLy wNext (hΩ (t + 1) htk) w (hΩ t (Nat.le_of_lt htk))
    exact norm_mkCurvaturePair_yg_le hgrad
  have hle := l2_opNorm_lmBlockN_le hC pairs hpair
  have hlen : (pairs.length + 1 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (length_lmLrsgaHistory_le f g ℓ εx εy η τ w₀ k)
  calc
    ‖lmBlockN pairs‖ ≤ (pairs.length + 1 : ℝ) * C := hle
    _ ≤ ((ℓ + 1 : ℕ) : ℝ) * C := mul_le_mul_of_nonneg_right hlen hC
    _ = boundMy ℓ Ly εy := rfl

end MixedBlockBounds

/-! ### Section 3: Uniform Boundedness of Skew Preconditioning Error -/

section SkewErrorBounds

open scoped Matrix.Norms.L2Operator

/-- Uniform operator-norm bound `C_α(ℓ) = ½(C_M^x(ℓ) + C_M^y(ℓ))` for `\alpha_k^{(ℓ)}`. -/
noncomputable def boundAlpha (ℓ : ℕ) (Lx Ly εx εy : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (boundMx ℓ Lx εx + boundMy ℓ Ly εy)

/-- Definitional unfolding of `boundAlpha`. -/
theorem boundAlpha_def (ℓ : ℕ) (Lx Ly εx εy : ℝ) :
    boundAlpha ℓ Lx Ly εx εy = (1 / 2 : ℝ) * (boundMx ℓ Lx εx + boundMy ℓ Ly εy) :=
  rfl

/-- Nonnegativity of `boundAlpha` when `0 ≤ Lx` and `0 ≤ Ly`. -/
theorem boundAlpha_nonneg (ℓ : ℕ) {Lx Ly : ℝ} (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (εx εy : ℝ) :
    0 ≤ boundAlpha ℓ Lx Ly εx εy := by
  rw [boundAlpha_def]
  have hx := boundMx_nonneg ℓ hLx εx
  have hy := boundMy_nonneg ℓ hLy εy
  linarith

/-- Positivity of `boundAlpha` when `0 < Lx` and `0 < Ly`. -/
theorem boundAlpha_pos (ℓ : ℕ) {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (εx εy : ℝ) :
    0 < boundAlpha ℓ Lx Ly εx εy := by
  rw [boundAlpha_def]
  have hx := boundMx_pos ℓ hLx εx
  have hy := boundMy_pos ℓ hLy εy
  linarith

/-- Uniform perturbation bound `δ^{(ℓ)} = C_α(ℓ) + ‖A^*‖` for `‖\alpha_k^{(ℓ)} - A^*‖`. -/
noncomputable def deltaBound {m n : ℕ} (ℓ : ℕ) (Lx Ly εx εy : ℝ)
    (AStar : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) : ℝ :=
  boundAlpha ℓ Lx Ly εx εy + ‖AStar‖

/-- Definitional unfolding of `deltaBound`. -/
theorem deltaBound_def {m n : ℕ} (ℓ : ℕ) (Lx Ly εx εy : ℝ)
    (AStar : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) :
    deltaBound ℓ Lx Ly εx εy AStar = boundAlpha ℓ Lx Ly εx εy + ‖AStar‖ :=
  rfl

/-- Positivity of `deltaBound` when `0 < Lx` and `0 < Ly`. -/
theorem deltaBound_pos {m n : ℕ} (ℓ : ℕ) {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (εx εy : ℝ) (AStar : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) :
    0 < deltaBound ℓ Lx Ly εx εy AStar := by
  rw [deltaBound_def]
  have hα := boundAlpha_pos ℓ hLx hLy εx εy
  have hA : 0 ≤ ‖AStar‖ := norm_nonneg AStar
  linarith

/-- Uniform `ℓ²` operator-norm bound
`‖lmSkewMatrix (lmLrsgaHistory ... k)‖ ≤ boundAlpha ℓ Lx Ly εx εy`
along any trajectory remaining in `Ω`. -/
theorem norm_lmSkewMatrix_le_of_lipschitz {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + n)))} {Lx Ly : ℝ}
    (hLx_nonneg : 0 ≤ Lx) (hLy_nonneg : 0 ≤ Ly)
    (hLx : ∀ u ∈ Ω, ∀ v ∈ Ω,
      ‖WithLp.toLp 2 (partialX f u - partialX f v)‖ ≤ Lx * ‖u - v‖)
    (hLy : ∀ u ∈ Ω, ∀ v ∈ Ω,
      ‖WithLp.toLp 2 (partialY g u - partialY g v)‖ ≤ Ly * ‖u - v‖)
    {ℓ : ℕ} {εx εy η τ : ℝ} {w₀ : EuclideanSpace ℝ (Fin (m + n))} {k : ℕ}
    (hΩ : ∀ t ≤ k, lmLrsgaSeq f g ℓ εx εy η τ w₀ t ∈ Ω) :
    ‖lmSkewMatrix (lmLrsgaHistory f g ℓ εx εy η τ w₀ k)‖ ≤ boundAlpha ℓ Lx Ly εx εy := by
  have hM := norm_lmBlockM_le_of_lipschitz hLx_nonneg hLx hΩ
  have hN := norm_lmBlockN_le_of_lipschitz hLy_nonneg hLy hΩ
  have hskew := l2_opNorm_lmSkewMatrix_le (lmLrsgaHistory f g ℓ εx εy η τ w₀ k)
  rw [boundAlpha_def]
  linarith

/-- Uniform `ℓ²` operator-norm bound on the antisymmetric approximation error
`‖lmSkewMatrix (lmLrsgaHistory ... k) - gameSkewPart f g wStar‖ ≤
deltaBound ℓ Lx Ly εx εy (gameSkewPart f g wStar)` along any trajectory remaining in `Ω`. -/
theorem norm_lmSkewMatrix_sub_gameSkewPart_le {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + n)))} {Lx Ly : ℝ}
    (hLx_nonneg : 0 ≤ Lx) (hLy_nonneg : 0 ≤ Ly)
    (hLx : ∀ u ∈ Ω, ∀ v ∈ Ω,
      ‖WithLp.toLp 2 (partialX f u - partialX f v)‖ ≤ Lx * ‖u - v‖)
    (hLy : ∀ u ∈ Ω, ∀ v ∈ Ω,
      ‖WithLp.toLp 2 (partialY g u - partialY g v)‖ ≤ Ly * ‖u - v‖)
    {ℓ : ℕ} {εx εy η τ : ℝ} {w₀ wStar : EuclideanSpace ℝ (Fin (m + n))} {k : ℕ}
    (hΩ : ∀ t ≤ k, lmLrsgaSeq f g ℓ εx εy η τ w₀ t ∈ Ω) :
    ‖lmSkewMatrix (lmLrsgaHistory f g ℓ εx εy η τ w₀ k) - gameSkewPart f g wStar‖ ≤
      deltaBound ℓ Lx Ly εx εy (gameSkewPart f g wStar) := by
  have hskew := norm_lmSkewMatrix_le_of_lipschitz hLx_nonneg hLy_nonneg hLx hLy hΩ
  have htri := norm_sub_le (lmSkewMatrix (lmLrsgaHistory f g ℓ εx εy η τ w₀ k))
    (gameSkewPart f g wStar)
  rw [deltaBound_def]
  linarith

end SkewErrorBounds

/-! ### Section 4: Local Linear Convergence of LM-LRSGA and Non-Commuting Witness -/

section LocalLinearConvergence

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_transpose_real {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : Matrix p q ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp
  rw [hconj, Matrix.l2_opNorm_conjTranspose]

private lemma l2_opNorm_one_le {d : ℕ} :
    ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp

private lemma l2_opNorm_symPart_le {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    ‖GameTheory.symPart H‖ ≤ ‖H‖ := by
  rw [GameTheory.symPart_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  have htri : ‖H + Hᵀ‖ ≤ ‖H‖ + ‖Hᵀ‖ := norm_add_le H Hᵀ
  rw [l2_opNorm_transpose_real] at htri
  linarith

private lemma norm_toLp_mulVec_le {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ ‖A‖ * ‖v‖ := by
  have hop := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm v
  rw [Matrix.l2_opNorm_toEuclideanCLM] at hop
  exact hop

private lemma toLp_gameHessian_mulVec {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w z : EuclideanSpace ℝ (Fin (m + n))) :
    WithLp.toLp 2 (gameHessian f g w *ᵥ z.ofLp) = fderiv ℝ (gameGrad f g) w z := by
  let b := (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis
  change Matrix.toEuclideanLin (LinearMap.toMatrix b b (fderiv ℝ (gameGrad f g) w : _ →ₗ[ℝ] _)) z =
    (fderiv ℝ (gameGrad f g) w : _ →ₗ[ℝ] _) z
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]

private lemma l2_opNorm_one_sub_smul_le {d : ℕ} [Nonempty (Fin d)]
    {G : Matrix (Fin d) (Fin d) ℝ} {c M η : ℝ}
    (hG_lower : ∀ v : Fin d → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G *ᵥ v))
    (hG_norm : ‖G‖ ≤ M) (hc : 0 < c) (hM : 0 < M) (hη_pos : 0 < η) :
    ‖1 - η • G‖ ≤ Real.sqrt (1 - 2 * η * c + η ^ 2 * M ^ 2) := by
  have hc_le_M : c ≤ M := by
    let v₀ : Fin d → ℝ := Pi.single (Classical.arbitrary (Fin d)) 1
    have hv₀_dot : v₀ ⬝ᵥ v₀ = 1 := by simp [v₀]
    have h1 : c ≤ v₀ ⬝ᵥ (G *ᵥ v₀) := by simpa [hv₀_dot] using hG_lower v₀
    let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v₀
    have hx₀_sq : ‖x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [x₀, dotProduct, sq] using hv₀_dot
    have hx₀_norm : ‖x₀‖ = 1 :=
      (sq_eq_one_iff.mp hx₀_sq).resolve_right (by linarith [norm_nonneg x₀])
    have hinner : v₀ ⬝ᵥ (G *ᵥ v₀) = inner ℝ x₀ (Matrix.toEuclideanCLM (𝕜 := ℝ) G x₀) :=
      (Matrix.inner_toEuclideanCLM G x₀ x₀).symm
    have h2 : v₀ ⬝ᵥ (G *ᵥ v₀) ≤ M := by
      calc
        v₀ ⬝ᵥ (G *ᵥ v₀) = inner ℝ x₀ (Matrix.toEuclideanCLM (𝕜 := ℝ) G x₀) := hinner
        _ ≤ |inner ℝ x₀ (Matrix.toEuclideanCLM (𝕜 := ℝ) G x₀)| := le_abs_self _
        _ ≤ ‖x₀‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) G x₀‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x₀‖ * (‖G‖ * ‖x₀‖) := by
          have hop := (Matrix.toEuclideanCLM (𝕜 := ℝ) G).le_opNorm x₀
          rw [Matrix.l2_opNorm_toEuclideanCLM] at hop
          exact mul_le_mul_of_nonneg_left hop (norm_nonneg x₀)
        _ = ‖G‖ := by rw [hx₀_norm, mul_one, one_mul]
        _ ≤ M := hG_norm
    exact h1.trans h2
  set q : ℝ := 1 - 2 * η * c + η ^ 2 * M ^ 2
  have hq_nonneg : 0 ≤ q := by
    have hM2_c2 : 0 ≤ M ^ 2 - c ^ 2 := by nlinarith
    have hid : q = (1 - η * c) ^ 2 + η ^ 2 * (M ^ 2 - c ^ 2) := by simp only [q]; ring
    linarith [sq_nonneg (1 - η * c), mul_nonneg (sq_nonneg η) hM2_c2]
  set K : ℝ := Real.sqrt q
  have hK_nonneg : 0 ≤ K := Real.sqrt_nonneg q
  have hK_sq : K ^ 2 = q := Real.sq_sqrt hq_nonneg
  set T := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - η • G)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  change ‖T‖ ≤ K
  refine T.opNorm_le_bound hK_nonneg fun x ↦ ?_
  let v : Fin d → ℝ := WithLp.ofLp x
  have hx_sq : v ⬝ᵥ v = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq x]
    simp [dotProduct, v, sq]
  have hGx_op : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) G x‖ ≤ M * ‖x‖ := by
    have h1 := (Matrix.toEuclideanCLM (𝕜 := ℝ) G).le_opNorm x
    rw [Matrix.l2_opNorm_toEuclideanCLM] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hG_norm (norm_nonneg x))
  have hGx : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) G x‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2 := by
    have h2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM.le (norm_nonneg x))).mpr hGx_op
    rwa [mul_pow] at h2
  have hcoord : ∀ i : Fin d, ((1 - η • G) *ᵥ v) i = v i - η * (G *ᵥ v) i := fun i ↦ by
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hT_sq : ‖T x‖ ^ 2 =
      (v ⬝ᵥ v) - 2 * η * (v ⬝ᵥ (G *ᵥ v)) +
        η ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) G x‖ ^ 2 := by
    have h1 : ‖T x‖ ^ 2 = ∑ i : Fin d, (((1 - η • G) *ᵥ v) i) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; rfl
    have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) G x‖ ^ 2 = ∑ i : Fin d, ((G *ᵥ v) i) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; rfl
    have h3 : v ⬝ᵥ v = ∑ i : Fin d, v i ^ 2 := by simp [dotProduct, sq]
    have h4 : v ⬝ᵥ (G *ᵥ v) = ∑ i : Fin d, v i * (G *ᵥ v) i := rfl
    have hsum_eq : (∑ i : Fin d, (((1 - η • G) *ᵥ v) i) ^ 2) =
        ∑ i : Fin d, (v i ^ 2 - 2 * η * (v i * (G *ᵥ v) i) + η ^ 2 * ((G *ᵥ v) i) ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i]; ring
    rw [h1, h2, h3, h4, hsum_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  have hlow : -2 * η * (v ⬝ᵥ (G *ᵥ v)) ≤ -2 * η * (c * (v ⬝ᵥ v)) := by nlinarith [hG_lower v]
  have hη2_Gx : η ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) G x‖ ^ 2 ≤ η ^ 2 * (M ^ 2 * ‖x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hGx (sq_nonneg η)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK_nonneg (norm_nonneg x))).mp ?_
  calc
    ‖T x‖ ^ 2
      = (v ⬝ᵥ v) - 2 * η * (v ⬝ᵥ (G *ᵥ v)) +
          η ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) G x‖ ^ 2 := hT_sq
    _ ≤ (v ⬝ᵥ v) - 2 * η * (c * (v ⬝ᵥ v)) + η ^ 2 * (M ^ 2 * ‖x‖ ^ 2) := by linarith
    _ = q * ‖x‖ ^ 2 := by rw [hx_sq]; simp only [q]; ring
    _ = (K * ‖x‖) ^ 2 := by rw [mul_pow, hK_sq]

private lemma contDiffOn_gameGrad {m n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + n)))}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ}
    (hΩ_open : IsOpen Ω) (hf : ContDiffOn ℝ 3 f Ω) (hg : ContDiffOn ℝ 3 g Ω) :
    ContDiffOn ℝ 2 (gameGrad f g) Ω := by
  let L₁ : (EuclideanSpace ℝ (Fin (m + n)) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (m + n)) :=
    (joinLeftCLM m n).comp (extractLeftCLM m n)
  let L₂ : (EuclideanSpace ℝ (Fin (m + n)) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (m + n)) :=
    (joinRightCLM m n).comp (extractRightCLM m n)
  have hgrad_eq : gameGrad f g = fun w ↦ L₁ (fderiv ℝ f w) + L₂ (fderiv ℝ g w) := by
    ext w k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;>
      simp [L₁, L₂, extractLeftCLM, extractRightCLM, gameGrad_def, partialX_def, partialY_def]
  rw [hgrad_eq]
  have hf' : ContDiffOn ℝ 2 (fderiv ℝ f) Ω := hf.fderiv_of_isOpen hΩ_open (by norm_num)
  have hg' : ContDiffOn ℝ 2 (fderiv ℝ g) Ω := hg.fderiv_of_isOpen hΩ_open (by norm_num)
  exact (L₁.contDiff.comp_contDiffOn hf').add (L₂.contDiff.comp_contDiffOn hg')

private lemma norm_sub_le_of_mem_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y z : E} (hz : z ∈ segment ℝ x y) :
    ‖z - x‖ ≤ ‖y - x‖ := by
  rcases hz with ⟨a, b, _ha, hb, hab, rfl⟩
  have hsub : (a • x + b • y) - x = b • (y - x) := by
    calc
      (a • x + b • y) - x = (a • x + b • y) - (a + b) • x := by rw [hab, one_smul]
      _ = b • (y - x) := by rw [add_smul, smul_sub]; abel
  rw [hsub, norm_smul, Real.norm_of_nonneg hb]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

private lemma exists_gameGrad_taylor_remainder_bound {m n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + n)))}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ}
    {wStar : EuclideanSpace ℝ (Fin (m + n))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hwStar : wStar ∈ Ω)
    (hf : ContDiffOn ℝ 3 f Ω) (hg : ContDiffOn ℝ 3 g Ω) :
    ∃ r₀ > 0, ∃ CR > 0, Metric.closedBall wStar r₀ ⊆ Ω ∧
      ∀ w ∈ Metric.closedBall wStar r₀,
        ‖gameGrad f g w - gameGrad f g wStar -
          WithLp.toLp 2 (gameHessian f g wStar *ᵥ (w - wStar).ofLp)‖ ≤
          CR * ‖w - wStar‖ ^ 2 := by
  rcases Metric.isOpen_iff.mp hΩ_open wStar hwStar with ⟨r₁, hr₁_pos, hr₁_sub⟩
  set r₀ : ℝ := r₁ / 2
  have hr₀_pos : 0 < r₀ := half_pos hr₁_pos
  have hcb_sub : Metric.closedBall wStar r₀ ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hr₁_pos)).trans hr₁_sub
  have hgrad2 : ContDiffOn ℝ 2 (gameGrad f g) Ω := contDiffOn_gameGrad hΩ_open hf hg
  have hgrad1 : ContDiffOn ℝ 1 (fderiv ℝ (gameGrad f g)) Ω :=
    hgrad2.fderiv_of_isOpen hΩ_open (by norm_num)
  have hgrad_diff : ∀ x ∈ Ω, DifferentiableAt ℝ (gameGrad f g) x := fun x hx ↦
    (hgrad2.differentiableOn two_ne_zero).differentiableAt (hΩ_open.mem_nhds hx)
  have hgrad'_diff : ∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ (gameGrad f g)) x := fun x hx ↦
    (hgrad1.differentiableOn one_ne_zero).differentiableAt (hΩ_open.mem_nhds hx)
  have hgrad''_cont : ContinuousOn (fderiv ℝ (fderiv ℝ (gameGrad f g))) Ω :=
    hgrad1.continuousOn_fderiv_of_isOpen hΩ_open le_rfl
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall wStar r₀).exists_bound_of_continuousOn
    (hgrad''_cont.mono hcb_sub)
  set CR : ℝ := max C₀ 1
  have hCR_pos : 0 < CR := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hC₀_le : ∀ y ∈ Metric.closedBall wStar r₀,
      ‖fderiv ℝ (fderiv ℝ (gameGrad f g)) y‖ ≤ CR := fun y hy ↦
    (hC₀ y hy).trans (le_max_left C₀ 1)
  have hfderiv_lip : ∀ x ∈ Metric.closedBall wStar r₀,
      ‖fderiv ℝ (gameGrad f g) x - fderiv ℝ (gameGrad f g) wStar‖ ≤ CR * ‖x - wStar‖ :=
    fun x hx ↦ (convex_closedBall wStar r₀).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ hgrad'_diff y (hcb_sub hy)) hC₀_le (Metric.mem_closedBall_self hr₀_pos.le) hx
  refine ⟨r₀, hr₀_pos, CR, hCR_pos, hcb_sub, fun w hw ↦ ?_⟩
  rw [toLp_gameHessian_mulVec]
  have hseg_sub_Ω : segment ℝ wStar w ⊆ Ω := hΩ_conv.segment_subset hwStar (hcb_sub hw)
  have hseg_sub_cb : segment ℝ wStar w ⊆ Metric.closedBall wStar r₀ :=
    (convex_closedBall wStar r₀).segment_subset (Metric.mem_closedBall_self hr₀_pos.le) hw
  have hbound' : ∀ x ∈ segment ℝ wStar w,
      ‖fderiv ℝ (gameGrad f g) x - fderiv ℝ (gameGrad f g) wStar‖ ≤ CR * ‖w - wStar‖ := fun x hx ↦
    (hfderiv_lip x (hseg_sub_cb hx)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hx) hCR_pos.le)
  have hmv := (convex_segment wStar w).norm_image_sub_le_of_norm_fderiv_le'
    (fun x hx ↦ hgrad_diff x (hseg_sub_Ω hx)) hbound'
    (left_mem_segment ℝ wStar w) (right_mem_segment ℝ wStar w)
  simpa [sq, mul_assoc] using hmv

/-- **Local linear convergence of LM-LRSGA**:
On an open convex set `Ω ⊂ ℝ^{m+n}` with `C³` objectives `f, g` whose partial gradients are
`Lx`- and `Ly`-Lipschitz (`Lx, Ly > 0`), at any `wStar ∈ Ω` with `gameGrad f g wStar = 0` and
positive definite symmetric Hessian part `(gameSymPart f g wStar).PosDef`, for every fixed
history length `ℓ ≥ 1` and regularization parameters `εx, εy ∈ ℝ`, there exist thresholds
`τBar > 0`, `ηBar > 0`, and radius `r > 0` (`Metric.ball wStar r ⊆ Ω`) such that for all
`τ ∈ (0, τBar)`, `η ∈ (0, ηBar)`, and `w₀ ∈ Metric.ball wStar r`, the LM-LRSGA iterates remain
in `Metric.ball wStar r`, do not stagnate (`w_{k+1} ≠ w_k` whenever `w₀ ≠ wStar`), and converge
R-linearly to `wStar`: `‖w_k - wStar‖ ≤ q^k ‖w₀ - wStar‖` for some `q ∈ (0, 1)`. -/
theorem lmLrsga_local_linear_convergence {m n : ℕ} [Nonempty (Fin (m + n))]
    {Ω : Set (EuclideanSpace ℝ (Fin (m + n)))}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ}
    {Lx Ly : ℝ} {wStar : EuclideanSpace ℝ (Fin (m + n))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hf : ContDiffOn ℝ 3 f Ω) (hg : ContDiffOn ℝ 3 g Ω)
    (hLx_pos : 0 < Lx) (hLy_pos : 0 < Ly)
    (hLx : ∀ u ∈ Ω, ∀ v ∈ Ω,
      ‖WithLp.toLp 2 (partialX f u - partialX f v)‖ ≤ Lx * ‖u - v‖)
    (hLy : ∀ u ∈ Ω, ∀ v ∈ Ω,
      ‖WithLp.toLp 2 (partialY g u - partialY g v)‖ ≤ Ly * ‖u - v‖)
    (hwStar_mem : wStar ∈ Ω) (hgrad0 : gameGrad f g wStar = 0)
    (hS : (gameSymPart f g wStar).PosDef)
    (εx εy : ℝ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ τBar > 0, ∃ ηBar > 0, ∃ r > 0, Metric.ball wStar r ⊆ Ω ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τBar, ∀ η ∈ Set.Ioo (0 : ℝ) ηBar,
        ∀ w₀ ∈ Metric.ball wStar r,
          (∀ k : ℕ, lmLrsgaSeq f g ℓ εx εy η τ w₀ k ∈ Metric.ball wStar r) ∧
          (w₀ ≠ wStar → ∀ k : ℕ,
            lmLrsgaSeq f g ℓ εx εy η τ w₀ (k + 1) ≠ lmLrsgaSeq f g ℓ εx εy η τ w₀ k) ∧
          ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
            ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ k - wStar‖ ≤ q ^ k * ‖w₀ - wStar‖ := by
  set HStar : Matrix (Fin (m + n)) (Fin (m + n)) ℝ := gameHessian f g wStar
  set SStar : Matrix (Fin (m + n)) (Fin (m + n)) ℝ := gameSymPart f g wStar
  set AStar : Matrix (Fin (m + n)) (Fin (m + n)) ℝ := gameSkewPart f g wStar
  have hHStar_eq : HStar = SStar + AStar := (gameSymPart_add_gameSkewPart f g wStar).symm
  have hSStar_symm : SStarᵀ = SStar := GameTheory.isSymm_symPart HStar
  have hAStar_skew : AStarᵀ = -AStar := GameTheory.transpose_skewPart HStar
  obtain ⟨hlam_pos, hS_eig, hlam_le_S⟩ := GameTheory.PosDef.rayleigh_lower_bound hS
  set lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty hS.1.eigenvalues
  have hℓ_ge_two : (2 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ hℓ
  set cAlpha : ℝ := boundAlpha ℓ Lx Ly εx εy
  have hcAlpha_pos : 0 < cAlpha := by
    have hMx : 0 < boundMx ℓ Lx εx := by
      rw [boundMx_def]
      nlinarith [abs_nonneg εx]
    have hMy : 0 < boundMy ℓ Ly εy := by
      rw [boundMy_def]
      nlinarith [abs_nonneg εy]
    dsimp only [cAlpha]
    rw [boundAlpha_def]
    linarith
  set δ : ℝ := deltaBound ℓ Lx Ly εx εy AStar
  have hδ_pos : 0 < δ := deltaBound_pos ℓ hLx_pos hLy_pos εx εy AStar
  set denom : ℝ := ‖SStar * AStar - AStar * SStar‖ + 2 * (‖SStar‖ + ‖AStar‖) * δ
  have hdenom_pos : 0 < denom := GameTheory.skewPerturbBound_pos hlam_pos hS_eig hδ_pos
  set τBar : ℝ := lamMin / denom
  have hτBar_pos : 0 < τBar := div_pos hlam_pos hdenom_pos
  set cMin : ℝ := lamMin / 2
  have hcMin_pos : 0 < cMin := half_pos hlam_pos
  set CI : ℝ := 1 + τBar * cAlpha
  have hCI_gt_one : 1 < CI := lt_add_of_pos_right 1 (mul_pos hτBar_pos hcAlpha_pos)
  have hCI_pos : 0 < CI := zero_lt_one.trans hCI_gt_one
  have hS_le_H : ‖SStar‖ ≤ ‖HStar‖ := l2_opNorm_symPart_le HStar
  have hH_pos : 0 < ‖HStar‖ := hlam_pos.trans_le (hlam_le_S.trans hS_le_H)
  set GMax : ℝ := CI * ‖HStar‖
  have hGMax_pos : 0 < GMax := mul_pos hCI_pos hH_pos
  have hcMin_le_GMax : cMin ≤ GMax := by
    have hcMin_le_lam : cMin ≤ lamMin := half_le_self hlam_pos.le
    have hH_le_GMax : ‖HStar‖ ≤ GMax :=
      le_mul_of_one_le_left (norm_nonneg HStar) hCI_gt_one.le
    exact hcMin_le_lam.trans (hlam_le_S.trans (hS_le_H.trans hH_le_GMax))
  obtain ⟨r₀, hr₀_pos, CR, hCR_pos, hcb_sub, hTaylor⟩ :=
    exists_gameGrad_taylor_remainder_bound hΩ_open hΩ_conv hwStar_mem hf hg
  set ηBar : ℝ := min (cMin / GMax ^ 2) (1 / (2 * GMax))
  have hηBar_pos : 0 < ηBar := lt_min (div_pos hcMin_pos (sq_pos_of_pos hGMax_pos))
    (div_pos zero_lt_one (mul_pos two_pos hGMax_pos))
  set r : ℝ := min (min r₀ (cMin / (4 * CI * CR))) (GMax / (2 * CI * CR))
  have hr_pos : 0 < r := lt_min
    (lt_min hr₀_pos (div_pos hcMin_pos (mul_pos (mul_pos (by norm_num) hCI_pos) hCR_pos)))
    (div_pos hGMax_pos (mul_pos (mul_pos two_pos hCI_pos) hCR_pos))
  have hr_le_r₀ : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr_ball_sub : Metric.ball wStar r ⊆ Ω :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr_le_r₀)).trans
      hcb_sub
  refine ⟨τBar, hτBar_pos, ηBar, hηBar_pos, r, hr_pos, hr_ball_sub, fun τ hτ η hη w₀ hw₀ ↦ ?_⟩
  rcases hτ with ⟨hτ_pos, hτ_lt⟩
  rcases hη with ⟨hη_pos, hη_lt⟩
  have hη_lt_c : η < cMin / GMax ^ 2 := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hη_lt_G : η < 1 / (2 * GMax) := lt_of_lt_of_le hη_lt (min_le_right _ _)
  have hηG2 : η * GMax ^ 2 < cMin := (lt_div_iff₀ (sq_pos_of_pos hGMax_pos)).mp hη_lt_c
  have hηG_half : η * GMax < 1 / 2 := by
    have h1 := (lt_div_iff₀ (mul_pos two_pos hGMax_pos)).mp hη_lt_G
    linarith
  set q₀ : ℝ := Real.sqrt (1 - 2 * η * cMin + η ^ 2 * GMax ^ 2)
  have hq₀_nonneg : 0 ≤ q₀ := Real.sqrt_nonneg _
  have hq₀_sq : q₀ ^ 2 = 1 - 2 * η * cMin + η ^ 2 * GMax ^ 2 := by
    refine Real.sq_sqrt ?_
    have hG2_c2 : 0 ≤ GMax ^ 2 - cMin ^ 2 := by nlinarith
    have hid : 1 - 2 * η * cMin + η ^ 2 * GMax ^ 2 =
        (1 - η * cMin) ^ 2 + η ^ 2 * (GMax ^ 2 - cMin ^ 2) := by ring
    linarith [sq_nonneg (1 - η * cMin), mul_nonneg (sq_nonneg η) hG2_c2]
  have hq₀_lt_one : q₀ < 1 := by
    refine (Real.sqrt_lt' one_pos).mpr ?_
    have hdiff : 0 < η * (2 * cMin - η * GMax ^ 2) := mul_pos hη_pos (by linarith)
    linarith
  set q : ℝ := (1 + q₀) / 2
  have hq_mem : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by simp only [q]; linarith, by simp only [q]; linarith⟩
  have hq_step_le : q₀ + η * CI * CR * r ≤ q := by
    have hr_le_c : r ≤ cMin / (4 * CI * CR) := (min_le_left _ _).trans (min_le_right _ _)
    have h4pos : 0 < 4 * CI * CR := mul_pos (mul_pos (by norm_num) hCI_pos) hCR_pos
    have hCICRr : CI * CR * r ≤ cMin / 4 := by
      have h1 := (le_div_iff₀ h4pos).mp hr_le_c
      linarith
    have hηCICRr : η * CI * CR * r ≤ η * cMin / 4 := by
      have h1 : η * (CI * CR * r) ≤ η * (cMin / 4) := mul_le_mul_of_nonneg_left hCICRr hη_pos.le
      linarith
    have h1q₀ : η * cMin ≤ 1 - q₀ ^ 2 := by
      have h1 : 1 - q₀ ^ 2 = η * (2 * cMin - η * GMax ^ 2) := by rw [hq₀_sq]; ring
      have h2 : η * cMin ≤ η * (2 * cMin - η * GMax ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
      linarith
    have h1q₀_lin : η * cMin / 2 ≤ 1 - q₀ := by
      have hprod : (1 - q₀) * (1 + q₀) = 1 - q₀ ^ 2 := by ring
      have h2 : (1 - q₀) * (1 + q₀) ≤ (1 - q₀) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hq₀_lt_one.le)
      linarith
    simp only [q]
    linarith
  have hlower_pos : 0 < 1 - η * GMax - η * CI * CR * r := by
    have hr_le_G : r ≤ GMax / (2 * CI * CR) := min_le_right _ _
    have h2pos : 0 < 2 * CI * CR := mul_pos (mul_pos two_pos hCI_pos) hCR_pos
    have hCICRr : CI * CR * r ≤ GMax / 2 := by
      have h1 := (le_div_iff₀ h2pos).mp hr_le_G
      linarith
    have hηCICRr : η * CI * CR * r ≤ η * GMax / 2 := by
      have h1 : η * (CI * CR * r) ≤ η * (GMax / 2) := mul_le_mul_of_nonneg_left hCICRr hη_pos.le
      linarith
    linarith
  have hstep_bounds : ∀ k : ℕ, (∀ t ≤ k, lmLrsgaSeq f g ℓ εx εy η τ w₀ t ∈ Metric.ball wStar r) →
      ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ (k + 1) - wStar‖ ≤
        (q₀ + η * CI * CR * r) * ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ k - wStar‖ ∧
      (1 - η * GMax - η * CI * CR * r) * ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ k - wStar‖ ≤
        ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ (k + 1) - wStar‖ := by
    intro k hk_ball
    set wk := lmLrsgaSeq f g ℓ εx εy η τ w₀ k
    set pairs := lmLrsgaHistory f g ℓ εx εy η τ w₀ k
    set Kk := lmSkewMatrix pairs
    set Pk := (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) - τ • Kk
    set Gk := Pk * HStar
    have hk_Ω : ∀ t ≤ k, lmLrsgaSeq f g ℓ εx εy η τ w₀ t ∈ Ω :=
      fun t ht ↦ hr_ball_sub (hk_ball t ht)
    have hKk_skew : Kkᵀ = -Kk := transpose_lmSkewMatrix pairs
    have hKk_norm : ‖Kk‖ ≤ cAlpha :=
      norm_lmSkewMatrix_le_of_lipschitz hLx_pos.le hLy_pos.le hLx hLy hk_Ω
    have hΔk_norm : ‖Kk - AStar‖ ≤ δ :=
      norm_lmSkewMatrix_sub_gameSkewPart_le hLx_pos.le hLy_pos.le hLx hLy hk_Ω
    have hPk_norm : ‖Pk‖ ≤ CI := by
      calc
        ‖(1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) - τ • Kk‖
          ≤ ‖(1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)‖ + ‖τ • Kk‖ := norm_sub_le _ _
        _ ≤ 1 + τ * ‖Kk‖ := by
          rw [norm_smul, Real.norm_of_nonneg hτ_pos.le]
          exact add_le_add l2_opNorm_one_le le_rfl
        _ ≤ 1 + τBar * cAlpha :=
          add_le_add le_rfl (mul_le_mul hτ_lt.le hKk_norm (norm_nonneg Kk) hτBar_pos.le)
        _ = CI := rfl
    have hGk_norm : ‖Gk‖ ≤ GMax := by
      calc
        ‖Pk * HStar‖ ≤ ‖Pk‖ * ‖HStar‖ := Matrix.l2_opNorm_mul Pk HStar
        _ ≤ CI * ‖HStar‖ := mul_le_mul_of_nonneg_right hPk_norm (norm_nonneg HStar)
        _ = GMax := rfl
    have hGk_lower : ∀ v : Fin (m + n) → ℝ, cMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Gk *ᵥ v) := by
      intro v
      have hge := GameTheory.dotProduct_one_sub_smul_skew_mul_ge
        hHStar_eq hSStar_symm hAStar_skew hKk_skew hτ_pos.le hS_eig v
      have hpert : ‖SStar * AStar - AStar * SStar‖ +
          ‖SStar * (Kk - AStar) - (Kk - AStar) * SStar‖ +
          ‖(Kk - AStar) * AStar + AStar * (Kk - AStar)‖ ≤ denom :=
        GameTheory.skewPerturbNorm_le hΔk_norm
      have hmul_denom : τ * denom < lamMin := (lt_div_iff₀ hdenom_pos).mp hτ_lt
      have hmul_pert : (τ / 2) * (‖SStar * AStar - AStar * SStar‖ +
          ‖SStar * (Kk - AStar) - (Kk - AStar) * SStar‖ +
          ‖(Kk - AStar) * AStar + AStar * (Kk - AStar)‖) ≤ cMin := by
        have h1 : (τ / 2) * (‖SStar * AStar - AStar * SStar‖ +
            ‖SStar * (Kk - AStar) - (Kk - AStar) * SStar‖ +
            ‖(Kk - AStar) * AStar + AStar * (Kk - AStar)‖) ≤ (τ / 2) * denom :=
          mul_le_mul_of_nonneg_left hpert (div_nonneg hτ_pos.le zero_le_two)
        simp only [cMin]
        linarith
      have hc_ge : cMin ≤ lamMin - (τ / 2) * (‖SStar * AStar - AStar * SStar‖ +
          ‖SStar * (Kk - AStar) - (Kk - AStar) * SStar‖ +
          ‖(Kk - AStar) * AStar + AStar * (Kk - AStar)‖) := by
        simp only [cMin] at hmul_pert ⊢
        linarith
      exact (mul_le_mul_of_nonneg_right hc_ge
        (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)).trans hge
    have hop_q₀ : ‖1 - η • Gk‖ ≤ q₀ :=
      l2_opNorm_one_sub_smul_le hGk_lower hGk_norm hcMin_pos hGMax_pos hη_pos
    have hwk_ball : wk ∈ Metric.ball wStar r := hk_ball k le_rfl
    have hwk_norm_lt : ‖wk - wStar‖ < r := Metric.mem_ball.mp hwk_ball
    have hwk_cb : wk ∈ Metric.closedBall wStar r₀ :=
      Metric.closedBall_subset_closedBall hr_le_r₀ (Metric.ball_subset_closedBall hwk_ball)
    set Rk : EuclideanSpace ℝ (Fin (m + n)) :=
      gameGrad f g wk - WithLp.toLp 2 (HStar *ᵥ (wk - wStar).ofLp)
    have hRk_norm : ‖Rk‖ ≤ CR * ‖wk - wStar‖ ^ 2 := by
      have ht := hTaylor wk hwk_cb
      rwa [hgrad0, sub_zero] at ht
    have hgrad_eq : gameGrad f g wk = WithLp.toLp 2 (HStar *ᵥ (wk - wStar).ofLp) + Rk := by
      simp [Rk]
    have hdecomp : lmLrsgaSeq f g ℓ εx εy η τ w₀ (k + 1) - wStar =
        WithLp.toLp 2 ((1 - η • Gk) *ᵥ (wk - wStar).ofLp) -
          η • WithLp.toLp 2 (Pk *ᵥ Rk.ofLp) := by
      change lmLrsgaMatrixStep pairs η τ wk (gameGrad f g wk) - wStar =
        WithLp.toLp 2 ((1 - η • Gk) *ᵥ (wk - wStar).ofLp) -
          η • WithLp.toLp 2 (Pk *ᵥ Rk.ofLp)
      ext i
      have hF : (gameGrad f g wk).ofLp = HStar *ᵥ (wk - wStar).ofLp + Rk.ofLp := by
        rw [hgrad_eq]
        rfl
      simp only [lmLrsgaMatrixStep_def, Kk, Pk, Gk, hF,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.sub_apply, Pi.smul_apply,
        Pi.add_apply]
      ring
    have hrem_le : ‖η • WithLp.toLp 2 (Pk *ᵥ Rk.ofLp)‖ ≤
        (η * CI * CR * r) * ‖wk - wStar‖ := by
      rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
      calc
        η * ‖WithLp.toLp 2 (Pk *ᵥ Rk.ofLp)‖
          ≤ η * (‖Pk‖ * ‖Rk‖) :=
            mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le Pk Rk) hη_pos.le
        _ ≤ η * (CI * (CR * ‖wk - wStar‖ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ hη_pos.le
            exact mul_le_mul hPk_norm hRk_norm (norm_nonneg Rk) hCI_pos.le
        _ = (η * CI * CR * ‖wk - wStar‖) * ‖wk - wStar‖ := by ring
        _ ≤ (η * CI * CR * r) * ‖wk - wStar‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left hwk_norm_lt.le (by positivity)
    refine ⟨?_, ?_⟩
    · have hlin_le : ‖WithLp.toLp 2 ((1 - η • Gk) *ᵥ (wk - wStar).ofLp)‖ ≤
          q₀ * ‖wk - wStar‖ :=
        (norm_toLp_mulVec_le (1 - η • Gk) (wk - wStar)).trans
          (mul_le_mul_of_nonneg_right hop_q₀ (norm_nonneg _))
      calc
        ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ (k + 1) - wStar‖
          = ‖WithLp.toLp 2 ((1 - η • Gk) *ᵥ (wk - wStar).ofLp) -
              η • WithLp.toLp 2 (Pk *ᵥ Rk.ofLp)‖ := by rw [hdecomp]
        _ ≤ ‖WithLp.toLp 2 ((1 - η • Gk) *ᵥ (wk - wStar).ofLp)‖ +
              ‖η • WithLp.toLp 2 (Pk *ᵥ Rk.ofLp)‖ := norm_sub_le _ _
        _ ≤ q₀ * ‖wk - wStar‖ + (η * CI * CR * r) * ‖wk - wStar‖ :=
            add_le_add hlin_le hrem_le
        _ = (q₀ + η * CI * CR * r) * ‖wk - wStar‖ := by ring
    · have hlin_eq : WithLp.toLp 2 ((1 - η • Gk) *ᵥ (wk - wStar).ofLp) =
          (wk - wStar) - η • WithLp.toLp 2 (Gk *ᵥ (wk - wStar).ofLp) := by
        ext i
        simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
      have hlin_ge : (1 - η * GMax) * ‖wk - wStar‖ ≤
          ‖WithLp.toLp 2 ((1 - η • Gk) *ᵥ (wk - wStar).ofLp)‖ := by
        rw [hlin_eq]
        have hrev := norm_sub_norm_le (wk - wStar) (η • WithLp.toLp 2 (Gk *ᵥ (wk - wStar).ofLp))
        have hGterm : ‖η • WithLp.toLp 2 (Gk *ᵥ (wk - wStar).ofLp)‖ ≤
            (η * GMax) * ‖wk - wStar‖ := by
          rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
          calc
            η * ‖WithLp.toLp 2 (Gk *ᵥ (wk - wStar).ofLp)‖
              ≤ η * (‖Gk‖ * ‖wk - wStar‖) :=
                mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le Gk (wk - wStar)) hη_pos.le
            _ ≤ η * (GMax * ‖wk - wStar‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hGk_norm (norm_nonneg _)) hη_pos.le
            _ = (η * GMax) * ‖wk - wStar‖ := by ring
        linarith
      have hrev2 := norm_sub_norm_le
        (WithLp.toLp 2 ((1 - η • Gk) *ᵥ (wk - wStar).ofLp))
        (η • WithLp.toLp 2 (Pk *ᵥ Rk.ofLp))
      rw [← hdecomp] at hrev2
      linarith
  have hmain : ∀ k : ℕ,
      (∀ t ≤ k, lmLrsgaSeq f g ℓ εx εy η τ w₀ t ∈ Metric.ball wStar r) ∧
      ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ k - wStar‖ ≤ q ^ k * ‖w₀ - wStar‖ := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun t ht ↦ ?_, by simp⟩
      obtain rfl : t = 0 := Nat.le_zero.mp ht
      simpa using hw₀
    | succ k ih =>
      obtain ⟨hball_k, hnorm_k⟩ := ih
      have hupper := (hstep_bounds k hball_k).1
      have hstep_q : ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ (k + 1) - wStar‖ ≤
          q * ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ k - wStar‖ :=
        hupper.trans (mul_le_mul_of_nonneg_right hq_step_le (norm_nonneg _))
      have hk_lt_r : ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ k - wStar‖ < r :=
        Metric.mem_ball.mp (hball_k k le_rfl)
      have hsucc_ball : lmLrsgaSeq f g ℓ εx εy η τ w₀ (k + 1) ∈ Metric.ball wStar r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hq_lt : q * ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ k - wStar‖ < r := by
          by_cases hzero : ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ k - wStar‖ = 0
          · rw [hzero, mul_zero]; exact hr_pos
          · have hpos : 0 < ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ k - wStar‖ :=
              lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
            calc
              q * ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ k - wStar‖
                < 1 * ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ k - wStar‖ :=
                  mul_lt_mul_of_pos_right hq_mem.2 hpos
              _ = ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ k - wStar‖ := one_mul _
              _ < r := hk_lt_r
        exact hstep_q.trans_lt hq_lt
      refine ⟨fun t ht ↦ ?_, ?_⟩
      · rcases Nat.of_le_succ ht with htk | rfl
        · exact hball_k t htk
        · exact hsucc_ball
      · calc
          ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ (k + 1) - wStar‖
            ≤ q * ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ k - wStar‖ := hstep_q
          _ ≤ q * (q ^ k * ‖w₀ - wStar‖) :=
              mul_le_mul_of_nonneg_left hnorm_k hq_mem.1.le
          _ = q ^ (k + 1) * ‖w₀ - wStar‖ := by ring
  refine ⟨fun k ↦ (hmain k).1 k le_rfl, fun hw₀_ne k ↦ ?_, q, hq_mem, fun k ↦ (hmain k).2⟩
  have hne_star : ∀ t : ℕ, lmLrsgaSeq f g ℓ εx εy η τ w₀ t ≠ wStar := by
    intro t
    induction t with
    | zero => simpa using hw₀_ne
    | succ t iht =>
      have hlow := (hstep_bounds t (hmain t).1).2
      have hpos : 0 < ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ t - wStar‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr iht)
      have hsucc_pos : 0 < ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ (t + 1) - wStar‖ :=
        (mul_pos hlower_pos hpos).trans_le hlow
      exact sub_ne_zero.mp (norm_pos_iff.mp hsucc_pos)
  have hpos_k : 0 < ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ k - wStar‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hne_star k))
  have hstep_q : ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ (k + 1) - wStar‖ ≤
      q * ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ k - wStar‖ :=
    (hstep_bounds k (hmain k).1).1.trans (mul_le_mul_of_nonneg_right hq_step_le (norm_nonneg _))
  have hlt_k : ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ (k + 1) - wStar‖ <
      ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ k - wStar‖ := by
    calc
      ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ (k + 1) - wStar‖
        ≤ q * ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ k - wStar‖ := hstep_q
      _ < 1 * ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ k - wStar‖ :=
          mul_lt_mul_of_pos_right hq_mem.2 hpos_k
      _ = ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ k - wStar‖ := one_mul _
  intro heq
  rw [heq] at hlt_k
  exact lt_irrefl _ hlt_k

/-- Local linear convergence of LM-LRSGA around an interior competitive Nash equilibrium
`wStar = joinVec xStar yStar ∈ interior (productSet X Y)`. -/
theorem lmLrsga_local_linear_convergence_of_interior_nash {m n : ℕ} [Nonempty (Fin (m + n))]
    {X : Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + n)))}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ}
    {Lx Ly : ℝ} {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hNE : IsCompetitiveNashEq X Y f g xStar yStar)
    (hw_int : joinVec xStar yStar ∈ interior (productSet X Y))
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_sub : productSet X Y ⊆ Ω)
    (hf : ContDiffOn ℝ 3 f Ω) (hg : ContDiffOn ℝ 3 g Ω)
    (hLx_pos : 0 < Lx) (hLy_pos : 0 < Ly)
    (hLx : ∀ u ∈ Ω, ∀ v ∈ Ω,
      ‖WithLp.toLp 2 (partialX f u - partialX f v)‖ ≤ Lx * ‖u - v‖)
    (hLy : ∀ u ∈ Ω, ∀ v ∈ Ω,
      ‖WithLp.toLp 2 (partialY g u - partialY g v)‖ ≤ Ly * ‖u - v‖)
    (hS : (gameSymPart f g (joinVec xStar yStar)).PosDef)
    (εx εy : ℝ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    let wStar := joinVec xStar yStar
    ∃ τBar > 0, ∃ ηBar > 0, ∃ r > 0, Metric.ball wStar r ⊆ Ω ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τBar, ∀ η ∈ Set.Ioo (0 : ℝ) ηBar,
        ∀ w₀ ∈ Metric.ball wStar r,
          (∀ k : ℕ, lmLrsgaSeq f g ℓ εx εy η τ w₀ k ∈ Metric.ball wStar r) ∧
          (w₀ ≠ wStar → ∀ k : ℕ,
            lmLrsgaSeq f g ℓ εx εy η τ w₀ (k + 1) ≠ lmLrsgaSeq f g ℓ εx εy η τ w₀ k) ∧
          ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
            ‖lmLrsgaSeq f g ℓ εx εy η τ w₀ k - wStar‖ ≤ q ^ k * ‖w₀ - wStar‖ := by
  have hw_mem : joinVec xStar yStar ∈ Ω := hΩ_sub (interior_subset hw_int)
  have hgrad0 : gameGrad f g (joinVec xStar yStar) = 0 :=
    gameGrad_eq_zero_of_interior_nash_on hNE hw_int hΩ_open hΩ_sub
      (hf.differentiableOn (by norm_num)) (hg.differentiableOn (by norm_num))
  exact lmLrsga_local_linear_convergence hΩ_open hΩ_conv hf hg hLx_pos hLy_pos hLx hLy
    hw_mem hgrad0 hS εx εy ℓ hℓ

/-- Concrete non-commuting two-player quadratic game witness (`m = 1, n = 1`) verifying interior
Nash equilibrium optimality, non-commuting symmetric and skew game Hessian parts, positive
definiteness of `gameSymPart f g 0`, global partial-gradient Lipschitz continuity, and local linear
convergence of LM-LRSGA for every history length `ℓ ≥ 1` and regularization `(εx, εy)`. -/
theorem exists_noncommuting_quadratic_game_convergence_witness :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | ‖x‖ ≤ 1}
    let Y : Set (EuclideanSpace ℝ (Fin 1)) := {y | ‖y‖ ≤ 1}
    let Ω : Set (EuclideanSpace ℝ (Fin (1 + 1))) := Metric.ball 0 2
    let f : EuclideanSpace ℝ (Fin (1 + 1)) → ℝ :=
      fun w ↦ (1 / 2 : ℝ) * (w 0) ^ 2 + (w 0) * (w 1)
    let g : EuclideanSpace ℝ (Fin (1 + 1)) → ℝ :=
      fun w ↦ (w 1) ^ 2 - (w 0) * (w 1)
    let wStar : EuclideanSpace ℝ (Fin (1 + 1)) := 0
    IsCompetitiveNashEq X Y f g 0 0 ∧
      wStar ∈ interior (productSet X Y) ∧
      productSet X Y ⊆ Ω ∧
      ContDiffOn ℝ 3 f Ω ∧
      ContDiffOn ℝ 3 g Ω ∧
      gameSymPart (m := 1) (n := 1) f g 0 * gameSkewPart (m := 1) (n := 1) f g 0 ≠
        gameSkewPart (m := 1) (n := 1) f g 0 * gameSymPart (m := 1) (n := 1) f g 0 ∧
      (gameSymPart (m := 1) (n := 1) f g 0).PosDef ∧
      (∀ u v : EuclideanSpace ℝ (Fin (1 + 1)),
        ‖WithLp.toLp 2 (partialX (m := 1) (n := 1) f u -
          partialX (m := 1) (n := 1) f v)‖ ≤ 2 * ‖u - v‖) ∧
      (∀ u v : EuclideanSpace ℝ (Fin (1 + 1)),
        ‖WithLp.toLp 2 (partialY (m := 1) (n := 1) g u -
          partialY (m := 1) (n := 1) g v)‖ ≤ 3 * ‖u - v‖) ∧
      ∀ (εx εy : ℝ) (ℓ : ℕ), 1 ≤ ℓ →
        ∃ τBar > 0, ∃ ηBar > 0, ∃ r > 0, Metric.ball wStar r ⊆ Ω ∧
          ∀ τ ∈ Set.Ioo (0 : ℝ) τBar, ∀ η ∈ Set.Ioo (0 : ℝ) ηBar,
            ∀ w₀ ∈ Metric.ball wStar r,
              (∀ k : ℕ, lmLrsgaSeq (m := 1) (n := 1) f g ℓ εx εy η τ w₀ k ∈
                Metric.ball wStar r) ∧
              (w₀ ≠ wStar → ∀ k : ℕ,
                lmLrsgaSeq (m := 1) (n := 1) f g ℓ εx εy η τ w₀ (k + 1) ≠
                  lmLrsgaSeq (m := 1) (n := 1) f g ℓ εx εy η τ w₀ k) ∧
              ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
                ‖lmLrsgaSeq (m := 1) (n := 1) f g ℓ εx εy η τ w₀ k - wStar‖ ≤
                  q ^ k * ‖w₀ - wStar‖ := by
  intro X Y Ω f g wStar
  have hNE : IsCompetitiveNashEq X Y f g 0 0 := by
    refine ⟨by simp [X], by simp [Y], fun x _ ↦ ?_, fun y _ ↦ ?_⟩
    · simp only [f, joinVec_zero, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, add_zero]
      change 0 ≤ (1 / 2 : ℝ) * (joinVec x (0 : EuclideanSpace ℝ (Fin 1)) (Fin.castAdd 1 0)) ^ 2 +
        joinVec x (0 : EuclideanSpace ℝ (Fin 1)) (Fin.castAdd 1 0) *
          joinVec x (0 : EuclideanSpace ℝ (Fin 1)) (Fin.natAdd 1 0)
      rw [joinVec_castAdd, joinVec_natAdd]
      simp only [PiLp.zero_apply, mul_zero, add_zero]
      positivity
    · simp only [g, joinVec_zero, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, sub_zero]
      change 0 ≤ (joinVec (0 : EuclideanSpace ℝ (Fin 1)) y (Fin.natAdd 1 0)) ^ 2 -
        joinVec (0 : EuclideanSpace ℝ (Fin 1)) y (Fin.castAdd 1 0) *
          joinVec (0 : EuclideanSpace ℝ (Fin 1)) y (Fin.natAdd 1 0)
      rw [joinVec_castAdd, joinVec_natAdd]
      simp only [PiLp.zero_apply, zero_mul, sub_zero]
      positivity
  have hw_int : wStar ∈ interior (productSet X Y) := by
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ⊆ productSet X Y := by
      intro w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [mem_productSet]
      exact ⟨(norm_splitLeft_le w).trans hw.le, (norm_splitRight_le w).trans hw.le⟩
    exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)
  have hΩ_sub : productSet X Y ⊆ Ω := by
    intro w hw
    rw [mem_productSet] at hw
    change ‖splitLeft w‖ ≤ 1 ∧ ‖splitRight w‖ ≤ 1 at hw
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖splitLeft w‖ ≤ 1 := hw.1
    have h2 : ‖splitRight w‖ ≤ 1 := hw.2
    have hsq : ‖w‖ ^ 2 ≤ 2 := by
      calc
        ‖w‖ ^ 2 = ‖splitLeft w‖ ^ 2 + ‖splitRight w‖ ^ 2 :=
          (norm_sq_splitLeft_add_splitRight w).symm
        _ ≤ 1 ^ 2 + 1 ^ 2 := add_le_add
          (sq_le_sq₀ (norm_nonneg _) zero_le_one |>.mpr h1)
          (sq_le_sq₀ (norm_nonneg _) zero_le_one |>.mpr h2)
        _ = 2 := by norm_num
    nlinarith [norm_nonneg w]
  let p₀ : EuclideanSpace ℝ (Fin (1 + 1)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin (1 + 1))).comp
      (WithLp.linearEquiv 2 ℝ (Fin (1 + 1) → ℝ)).toContinuousLinearMap
  let p₁ : EuclideanSpace ℝ (Fin (1 + 1)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin (1 + 1))).comp
      (WithLp.linearEquiv 2 ℝ (Fin (1 + 1) → ℝ)).toContinuousLinearMap
  have hf_eq : f = fun w ↦ (1 / 2 : ℝ) • (p₀ w * p₀ w) + p₀ w * p₁ w := by
    ext w; simp [f, p₀, p₁, sq, smul_eq_mul]
  have hg_eq : g = fun w ↦ p₁ w * p₁ w - p₀ w * p₁ w := by
    ext w; simp [g, p₀, p₁, sq]
  have hf_cd : ContDiffOn ℝ 3 f Ω := by
    rw [hf_eq]
    exact ((p₀.contDiff.mul p₀.contDiff).const_smul (1 / 2 : ℝ)).add
      (p₀.contDiff.mul p₁.contDiff) |>.contDiffOn
  have hg_cd : ContDiffOn ℝ 3 g Ω := by
    rw [hg_eq]
    exact (p₁.contDiff.mul p₁.contDiff).sub (p₀.contDiff.mul p₁.contDiff) |>.contDiffOn
  have hf_deriv : ∀ w, HasFDerivAt f
      ((1 / 2 : ℝ) • (p₀ w • p₀ + p₀ w • p₀) + (p₀ w • p₁ + p₁ w • p₀)) w := fun w ↦ by
    rw [hf_eq]
    exact ((p₀.hasFDerivAt.mul p₀.hasFDerivAt).const_smul (1 / 2 : ℝ)).add
      (p₀.hasFDerivAt.mul p₁.hasFDerivAt)
  have hg_deriv : ∀ w, HasFDerivAt g
      ((p₁ w • p₁ + p₁ w • p₁) - (p₀ w • p₁ + p₁ w • p₀)) w := fun w ↦ by
    rw [hg_eq]
    exact (p₁.hasFDerivAt.mul p₁.hasFDerivAt).sub (p₀.hasFDerivAt.mul p₁.hasFDerivAt)
  have hpx_eq : ∀ w, partialX (m := 1) (n := 1) f w 0 = w 0 + w 1 := fun w ↦ by
    rw [partialX_def]
    dsimp only
    rw [(hf_deriv w).fderiv]
    simp [p₀, p₁, EuclideanSpace.basisFun_apply]
    ring
  have hpy_eq : ∀ w, partialY (m := 1) (n := 1) g w 0 = 2 * w 1 - w 0 := fun w ↦ by
    rw [partialY_def]
    dsimp only
    rw [(hg_deriv w).fderiv]
    simp [p₀, p₁, EuclideanSpace.basisFun_apply]
    ring
  let e := EuclideanSpace.basisFun (Fin (1 + 1)) ℝ
  let HCLM : EuclideanSpace ℝ (Fin (1 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (1 + 1)) :=
    (p₀ + p₁).smulRight (e 0) + ((2 : ℝ) • p₁ - p₀).smulRight (e 1)
  have hgrad_eq : gameGrad (m := 1) (n := 1) f g = HCLM := by
    ext w k
    fin_cases k
    · change (joinVec (WithLp.toLp 2 (partialX (m := 1) (n := 1) f w))
          (WithLp.toLp 2 (partialY (m := 1) (n := 1) g w))) (Fin.castAdd 1 0) =
        (HCLM w) 0
      rw [joinVec_castAdd]
      simp [HCLM, hpx_eq, p₀, p₁, e, EuclideanSpace.basisFun_apply]
    · change (joinVec (WithLp.toLp 2 (partialX (m := 1) (n := 1) f w))
          (WithLp.toLp 2 (partialY (m := 1) (n := 1) g w))) (Fin.natAdd 1 0) =
        (HCLM w) 1
      rw [joinVec_natAdd]
      simp [HCLM, hpy_eq, p₀, p₁, e, EuclideanSpace.basisFun_apply]
  have hH_eq : gameHessian (m := 1) (n := 1) f g 0 = !![1, 1; -1, 2] := by
    rw [gameHessian_def, hgrad_eq, HCLM.hasFDerivAt.fderiv]
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [HCLM, p₀, p₁, e, EuclideanSpace.basisFun_apply]
  have hS_eq : gameSymPart (m := 1) (n := 1) f g 0 = !![1, 0; 0, 2] := by
    rw [gameSymPart_def, hH_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [GameTheory.symPart_apply] <;> norm_num
  have hA_eq : gameSkewPart (m := 1) (n := 1) f g 0 = !![0, 1; -1, 0] := by
    rw [gameSkewPart_def, hH_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [GameTheory.skewPart_apply] <;> norm_num
  have hSA_ne : gameSymPart (m := 1) (n := 1) f g 0 * gameSkewPart (m := 1) (n := 1) f g 0 ≠
      gameSkewPart (m := 1) (n := 1) f g 0 * gameSymPart (m := 1) (n := 1) f g 0 := by
    rw [hS_eq, hA_eq]
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hS_pos : (gameSymPart (m := 1) (n := 1) f g 0).PosDef := by
    rw [hS_eq]
    have hsymm : (!![(1 : ℝ), 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
    have hval : star v ⬝ᵥ (!![(1 : ℝ), 0; 0, 2] *ᵥ v) = (v 0) ^ 2 + 2 * (v 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hval]
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv (by ext i; fin_cases i <;> assumption)
      positivity
    · positivity
  have hLx_glob : ∀ u v : EuclideanSpace ℝ (Fin (1 + 1)),
      ‖WithLp.toLp 2 (partialX (m := 1) (n := 1) f u -
        partialX (m := 1) (n := 1) f v)‖ ≤ 2 * ‖u - v‖ := fun u v ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Pi.sub_apply, hpx_eq]
    have h1 : ((u 0 + u 1) - (v 0 + v 1)) ^ 2 ≤
        2 ^ 2 * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
      nlinarith [sq_nonneg ((u 0 - v 0) - (u 1 - v 1)), sq_nonneg (u 0 - v 0),
        sq_nonneg (u 1 - v 1)]
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hLy_glob : ∀ u v : EuclideanSpace ℝ (Fin (1 + 1)),
      ‖WithLp.toLp 2 (partialY (m := 1) (n := 1) g u -
        partialY (m := 1) (n := 1) g v)‖ ≤ 3 * ‖u - v‖ := fun u v ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Pi.sub_apply, hpy_eq]
    have h1 : ((2 * u 1 - u 0) - (2 * v 1 - v 0)) ^ 2 ≤
        3 ^ 2 * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
      nlinarith [sq_nonneg (2 * (u 0 - v 0) + (u 1 - v 1)), sq_nonneg (u 0 - v 0),
        sq_nonneg (u 1 - v 1)]
    simpa [Real.norm_eq_abs, sq_abs] using h1
  refine ⟨hNE, hw_int, hΩ_sub, hf_cd, hg_cd, hSA_ne, hS_pos, hLx_glob, hLy_glob,
    fun εx εy ℓ hℓ ↦ ?_⟩
  have hw_join : joinVec (0 : EuclideanSpace ℝ (Fin 1)) (0 : EuclideanSpace ℝ (Fin 1)) = wStar := by
    simp [wStar]
  have hw_int' : joinVec (0 : EuclideanSpace ℝ (Fin 1)) (0 : EuclideanSpace ℝ (Fin 1)) ∈
      interior (productSet X Y) := by rw [hw_join]; exact hw_int
  have hS' : (gameSymPart (m := 1) (n := 1) f g
      (joinVec (0 : EuclideanSpace ℝ (Fin 1)) (0 : EuclideanSpace ℝ (Fin 1)))).PosDef := by
    rw [hw_join]; exact hS_pos
  have hconv := lmLrsga_local_linear_convergence_of_interior_nash (m := 1) (n := 1)
    hNE hw_int' Metric.isOpen_ball (convex_ball 0 2) hΩ_sub hf_cd hg_cd
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3)
    (fun u _ v _ ↦ hLx_glob u v) (fun u _ v _ ↦ hLy_glob u v) hS' εx εy ℓ hℓ
  rw [hw_join] at hconv
  exact hconv

end LocalLinearConvergence

end Papers.arxiv_2510_26983
