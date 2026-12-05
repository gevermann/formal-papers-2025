module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijeth Hebbar, Cédric Langbort,
   "Revisiting Regret Benchmarks in Online Non-Stochastic Control", arXiv:2504.16581,
   https://arxiv.org/abs/2504.16581. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.StrongStability
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.OnlineConvex.ProjectedOGD

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Non-Stochastic Control Setup, Steady-State Manifold, and Regret Benchmarks

This module formalizes the linear time-invariant (LTI) control problem setup, superposition
decomposition, steady-state manifold, bounded-input bounded-output (BIBO) stability bounds, and
regret benchmark equivalence from Hebbar and Langbort (`arXiv:2504.16581`):

1. **Euclidean matrix-vector operator**: `mulEuclidean` lifts real matrices
   `Matrix (Fin p) (Fin q) ℝ` to continuous linear maps
   `EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)` with `ℓ²` operator-norm bounds
   `norm_mulEuclidean_le` and `opNorm_mulEuclidean_le`.
2. **LTI trajectories, superposition, and nominal costs**: `disturbedTraj`, `undisturbedTraj`,
   `disturbanceTraj`, the superposition identity `superposition_eq`, shifted nominal cost
   functions `nominalCost`, preservation of convexity and differentiability, and gradient
   invariance `gradient_nominalCost`.
3. **Steady-state manifold and BIBO bounds**: `steadyStateSet`, its topological and convexity
   properties (`steadyStateSet_eq_image`, `steadyStateSet_nonempty`, `steadyStateSet_convex`,
   `steadyStateSet_isCompact`, `steadyStateSet_isClosed`), the canonical steady-state input
   selector `steadyStateInput`, exponential convergence under constant input
   `undisturbedTraj_const_sub_steadyState`, uniform steady-state norm bounds, and explicit BIBO
   trajectory bounds (`biboBound`, `norm_disturbedTraj_le_biboBound`).
4. **Regret benchmarks and equivalence**: `steadyStateRegret`, `constantInputRegret`, attainment and
   comparison lemmas, and the `O(1)` gap between constant-input and steady-state regret
   (`lemma1_const_input_sub_steadyState_le`, `steadyState_sub_const_input_le`,
   `lemma1_regret_equivalence`).

## Main declarations

- `Papers.arxiv_2504_16581.mulEuclidean`, `Papers.arxiv_2504_16581.mulEuclidean_def`,
  `Papers.arxiv_2504_16581.mulEuclidean_apply`, `Papers.arxiv_2504_16581.ofLp_mulEuclidean`,
  `Papers.arxiv_2504_16581.norm_mulEuclidean_le`,
  `Papers.arxiv_2504_16581.opNorm_mulEuclidean_le`, `Papers.arxiv_2504_16581.mulEuclidean_one`,
  `Papers.arxiv_2504_16581.mulEuclidean_zero`, `Papers.arxiv_2504_16581.mulEuclidean_mul`,
  `Papers.arxiv_2504_16581.mulEuclidean_add_matrix`,
  `Papers.arxiv_2504_16581.mulEuclidean_sub_matrix`,
  `Papers.arxiv_2504_16581.mulEuclidean_pow_succ`.
- `Papers.arxiv_2504_16581.disturbedTraj`, `Papers.arxiv_2504_16581.undisturbedTraj`,
  `Papers.arxiv_2504_16581.disturbanceTraj`, `Papers.arxiv_2504_16581.superposition_eq`,
  `Papers.arxiv_2504_16581.nominalCost`,
  `Papers.arxiv_2504_16581.nominalCost_undisturbedTraj`,
  `Papers.arxiv_2504_16581.convexOn_nominalCost`,
  `Papers.arxiv_2504_16581.differentiableAt_nominalCost`,
  `Papers.arxiv_2504_16581.differentiable_nominalCost`,
  `Papers.arxiv_2504_16581.gradient_nominalCost`.
- `Papers.arxiv_2504_16581.steadyStateSet`, `Papers.arxiv_2504_16581.steadyStateSet_eq_image`,
  `Papers.arxiv_2504_16581.steadyStateSet_nonempty`,
  `Papers.arxiv_2504_16581.steadyStateSet_convex`,
  `Papers.arxiv_2504_16581.steadyStateSet_isCompact`,
  `Papers.arxiv_2504_16581.steadyStateSet_isClosed`,
  `Papers.arxiv_2504_16581.steadyStateInput`,
  `Papers.arxiv_2504_16581.undisturbedTraj_const_sub_steadyState`,
  `Papers.arxiv_2504_16581.norm_le_of_mem_steadyStateSet`,
  `Papers.arxiv_2504_16581.norm_sub_le_of_mem_steadyStateSet`,
  `Papers.arxiv_2504_16581.biboBound`,
  `Papers.arxiv_2504_16581.norm_disturbedTraj_le_biboBound`.
- `Papers.arxiv_2504_16581.steadyStateRegret`,
  `Papers.arxiv_2504_16581.constantInputRegret`,
  `Papers.arxiv_2504_16581.exists_isMinOn_steadyStateSet`,
  `Papers.arxiv_2504_16581.exists_isMinOn_constantInput`,
  `Papers.arxiv_2504_16581.steadyStateRegret_eq_sub_of_isMinOn`,
  `Papers.arxiv_2504_16581.constantInputRegret_eq_sub_of_isMinOn`,
  `Papers.arxiv_2504_16581.le_steadyStateRegret`,
  `Papers.arxiv_2504_16581.le_constantInputRegret`,
  `Papers.arxiv_2504_16581.steadyStateRegret_le_of_forall`,
  `Papers.arxiv_2504_16581.constantInputRegret_le_of_forall`,
  `Papers.arxiv_2504_16581.lemma1_const_input_sub_steadyState_le`,
  `Papers.arxiv_2504_16581.steadyState_sub_const_input_le`,
  `Papers.arxiv_2504_16581.lemma1_regret_equivalence`.

## Source correspondence

Corresponds to `root.tex` (`\label{sec:setup}` and
`\label{sec:disturbed_sys}`):
- `\label{eq:LTI-sys-disturbed}`: `disturbedTraj`, `undisturbedTraj`, `disturbanceTraj`.
- `\label{eq:superposition_x}`,
  `\label{eq:superpos_disturbance}`: `superposition_eq`.
- `\label{eq:equiv_grad}`: `nominalCost`, `gradient_nominalCost`.
- `\label{def:ss_set}`: `steadyStateSet`.
- `\label{eq:reg-defn-x}`, `\label{eq:reg-defn-u}`: `steadyStateRegret`, `constantInputRegret`.
- `\label{lem:equiv-regret}`: `lemma1_const_input_sub_steadyState_le`,
  `lemma1_regret_equivalence`.

## Formalization Notes

- Strong stability in the source omits the explicit condition-number
  bound `‖H‖ * ‖H⁻¹‖ ≤ κ` from the displayed environment while invoking it in the proof of
  `\label{thm:undist_regret_bound}`; formalized via `Matrix.IsStrongStable A κ γ`.
- In the proof of `\label{lem:equiv-regret}`, the source swaps `\cR(T) - \cR^u(T)` in an
  intermediate display; the stated inequality `\cR_u(T) - \cR_x(T) ≤ 2 * κ * L * D ^ 2 / γ`
  holds as claimed (established by evaluating at the minimizer of `\cR_u(T)` and its image
  in `\cX`).
-/

@[expose] public section

open Filter
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2504_16581

/-! ### Euclidean Matrix-Vector Operator -/

section MulEuclidean

/-- Continuous linear operator on `EuclideanSpace ℝ` induced by multiplication on the left by
a real matrix `A : Matrix (Fin p) (Fin q) ℝ`. -/
noncomputable def mulEuclidean {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin p) (n := Fin q)).trans
    LinearMap.toContinuousLinearMap A

/-- Definitional characterization of `mulEuclidean`. -/
theorem mulEuclidean_def {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    mulEuclidean A =
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin p) (n := Fin q)).trans
        LinearMap.toContinuousLinearMap A := rfl

/-- Evaluation of `mulEuclidean A` on a Euclidean vector `x`. -/
@[simp, grind =]
theorem mulEuclidean_apply {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    mulEuclidean A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl

/-- Underlying coordinate tuple of `mulEuclidean A x`. -/
@[simp, grind =]
theorem ofLp_mulEuclidean {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    (mulEuclidean A x).ofLp = A *ᵥ x.ofLp := rfl

/-- Euclidean vector norm bound `‖mulEuclidean A x‖ ≤ ‖A‖ * ‖x‖` under the `ℓ²` operator
norm on matrices. -/
theorem norm_mulEuclidean_le {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    ‖mulEuclidean A x‖ ≤ ‖A‖ * ‖x‖ :=
  A.l2_opNorm_mulVec x

/-- Operator norm bound `‖mulEuclidean A‖ ≤ ‖A‖` under the `ℓ²` operator norm on matrices. -/
theorem opNorm_mulEuclidean_le {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    ‖mulEuclidean A‖ ≤ ‖A‖ :=
  (Matrix.l2_opNorm_def A).le

/-- Applying `mulEuclidean` to the identity matrix yields the identity operator. -/
@[simp, grind =]
theorem mulEuclidean_one {p : ℕ} :
    mulEuclidean (1 : Matrix (Fin p) (Fin p) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)) := by
  ext x i
  simp

/-- Applying `mulEuclidean` to the zero matrix yields the zero operator. -/
@[simp, grind =]
theorem mulEuclidean_zero {p q : ℕ} :
    mulEuclidean (0 : Matrix (Fin p) (Fin q) ℝ) = 0 := by
  ext x i
  simp

/-- Multiplicativity of `mulEuclidean` under matrix multiplication. -/
theorem mulEuclidean_mul {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) :
    mulEuclidean (A * B) = (mulEuclidean A).comp (mulEuclidean B) := by
  ext x i
  simp [Matrix.mulVec_mulVec]

/-- Additivity of `mulEuclidean` in the matrix argument. -/
theorem mulEuclidean_add_matrix {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    mulEuclidean (A + B) = mulEuclidean A + mulEuclidean B := by
  ext x i
  simp [Matrix.add_mulVec]

/-- Subtractivity of `mulEuclidean` in the matrix argument. -/
theorem mulEuclidean_sub_matrix {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    mulEuclidean (A - B) = mulEuclidean A - mulEuclidean B := by
  ext x i
  simp [Matrix.sub_mulVec]

/-- Successor-power decomposition `mulEuclidean (A ^ (k + 1)) = (mulEuclidean A).comp
(mulEuclidean (A ^ k))`. -/
theorem mulEuclidean_pow_succ {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (k : ℕ) :
    mulEuclidean (A ^ (k + 1)) = (mulEuclidean A).comp (mulEuclidean (A ^ k)) := by
  rw [pow_succ', mulEuclidean_mul]

end MulEuclidean

/-! ### LTI Trajectories, Superposition, and Nominal Costs -/

section Trajectories

/-- Disturbed discrete-time LTI state trajectory starting at `x₁` under control sequence `u`
and disturbance sequence `w`: `x 0 = x₁` and `x (t + 1) = A x t + B u t + w t`. -/
noncomputable def disturbedTraj {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (x₁ : EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M)) (w : ℕ → EuclideanSpace ℝ (Fin N)) :
    ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => x₁
  | t + 1 => mulEuclidean A (disturbedTraj A B x₁ u w t) + mulEuclidean B (u t) + w t

/-- Structural recursion characterization of `disturbedTraj`. -/
theorem disturbedTraj_def {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (x₁ : EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M)) (w : ℕ → EuclideanSpace ℝ (Fin N)) :
    disturbedTraj A B x₁ u w =
      Nat.rec x₁ (fun t xt ↦ mulEuclidean A xt + mulEuclidean B (u t) + w t) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [disturbedTraj, ih]

/-- Initial state `disturbedTraj A B x₁ u w 0 = x₁`. -/
@[simp, grind =]
theorem disturbedTraj_zero {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (x₁ : EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M)) (w : ℕ → EuclideanSpace ℝ (Fin N)) :
    disturbedTraj A B x₁ u w 0 = x₁ := rfl

/-- One-step state transition equation for `disturbedTraj`. -/
@[simp, grind =]
theorem disturbedTraj_succ {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (x₁ : EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M)) (w : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    disturbedTraj A B x₁ u w (t + 1) =
      mulEuclidean A (disturbedTraj A B x₁ u w t) + mulEuclidean B (u t) + w t := rfl

/-- Undisturbed (nominal) discrete-time LTI state trajectory starting at `x₁` under control
sequence `u`, defined by setting the disturbance sequence to `0`. -/
noncomputable def undisturbedTraj {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (x₁ : EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M)) : ℕ → EuclideanSpace ℝ (Fin N) :=
  disturbedTraj A B x₁ u 0

/-- Definitional characterization of `undisturbedTraj`. -/
theorem undisturbedTraj_def {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (x₁ : EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M)) :
    undisturbedTraj A B x₁ u = disturbedTraj A B x₁ u 0 := rfl

/-- Initial state `undisturbedTraj A B x₁ u 0 = x₁`. -/
@[simp, grind =]
theorem undisturbedTraj_zero {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (x₁ : EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M)) :
    undisturbedTraj A B x₁ u 0 = x₁ := rfl

/-- One-step state transition equation for `undisturbedTraj`. -/
@[simp, grind =]
theorem undisturbedTraj_succ {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (x₁ : EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M)) (t : ℕ) :
    undisturbedTraj A B x₁ u (t + 1) =
      mulEuclidean A (undisturbedTraj A B x₁ u t) + mulEuclidean B (u t) := by
  simp [undisturbedTraj_def]

/-- Coordinate identification of `undisturbedTraj` with `Matrix.controlTrajectory`. -/
theorem ofLp_undisturbedTraj_eq_controlTrajectory {N M : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (x₁ : EuclideanSpace ℝ (Fin N)) (u : ℕ → EuclideanSpace ℝ (Fin M)) (t : ℕ) :
    (undisturbedTraj A B x₁ u t).ofLp =
      Matrix.controlTrajectory A B x₁.ofLp (fun s ↦ (u s).ofLp) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [undisturbedTraj_succ, Matrix.controlTrajectory_succ, WithLp.ofLp_add,
      ofLp_mulEuclidean, ofLp_mulEuclidean, ih]

/-- Zero-initial-state, zero-input disturbance trajectory starting at `0`:
`xd 0 = 0` and `xd (t + 1) = A xd t + w t`. -/
noncomputable def disturbanceTraj {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin N)) : ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => 0
  | t + 1 => mulEuclidean A (disturbanceTraj A w t) + w t

/-- Structural recursion characterization of `disturbanceTraj`. -/
theorem disturbanceTraj_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin N)) :
    disturbanceTraj A w = Nat.rec 0 (fun t xt ↦ mulEuclidean A xt + w t) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [disturbanceTraj, ih]

/-- Initial state `disturbanceTraj A w 0 = 0`. -/
@[simp, grind =]
theorem disturbanceTraj_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin N)) :
    disturbanceTraj A w 0 = 0 := rfl

/-- One-step state transition equation for `disturbanceTraj`. -/
@[simp, grind =]
theorem disturbanceTraj_succ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    disturbanceTraj A w (t + 1) = mulEuclidean A (disturbanceTraj A w t) + w t := rfl

/-- Under an identically zero disturbance sequence, `disturbanceTraj` vanishes at all times. -/
@[simp, grind =]
theorem disturbanceTraj_zero_seq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (t : ℕ) :
    disturbanceTraj A 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- **LTI Superposition Principle**: every disturbed trajectory decomposes as the sum of the
undisturbed trajectory and the disturbance trajectory. -/
theorem superposition_eq {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (x₁ : EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M)) (w : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    disturbedTraj A B x₁ u w t =
      undisturbedTraj A B x₁ u t + disturbanceTraj A w t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [disturbedTraj_succ, undisturbedTraj_succ, disturbanceTraj_succ, ih, map_add]
    abel

/-- Shifted nominal cost function `nominalCost f xd t x = f t (x + xd t)` used to reduce
disturbed online control to disturbance-free online control. -/
def nominalCost {N : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (xd : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  f t (x + xd t)

/-- Definitional unfolding of `nominalCost`. -/
theorem nominalCost_def {N : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (xd : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    nominalCost f xd t x = f t (x + xd t) := rfl

/-- Pointwise evaluation of `nominalCost`. -/
@[simp, grind =]
theorem nominalCost_apply {N : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (xd : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    nominalCost f xd t x = f t (x + xd t) := rfl

/-- Evaluating `nominalCost` along the undisturbed trajectory recovers the true stage cost
along the disturbed trajectory. -/
theorem nominalCost_undisturbedTraj {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (x₁ : EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M)) (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (t : ℕ) :
    nominalCost f (disturbanceTraj A w) t (undisturbedTraj A B x₁ u t) =
      f t (disturbedTraj A B x₁ u w t) := by
  rw [nominalCost_apply, ← superposition_eq]

/-- Global convexity on `Set.univ` is preserved by shifting the argument in `nominalCost`. -/
theorem convexOn_nominalCost {N : ℕ} {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ∀ t, ConvexOn ℝ Set.univ (f t)) (xd : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    ConvexOn ℝ Set.univ (nominalCost f xd t) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [nominalCost_apply]
  have hlin : (a • x + b • y) + xd t = a • (x + xd t) + b • (y + xd t) := by
    rw [smul_add, smul_add]
    have h1 : a • xd t + b • xd t = xd t := by
      rw [← add_smul, hab, one_smul]
    calc a • x + b • y + xd t
        = a • x + b • y + (a • xd t + b • xd t) := by rw [h1]
      _ = a • x + a • xd t + (b • y + b • xd t) := by abel_nf
  rw [hlin]
  exact (hf t).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Pointwise differentiability of `nominalCost f xd t` at `x` from differentiability of
`f t` at `x + xd t`. -/
theorem differentiableAt_nominalCost {N : ℕ} {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (xd : ℕ → EuclideanSpace ℝ (Fin N)) {t : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hf : DifferentiableAt ℝ (f t) (x + xd t)) :
    DifferentiableAt ℝ (nominalCost f xd t) x :=
  hf.comp x (differentiableAt_id.add_const (xd t))

/-- Global differentiability of `nominalCost f xd t` from global differentiability of `f t`. -/
theorem differentiable_nominalCost {N : ℕ} {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ∀ t, Differentiable ℝ (f t)) (xd : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    Differentiable ℝ (nominalCost f xd t) :=
  fun x ↦ differentiableAt_nominalCost xd (hf t (x + xd t))

/-- Gradient invariance under translation: `gradient (nominalCost f xd t) x =
gradient (f t) (x + xd t)`. -/
theorem gradient_nominalCost {N : ℕ} {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (xd : ℕ → EuclideanSpace ℝ (Fin N)) {t : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hf : DifferentiableAt ℝ (f t) (x + xd t)) :
    gradient (nominalCost f xd t) x = gradient (f t) (x + xd t) := by
  have hcomp : HasFDerivAt (nominalCost f xd t)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
        (gradient (f t) (x + xd t))).comp (ContinuousLinearMap.id ℝ _)) x :=
    hf.hasGradientAt.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (xd t))
  rw [ContinuousLinearMap.comp_id] at hcomp
  exact hcomp.hasGradientAt.gradient.trans ((InnerProductSpace.toDual ℝ _).symm_apply_apply _)

end Trajectories

/-! ### Steady-State Manifold and BIBO Stability Bounds -/

section SteadyStateAndBIBO

private lemma matrix_inv_mul_of_isUnit {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsUnit M) : M⁻¹ * M = 1 := by
  obtain ⟨u, rfl⟩ := hM
  exact Matrix.nonsing_inv_mul (u : Matrix (Fin N) (Fin N) ℝ)
    (Matrix.isUnit_det_of_right_inverse u.mul_inv)

private lemma matrix_mul_inv_of_isUnit {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsUnit M) : M * M⁻¹ = 1 := by
  obtain ⟨u, rfl⟩ := hM
  exact Matrix.mul_nonsing_inv (u : Matrix (Fin N) (Fin N) ℝ)
    (Matrix.isUnit_det_of_right_inverse u.mul_inv)

/-- Steady-state manifold `{x | ∃ u ∈ U, x = A x + B u}` of states reachable as equilibria
under constant inputs in `U`. -/
def steadyStateSet {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M))) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ∃ u ∈ U, x = mulEuclidean A x + mulEuclidean B u}

/-- Definitional characterization of `steadyStateSet`. -/
theorem steadyStateSet_def {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M))) :
    steadyStateSet A B U = {x | ∃ u ∈ U, x = mulEuclidean A x + mulEuclidean B u} := rfl

/-- Membership characterization for `steadyStateSet`. -/
@[simp, grind =]
theorem mem_steadyStateSet_iff {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ steadyStateSet A B U ↔ ∃ u ∈ U, x = mulEuclidean A x + mulEuclidean B u := Iff.rfl

/-- Characterization of membership in `steadyStateSet` via `(I - A) x = B u`. -/
theorem mem_steadyStateSet_iff_mulEuclidean_one_sub {N M : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin M))) (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ steadyStateSet A B U ↔ ∃ u ∈ U, mulEuclidean (1 - A) x = mulEuclidean B u := by
  rw [mem_steadyStateSet_iff]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [mulEuclidean_sub_matrix, sub_apply, mulEuclidean_one, ContinuousLinearMap.id_apply,
    sub_eq_iff_eq_add', eq_comm]

/-- When `1 - A` is invertible, `steadyStateSet A B U` is the linear image
`((1 - A)⁻¹ B) '' U`. -/
theorem steadyStateSet_eq_image {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (hA : IsUnit (1 - A)) :
    steadyStateSet A B U =
      (fun u ↦ mulEuclidean (1 - A)⁻¹ (mulEuclidean B u)) '' U := by
  ext x
  rw [mem_steadyStateSet_iff_mulEuclidean_one_sub, Set.mem_image]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc mulEuclidean (1 - A)⁻¹ (mulEuclidean B u)
        = mulEuclidean (1 - A)⁻¹ (mulEuclidean (1 - A) x) := by rw [h]
      _ = mulEuclidean ((1 - A)⁻¹ * (1 - A)) x := by
          rw [mulEuclidean_mul, ContinuousLinearMap.comp_apply]
      _ = x := by rw [matrix_inv_mul_of_isUnit hA]; simp
  · calc mulEuclidean (1 - A) x
        = mulEuclidean (1 - A) (mulEuclidean (1 - A)⁻¹ (mulEuclidean B u)) := by rw [← h]
      _ = mulEuclidean ((1 - A) * (1 - A)⁻¹) (mulEuclidean B u) := by
          rw [mulEuclidean_mul, ContinuousLinearMap.comp_apply]
      _ = mulEuclidean B u := by rw [matrix_mul_inv_of_isUnit hA]; simp

/-- Nonemptiness of `steadyStateSet A B U` when `1 - A` is invertible and `U` is nonempty. -/
theorem steadyStateSet_nonempty {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (B : Matrix (Fin N) (Fin M) ℝ) {U : Set (EuclideanSpace ℝ (Fin M))}
    (hA : IsUnit (1 - A)) (hU : U.Nonempty) :
    (steadyStateSet A B U).Nonempty := by
  rw [steadyStateSet_eq_image B U hA]
  exact hU.image _

/-- Convexity of `steadyStateSet A B U` when `U` is convex. -/
theorem steadyStateSet_convex {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) {U : Set (EuclideanSpace ℝ (Fin M))}
    (hU : Convex ℝ U) :
    Convex ℝ (steadyStateSet A B U) := by
  rintro x ⟨u, hu, hx⟩ y ⟨v, hv, hy⟩ a b ha hb hab
  refine ⟨a • u + b • v, hU hu hv ha hb hab, ?_⟩
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  calc a • x + b • y
      = a • (mulEuclidean A x + mulEuclidean B u) +
          b • (mulEuclidean A y + mulEuclidean B v) := by rw [← hx, ← hy]
    _ = (a • mulEuclidean A x + a • mulEuclidean B u) +
          (b • mulEuclidean A y + b • mulEuclidean B v) := by rw [smul_add, smul_add]
    _ = (a • mulEuclidean A x + b • mulEuclidean A y) +
          (a • mulEuclidean B u + b • mulEuclidean B v) := by abel

/-- Compactness of `steadyStateSet A B U` when `1 - A` is invertible and `U` is closed and
bounded. -/
theorem steadyStateSet_isCompact {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (B : Matrix (Fin N) (Fin M) ℝ) {U : Set (EuclideanSpace ℝ (Fin M))}
    (hA : IsUnit (1 - A)) (hU_closed : IsClosed U) (hU_bdd : Bornology.IsBounded U) :
    IsCompact (steadyStateSet A B U) := by
  have hU_compact : IsCompact U := Metric.isCompact_of_isClosed_isBounded hU_closed hU_bdd
  rw [steadyStateSet_eq_image B U hA]
  exact hU_compact.image (by fun_prop)

/-- Closedness of `steadyStateSet A B U` when `1 - A` is invertible and `U` is closed and
bounded. -/
theorem steadyStateSet_isClosed {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (B : Matrix (Fin N) (Fin M) ℝ) {U : Set (EuclideanSpace ℝ (Fin M))}
    (hA : IsUnit (1 - A)) (hU_closed : IsClosed U) (hU_bdd : Bornology.IsBounded U) :
    IsClosed (steadyStateSet A B U) :=
  (steadyStateSet_isCompact B hA hU_closed hU_bdd).isClosed

/-- Canonical selector picking an input `u ∈ U` satisfying `z = A z + B u` for `z` in the
steady-state manifold `steadyStateSet A B U`. -/
noncomputable def steadyStateInput {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (z : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin M) :=
  Classical.epsilon fun u ↦ u ∈ U ∧ z = mulEuclidean A z + mulEuclidean B u

/-- Definitional unfolding of `steadyStateInput`. -/
theorem steadyStateInput_def {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (z : EuclideanSpace ℝ (Fin N)) :
    steadyStateInput A B U z =
      Classical.epsilon fun u ↦ u ∈ U ∧ z = mulEuclidean A z + mulEuclidean B u := rfl

private lemma steadyStateInput_spec {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ steadyStateSet A B U) :
    steadyStateInput A B U z ∈ U ∧
      z = mulEuclidean A z + mulEuclidean B (steadyStateInput A B U z) :=
  Classical.epsilon_spec ((mem_steadyStateSet_iff A B U z).mp hz)

/-- The canonical steady-state input `steadyStateInput A B U z` belongs to `U` whenever
`z ∈ steadyStateSet A B U`. -/
theorem steadyStateInput_mem {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ steadyStateSet A B U) :
    steadyStateInput A B U z ∈ U :=
  (steadyStateInput_spec hz).1

/-- Equilibrium identity `z = A z + B (steadyStateInput A B U z)` for `z ∈ steadyStateSet A B U`. -/
theorem eq_add_steadyStateInput {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ steadyStateSet A B U) :
    z = mulEuclidean A z + mulEuclidean B (steadyStateInput A B U z) :=
  (steadyStateInput_spec hz).2

/-- Input inversion identity `B (steadyStateInput A B U z) = (I - A) z` for
`z ∈ steadyStateSet A B U`. -/
theorem mulEuclidean_steadyStateInput {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ steadyStateSet A B U) :
    mulEuclidean B (steadyStateInput A B U z) = mulEuclidean (1 - A) z := by
  have h := eq_add_steadyStateInput hz
  rw [mulEuclidean_sub_matrix, sub_apply, mulEuclidean_one, ContinuousLinearMap.id_apply]
  calc mulEuclidean B (steadyStateInput A B U z)
      = (mulEuclidean A z + mulEuclidean B (steadyStateInput A B U z)) - mulEuclidean A z := by
          abel
    _ = z - mulEuclidean A z := by rw [← h]

/-- Exact error evolution under constant control: if `x = A x + B u`, then
`undisturbedTraj A B x₁ (fun _ ↦ u) t - x = A ^ t (x₁ - x)`. -/
theorem undisturbedTraj_const_sub_steadyState {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} (x₁ : EuclideanSpace ℝ (Fin N))
    {x : EuclideanSpace ℝ (Fin N)} {u : EuclideanSpace ℝ (Fin M)}
    (hx : x = mulEuclidean A x + mulEuclidean B u) (t : ℕ) :
    undisturbedTraj A B x₁ (fun _ ↦ u) t - x = mulEuclidean (A ^ t) (x₁ - x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [undisturbedTraj_succ, mulEuclidean_pow_succ, ContinuousLinearMap.comp_apply, ← ih]
    calc (mulEuclidean A (undisturbedTraj A B x₁ (fun _ ↦ u) t) + mulEuclidean B u) - x
        = (mulEuclidean A (undisturbedTraj A B x₁ (fun _ ↦ u) t) + mulEuclidean B u) -
            (mulEuclidean A x + mulEuclidean B u) := by rw [← hx]
      _ = mulEuclidean A (undisturbedTraj A B x₁ (fun _ ↦ u) t - x) := by
          rw [map_sub]; abel

/-- Every steady state `x ∈ steadyStateSet A B U` inherits any uniform norm bound `D` satisfied
by all undisturbed trajectories from `x₁` under inputs in `U`. -/
theorem norm_le_of_mem_steadyStateSet {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))} {κ γ D : ℝ}
    (hA : Matrix.IsStrongStable A κ γ) {x₁ : EuclideanSpace ℝ (Fin N)}
    (hD : ∀ u : ℕ → EuclideanSpace ℝ (Fin M), (∀ t, u t ∈ U) →
      ∀ t, ‖undisturbedTraj A B x₁ u t‖ ≤ D)
    (x : EuclideanSpace ℝ (Fin N)) (hx : x ∈ steadyStateSet A B U) :
    ‖x‖ ≤ D := by
  obtain ⟨u, hu, hfix⟩ := (mem_steadyStateSet_iff A B U x).mp hx
  have hbound : ∀ t : ℕ, ‖x‖ ≤ D + κ * (1 - γ) ^ t * ‖x₁ - x‖ := fun t ↦ by
    have hxt : ‖undisturbedTraj A B x₁ (fun _ ↦ u) t‖ ≤ D := hD (fun _ ↦ u) (fun _ ↦ hu) t
    have herr : ‖undisturbedTraj A B x₁ (fun _ ↦ u) t - x‖ ≤
        κ * (1 - γ) ^ t * ‖x₁ - x‖ := by
      rw [undisturbedTraj_const_sub_steadyState x₁ hfix t]
      exact (norm_mulEuclidean_le (A ^ t) (x₁ - x)).trans
        (mul_le_mul_of_nonneg_right (hA.l2_opNorm_pow_le t) (norm_nonneg _))
    calc ‖x‖
        = ‖undisturbedTraj A B x₁ (fun _ ↦ u) t -
            (undisturbedTraj A B x₁ (fun _ ↦ u) t - x)‖ := by congr 1; abel
      _ ≤ ‖undisturbedTraj A B x₁ (fun _ ↦ u) t‖ +
            ‖undisturbedTraj A B x₁ (fun _ ↦ u) t - x‖ := norm_sub_le _ _
      _ ≤ D + κ * (1 - γ) ^ t * ‖x₁ - x‖ := add_le_add hxt herr
  have hlim : Tendsto (fun t : ℕ ↦ D + κ * (1 - γ) ^ t * ‖x₁ - x‖) atTop (𝓝 D) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.mpr hA.gamma_le_one) (sub_lt_self 1 hA.pos_gamma)
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul hpow).mul_const ‖x₁ - x‖)
  exact ge_of_tendsto hlim (Eventually.of_forall hbound)

/-- Any two steady states `z₁, z₂ ∈ steadyStateSet A B U` satisfy `‖z₁ - z₂‖ ≤ 2 * D` whenever
`W` is nonempty and all disturbed trajectories under inputs in `U` and disturbances in `W` have
norm at most `D`. -/
theorem norm_sub_le_of_mem_steadyStateSet {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {W : Set (EuclideanSpace ℝ (Fin N))} {κ γ D : ℝ}
    (hA : Matrix.IsStrongStable A κ γ) (hW : W.Nonempty)
    {x₁ : EuclideanSpace ℝ (Fin N)}
    (hD : ∀ (u : ℕ → EuclideanSpace ℝ (Fin M)) (w : ℕ → EuclideanSpace ℝ (Fin N)),
      (∀ t, u t ∈ U) → (∀ t, w t ∈ W) → ∀ t, ‖disturbedTraj A B x₁ u w t‖ ≤ D)
    {z₁ z₂ : EuclideanSpace ℝ (Fin N)}
    (hz₁ : z₁ ∈ steadyStateSet A B U) (hz₂ : z₂ ∈ steadyStateSet A B U) :
    ‖z₁ - z₂‖ ≤ 2 * D := by
  obtain ⟨w₀, hw₀⟩ := hW
  obtain ⟨u₁, hu₁, hfix₁⟩ := (mem_steadyStateSet_iff A B U z₁).mp hz₁
  obtain ⟨u₂, hu₂, hfix₂⟩ := (mem_steadyStateSet_iff A B U z₂).mp hz₂
  let wseq : ℕ → EuclideanSpace ℝ (Fin N) := fun _ ↦ w₀
  have hbound : ∀ t : ℕ, ‖z₁ - z₂‖ ≤ 2 * D + κ * (1 - γ) ^ t * ‖z₂ - z₁‖ := fun t ↦ by
    have hx₁ : ‖disturbedTraj A B x₁ (fun _ ↦ u₁) wseq t‖ ≤ D :=
      hD (fun _ ↦ u₁) wseq (fun _ ↦ hu₁) (fun _ ↦ hw₀) t
    have hx₂ : ‖disturbedTraj A B x₁ (fun _ ↦ u₂) wseq t‖ ≤ D :=
      hD (fun _ ↦ u₂) wseq (fun _ ↦ hu₂) (fun _ ↦ hw₀) t
    have hdiff_traj :
        disturbedTraj A B x₁ (fun _ ↦ u₁) wseq t -
          disturbedTraj A B x₁ (fun _ ↦ u₂) wseq t =
        (z₁ - z₂) + mulEuclidean (A ^ t) (z₂ - z₁) := by
      have he₁ := sub_eq_iff_eq_add'.mp (undisturbedTraj_const_sub_steadyState x₁ hfix₁ t)
      have he₂ := sub_eq_iff_eq_add'.mp (undisturbedTraj_const_sub_steadyState x₁ hfix₂ t)
      rw [superposition_eq, superposition_eq, he₁, he₂]
      have hmap : mulEuclidean (A ^ t) (x₁ - z₁) - mulEuclidean (A ^ t) (x₁ - z₂) =
          mulEuclidean (A ^ t) (z₂ - z₁) := by
        rw [← map_sub]
        congr 1
        abel
      calc (z₁ + mulEuclidean (A ^ t) (x₁ - z₁) + disturbanceTraj A wseq t) -
            (z₂ + mulEuclidean (A ^ t) (x₁ - z₂) + disturbanceTraj A wseq t)
          = (z₁ - z₂) + (mulEuclidean (A ^ t) (x₁ - z₁) -
              mulEuclidean (A ^ t) (x₁ - z₂)) := by abel
        _ = (z₁ - z₂) + mulEuclidean (A ^ t) (z₂ - z₁) := by rw [hmap]
    have herr : ‖mulEuclidean (A ^ t) (z₂ - z₁)‖ ≤ κ * (1 - γ) ^ t * ‖z₂ - z₁‖ :=
      (norm_mulEuclidean_le (A ^ t) (z₂ - z₁)).trans
        (mul_le_mul_of_nonneg_right (hA.l2_opNorm_pow_le t) (norm_nonneg _))
    calc ‖z₁ - z₂‖
        = ‖(disturbedTraj A B x₁ (fun _ ↦ u₁) wseq t -
              disturbedTraj A B x₁ (fun _ ↦ u₂) wseq t) -
            mulEuclidean (A ^ t) (z₂ - z₁)‖ := by rw [hdiff_traj]; congr 1; abel
      _ ≤ (‖disturbedTraj A B x₁ (fun _ ↦ u₁) wseq t‖ +
              ‖disturbedTraj A B x₁ (fun _ ↦ u₂) wseq t‖) +
            ‖mulEuclidean (A ^ t) (z₂ - z₁)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ 2 * D + κ * (1 - γ) ^ t * ‖z₂ - z₁‖ := by linarith
  have hlim : Tendsto (fun t : ℕ ↦ 2 * D + κ * (1 - γ) ^ t * ‖z₂ - z₁‖) atTop (𝓝 (2 * D)) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.mpr hA.gamma_le_one) (sub_lt_self 1 hA.pos_gamma)
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul hpow).mul_const ‖z₂ - z₁‖)
  exact ge_of_tendsto hlim (Eventually.of_forall hbound)

/-- Explicit BIBO state-norm bound `κ * ‖x₁‖ + κ * (‖B‖ * sup_{u ∈ U} ‖u‖ + sup_{w ∈ W} ‖w‖) / γ`
for `(κ, γ)`-strongly stable LTI systems with bounded input and disturbance sets. -/
noncomputable def biboBound {N M : ℕ} (κ γ : ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (x₁ : EuclideanSpace ℝ (Fin N)) (U : Set (EuclideanSpace ℝ (Fin M)))
    (W : Set (EuclideanSpace ℝ (Fin N))) : ℝ :=
  κ * ‖x₁‖ + κ * (‖B‖ * sSup (norm '' U) + sSup (norm '' W)) / γ

/-- Definitional unfolding of `biboBound`. -/
theorem biboBound_def {N M : ℕ} (κ γ : ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (x₁ : EuclideanSpace ℝ (Fin N)) (U : Set (EuclideanSpace ℝ (Fin M)))
    (W : Set (EuclideanSpace ℝ (Fin N))) :
    biboBound κ γ B x₁ U W =
      κ * ‖x₁‖ + κ * (‖B‖ * sSup (norm '' U) + sSup (norm '' W)) / γ := rfl

private lemma sSup_norm_image_nonneg {E : Type*} [SeminormedAddCommGroup E] (S : Set E) :
    0 ≤ sSup (norm '' S) := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact norm_nonneg x

private lemma bddAbove_norm_image_of_isBounded {E : Type*} [SeminormedAddCommGroup E]
    {S : Set E} (hS : Bornology.IsBounded S) :
    BddAbove (norm '' S) := by
  obtain ⟨C, hC⟩ := hS.exists_norm_le
  exact ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact hC x hx⟩

/-- Nonnegativity of `biboBound` when `0 ≤ κ` and `0 ≤ γ`. -/
theorem biboBound_nonneg {N M : ℕ} {κ γ : ℝ} (hκ : 0 ≤ κ) (hγ : 0 ≤ γ)
    (B : Matrix (Fin N) (Fin M) ℝ) (x₁ : EuclideanSpace ℝ (Fin N))
    (U : Set (EuclideanSpace ℝ (Fin M))) (W : Set (EuclideanSpace ℝ (Fin N))) :
    0 ≤ biboBound κ γ B x₁ U W := by
  have hU : 0 ≤ sSup (norm '' U) := sSup_norm_image_nonneg U
  have hW : 0 ≤ sSup (norm '' W) := sSup_norm_image_nonneg W
  rw [biboBound_def]
  positivity

private lemma disturbedTraj_eq_pow_add_sum {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (x₁ : EuclideanSpace ℝ (Fin N))
    (u : ℕ → EuclideanSpace ℝ (Fin M)) (w : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    disturbedTraj A B x₁ u w t =
      mulEuclidean (A ^ t) x₁ +
        ∑ k ∈ Finset.range t,
          (mulEuclidean (A ^ (t - 1 - k)) (mulEuclidean B (u k)) +
            mulEuclidean (A ^ (t - 1 - k)) (w k)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [disturbedTraj_succ, ih, mulEuclidean_pow_succ, ContinuousLinearMap.comp_apply,
      map_add, map_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      mulEuclidean_one, ContinuousLinearMap.id_apply]
    have hsum :
        ∑ k ∈ Finset.range t,
          mulEuclidean A
            (mulEuclidean (A ^ (t - 1 - k)) (mulEuclidean B (u k)) +
              mulEuclidean (A ^ (t - 1 - k)) (w k)) =
        ∑ k ∈ Finset.range t,
          (mulEuclidean (A ^ (t - k)) (mulEuclidean B (u k)) +
            mulEuclidean (A ^ (t - k)) (w k)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < t := Finset.mem_range.mp hk
      have hexp : t - k = (t - 1 - k) + 1 := by omega
      rw [map_add, hexp, mulEuclidean_pow_succ, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply]
    rw [hsum]
    abel

private lemma sum_one_sub_pow_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 - γ) ^ t ≤ 1 / γ := by
  have hgeom : Summable (fun t : ℕ ↦ (1 - γ) ^ t) :=
    summable_geometric_of_lt_one (sub_nonneg.mpr hγ1) (sub_lt_self 1 hγ0)
  have hle : ∑ t ∈ Finset.range T, (1 - γ) ^ t ≤ ∑' t : ℕ, (1 - γ) ^ t :=
    hgeom.sum_le_tsum (Finset.range T) fun t _ ↦ pow_nonneg (sub_nonneg.mpr hγ1) t
  have htsum : ∑' t : ℕ, (1 - γ) ^ t = 1 / γ := by
    rw [tsum_geometric_of_lt_one (sub_nonneg.mpr hγ1) (sub_lt_self 1 hγ0),
      sub_sub_cancel, one_div]
  exact hle.trans_eq htsum

/-- Explicit BIBO norm bound on `disturbedTraj` in terms of uniform step bounds `R_u` and `R_w`
on controls and disturbances. -/
theorem norm_disturbedTraj_le_of_norm_le {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (B : Matrix (Fin N) (Fin M) ℝ) (x₁ : EuclideanSpace ℝ (Fin N))
    {u : ℕ → EuclideanSpace ℝ (Fin M)} {w : ℕ → EuclideanSpace ℝ (Fin N)}
    {κ γ R_u R_w : ℝ} (hA : Matrix.IsStrongStable A κ γ) (hRu : 0 ≤ R_u) (hRw : 0 ≤ R_w)
    (t : ℕ) (hu : ∀ s < t, ‖u s‖ ≤ R_u) (hw : ∀ s < t, ‖w s‖ ≤ R_w) :
    ‖disturbedTraj A B x₁ u w t‖ ≤ κ * ‖x₁‖ + κ * (‖B‖ * R_u + R_w) / γ := by
  rw [disturbedTraj_eq_pow_add_sum]
  have hx₁ : ‖mulEuclidean (A ^ t) x₁‖ ≤ κ * ‖x₁‖ := by
    have h1 := (norm_mulEuclidean_le (A ^ t) x₁).trans
      (mul_le_mul_of_nonneg_right (hA.l2_opNorm_pow_le t) (norm_nonneg x₁))
    have hpow : (1 - γ) ^ t ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hA.gamma_le_one) (sub_le_self 1 hA.pos_gamma.le)
    calc ‖mulEuclidean (A ^ t) x₁‖
        ≤ κ * (1 - γ) ^ t * ‖x₁‖ := h1
      _ ≤ κ * 1 * ‖x₁‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hA.pos_kappa.le) (norm_nonneg x₁)
      _ = κ * ‖x₁‖ := by ring
  have hterm : ∀ k ∈ Finset.range t,
      ‖mulEuclidean (A ^ (t - 1 - k)) (mulEuclidean B (u k)) +
          mulEuclidean (A ^ (t - 1 - k)) (w k)‖ ≤
        κ * (‖B‖ * R_u + R_w) * (1 - γ) ^ (t - 1 - k) := fun k hk ↦ by
    have hk' : k < t := Finset.mem_range.mp hk
    have hBu : ‖mulEuclidean B (u k)‖ ≤ ‖B‖ * R_u :=
      (norm_mulEuclidean_le B (u k)).trans (mul_le_mul_of_nonneg_left (hu k hk') (norm_nonneg B))
    have hpow_nn : 0 ≤ κ * (1 - γ) ^ (t - 1 - k) :=
      mul_nonneg hA.pos_kappa.le (pow_nonneg (sub_nonneg.mpr hA.gamma_le_one) _)
    have h1 : ‖mulEuclidean (A ^ (t - 1 - k)) (mulEuclidean B (u k))‖ ≤
        κ * (1 - γ) ^ (t - 1 - k) * (‖B‖ * R_u) :=
      (norm_mulEuclidean_le (A ^ (t - 1 - k)) (mulEuclidean B (u k))).trans
        (mul_le_mul (hA.l2_opNorm_pow_le (t - 1 - k)) hBu (norm_nonneg _) hpow_nn)
    have h2 : ‖mulEuclidean (A ^ (t - 1 - k)) (w k)‖ ≤ κ * (1 - γ) ^ (t - 1 - k) * R_w :=
      (norm_mulEuclidean_le (A ^ (t - 1 - k)) (w k)).trans
        (mul_le_mul (hA.l2_opNorm_pow_le (t - 1 - k)) (hw k hk') (norm_nonneg _) hpow_nn)
    exact (norm_add_le _ _).trans (by linarith)
  have hcoeff : 0 ≤ κ * (‖B‖ * R_u + R_w) := by
    have hκ : 0 ≤ κ := hA.pos_kappa.le
    positivity
  have hsum :
      ‖∑ k ∈ Finset.range t,
          (mulEuclidean (A ^ (t - 1 - k)) (mulEuclidean B (u k)) +
            mulEuclidean (A ^ (t - 1 - k)) (w k))‖ ≤
        κ * (‖B‖ * R_u + R_w) / γ := by
    calc ‖∑ k ∈ Finset.range t,
            (mulEuclidean (A ^ (t - 1 - k)) (mulEuclidean B (u k)) +
              mulEuclidean (A ^ (t - 1 - k)) (w k))‖
        ≤ ∑ k ∈ Finset.range t, κ * (‖B‖ * R_u + R_w) * (1 - γ) ^ (t - 1 - k) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = κ * (‖B‖ * R_u + R_w) * ∑ k ∈ Finset.range t, (1 - γ) ^ (t - 1 - k) := by
          rw [← Finset.mul_sum]
      _ = κ * (‖B‖ * R_u + R_w) * ∑ j ∈ Finset.range t, (1 - γ) ^ j := by
          rw [Finset.sum_range_reflect (fun j ↦ (1 - γ) ^ j) t]
      _ ≤ κ * (‖B‖ * R_u + R_w) * (1 / γ) :=
          mul_le_mul_of_nonneg_left (sum_one_sub_pow_le hA.pos_gamma hA.gamma_le_one t) hcoeff
      _ = κ * (‖B‖ * R_u + R_w) / γ := mul_one_div _ _
  exact (norm_add_le _ _).trans (add_le_add hx₁ hsum)

/-- Uniform BIBO norm bound `‖disturbedTraj A B x₁ u w t‖ ≤ biboBound κ γ B x₁ U W` under strong
stability and bounded input and disturbance sets. -/
theorem norm_disturbedTraj_le_biboBound {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (B : Matrix (Fin N) (Fin M) ℝ) (x₁ : EuclideanSpace ℝ (Fin N))
    {U : Set (EuclideanSpace ℝ (Fin M))} {W : Set (EuclideanSpace ℝ (Fin N))}
    {u : ℕ → EuclideanSpace ℝ (Fin M)} {w : ℕ → EuclideanSpace ℝ (Fin N)}
    {κ γ : ℝ} (hA : Matrix.IsStrongStable A κ γ)
    (hU : Bornology.IsBounded U) (hW : Bornology.IsBounded W)
    (hu : ∀ t, u t ∈ U) (hw : ∀ t, w t ∈ W) (t : ℕ) :
    ‖disturbedTraj A B x₁ u w t‖ ≤ biboBound κ γ B x₁ U W := by
  have hbu := bddAbove_norm_image_of_isBounded hU
  have hbw := bddAbove_norm_image_of_isBounded hW
  exact norm_disturbedTraj_le_of_norm_le B x₁ hA
    (sSup_norm_image_nonneg U) (sSup_norm_image_nonneg W) t
    (fun s _ ↦ le_csSup hbu (Set.mem_image_of_mem norm (hu s)))
    (fun s _ ↦ le_csSup hbw (Set.mem_image_of_mem norm (hw s)))

/-- Uniform BIBO norm bound `‖undisturbedTraj A B x₁ u t‖ ≤ biboBound κ γ B x₁ U ∅` for
undisturbed trajectories under strong stability and a bounded input set. -/
theorem norm_undisturbedTraj_le_biboBound {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (B : Matrix (Fin N) (Fin M) ℝ) (x₁ : EuclideanSpace ℝ (Fin N))
    {U : Set (EuclideanSpace ℝ (Fin M))} {u : ℕ → EuclideanSpace ℝ (Fin M)}
    {κ γ : ℝ} (hA : Matrix.IsStrongStable A κ γ) (hU : Bornology.IsBounded U)
    (hu : ∀ t, u t ∈ U) (t : ℕ) :
    ‖undisturbedTraj A B x₁ u t‖ ≤ biboBound κ γ B x₁ U ∅ := by
  have hbu := bddAbove_norm_image_of_isBounded hU
  have hzero : (sSup (norm '' (∅ : Set (EuclideanSpace ℝ (Fin N)))) : ℝ) = 0 := by simp
  rw [undisturbedTraj_def, biboBound_def, hzero]
  exact norm_disturbedTraj_le_of_norm_le B x₁ hA (sSup_norm_image_nonneg U) le_rfl t
    (fun s _ ↦ le_csSup hbu (Set.mem_image_of_mem norm (hu s)))
    (fun s _ ↦ by simp)

end SteadyStateAndBIBO

/-! ### Regret Benchmarks and Equivalence -/

section RegretBenchmarks

/-- Steady-state regret over horizon `T`: cumulative cost of trajectory `x` minus the infimal
cumulative cost over constant equilibrium states `z ∈ steadyStateSet A B U`. -/
noncomputable def steadyStateRegret {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, f t (x t) -
    sInf ((fun z ↦ ∑ t ∈ Finset.range T, f t z) '' steadyStateSet A B U)

/-- Definitional unfolding of `steadyStateRegret`. -/
theorem steadyStateRegret_def {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (T : ℕ) :
    steadyStateRegret A B U f x T =
      ∑ t ∈ Finset.range T, f t (x t) -
        sInf ((fun z ↦ ∑ t ∈ Finset.range T, f t z) '' steadyStateSet A B U) := rfl

/-- Constant-input regret over horizon `T`: cumulative cost of trajectory `x` minus the infimal
cumulative cost among trajectories driven by constant controls `u ∈ U` from `x₁` under
disturbances `w`. -/
noncomputable def constantInputRegret {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, f t (x t) -
    sInf ((fun u ↦ ∑ t ∈ Finset.range T, f t (disturbedTraj A B x₁ (fun _ ↦ u) w t)) '' U)

/-- Definitional unfolding of `constantInputRegret`. -/
theorem constantInputRegret_def {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (T : ℕ) :
    constantInputRegret A B U x₁ w f x T =
      ∑ t ∈ Finset.range T, f t (x t) -
        sInf ((fun u ↦
          ∑ t ∈ Finset.range T, f t (disturbedTraj A B x₁ (fun _ ↦ u) w t)) '' U) := rfl

private lemma continuous_range_sum {E : Type*} [TopologicalSpace E]
    (f : ℕ → E → ℝ) (hf : ∀ t, Continuous (f t)) (T : ℕ) :
    Continuous (fun x ↦ ∑ t ∈ Finset.range T, f t x) := by
  induction T with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
  | succ T ih => simp only [Finset.sum_range_succ]; exact ih.add (hf T)

/-- Existence of a cumulative-cost minimizer in `steadyStateSet A B U` when `1 - A` is invertible,
`U` is nonempty, closed, and bounded, and each `f t` is continuous. -/
theorem exists_isMinOn_steadyStateSet {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (B : Matrix (Fin N) (Fin M) ℝ) {U : Set (EuclideanSpace ℝ (Fin M))}
    (hA : IsUnit (1 - A)) (hU_ne : U.Nonempty) (hU_closed : IsClosed U)
    (hU_bdd : Bornology.IsBounded U) {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ∀ t, Continuous (f t)) (T : ℕ) :
    ∃ xStar ∈ steadyStateSet A B U,
      IsMinOn (fun z ↦ ∑ t ∈ Finset.range T, f t z) (steadyStateSet A B U) xStar :=
  (steadyStateSet_isCompact B hA hU_closed hU_bdd).exists_isMinOn
    (steadyStateSet_nonempty B hA hU_ne) (continuous_range_sum f hf T).continuousOn

private lemma continuous_disturbedTraj_const {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (x₁ : EuclideanSpace ℝ (Fin N))
    (w : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    Continuous (fun u : EuclideanSpace ℝ (Fin M) ↦ disturbedTraj A B x₁ (fun _ ↦ u) w t) := by
  induction t with
  | zero => simp only [disturbedTraj_zero]; exact continuous_const
  | succ t ih =>
    simp only [disturbedTraj_succ]
    exact ((ContinuousLinearMap.continuous (mulEuclidean A)).comp ih).add
      (ContinuousLinearMap.continuous (mulEuclidean B)) |>.add continuous_const

/-- Existence of a cumulative-cost minimizer among constant inputs `u ∈ U` when `U` is nonempty,
closed, and bounded and each `f t` is continuous. -/
theorem exists_isMinOn_constantInput {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (x₁ : EuclideanSpace ℝ (Fin N))
    (w : ℕ → EuclideanSpace ℝ (Fin N)) {U : Set (EuclideanSpace ℝ (Fin M))}
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_bdd : Bornology.IsBounded U)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} (hf : ∀ t, Continuous (f t)) (T : ℕ) :
    ∃ uStar ∈ U,
      IsMinOn (fun u ↦ ∑ t ∈ Finset.range T, f t (disturbedTraj A B x₁ (fun _ ↦ u) w t))
        U uStar := by
  have hcomp : IsCompact U := Metric.isCompact_of_isClosed_isBounded hU_closed hU_bdd
  have hcont : Continuous
      (fun u ↦ ∑ t ∈ Finset.range T, f t (disturbedTraj A B x₁ (fun _ ↦ u) w t)) :=
    continuous_range_sum (fun t u ↦ f t (disturbedTraj A B x₁ (fun _ ↦ u) w t))
      (fun t ↦ (hf t).comp (continuous_disturbedTraj_const A B x₁ w t)) T
  exact hcomp.exists_isMinOn hU_ne hcont.continuousOn

private lemma sInf_image_eq_of_isMinOn {α : Type*} {g : α → ℝ} {S : Set α} {a : α}
    (ha : a ∈ S) (hmin : IsMinOn g S a) :
    sInf (g '' S) = g a := by
  refine le_antisymm ?_ ?_
  · have hbdd : BddBelow (g '' S) := ⟨g a, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
    exact csInf_le hbdd ⟨a, ha, rfl⟩
  · exact le_csInf ⟨g a, a, ha, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy)

/-- Evaluation of `steadyStateRegret` at a minimizer `xStar ∈ steadyStateSet A B U`. -/
theorem steadyStateRegret_eq_sub_of_isMinOn {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} (x : ℕ → EuclideanSpace ℝ (Fin N)) (T : ℕ)
    {xStar : EuclideanSpace ℝ (Fin N)} (hxStar : xStar ∈ steadyStateSet A B U)
    (hmin : IsMinOn (fun z ↦ ∑ t ∈ Finset.range T, f t z) (steadyStateSet A B U) xStar) :
    steadyStateRegret A B U f x T =
      ∑ t ∈ Finset.range T, f t (x t) - ∑ t ∈ Finset.range T, f t xStar := by
  rw [steadyStateRegret_def, sInf_image_eq_of_isMinOn hxStar hmin]

/-- Evaluation of `constantInputRegret` at a minimizer `uStar ∈ U`. -/
theorem constantInputRegret_eq_sub_of_isMinOn {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    (x₁ : EuclideanSpace ℝ (Fin N)) (w : ℕ → EuclideanSpace ℝ (Fin N))
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} (x : ℕ → EuclideanSpace ℝ (Fin N)) (T : ℕ)
    {uStar : EuclideanSpace ℝ (Fin M)} (huStar : uStar ∈ U)
    (hmin : IsMinOn
      (fun u ↦ ∑ t ∈ Finset.range T, f t (disturbedTraj A B x₁ (fun _ ↦ u) w t)) U uStar) :
    constantInputRegret A B U x₁ w f x T =
      ∑ t ∈ Finset.range T, f t (x t) -
        ∑ t ∈ Finset.range T, f t (disturbedTraj A B x₁ (fun _ ↦ uStar) w t) := by
  rw [constantInputRegret_def, sInf_image_eq_of_isMinOn huStar hmin]

/-- Pointwise comparator lower bound for `steadyStateRegret` against any
`z ∈ steadyStateSet A B U`. -/
theorem le_steadyStateRegret {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    (hA : IsUnit (1 - A)) (hU_closed : IsClosed U) (hU_bdd : Bornology.IsBounded U)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} (hf : ∀ t, Continuous (f t))
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (T : ℕ)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ steadyStateSet A B U) :
    ∑ t ∈ Finset.range T, f t (x t) - ∑ t ∈ Finset.range T, f t z ≤
      steadyStateRegret A B U f x T := by
  have hcomp := steadyStateSet_isCompact B hA hU_closed hU_bdd
  have hbdd : BddBelow ((fun w ↦ ∑ t ∈ Finset.range T, f t w) '' steadyStateSet A B U) :=
    (hcomp.image (continuous_range_sum f hf T)).bddBelow
  rw [steadyStateRegret_def]
  exact sub_le_sub_left (csInf_le hbdd ⟨z, hz, rfl⟩) _

/-- Pointwise comparator lower bound for `constantInputRegret` against any `u ∈ U`. -/
theorem le_constantInputRegret {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    (x₁ : EuclideanSpace ℝ (Fin N)) (w : ℕ → EuclideanSpace ℝ (Fin N))
    (hU_closed : IsClosed U) (hU_bdd : Bornology.IsBounded U)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} (hf : ∀ t, Continuous (f t))
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (T : ℕ)
    {u : EuclideanSpace ℝ (Fin M)} (hu : u ∈ U) :
    ∑ t ∈ Finset.range T, f t (x t) -
        ∑ t ∈ Finset.range T, f t (disturbedTraj A B x₁ (fun _ ↦ u) w t) ≤
      constantInputRegret A B U x₁ w f x T := by
  have hcomp : IsCompact U := Metric.isCompact_of_isClosed_isBounded hU_closed hU_bdd
  have hcont : Continuous
      (fun v ↦ ∑ t ∈ Finset.range T, f t (disturbedTraj A B x₁ (fun _ ↦ v) w t)) :=
    continuous_range_sum (fun t v ↦ f t (disturbedTraj A B x₁ (fun _ ↦ v) w t))
      (fun t ↦ (hf t).comp (continuous_disturbedTraj_const A B x₁ w t)) T
  have hbdd : BddBelow
      ((fun v ↦ ∑ t ∈ Finset.range T, f t (disturbedTraj A B x₁ (fun _ ↦ v) w t)) '' U) :=
    (hcomp.image hcont).bddBelow
  rw [constantInputRegret_def]
  exact sub_le_sub_left (csInf_le hbdd ⟨u, hu, rfl⟩) _

/-- Universal comparator upper bound for `steadyStateRegret`: if every `z ∈ steadyStateSet A B U`
satisfies `∑ t ∈ Finset.range T, f t (x t) - ∑ t ∈ Finset.range T, f t z ≤ R`, then
`steadyStateRegret A B U f x T ≤ R`. -/
theorem steadyStateRegret_le_of_forall {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    (hA : IsUnit (1 - A)) (hU_ne : U.Nonempty) (hU_closed : IsClosed U)
    (hU_bdd : Bornology.IsBounded U) {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ∀ t, Continuous (f t)) (x : ℕ → EuclideanSpace ℝ (Fin N)) (T : ℕ) {R : ℝ}
    (hR : ∀ z ∈ steadyStateSet A B U,
      ∑ t ∈ Finset.range T, f t (x t) - ∑ t ∈ Finset.range T, f t z ≤ R) :
    steadyStateRegret A B U f x T ≤ R := by
  obtain ⟨xStar, hxStar, hmin⟩ := exists_isMinOn_steadyStateSet B hA hU_ne hU_closed hU_bdd hf T
  rw [steadyStateRegret_eq_sub_of_isMinOn x T hxStar hmin]
  exact hR xStar hxStar

/-- Universal comparator upper bound for `constantInputRegret`: if every `u ∈ U` satisfies
`∑ t ∈ Finset.range T, f t (x t) - ∑ t ∈ Finset.range T, f t (disturbedTraj A B x₁ (fun _ ↦ u)`
`w t) ≤ R`, then `constantInputRegret A B U x₁ w f x T ≤ R`. -/
theorem constantInputRegret_le_of_forall {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))}
    (x₁ : EuclideanSpace ℝ (Fin N)) (w : ℕ → EuclideanSpace ℝ (Fin N))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_bdd : Bornology.IsBounded U)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} (hf : ∀ t, Continuous (f t))
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (T : ℕ) {R : ℝ}
    (hR : ∀ u ∈ U,
      ∑ t ∈ Finset.range T, f t (x t) -
        ∑ t ∈ Finset.range T, f t (disturbedTraj A B x₁ (fun _ ↦ u) w t) ≤ R) :
    constantInputRegret A B U x₁ w f x T ≤ R := by
  obtain ⟨uStar, huStar, hmin⟩ :=
    exists_isMinOn_constantInput A B x₁ w hU_ne hU_closed hU_bdd hf T
  rw [constantInputRegret_eq_sub_of_isMinOn x₁ w x T huStar hmin]
  exact hR uStar huStar

private lemma sum_steadyState_geom_le {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))} {κ γ D L : ℝ}
    (hA : Matrix.IsStrongStable A κ γ) (x₁ : EuclideanSpace ℝ (Fin N))
    {xStar : EuclideanSpace ℝ (Fin N)} (hxStar : xStar ∈ steadyStateSet A B U)
    {uStar : EuclideanSpace ℝ (Fin M)} (huStar : uStar ∈ U)
    (hfix : xStar = mulEuclidean A xStar + mulEuclidean B uStar)
    (hD : ∀ u : ℕ → EuclideanSpace ℝ (Fin M), (∀ t, u t ∈ U) →
      ∀ t, ‖undisturbedTraj A B x₁ u t‖ ≤ D)
    (hL : 0 ≤ L) (T : ℕ) :
    ∑ t ∈ Finset.range T, L * D * ‖undisturbedTraj A B x₁ (fun _ ↦ uStar) t - xStar‖ ≤
      2 * κ * L * D ^ 2 / γ := by
  have hx₁ : ‖x₁‖ ≤ D := hD (fun _ ↦ uStar) (fun _ ↦ huStar) 0
  have hxStar_norm : ‖xStar‖ ≤ D := norm_le_of_mem_steadyStateSet hA hD xStar hxStar
  have hD0 : 0 ≤ D := (norm_nonneg x₁).trans hx₁
  have hdiff₀ : ‖x₁ - xStar‖ ≤ 2 * D := by
    calc ‖x₁ - xStar‖
        ≤ ‖x₁‖ + ‖xStar‖ := norm_sub_le x₁ xStar
      _ ≤ D + D := add_le_add hx₁ hxStar_norm
      _ = 2 * D := by ring
  have hterm : ∀ t ∈ Finset.range T,
      L * D * ‖undisturbedTraj A B x₁ (fun _ ↦ uStar) t - xStar‖ ≤
        (2 * κ * L * D ^ 2) * (1 - γ) ^ t := fun t _ ↦ by
    have herr : ‖undisturbedTraj A B x₁ (fun _ ↦ uStar) t - xStar‖ ≤
        κ * (1 - γ) ^ t * (2 * D) := by
      rw [undisturbedTraj_const_sub_steadyState x₁ hfix t]
      have h1 := (norm_mulEuclidean_le (A ^ t) (x₁ - xStar)).trans
        (mul_le_mul_of_nonneg_right (hA.l2_opNorm_pow_le t) (norm_nonneg _))
      have hpow_nn : 0 ≤ κ * (1 - γ) ^ t :=
        mul_nonneg hA.pos_kappa.le (pow_nonneg (sub_nonneg.mpr hA.gamma_le_one) t)
      exact h1.trans (mul_le_mul_of_nonneg_left hdiff₀ hpow_nn)
    calc L * D * ‖undisturbedTraj A B x₁ (fun _ ↦ uStar) t - xStar‖
        ≤ L * D * (κ * (1 - γ) ^ t * (2 * D)) :=
          mul_le_mul_of_nonneg_left herr (mul_nonneg hL hD0)
      _ = (2 * κ * L * D ^ 2) * (1 - γ) ^ t := by ring
  have hcoeff : 0 ≤ 2 * κ * L * D ^ 2 := by
    have hκ : 0 ≤ κ := hA.pos_kappa.le
    positivity
  calc ∑ t ∈ Finset.range T, L * D * ‖undisturbedTraj A B x₁ (fun _ ↦ uStar) t - xStar‖
      ≤ ∑ t ∈ Finset.range T, (2 * κ * L * D ^ 2) * (1 - γ) ^ t := Finset.sum_le_sum hterm
    _ = (2 * κ * L * D ^ 2) * ∑ t ∈ Finset.range T, (1 - γ) ^ t := by rw [← Finset.mul_sum]
    _ ≤ (2 * κ * L * D ^ 2) * (1 / γ) :=
        mul_le_mul_of_nonneg_left (sum_one_sub_pow_le hA.pos_gamma hA.gamma_le_one T) hcoeff
    _ = 2 * κ * L * D ^ 2 / γ := mul_one_div _ _

/-- **Equivalence of Benchmarks (Pointwise Constant-Input Bound)**: for any steady-state pair
`xStar ∈ steadyStateSet A B U` and `uStar ∈ U` with `xStar = A xStar + B uStar`, the cumulative cost
along `undisturbedTraj A B x₁ (fun _ ↦ uStar)` exceeds the steady-state cost at `xStar` by at
most `2 * κ * L * D ^ 2 / γ`. -/
theorem lemma1_const_input_sub_steadyState_le {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))} {κ γ D L : ℝ}
    (hA : Matrix.IsStrongStable A κ γ) (x₁ : EuclideanSpace ℝ (Fin N))
    {xStar : EuclideanSpace ℝ (Fin N)} (hxStar : xStar ∈ steadyStateSet A B U)
    {uStar : EuclideanSpace ℝ (Fin M)} (huStar : uStar ∈ U)
    (hfix : xStar = mulEuclidean A xStar + mulEuclidean B uStar)
    (hD : ∀ u : ℕ → EuclideanSpace ℝ (Fin M), (∀ t, u t ∈ U) →
      ∀ t, ‖undisturbedTraj A B x₁ u t‖ ≤ D)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_diff : ∀ t, Differentiable ℝ (f t))
    (hL : 0 ≤ L) (hf_grad : ∀ t x, ‖x‖ ≤ D → ‖gradient (f t) x‖ ≤ L * D) (T : ℕ) :
    ∑ t ∈ Finset.range T, f t (undisturbedTraj A B x₁ (fun _ ↦ uStar) t) -
        ∑ t ∈ Finset.range T, f t xStar ≤
      2 * κ * L * D ^ 2 / γ := by
  have hstep : ∀ t : ℕ,
      f t (undisturbedTraj A B x₁ (fun _ ↦ uStar) t) - f t xStar ≤
        L * D * ‖undisturbedTraj A B x₁ (fun _ ↦ uStar) t - xStar‖ := fun t ↦ by
    set xt := undisturbedTraj A B x₁ (fun _ ↦ uStar) t
    have hsub := (hf_conv t).inner_gradient_sub_le (hf_diff t xt) xStar
    have h1 : f t xt - f t xStar ≤ ⟪gradient (f t) xt, xt - xStar⟫_ℝ := by
      rw [show xt - xStar = -(xStar - xt) by abel, inner_neg_right]
      linarith
    have h2 : ⟪gradient (f t) xt, xt - xStar⟫_ℝ ≤ ‖gradient (f t) xt‖ * ‖xt - xStar‖ :=
      real_inner_le_norm _ _
    have hgrad : ‖gradient (f t) xt‖ ≤ L * D :=
      hf_grad t xt (hD (fun _ ↦ uStar) (fun _ ↦ huStar) t)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hgrad (norm_nonneg _)))
  rw [← Finset.sum_sub_distrib]
  exact (Finset.sum_le_sum fun t _ ↦ hstep t).trans
    (sum_steadyState_geom_le hA x₁ hxStar huStar hfix hD hL T)

/-- **Reverse Constant-Input vs. Steady-State Bound**: for any steady-state pair
`xStar ∈ steadyStateSet A B U` and `uStar ∈ U` with `xStar = A xStar + B uStar`, the cumulative
steady-state cost at `xStar` exceeds the cumulative cost along
`undisturbedTraj A B x₁ (fun _ ↦ uStar)` by at most `2 * κ * L * D ^ 2 / γ`. -/
theorem steadyState_sub_const_input_le {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))} {κ γ D L : ℝ}
    (hA : Matrix.IsStrongStable A κ γ) (x₁ : EuclideanSpace ℝ (Fin N))
    {xStar : EuclideanSpace ℝ (Fin N)} (hxStar : xStar ∈ steadyStateSet A B U)
    {uStar : EuclideanSpace ℝ (Fin M)} (huStar : uStar ∈ U)
    (hfix : xStar = mulEuclidean A xStar + mulEuclidean B uStar)
    (hD : ∀ u : ℕ → EuclideanSpace ℝ (Fin M), (∀ t, u t ∈ U) →
      ∀ t, ‖undisturbedTraj A B x₁ u t‖ ≤ D)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_diff : ∀ t, Differentiable ℝ (f t))
    (hL : 0 ≤ L) (hf_grad : ∀ t x, ‖x‖ ≤ D → ‖gradient (f t) x‖ ≤ L * D) (T : ℕ) :
    ∑ t ∈ Finset.range T, f t xStar -
        ∑ t ∈ Finset.range T, f t (undisturbedTraj A B x₁ (fun _ ↦ uStar) t) ≤
      2 * κ * L * D ^ 2 / γ := by
  have hxStar_norm : ‖xStar‖ ≤ D := norm_le_of_mem_steadyStateSet hA hD xStar hxStar
  have hstep : ∀ t : ℕ,
      f t xStar - f t (undisturbedTraj A B x₁ (fun _ ↦ uStar) t) ≤
        L * D * ‖undisturbedTraj A B x₁ (fun _ ↦ uStar) t - xStar‖ := fun t ↦ by
    set xt := undisturbedTraj A B x₁ (fun _ ↦ uStar) t
    have hsub := (hf_conv t).inner_gradient_sub_le (hf_diff t xStar) xt
    have h1 : f t xStar - f t xt ≤ ⟪gradient (f t) xStar, xStar - xt⟫_ℝ := by
      rw [show xStar - xt = -(xt - xStar) by abel, inner_neg_right]
      linarith
    have h2 : ⟪gradient (f t) xStar, xStar - xt⟫_ℝ ≤ ‖gradient (f t) xStar‖ * ‖xt - xStar‖ := by
      simpa [norm_sub_rev] using real_inner_le_norm (gradient (f t) xStar) (xStar - xt)
    have hgrad : ‖gradient (f t) xStar‖ ≤ L * D := hf_grad t xStar hxStar_norm
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hgrad (norm_nonneg _)))
  rw [← Finset.sum_sub_distrib]
  exact (Finset.sum_le_sum fun t _ ↦ hstep t).trans
    (sum_steadyState_geom_le hA x₁ hxStar huStar hfix hD hL T)

/-- **Equivalence of Regret Benchmarks**: in the disturbance-free setting (`w = 0`), the
constant-input regret exceeds the steady-state regret by at most the horizon-independent constant
`2 * κ * L * D ^ 2 / γ`. -/
theorem lemma1_regret_equivalence {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {U : Set (EuclideanSpace ℝ (Fin M))} {κ γ D L : ℝ}
    (hA : Matrix.IsStrongStable A κ γ) (hU_ne : U.Nonempty) (hU_closed : IsClosed U)
    (hU_bdd : Bornology.IsBounded U) (x₁ : EuclideanSpace ℝ (Fin N))
    (hD : ∀ u : ℕ → EuclideanSpace ℝ (Fin M), (∀ t, u t ∈ U) →
      ∀ t, ‖undisturbedTraj A B x₁ u t‖ ≤ D)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_diff : ∀ t, Differentiable ℝ (f t))
    (hL : 0 ≤ L) (hf_grad : ∀ t x, ‖x‖ ≤ D → ‖gradient (f t) x‖ ≤ L * D)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (T : ℕ) :
    constantInputRegret A B U x₁ 0 f x T - steadyStateRegret A B U f x T ≤
      2 * κ * L * D ^ 2 / γ := by
  have hcont : ∀ t, Continuous (f t) := fun t ↦ (hf_diff t).continuous
  obtain ⟨uStar, huStar, hmin⟩ :=
    exists_isMinOn_constantInput A B x₁ 0 hU_ne hU_closed hU_bdd hcont T
  have hRu :
      constantInputRegret A B U x₁ 0 f x T =
        ∑ t ∈ Finset.range T, f t (x t) -
          ∑ t ∈ Finset.range T, f t (undisturbedTraj A B x₁ (fun _ ↦ uStar) t) :=
    constantInputRegret_eq_sub_of_isMinOn x₁ 0 x T huStar hmin
  let xStar : EuclideanSpace ℝ (Fin N) := mulEuclidean (1 - A)⁻¹ (mulEuclidean B uStar)
  have hfix : xStar = mulEuclidean A xStar + mulEuclidean B uStar := by
    have hone_sub : mulEuclidean (1 - A) xStar = mulEuclidean B uStar := by
      calc mulEuclidean (1 - A) (mulEuclidean (1 - A)⁻¹ (mulEuclidean B uStar))
          = mulEuclidean ((1 - A) * (1 - A)⁻¹) (mulEuclidean B uStar) := by
              rw [mulEuclidean_mul, ContinuousLinearMap.comp_apply]
        _ = mulEuclidean B uStar := by rw [matrix_mul_inv_of_isUnit hA.isUnit_one_sub]; simp
    rw [mulEuclidean_sub_matrix, sub_apply, mulEuclidean_one, ContinuousLinearMap.id_apply,
      sub_eq_iff_eq_add'] at hone_sub
    exact hone_sub
  have hxStar : xStar ∈ steadyStateSet A B U :=
    (mem_steadyStateSet_iff A B U xStar).mpr ⟨uStar, huStar, hfix⟩
  have hRx :
      ∑ t ∈ Finset.range T, f t (x t) - ∑ t ∈ Finset.range T, f t xStar ≤
        steadyStateRegret A B U f x T :=
    le_steadyStateRegret hA.isUnit_one_sub hU_closed hU_bdd hcont x T hxStar
  have hle :
      ∑ t ∈ Finset.range T, f t xStar -
          ∑ t ∈ Finset.range T, f t (undisturbedTraj A B x₁ (fun _ ↦ uStar) t) ≤
        2 * κ * L * D ^ 2 / γ :=
    steadyState_sub_const_input_le hA x₁ hxStar huStar hfix hD hf_conv hf_diff hL hf_grad T
  calc constantInputRegret A B U x₁ 0 f x T - steadyStateRegret A B U f x T
      = (∑ t ∈ Finset.range T, f t (x t) -
            ∑ t ∈ Finset.range T, f t (undisturbedTraj A B x₁ (fun _ ↦ uStar) t)) -
          steadyStateRegret A B U f x T := by rw [hRu]
    _ ≤ (∑ t ∈ Finset.range T, f t (x t) -
            ∑ t ∈ Finset.range T, f t (undisturbedTraj A B x₁ (fun _ ↦ uStar) t)) -
          (∑ t ∈ Finset.range T, f t (x t) - ∑ t ∈ Finset.range T, f t xStar) :=
        sub_le_sub_left hRx _
    _ = ∑ t ∈ Finset.range T, f t xStar -
          ∑ t ∈ Finset.range T, f t (undisturbedTraj A B x₁ (fun _ ↦ uStar) t) := by ring
    _ ≤ 2 * κ * L * D ^ 2 / γ := hle

end RegretBenchmarks

end Papers.arxiv_2504_16581
