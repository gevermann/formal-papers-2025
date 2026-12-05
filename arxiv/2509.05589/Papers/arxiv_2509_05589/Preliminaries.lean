module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Watanjeet Singh, Sumit Chandok,
   "Convergence analysis for pseudo-monotone variational inequality problem involving
   projections onto a moving ball", arXiv:2509.05589v1, https://arxiv.org/abs/2509.05589v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Optimization.GameTheory.GeneralizedMonotonicity
public import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Group.Pointwise

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Preliminaries for Moving-Ball Variational Inequality Projections

This module formalizes Section 1 (the variational inequality problem and convex sublevel feasible
sets) and Section 2 (preliminary Hilbert-space identities, operator Lipschitz and generalized
monotonicity classes, metric projection characterizations, Minkowski ball-sum projections, smooth
descent bounds, moving-ball approximations, and boundary KKT characterizations of variational
inequality solutions) of Watanjeet Singh and Sumit Chandok, *"Convergence analysis for
pseudo-monotone variational inequality problem involving projections onto a moving ball"*,
`arXiv:2509.05589v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_05589.feasibleSet`, `Papers.arxiv_2509_05589.isClosed_feasibleSet`,
  `Papers.arxiv_2509_05589.convex_feasibleSet`: convex sublevel feasible set
  `{x | f x ≤ 0}` and its closedness and convexity.
- `Papers.arxiv_2509_05589.norm_add_sq_le_add_two_inner`,
  `Papers.arxiv_2509_05589.norm_add_sq_eq_add_two_inner`,
  `Papers.arxiv_2509_05589.norm_affine_combo_sq`: Euclidean norm-square and affine-combination
  identities.
- `Papers.arxiv_2509_05589.IsLipschitzContinuousWith`,
  `Papers.arxiv_2509_05589.IsLipschitzContinuousOnWith`,
  `Papers.arxiv_2509_05589.IsPseudoMonotoneOperator`,
  `Papers.arxiv_2509_05589.isPseudoMonotoneOperator_of_isMonotoneOperator`: positive-constant
  Lipschitz continuity predicates and global pseudo-monotonicity bridges.
- `Papers.arxiv_2509_05589.nearestPointProj_eq_hilbertProjection`,
  `Papers.arxiv_2509_05589.inner_sub_nearestPointProj_nonneg`,
  `Papers.arxiv_2509_05589.norm_nearestPointProj_sub_sq_le`: metric projection onto nonempty
  closed convex sets in `EuclideanSpace ℝ (Fin n)` and its variational and Pythagorean inequalities.
- `Papers.arxiv_2509_05589.nearestPointProj_add_closedBall`,
  `Papers.arxiv_2509_05589.nearestPointProj_closedBall`: closed-form metric projection onto the
  Minkowski sum `D + Metric.closedBall 0 r` and onto an arbitrary Euclidean closed ball.
- `Papers.arxiv_2509_05589.hasLipschitzGrad_of_contDiff_isLipschitzContinuousWith`,
  `Papers.arxiv_2509_05589.apply_le_add_inner_gradient_add_div_norm_sq`: quadratic upper bound
  for `C¹` functions with `L_f`-Lipschitz gradients.
- `Papers.arxiv_2509_05589.movingBall`, `Papers.arxiv_2509_05589.movingBallCenter`,
  `Papers.arxiv_2509_05589.movingBallRadSq`, `Papers.arxiv_2509_05589.movingBallRadius`,
  `Papers.arxiv_2509_05589.movingBall_eq_closedBall`,
  `Papers.arxiv_2509_05589.movingBall_subset_feasibleSet`,
  `Papers.arxiv_2509_05589.slater_movingBall`: moving-ball construction, closed-ball completion of
  squares, positivity of radius, nonemptiness/closedness/convexity, feasibility inclusion, and
  inherited Slater condition.
- `Papers.arxiv_2509_05589.mem_viSolSet_of_eq_zero_or_frontier`,
  `Papers.arxiv_2509_05589.mem_viSolSet_iff_eq_zero_or_frontier`,
  `Papers.arxiv_2509_05589.exists_counterexample_viSolSet_missing_mem`,
  `Papers.arxiv_2509_05589.exists_counterexample_viSolSet_missing_slater`: boundary KKT
  characterization of `VI(C, A)` under Slater's condition and one-dimensional counterexamples to
  the unguarded statement.

## Source correspondence

- Equation `(1.1)`: modeled directly via `GameTheory.IsVariationalInequalitySol`
  and `GameTheory.viSolSet`.
- Equation `(1.2)` & Assumption `(A1)`: `feasibleSet`, `feasibleSet_def`, `mem_feasibleSet_iff`,
  `isClosed_feasibleSet`, `convex_feasibleSet`.
- Section 2 displayed norm identities (`watarxv1.tex`, lines 84–88):
  `norm_add_sq_le_add_two_inner`, `norm_add_sq_eq_add_two_inner`, `norm_affine_combo_sq`.
- Definition 2.1: `IsLipschitzContinuousWith`, `IsLipschitzContinuousOnWith`,
  `IsMonotoneOperator` (reused from `PaperLib`), `isMonotoneOperator_iff_on_univ`,
  `IsPseudoMonotoneOperator`, `isPseudoMonotoneOperator_iff_on_univ`,
  `isPseudoMonotoneOperator_of_isMonotoneOperator`.
- Metric projection & Lemma 2.1: `nearestPointProj_eq_hilbertProjection`,
  `nearestPointProj_mem_of_closed_convex`, `nearestPointProj_eq_self_of_mem`,
  `eq_nearestPointProj_iff_inner`, `norm_nearestPointProj_sub_le`,
  `inner_sub_nearestPointProj_nonneg`, `norm_nearestPointProj_sub_sq_le`.
- Lemma 2.2: `nonempty_add_closedBall`, `isClosed_add_closedBall`,
  `convex_add_closedBall`, `nearestPointProj_add_closedBall`, `nearestPointProj_closedBall`.
- Lemma 2.3: `hasLipschitzGrad_of_contDiff_isLipschitzContinuousWith`,
  `apply_le_add_inner_gradient_add_div_norm_sq`.
- Equation `(2.1)` & Lemma 2.4: `movingBall`, `movingBallCenter`,
  `movingBallRadSq`, `movingBallRadius`, `movingBall_eq_setOf_norm_sq_le`,
  `movingBall_eq_closedBall`, `self_mem_movingBall`, `movingBallRadSq_pos`,
  `movingBallRadius_pos`, `nonempty_movingBall`, `isClosed_movingBall`, `convex_movingBall`,
  `movingBall_subset_feasibleSet`, `slater_movingBall`.
- Lemma 2.5: `eq_zero_of_mem_frontier_feasibleSet`,
  `mem_frontier_feasibleSet_iff_eq_zero`, `mem_viSolSet_of_eq_zero_or_frontier`,
  `mem_viSolSet_iff_eq_zero_or_frontier`.

## Formalization Notes

In Lemma 2.5 (`\label{2.5lem}`, `arXiv:2509.05589v1`, lines 138–144):
1. Condition `(1)` states `A(x*) = 0` without requiring feasibility `x* ∈ C`, whereas any solution
   `x* ∈ VI(C, A)` must belong to `C` by Equation `(1.1)`. Witnessed under all standing assumptions
   `(A1)`–`(A4)` by `exists_counterexample_viSolSet_missing_mem`.
2. Unlike Lemma 2.4, Lemma 2.5 omits Slater's condition `∃ xHat, f(xHat) < 0`, without which the
   forward implication fails when `{x | f(x) ≤ 0} = {0}` and `∇f(0) = 0`. Witnessed under all
   stated assumptions of Lemma 2.5 (and `(A1)`–`(A3)`) by
   `exists_counterexample_viSolSet_missing_slater`.
Both omissions are repaired sharply in `mem_viSolSet_iff_eq_zero_or_frontier` (noting that the
paper's main convergence proof in Section 3 already assumes `(A4)` and establishes feasibility
`x* ∈ C` beforehand).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2509_05589

/-! ### Feasible Sublevel Set -/

section FeasibleSet

variable {n : ℕ}

/-- The sublevel feasible set `{x ∈ ℝⁿ | f x ≤ 0}` associated with a scalar constraint function
`f : EuclideanSpace ℝ (Fin n) → ℝ`. -/
def feasibleSet (f : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | f x ≤ 0}

/-- Explicit set-builder formula for `feasibleSet`. -/
theorem feasibleSet_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    feasibleSet f = {x | f x ≤ 0} :=
  rfl

/-- Pointwise membership characterization of `feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ feasibleSet f ↔ f x ≤ 0 :=
  Iff.rfl

/-- If `f` is continuous, then its sublevel set `feasibleSet f` is closed. -/
theorem isClosed_feasibleSet {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) :
    IsClosed (feasibleSet f) :=
  isClosed_le hf continuous_const

/-- If `f` is convex on `Set.univ`, then its sublevel set `feasibleSet f` is convex. -/
theorem convex_feasibleSet {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ (feasibleSet f) := by
  simpa [feasibleSet] using hf.convex_le 0

end FeasibleSet

/-! ### Preliminary Euclidean Norm Identities -/

section NormIdentities

variable {n : ℕ}

/-- Subgradient-style upper bound `‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * ⟪y, x + y⟫_ℝ` in
`EuclideanSpace ℝ (Fin n)`. -/
theorem norm_add_sq_le_add_two_inner (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * inner ℝ y (x + y) := by
  have hsub : ‖(x + y) - y‖ ^ 2 = ‖x + y‖ ^ 2 - 2 * inner ℝ (x + y) y + ‖y‖ ^ 2 :=
    norm_sub_sq_real (x + y) y
  rw [add_sub_cancel_right, real_inner_comm] at hsub
  linarith [sq_nonneg ‖y‖]

/-- Polarized norm-square expansion `‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ⟪x, y⟫_ℝ` in
`EuclideanSpace ℝ (Fin n)`. -/
theorem norm_add_sq_eq_add_two_inner (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * inner ℝ x y := by
  linarith [norm_add_sq_real x y]

/-- Exact squared-norm identity for an affine combination `α • x + (1 - α) • y` in
`EuclideanSpace ℝ (Fin n)`. -/
theorem norm_affine_combo_sq (x y : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    ‖α • x + (1 - α) • y‖ ^ 2 =
      α * ‖x‖ ^ 2 + (1 - α) * ‖y‖ ^ 2 - α * (1 - α) * ‖x - y‖ ^ 2 := by
  have hadd := norm_add_sq_real (α • x) ((1 - α) • y)
  have hsub := norm_sub_sq_real x y
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    real_inner_smul_right] at hadd
  linear_combination hadd + α * (1 - α) * hsub

end NormIdentities

/-! ### Operator Lipschitz Continuity and Pseudo-Monotonicity -/

section OperatorClasses

variable {n : ℕ}

/-- An operator `A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` is globally `L`-Lipschitz
continuous with positive constant `L > 0` if `‖A x - A y‖ ≤ L * ‖x - y‖` for all `x, y`. -/
def IsLipschitzContinuousWith (L : ℝ)
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < L ∧ ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖

/-- Definitional equality for `IsLipschitzContinuousWith`. -/
theorem isLipschitzContinuousWith_def (L : ℝ)
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsLipschitzContinuousWith L A = (0 < L ∧ ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) :=
  rfl

/-- Logical equivalence unfolding `IsLipschitzContinuousWith`. -/
@[simp, grind =]
theorem isLipschitzContinuousWith_iff {L : ℝ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsLipschitzContinuousWith L A ↔ 0 < L ∧ ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

/-- Positivity of the Lipschitz constant `L` under `IsLipschitzContinuousWith L A`. -/
theorem IsLipschitzContinuousWith.pos {L : ℝ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsLipschitzContinuousWith L A) : 0 < L :=
  h.1

/-- Global norm-difference bound under `IsLipschitzContinuousWith L A`. -/
theorem IsLipschitzContinuousWith.norm_sub_le {L : ℝ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsLipschitzContinuousWith L A) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖A x - A y‖ ≤ L * ‖x - y‖ :=
  h.2 x y

/-- Conversion from `IsLipschitzContinuousWith L A` to Mathlib's `LipschitzWith`. -/
theorem IsLipschitzContinuousWith.lipschitzWith {L : ℝ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsLipschitzContinuousWith L A) : LipschitzWith (Real.toNNReal L) A :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm, Real.coe_toNNReal L h.pos.le] using h.norm_sub_le x y

/-- Every operator satisfying `IsLipschitzContinuousWith L A` is globally continuous. -/
theorem IsLipschitzContinuousWith.continuous {L : ℝ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsLipschitzContinuousWith L A) : Continuous A :=
  h.lipschitzWith.continuous

/-- An operator `A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` is `L`-Lipschitz
continuous on `C` with positive constant `L > 0` if `‖A x - A y‖ ≤ L * ‖x - y‖` for all
`x, y ∈ C`. -/
def IsLipschitzContinuousOnWith (L : ℝ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < L ∧ ∀ x ∈ C, ∀ y ∈ C, ‖A x - A y‖ ≤ L * ‖x - y‖

/-- Definitional equality for `IsLipschitzContinuousOnWith`. -/
theorem isLipschitzContinuousOnWith_def (L : ℝ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsLipschitzContinuousOnWith L C A =
      (0 < L ∧ ∀ x ∈ C, ∀ y ∈ C, ‖A x - A y‖ ≤ L * ‖x - y‖) :=
  rfl

/-- Logical equivalence unfolding `IsLipschitzContinuousOnWith`. -/
@[simp, grind =]
theorem isLipschitzContinuousOnWith_iff {L : ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsLipschitzContinuousOnWith L C A ↔
      0 < L ∧ ∀ x ∈ C, ∀ y ∈ C, ‖A x - A y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

/-- Positivity of the Lipschitz constant `L` under `IsLipschitzContinuousOnWith L C A`. -/
theorem IsLipschitzContinuousOnWith.pos {L : ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsLipschitzContinuousOnWith L C A) : 0 < L :=
  h.1

/-- Norm-difference bound on `C` under `IsLipschitzContinuousOnWith L C A`. -/
theorem IsLipschitzContinuousOnWith.norm_sub_le {L : ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsLipschitzContinuousOnWith L C A) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ C) (hy : y ∈ C) : ‖A x - A y‖ ≤ L * ‖x - y‖ :=
  h.2 x hx y hy

/-- Conversion from `IsLipschitzContinuousOnWith L C A` to Mathlib's `LipschitzOnWith`. -/
theorem IsLipschitzContinuousOnWith.lipschitzOnWith {L : ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsLipschitzContinuousOnWith L C A) : LipschitzOnWith (Real.toNNReal L) A C :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    simpa [dist_eq_norm, Real.coe_toNNReal L h.pos.le] using h.norm_sub_le hx hy

/-- Every operator satisfying `IsLipschitzContinuousOnWith L C A` is continuous on `C`. -/
theorem IsLipschitzContinuousOnWith.continuousOn {L : ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsLipschitzContinuousOnWith L C A) : ContinuousOn A C :=
  h.lipschitzOnWith.continuousOn

/-- Global `L`-Lipschitz continuity restricts to `L`-Lipschitz continuity on any subset `C`. -/
theorem IsLipschitzContinuousWith.isLipschitzContinuousOnWith {L : ℝ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsLipschitzContinuousWith L A) (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsLipschitzContinuousOnWith L C A :=
  ⟨h.pos, fun x _ y _ ↦ h.norm_sub_le x y⟩

/-- Equivalence between global monotonicity `IsMonotoneOperator A` and monotonicity on
`Set.univ`. -/
theorem isMonotoneOperator_iff_on_univ
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsMonotoneOperator A ↔ GameTheory.IsMonotoneOperatorOn Set.univ A := by
  simp [isMonotoneOperator_iff, GameTheory.isMonotoneOperatorOn_iff]

/-- An operator `A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` is globally
pseudo-monotone if `0 ≤ ⟪A x, y - x⟫_ℝ` implies `0 ≤ ⟪A y, y - x⟫_ℝ` for all `x, y`. -/
def IsPseudoMonotoneOperator
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x y, 0 ≤ inner ℝ (A x) (y - x) → 0 ≤ inner ℝ (A y) (y - x)

/-- Definitional equality for `IsPseudoMonotoneOperator`. -/
theorem isPseudoMonotoneOperator_def
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsPseudoMonotoneOperator A =
      (∀ x y, 0 ≤ inner ℝ (A x) (y - x) → 0 ≤ inner ℝ (A y) (y - x)) :=
  rfl

/-- Logical equivalence unfolding `IsPseudoMonotoneOperator`. -/
@[simp, grind =]
theorem isPseudoMonotoneOperator_iff
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsPseudoMonotoneOperator A ↔
      ∀ x y, 0 ≤ inner ℝ (A x) (y - x) → 0 ≤ inner ℝ (A y) (y - x) :=
  Iff.rfl

/-- Global pseudo-monotonicity coincides with `GameTheory.IsPseudoMonotoneOperatorOn Set.univ`. -/
theorem isPseudoMonotoneOperator_iff_on_univ
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsPseudoMonotoneOperator A ↔ GameTheory.IsPseudoMonotoneOperatorOn Set.univ A := by
  simp [isPseudoMonotoneOperator_iff, GameTheory.isPseudoMonotoneOperatorOn_iff]

/-- Global pseudo-monotonicity restricts to pseudo-monotonicity on every subset `C`. -/
theorem IsPseudoMonotoneOperator.on_subset
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsPseudoMonotoneOperator A) (C : Set (EuclideanSpace ℝ (Fin n))) :
    GameTheory.IsPseudoMonotoneOperatorOn C A :=
  fun x _ y _ hxy ↦ h x y hxy

/-- Every globally monotone operator on `EuclideanSpace ℝ (Fin n)` is globally pseudo-monotone. -/
theorem isPseudoMonotoneOperator_of_isMonotoneOperator
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsMonotoneOperator A) : IsPseudoMonotoneOperator A := by
  rw [isPseudoMonotoneOperator_iff_on_univ]
  exact (isMonotoneOperator_iff_on_univ.mp h).isPseudoMonotoneOperatorOn

end OperatorClasses

/-! ### Metric Projection onto Closed Convex Subsets -/

section MetricProjection

variable {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}

/-- On any nonempty closed convex subset `C` of `EuclideanSpace ℝ (Fin n)`, the metric nearest-point
projection `Metric.nearestPointProj C` agrees pointwise with `GameTheory.hilbertProjection`. -/
theorem nearestPointProj_eq_hilbertProjection
    (hne : C.Nonempty) (hClosed : IsClosed C) (hConv : Convex ℝ C)
    (x : EuclideanSpace ℝ (Fin n)) :
    Metric.nearestPointProj C x =
      GameTheory.hilbertProjection C hne hClosed.isComplete hConv x := by
  have hx : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hne hClosed hConv]
    exact mem_univ x
  refine (Metric.eq_nearestPointProj_of_mem_unpSet hx ?_).symm
  rw [Metric.mem_metricProjSet_iff_inner_le_zero hConv]
  exact ⟨GameTheory.hilbertProjection_mem C hne hClosed.isComplete hConv x,
    fun y hy ↦ GameTheory.inner_hilbertProjection_le_zero hne hClosed.isComplete hConv x hy⟩

/-- The metric projection of any point onto a nonempty closed convex set `C` belongs to `C`. -/
theorem nearestPointProj_mem_of_closed_convex
    (hne : C.Nonempty) (hClosed : IsClosed C) (hConv : Convex ℝ C)
    (x : EuclideanSpace ℝ (Fin n)) :
    Metric.nearestPointProj C x ∈ C := by
  rw [nearestPointProj_eq_hilbertProjection hne hClosed hConv x]
  exact GameTheory.hilbertProjection_mem C hne hClosed.isComplete hConv x

/-- Any point `x ∈ C` is fixed by the metric nearest-point projection
`Metric.nearestPointProj C`. -/
theorem nearestPointProj_eq_self_of_mem {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    Metric.nearestPointProj C x = x :=
  Metric.nearestPointProj_of_mem hx

/-- Variational characterization of the metric projection onto a nonempty closed convex set `C`:
`p = Metric.nearestPointProj C x` holds if and only if `p ∈ C` and `0 ≤ ⟪x - p, p - y⟫_ℝ` for all
`y ∈ C`. -/
theorem eq_nearestPointProj_iff_inner
    (hne : C.Nonempty) (hClosed : IsClosed C) (hConv : Convex ℝ C)
    {x p : EuclideanSpace ℝ (Fin n)} :
    p = Metric.nearestPointProj C x ↔ p ∈ C ∧ ∀ y ∈ C, 0 ≤ inner ℝ (x - p) (p - y) := by
  rw [nearestPointProj_eq_hilbertProjection hne hClosed hConv x,
    GameTheory.eq_hilbertProjection_iff hne hClosed.isComplete hConv]
  refine and_congr_right' (forall₂_congr fun y _ ↦ ?_)
  rw [show y - p = -(p - y) by abel, inner_neg_right, neg_nonpos]

/-- Non-expansiveness of the metric projection onto a nonempty closed convex set `C`. -/
theorem norm_nearestPointProj_sub_le
    (hne : C.Nonempty) (hClosed : IsClosed C) (hConv : Convex ℝ C)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖Metric.nearestPointProj C x - Metric.nearestPointProj C y‖ ≤ ‖x - y‖ := by
  rw [nearestPointProj_eq_hilbertProjection hne hClosed hConv x,
    nearestPointProj_eq_hilbertProjection hne hClosed hConv y]
  have hlip := GameTheory.lipschitzWith_one_hilbertProjection C hne hClosed.isComplete hConv
  simpa [dist_eq_norm] using hlip.dist_le_mul x y

/-- Obtuse-angle variational inequality for the metric projection onto a nonempty closed convex set
`C`: `0 ≤ ⟪x - P_C(x), P_C(x) - y⟫_ℝ` for every `y ∈ C`. -/
theorem inner_sub_nearestPointProj_nonneg
    (hne : C.Nonempty) (hClosed : IsClosed C) (hConv : Convex ℝ C)
    (x : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ C) :
    0 ≤ inner ℝ (x - Metric.nearestPointProj C x) (Metric.nearestPointProj C x - y) :=
  ((eq_nearestPointProj_iff_inner hne hClosed hConv).mp rfl).2 y hy

/-- Firm Pythagorean decrease of the metric projection onto a nonempty closed convex set `C`:
`‖P_C(x) - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - ‖x - P_C(x)‖ ^ 2` for every `y ∈ C`. -/
theorem norm_nearestPointProj_sub_sq_le
    (hne : C.Nonempty) (hClosed : IsClosed C) (hConv : Convex ℝ C)
    (x : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ C) :
    ‖Metric.nearestPointProj C x - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - ‖x - Metric.nearestPointProj C x‖ ^ 2 := by
  set p := Metric.nearestPointProj C x
  have hexp : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 + ‖p - y‖ ^ 2 + 2 * inner ℝ (x - p) (p - y) := by
    simpa only [sub_add_sub_cancel] using norm_add_sq_eq_add_two_inner (x - p) (p - y)
  have hinn := inner_sub_nearestPointProj_nonneg hne hClosed hConv x hy
  linarith

end MetricProjection

/-! ### Metric Projection onto Minkowski Ball Sums and Closed Balls -/

section BallSumProjection

variable {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}

/-- If `D` is nonempty and `0 < r`, then the Minkowski sum `D + Metric.closedBall 0 r` is
nonempty. -/
theorem nonempty_add_closedBall (hne : D.Nonempty) {r : ℝ} (hr : 0 < r) :
    (D + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r).Nonempty := by
  obtain ⟨d, hd⟩ := hne
  exact ⟨d + 0, add_mem_add hd (mem_closedBall_self hr.le)⟩

/-- In finite-dimensional `EuclideanSpace ℝ (Fin n)`, the Minkowski sum of a closed set `D` with a
closed ball `Metric.closedBall 0 r` is closed. -/
theorem isClosed_add_closedBall (hClosed : IsClosed D) {r : ℝ} :
    IsClosed (D + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
  hClosed.add_right_of_isCompact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r)

/-- If `D` is convex, then the Minkowski sum `D + Metric.closedBall 0 r` is convex. -/
theorem convex_add_closedBall (hConv : Convex ℝ D) {r : ℝ} :
    Convex ℝ (D + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
  hConv.add (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) r)

/-- Explicit formula for the metric projection onto `G = D + Metric.closedBall 0 r` for nonempty
closed convex `D` and radius `0 < r`. -/
theorem nearestPointProj_add_closedBall
    (hne : D.Nonempty) (hClosed : IsClosed D) (hConv : Convex ℝ D) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin n)) :
    Metric.nearestPointProj (D + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) x =
      if ‖x - Metric.nearestPointProj D x‖ ≤ r then x
      else Metric.nearestPointProj D x +
        (r / ‖x - Metric.nearestPointProj D x‖) • (x - Metric.nearestPointProj D x) := by
  set G : Set (EuclideanSpace ℝ (Fin n)) :=
    D + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r
  set pD : EuclideanSpace ℝ (Fin n) := Metric.nearestPointProj D x
  have hpD_mem : pD ∈ D := nearestPointProj_mem_of_closed_convex hne hClosed hConv x
  split_ifs with hle
  · refine nearestPointProj_eq_self_of_mem ?_
    have hmem : pD + (x - pD) ∈ G :=
      add_mem_add hpD_mem (by simpa [mem_closedBall_zero_iff] using hle)
    simpa only [add_sub_cancel] using hmem
  · have hlt : r < ‖x - pD‖ := not_le.mp hle
    have hpos : 0 < ‖x - pD‖ := hr.trans hlt
    set q : EuclideanSpace ℝ (Fin n) := pD + (r / ‖x - pD‖) • (x - pD)
    refine ((eq_nearestPointProj_iff_inner (nonempty_add_closedBall hne hr)
      (isClosed_add_closedBall hClosed) (convex_add_closedBall hConv)).mpr ⟨?_, ?_⟩).symm
    · refine add_mem_add hpD_mem ?_
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hpos.le),
        div_mul_cancel₀ r hpos.ne']
    · intro g hg
      rcases Set.mem_add.mp hg with ⟨d, hd, b, hb, rfl⟩
      have hb_norm : ‖b‖ ≤ r := mem_closedBall_zero_iff.mp hb
      have hxq : x - q = (1 - r / ‖x - pD‖) • (x - pD) := by
        dsimp only [q]
        rw [sub_smul, one_smul]
        abel
      have hqg : q - (d + b) = (pD - d) + ((r / ‖x - pD‖) • (x - pD) - b) := by
        dsimp only [q]
        abel
      have h1 : 0 ≤ inner ℝ (x - pD) (pD - d) :=
        inner_sub_nearestPointProj_nonneg hne hClosed hConv x hd
      have h2 : 0 ≤ inner ℝ (x - pD) ((r / ‖x - pD‖) • (x - pD) - b) := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          div_mul_cancel₀ r hpos.ne']
        have hcs : inner ℝ (x - pD) b ≤ ‖x - pD‖ * r :=
          (real_inner_le_norm (x - pD) b).trans
            (mul_le_mul_of_nonneg_left hb_norm (norm_nonneg (x - pD)))
        linarith
      rw [hxq, hqg, real_inner_smul_left, inner_add_right]
      exact mul_nonneg (sub_nonneg.mpr ((div_le_one hpos).mpr hlt.le)) (add_nonneg h1 h2)

/-- Explicit closed-form formula for the metric projection onto a Euclidean closed ball
`Metric.closedBall c r` of positive radius `0 < r`, obtained as the singleton specialization
`D = {c}` of the Minkowski ball-sum projection. -/
theorem nearestPointProj_closedBall {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin n)) :
    Metric.nearestPointProj (Metric.closedBall c r) x =
      by classical exact if x ∈ Metric.closedBall c r then x else c + (r / ‖x - c‖) • (x - c) := by
  have hsum : ({c} : Set (EuclideanSpace ℝ (Fin n))) +
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r = Metric.closedBall c r := by
    ext y
    rw [Set.mem_add, mem_closedBall_iff_norm]
    refine ⟨?_, fun hy ↦ ⟨c, mem_singleton c, y - c, mem_closedBall_zero_iff.mpr hy,
      add_sub_cancel c y⟩⟩
    rintro ⟨d, hd, b, hb, rfl⟩
    rw [mem_singleton_iff.mp hd, add_sub_cancel_left]
    exact mem_closedBall_zero_iff.mp hb
  have hp_sing : Metric.nearestPointProj ({c} : Set (EuclideanSpace ℝ (Fin n))) x = c :=
    mem_singleton_iff.mp <| nearestPointProj_mem_of_closed_convex
      (singleton_nonempty c) isClosed_singleton (convex_singleton c) x
  have hproj := nearestPointProj_add_closedBall
    (singleton_nonempty c) isClosed_singleton (convex_singleton c) hr x
  rw [hsum, hp_sing] at hproj
  rw [hproj]
  by_cases hx : x ∈ Metric.closedBall c r
  · have hnorm : ‖x - c‖ ≤ r := mem_closedBall_iff_norm.mp hx
    simp [hx, hnorm]
  · have hnorm : ¬(‖x - c‖ ≤ r) := fun h ↦ hx (mem_closedBall_iff_norm.mpr h)
    simp [hx, hnorm]

end BallSumProjection

/-! ### Smooth Functions with Lipschitz Gradients -/

section SmoothDescent

variable {n : ℕ}

/-- Private helper: any `C¹` function `f` on `EuclideanSpace ℝ (Fin n)` has Fréchet derivative
`innerSL ℝ (gradient f x)` at every `x`. -/
private theorem hasFDerivAt_gradient_of_contDiff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
  ((hf.differentiable one_ne_zero).differentiableAt.hasGradientAt).hasFDerivAt

/-- Bridge from `ContDiff ℝ 1 f` and `IsLipschitzContinuousWith Lf (gradient f)` to coordinate-free
`L_f`-smoothness `TauCeti.HasLipschitzGrad Lf f (gradient f)`. -/
theorem hasLipschitzGrad_of_contDiff_isLipschitzContinuousWith
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {Lf : ℝ} (hf : ContDiff ℝ 1 f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f)) :
    TauCeti.HasLipschitzGrad Lf f (gradient f) :=
  ⟨hLf.pos.le, hasFDerivAt_gradient_of_contDiff hf, hLf.norm_sub_le⟩

/-- Quadratic descent upper bound for a continuously differentiable function `f` whose gradient
`gradient f` is `L_f`-Lipschitz continuous. -/
theorem apply_le_add_inner_gradient_add_div_norm_sq
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {Lf : ℝ} (hf : ContDiff ℝ 1 f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f)) (x y : EuclideanSpace ℝ (Fin n)) :
    f y ≤ f x + inner ℝ (gradient f x) (y - x) + (Lf / 2) * ‖y - x‖ ^ 2 :=
  (hasLipschitzGrad_of_contDiff_isLipschitzContinuousWith hf hLf).apply_le_add_inner_add_div_norm_sq
    x y

end SmoothDescent

/-! ### Moving Ball Approximation and Its Geometry -/

section MovingBall

variable {n : ℕ}

/-- The moving ball `B(x) = {y | f x + ⟪∇f(x), y - x⟫_ℝ + (L_f / 2) * ‖y - x‖ ^ 2 ≤ 0}` anchored at
`x` for a function `f` and gradient Lipschitz constant `L_f`. -/
def movingBall (f : EuclideanSpace ℝ (Fin n) → ℝ) (Lf : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | f x + inner ℝ (gradient f x) (y - x) + (Lf / 2) * ‖y - x‖ ^ 2 ≤ 0}

/-- Explicit set-builder formula for `movingBall`. -/
theorem movingBall_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (Lf : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    movingBall f Lf x =
      {y | f x + inner ℝ (gradient f x) (y - x) + (Lf / 2) * ‖y - x‖ ^ 2 ≤ 0} :=
  rfl

/-- Pointwise membership characterization of `movingBall`. -/
@[simp, grind =]
theorem mem_movingBall_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {Lf : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} :
    y ∈ movingBall f Lf x ↔
      f x + inner ℝ (gradient f x) (y - x) + (Lf / 2) * ‖y - x‖ ^ 2 ≤ 0 :=
  Iff.rfl

/-- Center `x - (1 / L_f) • gradient f x` of the moving ball `movingBall f Lf x`. -/
noncomputable def movingBallCenter (f : EuclideanSpace ℝ (Fin n) → ℝ) (Lf : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - (1 / Lf) • gradient f x

/-- Function-level definitional formula for `movingBallCenter`. -/
theorem movingBallCenter_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (Lf : ℝ) :
    movingBallCenter f Lf = fun x ↦ x - (1 / Lf) • gradient f x :=
  rfl

/-- Pointwise evaluation formula for `movingBallCenter`. -/
@[simp, grind =]
theorem movingBallCenter_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (Lf : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    movingBallCenter f Lf x = x - (1 / Lf) • gradient f x :=
  rfl

/-- Squared radius `(1 / L_f ^ 2) * ‖gradient f x‖ ^ 2 - (2 / L_f) * f x` of the moving ball at
`x`. -/
noncomputable def movingBallRadSq (f : EuclideanSpace ℝ (Fin n) → ℝ) (Lf : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / Lf ^ 2) * ‖gradient f x‖ ^ 2 - (2 / Lf) * f x

/-- Definitional formula for `movingBallRadSq`. -/
theorem movingBallRadSq_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (Lf : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    movingBallRadSq f Lf x = (1 / Lf ^ 2) * ‖gradient f x‖ ^ 2 - (2 / Lf) * f x :=
  rfl

/-- Euclidean radius `√((1 / L_f ^ 2) * ‖gradient f x‖ ^ 2 - (2 / L_f) * f x)` of the moving ball
at `x`. -/
noncomputable def movingBallRadius (f : EuclideanSpace ℝ (Fin n) → ℝ) (Lf : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (movingBallRadSq f Lf x)

/-- Definitional formula for `movingBallRadius`. -/
theorem movingBallRadius_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (Lf : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    movingBallRadius f Lf x = Real.sqrt (movingBallRadSq f Lf x) :=
  rfl

/-- Completion-of-squares representation of `movingBall f Lf x` when `0 < Lf`. -/
theorem movingBall_eq_setOf_norm_sq_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {Lf : ℝ}
    (hLf : 0 < Lf) (x : EuclideanSpace ℝ (Fin n)) :
    movingBall f Lf x =
      {y | ‖y - (x - (1 / Lf) • gradient f x)‖ ^ 2 ≤
        (1 / Lf ^ 2) * ‖gradient f x‖ ^ 2 - (2 / Lf) * f x} := by
  ext y
  rw [mem_movingBall_iff, Set.mem_ofPred_eq]
  have hshift : y - (x - (1 / Lf) • gradient f x) = (y - x) + (1 / Lf) • gradient f x := by abel
  have hexp := norm_add_sq_eq_add_two_inner (y - x) ((1 / Lf) • gradient f x)
  rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hLf.le), mul_pow, one_div_pow,
    real_inner_smul_right, real_inner_comm (gradient f x) (y - x)] at hexp
  rw [hshift, hexp]
  have hne : Lf ≠ 0 := hLf.ne'
  have hkey :
      f x + inner ℝ (gradient f x) (y - x) + (Lf / 2) * ‖y - x‖ ^ 2 =
        (Lf / 2) * ((‖y - x‖ ^ 2 + (1 / Lf ^ 2) * ‖gradient f x‖ ^ 2 +
          2 * ((1 / Lf) * inner ℝ (gradient f x) (y - x))) -
            ((1 / Lf ^ 2) * ‖gradient f x‖ ^ 2 - (2 / Lf) * f x)) := by
    field_simp [hne]
    ring
  have hpos : 0 < Lf / 2 := half_pos hLf
  constructor
  · intro hle
    rw [hkey] at hle
    have hnp :
        (‖y - x‖ ^ 2 + (1 / Lf ^ 2) * ‖gradient f x‖ ^ 2 +
          2 * ((1 / Lf) * inner ℝ (gradient f x) (y - x))) -
            ((1 / Lf ^ 2) * ‖gradient f x‖ ^ 2 - (2 / Lf) * f x) ≤ 0 :=
      nonpos_of_mul_nonpos_right hle hpos
    linarith
  · intro hle
    rw [hkey]
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)

/-- Whenever `0 < Lf` and `0 ≤ movingBallRadSq f Lf x`, `movingBall f Lf x` coincides with the
Euclidean closed ball `Metric.closedBall (movingBallCenter f Lf x) (movingBallRadius f Lf x)`. -/
theorem movingBall_eq_closedBall {f : EuclideanSpace ℝ (Fin n) → ℝ} {Lf : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hLf : 0 < Lf) (hrad : 0 ≤ movingBallRadSq f Lf x) :
    movingBall f Lf x = Metric.closedBall (movingBallCenter f Lf x) (movingBallRadius f Lf x) := by
  rw [movingBall_eq_setOf_norm_sq_le hLf x]
  ext y
  rw [Set.mem_ofPred_eq, mem_closedBall_iff_norm, movingBallCenter_apply, movingBallRadius_def,
    ← movingBallRadSq_def]
  conv_lhs => rw [← Real.sq_sqrt hrad]
  exact sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)

/-- Every feasible point `x ∈ feasibleSet f` belongs to its own moving ball `movingBall f Lf x`. -/
theorem self_mem_movingBall {f : EuclideanSpace ℝ (Fin n) → ℝ} {Lf : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ feasibleSet f) :
    x ∈ movingBall f Lf x := by
  simpa [mem_movingBall_iff] using hx

/-- Under smoothness, convexity, and Slater's condition, the squared radius
`movingBallRadSq f Lf x` is strictly positive at every feasible point `x ∈ feasibleSet f`. -/
theorem movingBallRadSq_pos {f : EuclideanSpace ℝ (Fin n) → ℝ} {Lf : ℝ}
    (hf_diff : ContDiff ℝ 1 f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f)) (hSlater : ∃ xHat, f xHat < 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ feasibleSet f) :
    0 < movingBallRadSq f Lf x := by
  have hLf_pos : 0 < Lf := hLf.pos
  rw [movingBallRadSq_def]
  rcases lt_or_eq_of_le (mem_feasibleSet_iff.mp hx) with hfx_neg | hfx_zero
  · have h1 : 0 ≤ (1 / Lf ^ 2) * ‖gradient f x‖ ^ 2 := by positivity
    have h2 : 0 < -(2 / Lf) * f x :=
      mul_pos_of_neg_of_neg (by linarith [div_pos zero_lt_two hLf_pos]) hfx_neg
    linarith
  · obtain ⟨xHat, hxHat⟩ := hSlater
    have hsupp := hf_conv.add_inner_le_of_hasFDerivAt
      (hasFDerivAt_gradient_of_contDiff hf_diff x) xHat
    have hg_ne : gradient f x ≠ 0 := by
      intro hg0
      rw [hfx_zero, hg0, inner_zero_left, add_zero] at hsupp
      linarith
    rw [hfx_zero, mul_zero, sub_zero]
    exact mul_pos (one_div_pos.mpr (sq_pos_of_pos hLf_pos))
      (sq_pos_of_pos (norm_pos_iff.mpr hg_ne))

/-- Under smoothness, convexity, and Slater's condition, the moving-ball radius
`movingBallRadius f Lf x` is strictly positive at every feasible point `x ∈ feasibleSet f`. -/
theorem movingBallRadius_pos {f : EuclideanSpace ℝ (Fin n) → ℝ} {Lf : ℝ}
    (hf_diff : ContDiff ℝ 1 f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f)) (hSlater : ∃ xHat, f xHat < 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ feasibleSet f) :
    0 < movingBallRadius f Lf x :=
  Real.sqrt_pos.mpr (movingBallRadSq_pos hf_diff hf_conv hLf hSlater hx)

/-- For every feasible point `x ∈ feasibleSet f`, the moving ball `movingBall f Lf x` is
nonempty. -/
theorem nonempty_movingBall {f : EuclideanSpace ℝ (Fin n) → ℝ} {Lf : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ feasibleSet f) :
    (movingBall f Lf x).Nonempty :=
  ⟨x, self_mem_movingBall hx⟩

/-- For any `f`, `Lf`, and `x`, the moving ball `movingBall f Lf x` is closed. -/
theorem isClosed_movingBall (f : EuclideanSpace ℝ (Fin n) → ℝ) (Lf : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (movingBall f Lf x) :=
  isClosed_le (by fun_prop) continuous_const

/-- Whenever `0 ≤ Lf`, the moving ball `movingBall f Lf x` is convex. -/
theorem convex_movingBall {f : EuclideanSpace ℝ (Fin n) → ℝ} {Lf : ℝ} (hLf : 0 ≤ Lf)
    (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (movingBall f Lf x) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_movingBall_iff] at hy₁ hy₂ ⊢
  have hb_eq : b = 1 - a := by linarith
  have hcomb : (a • y₁ + b • y₂) - x = a • (y₁ - x) + (1 - a) • (y₂ - x) := by
    simp only [hb_eq, smul_sub, sub_smul, one_smul]
    abel
  have hnorm := norm_affine_combo_sq (y₁ - x) (y₂ - x) a
  have hnonneg : 0 ≤ (Lf / 2) * (a * (1 - a) * ‖(y₁ - x) - (y₂ - x)‖ ^ 2) :=
    mul_nonneg (div_nonneg hLf zero_le_two)
      (mul_nonneg (mul_nonneg ha (by linarith)) (sq_nonneg _))
  rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right, hnorm]
  have hlin :
      f x + (a * inner ℝ (gradient f x) (y₁ - x) + (1 - a) * inner ℝ (gradient f x) (y₂ - x)) +
        (Lf / 2) * (a * ‖y₁ - x‖ ^ 2 + (1 - a) * ‖y₂ - x‖ ^ 2 -
          a * (1 - a) * ‖(y₁ - x) - (y₂ - x)‖ ^ 2) =
      a * (f x + inner ℝ (gradient f x) (y₁ - x) + (Lf / 2) * ‖y₁ - x‖ ^ 2) +
        (1 - a) * (f x + inner ℝ (gradient f x) (y₂ - x) + (Lf / 2) * ‖y₂ - x‖ ^ 2) -
        (Lf / 2) * (a * (1 - a) * ‖(y₁ - x) - (y₂ - x)‖ ^ 2) := by
    ring
  rw [hlin]
  have ha_le : a * (f x + inner ℝ (gradient f x) (y₁ - x) + (Lf / 2) * ‖y₁ - x‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha hy₁
  have hb_le :
      (1 - a) * (f x + inner ℝ (gradient f x) (y₂ - x) + (Lf / 2) * ‖y₂ - x‖ ^ 2) ≤ 0 := by
    rw [← hb_eq]
    exact mul_nonpos_of_nonneg_of_nonpos hb hy₂
  linarith

/-- For a continuously differentiable function `f` with `L_f`-Lipschitz gradient, every moving ball
`movingBall f Lf x` is contained in `feasibleSet f`. -/
theorem movingBall_subset_feasibleSet {f : EuclideanSpace ℝ (Fin n) → ℝ} {Lf : ℝ}
    (hf_diff : ContDiff ℝ 1 f) (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (x : EuclideanSpace ℝ (Fin n)) :
    movingBall f Lf x ⊆ feasibleSet f :=
  fun y hy ↦ (apply_le_add_inner_gradient_add_div_norm_sq hf_diff hLf x y).trans hy

/-- Under smoothness, convexity, and Slater's condition on `feasibleSet f`, the quadratic model
defining `movingBall f Lf x` satisfies Slater's strict inequality at every `x ∈ feasibleSet f`. -/
theorem slater_movingBall {f : EuclideanSpace ℝ (Fin n) → ℝ} {Lf : ℝ}
    (hf_diff : ContDiff ℝ 1 f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f)) (hSlater : ∃ xHat, f xHat < 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ feasibleSet f) :
    ∃ y, f x + inner ℝ (gradient f x) (y - x) + (Lf / 2) * ‖y - x‖ ^ 2 < 0 := by
  refine ⟨movingBallCenter f Lf x, ?_⟩
  have hLf_pos : 0 < Lf := hLf.pos
  have hne : Lf ≠ 0 := hLf_pos.ne'
  have hrad := movingBallRadSq_pos hf_diff hf_conv hLf hSlater hx
  rw [movingBallRadSq_def] at hrad
  have hsub : movingBallCenter f Lf x - x = -((1 / Lf) • gradient f x) := by
    rw [movingBallCenter_apply]
    abel
  rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hLf_pos.le), mul_pow, one_div_pow,
    ← sub_eq_add_neg]
  have hident :
      f x - 1 / Lf * ‖gradient f x‖ ^ 2 + Lf / 2 * (1 / Lf ^ 2 * ‖gradient f x‖ ^ 2) =
        -(Lf / 2) * ((1 / Lf ^ 2) * ‖gradient f x‖ ^ 2 - (2 / Lf) * f x) := by
    field_simp [hne]
    ring
  rw [hident]
  exact mul_neg_of_neg_of_pos (by linarith [half_pos hLf_pos]) hrad

end MovingBall

/-! ### Boundary KKT Characterization of Variational Inequality Solutions and Counterexamples -/

section BoundaryCharacterization

variable {n : ℕ}

/-- Every point on the topological boundary `frontier (feasibleSet f)` of a continuous constraint
function satisfies `f x = 0`. -/
theorem eq_zero_of_mem_frontier_feasibleSet {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (feasibleSet f)) :
    f x = 0 := by
  have hx_le : f x ≤ 0 := by
    have hcl : closure (feasibleSet f) = feasibleSet f := (isClosed_feasibleSet hf).closure_eq
    exact mem_feasibleSet_iff.mp (hcl ▸ hx.1)
  rcases lt_or_eq_of_le hx_le with hlt | heq
  · exfalso
    refine hx.2 (mem_interior.mpr ⟨{y | f y < 0}, fun _ hy ↦ mem_feasibleSet_iff.mpr (le_of_lt hy),
      isOpen_lt hf continuous_const, hlt⟩)
  · exact heq

/-- Under smoothness, convexity, and Slater's condition, the topological boundary
`frontier (feasibleSet f)` coincides with the zero level set `{x | f x = 0}`. -/
theorem mem_frontier_feasibleSet_iff_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_diff : ContDiff ℝ 1 f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hSlater : ∃ xHat, f xHat < 0) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ frontier (feasibleSet f) ↔ f x = 0 := by
  refine ⟨eq_zero_of_mem_frontier_feasibleSet hf_diff.continuous, fun hfx ↦ ?_⟩
  refine ⟨subset_closure (mem_feasibleSet_iff.mpr hfx.le), fun hx_int ↦ ?_⟩
  obtain ⟨xHat, hxHat⟩ := hSlater
  have hcont : Continuous (fun t : ℝ ↦ x + t • (x - xHat)) := by fun_prop
  have hnhds : {t : ℝ | x + t • (x - xHat) ∈ interior (feasibleSet f)} ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (by simpa using hx_int))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  set t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have hy_feas : x + t • (x - xHat) ∈ feasibleSet f := by
    refine interior_subset (hδ_sub ?_)
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact half_lt_self hδ_pos
  have hy_le : f (x + t • (x - xHat)) ≤ 0 := mem_feasibleSet_iff.mp hy_feas
  set a : ℝ := 1 / (1 + t)
  set b : ℝ := t / (1 + t)
  have h1t : 0 < 1 + t := by linarith
  have ha : 0 ≤ a := div_nonneg zero_le_one h1t.le
  have hb_pos : 0 < b := div_pos ht_pos h1t
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← add_div, div_self h1t.ne']
  have hcomb : a • (x + t • (x - xHat)) + b • xHat = x := by
    have h1 : a + a * t = 1 := by
      dsimp only [a]
      field_simp [h1t.ne']
    have h2 : b - a * t = 0 := by
      dsimp only [a, b]
      field_simp [h1t.ne']
      ring
    calc a • (x + t • (x - xHat)) + b • xHat
        = (a + a * t) • x + (b - a * t) • xHat := by
            rw [smul_add, smul_smul, smul_sub, add_smul, sub_smul]
            abel
      _ = x := by rw [h1, h2, one_smul, zero_smul, add_zero]
  have hconv_ineq :=
    hf_conv.2 (mem_univ (x + t • (x - xHat))) (mem_univ xHat) ha hb_pos.le hab
  rw [hcomb, smul_eq_mul, smul_eq_mul, hfx] at hconv_ineq
  have ha_le : a * f (x + t • (x - xHat)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hy_le
  have hb_lt : b * f xHat < 0 := mul_neg_of_pos_of_neg hb_pos hxHat
  linarith

/-- Unconditional sufficiency in the boundary KKT characterization of `VI(feasibleSet f, A)`: if
either `xStar ∈ feasibleSet f ∧ A xStar = 0` or `xStar ∈ frontier (feasibleSet f)` with
`A xStar = -η • gradient f xStar` for some `η > 0`, then `xStar` solves `VI(feasibleSet f, A)`. -/
theorem mem_viSolSet_of_eq_zero_or_frontier {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_diff : ContDiff ℝ 1 f) (hf_conv : ConvexOn ℝ Set.univ f)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (h : (xStar ∈ feasibleSet f ∧ A xStar = 0) ∨
      (xStar ∈ frontier (feasibleSet f) ∧ ∃ η > (0 : ℝ), A xStar = -η • gradient f xStar)) :
    xStar ∈ GameTheory.viSolSet (feasibleSet f) A := by
  rw [GameTheory.mem_viSolSet_iff, GameTheory.isVariationalInequalitySol_iff]
  rcases h with ⟨hx_feas, hA0⟩ | ⟨hx_fr, η, hη, hA⟩
  · exact ⟨hx_feas, fun y _ ↦ by simp [hA0]⟩
  · have hfx0 : f xStar = 0 := eq_zero_of_mem_frontier_feasibleSet hf_diff.continuous hx_fr
    refine ⟨mem_feasibleSet_iff.mpr hfx0.le, fun y hy ↦ ?_⟩
    have hsupp := hf_conv.add_inner_le_of_hasFDerivAt
      (hasFDerivAt_gradient_of_contDiff hf_diff xStar) y
    have hinn_le : inner ℝ (gradient f xStar) (y - xStar) ≤ 0 := by
      linarith [mem_feasibleSet_iff.mp hy]
    rw [hA, neg_smul, inner_neg_left, real_inner_smul_left]
    have hmul : η * inner ℝ (gradient f xStar) (y - xStar) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hη.le hinn_le
    linarith

/-- Sharp boundary KKT characterization of `VI(feasibleSet f, A)` under Slater's condition: a
point `xStar` solves `VI(feasibleSet f, A)` if and only if either `xStar ∈ feasibleSet f` and
`A xStar = 0`, or `xStar ∈ frontier (feasibleSet f)` and `A xStar = -η • gradient f xStar` for some
`η > 0`. -/
theorem mem_viSolSet_iff_eq_zero_or_frontier {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_diff : ContDiff ℝ 1 f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hSlater : ∃ xHat, f xHat < 0) {xStar : EuclideanSpace ℝ (Fin n)} :
    xStar ∈ GameTheory.viSolSet (feasibleSet f) A ↔
      (xStar ∈ feasibleSet f ∧ A xStar = 0) ∨
        (xStar ∈ frontier (feasibleSet f) ∧ ∃ η > (0 : ℝ), A xStar = -η • gradient f xStar) := by
  refine ⟨fun hx_vi ↦ ?_, mem_viSolSet_of_eq_zero_or_frontier hf_diff hf_conv⟩
  obtain ⟨hx_feas, hvi⟩ := GameTheory.isVariationalInequalitySol_iff.mp
    (GameTheory.mem_viSolSet_iff.mp hx_vi)
  by_cases hA0 : A xStar = 0
  · exact Or.inl ⟨hx_feas, hA0⟩
  rcases lt_or_eq_of_le (mem_feasibleSet_iff.mp hx_feas) with hfx_neg | hfx0
  · exfalso
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | f y < 0} :=
      isOpen_lt hf_diff.continuous continuous_const
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen xStar hfx_neg
    have hAnorm_pos : 0 < ‖A xStar‖ := norm_pos_iff.mpr hA0
    set t : ℝ := ε / (2 * ‖A xStar‖)
    have ht_pos : 0 < t := div_pos hε_pos (mul_pos zero_lt_two hAnorm_pos)
    have hy_mem : xStar - t • A xStar ∈ feasibleSet f := by
      refine mem_feasibleSet_iff.mpr (le_of_lt ?_)
      change xStar - t • A xStar ∈ {y : EuclideanSpace ℝ (Fin n) | f y < 0}
      refine hball ?_
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have hhalf : t * ‖A xStar‖ = ε / 2 := by
        dsimp only [t]
        field_simp [hAnorm_pos.ne']
      rw [hhalf]
      exact half_lt_self hε_pos
    have hnonneg := hvi (xStar - t • A xStar) hy_mem
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at hnonneg
    have hpos_prod : 0 < t * ‖A xStar‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hAnorm_pos)
    linarith
  · right
    refine ⟨(mem_frontier_feasibleSet_iff_eq_zero hf_diff hf_conv hSlater).mpr hfx0, ?_⟩
    set g : EuclideanSpace ℝ (Fin n) := gradient f xStar
    have hfd : HasFDerivAt f (innerSL ℝ g) xStar := hasFDerivAt_gradient_of_contDiff hf_diff xStar
    obtain ⟨xHat, hxHat⟩ := hSlater
    have hsupp := hf_conv.add_inner_le_of_hasFDerivAt hfd xHat
    have hg_ne : g ≠ 0 := by
      intro hg0
      have hsupp' : f xStar + inner ℝ g (xHat - xStar) ≤ f xHat := hsupp
      rw [hfx0, hg0, inner_zero_left, add_zero] at hsupp'
      linarith
    have hgnorm_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
    have hcone : ∀ d : EuclideanSpace ℝ (Fin n), inner ℝ g d < 0 → 0 ≤ inner ℝ (A xStar) d := by
      intro d hd_neg
      let φ : ℝ → ℝ := fun t ↦ f (xStar + t • d)
      have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • d) d 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ t • d) d 0 := by
          have hfn : (⇑(ContinuousLinearMap.toSpanSingleton ℝ d)) = fun t : ℝ ↦ t • d :=
            funext fun t ↦ ContinuousLinearMap.toSpanSingleton_apply ℝ d t
          rw [← hfn]
          simpa using
            ((ContinuousLinearMap.toSpanSingleton ℝ d).hasFDerivAt (x := (0 : ℝ))).hasDerivAt
        simpa using hlin.const_add xStar
      have hφ_deriv : HasDerivAt φ (inner ℝ g d) 0 := by
        have hf0 : HasFDerivAt f (innerSL ℝ g) (xStar + (0 : ℝ) • d) := by
          simpa only [zero_smul, add_zero] using hfd
        simpa [φ, Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hpath
      have hev := (hφ_deriv.tendsto_slope_zero_right.eventually (gt_mem_nhds hd_neg)).and
        self_mem_nhdsWithin
      obtain ⟨t, hslope, ht_pos⟩ := hev.exists
      change t⁻¹ • (φ (0 + t) - φ 0) < 0 at hslope
      change 0 < t at ht_pos
      have hφ0 : φ 0 = 0 := by simp [φ, hfx0]
      rw [zero_add, hφ0, sub_zero, smul_eq_mul] at hslope
      have hφt_neg : f (xStar + t • d) < 0 := by
        have hmul := mul_lt_mul_of_pos_left hslope ht_pos
        rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul, mul_zero] at hmul
        exact hmul
      have hvi_d := hvi (xStar + t • d) (mem_feasibleSet_iff.mpr hφt_neg.le)
      rw [add_sub_cancel_left, real_inner_smul_right] at hvi_d
      exact nonneg_of_mul_nonneg_right hvi_d ht_pos
    set η : ℝ := -inner ℝ (A xStar) g / ‖g‖ ^ 2
    set w : EuclideanSpace ℝ (Fin n) := A xStar + η • g
    have hgw : inner ℝ g w = 0 := by
      dsimp only [w, η]
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm (A xStar) g]
      field_simp [hgnorm_pos.ne']
      ring
    have hw0 : w = 0 := by
      by_contra hw_ne
      have hwnorm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
      set t : ℝ := (η * ‖g‖ ^ 2 + 1) / ‖w‖ ^ 2
      have hd_neg : inner ℝ g (-g - t • w) < 0 := by
        rw [inner_sub_right, inner_neg_right, real_inner_smul_right, hgw, mul_zero, sub_zero,
          real_inner_self_eq_norm_sq]
        linarith
      have hAw := hcone (-g - t • w) hd_neg
      have hA_decomp : A xStar = w - η • g := by
        dsimp only [w]
        abel
      have hcalc : inner ℝ (A xStar) (-g - t • w) = -1 := by
        rw [hA_decomp, inner_sub_left, inner_sub_right, inner_sub_right, inner_neg_right,
          inner_neg_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_left, real_inner_comm g w, hgw, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq]
        dsimp only [t]
        field_simp [hwnorm_pos.ne']
        ring
      linarith
    have hA_eq : A xStar = -η • g := by
      have hsub : A xStar = w - η • g := by dsimp only [w]; abel
      rw [hsub, hw0, zero_sub, neg_smul]
    have hη_nonneg : 0 ≤ η := by
      have hd_neg : inner ℝ g (-g) < 0 := by
        rw [inner_neg_right, real_inner_self_eq_norm_sq]
        linarith
      have hAg := hcone (-g) hd_neg
      rw [hA_eq, neg_smul, inner_neg_left, inner_neg_right, real_inner_smul_left, neg_neg,
        real_inner_self_eq_norm_sq] at hAg
      exact nonneg_of_mul_nonneg_left hAg hgnorm_pos
    have hη_ne : η ≠ 0 := by
      intro hη0
      apply hA0
      rw [hA_eq, hη0, neg_zero, zero_smul]
    exact ⟨η, lt_of_le_of_ne hη_nonneg hη_ne.symm, hA_eq⟩

/-- Private helper: any translation `x ↦ x + c` on `EuclideanSpace ℝ (Fin n)` is pseudo-monotone
and `1`-Lipschitz continuous on every subset `C`. -/
private theorem isPseudoMonotoneOn_and_lipschitzOn_add_const (c : EuclideanSpace ℝ (Fin n))
    (C : Set (EuclideanSpace ℝ (Fin n))) :
    GameTheory.IsPseudoMonotoneOperatorOn C (fun x ↦ x + c) ∧
      IsLipschitzContinuousOnWith 1 C (fun x ↦ x + c) := by
  refine ⟨(GameTheory.isMonotoneOperatorOn_iff.mpr fun x _ y _ ↦ ?_).isPseudoMonotoneOperatorOn,
    zero_lt_one, fun x _ y _ ↦ ?_⟩
  · rw [show (x + c) - (y + c) = x - y by abel, real_inner_self_eq_norm_sq]
    exact sq_nonneg ‖x - y‖
  · rw [show (x + c) - (y + c) = x - y by abel, one_mul]

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` satisfying smoothness, convexity, gradient
Lipschitzness, pseudo-monotonicity, Lipschitz continuity on `feasibleSet f`, nonemptiness of
`viSolSet (feasibleSet f) A`, and Slater's condition together with `A xStar = 0`, while
`xStar ∉ GameTheory.viSolSet (feasibleSet f) A` because `xStar ∉ feasibleSet f`. -/
theorem exists_counterexample_viSolSet_missing_mem :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (Lf : ℝ)
      (A : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (L : ℝ)
      (xStar : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ 1 f ∧
      ConvexOn ℝ Set.univ f ∧
      IsLipschitzContinuousWith Lf (gradient f) ∧
      GameTheory.IsPseudoMonotoneOperatorOn (feasibleSet f) A ∧
      IsLipschitzContinuousOnWith L (feasibleSet f) A ∧
      (GameTheory.viSolSet (feasibleSet f) A).Nonempty ∧
      (∃ xHat, f xHat < 0) ∧
      A xStar = 0 ∧
      xStar ∉ GameTheory.viSolSet (feasibleSet f) A := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ inner ℝ e₀ x
  let A : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ x + (-e₀)
  have hf_grad : gradient f = fun _ ↦ e₀ :=
    gradient_eq fun x ↦ hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ e₀).hasFDerivAt
  have he₀_norm : ‖e₀‖ ^ 2 = 1 := by simp [e₀]
  obtain ⟨hA_pm, hA_lip⟩ := isPseudoMonotoneOn_and_lipschitzOn_add_const (-e₀) (feasibleSet f)
  refine ⟨f, 1, A, 1, e₀, (innerSL ℝ e₀).contDiff, ?_, ?_, hA_pm, hA_lip, ?_, ?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp [f, inner_add_right, real_inner_smul_right]
  · rw [hf_grad]
    exact ⟨zero_lt_one, fun _ _ ↦ by simp⟩
  · refine ⟨0, GameTheory.mem_viSolSet_iff.mpr ⟨by simp [feasibleSet, f], fun y hy ↦ ?_⟩⟩
    have hy_le : inner ℝ e₀ y ≤ 0 := mem_feasibleSet_iff.mp hy
    dsimp only [A]
    rw [zero_add, sub_zero, inner_neg_left]
    linarith
  · refine ⟨-e₀, ?_⟩
    dsimp only [f]
    rw [inner_neg_right, real_inner_self_eq_norm_sq, he₀_norm]
    norm_num
  · simp [A]
  · intro hmem
    have hfeas : f e₀ ≤ 0 := mem_feasibleSet_iff.mp (GameTheory.viSolSet_subset hmem)
    dsimp only [f] at hfeas
    rw [real_inner_self_eq_norm_sq, he₀_norm] at hfeas
    linarith

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` satisfying smoothness, convexity, gradient
Lipschitzness, pseudo-monotonicity, Lipschitz continuity on `feasibleSet f`, and nonemptiness of
`viSolSet (feasibleSet f) A` (without Slater's condition), where
`xStar ∈ viSolSet (feasibleSet f) A` yet neither `A xStar = 0` nor
`A xStar = -η • gradient f xStar` holds for any `η > 0`. -/
theorem exists_counterexample_viSolSet_missing_slater :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (Lf : ℝ)
      (A : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (L : ℝ)
      (xStar : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ 1 f ∧
      ConvexOn ℝ Set.univ f ∧
      IsLipschitzContinuousWith Lf (gradient f) ∧
      GameTheory.IsPseudoMonotoneOperatorOn (feasibleSet f) A ∧
      IsLipschitzContinuousOnWith L (feasibleSet f) A ∧
      (GameTheory.viSolSet (feasibleSet f) A).Nonempty ∧
      xStar ∈ GameTheory.viSolSet (feasibleSet f) A ∧
      ¬(A xStar = 0 ∨
        (xStar ∈ frontier (feasibleSet f) ∧
          ∃ η > (0 : ℝ), A xStar = -η • gradient f xStar)) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let A : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ x + e₀
  have hsmooth : TauCeti.HasLipschitzGrad 1 f id := TauCeti.hasLipschitzGrad_half_norm_sq
  have hf_grad : gradient f = id :=
    gradient_eq fun x ↦ hasGradientAt_iff_hasFDerivAt.mpr (hsmooth.hasFDerivAt x)
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h1 : ‖e₀‖ = 1 := by simp [e₀]
    simp [h0] at h1
  have hx0_vi : (0 : EuclideanSpace ℝ (Fin 1)) ∈ GameTheory.viSolSet (feasibleSet f) A := by
    rw [GameTheory.mem_viSolSet_iff, GameTheory.isVariationalInequalitySol_iff]
    refine ⟨by simp [feasibleSet, f], fun y hy ↦ ?_⟩
    have hy0 : y = 0 := by
      have hle : ‖y‖ ^ 2 / 2 ≤ 0 := mem_feasibleSet_iff.mp hy
      have hsq0 : ‖y‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg ‖y‖)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    simp [hy0]
  have hf_diff : ContDiff ℝ 1 f := by
    have hf_eq :
        f = (((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ∘ fun x : EuclideanSpace ℝ (Fin 1) ↦
          ‖x‖ ^ 2) := by
      ext x
      simp only [f, Function.comp_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    rw [hf_eq]
    exact ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ).contDiff.comp (contDiff_norm_sq ℝ)
  obtain ⟨hA_pm, hA_lip⟩ := isPseudoMonotoneOn_and_lipschitzOn_add_const e₀ (feasibleSet f)
  refine ⟨f, 1, A, 1, 0, hf_diff, ?_, ?_, hA_pm, hA_lip, ⟨0, hx0_vi⟩, hx0_vi, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha _ hab ↦ ?_⟩
    have hb_eq : b = 1 - a := by linarith
    have hnorm := norm_affine_combo_sq x y a
    have hnonneg : 0 ≤ a * (1 - a) * ‖x - y‖ ^ 2 :=
      mul_nonneg (mul_nonneg ha (by linarith)) (sq_nonneg _)
    dsimp only [f]
    rw [hb_eq, hnorm]
    simp only [smul_eq_mul]
    linarith
  · rw [hf_grad]
    exact ⟨zero_lt_one, fun _ _ ↦ by simp⟩
  · rintro (hA0 | ⟨_, η, _, hAη⟩)
    · apply he₀_ne
      simpa [A] using hA0
    · apply he₀_ne
      simpa [A, hf_grad] using hAη

end BoundaryCharacterization

end Papers.arxiv_2509_05589
