module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deborah Hendrych, Sebastian Pokutta,
   Mathieu Besançon, and David Martínez-Rubio, "Secant Line Search for Frank-Wolfe Algorithms",
   arXiv:2501.18775, https://arxiv.org/abs/2501.18775. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Convex.Strong

/-!
# Precision of Frank–Wolfe's Line Search

Formalization of Appendix A (*Precision of FW's Line Search*) of Deborah Hendrych, Sebastian
Pokutta, Mathieu Besançon, and David Martínez-Rubio, *Secant Line Search for Frank-Wolfe
Algorithms* (`arXiv:2501.18775`), in any real inner product space `E`.

## Main declarations

* `Papers.«arxiv_2501_18775».smooth_upper_bound_of_hasLipschitzGrad`: bridge from global
  `TauCeti.HasLipschitzGrad` to the `L`-smoothness quadratic upper bound on a subset `X : Set E`.
* `Papers.«arxiv_2501_18775».IsInexactLineSearchFW`,
  `Papers.«arxiv_2501_18775».exists_isInexactLineSearchFW_of_isCompact`: Frank–Wolfe
  trajectories with additive `δ_t`-inexact line search on `X` and existence on compact convex sets.
* `Papers.«arxiv_2501_18775».cumWeight`, `Papers.«arxiv_2501_18775».fwLowerBound`,
  `Papers.«arxiv_2501_18775».fwPrimalDualGap`: cumulative weights `A_t`, weighted linearization
  lower bound `L_t`, and one-step-ahead primal–dual gap `G_t = f(x_{t+1}) - L_t`.
* `Papers.«arxiv_2501_18775».fwLowerBound_le`,
  `Papers.«arxiv_2501_18775».sub_le_fwPrimalDualGap`,
  `Papers.«arxiv_2501_18775».fwLowerBound_le_of_convexOn`,
  `Papers.«arxiv_2501_18775».sub_le_fwPrimalDualGap_of_convexOn`: lower-bound and primal–dual
  suboptimality inequalities.
* `Papers.«arxiv_2501_18775».cumWeight_mul_fwPrimalDualGap_zero_le`,
  `Papers.«arxiv_2501_18775».cumWeight_mul_fwPrimalDualGap_succ_sub_le`,
  `Papers.«arxiv_2501_18775».cumWeight_mul_fwPrimalDualGap_le_sum`,
  `Papers.«arxiv_2501_18775».fwPrimalDualGap_le_of_diam`,
  `Papers.«arxiv_2501_18775».sub_le_of_diam`,
  `Papers.«arxiv_2501_18775».fwPrimalDualGap_le_of_isBounded`,
  `Papers.«arxiv_2501_18775».sub_le_of_isBounded`: one-step potential recurrence and
  telescoping diameter-bounded rates for arbitrary positive weights.
* `Papers.«arxiv_2501_18775».fwWeight`, `Papers.«arxiv_2501_18775».cumWeight_fwWeight`,
  `Papers.«arxiv_2501_18775».fwPrimalDualGap_fwWeight_le_sum`,
  `Papers.«arxiv_2501_18775».fwPrimalDualGap_fwWeight_le`,
  `Papers.«arxiv_2501_18775».fwPrimalDualGap_fwWeight_lt`,
  `Papers.«arxiv_2501_18775».sub_le_of_fwWeight`,
  `Papers.«arxiv_2501_18775».sub_lt_of_fwWeight`: canonical quadratic weights `a_t = 2t + 2`,
  `A_t = (t + 1)(t + 2)`, and the `2 L D² / (t + 2)` convergence rate with error accumulation.
* `Papers.«arxiv_2501_18775».const_error_avg_eq`,
  `Papers.«arxiv_2501_18775».sub_le_of_const_error`,
  `Papers.«arxiv_2501_18775».exists_horizon_sub_le_of_const_error`,
  `Papers.«arxiv_2501_18775».adaptive_error_eq`,
  `Papers.«arxiv_2501_18775».adaptive_error_avg_eq`,
  `Papers.«arxiv_2501_18775».sub_le_of_adaptive_error`,
  `Papers.«arxiv_2501_18775».sub_le_eps_of_adaptive_error`: constant (`δ_i = δ`) and adaptive
  diminishing (`δ_i = ε a_i / (2 A_i) = ε / (i + 2)`) line-search accuracy schedules.
* `Papers.«arxiv_2501_18775».le_segment_add_of_abs_inner_le_or_boundary`,
  `Papers.«arxiv_2501_18775».isInexactLineSearchFW_of_directional_deriv`: bridge from secant
  line search directional-derivative termination `|φ(γ)| ≤ ε` (or boundary optimality) to
  `ε`-approximate line-search minimization.
* `Papers.«arxiv_2501_18775».exists_inexactLineSearchFW_unitSquare_witness`: non-degenerate 2D
  witness on the unit square in `EuclideanSpace ℝ (Fin 2)` with an interior quadratic minimizer.

## Source correspondence

Read against `secant_linesearch.tex` (`arXiv:2501.18775`), Appendix A:

* Algorithm 3: `Papers.«arxiv_2501_18775».IsInexactLineSearchFW`,
  `Papers.«arxiv_2501_18775».exists_isInexactLineSearchFW_of_isCompact`.
* Weighted lower bound and primal–dual gap (lines 717–729):
  `Papers.«arxiv_2501_18775».cumWeight`, `Papers.«arxiv_2501_18775».fwLowerBound`,
  `Papers.«arxiv_2501_18775».fwPrimalDualGap`,
  `Papers.«arxiv_2501_18775».fwLowerBound_le`,
  `Papers.«arxiv_2501_18775».sub_le_fwPrimalDualGap`.
* Equation (A.2):
  `Papers.«arxiv_2501_18775».cumWeight_mul_fwPrimalDualGap_zero_le`,
  `Papers.«arxiv_2501_18775».cumWeight_mul_fwPrimalDualGap_succ_sub_le`,
  `Papers.«arxiv_2501_18775».fwPrimalDualGap_le_of_diam`,
  `Papers.«arxiv_2501_18775».sub_le_of_diam`.
* Equation (A.3) and accuracy schedules (lines 742–753):
  `Papers.«arxiv_2501_18775».fwWeight`, `Papers.«arxiv_2501_18775».cumWeight_fwWeight`,
  `Papers.«arxiv_2501_18775».fwPrimalDualGap_fwWeight_le_sum`,
  `Papers.«arxiv_2501_18775».fwPrimalDualGap_fwWeight_le`,
  `Papers.«arxiv_2501_18775».fwPrimalDualGap_fwWeight_lt`,
  `Papers.«arxiv_2501_18775».const_error_avg_eq`,
  `Papers.«arxiv_2501_18775».sub_le_of_const_error`,
  `Papers.«arxiv_2501_18775».adaptive_error_eq`,
  `Papers.«arxiv_2501_18775».adaptive_error_avg_eq`,
  `Papers.«arxiv_2501_18775».sub_le_of_adaptive_error`,
  `Papers.«arxiv_2501_18775».sub_le_eps_of_adaptive_error`.
* Algorithm 2 / Equation (3.3) termination bridge:
  `Papers.«arxiv_2501_18775».le_segment_add_of_abs_inner_le_or_boundary`,
  `Papers.«arxiv_2501_18775».isInexactLineSearchFW_of_directional_deriv`.

## Formalization notes

* In Algorithm 3 (line 711), the linear minimization oracle is printed as
  `argmin_{v ∈ ℝ^n} ⟪∇f(x_t), v⟫` instead of minimizing over the feasible set `X`. The
  convergence proof (lines 721, 730, 740) uses `v_t ∈ X` minimizing `⟪∇f(x_t), ·⟫` over `X`
  (matching Algorithm 1), which is what `IsInexactLineSearchFW` formalizes.
* See `README.md` (`## Formalization Notes`) for details on the Appendix A smoothness display
  counterexample (`smoothness_swapped_grad_counterexample`).
-/

@[expose] public section

noncomputable section

open Set BigOperators
open scoped RealInnerProductSpace

namespace Papers.«arxiv_2501_18775»

/-! ### Smoothness bridge and inexact line-search Frank–Wolfe trajectories -/

section Trajectory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global `L`-smoothness (`TauCeti.HasLipschitzGrad`) implies the quadratic `L`-smoothness upper
bound on every subset `X : Set E`. -/
theorem smooth_upper_bound_of_hasLipschitzGrad {X : Set E} {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : TauCeti.HasLipschitzGrad L f g) :
    ∀ x ∈ X, ∀ y ∈ X, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 :=
  fun x _ y _ ↦ h.apply_le_add_inner_add_div_norm_sq x y

/-- Frank–Wolfe trajectory with additive `δ_t`-inexact line search on `X`:
starting from `x 0 ∈ X`, at each step `t`, `v t ∈ X` minimizes `w ↦ ⟪g (x t), w⟫` over `X`, and
`x (t + 1)` lies on the segment between `x t` and `v t` with objective value within `δ t` of the
exact line-search minimum on `[0, 1]`. -/
def IsInexactLineSearchFW (X : Set E) (f : E → ℝ) (g : E → E) (δ : ℕ → ℝ)
    (x v : ℕ → E) : Prop :=
  x 0 ∈ X ∧
    (∀ t, v t ∈ X ∧ ∀ w ∈ X, ⟪g (x t), v t⟫ ≤ ⟪g (x t), w⟫) ∧
    ∀ t, ∃ γ ∈ Icc (0 : ℝ) 1,
      x (t + 1) = (1 - γ) • x t + γ • v t ∧
      ∀ γ' ∈ Icc (0 : ℝ) 1, f (x (t + 1)) ≤ f ((1 - γ') • x t + γ' • v t) + δ t

/-- Defining characterization of `IsInexactLineSearchFW`. -/
theorem isInexactLineSearchFW_def (X : Set E) (f : E → ℝ) (g : E → E) (δ : ℕ → ℝ)
    (x v : ℕ → E) :
    IsInexactLineSearchFW X f g δ x v ↔
      x 0 ∈ X ∧
        (∀ t, v t ∈ X ∧ ∀ w ∈ X, ⟪g (x t), v t⟫ ≤ ⟪g (x t), w⟫) ∧
        ∀ t, ∃ γ ∈ Icc (0 : ℝ) 1,
          x (t + 1) = (1 - γ) • x t + γ • v t ∧
          ∀ γ' ∈ Icc (0 : ℝ) 1, f (x (t + 1)) ≤ f ((1 - γ') • x t + γ' • v t) + δ t := Iff.rfl

/-- Equivalence characterization of `IsInexactLineSearchFW`. -/
@[simp, grind =]
theorem isInexactLineSearchFW_iff {X : Set E} {f : E → ℝ} {g : E → E} {δ : ℕ → ℝ}
    {x v : ℕ → E} :
    IsInexactLineSearchFW X f g δ x v ↔
      x 0 ∈ X ∧
        (∀ t, v t ∈ X ∧ ∀ w ∈ X, ⟪g (x t), v t⟫ ≤ ⟪g (x t), w⟫) ∧
        ∀ t, ∃ γ ∈ Icc (0 : ℝ) 1,
          x (t + 1) = (1 - γ) • x t + γ • v t ∧
          ∀ γ' ∈ Icc (0 : ℝ) 1, f (x (t + 1)) ≤ f ((1 - γ') • x t + γ' • v t) + δ t := Iff.rfl

/-- On a convex feasible set `X`, every iterate `x t` of an `IsInexactLineSearchFW` trajectory
remains in `X`. -/
theorem IsInexactLineSearchFW.mem {X : Set E} {f : E → ℝ} {g : E → E} {δ : ℕ → ℝ}
    {x v : ℕ → E} (h : IsInexactLineSearchFW X f g δ x v) (hX : Convex ℝ X) (t : ℕ) :
    x t ∈ X := by
  induction t with
  | zero => exact h.1
  | succ t ih =>
    obtain ⟨γ, hγ, hx, -⟩ := h.2.2 t
    rw [hx]
    exact hX ih (h.2.1 t).1 (sub_nonneg.2 hγ.2) hγ.1 (sub_add_cancel 1 γ)

/-- Every linear-minimization vertex `v t` of an `IsInexactLineSearchFW` trajectory lies in `X`. -/
theorem IsInexactLineSearchFW.mem_vertex {X : Set E} {f : E → ℝ} {g : E → E} {δ : ℕ → ℝ}
    {x v : ℕ → E} (h : IsInexactLineSearchFW X f g δ x v) (t : ℕ) : v t ∈ X :=
  (h.2.1 t).1

/-- Linear minimization optimality of `v t` against any feasible point `w ∈ X`. -/
theorem IsInexactLineSearchFW.inner_le {X : Set E} {f : E → ℝ} {g : E → E} {δ : ℕ → ℝ}
    {x v : ℕ → E} (h : IsInexactLineSearchFW X f g δ x v) (t : ℕ) {w : E} (hw : w ∈ X) :
    ⟪g (x t), v t⟫ ≤ ⟪g (x t), w⟫ :=
  (h.2.1 t).2 w hw

/-- Every iterate `x (t + 1)` of an `IsInexactLineSearchFW` trajectory achieves objective value
within `δ t` of every point along the line segment from `x t` to `v t`. -/
theorem IsInexactLineSearchFW.le_segment {X : Set E} {f : E → ℝ} {g : E → E} {δ : ℕ → ℝ}
    {x v : ℕ → E} (h : IsInexactLineSearchFW X f g δ x v) (t : ℕ)
    {γ' : ℝ} (hγ' : γ' ∈ Icc (0 : ℝ) 1) :
    f (x (t + 1)) ≤ f ((1 - γ') • x t + γ' • v t) + δ t :=
  let ⟨_, _, _, hmin⟩ := h.2.2 t
  hmin γ' hγ'

/-- **Existence of inexact line-search Frank–Wolfe trajectories.** On a compact convex subset `X`
of a real inner product space `E`, for any `f` continuous on `X`, any gradient map `g : E → E`,
any nonnegative tolerance schedule `δ`, and any initial point `x₀ ∈ X`, there exists a trajectory
`(x, v)` starting at `x₀` satisfying `IsInexactLineSearchFW X f g δ x v`. -/
theorem exists_isInexactLineSearchFW_of_isCompact {X : Set E} (hX : Convex ℝ X)
    (hcomp : IsCompact X) {f : E → ℝ} (hf : ContinuousOn f X) (g : E → E)
    {δ : ℕ → ℝ} (hδ : ∀ t, 0 ≤ δ t) {x₀ : E} (hx₀ : x₀ ∈ X) :
    ∃ x v : ℕ → E, x 0 = x₀ ∧ IsInexactLineSearchFW X f g δ x v := by
  classical
  have hne : X.Nonempty := ⟨x₀, hx₀⟩
  have horacle : ∀ y : E, ∃ v ∈ X, ∀ w ∈ X, ⟪g y, v⟫ ≤ ⟪g y, w⟫ := fun y ↦ by
    have hcont : ContinuousOn (fun w : E ↦ ⟪g y, w⟫) X := (innerSL ℝ (g y)).continuous.continuousOn
    obtain ⟨v, hvX, hvMin⟩ := hcomp.exists_isMinOn hne hcont
    exact ⟨v, hvX, fun w hw ↦ hvMin hw⟩
  choose vFun hvMem hvMin using horacle
  have hls : ∀ y : {z // z ∈ X}, ∃ γ ∈ Icc (0 : ℝ) 1,
      ∀ γ' ∈ Icc (0 : ℝ) 1,
        f ((1 - γ) • y.1 + γ • vFun y.1) ≤ f ((1 - γ') • y.1 + γ' • vFun y.1) := fun y ↦ by
    let seg : ℝ → E := fun γ ↦ (1 - γ) • y.1 + γ • vFun y.1
    have hseg_cont : Continuous seg :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hseg_maps : MapsTo seg (Icc (0 : ℝ) 1) X := fun γ hγ ↦
      hX y.2 (hvMem y.1) (sub_nonneg.2 hγ.2) hγ.1 (sub_add_cancel 1 γ)
    have hcomp_cont : ContinuousOn (f ∘ seg) (Icc (0 : ℝ) 1) :=
      hf.comp hseg_cont.continuousOn hseg_maps
    obtain ⟨γ, hγ, hγMin⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hcomp_cont
    exact ⟨γ, hγ, fun γ' hγ' ↦ hγMin hγ'⟩
  choose γFun hγMem hγMin using hls
  let xSub : ℕ → {z // z ∈ X} := fun t ↦ Nat.recOn t ⟨x₀, hx₀⟩ fun _ y ↦
    ⟨(1 - γFun y) • y.1 + γFun y • vFun y.1,
      hX y.2 (hvMem y.1) (sub_nonneg.2 (hγMem y).2) (hγMem y).1 (sub_add_cancel 1 (γFun y))⟩
  let x : ℕ → E := fun t ↦ (xSub t).1
  let v : ℕ → E := fun t ↦ vFun (x t)
  refine ⟨x, v, rfl, hx₀, fun t ↦ ⟨hvMem (x t), fun w hw ↦ hvMin (x t) w hw⟩, fun t ↦ ?_⟩
  refine ⟨γFun (xSub t), hγMem (xSub t), rfl, fun γ' hγ' ↦ ?_⟩
  exact (hγMin (xSub t) γ' hγ').trans (le_add_of_nonneg_right (hδ t))

end Trajectory

/-! ### Weighted lower bound, primal–dual gap, and one-step potential inequality -/

section Weights

/-- Cumulative weight `A_t = ∑_{i=0}^{t} a_i`. -/
def cumWeight (a : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (t + 1), a i

/-- Defining formula for `cumWeight`. -/
theorem cumWeight_def (a : ℕ → ℝ) (t : ℕ) :
    cumWeight a t = ∑ i ∈ Finset.range (t + 1), a i := rfl

/-- Base cumulative weight `A_0 = a_0`. -/
@[simp, grind =]
theorem cumWeight_zero (a : ℕ → ℝ) : cumWeight a 0 = a 0 := by
  simp [cumWeight_def]

/-- Inductive recurrence `A_{t+1} = A_t + a_{t+1}`. -/
theorem cumWeight_succ (a : ℕ → ℝ) (t : ℕ) :
    cumWeight a (t + 1) = cumWeight a t + a (t + 1) := by
  rw [cumWeight_def, cumWeight_def, Finset.sum_range_succ]

/-- Positive step weights yield strictly positive cumulative weights `A_t > 0`. -/
theorem cumWeight_pos {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (t : ℕ) : 0 < cumWeight a t := by
  rw [cumWeight_def]
  exact Finset.sum_pos (fun i _ ↦ ha i) (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero t))

end Weights

section PrimalDual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order convexity inequality on `X` deduced from `ConvexOn ℝ X f` and Fréchet gradients. -/
private lemma add_inner_le_of_convexOn {X : Set E} {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ X f) (hd : ∀ y ∈ X, HasFDerivAt f (innerSL ℝ (g y)) y) :
    ∀ y ∈ X, ∀ w ∈ X, f y + ⟪g y, w - y⟫ ≤ f w := fun y hy w hw ↦ by
  simpa using (strongConvexOn_zero.2 hf).add_add_le_of_hasFDerivWithinAt hy hw
    (hd y hy).hasFDerivWithinAt

/-- Weighted Frank–Wolfe linearization lower bound
`L_t = (1 / A_t) ∑_{l=0}^{t} a_l (f(x_l) + ⟪g(x_l), v_l - x_l⟫)`. -/
def fwLowerBound (f : E → ℝ) (g : E → E) (a : ℕ → ℝ) (x v : ℕ → E) (t : ℕ) : ℝ :=
  (∑ l ∈ Finset.range (t + 1), a l * (f (x l) + ⟪g (x l), v l - x l⟫)) / cumWeight a t

/-- Defining formula for `fwLowerBound`. -/
theorem fwLowerBound_def (f : E → ℝ) (g : E → E) (a : ℕ → ℝ) (x v : ℕ → E) (t : ℕ) :
    fwLowerBound f g a x v t =
      (∑ l ∈ Finset.range (t + 1), a l * (f (x l) + ⟪g (x l), v l - x l⟫)) / cumWeight a t := rfl

/-- One-step-ahead weighted primal–dual gap `G_t = f(x_{t+1}) - L_t`. -/
def fwPrimalDualGap (f : E → ℝ) (g : E → E) (a : ℕ → ℝ) (x v : ℕ → E) (t : ℕ) : ℝ :=
  f (x (t + 1)) - fwLowerBound f g a x v t

/-- Defining formula for `fwPrimalDualGap`. -/
theorem fwPrimalDualGap_def (f : E → ℝ) (g : E → E) (a : ℕ → ℝ) (x v : ℕ → E) (t : ℕ) :
    fwPrimalDualGap f g a x v t = f (x (t + 1)) - fwLowerBound f g a x v t := rfl

/-- **Weighted lower bound inequality.** Under first-order convexity on a convex set `X` and
positive weights `a`, `fwLowerBound f g a x v t ≤ f xStar` for every feasible `xStar ∈ X`. -/
theorem fwLowerBound_le {X : Set E} {f : E → ℝ} {g : E → E} {δ a : ℕ → ℝ} {x v : ℕ → E}
    (hX : Convex ℝ X) (hsupp : ∀ y ∈ X, ∀ w ∈ X, f y + ⟪g y, w - y⟫ ≤ f w)
    (hfw : IsInexactLineSearchFW X f g δ x v) (ha : ∀ i, 0 < a i)
    {xStar : E} (hxStar : xStar ∈ X) (t : ℕ) :
    fwLowerBound f g a x v t ≤ f xStar := by
  have hAt : 0 < cumWeight a t := cumWeight_pos ha t
  rw [fwLowerBound_def, div_le_iff₀ hAt, cumWeight_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hlin : ⟪g (x l), v l - x l⟫ ≤ ⟪g (x l), xStar - x l⟫ := by
    rw [inner_sub_right, inner_sub_right]
    linarith [hfw.inner_le l hxStar]
  have hconv := hsupp (x l) (hfw.mem hX l) xStar hxStar
  have hterm : f (x l) + ⟪g (x l), v l - x l⟫ ≤ f xStar := by linarith
  calc a l * (f (x l) + ⟪g (x l), v l - x l⟫)
      ≤ a l * f xStar := mul_le_mul_of_nonneg_left hterm (ha l).le
    _ = f xStar * a l := mul_comm _ _

/-- Primal suboptimality `f(x_{t+1}) - f(xStar)` is bounded above by the weighted primal–dual gap
`fwPrimalDualGap f g a x v t` for every `xStar ∈ X`. -/
theorem sub_le_fwPrimalDualGap {X : Set E} {f : E → ℝ} {g : E → E} {δ a : ℕ → ℝ} {x v : ℕ → E}
    (hX : Convex ℝ X) (hsupp : ∀ y ∈ X, ∀ w ∈ X, f y + ⟪g y, w - y⟫ ≤ f w)
    (hfw : IsInexactLineSearchFW X f g δ x v) (ha : ∀ i, 0 < a i)
    {xStar : E} (hxStar : xStar ∈ X) (t : ℕ) :
    f (x (t + 1)) - f xStar ≤ fwPrimalDualGap f g a x v t := by
  rw [fwPrimalDualGap_def]
  linarith [fwLowerBound_le hX hsupp hfw ha hxStar t]

/-- Lower bound inequality for a differentiable convex function on `X`. -/
theorem fwLowerBound_le_of_convexOn {X : Set E} {f : E → ℝ} {g : E → E} {δ a : ℕ → ℝ}
    {x v : ℕ → E} (hf : ConvexOn ℝ X f) (hd : ∀ y ∈ X, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hfw : IsInexactLineSearchFW X f g δ x v) (ha : ∀ i, 0 < a i)
    {xStar : E} (hxStar : xStar ∈ X) (t : ℕ) :
    fwLowerBound f g a x v t ≤ f xStar :=
  fwLowerBound_le hf.1 (add_inner_le_of_convexOn hf hd) hfw ha hxStar t

/-- Primal–dual suboptimality bound for a differentiable convex function on `X`. -/
theorem sub_le_fwPrimalDualGap_of_convexOn {X : Set E} {f : E → ℝ} {g : E → E} {δ a : ℕ → ℝ}
    {x v : ℕ → E} (hf : ConvexOn ℝ X f) (hd : ∀ y ∈ X, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hfw : IsInexactLineSearchFW X f g δ x v) (ha : ∀ i, 0 < a i)
    {xStar : E} (hxStar : xStar ∈ X) (t : ℕ) :
    f (x (t + 1)) - f xStar ≤ fwPrimalDualGap f g a x v t :=
  sub_le_fwPrimalDualGap hf.1 (add_inner_le_of_convexOn hf hd) hfw ha hxStar t

/-- **Base step (`t = 0`) of the weighted potential bound.** Under `L`-smoothness on `X` and
positive weights `a`, `A_0 G_0 ≤ (L a_0² / (2 A_0)) ‖v_0 - x_0‖² + A_0 δ_0`. -/
theorem cumWeight_mul_fwPrimalDualGap_zero_le {X : Set E} {L : ℝ} {f : E → ℝ} {g : E → E}
    {δ a : ℕ → ℝ} {x v : ℕ → E}
    (hsmooth : ∀ y ∈ X, ∀ z ∈ X, f z ≤ f y + ⟪g y, z - y⟫ + L / 2 * ‖z - y‖ ^ 2)
    (hfw : IsInexactLineSearchFW X f g δ x v) (ha : ∀ i, 0 < a i) :
    cumWeight a 0 * fwPrimalDualGap f g a x v 0 ≤
      L * a 0 ^ 2 / (2 * cumWeight a 0) * ‖v 0 - x 0‖ ^ 2 + cumWeight a 0 * δ 0 := by
  have ha0 : 0 < a 0 := ha 0
  have hseg : f (x 1) ≤ f (v 0) + δ 0 := by
    simpa using hfw.le_segment 0 (γ' := 1) ⟨zero_le_one, le_rfl⟩
  have hsm := hsmooth (x 0) hfw.1 (v 0) (hfw.mem_vertex 0)
  have hgap : cumWeight a 0 * fwPrimalDualGap f g a x v 0 =
      a 0 * (f (x 1) - (f (x 0) + ⟪g (x 0), v 0 - x 0⟫)) := by
    rw [fwPrimalDualGap_def, fwLowerBound_def, mul_sub,
      mul_div_cancel₀ _ (cumWeight_pos ha 0).ne', cumWeight_zero, Finset.sum_range_one]
    ring
  rw [hgap, cumWeight_zero]
  have hdiff : f (x 1) - (f (x 0) + ⟪g (x 0), v 0 - x 0⟫) ≤ L / 2 * ‖v 0 - x 0‖ ^ 2 + δ 0 := by
    linarith
  calc a 0 * (f (x 1) - (f (x 0) + ⟪g (x 0), v 0 - x 0⟫))
      ≤ a 0 * (L / 2 * ‖v 0 - x 0‖ ^ 2 + δ 0) := mul_le_mul_of_nonneg_left hdiff ha0.le
    _ = L * a 0 ^ 2 / (2 * a 0) * ‖v 0 - x 0‖ ^ 2 + a 0 * δ 0 := by field_simp

/-- **Inductive step (`t + 1`) of the weighted potential bound.** Under `L`-smoothness on convex `X`
and positive weights `a`,
`A_{t+1} G_{t+1} - A_t G_t ≤ (L a_{t+1}² / (2 A_{t+1})) ‖v_{t+1} - x_{t+1}‖² + A_{t+1} δ_{t+1}`. -/
theorem cumWeight_mul_fwPrimalDualGap_succ_sub_le {X : Set E} {L : ℝ} {f : E → ℝ} {g : E → E}
    {δ a : ℕ → ℝ} {x v : ℕ → E} (hX : Convex ℝ X)
    (hsmooth : ∀ y ∈ X, ∀ z ∈ X, f z ≤ f y + ⟪g y, z - y⟫ + L / 2 * ‖z - y‖ ^ 2)
    (hfw : IsInexactLineSearchFW X f g δ x v) (ha : ∀ i, 0 < a i) (t : ℕ) :
    cumWeight a (t + 1) * fwPrimalDualGap f g a x v (t + 1) -
        cumWeight a t * fwPrimalDualGap f g a x v t ≤
      L * a (t + 1) ^ 2 / (2 * cumWeight a (t + 1)) * ‖v (t + 1) - x (t + 1)‖ ^ 2 +
        cumWeight a (t + 1) * δ (t + 1) := by
  set At := cumWeight a t
  set A1 := cumWeight a (t + 1)
  set a1 := a (t + 1)
  have hAt : 0 < At := cumWeight_pos ha t
  have ha1 : 0 < a1 := ha (t + 1)
  have hA1 : 0 < A1 := cumWeight_pos ha (t + 1)
  have hA1_eq : A1 = At + a1 := cumWeight_succ a t
  set γ : ℝ := a1 / A1
  have hγ_mem : γ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg ha1.le hA1.le, (div_le_one hA1).2 ?_⟩
    linarith
  set xTilde : E := (1 - γ) • x (t + 1) + γ • v (t + 1)
  have hx1_mem : x (t + 1) ∈ X := hfw.mem hX (t + 1)
  have hv1_mem : v (t + 1) ∈ X := hfw.mem_vertex (t + 1)
  have hxTilde_mem : xTilde ∈ X :=
    hX hx1_mem hv1_mem (sub_nonneg.2 hγ_mem.2) hγ_mem.1 (sub_add_cancel 1 γ)
  have hdiff_vec : xTilde - x (t + 1) = γ • (v (t + 1) - x (t + 1)) := by
    dsimp only [xTilde]; module
  have hseg : f (x (t + 2)) ≤ f xTilde + δ (t + 1) := hfw.le_segment (t + 1) hγ_mem
  have hsm := hsmooth (x (t + 1)) hx1_mem xTilde hxTilde_mem
  have hinner : ⟪g (x (t + 1)), xTilde - x (t + 1)⟫ =
      γ * ⟪g (x (t + 1)), v (t + 1) - x (t + 1)⟫ := by
    rw [hdiff_vec, real_inner_smul_right]
  have hnorm_sq : ‖xTilde - x (t + 1)‖ ^ 2 = γ ^ 2 * ‖v (t + 1) - x (t + 1)‖ ^ 2 := by
    rw [hdiff_vec, norm_smul, Real.norm_of_nonneg hγ_mem.1, mul_pow]
  have hstep_f : f (x (t + 2)) - f (x (t + 1)) ≤
      γ * ⟪g (x (t + 1)), v (t + 1) - x (t + 1)⟫ +
        L / 2 * (γ ^ 2 * ‖v (t + 1) - x (t + 1)‖ ^ 2) + δ (t + 1) := by
    rw [hinner, hnorm_sq] at hsm
    linarith
  have hlhs : A1 * fwPrimalDualGap f g a x v (t + 1) - At * fwPrimalDualGap f g a x v t =
      A1 * (f (x (t + 2)) - f (x (t + 1))) - a1 * ⟪g (x (t + 1)), v (t + 1) - x (t + 1)⟫ := by
    rw [fwPrimalDualGap_def, fwPrimalDualGap_def, fwLowerBound_def, fwLowerBound_def,
      mul_sub, mul_sub, mul_div_cancel₀ _ hA1.ne', mul_div_cancel₀ _ hAt.ne',
      Finset.sum_range_succ]
    change A1 * f (x (t + 2)) -
        ((∑ l ∈ Finset.range (t + 1), a l * (f (x l) + ⟪g (x l), v l - x l⟫)) +
          a1 * (f (x (t + 1)) + ⟪g (x (t + 1)), v (t + 1) - x (t + 1)⟫)) -
        (At * f (x (t + 1)) -
          ∑ l ∈ Finset.range (t + 1), a l * (f (x l) + ⟪g (x l), v l - x l⟫)) = _
    rw [hA1_eq]
    ring
  rw [hlhs]
  have hmul := mul_le_mul_of_nonneg_left hstep_f hA1.le
  have halg : A1 * (γ * ⟪g (x (t + 1)), v (t + 1) - x (t + 1)⟫ +
        L / 2 * (γ ^ 2 * ‖v (t + 1) - x (t + 1)‖ ^ 2) + δ (t + 1)) -
      a1 * ⟪g (x (t + 1)), v (t + 1) - x (t + 1)⟫ =
      L * a1 ^ 2 / (2 * A1) * ‖v (t + 1) - x (t + 1)‖ ^ 2 + A1 * δ (t + 1) := by
    dsimp only [γ]
    field_simp
    ring
  linarith

/-- Telescoped weighted potential bound in terms of step lengths `‖v i - x i‖`. -/
theorem cumWeight_mul_fwPrimalDualGap_le_sum {X : Set E} {L : ℝ} {f : E → ℝ} {g : E → E}
    {δ a : ℕ → ℝ} {x v : ℕ → E} (hX : Convex ℝ X)
    (hsmooth : ∀ y ∈ X, ∀ z ∈ X, f z ≤ f y + ⟪g y, z - y⟫ + L / 2 * ‖z - y‖ ^ 2)
    (hfw : IsInexactLineSearchFW X f g δ x v) (ha : ∀ i, 0 < a i) (t : ℕ) :
    cumWeight a t * fwPrimalDualGap f g a x v t ≤
      ∑ i ∈ Finset.range (t + 1),
        (L * a i ^ 2 / (2 * cumWeight a i) * ‖v i - x i‖ ^ 2 + cumWeight a i * δ i) := by
  induction t with
  | zero =>
    simpa [Finset.sum_range_one] using
      cumWeight_mul_fwPrimalDualGap_zero_le hsmooth hfw ha
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have hstep := cumWeight_mul_fwPrimalDualGap_succ_sub_le hX hsmooth hfw ha t
    linarith

/-- **Telescoped diameter-bounded primal–dual gap bound.** Under `L`-smoothness (`0 ≤ L`) on a
convex set `X` of norm diameter at most `D`, positive weights `a`, and an `IsInexactLineSearchFW`
trajectory,
`G_t ≤ (1 / A_t) ∑_{i=0}^{t} (L D² a_i² / (2 A_i) + A_i δ_i)`. -/
theorem fwPrimalDualGap_le_of_diam {X : Set E} {L D : ℝ} {f : E → ℝ} {g : E → E}
    {δ a : ℕ → ℝ} {x v : ℕ → E} (hX : Convex ℝ X) (hL : 0 ≤ L)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D)
    (hsmooth : ∀ y ∈ X, ∀ z ∈ X, f z ≤ f y + ⟪g y, z - y⟫ + L / 2 * ‖z - y‖ ^ 2)
    (hfw : IsInexactLineSearchFW X f g δ x v) (ha : ∀ i, 0 < a i) (t : ℕ) :
    fwPrimalDualGap f g a x v t ≤
      (∑ i ∈ Finset.range (t + 1),
        (L * D ^ 2 * a i ^ 2 / (2 * cumWeight a i) + cumWeight a i * δ i)) / cumWeight a t := by
  rw [le_div_iff₀ (cumWeight_pos ha t), mul_comm]
  refine (cumWeight_mul_fwPrimalDualGap_le_sum hX hsmooth hfw ha t).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hAi : 0 < cumWeight a i := cumWeight_pos ha i
  have hnorm : ‖v i - x i‖ ^ 2 ≤ D ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hdiam (v i) (hfw.mem_vertex i) (x i) (hfw.mem hX i)) 2
  have hcoeff : 0 ≤ L * a i ^ 2 / (2 * cumWeight a i) := by positivity
  have hmul : L * a i ^ 2 / (2 * cumWeight a i) * ‖v i - x i‖ ^ 2 ≤
      L * a i ^ 2 / (2 * cumWeight a i) * D ^ 2 :=
    mul_le_mul_of_nonneg_left hnorm hcoeff
  have hrew : L * a i ^ 2 / (2 * cumWeight a i) * D ^ 2 =
      L * D ^ 2 * a i ^ 2 / (2 * cumWeight a i) := by ring
  linarith

/-- Telescoped diameter-bounded primal suboptimality bound against every feasible `xStar ∈ X`. -/
theorem sub_le_of_diam {X : Set E} {L D : ℝ} {f : E → ℝ} {g : E → E}
    {δ a : ℕ → ℝ} {x v : ℕ → E} (hX : Convex ℝ X) (hL : 0 ≤ L)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D)
    (hsupp : ∀ y ∈ X, ∀ w ∈ X, f y + ⟪g y, w - y⟫ ≤ f w)
    (hsmooth : ∀ y ∈ X, ∀ z ∈ X, f z ≤ f y + ⟪g y, z - y⟫ + L / 2 * ‖z - y‖ ^ 2)
    (hfw : IsInexactLineSearchFW X f g δ x v) (ha : ∀ i, 0 < a i)
    {xStar : E} (hxStar : xStar ∈ X) (t : ℕ) :
    f (x (t + 1)) - f xStar ≤
      (∑ i ∈ Finset.range (t + 1),
        (L * D ^ 2 * a i ^ 2 / (2 * cumWeight a i) + cumWeight a i * δ i)) / cumWeight a t :=
  (sub_le_fwPrimalDualGap hX hsupp hfw ha hxStar t).trans
    (fwPrimalDualGap_le_of_diam hX hL hdiam hsmooth hfw ha t)

/-- `Metric.diam X` specialization of `fwPrimalDualGap_le_of_diam` for bounded convex `X`. -/
theorem fwPrimalDualGap_le_of_isBounded {X : Set E} {L : ℝ} {f : E → ℝ} {g : E → E}
    {δ a : ℕ → ℝ} {x v : ℕ → E} (hX : Convex ℝ X) (hbdd : Bornology.IsBounded X) (hL : 0 ≤ L)
    (hsmooth : ∀ y ∈ X, ∀ z ∈ X, f z ≤ f y + ⟪g y, z - y⟫ + L / 2 * ‖z - y‖ ^ 2)
    (hfw : IsInexactLineSearchFW X f g δ x v) (ha : ∀ i, 0 < a i) (t : ℕ) :
    fwPrimalDualGap f g a x v t ≤
      (∑ i ∈ Finset.range (t + 1),
        (L * Metric.diam X ^ 2 * a i ^ 2 / (2 * cumWeight a i) + cumWeight a i * δ i)) /
        cumWeight a t :=
  fwPrimalDualGap_le_of_diam hX hL
    (fun y hy z hz ↦ by rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hbdd hy hz)
    hsmooth hfw ha t

/-- `Metric.diam X` specialization of `sub_le_of_diam` for bounded convex `X`. -/
theorem sub_le_of_isBounded {X : Set E} {L : ℝ} {f : E → ℝ} {g : E → E}
    {δ a : ℕ → ℝ} {x v : ℕ → E} (hX : Convex ℝ X) (hbdd : Bornology.IsBounded X) (hL : 0 ≤ L)
    (hsupp : ∀ y ∈ X, ∀ w ∈ X, f y + ⟪g y, w - y⟫ ≤ f w)
    (hsmooth : ∀ y ∈ X, ∀ z ∈ X, f z ≤ f y + ⟪g y, z - y⟫ + L / 2 * ‖z - y‖ ^ 2)
    (hfw : IsInexactLineSearchFW X f g δ x v) (ha : ∀ i, 0 < a i)
    {xStar : E} (hxStar : xStar ∈ X) (t : ℕ) :
    f (x (t + 1)) - f xStar ≤
      (∑ i ∈ Finset.range (t + 1),
        (L * Metric.diam X ^ 2 * a i ^ 2 / (2 * cumWeight a i) + cumWeight a i * δ i)) /
        cumWeight a t :=
  (sub_le_fwPrimalDualGap hX hsupp hfw ha hxStar t).trans
    (fwPrimalDualGap_le_of_isBounded hX hbdd hL hsmooth hfw ha t)

end PrimalDual

/-! ### Canonical quadratic weights `a_t = 2t + 2` and error schedules -/

section CanonicalWeights

/-- Canonical Frank–Wolfe weight sequence `a_t = 2t + 2`. -/
def fwWeight (t : ℕ) : ℝ :=
  2 * (t : ℝ) + 2

/-- Defining formula for `fwWeight`. -/
theorem fwWeight_def (t : ℕ) : fwWeight t = 2 * (t : ℝ) + 2 := rfl

/-- Every canonical weight `a_t = 2t + 2` is strictly positive. -/
theorem fwWeight_pos (t : ℕ) : 0 < fwWeight t := by
  rw [fwWeight_def]; positivity

/-- Closed-form cumulative weight identity `A_t = ∑_{i=0}^{t} (2i + 2) = (t + 1)(t + 2)`. -/
theorem cumWeight_fwWeight (t : ℕ) :
    cumWeight fwWeight t = ((t : ℝ) + 1) * ((t : ℝ) + 2) := by
  induction t with
  | zero =>
    rw [cumWeight_zero, fwWeight_def]
    norm_num
  | succ t ih =>
    rw [cumWeight_succ, ih, fwWeight_def]
    push_cast
    ring

/-- Hockey-stick sum identity for constant error schedule `δ_i = δ`:
`(1 / A_t) ∑_{i=0}^{t} A_i δ = ((t + 3) / 3) δ`. -/
theorem const_error_avg_eq (δ : ℝ) (t : ℕ) :
    (1 / cumWeight fwWeight t) * ∑ i ∈ Finset.range (t + 1), cumWeight fwWeight i * δ =
      ((t : ℝ) + 3) / 3 * δ := by
  have hsum : ∑ i ∈ Finset.range (t + 1), cumWeight fwWeight i =
      ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) / 3 := by
    induction t with
    | zero =>
      rw [Finset.sum_range_one, cumWeight_fwWeight]
      norm_num
    | succ t ih =>
      rw [Finset.sum_range_succ, ih, cumWeight_fwWeight]
      push_cast
      ring
  rw [← Finset.sum_mul, hsum, cumWeight_fwWeight]
  have h1 : (t : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (t : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- Simplified formula for the adaptive diminishing tolerance `ε a_i / (2 A_i) = ε / (i + 2)`. -/
theorem adaptive_error_eq (ε : ℝ) (i : ℕ) :
    ε * fwWeight i / (2 * cumWeight fwWeight i) = ε / ((i : ℝ) + 2) := by
  rw [fwWeight_def, cumWeight_fwWeight]
  have h1 : (i : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (i : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- Exact weighted average identity for the adaptive tolerance schedule `δ_i = ε a_i / (2 A_i)`:
`(1 / A_t) ∑_{i=0}^{t} A_i (ε a_i / (2 A_i)) = ε / 2` for every `t : ℕ`. -/
theorem adaptive_error_avg_eq (ε : ℝ) (t : ℕ) :
    (1 / cumWeight fwWeight t) *
        ∑ i ∈ Finset.range (t + 1),
          cumWeight fwWeight i * (ε * fwWeight i / (2 * cumWeight fwWeight i)) =
      ε / 2 := by
  have hterm : ∀ i : ℕ,
      cumWeight fwWeight i * (ε * fwWeight i / (2 * cumWeight fwWeight i)) =
        (ε / 2) * fwWeight i := fun i ↦ by
    have hAi : cumWeight fwWeight i ≠ 0 := (cumWeight_pos fwWeight_pos i).ne'
    field_simp
  simp_rw [hterm, ← Finset.mul_sum, ← cumWeight_def]
  have hAt : cumWeight fwWeight t ≠ 0 := (cumWeight_pos fwWeight_pos t).ne'
  field_simp

end CanonicalWeights

section CanonicalRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Exact sum rate for canonical quadratic weights `a_t = 2t + 2`.** -/
theorem fwPrimalDualGap_fwWeight_le_sum {X : Set E} {L D : ℝ} {f : E → ℝ} {g : E → E}
    {δ : ℕ → ℝ} {x v : ℕ → E} (hX : Convex ℝ X) (hL : 0 ≤ L)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D)
    (hsmooth : ∀ y ∈ X, ∀ z ∈ X, f z ≤ f y + ⟪g y, z - y⟫ + L / 2 * ‖z - y‖ ^ 2)
    (hfw : IsInexactLineSearchFW X f g δ x v) (t : ℕ) :
    fwPrimalDualGap f g fwWeight x v t ≤
      (1 / (((t : ℝ) + 1) * ((t : ℝ) + 2))) *
          ∑ i ∈ Finset.range (t + 1), (2 * L * D ^ 2 * ((i : ℝ) + 1) / ((i : ℝ) + 2)) +
        (1 / cumWeight fwWeight t) * ∑ i ∈ Finset.range (t + 1), cumWeight fwWeight i * δ i := by
  have hbase := fwPrimalDualGap_le_of_diam hX hL hdiam hsmooth hfw fwWeight_pos t
  refine hbase.trans_eq ?_
  rw [Finset.sum_add_distrib, add_div]
  have hterm : ∀ i : ℕ,
      L * D ^ 2 * fwWeight i ^ 2 / (2 * cumWeight fwWeight i) =
        2 * L * D ^ 2 * ((i : ℝ) + 1) / ((i : ℝ) + 2) := fun i ↦ by
    rw [fwWeight_def, cumWeight_fwWeight]
    have h1 : (i : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (i : ℝ) + 2 ≠ 0 := by positivity
    field_simp
  simp_rw [hterm]
  rw [one_div_mul_eq_div, one_div_mul_eq_div, cumWeight_fwWeight]

/-- **Non-strict `O(1 / t)` primal–dual gap rate** for canonical quadratic weights `a_t = 2t + 2`,
holding unconditionally for `0 ≤ L`. -/
theorem fwPrimalDualGap_fwWeight_le {X : Set E} {L D : ℝ} {f : E → ℝ} {g : E → E}
    {δ : ℕ → ℝ} {x v : ℕ → E} (hX : Convex ℝ X) (hL : 0 ≤ L)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D)
    (hsmooth : ∀ y ∈ X, ∀ z ∈ X, f z ≤ f y + ⟪g y, z - y⟫ + L / 2 * ‖z - y‖ ^ 2)
    (hfw : IsInexactLineSearchFW X f g δ x v) (t : ℕ) :
    fwPrimalDualGap f g fwWeight x v t ≤
      2 * L * D ^ 2 / ((t : ℝ) + 2) +
        (1 / cumWeight fwWeight t) * ∑ i ∈ Finset.range (t + 1), cumWeight fwWeight i * δ i := by
  refine (fwPrimalDualGap_fwWeight_le_sum hX hL hdiam hsmooth hfw t).trans ?_
  have hsum_le :
      ∑ i ∈ Finset.range (t + 1), (2 * L * D ^ 2 * ((i : ℝ) + 1) / ((i : ℝ) + 2)) ≤
        ∑ _i ∈ Finset.range (t + 1), (2 * L * D ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [div_le_iff₀ (by positivity)]
    have hnn : 0 ≤ 2 * L * D ^ 2 := by positivity
    nlinarith
  have hconst : ∑ _i ∈ Finset.range (t + 1), (2 * L * D ^ 2) =
      ((t : ℝ) + 1) * (2 * L * D ^ 2) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hden : 0 < ((t : ℝ) + 1) * ((t : ℝ) + 2) := by positivity
  have hmul :
      (1 / (((t : ℝ) + 1) * ((t : ℝ) + 2))) *
          ∑ i ∈ Finset.range (t + 1), (2 * L * D ^ 2 * ((i : ℝ) + 1) / ((i : ℝ) + 2)) ≤
        2 * L * D ^ 2 / ((t : ℝ) + 2) := by
    calc (1 / (((t : ℝ) + 1) * ((t : ℝ) + 2))) *
            ∑ i ∈ Finset.range (t + 1), (2 * L * D ^ 2 * ((i : ℝ) + 1) / ((i : ℝ) + 2))
        ≤ (1 / (((t : ℝ) + 1) * ((t : ℝ) + 2))) * (((t : ℝ) + 1) * (2 * L * D ^ 2)) := by
          rw [← hconst]
          exact mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.2 hden.le)
      _ = 2 * L * D ^ 2 / ((t : ℝ) + 2) := by
          have h1 : (t : ℝ) + 1 ≠ 0 := by positivity
          have h2 : (t : ℝ) + 2 ≠ 0 := by positivity
          field_simp
  linarith

/-- Non-strict `O(1 / t)` primal suboptimality rate against any `xStar ∈ X`. -/
theorem sub_le_of_fwWeight {X : Set E} {L D : ℝ} {f : E → ℝ} {g : E → E}
    {δ : ℕ → ℝ} {x v : ℕ → E} (hX : Convex ℝ X) (hL : 0 ≤ L)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D)
    (hsupp : ∀ y ∈ X, ∀ w ∈ X, f y + ⟪g y, w - y⟫ ≤ f w)
    (hsmooth : ∀ y ∈ X, ∀ z ∈ X, f z ≤ f y + ⟪g y, z - y⟫ + L / 2 * ‖z - y‖ ^ 2)
    (hfw : IsInexactLineSearchFW X f g δ x v) {xStar : E} (hxStar : xStar ∈ X) (t : ℕ) :
    f (x (t + 1)) - f xStar ≤
      2 * L * D ^ 2 / ((t : ℝ) + 2) +
        (1 / cumWeight fwWeight t) * ∑ i ∈ Finset.range (t + 1), cumWeight fwWeight i * δ i :=
  (sub_le_fwPrimalDualGap hX hsupp hfw fwWeight_pos hxStar t).trans
    (fwPrimalDualGap_fwWeight_le hX hL hdiam hsmooth hfw t)

/-- **Strict `O(1 / t)` primal–dual gap rate** for canonical quadratic weights `a_t = 2t + 2`
when `0 < L` and `0 < D`. -/
theorem fwPrimalDualGap_fwWeight_lt {X : Set E} {L D : ℝ} {f : E → ℝ} {g : E → E}
    {δ : ℕ → ℝ} {x v : ℕ → E} (hX : Convex ℝ X) (hL : 0 < L) (hD : 0 < D)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D)
    (hsmooth : ∀ y ∈ X, ∀ z ∈ X, f z ≤ f y + ⟪g y, z - y⟫ + L / 2 * ‖z - y‖ ^ 2)
    (hfw : IsInexactLineSearchFW X f g δ x v) (t : ℕ) :
    fwPrimalDualGap f g fwWeight x v t <
      2 * L * D ^ 2 / ((t : ℝ) + 2) +
        (1 / cumWeight fwWeight t) * ∑ i ∈ Finset.range (t + 1), cumWeight fwWeight i * δ i := by
  refine (fwPrimalDualGap_fwWeight_le_sum hX hL.le hdiam hsmooth hfw t).trans_lt ?_
  have hpos : 0 < 2 * L * D ^ 2 := by positivity
  have hsum_lt :
      ∑ i ∈ Finset.range (t + 1), (2 * L * D ^ 2 * ((i : ℝ) + 1) / ((i : ℝ) + 2)) <
        ∑ _i ∈ Finset.range (t + 1), (2 * L * D ^ 2) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero t)) ?_
    intro i _
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hconst : ∑ _i ∈ Finset.range (t + 1), (2 * L * D ^ 2) =
      ((t : ℝ) + 1) * (2 * L * D ^ 2) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hden : 0 < ((t : ℝ) + 1) * ((t : ℝ) + 2) := by positivity
  have hmul :
      (1 / (((t : ℝ) + 1) * ((t : ℝ) + 2))) *
          ∑ i ∈ Finset.range (t + 1), (2 * L * D ^ 2 * ((i : ℝ) + 1) / ((i : ℝ) + 2)) <
        2 * L * D ^ 2 / ((t : ℝ) + 2) := by
    calc (1 / (((t : ℝ) + 1) * ((t : ℝ) + 2))) *
            ∑ i ∈ Finset.range (t + 1), (2 * L * D ^ 2 * ((i : ℝ) + 1) / ((i : ℝ) + 2))
        < (1 / (((t : ℝ) + 1) * ((t : ℝ) + 2))) * (((t : ℝ) + 1) * (2 * L * D ^ 2)) := by
          rw [← hconst]
          exact mul_lt_mul_of_pos_left hsum_lt (one_div_pos.2 hden)
      _ = 2 * L * D ^ 2 / ((t : ℝ) + 2) := by
          have h1 : (t : ℝ) + 1 ≠ 0 := by positivity
          have h2 : (t : ℝ) + 2 ≠ 0 := by positivity
          field_simp
  linarith

/-- Strict `O(1 / t)` primal suboptimality rate against any `xStar ∈ X` when `0 < L` and
`0 < D`. -/
theorem sub_lt_of_fwWeight {X : Set E} {L D : ℝ} {f : E → ℝ} {g : E → E}
    {δ : ℕ → ℝ} {x v : ℕ → E} (hX : Convex ℝ X) (hL : 0 < L) (hD : 0 < D)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D)
    (hsupp : ∀ y ∈ X, ∀ w ∈ X, f y + ⟪g y, w - y⟫ ≤ f w)
    (hsmooth : ∀ y ∈ X, ∀ z ∈ X, f z ≤ f y + ⟪g y, z - y⟫ + L / 2 * ‖z - y‖ ^ 2)
    (hfw : IsInexactLineSearchFW X f g δ x v) {xStar : E} (hxStar : xStar ∈ X) (t : ℕ) :
    f (x (t + 1)) - f xStar <
      2 * L * D ^ 2 / ((t : ℝ) + 2) +
        (1 / cumWeight fwWeight t) * ∑ i ∈ Finset.range (t + 1), cumWeight fwWeight i * δ i :=
  (sub_le_fwPrimalDualGap hX hsupp hfw fwWeight_pos hxStar t).trans_lt
    (fwPrimalDualGap_fwWeight_lt hX hL hD hdiam hsmooth hfw t)

/-- `Metric.diam X` specialization of `fwPrimalDualGap_fwWeight_le` for bounded convex `X`. -/
theorem fwPrimalDualGap_fwWeight_le_of_isBounded {X : Set E} {L : ℝ} {f : E → ℝ} {g : E → E}
    {δ : ℕ → ℝ} {x v : ℕ → E} (hX : Convex ℝ X) (hbdd : Bornology.IsBounded X) (hL : 0 ≤ L)
    (hsmooth : ∀ y ∈ X, ∀ z ∈ X, f z ≤ f y + ⟪g y, z - y⟫ + L / 2 * ‖z - y‖ ^ 2)
    (hfw : IsInexactLineSearchFW X f g δ x v) (t : ℕ) :
    fwPrimalDualGap f g fwWeight x v t ≤
      2 * L * Metric.diam X ^ 2 / ((t : ℝ) + 2) +
        (1 / cumWeight fwWeight t) * ∑ i ∈ Finset.range (t + 1), cumWeight fwWeight i * δ i :=
  fwPrimalDualGap_fwWeight_le hX hL
    (fun y hy z hz ↦ by rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hbdd hy hz)
    hsmooth hfw t

/-- **Constant error schedule (`δ_i ≤ δ₀`) primal–dual gap rate:**
`G_t ≤ 2 L D² / (t + 2) + ((t + 3) / 3) δ₀`. -/
theorem fwPrimalDualGap_const_error_le {X : Set E} {L D δ₀ : ℝ} {f : E → ℝ} {g : E → E}
    {δ : ℕ → ℝ} {x v : ℕ → E} (hX : Convex ℝ X) (hL : 0 ≤ L)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D)
    (hsmooth : ∀ y ∈ X, ∀ z ∈ X, f z ≤ f y + ⟪g y, z - y⟫ + L / 2 * ‖z - y‖ ^ 2)
    (hfw : IsInexactLineSearchFW X f g δ x v) (hδ : ∀ i, δ i ≤ δ₀) (t : ℕ) :
    fwPrimalDualGap f g fwWeight x v t ≤
      2 * L * D ^ 2 / ((t : ℝ) + 2) + ((t : ℝ) + 3) / 3 * δ₀ := by
  refine (fwPrimalDualGap_fwWeight_le hX hL hdiam hsmooth hfw t).trans ?_
  rw [← const_error_avg_eq δ₀ t]
  have hAt : 0 < cumWeight fwWeight t := cumWeight_pos fwWeight_pos t
  have hsum :
      ∑ i ∈ Finset.range (t + 1), cumWeight fwWeight i * δ i ≤
        ∑ i ∈ Finset.range (t + 1), cumWeight fwWeight i * δ₀ :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hδ i) (cumWeight_pos fwWeight_pos i).le
  have hmul := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.2 hAt.le)
  linarith

/-- **`ε`-minimizer corollary for constant line-search tolerance `δ_i ≤ δ₀`.** If the horizon `T`
satisfies `2 L D² / (T + 2) ≤ ε / 2` and `δ₀ ≤ 3 ε / (2 (T + 3))`, then
`f(x_{T+1}) - f(xStar) ≤ ε`. -/
theorem sub_le_of_const_error {X : Set E} {L D δ₀ ε : ℝ} {f : E → ℝ} {g : E → E}
    {δ : ℕ → ℝ} {x v : ℕ → E} {T : ℕ} (hX : Convex ℝ X) (hL : 0 ≤ L)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D)
    (hsupp : ∀ y ∈ X, ∀ w ∈ X, f y + ⟪g y, w - y⟫ ≤ f w)
    (hsmooth : ∀ y ∈ X, ∀ z ∈ X, f z ≤ f y + ⟪g y, z - y⟫ + L / 2 * ‖z - y‖ ^ 2)
    (hfw : IsInexactLineSearchFW X f g δ x v) (hδ : ∀ i, δ i ≤ δ₀)
    {xStar : E} (hxStar : xStar ∈ X)
    (hT : 2 * L * D ^ 2 / ((T : ℝ) + 2) ≤ ε / 2)
    (hδ₀ : δ₀ ≤ 3 * ε / (2 * ((T : ℝ) + 3))) :
    f (x (T + 1)) - f xStar ≤ ε := by
  have hgap := (sub_le_fwPrimalDualGap hX hsupp hfw fwWeight_pos hxStar T).trans
    (fwPrimalDualGap_const_error_le hX hL hdiam hsmooth hfw hδ T)
  have hT3 : 0 < (T : ℝ) + 3 := by positivity
  have hcoeff : 0 ≤ ((T : ℝ) + 3) / 3 := by positivity
  have herr : ((T : ℝ) + 3) / 3 * δ₀ ≤ ε / 2 := by
    calc ((T : ℝ) + 3) / 3 * δ₀
        ≤ ((T : ℝ) + 3) / 3 * (3 * ε / (2 * ((T : ℝ) + 3))) :=
          mul_le_mul_of_nonneg_left hδ₀ hcoeff
      _ = ε / 2 := by field_simp
  linarith

/-- Explicit horizon existence for the constant-error `ε`-minimizer guarantee: for any `ε > 0`,
there exists `T : ℕ` with `2 L D² / (T + 2) ≤ ε / 2` such that every trajectory with constant
tolerance `δ₀ ≤ 3 ε / (2 (T + 3))` satisfies `f(x_{T+1}) - f(xStar) ≤ ε`. -/
theorem exists_horizon_sub_le_of_const_error {X : Set E} {L D ε : ℝ} {f : E → ℝ} {g : E → E}
    (hX : Convex ℝ X) (hL : 0 ≤ L) (hε : 0 < ε)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D)
    (hsupp : ∀ y ∈ X, ∀ w ∈ X, f y + ⟪g y, w - y⟫ ≤ f w)
    (hsmooth : ∀ y ∈ X, ∀ z ∈ X, f z ≤ f y + ⟪g y, z - y⟫ + L / 2 * ‖z - y‖ ^ 2)
    {xStar : E} (hxStar : xStar ∈ X) :
    ∃ T : ℕ, 2 * L * D ^ 2 / ((T : ℝ) + 2) ≤ ε / 2 ∧
      ∀ {δ₀ : ℝ} {δ : ℕ → ℝ} {x v : ℕ → E},
        IsInexactLineSearchFW X f g δ x v → (∀ i, δ i ≤ δ₀) →
        δ₀ ≤ 3 * ε / (2 * ((T : ℝ) + 3)) → f (x (T + 1)) - f xStar ≤ ε := by
  have hT : 2 * L * D ^ 2 / ((⌈4 * L * D ^ 2 / ε⌉₊ : ℝ) + 2) ≤ ε / 2 := by
    have hceil : 4 * L * D ^ 2 / ε ≤ (⌈4 * L * D ^ 2 / ε⌉₊ : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hε] at hceil
    have hmul : 4 * L * D ^ 2 ≤ ε * ((⌈4 * L * D ^ 2 / ε⌉₊ : ℝ) + 2) := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact ⟨⌈4 * L * D ^ 2 / ε⌉₊, hT,
    fun hfw hδ hδ₀ ↦ sub_le_of_const_error hX hL hdiam hsupp hsmooth hfw hδ hxStar hT hδ₀⟩

/-- **Adaptive diminishing error schedule (`δ_i ≤ ε / (i + 2)`) primal–dual gap rate:**
`G_t ≤ 2 L D² / (t + 2) + ε / 2` uniformly for all `t : ℕ`. -/
theorem fwPrimalDualGap_adaptive_error_le {X : Set E} {L D ε : ℝ} {f : E → ℝ} {g : E → E}
    {δ : ℕ → ℝ} {x v : ℕ → E} (hX : Convex ℝ X) (hL : 0 ≤ L)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D)
    (hsmooth : ∀ y ∈ X, ∀ z ∈ X, f z ≤ f y + ⟪g y, z - y⟫ + L / 2 * ‖z - y‖ ^ 2)
    (hfw : IsInexactLineSearchFW X f g δ x v) (hδ : ∀ i, δ i ≤ ε / ((i : ℝ) + 2)) (t : ℕ) :
    fwPrimalDualGap f g fwWeight x v t ≤ 2 * L * D ^ 2 / ((t : ℝ) + 2) + ε / 2 := by
  refine (fwPrimalDualGap_fwWeight_le hX hL hdiam hsmooth hfw t).trans ?_
  rw [← adaptive_error_avg_eq ε t]
  have hAt : 0 < cumWeight fwWeight t := cumWeight_pos fwWeight_pos t
  have hsum :
      ∑ i ∈ Finset.range (t + 1), cumWeight fwWeight i * δ i ≤
        ∑ i ∈ Finset.range (t + 1),
          cumWeight fwWeight i * (ε * fwWeight i / (2 * cumWeight fwWeight i)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [adaptive_error_eq]
    exact mul_le_mul_of_nonneg_left (hδ i) (cumWeight_pos fwWeight_pos i).le
  have hmul := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.2 hAt.le)
  linarith

/-- Uniform primal suboptimality rate `f(x_{t+1}) - f(xStar) ≤ 2 L D² / (t + 2) + ε / 2` under
the adaptive diminishing tolerance schedule `δ_i ≤ ε / (i + 2)`. -/
theorem sub_le_of_adaptive_error {X : Set E} {L D ε : ℝ} {f : E → ℝ} {g : E → E}
    {δ : ℕ → ℝ} {x v : ℕ → E} (hX : Convex ℝ X) (hL : 0 ≤ L)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D)
    (hsupp : ∀ y ∈ X, ∀ w ∈ X, f y + ⟪g y, w - y⟫ ≤ f w)
    (hsmooth : ∀ y ∈ X, ∀ z ∈ X, f z ≤ f y + ⟪g y, z - y⟫ + L / 2 * ‖z - y‖ ^ 2)
    (hfw : IsInexactLineSearchFW X f g δ x v) (hδ : ∀ i, δ i ≤ ε / ((i : ℝ) + 2))
    {xStar : E} (hxStar : xStar ∈ X) (t : ℕ) :
    f (x (t + 1)) - f xStar ≤ 2 * L * D ^ 2 / ((t : ℝ) + 2) + ε / 2 :=
  (sub_le_fwPrimalDualGap hX hsupp hfw fwWeight_pos hxStar t).trans
    (fwPrimalDualGap_adaptive_error_le hX hL hdiam hsmooth hfw hδ t)

/-- `ε`-minimizer guarantee under the adaptive diminishing tolerance schedule `δ_i ≤ ε / (i + 2)`:
whenever `2 L D² / (t + 2) ≤ ε / 2`, we have `f(x_{t+1}) - f(xStar) ≤ ε`. -/
theorem sub_le_eps_of_adaptive_error {X : Set E} {L D ε : ℝ} {f : E → ℝ} {g : E → E}
    {δ : ℕ → ℝ} {x v : ℕ → E} (hX : Convex ℝ X) (hL : 0 ≤ L)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D)
    (hsupp : ∀ y ∈ X, ∀ w ∈ X, f y + ⟪g y, w - y⟫ ≤ f w)
    (hsmooth : ∀ y ∈ X, ∀ z ∈ X, f z ≤ f y + ⟪g y, z - y⟫ + L / 2 * ‖z - y‖ ^ 2)
    (hfw : IsInexactLineSearchFW X f g δ x v) (hδ : ∀ i, δ i ≤ ε / ((i : ℝ) + 2))
    {xStar : E} (hxStar : xStar ∈ X) {t : ℕ} (ht : 2 * L * D ^ 2 / ((t : ℝ) + 2) ≤ ε / 2) :
    f (x (t + 1)) - f xStar ≤ ε := by
  linarith [sub_le_of_adaptive_error hX hL hdiam hsupp hsmooth hfw hδ hxStar t]

end CanonicalRates

/-! ### Directional-derivative termination bridge for secant line search -/

section DirectionalBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Directional-derivative termination implies `ε`-approximate line search.** For a differentiable
convex function `f` on `X`, points `x, v ∈ X`, step size `γ ∈ [0, 1]`, and `0 ≤ ε`, if either the
secant line search stopping condition `|⟪g(x - γ(x - v)), x - v⟫| ≤ ε` holds, or `γ` is clipped to
an optimal endpoint (`γ = 1` with `0 ≤ ⟪g v, x - v⟫`, or `γ = 0` with `⟪g x, x - v⟫ ≤ 0`), then
`(1 - γ) • x + γ • v` is an `ε`-minimizer of `f` over the segment `[(1 - γ') • x + γ' • v]`. -/
theorem le_segment_add_of_abs_inner_le_or_boundary {X : Set E} {f : E → ℝ} {g : E → E}
    {x v : E} {γ ε : ℝ} (hf : ConvexOn ℝ X f)
    (hd : ∀ y ∈ X, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hx : x ∈ X) (hv : v ∈ X) (hγ : γ ∈ Icc (0 : ℝ) 1) (hε : 0 ≤ ε)
    (hterm : |⟪g (x - γ • (x - v)), x - v⟫| ≤ ε ∨
      (γ = 1 ∧ 0 ≤ ⟪g v, x - v⟫) ∨
      (γ = 0 ∧ ⟪g x, x - v⟫ ≤ 0)) :
    ∀ γ' ∈ Icc (0 : ℝ) 1, f ((1 - γ) • x + γ • v) ≤ f ((1 - γ') • x + γ' • v) + ε := by
  intro γ' hγ'
  set y : E := (1 - γ) • x + γ • v
  set y' : E := (1 - γ') • x + γ' • v
  have hy_eq : x - γ • (x - v) = y := by dsimp only [y]; module
  have hdiff : y' - y = (γ - γ') • (x - v) := by dsimp only [y, y']; module
  have hyX : y ∈ X := hf.1 hx hv (sub_nonneg.2 hγ.2) hγ.1 (sub_add_cancel 1 γ)
  have hy'X : y' ∈ X := hf.1 hx hv (sub_nonneg.2 hγ'.2) hγ'.1 (sub_add_cancel 1 γ')
  have hconv := add_inner_le_of_convexOn hf hd y hyX y' hy'X
  rw [hdiff, real_inner_smul_right] at hconv
  have hbound : (γ' - γ) * ⟪g y, x - v⟫ ≤ ε := by
    rcases hterm with habs | ⟨rfl, hright⟩ | ⟨rfl, hleft⟩
    · rw [hy_eq] at habs
      have habs_diff : |γ' - γ| ≤ 1 :=
        abs_le.2 ⟨by linarith [hγ'.1, hγ.2], by linarith [hγ'.2, hγ.1]⟩
      calc (γ' - γ) * ⟪g y, x - v⟫
          ≤ |(γ' - γ) * ⟪g y, x - v⟫| := le_abs_self _
        _ = |γ' - γ| * |⟪g y, x - v⟫| := abs_mul _ _
        _ ≤ 1 * ε := mul_le_mul habs_diff habs (abs_nonneg _) zero_le_one
        _ = ε := one_mul ε
    · have hy_v : y = v := by simp [y]
      rw [hy_v]
      have hnp : (γ' - 1) * ⟪g v, x - v⟫ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hγ'.2) hright
      linarith
    · have hy_x : y = x := by simp [y]
      rw [hy_x, sub_zero]
      have hnp : γ' * ⟪g x, x - v⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hγ'.1 hleft
      linarith
  linarith

/-- End-to-end bridge from per-step directional-derivative termination to
`IsInexactLineSearchFW`: if every step `t` satisfies the secant line search tolerance or boundary
clipping condition with tolerance `δ t ≥ 0`, then `(x, v)` is an `IsInexactLineSearchFW`
trajectory. -/
theorem isInexactLineSearchFW_of_directional_deriv {X : Set E} {f : E → ℝ} {g : E → E}
    {δ : ℕ → ℝ} {x v : ℕ → E} (hf : ConvexOn ℝ X f)
    (hd : ∀ y ∈ X, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hx0 : x 0 ∈ X) (hδ : ∀ t, 0 ≤ δ t)
    (horacle : ∀ t, v t ∈ X ∧ ∀ w ∈ X, ⟪g (x t), v t⟫ ≤ ⟪g (x t), w⟫)
    (hstep : ∀ t, ∃ γ ∈ Icc (0 : ℝ) 1,
      x (t + 1) = (1 - γ) • x t + γ • v t ∧
      (|⟪g (x t - γ • (x t - v t)), x t - v t⟫| ≤ δ t ∨
        (γ = 1 ∧ 0 ≤ ⟪g (v t), x t - v t⟫) ∨
        (γ = 0 ∧ ⟪g (x t), x t - v t⟫ ≤ 0))) :
    IsInexactLineSearchFW X f g δ x v := by
  have hx_mem : ∀ t, x t ∈ X := fun t ↦ by
    induction t with
    | zero => exact hx0
    | succ t ih =>
      obtain ⟨γ, hγ, hx, -⟩ := hstep t
      rw [hx]
      exact hf.1 ih (horacle t).1 (sub_nonneg.2 hγ.2) hγ.1 (sub_add_cancel 1 γ)
  refine ⟨hx0, horacle, fun t ↦ ?_⟩
  obtain ⟨γ, hγ, hx, hterm⟩ := hstep t
  refine ⟨γ, hγ, hx, fun γ' hγ' ↦ ?_⟩
  rw [hx]
  exact le_segment_add_of_abs_inner_le_or_boundary hf hd (hx_mem t) (horacle t).1 hγ (hδ t)
    hterm γ' hγ'

end DirectionalBridge

/-! ### Non-degenerate 2D witness on the unit square -/

section Witness

/-- **Intended-domain 2D non-vacuity witness.** On `EuclideanSpace ℝ (Fin 2)` with the compact
convex unit square `X = {x | ∀ i, x i ∈ [0, 1]}`, interior target `c = (1/3, 2/3) ∈ X`, and
quadratic objective `f x = ‖x - c‖² / 2` with gradient `g x = x - c`, all hypotheses of
`IsInexactLineSearchFW` and the Appendix A convergence theorems hold simultaneously for every
`ε > 0`, starting from the strictly suboptimal corner `x 0 = 0`, with smoothness constant `L = 1`
and exact diameter `D = √2`. -/
theorem exists_inexactLineSearchFW_unitSquare_witness {ε : ℝ} (hε : 0 < ε) :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Icc (0 : ℝ) 1}
    let c : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 3 : ℝ) else 2 / 3)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x - c‖ ^ 2 / 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x - c
    let δ : ℕ → ℝ := fun i ↦ ε / ((i : ℝ) + 2)
    ∃ x v : ℕ → EuclideanSpace ℝ (Fin 2),
      ConvexOn ℝ X f ∧ IsCompact X ∧ TauCeti.HasLipschitzGrad 1 f g ∧
      (∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ Real.sqrt 2) ∧
      x 0 = 0 ∧ c ∈ X ∧ f c < f (x 0) ∧
      IsInexactLineSearchFW X f g δ x v ∧
      (∀ t, f (x (t + 1)) - f c ≤ fwPrimalDualGap f g fwWeight x v t) ∧
      (∀ t, fwPrimalDualGap f g fwWeight x v t <
        2 * 1 * (Real.sqrt 2) ^ 2 / ((t : ℝ) + 2) +
          (1 / cumWeight fwWeight t) * ∑ i ∈ Finset.range (t + 1), cumWeight fwWeight i * δ i) ∧
      (∀ t, f (x (t + 1)) - f c ≤ 4 / ((t : ℝ) + 2) + ε / 2) := by
  intro X c f g δ
  have hX_conv : Convex ℝ X := by
    intro y hy z hz a b ha hb hab i
    change a * y i + b * z i ∈ Icc (0 : ℝ) 1
    exact ⟨by nlinarith [(hy i).1, (hz i).1], by nlinarith [(hy i).2, (hz i).2]⟩
  have hX_comp : IsCompact X := by
    have hcube : IsCompact (Set.univ.pi fun _ : Fin 2 ↦ Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have himg : X = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        (Set.univ.pi fun _ : Fin 2 ↦ Icc (0 : ℝ) 1) := by
      ext y
      constructor
      · intro hy
        refine ⟨EuclideanSpace.equiv (Fin 2) ℝ y, fun i _ ↦ hy i, by simp⟩
      · rintro ⟨u, hu, rfl⟩ i
        exact hu i (mem_univ i)
    rw [himg]
    exact hcube.image (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
  have hlip : TauCeti.HasLipschitzGrad 1 f g := by
    refine ⟨zero_le_one, fun y ↦ ?_, fun y z ↦ ?_⟩
    · have hbase := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (y - c)
      have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w - c)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y :=
        (hasFDerivAt_id y).sub_const c
      simpa [f, g, Function.comp_def] using hbase.comp y hsub
    · simp [g]
  have hf_conv : ConvexOn ℝ X f := by
    refine ⟨hX_conv, fun y _ z _ a b ha hb hab ↦ ?_⟩
    set u := y - c
    set w := z - c
    have hcomb : a • y + b • z - c = a • u + b • w := by
      calc a • y + b • z - c
          = a • y + b • z - (a + b) • c := by rw [hab, one_smul]
        _ = a • u + b • w := by dsimp only [u, w]; module
    change ‖a • y + b • z - c‖ ^ 2 / 2 ≤ a * (‖u‖ ^ 2 / 2) + b * (‖w‖ ^ 2 / 2)
    rw [hcomb, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
    have hsq : 0 ≤ a * b * ‖u - w‖ ^ 2 := by positivity
    have hexp : ‖u - w‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, w⟫ + ‖w‖ ^ 2 := norm_sub_sq_real u w
    rw [hexp] at hsq
    have hident :
        a * (‖u‖ ^ 2 / 2) + b * (‖w‖ ^ 2 / 2) -
          ((a * ‖u‖) ^ 2 + 2 * (a * (b * ⟪u, w⟫)) + (b * ‖w‖) ^ 2) / 2 =
        a * b * (‖u‖ ^ 2 - 2 * ⟪u, w⟫ + ‖w‖ ^ 2) / 2 := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]; ring
    linarith
  have hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ Real.sqrt 2 := by
    intro y hy z hz
    have hsq : ‖y - z‖ ^ 2 ≤ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : ‖(y - z) 0‖ ^ 2 ≤ 1 := by
        rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith [(hy 0).1, (hy 0).2, (hz 0).1, (hz 0).2]
      have h1 : ‖(y - z) 1‖ ^ 2 ≤ 1 := by
        rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith [(hy 1).1, (hy 1).2, (hz 1).1, (hz 1).2]
      linarith
    calc ‖y - z‖ = Real.sqrt (‖y - z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hsq
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hc_mem : c ∈ X := fun i ↦ by fin_cases i <;> simp [c] <;> norm_num
  have hfc_lt : f c < f 0 := by
    have hfc : f c = 0 := by simp [f]
    have hf0 : f 0 = 5 / 18 := by
      change ‖(0 : EuclideanSpace ℝ (Fin 2)) - c‖ ^ 2 / 2 = 5 / 18
      rw [zero_sub, norm_neg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [c]
      norm_num
    linarith
  have hδ_nn : ∀ i, 0 ≤ δ i := fun i ↦ div_nonneg hε.le (by positivity)
  obtain ⟨x, v, hx0, hfw⟩ :=
    exists_isInexactLineSearchFW_of_isCompact hX_conv hX_comp hlip.continuous.continuousOn g hδ_nn
      h0_mem
  have hsmooth := smooth_upper_bound_of_hasLipschitzGrad (X := X) hlip
  have hsupp := add_inner_le_of_convexOn hf_conv fun y _ ↦ hlip.hasFDerivAt y
  refine ⟨x, v, hf_conv, hX_comp, hlip, hdiam, hx0, hc_mem, hx0.symm ▸ hfc_lt, hfw,
    fun t ↦ sub_le_fwPrimalDualGap hX_conv hsupp hfw fwWeight_pos hc_mem t,
    fun t ↦ fwPrimalDualGap_fwWeight_lt hX_conv zero_lt_one (Real.sqrt_pos.2 two_pos)
      hdiam hsmooth hfw t,
    fun t ↦ ?_⟩
  have hrate := sub_le_of_adaptive_error hX_conv zero_le_one hdiam hsupp hsmooth hfw
    (fun _ ↦ le_rfl) hc_mem t
  have hsq2 : 2 * 1 * (Real.sqrt 2) ^ 2 = 4 := by
    rw [Real.sq_sqrt zero_le_two]
    norm_num
  rwa [hsq2] at hrate

end Witness

section SmoothnessErratumCounterexample

/-- **Counterexample to the printed swapped-point `L`-smoothness inequality.**
For the convex, `1`-smooth function `f(t) = t^2 / 2` on `X = [0, 1]` with `g(t) = t`, the standard
`L`-smoothness inequality `f y ≤ f x + ⟪g x, y - x⟫ + (L / 2) ‖y - x‖²` holds globally, whereas
the swapped expression `f y ≤ f x + ⟪g y, x - y⟫ + (L / 2) ‖x - y‖²` fails at `x = 0`, `y = 1`
(`1 / 2 ≤ -1 / 2` is false). -/
theorem smoothness_swapped_grad_counterexample :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let g : ℝ → ℝ := fun t ↦ t
    ConvexOn ℝ (Icc (0 : ℝ) 1) f ∧
      TauCeti.HasLipschitzGrad 1 f g ∧
      (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∧
      ¬ (f 1 ≤ f 0 + ⟪g 1, (0 : ℝ) - 1⟫ + (1 : ℝ) / 2 * ‖(0 : ℝ) - 1‖ ^ 2) := by
  intro f g
  have hlip : TauCeti.HasLipschitzGrad 1 f g := by
    simpa [f, g, Real.norm_eq_abs, sq_abs] using
      (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ))
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) f := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have hsq : 0 ≤ a * b * (x - y) ^ 2 := by positivity
    have h1 : a = 1 - b := by linarith
    rw [h1] at hsq ⊢
    nlinarith
  refine ⟨hconv, hlip, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ?_⟩
  simp only [f, g, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  norm_num

end SmoothnessErratumCounterexample

end Papers.«arxiv_2501_18775»

end
