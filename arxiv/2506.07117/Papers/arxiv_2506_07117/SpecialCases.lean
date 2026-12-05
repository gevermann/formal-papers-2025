module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Yu, Hongjin He, "A Triple-Bregman
   Balanced Primal-Dual Algorithm for Saddle Point Problems", arXiv:2506.07117 (v1),
   https://arxiv.org/abs/2506.07117. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2506.07117/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.WeightedProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Papers.arxiv_2506_07117.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Toy LP Example, First-Order Method Reductions, and Quadratic Optimization Saddle Points

This module formalizes the Section 3.1 two-variable linear programming benchmark, the Section 3.2
reductions of the Triple-Bregman Balanced Primal-Dual Algorithm (TBDA) to SPIDA, augmented
Lagrangian methods (ALM, linearized ALM, balanced ALM), and parallel multi-block splitting, and
the Section 5.1 quadratic optimization saddle-point construction from Jintao Yu and Hongjin He,
*"A Triple-Bregman Balanced Primal-Dual Algorithm for Saddle Point Problems"*
(`arXiv:2506.07117v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2506.07117».toyLPPrimalObj`, `Papers.«arxiv-2506.07117».toyLPPrimalOpt`,
  `Papers.«arxiv-2506.07117».toyLPDualOpt`, `Papers.«arxiv-2506.07117».isMinOn_toyLPPrimal_iff`,
  `Papers.«arxiv-2506.07117».isMaxOn_toyLPDual_iff`,
  `Papers.«arxiv-2506.07117».isSaddlePointOn_toyLP`,
  `Papers.«arxiv-2506.07117».isTBDAStep_toyLP_iff`: two-variable LP benchmark and closed-form TBDA.
- `Papers.«arxiv-2506.07117».isTBDAStep_spida_iff`, `Papers.«arxiv-2506.07117».linConstDualObj`,
  `Papers.«arxiv-2506.07117».isTBDAStep_linConst_iff`,
  `Papers.«arxiv-2506.07117».half_weightedNorm_adjoint_comp_sq`,
  `Papers.«arxiv-2506.07117».bregmanDivergence_half_norm_map_sq`,
  `Papers.«arxiv-2506.07117».bregmanDivergence_half_weightedNorm_adjoint_comp`,
  `Papers.«arxiv-2506.07117».isMinOn_dualSubproblemObj_linConst_euclid_iff`,
  `Papers.«arxiv-2506.07117».isMinOn_primalSubproblemObj_alm_iff`,
  `Papers.«arxiv-2506.07117».isTBDAStep_alm_iff`,
  `Papers.«arxiv-2506.07117».isMinOn_primalSubproblemObj_alm_augLagrangian_iff`,
  `Papers.«arxiv-2506.07117».isTBDAStep_alm_augLagrangian_iff`,
  `Papers.«arxiv-2506.07117».isTBDAStep_standard_alm_iff`,
  `Papers.«arxiv-2506.07117».isMinOn_primalSubproblemObj_lalm_iff`,
  `Papers.«arxiv-2506.07117».isTBDAStep_lalm_iff`: SPIDA, linearly constrained, ALM, and LALM.
- `Papers.«arxiv-2506.07117».balOp`, `Papers.«arxiv-2506.07117».isSelfAdjoint_balOp`,
  `Papers.«arxiv-2506.07117».le_inner_balOp_self`,
  `Papers.«arxiv-2506.07117».half_weightedNorm_balOp_sq`, `Papers.«arxiv-2506.07117».balOpEquiv`,
  `Papers.«arxiv-2506.07117».bregmanDivergence_balOp`,
  `Papers.«arxiv-2506.07117».isMinOn_dualSubproblemObj_balm_iff`,
  `Papers.«arxiv-2506.07117».isTBDAStep_balm_iff`: balancing operator `A A* + κ I` and BALM.
- `Papers.«arxiv-2506.07117».multiBlockDom`, `Papers.«arxiv-2506.07117».multiBlockObj`,
  `Papers.«arxiv-2506.07117».multiBlockOp`,
  `Papers.«arxiv-2506.07117».bregmanDivergence_multiBlock`,
  `Papers.«arxiv-2506.07117».isTBDAStep_multiBlock_iff`: separable multi-block splitting.
- `Papers.«arxiv-2506.07117».qpPrimalObj`,
  `Papers.«arxiv-2506.07117».isSaddlePointOn_qpConstruction`,
  `Papers.«arxiv-2506.07117».qpConstruction_saddlePoint_and_primalOptimal`: nonnegative QP KKT
  saddle point and primal optimality verification.

## Source correspondence

Read against `TBDA_0605.tex` (`arXiv:2506.07117v1`):
- Section 3.1 (`\eqref{Problem2}`, `\eqref{tbda-lp}`, `TBDA_0605.tex:282–301`): `toyLPPrimalObj`
  through `isTBDAStep_toyLP_iff`.
- Section 3.2 (`\label{Sec5}`, `\eqref{sdp-lcp}`–`\eqref{PD-Full-Jacobian}`,
  `TBDA_0605.tex:353–468`): `isTBDAStep_spida_iff` through `isTBDAStep_multiBlock_iff`.
- Section 5.1 (`\label{sec-qov}`, `\eqref{QO}`, `TBDA_0605.tex:1000–1013`): `qpPrimalObj`,
  `isSaddlePointOn_qpConstruction`, `qpConstruction_saddlePoint_and_primalOptimal`.
-/

public section

open Filter Set Optimization
open scoped BigOperators Gradient InnerProductSpace Topology

namespace Papers.arxiv_2506_07117

private lemma isMinOn_add_const_iff {α : Type*} {s : Set α} {h : α → ℝ} (c : ℝ) {xStar : α} :
    IsMinOn (fun x ↦ h x + c) s xStar ↔ IsMinOn h s xStar := by
  simp only [isMinOn_iff, add_le_add_iff_right]

private lemma hasFDerivAt_half_inner_symm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : H →L[ℝ] H} (hG : ∀ u v : H, ⟪G u, v⟫_ℝ = ⟪u, G v⟫_ℝ) (y₀ : H) :
    HasFDerivAt (fun y : H ↦ (1 / 2 : ℝ) * ⟪y, G y⟫_ℝ) (innerSL ℝ (G y₀)) y₀ := by
  refine (((hasFDerivAt_id y₀).inner ℝ G.hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext h; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_eq_mul, innerSL_apply_apply]
  rw [← hG y₀ h, real_inner_comm h (G y₀)]; ring

private lemma isMinOn_univ_symm_quad_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : H →L[ℝ] H} (hG : ∀ u v : H, ⟪G u, v⟫_ℝ = ⟪u, G v⟫_ℝ)
    {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) (hcoer : ∀ u : H, κ * ‖u‖ ^ 2 ≤ ⟪u, G u⟫_ℝ)
    {b w y_k yOpt yStar : H} (hgrad : b - w = τ • G (y_k - yOpt)) :
    IsMinOn (fun y : H ↦ ⟪b, y⟫_ℝ - ⟪w, y⟫_ℝ + τ * ((1 / 2 : ℝ) * ⟪y - y_k, G (y - y_k)⟫_ℝ))
      Set.univ yStar ↔ yStar = yOpt := by
  rw [isMinOn_iff]
  have hdiff : ∀ y : H,
      (⟪b, y⟫_ℝ - ⟪w, y⟫_ℝ + τ * ((1 / 2 : ℝ) * ⟪y - y_k, G (y - y_k)⟫_ℝ)) -
        (⟪b, yOpt⟫_ℝ - ⟪w, yOpt⟫_ℝ + τ * ((1 / 2 : ℝ) * ⟪yOpt - y_k, G (yOpt - y_k)⟫_ℝ)) =
        (τ / 2) * ⟪y - yOpt, G (y - yOpt)⟫_ℝ := fun y ↦ by
    have hlin : (⟪b, y⟫_ℝ - ⟪w, y⟫_ℝ) - (⟪b, yOpt⟫_ℝ - ⟪w, yOpt⟫_ℝ) =
        τ * ⟪G (y_k - yOpt), y - yOpt⟫_ℝ := by
      rw [← inner_sub_left, ← inner_sub_left, ← inner_sub_right, hgrad, inner_smul_left,
        RCLike.conj_to_real]
    have hsplit : y - y_k = (y - yOpt) + (yOpt - y_k) := by abel
    have hquad : ⟪y - y_k, G (y - y_k)⟫_ℝ - ⟪yOpt - y_k, G (yOpt - y_k)⟫_ℝ =
        ⟪y - yOpt, G (y - yOpt)⟫_ℝ - 2 * ⟪G (y_k - yOpt), y - yOpt⟫_ℝ := by
      rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right]
      have hc1 : ⟪y - yOpt, G (yOpt - y_k)⟫_ℝ = -⟪G (y_k - yOpt), y - yOpt⟫_ℝ := by
        rw [real_inner_comm, ← neg_sub y_k yOpt, map_neg, inner_neg_left]
      have hc2 : ⟪yOpt - y_k, G (y - yOpt)⟫_ℝ = -⟪G (y_k - yOpt), y - yOpt⟫_ℝ := by
        rw [← hG, ← neg_sub y_k yOpt, map_neg, inner_neg_left]
      linarith
    linear_combination hlin + (τ / 2) * hquad
  refine ⟨fun hmin ↦ ?_, fun hyStar y _ ↦ ?_⟩
  · have hsq : (τ / 2 * κ) * ‖yStar - yOpt‖ ^ 2 ≤ 0 := by
      linarith [hmin yOpt trivial, hdiff yStar,
        mul_le_mul_of_nonneg_left (hcoer (yStar - yOpt)) (half_pos hτ).le]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hsq (mul_pos (half_pos hτ) hκ)) (sq_nonneg _))))
  · rw [hyStar]; linarith [hdiff y, mul_le_mul_of_nonneg_left (hcoer (y - yOpt)) (half_pos hτ).le,
      mul_nonneg (half_pos hτ).le (mul_nonneg hκ.le (sq_nonneg ‖y - yOpt‖))]

/-! ### Two-variable linear programming benchmark -/

section ToyLP

/-- Primal linear objective `2 * x 0 + x 1` on `EuclideanSpace ℝ (Fin 2)`. -/
def toyLPPrimalObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 2 * x 0 + x 1
@[simp, grind =] theorem toyLPPrimalObj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    toyLPPrimalObj x = 2 * x 0 + x 1 := by rfl
/-- Nonnegative orthant `{x | 0 ≤ x 0 ∧ 0 ≤ x 1}` in `EuclideanSpace ℝ (Fin 2)`. -/
def toyLPPrimalDom : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
@[simp, grind =] theorem mem_toyLPPrimalDom_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ toyLPPrimalDom ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := Iff.rfl
/-- Primal feasible simplex `{x | x 0 + x 1 = 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1}` of the two-variable LP. -/
def toyLPFeasibleSet : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 + x 1 = 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1}
@[simp, grind =] theorem mem_toyLPFeasibleSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ toyLPFeasibleSet ↔ x 0 + x 1 = 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := Iff.rfl
/-- Dual feasible set `{y : ℝ | y ≤ 1 ∧ y ≤ 2}` of the two-variable LP. -/
def toyLPDualFeasibleSet : Set ℝ := {y | y ≤ 1 ∧ y ≤ 2}
@[simp, grind =] theorem mem_toyLPDualFeasibleSet_iff {y : ℝ} :
    y ∈ toyLPDualFeasibleSet ↔ y ≤ 1 ∧ y ≤ 2 := Iff.rfl
/-- Linear coupling operator `A_lp x = -(x 0 + x 1)` for the saddle-point LP representation. -/
noncomputable def toyLPOp : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  -(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 + PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1)
@[simp, grind =] theorem toyLPOp_apply (x : EuclideanSpace ℝ (Fin 2)) :
    toyLPOp x = -(x 0 + x 1) := by rfl
/-- Linear dual penalty `g_lp y = -y` for the saddle-point LP representation. -/
def toyLPDualPen (y : ℝ) : ℝ := -y
@[simp, grind =] theorem toyLPDualPen_apply (y : ℝ) : toyLPDualPen y = -y := by rfl
/-- Optimal primal vertex `xStar = !₂[0, 1]` of the two-variable LP. -/
noncomputable def toyLPPrimalOpt : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
@[simp, grind =] theorem toyLPPrimalOpt_zero : toyLPPrimalOpt 0 = 0 := by rfl
@[simp, grind =] theorem toyLPPrimalOpt_one : toyLPPrimalOpt 1 = 1 := by rfl
/-- Optimal dual scalar `yStar = 1` of the two-variable LP. -/
def toyLPDualOpt : ℝ := 1
theorem toyLPDualOpt_def : toyLPDualOpt = 1 := by rfl

/-- Feasibility and optimal objective value `1` of `toyLPPrimalOpt`. -/
theorem toyLPPrimalOpt_mem_and_val :
    toyLPPrimalOpt ∈ toyLPFeasibleSet ∧ toyLPPrimalObj toyLPPrimalOpt = 1 := by
  simp [toyLPFeasibleSet, toyLPPrimalObj]

/-- Strict optimality: every `x ∈ toyLPFeasibleSet` with `x ≠ toyLPPrimalOpt` satisfies
`1 < toyLPPrimalObj x`. -/
theorem toyLPPrimalObj_gt_one_of_ne {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ toyLPFeasibleSet)
    (hne : x ≠ toyLPPrimalOpt) : 1 < toyLPPrimalObj x := by
  rcases hx with ⟨hsum, hx0, _⟩; rw [toyLPPrimalObj_apply]; by_contra hle; push Not at hle
  have hx0_eq : x 0 = 0 := by linarith
  have hx1_eq : x 1 = 1 := by linarith
  exact hne (PiLp.ext fun i ↦ by fin_cases i <;> simp [hx0_eq, hx1_eq])

/-- Unique primal optimality characterization on `toyLPFeasibleSet`. -/
theorem isMinOn_toyLPPrimal_iff {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ toyLPFeasibleSet) :
    IsMinOn toyLPPrimalObj toyLPFeasibleSet x ↔ x = toyLPPrimalOpt := by
  rw [isMinOn_iff]; refine ⟨fun hmin ↦ ?_, fun h y ⟨hsum, hy0, _⟩ ↦ ?_⟩
  · by_contra hne; linarith [toyLPPrimalObj_gt_one_of_ne hx hne,
      hmin toyLPPrimalOpt toyLPPrimalOpt_mem_and_val.1, toyLPPrimalOpt_mem_and_val.2]
  · rw [h, toyLPPrimalOpt_mem_and_val.2, toyLPPrimalObj_apply]; linarith

/-- Unique dual optimality characterization on `toyLPDualFeasibleSet`. -/
theorem isMaxOn_toyLPDual_iff {y : ℝ} (hy : y ∈ toyLPDualFeasibleSet) :
    IsMaxOn id toyLPDualFeasibleSet y ↔ y = toyLPDualOpt := by
  rw [isMaxOn_iff, toyLPDualOpt_def]; refine ⟨fun hmax ↦ ?_, fun h z hz ↦ h ▸ hz.1⟩
  have h1 : (1 : ℝ) ≤ id y := hmax 1 (by simp [toyLPDualFeasibleSet])
  dsimp only [id] at h1; linarith [hy.1]

/-- `(!₂[0, 1], 1)` is a saddle point on `toyLPPrimalDom × Set.univ`. -/
theorem isSaddlePointOn_toyLP :
    IsSaddlePointOn toyLPPrimalDom Set.univ
      (saddleLagrangian toyLPPrimalObj toyLPDualPen toyLPOp) toyLPPrimalOpt toyLPDualOpt := by
  rintro x ⟨hx0, _⟩ y _
  simp only [saddleLagrangian_apply, toyLPPrimalObj_apply, toyLPOp_apply, toyLPDualPen_apply,
    toyLPPrimalOpt_zero, toyLPPrimalOpt_one, toyLPDualOpt_def, RCLike.inner_apply,
    RCLike.conj_to_real]; linarith

private lemma scalar_relu_quad_bound {γ b y u₀ u : ℝ} (hγ : 0 < γ) (hu : 0 ≤ u) :
    let m := max (-(b / γ) + (1 / γ) * y + u₀) 0
    (γ / 2) * (u - m) ^ 2 ≤
      ((b - y) * u + (γ / 2) * (u - u₀) ^ 2) - ((b - y) * m + (γ / 2) * (m - u₀) ^ 2) := by
  intro m; set c : ℝ := -(b / γ) + (1 / γ) * y + u₀
  have hby : b - y = γ * (u₀ - c) := by dsimp [c]; field_simp [hγ.ne']; ring
  have hq : ((b - y) * u + (γ / 2) * (u - u₀) ^ 2) - ((b - y) * m + (γ / 2) * (m - u₀) ^ 2) =
      (γ / 2) * ((u - c) ^ 2 - (m - c) ^ 2) := by rw [hby]; ring
  have h1d : (u - m) ^ 2 ≤ (u - c) ^ 2 - (m - c) ^ 2 := by
    change (u - max c 0) ^ 2 ≤ (u - c) ^ 2 - (max c 0 - c) ^ 2
    rcases le_total 0 c with hc | hc
    · rw [max_eq_left hc]; linarith
    · rw [max_eq_right hc]; nlinarith
  linarith [mul_le_mul_of_nonneg_left h1d (half_pos hγ).le]
private lemma scalar_relu_eq_of_le {γ b y u₀ u : ℝ} (hγ : 0 < γ) (hu : 0 ≤ u)
    (hle : (b - y) * u + (γ / 2) * (u - u₀) ^ 2 ≤ (b - y) * max (-(b / γ) + (1 / γ) * y + u₀) 0 +
      (γ / 2) * (max (-(b / γ) + (1 / γ) * y + u₀) 0 - u₀) ^ 2) :
    u = max (-(b / γ) + (1 / γ) * y + u₀) 0 := by
  have hb : (γ / 2) * (u - max (-(b / γ) + (1 / γ) * y + u₀) 0) ^ 2 ≤ 0 := by
    linarith [scalar_relu_quad_bound (b := b) (y := y) (u₀ := u₀) hγ hu]
  linarith [sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hb (half_pos hγ)) (sq_nonneg _))]
private lemma isMinOn_univ_scalar_quad_iff {γ a y₀ yStar : ℝ} (hγ : 0 < γ) :
    IsMinOn (fun y : ℝ ↦ a * y + (γ / 2) * (y - y₀) ^ 2) Set.univ yStar ↔
      yStar = y₀ - (1 / γ) * a := by
  rw [isMinOn_iff]; set c : ℝ := y₀ - (1 / γ) * a
  have ha : a = γ * (y₀ - c) := by dsimp [c]; field_simp [hγ.ne']; ring
  have hd : ∀ y : ℝ, (a * y + (γ / 2) * (y - y₀) ^ 2) - (a * c + (γ / 2) * (c - y₀) ^ 2) =
      (γ / 2) * (y - c) ^ 2 := fun y ↦ by rw [ha]; ring
  refine ⟨fun hmin ↦ ?_, fun h y _ ↦ ?_⟩
  · have hsq : (γ / 2) * (yStar - c) ^ 2 ≤ 0 := by linarith [hmin c trivial, hd yStar]
    linarith [sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hsq (half_pos hγ)) (sq_nonneg _))]
  · rw [h]; linarith [hd y, mul_nonneg (half_pos hγ).le (sq_nonneg (y - c))]

/-- Equivalence of a single Euclidean-kernel TBDA step on the two-variable LP (`σ = 1`,
`μ = τ = γ > 0`) with the closed-form scalar and coordinatewise ReLU iteration. -/
theorem isTBDAStep_toyLP_iff {γ : ℝ} (hγ : 0 < γ) {x_k : EuclideanSpace ℝ (Fin 2)}
    {y_k yTilde_next : ℝ} {x_next xBar_next : EuclideanSpace ℝ (Fin 2)} {y_next : ℝ} :
    IsTBDAStep toyLPPrimalDom Set.univ toyLPPrimalObj toyLPDualPen toyLPOp
      (fun z : ℝ ↦ (1 / 2) * ‖z‖ ^ 2) (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2) * ‖z‖ ^ 2)
      (fun z : ℝ ↦ (1 / 2) * ‖z‖ ^ 2) 1 γ γ γ x_k y_k yTilde_next x_next xBar_next y_next ↔
      yTilde_next = y_k - (1 / γ) * (x_k 0 + x_k 1 - 1) ∧
        x_next 0 = max (-(2 / γ) + (1 / γ) * yTilde_next + x_k 0) 0 ∧
        x_next 1 = max (-(1 / γ) + (1 / γ) * yTilde_next + x_k 1) 0 ∧
        xBar_next 0 = 2 * x_next 0 - x_k 0 ∧ xBar_next 1 = 2 * x_next 1 - x_k 1 ∧
        y_next = y_k - (1 / γ) * (xBar_next 0 + xBar_next 1 - 1) := by
  have hdual_eq : ∀ xA : EuclideanSpace ℝ (Fin 2),
      dualSubproblemObj toyLPDualPen toyLPOp (fun z : ℝ ↦ (1 / 2) * ‖z‖ ^ 2) γ xA y_k =
        fun y : ℝ ↦ (xA 0 + xA 1 - 1) * y + (γ / 2) * (y - y_k) ^ 2 := fun xA ↦ by
    ext y; rw [dualSubproblemObj_apply, toyLPDualPen_apply, toyLPOp_apply,
      bregmanDivergence_half_norm_sq]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, Real.norm_eq_abs, sq_abs]; ring
  have hprim_eq : primalSubproblemObj toyLPPrimalObj toyLPOp
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2) * ‖z‖ ^ 2) γ yTilde_next x_k =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((2 - yTilde_next) * x 0 + (γ / 2) * (x 0 - x_k 0) ^ 2) +
          ((1 - yTilde_next) * x 1 + (γ / 2) * (x 1 - x_k 1) ^ 2) := by
    ext x; rw [primalSubproblemObj_apply, toyLPPrimalObj_apply, toyLPOp_apply,
      bregmanDivergence_half_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, PiLp.sub_apply]; ring
  have hxbar_iff : xBar_next = x_next + (1 : ℝ) • (x_next - x_k) ↔
      xBar_next 0 = 2 * x_next 0 - x_k 0 ∧ xBar_next 1 = 2 * x_next 1 - x_k 1 := by
    refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ PiLp.ext fun i ↦ ?_⟩
    · rw [h]; simp only [one_smul, PiLp.add_apply, PiLp.sub_apply]; constructor <;> ring
    · fin_cases i <;>
        (simp only [Fin.zero_eta, Fin.mk_one, one_smul, PiLp.add_apply, PiLp.sub_apply]; linarith)
  set m₀ : ℝ := max (-(2 / γ) + (1 / γ) * yTilde_next + x_k 0) 0
  set m₁ : ℝ := max (-(1 / γ) + (1 / γ) * yTilde_next + x_k 1) 0
  rw [isTBDAStep_iff, hdual_eq x_k, hdual_eq xBar_next, hprim_eq,
    isMinOn_univ_scalar_quad_iff hγ, isMinOn_univ_scalar_quad_iff hγ, hxbar_iff]
  constructor
  · rintro ⟨_, hyt, ⟨hx0, hx1⟩, hxmin, ⟨hxb0, hxb1⟩, _, hy⟩; rw [isMinOn_iff] at hxmin
    have hle0 := hxmin !₂[m₀, x_next 1] ⟨le_max_right _ _, hx1⟩
    have hle1 := hxmin !₂[x_next 0, m₁] ⟨hx0, le_max_right _ _⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle0 hle1
    exact ⟨hyt, scalar_relu_eq_of_le hγ hx0 (by linarith),
      scalar_relu_eq_of_le hγ hx1 (by linarith), hxb0, hxb1, hy⟩
  · rintro ⟨hyt, hxn0, hxn1, hxb0, hxb1, hy⟩
    refine ⟨trivial, hyt, ⟨hxn0 ▸ le_max_right _ _, hxn1 ▸ le_max_right _ _⟩, ?_, ⟨hxb0, hxb1⟩,
      trivial, hy⟩
    rw [isMinOn_iff]; rintro w ⟨hw0, hw1⟩; rw [hxn0, hxn1]
    linarith [scalar_relu_quad_bound (b := 2) (y := yTilde_next) (u₀ := x_k 0) hγ hw0,
      scalar_relu_quad_bound (b := 1) (y := yTilde_next) (u₀ := x_k 1) hγ hw1,
      mul_nonneg (half_pos hγ).le (sq_nonneg (w 0 - m₀)),
      mul_nonneg (half_pos hγ).le (sq_nonneg (w 1 - m₁))]

end ToyLP

/-! ### SPIDA, linearly constrained problems, and ALM reduction -/

section ALM

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Removing extrapolation (`σ = 0`) and matching dual kernels (`φ₂ = φ`) reduces `IsTBDAStep` to
SPIDA with `xBar_next = x_next`. -/
theorem isTBDAStep_spida_iff {X : Set E} {Y : Set F} {f : E → ℝ} {g : F → ℝ} {A : E →L[ℝ] F}
    {φ : F → ℝ} {ψ : E → ℝ} {γ μ τ : ℝ} {x_k : E} {y_k yTilde_next : F}
    {x_next xBar_next : E} {y_next : F} :
    IsTBDAStep X Y f g A φ ψ φ 0 γ μ τ x_k y_k yTilde_next x_next xBar_next y_next ↔
      yTilde_next ∈ Y ∧ IsMinOn (dualSubproblemObj g A φ γ x_k y_k) Y yTilde_next ∧
        x_next ∈ X ∧ IsMinOn (primalSubproblemObj f A ψ μ yTilde_next x_k) X x_next ∧
        xBar_next = x_next ∧ y_next ∈ Y ∧
        IsMinOn (dualSubproblemObj g A φ τ x_next y_k) Y y_next := by
  rw [isTBDAStep_iff, zero_smul, add_zero]
  exact ⟨fun ⟨h1, h2, h3, h4, rfl, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, rfl, h6, h7⟩,
    fun ⟨h1, h2, h3, h4, rfl, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, rfl, h6, h7⟩⟩

/-- Linear dual functional `g y := ⟪b, y⟫_ℝ` associated with a linear constraint `A x = b`. -/
def linConstDualObj (b y : F) : ℝ := ⟪b, y⟫_ℝ
theorem linConstDualObj_def (b : F) : linConstDualObj b = fun y ↦ ⟪b, y⟫_ℝ := by rfl
@[simp, grind =] theorem linConstDualObj_apply (b y : F) : linConstDualObj b y = ⟪b, y⟫_ℝ := by rfl

/-- Saddle-point Lagrangian `f x + ⟪A x - b, y⟫_ℝ` for linearly constrained convex optimization. -/
theorem saddleLagrangian_linConstDualObj (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (x : E) (y : F) :
    saddleLagrangian f (linConstDualObj b) A x y = f x + ⟪A x - b, y⟫_ℝ := by
  rw [saddleLagrangian_apply, linConstDualObj_apply, inner_sub_left]; ring

/-- Specialization of `IsTBDAStep` to linearly constrained problems (`Y = Set.univ`,
`g = linConstDualObj b`). -/
theorem isTBDAStep_linConst_iff {X : Set E} {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {φ : F → ℝ}
    {ψ : E → ℝ} {φ₂ : F → ℝ} {σ γ μ τ : ℝ} {x_k : E} {y_k yTilde_next : F}
    {x_next xBar_next : E} {y_next : F} :
    IsTBDAStep X Set.univ f (linConstDualObj b) A φ ψ φ₂ σ γ μ τ
      x_k y_k yTilde_next x_next xBar_next y_next ↔
      IsMinOn (fun y ↦ ⟪b, y⟫_ℝ - ⟪A x_k, y⟫_ℝ + γ * bregmanDivergence φ y y_k)
          Set.univ yTilde_next ∧
        x_next ∈ X ∧ IsMinOn (primalSubproblemObj f A ψ μ yTilde_next x_k) X x_next ∧
        xBar_next = x_next + σ • (x_next - x_k) ∧
        IsMinOn (fun y ↦ ⟪b, y⟫_ℝ - ⟪A xBar_next, y⟫_ℝ + τ * bregmanDivergence φ₂ y y_k)
          Set.univ y_next := by
  rw [isTBDAStep_iff, dualSubproblemObj_def, dualSubproblemObj_def, linConstDualObj_def]
  simp only [mem_univ, true_and]

/-- Bregman divergence of `x ↦ (1 / 2) * ‖A x‖ ^ 2` equals `(1 / 2) * ‖A (x - x_k)‖ ^ 2`. -/
theorem bregmanDivergence_half_norm_map_sq (A : E →L[ℝ] F) (x x_k : E) :
    bregmanDivergence (fun z : E ↦ (1 / 2 : ℝ) * ‖A z‖ ^ 2) x x_k =
      (1 / 2 : ℝ) * ‖A (x - x_k)‖ ^ 2 := by
  have hf : HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖A z‖ ^ 2) ((innerSL ℝ (A x_k)).comp A) x_k :=
    (hasFDerivAt_half_norm_sq (A x_k)).comp x_k A.hasFDerivAt
  rw [hf.bregmanDivergence_eq, ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_sub,
    inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm (A x_k)]
  ring

/-- Unique global minimizer `yStar = y_k + (1 / γ) • (A xAnchor - b)` of the unconstrained
Euclidean dual subproblem for linear constraints (`γ > 0`). -/
theorem isMinOn_dualSubproblemObj_linConst_euclid_iff {A : E →L[ℝ] F} {b : F} {γ : ℝ}
    (hγ : 0 < γ) {xAnchor : E} {y_k yStar : F} :
    IsMinOn (dualSubproblemObj (linConstDualObj b) A (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      γ xAnchor y_k) Set.univ yStar ↔ yStar = y_k + (1 / γ) • (A xAnchor - b) := by
  have heq : dualSubproblemObj (linConstDualObj b) A (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      γ xAnchor y_k = fun y : F ↦ ⟪b, y⟫_ℝ - ⟪A xAnchor, y⟫_ℝ +
        γ * ((1 / 2 : ℝ) * ⟪y - y_k, ContinuousLinearMap.id ℝ F (y - y_k)⟫_ℝ) := funext fun y ↦ by
    rw [dualSubproblemObj_apply, linConstDualObj_apply, bregmanDivergence_half_norm_sq,
      ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  rw [heq]; refine isMinOn_univ_symm_quad_iff (fun _ _ ↦ rfl) zero_lt_one hγ (fun _ ↦ by simp) ?_
  rw [ContinuousLinearMap.id_apply, sub_add_eq_sub_sub, sub_self, zero_sub, smul_neg, smul_smul,
    mul_one_div_cancel hγ.ne', one_smul, neg_sub]

/-- On complete Hilbert spaces, `(1 / 2) * ‖x‖_{A* A}^2 = (1 / 2) * ‖A x‖ ^ 2`. -/
theorem half_weightedNorm_adjoint_comp_sq [CompleteSpace E] [CompleteSpace F]
    (A : E →L[ℝ] F) (x : E) :
    (1 / 2 : ℝ) * (A.adjoint.comp A).weightedNorm x ^ 2 = (1 / 2 : ℝ) * ‖A x‖ ^ 2 := by
  have hinner : (A.adjoint.comp A).weightedNormSq x = ‖A x‖ ^ 2 := by
    rw [ContinuousLinearMap.weightedNormSq_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [ContinuousLinearMap.sq_weightedNorm (hinner ▸ sq_nonneg (‖A x‖)), hinner]

/-- Bregman divergence of `x ↦ (1 / 2) * ‖x‖_{A* A}^2` equals `(1 / 2) * ‖A (x - x_k)‖ ^ 2`. -/
theorem bregmanDivergence_half_weightedNorm_adjoint_comp [CompleteSpace E] [CompleteSpace F]
    (A : E →L[ℝ] F) (x x_k : E) :
    bregmanDivergence (fun z : E ↦ (1 / 2 : ℝ) * (A.adjoint.comp A).weightedNorm z ^ 2) x x_k =
      (1 / 2 : ℝ) * ‖A (x - x_k)‖ ^ 2 := by
  have heq : (fun z : E ↦ (1 / 2 : ℝ) * (A.adjoint.comp A).weightedNorm z ^ 2) =
      fun z : E ↦ (1 / 2 : ℝ) * ‖A z‖ ^ 2 :=
    funext (half_weightedNorm_adjoint_comp_sq A)
  rw [heq, bregmanDivergence_half_norm_map_sq]

/-- With `ψ x = (1 / 2) * ‖x‖_{A* A}^2` and `μ ≠ 0`, the TBDA primal subproblem is equivalent to
minimizing `x ↦ f x + (μ / 2) * ‖A x - A x_k + (1 / μ) • yTilde_next‖ ^ 2` over `X`. -/
theorem isMinOn_primalSubproblemObj_alm_iff [CompleteSpace E] [CompleteSpace F] {X : Set E}
    {f : E → ℝ} {A : E →L[ℝ] F} {μ : ℝ} (hμ : μ ≠ 0) {yTilde_next : F} {x_k x_next : E} :
    IsMinOn (primalSubproblemObj f A
        (fun z : E ↦ (1 / 2 : ℝ) * (A.adjoint.comp A).weightedNorm z ^ 2) μ yTilde_next x_k)
        X x_next ↔
      IsMinOn (fun x : E ↦ f x + (μ / 2) * ‖A x - A x_k + (1 / μ) • yTilde_next‖ ^ 2) X x_next := by
  have heq : (fun x : E ↦ f x + (μ / 2) * ‖A x - A x_k + (1 / μ) • yTilde_next‖ ^ 2) =
      fun x : E ↦ primalSubproblemObj f A
          (fun z : E ↦ (1 / 2 : ℝ) * (A.adjoint.comp A).weightedNorm z ^ 2) μ yTilde_next x_k x +
        ((1 / (2 * μ)) * ‖yTilde_next‖ ^ 2 - ⟪A x_k, yTilde_next⟫_ℝ) := funext fun x ↦ by
    rw [primalSubproblemObj_apply, bregmanDivergence_half_weightedNorm_adjoint_comp, map_sub,
      norm_add_sq_real, inner_smul_right, inner_sub_left, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    field_simp [hμ]; ring
  rw [heq, isMinOn_add_const_iff]

/-- ALM-type characterization of `IsTBDAStep` (`γ, μ, τ > 0`) with closed-form `y`-updates and
quadratic-penalty `x`-subproblem. -/
theorem isTBDAStep_alm_iff [CompleteSpace E] [CompleteSpace F] {X : Set E} {f : E → ℝ}
    {A : E →L[ℝ] F} {b : F} {σ γ μ τ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (hτ : 0 < τ) {x_k : E}
    {y_k yTilde_next : F} {x_next xBar_next : E} {y_next : F} :
    IsTBDAStep X Set.univ f (linConstDualObj b) A (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (fun x : E ↦ (1 / 2 : ℝ) * (A.adjoint.comp A).weightedNorm x ^ 2)
      (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) σ γ μ τ x_k y_k yTilde_next x_next xBar_next y_next ↔
      yTilde_next = y_k + (1 / γ) • (A x_k - b) ∧ x_next ∈ X ∧
        IsMinOn (fun x : E ↦ f x + (μ / 2) * ‖A x - A x_k + (1 / μ) • yTilde_next‖ ^ 2) X x_next ∧
        xBar_next = x_next + σ • (x_next - x_k) ∧ y_next = y_k + (1 / τ) • (A xBar_next - b) := by
  rw [isTBDAStep_iff, isMinOn_dualSubproblemObj_linConst_euclid_iff hγ,
    isMinOn_primalSubproblemObj_alm_iff hμ.ne', isMinOn_dualSubproblemObj_linConst_euclid_iff hτ]
  simp only [mem_univ, true_and]

/-- Setting `μ = 1 / γ` (`γ > 0`) and substituting `yTilde_next = y_k + (1 / γ) • (A x_k - b)`
yields the augmented Lagrangian subproblem `x ↦ f x + (1 / (2 * γ)) * ‖A x - b + γ • y_k‖ ^ 2`. -/
theorem isMinOn_primalSubproblemObj_alm_augLagrangian_iff [CompleteSpace E] [CompleteSpace F]
    {X : Set E} {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {γ : ℝ} (hγ : 0 < γ) {y_k : F}
    {x_k x_next : E} :
    IsMinOn (primalSubproblemObj f A
        (fun z : E ↦ (1 / 2 : ℝ) * (A.adjoint.comp A).weightedNorm z ^ 2) (1 / γ)
        (y_k + (1 / γ) • (A x_k - b)) x_k) X x_next ↔
      IsMinOn (fun x : E ↦ f x + (1 / (2 * γ)) * ‖A x - b + γ • y_k‖ ^ 2) X x_next := by
  rw [isMinOn_primalSubproblemObj_alm_iff (one_div_ne_zero hγ.ne')]
  have heq : (fun x : E ↦
      f x + ((1 / γ) / 2) * ‖A x - A x_k + (1 / (1 / γ)) • (y_k + (1 / γ) • (A x_k - b))‖ ^ 2) =
      fun x : E ↦ f x + (1 / (2 * γ)) * ‖A x - b + γ • y_k‖ ^ 2 := funext fun x ↦ by
    have hvec : A x - A x_k + (1 / (1 / γ)) • (y_k + (1 / γ) • (A x_k - b)) =
        A x - b + γ • y_k := by
      rw [one_div_one_div, smul_add, smul_smul, mul_one_div_cancel hγ.ne', one_smul]; abel
    rw [hvec]; ring
  rw [heq]

/-- Augmented Lagrangian form of `IsTBDAStep` at `μ = 1 / γ` (`γ, τ > 0`). -/
theorem isTBDAStep_alm_augLagrangian_iff [CompleteSpace E] [CompleteSpace F] {X : Set E}
    {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {σ γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) {x_k : E}
    {y_k yTilde_next : F} {x_next xBar_next : E} {y_next : F} :
    IsTBDAStep X Set.univ f (linConstDualObj b) A (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (fun x : E ↦ (1 / 2 : ℝ) * (A.adjoint.comp A).weightedNorm x ^ 2)
      (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      σ γ (1 / γ) τ x_k y_k yTilde_next x_next xBar_next y_next ↔
      yTilde_next = y_k + (1 / γ) • (A x_k - b) ∧ x_next ∈ X ∧
        IsMinOn (fun x : E ↦ f x + (1 / (2 * γ)) * ‖A x - b + γ • y_k‖ ^ 2) X x_next ∧
        xBar_next = x_next + σ • (x_next - x_k) ∧ y_next = y_k + (1 / τ) • (A xBar_next - b) := by
  rw [isTBDAStep_iff, isMinOn_dualSubproblemObj_linConst_euclid_iff hγ,
    isMinOn_dualSubproblemObj_linConst_euclid_iff hτ]; simp only [mem_univ, true_and]
  constructor
  · rintro ⟨rfl, hxX, hxm, hxb, hy⟩
    exact ⟨rfl, hxX, (isMinOn_primalSubproblemObj_alm_augLagrangian_iff hγ).mp hxm, hxb, hy⟩
  · rintro ⟨rfl, hxX, hxm, hxb, hy⟩
    exact ⟨rfl, hxX, (isMinOn_primalSubproblemObj_alm_augLagrangian_iff hγ).mpr hxm, hxb, hy⟩

/-- Taking `μ = 1 / γ`, `τ = γ`, and `σ = 0` (`γ > 0`) recovers standard ALM. -/
theorem isTBDAStep_standard_alm_iff [CompleteSpace E] [CompleteSpace F] {X : Set E} {f : E → ℝ}
    {A : E →L[ℝ] F} {b : F} {γ : ℝ} (hγ : 0 < γ) {x_k : E} {y_k yTilde_next : F}
    {x_next xBar_next : E} {y_next : F} :
    IsTBDAStep X Set.univ f (linConstDualObj b) A (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (fun x : E ↦ (1 / 2 : ℝ) * (A.adjoint.comp A).weightedNorm x ^ 2)
      (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      0 γ (1 / γ) γ x_k y_k yTilde_next x_next xBar_next y_next ↔
      yTilde_next = y_k + (1 / γ) • (A x_k - b) ∧ x_next ∈ X ∧
        IsMinOn (fun x : E ↦ f x + (1 / (2 * γ)) * ‖A x - b + γ • y_k‖ ^ 2) X x_next ∧
        xBar_next = x_next ∧ y_next = y_k + (1 / γ) • (A x_next - b) := by
  rw [isTBDAStep_alm_augLagrangian_iff hγ hγ, zero_smul, add_zero]
  exact ⟨fun ⟨hyt, hxX, hxmin, rfl, hy⟩ ↦ ⟨hyt, hxX, hxmin, rfl, hy⟩,
    fun ⟨hyt, hxX, hxmin, rfl, hy⟩ ↦ ⟨hyt, hxX, hxmin, rfl, hy⟩⟩

end ALM

/-! ### Linearized ALM and Balanced ALM reductions -/

section LALMAndBALM

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- With Euclidean primal kernel `ψ x = (1 / 2) * ‖x‖ ^ 2` and `μ ≠ 0`, the TBDA primal subproblem
is equivalent to minimizing `x ↦ f x + (μ / 2) * ‖x - x_k + (1 / μ) • A.adjoint yTilde_next‖ ^ 2`
over `X`. -/
theorem isMinOn_primalSubproblemObj_lalm_iff {X : Set E} {f : E → ℝ} {A : E →L[ℝ] F} {μ : ℝ}
    (hμ : μ ≠ 0) {yTilde_next : F} {x_k x_next : E} :
    IsMinOn (primalSubproblemObj f A (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) μ yTilde_next x_k)
        X x_next ↔
      IsMinOn (fun x : E ↦ f x + (μ / 2) * ‖x - x_k + (1 / μ) • A.adjoint yTilde_next‖ ^ 2)
        X x_next := by
  have heq : (fun x : E ↦ f x + (μ / 2) * ‖x - x_k + (1 / μ) • A.adjoint yTilde_next‖ ^ 2) =
      fun x : E ↦ primalSubproblemObj f A (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) μ yTilde_next x_k x +
        ((1 / (2 * μ)) * ‖A.adjoint yTilde_next‖ ^ 2 - ⟪x_k, A.adjoint yTilde_next⟫_ℝ) := by
    ext x; rw [primalSubproblemObj_apply, bregmanDivergence_half_norm_sq, norm_add_sq_real,
      inner_smul_right, inner_sub_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [ContinuousLinearMap.adjoint_inner_right]; field_simp [hμ]; ring
  rw [heq, isMinOn_add_const_iff]

/-- Linearized ALM characterization of `IsTBDAStep` (`γ, μ, τ > 0`), recovering standard
linearized ALM when `τ = γ` and `σ = 0`. -/
theorem isTBDAStep_lalm_iff {X : Set E} {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {σ γ μ τ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hτ : 0 < τ) {x_k : E} {y_k yTilde_next : F}
    {x_next xBar_next : E} {y_next : F} :
    IsTBDAStep X Set.univ f (linConstDualObj b) A (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      σ γ μ τ x_k y_k yTilde_next x_next xBar_next y_next ↔
      yTilde_next = y_k + (1 / γ) • (A x_k - b) ∧ x_next ∈ X ∧
        IsMinOn (fun x : E ↦ f x + (μ / 2) * ‖x - x_k + (1 / μ) • A.adjoint yTilde_next‖ ^ 2)
          X x_next ∧
        xBar_next = x_next + σ • (x_next - x_k) ∧ y_next = y_k + (1 / τ) • (A xBar_next - b) := by
  rw [isTBDAStep_iff, isMinOn_dualSubproblemObj_linConst_euclid_iff hγ,
    isMinOn_primalSubproblemObj_lalm_iff hμ.ne', isMinOn_dualSubproblemObj_linConst_euclid_iff hτ]
  simp only [mem_univ, true_and]

/-- Dual balancing operator `balOp A κ := A ∘L A.adjoint + κ • id` on `F`. -/
noncomputable def balOp (A : E →L[ℝ] F) (κ : ℝ) : F →L[ℝ] F :=
  A.comp A.adjoint + κ • ContinuousLinearMap.id ℝ F
@[simp, grind =] theorem balOp_apply (A : E →L[ℝ] F) (κ : ℝ) (y : F) :
    balOp A κ y = A (A.adjoint y) + κ • y := by rfl

private lemma inner_balOp_left (A : E →L[ℝ] F) (κ : ℝ) (u v : F) :
    ⟪balOp A κ u, v⟫_ℝ = ⟪u, balOp A κ v⟫_ℝ := by
  rw [balOp_apply, balOp_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, ← ContinuousLinearMap.adjoint_inner_right A (A.adjoint u) v,
    ← ContinuousLinearMap.adjoint_inner_left A (A.adjoint v) u]

/-- Self-adjointness of `balOp A κ` on `F`. -/
theorem isSelfAdjoint_balOp (A : E →L[ℝ] F) (κ : ℝ) : IsSelfAdjoint (balOp A κ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v; simp only [ContinuousLinearMap.coe_coe]; exact inner_balOp_left A κ u v

/-- Lower bound (`κ`-coercivity when `κ > 0`): `κ * ‖y‖ ^ 2 ≤ ⟪y, balOp A κ y⟫_ℝ`. -/
theorem le_inner_balOp_self (A : E →L[ℝ] F) (κ : ℝ) (y : F) :
    κ * ‖y‖ ^ 2 ≤ ⟪y, balOp A κ y⟫_ℝ := by
  rw [balOp_apply, inner_add_right, inner_smul_right,
    ← ContinuousLinearMap.adjoint_inner_left A (A.adjoint y) y,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; linarith [sq_nonneg ‖A.adjoint y‖]

/-- For `0 ≤ κ`, `(1 / 2) * ‖y‖_{balOp A κ}^2 = (1 / 2) * ⟪y, balOp A κ y⟫_ℝ`. -/
theorem half_weightedNorm_balOp_sq (A : E →L[ℝ] F) {κ : ℝ} (hκ : 0 ≤ κ) (y : F) :
    (1 / 2 : ℝ) * (balOp A κ).weightedNorm y ^ 2 = (1 / 2 : ℝ) * ⟪y, balOp A κ y⟫_ℝ := by
  rw [ContinuousLinearMap.sq_weightedNorm
    ((mul_nonneg hκ (sq_nonneg ‖y‖)).trans (le_inner_balOp_self A κ y)),
    ContinuousLinearMap.weightedNormSq_def]

/-- For `κ > 0`, `balOp A κ = A A* + κ I` is invertible as `F ≃L[ℝ] F` via Lax–Milgram. -/
noncomputable def balOpEquiv (A : E →L[ℝ] F) {κ : ℝ} (hκ : 0 < κ) : F ≃L[ℝ] F := by
  have hcoer : IsCoercive ((innerSL ℝ).comp (balOp A κ)) := ⟨κ, hκ, fun u ↦ by
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]; rw [inner_balOp_left]
    exact (mul_assoc κ ‖u‖ ‖u‖).trans_le ((sq ‖u‖).symm ▸ le_inner_balOp_self A κ u)⟩
  have hsharp : InnerProductSpace.continuousLinearMapOfBilin ((innerSL ℝ).comp (balOp A κ)) =
      balOp A κ := ContinuousLinearMap.ext fun _ ↦
    (InnerProductSpace.unique_continuousLinearMapOfBilin
      ((innerSL ℝ).comp (balOp A κ)) fun _ ↦ rfl).symm
  exact ContinuousLinearEquiv.ofBijective (balOp A κ)
    (hsharp ▸ hcoer.ker_eq_bot) (hsharp ▸ hcoer.range_eq_top)
@[simp, grind =] theorem balOpEquiv_apply (A : E →L[ℝ] F) {κ : ℝ} (hκ : 0 < κ) (y : F) :
    balOpEquiv A hκ y = balOp A κ y := by rfl
/-- Right-inverse identity `balOp A κ ((balOpEquiv A hκ).symm z) = z`. -/
theorem balOp_balOpEquiv_symm (A : E →L[ℝ] F) {κ : ℝ} (hκ : 0 < κ) (z : F) :
    balOp A κ ((balOpEquiv A hκ).symm z) = z := (balOpEquiv A hκ).apply_symm_apply z
/-- Left-inverse identity `(balOpEquiv A hκ).symm (balOp A κ y) = y`. -/
theorem balOpEquiv_symm_balOp (A : E →L[ℝ] F) {κ : ℝ} (hκ : 0 < κ) (y : F) :
    (balOpEquiv A hκ).symm (balOp A κ y) = y := (balOpEquiv A hκ).symm_apply_apply y

/-- For `0 ≤ κ`, the Bregman divergence of `φ₂(y) = (1 / 2) * ‖y‖_{balOp A κ}^2` equals
`(1 / 2) * ‖y - y_k‖_{balOp A κ}^2`. -/
theorem bregmanDivergence_balOp (A : E →L[ℝ] F) {κ : ℝ} (hκ : 0 ≤ κ) (y y_k : F) :
    bregmanDivergence (fun z : F ↦ (1 / 2 : ℝ) * (balOp A κ).weightedNorm z ^ 2) y y_k =
      (1 / 2 : ℝ) * (balOp A κ).weightedNorm (y - y_k) ^ 2 := by
  have heq : (fun z : F ↦ (1 / 2 : ℝ) * (balOp A κ).weightedNorm z ^ 2) =
      fun z : F ↦ (1 / 2 : ℝ) * ⟪z, balOp A κ z⟫_ℝ :=
    funext (half_weightedNorm_balOp_sq A hκ)
  rw [heq, half_weightedNorm_balOp_sq A hκ]
  have hf := hasFDerivAt_half_inner_symm (inner_balOp_left A κ) y_k
  rw [hf.bregmanDivergence_eq, innerSL_apply_apply, inner_sub_right, map_sub, inner_sub_right,
    inner_sub_left, inner_sub_left]
  linarith [real_inner_comm (balOp A κ y_k) y, inner_balOp_left A κ y_k y,
    real_inner_comm (balOp A κ y_k) y_k]

/-- Unique global minimizer of the unconstrained balanced dual subproblem (`κ > 0`, `τ > 0`):
`y_next = y_k + (1 / τ) • (balOpEquiv A hκ).symm (A xBar_next - b)`. -/
theorem isMinOn_dualSubproblemObj_balm_iff {A : E →L[ℝ] F} {b : F} {κ τ : ℝ}
    (hκ : 0 < κ) (hτ : 0 < τ) {xBar_next : E} {y_k y_next : F} :
    IsMinOn (dualSubproblemObj (linConstDualObj b) A
      (fun z : F ↦ (1 / 2 : ℝ) * (balOp A κ).weightedNorm z ^ 2) τ xBar_next y_k) Set.univ
        y_next ↔
      y_next = y_k + (1 / τ) • (balOpEquiv A hκ).symm (A xBar_next - b) := by
  have heq : dualSubproblemObj (linConstDualObj b) A
      (fun z : F ↦ (1 / 2 : ℝ) * (balOp A κ).weightedNorm z ^ 2) τ xBar_next y_k =
      fun y : F ↦ ⟪b, y⟫_ℝ - ⟪A xBar_next, y⟫_ℝ +
        τ * ((1 / 2 : ℝ) * ⟪y - y_k, balOp A κ (y - y_k)⟫_ℝ) := funext fun y ↦ by
    rw [dualSubproblemObj_apply, linConstDualObj_apply, bregmanDivergence_balOp A hκ.le,
      half_weightedNorm_balOp_sq A hκ.le]
  rw [heq]; refine isMinOn_univ_symm_quad_iff (inner_balOp_left A κ) hκ hτ (le_inner_balOp_self A κ)
    ?_
  have hsub : y_k - (y_k + (1 / τ) • (balOpEquiv A hκ).symm (A xBar_next - b)) =
      -((1 / τ) • (balOpEquiv A hκ).symm (A xBar_next - b)) := by abel
  rw [hsub, map_neg, map_smul, balOp_balOpEquiv_symm, smul_neg, smul_smul,
    mul_one_div_cancel hτ.ne', one_smul, neg_sub]

/-- Balanced ALM characterization of `IsTBDAStep` (`κ, γ, μ, τ > 0`). -/
theorem isTBDAStep_balm_iff {X : Set E} {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {κ σ γ μ τ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hμ : 0 < μ) (hτ : 0 < τ) {x_k : E} {y_k yTilde_next : F}
    {x_next xBar_next : E} {y_next : F} :
    IsTBDAStep X Set.univ f (linConstDualObj b) A (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (fun y : F ↦ (1 / 2 : ℝ) * (balOp A κ).weightedNorm y ^ 2)
      σ γ μ τ x_k y_k yTilde_next x_next xBar_next y_next ↔
      yTilde_next = y_k + (1 / γ) • (A x_k - b) ∧ x_next ∈ X ∧
        IsMinOn (fun x : E ↦ f x + (μ / 2) * ‖x - x_k + (1 / μ) • A.adjoint yTilde_next‖ ^ 2)
          X x_next ∧
        xBar_next = x_next + σ • (x_next - x_k) ∧
        y_next = y_k + (1 / τ) • (balOpEquiv A hκ).symm (A xBar_next - b) := by
  rw [isTBDAStep_iff, isMinOn_dualSubproblemObj_linConst_euclid_iff hγ,
    isMinOn_primalSubproblemObj_lalm_iff hμ.ne', isMinOn_dualSubproblemObj_balm_iff hκ hτ]
  simp only [mem_univ, true_and]

end LALMAndBALM

/-! ### Parallel multi-block splitting on `PiLp 2 E` -/

section MultiBlock

/-- Separable Cartesian-product domain `{x : PiLp 2 E | ∀ i, x i ∈ X i}`. -/
def multiBlockDom {ι : Type*} {E : ι → Type*} (X : ∀ i, Set (E i)) : Set (PiLp 2 E) :=
  {x | ∀ i, x i ∈ X i}
@[simp, grind =] theorem mem_multiBlockDom_iff {ι : Type*} {E : ι → Type*} {X : ∀ i, Set (E i)}
    {x : PiLp 2 E} : x ∈ multiBlockDom X ↔ ∀ i, x i ∈ X i := Iff.rfl
/-- Separable sum functional `x ↦ ∑ i, f i (x i)` on `PiLp 2 E`. -/
def multiBlockObj {ι : Type*} [Fintype ι] {E : ι → Type*} (f : ∀ i, E i → ℝ) (x : PiLp 2 E) : ℝ :=
  ∑ i, f i (x i)
theorem multiBlockObj_def {ι : Type*} [Fintype ι] {E : ι → Type*} (f : ∀ i, E i → ℝ) :
    multiBlockObj f = fun x : PiLp 2 E ↦ ∑ i, f i (x i) := by rfl
@[simp, grind =] theorem multiBlockObj_apply {ι : Type*} [Fintype ι] {E : ι → Type*}
    (f : ∀ i, E i → ℝ) (x : PiLp 2 E) : multiBlockObj f x = ∑ i, f i (x i) := by rfl

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Separable Bregman divergence identity on `PiLp 2 E` when each `ψ i` is differentiable at
`x_k i`. -/
theorem bregmanDivergence_multiBlock {ψ : ∀ i, E i → ℝ} {x x_k : PiLp 2 E}
    (hψ : ∀ i, DifferentiableAt ℝ (ψ i) (x_k i)) :
    bregmanDivergence (multiBlockObj ψ) x x_k = ∑ i, bregmanDivergence (ψ i) (x i) (x_k i) := by
  have hfd : HasFDerivAt (multiBlockObj ψ)
      (∑ i : ι, (fderiv ℝ (ψ i) (x_k i)).comp (PiLp.proj (𝕜 := ℝ) 2 E i)) x_k := by
    rw [multiBlockObj_def]; exact HasFDerivAt.fun_sum fun i _ ↦
      (hψ i).hasFDerivAt.comp x_k (PiLp.proj (𝕜 := ℝ) 2 E i).hasFDerivAt
  rw [hfd.bregmanDivergence_eq, multiBlockObj_apply, multiBlockObj_apply, sum_apply]
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, PiLp.sub_apply, bregmanDivergence_def,
    Finset.sum_sub_distrib]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Block-row continuous linear operator `x ↦ ∑ i, A i (x i)` from `PiLp 2 E` into `F`. -/
noncomputable def multiBlockOp (A : ∀ i, E i →L[ℝ] F) : PiLp 2 E →L[ℝ] F :=
  ∑ i, (A i).comp (PiLp.proj (𝕜 := ℝ) 2 E i)
@[simp, grind =] theorem multiBlockOp_apply (A : ∀ i, E i →L[ℝ] F) (x : PiLp 2 E) :
    multiBlockOp A x = ∑ i, A i (x i) := by simp [multiBlockOp]

/-- Compact-to-separable Lagrangian identity on `PiLp 2 E × F`. -/
theorem saddleLagrangian_multiBlock (f : ∀ i, E i → ℝ) (g : F → ℝ) (A : ∀ i, E i →L[ℝ] F)
    (x : PiLp 2 E) (y : F) :
    saddleLagrangian (multiBlockObj f) g (multiBlockOp A) x y =
      (∑ i, f i (x i)) + ⟪∑ i, A i (x i), y⟫_ℝ - g y := by
  rw [saddleLagrangian_apply, multiBlockObj_apply, multiBlockOp_apply]

/-- Equivalence of `IsTBDAStep` on `PiLp 2 E` with decoupled parallel blockwise primal updates and
coordinatewise extrapolation when each `ψ i` is differentiable at `x_k i`. -/
theorem isTBDAStep_multiBlock_iff {X : ∀ i, Set (E i)} {Y : Set F} {f : ∀ i, E i → ℝ} {g : F → ℝ}
    {A : ∀ i, E i →L[ℝ] F} {φ : F → ℝ} {ψ : ∀ i, E i → ℝ} {φ₂ : F → ℝ} {σ γ μ τ : ℝ}
    {x_k : PiLp 2 E} {y_k yTilde_next : F} {x_next xBar_next : PiLp 2 E} {y_next : F}
    (hψ : ∀ i, DifferentiableAt ℝ (ψ i) (x_k i)) :
    IsTBDAStep (multiBlockDom X) Y (multiBlockObj f) g (multiBlockOp A)
      φ (multiBlockObj ψ) φ₂ σ γ μ τ x_k y_k yTilde_next x_next xBar_next y_next ↔
      yTilde_next ∈ Y ∧
        IsMinOn (fun y ↦ g y - ⟪∑ i, A i (x_k i), y⟫_ℝ + γ * bregmanDivergence φ y y_k)
          Y yTilde_next ∧
        (∀ i, x_next i ∈ X i) ∧
        (∀ i, IsMinOn (primalSubproblemObj (f i) (A i) (ψ i) μ yTilde_next (x_k i))
          (X i) (x_next i)) ∧
        (∀ i, xBar_next i = x_next i + σ • (x_next i - x_k i)) ∧ y_next ∈ Y ∧
        IsMinOn (fun y ↦ g y - ⟪∑ i, A i (xBar_next i), y⟫_ℝ + τ * bregmanDivergence φ₂ y y_k)
          Y y_next := by
  have hprim_sep : primalSubproblemObj (multiBlockObj f) (multiBlockOp A) (multiBlockObj ψ) μ
      yTilde_next x_k = fun x : PiLp 2 E ↦
        ∑ i, primalSubproblemObj (f i) (A i) (ψ i) μ yTilde_next (x_k i) (x i) := by
    ext x; rw [primalSubproblemObj_apply, multiBlockObj_apply, multiBlockOp_apply,
      bregmanDivergence_multiBlock hψ, sum_inner, Finset.mul_sum]
    simp only [primalSubproblemObj_apply, Finset.sum_add_distrib]
  have hxbar_iff : xBar_next = x_next + σ • (x_next - x_k) ↔
      ∀ i, xBar_next i = x_next i + σ • (x_next i - x_k i) := by rw [PiLp.ext_iff]; rfl
  rw [isTBDAStep_iff, dualSubproblemObj_def, dualSubproblemObj_def, multiBlockOp_apply,
    multiBlockOp_apply, mem_multiBlockDom_iff, hprim_sep, hxbar_iff]
  constructor
  · rintro ⟨hytY, hyt, hxnX, hxmin, hxbar, hyY, hy⟩
    refine ⟨hytY, hyt, hxnX, fun i ↦ ?_, hxbar, hyY, hy⟩
    classical
    rw [isMinOn_iff] at hxmin ⊢; intro z hz
    let x' : PiLp 2 E := WithLp.toLp 2 (Function.update x_next.ofLp i z)
    have hx' : x' ∈ multiBlockDom X := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [x'] using hz
      · simpa [x', hji] using hxnX j
    have hsum := hxmin x' hx'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
    have herase : ∑ j ∈ Finset.univ.erase i,
        primalSubproblemObj (f j) (A j) (ψ j) μ yTilde_next (x_k j) (x_next j) =
      ∑ j ∈ Finset.univ.erase i,
        primalSubproblemObj (f j) (A j) (ψ j) μ yTilde_next (x_k j) (x' j) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [x', Finset.ne_of_mem_erase hj]
    have hi : x' i = z := by simp [x']
    rw [herase, hi] at hsum; linarith
  · rintro ⟨hytY, hyt, hxnX, hxmin, hxbar, hyY, hy⟩
    exact ⟨hytY, hyt, hxnX, isMinOn_iff.mpr fun x hx ↦
      Finset.sum_le_sum fun i _ ↦ isMinOn_iff.mp (hxmin i) (x i) (hx i), hxbar, hyY, hy⟩

end MultiBlock

/-! ### Quadratic optimization saddle-point construction -/

section QuadraticOptimization

/-- Primal quadratic objective `(1 / 2) * ⟪x, Q x⟫_ℝ + ⟪q, x⟫_ℝ` on a real inner product space. -/
noncomputable def qpPrimalObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : E →L[ℝ] E) (q x : E) : ℝ := (1 / 2) * ⟪x, Q x⟫_ℝ + ⟪q, x⟫_ℝ
@[simp, grind =] theorem qpPrimalObj_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Q : E →L[ℝ] E) (q x : E) :
    qpPrimalObj Q q x = (1 / 2) * ⟪x, Q x⟫_ℝ + ⟪q, x⟫_ℝ := by rfl

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- For a positive semidefinite self-adjoint operator `Q`, nonnegative slack `0 ≤ ε` satisfying
`⟪yStar, ε⟫_ℝ = 0`, `q = -Q xStar - A.adjoint yStar`, and `b = A xStar + ε`, `(xStar, yStar)` is a
saddle point on `{x | 0 ≤ x} × {y | 0 ≤ y}` of `(1 / 2) * ⟪x, Q x⟫_ℝ + ⟪q, x⟫_ℝ + ⟪A x, y⟫_ℝ -
⟪b, y⟫_ℝ`. -/
theorem isSaddlePointOn_qpConstruction {Q : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hQ : Q.IsPositive) {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ}
    {xStar q : EuclideanSpace ℝ ι} {yStar ε b : EuclideanSpace ℝ κ}
    (hε : 0 ≤ ε) (hortho : ⟪yStar, ε⟫_ℝ = 0)
    (hq : q = -Q xStar - A.adjoint yStar) (hb : b = A xStar + ε) :
    IsSaddlePointOn {x : EuclideanSpace ℝ ι | 0 ≤ x} {y : EuclideanSpace ℝ κ | 0 ≤ y}
      (saddleLagrangian (qpPrimalObj Q q) (linConstDualObj b) A) xStar yStar := by
  intro x _ y hy
  have hprimal : saddleLagrangian (qpPrimalObj Q q) (linConstDualObj b) A x yStar -
      saddleLagrangian (qpPrimalObj Q q) (linConstDualObj b) A xStar yStar =
      (1 / 2) * ⟪x - xStar, Q (x - xStar)⟫_ℝ := by
    rw [saddleLagrangian_apply, saddleLagrangian_apply, qpPrimalObj_apply, qpPrimalObj_apply,
      linConstDualObj_apply, hq]
    have hlin : (⟪-Q xStar - A.adjoint yStar, x⟫_ℝ + ⟪A x, yStar⟫_ℝ) -
        (⟪-Q xStar - A.adjoint yStar, xStar⟫_ℝ + ⟪A xStar, yStar⟫_ℝ) =
        -⟪Q xStar, x - xStar⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right A x yStar,
        ← ContinuousLinearMap.adjoint_inner_right A xStar yStar,
        inner_sub_left, inner_sub_left, inner_neg_left, inner_neg_left, inner_sub_right]
      linarith [real_inner_comm (A.adjoint yStar) x, real_inner_comm (A.adjoint yStar) xStar]
    have hquad : ⟪x - xStar, Q (x - xStar)⟫_ℝ =
        ⟪x, Q x⟫_ℝ - ⟪xStar, Q xStar⟫_ℝ - 2 * ⟪Q xStar, x - xStar⟫_ℝ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right]
      linarith [real_inner_comm (Q xStar) x, hQ.inner_left_eq_inner_right xStar x,
        real_inner_comm (Q xStar) xStar]
    linarith
  have hdual : saddleLagrangian (qpPrimalObj Q q) (linConstDualObj b) A xStar yStar -
      saddleLagrangian (qpPrimalObj Q q) (linConstDualObj b) A xStar y = ⟪ε, y⟫_ℝ := by
    rw [saddleLagrangian_linConstDualObj, saddleLagrangian_linConstDualObj, hb]
    have hsub : A xStar - (A xStar + ε) = -ε := by abel
    rw [hsub, inner_neg_left, inner_neg_left, real_inner_comm yStar ε, hortho]; ring
  have hεy : 0 ≤ ⟪ε, y⟫_ℝ := by
    rw [PiLp.inner_apply]; refine Finset.sum_nonneg fun j _ ↦ ?_
    simp only [RCLike.inner_apply, RCLike.conj_to_real]; exact mul_nonneg (hy j) (hε j)
  linarith [hQ.inner_nonneg_right (x - xStar)]

/-- Under the complete KKT data `0 ≤ xStar`, `0 ≤ yStar`, `0 ≤ ε`, `⟪yStar, ε⟫_ℝ = 0`,
`q = -Q xStar - A.adjoint yStar`, and `b = A xStar + ε` with positive semidefinite self-adjoint `Q`,
`(xStar, yStar)` is a feasible saddle point on `{x | 0 ≤ x} × {y | 0 ≤ y}` and `xStar` globally
minimizes `qpPrimalObj Q q` over `{x | 0 ≤ x ∧ A x ≤ b}`. -/
theorem qpConstruction_saddlePoint_and_primalOptimal
    {Q : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hQ : Q.IsPositive)
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ}
    {xStar q : EuclideanSpace ℝ ι} {yStar ε b : EuclideanSpace ℝ κ}
    (hxStar : 0 ≤ xStar) (hyStar : 0 ≤ yStar) (hε : 0 ≤ ε) (hortho : ⟪yStar, ε⟫_ℝ = 0)
    (hq : q = -Q xStar - A.adjoint yStar) (hb : b = A xStar + ε) :
    xStar ∈ {x : EuclideanSpace ℝ ι | 0 ≤ x} ∧ yStar ∈ {y : EuclideanSpace ℝ κ | 0 ≤ y} ∧
      IsSaddlePointOn {x : EuclideanSpace ℝ ι | 0 ≤ x} {y : EuclideanSpace ℝ κ | 0 ≤ y}
        (saddleLagrangian (qpPrimalObj Q q) (linConstDualObj b) A) xStar yStar ∧
      xStar ∈ {x : EuclideanSpace ℝ ι | 0 ≤ x ∧ A x ≤ b} ∧
      IsMinOn (qpPrimalObj Q q) {x : EuclideanSpace ℝ ι | 0 ≤ x ∧ A x ≤ b} xStar := by
  have hsad := isSaddlePointOn_qpConstruction hQ hε hortho hq hb
  refine ⟨hxStar, hyStar, hsad, ⟨hxStar, hb ▸ le_add_of_nonneg_right hε⟩,
    isMinOn_iff.mpr fun x ⟨hx0, hAx⟩ ↦ ?_⟩
  have hle := hsad x hx0 yStar hyStar
  rw [saddleLagrangian_linConstDualObj, saddleLagrangian_linConstDualObj] at hle
  have hcs : ⟪A xStar - b, yStar⟫_ℝ = 0 := by
    have hsub : A xStar - b = -ε := by rw [hb]; abel
    rw [hsub, inner_neg_left, real_inner_comm yStar ε, hortho, neg_zero]
  have hfeas_inner : ⟪A x - b, yStar⟫_ℝ ≤ 0 := by
    rw [PiLp.inner_apply]; refine Finset.sum_nonpos fun j _ ↦ ?_
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    exact mul_nonpos_of_nonneg_of_nonpos (hyStar j) (sub_nonpos.mpr (hAx j))
  linarith

end QuadraticOptimization

end Papers.arxiv_2506_07117
