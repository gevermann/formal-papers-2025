module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Nang Thieu, Nguyen Dong Yen,
   "Minimax Theorems for Possibly Nonconvex Functions", arXiv:2510.26710,
   https://arxiv.org/abs/2510.26710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26710.ProxShiftLagrangian
public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Minimax Theorems for Possibly Nonconvex Functions and Negative Resolution of Problem 1

This module formalizes Section 2 and the resolution of Problem 1 of Nguyen Nang Thieu and Nguyen
Dong Yen (`arXiv:2510.26710`), establishing
minimax equalities and saddle-point existence for proximal-shifted Lagrangians of possibly
nonconvex $C^1$ functions with Lipschitz continuous gradients:

- **Closure and empty-set invariance (Remarks 2.1–2.2)**: invariance of
  $\inf_{y \in Y} \|y\|^2$ and $\inf_{x \in E} \sup_{y \in Y} \mathcal{L}(x, y)$ under replacing
  $Y$ by $\overline{Y}$ (`inf_norm_sq_closure_eq`,
  `erealMinimaxOn_proxShiftLagrangian_closure_right`), and the empty-set inequality
  (`erealMinimaxOn_proxShiftLagrangian_empty_right_le`).
- **Variational and convex-analytic ingredients**: Weierstrass coercivity attainment on proper
  normed spaces (`exists_isMinOn_of_tendsto_cobounded_atTop`), Hilbert-space Fermat stationarity
  (`gradient_eq_zero_of_isMinOn`), Hilbert projection onto nonempty closed convex sets
  (`exists_norm_sq_isMinOn_and_inner_nonneg`), monotonicity of the partial gradient
  $\nabla_y(-\mathcal{L})(x, \cdot)$ and convexity of $y \mapsto -\mathcal{L}(x, y)$
  (`gradient_neg_proxShiftLagrangian`, `inner_gradient_neg_proxShiftLagrangian_sub_nonneg`,
  `convexOn_neg_proxShiftLagrangian`), and the normal-cone optimality inclusion
  $0 \in \nabla_y(-\mathcal{L})(\bar{x}, \bar{y}) + N_Y(\bar{y})$
  (`neg_gradient_neg_proxShiftLagrangian_mem_hilbertNormalCone`,
  `mem_hilbertNormalCone_neg_grad_proxShiftLagrangian`).
- **Infinite-dimensional Hilbert-space minimax theorem (Theorem 2.4)**:
  `hilbert_proxShiftLagrangian_minimax` and its coerced real-value form
  `hilbert_proxShiftLagrangian_minimax_coe`.
- **Finite-dimensional minimax theorem (Theorem 2.3) and Problem 1 resolution**:
  `euclidean_proxShiftLagrangian_minimax` and `problem1_negative_resolution` (for arbitrary convex
  $Y \subseteq \mathbb{R}^n$, without nonemptiness or closedness assumptions).
- **Perturbed minimax theorem (Theorem 2.5)**: strict positivity of the
  gradient Lipschitz constant for coercive $C^1$ functions on $\mathbb{R}^n$ with $n \ge 1$
  (`pos_of_tendsto_cobounded_atTop_lipschitzWith_gradient`), together with minimax equality and
  saddle-point existence for $f(x, y) = J(x + y) - \frac{L}{2}\|y\|^2 + \gamma(y)$
  (`euclidean_perturbedProxShiftLagrangian_minimax`).

## Main declarations

- `Papers.arxiv_2510_26710.inf_norm_sq_closure_eq`,
  `Papers.arxiv_2510_26710.erealMinimaxOn_proxShiftLagrangian_closure_right`,
  `Papers.arxiv_2510_26710.erealMinimaxOn_proxShiftLagrangian_empty_right_le`: Remarks 2.1–2.2.
- `Papers.arxiv_2510_26710.exists_isMinOn_of_tendsto_cobounded_atTop`,
  `Papers.arxiv_2510_26710.gradient_eq_zero_of_isMinOn`,
  `Papers.arxiv_2510_26710.exists_norm_sq_isMinOn_and_inner_nonneg`,
  `Papers.arxiv_2510_26710.gradient_neg_proxShiftLagrangian`,
  `Papers.arxiv_2510_26710.inner_gradient_neg_proxShiftLagrangian_sub_nonneg`,
  `Papers.arxiv_2510_26710.convexOn_neg_proxShiftLagrangian`,
  `Papers.arxiv_2510_26710.neg_gradient_neg_proxShiftLagrangian_mem_hilbertNormalCone`,
  `Papers.arxiv_2510_26710.mem_hilbertNormalCone_neg_grad_proxShiftLagrangian`: optimization and
  convex-analytic lemmas for `proxShiftLagrangian`.
- `Papers.arxiv_2510_26710.hilbert_proxShiftLagrangian_minimax`,
  `Papers.arxiv_2510_26710.hilbert_proxShiftLagrangian_minimax_coe`: Theorem 2.4.
- `Papers.arxiv_2510_26710.euclidean_proxShiftLagrangian_minimax`,
  `Papers.arxiv_2510_26710.problem1_negative_resolution`: Theorem 2.3 and Problem 1 resolution.
- `Papers.arxiv_2510_26710.pos_of_tendsto_cobounded_atTop_lipschitzWith_gradient`,
  `Papers.arxiv_2510_26710.euclidean_perturbedProxShiftLagrangian_minimax`: Theorem 2.5.

## Source correspondence

Anchored to `Arxiv_Catania_p2_251030a.tex`:

- `\label{Sect-2}` (Remark 2.1): `inf_norm_sq_closure_eq`,
  `erealMinimaxOn_proxShiftLagrangian_closure_right`.
- `\label{Sect-2}` (Remark 2.2): `erealMinimaxOn_proxShiftLagrangian_empty_right_le`.
- `\label{eq4}`, `\label{optimalitycon}`:
  `exists_isMinOn_of_tendsto_cobounded_atTop`, `gradient_eq_zero_of_isMinOn`,
  `exists_norm_sq_isMinOn_and_inner_nonneg`, `gradient_neg_proxShiftLagrangian`,
  `inner_gradient_neg_proxShiftLagrangian_sub_nonneg`, `convexOn_neg_proxShiftLagrangian`,
  `neg_gradient_neg_proxShiftLagrangian_mem_hilbertNormalCone`,
  `mem_hilbertNormalCone_neg_grad_proxShiftLagrangian`.
- `\label{minimax_thm2}` (Theorem 2.4): `hilbert_proxShiftLagrangian_minimax`,
  `hilbert_proxShiftLagrangian_minimax_coe`.
- `\label{thm1}` (Theorem 2.3) and `\label{Sect-1}` (Problem 1):
  `euclidean_proxShiftLagrangian_minimax`, `problem1_negative_resolution`.
- `\label{minimax_thm3}` (Theorem 2.5):
  `pos_of_tendsto_cobounded_atTop_lipschitzWith_gradient`,
  `euclidean_perturbedProxShiftLagrangian_minimax`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_26710

open GameTheory Optimization
open scoped InnerProductSpace NNReal

/-! ### Remarks 2.1–2.2: Closure invariance and empty-set behavior -/

section Remarks

/-- **Remark 2.1 (i)**: For any subset $Y$ of a seminormed space $E$, the extended-real infimum
of $\|y\|^2$ over $\overline{Y}$ coincides with its infimum over $Y$. -/
theorem inf_norm_sq_closure_eq {E : Type*} [SeminormedAddCommGroup E] (Y : Set E) :
    erealInfOn (closure Y) (fun y ↦ ‖y‖ ^ 2) = erealInfOn Y (fun y ↦ ‖y‖ ^ 2) :=
  erealInfOn_closure_eq (fun y ↦ ‖y‖ ^ 2) (continuous_norm.pow 2)

/-- **Remark 2.1 (ii)**: When $J : E \to \mathbb{R}$ is continuous, replacing $Y$ by its
topological closure $\overline{Y}$ leaves `erealMinimaxOn Set.univ Y (proxShiftLagrangian J L)`
unchanged. -/
theorem erealMinimaxOn_proxShiftLagrangian_closure_right
    {E : Type*} [SeminormedAddCommGroup E] (Y : Set E) {J : E → ℝ}
    (hJ_cont : Continuous J) (L : ℝ) :
    erealMinimaxOn Set.univ (closure Y) (proxShiftLagrangian J L) =
      erealMinimaxOn Set.univ Y (proxShiftLagrangian J L) :=
  erealMinimaxOn_closure_right fun _ _ ↦
    (hJ_cont.comp (continuous_const.add continuous_id)).sub
      (continuous_const.mul (continuous_norm.pow 2))

/-- **Remark 2.2**: On a nonempty seminormed space $E$ with $0 \le L$, for $Y = \emptyset$ one has
$\inf_{x \in E} \sup_{y \in \emptyset} \mathcal{L}(x, y) \le
\inf_{x \in E} J(x) - \frac{L}{2} \inf_{y \in \emptyset} \|y\|^2$ in `EReal` (both sides equal
`⊥` when $0 < L$, and `⊥ ≤ erealInfOn Set.univ J` when $L = 0$). -/
theorem erealMinimaxOn_proxShiftLagrangian_empty_right_le
    {E : Type*} [SeminormedAddCommGroup E] [Nonempty E]
    (J : E → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    erealMinimaxOn Set.univ (∅ : Set E) (proxShiftLagrangian J L) ≤
      erealInfOn Set.univ J -
        ((L / 2 : ℝ) : EReal) * erealInfOn (∅ : Set E) (fun y ↦ ‖y‖ ^ 2) := by
  rw [erealMinimaxOn_empty_right Set.univ_nonempty]
  rcases hL.eq_or_lt with rfl | hL_pos
  · simp
  · have hhalf : 0 < L / 2 := half_pos hL_pos
    simp [EReal.coe_mul_top_of_pos hhalf]

end Remarks

/-! ### Weierstrass attainment, Fermat stationarity, Hilbert projection, and convexity -/

section OptimizationPrelims

/-- **Weierstrass coercivity attainment**: a continuous function $J : E \to \mathbb{R}$ on a
nonempty proper normed space satisfying $\lim_{\|x\| \to +\infty} J(x) = +\infty$ attains a global
minimum on $E$. -/
theorem exists_isMinOn_of_tendsto_cobounded_atTop
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [Nonempty E]
    {J : E → ℝ} (hJ_cont : Continuous J)
    (hJ_coercive : Filter.Tendsto J (Bornology.cobounded E) Filter.atTop) :
    ∃ xStar : E, IsMinOn J Set.univ xStar := by
  let x₀ : E := Classical.arbitrary E
  have hev : ∀ᶠ x in Bornology.cobounded E, J x₀ ≤ J x :=
    hJ_coercive.eventually (Filter.eventually_ge_atTop (J x₀))
  have hbdd_compl : Bornology.IsBounded {x : E | J x₀ ≤ J x}ᶜ := by
    rwa [Bornology.isBounded_def, compl_compl]
  obtain ⟨R₀, hR₀⟩ := hbdd_compl.subset_closedBall (0 : E)
  set R : ℝ := max R₀ ‖x₀‖
  have hx₀_mem : x₀ ∈ Metric.closedBall (0 : E) R := by simp [R]
  obtain ⟨xStar, _, hxStar_min⟩ :=
    (isCompact_closedBall (0 : E) R).exists_isMinOn ⟨x₀, hx₀_mem⟩ hJ_cont.continuousOn
  refine ⟨xStar, fun x _ ↦ ?_⟩
  by_cases hxR : x ∈ Metric.closedBall (0 : E) R
  · exact hxStar_min hxR
  · have hxs : x ∈ {z : E | J x₀ ≤ J z} := by
      by_contra hnot
      exact hxR (Metric.closedBall_subset_closedBall (le_max_left R₀ ‖x₀‖) (hR₀ hnot))
    exact (hxStar_min hx₀_mem).trans hxs

/-- **Fermat's rule on a real Hilbert space**: any unconstrained minimizer $x_*$ at which
$J : H \to \mathbb{R}$ is Fréchet differentiable satisfies $\nabla J(x_*) = 0$. -/
theorem gradient_eq_zero_of_isMinOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {J : H → ℝ} {xStar : H} (hmin : IsMinOn J Set.univ xStar)
    (hdiff : DifferentiableAt ℝ J xStar) :
    gradient J xStar = 0 := by
  have hd : HasFDerivAt J (innerSL ℝ (gradient J xStar)) xStar :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.1 hdiff.hasGradientAt
  have hf0 : innerSL ℝ (gradient J xStar) = 0 :=
    (hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero hd
  have hinner : ⟪gradient J xStar, gradient J xStar⟫_ℝ = 0 := by
    simpa using DFunLike.congr_fun hf0 (gradient J xStar)
  exact inner_self_eq_zero.1 hinner

/-- **Hilbert projection onto a nonempty closed convex set**: there exists $\bar{y} \in Y$
minimizing $\|y\|^2$ over $Y$ and satisfying
$0 \le \langle \bar{y}, y - \bar{y} \rangle_{\mathbb{R}}$ for all $y \in Y$. -/
theorem exists_norm_sq_isMinOn_and_inner_nonneg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Y : Set H} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y) :
    ∃ yBar ∈ Y, IsMinOn (fun y ↦ ‖y‖ ^ 2) Y yBar ∧ ∀ y ∈ Y, 0 ≤ ⟪yBar, y - yBar⟫_ℝ := by
  obtain ⟨yBar, hyBar_mem, hyBar_inf⟩ :=
    exists_norm_eq_iInf_of_complete_convex hY_ne hY_closed.isComplete hY_conv (0 : H)
  have hinner : ∀ y ∈ Y, 0 ≤ ⟪yBar, y - yBar⟫_ℝ := by
    have hle := (norm_eq_iInf_iff_real_inner_le_zero hY_conv hyBar_mem).1 hyBar_inf
    intro y hy
    have hy' := hle y hy
    simp only [zero_sub, inner_neg_left] at hy'
    linarith
  have hmin : IsMinOn (fun y ↦ ‖y‖ ^ 2) Y yBar := by
    let : Nonempty Y := hY_ne.to_subtype
    intro y hy
    have hle_norm : ‖yBar‖ ≤ ‖y‖ := by
      have h1 : ‖0 - yBar‖ = ⨅ w : Y, ‖0 - (w : H)‖ := hyBar_inf
      have h2 : (⨅ w : Y, ‖0 - (w : H)‖) ≤ ‖0 - y‖ :=
        ciInf_le ⟨0, Set.forall_mem_range.2 fun (_ : Y) ↦ norm_nonneg _⟩ ⟨y, hy⟩
      simpa using h1.le.trans h2
    exact sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  exact ⟨yBar, hyBar_mem, hmin, hinner⟩

private lemma hasFDerivAt_half_mul_norm_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (y : H) (L : ℝ) :
    HasFDerivAt (fun w : H ↦ L / 2 * ‖w‖ ^ 2) (innerSL ℝ (L • y)) y := by
  have hid : HasFDerivAt (fun w : H ↦ w) (ContinuousLinearMap.id ℝ H) y := hasFDerivAt_id y
  have hinner := hid.inner ℝ hid
  have hsq : HasFDerivAt (fun w : H ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
    have hfun : (fun w : H ↦ ⟪w, w⟫_ℝ) = fun w : H ↦ ‖w‖ ^ 2 :=
      funext fun w ↦ real_inner_self_eq_norm_sq w
    rw [hfun] at hinner
    refine hinner.congr_fderiv ?_
    ext v
    simp [two_mul, real_inner_comm]
  refine (hsq.const_mul (L / 2)).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    innerSL_apply_apply, real_inner_smul_left]
  ring

private lemma hasFDerivAt_neg_proxShiftLagrangian
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {J : H → ℝ} (hJ_diff : Differentiable ℝ J) (L : ℝ) (x y : H) :
    HasFDerivAt (fun w : H ↦ -proxShiftLagrangian J L x w)
      (innerSL ℝ (L • y - gradient J (x + y))) y := by
  have hJ_shift : HasFDerivAt (fun w : H ↦ J (x + w)) (innerSL ℝ (gradient J (x + y))) y := by
    have hd := Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.1
      (hJ_diff (x + y)).hasGradientAt
    simpa [Function.comp_def] using hd.comp y ((hasFDerivAt_id y).const_add x)
  have hsub := (hasFDerivAt_half_mul_norm_sq y L).sub hJ_shift
  have hfun : ((fun w : H ↦ L / 2 * ‖w‖ ^ 2) - fun w : H ↦ J (x + w)) =
      fun w : H ↦ -proxShiftLagrangian J L x w := by
    funext w
    simp only [Pi.sub_apply, proxShiftLagrangian_def]
    ring
  have hlin : innerSL ℝ (L • y) - innerSL ℝ (gradient J (x + y)) =
      innerSL ℝ (L • y - gradient J (x + y)) := by
    ext v
    simp
  rwa [hfun, hlin] at hsub

/-- Partial gradient formula $\nabla_y (-\mathcal{L})(x, y) = L y - \nabla J(x + y)$ on a real
Hilbert space. -/
theorem gradient_neg_proxShiftLagrangian
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {J : H → ℝ} (hJ_diff : Differentiable ℝ J) (L : ℝ) (x y : H) :
    gradient (fun w ↦ -proxShiftLagrangian J L x w) y = L • y - gradient J (x + y) :=
  (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.2
    (hasFDerivAt_neg_proxShiftLagrangian hJ_diff L x y)).gradient

/-- Monotonicity of the partial gradient
$y \mapsto \nabla_y(-\mathcal{L})(x, y) = L y - \nabla J(x + y)$ when $\nabla J$ is
$L$-Lipschitz. -/
theorem inner_gradient_neg_proxShiftLagrangian_sub_nonneg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {J : H → ℝ} (hJ_diff : Differentiable ℝ J) {L : ℝ≥0}
    (hJ_lip : LipschitzWith L (gradient J)) (x y y' : H) :
    0 ≤ ⟪gradient (fun w ↦ -proxShiftLagrangian J L x w) y -
      gradient (fun w ↦ -proxShiftLagrangian J L x w) y', y - y'⟫_ℝ := by
  rw [gradient_neg_proxShiftLagrangian hJ_diff, gradient_neg_proxShiftLagrangian hJ_diff]
  have hsplit : ((L : ℝ) • y - gradient J (x + y)) - ((L : ℝ) • y' - gradient J (x + y')) =
      (L : ℝ) • (y - y') - (gradient J (x + y) - gradient J (x + y')) := by
    rw [smul_sub]
    abel
  rw [hsplit, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hcs : ⟪gradient J (x + y) - gradient J (x + y'), y - y'⟫_ℝ ≤
      ‖gradient J (x + y) - gradient J (x + y')‖ * ‖y - y'‖ :=
    real_inner_le_norm _ _
  have hlip : ‖gradient J (x + y) - gradient J (x + y')‖ ≤ (L : ℝ) * ‖y - y'‖ := by
    have hdist := hJ_lip.dist_le_mul (x + y) (x + y')
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub] at hdist
    exact hdist
  have hmul := mul_le_mul_of_nonneg_right hlip (norm_nonneg (y - y'))
  nlinarith

/-- **Claim 1 of Theorem 2.3**: For every $x \in H$, the function
$y \mapsto -\mathcal{L}(x, y) = -J(x + y) + \frac{L}{2}\|y\|^2$ is convex on $H$ whenever
$\nabla J$ is $L$-Lipschitz. -/
theorem convexOn_neg_proxShiftLagrangian
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {J : H → ℝ} (hJ_diff : Differentiable ℝ J) {L : ℝ≥0}
    (hJ_lip : LipschitzWith L (gradient J)) (x : H) :
    ConvexOn ℝ Set.univ (fun y ↦ -proxShiftLagrangian J L x y) := by
  have hlip_shift : TauCeti.HasLipschitzGrad (L : ℝ) (fun y ↦ J (x + y))
      (fun y ↦ gradient J (x + y)) := by
    rw [← PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad,
      PaperLib.Optimization.isLipschitzGradOn_def]
    refine ⟨L.coe_nonneg, fun y _ ↦ ?_, fun y _ y' _ ↦ ?_⟩
    · have hd := Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.1
        (hJ_diff (x + y)).hasGradientAt
      simpa [Function.comp_def] using hd.comp y ((hasFDerivAt_id y).const_add x)
    · have hdist := hJ_lip.dist_le_mul (x + y) (x + y')
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub] at hdist
      exact hdist
  have hwc :=
    (PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad.2 hlip_shift)
      |>.isWeaklyConvexOn_neg convex_univ
  have hconv := hwc.convexOn
  refine hconv.congr fun y _ ↦ ?_
  simp only [Pi.neg_apply, proxShiftLagrangian_def]
  ring

/-- Normal-cone membership $-\nabla_y(-\mathcal{L})(\bar{x}, \bar{y}) \in N_Y(\bar{y})$ at
$\bar{x} = x_* - \bar{y}$, where $x_*$ minimizes $J$ and $\bar{y}$ projects $0$ onto $Y$. -/
theorem neg_gradient_neg_proxShiftLagrangian_mem_hilbertNormalCone
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Y : Set H} (hY_conv : Convex ℝ Y)
    {J : H → ℝ} (hJ_diff : Differentiable ℝ J) (L : ℝ≥0)
    {xStar yBar : H} (hxStar_min : IsMinOn J Set.univ xStar)
    (hyBar_mem : yBar ∈ Y) (hyBar_inner : ∀ y ∈ Y, 0 ≤ ⟪yBar, y - yBar⟫_ℝ) :
    -gradient (fun y ↦ -proxShiftLagrangian J L (xStar - yBar) y) yBar ∈
      PaperLib.Optimization.hilbertNormalCone Y yBar := by
  rw [PaperLib.Optimization.mem_hilbertNormalCone_iff_of_convex hY_conv]
  refine ⟨hyBar_mem, fun y hy ↦ ?_⟩
  rw [gradient_neg_proxShiftLagrangian hJ_diff, sub_add_cancel,
    gradient_eq_zero_of_isMinOn hxStar_min (hJ_diff xStar), sub_zero,
    inner_neg_left, real_inner_smul_left]
  nlinarith [L.coe_nonneg, hyBar_inner y hy]

/-- **Optimality inclusion**: at $\bar{x} = x_* - \bar{y}$,
$0 \in \nabla_y(-\mathcal{L})(\bar{x}, \bar{y}) + N_Y(\bar{y})$. -/
theorem mem_hilbertNormalCone_neg_grad_proxShiftLagrangian
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Y : Set H} (hY_conv : Convex ℝ Y)
    {J : H → ℝ} (hJ_diff : Differentiable ℝ J) (L : ℝ≥0)
    {xStar yBar : H} (hxStar_min : IsMinOn J Set.univ xStar)
    (hyBar_mem : yBar ∈ Y) (hyBar_inner : ∀ y ∈ Y, 0 ≤ ⟪yBar, y - yBar⟫_ℝ) :
    (0 : H) ∈ (fun v ↦ gradient (fun y ↦ -proxShiftLagrangian J L (xStar - yBar) y) yBar + v) ''
      PaperLib.Optimization.hilbertNormalCone Y yBar :=
  ⟨-gradient (fun y ↦ -proxShiftLagrangian J L (xStar - yBar) y) yBar,
    neg_gradient_neg_proxShiftLagrangian_mem_hilbertNormalCone
      hY_conv hJ_diff L hxStar_min hyBar_mem hyBar_inner,
    add_neg_cancel _⟩

end OptimizationPrelims

/-! ### Theorem 2.4: Minimax theorem on arbitrary real Hilbert spaces -/

section HilbertMinimax

/-- **Theorem 2.4**: Let $\mathcal{H}$ be a real Hilbert space,
$Y \subseteq \mathcal{H}$ a nonempty closed convex set, and $J : \mathcal{H} \to \mathbb{R}$ a
Fréchet differentiable function with $L$-Lipschitz gradient attaining its global minimum on
$\mathcal{H}$. Then:
1. $\inf_{x \in \mathcal{H}} J(x) - \frac{L}{2} \inf_{y \in Y} \|y\|^2 =
   \inf_{x \in \mathcal{H}} \sup_{y \in Y} \mathcal{L}(x, y)$ in `EReal`,
2. $\sup_{y \in Y} \inf_{x \in \mathcal{H}} \mathcal{L}(x, y) =
   \inf_{x \in \mathcal{H}} \sup_{y \in Y} \mathcal{L}(x, y)$ in `EReal`,
3. $\mathcal{L}(x, y) = J(x + y) - \frac{L}{2}\|y\|^2$ admits a saddle point
   $(\bar{x}, \bar{y}) \in \mathcal{H} \times Y$. -/
theorem hilbert_proxShiftLagrangian_minimax
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Y : Set H} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {J : H → ℝ} (hJ_diff : Differentiable ℝ J) {L : ℝ≥0}
    (hJ_lip : LipschitzWith L (gradient J))
    (hex_min : ∃ xStar : H, IsMinOn J Set.univ xStar) :
    (erealInfOn Set.univ J -
        (((L : ℝ) / 2 : ℝ) : EReal) * erealInfOn Y (fun y ↦ ‖y‖ ^ 2) =
      erealMinimaxOn Set.univ Y (proxShiftLagrangian J L)) ∧
    (erealMaximinOn Set.univ Y (proxShiftLagrangian J L) =
      erealMinimaxOn Set.univ Y (proxShiftLagrangian J L)) ∧
    (∃ xBar : H, ∃ yBar ∈ Y, IsSaddlePointOn Set.univ Y (proxShiftLagrangian J L) xBar yBar) := by
  obtain ⟨xStar, hxStar_min⟩ := hex_min
  have hJ_bdd : BddBelow (Set.range J) := ⟨J xStar, by
    rintro _ ⟨x, rfl⟩
    exact hxStar_min (Set.mem_univ x)⟩
  obtain ⟨yBar, hyBar_mem, _, hyBar_inner⟩ :=
    exists_norm_sq_isMinOn_and_inner_nonneg hY_ne hY_closed hY_conv
  set xBar : H := xStar - yBar
  have hsaddle : IsSaddlePointOn Set.univ Y (proxShiftLagrangian J L) xBar yBar := by
    rw [isSaddlePointOn_iff_forall_le_and_forall_ge (Set.mem_univ xBar) hyBar_mem]
    refine ⟨fun y hy ↦ ?_, fun x _ ↦ ?_⟩
    · have hconv_neg : ConvexOn ℝ Y (fun w ↦ -proxShiftLagrangian J L xBar w) :=
        (convexOn_neg_proxShiftLagrangian hJ_diff hJ_lip xBar).subset (Set.subset_univ Y) hY_conv
      have hconc : ConcaveOn ℝ Y (proxShiftLagrangian J L xBar) := by
        convert hconv_neg.neg using 1
        ext w
        simp
      have hd : HasFDerivAt (proxShiftLagrangian J L xBar)
          (innerSL ℝ (-gradient (fun w ↦ -proxShiftLagrangian J L xBar w) yBar)) yBar := by
        refine ((hasFDerivAt_neg_proxShiftLagrangian hJ_diff L xBar yBar).neg.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w ↦
            (neg_neg (proxShiftLagrangian J L xBar w)).symm)).congr_fderiv ?_
        ext v
        rw [gradient_neg_proxShiftLagrangian hJ_diff]
        simp only [neg_apply, innerSL_apply_apply, inner_neg_left]
      have hvi : ∀ w ∈ Y,
          ⟪-gradient (fun w ↦ -proxShiftLagrangian J L xBar w) yBar, w - yBar⟫_ℝ ≤ 0 := by
        have hmem := neg_gradient_neg_proxShiftLagrangian_mem_hilbertNormalCone
          hY_conv hJ_diff L hxStar_min hyBar_mem hyBar_inner
        exact ((PaperLib.Optimization.mem_hilbertNormalCone_iff_of_convex hY_conv).1 hmem).2
      exact ((Optimization.isMaxOn_iff_variational_of_concaveOn hconc hyBar_mem hd).2 hvi) hy
    · have hJ_le : J xStar ≤ J (x + yBar) := hxStar_min (Set.mem_univ (x + yBar))
      simp only [proxShiftLagrangian_def, xBar, sub_add_cancel]
      linarith
  have hminimax_eq : erealMaximinOn Set.univ Y (proxShiftLagrangian J L) =
      erealMinimaxOn Set.univ Y (proxShiftLagrangian J L) :=
    erealMaximinOn_eq_erealMinimaxOn_of_isSaddlePointOn (Set.mem_univ xBar) hyBar_mem hsaddle
  have hdecouple := erealMaximinOn_proxShiftLagrangian_eq hY_ne hJ_bdd L.coe_nonneg
  exact ⟨hdecouple.symm.trans hminimax_eq, hminimax_eq, xBar, yBar, hyBar_mem, hsaddle⟩

/-- Coerced real-value corollary of Theorem 2.4 (`hilbert_proxShiftLagrangian_minimax`):
under the hypotheses of Theorem 2.4,
$\left(\inf_{x \in \mathcal{H}} J(x) - \frac{L}{2}\inf_{y \in Y}\|y\|^2 : \mathrm{EReal}\right) =
\inf_{x \in \mathcal{H}} \sup_{y \in Y} \mathcal{L}(x, y)$. -/
theorem hilbert_proxShiftLagrangian_minimax_coe
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Y : Set H} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {J : H → ℝ} (hJ_diff : Differentiable ℝ J) {L : ℝ≥0}
    (hJ_lip : LipschitzWith L (gradient J))
    (hex_min : ∃ xStar : H, IsMinOn J Set.univ xStar) :
    ((sInf (Set.range J) - (L : ℝ) / 2 * sInf ((fun y ↦ ‖y‖ ^ 2) '' Y) : ℝ) : EReal) =
      erealMinimaxOn Set.univ Y (proxShiftLagrangian J L) := by
  obtain ⟨xStar, hxStar_min⟩ := hex_min
  have hJ_bdd : BddBelow (Set.range J) := ⟨J xStar, by
    rintro _ ⟨x, rfl⟩
    exact hxStar_min (Set.mem_univ x)⟩
  have hminimax_eq := (hilbert_proxShiftLagrangian_minimax hY_ne hY_closed hY_conv hJ_diff hJ_lip
    ⟨xStar, hxStar_min⟩).2.1
  exact (erealMaximinOn_proxShiftLagrangian_eq_coe hY_ne hJ_bdd L.coe_nonneg).symm.trans
    hminimax_eq

end HilbertMinimax

/-! ### Theorem 2.3 and Negative Resolution of Problem 1 -/

section EuclideanMinimaxAndProblem1

/-- **Theorem 2.3**: Let $Y \subseteq \mathbb{R}^n$ ($n \ge 1$) be nonempty
closed convex and let $J : \mathbb{R}^n \to \mathbb{R}$ be Fréchet differentiable, coercive
($\lim_{\|x\| \to +\infty} J(x) = +\infty$), and have $L$-Lipschitz gradient. Then both `EReal`
minimax equalities hold and $\mathcal{L}(x, y)$ admits a saddle
point $(\bar{x}, \bar{y}) \in \mathbb{R}^n \times Y$. -/
theorem euclidean_proxShiftLagrangian_minimax
    {n : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin n))}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ_diff : Differentiable ℝ J)
    (hJ_coercive : Filter.Tendsto J (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) Filter.atTop)
    {L : ℝ≥0} (hJ_lip : LipschitzWith L (gradient J)) :
    (erealInfOn Set.univ J -
        (((L : ℝ) / 2 : ℝ) : EReal) * erealInfOn Y (fun y ↦ ‖y‖ ^ 2) =
      erealMinimaxOn Set.univ Y (proxShiftLagrangian J L)) ∧
    (erealMaximinOn Set.univ Y (proxShiftLagrangian J L) =
      erealMinimaxOn Set.univ Y (proxShiftLagrangian J L)) ∧
    (∃ xBar : EuclideanSpace ℝ (Fin n), ∃ yBar ∈ Y,
      IsSaddlePointOn Set.univ Y (proxShiftLagrangian J L) xBar yBar) :=
  hilbert_proxShiftLagrangian_minimax hY_ne hY_closed hY_conv hJ_diff hJ_lip
    (exists_isMinOn_of_tendsto_cobounded_atTop hJ_diff.continuous hJ_coercive)

/-- **Complete negative resolution of Problem 1**: For $n \ge 1$, ANY convex
set $Y \subseteq \mathbb{R}^n$ (without nonemptiness or closedness assumptions), and any Fréchet
differentiable coercive function $J : \mathbb{R}^n \to \mathbb{R}$ with $L$-Lipschitz gradient,
condition (c) of Problem 1 fails:
$\neg \left(\inf_{x \in \mathbb{R}^n} J(x) - \frac{L}{2}\inf_{y \in Y} \|y\|^2 <
\inf_{x \in \mathbb{R}^n} \sup_{y \in Y} \left(J(x + y) - \frac{L}{2}\|y\|^2\right)\right)$. -/
theorem problem1_negative_resolution
    {n : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} (hY_conv : Convex ℝ Y)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ_diff : Differentiable ℝ J)
    (hJ_coercive : Filter.Tendsto J (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) Filter.atTop)
    {L : ℝ≥0} (hJ_lip : LipschitzWith L (gradient J)) :
    ¬ (erealInfOn Set.univ J -
          (((L : ℝ) / 2 : ℝ) : EReal) * erealInfOn Y (fun y ↦ ‖y‖ ^ 2) <
        erealMinimaxOn Set.univ Y (proxShiftLagrangian J L)) := by
  rcases Y.eq_empty_or_nonempty with rfl | hY_ne
  · exact not_lt_of_ge (erealMinimaxOn_proxShiftLagrangian_empty_right_le J L.coe_nonneg)
  · have hcl := (euclidean_proxShiftLagrangian_minimax
      hY_ne.closure isClosed_closure hY_conv.closure hJ_diff hJ_coercive hJ_lip).1
    rw [inf_norm_sq_closure_eq Y,
      erealMinimaxOn_proxShiftLagrangian_closure_right Y hJ_diff.continuous L] at hcl
    exact not_lt_of_ge hcl.ge

end EuclideanMinimaxAndProblem1

/-! ### Theorem 2.5: Perturbed proximal-shifted minimax theorem -/

section PerturbedMinimax

/-- On $\mathbb{R}^n$ with $n \ge 1$, any Fréchet differentiable coercive function
$J : \mathbb{R}^n \to \mathbb{R}$ whose gradient is $L$-Lipschitz must satisfy $0 < L$. -/
theorem pos_of_tendsto_cobounded_atTop_lipschitzWith_gradient
    {n : ℕ} [NeZero n]
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ_diff : Differentiable ℝ J)
    (hJ_coercive : Filter.Tendsto J (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) Filter.atTop)
    {L : ℝ≥0} (hJ_lip : LipschitzWith L (gradient J)) :
    0 < (L : ℝ) := by
  by_contra hL
  have hL0 : (L : ℝ) = 0 := le_antisymm (not_lt.1 hL) L.coe_nonneg
  obtain ⟨xStar, hxStar_min⟩ :=
    exists_isMinOn_of_tendsto_cobounded_atTop hJ_diff.continuous hJ_coercive
  have hgrad0 : ∀ x : EuclideanSpace ℝ (Fin n), gradient J x = 0 := by
    intro x
    have hdist := hJ_lip.dist_le_mul x xStar
    rw [hL0, zero_mul, dist_le_zero] at hdist
    exact hdist.trans (gradient_eq_zero_of_isMinOn hxStar_min (hJ_diff xStar))
  have hlip0 : PaperLib.Optimization.IsLipschitzGradOn 0 J (fun _ ↦ 0) Set.univ := by
    rw [PaperLib.Optimization.isLipschitzGradOn_def]
    refine ⟨le_rfl, fun x _ ↦ ?_, fun _ _ _ _ ↦ by simp⟩
    have hd := Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.1 (hJ_diff x).hasGradientAt
    rwa [hgrad0 x] at hd
  have hconst : ∀ x : EuclideanSpace ℝ (Fin n), J x = J 0 := by
    intro x
    have hsand := hlip0.abs_sub_sub_inner_le convex_univ (Set.mem_univ 0) (Set.mem_univ x)
    simp only [inner_zero_left, sub_zero, zero_div, zero_mul, abs_nonpos_iff] at hsand
    exact sub_eq_zero.1 hsand
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have htend_ray : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) • e₀) Filter.atTop
      (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) := by
    rw [Filter.tendsto_def]
    intro s hs
    have hb : Bornology.IsBounded sᶜ := by rwa [Bornology.isBounded_def, compl_compl]
    obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    obtain ⟨N, hN⟩ := exists_nat_gt R
    exact Filter.eventually_atTop.2 ⟨N, fun k hk ↦ by
      by_contra hnot
      have hmem_ball : (k : ℝ) • e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := hR hnot
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_natCast, he₀_norm, mul_one]
        at hmem_ball
      have hk_ge : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
      linarith⟩
  have htendJ := hJ_coercive.comp htend_ray
  simp only [Function.comp_def, hconst] at htendJ
  exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds htendJ

/-- **Theorem 2.5**: Let $Y \subseteq \mathbb{R}^n$ ($n \ge 1$) be
nonempty closed convex, $\gamma : \mathbb{R}^n \to \mathbb{R}$ concave and continuous, and
$J : \mathbb{R}^n \to \mathbb{R}$ Fréchet differentiable, coercive, and have $L$-Lipschitz
gradient. For the perturbed kernel
$f(x, y) = J(x + y) - \frac{L}{2}\|y\|^2 + \gamma(y)$:
1. $\inf_{x \in \mathbb{R}^n} J(x) + \sup_{y \in Y} \left(-\frac{L}{2}\|y\|^2 + \gamma(y)\right) =
   \inf_{x \in \mathbb{R}^n} \sup_{y \in Y} f(x, y)$ in `EReal`,
2. $\sup_{y \in Y} \inf_{x \in \mathbb{R}^n} f(x, y) =
   \inf_{x \in \mathbb{R}^n} \sup_{y \in Y} f(x, y)$ in `EReal`,
3. $f$ admits a saddle point $(\bar{x}, \bar{y}) \in \mathbb{R}^n \times Y$. -/
theorem euclidean_perturbedProxShiftLagrangian_minimax
    {n : ℕ} [NeZero n]
    {Y : Set (EuclideanSpace ℝ (Fin n))}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ_conc : ConcaveOn ℝ Set.univ γ) (hγ_cont : Continuous γ)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ_diff : Differentiable ℝ J)
    (hJ_coercive : Filter.Tendsto J (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) Filter.atTop)
    {L : ℝ≥0} (hJ_lip : LipschitzWith L (gradient J)) :
    (erealInfOn Set.univ J + erealSupOn Y (fun y ↦ -((L : ℝ) / 2) * ‖y‖ ^ 2 + γ y) =
      erealMinimaxOn Set.univ Y (perturbedProxShiftLagrangian J γ L)) ∧
    (erealMaximinOn Set.univ Y (perturbedProxShiftLagrangian J γ L) =
      erealMinimaxOn Set.univ Y (perturbedProxShiftLagrangian J γ L)) ∧
    (∃ xBar : EuclideanSpace ℝ (Fin n), ∃ yBar ∈ Y,
      IsSaddlePointOn Set.univ Y (perturbedProxShiftLagrangian J γ L) xBar yBar) := by
  obtain ⟨xStar, hxStar_min⟩ :=
    exists_isMinOn_of_tendsto_cobounded_atTop hJ_diff.continuous hJ_coercive
  have hJ_bdd : BddBelow (Set.range J) := ⟨J xStar, by
    rintro _ ⟨x, rfl⟩
    exact hxStar_min (Set.mem_univ x)⟩
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ -((L : ℝ) / 2) * ‖y‖ ^ 2 + γ y
  have hsc_g : StrongConcaveOn Y (L : ℝ) g := by
    rw [strongConcaveOn_iff_convex]
    have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ g y + (L : ℝ) / 2 * ‖y‖ ^ 2) = γ := by
      funext y
      simp only [g]
      ring
    rw [hfun]
    exact hγ_conc.subset (Set.subset_univ Y) hY_conv
  have hg_cont : ContinuousOn g Y := by
    have hcont : Continuous g :=
      (continuous_const.mul (continuous_norm.pow 2)).add hγ_cont
    exact hcont.continuousOn
  have hL_pos : 0 < (L : ℝ) :=
    pos_of_tendsto_cobounded_atTop_lipschitzWith_gradient hJ_diff hJ_coercive hJ_lip
  obtain ⟨yBar, ⟨hyBar_mem, hyBar_max⟩, _⟩ :=
    Optimization.existsUnique_isMaxOn_of_strongConcaveOn hY_ne hY_closed hg_cont hsc_g hL_pos
  have hJ_lip_on : PaperLib.Optimization.IsLipschitzGradOn (L : ℝ) J (gradient J) Set.univ := by
    rw [PaperLib.Optimization.isLipschitzGradOn_def]
    refine ⟨L.coe_nonneg, fun x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
    · exact Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.1 (hJ_diff x).hasGradientAt
    · have hdist := hJ_lip.dist_le_mul x y
      rwa [dist_eq_norm, dist_eq_norm] at hdist
  set xBar : EuclideanSpace ℝ (Fin n) := xStar - yBar
  have hsaddle : IsSaddlePointOn Set.univ Y (perturbedProxShiftLagrangian J γ L) xBar yBar := by
    rw [isSaddlePointOn_iff_forall_le_and_forall_ge (Set.mem_univ xBar) hyBar_mem]
    refine ⟨fun y hy ↦ ?_, fun x _ ↦ ?_⟩
    · have hgrowth :=
        Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
          hsc_g hyBar_max hyBar_mem hy
      have hdesc := hJ_lip_on.apply_le_add_inner_add_div_norm_sq
        convex_univ (Set.mem_univ xStar) (Set.mem_univ (xBar + y))
      have hdiff_eq : (xBar + y) - xStar = y - yBar := by
        simp only [xBar]
        abel
      rw [hdiff_eq, gradient_eq_zero_of_isMinOn hxStar_min (hJ_diff xStar),
        inner_zero_left, add_zero] at hdesc
      have hg_diff : (L : ℝ) / 2 * ‖y - yBar‖ ^ 2 ≤
          (-((L : ℝ) / 2) * ‖yBar‖ ^ 2 + γ yBar) - (-((L : ℝ) / 2) * ‖y‖ ^ 2 + γ y) := hgrowth
      simp only [perturbedProxShiftLagrangian_def, xBar, sub_add_cancel]
      linarith
    · have hJ_le : J xStar ≤ J (x + yBar) := hxStar_min (Set.mem_univ (x + yBar))
      simp only [perturbedProxShiftLagrangian_def, xBar, sub_add_cancel]
      linarith
  have hminimax_eq : erealMaximinOn Set.univ Y (perturbedProxShiftLagrangian J γ L) =
      erealMinimaxOn Set.univ Y (perturbedProxShiftLagrangian J γ L) :=
    erealMaximinOn_eq_erealMinimaxOn_of_isSaddlePointOn (Set.mem_univ xBar) hyBar_mem hsaddle
  have hdecouple := erealMaximinOn_perturbedProxShiftLagrangian_eq hY_ne hJ_bdd L (γ := γ)
  exact ⟨hdecouple.symm.trans hminimax_eq, hminimax_eq, xBar, yBar, hyBar_mem, hsaddle⟩

end PerturbedMinimax

end Papers.arxiv_2510_26710
