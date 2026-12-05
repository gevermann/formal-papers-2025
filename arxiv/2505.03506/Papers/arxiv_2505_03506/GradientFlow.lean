module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojun Chen, C. T. Kelley, Lei Wang, "A
   New Complexity Result for Strongly Convex Optimization with Locally $\alpha$-H{\"o}lder
   Continuous Gradients", arXiv:2505.03506, https://arxiv.org/abs/2505.03506. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2505_03506.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Gradient Flow Well-Posedness, Exponential Convergence, and Trajectory Regularity

Formalization of Lemma 1 and Lemma 2 from
Chen–Kelley–Wang (`arXiv:2505.03506`):

1. **Unique global minimizer API (`MinimizerAPI`)**:
   `existsUnique_minimizer_of_strongConvex`, `strongConvexMinimizer`,
   `strongConvexMinimizer_isMinOn`, `strongConvexMinimizer_unique`, and
   `gradient_strongConvexMinimizer_eq_zero`.
2. **Lemma 1 (`GradientFlowExistence`)**:
   Existence, uniqueness on `[0, ∞)`, exponential convergence
   `‖u t - u_star‖ ≤ Real.exp (-μ * t) * ‖u₀ - u_star‖`, and trajectory boundedness for the
   negative gradient flow `du/dt = -∇ f(u)`, `u(0) = u₀` of a `μ`-strongly convex `C¹` function
   (`existsUnique_gradientFlowSolution`, `gradientFlowTraj`).
3. **Lemma 2 (`GradientFlowRegularity`)**:
   Uniform gradient bound `‖∇ f(u t)‖ ≤ M` along the trajectory
   (`exists_grad_bound_along_flow`), `M`-Lipschitz continuity on `[0, ∞)`
   (`norm_gradientFlow_sub_le`, `lipschitzOnWith_gradientFlow`), and forward Euler local truncation
   error bound `‖u t - τ • ∇ f(u t) - u (t + τ)‖ ≤ (β * M ^ α) * τ ^ (1 + α)` for `0 ≤ τ ≤ δ / M`
   (`forwardEuler_local_truncation_error`).

## Main declarations

- `existsUnique_minimizer_of_strongConvex`, `strongConvexMinimizer`,
  `strongConvexMinimizer_isMinOn`, `strongConvexMinimizer_unique`,
  `gradient_strongConvexMinimizer_eq_zero`.
- `norm_gradientFlowSolution_sub_le`, `existsUnique_gradientFlowSolution`, `gradientFlowTraj`,
  `gradientFlowTraj_isSolution`, `gradientFlowTraj_eq_of_isSolution`,
  `norm_gradientFlowTraj_sub_minimizer_le`.
- `exists_grad_bound_along_flow`, `norm_gradientFlow_sub_le`, `lipschitzOnWith_gradientFlow`,
  `forwardEuler_local_truncation_error_sharp`, `forwardEuler_local_truncation_error`.

## Source correspondence

- `Complexity.tex`, Section 2:
  - `existsUnique_minimizer_of_strongConvex`, `strongConvexMinimizer`,
    `existsUnique_gradientFlowSolution`, `gradientFlowTraj`.
- `Complexity.tex`, Section 3:
  - Part 1: `exists_grad_bound_along_flow`.
  - Part 2: `norm_gradientFlow_sub_le`, `lipschitzOnWith_gradientFlow`.
  - Part 3: `forwardEuler_local_truncation_error_sharp`, `forwardEuler_local_truncation_error`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2505_03506

/-! ### 1. Unique Minimizer API for Strongly Convex Functions -/

section MinimizerAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- A `μ`-strongly convex function (`μ > 0`) on a finite-dimensional real inner product space
attains a unique global minimum. -/
theorem existsUnique_minimizer_of_strongConvex {f : H → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) :
    ∃! u_star : H, IsMinOn f Set.univ u_star :=
  existsUnique_isMinOn_of_strongConvexOn hμ hf

/-- The unique global minimizer `u*` of a `μ`-strongly convex function (`μ > 0`). -/
noncomputable def strongConvexMinimizer {f : H → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) : H :=
  (existsUnique_minimizer_of_strongConvex hμ hf).choose

/-- `strongConvexMinimizer hμ hf` minimizes `f` globally on `Set.univ`. -/
theorem strongConvexMinimizer_isMinOn {f : H → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) :
    IsMinOn f Set.univ (strongConvexMinimizer hμ hf) :=
  (existsUnique_minimizer_of_strongConvex hμ hf).choose_spec.1

/-- Any global minimizer of `f` equals `strongConvexMinimizer hμ hf`. -/
theorem strongConvexMinimizer_unique {f : H → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) {u : H}
    (hu : IsMinOn f Set.univ u) :
    u = strongConvexMinimizer hμ hf :=
  (existsUnique_minimizer_of_strongConvex hμ hf).choose_spec.2 u hu

/-- First-order optimality condition: the gradient of a `C¹` strongly convex function vanishes at
its unique global minimizer. -/
theorem gradient_strongConvexMinimizer_eq_zero {f : H → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hf1 : ContDiff ℝ 1 f) :
    gradient f (strongConvexMinimizer hμ hf) = 0 :=
  (isMinOn_iff_gradient_eq_zero_of_convexOn (hf.convexOn fun _ ↦ by positivity)
    (fun x ↦ (hf1.differentiable one_ne_zero x).hasGradientAt)
    (strongConvexMinimizer hμ hf)).mp (strongConvexMinimizer_isMinOn hμ hf)

end MinimizerAPI

/-! ### 2. Lemma 1: Existence, Uniqueness, Exponential Convergence, and Boundedness -/

section GradientFlowExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma continuous_gradient_of_contDiff {f : H → ℝ} (hf1 : ContDiff ℝ 1 f) :
    Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ H).symm.continuous.comp (hf1.continuous_fderiv one_ne_zero)

private lemma inner_gradient_sub_ge {f : H → ℝ} {μ : ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hf1 : ContDiff ℝ 1 f) (x y : H) :
    μ * ‖y - x‖ ^ 2 ≤ ⟪gradient f y - gradient f x, y - x⟫_ℝ :=
  (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ (hf1.differentiable one_ne_zero z).hasGradientAt)).mp
    hf x (mem_univ x) y (mem_univ y)

private lemma exists_gradientFlowSolution {f : H → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hf1 : ContDiff ℝ 1 f) (u₀ : H) :
    ∃ u : ℝ → H, IsGradientFlowSolution f u₀ u := by
  have hv_cont : Continuous (fun x : H ↦ -gradient f x) :=
    (continuous_gradient_of_contDiff hf1).neg
  have hW : ∀ x : H, HasFDerivAt f (innerSL ℝ (gradient f x)) x := fun x ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf1.differentiable one_ne_zero x).hasGradientAt
  have hWv : ∀ x : H, innerSL ℝ (gradient f x) (-gradient f x) ≤ 0 := fun x ↦ by
    rw [innerSL_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]
    exact neg_nonpos.mpr (sq_nonneg _)
  have hsublevel : IsCompact {x : H | (0 : H →L[ℝ] ℝ) x = (0 : H →L[ℝ] ℝ) u₀ ∧ f x ≤ f u₀} := by
    have heq : {x : H | (0 : H →L[ℝ] ℝ) x = (0 : H →L[ℝ] ℝ) u₀ ∧ f x ≤ f u₀} =
        {x : H | f x ≤ f u₀} := by
      ext x; simp
    rw [heq]
    exact isCompact_sublevel_of_strongConvexOn hμ hf (f u₀)
  obtain ⟨u, hu0, hu⟩ := ODE.exists_globalForward_of_continuous_lyapunov hv_cont hW hWv 0
    (fun _ ↦ rfl) hsublevel
  exact ⟨u, hu0, fun t ht ↦ ⟨(hu t ht).2.2.1, (hu t ht).2.2.2⟩⟩

/-- Exponential contraction between any two forward solutions of the gradient flow `du/dt = -∇ f(u)`
for a `μ`-strongly convex `C¹` objective `f`. -/
theorem norm_gradientFlowSolution_sub_le {f : H → ℝ} {μ : ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hf1 : ContDiff ℝ 1 f)
    {u₀ v₀ : H} {u v : ℝ → H}
    (hu : IsGradientFlowSolution f u₀ u) (hv : IsGradientFlowSolution f v₀ v)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖u t - v t‖ ≤ Real.exp (-μ * t) * ‖u₀ - v₀‖ := by
  let V : ℝ → ℝ := fun s ↦ ‖u s - v s‖ ^ 2
  let V' : ℝ → ℝ := fun s ↦ 2 * ⟪u s - v s, (-gradient f (u s)) - (-gradient f (v s))⟫_ℝ
  have hV_cont : ContinuousOn V (Set.Ici 0) := (hu.continuousOn.sub hv.continuousOn).norm.pow 2
  have hV_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦
    ODE.hasDerivWithinAt_norm_sq
      (((hu.hasDerivWithinAt hs).sub (hv.hasDerivWithinAt hs)).mono (Ici_subset_Ici.mpr hs))
  have hV_le : ∀ s ∈ Set.Ici (0 : ℝ), V' s ≤ -(2 * μ) * V s := fun s _ ↦ by
    have hsc := inner_gradient_sub_ge hf hf1 (v s) (u s)
    have hinner : ⟪u s - v s, (-gradient f (u s)) - (-gradient f (v s))⟫_ℝ =
        -⟪gradient f (u s) - gradient f (v s), u s - v s⟫_ℝ := by
      rw [real_inner_comm]
      have hvec : (-gradient f (u s)) - (-gradient f (v s)) =
          -(gradient f (u s) - gradient f (v s)) := by
        abel
      rw [hvec, inner_neg_left]
    dsimp [V', V]
    linarith
  have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 2 * μ)
    hV_cont hV_deriv hV_le ht
  rw [sub_zero] at hbound
  refine le_of_sq_le_sq ?_ (by positivity)
  have hexp_sq : (Real.exp (-μ * t)) ^ 2 = Real.exp (-(2 * μ) * t) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc ‖u t - v t‖ ^ 2 ≤ ‖u₀ - v₀‖ ^ 2 * Real.exp (-(2 * μ) * t) := by
        simpa only [V, hu.apply_zero, hv.apply_zero] using hbound
    _ = (Real.exp (-μ * t) * ‖u₀ - v₀‖) ^ 2 := by
        rw [mul_pow, hexp_sq, mul_comm]

private lemma isGradientFlowSolution_const_minimizer {f : H → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hf1 : ContDiff ℝ 1 f) :
    IsGradientFlowSolution f (strongConvexMinimizer hμ hf)
      (fun _ ↦ strongConvexMinimizer hμ hf) := by
  refine ⟨rfl, fun t _ ↦ ?_⟩
  have hgrad0 : -gradient f (strongConvexMinimizer hμ hf) = 0 := by
    rw [gradient_strongConvexMinimizer_eq_zero hμ hf hf1, neg_zero]
  rw [hgrad0]
  exact ⟨(hasDerivAt_const t (strongConvexMinimizer hμ hf)).hasDerivWithinAt,
    fun _ ↦ hasDerivAt_const t (strongConvexMinimizer hμ hf)⟩

/-- **Lemma 1**: Suppose `f : H → ℝ` is `μ`-strongly convex (`μ > 0`) and
continuously differentiable, and let `u*` be its unique global minimizer. For every initial point
`u₀ : H`:
(a) There exists a global forward solution `u : ℝ → H` on `[0, ∞)` to `du/dt = -∇ f(u)`,
    `u(0) = u₀`;
(b) The solution is unique on `[0, ∞)`;
(c) Every solution satisfies `‖u t - u*‖ ≤ Real.exp (-μ * t) * ‖u₀ - u*‖` for all `t ≥ 0`;
(d) The trajectory images `u '' Set.Ioi 0` and `u '' Set.Ici 0` are bounded. -/
theorem existsUnique_gradientFlowSolution {f : H → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hf1 : ContDiff ℝ 1 f) (u₀ : H) :
    (∃ u : ℝ → H, IsGradientFlowSolution f u₀ u) ∧
      (∀ u v : ℝ → H, IsGradientFlowSolution f u₀ u → IsGradientFlowSolution f u₀ v →
        Set.EqOn v u (Set.Ici 0)) ∧
      (∀ u : ℝ → H, IsGradientFlowSolution f u₀ u →
        ∀ t : ℝ, 0 ≤ t →
          ‖u t - strongConvexMinimizer hμ hf‖ ≤
            Real.exp (-μ * t) * ‖u₀ - strongConvexMinimizer hμ hf‖) ∧
      (∀ u : ℝ → H, IsGradientFlowSolution f u₀ u →
        Bornology.IsBounded (u '' Set.Ioi 0) ∧ Bornology.IsBounded (u '' Set.Ici 0)) := by
  refine ⟨exists_gradientFlowSolution hμ hf hf1 u₀, ?_, ?_, ?_⟩
  · intro u v hu hv t ht
    have hle := norm_gradientFlowSolution_sub_le hf hf1 hv hu ht
    rw [sub_self, norm_zero, mul_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  · intro u hu t ht
    exact norm_gradientFlowSolution_sub_le hf hf1 hu
      (isGradientFlowSolution_const_minimizer hμ hf hf1) ht
  · intro u hu
    let u_star := strongConvexMinimizer hμ hf
    have hsub : u '' Set.Ici 0 ⊆ Metric.closedBall u_star ‖u₀ - u_star‖ := by
      rintro _ ⟨t, ht, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hexp_le : Real.exp (-μ * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) ht)
      calc ‖u t - u_star‖ ≤ Real.exp (-μ * t) * ‖u₀ - u_star‖ :=
            norm_gradientFlowSolution_sub_le hf hf1 hu
              (isGradientFlowSolution_const_minimizer hμ hf hf1) ht
        _ ≤ 1 * ‖u₀ - u_star‖ := mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
        _ = ‖u₀ - u_star‖ := one_mul _
    have hbdd_Ici : Bornology.IsBounded (u '' Set.Ici 0) :=
      Metric.isBounded_closedBall.subset hsub
    exact ⟨hbdd_Ici.subset (Set.image_mono Set.Ioi_subset_Ici_self), hbdd_Ici⟩

/-- The unique forward solution `u : ℝ → H` on `[0, ∞)` of the gradient flow `du/dt = -∇ f(u)`
starting at `u₀`. -/
noncomputable def gradientFlowTraj {f : H → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hf1 : ContDiff ℝ 1 f)
    (u₀ : H) : ℝ → H :=
  (existsUnique_gradientFlowSolution hμ hf hf1 u₀).1.choose

/-- `gradientFlowTraj hμ hf hf1 u₀` satisfies `IsGradientFlowSolution f u₀`. -/
theorem gradientFlowTraj_isSolution {f : H → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hf1 : ContDiff ℝ 1 f) (u₀ : H) :
    IsGradientFlowSolution f u₀ (gradientFlowTraj hμ hf hf1 u₀) :=
  (existsUnique_gradientFlowSolution hμ hf hf1 u₀).1.choose_spec

/-- Any forward solution `v` starting at `u₀` agrees with `gradientFlowTraj hμ hf hf1 u₀` on
`[0, ∞)`. -/
theorem gradientFlowTraj_eq_of_isSolution {f : H → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hf1 : ContDiff ℝ 1 f)
    {u₀ : H} {v : ℝ → H} (hv : IsGradientFlowSolution f u₀ v) :
    Set.EqOn v (gradientFlowTraj hμ hf hf1 u₀) (Set.Ici 0) :=
  (existsUnique_gradientFlowSolution hμ hf hf1 u₀).2.1 _ _
    (gradientFlowTraj_isSolution hμ hf hf1 u₀) hv

/-- Exponential convergence of `gradientFlowTraj hμ hf hf1 u₀` to `strongConvexMinimizer hμ hf`. -/
theorem norm_gradientFlowTraj_sub_minimizer_le {f : H → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hf1 : ContDiff ℝ 1 f)
    (u₀ : H) {t : ℝ} (ht : 0 ≤ t) :
    ‖gradientFlowTraj hμ hf hf1 u₀ t - strongConvexMinimizer hμ hf‖ ≤
      Real.exp (-μ * t) * ‖u₀ - strongConvexMinimizer hμ hf‖ :=
  (existsUnique_gradientFlowSolution hμ hf hf1 u₀).2.2.1 _
    (gradientFlowTraj_isSolution hμ hf hf1 u₀) t ht

end GradientFlowExistence

/-! ### 3. Lemma 2: Gradient Bound, Lipschitz Continuity, and Truncation Error -/

section GradientFlowRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Lemma 2, Part 1**: Under Assumption 1, there exists `M > 0` such that
`‖∇ f(u(t))‖ ≤ M` for all `t ≥ 0` along any gradient flow solution `u`. -/
theorem exists_grad_bound_along_flow {f : H → ℝ} {μ α β δ : ℝ}
    (h : StrongConvexGradientAssumptions f μ α β δ) {u₀ : H} {u : ℝ → H}
    (hu : IsGradientFlowSolution f u₀ u) :
    ∃ M > 0, ∀ t ≥ 0, ‖gradient f (u t)‖ ≤ M := by
  have hbdd : Bornology.IsBounded (u '' Set.Ici 0) :=
    ((existsUnique_gradientFlowSolution h.mu_pos h.strongConvexOn h.contDiff u₀).2.2.2 u hu).2
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : H)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : H) R).exists_bound_of_continuousOn
    h.continuous_gradient.continuousOn
  refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
  exact (hM₀ (u t) (hR (Set.mem_image_of_mem u ht))).trans (le_max_left _ _)

/-- **Lemma 2, Part 2 (`\label{le:Holder}`, norm inequality)**: If `‖∇ f(u(t))‖ ≤ M` for all
`t ≥ 0`, then `‖u(t) - u(w)‖ ≤ M * |t - w|` for all `t, w ≥ 0`. -/
theorem norm_gradientFlow_sub_le {f : H → ℝ} {u₀ : H} {u : ℝ → H}
    (hu : IsGradientFlowSolution f u₀ u) {M : ℝ}
    (hgrad : ∀ t ≥ 0, ‖gradient f (u t)‖ ≤ M)
    {t w : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ w) :
    ‖u t - u w‖ ≤ M * |t - w| := by
  have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ hu.hasDerivWithinAt hs)
    (fun s hs ↦ by simpa only [norm_neg] using hgrad s hs)
    hw ht
  simpa only [Real.norm_eq_abs] using hmvt

/-- **Lemma 2, Part 2 (`\label{le:Holder}`, `LipschitzOnWith`)**: If `0 ≤ M` and
`‖∇ f(u(t))‖ ≤ M` for all `t ≥ 0`, then `u` is `M`-Lipschitz on `[0, ∞)`. -/
theorem lipschitzOnWith_gradientFlow {f : H → ℝ} {u₀ : H} {u : ℝ → H}
    (hu : IsGradientFlowSolution f u₀ u) {M : ℝ} (hM : 0 ≤ M)
    (hgrad : ∀ t ≥ 0, ‖gradient f (u t)‖ ≤ M) :
    LipschitzOnWith M.toNNReal u (Set.Ici 0) :=
  LipschitzOnWith.of_dist_le_mul fun t ht w hw ↦ by
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal M hM]
    exact norm_gradientFlow_sub_le hu hgrad ht hw

/-- **Lemma 2, Part 3 (`\label{le:Holder}`, integrated form)**: Under Assumption 1, if `0 < M` and
`‖∇ f(u(t))‖ ≤ M` for all `t ≥ 0`, then for every `t ≥ 0` and every `τ` with `0 ≤ τ ≤ δ / M`,
the forward Euler local truncation error satisfies
`‖u(t) - τ • ∇ f(u(t)) - u(t + τ)‖ ≤ (β * M ^ α / (1 + α)) * τ ^ (1 + α)`. -/
theorem forwardEuler_local_truncation_error_sharp {f : H → ℝ} {μ α β δ : ℝ}
    (h : StrongConvexGradientAssumptions f μ α β δ) {u₀ : H} {u : ℝ → H}
    (hu : IsGradientFlowSolution f u₀ u) {M : ℝ} (hM : 0 < M)
    (hgrad : ∀ t ≥ 0, ‖gradient f (u t)‖ ≤ M)
    {t τ : ℝ} (ht : 0 ≤ t) (hτ0 : 0 ≤ τ) (hτ : τ ≤ δ / M) :
    ‖u t - τ • gradient f (u t) - u (t + τ)‖ ≤ (β * M ^ α / (1 + α)) * τ ^ (1 + α) := by
  let φ : ℝ → H := fun s ↦ u s + (s - t) • gradient f (u t)
  let φ' : ℝ → H := fun s ↦ -gradient f (u s) + gradient f (u t)
  let ψ : ℝ → ℝ := fun s ↦ (β * M ^ α / (1 + α)) * (s - t) ^ (1 + α)
  let ψ' : ℝ → ℝ := fun s ↦ β * M ^ α * (s - t) ^ α
  have h1α_pos : 0 < 1 + α := by linarith [h.alpha_pos]
  have hsub : Set.Icc t (t + τ) ⊆ Set.Ici (0 : ℝ) := fun s hs ↦ ht.trans hs.1
  have hφ_deriv : ∀ s ∈ Set.Icc t (t + τ), HasDerivWithinAt φ (φ' s) (Set.Icc t (t + τ)) s := by
    intro s hs
    have hu_d : HasDerivWithinAt u (-gradient f (u s)) (Set.Icc t (t + τ)) s :=
      (hu.hasDerivWithinAt (hsub hs)).mono hsub
    have hlin_d : HasDerivWithinAt (fun r : ℝ ↦ (r - t) • gradient f (u t))
        (gradient f (u t)) (Set.Icc t (t + τ)) s := by
      simpa only [one_smul] using
        (((hasDerivAt_id' s).sub_const t).smul_const (gradient f (u t))).hasDerivWithinAt
    exact hu_d.add hlin_d
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := by
    intro s
    have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ (1 + α)) ((1 + α) * (s - t) ^ (1 + α - 1)) (s - t) :=
      Real.hasDerivAt_rpow_const (Or.inr (by linarith [h.alpha_pos]))
    have hcomp : HasDerivAt ((fun r : ℝ ↦ r ^ (1 + α)) ∘ fun r : ℝ ↦ r - t)
        (((1 + α) * (s - t) ^ (1 + α - 1)) * 1) s :=
      hrpow.comp s ((hasDerivAt_id' s).sub_const t)
    have hmul := hcomp.const_mul (β * M ^ α / (1 + α))
    dsimp [ψ] at hmul
    convert hmul using 1
    dsimp [ψ']
    have hexp : 1 + α - 1 = α := by ring
    rw [hexp]
    field_simp [h1α_pos.ne']
  have hφ_bound : ∀ s ∈ Set.Icc t (t + τ), ‖φ' s‖ ≤ ψ' s := by
    intro s hs
    have hst : 0 ≤ s - t := sub_nonneg.mpr hs.1
    have hdist_le : ‖u s - u t‖ ≤ M * (s - t) := by
      calc ‖u s - u t‖ ≤ M * |s - t| := norm_gradientFlow_sub_le hu hgrad (hsub hs) ht
        _ = M * (s - t) := by rw [abs_of_nonneg hst]
    have hdist_δ : ‖u s - u t‖ ≤ δ := by
      calc ‖u s - u t‖ ≤ M * (s - t) := hdist_le
        _ ≤ M * τ := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hM.le
        _ ≤ M * (δ / M) := mul_le_mul_of_nonneg_left hτ hM.le
        _ = δ := mul_div_cancel₀ δ hM.ne'
    have hrpow : ‖u s - u t‖ ^ α ≤ M ^ α * (s - t) ^ α := by
      calc ‖u s - u t‖ ^ α ≤ (M * (s - t)) ^ α :=
            Real.rpow_le_rpow (norm_nonneg _) hdist_le h.alpha_pos.le
        _ = M ^ α * (s - t) ^ α := Real.mul_rpow hM.le hst
    have hnorm_eq : ‖φ' s‖ = ‖gradient f (u s) - gradient f (u t)‖ := by
      have hvec : φ' s = -(gradient f (u s) - gradient f (u t)) := by
        dsimp [φ']; abel
      rw [hvec, norm_neg]
    calc ‖φ' s‖ = ‖gradient f (u s) - gradient f (u t)‖ := hnorm_eq
      _ ≤ β * ‖u s - u t‖ ^ α := h.locallyHolderUniform.apply_le hdist_δ
      _ ≤ β * (M ^ α * (s - t) ^ α) := mul_le_mul_of_nonneg_left hrpow h.beta_pos.le
      _ = ψ' s := by dsimp [ψ']; ring
  let v : H := φ (t + τ) - φ t
  let g : ℝ → ℝ := fun s ↦ ‖v‖ * ψ s - ⟪v, φ s - φ t⟫_ℝ
  let g' : ℝ → ℝ := fun s ↦ ‖v‖ * ψ' s - ⟪v, φ' s⟫_ℝ
  have hg_cont : ContinuousOn g (Set.Icc t (t + τ)) := by
    refine (continuousOn_const.mul (fun s _ ↦ (hψ_deriv s).continuousAt.continuousWithinAt)).sub ?_
    exact continuousOn_const.inner
      (ContinuousOn.sub (fun s hs ↦ (hφ_deriv s hs).continuousWithinAt) continuousOn_const)
  have hg_deriv : ∀ s ∈ interior (Set.Icc t (t + τ)),
      HasDerivWithinAt g (g' s) (interior (Set.Icc t (t + τ))) s := by
    intro s hs
    have hs_icc : s ∈ Set.Icc t (t + τ) := interior_subset hs
    have h1 : HasDerivWithinAt (fun r ↦ ‖v‖ * ψ r) (‖v‖ * ψ' s)
        (interior (Set.Icc t (t + τ))) s :=
      ((hψ_deriv s).const_mul ‖v‖).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun r ↦ ⟪v, φ r - φ t⟫_ℝ) ⟪v, φ' s⟫_ℝ
        (interior (Set.Icc t (t + τ))) s := by
      have hin : HasDerivWithinAt (fun r ↦ (innerSL ℝ v) (φ r - φ t)) ((innerSL ℝ v) (φ' s))
          (interior (Set.Icc t (t + τ))) s :=
        (innerSL ℝ v).hasFDerivAt.comp_hasDerivWithinAt s
          (((hφ_deriv s hs_icc).sub_const (φ t)).mono interior_subset)
      simpa only [innerSL_apply_apply] using hin
    exact h1.sub h2
  have hg_nonneg : ∀ s ∈ interior (Set.Icc t (t + τ)), 0 ≤ g' s := by
    intro s hs
    have hs_icc : s ∈ Set.Icc t (t + τ) := interior_subset hs
    have hcs : ⟪v, φ' s⟫_ℝ ≤ ‖v‖ * ‖φ' s‖ := real_inner_le_norm v (φ' s)
    have hmul : ‖v‖ * ‖φ' s‖ ≤ ‖v‖ * ψ' s :=
      mul_le_mul_of_nonneg_left (hφ_bound s hs_icc) (norm_nonneg v)
    dsimp [g']
    linarith
  have hg_mono : MonotoneOn g (Set.Icc t (t + τ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t (t + τ)) hg_cont hg_deriv hg_nonneg
  have hgt_le := hg_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : t ≤ t + τ)
  have hgt_eq : g t = 0 := by
    dsimp [g, ψ]
    simp [Real.zero_rpow h1α_pos.ne']
  have hgtau_eq : g (t + τ) = ‖v‖ * ψ (t + τ) - ‖v‖ ^ 2 := by
    dsimp [g, v]
    rw [real_inner_self_eq_norm_sq]
  rw [hgt_eq, hgtau_eq] at hgt_le
  have hnorm_v : ‖v‖ ≤ ψ (t + τ) := by
    rcases eq_or_ne v 0 with hv0 | hv0
    · rw [hv0, norm_zero]
      dsimp [ψ]
      rw [add_sub_cancel_left]
      have hpos : 0 ≤ β * M ^ α / (1 + α) := by
        have h1 : 0 ≤ β * M ^ α := mul_nonneg h.beta_pos.le (Real.rpow_nonneg hM.le α)
        exact div_nonneg h1 h1α_pos.le
      exact mul_nonneg hpos (Real.rpow_nonneg hτ0 _)
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      nlinarith
  have hdiff : ‖v‖ = ‖u t - τ • gradient f (u t) - u (t + τ)‖ := by
    have hvec : v = -(u t - τ • gradient f (u t) - u (t + τ)) := by
      dsimp [v, φ]
      simp only [add_sub_cancel_left, sub_self, zero_smul, add_zero]
      abel
    rw [hvec, norm_neg]
  rw [← hdiff]
  simpa only [ψ, add_sub_cancel_left] using hnorm_v

/-- **Lemma 2, Part 3**: Under Assumption 1, if `0 < M` and
`‖∇ f(u(t))‖ ≤ M` for all `t ≥ 0`, then for every `t ≥ 0` and every `τ` with `0 ≤ τ ≤ δ / M`,
the forward Euler local truncation error satisfies
`‖u(t) - τ • ∇ f(u(t)) - u(t + τ)‖ ≤ (β * M ^ α) * τ ^ (1 + α)`. -/
theorem forwardEuler_local_truncation_error {f : H → ℝ} {μ α β δ : ℝ}
    (h : StrongConvexGradientAssumptions f μ α β δ) {u₀ : H} {u : ℝ → H}
    (hu : IsGradientFlowSolution f u₀ u) {M : ℝ} (hM : 0 < M)
    (hgrad : ∀ t ≥ 0, ‖gradient f (u t)‖ ≤ M)
    {t τ : ℝ} (ht : 0 ≤ t) (hτ0 : 0 ≤ τ) (hτ : τ ≤ δ / M) :
    ‖u t - τ • gradient f (u t) - u (t + τ)‖ ≤ (β * M ^ α) * τ ^ (1 + α) := by
  refine (forwardEuler_local_truncation_error_sharp h hu hM hgrad ht hτ0 hτ).trans ?_
  have hnum : 0 ≤ β * M ^ α := mul_nonneg h.beta_pos.le (Real.rpow_nonneg hM.le α)
  have hdiv : β * M ^ α / (1 + α) ≤ β * M ^ α :=
    div_le_self hnum (by linarith [h.alpha_pos])
  exact mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hτ0 _)

end GradientFlowRegularity

end Papers.arxiv_2505_03506
