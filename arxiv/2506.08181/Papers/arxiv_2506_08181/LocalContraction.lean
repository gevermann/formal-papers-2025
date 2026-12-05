module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Gonçalves, Max L. N.
   Gonçalves, Jefferson G. Melo, "A Cubic Regularization Method for Multiobjective
   Optimization", arXiv:2506.08181 (v1), https://arxiv.org/abs/2506.08181. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08181.GlobalConvergence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.CauSeqFilter

/-!
# Local Strong Convexity, Gradient Contraction, and Convergence to Local Pareto Efficiency

This module formalizes the local assumptions, level-set strong convexity bounds, quadratic
weighted-gradient contraction, and full-sequence convergence to local Pareto efficiency from
Subsection 3.2 of `arXiv:2506.08181v1` over `EuclideanSpace ℝ (Fin n)`, proved under standard Lean
axioms:

- **Second-order scalarization sufficiency for local Pareto efficiency**: strict local minimality
  `strictLocalMin_of_grad_eq_zero_of_hessianOp_pos` for `C^2` scalar functions with vanishing
  gradient and positive-definite `hessianOp`, and local efficiency bridge
  `isLocallyEfficient_of_scalar_strictLocalMin` landing in canonical
  `Multiobjective.IsLocallyEfficient Set.univ F xStar`.
- **Level-set strong convexity (`HasLevelSetStrongHessian`, `HasPaperA3`) and local derivative
  accuracy (`HasLocalInexactCondition`, `HasExactDerivatives`)**: both the general `t₀ ≥ 1`
  telescoping level-set condition `HasLevelSetStrongHessian` and the literal initial-step formula
  `HasPaperA3` (agreeing at `t₀ = 1` via `HasPaperA3.to_hasLevelSetStrongHessian_of_t0_eq_one`),
  weighted gradient sequences `MCRMTrace.gSeq` and `MCRMTrace.gTildeSeq`, local inexact Hessian
  residual condition `HasLocalInexactCondition`, exact derivative specialization
  `HasExactDerivatives`, and contraction constant `localC`.
- **Tail strong convexity, quadratic gradient contraction, and local Pareto convergence**:
  nonmonotone telescoping level-set bound `apply_le_of_ge_t0`, tail Hessian coercivity
  `hessianOp_ge_mu_of_ge_t0`, step-to-gradient and quadratic contraction bounds
  `local_step_and_quad_decrease`, and full-sequence convergence
  `exists_limit_isLocallyEfficient_of_local` (together with its `t₀ = 1` literal specialization
  `exists_limit_isLocallyEfficient_of_hasPaperA3_one`).

## Main declarations

- `Papers.arxiv_2506_08181.strictLocalMin_of_grad_eq_zero_of_hessianOp_pos`,
  `Papers.arxiv_2506_08181.isLocallyEfficient_of_scalar_strictLocalMin`
- `Papers.arxiv_2506_08181.HasLevelSetStrongHessian`,
  `Papers.arxiv_2506_08181.HasPaperA3`,
  `Papers.arxiv_2506_08181.HasPaperA3.to_hasLevelSetStrongHessian_of_t0_eq_one`
- `Papers.arxiv_2506_08181.MCRMTrace.gSeq`,
  `Papers.arxiv_2506_08181.MCRMTrace.gTildeSeq`,
  `Papers.arxiv_2506_08181.HasLocalInexactCondition`,
  `Papers.arxiv_2506_08181.HasExactDerivatives`,
  `Papers.arxiv_2506_08181.localC`
- `Papers.arxiv_2506_08181.apply_le_of_ge_t0`,
  `Papers.arxiv_2506_08181.hessianOp_ge_mu_of_ge_t0`,
  `Papers.arxiv_2506_08181.local_step_and_quad_decrease`,
  `Papers.arxiv_2506_08181.exists_limit_isLocallyEfficient_of_local`,
  `Papers.arxiv_2506_08181.exists_limit_isLocallyEfficient_of_hasPaperA3_one`

## Source correspondence

Anchored to `manuscript_mcrm.tex` (`arXiv:2506.08181v1`,
Subsection 3.2 `\label{sec:local}`, lines 732–841):
- Assumption **(A3)** and tail strong convexity `\label{ineq:nabla2F defpositiva}` (lines 737–755):
  `HasLevelSetStrongHessian`, `HasPaperA3`, `HasPaperA3.to_hasLevelSetStrongHessian_of_t0_eq_one`,
  `apply_le_of_ge_t0`, `hessianOp_ge_mu_of_ge_t0`.
- Assumption **(A4)** and weighted gradient sequences `\label{ineq:ApproxGrad-Hess12}`,
  `\label{def:gt-Deltaxt}` (lines 761–769, 863, 928–929):
  `MCRMTrace.gSeq`, `MCRMTrace.gTildeSeq`, `HasLocalInexactCondition`, `HasExactDerivatives`,
  `HasExactDerivatives.to_hasLocalInexactCondition`, `localC`.
- Theorem 3.6 (`\label{thm:3.3}`, lines 779–841; note the shared
  SIAM `[theorem]` counter across Section 3):
  `strictLocalMin_of_grad_eq_zero_of_hessianOp_pos`,
  `isLocallyEfficient_of_scalar_strictLocalMin`,
  `local_step_and_quad_decrease`,
  `exists_limit_isLocallyEfficient_of_local`,
  `exists_limit_isLocallyEfficient_of_hasPaperA3_one`.

## Formalization Notes

See `README.md#formalization-notes` (Item 1) regarding the telescoping boundary term
`(σ_{t₀} / 12) * ‖x_{t₀} - x_{t₀ - 1}‖^3` vs. `(σ₁ / 12) * ‖x₁ - x₀‖^3` in **(A3)** when `t₀ > 1`.
-/

public section

namespace Papers.arxiv_2506_08181

open Filter Set
open scoped Topology BigOperators RealInnerProductSpace InnerProductSpace Gradient ContDiff

section SecondOrderEfficiencyAndLocalAssumptions

/-- Continuous differentiability of `gradient q` when `q : EuclideanSpace ℝ (Fin n) → ℝ` is
`C^2`. -/
private theorem contDiff_one_gradient_of_contDiff_two {n : ℕ}
    {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : ContDiff ℝ 2 q) :
    ContDiff ℝ 1 (gradient q) := by
  let toDualInv :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  have heq : gradient q = toDualInv ∘ fderiv ℝ q := rfl
  rw [heq]
  exact toDualInv.contDiff.comp (hq.fderiv_right (m := 1) (by norm_num))

/-- Second-order sufficient condition on a twice continuously differentiable scalar function `q`
for `xStar` to be a strict local minimizer: if `gradient q xStar = 0` and
`∀ v, μ * ‖v‖ ^ 2 ≤ ⟪hessianOp q xStar v, v⟫_ℝ` with `0 < μ`, then `q xStar < q y` for all
`y ≠ xStar` in an open ball around `xStar`. -/
theorem strictLocalMin_of_grad_eq_zero_of_hessianOp_pos {n : ℕ}
    {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : ContDiff ℝ 2 q)
    {xStar : EuclideanSpace ℝ (Fin n)} (hgrad0 : gradient q xStar = 0)
    {μ : ℝ} (hμ : 0 < μ)
    (hhess : ∀ v : EuclideanSpace ℝ (Fin n), μ * ‖v‖ ^ 2 ≤ ⟪hessianOp q xStar v, v⟫_ℝ) :
    ∃ r > 0, ∀ y ∈ Metric.ball xStar r, y ≠ xStar → q xStar < q y := by
  have hcd_grad : ContDiff ℝ 1 (gradient q) := contDiff_one_gradient_of_contDiff_two hq
  have hcont_hess : Continuous (hessianOp q) := by
    have heq : hessianOp q = fun z ↦ fderiv ℝ (gradient q) z := funext (hessianOp_def q)
    rw [heq]
    exact hcd_grad.continuous_fderiv (by norm_num)
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    (Metric.continuousAt_iff.mp (hcont_hess.continuousAt (x := xStar))) (μ / 2) (half_pos hμ)
  refine ⟨r, hr_pos, fun y hy_ball hne ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ q (xStar + t • (y - xStar))
  let dφ : ℝ → ℝ := fun t ↦ ⟪gradient q (xStar + t • (y - xStar)), y - xStar⟫_ℝ
  have hq_diff : Differentiable ℝ q := hq.differentiable (by norm_num)
  have hgrad_diff : Differentiable ℝ (gradient q) := hcd_grad.differentiable (by norm_num)
  have hpath : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ xStar + s • (y - xStar)) (y - xStar) t := by
    intro t
    have h0 : HasDerivAt (fun s : ℝ ↦ s • (y - xStar)) ((1 : ℝ) • (y - xStar)) t :=
      (hasDerivAt_id' t).smul_const (y - xStar)
    rw [one_smul] at h0
    exact h0.const_add xStar
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (dφ t) t := by
    intro t
    have hg := (hq_diff (xStar + t • (y - xStar))).hasGradientAt.hasFDerivAt
    have hc := hg.comp_hasDerivAt t (hpath t)
    simpa only [φ, dφ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using hc
  have hdφ_deriv : ∀ t : ℝ, HasDerivAt dφ
      ⟪hessianOp q (xStar + t • (y - xStar)) (y - xStar), y - xStar⟫_ℝ t := by
    intro t
    have hg : HasDerivAt (fun s : ℝ ↦ gradient q (xStar + s • (y - xStar)))
        (hessianOp q (xStar + t • (y - xStar)) (y - xStar)) t := by
      have hc := ((hgrad_diff (xStar + t • (y - xStar))).hasFDerivAt).comp_hasDerivAt t (hpath t)
      simpa only [Function.comp_def, hessianOp_def] using hc
    simpa only [dφ, inner_zero_right, zero_add] using
      hg.inner (𝕜 := ℝ) (hasDerivAt_const t (y - xStar))
  have hcont_ddφ : Continuous (fun t : ℝ ↦
      ⟪hessianOp q (xStar + t • (y - xStar)) (y - xStar), y - xStar⟫_ℝ) := by
    refine Continuous.inner ?_ continuous_const
    exact (hcont_hess.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const
  have hcont_dφ : Continuous dφ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hdφ_deriv t).continuousAt
  have hφ_sub : q y - q xStar = ∫ t in (0 : ℝ)..1, dφ t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hφ_deriv t) (hcont_dφ.intervalIntegrable 0 1)
    simpa [φ] using h.symm
  have hdφ0 : dφ 0 = 0 := by simp only [dφ, zero_smul, add_zero, hgrad0, inner_zero_left]
  have hdφ_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, (μ / 2 : ℝ) * ‖y - xStar‖ ^ 2 * t ≤ dφ t := by
    intro t ht
    have h_int : dφ t - dφ 0 =
        ∫ s in (0 : ℝ)..t, ⟪hessianOp q (xStar + s • (y - xStar)) (y - xStar), y - xStar⟫_ℝ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hdφ_deriv s) (hcont_ddφ.intervalIntegrable 0 t)).symm
    rw [hdφ0, sub_zero] at h_int
    have h_lb : ∀ s ∈ Set.Icc (0 : ℝ) t,
        (μ / 2 : ℝ) * ‖y - xStar‖ ^ 2 ≤
          ⟪hessianOp q (xStar + s • (y - xStar)) (y - xStar), y - xStar⟫_ℝ := by
      intro s hs
      have hs_dist : dist (xStar + s • (y - xStar)) xStar < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
        have hs1 : s ≤ 1 := hs.2.trans ht.2
        have hy_dist : ‖y - xStar‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hy_ball
        calc
          s * ‖y - xStar‖ ≤ 1 * ‖y - xStar‖ :=
            mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
          _ = ‖y - xStar‖ := one_mul _
          _ < r := hy_dist
      have hop_dist : ‖hessianOp q (xStar + s • (y - xStar)) - hessianOp q xStar‖ < μ / 2 := by
        have hb := hr_ball hs_dist
        rwa [dist_eq_norm] at hb
      have hdiff_inner :
          |⟪(hessianOp q (xStar + s • (y - xStar)) - hessianOp q xStar) (y - xStar),
              y - xStar⟫_ℝ| ≤
            ‖hessianOp q (xStar + s • (y - xStar)) - hessianOp q xStar‖ * ‖y - xStar‖ ^ 2 := by
        have hc := abs_real_inner_le_norm
          ((hessianOp q (xStar + s • (y - xStar)) - hessianOp q xStar) (y - xStar)) (y - xStar)
        have hop := ContinuousLinearMap.le_opNorm
          (hessianOp q (xStar + s • (y - xStar)) - hessianOp q xStar) (y - xStar)
        calc
          |⟪(hessianOp q (xStar + s • (y - xStar)) - hessianOp q xStar) (y - xStar),
              y - xStar⟫_ℝ|
              ≤ (‖hessianOp q (xStar + s • (y - xStar)) - hessianOp q xStar‖ *
                  ‖y - xStar‖) * ‖y - xStar‖ :=
                hc.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
          _ = ‖hessianOp q (xStar + s • (y - xStar)) - hessianOp q xStar‖ * ‖y - xStar‖ ^ 2 := by
            ring
      have hlt_sq :
          |⟪(hessianOp q (xStar + s • (y - xStar)) - hessianOp q xStar) (y - xStar),
              y - xStar⟫_ℝ| ≤ (μ / 2 : ℝ) * ‖y - xStar‖ ^ 2 :=
        hdiff_inner.trans (mul_le_mul_of_nonneg_right hop_dist.le (sq_nonneg _))
      have heq_sub :
          ⟪(hessianOp q (xStar + s • (y - xStar)) - hessianOp q xStar) (y - xStar),
              y - xStar⟫_ℝ =
            ⟪hessianOp q (xStar + s • (y - xStar)) (y - xStar), y - xStar⟫_ℝ -
              ⟪hessianOp q xStar (y - xStar), y - xStar⟫_ℝ := by
        simp [sub_apply, inner_sub_left]
      linarith [(abs_le.mp hlt_sq).1, hhess (y - xStar)]
    have h_int_lb := intervalIntegral.integral_mono_on ht.1
      (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ ↦ (μ / 2 : ℝ) * ‖y - xStar‖ ^ 2) MeasureTheory.volume 0 t)
      (hcont_ddφ.intervalIntegrable 0 t) h_lb
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← h_int] at h_int_lb
    linarith
  have h_pos_int :
      ∫ t in (0 : ℝ)..1, (μ / 2 : ℝ) * ‖y - xStar‖ ^ 2 * t ≤ ∫ t in (0 : ℝ)..1, dφ t :=
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1) (hcont_dφ.intervalIntegrable 0 1) hdφ_ge
  have h_eval : ∫ t in (0 : ℝ)..1, (μ / 2 : ℝ) * ‖y - xStar‖ ^ 2 * t =
      (μ / 4 : ℝ) * ‖y - xStar‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul (μ := MeasureTheory.volume)
      ((μ / 2 : ℝ) * ‖y - xStar‖ ^ 2) (fun t : ℝ ↦ t), integral_id]
    ring
  have hnorm_pos : 0 < ‖y - xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hq_pos : 0 < (μ / 4 : ℝ) * ‖y - xStar‖ ^ 2 := by positivity
  linarith [hφ_sub, h_pos_int, h_eval]

/-- Sufficiency of a strict local minimizer of a nonnegative scalarization
`∑ j, lamStar j * F y j` for unconstrained local Pareto efficiency
`Multiobjective.IsLocallyEfficient Set.univ F xStar`. -/
theorem isLocallyEfficient_of_scalar_strictLocalMin {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {lamStar : Fin m → ℝ} (hnn : ∀ j : Fin m, 0 ≤ lamStar j)
    (hV : ∃ V ∈ 𝓝 xStar, ∀ y ∈ V, y ≠ xStar →
      ∑ j : Fin m, lamStar j * F xStar j < ∑ j : Fin m, lamStar j * F y j) :
    Multiobjective.IsLocallyEfficient Set.univ F xStar := by
  obtain ⟨V, hV_nhds, hV_strict⟩ := hV
  have hxV : xStar ∈ V := mem_of_mem_nhds hV_nhds
  have heff : Multiobjective.IsEfficient V F xStar :=
    Multiobjective.isEfficient_of_strictMinOn_weightedObj hxV hnn fun y hy hne ↦ by
      rw [Multiobjective.weightedObj_apply, Multiobjective.weightedObj_apply]
      exact hV_strict y hy hne
  refine Multiobjective.isLocallyEfficient_iff.mpr ⟨Set.mem_univ xStar, V, hV_nhds, ?_⟩
  rw [Set.univ_inter]
  exact heff

/-- Level-set strong convexity assumption at index `t₀ ≥ 1` with modulus `μ > 0`: for every `j`,
`μ * ‖v‖ ^ 2 ≤ ⟪hessianOp (fun z ↦ F z j) y v, v⟫_ℝ` holds for all `v` whenever
`F y j ≤ F (x t₀) j + (σ t₀ / 12) * ‖x t₀ - x (t₀ - 1)‖ ^ 3`. -/
def HasLevelSetStrongHessian {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (σ : ℕ → ℝ) (μ : ℝ) (t₀ : ℕ) : Prop :=
  0 < μ ∧ 1 ≤ t₀ ∧
    ∀ j : Fin m, ∀ y : EuclideanSpace ℝ (Fin n),
      F y j ≤ F (x t₀) j + (σ t₀ / 12 : ℝ) * ‖x t₀ - x (t₀ - 1)‖ ^ 3 →
        ∀ v : EuclideanSpace ℝ (Fin n),
          μ * ‖v‖ ^ 2 ≤ ⟪hessianOp (fun z ↦ F z j) y v, v⟫_ℝ

/-- Definitional unfolding of `HasLevelSetStrongHessian`. -/
theorem hasLevelSetStrongHessian_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (σ : ℕ → ℝ) (μ : ℝ) (t₀ : ℕ) :
    HasLevelSetStrongHessian F x σ μ t₀ =
      (0 < μ ∧ 1 ≤ t₀ ∧
        ∀ j : Fin m, ∀ y : EuclideanSpace ℝ (Fin n),
          F y j ≤ F (x t₀) j + (σ t₀ / 12 : ℝ) * ‖x t₀ - x (t₀ - 1)‖ ^ 3 →
            ∀ v : EuclideanSpace ℝ (Fin n),
              μ * ‖v‖ ^ 2 ≤ ⟪hessianOp (fun z ↦ F z j) y v, v⟫_ℝ) := by
  rfl

/-- Logical characterization of `HasLevelSetStrongHessian`. -/
@[simp, grind =]
theorem hasLevelSetStrongHessian_iff {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {σ : ℕ → ℝ} {μ : ℝ} {t₀ : ℕ} :
    HasLevelSetStrongHessian F x σ μ t₀ ↔
      0 < μ ∧ 1 ≤ t₀ ∧
        ∀ j : Fin m, ∀ y : EuclideanSpace ℝ (Fin n),
          F y j ≤ F (x t₀) j + (σ t₀ / 12 : ℝ) * ‖x t₀ - x (t₀ - 1)‖ ^ 3 →
            ∀ v : EuclideanSpace ℝ (Fin n),
              μ * ‖v‖ ^ 2 ≤ ⟪hessianOp (fun z ↦ F z j) y v, v⟫_ℝ := by
  rfl

/-- Initial-step level-set strong convexity condition at `t₀ ≥ 1` with modulus `μ > 0`, formulated
with the fixed initial cubic margin `(σ₁ / 12) * ‖x₁ - x₀‖ ^ 3`. -/
def HasPaperA3 {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (σ₁ μ : ℝ) (t₀ : ℕ) : Prop :=
  0 < μ ∧ 1 ≤ t₀ ∧
    ∀ j : Fin m, ∀ y : EuclideanSpace ℝ (Fin n),
      F y j ≤ F (x t₀) j + (σ₁ / 12 : ℝ) * ‖x₁ - x₀‖ ^ 3 →
        ∀ v : EuclideanSpace ℝ (Fin n),
          μ * ‖v‖ ^ 2 ≤ ⟪hessianOp (fun z ↦ F z j) y v, v⟫_ℝ

/-- Definitional unfolding of `HasPaperA3`. -/
theorem hasPaperA3_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (σ₁ μ : ℝ) (t₀ : ℕ) :
    HasPaperA3 F x x₀ x₁ σ₁ μ t₀ =
      (0 < μ ∧ 1 ≤ t₀ ∧
        ∀ j : Fin m, ∀ y : EuclideanSpace ℝ (Fin n),
          F y j ≤ F (x t₀) j + (σ₁ / 12 : ℝ) * ‖x₁ - x₀‖ ^ 3 →
            ∀ v : EuclideanSpace ℝ (Fin n),
              μ * ‖v‖ ^ 2 ≤ ⟪hessianOp (fun z ↦ F z j) y v, v⟫_ℝ) := by
  rfl

/-- Logical characterization of `HasPaperA3`. -/
@[simp, grind =]
theorem hasPaperA3_iff {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {x₀ x₁ : EuclideanSpace ℝ (Fin n)}
    {σ₁ μ : ℝ} {t₀ : ℕ} :
    HasPaperA3 F x x₀ x₁ σ₁ μ t₀ ↔
      0 < μ ∧ 1 ≤ t₀ ∧
        ∀ j : Fin m, ∀ y : EuclideanSpace ℝ (Fin n),
          F y j ≤ F (x t₀) j + (σ₁ / 12 : ℝ) * ‖x₁ - x₀‖ ^ 3 →
            ∀ v : EuclideanSpace ℝ (Fin n),
              μ * ‖v‖ ^ 2 ≤ ⟪hessianOp (fun z ↦ F z j) y v, v⟫_ℝ := by
  rfl

/-- At `t₀ = 1`, `HasPaperA3` implies `HasLevelSetStrongHessian` along any `MCRMTrace`. -/
theorem HasPaperA3.to_hasLevelSetStrongHessian_of_t0_eq_one {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) {μ : ℝ} (hA3 : HasPaperA3 F tr.x cfg.x₀ cfg.x₁ cfg.σ₁ μ 1) :
    HasLevelSetStrongHessian F tr.x tr.σ μ 1 := by
  rw [hasPaperA3_iff] at hA3
  rcases hA3 with ⟨hμ, ht0, hstrong⟩
  refine hasLevelSetStrongHessian_iff.mpr ⟨hμ, ht0, fun j y hy ↦ hstrong j y ?_⟩
  have hnorm : ‖tr.x 1 - tr.x (1 - 1)‖ = ‖cfg.x₁ - cfg.x₀‖ := by
    rw [Nat.sub_self, tr.hx1, tr.hx0]
  rw [tr.hσ1, hnorm] at hy
  exact hy

/-- Weighted gradient sequence `g_t := ∑ j, tr.lam t j • gradient (fun y ↦ F y j) (tr.x t)` along
an execution trace `tr`. -/
noncomputable def MCRMTrace.gSeq {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin m, tr.lam t j • gradient (fun y ↦ F y j) (tr.x t)

/-- Definitional unfolding of `MCRMTrace.gSeq`. -/
theorem MCRMTrace.gSeq_def {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) :
    tr.gSeq = fun t ↦ ∑ j : Fin m, tr.lam t j • gradient (fun y ↦ F y j) (tr.x t) := by
  rfl

/-- Evaluation formula for `MCRMTrace.gSeq`. -/
@[simp, grind =]
theorem MCRMTrace.gSeq_apply {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) (t : ℕ) :
    tr.gSeq t = ∑ j : Fin m, tr.lam t j • gradient (fun y ↦ F y j) (tr.x t) := by
  rfl

/-- Shifted weighted gradient sequence
`g̃_t := ∑ j, tr.lam (t + 1) j • gradient (fun y ↦ F y j) (tr.x t)` pairing the next multiplier
`tr.lam (t + 1)` with the current iterate `tr.x t`. -/
noncomputable def MCRMTrace.gTildeSeq {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin m, tr.lam (t + 1) j • gradient (fun y ↦ F y j) (tr.x t)

/-- Definitional unfolding of `MCRMTrace.gTildeSeq`. -/
theorem MCRMTrace.gTildeSeq_def {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) :
    tr.gTildeSeq = fun t ↦ ∑ j : Fin m, tr.lam (t + 1) j • gradient (fun y ↦ F y j) (tr.x t) := by
  rfl

/-- Evaluation formula for `MCRMTrace.gTildeSeq`. -/
@[simp, grind =]
theorem MCRMTrace.gTildeSeq_apply {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) (t : ℕ) :
    tr.gTildeSeq t = ∑ j : Fin m, tr.lam (t + 1) j • gradient (fun y ↦ F y j) (tr.x t) := by
  rfl

/-- Local derivative-accuracy assumption along an execution trace `tr` with parameter `ζ > 0`: at
every visited inner step `(t, k)`, gradients are exact (`gTrial t k j = ∇ F_j(x_t)`) and Hessian
residuals satisfy
`‖hessResidual F (tr.hTrial t k) (tr.x t) j‖ ≤`
`(cfg.κHBar / cfg.α ^ (k - 1)) * min ‖tr.x t - tr.x (t - 1)‖ (ζ * ‖tr.gSeq t‖)`. -/
def HasLocalInexactCondition {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) (ζ : ℝ) : Prop :=
  0 < ζ ∧
    ∀ t ≥ 1, ∀ k ≤ tr.iAcc t, cfg.σ₁ ≤ cfg.α ^ ((k : ℤ) - 1) * tr.σ t →
      (∀ j : Fin m, tr.gTrial t k j = gradient (fun y ↦ F y j) (tr.x t)) ∧
      (∀ j : Fin m,
        ‖hessResidual F (tr.hTrial t k) (tr.x t) j‖ ≤
          cfg.κHBar / cfg.α ^ ((k : ℤ) - 1) *
            min ‖tr.x t - tr.x (t - 1)‖ (ζ * ‖tr.gSeq t‖))

/-- Definitional unfolding of `HasLocalInexactCondition`. -/
theorem hasLocalInexactCondition_def {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) (ζ : ℝ) :
    HasLocalInexactCondition tr ζ =
      (0 < ζ ∧
        ∀ t ≥ 1, ∀ k ≤ tr.iAcc t, cfg.σ₁ ≤ cfg.α ^ ((k : ℤ) - 1) * tr.σ t →
          (∀ j : Fin m, tr.gTrial t k j = gradient (fun y ↦ F y j) (tr.x t)) ∧
          (∀ j : Fin m,
            ‖hessResidual F (tr.hTrial t k) (tr.x t) j‖ ≤
              cfg.κHBar / cfg.α ^ ((k : ℤ) - 1) *
                min ‖tr.x t - tr.x (t - 1)‖ (ζ * ‖tr.gSeq t‖))) := by
  rfl

/-- Logical characterization of `HasLocalInexactCondition`. -/
@[simp, grind =]
theorem hasLocalInexactCondition_iff {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    {tr : MCRMTrace F cfg} {ζ : ℝ} :
    HasLocalInexactCondition tr ζ ↔
      0 < ζ ∧
        ∀ t ≥ 1, ∀ k ≤ tr.iAcc t, cfg.σ₁ ≤ cfg.α ^ ((k : ℤ) - 1) * tr.σ t →
          (∀ j : Fin m, tr.gTrial t k j = gradient (fun y ↦ F y j) (tr.x t)) ∧
          (∀ j : Fin m,
            ‖hessResidual F (tr.hTrial t k) (tr.x t) j‖ ≤
              cfg.κHBar / cfg.α ^ ((k : ℤ) - 1) *
                min ‖tr.x t - tr.x (t - 1)‖ (ζ * ‖tr.gSeq t‖)) := by
  rfl

/-- Exact first- and second-order derivative evaluation at every visited inner step `(t, k)`:
`tr.gTrial t k j = gradient (fun y ↦ F y j) (tr.x t)` and
`tr.hTrial t k j = hessianOp (fun y ↦ F y j) (tr.x t)`. -/
def HasExactDerivatives {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) : Prop :=
  ∀ t ≥ 1, ∀ k ≤ tr.iAcc t, cfg.σ₁ ≤ cfg.α ^ ((k : ℤ) - 1) * tr.σ t →
    (∀ j : Fin m, tr.gTrial t k j = gradient (fun y ↦ F y j) (tr.x t)) ∧
    (∀ j : Fin m, tr.hTrial t k j = hessianOp (fun y ↦ F y j) (tr.x t))

/-- Definitional unfolding of `HasExactDerivatives`. -/
theorem hasExactDerivatives_def {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) :
    HasExactDerivatives tr =
      (∀ t ≥ 1, ∀ k ≤ tr.iAcc t, cfg.σ₁ ≤ cfg.α ^ ((k : ℤ) - 1) * tr.σ t →
        (∀ j : Fin m, tr.gTrial t k j = gradient (fun y ↦ F y j) (tr.x t)) ∧
        (∀ j : Fin m, tr.hTrial t k j = hessianOp (fun y ↦ F y j) (tr.x t))) := by
  rfl

/-- Logical characterization of `HasExactDerivatives`. -/
@[simp, grind =]
theorem hasExactDerivatives_iff {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    {tr : MCRMTrace F cfg} :
    HasExactDerivatives tr ↔
      ∀ t ≥ 1, ∀ k ≤ tr.iAcc t, cfg.σ₁ ≤ cfg.α ^ ((k : ℤ) - 1) * tr.σ t →
        (∀ j : Fin m, tr.gTrial t k j = gradient (fun y ↦ F y j) (tr.x t)) ∧
        (∀ j : Fin m, tr.hTrial t k j = hessianOp (fun y ↦ F y j) (tr.x t)) := by
  rfl

/-- Exact gradient and Hessian evaluations satisfy `HasLocalInexactCondition` with `ζ = 1`. -/
theorem HasExactDerivatives.to_hasLocalInexactCondition {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    {tr : MCRMTrace F cfg} (hex : HasExactDerivatives tr) :
    HasLocalInexactCondition tr 1 := by
  rw [hasExactDerivatives_iff] at hex
  refine hasLocalInexactCondition_iff.mpr ⟨zero_lt_one, fun t ht k hk hkσ ↦ ?_⟩
  rcases hex t ht k hk hkσ with ⟨hg, hH⟩
  refine ⟨hg, fun j ↦ ?_⟩
  rw [hessResidual_def, hH j, sub_self, norm_zero]
  have hα_pos : 0 < cfg.α := zero_lt_one.trans cfg.hα
  have hpow_pos : 0 ≤ cfg.α ^ ((k : ℤ) - 1) := (zpow_pos hα_pos _).le
  have hmin : 0 ≤ min ‖tr.x t - tr.x (t - 1)‖ (1 * ‖tr.gSeq t‖) :=
    le_min (norm_nonneg _) (by positivity)
  exact mul_nonneg (div_nonneg cfg.hκH hpow_pos) hmin

/-- Local quadratic contraction constant
`C := 8 * (L + α * sigmaMax cfg L + 2 * θ) / μ ^ 2 + 4 * α * κHBar * ζ / μ`. -/
noncomputable def localC {n m : ℕ} (cfg : MCRMConfig n m) (L μ ζ : ℝ) : ℝ :=
  8 * (L + cfg.α * sigmaMax cfg L + 2 * cfg.θ) / μ ^ 2 + 4 * cfg.α * cfg.κHBar * ζ / μ

/-- Definitional unfolding of `localC`. -/
theorem localC_def {n m : ℕ} (cfg : MCRMConfig n m) (L μ ζ : ℝ) :
    localC cfg L μ ζ =
      8 * (L + cfg.α * sigmaMax cfg L + 2 * cfg.θ) / μ ^ 2 + 4 * cfg.α * cfg.κHBar * ζ / μ := by
  rfl

/-- Evaluation formula for `localC`. -/
@[simp, grind =]
theorem localC_apply {n m : ℕ} (cfg : MCRMConfig n m) (L μ ζ : ℝ) :
    localC cfg L μ ζ =
      8 * (L + cfg.α * sigmaMax cfg L + 2 * cfg.θ) / μ ^ 2 + 4 * cfg.α * cfg.κHBar * ζ / μ := by
  rfl

/-- Strict positivity `0 < localC cfg L μ ζ` whenever `0 ≤ L`, `0 < μ`, and `0 < ζ`. -/
theorem localC_pos {n m : ℕ} (cfg : MCRMConfig n m) {L μ ζ : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hζ : 0 < ζ) :
    0 < localC cfg L μ ζ := by
  rw [localC_apply]
  have hsig := sigmaMax_pos cfg hL
  have hα := cfg.hα
  have hθ := cfg.hθ
  have hκH := cfg.hκH
  have h1 : 0 < 8 * (L + cfg.α * sigmaMax cfg L + 2 * cfg.θ) / μ ^ 2 := by positivity
  have h2 : 0 ≤ 4 * cfg.α * cfg.κHBar * ζ / μ := by positivity
  linarith

end SecondOrderEfficiencyAndLocalAssumptions

section TraceHelpersAndTailStrongConvexity

/-- Upper bound `cfg.κHBar / cfg.α ^ (k - 1) ≤ cfg.α * cfg.κHBar` for every natural index `k`. -/
theorem kappaHBar_div_zpow_le {n m : ℕ} (cfg : MCRMConfig n m) (k : ℕ) :
    cfg.κHBar / cfg.α ^ ((k : ℤ) - 1) ≤ cfg.α * cfg.κHBar := by
  have hα_pos : 0 < cfg.α := zero_lt_one.trans cfg.hα
  have hge : cfg.α⁻¹ ≤ cfg.α ^ ((k : ℤ) - 1) := by
    have hle : (-1 : ℤ) ≤ (k : ℤ) - 1 := by omega
    have hz := zpow_le_zpow_right₀ cfg.hα.le hle
    rwa [zpow_neg_one] at hz
  have hinv : (cfg.α ^ ((k : ℤ) - 1))⁻¹ ≤ cfg.α := by
    have hi := inv_anti₀ (inv_pos.mpr hα_pos) hge
    rwa [inv_inv] at hi
  rw [div_eq_mul_inv, mul_comm cfg.α cfg.κHBar]
  exact mul_le_mul_of_nonneg_left hinv cfg.hκH

/-- Accepted regularization identity `cfg.α ^ tr.iAcc t * tr.σ t = cfg.α * tr.σ (t + 1)` for every
outer iteration `t ≥ 1`. -/
theorem MCRMTrace.pow_iAcc_mul_sigma_eq {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) {t : ℕ} (ht : 1 ≤ t) :
    cfg.α ^ tr.iAcc t * tr.σ t = cfg.α * tr.σ (t + 1) := by
  have hα_pos : 0 < cfg.α := zero_lt_one.trans cfg.hα
  rw [tr.hσ_next t ht, ← mul_assoc, ← zpow_one_add₀ hα_pos.ne', ← zpow_natCast]
  congr 2
  omega

/-- Probability-simplex membership `(∀ j, 0 ≤ tr.lam t j) ∧ ∑ j, tr.lam t j = 1` for `t ≥ 2`. -/
theorem MCRMTrace.lam_mem_simplex {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) {t : ℕ} (ht : 2 ≤ t) :
    (∀ j : Fin m, 0 ≤ tr.lam t j) ∧ ∑ j : Fin m, tr.lam t j = 1 := by
  have ht1 : 1 ≤ t - 1 := by omega
  have hkkt := isApproxKKTPair_iff.mp
    (isValidInnerStep_iff.mp (tr.accepted_isValidInnerStep ht1)).2.2.2
  rw [← tr.hlam_next (t - 1) ht1, Nat.sub_add_cancel (by omega : 1 ≤ t)] at hkkt
  exact ⟨hkkt.2.1, hkkt.2.2.1⟩

/-- Asymptotic convergence `‖tr.gSeq t‖ → 0` as `t → ∞` under `HasLipschitzHessian` and
`HasLowerBound`. -/
theorem MCRMTrace.tendsto_norm_gSeq_zero {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {F_star : Fin m → ℝ} (hB : HasLowerBound F F_star)
    {cfg : MCRMConfig n m} (tr : MCRMTrace F cfg) :
    Tendsto (fun t : ℕ ↦ ‖tr.gSeq t‖) atTop (𝓝 0) :=
  (tendsto_norm_weightedGrad_zero hF hB tr).congr fun t ↦ by rw [MCRMTrace.gSeq_apply]

/-- Single-step next-gradient bound under exact gradients at `(t, tr.iAcc t)` and a uniform Hessian
residual bound `B`:
`‖tr.gSeq (t + 1)‖ ≤ ((L + α * sigmaMax cfg L + 2 * θ) / 2) * ‖x_{t+1} - x_t‖ ^ 2 +`
`B * ‖x_{t+1} - x_t‖`. -/
theorem MCRMTrace.norm_gSeq_succ_le_of_exact_grad {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) {t : ℕ} (ht : 1 ≤ t)
    (hg_ex : ∀ j : Fin m, tr.gTrial t (tr.iAcc t) j = gradient (fun y ↦ F y j) (tr.x t))
    {B : ℝ}
    (hH_bd : ∀ j : Fin m, ‖hessResidual F (tr.hTrial t (tr.iAcc t)) (tr.x t) j‖ ≤ B) :
    ‖tr.gSeq (t + 1)‖ ≤
      ((maxLipschitzConst L_vec + cfg.α * sigmaMax cfg (maxLipschitzConst L_vec) +
          2 * cfg.θ) / 2 : ℝ) * ‖tr.x (t + 1) - tr.x t‖ ^ 2 +
        B * ‖tr.x (t + 1) - tr.x t‖ := by
  let L := maxLipschitzConst L_vec
  have hα_pos : 0 < cfg.α := zero_lt_one.trans cfg.hα
  have hkkt := isApproxKKTPair_iff.mp
    (isValidInnerStep_iff.mp (tr.accepted_isValidInnerStep ht)).2.2.2
  have hσ_reg : 0 ≤ cfg.α ^ tr.iAcc t * tr.σ t :=
    mul_nonneg (pow_nonneg hα_pos.le _) (sigma_pos tr ht).le
  have hmax := norm_weightedGrad_le_max_residual hF hσ_reg hkkt.2.1 hkkt.2.2.1 hkkt.2.2.2
  rw [← tr.hx_next t ht, ← tr.hlam_next t ht, ← tr.gSeq_apply (t + 1)] at hmax
  have hsup_le :
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦
          (‖gradResidual F (tr.gTrial t (tr.iAcc t)) (tr.x t) j‖ +
            ‖hessResidual F (tr.hTrial t (tr.iAcc t)) (tr.x t) j‖ *
              ‖tr.x (t + 1) - tr.x t‖)) ≤
        B * ‖tr.x (t + 1) - tr.x t‖ := by
    refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun j _ ↦ ?_
    rw [gradResidual_def, hg_ex j, sub_self, norm_zero, zero_add]
    exact mul_le_mul_of_nonneg_right (hH_bd j) (norm_nonneg _)
  have hpow_i := tr.pow_iAcc_mul_sigma_eq ht
  have hσ_next_le : tr.σ (t + 1) ≤ sigmaMax cfg L := sigma_le_sigmaMax hF tr (t + 1) (by omega)
  have hcoef :
      (L + cfg.α ^ tr.iAcc t * tr.σ t + 2 * cfg.θ) / 2 ≤
        (L + cfg.α * sigmaMax cfg L + 2 * cfg.θ) / 2 := by
    rw [hpow_i]
    nlinarith [cfg.hα]
  have hquad_le :
      ((L + cfg.α ^ tr.iAcc t * tr.σ t + 2 * cfg.θ) / 2 : ℝ) * ‖tr.x (t + 1) - tr.x t‖ ^ 2 ≤
        ((L + cfg.α * sigmaMax cfg L + 2 * cfg.θ) / 2 : ℝ) * ‖tr.x (t + 1) - tr.x t‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  linarith

/-- Nonmonotone telescoping level-set bound from `t₀ ≥ 1` to any `t ≥ t₀`:
`F (tr.x t) j ≤ F (tr.x t₀) j + (tr.σ t₀ / 12) * ‖tr.x t₀ - tr.x (t₀ - 1)‖ ^ 3`. -/
theorem apply_le_of_ge_t0 {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) :
    ∀ t ≥ t₀, ∀ j : Fin m,
      F (tr.x t) j ≤ F (tr.x t₀) j + (tr.σ t₀ / 12 : ℝ) * ‖tr.x t₀ - tr.x (t₀ - 1)‖ ^ 3 := by
  intro t ht j
  have htel : ∀ k ≥ t₀,
      F (tr.x k) j + (tr.σ k / 12 : ℝ) * ‖tr.x k - tr.x (k - 1)‖ ^ 3 ≤
        F (tr.x t₀) j + (tr.σ t₀ / 12 : ℝ) * ‖tr.x t₀ - tr.x (t₀ - 1)‖ ^ 3 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ r hr ihr =>
      have hr1 : 1 ≤ r := ht₀.trans hr
      have hacc := (isLineSearchAccepted_iff.mp (tr.hstep_accept r hr1)) j
      rw [← tr.hx_next r hr1, tr.pow_iAcc_mul_sigma_eq hr1] at hacc
      have hσ_le : tr.σ (r + 1) ≤ cfg.α * tr.σ (r + 1) :=
        le_mul_of_one_le_left (sigma_pos tr (by omega)).le cfg.hα.le
      have hstep :
          F (tr.x (r + 1)) j + (tr.σ (r + 1) / 12 : ℝ) * ‖tr.x (r + 1) - tr.x r‖ ^ 3 ≤
            F (tr.x r) j + (tr.σ r / 12 : ℝ) * ‖tr.x r - tr.x (r - 1)‖ ^ 3 := by
        have hnn : 0 ≤ ‖tr.x (r + 1) - tr.x r‖ ^ 3 := pow_nonneg (norm_nonneg _) 3
        have h12 : (tr.σ (r + 1) / 12 : ℝ) * ‖tr.x (r + 1) - tr.x r‖ ^ 3 ≤
            (cfg.α * tr.σ (r + 1) / 12 : ℝ) * ‖tr.x (r + 1) - tr.x r‖ ^ 3 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hσ_le (by norm_num)) hnn
        linarith
      rw [Nat.add_sub_cancel]
      exact hstep.trans ihr
  have ht_nn : 0 ≤ (tr.σ t / 12 : ℝ) * ‖tr.x t - tr.x (t - 1)‖ ^ 3 :=
    mul_nonneg (div_nonneg (sigma_pos tr (ht₀.trans ht)).le (by norm_num))
      (pow_nonneg (norm_nonneg _) 3)
  linarith [htel t ht]

/-- Uniform strong convexity of `hessianOp (fun z ↦ F z j)` along the tail `{tr.x t : t ≥ t₀}`
under `HasLevelSetStrongHessian F tr.x tr.σ μ t₀`:
`∀ t ≥ t₀, ∀ j v, μ * ‖v‖ ^ 2 ≤ ⟪hessianOp (fun z ↦ F z j) (tr.x t) v, v⟫_ℝ`. -/
theorem hessianOp_ge_mu_of_ge_t0 {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) {μ : ℝ} {t₀ : ℕ}
    (hA3 : HasLevelSetStrongHessian F tr.x tr.σ μ t₀) :
    ∀ t ≥ t₀, ∀ j : Fin m, ∀ v : EuclideanSpace ℝ (Fin n),
      μ * ‖v‖ ^ 2 ≤ ⟪hessianOp (fun z ↦ F z j) (tr.x t) v, v⟫_ℝ := by
  rw [hasLevelSetStrongHessian_iff] at hA3
  intro t ht j v
  exact hA3.2.2 j (tr.x t) (apply_le_of_ge_t0 tr hA3.2.1 t ht j) v

end TraceHelpersAndTailStrongConvexity

section LocalContractionAndEfficiency

/-- Local step-to-gradient bound and quadratic/geometric contraction of `tr.gSeq`: under
`HasLipschitzHessian`, `HasLowerBound`, `HasLevelSetStrongHessian`, and `HasLocalInexactCondition`,
there exists an index `t₁ ≥ max t₀ 2` such that for all `t ≥ t₁`:
1. for every probability-simplex weight vector `lam`,
   `‖tr.x (t + 1) - tr.x t‖ ≤ (4 / μ) * ‖∑ j, lam j • gradient (fun y ↦ F y j) (tr.x t)‖`;
2. `‖tr.gSeq (t + 1)‖ ≤ localC cfg (maxLipschitzConst L_vec) μ ζ * ‖tr.gSeq t‖ ^ 2`;
3. `‖tr.gSeq (t + 1)‖ ≤ (1 / 2) * ‖tr.gSeq t‖`. -/
theorem local_step_and_quad_decrease {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {F_star : Fin m → ℝ} (hB : HasLowerBound F F_star)
    {cfg : MCRMConfig n m} (tr : MCRMTrace F cfg) {μ : ℝ} {t₀ : ℕ}
    (hA3 : HasLevelSetStrongHessian F tr.x tr.σ μ t₀) {ζ : ℝ}
    (hA4 : HasLocalInexactCondition tr ζ) :
    ∃ t₁ ≥ max t₀ 2,
      (∀ t ≥ t₁, ∀ lam : Fin m → ℝ, (∀ j, 0 ≤ lam j) → ∑ j, lam j = 1 →
        ‖tr.x (t + 1) - tr.x t‖ ≤
          (4 / μ : ℝ) * ‖∑ j : Fin m, lam j • gradient (fun y ↦ F y j) (tr.x t)‖) ∧
      (∀ t ≥ t₁, ‖tr.gSeq (t + 1)‖ ≤
        localC cfg (maxLipschitzConst L_vec) μ ζ * ‖tr.gSeq t‖ ^ 2) ∧
      (∀ t ≥ t₁, ‖tr.gSeq (t + 1)‖ ≤ (1 / 2 : ℝ) * ‖tr.gSeq t‖) := by
  let L := maxLipschitzConst L_vec
  let C := localC cfg L μ ζ
  have hL_nn : 0 ≤ L := maxLipschitzConst_nonneg hF.nonneg
  have hA3' := hasLevelSetStrongHessian_iff.mp hA3
  have hA4' := hasLocalInexactCondition_iff.mp hA4
  have hμ := hA3'.1
  have ht₀ := hA3'.2.1
  have hζ := hA4'.1
  have hα_pos : 0 < cfg.α := zero_lt_one.trans cfg.hα
  have hC_pos : 0 < C := localC_pos cfg hL_nn hμ hζ
  let thr : ℝ := min (μ / (2 * (cfg.α * cfg.κHBar * ζ + 1))) (1 / (2 * C))
  have hthr_pos : 0 < thr := by
    have h1 : 0 < μ / (2 * (cfg.α * cfg.κHBar * ζ + 1)) := by
      have := cfg.hκH
      positivity
    have h2 : 0 < 1 / (2 * C) := by positivity
    exact lt_min h1 h2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tr.tendsto_norm_gSeq_zero hF hB) thr hthr_pos
  let t₁ : ℕ := max (max t₀ 2) N
  have ht₁_ge : max t₀ 2 ≤ t₁ := le_max_left _ _
  have hsmall : ∀ t ≥ t₁, ‖tr.gSeq t‖ ≤ thr := by
    intro t ht
    have hdist := hN t ((le_max_right _ _).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    exact hdist.le
  have hstep : ∀ t ≥ t₁, ∀ lam : Fin m → ℝ, (∀ j, 0 ≤ lam j) → ∑ j, lam j = 1 →
      ‖tr.x (t + 1) - tr.x t‖ ≤
        (4 / μ : ℝ) * ‖∑ j : Fin m, lam j • gradient (fun y ↦ F y j) (tr.x t)‖ := by
    intro t ht lam hlam_nn hlam_sum
    have ht_t0 : t₀ ≤ t := le_trans (le_trans (le_max_left t₀ 2) ht₁_ge) ht
    have ht1 : 1 ≤ t := ht₀.trans ht_t0
    rcases isValidInnerStep_iff.mp (tr.accepted_isValidInnerStep ht1) with ⟨hi_ge, _, _, hkkt⟩
    have hkkt' := isApproxKKTPair_iff.mp hkkt
    rcases hA4'.2 t ht1 (tr.iAcc t) le_rfl hi_ge with ⟨hg_ex, hH_res⟩
    have hH_coercive : ∀ j : Fin m, ∀ v : EuclideanSpace ℝ (Fin n),
        (μ / 2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪tr.hTrial t (tr.iAcc t) j v, v⟫_ℝ := by
      intro j v
      have hhess := hessianOp_ge_mu_of_ge_t0 tr hA3 t ht_t0 j v
      have hres_norm : ‖hessResidual F (tr.hTrial t (tr.iAcc t)) (tr.x t) j‖ ≤ μ / 2 := by
        have hmul1 :
            cfg.κHBar / cfg.α ^ ((tr.iAcc t : ℤ) - 1) *
                min ‖tr.x t - tr.x (t - 1)‖ (ζ * ‖tr.gSeq t‖) ≤
              (cfg.α * cfg.κHBar) * (ζ * ‖tr.gSeq t‖) :=
          mul_le_mul (kappaHBar_div_zpow_le cfg (tr.iAcc t)) (min_le_right _ _)
            (by positivity) (mul_nonneg hα_pos.le cfg.hκH)
        have hg_small : ‖tr.gSeq t‖ ≤ μ / (2 * (cfg.α * cfg.κHBar * ζ + 1)) :=
          (hsmall t ht).trans (min_le_left _ _)
        have hpos_den : 0 < cfg.α * cfg.κHBar * ζ + 1 := by have := cfg.hκH; positivity
        have h3 : (cfg.α * cfg.κHBar) * (ζ * ‖tr.gSeq t‖) ≤ μ / 2 := by
          calc
            (cfg.α * cfg.κHBar) * (ζ * ‖tr.gSeq t‖)
                = (cfg.α * cfg.κHBar * ζ) * ‖tr.gSeq t‖ := by ring
            _ ≤ (cfg.α * cfg.κHBar * ζ + 1) * (μ / (2 * (cfg.α * cfg.κHBar * ζ + 1))) :=
              mul_le_mul (by linarith) hg_small (norm_nonneg _) hpos_den.le
            _ = μ / 2 := by field_simp [hpos_den.ne']
        exact (hH_res j).trans (hmul1.trans h3)
      have hinner_diff : |⟪hessResidual F (tr.hTrial t (tr.iAcc t)) (tr.x t) j v, v⟫_ℝ| ≤
          (μ / 2 : ℝ) * ‖v‖ ^ 2 := by
        have hc := abs_real_inner_le_norm (hessResidual F (tr.hTrial t (tr.iAcc t)) (tr.x t) j v) v
        have hop := ContinuousLinearMap.le_opNorm
          (hessResidual F (tr.hTrial t (tr.iAcc t)) (tr.x t) j) v
        calc
          |⟪hessResidual F (tr.hTrial t (tr.iAcc t)) (tr.x t) j v, v⟫_ℝ|
              ≤ (‖hessResidual F (tr.hTrial t (tr.iAcc t)) (tr.x t) j‖ * ‖v‖) * ‖v‖ :=
                hc.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
          _ = ‖hessResidual F (tr.hTrial t (tr.iAcc t)) (tr.x t) j‖ * ‖v‖ ^ 2 := by ring
          _ ≤ (μ / 2 : ℝ) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hres_norm (sq_nonneg _)
      have heq_res : ⟪hessResidual F (tr.hTrial t (tr.iAcc t)) (tr.x t) j v, v⟫_ℝ =
          ⟪hessianOp (fun z ↦ F z j) (tr.x t) v, v⟫_ℝ - ⟪tr.hTrial t (tr.iAcc t) j v, v⟫_ℝ := by
        rw [hessResidual_apply, inner_sub_left]
      linarith [(abs_le.mp hinner_diff).2]
    have hcomp_le : ∀ j : Fin m, (μ / 4 : ℝ) * ‖tr.x (t + 1) - tr.x t‖ ^ 2 ≤
        -⟪gradient (fun y ↦ F y j) (tr.x t), tr.x (t + 1) - tr.x t⟫_ℝ := fun j ↦ by
      have hm : cubicModelComp (tr.gTrial t (tr.iAcc t)) (tr.hTrial t (tr.iAcc t))
          (tr.x t) (cfg.α ^ tr.iAcc t * tr.σ t) j (tr.xTrial t (tr.iAcc t)) ≤ 0 := by
        have hm0 := hkkt'.1
        rw [cubicModel_apply] at hm0
        exact (Finset.le_sup' (fun k : Fin m ↦ cubicModelComp (tr.gTrial t (tr.iAcc t))
          (tr.hTrial t (tr.iAcc t)) (tr.x t) (cfg.α ^ tr.iAcc t * tr.σ t) k
          (tr.xTrial t (tr.iAcc t))) (Finset.mem_univ j)).trans hm0
      rw [← tr.hx_next t ht1, cubicModelComp_apply, hg_ex j] at hm
      have hcub_nn : 0 ≤ ((cfg.α ^ tr.iAcc t * tr.σ t) / 6 : ℝ) * ‖tr.x (t + 1) - tr.x t‖ ^ 3 := by
        have := (sigma_pos tr ht1).le
        positivity
      linarith [hH_coercive j (tr.x (t + 1) - tr.x t)]
    have hweighted : (μ / 4 : ℝ) * ‖tr.x (t + 1) - tr.x t‖ ^ 2 ≤
        -⟪∑ j : Fin m, lam j • gradient (fun y ↦ F y j) (tr.x t), tr.x (t + 1) - tr.x t⟫_ℝ := by
      have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
        mul_le_mul_of_nonneg_left (hcomp_le j) (hlam_nn j)
      have hlhs : ∑ j : Fin m, lam j * ((μ / 4 : ℝ) * ‖tr.x (t + 1) - tr.x t‖ ^ 2) =
          (μ / 4 : ℝ) * ‖tr.x (t + 1) - tr.x t‖ ^ 2 := by rw [← Finset.sum_mul, hlam_sum, one_mul]
      have hrhs : ∑ j : Fin m, lam j * (-⟪gradient (fun y ↦ F y j) (tr.x t),
          tr.x (t + 1) - tr.x t⟫_ℝ) = -⟪∑ j : Fin m, lam j • gradient (fun y ↦ F y j) (tr.x t),
          tr.x (t + 1) - tr.x t⟫_ℝ := by
        simp only [sum_inner, inner_smul_left, starRingEnd_apply, star_trivial,
          Finset.sum_neg_distrib, mul_neg]
      linarith
    have hcs : -⟪∑ j : Fin m, lam j • gradient (fun y ↦ F y j) (tr.x t),
        tr.x (t + 1) - tr.x t⟫_ℝ ≤ ‖∑ j : Fin m, lam j • gradient (fun y ↦ F y j) (tr.x t)‖ *
        ‖tr.x (t + 1) - tr.x t‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    by_cases hd0 : ‖tr.x (t + 1) - tr.x t‖ = 0
    · rw [hd0]
      positivity
    · have hd_pos : 0 < ‖tr.x (t + 1) - tr.x t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
      have hmul_le : (μ / 4 : ℝ) * ‖tr.x (t + 1) - tr.x t‖ * ‖tr.x (t + 1) - tr.x t‖ ≤
          ‖∑ j : Fin m, lam j • gradient (fun y ↦ F y j) (tr.x t)‖ * ‖tr.x (t + 1) - tr.x t‖ := by
        linarith [show (μ / 4 : ℝ) * ‖tr.x (t + 1) - tr.x t‖ * ‖tr.x (t + 1) - tr.x t‖ =
            (μ / 4 : ℝ) * ‖tr.x (t + 1) - tr.x t‖ ^ 2 from by ring]
      have hdiv_d := le_of_mul_le_mul_right hmul_le hd_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
      linarith
  have hquad : ∀ t ≥ t₁, ‖tr.gSeq (t + 1)‖ ≤ C * ‖tr.gSeq t‖ ^ 2 := by
    intro t ht
    have ht2 : 2 ≤ t := le_trans (le_max_right t₀ 2) (ht₁_ge.trans ht)
    have ht1 : 1 ≤ t := by omega
    have hi_ge := (isValidInnerStep_iff.mp (tr.accepted_isValidInnerStep ht1)).1
    rcases hA4'.2 t ht1 (tr.iAcc t) le_rfl hi_ge with ⟨hg_ex, hH_res⟩
    have hH_bd : ∀ j : Fin m, ‖hessResidual F (tr.hTrial t (tr.iAcc t)) (tr.x t) j‖ ≤
        cfg.α * cfg.κHBar * ζ * ‖tr.gSeq t‖ := fun j ↦ by
      calc
        ‖hessResidual F (tr.hTrial t (tr.iAcc t)) (tr.x t) j‖
            ≤ cfg.κHBar / cfg.α ^ ((tr.iAcc t : ℤ) - 1) *
                min ‖tr.x t - tr.x (t - 1)‖ (ζ * ‖tr.gSeq t‖) := hH_res j
        _ ≤ (cfg.α * cfg.κHBar) * (ζ * ‖tr.gSeq t‖) :=
            mul_le_mul (kappaHBar_div_zpow_le cfg (tr.iAcc t)) (min_le_right _ _)
              (by positivity) (mul_nonneg hα_pos.le cfg.hκH)
        _ = cfg.α * cfg.κHBar * ζ * ‖tr.gSeq t‖ := by ring
    have hlem := tr.norm_gSeq_succ_le_of_exact_grad hF ht1 hg_ex hH_bd
    rcases tr.lam_mem_simplex ht2 with ⟨hlam_nn, hlam_sum⟩
    have hdx_le : ‖tr.x (t + 1) - tr.x t‖ ≤ (4 / μ : ℝ) * ‖tr.gSeq t‖ := by
      rw [tr.gSeq_apply]
      exact hstep t ht (tr.lam t) hlam_nn hlam_sum
    have hsq : ‖tr.x (t + 1) - tr.x t‖ ^ 2 ≤ (4 / μ : ℝ) ^ 2 * ‖tr.gSeq t‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hdx_le 2
    have hcoef_nn : 0 ≤ (L + cfg.α * sigmaMax cfg L + 2 * cfg.θ) / 2 := by
      have := sigmaMax_pos cfg hL_nn
      have := cfg.hθ
      positivity
    have hterm1 :
        ((L + cfg.α * sigmaMax cfg L + 2 * cfg.θ) / 2 : ℝ) * ‖tr.x (t + 1) - tr.x t‖ ^ 2 ≤
          (8 * (L + cfg.α * sigmaMax cfg L + 2 * cfg.θ) / μ ^ 2 : ℝ) * ‖tr.gSeq t‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hsq hcoef_nn).trans_eq (by ring)
    have hterm2 :
        cfg.α * cfg.κHBar * ζ * ‖tr.gSeq t‖ * ‖tr.x (t + 1) - tr.x t‖ ≤
          (4 * cfg.α * cfg.κHBar * ζ / μ : ℝ) * ‖tr.gSeq t‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hdx_le
        (mul_nonneg (mul_nonneg (mul_nonneg hα_pos.le cfg.hκH) hζ.le)
          (norm_nonneg (tr.gSeq t)))).trans_eq (by ring)
    have hsum_C :
        (8 * (L + cfg.α * sigmaMax cfg L + 2 * cfg.θ) / μ ^ 2 : ℝ) * ‖tr.gSeq t‖ ^ 2 +
            (4 * cfg.α * cfg.κHBar * ζ / μ : ℝ) * ‖tr.gSeq t‖ ^ 2 =
          C * ‖tr.gSeq t‖ ^ 2 := by
      simp only [C, localC_apply]
      ring
    linarith
  refine ⟨t₁, ht₁_ge, hstep, hquad, fun t ht ↦ ?_⟩
  have h1 := hquad t ht
  have h2 : ‖tr.gSeq t‖ ≤ 1 / (2 * C) := (hsmall t ht).trans (min_le_right _ _)
  have hmul : C * ‖tr.gSeq t‖ ≤ 1 / 2 := by
    calc
      C * ‖tr.gSeq t‖ ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left h2 hC_pos.le
      _ = 1 / 2 := by field_simp [hC_pos.ne']
  calc
    ‖tr.gSeq (t + 1)‖ ≤ (C * ‖tr.gSeq t‖) * ‖tr.gSeq t‖ := h1.trans_eq (by ring)
    _ ≤ (1 / 2 : ℝ) * ‖tr.gSeq t‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)

/-- Full-sequence convergence and unconstrained local Pareto efficiency of the limit point: under
`HasLipschitzHessian`, `HasLowerBound`, `HasLevelSetStrongHessian`, and `HasLocalInexactCondition`,
`tr.x` converges to a point `xStar` satisfying
`Multiobjective.IsLocallyEfficient Set.univ F xStar`. -/
theorem exists_limit_isLocallyEfficient_of_local {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {F_star : Fin m → ℝ} (hB : HasLowerBound F F_star)
    {cfg : MCRMConfig n m} (tr : MCRMTrace F cfg) {μ : ℝ} {t₀ : ℕ}
    (hA3 : HasLevelSetStrongHessian F tr.x tr.σ μ t₀) {ζ : ℝ}
    (hA4 : HasLocalInexactCondition tr ζ) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      Tendsto tr.x atTop (𝓝 xStar) ∧ Multiobjective.IsLocallyEfficient Set.univ F xStar := by
  obtain ⟨t₁, ht₁_ge, hstep, _, hhalf⟩ := local_step_and_quad_decrease hF hB tr hA3 hA4
  have hμ := (hasLevelSetStrongHessian_iff.mp hA3).1
  have hg_pow : ∀ k : ℕ, ‖tr.gSeq (t₁ + k)‖ ≤ (1 / 2 : ℝ) ^ k * ‖tr.gSeq t₁‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        ‖tr.gSeq (t₁ + (k + 1))‖ = ‖tr.gSeq (t₁ + k + 1)‖ := by rw [Nat.add_assoc]
        _ ≤ (1 / 2 : ℝ) * ‖tr.gSeq (t₁ + k)‖ := hhalf (t₁ + k) (Nat.le_add_right t₁ k)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖tr.gSeq t₁‖) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * ‖tr.gSeq t₁‖ := by ring
  have hsumm_g : Summable (fun k : ℕ ↦ ‖tr.gSeq (t₁ + k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_pow
      (summable_geometric_two.mul_right ‖tr.gSeq t₁‖)
  have hstep_tail : ∀ k : ℕ,
      ‖tr.x (t₁ + k + 1) - tr.x (t₁ + k)‖ ≤ (4 / μ : ℝ) * ‖tr.gSeq (t₁ + k)‖ := by
    intro k
    have ht2 : 2 ≤ t₁ + k := le_trans (le_max_right t₀ 2) (ht₁_ge.trans (Nat.le_add_right t₁ k))
    rcases tr.lam_mem_simplex ht2 with ⟨hnn, hsum⟩
    rw [tr.gSeq_apply]
    exact hstep (t₁ + k) (Nat.le_add_right _ _) (tr.lam (t₁ + k)) hnn hsum
  have hsumm_dx : Summable (fun k : ℕ ↦ dist (tr.x (t₁ + k)) (tr.x (t₁ + (k + 1)))) := by
    have h : Summable (fun k : ℕ ↦ ‖tr.x (t₁ + k + 1) - tr.x (t₁ + k)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hstep_tail (hsumm_g.mul_left _)
    exact h.congr fun k ↦ by rw [dist_eq_norm, norm_sub_rev, Nat.add_assoc]
  obtain ⟨xStar, hx_shift⟩ := CompleteSpace.complete (cauchySeq_of_summable_dist hsumm_dx)
  have hx_tend : Tendsto tr.x atTop (𝓝 xStar) := by
    change Tendsto (fun k : ℕ ↦ tr.x (t₁ + k)) atTop (𝓝 xStar) at hx_shift
    rw [Metric.tendsto_atTop] at hx_shift ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hx_shift ε hε
    refine ⟨t₁ + N, fun t ht ↦ ?_⟩
    rw [(Nat.add_sub_cancel' (le_trans (Nat.le_add_right _ _) ht)).symm]
    exact hN (t - t₁) (by omega)
  obtain ⟨lamStar, hlamStar_nn, hlamStar_sum, hgrad0⟩ :=
    Multiobjective.isParetoCritical_iff_gradient.mp
      (isParetoCritical_of_tendsto_subseq hF hB tr strictMono_id hx_tend)
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ j : Fin m, lamStar j * F y j
  have hq_cd : ContDiff ℝ 2 q :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul (hF.contDiff j)
  have hq_hasGrad : ∀ y : EuclideanSpace ℝ (Fin n),
      HasGradientAt q (∑ j : Fin m, lamStar j • gradient (fun z ↦ F z j) y) y := by
    intro y
    rw [hasGradientAt_iff_hasFDerivAt]
    have hterm : ∀ j : Fin m,
        HasFDerivAt (fun z ↦ lamStar j * F z j)
          (lamStar j • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
            (gradient (fun z ↦ F z j) y)) y := fun j ↦
      (((hF.contDiff j).differentiable (by norm_num))
        y).hasGradientAt.hasFDerivAt.const_smul (lamStar j)
    simpa only [q, Finset.sum_fn, map_sum, map_smul, smul_eq_mul] using
      HasFDerivAt.sum fun j _ ↦ hterm j
  have hq_grad0 : gradient q xStar = 0 := by
    rw [(hq_hasGrad xStar).gradient, hgrad0]
  have hcont_hess : ∀ j : Fin m, Continuous (hessianOp (fun y ↦ F y j)) := by
    intro j
    have heq : hessianOp (fun y ↦ F y j) = fun z ↦ fderiv ℝ (gradient fun y ↦ F y j) z :=
      funext (hessianOp_def _)
    rw [heq]
    exact (contDiff_one_gradient_of_contDiff_two (hF.contDiff j)).continuous_fderiv (by norm_num)
  have hhess_xStar : ∀ j : Fin m, ∀ w : EuclideanSpace ℝ (Fin n),
      μ * ‖w‖ ^ 2 ≤ ⟪hessianOp (fun z ↦ F z j) xStar w, w⟫_ℝ := by
    intro j w
    have hev_ge : ∀ᶠ t : ℕ in atTop,
        μ * ‖w‖ ^ 2 ≤ ⟪hessianOp (fun z ↦ F z j) (tr.x t) w, w⟫_ℝ :=
      eventually_atTop.mpr ⟨t₀, fun t ht ↦ hessianOp_ge_mu_of_ge_t0 tr hA3 t ht j w⟩
    have htend_in :
        Tendsto (fun t ↦ ⟪hessianOp (fun z ↦ F z j) (tr.x t) w, w⟫_ℝ) atTop
          (𝓝 ⟪hessianOp (fun z ↦ F z j) xStar w, w⟫_ℝ) :=
      ((((hcont_hess j).clm_apply continuous_const).continuousAt.tendsto).comp hx_tend).inner
        tendsto_const_nhds
    exact ge_of_tendsto htend_in hev_ge
  have hq_hess : ∀ w : EuclideanSpace ℝ (Fin n), μ * ‖w‖ ^ 2 ≤ ⟪hessianOp q xStar w, w⟫_ℝ := by
    intro w
    have hgrad_q : gradient q = fun y ↦ ∑ j : Fin m, lamStar j • gradient (fun z ↦ F z j) y :=
      funext fun y ↦ (hq_hasGrad y).gradient
    have hhasF : HasFDerivAt (gradient q)
        (∑ j : Fin m, lamStar j • hessianOp (fun z ↦ F z j) xStar) xStar := by
      rw [hgrad_q]
      have hterm : ∀ j : Fin m,
          HasFDerivAt (fun y ↦ lamStar j • gradient (fun z ↦ F z j) y)
            (lamStar j • hessianOp (fun z ↦ F z j) xStar) xStar := fun j ↦ by
        rw [hessianOp_def]
        exact (((contDiff_one_gradient_of_contDiff_two (hF.contDiff j)).differentiable one_ne_zero)
          xStar).hasFDerivAt.const_smul (lamStar j)
      simpa only [Finset.sum_fn] using HasFDerivAt.sum fun j _ ↦ hterm j
    have hhess_eq :
        hessianOp q xStar = ∑ j : Fin m, lamStar j • hessianOp (fun z ↦ F z j) xStar := by
      rw [hessianOp_def]
      exact hhasF.fderiv
    rw [hhess_eq, sum_apply, sum_inner]
    calc
      μ * ‖w‖ ^ 2 = ∑ j : Fin m, lamStar j * (μ * ‖w‖ ^ 2) := by
        rw [← Finset.sum_mul, hlamStar_sum, one_mul]
      _ ≤ ∑ j : Fin m, lamStar j * ⟪hessianOp (fun z ↦ F z j) xStar w, w⟫_ℝ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hhess_xStar j w) (hlamStar_nn j)
      _ = ∑ j : Fin m, ⟪(lamStar j • hessianOp (fun z ↦ F z j) xStar) w, w⟫_ℝ := by
        simp only [smul_apply, inner_smul_left, starRingEnd_apply, star_trivial]
  obtain ⟨r, hr_pos, hr_min⟩ := strictLocalMin_of_grad_eq_zero_of_hessianOp_pos hq_cd hq_grad0 hμ
    hq_hess
  exact ⟨xStar, hx_tend, isLocallyEfficient_of_scalar_strictLocalMin hlamStar_nn
    ⟨Metric.ball xStar r, Metric.ball_mem_nhds xStar hr_pos, hr_min⟩⟩

/-- Specialization of `exists_limit_isLocallyEfficient_of_local` at `t₀ = 1` under
`HasPaperA3 F tr.x cfg.x₀ cfg.x₁ cfg.σ₁ μ 1`. -/
theorem exists_limit_isLocallyEfficient_of_hasPaperA3_one {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {F_star : Fin m → ℝ} (hB : HasLowerBound F F_star)
    {cfg : MCRMConfig n m} (tr : MCRMTrace F cfg) {μ : ℝ}
    (hA3 : HasPaperA3 F tr.x cfg.x₀ cfg.x₁ cfg.σ₁ μ 1) {ζ : ℝ}
    (hA4 : HasLocalInexactCondition tr ζ) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      Tendsto tr.x atTop (𝓝 xStar) ∧ Multiobjective.IsLocallyEfficient Set.univ F xStar :=
  exists_limit_isLocallyEfficient_of_local hF hB tr
    (hA3.to_hasLevelSetStrongHessian_of_t0_eq_one tr) hA4

end LocalContractionAndEfficiency

end Papers.arxiv_2506_08181
