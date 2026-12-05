module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kansei Ushiyama, "A $\sqrt{2}$-accelerated
   FISTA for composite strongly convex problems", arXiv:2509.09295,
   https://arxiv.org/abs/2509.09295. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.Convex.Strong
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Continuous-Time ITEM ODE, Lyapunov Monotonicity, and Convergence Rates

Continuous-time analysis on real Hilbert spaces of the Information-Theoretic Exact Method (ITEM)
ordinary differential equation for minimizing a differentiable $\mu$-convex objective
$f : H \to \mathbb{R}$ with $\mu \ge 0$, formalizing the continuous-time model and convergence
theory of Kansei Ushiyama, *A $\sqrt{2}$-accelerated FISTA for composite strongly convex problems*
(`arXiv:2509.09295`) under standard Lean axioms.

When $\mu > 0$, the second-order ITEM ODE
$$\ddot{x}(t) + 3\sqrt{\mu}\coth(\sqrt{\mu}t)\,\dot{x}(t) + 2\nabla f(x(t)) = 0$$
and its coupled first-order state-velocity system in $(x(t), v(t))$ involve hyperbolic coefficients
$\sinh^2(\sqrt{\mu}t)/\mu$, $2\sqrt{\mu}\coth(\sqrt{\mu}t)$, and $\tanh(\sqrt{\mu}t)/\sqrt{\mu}$,
which extend continuously as $\mu \to 0^+$ to $t^2$, $2/t$, and $t$, recovering the Optimized
Gradient Method (OGM) ODE $\ddot{x}(t) + (3/t)\dot{x}(t) + 2\nabla f(x(t)) = 0$.

## Main declarations

* **Continuous-extension hyperbolic coefficients (`Papers.arxiv_2509_09295`)**:
  `itemSinhSqDiv`, `itemSinhSqDiv_def`, `itemSinhSqDiv_zero_left`, `itemSinhSqDiv_of_pos`,
  `itemSinhSqDiv_zero_right`, `itemSinhSqDiv_nonneg`, `itemSinhSqDiv_pos`,
  `one_add_mul_itemSinhSqDiv`, `le_itemSinhSqDiv`, `tendsto_sinh_sq_div_zero`,
  `continuousWithinAt_itemSinhSqDiv_zero`, `itemDampingX`, `itemDampingX_def`,
  `itemDampingX_zero_left`, `itemDampingX_of_pos`, `three_div_two_mul_itemDampingX_zero`,
  `three_div_two_mul_itemDampingX_of_pos`, `tendsto_two_mul_sqrt_mul_coth`,
  `continuousWithinAt_itemDampingX_zero`, `itemDampingV`, `itemDampingV_def`,
  `itemDampingV_zero_left`, `itemDampingV_of_pos`, `itemDampingV_zero_right`,
  `itemDampingV_nonneg`, `tendsto_tanh_div_sqrt`, `continuousWithinAt_itemDampingV_zero`,
  `itemDampingX_mul_itemDampingV`, `itemSinhSqDiv_mul_itemDampingX`,
  `two_mul_cosh_sq_mul_itemDampingV_of_pos`, `hasDerivAt_itemSinhSqDiv`,
  `hasDerivAt_itemSinhSqDiv_of_pos`, `hasDerivAt_cosh_sqrt_mul_sq`, `hasDerivAt_itemDampingX`.
* **First- and second-order ITEM ODE (`Papers.arxiv_2509_09295`)**:
  `IsItemOdeSolution`, `isItemOdeSolution_def`, `isItemOdeSolution_iff`,
  `isItemOdeSolution_of_pos_iff`, `isItemOdeSolution_zero_iff`,
  `IsSecondOrderItemOdeSolution`, `isSecondOrderItemOdeSolution_def`,
  `isSecondOrderItemOdeSolution_iff`, `isSecondOrderItemOdeSolution_of_pos_iff`,
  `isSecondOrderItemOdeSolution_zero_iff`, `IsItemOdeSolution.isSecondOrderItemOdeSolution`.
* **Lyapunov energy, monotonicity, and objective/velocity rates (`Papers.arxiv_2509_09295`)**:
  `itemOdeLyapunov`, `itemOdeLyapunov_def`, `itemOdeLyapunov_apply`, `itemOdeLyapunov_of_pos`,
  `itemOdeLyapunov_zero_left`, `itemOdeLyapunov_zero_time`,
  `IsItemOdeSolution.itemOdeLyapunov_zero`, `hasDerivAt_itemOdeLyapunov`,
  `deriv_itemOdeLyapunov_nonpos`, `antitoneOn_itemOdeLyapunov`,
  `sub_half_norm_sq_nonneg_of_isMinOn`, `sub_half_norm_sq_le_of_isItemOdeSolution`,
  `sub_half_norm_sq_le_of_isItemOdeSolution_of_pos`, `norm_v_sub_sq_le_of_isItemOdeSolution`,
  `norm_x_sub_le_of_isItemOdeSolution`, `sub_le_tanh_div_itemSinhSqDiv_of_isItemOdeSolution`,
  `sub_le_tanh_mul_div_sinh_sq_of_isItemOdeSolution`, `sub_le_min_exp_inv_sq_of_isItemOdeSolution`,
  `sub_le_one_div_sq_of_isItemOdeSolution_zero`, `sub_le_piecewise_rate_of_isItemOdeSolution`.
* **Closed-form quadratic trajectories and Hilbert-space witnesses (`Papers.arxiv_2509_09295`)**:
  `quadraticItemX`, `quadraticItemX_def`, `quadraticItemX_apply`, `quadraticItemX_zero_time`,
  `quadraticItemV`, `quadraticItemV_def`, `quadraticItemV_apply`, `quadraticItemV_zero_time`,
  `differentiable_half_mul_norm_sub_sq`, `gradient_half_mul_norm_sub_sq`,
  `strongConvexOn_half_mul_norm_sub_sq`, `isMinOn_half_mul_norm_sub_sq`,
  `isItemOdeSolution_quadraticItem`, `itemOdeLyapunov_quadraticItem`,
  `quadraticItem_joint_witness`, `exists_nontrivial_itemOde_witness`.

## Source correspondence

Anchored to `main.tex`:
* `\label{sec:notation}`: hyperbolic identities (`one_add_mul_itemSinhSqDiv`, `le_itemSinhSqDiv`)
  and $\mu$-convexity via `StrongConvexOn Set.univ μ f`.
* `\label{ITEMODE}`: `IsSecondOrderItemOdeSolution`, `isSecondOrderItemOdeSolution_of_pos_iff`,
  `isSecondOrderItemOdeSolution_zero_iff`, `IsItemOdeSolution.isSecondOrderItemOdeSolution`.
* `\label{sec:ITEMODE}` and `\label{ITEM1}`: `itemDampingX`, `itemDampingV`,
  `tendsto_two_mul_sqrt_mul_coth`, `tendsto_tanh_div_sqrt`, `IsItemOdeSolution`,
  `isItemOdeSolution_of_pos_iff`, `isItemOdeSolution_zero_iff`.
* `\label{lyapuc}`: `itemSinhSqDiv`, `tendsto_sinh_sq_div_zero`, `itemOdeLyapunov`,
  `itemOdeLyapunov_of_pos`, `itemOdeLyapunov_zero_left`, `itemOdeLyapunov_zero_time`.
* `\label{prop:ITEMODE}`, and `\label{lyapu2convv}`:
  `hasDerivAt_itemOdeLyapunov`, `deriv_itemOdeLyapunov_nonpos`, `antitoneOn_itemOdeLyapunov`,
  `sub_half_norm_sq_nonneg_of_isMinOn`, `sub_half_norm_sq_le_of_isItemOdeSolution`,
  `sub_half_norm_sq_le_of_isItemOdeSolution_of_pos`, `norm_v_sub_sq_le_of_isItemOdeSolution`.
* `\label{thm2first}` and `\label{thm2second}`: `norm_x_sub_le_of_isItemOdeSolution`,
  `sub_le_tanh_div_itemSinhSqDiv_of_isItemOdeSolution`,
  `sub_le_tanh_mul_div_sinh_sq_of_isItemOdeSolution`, `sub_le_min_exp_inv_sq_of_isItemOdeSolution`,
  `sub_le_one_div_sq_of_isItemOdeSolution_zero`, `sub_le_piecewise_rate_of_isItemOdeSolution`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter InnerProductSpace Set
open scoped Gradient Topology

noncomputable section

namespace Papers.arxiv_2509_09295

/-! ### Continuous-extension hyperbolic coefficients -/

section HyperbolicCoefficients

/-- Continuous extension of $\sinh^2(\sqrt{\mu}\,t) / \mu$ to $\mu = 0$, taking the value $t^2$
at $\mu = 0$. -/
def itemSinhSqDiv (μ t : ℝ) : ℝ :=
  if μ = 0 then t ^ 2 else Real.sinh (Real.sqrt μ * t) ^ 2 / μ

theorem itemSinhSqDiv_def (μ t : ℝ) :
    itemSinhSqDiv μ t = if μ = 0 then t ^ 2 else Real.sinh (Real.sqrt μ * t) ^ 2 / μ :=
  rfl

@[simp, grind =]
theorem itemSinhSqDiv_zero_left (t : ℝ) : itemSinhSqDiv 0 t = t ^ 2 := by
  simp [itemSinhSqDiv_def]

/-- For strictly positive $\mu$, `itemSinhSqDiv μ t` equals $\sinh^2(\sqrt{\mu}\,t) / \mu$. -/
theorem itemSinhSqDiv_of_pos {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    itemSinhSqDiv μ t = Real.sinh (Real.sqrt μ * t) ^ 2 / μ := by
  simp [itemSinhSqDiv_def, hμ.ne']

@[simp, grind =]
theorem itemSinhSqDiv_zero_right (μ : ℝ) : itemSinhSqDiv μ 0 = 0 := by
  by_cases hμ : μ = 0 <;> simp [itemSinhSqDiv_def, hμ]

/-- Nonnegativity of `itemSinhSqDiv μ t` for $\mu \ge 0$. -/
theorem itemSinhSqDiv_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) : 0 ≤ itemSinhSqDiv μ t := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · rw [itemSinhSqDiv_zero_left]
    exact sq_nonneg t
  · rw [itemSinhSqDiv_of_pos hμ_pos]
    exact div_nonneg (sq_nonneg _) hμ_pos.le

/-- Strict positivity of `itemSinhSqDiv μ t` for $\mu \ge 0$ and $t \ne 0$. -/
theorem itemSinhSqDiv_pos {μ t : ℝ} (hμ : 0 ≤ μ) (ht : t ≠ 0) : 0 < itemSinhSqDiv μ t := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · rw [itemSinhSqDiv_zero_left]
    exact sq_pos_of_ne_zero ht
  · rw [itemSinhSqDiv_of_pos hμ_pos]
    have hmul : Real.sqrt μ * t ≠ 0 := mul_ne_zero (Real.sqrt_pos.mpr hμ_pos).ne' ht
    exact div_pos (sq_pos_of_ne_zero (Real.sinh_ne_zero.mpr hmul)) hμ_pos

/-- Pythagorean identity $1 + \mu\,\mathrm{itemSinhSqDiv}(\mu, t) = \cosh^2(\sqrt{\mu}\,t)$
for $\mu \ge 0$. -/
theorem one_add_mul_itemSinhSqDiv {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) :
    1 + μ * itemSinhSqDiv μ t = Real.cosh (Real.sqrt μ * t) ^ 2 := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · simp
  · rw [itemSinhSqDiv_of_pos hμ_pos, mul_div_cancel₀ _ hμ_pos.ne']
    linarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt μ * t)]

private lemma self_le_sinh_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  let g : ℝ → ℝ := fun s ↦ Real.sinh s - s
  have hcont : ContinuousOn g (Set.Icc 0 u) := by fun_prop
  have hgd : ∀ s : ℝ, HasDerivAt g (Real.cosh s - 1) s :=
    fun s ↦ (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s)
  have hdiff : DifferentiableOn ℝ g (interior (Set.Icc 0 u)) :=
    fun s _ ↦ (hgd s).differentiableAt.differentiableWithinAt
  have hderiv : ∀ s ∈ interior (Set.Icc 0 u), 0 ≤ deriv g s := by
    intro s _
    rw [(hgd s).deriv]
    linarith [Real.one_le_cosh s]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont hdiff hderiv
  have h0 := hmono (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  dsimp [g] at h0
  linarith [Real.sinh_zero]

private lemma sq_le_sinh_sq (u : ℝ) : u ^ 2 ≤ Real.sinh u ^ 2 := by
  have habs : |u| ≤ |Real.sinh u| := by
    rcases le_total 0 u with hu | hu
    · have hsh : 0 ≤ Real.sinh u := (self_le_sinh_of_nonneg hu).trans' hu
      rw [abs_of_nonneg hu, abs_of_nonneg hsh]
      exact self_le_sinh_of_nonneg hu
    · have hneg : 0 ≤ -u := neg_nonneg.mpr hu
      have hsh : 0 ≤ Real.sinh (-u) := (self_le_sinh_of_nonneg hneg).trans' hneg
      rw [← abs_neg u, ← abs_neg (Real.sinh u), ← Real.sinh_neg, abs_of_nonneg hneg,
        abs_of_nonneg hsh]
      exact self_le_sinh_of_nonneg hneg
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) habs 2

/-- Quadratic lower bound $t^2 \le \mathrm{itemSinhSqDiv}(\mu, t)$ for $\mu \ge 0$, extending
$\mu t^2 \le \sinh^2(\sqrt{\mu}\,t)$. -/
theorem le_itemSinhSqDiv {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) : t ^ 2 ≤ itemSinhSqDiv μ t := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · simp
  · rw [itemSinhSqDiv_of_pos hμ_pos, le_div_iff₀ hμ_pos]
    calc
      t ^ 2 * μ = (Real.sqrt μ * t) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hμ_pos.le, mul_comm]
      _ ≤ Real.sinh (Real.sqrt μ * t) ^ 2 := sq_le_sinh_sq (Real.sqrt μ * t)

/-- State damping coefficient of the first-order ITEM ODE:
$2\sqrt{\mu}\coth(\sqrt{\mu}\,t)$ for $\mu \ne 0$, extended continuously by $2 / t$ at $\mu = 0$. -/
def itemDampingX (μ t : ℝ) : ℝ :=
  if μ = 0 then 2 / t else 2 * Real.sqrt μ * Real.coth (Real.sqrt μ * t)

theorem itemDampingX_def (μ t : ℝ) :
    itemDampingX μ t = if μ = 0 then 2 / t else 2 * Real.sqrt μ * Real.coth (Real.sqrt μ * t) :=
  rfl

@[simp, grind =]
theorem itemDampingX_zero_left (t : ℝ) : itemDampingX 0 t = 2 / t := by
  simp [itemDampingX_def]

/-- For strictly positive $\mu$, `itemDampingX μ t` equals $2\sqrt{\mu}\coth(\sqrt{\mu}\,t)$. -/
theorem itemDampingX_of_pos {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    itemDampingX μ t = 2 * Real.sqrt μ * Real.coth (Real.sqrt μ * t) := by
  simp [itemDampingX_def, hμ.ne']

/-- At $\mu = 0$, `(3 / 2) * itemDampingX 0 t` equals the second-order OGM ODE damping
coefficient $3 / t$. -/
theorem three_div_two_mul_itemDampingX_zero (t : ℝ) :
    (3 / 2 : ℝ) * itemDampingX 0 t = 3 / t := by
  rw [itemDampingX_zero_left]
  ring

/-- For strictly positive $\mu$, `(3 / 2) * itemDampingX μ t` equals the second-order ITEM ODE
damping coefficient $3\sqrt{\mu}\coth(\sqrt{\mu}\,t)$. -/
theorem three_div_two_mul_itemDampingX_of_pos {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    (3 / 2 : ℝ) * itemDampingX μ t = 3 * Real.sqrt μ * Real.coth (Real.sqrt μ * t) := by
  rw [itemDampingX_of_pos hμ]
  ring

/-- Velocity weight of the first-order ITEM ODE:
$\tanh(\sqrt{\mu}\,t) / \sqrt{\mu}$ for $\mu \ne 0$, extended continuously by $t$ at $\mu = 0$. -/
def itemDampingV (μ t : ℝ) : ℝ :=
  if μ = 0 then t else Real.tanh (Real.sqrt μ * t) / Real.sqrt μ

theorem itemDampingV_def (μ t : ℝ) :
    itemDampingV μ t = if μ = 0 then t else Real.tanh (Real.sqrt μ * t) / Real.sqrt μ :=
  rfl

@[simp, grind =]
theorem itemDampingV_zero_left (t : ℝ) : itemDampingV 0 t = t := by
  simp [itemDampingV_def]

/-- For strictly positive $\mu$, `itemDampingV μ t` equals $\tanh(\sqrt{\mu}\,t) / \sqrt{\mu}$. -/
theorem itemDampingV_of_pos {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    itemDampingV μ t = Real.tanh (Real.sqrt μ * t) / Real.sqrt μ := by
  simp [itemDampingV_def, hμ.ne']

@[simp, grind =]
theorem itemDampingV_zero_right (μ : ℝ) : itemDampingV μ 0 = 0 := by
  by_cases hμ : μ = 0 <;> simp [itemDampingV_def, hμ]

/-- Nonnegativity of `itemDampingV μ t` for $\mu \ge 0$ and $t \ge 0$. -/
theorem itemDampingV_nonneg {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t) : 0 ≤ itemDampingV μ t := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · simpa using ht
  · rw [itemDampingV_of_pos hμ_pos]
    have hsq : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ_pos
    exact div_nonneg (Real.tanh_nonneg (mul_nonneg hsq.le ht)) hsq.le

/-! ### Continuity limits as $\mu \to 0^+$ and differential coupling identities -/

private lemma ici_zero_eq_insert_ioi : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
  ext x
  simp [le_iff_eq_or_lt, eq_comm]

private lemma tendsto_sinh_sqrt_mul_div_sqrt (t : ℝ) :
    Tendsto (fun μ : ℝ ↦ Real.sinh (Real.sqrt μ * t) / Real.sqrt μ) (𝓝[>] 0) (𝓝 t) := by
  by_cases ht : t = 0
  · subst ht
    simp
  · have hd : HasDerivAt Real.sinh 1 0 := by
      simpa [Real.cosh_zero] using Real.hasDerivAt_sinh 0
    have hslope : Tendsto (fun u : ℝ ↦ u⁻¹ * Real.sinh u) (𝓝[≠] 0) (𝓝 1) := by
      have hs := hasDerivAt_iff_tendsto_slope.mp hd
      refine hs.congr fun u ↦ ?_
      simp [slope_def_field, div_eq_inv_mul]
    have harg : Tendsto (fun μ : ℝ ↦ Real.sqrt μ * t) (𝓝[>] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous fun μ : ℝ ↦ Real.sqrt μ * t := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with μ hμ
        exact mul_ne_zero (Real.sqrt_pos.mpr hμ).ne' ht
    have hcomp := (hslope.comp harg).const_mul t
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    have hsq : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    dsimp only [Function.comp_apply]
    field_simp [ht, hsq]

/-- Right-hand continuity limit $\sinh^2(\sqrt{\mu}\,t) / \mu \to t^2$ as $\mu \to 0^+$. -/
theorem tendsto_sinh_sq_div_zero (t : ℝ) :
    Tendsto (fun μ : ℝ ↦ Real.sinh (Real.sqrt μ * t) ^ 2 / μ) (𝓝[>] 0) (𝓝 (t ^ 2)) := by
  refine ((tendsto_sinh_sqrt_mul_div_sqrt t).pow 2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  rw [div_pow, Real.sq_sqrt (le_of_lt hμ)]

/-- Right-continuity of `μ ↦ itemSinhSqDiv μ t` at $\mu = 0$ on $[0, \infty)$. -/
theorem continuousWithinAt_itemSinhSqDiv_zero (t : ℝ) :
    ContinuousWithinAt (fun μ ↦ itemSinhSqDiv μ t) (Set.Ici 0) 0 := by
  rw [ContinuousWithinAt, itemSinhSqDiv_zero_left, ici_zero_eq_insert_ioi, nhdsWithin_insert,
    tendsto_sup]
  refine ⟨?_, (tendsto_sinh_sq_div_zero t).congr' ?_⟩
  · simpa using tendsto_pure_nhds (fun μ ↦ itemSinhSqDiv μ t) 0
  · filter_upwards [self_mem_nhdsWithin] with μ hμ
    exact (itemSinhSqDiv_of_pos hμ t).symm

/-- Right-hand continuity limit $2\sqrt{\mu}\coth(\sqrt{\mu}\,t) \to 2 / t$ as $\mu \to 0^+$
for $t \ne 0$. -/
theorem tendsto_two_mul_sqrt_mul_coth {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun μ : ℝ ↦ 2 * Real.sqrt μ * Real.coth (Real.sqrt μ * t)) (𝓝[>] 0) (𝓝 (2 / t)) := by
  have hc : Continuous fun μ : ℝ ↦ (2 / t) * Real.mulCoth (Real.sqrt μ * t) := by fun_prop
  have hlim : Tendsto (fun μ : ℝ ↦ (2 / t) * Real.mulCoth (Real.sqrt μ * t))
      (𝓝[>] 0) (𝓝 (2 / t)) := by
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  have hmul : Real.sqrt μ * t ≠ 0 := mul_ne_zero (Real.sqrt_pos.mpr hμ).ne' ht
  rw [Real.mulCoth_of_ne_zero hmul]
  field_simp [ht]

/-- Right-continuity of `μ ↦ itemDampingX μ t` at $\mu = 0$ on $[0, \infty)$ when $t \ne 0$. -/
theorem continuousWithinAt_itemDampingX_zero {t : ℝ} (ht : t ≠ 0) :
    ContinuousWithinAt (fun μ ↦ itemDampingX μ t) (Set.Ici 0) 0 := by
  rw [ContinuousWithinAt, itemDampingX_zero_left, ici_zero_eq_insert_ioi, nhdsWithin_insert,
    tendsto_sup]
  refine ⟨?_, (tendsto_two_mul_sqrt_mul_coth ht).congr' ?_⟩
  · simpa using tendsto_pure_nhds (fun μ ↦ itemDampingX μ t) 0
  · filter_upwards [self_mem_nhdsWithin] with μ hμ
    exact (itemDampingX_of_pos hμ t).symm

/-- Right-hand continuity limit $\tanh(\sqrt{\mu}\,t) / \sqrt{\mu} \to t$ as $\mu \to 0^+$. -/
theorem tendsto_tanh_div_sqrt (t : ℝ) :
    Tendsto (fun μ : ℝ ↦ Real.tanh (Real.sqrt μ * t) / Real.sqrt μ) (𝓝[>] 0) (𝓝 t) := by
  have hcosh : Tendsto (fun μ : ℝ ↦ Real.cosh (Real.sqrt μ * t)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun μ : ℝ ↦ Real.cosh (Real.sqrt μ * t) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto
      (fun μ : ℝ ↦ (Real.sinh (Real.sqrt μ * t) / Real.sqrt μ) / Real.cosh (Real.sqrt μ * t))
      (𝓝[>] 0) (𝓝 (t / 1)) :=
    (tendsto_sinh_sqrt_mul_div_sqrt t).div hcosh one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ _
  rw [Real.tanh_eq_sinh_div_cosh, div_right_comm]

/-- Right-continuity of `μ ↦ itemDampingV μ t` at $\mu = 0$ on $[0, \infty)$. -/
theorem continuousWithinAt_itemDampingV_zero (t : ℝ) :
    ContinuousWithinAt (fun μ ↦ itemDampingV μ t) (Set.Ici 0) 0 := by
  rw [ContinuousWithinAt, itemDampingV_zero_left, ici_zero_eq_insert_ioi, nhdsWithin_insert,
    tendsto_sup]
  refine ⟨?_, (tendsto_tanh_div_sqrt t).congr' ?_⟩
  · simpa using tendsto_pure_nhds (fun μ ↦ itemDampingV μ t) 0
  · filter_upwards [self_mem_nhdsWithin] with μ hμ
    exact (itemDampingV_of_pos hμ t).symm

/-- Product identity `itemDampingX μ t * itemDampingV μ t = 2` for $\mu \ge 0$ and $t \ne 0$. -/
theorem itemDampingX_mul_itemDampingV {μ t : ℝ} (hμ : 0 ≤ μ) (ht : t ≠ 0) :
    itemDampingX μ t * itemDampingV μ t = 2 := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · rw [itemDampingX_zero_left, itemDampingV_zero_left, div_mul_cancel₀ _ ht]
  · have hsq : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
    have hsh : Real.sinh (Real.sqrt μ * t) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero hsq ht)
    have hch : Real.cosh (Real.sqrt μ * t) ≠ 0 := (Real.cosh_pos _).ne'
    rw [itemDampingX_of_pos hμ_pos, itemDampingV_of_pos hμ_pos, Real.coth_def,
      Real.tanh_eq_sinh_div_cosh]
    field_simp [hsq, hsh, hch]

/-- For strictly positive $\mu$, $2\cosh^2(\sqrt{\mu}\,t)\,\mathrm{itemDampingV}(\mu, t) =
2\sinh(\sqrt{\mu}\,t)\cosh(\sqrt{\mu}\,t)/\sqrt{\mu}$. -/
theorem two_mul_cosh_sq_mul_itemDampingV_of_pos {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    2 * Real.cosh (Real.sqrt μ * t) ^ 2 * itemDampingV μ t =
      2 * Real.sinh (Real.sqrt μ * t) * Real.cosh (Real.sqrt μ * t) / Real.sqrt μ := by
  have hsq : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hch : Real.cosh (Real.sqrt μ * t) ≠ 0 := (Real.cosh_pos _).ne'
  rw [itemDampingV_of_pos hμ, Real.tanh_eq_sinh_div_cosh]
  field_simp [hsq, hch]

/-- Coupling identity relating `itemSinhSqDiv`, `itemDampingX`, `Real.cosh`, and `itemDampingV`
for $\mu \ge 0$ and $t \ne 0$. -/
theorem itemSinhSqDiv_mul_itemDampingX {μ t : ℝ} (hμ : 0 ≤ μ) (ht : t ≠ 0) :
    itemSinhSqDiv μ t * itemDampingX μ t =
      2 * Real.cosh (Real.sqrt μ * t) ^ 2 * itemDampingV μ t := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · simp only [itemSinhSqDiv_zero_left, itemDampingX_zero_left, Real.sqrt_zero, zero_mul,
      Real.cosh_zero, one_pow, mul_one, itemDampingV_zero_left]
    field_simp [ht]
  · rw [two_mul_cosh_sq_mul_itemDampingV_of_pos hμ_pos, itemSinhSqDiv_of_pos hμ_pos,
      itemDampingX_of_pos hμ_pos, Real.coth_def]
    have hsq : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
    have hsh : Real.sinh (Real.sqrt μ * t) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero hsq ht)
    field_simp [hμ_pos.ne', hsq, hsh]
    rw [Real.sq_sqrt hμ_pos.le]

private lemma hasDerivAt_sinh_const_mul (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sinh (ω * s)) (ω * Real.cosh (ω * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have h := (Real.hasDerivAt_sinh (ω * t)).comp t hlin
  dsimp only [Function.comp_def] at h
  convert h using 1
  ring

private lemma hasDerivAt_cosh_const_mul (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cosh (ω * s)) (ω * Real.sinh (ω * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have h := (Real.hasDerivAt_cosh (ω * t)).comp t hlin
  dsimp only [Function.comp_def] at h
  convert h using 1
  ring

private lemma hasDerivAt_sinh_const_mul_sq (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sinh (ω * s) ^ 2)
      (2 * ω * Real.sinh (ω * t) * Real.cosh (ω * t)) t := by
  have h := (hasDerivAt_pow 2 (Real.sinh (ω * t))).comp t (hasDerivAt_sinh_const_mul ω t)
  dsimp only [Function.comp_def] at h
  convert h using 1
  ring

private lemma hasDerivAt_cosh_const_mul_sq (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cosh (ω * s) ^ 2)
      (2 * ω * Real.sinh (ω * t) * Real.cosh (ω * t)) t := by
  have h := (hasDerivAt_pow 2 (Real.cosh (ω * t))).comp t (hasDerivAt_cosh_const_mul ω t)
  dsimp only [Function.comp_def] at h
  convert h using 1
  ring

/-- Time derivative of `itemSinhSqDiv μ` for $\mu \ge 0$, expressed uniformly across $\mu = 0$
and $\mu > 0$ via $2\cosh^2(\sqrt{\mu}\,t)\,\mathrm{itemDampingV}(\mu, t)$. -/
theorem hasDerivAt_itemSinhSqDiv {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) :
    HasDerivAt (itemSinhSqDiv μ)
      (2 * Real.cosh (Real.sqrt μ * t) ^ 2 * itemDampingV μ t) t := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · rw [funext itemSinhSqDiv_zero_left]
    simpa using hasDerivAt_pow 2 t
  · have hfn : itemSinhSqDiv μ = fun s ↦ Real.sinh (Real.sqrt μ * s) ^ 2 / μ :=
      funext (itemSinhSqDiv_of_pos hμ_pos)
    rw [hfn, two_mul_cosh_sq_mul_itemDampingV_of_pos hμ_pos]
    convert (hasDerivAt_sinh_const_mul_sq (Real.sqrt μ) t).div_const μ using 1
    have hsq : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
    field_simp [hμ_pos.ne', hsq]
    rw [Real.sq_sqrt hμ_pos.le]
    ring

/-- Time derivative of `itemSinhSqDiv μ` for strictly positive $\mu$. -/
theorem hasDerivAt_itemSinhSqDiv_of_pos {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (itemSinhSqDiv μ)
      (2 * Real.sinh (Real.sqrt μ * t) * Real.cosh (Real.sqrt μ * t) / Real.sqrt μ) t := by
  rw [← two_mul_cosh_sq_mul_itemDampingV_of_pos hμ]
  exact hasDerivAt_itemSinhSqDiv hμ.le t

/-- Time derivative of $s \mapsto \cosh^2(\sqrt{\mu}\,s)$ for $\mu \ge 0$, expressed via
$\mu \cdot (2\cosh^2(\sqrt{\mu}\,t)\,\mathrm{itemDampingV}(\mu, t))$. -/
theorem hasDerivAt_cosh_sqrt_mul_sq {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cosh (Real.sqrt μ * s) ^ 2)
      (μ * (2 * Real.cosh (Real.sqrt μ * t) ^ 2 * itemDampingV μ t)) t := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · simp only [Real.sqrt_zero, zero_mul, Real.cosh_zero, one_pow]
    exact hasDerivAt_const t 1
  · rw [two_mul_cosh_sq_mul_itemDampingV_of_pos hμ_pos]
    convert hasDerivAt_cosh_const_mul_sq (Real.sqrt μ) t using 1
    have hsq : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
    field_simp [hsq]
    rw [Real.sq_sqrt hμ_pos.le]

/-- Time derivative of `itemDampingX μ` away from $t = 0$ for $\mu \ge 0$:
$\frac{\mathrm{d}}{\mathrm{d}t}\mathrm{itemDampingX}(\mu, t) =
-2 / \mathrm{itemSinhSqDiv}(\mu, t)$. -/
theorem hasDerivAt_itemDampingX {μ t : ℝ} (hμ : 0 ≤ μ) (ht : t ≠ 0) :
    HasDerivAt (itemDampingX μ) (-2 / itemSinhSqDiv μ t) t := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · rw [show itemDampingX 0 = fun s ↦ 2 / s from funext itemDampingX_zero_left,
      itemSinhSqDiv_zero_left]
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * s⁻¹) (2 * (-(t ^ 2)⁻¹)) t :=
      (hasDerivAt_inv ht).const_mul 2
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv
      (by ring)
    ring
  · have hfn : itemDampingX μ = fun s ↦ 2 * Real.sqrt μ * Real.coth (Real.sqrt μ * s) :=
      funext (itemDampingX_of_pos hμ_pos)
    rw [hfn, itemSinhSqDiv_of_pos hμ_pos]
    have hsq : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
    have hmul : Real.sqrt μ * t ≠ 0 := mul_ne_zero hsq ht
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.sqrt μ * s) (Real.sqrt μ) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt μ)
    have hcoth : HasDerivAt (fun s : ℝ ↦ Real.coth (Real.sqrt μ * s))
        ((-1 / Real.sinh (Real.sqrt μ * t) ^ 2) * Real.sqrt μ) t := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_coth hmul).comp t hlin
    convert hcoth.const_mul (2 * Real.sqrt μ) using 1
    have hsh : Real.sinh (Real.sqrt μ * t) ≠ 0 := Real.sinh_ne_zero.mpr hmul
    field_simp [hμ_pos.ne', hsh]
    rw [Real.sq_sqrt hμ_pos.le]

end HyperbolicCoefficients

/-! ### First-order and second-order ITEM ODE on a real Hilbert space -/

section ItemOdeSystems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Solution predicate for the first-order continuous-time ITEM ODE system on $[0, \infty)$ with
initial state $x(0) = v(0) = x_0$: $(x, v)$ are continuous on $[0, \infty)$ and satisfy
$\dot{x}(t) = \mathrm{itemDampingX}(\mu, t)(v(t) - x(t))$ and
$\dot{v}(t) = \mathrm{itemDampingV}(\mu, t)(\mu(x(t) - v(t)) - \nabla f(x(t)))$ for all $t > 0$. -/
def IsItemOdeSolution (f : H → ℝ) (μ : ℝ) (x₀ : H) (x v : ℝ → H) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧ ContinuousOn v (Set.Ici 0) ∧ x 0 = x₀ ∧ v 0 = x₀ ∧
    ∀ t > 0, HasDerivAt x (itemDampingX μ t • (v t - x t)) t ∧
      HasDerivAt v (itemDampingV μ t • (μ • (x t - v t) - ∇ f (x t))) t

theorem isItemOdeSolution_def (f : H → ℝ) (μ : ℝ) (x₀ : H) (x v : ℝ → H) :
    IsItemOdeSolution f μ x₀ x v ↔
      ContinuousOn x (Set.Ici 0) ∧ ContinuousOn v (Set.Ici 0) ∧ x 0 = x₀ ∧ v 0 = x₀ ∧
        ∀ t > 0, HasDerivAt x (itemDampingX μ t • (v t - x t)) t ∧
          HasDerivAt v (itemDampingV μ t • (μ • (x t - v t) - ∇ f (x t))) t :=
  Iff.rfl

@[simp, grind =]
theorem isItemOdeSolution_iff {f : H → ℝ} {μ : ℝ} {x₀ : H} {x v : ℝ → H} :
    IsItemOdeSolution f μ x₀ x v ↔
      ContinuousOn x (Set.Ici 0) ∧ ContinuousOn v (Set.Ici 0) ∧ x 0 = x₀ ∧ v 0 = x₀ ∧
        ∀ t > 0, HasDerivAt x (itemDampingX μ t • (v t - x t)) t ∧
          HasDerivAt v (itemDampingV μ t • (μ • (x t - v t) - ∇ f (x t))) t :=
  Iff.rfl

/-- For $\mu > 0$, `IsItemOdeSolution` expands directly with the hyperbolic coefficients
$2\sqrt{\mu}\coth(\sqrt{\mu}\,t)$ and $\tanh(\sqrt{\mu}\,t)/\sqrt{\mu}$. -/
theorem isItemOdeSolution_of_pos_iff {f : H → ℝ} {μ : ℝ} (hμ : 0 < μ) {x₀ : H} {x v : ℝ → H} :
    IsItemOdeSolution f μ x₀ x v ↔
      ContinuousOn x (Set.Ici 0) ∧ ContinuousOn v (Set.Ici 0) ∧ x 0 = x₀ ∧ v 0 = x₀ ∧
        ∀ t > 0,
          HasDerivAt x ((2 * Real.sqrt μ * Real.coth (Real.sqrt μ * t)) • (v t - x t)) t ∧
            HasDerivAt v
              ((Real.tanh (Real.sqrt μ * t) / Real.sqrt μ) • (μ • (x t - v t) - ∇ f (x t))) t := by
  simp_rw [isItemOdeSolution_iff, itemDampingX_of_pos hμ, itemDampingV_of_pos hμ]

/-- At $\mu = 0$, `IsItemOdeSolution` reduces to the first-order OGM ODE system
$\dot{x}(t) = (2 / t)(v(t) - x(t))$, $\dot{v}(t) = -t\,\nabla f(x(t))$. -/
theorem isItemOdeSolution_zero_iff {f : H → ℝ} {x₀ : H} {x v : ℝ → H} :
    IsItemOdeSolution f 0 x₀ x v ↔
      ContinuousOn x (Set.Ici 0) ∧ ContinuousOn v (Set.Ici 0) ∧ x 0 = x₀ ∧ v 0 = x₀ ∧
        ∀ t > 0, HasDerivAt x ((2 / t) • (v t - x t)) t ∧ HasDerivAt v (-(t • ∇ f (x t))) t := by
  simp_rw [isItemOdeSolution_iff, itemDampingX_zero_left, itemDampingV_zero_left, zero_smul,
    zero_sub, smul_neg]

/-- Solution predicate for the second-order continuous-time ITEM ODE on $(0, \infty)$:
$\ddot{x}(t) + \frac{3}{2}\,\mathrm{itemDampingX}(\mu, t)\,\dot{x}(t) + 2\nabla f(x(t)) = 0$. -/
def IsSecondOrderItemOdeSolution (f : H → ℝ) (μ : ℝ) (x : ℝ → H) : Prop :=
  ∀ t > 0, DifferentiableAt ℝ x t ∧
    HasDerivAt (deriv x) (-((3 / 2 : ℝ) * itemDampingX μ t) • deriv x t - (2 : ℝ) • ∇ f (x t)) t

theorem isSecondOrderItemOdeSolution_def (f : H → ℝ) (μ : ℝ) (x : ℝ → H) :
    IsSecondOrderItemOdeSolution f μ x ↔
      ∀ t > 0, DifferentiableAt ℝ x t ∧
        HasDerivAt (deriv x)
          (-((3 / 2 : ℝ) * itemDampingX μ t) • deriv x t - (2 : ℝ) • ∇ f (x t)) t :=
  Iff.rfl

@[simp, grind =]
theorem isSecondOrderItemOdeSolution_iff {f : H → ℝ} {μ : ℝ} {x : ℝ → H} :
    IsSecondOrderItemOdeSolution f μ x ↔
      ∀ t > 0, DifferentiableAt ℝ x t ∧
        HasDerivAt (deriv x)
          (-((3 / 2 : ℝ) * itemDampingX μ t) • deriv x t - (2 : ℝ) • ∇ f (x t)) t :=
  Iff.rfl

/-- For $\mu > 0$, `IsSecondOrderItemOdeSolution` coincides with
$\ddot{x}(t) + 3\sqrt{\mu}\coth(\sqrt{\mu}\,t)\,\dot{x}(t) + 2\nabla f(x(t)) = 0$. -/
theorem isSecondOrderItemOdeSolution_of_pos_iff {f : H → ℝ} {μ : ℝ} (hμ : 0 < μ) {x : ℝ → H} :
    IsSecondOrderItemOdeSolution f μ x ↔
      ∀ t > 0, DifferentiableAt ℝ x t ∧
        HasDerivAt (deriv x)
          (-(3 * Real.sqrt μ * Real.coth (Real.sqrt μ * t)) • deriv x t -
            (2 : ℝ) • ∇ f (x t)) t := by
  simp_rw [isSecondOrderItemOdeSolution_iff, three_div_two_mul_itemDampingX_of_pos hμ]

/-- At $\mu = 0$, `IsSecondOrderItemOdeSolution` coincides with the OGM ODE
$\ddot{x}(t) + (3 / t)\,\dot{x}(t) + 2\nabla f(x(t)) = 0$. -/
theorem isSecondOrderItemOdeSolution_zero_iff {f : H → ℝ} {x : ℝ → H} :
    IsSecondOrderItemOdeSolution f 0 x ↔
      ∀ t > 0, DifferentiableAt ℝ x t ∧
        HasDerivAt (deriv x) (-(3 / t) • deriv x t - (2 : ℝ) • ∇ f (x t)) t := by
  simp_rw [isSecondOrderItemOdeSolution_iff, three_div_two_mul_itemDampingX_zero]

private lemma itemDampingX_second_order_scalar {μ t : ℝ} (hμ : 0 ≤ μ) (ht : t ≠ 0) :
    -2 / itemSinhSqDiv μ t - 2 * μ - itemDampingX μ t ^ 2 =
      -((3 / 2 : ℝ) * itemDampingX μ t) * itemDampingX μ t := by
  have hs_ne : itemSinhSqDiv μ t ≠ 0 := (itemSinhSqDiv_pos hμ ht).ne'
  have hpyth := one_add_mul_itemSinhSqDiv hμ t
  have hsq : itemSinhSqDiv μ t * itemDampingX μ t ^ 2 = 4 * Real.cosh (Real.sqrt μ * t) ^ 2 := by
    rcases eq_or_lt_of_le hμ with rfl | hμ_pos
    · simp only [itemSinhSqDiv_zero_left, itemDampingX_zero_left, Real.sqrt_zero, zero_mul,
        Real.cosh_zero, one_pow, mul_one]
      field_simp [ht]
      norm_num
    · rw [itemSinhSqDiv_of_pos hμ_pos, itemDampingX_of_pos hμ_pos, Real.coth_def]
      have hsq_mu : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
      have hsh : Real.sinh (Real.sqrt μ * t) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero hsq_mu ht)
      field_simp [hμ_pos.ne', hsh]
      rw [Real.sq_sqrt hμ_pos.le]
      ring
  apply mul_left_cancel₀ hs_ne
  have hdiv : itemSinhSqDiv μ t * (-2 / itemSinhSqDiv μ t) = -2 := by
    field_simp [hs_ne]
  linear_combination hdiv - 2 * hpyth + (1 / 2 : ℝ) * hsq

/-- Every solution $(x, v)$ of the first-order ITEM ODE system with $\mu \ge 0$ satisfies the
second-order ITEM ODE for $x$ on $(0, \infty)$. -/
theorem IsItemOdeSolution.isSecondOrderItemOdeSolution
    {f : H → ℝ} {μ : ℝ} {x₀ : H} {x v : ℝ → H}
    (hsol : IsItemOdeSolution f μ x₀ x v) (hμ : 0 ≤ μ) :
    IsSecondOrderItemOdeSolution f μ x := by
  intro t ht
  obtain ⟨_, _, _, _, hode⟩ := hsol
  obtain ⟨hx_t, hv_t⟩ := hode t ht
  refine ⟨hx_t.differentiableAt, ?_⟩
  have hev : (fun s : ℝ ↦ itemDampingX μ s • (v s - x s)) =ᶠ[𝓝 t] deriv x := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact (hode s hs).1.deriv.symm
  have hd_prod : HasDerivAt (fun s : ℝ ↦ itemDampingX μ s • (v s - x s))
      (itemDampingX μ t •
          (itemDampingV μ t • (μ • (x t - v t) - ∇ f (x t)) -
            itemDampingX μ t • (v t - x t)) +
        (-2 / itemSinhSqDiv μ t) • (v t - x t)) t :=
    (hasDerivAt_itemDampingX hμ ht.ne').smul (hv_t.sub hx_t)
  refine (hd_prod.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [hx_t.deriv]
  have hxv : x t - v t = -(v t - x t) := by abel
  simp only [hxv, smul_neg, smul_sub, smul_smul]
  have hdv : itemDampingX μ t * (itemDampingV μ t * μ) = 2 * μ := by
    rw [← mul_assoc, itemDampingX_mul_itemDampingV hμ ht.ne']
  rw [hdv, itemDampingX_mul_itemDampingV hμ ht.ne', ← sq,
    ← itemDampingX_second_order_scalar hμ ht.ne']
  module

end ItemOdeSystems

/-! ### Continuous-time Lyapunov function, monotonicity, and convergence rates -/

section ItemOdeLyapunovDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- Continuous-time Lyapunov energy $E(t)$ for the ITEM ODE relative to a reference point
$x^\star \in H$:
$$E(t) = \mathrm{itemSinhSqDiv}(\mu, t)\Bigl(f(x(t)) - f(x^\star) -
  \frac{\mu}{2}\|x(t) - x^\star\|^2\Bigr) + \cosh^2(\sqrt{\mu}\,t)\,\|v(t) - x^\star\|^2.$$ -/
def itemOdeLyapunov (f : H → ℝ) (μ : ℝ) (xStar : H) (x v : ℝ → H) (t : ℝ) : ℝ :=
  itemSinhSqDiv μ t * (f (x t) - f xStar - μ / 2 * ‖x t - xStar‖ ^ 2) +
    Real.cosh (Real.sqrt μ * t) ^ 2 * ‖v t - xStar‖ ^ 2

theorem itemOdeLyapunov_def (f : H → ℝ) (μ : ℝ) (xStar : H) (x v : ℝ → H) (t : ℝ) :
    itemOdeLyapunov f μ xStar x v t =
      itemSinhSqDiv μ t * (f (x t) - f xStar - μ / 2 * ‖x t - xStar‖ ^ 2) +
        Real.cosh (Real.sqrt μ * t) ^ 2 * ‖v t - xStar‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem itemOdeLyapunov_apply (f : H → ℝ) (μ : ℝ) (xStar : H) (x v : ℝ → H) (t : ℝ) :
    itemOdeLyapunov f μ xStar x v t =
      itemSinhSqDiv μ t * (f (x t) - f xStar - μ / 2 * ‖x t - xStar‖ ^ 2) +
        Real.cosh (Real.sqrt μ * t) ^ 2 * ‖v t - xStar‖ ^ 2 :=
  rfl

/-- For $\mu > 0$, `itemOdeLyapunov` takes the explicit hyperbolic form with prefactor
$\sinh^2(\sqrt{\mu}\,t) / \mu$. -/
theorem itemOdeLyapunov_of_pos (f : H → ℝ) {μ : ℝ} (hμ : 0 < μ) (xStar : H) (x v : ℝ → H)
    (t : ℝ) :
    itemOdeLyapunov f μ xStar x v t =
      Real.sinh (Real.sqrt μ * t) ^ 2 / μ * (f (x t) - f xStar - μ / 2 * ‖x t - xStar‖ ^ 2) +
        Real.cosh (Real.sqrt μ * t) ^ 2 * ‖v t - xStar‖ ^ 2 := by
  rw [itemOdeLyapunov_apply, itemSinhSqDiv_of_pos hμ]

/-- At $\mu = 0$, `itemOdeLyapunov` reduces to
$t^2 (f(x(t)) - f(x^\star)) + \|v(t) - x^\star\|^2$. -/
theorem itemOdeLyapunov_zero_left (f : H → ℝ) (xStar : H) (x v : ℝ → H) (t : ℝ) :
    itemOdeLyapunov f 0 xStar x v t = t ^ 2 * (f (x t) - f xStar) + ‖v t - xStar‖ ^ 2 := by
  simp [itemOdeLyapunov_apply]

/-- Initial value $E(0) = \|x_0 - x^\star\|^2$ when $v(0) = x_0$. -/
theorem itemOdeLyapunov_zero_time (f : H → ℝ) (μ : ℝ) {x₀ : H} (xStar : H) (x : ℝ → H)
    {v : ℝ → H} (hv₀ : v 0 = x₀) :
    itemOdeLyapunov f μ xStar x v 0 = ‖x₀ - xStar‖ ^ 2 := by
  simp [itemOdeLyapunov_apply, hv₀]

end ItemOdeLyapunovDefs

section StrongConvexMin

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Quadratic lower bound $0 \le f(z) - f(x^\star) - \frac{\mu}{2}\|z - x^\star\|^2$ around any
global minimizer $x^\star$ of a $\mu$-convex function $f$. -/
theorem sub_half_norm_sq_nonneg_of_isMinOn {f : H → ℝ} {μ : ℝ} {xStar : H}
    (hf_conv : StrongConvexOn Set.univ μ f) (hmin : IsMinOn f Set.univ xStar) (z : H) :
    0 ≤ f z - f xStar - μ / 2 * ‖z - xStar‖ ^ 2 := by
  have hbound : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      (1 - s) * (μ / 2 * ‖z - xStar‖ ^ 2) ≤ f z - f xStar := by
    intro s hs
    have hconv := hf_conv.2 (Set.mem_univ xStar) (Set.mem_univ z)
      (sub_nonneg.mpr hs.2.le) hs.1.le (sub_add_cancel 1 s)
    have hmin_pt : f xStar ≤ f ((1 - s) • xStar + s • z) := hmin (Set.mem_univ _)
    simp only [smul_eq_mul, norm_sub_rev xStar z] at hconv
    have hmul : s * ((1 - s) * (μ / 2 * ‖z - xStar‖ ^ 2)) ≤ s * (f z - f xStar) := by
      nlinarith
    exact le_of_mul_le_mul_left hmul hs.1
  have hlim : Tendsto (fun s : ℝ ↦ (1 - s) * (μ / 2 * ‖z - xStar‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - 0) * (μ / 2 * ‖z - xStar‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hle := le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hbound)
  linarith

end StrongConvexMin

section LyapunovAndConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Initial value $E(0) = \|x_0 - x^\star\|^2$ along any `IsItemOdeSolution`. -/
theorem IsItemOdeSolution.itemOdeLyapunov_zero {f : H → ℝ} {μ : ℝ} {x₀ : H} {x v : ℝ → H}
    (hsol : IsItemOdeSolution f μ x₀ x v) (xStar : H) :
    itemOdeLyapunov f μ xStar x v 0 = ‖x₀ - xStar‖ ^ 2 :=
  itemOdeLyapunov_zero_time f μ xStar x hsol.2.2.2.1

private lemma strongConvexOn_inner_gradient_ineq {f : H → ℝ} {μ : ℝ}
    (hf_diff : Differentiable ℝ f) (hf_conv : StrongConvexOn Set.univ μ f) (x y : H) :
    f x - f y - ⟪∇ f x, x - y⟫_ℝ + μ / 2 * ‖x - y‖ ^ 2 ≤ 0 := by
  have h := hf_conv.add_add_le_of_hasFDerivWithinAt (Set.mem_univ x) (Set.mem_univ y)
    (hf_diff x).hasFDerivAt.hasFDerivWithinAt
  rw [← inner_gradient_left (𝕜 := ℝ)] at h
  have hinner : ⟪∇ f x, y - x⟫_ℝ = -⟪∇ f x, x - y⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [hinner, norm_sub_rev] at h
  linarith

/-- Exact time derivative of `itemOdeLyapunov` along any `IsItemOdeSolution` for $\mu \ge 0$ and
$t > 0$. -/
theorem hasDerivAt_itemOdeLyapunov {f : H → ℝ} {μ : ℝ} {x₀ : H} (xStar : H) {x v : ℝ → H}
    (hf_diff : Differentiable ℝ f) (hμ : 0 ≤ μ) (hsol : IsItemOdeSolution f μ x₀ x v)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (itemOdeLyapunov f μ xStar x v)
      (2 * Real.cosh (Real.sqrt μ * t) ^ 2 * itemDampingV μ t *
        (f (x t) - f xStar - ⟪∇ f (x t), x t - xStar⟫_ℝ + μ / 2 * ‖x t - xStar‖ ^ 2)) t := by
  obtain ⟨hx_t, hv_t⟩ := hsol.2.2.2.2 t ht
  have hdfx :
      HasDerivAt (fun s : ℝ ↦ f (x s)) ⟪∇ f (x t), itemDampingX μ t • (v t - x t)⟫_ℝ t := by
    simpa only [Function.comp_def, inner_gradient_left] using
      (hf_diff (x t)).hasFDerivAt.comp_hasDerivAt t hx_t
  have hnx : HasDerivAt (fun s : ℝ ↦ ‖x s - xStar‖ ^ 2)
      (2 * ⟪x t - xStar, itemDampingX μ t • (v t - x t)⟫_ℝ) t :=
    (hx_t.sub_const xStar).norm_sq
  have hgap : HasDerivAt (fun s : ℝ ↦ f (x s) - f xStar - μ / 2 * ‖x s - xStar‖ ^ 2)
      (itemDampingX μ t *
        (⟪∇ f (x t), v t - x t⟫_ℝ - μ * ⟪x t - xStar, v t - x t⟫_ℝ)) t := by
    convert (hdfx.sub_const (f xStar)).sub (hnx.const_mul (μ / 2)) using 1
    rw [inner_smul_right, inner_smul_right]
    ring
  have hterm1 := (hasDerivAt_itemSinhSqDiv hμ t).mul hgap
  have hnv : HasDerivAt (fun s : ℝ ↦ ‖v s - xStar‖ ^ 2)
      (2 * itemDampingV μ t * ⟪v t - xStar, μ • (x t - v t) - ∇ f (x t)⟫_ℝ) t := by
    convert (hv_t.sub_const xStar).norm_sq using 1
    rw [inner_smul_right]
    ring
  have hterm2 := (hasDerivAt_cosh_sqrt_mul_sq hμ t).mul hnv
  have hfn : itemOdeLyapunov f μ xStar x v = fun s ↦
      itemSinhSqDiv μ s * (f (x s) - f xStar - μ / 2 * ‖x s - xStar‖ ^ 2) +
        Real.cosh (Real.sqrt μ * s) ^ 2 * ‖v s - xStar‖ ^ 2 :=
    funext (itemOdeLyapunov_apply f μ xStar x v)
  rw [hfn]
  convert hterm1.add hterm2 using 1
  set w : ℝ := 2 * Real.cosh (Real.sqrt μ * t) ^ 2 * itemDampingV μ t
  have hmul_wx : itemSinhSqDiv μ t * (itemDampingX μ t *
      (⟪∇ f (x t), v t - x t⟫_ℝ - μ * ⟪x t - xStar, v t - x t⟫_ℝ)) =
      w * (⟪∇ f (x t), v t - x t⟫_ℝ - μ * ⟪x t - xStar, v t - x t⟫_ℝ) := by
    rw [← mul_assoc, itemSinhSqDiv_mul_itemDampingX hμ ht.ne']
  have hinner_v : ⟪v t - xStar, μ • (x t - v t) - ∇ f (x t)⟫_ℝ =
      μ * ⟪v t - xStar, x t - v t⟫_ℝ - ⟪∇ f (x t), v t - xStar⟫_ℝ := by
    rw [inner_sub_right, inner_smul_right, real_inner_comm (∇ f (x t))]
  have hvec1 : ⟪∇ f (x t), v t - xStar⟫_ℝ =
      ⟪∇ f (x t), v t - x t⟫_ℝ + ⟪∇ f (x t), x t - xStar⟫_ℝ := by
    rw [← inner_add_right]
    congr 1
    abel
  have hvec2 : ⟪v t - xStar, x t - v t⟫_ℝ =
      ‖x t - xStar‖ ^ 2 + ⟪x t - xStar, v t - x t⟫_ℝ - ‖v t - xStar‖ ^ 2 := by
    have hsplit : x t - xStar = (x t - v t) + (v t - xStar) := by abel
    have hneg : v t - x t = -(x t - v t) := by abel
    rw [hneg, inner_neg_right, hsplit, norm_add_sq_real, inner_add_left,
      real_inner_self_eq_norm_sq, real_inner_comm (v t - xStar) (x t - v t)]
    ring
  have hw_def : Real.cosh (Real.sqrt μ * t) ^ 2 *
      (2 * itemDampingV μ t * (μ * ⟪v t - xStar, x t - v t⟫_ℝ - ⟪∇ f (x t), v t - xStar⟫_ℝ)) =
      w * (μ * ⟪v t - xStar, x t - v t⟫_ℝ - ⟪∇ f (x t), v t - xStar⟫_ℝ) := by
    dsimp [w]
    ring
  rw [hmul_wx, hinner_v, hw_def, hvec1, hvec2]
  ring

/-- Nonpositivity of the Lyapunov time derivative $\dot{E}(t) \le 0$ for $t > 0$ along any
solution of the first-order ITEM ODE for a differentiable $\mu$-convex objective with
$\mu \ge 0$. -/
theorem deriv_itemOdeLyapunov_nonpos {f : H → ℝ} {μ : ℝ} {x₀ : H} (xStar : H) {x v : ℝ → H}
    (hf_diff : Differentiable ℝ f) (hf_conv : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ)
    (hsol : IsItemOdeSolution f μ x₀ x v) {t : ℝ} (ht : 0 < t) :
    deriv (itemOdeLyapunov f μ xStar x v) t ≤ 0 := by
  rw [(hasDerivAt_itemOdeLyapunov xStar hf_diff hμ hsol ht).deriv]
  have hw : 0 ≤ 2 * Real.cosh (Real.sqrt μ * t) ^ 2 * itemDampingV μ t :=
    mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (itemDampingV_nonneg hμ ht.le)
  exact mul_nonpos_of_nonneg_of_nonpos hw
    (strongConvexOn_inner_gradient_ineq hf_diff hf_conv (x t) xStar)

/-- The ITEM ODE Lyapunov energy $E(t)$ is nonincreasing on $[0, \infty)$ for any differentiable
$\mu$-convex function $f$ with $\mu \ge 0$. -/
theorem antitoneOn_itemOdeLyapunov {f : H → ℝ} {μ : ℝ} {x₀ : H} (xStar : H) {x v : ℝ → H}
    (hf_diff : Differentiable ℝ f) (hf_conv : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ)
    (hsol : IsItemOdeSolution f μ x₀ x v) :
    AntitoneOn (itemOdeLyapunov f μ xStar x v) (Set.Ici 0) := by
  have hcont_sinh : Continuous (itemSinhSqDiv μ) := by
    by_cases h0 : μ = 0
    · subst h0
      rw [funext itemSinhSqDiv_zero_left]
      fun_prop
    · have hfn : itemSinhSqDiv μ = fun s ↦ Real.sinh (Real.sqrt μ * s) ^ 2 / μ := by
        ext s
        simp [itemSinhSqDiv_def, h0]
      rw [hfn]
      fun_prop
  have hcont : ContinuousOn (itemOdeLyapunov f μ xStar x v) (Set.Ici 0) := by
    rw [funext (itemOdeLyapunov_apply f μ xStar x v)]
    have hfx : ContinuousOn (fun s ↦ f (x s)) (Set.Ici 0) :=
      hf_diff.continuous.comp_continuousOn hsol.1
    have hnx : ContinuousOn (fun s ↦ ‖x s - xStar‖ ^ 2) (Set.Ici 0) :=
      ((hsol.1.sub continuousOn_const).norm).pow 2
    have hnv : ContinuousOn (fun s ↦ ‖v s - xStar‖ ^ 2) (Set.Ici 0) :=
      ((hsol.2.1.sub continuousOn_const).norm).pow 2
    have hch : ContinuousOn (fun s : ℝ ↦ Real.cosh (Real.sqrt μ * s) ^ 2) (Set.Ici 0) :=
      (by fun_prop : Continuous _).continuousOn
    exact (hcont_sinh.continuousOn.mul
      ((hfx.sub continuousOn_const).sub (continuousOn_const.mul hnx))).add (hch.mul hnv)
  have hdiff : DifferentiableOn ℝ (itemOdeLyapunov f μ xStar x v) (interior (Set.Ici 0)) := by
    intro t ht
    rw [interior_Ici] at ht
    exact (hasDerivAt_itemOdeLyapunov xStar hf_diff hμ hsol
      ht).differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont hdiff fun t ht ↦ ?_
  rw [interior_Ici] at ht
  exact deriv_itemOdeLyapunov_nonpos xStar hf_diff hf_conv hμ hsol ht

/-- Bregman-excess upper bound
$f(x(t)) - f(x^\star) - \frac{\mu}{2}\|x(t) - x^\star\|^2 \le
\|x_0 - x^\star\|^2 / \mathrm{itemSinhSqDiv}(\mu, t)$ for $\mu \ge 0$ and $t > 0$. -/
theorem sub_half_norm_sq_le_of_isItemOdeSolution {f : H → ℝ} {μ : ℝ} {x₀ : H} (xStar : H)
    {x v : ℝ → H} (hf_diff : Differentiable ℝ f) (hf_conv : StrongConvexOn Set.univ μ f)
    (hμ : 0 ≤ μ) (hsol : IsItemOdeSolution f μ x₀ x v) {t : ℝ} (ht : 0 < t) :
    f (x t) - f xStar - μ / 2 * ‖x t - xStar‖ ^ 2 ≤
      ‖x₀ - xStar‖ ^ 2 / itemSinhSqDiv μ t := by
  have hanti := antitoneOn_itemOdeLyapunov xStar hf_diff hf_conv hμ hsol
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht.le
  rw [hsol.itemOdeLyapunov_zero xStar, itemOdeLyapunov_apply] at hanti
  have hv_nonneg : 0 ≤ Real.cosh (Real.sqrt μ * t) ^ 2 * ‖v t - xStar‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [le_div_iff₀ (itemSinhSqDiv_pos hμ ht.ne'), mul_comm]
  linarith

/-- Positive-$\mu$ form of the Bregman-excess bound:
$f(x(t)) - f(x^\star) - \frac{\mu}{2}\|x(t) - x^\star\|^2 \le
\mu\,\|x_0 - x^\star\|^2 / \sinh^2(\sqrt{\mu}\,t)$ for $\mu > 0$ and $t > 0$. -/
theorem sub_half_norm_sq_le_of_isItemOdeSolution_of_pos {f : H → ℝ} {μ : ℝ} {x₀ : H} (xStar : H)
    {x v : ℝ → H} (hf_diff : Differentiable ℝ f) (hf_conv : StrongConvexOn Set.univ μ f)
    (hμ : 0 < μ) (hsol : IsItemOdeSolution f μ x₀ x v) {t : ℝ} (ht : 0 < t) :
    f (x t) - f xStar - μ / 2 * ‖x t - xStar‖ ^ 2 ≤
      μ * ‖x₀ - xStar‖ ^ 2 / Real.sinh (Real.sqrt μ * t) ^ 2 := by
  have h := sub_half_norm_sq_le_of_isItemOdeSolution xStar hf_diff hf_conv hμ.le hsol ht
  rwa [itemSinhSqDiv_of_pos hμ, div_div_eq_mul_div, mul_comm (‖x₀ - xStar‖ ^ 2) μ] at h

/-- Velocity convergence bound
$\|v(t) - x^\star\|^2 \le \|x_0 - x^\star\|^2 / \cosh^2(\sqrt{\mu}\,t)$
for $\mu \ge 0$, $t \ge 0$, and any global minimizer $x^\star$ of $f$. -/
theorem norm_v_sub_sq_le_of_isItemOdeSolution {f : H → ℝ} {μ : ℝ} {x₀ xStar : H} {x v : ℝ → H}
    (hf_diff : Differentiable ℝ f) (hf_conv : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ)
    (hmin : IsMinOn f Set.univ xStar) (hsol : IsItemOdeSolution f μ x₀ x v)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖v t - xStar‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 / Real.cosh (Real.sqrt μ * t) ^ 2 := by
  have hanti := antitoneOn_itemOdeLyapunov xStar hf_diff hf_conv hμ hsol
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  rw [hsol.itemOdeLyapunov_zero xStar, itemOdeLyapunov_apply] at hanti
  have hterm1 : 0 ≤ itemSinhSqDiv μ t * (f (x t) - f xStar - μ / 2 * ‖x t - xStar‖ ^ 2) :=
    mul_nonneg (itemSinhSqDiv_nonneg hμ t)
      (sub_half_norm_sq_nonneg_of_isMinOn hf_conv hmin (x t))
  have hch_pos : 0 < Real.cosh (Real.sqrt μ * t) ^ 2 := sq_pos_of_pos (Real.cosh_pos _)
  rw [le_div_iff₀ hch_pos, mul_comm]
  linarith

/-- State distance bound
$\|x(t) - x^\star\| \le
\frac{2(\cosh(\sqrt{\mu}\,t) - 1)}{\sinh^2(\sqrt{\mu}\,t)}\,\|x_0 - x^\star\|$
for $\mu > 0$, $t > 0$, and any global minimizer $x^\star$ of $f$. -/
theorem norm_x_sub_le_of_isItemOdeSolution {f : H → ℝ} {μ : ℝ} {x₀ xStar : H} {x v : ℝ → H}
    (hf_diff : Differentiable ℝ f) (hf_conv : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    (hmin : IsMinOn f Set.univ xStar) (hsol : IsItemOdeSolution f μ x₀ x v)
    {t : ℝ} (ht : 0 < t) :
    ‖x t - xStar‖ ≤
      2 * (Real.cosh (Real.sqrt μ * t) - 1) / Real.sinh (Real.sqrt μ * t) ^ 2 * ‖x₀ - xStar‖ := by
  let ω : ℝ := Real.sqrt μ
  have hω : 0 < ω := Real.sqrt_pos.mpr hμ
  let y : ℝ → H := fun s ↦ Real.sinh (ω * s) ^ 2 • (x s - xStar)
  let φ : ℝ → ℝ := fun s ↦ ⟪y s, y t⟫_ℝ - 2 * (Real.cosh (ω * s) - 1) * ‖x₀ - xStar‖ * ‖y t‖
  have hy_cont : ContinuousOn y (Set.Icc 0 t) := by
    have hsh : ContinuousOn (fun s : ℝ ↦ Real.sinh (ω * s) ^ 2) (Set.Icc 0 t) :=
      (by fun_prop : Continuous _).continuousOn
    exact hsh.smul ((hsol.1.mono Set.Icc_subset_Ici_self).sub continuousOn_const)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 t) := by
    have hlin : ContinuousOn (fun s : ℝ ↦ 2 * (Real.cosh (ω * s) - 1) * ‖x₀ - xStar‖ * ‖y t‖)
        (Set.Icc 0 t) := (by fun_prop : Continuous _).continuousOn
    exact (hy_cont.inner continuousOn_const).sub hlin
  have hφ_hd : ∀ s > 0, HasDerivAt φ
      (⟪(2 * ω * Real.sinh (ω * s) * Real.cosh (ω * s)) • (v s - xStar), y t⟫_ℝ -
        2 * ω * Real.sinh (ω * s) * ‖x₀ - xStar‖ * ‖y t‖) s := by
    intro s hs_pos
    have hsh_pos : 0 < Real.sinh (ω * s) := Real.sinh_pos_iff.mpr (mul_pos hω hs_pos)
    obtain ⟨hx_s, _⟩ := hsol.2.2.2.2 s hs_pos
    have hy_deriv : HasDerivAt y
        ((2 * ω * Real.sinh (ω * s) * Real.cosh (ω * s)) • (v s - xStar)) s := by
      convert (hasDerivAt_sinh_const_mul_sq ω s).smul (hx_s.sub_const xStar) using 1
      rw [itemDampingX_of_pos hμ, Real.coth_def, smul_smul]
      have hcoef : Real.sinh (ω * s) ^ 2 * (2 * ω * (Real.cosh (ω * s) / Real.sinh (ω * s))) =
          2 * ω * Real.sinh (ω * s) * Real.cosh (ω * s) := by
        field_simp [hsh_pos.ne']
      rw [hcoef, ← smul_add]
      congr 1
      abel
    have hinner_deriv : HasDerivAt (fun r : ℝ ↦ ⟪y r, y t⟫_ℝ)
        ⟪(2 * ω * Real.sinh (ω * s) * Real.cosh (ω * s)) • (v s - xStar), y t⟫_ℝ s := by
      simpa using hy_deriv.inner ℝ (hasDerivAt_const s (y t))
    have hch_deriv : HasDerivAt
        (fun r : ℝ ↦ 2 * (Real.cosh (ω * r) - 1) * ‖x₀ - xStar‖ * ‖y t‖)
        (2 * ω * Real.sinh (ω * s) * ‖x₀ - xStar‖ * ‖y t‖) s := by
      have hc : HasDerivAt (fun r : ℝ ↦ (Real.cosh (ω * r) - 1) * (2 * ‖x₀ - xStar‖ * ‖y t‖))
          ((ω * Real.sinh (ω * s)) * (2 * ‖x₀ - xStar‖ * ‖y t‖)) s :=
        ((hasDerivAt_cosh_const_mul ω s).sub_const 1).mul_const _
      refine (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv
        (by ring)
      ring
    exact hinner_deriv.sub hch_deriv
  have hφ_diff : DifferentiableOn ℝ φ (interior (Set.Icc 0 t)) := by
    intro s hs
    rw [interior_Icc] at hs
    exact (hφ_hd s hs.1).differentiableAt.differentiableWithinAt
  have hφ_deriv : ∀ s ∈ interior (Set.Icc 0 t), deriv φ s ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    have hs_pos : 0 < s := hs.1
    have hsh_pos : 0 < Real.sinh (ω * s) := Real.sinh_pos_iff.mpr (mul_pos hω hs_pos)
    rw [(hφ_hd s hs_pos).deriv]
    have hv_sq := norm_v_sub_sq_le_of_isItemOdeSolution hf_diff hf_conv hμ.le hmin hsol hs_pos.le
    have hch_pos : 0 < Real.cosh (ω * s) := Real.cosh_pos _
    rw [le_div_iff₀ (sq_pos_of_pos hch_pos)] at hv_sq
    have hv_norm : Real.cosh (ω * s) * ‖v s - xStar‖ ≤ ‖x₀ - xStar‖ := by
      rw [mul_comm, ← mul_pow] at hv_sq
      exact (abs_le_of_sq_le_sq' hv_sq (norm_nonneg _)).2
    have hydot_norm : ‖(2 * ω * Real.sinh (ω * s) * Real.cosh (ω * s)) • (v s - xStar)‖ ≤
        2 * ω * Real.sinh (ω * s) * ‖x₀ - xStar‖ := by
      have hc_pos : 0 < 2 * ω * Real.sinh (ω * s) := mul_pos (mul_pos two_pos hω) hsh_pos
      rw [norm_smul, Real.norm_of_nonneg (mul_pos hc_pos hch_pos).le, mul_assoc]
      exact mul_le_mul_of_nonneg_left hv_norm hc_pos.le
    have hcs : ⟪(2 * ω * Real.sinh (ω * s) * Real.cosh (ω * s)) • (v s - xStar), y t⟫_ℝ ≤
        2 * ω * Real.sinh (ω * s) * ‖x₀ - xStar‖ * ‖y t‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hydot_norm (norm_nonneg _))
    linarith
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hφ_cont hφ_diff hφ_deriv
    (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht.le
  have hφ0 : φ 0 = 0 := by
    simp [φ, y]
  rw [hφ0] at hanti
  dsimp only [φ] at hanti
  rw [real_inner_self_eq_norm_sq] at hanti
  have hyt_le : ‖y t‖ ≤ 2 * (Real.cosh (ω * t) - 1) * ‖x₀ - xStar‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (y t)) with h0 | hpos
    · rw [← h0]
      exact mul_nonneg (mul_nonneg zero_le_two (by linarith [Real.one_le_cosh (ω * t)]))
        (norm_nonneg _)
    · exact le_of_mul_le_mul_right (by nlinarith) hpos
  have hsh_t_pos : 0 < Real.sinh (ω * t) ^ 2 :=
    sq_pos_of_pos (Real.sinh_pos_iff.mpr (mul_pos hω ht))
  have hyt_norm : ‖y t‖ = Real.sinh (ω * t) ^ 2 * ‖x t - xStar‖ := by
    dsimp [y]
    rw [norm_smul, Real.norm_of_nonneg hsh_t_pos.le]
  rw [hyt_norm] at hyt_le
  dsimp [ω] at hyt_le hsh_t_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ hsh_t_pos, mul_comm]
  linarith

/-- Unified objective suboptimality bound for $\mu \ge 0$ and $t > 0$ along the ITEM ODE:
$$f(x(t)) - f(x^\star) \le
  \frac{1 + 2\tanh^2(\frac{\sqrt{\mu}}{2}\,t)}{\mathrm{itemSinhSqDiv}(\mu, t)}\,
  \|x_0 - x^\star\|^2.$$ -/
theorem sub_le_tanh_div_itemSinhSqDiv_of_isItemOdeSolution
    {f : H → ℝ} {μ : ℝ} {x₀ xStar : H} {x v : ℝ → H}
    (hf_diff : Differentiable ℝ f) (hf_conv : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ)
    (hmin : IsMinOn f Set.univ xStar) (hsol : IsItemOdeSolution f μ x₀ x v)
    {t : ℝ} (ht : 0 < t) :
    f (x t) - f xStar ≤
      (1 + 2 * Real.tanh (Real.sqrt μ / 2 * t) ^ 2) / itemSinhSqDiv μ t * ‖x₀ - xStar‖ ^ 2 := by
  have hbreg := sub_half_norm_sq_le_of_isItemOdeSolution xStar hf_diff hf_conv hμ hsol ht
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · simp only [zero_div, zero_mul, sub_zero, itemSinhSqDiv_zero_left, Real.sqrt_zero,
      Real.tanh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hbreg ⊢
    exact hbreg.trans_eq (by ring)
  · have hx_norm := norm_x_sub_le_of_isItemOdeSolution hf_diff hf_conv hμ_pos hmin hsol ht
    have hx_sq : ‖x t - xStar‖ ^ 2 ≤
        (2 * (Real.cosh (Real.sqrt μ * t) - 1) / Real.sinh (Real.sqrt μ * t) ^ 2) ^ 2 *
          ‖x₀ - xStar‖ ^ 2 := by
      calc
        ‖x t - xStar‖ ^ 2 ≤
            (2 * (Real.cosh (Real.sqrt μ * t) - 1) / Real.sinh (Real.sqrt μ * t) ^ 2 *
              ‖x₀ - xStar‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hx_norm 2
        _ = _ := by rw [mul_pow]
    set u : ℝ := Real.sqrt μ / 2 * t
    have hu_pos : 0 < u := mul_pos (half_pos (Real.sqrt_pos.mpr hμ_pos)) ht
    have h2u : Real.sqrt μ * t = 2 * u := by
      dsimp [u]
      ring
    have hch_sub : Real.cosh (2 * u) - 1 = 2 * Real.sinh u ^ 2 := by
      rw [Real.cosh_two_mul]
      linarith [Real.cosh_sq_sub_sinh_sq u]
    have hsh_u : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu_pos).ne'
    have hch_u : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
    have hsh_2u : Real.sinh (2 * u) ≠ 0 :=
      (Real.sinh_pos_iff.mpr (mul_pos two_pos hu_pos)).ne'
    have hratio : μ / 2 * (2 * (Real.cosh (2 * u) - 1) / Real.sinh (2 * u) ^ 2) ^ 2 =
        2 * Real.tanh u ^ 2 / (Real.sinh (2 * u) ^ 2 / μ) := by
      rw [hch_sub, sq (2 * (2 * Real.sinh u ^ 2) / Real.sinh (2 * u) ^ 2)]
      nth_rw 2 [Real.sinh_two_mul]
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hμ_pos.ne', hsh_u, hch_u, hsh_2u]
    have hquad_le : μ / 2 * ‖x t - xStar‖ ^ 2 ≤
        2 * Real.tanh u ^ 2 / itemSinhSqDiv μ t * ‖x₀ - xStar‖ ^ 2 := by
      calc
        μ / 2 * ‖x t - xStar‖ ^ 2 ≤
            μ / 2 * ((2 * (Real.cosh (Real.sqrt μ * t) - 1) /
              Real.sinh (Real.sqrt μ * t) ^ 2) ^ 2 * ‖x₀ - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hx_sq (half_pos hμ_pos).le
        _ = μ / 2 * (2 * (Real.cosh (2 * u) - 1) / Real.sinh (2 * u) ^ 2) ^ 2 *
              ‖x₀ - xStar‖ ^ 2 := by
          rw [h2u, mul_assoc]
        _ = 2 * Real.tanh u ^ 2 / itemSinhSqDiv μ t * ‖x₀ - xStar‖ ^ 2 := by
          rw [hratio, itemSinhSqDiv_of_pos hμ_pos, h2u]
    have hsplit : (1 + 2 * Real.tanh u ^ 2) / itemSinhSqDiv μ t * ‖x₀ - xStar‖ ^ 2 =
        ‖x₀ - xStar‖ ^ 2 / itemSinhSqDiv μ t +
          2 * Real.tanh u ^ 2 / itemSinhSqDiv μ t * ‖x₀ - xStar‖ ^ 2 := by
      ring
    linarith

/-- Positive-$\mu$ objective suboptimality bound along the ITEM ODE:
$$f(x(t)) - f(x^\star) \le
  \left(1 + 2\tanh^2\left(\frac{\sqrt{\mu}}{2}\,t\right)\right)
  \frac{\mu}{\sinh^2(\sqrt{\mu}\,t)}\,\|x_0 - x^\star\|^2.$$ -/
theorem sub_le_tanh_mul_div_sinh_sq_of_isItemOdeSolution
    {f : H → ℝ} {μ : ℝ} {x₀ xStar : H} {x v : ℝ → H}
    (hf_diff : Differentiable ℝ f) (hf_conv : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    (hmin : IsMinOn f Set.univ xStar) (hsol : IsItemOdeSolution f μ x₀ x v)
    {t : ℝ} (ht : 0 < t) :
    f (x t) - f xStar ≤
      (1 + 2 * Real.tanh (Real.sqrt μ / 2 * t) ^ 2) *
        (μ / Real.sinh (Real.sqrt μ * t) ^ 2) * ‖x₀ - xStar‖ ^ 2 := by
  have h := sub_le_tanh_div_itemSinhSqDiv_of_isItemOdeSolution hf_diff hf_conv hμ.le hmin hsol ht
  rwa [itemSinhSqDiv_of_pos hμ, div_div_eq_mul_div, mul_div_assoc] at h

private lemma inv_sinh_sq_eq_four_mul_exp_div {u : ℝ} (hu : u ≠ 0) :
    1 / Real.sinh u ^ 2 = 4 * Real.exp (-2 * u) / (1 - Real.exp (-2 * u)) ^ 2 := by
  have hsh : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu
  have hexp1 : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp2 : Real.exp (-u) * Real.exp (-u) = Real.exp (-2 * u) := by
    rw [← Real.exp_add]
    ring_nf
  have hdiff : 1 - Real.exp (-2 * u) = 2 * Real.exp (-u) * Real.sinh u := by
    rw [Real.sinh_eq]
    linarith
  have hden : (1 - Real.exp (-2 * u)) ^ 2 = 4 * Real.exp (-2 * u) * Real.sinh u ^ 2 := by
    rw [hdiff]
    linear_combination 4 * Real.sinh u ^ 2 * hexp2
  have hden_ne : (1 - Real.exp (-2 * u)) ^ 2 ≠ 0 := by
    rw [hden]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Real.exp_ne_zero _)) (pow_ne_zero 2 hsh)
  rw [div_eq_div_iff (pow_ne_zero 2 hsh) hden_ne, one_mul, hden]

/-- Combined exponential and nonasymptotic $O(1 / t^2)$ convergence rate of the ITEM ODE for
$\mu > 0$ and $t > 0$:
$$f(x(t)) - f(x^\star) \le
  \min\left(\frac{12\mu}{(1 - e^{-2\sqrt{\mu}t})^2}\,e^{-2\sqrt{\mu}t},\; \frac{3}{t^2}\right)
  \|x_0 - x^\star\|^2.$$ -/
theorem sub_le_min_exp_inv_sq_of_isItemOdeSolution
    {f : H → ℝ} {μ : ℝ} {x₀ xStar : H} {x v : ℝ → H}
    (hf_diff : Differentiable ℝ f) (hf_conv : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    (hmin : IsMinOn f Set.univ xStar) (hsol : IsItemOdeSolution f μ x₀ x v)
    {t : ℝ} (ht : 0 < t) :
    f (x t) - f xStar ≤
      min (12 * μ / (1 - Real.exp (-2 * Real.sqrt μ * t)) ^ 2 *
        Real.exp (-2 * Real.sqrt μ * t)) (3 / t ^ 2) * ‖x₀ - xStar‖ ^ 2 := by
  have hmain := sub_le_tanh_div_itemSinhSqDiv_of_isItemOdeSolution
    hf_diff hf_conv hμ.le hmin hsol ht
  have htanh_sq : Real.tanh (Real.sqrt μ / 2 * t) ^ 2 ≤ 1 := by
    have habs := (Real.abs_tanh_lt_one (Real.sqrt μ / 2 * t)).le
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hs_pos : 0 < itemSinhSqDiv μ t := itemSinhSqDiv_pos hμ.le ht.ne'
  have hcoef_le : (1 + 2 * Real.tanh (Real.sqrt μ / 2 * t) ^ 2) / itemSinhSqDiv μ t ≤
      3 / itemSinhSqDiv μ t := by
    gcongr
    linarith
  have hexp_eq : 3 / itemSinhSqDiv μ t =
      12 * μ / (1 - Real.exp (-2 * Real.sqrt μ * t)) ^ 2 * Real.exp (-2 * Real.sqrt μ * t) := by
    have hu_ne : Real.sqrt μ * t ≠ 0 := mul_ne_zero (Real.sqrt_pos.mpr hμ).ne' ht.ne'
    have hinv := inv_sinh_sq_eq_four_mul_exp_div hu_ne
    rw [itemSinhSqDiv_of_pos hμ, div_div_eq_mul_div,
      show 3 * μ / Real.sinh (Real.sqrt μ * t) ^ 2 =
        3 * μ * (1 / Real.sinh (Real.sqrt μ * t) ^ 2) by ring, hinv,
      ← mul_assoc (-2) (Real.sqrt μ) t]
    ring
  have hsublin : 3 / itemSinhSqDiv μ t ≤ 3 / t ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ht) (le_itemSinhSqDiv hμ.le t)
  have hmin_coef : (1 + 2 * Real.tanh (Real.sqrt μ / 2 * t) ^ 2) / itemSinhSqDiv μ t ≤
      min (12 * μ / (1 - Real.exp (-2 * Real.sqrt μ * t)) ^ 2 *
        Real.exp (-2 * Real.sqrt μ * t)) (3 / t ^ 2) :=
    hcoef_le.trans (le_min (le_of_eq hexp_eq) hsublin)
  exact hmain.trans (mul_le_mul_of_nonneg_right hmin_coef (sq_nonneg _))

/-- Convex ($\mu = 0$) sublinear convergence rate
$f(x(t)) - f(x^\star) \le (1 / t^2)\,\|x_0 - x^\star\|^2$ of the ITEM/OGM ODE for $t > 0$. -/
theorem sub_le_one_div_sq_of_isItemOdeSolution_zero
    {f : H → ℝ} {x₀ : H} (xStar : H) {x v : ℝ → H}
    (hf_diff : Differentiable ℝ f) (hf_conv : StrongConvexOn Set.univ 0 f)
    (hsol : IsItemOdeSolution f 0 x₀ x v) {t : ℝ} (ht : 0 < t) :
    f (x t) - f xStar ≤ 1 / t ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
  have h := sub_half_norm_sq_le_of_isItemOdeSolution xStar hf_diff hf_conv le_rfl hsol ht
  simp only [zero_div, zero_mul, sub_zero, itemSinhSqDiv_zero_left] at h
  exact h.trans_eq (by ring)

/-- Piecewise convergence rate of the ITEM ODE across $\mu \ge 0$ and $t > 0$, combining the
$\mu > 0$ exponential/sublinear minimum rate and the $\mu = 0$ rate
$(1 / t^2)\|x_0 - x^\star\|^2$. -/
theorem sub_le_piecewise_rate_of_isItemOdeSolution
    {f : H → ℝ} {μ : ℝ} {x₀ xStar : H} {x v : ℝ → H}
    (hf_diff : Differentiable ℝ f) (hf_conv : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ)
    (hmin : IsMinOn f Set.univ xStar) (hsol : IsItemOdeSolution f μ x₀ x v)
    {t : ℝ} (ht : 0 < t) :
    f (x t) - f xStar ≤
      (if 0 < μ then
        min (12 * μ / (1 - Real.exp (-2 * Real.sqrt μ * t)) ^ 2 *
          Real.exp (-2 * Real.sqrt μ * t)) (3 / t ^ 2) * ‖x₀ - xStar‖ ^ 2
      else
        1 / t ^ 2 * ‖x₀ - xStar‖ ^ 2) := by
  split_ifs with hμ_pos
  · exact sub_le_min_exp_inv_sq_of_isItemOdeSolution hf_diff hf_conv hμ_pos hmin hsol ht
  · have hμ0 : μ = 0 := le_antisymm (not_lt.mp hμ_pos) hμ
    subst hμ0
    exact sub_le_one_div_sq_of_isItemOdeSolution_zero xStar hf_diff hf_conv hsol ht

end LyapunovAndConvergence

/-! ### Closed-form quadratic trajectories and Hilbert-space witnesses -/

section QuadraticTrajectories

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Exact state trajectory $x(t) = x^\star + \frac{2}{\cosh(\sqrt{\mu}\,t) + 1}(x_0 - x^\star)$
of the continuous-time ITEM ODE on the isotropic quadratic objective
$f(x) = \frac{\mu}{2}\|x - x^\star\|^2$. -/
def quadraticItemX (μ : ℝ) (x₀ xStar : H) (t : ℝ) : H :=
  xStar + (2 / (Real.cosh (Real.sqrt μ * t) + 1)) • (x₀ - xStar)

theorem quadraticItemX_def (μ : ℝ) (x₀ xStar : H) (t : ℝ) :
    quadraticItemX μ x₀ xStar t =
      xStar + (2 / (Real.cosh (Real.sqrt μ * t) + 1)) • (x₀ - xStar) :=
  rfl

@[simp, grind =]
theorem quadraticItemX_apply (μ : ℝ) (x₀ xStar : H) (t : ℝ) :
    quadraticItemX μ x₀ xStar t =
      xStar + (2 / (Real.cosh (Real.sqrt μ * t) + 1)) • (x₀ - xStar) :=
  rfl

/-- Initial state value `quadraticItemX μ x₀ xStar 0 = x₀`. -/
theorem quadraticItemX_zero_time (μ : ℝ) (x₀ xStar : H) :
    quadraticItemX μ x₀ xStar 0 = x₀ := by
  rw [quadraticItemX_apply, mul_zero, Real.cosh_zero, show (1 : ℝ) + 1 = 2 by norm_num,
    div_self two_ne_zero, one_smul, add_sub_cancel]

/-- Exact velocity trajectory $v(t) = x^\star + \cosh(\sqrt{\mu}\,t)^{-1}(x_0 - x^\star)$ of the
continuous-time ITEM ODE on the isotropic quadratic objective
$f(x) = \frac{\mu}{2}\|x - x^\star\|^2$. -/
def quadraticItemV (μ : ℝ) (x₀ xStar : H) (t : ℝ) : H :=
  xStar + (Real.cosh (Real.sqrt μ * t))⁻¹ • (x₀ - xStar)

theorem quadraticItemV_def (μ : ℝ) (x₀ xStar : H) (t : ℝ) :
    quadraticItemV μ x₀ xStar t = xStar + (Real.cosh (Real.sqrt μ * t))⁻¹ • (x₀ - xStar) :=
  rfl

@[simp, grind =]
theorem quadraticItemV_apply (μ : ℝ) (x₀ xStar : H) (t : ℝ) :
    quadraticItemV μ x₀ xStar t = xStar + (Real.cosh (Real.sqrt μ * t))⁻¹ • (x₀ - xStar) :=
  rfl

/-- Initial velocity value `quadraticItemV μ x₀ xStar 0 = x₀`. -/
theorem quadraticItemV_zero_time (μ : ℝ) (x₀ xStar : H) :
    quadraticItemV μ x₀ xStar 0 = x₀ := by
  simp [quadraticItemV_apply]

end QuadraticTrajectories

section QuadraticMin

variable {H : Type*} [NormedAddCommGroup H]

/-- For $\mu \ge 0$, $x^\star$ is a global minimizer on `Set.univ` of
$x \mapsto \frac{\mu}{2}\|x - x^\star\|^2$. -/
theorem isMinOn_half_mul_norm_sub_sq {μ : ℝ} (hμ : 0 ≤ μ) (xStar : H) :
    IsMinOn (fun x : H ↦ (μ / 2) * ‖x - xStar‖ ^ 2) Set.univ xStar := by
  intro x _
  change (μ / 2) * ‖xStar - xStar‖ ^ 2 ≤ (μ / 2) * ‖x - xStar‖ ^ 2
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
  exact mul_nonneg (div_nonneg hμ zero_le_two) (sq_nonneg _)

end QuadraticMin

section QuadraticStrongConvex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact $\mu$-strong convexity of $x \mapsto \frac{\mu}{2}\|x - x^\star\|^2$ on `Set.univ`. -/
theorem strongConvexOn_half_mul_norm_sub_sq (μ : ℝ) (xStar : H) :
    StrongConvexOn Set.univ μ (fun x : H ↦ (μ / 2) * ‖x - xStar‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  have hlin : ∀ z : H, (μ / 2) * ‖z - xStar‖ ^ 2 - μ / 2 * ‖z‖ ^ 2 =
      -μ * ⟪z, xStar⟫_ℝ + (μ / 2) * ‖xStar‖ ^ 2 := fun z ↦ by
    rw [norm_sub_sq_real]
    ring
  simp only [smul_eq_mul, hlin, inner_add_left, real_inner_smul_left]
  exact le_of_eq (by linear_combination -(μ / 2) * ‖xStar‖ ^ 2 * hab)

/-- Along the closed-form quadratic trajectory `(quadraticItemX, quadraticItemV)`, the Lyapunov
energy `itemOdeLyapunov` is identically constant and equal to $\|x_0 - x^\star\|^2$ for all $t$. -/
theorem itemOdeLyapunov_quadraticItem (μ : ℝ) (x₀ xStar : H) (t : ℝ) :
    itemOdeLyapunov (fun x : H ↦ (μ / 2) * ‖x - xStar‖ ^ 2) μ xStar
      (quadraticItemX μ x₀ xStar) (quadraticItemV μ x₀ xStar) t = ‖x₀ - xStar‖ ^ 2 := by
  rw [itemOdeLyapunov_apply]
  have hf_zero : (μ / 2) * ‖xStar - xStar‖ ^ 2 = 0 := by simp
  rw [hf_zero, sub_zero, sub_self, mul_zero, zero_add, quadraticItemV_apply, add_sub_cancel_left,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    mul_inv_cancel_left₀ (sq_pos_of_pos (Real.cosh_pos _)).ne']

/-- Differentiability of the isotropic quadratic potential
$x \mapsto \frac{\mu}{2}\|x - x^\star\|^2$ on any real inner product space. -/
theorem differentiable_half_mul_norm_sub_sq (μ : ℝ) (xStar : H) :
    Differentiable ℝ (fun x : H ↦ (μ / 2) * ‖x - xStar‖ ^ 2) := fun x ↦
  (((hasFDerivAt_id x).sub_const xStar).norm_sq.const_mul (μ / 2)).differentiableAt

end QuadraticStrongConvex

section QuadraticHilbertWitness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Gradient formula $\nabla \bigl(y \mapsto \frac{\mu}{2}\|y - x^\star\|^2\bigr)(x) =
\mu (x - x^\star)$ on a real Hilbert space. -/
theorem gradient_half_mul_norm_sub_sq (μ : ℝ) (xStar x : H) :
    ∇ (fun y : H ↦ (μ / 2) * ‖y - xStar‖ ^ 2) x = μ • (x - xStar) := by
  change ∇ ((μ / 2) • fun y : H ↦ ‖y - xStar‖ ^ 2) x = μ • (x - xStar)
  rw [TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial,
    TauCeti.gradient_norm_sq_sub, smul_smul]
  congr 1
  ring

/-- Closed-form trajectories `quadraticItemX` and `quadraticItemV` solve the continuous-time
first-order ITEM ODE for $f(x) = \frac{\mu}{2}\|x - x^\star\|^2$ whenever $\mu \ge 0$. -/
theorem isItemOdeSolution_quadraticItem {μ : ℝ} (hμ : 0 ≤ μ) (x₀ xStar : H) :
    IsItemOdeSolution (fun x : H ↦ (μ / 2) * ‖x - xStar‖ ^ 2) μ x₀
      (quadraticItemX μ x₀ xStar) (quadraticItemV μ x₀ xStar) := by
  have hden_ne : ∀ s : ℝ, Real.cosh (Real.sqrt μ * s) + 1 ≠ 0 := fun s ↦ by
    linarith [Real.one_le_cosh (Real.sqrt μ * s)]
  have hch_ne : ∀ s : ℝ, Real.cosh (Real.sqrt μ * s) ≠ 0 := fun s ↦ (Real.cosh_pos _).ne'
  have hx_cont : Continuous (quadraticItemX μ x₀ xStar) := by
    rw [funext (quadraticItemX_apply μ x₀ xStar)]
    exact continuous_const.add
      ((continuous_const.div (by fun_prop) hden_ne).smul continuous_const)
  have hv_cont : Continuous (quadraticItemV μ x₀ xStar) := by
    rw [funext (quadraticItemV_apply μ x₀ xStar)]
    exact continuous_const.add (((by fun_prop : Continuous _).inv₀ hch_ne).smul continuous_const)
  refine ⟨hx_cont.continuousOn, hv_cont.continuousOn, quadraticItemX_zero_time μ x₀ xStar,
    quadraticItemV_zero_time μ x₀ xStar, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · have hx_const : quadraticItemX 0 x₀ xStar = fun _ ↦ x₀ := by
      ext s
      rw [quadraticItemX_apply, Real.sqrt_zero, zero_mul, Real.cosh_zero,
        show (1 : ℝ) + 1 = 2 by norm_num, div_self two_ne_zero, one_smul, add_sub_cancel]
    have hv_const : quadraticItemV 0 x₀ xStar = fun _ ↦ x₀ := by
      ext s
      simp [quadraticItemV_apply]
    rw [hx_const, hv_const, gradient_half_mul_norm_sub_sq]
    simp only [sub_self, smul_zero, zero_smul]
    exact ⟨hasDerivAt_const t x₀, hasDerivAt_const t x₀⟩
  · have hω_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ_pos
    have hω_sq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ_pos.le
    have hsh_ne : Real.sinh (Real.sqrt μ * t) ≠ 0 :=
      Real.sinh_ne_zero.mpr (mul_ne_zero hω_pos.ne' ht.ne')
    have hα_deriv : HasDerivAt (fun s : ℝ ↦ 2 / (Real.cosh (Real.sqrt μ * s) + 1))
        (-2 * Real.sqrt μ * Real.sinh (Real.sqrt μ * t) /
          (Real.cosh (Real.sqrt μ * t) + 1) ^ 2) t := by
      have hden_d : HasDerivAt (fun s : ℝ ↦ Real.cosh (Real.sqrt μ * s) + 1)
          (Real.sqrt μ * Real.sinh (Real.sqrt μ * t)) t :=
        (hasDerivAt_cosh_const_mul (Real.sqrt μ) t).add_const 1
      have hd : HasDerivAt (fun s : ℝ ↦ 2 * (Real.cosh (Real.sqrt μ * s) + 1)⁻¹)
          (2 * (-(Real.sqrt μ * Real.sinh (Real.sqrt μ * t)) /
            (Real.cosh (Real.sqrt μ * t) + 1) ^ 2)) t :=
        (hden_d.inv (hden_ne t)).const_mul 2
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv
        (by ring)
      ring
    have hx_deriv : HasDerivAt (quadraticItemX μ x₀ xStar)
        (itemDampingX μ t • (quadraticItemV μ x₀ xStar t - quadraticItemX μ x₀ xStar t)) t := by
      rw [funext (quadraticItemX_apply μ x₀ xStar)]
      convert (hα_deriv.smul_const (x₀ - xStar)).const_add xStar using 1
      rw [quadraticItemV_apply, add_sub_add_left_eq_sub, ← sub_smul, smul_smul,
        itemDampingX_of_pos hμ_pos, Real.coth_def]
      congr 1
      set u : ℝ := Real.sqrt μ * t
      have hsh_u : Real.sinh u ≠ 0 := hsh_ne
      have hch_u : Real.cosh u ≠ 0 := hch_ne t
      have hden_u : Real.cosh u + 1 ≠ 0 := hden_ne t
      field_simp [hsh_u, hch_u, hden_u]
      linear_combination -Real.cosh_sq_sub_sinh_sq u
    have hβ_deriv : HasDerivAt (fun s : ℝ ↦ (Real.cosh (Real.sqrt μ * s))⁻¹)
        (-Real.sqrt μ * Real.tanh (Real.sqrt μ * t) * (Real.cosh (Real.sqrt μ * t))⁻¹) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ Real.sqrt μ * s) (Real.sqrt μ) t := by
        simpa using (hasDerivAt_id t).const_mul (Real.sqrt μ)
      have h := (Real.hasDerivAt_inv_cosh (Real.sqrt μ * t)).comp t hlin
      dsimp only [Function.comp_def] at h
      convert h using 1
      ring
    have hv_deriv : HasDerivAt (quadraticItemV μ x₀ xStar)
        (itemDampingV μ t •
          (μ • (quadraticItemX μ x₀ xStar t - quadraticItemV μ x₀ xStar t) -
            ∇ (fun x : H ↦ (μ / 2) * ‖x - xStar‖ ^ 2) (quadraticItemX μ x₀ xStar t))) t := by
      rw [funext (quadraticItemV_apply μ x₀ xStar)]
      convert (hβ_deriv.smul_const (x₀ - xStar)).const_add xStar using 1
      rw [gradient_half_mul_norm_sub_sq, quadraticItemX_apply, itemDampingV_of_pos hμ_pos]
      have hvec : μ • (xStar + (2 / (Real.cosh (Real.sqrt μ * t) + 1)) • (x₀ - xStar) -
            (xStar + (Real.cosh (Real.sqrt μ * t))⁻¹ • (x₀ - xStar))) -
          μ • (xStar + (2 / (Real.cosh (Real.sqrt μ * t) + 1)) • (x₀ - xStar) - xStar) =
          (-(μ * (Real.cosh (Real.sqrt μ * t))⁻¹)) • (x₀ - xStar) := by
        module
      rw [hvec, smul_smul]
      congr 1
      set u : ℝ := Real.sqrt μ * t
      field_simp [hω_pos.ne']
      rw [hω_sq]
    exact ⟨hx_deriv, hv_deriv⟩

/-- Joint consistency certificate for the hypotheses of the continuous-time ITEM ODE convergence
theorems on any real Hilbert space for $\mu \ge 0$. -/
theorem quadraticItem_joint_witness {μ : ℝ} (hμ : 0 ≤ μ) (x₀ xStar : H) :
    let f : H → ℝ := fun x ↦ (μ / 2) * ‖x - xStar‖ ^ 2
    Differentiable ℝ f ∧ StrongConvexOn Set.univ μ f ∧ IsMinOn f Set.univ xStar ∧
      IsItemOdeSolution f μ x₀ (quadraticItemX μ x₀ xStar) (quadraticItemV μ x₀ xStar) :=
  ⟨differentiable_half_mul_norm_sub_sq μ xStar,
    strongConvexOn_half_mul_norm_sub_sq μ xStar,
    isMinOn_half_mul_norm_sub_sq hμ xStar,
    isItemOdeSolution_quadraticItem hμ x₀ xStar⟩

/-- Non-degenerate Hilbert-space witness: on every `[Nontrivial H]`, there exist a differentiable
strongly convex objective $f : H \to \mathbb{R}$ with $\mu > 0$, distinct points $x_0 \ne x^\star$
with $x^\star$ minimizing $f$, and a genuine non-constant solution $(x, v)$ of the first-order
ITEM ODE satisfying $x(t) \notin \{x^\star, x_0\}$ for all $t > 0$. -/
theorem exists_nontrivial_itemOde_witness [Nontrivial H] :
    ∃ (f : H → ℝ) (μ : ℝ) (x₀ xStar : H) (x v : ℝ → H),
      0 < μ ∧ x₀ ≠ xStar ∧ Differentiable ℝ f ∧ StrongConvexOn Set.univ μ f ∧
        IsMinOn f Set.univ xStar ∧ IsItemOdeSolution f μ x₀ x v ∧
        ∀ t > 0, x t ≠ xStar ∧ x t ≠ x₀ := by
  obtain ⟨x₀, xStar, hne⟩ := exists_pair_ne H
  refine ⟨fun x ↦ ((1 : ℝ) / 2) * ‖x - xStar‖ ^ 2, 1, x₀, xStar,
    quadraticItemX 1 x₀ xStar, quadraticItemV 1 x₀ xStar, zero_lt_one, hne,
    differentiable_half_mul_norm_sub_sq 1 xStar,
    strongConvexOn_half_mul_norm_sub_sq 1 xStar,
    isMinOn_half_mul_norm_sub_sq zero_le_one xStar,
    isItemOdeSolution_quadraticItem zero_le_one x₀ xStar, fun t ht ↦ ?_⟩
  have hd_ne : x₀ - xStar ≠ 0 := sub_ne_zero.mpr hne
  have hch_gt : 1 < Real.cosh t := by
    have h0 : Real.cosh 0 < Real.cosh t := by
      have hsub : 0 < Real.sinh (t / 2) ^ 2 :=
        sq_pos_of_pos (Real.sinh_pos_iff.mpr (half_pos ht))
      have h2 : Real.cosh t - 1 = 2 * Real.sinh (t / 2) ^ 2 := by
        have h := Real.cosh_two_mul (t / 2)
        rw [show 2 * (t / 2) = t by ring] at h
        linarith [Real.cosh_sq_sub_sinh_sq (t / 2)]
      rw [Real.cosh_zero]
      linarith
    simpa using h0
  rw [quadraticItemX_apply, Real.sqrt_one, one_mul]
  constructor
  · intro hx_eq
    have hsmul : (2 / (Real.cosh t + 1)) • (x₀ - xStar) = 0 := by
      have := congrArg (fun z ↦ z - xStar) hx_eq
      simpa using this
    rcases smul_eq_zero.mp hsmul with hcoef | hd0
    · have hpos : 0 < 2 / (Real.cosh t + 1) := div_pos two_pos (by linarith)
      exact hpos.ne' hcoef
    · exact hd_ne hd0
  · intro hx_eq
    have hsmul : (2 / (Real.cosh t + 1) - 1) • (x₀ - xStar) = 0 := by
      rw [sub_smul, one_smul]
      have hsub := congrArg (fun z ↦ z - x₀) hx_eq
      rw [sub_self] at hsub
      have halg : xStar + (2 / (Real.cosh t + 1)) • (x₀ - xStar) - x₀ =
          (2 / (Real.cosh t + 1)) • (x₀ - xStar) - (x₀ - xStar) := by abel
      rwa [halg] at hsub
    rcases smul_eq_zero.mp hsmul with hcoef | hd0
    · have hlt : 2 / (Real.cosh t + 1) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      linarith
    · exact hd_ne hd0

end QuadraticHilbertWitness

end Papers.arxiv_2509_09295

end
