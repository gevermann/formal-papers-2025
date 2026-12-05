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
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Illustrative One-Dimensional Nonconvex Example and Saddle-Point Analysis

This module formalizes Section 3 (`\label{Sect-3}`, Example `\label{example1}` and Claim 1
`\label{ex1_case0}`) of Nguyen Nang Thieu and Nguyen Dong Yen (`arXiv:2510.26710`), verifying
directly under standard Lean axioms all analytical, generalized-convexity, smoothness, and
saddle-point properties of the one-variable piecewise objective $J : \mathbb{R} \to \mathbb{R}$:

$$J(x) = \begin{cases}
(x + \pi)^2 - (x + \pi) & \text{if } x \le -\pi, \\
\sin x & \text{if } -\pi < x < \pi, \\
(x - \pi)^2 - (x - \pi) & \text{if } x \ge \pi.
\end{cases}$$

Specifically, we prove:

- **Piecewise evaluation and $C^1$ regularity**: `example1J` is continuously differentiable on
  $\mathbb{R}$ (`hasDerivAt_example1J`, `contDiff_example1J`) with derivative `example1Deriv`.
- **Failure of convexity, concavity, quasiconvexity, and pseudoconvexity**: `example1J` is
  neither convex (`not_convexOn_example1J`) nor concave (`not_concaveOn_example1J`); its sublevel
  set $\{x \mid J(x) \le 0\}$ is nonconvex, so `example1J` is not quasiconvex
  (`not_quasiconvexOn_example1J`); and it possesses two stationary points
  $x = \pi/2$ and $x = \pi + 1/2$ that are not global minimizers, so `example1J` is not
  pseudoconvex (`not_isPseudoconvexOn_example1J`).
- **Coercivity and $2$-Lipschitz gradient**: $J(x) \to +\infty$ as $|x| \to +\infty$
  (`tendsto_example1J_cobounded`), and $J'$ is globally $2$-Lipschitz via the paper's interval
  decomposition across $-\pi$ and $\pi$ (`abs_example1Deriv_sub_le`,
  `lipschitzWith_two_deriv_example1J`, `lipschitzWith_two_gradient_example1J`).
- **Global minimizer and unique saddle point**: $J$ attains its unique global minimum $-1$ at
  $z = -\pi/2$ (`isMinOn_example1J_iff_eq_neg_pi_div_two`), the proximal-shifted Lagrangian
  $\mathcal{L}(x, y) = J(x + y) - y^2$ has the unique saddle point
  $(\bar{x}, \bar{y}) = (-\pi/2, 0)$ on $\mathbb{R} \times \mathbb{R}$
  (`isSaddlePointOn_example1L_iff`, `existsUnique_isSaddlePointOn_example1L`), and both the
  maximin and minimax values in `EReal` equal $-1$ (`example1L_minimax_eq_neg_one`).

## Main declarations

- `Papers.arxiv_2510_26710.example1J`, `Papers.arxiv_2510_26710.example1Deriv`: piecewise
  objective and derivative of the illustrative example.
- `Papers.arxiv_2510_26710.hasDerivAt_example1J`,
  `Papers.arxiv_2510_26710.differentiable_example1J`,
  `Papers.arxiv_2510_26710.deriv_example1J_eq`,
  `Papers.arxiv_2510_26710.gradient_example1J_eq`,
  `Papers.arxiv_2510_26710.contDiff_example1J`: $C^1$ regularity on $\mathbb{R}$.
- `Papers.arxiv_2510_26710.not_convexOn_example1J`,
  `Papers.arxiv_2510_26710.not_concaveOn_example1J`,
  `Papers.arxiv_2510_26710.not_quasiconvexOn_example1J`,
  `Papers.arxiv_2510_26710.not_isPseudoconvexOn_example1J`: failure of convexity, concavity,
  quasiconvexity, and pseudoconvexity.
- `Papers.arxiv_2510_26710.tendsto_example1J_cobounded`,
  `Papers.arxiv_2510_26710.lipschitzWith_two_deriv_example1J`,
  `Papers.arxiv_2510_26710.lipschitzWith_two_gradient_example1J`: coercivity and $2$-Lipschitz
  continuity of the derivative and gradient.
- `Papers.arxiv_2510_26710.isMinOn_example1J_iff_eq_neg_pi_div_two`,
  `Papers.arxiv_2510_26710.isSaddlePointOn_example1L_iff`,
  `Papers.arxiv_2510_26710.existsUnique_isSaddlePointOn_example1L`,
  `Papers.arxiv_2510_26710.example1L_minimax_eq_neg_one`: global minimum, unique saddle point,
  and minimax equality.

## Source correspondence

Anchored to `Arxiv_Catania_p2_251030a.tex`, Section `\label{Sect-3}`:

- `\label{example1_function}`: `example1J`, `example1J_def`, and piecewise evaluation lemmas.
- `\label{example1_grad}`: `example1Deriv`, `example1Deriv_def`, `hasDerivAt_example1J`,
  `deriv_example1J_eq`, `gradient_example1J_eq`, `contDiff_example1J`.
- `\label{Sect-3}` (generalized-convexity counterexample remarks): `not_convexOn_example1J`,
  `not_concaveOn_example1J`, `not_quasiconvexOn_example1J`, `deriv_example1J_pi_div_two`,
  `deriv_example1J_pi_add_half`, `not_isPseudoconvexOn_example1J`.
- `\label{ex1_case0}` (Claim 1): `tendsto_example1J_cobounded`, `abs_example1Deriv_sub_le`,
  `lipschitzWith_two_deriv_example1J`, `lipschitzWith_two_gradient_example1J`.
- `\label{L_exam}`, `\label{stationary_y}`:
  `isMinOn_example1J_iff_eq_neg_pi_div_two`, `proxShiftLagrangian_example1J_two_apply`,
  `example1L_forall_le_left_iff`, `example1L_forall_le_right_iff`,
  `isSaddlePointOn_example1L_iff`, `existsUnique_isSaddlePointOn_example1L`,
  `example1L_minimax_eq_neg_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_26710

open Filter Metric Optimization Set Topology
open scoped NNReal

/-! ### Piecewise definition and evaluation lemmas -/

section PiecewiseDef

/-- Piecewise one-variable objective $J : \mathbb{R} \to \mathbb{R}$ from the illustrative
example: $(x + \pi)^2 - (x + \pi)$ for $x \le -\pi$, $\sin x$ for $-\pi < x < \pi$, and
$(x - \pi)^2 - (x - \pi)$ for $x \ge \pi$. -/
noncomputable def example1J (x : ℝ) : ℝ :=
  if x ≤ -Real.pi then (x + Real.pi) ^ 2 - (x + Real.pi)
  else if x < Real.pi then Real.sin x
  else (x - Real.pi) ^ 2 - (x - Real.pi)

/-- Definitional unfolding of `example1J`. -/
theorem example1J_def (x : ℝ) :
    example1J x =
      if x ≤ -Real.pi then (x + Real.pi) ^ 2 - (x + Real.pi)
      else if x < Real.pi then Real.sin x
      else (x - Real.pi) ^ 2 - (x - Real.pi) :=
  rfl

/-- Piecewise derivative $J' : \mathbb{R} \to \mathbb{R}$ of `example1J`:
$2(x + \pi) - 1$ for $x \le -\pi$, $\cos x$ for $-\pi < x < \pi$, and
$2(x - \pi) - 1$ for $x \ge \pi$. -/
noncomputable def example1Deriv (x : ℝ) : ℝ :=
  if x ≤ -Real.pi then 2 * (x + Real.pi) - 1
  else if x < Real.pi then Real.cos x
  else 2 * (x - Real.pi) - 1

/-- Definitional unfolding of `example1Deriv`. -/
theorem example1Deriv_def (x : ℝ) :
    example1Deriv x =
      if x ≤ -Real.pi then 2 * (x + Real.pi) - 1
      else if x < Real.pi then Real.cos x
      else 2 * (x - Real.pi) - 1 :=
  rfl

/-- Evaluation of `example1J` on $(-\infty, -\pi]$. -/
theorem example1J_of_le_neg_pi {x : ℝ} (hx : x ≤ -Real.pi) :
    example1J x = (x + Real.pi) ^ 2 - (x + Real.pi) := by
  simp [example1J_def, hx]

/-- Evaluation of `example1J` on $(-\pi, \pi)$. -/
theorem example1J_of_mem_Ioo {x : ℝ} (hx₁ : -Real.pi < x) (hx₂ : x < Real.pi) :
    example1J x = Real.sin x := by
  simp [example1J_def, not_le.2 hx₁, hx₂]

private theorem neg_pi_lt_pi : -Real.pi < Real.pi := by
  linarith [Real.pi_pos]

/-- Evaluation of `example1J` on $[\pi, +\infty)$. -/
theorem example1J_of_pi_le {x : ℝ} (hx : Real.pi ≤ x) :
    example1J x = (x - Real.pi) ^ 2 - (x - Real.pi) := by
  have h1 : ¬ x ≤ -Real.pi := not_le.2 (neg_pi_lt_pi.trans_le hx)
  have h2 : ¬ x < Real.pi := not_lt.2 hx
  simp [example1J_def, h1, h2]

/-- Evaluation of `example1J` on the closed interval $[-\pi, \pi]$ (gluing at the endpoints). -/
theorem example1J_of_mem_Icc {x : ℝ} (hx₁ : -Real.pi ≤ x) (hx₂ : x ≤ Real.pi) :
    example1J x = Real.sin x := by
  rcases hx₁.eq_or_lt with rfl | hlt₁
  · simp [example1J_def]
  · rcases hx₂.eq_or_lt with rfl | hlt₂
    · rw [example1J_of_pi_le le_rfl]
      simp
    · exact example1J_of_mem_Ioo hlt₁ hlt₂

/-- Value of `example1J` at $-\pi$. -/
@[simp, grind =]
theorem example1J_neg_pi : example1J (-Real.pi) = 0 := by
  simp [example1J_of_le_neg_pi le_rfl]

/-- Value of `example1J` at $\pi$. -/
@[simp, grind =]
theorem example1J_pi : example1J Real.pi = 0 := by
  simp [example1J_of_pi_le le_rfl]

/-- Value of `example1J` at $0$. -/
@[simp, grind =]
theorem example1J_zero : example1J 0 = 0 := by
  rw [example1J_of_mem_Ioo (neg_lt_zero.2 Real.pi_pos) Real.pi_pos, Real.sin_zero]

/-- Value of `example1J` at $-\pi/2$. -/
@[simp, grind =]
theorem example1J_neg_pi_div_two : example1J (-Real.pi / 2) = -1 := by
  have h1 : -Real.pi < -Real.pi / 2 := by linarith [Real.pi_pos]
  have h2 : -Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  rw [example1J_of_mem_Ioo h1 h2, neg_div, Real.sin_neg, Real.sin_pi_div_two]

/-- Value of `example1J` at $\pi/2$. -/
@[simp, grind =]
theorem example1J_pi_div_two : example1J (Real.pi / 2) = 1 := by
  have h1 : -Real.pi < Real.pi / 2 := by linarith [Real.pi_pos]
  have h2 : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  rw [example1J_of_mem_Ioo h1 h2, Real.sin_pi_div_two]

/-- Value of `example1J` at $\pi + 1/2$. -/
theorem example1J_pi_add_half : example1J (Real.pi + 1 / 2) = -(1 / 4 : ℝ) := by
  rw [example1J_of_pi_le (by linarith)]
  ring

/-- Evaluation of `example1Deriv` on $(-\infty, -\pi]$. -/
theorem example1Deriv_of_le_neg_pi {x : ℝ} (hx : x ≤ -Real.pi) :
    example1Deriv x = 2 * (x + Real.pi) - 1 := by
  simp [example1Deriv_def, hx]

/-- Evaluation of `example1Deriv` on $(-\pi, \pi)$. -/
theorem example1Deriv_of_mem_Ioo {x : ℝ} (hx₁ : -Real.pi < x) (hx₂ : x < Real.pi) :
    example1Deriv x = Real.cos x := by
  simp [example1Deriv_def, not_le.2 hx₁, hx₂]

/-- Evaluation of `example1Deriv` on $[\pi, +\infty)$. -/
theorem example1Deriv_of_pi_le {x : ℝ} (hx : Real.pi ≤ x) :
    example1Deriv x = 2 * (x - Real.pi) - 1 := by
  have h1 : ¬ x ≤ -Real.pi := not_le.2 (neg_pi_lt_pi.trans_le hx)
  have h2 : ¬ x < Real.pi := not_lt.2 hx
  simp [example1Deriv_def, h1, h2]

/-- Evaluation of `example1Deriv` on the closed interval $[-\pi, \pi]$ (gluing at endpoints). -/
theorem example1Deriv_of_mem_Icc {x : ℝ} (hx₁ : -Real.pi ≤ x) (hx₂ : x ≤ Real.pi) :
    example1Deriv x = Real.cos x := by
  rcases hx₁.eq_or_lt with rfl | hlt₁
  · simp [example1Deriv_def]
  · rcases hx₂.eq_or_lt with rfl | hlt₂
    · rw [example1Deriv_of_pi_le le_rfl]
      simp
    · exact example1Deriv_of_mem_Ioo hlt₁ hlt₂

/-- Value of `example1Deriv` at $-\pi$. -/
@[simp, grind =]
theorem example1Deriv_neg_pi : example1Deriv (-Real.pi) = -1 := by
  simp [example1Deriv_of_le_neg_pi le_rfl]

/-- Value of `example1Deriv` at $\pi$. -/
@[simp, grind =]
theorem example1Deriv_pi : example1Deriv Real.pi = -1 := by
  simp [example1Deriv_of_pi_le le_rfl]

/-- Value of `example1Deriv` at $0$. -/
@[simp, grind =]
theorem example1Deriv_zero : example1Deriv 0 = 1 := by
  rw [example1Deriv_of_mem_Ioo (neg_lt_zero.2 Real.pi_pos) Real.pi_pos, Real.cos_zero]

/-- Value of `example1Deriv` at $-\pi/2$. -/
@[simp, grind =]
theorem example1Deriv_neg_pi_div_two : example1Deriv (-Real.pi / 2) = 0 := by
  have h1 : -Real.pi < -Real.pi / 2 := by linarith [Real.pi_pos]
  have h2 : -Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  rw [example1Deriv_of_mem_Ioo h1 h2, neg_div, Real.cos_neg, Real.cos_pi_div_two]

/-- Value of `example1Deriv` at $\pi/2$. -/
@[simp, grind =]
theorem example1Deriv_pi_div_two : example1Deriv (Real.pi / 2) = 0 := by
  have h1 : -Real.pi < Real.pi / 2 := by linarith [Real.pi_pos]
  have h2 : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  rw [example1Deriv_of_mem_Ioo h1 h2, Real.cos_pi_div_two]

/-- Value of `example1Deriv` at $\pi + 1/2$. -/
theorem example1Deriv_pi_add_half : example1Deriv (Real.pi + 1 / 2) = 0 := by
  rw [example1Deriv_of_pi_le (by linarith)]
  ring

end PiecewiseDef

/-! ### Continuous differentiability (`C¹` regularity) -/

section Smoothness

private theorem hasDerivAt_quad_left (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t + Real.pi) ^ 2 - (t + Real.pi)) (2 * (x + Real.pi) - 1) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t + Real.pi) 1 x := (hasDerivAt_id x).add_const Real.pi
  have hsq : HasDerivAt (fun t : ℝ ↦ (t + Real.pi) ^ 2) (2 * (x + Real.pi)) x := by
    simpa only [sq, one_mul, mul_one, ← two_mul] using hlin.fun_mul hlin
  simpa using hsq.fun_sub hlin

private theorem hasDerivAt_quad_right (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t - Real.pi) ^ 2 - (t - Real.pi)) (2 * (x - Real.pi) - 1) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t - Real.pi) 1 x := (hasDerivAt_id x).sub_const Real.pi
  have hsq : HasDerivAt (fun t : ℝ ↦ (t - Real.pi) ^ 2) (2 * (x - Real.pi)) x := by
    simpa only [sq, one_mul, mul_one, ← two_mul] using hlin.fun_mul hlin
  simpa using hsq.fun_sub hlin

/-- At every point $x \in \mathbb{R}$, `example1J` is differentiable with derivative
`example1Deriv x`, matching smoothly across the boundary points $x = -\pi$ and $x = \pi$. -/
theorem hasDerivAt_example1J (x : ℝ) : HasDerivAt example1J (example1Deriv x) x := by
  rcases lt_trichotomy x (-Real.pi) with hlt₁ | rfl | hgt₁
  · rw [example1Deriv_of_le_neg_pi hlt₁.le]
    refine (hasDerivAt_quad_left x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt₁] with t ht
    exact example1J_of_le_neg_pi (le_of_lt ht)
  · rw [example1Deriv_neg_pi]
    have hleft : HasDerivWithinAt example1J (-1) (Iic (-Real.pi)) (-Real.pi) := by
      have hd : HasDerivWithinAt (fun t : ℝ ↦ (t + Real.pi) ^ 2 - (t + Real.pi))
          (-1) (Iic (-Real.pi)) (-Real.pi) := by
        simpa using (hasDerivAt_quad_left (-Real.pi)).hasDerivWithinAt
      exact hd.congr (fun t ht ↦ example1J_of_le_neg_pi ht) (example1J_of_le_neg_pi le_rfl)
    have hright : HasDerivWithinAt example1J (-1) (Ici (-Real.pi)) (-Real.pi) := by
      have hd_icc : HasDerivWithinAt Real.sin (-1) (Icc (-Real.pi) Real.pi) (-Real.pi) := by
        simpa using (Real.hasDerivAt_sin (-Real.pi)).hasDerivWithinAt
      have hev : example1J =ᶠ[𝓝[≥] (-Real.pi)] Real.sin := by
        filter_upwards [Icc_mem_nhdsGE neg_pi_lt_pi] with t ht
        exact example1J_of_mem_Icc ht.1 ht.2
      exact (hd_icc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE neg_pi_lt_pi)).congr_of_eventuallyEq
        hev (by simp)
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
    exact hleft.union hright
  · rcases lt_trichotomy x Real.pi with hlt₂ | rfl | hgt₂
    · rw [example1Deriv_of_mem_Ioo hgt₁ hlt₂]
      refine (Real.hasDerivAt_sin x).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt₁ hlt₂] with t ht
      exact example1J_of_mem_Ioo ht.1 ht.2
    · rw [example1Deriv_pi]
      have hleft : HasDerivWithinAt example1J (-1) (Iic Real.pi) Real.pi := by
        have hd_icc : HasDerivWithinAt Real.sin (-1) (Icc (-Real.pi) Real.pi) Real.pi := by
          simpa using (Real.hasDerivAt_sin Real.pi).hasDerivWithinAt
        have hev : example1J =ᶠ[𝓝[≤] Real.pi] Real.sin := by
          filter_upwards [Icc_mem_nhdsLE neg_pi_lt_pi] with t ht
          exact example1J_of_mem_Icc ht.1 ht.2
        exact (hd_icc.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE neg_pi_lt_pi)).congr_of_eventuallyEq
          hev (by simp)
      have hright : HasDerivWithinAt example1J (-1) (Ici Real.pi) Real.pi := by
        have hd : HasDerivWithinAt (fun t : ℝ ↦ (t - Real.pi) ^ 2 - (t - Real.pi))
            (-1) (Ici Real.pi) Real.pi := by
          simpa using (hasDerivAt_quad_right Real.pi).hasDerivWithinAt
        exact hd.congr (fun t ht ↦ example1J_of_pi_le ht) (example1J_of_pi_le le_rfl)
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
      exact hleft.union hright
    · rw [example1Deriv_of_pi_le hgt₂.le]
      refine (hasDerivAt_quad_right x).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt₂] with t ht
      exact example1J_of_pi_le (le_of_lt ht)

/-- Global differentiability of `example1J` on $\mathbb{R}$. -/
theorem differentiable_example1J : Differentiable ℝ example1J :=
  fun x ↦ (hasDerivAt_example1J x).differentiableAt

/-- Exact equality `deriv example1J = example1Deriv`. -/
theorem deriv_example1J_eq : deriv example1J = example1Deriv :=
  funext fun x ↦ (hasDerivAt_example1J x).deriv

/-- Exact equality `gradient example1J = example1Deriv` on $\mathbb{R}$. -/
theorem gradient_example1J_eq : gradient example1J = example1Deriv :=
  funext fun x ↦ (gradient_real_eq_deriv example1J x).trans (congrFun deriv_example1J_eq x)

/-- Continuity of `example1Deriv` on $\mathbb{R}$. -/
theorem continuous_example1Deriv : Continuous example1Deriv := by
  have hc₁ : ContinuousOn example1Deriv (Iic (-Real.pi)) :=
    (by fun_prop : Continuous fun x : ℝ ↦ 2 * (x + Real.pi) - 1).continuousOn.congr
      fun _ hx ↦ example1Deriv_of_le_neg_pi hx
  have hc₂ : ContinuousOn example1Deriv (Icc (-Real.pi) Real.pi) :=
    Real.continuous_cos.continuousOn.congr fun _ hx ↦ example1Deriv_of_mem_Icc hx.1 hx.2
  have hc₃ : ContinuousOn example1Deriv (Ici Real.pi) :=
    (by fun_prop : Continuous fun x : ℝ ↦ 2 * (x - Real.pi) - 1).continuousOn.congr
      fun _ hx ↦ example1Deriv_of_pi_le hx
  have hunion : Iic (-Real.pi) ∪ Icc (-Real.pi) Real.pi ∪ Ici Real.pi = univ := by
    ext x
    simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    rcases le_total x (-Real.pi) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_total x Real.pi with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  rw [← continuousOn_univ, ← hunion]
  exact ((hc₁.union_of_isClosed hc₂ isClosed_Iic isClosed_Icc).union_of_isClosed
    hc₃ (isClosed_Iic.union isClosed_Icc) isClosed_Ici)

/-- Continuous differentiability (`ContDiff ℝ 1`) of `example1J` on $\mathbb{R}$. -/
theorem contDiff_example1J : ContDiff ℝ 1 example1J :=
  contDiff_one_iff_deriv.2 ⟨differentiable_example1J, by
    rw [deriv_example1J_eq]
    exact continuous_example1Deriv⟩

end Smoothness

/-! ### Failure of convexity, concavity, quasiconvexity, and pseudoconvexity -/

section GeneralizedConvexityCounterexample

/-- `example1J` is not convex on $\mathbb{R}$: at $x = 0$ and $y = \pi$,
$J(\pi/2) = 1 > \frac{1}{2} J(0) + \frac{1}{2} J(\pi) = 0$. -/
theorem not_convexOn_example1J : ¬ ConvexOn ℝ univ example1J := by
  intro hconv
  have hle := hconv.2 (mem_univ (0 : ℝ)) (mem_univ Real.pi)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • Real.pi = Real.pi / 2 := by
    simp only [smul_eq_mul]
    ring
  rw [hmid] at hle
  simp only [smul_eq_mul, example1J_pi_div_two, example1J_zero, example1J_pi] at hle
  linarith

/-- `example1J` is not concave on $\mathbb{R}$: at $x = -\pi$ and $y = 0$,
$J(-\pi/2) = -1 < \frac{1}{2} J(-\pi) + \frac{1}{2} J(0) = 0$. -/
theorem not_concaveOn_example1J : ¬ ConcaveOn ℝ univ example1J := by
  intro hconc
  have hle := hconc.2 (mem_univ (-Real.pi)) (mem_univ (0 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (-Real.pi) + (1 / 2 : ℝ) • (0 : ℝ) = -Real.pi / 2 := by
    simp only [smul_eq_mul]
    ring
  rw [hmid] at hle
  simp only [smul_eq_mul, example1J_neg_pi_div_two, example1J_neg_pi, example1J_zero] at hle
  linarith

/-- The $0$-sublevel set $\{x \in \mathbb{R} \mid J(x) \le 0\}$ is nonconvex: it contains
$-\pi/2$ and $\pi$, whereas their convex combination $\frac{1}{3}(-\pi/2) + \frac{2}{3}\pi = \pi/2$
has $J(\pi/2) = 1 > 0$. -/
theorem not_convex_sublevel_example1J : ¬ Convex ℝ {x : ℝ | example1J x ≤ 0} := by
  intro hconv
  have hx : -Real.pi / 2 ∈ {x : ℝ | example1J x ≤ 0} := by
    simp
  have hy : Real.pi ∈ {x : ℝ | example1J x ≤ 0} := by
    simp
  have hmem := hconv hx hy
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  have hcomb : (1 / 3 : ℝ) • (-Real.pi / 2) + (2 / 3 : ℝ) • Real.pi = Real.pi / 2 := by
    simp only [smul_eq_mul]
    ring
  rw [hcomb] at hmem
  change example1J (Real.pi / 2) ≤ 0 at hmem
  rw [example1J_pi_div_two] at hmem
  linarith

/-- `example1J` is not quasiconvex on $\mathbb{R}$, as its $0$-sublevel set is nonconvex. -/
theorem not_quasiconvexOn_example1J : ¬ QuasiconvexOn ℝ univ example1J := by
  intro hq
  have hconv := hq 0
  simp only [mem_univ, true_and] at hconv
  exact not_convex_sublevel_example1J hconv

/-- The point $x = \pi/2$ is a stationary point of `example1J`. -/
theorem deriv_example1J_pi_div_two : deriv example1J (Real.pi / 2) = 0 := by
  rw [deriv_example1J_eq, example1Deriv_pi_div_two]

/-- The point $x = \pi + 1/2$ is a second stationary point of `example1J`. -/
theorem deriv_example1J_pi_add_half : deriv example1J (Real.pi + 1 / 2) = 0 := by
  rw [deriv_example1J_eq, example1Deriv_pi_add_half]

/-- The stationary point $x = \pi/2$ is not a global minimizer of `example1J` on $\mathbb{R}$. -/
theorem not_isMinOn_example1J_pi_div_two : ¬ IsMinOn example1J univ (Real.pi / 2) := by
  intro hmin
  have hle : example1J (Real.pi / 2) ≤ example1J (-Real.pi / 2) :=
    hmin (mem_univ (-Real.pi / 2))
  rw [example1J_pi_div_two, example1J_neg_pi_div_two] at hle
  linarith

/-- The stationary point $x = \pi + 1/2$ is not a global minimizer of `example1J` on
$\mathbb{R}$. -/
theorem not_isMinOn_example1J_pi_add_half : ¬ IsMinOn example1J univ (Real.pi + 1 / 2) := by
  intro hmin
  have hle : example1J (Real.pi + 1 / 2) ≤ example1J (-Real.pi / 2) :=
    hmin (mem_univ (-Real.pi / 2))
  rw [example1J_pi_add_half, example1J_neg_pi_div_two] at hle
  linarith

/-- `example1J` is not pseudoconvex on $\mathbb{R}$, because it possesses stationary points
($x = \pi/2$ and $x = \pi + 1/2$) that fail to be global minimizers. -/
theorem not_isPseudoconvexOn_example1J : ¬ IsPseudoconvexOn univ example1J :=
  fun hpseudo ↦ not_isMinOn_example1J_pi_div_two
    (hpseudo.isMinOn_of_deriv_eq_zero (mem_univ _) deriv_example1J_pi_div_two)

end GeneralizedConvexityCounterexample

/-! ### Coercivity and `2`-Lipschitz gradient (Claim 1) -/

section CoercivityAndLipschitz

private theorem sub_pi_quad_le_example1J {x : ℝ} (hx : Real.pi ≤ |x|) :
    (|x| - Real.pi) ^ 2 - (|x| - Real.pi) ≤ example1J x := by
  rcases le_total x 0 with hneg | hpos
  · have habs : |x| = -x := abs_of_nonpos hneg
    have hle : x ≤ -Real.pi := by linarith
    rw [example1J_of_le_neg_pi hle, habs]
    nlinarith
  · have habs : |x| = x := abs_of_nonneg hpos
    have hge : Real.pi ≤ x := by linarith
    rw [example1J_of_pi_le hge, habs]

/-- Coercivity of `example1J`: $\lim_{|x| \to +\infty} J(x) = +\infty$. -/
theorem tendsto_example1J_cobounded : Tendsto example1J (Bornology.cobounded ℝ) atTop := by
  have hnorm : Tendsto (fun x : ℝ ↦ ‖x‖) (Bornology.cobounded ℝ) atTop :=
    tendsto_norm_cobounded_atTop
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [hnorm.eventually (eventually_ge_atTop (max (Real.pi + 2) (Real.pi + b)))]
    with x hx
  rw [Real.norm_eq_abs] at hx
  have h1 : Real.pi + 2 ≤ |x| := (le_max_left _ _).trans hx
  have h2 : Real.pi + b ≤ |x| := (le_max_right _ _).trans hx
  have hquad := sub_pi_quad_le_example1J (by linarith : Real.pi ≤ |x|)
  nlinarith

private theorem abs_example1Deriv_sub_le_of_le_neg_pi {x y : ℝ}
    (hx : x ≤ -Real.pi) (hy : y ≤ -Real.pi) :
    |example1Deriv x - example1Deriv y| ≤ 2 * |x - y| := by
  rw [example1Deriv_of_le_neg_pi hx, example1Deriv_of_le_neg_pi hy]
  have heq : 2 * (x + Real.pi) - 1 - (2 * (y + Real.pi) - 1) = 2 * (x - y) := by ring
  rw [heq, abs_mul, abs_of_pos zero_lt_two]

private theorem abs_example1Deriv_sub_le_of_mem_Icc {x y : ℝ}
    (hx : x ∈ Icc (-Real.pi) Real.pi) (hy : y ∈ Icc (-Real.pi) Real.pi) :
    |example1Deriv x - example1Deriv y| ≤ 2 * |x - y| := by
  rw [example1Deriv_of_mem_Icc hx.1 hx.2, example1Deriv_of_mem_Icc hy.1 hy.2]
  have hcos : |Real.cos x - Real.cos y| ≤ 1 * |x - y| := by
    have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (Real.hasDerivAt_cos z).hasDerivWithinAt)
      (fun z _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one z)
      (mem_univ y) (mem_univ x)
    simpa only [Real.norm_eq_abs] using hmvt
  linarith [abs_nonneg (x - y)]

private theorem abs_example1Deriv_sub_le_of_pi_le {x y : ℝ}
    (hx : Real.pi ≤ x) (hy : Real.pi ≤ y) :
    |example1Deriv x - example1Deriv y| ≤ 2 * |x - y| := by
  rw [example1Deriv_of_pi_le hx, example1Deriv_of_pi_le hy]
  have heq : 2 * (x - Real.pi) - 1 - (2 * (y - Real.pi) - 1) = 2 * (x - y) := by ring
  rw [heq, abs_mul, abs_of_pos zero_lt_two]

private theorem abs_example1Deriv_sub_le_of_le {x y : ℝ} (hxy : x ≤ y) :
    |example1Deriv x - example1Deriv y| ≤ 2 * |x - y| := by
  have hnegpi_mem : (-Real.pi) ∈ Icc (-Real.pi) Real.pi := ⟨le_rfl, neg_pi_lt_pi.le⟩
  have hpi_mem : Real.pi ∈ Icc (-Real.pi) Real.pi := ⟨neg_pi_lt_pi.le, le_rfl⟩
  have habs_xy : |x - y| = y - x := by
    rw [abs_of_nonpos (sub_nonpos.2 hxy)]
    ring
  rcases le_total x (-Real.pi) with hx₁ | hx₁
  · rcases le_total y (-Real.pi) with hy₁ | hy₁
    · exact abs_example1Deriv_sub_le_of_le_neg_pi hx₁ hy₁
    · rcases le_total y Real.pi with hy₂ | hy₂
      · have h1 := abs_example1Deriv_sub_le_of_le_neg_pi hx₁ le_rfl
        have h2 := abs_example1Deriv_sub_le_of_mem_Icc hnegpi_mem ⟨hy₁, hy₂⟩
        have ha1 : |x - (-Real.pi)| = -Real.pi - x := by
          rw [abs_of_nonpos (sub_nonpos.2 hx₁)]
          ring
        have ha2 : |(-Real.pi) - y| = y - (-Real.pi) := by
          rw [abs_of_nonpos (sub_nonpos.2 hy₁)]
          ring
        have htri := abs_sub_le (example1Deriv x) (example1Deriv (-Real.pi)) (example1Deriv y)
        linarith
      · have h1 := abs_example1Deriv_sub_le_of_le_neg_pi hx₁ le_rfl
        have h2 := abs_example1Deriv_sub_le_of_mem_Icc hnegpi_mem hpi_mem
        have h3 := abs_example1Deriv_sub_le_of_pi_le le_rfl hy₂
        have ha1 : |x - (-Real.pi)| = -Real.pi - x := by
          rw [abs_of_nonpos (sub_nonpos.2 hx₁)]
          ring
        have ha2 : |(-Real.pi) - Real.pi| = Real.pi - (-Real.pi) := by
          rw [abs_of_nonpos (sub_nonpos.2 neg_pi_lt_pi.le)]
          ring
        have ha3 : |Real.pi - y| = y - Real.pi := by
          rw [abs_of_nonpos (sub_nonpos.2 hy₂)]
          ring
        have htri₁ := abs_sub_le (example1Deriv x) (example1Deriv (-Real.pi)) (example1Deriv y)
        have htri₂ :=
          abs_sub_le (example1Deriv (-Real.pi)) (example1Deriv Real.pi) (example1Deriv y)
        linarith
  · rcases le_total y Real.pi with hy₂ | hy₂
    · exact abs_example1Deriv_sub_le_of_mem_Icc ⟨hx₁, hxy.trans hy₂⟩ ⟨hx₁.trans hxy, hy₂⟩
    · rcases le_total x Real.pi with hx₂ | hx₂
      · have h1 := abs_example1Deriv_sub_le_of_mem_Icc ⟨hx₁, hx₂⟩ hpi_mem
        have h2 := abs_example1Deriv_sub_le_of_pi_le le_rfl hy₂
        have ha1 : |x - Real.pi| = Real.pi - x := by
          rw [abs_of_nonpos (sub_nonpos.2 hx₂)]
          ring
        have ha2 : |Real.pi - y| = y - Real.pi := by
          rw [abs_of_nonpos (sub_nonpos.2 hy₂)]
          ring
        have htri := abs_sub_le (example1Deriv x) (example1Deriv Real.pi) (example1Deriv y)
        linarith
      · exact abs_example1Deriv_sub_le_of_pi_le hx₂ hy₂

/-- **Claim 1**: for all $x, y \in \mathbb{R}$, $|J'(x) - J'(y)| \le 2|x - y|$. -/
theorem abs_example1Deriv_sub_le (x y : ℝ) :
    |example1Deriv x - example1Deriv y| ≤ 2 * |x - y| := by
  rcases le_total x y with hxy | hyx
  · exact abs_example1Deriv_sub_le_of_le hxy
  · simpa only [abs_sub_comm] using abs_example1Deriv_sub_le_of_le hyx

/-- Global $2$-Lipschitz continuity of `example1Deriv`. -/
theorem lipschitzWith_two_example1Deriv : LipschitzWith 2 example1Deriv :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq] using abs_example1Deriv_sub_le x y

/-- Global $2$-Lipschitz continuity of `deriv example1J`. -/
theorem lipschitzWith_two_deriv_example1J : LipschitzWith 2 (deriv example1J) := by
  rw [deriv_example1J_eq]
  exact lipschitzWith_two_example1Deriv

/-- Global $2$-Lipschitz continuity of `gradient example1J`. -/
theorem lipschitzWith_two_gradient_example1J : LipschitzWith 2 (gradient example1J) := by
  rw [gradient_example1J_eq]
  exact lipschitzWith_two_example1Deriv

end CoercivityAndLipschitz

/-! ### Global minimum and unique saddle-point / minimax analysis -/

section SaddlePointAnalysis

/-- Global lower bound $-1 \le J(z)$ for all $z \in \mathbb{R}$. -/
theorem neg_one_le_example1J (z : ℝ) : -1 ≤ example1J z := by
  rcases le_total z (-Real.pi) with hz₁ | hz₁
  · rw [example1J_of_le_neg_pi hz₁]
    nlinarith [sq_nonneg (z + Real.pi)]
  · rcases le_total z Real.pi with hz₂ | hz₂
    · rw [example1J_of_mem_Icc hz₁ hz₂]
      exact Real.neg_one_le_sin z
    · rw [example1J_of_pi_le hz₂]
      nlinarith [sq_nonneg (z - Real.pi - 1 / 2)]

/-- `example1J z = -1` holds if and only if $z = -\pi/2$. -/
theorem example1J_eq_neg_one_iff (z : ℝ) : example1J z = -1 ↔ z = -Real.pi / 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rcases le_total z (-Real.pi) with hz₁ | hz₁
  · rw [example1J_of_le_neg_pi hz₁] at h
    nlinarith [sq_nonneg (z + Real.pi)]
  · rcases le_total z Real.pi with hz₂ | hz₂
    · rw [example1J_of_mem_Icc hz₁ hz₂] at h
      have hcos_sq : Real.cos z ^ 2 = 0 := by
        have hpyth := Real.sin_sq_add_cos_sq z
        nlinarith
      have hcos : Real.cos z = 0 := sq_eq_zero_iff.1 hcos_sq
      rcases le_total 0 z with hz0 | hz0
      · have hpi2 : Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi :=
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have hz_eq : z = Real.pi / 2 :=
          Real.strictAntiOn_cos.injOn ⟨hz0, hz₂⟩ hpi2 (hcos.trans Real.cos_pi_div_two.symm)
        rw [hz_eq, Real.sin_pi_div_two] at h
        linarith
      · have hpi2 : Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi :=
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have hnegz_mem : -z ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
        have hcos_neg : Real.cos (-z) = Real.cos (Real.pi / 2) := by
          rw [Real.cos_neg, hcos, Real.cos_pi_div_two]
        have hz_eq : -z = Real.pi / 2 :=
          Real.strictAntiOn_cos.injOn hnegz_mem hpi2 hcos_neg
        linarith
    · rw [example1J_of_pi_le hz₂] at h
      nlinarith [sq_nonneg (z - Real.pi - 1 / 2)]

/-- The point $z = -\pi/2$ is a global minimizer of `example1J` on $\mathbb{R}$. -/
theorem isMinOn_example1J_neg_pi_div_two : IsMinOn example1J univ (-Real.pi / 2) :=
  fun z _ ↦ by simpa [example1J_neg_pi_div_two] using neg_one_le_example1J z

/-- Characterization of global minimizers of `example1J` on $\mathbb{R}$:
`IsMinOn example1J Set.univ z ↔ z = -Real.pi / 2`. -/
theorem isMinOn_example1J_iff_eq_neg_pi_div_two (z : ℝ) :
    IsMinOn example1J univ z ↔ z = -Real.pi / 2 := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ isMinOn_example1J_neg_pi_div_two⟩
  have hle₁ : example1J z ≤ example1J (-Real.pi / 2) := hmin (mem_univ _)
  have hle₂ : -1 ≤ example1J z := neg_one_le_example1J z
  rw [example1J_neg_pi_div_two] at hle₁
  exact (example1J_eq_neg_one_iff z).1 (le_antisymm hle₁ hle₂)

/-- The range of `example1J` is bounded below by $-1$. -/
theorem bddBelow_range_example1J : BddBelow (range example1J) :=
  ⟨-1, by rintro _ ⟨z, rfl⟩; exact neg_one_le_example1J z⟩

/-- The global infimum of `example1J` on $\mathbb{R}$ equals $-1$. -/
theorem sInf_range_example1J_eq_neg_one : sInf (range example1J) = -1 := by
  refine le_antisymm ?_ (le_csInf (range_nonempty _) ?_)
  · simpa [example1J_neg_pi_div_two] using
      csInf_le bddBelow_range_example1J ⟨-Real.pi / 2, rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact neg_one_le_example1J z

/-- Explicit formula for the proximal-shifted Lagrangian with $L = 2$:
$\mathcal{L}(x, y) = J(x + y) - y^2$. -/
theorem proxShiftLagrangian_example1J_two_apply (x y : ℝ) :
    proxShiftLagrangian example1J (2 : ℝ≥0) x y = example1J (x + y) - y ^ 2 := by
  rw [proxShiftLagrangian_def]
  norm_num [Real.norm_eq_abs, sq_abs]

private theorem hasLipschitzGrad_example1J_shift (xBar : ℝ) :
    TauCeti.HasLipschitzGrad 2 (fun y : ℝ ↦ example1J (xBar + y))
      (fun y : ℝ ↦ example1Deriv (xBar + y)) := by
  rw [← PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad,
    PaperLib.Optimization.isLipschitzGradOn_def]
  refine ⟨zero_le_two, fun y _ ↦ ?_, fun y₁ _ y₂ _ ↦ ?_⟩
  · have hshift : HasDerivAt (fun t : ℝ ↦ xBar + t) 1 y :=
      (hasDerivAt_id y).const_add xBar
    have hd : HasDerivAt (fun t : ℝ ↦ example1J (xBar + t)) (example1Deriv (xBar + y)) y := by
      simpa only [Function.comp_def, mul_one] using
        HasDerivAt.comp y (hasDerivAt_example1J (xBar + y)) hshift
    exact hasGradientAt_iff_hasFDerivAt_innerSL.1 hd.hasGradientAt
  · simp only [Real.norm_eq_abs]
    calc
      |example1Deriv (xBar + y₁) - example1Deriv (xBar + y₂)| ≤
          2 * |(xBar + y₁) - (xBar + y₂)| :=
        abs_example1Deriv_sub_le (xBar + y₁) (xBar + y₂)
      _ = 2 * |y₁ - y₂| := by ring_nf

/-- For every $\bar{x} \in \mathbb{R}$, the row slice $y \mapsto \mathcal{L}(\bar{x}, y) =
J(\bar{x} + y) - y^2$ is concave on $\mathbb{R}$ (equivalently, $y \mapsto -\mathcal{L}(\bar{x}, y)$
is convex on $\mathbb{R}$). -/
theorem concaveOn_proxShiftLagrangian_example1J_two (xBar : ℝ) :
    ConcaveOn ℝ univ (proxShiftLagrangian example1J (2 : ℝ≥0) xBar) := by
  have hsc := strongConcaveOn_sub_half_mul_norm_sub_sq_of_hasLipschitzGrad
    (hasLipschitzGrad_example1J_shift xBar) 2 (0 : ℝ)
  rw [sub_self, strongConcaveOn_zero] at hsc
  have heq : (fun y : ℝ ↦ example1J (xBar + y) - 2 / 2 * ‖y - 0‖ ^ 2) =
      proxShiftLagrangian example1J (2 : ℝ≥0) xBar := by
    funext y
    rw [proxShiftLagrangian_example1J_two_apply]
    simp [Real.norm_eq_abs, sq_abs]
  rwa [← heq]

/-- First saddle-point inequality: $\mathcal{L}(\bar{x}, \bar{y}) \le
\mathcal{L}(x, \bar{y})$ holds for all $x \in \mathbb{R}$ if and only if
$\bar{x} + \bar{y} = -\pi/2$. -/
theorem example1L_forall_le_left_iff (xBar yBar : ℝ) :
    (∀ x : ℝ, proxShiftLagrangian example1J (2 : ℝ≥0) xBar yBar ≤
      proxShiftLagrangian example1J (2 : ℝ≥0) x yBar) ↔
      xBar + yBar = -Real.pi / 2 := by
  simp only [proxShiftLagrangian_example1J_two_apply, sub_le_sub_iff_right]
  rw [← isMinOn_example1J_iff_eq_neg_pi_div_two]
  refine ⟨fun h z _ ↦ ?_, fun h x ↦ h (mem_univ (x + yBar))⟩
  simpa [sub_add_cancel] using h (z - yBar)

/-- Second saddle-point inequality (`\label{eq2y}` and `\label{stationary_y}`): by concavity of
$y \mapsto \mathcal{L}(\bar{x}, y)$ and Fermat's rule, $\mathcal{L}(\bar{x}, y) \le
\mathcal{L}(\bar{x}, \bar{y})$ holds for all $y \in \mathbb{R}$ if and only if
$-J'(\bar{x} + \bar{y}) + 2\bar{y} = 0$. -/
theorem example1L_forall_le_right_iff (xBar yBar : ℝ) :
    (∀ y : ℝ, proxShiftLagrangian example1J (2 : ℝ≥0) xBar y ≤
      proxShiftLagrangian example1J (2 : ℝ≥0) xBar yBar) ↔
      -example1Deriv (xBar + yBar) + 2 * yBar = 0 := by
  have hd : HasDerivAt (proxShiftLagrangian example1J (2 : ℝ≥0) xBar)
      (example1Deriv (xBar + yBar) - 2 * yBar) yBar := by
    have hfun : proxShiftLagrangian example1J (2 : ℝ≥0) xBar =
        fun y : ℝ ↦ example1J (xBar + y) - y ^ 2 :=
      funext fun y ↦ proxShiftLagrangian_example1J_two_apply xBar y
    rw [hfun]
    have h1 : HasDerivAt (fun y : ℝ ↦ example1J (xBar + y)) (example1Deriv (xBar + yBar)) yBar := by
      simpa only [Function.comp_def, mul_one] using
        HasDerivAt.comp yBar (hasDerivAt_example1J (xBar + yBar))
          ((hasDerivAt_id yBar).const_add xBar)
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * yBar) yBar := by
      simpa only [id_eq, sq, one_mul, mul_one, ← two_mul] using
        (hasDerivAt_id yBar).fun_mul (hasDerivAt_id yBar)
    exact h1.fun_sub h2
  have hfderiv : HasFDerivAt (proxShiftLagrangian example1J (2 : ℝ≥0) xBar)
      (innerSL ℝ (example1Deriv (xBar + yBar) - 2 * yBar)) yBar :=
    hasGradientAt_iff_hasFDerivAt_innerSL.1 hd.hasGradientAt
  have hmax : (∀ y : ℝ, proxShiftLagrangian example1J (2 : ℝ≥0) xBar y ≤
      proxShiftLagrangian example1J (2 : ℝ≥0) xBar yBar) ↔
      IsMaxOn (proxShiftLagrangian example1J (2 : ℝ≥0) xBar) univ yBar :=
    ⟨fun h y _ ↦ h y, fun h y ↦ h (mem_univ y)⟩
  rw [hmax, isMaxOn_univ_iff_grad_eq_zero_of_concaveOn
    (concaveOn_proxShiftLagrangian_example1J_two xBar) hfderiv]
  constructor <;> intro h <;> linarith

/-- Complete characterization of saddle points of $\mathcal{L}(x, y) = J(x + y) - y^2$ on
$\mathbb{R} \times \mathbb{R}$: $(\bar{x}, \bar{y})$ is a saddle point if and only if
$(\bar{x}, \bar{y}) = (-\pi/2, 0)$. -/
theorem isSaddlePointOn_example1L_iff (xBar yBar : ℝ) :
    IsSaddlePointOn univ univ (proxShiftLagrangian example1J (2 : ℝ≥0)) xBar yBar ↔
      xBar = -Real.pi / 2 ∧ yBar = 0 := by
  rw [isSaddlePointOn_iff_forall_le_and_forall_ge (mem_univ xBar) (mem_univ yBar)]
  simp only [mem_univ, forall_true_left]
  rw [example1L_forall_le_right_iff, example1L_forall_le_left_iff]
  refine ⟨fun ⟨hy, hx⟩ ↦ ?_, ?_⟩
  · rw [hx, example1Deriv_neg_pi_div_two] at hy
    have hy0 : yBar = 0 := by linarith
    exact ⟨by linarith, hy0⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- The point $(-\pi/2, 0)$ is a saddle point of $\mathcal{L}(x, y) = J(x + y) - y^2$ on
$\mathbb{R} \times \mathbb{R}$. -/
theorem isSaddlePointOn_example1L_neg_pi_div_two_zero :
    IsSaddlePointOn univ univ (proxShiftLagrangian example1J (2 : ℝ≥0)) (-Real.pi / 2) 0 :=
  (isSaddlePointOn_example1L_iff (-Real.pi / 2) 0).2 ⟨rfl, rfl⟩

/-- Uniqueness and existence of the saddle point $(\bar{x}, \bar{y}) = (-\pi/2, 0)$ of
$\mathcal{L}(x, y) = J(x + y) - y^2$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem existsUnique_isSaddlePointOn_example1L :
    ∃! p : ℝ × ℝ, IsSaddlePointOn univ univ (proxShiftLagrangian example1J (2 : ℝ≥0)) p.1 p.2 := by
  refine ⟨(-Real.pi / 2, 0), isSaddlePointOn_example1L_neg_pi_div_two_zero, ?_⟩
  rintro ⟨x, y⟩ hp
  obtain ⟨rfl, rfl⟩ := (isSaddlePointOn_example1L_iff x y).1 hp
  rfl

/-- Saddle value $\mathcal{L}(-\pi/2, 0) = -1$. -/
theorem proxShiftLagrangian_example1J_two_neg_pi_div_two_zero :
    proxShiftLagrangian example1J (2 : ℝ≥0) (-Real.pi / 2) 0 = -1 := by
  simp

/-- Both the extended-real maximin and minimax values of $\mathcal{L}(x, y) = J(x + y) - y^2$
on $\mathbb{R} \times \mathbb{R}$ equal $-1$. -/
theorem example1L_minimax_eq_neg_one :
    erealMaximinOn univ univ (proxShiftLagrangian example1J (2 : ℝ≥0)) = (-1 : EReal) ∧
      erealMinimaxOn univ univ (proxShiftLagrangian example1J (2 : ℝ≥0)) = (-1 : EReal) := by
  have h := erealMaximinOn_eq_and_erealMinimaxOn_eq_of_isSaddlePointOn
    (mem_univ (-Real.pi / 2)) (mem_univ (0 : ℝ))
    isSaddlePointOn_example1L_neg_pi_div_two_zero
  rw [proxShiftLagrangian_example1J_two_neg_pi_div_two_zero] at h
  exact ⟨h.1, h.2.symm⟩

end SaddlePointAnalysis

end Papers.arxiv_2510_26710
