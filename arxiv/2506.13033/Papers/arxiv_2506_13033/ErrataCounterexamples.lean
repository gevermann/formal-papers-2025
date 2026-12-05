module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao V. Cavalcanti, Laurent Lessard, Ashia
   C. Wilson, "Adaptive Acceleration Without Strong Convexity Priors Or Restarts",
   arXiv:2506.13033v3, https://arxiv.org/abs/2506.13033v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13033.AdaptiveDefs

import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Concrete Counterexamples for Statement Boundary and Scaling Notes

Concrete smooth and strongly convex functions in `\mathcal{S}(L, m)` (`lsscSet d L m`) verifying
the boundary, index, and scaling hypotheses in four intermediate statements of
*Adaptive Acceleration Without Strong Convexity Priors Or Restarts* (`arXiv:2506.13033v3`).

## Main declarations

- `Papers.arxiv_2506_13033.huberLoss`, `Papers.arxiv_2506_13033.huberQuadExample`,
  `Papers.arxiv_2506_13033.huberQuadExample_mem_lsscSet`: Huber-plus-quadratic objective in
  `lsscSet 1 8 1`.
- `Papers.arxiv_2506_13033.diagQuadExample`,
  `Papers.arxiv_2506_13033.diagQuadExample_mem_lsscSet`,
  `Papers.arxiv_2506_13033.hessianEigenvalues_diagQuadExample`: diagonal quadratic family in
  `lsscSet 2 b a` with ordered Hessian eigenvalues `a ≤ b` at `0`.
- `Papers.arxiv_2506_13033.huberQuadExample_lyapVNAG_product_counterexample`,
  `Papers.arxiv_2506_13033.counterexample_lyapVNAG_product_index`: witness in `lsscSet 1 8 1`
  for the shifted product index `i = T + 1` in `\eqref{ineq:sm-gc-Lyapacc-main}`.
- `Papers.arxiv_2506_13033.huberQuadExample_lyapVNAGt_adaptive_product_counterexample`,
  `Papers.arxiv_2506_13033.counterexample_lyapVNAGt_adaptive_product_index`: full NAG-free
  (`\label{alg:nag-free}`, `nagFreeAdaptiveState`, `m_0 = L_0 = 9`) witness in `lsscSet 1 8 1`
  for `\eqref{ineq:sm-gc-Lyapacc-main}` (`appendices/app_global_convergence.tex:2003-2011`).
- `Papers.arxiv_2506_13033.counterexample_companionMat_pos_eigenvalues`: witness in
  `lsscSet 2 2 1` for the `m_t = L` zero-eigenvalue boundary in `\label{la:cor:Gi-eig}`.
- `Papers.arxiv_2506_13033.counterexample_spectralRadius_le_gdRate`: witness in
  `lsscSet 2 (6 / 5) 1` for the `s ∈ (0, m)` regime in `\label{la:lem:rho-lt-1}`.
- `Papers.arxiv_2506_13033.counterexample_eigenvalue_separation_trajectory`,
  `Papers.arxiv_2506_13033.counterexample_eigenvalue_separation_strict_mode`: witnesses in
  `lsscSet 2 10 1` for the `L / \bar{L}` scaling factor and `\lambda_0 = m` mode in
  `\label{la:lem:Gi-eigenvalue-separation}`.

## Source correspondence and formalization notes

Provides `\mathcal{S}(L, m)` witnesses for `\label{thm:sm-gc-Lyapacc-main}`
(`appendices/app_global_convergence.tex:2003-2011`) and `\label{la:cor:Gi-eig}`
(`appendices/app_local_acceleration.tex:304-308`), `\label{la:lem:rho-lt-1}`
(`appendices/app_local_acceleration.tex:397-399`), and `\label{la:lem:Gi-eigenvalue-separation}`
(`appendices/app_local_acceleration.tex:542-544`); see `Papers/arxiv_2506_13033/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2506_13033

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped Gradient RealInnerProductSpace BigOperators

/-! ### Smoothness and Strong Convexity Helpers -/

private lemma eq_sqrt_of_sq {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 = y) : x = Real.sqrt y := by
  rw [← h, Real.sqrt_sq hx]

private lemma convexOn_univ_of_tangent_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} (g : E → E)
    (htan : ∀ x y : E, f x + ⟪g x, y - x⟫_ℝ ≤ f y) : ConvexOn ℝ univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    simp only [z]
    rw [show a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) =
        (a - a * (a + b)) • x + (b - b * (a + b)) • y by module, hab]; simp
  have hinner : a * ⟪g z, x - z⟫_ℝ + b * ⟪g z, y - z⟫_ℝ = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hcomb, inner_zero_right]
  have hax := mul_le_mul_of_nonneg_left (htan z x) ha
  have hby := mul_le_mul_of_nonneg_left (htan z y) hb
  simp only [smul_eq_mul]
  linarith [show (a + b) * f z = f z by rw [hab, one_mul]]

private lemma hasGradientAt_of_quad_sandwich {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L m : ℝ} (hL : 0 < L) (hm : 0 ≤ m) {f : E → ℝ}
    {g : E → E} (hlow : ∀ x y : E, f x + ⟪g x, y - x⟫_ℝ + m / 2 * ‖y - x‖ ^ 2 ≤ f y)
    (hhigh : ∀ x y : E, f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) (x : E) :
    HasGradientAt f (g x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds x (div_pos hc hL)] with y hy
  have hdist : ‖y - x‖ < c / L := by simpa [dist_eq_norm] using hy
  have hnn : 0 ≤ f y - f x - ⟪g x, y - x⟫_ℝ := by
    linarith [hlow x y, show 0 ≤ m / 2 * ‖y - x‖ ^ 2 by positivity]
  have hub : f y - f x - ⟪g x, y - x⟫_ℝ ≤ c * ‖y - x‖ := by
    have hmul : ‖y - x‖ * L ≤ c := le_of_lt ((lt_div_iff₀ hL).mp hdist)
    nlinarith [hhigh x y, norm_nonneg (y - x)]
  simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hub

/-! ### Smooth Strongly Convex Huber-Plus-Quadratic Carrier (`lsscSet 1 8 1`) -/

/-- Unit-threshold Huber function `h(u) = u^2 / 2` for `|u| ≤ 1` and `|u| - 1 / 2` otherwise. -/
def huberLoss (u : ℝ) : ℝ := if |u| ≤ 1 then u ^ 2 / 2 else |u| - 1 / 2

theorem huberLoss_def (u : ℝ) :
    huberLoss u = if |u| ≤ 1 then u ^ 2 / 2 else |u| - 1 / 2 := by rfl

private def clampUnit (u : ℝ) : ℝ := max (-1) (min 1 u)

private lemma huberLoss_piece (u : ℝ) :
    (u < -1 ∧ huberLoss u = -u - 1 / 2 ∧ clampUnit u = -1) ∨
      (-1 ≤ u ∧ u ≤ 1 ∧ huberLoss u = u ^ 2 / 2 ∧ clampUnit u = u) ∨
      (1 < u ∧ huberLoss u = u - 1 / 2 ∧ clampUnit u = 1) := by
  rcases lt_or_ge u (-1) with hlt | hge
  · have hnot : ¬ |u| ≤ 1 := fun h ↦ by linarith [(abs_le.mp h).1]
    refine Or.inl ⟨hlt, ?_, by simp [clampUnit, min_eq_right (by linarith : u ≤ 1), hlt.le]⟩
    rw [huberLoss_def]; simp only [hnot, ↓reduceIte]; rw [abs_of_neg (by linarith : u < 0)]
  · rcases le_or_gt u 1 with hle | hgt
    · have habs : |u| ≤ 1 := abs_le.mpr ⟨hge, hle⟩
      exact Or.inr (Or.inl ⟨hge, hle, by rw [huberLoss_def]; simp only [habs, ↓reduceIte],
        by simp [clampUnit, min_eq_right hle, max_eq_right hge]⟩)
    · have hnot : ¬ |u| ≤ 1 := fun h ↦ by linarith [(abs_le.mp h).2]
      refine Or.inr (Or.inr ⟨hgt, ?_, by simp [clampUnit, min_eq_left hgt.le]⟩)
      rw [huberLoss_def]; simp only [hnot, ↓reduceIte]; rw [abs_of_pos (by linarith : 0 < u)]

private lemma huberLoss_sub_bounds (u v : ℝ) :
    0 ≤ huberLoss v - huberLoss u - clampUnit u * (v - u) ∧
      huberLoss v - huberLoss u - clampUnit u * (v - u) ≤ 1 / 2 * (v - u) ^ 2 := by
  rcases huberLoss_piece u with ⟨hu, hfu, hcu⟩ | ⟨hu1, hu2, hfu, hcu⟩ | ⟨hu, hfu, hcu⟩ <;>
    rcases huberLoss_piece v with ⟨hv, hfv, _⟩ | ⟨hv1, hv2, hfv, _⟩ | ⟨hv, hfv, _⟩ <;>
    rw [hfu, hfv, hcu] <;> constructor <;>
    nlinarith [sq_nonneg (v - u), sq_nonneg (v - 1), sq_nonneg (v + 1)]

/-- One-dimensional Huber-plus-quadratic objective
`f(x) = (1 / 2) x_0^2 + 7 h(x_0)` on `EuclideanSpace ℝ (Fin 1)`, belonging to `lsscSet 1 8 1`. -/
def huberQuadExample (x : EuclideanSpace ℝ (Fin 1)) : ℝ := 1 / 2 * (x 0) ^ 2 + 7 * huberLoss (x 0)

theorem huberQuadExample_def (x : EuclideanSpace ℝ (Fin 1)) :
    huberQuadExample x = 1 / 2 * (x 0) ^ 2 + 7 * huberLoss (x 0) := by rfl

@[simp, grind =]
theorem huberQuadExample_apply (x : EuclideanSpace ℝ (Fin 1)) :
    huberQuadExample x = 1 / 2 * (x 0) ^ 2 + 7 * huberLoss (x 0) := by rfl

private lemma euclidean_fin1_norm_sq (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [sq]

private lemma huberQuadExample_quad_sandwich (x y : EuclideanSpace ℝ (Fin 1)) :
    let g := EuclideanSpace.single (0 : Fin 1) (x 0 + 7 * clampUnit (x 0))
    huberQuadExample x + ⟪g, y - x⟫_ℝ + 1 / 2 * ‖y - x‖ ^ 2 ≤ huberQuadExample y ∧
      huberQuadExample y ≤ huberQuadExample x + ⟪g, y - x⟫_ℝ + 8 / 2 * ‖y - x‖ ^ 2 := by
  intro g
  obtain ⟨hlow, hhigh⟩ := huberLoss_sub_bounds (x 0) (y 0)
  have hnorm : ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 := euclidean_fin1_norm_sq (y - x)
  have hin : ⟪g, y - x⟫_ℝ = (x 0 + 7 * clampUnit (x 0)) * (y 0 - x 0) := by
    rw [PiLp.inner_apply]; simp [g, mul_comm]
  rw [hnorm, hin, huberQuadExample_apply, huberQuadExample_apply]
  constructor <;> nlinarith

private lemma hasGradientAt_huberQuadExample (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt huberQuadExample
      (EuclideanSpace.single 0 (x 0 + 7 * clampUnit (x 0))) x :=
  hasGradientAt_of_quad_sandwich (L := 8) (m := 1) (by norm_num) (by norm_num)
    (fun a b ↦ (huberQuadExample_quad_sandwich a b).1)
    (fun a b ↦ (huberQuadExample_quad_sandwich a b).2) x

private lemma grad_huberQuadExample (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ huberQuadExample x = EuclideanSpace.single 0 (x 0 + 7 * clampUnit (x 0)) :=
  (hasGradientAt_huberQuadExample x).gradient

/-- `huberQuadExample` is `8`-Lipschitz-smooth and `1`-strongly convex (`\mathcal{S}(8, 1)`). -/
theorem isSmoothStronglyConvex_huberQuadExample :
    IsSmoothStronglyConvex 8 1 huberQuadExample := by
  have hlow : ∀ x y, huberQuadExample x + ⟪∇ huberQuadExample x, y - x⟫_ℝ +
      1 / 2 * ‖y - x‖ ^ 2 ≤ huberQuadExample y := fun x y ↦ by
    rw [grad_huberQuadExample]; exact (huberQuadExample_quad_sandwich x y).1
  have hhigh : ∀ x y, huberQuadExample y ≤ huberQuadExample x +
      ⟪∇ huberQuadExample x, y - x⟫_ℝ + 8 / 2 * ‖y - x‖ ^ 2 := fun x y ↦ by
    rw [grad_huberQuadExample]; exact (huberQuadExample_quad_sandwich x y).2
  rw [isSmoothStronglyConvex_iff]
  refine ⟨by norm_num, by norm_num, fun x ↦ (hasGradientAt_huberQuadExample x).differentiableAt,
    convexOn_univ_of_tangent_le (fun x ↦ ∇ huberQuadExample x) fun x y ↦ ?_, hhigh, hlow⟩
  linarith [hlow x y, show 0 ≤ 1 / 2 * ‖y - x‖ ^ 2 by positivity]

/-- Membership of `huberQuadExample` in `lsscSet 1 8 1`. -/
theorem huberQuadExample_mem_lsscSet : huberQuadExample ∈ lsscSet 1 8 1 :=
  mem_lsscSet_iff.mpr isSmoothStronglyConvex_huberQuadExample

private lemma minimizer_huberQuadExample : minimizer huberQuadExample = 0 := by
  symm
  rw [isSmoothStronglyConvex_huberQuadExample.eq_minimizer_iff_gradient_eq_zero,
    grad_huberQuadExample]
  ext i; fin_cases i; simp [clampUnit]

private lemma single0_ne {a b : ℝ} (hne : a ≠ b) :
    (EuclideanSpace.single 0 a : EuclideanSpace ℝ (Fin 1)) ≠ EuclideanSpace.single 0 b :=
  fun hEq ↦ hne (by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hEq)

private lemma grad_huberQuadExample_of_one_le {c : ℝ} (hc : 1 ≤ c) :
    ∇ huberQuadExample (EuclideanSpace.single 0 c) = EuclideanSpace.single 0 (c + 7) := by
  rw [grad_huberQuadExample]; congr 1
  have h0 : (EuclideanSpace.single (0 : Fin 1) c : EuclideanSpace ℝ (Fin 1)) 0 = c := by simp
  rw [h0]; simp [clampUnit, min_eq_left hc]

private lemma effectiveCurvature_huberQuadExample_of_one_le {a b : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hne : a ≠ b) :
    effectiveCurvature huberQuadExample
      (EuclideanSpace.single 0 a) (EuclideanSpace.single 0 b) = 1 := by
  have hsub (u v : ℝ) : (EuclideanSpace.single 0 u : EuclideanSpace ℝ (Fin 1)) -
      EuclideanSpace.single 0 v = EuclideanSpace.single 0 (u - v) := by ext i; fin_cases i; simp
  rw [effectiveCurvature_def, grad_huberQuadExample_of_one_le ha,
    grad_huberQuadExample_of_one_le hb, hsub, hsub, add_sub_add_right_eq_sub,
    div_self (norm_ne_zero_iff.mpr (by simpa [← hsub, sub_ne_zero] using single0_ne hne))]

/-! ### Two-Dimensional Diagonal Quadratic Carrier (`lsscSet 2 b a`) -/

/-- Two-dimensional diagonal quadratic objective
`f(x) = (a / 2) x_0^2 + (b / 2) x_1^2` on `EuclideanSpace ℝ (Fin 2)`. -/
def diagQuadExample (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a / 2 * (x 0) ^ 2 + b / 2 * (x 1) ^ 2

theorem diagQuadExample_def (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diagQuadExample a b x = a / 2 * (x 0) ^ 2 + b / 2 * (x 1) ^ 2 := by rfl

@[simp, grind =]
theorem diagQuadExample_apply (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diagQuadExample a b x = a / 2 * (x 0) ^ 2 + b / 2 * (x 1) ^ 2 := by rfl

private def diagLinOp (a b : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  a • (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
    b • (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 1 (1 : ℝ))

private lemma diagLinOp_apply_zero (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diagLinOp a b x 0 = a * x 0 := by simp [diagLinOp]

private lemma diagLinOp_apply_one (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diagLinOp a b x 1 = b * x 1 := by simp [diagLinOp]

private lemma euclidean_fin2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]

private lemma diagQuadExample_quad_sandwich {a b : ℝ} (hab : a ≤ b)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    diagQuadExample a b x + ⟪diagLinOp a b x, y - x⟫_ℝ + a / 2 * ‖y - x‖ ^ 2 ≤
        diagQuadExample a b y ∧
      diagQuadExample a b y ≤
        diagQuadExample a b x + ⟪diagLinOp a b x, y - x⟫_ℝ + b / 2 * ‖y - x‖ ^ 2 := by
  have hnorm : ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := euclidean_fin2_norm_sq (y - x)
  have hin : ⟪diagLinOp a b x, y - x⟫_ℝ = a * x 0 * (y 0 - x 0) + b * x 1 * (y 1 - x 1) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, diagLinOp_apply_zero, diagLinOp_apply_one]; simp; ring
  rw [hnorm, hin, diagQuadExample_apply, diagQuadExample_apply]; constructor <;> nlinarith

private lemma hasGradientAt_diagQuadExample {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (diagQuadExample a b) (diagLinOp a b x) x :=
  hasGradientAt_of_quad_sandwich (ha.trans_le hab) ha.le
    (fun u v ↦ (diagQuadExample_quad_sandwich hab u v).1)
    (fun u v ↦ (diagQuadExample_quad_sandwich hab u v).2) x

private lemma grad_diagQuadExample_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∇ (diagQuadExample a b) = diagLinOp a b := by
  ext x i; exact congr_arg (fun v ↦ v i) (hasGradientAt_diagQuadExample ha hab x).gradient

private lemma hessianOp_diagQuadExample {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (x : EuclideanSpace ℝ (Fin 2)) : hessianOp (diagQuadExample a b) x = diagLinOp a b := by
  rw [hessianOp_def, grad_diagQuadExample_eq ha hab]; exact (diagLinOp a b).fderiv

/-- For `0 < a ≤ b`, `diagQuadExample a b` belongs to `\mathcal{S}(b, a)`. -/
theorem isSmoothStronglyConvex_diagQuadExample {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IsSmoothStronglyConvex b a (diagQuadExample a b) := by
  have hlow : ∀ x y, diagQuadExample a b x + ⟪∇ (diagQuadExample a b) x, y - x⟫_ℝ +
      a / 2 * ‖y - x‖ ^ 2 ≤ diagQuadExample a b y := fun x y ↦ by
    rw [grad_diagQuadExample_eq ha hab]; exact (diagQuadExample_quad_sandwich hab x y).1
  have hhigh : ∀ x y, diagQuadExample a b y ≤ diagQuadExample a b x +
      ⟪∇ (diagQuadExample a b) x, y - x⟫_ℝ + b / 2 * ‖y - x‖ ^ 2 := fun x y ↦ by
    rw [grad_diagQuadExample_eq ha hab]; exact (diagQuadExample_quad_sandwich hab x y).2
  rw [isSmoothStronglyConvex_iff]
  refine ⟨ha.trans_le hab, ha, fun x ↦ (hasGradientAt_diagQuadExample ha hab x).differentiableAt,
    convexOn_univ_of_tangent_le (fun x ↦ ∇ (diagQuadExample a b) x) fun x y ↦ ?_, hhigh, hlow⟩
  linarith [hlow x y, show 0 ≤ a / 2 * ‖y - x‖ ^ 2 by positivity]

/-- Membership of `diagQuadExample a b` in `lsscSet 2 b a` for `0 < a ≤ b`. -/
theorem diagQuadExample_mem_lsscSet {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    diagQuadExample a b ∈ lsscSet 2 b a :=
  mem_lsscSet_iff.mpr (isSmoothStronglyConvex_diagQuadExample ha hab)

private lemma minimizer_diagQuadExample {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    minimizer (diagQuadExample a b) = 0 := by
  symm
  rw [(isSmoothStronglyConvex_diagQuadExample ha hab).eq_minimizer_iff_gradient_eq_zero,
    grad_diagQuadExample_eq ha hab]; simp

private lemma hasLocallyLipschitzHessianAt_diagQuadExample {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (xStar : EuclideanSpace ℝ (Fin 2)) :
    HasLocallyLipschitzHessianAt (diagQuadExample a b) xStar := by
  rw [hasLocallyLipschitzHessianAt_iff]
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x _ ↦ ⟨?_, ?_⟩⟩
  · rw [grad_diagQuadExample_eq ha hab]; exact (diagLinOp a b).differentiableAt
  · rw [hessianOp_diagQuadExample ha hab, hessianOp_diagQuadExample ha hab, sub_self, norm_zero]
    exact mul_nonneg zero_le_one (norm_nonneg _)

/-- For `0 < a ≤ b`, the ordered Hessian eigenvalues of `diagQuadExample a b` at `0` are `a` and
`b`. -/
theorem hessianEigenvalues_diagQuadExample {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    hessianEigenvalues (diagQuadExample a b) 0 0 = a ∧
      hessianEigenvalues (diagQuadExample a b) 0 1 = b := by
  set f := diagQuadExample a b
  have hf := isSmoothStronglyConvex_diagQuadExample ha hab
  have hgrad : DifferentiableAt ℝ (∇ f) 0 := by
    rw [grad_diagQuadExample_eq ha hab]; exact (diagLinOp a b).differentiableAt
  have hSym := isSymmetric_hessianOp hf.differentiable hgrad
  have hmem0 := hf.hessianEigenvalues_mem_Icc hgrad 0
  have hmem1 := hf.hessianEigenvalues_mem_Icc hgrad 1
  have hmono := monotone_hessianEigenvalues hSym (by decide : (0 : Fin 2) ≤ 1)
  have heig {v : EuclideanSpace ℝ (Fin 2)} {c : ℝ} (hv : hessianOp f 0 v = c • v) (i : Fin 2) :
      (hessianEigenvalues f 0 i - c) * eigenCoord f 0 v i = 0 := by
    have h1 := eigenCoord_hessianOp hSym v i
    rw [hv, eigenCoord_eq_inner, inner_smul_right, ← eigenCoord_eq_inner] at h1; linarith
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he0 : hessianOp f 0 e0 = a • e0 := by
    rw [hessianOp_diagQuadExample ha hab]
    ext i; fin_cases i <;> simp [e0, diagLinOp_apply_zero, diagLinOp_apply_one]
  have he1 : hessianOp f 0 e1 = b • e1 := by
    rw [hessianOp_diagQuadExample ha hab]
    ext i; fin_cases i <;> simp [e1, diagLinOp_apply_zero, diagLinOp_apply_one]
  constructor
  · by_contra hne0
    have hgt0 : a < hessianEigenvalues f 0 0 := lt_of_le_of_ne hmem0.1 (Ne.symm hne0)
    have hc0 := (mul_eq_zero.mp (heig he0 0)).resolve_left (sub_ne_zero.mpr hgt0.ne')
    have hc1 := (mul_eq_zero.mp (heig he0 1)).resolve_left
      (sub_ne_zero.mpr (hgt0.trans_le hmono).ne')
    have hsum := sum_eigenCoord_sq_eq_norm_sq f 0 e0
    rw [Fin.sum_univ_two, hc0, hc1, euclidean_fin2_norm_sq] at hsum; simp [e0] at hsum
  · by_contra hne1
    have hlt1 : hessianEigenvalues f 0 1 < b := lt_of_le_of_ne hmem1.2 hne1
    have hc0 := (mul_eq_zero.mp (heig he1 0)).resolve_left
      (sub_ne_zero.mpr (hmono.trans_lt hlt1).ne)
    have hc1 := (mul_eq_zero.mp (heig he1 1)).resolve_left (sub_ne_zero.mpr hlt1.ne)
    have hsum := sum_eigenCoord_sq_eq_norm_sq f 0 e1
    rw [Fin.sum_univ_two, hc0, hc1, euclidean_fin2_norm_sq] at hsum; simp [e1] at hsum

/-! ### 1. Product Lower-Index Witness for `\label{thm:sm-gc-Lyapacc-main}` -/

private lemma huberQuadExample_single_of_one_le {c : ℝ} (hc : 1 ≤ c) :
    huberQuadExample (EuclideanSpace.single 0 c) = 1 / 2 * c ^ 2 + 7 * (c - 1 / 2) := by
  rw [huberQuadExample_apply, huberLoss_def]
  have h0 : (EuclideanSpace.single (0 : Fin 1) c : EuclideanSpace ℝ (Fin 1)) 0 = c := by simp
  rw [h0]
  rcases eq_or_lt_of_le hc with rfl | hgt
  · norm_num
  · have hnot : ¬ |c| ≤ 1 := fun h ↦ by linarith [(abs_le.mp h).2]
    simp only [hnot, ↓reduceIte]; rw [abs_of_pos (by linarith : 0 < c)]

private lemma nagFree_huber_step {x₀ : EuclideanSpace ℝ (Fin 1)} {m₀ : ℝ} {k : ℕ}
    {a b yN xN : ℝ} (ha : 1 ≤ a)
    (hx : nagFreeX huberQuadExample 9 x₀ m₀ k = EuclideanSpace.single 0 a)
    (hy : nagFreeY huberQuadExample 9 x₀ m₀ k = EuclideanSpace.single 0 b)
    (hm : nagFreeM huberQuadExample 9 x₀ m₀ k = 1)
    (hyEq : a - (a + 7) / 9 = yN) (hxEq : yN + 1 / 2 * (yN - b) = xN)
    (hxNext : 1 ≤ xN) (hne : xN ≠ a) :
    nagFreeY huberQuadExample 9 x₀ m₀ (k + 1) = EuclideanSpace.single 0 yN ∧
      nagFreeX huberQuadExample 9 x₀ m₀ (k + 1) = EuclideanSpace.single 0 xN ∧
      nagFreeM huberQuadExample 9 x₀ m₀ (k + 1) = 1 := by
  have hbeta : nagFreeMomentum 9 1 = 1 / 2 := by
    rw [nagFreeMomentum_def, ← eq_sqrt_of_sq (by norm_num) (by norm_num : (3 : ℝ) ^ 2 = 9),
      Real.sqrt_one]; norm_num
  have hyStep : nagFreeY huberQuadExample 9 x₀ m₀ (k + 1) = EuclideanSpace.single 0 yN := by
    rw [nagFreeY_succ, hx, nagFreeDescentStep_apply, grad_huberQuadExample_of_one_le ha]
    ext i; fin_cases i; simp [← hyEq]; ring
  have hxStep : nagFreeX huberQuadExample 9 x₀ m₀ (k + 1) = EuclideanSpace.single 0 xN := by
    rw [nagFreeX_succ, hm, hyStep, hy, nagFreeExtrapStep_apply, hbeta]
    ext i; fin_cases i; simp [← hxEq]
  have hx_ne : nagFreeX huberQuadExample 9 x₀ m₀ (k + 1) ≠
      nagFreeX huberQuadExample 9 x₀ m₀ k := by rw [hxStep, hx]; exact single0_ne hne
  refine ⟨hyStep, hxStep, ?_⟩
  rw [nagFreeM_succ_of_ne _ 9 x₀ m₀ hx_ne, hm, hxStep, hx,
    effectiveCurvature_huberQuadExample_of_one_le hxNext ha hne, min_self]

/-- On `huberQuadExample ∈ lsscSet 1 8 1` with `\bar{L} = 9 > L = 8`, `x₀ = 20`, initial secant
probe `yProbe = 21 ≠ x₀` (`m₀ = c(x₀, yProbe) = 1 = m`), and `T = 1 < 2 = t`, unmodified
`nagFreeState` satisfies `m_T = 1 ≤ m`, `f(y_{t+1}) - f(x^\star) = 100`, and
`V^{\mathrm{ACC}}_T(s_T) = 641 / 2`: since `m_0 = m_1 = m_2 = 1`, `q_t = q_T = q_{T-1} = 9`, and the
unshifted product `\prod_{i=T}^{t+1}` in `\eqref{ineq:sm-gc-Lyapacc-main}`
(`appendices/app_global_convergence.tex:2003-2011`) equals `2564 / 27 < 100`, whereas the shifted
product `\prod_{i=T+1}^{t+1}` equals `1282 / 9 ≥ 100`. -/
theorem huberQuadExample_lyapVNAG_product_counterexample :
    let L : ℝ := 8; let m : ℝ := 1; let LBar : ℝ := 9; let f := huberQuadExample
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 20
    let yProbe : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 21
    let m₀ := effectiveCurvature f x₀ yProbe
    let x := nagFreeX f LBar x₀ m₀; let y := nagFreeY f LBar x₀ m₀
    let mEst := nagFreeM f LBar x₀ m₀; let T : ℕ := 1; let t : ℕ := 2
    let hatDelta : ℕ → ℝ := fun i ↦
      if i = 0 then rateIncr (Real.sqrt (LBar / mEst 0))
      else rateIncr (Real.sqrt (LBar / mEst (i - 1)))
    let mPrev := if T = 0 then mEst 0 else mEst (T - 1)
    let wT := x T + Real.sqrt (LBar / mPrev) • (x T - y T)
    let lyapVT := f (y T) - f (minimizer f) + mPrev / 2 * ‖wT - minimizer f‖ ^ 2
    f ∈ lsscSet 1 L m ∧ L < LBar ∧ x₀ ≠ yProbe ∧ m₀ ∈ Icc m L ∧ mEst T ≤ m ∧
      ((LBar / mEst t) ^ 2 / (LBar / mEst (T - 1)) ^ 2) *
          (∏ i ∈ Finset.Icc T (t + 1), (1 + hatDelta i)⁻¹) * lyapVT <
        f (y (t + 1)) - f (minimizer f) ∧
      f (y (t + 1)) - f (minimizer f) ≤
        ((LBar / mEst t) ^ 2 / (LBar / mEst (T - 1)) ^ 2) *
          (∏ i ∈ Finset.Icc (T + 1) (t + 1), (1 + hatDelta i)⁻¹) * lyapVT := by
  intro L m LBar f x₀ yProbe m₀ x y mEst T t hatDelta mPrev wT lyapVT
  have hsqrt9 : Real.sqrt 9 = 3 :=
    (eq_sqrt_of_sq (by norm_num) (by norm_num : (3 : ℝ) ^ 2 = 9)).symm
  have hm0 : m₀ = 1 :=
    effectiveCurvature_huberQuadExample_of_one_le (by norm_num) (by norm_num) (by norm_num)
  have hmEst0 : mEst 0 = 1 := by dsimp [mEst]; rw [nagFreeM_zero]; exact hm0
  obtain ⟨hy1, hx1, hm1⟩ := nagFree_huber_step (x₀ := x₀) (m₀ := m₀) (k := 0)
    (a := 20) (b := 20) (yN := 17) (xN := 31 / 2) (by norm_num) (nagFreeX_zero _ _ _ _)
    (nagFreeY_zero _ _ _ _) hmEst0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hy2, hx2, hm2⟩ := nagFree_huber_step (x₀ := x₀) (m₀ := m₀) (k := 1)
    (a := 31 / 2) (b := 17) (yN := 13) (xN := 11) (by norm_num) hx1 hy1 hm1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hy3, _, _⟩ := nagFree_huber_step (x₀ := x₀) (m₀ := m₀) (k := 2)
    (a := 11) (b := 13) (yN := 9) (xN := 7) (by norm_num) hx2 hy2 hm2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf0 : f (minimizer f) = 0 := by
    dsimp [f]; rw [minimizer_huberQuadExample, huberQuadExample_apply, huberLoss_def]; simp
  have hfy1 : f (y 1) = 260 := by
    dsimp [f]; rw [show y 1 = _ from hy1, huberQuadExample_single_of_one_le (by norm_num)]; norm_num
  have hfy3 : f (y 3) = 100 := by
    dsimp [f]; rw [show y 3 = _ from hy3, huberQuadExample_single_of_one_le (by norm_num)]; norm_num
  have hwT : wT = EuclideanSpace.single 0 11 := by
    dsimp [wT, T]
    rw [show mPrev = 1 from hmEst0, show (LBar / 1 : ℝ) = 9 by norm_num [LBar], hsqrt9,
      show x 1 = _ from hx1, show y 1 = _ from hy1]; ext i; fin_cases i; simp; norm_num
  have hlyapVT : lyapVT = 641 / 2 := by
    dsimp [lyapVT, T]
    rw [hfy1, hf0, show mPrev = 1 from hmEst0, hwT, show minimizer f = 0 from
      minimizer_huberQuadExample, sub_zero, euclidean_fin1_norm_sq]; simp; norm_num
  have hhd : hatDelta 1 = 1 / 2 ∧ hatDelta 2 = 1 / 2 ∧ hatDelta 3 = 1 / 2 := by
    dsimp [hatDelta, LBar]
    rw [hmEst0, show mEst 1 = 1 from hm1, show mEst 2 = 1 from hm2, div_one, hsqrt9,
      rateIncr_apply]; norm_num
  have hprod_unshifted : (∏ i ∈ Finset.Icc T (t + 1), (1 + hatDelta i)⁻¹) = 8 / 27 := by
    rw [show Finset.Icc T (t + 1) = {1, 2, 3} by decide]; simp [hhd.1, hhd.2.1, hhd.2.2]; norm_num
  have hprod_shifted : (∏ i ∈ Finset.Icc (T + 1) (t + 1), (1 + hatDelta i)⁻¹) = 4 / 9 := by
    rw [show Finset.Icc (T + 1) (t + 1) = {2, 3} by decide]; simp [hhd.2.1, hhd.2.2]; norm_num
  refine ⟨huberQuadExample_mem_lsscSet, by norm_num [L, LBar], single0_ne (by norm_num),
    by rw [hm0]; simp [m, L], by dsimp [T, mEst]; rw [hm1], ?_, ?_⟩
  · rw [hprod_unshifted, hlyapVT, show y (t + 1) = y 3 from rfl, hfy3, hf0]
    dsimp [T, t, LBar, mEst]; rw [hm2, nagFreeM_zero, hm0]; norm_num
  · rw [hprod_shifted, hlyapVT, show y (t + 1) = y 3 from rfl, hfy3, hf0]
    dsimp [T, t, LBar, mEst]; rw [hm2, nagFreeM_zero, hm0]; norm_num

/-- Existential counterexample to the unshifted `\prod_{i=T}^{t+1}` form of
`\eqref{ineq:sm-gc-Lyapacc-main}` (`appendices/app_global_convergence.tex:2003-2011`) on
`lsscSet 1 L m`. -/
theorem counterexample_lyapVNAG_product_index :
    ∃ (L m LBar : ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (x₀ yProbe : EuclideanSpace ℝ (Fin 1)) (T t : ℕ),
      f ∈ lsscSet 1 L m ∧ L < LBar ∧ x₀ ≠ yProbe ∧ 1 ≤ T ∧ T < t ∧
      let m₀ := effectiveCurvature f x₀ yProbe; let mEst := nagFreeM f LBar x₀ m₀
      let x := nagFreeX f LBar x₀ m₀; let y := nagFreeY f LBar x₀ m₀
      let hatDelta : ℕ → ℝ := fun i ↦
        if i = 0 then rateIncr (Real.sqrt (LBar / mEst 0))
        else rateIncr (Real.sqrt (LBar / mEst (i - 1)))
      let mPrev := if T = 0 then mEst 0 else mEst (T - 1)
      let wT := x T + Real.sqrt (LBar / mPrev) • (x T - y T)
      let lyapVT := f (y T) - f (minimizer f) + mPrev / 2 * ‖wT - minimizer f‖ ^ 2
      mEst T ≤ m ∧
      ((LBar / mEst t) ^ 2 / (LBar / mEst (T - 1)) ^ 2) *
          (∏ i ∈ Finset.Icc T (t + 1), (1 + hatDelta i)⁻¹) * lyapVT <
        f (y (t + 1)) - f (minimizer f) := by
  obtain ⟨hmem, hL, hne, _, hmT, hlt, _⟩ := huberQuadExample_lyapVNAG_product_counterexample
  exact ⟨8, 1, 9, huberQuadExample, EuclideanSpace.single 0 20, EuclideanSpace.single 0 21,
    1, 2, hmem, hL, hne, le_rfl, by norm_num, hmT, hlt⟩

private lemma nagFreeAdaptive_huber_step {x₀ : EuclideanSpace ℝ (Fin 1)} {k : ℕ}
    {a b yN xN : ℝ} (ha : 1 ≤ a)
    (hx : nagFreeAdaptiveX huberQuadExample 2 2 x₀ 9 k = EuclideanSpace.single 0 a)
    (hy : nagFreeAdaptiveY huberQuadExample 2 2 x₀ 9 k = EuclideanSpace.single 0 b)
    (hL : nagFreeAdaptiveL huberQuadExample 2 2 x₀ 9 k = 9)
    (hm : nagFreeAdaptiveM huberQuadExample 2 2 x₀ 9 k = 1)
    (hyEq : a - (a + 7) / 9 = yN) (hxEq : yN + 1 / 2 * (yN - b) = xN)
    (hxNext : 1 ≤ xN) (hne : xN ≠ a) :
    nagFreeAdaptiveLCur huberQuadExample 2 2 x₀ 9 k = 9 ∧
      nagFreeAdaptiveY huberQuadExample 2 2 x₀ 9 (k + 1) = EuclideanSpace.single 0 yN ∧
      nagFreeAdaptiveX huberQuadExample 2 2 x₀ 9 (k + 1) = EuclideanSpace.single 0 xN ∧
      nagFreeAdaptiveL huberQuadExample 2 2 x₀ 9 (k + 1) = 9 ∧
      nagFreeAdaptiveM huberQuadExample 2 2 x₀ 9 (k + 1) = 1 := by
  have hbeta : nagFreeMomentum 9 1 = 1 / 2 := by
    rw [nagFreeMomentum_def, ← eq_sqrt_of_sq (by norm_num) (by norm_num : (3 : ℝ) ^ 2 = 9),
      Real.sqrt_one]; norm_num
  have hLCur : nagFreeAdaptiveLCur huberQuadExample 2 2 x₀ 9 k = 9 := by
    rw [nagFreeAdaptiveLCur_def, hL]
    exact isSmoothStronglyConvex_huberQuadExample.backtrackLipWith_eq_self 2 _ (by norm_num)
  have hyStep : nagFreeAdaptiveY huberQuadExample 2 2 x₀ 9 (k + 1) =
      EuclideanSpace.single 0 yN := by
    rw [nagFreeAdaptiveY_succ, hLCur, hx, nagFreeDescentStep_apply,
      grad_huberQuadExample_of_one_le ha]
    ext i; fin_cases i; simp [← hyEq]; ring
  have hxStep : nagFreeAdaptiveX huberQuadExample 2 2 x₀ 9 (k + 1) =
      EuclideanSpace.single 0 xN := by
    rw [nagFreeAdaptiveX_succ, hLCur, hm, hyStep, hy, nagFreeExtrapStep_apply, hbeta]
    ext i; fin_cases i; simp [← hxEq]
  have hLNext : nagFreeAdaptiveL huberQuadExample 2 2 x₀ 9 (k + 1) = 9 := by
    rw [nagFreeAdaptiveL_succ, hLCur]
  have hx_ne : nagFreeAdaptiveX huberQuadExample 2 2 x₀ 9 (k + 1) ≠
      nagFreeAdaptiveX huberQuadExample 2 2 x₀ 9 k := by
    rw [hxStep, hx]; exact single0_ne hne
  refine ⟨hLCur, hyStep, hxStep, hLNext, ?_⟩
  classical
  rw [nagFreeAdaptiveM_succ_of_ne _ 2 2 x₀ 9 hx_ne, hm, hxStep, hx,
    effectiveCurvature_huberQuadExample_of_one_le hxNext ha hne]
  simp

/-- On `huberQuadExample ∈ lsscSet 1 8 1` with `L₀ = 9 > L = 8`, `\gamma = 2`, `\gamma_L = 2`,
`x₀ = 20`, full NAG-free (`\label{alg:nag-free}`, `nagFreeAdaptiveState`, `m_0 = L_0 = 9`) gives
`m_1 = m_2 = m_3 = 1`,
`L^{\mathrm{cur}}_1 = L^{\mathrm{cur}}_2 = L^{\mathrm{cur}}_3 = 9` (`q_1 = q_2 = q_3 = 9`), and
`V^{\mathrm{ACC}}_2(s_2) = 4321 / 18` at `N = 2 < 3 = t`: the unshifted product
`\prod_{i=N}^{t+1}` in `\eqref{ineq:sm-gc-Lyapacc-main}`
(`appendices/app_global_convergence.tex:2003-2011`) gives `17284 / 243 < 5924 / 81 = f(y_4) -
f(x^\star)` (with no zero denominators since `q_1 = 9 > 1`), whereas the shifted product
`\prod_{i=N+1}^{t+1}` gives `8642 / 81 ≥ 5924 / 81`. -/
theorem huberQuadExample_lyapVNAGt_adaptive_product_counterexample :
    let L : ℝ := 8; let m : ℝ := 1; let γ : ℝ := 2; let γL : ℝ := 2; let L₀ : ℝ := 9
    let f := huberQuadExample; let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 20
    let x := nagFreeAdaptiveX f γ γL x₀ L₀; let y := nagFreeAdaptiveY f γ γL x₀ L₀
    let LCur := nagFreeAdaptiveLCur f γ γL x₀ L₀; let mEst := nagFreeAdaptiveM f γ γL x₀ L₀
    let N : ℕ := 2; let t : ℕ := 3
    let hatDelta : ℕ → ℝ := fun i ↦
      if i = 0 then rateIncr (Real.sqrt (LCur 0 / mEst 0))
      else rateIncr (Real.sqrt (LCur (i - 1) / mEst (i - 1)))
    let mPrev := if N = 0 then mEst 0 else mEst (N - 1)
    let LPrev := if N = 0 then LCur 0 else LCur (N - 1)
    let wN := x N + Real.sqrt (LPrev / mPrev) • (x N - y N)
    let lyapVN := f (y N) - f (minimizer f) + mPrev / 2 * ‖wN - minimizer f‖ ^ 2
    f ∈ lsscSet 1 L m ∧ L < L₀ ∧ 1 < γ ∧ 1 < γL ∧ mEst N ≤ m ∧
      ((LCur t / mEst t) ^ 2 / (LCur N / mEst N) ^ 2) *
          (∏ i ∈ Finset.Icc N (t + 1), (1 + hatDelta i)⁻¹) * lyapVN <
        f (y (t + 1)) - f (minimizer f) ∧
      f (y (t + 1)) - f (minimizer f) ≤
        ((LCur t / mEst t) ^ 2 / (LPrev / mPrev) ^ 2) *
          (∏ i ∈ Finset.Icc (N + 1) (t + 1), (1 + hatDelta i)⁻¹) * lyapVN := by
  intro L m γ γL L₀ f x₀ x y LCur mEst N t hatDelta mPrev LPrev wN lyapVN
  have hsqrt9 : Real.sqrt 9 = 3 :=
    (eq_sqrt_of_sq (by norm_num) (by norm_num : (3 : ℝ) ^ 2 = 9)).symm
  have hLCur0 : LCur 0 = 9 := by
    dsimp [LCur]; rw [nagFreeAdaptiveLCur_def, nagFreeAdaptiveL_zero]
    exact isSmoothStronglyConvex_huberQuadExample.backtrackLipWith_eq_self 2 _ (by norm_num)
  have hy1 : y 1 = EuclideanSpace.single 0 17 := by
    dsimp [y]; rw [nagFreeAdaptiveY_succ, show nagFreeAdaptiveLCur f γ γL x₀ L₀ 0 = 9 from hLCur0,
      nagFreeAdaptiveX_zero, nagFreeDescentStep_apply,
        grad_huberQuadExample_of_one_le (by norm_num)]
    ext i; fin_cases i; simp [x₀]; norm_num
  have hx1 : x 1 = EuclideanSpace.single 0 17 := by
    dsimp [x]; rw [nagFreeAdaptiveX_succ, show nagFreeAdaptiveLCur f γ γL x₀ L₀ 0 = 9 from hLCur0,
      nagFreeAdaptiveM_zero, show nagFreeAdaptiveY f γ γL x₀ L₀ 1 = _ from hy1,
      nagFreeExtrapStep_apply, nagFreeMomentum_self, zero_smul, add_zero]
  have hL1 : nagFreeAdaptiveL f γ γL x₀ L₀ 1 = 9 := by
    rw [nagFreeAdaptiveL_succ]; exact hLCur0
  have hm1 : mEst 1 = 1 := by
    classical
    have hx_ne : x 1 ≠ x 0 := by
      dsimp [x]
      rw [show nagFreeAdaptiveX f γ γL x₀ L₀ 1 = _ from hx1, nagFreeAdaptiveX_zero]
      exact single0_ne (by norm_num)
    dsimp [mEst]
    rw [nagFreeAdaptiveM_succ_of_ne f γ γL x₀ L₀ hx_ne, nagFreeAdaptiveM_zero,
      show nagFreeAdaptiveX f γ γL x₀ L₀ 1 = _ from hx1, nagFreeAdaptiveX_zero,
      effectiveCurvature_huberQuadExample_of_one_le (by norm_num) (by norm_num) (by norm_num)]
    norm_num [L₀, γ]
  obtain ⟨hLCur1, hy2, hx2, hL2, hm2⟩ := nagFreeAdaptive_huber_step (x₀ := x₀) (k := 1)
    (a := 17) (b := 17) (yN := 43 / 3) (xN := 13) (by norm_num) hx1 hy1 hL1 hm1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hLCur2, hy3, hx3, hL3, hm3⟩ := nagFreeAdaptive_huber_step (x₀ := x₀) (k := 2)
    (a := 13) (b := 43 / 3) (yN := 97 / 9) (xN := 9) (by norm_num) hx2 hy2 hL2 hm2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hLCur3, hy4, _, _, _⟩ := nagFreeAdaptive_huber_step (x₀ := x₀) (k := 3)
    (a := 9) (b := 97 / 9) (yN := 65 / 9) (xN := 49 / 9) (by norm_num) hx3 hy3 hL3 hm3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf0 : f (minimizer f) = 0 := by
    dsimp [f]; rw [minimizer_huberQuadExample, huberQuadExample_apply, huberLoss_def]; simp
  have hfy2 : f (y 2) = 1796 / 9 := by
    dsimp [f]; rw [show y 2 = _ from hy2, huberQuadExample_single_of_one_le (by norm_num)]; norm_num
  have hfy4 : f (y 4) = 5924 / 81 := by
    dsimp [f]; rw [show y 4 = _ from hy4, huberQuadExample_single_of_one_le (by norm_num)]; norm_num
  have hwN : wN = EuclideanSpace.single 0 9 := by
    dsimp [wN, N]
    rw [show mPrev = 1 from hm1, show LPrev = 9 from hLCur1, show (9 / 1 : ℝ) = 9 by norm_num,
      hsqrt9, show x 2 = _ from hx2, show y 2 = _ from hy2]
    ext i; fin_cases i; simp; norm_num
  have hlyapVN : lyapVN = 4321 / 18 := by
    dsimp [lyapVN, N]
    rw [hfy2, hf0, show mPrev = 1 from hm1, hwN,
      show minimizer f = 0 from minimizer_huberQuadExample, sub_zero, euclidean_fin1_norm_sq]
    simp; norm_num
  have hhd : hatDelta 2 = 1 / 2 ∧ hatDelta 3 = 1 / 2 ∧ hatDelta 4 = 1 / 2 := by
    dsimp [hatDelta]
    rw [show LCur 1 = 9 from hLCur1, show LCur 2 = 9 from hLCur2,
      show LCur 3 = 9 from hLCur3, show mEst 1 = 1 from hm1, show mEst 2 = 1 from hm2,
      show mEst 3 = 1 from hm3, div_one, hsqrt9, rateIncr_apply]
    norm_num
  have hprod_unshifted : (∏ i ∈ Finset.Icc N (t + 1), (1 + hatDelta i)⁻¹) = 8 / 27 := by
    rw [show Finset.Icc N (t + 1) = {2, 3, 4} by decide]; simp [hhd.1, hhd.2.1, hhd.2.2]; norm_num
  have hprod_shifted : (∏ i ∈ Finset.Icc (N + 1) (t + 1), (1 + hatDelta i)⁻¹) = 4 / 9 := by
    rw [show Finset.Icc (N + 1) (t + 1) = {3, 4} by decide]; simp [hhd.2.1, hhd.2.2]; norm_num
  refine ⟨huberQuadExample_mem_lsscSet, by norm_num [L, L₀], by norm_num [γ], by norm_num [γL],
    by dsimp [N, mEst]; rw [show nagFreeAdaptiveM f γ γL x₀ L₀ 2 = 1 from hm2], ?_, ?_⟩
  · rw [hprod_unshifted, hlyapVN, show y (t + 1) = y 4 from rfl, hfy4, hf0]
    dsimp [N, t, LCur, mEst]; rw [hLCur3, hLCur2, hm3, hm2]; norm_num
  · rw [hprod_shifted, hlyapVN, show y (t + 1) = y 4 from rfl, hfy4, hf0]
    dsimp [N, t, LPrev, mPrev, LCur, mEst]
    rw [hLCur3, hLCur1, hm3, show nagFreeAdaptiveM f γ γL x₀ L₀ 1 = 1 from hm1]; norm_num

/-- Existential counterexample for full NAG-free (`\label{alg:nag-free}`, `nagFreeAdaptiveState`,
`m_0 = L_0`) to the unshifted `\prod_{i=N}^{t+1}` form of `\eqref{ineq:sm-gc-Lyapacc-main}`
(`appendices/app_global_convergence.tex:2003-2011`) on `lsscSet 1 L m`. -/
theorem counterexample_lyapVNAGt_adaptive_product_index :
    ∃ (L m γ γL L₀ : ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 1)) (N t : ℕ),
      f ∈ lsscSet 1 L m ∧ L < L₀ ∧ 1 < γ ∧ 1 < γL ∧ 1 ≤ N ∧ N < t ∧
      let x := nagFreeAdaptiveX f γ γL x₀ L₀; let y := nagFreeAdaptiveY f γ γL x₀ L₀
      let LCur := nagFreeAdaptiveLCur f γ γL x₀ L₀; let mEst := nagFreeAdaptiveM f γ γL x₀ L₀
      let hatDelta : ℕ → ℝ := fun i ↦
        if i = 0 then rateIncr (Real.sqrt (LCur 0 / mEst 0))
        else rateIncr (Real.sqrt (LCur (i - 1) / mEst (i - 1)))
      let mPrev := if N = 0 then mEst 0 else mEst (N - 1)
      let LPrev := if N = 0 then LCur 0 else LCur (N - 1)
      let wN := x N + Real.sqrt (LPrev / mPrev) • (x N - y N)
      let lyapVN := f (y N) - f (minimizer f) + mPrev / 2 * ‖wN - minimizer f‖ ^ 2
      mEst N ≤ m ∧
      ((LCur t / mEst t) ^ 2 / (LCur N / mEst N) ^ 2) *
          (∏ i ∈ Finset.Icc N (t + 1), (1 + hatDelta i)⁻¹) * lyapVN <
        f (y (t + 1)) - f (minimizer f) := by
  obtain ⟨hmem, hL, hγ, hγL, hmN, hlt, _⟩ :=
    huberQuadExample_lyapVNAGt_adaptive_product_counterexample
  exact ⟨8, 1, 2, 2, 9, huberQuadExample, EuclideanSpace.single 0 20, 2, 3, hmem, hL, hγ, hγL,
    by norm_num, by norm_num, hmN, hlt⟩

/-! ### 2. Boundary Witness `m_t = L` for `\label{la:cor:Gi-eig}` -/

private lemma effectiveCurvature_diagQuad_probe {b : ℝ} (hb : 1 ≤ b) :
    effectiveCurvature (diagQuadExample 1 b) (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) = b := by
  rw [effectiveCurvature_def, grad_diagQuadExample_eq zero_lt_one hb]
  set x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set yP : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  have hnum : ‖diagLinOp 1 b x₀ - diagLinOp 1 b yP‖ ^ 2 = b ^ 2 := by
    rw [euclidean_fin2_norm_sq]; simp [x₀, yP, diagLinOp_apply_zero, diagLinOp_apply_one]
  have hden : ‖x₀ - yP‖ ^ 2 = 1 := by rw [euclidean_fin2_norm_sq]; simp [x₀, yP]
  rw [show ‖diagLinOp 1 b x₀ - diagLinOp 1 b yP‖ = b by
      nlinarith [norm_nonneg (diagLinOp 1 b x₀ - diagLinOp 1 b yP)],
    show ‖x₀ - yP‖ = 1 by nlinarith [norm_nonneg (x₀ - yP)], div_one]

/-- On `diagQuadExample 1 2 ∈ lsscSet 2 2 1` (`L = 2, m = 1`) initialized with secant curvature
`m_0 = c(x₀, yProbe) = 2 = L ∈ Ioc 0 L`, the lowest Hessian eigenvalue satisfies
`\lambda_0 = 1 < 2 = m_0`, yet the smaller eigenvalue of `G_0(m_0)` equals `0` (`¬ 0 < 0`), so
strict positivity in `\label{la:cor:Gi-eig}` (`appendices/app_local_acceleration.tex:304-308`)
requires `m_t < L`. -/
theorem counterexample_companionMat_pos_eigenvalues :
    ∃ (L m : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ yProbe : EuclideanSpace ℝ (Fin 2)) (t : ℕ) (i : Fin 2),
      f ∈ lsscSet 2 L m ∧ HasLocallyLipschitzHessianAt f (minimizer f) ∧ x₀ ≠ yProbe ∧
      let m₀ := effectiveCurvature f x₀ yProbe
      let mt := nagFreeM f L x₀ m₀ t
      let lam := hessianEigenvalues f (minimizer f) i
      let β := nagFreeMomentum L mt
      let G : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of ![![0, 1], ![-β * (1 - lam / L), (1 + β) * (1 - lam / L)]]
      let eigMinus := (1 + β) / 2 * (1 - lam / L) -
        Real.sqrt ((1 + β) ^ 2 / 4 * (1 - lam / L) ^ 2 - β * (1 - lam / L))
      m₀ ∈ Icc m L ∧ mt ∈ Ioc 0 L ∧ lam < mt ∧ eigMinus = 0 ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ G.mulVec v = (0 : ℝ) • v) := by
  let f := diagQuadExample 1 2
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let yProbe : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  have hne : x₀ ≠ yProbe := fun hEq ↦ by
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hEq; simp [x₀, yProbe] at h1
  have hlam0 : hessianEigenvalues f (minimizer f) 0 = 1 := by
    rw [minimizer_diagQuadExample zero_lt_one (by norm_num)]
    exact (hessianEigenvalues_diagQuadExample zero_lt_one (by norm_num)).1
  refine ⟨2, 1, f, x₀, yProbe, 0, 0, diagQuadExample_mem_lsscSet zero_lt_one (by norm_num),
    hasLocallyLipschitzHessianAt_diagQuadExample zero_lt_one (by norm_num) (minimizer f), hne, ?_⟩
  dsimp only
  rw [nagFreeM_zero, effectiveCurvature_diagQuad_probe (by norm_num), hlam0, nagFreeMomentum_self]
  refine ⟨by norm_num, ⟨by norm_num, le_rfl⟩, by norm_num, ?_, ?_⟩
  · rw [← eq_sqrt_of_sq (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)]; norm_num
  · refine ⟨![1, 0], fun h0 ↦ by have := congr_fun h0 0; norm_num at this, ?_⟩
    ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### 3. Sub-Curvature Witness `s < m` for `\label{la:lem:rho-lt-1}` -/

private lemma complex_norm_sq_mk {a b : ℝ} : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_mk]; ring

private def eigPlusAux (LBar s ell : ℝ) : ℂ :=
  let β := nagFreeMomentum LBar s; let trHalf := (1 + β) / 2 * (1 - ell / LBar)
  let Δ := (1 + β) ^ 2 / 4 * (1 - ell / LBar) ^ 2 - β * (1 - ell / LBar)
  if 0 ≤ Δ then ((trHalf + Real.sqrt Δ : ℝ) : ℂ) else ⟨trHalf, Real.sqrt (-Δ)⟩

private def eigMinusAux (LBar s ell : ℝ) : ℂ :=
  let β := nagFreeMomentum LBar s; let trHalf := (1 + β) / 2 * (1 - ell / LBar)
  let Δ := (1 + β) ^ 2 / 4 * (1 - ell / LBar) ^ 2 - β * (1 - ell / LBar)
  if 0 ≤ Δ then ((trHalf - Real.sqrt Δ : ℝ) : ℂ) else ⟨trHalf, -Real.sqrt (-Δ)⟩

private lemma max_norm_eigAux_of_lt {LBar s ell : ℝ} (hs : 0 < s) (hsell : s < ell)
    (hellL : ell < LBar) :
    max ‖eigPlusAux LBar s ell‖ ‖eigMinusAux LBar s ell‖ =
      Real.sqrt (nagFreeMomentum LBar s * (1 - ell / LBar)) := by
  have hL : 0 < LBar := hs.trans (hsell.trans hellL)
  let β := nagFreeMomentum LBar s; let trHalf := (1 + β) / 2 * (1 - ell / LBar)
  let Δ := (1 + β) ^ 2 / 4 * (1 - ell / LBar) ^ 2 - β * (1 - ell / LBar)
  have hden_pos : 0 < Real.sqrt LBar + Real.sqrt s :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hL) (Real.sqrt_nonneg _)
  have h1beta : 1 + β = 2 * Real.sqrt LBar / (Real.sqrt LBar + Real.sqrt s) := by
    dsimp [β]; rw [nagFreeMomentum_def]; field_simp; ring
  have hDelta_eq : Δ = (LBar - ell) * (s - ell) /
      (LBar * (Real.sqrt LBar + Real.sqrt s) ^ 2) := by
    dsimp [Δ]; rw [h1beta]; dsimp [β]; rw [nagFreeMomentum_def]
    have hsqL := Real.sq_sqrt hL.le; have hsqs := Real.sq_sqrt hs.le; field_simp; nlinarith
  have hDelta_neg : Δ < 0 := by
    rw [hDelta_eq]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by positivity)
  have hnot : ¬ 0 ≤ (1 + nagFreeMomentum LBar s) ^ 2 / 4 * (1 - ell / LBar) ^ 2 -
      nagFreeMomentum LBar s * (1 - ell / LBar) := not_le.mpr hDelta_neg
  have hnorm_p : ‖eigPlusAux LBar s ell‖ = Real.sqrt (β * (1 - ell / LBar)) := by
    dsimp only [eigPlusAux]; simp only [hnot, ↓reduceIte]
    rw [← Real.sqrt_sq (norm_nonneg _), complex_norm_sq_mk, Real.sq_sqrt (by linarith : 0 ≤ -Δ)]
    congr 1; dsimp [trHalf, Δ]; ring
  have hnorm_m : ‖eigMinusAux LBar s ell‖ = Real.sqrt (β * (1 - ell / LBar)) := by
    dsimp only [eigMinusAux]; simp only [hnot, ↓reduceIte]
    rw [← Real.sqrt_sq (norm_nonneg _), complex_norm_sq_mk, neg_sq,
      Real.sq_sqrt (by linarith : 0 ≤ -Δ)]
    congr 1; dsimp [trHalf, Δ]; ring
  rw [hnorm_p, hnorm_m, max_self]

/-- On `diagQuadExample 1 (6 / 5) ∈ lsscSet 2 (6 / 5) 1` (`L = 6 / 5, m = 1`) with
`\ell = \lambda_0 = 1 ∈ Icc m L` and `s = 1 / 2 = m / 2 ∈ Ioc 0 L` (the `\gamma = 2` floor of
`\label{alg:nag-free}`), `gdRate (L / m) < \rho(s, \ell)`, showing that
`\label{la:lem:rho-lt-1}` (`appendices/app_local_acceleration.tex:397-399`) requires `s ∈ [m, L]`
for `\rho(s, \ell) ≤ r_{\mathrm{GD}}(\kappa)` (while
`\rho(s, \ell) ≤ \sqrt{r_{\mathrm{GD}}(\kappa)}` holds on all `s ∈ (0, L]`). -/
theorem counterexample_spectralRadius_le_gdRate :
    ∃ (L m s : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      f ∈ lsscSet 2 L m ∧
      let ell := hessianEigenvalues f (minimizer f) 0
      let β := nagFreeMomentum L s; let trHalf := (1 + β) / 2 * (1 - ell / L)
      let Δ := (1 + β) ^ 2 / 4 * (1 - ell / L) ^ 2 - β * (1 - ell / L)
      let eigPlus : ℂ :=
        if 0 ≤ Δ then ((trHalf + Real.sqrt Δ : ℝ) : ℂ) else ⟨trHalf, Real.sqrt (-Δ)⟩
      let eigMinus : ℂ :=
        if 0 ≤ Δ then ((trHalf - Real.sqrt Δ : ℝ) : ℂ) else ⟨trHalf, -Real.sqrt (-Δ)⟩
      let specRad := max ‖eigPlus‖ ‖eigMinus‖
      s ∈ Ioc 0 L ∧ ell ∈ Icc m L ∧
      gdRate (L / m) < specRad ∧ specRad ≤ Real.sqrt (gdRate (L / m)) := by
  let L : ℝ := 6 / 5; let m : ℝ := 1; let f := diagQuadExample 1 (6 / 5)
  have hell : hessianEigenvalues f (minimizer f) 0 = 1 := by
    rw [minimizer_diagQuadExample zero_lt_one (by norm_num)]
    exact (hessianEigenvalues_diagQuadExample zero_lt_one (by norm_num)).1
  refine ⟨L, m, 1 / 2, f, diagQuadExample_mem_lsscSet zero_lt_one (by norm_num), ?_⟩
  dsimp only; rw [hell]
  change _ ∧ _ ∧ gdRate (L / m) < max ‖eigPlusAux L (1 / 2) 1‖ ‖eigMinusAux L (1 / 2) 1‖ ∧
    max ‖eigPlusAux L (1 / 2) 1‖ ‖eigMinusAux L (1 / 2) 1‖ ≤ Real.sqrt (gdRate (L / m))
  have hgd : gdRate (L / m) = 1 / 6 := by rw [gdRate_apply]; norm_num [L, m]
  rw [max_norm_eigAux_of_lt (by norm_num) (by norm_num) (by norm_num [L]), hgd,
    show 1 - 1 / L = 1 / 6 by norm_num [L]]
  refine ⟨⟨by norm_num, by norm_num [L]⟩, ⟨le_rfl, by norm_num [L]⟩, ?_, ?_⟩
  · have hr_gt : (3 / 2 : ℝ) < Real.sqrt (L / (1 / 2)) := by
      rw [eq_sqrt_of_sq (by norm_num) (by norm_num : (3 / 2 : ℝ) ^ 2 = 9 / 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num [L])
    have hbeta_gt : 1 / 5 < nagFreeMomentum L (1 / 2) := by
      rw [nagFreeMomentum_eq_div_cond (by norm_num [L]) (by norm_num),
        div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    exact (eq_sqrt_of_sq (by norm_num) (by norm_num : (1 / 6 : ℝ) ^ 2 = 1 / 36)).trans_lt
      (Real.sqrt_lt_sqrt (by norm_num) (by nlinarith))
  · exact Real.sqrt_le_sqrt
      (by nlinarith [(nagFreeMomentum_lt_one L (by norm_num : (0 : ℝ) < 1 / 2)).le])

/-! ### 4. Scaling and Lowest-Mode Witnesses for `\label{la:lem:Gi-eigenvalue-separation}` -/

private lemma norm_eigAux_sub_of_neg {LBar s ell : ℝ}
    (hneg : (1 + nagFreeMomentum LBar s) ^ 2 / 4 * (1 - ell / LBar) ^ 2 -
      nagFreeMomentum LBar s * (1 - ell / LBar) < 0) :
    ‖eigPlusAux LBar s ell - eigMinusAux LBar s ell‖ =
      2 * Real.sqrt (-((1 + nagFreeMomentum LBar s) ^ 2 / 4 * (1 - ell / LBar) ^ 2 -
        nagFreeMomentum LBar s * (1 - ell / LBar))) := by
  let β := nagFreeMomentum LBar s; let trHalf := (1 + β) / 2 * (1 - ell / LBar)
  let Δ := (1 + β) ^ 2 / 4 * (1 - ell / LBar) ^ 2 - β * (1 - ell / LBar)
  have hnot : ¬ 0 ≤ (1 + nagFreeMomentum LBar s) ^ 2 / 4 * (1 - ell / LBar) ^ 2 -
      nagFreeMomentum LBar s * (1 - ell / LBar) := not_le.mpr hneg
  dsimp only [eigPlusAux, eigMinusAux]; simp only [hnot, ↓reduceIte]
  have hsub : (⟨trHalf, Real.sqrt (-Δ)⟩ : ℂ) - ⟨trHalf, -Real.sqrt (-Δ)⟩ =
      ⟨0, 2 * Real.sqrt (-Δ)⟩ := by apply Complex.ext <;> simp [two_mul]
  rw [hsub, ← Real.sqrt_sq (norm_nonneg _), complex_norm_sq_mk, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq (by positivity)]

/-- Along an actual `nagFreeM` trajectory on `diagQuadExample 1 10` in `lsscSet 2 10 1`
(`m = 1, L = 10, \bar{L} = 900 > L, \kappa = 10 ≥ 4`) satisfying `SatisfiesGeometricUpdate`,
`HasLocallyLipschitzHessianAt`, `HasEigenvalueSeparation` (`\delta_\lambda = 1 / 2`), and
`SatisfiesInitialModeBound`, every mode `i : Fin 2` (both `i = 0` with `\lambda_0 = m` and `i = 1`
with `\lambda_1 = L > m`) satisfies `‖\zeta_i(m_t) - \xi_i(m_t)‖ < \sqrt{\delta_L \delta_\lambda}`
at every iteration `t`, illustrating both the `L / \bar{L}` scaling factor on `\lambda_i > m` and
the `m_t = m = \lambda_0` coincidence in `\label{la:lem:Gi-eigenvalue-separation}`
(`appendices/app_local_acceleration.tex:542-544`). -/
theorem counterexample_eigenvalue_separation_trajectory :
    ∃ (L m LBar δLam : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ yProbe : EuclideanSpace ℝ (Fin 2)),
      f ∈ lsscSet 2 L m ∧ L < LBar ∧ 4 ≤ L / m ∧ x₀ ≠ yProbe ∧
      let m₀ := effectiveCurvature f x₀ yProbe; let mEst := nagFreeM f LBar x₀ m₀
      let δL := (LBar - L) / LBar
      let eigSep : ℝ → Fin 2 → ℝ := fun s i ↦
        let lam := hessianEigenvalues f (minimizer f) i; let β := nagFreeMomentum LBar s
        let trHalf := (1 + β) / 2 * (1 - lam / LBar)
        let Δ := (1 + β) ^ 2 / 4 * (1 - lam / LBar) ^ 2 - β * (1 - lam / LBar)
        let ζ : ℂ := if 0 ≤ Δ then ((trHalf + Real.sqrt Δ : ℝ) : ℂ) else ⟨trHalf, Real.sqrt (-Δ)⟩
        let ξ : ℂ :=
          if 0 ≤ Δ then ((trHalf - Real.sqrt Δ : ℝ) : ℂ) else ⟨trHalf, -Real.sqrt (-Δ)⟩
        ‖ζ - ξ‖
      m₀ ∈ Icc m L ∧ SatisfiesGeometricUpdate m 2 mEst ∧
      HasLocallyLipschitzHessianAt f (minimizer f) ∧
      HasEigenvalueSeparation δLam L m f (minimizer f) mEst ∧
      SatisfiesInitialModeBound f (minimizer f) x₀ ∧
      ∀ (t : ℕ) (i : Fin 2), eigSep (mEst t) i < Real.sqrt (δL * δLam) := by
  let L : ℝ := 10; let m : ℝ := 1; let LBar : ℝ := 900; let δLam : ℝ := 1 / 2
  let f := diagQuadExample 1 10
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let yProbe : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  have hf : IsSmoothStronglyConvex L m f :=
    isSmoothStronglyConvex_diagQuadExample zero_lt_one (by norm_num)
  have hmin : minimizer f = 0 := minimizer_diagQuadExample zero_lt_one (by norm_num)
  obtain ⟨hlam0, hlam1⟩ := hessianEigenvalues_diagQuadExample (a := 1) (b := 10)
    zero_lt_one (by norm_num)
  have hne : x₀ ≠ yProbe := fun hEq ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq; simp [x₀, yProbe] at h0
  have hm0 : effectiveCurvature f x₀ yProbe = 1 := by
    rw [effectiveCurvature_def, grad_diagQuadExample_eq zero_lt_one (by norm_num)]
    have hsub : diagLinOp 1 10 x₀ - diagLinOp 1 10 yProbe = x₀ - yProbe := by
      ext i; fin_cases i <;> simp [x₀, yProbe, diagLinOp_apply_zero, diagLinOp_apply_one]
    rw [hsub, div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))]
  have hm0_Icc : effectiveCurvature f x₀ yProbe ∈ Icc m L := by
    rw [hm0]; exact ⟨le_rfl, by norm_num [L]⟩
  have hmEst_const : ∀ t : ℕ, nagFreeM f LBar x₀ (effectiveCurvature f x₀ yProbe) t = 1 :=
    fun t ↦ by
      have hlow := (hf.nagFreeM_mem_Icc LBar x₀ hm0_Icc t).1
      have hhigh : nagFreeM f LBar x₀ (effectiveCurvature f x₀ yProbe) t ≤ 1 := by
        simpa [hm0] using
          antitone_nagFreeM f LBar x₀ (effectiveCurvature f x₀ yProbe) (Nat.zero_le t)
      linarith [show m = 1 from rfl]
  have hgeom : SatisfiesGeometricUpdate m 2
      (nagFreeM f LBar x₀ (effectiveCurvature f x₀ yProbe)) := by
    rw [satisfiesGeometricUpdate_iff]
    exact ⟨le_rfl, fun t ↦ by rw [hmEst_const t]; norm_num [m],
      fun t hlt ↦ by rw [hmEst_const, hmEst_const] at hlt; exact (lt_irrefl _ hlt).elim⟩
  have hsep : HasEigenvalueSeparation δLam L m f (minimizer f)
      (nagFreeM f LBar x₀ (effectiveCurvature f x₀ yProbe)) := by
    rw [hasEigenvalueSeparation_def, hmin]
    refine ⟨⟨by norm_num [δLam], by norm_num [δLam]⟩, hlam0, fun t i hlt ↦ ?_⟩
    rw [hmEst_const t]; fin_cases i
    · change 1 < hessianEigenvalues (diagQuadExample 1 10) 0 0 at hlt; linarith [hlam0, hlt]
    · change δLam * L < |1 - hessianEigenvalues (diagQuadExample 1 10) 0 1|
      rw [hlam1, abs_of_neg (by norm_num)]; norm_num [δLam, L]
  have hinit : SatisfiesInitialModeBound f (minimizer f) x₀ := by
    rw [satisfiesInitialModeBound_def, hmin]; refine ⟨1, ?_⟩
    rw [hasInitialModeBound_def, sub_zero]; refine ⟨zero_lt_one, ?_⟩
    have hgrad0 : DifferentiableAt ℝ (∇ f) 0 := by
      rw [grad_diagQuadExample_eq zero_lt_one (by norm_num)]
      exact (diagLinOp 1 10).differentiableAt
    have hSym := isSymmetric_hessianOp hf.differentiable hgrad0
    have hx0_op : hessianOp f 0 x₀ = x₀ := by
      rw [hessianOp_diagQuadExample zero_lt_one (by norm_num)]
      ext j; fin_cases j <;> simp [x₀, diagLinOp_apply_zero, diagLinOp_apply_one]
    have hc1 : eigenCoord f 0 x₀ 1 = 0 := by
      have h1 := eigenCoord_hessianOp hSym x₀ 1
      change eigenCoord f 0 (hessianOp f 0 x₀) 1 =
        hessianEigenvalues (diagQuadExample 1 10) 0 1 * eigenCoord f 0 x₀ 1 at h1
      rw [hx0_op, hlam1] at h1; linarith
    have hsum := sum_eigenCoord_sq_eq_norm_sq f 0 x₀
    rw [Fin.sum_univ_two, hc1] at hsum; linarith
  have hbeta : nagFreeMomentum LBar 1 = 29 / 31 := by
    rw [nagFreeMomentum_def, show LBar = (900 : ℝ) from rfl,
      ← eq_sqrt_of_sq (by norm_num) (by norm_num : (30 : ℝ) ^ 2 = 900), Real.sqrt_one]; norm_num
  have hsqrt_rhs : (3 / 5 : ℝ) < Real.sqrt (((LBar - L) / LBar) * δLam) := by
    rw [eq_sqrt_of_sq (by norm_num) (by norm_num : (3 / 5 : ℝ) ^ 2 = 9 / 25)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num [LBar, L, δLam])
  refine ⟨L, m, LBar, δLam, f, x₀, yProbe, mem_lsscSet_iff.mpr hf, by norm_num [L, LBar],
    by norm_num [L, m], hne, hm0_Icc, hgeom,
    hasLocallyLipschitzHessianAt_diagQuadExample zero_lt_one (by norm_num) (minimizer f),
    hsep, hinit, fun t i ↦ ?_⟩
  dsimp only; rw [hmEst_const t, hmin]
  change ‖eigPlusAux LBar 1 (hessianEigenvalues (diagQuadExample 1 10) 0 i) -
      eigMinusAux LBar 1 (hessianEigenvalues (diagQuadExample 1 10) 0 i)‖ < _
  fin_cases i
  · change ‖eigPlusAux LBar 1 (hessianEigenvalues (diagQuadExample 1 10) 0 0) -
        eigMinusAux LBar 1 (hessianEigenvalues (diagQuadExample 1 10) 0 0)‖ < _
    rw [hlam0]; dsimp only [eigPlusAux, eigMinusAux]; rw [hbeta]
    have hDelta0 : (1 + (29 / 31 : ℝ)) ^ 2 / 4 * (1 - 1 / LBar) ^ 2 -
        (29 / 31) * (1 - 1 / LBar) = 0 := by norm_num [LBar]
    simp only [hDelta0, le_refl, ↓reduceIte, Real.sqrt_zero, add_zero, sub_zero, sub_self,
      norm_zero]
    linarith [hsqrt_rhs]
  · change ‖eigPlusAux LBar 1 (hessianEigenvalues (diagQuadExample 1 10) 0 1) -
        eigMinusAux LBar 1 (hessianEigenvalues (diagQuadExample 1 10) 0 1)‖ < _
    rw [hlam1]
    have hDelta1 : (1 + nagFreeMomentum LBar 1) ^ 2 / 4 * (1 - 10 / LBar) ^ 2 -
        nagFreeMomentum LBar 1 * (1 - 10 / LBar) = -801 / 86490 := by rw [hbeta]; norm_num [LBar]
    rw [norm_eigAux_sub_of_neg (by linarith [hDelta1]), hDelta1]
    have hlt_tenth : Real.sqrt (-(-801 / 86490 : ℝ)) < 1 / 10 := by
      rw [eq_sqrt_of_sq (by norm_num) (by norm_num : (1 / 10 : ℝ) ^ 2 = 1 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [hsqrt_rhs]

/-- Even when `mEst` lies strictly inside `(m, L)` and is separated by `> \delta_\lambda L` from
every Hessian eigenvalue (including `\lambda_0 = m`), `\label{la:lem:Gi-eigenvalue-separation}`
(`appendices/app_local_acceleration.tex:542-544`) still fails at mode `i = 1`
(`\lambda_1 = 10 > m = 1`) for `\bar{L} = 1000`, `mEst = fun _ ↦ 5 / 2`, and
`\delta_\lambda = 1 / 10` without the factor `L / \bar{L}` under the square root. -/
theorem counterexample_eigenvalue_separation_strict_mode :
    ∃ (L m LBar δLam : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (mEst : ℕ → ℝ),
      f ∈ lsscSet 2 L m ∧ L < LBar ∧ (∀ t : ℕ, mEst t ∈ Ioo m L) ∧
      HasEigenvalueSeparation δLam L m f (minimizer f) mEst ∧
      (∀ (t : ℕ) (i : Fin 2), δLam * L < |mEst t - hessianEigenvalues f (minimizer f) i|) ∧
      let lam1 := hessianEigenvalues f (minimizer f) 1; let β := nagFreeMomentum LBar (mEst 0)
      let trHalf := (1 + β) / 2 * (1 - lam1 / LBar)
      let Δ := (1 + β) ^ 2 / 4 * (1 - lam1 / LBar) ^ 2 - β * (1 - lam1 / LBar)
      let ζ : ℂ := if 0 ≤ Δ then ((trHalf + Real.sqrt Δ : ℝ) : ℂ) else ⟨trHalf, Real.sqrt (-Δ)⟩
      let ξ : ℂ :=
        if 0 ≤ Δ then ((trHalf - Real.sqrt Δ : ℝ) : ℂ) else ⟨trHalf, -Real.sqrt (-Δ)⟩
      ‖ζ - ξ‖ < Real.sqrt (((LBar - L) / LBar) * δLam) := by
  let L : ℝ := 10; let m : ℝ := 1; let LBar : ℝ := 1000; let δLam : ℝ := 1 / 10
  let f := diagQuadExample 1 10; let mEst : ℕ → ℝ := fun _ ↦ 5 / 2
  have hmin : minimizer f = 0 := minimizer_diagQuadExample zero_lt_one (by norm_num)
  obtain ⟨hlam0, hlam1⟩ := hessianEigenvalues_diagQuadExample (a := 1) (b := 10)
    zero_lt_one (by norm_num)
  have hall_sep : ∀ (t : ℕ) (i : Fin 2),
      δLam * L < |mEst t - hessianEigenvalues f (minimizer f) i| := fun t i ↦ by
    rw [hmin]; fin_cases i
    · change δLam * L < |5 / 2 - hessianEigenvalues (diagQuadExample 1 10) 0 0|
      rw [hlam0, abs_of_pos (by norm_num)]; norm_num [δLam, L]
    · change δLam * L < |5 / 2 - hessianEigenvalues (diagQuadExample 1 10) 0 1|
      rw [hlam1, abs_of_neg (by norm_num)]; norm_num [δLam, L]
  have hsep : HasEigenvalueSeparation δLam L m f (minimizer f) mEst := by
    rw [hasEigenvalueSeparation_def]
    exact ⟨⟨by norm_num [δLam], by norm_num [δLam]⟩, by rw [hmin]; exact hlam0,
      fun t i _ ↦ hall_sep t i⟩
  have hbeta : nagFreeMomentum LBar (5 / 2) = 19 / 21 := by
    rw [nagFreeMomentum_eq_div_cond (by norm_num [LBar]) (by norm_num),
      show LBar / (5 / 2 : ℝ) = 400 by norm_num [LBar],
      ← eq_sqrt_of_sq (by norm_num) (by norm_num : (20 : ℝ) ^ 2 = 400)]; norm_num
  refine ⟨L, m, LBar, δLam, f, mEst, diagQuadExample_mem_lsscSet zero_lt_one (by norm_num),
    by norm_num [L, LBar], fun _ ↦ ⟨by norm_num [m, mEst], by norm_num [L, mEst]⟩,
    hsep, hall_sep, ?_⟩
  dsimp only [mEst]; rw [hmin]
  change ‖eigPlusAux LBar (5 / 2) (hessianEigenvalues (diagQuadExample 1 10) 0 1) -
      eigMinusAux LBar (5 / 2) (hessianEigenvalues (diagQuadExample 1 10) 0 1)‖ < _
  rw [hlam1]
  have hDelta : (1 + nagFreeMomentum LBar (5 / 2)) ^ 2 / 4 * (1 - 10 / LBar) ^ 2 -
      nagFreeMomentum LBar (5 / 2) * (1 - 10 / LBar) = -33 / 4900 := by rw [hbeta]; norm_num [LBar]
  rw [norm_eigAux_sub_of_neg (by linarith [hDelta]), hDelta]
  have hlt_lhs : Real.sqrt (-(-33 / 4900 : ℝ)) < 3 / 35 := by
    rw [eq_sqrt_of_sq (by norm_num) (by norm_num : (3 / 35 : ℝ) ^ 2 = 36 / 4900)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgt_rhs : (3 / 10 : ℝ) < Real.sqrt (((LBar - L) / LBar) * δLam) := by
    rw [eq_sqrt_of_sq (by norm_num) (by norm_num : (3 / 10 : ℝ) ^ 2 = 9 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num [LBar, L, δLam])
  linarith

end

end Papers.arxiv_2506_13033
