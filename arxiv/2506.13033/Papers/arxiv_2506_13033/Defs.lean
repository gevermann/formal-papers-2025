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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Problem Setup, Effective Curvature, and the NAG-Free Algorithm

Core definitions, canonical carriers, algorithmic recurrences, and local-acceleration regularity
assumptions for *Adaptive Acceleration Without Strong Convexity Priors Or Restarts*
(`arXiv:2506.13033v3`).

## Main declarations

- `Papers.arxiv_2506_13033.IsSmoothStronglyConvex`, `Papers.arxiv_2506_13033.lsscSet`,
  `Papers.arxiv_2506_13033.minimizer`: differentiable `L`-Lipschitz-smooth and `m`-strongly
  convex functions `\mathcal{S}(L, m)` and their unique global minimizer `x^\star(f)`.
- `Papers.arxiv_2506_13033.effectiveCurvature`,
  `Papers.arxiv_2506_13033.IsSmoothStronglyConvex.effectiveCurvature_mem_Icc`: secant curvature
  `c(x, y) = ‖∇f(x) - ∇f(y)‖ / ‖x - y‖ ∈ [m, L]` for `x ≠ y`.
- `Papers.arxiv_2506_13033.nagFreeMomentum`, `Papers.arxiv_2506_13033.nagFreeDescentStep`,
  `Papers.arxiv_2506_13033.nagFreeExtrapStep`, `Papers.arxiv_2506_13033.nagFreeState`,
  `Papers.arxiv_2506_13033.nagFreeX`, `Papers.arxiv_2506_13033.nagFreeY`,
  `Papers.arxiv_2506_13033.nagFreeM`: the constant-`\bar{L}` NAG-free recurrence (whereas full
  adaptive `\label{alg:nag-free}` is `nagFreeAdaptiveState` in `AdaptiveDefs.lean`), together
  with the geometric-decay variant `nagFreeGeomState`, the unified trajectory predicate
  `IsNagFreeTrajectory`, and the backtracking descent test `satisfiesBacktrackDecrease`.
- `Papers.arxiv_2506_13033.gdRate`, `Papers.arxiv_2506_13033.accRate`,
  `Papers.arxiv_2506_13033.rateIncr`: convergence rate functions `r_{\mathrm{GD}}`,
  `r_{\mathrm{acc}}`, and rate increment `\delta`.
- `Papers.arxiv_2506_13033.hessianOp`, `Papers.arxiv_2506_13033.hessianEigenvalues`,
  `Papers.arxiv_2506_13033.hessianEigenbasis`, `Papers.arxiv_2506_13033.eigenCoord`,
  `Papers.arxiv_2506_13033.SatisfiesGeometricUpdate`,
  `Papers.arxiv_2506_13033.HasLocallyLipschitzHessianAt`,
  `Papers.arxiv_2506_13033.SatisfiesEigenvalueSeparation`,
  `Papers.arxiv_2506_13033.SatisfiesInitialModeBound`,
  `Papers.arxiv_2506_13033.logSumExp_sandwich`: canonical Hessian spectral decomposition, local
  regularity/separation predicates, and the smoothed log-sum-exp sandwich inequality.

## Source correspondence

- `sec_preliminaries.tex`: `\label{def:lssc}`,
  `\label{ineq:strong_convexity}` (`IsSmoothStronglyConvex`, `lsscSet`, `minimizer`).
- `sec_nag-free.tex`: `\label{ineq:effective-curvature}`, the constant-`\bar{L}` variant
  (`nagFreeState`, `nagFreeX`, `nagFreeY`, `nagFreeM`), and the backtracking descent test
  `\eqref{ineq:sm-gc-NEST-dl}` for `\label{alg:nag-free}` (`satisfiesBacktrackDecrease`; full
  `\label{alg:nag-free}` is `nagFreeAdaptiveState` in `AdaptiveDefs.lean`).
- `sec_convergence_guarantees.tex`: `\label{ass:locally-smooth-hessian}`,
  `\label{ass:xi0-lower-bound}`
  (`HasLocallyLipschitzHessianAt`, `SatisfiesEigenvalueSeparation`, `SatisfiesInitialModeBound`,
  `SatisfiesGeometricUpdate`, `nagFreeGeomState`).
- `sec_numerical_experiments.tex`: `\label{prob:log-sum-exp}` (`logSumExp_sandwich`).

## Formalization notes

None in this module; see `Papers/arxiv_2506_13033/README.md` for downstream statement notes.
-/

public section

namespace Papers.arxiv_2506_13033

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped Gradient RealInnerProductSpace

/-! ### Smooth and Strongly Convex Objective Class `\mathcal{S}(L, m)` -/

section ObjectiveClass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Differentiable convex functions `f : E → ℝ` satisfying both the `L`-Lipschitz-smoothness
quadratic upper bound and the `m`-strong-convexity quadratic lower bound (`\mathcal{S}(L, m)`). -/
def IsSmoothStronglyConvex (L m : ℝ) (f : E → ℝ) : Prop :=
  0 < L ∧ 0 < m ∧ Differentiable ℝ f ∧ ConvexOn ℝ univ f ∧
    (∀ x y : E, f y ≤ f x + ⟪∇ f x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) ∧
    (∀ x y : E, f x + ⟪∇ f x, y - x⟫_ℝ + m / 2 * ‖y - x‖ ^ 2 ≤ f y)

theorem isSmoothStronglyConvex_def (L m : ℝ) (f : E → ℝ) :
    IsSmoothStronglyConvex L m f =
      (0 < L ∧ 0 < m ∧ Differentiable ℝ f ∧ ConvexOn ℝ univ f ∧
        (∀ x y : E, f y ≤ f x + ⟪∇ f x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) ∧
        (∀ x y : E, f x + ⟪∇ f x, y - x⟫_ℝ + m / 2 * ‖y - x‖ ^ 2 ≤ f y)) := by
  rfl

@[simp, grind =]
theorem isSmoothStronglyConvex_iff {L m : ℝ} {f : E → ℝ} :
    IsSmoothStronglyConvex L m f ↔
      0 < L ∧ 0 < m ∧ Differentiable ℝ f ∧ ConvexOn ℝ univ f ∧
        (∀ x y : E, f y ≤ f x + ⟪∇ f x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) ∧
        (∀ x y : E, f x + ⟪∇ f x, y - x⟫_ℝ + m / 2 * ‖y - x‖ ^ 2 ≤ f y) := by
  rfl

/-- The Euclidean function class `\mathcal{S}(L, m)` on `ℝ^d` (`EuclideanSpace ℝ (Fin d)`). -/
def lsscSet (d : ℕ) (L m : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | IsSmoothStronglyConvex L m f}

theorem lsscSet_def (d : ℕ) (L m : ℝ) :
    lsscSet d L m = {f | IsSmoothStronglyConvex L m f} := by
  rfl

@[simp, grind =]
theorem mem_lsscSet_iff {d : ℕ} {L m : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ lsscSet d L m ↔ IsSmoothStronglyConvex L m f := by
  rfl

namespace IsSmoothStronglyConvex

variable {L m : ℝ} {f : E → ℝ}

/-- Smoothness parameter `L` is strictly positive. -/
theorem smooth_pos (hf : IsSmoothStronglyConvex L m f) : 0 < L := hf.1

/-- Strong convexity parameter `m` is strictly positive. -/
theorem strong_pos (hf : IsSmoothStronglyConvex L m f) : 0 < m := hf.2.1

/-- Every `f ∈ \mathcal{S}(L, m)` is globally Fréchet differentiable. -/
theorem differentiable (hf : IsSmoothStronglyConvex L m f) : Differentiable ℝ f := hf.2.2.1

/-- Every `f ∈ \mathcal{S}(L, m)` is globally convex. -/
theorem convexOn (hf : IsSmoothStronglyConvex L m f) : ConvexOn ℝ univ f := hf.2.2.2.1

/-- Descent-lemma upper bound: `f y ≤ f x + ⟪∇ f x, y - x⟫ + (L / 2) ‖y - x‖ ^ 2`. -/
theorem descent_le (hf : IsSmoothStronglyConvex L m f) (x y : E) :
    f y ≤ f x + ⟪∇ f x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 :=
  hf.2.2.2.2.1 x y

/-- First-order strong-convexity lower bound:
`f x + ⟪∇ f x, y - x⟫ + (m / 2) ‖y - x‖ ^ 2 ≤ f y`. -/
theorem strong_le (hf : IsSmoothStronglyConvex L m f) (x y : E) :
    f x + ⟪∇ f x, y - x⟫_ℝ + m / 2 * ‖y - x‖ ^ 2 ≤ f y :=
  hf.2.2.2.2.2 x y

/-- Every `f ∈ \mathcal{S}(L, m)` has gradient `∇ f x` at every point `x`. -/
theorem hasGradientAt (hf : IsSmoothStronglyConvex L m f) (x : E) :
    HasGradientAt f (∇ f x) x :=
  (hf.differentiable x).hasGradientAt

/-- Fréchet derivative representation `HasFDerivAt f (innerSL ℝ (∇ f x)) x`. -/
theorem hasFDerivAt_innerSL (hf : IsSmoothStronglyConvex L m f) (x : E) :
    HasFDerivAt f (innerSL ℝ (∇ f x)) x :=
  (hasGradientAt_iff_hasFDerivAt.mp (hf.hasGradientAt x)).congr_fderiv
    (by ext w; simp)

/-- First-order supporting-hyperplane inequality `f x + ⟪∇ f x, y - x⟫ ≤ f y`. -/
theorem convex_tangent_le (hf : IsSmoothStronglyConvex L m f) (x y : E) :
    f x + ⟪∇ f x, y - x⟫_ℝ ≤ f y := by
  have h := hf.strong_le x y
  have hm := hf.strong_pos
  have hnn : 0 ≤ m / 2 * ‖y - x‖ ^ 2 := by positivity
  linarith

/-- Bridge to Mathlib's `StrongConvexOn univ m f`. -/
theorem strongConvexOn (hf : IsSmoothStronglyConvex L m f) : StrongConvexOn univ m f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hx := hf.strong_le z x
  have hy := hf.strong_le z y
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    calc a • (x - z) + b • (y - z)
      _ = (a * (1 - (a + b))) • x + (b * (1 - (a + b))) • y := by dsimp [z]; module
      _ = 0 := by rw [hab, sub_self, mul_zero, mul_zero, zero_smul, zero_smul, add_zero]
  have hxz : x - z = b • (x - y) := by
    dsimp [z]
    calc x - (a • x + b • y) = (1 - a) • x - b • y := by module
      _ = b • x - b • y := by rw [show 1 - a = b by linarith]
      _ = b • (x - y) := (smul_sub b x y).symm
  have hyz : y - z = (-a) • (x - y) := by
    dsimp [z]
    calc y - (a • x + b • y) = (1 - b) • y - a • x := by module
      _ = a • y - a • x := by rw [show 1 - b = a by linarith]
      _ = (-a) • (x - y) := by module
  have hnx : ‖x - z‖ ^ 2 = b ^ 2 * ‖x - y‖ ^ 2 := by
    rw [hxz, norm_smul, Real.norm_of_nonneg hb, mul_pow]
  have hny : ‖y - z‖ ^ 2 = a ^ 2 * ‖x - y‖ ^ 2 := by
    rw [hyz, norm_smul, norm_neg, Real.norm_of_nonneg ha, mul_pow]
  have hinner0 : a * ⟪∇ f z, x - z⟫_ℝ + b * ⟪∇ f z, y - z⟫_ℝ = 0 := by
    calc a * ⟪∇ f z, x - z⟫_ℝ + b * ⟪∇ f z, y - z⟫_ℝ
      _ = ⟪∇ f z, a • (x - z) + b • (y - z)⟫_ℝ := by
          rw [inner_add_right, inner_smul_right, inner_smul_right]
      _ = 0 := by rw [hcomb, inner_zero_right]
  have hsq_eq : a * (m / 2 * ‖x - z‖ ^ 2) + b * (m / 2 * ‖y - z‖ ^ 2) =
      a * b * (m / 2 * ‖x - y‖ ^ 2) := by
    rw [hnx, hny]
    calc a * (m / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) + b * (m / 2 * (a ^ 2 * ‖x - y‖ ^ 2))
      _ = a * b * (a + b) * (m / 2 * ‖x - y‖ ^ 2) := by ring
      _ = a * b * (m / 2 * ‖x - y‖ ^ 2) := by rw [hab, mul_one]
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have hfz : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
  change f z ≤ a * f x + b * f y - a * b * (m / 2 * ‖x - y‖ ^ 2)
  linarith

/-- Monotonicity of `\mathcal{S}(L, m)` in the smoothness upper bound `L ≤ LBar`. -/
theorem mono_smooth (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hL : L ≤ LBar) :
    IsSmoothStronglyConvex LBar m f := by
  rw [isSmoothStronglyConvex_iff]
  refine ⟨hf.smooth_pos.trans_le hL, hf.strong_pos, hf.differentiable, hf.convexOn, ?_,
    hf.strong_le⟩
  intro x y
  have h1 := hf.descent_le x y
  have h2 : L / 2 * ‖y - x‖ ^ 2 ≤ LBar / 2 * ‖y - x‖ ^ 2 := by
    gcongr
  linarith

/-- Monotonicity of `\mathcal{S}(L, m)` in the strong-convexity lower bound `0 < m' ≤ m`. -/
theorem mono_strong (hf : IsSmoothStronglyConvex L m f) {m' : ℝ} (hm' : 0 < m') (hle : m' ≤ m) :
    IsSmoothStronglyConvex L m' f := by
  rw [isSmoothStronglyConvex_iff]
  refine ⟨hf.smooth_pos, hm', hf.differentiable, hf.convexOn, hf.descent_le, ?_⟩
  intro x y
  have h1 := hf.strong_le x y
  have h2 : m' / 2 * ‖y - x‖ ^ 2 ≤ m / 2 * ‖y - x‖ ^ 2 := by
    gcongr
  linarith

/-- Baillon–Haddad cocoercivity `‖∇ f x - ∇ f y‖ ^ 2 ≤ L * ⟪∇ f x - ∇ f y, x - y⟫`. -/
theorem baillon_haddad (hf : IsSmoothStronglyConvex L m f) (x y : E) :
    ‖∇ f x - ∇ f y‖ ^ 2 ≤ L * ⟪∇ f x - ∇ f y, x - y⟫_ℝ := by
  have hL : 0 < L := hf.smooth_pos
  have hbreg : ∀ u v : E, 1 / (2 * L) * ‖∇ f u - ∇ f v‖ ^ 2 ≤ f v - f u - ⟪∇ f u, v - u⟫_ℝ := by
    intro u v
    set d := ∇ f v - ∇ f u
    set w := v - L⁻¹ • d
    have h1 := hf.convex_tangent_le u w
    have h2 := hf.descent_le v w
    have hw_sub : w - v = -(L⁻¹ • d) := by dsimp [w]; abel
    rw [hw_sub, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hL.le)] at h2
    have hsplit : ⟪∇ f u, w - u⟫_ℝ = ⟪∇ f u, v - u⟫_ℝ - L⁻¹ * ⟪∇ f u, d⟫_ℝ := by
      rw [show w - u = (v - u) - L⁻¹ • d by dsimp [w]; abel, inner_sub_right, inner_smul_right]
    have hlin : -L⁻¹ * ⟪∇ f v, d⟫_ℝ + L⁻¹ * ⟪∇ f u, d⟫_ℝ = -L⁻¹ * ‖d‖ ^ 2 := by
      have hi : ⟪∇ f v, d⟫_ℝ - ⟪∇ f u, d⟫_ℝ = ‖d‖ ^ 2 := by
        rw [← inner_sub_left]; exact real_inner_self_eq_norm_sq d
      linear_combination -L⁻¹ * hi
    have hcalc : -L⁻¹ * ‖d‖ ^ 2 + L / 2 * (L⁻¹ * ‖d‖) ^ 2 = -(1 / (2 * L)) * ‖d‖ ^ 2 := by
      field_simp [hL.ne']; ring
    have hnorm_comm : ‖∇ f u - ∇ f v‖ = ‖d‖ := norm_sub_rev (∇ f u) (∇ f v)
    rw [hnorm_comm]
    linarith [h1, h2, hsplit, hlin, hcalc]
  have hb1 := hbreg x y
  have hb2 := hbreg y x
  have hnorm_sym : ‖∇ f y - ∇ f x‖ = ‖∇ f x - ∇ f y‖ := norm_sub_rev _ _
  rw [hnorm_sym] at hb2
  have hinner_sum : ⟪∇ f x, y - x⟫_ℝ + ⟪∇ f y, x - y⟫_ℝ = -⟪∇ f x - ∇ f y, x - y⟫_ℝ := by
    have hi1 : ⟪∇ f x, y - x⟫_ℝ = -⟪∇ f x, x - y⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    have hi2 : ⟪∇ f x - ∇ f y, x - y⟫_ℝ = ⟪∇ f x, x - y⟫_ℝ - ⟪∇ f y, x - y⟫_ℝ :=
      inner_sub_left _ _ _
    linarith
  have hsum := add_le_add hb1 hb2
  rw [show 1 / (2 * L) * ‖∇ f x - ∇ f y‖ ^ 2 + 1 / (2 * L) * ‖∇ f x - ∇ f y‖ ^ 2 =
      L⁻¹ * ‖∇ f x - ∇ f y‖ ^ 2 by field_simp [hL.ne']; ring] at hsum
  have hmul : L⁻¹ * ‖∇ f x - ∇ f y‖ ^ 2 ≤ ⟪∇ f x - ∇ f y, x - y⟫_ℝ := by linarith
  have hmul2 := mul_le_mul_of_nonneg_left hmul hL.le
  rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at hmul2
  exact hmul2

/-- Global `L`-Lipschitz continuity of the gradient `∇ f`. -/
theorem norm_grad_sub_le (hf : IsSmoothStronglyConvex L m f) (x y : E) :
    ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖ := by
  by_cases h0 : ∇ f x - ∇ f y = 0
  · simp only [h0, norm_zero]
    exact mul_nonneg hf.smooth_pos.le (norm_nonneg _)
  · have hpos : 0 < ‖∇ f x - ∇ f y‖ := norm_pos_iff.mpr h0
    have hbh := hf.baillon_haddad x y
    have hcs : ⟪∇ f x - ∇ f y, x - y⟫_ℝ ≤ ‖∇ f x - ∇ f y‖ * ‖x - y‖ :=
      real_inner_le_norm _ _
    have hmul : ‖∇ f x - ∇ f y‖ * ‖∇ f x - ∇ f y‖ ≤ ‖∇ f x - ∇ f y‖ * (L * ‖x - y‖) := by
      have hLcs : L * ⟪∇ f x - ∇ f y, x - y⟫_ℝ ≤ L * (‖∇ f x - ∇ f y‖ * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hcs hf.smooth_pos.le
      nlinarith
    exact le_of_mul_le_mul_left hmul hpos

/-- Bridge to `TauCeti.HasLipschitzGrad L f (∇ f)`. -/
theorem hasLipschitzGrad (hf : IsSmoothStronglyConvex L m f) :
    TauCeti.HasLipschitzGrad L f (∇ f) :=
  ⟨hf.smooth_pos.le, hf.hasFDerivAt_innerSL, hf.norm_grad_sub_le⟩

/-- Strong monotonicity of the gradient: `m * ‖x - y‖ ^ 2 ≤ ⟪∇ f x - ∇ f y, x - y⟫`. -/
theorem mul_norm_sq_le_inner_grad_sub (hf : IsSmoothStronglyConvex L m f) (x y : E) :
    m * ‖x - y‖ ^ 2 ≤ ⟪∇ f x - ∇ f y, x - y⟫_ℝ := by
  have h1 := hf.strong_le x y
  have h2 := hf.strong_le y x
  have hsum : m * ‖x - y‖ ^ 2 ≤ -(⟪∇ f x, y - x⟫_ℝ + ⟪∇ f y, x - y⟫_ℝ) := by
    rw [norm_sub_rev y x] at h1
    linarith
  have heq : -(⟪∇ f x, y - x⟫_ℝ + ⟪∇ f y, x - y⟫_ℝ) = ⟪∇ f x - ∇ f y, x - y⟫_ℝ := by
    rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]
    ring
  linarith

/-- Lower gradient Lipschitz bound `m * ‖x - y‖ ≤ ‖∇ f x - ∇ f y‖`. -/
theorem mul_norm_le_norm_grad_sub (hf : IsSmoothStronglyConvex L m f) (x y : E) :
    m * ‖x - y‖ ≤ ‖∇ f x - ∇ f y‖ := by
  by_cases h0 : x = y
  · subst h0; simp
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
    have hsm := hf.mul_norm_sq_le_inner_grad_sub x y
    have hcs : ⟪∇ f x - ∇ f y, x - y⟫_ℝ ≤ ‖∇ f x - ∇ f y‖ * ‖x - y‖ :=
      real_inner_le_norm _ _
    have hmul : (m * ‖x - y‖) * ‖x - y‖ ≤ ‖∇ f x - ∇ f y‖ * ‖x - y‖ := by
      nlinarith
    exact le_of_mul_le_mul_right hmul hpos

/-- On any nontrivial space, `m ≤ L`. -/
theorem le_smooth [Nontrivial E] (hf : IsSmoothStronglyConvex L m f) : m ≤ L :=
  hf.strongConvexOn.le_of_hasLipschitzGrad hf.hasLipschitzGrad

/-- One-step gradient descent decrease `f (x - LBar⁻¹ • ∇ f x) - f x ≤ -(1 / (2 * LBar)) ‖∇ f x‖^2`
for any upper bound `LBar ≥ L`. -/
theorem descent_step_sub_le (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hL : L ≤ LBar)
    (x : E) :
    f (x - LBar⁻¹ • ∇ f x) - f x ≤ -(1 / (2 * LBar)) * ‖∇ f x‖ ^ 2 := by
  have hLBar : 0 < LBar := hf.smooth_pos.trans_le hL
  have h := (hf.mono_smooth hL).descent_le x (x - LBar⁻¹ • ∇ f x)
  have hsub : x - LBar⁻¹ • ∇ f x - x = -(LBar⁻¹ • ∇ f x) := by abel
  rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLBar.le)] at h
  have hcalc : -LBar⁻¹ * ‖∇ f x‖ ^ 2 + LBar / 2 * (LBar⁻¹ * ‖∇ f x‖) ^ 2 =
      -(1 / (2 * LBar)) * ‖∇ f x‖ ^ 2 := by
    field_simp
    ring
  linarith

/-- Existence and uniqueness of the global minimizer `x^\star(f)` on any complete real Hilbert
space `E`, proved via Banach contraction of `x ↦ x - L⁻¹ • ∇ f x`. -/
theorem existsUnique_isMinOn (hf : IsSmoothStronglyConvex L m f) :
    ∃! xStar : E, IsMinOn f univ xStar := by
  by_cases hnt : Nontrivial E
  · have hm_pos : 0 < m := hf.strong_pos
    have hL_pos : 0 < L := hf.smooth_pos
    have hmL : m ≤ L := hf.le_smooth
    have hlip : LipschitzWith (Real.toNNReal (Real.sqrt (1 - m / L)))
        (fun x : E ↦ x - L⁻¹ • ∇ f x) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm]
      have hdiff : (x - L⁻¹ • ∇ f x) - (y - L⁻¹ • ∇ f y) =
          (x - y) - L⁻¹ • (∇ f x - ∇ f y) := by module
      rw [hdiff]
      have hsq : ‖(x - y) - L⁻¹ • (∇ f x - ∇ f y)‖ ^ 2 ≤ (1 - m / L) * ‖x - y‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le),
          inner_smul_right]
        have hbh := hf.baillon_haddad x y
        have hsm := hf.mul_norm_sq_le_inner_grad_sub x y
        have h1 : (L⁻¹ * ‖∇ f x - ∇ f y‖) ^ 2 ≤ L⁻¹ * ⟪x - y, ∇ f x - ∇ f y⟫_ℝ := by
          have hL_inv : L⁻¹ ^ 2 * ‖∇ f x - ∇ f y‖ ^ 2 ≤
              L⁻¹ ^ 2 * (L * ⟪∇ f x - ∇ f y, x - y⟫_ℝ) :=
            mul_le_mul_of_nonneg_left hbh (sq_nonneg _)
          have heq : L⁻¹ ^ 2 * (L * ⟪∇ f x - ∇ f y, x - y⟫_ℝ) =
              L⁻¹ * ⟪x - y, ∇ f x - ∇ f y⟫_ℝ := by
            rw [real_inner_comm (∇ f x - ∇ f y) (x - y)]
            field_simp [hL_pos.ne']
          linarith [show (L⁻¹ * ‖∇ f x - ∇ f y‖) ^ 2 = L⁻¹ ^ 2 * ‖∇ f x - ∇ f y‖ ^ 2 by ring]
        have h2 : m / L * ‖x - y‖ ^ 2 ≤ L⁻¹ * ⟪x - y, ∇ f x - ∇ f y⟫_ℝ := by
          have hmul := mul_le_mul_of_nonneg_left hsm (inv_nonneg.mpr hL_pos.le)
          rw [real_inner_comm] at hmul
          linarith [show L⁻¹ * (m * ‖x - y‖ ^ 2) = m / L * ‖x - y‖ ^ 2 by ring]
        linarith
      have h1m_nn : 0 ≤ 1 - m / L := sub_nonneg.mpr ((div_le_one hL_pos).mpr hmL)
      have hr_nn : 0 ≤ Real.sqrt (1 - m / L) := Real.sqrt_nonneg _
      have hsq2 : ‖(x - y) - L⁻¹ • (∇ f x - ∇ f y)‖ ^ 2 ≤
          (Real.sqrt (1 - m / L) * ‖x - y‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1m_nn]; exact hsq
      have hle_abs : ‖(x - y) - L⁻¹ • (∇ f x - ∇ f y)‖ ≤
          Real.sqrt (1 - m / L) * ‖x - y‖ := by
        nlinarith [norm_nonneg ((x - y) - L⁻¹ • (∇ f x - ∇ f y)),
          mul_nonneg hr_nn (norm_nonneg (x - y))]
      simpa [Real.coe_toNNReal _ hr_nn] using hle_abs
    set K := Real.toNNReal (Real.sqrt (1 - m / L))
    have hsub_lt : 1 - m / L < 1 := by
      have : 0 < m / L := div_pos hm_pos hL_pos
      linarith
    have hK_lt : (K : ℝ) < 1 := by
      have hsqrt_lt : Real.sqrt (1 - m / L) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt (sub_nonneg.mpr ((div_le_one hL_pos).mpr hmL)) hsub_lt
      rw [Real.sqrt_one] at hsqrt_lt
      simpa [K] using hsqrt_lt
    have hcontr : ContractingWith K (fun x : E ↦ x - L⁻¹ • ∇ f x) :=
      ⟨by exact_mod_cast hK_lt, hlip⟩
    let xStar := ContractingWith.fixedPoint (fun x : E ↦ x - L⁻¹ • ∇ f x) hcontr
    have hfp : xStar - L⁻¹ • ∇ f xStar = xStar := hcontr.fixedPoint_isFixedPt
    have hgrad0 : ∇ f xStar = 0 := by
      have hsmul : L⁻¹ • ∇ f xStar = 0 := sub_eq_self.mp hfp
      exact (smul_eq_zero.mp hsmul).resolve_left (inv_ne_zero hL_pos.ne')
    have hmin : IsMinOn f univ xStar := by
      intro y _
      have h := hf.convex_tangent_le xStar y
      rw [hgrad0, inner_zero_left, add_zero] at h
      exact h
    refine ⟨xStar, hmin, fun y hy ↦ ?_⟩
    have hlow := hf.strong_le xStar y
    rw [hgrad0, inner_zero_left, add_zero] at hlow
    have hle : f y ≤ f xStar := hy (mem_univ xStar)
    have hsq : ‖y - xStar‖ ^ 2 ≤ 0 := by
      nlinarith
    have hnorm0 : ‖y - xStar‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (y - xStar)])
      (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact ⟨0, fun y _ ↦ le_of_eq (congrArg f (Subsingleton.elim 0 y)),
      fun y _ ↦ Subsingleton.elim y 0⟩

end IsSmoothStronglyConvex

/-- The global minimizer `x^\star(f)` of `f : E → ℝ` when it exists, defaulting to `0` otherwise. -/
def minimizer {F : Type*} [Zero F] (f : F → ℝ) : F :=
  by classical exact if h : ∃ xStar : F, IsMinOn f univ xStar then Classical.choose h else 0

theorem minimizer_def {F : Type*} [Zero F] (f : F → ℝ) :
    minimizer f =
      by
        classical
        exact if h : ∃ xStar : F, IsMinOn f univ xStar then Classical.choose h else 0 := by
  rfl

namespace IsSmoothStronglyConvex

variable {L m : ℝ} {f : E → ℝ}

/-- `minimizer f` is a global minimizer of `f` on `E`. -/
theorem isMinOn_minimizer (hf : IsSmoothStronglyConvex L m f) :
    IsMinOn f univ (minimizer f) := by
  classical
  obtain ⟨xStar, hx, _⟩ := hf.existsUnique_isMinOn
  have hex : ∃ z : E, IsMinOn f univ z := ⟨xStar, hx⟩
  rw [minimizer_def]
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- `f (minimizer f) ≤ f x` for every `x : E`. -/
theorem minimizer_le (hf : IsSmoothStronglyConvex L m f) (x : E) :
    f (minimizer f) ≤ f x :=
  hf.isMinOn_minimizer (mem_univ x)

/-- `0 ≤ f x - f (minimizer f)` for every `x : E`. -/
theorem sub_minimizer_nonneg (hf : IsSmoothStronglyConvex L m f) (x : E) :
    0 ≤ f x - f (minimizer f) :=
  sub_nonneg.mpr (hf.minimizer_le x)

/-- First-order stationarity `∇ f (minimizer f) = 0`. -/
theorem gradient_minimizer (hf : IsSmoothStronglyConvex L m f) :
    ∇ f (minimizer f) = 0 :=
  hf.hasLipschitzGrad.grad_eq_zero_of_isMin hf.isMinOn_minimizer

/-- Uniqueness characterization of `minimizer f` via `IsMinOn f univ`. -/
theorem eq_minimizer_of_isMinOn (hf : IsSmoothStronglyConvex L m f) {x : E}
    (hx : IsMinOn f univ x) : x = minimizer f := by
  obtain ⟨_, _, huniq⟩ := hf.existsUnique_isMinOn
  exact (huniq x hx).trans (huniq (minimizer f) hf.isMinOn_minimizer).symm

/-- `x = minimizer f` if and only if `∇ f x = 0`. -/
theorem eq_minimizer_iff_gradient_eq_zero (hf : IsSmoothStronglyConvex L m f) {x : E} :
    x = minimizer f ↔ ∇ f x = 0 := by
  constructor
  · rintro rfl
    exact hf.gradient_minimizer
  · intro hg
    apply hf.eq_minimizer_of_isMinOn
    intro y _
    have h := hf.convex_tangent_le x y
    rw [hg, inner_zero_left, add_zero] at h
    exact h

/-- Quadratic lower bound `(m / 2) ‖x - minimizer f‖ ^ 2 ≤ f x - f (minimizer f)`. -/
theorem half_mul_norm_sub_minimizer_sq_le (hf : IsSmoothStronglyConvex L m f) (x : E) :
    m / 2 * ‖x - minimizer f‖ ^ 2 ≤ f x - f (minimizer f) :=
  hf.strongConvexOn.half_mul_norm_sub_sq_le_of_isMin hf.isMinOn_minimizer x

/-- Quadratic upper bound `f x - f (minimizer f) ≤ (L / 2) ‖x - minimizer f‖ ^ 2`. -/
theorem sub_minimizer_le_half_mul_norm_sub_sq (hf : IsSmoothStronglyConvex L m f) (x : E) :
    f x - f (minimizer f) ≤ L / 2 * ‖x - minimizer f‖ ^ 2 :=
  hf.hasLipschitzGrad.sub_le_half_mul_norm_sub_sq_of_isMin hf.isMinOn_minimizer x

end IsSmoothStronglyConvex

/-! ### Effective Curvature `c(x, y)` -/

/-- The effective secant curvature `c(x, y) = ‖∇ f x - ∇ f y‖ / ‖x - y‖` between two points. -/
def effectiveCurvature (f : E → ℝ) (x y : E) : ℝ :=
  ‖∇ f x - ∇ f y‖ / ‖x - y‖

theorem effectiveCurvature_def (f : E → ℝ) (x y : E) :
    effectiveCurvature f x y = ‖∇ f x - ∇ f y‖ / ‖x - y‖ := by
  rfl

@[simp]
theorem effectiveCurvature_self (f : E → ℝ) (x : E) :
    effectiveCurvature f x x = 0 := by
  simp [effectiveCurvature]

theorem effectiveCurvature_comm (f : E → ℝ) (x y : E) :
    effectiveCurvature f x y = effectiveCurvature f y x := by
  simp only [effectiveCurvature, norm_sub_rev (∇ f x) (∇ f y), norm_sub_rev x y]

/-- Equation `\eqref{ineq:effective-curvature}`: for `f ∈ \mathcal{S}(L, m)` and `x ≠ y`,
`m ≤ c(x, y) ≤ L`. -/
theorem IsSmoothStronglyConvex.effectiveCurvature_mem_Icc {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {x y : E} (hne : x ≠ y) :
    effectiveCurvature f x y ∈ Icc m L := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [mem_Icc, effectiveCurvature_def, le_div_iff₀ hpos, div_le_iff₀ hpos]
  exact ⟨hf.mul_norm_le_norm_grad_sub x y, hf.norm_grad_sub_le x y⟩

/-! ### Convergence Rate Functions and NAG-Free Recurrences -/

/-- Gradient-descent contraction factor `r_{\mathrm{GD}}(z) = (z - 1) / z`. -/
def gdRate (z : ℝ) : ℝ :=
  (z - 1) / z

theorem gdRate_def (z : ℝ) : gdRate z = (z - 1) / z := by rfl

@[simp, grind =]
theorem gdRate_apply (z : ℝ) : gdRate z = (z - 1) / z := by rfl

/-- Accelerated contraction factor `r_{\mathrm{acc}}(z) = (√z - 1) / √z`. -/
def accRate (z : ℝ) : ℝ :=
  (Real.sqrt z - 1) / Real.sqrt z

theorem accRate_def (z : ℝ) : accRate z = (Real.sqrt z - 1) / Real.sqrt z := by rfl

@[simp, grind =]
theorem accRate_apply (z : ℝ) : accRate z = (Real.sqrt z - 1) / Real.sqrt z := by rfl

/-- Rate increment `\delta(p) = 1 / (p - 1)`. -/
def rateIncr (p : ℝ) : ℝ :=
  1 / (p - 1)

theorem rateIncr_def (p : ℝ) : rateIncr p = 1 / (p - 1) := by rfl

@[simp, grind =]
theorem rateIncr_apply (p : ℝ) : rateIncr p = 1 / (p - 1) := by rfl

theorem one_add_rateIncr_inv {p : ℝ} (hp : 1 < p) :
    (1 + rateIncr p)⁻¹ = gdRate p := by
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp0 : p ≠ 0 := by linarith
  rw [rateIncr_apply, gdRate_apply]
  field_simp
  ring

theorem one_add_rateIncr_sqrt_inv {z : ℝ} (hz : 1 < z) :
    (1 + rateIncr (Real.sqrt z))⁻¹ = accRate z := by
  have hsq : 1 < Real.sqrt z := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hz
  rw [one_add_rateIncr_inv hsq, gdRate_apply, accRate_apply]

/-- Momentum extrapolation coefficient `\beta(LBar, s) = (√LBar - √s) / (√LBar + √s)`. -/
def nagFreeMomentum (LBar s : ℝ) : ℝ :=
  (Real.sqrt LBar - Real.sqrt s) / (Real.sqrt LBar + Real.sqrt s)

theorem nagFreeMomentum_def (LBar s : ℝ) :
    nagFreeMomentum LBar s = (Real.sqrt LBar - Real.sqrt s) / (Real.sqrt LBar + Real.sqrt s) := by
  rfl

theorem nagFreeMomentum_eq_div_cond {LBar s : ℝ} (hL : 0 ≤ LBar) (hs : 0 < s) :
    nagFreeMomentum LBar s = (Real.sqrt (LBar / s) - 1) / (Real.sqrt (LBar / s) + 1) := by
  have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  rw [nagFreeMomentum_def, Real.sqrt_div hL]
  field_simp

theorem nagFreeMomentum_nonneg {LBar s : ℝ} (hle : s ≤ LBar) :
    0 ≤ nagFreeMomentum LBar s := by
  rw [nagFreeMomentum_def]
  have h1 : Real.sqrt s ≤ Real.sqrt LBar := Real.sqrt_le_sqrt hle
  exact div_nonneg (sub_nonneg.mpr h1) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem nagFreeMomentum_lt_one {s : ℝ} (LBar : ℝ) (hs : 0 < s) :
    nagFreeMomentum LBar s < 1 := by
  rw [nagFreeMomentum_def]
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hden : 0 < Real.sqrt LBar + Real.sqrt s := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hsq
  rw [div_lt_one hden]
  linarith

@[simp]
theorem nagFreeMomentum_self (L : ℝ) :
    nagFreeMomentum L L = 0 := by
  simp [nagFreeMomentum]

/-- Pure gradient-descent half-step `y_{t+1} = x_t - LBar⁻¹ • ∇ f x_t`. -/
def nagFreeDescentStep (f : E → ℝ) (LBar : ℝ) (x : E) : E :=
  x - LBar⁻¹ • ∇ f x

theorem nagFreeDescentStep_def (f : E → ℝ) (LBar : ℝ) (x : E) :
    nagFreeDescentStep f LBar x = x - LBar⁻¹ • ∇ f x := by
  rfl

@[simp, grind =]
theorem nagFreeDescentStep_apply (f : E → ℝ) (LBar : ℝ) (x : E) :
    nagFreeDescentStep f LBar x = x - LBar⁻¹ • ∇ f x := by
  rfl

/-- Momentum extrapolation half-step `x_{t+1} = y_{t+1} + \beta(LBar, s) • (y_{t+1} - y_t)`. -/
def nagFreeExtrapStep {V : Type*} [AddCommGroup V] [Module ℝ V] (LBar s : ℝ) (yNext y : V) : V :=
  yNext + nagFreeMomentum LBar s • (yNext - y)

theorem nagFreeExtrapStep_def {V : Type*} [AddCommGroup V] [Module ℝ V] (LBar s : ℝ)
    (yNext y : V) :
    nagFreeExtrapStep LBar s yNext y = yNext + nagFreeMomentum LBar s • (yNext - y) := by
  rfl

@[simp, grind =]
theorem nagFreeExtrapStep_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (LBar s : ℝ)
    (yNext y : V) :
    nagFreeExtrapStep LBar s yNext y = yNext + nagFreeMomentum LBar s • (yNext - y) := by
  rfl

/-- Combined state `((x_t, y_t), m_t)` generated by the constant-`\bar{L}` NAG-free recurrence
(precursor to `\label{alg:nag-free}`), starting from `x_0 = y_0 = x₀` and `m_0 = m₀`, and
guarding the stationary case `x_{t+1} = x_t` where the secant denominator vanishes. -/
def nagFreeState (f : E → ℝ) (LBar : ℝ) (x₀ : E) (m₀ : ℝ) : ℕ → (E × E) × ℝ
  | 0 => ((x₀, x₀), m₀)
  | t + 1 =>
    let st := nagFreeState f LBar x₀ m₀ t
    let x := st.1.1
    let y := st.1.2
    let mt := st.2
    let yNext := nagFreeDescentStep f LBar x
    let xNext := nagFreeExtrapStep LBar mt yNext y
    let mNext := by
      classical
      exact if xNext = x then mt else min mt (effectiveCurvature f xNext x)
    ((xNext, yNext), mNext)

/-- Iterate `x_t` of the constant-`\bar{L}` NAG-free recurrence (`nagFreeState`). -/
def nagFreeX (f : E → ℝ) (LBar : ℝ) (x₀ : E) (m₀ : ℝ) (t : ℕ) : E :=
  (nagFreeState f LBar x₀ m₀ t).1.1

/-- Descent iterate `y_t` of the constant-`\bar{L}` NAG-free recurrence (`nagFreeState`). -/
def nagFreeY (f : E → ℝ) (LBar : ℝ) (x₀ : E) (m₀ : ℝ) (t : ℕ) : E :=
  (nagFreeState f LBar x₀ m₀ t).1.2

/-- Strong-convexity estimate `m_t` of the constant-`\bar{L}` NAG-free recurrence
(`nagFreeState`). -/
def nagFreeM (f : E → ℝ) (LBar : ℝ) (x₀ : E) (m₀ : ℝ) (t : ℕ) : ℝ :=
  (nagFreeState f LBar x₀ m₀ t).2

@[simp]
theorem nagFreeX_zero (f : E → ℝ) (LBar : ℝ) (x₀ : E) (m₀ : ℝ) :
    nagFreeX f LBar x₀ m₀ 0 = x₀ := by rfl

@[simp]
theorem nagFreeY_zero (f : E → ℝ) (LBar : ℝ) (x₀ : E) (m₀ : ℝ) :
    nagFreeY f LBar x₀ m₀ 0 = x₀ := by rfl

@[simp]
theorem nagFreeM_zero (f : E → ℝ) (LBar : ℝ) (x₀ : E) (m₀ : ℝ) :
    nagFreeM f LBar x₀ m₀ 0 = m₀ := by rfl

@[simp]
theorem nagFreeY_succ (f : E → ℝ) (LBar : ℝ) (x₀ : E) (m₀ : ℝ) (t : ℕ) :
    nagFreeY f LBar x₀ m₀ (t + 1) = nagFreeDescentStep f LBar (nagFreeX f LBar x₀ m₀ t) := by rfl

@[simp]
theorem nagFreeX_succ (f : E → ℝ) (LBar : ℝ) (x₀ : E) (m₀ : ℝ) (t : ℕ) :
    nagFreeX f LBar x₀ m₀ (t + 1) =
      nagFreeExtrapStep LBar (nagFreeM f LBar x₀ m₀ t)
        (nagFreeY f LBar x₀ m₀ (t + 1)) (nagFreeY f LBar x₀ m₀ t) := by rfl

theorem nagFreeM_succ (f : E → ℝ) (LBar : ℝ) (x₀ : E) (m₀ : ℝ) (t : ℕ) :
    nagFreeM f LBar x₀ m₀ (t + 1) =
      by
        classical
        exact if nagFreeX f LBar x₀ m₀ (t + 1) = nagFreeX f LBar x₀ m₀ t then
          nagFreeM f LBar x₀ m₀ t
        else
          min (nagFreeM f LBar x₀ m₀ t)
            (effectiveCurvature f (nagFreeX f LBar x₀ m₀ (t + 1)) (nagFreeX f LBar x₀ m₀ t)) := by
  rfl

theorem nagFreeM_succ_of_ne (f : E → ℝ) (LBar : ℝ) (x₀ : E) (m₀ : ℝ) {t : ℕ}
    (hne : nagFreeX f LBar x₀ m₀ (t + 1) ≠ nagFreeX f LBar x₀ m₀ t) :
    nagFreeM f LBar x₀ m₀ (t + 1) =
      min (nagFreeM f LBar x₀ m₀ t)
        (effectiveCurvature f (nagFreeX f LBar x₀ m₀ (t + 1)) (nagFreeX f LBar x₀ m₀ t)) := by
  classical
  rw [nagFreeM_succ]
  split_ifs with hEq
  · exact (hne hEq).elim
  · rfl

/-- The online curvature estimates `m_t` of the constant-`\bar{L}` NAG-free recurrence
(`nagFreeState`) are monotonically nonincreasing. -/
theorem antitone_nagFreeM (f : E → ℝ) (LBar : ℝ) (x₀ : E) (m₀ : ℝ) :
    Antitone (nagFreeM f LBar x₀ m₀) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  classical
  rw [nagFreeM_succ]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- For `f ∈ \mathcal{S}(L, m)` and `m₀ ∈ [m, L]` (such as `m₀ = c(x₀, y)` for any `y ≠ x₀`),
every estimate `m_t` of the constant-`\bar{L}` NAG-free recurrence (`nagFreeState`) lies in
`[m, L]`. -/
theorem IsSmoothStronglyConvex.nagFreeM_mem_Icc {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (LBar : ℝ) (x₀ : E) {m₀ : ℝ} (hm₀ : m₀ ∈ Icc m L) :
    ∀ t : ℕ, nagFreeM f LBar x₀ m₀ t ∈ Icc m L := by
  intro t
  induction t with
  | zero => simpa using hm₀
  | succ t ih =>
    classical
    rw [nagFreeM_succ]
    split_ifs with hEq
    · exact ih
    · have hc := hf.effectiveCurvature_mem_Icc hEq
      exact ⟨le_min ih.1 hc.1, (min_le_left _ _).trans ih.2⟩

/-- Combined state `((x_t, y_t), m_t)` of the constant-`\bar{L}` NAG-free recurrence with
geometric-decay enforcement: if `c_{t+1} < m_t` (with `x_{t+1} ≠ x_t`), set
`m_{t+1} = min(c_{t+1}, m_t / γ)`, else `m_t`. -/
def nagFreeGeomState (f : E → ℝ) (LBar γ : ℝ) (x₀ : E) (m₀ : ℝ) : ℕ → (E × E) × ℝ
  | 0 => ((x₀, x₀), m₀)
  | t + 1 =>
    let st := nagFreeGeomState f LBar γ x₀ m₀ t
    let x := st.1.1
    let y := st.1.2
    let mt := st.2
    let yNext := nagFreeDescentStep f LBar x
    let xNext := nagFreeExtrapStep LBar mt yNext y
    let mNext := by
      classical
      exact if xNext = x then mt else
        let c := effectiveCurvature f xNext x
        if c < mt then min c (mt / γ) else mt
    ((xNext, yNext), mNext)

/-- Iterate `x_t` of geometric-decay NAG-free. -/
def nagFreeGeomX (f : E → ℝ) (LBar γ : ℝ) (x₀ : E) (m₀ : ℝ) (t : ℕ) : E :=
  (nagFreeGeomState f LBar γ x₀ m₀ t).1.1

/-- Descent iterate `y_t` of geometric-decay NAG-free. -/
def nagFreeGeomY (f : E → ℝ) (LBar γ : ℝ) (x₀ : E) (m₀ : ℝ) (t : ℕ) : E :=
  (nagFreeGeomState f LBar γ x₀ m₀ t).1.2

/-- Strong-convexity estimate `m_t` of geometric-decay NAG-free. -/
def nagFreeGeomM (f : E → ℝ) (LBar γ : ℝ) (x₀ : E) (m₀ : ℝ) (t : ℕ) : ℝ :=
  (nagFreeGeomState f LBar γ x₀ m₀ t).2

@[simp]
theorem nagFreeGeomX_zero (f : E → ℝ) (LBar γ : ℝ) (x₀ : E) (m₀ : ℝ) :
    nagFreeGeomX f LBar γ x₀ m₀ 0 = x₀ := by rfl

@[simp]
theorem nagFreeGeomY_zero (f : E → ℝ) (LBar γ : ℝ) (x₀ : E) (m₀ : ℝ) :
    nagFreeGeomY f LBar γ x₀ m₀ 0 = x₀ := by rfl

@[simp]
theorem nagFreeGeomM_zero (f : E → ℝ) (LBar γ : ℝ) (x₀ : E) (m₀ : ℝ) :
    nagFreeGeomM f LBar γ x₀ m₀ 0 = m₀ := by rfl

@[simp]
theorem nagFreeGeomY_succ (f : E → ℝ) (LBar γ : ℝ) (x₀ : E) (m₀ : ℝ) (t : ℕ) :
    nagFreeGeomY f LBar γ x₀ m₀ (t + 1) =
      nagFreeDescentStep f LBar (nagFreeGeomX f LBar γ x₀ m₀ t) := by rfl

@[simp]
theorem nagFreeGeomX_succ (f : E → ℝ) (LBar γ : ℝ) (x₀ : E) (m₀ : ℝ) (t : ℕ) :
    nagFreeGeomX f LBar γ x₀ m₀ (t + 1) =
      nagFreeExtrapStep LBar (nagFreeGeomM f LBar γ x₀ m₀ t)
        (nagFreeGeomY f LBar γ x₀ m₀ (t + 1)) (nagFreeGeomY f LBar γ x₀ m₀ t) := by rfl

theorem nagFreeGeomM_succ (f : E → ℝ) (LBar γ : ℝ) (x₀ : E) (m₀ : ℝ) (t : ℕ) :
    nagFreeGeomM f LBar γ x₀ m₀ (t + 1) =
      by
        classical
        exact if nagFreeGeomX f LBar γ x₀ m₀ (t + 1) = nagFreeGeomX f LBar γ x₀ m₀ t then
          nagFreeGeomM f LBar γ x₀ m₀ t
        else if effectiveCurvature f
            (nagFreeGeomX f LBar γ x₀ m₀ (t + 1)) (nagFreeGeomX f LBar γ x₀ m₀ t) <
            nagFreeGeomM f LBar γ x₀ m₀ t then
          min (effectiveCurvature f
            (nagFreeGeomX f LBar γ x₀ m₀ (t + 1)) (nagFreeGeomX f LBar γ x₀ m₀ t))
            (nagFreeGeomM f LBar γ x₀ m₀ t / γ)
        else
          nagFreeGeomM f LBar γ x₀ m₀ t := by
  rfl

/-- Unified predicate for a constant-`\bar{L}` NAG-free trajectory `(x, y, mEst)` driven by
nonincreasing positive estimates `mEst` initialized in `[m, L]` that update only on strict secant
decrease `c_{t+1} < m_t` and satisfy `m_{t+1} ≤ c_{t+1}` whenever `c_{t+1} < m_t`. Both
`nagFreeState` and geometric-decay `nagFreeGeomState` satisfy this predicate. -/
def IsNagFreeTrajectory (L : ℝ) (f : E → ℝ) (LBar : ℝ) (x y : ℕ → E) (mEst : ℕ → ℝ) : Prop :=
  y 0 = x 0 ∧
    (∀ t : ℕ, y (t + 1) = nagFreeDescentStep f LBar (x t)) ∧
    (∀ t : ℕ, x (t + 1) = nagFreeExtrapStep LBar (mEst t) (y (t + 1)) (y t)) ∧
    Antitone mEst ∧
    mEst 0 ≤ L ∧
    (∀ t : ℕ, 0 < mEst t) ∧
    (∀ t : ℕ, mEst (t + 1) < mEst t →
      x (t + 1) ≠ x t ∧ effectiveCurvature f (x (t + 1)) (x t) < mEst t ∧
        mEst (t + 1) ≤ effectiveCurvature f (x (t + 1)) (x t)) ∧
    (∀ t : ℕ, x (t + 1) ≠ x t → effectiveCurvature f (x (t + 1)) (x t) < mEst t →
      mEst (t + 1) ≤ effectiveCurvature f (x (t + 1)) (x t))

theorem isNagFreeTrajectory_def (L : ℝ) (f : E → ℝ) (LBar : ℝ) (x y : ℕ → E)
    (mEst : ℕ → ℝ) :
    IsNagFreeTrajectory L f LBar x y mEst =
      (y 0 = x 0 ∧
        (∀ t : ℕ, y (t + 1) = nagFreeDescentStep f LBar (x t)) ∧
        (∀ t : ℕ, x (t + 1) = nagFreeExtrapStep LBar (mEst t) (y (t + 1)) (y t)) ∧
        Antitone mEst ∧
        mEst 0 ≤ L ∧
        (∀ t : ℕ, 0 < mEst t) ∧
        (∀ t : ℕ, mEst (t + 1) < mEst t →
          x (t + 1) ≠ x t ∧ effectiveCurvature f (x (t + 1)) (x t) < mEst t ∧
            mEst (t + 1) ≤ effectiveCurvature f (x (t + 1)) (x t)) ∧
        (∀ t : ℕ, x (t + 1) ≠ x t → effectiveCurvature f (x (t + 1)) (x t) < mEst t →
          mEst (t + 1) ≤ effectiveCurvature f (x (t + 1)) (x t))) := by
  rfl

/-- The constant-`\bar{L}` NAG-free recurrence (`nagFreeState`) produces a valid
`IsNagFreeTrajectory` whenever `m₀ ∈ [m, L]`. -/
theorem IsSmoothStronglyConvex.isNagFreeTrajectory_nagFree {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (LBar : ℝ) (x₀ : E) {m₀ : ℝ} (hm₀ : m₀ ∈ Icc m L) :
    IsNagFreeTrajectory L f LBar (nagFreeX f LBar x₀ m₀) (nagFreeY f LBar x₀ m₀)
      (nagFreeM f LBar x₀ m₀) := by
  rw [isNagFreeTrajectory_def]
  refine ⟨rfl, fun _ ↦ nagFreeY_succ _ _ _ _ _, fun _ ↦ nagFreeX_succ _ _ _ _ _,
    antitone_nagFreeM f LBar x₀ m₀, hm₀.2, ?_, ?_, ?_⟩
  · intro t
    exact hf.strong_pos.trans_le (hf.nagFreeM_mem_Icc LBar x₀ hm₀ t).1
  · intro t hlt
    classical
    rw [nagFreeM_succ] at hlt
    split_ifs at hlt with hEq
    · exact (lt_irrefl _ hlt).elim
    · refine ⟨hEq, ?_, ?_⟩
      · by_contra hge
        push Not at hge
        rw [min_eq_left hge] at hlt
        exact lt_irrefl _ hlt
      · rw [nagFreeM_succ_of_ne f LBar x₀ m₀ hEq]
        exact min_le_right _ _
  · intro t hne _
    rw [nagFreeM_succ_of_ne f LBar x₀ m₀ hne]
    exact min_le_right _ _

/-- Geometric-decay property (weak form `γ > 1` used in `\label{alg:nag-free}` and
`\label{app:global_convergence}`): estimates stay in `[m / γ, ∞)` and decay by at least `γ`
whenever they strictly decrease. -/
def SatisfiesGeometricUpdateWeak (m γ : ℝ) (mEst : ℕ → ℝ) : Prop :=
  1 < γ ∧ (∀ t : ℕ, m / γ ≤ mEst t) ∧
    ∀ t : ℕ, mEst (t + 1) < mEst t → m / γ ≤ mEst (t + 1) ∧ mEst (t + 1) ≤ mEst t / γ

theorem satisfiesGeometricUpdateWeak_def (m γ : ℝ) (mEst : ℕ → ℝ) :
    SatisfiesGeometricUpdateWeak m γ mEst =
      (1 < γ ∧ (∀ t : ℕ, m / γ ≤ mEst t) ∧
        ∀ t : ℕ, mEst (t + 1) < mEst t → m / γ ≤ mEst (t + 1) ∧ mEst (t + 1) ≤ mEst t / γ) := by
  rfl

@[simp, grind =]
theorem satisfiesGeometricUpdateWeak_iff {m γ : ℝ} {mEst : ℕ → ℝ} :
    SatisfiesGeometricUpdateWeak m γ mEst ↔
      1 < γ ∧ (∀ t : ℕ, m / γ ≤ mEst t) ∧
        ∀ t : ℕ, mEst (t + 1) < mEst t → m / γ ≤ mEst (t + 1) ∧ mEst (t + 1) ≤ mEst t / γ := by
  rfl

/-- Geometric-decay property with `2 ≤ γ` (precursor to `SatisfiesGeometricUpdateWeak` and
`\label{alg:nag-free}`, which use `γ > 1`): whenever `m_{t+1} < m_t`,
`m / γ ≤ m_{t+1} ≤ m_t / γ` (with `m / γ ≤ m_t` for all `t`). -/
def SatisfiesGeometricUpdate (m γ : ℝ) (mEst : ℕ → ℝ) : Prop :=
  2 ≤ γ ∧ (∀ t : ℕ, m / γ ≤ mEst t) ∧
    ∀ t : ℕ, mEst (t + 1) < mEst t → m / γ ≤ mEst (t + 1) ∧ mEst (t + 1) ≤ mEst t / γ

theorem satisfiesGeometricUpdate_def (m γ : ℝ) (mEst : ℕ → ℝ) :
    SatisfiesGeometricUpdate m γ mEst =
      (2 ≤ γ ∧ (∀ t : ℕ, m / γ ≤ mEst t) ∧
        ∀ t : ℕ, mEst (t + 1) < mEst t → m / γ ≤ mEst (t + 1) ∧ mEst (t + 1) ≤ mEst t / γ) := by
  rfl

@[simp, grind =]
theorem satisfiesGeometricUpdate_iff {m γ : ℝ} {mEst : ℕ → ℝ} :
    SatisfiesGeometricUpdate m γ mEst ↔
      2 ≤ γ ∧ (∀ t : ℕ, m / γ ≤ mEst t) ∧
        ∀ t : ℕ, mEst (t + 1) < mEst t → m / γ ≤ mEst (t + 1) ∧ mEst (t + 1) ≤ mEst t / γ := by
  rfl

theorem SatisfiesGeometricUpdate.toWeak {m γ : ℝ} {mEst : ℕ → ℝ}
    (h : SatisfiesGeometricUpdate m γ mEst) : SatisfiesGeometricUpdateWeak m γ mEst := by
  rw [satisfiesGeometricUpdate_iff] at h
  rw [satisfiesGeometricUpdateWeak_iff]
  exact ⟨by linarith [h.1], h.2.1, h.2.2⟩

/-- Geometric-decay NAG-free (`nagFreeGeomState`) satisfies both `IsNagFreeTrajectory` and
`SatisfiesGeometricUpdateWeak m γ` unconditionally for any `γ > 1` and `m₀ ∈ [m, L]`. -/
theorem IsSmoothStronglyConvex.nagFreeGeom_trajectory_and_update {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (LBar : ℝ) {γ : ℝ} (hγ : 1 < γ) (x₀ : E) {m₀ : ℝ}
    (hm₀ : m₀ ∈ Icc m L) :
    IsNagFreeTrajectory L f LBar (nagFreeGeomX f LBar γ x₀ m₀) (nagFreeGeomY f LBar γ x₀ m₀)
      (nagFreeGeomM f LBar γ x₀ m₀) ∧
      SatisfiesGeometricUpdateWeak m γ (nagFreeGeomM f LBar γ x₀ m₀) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hbounds : ∀ t : ℕ, m / γ ≤ nagFreeGeomM f LBar γ x₀ m₀ t ∧
      nagFreeGeomM f LBar γ x₀ m₀ t ≤ L ∧
      (t ≠ 0 → 0 ≤ nagFreeGeomM f LBar γ x₀ m₀ (t - 1) - nagFreeGeomM f LBar γ x₀ m₀ t) := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, hm₀.2, fun h ↦ (h rfl).elim⟩
      have : m / γ ≤ m := div_le_self hf.strong_pos.le hγ.le
      exact this.trans hm₀.1
    | succ t ih =>
      classical
      rw [nagFreeGeomM_succ]
      split_ifs with hEq hlt
      · exact ⟨ih.1, ih.2.1, fun _ ↦ sub_nonneg.mpr le_rfl⟩
      · have hc := hf.effectiveCurvature_mem_Icc hEq
        have hmt_gt_m : m < nagFreeGeomM f LBar γ x₀ m₀ t := hc.1.trans_lt hlt
        have hdiv_ge : m / γ ≤ nagFreeGeomM f LBar γ x₀ m₀ t / γ := by gcongr
        have hc_ge : m / γ ≤ effectiveCurvature f
            (nagFreeGeomX f LBar γ x₀ m₀ (t + 1)) (nagFreeGeomX f LBar γ x₀ m₀ t) :=
          (div_le_self hf.strong_pos.le hγ.le).trans hc.1
        have hmt_pos : 0 < nagFreeGeomM f LBar γ x₀ m₀ t := hf.strong_pos.trans hmt_gt_m
        have hle_mt : min (effectiveCurvature f
            (nagFreeGeomX f LBar γ x₀ m₀ (t + 1)) (nagFreeGeomX f LBar γ x₀ m₀ t))
            (nagFreeGeomM f LBar γ x₀ m₀ t / γ) ≤ nagFreeGeomM f LBar γ x₀ m₀ t :=
          (min_le_right _ _).trans (div_le_self hmt_pos.le hγ.le)
        exact ⟨le_min hc_ge hdiv_ge, hle_mt.trans ih.2.1, fun _ ↦ sub_nonneg.mpr hle_mt⟩
      · exact ⟨ih.1, ih.2.1, fun _ ↦ sub_nonneg.mpr le_rfl⟩
  have hant : Antitone (nagFreeGeomM f LBar γ x₀ m₀) := by
    refine antitone_nat_of_succ_le fun t ↦ ?_
    have h := (hbounds (t + 1)).2.2 (Nat.succ_ne_zero t)
    simpa using sub_nonneg.mp h
  rw [isNagFreeTrajectory_def, satisfiesGeometricUpdateWeak_iff]
  constructor
  · refine ⟨nagFreeGeomY_zero f LBar γ x₀ m₀, nagFreeGeomY_succ f LBar γ x₀ m₀,
      nagFreeGeomX_succ f LBar γ x₀ m₀, hant, hm₀.2, ?_, ?_, ?_⟩
    · intro t
      exact (div_pos hf.strong_pos hγ0).trans_le (hbounds t).1
    · intro t hlt
      classical
      have hlt' := hlt
      rw [nagFreeGeomM_succ] at hlt' ⊢
      split_ifs at hlt' ⊢ with hEq hclt
      · exact (lt_irrefl _ hlt').elim
      · exact ⟨hEq, hclt, min_le_left _ _⟩
      · exact (lt_irrefl _ hlt').elim
    · intro t hne hclt
      classical
      rw [nagFreeGeomM_succ]
      split_ifs with hEq
      · exact (hne hEq).elim
      · exact min_le_left _ _
  · refine ⟨hγ, fun t ↦ (hbounds t).1, fun t hlt ↦ ⟨(hbounds (t + 1)).1, ?_⟩⟩
    classical
    have hlt' := hlt
    rw [nagFreeGeomM_succ] at hlt' ⊢
    split_ifs at hlt' ⊢ with hEq hclt
    · exact (lt_irrefl _ hlt').elim
    · exact min_le_right _ _
    · exact (lt_irrefl _ hlt').elim

/-- For `γ ≥ 2` and `m₀ ∈ [m, L]`, `nagFreeGeomM` satisfies `SatisfiesGeometricUpdate`. -/
theorem IsSmoothStronglyConvex.satisfiesGeometricUpdate_nagFreeGeom {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (LBar : ℝ) {γ : ℝ} (hγ : 2 ≤ γ) (x₀ : E) {m₀ : ℝ}
    (hm₀ : m₀ ∈ Icc m L) :
    SatisfiesGeometricUpdate m γ (nagFreeGeomM f LBar γ x₀ m₀) := by
  have hw := (hf.nagFreeGeom_trajectory_and_update LBar (by linarith) x₀ hm₀).2
  rw [satisfiesGeometricUpdateWeak_iff] at hw
  rw [satisfiesGeometricUpdate_iff]
  exact ⟨hγ, hw.2.1, hw.2.2⟩

/-- Sufficient-decrease test `f (x - L'⁻¹ • ∇ f x) - f x ≤ -(1 / (2 * L')) * ‖∇ f x‖ ^ 2` used in
`\label{alg:nag-free}` (`sections/sec_nag-free.tex:37`) and `\eqref{ineq:sm-gc-NEST-dl}`. -/
def satisfiesBacktrackDecrease (f : E → ℝ) (x : E) (L' : ℝ) : Prop :=
  f (nagFreeDescentStep f L' x) - f x ≤ -(1 / (2 * L')) * ‖∇ f x‖ ^ 2

theorem satisfiesBacktrackDecrease_def (f : E → ℝ) (x : E) (L' : ℝ) :
    satisfiesBacktrackDecrease f x L' =
      (f (nagFreeDescentStep f L' x) - f x ≤ -(1 / (2 * L')) * ‖∇ f x‖ ^ 2) := by
  rfl

/-- Smoothed log-sum-exp sandwich (`sections/sec_numerical_experiments.tex:123-131`): for any
nonempty finite index set `s`, `p : ι → ℝ`, and `θ > 0`,
`s.sup' hs p ≤ θ * log (∑ i ∈ s, exp (p i / θ)) ≤ s.sup' hs p + θ * log s.card`. -/
theorem logSumExp_sandwich {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (p : ι → ℝ) {θ : ℝ}
    (hθ : 0 < θ) :
    s.sup' hs p ≤ θ * Real.log (∑ i ∈ s, Real.exp (p i / θ)) ∧
      θ * Real.log (∑ i ∈ s, Real.exp (p i / θ)) ≤ s.sup' hs p + θ * Real.log s.card := by
  set M := s.sup' hs p
  obtain ⟨i₀, hi₀, hMi₀⟩ := Finset.exists_mem_eq_sup' hs p
  have hMi₀' : M = p i₀ := hMi₀
  have hsum_pos : 0 < ∑ i ∈ s, Real.exp (p i / θ) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) hs
  constructor
  · have hle : Real.exp (M / θ) ≤ ∑ i ∈ s, Real.exp (p i / θ) := by
      rw [hMi₀']
      exact Finset.single_le_sum (f := fun i ↦ Real.exp (p i / θ))
        (fun i _ ↦ (Real.exp_pos _).le) hi₀
    have hlog := Real.log_le_log (Real.exp_pos _) hle
    rw [Real.log_exp] at hlog
    exact (div_le_iff₀' hθ).mp hlog
  · have hle : ∑ i ∈ s, Real.exp (p i / θ) ≤ s.card * Real.exp (M / θ) := by
      calc
        ∑ i ∈ s, Real.exp (p i / θ) ≤ ∑ _i ∈ s, Real.exp (M / θ) := by
          refine Finset.sum_le_sum fun i hi ↦ Real.exp_le_exp.mpr ?_
          exact div_le_div_of_nonneg_right (Finset.le_sup' p hi) hθ.le
        _ = s.card * Real.exp (M / θ) := by simp
    have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    have hlog := Real.log_le_log hsum_pos hle
    rw [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hθ.le
    have hθ_ne : θ ≠ 0 := hθ.ne'
    have hcancel : θ * (Real.log s.card + M / θ) = M + θ * Real.log s.card := by
      field_simp
      ring
    linarith

end ObjectiveClass

/-! ### Hessian Spectral Decomposition and Local-Acceleration Assumptions -/

section LocalAssumptions

/-- Hessian operator `\nabla^2 f(x) : E →L[ℝ] E` defined as `fderiv ℝ (∇ f) x`. -/
def hessianOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x : E) : E →L[ℝ] E :=
  fderiv ℝ (∇ f) x

theorem hessianOp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x : E) : hessianOp f x = fderiv ℝ (∇ f) x := by
  rfl

/-- Symmetry of `hessianOp f x` when `f` is globally differentiable and `∇ f` is differentiable at
`x`, proved via Schwarz's theorem (`second_derivative_symmetric`). -/
theorem isSymmetric_hessianOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : E} (hf : Differentiable ℝ f)
    (hgrad : DifferentiableAt ℝ (∇ f) x) :
    (hessianOp f x).toLinearMap.IsSymmetric := by
  have hf' : ∀ y : E, HasFDerivAt f (innerSL ℝ (∇ f y)) y := fun y ↦
    (hasGradientAt_iff_hasFDerivAt.mp (hf y).hasGradientAt).congr_fderiv
      (by ext w; simp)
  have hx' : HasFDerivAt (fun y : E ↦ innerSL ℝ (∇ f y))
      ((innerSL ℝ (E := E)).comp (hessianOp f x)) x :=
    (innerSL ℝ (E := E)).hasFDerivAt.comp x (hessianOp_def f x ▸ hgrad.hasFDerivAt)
  intro v w
  have hsym := second_derivative_symmetric hf' hx' v w
  change ⟪(hessianOp f x).toLinearMap v, w⟫_ℝ = ⟪(hessianOp f x).toLinearMap w, v⟫_ℝ at hsym
  exact hsym.trans (real_inner_comm v ((hessianOp f x).toLinearMap w))

/-- Lipschitz-Hessian (`α_H = 1`) specialization of `\label{ass:locally-smooth-hessian}`:
`∃ L_H > 0, ∃ ε_H > 0`, on `‖x - xStar‖ ≤ ε_H`, `∇ f` is differentiable and
`‖∇^2 f(x) - ∇^2 f(xStar)‖ ≤ L_H * ‖x - xStar‖`. -/
def HasLocallyLipschitzHessianAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (xStar : E) : Prop :=
  ∃ L_H > 0, ∃ ε_H > 0, ∀ x : E, ‖x - xStar‖ ≤ ε_H →
    DifferentiableAt ℝ (∇ f) x ∧ ‖hessianOp f x - hessianOp f xStar‖ ≤ L_H * ‖x - xStar‖

theorem hasLocallyLipschitzHessianAt_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (xStar : E) :
    HasLocallyLipschitzHessianAt f xStar =
      (∃ L_H > 0, ∃ ε_H > 0, ∀ x : E, ‖x - xStar‖ ≤ ε_H →
        DifferentiableAt ℝ (∇ f) x ∧ ‖hessianOp f x - hessianOp f xStar‖ ≤ L_H * ‖x - xStar‖) := by
  rfl

@[simp, grind =]
theorem hasLocallyLipschitzHessianAt_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {xStar : E} :
    HasLocallyLipschitzHessianAt f xStar ↔
      ∃ L_H > 0, ∃ ε_H > 0, ∀ x : E, ‖x - xStar‖ ≤ ε_H →
        DifferentiableAt ℝ (∇ f) x ∧ ‖hessianOp f x - hessianOp f xStar‖ ≤ L_H * ‖x - xStar‖ := by
  rfl

theorem HasLocallyLipschitzHessianAt.differentiableAt_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {xStar : E}
    (h : HasLocallyLipschitzHessianAt f xStar) : DifferentiableAt ℝ (∇ f) xStar := by
  rw [hasLocallyLipschitzHessianAt_iff] at h
  obtain ⟨_, _, ε_H, hε, hlip⟩ := h
  exact (hlip xStar (by simp [hε.le])).1

/-- Eigenvalues of `hessianOp f x` on `EuclideanSpace ℝ (Fin d)` ordered nondecreasingly
(`\lambda_0 ≤ \lambda_1 ≤ … ≤ \lambda_{d-1}`), defaulting to `0` if `hessianOp f x` is not
symmetric. -/
def hessianEigenvalues {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  by
    classical
    exact if hSym : (hessianOp f x).toLinearMap.IsSymmetric then
      fun i ↦ hSym.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)) i.rev
    else fun _ ↦ 0

/-- Orthonormal eigenbasis of `hessianOp f x` on `EuclideanSpace ℝ (Fin d)` aligned with the
nondecreasingly ordered `hessianEigenvalues f x`, defaulting to the standard basis if `hessianOp`
is not symmetric. -/
def hessianEigenbasis {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  by
    classical
    exact if hSym : (hessianOp f x).toLinearMap.IsSymmetric then
      (hSym.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))).reindex
        Fin.revPerm
    else EuclideanSpace.basisFun (Fin d) ℝ

/-- Coordinate `x_{i}` of a vector `v` in the orthonormal basis `hessianEigenbasis f x`. -/
def eigenCoord {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x v : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : ℝ :=
  (hessianEigenbasis f x).repr v i

theorem eigenCoord_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    eigenCoord f x v i = (hessianEigenbasis f x).repr v i := by
  rfl

theorem eigenCoord_eq_inner {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    eigenCoord f x v i = ⟪hessianEigenbasis f x i, v⟫_ℝ :=
  (hessianEigenbasis f x).repr_apply_apply v i

theorem sum_eigenCoord_sq_eq_norm_sq {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, eigenCoord f x v i ^ 2 = ‖v‖ ^ 2 := by
  simpa [eigenCoord_eq_inner, real_inner_comm] using (hessianEigenbasis f x).sum_sq_inner_left v

theorem monotone_hessianEigenvalues {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hSym : (hessianOp f x).toLinearMap.IsSymmetric) :
    Monotone (hessianEigenvalues f x) := by
  classical
  have hEq : hessianEigenvalues f x =
      fun i : Fin d ↦ hSym.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)) i.rev := by
    simp [hessianEigenvalues, hSym]
  rw [hEq]
  intro i j hij
  exact hSym.eigenvalues_antitone _ (Fin.rev_anti hij)

theorem hessianOp_apply_hessianEigenbasis {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hSym : (hessianOp f x).toLinearMap.IsSymmetric) (i : Fin d) :
    hessianOp f x (hessianEigenbasis f x i) =
      hessianEigenvalues f x i • hessianEigenbasis f x i := by
  classical
  simp only [hessianEigenbasis, hessianEigenvalues, hSym, ↓reduceDIte,
    OrthonormalBasis.coe_reindex, Function.comp_apply, Fin.revPerm_symm, Fin.revPerm_apply]
  exact hSym.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)) i.rev

theorem eigenCoord_hessianOp {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hSym : (hessianOp f x).toLinearMap.IsSymmetric)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    eigenCoord f x (hessianOp f x v) i = hessianEigenvalues f x i * eigenCoord f x v i := by
  have hsym_eq : ⟪hessianEigenbasis f x i, hessianOp f x v⟫_ℝ =
      ⟪hessianOp f x (hessianEigenbasis f x i), v⟫_ℝ :=
    (hSym (hessianEigenbasis f x i) v).symm
  rw [eigenCoord_eq_inner, eigenCoord_eq_inner, hsym_eq,
    hessianOp_apply_hessianEigenbasis hSym i, inner_smul_left]
  simp

/-- For `f ∈ \mathcal{S}(L, m)` with differentiable gradient at `x`, every Hessian eigenvalue
lies in `[m, L]`. -/
theorem IsSmoothStronglyConvex.hessianEigenvalues_mem_Icc {d : ℕ} {L m : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex L m f)
    {x : EuclideanSpace ℝ (Fin d)} (hgrad : DifferentiableAt ℝ (∇ f) x) (i : Fin d) :
    hessianEigenvalues f x i ∈ Icc m L := by
  have hSym := isSymmetric_hessianOp hf.differentiable hgrad
  set u := hessianEigenbasis f x i
  have hu_norm : ‖u‖ = 1 := (hessianEigenbasis f x).orthonormal.1 i
  have hderiv : HasDerivAt (fun t : ℝ ↦ ∇ f (x + t • u)) (hessianOp f x u) 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
    have hf0 : HasFDerivAt (∇ f) (hessianOp f x) (x + (0 : ℝ) • u) := by
      rw [hessianOp_def]
      simpa using hgrad.hasFDerivAt
    exact hf0.comp_hasDerivAt 0 hpath
  have hinner_deriv : HasDerivAt (fun t : ℝ ↦ ⟪∇ f (x + t • u) - ∇ f x, u⟫_ℝ)
      (hessianEigenvalues f x i) 0 := by
    have hsub : HasDerivAt (fun t : ℝ ↦ ∇ f (x + t • u) - ∇ f x) (hessianOp f x u) 0 := by
      simpa using hderiv.sub_const (∇ f x)
    have hin := HasDerivAt.inner ℝ hsub (hasDerivAt_const (0 : ℝ) u)
    have hval : ⟪hessianOp f x u, u⟫_ℝ = hessianEigenvalues f x i := by
      rw [hessianOp_apply_hessianEigenbasis hSym i, inner_smul_left, real_inner_self_eq_norm_sq,
        hu_norm]
      simp
    simpa [hval] using hin
  have hslop_lim : Tendsto
      (fun t : ℝ ↦ t⁻¹ * ⟪∇ f (x + t • u) - ∇ f x, u⟫_ℝ) (𝓝[>] 0)
      (𝓝 (hessianEigenvalues f x i)) := by
    have hd := hinner_deriv.tendsto_slope_zero_right
    simpa [slope_def_field] using hd
  have hev_lb : ∀ᶠ t : ℝ in 𝓝[>] 0, m ≤ t⁻¹ * ⟪∇ f (x + t • u) - ∇ f x, u⟫_ℝ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hsc := hf.mul_norm_sq_le_inner_grad_sub (x + t • u) x
    have hdiff : x + t • u - x = t • u := by abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg ht.le, hu_norm, mul_one, inner_smul_right] at hsc
    rw [le_inv_mul_iff₀ ht, mul_comm]
    nlinarith
  have hev_ub : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * ⟪∇ f (x + t • u) - ∇ f x, u⟫_ℝ ≤ L := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hcs : ⟪∇ f (x + t • u) - ∇ f x, u⟫_ℝ ≤ ‖∇ f (x + t • u) - ∇ f x‖ * ‖u‖ :=
      real_inner_le_norm _ _
    have hlip := hf.norm_grad_sub_le (x + t • u) x
    have hdiff : x + t • u - x = t • u := by abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg ht.le, hu_norm, mul_one] at hlip
    rw [hu_norm, mul_one] at hcs
    rw [inv_mul_le_iff₀ ht, mul_comm]
    linarith
  exact ⟨ge_of_tendsto hslop_lim hev_lb, le_of_tendsto hslop_lim hev_ub⟩

/-- Parameterized eigenvalue separation condition `\vert m_t - \lambda_i \vert > \delta_\lambda L`
for all `\lambda_i > m` with `m = \lambda_1`. -/
def HasEigenvalueSeparation {d : ℕ} [NeZero d] (δLam L m : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (mEst : ℕ → ℝ) : Prop :=
  δLam ∈ Ioo (0 : ℝ) 1 ∧ hessianEigenvalues f xStar 0 = m ∧
    ∀ (t : ℕ) (i : Fin d), m < hessianEigenvalues f xStar i →
      δLam * L < |mEst t - hessianEigenvalues f xStar i|

theorem hasEigenvalueSeparation_def {d : ℕ} [NeZero d] (δLam L m : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (mEst : ℕ → ℝ) :
    HasEigenvalueSeparation δLam L m f xStar mEst =
      (δLam ∈ Ioo (0 : ℝ) 1 ∧ hessianEigenvalues f xStar 0 = m ∧
        ∀ (t : ℕ) (i : Fin d), m < hessianEigenvalues f xStar i →
          δLam * L < |mEst t - hessianEigenvalues f xStar i|) := by
  rfl

/-- Assumption `\label{ass:mt-separation-from-eigs}`: existential form over
`\delta_\lambda ∈ (0, 1)`. -/
def SatisfiesEigenvalueSeparation {d : ℕ} [NeZero d] (L m : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (mEst : ℕ → ℝ) : Prop :=
  ∃ δLam : ℝ, HasEigenvalueSeparation δLam L m f xStar mEst

theorem satisfiesEigenvalueSeparation_def {d : ℕ} [NeZero d] (L m : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (mEst : ℕ → ℝ) :
    SatisfiesEigenvalueSeparation L m f xStar mEst =
      ∃ δLam : ℝ, HasEigenvalueSeparation δLam L m f xStar mEst := by
  rfl

/-- Parameterized initial mode lower bound `\omega x_{1, 0}^2 ≥ ‖x_0 - x^\star‖^2`. -/
def HasInitialModeBound {d : ℕ} [NeZero d] (ω : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < ω ∧ ‖x₀ - xStar‖ ^ 2 ≤ ω * eigenCoord f xStar (x₀ - xStar) 0 ^ 2

theorem hasInitialModeBound_def {d : ℕ} [NeZero d] (ω : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar x₀ : EuclideanSpace ℝ (Fin d)) :
    HasInitialModeBound ω f xStar x₀ =
      (0 < ω ∧ ‖x₀ - xStar‖ ^ 2 ≤ ω * eigenCoord f xStar (x₀ - xStar) 0 ^ 2) := by
  rfl

/-- Assumption `\label{ass:xi0-lower-bound}`: existential form over `\omega > 0`. -/
def SatisfiesInitialModeBound {d : ℕ} [NeZero d] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ ω : ℝ, HasInitialModeBound ω f xStar x₀

theorem satisfiesInitialModeBound_def {d : ℕ} [NeZero d] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar x₀ : EuclideanSpace ℝ (Fin d)) :
    SatisfiesInitialModeBound f xStar x₀ = ∃ ω : ℝ, HasInitialModeBound ω f xStar x₀ := by
  rfl

end LocalAssumptions

end

end Papers.arxiv_2506_13033
