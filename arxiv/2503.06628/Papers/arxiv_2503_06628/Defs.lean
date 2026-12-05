module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Vasin, Valery Krivchenko, Dmitry
   Kovalev, Fedyor Stonyakin, Nazarii Tupitsa, Pavel Dvurechensky, Mohammad Alkousa, Nikita
   Kornilov, Alexander Gasnikov, "On Solving Minimization and Min-Max Problems by First-Order
   Methods with Relative Error in Gradients", arXiv:2503.06628,
   https://arxiv.org/abs/2503.06628. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.SaddlePoint
public import PaperLib.Optimization.FirstOrder.Smoothness

/-!
# Core Definitions for First-Order Methods with Relative Error in Gradients

This module defines the standing problem classes, relative-error oracle assumptions, quadratic
estimating family, and first-order algorithms (RE-AGM, Inexact Sim-GDA, Inexact Alt-GDA, and
Inexact ExtraGradient) from Vasin et al.,
*On Solving Minimization and Min-Max Problems by First-Order Methods with Relative Error in
Gradients* (`arXiv:2503.06628`).

All definitions are stated over real inner product spaces (`InnerProductSpace ℝ E`) and their
canonical `L^2` product spaces (`WithLp 2 (E₁ × E₂)`), which specialize directly to Euclidean
spaces `EuclideanSpace ℝ (Fin d)` and `ℝ`.

## Main definitions

* `IsSmoothStronglyConvex`: `L`-smoothness and `μ`-strong convexity (Assumption 1).
* `HasRelativeError`: relative-error oracle bound `‖g̃ x - g x‖ ≤ α ‖g x‖` (Assumptions 2 & 7).
* `growth_condition`: norm and angle bounds implied by relative noise (Corollary 1).
* `QuadFunc`: quadratic estimating family `Ψ` of functions `c + (κ / 2) ‖x - u‖²`.
* `reAgmState`, `reAgmX`, `reAgmU`, `reAgmY`: Relative Error Accelerated Gradient Method
  (Algorithm 1, RE-AGM).
* `saddleOp`, `IsStronglyMonotoneLipSaddle`, `HasPartialRelativeError`, `IsSCSCSmooth`:
  saddle-point problem classes and partial-gradient relative noise (Assumptions 3, 4, 5).
* `simGdaSeq`, `altGdaSeq`: Inexact Sim-GDA (Algorithm 2) and Inexact Alt-GDA (Algorithm 3).
* `IsQuasiStronglyMonotoneLip`, `egSeq`, `egMidSeq`: quasi-strongly monotone Lipschitz operators
  (Assumption 6) and Inexact ExtraGradient Method (Algorithm 4).
-/

public section

namespace Papers.arxiv_2503_06628

open scoped RealInnerProductSpace
open Set

/-! ### Section 2: Minimization problem assumptions and RE-AGM -/

/-- Assumption 1 (`as:Lsmooth+muConv`): `f : E → ℝ` has gradient `g : E → E` and is `L`-smooth
and `μ`-strongly convex, i.e., for all `x, y : E`,
`μ / 2 * ‖y - x‖ ^ 2 ≤ f y - f x - ⟪g x, y - x⟫ ≤ L / 2 * ‖y - x‖ ^ 2`. -/
structure IsSmoothStronglyConvex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ L : ℝ) (f : E → ℝ) (g : E → E) : Prop where
  /-- Fréchet differentiability with gradient `g`. -/
  hasGrad : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x
  /-- `μ`-strong convexity quadratic lower bound. -/
  strongConvex : ∀ x y : E, μ / 2 * ‖y - x‖ ^ 2 ≤ f y - f x - ⟪g x, y - x⟫
  /-- `L`-smoothness quadratic upper bound. -/
  smooth : ∀ x y : E, f y - f x - ⟪g x, y - x⟫ ≤ L / 2 * ‖y - x‖ ^ 2

/-- `IsSmoothStronglyConvex` implies `μ ≤ L` on any nontrivial space. -/
theorem IsSmoothStronglyConvex.mu_le_L {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex μ L f g) : μ ≤ L := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  have hnorm : (0 : ℝ) < ‖y - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm))
  have h := (hf.strongConvex x y).trans (hf.smooth x y)
  nlinarith

/-- If `f` is `μ`-strongly convex with `0 ≤ μ`, then `f` satisfies the standard convexity
inequality `f x + ⟪g x, y - x⟫ ≤ f y`. -/
theorem IsSmoothStronglyConvex.convex_ineq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex μ L f g) (hμ : 0 ≤ μ) (x y : E) :
    f x + ⟪g x, y - x⟫ ≤ f y := by
  have h := hf.strongConvex x y
  have hsq : 0 ≤ μ / 2 * ‖y - x‖ ^ 2 := by positivity
  linarith

/-- At a global minimizer `xStar` of `f`, the gradient vanishes: `g xStar = 0`. -/
theorem IsSmoothStronglyConvex.grad_eq_zero_of_isMin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex μ L f g) {xStar : E} (hmin : IsMinOn f univ xStar) :
    g xStar = 0 := by
  by_contra hg
  have hnorm : 0 < ‖g xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  set t : ℝ := -1 / (|L| + 1)
  have ht_neg : t < 0 := by
    have : 0 < |L| + 1 := by positivity
    exact div_neg_of_neg_of_pos (by norm_num) this
  have h1 : f xStar ≤ f (xStar + t • g xStar) := hmin (mem_univ _)
  have h2 := hf.smooth xStar (xStar + t • g xStar)
  rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at h2
  have hcoef : t + L / 2 * t ^ 2 < 0 := by
    have hpos : 0 < |L| + 1 := by positivity
    have hLle : -|L| ≤ L := neg_abs_le L
    have hLge : L ≤ |L| := le_abs_self L
    have hfrac : t * (1 + L / 2 * t) = t + L / 2 * t ^ 2 := by ring
    rw [← hfrac]
    have hmid : 0 < 1 + L / 2 * t := by
      have hprod : L * t = -L / (|L| + 1) := by simp [t]; ring
      have hbound : -1 < L * t := by
        rw [hprod, lt_div_iff₀ hpos]
        linarith
      linarith
    exact mul_neg_of_neg_of_pos ht_neg hmid
  nlinarith

/-- Quadratic upper bound at a global minimizer: `f x - f xStar ≤ L / 2 * ‖x - xStar‖ ^ 2`. -/
theorem IsSmoothStronglyConvex.sub_le_half_mul_norm_sq_of_isMin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex μ L f g) {xStar : E} (hmin : IsMinOn f univ xStar) (x : E) :
    f x - f xStar ≤ L / 2 * ‖x - xStar‖ ^ 2 := by
  have h0 := hf.grad_eq_zero_of_isMin hmin
  have hs := hf.smooth xStar x
  rw [h0, inner_zero_left, sub_zero] at hs
  exact hs

/-- Quadratic lower bound at a global minimizer: `μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar`. -/
theorem IsSmoothStronglyConvex.half_mul_norm_sq_le_sub_of_isMin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex μ L f g) {xStar : E} (hmin : IsMinOn f univ xStar) (x : E) :
    μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar := by
  have h0 := hf.grad_eq_zero_of_isMin hmin
  have hs := hf.strongConvex xStar x
  rw [h0, inner_zero_left, sub_zero] at hs
  exact hs

/-- Strong monotonicity of `g` at a global minimizer:
`μ * ‖x - xStar‖ ^ 2 ≤ ⟪g x, x - xStar⟫`. -/
theorem IsSmoothStronglyConvex.mul_norm_sq_le_inner_of_isMin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : IsSmoothStronglyConvex μ L f g) {xStar : E} (hmin : IsMinOn f univ xStar) (x : E) :
    μ * ‖x - xStar‖ ^ 2 ≤ ⟪g x, x - xStar⟫ := by
  have h1 := hf.half_mul_norm_sq_le_sub_of_isMin hmin x
  have h2 := hf.strongConvex x xStar
  rw [norm_sub_rev, ← neg_sub x xStar, inner_neg_right] at h2
  linarith

/-- Bridge from canonical `StrongConvexOn` and `TauCeti.HasLipschitzGrad` to
`IsSmoothStronglyConvex`. -/
theorem isSmoothStronglyConvex_of_strongConvexOn_of_hasLipschitzGrad {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hconv : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    IsSmoothStronglyConvex μ L f g where
  hasGrad := hsmooth.hasFDerivAt
  strongConvex x y := by
    have h := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) y
    linarith
  smooth x y := by
    have h := hsmooth.apply_le_add_inner_add_div_norm_sq x y
    linarith

/-- Assumptions 2 (`as:noise`) and 7 (`as:ne-inexact`): relative-error oracle `gTilde` with
relative noise level `α ∈ [0, 1)`, satisfying `‖gTilde x - g x‖ ≤ α * ‖g x‖` for all `x`. -/
structure HasRelativeError {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ) (g gTilde : E → E) : Prop where
  /-- Nonnegativity of `α`. -/
  alpha_nonneg : 0 ≤ α
  /-- Strict upper bound `α < 1`. -/
  alpha_lt_one : α < 1
  /-- Pointwise relative error bound `‖gTilde x - g x‖ ≤ α * ‖g x‖`. -/
  rel_bound : ∀ x : E, ‖gTilde x - g x‖ ≤ α * ‖g x‖

/-- Corollary 1 (`growth condition a`): under `HasRelativeError α g gTilde` with `α ∈ [0, 1)`,
`(1 - α) ‖g x‖ ≤ ‖gTilde x‖ ≤ (1 + α) ‖g x‖` and
`√(1 - α²) ‖gTilde x‖ ‖g x‖ ≤ ⟪gTilde x, g x⟫`. -/
theorem growth_condition {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : ℝ} {g gTilde : E → E} (h : HasRelativeError α g gTilde) (x : E) :
    (1 - α) * ‖g x‖ ≤ ‖gTilde x‖ ∧
    ‖gTilde x‖ ≤ (1 + α) * ‖g x‖ ∧
    Real.sqrt (1 - α ^ 2) * ‖gTilde x‖ * ‖g x‖ ≤ ⟪gTilde x, g x⟫ := by
  have hrel := h.rel_bound x
  have hα0 := h.alpha_nonneg
  have hα1 := h.alpha_lt_one
  have hlow : (1 - α) * ‖g x‖ ≤ ‖gTilde x‖ := by
    have htri : ‖g x‖ - ‖gTilde x‖ ≤ ‖g x - gTilde x‖ := norm_sub_norm_le (g x) (gTilde x)
    rw [norm_sub_rev] at htri
    linarith
  have hup : ‖gTilde x‖ ≤ (1 + α) * ‖g x‖ := by
    have htri : ‖gTilde x‖ ≤ ‖gTilde x - g x‖ + ‖g x‖ := by
      simpa using norm_add_le (gTilde x - g x) (g x)
    linarith
  have hang : Real.sqrt (1 - α ^ 2) * ‖gTilde x‖ * ‖g x‖ ≤ ⟪gTilde x, g x⟫ := by
    have hsq : ‖gTilde x - g x‖ ^ 2 ≤ (α * ‖g x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hrel 2
    rw [norm_sub_sq_real] at hsq
    have h1ma2 : 0 ≤ 1 - α ^ 2 := by nlinarith
    have ham : 2 * Real.sqrt (1 - α ^ 2) * ‖gTilde x‖ * ‖g x‖ ≤
        ‖gTilde x‖ ^ 2 + (1 - α ^ 2) * ‖g x‖ ^ 2 := by
      have hdiff : 0 ≤ (‖gTilde x‖ - Real.sqrt (1 - α ^ 2) * ‖g x‖) ^ 2 := sq_nonneg _
      have hsr : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt h1ma2
      nlinarith
    nlinarith
  exact ⟨hlow, hup, hang⟩

/-- Quadratic estimating family `Ψ` (`qudaratic family`): `ψ(x | c, κ, u) = c + (κ / 2) ‖x - u‖²`.
Here `c ∈ ℝ`, `κ ∈ ℝ` (intended `κ > 0`), and `u ∈ E`. -/
structure QuadFunc (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Constant / minimal value `c`. -/
  c : ℝ
  /-- Curvature parameter `κ`. -/
  κ : ℝ
  /-- Center / minimizer `u`. -/
  u : E

/-- Evaluation of a quadratic estimating function `ψ ∈ Ψ` at `x : E`. -/
noncomputable def QuadFunc.eval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : QuadFunc E) (x : E) : ℝ :=
  ψ.c + ψ.κ / 2 * ‖x - ψ.u‖ ^ 2

/-- Unfolding identity for `QuadFunc.eval`. -/
theorem QuadFunc.eval_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : QuadFunc E) :
    ψ.eval = fun x ↦ ψ.c + ψ.κ / 2 * ‖x - ψ.u‖ ^ 2 := by rfl

/-- Pointwise evaluation of `QuadFunc.eval`. -/
@[simp]
theorem QuadFunc.eval_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : QuadFunc E) (x : E) :
    ψ.eval x = ψ.c + ψ.κ / 2 * ‖x - ψ.u‖ ^ 2 := by rfl

/-- When `0 ≤ ψ.κ`, `ψ.c` is the global minimum of `ψ.eval`, attained at `ψ.u`. -/
theorem QuadFunc.c_le_eval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : QuadFunc E} (hκ : 0 ≤ ψ.κ) (x : E) : ψ.c ≤ ψ.eval x := by
  simp only [QuadFunc.eval_apply]
  have : 0 ≤ ψ.κ / 2 * ‖x - ψ.u‖ ^ 2 := by positivity
  linarith

/-- Evaluation of `ψ ∈ Ψ` at its center `ψ.u` equals `ψ.c`. -/
theorem QuadFunc.eval_center {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : QuadFunc E) : ψ.eval ψ.u = ψ.c := by
  simp [QuadFunc.eval_apply]

/-! ### Algorithm 1 (RE-AGM) parameters and iterates -/

/-- Step size `h = (1 / L) * ((1 - α) / (1 + α)) ^ (3 / 2)` in Algorithm 1 (RE-AGM). -/
noncomputable def reAgmH (L α : ℝ) : ℝ :=
  1 / L * ((1 - α) / (1 + α)) ^ ((3 : ℝ) / 2)

/-- Unfolding identity for `reAgmH`. -/
theorem reAgmH_def (L α : ℝ) :
    reAgmH L α = 1 / L * ((1 - α) / (1 + α)) ^ ((3 : ℝ) / 2) := by rfl

/-- Effective smoothness constant `L̂ = L * (1 + α) / (1 - α) ^ 3` in Algorithm 1 (RE-AGM). -/
noncomputable def reAgmLHat (L α : ℝ) : ℝ :=
  L * (1 + α) / (1 - α) ^ 3

/-- Unfolding identity for `reAgmLHat`. -/
theorem reAgmLHat_def (L α : ℝ) :
    reAgmLHat L α = L * (1 + α) / (1 - α) ^ 3 := by rfl

/-- Coefficient `s = 1 + 2 α + 2 α²` in Algorithm 1 (RE-AGM). -/
def reAgmS (α : ℝ) : ℝ :=
  1 + 2 * α + 2 * α ^ 2

/-- Unfolding identity for `reAgmS`. -/
theorem reAgmS_def (α : ℝ) : reAgmS α = 1 + 2 * α + 2 * α ^ 2 := by rfl

/-- Coefficient `m = 1 - 2 α` in Algorithm 1 (RE-AGM). -/
def reAgmM (α : ℝ) : ℝ :=
  1 - 2 * α

/-- Unfolding identity for `reAgmM`. -/
theorem reAgmM_def (α : ℝ) : reAgmM α = 1 - 2 * α := by rfl

/-- Effective inverse condition number `q = μ / L̂` in Algorithm 1 (RE-AGM). -/
noncomputable def reAgmQ (L μ α : ℝ) : ℝ :=
  μ / reAgmLHat L α

/-- Unfolding identity for `reAgmQ`. -/
theorem reAgmQ_def (L μ α : ℝ) : reAgmQ L μ α = μ / reAgmLHat L α := by rfl

/-- Step-weight `a = ((m - s) + √((s - m)² + 4 m q)) / (2 m)` in Algorithm 1 (RE-AGM). -/
noncomputable def reAgmA (L μ α : ℝ) : ℝ :=
  let m := reAgmM α
  let s := reAgmS α
  let q := reAgmQ L μ α
  ((m - s) + Real.sqrt ((s - m) ^ 2 + 4 * m * q)) / (2 * m)

/-- Unfolding identity for `reAgmA`. -/
theorem reAgmA_def (L μ α : ℝ) :
    reAgmA L μ α =
      ((reAgmM α - reAgmS α) +
        Real.sqrt ((reAgmS α - reAgmM α) ^ 2 + 4 * reAgmM α * reAgmQ L μ α)) /
        (2 * reAgmM α) := by rfl

/-- One step of Algorithm 1 (RE-AGM) mapping `(x^k, u^k)` to `(x^{k+1}, u^{k+1})`. -/
noncomputable def reAgmStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L μ α : ℝ) (gTilde : E → E) (st : E × E) : E × E :=
  let a := reAgmA L μ α
  let h := reAgmH L α
  let y := (1 + a)⁻¹ • (a • st.2 + st.1)
  let uNext := (1 - a) • st.2 + a • y - (a / μ) • gTilde y
  let xNext := y - h • gTilde y
  (xNext, uNext)

/-- State sequence `(x^k, u^k)` generated by Algorithm 1 (RE-AGM) from `x^0 = u^0 = x₀`. -/
noncomputable def reAgmState {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L μ : ℝ) (x₀ : E) (α : ℝ) (gTilde : E → E) : ℕ → E × E
  | 0 => (x₀, x₀)
  | k + 1 => reAgmStep L μ α gTilde (reAgmState L μ x₀ α gTilde k)

/-- Primary iterate `x^k` of Algorithm 1 (RE-AGM). -/
noncomputable def reAgmX {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L μ : ℝ) (x₀ : E) (α : ℝ) (gTilde : E → E) (k : ℕ) : E :=
  (reAgmState L μ x₀ α gTilde k).1

/-- Dual / anchor iterate `u^k` of Algorithm 1 (RE-AGM). -/
noncomputable def reAgmU {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L μ : ℝ) (x₀ : E) (α : ℝ) (gTilde : E → E) (k : ℕ) : E :=
  (reAgmState L μ x₀ α gTilde k).2

/-- Extrapolated query iterate `y^k = (a u^k + x^k) / (1 + a)` of Algorithm 1 (RE-AGM). -/
noncomputable def reAgmY {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L μ : ℝ) (x₀ : E) (α : ℝ) (gTilde : E → E) (k : ℕ) : E :=
  let a := reAgmA L μ α
  (1 + a)⁻¹ • (a • reAgmU L μ x₀ α gTilde k + reAgmX L μ x₀ α gTilde k)

/-- Initial iterate `x^0 = x₀`. -/
@[simp]
theorem reAgmX_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L μ : ℝ) (x₀ : E) (α : ℝ) (gTilde : E → E) :
    reAgmX L μ x₀ α gTilde 0 = x₀ := by rfl

/-- Initial anchor iterate `u^0 = x₀`. -/
@[simp]
theorem reAgmU_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L μ : ℝ) (x₀ : E) (α : ℝ) (gTilde : E → E) :
    reAgmU L μ x₀ α gTilde 0 = x₀ := by rfl

/-- Recurrence for `x^{k+1}` in Algorithm 1 (RE-AGM). -/
@[simp]
theorem reAgmX_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L μ : ℝ) (x₀ : E) (α : ℝ) (gTilde : E → E) (k : ℕ) :
    reAgmX L μ x₀ α gTilde (k + 1) =
      reAgmY L μ x₀ α gTilde k - reAgmH L α • gTilde (reAgmY L μ x₀ α gTilde k) := by rfl

/-- Recurrence for `u^{k+1}` in Algorithm 1 (RE-AGM). -/
@[simp]
theorem reAgmU_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L μ : ℝ) (x₀ : E) (α : ℝ) (gTilde : E → E) (k : ℕ) :
    reAgmU L μ x₀ α gTilde (k + 1) =
      (1 - reAgmA L μ α) • reAgmU L μ x₀ α gTilde k +
      reAgmA L μ α • reAgmY L μ x₀ α gTilde k -
      (reAgmA L μ α / μ) • gTilde (reAgmY L μ x₀ α gTilde k) := by rfl

/-- Unfolding identity for `reAgmY`. -/
theorem reAgmY_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L μ : ℝ) (x₀ : E) (α : ℝ) (gTilde : E → E) (k : ℕ) :
    reAgmY L μ x₀ α gTilde k =
      (1 + reAgmA L μ α)⁻¹ •
        (reAgmA L μ α • reAgmU L μ x₀ α gTilde k + reAgmX L μ x₀ α gTilde k) := by rfl

/-! ### Section 3: Saddle Point Problems, Sim-GDA, and Alt-GDA -/

/-- Combined saddle-point gradient operator `g_z(x, y) = (g_x(x, y), -g_y(x, y))` on the `L^2`
product Hilbert space `WithLp 2 (E₁ × E₂)`. -/
def saddleOp {E₁ E₂ : Type*} [Neg E₂]
    (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂) :
    WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) :=
  fun z ↦ WithLp.toLp 2 (gx z.fst z.snd, -gy z.fst z.snd)

/-- Unfolding identity for `saddleOp`. -/
theorem saddleOp_def {E₁ E₂ : Type*} [Neg E₂]
    (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂) :
    saddleOp gx gy = fun z ↦ WithLp.toLp 2 (gx z.fst z.snd, -gy z.fst z.snd) := by rfl

/-- First coordinate of `saddleOp`. -/
@[simp]
theorem saddleOp_fst {E₁ E₂ : Type*} [Neg E₂]
    (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂) (z : WithLp 2 (E₁ × E₂)) :
    (saddleOp gx gy z).fst = gx z.fst z.snd := by rfl

/-- Second coordinate of `saddleOp`. -/
@[simp]
theorem saddleOp_snd {E₁ E₂ : Type*} [Neg E₂]
    (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂) (z : WithLp 2 (E₁ × E₂)) :
    (saddleOp gx gy z).snd = -gy z.fst z.snd := by rfl

/-- Assumption 3 (`as:conv-conc`): `f : E₁ → E₂ → ℝ` is convex-concave with partial gradients
`gx, gy` such that `g_z = saddleOp gx gy` is `μ`-strongly monotone and `L`-Lipschitz. -/
structure IsStronglyMonotoneLipSaddle {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (μ L : ℝ) (f : E₁ → E₂ → ℝ) (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂) : Prop where
  /-- Convexity in `x` for every fixed `y`. -/
  convex_x : ∀ y : E₂, ConvexOn ℝ univ (fun x ↦ f x y)
  /-- Concavity in `y` for every fixed `x`. -/
  concave_y : ∀ x : E₁, ConcaveOn ℝ univ (fun y ↦ f x y)
  /-- Partial gradient in `x`. -/
  hasGrad_x : ∀ x : E₁, ∀ y : E₂, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x
  /-- Partial gradient in `y`. -/
  hasGrad_y : ∀ x : E₁, ∀ y : E₂, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y
  /-- `μ`-strong monotonicity of `g_z`. -/
  stronglyMonotone : ∀ z₀ z₁ : WithLp 2 (E₁ × E₂),
    μ * ‖z₁ - z₀‖ ^ 2 ≤ ⟪saddleOp gx gy z₁ - saddleOp gx gy z₀, z₁ - z₀⟫
  /-- `L`-Lipschitzness of `g_z`. -/
  lipschitz : ∀ z₀ z₁ : WithLp 2 (E₁ × E₂),
    ‖saddleOp gx gy z₁ - saddleOp gx gy z₀‖ ≤ L * ‖z₁ - z₀‖

/-- Assumption 4 (`as:conv-conc-inexact`): relative error in partial gradients
`‖g̃_x - g_x‖² + ‖g̃_y - g_y‖² ≤ α² (‖g_x‖² + ‖g_y‖²)` with `α ∈ [0, 1)`. -/
structure HasPartialRelativeError {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (α : ℝ) (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂)
    (gxTilde : E₁ → E₂ → E₁) (gyTilde : E₁ → E₂ → E₂) : Prop where
  /-- Nonnegativity of `α`. -/
  alpha_nonneg : 0 ≤ α
  /-- Strict upper bound `α < 1`. -/
  alpha_lt_one : α < 1
  /-- Pointwise partial-gradient relative error inequality. -/
  rel_bound_sq : ∀ x : E₁, ∀ y : E₂,
    ‖gxTilde x y - gx x y‖ ^ 2 + ‖gyTilde x y - gy x y‖ ^ 2 ≤
      α ^ 2 * (‖gx x y‖ ^ 2 + ‖gy x y‖ ^ 2)

/-- Assumption 4 (`HasPartialRelativeError`) is equivalent to `HasRelativeError` on the
combined operator `saddleOp` in `WithLp 2 (E₁ × E₂)`. -/
theorem hasPartialRelativeError_iff_hasRelativeError {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {α : ℝ} {gx gxTilde : E₁ → E₂ → E₁} {gy gyTilde : E₁ → E₂ → E₂} :
    HasPartialRelativeError α gx gy gxTilde gyTilde ↔
      HasRelativeError α (saddleOp gx gy) (saddleOp gxTilde gyTilde) := by
  constructor
  · intro h
    refine ⟨h.alpha_nonneg, h.alpha_lt_one, fun z ↦ ?_⟩
    have hsq : ‖saddleOp gxTilde gyTilde z - saddleOp gx gy z‖ ^ 2 ≤
        (α * ‖saddleOp gx gy z‖) ^ 2 := by
      have h1 : ‖saddleOp gxTilde gyTilde z - saddleOp gx gy z‖ ^ 2 =
          ‖gxTilde z.fst z.snd - gx z.fst z.snd‖ ^ 2 +
          ‖gyTilde z.fst z.snd - gy z.fst z.snd‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have hsnd : ‖-gyTilde z.fst z.snd + gy z.fst z.snd‖ =
            ‖gyTilde z.fst z.snd - gy z.fst z.snd‖ := by
          have heq : -gyTilde z.fst z.snd + gy z.fst z.snd =
              -(gyTilde z.fst z.snd - gy z.fst z.snd) := by abel
          rw [heq, norm_neg]
        simp [saddleOp_fst, saddleOp_snd, hsnd]
      have h2 : ‖saddleOp gx gy z‖ ^ 2 =
          ‖gx z.fst z.snd‖ ^ 2 + ‖gy z.fst z.snd‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [saddleOp_fst, saddleOp_snd]
      rw [h1, mul_pow, h2]
      exact h.rel_bound_sq z.fst z.snd
    exact le_of_sq_le_sq hsq (mul_nonneg h.alpha_nonneg (norm_nonneg _))
  · intro h
    refine ⟨h.alpha_nonneg, h.alpha_lt_one, fun x y ↦ ?_⟩
    let z : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (x, y)
    have hrel := h.rel_bound z
    have hsq : ‖saddleOp gxTilde gyTilde z - saddleOp gx gy z‖ ^ 2 ≤
        (α * ‖saddleOp gx gy z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hrel 2
    have h1 : ‖saddleOp gxTilde gyTilde z - saddleOp gx gy z‖ ^ 2 =
        ‖gxTilde x y - gx x y‖ ^ 2 + ‖gyTilde x y - gy x y‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have hsnd : ‖-gyTilde x y + gy x y‖ = ‖gyTilde x y - gy x y‖ := by
        have heq : -gyTilde x y + gy x y = -(gyTilde x y - gy x y) := by abel
        rw [heq, norm_neg]
      simp [z, saddleOp_fst, saddleOp_snd, hsnd]
    have h2 : ‖saddleOp gx gy z‖ ^ 2 = ‖gx x y‖ ^ 2 + ‖gy x y‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [z, saddleOp_fst, saddleOp_snd]
    rw [h1, mul_pow, h2] at hsq
    exact hsq

/-- Assumption 5 (`as:long`): `f : E₁ → E₂ → ℝ` is `(μx, μy)`-strongly-convex-strongly-concave
with `(Lx, Ly, Lxy)`-Lipschitz partial gradients (`f ∈ S_{μx μy Lx Ly Lxy}`). -/
structure IsSCSCSmooth {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (μx μy Lx Ly Lxy : ℝ) (f : E₁ → E₂ → ℝ)
    (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂) : Prop where
  /-- `0 ≤ μx`. -/
  μx_nonneg : 0 ≤ μx
  /-- `μx ≤ Lx`. -/
  μx_le_Lx : μx ≤ Lx
  /-- `0 ≤ μy`. -/
  μy_nonneg : 0 ≤ μy
  /-- `μy ≤ Ly`. -/
  μy_le_Ly : μy ≤ Ly
  /-- `0 ≤ Lxy`. -/
  Lxy_nonneg : 0 ≤ Lxy
  /-- `f(·, y)` is `μx`-strongly convex for all `y`. -/
  strongConvex_x : ∀ y : E₂, StrongConvexOn univ μx (fun x ↦ f x y)
  /-- `f(x, ·)` is `μy`-strongly concave (`-f(x, ·)` is `μy`-strongly convex) for all `x`. -/
  strongConcave_y : ∀ x : E₁, StrongConvexOn univ μy (fun y ↦ -f x y)
  /-- Partial gradient in `x`. -/
  hasGrad_x : ∀ x : E₁, ∀ y : E₂, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x
  /-- Partial gradient in `y`. -/
  hasGrad_y : ∀ x : E₁, ∀ y : E₂, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y
  /-- `Lx`-Lipschitzness of `∇_x f(·, y)`. -/
  lip_xx : ∀ x₁ x₂ : E₁, ∀ y : E₂, ‖gx x₁ y - gx x₂ y‖ ≤ Lx * ‖x₁ - x₂‖
  /-- `Lxy`-Lipschitzness of `∇_x f(x, ·)`. -/
  lip_xy : ∀ x : E₁, ∀ y₁ y₂ : E₂, ‖gx x y₁ - gx x y₂‖ ≤ Lxy * ‖y₁ - y₂‖
  /-- `Ly`-Lipschitzness of `∇_y f(x, ·)`. -/
  lip_yy : ∀ x : E₁, ∀ y₁ y₂ : E₂, ‖gy x y₁ - gy x y₂‖ ≤ Ly * ‖y₁ - y₂‖
  /-- `Lxy`-Lipschitzness of `∇_y f(·, y)`. -/
  lip_yx : ∀ x₁ x₂ : E₁, ∀ y : E₂, ‖gy x₁ y - gy x₂ y‖ ≤ Lxy * ‖x₁ - x₂‖

/-- One step of Algorithm 2 (Inexact Sim-GDA). -/
def simGdaStep {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (ηx ηy : ℝ) (gxTilde : E₁ → E₂ → E₁) (gyTilde : E₁ → E₂ → E₂)
    (z : WithLp 2 (E₁ × E₂)) : WithLp 2 (E₁ × E₂) :=
  WithLp.toLp 2 (z.fst - ηx • gxTilde z.fst z.snd, z.snd + ηy • gyTilde z.fst z.snd)

/-- Iterate sequence `z^k = (x^k, y^k)` generated by Algorithm 2 (Inexact Sim-GDA). -/
def simGdaSeq {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (ηx ηy : ℝ) (gxTilde : E₁ → E₂ → E₁) (gyTilde : E₁ → E₂ → E₂)
    (z₀ : WithLp 2 (E₁ × E₂)) : ℕ → WithLp 2 (E₁ × E₂)
  | 0 => z₀
  | k + 1 => simGdaStep ηx ηy gxTilde gyTilde (simGdaSeq ηx ηy gxTilde gyTilde z₀ k)

/-- Initial iterate of `simGdaSeq`. -/
@[simp]
theorem simGdaSeq_zero {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (ηx ηy : ℝ) (gxTilde : E₁ → E₂ → E₁) (gyTilde : E₁ → E₂ → E₂)
    (z₀ : WithLp 2 (E₁ × E₂)) :
    simGdaSeq ηx ηy gxTilde gyTilde z₀ 0 = z₀ := by rfl

/-- First coordinate recurrence of `simGdaSeq`. -/
@[simp]
theorem simGdaSeq_succ_fst {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (ηx ηy : ℝ) (gxTilde : E₁ → E₂ → E₁) (gyTilde : E₁ → E₂ → E₂)
    (z₀ : WithLp 2 (E₁ × E₂)) (k : ℕ) :
    (simGdaSeq ηx ηy gxTilde gyTilde z₀ (k + 1)).fst =
      (simGdaSeq ηx ηy gxTilde gyTilde z₀ k).fst -
      ηx • gxTilde (simGdaSeq ηx ηy gxTilde gyTilde z₀ k).fst
        (simGdaSeq ηx ηy gxTilde gyTilde z₀ k).snd := by rfl

/-- Second coordinate recurrence of `simGdaSeq`. -/
@[simp]
theorem simGdaSeq_succ_snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (ηx ηy : ℝ) (gxTilde : E₁ → E₂ → E₁) (gyTilde : E₁ → E₂ → E₂)
    (z₀ : WithLp 2 (E₁ × E₂)) (k : ℕ) :
    (simGdaSeq ηx ηy gxTilde gyTilde z₀ (k + 1)).snd =
      (simGdaSeq ηx ηy gxTilde gyTilde z₀ k).snd +
      ηy • gyTilde (simGdaSeq ηx ηy gxTilde gyTilde z₀ k).fst
        (simGdaSeq ηx ηy gxTilde gyTilde z₀ k).snd := by rfl

/-- When `ηx = ηy = η`, `simGdaSeq` updates by
`z^{k+1} = z^k - η • saddleOp gxTilde gyTilde z^k`. -/
theorem simGdaSeq_succ_eq_sub_smul {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (η : ℝ) (gxTilde : E₁ → E₂ → E₁) (gyTilde : E₁ → E₂ → E₂)
    (z₀ : WithLp 2 (E₁ × E₂)) (k : ℕ) :
    simGdaSeq η η gxTilde gyTilde z₀ (k + 1) =
      simGdaSeq η η gxTilde gyTilde z₀ k -
      η • saddleOp gxTilde gyTilde (simGdaSeq η η gxTilde gyTilde z₀ k) := by
  apply WithLp.ofLp_injective
  ext <;> simp [sub_neg_eq_add, smul_neg]

/-- One step of Algorithm 3 (Inexact Alt-GDA). -/
def altGdaStep {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (ηx ηy : ℝ) (gxTilde : E₁ → E₂ → E₁) (gyTilde : E₁ → E₂ → E₂)
    (z : WithLp 2 (E₁ × E₂)) : WithLp 2 (E₁ × E₂) :=
  let xNext := z.fst - ηx • gxTilde z.fst z.snd
  WithLp.toLp 2 (xNext, z.snd + ηy • gyTilde xNext z.snd)

/-- Iterate sequence `z^k = (x^k, y^k)` generated by Algorithm 3 (Inexact Alt-GDA). -/
def altGdaSeq {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (ηx ηy : ℝ) (gxTilde : E₁ → E₂ → E₁) (gyTilde : E₁ → E₂ → E₂)
    (z₀ : WithLp 2 (E₁ × E₂)) : ℕ → WithLp 2 (E₁ × E₂)
  | 0 => z₀
  | k + 1 => altGdaStep ηx ηy gxTilde gyTilde (altGdaSeq ηx ηy gxTilde gyTilde z₀ k)

/-- Initial iterate of `altGdaSeq`. -/
@[simp]
theorem altGdaSeq_zero {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (ηx ηy : ℝ) (gxTilde : E₁ → E₂ → E₁) (gyTilde : E₁ → E₂ → E₂)
    (z₀ : WithLp 2 (E₁ × E₂)) :
    altGdaSeq ηx ηy gxTilde gyTilde z₀ 0 = z₀ := by rfl

/-- First coordinate recurrence of `altGdaSeq`. -/
@[simp]
theorem altGdaSeq_succ_fst {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (ηx ηy : ℝ) (gxTilde : E₁ → E₂ → E₁) (gyTilde : E₁ → E₂ → E₂)
    (z₀ : WithLp 2 (E₁ × E₂)) (k : ℕ) :
    (altGdaSeq ηx ηy gxTilde gyTilde z₀ (k + 1)).fst =
      (altGdaSeq ηx ηy gxTilde gyTilde z₀ k).fst -
      ηx • gxTilde (altGdaSeq ηx ηy gxTilde gyTilde z₀ k).fst
        (altGdaSeq ηx ηy gxTilde gyTilde z₀ k).snd := by rfl

/-- Second coordinate recurrence of `altGdaSeq` (uses updated `x^{k+1}`). -/
@[simp]
theorem altGdaSeq_succ_snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (ηx ηy : ℝ) (gxTilde : E₁ → E₂ → E₁) (gyTilde : E₁ → E₂ → E₂)
    (z₀ : WithLp 2 (E₁ × E₂)) (k : ℕ) :
    (altGdaSeq ηx ηy gxTilde gyTilde z₀ (k + 1)).snd =
      (altGdaSeq ηx ηy gxTilde gyTilde z₀ k).snd +
      ηy • gyTilde (altGdaSeq ηx ηy gxTilde gyTilde z₀ (k + 1)).fst
        (altGdaSeq ηx ηy gxTilde gyTilde z₀ k).snd := by rfl

/-! ### Section 4: Nonlinear Equations and Inexact ExtraGradient Method -/

/-- Assumption 6 (`as:lipqsm`): operator `g : E → E` is `μ`-quasi-strongly-monotone (QSM) at
solution `zStar` (`g zStar = 0`) and `L`-Lipschitz (`g ∈ S_{μ, L}`). -/
structure IsQuasiStronglyMonotoneLip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ L : ℝ) (g : E → E) (zStar : E) : Prop where
  /-- `zStar` solves the nonlinear equation `g zStar = 0`. -/
  root : g zStar = 0
  /-- `L`-Lipschitzness of `g`. -/
  lipschitz : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖
  /-- `μ`-quasi-strong monotonicity at `zStar`. -/
  qsm : ∀ x : E, μ * ‖x - zStar‖ ^ 2 ≤ ⟪g x, x - zStar⟫

/-- Extrapolation (half-step) `z^{k+1/2} = z^k - η g̃(z^k)` in Algorithm 4 (Inexact EG). -/
def egMid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η : ℝ) (gTilde : E → E) (z : E) : E :=
  z - η • gTilde z

/-- Unfolding identity for `egMid`. -/
theorem egMid_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η : ℝ) (gTilde : E → E) : egMid η gTilde = fun z ↦ z - η • gTilde z := by rfl

/-- Pointwise evaluation of `egMid`. -/
@[simp]
theorem egMid_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η : ℝ) (gTilde : E → E) (z : E) : egMid η gTilde z = z - η • gTilde z := by rfl

/-- Full step `z^{k+1} = z^k - η g̃(z^{k+1/2})` in Algorithm 4 (Inexact EG). -/
def egStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η : ℝ) (gTilde : E → E) (z : E) : E :=
  z - η • gTilde (egMid η gTilde z)

/-- Unfolding identity for `egStep`. -/
theorem egStep_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η : ℝ) (gTilde : E → E) : egStep η gTilde = fun z ↦ z - η • gTilde (egMid η gTilde z) := by
  rfl

/-- Pointwise evaluation of `egStep`. -/
@[simp]
theorem egStep_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η : ℝ) (gTilde : E → E) (z : E) : egStep η gTilde z = z - η • gTilde (egMid η gTilde z) := by
  rfl

/-- Iterate sequence `z^k` generated by Algorithm 4 (Inexact ExtraGradient Method). -/
def egSeq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η : ℝ) (gTilde : E → E) (z₀ : E) : ℕ → E
  | 0 => z₀
  | k + 1 => egStep η gTilde (egSeq η gTilde z₀ k)

/-- Half-step sequence `z^{k+1/2} = egMid η gTilde (egSeq η gTilde z₀ k)` in Algorithm 4. -/
def egMidSeq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η : ℝ) (gTilde : E → E) (z₀ : E) (k : ℕ) : E :=
  egMid η gTilde (egSeq η gTilde z₀ k)

/-- Initial iterate of `egSeq`. -/
@[simp]
theorem egSeq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η : ℝ) (gTilde : E → E) (z₀ : E) : egSeq η gTilde z₀ 0 = z₀ := by rfl

/-- Recurrence for `egSeq`. -/
@[simp]
theorem egSeq_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η : ℝ) (gTilde : E → E) (z₀ : E) (k : ℕ) :
    egSeq η gTilde z₀ (k + 1) = egSeq η gTilde z₀ k - η • gTilde (egMidSeq η gTilde z₀ k) := by
  rfl

/-- Pointwise evaluation of `egMidSeq`. -/
@[simp]
theorem egMidSeq_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η : ℝ) (gTilde : E → E) (z₀ : E) (k : ℕ) :
    egMidSeq η gTilde z₀ k = egSeq η gTilde z₀ k - η • gTilde (egSeq η gTilde z₀ k) := by rfl

end Papers.arxiv_2503_06628

end
