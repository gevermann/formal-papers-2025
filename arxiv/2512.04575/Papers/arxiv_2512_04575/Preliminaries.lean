/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Li, Deren Han, Tanxing Wang, Xingju
   Cai, "Research on the descent direction of prediction correction algorithms for
   pseudo-convex/convex optimization problems", arXiv:2512.04575,
   https://arxiv.org/abs/2512.04575. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.MonotoneEquation.HalfspaceProjection
public import PaperLib.Optimization.PseudoConvex
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Preliminaries: Operators, Convex/Pseudo-Convex Potentials, and Gradient-Flow Discretizations

This module formalizes the foundational definitions, operator properties, update formulas, and
differential-equation interpretations from Section 2 of Li, Han, Wang, and Cai
(`arXiv:2512.04575v1`).
All results are developed on general real inner product spaces `[NormedAddCommGroup E]`
`[InnerProductSpace ℝ E]` without unnecessary completeness or finite-dimensionality hypotheses,
and specialize directly to `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Interval projection**: `intervalProj`, `intervalProj_def`, `intervalProj_eq_max_min`,
  `mem_Icc_intervalProj`, `intervalProj_of_mem`, `intervalProj_of_le`, `intervalProj_of_ge`,
  `intervalProj_idem`, `intervalProj_eq_projIcc`, `monotone_intervalProj`,
  `abs_intervalProj_sub_le`.
- **Stationary point set**: `stationarySet`, `stationarySet_def`, `mem_stationarySet_iff`,
  `mem_stationarySet_iff_norm_eq_zero`, `stationarySet_eq_zeroSet`, `isClosed_stationarySet`,
  `mem_stationarySet_iff_isMinOn_of_isPseudoConvex`,
  `mem_stationarySet_iff_isMinOn_of_convexOn`, `convex_stationarySet_of_convexOn`.
- **Convexity, monotonicity, smoothness, and cocoercivity**:
  `convexOn_univ_iff_tangent_le`, `isMonotoneOperatorOn_univ_iff_isMonotoneOperator`,
  `convexOn_univ_iff_isMonotoneOperatorOn`, `isPseudoConvex_iff_grad_pseudoMonotone`,
  `lem2_1_monotone`, `lem2_1_pseudoMonotone`, `lem2_1_monotone_and_pseudoMonotone`,
  `lem2_2_descent_lemma`, `lem2_3_cocoercive_of_convex`,
  `isCocoercive_of_convex_hasLipschitzGrad`, `lem2_3_anchor`.
- **Prediction-correction operators and directional rotation**:
  `adjustedDir`, `ipcStep`, `scaledIpcStep`, `ipcStep_zero_beta`, `ipcStep_one_beta`,
  `ipcStep_half_beta`, `ipcStep_sub_self`, `ipcStep_affine_interp`, `ipcStep_mem_segment`,
  `norm_adjustedDir_sub_left`, `inner_adjustedDir_sq_formula`, `antitoneOn_cos_adjustedDir`,
  `strictAntiOn_cos_adjustedDir`, `adjustedDir_ne_zero_of_noncollinear`,
  `continuous_cos_adjustedDir`, `antitoneOn_cos_ipcDir`, `strictAntiOn_cos_ipcDir`.
- **Gradient flow, discrete schemes, and local truncation error**:
  `IsGradientFlow`, `isGradientFlow_exp_neg_smul`, `tendsto_stationarySet_of_isGradientFlow`,
  `hasDerivAt_comp_isGradientFlow`,
  `implicitEuler_approx_eq_ipcStep_one`, `eqn1_8_iff_eqn1_9`, `trapezoidal_implicit_eq`,
  `trapezoidal_approx_eq_ipcStep_half`, `norm_sub_sub_fderiv_le_of_lipschitz`,
  `norm_sub_ipcStep_zero_le_of_bound`, `norm_sub_ipcStep_le`,
  `norm_sub_ipcStep_half_le_of_bound`, `norm_sub_ipcStep_half_le`,
  `norm_sub_ipcStep_second_order_le`.

## Source correspondence

Anchored to `cas-sc-sample.tex`, Section 2:

- Section 2.1 (`\label{eqn1-2}`, `\label{eqn2-1}`, `\label{eqn2-2}`): `intervalProj`,
  `stationarySet`, `convexOn_univ_iff_tangent_le`, `convexOn_univ_iff_isMonotoneOperatorOn`,
  `isPseudoConvex_iff_grad_pseudoMonotone`.
- `\label{lem2-1}`: `lem2_1_monotone`, `lem2_1_pseudoMonotone`,
  `lem2_1_monotone_and_pseudoMonotone`.
- `\label{lem2-2}`: `lem2_2_descent_lemma`.
- `\label{lem2-3}`: `lem2_3_cocoercive_of_convex`, `isCocoercive_of_convex_hasLipschitzGrad`,
  `lem2_3_anchor`.
- Section 2.2 (`\label{eqn1-71}`, `\label{eqn1-18}`, `\label{eqn1-13}`, `\label{eqn1-20}`):
  `adjustedDir`, `ipcStep`, `scaledIpcStep`, `ipcStep_zero_beta`, `ipcStep_one_beta`,
  `ipcStep_half_beta`, `ipcStep_sub_self`, `ipcStep_affine_interp`, `ipcStep_mem_segment`.
- `\label{fig3}` (directional rotation): `norm_adjustedDir_sub_left`,
  `inner_adjustedDir_sq_formula`, `antitoneOn_cos_adjustedDir`, `strictAntiOn_cos_adjustedDir`.
- `\label{eqn1-1}`, `\label{eqn1-6}`: `IsGradientFlow`, `tendsto_stationarySet_of_isGradientFlow`,
  `hasDerivAt_comp_isGradientFlow`, `implicitEuler_approx_eq_ipcStep_one`.
- `\label{eqn1-8}`, `\label{eqn1-9}`: `eqn1_8_iff_eqn1_9`, `midpoint_scheme_z_unique`.
- `\label{eqn1-10}`, `\label{eqn1-11}`: `trapezoidal_implicit_eq`,
  `trapezoidal_approx_eq_ipcStep_half`.
- Higher-order discretization error analysis (Section 2.2 ODE vs. discrete schemes):
  `norm_sub_sub_fderiv_le_of_lipschitz`, `norm_sub_ipcStep_zero_le_of_bound`,
  `norm_sub_ipcStep_le`, `norm_sub_ipcStep_half_le_of_bound`, `norm_sub_ipcStep_half_le`,
  `norm_sub_ipcStep_second_order_le`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2512_04575

/-! ### Interval projection -/

section IntervalProjection

/-- Projection (clamping) of a real scalar `x` onto `[a, b]`, defined by `max a (min b x)`. -/
def intervalProj (a b x : ℝ) : ℝ :=
  max a (min b x)

/-- Definitional formula for `intervalProj`. -/
lemma intervalProj_def (a b x : ℝ) : intervalProj a b x = max a (min b x) :=
  rfl

/-- `simp`-normal form for `intervalProj`. -/
@[simp]
lemma intervalProj_eq_max_min (a b x : ℝ) : intervalProj a b x = max a (min b x) :=
  rfl

/-- When `a ≤ b`, `intervalProj a b x` lies in `Set.Icc a b`. -/
theorem mem_Icc_intervalProj {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    intervalProj a b x ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

/-- Lower bound `a ≤ intervalProj a b x`. -/
theorem le_intervalProj (a b x : ℝ) : a ≤ intervalProj a b x :=
  le_max_left _ _

/-- Upper bound `intervalProj a b x ≤ b` when `a ≤ b`. -/
theorem intervalProj_le_of_le {a b : ℝ} (hab : a ≤ b) (x : ℝ) : intervalProj a b x ≤ b :=
  (mem_Icc_intervalProj hab x).2

/-- Any point `x ∈ Set.Icc a b` is fixed by `intervalProj a b`. -/
theorem intervalProj_of_mem {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    intervalProj a b x = x := by
  rw [intervalProj_def, min_eq_right hx.2, max_eq_right hx.1]

/-- Any point `x ≤ a` projects to `a` under `intervalProj a b`. -/
theorem intervalProj_of_le {a b x : ℝ} (hx : x ≤ a) :
    intervalProj a b x = a := by
  rw [intervalProj_def, max_eq_left ((min_le_right b x).trans hx)]

/-- When `a ≤ b`, any point `b ≤ x` projects to `b` under `intervalProj a b`. -/
theorem intervalProj_of_ge {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) :
    intervalProj a b x = b := by
  rw [intervalProj_def, min_eq_left hx, max_eq_right hab]

/-- Idempotency of `intervalProj a b` when `a ≤ b`. -/
theorem intervalProj_idem {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    intervalProj a b (intervalProj a b x) = intervalProj a b x :=
  intervalProj_of_mem (mem_Icc_intervalProj hab x)

/-- Positivity of `intervalProj a b x` whenever `0 < a`. -/
theorem intervalProj_pos {a b : ℝ} (ha : 0 < a) (x : ℝ) : 0 < intervalProj a b x :=
  lt_of_lt_of_le ha (le_intervalProj a b x)

/-- Agreement between `intervalProj a b x` and Mathlib's `Set.projIcc a b hab x`. -/
theorem intervalProj_eq_projIcc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    intervalProj a b x = (Set.projIcc a b hab x : ℝ) :=
  rfl

/-- Monotonicity of `intervalProj a b` in the projected scalar. -/
theorem monotone_intervalProj (a b : ℝ) : Monotone (intervalProj a b) := by
  intro x y hxy
  exact max_le_max_left a (min_le_min_left b hxy)

private lemma intervalProj_sub_le_of_le (a b : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    intervalProj a b y - intervalProj a b x ≤ y - x := by
  have hmin : min b y - min b x ≤ y - x := by
    rcases le_total b x with hbx | hxb
    · rw [min_eq_left hbx, min_eq_left (hbx.trans hxy)]
      linarith
    · rw [min_eq_right hxb]
      linarith [min_le_right b y]
  have hmin_le : min b x ≤ min b y := min_le_min_left b hxy
  rcases le_total (min b y) a with hva | hav
  · rw [intervalProj_def, intervalProj_def, max_eq_left (hmin_le.trans hva), max_eq_left hva]
    linarith
  · rw [intervalProj_def, intervalProj_def, max_eq_right hav]
    linarith [le_max_right a (min b x)]

/-- Nonexpansiveness of `intervalProj a b`. -/
theorem abs_intervalProj_sub_le (a b x y : ℝ) :
    |intervalProj a b x - intervalProj a b y| ≤ |x - y| := by
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (intervalProj a b x), abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr (monotone_intervalProj a b hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact intervalProj_sub_le_of_le a b hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (monotone_intervalProj a b hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact intervalProj_sub_le_of_le a b hyx

end IntervalProjection

/-! ### Stationary point set -/

section StationarySet

/-- Stationary point set `{x | g x = 0}` of a gradient map `g : E → E`. -/
def stationarySet {E : Type*} [Zero E] (g : E → E) : Set E :=
  {x | g x = 0}

/-- Definitional formula for `stationarySet`. -/
lemma stationarySet_def {E : Type*} [Zero E] (g : E → E) :
    stationarySet g = {x | g x = 0} :=
  rfl

/-- Membership characterization for `stationarySet`. -/
@[simp, grind =]
lemma mem_stationarySet_iff {E : Type*} [Zero E] {g : E → E} {x : E} :
    x ∈ stationarySet g ↔ g x = 0 :=
  Iff.rfl

/-- Norm-vanishing characterization of `stationarySet` on normed groups. -/
theorem mem_stationarySet_iff_norm_eq_zero {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {x : E} :
    x ∈ stationarySet g ↔ ‖g x‖ = 0 :=
  norm_eq_zero.symm

/-- Identification of `stationarySet g` with `MonotoneEquation.zeroSet g`. -/
theorem stationarySet_eq_zeroSet {E : Type*} [Zero E] (g : E → E) :
    stationarySet g = MonotoneEquation.zeroSet g :=
  rfl

/-- Closedness of `stationarySet g` for continuous `g` on a `T1Space`. -/
theorem isClosed_stationarySet {E : Type*} [TopologicalSpace E] [T1Space E] [Zero E]
    {g : E → E} (hg : Continuous g) : IsClosed (stationarySet g) :=
  MonotoneEquation.isClosed_zeroSet hg

/-- Closedness of `stationarySet g` for an `L`-Lipschitz gradient field. -/
theorem isClosed_stationarySet_of_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) : IsClosed (stationarySet g) :=
  isClosed_stationarySet hsmooth.continuous_grad

/-- For a differentiable globally pseudo-convex pair `(f, g)`, stationary points coincide with
global minimizers. -/
theorem mem_stationarySet_iff_isMinOn_of_isPseudoConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} (hpc : Optimization.IsPseudoConvex f g)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) {x : E} :
    x ∈ stationarySet g ↔ IsMinOn f Set.univ x :=
  (hpc.isMinOn_iff_eq_zero hd x).symm

/-- For a differentiable globally convex pair `(f, g)`, stationary points coincide with global
minimizers. -/
theorem mem_stationarySet_iff_isMinOn_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} (hf : ConvexOn ℝ Set.univ f)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) {x : E} :
    x ∈ stationarySet g ↔ IsMinOn f Set.univ x :=
  mem_stationarySet_iff_isMinOn_of_isPseudoConvex (hf.isPseudoConvex_of_hasFDerivAt hd) hd

/-- Convexity of the stationary point set of a differentiable globally convex function. -/
theorem convex_stationarySet_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} (hf : ConvexOn ℝ Set.univ f)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    Convex ℝ (stationarySet g) := by
  intro x hx y hy a b ha hb hab
  rw [mem_stationarySet_iff_isMinOn_of_convexOn hf hd] at hx hy ⊢
  intro z hz
  have hconv := hf.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hxz : f x ≤ f z := hx hz
  have hyz : f y ≤ f z := hy hz
  simp only [smul_eq_mul] at hconv
  have hcomb : a * f x + b * f y ≤ (a + b) * f z := by nlinarith
  rw [hab, one_mul] at hcomb
  exact hconv.trans hcomb

/-- Convexity of the zero/stationary set of a continuous monotone operator. -/
theorem convex_stationarySet_of_monotone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : E → E} (hg : GameTheory.IsMonotoneOperatorOn Set.univ g)
    (hcont : Continuous g) : Convex ℝ (stationarySet g) := by
  rw [stationarySet_eq_zeroSet]
  exact MonotoneEquation.convex_zeroSet (fun x y ↦ hg x (Set.mem_univ _) y (Set.mem_univ _)) hcont

end StationarySet

/-! ### Section 2.1: Convexity, Monotonicity, Pseudo-Convexity, and Cocoercivity -/

section Section21

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order supporting-hyperplane characterization of global convexity on real inner product
spaces (matching the paper's definition of differentiable convexity). -/
theorem convexOn_univ_iff_tangent_le {f : E → ℝ} {g : E → E}
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    ConvexOn ℝ Set.univ f ↔ ∀ x y : E, f x + ⟪g x, y - x⟫_ℝ ≤ f y := by
  rw [convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (hd x).hasFDerivWithinAt)]
  simp only [Set.mem_univ, forall_const, innerSL_apply_apply]
  exact ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

/-- Equivalence between `GameTheory.IsMonotoneOperatorOn Set.univ T` and
`IsMonotoneOperator T`. -/
theorem isMonotoneOperatorOn_univ_iff_isMonotoneOperator {T : E → E} :
    GameTheory.IsMonotoneOperatorOn Set.univ T ↔ IsMonotoneOperator T := by
  simp [GameTheory.isMonotoneOperatorOn_iff, isMonotoneOperator_iff]

/-- Equivalence between global convexity of `f` and global monotonicity of its gradient `g`. -/
theorem convexOn_univ_iff_isMonotoneOperatorOn {f : E → ℝ} {g : E → E}
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    ConvexOn ℝ Set.univ f ↔ GameTheory.IsMonotoneOperatorOn Set.univ g := by
  rw [convexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (hd x).hasFDerivWithinAt), GameTheory.isMonotoneOperatorOn_iff]
  simp only [Set.mem_univ, forall_const, sub_apply, innerSL_apply_apply, ← inner_sub_left]

/-- Karamardian equivalence: a Fréchet differentiable function `f` with gradient `g` is
pseudo-convex in the Mangasarian sense if and only if its gradient `g` is pseudo-monotone. -/
theorem isPseudoConvex_iff_grad_pseudoMonotone {f : E → ℝ} {g : E → E}
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    Optimization.IsPseudoConvex f g ↔ GameTheory.IsPseudoMonotoneOperatorOn Set.univ g :=
  Optimization.isPseudoConvex_iff_isPseudoMonotoneOperatorOn hd

/-- Monotonicity of the gradient of a differentiable convex function. -/
theorem lem2_1_monotone {f : E → ℝ} {g : E → E} (hf : ConvexOn ℝ Set.univ f)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    GameTheory.IsMonotoneOperatorOn Set.univ g :=
  (convexOn_univ_iff_isMonotoneOperatorOn hd).mp hf

/-- Pseudo-monotonicity of the gradient of a differentiable convex function. -/
theorem lem2_1_pseudoMonotone {f : E → ℝ} {g : E → E} (hf : ConvexOn ℝ Set.univ f)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    GameTheory.IsPseudoMonotoneOperatorOn Set.univ g :=
  (lem2_1_monotone hf hd).isPseudoMonotoneOperatorOn

/-- Every differentiable convex function has a monotone (hence pseudo-monotone) gradient and is
pseudo-convex. -/
theorem lem2_1_monotone_and_pseudoMonotone {f : E → ℝ} {g : E → E} (hf : ConvexOn ℝ Set.univ f)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    GameTheory.IsMonotoneOperatorOn Set.univ g ∧
      GameTheory.IsPseudoMonotoneOperatorOn Set.univ g ∧
      Optimization.IsPseudoConvex f g :=
  ⟨lem2_1_monotone hf hd, lem2_1_pseudoMonotone hf hd, hf.isPseudoConvex_of_hasFDerivAt hd⟩

/-- Quadratic descent inequality for an `L`-Lipschitz gradient potential. -/
theorem lem2_2_descent_lemma {L : ℝ} {f : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    ∀ x y : E, f x ≤ f y + ⟪g y, x - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2 :=
  fun x y ↦ hsmooth.apply_le_add_inner_add_div_norm_sq y x

/-- Baillon–Haddad `(1 / L)`-cocoercivity for a convex potential with `L`-Lipschitz gradient
(`0 < L`). -/
theorem lem2_3_cocoercive_of_convex {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    ∀ x y : E, (1 / L) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ :=
  (baillon_haddad_iff hL hsmooth.hasFDerivAt).mp ⟨hf, hsmooth.lipschitz⟩

/-- `IsCocoercive (1 / L) g` formulation for a convex potential with `L`-Lipschitz gradient
(`0 < L`). -/
theorem isCocoercive_of_convex_hasLipschitzGrad {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    IsCocoercive (1 / L) g :=
  (baillon_haddad_isCocoercive_iff hL hsmooth.hasFDerivAt).mp ⟨hf, hsmooth.lipschitz⟩

/-- Anchored cocoercivity bound `‖g x‖ ^ 2 ≤ L * ⟪g x, x - xStar⟫_ℝ` at any stationary point
`g xStar = 0`, valid for all `L ≥ 0`. -/
theorem lem2_3_anchor {L : ℝ} {f : E → ℝ} {g : E → E} (hf : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {xStar : E} (hxStar : g xStar = 0) (x : E) :
    ‖g x‖ ^ 2 ≤ L * ⟪g x, x - xStar⟫_ℝ := by
  rcases hsmooth.nonneg.eq_or_lt with hL0 | hLpos
  · have hlip := hsmooth.lipschitz x xStar
    rw [← hL0, zero_mul, norm_le_zero_iff, sub_eq_zero, hxStar] at hlip
    simp [hlip, ← hL0]
  · have hc := lem2_3_cocoercive_of_convex hLpos hf hsmooth x xStar
    rw [hxStar, sub_zero] at hc
    have hmul := mul_le_mul_of_nonneg_left hc hLpos.le
    rwa [← mul_assoc, mul_one_div_cancel hLpos.ne', one_mul] at hmul

end Section21

/-! ### Section 2.2: Prediction-Correction Update Operators and Directional Rotation -/

section IPCAndRotation

section LinearAlgebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Adjusted direction `u - β • (u - v)` interpolating between `u` (`β = 0`) and `v` (`β = 1`). -/
def adjustedDir (β : ℝ) (u v : E) : E :=
  u - β • (u - v)

/-- Definitional formula for `adjustedDir`. -/
lemma adjustedDir_def (β : ℝ) (u v : E) :
    adjustedDir β u v = u - β • (u - v) :=
  rfl

/-- At `β = 0`, `adjustedDir 0 u v = u`. -/
@[simp, grind =]
lemma adjustedDir_zero (u v : E) : adjustedDir 0 u v = u := by
  simp [adjustedDir]

/-- At `β = 1`, `adjustedDir 1 u v = v`. -/
@[simp, grind =]
lemma adjustedDir_one (u v : E) : adjustedDir 1 u v = v := by
  simp [adjustedDir]

/-- At `β = 1 / 2`, `adjustedDir (1 / 2) u v = (1 / 2 : ℝ) • (u + v)`. -/
lemma adjustedDir_half (u v : E) : adjustedDir (1 / 2) u v = (1 / 2 : ℝ) • (u + v) := by
  rw [adjustedDir_def]
  module

/-- Convex/affine combination identity `adjustedDir β u v = (1 - β) • u + β • v`. -/
lemma adjustedDir_eq_convexComb (β : ℝ) (u v : E) :
    adjustedDir β u v = (1 - β) • u + β • v := by
  rw [adjustedDir_def]
  module

/-- Displacement from `u`: `adjustedDir β u v - u = β • (v - u)`. -/
lemma adjustedDir_sub_left (β : ℝ) (u v : E) :
    adjustedDir β u v - u = β • (v - u) := by
  rw [adjustedDir_def]
  module

/-- For `β ∈ Set.Icc 0 1`, `adjustedDir β u v` lies on the segment between `u` and `v`. -/
theorem adjustedDir_mem_segment {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (u v : E) :
    adjustedDir β u v ∈ segment ℝ u v := by
  rw [adjustedDir_eq_convexComb]
  exact ⟨1 - β, β, sub_nonneg.mpr hβ.2, hβ.1, sub_add_cancel 1 β, rfl⟩

/-- Single improved prediction-correction step:
given `z = x - h • g x`, returns `x - h • (g x - β • (g x - g z))`. -/
def ipcStep (h β : ℝ) (g : E → E) (x : E) : E :=
  x - h • (g x - β • (g x - g (x - h • g x)))

/-- Definitional formula for `ipcStep`. -/
lemma ipcStep_def (h β : ℝ) (g : E → E) (x : E) :
    ipcStep h β g x = x - h • (g x - β • (g x - g (x - h • g x))) :=
  rfl

/-- Writing `ipcStep` in terms of `adjustedDir`. -/
lemma ipcStep_eq_adjustedDir (h β : ℝ) (g : E → E) (x : E) :
    ipcStep h β g x = x - h • adjustedDir β (g x) (g (x - h • g x)) :=
  rfl

/-- At `β = 0`, `ipcStep` reduces to explicit Euler / gradient descent `x - h • g x`. -/
@[simp, grind =]
theorem ipcStep_zero_beta (h : ℝ) (g : E → E) (x : E) :
    ipcStep h 0 g x = x - h • g x := by
  simp [ipcStep_def]

/-- At `β = 1`, `ipcStep` reduces to the extragradient / FBF step `x - h • g (x - h • g x)`. -/
@[simp, grind =]
theorem ipcStep_one_beta (h : ℝ) (g : E → E) (x : E) :
    ipcStep h 1 g x = x - h • g (x - h • g x) := by
  simp [ipcStep_def]

/-- At `β = 1 / 2`, `ipcStep` reduces to the explicit trapezoidal predictor-corrector step
`x - (h / 2) • (g x + g (x - h • g x))`. -/
theorem ipcStep_half_beta (h : ℝ) (g : E → E) (x : E) :
    ipcStep h (1 / 2) g x = x - (h / 2) • (g x + g (x - h • g x)) := by
  rw [ipcStep_eq_adjustedDir, adjustedDir_half, smul_smul]
  ring_nf

/-- Step displacement identity `ipcStep h β g x - x = -(h • ((1 - β) • g x + β • g z))`. -/
theorem ipcStep_sub_self (h β : ℝ) (g : E → E) (x : E) :
    ipcStep h β g x - x = -(h • ((1 - β) • g x + β • g (x - h • g x))) := by
  rw [ipcStep_eq_adjustedDir, adjustedDir_eq_convexComb]
  abel

/-- Affine interpolation identity between gradient descent (`β = 0`) and extragradient (`β = 1`):
`ipcStep h β g x = (1 - β) • ipcStep h 0 g x + β • ipcStep h 1 g x`. -/
theorem ipcStep_affine_interp (h β : ℝ) (g : E → E) (x : E) :
    ipcStep h β g x = (1 - β) • ipcStep h 0 g x + β • ipcStep h 1 g x := by
  rw [ipcStep_eq_adjustedDir, adjustedDir_eq_convexComb, ipcStep_zero_beta, ipcStep_one_beta]
  module

/-- Displacement interpolation identity:
`ipcStep h β g x - x = (1 - β) • (ipcStep h 0 g x - x) + β • (ipcStep h 1 g x - x)`. -/
theorem ipcStep_sub_self_affine (h β : ℝ) (g : E → E) (x : E) :
    ipcStep h β g x - x = (1 - β) • (ipcStep h 0 g x - x) + β • (ipcStep h 1 g x - x) := by
  rw [ipcStep_affine_interp h β g x]
  module

/-- For `β ∈ Set.Icc 0 1`, `ipcStep h β g x` lies on the segment between the gradient-descent
step `ipcStep h 0 g x` and the extragradient step `ipcStep h 1 g x`. -/
theorem ipcStep_mem_segment (h : ℝ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (g : E → E) (x : E) :
    ipcStep h β g x ∈ segment ℝ (ipcStep h 0 g x) (ipcStep h 1 g x) := by
  rw [ipcStep_affine_interp h β g x]
  exact ⟨1 - β, β, sub_nonneg.mpr hβ.2, hβ.1, sub_add_cancel 1 β, rfl⟩

/-- Scaled improved prediction-correction step with decoupled correction multiplier `η * α * h`
(used in convex prediction-correction). -/
def scaledIpcStep (η α h β : ℝ) (g : E → E) (x : E) : E :=
  x - (η * α * h) • (g x - β • (g x - g (x - h • g x)))

/-- Definitional formula for `scaledIpcStep`. -/
lemma scaledIpcStep_def (η α h β : ℝ) (g : E → E) (x : E) :
    scaledIpcStep η α h β g x = x - (η * α * h) • (g x - β • (g x - g (x - h • g x))) :=
  rfl

/-- At `η = 1, α = 1`, `scaledIpcStep` coincides with `ipcStep`. -/
@[simp]
lemma scaledIpcStep_one_one (h β : ℝ) (g : E → E) (x : E) :
    scaledIpcStep 1 1 h β g x = ipcStep h β g x := by
  simp [scaledIpcStep_def, ipcStep_def]

end LinearAlgebraic

section RotationGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Norm of the deviation of `adjustedDir β u v` from `u`: `|β| * ‖v - u‖`. -/
theorem norm_adjustedDir_sub_left (β : ℝ) (u v : E) :
    ‖adjustedDir β u v - u‖ = |β| * ‖v - u‖ := by
  rw [adjustedDir_sub_left, norm_smul, Real.norm_eq_abs]

/-- For `0 ≤ β`, the deviation `‖adjustedDir β u v - u‖` equals `β * ‖v - u‖`. -/
theorem norm_adjustedDir_sub_left_of_nonneg {β : ℝ} (hβ : 0 ≤ β) (u v : E) :
    ‖adjustedDir β u v - u‖ = β * ‖v - u‖ := by
  rw [norm_adjustedDir_sub_left, abs_of_nonneg hβ]

/-- Distance between `ipcStep h β g x` and the gradient-descent step `ipcStep h 0 g x`. -/
theorem norm_ipcStep_sub_ipcStep_zero (h β : ℝ) (g : E → E) (x : E) :
    ‖ipcStep h β g x - ipcStep h 0 g x‖ = |h * β| * ‖g (x - h • g x) - g x‖ := by
  have hdiff : ipcStep h β g x - ipcStep h 0 g x =
      (h * β) • (g x - g (x - h • g x)) := by
    rw [ipcStep_def, ipcStep_zero_beta]
    module
  rw [hdiff, norm_smul, Real.norm_eq_abs, norm_sub_rev]

/-- Exact Pythagorean inner-product/norm identity for `adjustedDir β u v`:
`(‖u‖ * ‖adjustedDir β u v‖) ^ 2 = ⟪u, adjustedDir β u v⟫_ℝ ^ 2 +
β ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2)`. -/
theorem inner_adjustedDir_sq_formula (β : ℝ) (u v : E) :
    (‖u‖ * ‖adjustedDir β u v‖) ^ 2 =
      ⟪u, adjustedDir β u v⟫_ℝ ^ 2 + β ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2) := by
  rw [adjustedDir_eq_convexComb, mul_pow, ← real_inner_self_eq_norm_sq u,
    ← real_inner_self_eq_norm_sq v, ← real_inner_self_eq_norm_sq ((1 - β) • u + β • v)]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm v u]
  ring

private lemma strictMono_div_sqrt_add {Δ : ℝ} (hΔ : 0 < Δ) :
    StrictMono (fun t : ℝ ↦ t / Real.sqrt (t ^ 2 + Δ)) := by
  intro t₁ t₂ hlt
  have hd₁ : 0 < Real.sqrt (t₁ ^ 2 + Δ) := Real.sqrt_pos.mpr (by positivity)
  have hd₂ : 0 < Real.sqrt (t₂ ^ 2 + Δ) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_div_iff₀ hd₁ hd₂]
  rcases lt_or_ge t₁ 0 with ht₁ | ht₁
  · rcases le_or_gt 0 t₂ with ht₂ | ht₂
    · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos ht₁ hd₂) (mul_nonneg ht₂ hd₁.le)
    · have hsq : (-t₂) ^ 2 * (t₁ ^ 2 + Δ) < (-t₁) ^ 2 * (t₂ ^ 2 + Δ) := by
        have hlt2 : (-t₂) ^ 2 < (-t₁) ^ 2 := by nlinarith
        nlinarith
      have hroot : (-t₂) * Real.sqrt (t₁ ^ 2 + Δ) < (-t₁) * Real.sqrt (t₂ ^ 2 + Δ) := by
        refine (sq_lt_sq₀ (mul_nonneg (by linarith) hd₁.le)
          (mul_nonneg (by linarith) hd₂.le)).mp ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        exact hsq
      linarith
  · have hsq : t₁ ^ 2 * (t₂ ^ 2 + Δ) < t₂ ^ 2 * (t₁ ^ 2 + Δ) := by
      have hlt2 : t₁ ^ 2 < t₂ ^ 2 := by nlinarith
      nlinarith
    refine (sq_lt_sq₀ (mul_nonneg ht₁ hd₂.le) (mul_nonneg (ht₁.trans hlt.le) hd₁.le)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    exact hsq

private lemma sgn_monotone_aux {x y : ℝ} (h : x ≤ y) :
    (if x = 0 then (0 : ℝ) else if 0 < x then 1 else -1) ≤
      if y = 0 then 0 else if 0 < y then 1 else -1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy
  · simp [hx.ne, not_lt.mpr hx.le, hy.ne, not_lt.mpr hy.le]
  · simp [hx.ne, not_lt.mpr hx.le]
  · simp [hx.ne, not_lt.mpr hx.le, hy.ne', hy]
  · linarith
  · simp
  · simp [hy.ne', hy]
  · linarith
  · linarith
  · simp [hx.ne', hx, hy.ne', hy]

private lemma adjustedDir_inner_eq (β : ℝ) (u v : E) :
    ⟪u, adjustedDir β u v⟫_ℝ = ‖u‖ ^ 2 + β * ⟪u, v - u⟫_ℝ := by
  rw [adjustedDir_eq_convexComb, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, inner_sub_right,
    real_inner_self_eq_norm_sq]
  ring

private lemma adjustedDir_mul_norm_eq (β : ℝ) (u v : E) :
    ‖u‖ * ‖adjustedDir β u v‖ =
      Real.sqrt ((‖u‖ ^ 2 + β * ⟪u, v - u⟫_ℝ) ^ 2 +
        β ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2)) := by
  rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg (adjustedDir β u v))),
    inner_adjustedDir_sq_formula, adjustedDir_inner_eq]

private lemma cos_adjustedDir_eq_of_pos {u v : E} {β : ℝ} (hβ : 0 < β) :
    ⟪u, adjustedDir β u v⟫_ℝ / (‖u‖ * ‖adjustedDir β u v‖) =
      (‖u‖ ^ 2 / β + ⟪u, v - u⟫_ℝ) /
        Real.sqrt ((‖u‖ ^ 2 / β + ⟪u, v - u⟫_ℝ) ^ 2 +
          (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2)) := by
  rw [adjustedDir_inner_eq, adjustedDir_mul_norm_eq]
  have hsq : (‖u‖ ^ 2 + β * ⟪u, v - u⟫_ℝ) ^ 2 +
      β ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2) =
      β ^ 2 * ((‖u‖ ^ 2 / β + ⟪u, v - u⟫_ℝ) ^ 2 +
        (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2)) := by
    field_simp [hβ.ne']
  rw [hsq, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ.le]
  field_simp [hβ.ne']

/-- Monotonicity of the angle cosine between `u` and `adjustedDir β u v` as `β ≥ 0` increases:
rotating from `u` (`β = 0`) toward `v` (`β = 1`) non-increases the cosine of the angle with `u`. -/
theorem antitoneOn_cos_adjustedDir (u v : E) :
    AntitoneOn (fun β : ℝ ↦ ⟪u, adjustedDir β u v⟫_ℝ / (‖u‖ * ‖adjustedDir β u v‖))
      (Set.Ici 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  rcases hle.eq_or_lt with rfl | hlt
  · rfl
  have ha : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  have hΔ : 0 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
    have hsq := (sq_le_sq₀ (abs_nonneg ⟪u, v⟫_ℝ) (by positivity)).mpr (abs_real_inner_le_norm u v)
    rw [sq_abs, mul_pow] at hsq
    linarith
  set b : ℝ := ⟪u, v - u⟫_ℝ
  rcases hΔ.eq_or_lt with hΔ0 | hΔpos
  · have hcos : ∀ β : ℝ, ⟪u, adjustedDir β u v⟫_ℝ / (‖u‖ * ‖adjustedDir β u v‖) =
        if ‖u‖ ^ 2 + β * b = 0 then 0
        else if 0 < ‖u‖ ^ 2 + β * b then 1 else -1 := by
      intro β
      rw [adjustedDir_inner_eq, adjustedDir_mul_norm_eq, ← hΔ0, mul_zero, add_zero,
        Real.sqrt_sq_eq_abs]
      split_ifs with h0 hpos
      · simpa [b] using h0
      · rw [abs_of_pos hpos, div_self hpos.ne']
      · have hneg : ‖u‖ ^ 2 + β * b < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
        rw [abs_of_neg hneg, div_eq_iff (by linarith : -(‖u‖ ^ 2 + β * b) ≠ 0)]
        ring
    dsimp only
    rw [hcos β₁, hcos β₂]
    rcases le_or_gt b 0 with hb | hb
    · exact sgn_monotone_aux (by nlinarith)
    · have hp1 : 0 < ‖u‖ ^ 2 + β₁ * b := by nlinarith [Set.mem_Ici.mp hβ₁]
      have hp2 : 0 < ‖u‖ ^ 2 + β₂ * b := by nlinarith [Set.mem_Ici.mp hβ₂]
      simp [hp1.ne', hp1, hp2.ne', hp2]
  · have hβ₂_pos : 0 < β₂ := lt_of_le_of_lt (Set.mem_Ici.mp hβ₁) hlt
    rcases (Set.mem_Ici.mp hβ₁).eq_or_lt with rfl | hβ₁_pos
    · dsimp only
      rw [adjustedDir_zero, real_inner_self_eq_norm_sq, ← sq, div_self ha.ne',
        cos_adjustedDir_eq_of_pos hβ₂_pos]
      have hden_pos : 0 < Real.sqrt ((‖u‖ ^ 2 / β₂ + b) ^ 2 +
          (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2)) :=
        Real.sqrt_pos.mpr (by positivity)
      exact (div_le_one hden_pos).mpr (Real.le_sqrt_of_sq_le (by linarith))
    · dsimp only
      rw [cos_adjustedDir_eq_of_pos hβ₁_pos, cos_adjustedDir_eq_of_pos hβ₂_pos]
      exact (strictMono_div_sqrt_add hΔpos (by gcongr)).le

/-- Strict monotonicity (decreasing cosine, increasing angle) when `u` and `v` are non-collinear
(`|⟪u, v⟫_ℝ| < ‖u‖ * ‖v‖`). -/
theorem strictAntiOn_cos_adjustedDir {u v : E} (hnc : |⟪u, v⟫_ℝ| < ‖u‖ * ‖v‖) :
    StrictAntiOn (fun β : ℝ ↦ ⟪u, adjustedDir β u v⟫_ℝ / (‖u‖ * ‖adjustedDir β u v‖))
      (Set.Ici 0) := by
  have hΔpos : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
    have hsq := (sq_lt_sq₀ (abs_nonneg ⟪u, v⟫_ℝ) (by positivity)).mpr hnc
    rw [sq_abs, mul_pow] at hsq
    linarith
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hnc
  have ha : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hβ₂_pos : 0 < β₂ := lt_of_le_of_lt (Set.mem_Ici.mp hβ₁) hlt
  rcases (Set.mem_Ici.mp hβ₁).eq_or_lt with rfl | hβ₁_pos
  · dsimp only
    rw [adjustedDir_zero, real_inner_self_eq_norm_sq, ← sq, div_self ha.ne',
      cos_adjustedDir_eq_of_pos hβ₂_pos]
    have hden_pos : 0 < Real.sqrt ((‖u‖ ^ 2 / β₂ + ⟪u, v - u⟫_ℝ) ^ 2 +
        (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2)) :=
      Real.sqrt_pos.mpr (by positivity)
    exact (div_lt_one hden_pos).mpr (Real.lt_sqrt_of_sq_lt (by linarith))
  · dsimp only
    rw [cos_adjustedDir_eq_of_pos hβ₁_pos, cos_adjustedDir_eq_of_pos hβ₂_pos]
    exact strictMono_div_sqrt_add hΔpos (by gcongr)

/-- Whenever `u` and `v` are non-collinear (`|⟪u, v⟫_ℝ| < ‖u‖ * ‖v‖`), `adjustedDir β u v` never
vanishes for any `β : ℝ`. -/
theorem adjustedDir_ne_zero_of_noncollinear {u v : E} (hnc : |⟪u, v⟫_ℝ| < ‖u‖ * ‖v‖) (β : ℝ) :
    adjustedDir β u v ≠ 0 := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hnc
  rcases eq_or_ne β 0 with rfl | hβ0
  · simpa using hu0
  have hΔpos : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
    have hsq := (sq_lt_sq₀ (abs_nonneg ⟪u, v⟫_ℝ) (by positivity)).mpr hnc
    rw [sq_abs, mul_pow] at hsq
    linarith
  have hsq_pos : 0 < (‖u‖ * ‖adjustedDir β u v‖) ^ 2 := by
    rw [inner_adjustedDir_sq_formula]
    have h1 : 0 ≤ ⟪u, adjustedDir β u v⟫_ℝ ^ 2 := sq_nonneg _
    have h2 : 0 < β ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2) :=
      mul_pos (sq_pos_iff.mpr hβ0) hΔpos
    linarith
  intro h0
  rw [h0, norm_zero, mul_zero, sq] at hsq_pos
  norm_num at hsq_pos

/-- Continuity of the rotation cosine `β ↦ ⟪u, adjustedDir β u v⟫_ℝ / (‖u‖ * ‖adjustedDir β u v‖)`
when `u` and `v` are non-collinear. -/
theorem continuous_cos_adjustedDir {u v : E} (hnc : |⟪u, v⟫_ℝ| < ‖u‖ * ‖v‖) :
    Continuous (fun β : ℝ ↦ ⟪u, adjustedDir β u v⟫_ℝ / (‖u‖ * ‖adjustedDir β u v‖)) := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hnc
  have hcont_dir : Continuous (fun β : ℝ ↦ adjustedDir β u v) := by
    simp only [adjustedDir_eq_convexComb]
    fun_prop
  refine Continuous.div (continuous_const.inner hcont_dir)
    (continuous_const.mul hcont_dir.norm) fun β ↦ ?_
  exact mul_ne_zero (norm_ne_zero_iff.mpr hu0)
    (norm_ne_zero_iff.mpr (adjustedDir_ne_zero_of_noncollinear hnc β))

/-- Monotonicity of the rotation cosine for the IPC gradient direction
`d(β) = adjustedDir β (g x) (g (x - h • g x))` on `β ∈ Set.Icc 0 1`. -/
theorem antitoneOn_cos_ipcDir (h : ℝ) (g : E → E) (x : E) :
    AntitoneOn (fun β : ℝ ↦
      ⟪g x, adjustedDir β (g x) (g (x - h • g x))⟫_ℝ /
        (‖g x‖ * ‖adjustedDir β (g x) (g (x - h • g x))‖)) (Set.Icc 0 1) :=
  (antitoneOn_cos_adjustedDir (g x) (g (x - h • g x))).mono Set.Icc_subset_Ici_self

/-- Strict monotonicity (increasing angle) of the IPC gradient direction
`d(β) = adjustedDir β (g x) (g (x - h • g x))` on `β ∈ Set.Icc 0 1` when `g x` and
`g (x - h • g x)` are non-collinear. -/
theorem strictAntiOn_cos_ipcDir {h : ℝ} {g : E → E} {x : E}
    (hnc : |⟪g x, g (x - h • g x)⟫_ℝ| < ‖g x‖ * ‖g (x - h • g x)‖) :
    StrictAntiOn (fun β : ℝ ↦
      ⟪g x, adjustedDir β (g x) (g (x - h • g x))⟫_ℝ /
        (‖g x‖ * ‖adjustedDir β (g x) (g (x - h • g x))‖)) (Set.Icc 0 1) :=
  (strictAntiOn_cos_adjustedDir hnc).mono Set.Icc_subset_Ici_self

end RotationGeometry

end IPCAndRotation

/-! ### Gradient Flow, Discrete Schemes, and Local Truncation Error -/

section GradientFlowAndSchemes

section GradientFlowDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gradient-flow ODE solution predicate: `x 0 = x0` and `x'(t) = -g (x t)` for all `t ≥ 0`. -/
def IsGradientFlow (g : E → E) (x0 : E) (x : ℝ → E) : Prop :=
  x 0 = x0 ∧ ∀ t ≥ 0, HasDerivAt x (-g (x t)) t

/-- Definitional formula for `IsGradientFlow`. -/
lemma isGradientFlow_def (g : E → E) (x0 : E) (x : ℝ → E) :
    IsGradientFlow g x0 x = (x 0 = x0 ∧ ∀ t ≥ 0, HasDerivAt x (-g (x t)) t) :=
  rfl

/-- Logical equivalence unfolding `IsGradientFlow`. -/
@[simp, grind =]
lemma isGradientFlow_iff {g : E → E} {x0 : E} {x : ℝ → E} :
    IsGradientFlow g x0 x ↔ x 0 = x0 ∧ ∀ t ≥ 0, HasDerivAt x (-g (x t)) t :=
  Iff.rfl

/-- Initial condition `x 0 = x0` of a gradient flow. -/
lemma IsGradientFlow.initial {g : E → E} {x0 : E} {x : ℝ → E} (hx : IsGradientFlow g x0 x) :
    x 0 = x0 :=
  hx.1

/-- Derivative identity along a gradient flow for `t ≥ 0`. -/
lemma IsGradientFlow.hasDerivAt {g : E → E} {x0 : E} {x : ℝ → E} (hx : IsGradientFlow g x0 x)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivAt x (-g (x t)) t :=
  hx.2 t ht

/-- Any equilibrium limit `xStar = lim_{t → ∞} x(t)` of a gradient-flow solution for a continuous
vector field `g` is a stationary point (`g xStar = 0`). -/
theorem tendsto_stationarySet_of_isGradientFlow {g : E → E} {x0 xStar : E} {x : ℝ → E}
    (hx : IsGradientFlow g x0 x) (hg : Continuous g) (hlim : Tendsto x atTop (𝓝 xStar)) :
    xStar ∈ stationarySet g := by
  rw [mem_stationarySet_iff_norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hgx : Tendsto (fun t ↦ g (x t)) atTop (𝓝 (g xStar)) := (hg.tendsto xStar).comp hlim
  have h1 : ∀ᶠ s in atTop, ‖g (x s) - g xStar‖ ≤ ε / 2 := by
    filter_upwards [hgx.eventually (Metric.closedBall_mem_nhds (g xStar) (half_pos hε))] with s hs
    simpa [Metric.mem_closedBall, dist_eq_norm] using hs
  have h2 : ∀ᶠ s in atTop, ‖x s - xStar‖ ≤ ε / 4 := by
    filter_upwards [hlim.eventually
      (Metric.closedBall_mem_nhds xStar (div_pos hε (by norm_num : (0 : ℝ) < 4)))]
      with s hs
    simpa [Metric.mem_closedBall, dist_eq_norm] using hs
  rw [eventually_atTop] at h1 h2
  obtain ⟨T₁, hT₁⟩ := h1
  obtain ⟨T₂, hT₂⟩ := h2
  set t : ℝ := max 0 (max T₁ T₂)
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : T₁ ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have ht2 : T₂ ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  let ψ : ℝ → E := fun s ↦ x s + s • g xStar
  have hψ_deriv : ∀ s ∈ Set.Icc t (t + 1),
      HasDerivWithinAt ψ (-g (x s) + g xStar) (Set.Icc t (t + 1)) s := fun s hs ↦ by
    have hs0 : 0 ≤ s := ht0.trans hs.1
    have hsm : HasDerivAt (fun r : ℝ ↦ r • g xStar) (g xStar) s := by
      simpa using (hasDerivAt_id s).smul_const (g xStar)
    exact ((hx.hasDerivAt hs0).add hsm).hasDerivWithinAt
  have hψ_bound : ∀ s ∈ Set.Ico t (t + 1), ‖-g (x s) + g xStar‖ ≤ ε / 2 := fun s hs ↦ by
    rw [show -g (x s) + g xStar = -(g (x s) - g xStar) by abel, norm_neg]
    exact hT₁ s (ht1.trans hs.1)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hψ_deriv hψ_bound (t + 1)
    (Set.right_mem_Icc.mpr (by linarith))
  have hψ_diff : ψ (t + 1) - ψ t = (x (t + 1) - x t) + g xStar := by
    dsimp only [ψ]
    rw [add_smul, one_smul]
    abel
  have hnorm_diff : ‖(x (t + 1) - x t) + g xStar‖ ≤ ε / 2 := by
    rw [hψ_diff, add_sub_cancel_left, mul_one] at hmvt
    exact hmvt
  have hx_diff : ‖x (t + 1) - x t‖ ≤ ε / 2 := by
    have hsplit : x (t + 1) - x t = (x (t + 1) - xStar) - (x t - xStar) := by abel
    rw [hsplit]
    exact (norm_sub_le _ _).trans (by linarith [hT₂ (t + 1) (by linarith), hT₂ t ht2])
  have hgx_eq : g xStar = ((x (t + 1) - x t) + g xStar) - (x (t + 1) - x t) := by abel
  calc ‖g xStar‖ = ‖((x (t + 1) - x t) + g xStar) - (x (t + 1) - x t)‖ := congrArg norm hgx_eq
    _ ≤ ‖(x (t + 1) - x t) + g xStar‖ + ‖x (t + 1) - x t‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hnorm_diff hx_diff
    _ = ε := by ring

/-- Point form of `tendsto_stationarySet_of_isGradientFlow`: `g xStar = 0`. -/
theorem eq_zero_of_isGradientFlow_tendsto {g : E → E} {x0 xStar : E} {x : ℝ → E}
    (hx : IsGradientFlow g x0 x) (hg : Continuous g) (hlim : Tendsto x atTop (𝓝 xStar)) :
    g xStar = 0 :=
  tendsto_stationarySet_of_isGradientFlow hx hg hlim

/-- Concrete exponential-decay witness for `IsGradientFlow`: for `g = id` on any normed space
`E`, `t ↦ Real.exp (-t) • x0` is a gradient-flow trajectory starting at `x0`. -/
theorem isGradientFlow_exp_neg_smul (x0 : E) :
    IsGradientFlow (id : E → E) x0 (fun t : ℝ ↦ Real.exp (-t) • x0) := by
  refine ⟨by simp, fun t _ ↦ ?_⟩
  refine (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).smul_const x0).congr_deriv ?_
  rw [id_eq, mul_neg, mul_one, neg_smul]

end GradientFlowDef

section GradientFlowEnergyAndSchemes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Energy dissipation along a gradient flow: `(f ∘ x)'(t) = -‖g (x t)‖ ^ 2` for `t ≥ 0`. -/
theorem hasDerivAt_comp_isGradientFlow {f : E → ℝ} {g : E → E} {x0 : E} {x : ℝ → E}
    (hx : IsGradientFlow g x0 x) (hf : ∀ y : E, HasFDerivAt f (innerSL ℝ (g y)) y)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (f ∘ x) (-‖g (x t)‖ ^ 2) t := by
  have hcomp := (hf (x t)).comp_hasDerivAt t (hx.hasDerivAt ht)
  simpa [Function.comp_def, innerSL_apply_apply, inner_neg_right,
    real_inner_self_eq_norm_sq] using hcomp

end GradientFlowEnergyAndSchemes

section DiscreteSchemeEquivalences

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Replacing `xNext` in the implicit Euler update `x - h • g xNext` by the explicit Euler
prediction `ipcStep h 0 g x` yields `ipcStep h 1 g x` (extragradient / FBF). -/
theorem implicitEuler_approx_eq_ipcStep_one (h : ℝ) (g : E → E) (x : E) :
    x - h • g (ipcStep h 0 g x) = ipcStep h 1 g x := by
  rw [ipcStep_zero_beta, ipcStep_one_beta]

/-- Equivalence between the implicit midpoint rectangle scheme
`xNext = x - h • g ((1 / 2) • (xNext + x))` and the extended proximal point scheme
`z = x - (h / 2) • g z`, `xNext = z + (z - x)`. -/
theorem eqn1_8_iff_eqn1_9 (h : ℝ) (g : E → E) (x xNext : E) :
    xNext = x - h • g ((1 / 2 : ℝ) • (xNext + x)) ↔
      ∃ z : E, z = x - (h / 2) • g z ∧ xNext = z + (z - x) := by
  constructor
  · intro hx
    refine ⟨(1 / 2 : ℝ) • (xNext + x), ?_, ?_⟩
    · conv_lhs => rw [hx]
      simp only [div_eq_mul_inv]
      module
    · module
  · rintro ⟨z, hz, hx⟩
    have hz_eq : (1 / 2 : ℝ) • (xNext + x) = z := by
      rw [hx]
      module
    rw [hz_eq]
    conv_lhs => rw [hx, hz]
    simp only [div_eq_mul_inv]
    module

/-- Unique characterization of the intermediate point `z` in the extended proximal point
reformulation of the midpoint rectangle scheme. -/
theorem midpoint_scheme_z_unique {x xNext z : E}
    (hx : xNext = z + (z - x)) : z = (1 / 2 : ℝ) • (xNext + x) := by
  rw [hx]
  module

/-- Algebraic identity rewriting the implicit trapezoidal scheme as an adjusted gradient update
with coefficient `β = 1 / 2`. -/
theorem trapezoidal_implicit_eq (h : ℝ) (g : E → E) (x xNext : E) :
    x - (h / 2) • (g xNext + g x) =
      x - h • (g x - (1 / 2 : ℝ) • (g x - g xNext)) := by
  simp only [div_eq_mul_inv]
  module

/-- Replacing `xNext` in the implicit trapezoidal scheme by the explicit Euler prediction
`ipcStep h 0 g x` yields `ipcStep h (1 / 2) g x`. -/
theorem trapezoidal_approx_eq_ipcStep_half (h : ℝ) (g : E → E) (x : E) :
    x - (h / 2) • (g (ipcStep h 0 g x) + g x) = ipcStep h (1 / 2) g x := by
  rw [ipcStep_zero_beta, ipcStep_half_beta, add_comm]

end DiscreteSchemeEquivalences

/-! ### Local Truncation Error Analysis against Gradient Flow -/

section LocalTruncationError

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Power-rate integration lemma via inner-product comparison: if `φ 0 = 0` and `‖φ' t‖ ≤ K * t ^ n`
for all `t ∈ [0, h]`, then `‖φ h‖ ≤ (K / (n + 1)) * h ^ (n + 1)`. -/
private lemma norm_le_mul_pow_of_deriv_bound {φ φ' : ℝ → E} {K h : ℝ} (n : ℕ)
    (hK : 0 ≤ K) (hh : 0 ≤ h) (h0 : φ 0 = 0)
    (hderiv : ∀ t ∈ Set.Icc 0 h, HasDerivAt φ (φ' t) t)
    (hbound : ∀ t ∈ Set.Icc 0 h, ‖φ' t‖ ≤ K * t ^ n) :
    ‖φ h‖ ≤ (K / (n + 1 : ℝ)) * h ^ (n + 1) := by
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp [h0]
  set u : E := φ h
  let θ : ℝ → ℝ := fun t ↦ ⟪u, φ t⟫_ℝ - ‖u‖ * (K / (n + 1 : ℝ)) * t ^ (n + 1)
  have hθ_deriv : ∀ t ∈ Set.Icc 0 h,
      HasDerivAt θ (⟪u, φ' t⟫_ℝ - ‖u‖ * K * t ^ n) t := fun t ht ↦ by
    have hinner : HasDerivAt (fun s ↦ ⟪u, φ s⟫_ℝ) ⟪u, φ' t⟫_ℝ t :=
      (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t (hderiv t ht)
    have hpow : HasDerivAt (fun s : ℝ ↦ ‖u‖ * (K / (n + 1 : ℝ)) * s ^ (n + 1))
        (‖u‖ * K * t ^ n) t := by
      have hp := (hasDerivAt_pow (n + 1) t).const_mul (‖u‖ * (K / (n + 1 : ℝ)))
      refine hp.congr_deriv ?_
      have hn1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [Nat.add_sub_cancel, hn1]
      have hnz : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hnz]
    exact hinner.sub hpow
  have hθ_cont : ContinuousOn θ (Set.Icc 0 h) := fun t ht ↦
    (hθ_deriv t ht).continuousAt.continuousWithinAt
  have hneg_mono : MonotoneOn (fun t ↦ -θ t) (Set.Icc 0 h) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ -(⟪u, φ' t⟫_ℝ - ‖u‖ * K * t ^ n))
      (convex_Icc 0 h) hθ_cont.neg ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hθ_deriv t (Set.Ioo_subset_Icc_self ht)).neg.hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hcs := real_inner_le_norm u (φ' t)
      have hb := mul_le_mul_of_nonneg_left (hbound t (Set.Ioo_subset_Icc_self ht)) (norm_nonneg u)
      linarith
  have hle := hneg_mono (Set.left_mem_Icc.mpr hh) (Set.right_mem_Icc.mpr hh) hh
  have hθ0 : θ 0 = 0 := by simp [θ, h0]
  have hθ_le : θ h ≤ 0 := by linarith
  have hsq : ‖u‖ ^ 2 ≤ ‖u‖ * ((K / (n + 1 : ℝ)) * h ^ (n + 1)) := by
    have hu_sq : ⟪u, φ h⟫_ℝ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
    dsimp only [θ] at hθ_le
    rw [hu_sq] at hθ_le
    linarith
  rcases eq_or_ne ‖u‖ 0 with hu0 | hu_ne
  · rw [show ‖φ h‖ = ‖u‖ from rfl, hu0]
    exact mul_nonneg (div_nonneg hK (by positivity)) (pow_nonneg hh _)
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu_ne)
    exact le_of_mul_le_mul_left (by simpa [sq] using hsq) hu_pos

private lemma norm_sub_le_mul_of_isGradientFlow {g : E → E} {x0 : E} {x : ℝ → E}
    (hx : IsGradientFlow g x0 x) {h B s : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Set.Icc 0 h, ‖g (x r)‖ ≤ B) (hs : s ∈ Set.Icc 0 h) :
    ‖x s - x0‖ ≤ B * s := by
  let φ : ℝ → E := fun r ↦ x r - x0
  have hφ0 : φ 0 = 0 := by simp [φ, hx.initial]
  have hderiv : ∀ r ∈ Set.Icc 0 s, HasDerivAt φ (-g (x r)) r := fun r hr ↦
    (hx.hasDerivAt hr.1).sub_const x0
  have hb : ∀ r ∈ Set.Icc 0 s, ‖-g (x r)‖ ≤ B * r ^ 0 := fun r hr ↦ by
    rw [norm_neg, pow_zero, mul_one]
    exact hbound r ⟨hr.1, hr.2.trans hs.2⟩
  simpa [φ] using norm_le_mul_pow_of_deriv_bound 0 hB hs.1 hφ0 hderiv hb

/-- Vector-valued quadratic Taylor remainder bound for maps with `M`-Lipschitz Fréchet
derivative: `‖g y - g x - g' x (y - x)‖ ≤ (M / 2) * ‖y - x‖ ^ 2`. -/
theorem norm_sub_sub_fderiv_le_of_lipschitz {g : E → E} {g' : E → E →L[ℝ] E} {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ z : E, HasFDerivAt g (g' z) z)
    (hLip : ∀ u v : E, ‖g' u - g' v‖ ≤ M * ‖u - v‖) (x y : E) :
    ‖g y - g x - g' x (y - x)‖ ≤ M / 2 * ‖y - x‖ ^ 2 := by
  let φ : ℝ → E := fun t ↦ g (x + t • (y - x)) - g x - t • g' x (y - x)
  let φ' : ℝ → E := fun t ↦ (g' (x + t • (y - x)) - g' x) (y - x)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hg_comp : HasDerivAt (fun s : ℝ ↦ g (x + s • (y - x)))
        (g' (x + t • (y - x)) (y - x)) t :=
      (hg (x + t • (y - x))).comp_hasDerivAt t hline
    have hlin : HasDerivAt (fun s : ℝ ↦ s • g' x (y - x)) (g' x (y - x)) t := by
      simpa using (hasDerivAt_id t).smul_const (g' x (y - x))
    have hsub := (hg_comp.sub_const (g x)).sub hlin
    refine hsub.congr_deriv ?_
    simp [φ']
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖φ' t‖ ≤ (M * ‖y - x‖ ^ 2) * t ^ 1 := fun t ht ↦ by
    dsimp only [φ']
    calc ‖(g' (x + t • (y - x)) - g' x) (y - x)‖
        ≤ ‖g' (x + t • (y - x)) - g' x‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * ‖(x + t • (y - x)) - x‖) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (hLip _ _) (norm_nonneg _)
      _ = (M * ‖y - x‖ ^ 2) * t ^ 1 := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, pow_one]
          ring
  have hmain := norm_le_mul_pow_of_deriv_bound 1 (mul_nonneg hM (sq_nonneg _)) zero_le_one
    hφ0 hderiv hb
  have hφ1 : φ 1 = g y - g x - g' x (y - x) := by simp [φ]
  rw [hφ1] at hmain
  simpa only [Nat.cast_one, one_add_one_eq_two, pow_one, div_eq_mul_inv, mul_comm,
    mul_assoc] using by linarith

private lemma norm_sub_euler_le_of_ball_lip {g : E → E} {x0 : E} {x : ℝ → E}
    (hx : IsGradientFlow g x0 x) {L B h : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hball : ∀ s ∈ Set.Icc 0 h, ‖g (x s) - g x0‖ ≤ L * ‖x s - x0‖)
    (hbound : ∀ s ∈ Set.Icc 0 h, ‖g (x s)‖ ≤ B) :
    ‖x h - ipcStep h 0 g x0‖ ≤ (L * B / 2) * h ^ 2 := by
  have hB : 0 ≤ B := (norm_nonneg (g (x 0))).trans (hbound 0 (Set.left_mem_Icc.mpr hh))
  let φ : ℝ → E := fun s ↦ x s - ipcStep s 0 g x0
  let φ' : ℝ → E := fun s ↦ g x0 - g (x s)
  have hφ0 : φ 0 = 0 := by simp [φ, hx.initial]
  have hderiv : ∀ s ∈ Set.Icc 0 h, HasDerivAt φ (φ' s) s := fun s hs ↦ by
    have hline : HasDerivAt (fun r : ℝ ↦ x0 - r • g x0) (-g x0) s := by
      have hsm : HasDerivAt (fun r : ℝ ↦ r • g x0) (g x0) s := by
        simpa using (hasDerivAt_id s).smul_const (g x0)
      exact hsm.const_sub x0
    have hsub := (hx.hasDerivAt hs.1).sub hline
    have hφ_eq : φ = fun r ↦ x r - (x0 - r • g x0) := funext fun r ↦ by
      simp only [φ, ipcStep_zero_beta]
    rw [hφ_eq]
    refine hsub.congr_deriv ?_
    simp [φ', sub_eq_add_neg, add_comm]
  have hb : ∀ s ∈ Set.Icc 0 h, ‖φ' s‖ ≤ (L * B) * s ^ 1 := fun s hs ↦ by
    rw [pow_one]
    calc ‖g x0 - g (x s)‖ = ‖g (x s) - g x0‖ := norm_sub_rev _ _
      _ ≤ L * ‖x s - x0‖ := hball s hs
      _ ≤ L * (B * s) := mul_le_mul_of_nonneg_left
          (norm_sub_le_mul_of_isGradientFlow hx hB hbound hs) hL
      _ = (L * B) * s := by ring
  have hmain := norm_le_mul_pow_of_deriv_bound 1 (mul_nonneg hL hB) hh hφ0 hderiv hb
  norm_num at hmain
  simpa [φ] using hmain

/-- Explicit Euler (`β = 0`) has `O(h^2)` local truncation error with sharp constant
`(L * B / 2) * h ^ 2` when `g` is `L`-Lipschitz and `‖g (x s)‖ ≤ B` on `[0, h]`. -/
theorem norm_sub_ipcStep_zero_le_of_bound {g : E → E} {x0 : E} {x : ℝ → E}
    (hx : IsGradientFlow g x0 x) {L B h : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hg_lip : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hbound : ∀ s ∈ Set.Icc 0 h, ‖g (x s)‖ ≤ B) :
    ‖x h - ipcStep h 0 g x0‖ ≤ (L * B / 2) * h ^ 2 :=
  norm_sub_euler_le_of_ball_lip hx hL hh (fun s _ ↦ hg_lip (x s) x0) hbound

private lemma exists_flow_norm_bound {g : E → E} {x0 : E} {x : ℝ → E}
    (hx : IsGradientFlow g x0 x) (hg_cont : Continuous g) {h₀ : ℝ} (hh₀ : 0 ≤ h₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc 0 h₀, ‖g (x s)‖ ≤ B := by
  have hx_cont : ContinuousOn x (Set.Icc 0 h₀) := fun s hs ↦
    (hx.hasDerivAt hs.1).continuousAt.continuousWithinAt
  have hcomp_cont : ContinuousOn (fun s ↦ ‖g (x s)‖) (Set.Icc 0 h₀) :=
    (hg_cont.norm).comp_continuousOn hx_cont
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcomp_cont
  have hB0 : 0 ≤ B := (norm_nonneg (g (x 0))).trans
    (hB (Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr hh₀)))
  exact ⟨B, hB0, fun s hs ↦ hB (Set.mem_image_of_mem _ hs)⟩

/-- For any adjustment coefficient `β : ℝ`, `ipcStep h β g x0` has `O(h^2)` local truncation error
along a gradient flow whenever `g` is `L`-Lipschitz. -/
theorem norm_sub_ipcStep_le {g : E → E} {x0 : E} {x : ℝ → E}
    (hx : IsGradientFlow g x0 x) {L h₀ : ℝ} (hL : 0 ≤ L) (hh₀ : 0 ≤ h₀)
    (hg_lip : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Icc 0 h₀, ‖x h - ipcStep h β g x0‖ ≤ C * h ^ 2 := by
  have hg_cont : Continuous g := by
    have hlip : LipschitzWith (Real.toNNReal L) g :=
      LipschitzWith.of_dist_le_mul fun u v ↦ by
        simpa [dist_eq_norm, Real.coe_toNNReal L hL] using hg_lip u v
    exact hlip.continuous
  obtain ⟨B, hB, hbound⟩ := exists_flow_norm_bound hx hg_cont hh₀
  refine ⟨L * B / 2 + |β| * L * ‖g x0‖, by positivity, fun h hh ↦ ?_⟩
  have heuler := norm_sub_ipcStep_zero_le_of_bound hx hL hh.1 hg_lip
    fun s hs ↦ hbound s ⟨hs.1, hs.2.trans hh.2⟩
  have hstep : ‖ipcStep h 0 g x0 - ipcStep h β g x0‖ ≤ (|β| * L * ‖g x0‖) * h ^ 2 := by
    rw [norm_sub_rev, norm_ipcStep_sub_ipcStep_zero]
    have hglip : ‖g (x0 - h • g x0) - g x0‖ ≤ L * ‖(x0 - h • g x0) - x0‖ := hg_lip _ _
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hh.1] at hglip
    calc |h * β| * ‖g (x0 - h • g x0) - g x0‖
        ≤ (h * |β|) * (L * (h * ‖g x0‖)) := by
          rw [abs_mul, abs_of_nonneg hh.1]
          exact mul_le_mul_of_nonneg_left hglip (mul_nonneg hh.1 (abs_nonneg β))
      _ = (|β| * L * ‖g x0‖) * h ^ 2 := by ring
  have htri : ‖x h - ipcStep h β g x0‖ ≤
      ‖x h - ipcStep h 0 g x0‖ + ‖ipcStep h 0 g x0 - ipcStep h β g x0‖ := by
    simpa [sub_eq_add_neg, add_assoc] using
      norm_add_le (x h - ipcStep h 0 g x0) (ipcStep h 0 g x0 - ipcStep h β g x0)
  linarith

private lemma norm_sub_ipcStep_half_le_of_ball_lip {g : E → E} {g' : E → E →L[ℝ] E} {x0 : E}
    {x : ℝ → E} (hx : IsGradientFlow g x0 x) {L M B h : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hh : 0 ≤ h) (hball : ∀ s ∈ Set.Icc 0 h, ‖g (x s) - g x0‖ ≤ L * ‖x s - x0‖)
    (hg : ∀ y : E, HasFDerivAt g (g' y) y) (hg'_lip : ∀ u v : E, ‖g' u - g' v‖ ≤ M * ‖u - v‖)
    (hbound : ∀ s ∈ Set.Icc 0 h, ‖g (x s)‖ ≤ B) :
    ‖x h - ipcStep h (1 / 2) g x0‖ ≤
      ((‖g' x0‖ * L * B / 2 + M * B ^ 2 / 2 + 3 * M * ‖g x0‖ ^ 2 / 4) / 3) * h ^ 3 := by
  have hB : 0 ≤ B := (norm_nonneg (g (x 0))).trans (hbound 0 (Set.left_mem_Icc.mpr hh))
  set v0 : E := g x0
  let z : ℝ → E := fun s ↦ x0 - s • v0
  let ψ : ℝ → E := fun s ↦ x s - ipcStep s (1 / 2) g x0
  let ψ' : ℝ → E := fun s ↦
    -g (x s) + (1 / 2 : ℝ) • v0 + (1 / 2 : ℝ) • g (z s) - (s / 2) • g' (z s) v0
  have hψ0 : ψ 0 = 0 := by simp [ψ, hx.initial, ipcStep_def]
  have hψ_deriv : ∀ s ∈ Set.Icc 0 h, HasDerivAt ψ (ψ' s) s := fun s hs ↦ by
    have hz_deriv : HasDerivAt z (-v0) s := by
      simpa using ((hasDerivAt_id s).smul_const v0).const_sub x0
    have hgz_deriv : HasDerivAt (fun r : ℝ ↦ g (z r)) (-(g' (z s) v0)) s := by
      have hc := (hg (z s)).comp_hasDerivAt s hz_deriv
      simpa [Function.comp_def, map_neg] using hc
    have hsum_deriv : HasDerivAt (fun r : ℝ ↦ v0 + g (z r)) (-(g' (z s) v0)) s :=
      hgz_deriv.const_add v0
    have hhalf_deriv : HasDerivAt (fun r : ℝ ↦ (r / 2) • (v0 + g (z r)))
        ((1 / 2 : ℝ) • (v0 + g (z s)) + (s / 2) • (-(g' (z s) v0))) s := by
      have hr2 : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2 : ℝ) s := by
        simpa using (hasDerivAt_id s).div_const (2 : ℝ)
      convert hr2.smul hsum_deriv using 1
      abel
    have htot := (hx.hasDerivAt hs.1).sub (hhalf_deriv.const_sub x0)
    have hψ_eq : ψ = fun r : ℝ ↦ x r - (x0 - (r / 2) • (v0 + g (z r))) := funext fun r ↦ by
      simp only [ψ, ipcStep_half_beta, z, v0]
    rw [hψ_eq]
    refine htot.congr_deriv ?_
    simp only [ψ', sub_neg_eq_add, smul_add, smul_neg]
    module
  let K : ℝ := ‖g' x0‖ * L * B / 2 + M * B ^ 2 / 2 + 3 * M * ‖v0‖ ^ 2 / 4
  have hK : 0 ≤ K := by positivity
  have hψ_bound : ∀ s ∈ Set.Icc 0 h, ‖ψ' s‖ ≤ K * s ^ 2 := fun s hs ↦ by
    have hs0 : 0 ≤ s := hs.1
    have hsplit : ψ' s =
        -(g' x0 (x s - z s)) -
          (g (x s) - g x0 - g' x0 (x s - x0)) +
          (1 / 2 : ℝ) • (g (z s) - g x0 - g' x0 (z s - x0)) -
          (s / 2) • ((g' (z s) - g' x0) v0) := by
      have hzx : z s - x0 = -(s • v0) := by dsimp only [z]; abel
      have hid1 : g' x0 (x s - x0) = g' x0 (x s - z s) - s • g' x0 v0 := by
        have hsum : x s - x0 = (x s - z s) + -(s • v0) := by dsimp only [z]; abel
        rw [hsum, map_add, map_neg, map_smul]
        abel
      have hid2 : g' x0 (z s - x0) = -(s • g' x0 v0) := by rw [hzx, map_neg, map_smul]
      dsimp only [ψ']
      simp only [sub_apply, smul_sub, v0] at hid1 hid2 ⊢
      rw [hid1, hid2, smul_neg, smul_smul]
      module
    have hx_sub_z : ‖x s - z s‖ ≤ (L * B / 2) * s ^ 2 := by
      have heul := norm_sub_euler_le_of_ball_lip hx hL hs.1
        (fun r hr ↦ hball r ⟨hr.1, hr.2.trans hs.2⟩)
        (fun r hr ↦ hbound r ⟨hr.1, hr.2.trans hs.2⟩)
      simpa [z, v0, ipcStep_zero_beta] using heul
    have hx_sub_x0 : ‖x s - x0‖ ≤ B * s :=
      norm_sub_le_mul_of_isGradientFlow hx hB hbound hs
    have hz_sub_x0 : ‖z s - x0‖ = s * ‖v0‖ := by
      rw [show z s - x0 = -(s • v0) by dsimp only [z]; abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hs0]
    have ht1 : ‖-(g' x0 (x s - z s))‖ ≤ (‖g' x0‖ * L * B / 2) * s ^ 2 := by
      rw [norm_neg]
      calc ‖g' x0 (x s - z s)‖
          ≤ ‖g' x0‖ * ‖x s - z s‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖g' x0‖ * ((L * B / 2) * s ^ 2) :=
            mul_le_mul_of_nonneg_left hx_sub_z (norm_nonneg _)
        _ = (‖g' x0‖ * L * B / 2) * s ^ 2 := by ring
    have ht2 : ‖g (x s) - g x0 - g' x0 (x s - x0)‖ ≤ (M * B ^ 2 / 2) * s ^ 2 := by
      calc ‖g (x s) - g x0 - g' x0 (x s - x0)‖
          ≤ M / 2 * ‖x s - x0‖ ^ 2 := norm_sub_sub_fderiv_le_of_lipschitz hM hg hg'_lip x0 (x s)
        _ ≤ M / 2 * (B * s) ^ 2 := by gcongr
        _ = (M * B ^ 2 / 2) * s ^ 2 := by ring
    have ht3 : ‖(1 / 2 : ℝ) • (g (z s) - g x0 - g' x0 (z s - x0))‖ ≤
        (M * ‖v0‖ ^ 2 / 4) * s ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (1 / 2 : ℝ) * ‖g (z s) - g x0 - g' x0 (z s - x0)‖
          ≤ (1 / 2 : ℝ) * (M / 2 * ‖z s - x0‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (norm_sub_sub_fderiv_le_of_lipschitz hM hg hg'_lip x0 (z s))
              (by positivity)
        _ = (M * ‖v0‖ ^ 2 / 4) * s ^ 2 := by rw [hz_sub_x0]; ring
    have ht4 : ‖(s / 2) • ((g' (z s) - g' x0) v0)‖ ≤ (M * ‖v0‖ ^ 2 / 2) * s ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (s / 2) * ‖(g' (z s) - g' x0) v0‖
          ≤ (s / 2) * (‖g' (z s) - g' x0‖ * ‖v0‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
        _ ≤ (s / 2) * ((M * ‖z s - x0‖) * ‖v0‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hg'_lip _ _) (norm_nonneg _)) (by positivity)
        _ = (M * ‖v0‖ ^ 2 / 2) * s ^ 2 := by rw [hz_sub_x0]; ring
    rw [hsplit]
    have htri1 := norm_sub_le
      (-(g' x0 (x s - z s)) - (g (x s) - g x0 - g' x0 (x s - x0)) +
        (1 / 2 : ℝ) • (g (z s) - g x0 - g' x0 (z s - x0)))
      ((s / 2) • ((g' (z s) - g' x0) v0))
    have htri2 := norm_add_le
      (-(g' x0 (x s - z s)) - (g (x s) - g x0 - g' x0 (x s - x0)))
      ((1 / 2 : ℝ) • (g (z s) - g x0 - g' x0 (z s - x0)))
    have htri3 := norm_sub_le (-(g' x0 (x s - z s))) (g (x s) - g x0 - g' x0 (x s - x0))
    dsimp only [K]
    linarith
  have hmain := norm_le_mul_pow_of_deriv_bound 2 hK hh hψ0 hψ_deriv hψ_bound
  norm_num at hmain
  simpa [ψ, K, v0] using hmain

/-- Explicit `O(h^3)` local truncation error estimate for the explicit trapezoidal / `β = 1 / 2`
IPC step against an exact gradient flow. -/
theorem norm_sub_ipcStep_half_le_of_bound {g : E → E} {g' : E → E →L[ℝ] E} {x0 : E}
    {x : ℝ → E} (hx : IsGradientFlow g x0 x) {L M B h : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hh : 0 ≤ h) (hg_lip : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hg : ∀ y : E, HasFDerivAt g (g' y) y) (hg'_lip : ∀ u v : E, ‖g' u - g' v‖ ≤ M * ‖u - v‖)
    (hbound : ∀ s ∈ Set.Icc 0 h, ‖g (x s)‖ ≤ B) :
    ‖x h - ipcStep h (1 / 2) g x0‖ ≤
      ((‖g' x0‖ * L * B / 2 + M * B ^ 2 / 2 + 3 * M * ‖g x0‖ ^ 2 / 4) / 3) * h ^ 3 :=
  norm_sub_ipcStep_half_le_of_ball_lip hx hL hM hh (fun s _ ↦ hg_lip (x s) x0) hg hg'_lip hbound

private lemma norm_sub_le_on_closedBall_of_fderiv_lipschitz {g : E → E} {g' : E → E →L[ℝ] E}
    {M : ℝ} (hM : 0 ≤ M) (hg : ∀ y : E, HasFDerivAt g (g' y) y)
    (hg'_lip : ∀ u v : E, ‖g' u - g' v‖ ≤ M * ‖u - v‖) (x0 : E) {R : ℝ} :
    ∀ u ∈ Metric.closedBall x0 R, ∀ v ∈ Metric.closedBall x0 R,
      ‖g u - g v‖ ≤ (‖g' x0‖ + M * R) * ‖u - v‖ := by
  intro u hu v hv
  have hnorm_bound : ∀ y ∈ Metric.closedBall x0 R, ‖g' y‖ ≤ ‖g' x0‖ + M * R := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    calc ‖g' y‖ = ‖g' x0 + (g' y - g' x0)‖ := by simp
      _ ≤ ‖g' x0‖ + ‖g' y - g' x0‖ := norm_add_le _ _
      _ ≤ ‖g' x0‖ + M * ‖y - x0‖ := add_le_add (le_refl _) (hg'_lip y x0)
      _ ≤ ‖g' x0‖ + M * R := by gcongr
  exact (convex_closedBall x0 R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ ↦ (hg y).hasFDerivWithinAt) hnorm_bound hv hu

/-- Local truncation error of order `O(h^3)` for `ipcStep h (1 / 2) g x0` along a gradient flow
when `g` has an `M`-Lipschitz Fréchet derivative `g'`. -/
theorem norm_sub_ipcStep_half_le {g : E → E} {g' : E → E →L[ℝ] E} {x0 : E} {x : ℝ → E}
    (hx : IsGradientFlow g x0 x) {M h₀ : ℝ} (hM : 0 ≤ M) (hh₀ : 0 ≤ h₀)
    (hg : ∀ y : E, HasFDerivAt g (g' y) y)
    (hg'_lip : ∀ u v : E, ‖g' u - g' v‖ ≤ M * ‖u - v‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Icc 0 h₀, ‖x h - ipcStep h (1 / 2) g x0‖ ≤ C * h ^ 3 := by
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun y ↦ (hg y).continuousAt
  obtain ⟨B, hB, hbound⟩ := exists_flow_norm_bound hx hg_cont hh₀
  set R : ℝ := B * h₀
  have hR : 0 ≤ R := mul_nonneg hB hh₀
  set L : ℝ := ‖g' x0‖ + M * R
  have hL : 0 ≤ L := by positivity
  have hball_lip := norm_sub_le_on_closedBall_of_fderiv_lipschitz hM hg hg'_lip x0 (R := R)
  refine ⟨(‖g' x0‖ * L * B / 2 + M * B ^ 2 / 2 + 3 * M * ‖g x0‖ ^ 2 / 4) / 3,
    by positivity, fun h hh ↦ ?_⟩
  refine norm_sub_ipcStep_half_le_of_ball_lip hx hL hM hh.1 (fun s hs ↦ ?_) hg hg'_lip
    (fun s hs ↦ hbound s ⟨hs.1, hs.2.trans hh.2⟩)
  have hx_mem : x s ∈ Metric.closedBall x0 R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hs_mem : s ∈ Set.Icc 0 h₀ := ⟨hs.1, hs.2.trans hh.2⟩
    exact (norm_sub_le_mul_of_isGradientFlow hx hB hbound hs_mem).trans
      (mul_le_mul_of_nonneg_left hs_mem.2 hB)
  exact hball_lip (x s) hx_mem x0 (Metric.mem_closedBall_self hR)

/-- Second-order local truncation expansion for arbitrary adjustment parameter `β : ℝ`:
`‖x h - ipcStep h β g x0 - ((1 / 2 - β) * h ^ 2) • g' x0 (g x0)‖ ≤ C * h ^ 3`, showing that
`β = 1 / 2` uniquely cancels the quadratic `h ^ 2` error term whenever `g' x0 (g x0) ≠ 0`. -/
theorem norm_sub_ipcStep_second_order_le {g : E → E} {g' : E → E →L[ℝ] E} {x0 : E}
    {x : ℝ → E} (hx : IsGradientFlow g x0 x) {M h₀ : ℝ} (hM : 0 ≤ M) (hh₀ : 0 ≤ h₀)
    (hg : ∀ y : E, HasFDerivAt g (g' y) y)
    (hg'_lip : ∀ u v : E, ‖g' u - g' v‖ ≤ M * ‖u - v‖) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Icc 0 h₀,
      ‖x h - ipcStep h β g x0 - ((1 / 2 - β) * h ^ 2) • g' x0 (g x0)‖ ≤ C * h ^ 3 := by
  obtain ⟨C₁, hC₁, hhalf⟩ := norm_sub_ipcStep_half_le hx hM hh₀ hg hg'_lip
  refine ⟨C₁ + |1 / 2 - β| * M / 2 * ‖g x0‖ ^ 2, by positivity, fun h hh ↦ ?_⟩
  have hh0 : 0 ≤ h := hh.1
  have hid : x h - ipcStep h β g x0 - ((1 / 2 - β) * h ^ 2) • g' x0 (g x0) =
      (x h - ipcStep h (1 / 2) g x0) -
        ((1 / 2 - β) * h) • (g (x0 - h • g x0) - g x0 - g' x0 ((x0 - h • g x0) - x0)) := by
    have hz : (x0 - h • g x0) - x0 = -(h • g x0) := by abel
    rw [hz, map_neg, map_smul, ipcStep_def, ipcStep_def]
    simp only [smul_sub, smul_neg]
    module
  rw [hid]
  have htay : ‖((1 / 2 - β) * h) •
      (g (x0 - h • g x0) - g x0 - g' x0 ((x0 - h • g x0) - x0))‖ ≤
      (|1 / 2 - β| * M / 2 * ‖g x0‖ ^ 2) * h ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hh0]
    have hrem := norm_sub_sub_fderiv_le_of_lipschitz hM hg hg'_lip x0 (x0 - h • g x0)
    have hnorm : ‖(x0 - h • g x0) - x0‖ = h * ‖g x0‖ := by
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hh0]
    rw [hnorm] at hrem
    calc |1 / 2 - β| * h * ‖g (x0 - h • g x0) - g x0 - g' x0 ((x0 - h • g x0) - x0)‖
        ≤ |1 / 2 - β| * h * (M / 2 * (h * ‖g x0‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hrem (by positivity)
      _ = (|1 / 2 - β| * M / 2 * ‖g x0‖ ^ 2) * h ^ 3 := by ring
  exact (norm_sub_le _ _).trans (by linarith [hhalf h hh])

end LocalTruncationError

end GradientFlowAndSchemes

end Papers.arxiv_2512_04575
