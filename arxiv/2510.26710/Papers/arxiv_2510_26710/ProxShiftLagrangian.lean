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

public import Papers.arxiv_2510_26710.ERealMinimax
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Optimization.Minimax.DanskinEnvelope

/-!
# Proximal-Shifted Lagrangians, Maximin Decoupling, and Pseudoconvexity

This module defines the proximal-shifted Lagrangian kernels and Hilbert-space pseudoconvexity
predicate used in Nguyen Nang Thieu and Nguyen Dong Yen (`arXiv:2510.26710`):

- **Proximal-shifted Lagrangian kernels** (`proxShiftLagrangian`, `perturbedProxShiftLagrangian`):
  the quadratic-regularized translation kernel
  $\mathcal{L}(x, y) = J(x + y) - \frac{L}{2}\|y\|^2$ and its perturbed counterpart
  $f(x, y) = J(x + y) - \frac{L}{2}\|y\|^2 + \gamma(y)$, together with exact `EReal` and coerced
  real maximin decoupling identities separating $\inf_{x} J(x)$ from the $y$-variable penalty.
- **Pseudoconvexity on real Hilbert spaces** (`IsPseudoconvexOn`): first-order gradient definition
  of pseudoconvexity on a convex subset of a real Hilbert space, global optimality of stationary
  points (`IsPseudoconvexOn.isMinOn_of_gradient_eq_zero`), implication from differentiable
  convexity (`convexOn_isPseudoconvexOn`), and one-dimensional specialization via `deriv`
  (`gradient_real_eq_deriv`, `isPseudoconvexOn_real_iff`,
  `IsPseudoconvexOn.isMinOn_of_deriv_eq_zero`).

## Main declarations

- `Papers.arxiv_2510_26710.proxShiftLagrangian`,
  `Papers.arxiv_2510_26710.perturbedProxShiftLagrangian`,
  `Papers.arxiv_2510_26710.erealMaximinOn_perturbedProxShiftLagrangian_eq`,
  `Papers.arxiv_2510_26710.erealMaximinOn_perturbedProxShiftLagrangian_eq_coe`,
  `Papers.arxiv_2510_26710.erealMaximinOn_proxShiftLagrangian_eq`,
  `Papers.arxiv_2510_26710.erealMaximinOn_proxShiftLagrangian_eq_coe`: proximal-shifted
  Lagrangian kernels and maximin decoupling identities.
- `Papers.arxiv_2510_26710.IsPseudoconvexOn`,
  `Papers.arxiv_2510_26710.IsPseudoconvexOn.isMinOn_of_gradient_eq_zero`,
  `Papers.arxiv_2510_26710.convexOn_isPseudoconvexOn`,
  `Papers.arxiv_2510_26710.gradient_real_eq_deriv`,
  `Papers.arxiv_2510_26710.isPseudoconvexOn_real_iff`,
  `Papers.arxiv_2510_26710.IsPseudoconvexOn.isMinOn_of_deriv_eq_zero`: Hilbert-space and `ℝ`
  pseudoconvexity.

## Source correspondence

Anchored to `Arxiv_Catania_p2_251030a.tex`:

- `\label{L(x,y)}`: `proxShiftLagrangian`, `proxShiftLagrangian_def`,
  `proxShiftLagrangian_zero_right`, `proxShiftLagrangian_zero_param`,
  `erealMaximinOn_proxShiftLagrangian_eq`, `erealMaximinOn_proxShiftLagrangian_eq_coe`.
- `\label{f}`: `perturbedProxShiftLagrangian`, `perturbedProxShiftLagrangian_def`,
  `perturbedProxShiftLagrangian_eq_add`, `perturbedProxShiftLagrangian_zero_perturbation`,
  `erealMaximinOn_perturbedProxShiftLagrangian_eq`,
  `erealMaximinOn_perturbedProxShiftLagrangian_eq_coe`.
- `\label{Sect-3}` (pseudoconvexity discussion for the illustrative example): `IsPseudoconvexOn`,
  `IsPseudoconvexOn.isMinOn_of_gradient_eq_zero`, `convexOn_isPseudoconvexOn`,
  `gradient_real_eq_deriv`, `isPseudoconvexOn_real_iff`,
  `IsPseudoconvexOn.isMinOn_of_deriv_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_26710

open Optimization
open scoped InnerProductSpace

/-! ### Proximal-shifted Lagrangian kernels and maximin decoupling identities -/

section ProxShiftLagrangian

/-- Quadratic-regularized proximal-shifted Lagrangian kernel
$\mathcal{L}(x, y) := J(x + y) - \frac{L}{2}\|y\|^2$ associated with an objective
$J : E \to \mathbb{R}$ and regularization parameter $L \in \mathbb{R}$. -/
noncomputable def proxShiftLagrangian {E : Type*} [Add E] [Norm E]
    (J : E → ℝ) (L : ℝ) (x y : E) : ℝ :=
  J (x + y) - L / 2 * ‖y‖ ^ 2

/-- Definitional unfolding of `proxShiftLagrangian`. -/
theorem proxShiftLagrangian_def {E : Type*} [Add E] [Norm E]
    (J : E → ℝ) (L : ℝ) (x y : E) :
    proxShiftLagrangian J L x y = J (x + y) - L / 2 * ‖y‖ ^ 2 :=
  rfl

/-- Evaluating `proxShiftLagrangian` at $y = 0$ recovers $J(x)$. -/
@[simp, grind =]
theorem proxShiftLagrangian_zero_right {E : Type*} [SeminormedAddCommGroup E]
    (J : E → ℝ) (L : ℝ) (x : E) :
    proxShiftLagrangian J L x 0 = J x := by
  simp [proxShiftLagrangian_def]

/-- Evaluating `proxShiftLagrangian` at parameter $L = 0$ gives the translated objective
$J(x + y)$. -/
@[simp, grind =]
theorem proxShiftLagrangian_zero_param {E : Type*} [Add E] [Norm E]
    (J : E → ℝ) (x y : E) :
    proxShiftLagrangian J 0 x y = J (x + y) := by
  simp [proxShiftLagrangian_def]

/-- Perturbed proximal-shifted Lagrangian kernel
$f(x, y) := J(x + y) - \frac{L}{2}\|y\|^2 + \gamma(y)$ associated with
$J, \gamma : E \to \mathbb{R}$ and regularization parameter $L \in \mathbb{R}$. -/
noncomputable def perturbedProxShiftLagrangian {E : Type*} [Add E] [Norm E]
    (J γ : E → ℝ) (L : ℝ) (x y : E) : ℝ :=
  J (x + y) - L / 2 * ‖y‖ ^ 2 + γ y

/-- Definitional unfolding of `perturbedProxShiftLagrangian`. -/
theorem perturbedProxShiftLagrangian_def {E : Type*} [Add E] [Norm E]
    (J γ : E → ℝ) (L : ℝ) (x y : E) :
    perturbedProxShiftLagrangian J γ L x y = J (x + y) - L / 2 * ‖y‖ ^ 2 + γ y :=
  rfl

/-- Decomposition of `perturbedProxShiftLagrangian` as `proxShiftLagrangian` plus $\gamma(y)$. -/
theorem perturbedProxShiftLagrangian_eq_add {E : Type*} [Add E] [Norm E]
    (J γ : E → ℝ) (L : ℝ) (x y : E) :
    perturbedProxShiftLagrangian J γ L x y = proxShiftLagrangian J L x y + γ y :=
  rfl

/-- With identically zero perturbation `fun _ ↦ 0`, `perturbedProxShiftLagrangian` reduces to
`proxShiftLagrangian`. -/
@[simp, grind =]
theorem perturbedProxShiftLagrangian_zero_perturbation {E : Type*} [Add E] [Norm E]
    (J : E → ℝ) (L : ℝ) (x y : E) :
    perturbedProxShiftLagrangian J (fun _ ↦ 0) L x y = proxShiftLagrangian J L x y := by
  simp [perturbedProxShiftLagrangian_eq_add]

/-- Evaluating `perturbedProxShiftLagrangian` at $y = 0$ gives $J(x) + \gamma(0)$. -/
theorem perturbedProxShiftLagrangian_zero_right {E : Type*} [SeminormedAddCommGroup E]
    (J γ : E → ℝ) (L : ℝ) (x : E) :
    perturbedProxShiftLagrangian J γ L x 0 = J x + γ 0 := by
  simp [perturbedProxShiftLagrangian_eq_add]

/-- **Maximin decoupling for `perturbedProxShiftLagrangian`**: when $Y \subseteq E$ is nonempty and
$J : E \to \mathbb{R}$ is bounded below on $E$,
$\sup_{y \in Y} \inf_{x \in E} (J(x + y) - \frac{L}{2}\|y\|^2 + \gamma(y)) =
\inf_{x \in E} J(x) + \sup_{y \in Y} (-\frac{L}{2}\|y\|^2 + \gamma(y))$ in `EReal`. -/
theorem erealMaximinOn_perturbedProxShiftLagrangian_eq
    {E : Type*} [SeminormedAddCommGroup E] {Y : Set E} (hY : Y.Nonempty)
    {J γ : E → ℝ} (hJ_bdd : BddBelow (Set.range J)) (L : ℝ) :
    erealMaximinOn Set.univ Y (perturbedProxShiftLagrangian J γ L) =
      erealInfOn Set.univ J + erealSupOn Y (fun y ↦ -(L / 2) * ‖y‖ ^ 2 + γ y) := by
  have hJ_coe : erealInfOn Set.univ J = ((sInf (Set.range J) : ℝ) : EReal) :=
    erealInfOn_univ_eq_coe_sInf_range hJ_bdd
  have hinner : ∀ y : E, erealInfOn Set.univ (fun x ↦ perturbedProxShiftLagrangian J γ L x y) =
      ((sInf (Set.range J) + (-(L / 2) * ‖y‖ ^ 2 + γ y) : ℝ) : EReal) := by
    intro y
    have hcongr : erealInfOn Set.univ (fun x ↦ perturbedProxShiftLagrangian J γ L x y) =
        erealInfOn Set.univ (fun x ↦ J (x + y) + (-(L / 2) * ‖y‖ ^ 2 + γ y)) :=
      erealInfOn_congr fun x _ ↦ by
        rw [perturbedProxShiftLagrangian_def]
        ring
    rw [hcongr,
      erealInfOn_add_const Set.univ_nonempty (fun x ↦ J (x + y)) (-(L / 2) * ‖y‖ ^ 2 + γ y),
      erealInfOn_univ_add_right, hJ_coe, ← EReal.coe_add]
  have himg :
      (fun y ↦ erealInfOn Set.univ (fun x ↦ perturbedProxShiftLagrangian J γ L x y)) '' Y =
        (fun y ↦ ((sInf (Set.range J) + (-(L / 2) * ‖y‖ ^ 2 + γ y) : ℝ) : EReal)) '' Y :=
    Set.image_congr fun y _ ↦ hinner y
  rw [erealMaximinOn_def, himg, ← erealSupOn_def,
    erealSupOn_const_add hY (sInf (Set.range J)) (fun y ↦ -(L / 2) * ‖y‖ ^ 2 + γ y), ← hJ_coe]

/-- Coerced real-value form of `erealMaximinOn_perturbedProxShiftLagrangian_eq` when
$y \mapsto -\frac{L}{2}\|y\|^2 + \gamma(y)$ is also bounded above on $Y$. -/
theorem erealMaximinOn_perturbedProxShiftLagrangian_eq_coe
    {E : Type*} [SeminormedAddCommGroup E] {Y : Set E} (hY : Y.Nonempty)
    {J γ : E → ℝ} {L : ℝ} (hJ_bdd : BddBelow (Set.range J))
    (hγ_bdd : BddAbove ((fun y ↦ -(L / 2) * ‖y‖ ^ 2 + γ y) '' Y)) :
    erealMaximinOn Set.univ Y (perturbedProxShiftLagrangian J γ L) =
      ((sInf (Set.range J) + sSup ((fun y ↦ -(L / 2) * ‖y‖ ^ 2 + γ y) '' Y) : ℝ) : EReal) := by
  rw [erealMaximinOn_perturbedProxShiftLagrangian_eq hY hJ_bdd L,
    erealInfOn_univ_eq_coe_sInf_range hJ_bdd, erealSupOn_eq_coe_sSup hY hγ_bdd, ← EReal.coe_add]

/-- **Maximin decoupling for `proxShiftLagrangian`**: when $Y \subseteq E$ is nonempty,
$J : E \to \mathbb{R}$ is bounded below on $E$, and $0 \le L$,
$\sup_{y \in Y} \inf_{x \in E} \mathcal{L}(x, y) =
\inf_{x \in E} J(x) - \frac{L}{2} \inf_{y \in Y} \|y\|^2$ in `EReal`. -/
theorem erealMaximinOn_proxShiftLagrangian_eq
    {E : Type*} [SeminormedAddCommGroup E] {Y : Set E} (hY : Y.Nonempty)
    {J : E → ℝ} (hJ_bdd : BddBelow (Set.range J)) {L : ℝ} (hL : 0 ≤ L) :
    erealMaximinOn Set.univ Y (proxShiftLagrangian J L) =
      erealInfOn Set.univ J - ((L / 2 : ℝ) : EReal) * erealInfOn Y (fun y ↦ ‖y‖ ^ 2) := by
  have heq : proxShiftLagrangian J L = perturbedProxShiftLagrangian J (fun _ ↦ 0) L := by
    funext x y
    simp
  have hcongr : erealSupOn Y (fun y ↦ -(L / 2) * ‖y‖ ^ 2 + 0) =
      erealSupOn Y (fun y ↦ -(L / 2 * ‖y‖ ^ 2)) :=
    erealSupOn_congr fun y _ ↦ by ring
  rw [heq, erealMaximinOn_perturbedProxShiftLagrangian_eq hY hJ_bdd L, hcongr,
    erealSupOn_neg_mul hY (div_nonneg hL zero_le_two) (fun y ↦ ‖y‖ ^ 2),
    EReal.neg_mul, sub_eq_add_neg]

/-- Coerced real-value form of `erealMaximinOn_proxShiftLagrangian_eq` for nonempty $Y \subseteq E$,
$J : E \to \mathbb{R}$ bounded below, and $0 \le L$. -/
theorem erealMaximinOn_proxShiftLagrangian_eq_coe
    {E : Type*} [SeminormedAddCommGroup E] {Y : Set E} (hY : Y.Nonempty)
    {J : E → ℝ} (hJ_bdd : BddBelow (Set.range J)) {L : ℝ} (hL : 0 ≤ L) :
    erealMaximinOn Set.univ Y (proxShiftLagrangian J L) =
      ((sInf (Set.range J) - L / 2 * sInf ((fun y ↦ ‖y‖ ^ 2) '' Y) : ℝ) : EReal) := by
  have hbdd_norm : BddBelow ((fun y : E ↦ ‖y‖ ^ 2) '' Y) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    positivity
  rw [erealMaximinOn_proxShiftLagrangian_eq hY hJ_bdd hL,
    erealInfOn_univ_eq_coe_sInf_range hJ_bdd, erealInfOn_eq_coe_sInf hY hbdd_norm,
    ← EReal.coe_mul, ← EReal.coe_sub]

end ProxShiftLagrangian

/-! ### Pseudoconvexity on real Hilbert spaces and `ℝ` specialization -/

section Pseudoconvex

/-- First-order pseudoconvexity of $J : E \to \mathbb{R}$ on a subset $C$ of a complete real inner
product space: $C$ is convex, and for every $x, y \in C$,
$0 \le \langle \nabla J(x), y - x \rangle_{\mathbb{R}}$ implies $J(x) \le J(y)$. -/
def IsPseudoconvexOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (C : Set E) (J : E → ℝ) : Prop :=
  Convex ℝ C ∧ ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪gradient J x, y - x⟫_ℝ → J x ≤ J y

/-- Definitional unfolding of `IsPseudoconvexOn`. -/
theorem isPseudoconvexOn_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (C : Set E) (J : E → ℝ) :
    IsPseudoconvexOn C J =
      (Convex ℝ C ∧ ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪gradient J x, y - x⟫_ℝ → J x ≤ J y) :=
  rfl

/-- Logical characterization of `IsPseudoconvexOn`. -/
@[simp, grind =]
theorem isPseudoconvexOn_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {C : Set E} {J : E → ℝ} :
    IsPseudoconvexOn C J ↔
      Convex ℝ C ∧ ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪gradient J x, y - x⟫_ℝ → J x ≤ J y :=
  Iff.rfl

/-- The domain $C$ of a pseudoconvex function `IsPseudoconvexOn C J` is convex. -/
theorem IsPseudoconvexOn.convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {C : Set E} {J : E → ℝ} (h : IsPseudoconvexOn C J) :
    Convex ℝ C :=
  h.1

/-- Restriction of `IsPseudoconvexOn` to a convex subset $C' \subseteq C$. -/
theorem IsPseudoconvexOn.subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {C' C : Set E} {J : E → ℝ}
    (h : IsPseudoconvexOn C J) (hsub : C' ⊆ C) (hC' : Convex ℝ C') :
    IsPseudoconvexOn C' J :=
  ⟨hC', fun x hx y hy hinner ↦ h.2 x (hsub hx) y (hsub hy) hinner⟩

/-- Every stationary point $x \in C$ (`gradient J x = 0`) of a pseudoconvex function on $C$ is a
global minimizer of $J$ over $C$. -/
theorem IsPseudoconvexOn.isMinOn_of_gradient_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Set E} {J : E → ℝ} (h : IsPseudoconvexOn C J) {x : E} (hx : x ∈ C)
    (hgrad : gradient J x = 0) :
    IsMinOn J C x :=
  fun y hy ↦ h.2 x hx y hy (by simp [hgrad])

/-- Every convex function $J : E \to \mathbb{R}$ on a subset $C$ of a real Hilbert space that is
Fréchet differentiable at every point of $C$ satisfies `IsPseudoconvexOn C J`. -/
theorem convexOn_isPseudoconvexOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Set E} {J : E → ℝ} (hconv : ConvexOn ℝ C J)
    (hdiff : ∀ x ∈ C, DifferentiableAt ℝ J x) :
    IsPseudoconvexOn C J := by
  refine ⟨hconv.1, fun x hx y hy hinner ↦ ?_⟩
  have hsc : StrongConcaveOn C 0 (-J) := strongConcaveOn_zero.2 hconv.neg
  have hd : HasFDerivAt (-J) (innerSL ℝ (-gradient J x)) x := by
    have hdJ := hasGradientAt_iff_hasFDerivAt_innerSL.1 (hdiff x hx).hasGradientAt
    simpa only [map_neg] using hdJ.neg
  have hle := le_add_inner_sub_half_of_strongConcaveOn hsc hx hy hd
  simp only [Pi.neg_apply, inner_neg_left, zero_div, zero_mul, sub_zero] at hle
  linarith

/-- On $\mathbb{R}$, the Hilbert-space `gradient` of $J : \mathbb{R} \to \mathbb{R}$ coincides with
its scalar derivative `deriv J`. -/
theorem gradient_real_eq_deriv (J : ℝ → ℝ) (x : ℝ) :
    gradient J x = deriv J x :=
  gradient_eq_deriv'

/-- One-dimensional specialization of `IsPseudoconvexOn` in terms of `deriv`:
$J : \mathbb{R} \to \mathbb{R}$ is pseudoconvex on $C \subseteq \mathbb{R}$ if and only if $C$ is
convex and $0 \le J'(x)(y - x)$ implies $J(x) \le J(y)$ for all $x, y \in C$. -/
theorem isPseudoconvexOn_real_iff {C : Set ℝ} {J : ℝ → ℝ} :
    IsPseudoconvexOn C J ↔
      Convex ℝ C ∧ ∀ x ∈ C, ∀ y ∈ C, 0 ≤ deriv J x * (y - x) → J x ≤ J y := by
  rw [isPseudoconvexOn_iff]
  refine and_congr_right' (forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_)
  rw [gradient_real_eq_deriv, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
    RCLike.re_to_real, mul_comm]

/-- For a pseudoconvex function $J : \mathbb{R} \to \mathbb{R}$ on $C \subseteq \mathbb{R}$, any
point $x \in C$ with `deriv J x = 0` is a global minimizer of $J$ on $C$. -/
theorem IsPseudoconvexOn.isMinOn_of_deriv_eq_zero {C : Set ℝ} {J : ℝ → ℝ}
    (h : IsPseudoconvexOn C J) {x : ℝ} (hx : x ∈ C) (hderiv : deriv J x = 0) :
    IsMinOn J C x :=
  h.isMinOn_of_gradient_eq_zero hx ((gradient_real_eq_deriv J x).trans hderiv)

end Pseudoconvex

end Papers.arxiv_2510_26710
