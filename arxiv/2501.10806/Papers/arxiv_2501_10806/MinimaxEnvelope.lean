module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, "Nonexpansive Mappings
   in Two-Time-Scale Stochastic Approximation: Finite-Time Analysis", arXiv:2501.10806,
   https://arxiv.org/abs/2501.10806, DOI: https://doi.org/10.1137/25m1725000. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.GameTheory.VariationalInequality

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.NonlinearProgramming.LagrangeNewton.KKTEnvelope
import PaperLib.Optimization.Minimax.DanskinEnvelope

/-!
# Strongly Concave–Convex Minimax Envelopes, Danskin, and Baillon–Haddad

Unique constrained maximizer selection, projected-ascent fixed-point equivalence, `(L / ρ)`
Lipschitz stability, Danskin Fréchet differentiability of the constrained supremum envelope
`Φ_X(y) = sSup ((fun x ↦ H x y) '' X)`, `L * (L / ρ + 1)`-smoothness, Baillon–Haddad
cocoercivity, and saddle-point optimality at stationary points.

## Main declarations

* `Papers.arxiv_2501_10806.existsUnique_minimaxMaximizer`,
  `Papers.arxiv_2501_10806.minimaxMaximizer`, `Papers.arxiv_2501_10806.minimaxMaximizer_def`,
  `Papers.arxiv_2501_10806.minimaxMaximizer_mem`,
  `Papers.arxiv_2501_10806.isMaxOn_minimaxMaximizer`,
  `Papers.arxiv_2501_10806.minimaxMaximizer_eq_of_isMaxOn`,
  `Papers.arxiv_2501_10806.inner_grad_sub_minimaxMaximizer_nonpos`,
  `Papers.arxiv_2501_10806.eq_minimaxMaximizer_iff_hilbertProjection_eq`
* `Papers.arxiv_2501_10806.minimaxEnvelope`, `Papers.arxiv_2501_10806.minimaxEnvelope_def`,
  `Papers.arxiv_2501_10806.minimaxEnvelope_eq`,
  `Papers.arxiv_2501_10806.norm_minimaxMaximizer_sub_le`,
  `Papers.arxiv_2501_10806.continuous_minimaxMaximizer`,
  `Papers.arxiv_2501_10806.convexOn_minimaxEnvelope`,
  `Papers.arxiv_2501_10806.hasFDerivAt_minimaxEnvelope`,
  `Papers.arxiv_2501_10806.hasLipschitzGrad_minimaxEnvelope`,
  `Papers.arxiv_2501_10806.isCocoercive_minimaxEnvelopeGrad`,
  `Papers.arxiv_2501_10806.isSaddlePoint_of_minimaxEnvelopeGrad_eq_zero`

## Source correspondence

* `\label{coro:minimax}` in `article_arXiv.tex`, Section
  `\label{sec:applications}` and Appendix `\label{app:applications-proof}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_10806

/-! ### 2. Strongly Concave–Convex Minimax Envelope, Danskin, and Baillon–Haddad -/

section MinimaxMaximizer

variable {E₁ E₂ : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]

/-- Every `ρ`-strongly concave (`0 < ρ`) Fréchet differentiable slice `x ↦ H x y` over a nonempty
closed convex set `X` admits a unique maximizer in `X`. -/
theorem existsUnique_minimaxMaximizer {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {ρ : ℝ} (hρ : 0 < ρ)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hconc : ∀ y, StrongConcaveOn X ρ (fun x ↦ H x y)) (y : E₂) :
    ∃! xHat : E₁, xHat ∈ X ∧ IsMaxOn (fun x ↦ H x y) X xHat := by
  have hcont : ContinuousOn (fun x ↦ H x y) X :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hdx x y).continuousAt).continuousOn
  exact Optimization.existsUnique_isMaxOn_of_strongConcaveOn hX_ne hX_closed hcont (hconc y) hρ

/-- Unique maximizer `xHat(y) ∈ X` of `x ↦ H x y` for a strongly concave family on a nonempty
closed convex set `X`. -/
@[expose] def minimaxMaximizer {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {ρ : ℝ} (hρ : 0 < ρ)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hconc : ∀ y, StrongConcaveOn X ρ (fun x ↦ H x y)) (y : E₂) : E₁ :=
  (existsUnique_minimaxMaximizer hX_ne hX_closed hρ hdx hconc y).exists.choose

/-- Definitional formula for `Papers.arxiv_2501_10806.minimaxMaximizer`. -/
theorem minimaxMaximizer_def {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {ρ : ℝ} (hρ : 0 < ρ)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hconc : ∀ y, StrongConcaveOn X ρ (fun x ↦ H x y)) (y : E₂) :
    minimaxMaximizer hX_ne hX_closed hρ hdx hconc y =
      (existsUnique_minimaxMaximizer hX_ne hX_closed hρ hdx hconc y).exists.choose :=
  rfl

/-- `minimaxMaximizer` lies in the feasible set `X`. -/
theorem minimaxMaximizer_mem {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {ρ : ℝ} (hρ : 0 < ρ)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hconc : ∀ y, StrongConcaveOn X ρ (fun x ↦ H x y)) (y : E₂) :
    minimaxMaximizer hX_ne hX_closed hρ hdx hconc y ∈ X :=
  (existsUnique_minimaxMaximizer hX_ne hX_closed hρ hdx hconc y).exists.choose_spec.1

/-- `minimaxMaximizer` attains the maximum of `x ↦ H x y` over `X`. -/
theorem isMaxOn_minimaxMaximizer {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {ρ : ℝ} (hρ : 0 < ρ)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hconc : ∀ y, StrongConcaveOn X ρ (fun x ↦ H x y)) (y : E₂) :
    IsMaxOn (fun x ↦ H x y) X (minimaxMaximizer hX_ne hX_closed hρ hdx hconc y) :=
  (existsUnique_minimaxMaximizer hX_ne hX_closed hρ hdx hconc y).exists.choose_spec.2

/-- Uniqueness of `minimaxMaximizer`: any maximizer `u ∈ X` of `x ↦ H x y` equals
`minimaxMaximizer ... y`. -/
theorem minimaxMaximizer_eq_of_isMaxOn {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {ρ : ℝ} (hρ : 0 < ρ)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hconc : ∀ y, StrongConcaveOn X ρ (fun x ↦ H x y)) {y : E₂} {u : E₁}
    (hu : u ∈ X) (hmax : IsMaxOn (fun x ↦ H x y) X u) :
    u = minimaxMaximizer hX_ne hX_closed hρ hdx hconc y := by
  have huniq := existsUnique_minimaxMaximizer hX_ne hX_closed hρ hdx hconc y
  exact huniq.unique ⟨hu, hmax⟩
    ⟨minimaxMaximizer_mem hX_ne hX_closed hρ hdx hconc y,
     isMaxOn_minimaxMaximizer hX_ne hX_closed hρ hdx hconc y⟩

/-- First-order variational inequality for `minimaxMaximizer`:
`⟪gx (xHat y) y, x - xHat y⟫_ℝ ≤ 0` for all `x ∈ X`. -/
theorem inner_grad_sub_minimaxMaximizer_nonpos {X : Set E₁} (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {ρ : ℝ} (hρ : 0 < ρ)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hconc : ∀ y, StrongConcaveOn X ρ (fun x ↦ H x y)) (y : E₂) :
    ∀ x ∈ X,
      ⟪gx (minimaxMaximizer hX_ne hX_closed hρ hdx hconc y) y,
        x - minimaxMaximizer hX_ne hX_closed hρ hdx hconc y⟫_ℝ ≤ 0 :=
  Optimization.inner_sub_nonpos_of_isMaxOn (hconc y).1
    (isMaxOn_minimaxMaximizer hX_ne hX_closed hρ hdx hconc y)
    (minimaxMaximizer_mem hX_ne hX_closed hρ hdx hconc y)
    (hdx _ y)

/-- Projected gradient-ascent fixed-point characterization of `minimaxMaximizer`: for any step
size `c > 0`, a point `x : E₁` equals `minimaxMaximizer ... y` if and only if
`P_X (x + c • gx x y) = x`. -/
theorem eq_minimaxMaximizer_iff_hilbertProjection_eq {X : Set E₁} (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hconc : ∀ y, StrongConcaveOn X ρ (fun x ↦ H x y)) (y : E₂) (x : E₁) :
    x = minimaxMaximizer hX_ne hX_closed hρ hdx hconc y ↔
      GameTheory.hilbertProjection X hX_ne hX_closed.isComplete hX_conv (x + c • gx x y) = x := by
  have hvi_iff :
      GameTheory.IsVariationalInequalitySol X (fun z ↦ -gx z y) x ↔
        GameTheory.hilbertProjection X hX_ne hX_closed.isComplete hX_conv (x + c • gx x y) = x := by
    have hproj := GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
      hX_ne hX_closed.isComplete hX_conv (G := fun z ↦ -gx z y) hc (x := x)
    simpa only [smul_neg, sub_neg_eq_add] using hproj
  rw [← hvi_iff, GameTheory.isVariationalInequalitySol_iff]
  have hconcave : ConcaveOn ℝ X (fun z ↦ H z y) :=
    strongConcaveOn_zero.mp ((hconc y).mono hρ.le)
  constructor
  · rintro rfl
    refine ⟨minimaxMaximizer_mem hX_ne hX_closed hρ hdx hconc y, fun z hz ↦ ?_⟩
    rw [inner_neg_left, neg_nonneg]
    exact inner_grad_sub_minimaxMaximizer_nonpos hX_ne hX_closed hρ hdx hconc y z hz
  · rintro ⟨hxX, hvi⟩
    have hmax : IsMaxOn (fun z ↦ H z y) X x := by
      rw [Optimization.isMaxOn_iff_variational_of_concaveOn hconcave hxX (hdx x y)]
      intro z hz
      have h := hvi z hz
      rw [inner_neg_left, neg_nonneg] at h
      exact h
    exact minimaxMaximizer_eq_of_isMaxOn hX_ne hX_closed hρ hdx hconc hxX hmax

end MinimaxMaximizer

section MinimaxEnvelopeDef

variable {E₁ E₂ : Type*}

/-- Supremum minimax envelope `Φ(y) = sSup ((fun x ↦ H x y) '' X)`. -/
@[expose] def minimaxEnvelope (X : Set E₁) (H : E₁ → E₂ → ℝ) (y : E₂) : ℝ :=
  sSup ((fun x ↦ H x y) '' X)

/-- Definitional formula for `Papers.arxiv_2501_10806.minimaxEnvelope`. -/
theorem minimaxEnvelope_def (X : Set E₁) (H : E₁ → E₂ → ℝ) (y : E₂) :
    minimaxEnvelope X H y = sSup ((fun x ↦ H x y) '' X) :=
  rfl

end MinimaxEnvelopeDef

section MinimaxEnvelope

variable {E₁ E₂ : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]

/-- Evaluation identity `minimaxEnvelope X H y = H (minimaxMaximizer ... y) y`. -/
theorem minimaxEnvelope_eq {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {ρ : ℝ} (hρ : 0 < ρ)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hconc : ∀ y, StrongConcaveOn X ρ (fun x ↦ H x y)) (y : E₂) :
    minimaxEnvelope X H y = H (minimaxMaximizer hX_ne hX_closed hρ hdx hconc y) y :=
  Optimization.sSup_image_eq_of_isMaxOn
    (minimaxMaximizer_mem hX_ne hX_closed hρ hdx hconc y)
    (isMaxOn_minimaxMaximizer hX_ne hX_closed hρ hdx hconc y)

variable [NormedAddCommGroup E₂]

/-- `(L / ρ)`-Lipschitz stability of `minimaxMaximizer`: if `gx` is jointly `L`-Lipschitz in
`(x, y)`, then `‖xHat y₁ - xHat y₂‖ ≤ (L / ρ) * ‖y₁ - y₂‖`. -/
theorem norm_minimaxMaximizer_sub_le {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {ρ L : ℝ} (hρ : 0 < ρ)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hlip_x : ∀ x₁ x₂ y₁ y₂, ‖gx x₁ y₁ - gx x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hconc : ∀ y, StrongConcaveOn X ρ (fun x ↦ H x y)) (y₁ y₂ : E₂) :
    ‖minimaxMaximizer hX_ne hX_closed hρ hdx hconc y₁ -
        minimaxMaximizer hX_ne hX_closed hρ hdx hconc y₂‖ ≤
      (L / ρ) * ‖y₁ - y₂‖ := by
  let xHat := minimaxMaximizer hX_ne hX_closed hρ hdx hconc
  have hstab := Optimization.norm_sub_le_of_isMaxOn_strongConcaveOn hρ (hconc y₁)
    (minimaxMaximizer_mem hX_ne hX_closed hρ hdx hconc y₁)
    (minimaxMaximizer_mem hX_ne hX_closed hρ hdx hconc y₂)
    (isMaxOn_minimaxMaximizer hX_ne hX_closed hρ hdx hconc y₁)
    (isMaxOn_minimaxMaximizer hX_ne hX_closed hρ hdx hconc y₂)
    (hdx (xHat y₁) y₁) (hdx (xHat y₂) y₁) (hdx (xHat y₂) y₂)
  have hgx : ‖gx (xHat y₂) y₁ - gx (xHat y₂) y₂‖ ≤ L * ‖y₁ - y₂‖ := by
    simpa only [sub_self, norm_zero, zero_add] using hlip_x (xHat y₂) (xHat y₂) y₁ y₂
  calc ‖xHat y₁ - xHat y₂‖
      ≤ ‖gx (xHat y₂) y₁ - gx (xHat y₂) y₂‖ / ρ := hstab
    _ ≤ (L * ‖y₁ - y₂‖) / ρ := div_le_div_of_nonneg_right hgx hρ.le
    _ = (L / ρ) * ‖y₁ - y₂‖ := by ring

/-- Continuity of the maximizer selection `y ↦ minimaxMaximizer ... y`. -/
theorem continuous_minimaxMaximizer {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hlip_x : ∀ x₁ x₂ y₁ y₂, ‖gx x₁ y₁ - gx x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hconc : ∀ y, StrongConcaveOn X ρ (fun x ↦ H x y)) :
    Continuous (minimaxMaximizer hX_ne hX_closed hρ hdx hconc) := by
  have hlip : LipschitzWith (Real.toNNReal (L / ρ))
      (minimaxMaximizer hX_ne hX_closed hρ hdx hconc) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (div_nonneg hL hρ.le)]
    exact norm_minimaxMaximizer_sub_le hX_ne hX_closed hρ hdx hlip_x hconc y₁ y₂
  exact hlip.continuous

variable [InnerProductSpace ℝ E₂]

/-- Pointwise supremum of convex functions: if `y ↦ H x y` is convex on `Set.univ` for every
`x ∈ X` and each `x ↦ H x y` attains its maximum on `X`, then `minimaxEnvelope X H` is convex
on `Set.univ`. -/
theorem convexOn_minimaxEnvelope {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {ρ : ℝ} (hρ : 0 < ρ)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hconc : ∀ y, StrongConcaveOn X ρ (fun x ↦ H x y))
    (hconv_y : ∀ x ∈ X, ConvexOn ℝ univ (fun y ↦ H x y)) :
    ConvexOn ℝ univ (minimaxEnvelope X H) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  let xHat := minimaxMaximizer hX_ne hX_closed hρ hdx hconc
  let z := a • y₁ + b • y₂
  have hz_mem : xHat z ∈ X := minimaxMaximizer_mem hX_ne hX_closed hρ hdx hconc z
  rw [minimaxEnvelope_eq hX_ne hX_closed hρ hdx hconc z,
    minimaxEnvelope_eq hX_ne hX_closed hρ hdx hconc y₁,
    minimaxEnvelope_eq hX_ne hX_closed hρ hdx hconc y₂]
  have h1 : H (xHat z) z ≤ a * H (xHat z) y₁ + b * H (xHat z) y₂ := by
    simpa only [smul_eq_mul] using (hconv_y (xHat z) hz_mem).2 (mem_univ y₁) (mem_univ y₂) ha hb hab
  have h2 : H (xHat z) y₁ ≤ H (xHat y₁) y₁ :=
    isMaxOn_minimaxMaximizer hX_ne hX_closed hρ hdx hconc y₁ hz_mem
  have h3 : H (xHat z) y₂ ≤ H (xHat y₂) y₂ :=
    isMaxOn_minimaxMaximizer hX_ne hX_closed hρ hdx hconc y₂ hz_mem
  have hmul : a * H (xHat z) y₁ + b * H (xHat z) y₂ ≤
      a * H (xHat y₁) y₁ + b * H (xHat y₂) y₂ :=
    add_le_add (mul_le_mul_of_nonneg_left h2 ha) (mul_le_mul_of_nonneg_left h3 hb)
  simpa only [smul_eq_mul] using h1.trans hmul

/-- **Danskin envelope differentiability** for `minimaxEnvelope X H`: for every `y : E₂`,
`HasFDerivAt (minimaxEnvelope X H) (innerSL ℝ (gy (xHat y) y)) y`. -/
theorem hasFDerivAt_minimaxEnvelope {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {ρ L : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ H x y') (innerSL ℝ (gy x y)) y)
    (hlip_x : ∀ x₁ x₂ y₁ y₂, ‖gx x₁ y₁ - gx x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hlip_y : ∀ x₁ x₂ y₁ y₂, ‖gy x₁ y₁ - gy x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hconc : ∀ y, StrongConcaveOn X ρ (fun x ↦ H x y)) (y : E₂) :
    HasFDerivAt (minimaxEnvelope X H)
      (innerSL ℝ (gy (minimaxMaximizer hX_ne hX_closed hρ hdx hconc y) y)) y := by
  let xHat := minimaxMaximizer hX_ne hX_closed hρ hdx hconc
  have hxHat_cont : ContinuousAt xHat y :=
    (continuous_minimaxMaximizer hX_ne hX_closed hρ hL hdx hlip_x hconc).continuousAt
  have hgy_cont : Continuous (fun p : E₂ × E₁ ↦ gy p.2 p.1) := by
    refine Metric.continuous_iff.mpr fun p ε hε ↦ ?_
    refine ⟨ε / (2 * (L + 1)), by positivity, fun q hq ↦ ?_⟩
    rw [dist_eq_norm]
    have hq_fst : ‖q.1 - p.1‖ < ε / (2 * (L + 1)) := by
      simpa only [dist_eq_norm] using (le_max_left (dist q.1 p.1) (dist q.2 p.2)).trans_lt hq
    have hq_snd : ‖q.2 - p.2‖ < ε / (2 * (L + 1)) := by
      simpa only [dist_eq_norm] using (le_max_right (dist q.1 p.1) (dist q.2 p.2)).trans_lt hq
    calc ‖gy q.2 q.1 - gy p.2 p.1‖
        ≤ L * (‖q.2 - p.2‖ + ‖q.1 - p.1‖) := hlip_y q.2 p.2 q.1 p.1
      _ ≤ (L + 1) * (‖q.2 - p.2‖ + ‖q.1 - p.1‖) := by
          gcongr
          linarith
      _ < (L + 1) * (ε / (2 * (L + 1)) + ε / (2 * (L + 1))) := by
          exact mul_lt_mul_of_pos_left (add_lt_add hq_snd hq_fst) (by positivity)
      _ = ε := by
          have hL1 : L + 1 ≠ 0 := by positivity
          field_simp
          ring
  exact Optimization.hasFDerivAt_sSup_innerSL_of_isMaxOn
    (φ := fun y' x' ↦ H x' y') (gx := fun y' x' ↦ gy x' y') (u := xHat)
    (Eventually.of_forall fun y' ↦
      ⟨minimaxMaximizer_mem hX_ne hX_closed hρ hdx hconc y',
       isMaxOn_minimaxMaximizer hX_ne hX_closed hρ hdx hconc y'⟩)
    hxHat_cont
    (Eventually.of_forall fun p ↦ hdy p.2 p.1)
    hgy_cont.continuousAt

/-- **`L * (L / ρ + 1)`-smoothness of the minimax envelope**: `minimaxEnvelope X H` has
`L * (L / ρ + 1)`-Lipschitz gradient `y ↦ gy (xHat y) y`. -/
theorem hasLipschitzGrad_minimaxEnvelope {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {ρ L : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ H x y') (innerSL ℝ (gy x y)) y)
    (hlip_x : ∀ x₁ x₂ y₁ y₂, ‖gx x₁ y₁ - gx x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hlip_y : ∀ x₁ x₂ y₁ y₂, ‖gy x₁ y₁ - gy x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hconc : ∀ y, StrongConcaveOn X ρ (fun x ↦ H x y)) :
    TauCeti.HasLipschitzGrad (L * (L / ρ + 1)) (minimaxEnvelope X H)
      (fun y ↦ gy (minimaxMaximizer hX_ne hX_closed hρ hdx hconc y) y) := by
  let xHat := minimaxMaximizer hX_ne hX_closed hρ hdx hconc
  refine ⟨by positivity,
    fun y ↦ hasFDerivAt_minimaxEnvelope hX_ne hX_closed hρ hL.le hdx hdy hlip_x hlip_y hconc y,
    fun y₁ y₂ ↦ ?_⟩
  have hxHat := norm_minimaxMaximizer_sub_le hX_ne hX_closed hρ hdx hlip_x hconc y₁ y₂
  calc ‖gy (xHat y₁) y₁ - gy (xHat y₂) y₂‖
      ≤ L * (‖xHat y₁ - xHat y₂‖ + ‖y₁ - y₂‖) := hlip_y (xHat y₁) (xHat y₂) y₁ y₂
    _ ≤ L * ((L / ρ) * ‖y₁ - y₂‖ + ‖y₁ - y₂‖) := by gcongr
    _ = L * (L / ρ + 1) * ‖y₁ - y₂‖ := by ring

/-- **Baillon–Haddad cocoercivity of the minimax envelope gradient**: if `H` is `ρ`-strongly
concave in `x` on `X`, convex in `y` on `Set.univ`, and jointly `L`-smooth (`0 < ρ`, `0 < L`),
then `y ↦ gy (xHat y) y` is `(1 / (L * (L / ρ + 1)))`-cocoercive. -/
theorem isCocoercive_minimaxEnvelopeGrad {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {ρ L : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ H x y') (innerSL ℝ (gy x y)) y)
    (hlip_x : ∀ x₁ x₂ y₁ y₂, ‖gx x₁ y₁ - gx x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hlip_y : ∀ x₁ x₂ y₁ y₂, ‖gy x₁ y₁ - gy x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hconc : ∀ y, StrongConcaveOn X ρ (fun x ↦ H x y))
    (hconv_y : ∀ x ∈ X, ConvexOn ℝ univ (fun y ↦ H x y)) :
    IsCocoercive (1 / (L * (L / ρ + 1)))
      (fun y ↦ gy (minimaxMaximizer hX_ne hX_closed hρ hdx hconc y) y) := by
  have hLΦ_pos : 0 < L * (L / ρ + 1) := by positivity
  have hsmooth :=
    hasLipschitzGrad_minimaxEnvelope hX_ne hX_closed hρ hL hdx hdy hlip_x hlip_y hconc
  have hconv := convexOn_minimaxEnvelope hX_ne hX_closed hρ hdx hconc hconv_y
  intro y₁ y₂
  have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hLΦ_pos hconv
    hsmooth.hasFDerivAt hsmooth.apply_le_add_inner_add_div_norm_sq y₁ y₂
  rw [one_div_mul_eq_div, div_le_iff₀ hLΦ_pos, mul_comm]
  exact hbh

/-- **Saddle-point certification**: if `yStar : E₂` satisfies `gy (xHat yStar) yStar = 0`, then
`(xHat yStar, yStar)` is a saddle point of `H` on `X × Set.univ`:
`∀ x ∈ X, H x yStar ≤ H (xHat yStar) yStar` and `∀ y : E₂, H (xHat yStar) yStar ≤ H (xHat yStar) y`.
-/
theorem isSaddlePoint_of_minimaxEnvelopeGrad_eq_zero {X : Set E₁} (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ H x y') (innerSL ℝ (gy x y)) y)
    (hconc : ∀ y, StrongConcaveOn X ρ (fun x ↦ H x y))
    (hconv_y : ∀ x ∈ X, ConvexOn ℝ univ (fun y ↦ H x y))
    {yStar : E₂}
    (hstat : gy (minimaxMaximizer hX_ne hX_closed hρ hdx hconc yStar) yStar = 0) :
    (∀ x ∈ X, H x yStar ≤ H (minimaxMaximizer hX_ne hX_closed hρ hdx hconc yStar) yStar) ∧
      (∀ y : E₂, H (minimaxMaximizer hX_ne hX_closed hρ hdx hconc yStar) yStar ≤
        H (minimaxMaximizer hX_ne hX_closed hρ hdx hconc yStar) y) := by
  let xStar := minimaxMaximizer hX_ne hX_closed hρ hdx hconc yStar
  refine ⟨fun x hx ↦ isMaxOn_minimaxMaximizer hX_ne hX_closed hρ hdx hconc yStar hx, fun y ↦ ?_⟩
  have hconv_x := hconv_y xStar (minimaxMaximizer_mem hX_ne hX_closed hρ hdx hconc yStar)
  have hsup := hconv_x.add_inner_le_of_hasFDerivAt (hdy xStar yStar) y
  rw [hstat, inner_zero_left, add_zero] at hsup
  exact hsup

end MinimaxEnvelope

end Papers.arxiv_2501_10806
