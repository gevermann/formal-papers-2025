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

public import PaperLib.Analysis.GradientFlow.HilbertSubdifferential
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.NormalCone

import PaperLib.Optimization.FirstOrder.PolyakStepsize
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Hilbert Fréchet Subdifferentials, Weakly Convex Proximal Operators, and Weak Discrete Gradients

This module formalizes the variational-analytic and operator-splitting foundations for composite
optimization with possibly weakly convex components from Kansei Ushiyama, *A $\sqrt{2}$-accelerated
FISTA for composite strongly convex problems* (`arXiv:2509.09295`) under standard Lean axioms.
Working on a real inner product or Hilbert space `H`, we develop:

1. **Riesz-identified Fréchet subdifferentials** (`VariationalAnalysis.innerFrechetSubdiff`), smooth
   perturbation invariance for composite objectives `TauCeti.erealCompositeObj g h`, exact
   identification with `TauCeti.strongSubdifferential μ_h h` for arbitrary real `μ_h` (including
   `μ_h < 0`), global `μ_h`-subgradient inequalities, and Fermat global optimality.
2. **Proximal operator characterizations** for proper lower semicontinuous `μ_h`-convex functions
   whenever `1 + η * μ_h > 0`, together with the quadratic-shift proximal identity relating
   `z ↦ h z - (μ_h / 2) ‖z‖ ^ 2` to `h`.
3. **Weak discrete gradients** (`IsWeakDiscreteGradient`) and the forward-backward
   weak discrete gradient `compositeWdg g h` with parameters `(L_g, μ_g, μ_h)`
   allowing either `μ_g < 0` or `μ_h < 0` when `μ_g + μ_h ≥ 0`.
4. **Shifted Baillon–Haddad cocoercivity** for smooth `μ_g`-convex functions with `L_g`-Lipschitz
   gradient (`μ_g < L_g`), together with a concrete nontrivial benchmark with genuinely weakly
   convex nonsmooth regularizer (`μ_h = -1`) and strongly convex smooth loss (`μ_g = L_g = 2`).

## Main declarations

* `mem_innerFrechetSubdiff_erealCompositeObj_iff`,
  `innerFrechetSubdiff_erealCompositeObj`, `innerFrechetSubdiff_coe`:
  smooth perturbation sum rules and smooth singleton evaluation on
  `VariationalAnalysis.innerFrechetSubdiff`.
* `innerFrechetSubdiff_eq_strongSubdifferential`,
  `apply_le_add_inner_sub_quad_of_mem_innerFrechetSubdiff`,
  `toReal_sub_toReal_le_of_mem_innerFrechetSubdiff`,
  `zero_mem_innerFrechetSubdiff_iff_isMinOn`: exact agreement with
  `TauCeti.strongSubdifferential`, global `μ_h`-subgradient bounds, and Fermat optimality.
* `proximalMap_mem_moreauYosidaResolvent_of_geodesicallyConvex`,
  `apply_proximalMap_ne_top_of_geodesicallyConvex`,
  `smul_sub_mem_innerFrechetSubdiff_iff_eq_proximalMap`,
  `eq_proximalMap_iff_mem_innerFrechetSubdiff`,
  `proximalMap_sub_quad_eq`: single-valued proximal subdifferential characterization
  under `1 + η * μ_h > 0` and quadratic-shift proximal formula under `1 - μ_h * η > 0`.
* `IsWeakDiscreteGradient`, `compositeWdg`, `isProper_erealCompositeObj`,
  `toReal_erealCompositeObj`, `hasLipschitzGrad_of_differentiable_of_lipschitz`,
  `geodesicallyConvex_erealCompositeObj`,
  `isWeakDiscreteGradient_compositeWdg`,
  `isWeakDiscreteGradient_compositeWdg_of_nontrivial`: weak discrete gradient
  predicate, discrete chain-rule and convexity specializations, and composite forward-backward
  weak discrete gradient theorem.
* `baillon_haddad_shifted_grad`: Baillon–Haddad cocoercivity bound for the shifted
  gradient `(∇ g x - ∇ g z) - μ_g • (x - z)`.
* `weaklyConvexBallReg`, `quadSmoothLoss`,
  `nontrivial_weakly_convex_compositeWdg_witness`: non-vacuity benchmark on any
  nontrivial real Hilbert space.

## Source correspondence

Anchored to `main.tex`:

* `\label{problem}`, `\label{sec:notation}` (lines 141–173, 330–340):
  `VariationalAnalysis.innerFrechetSubdiff`, `isProper_erealCompositeObj`,
  `geodesicallyConvex_erealCompositeObj`,
  `innerFrechetSubdiff_eq_strongSubdifferential`,
  `zero_mem_innerFrechetSubdiff_iff_isMinOn`.
* `\label{sec:discretization}`, `\label{wdgsc}` (lines 523–548):
  `IsWeakDiscreteGradient`, `isWeakDiscreteGradient_def`,
  `isWeakDiscreteGradient_iff`,
  `IsWeakDiscreteGradient.toReal_sub_toReal_le`.
* `\label{wdg1}`, `\label{wdg2}` (lines 783–790):
  `IsWeakDiscreteGradient.discrete_chain_rule`,
  `IsWeakDiscreteGradient.discrete_convexity_le`.
* `\label{ITEMwdg}`, `\label{im2prox}` (lines 549–579):
  `compositeWdg`,
  `proximalMap_mem_moreauYosidaResolvent_of_geodesicallyConvex`,
  `apply_proximalMap_ne_top_of_geodesicallyConvex`,
  `smul_sub_mem_innerFrechetSubdiff_iff_eq_proximalMap`,
  `eq_proximalMap_iff_mem_innerFrechetSubdiff`,
  `exists_mem_compositeWdg_eq_iff_eq_proximalMap`.
* `\label{lem:wdg}` (lines 581–604):
  `hasLipschitzGrad_of_differentiable_of_lipschitz`,
  `toReal_sub_toReal_le_of_mem_innerFrechetSubdiff`,
  `isWeakDiscreteGradient_compositeWdg`,
  `isWeakDiscreteGradient_compositeWdg_of_nontrivial`,
  `baillon_haddad_shifted_grad`.
* `\label{sec:experiment}` (lines 983–992): `proximalMap_sub_quad_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2509_09295

/-! ### 1. Hilbert Fréchet Subdifferential Calculus via `innerFrechetSubdiff` -/

section InnerProductSubdiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma innerFrechetSubdiff_zero (x : H) :
    VariationalAnalysis.innerFrechetSubdiff (0 : H → EReal) x = {0} := by
  ext w
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, VariationalAnalysis.mem_frechetSubdiff_iff,
    mem_singleton_iff]
  simp only [Pi.zero_apply, ne_eq, EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top,
    EReal.toReal_zero, zero_add, true_and]
  constructor
  · intro hw
    by_contra hw0
    have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hev := hw (‖w‖ / 2) (half_pos hpos)
    rw [Metric.nhds_basis_ball.eventually_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    set t : ℝ := δ / (2 * ‖w‖)
    have ht : 0 < t := div_pos hδ (by positivity)
    have hnorm : ‖(x + t • w) - x‖ = t * ‖w‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have hdist : x + t • w ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, hnorm]
      calc t * ‖w‖ = δ / 2 := by dsimp [t]; field_simp
        _ < δ := half_lt_self hδ
    have hineq := hball hdist
    rw [innerSL_apply_apply, EReal.coe_nonpos, add_sub_cancel_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg ht.le] at hineq
    nlinarith [mul_pos ht (sq_pos_of_pos hpos)]
  · rintro rfl ε hε
    refine Eventually.of_forall fun y ↦ ?_
    rw [map_zero, zero_apply, zero_sub, EReal.coe_nonpos, neg_nonpos]
    positivity

/-- Smooth perturbation rule (`HasFDerivAt` form, without completeness): if `g : H → ℝ` has
Fréchet derivative `innerSL ℝ g'` at `x`, then `u` belongs to the Fréchet subdifferential of
`erealCompositeObj g h` at `x` iff `u - g' ∈ VariationalAnalysis.innerFrechetSubdiff h x`. -/
theorem mem_innerFrechetSubdiff_erealCompositeObj_iff_of_hasFDerivAt
    {g : H → ℝ} {g' : H} {h : H → EReal} {x u : H}
    (hg : HasFDerivAt g (innerSL ℝ g') x) :
    u ∈ VariationalAnalysis.innerFrechetSubdiff (TauCeti.erealCompositeObj g h) x ↔
      u - g' ∈ VariationalAnalysis.innerFrechetSubdiff h x := by
  have heq : TauCeti.erealCompositeObj g h = fun y ↦ h y + (g y : EReal) := by
    ext y
    rw [TauCeti.erealCompositeObj_def, add_comm]
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_innerFrechetSubdiff_iff, heq,
    VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hg, ← map_sub]

/-- Set-level smooth perturbation identity (`HasFDerivAt` form): if `g` has Fréchet derivative
`innerSL ℝ g'` at `x`, then `VariationalAnalysis.innerFrechetSubdiff (erealCompositeObj g h) x` is
the translate of `VariationalAnalysis.innerFrechetSubdiff h x` by `g'`. -/
theorem innerFrechetSubdiff_erealCompositeObj_of_hasFDerivAt
    {g : H → ℝ} {g' : H} {h : H → EReal} {x : H}
    (hg : HasFDerivAt g (innerSL ℝ g') x) :
    VariationalAnalysis.innerFrechetSubdiff (TauCeti.erealCompositeObj g h) x =
      (fun w ↦ g' + w) '' VariationalAnalysis.innerFrechetSubdiff h x := by
  ext u
  rw [mem_innerFrechetSubdiff_erealCompositeObj_iff_of_hasFDerivAt hg, mem_image]
  exact ⟨fun hu ↦ ⟨u - g', hu, add_sub_cancel _ _⟩,
    by rintro ⟨w, hw, rfl⟩; rwa [add_sub_cancel_left]⟩

/-- For `g : H → ℝ` with Fréchet derivative `innerSL ℝ g'` at `x`, the Fréchet subdifferential of
`y ↦ (g y : EReal)` at `x` is the singleton `{g'}`. -/
theorem innerFrechetSubdiff_coe_of_hasFDerivAt {g : H → ℝ} {g' x : H}
    (hg : HasFDerivAt g (innerSL ℝ g') x) :
    VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (g y : EReal)) x = {g'} := by
  have heq : (fun y ↦ (g y : EReal)) = TauCeti.erealCompositeObj g 0 := by
    ext y
    exact (TauCeti.erealCompositeObj_zero_right g y).symm
  rw [heq, innerFrechetSubdiff_erealCompositeObj_of_hasFDerivAt hg, innerFrechetSubdiff_zero,
    image_singleton, add_zero]

private lemma hasFDerivAt_mul_half_norm_sq (a : ℝ) (x : H) :
    HasFDerivAt (fun z : H ↦ a / 2 * ‖z‖ ^ 2) (innerSL ℝ (a • x)) x := by
  refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (a / 2)).congr_fderiv ?_
  ext z
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul, real_inner_smul_left]
  ring

/-- Quadratic shift rule for `VariationalAnalysis.innerFrechetSubdiff`: for any real parameter
`μ_h : ℝ`, `v ∈ VariationalAnalysis.innerFrechetSubdiff h x` iff `v - μ_h • x` belongs to the
Fréchet subdifferential of `z ↦ h z - (μ_h / 2) ‖z‖ ^ 2` at `x`. -/
theorem mem_innerFrechetSubdiff_iff_sub_smul_mem_sub_quad
    {μ_h : ℝ} {h : H → EReal} {x v : H} :
    v ∈ VariationalAnalysis.innerFrechetSubdiff h x ↔
      v - μ_h • x ∈
        VariationalAnalysis.innerFrechetSubdiff
          (fun z ↦ h z - ((μ_h / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x := by
  have hfd : HasFDerivAt (fun z : H ↦ -μ_h / 2 * ‖z‖ ^ 2) (innerSL ℝ ((-μ_h) • x)) x :=
    hasFDerivAt_mul_half_norm_sq (-μ_h) x
  have hfun : (fun z : H ↦ h z - ((μ_h / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) =
      TauCeti.erealCompositeObj (fun z : H ↦ -μ_h / 2 * ‖z‖ ^ 2) h := by
    ext z
    rw [TauCeti.erealCompositeObj_def, sub_eq_add_neg, add_comm, ← EReal.coe_neg]
    congr 2
    ring
  rw [hfun, mem_innerFrechetSubdiff_erealCompositeObj_iff_of_hasFDerivAt hfd]
  have hvec : v - μ_h • x - (-μ_h) • x = v := by
    rw [neg_smul, sub_neg_eq_add, sub_add_cancel]
  rw [hvec]

/-- Convex subdifferential agreement on real inner product spaces: whenever `φ : H → EReal` has a
convex real epigraph `{p : H × ℝ | φ p.1 ≤ p.2}`, `VariationalAnalysis.innerFrechetSubdiff φ x`
coincides with `TauCeti.subdifferential (innerₗ H) φ x`. -/
theorem innerFrechetSubdiff_eq_subdifferential_of_convex_epigraph {φ : H → EReal}
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (x : H) :
    VariationalAnalysis.innerFrechetSubdiff φ x = TauCeti.subdifferential (innerₗ H) φ x := by
  ext v
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.frechetSubdiff_eq_subdifferential_of_convex_epigraph hconv,
    TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
  simp only [VariationalAnalysis.evalPairing_apply, innerSL_apply_apply, innerₗ_apply_apply]
  simp_rw [real_inner_comm v]

/-- **Exact identification with `TauCeti.strongSubdifferential` for `μ_h`-convex functions.**
For any `μ_h : ℝ` (including `μ_h < 0`), if `h` never takes `⊥` and is `μ_h`-geodesically convex,
then `VariationalAnalysis.innerFrechetSubdiff h x = TauCeti.strongSubdifferential μ_h h x` at
every `x : H`. -/
theorem innerFrechetSubdiff_eq_strongSubdifferential {μ_h : ℝ} {h : H → EReal}
    (hh_bot : ∀ z, h z ≠ ⊥) (hgc : TauCeti.GeodesicallyConvex μ_h h) (x : H) :
    VariationalAnalysis.innerFrechetSubdiff h x = TauCeti.strongSubdifferential μ_h h x := by
  have hepi : Convex ℝ {p : H × ℝ | h p.1 - ((μ_h / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} :=
    (TauCeti.geodesicallyConvex_iff_convex_epigraph_sub hh_bot).1 hgc
  ext v
  rw [mem_innerFrechetSubdiff_iff_sub_smul_mem_sub_quad,
    innerFrechetSubdiff_eq_subdifferential_of_convex_epigraph hepi x,
    ← TauCeti.mem_strongSubdifferential_iff_mem_subdifferential_sub]

/-- **Global `μ_h`-subgradient inequality (`EReal` form).** For any `μ_h : ℝ` (including
`μ_h < 0`), if `h` never takes `⊥`, `h` is `μ_h`-geodesically convex, and
`v ∈ VariationalAnalysis.innerFrechetSubdiff h y`, then
`h y ≤ h x + ((⟪v, y - x⟫_ℝ - μ_h / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal)` for every `x : H`. -/
theorem apply_le_add_inner_sub_quad_of_mem_innerFrechetSubdiff {μ_h : ℝ} {h : H → EReal}
    {y v : H} (hh_bot : ∀ z, h z ≠ ⊥) (hgc : TauCeti.GeodesicallyConvex μ_h h)
    (hv : v ∈ VariationalAnalysis.innerFrechetSubdiff h y) (x : H) :
    h y ≤ h x + ((⟪v, y - x⟫_ℝ - μ_h / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) := by
  have hv' : v ∈ TauCeti.strongSubdifferential μ_h h y := by
    rwa [← innerFrechetSubdiff_eq_strongSubdifferential hh_bot hgc y]
  rcases eq_or_ne (h x) ⊤ with hxt | hxt
  · rw [hxt, EReal.top_add_coe]
    exact le_top
  · have hsub := TauCeti.toReal_add_le_toReal_of_mem_strongSubdifferential hv' hxt
    have hy_top : h y ≠ ⊤ := (VariationalAnalysis.mem_frechetSubdiff_iff.1
      (VariationalAnalysis.mem_innerFrechetSubdiff_iff.1 hv)).2.1
    rw [← EReal.coe_toReal hy_top (hh_bot y), ← EReal.coe_toReal hxt (hh_bot x),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hinner : ⟪v, x - y⟫_ℝ = -⟪v, y - x⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    have hnorm : ‖x - y‖ ^ 2 = ‖y - x‖ ^ 2 := by
      rw [norm_sub_rev]
    rw [hinner, hnorm] at hsub
    linarith

/-- **Global `μ_h`-subgradient inequality (real `.toReal` form).** If `h` never takes `⊥`, `h` is
`μ_h`-geodesically convex, `v ∈ VariationalAnalysis.innerFrechetSubdiff h y`, and `h x ≠ ⊤`, then
`(h y).toReal - (h x).toReal ≤ ⟪v, y - x⟫_ℝ - μ_h / 2 * ‖y - x‖ ^ 2`. -/
theorem toReal_sub_toReal_le_of_mem_innerFrechetSubdiff {μ_h : ℝ} {h : H → EReal}
    {x y v : H} (hh_bot : ∀ z, h z ≠ ⊥) (hgc : TauCeti.GeodesicallyConvex μ_h h)
    (hv : v ∈ VariationalAnalysis.innerFrechetSubdiff h y) (hx : h x ≠ ⊤) :
    (h y).toReal - (h x).toReal ≤ ⟪v, y - x⟫_ℝ - μ_h / 2 * ‖y - x‖ ^ 2 := by
  have hle := apply_le_add_inner_sub_quad_of_mem_innerFrechetSubdiff hh_bot hgc hv x
  have hy_top : h y ≠ ⊤ := (VariationalAnalysis.mem_frechetSubdiff_iff.1
    (VariationalAnalysis.mem_innerFrechetSubdiff_iff.1 hv)).2.1
  rw [← EReal.coe_toReal hy_top (hh_bot y), ← EReal.coe_toReal hx (hh_bot x),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  linarith

/-- **Fermat global optimality characterization** for proper `μ`-geodesically convex extended-real
functions with `0 ≤ μ`: `(0 : H) ∈ VariationalAnalysis.innerFrechetSubdiff f xStar` iff `xStar`
is a global minimizer of `f` on `H`. -/
theorem zero_mem_innerFrechetSubdiff_iff_isMinOn {μ : ℝ} {f : H → EReal} {xStar : H}
    (hf : TauCeti.IsProper f) (hμ : 0 ≤ μ) (hgc : TauCeti.GeodesicallyConvex μ f) :
    (0 : H) ∈ VariationalAnalysis.innerFrechetSubdiff f xStar ↔ IsMinOn f Set.univ xStar := by
  rw [isMinOn_univ_iff]
  constructor
  · intro h0 y
    have h0' : (0 : H) ∈ TauCeti.strongSubdifferential μ f xStar := by
      rwa [← innerFrechetSubdiff_eq_strongSubdifferential hf.ne_bot hgc xStar]
    have hle := (TauCeti.mem_strongSubdifferential_iff.1 h0').2.2 y
    rw [inner_zero_left, zero_add] at hle
    have hnn : (0 : EReal) ≤ ((μ / 2 * ‖y - xStar‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (by positivity)
    exact (le_add_of_nonneg_right hnn).trans hle
  · intro hmin
    obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
    have htop : f xStar ≠ ⊤ := ne_top_of_le_ne_top hx₀ (hmin x₀)
    have hbot : f xStar ≠ ⊥ := hf.ne_bot xStar
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, VariationalAnalysis.mem_frechetSubdiff_iff]
    refine ⟨hbot, htop, fun ε hε ↦ Eventually.of_forall fun y ↦ ?_⟩
    refine le_trans ?_ (hmin y)
    conv_rhs => rw [← EReal.coe_toReal htop hbot]
    rw [EReal.coe_le_coe_iff, map_zero, zero_apply, add_zero]
    linarith [mul_nonneg hε.le (norm_nonneg (y - xStar))]

/-- Specialization of Fermat global optimality to `0`-geodesically convex proper functions:
`(0 : H) ∈ VariationalAnalysis.innerFrechetSubdiff f xStar ↔ IsMinOn f Set.univ xStar`. -/
theorem zero_mem_innerFrechetSubdiff_iff_isMinOn_zero {f : H → EReal} {xStar : H}
    (hf : TauCeti.IsProper f) (hgc : TauCeti.GeodesicallyConvex 0 f) :
    (0 : H) ∈ VariationalAnalysis.innerFrechetSubdiff f xStar ↔ IsMinOn f Set.univ xStar :=
  zero_mem_innerFrechetSubdiff_iff_isMinOn hf le_rfl hgc

end InnerProductSubdiff

section HilbertSmoothPerturbation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma toDual_eq_innerSL (v : H) :
    InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
  ext w
  simp

private lemma hasFDerivAt_innerSL_of_hasGradientAt {g : H → ℝ} {g' x : H}
    (hg : HasGradientAt g g' x) : HasFDerivAt g (innerSL ℝ g') x := by
  rw [← toDual_eq_innerSL]
  exact hg.hasFDerivAt

/-- Smooth perturbation rule (`HasGradientAt` form): if `HasGradientAt g g' x`, then
`u ∈ VariationalAnalysis.innerFrechetSubdiff (erealCompositeObj g h) x ↔
  u - g' ∈ VariationalAnalysis.innerFrechetSubdiff h x`. -/
theorem mem_innerFrechetSubdiff_erealCompositeObj_iff_of_hasGradientAt
    {g : H → ℝ} {g' : H} {h : H → EReal} {x u : H} (hg : HasGradientAt g g' x) :
    u ∈ VariationalAnalysis.innerFrechetSubdiff (TauCeti.erealCompositeObj g h) x ↔
      u - g' ∈ VariationalAnalysis.innerFrechetSubdiff h x :=
  mem_innerFrechetSubdiff_erealCompositeObj_iff_of_hasFDerivAt
    (hasFDerivAt_innerSL_of_hasGradientAt hg)

/-- Set-level smooth perturbation identity (`HasGradientAt` form). -/
theorem innerFrechetSubdiff_erealCompositeObj_of_hasGradientAt
    {g : H → ℝ} {g' : H} {h : H → EReal} {x : H} (hg : HasGradientAt g g' x) :
    VariationalAnalysis.innerFrechetSubdiff (TauCeti.erealCompositeObj g h) x =
      (fun w ↦ g' + w) '' VariationalAnalysis.innerFrechetSubdiff h x :=
  innerFrechetSubdiff_erealCompositeObj_of_hasFDerivAt
    (hasFDerivAt_innerSL_of_hasGradientAt hg)

/-- Singleton evaluation of `VariationalAnalysis.innerFrechetSubdiff` for coerced real functions
(`HasGradientAt` form). -/
theorem innerFrechetSubdiff_coe_of_hasGradientAt {g : H → ℝ} {g' x : H}
    (hg : HasGradientAt g g' x) :
    VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (g y : EReal)) x = {g'} :=
  innerFrechetSubdiff_coe_of_hasFDerivAt (hasFDerivAt_innerSL_of_hasGradientAt hg)

/-- Smooth perturbation membership rule (`DifferentiableAt` form): for `g : H → ℝ` differentiable
at `x` on a real Hilbert space and any `h : H → EReal`,
`u ∈ VariationalAnalysis.innerFrechetSubdiff (erealCompositeObj g h) x ↔
  u - ∇ g x ∈ VariationalAnalysis.innerFrechetSubdiff h x`. -/
theorem mem_innerFrechetSubdiff_erealCompositeObj_iff
    {g : H → ℝ} {h : H → EReal} {x u : H} (hg : DifferentiableAt ℝ g x) :
    u ∈ VariationalAnalysis.innerFrechetSubdiff (TauCeti.erealCompositeObj g h) x ↔
      u - ∇ g x ∈ VariationalAnalysis.innerFrechetSubdiff h x :=
  mem_innerFrechetSubdiff_erealCompositeObj_iff_of_hasGradientAt hg.hasGradientAt

/-- Smooth perturbation sum rule (`DifferentiableAt` form):
`∂(g + h)(x) = ∇ g(x) + ∂h(x)` for `g` differentiable at `x` and arbitrary `h : H → EReal`. -/
theorem innerFrechetSubdiff_erealCompositeObj
    {g : H → ℝ} {h : H → EReal} {x : H} (hg : DifferentiableAt ℝ g x) :
    VariationalAnalysis.innerFrechetSubdiff (TauCeti.erealCompositeObj g h) x =
      (fun w ↦ ∇ g x + w) '' VariationalAnalysis.innerFrechetSubdiff h x :=
  innerFrechetSubdiff_erealCompositeObj_of_hasGradientAt hg.hasGradientAt

/-- For `g : H → ℝ` differentiable at `x` on a real Hilbert space, the Fréchet subdifferential of
`y ↦ (g y : EReal)` at `x` is `{∇ g x}`. -/
theorem innerFrechetSubdiff_coe {g : H → ℝ} {x : H} (hg : DifferentiableAt ℝ g x) :
    VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (g y : EReal)) x = {∇ g x} :=
  innerFrechetSubdiff_coe_of_hasGradientAt hg.hasGradientAt

end HilbertSmoothPerturbation

/-! ### 2. Proximal operator characterization & quadratic-shift proximal identity -/

section ProximalCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under `0 < η` and `0 < 1 + η * μ_h`, the proximal point `proximalMap h (Real.toNNReal η) ξ`
of a proper lower semicontinuous `μ_h`-convex function `h` belongs to
`moreauYosidaResolvent h (Real.toNNReal η) ξ`. -/
theorem proximalMap_mem_moreauYosidaResolvent_of_geodesicallyConvex
    {μ_h η : ℝ} {h : H → EReal} (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (hη : 0 < η) (hstrong : 0 < 1 + η * μ_h)
    (ξ : H) :
    TauCeti.proximalMap h (Real.toNNReal η) ξ ∈
      TauCeti.moreauYosidaResolvent h (Real.toNNReal η) ξ := by
  have hτ : 0 < Real.toNNReal η := Real.toNNReal_pos.2 hη
  have hlamτ : 0 < 1 + μ_h * (Real.toNNReal η : ℝ) := by
    rw [Real.coe_toNNReal η hη.le]
    linarith
  obtain ⟨p, hp, -⟩ :=
    TauCeti.existsUnique_mem_moreauYosidaResolvent_of_geodesicallyConvex hh hlsc hgc hτ hlamτ ξ
  exact TauCeti.proximalMap_mem_of_nonempty ⟨p, hp⟩

/-- Under `0 < η` and `0 < 1 + η * μ_h`, `h (proximalMap h (Real.toNNReal η) ξ) ≠ ⊤`. -/
theorem apply_proximalMap_ne_top_of_geodesicallyConvex
    {μ_h η : ℝ} {h : H → EReal} (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (hη : 0 < η) (hstrong : 0 < 1 + η * μ_h)
    (ξ : H) :
    h (TauCeti.proximalMap h (Real.toNNReal η) ξ) ≠ ⊤ := by
  have hp := proximalMap_mem_moreauYosidaResolvent_of_geodesicallyConvex hh hlsc hgc hη hstrong ξ
  have hτ : 0 < Real.toNNReal η := Real.toNNReal_pos.2 hη
  have hlamτ : 0 < 1 + μ_h * (Real.toNNReal η : ℝ) := by
    rw [Real.coe_toNNReal η hη.le]
    linarith
  have hsub :=
    TauCeti.smul_sub_mem_strongSubdifferential_of_mem_moreauYosidaResolvent hh hgc hτ hlamτ hp
  exact TauCeti.ne_top_of_mem_strongSubdifferential hsub

/-- **Pointwise Fréchet-subdifferential characterization of the proximal operator** for possibly
weakly convex `h`: when `0 < η` and `0 < 1 + η * μ_h`,
`η⁻¹ • (ξ - ξ_next) ∈ VariationalAnalysis.innerFrechetSubdiff h ξ_next ↔
  ξ_next = proximalMap h (toNNReal η) ξ`. -/
theorem smul_sub_mem_innerFrechetSubdiff_iff_eq_proximalMap
    {μ_h η : ℝ} {h : H → EReal} (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (hη : 0 < η) (hstrong : 0 < 1 + η * μ_h)
    {ξ ξ_next : H} :
    η⁻¹ • (ξ - ξ_next) ∈ VariationalAnalysis.innerFrechetSubdiff h ξ_next ↔
      ξ_next = TauCeti.proximalMap h (Real.toNNReal η) ξ := by
  set p := TauCeti.proximalMap h (Real.toNNReal η) ξ
  have hp_mem : p ∈ TauCeti.moreauYosidaResolvent h (Real.toNNReal η) ξ :=
    proximalMap_mem_moreauYosidaResolvent_of_geodesicallyConvex hh hlsc hgc hη hstrong ξ
  have hτ : 0 < Real.toNNReal η := Real.toNNReal_pos.2 hη
  have hcoe : (Real.toNNReal η : ℝ) = η := Real.coe_toNNReal η hη.le
  have hlamτ : 0 < 1 + μ_h * (Real.toNNReal η : ℝ) := by rw [hcoe]; linarith
  have hp_sub : η⁻¹ • (ξ - p) ∈ TauCeti.strongSubdifferential μ_h h p := by
    have h1 := TauCeti.smul_sub_mem_strongSubdifferential_of_mem_moreauYosidaResolvent
      hh hgc hτ hlamτ hp_mem
    rwa [hcoe] at h1
  constructor
  · intro hξ
    have hξ_sub : η⁻¹ • (ξ - ξ_next) ∈ TauCeti.strongSubdifferential μ_h h ξ_next := by
      rwa [← innerFrechetSubdiff_eq_strongSubdifferential hh.ne_bot hgc ξ_next]
    have hmono := TauCeti.lam_mul_norm_sub_sq_le_inner_of_mem_strongSubdifferential hξ_sub hp_sub
    have hdiff : η⁻¹ • (ξ - ξ_next) - η⁻¹ • (ξ - p) = -(η⁻¹ • (ξ_next - p)) := by
      rw [← smul_sub, ← smul_neg]
      congr 1
      abel
    rw [hdiff, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono hη.le
    have hid : η * -(η⁻¹ * ‖ξ_next - p‖ ^ 2) = -‖ξ_next - p‖ ^ 2 := by
      have hne : η ≠ 0 := hη.ne'
      field_simp
    rw [hid] at hmul
    have hsq0 : ‖ξ_next - p‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖ξ_next - p‖]
    have h0 : ‖ξ_next - p‖ = 0 :=
      sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  · rintro rfl
    rwa [innerFrechetSubdiff_eq_strongSubdifferential hh.ne_bot hgc p]

/-- **Implicit-step characterization of the proximal operator**: under `0 < η` and
`0 < 1 + η * μ_h`, `(∃ u ∈ VariationalAnalysis.innerFrechetSubdiff h ξ_next, ξ_next = ξ - η • u)`
holds iff `ξ_next = proximalMap h (Real.toNNReal η) ξ`. -/
theorem eq_proximalMap_iff_mem_innerFrechetSubdiff
    {μ_h η : ℝ} {h : H → EReal} (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (hη : 0 < η) (hstrong : 0 < 1 + η * μ_h)
    {ξ ξ_next : H} :
    (∃ u ∈ VariationalAnalysis.innerFrechetSubdiff h ξ_next, ξ_next = ξ - η • u) ↔
      ξ_next = TauCeti.proximalMap h (Real.toNNReal η) ξ := by
  rw [← smul_sub_mem_innerFrechetSubdiff_iff_eq_proximalMap hh hlsc hgc hη hstrong]
  constructor
  · rintro ⟨u, hu, hstep⟩
    have hsub : ξ - ξ_next = η • u := by
      rw [hstep, sub_sub_cancel]
    rwa [hsub, inv_smul_smul₀ hη.ne']
  · intro hmem
    refine ⟨η⁻¹ • (ξ - ξ_next), hmem, ?_⟩
    rw [smul_inv_smul₀ hη.ne', sub_sub_cancel]

/-- **Quadratic-shift proximal formula.** For proper lower semicontinuous `μ_h`-convex `h`,
`0 < η`, and `0 < 1 - μ_h * η`, the proximal operator of `hHat z = h z - (μ_h / 2) ‖z‖ ^ 2`
equals `proximalMap h (Real.toNNReal (η / (1 - μ_h * η))) ((1 - μ_h * η)⁻¹ • y)`. -/
theorem proximalMap_sub_quad_eq
    {μ_h η : ℝ} {h : H → EReal} (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (hη : 0 < η) (hden : 0 < 1 - μ_h * η) (y : H) :
    TauCeti.proximalMap (fun z ↦ h z - ((μ_h / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal η) y =
      TauCeti.proximalMap h (Real.toNNReal (η / (1 - μ_h * η))) ((1 - μ_h * η)⁻¹ • y) := by
  set hHat : H → EReal := fun z ↦ h z - ((μ_h / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
  have hhHat_proper : TauCeti.IsProper hHat := by
    rw [TauCeti.isProper_iff]
    refine ⟨fun z ↦ ?_, ?_⟩
    · change h z - ((μ_h / 2 * ‖z‖ ^ 2 : ℝ) : EReal) ≠ ⊥
      rcases eq_or_ne (h z) ⊤ with hzt | hzt
      · rw [hzt, EReal.top_sub_coe]
        exact top_ne_bot
      · rw [← EReal.coe_toReal hzt (hh.ne_bot z), ← EReal.coe_sub]
        exact EReal.coe_ne_bot _
    · obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
      refine ⟨x₀, ?_⟩
      change h x₀ - ((μ_h / 2 * ‖x₀‖ ^ 2 : ℝ) : EReal) ≠ ⊤
      rw [← EReal.coe_toReal hx₀ (hh.ne_bot x₀), ← EReal.coe_sub]
      exact EReal.coe_ne_top _
  have hhHat_lsc : LowerSemicontinuous hHat := by
    have hcont : Continuous (fun z : H ↦ ((-(μ_h / 2 * ‖z‖ ^ 2) : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp ((continuous_norm.pow 2).const_mul (μ_h / 2)).neg
    have hadd : LowerSemicontinuous (fun z : H ↦ h z + ((-(μ_h / 2 * ‖z‖ ^ 2) : ℝ) : EReal)) :=
      hlsc.add' hcont.lowerSemicontinuous fun _ ↦
        EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
    simpa only [hHat, EReal.coe_neg, ← sub_eq_add_neg] using hadd
  have hhHat_gc : TauCeti.GeodesicallyConvex 0 hHat := by
    rw [TauCeti.geodesicallyConvex_iff_convex_epigraph_sub hhHat_proper.ne_bot]
    simpa only [hHat, zero_div, zero_mul, EReal.coe_zero, sub_zero] using
      (TauCeti.geodesicallyConvex_iff_convex_epigraph_sub hh.ne_bot).1 hgc
  set p := TauCeti.proximalMap hHat (Real.toNNReal η) y
  have hp_hat : η⁻¹ • (y - p) ∈ VariationalAnalysis.innerFrechetSubdiff hHat p :=
    (smul_sub_mem_innerFrechetSubdiff_iff_eq_proximalMap hhHat_proper hhHat_lsc hhHat_gc hη
      (by norm_num)).2 rfl
  set η' : ℝ := η / (1 - μ_h * η)
  have hη' : 0 < η' := div_pos hη hden
  have hne_η : η ≠ 0 := hη.ne'
  have hne_den : 1 - μ_h * η ≠ 0 := hden.ne'
  have hstrong' : 0 < 1 + η' * μ_h := by
    have heq : 1 + η' * μ_h = 1 / (1 - μ_h * η) := by
      rw [eq_div_iff hne_den]
      dsimp [η']
      rw [add_mul, one_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hne_den]
      ring
    rw [heq]
    exact one_div_pos.2 hden
  refine (smul_sub_mem_innerFrechetSubdiff_iff_eq_proximalMap hh hlsc hgc hη' hstrong').1 ?_
  rw [mem_innerFrechetSubdiff_iff_sub_smul_mem_sub_quad]
  convert hp_hat using 1
  have hc1 : η'⁻¹ * (1 - μ_h * η)⁻¹ = η⁻¹ := by
    dsimp [η']
    rw [inv_div, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hne_den, one_mul]
  have hc2 : η'⁻¹ + μ_h = η⁻¹ := by
    dsimp [η']
    rw [inv_div, div_add' _ _ _ hne_η, sub_add_cancel, one_div]
  calc η'⁻¹ • ((1 - μ_h * η)⁻¹ • y - p) - μ_h • p
      = (η'⁻¹ * (1 - μ_h * η)⁻¹) • y - (η'⁻¹ + μ_h) • p := by
        rw [smul_sub, smul_smul, add_smul]
        abel
    _ = η⁻¹ • (y - p) := by rw [hc1, hc2, smul_sub]

end ProximalCharacterization

/-! ### 3. Weak Discrete Gradient & Composite Forward-Backward Weak Discrete Gradient -/

section WeakDiscreteGradientDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set-valued map `wdg : H → H → Set H` is a *weak discrete gradient* of `f : H → EReal` with
parameters `(α, β, γ)` if `0 ≤ α`, `0 ≤ β + γ`, every `u ∈ wdg y z` satisfies `f y ≠ ⊤` and the
discrete three-point subgradient inequality
`f y ≤ f x + (⟪u, y - x⟫_ℝ + α / 2 * ‖y - z‖ ^ 2 - β / 2 * ‖z - x‖ ^ 2 - γ / 2 * ‖y - x‖ ^ 2)`,
and the diagonal coincides with the Fréchet subdifferential:
`wdg x x = VariationalAnalysis.innerFrechetSubdiff f x`. -/
def IsWeakDiscreteGradient (f : H → EReal) (α β γ : ℝ) (wdg : H → H → Set H) : Prop :=
  0 ≤ α ∧ 0 ≤ β + γ ∧
    (∀ x y z : H, ∀ u ∈ wdg y z,
      f y ≠ ⊤ ∧
        f y ≤ f x + ((⟪u, y - x⟫_ℝ + α / 2 * ‖y - z‖ ^ 2 -
          β / 2 * ‖z - x‖ ^ 2 - γ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal)) ∧
    (∀ x : H, wdg x x = VariationalAnalysis.innerFrechetSubdiff f x)

/-- Defining conjunction for `IsWeakDiscreteGradient`. -/
theorem isWeakDiscreteGradient_def (f : H → EReal) (α β γ : ℝ) (wdg : H → H → Set H) :
    IsWeakDiscreteGradient f α β γ wdg ↔
      0 ≤ α ∧ 0 ≤ β + γ ∧
        (∀ x y z : H, ∀ u ∈ wdg y z,
          f y ≠ ⊤ ∧
            f y ≤ f x + ((⟪u, y - x⟫_ℝ + α / 2 * ‖y - z‖ ^ 2 -
              β / 2 * ‖z - x‖ ^ 2 - γ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal)) ∧
        (∀ x : H, wdg x x = VariationalAnalysis.innerFrechetSubdiff f x) :=
  Iff.rfl

@[simp, grind =]
theorem isWeakDiscreteGradient_iff {f : H → EReal} {α β γ : ℝ} {wdg : H → H → Set H} :
    IsWeakDiscreteGradient f α β γ wdg ↔
      0 ≤ α ∧ 0 ≤ β + γ ∧
        (∀ x y z : H, ∀ u ∈ wdg y z,
          f y ≠ ⊤ ∧
            f y ≤ f x + ((⟪u, y - x⟫_ℝ + α / 2 * ‖y - z‖ ^ 2 -
              β / 2 * ‖z - x‖ ^ 2 - γ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal)) ∧
        (∀ x : H, wdg x x = VariationalAnalysis.innerFrechetSubdiff f x) :=
  Iff.rfl

namespace IsWeakDiscreteGradient

/-- Nonnegativity `0 ≤ α` of the smoothness parameter of a weak discrete gradient. -/
theorem alpha_nonneg {f : H → EReal} {α β γ : ℝ} {wdg : H → H → Set H}
    (h : IsWeakDiscreteGradient f α β γ wdg) : 0 ≤ α :=
  h.1

/-- Nonnegativity `0 ≤ β + γ` of the combined convexity modulus of a weak discrete gradient. -/
theorem beta_add_gamma_nonneg {f : H → EReal} {α β γ : ℝ} {wdg : H → H → Set H}
    (h : IsWeakDiscreteGradient f α β γ wdg) : 0 ≤ β + γ :=
  h.2.1

/-- Finiteness `f y ≠ ⊤` at any point `y` where `wdg y z` is inhabited. -/
theorem apply_ne_top {f : H → EReal} {α β γ : ℝ} {wdg : H → H → Set H}
    (h : IsWeakDiscreteGradient f α β γ wdg) {y z u : H} (hu : u ∈ wdg y z) :
    f y ≠ ⊤ :=
  (h.2.2.1 y y z u hu).1

/-- Extended-real three-point inequality of a weak discrete gradient. -/
theorem apply_le {f : H → EReal} {α β γ : ℝ} {wdg : H → H → Set H}
    (h : IsWeakDiscreteGradient f α β γ wdg) (x : H) {y z u : H} (hu : u ∈ wdg y z) :
    f y ≤ f x + ((⟪u, y - x⟫_ℝ + α / 2 * ‖y - z‖ ^ 2 -
      β / 2 * ‖z - x‖ ^ 2 - γ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) :=
  (h.2.2.1 x y z u hu).2

/-- Diagonal consistency `wdg x x = VariationalAnalysis.innerFrechetSubdiff f x`. -/
theorem diag_eq {f : H → EReal} {α β γ : ℝ} {wdg : H → H → Set H}
    (h : IsWeakDiscreteGradient f α β γ wdg) (x : H) :
    wdg x x = VariationalAnalysis.innerFrechetSubdiff f x :=
  h.2.2.2 x

/-- Real-valued `.toReal` three-point weak discrete gradient inequality when `f` avoids `⊥` and
`f x ≠ ⊤`. -/
theorem toReal_sub_toReal_le {f : H → EReal} {α β γ : ℝ} {wdg : H → H → Set H}
    (h : IsWeakDiscreteGradient f α β γ wdg) (hf_bot : ∀ w, f w ≠ ⊥)
    {x y z u : H} (hu : u ∈ wdg y z) (hx : f x ≠ ⊤) :
    (f y).toReal - (f x).toReal ≤
      ⟪u, y - x⟫_ℝ + α / 2 * ‖y - z‖ ^ 2 - β / 2 * ‖z - x‖ ^ 2 - γ / 2 * ‖y - x‖ ^ 2 := by
  have hy : f y ≠ ⊤ := h.apply_ne_top hu
  have hle := h.apply_le x hu
  rw [← EReal.coe_toReal hy (hf_bot y), ← EReal.coe_toReal hx (hf_bot x),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  linarith

/-- **Discrete chain-rule specialization** of a weak discrete gradient between consecutive iterates
`x` and `xNext` with auxiliary evaluation point `z`. -/
theorem discrete_chain_rule {f : H → EReal} {α β γ : ℝ} {wdg : H → H → Set H}
    (h : IsWeakDiscreteGradient f α β γ wdg) (hf_bot : ∀ w, f w ≠ ⊥)
    {x xNext z u : H} (hu : u ∈ wdg xNext z) (hx : f x ≠ ⊤) :
    (f xNext).toReal - (f x).toReal ≤
      ⟪u, xNext - x⟫_ℝ + α / 2 * ‖xNext - z‖ ^ 2 -
        β / 2 * ‖z - x‖ ^ 2 - γ / 2 * ‖xNext - x‖ ^ 2 :=
  h.toReal_sub_toReal_le hf_bot hu hx

/-- **Discrete `(β + γ)`-convexity specialization** of a weak discrete gradient against a reference
point `xStar` with `f xStar ≠ ⊤`. -/
theorem discrete_convexity_le {f : H → EReal} {α β γ : ℝ} {wdg : H → H → Set H}
    (h : IsWeakDiscreteGradient f α β γ wdg) (hf_bot : ∀ w, f w ≠ ⊥)
    {xStar xNext z u : H} (hu : u ∈ wdg xNext z) (hxStar : f xStar ≠ ⊤) :
    (f xNext).toReal - (f xStar).toReal - ⟪u, xNext - xStar⟫_ℝ +
        β / 2 * ‖z - xStar‖ ^ 2 + γ / 2 * ‖xNext - xStar‖ ^ 2 ≤
      α / 2 * ‖xNext - z‖ ^ 2 := by
  linarith [h.toReal_sub_toReal_le hf_bot hu hxStar]

end IsWeakDiscreteGradient

end WeakDiscreteGradientDefs

section CompositeBasic

variable {H : Type*}

/-- If `h : H → EReal` is proper, then `erealCompositeObj g h` is proper for any `g : H → ℝ`. -/
theorem isProper_erealCompositeObj (g : H → ℝ) {h : H → EReal} (hh : TauCeti.IsProper h) :
    TauCeti.IsProper (TauCeti.erealCompositeObj g h) := by
  rw [TauCeti.isProper_iff]
  refine ⟨TauCeti.erealCompositeObj_ne_bot hh.ne_bot, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
  exact ⟨x₀, mt TauCeti.erealCompositeObj_eq_top_iff.1 hx₀⟩

/-- On `dom(h)`, `(erealCompositeObj g h x).toReal` agrees with `compositeObj g h x`. -/
theorem toReal_erealCompositeObj {g : H → ℝ} {h : H → EReal} {x : H}
    (hbot : h x ≠ ⊥) (htop : h x ≠ ⊤) :
    (TauCeti.erealCompositeObj g h x).toReal = TauCeti.compositeObj g h x := by
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj hbot htop, EReal.toReal_coe]

end CompositeBasic

section CompositeConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Sum of `μ_g`-convexity and `μ_h`-convexity:** if `g : H → ℝ` is `μ_g`-convex on `H` and
`h : H → EReal` avoids `⊥` and is `μ_h`-geodesically convex, then `erealCompositeObj g h` is
`(μ_g + μ_h)`-geodesically convex (allowing either `μ_g` or `μ_h` to be negative). -/
theorem geodesicallyConvex_erealCompositeObj {μ_g μ_h : ℝ} {g : H → ℝ} {h : H → EReal}
    (hg_conv : StrongConvexOn Set.univ μ_g g) (hh_bot : ∀ z, h z ≠ ⊥)
    (hh_conv : TauCeti.GeodesicallyConvex μ_h h) :
    TauCeti.GeodesicallyConvex (μ_g + μ_h) (TauCeti.erealCompositeObj g h) := by
  rw [TauCeti.geodesicallyConvex_iff_convex_epigraph_sub
    (TauCeti.erealCompositeObj_ne_bot hh_bot)]
  have hg_epi : ConvexOn ℝ Set.univ (fun z : H ↦ g z - μ_g / 2 * ‖z‖ ^ 2) :=
    strongConvexOn_iff_convex.1 hg_conv
  have hh_epi : Convex ℝ {p : H × ℝ | h p.1 - ((μ_h / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} :=
    (TauCeti.geodesicallyConvex_iff_convex_epigraph_sub hh_bot).1 hh_conv
  intro ⟨x, rx⟩ hx ⟨y, ry⟩ hy a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  have hxt : h x ≠ ⊤ := fun htop ↦ by
    rw [TauCeti.erealCompositeObj_eq_top_iff.2 htop, EReal.top_sub_coe] at hx
    exact not_le_of_gt (EReal.coe_lt_top rx) hx
  have hyt : h y ≠ ⊤ := fun htop ↦ by
    rw [TauCeti.erealCompositeObj_eq_top_iff.2 htop, EReal.top_sub_coe] at hy
    exact not_le_of_gt (EReal.coe_lt_top ry) hy
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh_bot x) hxt, ← EReal.coe_sub,
    EReal.coe_le_coe_iff, TauCeti.compositeObj_def] at hx
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh_bot y) hyt, ← EReal.coe_sub,
    EReal.coe_le_coe_iff, TauCeti.compositeObj_def] at hy
  set gx := g x - μ_g / 2 * ‖x‖ ^ 2
  set gy := g y - μ_g / 2 * ‖y‖ ^ 2
  have hx_h : (x, rx - gx) ∈ {p : H × ℝ | h p.1 - ((μ_h / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
    simp only [mem_ofPred_eq]
    rw [← EReal.coe_toReal hxt (hh_bot x), ← EReal.coe_sub, EReal.coe_le_coe_iff]
    dsimp [gx]
    linarith
  have hy_h : (y, ry - gy) ∈ {p : H × ℝ | h p.1 - ((μ_h / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
    simp only [mem_ofPred_eq]
    rw [← EReal.coe_toReal hyt (hh_bot y), ← EReal.coe_toReal hyt (hh_bot y), ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    dsimp [gy]
    linarith
  have hz_h := hh_epi hx_h hy_h ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hz_h
  set z := a • x + b • y
  have hzt : h z ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.top_sub_coe] at hz_h
    exact not_le_of_gt (EReal.coe_lt_top _) hz_h
  rw [← EReal.coe_toReal hzt (hh_bot z), ← EReal.coe_sub, EReal.coe_le_coe_iff] at hz_h
  have hg_ineq := hg_epi.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hg_ineq
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh_bot z) hzt, ← EReal.coe_sub,
    EReal.coe_le_coe_iff, TauCeti.compositeObj_def]
  dsimp [z, gx, gy] at hz_h hg_ineq ⊢
  linarith

end CompositeConvexity

section NormedLipschitz

variable {H : Type*} [NormedAddCommGroup H]

/-- On a nontrivial normed group, any Lipschitz constant `L` of an operator `G : H → H`
satisfying `‖G x - G y‖ ≤ L * ‖x - y‖` is automatically nonnegative. -/
theorem lipschitz_const_nonneg_of_nontrivial [Nontrivial H] {L : ℝ} {G : H → H}
    (hG_lip : ∀ x y : H, ‖G x - G y‖ ≤ L * ‖x - y‖) :
    0 ≤ L := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hpos : 0 < ‖v - 0‖ := norm_pos_iff.2 (sub_ne_zero.2 hv)
  have hle : 0 ≤ L * ‖v - 0‖ := (norm_nonneg _).trans (hG_lip v 0)
  exact nonneg_of_mul_nonneg_left hle hpos

end NormedLipschitz

section CompositeWeakDiscreteGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Forward-backward weak discrete gradient `DG f(y, z) = ∇ g(z) + ∂h(y)` for the composite
objective `f = g + h` on a real Hilbert space, defined as
`{u : H | u - ∇ g z ∈ VariationalAnalysis.innerFrechetSubdiff h y}`. -/
def compositeWdg (g : H → ℝ) (h : H → EReal) (y z : H) : Set H :=
  {u : H | u - ∇ g z ∈ VariationalAnalysis.innerFrechetSubdiff h y}

/-- Set-builder unfolding of `compositeWdg`. -/
theorem compositeWdg_def (g : H → ℝ) (h : H → EReal) (y z : H) :
    compositeWdg g h y z = {u : H | u - ∇ g z ∈ VariationalAnalysis.innerFrechetSubdiff h y} :=
  rfl

@[simp, grind =]
theorem mem_compositeWdg_iff {g : H → ℝ} {h : H → EReal} {y z u : H} :
    u ∈ compositeWdg g h y z ↔ u - ∇ g z ∈ VariationalAnalysis.innerFrechetSubdiff h y :=
  Iff.rfl

/-- Existential characterization `u ∈ compositeWdg g h y z ↔ ∃ w ∈ ∂h(y), u = ∇ g z + w`. -/
theorem mem_compositeWdg_iff_exists {g : H → ℝ} {h : H → EReal} {y z u : H} :
    u ∈ compositeWdg g h y z ↔
      ∃ w ∈ VariationalAnalysis.innerFrechetSubdiff h y, u = ∇ g z + w := by
  rw [mem_compositeWdg_iff]
  exact ⟨fun hu ↦ ⟨u - ∇ g z, hu, (add_sub_cancel _ _).symm⟩,
    by rintro ⟨w, hw, rfl⟩; rwa [add_sub_cancel_left]⟩

/-- Set-image formula
`compositeWdg g h y z = (fun w ↦ ∇ g z + w) '' VariationalAnalysis.innerFrechetSubdiff h y`. -/
theorem compositeWdg_eq_image (g : H → ℝ) (h : H → EReal) (y z : H) :
    compositeWdg g h y z = (fun w ↦ ∇ g z + w) '' VariationalAnalysis.innerFrechetSubdiff h y := by
  ext u
  rw [mem_compositeWdg_iff_exists, mem_image]
  exact ⟨by rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩,
    by rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩⟩

/-- Equivalence between the weak-discrete-gradient Euler step
`x_next = x_k - η • u` with `u ∈ compositeWdg g h x_next x_k` and the forward-backward splitting
update `x_next = proximalMap h (Real.toNNReal η) (x_k - η • ∇ g x_k)` under `0 < η` and
`0 < 1 + η * μ_h`. -/
theorem exists_mem_compositeWdg_eq_iff_eq_proximalMap
    {μ_h η : ℝ} {g : H → ℝ} {h : H → EReal}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (hη : 0 < η) (hstrong : 0 < 1 + η * μ_h)
    {x_k x_next : H} :
    (∃ u ∈ compositeWdg g h x_next x_k, x_next = x_k - η • u) ↔
      x_next = TauCeti.proximalMap h (Real.toNNReal η) (x_k - η • ∇ g x_k) := by
  rw [← eq_proximalMap_iff_mem_innerFrechetSubdiff hh hlsc hgc hη hstrong]
  constructor
  · rintro ⟨u, hu, hstep⟩
    refine ⟨u - ∇ g x_k, mem_compositeWdg_iff.1 hu, ?_⟩
    rw [hstep, smul_sub]
    abel
  · rintro ⟨w, hw, hstep⟩
    refine ⟨∇ g x_k + w, (mem_compositeWdg_iff_exists.2 ⟨w, hw, rfl⟩), ?_⟩
    rw [hstep, smul_add]
    abel

/-- Bridge from global differentiability and Lipschitz gradient norm bound `‖∇ g x - ∇ g y‖ ≤
L_g * ‖x - y‖` (`0 ≤ L_g`) on a real Hilbert space to `TauCeti.HasLipschitzGrad L_g g (∇ g)`. -/
theorem hasLipschitzGrad_of_differentiable_of_lipschitz
    {L_g : ℝ} {g : H → ℝ} (hg_diff : Differentiable ℝ g) (hL : 0 ≤ L_g)
    (hg_lip : ∀ x y : H, ‖∇ g x - ∇ g y‖ ≤ L_g * ‖x - y‖) :
    TauCeti.HasLipschitzGrad L_g g (∇ g) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  exact ⟨hL, fun x ↦ hasFDerivAt_innerSL_of_hasGradientAt (hg_diff x).hasGradientAt, hg_lip⟩

/-- On a nontrivial real Hilbert space, `Differentiable ℝ g` and `‖∇ g x - ∇ g y‖ ≤ L_g * ‖x - y‖`
yield `TauCeti.HasLipschitzGrad L_g g (∇ g)` without assuming `0 ≤ L_g` separately. -/
theorem hasLipschitzGrad_of_differentiable_of_lipschitz_of_nontrivial [Nontrivial H]
    {L_g : ℝ} {g : H → ℝ} (hg_diff : Differentiable ℝ g)
    (hg_lip : ∀ x y : H, ‖∇ g x - ∇ g y‖ ≤ L_g * ‖x - y‖) :
    TauCeti.HasLipschitzGrad L_g g (∇ g) :=
  hasLipschitzGrad_of_differentiable_of_lipschitz hg_diff
    (lipschitz_const_nonneg_of_nontrivial hg_lip) hg_lip

/-- **Composite Forward-Backward Weak Discrete Gradient Theorem.** Let `g : H → ℝ` be
differentiable and `μ_g`-convex with `L_g`-Lipschitz gradient (`0 ≤ L_g`), and let `h : H → EReal`
avoid `⊥` and be `μ_h`-geodesically convex (allowing either `μ_g < 0` or `μ_h < 0` provided
`0 ≤ μ_g + μ_h`). Then `compositeWdg g h` is a weak discrete gradient of `erealCompositeObj g h`
with parameters `(L_g, μ_g, μ_h)`. Note that lower semicontinuity of `h` is not needed for the
weak discrete gradient property itself. -/
theorem isWeakDiscreteGradient_compositeWdg
    {L_g μ_g μ_h : ℝ} {g : H → ℝ} {h : H → EReal}
    (hg_diff : Differentiable ℝ g) (hg_conv : StrongConvexOn Set.univ μ_g g)
    (hL : 0 ≤ L_g) (hg_lip : ∀ x y : H, ‖∇ g x - ∇ g y‖ ≤ L_g * ‖x - y‖)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : TauCeti.GeodesicallyConvex μ_h h)
    (hμ : 0 ≤ μ_g + μ_h) :
    IsWeakDiscreteGradient (TauCeti.erealCompositeObj g h) L_g μ_g μ_h (compositeWdg g h) := by
  have hsmooth := hasLipschitzGrad_of_differentiable_of_lipschitz hg_diff hL hg_lip
  rw [isWeakDiscreteGradient_def]
  refine ⟨hL, hμ, fun x y z u hu ↦ ?_, fun x ↦ ?_⟩
  · have hw : u - ∇ g z ∈ VariationalAnalysis.innerFrechetSubdiff h y := mem_compositeWdg_iff.1 hu
    have hy_top : h y ≠ ⊤ := (VariationalAnalysis.mem_frechetSubdiff_iff.1
      (VariationalAnalysis.mem_innerFrechetSubdiff_iff.1 hw)).2.1
    refine ⟨mt TauCeti.erealCompositeObj_eq_top_iff.1 hy_top, ?_⟩
    rcases eq_or_ne (h x) ⊤ with hx_top | hx_top
    · rw [TauCeti.erealCompositeObj_eq_top_iff.2 hx_top, EReal.top_add_coe]
      exact le_top
    · have h1 : g y ≤ g z + ⟪∇ g z, y - z⟫_ℝ + L_g / 2 * ‖y - z‖ ^ 2 :=
        hsmooth.apply_le_add_inner_add_div_norm_sq z y
      have h2_raw : g z + ⟪∇ g z, x - z⟫_ℝ + μ_g / 2 * ‖x - z‖ ^ 2 ≤ g x :=
        hg_conv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt z) x
      have h2 : g z - g x ≤ ⟪∇ g z, z - x⟫_ℝ - μ_g / 2 * ‖z - x‖ ^ 2 := by
        have hinner : ⟪∇ g z, x - z⟫_ℝ = -⟪∇ g z, z - x⟫_ℝ := by
          rw [← inner_neg_right, neg_sub]
        have hnorm : ‖x - z‖ ^ 2 = ‖z - x‖ ^ 2 := by rw [norm_sub_rev]
        rw [hinner, hnorm] at h2_raw
        linarith
      have h3 : (h y).toReal - (h x).toReal ≤ ⟪u - ∇ g z, y - x⟫_ℝ - μ_h / 2 * ‖y - x‖ ^ 2 :=
        toReal_sub_toReal_le_of_mem_innerFrechetSubdiff hh_bot hh_conv hw hx_top
      have hinner_sum :
          ⟪∇ g z, y - z⟫_ℝ + ⟪∇ g z, z - x⟫_ℝ + ⟪u - ∇ g z, y - x⟫_ℝ = ⟪u, y - x⟫_ℝ := by
        rw [← inner_add_right, sub_add_sub_cancel, inner_sub_left]
        ring
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh_bot y) hy_top,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hh_bot x) hx_top,
        ← EReal.coe_add, EReal.coe_le_coe_iff, TauCeti.compositeObj_def, TauCeti.compositeObj_def]
      linarith
  · ext u
    rw [mem_compositeWdg_iff, mem_innerFrechetSubdiff_erealCompositeObj_iff (hg_diff x)]

/-- Nontrivial-space formulation of `isWeakDiscreteGradient_compositeWdg` for proper `h`, deducing
`0 ≤ L_g` automatically from the Lipschitz gradient bound `hg_lip`. -/
theorem isWeakDiscreteGradient_compositeWdg_of_nontrivial [Nontrivial H]
    {L_g μ_g μ_h : ℝ} {g : H → ℝ} {h : H → EReal}
    (hg_diff : Differentiable ℝ g) (hg_conv : StrongConvexOn Set.univ μ_g g)
    (hg_lip : ∀ x y : H, ‖∇ g x - ∇ g y‖ ≤ L_g * ‖x - y‖)
    (hh : TauCeti.IsProper h) (hh_conv : TauCeti.GeodesicallyConvex μ_h h)
    (hμ : 0 ≤ μ_g + μ_h) :
    IsWeakDiscreteGradient (TauCeti.erealCompositeObj g h) L_g μ_g μ_h (compositeWdg g h) :=
  isWeakDiscreteGradient_compositeWdg hg_diff hg_conv
    (lipschitz_const_nonneg_of_nontrivial hg_lip) hg_lip hh.ne_bot hh_conv hμ

/-! ### 4. Baillon–Haddad Cocoercivity Helper for Shifted Smooth Component -/

private lemma apply_le_add_inner_grad_add_div_norm_sq
    {L_g : ℝ} {g : H → ℝ} (hg_diff : Differentiable ℝ g)
    (hg_lip : ∀ x y : H, ‖∇ g x - ∇ g y‖ ≤ L_g * ‖x - y‖) (x y : H) :
    g y ≤ g x + ⟪∇ g x, y - x⟫_ℝ + L_g / 2 * ‖y - x‖ ^ 2 := by
  by_cases hxy : y = x
  · subst hxy
    simp
  · have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have hL : 0 ≤ L_g := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hg_lip y x)) hpos
    exact (hasLipschitzGrad_of_differentiable_of_lipschitz hg_diff hL
      hg_lip).apply_le_add_inner_add_div_norm_sq x y

/-- **Shifted Baillon–Haddad Bregman cocoercivity inequality.** For differentiable `μ_g`-convex
`g : H → ℝ` on a real Hilbert space with `L_g`-Lipschitz gradient and `μ_g < L_g`, every pair
`x, z : H` satisfies
`1 / (2 * (L_g - μ_g)) * ‖(∇ g x - ∇ g z) - μ_g • (x - z)‖ ^ 2 ≤
  g x - g z - ⟪∇ g z, x - z⟫_ℝ - μ_g / 2 * ‖x - z‖ ^ 2`. -/
theorem baillon_haddad_shifted_grad
    {L_g μ_g : ℝ} {g : H → ℝ}
    (hg_diff : Differentiable ℝ g) (hg_conv : StrongConvexOn Set.univ μ_g g)
    (hμL : μ_g < L_g) (hg_lip : ∀ x y : H, ‖∇ g x - ∇ g y‖ ≤ L_g * ‖x - y‖)
    (x z : H) :
    1 / (2 * (L_g - μ_g)) * ‖(∇ g x - ∇ g z) - μ_g • (x - z)‖ ^ 2 ≤
      g x - g z - ⟪∇ g z, x - z⟫_ℝ - μ_g / 2 * ‖x - z‖ ^ 2 := by
  set φ : H → ℝ := fun y ↦ g y - g z - ⟪∇ g z, y - z⟫_ℝ - μ_g / 2 * ‖y - z‖ ^ 2
  have hlow : ∀ y : H, 0 ≤ φ y := fun y ↦ by
    have hconv := hg_conv.add_inner_add_half_le_of_hasFDerivAt
      (hasFDerivAt_innerSL_of_hasGradientAt (hg_diff z).hasGradientAt) y
    dsimp [φ]
    linarith
  have hsmooth : ∀ y : H, φ y ≤
      φ x + ⟪(∇ g x - ∇ g z) - μ_g • (x - z), y - x⟫_ℝ + (L_g - μ_g) / 2 * ‖y - x‖ ^ 2 := by
    intro y
    have hgy := apply_le_add_inner_grad_add_div_norm_sq hg_diff hg_lip x y
    have hyz : y - z = (x - z) + (y - x) := by abel
    have hnorm : ‖y - z‖ ^ 2 = ‖x - z‖ ^ 2 + 2 * ⟪x - z, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
      rw [hyz, norm_add_sq_real]
    have hinner1 : ⟪∇ g z, y - z⟫_ℝ = ⟪∇ g z, x - z⟫_ℝ + ⟪∇ g z, y - x⟫_ℝ := by
      rw [hyz, inner_add_right]
    have hinner2 :
        ⟪(∇ g x - ∇ g z) - μ_g • (x - z), y - x⟫_ℝ =
          ⟪∇ g x, y - x⟫_ℝ - ⟪∇ g z, y - x⟫_ℝ - μ_g * ⟪x - z, y - x⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
    dsimp [φ]
    rw [hnorm, hinner1, hinner2]
    linarith
  have hgap : 0 < L_g - μ_g := sub_pos.2 hμL
  have hself := TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hgap hsmooth hlow
  rw [sub_zero] at hself
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  dsimp [φ] at hself
  linarith

end CompositeWeakDiscreteGradient

/-! ### 5. Non-vacuity benchmark for weakly convex composite optimization -/

section Benchmark

variable {H : Type*} [NormedAddCommGroup H]

/-- Smooth `2`-strongly convex quadratic loss `g(x) = ‖x‖ ^ 2` with `2`-Lipschitz gradient
`∇ g(x) = 2 • x`. -/
def quadSmoothLoss (x : H) : ℝ := ‖x‖ ^ 2

/-- Defining formula for `quadSmoothLoss`. -/
theorem quadSmoothLoss_def (x : H) : quadSmoothLoss x = ‖x‖ ^ 2 := rfl

@[simp, grind =]
theorem quadSmoothLoss_zero : quadSmoothLoss (0 : H) = 0 := by
  simp [quadSmoothLoss_def]

/-- Nonsmooth `1`-weakly convex (`μ_h = -1`) extended-real regularizer equal to `-1 / 2 * ‖x‖ ^ 2`
on the closed unit ball `Metric.closedBall 0 1` and `⊤` outside. -/
def weaklyConvexBallReg (x : H) : EReal := by
  classical exact if x ∈ Metric.closedBall (0 : H) 1 then ((-1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal) else ⊤

/-- Defining `ite` formula for `weaklyConvexBallReg`. -/
theorem weaklyConvexBallReg_def (x : H) :
    weaklyConvexBallReg x =
      @ite EReal (x ∈ Metric.closedBall (0 : H) 1) (Classical.propDecidable _)
        ((-1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal) ⊤ :=
  rfl

/-- Inside `Metric.closedBall 0 1`, `weaklyConvexBallReg x = ((-1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal)`. -/
theorem weaklyConvexBallReg_of_mem {x : H} (hx : x ∈ Metric.closedBall (0 : H) 1) :
    weaklyConvexBallReg x = ((-1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
  rw [weaklyConvexBallReg_def]
  simp [hx]

/-- Outside `Metric.closedBall 0 1`, `weaklyConvexBallReg x = ⊤`. -/
theorem weaklyConvexBallReg_of_notMem {x : H} (hx : x ∉ Metric.closedBall (0 : H) 1) :
    weaklyConvexBallReg x = ⊤ := by
  rw [weaklyConvexBallReg_def]
  simp [hx]

/-- Properness of `weaklyConvexBallReg`. -/
theorem isProper_weaklyConvexBallReg : TauCeti.IsProper (weaklyConvexBallReg (H := H)) := by
  classical
  have heq : weaklyConvexBallReg (H := H) =
      fun x ↦ if x ∈ Metric.closedBall (0 : H) 1 then ((-1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal) else ⊤ :=
    funext weaklyConvexBallReg_def
  rw [heq]
  exact TauCeti.isProper_ite ⟨0, Metric.mem_closedBall_self zero_le_one⟩ _

/-- Lower semicontinuity of `weaklyConvexBallReg`. -/
theorem lowerSemicontinuous_weaklyConvexBallReg :
    LowerSemicontinuous (weaklyConvexBallReg (H := H)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  induction a using EReal.rec with
  | bot =>
    have hempty : weaklyConvexBallReg (H := H) ⁻¹' Iic ⊥ = ∅ := by
      ext x
      simp [isProper_weaklyConvexBallReg.ne_bot x]
    rw [hempty]
    exact isClosed_empty
  | top =>
    have huniv : weaklyConvexBallReg (H := H) ⁻¹' Iic ⊤ = Set.univ := by
      ext x
      simp
    rw [huniv]
    exact isClosed_univ
  | coe r =>
    have hset : weaklyConvexBallReg (H := H) ⁻¹' Iic (r : EReal) =
        Metric.closedBall (0 : H) 1 ∩ {x : H | -1 / 2 * ‖x‖ ^ 2 ≤ r} := by
      ext x
      by_cases hx : x ∈ Metric.closedBall (0 : H) 1
      · rw [mem_preimage, mem_Iic, weaklyConvexBallReg_of_mem hx, EReal.coe_le_coe_iff]
        simp [hx]
      · rw [mem_preimage, mem_Iic, weaklyConvexBallReg_of_notMem hx]
        simp [hx]
    rw [hset]
    exact Metric.isClosed_closedBall.inter
      (isClosed_le ((continuous_norm.pow 2).const_mul (-1 / 2)) continuous_const)

variable [InnerProductSpace ℝ H]

/-- `(-1)`-geodesic convexity (`1`-weak convexity) of `weaklyConvexBallReg`. -/
theorem geodesicallyConvex_weaklyConvexBallReg :
    TauCeti.GeodesicallyConvex (-1) (weaklyConvexBallReg (H := H)) := by
  rw [TauCeti.geodesicallyConvex_iff_convex_epigraph_sub isProper_weaklyConvexBallReg.ne_bot]
  have hepi : {p : H × ℝ | weaklyConvexBallReg p.1 -
      (((-1 : ℝ) / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} =
        Metric.closedBall (0 : H) 1 ×ˢ Set.Ici (0 : ℝ) := by
    ext ⟨x, r⟩
    by_cases hx : x ∈ Metric.closedBall (0 : H) 1
    · rw [mem_ofPred_eq, weaklyConvexBallReg_of_mem hx, ← EReal.coe_sub]
      have h0 : -1 / 2 * ‖x‖ ^ 2 - (-1 : ℝ) / 2 * ‖x‖ ^ 2 = 0 := by ring
      rw [h0, EReal.coe_le_coe_iff, mem_prod, mem_Ici]
      simp [hx]
    · rw [mem_ofPred_eq, weaklyConvexBallReg_of_notMem hx, EReal.top_sub_coe, mem_prod]
      simp [hx]
  rw [hepi]
  exact (convex_closedBall (0 : H) 1).prod (convex_Ici 0)

/-- On any nontrivial inner product space, `weaklyConvexBallReg` is genuinely nonconvex
(`¬ 0`-convex) and genuinely extended-real (`∃ y, weaklyConvexBallReg y = ⊤`). -/
theorem not_geodesicallyConvex_zero_weaklyConvexBallReg [Nontrivial H] :
    ¬ TauCeti.GeodesicallyConvex 0 (weaklyConvexBallReg (H := H)) ∧
      ∃ y : H, weaklyConvexBallReg y = ⊤ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  refine ⟨fun hgc ↦ ?_, ⟨((2 : ℝ) / ‖v‖) • v, ?_⟩⟩
  · have hepi := (TauCeti.geodesicallyConvex_iff_convex_epigraph_sub
      isProper_weaklyConvexBallReg.ne_bot).1 hgc
    set u : H := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hu_mem : u ∈ Metric.closedBall (0 : H) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hu_norm]
    have h0_epi : ((0 : H), (0 : ℝ)) ∈
        {p : H × ℝ | weaklyConvexBallReg p.1 - ((0 / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
      rw [mem_ofPred_eq, weaklyConvexBallReg_of_mem (Metric.mem_closedBall_self zero_le_one)]
      simp
    have hu_epi : (u, (-1 / 2 : ℝ)) ∈
        {p : H × ℝ | weaklyConvexBallReg p.1 - ((0 / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
      rw [mem_ofPred_eq, weaklyConvexBallReg_of_mem hu_mem, hu_norm]
      simp
    have hmid := hepi h0_epi hu_epi (a := 1 / 2) (b := 1 / 2) (by positivity) (by positivity)
      (by norm_num)
    have hmid_ball : (1 / 2 : ℝ) • u ∈ Metric.closedBall (0 : H) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        hu_norm]
      norm_num
    change weaklyConvexBallReg ((1 / 2 : ℝ) • (0 : H) + (1 / 2 : ℝ) • u) -
      ((0 / 2 * ‖(1 / 2 : ℝ) • (0 : H) + (1 / 2 : ℝ) • u‖ ^ 2 : ℝ) : EReal) ≤
        (((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (-1 / 2) : ℝ) : EReal) at hmid
    rw [smul_zero, zero_add, zero_div, zero_mul, EReal.coe_zero, sub_zero,
      weaklyConvexBallReg_of_mem hmid_ball, EReal.coe_le_coe_iff, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), hu_norm, mul_one] at hmid
    norm_num at hmid
  · refine weaklyConvexBallReg_of_notMem fun hmem ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (div_nonneg zero_le_two hv_pos.le), div_mul_cancel₀ _ hv_pos.ne'] at hmem
    linarith

/-- Joint intended-domain non-vacuity witness on any nontrivial real Hilbert space:
`quadSmoothLoss` (`μ_g = L_g = 2`) and `weaklyConvexBallReg` (`μ_h = -1`, genuinely nonconvex and
extended-real) satisfy every standing regularity assumption and yield a weak discrete gradient
`compositeWdg quadSmoothLoss weaklyConvexBallReg` with `0 ∈ ∂(g + h)(0)`. -/
theorem nontrivial_weakly_convex_compositeWdg_witness [CompleteSpace H] [Nontrivial H] :
    Differentiable ℝ (quadSmoothLoss (H := H)) ∧
      StrongConvexOn Set.univ 2 (quadSmoothLoss (H := H)) ∧
      (∀ x y : H, ‖∇ (quadSmoothLoss (H := H)) x - ∇ (quadSmoothLoss (H := H)) y‖ ≤
        2 * ‖x - y‖) ∧
      TauCeti.IsProper (weaklyConvexBallReg (H := H)) ∧
      LowerSemicontinuous (weaklyConvexBallReg (H := H)) ∧
      TauCeti.GeodesicallyConvex (-1) (weaklyConvexBallReg (H := H)) ∧
      ¬ TauCeti.GeodesicallyConvex 0 (weaklyConvexBallReg (H := H)) ∧
      IsWeakDiscreteGradient
        (TauCeti.erealCompositeObj (quadSmoothLoss (H := H)) (weaklyConvexBallReg (H := H)))
        2 2 (-1) (compositeWdg (quadSmoothLoss (H := H)) (weaklyConvexBallReg (H := H))) ∧
      (0 : H) ∈ VariationalAnalysis.innerFrechetSubdiff
        (TauCeti.erealCompositeObj (quadSmoothLoss (H := H)) (weaklyConvexBallReg (H := H))) 0 := by
  have hgrad : ∀ x : H, HasGradientAt (quadSmoothLoss (H := H)) ((2 : ℝ) • x) x := fun x ↦ by
    have hfd : HasFDerivAt (quadSmoothLoss (H := H))
        (InnerProductSpace.toDual ℝ H ((2 : ℝ) • x)) x := by
      rw [toDual_eq_innerSL]
      have h := hasFDerivAt_mul_half_norm_sq 2 x
      have hfun : (fun z : H ↦ (2 : ℝ) / 2 * ‖z‖ ^ 2) = quadSmoothLoss := by
        ext z
        rw [quadSmoothLoss_def]
        ring
      rwa [hfun] at h
    exact hfd
  have hg_diff : Differentiable ℝ (quadSmoothLoss (H := H)) :=
    fun x ↦ (hgrad x).differentiableAt
  have hg_conv : StrongConvexOn Set.univ 2 (quadSmoothLoss (H := H)) := by
    rw [strongConvexOn_iff_convex]
    have h0 : (fun x : H ↦ quadSmoothLoss x - 2 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x
      rw [quadSmoothLoss_def]
      ring
    rw [h0]
    exact convexOn_const 0 convex_univ
  have hg_lip : ∀ x y : H,
      ‖∇ (quadSmoothLoss (H := H)) x - ∇ (quadSmoothLoss (H := H)) y‖ ≤ 2 * ‖x - y‖ := by
    intro x y
    rw [(hgrad x).gradient, (hgrad y).gradient, ← smul_sub, norm_smul,
      Real.norm_of_nonneg zero_le_two]
  have hwdg : IsWeakDiscreteGradient
      (TauCeti.erealCompositeObj (quadSmoothLoss (H := H)) (weaklyConvexBallReg (H := H)))
      2 2 (-1) (compositeWdg (quadSmoothLoss (H := H)) (weaklyConvexBallReg (H := H))) :=
    isWeakDiscreteGradient_compositeWdg_of_nontrivial hg_diff hg_conv hg_lip
      isProper_weaklyConvexBallReg geodesicallyConvex_weaklyConvexBallReg (by norm_num)
  have hmin : (0 : H) ∈ VariationalAnalysis.innerFrechetSubdiff
      (TauCeti.erealCompositeObj (quadSmoothLoss (H := H)) (weaklyConvexBallReg (H := H))) 0 := by
    have hf_proper := isProper_erealCompositeObj (quadSmoothLoss (H := H))
      isProper_weaklyConvexBallReg
    have hf_gc := geodesicallyConvex_erealCompositeObj hg_conv
      isProper_weaklyConvexBallReg.ne_bot geodesicallyConvex_weaklyConvexBallReg
    refine (zero_mem_innerFrechetSubdiff_iff_isMinOn hf_proper (by norm_num) hf_gc).2
      (isMinOn_univ_iff.2 fun y ↦ ?_)
    have hf0 : TauCeti.erealCompositeObj (quadSmoothLoss (H := H))
        (weaklyConvexBallReg (H := H)) 0 = 0 := by
      rw [TauCeti.erealCompositeObj_def, quadSmoothLoss_zero,
        weaklyConvexBallReg_of_mem (Metric.mem_closedBall_self zero_le_one)]
      simp
    rw [hf0]
    by_cases hy : y ∈ Metric.closedBall (0 : H) 1
    · rw [TauCeti.erealCompositeObj_def, quadSmoothLoss_def, weaklyConvexBallReg_of_mem hy,
        ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg ‖y‖]
    · rw [TauCeti.erealCompositeObj_def, weaklyConvexBallReg_of_notMem hy, EReal.coe_add_top]
      exact le_top
  exact ⟨hg_diff, hg_conv, hg_lip, isProper_weaklyConvexBallReg,
    lowerSemicontinuous_weaklyConvexBallReg, geodesicallyConvex_weaklyConvexBallReg,
    not_geodesicallyConvex_zero_weaklyConvexBallReg.1, hwdg, hmin⟩

end Benchmark

end Papers.arxiv_2509_09295

end

end
