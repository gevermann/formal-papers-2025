module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endrit Dosti, Sergiy A. Vorobyov,
   Themistoklis Charalambous, "Estimating Sequences with Memory for Minimizing Convex Non-smooth
   Composite Functions", arXiv:2510.02965, https://arxiv.org/abs/2510.02965. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Preliminaries for Composite Convex Non-smooth Minimization

This module formalizes the composite optimization setup and preliminary bounds from Section II of
Dosti, Vorobyov, and Charalambous (`arXiv:2510.02965`) on finite-dimensional Euclidean spaces
`EuclideanSpace ℝ (Fin n)` in Lean with standard Lean axioms.

Given a smooth convex component `f : EuclideanSpace ℝ (Fin n) → ℝ` and a convex nonsmooth
regularizer `g : EuclideanSpace ℝ (Fin n) → ℝ` weighted by `τ`, we formalize the composite
objective `F(x) = f(x) + τ g(x)`, its proximal operator via `TauCeti.proximalMap`, the strong
convexity transfer between `g` and `f`, the quadratic-composite majorizer `m_L(y; x)` together with
the composite gradient mapping `T_L(y)` (`TauCeti.proxGradStep`) and reduced composite gradient
`r_L(y)`, the tight composite lower bound, the initial suboptimality gap analysis (including a
nonsmooth counterexample to the unstepped inequality and repaired composite pre-step and smooth
bounds), and the first-order affine search subspace `𝒬`.

## Main declarations

* `Papers.«arxiv-2510.02965».compositeObjective`, `convexOn_compositeObjective`,
  `strongConvexOn_compositeObjective`, `continuous_of_convexOn_univ`, `isProper_ereal_coe`,
  `lowerSemicontinuous_ereal_coe_of_convexOn`, `convex_epigraph_ereal_coe_of_convexOn`: composite
  objective `f x + τ * g x` and finite-dimensional regularity of convex real-valued regularizers.
* `Papers.«arxiv-2510.02965».proxObjective`, `proxMap`, `isMinOn_proxObjective_proxMap`,
  `eq_proxMap_iff_isMinOn`, `existsUnique_isMinOn_proxObjective`,
  `sub_proxMap_mem_subdifferential`: Euclidean proximal objective, proximal operator, unique
  minimization, and subdifferential optimality.
* `Papers.«arxiv-2510.02965».transferredSmooth`, `transferredGrad`, `transferredNonsmooth`,
  `compositeObjective_transferred`, `hasFDerivAt_transferredSmooth`,
  `hasLipschitzGrad_transferredSmooth`, `strongConvexOn_transferredSmooth`,
  `convexOn_transferredNonsmooth`: strong convexity transfer preserving `F(x)` while shifting
  curvature `τ * μ_g` from `g` into `f`.
* `Papers.«arxiv-2510.02965».compositeModel`, `compositeObjective_le_compositeModel`,
  `compositeGradMap`, `reducedCompositeGrad`, `compositeGradMap_eq_proxMap`,
  `isMinOn_compositeModel_compositeGradMap`, `eq_compositeGradMap_iff_isMinOn`,
  `existsUnique_isMinOn_compositeModel`, `exists_subgradient_compositeGradMap`,
  `sub_mem_subdifferential_mul_compositeGradMap`: quadratic-composite majorization, composite
  gradient mapping, reduced composite gradient, and subdifferential optimality conditions.
* `Papers.«arxiv-2510.02965».compositeObjective_ge_of_model_le`,
  `compositeObjective_ge_tight_lower_bound`: tight quadratic-linear composite lower bounds under
  line-search model acceptance and global Lipschitz smoothness.
* `Papers.«arxiv-2510.02965».counterexample_initial_gap_nonsmooth`,
  `compositeObjective_compositeGradMap_sub_le_of_model_le`,
  `compositeObjective_compositeGradMap_sub_le_half_of_model_le`,
  `compositeObjective_compositeGradMap_sub_le`,
  `compositeObjective_compositeGradMap_sub_le_half`,
  `compositeObjective_sub_le_of_hasLipschitzGrad`: nonsmooth counterexample to the raw initial gap
  bound `F(x₀) - F(x*) ≤ L₀ / 2 ‖x₀ - x*‖²` and repaired pre-step and smooth composite bounds.
* `Papers.«arxiv-2510.02965».firstOrderSearchSet`, `mem_firstOrderSearchSet_iff`,
  `init_mem_firstOrderSearchSet`, `nonempty_firstOrderSearchSet`, `convex_firstOrderSearchSet`:
  first-order affine search set `x₀ + span {∇f(x_k)}`.

## Source correspondence

Read against Section II (`\label{prel}`, lines 113–213) of `SFGMCompositeObjective.tex`
(`arXiv:2510.02965`):

* `\eqref{opt_prob}` (lines 116–122): `compositeObjective`, `convexOn_compositeObjective`,
  `strongConvexOn_compositeObjective`, `continuous_of_convexOn_univ`.
* `\eqref{prox_g}` (lines 123–130): `proxObjective`, `proxMap`, `isMinOn_proxObjective_proxMap`,
  `eq_proxMap_iff_isMinOn`, `existsUnique_isMinOn_proxObjective`,
  `sub_proxMap_mem_subdifferential`.
* `\eqref{FFF}` (lines 132–138): `transferredSmooth`, `transferredGrad`, `transferredNonsmooth`,
  `compositeObjective_transferred`, `hasLipschitzGrad_transferredSmooth`,
  `strongConvexOn_transferredSmooth`, `convexOn_transferredNonsmooth`.
* `\eqref{m_l}`–`\eqref{reduced_grad}` (lines 139–181): `compositeModel`,
  `compositeObjective_le_compositeModel`, `compositeGradMap`, `reducedCompositeGrad`,
  `compositeGradMap_eq_proxMap`, `isMinOn_compositeModel_compositeGradMap`,
  `eq_compositeGradMap_iff_isMinOn`, `existsUnique_isMinOn_compositeModel`,
  `exists_subgradient_compositeGradMap`, `sub_mem_subdifferential_mul_compositeGradMap`,
  `mem_subdifferential_compositeGradMap`.
* Theorem 1 (`\label{thm2}`, `\eqref{13}`, lines 184–193): `compositeObjective_ge_of_model_le`,
  `compositeObjective_ge_tight_lower_bound`.
* Theorem 2 (`\eqref{ll}`, lines 196–205): `counterexample_initial_gap_nonsmooth`,
  `compositeObjective_compositeGradMap_sub_le_of_model_le`,
  `compositeObjective_compositeGradMap_sub_le_half_of_model_le`,
  `compositeObjective_compositeGradMap_sub_le`,
  `compositeObjective_compositeGradMap_sub_le_half`,
  `compositeObjective_sub_le_of_hasLipschitzGrad`.
* `\eqref{defQ}` (lines 207–212): `firstOrderSearchSet`, `mem_firstOrderSearchSet_iff`,
  `init_mem_firstOrderSearchSet`, `nonempty_firstOrderSearchSet`, `convex_firstOrderSearchSet`.
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_02965

/-! ### 1. Composite objective and regularity on finite-dimensional Euclidean space -/

/-- Composite objective function `F(x) = f(x) + τ g(x)` on `EuclideanSpace ℝ (Fin n)`. -/
def compositeObjective {n : ℕ} (f g : EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + τ * g x

/-- Definitional formula for `compositeObjective`. -/
theorem compositeObjective_def {n : ℕ} (f g : EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    compositeObjective f g τ x = f x + τ * g x := rfl

/-- When the regularization weight `τ` is zero, `compositeObjective f g 0 x` reduces to `f x`. -/
@[simp, grind =]
theorem compositeObjective_zero_tau {n : ℕ} (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    compositeObjective f g 0 x = f x := by
  simp [compositeObjective_def]

/-- With zero nonsmooth term `g = 0`, `compositeObjective f 0 τ x` reduces to `f x`. -/
@[simp, grind =]
theorem compositeObjective_zero_right {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    compositeObjective f 0 τ x = f x := by
  simp [compositeObjective_def]

/-- With zero smooth term `f = 0`, `compositeObjective 0 g τ x` reduces to `τ * g x`. -/
@[simp, grind =]
theorem compositeObjective_zero_left {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    compositeObjective 0 g τ x = τ * g x := by
  simp [compositeObjective_def]

/-- Convexity of `compositeObjective f g τ` on `Set.univ` for convex `f`, convex `g`, and
`0 ≤ τ`. -/
theorem convexOn_compositeObjective {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} {τ : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) (hτ : 0 ≤ τ) :
    ConvexOn ℝ Set.univ (compositeObjective f g τ) :=
  hf.add (hg.smul hτ)

/-- Strong convexity of `compositeObjective f g τ` with parameter `μ_f + τ * μ_g` when `f` is
`μ_f`-strongly convex, `g` is `μ_g`-strongly convex, and `0 ≤ τ`. -/
theorem strongConvexOn_compositeObjective {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ_f μ_g τ : ℝ} (hf : StrongConvexOn Set.univ μ_f f) (hg : StrongConvexOn Set.univ μ_g g)
    (hτ : 0 ≤ τ) :
    StrongConvexOn Set.univ (μ_f + τ * μ_g) (compositeObjective f g τ) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hfx := hf.2 hx hy ha hb hab
  have hgx := mul_le_mul_of_nonneg_left (hg.2 hx hy ha hb hab) hτ
  simp only [compositeObjective_def, smul_eq_mul] at hfx hgx ⊢
  linarith

/-- Every real-valued function convex on all of `EuclideanSpace ℝ (Fin n)` is globally
continuous. -/
theorem continuous_of_convexOn_univ {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ConvexOn ℝ Set.univ g) : Continuous g := by
  rw [← continuousOn_univ, ← interior_univ]
  exact hg.continuousOn_interior

/-- Coercing a real-valued function on `EuclideanSpace ℝ (Fin n)` to `EReal` yields a proper
extended-real functional. -/
theorem isProper_ereal_coe {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    TauCeti.IsProper (fun z : EuclideanSpace ℝ (Fin n) ↦ (g z : EReal)) :=
  TauCeti.isProper_coe g

/-- Coercing a globally convex real-valued function on `EuclideanSpace ℝ (Fin n)` to `EReal`
yields a lower semicontinuous functional. -/
theorem lowerSemicontinuous_ereal_coe_of_convexOn {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ConvexOn ℝ Set.univ g) :
    LowerSemicontinuous (fun z : EuclideanSpace ℝ (Fin n) ↦ (g z : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_of_convexOn_univ hg)).lowerSemicontinuous

/-- Coercing a globally convex real-valued function on `EuclideanSpace ℝ (Fin n)` to `EReal`
yields a functional with convex real epigraph. -/
theorem convex_epigraph_ereal_coe_of_convexOn {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ConvexOn ℝ Set.univ g) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | (g p.1 : EReal) ≤ p.2} := by
  have h := (TauCeti.convexOn_iff_convex_epigraph_ite
    (Ω := (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) (u := g)).mp hg
  simpa only [Set.mem_univ, ↓reduceIte] using h

/-! ### 2. Proximal operator on finite-dimensional Euclidean space -/

/-- Penalized proximal objective `z ↦ g z + 1 / (2 * τ) * ‖z - x‖ ^ 2`. -/
def proxObjective {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  g z + 1 / (2 * τ) * ‖z - x‖ ^ 2

/-- Definitional formula for `proxObjective`. -/
theorem proxObjective_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) :
    proxObjective g τ x z = g z + 1 / (2 * τ) * ‖z - x‖ ^ 2 := rfl

/-- Euclidean proximal map `prox_{τ g}(x)` defined via `TauCeti.proximalMap`. -/
def proxMap {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  TauCeti.proximalMap (fun z ↦ (g z : EReal)) τ.toNNReal x

/-- Definitional formula for `proxMap`. -/
theorem proxMap_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    proxMap g τ x = TauCeti.proximalMap (fun z ↦ (g z : EReal)) τ.toNNReal x := rfl

private lemma mem_resolvent_coe_iff_isMinOn_proxObjective {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (x z : EuclideanSpace ℝ (Fin n)) :
    z ∈ TauCeti.moreauYosidaResolvent (fun w ↦ (g w : EReal)) τ.toNNReal x ↔
      IsMinOn (proxObjective g τ x) Set.univ z := by
  have hτ_nn : (0 : ℝ≥0) < τ.toNNReal := Real.toNNReal_pos.2 hτ
  have hcoe : (τ.toNNReal : ℝ) = τ := Real.coe_toNNReal τ hτ.le
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun w ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_nn,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_nn, hcoe,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, dist_eq_norm, dist_eq_norm,
    norm_sub_rev x z, norm_sub_rev x w, proxObjective_def, proxObjective_def]
  ring_nf

/-- For convex `g` and `0 < τ`, `proxMap g τ x` globally minimizes `proxObjective g τ x`. -/
theorem isMinOn_proxObjective_proxMap {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {τ : ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (proxObjective g τ x) Set.univ (proxMap g τ x) := by
  rw [proxMap_def, ← mem_resolvent_coe_iff_isMinOn_proxObjective g hτ]
  exact TauCeti.proximalMap_mem_moreauYosidaResolvent (isProper_ereal_coe g)
    (convex_epigraph_ereal_coe_of_convexOn hg) (lowerSemicontinuous_ereal_coe_of_convexOn hg)
    (Real.toNNReal_pos.2 hτ) x

/-- Characterization of `proxMap g τ x` as the unique global minimizer of `proxObjective g τ x`. -/
theorem eq_proxMap_iff_isMinOn {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {τ : ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hτ : 0 < τ) (x z : EuclideanSpace ℝ (Fin n)) :
    z = proxMap g τ x ↔ IsMinOn (proxObjective g τ x) Set.univ z := by
  rw [proxMap_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_ereal_coe g)
    (convex_epigraph_ereal_coe_of_convexOn hg) (lowerSemicontinuous_ereal_coe_of_convexOn hg)
    (Real.toNNReal_pos.2 hτ), mem_resolvent_coe_iff_isMinOn_proxObjective g hτ]

/-- Existence and uniqueness of the global minimizer of `proxObjective g τ x` for convex `g` and
`0 < τ`. -/
theorem existsUnique_isMinOn_proxObjective {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {τ : ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin n)) :
    ∃! z : EuclideanSpace ℝ (Fin n), IsMinOn (proxObjective g τ x) Set.univ z :=
  ⟨proxMap g τ x, isMinOn_proxObjective_proxMap hg hτ x,
    fun _ hz ↦ (eq_proxMap_iff_isMinOn hg hτ x _).2 hz⟩

/-- Subdifferential optimality of `proxMap`: `(τ⁻¹) • (x - proxMap g τ x)` belongs to the convex
subdifferential of `g` at `proxMap g τ x`. -/
theorem sub_proxMap_mem_subdifferential {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {τ : ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin n)) :
    τ⁻¹ • (x - proxMap g τ x) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (g z : EReal)) (proxMap g τ x) := by
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential (isProper_ereal_coe g)
    (convex_epigraph_ereal_coe_of_convexOn hg) (lowerSemicontinuous_ereal_coe_of_convexOn hg)
    (Real.toNNReal_pos.2 hτ) x
  rwa [Real.coe_toNNReal τ hτ.le, ← proxMap_def] at hsub

/-! ### 3. Strong convexity transfer -/

/-- Smooth component after strong convexity transfer:
`f̂(x) = f(x) + (τ * μ_g / 2) * ‖x - x₀‖ ^ 2`. -/
def transferredSmooth {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (τ μ_g : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + τ * μ_g / 2 * ‖x - x₀‖ ^ 2

/-- Definitional formula for `transferredSmooth`. -/
theorem transferredSmooth_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (τ μ_g : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    transferredSmooth f τ μ_g x₀ x = f x + τ * μ_g / 2 * ‖x - x₀‖ ^ 2 := rfl

/-- Gradient field of `transferredSmooth`: `∇f̂(x) = ∇f(x) + (τ * μ_g) • (x - x₀)`. -/
def transferredGrad {n : ℕ} (grad_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ μ_g : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  grad_f x + (τ * μ_g) • (x - x₀)

/-- Definitional formula for `transferredGrad`. -/
theorem transferredGrad_def {n : ℕ} (grad_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ μ_g : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    transferredGrad grad_f τ μ_g x₀ x = grad_f x + (τ * μ_g) • (x - x₀) := rfl

/-- Nonsmooth regularizer after strong convexity transfer:
`ĝ(x) = g(x) - (μ_g / 2) * ‖x - x₀‖ ^ 2`. -/
def transferredNonsmooth {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (μ_g : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  g x - μ_g / 2 * ‖x - x₀‖ ^ 2

/-- Definitional formula for `transferredNonsmooth`. -/
theorem transferredNonsmooth_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (μ_g : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    transferredNonsmooth g μ_g x₀ x = g x - μ_g / 2 * ‖x - x₀‖ ^ 2 := rfl

/-- Strong convexity transfer preserves the composite objective value `F(x)` identically. -/
@[simp, grind =]
theorem compositeObjective_transferred {n : ℕ} (f g : EuclideanSpace ℝ (Fin n) → ℝ) (τ μ_g : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    compositeObjective (transferredSmooth f τ μ_g x₀) (transferredNonsmooth g μ_g x₀) τ x =
      compositeObjective f g τ x := by
  simp only [compositeObjective_def, transferredSmooth_def, transferredNonsmooth_def]
  ring

private lemma hasFDerivAt_half_mul_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (x₀ x : E) :
    HasFDerivAt (fun y : E ↦ c / 2 * ‖y - x₀‖ ^ 2) (innerSL ℝ (c • (x - x₀))) x := by
  have hshift : HasFDerivAt (fun y : E ↦ y - x₀) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hcomp : HasFDerivAt ((fun z : E ↦ ‖z‖ ^ 2) ∘ fun y : E ↦ y - x₀)
      ((2 • innerSL ℝ (x - x₀)).comp (ContinuousLinearMap.id ℝ E)) x :=
    ((hasStrictFDerivAt_norm_sq (x - x₀)).hasFDerivAt).comp x hshift
  have hsq : HasFDerivAt (fun y : E ↦ ‖y - x₀‖ ^ 2) (2 • innerSL ℝ (x - x₀)) x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp
  have hmul : HasFDerivAt (fun y : E ↦ (c / 2) • ‖y - x₀‖ ^ 2)
      ((c / 2) • (2 • innerSL ℝ (x - x₀))) x := hsq.const_smul (c / 2)
  have hmul' : HasFDerivAt (fun y : E ↦ c / 2 * ‖y - x₀‖ ^ 2)
      ((c / 2) • (2 • innerSL ℝ (x - x₀))) x := by
    simpa only [smul_eq_mul] using hmul
  refine hmul'.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left,
    nsmul_eq_mul, smul_eq_mul]
  ring

/-- Fréchet derivative of `transferredSmooth` at `x` is given by `transferredGrad`. -/
theorem hasFDerivAt_transferredSmooth {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (τ μ_g : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n))
    (hf : HasFDerivAt f (innerSL ℝ (grad_f x)) x) :
    HasFDerivAt (transferredSmooth f τ μ_g x₀)
      (innerSL ℝ (transferredGrad grad_f τ μ_g x₀ x)) x := by
  have hquad := hasFDerivAt_half_mul_norm_sub_sq (τ * μ_g) x₀ x
  refine (hf.add hquad).congr_fderiv ?_
  ext v
  simp [transferredGrad_def]

/-- If `f` is `L_f`-smooth with gradient `grad_f` and `0 ≤ τ`, `0 ≤ μ_g`, then
`transferredSmooth f τ μ_g x₀` is `(L_f + τ * μ_g)`-smooth with gradient `transferredGrad`. -/
theorem hasLipschitzGrad_transferredSmooth {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L_f τ μ_g : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hτ : 0 ≤ τ) (hμ_g : 0 ≤ μ_g)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    TauCeti.HasLipschitzGrad (L_f + τ * μ_g)
      (transferredSmooth f τ μ_g x₀) (transferredGrad grad_f τ μ_g x₀) := by
  have hτμ : 0 ≤ τ * μ_g := mul_nonneg hτ hμ_g
  refine ⟨add_nonneg hf.nonneg hτμ,
    fun x ↦ hasFDerivAt_transferredSmooth τ μ_g x₀ x (hf.hasFDerivAt x), fun x y ↦ ?_⟩
  have hdiff : transferredGrad grad_f τ μ_g x₀ x - transferredGrad grad_f τ μ_g x₀ y =
      (grad_f x - grad_f y) + (τ * μ_g) • (x - y) := by
    simp only [transferredGrad_def]
    module
  rw [hdiff]
  calc ‖(grad_f x - grad_f y) + (τ * μ_g) • (x - y)‖
      ≤ ‖grad_f x - grad_f y‖ + ‖(τ * μ_g) • (x - y)‖ := norm_add_le _ _
    _ ≤ L_f * ‖x - y‖ + (τ * μ_g) * ‖x - y‖ := by
        gcongr
        · exact hf.lipschitz x y
        · rw [norm_smul, Real.norm_of_nonneg hτμ]
    _ = (L_f + τ * μ_g) * ‖x - y‖ := by ring

private lemma convex_combo_norm_sub_sq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y x₀ : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * ‖x - x₀‖ ^ 2 + b * ‖y - x₀‖ ^ 2 - ‖(a • x + b • y) - x₀‖ ^ 2 =
      a * b * ‖x - y‖ ^ 2 := by
  set u := x - x₀
  set v := y - x₀
  have hshift : (a • x + b • y) - x₀ = a • u + b • v := by
    dsimp only [u, v]
    calc (a • x + b • y) - x₀
        = (a • x + b • y) - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by module
  have hxy : x - y = u - v := by dsimp only [u, v]; abel
  rw [hshift, hxy, norm_add_sq_real (a • u) (b • v), norm_sub_sq_real u v,
    norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, mul_pow, mul_pow]
  have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
  rw [ha_eq]
  ring

/-- If `f` is `μ_f`-strongly convex on `Set.univ`, then `transferredSmooth f τ μ_g x₀` is
`(μ_f + τ * μ_g)`-strongly convex on `Set.univ` (for any real parameters `μ_f`, `τ`, `μ_g`). -/
theorem strongConvexOn_transferredSmooth {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ_f τ μ_g : ℝ} (hf : StrongConvexOn Set.univ μ_f f) (x₀ : EuclideanSpace ℝ (Fin n)) :
    StrongConvexOn Set.univ (μ_f + τ * μ_g) (transferredSmooth f τ μ_g x₀) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hfx := hf.2 hx hy ha hb hab
  have hid := convex_combo_norm_sub_sq x y x₀ ha hb hab
  simp only [transferredSmooth_def, smul_eq_mul] at hfx ⊢
  have hquad : τ * μ_g / 2 * ‖(a • x + b • y) - x₀‖ ^ 2 =
      a * (τ * μ_g / 2 * ‖x - x₀‖ ^ 2) + b * (τ * μ_g / 2 * ‖y - x₀‖ ^ 2) -
        a * b * (τ * μ_g / 2 * ‖x - y‖ ^ 2) := by
    linarith [congrArg (fun t ↦ τ * μ_g / 2 * t) hid]
  linarith

/-- If `g` is `μ_g`-strongly convex on `Set.univ`, then `transferredNonsmooth g μ_g x₀` is convex
on `Set.univ`. -/
theorem convexOn_transferredNonsmooth {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ_g : ℝ}
    (hg : StrongConvexOn Set.univ μ_g g) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (transferredNonsmooth g μ_g x₀) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hgx := hg.2 hx hy ha hb hab
  have hid := convex_combo_norm_sub_sq x y x₀ ha hb hab
  simp only [transferredNonsmooth_def, smul_eq_mul] at hgx ⊢
  have hquad : μ_g / 2 * ‖(a • x + b • y) - x₀‖ ^ 2 =
      a * (μ_g / 2 * ‖x - x₀‖ ^ 2) + b * (μ_g / 2 * ‖y - x₀‖ ^ 2) -
        a * b * (μ_g / 2 * ‖x - y‖ ^ 2) := by
    linarith [congrArg (fun t ↦ μ_g / 2 * t) hid]
  linarith

/-! ### 4. Quadratic-composite model, composite gradient mapping, and reduced composite gradient -/

/-- Quadratic-composite model `m_L(y; x) = f̂(y) + ⟪∇f̂(y), x - y⟫ + (L / 2) ‖x - y‖² + τ ĝ(x)`. -/
def compositeModel {n : ℕ} (fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (τ L : ℝ)
    (y x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fHat y + ⟪grad_fHat y, x - y⟫ + L / 2 * ‖x - y‖ ^ 2 + τ * gHat x

/-- Definitional formula for `compositeModel`. -/
theorem compositeModel_def {n : ℕ} (fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (τ L : ℝ)
    (y x : EuclideanSpace ℝ (Fin n)) :
    compositeModel fHat gHat grad_fHat τ L y x =
      fHat y + ⟪grad_fHat y, x - y⟫ + L / 2 * ‖x - y‖ ^ 2 + τ * gHat x := rfl

/-- Evaluating `compositeModel` at `x = y` recovers `compositeObjective fHat gHat τ y`. -/
@[simp, grind =]
theorem compositeModel_self {n : ℕ} (fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (τ L : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    compositeModel fHat gHat grad_fHat τ L y y = compositeObjective fHat gHat τ y := by
  simp [compositeModel_def, compositeObjective_def]

/-- Global majorization `F(x) ≤ m_L(y; x)` whenever `fHat` is `L_fHat`-smooth and `L_fHat ≤ L`. -/
theorem compositeObjective_le_compositeModel {n : ℕ}
    {fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L_fHat τ L : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat fHat grad_fHat) (hL : L_fHat ≤ L)
    (x y : EuclideanSpace ℝ (Fin n)) :
    compositeObjective fHat gHat τ x ≤ compositeModel fHat gHat grad_fHat τ L y x := by
  have hup := (hf.mono hL).apply_le_add_inner_add_div_norm_sq y x
  simp only [compositeObjective_def, compositeModel_def]
  linarith

/-- Composite gradient mapping `T_L(y) = argmin_x m_L(y; x)` implemented via
`TauCeti.proxGradStep`. -/
def compositeGradMap {n : ℕ}
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gHat : EuclideanSpace ℝ (Fin n) → ℝ) (τ L : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  TauCeti.proxGradStep grad_fHat (fun z ↦ ((τ * gHat z : ℝ) : EReal)) (1 / L).toNNReal y

/-- Definitional formula for `compositeGradMap`. -/
theorem compositeGradMap_def {n : ℕ}
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gHat : EuclideanSpace ℝ (Fin n) → ℝ) (τ L : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    compositeGradMap grad_fHat gHat τ L y =
      TauCeti.proxGradStep grad_fHat (fun z ↦ ((τ * gHat z : ℝ) : EReal)) (1 / L).toNNReal y := rfl

/-- Reduced composite gradient `r_L(y) = L • (y - T_L(y))`. -/
def reducedCompositeGrad {n : ℕ}
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gHat : EuclideanSpace ℝ (Fin n) → ℝ) (τ L : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  L • (y - compositeGradMap grad_fHat gHat τ L y)

/-- Definitional formula for `reducedCompositeGrad`. -/
theorem reducedCompositeGrad_def {n : ℕ}
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gHat : EuclideanSpace ℝ (Fin n) → ℝ) (τ L : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    reducedCompositeGrad grad_fHat gHat τ L y =
      L • (y - compositeGradMap grad_fHat gHat τ L y) := rfl

/-- Connection between `reducedCompositeGrad` and `TauCeti.gradMapping` for `0 < L`. -/
theorem reducedCompositeGrad_eq_gradMapping {n : ℕ}
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gHat : EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℝ) {L : ℝ} (hL : 0 < L)
    (y : EuclideanSpace ℝ (Fin n)) :
    reducedCompositeGrad grad_fHat gHat τ L y =
      TauCeti.gradMapping grad_fHat (fun z ↦ ((τ * gHat z : ℝ) : EReal)) (1 / L).toNNReal y := by
  have hγ : (0 : ℝ≥0) < (1 / L).toNNReal := Real.toNNReal_pos.2 (one_div_pos.2 hL)
  have hinv : ((((1 / L).toNNReal : ℝ))⁻¹) = L := by
    rw [Real.coe_toNNReal (1 / L) (one_div_nonneg.2 hL.le), one_div, inv_inv]
  rw [TauCeti.gradMapping_of_pos _ _ hγ, ← compositeGradMap_def, hinv, ← reducedCompositeGrad_def]

private lemma compositeModel_eq_const_add_penalized {n : ℕ}
    (fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (τ : ℝ) {L : ℝ}
    (hL : 0 < L) (y x : EuclideanSpace ℝ (Fin n)) :
    compositeModel fHat gHat grad_fHat τ L y x =
      (fHat y - 1 / (2 * L) * ‖grad_fHat y‖ ^ 2) +
        (τ * gHat x + L / 2 * ‖x - (y - (1 / L) • grad_fHat y)‖ ^ 2) := by
  have hL_ne : L ≠ 0 := hL.ne'
  have hsub : x - (y - (1 / L) • grad_fHat y) = (x - y) + (1 / L) • grad_fHat y := by abel
  rw [compositeModel_def, hsub, norm_add_sq_real, real_inner_smul_right,
    real_inner_comm (x - y) (grad_fHat y), norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hL.le),
    mul_pow]
  field_simp
  ring

private lemma mem_resolvent_scaled_iff_isMinOn_compositeModel {n : ℕ}
    (fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (τ : ℝ) {L : ℝ}
    (hL : 0 < L) (y z : EuclideanSpace ℝ (Fin n)) :
    z ∈ TauCeti.moreauYosidaResolvent (fun w ↦ ((τ * gHat w : ℝ) : EReal)) (1 / L).toNNReal
        (y - (1 / L) • grad_fHat y) ↔
      IsMinOn (compositeModel fHat gHat grad_fHat τ L y) Set.univ z := by
  have hγ : (0 : ℝ≥0) < (1 / L).toNNReal := Real.toNNReal_pos.2 (one_div_pos.2 hL)
  have hcoe : ((1 / L).toNNReal : ℝ) = 1 / L := Real.coe_toNNReal (1 / L) (one_div_nonneg.2 hL.le)
  have hL_ne : L ≠ 0 := hL.ne'
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun x ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, hcoe,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, dist_eq_norm, dist_eq_norm,
    norm_sub_rev (y - (1 / L) • grad_fHat y) z, norm_sub_rev (y - (1 / L) • grad_fHat y) x,
    compositeModel_eq_const_add_penalized fHat gHat grad_fHat τ hL y z,
    compositeModel_eq_const_add_penalized fHat gHat grad_fHat τ hL y x]
  have hdiv1 : ‖z - (y - (1 / L) • grad_fHat y)‖ ^ 2 / (2 * (1 / L)) =
      L / 2 * ‖z - (y - (1 / L) • grad_fHat y)‖ ^ 2 := by field_simp
  have hdiv2 : ‖x - (y - (1 / L) • grad_fHat y)‖ ^ 2 / (2 * (1 / L)) =
      L / 2 * ‖x - (y - (1 / L) • grad_fHat y)‖ ^ 2 := by field_simp
  rw [hdiv1, hdiv2]
  constructor <;> intro h <;> linarith

/-- For convex `gHat`, `0 ≤ τ`, and `0 < L`, `compositeGradMap grad_fHat gHat τ L y` globally
minimizes `compositeModel fHat gHat grad_fHat τ L y`. -/
theorem isMinOn_compositeModel_compositeGradMap {n : ℕ}
    (fHat : EuclideanSpace ℝ (Fin n) → ℝ) {gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {τ L : ℝ}
    (hg : ConvexOn ℝ Set.univ gHat) (hτ : 0 ≤ τ) (hL : 0 < L)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (compositeModel fHat gHat grad_fHat τ L y) Set.univ
      (compositeGradMap grad_fHat gHat τ L y) := by
  have hgτ : ConvexOn ℝ Set.univ (fun z ↦ τ * gHat z) := hg.smul hτ
  have hγ : (0 : ℝ≥0) < (1 / L).toNNReal := Real.toNNReal_pos.2 (one_div_pos.2 hL)
  rw [compositeGradMap_def, TauCeti.proxGradStep_def,
    Real.coe_toNNReal (1 / L) (one_div_nonneg.2 hL.le),
    ← mem_resolvent_scaled_iff_isMinOn_compositeModel fHat gHat grad_fHat τ hL]
  exact TauCeti.proximalMap_mem_moreauYosidaResolvent
    (isProper_ereal_coe (fun z ↦ τ * gHat z))
    (convex_epigraph_ereal_coe_of_convexOn hgτ)
    (lowerSemicontinuous_ereal_coe_of_convexOn hgτ) hγ
    (y - (1 / L) • grad_fHat y)

/-- Characterization of `compositeGradMap grad_fHat gHat τ L y` as the unique global minimizer of
`compositeModel fHat gHat grad_fHat τ L y`. -/
theorem eq_compositeGradMap_iff_isMinOn {n : ℕ}
    (fHat : EuclideanSpace ℝ (Fin n) → ℝ) {gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {τ L : ℝ}
    (hg : ConvexOn ℝ Set.univ gHat) (hτ : 0 ≤ τ) (hL : 0 < L)
    (y z : EuclideanSpace ℝ (Fin n)) :
    z = compositeGradMap grad_fHat gHat τ L y ↔
      IsMinOn (compositeModel fHat gHat grad_fHat τ L y) Set.univ z := by
  have hgτ : ConvexOn ℝ Set.univ (fun w ↦ τ * gHat w) := hg.smul hτ
  have hγ : (0 : ℝ≥0) < (1 / L).toNNReal := Real.toNNReal_pos.2 (one_div_pos.2 hL)
  rw [compositeGradMap_def, TauCeti.proxGradStep_def,
    TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
      (isProper_ereal_coe (fun w ↦ τ * gHat w))
      (convex_epigraph_ereal_coe_of_convexOn hgτ)
      (lowerSemicontinuous_ereal_coe_of_convexOn hgτ) hγ,
    Real.coe_toNNReal (1 / L) (one_div_nonneg.2 hL.le),
    mem_resolvent_scaled_iff_isMinOn_compositeModel fHat gHat grad_fHat τ hL]

/-- Existence and uniqueness of the global minimizer of `compositeModel` for convex `gHat`,
`0 ≤ τ`, and `0 < L`. -/
theorem existsUnique_isMinOn_compositeModel {n : ℕ}
    (fHat : EuclideanSpace ℝ (Fin n) → ℝ) {gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {τ L : ℝ}
    (hg : ConvexOn ℝ Set.univ gHat) (hτ : 0 ≤ τ) (hL : 0 < L)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∃! z : EuclideanSpace ℝ (Fin n),
      IsMinOn (compositeModel fHat gHat grad_fHat τ L y) Set.univ z :=
  ⟨compositeGradMap grad_fHat gHat τ L y,
    isMinOn_compositeModel_compositeGradMap fHat grad_fHat hg hτ hL y,
    fun _ hz ↦ (eq_compositeGradMap_iff_isMinOn fHat grad_fHat hg hτ hL y _).2 hz⟩

/-- For `0 < τ` and `0 < L`, `compositeGradMap` coincides with the Euclidean proximal step
`proxMap gHat (τ / L) (y - (1 / L) • grad_fHat y)`. -/
theorem compositeGradMap_eq_proxMap {n : ℕ}
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {gHat : EuclideanSpace ℝ (Fin n) → ℝ} {τ L : ℝ}
    (hg : ConvexOn ℝ Set.univ gHat) (hτ : 0 < τ) (hL : 0 < L)
    (y : EuclideanSpace ℝ (Fin n)) :
    compositeGradMap grad_fHat gHat τ L y =
      proxMap gHat (τ / L) (y - (1 / L) • grad_fHat y) := by
  have hτL : 0 < τ / L := div_pos hτ hL
  refine (eq_proxMap_iff_isMinOn hg hτL (y - (1 / L) • grad_fHat y) _).2 ?_
  rw [isMinOn_univ_iff]
  intro z
  have hmin := isMinOn_univ_iff.1
    (isMinOn_compositeModel_compositeGradMap (fun _ ↦ 0) grad_fHat hg hτ.le hL y) z
  rw [compositeModel_eq_const_add_penalized (fun _ ↦ 0) gHat grad_fHat τ hL y
      (compositeGradMap grad_fHat gHat τ L y),
    compositeModel_eq_const_add_penalized (fun _ ↦ 0) gHat grad_fHat τ hL y z] at hmin
  have hsub : τ * gHat (compositeGradMap grad_fHat gHat τ L y) +
        L / 2 * ‖compositeGradMap grad_fHat gHat τ L y - (y - (1 / L) • grad_fHat y)‖ ^ 2 ≤
      τ * gHat z + L / 2 * ‖z - (y - (1 / L) • grad_fHat y)‖ ^ 2 := by linarith
  have hdiv := div_le_div_of_nonneg_right hsub hτ.le
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hL_ne : L ≠ 0 := hL.ne'
  have hlhs : (τ * gHat (compositeGradMap grad_fHat gHat τ L y) +
        L / 2 * ‖compositeGradMap grad_fHat gHat τ L y - (y - (1 / L) • grad_fHat y)‖ ^ 2) / τ =
      proxObjective gHat (τ / L) (y - (1 / L) • grad_fHat y)
        (compositeGradMap grad_fHat gHat τ L y) := by
    rw [proxObjective_def]; field_simp
  have hrhs : (τ * gHat z + L / 2 * ‖z - (y - (1 / L) • grad_fHat y)‖ ^ 2) / τ =
      proxObjective gHat (τ / L) (y - (1 / L) • grad_fHat y) z := by
    rw [proxObjective_def]; field_simp
  rwa [hlhs, hrhs] at hdiv

/-- Subdifferential inclusion for the scaled nonsmooth component `τ * gHat` at `T_L(y)`: for all
`0 ≤ τ` and `0 < L`, `reducedCompositeGrad - grad_fHat y ∈ ∂(τ * gHat)(T_L(y))`. -/
theorem sub_mem_subdifferential_mul_compositeGradMap {n : ℕ}
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {gHat : EuclideanSpace ℝ (Fin n) → ℝ} {τ L : ℝ}
    (hg : ConvexOn ℝ Set.univ gHat) (hτ : 0 ≤ τ) (hL : 0 < L)
    (y : EuclideanSpace ℝ (Fin n)) :
    reducedCompositeGrad grad_fHat gHat τ L y - grad_fHat y ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ ((τ * gHat z : ℝ) : EReal)) (compositeGradMap grad_fHat gHat τ L y) := by
  have hgτ : ConvexOn ℝ Set.univ (fun z ↦ τ * gHat z) := hg.smul hτ
  have hγ : (0 : ℝ≥0) < (1 / L).toNNReal := Real.toNNReal_pos.2 (one_div_pos.2 hL)
  rw [reducedCompositeGrad_eq_gradMapping grad_fHat gHat τ hL y, compositeGradMap_def]
  exact TauCeti.gradMapping_sub_mem_subdifferential grad_fHat
    (isProper_ereal_coe (fun z ↦ τ * gHat z))
    (lowerSemicontinuous_ereal_coe_of_convexOn hgτ)
    (convex_epigraph_ereal_coe_of_convexOn hgτ) hγ y

/-- For `0 < τ` and `0 < L`, `(τ⁻¹) • (reducedCompositeGrad - grad_fHat y)` belongs to the
subdifferential of `gHat` at `compositeGradMap grad_fHat gHat τ L y`. -/
theorem mem_subdifferential_compositeGradMap {n : ℕ}
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {gHat : EuclideanSpace ℝ (Fin n) → ℝ} {τ L : ℝ}
    (hg : ConvexOn ℝ Set.univ gHat) (hτ : 0 < τ) (hL : 0 < L)
    (y : EuclideanSpace ℝ (Fin n)) :
    τ⁻¹ • (reducedCompositeGrad grad_fHat gHat τ L y - grad_fHat y) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (gHat z : EReal)) (compositeGradMap grad_fHat gHat τ L y) := by
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ (Fin n)))
    (fun z ↦ τ * gHat z)).1 (sub_mem_subdifferential_mul_compositeGradMap grad_fHat hg hτ.le hL y)
  refine (TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ (Fin n))) gHat).2
    fun x ↦ ?_
  have hx := hsub x
  simp only [innerₗ_apply_apply, real_inner_smul_right] at hx ⊢
  have hmul := div_le_div_of_nonneg_right hx hτ.le
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hlhs : (τ * gHat (compositeGradMap grad_fHat gHat τ L y) +
      ⟪x - compositeGradMap grad_fHat gHat τ L y,
        reducedCompositeGrad grad_fHat gHat τ L y - grad_fHat y⟫) / τ =
      gHat (compositeGradMap grad_fHat gHat τ L y) +
        τ⁻¹ * ⟪x - compositeGradMap grad_fHat gHat τ L y,
          reducedCompositeGrad grad_fHat gHat τ L y - grad_fHat y⟫ := by
    field_simp
  have hrhs : τ * gHat x / τ = gHat x := mul_div_cancel_left₀ _ hτ_ne
  rwa [hlhs, hrhs] at hmul

/-- Full first-order subgradient optimality characterization of `T_L(y)` and `r_L(y)`: for convex
`gHat`, `0 ≤ τ`, and `0 < L`, there exists a subgradient `s_L ∈ ∂gHat(T_L(y))` satisfying the
supporting hyperplane bound on `gHat`, the stationarity equation
`∇f̂(y) + L • (T_L(y) - y) + τ • s_L = 0`, the reduced composite gradient decomposition
`r_L(y) = ∇f̂(y) + τ • s_L`, and the variational inequality. -/
theorem exists_subgradient_compositeGradMap {n : ℕ}
    (grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {gHat : EuclideanSpace ℝ (Fin n) → ℝ} {τ L : ℝ}
    (hg : ConvexOn ℝ Set.univ gHat) (hτ : 0 ≤ τ) (hL : 0 < L)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∃ s_L : EuclideanSpace ℝ (Fin n),
      s_L ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (gHat z : EReal)) (compositeGradMap grad_fHat gHat τ L y) ∧
      (∀ x, gHat (compositeGradMap grad_fHat gHat τ L y) +
        ⟪s_L, x - compositeGradMap grad_fHat gHat τ L y⟫ ≤ gHat x) ∧
      grad_fHat y + L • (compositeGradMap grad_fHat gHat τ L y - y) + τ • s_L = 0 ∧
      reducedCompositeGrad grad_fHat gHat τ L y = grad_fHat y + τ • s_L ∧
      ∀ x, 0 ≤ ⟪grad_fHat y + L • (compositeGradMap grad_fHat gHat τ L y - y) + τ • s_L,
        x - compositeGradMap grad_fHat gHat τ L y⟫ := by
  set T := compositeGradMap grad_fHat gHat τ L y
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · obtain ⟨s₀, hs₀⟩ := hg.exists_forall_add_inner_le isOpen_univ (mem_univ T)
    have hs_mem : s₀ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (gHat z : EReal)) T := by
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro x
      simpa only [innerₗ_apply_apply] using hs₀ x (mem_univ x)
    have hT_eq : T = y - (1 / L) • grad_fHat y := by
      have h0 : (fun z : EuclideanSpace ℝ (Fin n) ↦ ((0 * gHat z : ℝ) : EReal)) = 0 := by
        ext z; simp
      dsimp only [T]
      rw [compositeGradMap_def, h0, TauCeti.proxGradStep_zero_regularizer,
        Real.coe_toNNReal (1 / L) (one_div_nonneg.2 hL.le)]
    have hstat : grad_fHat y + L • (T - y) + (0 : ℝ) • s₀ = 0 := by
      rw [hT_eq, zero_smul, add_zero,
        show y - (1 / L) • grad_fHat y - y = -((1 / L) • grad_fHat y) by abel,
        smul_neg, smul_smul, mul_one_div_cancel hL.ne', one_smul, add_neg_cancel]
    have hred : reducedCompositeGrad grad_fHat gHat 0 L y = grad_fHat y + (0 : ℝ) • s₀ := by
      rw [reducedCompositeGrad_def, zero_smul, add_zero]
      change L • (y - T) = grad_fHat y
      rw [hT_eq, sub_sub_cancel, smul_smul, mul_one_div_cancel hL.ne', one_smul]
    refine ⟨s₀, hs_mem, fun x ↦ ?_, hstat, hred, fun x ↦ by rw [hstat, inner_zero_left]⟩
    simpa only [real_inner_comm s₀ (x - T)] using hs₀ x (mem_univ x)
  · set s_L := τ⁻¹ • (reducedCompositeGrad grad_fHat gHat τ L y - grad_fHat y)
    have hs_mem : s_L ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (gHat z : EReal)) T :=
      mem_subdifferential_compositeGradMap grad_fHat hg hτ_pos hL y
    have hτs : τ • s_L = reducedCompositeGrad grad_fHat gHat τ L y - grad_fHat y :=
      smul_inv_smul₀ hτ_pos.ne' _
    have hred : reducedCompositeGrad grad_fHat gHat τ L y = grad_fHat y + τ • s_L := by
      rw [hτs, add_sub_cancel]
    have hstat : grad_fHat y + L • (T - y) + τ • s_L = 0 := by
      rw [hτs, reducedCompositeGrad_def]
      change grad_fHat y + L • (T - y) + (L • (y - T) - grad_fHat y) = 0
      rw [show T - y = -(y - T) by abel, smul_neg]
      abel
    refine ⟨s_L, hs_mem, fun x ↦ ?_, hstat, hred, fun x ↦ by rw [hstat, inner_zero_left]⟩
    have hx := (TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ (Fin n))) gHat).1
      hs_mem x
    simpa only [innerₗ_apply_apply, real_inner_comm s_L (x - T)] using hx

/-! ### 5. Tight lower bound on the composite objective -/

/-- Tight composite lower bound under line-search model acceptance
`F(T_L(y)) ≤ m_L(y; T_L(y))` (requiring only differentiability and `μ_fHat`-strong convexity of
`fHat` rather than global `L`-smoothness). -/
theorem compositeObjective_ge_of_model_le {n : ℕ}
    {fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {μ_fHat τ L : ℝ}
    (hf_deriv : ∀ z, HasFDerivAt fHat (innerSL ℝ (grad_fHat z)) z)
    (hf_strong : StrongConvexOn Set.univ μ_fHat fHat)
    (hg : ConvexOn ℝ Set.univ gHat) (hτ : 0 ≤ τ) (hL : 0 < L)
    {y : EuclideanSpace ℝ (Fin n)}
    (hAccept : compositeObjective fHat gHat τ (compositeGradMap grad_fHat gHat τ L y) ≤
      compositeModel fHat gHat grad_fHat τ L y (compositeGradMap grad_fHat gHat τ L y))
    (x : EuclideanSpace ℝ (Fin n)) :
    compositeObjective fHat gHat τ (compositeGradMap grad_fHat gHat τ L y) +
        ⟪reducedCompositeGrad grad_fHat gHat τ L y, x - y⟫ +
        μ_fHat / 2 * ‖x - y‖ ^ 2 +
        1 / (2 * L) * ‖reducedCompositeGrad grad_fHat gHat τ L y‖ ^ 2 ≤
      compositeObjective fHat gHat τ x := by
  set T := compositeGradMap grad_fHat gHat τ L y
  set r := reducedCompositeGrad grad_fHat gHat τ L y
  obtain ⟨s_L, -, hs_supp, -, hr_eq, -⟩ := exists_subgradient_compositeGradMap grad_fHat hg hτ hL y
  have hf_low : fHat y + ⟪grad_fHat y, x - y⟫ + μ_fHat / 2 * ‖x - y‖ ^ 2 ≤ fHat x :=
    hf_strong.add_inner_add_half_le_of_hasFDerivAt (hf_deriv y) x
  have hg_low : τ * gHat T + τ * ⟪s_L, x - T⟫ ≤ τ * gHat x := by
    have hmul := mul_le_mul_of_nonneg_left (hs_supp x) hτ
    linarith
  have hTy : T - y = -(L⁻¹ • r) := by
    have hr_def : r = L • (y - T) := rfl
    rw [hr_def, inv_smul_smul₀ hL.ne']
    abel
  have hnorm_Ty : ‖T - y‖ ^ 2 = L⁻¹ ^ 2 * ‖r‖ ^ 2 := by
    rw [hTy, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le), mul_pow]
  have hmod : fHat T + τ * gHat T ≤
      fHat y + ⟪grad_fHat y, T - y⟫ + L / 2 * (L⁻¹ ^ 2 * ‖r‖ ^ 2) + τ * gHat T := by
    have hAcc := hAccept
    rw [compositeObjective_def, compositeModel_def] at hAcc
    change fHat T + τ * gHat T ≤
      fHat y + ⟪grad_fHat y, T - y⟫ + L / 2 * ‖T - y‖ ^ 2 + τ * gHat T at hAcc
    rwa [hnorm_Ty] at hAcc
  have hsplit : x - T = (x - y) - (T - y) := by abel
  have hinner_r : ⟪r, x - y⟫ = ⟪grad_fHat y, x - y⟫ + τ * ⟪s_L, x - y⟫ := by
    change ⟪reducedCompositeGrad grad_fHat gHat τ L y, x - y⟫ = _
    rw [hr_eq, inner_add_left, real_inner_smul_left]
  have hinner_s : τ * ⟪s_L, x - T⟫ = τ * ⟪s_L, x - y⟫ - ⟪τ • s_L, T - y⟫ := by
    rw [hsplit, inner_sub_right, real_inner_smul_left]
    ring
  have hinner_T : ⟪grad_fHat y, T - y⟫ + ⟪τ • s_L, T - y⟫ = -L⁻¹ * ‖r‖ ^ 2 := by
    rw [← inner_add_left, ← hr_eq]
    change ⟪r, T - y⟫ = -L⁻¹ * ‖r‖ ^ 2
    rw [hTy, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have halg : L / 2 * (L⁻¹ ^ 2 * ‖r‖ ^ 2) - L⁻¹ * ‖r‖ ^ 2 + 1 / (2 * L) * ‖r‖ ^ 2 = 0 := by
    have hL_ne : L ≠ 0 := hL.ne'
    field_simp
    ring
  rw [compositeObjective_def, compositeObjective_def]
  change fHat T + τ * gHat T + ⟪r, x - y⟫ + μ_fHat / 2 * ‖x - y‖ ^ 2 + 1 / (2 * L) * ‖r‖ ^ 2 ≤
    fHat x + τ * gHat x
  linarith

/-- Global tight composite lower bound: if `fHat` is `L_fHat`-smooth and `μ_fHat`-strongly convex,
`gHat` is convex, `0 ≤ τ`, `0 < L`, and `L_fHat ≤ L`, then for all `x, y`,
`f̂(T_L(y)) + τ ĝ(T_L(y)) + ⟪r_L(y), x - y⟫ + (μ_fHat / 2) ‖x - y‖² + (1 / (2 L)) ‖r_L(y)‖²
  ≤ F(x)`. -/
theorem compositeObjective_ge_tight_lower_bound {n : ℕ}
    {fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L_fHat μ_fHat τ L : ℝ}
    (hf_smooth : TauCeti.HasLipschitzGrad L_fHat fHat grad_fHat)
    (hf_strong : StrongConvexOn Set.univ μ_fHat fHat)
    (hg : ConvexOn ℝ Set.univ gHat) (hτ : 0 ≤ τ) (hL : 0 < L) (hLL : L_fHat ≤ L)
    (x y : EuclideanSpace ℝ (Fin n)) :
    fHat (compositeGradMap grad_fHat gHat τ L y) +
        τ * gHat (compositeGradMap grad_fHat gHat τ L y) +
        ⟪reducedCompositeGrad grad_fHat gHat τ L y, x - y⟫ +
        μ_fHat / 2 * ‖x - y‖ ^ 2 +
        1 / (2 * L) * ‖reducedCompositeGrad grad_fHat gHat τ L y‖ ^ 2 ≤
      compositeObjective fHat gHat τ x := by
  have hbound := compositeObjective_ge_of_model_le hf_smooth.hasFDerivAt hf_strong hg hτ hL
    (compositeObjective_le_compositeModel hf_smooth hLL (compositeGradMap grad_fHat gHat τ L y) y) x
  simpa only [compositeObjective_def, add_assoc] using hbound

/-! ### 6. Initial suboptimality gap: nonsmooth counterexample and repaired bounds -/

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` showing that for a nonsmooth composite objective
`F(x) = f(x) + τ g(x)` satisfying all standing assumptions (`f = 0` is `0`-smooth and `0`-strongly
convex, `g(x) = |x₀|` is convex and lower semicontinuous, `τ = 1 > 0`, `L₀ = 1 > 0`, `x* = 0`
globally minimizes `F`), the unstepped quadratic upper bound
`F(x₀) - F(x*) ≤ (L₀ / 2) ‖x₀ - x*‖²` fails at `x₀ = e₀` (`1 > 1/2`). -/
theorem counterexample_initial_gap_nonsmooth :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := 0
    let grad_f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ |x 0|
    let τ : ℝ := 1
    let L₀ : ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    TauCeti.HasLipschitzGrad 0 f grad_f ∧
      StrongConvexOn Set.univ 0 f ∧
      ConvexOn ℝ Set.univ g ∧
      LowerSemicontinuous g ∧
      0 < τ ∧
      0 < L₀ ∧
      IsMinOn (compositeObjective f g τ) Set.univ xStar ∧
      L₀ / 2 * ‖x₀ - xStar‖ ^ 2 <
        compositeObjective f g τ x₀ - compositeObjective f g τ xStar := by
  dsimp only
  have hsmooth : TauCeti.HasLipschitzGrad 0 (0 : EuclideanSpace ℝ (Fin 1) → ℝ) 0 := by
    refine ⟨le_rfl, fun x ↦ ?_, fun x y ↦ by simp⟩
    change HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) (innerSL ℝ (0 : _)) x
    rw [map_zero]
    exact hasFDerivAt_const (0 : ℝ) x
  have hstrong : StrongConvexOn Set.univ 0 (0 : EuclideanSpace ℝ (Fin 1) → ℝ) :=
    strongConvexOn_zero.2 (convexOn_const 0 convex_univ)
  have hg_conv : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) (fun x ↦ |x 0|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x 0 + b * y 0|
        ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hg_lsc : LowerSemicontinuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) :=
    (continuous_of_convexOn_univ hg_conv).lowerSemicontinuous
  have hmin : IsMinOn (compositeObjective 0 (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) 1)
      Set.univ 0 := by
    rw [isMinOn_univ_iff]
    intro x
    simp [compositeObjective_def]
  have hgap : (1 : ℝ) / 2 * ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) - 0‖ ^ 2 <
      compositeObjective 0 (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) 1
          (EuclideanSpace.single 0 1) -
        compositeObjective 0 (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) 1 0 := by
    have hnorm : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by simp
    have heval : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
    simp only [sub_zero, hnorm, compositeObjective_def, Pi.zero_apply, zero_add, one_mul, heval,
      WithLp.ofLp_zero, abs_one, abs_zero]
    norm_num
  exact ⟨hsmooth, hstrong, hg_conv, hg_lsc, zero_lt_one, zero_lt_one, hmin, hgap⟩

/-- Repaired composite initial gap bound (with strong convexity deduction `(L₀ - μ_fHat) / 2`)
after one composite gradient step `T_{L₀}(x₀)` under line-search acceptance at `x₀`. -/
theorem compositeObjective_compositeGradMap_sub_le_of_model_le {n : ℕ}
    {fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {μ_fHat τ L₀ : ℝ}
    (hf_deriv : ∀ z, HasFDerivAt fHat (innerSL ℝ (grad_fHat z)) z)
    (hf_strong : StrongConvexOn Set.univ μ_fHat fHat)
    (hg : ConvexOn ℝ Set.univ gHat) (hτ : 0 ≤ τ) (hL₀ : 0 < L₀)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hAccept : compositeObjective fHat gHat τ (compositeGradMap grad_fHat gHat τ L₀ x₀) ≤
      compositeModel fHat gHat grad_fHat τ L₀ x₀ (compositeGradMap grad_fHat gHat τ L₀ x₀))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    compositeObjective fHat gHat τ (compositeGradMap grad_fHat gHat τ L₀ x₀) -
        compositeObjective fHat gHat τ xStar ≤
      (L₀ - μ_fHat) / 2 * ‖x₀ - xStar‖ ^ 2 := by
  have hlow := compositeObjective_ge_of_model_le hf_deriv hf_strong hg hτ hL₀ hAccept xStar
  set r := reducedCompositeGrad grad_fHat gHat τ L₀ x₀
  have hcs : ⟪r, x₀ - xStar⟫ - 1 / (2 * L₀) * ‖r‖ ^ 2 =
      L₀ / 2 * ‖x₀ - xStar‖ ^ 2 - 1 / (2 * L₀) * ‖r - L₀ • (x₀ - xStar)‖ ^ 2 := by
    have hL₀_ne : L₀ ≠ 0 := hL₀.ne'
    rw [norm_sub_sq_real r (L₀ • (x₀ - xStar)), real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hL₀.le, mul_pow]
    field_simp
    ring
  have hneg : ⟪r, xStar - x₀⟫ = -⟪r, x₀ - xStar⟫ := by
    rw [show xStar - x₀ = -(x₀ - xStar) by abel, inner_neg_right]
  rw [hneg, norm_sub_rev xStar x₀] at hlow
  have hsq : 0 ≤ 1 / (2 * L₀) * ‖r - L₀ • (x₀ - xStar)‖ ^ 2 := by positivity
  linarith

/-- Repaired composite initial gap bound `(L₀ / 2) ‖x₀ - x*‖²` after one composite gradient step
`T_{L₀}(x₀)` under line-search acceptance at `x₀` and `0 ≤ μ_fHat`. -/
theorem compositeObjective_compositeGradMap_sub_le_half_of_model_le {n : ℕ}
    {fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {μ_fHat τ L₀ : ℝ}
    (hf_deriv : ∀ z, HasFDerivAt fHat (innerSL ℝ (grad_fHat z)) z)
    (hf_strong : StrongConvexOn Set.univ μ_fHat fHat) (hμ : 0 ≤ μ_fHat)
    (hg : ConvexOn ℝ Set.univ gHat) (hτ : 0 ≤ τ) (hL₀ : 0 < L₀)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hAccept : compositeObjective fHat gHat τ (compositeGradMap grad_fHat gHat τ L₀ x₀) ≤
      compositeModel fHat gHat grad_fHat τ L₀ x₀ (compositeGradMap grad_fHat gHat τ L₀ x₀))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    compositeObjective fHat gHat τ (compositeGradMap grad_fHat gHat τ L₀ x₀) -
        compositeObjective fHat gHat τ xStar ≤
      L₀ / 2 * ‖x₀ - xStar‖ ^ 2 := by
  refine (compositeObjective_compositeGradMap_sub_le_of_model_le hf_deriv hf_strong hg hτ hL₀
    hAccept xStar).trans ?_
  nlinarith [sq_nonneg ‖x₀ - xStar‖]

/-- Repaired composite initial gap bound (sharp `(L₀ - μ_fHat) / 2` form) after one composite
gradient step `T_{L₀}(x₀)` under `L_fHat`-smoothness of `fHat` and `L_fHat ≤ L₀`. -/
theorem compositeObjective_compositeGradMap_sub_le {n : ℕ}
    {fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L_fHat μ_fHat τ L₀ : ℝ}
    (hf_smooth : TauCeti.HasLipschitzGrad L_fHat fHat grad_fHat)
    (hf_strong : StrongConvexOn Set.univ μ_fHat fHat)
    (hg : ConvexOn ℝ Set.univ gHat) (hτ : 0 ≤ τ) (hL₀ : 0 < L₀) (hLL : L_fHat ≤ L₀)
    (x₀ xStar : EuclideanSpace ℝ (Fin n)) :
    compositeObjective fHat gHat τ (compositeGradMap grad_fHat gHat τ L₀ x₀) -
        compositeObjective fHat gHat τ xStar ≤
      (L₀ - μ_fHat) / 2 * ‖x₀ - xStar‖ ^ 2 :=
  compositeObjective_compositeGradMap_sub_le_of_model_le hf_smooth.hasFDerivAt hf_strong hg hτ hL₀
    (compositeObjective_le_compositeModel hf_smooth hLL
      (compositeGradMap grad_fHat gHat τ L₀ x₀) x₀) xStar

/-- Repaired composite initial gap bound `(L₀ / 2) ‖x₀ - x*‖²` after one composite gradient step
`T_{L₀}(x₀)` under `L_fHat`-smoothness of `fHat`, `0 ≤ μ_fHat`, and `L_fHat ≤ L₀`. -/
theorem compositeObjective_compositeGradMap_sub_le_half {n : ℕ}
    {fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L_fHat μ_fHat τ L₀ : ℝ}
    (hf_smooth : TauCeti.HasLipschitzGrad L_fHat fHat grad_fHat)
    (hf_strong : StrongConvexOn Set.univ μ_fHat fHat) (hμ : 0 ≤ μ_fHat)
    (hg : ConvexOn ℝ Set.univ gHat) (hτ : 0 ≤ τ) (hL₀ : 0 < L₀) (hLL : L_fHat ≤ L₀)
    (x₀ xStar : EuclideanSpace ℝ (Fin n)) :
    compositeObjective fHat gHat τ (compositeGradMap grad_fHat gHat τ L₀ x₀) -
        compositeObjective fHat gHat τ xStar ≤
      L₀ / 2 * ‖x₀ - xStar‖ ^ 2 :=
  compositeObjective_compositeGradMap_sub_le_half_of_model_le hf_smooth.hasFDerivAt hf_strong hμ hg
    hτ hL₀ (compositeObjective_le_compositeModel hf_smooth hLL
      (compositeGradMap grad_fHat gHat τ L₀ x₀) x₀) xStar

/-- Smooth composite initial gap bound: when `compositeObjective f g τ` itself has an
`L₀`-Lipschitz gradient and `xStar` is a global minimizer,
`F(x₀) - F(x*) ≤ (L₀ / 2) ‖x₀ - x*‖²`. -/
theorem compositeObjective_sub_le_of_hasLipschitzGrad {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {τ L₀ : ℝ}
    (hF : TauCeti.HasLipschitzGrad L₀ (compositeObjective f g τ) grad_F)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (compositeObjective f g τ) Set.univ xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    compositeObjective f g τ x₀ - compositeObjective f g τ xStar ≤
      L₀ / 2 * ‖x₀ - xStar‖ ^ 2 :=
  hF.sub_le_half_mul_norm_sub_sq_of_isMin hmin x₀

/-! ### 7. First-order search subspace -/

/-- First-order affine search subspace
`𝒬 = {x | x - x₀ ∈ span_ℝ {∇f(x₀), ∇f(x₁), …}}`. -/
def firstOrderSearchSet {n : ℕ}
    (grad_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x - xSeq 0 ∈ Submodule.span ℝ (Set.range fun k ↦ grad_f (xSeq k))}

/-- Definitional formula for `firstOrderSearchSet`. -/
theorem firstOrderSearchSet_def {n : ℕ}
    (grad_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    firstOrderSearchSet grad_f xSeq =
      {x | x - xSeq 0 ∈ Submodule.span ℝ (Set.range fun k ↦ grad_f (xSeq k))} := rfl

/-- Membership characterization for `firstOrderSearchSet`. -/
@[simp, grind =]
theorem mem_firstOrderSearchSet_iff {n : ℕ}
    {grad_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ firstOrderSearchSet grad_f xSeq ↔
      x - xSeq 0 ∈ Submodule.span ℝ (Set.range fun k ↦ grad_f (xSeq k)) := Iff.rfl

/-- The initial iterate `xSeq 0` belongs to `firstOrderSearchSet grad_f xSeq`. -/
theorem init_mem_firstOrderSearchSet {n : ℕ}
    (grad_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    xSeq 0 ∈ firstOrderSearchSet grad_f xSeq := by
  simp

/-- `firstOrderSearchSet grad_f xSeq` is always nonempty. -/
theorem nonempty_firstOrderSearchSet {n : ℕ}
    (grad_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    (firstOrderSearchSet grad_f xSeq).Nonempty :=
  ⟨xSeq 0, init_mem_firstOrderSearchSet grad_f xSeq⟩

/-- `firstOrderSearchSet grad_f xSeq` is a convex subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_firstOrderSearchSet {n : ℕ}
    (grad_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (firstOrderSearchSet grad_f xSeq) := by
  intro x hx y hy a b _ _ hab
  rw [mem_firstOrderSearchSet_iff] at hx hy ⊢
  have hcomb : (a • x + b • y) - xSeq 0 = a • (x - xSeq 0) + b • (y - xSeq 0) := by
    calc (a • x + b • y) - xSeq 0
        = (a • x + b • y) - (a + b) • xSeq 0 := by rw [hab, one_smul]
      _ = a • (x - xSeq 0) + b • (y - xSeq 0) := by module
  rw [hcomb]
  exact Submodule.add_mem _ (Submodule.smul_mem _ a hx) (Submodule.smul_mem _ b hy)

end Papers.arxiv_2510_02965

end
