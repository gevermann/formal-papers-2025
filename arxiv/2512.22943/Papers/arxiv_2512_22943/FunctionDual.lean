module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Remizov, "A Note on the Legendre
   Transformation", arXiv:2512.22943 (v3), https://arxiv.org/abs/2512.22943v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2512_22943.DualCurves
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Legendre Transformation of Convex, Concave, and Multivariable Functions

Formalization of the variational Legendre transform of functions in Section 2.2 of Alexey Remizov,
*A Note on the Legendre Transformation* (`arXiv:2512.22943v3`, `Legendre.tex`, lines 316–389),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22943.extendOutsideDomain`,
  `Papers.arxiv_2512_22943.legendreFunctionConvexOn`,
  `Papers.arxiv_2512_22943.realLegendreConvexOn`,
  `Papers.arxiv_2512_22943.realLegendreConcaveOn`: variational Legendre transforms via
  `TauCeti.fenchelConjugate`, `sSup`, and `sInf`.
- `Papers.arxiv_2512_22943.legendreFunctionConvexOn_deriv_eq`,
  `Papers.arxiv_2512_22943.image_dualCurve_eq_graph_realLegendreConvexOn`,
  `Papers.arxiv_2512_22943.realLegendreConcaveOn_deriv_eq`,
  `Papers.arxiv_2512_22943.image_dualCurve_eq_graph_realLegendreConcaveOn`,
  `Papers.arxiv_2512_22943.csInf_mul_sub_eq_dualY_of_strictConcaveOn`: geometric-variational
  equivalence for strictly convex and strictly concave functions.
- `Papers.arxiv_2512_22943.errata_auxFunction_not_convex`,
  `Papers.arxiv_2512_22943.errata_legendre_exp_zero_finite`,
  `Papers.arxiv_2512_22943.legendreFunctionConvexOn_univ_eq_top_of_not_mem_closure`:
  auxiliary-function concavity and boundary-slope counterexamples and sharp theorems.
- `Papers.arxiv_2512_22943.fenchelConjugate_inner_eq_of_strictConvex`,
  `Papers.arxiv_2512_22943.sSup_inner_sub_eq_of_convexOn`,
  `Papers.arxiv_2512_22943.sInf_inner_sub_eq_of_concaveOn`: multivariable inner product
  generalizations.

## Source correspondence

- `arXiv:2512.22943v3` (`Legendre.tex`, Section 2.2, lines 316–389):
  - Eq. `\eqref{E-sup}`, `\eqref{E-sup2}`, `\eqref{E-sup3}` & Fig. 5 `\label{function}` (lines
    316–371): `legendreFunctionConvexOn_deriv_eq`, `realLegendreConvexOn_deriv_eq`,
    `image_dualCurve_eq_graph_realLegendreConvexOn`, `realLegendreConcaveOn_deriv_eq`,
    `image_dualCurve_eq_graph_realLegendreConcaveOn`,
    `csInf_mul_sub_eq_dualY_of_strictConcaveOn`,
    `legendreFunctionConvexOn_univ_eq_top_of_not_mem_closure`.
  - Remark 4 (lines 382–388): `fenchelConjugate_inner_eq_of_strictConvex`,
    `fenchelConjugate_inner_eq_of_hasGradientAt`, `sSup_inner_sub_eq_of_convexOn`,
    `sInf_inner_sub_eq_of_concaveOn`.

## Formalization Notes

- `Legendre.tex:354` (`arXiv:2512.22943v3`) states that for strictly convex `f`,
  `F(x) := x p - f(x)` is strictly convex; in fact `F` is strictly concave
  (`errata_auxFunction_not_convex`, repaired by `strictConcaveOn_mul_sub_of_strictConvexOn`, while
  strictly concave `f` yields strictly convex `F` via
  `strictConvexOn_mul_sub_of_strictConcaveOn`).
- `Legendre.tex:369–371` (`arXiv:2512.22943v3`) states that when `F` has no critical point one
  obtains `f*(p) = +∞` via `\eqref{E-sup}`; at boundary slopes `p ∈ closure R \ R` the supremum
  can be finite (`errata_legendre_exp_zero_finite` for `f = Real.exp`, `p = 0`), while `= ⊤`
  holds sharply for `p ∉ closure (Set.range (deriv f))`
  (`legendreFunctionConvexOn_univ_eq_top_of_not_mem_closure`).
-/

public section

noncomputable section

open Filter Topology
open scoped ContDiff InnerProductSpace Pointwise

namespace Papers.arxiv_2512_22943

/-! ### Extended-Real and Real Variational Legendre Transforms -/

/-- Extended-real extension of `f : ℝ → ℝ` equal to `(f x : EReal)` on `I` and `⊤` outside `I`. -/
def extendOutsideDomain (I : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : EReal := by
  classical exact if x ∈ I then (f x : EReal) else ⊤

/-- Unapplied definition of `extendOutsideDomain`. -/
theorem extendOutsideDomain_def (I : Set ℝ) (f : ℝ → ℝ) :
    extendOutsideDomain I f =
      fun x ↦ (by classical exact if x ∈ I then (f x : EReal) else ⊤) := by
  rfl

/-- Pointwise conditional formula for `extendOutsideDomain`. -/
theorem extendOutsideDomain_apply (I : Set ℝ) (f : ℝ → ℝ) (x : ℝ) [Decidable (x ∈ I)] :
    extendOutsideDomain I f x = if x ∈ I then (f x : EReal) else ⊤ := by
  rw [extendOutsideDomain_def]
  dsimp only
  congr

/-- Evaluation of `extendOutsideDomain` inside the domain `I`. -/
@[simp, grind =]
theorem extendOutsideDomain_of_mem {I : Set ℝ} (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ I) :
    extendOutsideDomain I f x = (f x : EReal) := by
  classical
  rw [extendOutsideDomain_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Evaluation of `extendOutsideDomain` outside the domain `I`. -/
@[simp, grind =]
theorem extendOutsideDomain_of_not_mem {I : Set ℝ} (f : ℝ → ℝ) {x : ℝ} (hx : x ∉ I) :
    extendOutsideDomain I f x = ⊤ := by
  classical
  rw [extendOutsideDomain_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- On `Set.univ`, `extendOutsideDomain` coincides with coercion `x ↦ (f x : EReal)`. -/
theorem extendOutsideDomain_univ (f : ℝ → ℝ) :
    extendOutsideDomain Set.univ f = fun x ↦ (f x : EReal) := by
  ext x; simp

/-- Extended-real Fenchel–Legendre transform of `f : ℝ → ℝ` restricted to `I ⊆ ℝ`, defined via
`TauCeti.fenchelConjugate` with respect to scalar multiplication `LinearMap.mul ℝ ℝ`. -/
def legendreFunctionConvexOn (I : Set ℝ) (f : ℝ → ℝ) (p : ℝ) : EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (extendOutsideDomain I f) p

/-- Unapplied definition of `legendreFunctionConvexOn`. -/
theorem legendreFunctionConvexOn_def (I : Set ℝ) (f : ℝ → ℝ) :
    legendreFunctionConvexOn I f =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (extendOutsideDomain I f) := by rfl

/-- Evaluation of `legendreFunctionConvexOn` at slope `p`. -/
@[simp, grind =]
theorem legendreFunctionConvexOn_apply (I : Set ℝ) (f : ℝ → ℝ) (p : ℝ) :
    legendreFunctionConvexOn I f p =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (extendOutsideDomain I f) p := by rfl

/-- On `Set.univ`, `legendreFunctionConvexOn` is the global `TauCeti.fenchelConjugate` of
`x ↦ (f x : EReal)`. -/
theorem legendreFunctionConvexOn_univ_eq_fenchelConjugate (f : ℝ → ℝ) (p : ℝ) :
    legendreFunctionConvexOn Set.univ f p =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun x ↦ (f x : EReal)) p := by
  rw [legendreFunctionConvexOn_apply, extendOutsideDomain_univ]

/-- Global supremum representation `⨆ x : ℝ, ((x * p - f x : ℝ) : EReal)` of
`legendreFunctionConvexOn Set.univ f p`. -/
theorem legendreFunctionConvexOn_univ_eq_iSup (f : ℝ → ℝ) (p : ℝ) :
    legendreFunctionConvexOn Set.univ f p = ⨆ x : ℝ, ((x * p - f x : ℝ) : EReal) := by
  rw [legendreFunctionConvexOn_univ_eq_fenchelConjugate, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun x ↦ ?_
  rw [LinearMap.mul_apply', EReal.coe_sub]

/-- Bounded supremum representation of `legendreFunctionConvexOn I f p` over `x ∈ I`. -/
theorem legendreFunctionConvexOn_eq_biSup (I : Set ℝ) (f : ℝ → ℝ) (p : ℝ) :
    legendreFunctionConvexOn I f p = ⨆ x ∈ I, ((x * p - f x : ℝ) : EReal) := by
  rw [legendreFunctionConvexOn_apply, TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup₂_le fun x hx ↦ ?_)
  · by_cases hx : x ∈ I
    · rw [extendOutsideDomain_of_mem f hx, LinearMap.mul_apply', ← EReal.coe_sub]
      exact le_biSup (fun y ↦ ((y * p - f y : ℝ) : EReal)) hx
    · rw [extendOutsideDomain_of_not_mem f hx, EReal.sub_top]
      exact bot_le
  · have h := le_iSup (fun y ↦ ((LinearMap.mul ℝ ℝ y p : EReal) - extendOutsideDomain I f y)) x
    rwa [extendOutsideDomain_of_mem f hx, LinearMap.mul_apply', ← EReal.coe_sub] at h

/-- Real-valued convex Legendre transform `sup_{x ∈ I} (x * p - f x)` on a domain `I ⊆ ℝ`. -/
def realLegendreConvexOn (I : Set ℝ) (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  sSup ((fun x ↦ x * p - f x) '' I)

/-- Unapplied definition of `realLegendreConvexOn`. -/
theorem realLegendreConvexOn_def (I : Set ℝ) (f : ℝ → ℝ) :
    realLegendreConvexOn I f = fun p ↦ sSup ((fun x ↦ x * p - f x) '' I) := by rfl

/-- Evaluation of `realLegendreConvexOn` at slope `p`. -/
@[simp, grind =]
theorem realLegendreConvexOn_apply (I : Set ℝ) (f : ℝ → ℝ) (p : ℝ) :
    realLegendreConvexOn I f p = sSup ((fun x ↦ x * p - f x) '' I) := by rfl

/-- Real-valued concave Legendre transform `inf_{x ∈ I} (x * p - f x)` on a domain `I ⊆ ℝ`. -/
def realLegendreConcaveOn (I : Set ℝ) (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  sInf ((fun x ↦ x * p - f x) '' I)

/-- Unapplied definition of `realLegendreConcaveOn`. -/
theorem realLegendreConcaveOn_def (I : Set ℝ) (f : ℝ → ℝ) :
    realLegendreConcaveOn I f = fun p ↦ sInf ((fun x ↦ x * p - f x) '' I) := by rfl

/-- Evaluation of `realLegendreConcaveOn` at slope `p`. -/
@[simp, grind =]
theorem realLegendreConcaveOn_apply (I : Set ℝ) (f : ℝ → ℝ) (p : ℝ) :
    realLegendreConcaveOn I f p = sInf ((fun x ↦ x * p - f x) '' I) := by rfl

/-- Sign-reversal duality between `realLegendreConcaveOn` and `realLegendreConvexOn`. -/
theorem realLegendreConcaveOn_eq_neg_realLegendreConvexOn_neg (I : Set ℝ) (f : ℝ → ℝ) (p : ℝ) :
    realLegendreConcaveOn I f p = -realLegendreConvexOn I (fun x ↦ -f x) (-p) := by
  rw [realLegendreConcaveOn_apply, realLegendreConvexOn_apply]
  have himg : (fun x ↦ x * (-p) - -f x) '' I = -((fun x ↦ x * p - f x) '' I) := by
    ext y
    simp only [Set.mem_image, Set.mem_neg]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by ring⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, by linarith⟩
  rw [himg, Real.sSup_neg, neg_neg]

/-- First coordinate of the Legendre dual curve of a function graph `y = f(x)` equals `f'(t)`. -/
theorem dualX_id_apply (f : ℝ → ℝ) (t : ℝ) : dualX id f t = deriv f t := by
  rw [dualX_apply, deriv_id, div_one]

/-- Second coordinate of the Legendre dual curve of `y = f(x)` equals `t * f'(t) - f(t)`. -/
theorem dualY_id_apply (f : ℝ → ℝ) (t : ℝ) : dualY id f t = t * deriv f t - f t := by
  rw [dualY_apply, id_eq, deriv_id, div_one]

/-! ### Strictly Convex Case and Graph Equivalence -/

/-- A `C²` function on a convex set `I ⊆ ℝ` with strictly positive second derivative is strictly
convex on `I`. -/
theorem strictConvexOn_of_iteratedDeriv_two_pos {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Convex ℝ I) (hf : ContDiffOn ℝ 2 f I)
    (hf2 : ∀ x ∈ I, 0 < iteratedDeriv 2 f x) :
    StrictConvexOn ℝ I f := by
  refine strictConvexOn_of_deriv2_pos' hI hf.continuousOn fun x hx ↦ ?_
  have h2 : (deriv^[2] f) x = iteratedDeriv 2 f x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rfl
  rw [h2]
  exact hf2 x hx

/-- On an open convex set `I`, a `C²` function with `iteratedDeriv 2 f x > 0` has a regular dual
curve at every point of `I` and is strictly convex on `I`. -/
theorem dualCurve_graph_isRegularAt_and_strictConvexOn_of_iteratedDeriv_two_pos
    {I : Set ℝ} {f : ℝ → ℝ} (hI : Convex ℝ I) (hIo : IsOpen I) (hf : ContDiffOn ℝ 2 f I)
    (hf2 : ∀ x ∈ I, 0 < iteratedDeriv 2 f x) :
    (∀ x ∈ I, IsRegularAt (dualCurve id f) x) ∧ StrictConvexOn ℝ I f :=
  ⟨fun x hx ↦ (dualCurve_graph_isRegularAt_iff (hf.contDiffAt (hIo.mem_nhds hx))).mpr
    (hf2 x hx).ne', strictConvexOn_of_iteratedDeriv_two_pos hI hf hf2⟩

/-- If `f` is strictly convex and differentiable on an open set `I ⊆ ℝ`, then `deriv f` is
strictly monotone on `I`. -/
theorem strictMonoOn_deriv_of_strictConvexOn {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I) (hf : StrictConvexOn ℝ I f) (hfd : DifferentiableOn ℝ f I) :
    StrictMonoOn (deriv f) I :=
  hf.strictMonoOn_deriv fun x hx ↦ (hfd x hx).differentiableAt (hI.mem_nhds hx)

/-- If `f` is strictly convex and differentiable on an open set `I ⊆ ℝ`, then `deriv f` is
injective on `I`. -/
theorem injOn_deriv_of_strictConvexOn {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I) (hf : StrictConvexOn ℝ I f) (hfd : DifferentiableOn ℝ f I) :
    Set.InjOn (deriv f) I :=
  (strictMonoOn_deriv_of_strictConvexOn hI hf hfd).injOn

/-- For any strictly convex function `f` on `I ⊆ ℝ` and any slope `p : ℝ`, the auxiliary function
`F(x) = x * p - f(x)` is strictly concave on `I`. -/
theorem strictConcaveOn_mul_sub_of_strictConvexOn {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) (p : ℝ) :
    StrictConcaveOn ℝ I (fun x ↦ x * p - f x) := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hconv := hf.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  have hlin : (a * x + b * y) * p = a * (x * p) + b * (y * p) := by ring
  linarith

/-- For any strictly concave function `f` on `I ⊆ ℝ` and any slope `p : ℝ`, the auxiliary function
`F(x) = x * p - f(x)` is strictly convex on `I`. -/
theorem strictConvexOn_mul_sub_of_strictConcaveOn {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ I f) (p : ℝ) :
    StrictConvexOn ℝ I (fun x ↦ x * p - f x) := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hconc := hf.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hconc ⊢
  have hlin : (a * x + b * y) * p = a * (x * p) + b * (y * p) := by ring
  linarith

/-- On an open domain `I` where `f` is differentiable, `t ∈ I` is a critical point of
`x ↦ x * p - f x` if and only if `deriv f t = p`. -/
theorem deriv_mul_sub_eq_zero_iff {I : Set ℝ} {f : ℝ → ℝ} {p t : ℝ}
    (hI : IsOpen I) (hfd : DifferentiableOn ℝ f I) (ht : t ∈ I) :
    deriv (fun x ↦ x * p - f x) t = 0 ↔ deriv f t = p := by
  have hdt : DifferentiableAt ℝ f t := (hfd t ht).differentiableAt (hI.mem_nhds ht)
  have hd1 : HasDerivAt (fun x : ℝ ↦ x * p) p t := by
    simpa using (hasDerivAt_id t).mul_const p
  have hd : HasDerivAt (fun x ↦ x * p - f x) (p - deriv f t) t := hd1.sub hdt.hasDerivAt
  rw [hd.deriv, sub_eq_zero, eq_comm]

/-- For a strictly convex differentiable function `f` on an open set `I`, the auxiliary function
`x ↦ x * p - f x` has at most one critical point in `I`. -/
theorem eq_of_deriv_mul_sub_eq_zero {I : Set ℝ} {f : ℝ → ℝ} {p t₁ t₂ : ℝ}
    (hI : IsOpen I) (hf : StrictConvexOn ℝ I f) (hfd : DifferentiableOn ℝ f I)
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I)
    (hc₁ : deriv (fun x ↦ x * p - f x) t₁ = 0)
    (hc₂ : deriv (fun x ↦ x * p - f x) t₂ = 0) :
    t₁ = t₂ := by
  have hp₁ := (deriv_mul_sub_eq_zero_iff hI hfd ht₁).mp hc₁
  have hp₂ := (deriv_mul_sub_eq_zero_iff hI hfd ht₂).mp hc₂
  exact injOn_deriv_of_strictConvexOn hI hf hfd ht₁ ht₂ (hp₁.trans hp₂.symm)

/-- Strict unique-maximizer inequality for `x ↦ x * deriv f t - f x` on `I` when `f` is strictly
convex and differentiable on an open set `I`. -/
theorem mul_deriv_sub_lt_of_strictConvexOn {I : Set ℝ} {f : ℝ → ℝ} {t x : ℝ}
    (hI : IsOpen I) (hf : StrictConvexOn ℝ I f) (hfd : DifferentiableOn ℝ f I)
    (ht : t ∈ I) (hx : x ∈ I) (hxt : x ≠ t) :
    x * deriv f t - f x < t * deriv f t - f t := by
  have hdt : DifferentiableAt ℝ f t := (hfd t ht).differentiableAt (hI.mem_nhds ht)
  rcases hxt.lt_or_gt with hlt | hgt
  · have hsl := hf.slope_lt_deriv hx ht hlt hdt
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at hsl
    linarith
  · have hsl := hf.deriv_lt_slope ht hx hgt hdt
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt)] at hsl
    linarith

/-- Global upper bound `x * deriv f t - f x ≤ t * deriv f t - f t` on `I` for a convex
differentiable function on an open set `I`. -/
theorem mul_deriv_sub_le_of_convexOn {I : Set ℝ} {f : ℝ → ℝ} {t x : ℝ}
    (hI : IsOpen I) (hf : ConvexOn ℝ I f) (hfd : DifferentiableOn ℝ f I)
    (ht : t ∈ I) (hx : x ∈ I) :
    x * deriv f t - f x ≤ t * deriv f t - f t := by
  have hdt : DifferentiableAt ℝ f t := (hfd t ht).differentiableAt (hI.mem_nhds ht)
  rcases lt_trichotomy x t with hlt | rfl | hgt
  · have hsl := hf.slope_le_deriv hx ht hlt hdt
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hsl
    linarith
  · exact le_rfl
  · have hsl := hf.deriv_le_slope ht hx hgt hdt
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hsl
    linarith

/-- At `p = deriv f t` with `t ∈ I`, the extended-real Fenchel–Legendre transform
`legendreFunctionConvexOn I f p` evaluates to `((t * deriv f t - f t : ℝ) : EReal)`. -/
theorem legendreFunctionConvexOn_deriv_eq {I : Set ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hI : IsOpen I) (hf : StrictConvexOn ℝ I f) (hfd : DifferentiableOn ℝ f I) (ht : t ∈ I) :
    legendreFunctionConvexOn I f (deriv f t) = ((t * deriv f t - f t : ℝ) : EReal) := by
  rw [legendreFunctionConvexOn_apply]
  refine le_antisymm (TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun x ↦ ?_) ?_
  · by_cases hx : x ∈ I
    · rw [extendOutsideDomain_of_mem f hx, LinearMap.mul_apply', ← EReal.coe_sub]
      exact EReal.coe_le_coe_iff.mpr (mul_deriv_sub_le_of_convexOn hI hf.convexOn hfd ht hx)
    · rw [extendOutsideDomain_of_not_mem f hx, EReal.sub_top]
      exact bot_le
  · have h := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) (extendOutsideDomain I f) t
      (deriv f t)
    rwa [extendOutsideDomain_of_mem f ht, LinearMap.mul_apply', ← EReal.coe_sub] at h

/-- At `p = deriv f t` with `t ∈ I`, the real Legendre supremum `realLegendreConvexOn I f p`
equals `t * deriv f t - f t`. -/
theorem realLegendreConvexOn_deriv_eq {I : Set ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hI : IsOpen I) (hf : StrictConvexOn ℝ I f) (hfd : DifferentiableOn ℝ f I) (ht : t ∈ I) :
    realLegendreConvexOn I f (deriv f t) = t * deriv f t - f t := by
  rw [realLegendreConvexOn_apply]
  refine IsGreatest.csSup_eq ⟨⟨t, ht, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact mul_deriv_sub_le_of_convexOn hI hf.convexOn hfd ht hx

/-- At `t ∈ I`, `realLegendreConvexOn I f (deriv f t)` coincides with the dual-curve ordinate
`dualY id f t`. -/
theorem realLegendreConvexOn_deriv_eq_dualY {I : Set ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hI : IsOpen I) (hf : StrictConvexOn ℝ I f) (hfd : DifferentiableOn ℝ f I) (ht : t ∈ I) :
    realLegendreConvexOn I f (deriv f t) = dualY id f t := by
  rw [realLegendreConvexOn_deriv_eq hI hf hfd ht, dualY_id_apply]

/-- Pointwise equivalence between the Legendre dual curve of `y = f(x)` and the graph of
`realLegendreConvexOn I f` at `p = deriv f t`. -/
theorem dualCurve_id_eq_realLegendreConvexOn {I : Set ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hI : IsOpen I) (hf : StrictConvexOn ℝ I f) (hfd : DifferentiableOn ℝ f I) (ht : t ∈ I) :
    dualCurve id f t = !₂[deriv f t, realLegendreConvexOn I f (deriv f t)] := by
  rw [dualCurve_apply, dualX_id_apply, realLegendreConvexOn_deriv_eq_dualY hI hf hfd ht]

/-- For a strictly convex differentiable function `f` on an open domain `I`, the dual curve image
`dualCurve id f '' I` equals the graph of `realLegendreConvexOn I f` over `deriv f '' I`. -/
theorem image_dualCurve_eq_graph_realLegendreConvexOn {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I) (hf : StrictConvexOn ℝ I f) (hfd : DifferentiableOn ℝ f I) :
    dualCurve id f '' I =
      {q : EuclideanSpace ℝ (Fin 2) |
        q 0 ∈ deriv f '' I ∧ q 1 = realLegendreConvexOn I f (q 0)} := by
  ext q
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    rw [dualCurve_apply_zero, dualCurve_apply_one, dualX_id_apply,
      realLegendreConvexOn_deriv_eq_dualY hI hf hfd ht]
    exact ⟨⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨⟨t, ht, hq0⟩, hq1⟩
    refine ⟨t, ht, ?_⟩
    rw [dualCurve_id_eq_realLegendreConvexOn hI hf hfd ht]
    ext i; fin_cases i <;> [exact hq0; (dsimp; rw [hq1, hq0])]

/-! ### Strictly Concave Case -/

/-- A `C²` function on a convex set `I ⊆ ℝ` with strictly negative second derivative is strictly
concave on `I`. -/
theorem strictConcaveOn_of_iteratedDeriv_two_neg {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Convex ℝ I) (hf : ContDiffOn ℝ 2 f I)
    (hf2 : ∀ x ∈ I, iteratedDeriv 2 f x < 0) :
    StrictConcaveOn ℝ I f := by
  refine strictConcaveOn_of_deriv2_neg' hI hf.continuousOn fun x hx ↦ ?_
  have h2 : (deriv^[2] f) x = iteratedDeriv 2 f x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rfl
  rw [h2]
  exact hf2 x hx

/-- On an open convex set `I`, a `C²` function with `iteratedDeriv 2 f x < 0` has a regular dual
curve at every point of `I` and is strictly concave on `I`. -/
theorem dualCurve_graph_isRegularAt_and_strictConcaveOn_of_iteratedDeriv_two_neg
    {I : Set ℝ} {f : ℝ → ℝ} (hI : Convex ℝ I) (hIo : IsOpen I) (hf : ContDiffOn ℝ 2 f I)
    (hf2 : ∀ x ∈ I, iteratedDeriv 2 f x < 0) :
    (∀ x ∈ I, IsRegularAt (dualCurve id f) x) ∧ StrictConcaveOn ℝ I f :=
  ⟨fun x hx ↦ (dualCurve_graph_isRegularAt_iff (hf.contDiffAt (hIo.mem_nhds hx))).mpr
    (hf2 x hx).ne, strictConcaveOn_of_iteratedDeriv_two_neg hI hf hf2⟩

/-- If `f` is strictly concave and differentiable on an open set `I ⊆ ℝ`, then `deriv f` is
strictly antitone on `I`. -/
theorem strictAntiOn_deriv_of_strictConcaveOn {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I) (hf : StrictConcaveOn ℝ I f) (hfd : DifferentiableOn ℝ f I) :
    StrictAntiOn (deriv f) I :=
  hf.strictAntiOn_deriv fun x hx ↦ (hfd x hx).differentiableAt (hI.mem_nhds hx)

/-- If `f` is strictly concave and differentiable on an open set `I ⊆ ℝ`, then `deriv f` is
injective on `I`. -/
theorem injOn_deriv_of_strictConcaveOn {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I) (hf : StrictConcaveOn ℝ I f) (hfd : DifferentiableOn ℝ f I) :
    Set.InjOn (deriv f) I :=
  (strictAntiOn_deriv_of_strictConcaveOn hI hf hfd).injOn

/-- Strict unique-maximizer inequality for `x ↦ f x - x * deriv f t` on `I` when `f` is strictly
concave and differentiable on an open set `I`. -/
theorem sub_mul_deriv_lt_of_strictConcaveOn {I : Set ℝ} {f : ℝ → ℝ} {t x : ℝ}
    (hI : IsOpen I) (hf : StrictConcaveOn ℝ I f) (hfd : DifferentiableOn ℝ f I)
    (ht : t ∈ I) (hx : x ∈ I) (hxt : x ≠ t) :
    f x - x * deriv f t < f t - t * deriv f t := by
  have hdt : DifferentiableAt ℝ f t := (hfd t ht).differentiableAt (hI.mem_nhds ht)
  rcases hxt.lt_or_gt with hlt | hgt
  · have hsl := hf.deriv_lt_slope hx ht hlt hdt
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at hsl
    linarith
  · have hsl := hf.slope_lt_deriv ht hx hgt hdt
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt)] at hsl
    linarith

/-- Global upper bound `f x - x * deriv f t ≤ f t - t * deriv f t` on `I` for a concave
differentiable function on an open set `I`. -/
theorem sub_mul_deriv_le_of_concaveOn {I : Set ℝ} {f : ℝ → ℝ} {t x : ℝ}
    (hI : IsOpen I) (hf : ConcaveOn ℝ I f) (hfd : DifferentiableOn ℝ f I)
    (ht : t ∈ I) (hx : x ∈ I) :
    f x - x * deriv f t ≤ f t - t * deriv f t := by
  have hdt : DifferentiableAt ℝ f t := (hfd t ht).differentiableAt (hI.mem_nhds ht)
  rcases lt_trichotomy x t with hlt | rfl | hgt
  · have hsl := hf.deriv_le_slope hx ht hlt hdt
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hsl
    linarith
  · exact le_rfl
  · have hsl := hf.slope_le_deriv ht hx hgt hdt
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hsl
    linarith

/-- At `p = deriv f t` with `t ∈ I`, the concave Legendre infimum `realLegendreConcaveOn I f p`
equals `t * deriv f t - f t`. -/
theorem realLegendreConcaveOn_deriv_eq {I : Set ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hI : IsOpen I) (hf : StrictConcaveOn ℝ I f) (hfd : DifferentiableOn ℝ f I) (ht : t ∈ I) :
    realLegendreConcaveOn I f (deriv f t) = t * deriv f t - f t := by
  rw [realLegendreConcaveOn_apply]
  refine IsLeast.csInf_eq ⟨⟨t, ht, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hle := sub_mul_deriv_le_of_concaveOn hI hf.concaveOn hfd ht hx
  linarith

/-- At `t ∈ I`, `realLegendreConcaveOn I f (deriv f t)` coincides with the dual-curve ordinate
`dualY id f t`. -/
theorem realLegendreConcaveOn_deriv_eq_dualY {I : Set ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hI : IsOpen I) (hf : StrictConcaveOn ℝ I f) (hfd : DifferentiableOn ℝ f I) (ht : t ∈ I) :
    realLegendreConcaveOn I f (deriv f t) = dualY id f t := by
  rw [realLegendreConcaveOn_deriv_eq hI hf hfd ht, dualY_id_apply]

/-- Pointwise equivalence between the Legendre dual curve of `y = f(x)` and the graph of
`realLegendreConcaveOn I f` at `p = deriv f t` for a strictly concave differentiable function on an
open set `I`. -/
theorem dualCurve_id_eq_realLegendreConcaveOn {I : Set ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hI : IsOpen I) (hf : StrictConcaveOn ℝ I f) (hfd : DifferentiableOn ℝ f I) (ht : t ∈ I) :
    dualCurve id f t = !₂[deriv f t, realLegendreConcaveOn I f (deriv f t)] := by
  rw [dualCurve_apply, dualX_id_apply, realLegendreConcaveOn_deriv_eq_dualY hI hf hfd ht]

/-- For a strictly concave differentiable function `f` on an open domain `I`, the dual curve image
`dualCurve id f '' I` equals the graph of `realLegendreConcaveOn I f` over `deriv f '' I`. -/
theorem image_dualCurve_eq_graph_realLegendreConcaveOn {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I) (hf : StrictConcaveOn ℝ I f) (hfd : DifferentiableOn ℝ f I) :
    dualCurve id f '' I =
      {q : EuclideanSpace ℝ (Fin 2) |
        q 0 ∈ deriv f '' I ∧ q 1 = realLegendreConcaveOn I f (q 0)} := by
  ext q
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    rw [dualCurve_apply_zero, dualCurve_apply_one, dualX_id_apply,
      realLegendreConcaveOn_deriv_eq_dualY hI hf hfd ht]
    exact ⟨⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨⟨t, ht, hq0⟩, hq1⟩
    refine ⟨t, ht, ?_⟩
    rw [dualCurve_id_eq_realLegendreConcaveOn hI hf hfd ht]
    ext i; fin_cases i <;> [exact hq0; (dsimp; rw [hq1, hq0])]

/-- For a strictly concave differentiable function `f` on an open domain `I` and `t ∈ I`, the
infimum `sInf ((fun x ↦ x * deriv f t - f x) '' I)` equals the dual ordinate `dualY id f t`. -/
theorem csInf_mul_sub_eq_dualY_of_strictConcaveOn {I : Set ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hI : IsOpen I) (hf : StrictConcaveOn ℝ I f) (hfd : DifferentiableOn ℝ f I) (ht : t ∈ I) :
    sInf ((fun x ↦ x * deriv f t - f x) '' I) = dualY id f t := by
  rw [← realLegendreConcaveOn_apply]
  exact realLegendreConcaveOn_deriv_eq_dualY hI hf hfd ht

/-! ### Behavior Outside the Derivative Range and Errata Counterexamples -/

/-- Counterexample showing that for the smooth strictly convex parabola `f(x) = x²` and `p = 0` in
`Set.range (deriv f)`, the auxiliary function `F(x) = x * 0 - x²` is strictly concave rather than
convex. -/
theorem errata_auxFunction_not_convex :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ x ^ 2) ∧
      StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) ∧
      (0 : ℝ) ∈ Set.range (deriv (fun x : ℝ ↦ x ^ 2)) ∧
      StrictConcaveOn ℝ Set.univ (fun x : ℝ ↦ x * 0 - x ^ 2) ∧
      ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ x * 0 - x ^ 2) := by
  have hsc : StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) :=
    Even.strictConvexOn_pow (by decide) (by decide)
  refine ⟨contDiff_id.pow 2, hsc, ⟨0, by simp⟩,
    strictConcaveOn_mul_sub_of_strictConvexOn hsc 0, fun hconv ↦ ?_⟩
  have hmid := hconv.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  norm_num at hmid

/-- Counterexample showing that for the smooth strictly convex function `f = Real.exp` and slope
`p = 0`, the auxiliary function `F(y) = y * 0 - exp y` has no critical point (`0` is outside
`Set.range (deriv Real.exp)`), yet `legendreFunctionConvexOn Set.univ Real.exp 0 = 0` is finite
rather than `⊤`. -/
theorem errata_legendre_exp_zero_finite :
    ContDiff ℝ (⊤ : ℕ∞) Real.exp ∧
      StrictConvexOn ℝ Set.univ Real.exp ∧
      (∀ x : ℝ, 0 < iteratedDeriv 2 Real.exp x) ∧
      (0 : ℝ) ∉ Set.range (deriv Real.exp) ∧
      (∀ x : ℝ, deriv (fun y : ℝ ↦ y * 0 - Real.exp y) x ≠ 0) ∧
      legendreFunctionConvexOn Set.univ Real.exp 0 = (0 : EReal) ∧
      realLegendreConvexOn Set.univ Real.exp 0 = 0 := by
  refine ⟨Real.contDiff_exp, strictConvexOn_exp, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp,
      Real.deriv_exp]
    exact Real.exp_pos x
  · rintro ⟨x, hx⟩
    rw [Real.deriv_exp] at hx
    exact (Real.exp_pos x).ne' hx
  · intro x
    have hd1 : HasDerivAt (fun y : ℝ ↦ y * 0) 0 x := by
      simpa using (hasDerivAt_id x).mul_const (0 : ℝ)
    have hd : HasDerivAt (fun y : ℝ ↦ y * 0 - Real.exp y) (0 - Real.exp x) x :=
      hd1.sub (Real.hasDerivAt_exp x)
    rw [hd.deriv, zero_sub]
    exact neg_ne_zero.mpr (Real.exp_pos x).ne'
  · have hle : legendreFunctionConvexOn Set.univ Real.exp 0 ≤ ((0 : ℝ) : EReal) := by
      rw [legendreFunctionConvexOn_apply]
      refine TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun x ↦ ?_
      rw [extendOutsideDomain_of_mem _ (Set.mem_univ x), LinearMap.mul_apply', ← EReal.coe_sub]
      exact EReal.coe_le_coe_iff.mpr (by linarith [Real.exp_pos x])
    have hge : ∀ ε : ℝ, 0 < ε →
        ((-ε : ℝ) : EReal) ≤ legendreFunctionConvexOn Set.univ Real.exp 0 := fun ε hε ↦ by
      rw [legendreFunctionConvexOn_apply]
      have h := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
        (extendOutsideDomain Set.univ Real.exp) (Real.log ε) 0
      rwa [extendOutsideDomain_of_mem _ (Set.mem_univ _), LinearMap.mul_apply', ← EReal.coe_sub,
        mul_zero, zero_sub, Real.exp_log hε] at h
    cases hL : legendreFunctionConvexOn Set.univ Real.exp 0 using EReal.rec with
    | bot =>
      have h1 := hge 1 one_pos
      rw [hL] at h1
      exact absurd (le_bot_iff.mp h1) (EReal.coe_ne_bot _)
    | coe r =>
      rw [hL, EReal.coe_le_coe_iff] at hle
      rw [← EReal.coe_zero]
      refine congrArg (fun u : ℝ ↦ (u : EReal)) (le_antisymm hle ?_)
      by_contra hlt
      push Not at hlt
      have hhalf := hge (-r / 2) (by linarith)
      rw [hL, EReal.coe_le_coe_iff] at hhalf
      linarith
    | top =>
      rw [hL] at hle
      exact absurd (top_le_iff.mp hle) (EReal.coe_ne_top 0)
  · rw [realLegendreConvexOn_apply]
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
      ⟨-1, 0, Set.mem_univ 0, by simp⟩ ?_ ?_
    · rintro _ ⟨x, -, rfl⟩
      linarith [Real.exp_pos x]
    · intro w hw
      refine ⟨w / 2, ⟨Real.log (-w / 2), Set.mem_univ _, ?_⟩, by linarith⟩
      dsimp only
      rw [mul_zero, zero_sub, Real.exp_log (by linarith)]
      ring

/-- At `p = 0`, `legendreFunctionConvexOn Set.univ Real.exp 0` is not `⊤` and `0` lies on the
boundary `closure (Set.range (deriv Real.exp)) \ Set.range (deriv Real.exp)`. -/
theorem legendre_exp_zero_ne_top_and_mem_closure :
    legendreFunctionConvexOn Set.univ Real.exp 0 ≠ ⊤ ∧
      (0 : ℝ) ∈ closure (Set.range (deriv Real.exp)) := by
  refine ⟨by
    rw [errata_legendre_exp_zero_finite.2.2.2.2.2.1, ← EReal.coe_zero]
    exact EReal.coe_ne_top 0, ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨ε / 2, ⟨Real.log (ε / 2), ?_⟩, ?_⟩
  · rw [Real.deriv_exp, Real.exp_log (half_pos hε)]
  · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hε)]
    linarith

private lemma legendreFunctionConvexOn_univ_eq_top_of_unbounded {f : ℝ → ℝ} {p : ℝ}
    (hub : ∀ M : ℝ, ∃ x : ℝ, M ≤ x * p - f x) :
    legendreFunctionConvexOn Set.univ f p = ⊤ := by
  have hM : ∀ M : ℝ, ((M : ℝ) : EReal) ≤ legendreFunctionConvexOn Set.univ f p := fun M ↦ by
    obtain ⟨x, hx⟩ := hub M
    rw [legendreFunctionConvexOn_apply]
    have h := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
      (extendOutsideDomain Set.univ f) x p
    rw [extendOutsideDomain_of_mem _ (Set.mem_univ x), LinearMap.mul_apply', ← EReal.coe_sub] at h
    exact (EReal.coe_le_coe_iff.mpr hx).trans h
  cases hL : legendreFunctionConvexOn Set.univ f p using EReal.rec with
  | bot =>
    have h0 := hM 0
    rw [hL] at h0
    exact absurd (le_bot_iff.mp h0) (EReal.coe_ne_bot 0)
  | coe r =>
    have hr := hM (r + 1)
    rw [hL, EReal.coe_le_coe_iff] at hr
    linarith
  | top => rfl

/-- Sharp divergence theorem: if `f : ℝ → ℝ` is differentiable on `ℝ` and `p` lies outside the
closure of `Set.range (deriv f)`, then `legendreFunctionConvexOn Set.univ f p = ⊤`. -/
theorem legendreFunctionConvexOn_univ_eq_top_of_not_mem_closure {f : ℝ → ℝ} {p : ℝ}
    (hfd : Differentiable ℝ f) (hp : p ∉ closure (Set.range (deriv f))) :
    legendreFunctionConvexOn Set.univ f p = ⊤ := by
  rw [Metric.mem_closure_iff] at hp
  push Not at hp
  obtain ⟨ε, hε, hdist⟩ := hp
  have hgap : ∀ x : ℝ, ε ≤ |p - deriv f x| := fun x ↦ by
    simpa [Real.dist_eq] using hdist (deriv f x) ⟨x, rfl⟩
  have hne : ∀ x ∈ (Set.univ : Set ℝ), deriv f x ≠ p := fun x _ heq ↦ by
    have hg := hgap x
    rw [heq, sub_self, abs_zero] at hg
    linarith
  have hdarboux := hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne convex_univ
    (fun x _ ↦ (hfd x).hasDerivAt.hasDerivWithinAt) hne
  refine legendreFunctionConvexOn_univ_eq_top_of_unbounded fun M ↦ ?_
  rcases hdarboux with hlt | hgt
  · have hbound : ∀ x : ℝ, deriv f x ≤ p - ε := fun x ↦ by
      have hxlt := hlt x (Set.mem_univ x)
      have hxgap := hgap x
      rw [abs_of_pos (sub_pos.mpr hxlt)] at hxgap
      linarith
    let x : ℝ := max 0 ((M + f 0) / ε)
    have hx0 : 0 ≤ x := le_max_left 0 _
    have hMx : M + f 0 ≤ ε * x := by
      have hdiv : (M + f 0) / ε ≤ x := le_max_right 0 _
      rwa [div_le_iff₀ hε, mul_comm] at hdiv
    have hmvt := image_sub_le_mul_sub_of_deriv_le hfd hbound hx0
    exact ⟨x, by linarith⟩
  · have hbound : ∀ x : ℝ, p + ε ≤ deriv f x := fun x ↦ by
      have hxgt := hgt x (Set.mem_univ x)
      have hxgap := hgap x
      rw [abs_of_neg (sub_neg.mpr hxgt)] at hxgap
      linarith
    let u : ℝ := max 0 ((M + f 0) / ε)
    have hu0 : -u ≤ (0 : ℝ) := neg_nonpos.mpr (le_max_left 0 _)
    have hMu : M + f 0 ≤ ε * u := by
      have hdiv : (M + f 0) / ε ≤ u := le_max_right 0 _
      rwa [div_le_iff₀ hε, mul_comm] at hdiv
    have hmvt := mul_sub_le_image_sub_of_le_deriv hfd hbound hu0
    exact ⟨-u, by linarith⟩

/-! ### Multivariable Generalization on Real Inner Product Spaces -/

/-- Supporting hyperplane inequality `f t + ⟪p, x - t⟫_ℝ ≤ f x` for a globally convex function on
a real inner product space with Fréchet derivative `innerSL ℝ p` at `t`. -/
theorem add_inner_sub_le_of_convexOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {t p : E} (hf : ConvexOn ℝ Set.univ f) (hft : HasFDerivAt f (innerSL ℝ p) t)
    (x : E) :
    f t + ⟪p, x - t⟫_ℝ ≤ f x := by
  let g : ℝ → ℝ := f ∘ fun s ↦ t + s • (x - t)
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
    have hlin : t + (a • s₁ + b • s₂) • (x - t) =
        a • (t + s₁ • (x - t)) + b • (t + s₂ • (x - t)) := by
      simp only [smul_eq_mul, smul_add, add_smul, mul_smul]
      calc t + (a • s₁ • (x - t) + b • s₂ • (x - t))
          = (a + b) • t + (a • s₁ • (x - t) + b • s₂ • (x - t)) := by rw [hab, one_smul]
        _ = a • t + a • s₁ • (x - t) + (b • t + b • s₂ • (x - t)) := by
            rw [add_smul]; abel
    dsimp only [g, Function.comp_apply]
    rw [hlin]
    exact hf.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hline : HasDerivAt (fun s : ℝ ↦ t + s • (x - t)) (x - t) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - t)).const_add t
  have hft0 : HasFDerivAt f (innerSL ℝ p) (t + (0 : ℝ) • (x - t)) := by simpa using hft
  have hg_deriv : HasDerivAt g ⟪p, x - t⟫_ℝ 0 :=
    (hft0.comp_hasDerivAt 0 hline).congr_deriv (innerSL_apply_apply ℝ p (x - t))
  have hsl := hg_conv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one
    hg_deriv
  rw [slope_def_field] at hsl
  have hg1 : g 1 = f x := by simp [g]
  have hg0 : g 0 = f t := by simp [g]
  rw [hg1, hg0] at hsl
  linarith

/-- Strict supporting hyperplane inequality `f t + ⟪p, x - t⟫_ℝ < f x` for `x ≠ t` when `f` is
strictly convex on a real inner product space with Fréchet derivative `innerSL ℝ p` at `t`. -/
theorem add_inner_sub_lt_of_strictConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {t p x : E}
    (hf : StrictConvexOn ℝ Set.univ f) (hft : HasFDerivAt f (innerSL ℝ p) t) (hxt : x ≠ t) :
    f t + ⟪p, x - t⟫_ℝ < f x := by
  let g : ℝ → ℝ := f ∘ fun s ↦ t + s • (x - t)
  have hg_sconv : StrictConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun s₁ _ s₂ _ hs₁₂ a b ha hb hab ↦ ?_⟩
    have hlin : t + (a • s₁ + b • s₂) • (x - t) =
        a • (t + s₁ • (x - t)) + b • (t + s₂ • (x - t)) := by
      simp only [smul_eq_mul, smul_add, add_smul, mul_smul]
      calc t + (a • s₁ • (x - t) + b • s₂ • (x - t))
          = (a + b) • t + (a • s₁ • (x - t) + b • s₂ • (x - t)) := by rw [hab, one_smul]
        _ = a • t + a • s₁ • (x - t) + (b • t + b • s₂ • (x - t)) := by
            rw [add_smul]; abel
    have hne_pt : t + s₁ • (x - t) ≠ t + s₂ • (x - t) := fun heq ↦ by
      have hsmul : (s₁ - s₂) • (x - t) = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact add_left_cancel heq
      rcases smul_eq_zero.mp hsmul with hs0 | hxt0
      · exact hs₁₂ (sub_eq_zero.mp hs0)
      · exact hxt (sub_eq_zero.mp hxt0)
    dsimp only [g, Function.comp_apply]
    rw [hlin]
    exact hf.2 (Set.mem_univ _) (Set.mem_univ _) hne_pt ha hb hab
  have hline : HasDerivAt (fun s : ℝ ↦ t + s • (x - t)) (x - t) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - t)).const_add t
  have hft0 : HasFDerivAt f (innerSL ℝ p) (t + (0 : ℝ) • (x - t)) := by simpa using hft
  have hg_deriv : HasDerivAt g ⟪p, x - t⟫_ℝ 0 :=
    (hft0.comp_hasDerivAt 0 hline).congr_deriv (innerSL_apply_apply ℝ p (x - t))
  have hsl := hg_sconv.lt_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one
    hg_deriv
  rw [slope_def_field] at hsl
  have hg1 : g 1 = f x := by simp [g]
  have hg0 : g 0 = f t := by simp [g]
  rw [hg1, hg0] at hsl
  linarith

/-- Global upper bound `⟪x, p⟫_ℝ - f x ≤ ⟪t, p⟫_ℝ - f t` on any real inner product space for a
convex function `f` with Fréchet derivative `innerSL ℝ p` at `t`. -/
theorem inner_sub_le_of_convexOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {t p : E} (hf : ConvexOn ℝ Set.univ f) (hft : HasFDerivAt f (innerSL ℝ p) t)
    (x : E) :
    ⟪x, p⟫_ℝ - f x ≤ ⟪t, p⟫_ℝ - f t := by
  have h := add_inner_sub_le_of_convexOn hf hft x
  rw [inner_sub_right, ← real_inner_comm p x, ← real_inner_comm p t] at h
  linarith

/-- Strict maximizer bound `⟪x, p⟫_ℝ - f x < ⟪t, p⟫_ℝ - f t` for `x ≠ t` on any real inner product
space when `f` is strictly convex with Fréchet derivative `innerSL ℝ p` at `t`. -/
theorem inner_sub_lt_of_strictConvexOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {t p x : E} (hf : StrictConvexOn ℝ Set.univ f)
    (hft : HasFDerivAt f (innerSL ℝ p) t) (hxt : x ≠ t) :
    ⟪x, p⟫_ℝ - f x < ⟪t, p⟫_ℝ - f t := by
  have h := add_inner_sub_lt_of_strictConvexOn hf hft hxt
  rw [inner_sub_right, ← real_inner_comm p x, ← real_inner_comm p t] at h
  linarith

/-- Uniqueness of the point `t` with Fréchet derivative `innerSL ℝ p` for a strictly convex
function on a real inner product space. -/
theorem eq_of_hasFDerivAt_innerSL_of_strictConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {p t₁ t₂ : E}
    (hf : StrictConvexOn ℝ Set.univ f)
    (h₁ : HasFDerivAt f (innerSL ℝ p) t₁) (h₂ : HasFDerivAt f (innerSL ℝ p) t₂) :
    t₁ = t₂ := by
  by_contra hne
  have hlt₁ := inner_sub_lt_of_strictConvexOn hf h₁ (Ne.symm hne)
  have hlt₂ := inner_sub_lt_of_strictConvexOn hf h₂ hne
  linarith

/-- Fenchel–Legendre conjugate identity `f*(p) = ⟪t, p⟫_ℝ - f t` on any real inner product space
for a convex function `f : E → ℝ` with Fréchet derivative `innerSL ℝ p` at `t`. -/
theorem fenchelConjugate_inner_eq_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {t p : E}
    (hf : ConvexOn ℝ Set.univ f) (hft : HasFDerivAt f (innerSL ℝ p) t) :
    TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (f x : EReal)) p =
      ((⟪t, p⟫_ℝ - f t : ℝ) : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_) ?_
  · rw [innerₗ_apply_apply, ← EReal.coe_sub]
    exact EReal.coe_le_coe_iff.mpr (inner_sub_le_of_convexOn hf hft x)
  · have h := TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun x ↦ (f x : EReal)) t p
    rwa [innerₗ_apply_apply, ← EReal.coe_sub] at h

/-- Fenchel–Legendre conjugate identity `f*(p) = ⟪t, p⟫_ℝ - f t` on any real inner product space
for a strictly convex function `f : E → ℝ` with Fréchet derivative `innerSL ℝ p` at `t`. -/
theorem fenchelConjugate_inner_eq_of_strictConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {t p : E}
    (hf : StrictConvexOn ℝ Set.univ f) (hft : HasFDerivAt f (innerSL ℝ p) t) :
    TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (f x : EReal)) p =
      ((⟪t, p⟫_ℝ - f t : ℝ) : EReal) :=
  fenchelConjugate_inner_eq_of_convexOn hf.convexOn hft

/-- Hilbert-space specialization of `fenchelConjugate_inner_eq_of_strictConvex` expressed via
`HasGradientAt f p t`. -/
theorem fenchelConjugate_inner_eq_of_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {t p : E}
    (hf : StrictConvexOn ℝ Set.univ f) (hft : HasGradientAt f p t) :
    TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (f x : EReal)) p =
      ((⟪t, p⟫_ℝ - f t : ℝ) : EReal) := by
  have hdual : InnerProductSpace.toDual ℝ E p = innerSL ℝ p := by
    ext v; rfl
  exact fenchelConjugate_inner_eq_of_strictConvex hf (hdual ▸ hft.hasFDerivAt)

/-- Real multivariable convex Legendre supremum identity
`sup_{x : E} (⟪x, p⟫_ℝ - f x) = ⟪t, p⟫_ℝ - f t` on a real inner product space. -/
theorem sSup_inner_sub_eq_of_convexOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {t p : E} (hf : ConvexOn ℝ Set.univ f) (hft : HasFDerivAt f (innerSL ℝ p) t) :
    sSup (Set.range fun x : E ↦ ⟪x, p⟫_ℝ - f x) = ⟪t, p⟫_ℝ - f t := by
  refine IsGreatest.csSup_eq ⟨⟨t, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact inner_sub_le_of_convexOn hf hft x

/-- Real multivariable concave Legendre infimum identity
`inf_{x : E} (⟪x, p⟫_ℝ - f x) = ⟪t, p⟫_ℝ - f t` on a real inner product space. -/
theorem sInf_inner_sub_eq_of_concaveOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {t p : E}
    (hf : ConcaveOn ℝ Set.univ f) (hft : HasFDerivAt f (innerSL ℝ p) t) :
    sInf (Set.range fun x : E ↦ ⟪x, p⟫_ℝ - f x) = ⟪t, p⟫_ℝ - f t := by
  have hneg : HasFDerivAt (-f) (innerSL ℝ (-p)) t := by
    rw [map_neg]
    exact hft.neg
  refine IsLeast.csInf_eq ⟨⟨t, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hle := inner_sub_le_of_convexOn hf.neg hneg x
  simp only [inner_neg_right, Pi.neg_apply, sub_neg_eq_add] at hle
  dsimp only
  linarith

end Papers.arxiv_2512_22943
