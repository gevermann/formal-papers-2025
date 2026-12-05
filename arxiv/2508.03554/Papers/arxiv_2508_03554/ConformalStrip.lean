module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Cieślak, Piotr Kokocki,
   Przemysław Kosewski, "Uniqueness problem for Prandtl spirals", arXiv:2508.03554,
   https://arxiv.org/abs/2508.03554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Order.Bounds.Defs
public import TauCeti.Analysis.Complex.VerticalStrip.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Conformal Strip and Logarithmic Spiral Geometry

This module formalizes the geometry of single and multi-branched logarithmic spirals
(Prandtl spirals) in `ℂ`, the winding-number functions `J(r, θ)` and `J(r, θ, k)`, and the
explicit biholomorphic conformal mapping `f(z) = exp((1 - a i) z)` between an infinite vertical
strip `S` and the complement `R` of a logarithmic spiral (as well as its restriction between
the slit strip `S_F` and the complement `R_F` of a finite family of concentric logarithmic
spirals).

## Main declarations

* Vertical strips and strip period (on canonical `Complex.HadamardThreeLines.verticalStrip` and
  `Complex.HadamardThreeLines.verticalClosedStrip`):
  `spiralStripWidth`, `spiralPeriod`, `mul_spiralPeriod`, `closure_verticalStrip`, `singleStrip`.
* Logarithmic spiral curves, complements, nullity, and openness:
  `singleSpiralCurve`, `spiralCurve`, `hasDerivAt_spiralCurve`, `norm_deriv_spiralCurve`,
  `spiralCurve_injective`, `singleSpiral`, `singleSpiralComplement`, `multiSpiral`,
  `multiSpiralComplement`, `volume_range_spiralCurve_eq_zero`,
  `volume_singleSpiral_union_zero`, `volume_multiSpiral_union_zero`,
  `isClosed_range_spiralCurve_union_zero`, `isOpen_singleSpiralComplement`,
  `isOpen_multiSpiralComplement`.
* Winding number indices:
  `windingIndex`, `singleWindingIndex`, `isLeast_windingIndex`, `isLeast_singleWindingIndex`,
  `windingIndex_add_two_pi_mul_int`, `windingIndex_bounds`.
* Biholomorphic strip-to-spiral mapping and inverse:
  `stripToSpiralMap`, `spiralToStripMap`, `spiralToStripMap_polar`,
  `stripToSpiralMap_mem_singleSpiralComplement`, `stripToSpiralMap_injOn`,
  `spiralToStripMap_mem_singleStrip`, `stripToSpiralMap_spiralToStripMap`,
  `spiralToStripMap_stripToSpiralMap`, `stripToSpiralMap_bijOn`,
  `hasDerivAt_stripToSpiralMap`, `differentiable_stripToSpiralMap`,
  `hasDerivAt_spiralToStripMap`, `continuousOn_spiralToStripMap`,
  `differentiableOn_spiralToStripMap`.
* Asymptotic decay and boundary periodicity:
  `norm_stripToSpiralMap`, `tendsto_stripToSpiralMap_zero_uniform`,
  `tendsto_spiralToStripMap_im_atBot`, `stripToSpiralMap_add_period`,
  `stripToSpiralMap_leftEdge`, `stripToSpiralMap_rightEdge`.
* Multi-spiral strip decomposition and winding-number shift identity:
  `stripLine`, `stripAxisBound`, `stripLess`, `multiStrip`, `isOpen_multiStrip`,
  `multiSubStrip`, `pairwise_disjoint_multiSubStrip`, `multiStrip_eq_iUnion_multiSubStrip`,
  `stripToSpiralMap_stripLine`, `bijOn_stripToSpiralMap_multiStrip`,
  `windingIndex_sub_single_add_one`, `windingIndex_sub_single_add_one_of_mem_multiSpiralComplement`.

## Source correspondence

In `Prandtl_conformal_508.tex` (arXiv:2508.03554v1):

* Section 1, `\label{def-j}`: `singleWindingIndex`, `isLeast_singleWindingIndex`,
  `singleSpiralCurve`, `singleSpiral`, `singleSpiralComplement`.
* Section 2, Lemma 2.1: `singleStrip`, `stripToSpiralMap`,
  `spiralToStripMap`, `stripToSpiralMap_bijOn`, `hasDerivAt_stripToSpiralMap`,
  `hasDerivAt_spiralToStripMap`, `differentiable_stripToSpiralMap`,
  `differentiableOn_spiralToStripMap`.
* Section 2, Corollary 2.2: `tendsto_stripToSpiralMap_zero_uniform`,
  `tendsto_spiralToStripMap_im_atBot`.
* Section 2, Remark 2.3: `spiralPeriod`, `stripToSpiralMap_add_period`,
  `stripToSpiralMap_leftEdge`, `stripToSpiralMap_rightEdge`.
* Section 6: `spiralCurve`, `multiSpiral`, `multiSpiralComplement`, `stripLine`,
  `multiStrip`, `multiSubStrip`, `stripToSpiralMap_stripLine`,
  `bijOn_stripToSpiralMap_multiStrip`.
* Section 8, Lemma 8.1: `windingIndex`, `stripLess`,
  `windingIndex_sub_single_add_one`,
  `windingIndex_sub_single_add_one_of_mem_multiSpiralComplement`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex.HadamardThreeLines Filter MeasureTheory Set TauCeti.Complex.HadamardThreeLines Topology

namespace Papers.arxiv_2508_03554

noncomputable section

private lemma re_ofReal_add_ofReal_mul_I (x y : ℝ) :
    ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp

private lemma im_ofReal_add_ofReal_mul_I (x y : ℝ) :
    ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp

private lemma one_sub_mul_I_mul_rect (a x y : ℝ) :
    (1 - (a : ℂ) * Complex.I) * ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((x + a * y : ℝ) : ℂ) + ((y - a * x : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.mul_re]
  · simp [Complex.mul_im]; ring

private lemma one_sub_mul_I_mul (a : ℝ) (z : ℂ) :
    (1 - (a : ℂ) * Complex.I) * z =
      ((z.re + a * z.im : ℝ) : ℂ) + ((z.im - a * z.re : ℝ) : ℂ) * Complex.I := by
  conv_lhs => rw [← Complex.re_add_im z]
  exact one_sub_mul_I_mul_rect a z.re z.im

private lemma cexp_rect_eq_iff (x₁ y₁ x₂ y₂ : ℝ) :
    Complex.exp ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I) =
      Complex.exp ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I) ↔
      x₁ = x₂ ∧ ∃ k : ℤ, y₁ = y₂ + 2 * Real.pi * (k : ℝ) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    have hk' : (x₁ : ℂ) + (y₁ : ℂ) * Complex.I =
        (x₂ : ℂ) + ((y₂ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
      rw [hk]; push_cast; ring
    have hre := congrArg Complex.re hk'
    have him := congrArg Complex.im hk'
    rw [re_ofReal_add_ofReal_mul_I, re_ofReal_add_ofReal_mul_I] at hre
    rw [im_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I] at him
    exact ⟨hre, k, him⟩
  · rintro ⟨rfl, k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast; ring

/-! ### Vertical strips and strip period -/

/-- The width `2 * π * a / (1 + a ^ 2)` of the conformal vertical strip associated with
the logarithmic spiral parameter `a`. -/
def spiralStripWidth (a : ℝ) : ℝ := 2 * Real.pi * a / (1 + a ^ 2)

theorem spiralStripWidth_def (a : ℝ) :
    spiralStripWidth a = 2 * Real.pi * a / (1 + a ^ 2) := rfl

theorem spiralStripWidth_pos {a : ℝ} (ha : 0 < a) : 0 < spiralStripWidth a := by
  rw [spiralStripWidth_def]; positivity

theorem spiralStripWidth_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ spiralStripWidth a := by
  rw [spiralStripWidth_def]; positivity

theorem spiralStripWidth_ne_zero {a : ℝ} (ha : a ≠ 0) : spiralStripWidth a ≠ 0 := by
  rw [spiralStripWidth_def]
  have hden : 1 + a ^ 2 ≠ 0 := by positivity
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ha) hden

/-- The complex period `-2πa/(1+a^2) + 2πi/(1+a^2)` identifying the two vertical boundary
edges of the conformal strip under `stripToSpiralMap a`. -/
def spiralPeriod (a : ℝ) : ℂ :=
  -(spiralStripWidth a : ℂ) + (2 * Real.pi / (1 + a ^ 2) : ℝ) * Complex.I

theorem spiralPeriod_def (a : ℝ) :
    spiralPeriod a = -(spiralStripWidth a : ℂ) + (2 * Real.pi / (1 + a ^ 2) : ℝ) * Complex.I := rfl

@[simp]
theorem spiralPeriod_re (a : ℝ) : (spiralPeriod a).re = -spiralStripWidth a := by
  rw [spiralPeriod_def, ← Complex.ofReal_neg, re_ofReal_add_ofReal_mul_I]

@[simp]
theorem spiralPeriod_im (a : ℝ) : (spiralPeriod a).im = 2 * Real.pi / (1 + a ^ 2) := by
  rw [spiralPeriod_def, ← Complex.ofReal_neg, im_ofReal_add_ofReal_mul_I]

/-- Multiplying the strip period by `1 - a * i` produces `2 * π * i`. -/
theorem mul_spiralPeriod (a : ℝ) :
    (1 - (a : ℂ) * Complex.I) * spiralPeriod a = 2 * Real.pi * Complex.I := by
  have hden : 1 + a ^ 2 ≠ 0 := by positivity
  rw [spiralPeriod_def, ← Complex.ofReal_neg, one_sub_mul_I_mul_rect, spiralStripWidth_def,
    show (2 * Real.pi * Complex.I : ℂ) = ((0 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
  apply Complex.ext
  · rw [re_ofReal_add_ofReal_mul_I, re_ofReal_add_ofReal_mul_I]; field_simp; ring
  · rw [im_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I]; field_simp; ring

theorem convex_verticalStrip (x₀ x₁ : ℝ) : Convex ℝ (verticalStrip x₀ x₁) :=
  (convex_Ioo x₀ x₁).is_linear_preimage Complex.reCLM.toLinearMap.isLinear

theorem isClosed_verticalClosedStrip (x₀ x₁ : ℝ) : IsClosed (verticalClosedStrip x₀ x₁) :=
  isClosed_Icc.preimage Complex.continuous_re

theorem convex_verticalClosedStrip (x₀ x₁ : ℝ) : Convex ℝ (verticalClosedStrip x₀ x₁) :=
  (convex_Icc x₀ x₁).is_linear_preimage Complex.reCLM.toLinearMap.isLinear

theorem closure_verticalStrip {x₀ x₁ : ℝ} (h : x₀ < x₁) :
    closure (verticalStrip x₀ x₁) = verticalClosedStrip x₀ x₁ := by
  have hpre : verticalStrip x₀ x₁ = Complex.re ⁻¹' Ioo x₀ x₁ := rfl
  have hpreCl : verticalClosedStrip x₀ x₁ = Complex.re ⁻¹' Icc x₀ x₁ := rfl
  rw [hpre, Complex.closure_preimage_re, closure_Ioo h.ne, hpreCl]

/-- The open conformal vertical strip `(-2πa/(1+a^2), 0) × i ℝ` corresponding to a single
logarithmic spiral. -/
def singleStrip (a : ℝ) : Set ℂ := verticalStrip (-spiralStripWidth a) 0

theorem singleStrip_def (a : ℝ) :
    singleStrip a = verticalStrip (-spiralStripWidth a) 0 := rfl

@[simp]
theorem mem_singleStrip_iff {a : ℝ} {z : ℂ} :
    z ∈ singleStrip a ↔ -spiralStripWidth a < z.re ∧ z.re < 0 := Iff.rfl

theorem isOpen_singleStrip (a : ℝ) : IsOpen (singleStrip a) :=
  isOpen_verticalStrip (-spiralStripWidth a) 0

theorem convex_singleStrip (a : ℝ) : Convex ℝ (singleStrip a) :=
  convex_verticalStrip (-spiralStripWidth a) 0

theorem closure_singleStrip {a : ℝ} (ha : 0 < a) :
    closure (singleStrip a) = verticalClosedStrip (-spiralStripWidth a) 0 :=
  closure_verticalStrip (neg_lt_zero.mpr (spiralStripWidth_pos ha))

/-! ### Logarithmic spiral curves, complements, nullity, and openness -/

/-- The standard logarithmic spiral parametrization `θ ↦ exp(a θ) exp(i θ)`. -/
def singleSpiralCurve (a θ : ℝ) : ℂ :=
  Real.exp (a * θ) * Complex.exp (θ * Complex.I)

theorem singleSpiralCurve_def (a θ : ℝ) :
    singleSpiralCurve a θ = Real.exp (a * θ) * Complex.exp (θ * Complex.I) := rfl

@[simp]
theorem norm_singleSpiralCurve (a θ : ℝ) : ‖singleSpiralCurve a θ‖ = Real.exp (a * θ) := by
  rw [singleSpiralCurve_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem singleSpiralCurve_ne_zero (a θ : ℝ) : singleSpiralCurve a θ ≠ 0 := fun h ↦
  (Real.exp_pos (a * θ)).ne' (by simpa [norm_singleSpiralCurve] using congrArg norm h)

/-- The rotated logarithmic spiral parametrization `θ ↦ exp(a (θ - θₘ)) exp(i θ)`. -/
def spiralCurve (a θₘ θ : ℝ) : ℂ :=
  Real.exp (a * (θ - θₘ)) * Complex.exp (θ * Complex.I)

theorem spiralCurve_def (a θₘ θ : ℝ) :
    spiralCurve a θₘ θ = Real.exp (a * (θ - θₘ)) * Complex.exp (θ * Complex.I) := rfl

@[simp]
theorem spiralCurve_zero (a : ℝ) : spiralCurve a 0 = singleSpiralCurve a := by
  ext θ; simp [spiralCurve_def, singleSpiralCurve_def]

@[simp]
theorem norm_spiralCurve (a θₘ θ : ℝ) :
    ‖spiralCurve a θₘ θ‖ = Real.exp (a * (θ - θₘ)) := by
  rw [spiralCurve_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem spiralCurve_ne_zero (a θₘ θ : ℝ) : spiralCurve a θₘ θ ≠ 0 := fun h ↦
  (Real.exp_pos (a * (θ - θₘ))).ne' (by simpa [norm_spiralCurve] using congrArg norm h)

theorem spiralCurve_injective {a : ℝ} (ha : a ≠ 0) (θₘ : ℝ) :
    Function.Injective (spiralCurve a θₘ) := by
  intro θ₁ θ₂ h
  have hnorm := congrArg norm h
  rw [norm_spiralCurve, norm_spiralCurve] at hnorm
  have hsub := mul_left_cancel₀ ha (Real.exp_injective hnorm)
  linarith

private lemma spiralCurve_eq_cexp (a θₘ θ : ℝ) :
    spiralCurve a θₘ θ = Complex.exp (((a * (θ - θₘ) : ℝ) : ℂ) + (θ : ℂ) * Complex.I) := by
  rw [spiralCurve_def, Complex.ofReal_exp, ← Complex.exp_add]

theorem hasDerivAt_spiralCurve (a θₘ θ : ℝ) :
    HasDerivAt (spiralCurve a θₘ) (((a : ℂ) + Complex.I) * spiralCurve a θₘ θ) θ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ ((a : ℂ) + Complex.I) * (t : ℂ) - ((a * θₘ : ℝ) : ℂ))
      ((a : ℂ) + Complex.I) θ := by
    simpa using (((Complex.ofRealCLM.hasDerivAt).const_mul ((a : ℂ) + Complex.I)).sub_const
      ((a * θₘ : ℝ) : ℂ))
  refine (hlin.cexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [spiralCurve_eq_cexp]; congr 1; push_cast; ring
  · rw [spiralCurve_eq_cexp, mul_comm]; congr 2; push_cast; ring

theorem deriv_spiralCurve (a θₘ θ : ℝ) :
    deriv (spiralCurve a θₘ) θ = ((a : ℂ) + Complex.I) * spiralCurve a θₘ θ :=
  (hasDerivAt_spiralCurve a θₘ θ).deriv

theorem norm_deriv_spiralCurve (a θₘ θ : ℝ) :
    ‖deriv (spiralCurve a θₘ) θ‖ = Real.sqrt (1 + a ^ 2) * Real.exp (a * (θ - θₘ)) := by
  rw [deriv_spiralCurve, norm_mul, norm_spiralCurve, Complex.norm_def, Complex.normSq_apply]
  simp [add_comm, pow_two]

/-- The single logarithmic spiral `Σ`. -/
def singleSpiral (a : ℝ) : Set ℂ := Set.range (singleSpiralCurve a)

theorem singleSpiral_def (a : ℝ) : singleSpiral a = Set.range (singleSpiralCurve a) := rfl

@[simp]
theorem mem_singleSpiral_iff {a : ℝ} {z : ℂ} :
    z ∈ singleSpiral a ↔ ∃ θ : ℝ, singleSpiralCurve a θ = z := Iff.rfl

/-- The exterior complement `C \ (Σ ∪ {0})` of the single logarithmic spiral. -/
def singleSpiralComplement (a : ℝ) : Set ℂ := {z : ℂ | z ≠ 0 ∧ z ∉ singleSpiral a}

theorem singleSpiralComplement_def (a : ℝ) :
    singleSpiralComplement a = {z : ℂ | z ≠ 0 ∧ z ∉ singleSpiral a} := rfl

@[simp]
theorem mem_singleSpiralComplement_iff {a : ℝ} {z : ℂ} :
    z ∈ singleSpiralComplement a ↔ z ≠ 0 ∧ z ∉ singleSpiral a := Iff.rfl

/-- The union `Σ_F = ⋃ m, Σ_m` of concentric logarithmic spirals with phase angles `θ`. -/
def multiSpiral (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) : Set ℂ :=
  ⋃ m : Fin M, Set.range (spiralCurve a (θ m))

theorem multiSpiral_def (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) :
    multiSpiral a θ = ⋃ m : Fin M, Set.range (spiralCurve a (θ m)) := rfl

@[simp]
theorem mem_multiSpiral_iff {a : ℝ} {M : ℕ} {θ : Fin M → ℝ} {z : ℂ} :
    z ∈ multiSpiral a θ ↔ ∃ m : Fin M, z ∈ Set.range (spiralCurve a (θ m)) := mem_iUnion

/-- The exterior complement `R_F = C \ (Σ_F ∪ {0})` of a finite family of concentric spirals. -/
def multiSpiralComplement (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ z ∉ multiSpiral a θ}

theorem multiSpiralComplement_def (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) :
    multiSpiralComplement a θ = {z : ℂ | z ≠ 0 ∧ z ∉ multiSpiral a θ} := rfl

@[simp]
theorem mem_multiSpiralComplement_iff {a : ℝ} {M : ℕ} {θ : Fin M → ℝ} {z : ℂ} :
    z ∈ multiSpiralComplement a θ ↔ z ≠ 0 ∧ z ∉ multiSpiral a θ := Iff.rfl

/-- Each logarithmic spiral curve has two-dimensional Lebesgue measure zero. -/
theorem volume_range_spiralCurve_eq_zero {a θₘ : ℝ} :
    volume (Set.range (spiralCurve a θₘ)) = 0 := by
  let S : Submodule ℝ ℂ := LinearMap.ker Complex.imCLM.toLinearMap
  have hSne : S ≠ ⊤ := fun htop ↦ by
    have hI : Complex.I ∈ S := htop ▸ Submodule.mem_top
    simp [S] at hI
  let F : ℂ → ℂ := fun z ↦ spiralCurve a θₘ (Complex.reCLM z)
  have hcurve : Differentiable ℝ (spiralCurve a θₘ) := fun t ↦
    (hasDerivAt_spiralCurve a θₘ t).differentiableAt
  have hFdiff : Differentiable ℝ F := hcurve.comp Complex.reCLM.differentiable
  have himg : F '' (S : Set ℂ) = Set.range (spiralCurve a θₘ) := by
    ext w
    refine ⟨by rintro ⟨z, -, rfl⟩; exact ⟨Complex.reCLM z, rfl⟩,
      by rintro ⟨t, rfl⟩; exact ⟨(t : ℂ), by simp [S], by simp [F]⟩⟩
  rw [← himg]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    hFdiff.differentiableOn (Measure.addHaar_submodule volume S hSne)

theorem volume_singleSpiral_union_zero {a : ℝ} : volume (singleSpiral a ∪ {0}) = 0 := by
  rw [singleSpiral_def, ← spiralCurve_zero a]
  exact measure_union_null volume_range_spiralCurve_eq_zero (measure_singleton 0)

theorem volume_multiSpiral_union_zero {a : ℝ} {M : ℕ} (θ : Fin M → ℝ) :
    volume (multiSpiral a θ ∪ {0}) = 0 := by
  refine measure_union_null ?_ (measure_singleton 0)
  rw [multiSpiral_def]
  exact measure_iUnion_null fun _ ↦ volume_range_spiralCurve_eq_zero

/-- The union of any logarithmic spiral curve with `{0}` is closed in `ℂ`. -/
theorem isClosed_range_spiralCurve_union_zero {a θₘ : ℝ} :
    IsClosed (Set.range (spiralCurve a θₘ) ∪ {0}) := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hrange : Set.range (spiralCurve 0 θₘ) = Metric.sphere (0 : ℂ) 1 := by
      ext z
      refine ⟨by rintro ⟨θ, rfl⟩; simp, fun hz ↦ ⟨Complex.arg z, ?_⟩⟩
      rw [mem_sphere_zero_iff_norm] at hz
      rw [spiralCurve_def, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul]
      simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
    rw [hrange]
    exact Metric.isClosed_sphere.union isClosed_singleton
  · rw [← isSeqClosed_iff_isClosed]
    intro u z hu hlim
    by_cases hz : z = 0
    · exact Or.inr hz
    · left
      have hev_eq : ∀ᶠ n in atTop, u n = spiralCurve a θₘ (θₘ + Real.log ‖u n‖ / a) := by
        refine (hlim.eventually_ne hz).mono fun n hn ↦ ?_
        rcases hu n with ⟨t, ht⟩ | hn0
        · have hnorm : ‖u n‖ = Real.exp (a * (t - θₘ)) := by rw [← ht, norm_spiralCurve]
          have hlog : Real.log ‖u n‖ = a * (t - θₘ) := by rw [hnorm, Real.log_exp]
          have ht_eq : t = θₘ + Real.log ‖u n‖ / a := by
            rw [hlog, mul_div_cancel_left₀ _ ha]; ring
          conv_lhs => rw [← ht, ht_eq]
        · exact False.elim (hn hn0)
      have hcont : Continuous (spiralCurve a θₘ) :=
        continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_spiralCurve a θₘ t).continuousAt
      have hlog_lim : Tendsto (fun n ↦ θₘ + Real.log ‖u n‖ / a) atTop
          (𝓝 (θₘ + Real.log ‖z‖ / a)) :=
        tendsto_const_nhds.add
          (((Real.continuousAt_log (norm_ne_zero_iff.mpr hz)).tendsto.comp hlim.norm).div_const a)
      have hlim2 : Tendsto u atTop (𝓝 (spiralCurve a θₘ (θₘ + Real.log ‖z‖ / a))) :=
        (hcont.continuousAt.tendsto.comp hlog_lim).congr' (hev_eq.mono fun _ h ↦ h.symm)
      exact ⟨θₘ + Real.log ‖z‖ / a, (tendsto_nhds_unique hlim hlim2).symm⟩

theorem isClosed_singleSpiral_union_zero (a : ℝ) : IsClosed (singleSpiral a ∪ {0}) := by
  rw [singleSpiral_def, ← spiralCurve_zero a]
  exact isClosed_range_spiralCurve_union_zero

theorem isOpen_singleSpiralComplement (a : ℝ) : IsOpen (singleSpiralComplement a) := by
  have heq : singleSpiralComplement a = (singleSpiral a ∪ {0})ᶜ := by
    ext z; simp [singleSpiralComplement_def, not_or]
  rw [heq]
  exact (isClosed_singleSpiral_union_zero a).isOpen_compl

theorem isClosed_multiSpiral_union_zero {a : ℝ} {M : ℕ} (θ : Fin M → ℝ) :
    IsClosed (multiSpiral a θ ∪ {0}) := by
  have heq : multiSpiral a θ ∪ {0} =
      {0} ∪ ⋃ m : Fin M, (Set.range (spiralCurve a (θ m)) ∪ {0}) := by
    ext z
    simp only [multiSpiral_def, mem_union, mem_singleton_iff, mem_iUnion]
    exact ⟨by rintro (⟨m, hm⟩ | rfl); exacts [Or.inr ⟨m, Or.inl hm⟩, Or.inl rfl],
      by rintro (rfl | ⟨m, hm | rfl⟩); exacts [Or.inr rfl, Or.inl ⟨m, hm⟩, Or.inr rfl]⟩
  rw [heq]
  exact isClosed_singleton.union
    (isClosed_iUnion_of_finite fun _ ↦ isClosed_range_spiralCurve_union_zero)

theorem isOpen_multiSpiralComplement {a : ℝ} {M : ℕ} (θ : Fin M → ℝ) :
    IsOpen (multiSpiralComplement a θ) := by
  have heq : multiSpiralComplement a θ = (multiSpiral a θ ∪ {0})ᶜ := by
    ext z; simp [multiSpiralComplement_def, not_or]
  rw [heq]
  exact (isClosed_multiSpiral_union_zero θ).isOpen_compl

/-! ### Winding number indices -/

/-- The shifted spiral winding index `J(r, θ, θₘ)`, equal to the least integer `j` such that
`a * (2 * π * j + θₘ - θ) + log r > 0` when `a > 0` and `r > 0`. -/
def windingIndex (a r θ θₘ : ℝ) : ℤ :=
  Int.floor ((θ - θₘ - Real.log r / a) / (2 * Real.pi)) + 1

theorem windingIndex_def (a r θ θₘ : ℝ) :
    windingIndex a r θ θₘ = Int.floor ((θ - θₘ - Real.log r / a) / (2 * Real.pi)) + 1 := rfl

/-- The winding index `J(r, θ) = J(r, θ, 0)` for the standard logarithmic spiral. -/
def singleWindingIndex (a r θ : ℝ) : ℤ := windingIndex a r θ 0

theorem singleWindingIndex_def (a r θ : ℝ) :
    singleWindingIndex a r θ = windingIndex a r θ 0 := rfl

private lemma winding_ineq_iff {a r θ θₘ : ℝ} (ha : 0 < a) (j : ℤ) :
    0 < a * (2 * Real.pi * (j : ℝ) + θₘ - θ) + Real.log r ↔
      (θ - θₘ - Real.log r / a) / (2 * Real.pi) < (j : ℝ) := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  constructor
  · intro h
    rw [div_lt_iff₀ h2pi]
    have h1 := div_pos h ha
    rw [add_div, mul_div_cancel_left₀ _ ha.ne'] at h1
    linarith
  · intro h
    rw [div_lt_iff₀ h2pi] at h
    have h2 : 0 < a * (2 * Real.pi * (j : ℝ) + θₘ - θ + Real.log r / a) := mul_pos ha (by linarith)
    have h3 : a * (2 * Real.pi * (j : ℝ) + θₘ - θ + Real.log r / a) =
        a * (2 * Real.pi * (j : ℝ) + θₘ - θ) + Real.log r := by field_simp [ha.ne']
    rwa [← h3]

theorem isLeast_windingIndex {a r : ℝ} (ha : 0 < a) (θ θₘ : ℝ) :
    IsLeast {j : ℤ | 0 < a * (2 * Real.pi * (j : ℝ) + θₘ - θ) + Real.log r}
      (windingIndex a r θ θₘ) := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [mem_ofPred_eq, winding_ineq_iff ha, windingIndex_def, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one _
  · rw [mem_ofPred_eq, winding_ineq_iff ha] at hj
    exact Int.add_one_le_iff.mpr (Int.floor_lt.mpr hj)

theorem isLeast_singleWindingIndex {a : ℝ} (ha : 0 < a) (r θ : ℝ) :
    IsLeast {j : ℤ | 0 < a * (2 * Real.pi * (j : ℝ) - θ) + Real.log r}
      (singleWindingIndex a r θ) := by
  simpa [singleWindingIndex_def, add_zero] using isLeast_windingIndex ha θ 0

theorem windingIndex_add_two_pi_mul_int (a r θ θₘ : ℝ) (k : ℤ) :
    windingIndex a r (θ + 2 * Real.pi * (k : ℝ)) θₘ = windingIndex a r θ θₘ + k := by
  rw [windingIndex_def, windingIndex_def]
  have h2pi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have harg : (θ + 2 * Real.pi * (k : ℝ) - θₘ - Real.log r / a) / (2 * Real.pi) =
      (θ - θₘ - Real.log r / a) / (2 * Real.pi) + (k : ℝ) := by field_simp; ring
  rw [harg, Int.floor_add_intCast]; ring

theorem singleWindingIndex_add_two_pi_mul_int (a r θ : ℝ) (k : ℤ) :
    singleWindingIndex a r (θ + 2 * Real.pi * (k : ℝ)) = singleWindingIndex a r θ + k :=
  windingIndex_add_two_pi_mul_int a r θ 0 k

theorem windingIndex_bounds {a : ℝ} (ha : 0 < a) (r θ θₘ : ℝ) :
    0 < a * (2 * Real.pi * (windingIndex a r θ θₘ : ℝ) + θₘ - θ) + Real.log r ∧
      a * (2 * Real.pi * (windingIndex a r θ θₘ : ℝ) + θₘ - θ) + Real.log r ≤ 2 * Real.pi * a := by
  refine ⟨(isLeast_windingIndex ha θ θₘ).1, ?_⟩
  have h1 : 2 * Real.pi * ((windingIndex a r θ θₘ : ℝ) - 1) ≤ θ - θₘ - Real.log r / a := by
    rw [windingIndex_def, Int.cast_add, Int.cast_one, add_sub_cancel_right]
    exact (le_div_iff₀' Real.two_pi_pos).mp (Int.floor_le _)
  have h2 := mul_le_mul_of_nonneg_left h1 ha.le
  have h3 : a * (θ - θₘ - Real.log r / a) = a * (θ - θₘ) - Real.log r := by field_simp [ha.ne']
  rw [h3] at h2
  linarith

theorem singleWindingIndex_bounds {a : ℝ} (ha : 0 < a) (r θ : ℝ) :
    0 < a * (2 * Real.pi * (singleWindingIndex a r θ : ℝ) - θ) + Real.log r ∧
      a * (2 * Real.pi * (singleWindingIndex a r θ : ℝ) - θ) + Real.log r ≤ 2 * Real.pi * a := by
  simpa [singleWindingIndex_def, add_zero] using windingIndex_bounds ha r θ 0

private lemma spiral_mem_iff_eq_two_pi_mul {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (θ : ℝ) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ singleSpiral a ↔
      a * (2 * Real.pi * (singleWindingIndex a r θ : ℝ) - θ) + Real.log r = 2 * Real.pi * a := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hlog : Real.log r = a * φ := by
      have hn := congrArg norm hφ
      rw [norm_singleSpiralCurve, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Complex.norm_exp_ofReal_mul_I, mul_one] at hn
      rw [← hn, Real.log_exp]
    have hexp : Complex.exp ((φ : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')
        (by rw [← hφ, singleSpiralCurve_def, ← hlog, Real.exp_log hr])
    rw [← zero_add ((φ : ℂ) * Complex.I), ← zero_add ((θ : ℂ) * Complex.I),
      show (0 : ℂ) = ((0 : ℝ) : ℂ) by rfl, cexp_rect_eq_iff] at hexp
    rcases hexp with ⟨-, k, hφ_eq⟩
    have hfrac : (θ - Real.log r / a) / (2 * Real.pi) = (-k : ℤ) := by
      rw [hlog, hφ_eq, mul_div_cancel_left₀ _ ha.ne']
      have h2pi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
      push_cast; field_simp; ring
    have hwind : singleWindingIndex a r θ = -k + 1 := by
      rw [singleWindingIndex_def, windingIndex_def, sub_zero, hfrac, Int.floor_intCast]
    rw [hwind, hlog, hφ_eq]; push_cast; ring
  · intro heq
    refine ⟨θ - 2 * Real.pi * ((singleWindingIndex a r θ : ℝ) - 1), ?_⟩
    have hlog_eq : a * (θ - 2 * Real.pi * ((singleWindingIndex a r θ : ℝ) - 1)) =
        Real.log r := by linarith
    have hr_eq : r = Real.exp (a * (θ - 2 * Real.pi * ((singleWindingIndex a r θ : ℝ) - 1))) := by
      rw [hlog_eq, Real.exp_log hr]
    rw [singleSpiralCurve_def, ← hr_eq]
    congr 1
    have hexp : ((θ - 2 * Real.pi * ((singleWindingIndex a r θ : ℝ) - 1) : ℝ) : ℂ) * Complex.I =
        (θ : ℂ) * Complex.I +
          ((-(singleWindingIndex a r θ - 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### Conformal strip-to-spiral mapping and inverse -/

/-- The holomorphic map `z ↦ exp((1 - a i) z)` sending the open vertical strip `singleStrip a`
biholomorphically onto the logarithmic spiral complement `singleSpiralComplement a`. -/
def stripToSpiralMap (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((1 - (a : ℂ) * Complex.I) * z)

theorem stripToSpiralMap_def (a : ℝ) (z : ℂ) :
    stripToSpiralMap a z = Complex.exp ((1 - (a : ℂ) * Complex.I) * z) := rfl

/-- The explicit inverse mapping `f⁻¹` from `singleSpiralComplement a` onto `singleStrip a`. -/
def spiralToStripMap (a : ℝ) (z : ℂ) : ℂ :=
  (((Real.log ‖z‖ -
      a * (Complex.arg z - 2 * Real.pi * ((singleWindingIndex a ‖z‖ (Complex.arg z) : ℝ) - 1))) /
      (1 + a ^ 2) : ℝ) : ℂ) +
    (((Complex.arg z + a * Real.log ‖z‖ -
        2 * Real.pi * ((singleWindingIndex a ‖z‖ (Complex.arg z) : ℝ) - 1)) /
        (1 + a ^ 2) : ℝ) : ℂ) * Complex.I

theorem spiralToStripMap_def (a : ℝ) (z : ℂ) :
    spiralToStripMap a z =
      (((Real.log ‖z‖ - a * (Complex.arg z -
          2 * Real.pi * ((singleWindingIndex a ‖z‖ (Complex.arg z) : ℝ) - 1))) /
          (1 + a ^ 2) : ℝ) : ℂ) +
        (((Complex.arg z + a * Real.log ‖z‖ -
            2 * Real.pi * ((singleWindingIndex a ‖z‖ (Complex.arg z) : ℝ) - 1)) /
            (1 + a ^ 2) : ℝ) : ℂ) * Complex.I := rfl

theorem spiralToStripMap_re (a : ℝ) (z : ℂ) :
    (spiralToStripMap a z).re =
      (Real.log ‖z‖ -
        a * (Complex.arg z - 2 * Real.pi * ((singleWindingIndex a ‖z‖ (Complex.arg z) : ℝ) - 1))) /
        (1 + a ^ 2) := by
  rw [spiralToStripMap_def, re_ofReal_add_ofReal_mul_I]

theorem spiralToStripMap_im (a : ℝ) (z : ℂ) :
    (spiralToStripMap a z).im =
      (Complex.arg z + a * Real.log ‖z‖ -
        2 * Real.pi * ((singleWindingIndex a ‖z‖ (Complex.arg z) : ℝ) - 1)) /
        (1 + a ^ 2) := by
  rw [spiralToStripMap_def, im_ofReal_add_ofReal_mul_I]

/-- Polar-coordinate invariance of `spiralToStripMap`: for any `r > 0` and any real angle `θ`
(not necessarily in `(-π, π]`), `spiralToStripMap a (r * exp(i θ))` is given by the exact polar
formula using `r`, `θ`, and `singleWindingIndex a r θ`. -/
theorem spiralToStripMap_polar (a : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    spiralToStripMap a ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (((Real.log r -
          a * (θ - 2 * Real.pi * ((singleWindingIndex a r θ : ℝ) - 1))) /
          (1 + a ^ 2) : ℝ) : ℂ) +
        (((θ + a * Real.log r -
            2 * Real.pi * ((singleWindingIndex a r θ : ℝ) - 1)) /
            (1 + a ^ 2) : ℝ) : ℂ) * Complex.I := by
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hnorm : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_eq : (r : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    calc (r : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) =
          (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by rw [hnorm]
      _ = z := Complex.norm_mul_exp_arg_mul_I z
  have hexp : Complex.exp ((Complex.arg z : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') hz_eq
  rw [← zero_add ((Complex.arg z : ℂ) * Complex.I), ← zero_add ((θ : ℂ) * Complex.I),
    show (0 : ℂ) = ((0 : ℝ) : ℂ) by rfl, cexp_rect_eq_iff] at hexp
  rcases hexp with ⟨-, k, harg⟩
  have hwind : singleWindingIndex a ‖z‖ (Complex.arg z) = singleWindingIndex a r θ + k := by
    rw [hnorm, harg, singleWindingIndex_add_two_pi_mul_int]
  rw [spiralToStripMap_def]
  congr 1
  · congr 2; rw [hwind, harg, hnorm]; push_cast; ring
  · congr 2; rw [hwind, harg, hnorm]; push_cast; ring

/-- `spiralToStripMap a` is a right inverse of `stripToSpiralMap a` on all of `ℂ \ {0}`. -/
theorem stripToSpiralMap_spiralToStripMap_of_ne_zero (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    stripToSpiralMap a (spiralToStripMap a z) = z := by
  have hden : 1 + a ^ 2 ≠ 0 := by positivity
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let θ' : ℝ :=
    Complex.arg z - 2 * Real.pi * ((singleWindingIndex a ‖z‖ (Complex.arg z) : ℝ) - 1)
  have hre : (spiralToStripMap a z).re = (Real.log ‖z‖ - a * θ') / (1 + a ^ 2) :=
    spiralToStripMap_re a z
  have him : (spiralToStripMap a z).im = (θ' + a * Real.log ‖z‖) / (1 + a ^ 2) := by
    rw [spiralToStripMap_im]; dsimp [θ']; ring_nf
  have hmul : (1 - (a : ℂ) * Complex.I) * spiralToStripMap a z =
      (Real.log ‖z‖ : ℂ) + (θ' : ℂ) * Complex.I := by
    rw [one_sub_mul_I_mul, hre, him]
    congr 1
    · congr 1; field_simp; ring
    · congr 2; field_simp; ring
  rw [stripToSpiralMap_def, hmul, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hnorm_pos]
  have hexp : Complex.exp ((θ' : ℂ) * Complex.I) =
      Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
    have harg : (θ' : ℂ) * Complex.I = (Complex.arg z : ℂ) * Complex.I +
        ((-(singleWindingIndex a ‖z‖ (Complex.arg z) - 1) : ℤ) : ℂ) *
          (2 * Real.pi * Complex.I) := by
      dsimp [θ']; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp, Complex.norm_mul_exp_arg_mul_I]

/-- For `a > 0`, `spiralToStripMap a z` lies in the closed strip
`[-spiralStripWidth a, 0] × i ℝ`. -/
theorem spiralToStripMap_mem_verticalClosedStrip {a : ℝ} (ha : 0 < a) (z : ℂ) :
    spiralToStripMap a z ∈ verticalClosedStrip (-spiralStripWidth a) 0 := by
  have hden : 0 < 1 + a ^ 2 := by positivity
  have hb := singleWindingIndex_bounds ha ‖z‖ (Complex.arg z)
  have hnum_eq : Real.log ‖z‖ - a * (Complex.arg z -
        2 * Real.pi * ((singleWindingIndex a ‖z‖ (Complex.arg z) : ℝ) - 1)) =
      (a * (2 * Real.pi * (singleWindingIndex a ‖z‖ (Complex.arg z) : ℝ) - Complex.arg z) +
        Real.log ‖z‖) - 2 * Real.pi * a := by ring
  rw [mem_verticalClosedStrip_iff, spiralToStripMap_re, hnum_eq, spiralStripWidth_def]
  refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (by linarith [hb.2]) hden.le⟩
  rw [show -(2 * Real.pi * a / (1 + a ^ 2)) = (-2 * Real.pi * a) / (1 + a ^ 2) by ring]
  exact div_le_div_of_nonneg_right (by linarith [hb.1]) hden.le

/-- `stripToSpiralMap a` maps `singleStrip a` into `singleSpiralComplement a`. -/
theorem stripToSpiralMap_mem_singleSpiralComplement {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ singleStrip a) : stripToSpiralMap a z ∈ singleSpiralComplement a := by
  rw [mem_singleStrip_iff] at hz
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rintro ⟨θ, hθ⟩
  have heq : Complex.exp (((z.re + a * z.im : ℝ) : ℂ) + ((z.im - a * z.re : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((a * θ : ℝ) : ℂ) + (θ : ℂ) * Complex.I) := by
    rw [← one_sub_mul_I_mul, ← stripToSpiralMap_def, ← hθ, singleSpiralCurve_def,
      Complex.ofReal_exp, ← Complex.exp_add]
  rw [cexp_rect_eq_iff] at heq
  rcases heq with ⟨h1, k, him'⟩
  have hden : 1 + a ^ 2 ≠ 0 := by positivity
  have hx : z.re = -(k : ℝ) * spiralStripWidth a := by
    rw [spiralStripWidth_def]
    have h2 : (1 + a ^ 2) * z.re = -(k : ℝ) * (2 * Real.pi * a) := by
      calc (1 + a ^ 2) * z.re = (z.re + a * z.im) - a * (z.im - a * z.re) := by ring
        _ = a * θ - a * (θ + 2 * Real.pi * (k : ℝ)) := by rw [h1, him']
        _ = -(k : ℝ) * (2 * Real.pi * a) := by ring
    field_simp; linarith
  have hw : 0 < spiralStripWidth a := spiralStripWidth_pos ha
  rw [hx] at hz
  have hk_lt' : (k : ℝ) * spiralStripWidth a < (1 : ℝ) * spiralStripWidth a := by linarith [hz.1]
  have hk_gt' : (0 : ℝ) * spiralStripWidth a < (k : ℝ) * spiralStripWidth a := by linarith [hz.2]
  have hk_lt : k < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hk_lt' hw.le
  have hk_gt : 0 < k := by exact_mod_cast lt_of_mul_lt_mul_right hk_gt' hw.le
  omega

/-- `stripToSpiralMap a` is injective on `singleStrip a`. -/
theorem stripToSpiralMap_injOn (a : ℝ) : Set.InjOn (stripToSpiralMap a) (singleStrip a) := by
  intro z₁ hz₁ z₂ hz₂ heq
  rw [mem_singleStrip_iff] at hz₁ hz₂
  have hw : 0 < spiralStripWidth a := by linarith [hz₁.1, hz₁.2]
  have hexp :
      Complex.exp (((z₁.re + a * z₁.im : ℝ) : ℂ) + ((z₁.im - a * z₁.re : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((z₂.re + a * z₂.im : ℝ) : ℂ) + ((z₂.im - a * z₂.re : ℝ) : ℂ) * Complex.I) := by
    rw [← one_sub_mul_I_mul, ← one_sub_mul_I_mul]; exact heq
  rw [cexp_rect_eq_iff] at hexp
  rcases hexp with ⟨hre, k, him⟩
  have hden : 1 + a ^ 2 ≠ 0 := by positivity
  have hsub_width : z₁.re - z₂.re = -(k : ℝ) * spiralStripWidth a := by
    have hre_diff : (1 + a ^ 2) * (z₁.re - z₂.re) = -(k : ℝ) * (2 * Real.pi * a) := by
      calc (1 + a ^ 2) * (z₁.re - z₂.re) =
            ((z₁.re + a * z₁.im) - (z₂.re + a * z₂.im)) -
              a * ((z₁.im - a * z₁.re) - (z₂.im - a * z₂.re)) := by ring
        _ = 0 - a * (2 * Real.pi * (k : ℝ)) := by rw [hre, him]; ring
        _ = -(k : ℝ) * (2 * Real.pi * a) := by ring
    rw [spiralStripWidth_def]; field_simp; linarith
  have hk_abs : |(k : ℝ)| < 1 := by
    have hlt1 : z₁.re - z₂.re < spiralStripWidth a := by linarith [hz₁.2, hz₂.1]
    have hlt2 : -spiralStripWidth a < z₁.re - z₂.re := by linarith [hz₁.1, hz₂.2]
    rw [hsub_width] at hlt1 hlt2
    exact abs_lt.mpr ⟨by nlinarith [hw], by nlinarith [hw]⟩
  have hk0 : k = 0 := by
    have h1 : (-1 : ℝ) < (k : ℝ) := (abs_lt.mp hk_abs).1
    have h2 : (k : ℝ) < (1 : ℝ) := (abs_lt.mp hk_abs).2
    have h1' : (-1 : ℤ) < k := Int.cast_lt.mp (by exact_mod_cast h1)
    have h2' : k < (1 : ℤ) := Int.cast_lt.mp (by exact_mod_cast h2)
    omega
  subst hk0
  simp only [Int.cast_zero, neg_zero, zero_mul, mul_zero, add_zero] at hsub_width him
  have hzre : z₁.re = z₂.re := sub_eq_zero.mp hsub_width
  apply Complex.ext hzre
  rw [hzre] at him
  linarith

/-- `spiralToStripMap a` maps `singleSpiralComplement a` into `singleStrip a`. -/
theorem spiralToStripMap_mem_singleStrip {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ singleSpiralComplement a) : spiralToStripMap a z ∈ singleStrip a := by
  have hcl := spiralToStripMap_mem_verticalClosedStrip ha z
  rw [mem_verticalClosedStrip_iff] at hcl
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz.1
  have hlt : a * (2 * Real.pi * (singleWindingIndex a ‖z‖ (Complex.arg z) : ℝ) - Complex.arg z) +
      Real.log ‖z‖ < 2 * Real.pi * a := by
    refine lt_of_le_of_ne (singleWindingIndex_bounds ha ‖z‖ (Complex.arg z)).2 fun heq ↦ hz.2 ?_
    rw [← Complex.norm_mul_exp_arg_mul_I z]
    exact (spiral_mem_iff_eq_two_pi_mul ha hnorm_pos (Complex.arg z)).mpr heq
  have hneg_width : -spiralStripWidth a < (spiralToStripMap a z).re := by
    have hden : 0 < 1 + a ^ 2 := by positivity
    rw [spiralToStripMap_re, spiralStripWidth_def]
    have hb := (singleWindingIndex_bounds ha ‖z‖ (Complex.arg z)).1
    have hnum_lt : -2 * Real.pi * a < Real.log ‖z‖ - a * (Complex.arg z -
        2 * Real.pi * ((singleWindingIndex a ‖z‖ (Complex.arg z) : ℝ) - 1)) := by linarith
    have hdiv := div_lt_div_of_pos_right hnum_lt hden
    linarith [show -2 * Real.pi * a / (1 + a ^ 2) = -(2 * Real.pi * a / (1 + a ^ 2)) by ring]
  have hlt0 : (spiralToStripMap a z).re < 0 := by
    rw [spiralToStripMap_re]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  exact ⟨hneg_width, hlt0⟩

theorem stripToSpiralMap_spiralToStripMap (a : ℝ) {z : ℂ} (hz : z ∈ singleSpiralComplement a) :
    stripToSpiralMap a (spiralToStripMap a z) = z :=
  stripToSpiralMap_spiralToStripMap_of_ne_zero a hz.1

/-- `spiralToStripMap a` is a left inverse of `stripToSpiralMap a` on `singleStrip a`. -/
theorem spiralToStripMap_stripToSpiralMap {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ singleStrip a) : spiralToStripMap a (stripToSpiralMap a z) = z := by
  rw [mem_singleStrip_iff] at hz
  have hr : 0 < Real.exp (z.re + a * z.im) := Real.exp_pos _
  have hsplit : stripToSpiralMap a z =
      (Real.exp (z.re + a * z.im) : ℂ) * Complex.exp (((z.im - a * z.re : ℝ) : ℂ) * Complex.I) := by
    rw [stripToSpiralMap_def, one_sub_mul_I_mul, Complex.exp_add, Complex.ofReal_exp]
  rw [hsplit, spiralToStripMap_polar a hr (z.im - a * z.re), Real.log_exp]
  have hden : 1 + a ^ 2 ≠ 0 := by positivity
  have hfrac : ((z.im - a * z.re) - (z.re + a * z.im) / a) / (2 * Real.pi) =
      -z.re / spiralStripWidth a := by
    rw [spiralStripWidth_def]; field_simp [ha.ne']; ring
  have hw : 0 < spiralStripWidth a := spiralStripWidth_pos ha
  have hfloor : Int.floor (-z.re / spiralStripWidth a) = 0 := by
    rw [Int.floor_eq_zero_iff]
    exact ⟨div_nonneg (by linarith [hz.2]) hw.le, (div_lt_one hw).mpr (by linarith [hz.1])⟩
  have hwind : singleWindingIndex a (Real.exp (z.re + a * z.im)) (z.im - a * z.re) = 1 := by
    rw [singleWindingIndex_def, windingIndex_def, sub_zero, Real.log_exp, hfrac, hfloor, zero_add]
  rw [hwind, Int.cast_one, sub_self, mul_zero, sub_zero, sub_zero]
  apply Complex.ext
  · rw [re_ofReal_add_ofReal_mul_I]; field_simp; ring
  · rw [im_ofReal_add_ofReal_mul_I]; field_simp; ring

/-- `stripToSpiralMap a` is a bijection from `singleStrip a` onto `singleSpiralComplement a`. -/
theorem stripToSpiralMap_bijOn {a : ℝ} (ha : 0 < a) :
    Set.BijOn (stripToSpiralMap a) (singleStrip a) (singleSpiralComplement a) :=
  ⟨fun _ hz ↦ stripToSpiralMap_mem_singleSpiralComplement ha hz, stripToSpiralMap_injOn a,
    fun z hz ↦ ⟨spiralToStripMap a z, spiralToStripMap_mem_singleStrip ha hz,
      stripToSpiralMap_spiralToStripMap a hz⟩⟩

/-- `spiralToStripMap a` is a bijection from `singleSpiralComplement a` onto `singleStrip a`. -/
theorem spiralToStripMap_bijOn {a : ℝ} (ha : 0 < a) :
    Set.BijOn (spiralToStripMap a) (singleSpiralComplement a) (singleStrip a) := by
  refine ⟨fun _ hz ↦ spiralToStripMap_mem_singleStrip ha hz, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_,
    fun w hw ↦ ⟨stripToSpiralMap a w, stripToSpiralMap_mem_singleSpiralComplement ha hw,
      spiralToStripMap_stripToSpiralMap ha hw⟩⟩
  have h := congrArg (stripToSpiralMap a) heq
  rwa [stripToSpiralMap_spiralToStripMap a hz₁, stripToSpiralMap_spiralToStripMap a hz₂] at h

theorem hasStrictDerivAt_stripToSpiralMap (a : ℝ) (z : ℂ) :
    HasStrictDerivAt (stripToSpiralMap a)
      ((1 - (a : ℂ) * Complex.I) * stripToSpiralMap a z) z := by
  have hc := ((hasStrictDerivAt_id z).const_mul (1 - (a : ℂ) * Complex.I)).cexp
  exact hc.congr_deriv (by rw [mul_one, mul_comm]; rfl)

theorem hasDerivAt_stripToSpiralMap (a : ℝ) (z : ℂ) :
    HasDerivAt (stripToSpiralMap a) ((1 - (a : ℂ) * Complex.I) * stripToSpiralMap a z) z :=
  (hasStrictDerivAt_stripToSpiralMap a z).hasDerivAt

theorem deriv_stripToSpiralMap (a : ℝ) (z : ℂ) :
    deriv (stripToSpiralMap a) z = (1 - (a : ℂ) * Complex.I) * stripToSpiralMap a z :=
  (hasDerivAt_stripToSpiralMap a z).deriv

theorem deriv_stripToSpiralMap_ne_zero (a : ℝ) (z : ℂ) :
    deriv (stripToSpiralMap a) z ≠ 0 := by
  rw [deriv_stripToSpiralMap]
  refine mul_ne_zero (fun h ↦ ?_) (Complex.exp_ne_zero _)
  have hre := congrArg Complex.re h
  simp at hre

theorem differentiable_stripToSpiralMap (a : ℝ) : Differentiable ℂ (stripToSpiralMap a) :=
  fun z ↦ (hasDerivAt_stripToSpiralMap a z).differentiableAt

theorem differentiableOn_stripToSpiralMap (a : ℝ) (s : Set ℂ) :
    DifferentiableOn ℂ (stripToSpiralMap a) s :=
  (differentiable_stripToSpiralMap a).differentiableOn

/-- `spiralToStripMap a` is strictly complex-differentiable at every point of
`singleSpiralComplement a` with derivative `((1 - a * i) * z)⁻¹`. -/
theorem hasStrictDerivAt_spiralToStripMap {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ singleSpiralComplement a) :
    HasStrictDerivAt (spiralToStripMap a) (((1 - (a : ℂ) * Complex.I) * z)⁻¹) z := by
  let w : ℂ := spiralToStripMap a z
  have hw_mem : w ∈ singleStrip a := spiralToStripMap_mem_singleStrip ha hz
  have hfw : stripToSpiralMap a w = z := stripToSpiralMap_spiralToStripMap a hz
  have hf' : (1 - (a : ℂ) * Complex.I) * stripToSpiralMap a w ≠ 0 := by
    rw [← deriv_stripToSpiralMap]; exact deriv_stripToSpiralMap_ne_zero a w
  have hinv : ∀ᶠ u in 𝓝 w, spiralToStripMap a (stripToSpiralMap a u) = u := by
    filter_upwards [(isOpen_singleStrip a).mem_nhds hw_mem] with u hu
    exact spiralToStripMap_stripToSpiralMap ha hu
  simpa [hfw] using (hasStrictDerivAt_stripToSpiralMap a w).to_local_left_inverse hf' hinv

theorem hasDerivAt_spiralToStripMap {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ singleSpiralComplement a) :
    HasDerivAt (spiralToStripMap a) (((1 - (a : ℂ) * Complex.I) * z)⁻¹) z :=
  (hasStrictDerivAt_spiralToStripMap ha hz).hasDerivAt

theorem deriv_spiralToStripMap {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ singleSpiralComplement a) :
    deriv (spiralToStripMap a) z = ((1 - (a : ℂ) * Complex.I) * z)⁻¹ :=
  (hasDerivAt_spiralToStripMap ha hz).deriv

theorem continuousOn_spiralToStripMap {a : ℝ} (ha : 0 < a) :
    ContinuousOn (spiralToStripMap a) (singleSpiralComplement a) := fun _ hz ↦
  (hasDerivAt_spiralToStripMap ha hz).continuousAt.continuousWithinAt

theorem differentiableOn_spiralToStripMap {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ (spiralToStripMap a) (singleSpiralComplement a) := fun _ hz ↦
  (hasDerivAt_spiralToStripMap ha hz).differentiableAt.differentiableWithinAt

/-! ### Asymptotics and boundary periodicity -/

@[simp]
theorem norm_stripToSpiralMap (a : ℝ) (z : ℂ) :
    ‖stripToSpiralMap a z‖ = Real.exp (z.re + a * z.im) := by
  rw [stripToSpiralMap_def, one_sub_mul_I_mul, Complex.norm_exp, re_ofReal_add_ofReal_mul_I]

/-- Uniform convergence of `stripToSpiralMap a z` to `0` as `z.im → -∞` across the strip. -/
theorem tendsto_stripToSpiralMap_zero_uniform {a : ℝ} (ha : 0 < a) :
    ∀ ε > 0, ∃ Y : ℝ, ∀ z ∈ singleStrip a, z.im ≤ Y → ‖stripToSpiralMap a z‖ < ε := by
  intro ε hε
  refine ⟨Real.log ε / a, fun z hz him ↦ ?_⟩
  rw [mem_singleStrip_iff] at hz
  rw [norm_stripToSpiralMap, ← Real.exp_log hε]
  apply Real.exp_lt_exp.mpr
  have hmul : a * z.im ≤ a * (Real.log ε / a) := mul_le_mul_of_nonneg_left him ha.le
  rw [mul_div_cancel₀ _ ha.ne'] at hmul
  linarith [hz.2]

/-- Uniform convergence of `stripToSpiralMap a z` to `0` on the closed strip as `z.im → -∞`. -/
theorem tendsto_stripToSpiralMap_zero_uniform_closed {a : ℝ} (ha : 0 < a) :
    ∀ ε > 0, ∃ Y : ℝ, ∀ z ∈ verticalClosedStrip (-spiralStripWidth a) 0,
      z.im ≤ Y → ‖stripToSpiralMap a z‖ < ε := by
  intro ε hε
  refine ⟨Real.log (ε / 2) / a, fun z hz him ↦ ?_⟩
  rw [mem_verticalClosedStrip_iff] at hz
  rw [norm_stripToSpiralMap]
  have hle : Real.exp (z.re + a * z.im) ≤ Real.exp (Real.log (ε / 2)) := by
    apply Real.exp_le_exp.mpr
    have hmul : a * z.im ≤ a * (Real.log (ε / 2) / a) := mul_le_mul_of_nonneg_left him ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at hmul
    linarith [hz.2]
  rw [Real.exp_log (half_pos hε)] at hle
  linarith

/-- As `z → 0` inside `singleSpiralComplement a`, the imaginary part of `spiralToStripMap a z`
diverges to `-∞`. -/
theorem tendsto_spiralToStripMap_im_atBot {a : ℝ} (ha : 0 < a) :
    Tendsto (fun z ↦ (spiralToStripMap a z).im) (𝓝[singleSpiralComplement a] 0) atBot := by
  have hnorm_gt : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[singleSpiralComplement a] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_norm.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact norm_pos_iff.mpr hz.1
  have hbound : Tendsto (fun z : ℂ ↦ Real.log ‖z‖ / a + 2 * Real.pi / (1 + a ^ 2))
      (𝓝[singleSpiralComplement a] 0) atBot :=
    ((Real.tendsto_log_nhdsGT_zero.comp hnorm_gt).atBot_div_const ha).atBot_add tendsto_const_nhds
  refine tendsto_atBot_mono' _ ?_ hbound
  filter_upwards [self_mem_nhdsWithin] with z _
  have hden : 0 < 1 + a ^ 2 := by positivity
  have hb := (singleWindingIndex_bounds ha ‖z‖ (Complex.arg z)).1
  have hdiv : -a⁻¹ * Real.log ‖z‖ <
      2 * Real.pi * (singleWindingIndex a ‖z‖ (Complex.arg z) : ℝ) - Complex.arg z := by
    have h1 := mul_lt_mul_of_pos_left hb (inv_pos.mpr ha)
    have h2 : a⁻¹ * (a * (2 * Real.pi * (singleWindingIndex a ‖z‖ (Complex.arg z) : ℝ) -
        Complex.arg z) + Real.log ‖z‖) = 2 * Real.pi *
        (singleWindingIndex a ‖z‖ (Complex.arg z) : ℝ) - Complex.arg z + a⁻¹ * Real.log ‖z‖ := by
      field_simp [ha.ne']
    rw [mul_zero, h2] at h1
    linarith
  rw [spiralToStripMap_im]
  have hdiv2 : ((a + a⁻¹) * Real.log ‖z‖ + 2 * Real.pi) / (1 + a ^ 2) =
      Real.log ‖z‖ / a + 2 * Real.pi / (1 + a ^ 2) := by
    field_simp [ha.ne', hden.ne']; ring
  rw [← hdiv2]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

@[simp]
theorem stripToSpiralMap_add_period (a : ℝ) (z : ℂ) :
    stripToSpiralMap a (z + spiralPeriod a) = stripToSpiralMap a z := by
  rw [stripToSpiralMap_def, mul_add, mul_spiralPeriod, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one, ← stripToSpiralMap_def]

theorem stripToSpiralMap_rightEdge (a : ℝ) :
    stripToSpiralMap a '' {z : ℂ | z.re = 0} = singleSpiral a := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z.im, ?_⟩
    rw [singleSpiralCurve_def, stripToSpiralMap_def, one_sub_mul_I_mul, Complex.exp_add,
      Complex.ofReal_exp, show z.re = 0 from hz, zero_add, mul_zero, sub_zero]
  · rintro ⟨θ, rfl⟩
    refine ⟨(θ : ℂ) * Complex.I, by simp, ?_⟩
    rw [singleSpiralCurve_def, stripToSpiralMap_def, ← zero_add ((θ : ℂ) * Complex.I),
      show (0 : ℂ) = ((0 : ℝ) : ℂ) by rfl, one_sub_mul_I_mul_rect, Complex.exp_add,
      Complex.ofReal_exp]
    simp

theorem stripToSpiralMap_leftEdge (a : ℝ) :
    stripToSpiralMap a '' {z : ℂ | z.re = -spiralStripWidth a} = singleSpiral a := by
  have himg : {z : ℂ | z.re = -spiralStripWidth a} =
      (fun z ↦ z + spiralPeriod a) '' {z : ℂ | z.re = 0} := by
    ext z
    constructor
    · intro hz
      refine ⟨z - spiralPeriod a, ?_, sub_add_cancel z _⟩
      rw [mem_ofPred_eq, Complex.sub_re, spiralPeriod_re, show z.re = -spiralStripWidth a from hz]
      ring
    · rintro ⟨w, hw, rfl⟩
      rw [mem_ofPred_eq, Complex.add_re, show w.re = 0 from hw, zero_add, spiralPeriod_re]
  rw [himg, Set.image_image]
  have hfun : (fun x ↦ stripToSpiralMap a (x + spiralPeriod a)) = stripToSpiralMap a := by
    ext x; exact stripToSpiralMap_add_period a x
  rw [hfun]
  exact stripToSpiralMap_rightEdge a

/-! ### Multi-spiral strip decomposition and winding-number shift identity -/

/-- The vertical line `{z : ℂ | z.re = -a * θₘ / (1 + a ^ 2)}` corresponding to the spiral
with phase angle `θₘ`. -/
def stripLine (a θₘ : ℝ) : Set ℂ := {z : ℂ | z.re = -(a * θₘ / (1 + a ^ 2))}

theorem stripLine_def (a θₘ : ℝ) :
    stripLine a θₘ = {z : ℂ | z.re = -(a * θₘ / (1 + a ^ 2))} := rfl

@[simp]
theorem mem_stripLine_iff {a θₘ : ℝ} {z : ℂ} :
    z ∈ stripLine a θₘ ↔ z.re = -(a * θₘ / (1 + a ^ 2)) := Iff.rfl

theorem isClosed_stripLine (a θₘ : ℝ) : IsClosed (stripLine a θₘ) :=
  isClosed_eq Complex.continuous_re continuous_const

/-- `stripToSpiralMap a` maps `stripLine a θₘ` onto the rotated spiral
`Set.range (spiralCurve a θₘ)`. -/
theorem stripToSpiralMap_stripLine (a θₘ : ℝ) :
    stripToSpiralMap a '' stripLine a θₘ = Set.range (spiralCurve a θₘ) := by
  have hden : 1 + a ^ 2 ≠ 0 := by positivity
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_stripLine_iff] at hz
    refine ⟨z.im + a ^ 2 * θₘ / (1 + a ^ 2), ?_⟩
    rw [stripToSpiralMap_def, one_sub_mul_I_mul, spiralCurve_eq_cexp, hz]
    congr 1; congr 1
    · congr 1; field_simp; ring
    · congr 2; field_simp; ring
  · rintro ⟨φ, rfl⟩
    refine ⟨((-(a * θₘ / (1 + a ^ 2)) : ℝ) : ℂ) +
        ((φ - a ^ 2 * θₘ / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I,
      by rw [mem_stripLine_iff, re_ofReal_add_ofReal_mul_I], ?_⟩
    rw [stripToSpiralMap_def, one_sub_mul_I_mul_rect, spiralCurve_eq_cexp]
    congr 1; congr 1
    · congr 1; field_simp; ring
    · congr 2; field_simp; ring

/-- The horizontal axis boundary `xₘ = -a * θₘ / (1 + a ^ 2)` for `m < M`, and
`-spiralStripWidth a` for `m ≥ M` (used at `m = M`). -/
def stripAxisBound (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) (m : ℕ) : ℝ :=
  if h : m < M then -(a * θ ⟨m, h⟩ / (1 + a ^ 2)) else -spiralStripWidth a

theorem stripAxisBound_def (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) (m : ℕ) :
    stripAxisBound a θ m =
      if h : m < M then -(a * θ ⟨m, h⟩ / (1 + a ^ 2)) else -spiralStripWidth a := rfl

theorem stripAxisBound_of_lt (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) {m : ℕ} (hm : m < M) :
    stripAxisBound a θ m = -(a * θ ⟨m, hm⟩ / (1 + a ^ 2)) := by
  dsimp [stripAxisBound]; split_ifs; rfl

theorem stripAxisBound_of_le (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) {m : ℕ} (hm : M ≤ m) :
    stripAxisBound a θ m = -spiralStripWidth a := by
  dsimp [stripAxisBound]; split_ifs with h
  · exact absurd h (not_lt.mpr hm)
  · rfl

theorem stripAxisBound_lt_of_lt {a : ℝ} (ha : 0 < a) {M : ℕ} {θ : Fin M → ℝ}
    (hmono : StrictMono θ) (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi)
    {m₁ m₂ : ℕ} (h12 : m₁ < m₂) (h2 : m₂ ≤ M) :
    stripAxisBound a θ m₂ < stripAxisBound a θ m₁ := by
  have hden : 0 < 1 + a ^ 2 := by positivity
  have hm₁ : m₁ < M := lt_of_lt_of_le h12 h2
  rw [stripAxisBound_of_lt a θ hm₁]
  rcases eq_or_lt_of_le h2 with rfl | hm₂
  · rw [stripAxisBound_of_le a θ le_rfl, spiralStripWidth_def]
    have hlt : a * θ ⟨m₁, hm₁⟩ < a * (2 * Real.pi) :=
      mul_lt_mul_of_pos_left (hθ_lt ⟨m₁, hm₁⟩) ha
    have hdiv := div_lt_div_of_pos_right hlt hden
    linarith [show a * (2 * Real.pi) / (1 + a ^ 2) = 2 * Real.pi * a / (1 + a ^ 2) by ring]
  · rw [stripAxisBound_of_lt a θ hm₂]
    have hlt : a * θ ⟨m₁, hm₁⟩ < a * θ ⟨m₂, hm₂⟩ :=
      mul_lt_mul_of_pos_left (hmono (Fin.mk_lt_mk.mpr h12)) ha
    have hdiv := div_lt_div_of_pos_right hlt hden
    linarith

/-- The open sub-strip `S_{<l} = {z : ℂ | -2πa/(1+a^2) < z.re < -a θₗ/(1+a^2)}` to the left of
the line `z.re = -a θₗ / (1 + a ^ 2)`. -/
def stripLess (a θₗ : ℝ) : Set ℂ :=
  verticalStrip (-spiralStripWidth a) (-(a * θₗ / (1 + a ^ 2)))

theorem stripLess_def (a θₗ : ℝ) :
    stripLess a θₗ = verticalStrip (-spiralStripWidth a) (-(a * θₗ / (1 + a ^ 2))) := rfl

@[simp]
theorem mem_stripLess_iff {a θₗ : ℝ} {z : ℂ} :
    z ∈ stripLess a θₗ ↔ -spiralStripWidth a < z.re ∧ z.re < -(a * θₗ / (1 + a ^ 2)) := Iff.rfl

theorem isOpen_stripLess (a θₗ : ℝ) : IsOpen (stripLess a θₗ) :=
  isOpen_verticalStrip (-spiralStripWidth a) (-(a * θₗ / (1 + a ^ 2)))

/-- The slit strip `S_F = S \ ⋃_{1 ≤ m < M} ℓₘ` for a family of concentric spirals. -/
def multiStrip (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) : Set ℂ :=
  singleStrip a \ ⋃ (m : Fin M) (_ : 0 < m.val), stripLine a (θ m)

theorem multiStrip_def (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) :
    multiStrip a θ = singleStrip a \ ⋃ (m : Fin M) (_ : 0 < m.val), stripLine a (θ m) := rfl

@[simp]
theorem mem_multiStrip_iff {a : ℝ} {M : ℕ} {θ : Fin M → ℝ} {z : ℂ} :
    z ∈ multiStrip a θ ↔
      z ∈ singleStrip a ∧ ∀ m : Fin M, 0 < m.val → z ∉ stripLine a (θ m) := by
  simp [multiStrip_def]

theorem isOpen_multiStrip (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) : IsOpen (multiStrip a θ) := by
  rw [multiStrip_def]
  exact (isOpen_singleStrip a).sdiff
    (isClosed_iUnion_of_finite fun _ ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_stripLine _ _)

/-- The `m`-th open vertical sub-strip `(x_{m+1}, x_m) × i ℝ` partitioning `multiStrip a θ`. -/
def multiSubStrip (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) : Set ℂ :=
  verticalStrip (stripAxisBound a θ (m.val + 1)) (stripAxisBound a θ m.val)

theorem multiSubStrip_def (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) :
    multiSubStrip a θ m =
      verticalStrip (stripAxisBound a θ (m.val + 1)) (stripAxisBound a θ m.val) := rfl

@[simp]
theorem mem_multiSubStrip_iff {a : ℝ} {M : ℕ} {θ : Fin M → ℝ} {m : Fin M} {z : ℂ} :
    z ∈ multiSubStrip a θ m ↔
      stripAxisBound a θ (m.val + 1) < z.re ∧ z.re < stripAxisBound a θ m.val := Iff.rfl

theorem isOpen_multiSubStrip (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) :
    IsOpen (multiSubStrip a θ m) := isOpen_verticalStrip _ _

theorem convex_multiSubStrip (a : ℝ) {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) :
    Convex ℝ (multiSubStrip a θ m) := convex_verticalStrip _ _

theorem pairwise_disjoint_multiSubStrip {a : ℝ} (ha : 0 < a) {M : ℕ} {θ : Fin M → ℝ}
    (hmono : StrictMono θ) (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi) :
    Pairwise fun m₁ m₂ ↦ Disjoint (multiSubStrip a θ m₁) (multiSubStrip a θ m₂) := by
  intro m₁ m₂ hne
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rw [mem_multiSubStrip_iff] at hz₁ hz₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · rcases eq_or_lt_of_le (show m₁.val + 1 ≤ m₂.val from hlt) with heq | hlt'
    · rw [heq] at hz₁; linarith [hz₁.1, hz₂.2]
    · have hbd := stripAxisBound_lt_of_lt ha hmono hθ_lt hlt' m₂.isLt.le
      linarith [hz₁.1, hz₂.2]
  · rcases eq_or_lt_of_le (show m₂.val + 1 ≤ m₁.val from hlt) with heq | hlt'
    · rw [heq] at hz₂; linarith [hz₂.1, hz₁.2]
    · have hbd := stripAxisBound_lt_of_lt ha hmono hθ_lt hlt' m₁.isLt.le
      linarith [hz₂.1, hz₁.2]

/-- Under `0 = θ 0 < θ 1 < ... < θ (M-1) < 2π`, `multiStrip a θ` is the disjoint union of the
open vertical sub-strips `multiSubStrip a θ m`. -/
theorem multiStrip_eq_iUnion_multiSubStrip {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi) :
    multiStrip a θ = ⋃ m : Fin M, multiSubStrip a θ m := by
  ext z
  constructor
  · intro hz
    rw [mem_multiStrip_iff, mem_singleStrip_iff] at hz
    let S : Finset (Fin M) := Finset.univ.filter fun m ↦ stripAxisBound a θ (m.val + 1) < z.re
    have hS : S.Nonempty := by
      refine ⟨⟨M - 1, Nat.sub_lt hM zero_lt_one⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      change stripAxisBound a θ (M - 1 + 1) < z.re
      rw [Nat.sub_add_cancel hM, stripAxisBound_of_le a θ le_rfl]
      exact hz.1.1
    let m : Fin M := S.min' hS
    have hm_mem : stripAxisBound a θ (m.val + 1) < z.re :=
      (Finset.mem_filter.mp (S.min'_mem hS)).2
    have hm_up : z.re < stripAxisBound a θ m.val := by
      by_cases hm0 : m.val = 0
      · rw [show m = ⟨0, hM⟩ from Fin.ext hm0, stripAxisBound_of_lt a θ hM, hθ₀]
        simpa using hz.1.2
      · have hm_pos : 0 < m.val := Nat.pos_of_ne_zero hm0
        let m' : Fin M := ⟨m.val - 1, lt_trans (Nat.sub_lt hm_pos zero_lt_one) m.isLt⟩
        have hm'_not : m' ∉ S := fun h ↦
          not_le_of_gt (Nat.sub_lt hm_pos zero_lt_one) (S.min'_le m' h)
        have hle : z.re ≤ stripAxisBound a θ m.val := by
          rw [Finset.mem_filter] at hm'_not
          have hnot : ¬ stripAxisBound a θ (m'.val + 1) < z.re := fun h ↦
            hm'_not ⟨Finset.mem_univ _, h⟩
          change ¬ stripAxisBound a θ (m.val - 1 + 1) < z.re at hnot
          rw [Nat.sub_add_cancel hm_pos] at hnot
          exact le_of_not_gt hnot
        have hne : z.re ≠ stripAxisBound a θ m.val := by
          rw [stripAxisBound_of_lt a θ m.isLt]
          simpa [mem_stripLine_iff] using hz.2 m hm_pos
        exact lt_of_le_of_ne hle hne
    exact mem_iUnion.mpr ⟨m, hm_mem, hm_up⟩
  · intro hz
    rw [mem_iUnion] at hz
    rcases hz with ⟨m, hm⟩
    rw [mem_multiSubStrip_iff] at hm
    have hlow : -spiralStripWidth a ≤ stripAxisBound a θ (m.val + 1) := by
      rcases eq_or_lt_of_le (show m.val + 1 ≤ M from m.isLt) with heq | hlt
      · rw [heq, stripAxisBound_of_le a θ le_rfl]
      · rw [← stripAxisBound_of_le a θ le_rfl]
        exact (stripAxisBound_lt_of_lt ha hmono hθ_lt hlt le_rfl).le
    have hhigh : stripAxisBound a θ m.val ≤ 0 := by
      rcases eq_or_ne m.val 0 with hm0 | hm0
      · rw [show m = ⟨0, hM⟩ from Fin.ext hm0, stripAxisBound_of_lt a θ hM, hθ₀]; simp
      · have hlt := stripAxisBound_lt_of_lt ha hmono hθ_lt (Nat.pos_of_ne_zero hm0) m.isLt.le
        rw [stripAxisBound_of_lt a θ hM, hθ₀] at hlt
        simp only [mul_zero, zero_div, neg_zero] at hlt
        exact hlt.le
    rw [mem_multiStrip_iff]
    refine ⟨⟨lt_of_le_of_lt hlow hm.1, lt_of_lt_of_le hm.2 hhigh⟩, fun k _ hzk ↦ ?_⟩
    rw [mem_stripLine_iff, ← stripAxisBound_of_lt a θ k.isLt] at hzk
    rcases le_or_gt k.val m.val with hkm | hkm
    · rcases eq_or_lt_of_le hkm with heq | hlt
      · rw [heq] at hzk; linarith [hm.2, hzk]
      · have hbd := stripAxisBound_lt_of_lt ha hmono hθ_lt hlt m.isLt.le
        linarith [hm.2, hbd, hzk]
    · rcases eq_or_lt_of_le (show m.val + 1 ≤ k.val from hkm) with heq | hlt
      · rw [← heq] at hzk; linarith [hm.1, hzk]
      · have hbd := stripAxisBound_lt_of_lt ha hmono hθ_lt hlt k.isLt.le
        linarith [hm.1, hbd, hzk]

private lemma stripToSpiralMap_mem_range_spiralCurve_iff {a θₘ : ℝ} (ha : 0 < a)
    (hθ0 : 0 ≤ θₘ) (hθ2 : θₘ < 2 * Real.pi) {z : ℂ} (hz : z ∈ singleStrip a) :
    stripToSpiralMap a z ∈ Set.range (spiralCurve a θₘ) ↔ z ∈ stripLine a θₘ := by
  rw [mem_singleStrip_iff, spiralStripWidth_def] at hz
  constructor
  · rintro ⟨φ, hφ⟩
    have heq : Complex.exp (((z.re + a * z.im : ℝ) : ℂ) + ((z.im - a * z.re : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((a * (φ - θₘ) : ℝ) : ℂ) + (φ : ℂ) * Complex.I) := by
      rw [← one_sub_mul_I_mul, ← stripToSpiralMap_def, ← hφ, spiralCurve_eq_cexp]
    rw [cexp_rect_eq_iff] at heq
    rcases heq with ⟨h1, k, him'⟩
    have hden : 1 + a ^ 2 ≠ 0 := by positivity
    have hz_re : z.re = -(a * (θₘ + 2 * Real.pi * (k : ℝ)) / (1 + a ^ 2)) := by
      have hx : (1 + a ^ 2) * z.re = -a * (θₘ + 2 * Real.pi * (k : ℝ)) := by
        calc (1 + a ^ 2) * z.re = (z.re + a * z.im) - a * (z.im - a * z.re) := by ring
          _ = a * (φ - θₘ) - a * (φ + 2 * Real.pi * (k : ℝ)) := by rw [h1, him']
          _ = -a * (θₘ + 2 * Real.pi * (k : ℝ)) := by ring
      field_simp; linarith
    have hden_pos : 0 < 1 + a ^ 2 := by positivity
    have hlow : -2 * Real.pi * a / (1 + a ^ 2) <
        -(a * (θₘ + 2 * Real.pi * (k : ℝ)) / (1 + a ^ 2)) := by
      rw [← hz_re]; linarith [hz.1, show -(2 * Real.pi * a / (1 + a ^ 2)) =
        -2 * Real.pi * a / (1 + a ^ 2) by ring]
    have hhigh : -(a * (θₘ + 2 * Real.pi * (k : ℝ)) / (1 + a ^ 2)) < 0 := by
      rw [← hz_re]; exact hz.2
    have hlow' : -2 * Real.pi * a < -(a * (θₘ + 2 * Real.pi * (k : ℝ))) := by
      have h1 : -2 * Real.pi * a = (-2 * Real.pi * a / (1 + a ^ 2)) * (1 + a ^ 2) := by
        field_simp [hden_pos.ne']
      have h2 : -(a * (θₘ + 2 * Real.pi * (k : ℝ))) =
          (-(a * (θₘ + 2 * Real.pi * (k : ℝ)) / (1 + a ^ 2))) * (1 + a ^ 2) := by
        field_simp [hden_pos.ne']
      rw [h1, h2]
      exact mul_lt_mul_of_pos_right hlow hden_pos
    have hhigh' : -(a * (θₘ + 2 * Real.pi * (k : ℝ))) < 0 := by
      have h2 : -(a * (θₘ + 2 * Real.pi * (k : ℝ))) =
          (-(a * (θₘ + 2 * Real.pi * (k : ℝ)) / (1 + a ^ 2))) * (1 + a ^ 2) := by
        field_simp [hden_pos.ne']
      rw [h2]
      exact mul_neg_of_neg_of_pos hhigh hden_pos
    have hmid1 : θₘ + 2 * Real.pi * (k : ℝ) < 2 * Real.pi := by nlinarith [ha, hlow']
    have hmid2 : 0 < θₘ + 2 * Real.pi * (k : ℝ) := by nlinarith [ha, hhigh']
    have hk0 : k = 0 := by
      have hk1' : (-1 : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [hθ2, hmid2]
      have hk2' : (k : ℝ) * (2 * Real.pi) < (1 : ℝ) * (2 * Real.pi) := by linarith [hθ0, hmid1]
      have hk1 : -1 < k := by exact_mod_cast lt_of_mul_lt_mul_right hk1' Real.two_pi_pos.le
      have hk2 : k < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hk2' Real.two_pi_pos.le
      omega
    subst hk0
    rw [mem_stripLine_iff, hz_re]
    simp
  · intro hzl
    have hmem : stripToSpiralMap a z ∈ stripToSpiralMap a '' stripLine a θₘ := ⟨z, hzl, rfl⟩
    rwa [stripToSpiralMap_stripLine] at hmem

/-- `stripToSpiralMap a` maps the slit strip `multiStrip a θ` bijectively onto the multi-spiral
complement `multiSpiralComplement a θ`. -/
theorem bijOn_stripToSpiralMap_multiStrip {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0)
    (hθ_range : ∀ m : Fin M, 0 ≤ θ m ∧ θ m < 2 * Real.pi) :
    Set.BijOn (stripToSpiralMap a) (multiStrip a θ) (multiSpiralComplement a θ) := by
  have hmaps : Set.MapsTo (stripToSpiralMap a) (multiStrip a θ) (multiSpiralComplement a θ) := by
    intro z hz
    rw [mem_multiStrip_iff] at hz
    have hcomp := stripToSpiralMap_mem_singleSpiralComplement ha hz.1
    refine ⟨hcomp.1, ?_⟩
    rw [mem_multiSpiral_iff]
    rintro ⟨m, hm⟩
    rcases eq_or_ne m.val 0 with hm0 | hm0
    · rw [show m = ⟨0, hM⟩ from Fin.ext hm0, hθ₀, spiralCurve_zero] at hm
      exact hcomp.2 hm
    · exact hz.2 m (Nat.pos_of_ne_zero hm0)
        ((stripToSpiralMap_mem_range_spiralCurve_iff ha (hθ_range m).1 (hθ_range m).2 hz.1).mp hm)
  refine ⟨hmaps, (stripToSpiralMap_injOn a).mono fun _ hz ↦ (mem_multiStrip_iff.mp hz).1,
    fun w hw ↦ ?_⟩
  rw [mem_multiSpiralComplement_iff] at hw
  have hw_single : w ∈ singleSpiralComplement a :=
    ⟨hw.1, fun hw0 ↦ hw.2 (mem_multiSpiral_iff.mpr ⟨⟨0, hM⟩, by rwa [hθ₀, spiralCurve_zero]⟩)⟩
  have hstrip : spiralToStripMap a w ∈ singleStrip a :=
    spiralToStripMap_mem_singleStrip ha hw_single
  refine ⟨spiralToStripMap a w, ?_, stripToSpiralMap_spiralToStripMap a hw_single⟩
  rw [mem_multiStrip_iff]
  refine ⟨hstrip, fun m _ hline ↦ hw.2 (mem_multiSpiral_iff.mpr ⟨m, ?_⟩)⟩
  have hmem := (stripToSpiralMap_mem_range_spiralCurve_iff ha (hθ_range m).1
    (hθ_range m).2 hstrip).mpr hline
  rwa [stripToSpiralMap_spiralToStripMap a hw_single] at hmem

theorem bijOn_spiralToStripMap_multiSpiralComplement {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0)
    (hθ_range : ∀ m : Fin M, 0 ≤ θ m ∧ θ m < 2 * Real.pi) :
    Set.BijOn (spiralToStripMap a) (multiSpiralComplement a θ) (multiStrip a θ) := by
  have hbij := bijOn_stripToSpiralMap_multiStrip ha hM hθ₀ hθ_range
  refine ⟨fun w hw ↦ ?_, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun z hz ↦ ?_⟩
  · rcases hbij.surjOn hw with ⟨z, hz, rfl⟩
    rwa [spiralToStripMap_stripToSpiralMap ha (mem_multiStrip_iff.mp hz).1]
  · have hz1s : z₁ ∈ singleSpiralComplement a :=
      ⟨hz₁.1, fun h0 ↦ hz₁.2 (mem_multiSpiral_iff.mpr ⟨⟨0, hM⟩, by rwa [hθ₀, spiralCurve_zero]⟩)⟩
    have hz2s : z₂ ∈ singleSpiralComplement a :=
      ⟨hz₂.1, fun h0 ↦ hz₂.2 (mem_multiSpiral_iff.mpr ⟨⟨0, hM⟩, by rwa [hθ₀, spiralCurve_zero]⟩)⟩
    have h := congrArg (stripToSpiralMap a) heq
    rwa [stripToSpiralMap_spiralToStripMap a hz1s,
      stripToSpiralMap_spiralToStripMap a hz2s] at h
  · exact ⟨stripToSpiralMap a z, hbij.mapsTo hz,
      spiralToStripMap_stripToSpiralMap ha (mem_multiStrip_iff.mp hz).1⟩

/-- Boundary-inclusive winding-number shift identity on `singleSpiralComplement a`:
`J(r, φ, θₖ) - J(r, φ) + 1 = 1` if `Re(f⁻¹(z)) ≤ -a θₖ / (1 + a ^ 2)` and `0` otherwise. -/
theorem windingIndex_sub_single_add_one_le {a : ℝ} (ha : 0 < a) {θₖ : ℝ} (hθ0 : 0 ≤ θₖ)
    (hθ2 : θₖ < 2 * Real.pi) {r : ℝ} (hr : 0 < r) (φ : ℝ)
    (hz : (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∈ singleSpiralComplement a) :
    windingIndex a r φ θₖ - singleWindingIndex a r φ + 1 =
      if (spiralToStripMap a ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))).re ≤
        -(a * θₖ / (1 + a ^ 2)) then (1 : ℤ) else 0 := by
  set z : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hst : spiralToStripMap a z ∈ singleStrip a := spiralToStripMap_mem_singleStrip ha hz
  rw [mem_singleStrip_iff] at hst
  have hre : (spiralToStripMap a z).re =
      (Real.log r - a * (φ - 2 * Real.pi * ((singleWindingIndex a r φ : ℝ) - 1))) /
        (1 + a ^ 2) := by
    rw [spiralToStripMap_polar a hr φ, re_ofReal_add_ofReal_mul_I]
  have hden : 0 < 1 + a ^ 2 := by positivity
  have h2pi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have hfrac : (φ - θₖ - Real.log r / a) / (2 * Real.pi) =
      ((singleWindingIndex a r φ - 1 : ℤ) : ℝ) +
        (-(1 + a ^ 2) / a * (spiralToStripMap a z).re - θₖ) / (2 * Real.pi) := by
    rw [hre]; push_cast; field_simp [ha.ne', hden.ne', h2pi]; ring
  have hbound_pos : 0 < -(1 + a ^ 2) / a * (spiralToStripMap a z).re := by
    rw [show -(1 + a ^ 2) / a * (spiralToStripMap a z).re =
      ((1 + a ^ 2) / a) * (-(spiralToStripMap a z).re) by ring]
    exact mul_pos (div_pos hden ha) (neg_pos.mpr hst.2)
  have hbound_lt : -(1 + a ^ 2) / a * (spiralToStripMap a z).re < 2 * Real.pi := by
    have h1 := hst.1
    rw [spiralStripWidth_def] at h1
    have hmul := mul_lt_mul_of_pos_right h1 hden
    rw [neg_mul, div_mul_cancel₀ _ hden.ne'] at hmul
    rw [show -(1 + a ^ 2) / a * (spiralToStripMap a z).re =
      -((1 + a ^ 2) * (spiralToStripMap a z).re) / a by ring, div_lt_iff₀ ha]
    linarith
  have hle_iff : (spiralToStripMap a z).re ≤ -(a * θₖ / (1 + a ^ 2)) ↔
      θₖ ≤ -(1 + a ^ 2) / a * (spiralToStripMap a z).re := by
    rw [show -(1 + a ^ 2) / a * (spiralToStripMap a z).re =
      -((1 + a ^ 2) * (spiralToStripMap a z).re) / a by ring, le_div_iff₀ ha,
      show -(a * θₖ / (1 + a ^ 2)) = (-a * θₖ) / (1 + a ^ 2) by ring, le_div_iff₀ hden]
    constructor <;> intro h <;> linarith
  rw [windingIndex_def, hfrac, Int.floor_intCast_add]
  split_ifs with hcond
  · have hle := hle_iff.mp hcond
    have hfloor : Int.floor ((-(1 + a ^ 2) / a * (spiralToStripMap a z).re - θₖ) /
        (2 * Real.pi)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg (by linarith) Real.two_pi_pos.le,
        (div_lt_one Real.two_pi_pos).mpr (by linarith)⟩
    rw [hfloor]; ring
  · have hgt : -(1 + a ^ 2) / a * (spiralToStripMap a z).re < θₖ :=
      lt_of_not_ge (fun h ↦ hcond (hle_iff.mpr h))
    have hfloor : Int.floor ((-(1 + a ^ 2) / a * (spiralToStripMap a z).re - θₖ) /
        (2 * Real.pi)) = -1 := by
      rw [Int.floor_eq_iff]
      refine ⟨by rw [Int.cast_neg, Int.cast_one, le_div_iff₀ Real.two_pi_pos]; linarith,
        by rw [Int.cast_neg, Int.cast_one, neg_add_cancel, div_neg_iff]
           exact Or.inr ⟨by linarith, Real.two_pi_pos⟩⟩
    rw [hfloor]; ring

/-- Winding-number shift identity on `singleSpiralComplement a \ Set.range (spiralCurve a θₖ)`:
for `z = r * exp(i φ)` away from `Σ_0` and `Σ_k`, `J(r, φ, θₖ) - J(r, φ) + 1 = 1` on
`stripLess a θₖ` and `0` outside it. -/
theorem windingIndex_sub_single_add_one {a : ℝ} (ha : 0 < a) {θₖ : ℝ} (hθ0 : 0 ≤ θₖ)
    (hθ2 : θₖ < 2 * Real.pi) {r : ℝ} (hr : 0 < r) (φ : ℝ)
    (hz : (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∈ singleSpiralComplement a)
    (hz_not : (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∉ Set.range (spiralCurve a θₖ)) :
    windingIndex a r φ θₖ - singleWindingIndex a r φ + 1 =
      (by
        classical
        exact if spiralToStripMap a ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ∈
            stripLess a θₖ then (1 : ℤ) else 0) := by
  classical
  set z : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  rw [windingIndex_sub_single_add_one_le ha hθ0 hθ2 hr φ hz]
  have hst : spiralToStripMap a z ∈ singleStrip a := spiralToStripMap_mem_singleStrip ha hz
  have hne : (spiralToStripMap a z).re ≠ -(a * θₖ / (1 + a ^ 2)) := fun heq ↦ hz_not <| by
    have hmem := (stripToSpiralMap_mem_range_spiralCurve_iff ha hθ0 hθ2 hst).mpr heq
    rwa [stripToSpiralMap_spiralToStripMap a hz] at hmem
  have hiff : (spiralToStripMap a z).re ≤ -(a * θₖ / (1 + a ^ 2)) ↔
      spiralToStripMap a z ∈ stripLess a θₖ := by
    rw [mem_stripLess_iff]
    exact ⟨fun hle ↦ ⟨(mem_singleStrip_iff.mp hst).1, lt_of_le_of_ne hle hne⟩, fun h ↦ h.2.le⟩
  dsimp only [z] at hiff
  split_ifs
  · rfl
  · exact absurd (hiff.mp ‹_›) ‹_›
  · exact absurd (hiff.mpr ‹_›) ‹_›
  · rfl

/-- Winding-number shift identity on the multi-spiral complement
`R_F = multiSpiralComplement a θ`. -/
theorem windingIndex_sub_single_add_one_of_mem_multiSpiralComplement {a : ℝ} (ha : 0 < a)
    {M : ℕ} (hM : 0 < M) {θ : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0)
    (hθ_range : ∀ m : Fin M, 0 ≤ θ m ∧ θ m < 2 * Real.pi) (k : Fin M) {r : ℝ} (hr : 0 < r)
    (φ : ℝ) (hz : (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∈ multiSpiralComplement a θ) :
    windingIndex a r φ (θ k) - singleWindingIndex a r φ + 1 =
      (by
        classical
        exact if spiralToStripMap a ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ∈
            multiStrip a θ ∩ stripLess a (θ k) then (1 : ℤ) else 0) := by
  classical
  set z : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hz_single : z ∈ singleSpiralComplement a :=
    ⟨hz.1, fun h0 ↦ hz.2 (mem_multiSpiral_iff.mpr ⟨⟨0, hM⟩, by rwa [hθ₀, spiralCurve_zero]⟩)⟩
  have hz_not : z ∉ Set.range (spiralCurve a (θ k)) := fun hk ↦
    hz.2 (mem_multiSpiral_iff.mpr ⟨k, hk⟩)
  rw [windingIndex_sub_single_add_one ha (hθ_range k).1 (hθ_range k).2 hr φ hz_single hz_not]
  have hmulti : spiralToStripMap a z ∈ multiStrip a θ :=
    (bijOn_spiralToStripMap_multiSpiralComplement ha hM hθ₀ hθ_range).mapsTo hz
  dsimp only [z] at hmulti
  split_ifs
  · rfl
  · exact absurd (⟨hmulti, ‹_›⟩ :
      spiralToStripMap a ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ∈
        multiStrip a θ ∩ stripLess a (θ k)) ‹_›
  · exact absurd ‹_ ∈ multiStrip a θ ∩ stripLess a (θ k)›.2 ‹_›
  · rfl

end

end Papers.arxiv_2508_03554
