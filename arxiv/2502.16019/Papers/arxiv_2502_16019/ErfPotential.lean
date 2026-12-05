module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter M. Koolen, Muriel Felipe
   Pérez-Ortiz, Tyron Lardy, "A Generalisation of Ville's Inequality to Monotonic Lower Bounds
   and Thresholds", arXiv:2502.16019, https://arxiv.org/abs/2502.16019. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Error-Function Potential and Centered Partial Sums

This module defines the even nonnegative error-function potential
`I(x) = ∫ u in 0..x, exp(u ^ 2 / 2) * erf(u / √2)` and centered partial sums
`centeredPartialSum X μ n = ∑ i ∈ range n, (X i - μ)` used across the Gaussian mixture
process rewrite and finite-time law of the iterated logarithm in `arXiv:2502.16019v1`.

## Main declarations

* `Papers.arxiv_2502_16019.erfPotential`: the even nonnegative potential
  `I(x) = ∫ u in 0..x, exp(u ^ 2 / 2) * erf(u / √2)`, with symmetry, positivity, derivative,
  and strict monotonicity on `[0, ∞)`.
* `Papers.arxiv_2502_16019.centeredPartialSum`: centered partial sums
  `S_n = ∑ i ∈ range n, (X_i - μ)` of a sequence of random variables.

## Source correspondence

* Appendix B, Equation `\label{eq:I}` of `main.tex`
  (`arXiv:2502.16019v1`): `erfPotential` and its regularity and monotonicity API.
* Section 4 (`main.tex` lines 508–510): `centeredPartialSum`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2502_16019

/-! ### Error-function potential -/

/-- The error-function potential `I(x) = ∫ u in 0..x, exp (u ^ 2 / 2) * erf (u / √2)`. -/
def erfPotential (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, Real.exp (u ^ 2 / 2) * TauCeti.Real.erf (u / Real.sqrt 2)

/-- Defining integral formula for `erfPotential`. -/
theorem erfPotential_def (x : ℝ) :
    erfPotential x =
      ∫ u in (0 : ℝ)..x, Real.exp (u ^ 2 / 2) * TauCeti.Real.erf (u / Real.sqrt 2) := by
  rfl

/-- The error-function potential vanishes at `0`. -/
@[simp, grind =]
theorem erfPotential_zero : erfPotential 0 = 0 := by simp [erfPotential_def]

/-- The error-function potential is an even function. -/
@[simp, grind =]
theorem erfPotential_neg (x : ℝ) : erfPotential (-x) = erfPotential x := by
  rw [erfPotential_def, erfPotential_def]
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
    (fun u : ℝ ↦ Real.exp (u ^ 2 / 2) * TauCeti.Real.erf (u / Real.sqrt 2))
  simp only [neg_sq, neg_div, TauCeti.Real.erf_neg, mul_neg, neg_zero,
    intervalIntegral.integral_neg] at hcomp
  rw [intervalIntegral.integral_symm (-x) 0, ← hcomp, neg_neg]

/-- Evaluating `erfPotential` at `|x|` agrees with evaluating at `x`. -/
@[simp, grind =]
theorem erfPotential_abs (x : ℝ) : erfPotential |x| = erfPotential x := by
  rcases le_or_gt 0 x with hx | hx <;> simp [abs_of_nonneg, abs_of_neg, hx]

/-- Strict derivative of `erfPotential` at any real point. -/
theorem hasStrictDerivAt_erfPotential (x : ℝ) :
    HasStrictDerivAt erfPotential
      (Real.exp (x ^ 2 / 2) * TauCeti.Real.erf (x / Real.sqrt 2)) x :=
  (by fun_prop : Continuous fun u : ℝ ↦
    Real.exp (u ^ 2 / 2) * TauCeti.Real.erf (u / Real.sqrt 2)).integral_hasStrictDerivAt 0 x

/-- Derivative of `erfPotential` at any real point. -/
theorem hasDerivAt_erfPotential (x : ℝ) :
    HasDerivAt erfPotential
      (Real.exp (x ^ 2 / 2) * TauCeti.Real.erf (x / Real.sqrt 2)) x :=
  (hasStrictDerivAt_erfPotential x).hasDerivAt

/-- Pointwise `deriv` formula for `erfPotential`. -/
@[simp, grind =]
theorem deriv_erfPotential (x : ℝ) :
    deriv erfPotential x = Real.exp (x ^ 2 / 2) * TauCeti.Real.erf (x / Real.sqrt 2) :=
  (hasDerivAt_erfPotential x).deriv

/-- `erfPotential` is differentiable on `ℝ`. -/
theorem differentiable_erfPotential : Differentiable ℝ erfPotential :=
  fun x ↦ (hasDerivAt_erfPotential x).differentiableAt

/-- `erfPotential` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_erfPotential : Continuous erfPotential :=
  differentiable_erfPotential.continuous

/-- `erfPotential` is Borel-measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_erfPotential : Measurable erfPotential :=
  continuous_erfPotential.measurable

/-- `erfPotential` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_erfPotential_Ici : StrictMonoOn erfPotential (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_erfPotential.continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [deriv_erfPotential]
  exact mul_pos (Real.exp_pos _) (TauCeti.Real.erf_pos (div_pos hx (by positivity)))

/-- `erfPotential` is monotone increasing on `[0, ∞)`. -/
theorem monotoneOn_erfPotential_Ici : MonotoneOn erfPotential (Set.Ici 0) :=
  strictMonoOn_erfPotential_Ici.monotoneOn

/-- `erfPotential` is strictly positive on `(0, ∞)`. -/
theorem erfPotential_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < erfPotential x := by
  simpa only [erfPotential_zero] using
    strictMonoOn_erfPotential_Ici self_mem_Ici (Set.mem_Ici.mpr hx.le) hx

/-- `erfPotential` is strictly positive away from `0`. -/
theorem erfPotential_pos_of_ne_zero {x : ℝ} (hx : x ≠ 0) : 0 < erfPotential x := by
  rw [← erfPotential_abs]; exact erfPotential_pos_of_pos (abs_pos.mpr hx)

/-- `erfPotential` is nonnegative everywhere on `ℝ`. -/
theorem erfPotential_nonneg (x : ℝ) : 0 ≤ erfPotential x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (erfPotential_pos_of_ne_zero hx).le

/-- `erfPotential x` vanishes if and only if `x = 0`. -/
@[simp]
theorem erfPotential_eq_zero_iff {x : ℝ} : erfPotential x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by by_contra hx; exact (erfPotential_pos_of_ne_zero hx).ne' h, fun h ↦ by simp [h]⟩

/-- `erfPotential x` is strictly positive if and only if `x ≠ 0`. -/
@[simp]
theorem erfPotential_pos_iff {x : ℝ} : 0 < erfPotential x ↔ x ≠ 0 :=
  ⟨fun h hx ↦ by simp [hx] at h, erfPotential_pos_of_ne_zero⟩

/-! ### Centered partial sums and improper Gaussian mixture definitions -/

/-- The centered partial sum `S_n(ω) = ∑_{i < n} (X_i(ω) - μ)` of a sequence `X` around `μ`. -/
def centeredPartialSum {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, (X i ω - μ)

/-- Defining formula for `centeredPartialSum`. -/
theorem centeredPartialSum_def {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : ℝ) (n : ℕ) (ω : Ω) :
    centeredPartialSum X μ n ω = ∑ i ∈ Finset.range n, (X i ω - μ) := by
  rfl

/-- Function-level formula for `centeredPartialSum`. -/
theorem centeredPartialSum_eq_sum {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : ℝ) (n : ℕ) :
    centeredPartialSum X μ n = fun ω ↦ ∑ i ∈ Finset.range n, (X i ω - μ) := by
  rfl

/-- At step `0`, the centered partial sum is identically `0`. -/
@[simp, grind =]
theorem centeredPartialSum_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : ℝ) (ω : Ω) :
    centeredPartialSum X μ 0 ω = 0 := by
  simp [centeredPartialSum_def]

/-- Recurrence step for `centeredPartialSum` at `n + 1`. -/
@[simp, grind =]
theorem centeredPartialSum_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : ℝ) (n : ℕ) (ω : Ω) :
    centeredPartialSum X μ (n + 1) ω = centeredPartialSum X μ n ω + (X n ω - μ) := by
  rw [centeredPartialSum_def, centeredPartialSum_def, Finset.sum_range_succ]


end Papers.arxiv_2502_16019
