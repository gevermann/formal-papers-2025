module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danial Davarnia, Mohammadreza Kiaghadi, "A
   Graphical Global Optimization Framework for Parameter Estimation of Statistical Models with
   Nonconvex Regularization Functions", arXiv:2505.03899, https://arxiv.org/abs/2505.03899v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.ScadPenalty
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scale Functions, Nonconvex Statistical Penalties, and Norm-Bounding Representations

This module formalizes the analytical foundation of separable scale functions for norm-bounding
constraints and nonconvex statistical regularization from Danial Davarnia and Mohammadreza
Kiaghadi, *A Graphical Global Optimization Framework for Parameter Estimation of Statistical
Models with Nonconvex Regularization Functions* (`arXiv:2505.03899v1`), in Lean with standard
axioms.

A univariate scale component $\eta_i : \mathbb{R} \to \mathbb{R}_+$ vanishes exclusively at the
origin, is monotone non-decreasing on $[0, \infty)$, and is monotone non-increasing on
$(-\infty, 0]$ without imposing convexity, smoothness, or continuity. Summing univariate scale
components across coordinates yields a multivariate scale function $\eta(x) = \sum_{i=1}^n
\eta_i(x_i)$ unifying folded-concave integral regularizers (SCAD and MCP) with $\ell_p$ ($p > 0$)
and $\ell_0$ norm-bounding constraints.

## Main declarations

- `Papers.arxiv_2505_03899.IsUnivariateScale`, `Papers.arxiv_2505_03899.scaleEval`,
  `Papers.arxiv_2505_03899.IsScaleFamily`, `Papers.arxiv_2505_03899.IsScaleFunction`:
  univariate and separable multivariate scale functions, zero-locus characterizations, signed
  monotonicity bounds, conic closure under positive scaling and addition, and lower semicontinuity
  of separable sums.
- `Papers.arxiv_2505_03899.scadIntegralComponent`,
  `Papers.arxiv_2505_03899.scadIntegralPenalty`,
  `Papers.arxiv_2505_03899.scadIntegralComponent_eq_scadPenalty`,
  `Papers.arxiv_2505_03899.isUnivariateScale_scadIntegralComponent`,
  `Papers.arxiv_2505_03899.isScaleFunction_scadIntegralPenalty`: integral SCAD penalty,
  equivalence with the Fan–Li piecewise-quadratic `Real.scadPenalty` via the Fundamental Theorem
  of Calculus, continuity, lower semicontinuity, and scale-function structure.
- `Papers.arxiv_2505_03899.mcpIntegralComponent`,
  `Papers.arxiv_2505_03899.mcpIntegralPenalty`, `Papers.arxiv_2505_03899.mcpPenalty`,
  `Papers.arxiv_2505_03899.mcpIntegralComponent_eq_mcpPenalty`,
  `Papers.arxiv_2505_03899.isUnivariateScale_mcpIntegralComponent`,
  `Papers.arxiv_2505_03899.isScaleFunction_mcpIntegralPenalty`: integral Minimax Concave Penalty
  (MCP), explicit piecewise-quadratic closed form via the Fundamental Theorem of Calculus,
  continuity, lower semicontinuity, and scale-function structure.
- `Papers.arxiv_2505_03899.lpNorm`, `Papers.arxiv_2505_03899.lpScaleComponent`,
  `Papers.arxiv_2505_03899.l0Norm`, `Papers.arxiv_2505_03899.l0ScaleComponent`,
  `Papers.arxiv_2505_03899.lpNorm_le_iff_scaleEval_le`,
  `Papers.arxiv_2505_03899.l0Norm_le_iff_scaleEval_le`: exact scale-function reformulations and
  lower semicontinuity for $\ell_p$ ($p > 0$) and $\ell_0$ norm-bounding constraints.
- `Papers.arxiv_2505_03899.not_isUnivariateScale_raw_pow_one`,
  `Papers.arxiv_2505_03899.not_lpNorm_one_iff_raw_pow_one`: counterexample witnesses at $p = 1$
  for the omitted absolute value in the printed statement of Proposition 2(i).
- `Papers.arxiv_2505_03899.scadRegressionObj`,
  `Papers.arxiv_2505_03899.scadRegressionObj_eq_sum_sq_add`,
  `Papers.arxiv_2505_03899.isScaleFunction_scadRegressionPenalty`: SCAD-penalized linear
  regression objective, coordinate sum-of-squares expansion, and scale-penalty decomposition.

## Source correspondence

Corresponds to `sample_paper.tex` (`arXiv:2505.03899v1`):
- Section 3, Definition 1: `IsUnivariateScale`, `scaleEval`,
  `IsScaleFamily`, `IsScaleFunction`.
- Section 3, Proposition 1 and Supplementary Section 7.1:
  `scadIntegralComponent`, `scadIntegralPenalty`, `scadIntegralComponent_eq_scadPenalty`,
  `isUnivariateScale_scadIntegralComponent`, `isScaleFunction_scadIntegralPenalty`,
  `mcpIntegralComponent`, `mcpIntegralPenalty`, `mcpPenalty`,
  `mcpIntegralComponent_eq_mcpPenalty`, `isUnivariateScale_mcpIntegralComponent`,
  `isScaleFunction_mcpIntegralPenalty`.
- Section 3, Proposition 2 and Supplementary Section 7.2:
  `lpNorm`, `lpScaleComponent`, `l0Norm`, `l0ScaleComponent`, `isUnivariateScale_lpScaleComponent`,
  `isUnivariateScale_l0ScaleComponent`, `lpNorm_le_iff_scaleEval_le`, `l0Norm_le_iff_scaleEval_le`.
- Section 5, Proposition 7 (`\label{prop:convergence}` — lower-semicontinuity preconditions):
  `continuous_scadIntegralComponent`, `lowerSemicontinuous_scadIntegralComponent`,
  `continuous_mcpIntegralComponent`, `lowerSemicontinuous_mcpIntegralComponent`,
  `lowerSemicontinuous_lpScaleComponent`, `lowerSemicontinuous_l0ScaleComponent`,
  `lowerSemicontinuous_scaleEval`.
- Section 6, Equation (3): `scadRegressionObj`,
  `scadRegressionObj_eq_sum_sq_add`, `isScaleFunction_scadRegressionPenalty`.

## Formalization Notes

In `arXiv:2505.03899v1`, Section 3, Proposition 2(i), the printed
statement writes $\eta_i(x_i) = x_i^p$ instead of $\eta_i(x_i) = |x_i|^p$ for $p \in (0, \infty)$.
Even at $p = 1$ (where $x_i^1 = x_i$ is unambiguously defined on all of $\mathbb{R}$), $x \mapsto
x^1$ takes negative values on $(-\infty, 0)$, fails to be antitone on $(-\infty, 0]$, and violates
the sublevel equivalence $\|x\|_1 \le \beta \iff \sum_i x_i^1 \le \beta^1$ (for instance at
$n = 1$, $x_1 = -1$, $\beta = 1/2$; see `not_isUnivariateScale_raw_pow_one` and
`not_lpNorm_one_iff_raw_pow_one`). The authors' proof in Supplementary Section 7.2 explicitly uses
$\eta_i(x_i) = |x_i|^p$, which is formalized in `lpScaleComponent` and
`lpNorm_le_iff_scaleEval_le`.
-/

@[expose] public section

open Set Filter Matrix
open scoped Topology

namespace Papers.arxiv_2505_03899

/-! ### 1. Univariate and multivariate scale functions -/

/-- A univariate scale component $f : \mathbb{R} \to \mathbb{R}$: nonnegative everywhere,
vanishing exclusively at $0$, monotone non-decreasing on $[0, \infty)$, and monotone
non-increasing on $(-\infty, 0]$. -/
structure IsUnivariateScale (f : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  eq_zero_iff : ∀ x, f x = 0 ↔ x = 0
  mono_nonneg : MonotoneOn f (Set.Ici 0)
  anti_nonpos : AntitoneOn f (Set.Iic 0)

lemma isUnivariateScale_def (f : ℝ → ℝ) :
    IsUnivariateScale f ↔
      (∀ x, 0 ≤ f x) ∧ (∀ x, f x = 0 ↔ x = 0) ∧
        MonotoneOn f (Set.Ici 0) ∧ AntitoneOn f (Set.Iic 0) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

lemma isUnivariateScale_iff (f : ℝ → ℝ) :
    IsUnivariateScale f ↔
      (∀ x, 0 ≤ f x) ∧ (∀ x, f x = 0 ↔ x = 0) ∧
        (∀ ⦃x₁ x₂⦄, 0 ≤ x₁ → x₁ ≤ x₂ → f x₁ ≤ f x₂) ∧
        (∀ ⦃x₁ x₂⦄, x₁ ≤ x₂ → x₂ ≤ 0 → f x₂ ≤ f x₁) := by
  rw [isUnivariateScale_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact ⟨fun hm x₁ x₂ hx₁ h12 ↦ hm hx₁ (hx₁.trans h12) h12,
      fun hm x₁ hx₁ x₂ _ h12 ↦ hm hx₁ h12⟩
  · exact ⟨fun ha x₁ x₂ h12 hx₂ ↦ ha (h12.trans hx₂) hx₂ h12,
      fun ha x₁ _ x₂ hx₂ h12 ↦ ha h12 hx₂⟩

namespace IsUnivariateScale

/-- Every univariate scale component vanishes at the origin. -/
lemma map_zero {f : ℝ → ℝ} (hf : IsUnivariateScale f) : f 0 = 0 :=
  (hf.eq_zero_iff 0).mpr rfl

/-- A univariate scale component is strictly positive away from the origin. -/
lemma pos_of_ne_zero {f : ℝ → ℝ} (hf : IsUnivariateScale f) {x : ℝ} (hx : x ≠ 0) :
    0 < f x :=
  lt_of_le_of_ne (hf.nonneg x) (fun h ↦ hx ((hf.eq_zero_iff x).mp h.symm))

/-- Strict positivity of a univariate scale component characterizes nonzero inputs. -/
lemma pos_iff_ne_zero {f : ℝ → ℝ} (hf : IsUnivariateScale f) (x : ℝ) :
    0 < f x ↔ x ≠ 0 :=
  ⟨fun h hx ↦ by rw [hx, hf.map_zero] at h; exact lt_irrefl 0 h, hf.pos_of_ne_zero⟩

/-- Order-preservation on $[0, \infty)$: if $0 \le x_1 \le x_2$, then $f(x_1) \le f(x_2)$. -/
lemma le_of_nonneg {f : ℝ → ℝ} (hf : IsUnivariateScale f) {x₁ x₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (h : x₁ ≤ x₂) : f x₁ ≤ f x₂ :=
  hf.mono_nonneg hx₁ (hx₁.trans h) h

/-- Order-reversal on $(-\infty, 0]$: if $x_1 \le x_2 \le 0$, then $f(x_2) \le f(x_1)$. -/
lemma le_of_nonpos {f : ℝ → ℝ} (hf : IsUnivariateScale f) {x₁ x₂ : ℝ}
    (h : x₁ ≤ x₂) (hx₂ : x₂ ≤ 0) : f x₂ ≤ f x₁ :=
  hf.anti_nonpos (h.trans hx₂) hx₂ h

/-- Symmetric constructor for an even function that vanishes at $0$, is strictly positive on
$(0, \infty)$, and is monotone non-decreasing on $[0, \infty)$. -/
theorem of_even_monoOn {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x) (h0 : f 0 = 0)
    (hpos : ∀ x, 0 < x → 0 < f x) (hmono : MonotoneOn f (Ici 0)) :
    IsUnivariateScale f where
  nonneg x := by
    rcases le_total 0 x with hx | hx
    · simpa only [h0] using hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
    · have hx' : 0 ≤ -x := neg_nonneg.mpr hx
      have h := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx' hx'
      rwa [h0, heven] at h
  eq_zero_iff x := by
    refine ⟨fun hfx ↦ ?_, fun hx ↦ hx ▸ h0⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := hpos (-x) (neg_pos.mpr hlt)
      rw [heven, hfx] at h
      exact lt_irrefl 0 h
    · have h := hpos x hgt
      rw [hfx] at h
      exact lt_irrefl 0 h
  mono_nonneg := hmono
  anti_nonpos x₁ hx₁ x₂ hx₂ h12 := by
    have h := hmono (neg_nonneg.mpr hx₂) (neg_nonneg.mpr hx₁) (neg_le_neg h12)
    rwa [heven, heven] at h

/-- Positive scalar multiples of a univariate scale component remain univariate scale
components. -/
theorem smul {f : ℝ → ℝ} (hf : IsUnivariateScale f) {α : ℝ} (hα : 0 < α) :
    IsUnivariateScale (α • f) where
  nonneg x := mul_nonneg hα.le (hf.nonneg x)
  eq_zero_iff x := by simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, hα.ne', false_or,
    hf.eq_zero_iff]
  mono_nonneg x₁ hx₁ x₂ hx₂ h12 := mul_le_mul_of_nonneg_left (hf.mono_nonneg hx₁ hx₂ h12) hα.le
  anti_nonpos x₁ hx₁ x₂ hx₂ h12 := mul_le_mul_of_nonneg_left (hf.anti_nonpos hx₁ hx₂ h12) hα.le

/-- Pointwise multiplication by a positive scalar preserves `IsUnivariateScale`. -/
theorem const_mul {f : ℝ → ℝ} (hf : IsUnivariateScale f) {α : ℝ} (hα : 0 < α) :
    IsUnivariateScale (fun x ↦ α * f x) :=
  hf.smul hα

/-- Pointwise sums of univariate scale components remain univariate scale components. -/
theorem add {f g : ℝ → ℝ} (hf : IsUnivariateScale f) (hg : IsUnivariateScale g) :
    IsUnivariateScale (f + g) where
  nonneg x := add_nonneg (hf.nonneg x) (hg.nonneg x)
  eq_zero_iff x := by
    simp only [Pi.add_apply]
    refine ⟨fun h ↦ (hf.eq_zero_iff x).mp (le_antisymm ?_ (hf.nonneg x)),
      fun hx ↦ by rw [hx, hf.map_zero, hg.map_zero, add_zero]⟩
    linarith [hg.nonneg x]
  mono_nonneg x₁ hx₁ x₂ hx₂ h12 := add_le_add (hf.mono_nonneg hx₁ hx₂ h12)
    (hg.mono_nonneg hx₁ hx₂ h12)
  anti_nonpos x₁ hx₁ x₂ hx₂ h12 := add_le_add (hf.anti_nonpos hx₁ hx₂ h12)
    (hg.anti_nonpos hx₁ hx₂ h12)

/-- Conic combination $\alpha \cdot f + g$ with $\alpha > 0$ of univariate scale components. -/
theorem scale_add {f g : ℝ → ℝ} (hf : IsUnivariateScale f) (hg : IsUnivariateScale g)
    {α : ℝ} (hα : 0 < α) : IsUnivariateScale (α • f + g) :=
  (hf.smul hα).add hg

end IsUnivariateScale

/-- Evaluation of a coordinatewise family $\eta : \mathrm{Fin}\,n \to \mathbb{R} \to \mathbb{R}$
at a vector $x \in \mathbb{R}^n$, given by $\sum_{i=1}^n \eta_i(x_i)$. -/
def scaleEval {n : ℕ} (η : Fin n → ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, η i (x i)

lemma scaleEval_def {n : ℕ} (η : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    scaleEval η x = ∑ i, η i (x i) := rfl

@[simp, grind =]
lemma scaleEval_zero_family {n : ℕ} (x : Fin n → ℝ) :
    scaleEval (0 : Fin n → ℝ → ℝ) x = 0 := by
  simp [scaleEval_def]

@[simp, grind =]
lemma scaleEval_fin_zero (η : Fin 0 → ℝ → ℝ) (x : Fin 0 → ℝ) :
    scaleEval η x = 0 := by
  simp [scaleEval_def]

@[simp, grind =]
lemma scaleEval_add {n : ℕ} (η₁ η₂ : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    scaleEval (η₁ + η₂) x = scaleEval η₁ x + scaleEval η₂ x := by
  simp [scaleEval_def, Finset.sum_add_distrib]

@[simp, grind =]
lemma scaleEval_smul {n : ℕ} (α : ℝ) (η : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    scaleEval (α • η) x = α * scaleEval η x := by
  simp [scaleEval_def, Finset.mul_sum]

/-- A coordinatewise family $\eta : \mathrm{Fin}\,n \to \mathbb{R} \to \mathbb{R}$ is a scale
family if every component $\eta_i$ is a univariate scale component. -/
def IsScaleFamily {n : ℕ} (η : Fin n → ℝ → ℝ) : Prop :=
  ∀ i, IsUnivariateScale (η i)

lemma isScaleFamily_def {n : ℕ} (η : Fin n → ℝ → ℝ) :
    IsScaleFamily η ↔ ∀ i, IsUnivariateScale (η i) := Iff.rfl

lemma isScaleFamily_iff {n : ℕ} (η : Fin n → ℝ → ℝ) :
    IsScaleFamily η ↔ ∀ i, IsUnivariateScale (η i) := Iff.rfl

namespace IsScaleFamily

lemma nonneg {n : ℕ} {η : Fin n → ℝ → ℝ} (hη : IsScaleFamily η) (x : Fin n → ℝ) :
    0 ≤ scaleEval η x :=
  Finset.sum_nonneg fun i _ ↦ (hη i).nonneg (x i)

@[simp, grind =]
lemma scaleEval_zero {n : ℕ} {η : Fin n → ℝ → ℝ} (hη : IsScaleFamily η) :
    scaleEval η 0 = 0 := by
  simp [scaleEval_def, (hη _).map_zero]

lemma scaleEval_eq_zero_iff {n : ℕ} {η : Fin n → ℝ → ℝ} (hη : IsScaleFamily η)
    (x : Fin n → ℝ) : scaleEval η x = 0 ↔ x = 0 := by
  rw [scaleEval_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ (hη i).nonneg (x i))]
  simp only [Finset.mem_univ, true_implies, (hη _).eq_zero_iff, funext_iff, Pi.zero_apply]

theorem smul {n : ℕ} {η : Fin n → ℝ → ℝ} (hη : IsScaleFamily η) {α : ℝ} (hα : 0 < α) :
    IsScaleFamily (α • η) :=
  fun i ↦ (hη i).smul hα

theorem add {n : ℕ} {η₁ η₂ : Fin n → ℝ → ℝ} (h₁ : IsScaleFamily η₁) (h₂ : IsScaleFamily η₂) :
    IsScaleFamily (η₁ + η₂) :=
  fun i ↦ (h₁ i).add (h₂ i)

end IsScaleFamily

/-- A multivariate function $\varphi : \mathbb{R}^n \to \mathbb{R}$ is a scale function if it
admits an additive coordinatewise decomposition $\varphi(x) = \sum_{i=1}^n \eta_i(x_i)$ into
univariate scale components. -/
def IsScaleFunction {n : ℕ} (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ η : Fin n → ℝ → ℝ, IsScaleFamily η ∧ φ = scaleEval η

lemma isScaleFunction_def {n : ℕ} (φ : (Fin n → ℝ) → ℝ) :
    IsScaleFunction φ ↔ ∃ η : Fin n → ℝ → ℝ, IsScaleFamily η ∧ φ = scaleEval η := Iff.rfl

lemma isScaleFunction_iff {n : ℕ} (φ : (Fin n → ℝ) → ℝ) :
    IsScaleFunction φ ↔
      ∃ η : Fin n → ℝ → ℝ, IsScaleFamily η ∧ ∀ x, φ x = ∑ i, η i (x i) := by
  simp only [isScaleFunction_def, funext_iff, scaleEval_def]

theorem IsScaleFamily.isScaleFunction {n : ℕ} {η : Fin n → ℝ → ℝ} (hη : IsScaleFamily η) :
    IsScaleFunction (scaleEval η) :=
  ⟨η, hη, rfl⟩

namespace IsScaleFunction

lemma nonneg {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : IsScaleFunction φ) (x : Fin n → ℝ) :
    0 ≤ φ x := by
  rcases hφ with ⟨η, hη, rfl⟩
  exact hη.nonneg x

lemma map_zero {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : IsScaleFunction φ) :
    φ 0 = 0 := by
  rcases hφ with ⟨η, hη, rfl⟩
  exact hη.scaleEval_zero

lemma eq_zero_iff {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : IsScaleFunction φ) (x : Fin n → ℝ) :
    φ x = 0 ↔ x = 0 := by
  rcases hφ with ⟨η, hη, rfl⟩
  exact hη.scaleEval_eq_zero_iff x

theorem smul {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : IsScaleFunction φ) {α : ℝ} (hα : 0 < α) :
    IsScaleFunction (α • φ) := by
  rcases hφ with ⟨η, hη, rfl⟩
  refine ⟨α • η, hη.smul hα, ?_⟩
  ext x
  simp [Pi.smul_apply, smul_eq_mul]

theorem add {n : ℕ} {φ₁ φ₂ : (Fin n → ℝ) → ℝ}
    (h₁ : IsScaleFunction φ₁) (h₂ : IsScaleFunction φ₂) :
    IsScaleFunction (φ₁ + φ₂) := by
  rcases h₁ with ⟨η₁, hη₁, rfl⟩
  rcases h₂ with ⟨η₂, hη₂, rfl⟩
  refine ⟨η₁ + η₂, hη₁.add hη₂, ?_⟩
  ext x
  simp

end IsScaleFunction

/-- If every coordinate component $\eta_i$ is lower semicontinuous on $\mathbb{R}$, then the
separable sum `scaleEval η` is lower semicontinuous on $\mathbb{R}^n$. -/
theorem lowerSemicontinuous_scaleEval {n : ℕ} {η : Fin n → ℝ → ℝ}
    (hη : ∀ i, LowerSemicontinuous (η i)) : LowerSemicontinuous (scaleEval η) := by
  rw [show scaleEval η = fun x ↦ ∑ i : Fin n, η i (x i) from funext (scaleEval_def η)]
  have hsum : ∀ s : Finset (Fin n),
      LowerSemicontinuous (fun x : Fin n → ℝ ↦ ∑ i ∈ s, η i (x i)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using lowerSemicontinuous_const
    | @insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact ((hη j).comp (continuous_apply j)).add ih
  exact hsum Finset.univ

/-! ### 2. Nonconvex integral regularizers: SCAD and MCP -/

/-- Univariate SCAD integral component
$\rho^{\mathrm{SCAD}}_i(x, \lambda, \gamma) =
\lambda \int_0^{|x|} \min\bigl(1, \max(\gamma - y / \lambda, 0) / (\gamma - 1)\bigr)\,dy$. -/
noncomputable def scadIntegralComponent (lam γ x : ℝ) : ℝ :=
  lam * ∫ y in (0 : ℝ)..|x|, min 1 (max (γ - y / lam) 0 / (γ - 1))

lemma scadIntegralComponent_def (lam γ x : ℝ) :
    scadIntegralComponent lam γ x =
      lam * ∫ y in (0 : ℝ)..|x|, min 1 (max (γ - y / lam) 0 / (γ - 1)) := rfl

@[simp, grind =]
lemma scadIntegralComponent_zero (lam γ : ℝ) :
    scadIntegralComponent lam γ 0 = 0 := by
  simp [scadIntegralComponent_def]

@[simp, grind =]
lemma scadIntegralComponent_neg (lam γ x : ℝ) :
    scadIntegralComponent lam γ (-x) = scadIntegralComponent lam γ x := by
  simp [scadIntegralComponent_def]

@[simp, grind =]
lemma scadIntegralComponent_abs (lam γ x : ℝ) :
    scadIntegralComponent lam γ |x| = scadIntegralComponent lam γ x := by
  simp [scadIntegralComponent_def]

/-- Separable multivariate SCAD integral penalty
$\rho^{\mathrm{SCAD}}(x, \lambda, \gamma) =
\sum_{i=1}^n \rho^{\mathrm{SCAD}}_i(x_i, \lambda_i, \gamma_i)$. -/
noncomputable def scadIntegralPenalty {n : ℕ} (lam γ x : Fin n → ℝ) : ℝ :=
  ∑ i, scadIntegralComponent (lam i) (γ i) (x i)

lemma scadIntegralPenalty_def {n : ℕ} (lam γ x : Fin n → ℝ) :
    scadIntegralPenalty lam γ x = ∑ i, scadIntegralComponent (lam i) (γ i) (x i) := rfl

lemma scadIntegralPenalty_eq_scaleEval {n : ℕ} (lam γ : Fin n → ℝ) :
    scadIntegralPenalty lam γ = scaleEval (fun i ↦ scadIntegralComponent (lam i) (γ i)) := rfl

@[simp, grind =]
lemma scadIntegralPenalty_zero {n : ℕ} (lam γ : Fin n → ℝ) :
    scadIntegralPenalty lam γ 0 = 0 := by
  simp [scadIntegralPenalty_def]

/-- Continuity of `scadIntegralComponent lam γ` on $\mathbb{R}$ for arbitrary parameters. -/
@[continuity, fun_prop]
theorem continuous_scadIntegralComponent (lam γ : ℝ) :
    Continuous (scadIntegralComponent lam γ) := by
  rw [show scadIntegralComponent lam γ = _ from funext (scadIntegralComponent_def lam γ)]
  have hint : ∀ a b, IntervalIntegrable
      (fun y ↦ min 1 (max (γ - y / lam) 0 / (γ - 1))) MeasureTheory.volume a b :=
    fun a b ↦ (by fun_prop : Continuous _).intervalIntegrable a b
  exact continuous_const.mul ((intervalIntegral.continuous_primitive hint 0).comp continuous_abs)

/-- Lower semicontinuity of `scadIntegralComponent lam γ` on $\mathbb{R}$. -/
theorem lowerSemicontinuous_scadIntegralComponent (lam γ : ℝ) :
    LowerSemicontinuous (scadIntegralComponent lam γ) :=
  (continuous_scadIntegralComponent lam γ).lowerSemicontinuous

private lemma scad_integrand_eq_scadDeriv {lam γ y : ℝ} (hlam : 0 < lam) (hy : 0 ≤ y) :
    lam * min 1 (max (γ - y / lam) 0 / (γ - 1)) = Real.scadDeriv γ lam y := by
  have h1 : lam * (γ - y / lam) = γ * lam - y := by field_simp
  rw [mul_min_of_nonneg _ _ hlam.le, mul_one, ← mul_div_assoc,
    mul_max_of_nonneg _ _ hlam.le, mul_zero, h1, Real.scadDeriv_def, abs_of_nonneg hy]

/-- Equivalence of the SCAD integral definition with the Fan–Li piecewise-quadratic
`Real.scadPenalty` whenever $\lambda > 0$ and $\gamma > 1$. -/
theorem scadIntegralComponent_eq_scadPenalty_of_one_lt {lam γ : ℝ}
    (hlam : 0 < lam) (hγ : 1 < γ) (x : ℝ) :
    scadIntegralComponent lam γ x = Real.scadPenalty γ lam x := by
  rw [scadIntegralComponent_def, ← intervalIntegral.integral_const_mul]
  have hcongr : ∫ y in (0 : ℝ)..|x|, lam * min 1 (max (γ - y / lam) 0 / (γ - 1)) =
      ∫ y in (0 : ℝ)..|x|, Real.scadDeriv γ lam y := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (abs_nonneg x)] at hy
    exact scad_integrand_eq_scadDeriv hlam hy.1
  rw [hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (abs_nonneg x)
      (Real.continuous_scadPenalty hγ hlam.le).continuousOn
      (fun y hy ↦ Real.hasDerivAt_scadPenalty_of_pos hγ hlam.le hy.1)
      ((Real.continuous_scadDeriv γ lam).intervalIntegrable 0 |x|),
    Real.scadPenalty_abs, Real.scadPenalty_zero hlam.le, sub_zero]

/-- For $\lambda > 0$ and $\gamma > 2$, `scadIntegralComponent lam γ x` coincides with
`Real.scadPenalty γ lam x`. -/
theorem scadIntegralComponent_eq_scadPenalty {lam γ : ℝ}
    (hlam : 0 < lam) (hγ : 2 < γ) (x : ℝ) :
    scadIntegralComponent lam γ x = Real.scadPenalty γ lam x :=
  scadIntegralComponent_eq_scadPenalty_of_one_lt hlam (by linarith) x

/-- For $\lambda > 0$ and $\gamma > 2$, `scadIntegralComponent lam γ` is a univariate scale
component. -/
theorem isUnivariateScale_scadIntegralComponent {lam γ : ℝ} (hlam : 0 < lam) (hγ : 2 < γ) :
    IsUnivariateScale (scadIntegralComponent lam γ) := by
  have hγ1 : 1 < γ := by linarith
  have heq : scadIntegralComponent lam γ = Real.scadPenalty γ lam :=
    funext (scadIntegralComponent_eq_scadPenalty hlam hγ)
  rw [heq]
  exact
    { nonneg := Real.scadPenalty_nonneg hγ1 hlam.le
      eq_zero_iff := fun x ↦ Real.scadPenalty_eq_zero_iff hγ1 hlam
      mono_nonneg := Real.scadPenalty_monoOn hγ1 hlam.le
      anti_nonpos := fun x₁ hx₁ x₂ hx₂ h12 ↦ Real.scadPenalty_mono_abs hγ1 hlam.le (by
        rw [abs_of_nonpos hx₁, abs_of_nonpos hx₂]; linarith) }

/-- Coordinatewise family of SCAD integral components forms a scale family when $\lambda_i > 0$
and $\gamma_i > 2$ for all $i$. -/
theorem isScaleFamily_scadIntegral {n : ℕ} {lam γ : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hγ : ∀ i, 2 < γ i) :
    IsScaleFamily (fun i ↦ scadIntegralComponent (lam i) (γ i)) :=
  fun i ↦ isUnivariateScale_scadIntegralComponent (hlam i) (hγ i)

/-- The multivariate SCAD penalty `scadIntegralPenalty lam γ` is a scale function whenever
$\lambda_i > 0$ and $\gamma_i > 2$ for every coordinate $i$. -/
theorem isScaleFunction_scadIntegralPenalty {n : ℕ} {lam γ : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hγ : ∀ i, 2 < γ i) :
    IsScaleFunction (scadIntegralPenalty lam γ) :=
  (isScaleFamily_scadIntegral hlam hγ).isScaleFunction

/-- Univariate Minimax Concave Penalty (MCP) integral component
$\rho^{\mathrm{MCP}}_i(x, \lambda, \gamma) =
\lambda \int_0^{|x|} \max\bigl(1 - y / (\lambda \gamma), 0\bigr)\,dy$. -/
noncomputable def mcpIntegralComponent (lam γ x : ℝ) : ℝ :=
  lam * ∫ y in (0 : ℝ)..|x|, max (1 - y / (lam * γ)) 0

lemma mcpIntegralComponent_def (lam γ x : ℝ) :
    mcpIntegralComponent lam γ x =
      lam * ∫ y in (0 : ℝ)..|x|, max (1 - y / (lam * γ)) 0 := rfl

@[simp, grind =]
lemma mcpIntegralComponent_zero (lam γ : ℝ) :
    mcpIntegralComponent lam γ 0 = 0 := by
  simp [mcpIntegralComponent_def]

@[simp, grind =]
lemma mcpIntegralComponent_neg (lam γ x : ℝ) :
    mcpIntegralComponent lam γ (-x) = mcpIntegralComponent lam γ x := by
  simp [mcpIntegralComponent_def]

@[simp, grind =]
lemma mcpIntegralComponent_abs (lam γ x : ℝ) :
    mcpIntegralComponent lam γ |x| = mcpIntegralComponent lam γ x := by
  simp [mcpIntegralComponent_def]

/-- Separable multivariate Minimax Concave Penalty (MCP)
$\rho^{\mathrm{MCP}}(x, \lambda, \gamma) =
\sum_{i=1}^n \rho^{\mathrm{MCP}}_i(x_i, \lambda_i, \gamma_i)$. -/
noncomputable def mcpIntegralPenalty {n : ℕ} (lam γ x : Fin n → ℝ) : ℝ :=
  ∑ i, mcpIntegralComponent (lam i) (γ i) (x i)

lemma mcpIntegralPenalty_def {n : ℕ} (lam γ x : Fin n → ℝ) :
    mcpIntegralPenalty lam γ x = ∑ i, mcpIntegralComponent (lam i) (γ i) (x i) := rfl

lemma mcpIntegralPenalty_eq_scaleEval {n : ℕ} (lam γ : Fin n → ℝ) :
    mcpIntegralPenalty lam γ = scaleEval (fun i ↦ mcpIntegralComponent (lam i) (γ i)) := rfl

@[simp, grind =]
lemma mcpIntegralPenalty_zero {n : ℕ} (lam γ : Fin n → ℝ) :
    mcpIntegralPenalty lam γ 0 = 0 := by
  simp [mcpIntegralPenalty_def]

/-- Continuity of `mcpIntegralComponent lam γ` on $\mathbb{R}$ for arbitrary parameters. -/
@[continuity, fun_prop]
theorem continuous_mcpIntegralComponent (lam γ : ℝ) :
    Continuous (mcpIntegralComponent lam γ) := by
  rw [show mcpIntegralComponent lam γ = _ from funext (mcpIntegralComponent_def lam γ)]
  have hint : ∀ a b, IntervalIntegrable
      (fun y ↦ max (1 - y / (lam * γ)) 0) MeasureTheory.volume a b :=
    fun a b ↦ (by fun_prop : Continuous _).intervalIntegrable a b
  exact continuous_const.mul ((intervalIntegral.continuous_primitive hint 0).comp continuous_abs)

/-- Lower semicontinuity of `mcpIntegralComponent lam γ` on $\mathbb{R}$. -/
theorem lowerSemicontinuous_mcpIntegralComponent (lam γ : ℝ) :
    LowerSemicontinuous (mcpIntegralComponent lam γ) :=
  (continuous_mcpIntegralComponent lam γ).lowerSemicontinuous

/-- Piecewise-quadratic closed-form expression of the univariate Minimax Concave Penalty (MCP):
$\lambda |x| - |x|^2 / (2\gamma)$ on $|x| \le \lambda \gamma$, and $\lambda^2 \gamma / 2$ beyond
$\lambda \gamma$. -/
noncomputable def mcpPenalty (lam γ x : ℝ) : ℝ :=
  if |x| ≤ lam * γ then lam * |x| - |x| ^ 2 / (2 * γ)
  else lam ^ 2 * γ / 2

lemma mcpPenalty_def (lam γ x : ℝ) :
    mcpPenalty lam γ x =
      if |x| ≤ lam * γ then lam * |x| - |x| ^ 2 / (2 * γ)
      else lam ^ 2 * γ / 2 := rfl

@[simp, grind =]
lemma mcpPenalty_neg (lam γ x : ℝ) : mcpPenalty lam γ (-x) = mcpPenalty lam γ x := by
  simp [mcpPenalty_def]

@[simp, grind =]
lemma mcpPenalty_abs (lam γ x : ℝ) : mcpPenalty lam γ |x| = mcpPenalty lam γ x := by
  simp [mcpPenalty_def]

lemma mcpPenalty_zero {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 ≤ γ) :
    mcpPenalty lam γ 0 = 0 := by
  have hnn : 0 ≤ lam * γ := mul_nonneg hlam hγ
  rw [mcpPenalty_def, abs_zero, ite_eq_left hnn]
  ring

/-- Clamped branch-free identity for `mcpPenalty` when $\gamma > 0$. -/
theorem mcpPenalty_eq_clamped {lam γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    mcpPenalty lam γ x = lam * min |x| (lam * γ) - (min |x| (lam * γ)) ^ 2 / (2 * γ) := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  rw [mcpPenalty_def]
  rcases le_or_gt |x| (lam * γ) with h | h
  · rw [ite_eq_left h, min_eq_left h]
  · rw [ite_eq_right (not_le.mpr h), min_eq_right h.le]
    field_simp
    ring

theorem continuous_mcpPenalty {lam γ : ℝ} (hγ : 0 < γ) : Continuous (mcpPenalty lam γ) := by
  rw [show mcpPenalty lam γ = fun x ↦
      lam * min |x| (lam * γ) - (min |x| (lam * γ)) ^ 2 / (2 * γ) from
    funext (mcpPenalty_eq_clamped hγ)]
  fun_prop

private lemma hasDerivAt_mcp_quad (lam γ t : ℝ) (hγ : 0 < γ) :
    HasDerivAt (fun s : ℝ ↦ lam * s - s ^ 2 / (2 * γ)) (lam - t / γ) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
    simpa using (hasDerivAt_id t).const_mul lam
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * γ)) (2 * t / (2 * γ)) t :=
    (by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t).div_const
      (2 * γ)
  convert hlin.sub hsq using 1
  have hγ0 : γ ≠ 0 := hγ.ne'
  field_simp

private lemma hasDerivAt_mcpPenalty_of_pos {lam γ t : ℝ}
    (hlam : 0 < lam) (hγ : 0 < γ) (ht : 0 < t) :
    HasDerivAt (mcpPenalty lam γ) (lam * max (1 - t / (lam * γ)) 0) t := by
  have hprod : 0 < lam * γ := mul_pos hlam hγ
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hγ0 : γ ≠ 0 := hγ.ne'
  rcases lt_trichotomy t (lam * γ) with hlt | rfl | hgt
  · have hmax : max (1 - t / (lam * γ)) 0 = 1 - t / (lam * γ) :=
      max_eq_left (sub_nonneg.mpr ((div_le_one hprod).mpr hlt.le))
    rw [hmax, show lam * (1 - t / (lam * γ)) = lam - t / γ by field_simp]
    refine (hasDerivAt_mcp_quad lam γ t hγ).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht hlt] with s ⟨hs0, hslt⟩
    rw [mcpPenalty_def, abs_of_pos hs0, ite_eq_left hslt.le]
  · rw [div_self hprod.ne', sub_self, max_self, mul_zero]
    have hleft : HasDerivWithinAt (mcpPenalty lam γ) 0 (Iic (lam * γ)) (lam * γ) := by
      have hbase : HasDerivWithinAt (fun s : ℝ ↦ lam * s - s ^ 2 / (2 * γ)) 0
          (Iic (lam * γ)) (lam * γ) := by
        convert (hasDerivAt_mcp_quad lam γ (lam * γ) hγ).hasDerivWithinAt
          (s := Iic (lam * γ)) using 1
        field_simp
        ring
      refine hbase.congr_of_eventuallyEq ?_ (by
        rw [mcpPenalty_def, abs_of_pos hprod, ite_eq_left le_rfl])
      filter_upwards [inter_mem_nhdsWithin (Iic (lam * γ)) (Ioi_mem_nhds hprod)]
        with s ⟨hs_le, hs_pos⟩
      rw [mcpPenalty_def, abs_of_pos hs_pos, ite_eq_left (mem_Iic.mp hs_le)]
    have hright : HasDerivWithinAt (mcpPenalty lam γ) 0 (Ici (lam * γ)) (lam * γ) := by
      have hbase : HasDerivWithinAt (fun _ : ℝ ↦ lam ^ 2 * γ / 2) 0
          (Ici (lam * γ)) (lam * γ) := (hasDerivAt_const (lam * γ) _).hasDerivWithinAt
      refine hbase.congr_of_eventuallyEq ?_ (by
        rw [mcpPenalty_def, abs_of_pos hprod, ite_eq_left le_rfl]; field_simp; ring)
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hprod hs
      rcases eq_or_lt_of_le hs with rfl | hslt
      · rw [mcpPenalty_def, abs_of_pos hprod, ite_eq_left le_rfl]; field_simp; ring
      · rw [mcpPenalty_def, abs_of_pos hs_pos, ite_eq_right (not_le.mpr hslt)]
    exact hasDerivWithinAt_univ.mp (by simpa only [Iic_union_Ici] using hleft.union hright)
  · have hmax : max (1 - t / (lam * γ)) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr ((one_le_div hprod).mpr hgt.le))
    rw [hmax, mul_zero]
    refine (hasDerivAt_const t (lam ^ 2 * γ / 2)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    have hs_pos : 0 < s := lt_trans hprod hs
    rw [mcpPenalty_def, abs_of_pos hs_pos, ite_eq_right (not_le.mpr hs)]

/-- Exact evaluation of `mcpIntegralComponent lam γ x` via the Fundamental Theorem of Calculus:
for $\lambda > 0$ and $\gamma > 0$, the integral MCP coincides with the piecewise-quadratic
closed form `mcpPenalty lam γ x`. -/
theorem mcpIntegralComponent_eq_mcpPenalty {lam γ : ℝ}
    (hlam : 0 < lam) (hγ : 0 < γ) (x : ℝ) :
    mcpIntegralComponent lam γ x = mcpPenalty lam γ x := by
  rw [mcpIntegralComponent_def, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (abs_nonneg x)
      (continuous_mcpPenalty hγ).continuousOn
      (fun y hy ↦ hasDerivAt_mcpPenalty_of_pos hlam hγ hy.1)
      ((by fun_prop : Continuous (fun y ↦ lam * max (1 - y / (lam * γ)) 0)).intervalIntegrable
        0 |x|),
    mcpPenalty_abs, mcpPenalty_zero hlam.le hγ.le, sub_zero]

/-- Explicit closed form of `mcpIntegralComponent` as a piecewise `if-then-else` expression for
$\lambda > 0$ and $\gamma > 0$. -/
theorem mcpIntegralComponent_eq_ite {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) (x : ℝ) :
    mcpIntegralComponent lam γ x =
      if |x| ≤ lam * γ then lam * |x| - |x| ^ 2 / (2 * γ)
      else lam ^ 2 * γ / 2 :=
  mcpIntegralComponent_eq_mcpPenalty hlam hγ x

/-- Quadratic active region of MCP: for $\lambda > 0$, $\gamma > 0$, and $|x| \le \lambda \gamma$,
`mcpIntegralComponent lam γ x = lam * |x| - |x| ^ 2 / (2 * γ)`. -/
theorem mcpIntegralComponent_eq_of_le {lam γ x : ℝ}
    (hlam : 0 < lam) (hγ : 0 < γ) (hx : |x| ≤ lam * γ) :
    mcpIntegralComponent lam γ x = lam * |x| - |x| ^ 2 / (2 * γ) := by
  rw [mcpIntegralComponent_eq_ite hlam hγ x, ite_eq_left hx]

/-- Constant saturation region of MCP: for $\lambda > 0$, $\gamma > 0$, and
$\lambda \gamma \le |x|$, `mcpIntegralComponent lam γ x = lam ^ 2 * γ / 2`. -/
theorem mcpIntegralComponent_eq_of_ge {lam γ x : ℝ}
    (hlam : 0 < lam) (hγ : 0 < γ) (hx : lam * γ ≤ |x|) :
    mcpIntegralComponent lam γ x = lam ^ 2 * γ / 2 := by
  rw [mcpIntegralComponent_eq_ite hlam hγ x]
  rcases eq_or_lt_of_le hx with heq | hlt
  · rw [ite_eq_left heq.ge, ← heq]
    have hγ0 : γ ≠ 0 := hγ.ne'
    field_simp
    ring
  · rw [ite_eq_right (not_le.mpr hlt)]

/-- For $\lambda > 0$ and $\gamma > 0$, `mcpIntegralComponent lam γ` is a univariate scale
component. -/
theorem isUnivariateScale_mcpIntegralComponent {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) :
    IsUnivariateScale (mcpIntegralComponent lam γ) := by
  have hmono : MonotoneOn (mcpPenalty lam γ) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuous_mcpPenalty hγ).continuousOn
      (by rw [interior_Ici]; exact fun y hy ↦
        (hasDerivAt_mcpPenalty_of_pos hlam hγ hy).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]
    intro y hy
    rw [(hasDerivAt_mcpPenalty_of_pos hlam hγ hy).deriv]
    exact mul_nonneg hlam.le (le_max_right _ _)
  have heq : mcpIntegralComponent lam γ = mcpPenalty lam γ :=
    funext (mcpIntegralComponent_eq_mcpPenalty hlam hγ)
  rw [heq]
  refine IsUnivariateScale.of_even_monoOn (mcpPenalty_neg lam γ)
    (mcpPenalty_zero hlam.le hγ.le) (fun x hx ↦ ?_) hmono
  set u := min x (lam * γ)
  have hu_pos : 0 < u := lt_min hx (mul_pos hlam hγ)
  have hu_le : u ≤ lam * γ := min_le_right _ _
  have hval : mcpPenalty lam γ u = u * (lam - u / (2 * γ)) := by
    rw [mcpPenalty_def, abs_of_pos hu_pos, ite_eq_left hu_le]
    ring
  have hhalf : u / (2 * γ) ≤ lam / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hpos_u : 0 < mcpPenalty lam γ u := by
    rw [hval]
    exact mul_pos hu_pos (by linarith)
  exact lt_of_lt_of_le hpos_u (hmono hu_pos.le hx.le (min_le_left _ _))

/-- Coordinatewise family of MCP integral components forms a scale family when $\lambda_i > 0$
and $\gamma_i > 0$ for all $i$. -/
theorem isScaleFamily_mcpIntegral {n : ℕ} {lam γ : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hγ : ∀ i, 0 < γ i) :
    IsScaleFamily (fun i ↦ mcpIntegralComponent (lam i) (γ i)) :=
  fun i ↦ isUnivariateScale_mcpIntegralComponent (hlam i) (hγ i)

/-- The multivariate MCP penalty `mcpIntegralPenalty lam γ` is a scale function whenever
$\lambda_i > 0$ and $\gamma_i > 0$ for every coordinate $i$. -/
theorem isScaleFunction_mcpIntegralPenalty {n : ℕ} {lam γ : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hγ : ∀ i, 0 < γ i) :
    IsScaleFunction (mcpIntegralPenalty lam γ) :=
  (isScaleFamily_mcpIntegral hlam hγ).isScaleFunction

/-! ### 3. $\ell_p$ and $\ell_0$ norm-bounding scale representations and erratum witnesses -/

/-- The $\ell_p$ functional $\|x\|_p = \bigl(\sum_{i=1}^n |x_i|^p\bigr)^{1/p}$ on
$\mathbb{R}^n$ (a norm for $p \ge 1$ and a quasinorm for $p \in (0, 1)$). -/
noncomputable def lpNorm {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, |x i| ^ p) ^ (1 / p)

lemma lpNorm_def {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    lpNorm p x = (∑ i, |x i| ^ p) ^ (1 / p) := rfl

lemma lpNorm_nonneg {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) p) (1 / p)

@[simp, grind =]
lemma lpNorm_neg {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm_def]

lemma lpNorm_zero {n : ℕ} {p : ℝ} (hp : 0 < p) : lpNorm p (0 : Fin n → ℝ) = 0 := by
  simp [lpNorm_def, Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Univariate $\ell_p$ scale component $x \mapsto |x|^p$ on $\mathbb{R}$. -/
noncomputable def lpScaleComponent (p x : ℝ) : ℝ :=
  |x| ^ p

lemma lpScaleComponent_def (p x : ℝ) : lpScaleComponent p x = |x| ^ p := rfl

lemma lpScaleComponent_nonneg (p x : ℝ) : 0 ≤ lpScaleComponent p x :=
  Real.rpow_nonneg (abs_nonneg x) p

@[simp, grind =]
lemma lpScaleComponent_neg (p x : ℝ) : lpScaleComponent p (-x) = lpScaleComponent p x := by
  simp [lpScaleComponent_def]

@[simp, grind =]
lemma lpScaleComponent_abs (p x : ℝ) : lpScaleComponent p |x| = lpScaleComponent p x := by
  simp [lpScaleComponent_def]

lemma lpScaleComponent_zero {p : ℝ} (hp : 0 < p) : lpScaleComponent p 0 = 0 := by
  simp [lpScaleComponent_def, Real.zero_rpow hp.ne']

/-- For $p > 0$, `lpScaleComponent p` ($x \mapsto |x|^p$) is a univariate scale component. -/
theorem isUnivariateScale_lpScaleComponent {p : ℝ} (hp : 0 < p) :
    IsUnivariateScale (lpScaleComponent p) := by
  refine IsUnivariateScale.of_even_monoOn (lpScaleComponent_neg p) (lpScaleComponent_zero hp)
    (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h12 ↦ ?_)
  · rw [lpScaleComponent_def, abs_of_pos hx]
    exact Real.rpow_pos_of_pos hx p
  · rw [lpScaleComponent_def, lpScaleComponent_def, abs_of_nonneg hx₁, abs_of_nonneg hx₂]
    exact Real.rpow_le_rpow hx₁ h12 hp.le

/-- Continuity of `lpScaleComponent p` for $p \ge 0$. -/
@[continuity, fun_prop]
theorem continuous_lpScaleComponent {p : ℝ} (hp : 0 ≤ p) :
    Continuous (lpScaleComponent p) := by
  rw [show lpScaleComponent p = fun x ↦ |x| ^ p from funext (lpScaleComponent_def p)]
  exact continuous_abs.rpow_const fun _ ↦ Or.inr hp

/-- Lower semicontinuity of `lpScaleComponent p` for $p > 0$. -/
theorem lowerSemicontinuous_lpScaleComponent {p : ℝ} (hp : 0 < p) :
    LowerSemicontinuous (lpScaleComponent p) :=
  (continuous_lpScaleComponent hp.le).lowerSemicontinuous

/-- The constant coordinate family of `lpScaleComponent p` forms a scale family for $p > 0$. -/
theorem isScaleFamily_lpScaleComponent {n : ℕ} {p : ℝ} (hp : 0 < p) :
    IsScaleFamily (fun _ : Fin n ↦ lpScaleComponent p) :=
  fun _ ↦ isUnivariateScale_lpScaleComponent hp

/-- The $\ell_p$ power sum $x \mapsto \sum_{i=1}^n |x_i|^p$ is a scale function for $p > 0$. -/
theorem isScaleFunction_lpScale {n : ℕ} {p : ℝ} (hp : 0 < p) :
    IsScaleFunction (scaleEval (fun _ : Fin n ↦ lpScaleComponent p)) :=
  (isScaleFamily_lpScaleComponent hp).isScaleFunction

/-- Exact sublevel equivalence for $\ell_p$ norm-bounding constraints ($p > 0$, $\beta \ge 0$):
$\|x\|_p \le \beta \iff \sum_{i=1}^n |x_i|^p \le \beta^p$. -/
theorem lpNorm_le_iff_scaleEval_le {n : ℕ} {p β : ℝ} (hp : 0 < p) (hβ : 0 ≤ β)
    (x : Fin n → ℝ) :
    lpNorm p x ≤ β ↔ scaleEval (fun _ ↦ lpScaleComponent p) x ≤ β ^ p := by
  rw [lpNorm_def, scaleEval_def]
  simp_rw [lpScaleComponent_def]
  set S := ∑ i : Fin n, |x i| ^ p
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) p
  have hp_inv : 0 ≤ 1 / p := one_div_nonneg.mpr hp.le
  constructor
  · intro hle
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hS (1 / p)) hle hp.le
    rwa [← Real.rpow_mul hS, one_div_mul_cancel hp.ne', Real.rpow_one] at hpow
  · intro hle
    have hpow := Real.rpow_le_rpow hS hle hp_inv
    rwa [← Real.rpow_mul hβ, mul_one_div_cancel hp.ne', Real.rpow_one] at hpow

/-- The $\ell_0$ sparsity count $\|x\|_0 = \sum_{i=1}^n \mathbf{1}_{x_i \ne 0}$ on
$\mathbb{R}^n$. -/
noncomputable def l0Norm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, if x i = 0 then (0 : ℝ) else 1

lemma l0Norm_def {n : ℕ} (x : Fin n → ℝ) :
    l0Norm x = ∑ i, if x i = 0 then (0 : ℝ) else 1 := rfl

@[simp, grind =]
lemma l0Norm_zero {n : ℕ} : l0Norm (0 : Fin n → ℝ) = 0 := by
  simp [l0Norm_def]

@[simp, grind =]
lemma l0Norm_neg {n : ℕ} (x : Fin n → ℝ) : l0Norm (-x) = l0Norm x := by
  simp [l0Norm_def]

/-- Univariate $\ell_0$ indicator scale component: $0$ at $x = 0$ and $1$ for $x \ne 0$. -/
noncomputable def l0ScaleComponent (x : ℝ) : ℝ :=
  if x = 0 then (0 : ℝ) else 1

lemma l0ScaleComponent_def (x : ℝ) :
    l0ScaleComponent x = if x = 0 then (0 : ℝ) else 1 := rfl

@[simp, grind =]
lemma l0ScaleComponent_zero : l0ScaleComponent 0 = 0 := by
  simp [l0ScaleComponent_def]

lemma l0ScaleComponent_of_ne_zero {x : ℝ} (hx : x ≠ 0) : l0ScaleComponent x = 1 := by
  rw [l0ScaleComponent_def, ite_eq_right hx]

@[simp, grind =]
lemma l0ScaleComponent_neg (x : ℝ) : l0ScaleComponent (-x) = l0ScaleComponent x := by
  simp [l0ScaleComponent_def]

lemma l0ScaleComponent_nonneg (x : ℝ) : 0 ≤ l0ScaleComponent x := by
  rw [l0ScaleComponent_def]
  split_ifs <;> norm_num

/-- The discontinuous $\ell_0$ indicator `l0ScaleComponent` is a univariate scale component. -/
theorem isUnivariateScale_l0ScaleComponent : IsUnivariateScale l0ScaleComponent := by
  refine IsUnivariateScale.of_even_monoOn l0ScaleComponent_neg l0ScaleComponent_zero
    (fun x hx ↦ by rw [l0ScaleComponent_of_ne_zero hx.ne']; norm_num)
    (fun x₁ hx₁ x₂ _ h12 ↦ ?_)
  rcases eq_or_lt_of_le hx₁ with rfl | hx₁_pos
  · rw [l0ScaleComponent_zero]
    exact l0ScaleComponent_nonneg x₂
  · rw [l0ScaleComponent_of_ne_zero hx₁_pos.ne',
      l0ScaleComponent_of_ne_zero (lt_of_lt_of_le hx₁_pos h12).ne']

/-- Lower semicontinuity of the discontinuous $\ell_0$ indicator `l0ScaleComponent` on
$\mathbb{R}$. -/
theorem lowerSemicontinuous_l0ScaleComponent : LowerSemicontinuous l0ScaleComponent := by
  intro x y hy
  rcases eq_or_ne x 0 with rfl | hx
  · rw [l0ScaleComponent_zero] at hy
    exact Eventually.of_forall fun x' ↦ lt_of_lt_of_le hy (l0ScaleComponent_nonneg x')
  · rw [l0ScaleComponent_of_ne_zero hx] at hy
    filter_upwards [isOpen_ne.eventually_mem hx] with x' hx'
    rwa [l0ScaleComponent_of_ne_zero hx']

/-- The constant coordinate family of `l0ScaleComponent` forms a scale family. -/
theorem isScaleFamily_l0ScaleComponent {n : ℕ} :
    IsScaleFamily (fun _ : Fin n ↦ l0ScaleComponent) :=
  fun _ ↦ isUnivariateScale_l0ScaleComponent

lemma l0Norm_eq_scaleEval {n : ℕ} (x : Fin n → ℝ) :
    l0Norm x = scaleEval (fun _ ↦ l0ScaleComponent) x := rfl

/-- The $\ell_0$ sparsity count `l0Norm` is directly a multivariate scale function. -/
theorem isScaleFunction_l0Norm {n : ℕ} : IsScaleFunction (l0Norm (n := n)) :=
  isScaleFamily_l0ScaleComponent.isScaleFunction

/-- Exact sublevel equivalence for $\ell_0$ norm-bounding constraints:
$\|x\|_0 \le \beta \iff \sum_{i=1}^n \mathbf{1}_{x_i \ne 0} \le \beta$. -/
theorem l0Norm_le_iff_scaleEval_le {n : ℕ} (x : Fin n → ℝ) (β : ℝ) :
    l0Norm x ≤ β ↔ scaleEval (fun _ ↦ l0ScaleComponent) x ≤ β :=
  Iff.rfl

/-- Counterexample witness at $p = 1$: the unguarded power $x \mapsto x^1$ without absolute value
is not a univariate scale component because $(-1)^1 = -1 < 0$. -/
theorem not_isUnivariateScale_raw_pow_one :
    ¬ IsUnivariateScale (fun x : ℝ ↦ x ^ (1 : ℝ)) := by
  intro h
  have hnn := h.nonneg (-1)
  rw [Real.rpow_one] at hnn
  linarith

/-- Counterexample witness at $n = 1$, $p = 1$, $\beta = 1/2$: the sublevel constraint
$\|x\|_1 \le 1/2$ is not equivalent to $\sum_i x_i^1 \le (1/2)^1$ at $x = (-1)$. -/
theorem not_lpNorm_one_iff_raw_pow_one :
    ∃ x : Fin 1 → ℝ,
      ¬ (lpNorm 1 x ≤ (1 / 2 : ℝ) ↔ (∑ i, x i ^ (1 : ℝ)) ≤ (1 / 2 : ℝ) ^ (1 : ℝ)) := by
  refine ⟨fun _ ↦ -1, ?_⟩
  rw [lpNorm_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, abs_neg, abs_one,
    div_self (one_ne_zero : (1 : ℝ) ≠ 0), Real.rpow_one]
  norm_num

/-! ### 4. SCAD-penalized linear regression objective -/

/-- SCAD-penalized linear regression objective
$\|y - X\beta\|_2^2 + \rho^{\mathrm{SCAD}}(\beta, \lambda, \gamma)$ for design matrix
$X \in \mathbb{R}^{m \times p}$, response vector $y \in \mathbb{R}^m$, regularization weights
$\lambda \in \mathbb{R}^p$, concavity parameters $\gamma \in \mathbb{R}^p$, and coefficient vector
$\beta \in \mathbb{R}^p$. -/
noncomputable def scadRegressionObj {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ)
    (y : Fin m → ℝ) (lam γ β : Fin p → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (y - X *ᵥ β)‖ ^ 2 + scadIntegralPenalty lam γ β

lemma scadRegressionObj_def {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ)
    (y : Fin m → ℝ) (lam γ β : Fin p → ℝ) :
    scadRegressionObj X y lam γ β =
      ‖WithLp.toLp 2 (y - X *ᵥ β)‖ ^ 2 + scadIntegralPenalty lam γ β := rfl

/-- Explicit coordinate expansion of `scadRegressionObj` as residual sum of squares plus the
separable SCAD integral penalty. -/
theorem scadRegressionObj_eq_sum_sq_add {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ)
    (y : Fin m → ℝ) (lam γ β : Fin p → ℝ) :
    scadRegressionObj X y lam γ β =
      (∑ i : Fin m, (y i - (X *ᵥ β) i) ^ 2) + scadIntegralPenalty lam γ β := by
  rw [scadRegressionObj_def, EuclideanSpace.real_norm_sq_eq]
  rfl

/-- Explicit closed-form expansion of `scadRegressionObj` in terms of `Real.scadPenalty` when
$\lambda_j > 0$ and $\gamma_j > 2$ for every feature $j$. -/
theorem scadRegressionObj_eq_sum_sq_add_scadPenalty {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ)
    (y : Fin m → ℝ) {lam γ : Fin p → ℝ} (hlam : ∀ j, 0 < lam j) (hγ : ∀ j, 2 < γ j)
    (β : Fin p → ℝ) :
    scadRegressionObj X y lam γ β =
      (∑ i : Fin m, (y i - (X *ᵥ β) i) ^ 2) +
        ∑ j : Fin p, Real.scadPenalty (γ j) (lam j) (β j) := by
  rw [scadRegressionObj_eq_sum_sq_add, scadIntegralPenalty_def]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ scadIntegralComponent_eq_scadPenalty (hlam j) (hγ j) (β j)

/-- Nonnegativity of `scadRegressionObj` under valid SCAD parameters ($\lambda_j > 0$,
$\gamma_j > 2$). -/
theorem scadRegressionObj_nonneg {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ)
    (y : Fin m → ℝ) {lam γ : Fin p → ℝ} (hlam : ∀ j, 0 < lam j) (hγ : ∀ j, 2 < γ j)
    (β : Fin p → ℝ) :
    0 ≤ scadRegressionObj X y lam γ β :=
  add_nonneg (sq_nonneg _)
    ((isScaleFunction_scadIntegralPenalty hlam hγ).nonneg β)

/-- Continuity of the SCAD-penalized regression objective $\beta \mapsto
\text{scadRegressionObj } X \ y \ \lambda \ \gamma \ \beta$. -/
theorem continuous_scadRegressionObj {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ)
    (y : Fin m → ℝ) (lam γ : Fin p → ℝ) :
    Continuous (scadRegressionObj X y lam γ) := by
  have hres : Continuous (fun β : Fin p → ℝ ↦ ∑ i : Fin m, (y i - (X *ᵥ β) i) ^ 2) := by
    simp only [mulVec, dotProduct]
    fun_prop
  have hpen : Continuous (scadIntegralPenalty lam γ) := by
    rw [show scadIntegralPenalty lam γ = _ from funext (scadIntegralPenalty_def lam γ)]
    fun_prop
  rw [show scadRegressionObj X y lam γ = _ from funext (scadRegressionObj_eq_sum_sq_add X y lam γ)]
  exact hres.add hpen

/-- Scale-penalty decomposition of `scadRegressionObj`: when $\lambda_j > 0$ and $\gamma_j > 2$
for all $j$, the regularization term of `scadRegressionObj` is a scale function. -/
theorem isScaleFunction_scadRegressionPenalty {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ)
    (y : Fin m → ℝ) {lam γ : Fin p → ℝ} (hlam : ∀ j, 0 < lam j) (hγ : ∀ j, 2 < γ j) :
    ∃ φ : (Fin p → ℝ) → ℝ, IsScaleFunction φ ∧
      ∀ β, scadRegressionObj X y lam γ β = ‖WithLp.toLp 2 (y - X *ᵥ β)‖ ^ 2 + φ β :=
  ⟨scadIntegralPenalty lam γ, isScaleFunction_scadIntegralPenalty hlam hγ, fun _ ↦ rfl⟩

/-! ### 5. Benchmark evaluations on canonical parameter regimes -/

/-- Benchmark evaluation of SCAD and MCP at the experimental parameter pair
$(\lambda, \gamma) = (1, 3)$, confirming exact piecewise transitions and nonconvex saturation. -/
theorem benchmark_scad_mcp_one_three :
    IsUnivariateScale (scadIntegralComponent 1 3) ∧
      scadIntegralComponent 1 3 (1 / 2) = 1 / 2 ∧
      scadIntegralComponent 1 3 2 = 7 / 4 ∧
      scadIntegralComponent 1 3 4 = 2 ∧
      IsUnivariateScale (mcpIntegralComponent 1 3) ∧
      mcpIntegralComponent 1 3 2 = 4 / 3 ∧
      mcpIntegralComponent 1 3 4 = 3 / 2 := by
  refine ⟨isUnivariateScale_scadIntegralComponent (by norm_num) (by norm_num), ?_, ?_, ?_,
    isUnivariateScale_mcpIntegralComponent (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [scadIntegralComponent_eq_scadPenalty (by norm_num) (by norm_num),
      Real.scadPenalty_eq_mul_abs_of_le (by norm_num)]
    norm_num
  · rw [scadIntegralComponent_eq_scadPenalty (by norm_num) (by norm_num),
      Real.scadPenalty_eq_mid_of_le (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [scadIntegralComponent_eq_scadPenalty (by norm_num) (by norm_num),
      Real.scadPenalty_eq_const_of_ge (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [mcpIntegralComponent_eq_of_le (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [mcpIntegralComponent_eq_of_ge (by norm_num) (by norm_num) (by norm_num)]
    norm_num

end Papers.arxiv_2505_03899
