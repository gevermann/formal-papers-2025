/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19428.FellerTransition
public import Papers.arxiv_2504_19428.SamplingMixtures

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Conditional Ancestor Distributions Given Initial and Final Populations

This module formalizes the conditional ancestor distributions of the Feller branching diffusion
conditioned on both initial state $X(0) = x_0 > 0$ and final state $X(t) = x > 0$ under standard
Lean axioms, following Burden and Griffiths, *The Feller diffusion conditioned on a single
ancestral founder* (`arXiv:2504.19428`):

1. **Dimensionless Bessel parameter $w$**: `fellerBesselW`, its positivity (`fellerBesselW_pos`),
   drift-sign invariance (`fellerBesselW_abs`), critical specialization
   (`fellerBesselW_zero_alpha`), and hyperbolic-sine representation (`fellerBesselW_eq_sinh`).
2. **Conditional population and sample ancestor distributions**: `ancestorsGivenX0XProb`,
   `theorem_ancestorsGivenX0X`, probability mass normalization (`ancestorsGivenX0XProb_nonneg`,
   `hasSum_ancestorsGivenX0XProb`), `sampleGivenX0XProb`, `theorem_sampleGivenX0X`, and
   finite-sample normalization (`sampleGivenX0XProb_nonneg`, `sum_sampleGivenX0XProb`,
   `hasSum_sampleGivenX0XProb`).
3. **Single-ancestor specializations and large-sample limit**: single-ancestor population
   probability (`ancestorsGivenX0XProb_one`), single-ancestor sample probability
   (`sampleGivenX0XProb_one`), ascending-order modified Bessel asymptotic
   (`tendsto_factorial_mul_besselI_div_pow`), and large-$n$ recovery of `ancestorsGivenX0XProb`
   from `sampleGivenX0XProb` (`tendsto_sampleGivenX0XProb_atTop`).

## Main declarations

* `Papers.«arxiv-2504.19428».fellerBesselW`, `Papers.«arxiv-2504.19428».fellerBesselW_pos`,
  `Papers.«arxiv-2504.19428».fellerBesselW_abs`,
  `Papers.«arxiv-2504.19428».fellerBesselW_zero_alpha`,
  `Papers.«arxiv-2504.19428».fellerBesselW_eq_sinh`
* `Papers.«arxiv-2504.19428».ancestorsGivenX0XProb`,
  `Papers.«arxiv-2504.19428».theorem_ancestorsGivenX0X`,
  `Papers.«arxiv-2504.19428».hasSum_ancestorsGivenX0XProb`
* `Papers.«arxiv-2504.19428».sampleGivenX0XProb`,
  `Papers.«arxiv-2504.19428».theorem_sampleGivenX0X`,
  `Papers.«arxiv-2504.19428».sum_sampleGivenX0XProb`,
  `Papers.«arxiv-2504.19428».hasSum_sampleGivenX0XProb`
* `Papers.«arxiv-2504.19428».ancestorsGivenX0XProb_one`,
  `Papers.«arxiv-2504.19428».sampleGivenX0XProb_one`,
  `Papers.«arxiv-2504.19428».tendsto_factorial_mul_besselI_div_pow`,
  `Papers.«arxiv-2504.19428».tendsto_sampleGivenX0XProb_atTop`

## Source correspondence

* Appendix D.1 (`\label{sec:ancestorsGiven_x0andx}`) of
  `paper_SingleFounder_v56_arxiv.tex` (`arXiv:2504.19428`):
  - Dimensionless parameter $w$: `fellerBesselW`, `fellerBesselW_pos`, `fellerBesselW_abs`,
    `fellerBesselW_zero_alpha`, `fellerBesselW_eq_sinh`.
  - `\label{ancestorsGivenX0X}`: `ancestorsGivenX0XProb`, `theorem_ancestorsGivenX0X`,
    `hasSum_ancestorsGivenX0XProb`.
  - `\label{sampleGivenX0X}`: `sampleGivenX0XProb`, `theorem_sampleGivenX0X`,
    `sum_sampleGivenX0XProb`, `hasSum_sampleGivenX0XProb`.
  - `\label{1AncestorGivenX0X}` (matching Burden and Simon (2016), Eq. (44), and Burden and
    Soewongsono (2019), Corollary 1): `ancestorsGivenX0XProb_one`.
  - Single-ancestor sample specialization (matching Burden and Soewongsono (2019), Theorem 1) and
    $n \to \infty$ recovery via Abramowitz and Stegun (1965), p. 375:
    `sampleGivenX0XProb_one`, `tendsto_factorial_mul_besselI_div_pow`,
    `tendsto_sampleGivenX0XProb_atTop`.

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2504_19428

/-! ### Dimensionless Bessel Parameter $w$ -/

/-- The dimensionless modified Bessel parameter
$w = \sqrt{x x_0 \mu(t; \alpha) / \beta(t; \alpha)}$ governing the conditional ancestral
distributions given $X(0) = x_0$ and $X(t) = x$. -/
def fellerBesselW (α x₀ x t : ℝ) : ℝ :=
  Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t)

/-- Definitional unfolding of `fellerBesselW`. -/
theorem fellerBesselW_def (α x₀ x t : ℝ) :
    fellerBesselW α x₀ x t = Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t) :=
  (rfl)

/-- Positivity of `fellerBesselW` for $\alpha \in \mathbb{R}$, $x_0 > 0$, $x > 0$, and $t > 0$. -/
theorem fellerBesselW_pos (α : ℝ) {x₀ x t : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) (ht : 0 < t) :
    0 < fellerBesselW α x₀ x t := by
  rw [fellerBesselW_def]
  have hmu := fellerMu_pos α ht
  have hbeta := fellerBeta_pos α ht
  positivity

/-- Drift-sign invariance of `fellerBesselW` for $\alpha \in \mathbb{R}$, $x_0 \ge 0$,
$x \ge 0$, and $t > 0$: $w(\alpha) = w(|\alpha|)$. -/
theorem fellerBesselW_abs (α : ℝ) {x₀ x : ℝ} (hx₀ : 0 ≤ x₀) (hx : 0 ≤ x) {t : ℝ} (ht : 0 < t) :
    fellerBesselW α x₀ x t = fellerBesselW |α| x₀ x t := by
  rw [fellerBesselW_def, fellerBesselW_def, mul_div_assoc, mul_div_assoc,
    Real.sqrt_mul (mul_nonneg hx hx₀), Real.sqrt_mul (mul_nonneg hx hx₀),
    fellerMu_div_fellerBeta_abs α ht]

/-- Critical drift ($\alpha = 0$) specialization of `fellerBesselW` for $x_0 \ge 0$, $x \ge 0$,
and $t > 0$: $w = 2 \sqrt{x x_0} / t$. -/
theorem fellerBesselW_zero_alpha {x₀ x : ℝ} (hx₀ : 0 ≤ x₀) (hx : 0 ≤ x) {t : ℝ} (ht : 0 < t) :
    fellerBesselW 0 x₀ x t = 2 * Real.sqrt (x * x₀) / t := by
  rw [fellerBesselW_def, fellerMu_zero_left, fellerBeta_zero_left]
  have hEq : x * x₀ * (2 / t) / (t / 2) = (x * x₀) * (2 / t) ^ 2 := by
    field_simp [ht.ne']
  rw [hEq, Real.sqrt_mul (mul_nonneg hx hx₀), Real.sqrt_sq (by positivity)]
  ring

/-- Hyperbolic-sine representation of `fellerBesselW` for $\alpha \ne 0$, $x_0 \ge 0$, $x \ge 0$,
and $t > 0$: $w = \alpha \sqrt{x x_0} / \sinh(\alpha t / 2)$. -/
theorem fellerBesselW_eq_sinh {α : ℝ} (hα : α ≠ 0) {x₀ x : ℝ} (hx₀ : 0 ≤ x₀) (hx : 0 ≤ x)
    {t : ℝ} (ht : 0 < t) :
    fellerBesselW α x₀ x t = α * Real.sqrt (x * x₀) / Real.sinh (α * t / 2) := by
  rw [fellerBesselW_def, mul_div_assoc, fellerMu_div_fellerBeta_eq_sinh hα ht]
  have hEq : x * x₀ * (α ^ 2 / Real.sinh (α * t / 2) ^ 2) =
      (x * x₀) * (α / Real.sinh (α * t / 2)) ^ 2 := by
    ring
  have hnonneg : 0 ≤ α / Real.sinh (α * t / 2) := by
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · have hsinh : Real.sinh (α * t / 2) < 0 :=
        Real.sinh_neg_iff.mpr (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg ht) two_pos)
      exact div_nonneg_of_nonpos hneg.le hsinh.le
    · have hsinh : 0 < Real.sinh (α * t / 2) :=
        Real.sinh_pos_iff.mpr (div_pos (mul_pos hpos ht) two_pos)
      exact div_nonneg hpos.le hsinh.le
  rw [hEq, Real.sqrt_mul (mul_nonneg hx hx₀), Real.sqrt_sq hnonneg]
  ring

/-! ### Ancestor Distributions Given $X(0) = x_0$ and $X(t) = x$ -/

/-- Conditional probability $\mathbb{P}(A_\infty(t) = l \mid X(0) = x_0, X(t) = x) =
f_l(x_0, x; t) / f(x_0, x; t)$ that the population at time $t$ has $l$ ancestors at time $0$. -/
def ancestorsGivenX0XProb (α x₀ x t : ℝ) (l : ℕ) : ℝ :=
  fellerTerm α l x₀ x t / fellerRegularDensity α x₀ x t

/-- Definitional unfolding of `ancestorsGivenX0XProb`. -/
theorem ancestorsGivenX0XProb_def (α x₀ x t : ℝ) (l : ℕ) :
    ancestorsGivenX0XProb α x₀ x t l = fellerTerm α l x₀ x t / fellerRegularDensity α x₀ x t :=
  (rfl)

/-- `ancestorsGivenX0XProb` vanishes at $l = 0$. -/
@[simp, grind =]
theorem ancestorsGivenX0XProb_zero_index (α x₀ x t : ℝ) :
    ancestorsGivenX0XProb α x₀ x t 0 = 0 := by
  simp [ancestorsGivenX0XProb_def]

/-- Nonnegativity of `ancestorsGivenX0XProb` for $\alpha \in \mathbb{R}$, $x_0 \ge 0$,
$x \in \mathbb{R}$, $t > 0$, and $l \in \mathbb{N}$. -/
theorem ancestorsGivenX0XProb_nonneg (α : ℝ) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (x : ℝ) {t : ℝ} (ht : 0 < t)
    (l : ℕ) : 0 ≤ ancestorsGivenX0XProb α x₀ x t l :=
  div_nonneg (fellerTerm_nonneg α l hx₀ x ht) (fellerRegularDensity_nonneg α hx₀ x ht)

/-- Closed-form modified Bessel formula for the conditional distribution of the number of
population ancestors $A_\infty(t)$ at $l \ge 1$ given $\alpha \in \mathbb{R}$, $X(0) = x_0 > 0$,
$X(t) = x > 0$, and $t > 0$:
$$\mathbb{P}(A_\infty(t) = l \mid X(0) = x_0, X(t) = x) =
\frac{1}{l!\,(l - 1)!}\,\frac{w^{2l - 1}}{I_1(2w)}.$$ -/
theorem theorem_ancestorsGivenX0X (α : ℝ) {x₀ x t : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) (ht : 0 < t)
    {l : ℕ} (hl : 1 ≤ l) :
    ancestorsGivenX0XProb α x₀ x t l =
      (1 / ((l ! : ℝ) * ((l - 1)! : ℝ))) *
        (fellerBesselW α x₀ x t ^ (2 * l - 1) / Real.besselI 1 (2 * fellerBesselW α x₀ x t)) := by
  have hmu := fellerMu_pos α ht
  have hbeta := fellerBeta_pos α ht
  have hw := fellerBesselW_pos α hx₀ hx ht
  have hI1 : Real.besselI 1 (2 * fellerBesselW α x₀ x t) ≠ 0 :=
    (Real.besselI_pos (by norm_num : (-1 : ℝ) < 1) (by positivity)).ne'
  rw [ancestorsGivenX0XProb_def, fellerTerm_apply α hl x₀ hx.le t,
    fellerRegularDensity_eq_besselI α hx₀ hx ht, ← fellerBesselW_def]
  have hpow_w : fellerBesselW α x₀ x t ^ (2 * l - 1) =
      (x * x₀ * fellerMu α t / fellerBeta α t) ^ (l - 1) * fellerBesselW α x₀ x t := by
    have hexp : 2 * l - 1 = 2 * (l - 1) + 1 := by omega
    rw [hexp, pow_add, pow_one, pow_mul, fellerBesselW_def, Real.sq_sqrt (by positivity)]
  have hsqrt_prod :
      Real.sqrt (x₀ * fellerMu α t / (x * fellerBeta α t)) * fellerBesselW α x₀ x t =
        x₀ * fellerMu α t / fellerBeta α t := by
    rw [fellerBesselW_def, ← Real.sqrt_mul (by positivity)]
    have hEq : x₀ * fellerMu α t / (x * fellerBeta α t) *
        (x * x₀ * fellerMu α t / fellerBeta α t) = (x₀ * fellerMu α t / fellerBeta α t) ^ 2 := by
      field_simp [hx₀.ne', hx.ne', hmu.ne', hbeta.ne']
    rw [hEq, Real.sqrt_sq (by positivity)]
  have hexp_eq : Real.exp (-x₀ * fellerMu α t - x / fellerBeta α t) =
      Real.exp (-x₀ * fellerMu α t) * Real.exp (-x / fellerBeta α t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfac1 : (l ! : ℝ) ≠ 0 := by positivity
  have hfac2 : ((l - 1)! : ℝ) ≠ 0 := by positivity
  have hpow_split :
      (x₀ * fellerMu α t) ^ l = (x₀ * fellerMu α t) * (x₀ * fellerMu α t) ^ (l - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ']
  have hbeta_split : fellerBeta α t ^ l = fellerBeta α t * fellerBeta α t ^ (l - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ']
  have hexp_ne1 : Real.exp (-x₀ * fellerMu α t) ≠ 0 := (Real.exp_pos _).ne'
  have hexp_ne2 : Real.exp (-x / fellerBeta α t) ≠ 0 := (Real.exp_pos _).ne'
  have hsqrt_eq : Real.sqrt (x₀ * fellerMu α t / (x * fellerBeta α t)) =
      (x₀ * fellerMu α t / fellerBeta α t) / fellerBesselW α x₀ x t := by
    rw [← hsqrt_prod, mul_div_cancel_right₀ _ hw.ne']
  rw [hexp_eq, hsqrt_eq, hpow_w, hpow_split, hbeta_split]
  have hpow_comb : (x * x₀ * fellerMu α t / fellerBeta α t) ^ (l - 1) =
      (x₀ * fellerMu α t) ^ (l - 1) * x ^ (l - 1) / fellerBeta α t ^ (l - 1) := by
    rw [div_pow, mul_pow, mul_pow]
    ring
  rw [hpow_comb]
  have hbeta_pow_ne : fellerBeta α t ^ (l - 1) ≠ 0 := by positivity
  field_simp [hfac1, hfac2, hI1, hw.ne', hbeta.ne', hx.ne', hmu.ne', hx₀.ne',
    hbeta_pow_ne, hexp_ne1, hexp_ne2]

/-- `HasSum` probability mass normalization for `ancestorsGivenX0XProb`: for $\alpha \in \mathbb{R}$
and $x_0, x, t > 0$, the conditional probabilities sum to $1$ over $l \in \mathbb{N}$. -/
theorem hasSum_ancestorsGivenX0XProb (α : ℝ) {x₀ x t : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x)
    (ht : 0 < t) :
    HasSum (ancestorsGivenX0XProb α x₀ x t) 1 := by
  have hpos := fellerRegularDensity_pos α hx₀ hx ht
  have hsum := (hasSum_fellerRegularDensity α hx₀ hx ht).div_const (fellerRegularDensity α x₀ x t)
  have harg : x * (x₀ * fellerMu α t) / fellerBeta α t =
      x * x₀ * fellerMu α t / fellerBeta α t := by ring
  have hdens : fellerRegularDensity α x₀ x t =
      Real.exp (-x₀ * fellerMu α t - x / fellerBeta α t) *
        Real.sqrt (x₀ * fellerMu α t / (x * fellerBeta α t)) *
        Real.besselI 1 (2 * Real.sqrt (x * (x₀ * fellerMu α t) / fellerBeta α t)) := by
    rw [fellerRegularDensity_eq_besselI α hx₀ hx ht, harg]
  rw [← hdens, div_self hpos.ne'] at hsum
  exact hsum

/-- Conditional probability $\mathbb{P}(A_n(t) = k \mid X(0) = x_0, X(t) = x)$ that an i.i.d.
sample of size $n$ from the population at time $t$ has $k$ ancestors at time $0$. -/
def sampleGivenX0XProb (α x₀ x t : ℝ) (n k : ℕ) : ℝ :=
  ∑' l : ℕ, samplingAncestorProb n l k * ancestorsGivenX0XProb α x₀ x t l

/-- Definitional unfolding of `sampleGivenX0XProb`. -/
theorem sampleGivenX0XProb_def (α x₀ x t : ℝ) (n k : ℕ) :
    sampleGivenX0XProb α x₀ x t n k =
      ∑' l : ℕ, samplingAncestorProb n l k * ancestorsGivenX0XProb α x₀ x t l :=
  (rfl)

/-- Nonnegativity of `sampleGivenX0XProb` for $\alpha \in \mathbb{R}$, $x_0 \ge 0$,
$x \in \mathbb{R}$, $t > 0$, and $n, k \in \mathbb{N}$. -/
theorem sampleGivenX0XProb_nonneg (α : ℝ) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (x : ℝ) {t : ℝ} (ht : 0 < t)
    (n k : ℕ) : 0 ≤ sampleGivenX0XProb α x₀ x t n k :=
  tsum_nonneg fun l ↦
    mul_nonneg (samplingAncestorProb_nonneg n l k) (ancestorsGivenX0XProb_nonneg α hx₀ x ht l)

/-- `sampleGivenX0XProb` vanishes outside $1 \le k \le n$. -/
theorem sampleGivenX0XProb_eq_zero_of_not_mem (α x₀ x t : ℝ) {n k : ℕ}
    (hk : ¬(1 ≤ k ∧ k ≤ n)) :
    sampleGivenX0XProb α x₀ x t n k = 0 := by
  rw [sampleGivenX0XProb_def]
  have hzero : ∀ l : ℕ, samplingAncestorProb n l k * ancestorsGivenX0XProb α x₀ x t l = 0 := by
    intro l
    rw [samplingAncestorProb_eq_zero_of_not_mem (by tauto), zero_mul]
  simp only [hzero, tsum_zero]

/-- Closed-form modified Bessel formula for the conditional distribution of the sample ancestor
count $A_n(t)$ for $\alpha \in \mathbb{R}$, $X(0) = x_0 > 0$, $X(t) = x > 0$, $t > 0$, and
$1 \le k \le n$:
$$\mathbb{P}(A_n(t) = k \mid X(0) = x_0, X(t) = x) =
\frac{n!}{k!} \binom{n - 1}{k - 1} \frac{1}{w^{n - k}} \frac{I_{k + n - 1}(2w)}{I_1(2w)}.$$ -/
theorem theorem_sampleGivenX0X (α : ℝ) {x₀ x t : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) (ht : 0 < t)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    sampleGivenX0XProb α x₀ x t n k =
      (n ! : ℝ) / (k ! : ℝ) * ((n - 1).choose (k - 1) : ℝ) *
        (1 / fellerBesselW α x₀ x t ^ (n - k)) *
        (Real.besselI (k + n - 1 : ℕ) (2 * fellerBesselW α x₀ x t) /
          Real.besselI 1 (2 * fellerBesselW α x₀ x t)) := by
  have hw := fellerBesselW_pos α hx₀ hx ht
  have hB := tsum_samplingAncestorProb_bessel hk1 hkn hw
  rw [← hB, sampleGivenX0XProb_def]
  refine tsum_congr fun l ↦ ?_
  by_cases hl : 1 ≤ l
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hl).elim), theorem_ancestorsGivenX0X α hx₀ hx ht hl]
    ring
  · have hl0 : l = 0 := by omega
    subst hl0
    simp

/-- Finite-sum probability mass normalization for `sampleGivenX0XProb`: for $\alpha \in \mathbb{R}$,
$x_0, x, t > 0$, and $n \ge 1$,
$\sum_{k = 1}^n \mathbb{P}(A_n(t) = k \mid X(0) = x_0, X(t) = x) = 1$. -/
theorem sum_sampleGivenX0XProb (α : ℝ) {x₀ x t : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) (ht : 0 < t)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, sampleGivenX0XProb α x₀ x t n k = 1 := by
  have hasSum_anc := hasSum_ancestorsGivenX0XProb α hx₀ hx ht
  have hsumm : ∀ k ∈ Finset.Icc 1 n,
      Summable (fun l : ℕ ↦ samplingAncestorProb n l k * ancestorsGivenX0XProb α x₀ x t l) := by
    intro k _
    refine Summable.of_nonneg_of_le
      (fun l ↦ mul_nonneg (samplingAncestorProb_nonneg n l k)
        (ancestorsGivenX0XProb_nonneg α hx₀.le x ht l))
      (fun l ↦ mul_le_of_le_one_left (ancestorsGivenX0XProb_nonneg α hx₀.le x ht l)
        (samplingAncestorProb_le_one n l k))
      hasSum_anc.summable
  simp_rw [sampleGivenX0XProb_def]
  rw [← Summable.tsum_finsetSum hsumm]
  have hcol : ∀ l : ℕ,
      (∑ k ∈ Finset.Icc 1 n, samplingAncestorProb n l k * ancestorsGivenX0XProb α x₀ x t l) =
        ancestorsGivenX0XProb α x₀ x t l := by
    intro l
    rw [← Finset.sum_mul]
    by_cases hl : 1 ≤ l
    · have hsub : Finset.Icc 1 (min l n) ⊆ Finset.Icc 1 n :=
        Finset.Icc_subset_Icc_right (min_le_right l n)
      have hsum_samp : ∑ k ∈ Finset.Icc 1 n, samplingAncestorProb n l k = 1 := by
        rw [← sum_samplingAncestorProb hn hl]
        symm
        refine Finset.sum_subset hsub ?_
        intro k hk hknot
        rw [Finset.mem_Icc] at hk hknot
        exact samplingAncestorProb_eq_zero_of_not_mem (by omega)
      rw [hsum_samp, one_mul]
    · have hl0 : l = 0 := by omega
      subst hl0
      simp
  simp_rw [hcol]
  exact hasSum_anc.tsum_eq

/-- `HasSum` probability mass normalization for `sampleGivenX0XProb` over $k \in \mathbb{N}$ for
$\alpha \in \mathbb{R}$, $x_0, x, t > 0$, and $n \ge 1$. -/
theorem hasSum_sampleGivenX0XProb (α : ℝ) {x₀ x t : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) (ht : 0 < t)
    {n : ℕ} (hn : 1 ≤ n) :
    HasSum (sampleGivenX0XProb α x₀ x t n) 1 := by
  rw [← sum_sampleGivenX0XProb α hx₀ hx ht hn]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  exact sampleGivenX0XProb_eq_zero_of_not_mem α x₀ x t hk

/-! ### Single-Ancestor Specializations and Large-$n$ Recovery -/

/-- Single-ancestor population probability for $\alpha \in \mathbb{R}$ and $x_0, x, t > 0$:
$\mathbb{P}(A_\infty(t) = 1 \mid X(0) = x_0, X(t) = x) = w / I_1(2w)$. -/
theorem ancestorsGivenX0XProb_one (α : ℝ) {x₀ x t : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x)
    (ht : 0 < t) :
    ancestorsGivenX0XProb α x₀ x t 1 =
      fellerBesselW α x₀ x t / Real.besselI 1 (2 * fellerBesselW α x₀ x t) := by
  rw [theorem_ancestorsGivenX0X α hx₀ hx ht le_rfl]
  simp

/-- Single-ancestor sample probability for $\alpha \in \mathbb{R}$, $x_0, x, t > 0$, and $n \ge 1$:
$\mathbb{P}(A_n(t) = 1 \mid X(0) = x_0, X(t) = x) = n!\, I_n(2w) / (w^{n - 1} I_1(2w))$. -/
theorem sampleGivenX0XProb_one (α : ℝ) {x₀ x t : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) (ht : 0 < t)
    {n : ℕ} (hn : 1 ≤ n) :
    sampleGivenX0XProb α x₀ x t n 1 =
      (n ! : ℝ) * Real.besselI (n : ℕ) (2 * fellerBesselW α x₀ x t) /
        (fellerBesselW α x₀ x t ^ (n - 1) * Real.besselI 1 (2 * fellerBesselW α x₀ x t)) := by
  rw [theorem_sampleGivenX0X α hx₀ hx ht le_rfl hn]
  simp only [Nat.factorial_one, Nat.cast_one, div_one, Nat.sub_self, Nat.choose_zero_right,
    mul_one]
  have hadd : 1 + n - 1 = n := by omega
  rw [hadd]
  ring

/-- Ascending-order modified Bessel asymptotic: for every $w > 0$,
$\lim_{m \to \infty} m!\, I_m(2w) / w^m = 1$. -/
theorem tendsto_factorial_mul_besselI_div_pow {w : ℝ} (hw : 0 < w) :
    Tendsto (fun m : ℕ ↦ (m ! : ℝ) * Real.besselI (m : ℕ) (2 * w) / w ^ m) atTop (𝓝 1) := by
  let f : ℕ → ℕ → ℝ := fun m j ↦ w ^ (2 * j) / (j ! : ℝ) * ((m ! : ℝ) / ((j + m)! : ℝ))
  have hf_sum : ∀ m : ℕ, HasSum (f m) ((m ! : ℝ) * Real.besselI (m : ℕ) (2 * w) / w ^ m) := by
    intro m
    have hB := (Real.hasSum_besselI_natCast m (2 * w)).mul_left ((m ! : ℝ) / w ^ m)
    have hrhs : (m ! : ℝ) / w ^ m * Real.besselI (m : ℕ) (2 * w) =
        (m ! : ℝ) * Real.besselI (m : ℕ) (2 * w) / w ^ m := by ring
    rw [hrhs] at hB
    refine hB.congr_fun fun j ↦ ?_
    dsimp only [f]
    have hhalf : 2 * w / 2 = w := by ring
    have hpow : w ^ (2 * j + m) = w ^ (2 * j) * w ^ m := pow_add w (2 * j) m
    have hwm : w ^ m ≠ 0 := pow_ne_zero m hw.ne'
    have hjf : (j ! : ℝ) ≠ 0 := by positivity
    have hjm : ((j + m)! : ℝ) ≠ 0 := by positivity
    rw [hhalf, hpow]
    field_simp [hwm, hjf, hjm]
  have heq : (fun m : ℕ ↦ (m ! : ℝ) * Real.besselI (m : ℕ) (2 * w) / w ^ m) =
      fun m : ℕ ↦ ∑' j : ℕ, f m j := funext fun m ↦ (hf_sum m).tsum_eq.symm
  rw [heq]
  let g : ℕ → ℝ := fun j ↦ w ^ (2 * j) / (j ! : ℝ)
  have hg_sum : Summable g := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (w ^ 2)).summable
    refine h.congr fun j ↦ ?_
    dsimp only [g]
    rw [← pow_mul, mul_comm 2 j]
  have hbound : ∀ (m j : ℕ), ‖f m j‖ ≤ g j := by
    intro m j
    dsimp only [f, g]
    have hle : (m ! : ℝ) ≤ ((j + m)! : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_left m j)
    have hratio : (m ! : ℝ) / ((j + m)! : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hle
    have hf_nonneg : 0 ≤ w ^ (2 * j) / (j ! : ℝ) * ((m ! : ℝ) / ((j + m)! : ℝ)) := by positivity
    rw [Real.norm_of_nonneg hf_nonneg]
    exact mul_le_of_le_one_right (by positivity) hratio
  have hlim_j : ∀ j : ℕ, Tendsto (fun m : ℕ ↦ f m j) atTop (𝓝 (if j = 0 then 1 else 0)) := by
    intro j
    cases j with
    | zero =>
      simp only [↓reduceIte]
      refine tendsto_const_nhds.congr fun m ↦ ?_
      dsimp only [f]
      have hm_ne : (m ! : ℝ) ≠ 0 := by positivity
      simp [hm_ne]
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hfac_bound : ∀ m : ℕ,
          ‖f m (k + 1)‖ ≤ w ^ (2 * (k + 1)) / ((k + 1)! : ℝ) / (m + 1 : ℝ) := by
        intro m
        dsimp only [f]
        have hf_nn : 0 ≤ w ^ (2 * (k + 1)) / ((k + 1)! : ℝ) *
            ((m ! : ℝ) / ((k + 1 + m)! : ℝ)) := by positivity
        rw [Real.norm_of_nonneg hf_nn]
        have hle_fac : (m ! : ℝ) * (m + 1 : ℝ) ≤ ((k + 1 + m)! : ℝ) := by
          have h1 : m + 1 ≤ k + 1 + m := by omega
          have h2 : (m + 1)! ≤ (k + 1 + m)! := Nat.factorial_le h1
          have h3 : (m + 1)! = (m + 1) * m ! := Nat.factorial_succ m
          have h4 : (m ! : ℝ) * (m + 1 : ℝ) = (((m + 1)! : ℕ) : ℝ) := by
            rw [h3]; push_cast; ring
          rw [h4]
          exact_mod_cast h2
        have hratio_le : (m ! : ℝ) / ((k + 1 + m)! : ℝ) ≤ (m + 1 : ℝ)⁻¹ := by
          rw [div_le_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_right hle_fac
            (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ m + 1))
          have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
          calc
            (m ! : ℝ) = (m ! : ℝ) * (m + 1 : ℝ) * (m + 1 : ℝ)⁻¹ := by field_simp [hm1]
            _ ≤ ((k + 1 + m)! : ℝ) * (m + 1 : ℝ)⁻¹ := hmul
            _ = (m + 1 : ℝ)⁻¹ * ((k + 1 + m)! : ℝ) := by ring
        calc
          w ^ (2 * (k + 1)) / ((k + 1)! : ℝ) * ((m ! : ℝ) / ((k + 1 + m)! : ℝ))
              ≤ w ^ (2 * (k + 1)) / ((k + 1)! : ℝ) * (m + 1 : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_left hratio_le (by positivity)
          _ = w ^ (2 * (k + 1)) / ((k + 1)! : ℝ) / (m + 1 : ℝ) := by ring
      have hdiv_lim : Tendsto (fun m : ℕ ↦ w ^ (2 * (k + 1)) / ((k + 1)! : ℝ) / (m + 1 : ℝ))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine squeeze_zero_norm (fun m ↦ hfac_bound m) hdiv_lim
  have htend := tendsto_tsum_of_dominated_convergence hg_sum hlim_j
    (Filter.Eventually.of_forall hbound)
  simpa using htend

private lemma prod_sub_mul_factorial {n k : ℕ} (hkn : k ≤ n) :
    (∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ)) * ((n - k)! : ℝ) = (n ! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_assoc]
    have hk_le : k ≤ n := Nat.le_of_succ_le hkn
    have hfac : ((n - k : ℕ) : ℝ) * ((n - (k + 1))! : ℝ) = ((n - k)! : ℝ) := by
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hnat : (n - k) * (n - (k + 1))! = (n - k)! := by
        conv_rhs => rw [hsub, Nat.factorial_succ, ← hsub]
      exact_mod_cast hnat
    rw [hfac]
    exact ih hk_le

private lemma prod_add_mul_factorial {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (∏ j ∈ Finset.range k, ((n + j : ℕ) : ℝ)) * ((n - 1)! : ℝ) = ((k + n - 1)! : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero =>
    rw [zero_add, Finset.prod_range_one, add_zero, Nat.add_sub_cancel_left]
    have hnat : n * (n - 1)! = n ! := by
      conv_rhs => rw [← Nat.sub_add_cancel hn, Nat.factorial_succ, Nat.sub_add_cancel hn]
    exact_mod_cast hnat
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_assoc, mul_comm ((n + (m + 1) : ℕ) : ℝ) ((n - 1)! : ℝ),
      ← mul_assoc, ih (by omega)]
    have hnat : (m + 1 + n - 1)! * (n + (m + 1)) = (m + 1 + 1 + n - 1)! := by
      have hsucc : m + 1 + 1 + n - 1 = (m + 1 + n - 1) + 1 := by omega
      have hstep : n + (m + 1) = (m + 1 + n - 1) + 1 := by omega
      rw [hsucc, Nat.factorial_succ, hstep, mul_comm]
    exact_mod_cast hnat

/-- Large-sample limit recovering the conditional population ancestor distribution from the
conditional sample ancestor distribution: for $\alpha \in \mathbb{R}$, $x_0, x, t > 0$, and
$k \ge 1$,
$$\lim_{n \to \infty} \mathbb{P}(A_n(t) = k \mid X(0) = x_0, X(t) = x) =
\mathbb{P}(A_\infty(t) = k \mid X(0) = x_0, X(t) = x).$$ -/
theorem tendsto_sampleGivenX0XProb_atTop (α : ℝ) {x₀ x t : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x)
    (ht : 0 < t) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ sampleGivenX0XProb α x₀ x t n k) atTop
      (𝓝 (ancestorsGivenX0XProb α x₀ x t k)) := by
  let w : ℝ := fellerBesselW α x₀ x t
  have hw : 0 < w := fellerBesselW_pos α hx₀ hx ht
  have hI1 : Real.besselI 1 (2 * w) ≠ 0 :=
    (Real.besselI_pos (by norm_num : (-1 : ℝ) < 1) (by positivity)).ne'
  have hB_shift :
      Tendsto (fun n : ℕ ↦
          ((k + n - 1)! : ℝ) * Real.besselI (k + n - 1 : ℕ) (2 * w) / w ^ (k + n - 1))
        atTop (𝓝 1) := by
    have hshift : Tendsto (fun n : ℕ ↦ k + n - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun n hn ↦ by omega⟩
    exact (tendsto_factorial_mul_besselI_div_pow hw).comp hshift
  have hprod_fin :
      Tendsto (fun n : ℕ ↦
          ∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ) / ((n + j : ℕ) : ℝ))
        atTop (𝓝 1) := by
    have hterm : ∀ j ∈ Finset.range k,
        Tendsto (fun n : ℕ ↦ ((n - j : ℕ) : ℝ) / ((n + j : ℕ) : ℝ)) atTop (𝓝 1) := by
      intro j _
      have hdiv : Tendsto
          (fun n : ℕ ↦ (1 - (j : ℝ) / (n : ℝ)) / (1 + (j : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ ↦ (j : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hq : Tendsto (fun n : ℕ ↦ (1 - (j : ℝ) / (n : ℝ)) / (1 + (j : ℝ) / (n : ℝ)))
            atTop (𝓝 ((1 - 0) / (1 + 0))) :=
          (tendsto_const_nhds.sub hinv).div (tendsto_const_nhds.add hinv) (by norm_num)
        simpa using hq
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop (max 1 j)] with n hn
      have hn1 : 1 ≤ n := le_trans (le_max_left 1 j) hn
      have hnj : j ≤ n := le_trans (le_max_right 1 j) hn
      have hn' : (n : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_sub hnj, Nat.cast_add]
      field_simp [hn']
    simpa using tendsto_finsetProd (Finset.range k) hterm
  have hprod_pow :
      Tendsto (fun n : ℕ ↦
          ((k + n - 1)! : ℝ) * Real.besselI (k + n - 1 : ℕ) (2 * w) / w ^ (k + n - 1) *
            (∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ) / ((n + j : ℕ) : ℝ)))
        atTop (𝓝 1) := by
    simpa using hB_shift.mul hprod_fin
  have hmain := hprod_pow.const_mul
    ((1 / ((k ! : ℝ) * ((k - 1)! : ℝ))) * (w ^ (2 * k - 1) / Real.besselI 1 (2 * w)))
  rw [mul_one, ← theorem_ancestorsGivenX0X α hx₀ hx ht hk] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [theorem_ancestorsGivenX0X α hx₀ hx ht hk, theorem_sampleGivenX0X α hx₀ hx ht hk hn]
  have h1 : 1 ≤ n := le_trans hk hn
  have hch_nk : ((n - 1).choose (k - 1) : ℝ) * ((k - 1)! : ℝ) * ((n - k)! : ℝ) =
      ((n - 1)! : ℝ) := by
    have hsub : (n - 1) - (k - 1) = n - k := by omega
    simpa only [hsub] using
      (by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ n - 1 by omega) :
        ((n - 1).choose (k - 1) : ℝ) * ((k - 1)! : ℝ) * (((n - 1) - (k - 1))! : ℝ) =
          ((n - 1)! : ℝ))
  have hsub_prod := prod_sub_mul_factorial hn
  have hadd_prod := prod_add_mul_factorial h1 hk
  have hpow_w : w ^ (2 * k - 1) = w ^ (k + n - 1) / w ^ (n - k) := by
    have hne_w : w ^ (n - k) ≠ 0 := pow_ne_zero _ hw.ne'
    rw [eq_div_iff hne_w, ← pow_add]
    congr 1
    omega
  rw [Finset.prod_div_distrib]
  have hfac_n : (n ! : ℝ) ≠ 0 := by positivity
  have hfac_nm1 : ((n - 1)! : ℝ) ≠ 0 := by positivity
  have hfac_nmk : ((n - k)! : ℝ) ≠ 0 := by positivity
  have hfac_km1 : ((k - 1)! : ℝ) ≠ 0 := by positivity
  have hfac_k : (k ! : ℝ) ≠ 0 := by positivity
  have hfac_knm1 : ((k + n - 1)! : ℝ) ≠ 0 := by positivity
  have hpow_knm1 : w ^ (k + n - 1) ≠ 0 := pow_ne_zero _ hw.ne'
  have hpow_nmk : w ^ (n - k) ≠ 0 := pow_ne_zero _ hw.ne'
  have hval_ch : ((n - 1).choose (k - 1) : ℝ) =
      ((n - 1)! : ℝ) / (((k - 1)! : ℝ) * ((n - k)! : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hfac_km1 hfac_nmk), ← mul_assoc]; exact hch_nk
  have hval_sub : (∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ)) = (n ! : ℝ) / ((n - k)! : ℝ) := by
    rw [eq_div_iff hfac_nmk]; exact hsub_prod
  have hval_add : (∏ j ∈ Finset.range k, ((n + j : ℕ) : ℝ)) =
      ((k + n - 1)! : ℝ) / ((n - 1)! : ℝ) := by
    rw [eq_div_iff hfac_nm1]; exact hadd_prod
  change (1 / ((k ! : ℝ) * ((k - 1)! : ℝ)) * (w ^ (2 * k - 1) / Real.besselI 1 (2 * w))) *
      (((k + n - 1)! : ℝ) * Real.besselI (k + n - 1 : ℕ) (2 * w) / w ^ (k + n - 1) *
        ((∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ)) /
          (∏ j ∈ Finset.range k, ((n + j : ℕ) : ℝ)))) =
    (n ! : ℝ) / (k ! : ℝ) * ((n - 1).choose (k - 1) : ℝ) * (1 / w ^ (n - k)) *
      (Real.besselI (k + n - 1 : ℕ) (2 * w) / Real.besselI 1 (2 * w))
  rw [hpow_w, hval_ch, hval_sub, hval_add]
  field_simp [hI1, hfac_n, hfac_nm1, hfac_nmk, hfac_km1, hfac_k, hfac_knm1, hpow_knm1, hpow_nmk]

end Papers.arxiv_2504_19428

end
