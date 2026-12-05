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

public import Papers.arxiv_2504_19428.ConditionalAncestors
public import Papers.arxiv_2504_19428.CutoffT1Bounds
public import Papers.arxiv_2504_19428.InfT1Population

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Improper Uniform Prior on Initial Population $X(0)$

Formalizes the Bayes posterior distribution of the initial population $X(0)$ under a finite-cutoff
uniform prior on $[0, \Lambda]$, its improper $\Lambda \to \infty$ posterior density and induced
probability measure given $X(t) = x > 0$, and the resulting shifted-Poisson posterior distribution
of the initial ancestor count $A_\infty(t)$ for the Feller branching diffusion in Burden and
Griffiths, *The Feller diffusion conditioned on a single ancestral founder* (`arXiv:2504.19428`),
proved under standard Lean axioms in `Papers.«arxiv-2504.19428»`.

## Main declarations

* Cutoff uniform prior on $X(0)$ and its Bayes posterior:
  `Papers.«arxiv-2504.19428».integrableOn_fellerRegularDensity_x0_Ioi`,
  `Papers.«arxiv-2504.19428».integral_fellerRegularDensity_x0_Ioc_pos`,
  `Papers.«arxiv-2504.19428».unifX0CutoffPosterior`,
  `Papers.«arxiv-2504.19428».unifX0CutoffPosterior_eq_prior_weighted`,
  `Papers.«arxiv-2504.19428».integral_unifX0CutoffPosterior_eq_one`.
* Improper-uniform-$X(0)$ posterior density and probability measure:
  `Papers.«arxiv-2504.19428».unifX0PosteriorDensity`,
  `Papers.«arxiv-2504.19428».lemma_posteriorX0_limit`,
  `Papers.«arxiv-2504.19428».integral_unifX0PosteriorDensity_eq_one`,
  `Papers.«arxiv-2504.19428».unifX0PosteriorMeasure`,
  `Papers.«arxiv-2504.19428».isProbabilityMeasure_unifX0PosteriorMeasure`.
* Shifted-Poisson posterior initial ancestor distribution:
  `Papers.«arxiv-2504.19428».unifX0AncestorProb`,
  `Papers.«arxiv-2504.19428».hasSum_unifX0AncestorProb`,
  `Papers.«arxiv-2504.19428».unifX0AncestorMeasure`,
  `Papers.«arxiv-2504.19428».unifX0AncestorMeasure_singleton`,
  `Papers.«arxiv-2504.19428».isProbabilityMeasure_unifX0AncestorMeasure`,
  `Papers.«arxiv-2504.19428».theorem_unifX0_ancestors`,
  `Papers.«arxiv-2504.19428».theorem_unifX0_ancestors_measure`,
  `Papers.«arxiv-2504.19428».unifX0CutoffAncestorProb`,
  `Papers.«arxiv-2504.19428».tendsto_unifX0CutoffAncestorProb`.

## Source correspondence

* Section 6 (`\label{sec:improperUnifX0}`):
  - Definition (`\label{uniformPriorX0}`): `uniformPriorCutoffDensity`, `unifX0CutoffPosterior`,
    `unifX0CutoffPosterior_eq_prior_weighted`, `integral_unifX0CutoffPosterior_eq_one`.
  - Lemma 5 (`\label{lemma:PosteriorX0}`, `\label{uniformPosteriorX0}`):
    `integrableOn_fellerRegularDensity_x0_Ioi`, `unifX0PosteriorDensity`,
    `lemma_posteriorX0_limit`, `integral_unifX0PosteriorDensity_eq_one`,
    `unifX0PosteriorMeasure`, `isProbabilityMeasure_unifX0PosteriorMeasure`.
  - Theorem 8 (`\label{ancestrosUnifX0}`): `unifX0AncestorProb`, `hasSum_unifX0AncestorProb`,
    `unifX0AncestorMeasure`, `unifX0AncestorMeasure_singleton`,
    `isProbabilityMeasure_unifX0AncestorMeasure`, `theorem_unifX0_ancestors`,
    `theorem_unifX0_ancestors_measure`, `unifX0CutoffAncestorProb`,
    `tendsto_unifX0CutoffAncestorProb`.

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Nat NNReal

namespace Papers.arxiv_2504_19428

/-! ### Integrability in $x_0$ and Cutoff Uniform Prior Posterior -/

/-- Integrability of $x_0 \mapsto f(x_0, x; t)$ on $(0, \infty)$ for all $\alpha \in \mathbb{R}$,
$x > 0$, and $t > 0$. -/
theorem integrableOn_fellerRegularDensity_x0_Ioi (α : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    IntegrableOn (fun x₀ ↦ fellerRegularDensity α x₀ x t) (Set.Ioi 0) :=
  Integrable.of_integral_ne_zero (by
    rw [integral_fellerRegularDensity_x0_Ioi α hx ht]
    exact (Real.exp_pos _).ne')

/-- Positivity of $\int_0^\Lambda f(\xi, x; t)\,d\xi$ for $\Lambda, x, t > 0$. -/
theorem integral_fellerRegularDensity_x0_Ioc_pos (α : ℝ) {Λ x t : ℝ} (hΛ : 0 < Λ) (hx : 0 < x)
    (ht : 0 < t) :
    0 < ∫ ξ in Set.Ioc (0 : ℝ) Λ, fellerRegularDensity α ξ x t := by
  have hint : IntegrableOn (fun ξ ↦ fellerRegularDensity α ξ x t) (Set.Ioc 0 Λ) :=
    (integrableOn_fellerRegularDensity_x0_Ioi α hx ht).mono_set (Set.Ioc_subset_Ioi_self (a := Λ))
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioc fun ξ hξ ↦
      fellerRegularDensity_nonneg α hξ.1.le x ht) hint]
  have hsub : Set.Ioc 0 Λ ⊆ Function.support (fun ξ ↦ fellerRegularDensity α ξ x t) :=
    fun ξ hξ ↦ (fellerRegularDensity_pos α hξ.1 hx ht).ne'
  have hmeas_pos : 0 < (volume.restrict (Set.Ioc 0 Λ)) (Set.Ioc 0 Λ) := by
    rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_self, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hΛ)
  exact lt_of_lt_of_le hmeas_pos (measure_mono hsub)

/-- Cutoff posterior density of $X(0)$ given $X(t) = x > 0$ under a uniform prior on
$[0, \Lambda]$:
$$f_{X(0) \mid X(t) = x}^{(\Lambda)}(x_0) =
\frac{f(x_0, x; t)}{\int_0^\Lambda f(\xi, x; t)\,d\xi}, \qquad 0 \le x_0 \le \Lambda.$$ -/
def unifX0CutoffPosterior (α Λ x t x₀ : ℝ) : ℝ :=
  if 0 ≤ x₀ ∧ x₀ ≤ Λ then
    fellerRegularDensity α x₀ x t / ∫ ξ in Set.Ioc (0 : ℝ) Λ, fellerRegularDensity α ξ x t
  else 0

/-- Definitional unfolding of `unifX0CutoffPosterior`. -/
theorem unifX0CutoffPosterior_def (α Λ x t x₀ : ℝ) :
    unifX0CutoffPosterior α Λ x t x₀ =
      if 0 ≤ x₀ ∧ x₀ ≤ Λ then
        fellerRegularDensity α x₀ x t / ∫ ξ in Set.Ioc (0 : ℝ) Λ, fellerRegularDensity α ξ x t
      else 0 :=
  (rfl)

@[simp, grind =]
theorem unifX0CutoffPosterior_of_mem (α Λ x t : ℝ) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (hx₀Λ : x₀ ≤ Λ) :
    unifX0CutoffPosterior α Λ x t x₀ =
      fellerRegularDensity α x₀ x t / ∫ ξ in Set.Ioc (0 : ℝ) Λ, fellerRegularDensity α ξ x t := by
  simp [unifX0CutoffPosterior_def, hx₀, hx₀Λ]

/-- `unifX0CutoffPosterior` vanishes outside $[0, \Lambda]$. -/
theorem unifX0CutoffPosterior_of_notMem (α Λ x t : ℝ) {x₀ : ℝ} (hx₀ : ¬(0 ≤ x₀ ∧ x₀ ≤ Λ)) :
    unifX0CutoffPosterior α Λ x t x₀ = 0 := by
  simp [unifX0CutoffPosterior_def, hx₀]

/-- Nonnegativity of `unifX0CutoffPosterior` for $t > 0$. -/
theorem unifX0CutoffPosterior_nonneg (α Λ x : ℝ) {t : ℝ} (ht : 0 < t) (x₀ : ℝ) :
    0 ≤ unifX0CutoffPosterior α Λ x t x₀ := by
  rw [unifX0CutoffPosterior_def]
  split_ifs with h
  · refine div_nonneg (fellerRegularDensity_nonneg α h.1 x ht) ?_
    exact setIntegral_nonneg measurableSet_Ioc fun ξ hξ ↦
      fellerRegularDensity_nonneg α hξ.1.le x ht
  · exact le_rfl

/-- Equivalence of `unifX0CutoffPosterior` with the Bayes posterior ratio formed from
`fellerRegularDensity` and `uniformPriorCutoffDensity` over $(0, \infty)$. -/
theorem unifX0CutoffPosterior_eq_prior_weighted (α : ℝ) {Λ x t x₀ : ℝ} (hΛ : 0 < Λ)
    (hx : 0 < x) (ht : 0 < t) (hx₀ : 0 ≤ x₀) (hx₀Λ : x₀ ≤ Λ) :
    (fellerRegularDensity α x₀ x t * uniformPriorCutoffDensity Λ x₀) /
        ∫ ξ in Set.Ioi (0 : ℝ),
          fellerRegularDensity α ξ x t * uniformPriorCutoffDensity Λ ξ =
      unifX0CutoffPosterior α Λ x t x₀ := by
  have hint_x0 := integrableOn_fellerRegularDensity_x0_Ioi α hx ht
  have hpos := integral_fellerRegularDensity_x0_Ioc_pos α hΛ hx ht
  have hint : IntegrableOn
      (fun ξ ↦ fellerRegularDensity α ξ x t * uniformPriorCutoffDensity Λ ξ)
      (Set.Ioi 0) := by
    have hIoc : IntegrableOn
        (fun ξ ↦ fellerRegularDensity α ξ x t * uniformPriorCutoffDensity Λ ξ)
        (Set.Ioc 0 Λ) :=
      IntegrableOn.congr_fun ((hint_x0.mono_set Set.Ioc_subset_Ioi_self).mul_const Λ⁻¹)
        (fun ξ hξ ↦ by rw [uniformPriorCutoffDensity_of_mem hξ.1.le hξ.2]) measurableSet_Ioc
    have hIoi : IntegrableOn
        (fun ξ ↦ fellerRegularDensity α ξ x t * uniformPriorCutoffDensity Λ ξ)
        (Set.Ioi Λ) :=
      IntegrableOn.congr_fun integrableOn_zero
        (fun ξ hξ ↦ by
          rw [uniformPriorCutoffDensity_of_notMem
            (by intro h; exact absurd (Set.mem_Ioi.mp hξ) (not_lt.mpr h.2)), mul_zero])
        measurableSet_Ioi
    rw [← Set.Ioc_union_Ioi_eq_Ioi hΛ.le, integrableOn_union]
    exact ⟨hIoc, hIoi⟩
  have hden : ∫ ξ in Set.Ioi (0 : ℝ),
      fellerRegularDensity α ξ x t * uniformPriorCutoffDensity Λ ξ =
      Λ⁻¹ * ∫ ξ in Set.Ioc (0 : ℝ) Λ, fellerRegularDensity α ξ x t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hΛ.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
      (hint.mono_set (Set.Ioi_subset_Ioi hΛ.le))]
    have h1 : ∫ ξ in Set.Ioc (0 : ℝ) Λ,
        fellerRegularDensity α ξ x t * uniformPriorCutoffDensity Λ ξ =
        Λ⁻¹ * ∫ ξ in Set.Ioc (0 : ℝ) Λ, fellerRegularDensity α ξ x t := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ ?_
      rw [uniformPriorCutoffDensity_of_mem hξ.1.le hξ.2, mul_comm]
    have h2 : ∫ ξ in Set.Ioi Λ, fellerRegularDensity α ξ x t * uniformPriorCutoffDensity Λ ξ =
        0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ by
        rw [uniformPriorCutoffDensity_of_notMem (by intro h; exact absurd hξ (not_lt.mpr h.2)),
          mul_zero]
    rw [h1, h2, add_zero]
  rw [hden, uniformPriorCutoffDensity_of_mem hx₀ hx₀Λ,
    unifX0CutoffPosterior_of_mem α Λ x t hx₀ hx₀Λ,
    div_eq_div_iff (mul_ne_zero (inv_ne_zero hΛ.ne') hpos.ne') hpos.ne']
  ring

/-- Unit normalization of `unifX0CutoffPosterior` on $(0, \infty)$ for $\Lambda, x, t > 0$. -/
theorem integral_unifX0CutoffPosterior_eq_one (α : ℝ) {Λ x t : ℝ} (hΛ : 0 < Λ) (hx : 0 < x)
    (ht : 0 < t) :
    ∫ x₀ in Set.Ioi (0 : ℝ), unifX0CutoffPosterior α Λ x t x₀ = 1 := by
  have hpos := integral_fellerRegularDensity_x0_Ioc_pos α hΛ hx ht
  have hint_Ioc : IntegrableOn (fun x₀ ↦ fellerRegularDensity α x₀ x t) (Set.Ioc 0 Λ) :=
    (integrableOn_fellerRegularDensity_x0_Ioi α hx ht).mono_set
      (Set.Ioc_subset_Ioi_self (a := Λ))
  have hint : IntegrableOn (unifX0CutoffPosterior α Λ x t) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hΛ.le, integrableOn_union]
    refine ⟨IntegrableOn.congr_fun (hint_Ioc.div_const _)
      (fun x₀ hx₀ ↦ (unifX0CutoffPosterior_of_mem α Λ x t hx₀.1.le hx₀.2).symm)
      measurableSet_Ioc, ?_⟩
    exact IntegrableOn.congr_fun integrableOn_zero
      (fun x₀ hx₀ ↦ (unifX0CutoffPosterior_of_notMem α Λ x t
        (fun h ↦ absurd (Set.mem_Ioi.mp hx₀) (not_lt.mpr h.2))).symm) measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi hΛ.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
    (hint.mono_set (Set.Ioi_subset_Ioi hΛ.le))]
  have h1 : ∫ x₀ in Set.Ioc (0 : ℝ) Λ, unifX0CutoffPosterior α Λ x t x₀ = 1 := by
    have heq : Set.EqOn (unifX0CutoffPosterior α Λ x t)
        (fun x₀ ↦ fellerRegularDensity α x₀ x t /
          ∫ ξ in Set.Ioc (0 : ℝ) Λ, fellerRegularDensity α ξ x t) (Set.Ioc 0 Λ) :=
      fun x₀ hx₀ ↦ unifX0CutoffPosterior_of_mem α Λ x t hx₀.1.le hx₀.2
    rw [setIntegral_congr_fun measurableSet_Ioc heq, integral_div, div_self hpos.ne']
  have h2 : ∫ x₀ in Set.Ioi Λ, unifX0CutoffPosterior α Λ x t x₀ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x₀ hx₀ ↦
      unifX0CutoffPosterior_of_notMem α Λ x t (fun h ↦ absurd hx₀ (not_lt.mpr h.2))
  rw [h1, h2, add_zero]

/-! ### Improper Uniform Posterior Density of $X(0)$ -/

/-- Posterior density of the initial population $X(0)$ given $X(t) = x > 0$ under an improper
uniform prior on $X(0)$:
$$f_{X(0) \mid X(t) = x}^{\mathrm{unif}\,X(0)}(x_0) = e^{\alpha t} f(x_0, x; t),
\qquad x_0 > 0.$$ -/
def unifX0PosteriorDensity (α x t x₀ : ℝ) : ℝ :=
  if 0 < x₀ then Real.exp (α * t) * fellerRegularDensity α x₀ x t else 0

/-- Definitional unfolding of `unifX0PosteriorDensity`. -/
theorem unifX0PosteriorDensity_def (α x t x₀ : ℝ) :
    unifX0PosteriorDensity α x t x₀ =
      if 0 < x₀ then Real.exp (α * t) * fellerRegularDensity α x₀ x t else 0 :=
  (rfl)

@[simp, grind =]
theorem unifX0PosteriorDensity_of_pos (α x t : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    unifX0PosteriorDensity α x t x₀ = Real.exp (α * t) * fellerRegularDensity α x₀ x t := by
  simp [unifX0PosteriorDensity_def, hx₀]

/-- `unifX0PosteriorDensity` vanishes on $x_0 \le 0$. -/
theorem unifX0PosteriorDensity_of_nonpos (α x t : ℝ) {x₀ : ℝ} (hx₀ : x₀ ≤ 0) :
    unifX0PosteriorDensity α x t x₀ = 0 := by
  simp [unifX0PosteriorDensity_def, not_lt.mpr hx₀]

/-- Nonnegativity of `unifX0PosteriorDensity` for $t > 0$. -/
theorem unifX0PosteriorDensity_nonneg (α x : ℝ) {t : ℝ} (ht : 0 < t) (x₀ : ℝ) :
    0 ≤ unifX0PosteriorDensity α x t x₀ := by
  rw [unifX0PosteriorDensity_def]
  split_ifs with hx₀
  · exact mul_nonneg (Real.exp_pos _).le (fellerRegularDensity_nonneg α hx₀.le x ht)
  · exact le_rfl

/-- For any drift $\alpha \in \mathbb{R}$ and $x, t, x_0 > 0$, the cutoff uniform-$X(0)$ posterior
density converges as $\Lambda \to \infty$ to `unifX0PosteriorDensity α x t x₀`. -/
theorem lemma_posteriorX0_limit (α : ℝ) {x t x₀ : ℝ} (hx : 0 < x) (ht : 0 < t) (hx₀ : 0 < x₀) :
    Tendsto (fun Λ ↦ unifX0CutoffPosterior α Λ x t x₀) atTop
      (𝓝 (unifX0PosteriorDensity α x t x₀)) := by
  have hint := integrableOn_fellerRegularDensity_x0_Ioi α hx ht
  have hden_tend :
      Tendsto (fun Λ ↦ ∫ ξ in Set.Ioc (0 : ℝ) Λ, fellerRegularDensity α ξ x t) atTop
        (𝓝 (Real.exp (-α * t))) := by
    rw [← integral_fellerRegularDensity_x0_Ioi α hx ht]
    refine (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Λ hΛ
    exact intervalIntegral.integral_of_le hΛ
  have hdiv := (tendsto_const_nhds (x := fellerRegularDensity α x₀ x t)).div hden_tend
    (Real.exp_pos (-α * t)).ne'
  have hval : fellerRegularDensity α x₀ x t / Real.exp (-α * t) =
      unifX0PosteriorDensity α x t x₀ := by
    rw [unifX0PosteriorDensity_of_pos α x t hx₀, neg_mul, Real.exp_neg, div_inv_eq_mul, mul_comm]
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop x₀] with Λ hΛ
  exact (unifX0CutoffPosterior_of_mem α Λ x t hx₀.le hΛ).symm

/-- Unit normalization of `unifX0PosteriorDensity` on $(0, \infty)$ for $x, t > 0$:
$\int_0^\infty f_{X(0) \mid X(t) = x}^{\mathrm{unif}\,X(0)}(x_0)\,dx_0 = 1$. -/
theorem integral_unifX0PosteriorDensity_eq_one (α : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    ∫ x₀ in Set.Ioi (0 : ℝ), unifX0PosteriorDensity α x t x₀ = 1 := by
  have heq : Set.EqOn (unifX0PosteriorDensity α x t)
      (fun x₀ ↦ Real.exp (α * t) * fellerRegularDensity α x₀ x t) (Set.Ioi 0) :=
    fun x₀ hx₀ ↦ unifX0PosteriorDensity_of_pos α x t hx₀
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_fellerRegularDensity_x0_Ioi α hx ht, ← Real.exp_add]
  simp

/-- Posterior probability measure of $X(0)$ given $X(t) = x$ under an improper uniform prior on
$X(0)$. -/
def unifX0PosteriorMeasure (α x t : ℝ) : Measure ℝ :=
  volume.withDensity fun x₀ ↦ ENNReal.ofReal (unifX0PosteriorDensity α x t x₀)

/-- Definitional unfolding of `unifX0PosteriorMeasure`. -/
theorem unifX0PosteriorMeasure_def (α x t : ℝ) :
    unifX0PosteriorMeasure α x t =
      volume.withDensity fun x₀ ↦ ENNReal.ofReal (unifX0PosteriorDensity α x t x₀) :=
  (rfl)

/-- For $x > 0$ and $t > 0$, `unifX0PosteriorMeasure α x t` is a genuine probability measure on
$\mathbb{R}$. -/
theorem isProbabilityMeasure_unifX0PosteriorMeasure (α : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    IsProbabilityMeasure (unifX0PosteriorMeasure α x t) := by
  have hint_Ioi : IntegrableOn (unifX0PosteriorDensity α x t) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_fellerRegularDensity_x0_Ioi α hx ht).const_mul _)
      (fun x₀ hx₀ ↦ (unifX0PosteriorDensity_of_pos α x t hx₀).symm) measurableSet_Ioi
  have hint : Integrable (unifX0PosteriorDensity α x t) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨IntegrableOn.congr_fun integrableOn_zero
      (fun x₀ hx₀ ↦ (unifX0PosteriorDensity_of_nonpos α x t hx₀).symm) measurableSet_Iic,
      hint_Ioi⟩
  have htot : ∫ x₀ : ℝ, unifX0PosteriorDensity α x t x₀ = 1 := by
    have hind : (Set.Ioi (0 : ℝ)).indicator (unifX0PosteriorDensity α x t) =
        unifX0PosteriorDensity α x t := by
      ext x₀; by_cases hx₀ : 0 < x₀
      · rw [Set.indicator_of_mem hx₀]
      · rw [Set.indicator_of_notMem hx₀, unifX0PosteriorDensity_of_nonpos α x t (not_lt.mp hx₀)]
    rw [← hind, integral_indicator measurableSet_Ioi]
    exact integral_unifX0PosteriorDensity_eq_one α hx ht
  constructor
  rw [unifX0PosteriorMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hlint : ∫⁻ x₀ : ℝ, ENNReal.ofReal (unifX0PosteriorDensity α x t x₀) =
      ENNReal.ofReal (∫ x₀ : ℝ, unifX0PosteriorDensity α x t x₀) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x₀ ↦ unifX0PosteriorDensity_nonneg α x ht x₀)).symm
  rw [hlint, htot, ENNReal.ofReal_one]

/-! ### Initial Ancestor Count Under Improper Uniform Prior on $X(0)$ -/

/-- Posterior probability that a population conditioned on $X(t) = x > 0$ under an improper uniform
prior on $X(0)$ has $k \ge 1$ initial ancestors at time $0$: a shifted Poisson probability with
parameter $x / \beta(t; \alpha)$. -/
def unifX0AncestorProb (α x t : ℝ) (k : ℕ) : ℝ :=
  if 1 ≤ k then
    (x / fellerBeta α t) ^ (k - 1) / ((k - 1)! : ℝ) * Real.exp (-x / fellerBeta α t)
  else 0

/-- Definitional unfolding of `unifX0AncestorProb`. -/
theorem unifX0AncestorProb_def (α x t : ℝ) (k : ℕ) :
    unifX0AncestorProb α x t k =
      if 1 ≤ k then
        (x / fellerBeta α t) ^ (k - 1) / ((k - 1)! : ℝ) * Real.exp (-x / fellerBeta α t)
      else 0 :=
  (rfl)

@[simp, grind =]
theorem unifX0AncestorProb_of_pos (α x t : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    unifX0AncestorProb α x t k =
      (x / fellerBeta α t) ^ (k - 1) / ((k - 1)! : ℝ) * Real.exp (-x / fellerBeta α t) := by
  simp [unifX0AncestorProb_def, hk]

@[simp, grind =]
theorem unifX0AncestorProb_zero (α x t : ℝ) : unifX0AncestorProb α x t 0 = 0 := by
  simp [unifX0AncestorProb_def]

/-- Nonnegativity of `unifX0AncestorProb` for $x \ge 0$ and $t > 0$. -/
theorem unifX0AncestorProb_nonneg (α : ℝ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (k : ℕ) :
    0 ≤ unifX0AncestorProb α x t k := by
  rw [unifX0AncestorProb_def]
  split_ifs
  · have hβ := fellerBeta_pos α ht
    positivity
  · exact le_rfl

/-- Normalization of `unifX0AncestorProb`: for $x \ge 0$ and $t > 0$,
$\sum_{k = 0}^\infty \mathbb{P}^{\mathrm{unif}\,X(0)}(A_\infty(t) = k \mid X(t) = x) = 1$. -/
theorem hasSum_unifX0AncestorProb (α : ℝ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    HasSum (unifX0AncestorProb α x t) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, unifX0AncestorProb_zero, sub_zero]
  let y : ℝ≥0 := (x / fellerBeta α t).toNNReal
  have hy : (y : ℝ) = x / fellerBeta α t :=
    Real.coe_toNNReal _ (div_nonneg hx (fellerBeta_pos α ht).le)
  have hE : HasSum (fun j : ℕ ↦ ((y : ℝ) ^ j / (j ! : ℝ)) * Real.exp (-(y : ℝ)))
      (Real.exp (y : ℝ) * Real.exp (-(y : ℝ))) := by
    simpa only [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (y : ℝ)).mul_right (Real.exp (-(y : ℝ)))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hE
  refine hE.congr_fun fun j ↦ ?_
  rw [unifX0AncestorProb_of_pos α x t (Nat.succ_le_succ (Nat.zero_le j)), Nat.succ_sub_one, hy]
  simp [neg_div]

/-- Genuine shifted-Poisson probability measure on $\mathbb{N}$ for the initial ancestor count
$A_\infty(t)$ given $X(t) = x$ under an improper uniform prior on $X(0)$. -/
def unifX0AncestorMeasure (α x t : ℝ) : Measure ℕ :=
  (poissonMeasure (Real.toNNReal (x / fellerBeta α t))).map (· + 1)

/-- Definitional unfolding of `unifX0AncestorMeasure`. -/
theorem unifX0AncestorMeasure_def (α x t : ℝ) :
    unifX0AncestorMeasure α x t =
      (poissonMeasure (Real.toNNReal (x / fellerBeta α t))).map (· + 1) :=
  (rfl)

/-- Singleton masses of `unifX0AncestorMeasure` for $x \ge 0$ and $t > 0$. -/
theorem unifX0AncestorMeasure_singleton (α : ℝ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (k : ℕ) :
    unifX0AncestorMeasure α x t {k} = ENNReal.ofReal (unifX0AncestorProb α x t k) := by
  have hm : Measurable (fun n : ℕ ↦ n + 1) := measurable_id.add_const 1
  have hβ := fellerBeta_pos α ht
  rw [unifX0AncestorMeasure_def, Measure.map_apply hm (measurableSet_singleton k)]
  cases k with
  | zero =>
    rw [show (fun n : ℕ ↦ n + 1) ⁻¹' {0} = ∅ by ext n; simp]; simp
  | succ m =>
    rw [show (fun n : ℕ ↦ n + 1) ⁻¹' {m + 1} = {m} by ext n; simp, poissonMeasure_singleton,
      unifX0AncestorProb_of_pos α x t (Nat.succ_le_succ (Nat.zero_le m)), Nat.succ_sub_one,
      Real.coe_toNNReal _ (div_nonneg hx hβ.le), neg_div]
    congr 1; ring

/-- For $x \ge 0$ and $t > 0$, `unifX0AncestorMeasure α x t` is a probability measure on
$\mathbb{N}$. -/
theorem isProbabilityMeasure_unifX0AncestorMeasure (α : ℝ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    IsProbabilityMeasure (unifX0AncestorMeasure α x t) := by
  refine ⟨?_⟩
  rw [show (Set.univ : Set ℕ) = ⋃ k : ℕ, {k} by ext k; simp,
    measure_iUnion (fun _ _ hij ↦ Set.disjoint_singleton.mpr hij)
      (fun k ↦ measurableSet_singleton k)]
  simp_rw [unifX0AncestorMeasure_singleton α hx ht]
  rw [← ENNReal.ofReal_tsum_of_nonneg (unifX0AncestorProb_nonneg α hx ht)
      (hasSum_unifX0AncestorProb α hx ht).summable,
    (hasSum_unifX0AncestorProb α hx ht).tsum_eq, ENNReal.ofReal_one]

private lemma integrableOn_fellerTerm_x0_Ioi (α : ℝ) {k : ℕ} (hk : 1 ≤ k) {x t : ℝ}
    (hx : 0 ≤ x) (ht : 0 < t) :
    IntegrableOn (fun x₀ ↦ fellerTerm α k x₀ x t) (Set.Ioi 0) := by
  have hμ := fellerMu_pos α ht
  have hbase : IntegrableOn (fun x₀ : ℝ ↦
      ((fellerMu α t ^ k / (k ! : ℝ)) *
        (x ^ (k - 1) * Real.exp (-x / fellerBeta α t) /
          (fellerBeta α t ^ k * ((k - 1)! : ℝ)))) *
        (x₀ ^ k * Real.exp (-(fellerMu α t * x₀)))) (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_Ioi k hμ).const_mul _
  refine hbase.congr_fun (fun x₀ _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [fellerTerm_apply α hk x₀ hx t, mul_pow]
  have hexp : Real.exp (-x₀ * fellerMu α t) = Real.exp (-(fellerMu α t * x₀)) := by
    congr 1; ring
  rw [hexp]; ring

private lemma integral_fellerTerm_x0_Ioi (α : ℝ) {k : ℕ} (hk : 1 ≤ k) {x t : ℝ} (hx : 0 ≤ x)
    (ht : 0 < t) :
    ∫ x₀ in Set.Ioi (0 : ℝ), fellerTerm α k x₀ x t =
      Real.exp (-α * t) * unifX0AncestorProb α x t k := by
  have hμ := fellerMu_pos α ht
  have hβ := fellerBeta_pos α ht
  have heq : Set.EqOn
      (fun x₀ ↦ ((fellerMu α t ^ k / (k ! : ℝ)) *
        (x ^ (k - 1) * Real.exp (-x / fellerBeta α t) /
          (fellerBeta α t ^ k * ((k - 1)! : ℝ)))) *
        (x₀ ^ k * Real.exp (-(fellerMu α t * x₀))))
      (fun x₀ ↦ fellerTerm α k x₀ x t) (Set.Ioi 0) := fun x₀ _ ↦ by
    dsimp only
    rw [fellerTerm_apply α hk x₀ hx t, mul_pow]
    have hexp : Real.exp (-x₀ * fellerMu α t) = Real.exp (-(fellerMu α t * x₀)) := by
      congr 1; ring
    rw [hexp]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq.symm, integral_const_mul,
    integral_pow_mul_exp_neg_Ioi k hμ, unifX0AncestorProb_of_pos α x t hk]
  have hmb : fellerMu α t * fellerBeta α t = Real.exp (α * t) := fellerMu_mul_fellerBeta α ht
  have hexp_neg : Real.exp (-α * t) = (Real.exp (α * t))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  have hk_ne : (k ! : ℝ) ≠ 0 := by positivity
  have hkm1_ne : ((k - 1)! : ℝ) ≠ 0 := by positivity
  have hμk : fellerMu α t ^ k ≠ 0 := pow_ne_zero _ hμ.ne'
  have hβ_split : fellerBeta α t ^ k = fellerBeta α t * fellerBeta α t ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
  have hβm1 : fellerBeta α t ^ (k - 1) ≠ 0 := pow_ne_zero _ hβ.ne'
  rw [hexp_neg, ← hmb, pow_succ, hβ_split, div_pow]
  field_simp [hk_ne, hkm1_ne, hμ.ne', hβ.ne', hμk, hβm1]

/-- Integrating the conditional probability of having $k \ge 1$ initial ancestors given
$X(0) = x_0$ and $X(t) = x > 0$ against the improper-uniform posterior `unifX0PosteriorDensity`
recovers the shifted-Poisson probability `unifX0AncestorProb α x t k`. -/
theorem theorem_unifX0_ancestors (α : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫ x₀ in Set.Ioi (0 : ℝ),
        ancestorsGivenX0XProb α x₀ x t k * unifX0PosteriorDensity α x t x₀ =
      unifX0AncestorProb α x t k := by
  have heq : Set.EqOn
      (fun x₀ ↦ ancestorsGivenX0XProb α x₀ x t k * unifX0PosteriorDensity α x t x₀)
      (fun x₀ ↦ Real.exp (α * t) * fellerTerm α k x₀ x t) (Set.Ioi 0) := by
    intro x₀ hx₀
    dsimp only
    have hpos := fellerRegularDensity_pos α (Set.mem_Ioi.mp hx₀) hx ht
    rw [ancestorsGivenX0XProb_def, unifX0PosteriorDensity_of_pos α x t hx₀]
    field_simp [hpos.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_fellerTerm_x0_Ioi α hk hx.le ht, ← mul_assoc, ← Real.exp_add]
  simp

/-- Measure-integral form of `theorem_unifX0_ancestors` against `unifX0PosteriorMeasure`. -/
theorem theorem_unifX0_ancestors_measure (α : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫ x₀, ancestorsGivenX0XProb α x₀ x t k ∂unifX0PosteriorMeasure α x t =
      unifX0AncestorProb α x t k := by
  have hmeas_w : Measurable (unifX0PosteriorDensity α x t) := by
    have hfun : unifX0PosteriorDensity α x t = (Set.Ioi (0 : ℝ)).indicator
        (fun x₀ ↦ Real.exp (α * t) * fellerRegularDensity α x₀ x t) := by
      ext x₀; by_cases hx₀ : 0 < x₀
      · simp [hx₀]
      · rw [Set.indicator_of_notMem hx₀, unifX0PosteriorDensity_of_nonpos α x t (not_lt.mp hx₀)]
    rw [hfun]
    exact (measurable_const.mul ((measurable_fellerRegularDensity_joint α t).comp
      (measurable_id.prodMk measurable_const))).indicator measurableSet_Ioi
  have hwd : ∫ x₀, ancestorsGivenX0XProb α x₀ x t k ∂unifX0PosteriorMeasure α x t =
      ∫ x₀, ancestorsGivenX0XProb α x₀ x t k * unifX0PosteriorDensity α x t x₀ := by
    rw [unifX0PosteriorMeasure_def, integral_withDensity_eq_integral_toReal_smul
      hmeas_w.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (unifX0PosteriorDensity_nonneg α x ht x₀), smul_eq_mul, mul_comm]
  rw [hwd]
  have hcompl : ∀ x₀ ∉ Set.Ioi (0 : ℝ), ancestorsGivenX0XProb α x₀ x t k *
      unifX0PosteriorDensity α x t x₀ = 0 := fun x₀ hx₀ ↦ by
    rw [unifX0PosteriorDensity_of_nonpos α x t (not_lt.mp hx₀), mul_zero]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).symm.trans
    (theorem_unifX0_ancestors α hx ht hk)

/-- Cutoff uniform-$X(0)$ posterior probability of $A_\infty(t) = k$ given $X(t) = x$ and
$X(0) \in [0, \Lambda]$. -/
def unifX0CutoffAncestorProb (α Λ x t : ℝ) (k : ℕ) : ℝ :=
  ∫ x₀ in Set.Ioc (0 : ℝ) Λ, ancestorsGivenX0XProb α x₀ x t k * unifX0CutoffPosterior α Λ x t x₀

/-- Definitional unfolding of `unifX0CutoffAncestorProb`. -/
theorem unifX0CutoffAncestorProb_def (α Λ x t : ℝ) (k : ℕ) :
    unifX0CutoffAncestorProb α Λ x t k =
      ∫ x₀ in Set.Ioc (0 : ℝ) Λ,
        ancestorsGivenX0XProb α x₀ x t k * unifX0CutoffPosterior α Λ x t x₀ :=
  (rfl)

/-- For any drift $\alpha \in \mathbb{R}$, $x, t > 0$, and $k \ge 1$, the cutoff posterior ancestor
probability `unifX0CutoffAncestorProb` converges as $\Lambda \to \infty$ to
`unifX0AncestorProb α x t k`. -/
theorem tendsto_unifX0CutoffAncestorProb (α : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun Λ ↦ unifX0CutoffAncestorProb α Λ x t k) atTop
      (𝓝 (unifX0AncestorProb α x t k)) := by
  have hint_num := integrableOn_fellerTerm_x0_Ioi α hk hx.le ht
  have hint_den := integrableOn_fellerRegularDensity_x0_Ioi α hx ht
  have hnum_tend :
      Tendsto (fun Λ ↦ ∫ x₀ in Set.Ioc (0 : ℝ) Λ, fellerTerm α k x₀ x t) atTop
        (𝓝 (Real.exp (-α * t) * unifX0AncestorProb α x t k)) := by
    rw [← integral_fellerTerm_x0_Ioi α hk hx.le ht]
    refine (intervalIntegral_tendsto_integral_Ioi 0 hint_num tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Λ hΛ
    exact intervalIntegral.integral_of_le hΛ
  have hden_tend :
      Tendsto (fun Λ ↦ ∫ ξ in Set.Ioc (0 : ℝ) Λ, fellerRegularDensity α ξ x t) atTop
        (𝓝 (Real.exp (-α * t))) := by
    rw [← integral_fellerRegularDensity_x0_Ioi α hx ht]
    refine (intervalIntegral_tendsto_integral_Ioi 0 hint_den tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Λ hΛ
    exact intervalIntegral.integral_of_le hΛ
  have hquot := hnum_tend.div hden_tend (Real.exp_pos (-α * t)).ne'
  rw [mul_div_cancel_left₀ _ (Real.exp_pos (-α * t)).ne'] at hquot
  refine hquot.congr' (Filter.Eventually.of_forall fun Λ ↦ ?_)
  dsimp only [Pi.div_apply]
  have heq : Set.EqOn
      (fun x₀ ↦ ancestorsGivenX0XProb α x₀ x t k * unifX0CutoffPosterior α Λ x t x₀)
      (fun x₀ ↦ fellerTerm α k x₀ x t / ∫ ξ in Set.Ioc (0 : ℝ) Λ, fellerRegularDensity α ξ x t)
      (Set.Ioc 0 Λ) := by
    intro x₀ hx₀
    dsimp only
    have hpos := fellerRegularDensity_pos α hx₀.1 hx ht
    rw [ancestorsGivenX0XProb_def, unifX0CutoffPosterior_of_mem α Λ x t hx₀.1.le hx₀.2]
    field_simp [hpos.ne']
  rw [unifX0CutoffAncestorProb_def, setIntegral_congr_fun measurableSet_Ioc heq, integral_div]

end Papers.arxiv_2504_19428

end
