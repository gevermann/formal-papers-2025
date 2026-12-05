module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Yuehaw Khoo, Lexing Ying, "On a
   spherically lifted spin model at finite temperature", arXiv:2506.02220v1,
   https://arxiv.org/abs/2506.02220v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multi-Dimensional Laplace Method Asymptotics

This module establishes the general multi-dimensional Laplace method (Proposition 3.2) for
integrals of the form $\int_P \exp(n f(x)) g(x)\,dx$ over a compact subset
$P \subseteq \mathbb{R}^\iota$ when $f$ attains a unique strict maximum at an interior point
$x^\star \in \mathrm{int}(P)$ with local two-sided quadratic curvature bounds and $g \ge 0$ is
continuous with $g(x^\star) > 0$, together with a counterexample showing why the local
curvature hypothesis cannot be omitted.

## Main declarations

- `laplace_concentration`: relative mass concentration inside shrinking sup-norm balls
  $B(x^\star, n^{-1/2 + b})$ for $b \in (0, 1/2)$ as $n \to \infty$.
- `laplace_concentration_euclidean`: relative mass concentration inside shrinking Euclidean
  `L²` balls $\|x - x^\star\|_2 < n^{-1/2 + b}$ via `EuclideanSpace ℝ ι`.
- `laplace_log_integral_asymptotic`: logarithmic integral asymptotic
  $\ln \int_P \exp(n f(x)) g(x)\,dx = n f(x^\star) - \frac{d}{2}\ln n + O(1)$.
- `not_laplace_method_without_strongConcavity`: explicit 1D counterexample on `[-1, 1]` with
  `f x = -(x 0) ^ 4` and `g = 1` demonstrating that smoothness and strict concavity alone do
  not suffice for either the concentration or logarithmic asymptotic conclusions.

## Source correspondence

- `main.tex` (`\label{prop: laplace method}`,
  `\label{eqn: prop concentration WTS 1}`, `\label{eqn: prop concentration WTS 2}`,
  lines 326-340 and 428-490): `laplace_concentration`, `laplace_concentration_euclidean`,
  `laplace_log_integral_asymptotic`, `not_laplace_method_without_strongConcavity`.

## Formalization notes

- **Proposition 3.2 (`main.tex`, lines 326-340 and 454)**:
  the literal statement of Proposition 3.2 assumes only that $f$ is smooth and strictly concave
  on compact $P$ with unique interior maximizer $x^\star$ (and $g \ge 0$ smooth with
  $g(x^\star) > 0$), and the proof at line 454 deduces local two-sided Hessian bounds
  $-M I_d \preceq \nabla^2 f(x^\star) \preceq -4m I_d$ with $m > 0$ from smoothness and
  strict concavity alone. That deduction fails when $\nabla^2 f(x^\star)$ is degenerate:
  `not_laplace_method_without_strongConcavity` verifies on `Fin 1`, `P = [-1, 1]`,
  `xStar = 0`, `f x = -(x 0) ^ 4`, `g = 1` that all literal hypotheses hold while both
  `\label{eqn: prop concentration WTS 2}` and `\label{eqn: prop concentration WTS 1}` (at
  `b = 1/8`) fail. The repaired statements `laplace_concentration`,
  `laplace_concentration_euclidean`, and `laplace_log_integral_asymptotic` supply the sharp
  local two-sided quadratic curvature bound around `xStar` (which is satisfied in the paper's
  applications via the $\log\det$ term of the regularized objective).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace Papers.arxiv_2506_02220

/-! ### Multi-Dimensional Laplace Method Asymptotics -/

/-- Norm comparison `‖x‖ ^ 2 ≤ ∑ i : ι, (x i) ^ 2` on `ι → ℝ`. -/
private theorem pi_norm_sq_le_sum_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖x‖ ^ 2 ≤ ∑ i : ι, (x i) ^ 2 := by
  by_cases h : IsEmpty ι
  · have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0]
  · rw [not_isEmpty_iff] at h
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_max_image Finset.univ (fun i : ι ↦ |x i|) Finset.univ_nonempty
    have hnorm : ‖x‖ ≤ |x i₀| :=
      (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ hi₀ i (Finset.mem_univ i)
    have hsq : ‖x‖ ^ 2 ≤ (x i₀) ^ 2 := by
      have h1 : |‖x‖| ≤ |x i₀| := by rwa [abs_of_nonneg (norm_nonneg x)]
      simpa [sq_abs] using sq_le_sq.mpr h1
    exact hsq.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ i₀))

/-- Norm comparison `∑ i : ι, (x i) ^ 2 ≤ (Fintype.card ι : ℝ) * ‖x‖ ^ 2` on `ι → ℝ`. -/
private theorem sum_sq_le_card_mul_pi_norm_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∑ i : ι, (x i) ^ 2 ≤ (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by
  have hterm : ∀ i : ι, (x i) ^ 2 ≤ ‖x‖ ^ 2 := fun i ↦ by
    have hi0 : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
    have hi : |x i| ≤ |‖x‖| := by rwa [abs_of_nonneg (norm_nonneg x)]
    simpa [sq_abs] using sq_le_sq.mpr hi
  calc
    ∑ i : ι, (x i) ^ 2 ≤ ∑ _ : ι, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by simp

/-- 1D Gaussian ball integral lower bound. -/
private theorem oneDim_gaussian_ball_lower {a ε : ℝ} (ha : 0 < a) (hε : 1 ≤ Real.sqrt a * ε) :
    (∫ t in Metric.ball (0 : ℝ) 1, Real.exp (-t ^ 2)) * a ^ (-(1 / 2 : ℝ)) ≤
      ∫ t in Metric.ball (0 : ℝ) ε, Real.exp (-a * t ^ 2) := by
  let s : ℝ := Real.sqrt a
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ha
  have hchg : ∫ t in Metric.ball (0 : ℝ) ε, Real.exp (-a * t ^ 2) =
      s⁻¹ * ∫ u in Metric.ball (0 : ℝ) (s * ε), Real.exp (-u ^ 2) := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (fun u : ℝ ↦ (Metric.ball (0 : ℝ) (s * ε)).indicator (fun z ↦ Real.exp (-z ^ 2)) u) s
    rw [abs_of_pos (inv_pos.mpr hs_pos), smul_eq_mul] at hcomp
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Metric.ball (0 : ℝ) ε
    · have hst : s * t ∈ Metric.ball (0 : ℝ) (s * ε) := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul,
          abs_of_pos hs_pos] using mul_lt_mul_of_pos_left (by simpa using ht) hs_pos
      simp only [Set.indicator_of_mem ht, Set.indicator_of_mem hst]
      congr 1
      have hsq : s ^ 2 = a := Real.sq_sqrt ha.le
      calc
        -a * t ^ 2 = -(s ^ 2 * t ^ 2) := by rw [hsq]; ring
        _ = -(s * t) ^ 2 := by ring
    · have hst : s * t ∉ Metric.ball (0 : ℝ) (s * ε) := by
        simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul,
          abs_of_pos hs_pos] at ht ⊢
        exact not_lt_of_ge ((mul_le_mul_iff_of_pos_left hs_pos).mpr (le_of_not_gt ht))
      simp [ht, hst]
  have hint_mono : ∫ u in Metric.ball (0 : ℝ) 1, Real.exp (-u ^ 2) ≤
      ∫ u in Metric.ball (0 : ℝ) (s * ε), Real.exp (-u ^ 2) :=
    setIntegral_mono_set
      ((integrable_exp_neg_mul_sq zero_lt_one).integrableOn.congr_fun
        (fun u _ ↦ by ring_nf) measurableSet_ball)
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun _ hx ↦ Metric.ball_subset_ball hε hx)
  have hs_inv : s⁻¹ = a ^ (-(1 / 2 : ℝ)) := by
    dsimp [s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha.le]
  rw [hchg, hs_inv, mul_comm]
  exact mul_le_mul_of_nonneg_left hint_mono (Real.rpow_nonneg ha.le _)

/-- Positivity of `∫ t in Metric.ball (0 : ℝ) 1, Real.exp (-t ^ 2)`. -/
private theorem integral_ball_exp_neg_sq_pos :
    0 < ∫ t in Metric.ball (0 : ℝ) 1, Real.exp (-t ^ 2) := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    ((integrable_exp_neg_mul_sq zero_lt_one).integrableOn.congr_fun
      (fun t _ ↦ by ring_nf) measurableSet_ball)]
  have hsupp : Function.support (fun t : ℝ ↦ Real.exp (-t ^ 2)) ∩ Metric.ball (0 : ℝ) 1 =
      Metric.ball (0 : ℝ) 1 := by
    ext t
    simp [(Real.exp_pos _).ne']
  rw [hsupp]
  simp [Real.volume_ball]

/-- Product Gaussian ball integral lower bound on `ι → ℝ`. -/
private theorem pi_gaussian_ball_lower {ι : Type*} [Fintype ι] {a ε : ℝ} (ha : 0 < a)
    (hε : 1 ≤ Real.sqrt a * ε) :
    ((∫ t in Metric.ball (0 : ℝ) 1, Real.exp (-t ^ 2)) * a ^ (-(1 / 2 : ℝ))) ^ Fintype.card ι ≤
      ∫ y in Metric.ball (0 : ι → ℝ) ε, Real.exp (-a * ‖y‖ ^ 2) := by
  have hc₀_pos := integral_ball_exp_neg_sq_pos
  have hpow : ((∫ t in Metric.ball (0 : ℝ) 1, Real.exp (-t ^ 2)) * a ^ (-(1 / 2 : ℝ))) ^
      Fintype.card ι ≤ (∫ t in Metric.ball (0 : ℝ) ε, Real.exp (-a * t ^ 2)) ^ Fintype.card ι :=
    pow_le_pow_left₀ (by positivity) (oneDim_gaussian_ball_lower ha hε) _
  have hprod : (∫ t in Metric.ball (0 : ℝ) ε, Real.exp (-a * t ^ 2)) ^ Fintype.card ι =
      ∫ y in Metric.ball (0 : ι → ℝ) ε, Real.exp (-a * ∑ i : ι, (y i) ^ 2) := by
    have hε_pos : 0 < ε := pos_of_mul_pos_right (zero_lt_one.trans_le hε) (Real.sqrt_nonneg a)
    have hball_pi : Metric.ball (0 : ι → ℝ) ε =
        Set.univ.pi (fun _ : ι ↦ Metric.ball (0 : ℝ) ε) := by
      ext y
      simp only [Metric.mem_ball, dist_zero_right, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact pi_norm_lt_iff hε_pos
    rw [hball_pi, ← integral_indicator measurableSet_ball, MeasureTheory.volume_pi,
      ← MeasureTheory.integral_fintype_prod_volume_eq_pow,
      ← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_ball)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Set.univ.pi (fun _ : ι ↦ Metric.ball (0 : ℝ) ε)
    · have hyi : ∀ i : ι, y i ∈ Metric.ball (0 : ℝ) ε := fun i ↦ hy i (Set.mem_univ i)
      simp only [Set.indicator_of_mem hy, Set.indicator_of_mem (hyi _), ← Real.exp_sum,
        Finset.mul_sum]
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, y i₀ ∉ Metric.ball (0 : ℝ) ε := by
        by_contra hall
        push Not at hall
        exact hy fun i _ ↦ hall i
      rw [Set.indicator_of_notMem hy]
      dsimp only
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  have hcomp : ∫ y in Metric.ball (0 : ι → ℝ) ε, Real.exp (-a * ∑ i : ι, (y i) ^ 2) ≤
      ∫ y in Metric.ball (0 : ι → ℝ) ε, Real.exp (-a * ‖y‖ ^ 2) := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_ball fun y _ ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pi_norm_sq_le_sum_sq y)
        (neg_nonpos.mpr ha.le))
    · rw [MeasureTheory.volume_pi]
      refine Integrable.integrableOn ?_
      have heq : (fun y : ι → ℝ ↦ Real.exp (-a * ∑ i : ι, (y i) ^ 2)) =
          fun y : ι → ℝ ↦ ∏ i : ι, Real.exp (-a * (y i) ^ 2) := by
        funext y
        simp only [← Real.exp_sum, Finset.mul_sum]
      rw [heq]
      exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq ha
    · exact ((by fun_prop : Continuous fun y : ι → ℝ ↦
        Real.exp (-a * ‖y‖ ^ 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : ι → ℝ) ε)).mono_set Metric.ball_subset_closedBall
  linarith

/-- Product Gaussian ball integral upper bound on `ι → ℝ`. -/
private theorem pi_gaussian_ball_upper {ι : Type*} [Fintype ι] {a ε : ℝ} (ha : 0 < a) :
    ∫ y in Metric.ball (0 : ι → ℝ) ε, Real.exp (-a * ‖y‖ ^ 2) ≤
      (Real.sqrt (Real.pi / (a / ((Fintype.card ι : ℝ) + 1)))) ^ Fintype.card ι := by
  let a' : ℝ := a / ((Fintype.card ι : ℝ) + 1)
  have ha' : 0 < a' := div_pos ha (by positivity)
  have hdom : Integrable (fun y : ι → ℝ ↦ ∏ i : ι, Real.exp (-a' * (y i) ^ 2)) := by
    rw [MeasureTheory.volume_pi]
    exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq ha'
  have hpt : ∀ y : ι → ℝ, Real.exp (-a * ‖y‖ ^ 2) ≤ ∏ i : ι, Real.exp (-a' * (y i) ^ 2) := by
    intro y
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have hsum := sum_sq_le_card_mul_pi_norm_sq y
    have hle1 : (Fintype.card ι : ℝ) * ‖y‖ ^ 2 ≤ ((Fintype.card ι : ℝ) + 1) * ‖y‖ ^ 2 := by
      nlinarith [sq_nonneg ‖y‖]
    have hdiv : a' * ∑ i : ι, (y i) ^ 2 ≤ a * ‖y‖ ^ 2 := by
      dsimp [a']
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hneg : ∑ i : ι, -a' * (y i) ^ 2 = -(a' * ∑ i : ι, (y i) ^ 2) := by
      simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    linarith
  have hint_norm : Integrable (fun y : ι → ℝ ↦ Real.exp (-a * ‖y‖ ^ 2)) :=
    hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hpt y)
  have h1 := setIntegral_le_integral (s := Metric.ball (0 : ι → ℝ) ε) hint_norm
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have h2 := integral_mono hint_norm hdom hpt
  have hprod_eq : (∫ x : ι → ℝ, ∏ i : ι, Real.exp (-a' * (x i) ^ 2)) =
      (∫ t : ℝ, Real.exp (-a' * t ^ 2)) ^ Fintype.card ι := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.integral_fintype_prod_volume_eq_pow (fun t : ℝ ↦ Real.exp (-a' * t ^ 2))
  rw [hprod_eq, integral_gaussian a'] at h2
  exact h1.trans (by dsimp [a'] at h2; exact h2)

/-- Core quantitative sandwich for Laplace integrals on `P ⊆ (ι → ℝ)`. -/
private theorem laplace_quantitative_bounds {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} (hP_compact : IsCompact P)
    {xStar : ι → ℝ} (_hxStar : xStar ∈ interior P)
    {f : (ι → ℝ) → ℝ} (hf_cont : Continuous f)
    (hf_max : ∀ x ∈ P, x ≠ xStar → f x < f xStar)
    (hf_quad : ∃ m M δ : ℝ, 0 < m ∧ 0 < M ∧ 0 < δ ∧
      Metric.ball xStar δ ⊆ P ∧
      ∀ x ∈ Metric.ball xStar δ,
        f xStar - M * ‖x - xStar‖ ^ 2 ≤ f x ∧ f x ≤ f xStar - m * ‖x - xStar‖ ^ 2)
    {g : (ι → ℝ) → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ x ∈ P, 0 ≤ g x) (hg_pos : 0 < g xStar)
    {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ C_low C_high C_out η m : ℝ, 0 < C_low ∧ 0 < C_high ∧ 0 ≤ C_out ∧ 0 < η ∧ 0 < m ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        let ε := (n : ℝ) ^ (-(1 / 2 : ℝ) + b)
        let I_in := ∫ x in P ∩ Metric.ball xStar ε, Real.exp ((n : ℝ) * f x) * g x
        let I_out := ∫ x in P \ Metric.ball xStar ε, Real.exp ((n : ℝ) * f x) * g x
        C_low * Real.exp ((n : ℝ) * f xStar - ((Fintype.card ι : ℝ) / 2) * Real.log (n : ℝ)) ≤
            I_in ∧
          I_in ≤ C_high *
            Real.exp ((n : ℝ) * f xStar - ((Fintype.card ι : ℝ) / 2) * Real.log (n : ℝ)) ∧
          0 ≤ I_out ∧
          I_out ≤ C_out * Real.exp ((n : ℝ) * f xStar - (n : ℝ) * min η (m * ε ^ 2)) ∧
          ∫ x in P, Real.exp ((n : ℝ) * f x) * g x = I_in + I_out := by
  obtain ⟨m, M, δ₁, hm_pos, hM_pos, hδ₁_pos, hball₁_sub, hquad₁⟩ := hf_quad
  obtain ⟨δ₂, hδ₂_pos, hg_ball⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt
    ((1 / 2 : ℝ) * g xStar) (by positivity)
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hball_sub : Metric.ball xStar δ ⊆ P :=
    Subset.trans (Metric.ball_subset_ball (min_le_left _ _)) hball₁_sub
  have hquad : ∀ x ∈ Metric.ball xStar δ,
      f xStar - M * ‖x - xStar‖ ^ 2 ≤ f x ∧ f x ≤ f xStar - m * ‖x - xStar‖ ^ 2 :=
    fun x hx ↦ hquad₁ x (Metric.ball_subset_ball (min_le_left _ _) hx)
  have hg_bounds : ∀ x ∈ Metric.ball xStar δ,
      (1 / 2 : ℝ) * g xStar ≤ g x ∧ g x ≤ 2 * g xStar := by
    intro x hx
    have hdist := Real.dist_eq (g x) (g xStar) ▸ hg_ball (lt_of_lt_of_le hx (min_le_right _ _))
    rw [abs_lt] at hdist
    exact ⟨by linarith, by linarith⟩
  obtain ⟨η, hη_pos, hη_bound⟩ :
      ∃ η : ℝ, 0 < η ∧ ∀ x ∈ P \ Metric.ball xStar δ, f x ≤ f xStar - η := by
    by_cases hempty : (P \ Metric.ball xStar δ).Nonempty
    · obtain ⟨x₁, hx₁_mem, hx₁_max⟩ :=
        (hP_compact.diff Metric.isOpen_ball).exists_isMaxOn hempty hf_cont.continuousOn
      have hx₁_ne : x₁ ≠ xStar := fun heq ↦ hx₁_mem.2 (heq ▸ Metric.mem_ball_self hδ_pos)
      refine ⟨f xStar - f x₁, sub_pos.mpr (hf_max x₁ hx₁_mem.1 hx₁_ne), fun x hx ↦ ?_⟩
      have hle : f x ≤ f x₁ := hx₁_max hx
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact ⟨1, zero_lt_one, fun x hx ↦ by simp [hempty] at hx⟩
  obtain ⟨gMax, hgMax_nonneg, hgMax_bound⟩ : ∃ gMax : ℝ, 0 ≤ gMax ∧ ∀ x ∈ P, g x ≤ gMax := by
    obtain ⟨x_g, hx_g_mem, hx_g_max⟩ := hP_compact.exists_isMaxOn
      ⟨xStar, hball_sub (Metric.mem_ball_self hδ_pos)⟩ hg_cont.continuousOn
    exact ⟨g x_g, hg_nonneg x_g hx_g_mem, fun x hx ↦ hx_g_max hx⟩
  let d : ℕ := Fintype.card ι
  let c₁ : ℝ := ∫ t in Metric.ball (0 : ℝ) 1, Real.exp (-t ^ 2)
  have hc₁_pos : 0 < c₁ := integral_ball_exp_neg_sq_pos
  let C_low : ℝ := (1 / 2 : ℝ) * g xStar * c₁ ^ d * M ^ (-(d : ℝ) / 2)
  let C_high : ℝ := 2 * g xStar * (Real.pi * ((d : ℝ) + 1) / m) ^ ((d : ℝ) / 2)
  let C_out : ℝ := 2 * gMax * (volume P).toReal
  have hC_low_pos : 0 < C_low := by
    dsimp [C_low]
    have := Real.rpow_pos_of_pos hM_pos (-(d : ℝ) / 2)
    positivity
  have hC_high_pos : 0 < C_high := by
    dsimp [C_high]
    have := Real.rpow_pos_of_pos (by positivity : 0 < Real.pi * ((d : ℝ) + 1) / m)
      ((d : ℝ) / 2)
    positivity
  have hε_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ) + b)) atTop (nhds 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by linarith [hb.2] : 0 < (1 / 2 : ℝ) - b)).comp
      tendsto_natCast_atTop_atTop
    refine h1.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    congr 1
    ring
  have hscale_tendsto : Tendsto (fun n : ℕ ↦
      Real.sqrt ((n : ℝ) * M) * (n : ℝ) ^ (-(1 / 2 : ℝ) + b)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt M * (n : ℝ) ^ b) atTop atTop :=
      Tendsto.const_mul_atTop (Real.sqrt_pos.mpr hM_pos)
        ((tendsto_rpow_atTop hb.1).comp tendsto_natCast_atTop_atTop)
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.sqrt_mul hn_pos.le, Real.sqrt_eq_rpow (n : ℝ)]
    calc
      Real.sqrt M * (n : ℝ) ^ b
        = Real.sqrt M * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ) + b)) := by
          rw [← Real.rpow_add hn_pos]; ring_nf
      _ = (n : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt M * (n : ℝ) ^ (-(1 / 2 : ℝ) + b) := by ring
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hε_tendsto.eventually (gt_mem_nhds hδ_pos))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (hscale_tendsto.eventually (Filter.eventually_ge_atTop (1 : ℝ)))
  refine ⟨C_low, C_high, C_out, η, m, hC_low_pos, hC_high_pos, by positivity,
    hη_pos, hm_pos, max 1 (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let ε : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ) + b)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hn_pos _
  have hball_ε_sub_δ : Metric.ball xStar ε ⊆ Metric.ball xStar δ :=
    Metric.ball_subset_ball (hN₁ n hnN₁).le
  have hball_ε_sub_P : Metric.ball xStar ε ⊆ P := Subset.trans hball_ε_sub_δ hball_sub
  have hinter_eq : P ∩ Metric.ball xStar ε = Metric.ball xStar ε :=
    Set.inter_eq_right.mpr hball_ε_sub_P
  have hint_P : IntegrableOn (fun x : ι → ℝ ↦ Real.exp ((n : ℝ) * f x) * g x) P :=
    (Continuous.mul (Real.continuous_exp.comp (continuous_const.mul hf_cont))
      hg_cont).continuousOn.integrableOn_compact hP_compact
  have hshift : ∀ a : ℝ, ∫ x in Metric.ball xStar ε, Real.exp (-a * ‖x - xStar‖ ^ 2) =
      ∫ y in Metric.ball (0 : ι → ℝ) ε, Real.exp (-a * ‖y‖ ^ 2) := by
    intro a
    have h1 := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun x : ι → ℝ ↦
        (Metric.ball (0 : ι → ℝ) ε).indicator (fun y ↦ Real.exp (-a * ‖y‖ ^ 2)) x)
      xStar
    have heq : (fun x : ι → ℝ ↦ (Metric.ball (0 : ι → ℝ) ε).indicator
        (fun y ↦ Real.exp (-a * ‖y‖ ^ 2)) (x - xStar)) =
        (Metric.ball xStar ε).indicator (fun x ↦ Real.exp (-a * ‖x - xStar‖ ^ 2)) := by
      funext x
      by_cases hx : x ∈ Metric.ball xStar ε
      · have hx' : x - xStar ∈ Metric.ball (0 : ι → ℝ) ε := by simpa [dist_eq_norm] using hx
        simp [hx, hx']
      · have hx' : x - xStar ∉ Metric.ball (0 : ι → ℝ) ε := by simpa [dist_eq_norm] using hx
        simp [hx, hx']
    rw [heq, integral_indicator measurableSet_ball, integral_indicator measurableSet_ball] at h1
    exact h1
  have hlog_n : Real.exp (((d : ℝ) / 2) * Real.log (n : ℝ)) = (n : ℝ) ^ ((d : ℝ) / 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hn_pos]
  have hI_in_low : C_low *
      Real.exp ((n : ℝ) * f xStar - ((d : ℝ) / 2) * Real.log (n : ℝ)) ≤
      ∫ x in P ∩ Metric.ball xStar ε, Real.exp ((n : ℝ) * f x) * g x := by
    rw [hinter_eq]
    have hint_le := setIntegral_mono_on
      (((by fun_prop : Continuous fun x : ι → ℝ ↦ (1 / 2 : ℝ) * g xStar *
        Real.exp ((n : ℝ) * f xStar) *
        Real.exp (-((n : ℝ) * M) * ‖x - xStar‖ ^ 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall xStar ε)).mono_set Metric.ball_subset_closedBall)
      (hint_P.mono_set hball_ε_sub_P) measurableSet_ball fun x hx ↦ by
        have hqf := (hquad x (hball_ε_sub_δ hx)).1
        have hqg := (hg_bounds x (hball_ε_sub_δ hx)).1
        have hexp : Real.exp ((n : ℝ) * f xStar) * Real.exp (-((n : ℝ) * M) * ‖x - xStar‖ ^ 2) ≤
            Real.exp ((n : ℝ) * f x) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        calc
          (1 / 2 : ℝ) * g xStar * Real.exp ((n : ℝ) * f xStar) *
              Real.exp (-((n : ℝ) * M) * ‖x - xStar‖ ^ 2)
            = (Real.exp ((n : ℝ) * f xStar) * Real.exp (-((n : ℝ) * M) * ‖x - xStar‖ ^ 2)) *
                ((1 / 2 : ℝ) * g xStar) := by ring
          _ ≤ Real.exp ((n : ℝ) * f x) * g x :=
              mul_le_mul hexp hqg (by positivity) (Real.exp_pos _).le
    rw [integral_const_mul, hshift ((n : ℝ) * M)] at hint_le
    have hconst_eq : (1 / 2 : ℝ) * g xStar * Real.exp ((n : ℝ) * f xStar) *
        (c₁ * ((n : ℝ) * M) ^ (-(1 / 2 : ℝ))) ^ d =
        C_low * Real.exp ((n : ℝ) * f xStar - ((d : ℝ) / 2) * Real.log (n : ℝ)) := by
      dsimp [C_low, c₁]
      rw [Real.exp_sub, hlog_n, mul_pow, ← Real.rpow_natCast (((n : ℝ) * M) ^ (-(1 / 2 : ℝ))) d,
        ← Real.rpow_mul (mul_pos hn_pos hM_pos).le, Real.mul_rpow hn_pos.le hM_pos.le]
      have hexp1 : -(1 / 2 : ℝ) * (d : ℝ) = -((d : ℝ) / 2) := by ring
      rw [hexp1, Real.rpow_neg hn_pos.le]
      field_simp
    calc
      C_low * Real.exp ((n : ℝ) * f xStar - ((d : ℝ) / 2) * Real.log (n : ℝ))
        = (1 / 2 : ℝ) * g xStar * Real.exp ((n : ℝ) * f xStar) *
            (c₁ * ((n : ℝ) * M) ^ (-(1 / 2 : ℝ))) ^ d := hconst_eq.symm
      _ ≤ (1 / 2 : ℝ) * g xStar * Real.exp ((n : ℝ) * f xStar) *
            ∫ y in Metric.ball (0 : ι → ℝ) ε, Real.exp (-((n : ℝ) * M) * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (pi_gaussian_ball_lower (mul_pos hn_pos hM_pos) (hN₂ n hnN₂)) (by positivity)
      _ ≤ ∫ x in Metric.ball xStar ε, Real.exp ((n : ℝ) * f x) * g x := hint_le
  have hI_in_high : ∫ x in P ∩ Metric.ball xStar ε, Real.exp ((n : ℝ) * f x) * g x ≤
      C_high * Real.exp ((n : ℝ) * f xStar - ((d : ℝ) / 2) * Real.log (n : ℝ)) := by
    rw [hinter_eq]
    have hint_le := setIntegral_mono_on (hint_P.mono_set hball_ε_sub_P)
      (((by fun_prop : Continuous fun x : ι → ℝ ↦ 2 * g xStar *
        Real.exp ((n : ℝ) * f xStar) *
        Real.exp (-((n : ℝ) * m) * ‖x - xStar‖ ^ 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall xStar ε)).mono_set Metric.ball_subset_closedBall)
      measurableSet_ball fun x hx ↦ by
        have hqf := (hquad x (hball_ε_sub_δ hx)).2
        have hqg := (hg_bounds x (hball_ε_sub_δ hx)).2
        have hexp : Real.exp ((n : ℝ) * f x) ≤
            Real.exp ((n : ℝ) * f xStar) * Real.exp (-((n : ℝ) * m) * ‖x - xStar‖ ^ 2) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        calc
          Real.exp ((n : ℝ) * f x) * g x
            ≤ (Real.exp ((n : ℝ) * f xStar) * Real.exp (-((n : ℝ) * m) * ‖x - xStar‖ ^ 2)) *
                (2 * g xStar) :=
              mul_le_mul hexp hqg (hg_nonneg x (hball_ε_sub_P hx)) (by positivity)
          _ = 2 * g xStar * Real.exp ((n : ℝ) * f xStar) *
                Real.exp (-((n : ℝ) * m) * ‖x - xStar‖ ^ 2) := by ring
    rw [integral_const_mul, hshift ((n : ℝ) * m)] at hint_le
    have hconst_eq : 2 * g xStar * Real.exp ((n : ℝ) * f xStar) *
        (Real.sqrt (Real.pi / ((n : ℝ) * m / ((d : ℝ) + 1)))) ^ d =
        C_high * Real.exp ((n : ℝ) * f xStar - ((d : ℝ) / 2) * Real.log (n : ℝ)) := by
      dsimp [C_high]
      have hpos1 : 0 < Real.pi * ((d : ℝ) + 1) / m := by positivity
      have hdiv_eq : Real.pi / ((n : ℝ) * m / ((d : ℝ) + 1)) =
          (Real.pi * ((d : ℝ) + 1) / m) * (n : ℝ)⁻¹ := by field_simp
      rw [Real.exp_sub, hlog_n, hdiv_eq, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d,
        ← Real.rpow_mul (mul_nonneg hpos1.le (inv_nonneg.mpr hn_pos.le)),
        Real.mul_rpow hpos1.le (inv_nonneg.mpr hn_pos.le), Real.inv_rpow hn_pos.le]
      have hexp1 : (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 := by ring
      rw [hexp1]
      ring
    calc
      ∫ x in Metric.ball xStar ε, Real.exp ((n : ℝ) * f x) * g x
        ≤ 2 * g xStar * Real.exp ((n : ℝ) * f xStar) *
            ∫ y in Metric.ball (0 : ι → ℝ) ε, Real.exp (-((n : ℝ) * m) * ‖y‖ ^ 2) := hint_le
      _ ≤ 2 * g xStar * Real.exp ((n : ℝ) * f xStar) *
            (Real.sqrt (Real.pi / ((n : ℝ) * m / ((d : ℝ) + 1)))) ^ d :=
          mul_le_mul_of_nonneg_left
            (pi_gaussian_ball_upper (ι := ι) (ε := ε) (mul_pos hn_pos hm_pos)) (by positivity)
      _ = C_high * Real.exp ((n : ℝ) * f xStar - ((d : ℝ) / 2) * Real.log (n : ℝ)) := hconst_eq
  have hI_out_high : ∫ x in P \ Metric.ball xStar ε, Real.exp ((n : ℝ) * f x) * g x ≤
      C_out * Real.exp ((n : ℝ) * f xStar - (n : ℝ) * min η (m * ε ^ 2)) := by
    have hdecomp : P \ Metric.ball xStar ε =
        (P \ Metric.ball xStar δ) ∪ ((P ∩ Metric.ball xStar δ) \ Metric.ball xStar ε) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
      constructor
      · rintro ⟨hxP, hxε⟩
        by_cases hxδ : x ∈ Metric.ball xStar δ
        · exact Or.inr ⟨⟨hxP, hxδ⟩, hxε⟩
        · exact Or.inl ⟨hxP, hxδ⟩
      · rintro (⟨hxP, hxδ⟩ | ⟨⟨hxP, _⟩, hxε⟩)
        · exact ⟨hxP, fun hxε ↦ hxδ (hball_ε_sub_δ hxε)⟩
        · exact ⟨hxP, hxε⟩
    have hdisj : Disjoint (P \ Metric.ball xStar δ)
        ((P ∩ Metric.ball xStar δ) \ Metric.ball xStar ε) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2 hx2.1.2
    rw [hdecomp, setIntegral_union hdisj
      ((hP_compact.measurableSet.inter measurableSet_ball).diff measurableSet_ball)
      (hint_P.mono_set Set.sdiff_subset)
      (hint_P.mono_set (Set.sdiff_subset.trans Set.inter_subset_left))]
    let B₁ : ℝ := gMax * Real.exp ((n : ℝ) * f xStar - (n : ℝ) * η)
    have hterm1 : ∫ x in P \ Metric.ball xStar δ, Real.exp ((n : ℝ) * f x) * g x ≤
        B₁ * (volume P).toReal := by
      have hle1 : ∫ x in P \ Metric.ball xStar δ, Real.exp ((n : ℝ) * f x) * g x ≤
          ∫ _ in P \ Metric.ball xStar δ, B₁ :=
        setIntegral_mono_on (hint_P.mono_set Set.sdiff_subset)
          (integrableOn_const (hs := ne_top_of_le_ne_top hP_compact.measure_lt_top.ne
            (measure_mono Set.sdiff_subset)))
          (hP_compact.measurableSet.diff measurableSet_ball)
          fun x hx ↦ by
            have hexp : Real.exp ((n : ℝ) * f x) ≤ Real.exp ((n : ℝ) * f xStar - (n : ℝ) * η) :=
              Real.exp_le_exp.mpr (by nlinarith [hη_bound x hx])
            dsimp [B₁]
            calc
              Real.exp ((n : ℝ) * f x) * g x
                ≤ Real.exp ((n : ℝ) * f xStar - (n : ℝ) * η) * gMax :=
                  mul_le_mul hexp (hgMax_bound x hx.1) (hg_nonneg x hx.1) (Real.exp_pos _).le
              _ = gMax * Real.exp ((n : ℝ) * f xStar - (n : ℝ) * η) := mul_comm _ _
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm] at hle1
      exact hle1.trans (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono hP_compact.measure_lt_top.ne (measure_mono Set.sdiff_subset))
        (by dsimp [B₁]; positivity))
    let B₂ : ℝ := gMax * Real.exp ((n : ℝ) * f xStar - (n : ℝ) * (m * ε ^ 2))
    have hterm2 : ∫ x in (P ∩ Metric.ball xStar δ) \ Metric.ball xStar ε,
        Real.exp ((n : ℝ) * f x) * g x ≤
        B₂ * (volume P).toReal := by
      have hle2 : ∫ x in (P ∩ Metric.ball xStar δ) \ Metric.ball xStar ε,
          Real.exp ((n : ℝ) * f x) * g x ≤
          ∫ _ in (P ∩ Metric.ball xStar δ) \ Metric.ball xStar ε, B₂ :=
        setIntegral_mono_on
          (hint_P.mono_set (Set.sdiff_subset.trans Set.inter_subset_left))
          (integrableOn_const (hs := ne_top_of_le_ne_top hP_compact.measure_lt_top.ne
            (measure_mono (Set.sdiff_subset.trans Set.inter_subset_left))))
          ((hP_compact.measurableSet.inter measurableSet_ball).diff measurableSet_ball)
          fun x hx ↦ by
            obtain ⟨⟨hxP, hxδ⟩, hxε⟩ := hx
            have hnorm : ε ≤ ‖x - xStar‖ := by
              have := Metric.mem_ball.not.mp hxε
              rw [dist_eq_norm] at this
              linarith
            have hsq : ε ^ 2 ≤ ‖x - xStar‖ ^ 2 := sq_le_sq.mpr (by
              rwa [abs_of_pos hε_pos, abs_of_nonneg (norm_nonneg _)])
            have hf_ub : f x ≤ f xStar - m * ε ^ 2 := by nlinarith [(hquad x hxδ).2, hm_pos, hsq]
            have hexp : Real.exp ((n : ℝ) * f x) ≤
                Real.exp ((n : ℝ) * f xStar - (n : ℝ) * (m * ε ^ 2)) :=
              Real.exp_le_exp.mpr (by nlinarith [hf_ub, hn_pos])
            dsimp [B₂]
            calc
              Real.exp ((n : ℝ) * f x) * g x
                ≤ Real.exp ((n : ℝ) * f xStar - (n : ℝ) * (m * ε ^ 2)) * gMax :=
                  mul_le_mul hexp (hgMax_bound x hxP) (hg_nonneg x hxP) (Real.exp_pos _).le
              _ = gMax * Real.exp ((n : ℝ) * f xStar - (n : ℝ) * (m * ε ^ 2)) := mul_comm _ _
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm] at hle2
      exact hle2.trans (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono hP_compact.measure_lt_top.ne
          (measure_mono (Set.sdiff_subset.trans Set.inter_subset_left)))
        (by dsimp [B₂]; positivity))
    have hmin1 : B₁ ≤ gMax * Real.exp ((n : ℝ) * f xStar - (n : ℝ) * min η (m * ε ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [min_le_left η (m * ε ^ 2)])) hgMax_nonneg
    have hmin2 : B₂ ≤ gMax * Real.exp ((n : ℝ) * f xStar - (n : ℝ) * min η (m * ε ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [min_le_right η (m * ε ^ 2)])) hgMax_nonneg
    dsimp [C_out]
    nlinarith [ENNReal.toReal_nonneg (a := volume P)]
  have hsplit : ∫ x in P, Real.exp ((n : ℝ) * f x) * g x =
      (∫ x in P ∩ Metric.ball xStar ε, Real.exp ((n : ℝ) * f x) * g x) +
      (∫ x in P \ Metric.ball xStar ε, Real.exp ((n : ℝ) * f x) * g x) := by
    have hdisj : Disjoint (P ∩ Metric.ball xStar ε) (P \ Metric.ball xStar ε) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1.2
    conv_lhs => rw [← Set.inter_union_sdiff P (Metric.ball xStar ε)]
    exact setIntegral_union hdisj (hP_compact.measurableSet.diff measurableSet_ball)
      (hint_P.mono_set Set.inter_subset_left) (hint_P.mono_set Set.sdiff_subset)
  exact ⟨hI_in_low, hI_in_high,
    setIntegral_nonneg (hP_compact.measurableSet.diff measurableSet_ball) fun x hx ↦
      mul_nonneg (Real.exp_pos _).le (hg_nonneg x hx.1),
    hI_out_high, hsplit⟩

/-- Ratio of tail integral to inner-ball integral tends to `0` as `n → ∞`. -/
private theorem tendsto_laplace_tail_ratio_zero {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} (hP_compact : IsCompact P)
    {xStar : ι → ℝ} (hxStar : xStar ∈ interior P)
    {f : (ι → ℝ) → ℝ} (hf_cont : Continuous f)
    (hf_max : ∀ x ∈ P, x ≠ xStar → f x < f xStar)
    (hf_quad : ∃ m M δ : ℝ, 0 < m ∧ 0 < M ∧ 0 < δ ∧
      Metric.ball xStar δ ⊆ P ∧
      ∀ x ∈ Metric.ball xStar δ,
        f xStar - M * ‖x - xStar‖ ^ 2 ≤ f x ∧ f x ≤ f xStar - m * ‖x - xStar‖ ^ 2)
    {g : (ι → ℝ) → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ x ∈ P, 0 ≤ g x) (hg_pos : 0 < g xStar)
    {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Tendsto (fun n : ℕ ↦
      (∫ x in P \ Metric.ball xStar ((n : ℝ) ^ (-(1 / 2 : ℝ) + b)),
        Real.exp ((n : ℝ) * f x) * g x) /
      (∫ x in P ∩ Metric.ball xStar ((n : ℝ) ^ (-(1 / 2 : ℝ) + b)),
        Real.exp ((n : ℝ) * f x) * g x))
      atTop (nhds 0) := by
  obtain ⟨C_low, _, C_out, η, m, hC_low_pos, _, hC_out_nonneg, hη_pos, hm_pos, N₀, hbounds⟩ :=
    laplace_quantitative_bounds hP_compact hxStar hf_cont hf_max hf_quad hg_cont hg_nonneg
      hg_pos hb
  let d : ℕ := Fintype.card ι
  have hdecay : Tendsto (fun n : ℕ ↦
      (C_out / C_low) * Real.exp (((d : ℝ) / 2) * Real.log (n : ℝ) -
        (n : ℝ) * min η (m * ((n : ℝ) ^ (-(1 / 2 : ℝ) + b)) ^ 2))) atTop (nhds 0) := by
    suffices h : Tendsto (fun n : ℕ ↦
        ((d : ℝ) / 2) * Real.log (n : ℝ) -
          (n : ℝ) * min η (m * ((n : ℝ) ^ (-(1 / 2 : ℝ) + b)) ^ 2)) atTop atBot by
      simpa using Tendsto.const_mul (C_out / C_low) (Real.tendsto_exp_atBot.comp h)
    have hnb_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ b) atTop atTop :=
      (tendsto_rpow_atTop hb.1).comp tendsto_natCast_atTop_atTop
    have hneg_nb : Tendsto (fun n : ℕ ↦ -((n : ℝ) ^ b)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hnb_atTop
    have hlog_o : Tendsto (fun n : ℕ ↦ ((d : ℝ) / 2) * Real.log (n : ℝ) / (n : ℝ) ^ b)
        atTop (nhds 0) := by
      have h1 := (isLittleO_log_rpow_atTop hb.1).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
      simpa [mul_div_assoc] using h1.const_mul ((d : ℝ) / 2)
    have hη_o : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ b / ((n : ℝ) * η)) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (b - 1) * η⁻¹) atTop (nhds 0) := by
        simpa using (tendsto_rpow_neg_atTop (by linarith [hb.2] : 0 < 1 - b)).mul_const η⁻¹
      refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp only [Function.comp_apply]
      rw [Real.rpow_sub hn_pos, Real.rpow_one]
      ring
    have hm_o : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ b / (m * (n : ℝ) ^ (2 * b))) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (-b) * m⁻¹) atTop (nhds 0) := by
        simpa using (tendsto_rpow_neg_atTop hb.1).mul_const m⁻¹
      refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp only [Function.comp_apply]
      have h2b : (n : ℝ) ^ (2 * b) = (n : ℝ) ^ b * (n : ℝ) ^ b := by
        rw [← Real.rpow_add hn_pos]; ring_nf
      rw [h2b, Real.rpow_neg hn_pos.le]
      field_simp
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlog_o.eventually (gt_mem_nhds zero_lt_one))
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
      (hη_o.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
      (hm_o.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    refine tendsto_atBot_mono' atTop ?_ hneg_nb
    filter_upwards [Filter.eventually_ge_atTop (max 1 (max N₁ (max N₂ N₃)))] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnN₂ : N₂ ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    have hnN₃ : N₃ ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnb_pos : 0 < (n : ℝ) ^ b := Real.rpow_pos_of_pos hn_pos b
    have hlog_le : ((d : ℝ) / 2) * Real.log (n : ℝ) ≤ (n : ℝ) ^ b :=
      ((div_lt_one hnb_pos).mp (hN₁ n hnN₁)).le
    have hη_le : 2 * (n : ℝ) ^ b ≤ (n : ℝ) * η := by
      have hlt := hN₂ n hnN₂
      rw [div_lt_iff₀ (mul_pos hn_pos hη_pos)] at hlt
      linarith
    have hm_le : 2 * (n : ℝ) ^ b ≤ m * (n : ℝ) ^ (2 * b) := by
      have hlt := hN₃ n hnN₃
      rw [div_lt_iff₀ (mul_pos hm_pos (Real.rpow_pos_of_pos hn_pos (2 * b)))] at hlt
      linarith
    have hmul_min : (n : ℝ) * min η (m * ((n : ℝ) ^ (-(1 / 2 : ℝ) + b)) ^ 2) =
        min ((n : ℝ) * η) (m * (n : ℝ) ^ (2 * b)) := by
      rw [mul_min_of_nonneg _ _ hn_pos.le]
      congr 1
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ) + b)) 2, ← Real.rpow_mul hn_pos.le]
      have hexp : (n : ℝ) * (m * (n : ℝ) ^ ((-(1 / 2 : ℝ) + b) * (2 : ℕ))) =
          m * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((-(1 / 2 : ℝ) + b) * (2 : ℕ))) := by
        rw [Real.rpow_one]
        ring
      rw [hexp, ← Real.rpow_add hn_pos]
      congr 2
      ring
    rw [hmul_min]
    have hmin_ge : 2 * (n : ℝ) ^ b ≤ min ((n : ℝ) * η) (m * (n : ℝ) ^ (2 * b)) :=
      le_min hη_le hm_le
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    obtain ⟨h_in_low, _, h_out_nonneg, _, _⟩ := hbounds n hn
    exact div_nonneg h_out_nonneg
      (lt_of_lt_of_le (mul_pos hC_low_pos (Real.exp_pos _)) h_in_low).le
  · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    obtain ⟨h_in_low, _, _, h_out_high, _⟩ := hbounds n hn
    have hdiv := div_le_div₀ (mul_nonneg hC_out_nonneg (Real.exp_pos _).le) h_out_high
      (mul_pos hC_low_pos (Real.exp_pos _)) h_in_low
    refine hdiv.trans_eq ?_
    calc
      C_out * Real.exp ((n : ℝ) * f xStar -
            (n : ℝ) * min η (m * ((n : ℝ) ^ (-(1 / 2 : ℝ) + b)) ^ 2)) /
          (C_low * Real.exp ((n : ℝ) * f xStar - ((d : ℝ) / 2) * Real.log (n : ℝ)))
        = (C_out / C_low) *
            (Real.exp ((n : ℝ) * f xStar -
              (n : ℝ) * min η (m * ((n : ℝ) ^ (-(1 / 2 : ℝ) + b)) ^ 2)) /
              Real.exp ((n : ℝ) * f xStar - ((d : ℝ) / 2) * Real.log (n : ℝ))) := by ring
      _ = (C_out / C_low) * Real.exp (((d : ℝ) / 2) * Real.log (n : ℝ) -
            (n : ℝ) * min η (m * ((n : ℝ) ^ (-(1 / 2 : ℝ) + b)) ^ 2)) := by
          rw [← Real.exp_sub]; congr 2; ring

/-- **Proposition 3.2 (Concentration)**: Under the Laplace method hypotheses, the mass of
`exp(n f(x)) g(x)` concentrates inside `Metric.ball xStar (n ^ (-1/2 + b))` as `n → ∞`. -/
theorem laplace_concentration {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} (hP_compact : IsCompact P)
    {xStar : ι → ℝ} (hxStar : xStar ∈ interior P)
    {f : (ι → ℝ) → ℝ} (hf_cont : Continuous f)
    (hf_max : ∀ x ∈ P, x ≠ xStar → f x < f xStar)
    (hf_quad : ∃ m M δ : ℝ, 0 < m ∧ 0 < M ∧ 0 < δ ∧
      Metric.ball xStar δ ⊆ P ∧
      ∀ x ∈ Metric.ball xStar δ,
        f xStar - M * ‖x - xStar‖ ^ 2 ≤ f x ∧ f x ≤ f xStar - m * ‖x - xStar‖ ^ 2)
    {g : (ι → ℝ) → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ x ∈ P, 0 ≤ g x) (hg_pos : 0 < g xStar)
    {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Tendsto (fun n : ℕ ↦
      (∫ x in P ∩ Metric.ball xStar ((n : ℝ) ^ (-(1 / 2 : ℝ) + b)),
        Real.exp ((n : ℝ) * f x) * g x) /
      (∫ x in P, Real.exp ((n : ℝ) * f x) * g x))
      atTop (nhds 1) := by
  obtain ⟨C_low, _, _, _, _, hC_low_pos, _, _, _, _, N₀, hbounds⟩ :=
    laplace_quantitative_bounds hP_compact hxStar hf_cont hf_max hf_quad hg_cont hg_nonneg
      hg_pos hb
  have hratio := tendsto_laplace_tail_ratio_zero hP_compact hxStar hf_cont hf_max hf_quad hg_cont
    hg_nonneg hg_pos hb
  have hlim : Tendsto (fun n : ℕ ↦
      (1 + (∫ x in P \ Metric.ball xStar ((n : ℝ) ^ (-(1 / 2 : ℝ) + b)),
        Real.exp ((n : ℝ) * f x) * g x) /
      (∫ x in P ∩ Metric.ball xStar ((n : ℝ) ^ (-(1 / 2 : ℝ) + b)),
        Real.exp ((n : ℝ) * f x) * g x))⁻¹) atTop (nhds 1) := by
    have hden := tendsto_const_nhds (x := (1 : ℝ)).add hratio
    simpa using hden.inv₀ (by norm_num)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  obtain ⟨h_in_low, _, _, _, hsplit⟩ := hbounds n hn
  let I_in := ∫ x in P ∩ Metric.ball xStar ((n : ℝ) ^ (-(1 / 2 : ℝ) + b)),
    Real.exp ((n : ℝ) * f x) * g x
  let I_out := ∫ x in P \ Metric.ball xStar ((n : ℝ) ^ (-(1 / 2 : ℝ) + b)),
    Real.exp ((n : ℝ) * f x) * g x
  have h_in_ne : I_in ≠ 0 :=
    (lt_of_lt_of_le (mul_pos hC_low_pos (Real.exp_pos _)) h_in_low).ne'
  rw [hsplit]
  change (1 + I_out / I_in)⁻¹ = I_in / (I_in + I_out)
  field_simp

/-- **Proposition 3.2 (Logarithmic integral asymptotic)**: Under the Laplace method hypotheses,
`Real.log (∫ x in P, Real.exp (n * f x) * g x) = n * f xStar - (d / 2) * Real.log n + O(1)`. -/
theorem laplace_log_integral_asymptotic {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} (hP_compact : IsCompact P)
    {xStar : ι → ℝ} (hxStar : xStar ∈ interior P)
    {f : (ι → ℝ) → ℝ} (hf_cont : Continuous f)
    (hf_max : ∀ x ∈ P, x ≠ xStar → f x < f xStar)
    (hf_quad : ∃ m M δ : ℝ, 0 < m ∧ 0 < M ∧ 0 < δ ∧
      Metric.ball xStar δ ⊆ P ∧
      ∀ x ∈ Metric.ball xStar δ,
        f xStar - M * ‖x - xStar‖ ^ 2 ≤ f x ∧ f x ≤ f xStar - m * ‖x - xStar‖ ^ 2)
    {g : (ι → ℝ) → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ x ∈ P, 0 ≤ g x) (hg_pos : 0 < g xStar) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      |Real.log (∫ x in P, Real.exp ((n : ℝ) * f x) * g x) -
        ((n : ℝ) * f xStar - ((Fintype.card ι : ℝ) / 2) * Real.log (n : ℝ))| ≤ C := by
  have hb : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  obtain ⟨C_low, C_high, _, _, _, hC_low_pos, hC_high_pos, _, _, _, N₁, hbounds⟩ :=
    laplace_quantitative_bounds hP_compact hxStar hf_cont hf_max hf_quad hg_cont hg_nonneg
      hg_pos hb
  have hratio := tendsto_laplace_tail_ratio_zero hP_compact hxStar hf_cont hf_max hf_quad hg_cont
    hg_nonneg hg_pos hb
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hratio.eventually (gt_mem_nhds zero_lt_one))
  let C : ℝ := max (|Real.log C_low|) (|Real.log (2 * C_high)|) + 1
  refine ⟨C, by positivity, max N₁ N₂, fun n hn ↦ ?_⟩
  obtain ⟨h_in_low, h_in_high, _, _, hsplit⟩ := hbounds n (le_trans (le_max_left _ _) hn)
  let L_n : ℝ := (n : ℝ) * f xStar - ((Fintype.card ι : ℝ) / 2) * Real.log (n : ℝ)
  have h_in_pos : 0 < ∫ x in P ∩ Metric.ball xStar ((n : ℝ) ^ (-(1 / 2 : ℝ) + (1 / 4 : ℝ))),
      Real.exp ((n : ℝ) * f x) * g x :=
    lt_of_lt_of_le (mul_pos hC_low_pos (Real.exp_pos _)) h_in_low
  have h_out_le_in : (∫ x in P \ Metric.ball xStar ((n : ℝ) ^ (-(1 / 2 : ℝ) + (1 / 4 : ℝ))),
      Real.exp ((n : ℝ) * f x) * g x) ≤
      ∫ x in P ∩ Metric.ball xStar ((n : ℝ) ^ (-(1 / 2 : ℝ) + (1 / 4 : ℝ))),
        Real.exp ((n : ℝ) * f x) * g x :=
    ((div_lt_one h_in_pos).mp (hN₂ n (le_trans (le_max_right _ _) hn))).le
  have hP_low : C_low * Real.exp L_n ≤ ∫ x in P, Real.exp ((n : ℝ) * f x) * g x := by
    rw [hsplit]
    linarith
  have hP_high : ∫ x in P, Real.exp ((n : ℝ) * f x) * g x ≤ (2 * C_high) * Real.exp L_n := by
    rw [hsplit]
    linarith
  have hlog_low : Real.log C_low + L_n ≤ Real.log (∫ x in P, Real.exp ((n : ℝ) * f x) * g x) := by
    have := Real.log_le_log (mul_pos hC_low_pos (Real.exp_pos _)) hP_low
    rwa [Real.log_mul hC_low_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have hlog_high : Real.log (∫ x in P, Real.exp ((n : ℝ) * f x) * g x) ≤
      Real.log (2 * C_high) + L_n := by
    have := Real.log_le_log (lt_of_lt_of_le (mul_pos hC_low_pos (Real.exp_pos _)) hP_low) hP_high
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at this
  have hb1 : -C ≤ Real.log C_low := by
    dsimp [C]
    linarith [neg_abs_le (Real.log C_low),
      le_max_left (|Real.log C_low|) (|Real.log (2 * C_high)|)]
  have hb2 : Real.log (2 * C_high) ≤ C := by
    dsimp [C]
    linarith [le_abs_self (Real.log (2 * C_high)),
      le_max_right (|Real.log C_low|) (|Real.log (2 * C_high)|)]
  change |Real.log (∫ x in P, Real.exp ((n : ℝ) * f x) * g x) - L_n| ≤ C
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Proposition 3.2 (Euclidean-norm concentration)**: Under the Laplace method hypotheses,
the relative mass of `exp(n f(x)) g(x)` concentrates inside shrinking Euclidean `L²` balls
`‖(WithLp.toLp 2 (x - xStar) : EuclideanSpace ℝ ι)‖ < n ^ (-1/2 + b)` as `n → ∞`. -/
theorem laplace_concentration_euclidean {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} (hP_compact : IsCompact P)
    {xStar : ι → ℝ} (hxStar : xStar ∈ interior P)
    {f : (ι → ℝ) → ℝ} (hf_cont : Continuous f)
    (hf_max : ∀ x ∈ P, x ≠ xStar → f x < f xStar)
    (hf_quad : ∃ m M δ : ℝ, 0 < m ∧ 0 < M ∧ 0 < δ ∧
      Metric.ball xStar δ ⊆ P ∧
      ∀ x ∈ Metric.ball xStar δ,
        f xStar - M * ‖x - xStar‖ ^ 2 ≤ f x ∧ f x ≤ f xStar - m * ‖x - xStar‖ ^ 2)
    {g : (ι → ℝ) → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ x ∈ P, 0 ≤ g x) (hg_pos : 0 < g xStar)
    {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Tendsto (fun n : ℕ ↦
      (∫ x in P ∩
          {x : ι → ℝ | ‖(WithLp.toLp 2 (x - xStar) : EuclideanSpace ℝ ι)‖ <
            (n : ℝ) ^ (-(1 / 2 : ℝ) + b)},
        Real.exp ((n : ℝ) * f x) * g x) /
      (∫ x in P, Real.exp ((n : ℝ) * f x) * g x))
      atTop (nhds 1) := by
  have hb2 : b / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hconc := laplace_concentration hP_compact hxStar hf_cont hf_max hf_quad hg_cont hg_nonneg
    hg_pos hb2
  obtain ⟨C_low, _, _, _, _, hC_low_pos, _, _, _, _, N₀, hbounds⟩ :=
    laplace_quantitative_bounds hP_compact hxStar hf_cont hf_max hf_quad hg_cont hg_nonneg
      hg_pos hb2
  have hnorm_le : ∀ y : ι → ℝ,
      ‖(WithLp.toLp 2 y : EuclideanSpace ℝ ι)‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖y‖ := by
    intro y
    have hsq : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ ι)‖ ^ 2 ≤
        (Real.sqrt (Fintype.card ι : ℝ) * ‖y‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      simpa using sum_sq_le_card_mul_pi_norm_sq y
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
  have hpow_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (b / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith [hb.1] : 0 < b / 2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hpow_atTop.eventually_gt_atTop (Real.sqrt (Fintype.card ι : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hconc tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max 1 (max N₀ N₁))] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hnN₀ : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨h_in_low, _, h_out_nonneg, _, hsplit⟩ := hbounds n hnN₀
    have hden_pos : 0 < ∫ x in P, Real.exp ((n : ℝ) * f x) * g x := by
      rw [hsplit]
      linarith [mul_pos hC_low_pos
        (Real.exp_pos ((n : ℝ) * f xStar - ((Fintype.card ι : ℝ) / 2) * Real.log (n : ℝ)))]
    let r₁ : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ) + b / 2)
    let r₂ : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ) + b)
    let E_n : Set (ι → ℝ) :=
      {x : ι → ℝ | ‖(WithLp.toLp 2 (x - xStar) : EuclideanSpace ℝ ι)‖ < r₂}
    have hr₁_pos : 0 < r₁ := Real.rpow_pos_of_pos hn_pos _
    have hr_mul : (n : ℝ) ^ (b / 2) * r₁ = r₂ := by
      dsimp [r₁, r₂]
      rw [← Real.rpow_add hn_pos]
      congr 1
      ring
    have hsub : P ∩ Metric.ball xStar r₁ ⊆ P ∩ E_n := by
      intro x ⟨hxP, hxball⟩
      refine ⟨hxP, ?_⟩
      change ‖(WithLp.toLp 2 (x - xStar) : EuclideanSpace ℝ ι)‖ < r₂
      have hdist : ‖x - xStar‖ < r₁ := by simpa [dist_eq_norm] using hxball
      have h1 : ‖(WithLp.toLp 2 (x - xStar) : EuclideanSpace ℝ ι)‖ ≤
          Real.sqrt (Fintype.card ι : ℝ) * r₁ :=
        (hnorm_le (x - xStar)).trans
          (mul_le_mul_of_nonneg_left hdist.le (Real.sqrt_nonneg _))
      have h2 : Real.sqrt (Fintype.card ι : ℝ) * r₁ < (n : ℝ) ^ (b / 2) * r₁ :=
        mul_lt_mul_of_pos_right (hN₁ n hnN₁) hr₁_pos
      exact lt_of_le_of_lt h1 (hr_mul ▸ h2)
    have hint_P : IntegrableOn (fun x : ι → ℝ ↦ Real.exp ((n : ℝ) * f x) * g x) P :=
      (Continuous.mul (Real.continuous_exp.comp (continuous_const.mul hf_cont))
        hg_cont).continuousOn.integrableOn_compact hP_compact
    have hnonneg_P : ∀ᵐ x ∂volume.restrict P, 0 ≤ Real.exp ((n : ℝ) * f x) * g x :=
      (ae_restrict_mem hP_compact.measurableSet).mono fun x hx ↦
        mul_nonneg (Real.exp_pos _).le (hg_nonneg x hx)
    have hnonneg_eucl :
        ∀ᵐ x ∂volume.restrict (P ∩ E_n), 0 ≤ Real.exp ((n : ℝ) * f x) * g x :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hnonneg_P
    have hnum_le :
        ∫ x in P ∩ Metric.ball xStar r₁, Real.exp ((n : ℝ) * f x) * g x ≤
          ∫ x in P ∩ E_n, Real.exp ((n : ℝ) * f x) * g x :=
      setIntegral_mono_set (hint_P.mono_set Set.inter_subset_left) hnonneg_eucl
        (Filter.Eventually.of_forall fun _ hx ↦ hsub hx)
    exact div_le_div_of_nonneg_right hnum_le hden_pos.le
  · filter_upwards [Filter.eventually_ge_atTop N₀] with n hnN₀
    obtain ⟨h_in_low, _, h_out_nonneg, _, hsplit⟩ := hbounds n hnN₀
    have hden_pos : 0 < ∫ x in P, Real.exp ((n : ℝ) * f x) * g x := by
      rw [hsplit]
      linarith [mul_pos hC_low_pos
        (Real.exp_pos ((n : ℝ) * f xStar - ((Fintype.card ι : ℝ) / 2) * Real.log (n : ℝ)))]
    let E_n : Set (ι → ℝ) :=
      {x : ι → ℝ | ‖(WithLp.toLp 2 (x - xStar) : EuclideanSpace ℝ ι)‖ <
        (n : ℝ) ^ (-(1 / 2 : ℝ) + b)}
    have hint_P : IntegrableOn (fun x : ι → ℝ ↦ Real.exp ((n : ℝ) * f x) * g x) P :=
      (Continuous.mul (Real.continuous_exp.comp (continuous_const.mul hf_cont))
        hg_cont).continuousOn.integrableOn_compact hP_compact
    have hnonneg_P : ∀ᵐ x ∂volume.restrict P, 0 ≤ Real.exp ((n : ℝ) * f x) * g x :=
      (ae_restrict_mem hP_compact.measurableSet).mono fun x hx ↦
        mul_nonneg (Real.exp_pos _).le (hg_nonneg x hx)
    have hnum_le : ∫ x in P ∩ E_n, Real.exp ((n : ℝ) * f x) * g x ≤
        ∫ x in P, Real.exp ((n : ℝ) * f x) * g x :=
      setIntegral_mono_set hint_P hnonneg_P (Filter.Eventually.of_forall fun _ hx ↦ hx.1)
    exact (div_le_one hden_pos).mpr hnum_le

/-- Strict concavity of `x ↦ -(x 0) ^ 4` on `Fin 1 → ℝ`. -/
private theorem strictConcaveOn_neg_fourth_pow :
    StrictConcaveOn ℝ Set.univ (fun x : Fin 1 → ℝ ↦ -(x 0) ^ 4) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have huv : x 0 ≠ y 0 := fun h ↦ hxy (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h)
  let u : ℝ := x 0
  let v : ℝ := y 0
  have hsq1 : (a * u + b * v) ^ 2 + a * b * (u - v) ^ 2 = a * u ^ 2 + b * v ^ 2 := by
    have h1 : (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 =
        a * b * (u - v) ^ 2 := by ring
    rw [hab, one_mul] at h1
    linarith
  have hdiff : 0 < a * b * (u - v) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv))
  have hlt2 : (a * u + b * v) ^ 2 < a * u ^ 2 + b * v ^ 2 := by linarith
  have hsq2 : (a * u ^ 2 + b * v ^ 2) ^ 2 + a * b * (u ^ 2 - v ^ 2) ^ 2 =
      a * u ^ 4 + b * v ^ 4 := by
    have h2 : (a + b) * (a * u ^ 4 + b * v ^ 4) - (a * u ^ 2 + b * v ^ 2) ^ 2 =
        a * b * (u ^ 2 - v ^ 2) ^ 2 := by ring
    rw [hab, one_mul] at h2
    linarith
  have hle4 : (a * u ^ 2 + b * v ^ 2) ^ 2 ≤ a * u ^ 4 + b * v ^ 4 := by
    have hnn : 0 ≤ a * b * (u ^ 2 - v ^ 2) ^ 2 := by positivity
    linarith
  have hlt4 : (a * u + b * v) ^ 4 < (a * u ^ 2 + b * v ^ 2) ^ 2 := by
    have hnonneg : 0 ≤ (a * u + b * v) ^ 2 := sq_nonneg _
    nlinarith
  have hcomb : (a * u + b * v) ^ 4 < a * u ^ 4 + b * v ^ 4 := lt_of_lt_of_le hlt4 hle4
  dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- Positivity of `∫ u in Set.Icc (-1 : ℝ) 1, Real.exp (-u ^ 4)`. -/
private theorem integral_Icc_exp_neg_fourth_pos :
    0 < ∫ u in Set.Icc (-1 : ℝ) 1, Real.exp (-u ^ 4) := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u ^ 4)).continuousOn.integrableOn_Icc)]
  have hsupp : Function.support (fun u : ℝ ↦ Real.exp (-u ^ 4)) ∩ Set.Icc (-1 : ℝ) 1 =
      Set.Icc (-1 : ℝ) 1 := by
    ext u
    simp [(Real.exp_pos _).ne']
  rw [hsupp, Real.volume_Icc]
  norm_num

/-- **Counterexample to un-repaired Proposition 3.2 (`main.tex:326-340, 454`)**:
without a local two-sided quadratic curvature bound around `xStar`, smoothness (`C^∞`) and strict
concavity alone do not yield the Laplace method asymptotics. On `Fin 1`, `P = [-1, 1]`,
`xStar = 0`, `f x = -(x 0) ^ 4`, `g = 1`, all literal hypotheses of Proposition 3.2 hold while
both `\label{eqn: prop concentration WTS 2}` and `\label{eqn: prop concentration WTS 1}` (at
`b = 1/8`) fail. -/
theorem not_laplace_method_without_strongConcavity :
    let P : Set (Fin 1 → ℝ) := Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1
    let xStar : Fin 1 → ℝ := 0
    let f : (Fin 1 → ℝ) → ℝ := fun x ↦ -(x 0) ^ 4
    let g : (Fin 1 → ℝ) → ℝ := fun _ ↦ (1 : ℝ)
    IsCompact P ∧ xStar ∈ interior P ∧
      ContDiff ℝ ∞ f ∧ StrictConcaveOn ℝ Set.univ f ∧
      (∀ x ∈ P, x ≠ xStar → f x < f xStar) ∧
      ContDiff ℝ ∞ g ∧ (∀ x ∈ P, 0 ≤ g x) ∧ 0 < g xStar ∧
      (¬ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        |Real.log (∫ x in P, Real.exp ((n : ℝ) * f x) * g x) -
          ((n : ℝ) * f xStar - ((Fintype.card (Fin 1) : ℝ) / 2) * Real.log (n : ℝ))| ≤ C) ∧
      (¬ Tendsto (fun n : ℕ ↦
        (∫ x in P ∩ Metric.ball xStar ((n : ℝ) ^ (-(1 / 2 : ℝ) + (1 / 8 : ℝ))),
          Real.exp ((n : ℝ) * f x) * g x) /
        (∫ x in P, Real.exp ((n : ℝ) * f x) * g x)) atTop (nhds 1)) := by
  intro P xStar f g
  have hP_compact : IsCompact P := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hxStar_int : xStar ∈ interior P := by
    have hball_sub : Metric.ball xStar 1 ⊆ P := by
      intro x hx i _
      have hi : |x i| ≤ ‖x - xStar‖ := by simpa [xStar] using norm_le_pi_norm x i
      have hnorm : ‖x - xStar‖ < 1 := by simpa [dist_eq_norm] using hx
      have habs : |x i| ≤ 1 := (hi.trans hnorm.le)
      exact abs_le.mp habs
    exact (interior_maximal hball_sub Metric.isOpen_ball) (Metric.mem_ball_self zero_lt_one)
  have hf_smooth : ContDiff ℝ ∞ f := ((contDiff_pi.mp contDiff_id (0 : Fin 1)).pow 4).neg
  have hf_strict : StrictConcaveOn ℝ Set.univ f := strictConcaveOn_neg_fourth_pow
  have hf_max : ∀ x ∈ P, x ≠ xStar → f x < f xStar := by
    intro x _ hxne
    have hx0 : x 0 ≠ 0 := fun h ↦
      hxne (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h)
    have hpos : 0 < (x 0) ^ 4 := by
      have hsq : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx0
      have h4 : (x 0) ^ 4 = ((x 0) ^ 2) ^ 2 := by ring
      rw [h4]
      exact sq_pos_of_ne_zero hsq.ne'
    dsimp [f, xStar]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero]
    linarith
  have hg_smooth : ContDiff ℝ ∞ g := contDiff_const
  have hg_nonneg : ∀ x ∈ P, 0 ≤ g x := fun _ _ ↦ zero_le_one
  have hg_pos : 0 < g xStar := zero_lt_one
  let c : ℝ := ∫ u in Set.Icc (-1 : ℝ) 1, Real.exp (-u ^ 4)
  have hc_pos : 0 < c := integral_Icc_exp_neg_fourth_pos
  have hP_pre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc (-1 : ℝ) 1 = P := by
    ext x
    have hzero : (default : Fin 1) = 0 := rfl
    simp only [Set.mem_preimage, MeasurableEquiv.funUnique_apply, hzero, Set.mem_Icc, P,
      Set.mem_univ_pi, Fin.forall_fin_one]
  have hI_eq : ∀ n : ℕ,
      (∫ x in P, Real.exp ((n : ℝ) * f x) * g x) =
        ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-(n : ℝ) * t ^ 4) := by
    intro n
    have hmp := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.measurableEmbedding _)
      (fun t : ℝ ↦ Real.exp (-(n : ℝ) * t ^ 4)) (Set.Icc (-1 : ℝ) 1)
    rw [hP_pre] at hmp
    rw [← hmp]
    refine setIntegral_congr_fun hP_compact.measurableSet fun x _ ↦ ?_
    have hzero : (default : Fin 1) = 0 := rfl
    dsimp [f, g]
    rw [MeasurableEquiv.funUnique_apply, hzero, mul_one]
    congr 1
    ring
  have hI_low : ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      ∫ x in P, Real.exp ((n : ℝ) * f x) * g x := by
    intro n hn1
    rw [hI_eq n]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let s : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
    have hs_pos : 0 < s := Real.rpow_pos_of_pos hn_pos _
    have hs_ge_one : 1 ≤ s := Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
    have hs_pow : s ^ 4 = (n : ℝ) := by
      dsimp [s]
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hn_pos.le]
      norm_num
    have hchg := MeasureTheory.Measure.integral_comp_mul_left
      (fun u : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator (fun z ↦ Real.exp (-z ^ 4)) u) s
    rw [abs_of_pos (inv_pos.mpr hs_pos), smul_eq_mul,
      integral_indicator measurableSet_Icc] at hchg
    have hs_inv : s⁻¹ = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      dsimp [s]
      rw [Real.rpow_neg hn_pos.le]
    have hmono :
        ∫ t : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun z ↦ Real.exp (-z ^ 4)) (s * t) ≤
          ∫ t : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun z ↦ Real.exp (-(n : ℝ) * z ^ 4)) t := by
      refine integral_mono ?_ ?_ fun t ↦ ?_
      · exact ((by fun_prop : Continuous fun z : ℝ ↦
          Real.exp (-z ^ 4)).continuousOn.integrableOn_Icc.integrable_indicator
            measurableSet_Icc).comp_mul_left' hs_pos.ne'
      · exact (by fun_prop : Continuous fun z : ℝ ↦
          Real.exp (-(n : ℝ) * z ^ 4)).continuousOn.integrableOn_Icc.integrable_indicator
            measurableSet_Icc
      · by_cases hst : s * t ∈ Set.Icc (-1 : ℝ) 1
        · have ht : t ∈ Set.Icc (-1 : ℝ) 1 := by
            refine ⟨?_, ?_⟩
            · by_contra hlt
              push Not at hlt
              have hbad : s * t ≤ 1 * t := mul_le_mul_of_nonpos_right hs_ge_one (by linarith)
              linarith [hst.1]
            · by_contra hgt
              push Not at hgt
              have hbad : 1 * t ≤ s * t := mul_le_mul_of_nonneg_right hs_ge_one (by linarith)
              linarith [hst.2]
          simp only [Set.indicator_of_mem hst, Set.indicator_of_mem ht]
          have hexp_eq : -(s * t) ^ 4 = -(n : ℝ) * t ^ 4 := by
            calc
              -(s * t) ^ 4 = -(s ^ 4 * t ^ 4) := by ring
              _ = -(n : ℝ) * t ^ 4 := by rw [hs_pow]; ring
          rw [hexp_eq]
        · rw [Set.indicator_of_notMem hst]
          exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) t
    rw [hchg, hs_inv, mul_comm, integral_indicator measurableSet_Icc] at hmono
    exact hmono
  have hnot_wts2 : ¬ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      |Real.log (∫ x in P, Real.exp ((n : ℝ) * f x) * g x) -
        ((n : ℝ) * f xStar - ((Fintype.card (Fin 1) : ℝ) / 2) * Real.log (n : ℝ))| ≤ C := by
    rintro ⟨C, N₀, hbound⟩
    have hlim : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * Real.log (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlim.eventually_gt_atTop (C - Real.log c))
    let n : ℕ := max 1 (max N₀ N₁)
    have hn1 : 1 ≤ n := le_max_left _ _
    have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
    have hnN₁ : N₁ ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_le : Real.log c - (1 / 4 : ℝ) * Real.log (n : ℝ) ≤
        Real.log (∫ x in P, Real.exp ((n : ℝ) * f x) * g x) := by
      have h1 := Real.log_le_log (mul_pos hc_pos (Real.rpow_pos_of_pos hn_pos _)) (hI_low n hn1)
      rw [Real.log_mul hc_pos.ne' (Real.rpow_pos_of_pos hn_pos _).ne',
        Real.log_rpow hn_pos] at h1
      linarith
    have hub := (abs_le.mp (hbound n hnN₀)).2
    have hfxStar : f xStar = 0 := by simp [f, xStar]
    have hcard : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
    rw [hfxStar, hcard] at hub
    have hlt := hN₁ n hnN₁
    simp only [g, mul_one] at hlog_le
    norm_num at hub
    linarith
  have hnot_wts1 : ¬ Tendsto (fun n : ℕ ↦
      (∫ x in P ∩ Metric.ball xStar ((n : ℝ) ^ (-(1 / 2 : ℝ) + (1 / 8 : ℝ))),
        Real.exp ((n : ℝ) * f x) * g x) /
      (∫ x in P, Real.exp ((n : ℝ) * f x) * g x)) atTop (nhds 1) := by
    intro hlim
    have hzero : Tendsto (fun n : ℕ ↦
        (∫ x in P ∩ Metric.ball xStar ((n : ℝ) ^ (-(1 / 2 : ℝ) + (1 / 8 : ℝ))),
          Real.exp ((n : ℝ) * f x) * g x) /
        (∫ x in P, Real.exp ((n : ℝ) * f x) * g x)) atTop (nhds 0) := by
      have hub : Tendsto (fun n : ℕ ↦ (2 / c) * (n : ℝ) ^ (-(1 / 8 : ℝ))) atTop (nhds 0) := by
        have h1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
          tendsto_natCast_atTop_atTop).const_mul (2 / c)
        simpa using h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn1
        have hnum_nn : 0 ≤ ∫ x in P ∩ Metric.ball xStar ((n : ℝ) ^ (-(1 / 2 : ℝ) + (1 / 8 : ℝ))),
            Real.exp ((n : ℝ) * f x) * g x :=
          setIntegral_nonneg (hP_compact.measurableSet.inter measurableSet_ball)
            fun _ _ ↦ mul_nonneg (Real.exp_pos _).le zero_le_one
        have hden_pos : 0 < ∫ x in P, Real.exp ((n : ℝ) * f x) * g x :=
          lt_of_lt_of_le
            (mul_pos hc_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _))
            (hI_low n hn1)
        exact div_nonneg hnum_nn hden_pos.le
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        let r : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ) + (1 / 8 : ℝ))
        have hr_pos : 0 < r := Real.rpow_pos_of_pos hn_pos _
        have hvol_ball : volume (Metric.ball xStar r) = ENNReal.ofReal (2 * r) := by
          simpa using Real.volume_pi_ball xStar hr_pos
        have hvol_lt : volume (P ∩ Metric.ball xStar r) < ⊤ :=
          lt_of_le_of_lt (measure_mono Set.inter_subset_right)
            (hvol_ball ▸ ENNReal.ofReal_lt_top)
        have hcont_int : Continuous fun x : Fin 1 → ℝ ↦ Real.exp ((n : ℝ) * f x) * g x :=
          (Real.continuous_exp.comp
            (continuous_const.mul (((continuous_apply 0).pow 4).neg))).mul continuous_const
        have hnum_le_one :
            ∫ x in P ∩ Metric.ball xStar r, Real.exp ((n : ℝ) * f x) * g x ≤
              ∫ _ in P ∩ Metric.ball xStar r, (1 : ℝ) := by
          refine setIntegral_mono_on
            ((hcont_int.continuousOn.integrableOn_compact hP_compact).mono_set
              Set.inter_subset_left)
            (integrableOn_const (hs := hvol_lt.ne))
            (hP_compact.measurableSet.inter measurableSet_ball) fun x _ ↦ ?_
          dsimp [f, g]
          have hnonpos : (n : ℝ) * -(x 0) ^ 4 ≤ 0 := by
            have h4 : 0 ≤ (x 0) ^ 4 := by
              have hsq4 : (x 0) ^ 4 = ((x 0) ^ 2) ^ 2 := by ring
              rw [hsq4]
              exact sq_nonneg _
            nlinarith [hn_pos.le]
          rw [mul_one, Real.exp_le_one_iff]
          exact hnonpos
        have hnum_le :
            ∫ x in P ∩ Metric.ball xStar r, Real.exp ((n : ℝ) * f x) * g x ≤ 2 * r := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one] at hnum_le_one
          have hvol_le : (volume (P ∩ Metric.ball xStar r)).toReal ≤ 2 * r := by
            have h1 := ENNReal.toReal_mono (hvol_ball ▸ ENNReal.ofReal_lt_top).ne
              (measure_mono (Set.inter_subset_right :
                P ∩ Metric.ball xStar r ⊆ Metric.ball xStar r))
            rwa [hvol_ball, ENNReal.toReal_ofReal (by positivity)] at h1
          exact hnum_le_one.trans hvol_le
        have hden_low : c * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤
            ∫ x in P, Real.exp ((n : ℝ) * f x) * g x := hI_low n hn1
        have hden_pos : 0 < c * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
          mul_pos hc_pos (Real.rpow_pos_of_pos hn_pos _)
        have hdiv := div_le_div₀ (by positivity) hnum_le hden_pos hden_low
        refine hdiv.trans_eq ?_
        have hrpow_eq : r / (n : ℝ) ^ (-(1 / 4 : ℝ)) = (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
          dsimp [r]
          rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
          congr 1
          ring
        calc
          2 * r / (c * (n : ℝ) ^ (-(1 / 4 : ℝ))) = (2 / c) * (r / (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
            ring
          _ = (2 / c) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [hrpow_eq]
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hzero hlim
    norm_num at h01
  exact ⟨hP_compact, hxStar_int, hf_smooth, hf_strict, hf_max, hg_smooth, hg_nonneg, hg_pos,
    hnot_wts2, hnot_wts1⟩

end Papers.arxiv_2506_02220

end
