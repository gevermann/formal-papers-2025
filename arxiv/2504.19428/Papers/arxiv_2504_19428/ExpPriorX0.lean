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

public import Papers.arxiv_2504_19428.ImproperX0Prior
public import Papers.arxiv_2504_19428.InfT1Limit

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exponential Prior on Initial Population $X(0)$ and Nonnegative-Drift Equivalence

Formalizes the alternative small-rate exponential prior $f_{X(0)}(x_0) = \epsilon e^{-\epsilon x_0}$
($\epsilon > 0$) on the initial population $X(0)$, its Bayes posterior density given $X(t) = x > 0$
and $\epsilon \to 0^+$ convergence to `unifX0PosteriorDensity`, and the nonnegative-drift
($\alpha \ge 0$) equivalence with the single-founder $T_1 \to \infty$ past population and ancestor
distributions in Burden and Griffiths, *The Feller diffusion conditioned on a single ancestral
founder* (`arXiv:2504.19428`), proved under standard Lean axioms in `Papers.«arxiv-2504.19428»`.

## Main declarations

* Exponential prior on $X(0)$ and Bayes posterior:
  `Papers.«arxiv-2504.19428».expPriorDensity`,
  `Papers.«arxiv-2504.19428».integral_expPriorDensity_eq_one`,
  `Papers.«arxiv-2504.19428».unifX0ExpCutoffPosterior`,
  `Papers.«arxiv-2504.19428».integral_fellerRegularDensity_mul_exp_pos`,
  `Papers.«arxiv-2504.19428».unifX0ExpCutoffPosterior_eq_prior_weighted`,
  `Papers.«arxiv-2504.19428».integral_unifX0ExpCutoffPosterior_eq_one`,
  `Papers.«arxiv-2504.19428».tendsto_unifX0ExpCutoffPosterior`.
* Nonnegative-drift equivalence with single-founder $T_1 \to \infty$ distributions:
  `Papers.«arxiv-2504.19428».unifX0PosteriorDensity_eq_infT1PastPopnDensity`,
  `Papers.«arxiv-2504.19428».unifX0AncestorProb_eq_infT1AncestorProb`,
  `Papers.«arxiv-2504.19428».singleFounderPastPopnDensity_eq_unifX0ExpCutoffPosterior`.

## Source correspondence

* Section 6 (`\label{sec:improperUnifX0}`):
  - Alternative exponential prior (`\label{uniformPosteriorX0Alt}`):
    `expPriorDensity`, `integral_expPriorDensity_eq_one`, `unifX0ExpCutoffPosterior`,
    `integral_fellerRegularDensity_mul_exp_pos`, `unifX0ExpCutoffPosterior_eq_prior_weighted`,
    `integral_unifX0ExpCutoffPosterior_eq_one`, `tendsto_unifX0ExpCutoffPosterior`.
  - Supercritical / nonnegative-drift connection to Section 4 (`\label{theorem:infT1Distribs}`,
    `\label{pastDensity}`, `\label{numberOfAncestors}`, `\label{expFromSingleAncestor}`):
    `unifX0PosteriorDensity_eq_infT1PastPopnDensity`,
    `unifX0AncestorProb_eq_infT1AncestorProb`,
    `singleFounderPastPopnDensity_eq_unifX0ExpCutoffPosterior`.

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Nat NNReal

namespace Papers.arxiv_2504_19428

/-! ### Exponential Prior on $X(0)$ and Small-Rate Posterior Limit -/

/-- Exponential prior density $f_{X(0)}(x_0) = \epsilon e^{-\epsilon x_0}$ supported on
$x_0 > 0$. -/
def expPriorDensity (ε x₀ : ℝ) : ℝ :=
  if 0 < x₀ then ε * Real.exp (-ε * x₀) else 0

/-- Definitional unfolding of `expPriorDensity`. -/
theorem expPriorDensity_def (ε x₀ : ℝ) :
    expPriorDensity ε x₀ = if 0 < x₀ then ε * Real.exp (-ε * x₀) else 0 :=
  (rfl)

@[simp, grind =]
theorem expPriorDensity_of_pos (ε : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    expPriorDensity ε x₀ = ε * Real.exp (-ε * x₀) := by
  simp [expPriorDensity_def, hx₀]

/-- `expPriorDensity` vanishes on $x_0 \le 0$. -/
theorem expPriorDensity_of_nonpos (ε : ℝ) {x₀ : ℝ} (hx₀ : x₀ ≤ 0) :
    expPriorDensity ε x₀ = 0 := by
  simp [expPriorDensity_def, not_lt.mpr hx₀]

/-- Nonnegativity of `expPriorDensity` for $\epsilon \ge 0$. -/
theorem expPriorDensity_nonneg {ε : ℝ} (hε : 0 ≤ ε) (x₀ : ℝ) :
    0 ≤ expPriorDensity ε x₀ := by
  rw [expPriorDensity_def]
  split_ifs
  · exact mul_nonneg hε (Real.exp_pos _).le
  · exact le_rfl

/-- Unit normalization of `expPriorDensity` on $(0, \infty)$ for $\epsilon > 0$. -/
theorem integral_expPriorDensity_eq_one {ε : ℝ} (hε : 0 < ε) :
    ∫ x₀ in Set.Ioi (0 : ℝ), expPriorDensity ε x₀ = 1 := by
  have heq : Set.EqOn (expPriorDensity ε) (fun x₀ ↦ ε * (x₀ ^ 0 * Real.exp (-(ε * x₀))))
      (Set.Ioi 0) := fun x₀ hx₀ ↦ by
    dsimp only
    rw [expPriorDensity_of_pos ε hx₀, pow_zero, one_mul, neg_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_pow_mul_exp_neg_Ioi 0 hε, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
    mul_one_div_cancel hε.ne']

/-- Posterior density of $X(0)$ given $X(t) = x > 0$ under an exponential prior
$f_{X(0)}(x_0) = \epsilon e^{-\epsilon x_0}$ ($\epsilon > 0$):
$$f_{X(0) \mid X(t) = x}^{(\epsilon)}(x_0) =
\frac{f(x_0, x; t) e^{-\epsilon x_0}}{\int_0^\infty f(\xi, x; t) e^{-\epsilon \xi}\,d\xi},
\qquad x_0 > 0.$$ -/
def unifX0ExpCutoffPosterior (α ε x t x₀ : ℝ) : ℝ :=
  if 0 < x₀ then
    (fellerRegularDensity α x₀ x t * Real.exp (-ε * x₀)) /
      ∫ ξ in Set.Ioi (0 : ℝ), fellerRegularDensity α ξ x t * Real.exp (-ε * ξ)
  else 0

/-- Definitional unfolding of `unifX0ExpCutoffPosterior`. -/
theorem unifX0ExpCutoffPosterior_def (α ε x t x₀ : ℝ) :
    unifX0ExpCutoffPosterior α ε x t x₀ =
      if 0 < x₀ then
        (fellerRegularDensity α x₀ x t * Real.exp (-ε * x₀)) /
          ∫ ξ in Set.Ioi (0 : ℝ), fellerRegularDensity α ξ x t * Real.exp (-ε * ξ)
      else 0 :=
  (rfl)

@[simp, grind =]
theorem unifX0ExpCutoffPosterior_of_pos (α ε x t : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    unifX0ExpCutoffPosterior α ε x t x₀ =
      (fellerRegularDensity α x₀ x t * Real.exp (-ε * x₀)) /
        ∫ ξ in Set.Ioi (0 : ℝ), fellerRegularDensity α ξ x t * Real.exp (-ε * ξ) := by
  simp [unifX0ExpCutoffPosterior_def, hx₀]

/-- `unifX0ExpCutoffPosterior` vanishes on $x_0 \le 0$. -/
theorem unifX0ExpCutoffPosterior_of_nonpos (α ε x t : ℝ) {x₀ : ℝ} (hx₀ : x₀ ≤ 0) :
    unifX0ExpCutoffPosterior α ε x t x₀ = 0 := by
  simp [unifX0ExpCutoffPosterior_def, not_lt.mpr hx₀]

/-- Nonnegativity of `unifX0ExpCutoffPosterior` for $t > 0$. -/
theorem unifX0ExpCutoffPosterior_nonneg (α ε x : ℝ) {t : ℝ} (ht : 0 < t) (x₀ : ℝ) :
    0 ≤ unifX0ExpCutoffPosterior α ε x t x₀ := by
  rw [unifX0ExpCutoffPosterior_def]
  split_ifs with hx₀
  · refine div_nonneg (mul_nonneg (fellerRegularDensity_nonneg α hx₀.le x ht) (Real.exp_pos _).le)
      ?_
    exact setIntegral_nonneg measurableSet_Ioi fun ξ hξ ↦
      mul_nonneg (fellerRegularDensity_nonneg α hξ.le x ht) (Real.exp_pos _).le
  · exact le_rfl

private lemma integrableOn_fellerRegularDensity_mul_exp (α : ℝ) {ε x t : ℝ} (hε : 0 ≤ ε)
    (hx : 0 < x) (ht : 0 < t) :
    IntegrableOn (fun ξ ↦ fellerRegularDensity α ξ x t * Real.exp (-ε * ξ)) (Set.Ioi 0) := by
  have hint := integrableOn_fellerRegularDensity_x0_Ioi α hx ht
  have hmeas : AEStronglyMeasurable (fun ξ ↦ fellerRegularDensity α ξ x t * Real.exp (-ε * ξ))
      (volume.restrict (Set.Ioi 0)) :=
    (((measurable_fellerRegularDensity_joint α t).comp (measurable_id.prodMk measurable_const)).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  have hnn := fellerRegularDensity_nonneg α (Set.mem_Ioi.mp hξ).le x ht
  have hexp_le : Real.exp (-ε * ξ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hξ])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right hnn hexp_le

/-- Strict positivity of the normalizing integral
$\int_0^\infty f(\xi, x; t) e^{-\epsilon \xi}\,d\xi$ for $\epsilon \ge 0$, $x > 0$, and
$t > 0$. -/
theorem integral_fellerRegularDensity_mul_exp_pos (α : ℝ) {ε x t : ℝ} (hε : 0 ≤ ε)
    (hx : 0 < x) (ht : 0 < t) :
    0 < ∫ ξ in Set.Ioi (0 : ℝ), fellerRegularDensity α ξ x t * Real.exp (-ε * ξ) := by
  have hint := integrableOn_fellerRegularDensity_mul_exp α hε hx ht
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ ↦
      mul_nonneg (fellerRegularDensity_nonneg α hξ.le x ht) (Real.exp_pos _).le) hint]
  have hsub : Set.Ioi 0 ⊆
      Function.support (fun ξ ↦ fellerRegularDensity α ξ x t * Real.exp (-ε * ξ)) := fun ξ hξ ↦
    (mul_pos (fellerRegularDensity_pos α hξ hx ht) (Real.exp_pos _)).ne'
  have htop : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Ioi 0) = ⊤ := by
    rw [Measure.restrict_apply measurableSet_Ioi, Set.inter_self, Real.volume_Ioi]
  exact lt_of_lt_of_le (by rw [htop]; exact ENNReal.zero_lt_top) (measure_mono hsub)

/-- Bayes-ratio equivalence of `unifX0ExpCutoffPosterior` with the posterior density formed from
`fellerRegularDensity` and `expPriorDensity ε` for $\epsilon > 0$, $x > 0$, $t > 0$, and
$x_0 > 0$. -/
theorem unifX0ExpCutoffPosterior_eq_prior_weighted (α : ℝ) {ε x t x₀ : ℝ} (hε : 0 < ε)
    (hx : 0 < x) (ht : 0 < t) (hx₀ : 0 < x₀) :
    (fellerRegularDensity α x₀ x t * expPriorDensity ε x₀) /
        ∫ ξ in Set.Ioi (0 : ℝ), fellerRegularDensity α ξ x t * expPriorDensity ε ξ =
      unifX0ExpCutoffPosterior α ε x t x₀ := by
  have hpos := integral_fellerRegularDensity_mul_exp_pos α hε.le hx ht
  have heq : Set.EqOn (fun ξ ↦ fellerRegularDensity α ξ x t * expPriorDensity ε ξ)
      (fun ξ ↦ ε * (fellerRegularDensity α ξ x t * Real.exp (-ε * ξ))) (Set.Ioi 0) :=
    fun ξ hξ ↦ by dsimp only; rw [expPriorDensity_of_pos ε hξ]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    expPriorDensity_of_pos ε hx₀, unifX0ExpCutoffPosterior_of_pos α ε x t hx₀,
    div_eq_div_iff (mul_ne_zero hε.ne' hpos.ne') hpos.ne']
  ring

/-- Unit normalization of `unifX0ExpCutoffPosterior` on $(0, \infty)$ for $\epsilon \ge 0$,
$x > 0$, and $t > 0$. -/
theorem integral_unifX0ExpCutoffPosterior_eq_one (α : ℝ) {ε x t : ℝ} (hε : 0 ≤ ε) (hx : 0 < x)
    (ht : 0 < t) :
    ∫ x₀ in Set.Ioi (0 : ℝ), unifX0ExpCutoffPosterior α ε x t x₀ = 1 := by
  have hpos := integral_fellerRegularDensity_mul_exp_pos α hε hx ht
  have heq : Set.EqOn (unifX0ExpCutoffPosterior α ε x t)
      (fun x₀ ↦ (fellerRegularDensity α x₀ x t * Real.exp (-ε * x₀)) /
        ∫ ξ in Set.Ioi (0 : ℝ), fellerRegularDensity α ξ x t * Real.exp (-ε * ξ))
      (Set.Ioi 0) :=
    fun x₀ hx₀ ↦ unifX0ExpCutoffPosterior_of_pos α ε x t hx₀
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_div, div_self hpos.ne']

/-- Small-rate exponential-prior limit of the posterior density of $X(0)$: for all
$\alpha \in \mathbb{R}$ and $x, t, x_0 > 0$,
$$\lim_{\epsilon \to 0^+}
\frac{f(x_0, x; t) e^{-\epsilon x_0}}{\int_0^\infty f(\xi, x; t) e^{-\epsilon \xi}\,d\xi} =
e^{\alpha t} f(x_0, x; t).$$ -/
theorem tendsto_unifX0ExpCutoffPosterior (α : ℝ) {x t x₀ : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hx₀ : 0 < x₀) :
    Tendsto (fun ε ↦ unifX0ExpCutoffPosterior α ε x t x₀) (𝓝[>] 0)
      (𝓝 (unifX0PosteriorDensity α x t x₀)) := by
  have hdom := integrableOn_fellerRegularDensity_x0_Ioi α hx ht
  have hnum_tend : Tendsto (fun ε ↦ fellerRegularDensity α x₀ x t * Real.exp (-ε * x₀))
      (𝓝[>] 0) (𝓝 (fellerRegularDensity α x₀ x t)) := by
    have hc : Continuous (fun ε : ℝ ↦ fellerRegularDensity α x₀ x t * Real.exp (-ε * x₀)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden_tend :
      Tendsto (fun ε ↦ ∫ ξ in Set.Ioi (0 : ℝ), fellerRegularDensity α ξ x t * Real.exp (-ε * ξ))
        (𝓝[>] 0) (𝓝 (Real.exp (-α * t))) := by
    rw [← integral_fellerRegularDensity_x0_Ioi α hx ht]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ ↦ fellerRegularDensity α ξ x t) ?_ ?_ hdom ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact (((measurable_fellerRegularDensity_joint α t).comp
        (measurable_id.prodMk measurable_const)).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      have hnn := fellerRegularDensity_nonneg α (Set.mem_Ioi.mp hξ).le x ht
      have hexp_le : Real.exp (-ε * ξ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hξ])
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right hnn hexp_le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ _
      have hc : Continuous (fun ε : ℝ ↦ fellerRegularDensity α ξ x t * Real.exp (-ε * ξ)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hquot := hnum_tend.div hden_tend (Real.exp_pos (-α * t)).ne'
  have hval : fellerRegularDensity α x₀ x t / Real.exp (-α * t) =
      unifX0PosteriorDensity α x t x₀ := by
    rw [unifX0PosteriorDensity_of_pos α x t hx₀, neg_mul, Real.exp_neg, div_inv_eq_mul, mul_comm]
  rw [hval] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  exact (unifX0ExpCutoffPosterior_of_pos α ε x t hx₀).symm

/-! ### Nonnegative-Drift Equivalence with the $T_1 \to \infty$ Limit -/

/-- For nonnegative drift $\alpha \ge 0$, `unifX0PosteriorDensity α x s z` coincides identically
with `infT1PastPopnDensity α x s z`. -/
theorem unifX0PosteriorDensity_eq_infT1PastPopnDensity {α : ℝ} (hα : 0 ≤ α) (x s z : ℝ) :
    unifX0PosteriorDensity α x s z = infT1PastPopnDensity α x s z := by
  rw [unifX0PosteriorDensity_def, infT1PastPopnDensity_def, abs_of_nonneg hα]

/-- For nonnegative drift $\alpha \ge 0$, `unifX0AncestorProb α x s k` coincides identically with
`infT1AncestorProb α x s k`. -/
theorem unifX0AncestorProb_eq_infT1AncestorProb {α : ℝ} (hα : 0 ≤ α) (x s : ℝ) (k : ℕ) :
    unifX0AncestorProb α x s k = infT1AncestorProb α x s k := by
  rw [unifX0AncestorProb_def, infT1AncestorProb_def, abs_of_nonneg hα]

/-- Exponential-prior representation of the single-founder intermediate population density: for
$\alpha \ge 0$, $x > 0$, $0 < s < t$, and $z > 0$, `singleFounderPastPopnDensity` at time $t - s$
equals `unifX0ExpCutoffPosterior α (fellerBeta α (t - s))⁻¹ x s z`, whose $t \to \infty$ limit
($\epsilon = \beta(t - s; \alpha)^{-1} \to 0^+$) yields `infT1PastPopnDensity`. -/
theorem singleFounderPastPopnDensity_eq_unifX0ExpCutoffPosterior {α : ℝ} (hα : 0 ≤ α)
    {x s t z : ℝ} (hx : 0 < x) (hs : 0 < s) (hst : s < t) (hz : 0 < z) :
    singleFounderPastPopnDensity α t x s z =
      unifX0ExpCutoffPosterior α (fellerBeta α (t - s))⁻¹ x s z := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hβts := fellerBeta_pos α hts
  let C : ℝ := (fellerMu α (t - s) / fellerBeta α (t - s)) * (fellerBeta α t / fellerMu α t) *
    Real.exp (x / fellerBeta α t)
  have hrel : ∀ ξ : ℝ, 0 < ξ →
      singleFounderPastPopnDensity α t x s ξ =
        C * (fellerRegularDensity α ξ x s * Real.exp (-(fellerBeta α (t - s))⁻¹ * ξ)) :=
    fun ξ hξ ↦ by
      rw [singleFounderPastPopnDensity_of_pos α t x s hξ, abs_of_nonneg hα]
      dsimp only [C]
      have hexp : Real.exp (-ξ / fellerBeta α (t - s)) =
          Real.exp (-(fellerBeta α (t - s))⁻¹ * ξ) := by
        congr 1; ring
      rw [hexp]; ring
  have hnorm := integral_singleFounderPastPopnDensity_eq_one α hx hs hst
  rw [setIntegral_congr_fun measurableSet_Ioi hrel, integral_const_mul] at hnorm
  have hden_ne : ∫ ξ in Set.Ioi (0 : ℝ),
      fellerRegularDensity α ξ x s * Real.exp (-(fellerBeta α (t - s))⁻¹ * ξ) ≠ 0 :=
    (integral_fellerRegularDensity_mul_exp_pos α (inv_pos.mpr hβts).le hx hs).ne'
  have hC : C = (∫ ξ in Set.Ioi (0 : ℝ),
      fellerRegularDensity α ξ x s * Real.exp (-(fellerBeta α (t - s))⁻¹ * ξ))⁻¹ :=
    eq_inv_of_mul_eq_one_left hnorm
  rw [hrel z hz, hC, unifX0ExpCutoffPosterior_of_pos α _ x s hz, inv_mul_eq_div]

end Papers.arxiv_2504_19428

end
