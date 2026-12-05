module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yi C. Huang, "Refined Qualitative Properties of Euclidean Heat Content", arXiv:2504.19217v1
(staged 2025-04-27 source), https://arxiv.org/abs/2504.19217v1. Original paper copyright (c) 2025
Yi C. Huang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2504_19217.Derivatives

import Mathlib.Analysis.Convex.Deriv

/-!
# Refined Quantitative Estimates for Euclidean Heat Content

Establishes the quantitative kernel and heat-content derivative bounds of Yi C. Huang,
*Refined Qualitative Properties of Euclidean Heat Content* (`arXiv:2504.19217`), together with
their comparison against van den Berg–Gittins `[BG24]` and sharp repairs for the second-order
inequalities in dimensions $m \ge 2$.

## Main declarations

* `Papers.arxiv_2504_19217.deriv_heatKernel_le_of_diam_sq_le`: equation `(e:key)` bounding
  $\partial_t p_t(x, y)$ when $t \ge \mathrm{diam}(\Omega)^2$.
* `Papers.arxiv_2504_19217.deriv_heatContent_le_firstOrder`,
  `Papers.arxiv_2504_19217.deriv_heatContent_le_firstOrder_of_isOpen`: first-order decay estimate
  `(e:firstorderineq)` for measurable bounded sets and nonempty open bounded sets.
* `Papers.arxiv_2504_19217.bg24FirstOrderCoeff_lt`,
  `Papers.arxiv_2504_19217.deriv_heatContent_le_bg24_firstOrder`:
  comparison with and deduction of the `[BG24]` first-order estimate.
* `Papers.arxiv_2504_19217.heatKernel_ge_of_two_mul_diam_sq_le`,
  `Papers.arxiv_2504_19217.heatContent_ge_lower`,
  `Papers.arxiv_2504_19217.heatContent_pos_of_isOpen_nonempty`: lower bounds `(e:lowerHeatContent)`
  and strict positivity for nonempty open bounded sets.
* `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_ge_semigroup`: repaired second-order bound
  from semigroup log-convexity and `(e:firstorderineq)`.
* `Papers.arxiv_2504_19217.heatKernelSecondPoly_ge_one`,
  `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_ge_bg24`,
  `Papers.arxiv_2504_19217.heatKernelSecondPoly_ge_half`,
  `Papers.arxiv_2504_19217.bg24SecondCoeff_lt_sharp`:
  polynomial lower bounds and the `[BG24]` and sharp kernel second-order coefficients.
* `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_ge_sharp`,
  `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_ge_of_finrank_one`: sharp second-order
  kernel bound for $t \ge 2\,\mathrm{diam}(\Omega)^2$ and verbatim `(e:main1)` for $m = 1$.
* `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_ge_sharp_volume`,
  `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_ge_volume_of_finrank_one`: repaired
  `(e:main2)` and verbatim `(e:main2)` for $m = 1$.
* `Papers.arxiv_2504_19217.tendsto_deriv_heatContent_atTop`,
  `Papers.arxiv_2504_19217.deriv_heatContent_le_sharp_volume`,
  `Papers.arxiv_2504_19217.deriv_heatContent_le_volume_of_finrank_one`: vanishing of $H_\Omega'$ at
  $\infty$, repaired `(e:main3)`, and verbatim `(e:main3)` for $m = 1$.
* `Papers.arxiv_2504_19217.sharpMain3Coeff_gt_firstOrder`,
  `Papers.arxiv_2504_19217.paperMain3Coeff_lt_firstOrder_at_one`:
  sharp comparison with `(e:firstorderineq)` for all $m \ge 1$ versus the paper's $m = 1$
  exception.
* `Papers.arxiv_2504_19217.deriv_heatContent_le_sharp_small`,
  `Papers.arxiv_2504_19217.deriv_heatContent_le_small_of_finrank_one`,
  `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_ge_sharp_small`,
  `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_ge_small_of_finrank_one`: small-time bounds
  on $(0, 2\,\mathrm{diam}(\Omega)^2]$ (repaired and verbatim $m = 1$).
* `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_pos_of_isOpen`,
  `Papers.arxiv_2504_19217.strictConvexOn_heatContent_of_isOpen`: strict convexity on $[0, \infty)$
  for nonempty open bounded sets when $m \ge 1$.
* `Papers.arxiv_2504_19217.paper_main1_counterexample_finrank_two`,
  `Papers.arxiv_2504_19217.nonvacuity_unitBall_fin_one`: counterexample to verbatim `(e:main1)` for
  $m \ge 2$ on the unit disk and joint non-vacuity check on the unit ball in dimension $1$.

## Source correspondence

* Source: Yi C. Huang, *Refined Qualitative Properties of Euclidean Heat Content*,
  `arXiv:2504.19217v1` (staged 2025-04-27 source), `(e:key)`, `(e:firstorderineq)`,
  `(e:main1)`, `(e:lowerHeatContent)`, `(e:main2)`, `(e:main3)`,
  `(e:main3small)`, `(e:main2small)`, and the accompanying remarks.
* In the small-time estimates `(e:main3small)` and `(e:main2small)`, positivity
  `0 < t` is included explicitly in the formalized signatures because $H_\Omega$ is differentiable
  on $(0, \infty)$. See `README.md#formalization-notes` for details on the coefficient discrepancy
  in `(e:main1)`–`(e:main2small)` for dimensions $m \ge 2$ and the repairs formalized here.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_19217

open Filter MeasureTheory Metric Module Real Set Topology

/-! ### 1. Algebraic Coefficient Inequalities -/

section CoefficientInequalities

/-- For every natural dimension `m ≥ 1`,
`(4m² + 4m - 7) / (8(m + 2) exp(1/4)) < (2m - 1) / 4`. -/
theorem bg24FirstOrderCoeff_lt {m : ℕ} (hm : 1 ≤ m) :
    (4 * (m : ℝ) ^ 2 + 4 * m - 7) / (8 * (m + 2) * Real.exp (1 / 4)) <
      (2 * m - 1) / 4 := by
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hexp_gt : (1 : ℝ) < Real.exp (1 / 4) := Real.one_lt_exp_iff.mpr (by norm_num)
  have hden_pos : 0 < 8 * ((m : ℝ) + 2) * Real.exp (1 / 4) := by positivity
  rw [div_lt_div_iff₀ hden_pos (by norm_num)]
  have hpoly : 0 < 4 * (m : ℝ) ^ 2 + 6 * m - 4 := by nlinarith
  have hcmp : (4 * (m : ℝ) ^ 2 + 4 * m - 7) * 4 < (4 * (m : ℝ) ^ 2 + 6 * m - 4) * 4 := by
    nlinarith
  have hexp_mul :
      (4 * (m : ℝ) ^ 2 + 6 * m - 4) * 4 <
        (4 * (m : ℝ) ^ 2 + 6 * m - 4) * (4 * Real.exp (1 / 4)) := by
    have h4 : (4 : ℝ) < 4 * Real.exp (1 / 4) := by linarith
    exact mul_lt_mul_of_pos_left h4 hpoly
  have hrhs :
      (2 * (m : ℝ) - 1) * (8 * (m + 2) * Real.exp (1 / 4)) =
        (4 * (m : ℝ) ^ 2 + 6 * m - 4) * (4 * Real.exp (1 / 4)) := by
    ring
  linarith [hcmp, hexp_mul, hrhs]

/-- For `0 ≤ n` and `0 ≤ u ≤ 1`,
`(4n² + 4n - 7) / 16 ≤ heatKernelSecondPoly n u`. -/
theorem heatKernelSecondPoly_ge_one {n u : ℝ} (hn : 0 ≤ n) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (4 * n ^ 2 + 4 * n - 7) / 16 ≤ heatKernelSecondPoly n u := by
  have h1 : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have hdiff :
      heatKernelSecondPoly n u - (4 * n ^ 2 + 4 * n - 7) / 16 =
        ((1 - u) * (7 - 2 * u + 4 * n) + u * (1 - u)) / 16 := by
    rw [heatKernelSecondPoly_def]
    ring
  have hnum : 0 ≤ (1 - u) * (7 - 2 * u + 4 * n) + u * (1 - u) :=
    add_nonneg (mul_nonneg h1 (by linarith)) (mul_nonneg hu0 h1)
  linarith [div_nonneg hnum (by norm_num : (0 : ℝ) ≤ 16)]

/-- Sharp lower bound for `heatKernelSecondPoly n u` on `0 ≤ u ≤ 1 / 2` when `0 ≤ n`:
`(16n² + 24n - 15) / 64 ≤ heatKernelSecondPoly n u`. -/
theorem heatKernelSecondPoly_ge_half {n u : ℝ} (hn : 0 ≤ n) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (16 * n ^ 2 + 24 * n - 15) / 64 ≤ heatKernelSecondPoly n u := by
  have h1 : 0 ≤ 1 - 2 * u := by linarith
  have hdiff :
      heatKernelSecondPoly n u - (16 * n ^ 2 + 24 * n - 15) / 64 =
        ((1 - 2 * u) * (15 - 4 * u + 8 * n) + 2 * u * (1 - 2 * u)) / 64 := by
    rw [heatKernelSecondPoly_def]
    ring
  have hnum : 0 ≤ (1 - 2 * u) * (15 - 4 * u + 8 * n) + 2 * u * (1 - 2 * u) :=
    add_nonneg (mul_nonneg h1 (by linarith)) (mul_nonneg (by linarith) h1)
  linarith [div_nonneg hnum (by norm_num : (0 : ℝ) ≤ 64)]

/-- For `0 ≤ n`, `(4n² + 4n - 7) / 16 < (16n² + 24n - 15) / 64`. -/
theorem bg24SecondCoeff_lt_sharp {n : ℝ} (hn : 0 ≤ n) :
    (4 * n ^ 2 + 4 * n - 7) / 16 < (16 * n ^ 2 + 24 * n - 15) / 64 := by
  linarith

/-- For every real `m ≥ 1`,
`(2m - 1) / 4 < ((16m² + 24m - 15) / 64) / (m / 2 + 1)`. -/
theorem sharpMain3Coeff_gt_firstOrder {m : ℝ} (hm : 1 ≤ m) :
    (2 * m - 1) / 4 < ((16 * m ^ 2 + 24 * m - 15) / 64) / (m / 2 + 1) := by
  have hden : 0 < m / 2 + 1 := by linarith
  rw [lt_div_iff₀ hden]
  nlinarith

/-- At `m = 1`, `(1 / (1 / 2 + 1)) * ((2 * 1 - 1) / 2)² = 1 / 6` is strictly smaller than
`(2 * 1 - 1) / 4 = 1 / 4`. -/
theorem paperMain3Coeff_lt_firstOrder_at_one :
    (1 / ((1 : ℝ) / 2 + 1)) * ((2 * (1 : ℝ) - 1) / 2) ^ 2 < (2 * (1 : ℝ) - 1) / 4 := by
  norm_num

end CoefficientInequalities

/-! ### 2. Heat Kernel Bounds on Bounded Domains -/

section KernelLowerBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise heat kernel lower bound on a bounded set `Ω` for `t > 0` with `2 diam(Ω)² ≤ t` and
`x, y ∈ Ω`: `exp(-1 / 8) * (4πt) ^ (-dim E / 2) ≤ K_t(x - y)`. -/
theorem heatKernel_ge_of_two_mul_diam_sq_le {Ω : Set E} (hΩbd : Bornology.IsBounded Ω)
    {t : ℝ} (ht0 : 0 < t) (ht : 2 * Metric.diam Ω ^ 2 ≤ t) {x y : E} (hx : x ∈ Ω)
    (hy : y ∈ Ω) :
    Real.exp (-(1 / 8)) * (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) ≤
      TauCeti.heatKernel t (x - y) := by
  have hdist : ‖x - y‖ ≤ Metric.diam Ω := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hΩbd hx hy
  have hsq : ‖x - y‖ ^ 2 ≤ Metric.diam Ω ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have hexp_arg : -(1 / 8 : ℝ) ≤ -‖x - y‖ ^ 2 / (4 * t) := by
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    linarith
  rw [TauCeti.heatKernel_apply, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by positivity)

private lemma diam_pos_of_isOpen_nonempty {Ω : Set E} (hΩopen : IsOpen Ω)
    (hΩne : Ω.Nonempty) (hΩbd : Bornology.IsBounded Ω) (hm : 1 ≤ Module.finrank ℝ E) :
    0 < Metric.diam Ω := by
  obtain ⟨x₀, hx₀⟩ := hΩne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩopen x₀ hx₀
  have hnt : Nontrivial E := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    have h0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let y : E := x₀ + (r / (2 * ‖v‖)) • v
  have hdist : dist y x₀ = r / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hvnorm.ne']
  have hy : y ∈ Ω := hball (by rw [mem_ball, hdist]; linarith)
  have hle : dist y x₀ ≤ Metric.diam Ω := Metric.dist_le_diam_of_mem hΩbd hy hx₀
  linarith

end KernelLowerBounds

section KernelDerivBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise upper bound on the time derivative of the heat kernel on a bounded set `Ω`: for
`t > 0` with `diam(Ω)² ≤ t` and `x, y ∈ Ω`,
`∂_t K_t(x - y) ≤ -((2 dim E - 1) / 4) * (K_t(x - y) / t)`. -/
theorem deriv_heatKernel_le_of_diam_sq_le {Ω : Set E} (hΩbd : Bornology.IsBounded Ω)
    {t : ℝ} (ht0 : 0 < t) (ht : Metric.diam Ω ^ 2 ≤ t) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    deriv (fun s ↦ TauCeti.heatKernel s (x - y)) t ≤
      -((2 * (Module.finrank ℝ E : ℝ) - 1) / 4) * (TauCeti.heatKernel t (x - y) / t) := by
  have hdist : ‖x - y‖ ≤ Metric.diam Ω := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hΩbd hx hy
  have hsq : ‖x - y‖ ^ 2 ≤ t :=
    (pow_le_pow_left₀ (norm_nonneg _) hdist 2).trans ht
  have hfrac : ‖x - y‖ ^ 2 / (4 * t) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hcoeff :
      -(Module.finrank ℝ E : ℝ) / 2 + ‖x - y‖ ^ 2 / (4 * t) ≤
        -((2 * (Module.finrank ℝ E : ℝ) - 1) / 4) := by
    linarith
  have hK : 0 ≤ TauCeti.heatKernel t (x - y) := (TauCeti.heatKernel_pos ht0 (x - y)).le
  rw [deriv_heatKernel_eq ht0 (x - y)]
  calc (1 / t) * (-(Module.finrank ℝ E : ℝ) / 2 + ‖x - y‖ ^ 2 / (4 * t)) *
        TauCeti.heatKernel t (x - y)
      ≤ (1 / t) * (-((2 * (Module.finrank ℝ E : ℝ) - 1) / 4)) *
          TauCeti.heatKernel t (x - y) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoeff (by positivity)) hK
    _ = -((2 * (Module.finrank ℝ E : ℝ) - 1) / 4) * (TauCeti.heatKernel t (x - y) / t) := by
        ring

end KernelDerivBounds

/-! ### 3. Heat Content Estimates and Repairs -/

section HeatContentEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma ae_mem_prod_self {Ω : Set E} (hΩm : MeasurableSet Ω) :
    ∀ᵐ p : E × E ∂((volume.restrict Ω).prod (volume.restrict Ω)), p.1 ∈ Ω ∧ p.2 ∈ Ω := by
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (hΩm.prod hΩm)

private lemma prod_measureReal_univ (Ω : Set E) :
    ((volume.restrict Ω).prod (volume.restrict Ω)).real Set.univ = volume.real Ω ^ 2 := by
  simp only [Measure.real_def]
  rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
    ENNReal.toReal_mul, sq]

private lemma integrable_heatKernel_prod_bounded {Ω : Set E} (hΩbd : Bornology.IsBounded Ω)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : E × E ↦ TauCeti.heatKernel t (p.1 - p.2))
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
  have _ : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩbd.measure_lt_top.ne
  refine (integrable_const ((4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2))).mono' ?_
    (ae_of_all _ fun p ↦ ?_)
  · exact ((TauCeti.contDiff_heatKernel t (k := 0)).continuous.comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos ht _).le]
    exact TauCeti.heatKernel_le ht _

private lemma integrable_deriv_heatKernel_prod_bounded {Ω : Set E}
    (hΩm : MeasurableSet Ω) (hΩbd : Bornology.IsBounded Ω) {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : E × E ↦ deriv (fun s ↦ TauCeti.heatKernel s (p.1 - p.2)) t)
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
  have _ : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩbd.measure_lt_top.ne
  set m : ℝ := (Module.finrank ℝ E : ℝ)
  set c0 : ℝ := (4 * π * t) ^ (-m / 2)
  set B : ℝ := (1 / t) * (m / 2 + Metric.diam Ω ^ 2 / (4 * t)) * c0
  have hcont : Continuous fun p : E × E ↦
      (1 / t) * (-m / 2 + ‖p.1 - p.2‖ ^ 2 / (4 * t)) * TauCeti.heatKernel t (p.1 - p.2) :=
    (continuous_const.mul (continuous_const.add
      (((continuous_fst.sub continuous_snd).norm.pow 2).div_const _))).mul
      ((TauCeti.contDiff_heatKernel t (k := 0)).continuous.comp
        (continuous_fst.sub continuous_snd))
  have hmeas : AEStronglyMeasurable
      (fun p : E × E ↦ deriv (fun s ↦ TauCeti.heatKernel s (p.1 - p.2)) t)
      ((volume.restrict Ω).prod (volume.restrict Ω)) :=
    hcont.aestronglyMeasurable.congr (ae_of_all _ fun p ↦ (deriv_heatKernel_eq ht _).symm)
  refine (integrable_const B).mono' hmeas ?_
  filter_upwards [ae_mem_prod_self hΩm] with p hp
  rcases hp with ⟨hx, hy⟩
  have hdist : ‖p.1 - p.2‖ ≤ Metric.diam Ω := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hΩbd hx hy
  have hsq : ‖p.1 - p.2‖ ^ 2 ≤ Metric.diam Ω ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have hK : TauCeti.heatKernel t (p.1 - p.2) ≤ c0 := TauCeti.heatKernel_le ht _
  have hK0 : 0 ≤ TauCeti.heatKernel t (p.1 - p.2) := (TauCeti.heatKernel_pos ht _).le
  rw [deriv_heatKernel_eq ht _, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (one_div_pos.mpr ht), abs_of_nonneg hK0]
  have habs : |-m / 2 + ‖p.1 - p.2‖ ^ 2 / (4 * t)| ≤ m / 2 + Metric.diam Ω ^ 2 / (4 * t) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos zero_lt_two,
      abs_of_nonneg (by positivity)]
    gcongr
  exact mul_le_mul (mul_le_mul_of_nonneg_left habs (by positivity)) hK hK0 (by positivity)

private lemma integrable_iteratedDeriv_two_heatKernel_prod_bounded {Ω : Set E}
    (hΩm : MeasurableSet Ω) (hΩbd : Bornology.IsBounded Ω) {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : E × E ↦ iteratedDeriv 2 (fun s ↦ TauCeti.heatKernel s (p.1 - p.2)) t)
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
  have _ : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩbd.measure_lt_top.ne
  set m : ℝ := (Module.finrank ℝ E : ℝ)
  set c0 : ℝ := (4 * π * t) ^ (-m / 2)
  set U : ℝ := Metric.diam Ω ^ 2 / t
  set B : ℝ := (U ^ 2 / 16 + (m + 2) / 4 * U + m * (m + 2) / 4) * c0 / t ^ 2
  have hpoly_cont : Continuous fun p : E × E ↦
      heatKernelSecondPoly m (‖p.1 - p.2‖ ^ 2 / t) := by
    simp only [heatKernelSecondPoly_def]
    exact ((((continuous_fst.sub continuous_snd).norm.pow 2).div_const t).pow 2 |>.div_const
      16 |>.sub (continuous_const.mul
        (((continuous_fst.sub continuous_snd).norm.pow 2).div_const t))).add continuous_const
  have hcont : Continuous fun p : E × E ↦
      heatKernelSecondPoly m (‖p.1 - p.2‖ ^ 2 / t) * TauCeti.heatKernel t (p.1 - p.2) / t ^ 2 :=
    (hpoly_cont.mul ((TauCeti.contDiff_heatKernel t (k := 0)).continuous.comp
      (continuous_fst.sub continuous_snd))).div_const _
  have hmeas : AEStronglyMeasurable
      (fun p : E × E ↦ iteratedDeriv 2 (fun s ↦ TauCeti.heatKernel s (p.1 - p.2)) t)
      ((volume.restrict Ω).prod (volume.restrict Ω)) :=
    hcont.aestronglyMeasurable.congr
      (ae_of_all _ fun p ↦ (iteratedDeriv_two_heatKernel_eq ht _).symm)
  refine (integrable_const B).mono' hmeas ?_
  filter_upwards [ae_mem_prod_self hΩm] with p hp
  rcases hp with ⟨hx, hy⟩
  have hdist : ‖p.1 - p.2‖ ≤ Metric.diam Ω := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hΩbd hx hy
  have hu : ‖p.1 - p.2‖ ^ 2 / t ≤ U := by
    have hsq : ‖p.1 - p.2‖ ^ 2 ≤ Metric.diam Ω ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdist 2
    exact div_le_div_of_nonneg_right hsq ht.le
  have hu0 : 0 ≤ ‖p.1 - p.2‖ ^ 2 / t := by positivity
  have hpoly_le : |heatKernelSecondPoly m (‖p.1 - p.2‖ ^ 2 / t)| ≤
      U ^ 2 / 16 + (m + 2) / 4 * U + m * (m + 2) / 4 := by
    rw [heatKernelSecondPoly_def]
    refine (abs_add_le _ _).trans ?_
    refine add_le_add ((abs_sub _ _).trans ?_) ?_
    · rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      gcongr
    · rw [abs_of_nonneg (by positivity)]
  have hK : TauCeti.heatKernel t (p.1 - p.2) ≤ c0 := TauCeti.heatKernel_le ht _
  have hK0 : 0 ≤ TauCeti.heatKernel t (p.1 - p.2) := (TauCeti.heatKernel_pos ht _).le
  rw [iteratedDeriv_two_heatKernel_eq ht _, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (sq_pos_of_pos ht), abs_of_nonneg hK0]
  exact div_le_div_of_nonneg_right
    (mul_le_mul hpoly_le hK hK0 (by positivity)) (sq_nonneg t)

/-- First-order decay estimate for heat content: for measurable bounded `Ω` and `t > 0` with
`diam(Ω)² ≤ t`, `H_Ω'(t) ≤ -((2 dim E - 1) / 4) * (H_Ω(t) / t)`. -/
theorem deriv_heatContent_le_firstOrder {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩbd : Bornology.IsBounded Ω) {t : ℝ} (ht0 : 0 < t) (ht : Metric.diam Ω ^ 2 ≤ t) :
    deriv (heatContent Ω) t ≤
      -((2 * (Module.finrank ℝ E : ℝ) - 1) / 4) * (heatContent Ω t / t) := by
  have hΩfin : volume Ω ≠ ⊤ := hΩbd.measure_lt_top.ne
  have _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩfin
  let μ : Measure (E × E) := (volume.restrict Ω).prod (volume.restrict Ω)
  have hK_int := integrable_heatKernel_prod_bounded hΩbd ht0
  have hd_int := integrable_deriv_heatKernel_prod_bounded hΩm hΩbd ht0
  have hL : deriv (heatContent Ω) t =
      ∫ p : E × E, deriv (fun s ↦ TauCeti.heatKernel s (p.1 - p.2)) t ∂μ := by
    rw [deriv_heatContent_eq_integral hΩfin ht0]
    exact (integral_prod _ hd_int).symm
  have hR : heatContent Ω t = ∫ p : E × E, TauCeti.heatKernel t (p.1 - p.2) ∂μ := by
    rw [heatContent_of_pos Ω ht0]
    exact (integral_prod _ hK_int).symm
  let c : ℝ := -((2 * (Module.finrank ℝ E : ℝ) - 1) / 4) / t
  have hR_mul : -((2 * (Module.finrank ℝ E : ℝ) - 1) / 4) * (heatContent Ω t / t) =
      ∫ p : E × E, c * TauCeti.heatKernel t (p.1 - p.2) ∂μ := by
    rw [hR, integral_const_mul]
    simp only [c]
    ring
  rw [hL, hR_mul]
  refine integral_mono_ae hd_int (hK_int.const_mul c) ?_
  filter_upwards [ae_mem_prod_self hΩm] with p hp
  have hle := deriv_heatKernel_le_of_diam_sq_le hΩbd ht0 ht hp.1 hp.2
  simpa only [c, mul_div_assoc', div_mul_eq_mul_div] using hle

/-- First-order decay estimate for heat content of a nonempty open bounded set `Ω` when
`1 ≤ dim E` and `diam(Ω)² ≤ t`: `H_Ω'(t) ≤ -((2 dim E - 1) / 4) * (H_Ω(t) / t)` (with `0 < t`
derived automatically from `0 < diam(Ω)² ≤ t`). -/
theorem deriv_heatContent_le_firstOrder_of_isOpen {Ω : Set E} (hΩopen : IsOpen Ω)
    (hΩne : Ω.Nonempty) (hΩbd : Bornology.IsBounded Ω) (hm : 1 ≤ Module.finrank ℝ E)
    {t : ℝ} (ht : Metric.diam Ω ^ 2 ≤ t) :
    deriv (heatContent Ω) t ≤
      -((2 * (Module.finrank ℝ E : ℝ) - 1) / 4) * (heatContent Ω t / t) := by
  have hdiam : 0 < Metric.diam Ω := diam_pos_of_isOpen_nonempty hΩopen hΩne hΩbd hm
  have ht0 : 0 < t := (sq_pos_of_pos hdiam).trans_le ht
  exact deriv_heatContent_le_firstOrder hΩopen.measurableSet hΩbd ht0 ht

/-- Weaker first-order decay estimate: for measurable bounded `Ω`, `1 ≤ dim E`, and `t > 0` with
`diam(Ω)² ≤ t`,
`H_Ω'(t) ≤ -((4 dim E² + 4 dim E - 7) / (8(dim E + 2) exp(1/4))) * (H_Ω(t) / t)`. -/
theorem deriv_heatContent_le_bg24_firstOrder {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩbd : Bornology.IsBounded Ω) (hm : 1 ≤ Module.finrank ℝ E) {t : ℝ} (ht0 : 0 < t)
    (ht : Metric.diam Ω ^ 2 ≤ t) :
    deriv (heatContent Ω) t ≤
      -((4 * (Module.finrank ℝ E : ℝ) ^ 2 + 4 * Module.finrank ℝ E - 7) /
          (8 * (Module.finrank ℝ E + 2) * Real.exp (1 / 4))) *
        (heatContent Ω t / t) := by
  have h1 := deriv_heatContent_le_firstOrder hΩm hΩbd ht0 ht
  have hcoeff := bg24FirstOrderCoeff_lt hm
  have hnonneg : 0 ≤ heatContent Ω t / t := div_nonneg (heatContent_nonneg Ω t) ht0.le
  have hneg :
      -((2 * (Module.finrank ℝ E : ℝ) - 1) / 4) ≤
        -((4 * (Module.finrank ℝ E : ℝ) ^ 2 + 4 * Module.finrank ℝ E - 7) /
            (8 * (Module.finrank ℝ E + 2) * Real.exp (1 / 4))) := by
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right hneg hnonneg)

/-- Large-time volume lower bound for heat content: for measurable bounded `Ω` and `t > 0` with
`2 diam(Ω)² ≤ t`, `exp(-1 / 8) * (|Ω|² / (4πt) ^ (dim E / 2)) ≤ H_Ω(t)`. -/
theorem heatContent_ge_lower {Ω : Set E} (hΩm : MeasurableSet Ω) (hΩbd : Bornology.IsBounded Ω)
    {t : ℝ} (ht0 : 0 < t) (ht : 2 * Metric.diam Ω ^ 2 ≤ t) :
    Real.exp (-(1 / 8)) * (volume.real Ω ^ 2 / (4 * π * t) ^ ((Module.finrank ℝ E : ℝ) / 2)) ≤
      heatContent Ω t := by
  have hΩfin : volume Ω ≠ ⊤ := hΩbd.measure_lt_top.ne
  have _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩfin
  let μ : Measure (E × E) := (volume.restrict Ω).prod (volume.restrict Ω)
  have hK_int := integrable_heatKernel_prod_bounded hΩbd ht0
  set c : ℝ := Real.exp (-(1 / 8)) * (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hμ_univ : μ.real Set.univ = volume.real Ω ^ 2 := prod_measureReal_univ Ω
  have hL :
      Real.exp (-(1 / 8)) *
          (volume.real Ω ^ 2 / (4 * π * t) ^ ((Module.finrank ℝ E : ℝ) / 2)) =
        ∫ _ : E × E, c ∂μ := by
    rw [integral_const, smul_eq_mul, hμ_univ]
    have h4πt : 0 ≤ 4 * π * t := by positivity
    simp only [c, neg_div]
    rw [Real.rpow_neg h4πt]
    ring
  have hR : heatContent Ω t = ∫ p : E × E, TauCeti.heatKernel t (p.1 - p.2) ∂μ := by
    rw [heatContent_of_pos Ω ht0]
    exact (integral_prod _ hK_int).symm
  rw [hL, hR]
  refine integral_mono_ae (integrable_const c) hK_int ?_
  filter_upwards [ae_mem_prod_self hΩm] with p hp
  exact heatKernel_ge_of_two_mul_diam_sq_le hΩbd ht0 ht hp.1 hp.2

/-- For nonempty open bounded `Ω` and any `t > 0`, `0 < H_Ω(t)`. -/
theorem heatContent_pos_of_isOpen_nonempty {Ω : Set E} (hΩopen : IsOpen Ω) (hΩne : Ω.Nonempty)
    (hΩbd : Bornology.IsBounded Ω) {t : ℝ} (ht0 : 0 < t) : 0 < heatContent Ω t := by
  have hΩfin : volume Ω ≠ ⊤ := hΩbd.measure_lt_top.ne
  have _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩfin
  let μ : Measure (E × E) := (volume.restrict Ω).prod (volume.restrict Ω)
  have hK_int := integrable_heatKernel_prod_bounded hΩbd ht0
  set c : ℝ :=
    (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-Metric.diam Ω ^ 2 / (4 * t))
  have hc_pos : 0 < c := by positivity
  have hvol_pos : 0 < volume.real Ω :=
    ENNReal.toReal_pos (hΩopen.measure_pos volume hΩne).ne' hΩfin
  have hμ_univ : μ.real Set.univ = volume.real Ω ^ 2 := prod_measureReal_univ Ω
  have hlow : c * volume.real Ω ^ 2 ≤ heatContent Ω t := by
    have hL : c * volume.real Ω ^ 2 = ∫ _ : E × E, c ∂μ := by
      rw [integral_const, smul_eq_mul, hμ_univ]
      ring
    have hR : heatContent Ω t = ∫ p : E × E, TauCeti.heatKernel t (p.1 - p.2) ∂μ := by
      rw [heatContent_of_pos Ω ht0]
      exact (integral_prod _ hK_int).symm
    rw [hL, hR]
    refine integral_mono_ae (integrable_const c) hK_int ?_
    filter_upwards [ae_mem_prod_self hΩopen.measurableSet] with p hp
    have hdist : ‖p.1 - p.2‖ ≤ Metric.diam Ω := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hΩbd hp.1 hp.2
    have hsq : ‖p.1 - p.2‖ ^ 2 ≤ Metric.diam Ω ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdist 2
    have hexp : -Metric.diam Ω ^ 2 / (4 * t) ≤ -‖p.1 - p.2‖ ^ 2 / (4 * t) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    rw [TauCeti.heatKernel_apply]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
  exact lt_of_lt_of_le (mul_pos hc_pos (sq_pos_of_pos hvol_pos)) hlow

/-- Semigroup log-convexity lower bound on `H_Ω''(t)`: for `1 ≤ dim E`, measurable bounded `Ω`,
and `t > 0` with `diam(Ω)² ≤ t`,
`((2 dim E - 1) / 4)² * (H_Ω(t) / t²) ≤ H_Ω''(t)`. -/
theorem iteratedDeriv_two_heatContent_ge_semigroup {Ω : Set E} (hm : 1 ≤ Module.finrank ℝ E)
    (hΩm : MeasurableSet Ω) (hΩbd : Bornology.IsBounded Ω) {t : ℝ} (ht0 : 0 < t)
    (ht : Metric.diam Ω ^ 2 ≤ t) :
    ((2 * (Module.finrank ℝ E : ℝ) - 1) / 4) ^ 2 * (heatContent Ω t / t ^ 2) ≤
      iteratedDeriv 2 (heatContent Ω) t := by
  have hΩfin : volume Ω ≠ ⊤ := hΩbd.measure_lt_top.ne
  let c : ℝ := (2 * (Module.finrank ℝ E : ℝ) - 1) / 4
  have hc_nonneg : 0 ≤ c := by
    have hm1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hm
    dsimp only [c]
    linarith
  rcases (heatContent_nonneg Ω t).eq_or_lt with hH0 | hHpos
  · rw [← hH0, zero_div, mul_zero]
    exact iteratedDeriv_two_heatContent_nonneg hΩm hΩfin ht0
  · have h1 := deriv_heatContent_le_firstOrder hΩm hΩbd ht0 ht
    have hneg : c * (heatContent Ω t / t) ≤ -deriv (heatContent Ω) t := by
      dsimp only [c]
      linarith
    have hmul : (c * (heatContent Ω t / t)) ^ 2 ≤ (-deriv (heatContent Ω) t) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc_nonneg (div_nonneg hHpos.le ht0.le)) hneg 2
    rw [neg_sq] at hmul
    have hlog := semigroup_logConvex_heatContent hΩm hΩfin ht0
    have hprod :
        c ^ 2 * (heatContent Ω t / t ^ 2) * heatContent Ω t ≤
          iteratedDeriv 2 (heatContent Ω) t * heatContent Ω t := by
      calc c ^ 2 * (heatContent Ω t / t ^ 2) * heatContent Ω t
          = (c * (heatContent Ω t / t)) ^ 2 := by ring
        _ ≤ deriv (heatContent Ω) t ^ 2 := hmul
        _ ≤ iteratedDeriv 2 (heatContent Ω) t * heatContent Ω t := hlog
    exact le_of_mul_le_mul_right hprod hHpos

private lemma iteratedDeriv_two_heatContent_ge_of_poly_bound {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩbd : Bornology.IsBounded Ω) {t : ℝ} (ht0 : 0 < t) (c : ℝ)
    (hpoly : ∀ x ∈ Ω, ∀ y ∈ Ω,
      c ≤ heatKernelSecondPoly (Module.finrank ℝ E : ℝ) (‖x - y‖ ^ 2 / t)) :
    c * (heatContent Ω t / t ^ 2) ≤ iteratedDeriv 2 (heatContent Ω) t := by
  have hΩfin : volume Ω ≠ ⊤ := hΩbd.measure_lt_top.ne
  have _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩfin
  let μ : Measure (E × E) := (volume.restrict Ω).prod (volume.restrict Ω)
  have hK_int := integrable_heatKernel_prod_bounded hΩbd ht0
  have hd2_int := integrable_iteratedDeriv_two_heatKernel_prod_bounded hΩm hΩbd ht0
  have hH : heatContent Ω t = ∫ p : E × E, TauCeti.heatKernel t (p.1 - p.2) ∂μ := by
    rw [heatContent_of_pos Ω ht0]
    exact (integral_prod _ hK_int).symm
  have hL : c * (heatContent Ω t / t ^ 2) =
      ∫ p : E × E, (c / t ^ 2) * TauCeti.heatKernel t (p.1 - p.2) ∂μ := by
    rw [hH, integral_const_mul]
    ring
  have hR : iteratedDeriv 2 (heatContent Ω) t =
      ∫ p : E × E, iteratedDeriv 2 (fun s ↦ TauCeti.heatKernel s (p.1 - p.2)) t ∂μ := by
    rw [iteratedDeriv_two_heatContent_eq_integral hΩfin ht0]
    exact (integral_prod _ hd2_int).symm
  rw [hL, hR]
  refine integral_mono_ae (hK_int.const_mul (c / t ^ 2)) hd2_int ?_
  filter_upwards [ae_mem_prod_self hΩm] with p hp
  have hK0 : 0 ≤ TauCeti.heatKernel t (p.1 - p.2) := (TauCeti.heatKernel_pos ht0 _).le
  rw [iteratedDeriv_two_heatKernel_eq ht0 _]
  have hle := hpoly p.1 hp.1 p.2 hp.2
  calc (c / t ^ 2) * TauCeti.heatKernel t (p.1 - p.2)
      = c * TauCeti.heatKernel t (p.1 - p.2) / t ^ 2 := by ring
    _ ≤ heatKernelSecondPoly (Module.finrank ℝ E : ℝ) (‖p.1 - p.2‖ ^ 2 / t) *
          TauCeti.heatKernel t (p.1 - p.2) / t ^ 2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hK0) (sq_nonneg t)

/-- Second-order lower bound on `t ≥ diam(Ω)²`: for measurable bounded `Ω` and `t > 0` with
`diam(Ω)² ≤ t`, `((4 dim E² + 4 dim E - 7) / 16) * (H_Ω(t) / t²) ≤ H_Ω''(t)`. -/
theorem iteratedDeriv_two_heatContent_ge_bg24 {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩbd : Bornology.IsBounded Ω) {t : ℝ} (ht0 : 0 < t) (ht : Metric.diam Ω ^ 2 ≤ t) :
    ((4 * (Module.finrank ℝ E : ℝ) ^ 2 + 4 * Module.finrank ℝ E - 7) / 16) *
        (heatContent Ω t / t ^ 2) ≤
      iteratedDeriv 2 (heatContent Ω) t := by
  refine iteratedDeriv_two_heatContent_ge_of_poly_bound hΩm hΩbd ht0 _ fun x hx y hy ↦ ?_
  have hdist : ‖x - y‖ ≤ Metric.diam Ω := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hΩbd hx hy
  have hsq : ‖x - y‖ ^ 2 ≤ t := (pow_le_pow_left₀ (norm_nonneg _) hdist 2).trans ht
  exact heatKernelSecondPoly_ge_one (Nat.cast_nonneg _) (by positivity)
    ((div_le_one ht0).mpr hsq)

/-- Sharp second-order kernel lower bound on `t ≥ 2 diam(Ω)²`: for measurable bounded `Ω` and
`t > 0` with `2 diam(Ω)² ≤ t`,
`((16 dim E² + 24 dim E - 15) / 64) * (H_Ω(t) / t²) ≤ H_Ω''(t)`. -/
theorem iteratedDeriv_two_heatContent_ge_sharp {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩbd : Bornology.IsBounded Ω) {t : ℝ} (ht0 : 0 < t) (ht : 2 * Metric.diam Ω ^ 2 ≤ t) :
    ((16 * (Module.finrank ℝ E : ℝ) ^ 2 + 24 * Module.finrank ℝ E - 15) / 64) *
        (heatContent Ω t / t ^ 2) ≤
      iteratedDeriv 2 (heatContent Ω) t := by
  refine iteratedDeriv_two_heatContent_ge_of_poly_bound hΩm hΩbd ht0 _ fun x hx y hy ↦ ?_
  have hdist : ‖x - y‖ ≤ Metric.diam Ω := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hΩbd hx hy
  have hsq : ‖x - y‖ ^ 2 ≤ Metric.diam Ω ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have hu1 : ‖x - y‖ ^ 2 / t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ht0 (by norm_num)]
    linarith
  exact heatKernelSecondPoly_ge_half (Nat.cast_nonneg _) (by positivity) hu1

/-- One-dimensional second-order lower bound: when `dim E = 1`, for measurable bounded `Ω` and
`t > 0` with `2 diam(Ω)² ≤ t`, `((2 dim E - 1) / 2)² * (H_Ω(t) / t²) ≤ H_Ω''(t)`. -/
theorem iteratedDeriv_two_heatContent_ge_of_finrank_one {Ω : Set E} (hm : Module.finrank ℝ E = 1)
    (hΩm : MeasurableSet Ω) (hΩbd : Bornology.IsBounded Ω) {t : ℝ} (ht0 : 0 < t)
    (ht : 2 * Metric.diam Ω ^ 2 ≤ t) :
    ((2 * (Module.finrank ℝ E : ℝ) - 1) / 2) ^ 2 * (heatContent Ω t / t ^ 2) ≤
      iteratedDeriv 2 (heatContent Ω) t := by
  have hsharp := iteratedDeriv_two_heatContent_ge_sharp hΩm hΩbd ht0 ht
  have hnonneg : 0 ≤ heatContent Ω t / t ^ 2 := div_nonneg (heatContent_nonneg Ω t) (sq_nonneg t)
  rw [hm] at hsharp ⊢
  norm_num at hsharp ⊢
  nlinarith

/-- Large-time volume lower bound for `H_Ω''(t)`: for `1 ≤ dim E`, measurable bounded `Ω`, and
`t > 0` with `2 diam(Ω)² ≤ t`,
`((16 dim E² + 24 dim E - 15) / 64) * (exp(-1 / 8) / (4π) ^ (dim E / 2)) *`
`(|Ω|² / t ^ (dim E / 2 + 2)) ≤ H_Ω''(t)`. -/
theorem iteratedDeriv_two_heatContent_ge_sharp_volume {Ω : Set E} (hm : 1 ≤ Module.finrank ℝ E)
    (hΩm : MeasurableSet Ω) (hΩbd : Bornology.IsBounded Ω) {t : ℝ} (ht0 : 0 < t)
    (ht : 2 * Metric.diam Ω ^ 2 ≤ t) :
    ((16 * (Module.finrank ℝ E : ℝ) ^ 2 + 24 * Module.finrank ℝ E - 15) / 64) *
        (Real.exp (-(1 / 8)) / (4 * π) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        (volume.real Ω ^ 2 / t ^ ((Module.finrank ℝ E : ℝ) / 2 + 2)) ≤
      iteratedDeriv 2 (heatContent Ω) t := by
  let m : ℝ := (Module.finrank ℝ E : ℝ)
  let c : ℝ := (16 * m ^ 2 + 24 * m - 15) / 64
  have hm1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hm
  have hc_nonneg : 0 ≤ c := by
    dsimp only [c, m]
    nlinarith
  have hsharp := iteratedDeriv_two_heatContent_ge_sharp hΩm hΩbd ht0 ht
  have hlow := heatContent_ge_lower hΩm hΩbd ht0 ht
  have hpow_mul : (4 * π * t) ^ (m / 2) = (4 * π) ^ (m / 2) * t ^ (m / 2) :=
    Real.mul_rpow (by positivity) ht0.le
  have hpow_add : t ^ (m / 2 + 2) = t ^ (m / 2) * t ^ 2 := by
    rw [Real.rpow_add ht0, Real.rpow_two]
  have hrew :
      c * (Real.exp (-(1 / 8)) / (4 * π) ^ (m / 2)) * (volume.real Ω ^ 2 / t ^ (m / 2 + 2)) =
        c * ((Real.exp (-(1 / 8)) * (volume.real Ω ^ 2 / (4 * π * t) ^ (m / 2))) / t ^ 2) := by
    rw [hpow_mul, hpow_add]
    ring
  rw [hrew]
  exact (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hlow (sq_nonneg t)) hc_nonneg).trans hsharp

/-- One-dimensional large-time volume lower bound for `H_Ω''(t)`: when `dim E = 1`, for
measurable bounded `Ω` and `t > 0` with `2 diam(Ω)² ≤ t`,
`((2 dim E - 1) / 2)² * (exp(-1 / 8) / (4π) ^ (dim E / 2)) * (|Ω|² / t ^ (dim E / 2 + 2)) ≤`
`H_Ω''(t)`. -/
theorem iteratedDeriv_two_heatContent_ge_volume_of_finrank_one {Ω : Set E}
    (hm : Module.finrank ℝ E = 1) (hΩm : MeasurableSet Ω) (hΩbd : Bornology.IsBounded Ω)
    {t : ℝ} (ht0 : 0 < t) (ht : 2 * Metric.diam Ω ^ 2 ≤ t) :
    ((2 * (Module.finrank ℝ E : ℝ) - 1) / 2) ^ 2 *
        (Real.exp (-(1 / 8)) / (4 * π) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        (volume.real Ω ^ 2 / t ^ ((Module.finrank ℝ E : ℝ) / 2 + 2)) ≤
      iteratedDeriv 2 (heatContent Ω) t := by
  have hsharp :=
    iteratedDeriv_two_heatContent_ge_sharp_volume (by omega) hΩm hΩbd ht0 ht
  rw [hm] at hsharp ⊢
  norm_num at hsharp ⊢
  have hfac :
      0 ≤ (Real.exp (-(1 / 8)) / (4 * π) ^ ((1 : ℝ) / 2)) *
        (volume.real Ω ^ 2 / t ^ ((1 : ℝ) / 2 + 2)) := by
    positivity
  linarith [mul_le_mul_of_nonneg_right (by norm_num : (1 / 4 : ℝ) ≤ 25 / 64) hfac]

/-- For measurable bounded `Ω`, `H_Ω'(t) → 0` as `t → ∞`. -/
theorem tendsto_deriv_heatContent_atTop {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩbd : Bornology.IsBounded Ω) :
    Filter.Tendsto (deriv (heatContent Ω)) Filter.atTop (𝓝 0) := by
  have hΩfin : volume Ω ≠ ⊤ := hΩbd.measure_lt_top.ne
  have _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩfin
  let μ : Measure (E × E) := (volume.restrict Ω).prod (volume.restrict Ω)
  set m : ℝ := (Module.finrank ℝ E : ℝ)
  set C : ℝ := (m / 2) * volume.real Ω
  have hlow : ∀ᶠ t : ℝ in Filter.atTop, -C * t⁻¹ ≤ deriv (heatContent Ω) t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
    have hK_int := integrable_heatKernel_prod_bounded hΩbd ht0
    have hd_int := integrable_deriv_heatKernel_prod_bounded hΩm hΩbd ht0
    have hR : deriv (heatContent Ω) t =
        ∫ p : E × E, deriv (fun s ↦ TauCeti.heatKernel s (p.1 - p.2)) t ∂μ := by
      rw [deriv_heatContent_eq_integral hΩfin ht0]
      exact (integral_prod _ hd_int).symm
    have hH : heatContent Ω t = ∫ p : E × E, TauCeti.heatKernel t (p.1 - p.2) ∂μ := by
      rw [heatContent_of_pos Ω ht0]
      exact (integral_prod _ hK_int).symm
    have hbound_H : -(m / 2) * t⁻¹ * heatContent Ω t ≤ deriv (heatContent Ω) t := by
      rw [hR, hH, ← integral_const_mul]
      refine integral_mono_ae (hK_int.const_mul (-(m / 2) * t⁻¹)) hd_int ?_
      refine ae_of_all _ fun p ↦ ?_
      dsimp only
      rw [deriv_heatKernel_eq ht0 _]
      have hK0 : 0 ≤ TauCeti.heatKernel t (p.1 - p.2) := (TauCeti.heatKernel_pos ht0 _).le
      have hle : -(m / 2) ≤ -m / 2 + ‖p.1 - p.2‖ ^ 2 / (4 * t) := by
        have hsq : 0 ≤ ‖p.1 - p.2‖ ^ 2 / (4 * t) := by positivity
        linarith
      calc -(m / 2) * t⁻¹ * TauCeti.heatKernel t (p.1 - p.2)
          = (1 / t) * (-(m / 2)) * TauCeti.heatKernel t (p.1 - p.2) := by ring
        _ ≤ (1 / t) * (-m / 2 + ‖p.1 - p.2‖ ^ 2 / (4 * t)) *
              TauCeti.heatKernel t (p.1 - p.2) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hle (by positivity)) hK0
    have hH_le : heatContent Ω t ≤ volume.real Ω := heatContent_le_volume hΩm hΩfin t
    have hm_t : 0 ≤ (m / 2) * t⁻¹ := by positivity
    calc -C * t⁻¹ = -((m / 2) * t⁻¹ * volume.real Ω) := by simp only [C]; ring
      _ ≤ -((m / 2) * t⁻¹ * heatContent Ω t) := by
          rw [neg_le_neg_iff]
          exact mul_le_mul_of_nonneg_left hH_le hm_t
      _ = -(m / 2) * t⁻¹ * heatContent Ω t := by ring
      _ ≤ deriv (heatContent Ω) t := hbound_H
  have hhigh : ∀ᶠ t : ℝ in Filter.atTop, deriv (heatContent Ω) t ≤ (0 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
    exact deriv_heatContent_nonpos hΩm hΩfin ht0
  have hlim : Filter.Tendsto (fun t : ℝ ↦ -C * t⁻¹) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.const_mul (-C))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hlow hhigh

/-- Large-time volume upper bound for `H_Ω'(t)`: for `1 ≤ dim E`, measurable bounded `Ω`, and
`t > 0` with `2 diam(Ω)² ≤ t`,
`H_Ω'(t) ≤ -(1 / (dim E / 2 + 1)) * ((16 dim E² + 24 dim E - 15) / 64) *`
`(exp(-1 / 8) / (4π) ^ (dim E / 2)) * (|Ω|² / t ^ (dim E / 2 + 1))`. -/
theorem deriv_heatContent_le_sharp_volume {Ω : Set E} (hm : 1 ≤ Module.finrank ℝ E)
    (hΩm : MeasurableSet Ω) (hΩbd : Bornology.IsBounded Ω) {t : ℝ} (ht0 : 0 < t)
    (ht : 2 * Metric.diam Ω ^ 2 ≤ t) :
    deriv (heatContent Ω) t ≤
      -(1 / ((Module.finrank ℝ E : ℝ) / 2 + 1)) *
          ((16 * (Module.finrank ℝ E : ℝ) ^ 2 + 24 * Module.finrank ℝ E - 15) / 64) *
          (Real.exp (-(1 / 8)) / (4 * π) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
          (volume.real Ω ^ 2 / t ^ ((Module.finrank ℝ E : ℝ) / 2 + 1)) := by
  have hΩfin : volume Ω ≠ ⊤ := hΩbd.measure_lt_top.ne
  set m : ℝ := (Module.finrank ℝ E : ℝ)
  set p : ℝ := m / 2 + 1
  set A : ℝ :=
    ((16 * m ^ 2 + 24 * m - 15) / 64) *
      (Real.exp (-(1 / 8)) / (4 * π) ^ (m / 2)) * volume.real Ω ^ 2
  have hp : 0 < p := by positivity
  let g : ℝ → ℝ := fun s ↦ deriv (heatContent Ω) s + (A / p) * s ^ (-p)
  have hg_deriv : ∀ s ∈ Set.Ici t,
      HasDerivAt g (iteratedDeriv 2 (heatContent Ω) s - A / s ^ (m / 2 + 2)) s := by
    intro s hs
    have hs0 : 0 < s := ht0.trans_le hs
    have hd1 : HasDerivAt (deriv (heatContent Ω)) (iteratedDeriv 2 (heatContent Ω) s) s := by
      rw [iteratedDeriv_two_heatContent_eq_integral hΩfin hs0]
      exact hasDerivAt_deriv_heatContent hΩfin hs0
    have hd2 : HasDerivAt (fun r : ℝ ↦ (A / p) * r ^ (-p)) (-A / s ^ (m / 2 + 2)) s := by
      have hr := (Real.hasDerivAt_rpow_const (p := -p) (Or.inl hs0.ne')).const_mul (A / p)
      refine hr.congr_deriv ?_
      have hneg1 : -p - 1 = -(m / 2 + 2) := by simp only [p]; ring
      rw [hneg1, Real.rpow_neg hs0.le]
      field_simp [hp.ne']
    exact (hd1.add hd2).congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Set.Ici t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici t) ?_ ?_ ?_
    · exact fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      have hs0 : 0 < s := ht0.trans hs
      have hs_diam : 2 * Metric.diam Ω ^ 2 ≤ s := ht.trans hs.le
      rw [(hg_deriv s hs.le).deriv]
      have hvol := iteratedDeriv_two_heatContent_ge_sharp_volume hm hΩm hΩbd hs0 hs_diam
      have hA : A / s ^ (m / 2 + 2) ≤ iteratedDeriv 2 (heatContent Ω) s := by
        simpa only [A, m, mul_div_assoc'] using hvol
      linarith
  have hg_lim : Filter.Tendsto g Filter.atTop (𝓝 0) := by
    have h1 := tendsto_deriv_heatContent_atTop hΩm hΩbd
    have h2 : Filter.Tendsto (fun s : ℝ ↦ (A / p) * s ^ (-p)) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hp).const_mul (A / p)
    simpa only [g, add_zero] using h1.add h2
  have hg_le : g t ≤ 0 := by
    refine ge_of_tendsto hg_lim ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hg_mono le_rfl hs hs
  have hrhs :
      -(1 / p) * ((16 * m ^ 2 + 24 * m - 15) / 64) *
          (Real.exp (-(1 / 8)) / (4 * π) ^ (m / 2)) * (volume.real Ω ^ 2 / t ^ p) =
        -((A / p) * t ^ (-p)) := by
    rw [Real.rpow_neg ht0.le]
    simp only [A]
    ring
  rw [hrhs]
  dsimp only [g] at hg_le
  linarith

/-- One-dimensional large-time volume upper bound for `H_Ω'(t)`: when `dim E = 1`, for
measurable bounded `Ω` and `t > 0` with `2 diam(Ω)² ≤ t`,
`H_Ω'(t) ≤ -(1 / (dim E / 2 + 1)) * ((2 dim E - 1) / 2)² *`
`(exp(-1 / 8) / (4π) ^ (dim E / 2)) * (|Ω|² / t ^ (dim E / 2 + 1))`. -/
theorem deriv_heatContent_le_volume_of_finrank_one {Ω : Set E} (hm : Module.finrank ℝ E = 1)
    (hΩm : MeasurableSet Ω) (hΩbd : Bornology.IsBounded Ω) {t : ℝ} (ht0 : 0 < t)
    (ht : 2 * Metric.diam Ω ^ 2 ≤ t) :
    deriv (heatContent Ω) t ≤
      -(1 / ((Module.finrank ℝ E : ℝ) / 2 + 1)) *
          ((2 * (Module.finrank ℝ E : ℝ) - 1) / 2) ^ 2 *
          (Real.exp (-(1 / 8)) / (4 * π) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
          (volume.real Ω ^ 2 / t ^ ((Module.finrank ℝ E : ℝ) / 2 + 1)) := by
  have hsharp := deriv_heatContent_le_sharp_volume (by omega) hΩm hΩbd ht0 ht
  rw [hm] at hsharp ⊢
  norm_num at hsharp ⊢
  have hfac :
      0 ≤ (Real.exp (-(1 / 8)) / (4 * π) ^ ((1 : ℝ) / 2)) *
        (volume.real Ω ^ 2 / t ^ ((1 : ℝ) / 2 + 1)) := by
    positivity
  have hle :
      -((1 : ℝ) / (1 / 2 + 1)) * (25 / 64) ≤ -((1 : ℝ) / (1 / 2 + 1)) * (1 / 4) := by
    norm_num
  nlinarith [mul_le_mul_of_nonneg_right hle hfac]

/-- Small-time volume upper bound for `H_Ω'(t)`: for `1 ≤ dim E`, measurable bounded `Ω`, and
`0 < t ≤ 2 diam(Ω)²`,
`H_Ω'(t) ≤ -(1 / (dim E / 2 + 1)) * ((16 dim E² + 24 dim E - 15) / 64) *`
`(exp(-1 / 8) / (4π) ^ (dim E / 2)) * (|Ω|² / (2 diam(Ω)²) ^ (dim E / 2 + 1))`. -/
theorem deriv_heatContent_le_sharp_small {Ω : Set E} (hm : 1 ≤ Module.finrank ℝ E)
    (hΩm : MeasurableSet Ω) (hΩbd : Bornology.IsBounded Ω) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ 2 * Metric.diam Ω ^ 2) :
    deriv (heatContent Ω) t ≤
      -(1 / ((Module.finrank ℝ E : ℝ) / 2 + 1)) *
          ((16 * (Module.finrank ℝ E : ℝ) ^ 2 + 24 * Module.finrank ℝ E - 15) / 64) *
          (Real.exp (-(1 / 8)) / (4 * π) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
          (volume.real Ω ^ 2 / (2 * Metric.diam Ω ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1)) := by
  have hΩfin : volume Ω ≠ ⊤ := hΩbd.measure_lt_top.ne
  set T : ℝ := 2 * Metric.diam Ω ^ 2
  have hT0 : 0 < T := ht0.trans_le ht
  have hmono := monotoneOn_deriv_heatContent hΩm hΩfin ht0 hT0 ht
  exact hmono.trans (deriv_heatContent_le_sharp_volume hm hΩm hΩbd hT0 le_rfl)

/-- One-dimensional small-time volume upper bound for `H_Ω'(t)`: when `dim E = 1`, for
measurable bounded `Ω` and `0 < t ≤ 2 diam(Ω)²`,
`H_Ω'(t) ≤ -(1 / (dim E / 2 + 1)) * ((2 dim E - 1) / 2)² *`
`(exp(-1 / 8) / (4π) ^ (dim E / 2)) * (|Ω|² / (2 diam(Ω)²) ^ (dim E / 2 + 1))`. -/
theorem deriv_heatContent_le_small_of_finrank_one {Ω : Set E} (hm : Module.finrank ℝ E = 1)
    (hΩm : MeasurableSet Ω) (hΩbd : Bornology.IsBounded Ω) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ 2 * Metric.diam Ω ^ 2) :
    deriv (heatContent Ω) t ≤
      -(1 / ((Module.finrank ℝ E : ℝ) / 2 + 1)) *
          ((2 * (Module.finrank ℝ E : ℝ) - 1) / 2) ^ 2 *
          (Real.exp (-(1 / 8)) / (4 * π) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
          (volume.real Ω ^ 2 / (2 * Metric.diam Ω ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1)) := by
  have hΩfin : volume Ω ≠ ⊤ := hΩbd.measure_lt_top.ne
  set T : ℝ := 2 * Metric.diam Ω ^ 2
  have hT0 : 0 < T := ht0.trans_le ht
  have hmono := monotoneOn_deriv_heatContent hΩm hΩfin ht0 hT0 ht
  exact hmono.trans (deriv_heatContent_le_volume_of_finrank_one hm hΩm hΩbd hT0 le_rfl)

/-- Small-time volume lower bound for `H_Ω''(t)`: for `1 ≤ dim E`, measurable bounded `Ω`, and
`0 < t ≤ 2 diam(Ω)²`,
`((16 dim E² + 24 dim E - 15) / 64) * (exp(-1 / 8) / (4π) ^ (dim E / 2)) *`
`(|Ω|² / (2 diam(Ω)²) ^ (dim E / 2 + 2)) ≤ H_Ω''(t)`. -/
theorem iteratedDeriv_two_heatContent_ge_sharp_small {Ω : Set E} (hm : 1 ≤ Module.finrank ℝ E)
    (hΩm : MeasurableSet Ω) (hΩbd : Bornology.IsBounded Ω) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ 2 * Metric.diam Ω ^ 2) :
    ((16 * (Module.finrank ℝ E : ℝ) ^ 2 + 24 * Module.finrank ℝ E - 15) / 64) *
        (Real.exp (-(1 / 8)) / (4 * π) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        (volume.real Ω ^ 2 / (2 * Metric.diam Ω ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2 + 2)) ≤
      iteratedDeriv 2 (heatContent Ω) t := by
  have hΩfin : volume Ω ≠ ⊤ := hΩbd.measure_lt_top.ne
  set T : ℝ := 2 * Metric.diam Ω ^ 2
  have hT0 : 0 < T := ht0.trans_le ht
  have hanti := antitoneOn_iteratedDeriv_two_heatContent hΩm hΩfin ht0 hT0 ht
  exact (iteratedDeriv_two_heatContent_ge_sharp_volume hm hΩm hΩbd hT0 le_rfl).trans hanti

/-- One-dimensional small-time volume lower bound for `H_Ω''(t)`: when `dim E = 1`, for
measurable bounded `Ω` and `0 < t ≤ 2 diam(Ω)²`,
`((2 dim E - 1) / 2)² * (exp(-1 / 8) / (4π) ^ (dim E / 2)) *`
`(|Ω|² / (2 diam(Ω)²) ^ (dim E / 2 + 2)) ≤ H_Ω''(t)`. -/
theorem iteratedDeriv_two_heatContent_ge_small_of_finrank_one {Ω : Set E}
    (hm : Module.finrank ℝ E = 1) (hΩm : MeasurableSet Ω) (hΩbd : Bornology.IsBounded Ω)
    {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 2 * Metric.diam Ω ^ 2) :
    ((2 * (Module.finrank ℝ E : ℝ) - 1) / 2) ^ 2 *
        (Real.exp (-(1 / 8)) / (4 * π) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        (volume.real Ω ^ 2 / (2 * Metric.diam Ω ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2 + 2)) ≤
      iteratedDeriv 2 (heatContent Ω) t := by
  have hΩfin : volume Ω ≠ ⊤ := hΩbd.measure_lt_top.ne
  set T : ℝ := 2 * Metric.diam Ω ^ 2
  have hT0 : 0 < T := ht0.trans_le ht
  have hanti := antitoneOn_iteratedDeriv_two_heatContent hΩm hΩfin ht0 hT0 ht
  exact (iteratedDeriv_two_heatContent_ge_volume_of_finrank_one hm hΩm hΩbd hT0 le_rfl).trans hanti

/-- Strict positivity of the second derivative: for `1 ≤ dim E`, nonempty open bounded `Ω`, and
every `t > 0`, `0 < H_Ω''(t)`. -/
theorem iteratedDeriv_two_heatContent_pos_of_isOpen {Ω : Set E} (hm : 1 ≤ Module.finrank ℝ E)
    (hΩopen : IsOpen Ω) (hΩne : Ω.Nonempty) (hΩbd : Bornology.IsBounded Ω) {t : ℝ}
    (ht0 : 0 < t) : 0 < iteratedDeriv 2 (heatContent Ω) t := by
  have hΩfin : volume Ω ≠ ⊤ := hΩbd.measure_lt_top.ne
  have hvol_pos : 0 < volume.real Ω :=
    ENNReal.toReal_pos (hΩopen.measure_pos volume hΩne).ne' hΩfin
  have hm1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hm
  have hc_pos : 0 < (16 * (Module.finrank ℝ E : ℝ) ^ 2 + 24 * Module.finrank ℝ E - 15) / 64 := by
    nlinarith
  have hdiam : 0 < Metric.diam Ω := diam_pos_of_isOpen_nonempty hΩopen hΩne hΩbd hm
  by_cases ht : t ≤ 2 * Metric.diam Ω ^ 2
  · have hlow :=
      iteratedDeriv_two_heatContent_ge_sharp_small hm hΩopen.measurableSet hΩbd ht0 ht
    have hT0 : 0 < 2 * Metric.diam Ω ^ 2 := by positivity
    have hpos :
        0 < ((16 * (Module.finrank ℝ E : ℝ) ^ 2 + 24 * Module.finrank ℝ E - 15) / 64) *
          (Real.exp (-(1 / 8)) / (4 * π) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
          (volume.real Ω ^ 2 / (2 * Metric.diam Ω ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2 + 2)) := by
      positivity
    exact hpos.trans_le hlow
  · have htge : 2 * Metric.diam Ω ^ 2 ≤ t := le_of_not_ge ht
    have hlow :=
      iteratedDeriv_two_heatContent_ge_sharp_volume hm hΩopen.measurableSet hΩbd ht0 htge
    have hpos :
        0 < ((16 * (Module.finrank ℝ E : ℝ) ^ 2 + 24 * Module.finrank ℝ E - 15) / 64) *
          (Real.exp (-(1 / 8)) / (4 * π) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
          (volume.real Ω ^ 2 / t ^ ((Module.finrank ℝ E : ℝ) / 2 + 2)) := by
      positivity
    exact hpos.trans_le hlow

/-- Strict convexity of `H_Ω` on `[0, ∞)` for nonempty open bounded `Ω` when `1 ≤ dim E`. -/
theorem strictConvexOn_heatContent_of_isOpen {Ω : Set E} (hm : 1 ≤ Module.finrank ℝ E)
    (hΩopen : IsOpen Ω) (hΩne : Ω.Nonempty) (hΩbd : Bornology.IsBounded Ω) :
    StrictConvexOn ℝ (Set.Ici 0) (heatContent Ω) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0)
    (continuousOn_heatContent hΩopen.measurableSet hΩbd.measure_lt_top.ne) ?_
  rw [interior_Ici]
  intro t ht
  rw [← iteratedDeriv_eq_iterate]
  exact iteratedDeriv_two_heatContent_pos_of_isOpen hm hΩopen hΩne hΩbd ht

end HeatContentEstimates

/-! ### 4. Unit-Disk Counterexample (`m = 2`) and Non-Vacuity Witness (`m = 1`) -/

section SanityAndCounterexample

/-- On `EuclideanSpace ℝ (Fin 2)` with the open unit ball `Ω = Metric.ball 0 1` and
`t = 8 = 2 * diam(Ω)²`, `Ω` is open, nonempty, and bounded with `2 * diam(Ω)² ≤ t`, yet
`H_Ω''(t) < ((2 * 2 - 1) / 2)² * (H_Ω(t) / t²)`. -/
theorem paper_main1_counterexample_finrank_two :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let t : ℝ := 8
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
      2 * Metric.diam Ω ^ 2 ≤ t ∧
      iteratedDeriv 2 (heatContent Ω) t <
        ((2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) / 2) ^ 2 *
          (heatContent Ω t / t ^ 2) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let t : ℝ := 8
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hΩopen : IsOpen Ω := Metric.isOpen_ball
  have hΩne : Ω.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hΩbd : Bornology.IsBounded Ω := Metric.isBounded_ball
  have hdiam : Metric.diam Ω = 2 := by
    simpa [Ω] using Metric.diam_ball_eq (0 : EuclideanSpace ℝ (Fin 2)) zero_le_one
  have ht : 2 * Metric.diam Ω ^ 2 ≤ t := by norm_num [hdiam, t]
  have ht0 : 0 < t := by norm_num [t]
  have hΩfin : volume Ω ≠ ⊤ := hΩbd.measure_lt_top.ne
  have _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩfin
  let μ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    (volume.restrict Ω).prod (volume.restrict Ω)
  have hK_int := integrable_heatKernel_prod_bounded hΩbd ht0
  have hd2_int := integrable_iteratedDeriv_two_heatKernel_prod_bounded hΩopen.measurableSet hΩbd ht0
  have hH : heatContent Ω t = ∫ p, TauCeti.heatKernel t (p.1 - p.2) ∂μ := by
    rw [heatContent_of_pos Ω ht0]
    exact (integral_prod _ hK_int).symm
  have hd2 :
      iteratedDeriv 2 (heatContent Ω) t =
        ∫ p, iteratedDeriv 2 (fun s ↦ TauCeti.heatKernel s (p.1 - p.2)) t ∂μ := by
    rw [iteratedDeriv_two_heatContent_eq_integral hΩfin ht0]
    exact (integral_prod _ hd2_int).symm
  have hle_2 : iteratedDeriv 2 (heatContent Ω) t ≤ 2 * (heatContent Ω t / t ^ 2) := by
    have hR : 2 * (heatContent Ω t / t ^ 2) =
        ∫ p, (2 / t ^ 2) * TauCeti.heatKernel t (p.1 - p.2) ∂μ := by
      rw [hH, integral_const_mul]
      ring
    rw [hd2, hR]
    refine integral_mono_ae hd2_int (hK_int.const_mul (2 / t ^ 2)) ?_
    filter_upwards [ae_mem_prod_self hΩopen.measurableSet] with p hp
    have hdist : ‖p.1 - p.2‖ ≤ Metric.diam Ω := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hΩbd hp.1 hp.2
    have hsq : ‖p.1 - p.2‖ ^ 2 ≤ Metric.diam Ω ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdist 2
    have hu0 : 0 ≤ ‖p.1 - p.2‖ ^ 2 / t := by positivity
    have hu1 : ‖p.1 - p.2‖ ^ 2 / t ≤ 1 / 2 := by
      rw [div_le_div_iff₀ ht0 (by norm_num)]
      linarith
    have hpoly : heatKernelSecondPoly (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)
        (‖p.1 - p.2‖ ^ 2 / t) ≤ 2 := by
      rw [hm, heatKernelSecondPoly_def]
      nlinarith
    have hK0 : 0 ≤ TauCeti.heatKernel t (p.1 - p.2) := (TauCeti.heatKernel_pos ht0 _).le
    rw [iteratedDeriv_two_heatKernel_eq ht0 _]
    calc heatKernelSecondPoly (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)
            (‖p.1 - p.2‖ ^ 2 / t) * TauCeti.heatKernel t (p.1 - p.2) / t ^ 2
        ≤ 2 * TauCeti.heatKernel t (p.1 - p.2) / t ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpoly hK0) (sq_nonneg t)
      _ = (2 / t ^ 2) * TauCeti.heatKernel t (p.1 - p.2) := by ring
  have hHpos : 0 < heatContent Ω t := heatContent_pos_of_isOpen_nonempty hΩopen hΩne hΩbd ht0
  have hstrict :
      2 * (heatContent Ω t / t ^ 2) <
        ((2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) / 2) ^ 2 *
          (heatContent Ω t / t ^ 2) := by
    rw [hm]
    norm_num [t]
    linarith
  exact ⟨hm, hΩopen, hΩne, hΩbd, ht, hle_2.trans_lt hstrict⟩

/-- Concrete non-vacuity sanity check: on `Ω = Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1` at
`t = 8 = 2 * diam(Ω)²`, all `m = 1` hypotheses hold simultaneously and yield positive second
derivative and the `m = 1` first- and second-order bounds. -/
theorem nonvacuity_unitBall_fin_one :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let t : ℝ := 8
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 ∧
      IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
      Metric.diam Ω = 2 ∧ 2 * Metric.diam Ω ^ 2 = t ∧
      0 < heatContent Ω t ∧ 0 < iteratedDeriv 2 (heatContent Ω) t ∧
      deriv (heatContent Ω) t ≤
        -((2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) - 1) / 4) *
          (heatContent Ω t / t) ∧
      ((2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) - 1) / 2) ^ 2 *
          (heatContent Ω t / t ^ 2) ≤
        iteratedDeriv 2 (heatContent Ω) t := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let t : ℝ := 8
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hΩopen : IsOpen Ω := Metric.isOpen_ball
  have hΩne : Ω.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hΩbd : Bornology.IsBounded Ω := Metric.isBounded_ball
  have hdiam : Metric.diam Ω = 2 := by
    simpa [Ω] using Metric.diam_ball_eq (0 : EuclideanSpace ℝ (Fin 1)) zero_le_one
  have ht_eq : 2 * Metric.diam Ω ^ 2 = t := by norm_num [hdiam, t]
  have ht0 : 0 < t := by norm_num [t]
  refine ⟨hm, hΩopen, hΩne, hΩbd, hdiam, ht_eq, ?_, ?_, ?_, ?_⟩
  · exact heatContent_pos_of_isOpen_nonempty hΩopen hΩne hΩbd ht0
  · exact iteratedDeriv_two_heatContent_pos_of_isOpen (by omega) hΩopen hΩne hΩbd ht0
  · exact deriv_heatContent_le_firstOrder_of_isOpen hΩopen hΩne hΩbd (by omega)
      (by nlinarith [ht_eq])
  · exact iteratedDeriv_two_heatContent_ge_of_finrank_one hm hΩopen.measurableSet hΩbd ht0
      ht_eq.le

end SanityAndCounterexample

end Papers.arxiv_2504_19217

end
