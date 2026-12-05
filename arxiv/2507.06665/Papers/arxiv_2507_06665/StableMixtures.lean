module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Karabo Sibisi, "Distributions based
   on Stable Mixtures and Gamma-Stable Convolutions", arXiv:2507.06665,
   https://arxiv.org/abs/2507.06665. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Author: Nomvelo Karabo Sibisi
- Title: Distributions based on Stable Mixtures and Gamma-Stable Convolutions
- Source: arXiv:2507.06665 (v1, 2025-07-09), https://arxiv.org/abs/2507.06665
- Copyright © 2025 Nomvelo Karabo Sibisi, retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ and
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: provided as-is without warranties of any kind (CC BY 4.0, Section 5).
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: nothing here implies endorsement by the original author or licensor.
-/

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2507_06665.StablePollard

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Stable Mixture Distributions, Product Laws, and Pollard Moment Series

This module formalizes (under standard Lean axioms) the general theory of positive stable scale
mixtures from `arXiv:2507.06665v1`: the mixture density
$$h_\alpha(t \mid z) = \int_{(0, \infty)} f_\alpha(t \mid z u)\,dF(u)$$
and induced measure $H_\alpha(\cdot \mid z)$, the distributional product identity and Laplace
transform for $T_{\alpha, z} = S_{\alpha; z} U^{1 / \alpha}$ when $S_{\alpha; z} \sim
F_\alpha(\cdot \mid z)$ and $U \sim F$ are independent positive random variables, Pollard's
moment-weighted inverse-power series expansion of $h_\alpha(t \mid z)$, automatic convergence of
that expansion for bounded-support mixing laws, and a counterexample showing that finite moments of
all orders alone do not suffice for series convergence without moment-growth control.

## Main declarations

- **Mixture density and measure (`Papers.arxiv_2507_06665`)**:
  - `stableMixturePDFReal`, `stableMixturePDF`, `stableMixtureMeasure`: the mixture density
    $h_\alpha(t \mid z)$ and induced measure $H_\alpha(\cdot \mid z)$ on $\mathbb{R}$.
  - `stableMixturePDFReal_withDensity`, `stableMixturePDFReal_dirac`, `stableMixtureMeasure_dirac`:
    specializations to absolutely continuous mixing measures $dF(u) = f(u)\,du$ and Dirac point
    masses $\delta_c$.
  - `integrableOn_posStablePDFReal_Ioi_measure`, `continuousAt_stableMixturePDFReal`,
    `continuousOn_stableMixturePDFReal`, `stableMixturePDFReal_pos_of_pos`,
    `stableMixturePDFReal_pos_iff`, `measurable_stableMixturePDFReal`,
    `integrable_stableMixturePDFReal`: uniform $(0, \infty)$ scale-integrability, continuity and
    strict positivity on $(0, \infty)$, measurability, and global Lebesgue integrability.
- **Product law and Laplace transform (`Papers.arxiv_2507_06665`)**:
  - `map_mul_rpow_posStableMeasure_prod`, `isProbabilityMeasure_stableMixtureMeasure`,
    `setIntegral_stableMixturePDFReal_Ioi`, `IndepFun.hasLaw_mul_rpow_posStable`: pushforward law
    of $(s, u) \mapsto s u^{1 / \alpha}$ and random-variable product law for
    $T_{\alpha, z} = S_{\alpha; z} U^{1 / \alpha}$.
  - `integral_stableMixtureMeasure_eq_setIntegral`, `laplace_stableMixturePDFReal`,
    `integral_exp_neg_mul_stableMixtureMeasure`, `IndepFun.expect_exp_neg_mul_rpow_posStable`:
    density expectation transfer and Laplace transform
    $\mathbb{E}[e^{-x T_{\alpha, z}}] = \mathbb{E}[e^{-z x^\alpha U}]$.
- **Pollard moment series and exponential divergence counterexample (`Papers.arxiv_2507_06665`)**:
  - `pollardMixtureSeriesTerm`, `summable_pollardMixtureMajorant_nat_add_one_iff`,
    `hasSum_stableMixturePDFReal_pollard`, `hasSum_stableMixturePDFReal_pollard_nat_add_one`,
    `stableMixturePDFReal_eq_pollardSeries`,
    `stableMixturePDFReal_eq_pollardSeries_nat_add_one`: repaired Pollard moment series under
    majorant summability.
  - `hasSum_stableMixturePDFReal_pollard_of_bounded`,
    `hasSum_stableMixturePDFReal_pollard_nat_add_one_of_bounded`,
    `stableMixturePDFReal_eq_pollardSeries_nat_add_one_of_bounded`: unconditional Pollard
    moment-series convergence for positive mixing laws of bounded support.
  - `isProbabilityMeasure_gammaMeasure_one_one`, `gammaMeasure_one_one_Iic_zero`,
    `integrable_pow_gammaMeasure_one_one`, `integral_pow_gammaMeasure_one_one`,
    `not_summable_pollardMixtureSeriesTerm_gammaMeasure_one_one`,
    `not_tendsto_partialSums_pollardMixtureSeriesTerm_gammaMeasure_one_one`: divergence of the
    Pollard moment series for `gammaMeasure 1 1` at $\alpha = 1 / 2$ for every $z > 0$ and $t > 0$.

## Source correspondence

In `Integral_Representation_2025.tex` (`arXiv:2507.06665v1`):

- Section 1 (`\label{sec:introduction}`, First Theorem) and Section 3:
  - `\label{eq:intro_rvproduct_density}`, `\label{eq:gen_rvproduct_density}`:
    `stableMixturePDFReal`, `stableMixturePDF`, `stableMixtureMeasure`,
    `stableMixturePDFReal_withDensity`, `stableMixturePDFReal_dirac`, `stableMixtureMeasure_dirac`.
  - `\label{thm:gen_rvproduct}`: `map_mul_rpow_posStableMeasure_prod`,
    `isProbabilityMeasure_stableMixtureMeasure`, `IndepFun.hasLaw_mul_rpow_posStable`,
    `laplace_stableMixturePDFReal`, `integral_exp_neg_mul_stableMixtureMeasure`,
    `IndepFun.expect_exp_neg_mul_rpow_posStable`.
  - `\label{eq:intro_hPollardinfsum}`, `\label{eq:hPollardinfsum}`:
    `pollardMixtureSeriesTerm`, `hasSum_stableMixturePDFReal_pollard`,
    `hasSum_stableMixturePDFReal_pollard_nat_add_one`, `stableMixturePDFReal_eq_pollardSeries`,
    `stableMixturePDFReal_eq_pollardSeries_nat_add_one`,
    `hasSum_stableMixturePDFReal_pollard_of_bounded`,
    `hasSum_stableMixturePDFReal_pollard_nat_add_one_of_bounded`.

## Formalization Notes

- In `\label{cor:hPollardinfsum}` (`\label{eq:hPollardinfsum}`, and
  `\label{eq:intro_hPollardinfsum}` in Section 1) of `arXiv:2507.06665v1`, interchanging the
  integral over $(0, \infty)$ with Pollard's infinite series requires a moment-growth / summability
  condition beyond the existence of finite moments $\{\mu_k\}_{k \ge 0}$ of all orders.
  Specifically, for the standard exponential distribution `gammaMeasure 1 1` ($\mu_k = k!$) and
  $\alpha = 1 / 2$, the odd-index terms of `\label{eq:hPollardinfsum}` have magnitude
  $\pi^{-1} (z / t^{3 / 2}) (z^2 / t)^n \Gamma(n + 3 / 2)$, so the partial sums fail to converge
  for every $z > 0$ and $t > 0$
  (`not_tendsto_partialSums_pollardMixtureSeriesTerm_gammaMeasure_one_one`). Adding the unsigned
  majorant summability condition justifies Fubini/dominated termwise integration
  (`hasSum_stableMixturePDFReal_pollard_nat_add_one`), and this condition holds automatically
  whenever $F$ has bounded support on $(0, \infty)$
  (`hasSum_stableMixturePDFReal_pollard_nat_add_one_of_bounded`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2507_06665

/-! ### Mixture Density, Measure, and Specializations -/

/-- Real-valued mixture density
$h_\alpha(t \mid z) = \int_{(0, \infty)} f_\alpha(t \mid z u)\,dF(u)$ induced by the positive
one-sided $\alpha$-stable density and a mixing measure $F$ on $(0, \infty)$. -/
noncomputable def stableMixturePDFReal (α z : ℝ) (F : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), posStablePDFReal α (z * u) t ∂F
/-- `ℝ≥0∞`-valued Lebesgue density lifting `stableMixturePDFReal α z F`. -/
noncomputable def stableMixturePDF (α z : ℝ) (F : Measure ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (stableMixturePDFReal α z F t)
/-- Measure $H_\alpha(\cdot \mid z)$ on $\mathbb{R}$ with Lebesgue density
`stableMixturePDF α z F`. -/
noncomputable def stableMixtureMeasure (α z : ℝ) (F : Measure ℝ) : Measure ℝ :=
  volume.withDensity (stableMixturePDF α z F)

lemma stableMixturePDFReal_def (α z : ℝ) (F : Measure ℝ) (t : ℝ) :
    stableMixturePDFReal α z F t = ∫ u in Ioi (0 : ℝ), posStablePDFReal α (z * u) t ∂F := rfl
lemma stableMixturePDF_def (α z : ℝ) (F : Measure ℝ) (t : ℝ) :
    stableMixturePDF α z F t = ENNReal.ofReal (stableMixturePDFReal α z F t) := rfl
lemma stableMixtureMeasure_def (α z : ℝ) (F : Measure ℝ) :
    stableMixtureMeasure α z F = volume.withDensity (stableMixturePDF α z F) := rfl

/-- Nonnegativity of `stableMixturePDFReal α z F t` for all parameters. -/
theorem stableMixturePDFReal_nonneg (α z : ℝ) (F : Measure ℝ) (t : ℝ) :
    0 ≤ stableMixturePDFReal α z F t := by
  rw [stableMixturePDFReal_def]; exact integral_nonneg fun u ↦ posStablePDFReal_nonneg α (z * u) t
@[simp, grind =]
theorem toReal_stableMixturePDF (α z : ℝ) (F : Measure ℝ) (t : ℝ) :
    (stableMixturePDF α z F t).toReal = stableMixturePDFReal α z F t :=
  ENNReal.toReal_ofReal (stableMixturePDFReal_nonneg α z F t)
/-- For $0 < \alpha < 1$, `stableMixturePDFReal α z F t` vanishes on $t \le 0$. -/
theorem stableMixturePDFReal_of_nonpos_right {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (z : ℝ) (F : Measure ℝ) {t : ℝ} (ht : t ≤ 0) :
    stableMixturePDFReal α z F t = 0 := by
  rw [stableMixturePDFReal_def]
  exact setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦
    posStablePDFReal_of_nonpos_right hα0 hα1 (z * u) ht
/-- For $0 < \alpha < 1$, `stableMixturePDF α z F t` vanishes on $t \le 0$. -/
theorem stableMixturePDF_of_nonpos_right {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (z : ℝ) (F : Measure ℝ) {t : ℝ} (ht : t ≤ 0) :
    stableMixturePDF α z F t = 0 := by
  rw [stableMixturePDF_def, stableMixturePDFReal_of_nonpos_right hα0 hα1 z F ht,
    ENNReal.ofReal_zero]
@[simp, grind =]
theorem stableMixturePDFReal_zero_scale (α : ℝ) (F : Measure ℝ) (t : ℝ) :
    stableMixturePDFReal α 0 F t = 0 := by simp [stableMixturePDFReal_def]
@[simp, grind =]
theorem stableMixturePDF_zero_scale (α : ℝ) (F : Measure ℝ) (t : ℝ) :
    stableMixturePDF α 0 F t = 0 := by simp [stableMixturePDF_def]
@[simp, grind =]
theorem stableMixtureMeasure_zero_scale (α : ℝ) (F : Measure ℝ) :
    stableMixtureMeasure α 0 F = 0 := by
  have h0 : stableMixturePDF α 0 F = 0 := funext (stableMixturePDF_zero_scale α F)
  rw [stableMixtureMeasure_def, h0, withDensity_zero]

/-- For $0 < \alpha < 1$, `stableMixtureMeasure α z F` assigns zero mass to $(-\infty, 0]$. -/
theorem stableMixtureMeasure_Iic_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (z : ℝ) (F : Measure ℝ) :
    stableMixtureMeasure α z F (Iic 0) = 0 := by
  rw [stableMixtureMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic fun t ht ↦
      stableMixturePDF_of_nonpos_right hα0 hα1 z F ht, lintegral_zero]
/-- Samples from `stableMixtureMeasure α z F` ($0 < \alpha < 1$) are almost everywhere strictly
positive. -/
theorem ae_pos_stableMixtureMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (z : ℝ) (F : Measure ℝ) :
    ∀ᵐ t ∂stableMixtureMeasure α z F, 0 < t := by
  rw [ae_iff]; simpa only [not_lt, ← Iic_def] using stableMixtureMeasure_Iic_zero hα0 hα1 z F
/-- For $0 < \alpha < 1$, `stableMixtureMeasure α z F` coincides with `stableMixturePDF α z F`
weighted against `volume.restrict (Ioi 0)`. -/
theorem stableMixtureMeasure_eq_withDensity_restrict_Ioi {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (z : ℝ) (F : Measure ℝ) :
    stableMixtureMeasure α z F =
      (volume.restrict (Ioi 0)).withDensity (stableMixturePDF α z F) := by
  rw [← restrict_withDensity measurableSet_Ioi, ← stableMixtureMeasure_def]
  refine Measure.ext fun s hs ↦ ?_
  have hsub : s \ Ioi (0 : ℝ) ⊆ Iic 0 := fun _ hx ↦ not_lt.mp hx.2
  rw [Measure.restrict_apply hs, ← measure_inter_add_sdiff s (measurableSet_Ioi (a := (0 : ℝ))),
    measure_mono_null hsub (stableMixtureMeasure_Iic_zero hα0 hα1 z F), add_zero]

/-- Specialization of `stableMixturePDFReal` to an absolutely continuous mixing measure
$dF(u) = f(u)\,du$ with measurable nonnegative Lebesgue density $f$:
$$h_\alpha(t \mid z) = \int_0^\infty f_\alpha(t \mid z u)\,f(u)\,du.$$ -/
theorem stableMixturePDFReal_withDensity (α z : ℝ) {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ u, 0 ≤ f u) (t : ℝ) :
    stableMixturePDFReal α z (volume.withDensity fun u ↦ ENNReal.ofReal (f u)) t =
      ∫ u in Ioi (0 : ℝ), posStablePDFReal α (z * u) t * f u := by
  rw [stableMixturePDFReal_def, restrict_withDensity measurableSet_Ioi,
    TauCeti.Probability.integral_withDensity_ofReal hf_meas.aemeasurable (ae_of_all _ hf_nonneg)]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ mul_comm _ _

/-- Dirac mixing benchmark for `stableMixturePDFReal`: mixing over `Measure.dirac c` for $c > 0$
recovers the rescaled positive stable density `posStablePDFReal α (z * c) t`. -/
theorem stableMixturePDFReal_dirac (α z : ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    stableMixturePDFReal α z (Measure.dirac c) t = posStablePDFReal α (z * c) t := by
  have hrest : (Measure.dirac c).restrict (Ioi 0) = Measure.dirac c := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]; change (Measure.dirac c) (Ioi 0)ᶜ = 0
    rw [Measure.dirac_apply' c measurableSet_Ioi.compl]
    exact indicator_of_notMem (notMem_compl_iff.mpr hc) 1
  rw [stableMixturePDFReal_def, hrest, integral_dirac]
/-- Dirac mixing benchmark for `stableMixtureMeasure`: for $0 < \alpha < 1$, $z > 0$, and $c > 0$,
`stableMixtureMeasure α z (Measure.dirac c)` equals `posStableMeasure α (z * c)`. -/
theorem stableMixtureMeasure_dirac {α z c : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hc : 0 < c) :
    stableMixtureMeasure α z (Measure.dirac c) = posStableMeasure α (z * c) := by
  rw [stableMixtureMeasure_def, posStableMeasure_eq_withDensity hα0 hα1 (mul_pos hz hc)]
  congr 1; ext t; rw [stableMixturePDF_def, stableMixturePDFReal_dirac α z hc t, posStablePDF_def]

/-! ### Uniform Scale Bound, Continuity, Strict Positivity, and Measurability -/

private lemma exists_mul_posStablePDFReal_one_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, s * posStablePDFReal α 1 s ≤ M := by
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_id.mul (continuous_posStablePDFReal α 1)).continuousOn (s := Icc (0 : ℝ) 1))
  have hmaj : Summable fun k : ℕ ↦
      |(1 : ℝ)| ^ k / (k.factorial : ℝ) * (Real.Gamma (α * k + 1) / (1 : ℝ) ^ (α * k + 1)) :=
    summable_pollardMajorant hα0 hα1 1 one_pos
  let C₂ : ℝ := (Real.pi)⁻¹ * ∑' k : ℕ,
    |(1 : ℝ)| ^ k / (k.factorial : ℝ) * (Real.Gamma (α * k + 1) / (1 : ℝ) ^ (α * k + 1))
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
    (tsum_nonneg fun k ↦ by
      have := Real.Gamma_pos_of_pos (by positivity : 0 < α * k + 1); positivity)
  refine ⟨max (max 0 C₁) C₂, le_max_of_le_right hC₂_nn, fun s ↦ ?_⟩
  rcases le_or_gt s 0 with hs0 | hs_pos
  · rw [posStablePDFReal_of_nonpos_right hα0 hα1 1 hs0, mul_zero]
    exact le_max_of_le_left (le_max_left 0 C₁)
  rcases le_or_gt s 1 with hs1 | hs1
  · exact ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hC₁ s ⟨hs_pos.le, hs1⟩)).trans
      (le_max_of_le_left (le_max_right 0 C₁))
  · refine (?_ : s * posStablePDFReal α 1 s ≤ C₂).trans (le_max_right _ _)
    rw [posStablePDFReal_eq_pollardSeries hα0 hα1 one_pos hs_pos, ← tsum_mul_left]
    change (∑' k : ℕ, s * pollardSeriesTerm α 1 s k) ≤ (Real.pi)⁻¹ * ∑' k : ℕ, _
    rw [← tsum_mul_left]
    refine ((summable_pollardSeriesTerm hα0 hα1 1 hs_pos).mul_left s).tsum_le_tsum (fun k ↦ ?_)
      (hmaj.mul_left (Real.pi)⁻¹)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_pos hs_pos, pollardSeriesTerm_def, abs_mul, abs_neg, abs_inv,
      abs_of_pos Real.pi_pos, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, Nat.abs_cast, abs_div,
      abs_of_pos (Real.Gamma_pos_of_pos (by positivity)),
      abs_of_pos (Real.rpow_pos_of_pos hs_pos _), Real.rpow_add hs_pos, Real.rpow_one]
    have hs_ge : (1 : ℝ) ≤ s ^ (α * (k : ℝ)) := Real.one_le_rpow hs1.le (by positivity)
    have hsin : |Real.sin (Real.pi * α * k)| ≤ 1 := Real.abs_sin_le_one _
    calc s * ((Real.pi)⁻¹ * (|(1 : ℝ)| ^ k / (k.factorial : ℝ) * |Real.sin (Real.pi * α * k)| *
            (Real.Gamma (α * k + 1) / (s ^ (α * k) * s))))
        = (Real.pi)⁻¹ * (|(1 : ℝ)| ^ k / (k.factorial : ℝ) * |Real.sin (Real.pi * α * k)| *
            (Real.Gamma (α * k + 1) / s ^ (α * k))) := by field_simp [hs_pos.ne']
      _ ≤ (Real.pi)⁻¹ * (|(1 : ℝ)| ^ k / (k.factorial : ℝ) * 1 *
            (Real.Gamma (α * k + 1) / 1)) := by gcongr
      _ = (Real.pi)⁻¹ * (|(1 : ℝ)| ^ k / (k.factorial : ℝ) *
            (Real.Gamma (α * k + 1) / (1 : ℝ) ^ (α * k + 1))) := by rw [Real.one_rpow, mul_one]

private lemma exists_posStablePDFReal_le_div {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : ℝ) {t : ℝ}, 0 < t → posStablePDFReal α w t ≤ M / t := by
  obtain ⟨M, hM0, hM⟩ := exists_mul_posStablePDFReal_one_le hα0 hα1
  refine ⟨M, hM0, fun w {t} ht ↦ ?_⟩
  rcases le_or_gt w 0 with hw | hw
  · rw [posStablePDFReal_of_nonpos_left α hw t]; exact div_nonneg hM0 ht.le
  · rw [le_div_iff₀' ht, posStablePDFReal_scale hα0 hα1 hw t,
      show t * (posStablePDFReal α 1 (t * w ^ (-1 / α)) * w ^ (-1 / α)) =
        (t * w ^ (-1 / α)) * posStablePDFReal α 1 (t * w ^ (-1 / α)) by ring]
    exact hM (t * w ^ (-1 / α))

private lemma measurable_scale_posStablePDFReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z t : ℝ) :
    Measurable fun u : ℝ ↦ posStablePDFReal α (z * u) t :=
  (measurable_uncurry_posStablePDFReal hα0 hα1).comp
    ((measurable_const.mul measurable_id).prodMk measurable_const)

/-- For $0 < \alpha < 1$, any finite mixing measure $F$, any $z \in \mathbb{R}$, and every
$t \in \mathbb{R}$, the rescaled stable density $u \mapsto f_\alpha(t \mid z u)$ is integrable on
$(0, \infty)$ with respect to $F$. -/
theorem integrableOn_posStablePDFReal_Ioi_measure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (z : ℝ) (F : Measure ℝ) [IsFiniteMeasure F] (t : ℝ) :
    IntegrableOn (fun u : ℝ ↦ posStablePDFReal α (z * u) t) (Ioi 0) F := by
  rcases le_or_gt t 0 with ht | ht
  · exact integrableOn_zero.congr_fun
      (fun u _ ↦ (posStablePDFReal_of_nonpos_right hα0 hα1 (z * u) ht).symm) measurableSet_Ioi
  · obtain ⟨M, _, hM⟩ := exists_posStablePDFReal_le_div hα0 hα1
    refine (integrable_const (M / t)).mono'
      (measurable_scale_posStablePDFReal hα0 hα1 z t).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (posStablePDFReal_nonneg α (z * u) t)]
    exact hM (z * u) ht

/-- Pointwise continuity of `stableMixturePDFReal α z F` at every $t > 0$ for $0 < \alpha < 1$ and
any finite measure $F$. -/
theorem continuousAt_stableMixturePDFReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (z : ℝ) (F : Measure ℝ) [IsFiniteMeasure F] {t : ℝ} (ht : 0 < t) :
    ContinuousAt (stableMixturePDFReal α z F) t := by
  obtain ⟨M, hM0, hM⟩ := exists_posStablePDFReal_le_div hα0 hα1
  have ht2 : 0 < t / 2 := half_pos ht
  refine continuousAt_of_dominated (bound := fun _ : ℝ ↦ M / (t / 2))
    (Eventually.of_forall fun s ↦
      (measurable_scale_posStablePDFReal hα0 hα1 z s).aestronglyMeasurable)
    ?_ (integrable_const _)
    (ae_of_all _ fun u ↦ (continuous_posStablePDFReal α (z * u)).continuousAt)
  filter_upwards [isOpen_Ioi.mem_nhds (half_lt_self ht)] with s hs
  exact ae_of_all _ fun u ↦ by
    rw [Real.norm_of_nonneg (posStablePDFReal_nonneg α (z * u) s)]
    exact (hM (z * u) (ht2.trans hs)).trans (div_le_div_of_nonneg_left hM0 ht2 hs.le)
/-- Continuity of `stableMixturePDFReal α z F` on $(0, \infty)$ for $0 < \alpha < 1$ and any finite
measure $F$. -/
@[fun_prop]
theorem continuousOn_stableMixturePDFReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (z : ℝ) (F : Measure ℝ) [IsFiniteMeasure F] :
    ContinuousOn (stableMixturePDFReal α z F) (Ioi 0) :=
  fun _ ht ↦ (continuousAt_stableMixturePDFReal hα0 hα1 z F ht).continuousWithinAt

private lemma restrict_Ioi_eq_self_of_Iic_eq_zero {F : Measure ℝ} (hF_pos : F (Iic 0) = 0) :
    F.restrict (Ioi 0) = F := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]; simpa only [mem_Ioi, not_lt, ← Iic_def] using hF_pos

/-- Strict positivity of `stableMixturePDFReal α z F t` for $0 < \alpha < 1$, $z > 0$, $t > 0$, and
any probability measure $F$ supported on $(0, \infty)$. -/
theorem stableMixturePDFReal_pos_of_pos {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) {F : Measure ℝ} [IsProbabilityMeasure F] (hF_pos : F (Iic 0) = 0) (ht : 0 < t) :
    0 < stableMixturePDFReal α z F t := by
  rw [stableMixturePDFReal_def, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun u ↦ posStablePDFReal_nonneg α (z * u) t)
    (integrableOn_posStablePDFReal_Ioi_measure hα0 hα1 z F t)]
  have hsupp : Function.support (fun u : ℝ ↦ posStablePDFReal α (z * u) t) ∩ Ioi 0 = Ioi 0 := by
    ext u; simp only [mem_inter_iff, Function.mem_support, mem_Ioi, and_iff_right_iff_imp]
    exact fun hu ↦ ((posStablePDFReal_pos_iff hα0 hα1 (mul_pos hz hu)).mpr ht).ne'
  rw [hsupp, ← Measure.restrict_apply_univ, restrict_Ioi_eq_self_of_Iic_eq_zero hF_pos,
    measure_univ]
  exact zero_lt_one
/-- Strict positivity characterization of `stableMixturePDFReal α z F t` for $0 < \alpha < 1$,
$z > 0$, and any probability measure $F$ supported on $(0, \infty)$. -/
theorem stableMixturePDFReal_pos_iff {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) {F : Measure ℝ} [IsProbabilityMeasure F] (hF_pos : F (Iic 0) = 0) :
    0 < stableMixturePDFReal α z F t ↔ 0 < t := by
  refine ⟨fun hpos ↦ ?_, stableMixturePDFReal_pos_of_pos hα0 hα1 hz hF_pos⟩
  by_contra ht
  exact lt_irrefl 0 (stableMixturePDFReal_of_nonpos_right hα0 hα1 z F (not_lt.mp ht) ▸ hpos)

/-- Borel measurability of `stableMixturePDFReal α z F` for $0 < \alpha < 1$ and any s-finite
measure $F$. -/
@[fun_prop]
theorem measurable_stableMixturePDFReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (z : ℝ) (F : Measure ℝ) [SFinite F] :
    Measurable (stableMixturePDFReal α z F) := by
  have hprod : StronglyMeasurable (fun p : ℝ × ℝ ↦ posStablePDFReal α (z * p.2) p.1) :=
    ((measurable_uncurry_posStablePDFReal hα0 hα1).comp
      ((measurable_const.mul measurable_snd).prodMk measurable_fst)).stronglyMeasurable
  exact hprod.integral_prod_right'.measurable
/-- Borel measurability of `stableMixturePDF α z F` for $0 < \alpha < 1$ and any s-finite measure
$F$. -/
@[fun_prop]
theorem measurable_stableMixturePDF {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (z : ℝ) (F : Measure ℝ) [SFinite F] :
    Measurable (stableMixturePDF α z F) :=
  (measurable_stableMixturePDFReal hα0 hα1 z F).ennreal_ofReal

private lemma lintegral_stableMixturePDF_eq {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (F : Measure ℝ) [IsFiniteMeasure F] :
    ∫⁻ t, stableMixturePDF α z F t = F (Ioi 0) := by
  have hmeas_ker : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (posStablePDFReal α (z * p.2) p.1) :=
    ((measurable_uncurry_posStablePDFReal hα0 hα1).comp
      ((measurable_const.mul measurable_snd).prodMk measurable_fst)).ennreal_ofReal
  have hpt : ∀ t : ℝ, stableMixturePDF α z F t =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (posStablePDFReal α (z * u) t) ∂F := fun t ↦ by
    rw [stableMixturePDF_def, stableMixturePDFReal_def]
    exact ofReal_integral_eq_lintegral_ofReal
      (integrableOn_posStablePDFReal_Ioi_measure hα0 hα1 z F t)
      (ae_of_all _ fun u ↦ posStablePDFReal_nonneg α (z * u) t)
  simp_rw [hpt]; rw [lintegral_lintegral_swap hmeas_ker.aemeasurable]
  have hinner : ∀ u ∈ Ioi (0 : ℝ),
      (∫⁻ t, ENNReal.ofReal (posStablePDFReal α (z * u) t)) = 1 := fun u hu ↦ by
    have _ := isProbabilityMeasure_posStableMeasure hα0 hα1 (z * u)
    have h1 : posStableMeasure α (z * u) univ = 1 := measure_univ
    rwa [posStableMeasure_eq_withDensity hα0 hα1 (mul_pos hz hu),
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner, setLIntegral_one]

/-- Global Lebesgue integrability of `stableMixturePDFReal α z F` on $\mathbb{R}$ for
$0 < \alpha < 1$, $z \in \mathbb{R}$, and any finite mixing measure $F$. -/
theorem integrable_stableMixturePDFReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (z : ℝ) (F : Measure ℝ) [IsFiniteMeasure F] :
    Integrable (stableMixturePDFReal α z F) volume := by
  rcases le_or_gt z 0 with hz | hz
  · have hzero : stableMixturePDFReal α z F = 0 := funext fun t ↦ by
      rw [stableMixturePDFReal_def]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
        posStablePDFReal_of_nonpos_left α (mul_nonpos_of_nonpos_of_nonneg hz (mem_Ioi.mp hu).le) t
    rw [hzero]; exact integrable_zero _ _ _
  · refine ⟨(measurable_stableMixturePDFReal hα0 hα1 z F).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (stableMixturePDFReal_nonneg α z F))]
    change ∫⁻ t, stableMixturePDF α z F t < ⊤
    rw [lintegral_stableMixturePDF_eq hα0 hα1 hz F]; exact measure_lt_top F (Ioi 0)

/-! ### Product Law and Laplace Transform for $S_{\alpha; z} U^{1 / \alpha}$ -/

/-- Pushforward law of $(s, u) \mapsto s u^{1 / \alpha}$ under the product of `posStableMeasure α z`
($0 < \alpha < 1$, $z > 0$) and a probability measure $F$ supported on $(0, \infty)$: it equals
`stableMixtureMeasure α z F`. -/
theorem map_mul_rpow_posStableMeasure_prod {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) {F : Measure ℝ} [IsProbabilityMeasure F] (hF_pos : F (Iic 0) = 0) :
    (((posStableMeasure α z).prod F).map (fun p : ℝ × ℝ ↦ p.1 * p.2 ^ (1 / α))) =
      stableMixtureMeasure α z F := by
  let _ := isProbabilityMeasure_posStableMeasure hα0 hα1 z
  let φ : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2 ^ (1 / α)
  have hφ : Measurable φ := measurable_fst.mul (measurable_snd.pow_const (1 / α))
  ext S hS
  have hInd : Measurable ((φ ⁻¹' S).indicator (1 : ℝ × ℝ → ℝ≥0∞)) :=
    measurable_const.indicator (hφ hS)
  rw [Measure.map_apply hφ hS, ← lintegral_indicator_one (hφ hS),
    lintegral_prod_symm _ hInd.aemeasurable]
  conv_lhs => rw [← restrict_Ioi_eq_self_of_Iic_eq_zero hF_pos]
  have hslice : ∀ u ∈ Ioi (0 : ℝ),
      (∫⁻ s, (φ ⁻¹' S).indicator 1 (s, u) ∂posStableMeasure α z) =
        ∫⁻ t, S.indicator (fun t ↦ ENNReal.ofReal (posStablePDFReal α (z * u) t)) t := by
    intro u hu
    let ψ : ℝ → ℝ := fun s ↦ u ^ (1 / α) * s
    have hψ : Measurable ψ := measurable_const.mul measurable_id
    have h1 : (fun s : ℝ ↦ (φ ⁻¹' S).indicator (1 : ℝ × ℝ → ℝ≥0∞) (s, u)) =
        (ψ ⁻¹' S).indicator 1 := funext fun s ↦ by
      by_cases hs : ψ s ∈ S
      · have hsφ : (s, u) ∈ φ ⁻¹' S := by simpa only [mem_preimage, φ, ψ, mul_comm] using hs
        rw [indicator_of_mem hsφ, indicator_of_mem (mem_preimage.mpr hs), Pi.one_apply,
          Pi.one_apply]
      · have hsφ : (s, u) ∉ φ ⁻¹' S := by simpa only [mem_preimage, φ, ψ, mul_comm] using hs
        rw [indicator_of_notMem hsφ, indicator_of_notMem (mt mem_preimage.mp hs)]
    rw [h1, lintegral_indicator_one (hψ hS), ← Measure.map_apply hψ hS,
      posStableMeasure_map_scale_mul hα0 hα1 hz hu,
      posStableMeasure_eq_withDensity hα0 hα1 (mul_pos hz hu),
      withDensity_apply _ hS, ← lintegral_indicator hS]; rfl
  have hswap_meas : Measurable (Function.uncurry fun u t : ℝ ↦
      S.indicator (fun t ↦ ENNReal.ofReal (posStablePDFReal α (z * u) t)) t) :=
    (((measurable_uncurry_posStablePDFReal hα0 hα1).comp
      ((measurable_const.mul measurable_fst).prodMk measurable_snd)).ennreal_ofReal).indicator
      (hS.preimage measurable_snd)
  rw [setLIntegral_congr_fun measurableSet_Ioi hslice,
    lintegral_lintegral_swap hswap_meas.aemeasurable,
    stableMixtureMeasure_def, withDensity_apply _ hS, ← lintegral_indicator hS]
  refine lintegral_congr fun t ↦ ?_
  by_cases htS : t ∈ S
  · simp only [indicator_of_mem htS, stableMixturePDF_def, stableMixturePDFReal_def]
    exact (ofReal_integral_eq_lintegral_ofReal
      (integrableOn_posStablePDFReal_Ioi_measure hα0 hα1 z F t)
      (ae_of_all _ fun u ↦ posStablePDFReal_nonneg α (z * u) t)).symm
  · simp [indicator_of_notMem htS]

/-- For $0 < \alpha < 1$, $z > 0$, and any probability measure $F$ supported on $(0, \infty)$,
`stableMixtureMeasure α z F` is a probability measure. -/
theorem isProbabilityMeasure_stableMixtureMeasure {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) {F : Measure ℝ} [IsProbabilityMeasure F] (hF_pos : F (Iic 0) = 0) :
    IsProbabilityMeasure (stableMixtureMeasure α z F) where
  measure_univ := by
    rw [stableMixtureMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_stableMixturePDF_eq hα0 hα1 hz F, ← Measure.restrict_apply_univ,
      restrict_Ioi_eq_self_of_Iic_eq_zero hF_pos, measure_univ]
/-- Integration against `stableMixtureMeasure α z F` ($0 < \alpha < 1$, `[SFinite F]`) reduces to a
half-line Lebesgue integral against `stableMixturePDFReal α z F`. -/
theorem integral_stableMixtureMeasure_eq_setIntegral {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (z : ℝ) (F : Measure ℝ) [SFinite F] (g : ℝ → ℝ) :
    ∫ t, g t ∂stableMixtureMeasure α z F =
      ∫ t in Ioi (0 : ℝ), g t * stableMixturePDFReal α z F t := by
  rw [stableMixtureMeasure_eq_withDensity_restrict_Ioi hα0 hα1 z F,
    show stableMixturePDF α z F = fun t ↦ ENNReal.ofReal (stableMixturePDFReal α z F t) from rfl,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_stableMixturePDFReal hα0 hα1 z F).aemeasurable
      (ae_of_all _ (stableMixturePDFReal_nonneg α z F))]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
/-- Half-line normalization $\int_0^\infty h_\alpha(t \mid z)\,dt = 1$ for $0 < \alpha < 1$,
$z > 0$, and any probability measure $F$ supported on $(0, \infty)$. -/
theorem setIntegral_stableMixturePDFReal_Ioi {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) {F : Measure ℝ} [IsProbabilityMeasure F] (hF_pos : F (Iic 0) = 0) :
    ∫ t in Ioi (0 : ℝ), stableMixturePDFReal α z F t = 1 := by
  let _ := isProbabilityMeasure_stableMixtureMeasure hα0 hα1 hz hF_pos
  have h := (integral_stableMixtureMeasure_eq_setIntegral hα0 hα1 z F (fun _ ↦ (1 : ℝ))).symm
  simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    one_mul] using h

/-- Law of the product $S U^{1 / \alpha}$ for independent random variables $S \sim F_\alpha(\cdot
\mid z)$ ($0 < \alpha < 1$, $z > 0$) and $U \sim F$ with $F$ a probability measure supported on
$(0, \infty)$. -/
theorem IndepFun.hasLaw_mul_rpow_posStable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S U : Ω → ℝ}
    {α z : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hSU : IndepFun S U P) (hS : HasLaw S (posStableMeasure α z) P) (hU : HasLaw U F P)
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hF_pos : F (Iic 0) = 0) :
    HasLaw (fun ω ↦ S ω * U ω ^ (1 / α)) (stableMixtureMeasure α z F) P := by
  let _ := isProbabilityMeasure_posStableMeasure hα0 hα1 z
  let _ := hU.isProbabilityMeasure
  exact HasLaw.fun_comp
    ⟨(measurable_fst.mul (measurable_snd.pow_const (1 / α))).aemeasurable,
      map_mul_rpow_posStableMeasure_prod hα0 hα1 hz hF_pos⟩
    ((indepFun_iff_hasLaw_prodMk_prod hS hU).mp hSU)

/-- Unilateral Laplace transform of `stableMixturePDFReal`: for $0 < \alpha < 1$, $z > 0$,
$x \ge 0$, and any probability measure $F$ supported on $(0, \infty)$,
$$\int_0^\infty e^{-x t} h_\alpha(t \mid z)\,dt = \int_{\mathbb{R}} e^{-z x^\alpha u}\,dF(u).$$ -/
theorem laplace_stableMixturePDFReal {α z x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) {F : Measure ℝ} [IsProbabilityMeasure F] (hF_pos : F (Iic 0) = 0)
    (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * stableMixturePDFReal α z F t =
      ∫ u, Real.exp (-(z * x ^ α * u)) ∂F := by
  have hint_lhs : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(x * t)) * stableMixturePDFReal α z F t) (Ioi 0) volume := by
    refine (integrable_stableMixturePDFReal hα0 hα1 z F).integrableOn.mono'
      ((Measurable.exp (measurable_const.mul measurable_id).neg).mul
        (measurable_stableMixturePDFReal hα0 hα1 z F)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (stableMixturePDFReal_nonneg _ _ _ _))]
    exact mul_le_of_le_one_left (stableMixturePDFReal_nonneg α z F t)
      (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp ht]))
  have hint_rhs : Integrable (fun u : ℝ ↦ Real.exp (-(z * x ^ α * u))) (F.restrict (Ioi 0)) := by
    refine (integrable_const (1 : ℝ)).mono'
      (Measurable.exp (measurable_const.mul measurable_id).neg).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hnn := mul_nonneg (mul_nonneg hz.le (Real.rpow_nonneg hx α)) (mem_Ioi.mp hu).le
    exact Real.exp_le_one_iff.mpr (by linarith)
  conv_rhs => rw [← restrict_Ioi_eq_self_of_Iic_eq_zero hF_pos]
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le (stableMixturePDFReal_nonneg _ _ _ _))
      hint_lhs.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hint_rhs.aestronglyMeasurable]
  congr 1
  have hker_meas : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (-(x * p.1)) * posStablePDFReal α (z * p.2) p.1) :=
    ((Measurable.exp (measurable_const.mul measurable_fst).neg).mul
      ((measurable_uncurry_posStablePDFReal hα0 hα1).comp
        ((measurable_const.mul measurable_snd).prodMk measurable_fst))).ennreal_ofReal
  have hpt : ∀ t : ℝ, ENNReal.ofReal (Real.exp (-(x * t)) * stableMixturePDFReal α z F t) =
      ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(x * t)) * posStablePDFReal α (z * u) t) ∂F := fun t ↦ by
    rw [stableMixturePDFReal_def, ← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_posStablePDFReal_Ioi_measure hα0 hα1 z F t).const_mul _)
      (ae_of_all _ fun u ↦ mul_nonneg (Real.exp_pos _).le (posStablePDFReal_nonneg _ _ _))
  simp_rw [hpt]; rw [lintegral_lintegral_swap hker_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hzu : 0 < z * u := mul_pos hz hu
  have hint_t : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(x * t)) * posStablePDFReal α (z * u) t) (Ioi 0) volume := by
    refine (integrableOn_posStablePDFReal α (z * u)).mono'
      ((Measurable.exp (measurable_const.mul measurable_id).neg).mul
        (measurable_posStablePDFReal α (z * u))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (posStablePDFReal_nonneg _ _ _))]
    exact mul_le_of_le_one_left (posStablePDFReal_nonneg _ _ _)
      (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp ht]))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_t
    (ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le (posStablePDFReal_nonneg _ _ _)),
    laplace_posStablePDFReal hα0 hα1 hzu hx, show -(z * u * x ^ α) = -(z * x ^ α * u) by ring]

/-- Laplace-Stieltjes transform of `stableMixtureMeasure`: for $0 < \alpha < 1$, $z > 0$,
$x \ge 0$, and any probability measure $F$ supported on $(0, \infty)$,
$$\int_{\mathbb{R}} e^{-x t}\,dH_\alpha(t \mid z) = \int_{\mathbb{R}} e^{-z x^\alpha u}\,dF(u).$$ -/
theorem integral_exp_neg_mul_stableMixtureMeasure {α z x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    {F : Measure ℝ} [IsProbabilityMeasure F] (hF_pos : F (Iic 0) = 0) (hx : 0 ≤ x) :
    ∫ t, Real.exp (-(x * t)) ∂stableMixtureMeasure α z F =
      ∫ u, Real.exp (-(z * x ^ α * u)) ∂F := by
  rw [integral_stableMixtureMeasure_eq_setIntegral hα0 hα1 z F,
    laplace_stableMixturePDFReal hα0 hα1 hz hF_pos hx]
/-- Laplace transform identity $\mathbb{E}[e^{-x S U^{1 / \alpha}}] = \mathbb{E}[e^{-z x^\alpha U}]$
($x \ge 0$) for independent random variables $S \sim F_\alpha(\cdot \mid z)$ ($0 < \alpha < 1$,
$z > 0$) and $U \sim F$ with $F$ a probability measure supported on $(0, \infty)$. -/
theorem IndepFun.expect_exp_neg_mul_rpow_posStable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S U : Ω → ℝ}
    {α z x : ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hSU : IndepFun S U P) (hS : HasLaw S (posStableMeasure α z) P) (hU : HasLaw U F P)
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hF_pos : F (Iic 0) = 0) (hx : 0 ≤ x) :
    ∫ ω, Real.exp (-(x * (S ω * U ω ^ (1 / α)))) ∂P =
      ∫ ω, Real.exp (-(z * x ^ α * U ω)) ∂P := by
  have hT := IndepFun.hasLaw_mul_rpow_posStable hSU hS hU hα0 hα1 hz hF_pos
  have h1 := hT.integral_comp (f := fun t : ℝ ↦ Real.exp (-(x * t))) (by fun_prop)
  have h2 := hU.integral_comp (f := fun u : ℝ ↦ Real.exp (-(z * x ^ α * u))) (by fun_prop)
  dsimp only [Function.comp_def] at h1 h2
  rw [h1, integral_exp_neg_mul_stableMixtureMeasure hα0 hα1 hz hF_pos hx, ← h2]

/-! ### Pollard Moment-Series Representation and Bounded-Support Specialization -/

/-- The $k$-th term of Pollard's moment-weighted inverse-power series for a stable mixture density:
$-\pi^{-1} ((-z)^k / k!) \sin(\pi \alpha k) (\Gamma(\alpha k + 1) / t^{\alpha k + 1}) \mu_k$. -/
noncomputable def pollardMixtureSeriesTerm (α z t : ℝ) (μ : ℕ → ℝ) (k : ℕ) : ℝ :=
  -(Real.pi)⁻¹ * ((-z) ^ k / (k.factorial : ℝ) * Real.sin (Real.pi * α * k) *
    (Real.Gamma (α * k + 1) / t ^ (α * k + 1)) * μ k)
lemma pollardMixtureSeriesTerm_def (α z t : ℝ) (μ : ℕ → ℝ) (k : ℕ) :
    pollardMixtureSeriesTerm α z t μ k = -(Real.pi)⁻¹ *
      ((-z) ^ k / (k.factorial : ℝ) * Real.sin (Real.pi * α * k) *
        (Real.Gamma (α * k + 1) / t ^ (α * k + 1)) * μ k) := rfl
/-- Factorization of `pollardMixtureSeriesTerm` into `pollardSeriesTerm` times the $k$-th moment
$\mu_k$. -/
theorem pollardMixtureSeriesTerm_eq_mul (α z t : ℝ) (μ : ℕ → ℝ) (k : ℕ) :
    pollardMixtureSeriesTerm α z t μ k = pollardSeriesTerm α z t k * μ k := by
  rw [pollardMixtureSeriesTerm_def, pollardSeriesTerm_def]; ring
@[simp, grind =]
theorem pollardMixtureSeriesTerm_zero (α z t : ℝ) (μ : ℕ → ℝ) :
    pollardMixtureSeriesTerm α z t μ 0 = 0 := by
  rw [pollardMixtureSeriesTerm_eq_mul, pollardSeriesTerm_zero, zero_mul]

private lemma pollardSeriesTerm_mul_scale (α z u t : ℝ) (k : ℕ) :
    pollardSeriesTerm α (z * u) t k = pollardSeriesTerm α z t k * u ^ k := by
  rw [pollardSeriesTerm_def, pollardSeriesTerm_def, show -(z * u) = -z * u by ring, mul_pow]; ring

/-- Equivalence between shifted ($k + 1$) and unshifted ($k$) summability of the unsigned majorant
for Pollard's moment-weighted mixture series. -/
theorem summable_pollardMixtureMajorant_nat_add_one_iff (α z t : ℝ) (F : Measure ℝ) :
    Summable (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1).factorial : ℝ) *
        (Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1) / t ^ (α * ((k + 1 : ℕ) : ℝ) + 1)) *
        ∫ u, u ^ (k + 1) ∂F) ↔
      Summable (fun k : ℕ ↦ z ^ k / (k.factorial : ℝ) *
        (Real.Gamma (α * k + 1) / t ^ (α * k + 1)) * ∫ u, u ^ k ∂F) :=
  summable_nat_add_iff (f := fun k : ℕ ↦ z ^ k / (k.factorial : ℝ) *
    (Real.Gamma (α * k + 1) / t ^ (α * k + 1)) * ∫ u, u ^ k ∂F) 1

/-- Convergent Pollard moment-series representation (indexed from $k = 0$) of
`stableMixturePDFReal α z F t` for $0 < \alpha < 1$, $z > 0$, $t > 0$, and a measure $F$ supported
on $(0, \infty)$ with finite moments of all orders satisfying the unsigned majorant summability
condition. -/
theorem hasSum_stableMixturePDFReal_pollard {α z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t)
    {F : Measure ℝ} (hF_pos : F (Iic 0) = 0)
    (hF_mom : ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ k) F)
    (hsum : Summable (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1).factorial : ℝ) *
      (Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1) / t ^ (α * ((k + 1 : ℕ) : ℝ) + 1)) *
      ∫ u, u ^ (k + 1) ∂F)) :
    HasSum (pollardMixtureSeriesTerm α z t (fun k ↦ ∫ u, u ^ k ∂F))
      (stableMixturePDFReal α z F t) := by
  have hrest : F.restrict (Ioi 0) = F := restrict_Ioi_eq_self_of_Iic_eq_zero hF_pos
  have hsum0 := (summable_pollardMixtureMajorant_nat_add_one_iff α z t F).mp hsum
  let G : ℕ → ℝ → ℝ := fun k u ↦ pollardSeriesTerm α z t k * u ^ k
  have hG_int : ∀ k : ℕ, IntegrableOn (G k) (Ioi 0) F := fun k ↦ by
    rw [IntegrableOn, hrest]; exact (hF_mom k).const_mul (pollardSeriesTerm α z t k)
  have hG_norm : Summable fun k : ℕ ↦ ∫ u in Ioi (0 : ℝ), ‖G k u‖ ∂F := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (hsum0.mul_left (Real.pi)⁻¹)
    have hnorm_eq : (∫ u in Ioi (0 : ℝ), ‖G k u‖ ∂F) =
        |pollardSeriesTerm α z t k| * ∫ u, u ^ k ∂F := by
      have hcongr : (∫ u in Ioi (0 : ℝ), ‖G k u‖ ∂F) =
          ∫ u in Ioi (0 : ℝ), |pollardSeriesTerm α z t k| * u ^ k ∂F :=
        setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
          dsimp only [G]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (mem_Ioi.mp hu).le k)]
      rw [hcongr, integral_const_mul, hrest]
    have hmom_nn : 0 ≤ ∫ u, u ^ k ∂F := by
      rw [← hrest]; exact setIntegral_nonneg measurableSet_Ioi fun u hu ↦ pow_nonneg hu.le k
    have hterm_le : |pollardSeriesTerm α z t k| ≤
        (Real.pi)⁻¹ * (z ^ k / (k.factorial : ℝ) *
          (Real.Gamma (α * k + 1) / t ^ (α * k + 1))) := by
      rw [pollardSeriesTerm_def, abs_mul, abs_neg, abs_inv, abs_of_pos Real.pi_pos, abs_mul,
        abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos hz, Nat.abs_cast, abs_div,
        abs_of_pos (Real.Gamma_pos_of_pos (by positivity)),
        abs_of_pos (Real.rpow_pos_of_pos ht _)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
      calc z ^ k / (k.factorial : ℝ) * |Real.sin (Real.pi * α * k)| *
              (Real.Gamma (α * k + 1) / t ^ (α * k + 1))
          ≤ z ^ k / (k.factorial : ℝ) * 1 *
              (Real.Gamma (α * k + 1) / t ^ (α * k + 1)) := by
            gcongr; exact Real.abs_sin_le_one _
        _ = z ^ k / (k.factorial : ℝ) * (Real.Gamma (α * k + 1) / t ^ (α * k + 1)) := by ring
    rw [hnorm_eq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hterm_le hmom_nn
  have htsum := hasSum_integral_of_summable_integral_norm hG_int hG_norm
  have hpt : ∀ u ∈ Ioi (0 : ℝ), ∑' k : ℕ, G k u = posStablePDFReal α (z * u) t := fun u hu ↦ by
    simp_rw [G, ← pollardSeriesTerm_mul_scale]
    exact (posStablePDFReal_eq_pollardSeries hα0 hα1 (mul_pos hz hu) ht).symm
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, ← stableMixturePDFReal_def] at htsum
  refine htsum.congr_fun fun k ↦ ?_
  dsimp only [G]; rw [integral_const_mul, hrest, pollardMixtureSeriesTerm_eq_mul]

/-- Convergent Pollard moment-series representation starting at $k = 1$ (`k + 1` for `k : ℕ`) of
`stableMixturePDFReal α z F t` under the unsigned majorant summability condition. -/
theorem hasSum_stableMixturePDFReal_pollard_nat_add_one {α z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t)
    {F : Measure ℝ} (hF_pos : F (Iic 0) = 0)
    (hF_mom : ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ k) F)
    (hsum : Summable (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1).factorial : ℝ) *
      (Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1) / t ^ (α * ((k + 1 : ℕ) : ℝ) + 1)) *
      ∫ u, u ^ (k + 1) ∂F)) :
    HasSum (fun k : ℕ ↦ pollardMixtureSeriesTerm α z t (fun m ↦ ∫ u, u ^ m ∂F) (k + 1))
      (stableMixturePDFReal α z F t) := by
  have h := (hasSum_nat_add_iff' 1).mpr
    (hasSum_stableMixturePDFReal_pollard hα0 hα1 hz ht hF_pos hF_mom hsum)
  simpa [Finset.sum_range_one, pollardMixtureSeriesTerm_zero] using h
/-- `tsum` Pollard moment-series representation indexed from $k = 0$ for `stableMixturePDFReal`
under the unsigned majorant summability condition. -/
theorem stableMixturePDFReal_eq_pollardSeries {α z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t)
    {F : Measure ℝ} (hF_pos : F (Iic 0) = 0)
    (hF_mom : ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ k) F)
    (hsum : Summable (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1).factorial : ℝ) *
      (Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1) / t ^ (α * ((k + 1 : ℕ) : ℝ) + 1)) *
      ∫ u, u ^ (k + 1) ∂F)) :
    stableMixturePDFReal α z F t =
      ∑' k : ℕ, pollardMixtureSeriesTerm α z t (fun m ↦ ∫ u, u ^ m ∂F) k :=
  (hasSum_stableMixturePDFReal_pollard hα0 hα1 hz ht hF_pos hF_mom hsum).tsum_eq.symm
/-- `tsum` Pollard moment-series representation indexed from $k = 1$ (`k + 1` for `k : ℕ`) for
`stableMixturePDFReal` under the unsigned majorant summability condition:
$$h_\alpha(t \mid z) = -\frac{1}{\pi} \sum_{k=1}^\infty \frac{(-z)^k}{k!} \sin(\pi \alpha k)
\frac{\Gamma(\alpha k + 1)}{t^{\alpha k + 1}}\,\mu_k.$$ -/
theorem stableMixturePDFReal_eq_pollardSeries_nat_add_one {α z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t)
    {F : Measure ℝ} (hF_pos : F (Iic 0) = 0)
    (hF_mom : ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ k) F)
    (hsum : Summable (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1).factorial : ℝ) *
      (Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1) / t ^ (α * ((k + 1 : ℕ) : ℝ) + 1)) *
      ∫ u, u ^ (k + 1) ∂F)) :
    stableMixturePDFReal α z F t =
      ∑' k : ℕ, pollardMixtureSeriesTerm α z t (fun m ↦ ∫ u, u ^ m ∂F) (k + 1) :=
  (hasSum_stableMixturePDFReal_pollard_nat_add_one hα0 hα1 hz ht hF_pos hF_mom hsum).tsum_eq.symm

private lemma ae_mem_Ioc_of_bounded {F : Measure ℝ} (hF_pos : F (Iic 0) = 0)
    {M : ℝ} (hFM : F (Ioi M) = 0) :
    ∀ᵐ u ∂F, u ∈ Ioc 0 M := by
  rw [ae_iff]
  have hcompl : {u : ℝ | u ∉ Ioc 0 M} = Iic 0 ∪ Ioi M := by
    ext u; simp only [mem_ofPred_eq, mem_Ioc, not_and_or, not_lt, not_le, mem_union, mem_Iic,
      mem_Ioi]
  rw [hcompl]
  exact nonpos_iff_eq_zero.mp ((measure_union_le (Iic 0) (Ioi M)).trans (by simp [hF_pos, hFM]))

/-- Unconditional Pollard moment-series representation (indexed from $k = 0$) for any probability
measure $F$ supported on $(0, M]$ for some $M > 0$, valid for all $0 < \alpha < 1$, $z > 0$, and
$t > 0$. -/
theorem hasSum_stableMixturePDFReal_pollard_of_bounded {α z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t)
    {F : Measure ℝ} [IsProbabilityMeasure F] (hF_pos : F (Iic 0) = 0)
    (hbdd : ∃ M > 0, F (Ioi M) = 0) :
    HasSum (pollardMixtureSeriesTerm α z t (fun k ↦ ∫ u, u ^ k ∂F))
      (stableMixturePDFReal α z F t) := by
  obtain ⟨M, hM, hFM⟩ := hbdd
  have hae : ∀ᵐ u ∂F, u ∈ Ioc 0 M := ae_mem_Ioc_of_bounded hF_pos hFM
  have hF_mom : ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ k) F := fun k ↦ by
    refine (integrable_const (M ^ k)).mono' (measurable_id.pow_const k).aestronglyMeasurable ?_
    filter_upwards [hae] with u hu
    rw [Real.norm_of_nonneg (pow_nonneg hu.1.le k)]; exact pow_le_pow_left₀ hu.1.le hu.2 k
  have hmom_le : ∀ k : ℕ, ∫ u, u ^ k ∂F ≤ M ^ k := fun k ↦
    (integral_mono_ae (hF_mom k) (integrable_const _)
      (hae.mono fun u hu ↦ pow_le_pow_left₀ hu.1.le hu.2 k)).trans_eq (by simp)
  have hsum : Summable (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1).factorial : ℝ) *
      (Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1) / t ^ (α * ((k + 1 : ℕ) : ℝ) + 1)) *
      ∫ u, u ^ (k + 1) ∂F) := by
    rw [summable_pollardMixtureMajorant_nat_add_one_iff]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by have := Real.Gamma_pos_of_pos (by positivity : 0 < α * k + 1);
                              positivity)
        (integral_nonneg_of_ae (hae.mono fun u hu ↦ pow_nonneg hu.1.le k)))
      (fun k ↦ ?_) (summable_pollardMajorant hα0 hα1 (z * M) ht)
    have hc_nn : 0 ≤ z ^ k / (k.factorial : ℝ) * (Real.Gamma (α * k + 1) / t ^ (α * k + 1)) := by
      have := Real.Gamma_pos_of_pos (by positivity : 0 < α * k + 1); positivity
    calc z ^ k / (k.factorial : ℝ) * (Real.Gamma (α * k + 1) / t ^ (α * k + 1)) * ∫ u, u ^ k ∂F
        ≤ z ^ k / (k.factorial : ℝ) * (Real.Gamma (α * k + 1) / t ^ (α * k + 1)) * M ^ k :=
          mul_le_mul_of_nonneg_left (hmom_le k) hc_nn
      _ = |z * M| ^ k / (k.factorial : ℝ) * (Real.Gamma (α * k + 1) / t ^ (α * k + 1)) := by
          rw [abs_of_pos (mul_pos hz hM), mul_pow]; ring
  exact hasSum_stableMixturePDFReal_pollard hα0 hα1 hz ht hF_pos hF_mom hsum
/-- Unconditional Pollard moment-series representation starting at $k = 1$ (`k + 1` for `k : ℕ`) for
any probability measure $F$ supported on $(0, M]$ for some $M > 0$. -/
theorem hasSum_stableMixturePDFReal_pollard_nat_add_one_of_bounded {α z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t)
    {F : Measure ℝ} [IsProbabilityMeasure F] (hF_pos : F (Iic 0) = 0)
    (hbdd : ∃ M > 0, F (Ioi M) = 0) :
    HasSum (fun k : ℕ ↦ pollardMixtureSeriesTerm α z t (fun m ↦ ∫ u, u ^ m ∂F) (k + 1))
      (stableMixturePDFReal α z F t) := by
  have h := (hasSum_nat_add_iff' 1).mpr
    (hasSum_stableMixturePDFReal_pollard_of_bounded hα0 hα1 hz ht hF_pos hbdd)
  simpa [Finset.sum_range_one, pollardMixtureSeriesTerm_zero] using h
/-- Unconditional `tsum` Pollard moment-series identity indexed from $k = 1$ (`k + 1` for `k : ℕ`)
for any probability measure $F$ supported on $(0, M]$ for some $M > 0$. -/
theorem stableMixturePDFReal_eq_pollardSeries_nat_add_one_of_bounded {α z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t)
    {F : Measure ℝ} [IsProbabilityMeasure F] (hF_pos : F (Iic 0) = 0)
    (hbdd : ∃ M > 0, F (Ioi M) = 0) :
    stableMixturePDFReal α z F t =
      ∑' k : ℕ, pollardMixtureSeriesTerm α z t (fun m ↦ ∫ u, u ^ m ∂F) (k + 1) :=
  (hasSum_stableMixturePDFReal_pollard_nat_add_one_of_bounded
    hα0 hα1 hz ht hF_pos hbdd).tsum_eq.symm

/-! ### Exponential Mixing Divergence Counterexample at $\alpha = 1 / 2$ -/

/-- `gammaMeasure 1 1` (the standard exponential distribution on $(0, \infty)$) is a probability
measure. -/
theorem isProbabilityMeasure_gammaMeasure_one_one :
    IsProbabilityMeasure (gammaMeasure 1 1) :=
  isProbabilityMeasure_gammaMeasure one_pos one_pos
/-- `gammaMeasure 1 1` assigns zero mass to $(-\infty, 0]$. -/
theorem gammaMeasure_one_one_Iic_zero :
    gammaMeasure 1 1 (Iic 0) = 0 := by
  have h := TauCeti.Probability.ae_pos_gammaMeasure 1 1
  rw [ae_iff] at h; simpa only [not_lt, ← Iic_def] using h
/-- `gammaMeasure 1 1` has finite raw moments of all nonnegative integer orders. -/
theorem integrable_pow_gammaMeasure_one_one :
    ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ k) (gammaMeasure 1 1) := fun k ↦
  ((TauCeti.Probability.integrable_rpow_gammaMeasure_iff one_pos one_pos (k : ℝ)).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) k])).congr (ae_of_all _ fun u ↦ Real.rpow_natCast u k)
/-- The $k$-th raw moment of `gammaMeasure 1 1` equals $k!$. -/
theorem integral_pow_gammaMeasure_one_one (k : ℕ) :
    ∫ u, u ^ k ∂gammaMeasure 1 1 = (k.factorial : ℝ) := by
  rw [TauCeti.Probability.integral_pow_gammaMeasure one_pos one_pos k, Real.Gamma_one, one_pow,
    mul_one, div_one, add_comm, Real.Gamma_nat_eq_factorial]

private lemma abs_sin_pi_half_mul_odd (n : ℕ) :
    |Real.sin (Real.pi * (1 / 2) * ((2 * n + 1 : ℕ) : ℝ))| = 1 := by
  induction n with
  | zero =>
    rw [show Real.pi * (1 / 2) * ((2 * 0 + 1 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring,
      Real.sin_pi_div_two, abs_one]
  | succ n ih =>
    rw [show Real.pi * (1 / 2) * ((2 * (n + 1) + 1 : ℕ) : ℝ) =
        Real.pi * (1 / 2) * ((2 * n + 1 : ℕ) : ℝ) + Real.pi by push_cast; ring,
      Real.sin_add_pi, abs_neg, ih]

private lemma factorial_mul_Gamma_three_halves_le (n : ℕ) :
    (n.factorial : ℝ) * Real.Gamma (3 / 2) ≤ Real.Gamma ((n : ℝ) + 3 / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℝ) + 3 / 2 = ((n : ℝ) + 3 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity), Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    exact mul_le_mul (by push_cast; linarith) ih (by positivity) (by positivity)

private lemma abs_pollardMixtureSeriesTerm_gamma_odd {z t : ℝ} (hz : 0 < z) (ht : 0 < t) (n : ℕ) :
    |pollardMixtureSeriesTerm (1 / 2) z t
        (fun m ↦ ∫ u, u ^ m ∂gammaMeasure 1 1) (2 * n + 1)| =
      (Real.pi)⁻¹ * (z / t ^ (3 / 2 : ℝ)) * (z ^ 2 / t) ^ n * Real.Gamma ((n : ℝ) + 3 / 2) := by
  have hfac_ne : (((2 * n + 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (2 * n + 1).factorial_ne_zero
  have hexp : (1 / 2 : ℝ) * ((2 * n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 3 / 2 := by push_cast; ring
  have hpow_z : z ^ (2 * n + 1) = z * (z ^ 2) ^ n := by rw [pow_add, pow_mul, pow_one]; ring
  have hpow_t : t ^ ((n : ℝ) + 3 / 2) = t ^ n * t ^ (3 / 2 : ℝ) := by
    rw [Real.rpow_add ht, Real.rpow_natCast]
  rw [pollardMixtureSeriesTerm_def, integral_pow_gammaMeasure_one_one,
    abs_mul, abs_neg, abs_inv, abs_of_pos Real.pi_pos, abs_mul, abs_mul, abs_mul, abs_div,
    abs_pow, abs_neg, abs_of_pos hz, Nat.abs_cast, abs_sin_pi_half_mul_odd, mul_one, hexp,
    abs_div, abs_of_pos (Real.Gamma_pos_of_pos (by positivity)),
    abs_of_pos (Real.rpow_pos_of_pos ht _), hpow_z, hpow_t, div_pow]
  field_simp [hfac_ne, (pow_pos ht n).ne', (Real.rpow_pos_of_pos ht (3 / 2 : ℝ)).ne']

/-- Divergence of partial sums of the Pollard moment series for `gammaMeasure 1 1` at
$\alpha = 1 / 2$: for every $z > 0$, $t > 0$, and $L \in \mathbb{R}$, the partial sums do not
converge to $L$. -/
theorem not_tendsto_partialSums_pollardMixtureSeriesTerm_gammaMeasure_one_one
    {z t : ℝ} (hz : 0 < z) (ht : 0 < t) (L : ℝ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        pollardMixtureSeriesTerm (1 / 2) z t
          (fun m ↦ ∫ u, u ^ m ∂gammaMeasure 1 1) (k + 1))
      atTop (𝓝 L) := by
  intro hL
  let a : ℕ → ℝ := fun k ↦
    pollardMixtureSeriesTerm (1 / 2) z t (fun m ↦ ∫ u, u ^ m ∂gammaMeasure 1 1) (k + 1)
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have hdiff : Tendsto (fun k : ℕ ↦ (∑ i ∈ Finset.range (k + 1), a i) -
        (∑ i ∈ Finset.range k, a i)) atTop (𝓝 (L - L)) :=
      (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    rw [sub_self] at hdiff
    exact hdiff.congr fun k ↦ by rw [Finset.sum_range_succ, add_sub_cancel_left]
  have heven : Tendsto (fun n : ℕ ↦ |a (2 * n)|) atTop (𝓝 0) := by
    have h0 := (ha0.comp (tendsto_id.const_mul_atTop' two_pos)).abs
    rw [abs_zero] at h0; exact h0.congr fun _ ↦ rfl
  let r : ℝ := z ^ 2 / t
  have hr : 0 < r := div_pos (sq_pos_of_pos hz) ht
  have hu0 : Tendsto (fun n : ℕ ↦ (r⁻¹) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial r⁻¹).tendsto_atTop_zero
  have hprod0 : Tendsto (fun n : ℕ ↦ ((r⁻¹) ^ n / (n.factorial : ℝ)) * |a (2 * n)|)
      atTop (𝓝 0) := by simpa only [mul_zero] using hu0.mul heven
  let c : ℝ := (Real.pi)⁻¹ * (z / t ^ (3 / 2 : ℝ))
  have hc : 0 < c := by dsimp only [c]; have := Real.rpow_pos_of_pos ht (3 / 2 : ℝ); positivity
  have hG32 : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hge : ∀ n : ℕ,
      c * Real.Gamma (3 / 2) ≤ ((r⁻¹) ^ n / (n.factorial : ℝ)) * |a (2 * n)| := fun n ↦ by
    rw [show |a (2 * n)| = c * r ^ n * Real.Gamma ((n : ℝ) + 3 / 2) from
      abs_pollardMixtureSeriesTerm_gamma_odd hz ht n]
    calc c * Real.Gamma (3 / 2)
        = ((r⁻¹) ^ n / (n.factorial : ℝ)) *
            (c * r ^ n * ((n.factorial : ℝ) * Real.Gamma (3 / 2))) := by
          have hrn : r ^ n ≠ 0 := (pow_pos hr n).ne'
          have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
          rw [inv_pow]; field_simp [hrn, hfn]
      _ ≤ ((r⁻¹) ^ n / (n.factorial : ℝ)) *
            (c * r ^ n * Real.Gamma ((n : ℝ) + 3 / 2)) := by
          have := factorial_mul_Gamma_three_halves_le n; gcongr
  exact not_le_of_gt (mul_pos hc hG32) (le_of_tendsto_of_tendsto' tendsto_const_nhds hprod0 hge)
/-- Non-summability of the Pollard moment series for `gammaMeasure 1 1` at $\alpha = 1 / 2$ for
every $z > 0$ and $t > 0$. -/
theorem not_summable_pollardMixtureSeriesTerm_gammaMeasure_one_one
    {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    ¬ Summable (fun k : ℕ ↦
        pollardMixtureSeriesTerm (1 / 2) z t
          (fun m ↦ ∫ u, u ^ m ∂gammaMeasure 1 1) (k + 1)) :=
  fun h ↦ not_tendsto_partialSums_pollardMixtureSeriesTerm_gammaMeasure_one_one hz ht _
    h.hasSum.tendsto_sum_nat

end Papers.arxiv_2507_06665
