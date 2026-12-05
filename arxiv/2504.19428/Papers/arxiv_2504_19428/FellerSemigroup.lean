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
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.CompoundPoisson.Transforms
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Feller Transition Probability Semigroup and Compound Poisson-Exponential Equivalence

Constructs the genuine Feller branching diffusion transition probability measure on $\mathbb{R}$,
establishes its Laplace transform and measure-level and pointwise Chapman-Kolmogorov semigroup
equations, and proves the compound Poisson-exponential representations from Burden and Griffiths,
*The Feller diffusion conditioned on a single ancestral founder* (`arXiv:2504.19428`).

## Main declarations

* `Papers.«arxiv-2504.19428».fellerTransitionMeasure`,
  `Papers.«arxiv-2504.19428».isProbabilityMeasure_fellerTransitionMeasure`,
  `Papers.«arxiv-2504.19428».fellerTransitionMeasure_singleton_zero`,
  `Papers.«arxiv-2504.19428».fellerTransitionMeasure_Ioi_zero`,
  `Papers.«arxiv-2504.19428».laplace_fellerTransitionMeasure`,
  `Papers.«arxiv-2504.19428».fellerTransitionMeasure_bind`,
  `Papers.«arxiv-2504.19428».integral_fellerRegularDensity_chapmanKolmogorov`: the transition
  probability measure on $\mathbb{R}$, its extinction atom and survival mass, its Laplace
  transform, and the measure-level and pointwise Chapman-Kolmogorov semigroup equations.
* `Papers.«arxiv-2504.19428».cpeDensity`, `Papers.«arxiv-2504.19428».cpeDensity_eq_besselI`,
  `Papers.«arxiv-2504.19428».fellerRegularDensity_eq_cpeDensity`,
  `Papers.«arxiv-2504.19428».fellerTransitionMeasure_eq_compoundPoissonMeasure`,
  `Papers.«arxiv-2504.19428».fellerTransitionMeasure_eq_map_compoundPoissonMeasure`: the compound
  Poisson-exponential density $f_{\mathrm{CPE}}(z; \xi)$ and measure-level identifications via
  `TauCeti.Probability.compoundPoissonMeasure` and `expMeasure`.

## Source correspondence

* Section 2.1 (`\label{Poisson_Gamma}`, `\label{flDef}`): `fellerTransitionMeasure`,
  `isProbabilityMeasure_fellerTransitionMeasure`, `laplace_fellerTransitionMeasure`,
  `fellerTransitionMeasure_bind`, `integral_fellerRegularDensity_chapmanKolmogorov`.
* Appendix B (`\label{sec:Alternate_f}`, `\label{fInTermsOfCPE}`): `cpeDensity`,
  `cpeDensity_eq_besselI`, `fellerRegularDensity_eq_cpeDensity`,
  `fellerTransitionMeasure_eq_compoundPoissonMeasure`,
  `fellerTransitionMeasure_eq_map_compoundPoissonMeasure`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2504_19428

/-! ### Transition Probability Measure, Laplace Transform, and Chapman-Kolmogorov Semigroup -/

/-- The Feller branching diffusion transition probability measure $P_t(x_0, \cdot)$ on $\mathbb{R}$:
for $x_0 \ge 0$ and $t > 0$, it consists of the extinction atom $e^{-x_0 \mu(t; \alpha)} \delta_0$
plus the Lebesgue density `fellerRegularDensity α x₀ · t` on $(0, \infty)$; otherwise it defaults
to $\delta_{x_0}$ (matching $t = 0$). -/
def fellerTransitionMeasure (α x₀ t : ℝ) : Measure ℝ :=
  if 0 ≤ x₀ ∧ 0 < t then
    ENNReal.ofReal (Real.exp (-x₀ * fellerMu α t)) • Measure.dirac 0 +
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (if 0 < x then fellerRegularDensity α x₀ x t else 0))
  else Measure.dirac x₀

/-- Definitional unfolding of `fellerTransitionMeasure`. -/
theorem fellerTransitionMeasure_def (α x₀ t : ℝ) :
    fellerTransitionMeasure α x₀ t =
      if 0 ≤ x₀ ∧ 0 < t then
        ENNReal.ofReal (Real.exp (-x₀ * fellerMu α t)) • Measure.dirac 0 +
          volume.withDensity
            (fun x ↦ ENNReal.ofReal (if 0 < x then fellerRegularDensity α x₀ x t else 0))
      else Measure.dirac x₀ := by rfl

/-- At $t = 0$, `fellerTransitionMeasure` reduces to the Dirac mass $\delta_{x_0}$. -/
@[simp, grind =]
theorem fellerTransitionMeasure_zero_time (α x₀ : ℝ) :
    fellerTransitionMeasure α x₀ 0 = Measure.dirac x₀ := by simp [fellerTransitionMeasure_def]

/-- At $x_0 = 0$, `fellerTransitionMeasure` is the absorbing Dirac mass $\delta_0$ for all
$t \in \mathbb{R}$. -/
@[simp, grind =]
theorem fellerTransitionMeasure_zero_x0 (α t : ℝ) :
    fellerTransitionMeasure α 0 t = Measure.dirac 0 := by
  rw [fellerTransitionMeasure_def]; split_ifs with h
  · simp [fellerRegularDensity_zero_x0]
  · rfl

/-- Evaluation of `fellerTransitionMeasure` on $\{0\}$: the extinction probability is
$e^{-x_0 \mu(t; \alpha)}$ for $x_0 \ge 0$ and $t > 0$. -/
theorem fellerTransitionMeasure_singleton_zero (α : ℝ) {x₀ t : ℝ} (hx₀ : 0 ≤ x₀) (ht : 0 < t) :
    fellerTransitionMeasure α x₀ t {0} = ENNReal.ofReal (Real.exp (-x₀ * fellerMu α t)) := by
  rw [fellerTransitionMeasure_def, ite_eq_left ⟨hx₀, ht⟩]; simp

/-- Evaluation of `fellerTransitionMeasure` on $(0, \infty)$: the survival probability is
$1 - e^{-x_0 \mu(t; \alpha)}$ for $x_0 \ge 0$ and $t > 0$. -/
theorem fellerTransitionMeasure_Ioi_zero (α : ℝ) {x₀ t : ℝ} (hx₀ : 0 ≤ x₀) (ht : 0 < t) :
    fellerTransitionMeasure α x₀ t (Set.Ioi 0) =
      ENNReal.ofReal (1 - Real.exp (-x₀ * fellerMu α t)) := by
  rw [fellerTransitionMeasure_def, ite_eq_left ⟨hx₀, ht⟩]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioi,
    Set.indicator_of_notMem (by simp : (0 : ℝ) ∉ Set.Ioi 0), mul_zero, zero_add,
    withDensity_apply _ measurableSet_Ioi]
  have hcongr : ∫⁻ x in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (if 0 < x then fellerRegularDensity α x₀ x t else 0) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (fellerRegularDensity α x₀ x t) :=
    setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by simp [Set.mem_Ioi.mp hx]
  rw [hcongr]
  have hl := lintegral_fellerRegularDensity_mul_exp α hx₀ ht le_rfl
  simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul, mul_zero, zero_div, add_zero] using hl

/-- `fellerTransitionMeasure α x₀ t` assigns zero mass to $(-\infty, 0)$ for $x_0 \ge 0$ and
$t \ge 0$. -/
theorem fellerTransitionMeasure_Iio_zero (α : ℝ) {x₀ t : ℝ} (hx₀ : 0 ≤ x₀) (ht : 0 ≤ t) :
    fellerTransitionMeasure α x₀ t (Set.Iio 0) = 0 := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [Measure.dirac_apply' _ measurableSet_Iio, not_lt.mpr hx₀]
  · rw [fellerTransitionMeasure_def, ite_eq_left ⟨hx₀, ht_pos⟩]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem (by simp : (0 : ℝ) ∉ Set.Iio 0), mul_zero, zero_add,
      withDensity_apply _ measurableSet_Iio]
    have hzero : ∫⁻ x in Set.Iio (0 : ℝ),
        ENNReal.ofReal (if 0 < x then fellerRegularDensity α x₀ x t else 0) =
        ∫⁻ _ in Set.Iio (0 : ℝ), 0 :=
      setLIntegral_congr_fun measurableSet_Iio fun x hx ↦ by
        simp [not_lt.mpr (le_of_lt (Set.mem_Iio.mp hx))]
    rw [hzero, lintegral_zero]

/-- `fellerTransitionMeasure α x₀ t` is a genuine probability measure for all $x_0 \ge 0$ and
$t \ge 0$. -/
theorem isProbabilityMeasure_fellerTransitionMeasure (α : ℝ) {x₀ t : ℝ} (hx₀ : 0 ≤ x₀)
    (ht : 0 ≤ t) : IsProbabilityMeasure (fellerTransitionMeasure α x₀ t) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [fellerTransitionMeasure_zero_time]; infer_instance
  · constructor
    have huniv : (Set.univ : Set ℝ) = Set.Iio 0 ∪ ({0} ∪ Set.Ioi 0) := by
      ext x
      simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi,
        true_iff]
      exact lt_trichotomy x 0
    have hdisj1 : Disjoint (Set.Iio (0 : ℝ)) ({0} ∪ Set.Ioi 0) := by
      rw [Set.disjoint_left]; intro x hx1 hx2
      rcases hx2 with rfl | hx2
      · exact lt_irrefl _ hx1
      · exact lt_asymm hx1 hx2
    have hdisj2 : Disjoint ({0} : Set ℝ) (Set.Ioi 0) := by rw [Set.disjoint_singleton_left]; simp
    rw [huniv, measure_union hdisj1 ((measurableSet_singleton 0).union measurableSet_Ioi),
      measure_union hdisj2 measurableSet_Ioi, fellerTransitionMeasure_Iio_zero α hx₀ ht,
      fellerTransitionMeasure_singleton_zero α hx₀ ht_pos,
      fellerTransitionMeasure_Ioi_zero α hx₀ ht_pos, zero_add]
    have hmu := fellerMu_pos α ht_pos
    have hle : Real.exp (-x₀ * fellerMu α t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr hle), add_sub_cancel,
      ENNReal.ofReal_one]

/-- Laplace transform of the Feller transition measure: for $x_0 \ge 0$, $t > 0$, and
$\theta \ge 0$,
$$\int_{\mathbb{R}} e^{-\theta x}\, P_t(x_0, dx) =
\exp\!\left(-\frac{x_0 e^{\alpha t} \theta}{1 + \beta(t; \alpha)\,\theta}\right).$$ -/
theorem laplace_fellerTransitionMeasure (α : ℝ) {x₀ t θ : ℝ} (hx₀ : 0 ≤ x₀) (ht : 0 < t)
    (hθ : 0 ≤ θ) :
    ∫ x, Real.exp (-θ * x) ∂(fellerTransitionMeasure α x₀ t) =
      Real.exp (-x₀ * Real.exp (α * t) * θ / (1 + fellerBeta α t * θ)) := by
  have hmu := fellerMu_pos α ht
  have hbeta := fellerBeta_pos α ht
  have hmb := fellerMu_mul_fellerBeta α ht
  let ν : Measure ℝ := volume.withDensity
    (fun x ↦ ENNReal.ofReal (if 0 < x then fellerRegularDensity α x₀ x t else 0))
  have hmeas_d : Measurable
      (fun x ↦ ENNReal.ofReal (if 0 < x then fellerRegularDensity α x₀ x t else 0)) :=
    ENNReal.measurable_ofReal.comp
      (Measurable.ite measurableSet_Ioi (measurable_fellerRegularDensity_x α x₀ t) measurable_const)
  have hint_dirac : Integrable (fun x ↦ Real.exp (-θ * x))
      (ENNReal.ofReal (Real.exp (-x₀ * fellerMu α t)) • Measure.dirac 0) :=
    (integrable_dirac' (by fun_prop) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hIoi_int := integrableOn_exp_mul_fellerRegularDensity α hx₀ ht hθ
  have hEq_ind : (fun x ↦ (ENNReal.ofReal
      (if 0 < x then fellerRegularDensity α x₀ x t else 0)).toReal • Real.exp (-θ * x)) =
      (Set.Ioi (0 : ℝ)).indicator (fun x ↦ Real.exp (-θ * x) * fellerRegularDensity α x₀ x t) := by
    ext x; by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte, smul_eq_mul, Set.indicator_of_mem (Set.mem_Ioi.mpr hx),
        ENNReal.toReal_ofReal (fellerRegularDensity_nonneg α hx₀ x ht), mul_comm]
    · simp [hx, Set.indicator_of_notMem]
  have hint_nu : Integrable (fun x ↦ Real.exp (-θ * x)) ν := by
    rw [integrable_withDensity_iff_integrable_smul₀' hmeas_d.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hEq_ind,
      integrable_indicator_iff measurableSet_Ioi]
    exact hIoi_int
  rw [fellerTransitionMeasure_def, ite_eq_left ⟨hx₀, ht⟩, integral_add_measure hint_dirac hint_nu,
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul,
    mul_zero, Real.exp_zero, mul_one]
  have hnu_val : ∫ x, Real.exp (-θ * x) ∂ν =
      Real.exp (-x₀ * fellerMu α t * fellerBeta α t * θ / (1 + fellerBeta α t * θ)) -
        Real.exp (-x₀ * fellerMu α t) := by
    have hmeas_int : AEStronglyMeasurable
        (fun x ↦ Real.exp (-θ * x) * fellerRegularDensity α x₀ x t)
        (volume.restrict (Set.Ioi 0)) :=
      ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
        (measurable_fellerRegularDensity_x α x₀ t)).aestronglyMeasurable
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_d
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hEq_ind, integral_indicator measurableSet_Ioi,
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x ↦
          mul_nonneg (Real.exp_pos _).le (fellerRegularDensity_nonneg α hx₀ x ht))
        hmeas_int,
      lintegral_fellerRegularDensity_mul_exp α hx₀ ht hθ, ENNReal.toReal_ofReal]
    have hden : 0 < 1 + fellerBeta α t * θ := by positivity
    have hle : -x₀ * fellerMu α t ≤
        -x₀ * fellerMu α t * fellerBeta α t * θ / (1 + fellerBeta α t * θ) := by
      rw [le_div_iff₀ hden]; nlinarith [mul_nonneg hx₀ hmu.le]
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr hle)
  rw [hnu_val, add_sub_cancel]; congr 2; rw [← hmb]; ring

/-- Laplace transform of `fellerTransitionMeasure` valid for all $t \ge 0$ (including $t = 0$). -/
theorem laplace_fellerTransitionMeasure_of_nonneg (α : ℝ) {x₀ t θ : ℝ} (hx₀ : 0 ≤ x₀)
    (ht : 0 ≤ t) (hθ : 0 ≤ θ) :
    ∫ x, Real.exp (-θ * x) ∂(fellerTransitionMeasure α x₀ t) =
      Real.exp (-x₀ * Real.exp (α * t) * θ / (1 + fellerBeta α t * θ)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hbeta0 : fellerBeta α 0 = 0 := by rw [fellerBeta_def]; split_ifs <;> simp
    simp only [fellerTransitionMeasure_zero_time, integral_dirac, mul_zero, Real.exp_zero, mul_one,
      hbeta0, zero_mul, add_zero, div_one]
    congr 1; ring
  · exact laplace_fellerTransitionMeasure α hx₀ ht_pos hθ

private lemma fellerTransitionMeasure_ae_nonneg (α : ℝ) {x₀ t : ℝ} (hx₀ : 0 ≤ x₀) (ht : 0 ≤ t) :
    ∀ᵐ x ∂(fellerTransitionMeasure α x₀ t), 0 ≤ x := by
  rw [ae_iff, show {x : ℝ | ¬(0 ≤ x)} = Set.Iio 0 by ext x; simp]
  exact fellerTransitionMeasure_Iio_zero α hx₀ ht

private lemma ext_of_laplace_eq_nonneg {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (hL : ∀ θ : ℝ, 0 ≤ θ → ∫ x, Real.exp (-θ * x) ∂μ = ∫ x, Real.exp (-θ * x) ∂ν) :
    μ = ν := by
  let toNN : ℝ → ℝ≥0 := Real.toNNReal
  have hmeas_toNN : Measurable toNN := measurable_real_toNNReal
  have hmeas_coe : Measurable ((↑) : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
  have hmap_eq : μ.map toNN = ν.map toNN := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun θ hθ ↦ ?_
    have hcont : Continuous (fun y : ℝ≥0 ↦ Real.exp (-θ * (y : ℝ))) :=
      Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
    rw [integral_map hmeas_toNN.aemeasurable hcont.aestronglyMeasurable,
      integral_map hmeas_toNN.aemeasurable hcont.aestronglyMeasurable]
    have hμ_eq : ∫ x, Real.exp (-θ * (toNN x : ℝ)) ∂μ = ∫ x, Real.exp (-θ * x) ∂μ :=
      integral_congr_ae (hμ.mono fun x hx ↦ by simp [toNN, Real.coe_toNNReal x hx])
    have hν_eq : ∫ x, Real.exp (-θ * (toNN x : ℝ)) ∂ν = ∫ x, Real.exp (-θ * x) ∂ν :=
      integral_congr_ae (hν.mono fun x hx ↦ by simp [toNN, Real.coe_toNNReal x hx])
    rw [hμ_eq, hν_eq]; exact hL θ hθ
  have hrec : ∀ (ρ : Measure ℝ), (∀ᵐ x ∂ρ, 0 ≤ x) → (ρ.map toNN).map ((↑) : ℝ≥0 → ℝ) = ρ := by
    intro ρ hρ; rw [Measure.map_map hmeas_coe hmeas_toNN]
    have hae : (((↑) : ℝ≥0 → ℝ) ∘ toNN) =ᵐ[ρ] id := by
      filter_upwards [hρ] with x hx; simp [toNN, Real.coe_toNNReal x hx]
    rw [Measure.map_congr hae, Measure.map_id]
  rw [← hrec μ hμ, ← hrec ν hν, hmap_eq]

/-- Measurability of the transition kernel $x_0 \mapsto P_t(x_0, \cdot)$. -/
@[fun_prop]
theorem measurable_fellerTransitionMeasure (α t : ℝ) :
    Measurable (fun x₀ ↦ fellerTransitionMeasure α x₀ t) := by
  refine Measure.measurable_measure.mpr fun s hs ↦ ?_
  have hdirac_meas : Measurable (fun x₀ : ℝ ↦ Measure.dirac x₀ s) :=
    (Measure.measurable_coe hs).comp Measure.measurable_dirac
  by_cases ht : 0 < t
  · have hEq : (fun x₀ ↦ fellerTransitionMeasure α x₀ t s) =
        fun x₀ ↦ if 0 ≤ x₀ then
          ENNReal.ofReal (Real.exp (-x₀ * fellerMu α t)) * Measure.dirac 0 s +
            ∫⁻ x in s, ENNReal.ofReal (if 0 < x then fellerRegularDensity α x₀ x t else 0)
        else Measure.dirac x₀ s := by
      ext x₀; rw [fellerTransitionMeasure_def]
      by_cases hx₀ : 0 ≤ x₀
      · simp [hx₀, ht, withDensity_apply _ hs]
      · simp [hx₀, ht]
    rw [hEq]; refine Measurable.ite measurableSet_Ici ?_ hdirac_meas
    have h1 : Measurable (fun x₀ ↦ ENNReal.ofReal (Real.exp (-x₀ * fellerMu α t)) *
        Measure.dirac 0 s) :=
      (ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_id.neg.mul measurable_const))).mul measurable_const
    have h2 : Measurable (fun x₀ ↦ ∫⁻ x in s,
        ENNReal.ofReal (if 0 < x then fellerRegularDensity α x₀ x t else 0)) := by
      have hm : Measurable (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (if 0 < p.2 then fellerRegularDensity α p.1 p.2 t else 0)) :=
        ENNReal.measurable_ofReal.comp
          (Measurable.ite (measurableSet_Ioi.preimage measurable_snd)
            (measurable_fellerRegularDensity_joint α t) measurable_const)
      exact hm.lintegral_prod_right' (ν := volume.restrict s)
    exact h1.add h2
  · have hEq : (fun x₀ ↦ fellerTransitionMeasure α x₀ t s) = fun x₀ ↦ Measure.dirac x₀ s := by
      ext x₀; simp [fellerTransitionMeasure_def, ht]
    rw [hEq]; exact hdirac_meas

private lemma fellerBeta_add_compose (α s u : ℝ) :
    fellerBeta α (s + u) = fellerBeta α u + Real.exp (α * u) * fellerBeta α s := by
  by_cases hα : α = 0
  · subst hα; simp only [fellerBeta_zero_left, zero_mul, Real.exp_zero, one_mul]; ring
  · rw [fellerBeta_of_ne_zero hα, fellerBeta_of_ne_zero hα, fellerBeta_of_ne_zero hα]
    have hexp : Real.exp (α * (s + u)) = Real.exp (α * u) * Real.exp (α * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; field_simp [hα]; ring

/-- Measure-level Chapman-Kolmogorov semigroup identity: for all $x_0 \ge 0$, $s \ge 0$, and
$u \ge 0$,
$$(P_s(x_0, \cdot)).\mathrm{bind}\,(z \mapsto P_u(z, \cdot)) = P_{s + u}(x_0, \cdot).$$ -/
theorem fellerTransitionMeasure_bind (α : ℝ) {x₀ s u : ℝ} (hx₀ : 0 ≤ x₀) (hs : 0 ≤ s)
    (hu : 0 ≤ u) :
    (fellerTransitionMeasure α x₀ s).bind (fun z ↦ fellerTransitionMeasure α z u) =
      fellerTransitionMeasure α x₀ (s + u) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · rw [fellerTransitionMeasure_zero_time, zero_add,
      Measure.dirac_bind (measurable_fellerTransitionMeasure α u)]
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp_rw [fellerTransitionMeasure_zero_time, add_zero, Measure.bind_dirac]
  have hmeas_u := measurable_fellerTransitionMeasure α u
  let _ := isProbabilityMeasure_fellerTransitionMeasure α hx₀ hs
  let _ := isProbabilityMeasure_fellerTransitionMeasure α hx₀ (add_nonneg hs hu)
  have hprob_bind : IsProbabilityMeasure
      ((fellerTransitionMeasure α x₀ s).bind (fun z ↦ fellerTransitionMeasure α z u)) := by
    refine MeasureTheory.isProbabilityMeasure_bind hmeas_u.aemeasurable ?_
    filter_upwards [fellerTransitionMeasure_ae_nonneg α hx₀ hs] with z hz
    exact isProbabilityMeasure_fellerTransitionMeasure α hz hu
  have hae_bind : ∀ᵐ x ∂((fellerTransitionMeasure α x₀ s).bind
      (fun z ↦ fellerTransitionMeasure α z u)), 0 ≤ x := by
    rw [ae_iff, show {x : ℝ | ¬(0 ≤ x)} = Set.Iio 0 by ext x; simp,
      Measure.bind_apply measurableSet_Iio hmeas_u.aemeasurable]
    refine (lintegral_eq_zero_iff ((Measure.measurable_coe measurableSet_Iio).comp hmeas_u)).mpr ?_
    filter_upwards [fellerTransitionMeasure_ae_nonneg α hx₀ hs] with z hz
    exact fellerTransitionMeasure_Iio_zero α hz hu
  refine ext_of_laplace_eq_nonneg hae_bind
    (fellerTransitionMeasure_ae_nonneg α hx₀ (add_nonneg hs hu)) fun θ hθ ↦ ?_
  have hint_bind : Integrable (fun x ↦ Real.exp (-θ * x))
      ((fellerTransitionMeasure α x₀ s).bind (fun z ↦ fellerTransitionMeasure α z u)) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
    filter_upwards [hae_bind] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith
  rw [Measure.integral_bind hmeas_u.aemeasurable hint_bind]
  let θ' : ℝ := Real.exp (α * u) * θ / (1 + fellerBeta α u * θ)
  have hβu := fellerBeta_pos α hu_pos
  have hθ'_nonneg : 0 ≤ θ' := by positivity
  have hcongr : (fun z ↦ ∫ x, Real.exp (-θ * x) ∂fellerTransitionMeasure α z u) =ᵐ[
      fellerTransitionMeasure α x₀ s] fun z ↦ Real.exp (-θ' * z) := by
    filter_upwards [fellerTransitionMeasure_ae_nonneg α hx₀ hs] with z hz
    rw [laplace_fellerTransitionMeasure α hz hu_pos hθ]; congr 1; dsimp only [θ']; ring
  rw [integral_congr_ae hcongr, laplace_fellerTransitionMeasure α hx₀ hs_pos hθ'_nonneg,
    laplace_fellerTransitionMeasure α hx₀ (add_pos hs_pos hu_pos) hθ]
  congr 1
  have hβs := fellerBeta_pos α hs_pos
  have hβsu := fellerBeta_pos α (add_pos hs_pos hu_pos)
  have hden_u : 1 + fellerBeta α u * θ ≠ 0 := by positivity
  have hden_su : 1 + fellerBeta α (s + u) * θ ≠ 0 := by positivity
  have hden_s : 1 + fellerBeta α s * θ' ≠ 0 := by positivity
  have hbeta_add := fellerBeta_add_compose α s u
  have hexp_add : Real.exp (α * (s + u)) = Real.exp (α * s) * Real.exp (α * u) := by
    rw [← Real.exp_add]; congr 1; ring
  dsimp only [θ'] at hden_s ⊢
  rw [hbeta_add, hexp_add]
  have hden_s' : 1 + fellerBeta α u * θ + fellerBeta α s * (Real.exp (α * u) * θ) ≠ 0 := by
    positivity
  field_simp [hden_u, hden_su, hden_s, hden_s']; ring

/-- Pointwise Chapman-Kolmogorov convolution identity for `fellerRegularDensity`: for all
$x_0, x, s, u > 0$,
$$\int_0^\infty f(x_0, z; s)\,f(z, x; u)\,dz = f(x_0, x; s + u).$$ -/
theorem integral_fellerRegularDensity_chapmanKolmogorov (α : ℝ) {x₀ x s u : ℝ} (hx₀ : 0 < x₀)
    (hx : 0 < x) (hs : 0 < s) (hu : 0 < u) :
    ∫ z in Set.Ioi (0 : ℝ), fellerRegularDensity α x₀ z s * fellerRegularDensity α z x u =
      fellerRegularDensity α x₀ x (s + u) := by
  have hbind := fellerTransitionMeasure_bind α hx₀.le hs.le hu.le
  let g : ℝ → ℝ≥0∞ := fun y ↦ ∫⁻ z in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (fellerRegularDensity α x₀ z s * fellerRegularDensity α z y u)
  let h : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (fellerRegularDensity α x₀ y (s + u))
  have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (fellerRegularDensity α x₀ p.1 s * fellerRegularDensity α p.1 p.2 u)) :=
    ENNReal.measurable_ofReal.comp (((measurable_fellerRegularDensity_x α x₀ s).comp
      measurable_fst).mul (measurable_fellerRegularDensity_joint α u))
  have hmeas_g : Measurable g := hmeas_prod.lintegral_prod_left'
  have hmeas_h : Measurable h :=
    ENNReal.measurable_ofReal.comp (measurable_fellerRegularDensity_x α x₀ (s + u))
  have hset_eq : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Ioi 0 →
      ∫⁻ y in A, g y = ∫⁻ y in A, h y := by
    intro A hA hA_sub
    have h0_notMem : (0 : ℝ) ∉ A := fun h0 ↦ lt_irrefl (0 : ℝ) (Set.mem_Ioi.mp (hA_sub h0))
    have hLHS : ((fellerTransitionMeasure α x₀ s).bind
        (fun z ↦ fellerTransitionMeasure α z u)) A = ∫⁻ y in A, g y := by
      rw [Measure.bind_apply hA (measurable_fellerTransitionMeasure α u).aemeasurable,
        fellerTransitionMeasure_def, ite_eq_left ⟨hx₀.le, hs⟩, lintegral_add_measure,
        lintegral_smul_measure, lintegral_dirac, fellerTransitionMeasure_zero_x0,
        Measure.dirac_apply' _ hA, Set.indicator_of_notMem h0_notMem, smul_eq_mul, mul_zero,
        zero_add]
      have hmeas_ds : Measurable
          (fun z ↦ ENNReal.ofReal (if 0 < z then fellerRegularDensity α x₀ z s else 0)) :=
        ENNReal.measurable_ofReal.comp (Measurable.ite measurableSet_Ioi
          (measurable_fellerRegularDensity_x α x₀ s) measurable_const)
      have hmeas_eval : Measurable (fun z : ℝ ↦ fellerTransitionMeasure α z u A) :=
        (Measure.measurable_coe hA).comp (measurable_fellerTransitionMeasure α u)
      rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_ds hmeas_eval]
      have hsplit : ∫⁻ z, ENNReal.ofReal (if 0 < z then fellerRegularDensity α x₀ z s else 0) *
            fellerTransitionMeasure α z u A =
          ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (fellerRegularDensity α x₀ z s) *
            ∫⁻ y in A, ENNReal.ofReal (fellerRegularDensity α z y u) := by
        rw [← lintegral_indicator measurableSet_Ioi]; refine lintegral_congr fun z ↦ ?_
        by_cases hz : 0 < z
        · simp only [hz, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ioi.mpr hz)]; congr 1
          rw [fellerTransitionMeasure_def, ite_eq_left ⟨hz.le, hu⟩]
          simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA,
            Set.indicator_of_notMem h0_notMem, mul_zero, zero_add, withDensity_apply _ hA]
          exact setLIntegral_congr_fun hA fun y hy ↦ by simp [Set.mem_Ioi.mp (hA_sub hy)]
        · simp [hz, Set.indicator_of_notMem]
      simp only [Pi.mul_apply]; rw [hsplit]
      have hmul_in : ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (fellerRegularDensity α x₀ z s) *
            ∫⁻ y in A, ENNReal.ofReal (fellerRegularDensity α z y u) =
          ∫⁻ z in Set.Ioi (0 : ℝ), ∫⁻ y in A,
            ENNReal.ofReal (fellerRegularDensity α x₀ z s * fellerRegularDensity α z y u) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
        have hmz : Measurable (fun y ↦ ENNReal.ofReal (fellerRegularDensity α z y u)) :=
          ENNReal.measurable_ofReal.comp (measurable_fellerRegularDensity_x α z u)
        rw [← lintegral_const_mul _ hmz]
        exact setLIntegral_congr_fun hA fun y _ ↦
          (ENNReal.ofReal_mul (fellerRegularDensity_nonneg α hx₀.le z hs)).symm
      rw [hmul_in]; exact lintegral_lintegral_swap hmeas_prod.aemeasurable
    have hRHS : fellerTransitionMeasure α x₀ (s + u) A = ∫⁻ y in A, h y := by
      rw [fellerTransitionMeasure_def, ite_eq_left ⟨hx₀.le, add_pos hs hu⟩]
      simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA,
        Set.indicator_of_notMem h0_notMem, mul_zero, zero_add, withDensity_apply _ hA]
      exact setLIntegral_congr_fun hA fun y hy ↦ by simp [h, Set.mem_Ioi.mp (hA_sub hy)]
    rw [← hLHS, hbind, hRHS]
  have hae : g =ᵐ[volume.restrict (Set.Ioi 0)] h := by
    have hwd : (volume.restrict (Set.Ioi 0)).withDensity g =
        (volume.restrict (Set.Ioi 0)).withDensity h := by
      ext A hA; rw [withDensity_apply _ hA, withDensity_apply _ hA, Measure.restrict_restrict hA]
      exact hset_eq (A ∩ Set.Ioi 0) (hA.inter measurableSet_Ioi) Set.inter_subset_right
    have hfin_h : IsFiniteMeasure ((volume.restrict (Set.Ioi 0)).withDensity h) := by
      refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hl := lintegral_fellerRegularDensity_mul_exp α hx₀.le (add_pos hs hu) le_rfl
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, mul_zero, zero_div, add_zero] at hl
      change ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (fellerRegularDensity α x₀ y (s + u)) < ⊤
      rw [hl]; exact ENNReal.ofReal_lt_top
    have : SigmaFinite ((volume.restrict (Set.Ioi 0)).withDensity h) := hfin_h.toSigmaFinite
    have : SigmaFinite ((volume.restrict (Set.Ioi 0)).withDensity g) := hwd ▸ inferInstance
    have hrn1 := Measure.rnDeriv_withDensity (volume.restrict (Set.Ioi 0)) hmeas_g
    have hrn2 := Measure.rnDeriv_withDensity (volume.restrict (Set.Ioi 0)) hmeas_h
    rw [hwd] at hrn1; exact hrn1.symm.trans hrn2
  have hcont_h : ContinuousOn (fun y ↦ fellerRegularDensity α x₀ y (s + u)) (Set.Ioi 0) :=
    continuousOn_fellerRegularDensity_x α hx₀ (add_pos hs hu)
  have hcont_g : ContinuousOn
      (fun y ↦ ∫ z in Set.Ioi (0 : ℝ), fellerRegularDensity α x₀ z s * fellerRegularDensity α z y u)
      (Set.Ioi 0) := by
    intro y₀ hy₀; rw [ContinuousWithinAt]
    have hy₀_pos : 0 < y₀ := Set.mem_Ioi.mp hy₀
    let a := y₀ / 2
    have ha : 0 < a := by positivity
    have hμu := fellerMu_pos α hu
    have hβu := fellerBeta_pos α hu
    have hmeas_Ioo : volume (Set.Ioo y₀ (2 * y₀)) ≠ 0 := by
      rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hexists_b : ∃ b' ∈ Set.Ioo y₀ (2 * y₀), g b' = h b' := by
      have hae_Ioo : ∀ᵐ y ∂(volume.restrict (Set.Ioo y₀ (2 * y₀))), g y = h y :=
        ae_restrict_of_ae_restrict_of_subset (fun y hy ↦ lt_trans hy₀_pos hy.1) hae
      have hmem := (ae_restrict_iff' measurableSet_Ioo).mp hae_Ioo
      by_contra hno; push Not at hno
      refine hmeas_Ioo (measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hmem))
      simp only [Set.mem_ofPred_eq, not_imp]; exact ⟨hy, hno y hy⟩
    rcases hexists_b with ⟨b', hb'_mem, hb'_eq⟩
    have hb'_pos : 0 < b' := lt_trans hy₀_pos hb'_mem.1
    let C : ℝ := Real.sqrt (b' / a) * Real.exp ((b' - a) / fellerBeta α u)
    have hbessel_mono :
        ∀ {w₁ w₂ : ℝ}, 0 ≤ w₁ → w₁ ≤ w₂ → Real.besselI 1 w₁ ≤ Real.besselI 1 w₂ := by
      intro w₁ w₂ hw₁ hw12
      have hs1 := Real.hasSum_besselI_natCast 1 w₁
      have hs2 := Real.hasSum_besselI_natCast 1 w₂
      rw [Nat.cast_one] at hs1 hs2; rw [← hs1.tsum_eq, ← hs2.tsum_eq]
      refine hs1.summable.tsum_le_tsum (fun j ↦ div_le_div_of_nonneg_right ?_ (by positivity))
        hs2.summable
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    have hdom_pt : ∀ y ∈ Set.Ioo a b', ∀ z ∈ Set.Ioi (0 : ℝ),
        fellerRegularDensity α z y u ≤ C * fellerRegularDensity α z b' u := by
      intro y hy z hz
      have hz_pos : 0 < z := Set.mem_Ioi.mp hz
      have hy_pos : 0 < y := lt_trans ha hy.1
      rw [fellerRegularDensity_eq_besselI α hz_pos hy_pos hu,
        fellerRegularDensity_eq_besselI α hz_pos hb'_pos hu]
      have h1 : Real.exp (-z * fellerMu α u - y / fellerBeta α u) ≤
          Real.exp ((b' - a) / fellerBeta α u) *
            Real.exp (-z * fellerMu α u - b' / fellerBeta α u) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hstep : -y / fellerBeta α u ≤ -a / fellerBeta α u :=
          div_le_div_of_nonneg_right (by linarith [hy.1]) hβu.le
        have hdiff : (b' - a) / fellerBeta α u + (-z * fellerMu α u - b' / fellerBeta α u) =
            -z * fellerMu α u + -a / fellerBeta α u := by ring
        rw [hdiff]
        linarith [show -z * fellerMu α u - y / fellerBeta α u =
          -z * fellerMu α u + -y / fellerBeta α u by ring]
      have h2 : Real.sqrt (z * fellerMu α u / (y * fellerBeta α u)) ≤
          Real.sqrt (b' / a) * Real.sqrt (z * fellerMu α u / (b' * fellerBeta α u)) := by
        rw [← Real.sqrt_mul (by positivity)]; refine Real.sqrt_le_sqrt ?_
        have hEq : b' / a * (z * fellerMu α u / (b' * fellerBeta α u)) =
            z * fellerMu α u / (a * fellerBeta α u) := by field_simp [hb'_pos.ne', ha.ne', hβu.ne']
        rw [hEq]; refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact mul_le_mul_of_nonneg_right hy.1.le hβu.le
      have h3 : Real.besselI 1 (2 * Real.sqrt (y * z * fellerMu α u / fellerBeta α u)) ≤
          Real.besselI 1 (2 * Real.sqrt (b' * z * fellerMu α u / fellerBeta α u)) := by
        refine hbessel_mono (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
          zero_le_two)
        refine div_le_div_of_nonneg_right ?_ hβu.le
        have : 0 ≤ z * fellerMu α u := by positivity
        nlinarith [hy.2.le]
      have hB_nonneg : 0 ≤ Real.besselI 1 (2 * Real.sqrt (y * z * fellerMu α u / fellerBeta α u)) :=
        (Real.besselI_pos (by norm_num) (by positivity)).le
      have hS_nonneg : 0 ≤ Real.sqrt (z * fellerMu α u / (y * fellerBeta α u)) := Real.sqrt_nonneg _
      calc
        Real.exp (-z * fellerMu α u - y / fellerBeta α u) *
            Real.sqrt (z * fellerMu α u / (y * fellerBeta α u)) *
            Real.besselI 1 (2 * Real.sqrt (y * z * fellerMu α u / fellerBeta α u))
          ≤ (Real.exp ((b' - a) / fellerBeta α u) *
              Real.exp (-z * fellerMu α u - b' / fellerBeta α u)) *
              (Real.sqrt (b' / a) * Real.sqrt (z * fellerMu α u / (b' * fellerBeta α u))) *
              Real.besselI 1 (2 * Real.sqrt (b' * z * fellerMu α u / fellerBeta α u)) := by gcongr
        _ = C * (Real.exp (-z * fellerMu α u - b' / fellerBeta α u) *
              Real.sqrt (z * fellerMu α u / (b' * fellerBeta α u)) *
              Real.besselI 1 (2 * Real.sqrt (b' * z * fellerMu α u / fellerBeta α u))) := by
            dsimp only [C]; ring
    have hbound_int : IntegrableOn
        (fun z ↦ C * (fellerRegularDensity α x₀ z s * fellerRegularDensity α z b' u))
        (Set.Ioi 0) := by
      refine Integrable.const_mul ⟨((measurable_fellerRegularDensity_x α x₀ s).mul
        ((measurable_fellerRegularDensity_joint α u).comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable, ?_⟩ C
      have hlint_eq : ∫⁻ z in Set.Ioi (0 : ℝ),
          ‖fellerRegularDensity α x₀ z s * fellerRegularDensity α z b' u‖ₑ = g b' :=
        setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦
          Real.eNorm_eq_ofReal (mul_nonneg (fellerRegularDensity_nonneg α hx₀.le z hs)
            (fellerRegularDensity_nonneg α (Set.mem_Ioi.mp hz).le b' hu))
      rw [hasFiniteIntegral_iff_eNorm]
      change ∫⁻ z in Set.Ioi (0 : ℝ),
        ‖fellerRegularDensity α x₀ z s * fellerRegularDensity α z b' u‖ₑ < ⊤
      rw [hlint_eq, hb'_eq]; exact ENNReal.ofReal_lt_top
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ C * (fellerRegularDensity α x₀ z s * fellerRegularDensity α z b' u)) ?_ ?_
      hbound_int ?_
    · exact Filter.Eventually.of_forall fun y ↦ ((measurable_fellerRegularDensity_x α x₀ s).mul
        ((measurable_fellerRegularDensity_joint α u).comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    · have hnbhd : Set.Ioo a b' ∈ 𝓝[Set.Ioi (0 : ℝ)] y₀ :=
        nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨by dsimp [a]; linarith, hb'_mem.1⟩)
      filter_upwards [hnbhd] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hnn1 := fellerRegularDensity_nonneg α hx₀.le z hs
      have hnn2 := fellerRegularDensity_nonneg α (Set.mem_Ioi.mp hz).le y hu
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn1 hnn2)]
      calc
        fellerRegularDensity α x₀ z s * fellerRegularDensity α z y u
          ≤ fellerRegularDensity α x₀ z s * (C * fellerRegularDensity α z b' u) :=
            mul_le_mul_of_nonneg_left (hdom_pt y hy z hz) hnn1
        _ = _ := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact ((continuousOn_fellerRegularDensity_x α (Set.mem_Ioi.mp hz) hu y₀ hy₀).const_mul
        _).mono_left le_rfl
  have hae_real : (fun y ↦ ∫ z in Set.Ioi (0 : ℝ),
      fellerRegularDensity α x₀ z s * fellerRegularDensity α z y u) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun y ↦ fellerRegularDensity α x₀ y (s + u) := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with y hy _
    rw [integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun z hz ↦
        mul_nonneg (fellerRegularDensity_nonneg α hx₀.le z hs)
          (fellerRegularDensity_nonneg α (Set.mem_Ioi.mp hz).le y hu)))
      ((measurable_fellerRegularDensity_x α x₀ s).mul
        ((measurable_fellerRegularDensity_joint α u).comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable]
    change (g y).toReal = fellerRegularDensity α x₀ y (s + u)
    rw [hy]; exact ENNReal.toReal_ofReal (fellerRegularDensity_nonneg α hx₀.le y (add_pos hs hu))
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq hae_real isOpen_Ioi hcont_g hcont_h hx

/-! ### Compound Poisson-Exponential Equivalence -/

/-- The 1-parameter compound Poisson-exponential regular density:
$$f_{\mathrm{CPE}}(z; \xi) = \sum_{l = 1}^\infty \frac{e^{-\xi} \xi^l}{l!}
\frac{\xi^l z^{l - 1} e^{-\xi z}}{(l - 1)!}, \qquad z > 0,\ \xi > 0.$$ -/
def cpeDensity (ξ z : ℝ) : ℝ :=
  ∑' l : ℕ, if 1 ≤ l ∧ 0 < z then
    Real.exp (-ξ) * ξ ^ l / (l ! : ℝ) * (ξ ^ l * z ^ (l - 1) * Real.exp (-ξ * z) / ((l - 1)! : ℝ))
  else 0

/-- Definitional unfolding of `cpeDensity`. -/
theorem cpeDensity_def (ξ z : ℝ) :
    cpeDensity ξ z = ∑' l : ℕ, if 1 ≤ l ∧ 0 < z then
      Real.exp (-ξ) * ξ ^ l / (l ! : ℝ) *
        (ξ ^ l * z ^ (l - 1) * Real.exp (-ξ * z) / ((l - 1)! : ℝ))
    else 0 := by
  rfl

/-- Modified Bessel closed form for `cpeDensity`: for $\xi > 0$ and $z > 0$,
$$f_{\mathrm{CPE}}(z; \xi) = \xi e^{-\xi(1 + z)} \frac{I_1(2\xi\sqrt{z})}{\sqrt{z}}.$$ -/
theorem cpeDensity_eq_besselI {ξ z : ℝ} (hξ : 0 < ξ) (hz : 0 < z) :
    cpeDensity ξ z =
      ξ * Real.exp (-ξ * (1 + z)) * Real.besselI 1 (2 * ξ * Real.sqrt z) / Real.sqrt z := by
  have h := hasSum_fellerTerm_bessel_core (a := ξ) (b := z) (c := ξ⁻¹) hξ hz (inv_pos.mpr hξ)
  have htsum : cpeDensity ξ z =
      Real.exp (-ξ - z / ξ⁻¹) * Real.sqrt (ξ / (z * ξ⁻¹)) *
        Real.besselI 1 (2 * Real.sqrt (z * ξ / ξ⁻¹)) := by
    rw [cpeDensity_def, ← h.tsum_eq]; congr 1; ext l
    by_cases hl : 1 ≤ l
    · have hl0 : 0 < l := Nat.lt_of_lt_of_le Nat.zero_lt_one hl
      simp only [hl, hl0, hz, and_self, ↓reduceIte, div_inv_eq_mul, inv_pow]
      have hfac1 : (l ! : ℝ) ≠ 0 := by positivity
      have hfac2 : ((l - 1)! : ℝ) ≠ 0 := by positivity
      have hξl : ξ ^ l ≠ 0 := by positivity
      field_simp [hfac1, hfac2, hξl]
    · have hl0 : ¬(0 < l) := by omega
      simp [hl, hl0]
  rw [htsum]
  have h1 : Real.exp (-ξ - z / ξ⁻¹) = Real.exp (-ξ * (1 + z)) := by
    rw [div_inv_eq_mul]; congr 1; ring
  have h2 : Real.sqrt (ξ / (z * ξ⁻¹)) = ξ / Real.sqrt z := by
    have hEq : ξ / (z * ξ⁻¹) = ξ ^ 2 / z := by field_simp [hξ.ne', hz.ne']
    rw [hEq, Real.sqrt_div (sq_nonneg ξ), Real.sqrt_sq hξ.le]
  have h3 : 2 * Real.sqrt (z * ξ / ξ⁻¹) = 2 * ξ * Real.sqrt z := by
    have hEq : z * ξ / ξ⁻¹ = ξ ^ 2 * z := by field_simp [hξ.ne']
    rw [hEq, Real.sqrt_mul (sq_nonneg ξ), Real.sqrt_sq hξ.le]; ring
  rw [h1, h2, h3]; ring

/-- Scaling equivalence expressing `fellerRegularDensity` in terms of `cpeDensity`:
for $x_0, x, t > 0$,
$$f(x_0, x; t) = \frac{1}{x_0 \mu(t; \alpha)\,\beta(t; \alpha)}
f_{\mathrm{CPE}}\!\left(\frac{x}{x_0 \mu(t; \alpha)\,\beta(t; \alpha)};\,
x_0 \mu(t; \alpha)\right).$$ -/
theorem fellerRegularDensity_eq_cpeDensity (α : ℝ) {x₀ x t : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x)
    (ht : 0 < t) :
    fellerRegularDensity α x₀ x t =
      (x₀ * fellerMu α t * fellerBeta α t)⁻¹ *
        cpeDensity (x₀ * fellerMu α t) (x / (x₀ * fellerMu α t * fellerBeta α t)) := by
  have hmu := fellerMu_pos α ht
  have hbeta := fellerBeta_pos α ht
  have hξ : 0 < x₀ * fellerMu α t := mul_pos hx₀ hmu
  have hz : 0 < x / (x₀ * fellerMu α t * fellerBeta α t) := by positivity
  rw [fellerRegularDensity_eq_besselI α hx₀ hx ht, cpeDensity_eq_besselI hξ hz]
  have harg : 2 * (x₀ * fellerMu α t) * Real.sqrt (x / (x₀ * fellerMu α t * fellerBeta α t)) =
      2 * Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t) := by
    have hsq : Real.sqrt ((x₀ * fellerMu α t) ^ 2 * (x / (x₀ * fellerMu α t * fellerBeta α t))) =
        (x₀ * fellerMu α t) * Real.sqrt (x / (x₀ * fellerMu α t * fellerBeta α t)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hξ.le]
    rw [mul_assoc, ← hsq]; congr 2; field_simp [hx₀.ne', hmu.ne', hbeta.ne']
  have hexp : -(x₀ * fellerMu α t) * (1 + x / (x₀ * fellerMu α t * fellerBeta α t)) =
      -x₀ * fellerMu α t - x / fellerBeta α t := by
    field_simp [hx₀.ne', hmu.ne', hbeta.ne']; ring
  have hpref : (x₀ * fellerMu α t * fellerBeta α t)⁻¹ * (x₀ * fellerMu α t) /
      Real.sqrt (x / (x₀ * fellerMu α t * fellerBeta α t)) =
      Real.sqrt (x₀ * fellerMu α t / (x * fellerBeta α t)) := by
    have hlhs : (x₀ * fellerMu α t * fellerBeta α t)⁻¹ * (x₀ * fellerMu α t) =
        (fellerBeta α t)⁻¹ := by field_simp [hx₀.ne', hmu.ne', hbeta.ne']
    rw [hlhs, ← Real.sqrt_sq (inv_nonneg.mpr hbeta.le), ← Real.sqrt_div (sq_nonneg _)]
    congr 1; field_simp [hx₀.ne', hmu.ne', hbeta.ne', hx.ne']
  rw [harg, hexp]
  calc
    Real.exp (-x₀ * fellerMu α t - x / fellerBeta α t) *
        Real.sqrt (x₀ * fellerMu α t / (x * fellerBeta α t)) *
        Real.besselI 1 (2 * Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t))
      = Real.exp (-x₀ * fellerMu α t - x / fellerBeta α t) *
          ((x₀ * fellerMu α t * fellerBeta α t)⁻¹ * (x₀ * fellerMu α t) /
            Real.sqrt (x / (x₀ * fellerMu α t * fellerBeta α t))) *
          Real.besselI 1 (2 * Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t)) := by rw [hpref]
    _ = _ := by ring

/-- Measure-level compound Poisson-exponential identification: for $x_0 \ge 0$ and $t > 0$,
`fellerTransitionMeasure α x₀ t` equals `compoundPoissonMeasure ξ (expMeasure (β(t; α))⁻¹)`
with Poisson rate $\xi = x_0 \mu(t; \alpha)$. -/
theorem fellerTransitionMeasure_eq_compoundPoissonMeasure (α : ℝ) {x₀ t : ℝ} (hx₀ : 0 ≤ x₀)
    (ht : 0 < t) :
    fellerTransitionMeasure α x₀ t =
      TauCeti.Probability.compoundPoissonMeasure
        (x₀ * fellerMu α t).toNNReal (expMeasure (fellerBeta α t)⁻¹) := by
  have hmu := fellerMu_pos α ht
  have hbeta := fellerBeta_pos α ht
  have hmb := fellerMu_mul_fellerBeta α ht
  let ξ : ℝ≥0 := (x₀ * fellerMu α t).toNNReal
  have hξ_coe : (ξ : ℝ) = x₀ * fellerMu α t := Real.coe_toNNReal _ (mul_nonneg hx₀ hmu.le)
  let _ := isProbabilityMeasure_fellerTransitionMeasure α hx₀ ht.le
  let _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hbeta)
  have hae_cp : ∀ᵐ x ∂(TauCeti.Probability.compoundPoissonMeasure ξ
      (expMeasure (fellerBeta α t)⁻¹)), 0 ≤ x := by
    rw [ae_iff, show {x : ℝ | ¬(0 ≤ x)} = Set.Iio 0 by ext x; simp,
      TauCeti.Probability.compoundPoissonMeasure_apply_eq_tsum]
    refine tsum_eq_zero_iff.mpr fun n ↦ ?_
    suffices h0 : (expMeasure (fellerBeta α t)⁻¹).convolutionPower n (Set.Iio 0) = 0 by simp [h0]
    induction n with
    | zero => rw [Measure.convolutionPower_zero, Measure.dirac_apply' _ measurableSet_Iio]; simp
    | succ k ih =>
      rw [Measure.convolutionPower_succ, Measure.conv,
        Measure.map_apply measurable_add measurableSet_Iio]
      have hsub2 : (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Iio 0 ⊆
          (Set.Iio 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iio 0) := fun ⟨a, b⟩ hab ↦ by
        simp only [Set.mem_preimage, Set.mem_Iio] at hab
        by_contra h
        simp only [Set.mem_union, Set.mem_prod, Set.mem_Iio, Set.mem_univ, and_true, true_and,
          not_or, not_lt] at h
        linarith
      refine measure_mono_null hsub2 (measure_union_null ?_ ?_)
      · rw [Measure.prod_prod, ih, zero_mul]
      · rw [Measure.prod_prod, expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio,
          lintegral_gammaPDF_of_nonpos le_rfl, mul_zero]
  refine ext_of_laplace_eq_nonneg (fellerTransitionMeasure_ae_nonneg α hx₀ ht.le) hae_cp
    fun θ hθ ↦ ?_
  rw [laplace_fellerTransitionMeasure α hx₀ ht hθ]
  have hnegθ : -θ < (fellerBeta α t)⁻¹ := by linarith [inv_pos.mpr hbeta]
  have hint_exp : Integrable (fun x ↦ Real.exp (-θ * x)) (expMeasure (fellerBeta α t)⁻¹) := by
    have hmem : -θ ∈ integrableExpSet (id : ℝ → ℝ) (expMeasure (fellerBeta α t)⁻¹) := by
      rw [TauCeti.Probability.integrableExpSet_id_expMeasure (inv_pos.mpr hbeta)]
      exact Set.mem_Iio.mpr hnegθ
    simpa [integrableExpSet] using hmem
  have hmem_cp := TauCeti.Probability.integrable_exp_mul_compoundPoissonMeasure ξ
    (f := AddMonoidHom.id ℝ) measurable_id hint_exp
  change _ = mgf (AddMonoidHom.id ℝ)
    (TauCeti.Probability.compoundPoissonMeasure ξ (expMeasure (fellerBeta α t)⁻¹)) (-θ)
  rw [TauCeti.Probability.mgf_compoundPoissonMeasure ξ (f := AddMonoidHom.id ℝ)
    measurable_id hmem_cp]
  change _ = Real.exp ((ξ : ℝ) * (mgf id (expMeasure (fellerBeta α t)⁻¹) (-θ) - 1))
  rw [TauCeti.Probability.mgf_id_expMeasure (inv_pos.mpr hbeta) hnegθ, hξ_coe, ← hmb]
  congr 1
  have hden : 1 + fellerBeta α t * θ ≠ 0 := by positivity
  have hden2 : (fellerBeta α t)⁻¹ - -θ ≠ 0 := by linarith [inv_pos.mpr hbeta]
  field_simp [hden, hden2, hbeta.ne']; ring

/-- Rescaled compound Poisson-exponential law: for $x_0 > 0$ and $t > 0$, letting
$\xi = x_0 \mu(t; \alpha)$ and $Z_\xi \sim \mathrm{CompoundPoisson}(\xi, \mathrm{Exp}(\xi))$,
the Feller transition measure is the pushforward of $Z_\xi$ under scaling by $x_0 e^{\alpha t}$:
$$X(t) \stackrel{d}{=} x_0 e^{\alpha t} Z_{x_0 \mu(t; \alpha)}.$$ -/
theorem fellerTransitionMeasure_eq_map_compoundPoissonMeasure (α : ℝ) {x₀ t : ℝ} (hx₀ : 0 < x₀)
    (ht : 0 < t) :
    fellerTransitionMeasure α x₀ t =
      (TauCeti.Probability.compoundPoissonMeasure
        (x₀ * fellerMu α t).toNNReal (expMeasure (x₀ * fellerMu α t))).map
        (fun z ↦ (x₀ * Real.exp (α * t)) * z) := by
  have hmu := fellerMu_pos α ht
  have hbeta := fellerBeta_pos α ht
  let c : ℝ := x₀ * Real.exp (α * t)
  have hc : 0 < c := by positivity
  let _ := isProbabilityMeasure_expMeasure (mul_pos hx₀ hmu)
  have hhom : (fun z : ℝ ↦ c * z) = (LinearMap.mul ℝ ℝ c).toAddMonoidHom := by ext z; simp
  rw [fellerTransitionMeasure_eq_compoundPoissonMeasure α hx₀.le ht, hhom,
    TauCeti.Probability.map_compoundPoissonMeasure _ _ _ (measurable_const.mul measurable_id)]
  congr 1
  change expMeasure (fellerBeta α t)⁻¹ = (expMeasure (x₀ * fellerMu α t)).map (c * ·)
  rw [TauCeti.Probability.expMeasure_map_const_mul hc]
  congr 1; dsimp only [c]; rw [← fellerMu_mul_fellerBeta α ht]
  field_simp [hx₀.ne', hmu.ne', hbeta.ne']

end Papers.arxiv_2504_19428
