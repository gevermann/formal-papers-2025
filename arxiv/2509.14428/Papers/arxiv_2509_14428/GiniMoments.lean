module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haolin Zou, Heyuan Yao, Victor H. de la Peña,
   "A Scalable Formula for the Moments of a Family of Self-Normalized Statistics",
   arXiv:2509.14428 (v1), https://arxiv.org/abs/2509.14428v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.GiniMeanDiff
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2509_14428.MainTheorem

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# First Moment and Overlap Quantities of the Sample Gini Coefficient

This file formalizes the population Gini mean difference (GMD), the population and sample Gini
coefficients (abbreviating `ProbabilityTheory.giniMeanDiff` and `ProbabilityTheory.giniIndex`
from `PaperLib.Statistics.Survival.GiniMeanDiff`), the first-moment and relative-mean
representations via exponential tilting, and the second-moment overlap quantities
$\xi_0, \xi_1, \xi_2$ from Haolin Zou, Heyuan Yao, and Victor H. de la Peña, *A Scalable Formula
for the Moments of a Family of Self-Normalized Statistics* (`arXiv:2509.14428v1`), in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2509_14428.gmd` and `Papers.arxiv_2509_14428.popGini`: abbreviations for the
  canonical population Gini mean difference `ProbabilityTheory.giniMeanDiff` and population Gini
  coefficient `ProbabilityTheory.giniIndex`, with scale covariance/invariance (`gmd_map_const_mul`,
  `popGini_map_const_mul`) and strict positivity under non-degeneracy (`mean_pos_of_gmd_ne_zero`,
  `popGini_pos_of_gmd_ne_zero`).
* `Papers.arxiv_2509_14428.giniNumerator` and `Papers.arxiv_2509_14428.sampleGini`: the
  sample Gini numerator and self-normalized sample Gini coefficient $\widehat{G}$, uniform bound
  (`abs_sampleGini_le`), and moment-free $L^1$/$L^2$ integrability (`integrable_sampleGini`,
  `integrable_sampleGini_sq`, `memLp_two_sampleGini`).
* `Papers.arxiv_2509_14428.giniTiltRatio`,
  `Papers.arxiv_2509_14428.expectation_sampleGini`, and
  `Papers.arxiv_2509_14428.expectation_sampleGini_div_popGini`: first-moment and relative-mean
  representations of $\widehat{G}$.
* `Papers.arxiv_2509_14428.giniXi0`, `Papers.arxiv_2509_14428.giniXi1`, and
  `Papers.arxiv_2509_14428.giniXi2`: the overlap quantities $\xi_0, \xi_1, \xi_2$, the
  variance identity $\xi_2(\mu) = 2\,\mathrm{Var}_\mu(X)$, the inequality
  $\xi_0(\mu) \le \xi_1(\mu)$, and positivity under non-zero variance.

## Source correspondence

* Example 1 (Section 2.1): `sampleGini`, `sampleGini_of_ne_zero`.
* `\label{Def of population Gini}` (Section 2.2): `popGini`, `popGini_eq_of_indep`.
* `\label{Def of sample Gini HAT}` (Section 2.2): `sampleGini_eq_sampleMean_form`.
* `\label{equ: GMD}` (Section 2.2): `gmd`, `gmd_eq_expectation_of_indep`.
* `\label{thm: Gini Expectation and Ratio}`, and
  `\label{equ: R for Gini}` (Section 2.2): `giniTiltRatio`, `expectation_sampleGini`,
  `expectation_sampleGini_div_popGini`.
* `\label{def: xi}` (Section 2.2): `giniXi0`, `giniXi1`, `giniXi2`, `giniXi0_eq_gmd_sq`,
  `giniXi2_eq_two_mul_variance`.

## Formalization Notes

None.
-/
public section

open MeasureTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_14428

/-! ### Helper lemma for non-negativity transfer -/

/-- Almost-everywhere non-negativity of a random variable transfers to its law. -/
private theorem ae_nonneg_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ} (hLaw : ProbabilityTheory.HasLaw X μ ℙ)
    (hNonneg : ∀ᵐ ω ∂ℙ, 0 ≤ X ω) :
    ∀ᵐ x ∂μ, 0 ≤ x :=
  (hLaw.ae_iff (p := fun x : ℝ ↦ 0 ≤ x)
    (measurableSet_setOfPred.mp (measurableSet_Ici (a := (0 : ℝ))))).mp hNonneg

/-! ### Population Gini Mean Difference and Population Gini Coefficient -/

/-- The population Gini mean difference $\mathrm{GMD}(\mu)$ of a real measure $\mu$, abbreviating
`ProbabilityTheory.giniMeanDiff`. -/
noncomputable abbrev gmd (μ : Measure ℝ) : ℝ := ProbabilityTheory.giniMeanDiff μ

/-- Definitional unfolding equation for `gmd`. -/
theorem gmd_def (μ : Measure ℝ) :
    gmd μ = 2 * ∫ t : ℝ, ProbabilityTheory.cdf μ t * ProbabilityTheory.survivalFun μ t :=
  ProbabilityTheory.giniMeanDiff_def μ

/-- For a probability measure $\mu$,
$\mathrm{GMD}(\mu) = \iint |x_1 - x_2|\,d\mu(x_1)\,d\mu(x_2)$. -/
theorem gmd_eq_integral_abs_sub_prod {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    gmd μ = ∫ z, |z.1 - z.2| ∂(μ.prod μ) :=
  (ProbabilityTheory.integral_abs_sub_prod_self μ).symm

/-- The Gini mean difference of the zero measure vanishes. -/
@[simp, grind =]
theorem gmd_zero_measure : gmd (0 : Measure ℝ) = 0 := by
  rw [gmd_def]
  have h0 : ∀ t : ℝ,
      ProbabilityTheory.cdf (0 : Measure ℝ) t *
        ProbabilityTheory.survivalFun (0 : Measure ℝ) t = 0 := fun t ↦ by simp
  simp_rw [h0]
  simp

/-- The population Gini mean difference is non-negative. -/
theorem gmd_nonneg (μ : Measure ℝ) : 0 ≤ gmd μ := ProbabilityTheory.giniMeanDiff_nonneg μ

/-- When $\mu$ is an integrable probability measure, $(x_1, x_2) \mapsto |x_1 - x_2|$ is
integrable with respect to $\mu \otimes \mu$. -/
theorem integrable_abs_sub_prod {μ : Measure ℝ} [IsProbabilityMeasure μ] (hInt : Integrable id μ) :
    Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2|) (μ.prod μ) := by
  have h1 : Integrable (fun z : ℝ × ℝ ↦ z.1) (μ.prod μ) := hInt.comp_fst μ
  have h2 : Integrable (fun z : ℝ × ℝ ↦ z.2) (μ.prod μ) := hInt.comp_snd μ
  exact (h1.sub h2).abs

/-- For two independent random variables $X_1, X_2$ with common law $\mu$,
$\mathbb{E}[|X_1 - X_2|] = \mathrm{GMD}(\mu)$. -/
theorem gmd_eq_expectation_of_indep {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {X₁ X₂ : Ω → ℝ} {μ : Measure ℝ}
    (hIndep : ProbabilityTheory.IndepFun X₁ X₂ ℙ)
    (hLaw₁ : ProbabilityTheory.HasLaw X₁ μ ℙ)
    (hLaw₂ : ProbabilityTheory.HasLaw X₂ μ ℙ) :
    (∫ ω, |X₁ ω - X₂ ω| ∂ℙ) = gmd μ := by
  let _ : IsProbabilityMeasure μ := hLaw₁.isProbabilityMeasure_iff.mp ‹_›
  have hPair : ProbabilityTheory.HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (μ.prod μ) ℙ :=
    hIndep.hasLaw_prod hLaw₁ hLaw₂
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ |z.1 - z.2|) (μ.prod μ) :=
    (Continuous.measurable (by fun_prop)).aestronglyMeasurable
  simpa [gmd_eq_integral_abs_sub_prod, Function.comp_def] using hPair.integral_comp hm

/-- Scaling a probability measure $\mu$ by a non-negative constant $c \ge 0$ scales
$\mathrm{GMD}(\mu)$ by $c$. -/
theorem gmd_map_const_mul {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c) :
    gmd (μ.map (c * ·)) = c * gmd μ := by
  rcases hc.eq_or_lt with rfl | hpos
  · have hmap : μ.map ((0 : ℝ) * ·) = Measure.dirac 0 := by
      have hfn : ((0 : ℝ) * ·) = fun _ : ℝ ↦ (0 : ℝ) := by ext; simp
      rw [hfn, Measure.map_const, measure_univ, one_smul]
    rw [hmap, zero_mul]
    exact ProbabilityTheory.giniMeanDiff_dirac 0
  · exact ProbabilityTheory.giniMeanDiff_map_mul_left μ hpos

/-- The population Gini coefficient
$G(\mu) = \mathrm{GMD}(\mu) / (2 \int x\,d\mu(x))$ of a real measure $\mu$, abbreviating
`ProbabilityTheory.giniIndex`. -/
noncomputable abbrev popGini (μ : Measure ℝ) : ℝ := ProbabilityTheory.giniIndex μ

/-- Definitional unfolding equation for `popGini`. -/
theorem popGini_def (μ : Measure ℝ) : popGini μ = gmd μ / (2 * ∫ x, x ∂μ) :=
  ProbabilityTheory.giniIndex_def μ

/-- The population Gini coefficient of the zero measure vanishes. -/
@[simp, grind =]
theorem popGini_zero_measure : popGini (0 : Measure ℝ) = 0 := by simp [popGini_def]

/-- For a measure supported on $[0, \infty)$, the population Gini coefficient is non-negative. -/
theorem popGini_nonneg {μ : Measure ℝ} (hμ : ∀ᵐ x ∂μ, 0 ≤ x) : 0 ≤ popGini μ := by
  rw [popGini_def]
  exact div_nonneg (gmd_nonneg μ) (mul_nonneg zero_le_two (integral_nonneg_of_ae hμ))

/-- For two independent random variables $X_1, X_2$ with common law $\mu$,
$\mathbb{E}[|X_1 - X_2|] / (2\,\mathbb{E}[X_1]) = G(\mu)$. -/
theorem popGini_eq_of_indep {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {X₁ X₂ : Ω → ℝ} {μ : Measure ℝ}
    (hIndep : ProbabilityTheory.IndepFun X₁ X₂ ℙ)
    (hLaw₁ : ProbabilityTheory.HasLaw X₁ μ ℙ)
    (hLaw₂ : ProbabilityTheory.HasLaw X₂ μ ℙ) :
    (∫ ω, |X₁ ω - X₂ ω| ∂ℙ) / (2 * ∫ ω, X₁ ω ∂ℙ) = popGini μ := by
  have hmean : (∫ ω, X₁ ω ∂ℙ) = ∫ x, x ∂μ := by
    simpa [Function.comp_def] using hLaw₁.integral_comp aestronglyMeasurable_id
  rw [popGini_def, gmd_eq_expectation_of_indep hIndep hLaw₁ hLaw₂, hmean]

/-- Scaling a probability measure by a strictly positive constant $c > 0$ leaves the population
Gini coefficient invariant. -/
theorem popGini_map_const_mul {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c) :
    popGini (μ.map (c * ·)) = popGini μ := by
  have hm : Measurable (c * · : ℝ → ℝ) := measurable_const_mul c
  have hmean : (∫ y, y ∂μ.map (c * ·)) = c * ∫ x, x ∂μ := by
    change (∫ y, id y ∂μ.map (c * ·)) = c * ∫ x, x ∂μ
    rw [integral_map hm.aemeasurable aestronglyMeasurable_id, ← integral_const_mul]; rfl
  rw [popGini_def, popGini_def, gmd_map_const_mul hc.le, hmean]
  have hrew : 2 * (c * ∫ x, x ∂μ) = c * (2 * ∫ x, x ∂μ) := by ring
  rw [hrew, mul_div_mul_left _ _ hc.ne']

/-- An integrable non-negative probability law with $\mathrm{GMD}(\mu) \neq 0$ has strictly positive
mean. -/
theorem mean_pos_of_gmd_ne_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hInt : Integrable id μ) (hGmd : gmd μ ≠ 0) :
    0 < ∫ x, x ∂μ := by
  rcases (integral_nonneg_of_ae hμ).eq_or_lt with h0 | hpos
  · have hae0 : (fun x : ℝ ↦ x) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hμ hInt).mp h0.symm
    have hprod0 : (fun z : ℝ × ℝ ↦ |z.1 - z.2|) =ᵐ[μ.prod μ] 0 := by
      have hae1 : (fun z : ℝ × ℝ ↦ z.1) =ᵐ[μ.prod μ] 0 :=
        measurePreserving_fst.quasiMeasurePreserving.ae hae0
      have hae2 : (fun z : ℝ × ℝ ↦ z.2) =ᵐ[μ.prod μ] 0 :=
        measurePreserving_snd.quasiMeasurePreserving.ae hae0
      filter_upwards [hae1, hae2] with z hz1 hz2
      simp [hz1, hz2]
    have hzero : gmd μ = 0 := by rw [gmd_eq_integral_abs_sub_prod, integral_congr_ae hprod0]; simp
    exact absurd hzero hGmd
  · exact hpos

/-- An integrable non-negative probability law with $\mathrm{GMD}(\mu) \neq 0$ has strictly positive
population Gini coefficient. -/
theorem popGini_pos_of_gmd_ne_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hInt : Integrable id μ) (hGmd : gmd μ ≠ 0) :
    0 < popGini μ := by
  rw [popGini_def]
  exact div_pos (lt_of_le_of_ne (gmd_nonneg μ) hGmd.symm)
    (mul_pos zero_lt_two (mean_pos_of_gmd_ne_zero hμ hInt hGmd))

/-! ### Sample Gini Numerator and Sample Gini Coefficient -/

/-- The numerator $(2(n - 1))^{-1} \sum_{i \neq j} |x_i - x_j|$ of the sample Gini coefficient
expressed in self-normalized form. -/
noncomputable def giniNumerator {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (2 * ((n : ℝ) - 1))⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |x i - x j|

/-- Definitional unfolding equation for `giniNumerator`. -/
theorem giniNumerator_def {n : ℕ} (x : Fin n → ℝ) :
    giniNumerator x =
      (2 * ((n : ℝ) - 1))⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |x i - x j| := by rfl

/-- The sample Gini numerator vanishes at the zero tuple. -/
@[simp, grind =]
theorem giniNumerator_zero {n : ℕ} : giniNumerator (0 : Fin n → ℝ) = 0 := by
  simp [giniNumerator_def]

/-- The sample Gini numerator is measurable on $\mathbb{R}^n$. -/
@[fun_prop]
theorem measurable_giniNumerator {n : ℕ} : Measurable (giniNumerator (n := n)) := by
  unfold giniNumerator
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  exact continuous_abs.measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))

/-- Scaling a tuple by $c \ge 0$ scales `giniNumerator` by $c$. -/
theorem giniNumerator_const_mul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (x : Fin n → ℝ) :
    giniNumerator (fun i ↦ c * x i) = c * giniNumerator x := by
  rw [giniNumerator_def, giniNumerator_def]
  have hsum : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |c * x i - c * x j|) =
      c * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |x i - x j| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  rw [hsum]; ring

/-- For $n \ge 2$, the sample Gini numerator is non-negative. -/
theorem giniNumerator_nonneg {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) : 0 ≤ giniNumerator x := by
  have hn1 : 0 ≤ (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
  rw [giniNumerator_def]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg zero_le_two hn1))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- For non-negative observations ($n \ge 2$), `giniNumerator x ≤ sampleSum x`, since each pairwise
distance satisfies $|x_i - x_j| \le x_i + x_j$. -/
theorem giniNumerator_le_sampleSum {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    giniNumerator x ≤ sampleSum x := by
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
  have hpair : ∀ i j : Fin n, |x i - x j| ≤ x i + x j := fun i j ↦ by
    rcases le_total (x i) (x j) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith [hx i]
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [hx j]
  have hsum_le : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |x i - x j|) ≤
      2 * ((n : ℝ) - 1) * sampleSum x := by
    calc
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |x i - x j|) ≤
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (x i + x j) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
      _ = ∑ i : Fin n, (((n : ℝ) - 1) * x i + (sampleSum x - x i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
          Finset.sum_erase_eq_sub (Finset.mem_univ i), ← sampleSum_def]
      _ = 2 * ((n : ℝ) - 1) * sampleSum x := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← sampleSum_def]
        ring
  rw [giniNumerator_def]
  calc
    (2 * ((n : ℝ) - 1))⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |x i - x j| ≤
        (2 * ((n : ℝ) - 1))⁻¹ * (2 * ((n : ℝ) - 1) * sampleSum x) :=
      mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (by positivity))
    _ = sampleSum x := by
      have hne : 2 * ((n : ℝ) - 1) ≠ 0 := by positivity
      field_simp [hne]

/-- Expectation of `giniNumerator` under an $n$-fold i.i.d. product probability measure ($n \ge 2$)
equals $\frac{n}{2}\,\mathrm{GMD}(\nu)$. -/
theorem integral_giniNumerator_pi {n : ℕ} (hn : 2 ≤ n) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hInt : Integrable id ν) :
    ∫ x : Fin n → ℝ, giniNumerator x ∂Measure.pi (fun _ : Fin n ↦ ν) = ((n : ℝ) / 2) * gmd ν := by
  have hIntProd : Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2|) (ν.prod ν) :=
    integrable_abs_sub_prod hInt
  have hPairLaw : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
      MeasurePreserving (fun x : Fin n → ℝ ↦ (x i, x j))
        (Measure.pi fun _ : Fin n ↦ ν) (ν.prod ν) := fun i j hj ↦
    TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ ν) (Finset.ne_of_mem_erase hj).symm
  have hTermInt : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
      Integrable (fun x : Fin n → ℝ ↦ |x i - x j|) (Measure.pi fun _ : Fin n ↦ ν) :=
    fun i j hj ↦ (hPairLaw i j hj).integrable_comp_of_integrable hIntProd
  have hInnerInt : ∀ i : Fin n,
      Integrable (fun x : Fin n → ℝ ↦ ∑ j ∈ Finset.univ.erase i, |x i - x j|)
        (Measure.pi fun _ : Fin n ↦ ν) :=
    fun i ↦ integrable_finsetSum _ fun j hj ↦ hTermInt i j hj
  have hTermEq : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
      (∫ x : Fin n → ℝ, |x i - x j| ∂Measure.pi (fun _ : Fin n ↦ ν)) = gmd ν := fun i j hj ↦
    ((hPairLaw i j hj).hasLaw.integral_comp hIntProd.aestronglyMeasurable).trans
      gmd_eq_integral_abs_sub_prod.symm
  simp_rw [giniNumerator_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hInnerInt i]
  have hrow : ∀ i : Fin n,
      (∫ x : Fin n → ℝ, ∑ j ∈ Finset.univ.erase i, |x i - x j| ∂Measure.pi (fun _ : Fin n ↦ ν)) =
        ((n : ℝ) - 1) * gmd ν := fun i ↦ by
    rw [integral_finsetSum _ (fun j hj ↦ hTermInt i j hj), Finset.sum_congr rfl (hTermEq i),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
  field_simp [hn1_ne]

/-- The sample Gini coefficient $\widehat{G}(\mathbf{x})$, realized as
`selfNormStat giniNumerator 1 r x`. -/
noncomputable def sampleGini {n : ℕ} (r : ℝ) (x : Fin n → ℝ) : ℝ :=
  selfNormStat giniNumerator 1 r x

/-- Definitional unfolding equation for `sampleGini`. -/
theorem sampleGini_def {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    sampleGini r x = selfNormStat giniNumerator 1 r x := by rfl

/-- At the zero tuple, `sampleGini r 0 = r`. -/
@[simp, grind =]
theorem sampleGini_zero {n : ℕ} (r : ℝ) : sampleGini (n := n) r 0 = r := by
  rw [sampleGini_def, selfNormStat_zero]

/-- Away from the zero tuple, `sampleGini r x = giniNumerator x / sampleSum x`. -/
theorem sampleGini_of_ne_zero {n : ℕ} (r : ℝ) {x : Fin n → ℝ} (hx : x ≠ 0) :
    sampleGini r x = giniNumerator x / sampleSum x := by
  rw [sampleGini_def, selfNormStat_of_ne_zero _ _ _ hx, Real.rpow_one]

/-- Away from the zero tuple ($n \ge 2$), the sample Gini coefficient equals the ratio of the
pairwise average difference $((n(n - 1))^{-1} \sum_{i \neq j} |x_i - x_j|)$ to $2\bar{x}_n$. -/
theorem sampleGini_eq_sampleMean_form {n : ℕ} (hn : 2 ≤ n) (r : ℝ) {x : Fin n → ℝ}
    (hx : x ≠ 0) :
    sampleGini r x =
      (((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |x i - x j|) /
        (2 * sampleMean x) := by
  have hn0 : n ≠ 0 := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
  rw [sampleGini_of_ne_zero r hx, giniNumerator_def, ← mul_sampleMean_eq_sampleSum hn0 x]
  field_simp [hn_ne, hn1_ne]

/-- The sample Gini coefficient is measurable on $\mathbb{R}^n$. -/
@[fun_prop]
theorem measurable_sampleGini {n : ℕ} (r : ℝ) : Measurable (sampleGini (n := n) r) := by
  unfold sampleGini
  exact measurable_selfNormStat measurable_giniNumerator 1 r

/-- The sample Gini coefficient is invariant under positive scalar multiplication of the sample. -/
theorem sampleGini_const_mul {n : ℕ} {c : ℝ} (hc : 0 < c) (r : ℝ) (x : Fin n → ℝ) :
    sampleGini r (fun i ↦ c * x i) = sampleGini r x := by
  by_cases hx0 : x = 0
  · subst hx0
    have hc0 : (fun i : Fin n ↦ c * (0 : Fin n → ℝ) i) = 0 := by ext; simp
    rw [hc0, sampleGini_zero]
  · have hcx0 : (fun i : Fin n ↦ c * x i) ≠ 0 := fun h ↦
      hx0 (funext fun i ↦ (mul_eq_zero.mp (congrFun h i)).resolve_left hc.ne')
    rw [sampleGini_of_ne_zero r hcx0, sampleGini_of_ne_zero r hx0, giniNumerator_const_mul hc.le,
      sampleSum_const_mul, mul_div_mul_left _ _ hc.ne']

/-- Uniform pointwise bound $|\widehat{G}(\mathbf{x})| \le \max(1, |r|)$ on the non-negative
orthant for $n \ge 2$. -/
theorem abs_sampleGini_le {n : ℕ} (hn : 2 ≤ n) (r : ℝ) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    |sampleGini r x| ≤ max 1 |r| := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [sampleGini_zero]
    exact le_max_right _ _
  · have hS_pos : 0 < sampleSum x := (sampleSum_pos_iff_of_nonneg hx).mpr hx0
    have hnonneg : 0 ≤ giniNumerator x / sampleSum x :=
      div_nonneg (giniNumerator_nonneg hn x) hS_pos.le
    rw [sampleGini_of_ne_zero r hx0, abs_of_nonneg hnonneg]
    exact le_trans ((div_le_one hS_pos).mpr (giniNumerator_le_sampleSum hn hx)) (le_max_left 1 |r|)

/-- On any probability space, `sampleGini` of an almost-surely non-negative measurable sample of
size $n \ge 2$ is integrable without any moment assumption on the observations. -/
theorem integrable_sampleGini {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} (r : ℝ)
    (hX : ∀ i, AEMeasurable (X i) ℙ) (hNonneg : ∀ i, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω) :
    Integrable (fun ω ↦ sampleGini r (fun i ↦ X i ω)) ℙ := by
  simp_rw [sampleGini_def]
  refine integrable_selfNormStat_of_ae_bdd hX measurable_giniNumerator (C := max 1 |r|) ?_
  filter_upwards [ae_all_iff.mpr hNonneg] with ω hω
  rw [← sampleGini_def]
  exact abs_sampleGini_le hn r hω

/-- On any probability space, `sampleGini ^ 2` of an almost-surely non-negative measurable sample
of size $n \ge 2$ is integrable without any moment assumption on the observations. -/
theorem integrable_sampleGini_sq {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} (r : ℝ)
    (hX : ∀ i, AEMeasurable (X i) ℙ) (hNonneg : ∀ i, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω) :
    Integrable (fun ω ↦ sampleGini r (fun i ↦ X i ω) ^ 2) ℙ := by
  have hm : AEStronglyMeasurable (fun ω ↦ sampleGini r (fun i ↦ X i ω) ^ 2) ℙ :=
    ((measurable_sampleGini r).pow_const 2).aestronglyMeasurable.comp_aemeasurable
      (AEMeasurable.of_eval hX)
  refine Integrable.of_bound hm (max 1 |r| ^ 2) ?_
  filter_upwards [ae_all_iff.mpr hNonneg] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sampleGini_le hn r hω) 2

/-- On any probability space, `sampleGini` of an almost-surely non-negative measurable sample of
size $n \ge 2$ belongs to $L^2(\mathbb{P})$ without any moment assumption on the observations. -/
theorem memLp_two_sampleGini {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} (r : ℝ)
    (hX : ∀ i, AEMeasurable (X i) ℙ) (hNonneg : ∀ i, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω) :
    MemLp (fun ω ↦ sampleGini r (fun i ↦ X i ω)) 2 ℙ := by
  have hm : AEStronglyMeasurable (fun ω ↦ sampleGini r (fun i ↦ X i ω)) ℙ :=
    (measurable_sampleGini r).aestronglyMeasurable.comp_aemeasurable (AEMeasurable.of_eval hX)
  exact (memLp_two_iff_integrable_sq hm).mpr (integrable_sampleGini_sq hn r hX hNonneg)

/-! ### Expectation and Ratio Formulae for the Sample Gini Coefficient -/

/-- The exponentially tilted GMD ratio
$g(\lambda) = \mathrm{GMD}(\mu^{(\lambda)}) / \mathrm{GMD}(\mu)$ associated with a real measure
$\mu$. -/
noncomputable def giniTiltRatio (μ : Measure ℝ) (lam : ℝ) : ℝ :=
  gmd (expTilt μ lam) / gmd μ

/-- Definitional unfolding equation for `giniTiltRatio`. -/
theorem giniTiltRatio_def (μ : Measure ℝ) (lam : ℝ) :
    giniTiltRatio μ lam = gmd (expTilt μ lam) / gmd μ := by rfl

/-- At $\lambda = 0$, the tilted GMD ratio of a probability law with non-zero GMD equals $1$. -/
theorem giniTiltRatio_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (hGmd : gmd μ ≠ 0) :
    giniTiltRatio μ 0 = 1 := by
  rw [giniTiltRatio_def, expTilt_zero, div_self hGmd]

/-- The tilted GMD ratio is non-negative for all $\lambda \in \mathbb{R}$. -/
theorem giniTiltRatio_nonneg (μ : Measure ℝ) (lam : ℝ) : 0 ≤ giniTiltRatio μ lam := by
  rw [giniTiltRatio_def]
  exact div_nonneg (gmd_nonneg _) (gmd_nonneg _)

/-- Integrability on $(0, \infty)$ of $\lambda \mapsto \mathrm{GMD}(\mu^{(\lambda)})\,
L_\mu(\lambda)^n$ for any probability measure $\mu$ supported on $[0, \infty)$ and $n \ge 2$. -/
theorem integrableOn_gmd_expTilt_mul_laplaceTransform_pow
    {n : ℕ} (hn : 2 ≤ n) {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    IntegrableOn (fun lam : ℝ ↦ gmd (expTilt μ lam) * laplaceTransform μ lam ^ n)
      (Set.Ioi (0 : ℝ)) := by
  let ℙ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  let X : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ x i
  have hIndep : ProbabilityTheory.iIndepFun X ℙ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hLaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (X i) μ ℙ :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).hasLaw
  have hNonneg : ∀ i : Fin n, ∀ᵐ x ∂ℙ, 0 ≤ X i x :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae hμ
  have hInt : Integrable (fun x ↦ selfNormStat giniNumerator 1 0 (fun i ↦ X i x)) ℙ := by
    simpa [← sampleGini_def] using
      integrable_sampleGini hn 0 (fun i ↦ (hLaw i).aemeasurable) hNonneg
  have hKernel := integrableOn_selfNormStat_tiltKernel_iid 0 hIndep hLaw hNonneg
    measurable_giniNumerator giniNumerator_zero one_pos hInt
  have hn_ne : ((n : ℝ) / 2) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero
  refine IntegrableOn.congr_fun (Integrable.const_mul hKernel (((n : ℝ) / 2)⁻¹))
    (fun lam hlam ↦ ?_) measurableSet_Ioi
  have hlam_pos : 0 < lam := mem_Ioi.mp hlam
  let _ : IsProbabilityMeasure (expTilt μ lam) := isProbabilityMeasure_expTilt hμ hlam_pos.le
  have hInt_tilt : Integrable id (expTilt μ lam) := integrable_id_expTilt hμ hlam_pos
  have hpow : lam ^ ((1 : ℝ) - 1) = 1 := by norm_num
  rw [hpow, one_mul, integral_giniNumerator_pi hn hInt_tilt]
  field_simp [hn_ne]

/-- **First moment of the sample Gini coefficient.** For i.i.d. non-negative observations
$X_1, \dots, X_n$ ($n \ge 2$) with common law $\mu$,
$$\mathbb{E}[\widehat{G}(\mathbf{X})] =
  \frac{n}{2} \int_0^\infty \mathrm{GMD}(\mu^{(\lambda)})\,L_\mu(\lambda)^n\,d\lambda +
  r\,\mathbb{P}(X_1 = 0)^n.$$ -/
theorem expectation_sampleGini
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {μ : Measure ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ ℙ)
    (hNonneg : ∀ i, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω) :
    ∫ ω, sampleGini r (fun i ↦ X i ω) ∂ℙ =
      ((n : ℝ) / 2) *
        (∫ lam in Set.Ioi (0 : ℝ), gmd (expTilt μ lam) * laplaceTransform μ lam ^ n) +
        r * ℙ.real {ω | X ⟨0, by omega⟩ ω = 0} ^ n := by
  have hn_pos : 0 < n := by omega
  let _ : IsProbabilityMeasure μ := (hLaw ⟨0, hn_pos⟩).isProbabilityMeasure_iff.mp ‹_›
  have hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x := ae_nonneg_of_hasLaw (hLaw ⟨0, hn_pos⟩) (hNonneg ⟨0, hn_pos⟩)
  have hInt : Integrable (fun ω ↦ selfNormStat giniNumerator 1 r (fun i ↦ X i ω)) ℙ := by
    simpa [← sampleGini_def] using
      integrable_sampleGini hn r (fun i ↦ (hLaw i).aemeasurable) hNonneg
  simp_rw [sampleGini_def]
  rw [expectation_selfNormStat_iid hn_pos r hIndep hLaw hNonneg measurable_giniNumerator
    giniNumerator_zero one_pos hInt, Real.Gamma_one, inv_one, one_mul]
  congr 1
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
  have hlam_pos : 0 < lam := mem_Ioi.mp hlam
  let _ : IsProbabilityMeasure (expTilt μ lam) := isProbabilityMeasure_expTilt hμ_nn hlam_pos.le
  have hInt_tilt : Integrable id (expTilt μ lam) := integrable_id_expTilt hμ_nn hlam_pos
  have hpow : lam ^ ((1 : ℝ) - 1) = 1 := by norm_num
  rw [hpow, one_mul, integral_giniNumerator_pi hn hInt_tilt]
  ring

/-- **Relative expectation formula for the sample Gini coefficient.** For i.i.d. integrable
non-negative observations $X_1, \dots, X_n$ ($n \ge 2$) with $\mathrm{GMD}(\mu) \neq 0$,
$$\frac{\mathbb{E}[\widehat{G}(\mathbf{X})]}{G(\mu)} =
  n\,\mathbb{E}[X_1] \int_0^\infty g(\lambda)\,L_\mu(\lambda)^n\,d\lambda +
  \frac{r\,\mathbb{P}(X_1 = 0)^n}{G(\mu)},$$
where $g(\lambda) = \mathrm{GMD}(\mu^{(\lambda)}) / \mathrm{GMD}(\mu)$. -/
theorem expectation_sampleGini_div_popGini
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {μ : Measure ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ ℙ)
    (hNonneg : ∀ i, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω)
    (hInt : Integrable (X ⟨0, by omega⟩) ℙ)
    (hNondeg : gmd μ ≠ 0) :
    (∫ ω, sampleGini r (fun i ↦ X i ω) ∂ℙ) / popGini μ =
      (n : ℝ) * (∫ ω, X ⟨0, by omega⟩ ω ∂ℙ) *
        (∫ lam in Set.Ioi (0 : ℝ), giniTiltRatio μ lam * laplaceTransform μ lam ^ n) +
        r * ℙ.real {ω | X ⟨0, by omega⟩ ω = 0} ^ n / popGini μ := by
  have hn_pos : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn_pos⟩
  let _ : IsProbabilityMeasure μ := (hLaw i₀).isProbabilityMeasure_iff.mp ‹_›
  have hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x := ae_nonneg_of_hasLaw (hLaw i₀) (hNonneg i₀)
  have hInt_μ : Integrable id μ := by
    rw [← (hLaw i₀).map_eq, integrable_map_measure aestronglyMeasurable_id (hLaw i₀).aemeasurable]
    exact hInt
  have hMean_pos : 0 < ∫ x, x ∂μ := mean_pos_of_gmd_ne_zero hμ_nn hInt_μ hNondeg
  have hMean_eq : (∫ ω, X i₀ ω ∂ℙ) = ∫ x, x ∂μ := by
    simpa [Function.comp_def] using (hLaw i₀).integral_comp aestronglyMeasurable_id
  have hpull : (∫ lam in Set.Ioi (0 : ℝ), giniTiltRatio μ lam * laplaceTransform μ lam ^ n) =
      (gmd μ)⁻¹ * ∫ lam in Set.Ioi (0 : ℝ), gmd (expTilt μ lam) * laplaceTransform μ lam ^ n := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [giniTiltRatio_def]; ring
  rw [expectation_sampleGini hn r hIndep hLaw hNonneg, add_div]
  congr 1
  dsimp only [i₀] at hMean_eq ⊢
  rw [popGini_def, hMean_eq, hpull]
  field_simp [hMean_pos.ne', hNondeg]

/-! ### Overlap Moments $\xi_0, \xi_1, \xi_2$ and Square Expansion -/

/-- The four-sample overlap moment
$\xi_0(\mu) = \mathbb{E}[|X_1 - X_2|\,|X_3 - X_4|]$ under $\mu^{\otimes 4}$. -/
noncomputable def giniXi0 (μ : Measure ℝ) : ℝ :=
  ∫ z : Fin 4 → ℝ, |z 0 - z 1| * |z 2 - z 3| ∂Measure.pi (fun _ : Fin 4 ↦ μ)

/-- Definitional unfolding equation for `giniXi0`. -/
theorem giniXi0_def (μ : Measure ℝ) :
    giniXi0 μ = ∫ z : Fin 4 → ℝ, |z 0 - z 1| * |z 2 - z 3| ∂Measure.pi (fun _ : Fin 4 ↦ μ) := by
  rfl

/-- The three-sample overlap moment
$\xi_1(\mu) = \mathbb{E}[|X_1 - X_2|\,|X_1 - X_3|]$ under $\mu^{\otimes 3}$. -/
noncomputable def giniXi1 (μ : Measure ℝ) : ℝ :=
  ∫ z : Fin 3 → ℝ, |z 0 - z 1| * |z 0 - z 2| ∂Measure.pi (fun _ : Fin 3 ↦ μ)

/-- Definitional unfolding equation for `giniXi1`. -/
theorem giniXi1_def (μ : Measure ℝ) :
    giniXi1 μ = ∫ z : Fin 3 → ℝ, |z 0 - z 1| * |z 0 - z 2| ∂Measure.pi (fun _ : Fin 3 ↦ μ) := by
  rfl

/-- The two-sample overlap moment
$\xi_2(\mu) = \mathbb{E}[|X_1 - X_2|^2]$ under $\mu^{\otimes 2}$. -/
noncomputable def giniXi2 (μ : Measure ℝ) : ℝ :=
  ∫ z : Fin 2 → ℝ, |z 0 - z 1| * |z 0 - z 1| ∂Measure.pi (fun _ : Fin 2 ↦ μ)

/-- Definitional unfolding equation for `giniXi2`. -/
theorem giniXi2_def (μ : Measure ℝ) :
    giniXi2 μ = ∫ z : Fin 2 → ℝ, |z 0 - z 1| * |z 0 - z 1| ∂Measure.pi (fun _ : Fin 2 ↦ μ) := by
  rfl

/-- $\xi_0(\mu) \ge 0$ for every measure $\mu$. -/
theorem giniXi0_nonneg (μ : Measure ℝ) : 0 ≤ giniXi0 μ := by
  rw [giniXi0_def]
  exact integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)

/-- $\xi_1(\mu) \ge 0$ for every measure $\mu$. -/
theorem giniXi1_nonneg (μ : Measure ℝ) : 0 ≤ giniXi1 μ := by
  rw [giniXi1_def]
  exact integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)

/-- $\xi_2(\mu) \ge 0$ for every measure $\mu$. -/
theorem giniXi2_nonneg (μ : Measure ℝ) : 0 ≤ giniXi2 μ := by
  rw [giniXi2_def]
  exact integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Scaling a probability measure $\mu$ by $c \ge 0$ scales $\xi_0(\mu)$ by $c^2$. -/
theorem giniXi0_map_const_mul {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c) :
    giniXi0 (μ.map (c * ·)) = c ^ 2 * giniXi0 μ := by
  have hm : Measurable (c * · : ℝ → ℝ) := measurable_const_mul c
  have hlaw : ProbabilityTheory.HasLaw (c * ·) (μ.map (c * ·)) μ := ⟨hm.aemeasurable, rfl⟩
  let _ : IsProbabilityMeasure (μ.map (c * ·)) := hlaw.isProbabilityMeasure_iff.mp ‹_›
  have hpi : Measure.pi (fun _ : Fin 4 ↦ μ.map (c * ·)) =
      (Measure.pi fun _ : Fin 4 ↦ μ).map (fun x i ↦ c * x i) :=
    (Measure.pi_map_pi (f := fun (_ : Fin 4) (x : ℝ) ↦ c * x) fun _ ↦ hm.aemeasurable).symm
  have hcomp_meas : Measurable (fun (x : Fin 4 → ℝ) (i : Fin 4) ↦ c * x i) :=
    measurable_pi_iff.mpr fun i ↦ hm.comp (measurable_pi_apply i)
  rw [giniXi0_def, hpi, integral_map hcomp_meas.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), giniXi0_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [← mul_sub, abs_mul, abs_of_nonneg hc]
  ring

/-- Scaling a probability measure $\mu$ by $c \ge 0$ scales $\xi_1(\mu)$ by $c^2$. -/
theorem giniXi1_map_const_mul {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c) :
    giniXi1 (μ.map (c * ·)) = c ^ 2 * giniXi1 μ := by
  have hm : Measurable (c * · : ℝ → ℝ) := measurable_const_mul c
  have hlaw : ProbabilityTheory.HasLaw (c * ·) (μ.map (c * ·)) μ := ⟨hm.aemeasurable, rfl⟩
  let _ : IsProbabilityMeasure (μ.map (c * ·)) := hlaw.isProbabilityMeasure_iff.mp ‹_›
  have hpi : Measure.pi (fun _ : Fin 3 ↦ μ.map (c * ·)) =
      (Measure.pi fun _ : Fin 3 ↦ μ).map (fun x i ↦ c * x i) :=
    (Measure.pi_map_pi (f := fun (_ : Fin 3) (x : ℝ) ↦ c * x) fun _ ↦ hm.aemeasurable).symm
  have hcomp_meas : Measurable (fun (x : Fin 3 → ℝ) (i : Fin 3) ↦ c * x i) :=
    measurable_pi_iff.mpr fun i ↦ hm.comp (measurable_pi_apply i)
  rw [giniXi1_def, hpi, integral_map hcomp_meas.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), giniXi1_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [← mul_sub, abs_mul, abs_of_nonneg hc]
  ring

/-- Scaling a probability measure $\mu$ by $c \ge 0$ scales $\xi_2(\mu)$ by $c^2$. -/
theorem giniXi2_map_const_mul {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c) :
    giniXi2 (μ.map (c * ·)) = c ^ 2 * giniXi2 μ := by
  have hm : Measurable (c * · : ℝ → ℝ) := measurable_const_mul c
  have hlaw : ProbabilityTheory.HasLaw (c * ·) (μ.map (c * ·)) μ := ⟨hm.aemeasurable, rfl⟩
  let _ : IsProbabilityMeasure (μ.map (c * ·)) := hlaw.isProbabilityMeasure_iff.mp ‹_›
  have hpi : Measure.pi (fun _ : Fin 2 ↦ μ.map (c * ·)) =
      (Measure.pi fun _ : Fin 2 ↦ μ).map (fun x i ↦ c * x i) :=
    (Measure.pi_map_pi (f := fun (_ : Fin 2) (x : ℝ) ↦ c * x) fun _ ↦ hm.aemeasurable).symm
  have hcomp_meas : Measurable (fun (x : Fin 2 → ℝ) (i : Fin 2) ↦ c * x i) :=
    measurable_pi_iff.mpr fun i ↦ hm.comp (measurable_pi_apply i)
  rw [giniXi2_def, hpi, integral_map hcomp_meas.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), giniXi2_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [← mul_sub, abs_mul, abs_of_nonneg hc]
  ring

/-- For any probability measure $\mu$, $\xi_0(\mu) = \mathrm{GMD}(\mu)^2$. -/
theorem giniXi0_eq_gmd_sq {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    giniXi0 μ = gmd μ ^ 2 := by
  let e : (Fin 4 → ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ↦ ℝ) (Equiv.swap (1 : Fin 4) 2)).trans
      TauCeti.finFourArrowPairPair
  have mp0 : MeasurePreserving (TauCeti.finFourArrowPairPair (β := ℝ))
      (Measure.pi fun _ : Fin 4 ↦ μ) ((μ.prod μ).prod (μ.prod μ)) :=
    TauCeti.measurePreserving_finFourArrowPairPair μ
  have mp1 : MeasurePreserving e (Measure.pi fun _ : Fin 4 ↦ μ) ((μ.prod μ).prod (μ.prod μ)) :=
    mp0.comp (measurePreserving_piCongrLeft (fun _ : Fin 4 ↦ μ) (Equiv.swap (1 : Fin 4) 2))
  have hm_f : AEStronglyMeasurable
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ |q.1.1 - q.1.2| * |q.2.1 - q.2.2|)
      ((μ.prod μ).prod (μ.prod μ)) :=
    (Continuous.measurable (by fun_prop)).aestronglyMeasurable
  have heq : (fun z : Fin 4 → ℝ ↦ |z 0 - z 1| * |z 2 - z 3|) =
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ |q.1.1 - q.1.2| * |q.2.1 - q.2.2|) ∘ e := by
    ext z
    simp only [Function.comp_apply, e, MeasurableEquiv.trans_apply,
      TauCeti.finFourArrowPairPair_apply, MeasurableEquiv.coe_piCongrLeft]
    rfl
  rw [giniXi0_def, heq]
  change (∫ z, ((fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ |q.1.1 - q.1.2| * |q.2.1 - q.2.2|) ∘ e) z
      ∂Measure.pi fun _ : Fin 4 ↦ μ) = _
  rw [mp1.hasLaw.integral_comp hm_f,
    integral_prod_mul (L := ℝ) (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (fun p : ℝ × ℝ ↦ |p.1 - p.2|),
    ← gmd_eq_integral_abs_sub_prod, sq]

/-- For a square-integrable probability measure $\mu$, $\xi_2(\mu) = 2\,\mathrm{Var}_\mu(X)$. -/
theorem giniXi2_eq_two_mul_variance {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hL2 : MemLp id 2 μ) :
    giniXi2 μ = 2 * ProbabilityTheory.variance id μ := by
  have mp2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ))
      (Measure.pi fun _ : Fin 2 ↦ μ) (μ.prod μ) :=
    measurePreserving_finTwoArrow μ
  have hm_f : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) (μ.prod μ) :=
    (Continuous.measurable (by fun_prop)).aestronglyMeasurable
  have heq : (fun z : Fin 2 → ℝ ↦ |z 0 - z 1| * |z 0 - z 1|) =
      (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) ∘ MeasurableEquiv.finTwoArrow := by
    ext z
    simp [← sq, sq_abs]
  rw [giniXi2_def, heq]
  change (∫ x, ((fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) ∘ MeasurableEquiv.finTwoArrow) x
      ∂Measure.pi fun _ : Fin 2 ↦ μ) = _
  rw [mp2.hasLaw.integral_comp hm_f]
  have hSq : Integrable (fun u : ℝ ↦ u ^ 2) μ := hL2.integrable_sq
  have hId : Integrable id μ := hL2.integrable one_le_two
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (μ.prod μ) := hSq.comp_fst μ
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (μ.prod μ) := hSq.comp_snd μ
  have h12 : Integrable (fun p : ℝ × ℝ ↦ 2 * (p.1 * p.2)) (μ.prod μ) :=
    (hId.mul_prod hId).const_mul 2
  have hcongr : (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) =
      fun p : ℝ × ℝ ↦ (p.1 ^ 2 - 2 * (p.1 * p.2)) + p.2 ^ 2 := by ext p; ring
  have hi1 : (∫ p : ℝ × ℝ, p.1 ^ 2 ∂μ.prod μ) = ∫ u, u ^ 2 ∂μ :=
    measurePreserving_fst.hasLaw.integral_comp hSq.aestronglyMeasurable
  have hi2 : (∫ p : ℝ × ℝ, p.2 ^ 2 ∂μ.prod μ) = ∫ u, u ^ 2 ∂μ :=
    measurePreserving_snd.hasLaw.integral_comp hSq.aestronglyMeasurable
  rw [hcongr,
    integral_add (f := fun p : ℝ × ℝ ↦ p.1 ^ 2 - 2 * (p.1 * p.2))
      (g := fun p : ℝ × ℝ ↦ p.2 ^ 2) (h1.sub h12) h2,
    integral_sub (f := fun p : ℝ × ℝ ↦ p.1 ^ 2)
      (g := fun p : ℝ × ℝ ↦ 2 * (p.1 * p.2)) h1 h12,
    integral_const_mul, hi1, hi2,
    integral_prod_mul (L := ℝ) (fun x : ℝ ↦ x) (fun x : ℝ ↦ x),
    ProbabilityTheory.variance_eq_sub hL2]
  simp only [Pi.pow_apply, id_eq]; ring

/-- Integrability of $(x_1, x_2, x_3) \mapsto |x_1 - x_2| |x_1 - x_3|$ under $\mu^{\otimes 3}$ when
$X \in L^2(\mu)$. -/
private theorem integrable_abs_sub_mul_abs_sub_prod {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hL2 : MemLp id 2 μ) :
    Integrable (fun p : ℝ × ℝ × ℝ ↦ |p.1 - p.2.1| * |p.1 - p.2.2|) (μ.prod (μ.prod μ)) := by
  have hSq : Integrable (fun x : ℝ ↦ x ^ 2) μ := hL2.integrable_sq
  have h_abs_sq : ∀ a b : ℝ, |a - b| ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b ↦ by
    rw [sq_abs]
    nlinarith [sq_nonneg (a + b)]
  have hBound : ∀ p : ℝ × ℝ × ℝ,
      ‖|p.1 - p.2.1| * |p.1 - p.2.2|‖ ≤ 2 * p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := fun p ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    have h1 := two_mul_le_add_sq |p.1 - p.2.1| |p.1 - p.2.2|
    have h2 := h_abs_sq p.1 p.2.1
    have h3 := h_abs_sq p.1 p.2.2
    linarith
  have h1 : Integrable (fun p : ℝ × ℝ × ℝ ↦ 2 * p.1 ^ 2) (μ.prod (μ.prod μ)) :=
    (hSq.comp_fst (μ.prod μ)).const_mul 2
  have h2 : Integrable (fun p : ℝ × ℝ × ℝ ↦ p.2.1 ^ 2) (μ.prod (μ.prod μ)) :=
    (hSq.comp_fst μ).comp_snd μ
  have h3 : Integrable (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ 2) (μ.prod (μ.prod μ)) :=
    (hSq.comp_snd μ).comp_snd μ
  refine ((h1.add h2).add h3).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ hBound)

/-- For a square-integrable probability measure $\mu$, $\xi_0(\mu) \le \xi_1(\mu)$. -/
theorem giniXi0_le_giniXi1 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hL2 : MemLp id 2 μ) :
    giniXi0 μ ≤ giniXi1 μ := by
  let g : ℝ → ℝ := fun x ↦ ∫ y, |x - y| ∂μ
  have hInt3 : Integrable (fun p : ℝ × ℝ × ℝ ↦ |p.1 - p.2.1| * |p.1 - p.2.2|)
      (μ.prod (μ.prod μ)) := integrable_abs_sub_mul_abs_sub_prod hL2
  have hxi1_eq : giniXi1 μ = ∫ x, g x ^ 2 ∂μ := by
    have mp3 := TauCeti.measurePreserving_finThreeArrow μ
    have heq : (fun z : Fin 3 → ℝ ↦ |z 0 - z 1| * |z 0 - z 2|) =
        (fun p : ℝ × ℝ × ℝ ↦ |p.1 - p.2.1| * |p.1 - p.2.2|) ∘ TauCeti.finThreeArrow := by
      ext z; simp
    rw [giniXi1_def, heq]
    change (∫ z, ((fun p : ℝ × ℝ × ℝ ↦ |p.1 - p.2.1| * |p.1 - p.2.2|) ∘
      TauCeti.finThreeArrow) z ∂Measure.pi fun _ : Fin 3 ↦ μ) = _
    rw [mp3.hasLaw.integral_comp hInt3.aestronglyMeasurable, integral_prod _ hInt3]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change ∫ y : ℝ × ℝ, |x - y.1| * |x - y.2| ∂μ.prod μ = g x ^ 2
    rw [integral_prod_mul (L := ℝ) (fun y : ℝ ↦ |x - y|) (fun y : ℝ ↦ |x - y|), ← sq]
  have hIntProd : Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2|) (μ.prod μ) :=
    integrable_abs_sub_prod (hL2.integrable one_le_two)
  have hg_int : Integrable g μ := hIntProd.integral_prod_left
  have hgmd_eq : gmd μ = ∫ x, g x ∂μ := by
    rw [gmd_eq_integral_abs_sub_prod, integral_prod _ hIntProd]
  have hg_sq_int : Integrable (fun x ↦ g x ^ 2) μ := by
    have hinner := hInt3.integral_prod_left
    refine hinner.congr (ae_of_all _ fun x ↦ ?_)
    change ∫ y : ℝ × ℝ, |x - y.1| * |x - y.2| ∂μ.prod μ = g x ^ 2
    rw [integral_prod_mul (L := ℝ) (fun y : ℝ ↦ |x - y|) (fun y : ℝ ↦ |x - y|), ← sq]
  have hg_L2 : MemLp g 2 μ :=
    (memLp_two_iff_integrable_sq hg_int.aestronglyMeasurable).mpr hg_sq_int
  have hvar : 0 ≤ ProbabilityTheory.variance g μ := ProbabilityTheory.variance_nonneg g μ
  rw [ProbabilityTheory.variance_eq_sub hg_L2] at hvar
  simp only [Pi.pow_apply] at hvar
  rw [giniXi0_eq_gmd_sq, hgmd_eq, hxi1_eq]
  linarith

/-- For a square-integrable probability measure $\mu$ with non-zero variance,
$0 < \xi_2(\mu)$. -/
theorem giniXi2_pos_of_variance_ne_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hL2 : MemLp id 2 μ) (hVar : ProbabilityTheory.variance id μ ≠ 0) :
    0 < giniXi2 μ := by
  rw [giniXi2_eq_two_mul_variance hL2]
  exact mul_pos zero_lt_two (lt_of_le_of_ne (ProbabilityTheory.variance_nonneg id μ) hVar.symm)

/-- For a square-integrable probability measure $\mu$ with non-zero variance,
$0 < \xi_0(\mu)$. -/
theorem giniXi0_pos_of_variance_ne_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hL2 : MemLp id 2 μ) (hVar : ProbabilityTheory.variance id μ ≠ 0) :
    0 < giniXi0 μ := by
  rw [giniXi0_eq_gmd_sq]
  refine sq_pos_of_ne_zero fun hGmd0 ↦ ?_
  have hInt : Integrable id μ := hL2.integrable one_le_two
  have hIntProd : Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2|) (μ.prod μ) :=
    integrable_abs_sub_prod hInt
  rw [gmd_eq_integral_abs_sub_prod] at hGmd0
  have hae0 : (fun z : ℝ × ℝ ↦ |z.1 - z.2|) =ᵐ[μ.prod μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hIntProd).mp hGmd0
  have hae_x : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, x = y := by
    filter_upwards [Measure.ae_ae_of_ae_prod hae0] with x hx
    filter_upwards [hx] with y hy
    exact sub_eq_zero.mp (abs_eq_zero.mp hy)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ᵐ y ∂μ, y = c := by
    obtain ⟨x, hx⟩ := hae_x.exists
    exact ⟨x, hx.mono fun y hy ↦ hy.symm⟩
  have hc' : (id : ℝ → ℝ) =ᵐ[μ] fun _ ↦ c := hc
  have hvar0 : ProbabilityTheory.variance id μ = 0 := by
    rw [ProbabilityTheory.variance_congr hc',
      ProbabilityTheory.variance_eq_integral aemeasurable_const]
    simp
  exact hVar hvar0

/-- For a square-integrable probability measure $\mu$ with non-zero variance,
$0 < \xi_1(\mu)$. -/
theorem giniXi1_pos_of_variance_ne_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hL2 : MemLp id 2 μ) (hVar : ProbabilityTheory.variance id μ ≠ 0) :
    0 < giniXi1 μ :=
  lt_of_lt_of_le (giniXi0_pos_of_variance_ne_zero hL2 hVar) (giniXi0_le_giniXi1 hL2)


end Papers.arxiv_2509_14428
