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

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2509_14428.MainTheorem

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Tilted

/-!
# Moments and Finite-Sample Bias of the Sample Squared Coefficient of Variation

This file formalizes the population and sample squared coefficient of variation (SCV), their
exact finite-sample expectation and relative-expectation integral representations via exponential
tilting, and the closed-form Gamma specialization from Haolin Zou, Heyuan Yao, and
Victor H. de la Peña, *A Scalable Formula for the Moments of a Family of Self-Normalized
Statistics* (`arXiv:2509.14428v1`), in Lean with standard axioms.

For a probability distribution $\mu$ on $[0, \infty)$ with finite non-zero variance, the population
squared coefficient of variation is $c_V^2(\mu) = \mathrm{Var}_\mu(X) / (\mathbb{E}_\mu[X])^2$. For
observations $\mathbf{X} = (X_1, \dots, X_n)$ ($n \ge 2$) with sample mean $\bar{X}_n$, sample sum
$S_n = n \bar{X}_n$, and sample variance
$$\hat{\sigma}^2(\mathbf{X}) = \frac{1}{n - 1} \sum_{i=1}^n (X_i - \bar{X}_n)^2
  = \frac{1}{n(n - 1)} \sum_{1 \le i < j \le n} (X_i - X_j)^2,$$
the sample squared coefficient of variation $\widehat{c_V}^2(\mathbf{X})$ equals
$\hat{\sigma}^2(\mathbf{X}) / \bar{X}_n^2 = \frac{n}{n - 1} \sum_{i < j} (X_i - X_j)^2 / S_n^2$
away from $\mathbf{X} = \mathbf{0}$, and takes a boundary constant $r \in \mathbb{R}$ when
$\mathbf{X} = \mathbf{0}$. Specializing the general self-normalized moment representation with
exponent $\alpha = 2$ yields one-dimensional Laplace-tilted integral formulae for
$\mathbb{E}[\widehat{c_V}^2(\mathbf{X})]$ and the relative expectation
$R_V = \mathbb{E}[\widehat{c_V}^2(\mathbf{X})] / c_V^2$, which evaluate in closed form for
$\mathrm{Gamma}(\alpha, \beta)$ laws to $\mathbb{E}[\widehat{c_V}^2] = n / (\alpha n + 1)$ and
$R_V = \alpha n / (\alpha n + 1) < 1$.

## Main declarations

* `Papers.arxiv_2509_14428.popSCV`: the population squared coefficient of variation
  $c_V^2(\mu) = \mathrm{Var}_\mu(X) / (\mathbb{E}_\mu[X])^2$, with scale invariance
  (`popSCV_map_const_mul`) and strict positivity under non-zero variance
  (`mean_pos_of_variance_ne_zero`, `popSCV_pos_of_variance_ne_zero`).
* `Papers.arxiv_2509_14428.sampleVariance` (abbreviating
  `ProbabilityTheory.unbiasedSampleVariance` from
  `PaperLib.Probability.Concentration.EmpiricalBernstein`),
  `Papers.arxiv_2509_14428.scvNumerator`, and `Papers.arxiv_2509_14428.sampleSCV`: the sample
  variance $\hat{\sigma}^2$, its pairwise sum-of-squares identity (`sampleVariance_eq_sum_lt_sq`),
  the scaled numerator $T(\mathbf{x})$, product-measure expectation (`integral_scvNumerator_pi`),
  the sample SCV $\widehat{c_V}^2$, equivalence with $\hat{\sigma}^2 / \bar{X}_n^2$
  (`sampleSCV_eq_sampleVariance_div_sampleMean_sq`), uniform bound (`abs_sampleSCV_le`), and
  moment-free integrability (`integrable_sampleSCV`).
* `Papers.arxiv_2509_14428.scvTiltRatio`, `Papers.arxiv_2509_14428.expectation_sampleSCV`,
  `Papers.arxiv_2509_14428.expectation_sampleSCV_div_popSCV`, and
  `Papers.arxiv_2509_14428.expectation_sampleSCV_div_popSCV_ratio_form`: the tilted variance
  ratio $g(\lambda) = \mathrm{Var}_{\mu^{(\lambda)}}(X_1) / \mathrm{Var}_\mu(X_1)$ and the exact
  one-dimensional integral representations for $\mathbb{E}[\widehat{c_V}^2]$ and $R_V$.
* `Papers.arxiv_2509_14428.popSCV_gammaMeasure`,
  `Papers.arxiv_2509_14428.expectation_sampleSCV_gammaMeasure`, and
  `Papers.arxiv_2509_14428.expectation_sampleSCV_div_popSCV_gammaMeasure`: closed-form evaluation
  under i.i.d. $\mathrm{Gamma}(\alpha, \beta)$ observations, establishing strict downward
  finite-sample bias (`expectation_sampleSCV_div_popSCV_gammaMeasure_lt_one`,
  `expectation_sampleSCV_gammaMeasure_lt_popSCV`, `integral_sampleSCV_pi_gammaMeasure`).

## Source correspondence

* Example 2 (Section 2.1, sample squared coefficient of variation): `scvNumerator`, `sampleSCV`,
  `sampleSCV_of_ne_zero`.
* `\label{equ: hat_sigma^2}` (Section 2.3): `sampleVariance`, `sampleVariance_eq_sum_lt_sq`.
* `\label{equ: hat c_V^2}` (Section 2.3): `sampleSCV`,
  `sampleSCV_eq_sampleVariance_div_sampleMean_sq`.
* `\label{thm: E(SCV)}` and `\label{equ: E_widehat_c_V^2)}` (Section 2.3, Theorem 4(i)):
  `expectation_sampleSCV`, `integrableOn_lam_mul_variance_expTilt_mul_laplaceTransform_pow`.
* `\label{equ: hatR_V}` (Section 2.3, Theorem 4(i)): `expectation_sampleSCV_div_popSCV`.
* `\label{equ: simplified hatR_V}` (Section 2.3, Theorem 4(ii)): `scvTiltRatio`,
  `expectation_sampleSCV_div_popSCV_ratio_form`.
* `\label{step: will be used in SCV}` (Section 3.2): `expectation_sampleSCV_gammaMeasure`,
  `expectation_sampleSCV_div_popSCV_gammaMeasure`,
  `expectation_sampleSCV_div_popSCV_gammaMeasure_lt_one`, `integral_sampleSCV_pi_gammaMeasure`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_14428

/-! ### Population squared coefficient of variation -/

/-- The population squared coefficient of variation
$c_V^2(\mu) = \mathrm{Var}_\mu(X) / (\int x\,d\mu(x))^2$ of a real measure $\mu$. -/
noncomputable def popSCV (μ : Measure ℝ) : ℝ :=
  ProbabilityTheory.variance id μ / (∫ x, x ∂μ) ^ 2

/-- Definitional unfolding equation for `popSCV`. -/
theorem popSCV_def (μ : Measure ℝ) :
    popSCV μ = ProbabilityTheory.variance id μ / (∫ x, x ∂μ) ^ 2 := by rfl

/-- The population squared coefficient of variation of the zero measure vanishes. -/
@[simp, grind =]
theorem popSCV_zero_measure : popSCV (0 : Measure ℝ) = 0 := by simp [popSCV_def]

/-- The population squared coefficient of variation is always non-negative. -/
theorem popSCV_nonneg (μ : Measure ℝ) : 0 ≤ popSCV μ := by
  rw [popSCV_def]; exact div_nonneg (ProbabilityTheory.variance_nonneg id μ) (sq_nonneg _)

/-- If a random variable $X$ has law $\mu$ under $\mathbb{P}$, its variance-to-squared-mean ratio
equals `popSCV μ`. -/
theorem popSCV_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ} (hX : ProbabilityTheory.HasLaw X μ ℙ) :
    ProbabilityTheory.variance X ℙ / (∫ ω, X ω ∂ℙ) ^ 2 = popSCV μ := by
  have hmean : (∫ ω, X ω ∂ℙ) = ∫ x, x ∂μ := by
    simpa [Function.comp_def] using hX.integral_comp aestronglyMeasurable_id
  rw [popSCV_def, ← hmean, ← hX.map_eq, ProbabilityTheory.variance_id_map hX.aemeasurable]

/-- Positive scalar rescaling of a square-integrable probability law leaves `popSCV` unchanged. -/
theorem popSCV_map_const_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hL2 : MemLp id 2 μ) {c : ℝ} (hc : 0 < c) :
    popSCV (μ.map (c * ·)) = popSCV μ := by
  have hm : Measurable (c * · : ℝ → ℝ) := measurable_const_mul c
  have hLaw_c : ProbabilityTheory.HasLaw (c * · : ℝ → ℝ) (μ.map (c * ·)) μ :=
    ⟨hm.aemeasurable, rfl⟩
  let _ : IsProbabilityMeasure (μ.map (c * ·)) := hLaw_c.isProbabilityMeasure_iff.mp ‹_›
  have hL2_map : MemLp id 2 (μ.map (c * ·)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).mpr (hL2.const_mul c)
  have hmean_map : (∫ y, y ∂μ.map (c * ·)) = c * ∫ x, x ∂μ :=
    (hLaw_c.integral_comp aestronglyMeasurable_id).symm.trans (integral_const_mul c id)
  have hsq_map : (∫ y, y ^ 2 ∂μ.map (c * ·)) = c ^ 2 * ∫ x, x ^ 2 ∂μ := by
    rw [integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    simp only [mul_pow, integral_const_mul]
  rw [popSCV_def, popSCV_def, ProbabilityTheory.variance_eq_sub hL2_map,
    ProbabilityTheory.variance_eq_sub hL2]
  simp only [Pi.pow_apply, id_eq]; rw [hsq_map, hmean_map]
  calc
    (c ^ 2 * ∫ x, x ^ 2 ∂μ - (c * ∫ x, x ∂μ) ^ 2) / (c * ∫ x, x ∂μ) ^ 2 =
        c ^ 2 * (∫ x, x ^ 2 ∂μ - (∫ x, x ∂μ) ^ 2) / (c ^ 2 * (∫ x, x ∂μ) ^ 2) := by ring
    _ = (∫ x, x ^ 2 ∂μ - (∫ x, x ∂μ) ^ 2) / (∫ x, x ∂μ) ^ 2 :=
        mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')

/-- A square-integrable non-negative probability law with non-zero variance has strictly positive
mean. -/
theorem mean_pos_of_variance_ne_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hL2 : MemLp id 2 μ) (hVar : ProbabilityTheory.variance id μ ≠ 0) :
    0 < ∫ x, x ∂μ := by
  have hInt : Integrable id μ := hL2.integrable one_le_two
  rcases (integral_nonneg_of_ae hμ).eq_or_lt with h0 | hpos
  · have hae0 : id =ᵐ[μ] (0 : ℝ → ℝ) := (integral_eq_zero_iff_of_nonneg_ae hμ hInt).mp h0.symm
    exact absurd ((ProbabilityTheory.variance_congr hae0).trans (ProbabilityTheory.variance_zero μ))
      hVar
  · exact hpos

/-- A square-integrable non-negative probability law with non-zero variance has strictly positive
population squared coefficient of variation. -/
theorem popSCV_pos_of_variance_ne_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hL2 : MemLp id 2 μ) (hVar : ProbabilityTheory.variance id μ ≠ 0) :
    0 < popSCV μ := by
  rw [popSCV_def]
  exact div_pos (lt_of_le_of_ne (ProbabilityTheory.variance_nonneg id μ) hVar.symm)
    (sq_pos_of_pos (mean_pos_of_variance_ne_zero hμ hL2 hVar))

/-! ### Sample variance, SCV numerator, and sample SCV -/

/-- Unbiased sample variance $\hat{\sigma}^2(\mathbf{x}) = (n - 1)^{-1} \sum_{i=1}^n
(x_i - \bar{x}_n)^2$ of an $n$-tuple of real observations, abbreviating
`ProbabilityTheory.unbiasedSampleVariance`. -/
noncomputable abbrev sampleVariance {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ProbabilityTheory.unbiasedSampleVariance x

/-- Definitional unfolding equation for `sampleVariance`. -/
theorem sampleVariance_def {n : ℕ} (x : Fin n → ℝ) :
    sampleVariance x = ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, (x i - sampleMean x) ^ 2 := by
  rw [sampleVariance, ProbabilityTheory.unbiasedSampleVariance_def, Fintype.card_fin,
    div_eq_inv_mul]

/-- The sample variance of the zero tuple vanishes. -/
@[simp, grind =]
theorem sampleVariance_zero {n : ℕ} : sampleVariance (0 : Fin n → ℝ) = 0 := by
  simp [sampleVariance_def]

/-- The sample variance is measurable on $\mathbb{R}^n$. -/
@[fun_prop]
theorem measurable_sampleVariance {n : ℕ} : Measurable (sampleVariance (n := n)) :=
  ProbabilityTheory.measurable_unbiasedSampleVariance

/-- For $n \ge 2$, the sample variance is non-negative. -/
theorem sampleVariance_nonneg {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) : 0 ≤ sampleVariance x := by
  have hn1 : 0 ≤ (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
  rw [sampleVariance_def]
  exact mul_nonneg (inv_nonneg.mpr hn1) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Scaling every observation by $c$ scales `sampleVariance` by $c^2$. -/
theorem sampleVariance_const_mul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    sampleVariance (fun i ↦ c * x i) = c ^ 2 * sampleVariance x :=
  ProbabilityTheory.unbiasedSampleVariance_const_mul c x

/-- Algebraic identity expressing the strictly upper-triangular sum of squared pairwise differences
in terms of the sum of squares and squared sample sum. -/
private theorem sum_lt_sq_eq {n : ℕ} (x : Fin n → ℝ) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (x p.1 - x p.2) ^ 2) =
      (n : ℝ) * (∑ i : Fin n, x i ^ 2) - sampleSum x ^ 2 := by
  let L := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let G := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
  have hdisj : Disjoint L G := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hswap : (∑ p ∈ G, (x p.1 - x p.2) ^ 2) = ∑ p ∈ L, (x p.1 - x p.2) ^ 2 :=
    Finset.sum_bij (fun p _ ↦ p.swap) (fun _ hp ↦ by simpa [L, G] using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by simpa [L, G] using hp, Prod.swap_swap p⟩)
      (fun _ _ ↦ by simp only [Prod.fst_swap, Prod.snd_swap]; ring)
  have hfull_split : (∑ p : Fin n × Fin n, (x p.1 - x p.2) ^ 2) =
      2 * ∑ p ∈ L, (x p.1 - x p.2) ^ 2 := by
    have hsub : (∑ p ∈ L ∪ G, (x p.1 - x p.2) ^ 2) =
        ∑ p : Fin n × Fin n, (x p.1 - x p.2) ^ 2 := by
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
      simp only [L, G, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or, not_lt] at hp
      rw [le_antisymm hp.2 hp.1, sub_self, sq, zero_mul]
    rw [← hsub, Finset.sum_union hdisj, hswap, two_mul]
  have hfull_expand : (∑ p : Fin n × Fin n, (x p.1 - x p.2) ^ 2) =
      2 * ((n : ℝ) * (∑ i : Fin n, x i ^ 2) - sampleSum x ^ 2) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin n, (∑ j : Fin n, (x i - x j) ^ 2) =
        (n : ℝ) * x i ^ 2 - 2 * x i * sampleSum x + ∑ j : Fin n, x j ^ 2 := fun i ↦ by
      simp_rw [show ∀ j : Fin n, (x i - x j) ^ 2 = x i ^ 2 - 2 * x i * x j + x j ^ 2
        from fun _ ↦ by ring]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← sampleSum_def]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmid : (∑ i : Fin n, 2 * x i * sampleSum x) = 2 * sampleSum x ^ 2 := by
      simp_rw [show ∀ i : Fin n, 2 * x i * sampleSum x = (2 * sampleSum x) * x i
        from fun _ ↦ by ring]
      rw [← Finset.mul_sum, ← sampleSum_def]; ring
    rw [hmid]; ring
  change (∑ p ∈ L, (x p.1 - x p.2) ^ 2) = _
  linarith

/-- Pairwise sum-of-squares representation of the sample variance: for $n \ge 2$,
$\hat{\sigma}^2(\mathbf{x}) = (n(n - 1))^{-1} \sum_{1 \le i < j \le n} (x_i - x_j)^2$. -/
theorem sampleVariance_eq_sum_lt_sq {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    sampleVariance x =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (x p.1 - x p.2) ^ 2 := by
  have hn0 : n ≠ 0 := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
  have hdev : (n : ℝ) * (∑ i : Fin n, (x i - sampleMean x) ^ 2) =
      (n : ℝ) * (∑ i : Fin n, x i ^ 2) - sampleSum x ^ 2 := by
    simp_rw [show ∀ i : Fin n, (x i - sampleMean x) ^ 2 =
        x i ^ 2 - 2 * sampleMean x * x i + sampleMean x ^ 2 from fun _ ↦ by ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sampleSum_def x,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hns : (n : ℝ) * sampleMean x = sampleSum x := mul_sampleMean_eq_sampleSum hn0 x
    calc
      (n : ℝ) * ((∑ i, x i ^ 2) - 2 * sampleMean x * sampleSum x + (n : ℝ) * sampleMean x ^ 2) =
          (n : ℝ) * (∑ i, x i ^ 2) - 2 * ((n : ℝ) * sampleMean x) * sampleSum x +
            ((n : ℝ) * sampleMean x) ^ 2 := by ring
      _ = (n : ℝ) * (∑ i, x i ^ 2) - sampleSum x ^ 2 := by rw [hns]; ring
  rw [sum_lt_sq_eq, ← hdev, sampleVariance_def]
  field_simp [hn_ne, hn1_ne]

/-- The scaled pairwise squared-difference numerator
$T(\mathbf{x}) = \frac{n}{n - 1} \sum_{1 \le i < j \le n} (x_i - x_j)^2$ of the sample squared
coefficient of variation. -/
noncomputable def scvNumerator {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ((n : ℝ) / ((n : ℝ) - 1)) *
    ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (x p.1 - x p.2) ^ 2

/-- Definitional unfolding equation for `scvNumerator`. -/
theorem scvNumerator_def {n : ℕ} (x : Fin n → ℝ) :
    scvNumerator x =
      ((n : ℝ) / ((n : ℝ) - 1)) *
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (x p.1 - x p.2) ^ 2 := by rfl

/-- The SCV numerator vanishes at the zero tuple. -/
@[simp, grind =]
theorem scvNumerator_zero {n : ℕ} : scvNumerator (0 : Fin n → ℝ) = 0 := by simp [scvNumerator_def]

/-- The SCV numerator is measurable on $\mathbb{R}^n$. -/
@[fun_prop]
theorem measurable_scvNumerator {n : ℕ} : Measurable (scvNumerator (n := n)) := by
  unfold scvNumerator
  refine measurable_const.mul (Finset.measurable_sum _ fun p _ ↦ ?_)
  exact ((measurable_pi_apply p.1).sub (measurable_pi_apply p.2)).pow_const 2

/-- Scaling every observation by $c$ scales `scvNumerator` by $c^2$. -/
theorem scvNumerator_const_mul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    scvNumerator (fun i ↦ c * x i) = c ^ 2 * scvNumerator x := by
  rw [scvNumerator_def, scvNumerator_def]
  have hsum : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (c * x p.1 - c * x p.2) ^ 2) =
      c ^ 2 * ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (x p.1 - x p.2) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- For $n \ge 2$, `scvNumerator x` equals $n^2$ times `sampleVariance x`. -/
theorem scvNumerator_eq_sq_mul_sampleVariance {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    scvNumerator x = (n : ℝ) ^ 2 * sampleVariance x := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
  rw [scvNumerator_def, sampleVariance_eq_sum_lt_sq hn]
  field_simp [hn_ne, hn1_ne]

/-- For $n \ge 2$, the SCV numerator is non-negative. -/
theorem scvNumerator_nonneg {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) : 0 ≤ scvNumerator x := by
  rw [scvNumerator_eq_sq_mul_sampleVariance hn]
  exact mul_nonneg (sq_nonneg _) (sampleVariance_nonneg hn x)

/-- Sharp upper bound on the SCV numerator for non-negative observations ($n \ge 2$):
$T(\mathbf{x}) \le n S_n(\mathbf{x})^2$, attained at unit coordinate vectors. -/
theorem scvNumerator_le_mul_sampleSum_sq {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) : scvNumerator x ≤ (n : ℝ) * sampleSum x ^ 2 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hsq_le : (∑ i : Fin n, x i ^ 2) ≤ sampleSum x ^ 2 := by
    have hle_sum : ∀ i : Fin n, x i ≤ sampleSum x := fun i ↦ by
      rw [sampleSum_def]; exact Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ i)
    calc
      (∑ i : Fin n, x i ^ 2) ≤ ∑ i : Fin n, x i * sampleSum x :=
        Finset.sum_le_sum fun i _ ↦ by rw [sq]; exact mul_le_mul_of_nonneg_left (hle_sum i) (hx i)
      _ = sampleSum x ^ 2 := by rw [← Finset.sum_mul, ← sampleSum_def, sq]
  have hpair_le :
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (x p.1 - x p.2) ^ 2) ≤
        ((n : ℝ) - 1) * sampleSum x ^ 2 := by
    rw [sum_lt_sq_eq]
    linarith [mul_le_mul_of_nonneg_left hsq_le (by linarith : (0 : ℝ) ≤ n)]
  rw [scvNumerator_def]
  calc
    ((n : ℝ) / ((n : ℝ) - 1)) *
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (x p.1 - x p.2) ^ 2) ≤
        ((n : ℝ) / ((n : ℝ) - 1)) * (((n : ℝ) - 1) * sampleSum x ^ 2) :=
      mul_le_mul_of_nonneg_left hpair_le (div_nonneg (by linarith) hn1_pos.le)
    _ = (n : ℝ) * sampleSum x ^ 2 := by field_simp [hn1_pos.ne']

/-- Twice the cardinality of strictly upper-triangular pairs in $\mathrm{Fin}\,n \times
\mathrm{Fin}\,n$ equals $n(n - 1)$. -/
private theorem two_mul_card_filter_lt (n : ℕ) :
    2 * (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).card = n * (n - 1) := by
  let L := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let G := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
  let D := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)
  have hdisj_LG : Disjoint L G := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hdisj_LGD : Disjoint (L ∪ G) D := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne h2,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne' h2⟩
  have hunion : (L ∪ G) ∪ D = Finset.univ := by
    ext p
    simp only [L, G, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]
  have hcard_LG : G.card = L.card :=
    Finset.card_bij (fun p _ ↦ p.swap) (fun _ hp ↦ by simpa [L, G] using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by simpa [L, G] using hp, Prod.swap_swap p⟩)
  have hcard_D : D.card = n := by
    have hbij : D.card = (Finset.univ : Finset (Fin n)).card :=
      Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ hp₁ _ hp₂ h ↦ by
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext h (hp₁.symm.trans (h.trans hp₂)))
        (fun i _ ↦ ⟨(i, i), by simp [D], rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have h1 := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj_LGD, Finset.card_union_of_disjoint hdisj_LG,
    hcard_LG, hcard_D, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← two_mul] at h1
  change 2 * L.card = n * (n - 1)
  rcases n with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]; nlinarith

/-- Symmetrized variance identity under the product of a square-integrable probability law $\nu$
with itself: $\iint (x - y)^2\,d\nu(x)\,d\nu(y) = 2\,\mathrm{Var}_\nu(X)$. -/
private theorem integral_sub_sq_prod {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hL2 : MemLp id 2 ν) :
    Integrable (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) (ν.prod ν) ∧
      (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂ν.prod ν) = 2 * ProbabilityTheory.variance id ν := by
  have hSq : Integrable (fun u : ℝ ↦ u ^ 2) ν := hL2.integrable_sq
  have hId : Integrable id ν := hL2.integrable one_le_two
  have h1 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) (ν.prod ν) :=
    measurePreserving_fst.integrable_comp_of_integrable hSq
  have h2 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) (ν.prod ν) :=
    measurePreserving_snd.integrable_comp_of_integrable hSq
  have h12 : Integrable (fun z : ℝ × ℝ ↦ 2 * (z.1 * z.2)) (ν.prod ν) :=
    (hId.mul_prod hId).const_mul 2
  have h1_sub : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2 - 2 * (z.1 * z.2)) (ν.prod ν) := h1.sub h12
  have hcongr : (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) =
      fun z : ℝ × ℝ ↦ z.1 ^ 2 - 2 * (z.1 * z.2) + z.2 ^ 2 := by ext z; ring
  have hi1 : (∫ z : ℝ × ℝ, z.1 ^ 2 ∂ν.prod ν) = ∫ u, u ^ 2 ∂ν :=
    measurePreserving_fst.hasLaw.integral_comp hSq.aestronglyMeasurable
  have hi2 : (∫ z : ℝ × ℝ, z.2 ^ 2 ∂ν.prod ν) = ∫ u, u ^ 2 ∂ν :=
    measurePreserving_snd.hasLaw.integral_comp hSq.aestronglyMeasurable
  refine ⟨hcongr ▸ h1_sub.add h2, ?_⟩
  rw [hcongr, integral_add h1_sub h2, integral_sub h1 h12, integral_const_mul, hi1, hi2,
    integral_prod_mul (L := ℝ) (fun x : ℝ ↦ x) (fun x : ℝ ↦ x),
    ProbabilityTheory.variance_eq_sub hL2]
  simp only [Pi.pow_apply, id_eq]; ring

/-- Expectation of `scvNumerator` under an $n$-fold i.i.d. product probability measure ($n \ge 2$)
equals $n^2\,\mathrm{Var}_\nu(X)$. -/
theorem integral_scvNumerator_pi {n : ℕ} (hn : 2 ≤ n) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hL2 : MemLp id 2 ν) :
    ∫ x : Fin n → ℝ, scvNumerator x ∂Measure.pi (fun _ : Fin n ↦ ν) =
      (n : ℝ) ^ 2 * ProbabilityTheory.variance id ν := by
  let L := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  obtain ⟨hIntProd, hValProd⟩ := integral_sub_sq_prod hL2
  have hPairLaw : ∀ p ∈ L, MeasurePreserving (fun x : Fin n → ℝ ↦ (x p.1, x p.2))
      (Measure.pi fun _ : Fin n ↦ ν) (ν.prod ν) := fun p hp ↦ by
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ ν) hp.ne
  have hTermInt : ∀ p ∈ L,
      Integrable (fun x : Fin n → ℝ ↦ (x p.1 - x p.2) ^ 2) (Measure.pi fun _ : Fin n ↦ ν) :=
    fun p hp ↦ (hPairLaw p hp).integrable_comp_of_integrable hIntProd
  have hTermEq : ∀ p ∈ L,
      (∫ x : Fin n → ℝ, (x p.1 - x p.2) ^ 2 ∂Measure.pi (fun _ : Fin n ↦ ν)) =
        2 * ProbabilityTheory.variance id ν := fun p hp ↦
    ((hPairLaw p hp).hasLaw.integral_comp hIntProd.aestronglyMeasurable).trans hValProd
  simp_rw [scvNumerator_def]
  change ∫ x : Fin n → ℝ, ((n : ℝ) / ((n : ℝ) - 1)) * (∑ p ∈ L, (x p.1 - x p.2) ^ 2)
    ∂Measure.pi (fun _ : Fin n ↦ ν) = _
  rw [integral_const_mul, integral_finsetSum L hTermInt, Finset.sum_congr rfl hTermEq,
    Finset.sum_const, nsmul_eq_mul]
  have hcard : 2 * (L.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hcast : ((2 * L.card : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast (two_mul_card_filter_lt n)
    simpa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] using hcast
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
  calc
    ((n : ℝ) / ((n : ℝ) - 1)) * ((L.card : ℝ) * (2 * ProbabilityTheory.variance id ν)) =
        ((n : ℝ) / ((n : ℝ) - 1)) * ((2 * (L.card : ℝ)) * ProbabilityTheory.variance id ν) := by
      ring
    _ = ((n : ℝ) / ((n : ℝ) - 1)) * (((n : ℝ) * ((n : ℝ) - 1)) *
          ProbabilityTheory.variance id ν) := by rw [hcard]
    _ = (n : ℝ) ^ 2 * ProbabilityTheory.variance id ν := by field_simp [hn1_ne]

/-- The sample squared coefficient of variation $\widehat{c_V}^2(\mathbf{x})$, realized as the
self-normalized statistic `selfNormStat scvNumerator 2 r x`. -/
noncomputable def sampleSCV {n : ℕ} (r : ℝ) (x : Fin n → ℝ) : ℝ :=
  selfNormStat scvNumerator 2 r x

/-- Definitional unfolding equation for `sampleSCV`. -/
theorem sampleSCV_def {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    sampleSCV r x = selfNormStat scvNumerator 2 r x := by rfl

/-- At the zero tuple, `sampleSCV` takes the boundary value $r$. -/
@[simp, grind =]
theorem sampleSCV_zero {n : ℕ} (r : ℝ) : sampleSCV (n := n) r 0 = r := by
  rw [sampleSCV_def, selfNormStat_zero]

/-- Away from the zero tuple, `sampleSCV r x` equals `scvNumerator x / sampleSum x ^ 2`. -/
theorem sampleSCV_of_ne_zero {n : ℕ} (r : ℝ) {x : Fin n → ℝ} (hx : x ≠ 0) :
    sampleSCV r x = scvNumerator x / sampleSum x ^ 2 := by
  rw [sampleSCV_def, selfNormStat_of_ne_zero _ _ _ hx, Real.rpow_two]

/-- When all observations are non-negative and their sum is strictly positive, `sampleSCV r x`
equals `scvNumerator x / sampleSum x ^ 2`. -/
theorem sampleSCV_of_sampleSum_pos {n : ℕ} (r : ℝ) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hpos : 0 < sampleSum x) :
    sampleSCV r x = scvNumerator x / sampleSum x ^ 2 :=
  sampleSCV_of_ne_zero r ((sampleSum_pos_iff_of_nonneg hx).mp hpos)

/-- Away from the zero tuple ($n \ge 2$), the sample squared coefficient of variation coincides
with the ratio $\hat{\sigma}^2(\mathbf{x}) / \bar{x}_n^2$ of the sample variance to the squared
sample mean. -/
theorem sampleSCV_eq_sampleVariance_div_sampleMean_sq {n : ℕ} (hn : 2 ≤ n) (r : ℝ)
    {x : Fin n → ℝ} (hx : x ≠ 0) :
    sampleSCV r x = sampleVariance x / sampleMean x ^ 2 := by
  have hn0 : n ≠ 0 := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hsum_sq : sampleSum x ^ 2 = (n : ℝ) ^ 2 * sampleMean x ^ 2 := by
    rw [← mul_sampleMean_eq_sampleSum hn0 x, mul_pow]
  rw [sampleSCV_of_ne_zero r hx, scvNumerator_eq_sq_mul_sampleVariance hn, hsum_sq,
    mul_div_mul_left _ _ (pow_ne_zero 2 hn_ne)]

/-- The sample squared coefficient of variation is measurable on $\mathbb{R}^n$. -/
@[fun_prop]
theorem measurable_sampleSCV {n : ℕ} (r : ℝ) : Measurable (sampleSCV (n := n) r) := by
  unfold sampleSCV
  exact measurable_selfNormStat measurable_scvNumerator 2 r

/-- The sample squared coefficient of variation is invariant under positive scalar multiplication
of the observations. -/
theorem sampleSCV_const_mul {n : ℕ} {c : ℝ} (hc : 0 < c) (r : ℝ) (x : Fin n → ℝ) :
    sampleSCV r (fun i ↦ c * x i) = sampleSCV r x := by
  by_cases hx0 : x = 0
  · subst hx0
    have hc0 : (fun i : Fin n ↦ c * (0 : Fin n → ℝ) i) = 0 := by ext; simp
    rw [hc0, sampleSCV_zero]
  · have hcx0 : (fun i : Fin n ↦ c * x i) ≠ 0 := fun h ↦
      hx0 (funext fun i ↦ (mul_eq_zero.mp (congrFun h i)).resolve_left hc.ne')
    rw [sampleSCV_of_ne_zero r hcx0, sampleSCV_of_ne_zero r hx0, scvNumerator_const_mul,
      sampleSum_const_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]

/-- Uniform pointwise bound $|\widehat{c_V}^2(\mathbf{x})| \le \max(n, |r|)$ on the non-negative
orthant for $n \ge 2$. -/
theorem abs_sampleSCV_le {n : ℕ} (hn : 2 ≤ n) (r : ℝ) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    |sampleSCV r x| ≤ max (n : ℝ) |r| := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [sampleSCV_zero]
    exact le_max_right _ _
  · have hS_pos : 0 < sampleSum x := (sampleSum_pos_iff_of_nonneg hx).mpr hx0
    have hS2_pos : 0 < sampleSum x ^ 2 := sq_pos_of_pos hS_pos
    have hnonneg : 0 ≤ scvNumerator x / sampleSum x ^ 2 :=
      div_nonneg (scvNumerator_nonneg hn x) hS2_pos.le
    rw [sampleSCV_of_ne_zero r hx0, abs_of_nonneg hnonneg]
    refine le_trans ?_ (le_max_left (n : ℝ) |r|)
    exact (div_le_iff₀ hS2_pos).mpr (scvNumerator_le_mul_sampleSum_sq hn hx)

/-- On any probability space, `sampleSCV` of an almost-surely non-negative measurable sample of
size $n \ge 2$ is integrable without any moment assumption on the observations. -/
theorem integrable_sampleSCV {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} (r : ℝ)
    (hX : ∀ i, AEMeasurable (X i) ℙ) (hNonneg : ∀ i, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω) :
    Integrable (fun ω ↦ sampleSCV r (fun i ↦ X i ω)) ℙ := by
  simp_rw [sampleSCV_def]
  refine integrable_selfNormStat_of_ae_bdd hX measurable_scvNumerator (C := max (n : ℝ) |r|) ?_
  filter_upwards [ae_all_iff.mpr hNonneg] with ω hω
  rw [← sampleSCV_def]
  exact abs_sampleSCV_le hn r hω

/-! ### Exact expectation and relative-expectation formulae via exponential tilting -/

/-- The tilted-to-population variance ratio
$g(\lambda) = \mathrm{Var}_{\mu^{(\lambda)}}(X) / \mathrm{Var}_\mu(X)$ associated with a real
measure $\mu$. -/
noncomputable def scvTiltRatio (μ : Measure ℝ) (lam : ℝ) : ℝ :=
  ProbabilityTheory.variance id (expTilt μ lam) / ProbabilityTheory.variance id μ

/-- Definitional unfolding equation for `scvTiltRatio`. -/
theorem scvTiltRatio_def (μ : Measure ℝ) (lam : ℝ) :
    scvTiltRatio μ lam =
      ProbabilityTheory.variance id (expTilt μ lam) / ProbabilityTheory.variance id μ := by rfl

/-- At $\lambda = 0$, the tilted variance ratio of a probability law with non-zero variance equals
$1$. -/
theorem scvTiltRatio_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hVar : ProbabilityTheory.variance id μ ≠ 0) :
    scvTiltRatio μ 0 = 1 := by
  rw [scvTiltRatio_def, expTilt_zero, div_self hVar]

/-- The tilted variance ratio is non-negative for all $\lambda \in \mathbb{R}$. -/
theorem scvTiltRatio_nonneg (μ : Measure ℝ) (lam : ℝ) : 0 ≤ scvTiltRatio μ lam := by
  rw [scvTiltRatio_def]
  exact div_nonneg (ProbabilityTheory.variance_nonneg _ _) (ProbabilityTheory.variance_nonneg _ _)

/-- Transfer of almost-everywhere non-negativity from a random variable $X$ to its pushforward law
$\mu$. -/
private theorem ae_nonneg_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ} (hLaw : ProbabilityTheory.HasLaw X μ ℙ)
    (hNonneg : ∀ᵐ ω ∂ℙ, 0 ≤ X ω) :
    ∀ᵐ x ∂μ, 0 ≤ x :=
  (hLaw.ae_iff (p := fun x : ℝ ↦ 0 ≤ x)
    (measurableSet_setOfPred.mp (measurableSet_Ici (a := (0 : ℝ))))).mp hNonneg

/-- Integrability on $(0, \infty)$ of the tilted SCV expectation kernel
$\lambda \mapsto \lambda\,\mathrm{Var}_{\mu^{(\lambda)}}(X)\,L_\mu(\lambda)^n$ for any probability
measure $\mu$ supported on $[0, \infty)$ and $n \ge 2$. -/
theorem integrableOn_lam_mul_variance_expTilt_mul_laplaceTransform_pow
    {n : ℕ} (hn : 2 ≤ n) {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    IntegrableOn
      (fun lam : ℝ ↦
        lam * ProbabilityTheory.variance id (expTilt μ lam) * laplaceTransform μ lam ^ n)
      (Set.Ioi (0 : ℝ)) := by
  let ℙ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  let X : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ x i
  have hIndep : ProbabilityTheory.iIndepFun X ℙ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hLaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (X i) μ ℙ :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).hasLaw
  have hNonneg : ∀ i : Fin n, ∀ᵐ x ∂ℙ, 0 ≤ X i x :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae hμ
  have hInt : Integrable (fun x ↦ selfNormStat scvNumerator 2 0 (fun i ↦ X i x)) ℙ := by
    simpa [← sampleSCV_def] using
      integrable_sampleSCV hn 0 (fun i ↦ (hLaw i).aemeasurable) hNonneg
  have hKernel := integrableOn_selfNormStat_tiltKernel_iid 0 hIndep hLaw hNonneg
    measurable_scvNumerator scvNumerator_zero two_pos hInt
  have hn_ne : ((n : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  refine IntegrableOn.congr_fun (Integrable.const_mul hKernel (((n : ℝ) ^ 2)⁻¹))
    (fun lam hlam ↦ ?_) measurableSet_Ioi
  have hlam_pos : 0 < lam := mem_Ioi.mp hlam
  let _ : IsProbabilityMeasure (expTilt μ lam) := isProbabilityMeasure_expTilt hμ hlam_pos.le
  have hL2_tilt : MemLp id 2 (expTilt μ lam) := memLp_two_id_expTilt hμ hlam_pos
  have hpow : lam ^ ((2 : ℝ) - 1) = lam := by norm_num
  rw [hpow, integral_scvNumerator_pi hn hL2_tilt]
  field_simp [hn_ne]

/-- **Exact finite-sample expectation of the sample squared coefficient of variation.** For i.i.d.
non-negative observations $X_1, \dots, X_n$ ($n \ge 2$) with common law $\mu$,
$$\mathbb{E}[\widehat{c_V}^2(\mathbf{X})] = r\,\mathbb{P}(X_1 = 0)^n +
  n^2 \int_0^\infty \lambda\,\mathrm{Var}_{\mu^{(\lambda)}}(X_1)\,L_\mu(\lambda)^n\,d\lambda.$$ -/
theorem expectation_sampleSCV
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {μ : Measure ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ ℙ)
    (hNonneg : ∀ i, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω) :
    ∫ ω, sampleSCV r (fun i ↦ X i ω) ∂ℙ =
      r * ℙ.real {ω | X ⟨0, by omega⟩ ω = 0} ^ n +
        (n : ℝ) ^ 2 *
          ∫ lam in Set.Ioi (0 : ℝ),
            lam * ProbabilityTheory.variance id (expTilt μ lam) *
              laplaceTransform μ lam ^ n := by
  have hn_pos : 0 < n := by omega
  let _ : IsProbabilityMeasure μ := (hLaw ⟨0, hn_pos⟩).isProbabilityMeasure_iff.mp ‹_›
  have hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x := ae_nonneg_of_hasLaw (hLaw ⟨0, hn_pos⟩) (hNonneg ⟨0, hn_pos⟩)
  have hInt : Integrable (fun ω ↦ selfNormStat scvNumerator 2 r (fun i ↦ X i ω)) ℙ := by
    simpa [← sampleSCV_def] using
      integrable_sampleSCV hn r (fun i ↦ (hLaw i).aemeasurable) hNonneg
  have hGamma2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  simp_rw [sampleSCV_def]
  rw [expectation_selfNormStat_iid hn_pos r hIndep hLaw hNonneg measurable_scvNumerator
    scvNumerator_zero two_pos hInt, hGamma2, inv_one, one_mul, add_comm]
  congr 1
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
  have hlam_pos : 0 < lam := mem_Ioi.mp hlam
  let _ : IsProbabilityMeasure (expTilt μ lam) := isProbabilityMeasure_expTilt hμ_nn hlam_pos.le
  have hL2_tilt : MemLp id 2 (expTilt μ lam) := memLp_two_id_expTilt hμ_nn hlam_pos
  have hpow : lam ^ ((2 : ℝ) - 1) = lam := by norm_num
  rw [hpow, integral_scvNumerator_pi hn hL2_tilt]
  ring

/-- **Relative expectation formula for the sample SCV.** For i.i.d. square-integrable non-negative
observations $X_1, \dots, X_n$ ($n \ge 2$) whose common law $\mu$ has non-zero variance, the ratio
$R_V = \mathbb{E}[\widehat{c_V}^2(\mathbf{X})] / c_V^2(\mu)$ satisfies
$$R_V = \frac{r\,\mathbb{P}(X_1 = 0)^n}{c_V^2(\mu)} +
  n^2 \frac{(\mathbb{E}[X_1])^2}{\mathrm{Var}_\mu(X_1)}
  \int_0^\infty \lambda\,\mathrm{Var}_{\mu^{(\lambda)}}(X_1)\,L_\mu(\lambda)^n\,d\lambda.$$ -/
theorem expectation_sampleSCV_div_popSCV
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {μ : Measure ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ ℙ)
    (hNonneg : ∀ i, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω)
    (hL2 : MemLp (X ⟨0, by omega⟩) 2 ℙ)
    (hVar : ProbabilityTheory.variance id μ ≠ 0) :
    (∫ ω, sampleSCV r (fun i ↦ X i ω) ∂ℙ) / popSCV μ =
      r * ℙ.real {ω | X ⟨0, by omega⟩ ω = 0} ^ n / popSCV μ +
        (n : ℝ) ^ 2 * ((∫ ω, X ⟨0, by omega⟩ ω ∂ℙ) ^ 2 / ProbabilityTheory.variance id μ) *
          ∫ lam in Set.Ioi (0 : ℝ),
            lam * ProbabilityTheory.variance id (expTilt μ lam) *
              laplaceTransform μ lam ^ n := by
  have hn_pos : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn_pos⟩
  let _ : IsProbabilityMeasure μ := (hLaw i₀).isProbabilityMeasure_iff.mp ‹_›
  have hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x := ae_nonneg_of_hasLaw (hLaw i₀) (hNonneg i₀)
  have hL2_μ : MemLp id 2 μ := by
    rw [← (hLaw i₀).map_eq, memLp_map_measure_iff aestronglyMeasurable_id (hLaw i₀).aemeasurable]
    exact hL2
  have hMean_pos : 0 < ∫ x, x ∂μ := mean_pos_of_variance_ne_zero hμ_nn hL2_μ hVar
  have hMean_eq : (∫ ω, X i₀ ω ∂ℙ) = ∫ x, x ∂μ := by
    simpa [Function.comp_def] using (hLaw i₀).integral_comp aestronglyMeasurable_id
  rw [expectation_sampleSCV hn r hIndep hLaw hNonneg, add_div]
  congr 1
  dsimp only [i₀] at hMean_eq ⊢
  rw [popSCV_def, hMean_eq]
  field_simp [hMean_pos.ne', hVar]

/-- **Variance-ratio form of the relative expectation $R_V$.** Introducing the tilted variance
ratio $g(\lambda) = \mathrm{Var}_{\mu^{(\lambda)}}(X_1) / \mathrm{Var}_\mu(X_1)$,
$$R_V = \frac{r\,\mathbb{P}(X_1 = 0)^n}{c_V^2(\mu)} +
  n^2 (\mathbb{E}[X_1])^2 \int_0^\infty \lambda\,g(\lambda)\,L_\mu(\lambda)^n\,d\lambda.$$ -/
theorem expectation_sampleSCV_div_popSCV_ratio_form
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {μ : Measure ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ ℙ)
    (hNonneg : ∀ i, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω)
    (hL2 : MemLp (X ⟨0, by omega⟩) 2 ℙ)
    (hVar : ProbabilityTheory.variance id μ ≠ 0) :
    (∫ ω, sampleSCV r (fun i ↦ X i ω) ∂ℙ) / popSCV μ =
      r * ℙ.real {ω | X ⟨0, by omega⟩ ω = 0} ^ n / popSCV μ +
        (n : ℝ) ^ 2 * (∫ ω, X ⟨0, by omega⟩ ω ∂ℙ) ^ 2 *
          ∫ lam in Set.Ioi (0 : ℝ),
            lam * scvTiltRatio μ lam * laplaceTransform μ lam ^ n := by
  rw [expectation_sampleSCV_div_popSCV hn r hIndep hLaw hNonneg hL2 hVar]
  congr 1
  have hpull :
      (∫ lam in Set.Ioi (0 : ℝ), lam * scvTiltRatio μ lam * laplaceTransform μ lam ^ n) =
        (ProbabilityTheory.variance id μ)⁻¹ * ∫ lam in Set.Ioi (0 : ℝ),
          lam * ProbabilityTheory.variance id (expTilt μ lam) * laplaceTransform μ lam ^ n := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [scvTiltRatio_def]; ring
  rw [hpull]; ring

/-! ### Closed-form specialization to Gamma distributions and strict finite-sample downward bias -/

/-- Population squared coefficient of variation of $\mathrm{Gamma}(\alpha, \beta)$ ($\alpha > 0$,
$\beta > 0$): $c_V^2(\mathrm{Gamma}(\alpha, \beta)) = 1 / \alpha$, independent of the rate
parameter $\beta$. -/
theorem popSCV_gammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    popSCV (ProbabilityTheory.gammaMeasure α β) = 1 / α := by
  rw [popSCV_def, TauCeti.Probability.variance_id_gammaMeasure hα hβ,
    TauCeti.Probability.integral_id_gammaMeasure hα hβ]
  field_simp [hα.ne', hβ.ne']

/-- Exponential tilting of $\mathrm{Gamma}(\alpha, \beta)$ at $\lambda \ge 0$ shifts the rate from
$\beta$ to $\beta + \lambda$. -/
theorem expTilt_gammaMeasure {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 ≤ lam) :
    expTilt (ProbabilityTheory.gammaMeasure α β) lam =
      ProbabilityTheory.gammaMeasure α (β + lam) := by
  rw [expTilt_def, TauCeti.Probability.gammaMeasure_tilted_mul hα hβ (by linarith : -lam < β),
    sub_neg_eq_add]

/-- Laplace transform of $\mathrm{Gamma}(\alpha, \beta)$ at $\lambda \ge 0$:
$L(\lambda) = (1 + \lambda / \beta)^{-\alpha}$. -/
theorem laplaceTransform_gammaMeasure {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 ≤ lam) :
    laplaceTransform (ProbabilityTheory.gammaMeasure α β) lam = (1 + lam / β) ^ (-α) := by
  rw [laplaceTransform_eq_mgf,
    TauCeti.Probability.mgf_id_gammaMeasure hα hβ (by linarith : -lam < β)]
  congr 1; ring

/-- Tilted variance ratio of $\mathrm{Gamma}(\alpha, \beta)$ at $\lambda \ge 0$:
$g(\lambda) = \beta^2 / (\beta + \lambda)^2$. -/
theorem scvTiltRatio_gammaMeasure {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 ≤ lam) :
    scvTiltRatio (ProbabilityTheory.gammaMeasure α β) lam = β ^ 2 / (β + lam) ^ 2 := by
  have hβl : 0 < β + lam := by linarith
  rw [scvTiltRatio_def, expTilt_gammaMeasure hα hβ hlam,
    TauCeti.Probability.variance_id_gammaMeasure hα hβl,
    TauCeti.Probability.variance_id_gammaMeasure hα hβ]
  field_simp [hα.ne', hβ.ne', hβl.ne']

/-- Improper power integral $\int_0^\infty (\lambda + \beta)^a\,d\lambda = -\beta^{a + 1} / (a + 1)$
for $a < -1$ and $\beta > 0$. -/
private theorem integral_add_rpow_Ioi_zero {a β : ℝ} (ha : a < -1) (hβ : 0 < β) :
    (∫ lam : ℝ in Set.Ioi (0 : ℝ), (lam + β) ^ a) = -β ^ (a + 1) / (a + 1) := by
  have ha1 : a + 1 ≠ 0 := by linarith
  have hd : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ (t + β) ^ (a + 1) / (a + 1)) ((x + β) ^ a) x := fun x hx ↦ by
    have hxβ : x + β ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have hderiv := (((hasDerivAt_id x).add_const β).rpow_const (p := a + 1) (Or.inl hxβ)).div_const
      (a + 1)
    dsimp only [id_eq] at hderiv
    convert hderiv using 1
    field_simp [ha1]; congr 1; ring
  have ht : Filter.Tendsto (fun t : ℝ ↦ (t + β) ^ (a + 1) / (a + 1)) Filter.atTop
      (𝓝 (0 / (a + 1))) := by
    rw [← neg_neg (a + 1)]
    exact ((tendsto_rpow_neg_atTop (by linarith)).comp
      (Filter.tendsto_atTop_add_const_right _ β Filter.tendsto_id)).div_const _
  convert integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (integrableOn_add_rpow_Ioi_of_lt ha (by linarith)) ht using 1
  simp [neg_div]

/-- Closed-form Beta-type improper integral
$\int_0^\infty \lambda (\lambda + \beta)^{-s - 2}\,d\lambda = \beta^{-s} / (s (s + 1))$
for $s > 0$ and $\beta > 0$. -/
private theorem integral_lam_mul_add_rpow_Ioi_zero {s β : ℝ} (hs : 0 < s) (hβ : 0 < β) :
    (∫ lam : ℝ in Set.Ioi (0 : ℝ), lam * (lam + β) ^ (-s - 2)) =
      β ^ (-s) / (s * (s + 1)) := by
  have hs1 : -s - 1 < -1 := by linarith
  have hs2 : -s - 2 < -1 := by linarith
  have hInt1 : IntegrableOn (fun lam : ℝ ↦ (lam + β) ^ (-s - 1)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_add_rpow_Ioi_of_lt hs1 (by linarith)
  have hInt2 : IntegrableOn (fun lam : ℝ ↦ β * (lam + β) ^ (-s - 2)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_add_rpow_Ioi_of_lt hs2 (by linarith)).const_mul β
  have hsplit : ∀ lam ∈ Set.Ioi (0 : ℝ),
      lam * (lam + β) ^ (-s - 2) = (lam + β) ^ (-s - 1) - β * (lam + β) ^ (-s - 2) := by
    intro lam hlam
    have hpos : 0 < lam + β := by linarith [Set.mem_Ioi.mp hlam]
    have hpow : (lam + β) * (lam + β) ^ (-s - 2) = (lam + β) ^ (-s - 1) := by
      have h1 := (Real.rpow_add hpos 1 (-s - 2)).symm
      rw [Real.rpow_one] at h1; exact h1.trans (by congr 1; ring)
    linear_combination hpow
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit, integral_sub hInt1 hInt2, integral_const_mul,
    integral_add_rpow_Ioi_zero hs1 hβ, integral_add_rpow_Ioi_zero hs2 hβ,
    show -s - 1 + 1 = -s by ring, show -s - 2 + 1 = -s - 1 by ring]
  have hβpow : β * β ^ (-s - 1) = β ^ (-s) := by
    have h1 := (Real.rpow_add hβ 1 (-s - 1)).symm
    rw [Real.rpow_one] at h1; exact h1.trans (by congr 1; ring)
  have hs_ne : s ≠ 0 := hs.ne'
  have hs1_ne : s + 1 ≠ 0 := by linarith
  have hms1_ne : -s - 1 ≠ 0 := by linarith
  calc
    -β ^ (-s) / -s - β * (-β ^ (-s - 1) / (-s - 1)) =
        β ^ (-s) / s - (β * β ^ (-s - 1)) / (s + 1) := by field_simp [hs_ne, hs1_ne, hms1_ne]; ring
    _ = β ^ (-s) / s - β ^ (-s) / (s + 1) := by rw [hβpow]
    _ = β ^ (-s) / (s * (s + 1)) := by field_simp [hs_ne, hs1_ne]; ring

/-- **Closed-form relative expectation of `sampleSCV` under i.i.d. Gamma observations.**
For $X_1, \dots, X_n \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Gamma}(\alpha, \beta)$ with
$n \ge 2$, $\alpha > 0$, and $\beta > 0$,
$$R_V = \frac{\mathbb{E}[\widehat{c_V}^2(\mathbf{X})]}{c_V^2(\mathrm{Gamma}(\alpha, \beta))}
  = \frac{\alpha n}{\alpha n + 1}.$$
This directly instantiates `expectation_sampleSCV_div_popSCV_ratio_form` on a continuous
two-parameter family. -/
theorem expectation_sampleSCV_div_popSCV_gammaMeasure
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 2 ≤ n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {X : Fin n → Ω → ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.gammaMeasure α β) ℙ) :
    (∫ ω, sampleSCV r (fun i ↦ X i ω) ∂ℙ) / popSCV (ProbabilityTheory.gammaMeasure α β) =
      α * (n : ℝ) / (α * (n : ℝ) + 1) := by
  set μ := ProbabilityTheory.gammaMeasure α β
  have hn_pos : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn_pos⟩
  have hNonneg : ∀ i : Fin n, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω := fun i ↦
    ((hLaw i).ae_iff (p := fun x : ℝ ↦ 0 ≤ x)
      (measurableSet_setOfPred.mp (measurableSet_Ici (a := (0 : ℝ))))).mpr
      ((TauCeti.Probability.ae_pos_gammaMeasure α β).mono fun _ hx ↦ hx.le)
  have hL2 : MemLp (X i₀) 2 ℙ := by
    have hL2_μ : MemLp id 2 μ := TauCeti.Probability.memLp_id_gammaMeasure hα hβ
    rwa [← (hLaw i₀).map_eq,
      memLp_map_measure_iff aestronglyMeasurable_id (hLaw i₀).aemeasurable] at hL2_μ
  have hVar : ProbabilityTheory.variance id μ ≠ 0 := by
    rw [TauCeti.Probability.variance_id_gammaMeasure hα hβ]; positivity
  rw [expectation_sampleSCV_div_popSCV_ratio_form hn r hIndep hLaw hNonneg hL2 hVar]
  have hZeroProb : ℙ.real {ω | X i₀ ω = 0} = 0 := by
    have hmeas : ℙ.real {ω | X i₀ ω = 0} = μ.real {0} := by
      simpa using (hLaw i₀).measureReal_eq (p := fun y : ℝ ↦ y = 0) (measurableSet_singleton 0)
    rw [hmeas, measureReal_def, measure_singleton, ENNReal.toReal_zero]
  have hMean : (∫ ω, X i₀ ω ∂ℙ) = α / β := by
    have hcomp : (∫ ω, X i₀ ω ∂ℙ) = ∫ x, x ∂μ := by
      simpa [Function.comp_def] using (hLaw i₀).integral_comp aestronglyMeasurable_id
    rw [hcomp, TauCeti.Probability.integral_id_gammaMeasure hα hβ]
  have hαn_pos : 0 < α * (n : ℝ) := mul_pos hα (Nat.cast_pos.mpr hn_pos)
  have hKernelEq :
      (∫ lam in Set.Ioi (0 : ℝ), lam * scvTiltRatio μ lam * laplaceTransform μ lam ^ n) =
        β ^ (2 + α * (n : ℝ)) *
          ∫ lam in Set.Ioi (0 : ℝ), lam * (lam + β) ^ (-(α * (n : ℝ)) - 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
    have hlam_pos : 0 < lam := Set.mem_Ioi.mp hlam
    have hβl_pos : 0 < lam + β := by linarith
    rw [scvTiltRatio_gammaMeasure hα hβ hlam_pos.le,
      laplaceTransform_gammaMeasure hα hβ hlam_pos.le]
    have hbase : 1 + lam / β = (lam + β) / β := by field_simp [hβ.ne']; ring
    have hLpow : ((1 + lam / β) ^ (-α)) ^ n = β ^ (α * (n : ℝ)) * (lam + β) ^ (-(α * (n : ℝ))) := by
      rw [hbase, ← Real.rpow_natCast (((lam + β) / β) ^ (-α)) n,
        ← Real.rpow_mul (div_nonneg hβl_pos.le hβ.le), neg_mul,
        Real.rpow_neg (div_nonneg hβl_pos.le hβ.le), Real.div_rpow hβl_pos.le hβ.le,
        inv_div, div_eq_mul_inv, ← Real.rpow_neg hβl_pos.le]
    have hden_comb : (lam + β) ^ (-(α * (n : ℝ))) / (lam + β) ^ 2 =
        (lam + β) ^ (-(α * (n : ℝ)) - 2) := by
      rw [← Real.rpow_two (lam + β), ← Real.rpow_sub hβl_pos]
    rw [hLpow, add_comm β lam, Real.rpow_add hβ, Real.rpow_two]
    calc
      lam * (β ^ 2 / (lam + β) ^ 2) * (β ^ (α * (n : ℝ)) * (lam + β) ^ (-(α * (n : ℝ)))) =
          β ^ 2 * β ^ (α * (n : ℝ)) * (lam * ((lam + β) ^ (-(α * (n : ℝ))) / (lam + β) ^ 2)) := by
        ring
      _ = β ^ 2 * β ^ (α * (n : ℝ)) * (lam * (lam + β) ^ (-(α * (n : ℝ)) - 2)) := by
        rw [hden_comb]
  change r * ℙ.real {ω | X i₀ ω = 0} ^ n / popSCV μ +
      (n : ℝ) ^ 2 * (∫ ω, X i₀ ω ∂ℙ) ^ 2 *
        ∫ lam in Set.Ioi (0 : ℝ), lam * scvTiltRatio μ lam * laplaceTransform μ lam ^ n = _
  rw [hZeroProb, zero_pow (by omega : n ≠ 0), mul_zero, zero_div, zero_add, hMean, hKernelEq,
    integral_lam_mul_add_rpow_Ioi_zero hαn_pos hβ]
  have hβcancel : β ^ (2 + α * (n : ℝ)) * β ^ (-(α * (n : ℝ))) = β ^ 2 := by
    rw [← Real.rpow_add hβ, show 2 + α * (n : ℝ) + -(α * (n : ℝ)) = 2 by ring, Real.rpow_two]
  have hαn_ne : α * (n : ℝ) ≠ 0 := hαn_pos.ne'
  have hαn1_ne : α * (n : ℝ) + 1 ≠ 0 := by linarith
  calc
    (n : ℝ) ^ 2 * (α / β) ^ 2 *
        (β ^ (2 + α * (n : ℝ)) * (β ^ (-(α * (n : ℝ))) / (α * (n : ℝ) * (α * (n : ℝ) + 1)))) =
        (n : ℝ) ^ 2 * (α / β) ^ 2 * ((β ^ (2 + α * (n : ℝ)) * β ^ (-(α * (n : ℝ)))) /
          (α * (n : ℝ) * (α * (n : ℝ) + 1))) := by ring
    _ = (n : ℝ) ^ 2 * (α / β) ^ 2 * (β ^ 2 / (α * (n : ℝ) * (α * (n : ℝ) + 1))) := by
      rw [hβcancel]
    _ = α * (n : ℝ) / (α * (n : ℝ) + 1) := by field_simp [hβ.ne', hαn_ne, hαn1_ne]

/-- **Closed-form finite-sample expectation of `sampleSCV` under i.i.d. Gamma observations.**
For $X_1, \dots, X_n \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Gamma}(\alpha, \beta)$ with
$n \ge 2$, $\alpha > 0$, and $\beta > 0$,
$$\mathbb{E}[\widehat{c_V}^2(\mathbf{X})] = \frac{n}{\alpha n + 1},$$
independent of both the rate parameter $\beta$ and the all-zero boundary constant $r$. -/
theorem expectation_sampleSCV_gammaMeasure
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 2 ≤ n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {X : Fin n → Ω → ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.gammaMeasure α β) ℙ) :
    ∫ ω, sampleSCV r (fun i ↦ X i ω) ∂ℙ = (n : ℝ) / (α * (n : ℝ) + 1) := by
  have hRatio := expectation_sampleSCV_div_popSCV_gammaMeasure hn hα hβ r hIndep hLaw
  rw [popSCV_gammaMeasure hα hβ] at hRatio
  have hα_pos : 0 < 1 / α := one_div_pos.mpr hα
  have hαn1_ne : α * (n : ℝ) + 1 ≠ 0 := by
    have : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  have hmul := congrArg (· * (1 / α)) hRatio
  rw [div_mul_cancel₀ _ hα_pos.ne'] at hmul
  rw [hmul]; field_simp [hα.ne', hαn1_ne]

/-- **Strict finite-sample downward bias ratio under Gamma observations:**
$\mathbb{E}[\widehat{c_V}^2(\mathbf{X})] / c_V^2(\mathrm{Gamma}(\alpha, \beta)) < 1$ for every
$n \ge 2$, $\alpha > 0$, and $\beta > 0$. -/
theorem expectation_sampleSCV_div_popSCV_gammaMeasure_lt_one
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 2 ≤ n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {X : Fin n → Ω → ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.gammaMeasure α β) ℙ) :
    (∫ ω, sampleSCV r (fun i ↦ X i ω) ∂ℙ) / popSCV (ProbabilityTheory.gammaMeasure α β) < 1 := by
  rw [expectation_sampleSCV_div_popSCV_gammaMeasure hn hα hβ r hIndep hLaw]
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < α * (n : ℝ) + 1 := by positivity
  rw [div_lt_one hden_pos]
  linarith

/-- **Strict downward bias of the sample SCV under Gamma observations:**
$\mathbb{E}[\widehat{c_V}^2(\mathbf{X})] < c_V^2(\mathrm{Gamma}(\alpha, \beta))$ for every
$n \ge 2$, $\alpha > 0$, and $\beta > 0$. -/
theorem expectation_sampleSCV_gammaMeasure_lt_popSCV
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 2 ≤ n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {X : Fin n → Ω → ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.gammaMeasure α β) ℙ) :
    ∫ ω, sampleSCV r (fun i ↦ X i ω) ∂ℙ < popSCV (ProbabilityTheory.gammaMeasure α β) := by
  have hpop_pos : 0 < popSCV (ProbabilityTheory.gammaMeasure α β) := by
    rw [popSCV_gammaMeasure hα hβ]
    exact one_div_pos.mpr hα
  exact (div_lt_one hpop_pos).mp
    (expectation_sampleSCV_div_popSCV_gammaMeasure_lt_one hn hα hβ r hIndep hLaw)

/-- Unconditional canonical product-space realization of the Gamma relative-expectation formula on
`Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gammaMeasure α β)`, discharging all ambient
probability-space hypotheses. -/
theorem integral_sampleSCV_pi_gammaMeasure
    {n : ℕ} (hn : 2 ≤ n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : ℝ) :
    (∫ x : Fin n → ℝ, sampleSCV r x
        ∂Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gammaMeasure α β)) /
      popSCV (ProbabilityTheory.gammaMeasure α β) =
        α * (n : ℝ) / (α * (n : ℝ) + 1) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure α β) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα hβ
  have hIndep : ProbabilityTheory.iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ x i)
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gammaMeasure α β) :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hLaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun x : Fin n → ℝ ↦ x i)
      (ProbabilityTheory.gammaMeasure α β)
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gammaMeasure α β) :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ ProbabilityTheory.gammaMeasure α β) i).hasLaw
  exact expectation_sampleSCV_div_popSCV_gammaMeasure hn hα hβ r hIndep hLaw

end Papers.arxiv_2509_14428
