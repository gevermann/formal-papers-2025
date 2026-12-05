module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos M. Hernandez-Suarez, Osval A.
   Montesinos-López, "Statistical comparison of Hidden Markov Models via Fragment Analysis",
   arXiv:2504.21046 (v1), https://arxiv.org/abs/2504.21046v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Papers.arxiv_2504_21046.Kronecker

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Asymptotic Theory and Spectral Dominance for Fragment-Based HMM Comparison

This module formalizes the sampling asymptotics of Section 4, the spectral-radius growth/decay
rate analysis of Subsection 4.1, and the dominance threshold $r^*$ of the Abstract in Carlos M.
Hernandez-Suarez and Osval A. Montesinos-López, *Statistical Comparison of Hidden Markov Models
via Fragment Analysis* (`arXiv:2504.21046v1`).

## Main declarations

- `Papers.arxiv_2504_21046.integral_sampleMean_eq`,
  `Papers.arxiv_2504_21046.integral_sampleMean_sub_sq_eq`: unbiasedness
  $\mathbb{E}[\bar{d}_k] = \mu_{12}(r)$ and variance
  $\mathrm{Var}(\bar{d}_k) = \sigma_{12}^2(r) / k$ of the sample mean of $k$ i.i.d. fragment
  likelihood differences.
- `Papers.arxiv_2504_21046.tendstoInDistribution_sampleMean`: Central Limit Theorem
  $\sqrt{k}(\bar{d}_k - \mu_{12}(r)) / \sigma_{12}(r) \xrightarrow{d} \mathcal{N}(0, 1)$
  (Equation `(5)`).
- `Papers.arxiv_2504_21046.tendsto_prob_sampleVariance`,
  `Papers.arxiv_2504_21046.tendstoInDistribution_fragmentZStat_null`: weak consistency of the
  sample variance $\hat{S}_d^2(k) \xrightarrow{P} \sigma_{12}^2(r)$ and asymptotic standard
  normality of the Studentized statistic $Z(k) = \bar{d}_k / (\hat{S}_d(k) / \sqrt{k})$ under
  $H_0 : \mu_1(r) = \mu_2(r)$ (Equation `(8)`).
- `Papers.arxiv_2504_21046.gelfandRadius_eq_perronRoot`: coincidence of the real Gelfand
  spectral radius `gelfandRadius W` with `Matrix.perronRoot W` (the complex spectral radius
  $\rho(W)$).
- `Papers.arxiv_2504_21046.quadForm_le_norm_pow`,
  `Papers.arxiv_2504_21046.eventually_rpow_quadForm_le_perronRoot`,
  `Papers.arxiv_2504_21046.tendsto_rpow_quadForm_of_isPrimitive`,
  `Papers.arxiv_2504_21046.exists_threshold_quadForm_gt`,
  `Papers.arxiv_2504_21046.eventually_rpow_expectedFragmentLikelihood_le_perronRoot`,
  `Papers.arxiv_2504_21046.tendsto_rpow_expectedFragmentLikelihood_of_isPrimitive`,
  `Papers.arxiv_2504_21046.exists_threshold_expectedFragmentLikelihood_gt`: exponential rate
  controlled by the spectral radius $\rho(W_j)$ (Subsection 4.1) and existence of a threshold
  $r^*$ beyond which the candidate with larger spectral radius strictly dominates (Abstract), both
  for general nonnegative Kronecker transition operators and specialized to
  `expectedFragmentLikelihood` and `kroneckerTransitionWeight`.

## Source correspondence

`HMM_fragments.tex` (`arXiv:2504.21046v1`):
- Abstract: `exists_threshold_quadForm_gt`, `exists_threshold_expectedFragmentLikelihood_gt`.
- Section 4:
  `integral_sampleMean_eq`, `integral_sampleMean_sub_sq_eq`,
  `tendstoInDistribution_sampleMean`, `tendsto_prob_sampleVariance`,
  `tendstoInDistribution_fragmentZStat_null`.
- Subsection 4.1: `gelfandRadius_eq_perronRoot`, `quadForm_le_norm_pow`,
  `eventually_rpow_quadForm_le_perronRoot`, `tendsto_rpow_quadForm_of_isPrimitive`,
  `exists_threshold_quadForm_gt`,
  `eventually_rpow_expectedFragmentLikelihood_le_perronRoot`,
  `tendsto_rpow_expectedFragmentLikelihood_of_isPrimitive`,
  `exists_threshold_expectedFragmentLikelihood_gt`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2504_21046

section SamplingAsymptotics

variable {ι₀ ι₁ ι₂ κ Ω : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [Fintype κ]
  [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private noncomputable def diffOfFragment
    (π₁ : ι₁ → ℝ) (P₁ : Matrix ι₁ ι₁ ℝ) (S₁ : Matrix ι₁ κ ℝ)
    (π₂ : ι₂ → ℝ) (P₂ : Matrix ι₂ ι₂ ℝ) (S₂ : Matrix ι₂ κ ℝ)
    (r : ℕ) (S : ℕ → Ω → (Fin r → κ)) (i : ℕ) (ω : Ω) : ℝ :=
  fragmentLikelihoodDiff π₁ P₁ S₁ π₂ P₂ S₂ r (S i ω)

omit [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [Fintype κ] in
private lemma memLp_comp_fragment {κ' : Type*} [Finite κ'] [MeasurableSpace κ']
    [MeasurableSingletonClass κ'] {r : ℕ} {S : Ω → (Fin r → κ')} {μ₀ : Measure (Fin r → κ')}
    (hS : HasLaw S μ₀ P) (f : (Fin r → κ') → ℝ) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ f (S ω)) p P := by
  have : Fintype κ' := Fintype.ofFinite κ'
  have hmeas : AEStronglyMeasurable (fun ω ↦ f (S ω)) P :=
    ((measurable_of_finite f).comp_aemeasurable hS.aemeasurable).aestronglyMeasurable
  refine MemLp.of_bound hmeas (∑ s : Fin r → κ', |f s|) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun s _ ↦ abs_nonneg (f s)) (Finset.mem_univ (S ω))

omit [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [Fintype κ] in
private lemma integrable_comp_fragment {κ' : Type*} [Finite κ'] [MeasurableSpace κ']
    [MeasurableSingletonClass κ'] {r : ℕ} {S : Ω → (Fin r → κ')} {μ₀ : Measure (Fin r → κ')}
    (hS : HasLaw S μ₀ P) (f : (Fin r → κ') → ℝ) :
    Integrable (fun ω ↦ f (S ω)) P :=
  (memLp_comp_fragment hS f 1).integrable le_rfl

omit [Fintype ι₁] [Fintype ι₂] [IsProbabilityMeasure P] in
private lemma integral_comp_hmmFragmentPMF
    {π₀ : ι₀ → ℝ} {P₀ : Matrix ι₀ ι₀ ℝ} {S₀ : Matrix ι₀ κ ℝ}
    {hπ₀0 : ∀ i, 0 ≤ π₀ i} {hπ₀1 : ∑ i, π₀ i = 1}
    {hP₀ : IsStochasticMatrix P₀} {hS₀ : IsStochasticMatrix S₀}
    {r : ℕ} {S : Ω → (Fin r → κ)}
    (hS : HasLaw S (hmmFragmentPMF π₀ P₀ S₀ hπ₀0 hπ₀1 hP₀ hS₀ r).toMeasure P)
    (f : (Fin r → κ) → ℝ) :
    ∫ ω, f (S ω) ∂P = ∑ s : Fin r → κ, hmmFragmentLikelihood π₀ P₀ S₀ r s * f s := by
  have hmap : ∫ ω, f (S ω) ∂P =
      ∫ s, f s ∂(hmmFragmentPMF π₀ P₀ S₀ hπ₀0 hπ₀1 hP₀ hS₀ r).toMeasure := by
    rw [← hS.map_eq,
      MeasureTheory.integral_map hS.aemeasurable (measurable_of_finite f).aestronglyMeasurable]
  rw [hmap, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_eq_mul, hmmFragmentPMF_toMeasure_real_singleton]

omit [IsProbabilityMeasure P] in
private lemma integral_diffOfFragment
    {π₀ : ι₀ → ℝ} {P₀ : Matrix ι₀ ι₀ ℝ} {S₀ : Matrix ι₀ κ ℝ}
    {hπ₀0 : ∀ i, 0 ≤ π₀ i} {hπ₀1 : ∑ i, π₀ i = 1}
    {hP₀ : IsStochasticMatrix P₀} {hS₀ : IsStochasticMatrix S₀}
    {π₁ : ι₁ → ℝ} {P₁ : Matrix ι₁ ι₁ ℝ} {S₁ : Matrix ι₁ κ ℝ}
    {π₂ : ι₂ → ℝ} {P₂ : Matrix ι₂ ι₂ ℝ} {S₂ : Matrix ι₂ κ ℝ}
    {r : ℕ} {S : ℕ → Ω → (Fin r → κ)}
    (hlaw : ∀ i, HasLaw (S i) (hmmFragmentPMF π₀ P₀ S₀ hπ₀0 hπ₀1 hP₀ hS₀ r).toMeasure P)
    (i : ℕ) :
    ∫ ω, diffOfFragment π₁ P₁ S₁ π₂ P₂ S₂ r S i ω ∂P =
      meanDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r := by
  dsimp only [diffOfFragment]
  rw [integral_comp_hmmFragmentPMF (hlaw i)]
  simp only [fragmentLikelihoodDiff_def, meanDifference_def, expectedFragmentLikelihood_def,
    mul_sub, Finset.sum_sub_distrib]

private lemma integral_diffOfFragment_sub_sq
    {π₀ : ι₀ → ℝ} {P₀ : Matrix ι₀ ι₀ ℝ} {S₀ : Matrix ι₀ κ ℝ}
    {hπ₀0 : ∀ i, 0 ≤ π₀ i} {hπ₀1 : ∑ i, π₀ i = 1}
    {hP₀ : IsStochasticMatrix P₀} {hS₀ : IsStochasticMatrix S₀}
    {π₁ : ι₁ → ℝ} {P₁ : Matrix ι₁ ι₁ ℝ} {S₁ : Matrix ι₁ κ ℝ}
    {π₂ : ι₂ → ℝ} {P₂ : Matrix ι₂ ι₂ ℝ} {S₂ : Matrix ι₂ κ ℝ}
    {r : ℕ} {S : ℕ → Ω → (Fin r → κ)}
    (hlaw : ∀ i, HasLaw (S i) (hmmFragmentPMF π₀ P₀ S₀ hπ₀0 hπ₀1 hP₀ hS₀ r).toMeasure P)
    (i : ℕ) :
    ∫ ω, (diffOfFragment π₁ P₁ S₁ π₂ P₂ S₂ r S i ω -
        meanDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r) ^ 2 ∂P =
      varianceDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r := by
  set d := diffOfFragment π₁ P₁ S₁ π₂ P₂ S₂ r S
  set μ₁₂ := meanDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r
  have hmem : MemLp (d i) 2 P := memLp_comp_fragment (hlaw i) _ 2
  have hmean : ∫ ω, d i ω ∂P = μ₁₂ := integral_diffOfFragment hlaw i
  have hvar : Var[d i; P] = ∫ ω, (d i ω - μ₁₂) ^ 2 ∂P := by
    rw [variance_eq_integral hmem.aemeasurable, hmean]
  have hsq : ∫ ω, (d i ω) ^ 2 ∂P = secondMomentDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r := by
    have hcomp := integral_comp_hmmFragmentPMF (hlaw i)
      (fun s ↦ fragmentLikelihoodDiff π₁ P₁ S₁ π₂ P₂ S₂ r s ^ 2)
    simpa only [d, diffOfFragment, secondMomentDifference_def, fragmentLikelihoodDiff_def] using
      hcomp
  rw [← hvar, variance_eq_sub hmem]
  simp only [Pi.pow_apply]
  rw [hsq, hmean, varianceDifference_def]

omit [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [Fintype κ] [IsProbabilityMeasure P] in
private lemma iIndepFun_comp_fragment {κ' : Type*} [Finite κ'] [MeasurableSpace κ']
    [MeasurableSingletonClass κ'] {r : ℕ} {S : ℕ → Ω → (Fin r → κ')}
    (hindep : iIndepFun S P) (f : (Fin r → κ') → ℝ) :
    iIndepFun (fun i ω ↦ f (S i ω)) P :=
  hindep.comp (fun _ ↦ f) (fun _ ↦ measurable_of_finite f)

omit [Fintype ι₁] [Fintype ι₂] [IsProbabilityMeasure P] in
private lemma identDistrib_comp_fragment
    {π₀ : ι₀ → ℝ} {P₀ : Matrix ι₀ ι₀ ℝ} {S₀ : Matrix ι₀ κ ℝ}
    {hπ₀0 : ∀ i, 0 ≤ π₀ i} {hπ₀1 : ∑ i, π₀ i = 1}
    {hP₀ : IsStochasticMatrix P₀} {hS₀ : IsStochasticMatrix S₀}
    {r : ℕ} {S : ℕ → Ω → (Fin r → κ)}
    (hlaw : ∀ i, HasLaw (S i) (hmmFragmentPMF π₀ P₀ S₀ hπ₀0 hπ₀1 hP₀ hS₀ r).toMeasure P)
    (f : (Fin r → κ) → ℝ) (i j : ℕ) :
    IdentDistrib (fun ω ↦ f (S i ω)) (fun ω ↦ f (S j ω)) P P :=
  ((hlaw i).identDistrib (hlaw j)).comp (measurable_of_finite f)

/-- **Unbiasedness of the sample mean $\bar{d}_k$**: when $S_0, \dots, S_{k-1}$ are drawn from the
true model $(\pi_0, P_0, S_0)$ (`hmmFragmentPMF`) and $k \ge 1$, the sample mean of
$d_i = l_1(S_i) - l_2(S_i)$ has expectation $\mu_{12}(r) = \mu_1(r) - \mu_2(r)$. -/
theorem integral_sampleMean_eq
    {π₀ : ι₀ → ℝ} {P₀ : Matrix ι₀ ι₀ ℝ} {S₀ : Matrix ι₀ κ ℝ}
    {hπ₀0 : ∀ i, 0 ≤ π₀ i} {hπ₀1 : ∑ i, π₀ i = 1}
    {hP₀ : IsStochasticMatrix P₀} {hS₀ : IsStochasticMatrix S₀}
    {π₁ : ι₁ → ℝ} {P₁ : Matrix ι₁ ι₁ ℝ} {S₁ : Matrix ι₁ κ ℝ}
    {π₂ : ι₂ → ℝ} {P₂ : Matrix ι₂ ι₂ ℝ} {S₂ : Matrix ι₂ κ ℝ}
    {r : ℕ} {S : ℕ → Ω → (Fin r → κ)}
    (hlaw : ∀ i, HasLaw (S i) (hmmFragmentPMF π₀ P₀ S₀ hπ₀0 hπ₀1 hP₀ hS₀ r).toMeasure P)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, sampleMean
      (fun i ω' ↦ fragmentLikelihoodDiff π₁ P₁ S₁ π₂ P₂ S₂ r (S i ω')) k ω ∂P =
      meanDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change ∫ ω, sampleMean (diffOfFragment π₁ P₁ S₁ π₂ P₂ S₂ r S) k ω ∂P = _
  simp_rw [sampleMean_def]
  rw [integral_const_mul,
    MeasureTheory.integral_finsetSum (Finset.range k) fun i _ ↦
      show Integrable (diffOfFragment π₁ P₁ S₁ π₂ P₂ S₂ r S i) P from
        integrable_comp_fragment (hlaw i) _]
  have hterm : ∀ i, ∫ ω, diffOfFragment π₁ P₁ S₁ π₂ P₂ S₂ r S i ω ∂P =
      meanDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r := integral_diffOfFragment hlaw
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hk_ne,
    one_mul]

/-- **Variance of the sample mean $\bar{d}_k$**: for $k \ge 1$ i.i.d. fragments from
$(\pi_0, P_0, S_0)$, $\mathbb{E}[(\bar{d}_k - \mu_{12}(r))^2] = \sigma_{12}^2(r) / k$. -/
theorem integral_sampleMean_sub_sq_eq
    {π₀ : ι₀ → ℝ} {P₀ : Matrix ι₀ ι₀ ℝ} {S₀ : Matrix ι₀ κ ℝ}
    {hπ₀0 : ∀ i, 0 ≤ π₀ i} {hπ₀1 : ∑ i, π₀ i = 1}
    {hP₀ : IsStochasticMatrix P₀} {hS₀ : IsStochasticMatrix S₀}
    {π₁ : ι₁ → ℝ} {P₁ : Matrix ι₁ ι₁ ℝ} {S₁ : Matrix ι₁ κ ℝ}
    {π₂ : ι₂ → ℝ} {P₂ : Matrix ι₂ ι₂ ℝ} {S₂ : Matrix ι₂ κ ℝ}
    {r : ℕ} {S : ℕ → Ω → (Fin r → κ)}
    (hindep : iIndepFun S P)
    (hlaw : ∀ i, HasLaw (S i) (hmmFragmentPMF π₀ P₀ S₀ hπ₀0 hπ₀1 hP₀ hS₀ r).toMeasure P)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, (sampleMean
      (fun i ω' ↦ fragmentLikelihoodDiff π₁ P₁ S₁ π₂ P₂ S₂ r (S i ω')) k ω -
        meanDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r) ^ 2 ∂P =
      varianceDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r / k := by
  set d := diffOfFragment π₁ P₁ S₁ π₂ P₂ S₂ r S
  set μ₁₂ := meanDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r
  set σ₁₂_sq := varianceDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmem : ∀ i, MemLp (d i) 2 P := fun i ↦ memLp_comp_fragment (hlaw i) _ 2
  have hindep_d : iIndepFun d P := iIndepFun_comp_fragment hindep _
  have hmean_bar : ∫ ω, sampleMean d k ω ∂P = μ₁₂ := integral_sampleMean_eq hlaw hk
  have hmeas_bar : AEMeasurable (sampleMean d k) P := by
    have hsum : AEMeasurable (∑ i ∈ Finset.range k, d i) P :=
      Finset.aemeasurable_sum _ fun i _ ↦ (hmem i).aemeasurable
    have heq : sampleMean d k = fun ω ↦ (k : ℝ)⁻¹ * (∑ i ∈ Finset.range k, d i) ω := by
      ext ω; simp [sampleMean_def]
    rw [heq]; exact hsum.const_mul _
  have hvar_bar : Var[sampleMean d k; P] = ∫ ω, (sampleMean d k ω - μ₁₂) ^ 2 ∂P := by
    rw [variance_eq_integral hmeas_bar, hmean_bar]
  have hvar_sum : Var[∑ i ∈ Finset.range k, d i; P] = ∑ i ∈ Finset.range k, Var[d i; P] :=
    IndepFun.variance_sum (fun i _ ↦ hmem i) (fun i _ j _ hij ↦ hindep_d.indepFun hij)
  have hvar_each : ∀ i, Var[d i; P] = σ₁₂_sq := fun i ↦ by
    rw [variance_eq_integral (hmem i).aemeasurable]
    have hmean_i : ∫ x, d i x ∂P = μ₁₂ := integral_diffOfFragment hlaw i
    rw [hmean_i]
    exact integral_diffOfFragment_sub_sq hlaw i
  change ∫ ω, (sampleMean d k ω - μ₁₂) ^ 2 ∂P = σ₁₂_sq / k
  rw [← hvar_bar]
  have hbar_eq : sampleMean d k = fun ω ↦ (k : ℝ)⁻¹ * (∑ i ∈ Finset.range k, d i) ω := by
    ext ω; simp [sampleMean_def]
  rw [hbar_eq, variance_const_mul, hvar_sum]
  simp_rw [hvar_each, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hk_ne]

/-- **Central Limit Theorem for $\bar{d}_k$** (Equation `(5)`): when
$\sigma_{12}^2(r) > 0$, $\sqrt{k}(\bar{d}_k - \mu_{12}(r)) / \sigma_{12}(r)$ converges in
distribution to $\mathcal{N}(0, 1)$ as $k \to \infty$. -/
theorem tendstoInDistribution_sampleMean
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {π₀ : ι₀ → ℝ} {P₀ : Matrix ι₀ ι₀ ℝ} {S₀ : Matrix ι₀ κ ℝ}
    {hπ₀0 : ∀ i, 0 ≤ π₀ i} {hπ₀1 : ∑ i, π₀ i = 1}
    {hP₀ : IsStochasticMatrix P₀} {hS₀ : IsStochasticMatrix S₀}
    {π₁ : ι₁ → ℝ} {P₁ : Matrix ι₁ ι₁ ℝ} {S₁ : Matrix ι₁ κ ℝ}
    {π₂ : ι₂ → ℝ} {P₂ : Matrix ι₂ ι₂ ℝ} {S₂ : Matrix ι₂ κ ℝ}
    {r : ℕ} {S : ℕ → Ω → (Fin r → κ)}
    (hindep : iIndepFun S P)
    (hlaw : ∀ i, HasLaw (S i) (hmmFragmentPMF π₀ P₀ S₀ hπ₀0 hπ₀1 hP₀ hS₀ r).toMeasure P)
    (hvar_pos : 0 < varianceDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (k : ℕ) ω ↦ Real.sqrt (k : ℝ) *
        (sampleMean (fun i ω' ↦ fragmentLikelihoodDiff π₁ P₁ S₁ π₂ P₂ S₂ r (S i ω')) k ω -
          meanDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r) /
        Real.sqrt (varianceDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r))
      atTop Z (fun _ ↦ P) P' := by
  set d := diffOfFragment π₁ P₁ S₁ π₂ P₂ S₂ r S
  set μ₁₂ := meanDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r
  set σ₁₂_sq := varianceDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r
  let f : (Fin r → κ) → ℝ :=
    fun s ↦ |fragmentLikelihoodDiff π₁ P₁ S₁ π₂ P₂ S₂ r s - μ₁₂| ^ (3 : ℝ)
  have hint3 : Integrable (fun ω ↦ |d 0 ω - μ₁₂| ^ (2 + (1 : ℝ))) P := by
    have heq : (fun ω ↦ |d 0 ω - μ₁₂| ^ (2 + (1 : ℝ))) = fun ω ↦ f (S 0 ω) := by
      ext ω; norm_num [f, d, diffOfFragment]
    rw [heq]; exact integrable_comp_fragment (hlaw 0) f
  have hlyap : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
      σ₁₂_sq ^ (-(2 + (1 : ℝ)) / 2) * ∫ ω, |d 0 ω - μ₁₂| ^ (2 + (1 : ℝ)) ∂P) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
      have h0 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact h0.congr fun n ↦ by simp [neg_div]
    simpa using (hpow.mul_const (σ₁₂_sq ^ (-(2 + (1 : ℝ)) / 2))).mul_const
      (∫ ω, |d 0 ω - μ₁₂| ^ (2 + (1 : ℝ)) ∂P)
  have hindep_d : ∀ n : ℕ, iIndepFun ((Finset.range (n + 1)).restrict d) P := fun n ↦
    (iIndepFun_comp_fragment hindep
      (fun s ↦ fragmentLikelihoodDiff π₁ P₁ S₁ π₂ P₂ S₂ r s)).precomp
      (g := fun i : Finset.range (n + 1) ↦ (i : ℕ)) Subtype.val_injective
  have hclt_succ := tendstoInDistribution_inv_sqrt_mul_sum_sub_of_lyapunov
    (Y := fun _ ↦ d) (m := fun n ↦ n + 1) (P := fun _ ↦ P)
    (μ := fun _ ↦ μ₁₂) (v := fun _ ↦ σ₁₂_sq) (δ := 1)
    (fun n ↦ Nat.le_add_left 1 n) zero_lt_one hindep_d
    (fun n j _ ↦ identDistrib_comp_fragment hlaw _ j 0)
    (fun _ ↦ integral_diffOfFragment hlaw 0)
    (fun _ ↦ integral_diffOfFragment_sub_sq hlaw 0)
    (fun _ ↦ hvar_pos) (fun _ ↦ hint3) hlyap hZ
  have hcongr : ∀ n : ℕ,
      (fun ω ↦ (√(((n + 1 : ℕ) : ℝ) * σ₁₂_sq))⁻¹ *
        ∑ j ∈ Finset.range (n + 1), (d j ω - μ₁₂)) =
      (fun ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (sampleMean d (n + 1) ω - μ₁₂) / Real.sqrt σ₁₂_sq) := by
    intro n; ext ω
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsqrt_n : Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsum : ∑ j ∈ Finset.range (n + 1), (d j ω - μ₁₂) =
        ((n + 1 : ℕ) : ℝ) * (sampleMean d (n + 1) ω - μ₁₂) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        sampleMean_def]
      field_simp [hn_pos.ne']
    rw [hsum, Real.sqrt_mul hn_pos.le, mul_inv, div_eq_mul_inv]
    calc (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * (Real.sqrt σ₁₂_sq)⁻¹ *
          (((n + 1 : ℕ) : ℝ) * (sampleMean d (n + 1) ω - μ₁₂))
        = (((n + 1 : ℕ) : ℝ) * (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) *
            (sampleMean d (n + 1) ω - μ₁₂) * (Real.sqrt σ₁₂_sq)⁻¹ := by ring
      _ = Real.sqrt ((n + 1 : ℕ) : ℝ) * (sampleMean d (n + 1) ω - μ₁₂) *
            (Real.sqrt σ₁₂_sq)⁻¹ := by
          congr 2
          rw [mul_inv_eq_iff_eq_mul₀ hsqrt_n, Real.mul_self_sqrt hn_pos.le]
  have hclt_shift :
      TendstoInDistribution
        (fun n ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (sampleMean d (n + 1) ω - μ₁₂) / Real.sqrt σ₁₂_sq)
        atTop Z (fun _ ↦ P) P' :=
    hclt_succ.congr (fun n ↦ EventuallyEq.of_eq (hcongr n)) EventuallyEq.rfl
  have hmeas_out : ∀ k : ℕ,
      AEMeasurable (fun ω ↦ Real.sqrt (k : ℝ) * (sampleMean d k ω - μ₁₂) / Real.sqrt σ₁₂_sq) P :=
    fun k ↦ by
      have hmeas_bar : AEMeasurable (sampleMean d k) P := by
        have hsum : AEMeasurable (∑ i ∈ Finset.range k, d i) P :=
          Finset.aemeasurable_sum _ fun i _ ↦ (memLp_comp_fragment (hlaw i) _ 1).aemeasurable
        have heq : sampleMean d k = fun ω ↦ (k : ℝ)⁻¹ * (∑ i ∈ Finset.range k, d i) ω := by
          ext ω; simp [sampleMean_def]
        rw [heq]; exact hsum.const_mul _
      exact ((hmeas_bar.sub_const _).const_mul _).div_const _
  change TendstoInDistribution
    (fun (k : ℕ) ω ↦ Real.sqrt (k : ℝ) * (sampleMean d k ω - μ₁₂) / Real.sqrt σ₁₂_sq)
    atTop Z (fun _ ↦ P) P'
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hmeas_out hZ.aemeasurable]
  intro φ
  rw [← tendsto_add_atTop_iff_nat 1]
  exact ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hclt_shift.forall_aemeasurable hZ.aemeasurable).mp hclt_shift) φ

omit [MeasurableSpace Ω] in
private lemma sampleVariance_eq_mul_sub_sq {d : ℕ → Ω → ℝ} {k : ℕ} (hk : 2 ≤ k) (μ : ℝ) (ω : Ω) :
    sampleVariance d k ω =
      ((k : ℝ) / ((k : ℝ) - 1)) *
        (sampleMean (fun i ω' ↦ (d i ω' - μ) ^ 2) k ω - (sampleMean d k ω - μ) ^ 2) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  have hmean_sub : sampleMean d k ω - μ = (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, (d i ω - μ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sampleMean_def]
    field_simp [hk_ne]
  have hsum_sq : ∑ i ∈ Finset.range k, (d i ω - sampleMean d k ω) ^ 2 =
      (∑ i ∈ Finset.range k, (d i ω - μ) ^ 2) - (k : ℝ) * (sampleMean d k ω - μ) ^ 2 := by
    have hterm : ∀ i ∈ Finset.range k,
        (d i ω - sampleMean d k ω) ^ 2 =
          (d i ω - μ) ^ 2 - 2 * (sampleMean d k ω - μ) * (d i ω - μ) +
            (sampleMean d k ω - μ) ^ 2 := fun i _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_z : ∑ i ∈ Finset.range k, (d i ω - μ) = (k : ℝ) * (sampleMean d k ω - μ) := by
      rw [hmean_sub]; field_simp [hk_ne]
    rw [hsum_z]; ring
  rw [sampleVariance_def, hsum_sq]
  simp_rw [sampleMean_def]
  field_simp [hk_ne, hk1_ne]

/-- **Consistency of the sample variance $\hat{S}_d^2(k)$**: as $k \to \infty$,
$\hat{S}_d^2(k) \xrightarrow{P} \sigma_{12}^2(r)$. -/
theorem tendsto_prob_sampleVariance
    {π₀ : ι₀ → ℝ} {P₀ : Matrix ι₀ ι₀ ℝ} {S₀ : Matrix ι₀ κ ℝ}
    {hπ₀0 : ∀ i, 0 ≤ π₀ i} {hπ₀1 : ∑ i, π₀ i = 1}
    {hP₀ : IsStochasticMatrix P₀} {hS₀ : IsStochasticMatrix S₀}
    {π₁ : ι₁ → ℝ} {P₁ : Matrix ι₁ ι₁ ℝ} {S₁ : Matrix ι₁ κ ℝ}
    {π₂ : ι₂ → ℝ} {P₂ : Matrix ι₂ ι₂ ℝ} {S₂ : Matrix ι₂ κ ℝ}
    {r : ℕ} {S : ℕ → Ω → (Fin r → κ)}
    (hindep : iIndepFun S P)
    (hlaw : ∀ i, HasLaw (S i) (hmmFragmentPMF π₀ P₀ S₀ hπ₀0 hπ₀1 hP₀ hS₀ r).toMeasure P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun k ↦ P.real {ω | ε ≤
        |sampleVariance
          (fun i ω' ↦ fragmentLikelihoodDiff π₁ P₁ S₁ π₂ P₂ S₂ r (S i ω')) k ω -
          varianceDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r|})
      atTop (𝓝 0) := by
  set d := diffOfFragment π₁ P₁ S₁ π₂ P₂ S₂ r S
  set μ₁₂ := meanDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r
  set σ₁₂_sq := varianceDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r
  let g : (Fin r → κ) → ℝ := fun s ↦ (fragmentLikelihoodDiff π₁ P₁ S₁ π₂ P₂ S₂ r s - μ₁₂) ^ 2
  set W : ℕ → Ω → ℝ := fun i ω ↦ g (S i ω)
  have hmem_d : ∀ i, MemLp (d i) 2 P := fun i ↦ memLp_comp_fragment (hlaw i) _ 2
  have hmem_W : ∀ i, MemLp (W i) 2 P := fun i ↦ memLp_comp_fragment (hlaw i) g 2
  have hindep_W : iIndepFun W P := iIndepFun_comp_fragment hindep g
  have hW_mean : ∀ i, ∫ ω, W i ω ∂P = σ₁₂_sq := fun i ↦ by
    simpa only [W, g, d, diffOfFragment] using integral_diffOfFragment_sub_sq hlaw i
  have hσ_nonneg : 0 ≤ σ₁₂_sq := by
    rw [← hW_mean 0]
    exact integral_nonneg fun ω ↦ sq_nonneg _
  have hW_var_eq : ∀ i, Var[W i; P] = Var[W 0; P] := fun i ↦ by
    have hid := identDistrib_comp_fragment hlaw g i 0
    have hid2 := hid.comp (u := fun x : ℝ ↦ (x - ∫ ω, W 0 ω ∂P) ^ 2)
      ((measurable_id.sub_const _).pow_const 2)
    rw [variance_eq_integral (hmem_W i).aemeasurable,
      variance_eq_integral (hmem_W 0).aemeasurable, hid.integral_eq]
    exact hid2.integral_eq
  have hA_tendsto : ∀ η > 0,
      Tendsto (fun k ↦ P.real {ω | η ≤ |sampleMean W k ω - σ₁₂_sq|}) atTop (𝓝 0) := by
    intro η hη
    have hupper : Tendsto (fun k : ℕ ↦ (Var[W 0; P] / η ^ 2) * (k : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Var[W 0; P] / η ^ 2)).mul
        tendsto_inv_atTop_nhds_zero_nat
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmem_A : MemLp (sampleMean W k) 2 P := by
      have hsum : MemLp (∑ i ∈ Finset.range k, W i) 2 P :=
        memLp_finsetSum' _ fun i _ ↦ hmem_W i
      have heq : sampleMean W k = (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, W i := by
        ext ω; simp [sampleMean_def]
      rw [heq]; exact hsum.const_smul _
    have hmean_A : ∫ ω, sampleMean W k ω ∂P = σ₁₂_sq := by
      simp_rw [sampleMean_def]
      rw [integral_const_mul,
        MeasureTheory.integral_finsetSum _ fun i _ ↦ (hmem_W i).integrable one_le_two]
      simp_rw [hW_mean, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hk_ne, one_mul]
    have hvar_A : Var[sampleMean W k; P] = Var[W 0; P] * (k : ℝ)⁻¹ := by
      have heq : sampleMean W k = fun ω ↦ (k : ℝ)⁻¹ * (∑ i ∈ Finset.range k, W i) ω := by
        ext ω; simp [sampleMean_def]
      rw [heq, variance_const_mul,
        IndepFun.variance_sum (fun i _ ↦ hmem_W i) (fun i _ j _ hij ↦ hindep_W.indepFun hij)]
      simp_rw [hW_var_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hk_ne]
    have hcheb := meas_ge_le_variance_div_sq (μ := P) hmem_A hη
    rw [hmean_A, hvar_A] at hcheb
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (variance_nonneg _ _) (by positivity))
      (sq_nonneg _))] at hreal
    simpa [Measure.real, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hreal
  have hB_tendsto : ∀ η > 0,
      Tendsto (fun k ↦ P.real {ω | η ≤ (sampleMean d k ω - μ₁₂) ^ 2}) atTop (𝓝 0) := by
    intro η hη
    have hupper : Tendsto (fun k : ℕ ↦ (σ₁₂_sq / η) * (k : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := σ₁₂_sq / η)).mul tendsto_inv_atTop_nhds_zero_nat
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have hmem_B : MemLp (sampleMean d k) 2 P := by
      have hsum : MemLp (∑ i ∈ Finset.range k, d i) 2 P :=
        memLp_finsetSum' _ fun i _ ↦ hmem_d i
      have heq : sampleMean d k = (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, d i := by
        ext ω; simp [sampleMean_def]
      rw [heq]; exact hsum.const_smul _
    have hmean_B : ∫ ω, sampleMean d k ω ∂P = μ₁₂ := integral_sampleMean_eq hlaw hk
    have hvar_B : Var[sampleMean d k; P] = σ₁₂_sq / k := by
      rw [variance_eq_integral hmem_B.aemeasurable, hmean_B]
      exact integral_sampleMean_sub_sq_eq hindep hlaw hk
    have hcheb := meas_ge_le_variance_div_sq (μ := P) hmem_B (Real.sqrt_pos.mpr hη)
    rw [hmean_B, hvar_B, Real.sq_sqrt hη.le] at hcheb
    have hsub : {ω | η ≤ (sampleMean d k ω - μ₁₂) ^ 2} ⊆
        {ω | Real.sqrt η ≤ |sampleMean d k ω - μ₁₂|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rwa [← Real.sqrt_sq_eq_abs, Real.sqrt_le_sqrt_iff (sq_nonneg _)]
    have hreal := (measureReal_mono hsub).trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb)
    have hnonneg_rhs : 0 ≤ σ₁₂_sq / (k : ℝ) / η :=
      div_nonneg (div_nonneg hσ_nonneg (Nat.cast_nonneg _)) hη.le
    rw [ENNReal.toReal_ofReal hnonneg_rhs] at hreal
    simpa [Measure.real, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hreal
  have hc_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) - 1)) atTop (𝓝 1) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_inv_atTop_nhds_zero_nat
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hn_ne]
    ring
  have hc_bias : Tendsto (fun k : ℕ ↦ (((k : ℝ) / ((k : ℝ) - 1)) - 1) * σ₁₂_sq) atTop (𝓝 0) := by
    simpa using (hc_lim.sub_const 1).mul_const σ₁₂_sq
  have hsum_lim := (hA_tendsto (ε / 6) (by linarith)).add (hB_tendsto (ε / 6) (by linarith))
  rw [add_zero] at hsum_lim
  refine squeeze_zero_norm' ?_ hsum_lim
  filter_upwards [eventually_ge_atTop 2,
    hc_lim.eventually (Metric.ball_mem_nhds 1 zero_lt_one),
    hc_bias.eventually (Metric.ball_mem_nhds 0 (by linarith : 0 < ε / 3))] with k hk hck hbias
  rw [Real.norm_of_nonneg measureReal_nonneg]
  rw [Real.dist_eq] at hck hbias
  rw [sub_zero] at hbias
  have hck_abs : |(k : ℝ) / ((k : ℝ) - 1)| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub ((k : ℝ) / ((k : ℝ) - 1)) 1
    simp only [abs_one] at this; linarith
  have hsub : {ω | ε ≤ |sampleVariance d k ω - σ₁₂_sq|} ⊆
      {ω | ε / 6 ≤ |sampleMean W k ω - σ₁₂_sq|} ∪
        {ω | ε / 6 ≤ (sampleMean d k ω - μ₁₂) ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hboth
    have hdecomp : sampleVariance d k ω - σ₁₂_sq =
        ((k : ℝ) / ((k : ℝ) - 1)) * (sampleMean W k ω - σ₁₂_sq) -
          ((k : ℝ) / ((k : ℝ) - 1)) * (sampleMean d k ω - μ₁₂) ^ 2 +
          (((k : ℝ) / ((k : ℝ) - 1)) - 1) * σ₁₂_sq := by
      rw [sampleVariance_eq_mul_sub_sq hk μ₁₂ ω]
      dsimp only [W, g, d, diffOfFragment]; ring
    have habs_bound : |sampleVariance d k ω - σ₁₂_sq| < ε := by
      rw [hdecomp]
      calc |((k : ℝ) / ((k : ℝ) - 1)) * (sampleMean W k ω - σ₁₂_sq) -
            ((k : ℝ) / ((k : ℝ) - 1)) * (sampleMean d k ω - μ₁₂) ^ 2 +
            (((k : ℝ) / ((k : ℝ) - 1)) - 1) * σ₁₂_sq|
          ≤ |((k : ℝ) / ((k : ℝ) - 1)) * (sampleMean W k ω - σ₁₂_sq)| +
              |((k : ℝ) / ((k : ℝ) - 1)) * (sampleMean d k ω - μ₁₂) ^ 2| +
              |(((k : ℝ) / ((k : ℝ) - 1)) - 1) * σ₁₂_sq| := by
            calc _ ≤ |((k : ℝ) / ((k : ℝ) - 1)) * (sampleMean W k ω - σ₁₂_sq) -
                      ((k : ℝ) / ((k : ℝ) - 1)) * (sampleMean d k ω - μ₁₂) ^ 2| +
                    |(((k : ℝ) / ((k : ℝ) - 1)) - 1) * σ₁₂_sq| := abs_add_le _ _
              _ ≤ _ := by gcongr; exact abs_sub _ _
        _ = |(k : ℝ) / ((k : ℝ) - 1)| * |sampleMean W k ω - σ₁₂_sq| +
              |(k : ℝ) / ((k : ℝ) - 1)| * (sampleMean d k ω - μ₁₂) ^ 2 +
              |(((k : ℝ) / ((k : ℝ) - 1)) - 1) * σ₁₂_sq| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (sampleMean d k ω - μ₁₂))]
        _ ≤ 2 * |sampleMean W k ω - σ₁₂_sq| + 2 * (sampleMean d k ω - μ₁₂) ^ 2 +
              |(((k : ℝ) / ((k : ℝ) - 1)) - 1) * σ₁₂_sq| := by gcongr
        _ < 2 * (ε / 6) + 2 * (ε / 6) + ε / 3 := by linarith [hboth.1, hboth.2, hbias]
        _ = ε := by ring
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Asymptotic normality of the Studentized $Z$-statistic under $H_0$** (Equation `(8)`):
under the null hypothesis $H_0 : \mu_1(r) = \mu_2(r)$ and
$\sigma_{12}^2(r) > 0$, $Z(k) = \bar{d}_k / (\hat{S}_d(k) / \sqrt{k})$ converges in distribution
to $\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_fragmentZStat_null
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {π₀ : ι₀ → ℝ} {P₀ : Matrix ι₀ ι₀ ℝ} {S₀ : Matrix ι₀ κ ℝ}
    {hπ₀0 : ∀ i, 0 ≤ π₀ i} {hπ₀1 : ∑ i, π₀ i = 1}
    {hP₀ : IsStochasticMatrix P₀} {hS₀ : IsStochasticMatrix S₀}
    {π₁ : ι₁ → ℝ} {P₁ : Matrix ι₁ ι₁ ℝ} {S₁ : Matrix ι₁ κ ℝ}
    {π₂ : ι₂ → ℝ} {P₂ : Matrix ι₂ ι₂ ℝ} {S₂ : Matrix ι₂ κ ℝ}
    {r : ℕ} {S : ℕ → Ω → (Fin r → κ)}
    (hindep : iIndepFun S P)
    (hlaw : ∀ i, HasLaw (S i) (hmmFragmentPMF π₀ P₀ S₀ hπ₀0 hπ₀1 hP₀ hS₀ r).toMeasure P)
    (hH0 : expectedFragmentLikelihood π₀ P₀ S₀ π₁ P₁ S₁ r =
      expectedFragmentLikelihood π₀ P₀ S₀ π₂ P₂ S₂ r)
    (hvar_pos : 0 < varianceDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun k ω ↦ fragmentZStat
        (fun i ω' ↦ fragmentLikelihoodDiff π₁ P₁ S₁ π₂ P₂ S₂ r (S i ω')) k ω)
      atTop Z (fun _ ↦ P) P' := by
  set d := diffOfFragment π₁ P₁ S₁ π₂ P₂ S₂ r S
  set σ₁₂_sq := varianceDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r
  set c : ℝ := Real.sqrt σ₁₂_sq
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hvar_pos
  have hc_sq : c ^ 2 = σ₁₂_sq := Real.sq_sqrt hvar_pos.le
  have hμ0 : meanDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r = 0 := sub_eq_zero.mpr hH0
  have hclt0 := tendstoInDistribution_sampleMean hindep hlaw hvar_pos hZ
  simp_rw [hμ0, sub_zero] at hclt0
  have hX_clt : TendstoInDistribution (fun (k : ℕ) ω ↦ Real.sqrt (k : ℝ) * sampleMean d k ω) atTop
      (fun ω' ↦ c * Z ω') (fun _ ↦ P) P' := by
    have hcomp := hclt0.continuous_comp (g := fun x : ℝ ↦ c * x)
      (continuous_const.mul continuous_id)
    refine hcomp.congr (fun k ↦ EventuallyEq.of_eq (funext fun ω ↦ ?_)) EventuallyEq.rfl
    change c * (Real.sqrt (k : ℝ) * sampleMean d k ω / c) = Real.sqrt (k : ℝ) * sampleMean d k ω
    exact mul_div_cancel₀ _ hc_pos.ne'
  have hcZ_law : HasLaw (fun ω' ↦ c * Z ω') (gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩) P' := by
    have hmul := gaussianReal_const_mul hZ c
    have hv : NNReal.mk (c ^ 2) (sq_nonneg c) * 1 = ⟨c ^ 2, sq_nonneg c⟩ := by
      ext; simp; rfl
    rwa [mul_zero, hv] at hmul
  have hs_aem : ∀ k, AEMeasurable (fun ω ↦ Real.sqrt (sampleVariance d k ω)) P := by
    intro k
    have hmeas_d : ∀ i, AEMeasurable (d i) P := fun i ↦
      (memLp_comp_fragment (hlaw i) _ 1).aemeasurable
    have hmeas_bar : AEMeasurable (sampleMean d k) P := by
      have hsum : AEMeasurable (∑ i ∈ Finset.range k, d i) P :=
        Finset.aemeasurable_sum _ fun i _ ↦ hmeas_d i
      have heq : sampleMean d k = fun ω ↦ (k : ℝ)⁻¹ * (∑ i ∈ Finset.range k, d i) ω := by
        ext ω; simp [sampleMean_def]
      rw [heq]; exact hsum.const_mul _
    have hmeas_var : AEMeasurable (sampleVariance d k) P := by
      have hsum : AEMeasurable (∑ i ∈ Finset.range k, (d i - sampleMean d k) ^ 2) P :=
        Finset.aemeasurable_sum _ fun i _ ↦ ((hmeas_d i).sub hmeas_bar).pow_const 2
      have heq : sampleVariance d k = fun ω ↦
          ((k : ℝ) - 1)⁻¹ * (∑ i ∈ Finset.range k, (d i - sampleMean d k) ^ 2) ω := by
        ext ω; simp [sampleVariance_def]
      rw [heq]; exact hsum.const_mul _
    exact hmeas_var.sqrt
  have hs_conv : ∀ ε > 0,
      Tendsto (fun k ↦ P.real {ω | ε ≤ |Real.sqrt (sampleVariance d k ω) - c|}) atTop (𝓝 0) := by
    intro ε hε
    have hvar_conv := tendsto_prob_sampleVariance
      (π₁ := π₁) (P₁ := P₁) (S₁ := S₁) (π₂ := π₂) (P₂ := P₂) (S₂ := S₂)
      hindep hlaw (mul_pos hε hc_pos)
    refine squeeze_zero_norm' ?_ hvar_conv
    filter_upwards [eventually_ge_atTop 2] with k hk
    rw [Real.norm_of_nonneg measureReal_nonneg]
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hv_nonneg : 0 ≤ sampleVariance d k ω := by
      rw [sampleVariance_def]
      refine mul_nonneg (inv_nonneg.mpr ?_) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
      linarith
    have hdiff : sampleVariance d k ω - σ₁₂_sq =
        (Real.sqrt (sampleVariance d k ω) - c) * (Real.sqrt (sampleVariance d k ω) + c) := by
      rw [← hc_sq]; nlinarith [Real.sq_sqrt hv_nonneg]
    have hplus_pos : 0 < Real.sqrt (sampleVariance d k ω) + c :=
      by linarith [Real.sqrt_nonneg (sampleVariance d k ω)]
    calc ε * c ≤ |Real.sqrt (sampleVariance d k ω) - c| * c := by gcongr
      _ ≤ |Real.sqrt (sampleVariance d k ω) - c| * (Real.sqrt (sampleVariance d k ω) + c) := by
          gcongr; linarith [Real.sqrt_nonneg (sampleVariance d k ω)]
      _ = |Real.sqrt (sampleVariance d k ω) - c| * |Real.sqrt (sampleVariance d k ω) + c| := by
          rw [abs_of_pos hplus_pos]
      _ = |sampleVariance d k ω - σ₁₂_sq| := by rw [← abs_mul, ← hdiff]
  have hstud := tendstoInDistribution_div_gaussianReal_std hc_pos hX_clt hcZ_law hZ hs_aem hs_conv
  refine hstud.congr (fun k ↦ EventuallyEq.of_eq (funext fun ω ↦ ?_)) EventuallyEq.rfl
  change Real.sqrt (k : ℝ) * sampleMean d k ω / Real.sqrt (sampleVariance d k ω) =
    fragmentZStat d k ω
  rw [fragmentZStat_def, div_div_eq_mul_div, mul_comm (sampleMean d k ω)]

end SamplingAsymptotics

section SpectralAsymptotics

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing

private lemma matrix_pow_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : ∀ p q, 0 ≤ W p q) :
    ∀ r : ℕ, ∀ p q, 0 ≤ (W ^ r) p q
  | 0, p, q => by
    simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | r + 1, p, q => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (matrix_pow_nonneg hW r p a) (hW a q)

private lemma matrix_map_ofReal_pow {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℝ) : ∀ k : ℕ, (W.map Complex.ofReal) ^ k = (W ^ k).map Complex.ofReal
  | 0 => by
    ext i j
    by_cases h : i = j <;> simp [h]
  | k + 1 => by
    rw [pow_succ, pow_succ, matrix_map_ofReal_pow W k]
    ext i j
    simp [Matrix.mul_apply]

private lemma norm_map_ofReal {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    ‖A.map Complex.ofReal‖ = ‖A‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ext
  simp

/-- **Complex spectral radius vs. real Gelfand radius**: under the $L^\infty$ matrix operator norm,
the real Perron root $\rho(W)$ (`Matrix.perronRoot W`, defined as the complex spectral radius of
$W$) coincides with `gelfandRadius W`. -/
theorem gelfandRadius_eq_perronRoot {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℝ) :
    gelfandRadius W = Matrix.perronRoot W := by
  rw [Matrix.perronRoot_eq_gelfandRadius W]
  refine tendsto_nhds_unique (tendsto_gelfandRadius W) ?_
  have heq : (fun k : ℕ ↦ ‖W ^ k‖ ^ (k : ℝ)⁻¹) =
      fun k : ℕ ↦ ‖(W.map Complex.ofReal) ^ k‖ ^ (k : ℝ)⁻¹ := by
    ext k
    rw [matrix_map_ofReal_pow, norm_map_ofReal]
  rw [heq]
  exact tendsto_gelfandRadius (W.map Complex.ofReal)

private lemma row_sum_le_linfty_norm {n : Type*} [Fintype n] (A : Matrix n n ℝ) (p : n) :
    ∑ q : n, |A p q| ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hle : (∑ q : n, ‖A p q‖₊) ≤ Finset.univ.sup fun i : n ↦ ∑ q : n, ‖A i q‖₊ :=
    Finset.le_sup (f := fun i : n ↦ ∑ q : n, ‖A i q‖₊) (Finset.mem_univ p)
  have hcast : (∑ q : n, |A p q|) = ((∑ q : n, ‖A p q‖₊ : ℝ≥0) : ℝ) := by
    push_cast; simp only [Real.norm_eq_abs]
  rw [hcast]
  exact_mod_cast hle

/-- **Upper bound on $\mu_j(r) = (u^\top W_j^r)\mathbf{1}$ by the $L^\infty$ operator norm**:
for any entrywise nonnegative matrix $W$ and probability vector $u$,
$0 \le (u^\top W^r)\mathbf{1} \le \|W^r\|_\infty$. -/
theorem quadForm_le_norm_pow
    {ι₀ ιⱼ : Type*} [Fintype ι₀] [Fintype ιⱼ] [DecidableEq ι₀] [DecidableEq ιⱼ]
    {u : ι₀ × ιⱼ → ℝ} {W : Matrix (ι₀ × ιⱼ) (ι₀ × ιⱼ) ℝ}
    (hu0 : ∀ p, 0 ≤ u p) (hu1 : ∑ p, u p = 1) (hW : ∀ p q, 0 ≤ W p q) (r : ℕ) :
    0 ≤ (u ᵥ* (W ^ r)) ⬝ᵥ 1 ∧ (u ᵥ* (W ^ r)) ⬝ᵥ 1 ≤ ‖W ^ r‖ := by
  have hWr : ∀ p q, 0 ≤ (W ^ r) p q := matrix_pow_nonneg hW r
  have hquad_eq : (u ᵥ* (W ^ r)) ⬝ᵥ 1 = ∑ p, u p * ∑ q, (W ^ r) p q := by
    simp only [dotProduct, vecMul, Pi.one_apply, mul_one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hquad_eq]
  refine ⟨Finset.sum_nonneg fun p _ ↦ mul_nonneg (hu0 p) (Finset.sum_nonneg fun q _ ↦ hWr p q), ?_⟩
  calc ∑ p, u p * ∑ q, (W ^ r) p q
      ≤ ∑ p, u p * ‖W ^ r‖ := by
        refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (hu0 p)
        have hrow := row_sum_le_linfty_norm (W ^ r) p
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hWr p _)] using hrow
    _ = ‖W ^ r‖ := by rw [← Finset.sum_mul, hu1, one_mul]

/-- **Asymptotic upper bound by the spectral radius $\rho(W)$**: for every $\varepsilon > 0$,
eventually $((u^\top W^r)\mathbf{1})^{1/r} \le \rho(W) + \varepsilon$. -/
theorem eventually_rpow_quadForm_le_perronRoot
    {ι₀ ιⱼ : Type*} [Fintype ι₀] [Fintype ιⱼ] [DecidableEq ι₀] [DecidableEq ιⱼ]
    {u : ι₀ × ιⱼ → ℝ} {W : Matrix (ι₀ × ιⱼ) (ι₀ × ιⱼ) ℝ}
    (hu0 : ∀ p, 0 ≤ u p) (hu1 : ∑ p, u p = 1) (hW : ∀ p q, 0 ≤ W p q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ((u ᵥ* (W ^ r)) ⬝ᵥ 1) ^ (r : ℝ)⁻¹ ≤ Matrix.perronRoot W + ε := by
  rw [← gelfandRadius_eq_perronRoot W]
  filter_upwards [(tendsto_gelfandRadius W).eventually_le_const (lt_add_of_pos_right _ hε),
    eventually_ge_atTop 1] with r hr hr1
  obtain ⟨hnonneg, hle⟩ := quadForm_le_norm_pow hu0 hu1 hW r
  have hr_pos : (0 : ℝ) < (r : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  exact (Real.rpow_le_rpow hnonneg hle hr_pos.le).trans hr

/-- **Exact exponential growth/decay rate for primitive $W_j$** (Subsection 4.1): when $W$ is
primitive (`Matrix.IsPrimitive W`) and $u > 0$,
$((u^\top W^r)\mathbf{1})^{1/r} \to \rho(W)$ as $r \to \infty$. -/
theorem tendsto_rpow_quadForm_of_isPrimitive
    {ι₀ ιⱼ : Type*} [Fintype ι₀] [Fintype ιⱼ] [DecidableEq ι₀] [DecidableEq ιⱼ]
    [Nonempty (ι₀ × ιⱼ)] {u : ι₀ × ιⱼ → ℝ} {W : Matrix (ι₀ × ιⱼ) (ι₀ × ιⱼ) ℝ}
    (hu0 : ∀ p, 0 < u p) (hprim : W.IsPrimitive) :
    Tendsto (fun r : ℕ ↦ ((u ᵥ* (W ^ r)) ⬝ᵥ 1) ^ (r : ℝ)⁻¹) atTop (𝓝 (Matrix.perronRoot W)) := by
  obtain ⟨c, hc1, hc⟩ := hprim.exists_vecMul_pow_sum_between hu0
  have hc_pos : 0 < c := by positivity
  have hrho_pos : 0 < Matrix.perronRoot W :=
    Matrix.perronRoot_pos_of_isIrreducible hprim.isIrreducible
  have hquad_eq : ∀ r : ℕ, (u ᵥ* (W ^ r)) ⬝ᵥ 1 = ∑ j, (u ᵥ* (W ^ r)) j := fun r ↦ by
    simp [dotProduct]
  simp_rw [hquad_eq]
  have hlow_lim : Tendsto (fun r : ℕ ↦ (c⁻¹) ^ (r : ℝ)⁻¹ * Matrix.perronRoot W)
      atTop (𝓝 (1 * Matrix.perronRoot W)) := by
    have hc1' : Tendsto (fun r : ℕ ↦ (c⁻¹) ^ (r : ℝ)⁻¹) atTop (𝓝 ((c⁻¹) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow (inv_ne_zero hc_pos.ne')).tendsto.comp
        tendsto_inv_atTop_nhds_zero_nat
    rw [Real.rpow_zero] at hc1'
    exact hc1'.mul_const _
  have hhigh_lim : Tendsto (fun r : ℕ ↦ c ^ (r : ℝ)⁻¹ * Matrix.perronRoot W)
      atTop (𝓝 (1 * Matrix.perronRoot W)) := by
    have hc2' : Tendsto (fun r : ℕ ↦ c ^ (r : ℝ)⁻¹) atTop (𝓝 (c ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hc_pos.ne').tendsto.comp tendsto_inv_atTop_nhds_zero_nat
    rw [Real.rpow_zero] at hc2'
    exact hc2'.mul_const _
  rw [one_mul] at hlow_lim hhigh_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with r hr1
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hr_inv : (0 : ℝ) < (r : ℝ)⁻¹ := inv_pos.mpr hr_pos
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    have hlow_eq : (c⁻¹) ^ (r : ℝ)⁻¹ * Matrix.perronRoot W =
        (c⁻¹ * Matrix.perronRoot W ^ r) ^ (r : ℝ)⁻¹ := by
      rw [Real.mul_rpow (inv_nonneg.mpr hc_pos.le) (pow_nonneg hrho_pos.le _),
        ← Real.rpow_natCast (Matrix.perronRoot W) r,
        ← Real.rpow_mul hrho_pos.le, mul_inv_cancel₀ hr_ne, Real.rpow_one]
    rw [hlow_eq]
    exact Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hc_pos.le) (pow_nonneg hrho_pos.le _))
      (hc r).1 hr_inv.le
  · filter_upwards [eventually_ge_atTop 1] with r hr1
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hr_inv : (0 : ℝ) < (r : ℝ)⁻¹ := inv_pos.mpr hr_pos
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    have hsum_nn : 0 ≤ ∑ j, (u ᵥ* (W ^ r)) j :=
      (mul_nonneg (inv_nonneg.mpr hc_pos.le) (pow_nonneg hrho_pos.le _)).trans (hc r).1
    have hhigh_eq : c ^ (r : ℝ)⁻¹ * Matrix.perronRoot W =
        (c * Matrix.perronRoot W ^ r) ^ (r : ℝ)⁻¹ := by
      rw [Real.mul_rpow hc_pos.le (pow_nonneg hrho_pos.le _),
        ← Real.rpow_natCast (Matrix.perronRoot W) r,
        ← Real.rpow_mul hrho_pos.le, mul_inv_cancel₀ hr_ne, Real.rpow_one]
    rw [hhigh_eq]
    exact Real.rpow_le_rpow hsum_nn (hc r).2 hr_inv.le

/-- **Existence of the dominance threshold $r^*$** (Abstract): if $\rho(W_2) < \rho(W_1)$ with
$W_1$ primitive and $u_1 > 0$, there exists $r^* \in \mathbb{N}$ such that
$\mu_2(r) = (u_2^\top W_2^r)\mathbf{1} < (u_1^\top W_1^r)\mathbf{1} = \mu_1(r)$ for all
$r \ge r^*$. -/
theorem exists_threshold_quadForm_gt
    {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]
    [Nonempty ι₀] [Nonempty ι₁]
    {u₁ : ι₀ × ι₁ → ℝ} {W₁ : Matrix (ι₀ × ι₁) (ι₀ × ι₁) ℝ}
    {u₂ : ι₀ × ι₂ → ℝ} {W₂ : Matrix (ι₀ × ι₂) (ι₀ × ι₂) ℝ}
    (hrho : Matrix.perronRoot W₂ < Matrix.perronRoot W₁)
    (hu₁0 : ∀ p, 0 < u₁ p) (hprim₁ : W₁.IsPrimitive)
    (hu₂0 : ∀ p, 0 ≤ u₂ p) (hu₂1 : ∑ p, u₂ p = 1) (hW₂ : ∀ p q, 0 ≤ W₂ p q) :
    ∃ rStar : ℕ, ∀ r ≥ rStar, (u₂ ᵥ* (W₂ ^ r)) ⬝ᵥ 1 < (u₁ ᵥ* (W₁ ^ r)) ⬝ᵥ 1 := by
  let ε : ℝ := (Matrix.perronRoot W₁ - Matrix.perronRoot W₂) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  let a : ℝ := Matrix.perronRoot W₂ + ε
  let b : ℝ := Matrix.perronRoot W₁ - ε
  have ha_pos : 0 < a := by
    have := Matrix.perronRoot_nonneg W₂
    dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b, ε]; linarith
  have h2_ev := eventually_rpow_quadForm_le_perronRoot hu₂0 hu₂1 hW₂ hε
  have h1_ev := (tendsto_rpow_quadForm_of_isPrimitive hu₁0 hprim₁).eventually_const_lt
    (show b < Matrix.perronRoot W₁ by dsimp [b]; linarith)
  rw [eventually_atTop] at h2_ev h1_ev
  obtain ⟨N₂, hN₂⟩ := h2_ev
  obtain ⟨N₁, hN₁⟩ := h1_ev
  refine ⟨max (max N₁ N₂) 1, fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_right _ _).trans hr
  have hr_ne : r ≠ 0 := by omega
  have hrN₁ : N₁ ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hrN₂ : N₂ ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  obtain ⟨hq₂_nonneg, _⟩ := quadForm_le_norm_pow hu₂0 hu₂1 hW₂ r
  have hq₁_nonneg : 0 ≤ (u₁ ᵥ* (W₁ ^ r)) ⬝ᵥ 1 := by
    have hWr₁ : ∀ p q, 0 ≤ (W₁ ^ r) p q := matrix_pow_nonneg hprim₁.nonneg r
    simp only [dotProduct, vecMul, Pi.one_apply, mul_one]
    exact Finset.sum_nonneg fun q _ ↦
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (hu₁0 p).le (hWr₁ p q)
  have h2_pow : (u₂ ᵥ* (W₂ ^ r)) ⬝ᵥ 1 ≤ a ^ r := by
    calc (u₂ ᵥ* (W₂ ^ r)) ⬝ᵥ 1
        = (((u₂ ᵥ* (W₂ ^ r)) ⬝ᵥ 1) ^ (r : ℝ)⁻¹) ^ r :=
          (Real.rpow_inv_natCast_pow hq₂_nonneg hr_ne).symm
      _ ≤ a ^ r := pow_le_pow_left₀ (Real.rpow_nonneg hq₂_nonneg _) (hN₂ r hrN₂) r
  have h1_pow : b ^ r < (u₁ ᵥ* (W₁ ^ r)) ⬝ᵥ 1 := by
    calc b ^ r
        < (((u₁ ᵥ* (W₁ ^ r)) ⬝ᵥ 1) ^ (r : ℝ)⁻¹) ^ r :=
          pow_lt_pow_left₀ (hN₁ r hrN₁) (ha_pos.le.trans hab.le) hr_ne
      _ = (u₁ ᵥ* (W₁ ^ r)) ⬝ᵥ 1 := Real.rpow_inv_natCast_pow hq₁_nonneg hr_ne
  exact h2_pow.trans_lt ((pow_le_pow_left₀ ha_pos.le hab.le r).trans_lt h1_pow)

private lemma kronVec_nonneg {ι₀ ι₁ : Type*} {π₀ : ι₀ → ℝ} {π₁ : ι₁ → ℝ}
    (hπ₀ : ∀ i, 0 ≤ π₀ i) (hπ₁ : ∀ j, 0 ≤ π₁ j) (p : ι₀ × ι₁) :
    0 ≤ kronVec π₀ π₁ p :=
  mul_nonneg (hπ₀ p.1) (hπ₁ p.2)

private lemma sum_kronVec {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    {π₀ : ι₀ → ℝ} {π₁ : ι₁ → ℝ} (hπ₀1 : ∑ i, π₀ i = 1) (hπ₁1 : ∑ j, π₁ j = 1) :
    ∑ p : ι₀ × ι₁, kronVec π₀ π₁ p = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [kronVec_apply, ← Finset.mul_sum, hπ₁1, mul_one, hπ₀1]

private lemma kroneckerTransitionWeight_nonneg {ι₀ ι₁ κ : Type*}
    [Fintype ι₀] [Fintype ι₁] [Fintype κ] [DecidableEq ι₀] [DecidableEq ι₁]
    {P₀ : Matrix ι₀ ι₀ ℝ} {S₀ : Matrix ι₀ κ ℝ} {Pⱼ : Matrix ι₁ ι₁ ℝ} {Sⱼ : Matrix ι₁ κ ℝ}
    (hP₀ : ∀ i j, 0 ≤ P₀ i j) (hS₀ : ∀ i m, 0 ≤ S₀ i m)
    (hPⱼ : ∀ i j, 0 ≤ Pⱼ i j) (hSⱼ : ∀ i m, 0 ≤ Sⱼ i m)
    (p q : ι₀ × ι₁) :
    0 ≤ kroneckerTransitionWeight P₀ S₀ Pⱼ Sⱼ p q := by
  rw [kroneckerTransitionWeight_def, Matrix.mul_diagonal, Matrix.kronecker_apply,
    emissionOverlapGram_apply]
  exact mul_nonneg (mul_nonneg (hP₀ p.1 q.1) (hPⱼ p.2 q.2))
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hSⱼ q.2 m) (hS₀ q.1 m))

/-- **Asymptotic upper bound on $\mu_j(r)$ by $\rho(W_j)$** (Subsection 4.1): for stochastic true
and candidate models, eventually $\mu_j(r)^{1/r} \le \rho(W_j) + \varepsilon$ where
$W_j = (P_0 \otimes P_j)\,\mathrm{Diag}(\mathrm{vec}(S_j S_0^\top))$. -/
theorem eventually_rpow_expectedFragmentLikelihood_le_perronRoot
    {ι₀ ιⱼ κ : Type*} [Fintype ι₀] [Fintype ιⱼ] [Fintype κ]
    [DecidableEq ι₀] [DecidableEq ιⱼ]
    {π₀ : ι₀ → ℝ} {P₀ : Matrix ι₀ ι₀ ℝ} {S₀ : Matrix ι₀ κ ℝ}
    {πⱼ : ιⱼ → ℝ} {Pⱼ : Matrix ιⱼ ιⱼ ℝ} {Sⱼ : Matrix ιⱼ κ ℝ}
    (hπ₀0 : ∀ i, 0 ≤ π₀ i) (hπ₀1 : ∑ i, π₀ i = 1)
    (hP₀ : IsStochasticMatrix P₀) (hS₀ : IsStochasticMatrix S₀)
    (hπⱼ0 : ∀ i, 0 ≤ πⱼ i) (hπⱼ1 : ∑ i, πⱼ i = 1)
    (hPⱼ : IsStochasticMatrix Pⱼ) (hSⱼ : IsStochasticMatrix Sⱼ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      (expectedFragmentLikelihood π₀ P₀ S₀ πⱼ Pⱼ Sⱼ r) ^ (r : ℝ)⁻¹ ≤
        Matrix.perronRoot (kroneckerTransitionWeight P₀ S₀ Pⱼ Sⱼ) + ε := by
  simp_rw [expectedFragmentLikelihood_eq_kroneckerTransitionWeight]
  exact eventually_rpow_quadForm_le_perronRoot
    (kronVec_nonneg hπ₀0 hπⱼ0) (sum_kronVec hπ₀1 hπⱼ1)
    (kroneckerTransitionWeight_nonneg hP₀.nonneg hS₀.nonneg hPⱼ.nonneg hSⱼ.nonneg) hε

/-- **Exact exponential growth/decay rate of $\mu_j(r)$** (Subsection 4.1): when $\pi_0, \pi_j > 0$
and $W_j = (P_0 \otimes P_j)\,\mathrm{Diag}(\mathrm{vec}(S_j S_0^\top))$ is primitive,
$\mu_j(r)^{1/r} \to \rho(W_j)$ as $r \to \infty$. -/
theorem tendsto_rpow_expectedFragmentLikelihood_of_isPrimitive
    {ι₀ ιⱼ κ : Type*} [Fintype ι₀] [Fintype ιⱼ] [Fintype κ]
    [DecidableEq ι₀] [DecidableEq ιⱼ] [Nonempty ι₀] [Nonempty ιⱼ]
    {π₀ : ι₀ → ℝ} {P₀ : Matrix ι₀ ι₀ ℝ} {S₀ : Matrix ι₀ κ ℝ}
    {πⱼ : ιⱼ → ℝ} {Pⱼ : Matrix ιⱼ ιⱼ ℝ} {Sⱼ : Matrix ιⱼ κ ℝ}
    (hπ₀0 : ∀ i, 0 < π₀ i) (hπⱼ0 : ∀ i, 0 < πⱼ i)
    (hprim : (kroneckerTransitionWeight P₀ S₀ Pⱼ Sⱼ).IsPrimitive) :
    Tendsto (fun r : ℕ ↦ (expectedFragmentLikelihood π₀ P₀ S₀ πⱼ Pⱼ Sⱼ r) ^ (r : ℝ)⁻¹)
      atTop (𝓝 (Matrix.perronRoot (kroneckerTransitionWeight P₀ S₀ Pⱼ Sⱼ))) := by
  simp_rw [expectedFragmentLikelihood_eq_kroneckerTransitionWeight]
  exact tendsto_rpow_quadForm_of_isPrimitive (fun p ↦ mul_pos (hπ₀0 p.1) (hπⱼ0 p.2)) hprim

/-- **Existence of the dominance threshold $r^*$ for HMMs** (Abstract & Subsection 4.1): if
$\rho(W_2) < \rho(W_1)$ where $W_j = (P_0 \otimes P_j)\,\mathrm{Diag}(\mathrm{vec}(S_j S_0^\top))$
for stochastic models $(\pi_0, P_0, S_0)$ and $(\pi_2, P_2, S_2)$, with $\pi_0, \pi_1 > 0$ and
$W_1$ primitive, then there exists a threshold $r^* \in \mathbb{N}$ such that
$\mu_2(r) < \mu_1(r)$ for all $r \ge r^*$. -/
theorem exists_threshold_expectedFragmentLikelihood_gt
    {ι₀ ι₁ ι₂ κ : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂] [Nonempty ι₀] [Nonempty ι₁]
    {π₀ : ι₀ → ℝ} {P₀ : Matrix ι₀ ι₀ ℝ} {S₀ : Matrix ι₀ κ ℝ}
    {π₁ : ι₁ → ℝ} {P₁ : Matrix ι₁ ι₁ ℝ} {S₁ : Matrix ι₁ κ ℝ}
    {π₂ : ι₂ → ℝ} {P₂ : Matrix ι₂ ι₂ ℝ} {S₂ : Matrix ι₂ κ ℝ}
    (hrho : Matrix.perronRoot (kroneckerTransitionWeight P₀ S₀ P₂ S₂) <
      Matrix.perronRoot (kroneckerTransitionWeight P₀ S₀ P₁ S₁))
    (hπ₀0 : ∀ i, 0 < π₀ i) (hπ₀1 : ∑ i, π₀ i = 1)
    (hP₀ : IsStochasticMatrix P₀) (hS₀ : IsStochasticMatrix S₀)
    (hπ₁0 : ∀ i, 0 < π₁ i)
    (hprim₁ : (kroneckerTransitionWeight P₀ S₀ P₁ S₁).IsPrimitive)
    (hπ₂0 : ∀ i, 0 ≤ π₂ i) (hπ₂1 : ∑ i, π₂ i = 1)
    (hP₂ : IsStochasticMatrix P₂) (hS₂ : IsStochasticMatrix S₂) :
    ∃ rStar : ℕ, ∀ r ≥ rStar,
      expectedFragmentLikelihood π₀ P₀ S₀ π₂ P₂ S₂ r <
        expectedFragmentLikelihood π₀ P₀ S₀ π₁ P₁ S₁ r := by
  simp_rw [expectedFragmentLikelihood_eq_kroneckerTransitionWeight]
  exact exists_threshold_quadForm_gt hrho
    (fun p ↦ mul_pos (hπ₀0 p.1) (hπ₁0 p.2)) hprim₁
    (kronVec_nonneg (fun i ↦ (hπ₀0 i).le) hπ₂0)
    (sum_kronVec hπ₀1 hπ₂1)
    (kroneckerTransitionWeight_nonneg hP₀.nonneg hS₀.nonneg hP₂.nonneg hS₂.nonneg)

end SpectralAsymptotics

end Papers.arxiv_2504_21046
