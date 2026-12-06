module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurits Kaptein, "Incorporating structural
   uncertainty in causal decision making", arXiv:2507.23495 (v1),
   https://arxiv.org/abs/2507.23495v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2507_23495.Framework

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Topology.Order.Compact

/-!
# Bayesian and Frequentist Optimality of Model Averaging (`arXiv:2507.23495v1`, Section 5)

Formalizes the well-specified hierarchical causal model, its canonical construction from a
two-component structural mixture, the Bayesian optimality of model averaging, the frequentist
optimality of model averaging over decision rules, failure modes under posterior misspecification
and hard-threshold loss functions, and a non-vacuous joint witness on a two-point data space
satisfying Assumptions 1 and 2 simultaneously.

## Main declarations

- `HierarchicalCausalModel`: Well-specified hierarchical Bayesian causal model.
- `twoComponentMeasure`, `HierarchicalCausalModel.ofTwoComponentMixture`: Canonical construction
  of a `HierarchicalCausalModel` from two component distributions $P_1, P_2$, prior
  $\pi \in [0, 1]$, and Bayes-updated posterior $p_1(\mathbf{D})$.
- `bayes_optimal_posterior_loss`, `bayes_optimal_isMinOn`, `bayes_optimal_le_modelSelection`:
  Bayesian optimality of model averaging.
- `frequentistRisk`, `frequentistRisk_eq_expected_posterior_of_finiteRange`,
  `frequentistRisk_eq_expected_posterior_of_measurable`,
  `frequentist_optimal_modelAveraging_of_finiteRange`, `frequentist_optimal_modelAveraging`:
  Frequentist risk and optimality of model averaging.
- `quadraticMarginalLoss`, `misspecified_posterior_suboptimal`: Suboptimality of model averaging
  under misspecified posterior structure probabilities.
- `extremeThresholdLoss`, `extremeThresholdLoss_actionAveraging_fails`,
  `extremeThresholdLoss_modelAveraging_optimal`: Failure of convex action averaging vs. optimality
  of Bayes loss-minimizing model averaging under hard-threshold losses.
- `nonvacuous_hierarchical_model_witness`: Explicit non-degenerate joint witness for
  Assumptions 1 and 2 on a two-point data space.

## Source correspondence

- `BivariateCausalDecisions.tex` (`arXiv:2507.23495v1`):
  - Assumption 2 (`BivariateCausalDecisions.tex:319-328`): `HierarchicalCausalModel`,
    `twoComponentMeasure`, `HierarchicalCausalModel.ofTwoComponentMixture`.
  - Theorem 1 (`BivariateCausalDecisions.tex:330-355`): `bayes_optimal_posterior_loss`,
    `bayes_optimal_isMinOn`, `bayes_optimal_le_modelSelection`.
  - Theorem 2 (`BivariateCausalDecisions.tex:358-386`): `frequentistRisk`,
    `frequentistRisk_eq_expected_posterior_of_finiteRange`,
    `frequentistRisk_eq_expected_posterior_of_measurable`,
    `frequentist_optimal_modelAveraging_of_finiteRange`, `frequentist_optimal_modelAveraging`.
  - Proposition 4 (`BivariateCausalDecisions.tex:395-398`):
    `misspecified_posterior_suboptimal`.
  - Example 3 (`BivariateCausalDecisions.tex:402-413`): `extremeThresholdLoss`,
    `extremeThresholdLoss_actionAveraging_fails`, `extremeThresholdLoss_modelAveraging_optimal`.

## Formalization Notes

- Theorem 2 (`BivariateCausalDecisions.tex:358-386`): General measurable rules
  (`frequentist_optimal_modelAveraging`) include standard `[MetricSpace 𝒜]`, `[BorelSpace 𝒜]`,
  continuity, and integrable uniform dominating envelope hypotheses (`boundLoss`, `boundPost`),
  while finite-range rules (`frequentist_optimal_modelAveraging_of_finiteRange`) require none.
- Example 3 (`BivariateCausalDecisions.tex:402-413`): The failure at $a = 0$ applies to convex
  action averaging (`extremeThresholdLoss_actionAveraging_fails`), whereas Bayes loss-minimizing
  model averaging avoids the $a = 0$ trap and achieves loss $0$
  (`extremeThresholdLoss_modelAveraging_optimal`).
-/

public section

namespace Papers.arxiv_2507_23495

open MeasureTheory Set
open scoped ENNReal

/-! ### Well-Specified Hierarchical Causal Model -/

section HierarchicalModel

/-- Well-specified hierarchical Bayesian causal model (Assumption 2),
combining the joint generative law $P(\mathcal{G}^{\mathrm{true}}, \boldsymbol{\theta},
\mathbf{D})$ with well-calibrated posterior structure probabilities $p_1(\mathbf{D}) =
P(\mathcal{G}_1 \mid \mathbf{D})$ and conditional expected losses $R_i(a; \mathbf{D})$. -/
structure HierarchicalCausalModel (Ω : Type*) (𝒟 : Type*)
    [MeasurableSpace Ω] [MeasurableSpace 𝒟] (𝒜 : Type*) where
  /-- Joint probability distribution over $(\mathcal{G}^{\mathrm{true}}, \boldsymbol{\theta},
  \mathbf{D})$. -/
  prob : ProbabilityMeasure Ω
  /-- True causal structure random variable $\mathcal{G}^{\mathrm{true}}$. -/
  trueGraph : Ω → BivariateGraph
  /-- Measurability of $\mathcal{G}^{\mathrm{true}}$. -/
  measurable_trueGraph : Measurable trueGraph
  /-- Prior probability $\pi = P(\mathcal{G}^{\mathrm{true}} = \mathcal{G}_1) \in [0, 1]$. -/
  priorProb₁ : ℝ
  /-- Lower bound $0 \le \pi$. -/
  priorProb₁_nonneg : 0 ≤ priorProb₁
  /-- Upper bound $\pi \le 1$. -/
  priorProb₁_le_one : priorProb₁ ≤ 1
  /-- Structure prior at $\mathcal{G}_1$: $P(\mathcal{G}^{\mathrm{true}} = \mathcal{G}_1) = \pi$. -/
  prob_trueGraph_g1 : (prob : Measure Ω).real {ω | trueGraph ω = .g1} = priorProb₁
  /-- Structure prior at $\mathcal{G}_2$: $P(\mathcal{G}^{\mathrm{true}} = \mathcal{G}_2) =
  1 - \pi$. -/
  prob_trueGraph_g2 : (prob : Measure Ω).real {ω | trueGraph ω = .g2} = 1 - priorProb₁
  /-- Observed data random variable $\mathbf{D}$. -/
  data : Ω → 𝒟
  /-- Measurability of $\mathbf{D}$. -/
  measurable_data : Measurable data
  /-- Realized loss $L(a, \mathcal{G}^{\mathrm{true}}(\omega),
  \boldsymbol{\theta}^{\mathrm{true}}(\omega))$. -/
  loss : 𝒜 → Ω → ℝ
  /-- Integrability of the realized loss for each action $a \in \mathcal{A}$. -/
  integrable_loss : ∀ a, Integrable (loss a) (prob : Measure Ω)
  /-- Posterior structure probability $p_1(d) = P(\mathcal{G}_1 \mid \mathbf{D} = d)$. -/
  postProb₁ : 𝒟 → ℝ
  /-- Measurability of $d \mapsto p_1(d)$. -/
  measurable_postProb₁ : Measurable postProb₁
  /-- Posterior structure probability bounds $p_1(d) \in [0, 1]$. -/
  postProb₁_mem_Icc : ∀ d, postProb₁ d ∈ Icc (0 : ℝ) 1
  /-- Conditional expected loss $R_1(a; d) =
  \mathbb{E}[L(a, \mathcal{G}_1, \boldsymbol{\theta}_1) \mid \mathcal{G}_1, \mathbf{D} = d]$. -/
  condLoss₁ : 𝒜 → 𝒟 → ℝ
  /-- Conditional expected loss $R_2(a; d) =
  \mathbb{E}[L(a, \mathcal{G}_2, \boldsymbol{\theta}_2) \mid \mathcal{G}_2, \mathbf{D} = d]$. -/
  condLoss₂ : 𝒜 → 𝒟 → ℝ
  /-- Measurability of $d \mapsto R_1(a; d)$ for each action $a$. -/
  measurable_condLoss₁ : ∀ a, Measurable (condLoss₁ a)
  /-- Measurability of $d \mapsto R_2(a; d)$ for each action $a$. -/
  measurable_condLoss₂ : ∀ a, Measurable (condLoss₂ a)
  /-- Integrability of the posterior expected loss $\omega \mapsto p_1(\mathbf{D}(\omega))
  R_1(a; \mathbf{D}(\omega)) + (1 - p_1(\mathbf{D}(\omega))) R_2(a; \mathbf{D}(\omega))$. -/
  integrable_postLoss : ∀ a,
    Integrable (fun ω ↦ modelAveragedLoss (fun x ↦ condLoss₁ x (data ω))
      (fun x ↦ condLoss₂ x (data ω)) (postProb₁ (data ω)) a) (prob : Measure Ω)
  /-- Law of total expectation / Bayesian disintegration: on every
  measurable event $\{\mathbf{D} \in E\}$, expected realized loss equals expected posterior
  model-averaged loss. -/
  disintegration : ∀ (a : 𝒜) {E : Set 𝒟}, MeasurableSet E →
    ∫ ω in data ⁻¹' E, loss a ω ∂(prob : Measure Ω) =
      ∫ ω in data ⁻¹' E, modelAveragedLoss (fun x ↦ condLoss₁ x (data ω))
        (fun x ↦ condLoss₂ x (data ω)) (postProb₁ (data ω)) a ∂(prob : Measure Ω)

attribute [nolint defsWithUnderscore] HierarchicalCausalModel.prob
  HierarchicalCausalModel.trueGraph HierarchicalCausalModel.priorProb₁
  HierarchicalCausalModel.data HierarchicalCausalModel.loss
  HierarchicalCausalModel.postProb₁ HierarchicalCausalModel.condLoss₁
  HierarchicalCausalModel.condLoss₂

/-- Full-space law of total expectation for any fixed action $a \in \mathcal{A}$ under a
well-specified hierarchical model. -/
theorem HierarchicalCausalModel.integral_loss_eq_integral_postLoss
    {Ω 𝒟 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒟]
    (M : HierarchicalCausalModel Ω 𝒟 𝒜) (a : 𝒜) :
    ∫ ω, M.loss a ω ∂(M.prob : Measure Ω) =
      ∫ ω, modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
        (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) a ∂(M.prob : Measure Ω) := by
  simpa using M.disintegration a MeasurableSet.univ

section TwoComponentMixture

variable {Ω₀ 𝒟 𝒜 : Type*} [MeasurableSpace Ω₀] [MeasurableSpace 𝒟]

/-- Two-component mixture measure $\pi (\delta_{\mathcal{G}_1} \otimes P_1) + (1 - \pi)
(\delta_{\mathcal{G}_2} \otimes P_2)$ on `BivariateGraph × Ω₀`. -/
@[nolint defsWithUnderscore]
noncomputable def twoComponentMeasure
    (P₁ P₂ : ProbabilityMeasure Ω₀) (π : ℝ) : Measure (BivariateGraph × Ω₀) :=
  ENNReal.ofReal π • ((P₁ : Measure Ω₀).map (Prod.mk BivariateGraph.g1)) +
    ENNReal.ofReal (1 - π) • ((P₂ : Measure Ω₀).map (Prod.mk BivariateGraph.g2))

private theorem twoComponentMeasure_isProbability
    (P₁ P₂ : ProbabilityMeasure Ω₀) {π : ℝ} (hπ : π ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (twoComponentMeasure P₁ P₂ π) where
  measure_univ := by
    have hm1 : Measurable (Prod.mk BivariateGraph.g1 : Ω₀ → BivariateGraph × Ω₀) :=
      measurable_const.prodMk measurable_id
    have hm2 : Measurable (Prod.mk BivariateGraph.g2 : Ω₀ → BivariateGraph × Ω₀) :=
      measurable_const.prodMk measurable_id
    simp only [twoComponentMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Measure.map_apply hm1 MeasurableSet.univ,
      Measure.map_apply hm2 MeasurableSet.univ, preimage_univ, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hπ.1 (sub_nonneg.mpr hπ.2)]
    norm_num

private theorem twoComponentMeasure_real_g1
    (P₁ P₂ : ProbabilityMeasure Ω₀) {π : ℝ} (hπ : π ∈ Icc (0 : ℝ) 1) :
    (twoComponentMeasure P₁ P₂ π).real {ω | ω.1 = .g1} = π := by
  have hm1 : Measurable (Prod.mk BivariateGraph.g1 : Ω₀ → BivariateGraph × Ω₀) :=
    measurable_const.prodMk measurable_id
  have hm2 : Measurable (Prod.mk BivariateGraph.g2 : Ω₀ → BivariateGraph × Ω₀) :=
    measurable_const.prodMk measurable_id
  have hset : MeasurableSet {ω : BivariateGraph × Ω₀ | ω.1 = .g1} :=
    measurable_fst (measurableSet_singleton BivariateGraph.g1)
  have hpre1 : (Prod.mk BivariateGraph.g1 : Ω₀ → BivariateGraph × Ω₀) ⁻¹'
      {ω | ω.1 = .g1} = Set.univ := by
    ext ω₀; simp
  have hpre2 : (Prod.mk BivariateGraph.g2 : Ω₀ → BivariateGraph × Ω₀) ⁻¹'
      {ω | ω.1 = .g1} = ∅ := by
    ext ω₀; simp
  simp only [Measure.real, twoComponentMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Measure.map_apply hm1 hset, Measure.map_apply hm2 hset,
    hpre1, hpre2, measure_univ, measure_empty, mul_one, mul_zero, add_zero]
  exact ENNReal.toReal_ofReal hπ.1

private theorem twoComponentMeasure_real_g2
    (P₁ P₂ : ProbabilityMeasure Ω₀) {π : ℝ} (hπ : π ∈ Icc (0 : ℝ) 1) :
    (twoComponentMeasure P₁ P₂ π).real {ω | ω.1 = .g2} = 1 - π := by
  have hm1 : Measurable (Prod.mk BivariateGraph.g1 : Ω₀ → BivariateGraph × Ω₀) :=
    measurable_const.prodMk measurable_id
  have hm2 : Measurable (Prod.mk BivariateGraph.g2 : Ω₀ → BivariateGraph × Ω₀) :=
    measurable_const.prodMk measurable_id
  have hset : MeasurableSet {ω : BivariateGraph × Ω₀ | ω.1 = .g2} :=
    measurable_fst (measurableSet_singleton BivariateGraph.g2)
  have hpre1 : (Prod.mk BivariateGraph.g1 : Ω₀ → BivariateGraph × Ω₀) ⁻¹'
      {ω | ω.1 = .g2} = ∅ := by
    ext ω₀; simp
  have hpre2 : (Prod.mk BivariateGraph.g2 : Ω₀ → BivariateGraph × Ω₀) ⁻¹'
      {ω | ω.1 = .g2} = Set.univ := by
    ext ω₀; simp
  simp only [Measure.real, twoComponentMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Measure.map_apply hm1 hset, Measure.map_apply hm2 hset,
    hpre1, hpre2, measure_univ, measure_empty, mul_one, mul_zero, zero_add]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr hπ.2)

private theorem integrable_smul_map_of_le
    {P : ProbabilityMeasure Ω₀} {g₀ : BivariateGraph} {ν : Measure (BivariateGraph × Ω₀)}
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    {f : BivariateGraph × Ω₀ → ℝ} (hf : AEStronglyMeasurable f ν)
    (hle : c • ((P : Measure Ω₀).map (Prod.mk g₀)) ≤ ν)
    (hfP : Integrable (fun ω₀ ↦ f (g₀, ω₀)) (P : Measure Ω₀)) :
    Integrable f (c • ((P : Measure Ω₀).map (Prod.mk g₀))) := by
  by_cases hc0 : c = 0
  · simp [hc0]
  · have hm : Measurable (Prod.mk g₀ : Ω₀ → BivariateGraph × Ω₀) :=
      measurable_const.prodMk measurable_id
    obtain ⟨g, hg_meas, hg_ae⟩ := hf.mono_measure hle
    have hg_ae' : f =ᵐ[(P : Measure Ω₀).map (Prod.mk g₀)] g := by
      change ∀ᵐ x ∂(c • ((P : Measure Ω₀).map (Prod.mk g₀))), f x = g x at hg_ae
      change ∀ᵐ x ∂((P : Measure Ω₀).map (Prod.mk g₀)), f x = g x
      rw [ae_iff] at hg_ae ⊢
      rw [smul_apply, smul_eq_mul, mul_eq_zero] at hg_ae
      exact hg_ae.resolve_left hc0
    have hmeas : AEStronglyMeasurable f ((P : Measure Ω₀).map (Prod.mk g₀)) :=
      ⟨g, hg_meas, hg_ae'⟩
    exact ((integrable_map_measure hmeas hm.aemeasurable).mpr hfP).smul_measure hc

private theorem setIntegral_smul_map_of_le
    {P : ProbabilityMeasure Ω₀} {g₀ : BivariateGraph} {ν : Measure (BivariateGraph × Ω₀)}
    {r : ℝ} (hr : 0 ≤ r)
    {f : BivariateGraph × Ω₀ → ℝ} (hf : AEStronglyMeasurable f ν)
    {S : Set (BivariateGraph × Ω₀)} (hS : MeasurableSet S)
    (hle : ENNReal.ofReal r • ((P : Measure Ω₀).map (Prod.mk g₀)) ≤ ν) :
    ∫ ω in S, f ω ∂(ENNReal.ofReal r • ((P : Measure Ω₀).map (Prod.mk g₀))) =
      r * ∫ ω₀ in (Prod.mk g₀) ⁻¹' S, f (g₀, ω₀) ∂(P : Measure Ω₀) := by
  by_cases hr0 : r = 0
  · simp [hr0]
  · have hm : Measurable (Prod.mk g₀ : Ω₀ → BivariateGraph × Ω₀) :=
      measurable_const.prodMk measurable_id
    have hc0 : ENNReal.ofReal r ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hr (Ne.symm hr0))).ne'
    obtain ⟨g, hg_meas, hg_ae⟩ := hf.mono_measure hle
    have hg_ae' : f =ᵐ[(P : Measure Ω₀).map (Prod.mk g₀)] g := by
      change ∀ᵐ x ∂(ENNReal.ofReal r • ((P : Measure Ω₀).map (Prod.mk g₀))), f x = g x at hg_ae
      change ∀ᵐ x ∂((P : Measure Ω₀).map (Prod.mk g₀)), f x = g x
      rw [ae_iff] at hg_ae ⊢
      rw [smul_apply, smul_eq_mul, mul_eq_zero] at hg_ae
      exact hg_ae.resolve_left hc0
    have hmeas : AEStronglyMeasurable f ((P : Measure Ω₀).map (Prod.mk g₀)) :=
      ⟨g, hg_meas, hg_ae'⟩
    rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hr,
      Measure.restrict_map_of_aemeasurable hm.aemeasurable hS,
      integral_map hm.aemeasurable
        (hmeas.mono_measure (Measure.map_mono Measure.restrict_le_self hm)),
      smul_eq_mul]

private theorem twoComponentMeasure_integrable
    (P₁ P₂ : ProbabilityMeasure Ω₀) (π : ℝ) {f : BivariateGraph × Ω₀ → ℝ}
    (hf : AEStronglyMeasurable f (twoComponentMeasure P₁ P₂ π))
    (hf1 : Integrable (fun ω₀ ↦ f (.g1, ω₀)) (P₁ : Measure Ω₀))
    (hf2 : Integrable (fun ω₀ ↦ f (.g2, ω₀)) (P₂ : Measure Ω₀)) :
    Integrable f (twoComponentMeasure P₁ P₂ π) := by
  have hle1 : ENNReal.ofReal π • ((P₁ : Measure Ω₀).map (Prod.mk BivariateGraph.g1)) ≤
      twoComponentMeasure P₁ P₂ π := le_add_of_nonneg_right bot_le
  have hle2 : ENNReal.ofReal (1 - π) • ((P₂ : Measure Ω₀).map (Prod.mk BivariateGraph.g2)) ≤
      twoComponentMeasure P₁ P₂ π := le_add_of_nonneg_left bot_le
  exact Integrable.add_measure
    (integrable_smul_map_of_le ENNReal.ofReal_lt_top.ne hf hle1 hf1)
    (integrable_smul_map_of_le ENNReal.ofReal_lt_top.ne hf hle2 hf2)

private theorem twoComponentMeasure_setIntegral
    (P₁ P₂ : ProbabilityMeasure Ω₀) {π : ℝ} (hπ : π ∈ Icc (0 : ℝ) 1)
    {f : BivariateGraph × Ω₀ → ℝ} {S : Set (BivariateGraph × Ω₀)}
    (hf : AEStronglyMeasurable f (twoComponentMeasure P₁ P₂ π))
    (hS : MeasurableSet S)
    (hf1 : Integrable (fun ω₀ ↦ f (.g1, ω₀)) (P₁ : Measure Ω₀))
    (hf2 : Integrable (fun ω₀ ↦ f (.g2, ω₀)) (P₂ : Measure Ω₀)) :
    ∫ ω in S, f ω ∂(twoComponentMeasure P₁ P₂ π) =
      π * ∫ ω₀ in (Prod.mk BivariateGraph.g1) ⁻¹' S, f (.g1, ω₀) ∂(P₁ : Measure Ω₀) +
        (1 - π) * ∫ ω₀ in (Prod.mk BivariateGraph.g2) ⁻¹' S, f (.g2, ω₀) ∂(P₂ : Measure Ω₀) := by
  have hle1 : ENNReal.ofReal π • ((P₁ : Measure Ω₀).map (Prod.mk BivariateGraph.g1)) ≤
      twoComponentMeasure P₁ P₂ π := le_add_of_nonneg_right bot_le
  have hle2 : ENNReal.ofReal (1 - π) • ((P₂ : Measure Ω₀).map (Prod.mk BivariateGraph.g2)) ≤
      twoComponentMeasure P₁ P₂ π := le_add_of_nonneg_left bot_le
  have hint1 : Integrable f
      ((ENNReal.ofReal π • ((P₁ : Measure Ω₀).map (Prod.mk BivariateGraph.g1))).restrict S) :=
    (integrable_smul_map_of_le ENNReal.ofReal_lt_top.ne hf hle1 hf1).restrict
  have hint2 : Integrable f
      ((ENNReal.ofReal (1 - π) •
        ((P₂ : Measure Ω₀).map (Prod.mk BivariateGraph.g2))).restrict S) :=
    (integrable_smul_map_of_le ENNReal.ofReal_lt_top.ne hf hle2 hf2).restrict
  have hrest : (twoComponentMeasure P₁ P₂ π).restrict S =
      (ENNReal.ofReal π • ((P₁ : Measure Ω₀).map (Prod.mk BivariateGraph.g1))).restrict S +
        (ENNReal.ofReal (1 - π) •
          ((P₂ : Measure Ω₀).map (Prod.mk BivariateGraph.g2))).restrict S := by
    rw [twoComponentMeasure, Measure.restrict_add]
  rw [hrest, integral_add_measure hint1 hint2,
    setIntegral_smul_map_of_le hπ.1 hf hS hle1,
    setIntegral_smul_map_of_le (sub_nonneg.mpr hπ.2) hf hS hle2]

private theorem twoComponent_postLoss_measurable
    (data : Ω₀ → 𝒟) (hdata : Measurable data)
    (postProb₁ : 𝒟 → ℝ) (hpost : Measurable postProb₁)
    (condLoss₁ condLoss₂ : 𝒜 → 𝒟 → ℝ) (hcond₁ : ∀ a, Measurable (condLoss₁ a))
    (hcond₂ : ∀ a, Measurable (condLoss₂ a)) (a : 𝒜) :
    Measurable (fun ω₀ ↦ modelAveragedLoss (fun x ↦ condLoss₁ x (data ω₀))
      (fun x ↦ condLoss₂ x (data ω₀)) (postProb₁ (data ω₀)) a) := by
  have hfn : (fun ω₀ ↦ modelAveragedLoss (fun x ↦ condLoss₁ x (data ω₀))
      (fun x ↦ condLoss₂ x (data ω₀)) (postProb₁ (data ω₀)) a) =
      fun ω₀ ↦ postProb₁ (data ω₀) * condLoss₁ a (data ω₀) +
        (1 - postProb₁ (data ω₀)) * condLoss₂ a (data ω₀) := by
    ext ω₀; simp
  rw [hfn]
  exact ((hpost.comp hdata).mul ((hcond₁ a).comp hdata)).add
    ((measurable_const.sub (hpost.comp hdata)).mul ((hcond₂ a).comp hdata))

private theorem twoComponent_postLoss_integrable_on
    (P : ProbabilityMeasure Ω₀) (data : Ω₀ → 𝒟) (hdata : Measurable data)
    (postProb₁ : 𝒟 → ℝ) (hpost : Measurable postProb₁)
    (hpost_Icc : ∀ d, postProb₁ d ∈ Icc (0 : ℝ) 1)
    (condLoss₁ condLoss₂ : 𝒜 → 𝒟 → ℝ)
    (hcond₁ : ∀ a, Measurable (condLoss₁ a)) (hcond₂ : ∀ a, Measurable (condLoss₂ a))
    (hcond₁_int : ∀ a, Integrable (fun ω₀ ↦ condLoss₁ a (data ω₀)) (P : Measure Ω₀))
    (hcond₂_int : ∀ a, Integrable (fun ω₀ ↦ condLoss₂ a (data ω₀)) (P : Measure Ω₀)) (a : 𝒜) :
    Integrable (fun ω₀ ↦ modelAveragedLoss (fun x ↦ condLoss₁ x (data ω₀))
      (fun x ↦ condLoss₂ x (data ω₀)) (postProb₁ (data ω₀)) a) (P : Measure Ω₀) := by
  have hbd : ∀ ω₀, ‖modelAveragedLoss (fun x ↦ condLoss₁ x (data ω₀))
      (fun x ↦ condLoss₂ x (data ω₀)) (postProb₁ (data ω₀)) a‖ ≤
      ‖condLoss₁ a (data ω₀)‖ + ‖condLoss₂ a (data ω₀)‖ := by
    intro ω₀
    have hp0 : 0 ≤ postProb₁ (data ω₀) := (hpost_Icc (data ω₀)).1
    have hp1 : 0 ≤ 1 - postProb₁ (data ω₀) := sub_nonneg.mpr (hpost_Icc (data ω₀)).2
    rw [modelAveragedLoss_apply, Real.norm_eq_abs]
    calc |postProb₁ (data ω₀) * condLoss₁ a (data ω₀) +
            (1 - postProb₁ (data ω₀)) * condLoss₂ a (data ω₀)|
        ≤ |postProb₁ (data ω₀) * condLoss₁ a (data ω₀)| +
            |(1 - postProb₁ (data ω₀)) * condLoss₂ a (data ω₀)| := abs_add_le _ _
      _ = postProb₁ (data ω₀) * ‖condLoss₁ a (data ω₀)‖ +
            (1 - postProb₁ (data ω₀)) * ‖condLoss₂ a (data ω₀)‖ := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hp1,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 * ‖condLoss₁ a (data ω₀)‖ + 1 * ‖condLoss₂ a (data ω₀)‖ := by
          gcongr
          · exact (hpost_Icc (data ω₀)).2
          · linarith
      _ = ‖condLoss₁ a (data ω₀)‖ + ‖condLoss₂ a (data ω₀)‖ := by ring
  have hmeas := twoComponent_postLoss_measurable data hdata postProb₁ hpost condLoss₁ condLoss₂
    hcond₁ hcond₂ a
  exact ((hcond₁_int a).norm.add (hcond₂_int a).norm).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall hbd)

/-- Canonical constructor of a well-specified `HierarchicalCausalModel` from two component
distributions $P_1, P_2$ on $\Omega_0$ (representing $P(\boldsymbol{\theta}, \mathbf{D} \mid
\mathcal{G}_1)$ and $P(\boldsymbol{\theta}, \mathbf{D} \mid \mathcal{G}_2)$), prior
$\pi \in [0, 1]$, Bayes-updated posterior structure probability $p_1(\mathbf{D})$, and
componentwise conditional expected losses $R_1, R_2$. -/
@[nolint defsWithUnderscore]
noncomputable def HierarchicalCausalModel.ofTwoComponentMixture
    (P₁ P₂ : ProbabilityMeasure Ω₀) {π : ℝ} (hπ : π ∈ Icc (0 : ℝ) 1)
    (data : Ω₀ → 𝒟) (hdata : Measurable data)
    (loss : 𝒜 → BivariateGraph → Ω₀ → ℝ)
    (hloss_meas : ∀ a, AEStronglyMeasurable (fun ω : BivariateGraph × Ω₀ ↦ loss a ω.1 ω.2)
      (twoComponentMeasure P₁ P₂ π))
    (hloss₁ : ∀ a, Integrable (fun ω₀ ↦ loss a .g1 ω₀) (P₁ : Measure Ω₀))
    (hloss₂ : ∀ a, Integrable (fun ω₀ ↦ loss a .g2 ω₀) (P₂ : Measure Ω₀))
    (postProb₁ : 𝒟 → ℝ) (hpost : Measurable postProb₁)
    (hpost_Icc : ∀ d, postProb₁ d ∈ Icc (0 : ℝ) 1)
    (condLoss₁ condLoss₂ : 𝒜 → 𝒟 → ℝ)
    (hcond₁ : ∀ a, Measurable (condLoss₁ a))
    (hcond₂ : ∀ a, Measurable (condLoss₂ a))
    (hcond₁_int₁ : ∀ a, Integrable (fun ω₀ ↦ condLoss₁ a (data ω₀)) (P₁ : Measure Ω₀))
    (hcond₁_int₂ : ∀ a, Integrable (fun ω₀ ↦ condLoss₁ a (data ω₀)) (P₂ : Measure Ω₀))
    (hcond₂_int₁ : ∀ a, Integrable (fun ω₀ ↦ condLoss₂ a (data ω₀)) (P₁ : Measure Ω₀))
    (hcond₂_int₂ : ∀ a, Integrable (fun ω₀ ↦ condLoss₂ a (data ω₀)) (P₂ : Measure Ω₀))
    (hdisint₁ : ∀ (a : 𝒜) {E : Set 𝒟}, MeasurableSet E →
      ∫ ω₀ in data ⁻¹' E, loss a .g1 ω₀ ∂(P₁ : Measure Ω₀) =
        ∫ ω₀ in data ⁻¹' E, condLoss₁ a (data ω₀) ∂(P₁ : Measure Ω₀))
    (hdisint₂ : ∀ (a : 𝒜) {E : Set 𝒟}, MeasurableSet E →
      ∫ ω₀ in data ⁻¹' E, loss a .g2 ω₀ ∂(P₂ : Measure Ω₀) =
        ∫ ω₀ in data ⁻¹' E, condLoss₂ a (data ω₀) ∂(P₂ : Measure Ω₀))
    (hbayes : ∀ (g : 𝒟 → ℝ) {E : Set 𝒟}, Measurable g → MeasurableSet E →
      Integrable (fun ω₀ ↦ g (data ω₀)) (P₁ : Measure Ω₀) →
      Integrable (fun ω₀ ↦ g (data ω₀)) (P₂ : Measure Ω₀) →
      π * ∫ ω₀ in data ⁻¹' E, (1 - postProb₁ (data ω₀)) * g (data ω₀) ∂(P₁ : Measure Ω₀) =
        (1 - π) * ∫ ω₀ in data ⁻¹' E, postProb₁ (data ω₀) * g (data ω₀) ∂(P₂ : Measure Ω₀)) :
    HierarchicalCausalModel (BivariateGraph × Ω₀) 𝒟 𝒜 :=
  let probMix : ProbabilityMeasure (BivariateGraph × Ω₀) :=
    ⟨twoComponentMeasure P₁ P₂ π, twoComponentMeasure_isProbability P₁ P₂ hπ⟩
  { prob := probMix
    trueGraph := Prod.fst
    measurable_trueGraph := measurable_fst
    priorProb₁ := π
    priorProb₁_nonneg := hπ.1
    priorProb₁_le_one := hπ.2
    prob_trueGraph_g1 := twoComponentMeasure_real_g1 P₁ P₂ hπ
    prob_trueGraph_g2 := twoComponentMeasure_real_g2 P₁ P₂ hπ
    data := fun ω ↦ data ω.2
    measurable_data := hdata.comp measurable_snd
    loss := fun a ω ↦ loss a ω.1 ω.2
    integrable_loss := fun a ↦
      twoComponentMeasure_integrable P₁ P₂ π (hloss_meas a) (hloss₁ a) (hloss₂ a)
    postProb₁ := postProb₁
    measurable_postProb₁ := hpost
    postProb₁_mem_Icc := hpost_Icc
    condLoss₁ := condLoss₁
    condLoss₂ := condLoss₂
    measurable_condLoss₁ := hcond₁
    measurable_condLoss₂ := hcond₂
    integrable_postLoss := fun a ↦
      twoComponentMeasure_integrable P₁ P₂ π
        ((twoComponent_postLoss_measurable data hdata postProb₁ hpost condLoss₁ condLoss₂
          hcond₁ hcond₂ a).comp measurable_snd).aestronglyMeasurable
        (twoComponent_postLoss_integrable_on P₁ data hdata postProb₁ hpost hpost_Icc
          condLoss₁ condLoss₂ hcond₁ hcond₂ hcond₁_int₁ hcond₂_int₁ a)
        (twoComponent_postLoss_integrable_on P₂ data hdata postProb₁ hpost hpost_Icc
          condLoss₁ condLoss₂ hcond₁ hcond₂ hcond₁_int₂ hcond₂_int₂ a)
    disintegration := fun a {E} hE ↦ by
      change ∫ ω in (fun ω : BivariateGraph × Ω₀ ↦ data ω.2) ⁻¹' E, loss a ω.1 ω.2
            ∂twoComponentMeasure P₁ P₂ π =
          ∫ ω in (fun ω : BivariateGraph × Ω₀ ↦ data ω.2) ⁻¹' E,
            modelAveragedLoss (fun x ↦ condLoss₁ x (data ω.2))
              (fun x ↦ condLoss₂ x (data ω.2)) (postProb₁ (data ω.2)) a
              ∂twoComponentMeasure P₁ P₂ π
      have hmeas_prod : Measurable (fun ω : BivariateGraph × Ω₀ ↦
          modelAveragedLoss (fun x ↦ condLoss₁ x (data ω.2))
            (fun x ↦ condLoss₂ x (data ω.2)) (postProb₁ (data ω.2)) a) :=
        (twoComponent_postLoss_measurable data hdata postProb₁ hpost condLoss₁ condLoss₂
          hcond₁ hcond₂ a).comp measurable_snd
      have hintP1 := twoComponent_postLoss_integrable_on P₁ data hdata postProb₁ hpost hpost_Icc
        condLoss₁ condLoss₂ hcond₁ hcond₂ hcond₁_int₁ hcond₂_int₁ a
      have hintP2 := twoComponent_postLoss_integrable_on P₂ data hdata postProb₁ hpost hpost_Icc
        condLoss₁ condLoss₂ hcond₁ hcond₂ hcond₁_int₂ hcond₂_int₂ a
      have hS : MeasurableSet ((fun ω : BivariateGraph × Ω₀ ↦ data ω.2) ⁻¹' E) :=
        (hdata.comp measurable_snd) hE
      rw [twoComponentMeasure_setIntegral P₁ P₂ hπ (hloss_meas a) hS (hloss₁ a) (hloss₂ a),
        twoComponentMeasure_setIntegral P₁ P₂ hπ hmeas_prod.aestronglyMeasurable hS hintP1 hintP2]
      have hpre1 : (Prod.mk BivariateGraph.g1 : Ω₀ → BivariateGraph × Ω₀) ⁻¹'
          ((fun ω : BivariateGraph × Ω₀ ↦ data ω.2) ⁻¹' E) = data ⁻¹' E := rfl
      have hpre2 : (Prod.mk BivariateGraph.g2 : Ω₀ → BivariateGraph × Ω₀) ⁻¹'
          ((fun ω : BivariateGraph × Ω₀ ↦ data ω.2) ⁻¹' E) = data ⁻¹' E := rfl
      rw [hpre1, hpre2, hdisint₁ a hE, hdisint₂ a hE]
      set g : 𝒟 → ℝ := fun d ↦ condLoss₁ a d - condLoss₂ a d
      have hg_meas : Measurable g := (hcond₁ a).sub (hcond₂ a)
      have hg_int1 : Integrable (fun ω₀ ↦ g (data ω₀)) (P₁ : Measure Ω₀) :=
        (hcond₁_int₁ a).sub (hcond₂_int₁ a)
      have hg_int2 : Integrable (fun ω₀ ↦ g (data ω₀)) (P₂ : Measure Ω₀) :=
        (hcond₁_int₂ a).sub (hcond₂_int₂ a)
      have hbayes_g := hbayes g hg_meas hE hg_int1 hg_int2
      have hsplit1 : Integrable (fun ω₀ ↦ (1 - postProb₁ (data ω₀)) * g (data ω₀))
          (P₁ : Measure Ω₀) := by
        refine hg_int1.norm.mono'
          ((measurable_const.sub (hpost.comp hdata)).mul (hg_meas.comp hdata)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω₀ ↦ ?_)
        have hp0 : 0 ≤ 1 - postProb₁ (data ω₀) := sub_nonneg.mpr (hpost_Icc (data ω₀)).2
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp0, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hpost_Icc (data ω₀)).1])
      have hsplit2 : Integrable (fun ω₀ ↦ postProb₁ (data ω₀) * g (data ω₀))
          (P₂ : Measure Ω₀) := by
        refine hg_int2.norm.mono'
          ((hpost.comp hdata).mul (hg_meas.comp hdata)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω₀ ↦ ?_)
        have hp0 : 0 ≤ postProb₁ (data ω₀) := (hpost_Icc (data ω₀)).1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp0, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (hpost_Icc (data ω₀)).2
      have hid1 : ∫ ω₀ in data ⁻¹' E, modelAveragedLoss (fun x ↦ condLoss₁ x (data ω₀))
          (fun x ↦ condLoss₂ x (data ω₀)) (postProb₁ (data ω₀)) a ∂(P₁ : Measure Ω₀) =
          (∫ ω₀ in data ⁻¹' E, condLoss₁ a (data ω₀) ∂(P₁ : Measure Ω₀)) -
            ∫ ω₀ in data ⁻¹' E, (1 - postProb₁ (data ω₀)) * g (data ω₀) ∂(P₁ : Measure Ω₀) := by
        rw [← integral_sub (hcond₁_int₁ a).integrableOn hsplit1.integrableOn]
        refine setIntegral_congr_fun (hdata hE) fun ω₀ _ ↦ ?_
        dsimp only [g]
        rw [modelAveragedLoss_apply]
        ring
      have hid2 : ∫ ω₀ in data ⁻¹' E, modelAveragedLoss (fun x ↦ condLoss₁ x (data ω₀))
          (fun x ↦ condLoss₂ x (data ω₀)) (postProb₁ (data ω₀)) a ∂(P₂ : Measure Ω₀) =
          (∫ ω₀ in data ⁻¹' E, condLoss₂ a (data ω₀) ∂(P₂ : Measure Ω₀)) +
            ∫ ω₀ in data ⁻¹' E, postProb₁ (data ω₀) * g (data ω₀) ∂(P₂ : Measure Ω₀) := by
        rw [← integral_add (hcond₂_int₂ a).integrableOn hsplit2.integrableOn]
        refine setIntegral_congr_fun (hdata hE) fun ω₀ _ ↦ ?_
        dsimp only [g]
        rw [modelAveragedLoss_apply]
        ring
      rw [hid1, hid2]
      linarith }

end TwoComponentMixture

end HierarchicalModel

/-! ### Theorem 1: Bayesian Optimality of Model Averaging -/

section BayesianOptimality

variable {Ω 𝒟 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒟]

/-- Under a well-specified hierarchical causal model, any model-averaging action $a_{MA}$
achieves posterior expected loss at most that of any feasible action $a \in \mathcal{A}$. -/
theorem bayes_optimal_posterior_loss
    (M : HierarchicalCausalModel Ω 𝒟 𝒜) {A : Set 𝒜} {d : 𝒟} {a_MA a : 𝒜}
    (hMA : IsModelAveragingAction A (fun x ↦ M.condLoss₁ x d)
      (fun x ↦ M.condLoss₂ x d) (M.postProb₁ d) a_MA)
    (ha : a ∈ A) :
    modelAveragedLoss (fun x ↦ M.condLoss₁ x d) (fun x ↦ M.condLoss₂ x d)
      (M.postProb₁ d) a_MA ≤
    modelAveragedLoss (fun x ↦ M.condLoss₁ x d) (fun x ↦ M.condLoss₂ x d)
      (M.postProb₁ d) a := by
  have hMA' : IsModelAveragingAction A (fun x ↦ M.condLoss₁ x d)
      (fun x ↦ M.condLoss₂ x d) (M.postProb₁ d) a_MA := hMA
  rw [isModelAveragingAction_iff] at hMA'
  simpa only [modelAveragedLoss_apply] using hMA'.2 a ha

/-- Any model-averaging action $a_{MA}$ is a global minimizer of the posterior expected loss
over $\mathcal{A}$. -/
theorem bayes_optimal_isMinOn
    (M : HierarchicalCausalModel Ω 𝒟 𝒜) {A : Set 𝒜} {d : 𝒟} {a_MA : 𝒜}
    (hMA : IsModelAveragingAction A (fun x ↦ M.condLoss₁ x d)
      (fun x ↦ M.condLoss₂ x d) (M.postProb₁ d) a_MA) :
    IsMinOn (fun a ↦ modelAveragedLoss (fun x ↦ M.condLoss₁ x d)
      (fun x ↦ M.condLoss₂ x d) (M.postProb₁ d) a) A a_MA :=
  fun _ ha ↦ bayes_optimal_posterior_loss M hMA ha

/-- Comparison of model averaging against model selection under posterior expected loss: any
model-averaging action $a_{MA}$ achieves posterior expected
loss at most that of any model-selection action $a_{MS}$. -/
theorem bayes_optimal_le_modelSelection
    (M : HierarchicalCausalModel Ω 𝒟 𝒜) {A : Set 𝒜} {d : 𝒟} {a_MA a_MS : 𝒜}
    (hMA : IsModelAveragingAction A (fun x ↦ M.condLoss₁ x d)
      (fun x ↦ M.condLoss₂ x d) (M.postProb₁ d) a_MA)
    (hMS : IsModelSelectionAction A (fun x ↦ M.condLoss₁ x d)
      (fun x ↦ M.condLoss₂ x d) (M.postProb₁ d) a_MS) :
    modelAveragedLoss (fun x ↦ M.condLoss₁ x d) (fun x ↦ M.condLoss₂ x d)
      (M.postProb₁ d) a_MA ≤
    modelAveragedLoss (fun x ↦ M.condLoss₁ x d) (fun x ↦ M.condLoss₂ x d)
      (M.postProb₁ d) a_MS := by
  have ha_mem : a_MS ∈ A := by
    by_cases hp : 2⁻¹ ≤ M.postProb₁ d
    · have hopt := (isModelSelectionAction_of_ge hp).mp hMS
      rw [isOptimalActionOn_iff] at hopt
      exact hopt.1
    · push Not at hp
      have hopt := (isModelSelectionAction_of_lt hp).mp hMS
      rw [isOptimalActionOn_iff] at hopt
      exact hopt.1
  exact bayes_optimal_posterior_loss M hMA ha_mem

end BayesianOptimality

/-! ### Theorem 2: Frequentist Optimality of Model Averaging -/

section FrequentistOptimality

variable {Ω 𝒟 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒟]

/-- Frequentist risk $R(\delta) = \mathbb{E}_{\mathcal{G}^{\mathrm{true}},
\boldsymbol{\theta}^{\mathrm{true}}, \mathbf{D}}[L(\delta(\mathbf{D}),
\mathcal{G}^{\mathrm{true}}, \boldsymbol{\theta}^{\mathrm{true}})]$ of a decision rule
$\delta : \mathcal{D} \to \mathcal{A}$. -/
@[nolint defsWithUnderscore]
noncomputable def frequentistRisk
    (M : HierarchicalCausalModel Ω 𝒟 𝒜) (δ : 𝒟 → 𝒜) : ℝ :=
  ∫ ω, M.loss (δ (M.data ω)) ω ∂(M.prob : Measure Ω)

/-- Unapplied definitional equation for `frequentistRisk`. -/
theorem frequentistRisk_def (M : HierarchicalCausalModel Ω 𝒟 𝒜) :
    frequentistRisk M = fun δ ↦ ∫ ω, M.loss (δ (M.data ω)) ω ∂(M.prob : Measure Ω) := by
  ext δ
  cases M
  simp [frequentistRisk]

@[simp]
theorem frequentistRisk_apply (M : HierarchicalCausalModel Ω 𝒟 𝒜) (δ : 𝒟 → 𝒜) :
    frequentistRisk M δ = ∫ ω, M.loss (δ (M.data ω)) ω ∂(M.prob : Measure Ω) := by
  cases M
  simp [frequentistRisk]

private theorem integrable_finiteRange_comp
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (M : HierarchicalCausalModel Ω 𝒟 𝒜) (F : 𝒜 → Ω → ℝ)
    (hF : ∀ a, Integrable (F a) (M.prob : Measure Ω))
    {δ : 𝒟 → 𝒜} (hδ : Measurable δ) (S : Finset 𝒜) (hS : ∀ d, δ d ∈ S) :
    Integrable (fun ω ↦ F (δ (M.data ω)) ω) (M.prob : Measure Ω) := by
  let E : 𝒜 → Set Ω := fun a ↦ M.data ⁻¹' (δ ⁻¹' {a})
  have hE_meas : ∀ a, MeasurableSet (E a) := fun a ↦
    M.measurable_data (hδ (measurableSet_singleton a))
  have hE_univ : (⋃ a ∈ S, E a) = Set.univ := by
    ext ω
    simp only [mem_iUnion, exists_prop, mem_univ, iff_true, E, mem_preimage, mem_singleton_iff]
    exact ⟨δ (M.data ω), hS (M.data ω), rfl⟩
  rw [← integrableOn_univ, ← hE_univ, integrableOn_finset_iUnion]
  intro a _
  refine (hF a).integrableOn.congr_fun (fun ω hω ↦ ?_) (hE_meas a)
  simp only [E, mem_preimage, mem_singleton_iff] at hω
  rw [hω]

private theorem integrable_finiteRange_loss
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (M : HierarchicalCausalModel Ω 𝒟 𝒜) {δ : 𝒟 → 𝒜} (hδ : Measurable δ)
    (S : Finset 𝒜) (hS : ∀ d, δ d ∈ S) :
    Integrable (fun ω ↦ M.loss (δ (M.data ω)) ω) (M.prob : Measure Ω) :=
  integrable_finiteRange_comp M M.loss M.integrable_loss hδ S hS

private theorem integrable_finiteRange_postLoss
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (M : HierarchicalCausalModel Ω 𝒟 𝒜) {δ : 𝒟 → 𝒜} (hδ : Measurable δ)
    (S : Finset 𝒜) (hS : ∀ d, δ d ∈ S) :
    Integrable (fun ω ↦ modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
      (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) (δ (M.data ω)))
      (M.prob : Measure Ω) :=
  integrable_finiteRange_comp M
    (fun a ω ↦ modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
      (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) a)
    M.integrable_postLoss hδ S hS

private theorem integral_eq_sum_fiber
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (M : HierarchicalCausalModel Ω 𝒟 𝒜) {δ : 𝒟 → 𝒜} (hδ : Measurable δ)
    (S : Finset 𝒜) (hS : ∀ d, δ d ∈ S)
    (f : Ω → ℝ) (hf : Integrable f (M.prob : Measure Ω)) :
    ∫ ω, f ω ∂(M.prob : Measure Ω) =
      ∑ a ∈ S, ∫ ω in M.data ⁻¹' (δ ⁻¹' {a}), f ω ∂(M.prob : Measure Ω) := by
  classical
  let μ : Measure Ω := (M.prob : Measure Ω)
  let E : 𝒜 → Set Ω := fun a ↦ M.data ⁻¹' (δ ⁻¹' {a})
  have hE_meas : ∀ a, MeasurableSet (E a) := fun a ↦
    M.measurable_data (hδ (measurableSet_singleton a))
  have hE_uniq : ∀ ω, ∀ a ∈ S, ω ∈ E a ↔ a = δ (M.data ω) := fun ω a _ ↦ by
    simp only [E, mem_preimage, mem_singleton_iff, eq_comm]
  have hsum : ∀ ω, (∑ a ∈ S, (E a).indicator f ω) = f ω := fun ω ↦ by
    rw [Finset.sum_eq_single (δ (M.data ω))]
    · rw [indicator_of_mem ((hE_uniq ω _ (hS (M.data ω))).mpr rfl)]
    · intro b hbS hbne
      exact indicator_of_notMem (fun hmem ↦ hbne ((hE_uniq ω b hbS).mp hmem)) _
    · intro hnot
      exact absurd (hS (M.data ω)) hnot
  have hint_sum : ∀ (T : Finset 𝒜) {g : 𝒜 → Ω → ℝ}, (∀ a ∈ T, Integrable (g a) μ) →
      Integrable (fun ω ↦ ∑ a ∈ T, g a ω) μ ∧
        ∫ ω, ∑ a ∈ T, g a ω ∂μ = ∑ a ∈ T, ∫ ω, g a ω ∂μ := by
    intro T g hg
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hs := ih (fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
      have ha_int := hg a (Finset.mem_insert_self a s)
      have hfn : (fun ω ↦ ∑ b ∈ insert a s, g b ω) = fun ω ↦ g a ω + ∑ b ∈ s, g b ω := by
        ext ω; exact Finset.sum_insert ha
      refine ⟨?_, ?_⟩
      · rw [hfn]; exact ha_int.add hs.1
      · simp only [Finset.sum_insert ha]; rw [integral_add ha_int hs.1, hs.2]
  have hfn : f = fun ω ↦ ∑ a ∈ S, (E a).indicator f ω := by
    ext ω; exact (hsum ω).symm
  rw [hfn, (hint_sum S (fun a _ ↦ hf.indicator (hE_meas a))).2]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_indicator (hE_meas a)]
  exact setIntegral_congr_fun (hE_meas a) fun ω _ ↦ (hsum ω).symm

/-- Law of total expectation for any finite-range measurable decision rule
$\delta : \mathcal{D} \to S \subseteq \mathcal{A}$ (e.g. binary treatment rules
$\delta(\mathbf{D}) \in \{0, 1\}$): frequentist risk equals the expected posterior model-averaged
loss derived unconditionally from `M.disintegration` on fibers $\delta^{-1}(\{a\})$. -/
theorem frequentistRisk_eq_expected_posterior_of_finiteRange
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (M : HierarchicalCausalModel Ω 𝒟 𝒜) {δ : 𝒟 → 𝒜} (hδ : Measurable δ)
    (S : Finset 𝒜) (hS : ∀ d, δ d ∈ S) :
    frequentistRisk M δ =
      ∫ ω, modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
        (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) (δ (M.data ω))
        ∂(M.prob : Measure Ω) := by
  let μ : Measure Ω := (M.prob : Measure Ω)
  let E : 𝒜 → Set Ω := fun a ↦ M.data ⁻¹' (δ ⁻¹' {a})
  have hE_meas : ∀ a, MeasurableSet (E a) := fun a ↦
    M.measurable_data (hδ (measurableSet_singleton a))
  have hlhs_eq := integral_eq_sum_fiber M hδ S hS _ (integrable_finiteRange_loss M hδ S hS)
  have hrhs_eq := integral_eq_sum_fiber M hδ S hS _ (integrable_finiteRange_postLoss M hδ S hS)
  rw [frequentistRisk_apply, hlhs_eq, hrhs_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcongr_lhs : ∫ ω in E a, M.loss (δ (M.data ω)) ω ∂μ = ∫ ω in E a, M.loss a ω ∂μ := by
    refine setIntegral_congr_fun (hE_meas a) fun ω hω ↦ ?_
    simp only [E, mem_preimage, mem_singleton_iff] at hω
    rw [hω]
  have hcongr_rhs : ∫ ω in E a, modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
      (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) (δ (M.data ω)) ∂μ =
      ∫ ω in E a, modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
        (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) a ∂μ := by
    refine setIntegral_congr_fun (hE_meas a) fun ω hω ↦ ?_
    simp only [E, mem_preimage, mem_singleton_iff] at hω
    rw [hω]
  rw [hcongr_lhs, hcongr_rhs, M.disintegration a (hδ (measurableSet_singleton a))]

private theorem integrable_simpleFunc_loss
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (M : HierarchicalCausalModel Ω 𝒟 𝒜) (s : SimpleFunc 𝒟 𝒜) :
    Integrable (fun ω ↦ M.loss (s (M.data ω)) ω) (M.prob : Measure Ω) :=
  integrable_finiteRange_loss M s.measurable s.range (fun d ↦ s.mem_range_self d)

private theorem integrable_simpleFunc_postLoss
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (M : HierarchicalCausalModel Ω 𝒟 𝒜) (s : SimpleFunc 𝒟 𝒜) :
    Integrable (fun ω ↦ modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
      (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) (s (M.data ω)))
      (M.prob : Measure Ω) :=
  integrable_finiteRange_postLoss M s.measurable s.range (fun d ↦ s.mem_range_self d)

private theorem integrable_postLoss_of_measurable
    [MetricSpace 𝒜] [MeasurableSpace 𝒜] [BorelSpace 𝒜]
    (M : HierarchicalCausalModel Ω 𝒟 𝒜) {A : Set 𝒜} (hA_ne : A.Nonempty) (hA : IsCompact A)
    {δ : 𝒟 → 𝒜} (hδ_meas : Measurable δ) (hδ_mem : ∀ d, δ d ∈ A)
    (hcond₁_cont : ∀ d, ContinuousOn (fun a ↦ M.condLoss₁ a d) A)
    (hcond₂_cont : ∀ d, ContinuousOn (fun a ↦ M.condLoss₂ a d) A)
    {boundPost : Ω → ℝ}
    (hboundPost_int : Integrable boundPost (M.prob : Measure Ω))
    (hboundPost : ∀ a ∈ A, ∀ ω,
      ‖modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
        (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) a‖ ≤ boundPost ω) :
    Integrable (fun ω ↦ modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
      (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) (δ (M.data ω)))
      (M.prob : Measure Ω) := by
  have : TopologicalSpace.SeparableSpace A := hA.isSeparable.separableSpace
  obtain ⟨a₀, ha₀⟩ := hA_ne
  let s : ℕ → SimpleFunc 𝒟 𝒜 := fun n ↦ SimpleFunc.approxOn δ hδ_meas A a₀ ha₀ n
  have hs_mem : ∀ n d, s n d ∈ A := fun n d ↦ SimpleFunc.approxOn_mem hδ_meas ha₀ n d
  have hs_tendsto : ∀ d, Filter.Tendsto (fun n ↦ s n d) Filter.atTop (nhds (δ d)) := fun d ↦
    SimpleFunc.tendsto_approxOn hδ_meas ha₀ (subset_closure (hδ_mem d))
  have hmeas_seq : ∀ n, AEStronglyMeasurable (fun ω ↦ modelAveragedLoss
      (fun x ↦ M.condLoss₁ x (M.data ω)) (fun x ↦ M.condLoss₂ x (M.data ω))
      (M.postProb₁ (M.data ω)) (s n (M.data ω))) (M.prob : Measure Ω) :=
    fun n ↦ (integrable_simpleFunc_postLoss M (s n)).aestronglyMeasurable
  have hlim_seq : ∀ ω, Filter.Tendsto (fun n ↦ modelAveragedLoss
      (fun x ↦ M.condLoss₁ x (M.data ω)) (fun x ↦ M.condLoss₂ x (M.data ω))
      (M.postProb₁ (M.data ω)) (s n (M.data ω))) Filter.atTop
      (nhds (modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
        (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) (δ (M.data ω)))) := by
    intro ω
    have hcont_post : ContinuousOn (fun a ↦ modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
        (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) a) A := by
      have hfn : (fun a ↦ modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
          (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) a) =
          fun a ↦ M.postProb₁ (M.data ω) * M.condLoss₁ a (M.data ω) +
            (1 - M.postProb₁ (M.data ω)) * M.condLoss₂ a (M.data ω) := by
        ext a; simp
      rw [hfn]
      exact (continuousOn_const.mul (hcond₁_cont (M.data ω))).add
        (continuousOn_const.mul (hcond₂_cont (M.data ω)))
    have hcont_at : ContinuousWithinAt (fun a ↦ modelAveragedLoss
        (fun x ↦ M.condLoss₁ x (M.data ω)) (fun x ↦ M.condLoss₂ x (M.data ω))
        (M.postProb₁ (M.data ω)) a) A (δ (M.data ω)) :=
      hcont_post (δ (M.data ω)) (hδ_mem (M.data ω))
    have ht_within : Filter.Tendsto (fun n ↦ s n (M.data ω)) Filter.atTop
        (nhdsWithin (δ (M.data ω)) A) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hs_tendsto (M.data ω))
        (Filter.Eventually.of_forall fun n ↦ hs_mem n (M.data ω))
    exact hcont_at.tendsto.comp ht_within
  have hmeas_lim : AEStronglyMeasurable (fun ω ↦ modelAveragedLoss
      (fun x ↦ M.condLoss₁ x (M.data ω)) (fun x ↦ M.condLoss₂ x (M.data ω))
      (M.postProb₁ (M.data ω)) (δ (M.data ω))) (M.prob : Measure Ω) :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop hmeas_seq (Filter.Eventually.of_forall hlim_seq)
  exact hboundPost_int.mono' hmeas_lim
    (Filter.Eventually.of_forall fun ω ↦ hboundPost _ (hδ_mem (M.data ω)) ω)

/-- Law of total expectation for any measurable decision rule $\delta : \mathcal{D} \to A$ into
a nonempty compact metric action set $A \subseteq \mathcal{A}$, proved via simple-function
approximation
and dominated convergence. -/
theorem frequentistRisk_eq_expected_posterior_of_measurable
    [MetricSpace 𝒜] [MeasurableSpace 𝒜] [BorelSpace 𝒜]
    (M : HierarchicalCausalModel Ω 𝒟 𝒜) {A : Set 𝒜} (hA_ne : A.Nonempty) (hA : IsCompact A)
    {δ : 𝒟 → 𝒜} (hδ_meas : Measurable δ) (hδ_mem : ∀ d, δ d ∈ A)
    (hloss_cont : ∀ ω, ContinuousOn (fun a ↦ M.loss a ω) A)
    (hcond₁_cont : ∀ d, ContinuousOn (fun a ↦ M.condLoss₁ a d) A)
    (hcond₂_cont : ∀ d, ContinuousOn (fun a ↦ M.condLoss₂ a d) A)
    {boundLoss boundPost : Ω → ℝ}
    (hboundLoss_int : Integrable boundLoss (M.prob : Measure Ω))
    (hboundPost_int : Integrable boundPost (M.prob : Measure Ω))
    (hboundLoss : ∀ a ∈ A, ∀ ω, ‖M.loss a ω‖ ≤ boundLoss ω)
    (hboundPost : ∀ a ∈ A, ∀ ω,
      ‖modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
        (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) a‖ ≤ boundPost ω) :
    frequentistRisk M δ =
      ∫ ω, modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
        (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) (δ (M.data ω))
        ∂(M.prob : Measure Ω) := by
  have : TopologicalSpace.SeparableSpace A := hA.isSeparable.separableSpace
  obtain ⟨a₀, ha₀⟩ := hA_ne
  let s : ℕ → SimpleFunc 𝒟 𝒜 := fun n ↦ SimpleFunc.approxOn δ hδ_meas A a₀ ha₀ n
  have hs_mem : ∀ n d, s n d ∈ A := fun n d ↦ SimpleFunc.approxOn_mem hδ_meas ha₀ n d
  have hs_tendsto : ∀ d, Filter.Tendsto (fun n ↦ s n d) Filter.atTop (nhds (δ d)) := fun d ↦
    SimpleFunc.tendsto_approxOn hδ_meas ha₀ (subset_closure (hδ_mem d))
  have hs_eq : ∀ n, frequentistRisk M (s n) =
      ∫ ω, modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
        (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) (s n (M.data ω))
        ∂(M.prob : Measure Ω) := fun n ↦
    frequentistRisk_eq_expected_posterior_of_finiteRange M (s n).measurable (s n).range
      (fun d ↦ (s n).mem_range_self d)
  have hlim_loss : Filter.Tendsto
      (fun n ↦ ∫ ω, M.loss (s n (M.data ω)) ω ∂(M.prob : Measure Ω))
      Filter.atTop (nhds (∫ ω, M.loss (δ (M.data ω)) ω ∂(M.prob : Measure Ω))) := by
    refine tendsto_integral_of_dominated_convergence boundLoss
      (fun n ↦ (integrable_simpleFunc_loss M (s n)).aestronglyMeasurable)
      hboundLoss_int
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ hboundLoss _ (hs_mem n (M.data ω)) ω)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hcont_at : ContinuousWithinAt (fun a ↦ M.loss a ω) A (δ (M.data ω)) :=
      hloss_cont ω (δ (M.data ω)) (hδ_mem (M.data ω))
    have ht_within : Filter.Tendsto (fun n ↦ s n (M.data ω)) Filter.atTop
        (nhdsWithin (δ (M.data ω)) A) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hs_tendsto (M.data ω))
        (Filter.Eventually.of_forall fun n ↦ hs_mem n (M.data ω))
    exact hcont_at.tendsto.comp ht_within
  have hlim_post : Filter.Tendsto
      (fun n ↦ ∫ ω, modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
        (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) (s n (M.data ω))
        ∂(M.prob : Measure Ω))
      Filter.atTop
      (nhds (∫ ω, modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
        (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) (δ (M.data ω))
        ∂(M.prob : Measure Ω))) := by
    refine tendsto_integral_of_dominated_convergence boundPost
      (fun n ↦ (integrable_simpleFunc_postLoss M (s n)).aestronglyMeasurable)
      hboundPost_int
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ hboundPost _ (hs_mem n (M.data ω)) ω)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hcont_post : ContinuousOn (fun a ↦ modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
        (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) a) A := by
      have hfn : (fun a ↦ modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
          (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) a) =
          fun a ↦ M.postProb₁ (M.data ω) * M.condLoss₁ a (M.data ω) +
            (1 - M.postProb₁ (M.data ω)) * M.condLoss₂ a (M.data ω) := by
        ext a; simp
      rw [hfn]
      exact (continuousOn_const.mul (hcond₁_cont (M.data ω))).add
        (continuousOn_const.mul (hcond₂_cont (M.data ω)))
    have hcont_at : ContinuousWithinAt (fun a ↦ modelAveragedLoss
        (fun x ↦ M.condLoss₁ x (M.data ω)) (fun x ↦ M.condLoss₂ x (M.data ω))
        (M.postProb₁ (M.data ω)) a) A (δ (M.data ω)) :=
      hcont_post (δ (M.data ω)) (hδ_mem (M.data ω))
    have ht_within : Filter.Tendsto (fun n ↦ s n (M.data ω)) Filter.atTop
        (nhdsWithin (δ (M.data ω)) A) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hs_tendsto (M.data ω))
        (Filter.Eventually.of_forall fun n ↦ hs_mem n (M.data ω))
    exact hcont_at.tendsto.comp ht_within
  have hlim_loss' : Filter.Tendsto (fun n ↦ frequentistRisk M (s n)) Filter.atTop
      (nhds (frequentistRisk M δ)) := by
    simpa only [frequentistRisk_apply] using hlim_loss
  have hlim_loss'' : Filter.Tendsto (fun n ↦ frequentistRisk M (s n)) Filter.atTop
      (nhds (∫ ω, modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
        (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) (δ (M.data ω))
        ∂(M.prob : Measure Ω))) := by
    simpa only [hs_eq] using hlim_post
  exact tendsto_nhds_unique hlim_loss' hlim_loss''

/-- Under a well-specified hierarchical causal model, a measurable finite-range model-averaging
rule $\delta_{MA}$ achieves frequentist risk at most that of any measurable finite-range feasible
rule $\delta$. -/
theorem frequentist_optimal_modelAveraging_of_finiteRange
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (M : HierarchicalCausalModel Ω 𝒟 𝒜) {A : Set 𝒜} {δ_MA δ : 𝒟 → 𝒜}
    (hδ_MA_meas : Measurable δ_MA) (hδ_meas : Measurable δ)
    (S_MA S : Finset 𝒜) (hS_MA : ∀ d, δ_MA d ∈ S_MA) (hS : ∀ d, δ d ∈ S)
    (hMA : ∀ d, IsModelAveragingAction A (fun x ↦ M.condLoss₁ x d)
      (fun x ↦ M.condLoss₂ x d) (M.postProb₁ d) (δ_MA d))
    (hδ : ∀ d, δ d ∈ A) :
    frequentistRisk M δ_MA ≤ frequentistRisk M δ := by
  have hint_post_MA : Integrable (fun ω ↦ modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
      (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) (δ_MA (M.data ω)))
      (M.prob : Measure Ω) :=
    integrable_finiteRange_postLoss M hδ_MA_meas S_MA hS_MA
  have hint_post_δ : Integrable (fun ω ↦ modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
      (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) (δ (M.data ω)))
      (M.prob : Measure Ω) :=
    integrable_finiteRange_postLoss M hδ_meas S hS
  rw [frequentistRisk_eq_expected_posterior_of_finiteRange M hδ_MA_meas S_MA hS_MA,
    frequentistRisk_eq_expected_posterior_of_finiteRange M hδ_meas S hS]
  exact integral_mono hint_post_MA hint_post_δ fun ω ↦
    bayes_optimal_posterior_loss M (hMA (M.data ω)) (hδ (M.data ω))

/-- Under compactness/continuity regularity and a well-specified hierarchical causal model, any
measurable model-averaging decision
rule $\delta_{MA}(\mathbf{D})$ minimizes frequentist risk $R(\delta)$ over all measurable
decision rules $\delta : \mathcal{D} \to A$. -/
theorem frequentist_optimal_modelAveraging
    [MetricSpace 𝒜] [MeasurableSpace 𝒜] [BorelSpace 𝒜]
    (M : HierarchicalCausalModel Ω 𝒟 𝒜) {A : Set 𝒜} (hA_ne : A.Nonempty) (hA : IsCompact A)
    {δ_MA δ : 𝒟 → 𝒜}
    (hδ_MA_meas : Measurable δ_MA) (hδ_meas : Measurable δ)
    (hMA : ∀ d, IsModelAveragingAction A (fun x ↦ M.condLoss₁ x d)
      (fun x ↦ M.condLoss₂ x d) (M.postProb₁ d) (δ_MA d))
    (hδ : ∀ d, δ d ∈ A)
    (hloss_cont : ∀ ω, ContinuousOn (fun a ↦ M.loss a ω) A)
    (hcond₁_cont : ∀ d, ContinuousOn (fun a ↦ M.condLoss₁ a d) A)
    (hcond₂_cont : ∀ d, ContinuousOn (fun a ↦ M.condLoss₂ a d) A)
    {boundLoss boundPost : Ω → ℝ}
    (hboundLoss_int : Integrable boundLoss (M.prob : Measure Ω))
    (hboundPost_int : Integrable boundPost (M.prob : Measure Ω))
    (hboundLoss : ∀ a ∈ A, ∀ ω, ‖M.loss a ω‖ ≤ boundLoss ω)
    (hboundPost : ∀ a ∈ A, ∀ ω,
      ‖modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
        (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) a‖ ≤ boundPost ω) :
    frequentistRisk M δ_MA ≤ frequentistRisk M δ := by
  have hMA_mem : ∀ d, δ_MA d ∈ A := fun d ↦
    (isModelAveragingAction_iff.mp (hMA d)).1
  have hint_post_MA : Integrable (fun ω ↦ modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
      (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) (δ_MA (M.data ω)))
      (M.prob : Measure Ω) :=
    integrable_postLoss_of_measurable M hA_ne hA hδ_MA_meas hMA_mem hcond₁_cont hcond₂_cont
      hboundPost_int hboundPost
  have hint_post_δ : Integrable (fun ω ↦ modelAveragedLoss (fun x ↦ M.condLoss₁ x (M.data ω))
      (fun x ↦ M.condLoss₂ x (M.data ω)) (M.postProb₁ (M.data ω)) (δ (M.data ω)))
      (M.prob : Measure Ω) :=
    integrable_postLoss_of_measurable M hA_ne hA hδ_meas hδ hcond₁_cont hcond₂_cont
      hboundPost_int hboundPost
  rw [frequentistRisk_eq_expected_posterior_of_measurable M hA_ne hA hδ_MA_meas hMA_mem
      hloss_cont hcond₁_cont hcond₂_cont hboundLoss_int hboundPost_int hboundLoss hboundPost,
    frequentistRisk_eq_expected_posterior_of_measurable M hA_ne hA hδ_meas hδ
      hloss_cont hcond₁_cont hcond₂_cont hboundLoss_int hboundPost_int hboundLoss hboundPost]
  exact integral_mono hint_post_MA hint_post_δ fun ω ↦
    bayes_optimal_posterior_loss M (hMA (M.data ω)) (hδ (M.data ω))

end FrequentistOptimality

/-! ### Proposition 4: Suboptimality Under Model Misspecification -/

section Misspecification

/-- Quadratic marginal-effect intervention loss
$L(a; E_i, \lambda) = \frac{1}{2}(E_i - a)^2 + \lambda a^2$. -/
@[nolint defsWithUnderscore]
noncomputable def quadraticMarginalLoss (E lam a : ℝ) : ℝ :=
  (1 / 2) * (E - a) ^ 2 + lam * a ^ 2

@[simp]
theorem quadraticMarginalLoss_apply (E lam a : ℝ) :
    quadraticMarginalLoss E lam a = (1 / 2) * (E - a) ^ 2 + lam * a ^ 2 := by
  simp [quadraticMarginalLoss]

/-- Exact square-completion lower bound for `quadraticMarginalLoss` when $0 \le \lambda$:
$L(a; E, \lambda) - L\!\left(\frac{E}{1 + 2\lambda}; E, \lambda\right) =
\left(\frac{1}{2} + \lambda\right)\left(a - \frac{E}{1 + 2\lambda}\right)^2 \ge 0$. -/
theorem quadraticMarginalLoss_sub_opt {E lam a : ℝ} (hlam : 0 ≤ lam) :
    quadraticMarginalLoss E lam a - quadraticMarginalLoss E lam (E / (1 + 2 * lam)) =
      (1 / 2 + lam) * (a - E / (1 + 2 * lam)) ^ 2 := by
  have hden : 1 + 2 * lam ≠ 0 := by linarith
  simp only [quadraticMarginalLoss_apply]
  field_simp [hden]
  ring

/-- Global optimality of $a^* = \frac{E}{1 + 2\lambda}$ for `quadraticMarginalLoss` on any
feasible set $A \subseteq \mathbb{R}$ containing $a^*$ when $0 \le \lambda$. -/
theorem quadraticMarginalLoss_isOptimalActionOn {A : Set ℝ} {E lam : ℝ}
    (hlam : 0 ≤ lam) (hmem : E / (1 + 2 * lam) ∈ A) :
    IsOptimalActionOn A (quadraticMarginalLoss E lam) (E / (1 + 2 * lam)) := by
  rw [isOptimalActionOn_iff]
  refine ⟨hmem, fun x _ ↦ ?_⟩
  have hdiff := quadraticMarginalLoss_sub_opt (E := E) (lam := lam) (a := x) hlam
  have hnonneg : 0 ≤ (1 / 2 + lam) * (x - E / (1 + 2 * lam)) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Closed-form model-averaging optimality for quadratic marginal-effect losses:
$a_{MA} = \frac{p_1 E_1 + (1 - p_1) E_2}{1 + 2\lambda}$ minimizes $p_1 L(a; E_1, \lambda) +
(1 - p_1) L(a; E_2, \lambda)$ over any $A \subseteq \mathbb{R}$ containing $a_{MA}$. -/
theorem quadraticMarginalLoss_modelAveraging {A : Set ℝ} {E₁ E₂ lam p₁ : ℝ}
    (hlam : 0 ≤ lam)
    (hmem : (p₁ * E₁ + (1 - p₁) * E₂) / (1 + 2 * lam) ∈ A) :
    IsModelAveragingAction A (quadraticMarginalLoss E₁ lam) (quadraticMarginalLoss E₂ lam)
      p₁ ((p₁ * E₁ + (1 - p₁) * E₂) / (1 + 2 * lam)) := by
  rw [isModelAveragingAction_iff]
  refine ⟨hmem, fun x _ ↦ ?_⟩
  have hden : 1 + 2 * lam ≠ 0 := by linarith
  set a_MA := (p₁ * E₁ + (1 - p₁) * E₂) / (1 + 2 * lam)
  have hid :
      (p₁ * quadraticMarginalLoss E₁ lam x + (1 - p₁) * quadraticMarginalLoss E₂ lam x) -
      (p₁ * quadraticMarginalLoss E₁ lam a_MA + (1 - p₁) * quadraticMarginalLoss E₂ lam a_MA) =
      (1 / 2 + lam) * (x - a_MA) ^ 2 := by
    simp only [quadraticMarginalLoss_apply, a_MA]
    field_simp [hden]
    ring
  have hnonneg : 0 ≤ (1 / 2 + lam) * (x - a_MA) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- When the analyst's posterior structure probability $p_1^{\mathrm{analyst}}$ is misspecified
relative to the true data-generating probability $p_1^{\mathrm{true}}$, model selection can achieve
strictly lower true expected loss than model averaging.
Concretely, for quadratic marginal-effect loss with $E_1 = 2, E_2 = 0, \lambda = 0$,
$p_1^{\mathrm{true}} = 1$, and $p_1^{\mathrm{analyst}} = 3/5$, model selection chooses $a_{MS} = 2$
with true expected loss $0$, whereas model averaging chooses $a_{MA} = 6/5$ with true expected
loss $8/25 > 0$. -/
theorem misspecified_posterior_suboptimal :
    ∃ (R₁ R₂ : ℝ → ℝ) (p_true p_analyst a_MS a_MA : ℝ),
      p_true ∈ Icc (0 : ℝ) 1 ∧
      p_analyst ∈ Icc (0 : ℝ) 1 ∧
      IsModelSelectionAction Set.univ R₁ R₂ p_analyst a_MS ∧
      IsModelAveragingAction Set.univ R₁ R₂ p_analyst a_MA ∧
      modelAveragedLoss R₁ R₂ p_true a_MS < modelAveragedLoss R₁ R₂ p_true a_MA := by
  refine ⟨quadraticMarginalLoss 2 0, quadraticMarginalLoss 0 0, 1, 3 / 5, 2, 6 / 5,
    by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [isModelSelectionAction_of_ge (by norm_num)]
    simpa using quadraticMarginalLoss_isOptimalActionOn (A := Set.univ) (E := 2) (lam := 0)
      le_rfl (mem_univ _)
  · convert quadraticMarginalLoss_modelAveraging (A := Set.univ) (E₁ := 2) (E₂ := 0)
      (lam := 0) (p₁ := 3 / 5) le_rfl (mem_univ _) using 1
    norm_num
  · simp only [modelAveragedLoss_apply, quadraticMarginalLoss_apply]
    norm_num

end Misspecification

/-! ### Example 3: Failure Under Extreme Loss Functions -/

section ExtremeLoss

/-- Hard-threshold loss function:
$L(a, \mathcal{G}_i, \boldsymbol{\theta}_i) = 0$ if $|\mathrm{ATE}_i \cdot a| > \tau$, and $M$
otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def extremeThresholdLoss (ate τ M a : ℝ) : ℝ :=
  if τ < |ate * a| then 0 else M

@[simp]
theorem extremeThresholdLoss_apply (ate τ M a : ℝ) :
    extremeThresholdLoss ate τ M a = if τ < |ate * a| then 0 else M := by
  simp [extremeThresholdLoss]

/-- Under hard-threshold loss with opposite-sign causal effects $\mathrm{ATE}_1 = 1$,
$\mathrm{ATE}_2 = -1$, threshold $0 < \tau < 1$, penalty $M > 0$, and balanced posterior
$p_1 = 1/2$:
1. $a^*_1 = 1$ minimizes loss under $\mathcal{G}_1$ and $a^*_2 = -1$ minimizes loss under
   $\mathcal{G}_2$.
2. Averaging the structure-optimal actions yields $p_1 a^*_1 + (1 - p_1) a^*_2 = 0$, incurring
   expected loss $M$ under both structures.
3. Model selection chooses $a_{MS} = 1$, incurring expected loss $0 < M$. -/
theorem extremeThresholdLoss_actionAveraging_fails
    {τ M : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hM : 0 < M) :
    let R₁ := extremeThresholdLoss 1 τ M
    let R₂ := extremeThresholdLoss (-1) τ M
    let p₁ : ℝ := 2⁻¹
    let a₁ : ℝ := 1
    let a₂ : ℝ := -1
    IsOptimalActionOn Set.univ R₁ a₁ ∧
    IsOptimalActionOn Set.univ R₂ a₂ ∧
    modelAveragedLoss R₁ R₂ p₁ (p₁ * a₁ + (1 - p₁) * a₂) = M ∧
    IsModelSelectionAction Set.univ R₁ R₂ p₁ a₁ ∧
    modelAveragedLoss R₁ R₂ p₁ a₁ = 0 ∧
    modelAveragedLoss R₁ R₂ p₁ a₁ <
      modelAveragedLoss R₁ R₂ p₁ (p₁ * a₁ + (1 - p₁) * a₂) := by
  dsimp only
  have h1_opt : IsOptimalActionOn Set.univ (extremeThresholdLoss 1 τ M) 1 := by
    rw [isOptimalActionOn_iff]
    refine ⟨mem_univ _, fun x _ ↦ ?_⟩
    simp only [extremeThresholdLoss_apply, one_mul, abs_one]
    split_ifs <;> linarith
  have h2_opt : IsOptimalActionOn Set.univ (extremeThresholdLoss (-1) τ M) (-1) := by
    rw [isOptimalActionOn_iff]
    refine ⟨mem_univ _, fun x _ ↦ ?_⟩
    have habs : |(-1 : ℝ) * (-1 : ℝ)| = 1 := by norm_num
    simp only [extremeThresholdLoss_apply, habs]
    split_ifs <;> linarith
  have havg : (2⁻¹ : ℝ) * 1 + (1 - 2⁻¹) * (-1) = 0 := by norm_num
  have hloss_avg : modelAveragedLoss (extremeThresholdLoss 1 τ M)
      (extremeThresholdLoss (-1) τ M) 2⁻¹ ((2⁻¹ : ℝ) * 1 + (1 - 2⁻¹) * (-1)) = M := by
    rw [havg]
    simp only [modelAveragedLoss_apply, extremeThresholdLoss_apply, mul_zero, abs_zero]
    split_ifs
    · linarith
    · ring
  have hMS : IsModelSelectionAction Set.univ (extremeThresholdLoss 1 τ M)
      (extremeThresholdLoss (-1) τ M) 2⁻¹ 1 := by
    rw [isModelSelectionAction_of_ge le_rfl]
    exact h1_opt
  have hloss_MS : modelAveragedLoss (extremeThresholdLoss 1 τ M)
      (extremeThresholdLoss (-1) τ M) 2⁻¹ 1 = 0 := by
    have habs1 : |(1 : ℝ) * 1| = 1 := by norm_num
    have habs2 : |(-1 : ℝ) * 1| = 1 := by norm_num
    simp only [modelAveragedLoss_apply, extremeThresholdLoss_apply, habs1, habs2]
    split_ifs
    linarith
  refine ⟨h1_opt, h2_opt, hloss_avg, hMS, hloss_MS, ?_⟩
  linarith

/-- Clarification for Example 3 (`BivariateCausalDecisions.tex:402-413`): unlike convex action
averaging (`extremeThresholdLoss_actionAveraging_fails`), Bayes loss-minimizing model averaging
(`IsModelAveragingAction`, Eq. (15)) cannot select $a = 0$ (which incurs loss $M > 0$), and every
model-averaging action achieves expected loss $0$ (e.g. at $a = 1$), matching model selection. -/
theorem extremeThresholdLoss_modelAveraging_optimal
    {τ M : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hM : 0 < M) :
    let R₁ := extremeThresholdLoss 1 τ M
    let R₂ := extremeThresholdLoss (-1) τ M
    let p₁ : ℝ := 2⁻¹
    ¬ IsModelAveragingAction Set.univ R₁ R₂ p₁ 0 ∧
      IsModelAveragingAction Set.univ R₁ R₂ p₁ 1 ∧
      ∀ a_MA, IsModelAveragingAction Set.univ R₁ R₂ p₁ a_MA →
        modelAveragedLoss R₁ R₂ p₁ a_MA = 0 := by
  dsimp only
  have h1 : modelAveragedLoss (extremeThresholdLoss 1 τ M)
      (extremeThresholdLoss (-1) τ M) 2⁻¹ 1 = 0 := by
    have habs1 : |(1 : ℝ) * 1| = 1 := by norm_num
    have habs2 : |(-1 : ℝ) * 1| = 1 := by norm_num
    simp only [modelAveragedLoss_apply, extremeThresholdLoss_apply, habs1, habs2]
    split_ifs
    linarith
  have h0 : modelAveragedLoss (extremeThresholdLoss 1 τ M)
      (extremeThresholdLoss (-1) τ M) 2⁻¹ 0 = M := by
    simp only [modelAveragedLoss_apply, extremeThresholdLoss_apply, mul_zero, abs_zero]
    split_ifs
    · linarith
    · ring
  have hMA1 : IsModelAveragingAction Set.univ (extremeThresholdLoss 1 τ M)
      (extremeThresholdLoss (-1) τ M) 2⁻¹ 1 := by
    rw [isModelAveragingAction_iff]
    refine ⟨mem_univ _, fun x _ ↦ ?_⟩
    have hx_nonneg : 0 ≤ modelAveragedLoss (extremeThresholdLoss 1 τ M)
        (extremeThresholdLoss (-1) τ M) 2⁻¹ x := by
      simp only [modelAveragedLoss_apply, extremeThresholdLoss_apply]
      split_ifs <;> linarith
    simp only [modelAveragedLoss_apply] at h1 hx_nonneg
    linarith
  refine ⟨?_, hMA1, ?_⟩
  · intro hMA0
    rw [isModelAveragingAction_iff] at hMA0
    have hle := hMA0.2 1 (mem_univ _)
    simp only [modelAveragedLoss_apply] at h0 h1
    linarith
  · intro a_MA hMA
    rw [isModelAveragingAction_iff] at hMA
    have hle := hMA.2 1 (mem_univ _)
    have hnonneg : 0 ≤ modelAveragedLoss (extremeThresholdLoss 1 τ M)
        (extremeThresholdLoss (-1) τ M) 2⁻¹ a_MA := by
      simp only [modelAveragedLoss_apply, extremeThresholdLoss_apply]
      split_ifs <;> linarith
    simp only [modelAveragedLoss_apply] at h1 hnonneg ⊢
    linarith

end ExtremeLoss

/-! ### Intended-Domain Non-Vacuity Witness (Assumptions 1 & 2) -/

section NonVacuity

private noncomputable def witnessBoolMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private theorem witnessBoolMeasure_isProbability {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (witnessBoolMeasure p) where
  measure_univ := by
    simp only [witnessBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
    norm_num

private theorem witnessBoolMeasure_setIntegral {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Set Bool) (f : Bool → ℝ) :
    ∫ b in E, f b ∂witnessBoolMeasure p =
      p * E.indicator f true + (1 - p) * E.indicator f false := by
  have h1 : Integrable f ((ENNReal.ofReal p • Measure.dirac true).restrict E) :=
    ((Integrable.of_finite : Integrable f (Measure.dirac true)).smul_measure
      ENNReal.ofReal_lt_top.ne).restrict
  have h2 : Integrable f ((ENNReal.ofReal (1 - p) • Measure.dirac false).restrict E) :=
    ((Integrable.of_finite : Integrable f (Measure.dirac false)).smul_measure
      ENNReal.ofReal_lt_top.ne).restrict
  have hd : ∀ (b : Bool) (w : ℝ), 0 ≤ w →
      ∫ x in E, f x ∂(ENNReal.ofReal w • Measure.dirac b) = w * E.indicator f b := by
    intro b w hw
    rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hw, smul_eq_mul,
      ← integral_indicator (MeasurableSpace.measurableSet_top), integral_dirac]
  rw [witnessBoolMeasure, Measure.restrict_add, integral_add_measure h1 h2,
    hd true p hp0, hd false (1 - p) (sub_nonneg.mpr hp1)]

private noncomputable def witnessBoolProb (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityMeasure Bool :=
  ⟨witnessBoolMeasure p, witnessBoolMeasure_isProbability hp0 hp1⟩

private noncomputable def witnessHierarchicalModel :
    HierarchicalCausalModel (BivariateGraph × Bool) Bool ℝ :=
  HierarchicalCausalModel.ofTwoComponentMixture
    (witnessBoolProb (3 / 4) (by norm_num) (by norm_num))
    (witnessBoolProb (1 / 4) (by norm_num) (by norm_num))
    (π := 1 / 2) (by norm_num)
    id measurable_id
    (fun a g _ ↦ match g with
      | .g1 => quadraticMarginalLoss 2 (1 / 2) a
      | .g2 => quadraticMarginalLoss 0 (1 / 2) a)
    (fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
    (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite)
    (fun d ↦ if d then 3 / 4 else 1 / 4)
    measurable_from_top
    (fun d ↦ by cases d <;> norm_num)
    (fun a _ ↦ quadraticMarginalLoss 2 (1 / 2) a)
    (fun a _ ↦ quadraticMarginalLoss 0 (1 / 2) a)
    (fun _ ↦ measurable_const)
    (fun _ ↦ measurable_const)
    (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite)
    (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl)
    (fun g {E} _ _ _ _ ↦ by
      change (1 / 2 : ℝ) * ∫ b in E, (1 - (if b then (3 / 4 : ℝ) else 1 / 4)) * g b
          ∂witnessBoolMeasure (3 / 4) =
        (1 - 1 / 2 : ℝ) * ∫ b in E, (if b then (3 / 4 : ℝ) else 1 / 4) * g b
          ∂witnessBoolMeasure (1 / 4)
      rw [witnessBoolMeasure_setIntegral (by norm_num) (by norm_num) E,
        witnessBoolMeasure_setIntegral (by norm_num) (by norm_num) E]
      by_cases ht : true ∈ E <;> by_cases hf : false ∈ E <;>
        simp [Set.indicator, ht, hf] <;> ring)

private noncomputable def witnessDecisionProblem : RegularDecisionProblem ℝ where
  actions := Icc (-2 : ℝ) 2
  nonempty_actions := nonempty_Icc.mpr (by norm_num)
  isCompact_actions := isCompact_Icc
  expectedLoss₁ := quadraticMarginalLoss 2 (1 / 2)
  expectedLoss₂ := quadraticMarginalLoss 0 (1 / 2)
  continuousOn_expectedLoss₁ := by
    have hcont : Continuous (quadraticMarginalLoss 2 (1 / 2)) := by
      unfold quadraticMarginalLoss
      continuity
    exact hcont.continuousOn
  continuousOn_expectedLoss₂ := by
    have hcont : Continuous (quadraticMarginalLoss 0 (1 / 2)) := by
      unfold quadraticMarginalLoss
      continuity
    exact hcont.continuousOn

/-- Intended-domain non-vacuity witness showing that Assumptions 1 and 2 (`RegularDecisionProblem`
and `HierarchicalCausalModel`) are jointly satisfiable on a non-degenerate two-point data space
`Bool` with prior $\pi = 1/2$, distinct data-dependent posteriors
$p_1(\mathrm{true}) = 3/4 \neq 1/4 = p_1(\mathrm{false})$ in $(0, 1)$, distinct
structure-optimal actions $a^*_1 = 1 \neq 0 = a^*_2$ in $[-2, 2]$, and distinct interior
model-averaging actions $3/4 \neq 1/4$. -/
theorem nonvacuous_hierarchical_model_witness :
    ∃ (M : HierarchicalCausalModel (BivariateGraph × Bool) Bool ℝ)
      (P : RegularDecisionProblem ℝ) (a₁ a₂ a_MA_true a_MA_false : ℝ),
      (∀ d, M.postProb₁ d ∈ Ioo (0 : ℝ) 1) ∧
      M.postProb₁ true ≠ M.postProb₁ false ∧
      IsOptimalActionOn P.actions P.expectedLoss₁ a₁ ∧
      IsOptimalActionOn P.actions P.expectedLoss₂ a₂ ∧
      a₁ ≠ a₂ ∧
      IsModelAveragingAction P.actions (fun x ↦ M.condLoss₁ x true)
        (fun x ↦ M.condLoss₂ x true) (M.postProb₁ true) a_MA_true ∧
      IsModelAveragingAction P.actions (fun x ↦ M.condLoss₁ x false)
        (fun x ↦ M.condLoss₂ x false) (M.postProb₁ false) a_MA_false ∧
      a_MA_true ≠ a_MA_false := by
  refine ⟨witnessHierarchicalModel, witnessDecisionProblem, 1, 0, 3 / 4, 1 / 4,
    ?_, ?_, ?_, ?_, by norm_num, ?_, ?_, by norm_num⟩
  · intro d
    dsimp only [witnessHierarchicalModel, HierarchicalCausalModel.ofTwoComponentMixture]
    cases d <;> norm_num
  · dsimp only [witnessHierarchicalModel, HierarchicalCausalModel.ofTwoComponentMixture]
    norm_num
  · dsimp only [witnessDecisionProblem]
    convert quadraticMarginalLoss_isOptimalActionOn (A := Icc (-2 : ℝ) 2) (E := 2) (lam := 1 / 2)
      (by norm_num) (by norm_num) using 1
    norm_num
  · dsimp only [witnessDecisionProblem]
    convert quadraticMarginalLoss_isOptimalActionOn (A := Icc (-2 : ℝ) 2) (E := 0) (lam := 1 / 2)
      (by norm_num) (by norm_num) using 1
    norm_num
  · dsimp only [witnessHierarchicalModel, HierarchicalCausalModel.ofTwoComponentMixture,
      witnessDecisionProblem]
    change IsModelAveragingAction (Icc (-2 : ℝ) 2) (quadraticMarginalLoss 2 (1 / 2))
      (quadraticMarginalLoss 0 (1 / 2)) (3 / 4) (3 / 4)
    convert quadraticMarginalLoss_modelAveraging (A := Icc (-2 : ℝ) 2) (E₁ := 2) (E₂ := 0)
      (lam := 1 / 2) (p₁ := 3 / 4) (by norm_num) (by norm_num) using 1
    norm_num
  · dsimp only [witnessHierarchicalModel, HierarchicalCausalModel.ofTwoComponentMixture,
      witnessDecisionProblem]
    change IsModelAveragingAction (Icc (-2 : ℝ) 2) (quadraticMarginalLoss 2 (1 / 2))
      (quadraticMarginalLoss 0 (1 / 2)) (1 / 4) (1 / 4)
    convert quadraticMarginalLoss_modelAveraging (A := Icc (-2 : ℝ) 2) (E₁ := 2) (E₂ := 0)
      (lam := 1 / 2) (p₁ := 1 / 4) (by norm_num) (by norm_num) using 1
    norm_num

end NonVacuity

end Papers.arxiv_2507_23495
