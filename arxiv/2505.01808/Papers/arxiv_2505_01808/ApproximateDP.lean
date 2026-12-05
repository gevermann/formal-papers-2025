module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Vassos, Richard Lusby, Pierre Pinson,
   "Integrated optimization of operations and capacity planning under uncertainty for drayage
   procurement in container logistics", arXiv:2505.01808 (v1), https://arxiv.org/abs/2505.01808v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2505_01808.DynamicProgramming

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Approximate Dynamic Programming, Measure-Theoretic Bellman Operator, and Scenario Regret

This module formalizes the measure-theoretic Bellman operator under perfect information, the
normalized sample-weight approximate Bellman operator, contraction and backward-induction stability
bounds, exact recovery on full discrete support enumeration, and scenario regret analysis for
capacity optimization.

## Main declarations

- **Measure-theoretic Bellman operator under perfect information**:
  `DrayageProcurement.exactBellmanIntegral`, `DrayageProcurement.exactBellmanIntegral_def`,
  `DrayageProcurement.le_exactBellmanIntegral_iff`,
  `DrayageProcurement.exactBellmanIntegral_le_iff`,
  `DrayageProcurement.exists_argmax_exactBellmanIntegral`,
  `DrayageProcurement.exactBellmanIntegral_mono`,
  `DrayageProcurement.abs_exactBellmanIntegral_sub_le`,
  `DrayageProcurement.isProbabilityMeasure_diracSum`,
  `DrayageProcurement.exactBellmanIntegral_eq_sum_of_diracSum`,
  `DrayageProcurement.exactBellmanIntegral_eq_bellmanStep_of_expectedCost`,
  `DrayageProcurement.exactBellmanIntegral_eq_bellmanStep_of_pmf`.
- **Normalized sample weights and approximate Bellman operator**:
  `DrayageProcurement.sampleNormalizer`, `DrayageProcurement.sampleNormalizer_def`,
  `DrayageProcurement.normalizedSampleWeight`, `DrayageProcurement.normalizedSampleWeight_def`,
  `DrayageProcurement.normalizedSampleWeight_nonneg`,
  `DrayageProcurement.sum_normalizedSampleWeight_eq_one`,
  `DrayageProcurement.normalizedSampleWeight_le_one`,
  `DrayageProcurement.normalizedSampleWeight_const_eq_inv`,
  `DrayageProcurement.approxBellmanOp`, `DrayageProcurement.approxBellmanOp_def`,
  `DrayageProcurement.le_approxBellmanOp_iff`, `DrayageProcurement.approxBellmanOp_le_iff`,
  `DrayageProcurement.exists_argmax_approxBellmanOp`,
  `DrayageProcurement.approxBellmanOp_const_eq_saa`,
  `DrayageProcurement.approxBellmanOp_mono`, `DrayageProcurement.abs_approxBellmanOp_sub_le`,
  `DrayageProcurement.approxBellmanOp_iterate_abs_sub_le`,
  `DrayageProcurement.approxBellmanOp_eq_exactBellmanIntegral_of_equiv`,
  `DrayageProcurement.approxBellmanOp_eq_exact_of_equiv`,
  `DrayageProcurement.approxBellmanOp_eq_bellmanStep_of_equiv`,
  `DrayageProcurement.abs_exactBellman_sub_approxBellmanOp_le`,
  `DrayageProcurement.abs_bellmanStep_sub_approxBellmanOp_le`.
- **Scenario regret and nonnegativity**:
  `DrayageProcurement.scenarioObjective`, `DrayageProcurement.scenarioObjective_def`,
  `DrayageProcurement.scenarioRegret`, `DrayageProcurement.scenarioRegret_def`,
  `DrayageProcurement.scenarioRegret_self`, `DrayageProcurement.scenarioRegret_nonneg`,
  `DrayageProcurement.scenarioRegret_eq_zero_iff`,
  `DrayageProcurement.scenarioRegret_eq_zero_iff_optimal`,
  `DrayageProcurement.averageScenarioRegret`, `DrayageProcurement.averageScenarioRegret_def`,
  `DrayageProcurement.averageScenarioRegret_nonneg`,
  `DrayageProcurement.averageScenarioRegret_eq_zero_iff`,
  `DrayageProcurement.weightedScenarioRegret`, `DrayageProcurement.weightedScenarioRegret_def`,
  `DrayageProcurement.weightedScenarioRegret_nonneg`,
  `DrayageProcurement.weightedScenarioRegret_const_eq_average`.
- **Concrete witnesses**:
  `DrayageProcurement.witnessExogProb`, `DrayageProcurement.witnessExogProb_nonneg`,
  `DrayageProcurement.witnessExogProb_sum`, `DrayageProcurement.witnessExogDynamics`,
  `DrayageProcurement.witnessExogMDP`, `DrayageProcurement.approxSampleBellmanWitness_exact`,
  `DrayageProcurement.approxSampleBellmanWitness_subsample`,
  `DrayageProcurement.scenarioRegretWitness_pos`.

## Source correspondence

Formalizes Section 4.1.3 (lines 394–423, Equations (19)–(22)) and Section 5.2.3 (lines 564–584,
unnumbered regret display on line 572) of `draft.tex`
(`arXiv:2505.01808v1`).

## Formalization Notes

In Section 5.2.3 (line 566), the approximate backward induction formula is written as
`V_{\tau - t} = \widetilde{B}_N^t(V_\tau)` for `t = \tau, \dots, 1`, repeating the same `-1`
index shift relative to the terminal boundary `V_{\tau+1}` as `\label{eq:backdp2}` (line 404),
which is documented in `Papers/arxiv_2505_01808/DynamicProgramming.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2505_01808.DrayageProcurement

private lemma abs_sup'_sub_sup'_le {ι : Type*} {t : Finset ι} (ht : t.Nonempty)
    (g₁ g₂ : ι → ℝ) {B : ℝ} (h : ∀ a ∈ t, |g₁ a - g₂ a| ≤ B) :
    |t.sup' ht g₁ - t.sup' ht g₂| ≤ B := by
  have hle : ∀ u₁ u₂ : ι → ℝ, (∀ a ∈ t, u₁ a - u₂ a ≤ B) →
      t.sup' ht u₁ ≤ t.sup' ht u₂ + B := by
    intro u₁ u₂ hu
    rw [Finset.sup'_le_iff]
    intro a ha
    have ha₂ : u₂ a ≤ t.sup' ht u₂ := Finset.le_sup' u₂ ha
    linarith [hu a ha]
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h₁ := hle g₁ g₂ fun a ha ↦ (abs_le.mp (h a ha)).2
    linarith
  · have h₂ := hle g₂ g₁ fun a ha ↦ by
      have hab := abs_le.mp (h a ha)
      linarith
    linarith

/-! ### 1. Measure-theoretic Bellman operator under perfect information -/

section ExactBellmanIntegral

variable {S A Z : Type*} [MeasurableSpace Z]

/-- Measure-theoretic Bellman optimality operator under perfect information:
`B(V)(s) = max_{a ∈ A_feas s} ∫ (-C s a z + γ * V (f s a z)) ∂μ`. -/
noncomputable def exactBellmanIntegral (μ : MeasureTheory.Measure Z) (f : S → A → Z → S)
    (C : S → A → Z → ℝ) (γ : ℝ) (A_feas : S → Finset A) (hA_ne : ∀ s, (A_feas s).Nonempty)
    (V : S → ℝ) (s : S) : ℝ :=
  (A_feas s).sup' (hA_ne s) fun a ↦ ∫ z, (-C s a z + γ * V (f s a z)) ∂μ

/-- Definitional unfolding of `exactBellmanIntegral`. -/
theorem exactBellmanIntegral_def (μ : MeasureTheory.Measure Z) (f : S → A → Z → S)
    (C : S → A → Z → ℝ) (γ : ℝ) (A_feas : S → Finset A) (hA_ne : ∀ s, (A_feas s).Nonempty)
    (V : S → ℝ) (s : S) :
    exactBellmanIntegral μ f C γ A_feas hA_ne V s =
      (A_feas s).sup' (hA_ne s) fun a ↦ ∫ z, (-C s a z + γ * V (f s a z)) ∂μ :=
  rfl

/-- Characterization of `r ≤ exactBellmanIntegral ... V s` by existence of a feasible action
achieving expected payoff at least `r`. -/
theorem le_exactBellmanIntegral_iff (μ : MeasureTheory.Measure Z) (f : S → A → Z → S)
    (C : S → A → Z → ℝ) (γ : ℝ) (A_feas : S → Finset A) (hA_ne : ∀ s, (A_feas s).Nonempty)
    (V : S → ℝ) (s : S) (r : ℝ) :
    r ≤ exactBellmanIntegral μ f C γ A_feas hA_ne V s ↔
      ∃ a ∈ A_feas s, r ≤ ∫ z, (-C s a z + γ * V (f s a z)) ∂μ := by
  rw [exactBellmanIntegral_def, Finset.le_sup'_iff]

/-- Characterization of `exactBellmanIntegral ... V s ≤ r` by pointwise upper bounds over all
feasible actions. -/
theorem exactBellmanIntegral_le_iff (μ : MeasureTheory.Measure Z) (f : S → A → Z → S)
    (C : S → A → Z → ℝ) (γ : ℝ) (A_feas : S → Finset A) (hA_ne : ∀ s, (A_feas s).Nonempty)
    (V : S → ℝ) (s : S) (r : ℝ) :
    exactBellmanIntegral μ f C γ A_feas hA_ne V s ≤ r ↔
      ∀ a ∈ A_feas s, ∫ z, (-C s a z + γ * V (f s a z)) ∂μ ≤ r := by
  rw [exactBellmanIntegral_def, Finset.sup'_le_iff]

/-- Attainment of `exactBellmanIntegral` by some feasible action in `A_feas s`. -/
theorem exists_argmax_exactBellmanIntegral (μ : MeasureTheory.Measure Z) (f : S → A → Z → S)
    (C : S → A → Z → ℝ) (γ : ℝ) (A_feas : S → Finset A) (hA_ne : ∀ s, (A_feas s).Nonempty)
    (V : S → ℝ) (s : S) :
    ∃ a ∈ A_feas s,
      exactBellmanIntegral μ f C γ A_feas hA_ne V s =
        ∫ z, (-C s a z + γ * V (f s a z)) ∂μ :=
  Finset.exists_mem_eq_sup' (hA_ne s)
    fun a ↦ ∫ z, (-C s a z + γ * V (f s a z)) ∂μ

/-- Monotonicity of `exactBellmanIntegral` in the value function `V` under `0 ≤ γ` and
integrability of the action-wise payoffs for `V₁` and `V₂`. -/
theorem exactBellmanIntegral_mono (μ : MeasureTheory.Measure Z) (f : S → A → Z → S)
    (C : S → A → Z → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (A_feas : S → Finset A)
    (hA_ne : ∀ s, (A_feas s).Nonempty) {V₁ V₂ : S → ℝ} (hV : ∀ s', V₁ s' ≤ V₂ s') (s : S)
    (hInt₁ : ∀ a ∈ A_feas s,
      MeasureTheory.Integrable (fun z ↦ -C s a z + γ * V₁ (f s a z)) μ)
    (hInt₂ : ∀ a ∈ A_feas s,
      MeasureTheory.Integrable (fun z ↦ -C s a z + γ * V₂ (f s a z)) μ) :
    exactBellmanIntegral μ f C γ A_feas hA_ne V₁ s ≤
      exactBellmanIntegral μ f C γ A_feas hA_ne V₂ s := by
  rw [exactBellmanIntegral_le_iff]
  intro a ha
  rw [le_exactBellmanIntegral_iff]
  refine ⟨a, ha, MeasureTheory.integral_mono (hInt₁ a ha) (hInt₂ a ha) fun z ↦ ?_⟩
  linarith [mul_le_mul_of_nonneg_left (hV (f s a z)) hγ]

/-- Sup-norm contraction / Lipschitz bound for `exactBellmanIntegral` under a probability measure
`μ`, nonnegative discount `0 ≤ γ`, finite nonempty state space, and integrability. -/
theorem abs_exactBellmanIntegral_sub_le [Fintype S] [Nonempty S]
    (μ : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure μ]
    (f : S → A → Z → S) (C : S → A → Z → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (A_feas : S → Finset A) (hA_ne : ∀ s, (A_feas s).Nonempty)
    (V₁ V₂ : S → ℝ) (s : S)
    (hInt₁ : ∀ a ∈ A_feas s,
      MeasureTheory.Integrable (fun z ↦ -C s a z + γ * V₁ (f s a z)) μ)
    (hInt₂ : ∀ a ∈ A_feas s,
      MeasureTheory.Integrable (fun z ↦ -C s a z + γ * V₂ (f s a z)) μ) :
    |exactBellmanIntegral μ f C γ A_feas hA_ne V₁ s -
        exactBellmanIntegral μ f C γ A_feas hA_ne V₂ s| ≤
      γ * Finset.univ.sup' Finset.univ_nonempty (fun s' ↦ |V₁ s' - V₂ s'|) := by
  let D : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun s' ↦ |V₁ s' - V₂ s'|)
  refine abs_sup'_sub_sup'_le (hA_ne s) _ _ fun a ha ↦ ?_
  rw [← MeasureTheory.integral_sub (hInt₁ a ha) (hInt₂ a ha), ← Real.norm_eq_abs]
  have hbound : ∀ᵐ z ∂μ,
      ‖(-C s a z + γ * V₁ (f s a z)) - (-C s a z + γ * V₂ (f s a z))‖ ≤ γ * D := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    have hdiff : (-C s a z + γ * V₁ (f s a z)) - (-C s a z + γ * V₂ (f s a z)) =
        γ * (V₁ (f s a z) - V₂ (f s a z)) := by ring
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun s' ↦ |V₁ s' - V₂ s'|) (Finset.mem_univ (f s a z))) hγ
  have hle := MeasureTheory.norm_integral_le_of_norm_le_const hbound
  simpa [MeasureTheory.probReal_univ, mul_one] using hle

/-- A finite weighted Dirac sum `∑ z, ENNReal.ofReal (pZ z) • Measure.dirac z` is a probability
measure whenever `pZ` is pointwise nonnegative and sums to `1`. -/
theorem isProbabilityMeasure_diracSum [Fintype Z] (pZ : Z → ℝ) (hpZ_nonneg : ∀ z, 0 ≤ pZ z)
    (hpZ_sum : ∑ z : Z, pZ z = 1) :
    MeasureTheory.IsProbabilityMeasure
      (∑ z : Z, ENNReal.ofReal (pZ z) • MeasureTheory.Measure.dirac z) := by
  refine ⟨?_⟩
  simp only [sum_apply, smul_apply,
    MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hpZ_nonneg z), hpZ_sum, ENNReal.ofReal_one]

/-- Integral collapse of `exactBellmanIntegral` for a finite nonnegative Dirac combination
`μ = ∑ z, ENNReal.ofReal (pZ z) • Measure.dirac z`. -/
theorem exactBellmanIntegral_eq_sum_of_diracSum [Fintype Z] [MeasurableSingletonClass Z]
    (f : S → A → Z → S) (C : S → A → Z → ℝ) (γ : ℝ) (A_feas : S → Finset A)
    (hA_ne : ∀ s, (A_feas s).Nonempty) (pZ : Z → ℝ) (hpZ_nonneg : ∀ z, 0 ≤ pZ z)
    (V : S → ℝ) (s : S) :
    exactBellmanIntegral (∑ z : Z, ENNReal.ofReal (pZ z) • MeasureTheory.Measure.dirac z)
        f C γ A_feas hA_ne V s =
      (A_feas s).sup' (hA_ne s) fun a ↦
        ∑ z : Z, (-C s a z + γ * V (f s a z)) * pZ z := by
  rw [exactBellmanIntegral_def]
  refine congrArg (Finset.sup' (A_feas s) (hA_ne s)) (funext fun a ↦ ?_)
  have hInt : ∀ z ∈ (Finset.univ : Finset Z),
      MeasureTheory.Integrable (fun w ↦ -C s a w + γ * V (f s a w))
        (ENNReal.ofReal (pZ z) • MeasureTheory.Measure.dirac z) := by
    intro z _
    exact (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_finsetSum_measure hInt]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (hpZ_nonneg z), mul_comm]

/-- Equivalence between `exactBellmanIntegral` under a finite discrete probability distribution
`pZ` and `bellmanStep` when `M.transition t = exogenousTransition f pZ` and `M.immediateCost t`
matches the `pZ`-expectation of `C`. -/
theorem exactBellmanIntegral_eq_bellmanStep_of_expectedCost [Fintype S] [Fintype Z] [DecidableEq S]
    [MeasurableSingletonClass Z] {τ : ℕ} (M : FiniteHorizonMDP S A τ) (t : Fin τ)
    (f : S → A → Z → S) (C : S → A → Z → ℝ) (pZ : Z → ℝ) (hpZ_nonneg : ∀ z, 0 ≤ pZ z)
    (hT : M.transition t = exogenousTransition f pZ)
    (hC : ∀ s a, M.immediateCost t s a = ∑ z : Z, C s a z * pZ z) (V : S → ℝ) (s : S) :
    exactBellmanIntegral (∑ z : Z, ENNReal.ofReal (pZ z) • MeasureTheory.Measure.dirac z)
        f C M.discount (M.feasibleActions t) (M.feasibleActions_nonempty t) V s =
      bellmanStep M t V s := by
  rw [exactBellmanIntegral_eq_sum_of_diracSum _ _ _ _ _ _ hpZ_nonneg, bellmanStep_def]
  refine congrArg (Finset.sup' (M.feasibleActions t s) (M.feasibleActions_nonempty t s))
    (funext fun a ↦ ?_)
  have hsplit : ∑ z : Z, (-C s a z + M.discount * V (f s a z)) * pZ z =
      -(∑ z : Z, C s a z * pZ z) + M.discount * ∑ z : Z, V (f s a z) * pZ z := by
    calc
      ∑ z : Z, (-C s a z + M.discount * V (f s a z)) * pZ z
        = ∑ z : Z, (-(C s a z * pZ z) + M.discount * (V (f s a z) * pZ z)) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          ring
      _ = (∑ z : Z, -(C s a z * pZ z)) + ∑ z : Z, M.discount * (V (f s a z) * pZ z) :=
          Finset.sum_add_distrib
      _ = -(∑ z : Z, C s a z * pZ z) + M.discount * ∑ z : Z, V (f s a z) * pZ z := by
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hsplit, ← hC s a, ← expectedNextValue_exogenousTransition M t f pZ hT V s a]

/-- Equivalence between `exactBellmanIntegral` for a finite discrete probability measure
`∑ z, ENNReal.ofReal (pZ z) • Measure.dirac z` and `bellmanStep M t V s` when
`M.transition t = exogenousTransition f pZ` and immediate costs depend only on `(s, a)`. -/
theorem exactBellmanIntegral_eq_bellmanStep_of_pmf [Fintype S] [Fintype Z] [DecidableEq S]
    [MeasurableSingletonClass Z] {τ : ℕ} (M : FiniteHorizonMDP S A τ) (t : Fin τ)
    (f : S → A → Z → S) (pZ : Z → ℝ) (hpZ_nonneg : ∀ z, 0 ≤ pZ z)
    (hpZ_sum : ∑ z : Z, pZ z = 1) (hT : M.transition t = exogenousTransition f pZ)
    (V : S → ℝ) (s : S) :
    exactBellmanIntegral (∑ z : Z, ENNReal.ofReal (pZ z) • MeasureTheory.Measure.dirac z)
        f (fun s a _ ↦ M.immediateCost t s a) M.discount
        (M.feasibleActions t) (M.feasibleActions_nonempty t) V s =
      bellmanStep M t V s := by
  refine exactBellmanIntegral_eq_bellmanStep_of_expectedCost M t f
    (fun s a _ ↦ M.immediateCost t s a) pZ hpZ_nonneg hT (fun s a ↦ ?_) V s
  rw [← Finset.mul_sum, hpZ_sum, mul_one]

end ExactBellmanIntegral

/-! ### 2. Normalized sample weights and approximate Bellman operator -/

section ApproximateBellman

variable {S A Z : Type*}

/-- Sum of unnormalized density/weight evaluations across a finite sample `zSample : Fin N → Z`. -/
def sampleNormalizer {N : ℕ} (p : Z → ℝ) (zSample : Fin N → Z) : ℝ :=
  ∑ l : Fin N, p (zSample l)

/-- Definitional unfolding of `sampleNormalizer`. -/
theorem sampleNormalizer_def {N : ℕ} (p : Z → ℝ) (zSample : Fin N → Z) :
    sampleNormalizer p zSample = ∑ l : Fin N, p (zSample l) :=
  rfl

/-- Self-normalized sample probability weight `\widetilde{p}(z_l) = p(z_l) / ∑_j p(z_j)`. -/
noncomputable def normalizedSampleWeight {N : ℕ} (p : Z → ℝ) (zSample : Fin N → Z)
    (l : Fin N) : ℝ :=
  p (zSample l) / sampleNormalizer p zSample

/-- Definitional unfolding of `normalizedSampleWeight`. -/
theorem normalizedSampleWeight_def {N : ℕ} (p : Z → ℝ) (zSample : Fin N → Z) (l : Fin N) :
    normalizedSampleWeight p zSample l = p (zSample l) / sampleNormalizer p zSample :=
  rfl

/-- Nonnegativity of `normalizedSampleWeight` when `p` is nonnegative on the sample. -/
theorem normalizedSampleWeight_nonneg {N : ℕ} (p : Z → ℝ) (zSample : Fin N → Z)
    (hp : ∀ l, 0 ≤ p (zSample l)) (l : Fin N) :
    0 ≤ normalizedSampleWeight p zSample l := by
  rw [normalizedSampleWeight_def, sampleNormalizer_def]
  exact div_nonneg (hp l) (Finset.sum_nonneg fun j _ ↦ hp j)

/-- Normalized sample weights sum to `1` whenever the sample normalizer is positive. -/
theorem sum_normalizedSampleWeight_eq_one {N : ℕ} (p : Z → ℝ) (zSample : Fin N → Z)
    (hnorm : 0 < sampleNormalizer p zSample) :
    ∑ l : Fin N, normalizedSampleWeight p zSample l = 1 := by
  simp only [normalizedSampleWeight_def, ← Finset.sum_div]
  rw [← sampleNormalizer_def]
  exact div_self hnorm.ne'

/-- Each normalized sample weight is at most `1` when `p` is nonnegative on the sample and the
sample normalizer is positive. -/
theorem normalizedSampleWeight_le_one {N : ℕ} (p : Z → ℝ) (zSample : Fin N → Z)
    (hp : ∀ l, 0 ≤ p (zSample l)) (hnorm : 0 < sampleNormalizer p zSample) (l : Fin N) :
    normalizedSampleWeight p zSample l ≤ 1 := by
  rw [normalizedSampleWeight_def, div_le_one hnorm, sampleNormalizer_def]
  exact Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_univ l)

/-- Specialization to uniform/constant positive weights (`p ≡ c > 0`): every normalized sample
weight reduces to `1 / N`, matching equal-weight sample average approximation (SAA). -/
theorem normalizedSampleWeight_const_eq_inv {N : ℕ} {c : ℝ} (hc : 0 < c)
    (zSample : Fin N → Z) (l : Fin N) :
    normalizedSampleWeight (fun _ ↦ c) zSample l = 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr l.pos
  rw [normalizedSampleWeight_def, sampleNormalizer_def]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hc_ne : c ≠ 0 := hc.ne'
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  field_simp

/-- Approximate Bellman operator `\widetilde{B}_N` under perfect information using normalized
sample weights `\widetilde{p}(z_l)`. -/
noncomputable def approxBellmanOp {N : ℕ} (p : Z → ℝ) (zSample : Fin N → Z)
    (f : S → A → Z → S) (C : S → A → Z → ℝ) (γ : ℝ) (A_feas : S → Finset A)
    (hA_ne : ∀ s, (A_feas s).Nonempty) (V : S → ℝ) (s : S) : ℝ :=
  (A_feas s).sup' (hA_ne s) fun a ↦
    ∑ l : Fin N, (-C s a (zSample l) + γ * V (f s a (zSample l))) *
      normalizedSampleWeight p zSample l

/-- Definitional unfolding of `approxBellmanOp`. -/
theorem approxBellmanOp_def {N : ℕ} (p : Z → ℝ) (zSample : Fin N → Z)
    (f : S → A → Z → S) (C : S → A → Z → ℝ) (γ : ℝ) (A_feas : S → Finset A)
    (hA_ne : ∀ s, (A_feas s).Nonempty) (V : S → ℝ) (s : S) :
    approxBellmanOp p zSample f C γ A_feas hA_ne V s =
      (A_feas s).sup' (hA_ne s) fun a ↦
        ∑ l : Fin N, (-C s a (zSample l) + γ * V (f s a (zSample l))) *
          normalizedSampleWeight p zSample l :=
  rfl

/-- Characterization of `r ≤ approxBellmanOp ... V s` by existence of a feasible action. -/
theorem le_approxBellmanOp_iff {N : ℕ} (p : Z → ℝ) (zSample : Fin N → Z)
    (f : S → A → Z → S) (C : S → A → Z → ℝ) (γ : ℝ) (A_feas : S → Finset A)
    (hA_ne : ∀ s, (A_feas s).Nonempty) (V : S → ℝ) (s : S) (r : ℝ) :
    r ≤ approxBellmanOp p zSample f C γ A_feas hA_ne V s ↔
      ∃ a ∈ A_feas s,
        r ≤ ∑ l : Fin N, (-C s a (zSample l) + γ * V (f s a (zSample l))) *
          normalizedSampleWeight p zSample l := by
  rw [approxBellmanOp_def, Finset.le_sup'_iff]

/-- Characterization of `approxBellmanOp ... V s ≤ r` by pointwise upper bounds over all
feasible actions. -/
theorem approxBellmanOp_le_iff {N : ℕ} (p : Z → ℝ) (zSample : Fin N → Z)
    (f : S → A → Z → S) (C : S → A → Z → ℝ) (γ : ℝ) (A_feas : S → Finset A)
    (hA_ne : ∀ s, (A_feas s).Nonempty) (V : S → ℝ) (s : S) (r : ℝ) :
    approxBellmanOp p zSample f C γ A_feas hA_ne V s ≤ r ↔
      ∀ a ∈ A_feas s,
        ∑ l : Fin N, (-C s a (zSample l) + γ * V (f s a (zSample l))) *
          normalizedSampleWeight p zSample l ≤ r := by
  rw [approxBellmanOp_def, Finset.sup'_le_iff]

/-- Attainment of `approxBellmanOp` by some feasible action in `A_feas s`. -/
theorem exists_argmax_approxBellmanOp {N : ℕ} (p : Z → ℝ) (zSample : Fin N → Z)
    (f : S → A → Z → S) (C : S → A → Z → ℝ) (γ : ℝ) (A_feas : S → Finset A)
    (hA_ne : ∀ s, (A_feas s).Nonempty) (V : S → ℝ) (s : S) :
    ∃ a ∈ A_feas s,
      approxBellmanOp p zSample f C γ A_feas hA_ne V s =
        ∑ l : Fin N, (-C s a (zSample l) + γ * V (f s a (zSample l))) *
          normalizedSampleWeight p zSample l :=
  Finset.exists_mem_eq_sup' (hA_ne s) fun a ↦
    ∑ l : Fin N, (-C s a (zSample l) + γ * V (f s a (zSample l))) *
      normalizedSampleWeight p zSample l

/-- Under constant positive weights `p ≡ c > 0`, `approxBellmanOp` reduces to the equal-weight
sample average approximation (SAA) operator with uniform weights `1 / N`. -/
theorem approxBellmanOp_const_eq_saa {N : ℕ} {c : ℝ} (hc : 0 < c) (zSample : Fin N → Z)
    (f : S → A → Z → S) (C : S → A → Z → ℝ) (γ : ℝ) (A_feas : S → Finset A)
    (hA_ne : ∀ s, (A_feas s).Nonempty) (V : S → ℝ) (s : S) :
    approxBellmanOp (fun _ ↦ c) zSample f C γ A_feas hA_ne V s =
      (A_feas s).sup' (hA_ne s) fun a ↦
        (1 / (N : ℝ)) * ∑ l : Fin N, (-C s a (zSample l) + γ * V (f s a (zSample l))) := by
  rw [approxBellmanOp_def]
  refine congrArg (Finset.sup' (A_feas s) (hA_ne s)) (funext fun a ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [normalizedSampleWeight_const_eq_inv hc zSample l, mul_comm]

/-- Pointwise monotonicity of `approxBellmanOp` in the value function `V` under `0 ≤ γ` and
nonnegative sample weights. -/
theorem approxBellmanOp_mono {N : ℕ} (p : Z → ℝ) (zSample : Fin N → Z)
    (f : S → A → Z → S) (C : S → A → Z → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hp : ∀ l, 0 ≤ p (zSample l)) (A_feas : S → Finset A)
    (hA_ne : ∀ s, (A_feas s).Nonempty) {V₁ V₂ : S → ℝ} (hV : ∀ s', V₁ s' ≤ V₂ s') (s : S) :
    approxBellmanOp p zSample f C γ A_feas hA_ne V₁ s ≤
      approxBellmanOp p zSample f C γ A_feas hA_ne V₂ s := by
  rw [approxBellmanOp_le_iff]
  intro a ha
  rw [le_approxBellmanOp_iff]
  refine ⟨a, ha, Finset.sum_le_sum fun l _ ↦ ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (normalizedSampleWeight_nonneg p zSample hp l)
  linarith [mul_le_mul_of_nonneg_left (hV (f s a (zSample l))) hγ]

/-- Sup-norm Lipschitz / contraction bound for `approxBellmanOp` when the sample weights are
nonnegative and have positive normalizer. -/
theorem abs_approxBellmanOp_sub_le [Fintype S] [Nonempty S] {N : ℕ} (p : Z → ℝ)
    (zSample : Fin N → Z) (f : S → A → Z → S) (C : S → A → Z → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hp : ∀ l, 0 ≤ p (zSample l)) (hnorm : 0 < sampleNormalizer p zSample)
    (A_feas : S → Finset A) (hA_ne : ∀ s, (A_feas s).Nonempty) (V₁ V₂ : S → ℝ) (s : S) :
    |approxBellmanOp p zSample f C γ A_feas hA_ne V₁ s -
        approxBellmanOp p zSample f C γ A_feas hA_ne V₂ s| ≤
      γ * Finset.univ.sup' Finset.univ_nonempty (fun s' ↦ |V₁ s' - V₂ s'|) := by
  let D : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun s' ↦ |V₁ s' - V₂ s'|)
  refine abs_sup'_sub_sup'_le (hA_ne s) _ _ fun a _ ↦ ?_
  calc
    |(∑ l : Fin N, (-C s a (zSample l) + γ * V₁ (f s a (zSample l))) *
          normalizedSampleWeight p zSample l) -
        (∑ l : Fin N, (-C s a (zSample l) + γ * V₂ (f s a (zSample l))) *
          normalizedSampleWeight p zSample l)|
      = |∑ l : Fin N, γ * (V₁ (f s a (zSample l)) - V₂ (f s a (zSample l))) *
          normalizedSampleWeight p zSample l| := by
        congr 1
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring
    _ ≤ ∑ l : Fin N, |γ * (V₁ (f s a (zSample l)) - V₂ (f s a (zSample l))) *
          normalizedSampleWeight p zSample l| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l : Fin N, γ * |V₁ (f s a (zSample l)) - V₂ (f s a (zSample l))| *
          normalizedSampleWeight p zSample l := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hγ,
          abs_of_nonneg (normalizedSampleWeight_nonneg p zSample hp l)]
    _ ≤ ∑ l : Fin N, γ * D * normalizedSampleWeight p zSample l := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        refine mul_le_mul_of_nonneg_right ?_ (normalizedSampleWeight_nonneg p zSample hp l)
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun s' ↦ |V₁ s' - V₂ s'|) (Finset.mem_univ (f s a (zSample l)))) hγ
    _ = γ * D := by
        rw [← Finset.mul_sum, sum_normalizedSampleWeight_eq_one p zSample hnorm, mul_one]

/-- Stability of `k`-step approximate backward induction:
`|\widetilde{B}_N^[k] V₁ s - \widetilde{B}_N^[k] V₂ s| ≤ γ ^ k * sup_{s'} |V₁ s' - V₂ s'|`. -/
theorem approxBellmanOp_iterate_abs_sub_le [Fintype S] [Nonempty S] {N : ℕ} (p : Z → ℝ)
    (zSample : Fin N → Z) (f : S → A → Z → S) (C : S → A → Z → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hp : ∀ l, 0 ≤ p (zSample l)) (hnorm : 0 < sampleNormalizer p zSample)
    (A_feas : S → Finset A) (hA_ne : ∀ s, (A_feas s).Nonempty)
    (k : ℕ) (V₁ V₂ : S → ℝ) (s : S) :
    |(approxBellmanOp p zSample f C γ A_feas hA_ne)^[k] V₁ s -
        (approxBellmanOp p zSample f C γ A_feas hA_ne)^[k] V₂ s| ≤
      γ ^ k * Finset.univ.sup' Finset.univ_nonempty (fun s' ↦ |V₁ s' - V₂ s'|) := by
  let D : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun s' ↦ |V₁ s' - V₂ s'|)
  induction k generalizing s with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply, pow_zero, one_mul]
    exact Finset.le_sup' (fun s' ↦ |V₁ s' - V₂ s'|) (Finset.mem_univ s)
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hstep := abs_approxBellmanOp_sub_le p zSample f C hγ hp hnorm A_feas hA_ne
      ((approxBellmanOp p zSample f C γ A_feas hA_ne)^[k] V₁)
      ((approxBellmanOp p zSample f C γ A_feas hA_ne)^[k] V₂) s
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun s' ↦ |(approxBellmanOp p zSample f C γ A_feas hA_ne)^[k] V₁ s' -
          (approxBellmanOp p zSample f C γ A_feas hA_ne)^[k] V₂ s'|) ≤ γ ^ k * D := by
      rw [Finset.sup'_le_iff]
      intro s' _
      exact ih s'
    calc
      |approxBellmanOp p zSample f C γ A_feas hA_ne
            ((approxBellmanOp p zSample f C γ A_feas hA_ne)^[k] V₁) s -
          approxBellmanOp p zSample f C γ A_feas hA_ne
            ((approxBellmanOp p zSample f C γ A_feas hA_ne)^[k] V₂) s|
        ≤ γ * Finset.univ.sup' Finset.univ_nonempty
            (fun s' ↦ |(approxBellmanOp p zSample f C γ A_feas hA_ne)^[k] V₁ s' -
              (approxBellmanOp p zSample f C γ A_feas hA_ne)^[k] V₂ s'|) := hstep
      _ ≤ γ * (γ ^ k * D) := mul_le_mul_of_nonneg_left hsup hγ
      _ = γ ^ (k + 1) * D := by rw [pow_succ']; ring

/-- When a sample `zSample : Fin N ≃ Z` bijectively enumerates a finite exogenous space `Z`
with discrete probability distribution `p` (`0 ≤ p z`, `∑ z, p z = 1`), `approxBellmanOp`
recovers `exactBellmanIntegral` on the discrete Dirac-sum measure. -/
theorem approxBellmanOp_eq_exactBellmanIntegral_of_equiv [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (p : Z → ℝ) (zSample : Fin N ≃ Z)
    (hp_nonneg : ∀ z, 0 ≤ p z) (hp_sum : ∑ z : Z, p z = 1) (f : S → A → Z → S)
    (C : S → A → Z → ℝ) (γ : ℝ) (A_feas : S → Finset A) (hA_ne : ∀ s, (A_feas s).Nonempty)
    (V : S → ℝ) (s : S) :
    approxBellmanOp p zSample f C γ A_feas hA_ne V s =
      exactBellmanIntegral (∑ z : Z, ENNReal.ofReal (p z) • MeasureTheory.Measure.dirac z)
        f C γ A_feas hA_ne V s := by
  have hnorm : sampleNormalizer p zSample = 1 := by
    rw [sampleNormalizer_def, Fintype.sum_equiv zSample (fun l ↦ p (zSample l)) p fun _ ↦ rfl,
      hp_sum]
  rw [exactBellmanIntegral_eq_sum_of_diracSum _ _ _ _ _ _ hp_nonneg, approxBellmanOp_def]
  refine congrArg (Finset.sup' (A_feas s) (hA_ne s)) (funext fun a ↦ ?_)
  have hw : ∀ l : Fin N, normalizedSampleWeight p zSample l = p (zSample l) := by
    intro l
    rw [normalizedSampleWeight_def, hnorm, div_one]
  simp_rw [hw]
  exact Fintype.sum_equiv zSample
    (fun l ↦ (-C s a (zSample l) + γ * V (f s a (zSample l))) * p (zSample l))
    (fun z ↦ (-C s a z + γ * V (f s a z)) * p z)
    fun _ ↦ rfl

/-- Exact recovery of the discrete Bellman operator `bellmanStep M t V s` when
`zSample : Fin N ≃ Z` bijectively enumerates a finite exogenous space `Z`, `∑ z, p z = 1`,
`M.transition t = exogenousTransition f p`, and `M.immediateCost t` is the `p`-expectation of
`C`. -/
theorem approxBellmanOp_eq_exact_of_equiv [Fintype S] [Fintype Z] [DecidableEq S]
    {τ : ℕ} {N : ℕ} (M : FiniteHorizonMDP S A τ) (t : Fin τ)
    (p : Z → ℝ) (zSample : Fin N ≃ Z) (hp_sum : ∑ z : Z, p z = 1)
    (f : S → A → Z → S) (C : S → A → Z → ℝ)
    (hT : M.transition t = exogenousTransition f p)
    (hC : ∀ s a, M.immediateCost t s a = ∑ z : Z, C s a z * p z)
    (V : S → ℝ) (s : S) :
    approxBellmanOp p zSample f C M.discount (M.feasibleActions t)
        (M.feasibleActions_nonempty t) V s =
      bellmanStep M t V s := by
  have hnorm : sampleNormalizer p zSample = 1 := by
    rw [sampleNormalizer_def, Fintype.sum_equiv zSample (fun l ↦ p (zSample l)) p fun _ ↦ rfl,
      hp_sum]
  rw [approxBellmanOp_def, bellmanStep_def]
  refine congrArg (Finset.sup' (M.feasibleActions t s) (M.feasibleActions_nonempty t s))
    (funext fun a ↦ ?_)
  have hw : ∀ l : Fin N, normalizedSampleWeight p zSample l = p (zSample l) := by
    intro l
    rw [normalizedSampleWeight_def, hnorm, div_one]
  simp_rw [hw]
  rw [Fintype.sum_equiv zSample
    (fun l ↦ (-C s a (zSample l) + M.discount * V (f s a (zSample l))) * p (zSample l))
    (fun z ↦ (-C s a z + M.discount * V (f s a z)) * p z) fun _ ↦ rfl]
  calc
    ∑ z : Z, (-C s a z + M.discount * V (f s a z)) * p z
      = -(∑ z : Z, C s a z * p z) + M.discount * ∑ z : Z, V (f s a z) * p z := by
        calc
          ∑ z : Z, (-C s a z + M.discount * V (f s a z)) * p z
            = ∑ z : Z, (-(C s a z * p z) + M.discount * (V (f s a z) * p z)) := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              ring
          _ = (∑ z : Z, -(C s a z * p z)) + ∑ z : Z, M.discount * (V (f s a z) * p z) :=
              Finset.sum_add_distrib
          _ = -(∑ z : Z, C s a z * p z) + M.discount * ∑ z : Z, V (f s a z) * p z := by
              rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    _ = -M.immediateCost t s a + M.discount * expectedNextValue M t V s a := by
        rw [← hC s a, ← expectedNextValue_exogenousTransition M t f p hT V s a]

/-- Exact recovery specialization for `bellmanStep M t V s` when immediate costs depend only on
`(s, a)`. -/
theorem approxBellmanOp_eq_bellmanStep_of_equiv [Fintype S] [Fintype Z] [DecidableEq S]
    {τ : ℕ} {N : ℕ} (M : FiniteHorizonMDP S A τ) (t : Fin τ)
    (p : Z → ℝ) (zSample : Fin N ≃ Z) (hp_sum : ∑ z : Z, p z = 1)
    (f : S → A → Z → S) (hT : M.transition t = exogenousTransition f p)
    (V : S → ℝ) (s : S) :
    approxBellmanOp p zSample f (fun s a _ ↦ M.immediateCost t s a) M.discount
        (M.feasibleActions t) (M.feasibleActions_nonempty t) V s =
      bellmanStep M t V s := by
  refine approxBellmanOp_eq_exact_of_equiv M t p zSample hp_sum f
    (fun s a _ ↦ M.immediateCost t s a) hT (fun s a ↦ ?_) V s
  rw [← Finset.mul_sum, hp_sum, mul_one]

/-- Pointwise approximation error bound comparing the measure-theoretic exact Bellman operator
`exactBellmanIntegral` and the sample-based approximate Bellman operator `approxBellmanOp` via
the worst-case action-value quadrature error. -/
theorem abs_exactBellman_sub_approxBellmanOp_le [MeasurableSpace Z] {N : ℕ}
    (μ : MeasureTheory.Measure Z) (p : Z → ℝ) (zSample : Fin N → Z)
    (f : S → A → Z → S) (C : S → A → Z → ℝ) (γ : ℝ)
    (A_feas : S → Finset A) (hA_ne : ∀ s, (A_feas s).Nonempty) (V : S → ℝ) (s : S) :
    |exactBellmanIntegral μ f C γ A_feas hA_ne V s -
        approxBellmanOp p zSample f C γ A_feas hA_ne V s| ≤
      (A_feas s).sup' (hA_ne s) fun a ↦
        |(∫ z, (-C s a z + γ * V (f s a z)) ∂μ) -
          ∑ l : Fin N, (-C s a (zSample l) + γ * V (f s a (zSample l))) *
            normalizedSampleWeight p zSample l| := by
  refine abs_sup'_sub_sup'_le (hA_ne s) _ _ fun a ha ↦ ?_
  exact Finset.le_sup' (fun b ↦ |(∫ z, (-C s b z + γ * V (f s b z)) ∂μ) -
    ∑ l : Fin N, (-C s b (zSample l) + γ * V (f s b (zSample l))) *
      normalizedSampleWeight p zSample l|) ha

/-- Pointwise approximation error bound comparing the discrete `bellmanStep M t V s` and
`approxBellmanOp`. -/
theorem abs_bellmanStep_sub_approxBellmanOp_le [Fintype S] {τ : ℕ} {N : ℕ}
    (M : FiniteHorizonMDP S A τ) (t : Fin τ) (p : Z → ℝ) (zSample : Fin N → Z)
    (f : S → A → Z → S) (C : S → A → Z → ℝ) (V : S → ℝ) (s : S) :
    |bellmanStep M t V s -
        approxBellmanOp p zSample f C M.discount (M.feasibleActions t)
          (M.feasibleActions_nonempty t) V s| ≤
      (M.feasibleActions t s).sup' (M.feasibleActions_nonempty t s) fun a ↦
        |(-M.immediateCost t s a + M.discount * expectedNextValue M t V s a) -
          ∑ l : Fin N, (-C s a (zSample l) + M.discount * V (f s a (zSample l))) *
            normalizedSampleWeight p zSample l| := by
  rw [bellmanStep_def, approxBellmanOp_def]
  refine abs_sup'_sub_sup'_le (M.feasibleActions_nonempty t s) _ _ fun a ha ↦ ?_
  exact Finset.le_sup' (fun b ↦
    |(-M.immediateCost t s b + M.discount * expectedNextValue M t V s b) -
      ∑ l : Fin N, (-C s b (zSample l) + M.discount * V (f s b (zSample l))) *
        normalizedSampleWeight p zSample l|) ha

end ApproximateBellman

/-! ### 3. Scenario regret and nonnegativity -/

section ScenarioRegret

variable {xType : Type*}

/-- Net scenario objective `V_1^*(x) - v(x)` combining optimal operational value `Vstar x` and
capacity reservation reference cost `resCost x`. -/
def scenarioObjective (Vstar : xType → ℝ) (resCost : xType → ℝ) (x : xType) : ℝ :=
  Vstar x - resCost x

/-- Definitional unfolding of `scenarioObjective`. -/
theorem scenarioObjective_def (Vstar : xType → ℝ) (resCost : xType → ℝ) (x : xType) :
    scenarioObjective Vstar resCost x = Vstar x - resCost x :=
  rfl

/-- Individual scenario regret `[V_{1,l}^*(x_l^*) - v(x_l^*)] - [V_{1,l}^*(xApprox) - v(xApprox)]`
measuring the optimality gap of an approximate capacity vector `xApprox` relative to `xOpt`. -/
def scenarioRegret (Vstar : xType → ℝ) (resCost : xType → ℝ) (xOpt xApprox : xType) : ℝ :=
  scenarioObjective Vstar resCost xOpt - scenarioObjective Vstar resCost xApprox

/-- Definitional unfolding of `scenarioRegret`. -/
theorem scenarioRegret_def (Vstar : xType → ℝ) (resCost : xType → ℝ)
    (xOpt xApprox : xType) :
    scenarioRegret Vstar resCost xOpt xApprox =
      scenarioObjective Vstar resCost xOpt - scenarioObjective Vstar resCost xApprox :=
  rfl

@[simp]
theorem scenarioRegret_self (Vstar : xType → ℝ) (resCost : xType → ℝ) (x : xType) :
    scenarioRegret Vstar resCost x x = 0 :=
  sub_self _

/-- Nonnegativity of `scenarioRegret` whenever `xApprox ∈ X` is feasible and `xOpt` maximizes
`scenarioObjective` over `X`. -/
theorem scenarioRegret_nonneg {X : Set xType} (Vstar resCost : xType → ℝ)
    {xOpt xApprox : xType} (hxApprox : xApprox ∈ X)
    (hxOpt : ∀ x ∈ X, scenarioObjective Vstar resCost x ≤ scenarioObjective Vstar resCost xOpt) :
    0 ≤ scenarioRegret Vstar resCost xOpt xApprox :=
  sub_nonneg.mpr (hxOpt xApprox hxApprox)

/-- Characterization of zero scenario regret as equality of net scenario objectives. -/
theorem scenarioRegret_eq_zero_iff (Vstar resCost : xType → ℝ) (xOpt xApprox : xType) :
    scenarioRegret Vstar resCost xOpt xApprox = 0 ↔
      scenarioObjective Vstar resCost xOpt = scenarioObjective Vstar resCost xApprox :=
  sub_eq_zero

/-- For a feasible candidate `xApprox ∈ X` and scenario-optimal `xOpt ∈ X`, zero regret is
equivalent to global optimality of `xApprox` over `X`. -/
theorem scenarioRegret_eq_zero_iff_optimal {X : Set xType} (Vstar resCost : xType → ℝ)
    {xOpt xApprox : xType} (hxOptMem : xOpt ∈ X) (hxApprox : xApprox ∈ X)
    (hxOpt : ∀ x ∈ X, scenarioObjective Vstar resCost x ≤ scenarioObjective Vstar resCost xOpt) :
    scenarioRegret Vstar resCost xOpt xApprox = 0 ↔
      ∀ x ∈ X, scenarioObjective Vstar resCost x ≤ scenarioObjective Vstar resCost xApprox := by
  rw [scenarioRegret_eq_zero_iff]
  constructor
  · intro heq x hx
    rw [← heq]
    exact hxOpt x hx
  · intro hmax
    exact le_antisymm (hmax xOpt hxOptMem) (hxOpt xApprox hxApprox)

/-- Empirical average regret across a sample of `N` scenarios. -/
noncomputable def averageScenarioRegret {N : ℕ} (Vstar : Fin N → xType → ℝ)
    (resCost : xType → ℝ) (xOpt : Fin N → xType) (xApprox : xType) : ℝ :=
  (∑ l : Fin N, scenarioRegret (Vstar l) resCost (xOpt l) xApprox) / (N : ℝ)

/-- Definitional unfolding of `averageScenarioRegret`. -/
theorem averageScenarioRegret_def {N : ℕ} (Vstar : Fin N → xType → ℝ)
    (resCost : xType → ℝ) (xOpt : Fin N → xType) (xApprox : xType) :
    averageScenarioRegret Vstar resCost xOpt xApprox =
      (∑ l : Fin N, scenarioRegret (Vstar l) resCost (xOpt l) xApprox) / (N : ℝ) :=
  rfl

/-- Nonnegativity of `averageScenarioRegret` when `xApprox ∈ X` and each `xOpt l` maximizes the
`l`-th scenario objective over `X`. -/
theorem averageScenarioRegret_nonneg {X : Set xType} {N : ℕ} (Vstar : Fin N → xType → ℝ)
    (resCost : xType → ℝ) (xOpt : Fin N → xType) {xApprox : xType} (hxApprox : xApprox ∈ X)
    (hxOpt : ∀ l : Fin N, ∀ x ∈ X,
      scenarioObjective (Vstar l) resCost x ≤ scenarioObjective (Vstar l) resCost (xOpt l)) :
    0 ≤ averageScenarioRegret Vstar resCost xOpt xApprox :=
  div_nonneg
    (Finset.sum_nonneg fun l _ ↦ scenarioRegret_nonneg (Vstar l) resCost hxApprox (hxOpt l))
    (Nat.cast_nonneg N)

/-- For a nonempty scenario sample (`0 < N`), average scenario regret vanishes if and only if
every individual scenario has zero regret. -/
theorem averageScenarioRegret_eq_zero_iff {X : Set xType} {N : ℕ} (hN : 0 < N)
    (Vstar : Fin N → xType → ℝ) (resCost : xType → ℝ) (xOpt : Fin N → xType)
    {xApprox : xType} (hxApprox : xApprox ∈ X)
    (hxOpt : ∀ l : Fin N, ∀ x ∈ X,
      scenarioObjective (Vstar l) resCost x ≤ scenarioObjective (Vstar l) resCost (xOpt l)) :
    averageScenarioRegret Vstar resCost xOpt xApprox = 0 ↔
      ∀ l : Fin N, scenarioRegret (Vstar l) resCost (xOpt l) xApprox = 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [averageScenarioRegret_def, div_eq_zero_iff, or_iff_left hN_ne]
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun l _ ↦ scenarioRegret_nonneg (Vstar l) resCost hxApprox (hxOpt l))]
  simp only [Finset.mem_univ, forall_true_left]

/-- Sample-weighted regret across `N` scenarios using normalized sample weights
`normalizedSampleWeight p zSample`. -/
noncomputable def weightedScenarioRegret {Z : Type*} {N : ℕ} (p : Z → ℝ) (zSample : Fin N → Z)
    (Vstar : Fin N → xType → ℝ) (resCost : xType → ℝ) (xOpt : Fin N → xType)
    (xApprox : xType) : ℝ :=
  ∑ l : Fin N,
    normalizedSampleWeight p zSample l * scenarioRegret (Vstar l) resCost (xOpt l) xApprox

/-- Definitional unfolding of `weightedScenarioRegret`. -/
theorem weightedScenarioRegret_def {Z : Type*} {N : ℕ} (p : Z → ℝ) (zSample : Fin N → Z)
    (Vstar : Fin N → xType → ℝ) (resCost : xType → ℝ) (xOpt : Fin N → xType)
    (xApprox : xType) :
    weightedScenarioRegret p zSample Vstar resCost xOpt xApprox =
      ∑ l : Fin N,
        normalizedSampleWeight p zSample l * scenarioRegret (Vstar l) resCost (xOpt l) xApprox :=
  rfl

/-- Nonnegativity of `weightedScenarioRegret` under nonnegative sample weights and scenario
optimality of `xOpt`. -/
theorem weightedScenarioRegret_nonneg {Z : Type*} {X : Set xType} {N : ℕ}
    (p : Z → ℝ) (zSample : Fin N → Z) (hp : ∀ l, 0 ≤ p (zSample l))
    (Vstar : Fin N → xType → ℝ) (resCost : xType → ℝ) (xOpt : Fin N → xType)
    {xApprox : xType} (hxApprox : xApprox ∈ X)
    (hxOpt : ∀ l : Fin N, ∀ x ∈ X,
      scenarioObjective (Vstar l) resCost x ≤ scenarioObjective (Vstar l) resCost (xOpt l)) :
    0 ≤ weightedScenarioRegret p zSample Vstar resCost xOpt xApprox :=
  Finset.sum_nonneg fun l _ ↦
    mul_nonneg (normalizedSampleWeight_nonneg p zSample hp l)
      (scenarioRegret_nonneg (Vstar l) resCost hxApprox (hxOpt l))

/-- Under constant positive weights `p ≡ c > 0`, `weightedScenarioRegret` coincides with
`averageScenarioRegret`. -/
theorem weightedScenarioRegret_const_eq_average {Z : Type*} {N : ℕ} {c : ℝ} (hc : 0 < c)
    (zSample : Fin N → Z) (Vstar : Fin N → xType → ℝ) (resCost : xType → ℝ)
    (xOpt : Fin N → xType) (xApprox : xType) :
    weightedScenarioRegret (fun _ ↦ c) zSample Vstar resCost xOpt xApprox =
      averageScenarioRegret Vstar resCost xOpt xApprox := by
  rw [weightedScenarioRegret_def, averageScenarioRegret_def, div_eq_mul_inv]
  calc
    ∑ l : Fin N, normalizedSampleWeight (fun _ ↦ c) zSample l *
        scenarioRegret (Vstar l) resCost (xOpt l) xApprox
      = ∑ l : Fin N, (N : ℝ)⁻¹ * scenarioRegret (Vstar l) resCost (xOpt l) xApprox := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [normalizedSampleWeight_const_eq_inv hc zSample l, one_div]
    _ = (N : ℝ)⁻¹ * ∑ l : Fin N, scenarioRegret (Vstar l) resCost (xOpt l) xApprox :=
        (Finset.mul_sum _ _ _).symm
    _ = (∑ l : Fin N, scenarioRegret (Vstar l) resCost (xOpt l) xApprox) * (N : ℝ)⁻¹ :=
        mul_comm _ _

end ScenarioRegret

/-! ### 4. Concrete non-degenerate witnesses -/

section ConcreteWitness

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- Non-uniform 3-point discrete exogenous distribution `(1 / 2, 1 / 3, 1 / 6)` on `Fin 3`. -/
noncomputable def witnessExogProb : Fin 3 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 3
  | 2 => 1 / 6

/-- Pointwise nonnegativity of `witnessExogProb`. -/
theorem witnessExogProb_nonneg (z : Fin 3) : 0 ≤ witnessExogProb z := by
  fin_cases z <;> norm_num [witnessExogProb]

/-- Unit total mass of `witnessExogProb`. -/
theorem witnessExogProb_sum : ∑ z : Fin 3, witnessExogProb z = 1 := by
  rw [Fin.sum_univ_three]
  norm_num [witnessExogProb]

/-- Deterministic state transition map `Fin 2 → Fin 2 → Fin 3 → Fin 2` depending nontrivially on
the exogenous realization `z : Fin 3`. -/
def witnessExogDynamics : Fin 2 → Fin 2 → Fin 3 → Fin 2
  | 0, 0, 0 => 0
  | 0, 0, _ => 1
  | 0, 1, _ => 0
  | 1, 0, _ => 1
  | 1, 1, 2 => 0
  | 1, 1, _ => 1

/-- Single-stage 2-state, 2-action, 3-realization exogenous MDP witness for comparing exact
measure-theoretic, exact discrete, and sample-approximated Bellman operators. -/
noncomputable def witnessExogMDP : FiniteHorizonMDP (Fin 2) (Fin 2) 1 where
  feasibleActions _ _ := Finset.univ
  feasibleActions_nonempty _ _ := Finset.univ_nonempty
  transition _ := exogenousTransition witnessExogDynamics witnessExogProb
  transition_nonneg _ := exogenousTransition_nonneg witnessExogDynamics witnessExogProb_nonneg
  transition_sum_eq_one _ :=
    exogenousTransition_sum_eq_one witnessExogDynamics witnessExogProb_sum
  immediateCost _ s a := match s, a with
    | 0, 0 => 1
    | 0, 1 => 3
    | 1, 0 => 2
    | 1, 1 => 0
  terminalValue
    | 0 => 10
    | 1 => 2
  discount := 1 / 2
  discount_nonneg := by norm_num

private lemma witnessExogMDP_bellmanStep_zero :
    bellmanStep witnessExogMDP 0 witnessExogMDP.terminalValue 0 = 2 := by
  have h0 : expectedNextValue witnessExogMDP 0 witnessExogMDP.terminalValue 0 0 = 6 := by
    rw [expectedNextValue_exogenousTransition witnessExogMDP 0 witnessExogDynamics
      witnessExogProb rfl]
    rw [Fin.sum_univ_three]
    dsimp only [witnessExogMDP, witnessExogDynamics, witnessExogProb]
    norm_num
  have h1 : expectedNextValue witnessExogMDP 0 witnessExogMDP.terminalValue 0 1 = 10 := by
    rw [expectedNextValue_exogenousTransition witnessExogMDP 0 witnessExogDynamics
      witnessExogProb rfl]
    rw [Fin.sum_univ_three]
    dsimp only [witnessExogMDP, witnessExogDynamics, witnessExogProb]
    norm_num
  refine le_antisymm ?_ ?_
  · rw [bellmanStep_le_iff]
    intro a _
    rcases fin_two_cases a with rfl | rfl
    · rw [h0]; dsimp only [witnessExogMDP]; norm_num
    · rw [h1]; dsimp only [witnessExogMDP]; norm_num
  · rw [le_bellmanStep_iff]
    refine ⟨0, Finset.mem_univ _, ?_⟩
    rw [h0]; dsimp only [witnessExogMDP]; norm_num

/-- Concrete verification of `exactBellmanIntegral_eq_bellmanStep_of_pmf` and
`approxBellmanOp_eq_bellmanStep_of_equiv` on `witnessExogMDP`. -/
theorem approxSampleBellmanWitness_exact :
    exactBellmanIntegral
        (∑ z : Fin 3, ENNReal.ofReal (witnessExogProb z) • MeasureTheory.Measure.dirac z)
        witnessExogDynamics (fun s a _ ↦ witnessExogMDP.immediateCost 0 s a)
        witnessExogMDP.discount (witnessExogMDP.feasibleActions 0)
        (witnessExogMDP.feasibleActions_nonempty 0) witnessExogMDP.terminalValue 0 = 2 ∧
      approxBellmanOp witnessExogProb (Equiv.refl (Fin 3)) witnessExogDynamics
        (fun s a _ ↦ witnessExogMDP.immediateCost 0 s a) witnessExogMDP.discount
        (witnessExogMDP.feasibleActions 0) (witnessExogMDP.feasibleActions_nonempty 0)
        witnessExogMDP.terminalValue 0 = 2 := by
  refine ⟨?_, ?_⟩
  · rw [exactBellmanIntegral_eq_bellmanStep_of_pmf witnessExogMDP 0 witnessExogDynamics
      witnessExogProb witnessExogProb_nonneg witnessExogProb_sum rfl]
    exact witnessExogMDP_bellmanStep_zero
  · rw [approxBellmanOp_eq_bellmanStep_of_equiv witnessExogMDP 0 witnessExogProb
      (Equiv.refl (Fin 3)) witnessExogProb_sum witnessExogDynamics rfl]
    exact witnessExogMDP_bellmanStep_zero

/-- Concrete verification of `approxBellmanOp` and `abs_bellmanStep_sub_approxBellmanOp_le` on a
proper 2-point subsample of `Fin 3` (`0` and `2`), yielding normalized weights `3 / 4` and `1 / 4`,
approximate Bellman value `3`, and exact approximation discrepancy `1`. -/
theorem approxSampleBellmanWitness_subsample :
    let zSub : Fin 2 → Fin 3 := fun | 0 => 0 | 1 => 2
    normalizedSampleWeight witnessExogProb zSub 0 = 3 / 4 ∧
      normalizedSampleWeight witnessExogProb zSub 1 = 1 / 4 ∧
      approxBellmanOp witnessExogProb zSub witnessExogDynamics
        (fun s a _ ↦ witnessExogMDP.immediateCost 0 s a) witnessExogMDP.discount
        (witnessExogMDP.feasibleActions 0) (witnessExogMDP.feasibleActions_nonempty 0)
        witnessExogMDP.terminalValue (0 : Fin 2) = 3 ∧
      |bellmanStep witnessExogMDP 0 witnessExogMDP.terminalValue (0 : Fin 2) -
        approxBellmanOp witnessExogProb zSub witnessExogDynamics
          (fun s a _ ↦ witnessExogMDP.immediateCost 0 s a) witnessExogMDP.discount
          (witnessExogMDP.feasibleActions 0) (witnessExogMDP.feasibleActions_nonempty 0)
          witnessExogMDP.terminalValue (0 : Fin 2)| = 1 := by
  let zSub : Fin 2 → Fin 3 := fun | 0 => 0 | 1 => 2
  have hnorm : sampleNormalizer witnessExogProb zSub = 2 / 3 := by
    rw [sampleNormalizer_def, Fin.sum_univ_two]
    norm_num [zSub, witnessExogProb]
  have hw0 : normalizedSampleWeight witnessExogProb zSub 0 = 3 / 4 := by
    rw [normalizedSampleWeight_def, hnorm]
    norm_num [zSub, witnessExogProb]
  have hw1 : normalizedSampleWeight witnessExogProb zSub 1 = 1 / 4 := by
    rw [normalizedSampleWeight_def, hnorm]
    norm_num [zSub, witnessExogProb]
  have happrox : approxBellmanOp witnessExogProb zSub witnessExogDynamics
      (fun s a _ ↦ witnessExogMDP.immediateCost 0 s a) witnessExogMDP.discount
      (witnessExogMDP.feasibleActions 0) (witnessExogMDP.feasibleActions_nonempty 0)
      witnessExogMDP.terminalValue (0 : Fin 2) = 3 := by
    refine le_antisymm ?_ ?_
    · rw [approxBellmanOp_le_iff]
      intro a _
      rcases fin_two_cases a with rfl | rfl
      · rw [Fin.sum_univ_two, hw0, hw1]
        dsimp only [witnessExogMDP, witnessExogDynamics, zSub]
        norm_num
      · rw [Fin.sum_univ_two, hw0, hw1]
        dsimp only [witnessExogMDP, witnessExogDynamics, zSub]
        norm_num
    · rw [le_approxBellmanOp_iff]
      refine ⟨0, Finset.mem_univ _, ?_⟩
      rw [Fin.sum_univ_two, hw0, hw1]
      dsimp only [witnessExogMDP, witnessExogDynamics, zSub]
      norm_num
  refine ⟨hw0, hw1, happrox, ?_⟩
  rw [witnessExogMDP_bellmanStep_zero, happrox]
  norm_num

/-- Concrete 2-scenario capacity optimization witness illustrating strictly positive individual and
average scenario regret for a suboptimal candidate `xApprox = 3` on `X = [0, 10]`. -/
theorem scenarioRegretWitness_pos :
    let X : Set ℝ := Set.Icc 0 10
    let resCost : ℝ → ℝ := fun x ↦ 2 * x
    let Vstar : Fin 2 → ℝ → ℝ := fun
      | 0, x => 6 * x - x ^ 2
      | 1, x => 10 * x - x ^ 2
    let xOpt : Fin 2 → ℝ := fun | 0 => 2 | 1 => 4
    let xApprox : ℝ := 3
    xApprox ∈ X ∧
      (∀ l : Fin 2, ∀ x ∈ X,
        scenarioObjective (Vstar l) resCost x ≤ scenarioObjective (Vstar l) resCost (xOpt l)) ∧
      averageScenarioRegret Vstar resCost xOpt xApprox = 1 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro l x _
    rcases fin_two_cases l with rfl | rfl
    · rw [scenarioObjective_def, scenarioObjective_def]
      nlinarith [sq_nonneg (x - 2)]
    · rw [scenarioObjective_def, scenarioObjective_def]
      nlinarith [sq_nonneg (x - 4)]
  · rw [averageScenarioRegret_def, Fin.sum_univ_two]
    norm_num [scenarioRegret_def, scenarioObjective_def]

end ConcreteWitness

end Papers.arxiv_2505_01808.DrayageProcurement

end
