module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Hongxu Chen, Jiacai Liu, Ke Wei,
   "Policy Mirror Descent with Temporal Difference Learning: Sample Complexity under Online Markov
   Data", arXiv:2512.24056 (v1), https://arxiv.org/abs/2512.24056v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2512_24056/README.md.
-/

public import Papers.arxiv_2512_24056.MarkovMixing

/-!
# Exploration Assumptions, Stationary State-Action Measures, and Weighted Bellman Operators

Sections 3 and 4 stationary-measure and weighted-Bellman operator infrastructure for *Policy
Mirror Descent with Temporal Difference Learning: Sample Complexity under Online Markov Data*
(`arXiv:2512.24056v1`):

- **Behavior exploration & ergodicity**: minimum exploration probability
  `minBehaviorProb`, unique stationary state and state-action distributions `stationaryStateDist`,
  `behaviorStateActionDist` ($\sigma^{\pi_b}$), `stationaryCompDist`, `compStateActionDist`
  ($\sigma^{\pi_b \circ \pi}$), and uniform lower bounds $\tilde{\sigma}_b, \tilde{\sigma} > 0$.
- **Weighted Bellman operators**:
  $\mathcal{F}^\pi_{\sigma, \alpha}$, contraction matrices $A^\pi$ and $A^{\pi_b \circ \pi}$, fixed
  point $Q^\pi$, $\ell_\infty$-contraction rate $1 - \alpha(1 - \gamma)\sigma_{\min}$, and
  matrix-power perturbation bounds.
- **State-slice index matrices**: $E_s \in \mathbb{R}^{|\mathcal{A}| \times
  |\mathcal{S}||\mathcal{A}|}$ and $J_s = E_s^\top E_s$, inner-product reduction, and
  $\ell_1$-norm bounds.

## Source correspondence

- `manuscript.tex`:
  - Assumption `\label{ass:behavior-exploration}`: `HasBehaviorExploration`, `minBehaviorProb`.
  - Eq. `\label{eq:EsJs}`: `stateSliceProjMat`, `stateSliceIdemMat`,
    `dotProduct_stateSliceIdemMat_mulVec`.
  - Proposition `\label{pro:Expected-TD-AC-PMD:sigma-bellman-property}` and Eq.
    `\label{eq:Api-bound}`: `expectedWeightedBellmanOp_policyQ`,
    `norm_expectedWeightedBellmanOp_sub_le`, `matInfNorm_expectedWeightedBellmanMatrix_le`.
  - Proposition `\label{pro:Approximated-TD-AC-PMD:sigma-bellman-property}`:
    `approxWeightedBellmanOp_policyQ`, `norm_approxWeightedBellmanOp_sub_le`,
    `matInfNorm_approxWeightedBellmanMatrix_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_24056

open scoped BigOperators Matrix NNReal Topology
open Finset ProbabilityTheory Set

/-! ### 1. Behavior Policy Exploration and Stationary
Distributions -/

section StationaryDistributions

/-- Assumption `\label{ass:behavior-exploration}`: the behavior policy $\pi_b$ explores every
state-action pair with strictly positive probability, $\pi_b(a \mid s) > 0$. -/
def HasBehaviorExploration {S A : Type*} (πb : S → PMF A) : Prop :=
  ∀ s : S, ∀ a : A, 0 < (πb s a).toReal

lemma hasBehaviorExploration_def {S A : Type*} (πb : S → PMF A) :
    HasBehaviorExploration πb = ∀ s : S, ∀ a : A, 0 < (πb s a).toReal := rfl

@[simp, grind =]
lemma hasBehaviorExploration_iff {S A : Type*} (πb : S → PMF A) :
    HasBehaviorExploration πb ↔ ∀ s : S, ∀ a : A, 0 < (πb s a).toReal := Iff.rfl

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]

/-- Minimum exploration probability $\tilde{\pi}_b := \min_{(s,a)} \pi_b(a \mid s)$. -/
noncomputable def minBehaviorProb [Nonempty A] (πb : S → PMF A) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun sa : S × A ↦ (πb sa.1 sa.2).toReal)

lemma minBehaviorProb_def [Nonempty A] (πb : S → PMF A) :
    minBehaviorProb πb =
      Finset.univ.inf' Finset.univ_nonempty (fun sa : S × A ↦ (πb sa.1 sa.2).toReal) := rfl

lemma minBehaviorProb_le [Nonempty A] (πb : S → PMF A) (s : S) (a : A) :
    minBehaviorProb πb ≤ (πb s a).toReal :=
  Finset.inf'_le (fun sa : S × A ↦ (πb sa.1 sa.2).toReal) (Finset.mem_univ (s, a))

lemma minBehaviorProb_nonneg [Nonempty A] (πb : S → PMF A) : 0 ≤ minBehaviorProb πb := by
  obtain ⟨⟨s₀, a₀⟩, _, hmem⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun sa : S × A ↦ (πb sa.1 sa.2).toReal)
  rw [minBehaviorProb_def, hmem]
  exact ENNReal.toReal_nonneg

lemma minBehaviorProb_pos_iff [Nonempty A] (πb : S → PMF A) :
    0 < minBehaviorProb πb ↔ HasBehaviorExploration πb := by
  obtain ⟨⟨s₀, a₀⟩, _, hmem⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun sa : S × A ↦ (πb sa.1 sa.2).toReal)
  constructor
  · intro hpos s a
    exact hpos.trans_le (minBehaviorProb_le πb s a)
  · intro hexp
    rw [minBehaviorProb_def, hmem]
    exact hexp s₀ a₀

lemma HasBehaviorExploration.minBehaviorProb_pos [Nonempty A] {πb : S → PMF A}
    (hExp : HasBehaviorExploration πb) : 0 < minBehaviorProb πb :=
  (minBehaviorProb_pos_iff πb).mpr hExp

variable [DecidableEq S]

/-- Unique stationary state distribution $\nu^{\pi_b} \in \Delta(\mathcal{S})$ of the primitive
transition matrix $P^{\pi_b}_{\mathcal{S}}$. -/
noncomputable def stationaryStateDist (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : (stateTransitionMatrix M πb).IsPrimitive) : S → ℝ :=
  Classical.choose
    (existsUnique_stationary_of_isPrimitive
      (isStochasticMatrix_stateTransitionMatrix M πb) hErg).exists

lemma isProbDist_stationaryStateDist (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : (stateTransitionMatrix M πb).IsPrimitive) :
    IsProbDist (stationaryStateDist M πb hErg) :=
  (Classical.choose_spec
    (existsUnique_stationary_of_isPrimitive
      (isStochasticMatrix_stateTransitionMatrix M πb) hErg).exists).1

lemma isStationaryMeasure_stationaryStateDist (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : (stateTransitionMatrix M πb).IsPrimitive) :
    IsStationaryMeasure (stateTransitionMatrix M πb) (stationaryStateDist M πb hErg) :=
  (Classical.choose_spec
    (existsUnique_stationary_of_isPrimitive
      (isStochasticMatrix_stateTransitionMatrix M πb) hErg).exists).2.1

lemma stationaryStateDist_pos (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : (stateTransitionMatrix M πb).IsPrimitive) (s : S) :
    0 < stationaryStateDist M πb hErg s :=
  (Classical.choose_spec
    (existsUnique_stationary_of_isPrimitive
      (isStochasticMatrix_stateTransitionMatrix M πb) hErg).exists).2.2 s

lemma stationaryStateDist_eq_of_isStationaryMeasure (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : (stateTransitionMatrix M πb).IsPrimitive) {ν : S → ℝ}
    (hν_prob : IsProbDist ν) (hν_stat : IsStationaryMeasure (stateTransitionMatrix M πb) ν) :
    ν = stationaryStateDist M πb hErg :=
  Matrix.eq_of_isIrreducible_isStationaryMeasure_isProbDist hErg.isIrreducible
    hν_stat hν_prob (isStationaryMeasure_stationaryStateDist M πb hErg)
    (isProbDist_stationaryStateDist M πb hErg)

/-- Minimum stationary state probability $\tilde{\nu}_b := \min_{s \in \mathcal{S}} \nu^{\pi_b}(s)$.
-/
noncomputable def minStationaryStateDist (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : (stateTransitionMatrix M πb).IsPrimitive) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (stationaryStateDist M πb hErg)

lemma minStationaryStateDist_le (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : (stateTransitionMatrix M πb).IsPrimitive) (s : S) :
    minStationaryStateDist M πb hErg ≤ stationaryStateDist M πb hErg s :=
  Finset.inf'_le (stationaryStateDist M πb hErg) (Finset.mem_univ s)

lemma minStationaryStateDist_pos (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : (stateTransitionMatrix M πb).IsPrimitive) :
    0 < minStationaryStateDist M πb hErg := by
  obtain ⟨s₀, _, hmem⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (stationaryStateDist M πb hErg)
  rw [minStationaryStateDist, hmem]
  exact stationaryStateDist_pos M πb hErg s₀

/-- Stationary state-action distribution $\sigma^{\pi_b}(s, a) := \nu^{\pi_b}(s)\, \pi_b(a \mid s)$
induced by behavior policy $\pi_b$. -/
noncomputable def behaviorStateActionDist (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : (stateTransitionMatrix M πb).IsPrimitive) (sa : S × A) : ℝ :=
  stationaryStateDist M πb hErg sa.1 * (πb sa.1 sa.2).toReal

lemma behaviorStateActionDist_apply (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : (stateTransitionMatrix M πb).IsPrimitive) (s : S) (a : A) :
    behaviorStateActionDist M πb hErg (s, a) =
      stationaryStateDist M πb hErg s * (πb s a).toReal := rfl

lemma isProbDist_behaviorStateActionDist (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : (stateTransitionMatrix M πb).IsPrimitive) :
    IsProbDist (behaviorStateActionDist M πb hErg) := by
  have hν := isProbDist_stationaryStateDist M πb hErg
  refine ⟨fun sa ↦ mul_nonneg (hν.nonneg sa.1) ENNReal.toReal_nonneg, ?_⟩
  simp only [Fintype.sum_prod_type, behaviorStateActionDist_apply, ← mul_sum,
    PMF.sum_toReal_eq_one, mul_one, hν.sum_eq_one]

lemma isStationaryMeasure_behaviorStateActionDist (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : (stateTransitionMatrix M πb).IsPrimitive) :
    IsStationaryMeasure (stateActionTransitionMatrix M πb)
      (behaviorStateActionDist M πb hErg) := by
  have hstat := isStationaryMeasure_stationaryStateDist M πb hErg
  ext ⟨s', a'⟩
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, behaviorStateActionDist_apply,
    stateActionTransitionMatrix_apply]
  have hs' := congrFun hstat s'
  simp only [Matrix.vecMul, dotProduct, stateTransitionMatrix_apply] at hs'
  calc ∑ s : S, ∑ a : A,
        stationaryStateDist M πb hErg s * (πb s a).toReal *
          ((M.P s a s').toReal * (πb s' a').toReal)
      = (∑ s : S, stationaryStateDist M πb hErg s *
          ∑ a : A, (πb s a).toReal * (M.P s a s').toReal) * (πb s' a').toReal := by
        rw [sum_mul]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [mul_sum, sum_mul]
        exact sum_congr rfl fun a _ ↦ by ring
    _ = stationaryStateDist M πb hErg s' * (πb s' a').toReal := by rw [hs']

lemma behaviorStateActionDist_pos (M : FiniteMDP S A) {πb : S → PMF A}
    (hExp : HasBehaviorExploration πb) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (sa : S × A) : 0 < behaviorStateActionDist M πb hErg sa :=
  mul_pos (stationaryStateDist_pos M πb hErg sa.1) (hExp sa.1 sa.2)

lemma behaviorStateActionDist_le_one (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : (stateTransitionMatrix M πb).IsPrimitive) (sa : S × A) :
    behaviorStateActionDist M πb hErg sa ≤ 1 := by
  have hp := isProbDist_behaviorStateActionDist M πb hErg
  calc behaviorStateActionDist M πb hErg sa
      ≤ ∑ x : S × A, behaviorStateActionDist M πb hErg x :=
        Finset.single_le_sum (fun x _ ↦ hp.nonneg x) (Finset.mem_univ sa)
    _ = 1 := hp.sum_eq_one

/-- Minimum stationary state-action probability
$\tilde{\sigma}_b := \min_{(s, a)} \sigma^{\pi_b}(s, a)$. -/
noncomputable def minBehaviorSAProb [Nonempty A] (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : (stateTransitionMatrix M πb).IsPrimitive) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (behaviorStateActionDist M πb hErg)

lemma minBehaviorSAProb_le [Nonempty A] (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : (stateTransitionMatrix M πb).IsPrimitive) (sa : S × A) :
    minBehaviorSAProb M πb hErg ≤ behaviorStateActionDist M πb hErg sa :=
  Finset.inf'_le (behaviorStateActionDist M πb hErg) (Finset.mem_univ sa)

lemma minBehaviorSAProb_pos [Nonempty A] (M : FiniteMDP S A) {πb : S → PMF A}
    (hExp : HasBehaviorExploration πb) (hErg : (stateTransitionMatrix M πb).IsPrimitive) :
    0 < minBehaviorSAProb M πb hErg := by
  obtain ⟨sa₀, _, hmem⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (behaviorStateActionDist M πb hErg)
  rw [minBehaviorSAProb, hmem]
  exact behaviorStateActionDist_pos M hExp hErg sa₀

lemma minBehaviorSAProb_le_one [Nonempty A] (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : (stateTransitionMatrix M πb).IsPrimitive) :
    minBehaviorSAProb M πb hErg ≤ 1 := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact (minBehaviorSAProb_le M πb hErg (s₀, a₀)).trans
    (behaviorStateActionDist_le_one M πb hErg (s₀, a₀))

lemma minStationaryStateDist_mul_minBehaviorProb_le [Nonempty A] (M : FiniteMDP S A)
    (πb : S → PMF A) (hErg : (stateTransitionMatrix M πb).IsPrimitive) :
    minStationaryStateDist M πb hErg * minBehaviorProb πb ≤ minBehaviorSAProb M πb hErg := by
  refine Finset.le_inf' Finset.univ_nonempty _ fun ⟨s, a⟩ _ ↦ ?_
  rw [behaviorStateActionDist_apply]
  exact mul_le_mul (minStationaryStateDist_le M πb hErg s) (minBehaviorProb_le πb s a)
    (minBehaviorProb_nonneg πb) (stationaryStateDist_pos M πb hErg s).le

/-- Unique stationary state distribution $\nu^{\pi_b \circ \pi} \in \Delta(\mathcal{S})$ of the
composed transition matrix $P^{\pi_b \circ \pi}_{\mathcal{S}}$ under `\label{ass:ergodicity-2}`. -/
noncomputable def stationaryCompDist (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π : S → PMF A, (compStateTransitionMatrix M πb π).IsPrimitive)
    (π : S → PMF A) : S → ℝ :=
  Classical.choose
    (existsUnique_stationary_of_isPrimitive
      (isStochasticMatrix_compStateTransitionMatrix M πb π) (hErg π)).exists

lemma isProbDist_stationaryCompDist (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π : S → PMF A, (compStateTransitionMatrix M πb π).IsPrimitive)
    (π : S → PMF A) : IsProbDist (stationaryCompDist M πb hErg π) :=
  (Classical.choose_spec
    (existsUnique_stationary_of_isPrimitive
      (isStochasticMatrix_compStateTransitionMatrix M πb π) (hErg π)).exists).1

lemma isStationaryMeasure_stationaryCompDist (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π : S → PMF A, (compStateTransitionMatrix M πb π).IsPrimitive)
    (π : S → PMF A) :
    IsStationaryMeasure (compStateTransitionMatrix M πb π)
      (stationaryCompDist M πb hErg π) :=
  (Classical.choose_spec
    (existsUnique_stationary_of_isPrimitive
      (isStochasticMatrix_compStateTransitionMatrix M πb π) (hErg π)).exists).2.1

lemma stationaryCompDist_pos (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π : S → PMF A, (compStateTransitionMatrix M πb π).IsPrimitive)
    (π : S → PMF A) (s : S) : 0 < stationaryCompDist M πb hErg π s :=
  (Classical.choose_spec
    (existsUnique_stationary_of_isPrimitive
      (isStochasticMatrix_compStateTransitionMatrix M πb π) (hErg π)).exists).2.2 s

lemma stationaryCompDist_eq_of_isStationaryMeasure (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π : S → PMF A, (compStateTransitionMatrix M πb π).IsPrimitive)
    (π : S → PMF A) {ν : S → ℝ} (hν_prob : IsProbDist ν)
    (hν_stat : IsStationaryMeasure (compStateTransitionMatrix M πb π) ν) :
    ν = stationaryCompDist M πb hErg π :=
  Matrix.eq_of_isIrreducible_isStationaryMeasure_isProbDist (hErg π).isIrreducible
    hν_stat hν_prob (isStationaryMeasure_stationaryCompDist M πb hErg π)
    (isProbDist_stationaryCompDist M πb hErg π)

/-- Stationary state-action distribution $\sigma^{\pi_b \circ \pi}(s, a) :=
\nu^{\pi_b \circ \pi}(s)\, \pi_b(a \mid s)$ for Approximate TD-PMD. -/
noncomputable def compStateActionDist (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π : S → PMF A, (compStateTransitionMatrix M πb π).IsPrimitive)
    (π : S → PMF A) (sa : S × A) : ℝ :=
  stationaryCompDist M πb hErg π sa.1 * (πb sa.1 sa.2).toReal

lemma compStateActionDist_apply (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π : S → PMF A, (compStateTransitionMatrix M πb π).IsPrimitive)
    (π : S → PMF A) (s : S) (a : A) :
    compStateActionDist M πb hErg π (s, a) =
      stationaryCompDist M πb hErg π s * (πb s a).toReal := rfl

lemma isProbDist_compStateActionDist (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π : S → PMF A, (compStateTransitionMatrix M πb π).IsPrimitive)
    (π : S → PMF A) : IsProbDist (compStateActionDist M πb hErg π) := by
  have hν := isProbDist_stationaryCompDist M πb hErg π
  refine ⟨fun sa ↦ mul_nonneg (hν.nonneg sa.1) ENNReal.toReal_nonneg, ?_⟩
  simp only [Fintype.sum_prod_type, compStateActionDist_apply, ← mul_sum,
    PMF.sum_toReal_eq_one, mul_one, hν.sum_eq_one]

lemma compStateActionDist_le_one (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π : S → PMF A, (compStateTransitionMatrix M πb π).IsPrimitive)
    (π : S → PMF A) (sa : S × A) : compStateActionDist M πb hErg π sa ≤ 1 := by
  have hp := isProbDist_compStateActionDist M πb hErg π
  calc compStateActionDist M πb hErg π sa
      ≤ ∑ x : S × A, compStateActionDist M πb hErg π x :=
        Finset.single_le_sum (fun x _ ↦ hp.nonneg x) (Finset.mem_univ sa)
    _ = 1 := hp.sum_eq_one

/-- Uniform lower bound $\tilde{\sigma} > 0$ and uniform geometric mixing $(m, \kappa)$ for
`stationaryCompDist` and `compStateActionDist`. -/
theorem exists_uniform_comp_ergodicity [Nonempty A] (M : FiniteMDP S A) {πb : S → PMF A}
    (hExp : HasBehaviorExploration πb)
    (hErg : ∀ π : S → PMF A, (compStateTransitionMatrix M πb π).IsPrimitive) :
    ∃ σ_min > 0, ∃ m > 0, ∃ κ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ π : S → PMF A, ∀ sa : S × A, σ_min ≤ compStateActionDist M πb hErg π sa) ∧
      (∀ π : S → PMF A, ∀ s : S, ∀ t : ℕ,
        tvDistVec (((compStateTransitionMatrix M πb π) ^ t) s)
          (stationaryCompDist M πb hErg π) ≤ m * κ ^ t) := by
  obtain ⟨ν_min, hν_pos, m, hm_pos, κ, hκ, hall⟩ := exists_uniform_ergodicity_comp M πb hErg
  let σ_min := ν_min * minBehaviorProb πb
  refine ⟨σ_min, mul_pos hν_pos hExp.minBehaviorProb_pos, m, hm_pos, κ, hκ, ?_, ?_⟩
  · intro π ⟨s, a⟩
    obtain ⟨ν, hν_prob, hν_stat, hν_ge, _⟩ := hall π
    have heq := stationaryCompDist_eq_of_isStationaryMeasure M πb hErg π hν_prob hν_stat
    rw [compStateActionDist_apply, ← heq]
    exact mul_le_mul (hν_ge s) (minBehaviorProb_le πb s a)
      (minBehaviorProb_nonneg πb) (hν_pos.le.trans (hν_ge s))
  · intro π s t
    obtain ⟨ν, hν_prob, hν_stat, _, hmix⟩ := hall π
    have heq := stationaryCompDist_eq_of_isStationaryMeasure M πb hErg π hν_prob hν_stat
    rw [← heq]
    exact hmix s t

/-- Canonical uniform stationary state-action lower bound
$\tilde{\sigma} := \inf_{\pi \in \Pi} \min_{(s, a) \in \mathcal{S} \times \mathcal{A}}
\sigma^{\pi_b \circ \pi}(s, a)$ (`manuscript.tex` line 1131), evaluated over non-empty state and
action spaces where policies exist. -/
noncomputable def minCompSAProb (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π : S → PMF A, (compStateTransitionMatrix M πb π).IsPrimitive) : ℝ :=
  sInf (Set.range fun p : (S → PMF A) × (S × A) ↦ compStateActionDist M πb hErg p.1 p.2)

lemma minCompSAProb_def (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π : S → PMF A, (compStateTransitionMatrix M πb π).IsPrimitive) :
    minCompSAProb M πb hErg =
      sInf (Set.range fun p : (S → PMF A) × (S × A) ↦ compStateActionDist M πb hErg p.1 p.2) := rfl

lemma minCompSAProb_le (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π : S → PMF A, (compStateTransitionMatrix M πb π).IsPrimitive)
    (π : S → PMF A) (sa : S × A) :
    minCompSAProb M πb hErg ≤ compStateActionDist M πb hErg π sa := by
  refine csInf_le ⟨0, ?_⟩ ⟨(π, sa), rfl⟩
  rintro _ ⟨⟨π', sa'⟩, rfl⟩
  exact (isProbDist_compStateActionDist M πb hErg π').nonneg sa'

lemma minCompSAProb_pos [Nonempty A] (M : FiniteMDP S A) {πb : S → PMF A}
    (hExp : HasBehaviorExploration πb)
    (hErg : ∀ π : S → PMF A, (compStateTransitionMatrix M πb π).IsPrimitive) :
    0 < minCompSAProb M πb hErg := by
  obtain ⟨σ₀, hσ₀_pos, _, _, _, _, hge, _⟩ := exists_uniform_comp_ergodicity M hExp hErg
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine hσ₀_pos.trans_le (le_csInf ⟨_, ⟨(fun _ ↦ PMF.pure a₀, (s₀, a₀)), rfl⟩⟩ ?_)
  rintro _ ⟨⟨π, sa⟩, rfl⟩
  exact hge π sa

lemma minCompSAProb_le_one [Nonempty A] (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π : S → PMF A, (compStateTransitionMatrix M πb π).IsPrimitive) :
    minCompSAProb M πb hErg ≤ 1 := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact (minCompSAProb_le M πb hErg (fun _ ↦ PMF.pure a₀) (s₀, a₀)).trans
    (compStateActionDist_le_one M πb hErg (fun _ ↦ PMF.pure a₀) (s₀, a₀))

end StationaryDistributions

/-! ### 2. Weighted Bellman Operators, Matrices $A^\pi$ and $A^{\pi_b \circ \pi}$, and
Contraction Properties -/

section WeightedBellman

variable {S A : Type*} [Fintype S] [Fintype A]

/-- The $\sigma$-weighted Bellman operator
$\mathcal{F}^\pi_{\sigma, \alpha} Q(s, a) := Q(s, a) + \alpha\, \sigma(s, a) [\mathcal{F}^\pi Q -
Q](s, a)$, specializing to $\mathcal{F}^\pi_{\pi_b, \alpha}$ ($\sigma = \sigma^{\pi_b}$) and
$\mathcal{F}^\pi_{\pi_b \circ \pi, \alpha}$ ($\sigma = \sigma^{\pi_b \circ \pi}$). -/
noncomputable def weightedBellmanOp (M : FiniteMDP S A) (σ : S × A → ℝ) (α : ℝ)
    (π : S → PMF A) (Q : S × A → ℝ) : S × A → ℝ :=
  fun sa ↦ Q sa + α * σ sa * (bellmanQOp M π Q sa - Q sa)

lemma weightedBellmanOp_def (M : FiniteMDP S A) (σ : S × A → ℝ) (α : ℝ)
    (π : S → PMF A) (Q : S × A → ℝ) :
    weightedBellmanOp M σ α π Q =
      fun sa ↦ Q sa + α * σ sa * (bellmanQOp M π Q sa - Q sa) := rfl

@[simp, grind =]
lemma weightedBellmanOp_apply (M : FiniteMDP S A) (σ : S × A → ℝ) (α : ℝ)
    (π : S → PMF A) (Q : S × A → ℝ) (sa : S × A) :
    weightedBellmanOp M σ α π Q sa =
      Q sa + α * σ sa * (bellmanQOp M π Q sa - Q sa) := rfl

/-- Fixed-point property $\mathcal{F}^\pi_{\sigma, \alpha} Q^\pi = Q^\pi$. -/
theorem weightedBellmanOp_policyQ (M : FiniteMDP S A) (σ : S × A → ℝ) (α : ℝ)
    (π : S → PMF A) : weightedBellmanOp M σ α π (policyQ M π) = policyQ M π := by
  ext sa
  rw [weightedBellmanOp_apply, bellmanQOp_policyQ M π, sub_self, mul_zero, add_zero]

/-- Linear contraction matrix $A^{\sigma, \pi} = I - \alpha\, \mathrm{diag}(\sigma)(I - \gamma
P^\pi_{\mathcal{S} \times \mathcal{A}})$. -/
noncomputable def weightedBellmanMatrix [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (σ : S × A → ℝ) (α : ℝ) (π : S → PMF A) :
    Matrix (S × A) (S × A) ℝ :=
  1 - α • (Matrix.diagonal σ * (1 - M.γ • stateActionTransitionMatrix M π))

lemma weightedBellmanMatrix_def [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (σ : S × A → ℝ) (α : ℝ) (π : S → PMF A) :
    weightedBellmanMatrix M σ α π =
      1 - α • (Matrix.diagonal σ * (1 - M.γ • stateActionTransitionMatrix M π)) := rfl

lemma weightedBellmanOp_sub_eq_mulVec [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (σ : S × A → ℝ) (α : ℝ) (π : S → PMF A) (Q₁ Q₂ : S × A → ℝ) :
    weightedBellmanOp M σ α π Q₁ - weightedBellmanOp M σ α π Q₂ =
      weightedBellmanMatrix M σ α π *ᵥ (Q₁ - Q₂) := by
  ext sa
  have hbell := congrFun (bellmanQOp_sub_eq_mulVec M π Q₁ Q₂) sa
  simp only [Pi.sub_apply, weightedBellmanOp_apply]
  have hmat : (weightedBellmanMatrix M σ α π *ᵥ (Q₁ - Q₂)) sa =
      (Q₁ sa - Q₂ sa) -
        α * σ sa * ((Q₁ sa - Q₂ sa) -
          M.γ * (stateActionTransitionMatrix M π *ᵥ (Q₁ - Q₂)) sa) := by
    rw [weightedBellmanMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ring
  rw [hmat]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hbell
  calc Q₁ sa + α * σ sa * (bellmanQOp M π Q₁ sa - Q₁ sa) -
        (Q₂ sa + α * σ sa * (bellmanQOp M π Q₂ sa - Q₂ sa))
      = (Q₁ sa - Q₂ sa) + α * σ sa *
          ((bellmanQOp M π Q₁ sa - bellmanQOp M π Q₂ sa) - (Q₁ sa - Q₂ sa)) := by ring
    _ = (Q₁ sa - Q₂ sa) - α * σ sa *
          ((Q₁ sa - Q₂ sa) - M.γ * (stateActionTransitionMatrix M π *ᵥ (Q₁ - Q₂)) sa) := by
        rw [hbell]
        ring

/-- Generic contraction bound for $\mathcal{F}^\pi_{\sigma, \alpha}$: if $\alpha \in [0, 1]$ and
$\sigma_{\min} \le \sigma(s, a) \le 1$, then $\|\mathcal{F}^\pi_{\sigma, \alpha} Q -
\mathcal{F}^\pi_{\sigma, \alpha} Q'\|_\infty \le (1 - \alpha(1 - \gamma)\sigma_{\min})
\|Q - Q'\|_\infty$. -/
theorem norm_weightedBellmanOp_sub_le [Nonempty S] [Nonempty A]
    (M : FiniteMDP S A) {σ : S × A → ℝ} {α σ_min : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hσ_min : 0 ≤ σ_min)
    (hσ_ge : ∀ sa, σ_min ≤ σ sa) (hσ_le : ∀ sa, σ sa ≤ 1)
    (π : S → PMF A) (Q₁ Q₂ : S × A → ℝ) :
    ‖weightedBellmanOp M σ α π Q₁ - weightedBellmanOp M σ α π Q₂‖ ≤
      (1 - α * (1 - M.γ) * σ_min) * ‖Q₁ - Q₂‖ := by
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hσ_le1 : σ_min ≤ 1 := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    obtain ⟨a₀⟩ := ‹Nonempty A›
    exact (hσ_ge (s₀, a₀)).trans (hσ_le (s₀, a₀))
  have hαγ_nn : 0 ≤ α * (1 - M.γ) := mul_nonneg hα0 h1γ.le
  have hαγ_le1 : α * (1 - M.γ) ≤ 1 := by nlinarith [M.gamma_nonneg]
  have hfac_nn : 0 ≤ 1 - α * (1 - M.γ) * σ_min := by
    have : α * (1 - M.γ) * σ_min ≤ 1 * 1 :=
      mul_le_mul hαγ_le1 hσ_le1 hσ_min zero_le_one
    linarith
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hfac_nn (norm_nonneg (Q₁ - Q₂)))]
  intro sa
  rw [Pi.sub_apply, Real.norm_eq_abs, weightedBellmanOp_apply, weightedBellmanOp_apply]
  have hσ_nn : 0 ≤ σ sa := hσ_min.trans (hσ_ge sa)
  have hcoef_nn : 0 ≤ 1 - α * σ sa := by nlinarith [hσ_le sa]
  have hrew : (Q₁ sa + α * σ sa * (bellmanQOp M π Q₁ sa - Q₁ sa)) -
      (Q₂ sa + α * σ sa * (bellmanQOp M π Q₂ sa - Q₂ sa)) =
      (1 - α * σ sa) * (Q₁ sa - Q₂ sa) +
        (α * σ sa) * (bellmanQOp M π Q₁ sa - bellmanQOp M π Q₂ sa) := by ring
  rw [hrew]
  have hq : |Q₁ sa - Q₂ sa| ≤ ‖Q₁ - Q₂‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (Q₁ - Q₂) sa
  have hF : |bellmanQOp M π Q₁ sa - bellmanQOp M π Q₂ sa| ≤ M.γ * ‖Q₁ - Q₂‖ := by
    have h1 : |bellmanQOp M π Q₁ sa - bellmanQOp M π Q₂ sa| ≤
        ‖bellmanQOp M π Q₁ - bellmanQOp M π Q₂‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (bellmanQOp M π Q₁ - bellmanQOp M π Q₂) sa
    exact h1.trans (norm_bellmanQOp_sub_le M π Q₁ Q₂)
  calc |(1 - α * σ sa) * (Q₁ sa - Q₂ sa) +
          (α * σ sa) * (bellmanQOp M π Q₁ sa - bellmanQOp M π Q₂ sa)|
      ≤ |(1 - α * σ sa) * (Q₁ sa - Q₂ sa)| +
          |(α * σ sa) * (bellmanQOp M π Q₁ sa - bellmanQOp M π Q₂ sa)| := abs_add_le _ _
    _ = (1 - α * σ sa) * |Q₁ sa - Q₂ sa| +
          (α * σ sa) * |bellmanQOp M π Q₁ sa - bellmanQOp M π Q₂ sa| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hcoef_nn, abs_of_nonneg (mul_nonneg hα0 hσ_nn)]
    _ ≤ (1 - α * σ sa) * ‖Q₁ - Q₂‖ + (α * σ sa) * (M.γ * ‖Q₁ - Q₂‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hq hcoef_nn)
          (mul_le_mul_of_nonneg_left hF (mul_nonneg hα0 hσ_nn))
    _ = (1 - α * (1 - M.γ) * σ sa) * ‖Q₁ - Q₂‖ := by ring
    _ ≤ (1 - α * (1 - M.γ) * σ_min) * ‖Q₁ - Q₂‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hle := mul_le_mul_of_nonneg_left (hσ_ge sa) hαγ_nn
        linarith

/-- Matrix $\ell_\infty$ norm bound:
$\|A^{\sigma, \pi}\|_\infty \le 1 - \alpha(1 - \gamma)\sigma_{\min}$. -/
theorem matInfNorm_weightedBellmanMatrix_le [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) {σ : S × A → ℝ} {α σ_min : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hσ_min : 0 ≤ σ_min)
    (hσ_ge : ∀ sa, σ_min ≤ σ sa) (hσ_le : ∀ sa, σ sa ≤ 1)
    (π : S → PMF A) :
    matInfNorm (weightedBellmanMatrix M σ α π) ≤ 1 - α * (1 - M.γ) * σ_min := by
  rw [matInfNorm_le_iff]
  intro sa
  let v : S × A → ℝ := fun sa' ↦ if 0 ≤ weightedBellmanMatrix M σ α π sa sa' then 1 else -1
  have hv_norm : ‖v‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro sa'
    simp only [v, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hsum : ∑ sa' : S × A, |weightedBellmanMatrix M σ α π sa sa'| =
      (weightedBellmanMatrix M σ α π *ᵥ v) sa := by
    simp only [Matrix.mulVec, dotProduct]
    refine sum_congr rfl fun sa' _ ↦ ?_
    simp only [v]
    split_ifs with hnn
    · rw [abs_of_nonneg hnn, mul_one]
    · rw [abs_of_neg (not_le.mp hnn), mul_neg_one]
  have hmul : (weightedBellmanMatrix M σ α π *ᵥ v) sa ≤
      ‖weightedBellmanMatrix M σ α π *ᵥ v‖ := by
    have h := norm_le_pi_norm (weightedBellmanMatrix M σ α π *ᵥ v) sa
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hvec : weightedBellmanMatrix M σ α π *ᵥ v =
      weightedBellmanOp M σ α π v - weightedBellmanOp M σ α π 0 := by
    have h := weightedBellmanOp_sub_eq_mulVec M σ α π v 0
    simpa only [sub_zero] using h.symm
  rw [hsum]
  calc (weightedBellmanMatrix M σ α π *ᵥ v) sa
      ≤ ‖weightedBellmanMatrix M σ α π *ᵥ v‖ := hmul
    _ = ‖weightedBellmanOp M σ α π v - weightedBellmanOp M σ α π 0‖ := by rw [hvec]
    _ ≤ (1 - α * (1 - M.γ) * σ_min) * ‖v - 0‖ :=
        norm_weightedBellmanOp_sub_le M hα0 hα1 hσ_min hσ_ge hσ_le π v 0
    _ ≤ (1 - α * (1 - M.γ) * σ_min) * 1 := by
        rw [sub_zero]
        have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
        obtain ⟨s₀⟩ := ‹Nonempty S›
        obtain ⟨a₀⟩ := ‹Nonempty A›
        have hσ_le1 : σ_min ≤ 1 := (hσ_ge (s₀, a₀)).trans (hσ_le (s₀, a₀))
        have hαγ_le1 : α * (1 - M.γ) ≤ 1 := by nlinarith [M.gamma_nonneg]
        have hfac_nn : 0 ≤ 1 - α * (1 - M.γ) * σ_min := by
          have : α * (1 - M.γ) * σ_min ≤ 1 * 1 :=
            mul_le_mul hαγ_le1 hσ_le1 hσ_min zero_le_one
          linarith
        exact mul_le_mul_of_nonneg_left hv_norm hfac_nn
    _ = 1 - α * (1 - M.γ) * σ_min := mul_one _

/-- Algebraic decomposition for the difference of two weighted Bellman contraction matrices:
$A^{\sigma_1, \pi_1} - A^{\sigma_2, \pi_2} = \alpha\bigl((\Sigma_2 - \Sigma_1)(I - \gamma
P^{\pi_1}_{\mathcal{S}\times\mathcal{A}}) + \gamma\, \Sigma_2 (P^{\pi_1}_{\mathcal{S}\times
\mathcal{A}} - P^{\pi_2}_{\mathcal{S}\times\mathcal{A}})\bigr)$. -/
lemma weightedBellmanMatrix_sub_weightedBellmanMatrix [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (σ₁ σ₂ : S × A → ℝ) (α : ℝ) (π₁ π₂ : S → PMF A) :
    weightedBellmanMatrix M σ₁ α π₁ - weightedBellmanMatrix M σ₂ α π₂ =
      α • ((Matrix.diagonal (σ₂ - σ₁)) * (1 - M.γ • stateActionTransitionMatrix M π₁) +
        Matrix.diagonal σ₂ *
          (M.γ • (stateActionTransitionMatrix M π₁ - stateActionTransitionMatrix M π₂))) := by
  ext sa₁ sa₂
  simp only [weightedBellmanMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.diagonal_mul, Matrix.one_apply, Pi.sub_apply, smul_eq_mul]
  ring

lemma matInfNorm_diagonal_le [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (d : S × A → ℝ) :
    matInfNorm (Matrix.diagonal d) ≤ ‖d‖ := by
  rw [matInfNorm_le_iff]
  intro sa
  rw [Finset.sum_eq_single sa]
  · simp only [Matrix.diagonal_apply_eq]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm d sa
  · intro sa' _ hne
    simp [Matrix.diagonal_apply_ne _ hne.symm]
  · intro hmem
    exact absurd (Finset.mem_univ sa) hmem

lemma matInfNorm_one_sub_gamma_mul_transition_le [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A] (M : FiniteMDP S A) (π : S → PMF A) :
    matInfNorm (1 - M.γ • stateActionTransitionMatrix M π) ≤ 1 + M.γ := by
  calc matInfNorm (1 - M.γ • stateActionTransitionMatrix M π)
      ≤ matInfNorm (1 : Matrix (S × A) (S × A) ℝ) +
          matInfNorm (M.γ • stateActionTransitionMatrix M π) := matInfNorm_sub_le _ _
    _ = 1 + |M.γ| * matInfNorm (stateActionTransitionMatrix M π) := by
        rw [matInfNorm_one, matInfNorm_smul]
    _ = 1 + M.γ := by
        rw [abs_of_nonneg M.gamma_nonneg,
          matInfNorm_of_isStochasticMatrix (isStochasticMatrix_stateActionTransitionMatrix M π),
          mul_one]

section ExpectedAndApproxBellman

variable [Nonempty S] [DecidableEq S]

/-- **Expected TD-PMD weighted Bellman property**
(`\label{pro:Expected-TD-AC-PMD:sigma-bellman-property}` part (a)):
$\mathcal{F}^\pi_{\pi_b, \alpha} Q^\pi = Q^\pi$. -/
theorem expectedWeightedBellmanOp_policyQ (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : (stateTransitionMatrix M πb).IsPrimitive) (α : ℝ) (π : S → PMF A) :
    weightedBellmanOp M (behaviorStateActionDist M πb hErg) α π (policyQ M π) =
      policyQ M π :=
  weightedBellmanOp_policyQ M (behaviorStateActionDist M πb hErg) α π

/-- **Expected TD-PMD weighted Bellman contraction**
(`\label{pro:Expected-TD-AC-PMD:sigma-bellman-property}` part (b)):
$\|\mathcal{F}^\pi_{\pi_b, \alpha} Q - \mathcal{F}^\pi_{\pi_b, \alpha} Q'\|_\infty \le
(1 - \alpha(1 - \gamma)\tilde{\sigma}_b) \|Q - Q'\|_\infty$. -/
theorem norm_expectedWeightedBellmanOp_sub_le [Nonempty A] (M : FiniteMDP S A) {πb : S → PMF A}
    (hExp : HasBehaviorExploration πb) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (π : S → PMF A) (Q₁ Q₂ : S × A → ℝ) :
    ‖weightedBellmanOp M (behaviorStateActionDist M πb hErg) α π Q₁ -
        weightedBellmanOp M (behaviorStateActionDist M πb hErg) α π Q₂‖ ≤
      (1 - α * (1 - M.γ) * minBehaviorSAProb M πb hErg) * ‖Q₁ - Q₂‖ :=
  norm_weightedBellmanOp_sub_le M hα0 hα1 (minBehaviorSAProb_pos M hExp hErg).le
    (minBehaviorSAProb_le M πb hErg) (behaviorStateActionDist_le_one M πb hErg) π Q₁ Q₂

/-- Matrix $\ell_\infty$-contraction bound for Expected TD-PMD:
$\|A^\pi\|_\infty \le 1 - \alpha(1 - \gamma)\tilde{\sigma}_b$. -/
theorem matInfNorm_expectedWeightedBellmanMatrix_le [Nonempty A] [DecidableEq A] (M : FiniteMDP S A)
    {πb : S → PMF A} (hExp : HasBehaviorExploration πb)
    (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (π : S → PMF A) :
    matInfNorm (weightedBellmanMatrix M (behaviorStateActionDist M πb hErg) α π) ≤
      1 - α * (1 - M.γ) * minBehaviorSAProb M πb hErg :=
  matInfNorm_weightedBellmanMatrix_le M hα0 hα1 (minBehaviorSAProb_pos M hExp hErg).le
    (minBehaviorSAProb_le M πb hErg) (behaviorStateActionDist_le_one M πb hErg) π

/-- **Approximate TD-PMD weighted Bellman property**
(`\label{pro:Approximated-TD-AC-PMD:sigma-bellman-property}` part (a)):
$\mathcal{F}^\pi_{\pi_b \circ \pi, \alpha} Q^\pi = Q^\pi$. -/
theorem approxWeightedBellmanOp_policyQ (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (α : ℝ) (π : S → PMF A) :
    weightedBellmanOp M (compStateActionDist M πb hErg π) α π (policyQ M π) =
      policyQ M π :=
  weightedBellmanOp_policyQ M (compStateActionDist M πb hErg π) α π

/-- **Approximate TD-PMD weighted Bellman contraction**
(`\label{pro:Approximated-TD-AC-PMD:sigma-bellman-property}` part (b)):
$\|\mathcal{F}^\pi_{\pi_b \circ \pi, \alpha} Q - \mathcal{F}^\pi_{\pi_b \circ \pi, \alpha}
Q'\|_\infty \le (1 - \alpha(1 - \gamma)\tilde{\sigma}) \|Q - Q'\|_\infty$. -/
theorem norm_approxWeightedBellmanOp_sub_le [Nonempty A] (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    {α σ_min : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hσ_nn : 0 ≤ σ_min)
    (π : S → PMF A) (hσ_ge : ∀ sa, σ_min ≤ compStateActionDist M πb hErg π sa)
    (Q₁ Q₂ : S × A → ℝ) :
    ‖weightedBellmanOp M (compStateActionDist M πb hErg π) α π Q₁ -
        weightedBellmanOp M (compStateActionDist M πb hErg π) α π Q₂‖ ≤
      (1 - α * (1 - M.γ) * σ_min) * ‖Q₁ - Q₂‖ :=
  norm_weightedBellmanOp_sub_le M hα0 hα1 hσ_nn hσ_ge
    (compStateActionDist_le_one M πb hErg π) π Q₁ Q₂

/-- Matrix $\ell_\infty$-contraction bound for Approximate TD-PMD (`\label{eq:Api-bound}` analog):
$\|A^{\pi_b \circ \pi}\|_\infty \le 1 - \alpha(1 - \gamma)\tilde{\sigma}$. -/
theorem matInfNorm_approxWeightedBellmanMatrix_le [Nonempty A] [DecidableEq A] (M : FiniteMDP S A)
    (πb : S → PMF A) (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    {α σ_min : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hσ_nn : 0 ≤ σ_min)
    (π : S → PMF A) (hσ_ge : ∀ sa, σ_min ≤ compStateActionDist M πb hErg π sa) :
    matInfNorm (weightedBellmanMatrix M (compStateActionDist M πb hErg π) α π) ≤
      1 - α * (1 - M.γ) * σ_min :=
  matInfNorm_weightedBellmanMatrix_le M hα0 hα1 hσ_nn hσ_ge
    (compStateActionDist_le_one M πb hErg π) π

end ExpectedAndApproxBellman

end WeightedBellman

/-! ### 3. State-Slice Index Matrices $E_s, J_s$ and Algebraic Sum Bounds -/

section SliceMatricesAndSeries

variable {S A : Type*} [Fintype S] [Fintype A]

/-- State-slice projection matrix $E_s \in \mathbb{R}^{|\mathcal{A}| \times |\mathcal{S}|
|\mathcal{A}|}$: $(E_s Q)(a) = Q(s, a)$. -/
def stateSliceProjMat [DecidableEq S] [DecidableEq A] (s : S) : Matrix A (S × A) ℝ :=
  Matrix.of fun a sa ↦ if sa = (s, a) then 1 else 0

/-- State-slice idempotent projection matrix $J_s = E_s^\top E_s \in \mathbb{R}^{|\mathcal{S}|
|\mathcal{A}| \times |\mathcal{S}||\mathcal{A}|}$. -/
def stateSliceIdemMat [DecidableEq S] [DecidableEq A] (s : S) : Matrix (S × A) (S × A) ℝ :=
  (stateSliceProjMat s)ᵀ * stateSliceProjMat s

lemma stateSliceProjMat_mulVec [DecidableEq S] [DecidableEq A] (s : S) (v : S × A → ℝ) (a : A) :
    (stateSliceProjMat s *ᵥ v) a = v (s, a) := by
  simp only [Matrix.mulVec, dotProduct, stateSliceProjMat, Matrix.of_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single (s, a)]
  · simp
  · intro sa _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ (s, a)) hmem

lemma stateSliceIdemMat_mulVec [DecidableEq S] [DecidableEq A] (s : S) (v : S × A → ℝ)
    (sa : S × A) :
    (stateSliceIdemMat s *ᵥ v) sa = if sa.1 = s then v sa else 0 := by
  rw [stateSliceIdemMat, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single sa.2]
  · rw [stateSliceProjMat_mulVec]
    simp only [stateSliceProjMat, Matrix.of_apply, Prod.ext_iff, and_true]
    by_cases hs : sa.1 = s
    · simp only [hs, ↓reduceIte, mul_one]
      exact congrArg v (Prod.ext hs.symm rfl)
    · simp only [hs, ↓reduceIte, mul_zero]
  · intro a _ ha
    simp [stateSliceProjMat, Matrix.of_apply, Prod.ext_iff, ha.symm]
  · intro hmem; exact absurd (Finset.mem_univ sa.2) hmem

lemma dotProduct_stateSliceIdemMat_mulVec [DecidableEq S] [DecidableEq A] (s : S)
    (u v : S × A → ℝ) :
    dotProduct (stateSliceIdemMat s *ᵥ u) v = ∑ a : A, u (s, a) * v (s, a) := by
  simp only [dotProduct, stateSliceIdemMat_mulVec, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · simp
  · intro s' _ hs'; simp [hs']
  · intro hmem; exact absurd (Finset.mem_univ s) hmem

lemma vecL1Norm_stateSliceIdemMat_mulVec_sub_le_two [DecidableEq S] [DecidableEq A]
    (s : S) (π₁ π₂ : S → PMF A) :
    vecL1Norm (stateSliceIdemMat s *ᵥ (policyProb π₁ - policyProb π₂)) ≤ 2 := by
  rw [vecL1Norm_def, Fintype.sum_prod_type]
  have hrow : ∀ s' : S, s' ≠ s →
      ∑ a : A, |(stateSliceIdemMat s *ᵥ (policyProb π₁ - policyProb π₂)) (s', a)| = 0 := by
    intro s' hs'
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp [stateSliceIdemMat_mulVec, hs']
  rw [Finset.sum_eq_single s (fun s' _ hs' ↦ hrow s' hs') (fun h ↦ absurd (Finset.mem_univ s) h)]
  calc ∑ a : A, |(stateSliceIdemMat s *ᵥ (policyProb π₁ - policyProb π₂)) (s, a)|
      = ∑ a : A, |policyProb π₁ (s, a) - policyProb π₂ (s, a)| := by
        refine sum_congr rfl fun a _ ↦ ?_
        simp [stateSliceIdemMat_mulVec]
    _ ≤ ∑ a : A, (policyProb π₁ (s, a) + policyProb π₂ (s, a)) := by
        refine sum_le_sum fun a _ ↦ ?_
        exact (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg (policyProb_nonneg π₁ _), abs_of_nonneg (policyProb_nonneg π₂ _)])
    _ = 2 := by
        rw [sum_add_distrib, sum_policyProb, sum_policyProb]
        norm_num

lemma vecL1Norm_stateSliceIdemMat_mulVec_sub_le_card_mul_norm [DecidableEq S] [DecidableEq A]
    (s : S) (π₁ π₂ : S → PMF A) :
    vecL1Norm (stateSliceIdemMat s *ᵥ (policyProb π₁ - policyProb π₂)) ≤
      (Fintype.card A : ℝ) * ‖policyProb π₁ - policyProb π₂‖ := by
  rw [vecL1Norm_def, Fintype.sum_prod_type]
  have hrow : ∀ s' : S, s' ≠ s →
      ∑ a : A, |(stateSliceIdemMat s *ᵥ (policyProb π₁ - policyProb π₂)) (s', a)| = 0 := by
    intro s' hs'
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp [stateSliceIdemMat_mulVec, hs']
  rw [Finset.sum_eq_single s (fun s' _ hs' ↦ hrow s' hs') (fun h ↦ absurd (Finset.mem_univ s) h)]
  calc ∑ a : A, |(stateSliceIdemMat s *ᵥ (policyProb π₁ - policyProb π₂)) (s, a)|
      = ∑ a : A, |policyProb π₁ (s, a) - policyProb π₂ (s, a)| := by
        refine sum_congr rfl fun a _ ↦ ?_
        simp [stateSliceIdemMat_mulVec]
    _ ≤ ∑ _a : A, ‖policyProb π₁ - policyProb π₂‖ :=
        sum_le_sum fun a _ ↦ by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (policyProb π₁ - policyProb π₂) (s, a)
    _ = (Fintype.card A : ℝ) * ‖policyProb π₁ - policyProb π₂‖ := by
        simp [sum_const, nsmul_eq_mul]

/-- Geometric sum bound $\sum_{j=0}^{n-1} q^j \le (1 - q)^{-1}$ for $q \in [0, 1)$. -/
lemma sum_range_pow_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, q ^ j ≤ (1 - q)⁻¹ := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [geom_sum_eq hq1.ne]
  have hrew : (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) := by
    field_simp [h1q.ne', sub_ne_zero.mpr hq1.ne]
    ring
  rw [hrew, div_le_iff₀ h1q, inv_mul_cancel₀ h1q.ne']
  linarith [pow_nonneg hq0 n]

/-- Weighted geometric sum bound $\sum_{j=0}^{n-1} (j + 1) q^j \le (1 - q)^{-2}$ for $q \in
[0, 1)$ (`manuscript.tex` line 943). -/
lemma sum_range_succ_mul_pow_le_inv_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * q ^ j ≤ (1 - q)⁻¹ ^ 2 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hid : (1 - q) ^ 2 * ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * q ^ j =
      1 - ((n : ℝ) + 1) * q ^ n + (n : ℝ) * q ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      rw [pow_succ']
      ring
  have hle1 : 1 - ((n : ℝ) + 1) * q ^ n + (n : ℝ) * q ^ (n + 1) ≤ 1 := by
    have hdiff : ((n : ℝ) + 1) * q ^ n - (n : ℝ) * q ^ (n + 1) =
        q ^ n + (n : ℝ) * q ^ n * (1 - q) := by
      rw [pow_succ']
      ring
    have hnn : 0 ≤ q ^ n + (n : ℝ) * q ^ n * (1 - q) :=
      add_nonneg (pow_nonneg hq0 n)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hq0 n)) h1q.le)
    linarith
  have hmul_le : (1 - q) ^ 2 * ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * q ^ j ≤ 1 :=
    hid.le.trans hle1
  have hdiv := (le_div_iff₀' (sq_pos_of_pos h1q)).mpr hmul_le
  rwa [one_div, ← inv_pow] at hdiv

/-- Matrix-power perturbation bound: if $\|A\|_\infty \le q$ and $\|B\|_\infty \le q$ with
$0 \le q$, then $\|A^m - B^m\|_\infty \le m \, q^{m - 1} \|A - B\|_\infty$ for all $m \ge 1$. -/
lemma matInfNorm_pow_sub_pow_le {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    {A B : Matrix I I ℝ} {q : ℝ} (hq : 0 ≤ q) (hA : matInfNorm A ≤ q) (hB : matInfNorm B ≤ q) :
    ∀ m : ℕ, 1 ≤ m → matInfNorm (A ^ m - B ^ m) ≤ (m : ℝ) * q ^ (m - 1) * matInfNorm (A - B) := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp
    · have hk1 : 1 ≤ k + 1 := Nat.succ_pos _
      have ihk := ih hk1
      have hsplit : A ^ (k + 2) - B ^ (k + 2) =
          A * (A ^ (k + 1) - B ^ (k + 1)) + (A - B) * B ^ (k + 1) := by
        rw [pow_succ' A (k + 1), pow_succ' B (k + 1), mul_sub, sub_mul]
        abel
      have hBpow : matInfNorm (B ^ (k + 1)) ≤ q ^ (k + 1) :=
        (matInfNorm_pow_le B (k + 1)).trans (pow_le_pow_left₀ (matInfNorm_nonneg B) hB _)
      calc matInfNorm (A ^ (k + 2) - B ^ (k + 2))
          ≤ matInfNorm (A * (A ^ (k + 1) - B ^ (k + 1))) +
              matInfNorm ((A - B) * B ^ (k + 1)) := by
            rw [hsplit]; exact matInfNorm_add_le _ _
        _ ≤ matInfNorm A * matInfNorm (A ^ (k + 1) - B ^ (k + 1)) +
              matInfNorm (A - B) * matInfNorm (B ^ (k + 1)) :=
            add_le_add (matInfNorm_mul_le _ _) (matInfNorm_mul_le _ _)
        _ ≤ q * (((k + 1 : ℕ) : ℝ) * q ^ ((k + 1) - 1) * matInfNorm (A - B)) +
              matInfNorm (A - B) * q ^ (k + 1) :=
            add_le_add
              (mul_le_mul hA ihk (matInfNorm_nonneg _) hq)
              (mul_le_mul_of_nonneg_left hBpow (matInfNorm_nonneg _))
        _ = ((k + 2 : ℕ) : ℝ) * q ^ ((k + 2) - 1) * matInfNorm (A - B) := by
            have hsub1 : (k + 1) - 1 = k := rfl
            have hsub2 : (k + 2) - 1 = k + 1 := rfl
            rw [hsub1, hsub2, pow_succ']
            push_cast
            ring

/-- Reflected finite geometric sum bound $\sum_{j : \mathrm{Fin}\, k} q^{k - 1 - j} \le d^{-1}$
when $q \in [0, 1)$ and $1 - q = d$. -/
lemma sum_fin_pow_reflect_le {k : ℕ} {q d : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hd : 1 - q = d) :
    ∑ j : Fin k, q ^ (k - 1 - j.1) ≤ d⁻¹ := by
  have hsum_eq : ∑ j : Fin k, q ^ (k - 1 - j.1) = ∑ i ∈ Finset.range k, q ^ i := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ q ^ (k - 1 - j))]
    exact Finset.sum_range_reflect (fun i ↦ q ^ i) k
  rw [hsum_eq, ← hd]
  exact sum_range_pow_le_inv_one_sub hq0 hq1 k

/-- Reflected arithmetico-geometric sum bound
$\sum_{j : \mathrm{Fin}\, k} ((k - 1 - j) + 1) q^{k - 1 - j} \le d^{-2}$
when $q \in [0, 1)$ and $1 - q = d$. -/
lemma sum_fin_succ_mul_pow_reflect_le {k : ℕ} {q d : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hd : 1 - q = d) :
    ∑ j : Fin k, ((↑(k - 1 - j.1) + 1 : ℝ) * q ^ (k - 1 - j.1)) ≤ d⁻¹ ^ 2 := by
  have hsum_eq : ∑ j : Fin k, ((↑(k - 1 - j.1) + 1 : ℝ) * q ^ (k - 1 - j.1)) =
      ∑ i ∈ Finset.range k, ((i : ℝ) + 1) * q ^ i := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ((↑(k - 1 - j) + 1 : ℝ) * q ^ (k - 1 - j)))]
    exact Finset.sum_range_reflect (fun i ↦ ((i : ℝ) + 1) * q ^ i) k
  rw [hsum_eq, ← hd]
  exact sum_range_succ_mul_pow_le_inv_sq hq0 hq1 k

end SliceMatricesAndSeries

end Papers.arxiv_2512_24056
