module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhairya Kantawala, "Epsilon-Optimal
   Policies for Average-Cost Separable MDPs with Perturbations", arXiv:2510.23335 (v1),
   https://arxiv.org/abs/2510.23335v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.AverageOptimality
public import PaperLib.Probability.Control.BellmanDuality
public import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost
public import PaperLib.Probability.MarkovChain.Unichain

/-!
# Finite Average-Reward Separable MDPs and Exact Constant-Policy Optimality

This module formalizes the finite-state infinite-horizon average-reward Markov decision process
(MDP) framework, path-space Cesàro ergodic theory, separable transition and reward structures, and
the closed-form optimal constant policy and bias function for totally separable MDPs from
arXiv:2510.23335v1, proved under standard Lean axioms.

## Mathematical overview

1. **Finite average-reward MDP model and path-law ergodicity**:
   Over finite state and action spaces `S` and `A`, transition kernels `P : S → A → S → ℝ`, and
   stage rewards `r : S → A → ℝ`, each deterministic stationary policy `d : S → A` induces a
   transition matrix `policyTransitionMatrix P d` and stage-reward vector `policyStageReward r d`.
   Under unichain ergodicity, `detPolicyAverageReward r hPd` equals the stationary expectation
   `hPd.stationary ⬝ᵥ policyStageReward r d` and is the state-independent Cesàro limit both in
   matrix-power form and as the Bochner expectation of cumulative trajectory rewards on `ℕ → S`
   (`TauCeti.Probability.markovChainLaw`).
2. **Optimal average reward, Bellman residual, and policy Poisson equations**:
   Bridging reward maximization to cost minimization (`-r`), `optimalAverageReward hU r` maximizes
   average reward over all deterministic stationary rules, randomized stationary policies, and
   (`Filter.limsup`) nonstationary Markov strategies. We define `bellmanResidual` and
   `IsRewardPolicyPoisson`, establishing gain uniqueness and bias uniqueness modulo constants.
3. **Totally separable MDPs and constant optimal policy**:
   For `separableReward r_S r_A (s, a) = r_S s + r_A a` and `separableKernel P_A (s, a, s') =
   P_A a s'`, each action induces a rank-one stochastic matrix `separableActionMatrix P_A a` with
   unique stationary distribution `P_A a`. Irreducibility of `separableActionMatrix P_A a` holds iff
   `∀ s', 0 < P_A a s'`, implying primitivity, irreducibility, and unichainness under every
   stationary policy. Decoupling the Bellman maximum yields the constant optimal policy
   `separableOptimalPolicy`, optimal gain `separableOptimalGain`, and centered bias
   `separableOptimalBias` with `bellmanResidual = 0`.
4. **Non-vacuity benchmark and sharpness witness**:
   A `Fin 3 × Fin 2` benchmark with distinct non-uniform strictly positive action distributions
   verifies non-myopic optimal action selection (`a* = 1`, `g* = 7 / 2`), and a `Fin 2 × Fin 2`
   witness shows that dropping actionwise irreducibility breaks MDP unichainness.

## Main declarations

* `Papers.arxiv_2510_23335.policyTransitionMatrix`, `Papers.arxiv_2510_23335.policyStageReward`,
  `Papers.arxiv_2510_23335.policyAverageReward`,
  `Papers.arxiv_2510_23335.detPolicyAverageReward`
* `Papers.arxiv_2510_23335.tendsto_cesaro_pow_detPolicyAverageReward`,
  `Papers.arxiv_2510_23335.integrable_sum_stageReward_markovChainLaw`,
  `Papers.arxiv_2510_23335.tendsto_cesaro_integral_markovChainLaw_detPolicyAverageReward`
* `Papers.arxiv_2510_23335.optimalAverageReward`, `Papers.arxiv_2510_23335.bellmanResidual`,
  `Papers.arxiv_2510_23335.optimalAverageReward_eq_sup'_deterministic`,
  `Papers.arxiv_2510_23335.limsup_mdpStrategy_le_optimalAverageReward`,
  `Papers.arxiv_2510_23335.IsRewardPolicyPoisson`
* `Papers.arxiv_2510_23335.separableReward`, `Papers.arxiv_2510_23335.separableKernel`,
  `Papers.arxiv_2510_23335.separableActionMatrix`,
  `Papers.arxiv_2510_23335.isUnichain_separableActionMatrix`,
  `Papers.arxiv_2510_23335.isIrreducible_separableActionMatrix_iff`,
  `Papers.arxiv_2510_23335.isIrreducible_policyTransitionMatrix_separableKernel`,
  `Papers.arxiv_2510_23335.isUnichainMDP_separableKernel`
* `Papers.arxiv_2510_23335.separableActionObjective`,
  `Papers.arxiv_2510_23335.separableOptimalAction`,
  `Papers.arxiv_2510_23335.separableOptimalPolicy`,
  `Papers.arxiv_2510_23335.separableOptimalGain`,
  `Papers.arxiv_2510_23335.separableOptimalBias`,
  `Papers.arxiv_2510_23335.separable_bellman_max_decomp`,
  `Papers.arxiv_2510_23335.detPolicyAverageReward_const_separable`,
  `Papers.arxiv_2510_23335.totallySeparable_optimal_policy`,
  `Papers.arxiv_2510_23335.totallySeparable_optimal_of_isMaxOn`,
  `Papers.arxiv_2510_23335.totallySeparable_optimal_of_stationary`

## Source correspondence

* `template.tex` (`arXiv:2510.23335v1`):
  * Section 1 (Eq. (1), Eq. (2)) & Section 2 (Model Setup and Notation, Eq. (3)):
    `policyTransitionMatrix`, `policyStageReward`, `policyAverageReward`, `detPolicyAverageReward`,
    `tendsto_cesaro_pow_detPolicyAverageReward`, `integrable_sum_stageReward_markovChainLaw`,
    `tendsto_cesaro_integral_markovChainLaw_detPolicyAverageReward`, `optimalAverageReward`,
    `bellmanResidual`, `IsRewardPolicyPoisson`.
  * Section 2.1 (Eq. (4) at `ε = 0`) & Section 2.2 (Assumptions 1–3):
    `separableReward`, `separableKernel`, `separableActionMatrix`,
    `isMDPTransitionKernel_separableKernel`, `isUnichain_separableActionMatrix`,
    `stationary_separableActionMatrix_eq`, `isIrreducible_separableActionMatrix_iff`,
    `isIrreducible_policyTransitionMatrix_separableKernel`, `isUnichainMDP_separableKernel`.
  * Section 3 (Baseline: Totally Separable MDP, Theorem 1 and Proof Steps 1–7):
    `separableActionObjective`, `separableOptimalAction`, `separableOptimalPolicy`,
    `separableOptimalGain`, `separableOptimalBias`, `separable_bellman_max_decomp` (Steps 1–3),
    `detPolicyAverageReward_const_separable` (Step 4), `sup'_detPolicyAverageReward_const_separable`
    (Step 5), `stationary_dotProduct_poisson_rhs_separable_eq_zero`,
    `isRewardPolicyPoisson_separableOptimal`, `eq_add_const_of_isRewardPolicyPoisson_separable`
    (Step 6), `totallySeparable_optimal_policy`, `totallySeparable_optimal_of_isMaxOn`,
    `totallySeparable_optimal_of_stationary` (Step 7 and Theorem 1).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_23335

open Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators Matrix NNReal ENNReal Topology

/-! ### 1. Finite Average-Reward MDP Model and Path-Law Cesàro Ergodicity -/

section AverageRewardMDP

variable {S A : Type*}

/-- State transition matrix $P_d(s, s') = P(s, d(s), s')$ induced by a deterministic stationary
decision rule $d : S \to A$ in an MDP with transition kernel $P : S \to A \to S \to \mathbb{R}$. -/
noncomputable def policyTransitionMatrix [Fintype A] (P : S → A → S → ℝ) (d : S → A) :
    Matrix S S ℝ :=
  ProbabilityTheory.mdpPolicyTransitionMatrix P (ProbabilityTheory.deterministicPolicyMatrix d)

/-- Definitional formula for `policyTransitionMatrix`. -/
lemma policyTransitionMatrix_def [Fintype A] (P : S → A → S → ℝ) (d : S → A) :
    policyTransitionMatrix P d =
      ProbabilityTheory.mdpPolicyTransitionMatrix P
        (ProbabilityTheory.deterministicPolicyMatrix d) := rfl

/-- Entrywise evaluation $P_d(s, s') = P(s, d(s), s')$ of `policyTransitionMatrix`. -/
@[simp, grind =]
lemma policyTransitionMatrix_apply [Fintype A] (P : S → A → S → ℝ) (d : S → A) (s s' : S) :
    policyTransitionMatrix P d s s' = P s (d s) s' :=
  ProbabilityTheory.mdpPolicyTransitionMatrix_deterministicPolicyMatrix P d s s'

/-- Explicit `Matrix.of` representation of `policyTransitionMatrix`. -/
lemma policyTransitionMatrix_eq_of [Fintype A] (P : S → A → S → ℝ) (d : S → A) :
    policyTransitionMatrix P d = Matrix.of fun s s' ↦ P s (d s) s' :=
  ProbabilityTheory.mdpPolicyTransitionMatrix_deterministicPolicyMatrix_eq P d

/-- For any MDP transition kernel $P$ and deterministic rule $d$, `policyTransitionMatrix P d` is
row-stochastic. -/
theorem isStochasticMatrix_policyTransitionMatrix [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    (hP : ProbabilityTheory.IsMDPTransitionKernel P) (d : S → A) :
    ProbabilityTheory.IsStochasticMatrix (policyTransitionMatrix P d) :=
  ProbabilityTheory.isStochasticMatrix_mdpPolicyTransitionMatrix hP
    (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix d)

/-- One-stage reward vector $r_d(s) = r(s, d(s))$ under a deterministic stationary policy
$d : S \to A$. -/
def policyStageReward (r : S → A → ℝ) (d : S → A) : S → ℝ := fun s ↦ r s (d s)

/-- Definitional formula for `policyStageReward`. -/
lemma policyStageReward_def (r : S → A → ℝ) (d : S → A) :
    policyStageReward r d = fun s ↦ r s (d s) := rfl

/-- Pointwise evaluation of `policyStageReward` at state $s$. -/
@[simp, grind =]
lemma policyStageReward_apply (r : S → A → ℝ) (d : S → A) (s : S) :
    policyStageReward r d s = r s (d s) := rfl

/-- Bridge identifying `policyStageReward r d` with `ProbabilityTheory.mdpPolicyCost` evaluated on
`deterministicPolicyMatrix d`. -/
theorem policyStageReward_eq_mdpPolicyCost [Fintype A] (r : S → A → ℝ) (d : S → A) :
    policyStageReward r d =
      ProbabilityTheory.mdpPolicyCost r (ProbabilityTheory.deterministicPolicyMatrix d) :=
  funext fun s ↦ (ProbabilityTheory.mdpPolicyCost_deterministicPolicyMatrix r d s).symm

private lemma mdpPolicyCost_neg [Fintype A] (r : S → A → ℝ) (π : Matrix S A ℝ) :
    ProbabilityTheory.mdpPolicyCost (-r) π = -ProbabilityTheory.mdpPolicyCost r π := by
  ext s; simp [ProbabilityTheory.mdpPolicyCost_apply, neg_mul, Finset.sum_neg_distrib]

end AverageRewardMDP

section ErgodicityAndPathLaw

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Long-run average reward $g_\pi = \sum_{s \in S} \pi_{\mathrm{stat}}(s)\,r_\pi(s)$ of a
stationary policy $\pi$ inducing a unichain transition matrix. -/
noncomputable def policyAverageReward {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (ProbabilityTheory.mdpPolicyTransitionMatrix P π).IsUnichain) : ℝ :=
  ProbabilityTheory.policyAverageCost r hPπ

/-- Definitional formula for `policyAverageReward`. -/
lemma policyAverageReward_def {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (ProbabilityTheory.mdpPolicyTransitionMatrix P π).IsUnichain) :
    policyAverageReward r hPπ = ProbabilityTheory.policyAverageCost r hPπ := rfl

/-- Dot-product representation $g_\pi = \pi_{\mathrm{stat}} \cdot r_\pi$ of
`policyAverageReward`. -/
lemma policyAverageReward_eq_dotProduct {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (ProbabilityTheory.mdpPolicyTransitionMatrix P π).IsUnichain) :
    policyAverageReward r hPπ = hPπ.stationary ⬝ᵥ ProbabilityTheory.mdpPolicyCost r π := rfl

/-- Duality bridge $g_\pi(r) = -J_\pi(-r)$ relating `policyAverageReward` to
`ProbabilityTheory.policyAverageCost` of the negated stage reward $-r$. -/
theorem policyAverageReward_eq_neg_policyAverageCost_neg {P : S → A → S → ℝ} (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (ProbabilityTheory.mdpPolicyTransitionMatrix P π).IsUnichain) :
    policyAverageReward r hPπ = -ProbabilityTheory.policyAverageCost (-r) hPπ := by
  rw [policyAverageReward_eq_dotProduct, ProbabilityTheory.policyAverageCost_eq_dotProduct,
    ProbabilityTheory.policyStationary_def, mdpPolicyCost_neg, dotProduct_neg, neg_neg]

/-- Long-run average reward $g_d = \sum_{s \in S} \pi_d(s)\,r(s, d(s))$ of a deterministic
stationary decision rule $d : S \to A$ inducing a unichain transition matrix. -/
noncomputable def detPolicyAverageReward {P : S → A → S → ℝ} (r : S → A → ℝ) {d : S → A}
    (hPd : (policyTransitionMatrix P d).IsUnichain) : ℝ :=
  policyAverageReward r hPd

/-- Definitional formula for `detPolicyAverageReward`. -/
lemma detPolicyAverageReward_def {P : S → A → S → ℝ} (r : S → A → ℝ) {d : S → A}
    (hPd : (policyTransitionMatrix P d).IsUnichain) :
    detPolicyAverageReward r hPd = policyAverageReward r hPd := rfl

/-- Stationary dot-product representation $g_d = \pi_d^\top r_d$ of `detPolicyAverageReward`. -/
theorem detPolicyAverageReward_eq_dotProduct {P : S → A → S → ℝ} (r : S → A → ℝ) {d : S → A}
    (hPd : (policyTransitionMatrix P d).IsUnichain) :
    detPolicyAverageReward r hPd = hPd.stationary ⬝ᵥ policyStageReward r d := by
  rw [policyStageReward_eq_mdpPolicyCost r d]; rfl

/-- Explicit finite-sum formula for `detPolicyAverageReward`. -/
theorem detPolicyAverageReward_eq_sum {P : S → A → S → ℝ} (r : S → A → ℝ) {d : S → A}
    (hPd : (policyTransitionMatrix P d).IsUnichain) :
    detPolicyAverageReward r hPd = ∑ s : S, hPd.stationary s * r s (d s) :=
  detPolicyAverageReward_eq_dotProduct r hPd

/-- Duality bridge $g_d(r) = -J_d(-r)$ for deterministic policies. -/
theorem detPolicyAverageReward_eq_neg_policyAverageCost_neg {P : S → A → S → ℝ} (r : S → A → ℝ)
    {d : S → A} (hPd : (policyTransitionMatrix P d).IsUnichain) :
    detPolicyAverageReward r hPd = -ProbabilityTheory.policyAverageCost (-r) hPd :=
  policyAverageReward_eq_neg_policyAverageCost_neg r hPd

/-- State-independent matrix-power Cesàro ergodic theorem for unichain deterministic policies:
for every initial state $s_0 \in S$,
$\frac{1}{T} \sum_{t=0}^{T-1} (P_d^t r_d)(s_0) \to g_d$ as $T \to \infty$. -/
theorem tendsto_cesaro_pow_detPolicyAverageReward {P : S → A → S → ℝ} (r : S → A → ℝ)
    {d : S → A} (hPd : (policyTransitionMatrix P d).IsUnichain) (s₀ : S) :
    Filter.Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, (((policyTransitionMatrix P d) ^ t) *ᵥ policyStageReward r d) s₀)
      Filter.atTop (nhds (detPolicyAverageReward r hPd)) := by
  refine (ProbabilityTheory.tendsto_cesaro_pow_mulVec_policyAverageCost r hPd s₀).congr fun T ↦ ?_
  rw [← policyStageReward_eq_mdpPolicyCost r d]; rfl

/-- State-independent matrix-power Cesàro ergodic theorem for unichain randomized policies. -/
theorem tendsto_cesaro_pow_policyAverageReward {P : S → A → S → ℝ} (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (ProbabilityTheory.mdpPolicyTransitionMatrix P π).IsUnichain)
    (s₀ : S) :
    Filter.Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T,
        (((ProbabilityTheory.mdpPolicyTransitionMatrix P π) ^ t) *ᵥ
          ProbabilityTheory.mdpPolicyCost r π) s₀)
      Filter.atTop (nhds (policyAverageReward r hPπ)) :=
  ProbabilityTheory.tendsto_cesaro_pow_mulVec_policyAverageCost r hPπ s₀

/-- Integrability of the single-step stage reward $\omega \mapsto r(\omega(t), d(\omega(t)))$
under the canonical Markov-chain path law `markovChainLaw` on `ℕ → S`. -/
theorem integrable_stageReward_markovChainLaw [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : S → A → S → ℝ} (r : S → A → ℝ) {d : S → A}
    (hPd : (policyTransitionMatrix P d).IsUnichain) (ν : MeasureTheory.Measure S)
    [MeasureTheory.IsProbabilityMeasure ν] (t : ℕ) :
    MeasureTheory.Integrable (fun ω : ℕ → S ↦ r (ω t) (d (ω t)))
      (TauCeti.Probability.markovChainLaw ν
        (Matrix.rowStochastic.toKernel hPd.isStochasticMatrix.toRowStochastic)) := by
  let g : S → ℝ := policyStageReward r d
  have hmeas : Measurable fun ω : ℕ → S ↦ g (ω t) :=
    (Measurable.of_discrete (f := g)).comp (measurable_pi_apply t)
  refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable (∑ s : S, |g s|)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun s : S ↦ |g s|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ (ω t))

/-- Integrability of the finite-horizon cumulative stage reward
$\omega \mapsto \sum_{t=0}^{T-1} r(\omega(t), d(\omega(t)))$ under the canonical Markov-chain
path law on `ℕ → S`, guarding Bochner expectations against totalization. -/
theorem integrable_sum_stageReward_markovChainLaw [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : S → A → S → ℝ} (r : S → A → ℝ) {d : S → A}
    (hPd : (policyTransitionMatrix P d).IsUnichain) (ν : MeasureTheory.Measure S)
    [MeasureTheory.IsProbabilityMeasure ν] (T : ℕ) :
    MeasureTheory.Integrable (fun ω : ℕ → S ↦ ∑ t ∈ Finset.range T, r (ω t) (d (ω t)))
      (TauCeti.Probability.markovChainLaw ν
        (Matrix.rowStochastic.toKernel hPd.isStochasticMatrix.toRowStochastic)) :=
  MeasureTheory.integrable_finsetSum (Finset.range T) fun t _ ↦
    integrable_stageReward_markovChainLaw r hPd ν t

private lemma integral_stageReward_markovChainLaw_eq [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {P : S → A → S → ℝ} (r : S → A → ℝ) {d : S → A}
    (hPd : (policyTransitionMatrix P d).IsUnichain) (ν : MeasureTheory.Measure S)
    [MeasureTheory.IsProbabilityMeasure ν] (t : ℕ) :
    let κ : ProbabilityTheory.Kernel S S :=
      Matrix.rowStochastic.toKernel hPd.isStochasticMatrix.toRowStochastic
    (∫ ω, r (ω t) (d (ω t)) ∂TauCeti.Probability.markovChainLaw ν κ) =
      ∑ s : S, ((κ ^ t : ProbabilityTheory.Kernel S S) ∘ₘ ν).real {s} * r s (d s) := by
  intro κ
  let g : S → ℝ := fun s ↦ r s (d s)
  have hg_int : MeasureTheory.Integrable g ((κ ^ t : ProbabilityTheory.Kernel S S) ∘ₘ ν) :=
    ⟨(Measurable.of_discrete (f := g)).aestronglyMeasurable,
      MeasureTheory.HasFiniteIntegral.of_finite⟩
  have hmap : ∫ ω, g (ω t) ∂TauCeti.Probability.markovChainLaw ν κ =
      ∫ s, g s ∂((TauCeti.Probability.markovChainLaw ν κ).map (fun ω ↦ ω t)) :=
    (MeasureTheory.integral_map (measurable_pi_apply t).aemeasurable
      (Measurable.of_discrete (f := g)).aestronglyMeasurable).symm
  rw [hmap, MeasureTheory.Measure.markovChainLaw_map_eval ν κ t,
    MeasureTheory.integral_fintype hg_int]
  simp [g, smul_eq_mul]

/-- Exact finite-horizon identity between the path-law Bochner expectation started at
`Measure.dirac s₀` and the matrix-power expectation sum. -/
theorem integral_sum_stageReward_markovChainLaw_dirac_eq [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {P : S → A → S → ℝ} (r : S → A → ℝ) {d : S → A}
    (hPd : (policyTransitionMatrix P d).IsUnichain) (s₀ : S) (T : ℕ) :
    (∫ ω, (∑ t ∈ Finset.range T, r (ω t) (d (ω t)))
      ∂TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac s₀)
        (Matrix.rowStochastic.toKernel hPd.isStochasticMatrix.toRowStochastic)) =
      ∑ t ∈ Finset.range T,
        (((policyTransitionMatrix P d) ^ t) *ᵥ policyStageReward r d) s₀ := by
  let κ : ProbabilityTheory.Kernel S S :=
    Matrix.rowStochastic.toKernel hPd.isStochasticMatrix.toRowStochastic
  rw [MeasureTheory.integral_finsetSum (Finset.range T)
    (fun t _ ↦ integrable_stageReward_markovChainLaw r hPd (MeasureTheory.Measure.dirac s₀) t)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_stageReward_markovChainLaw_eq r hPd (MeasureTheory.Measure.dirac s₀) t]
  simp only [Matrix.mulVec, dotProduct, policyStageReward_apply]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (· * r s (d s)) ?_
  have hbind : ((κ ^ t : ProbabilityTheory.Kernel S S) ∘ₘ MeasureTheory.Measure.dirac s₀) {s} =
      (κ ^ t : ProbabilityTheory.Kernel S S) s₀ {s} := by
    rw [MeasureTheory.Measure.bind_apply (measurableSet_singleton s)
      (κ ^ t : ProbabilityTheory.Kernel S S).aemeasurable]
    simp
  rw [MeasureTheory.Measure.real_def, hbind, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow, ENNReal.coe_toReal,
    ProbabilityTheory.IsStochasticMatrix.coe_toRowStochastic_pow_apply hPd.isStochasticMatrix]

/-- Path-space Cesàro ergodic theorem on `ℕ → S`: for any initial probability measure `ν` on `S`,
$\frac{1}{T} \mathbb{E}_\nu\bigl[\sum_{t=0}^{T-1} r(\omega_t, d(\omega_t))\bigr] \to g_d$ as
$T \to \infty$. -/
theorem tendsto_cesaro_integral_markovChainLaw_detPolicyAverageReward [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {P : S → A → S → ℝ} (r : S → A → ℝ) {d : S → A}
    (hPd : (policyTransitionMatrix P d).IsUnichain) (ν : MeasureTheory.Measure S)
    [MeasureTheory.IsProbabilityMeasure ν] :
    Filter.Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∫ ω, (∑ t ∈ Finset.range T, r (ω t) (d (ω t)))
        ∂TauCeti.Probability.markovChainLaw ν
          (Matrix.rowStochastic.toKernel hPd.isStochasticMatrix.toRowStochastic))
      Filter.atTop (nhds (detPolicyAverageReward r hPd)) := by
  let κ : ProbabilityTheory.Kernel S S :=
    Matrix.rowStochastic.toKernel hPd.isStochasticMatrix.toRowStochastic
  let hκ : κ.IsUnichain :=
    (Matrix.isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix
      hPd.isStochasticMatrix).mp hPd
  have hid (T : ℕ) :
      (1 / (T : ℝ)) *
          (∫ ω, (∑ t ∈ Finset.range T, r (ω t) (d (ω t)))
            ∂TauCeti.Probability.markovChainLaw ν κ) =
        ∑ s : S,
          ((1 / (T : ℝ)) *
            ∑ t ∈ Finset.range T, ((κ ^ t : ProbabilityTheory.Kernel S S) ∘ₘ ν).real {s}) *
          r s (d s) := by
    rw [MeasureTheory.integral_finsetSum (Finset.range T)
        (fun t _ ↦ integrable_stageReward_markovChainLaw r hPd ν t),
      Finset.sum_congr rfl fun t _ ↦ integral_stageReward_markovChainLaw_eq r hPd ν t,
      Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.sum_mul, mul_assoc]
  rw [detPolicyAverageReward_eq_sum]
  refine (tendsto_finsetSum Finset.univ fun s _ ↦ ?_).congr fun T ↦ (hid T).symm
  rw [hPd.stationary_eq_toKernel_stationary s]
  exact (hκ.tendsto_cesaro_pow_comp_real_singleton ν s).mul
    (tendsto_const_nhds (x := r s (d s)))

/-- Path-space Cesàro ergodic theorem started from a deterministic initial state $s_0 \in S$
(`Measure.dirac s₀`). -/
theorem tendsto_cesaro_integral_markovChainLaw_dirac_detPolicyAverageReward [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {P : S → A → S → ℝ} (r : S → A → ℝ) {d : S → A}
    (hPd : (policyTransitionMatrix P d).IsUnichain) (s₀ : S) :
    Filter.Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∫ ω, (∑ t ∈ Finset.range T, r (ω t) (d (ω t)))
        ∂TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac s₀)
          (Matrix.rowStochastic.toKernel hPd.isStochasticMatrix.toRowStochastic))
      Filter.atTop (nhds (detPolicyAverageReward r hPd)) :=
  tendsto_cesaro_integral_markovChainLaw_detPolicyAverageReward r hPd
    (MeasureTheory.Measure.dirac s₀)

end ErgodicityAndPathLaw

/-! ### 2. Optimal Average Reward, Bellman Residual, and Reward Policy Poisson Equation -/

section OptimalityAndBellmanResidual

variable {S A : Type*} [Fintype S] [Fintype A]

private lemma inf'_neg_eq_neg_sup' [Nonempty A] (f : A → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun a ↦ -f a) =
      -Finset.univ.sup' Finset.univ_nonempty f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    rw [ha]; exact Finset.inf'_le (fun b ↦ -f b) (Finset.mem_univ a)
  · rw [Finset.le_inf'_iff]; intro a _; exact neg_le_neg (Finset.le_sup' f (Finset.mem_univ a))

/-- Boundedness of Cesàro finite-horizon strategy rewards, guarding `Filter.limsup` against
totalized default values. -/
theorem isBoundedUnder_cesaro_mdpStrategyTransitionOp_reward [Nonempty A] {P : S → A → S → ℝ}
    (hP : ProbabilityTheory.IsMDPTransitionKernel P) (r : S → A → ℝ)
    {σ : ℕ → Matrix S A ℝ} (hσ : ProbabilityTheory.IsMarkovStrategy σ) (s : S) :
    let f : ℕ → ℝ := fun T ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T,
        ProbabilityTheory.mdpStrategyTransitionOp P σ t
          (ProbabilityTheory.mdpPolicyCost r (σ t)) s
    IsBoundedUnder (· ≤ ·) Filter.atTop f ∧ IsBoundedUnder (· ≥ ·) Filter.atTop f :=
  ProbabilityTheory.isBoundedUnder_cesaro_mdpStrategyTransitionOp hP r hσ s

/-- Optimal long-run average reward $g^*$ of a finite unichain MDP, defined via reward-to-cost
negation `-optimalAverageCost hU (-r)`. -/
noncomputable def optimalAverageReward [DecidableEq S] [Nonempty A] {P : S → A → S → ℝ}
    (hU : ProbabilityTheory.IsUnichainMDP P) (r : S → A → ℝ) : ℝ :=
  -ProbabilityTheory.optimalAverageCost hU (-r)

/-- Definitional formula for `optimalAverageReward`. -/
lemma optimalAverageReward_def [DecidableEq S] [Nonempty A] {P : S → A → S → ℝ}
    (hU : ProbabilityTheory.IsUnichainMDP P) (r : S → A → ℝ) :
    optimalAverageReward hU r = -ProbabilityTheory.optimalAverageCost hU (-r) := rfl

/-- Every randomized stationary policy $\pi$ (`IsStochasticMatrix π`) achieves average reward at
most `optimalAverageReward hU r`. -/
theorem policyAverageReward_le_optimalAverageReward [DecidableEq S] [Nonempty A]
    {P : S → A → S → ℝ} (hU : ProbabilityTheory.IsUnichainMDP P) (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hπ : ProbabilityTheory.IsStochasticMatrix π) :
    policyAverageReward r (hU.isUnichain_stochastic hπ) ≤ optimalAverageReward hU r := by
  rw [policyAverageReward_eq_neg_policyAverageCost_neg, optimalAverageReward_def]
  exact neg_le_neg (ProbabilityTheory.optimalAverageCost_le_policyAverageCost hU (-r) hπ)

/-- Every deterministic stationary policy $d : S \to A$ achieves average reward at most
`optimalAverageReward hU r`. -/
theorem detPolicyAverageReward_le_optimalAverageReward [DecidableEq S] [Nonempty A]
    {P : S → A → S → ℝ} (hU : ProbabilityTheory.IsUnichainMDP P) (r : S → A → ℝ) (d : S → A) :
    detPolicyAverageReward r (hU.isUnichain_deterministic d) ≤ optimalAverageReward hU r :=
  policyAverageReward_le_optimalAverageReward hU r
    (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix d)

/-- Attainment of `optimalAverageReward hU r` by a deterministic stationary policy. -/
theorem exists_detPolicyAverageReward_eq_optimalAverageReward [DecidableEq S] [Nonempty A]
    {P : S → A → S → ℝ} (hU : ProbabilityTheory.IsUnichainMDP P) (r : S → A → ℝ) :
    ∃ d : S → A,
      detPolicyAverageReward r (hU.isUnichain_deterministic d) = optimalAverageReward hU r := by
  let d := ProbabilityTheory.optimalAvgGreedyRule hU (-r)
  refine ⟨d, ?_⟩
  have hneg := policyAverageReward_eq_neg_policyAverageCost_neg r (hU.isUnichain_deterministic d)
  change policyAverageReward r (hU.isUnichain_deterministic d) = optimalAverageReward hU r
  rw [hneg, optimalAverageReward_def, ProbabilityTheory.policyAverageCost_optimalAvgGreedyRule]

/-- `optimalAverageReward hU r` is the greatest element of the set of deterministic stationary
policy average rewards. -/
theorem isGreatest_detPolicyAverageReward [DecidableEq S] [Nonempty A] {P : S → A → S → ℝ}
    (hU : ProbabilityTheory.IsUnichainMDP P) (r : S → A → ℝ) :
    IsGreatest
      ((fun d : S → A ↦ detPolicyAverageReward r (hU.isUnichain_deterministic d)) '' Set.univ)
      (optimalAverageReward hU r) := by
  obtain ⟨d, hd⟩ := exists_detPolicyAverageReward_eq_optimalAverageReward hU r
  exact ⟨⟨d, Set.mem_univ d, hd⟩,
    fun _ ⟨d', _, hd'⟩ ↦ hd' ▸ detPolicyAverageReward_le_optimalAverageReward hU r d'⟩

/-- `optimalAverageReward hU r` is the greatest element over all randomized stationary policies. -/
theorem isGreatest_policyAverageReward_stochastic [DecidableEq S] [Nonempty A] {P : S → A → S → ℝ}
    (hU : ProbabilityTheory.IsUnichainMDP P) (r : S → A → ℝ) :
    IsGreatest
      {g : ℝ | ∃ (π : Matrix S A ℝ) (hπ : ProbabilityTheory.IsStochasticMatrix π),
        g = policyAverageReward r (hU.isUnichain_stochastic hπ)}
      (optimalAverageReward hU r) := by
  obtain ⟨d, hd⟩ := exists_detPolicyAverageReward_eq_optimalAverageReward hU r
  exact ⟨⟨ProbabilityTheory.deterministicPolicyMatrix d,
      ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix d, hd.symm⟩,
    fun _ ⟨_, hπ, hg⟩ ↦ hg ▸ policyAverageReward_le_optimalAverageReward hU r hπ⟩

/-- Finite supremum formula $g^* = \max_{d : S \to A} g_d$ over deterministic policies. -/
theorem optimalAverageReward_eq_sup'_deterministic [DecidableEq S] [Nonempty A] {P : S → A → S → ℝ}
    (hU : ProbabilityTheory.IsUnichainMDP P) (r : S → A → ℝ) :
    optimalAverageReward hU r =
      Finset.univ.sup' Finset.univ_nonempty
        (fun d : S → A ↦ detPolicyAverageReward r (hU.isUnichain_deterministic d)) := by
  refine le_antisymm ?_
    (Finset.sup'_le _ _ fun d _ ↦ detPolicyAverageReward_le_optimalAverageReward hU r d)
  obtain ⟨d, hd⟩ := exists_detPolicyAverageReward_eq_optimalAverageReward hU r
  exact hd ▸ Finset.le_sup'
    (fun d' : S → A ↦ detPolicyAverageReward r (hU.isUnichain_deterministic d')) (Finset.mem_univ d)

/-- Non-asymptotic $O(1 / T)$ upper bound on finite-horizon expected average rewards of arbitrary
nonstationary Markov strategies. -/
theorem cesaro_mdpStrategyTransitionOp_reward_le_add_div [DecidableEq S] [Nonempty A]
    {P : S → A → S → ℝ} (hU : ProbabilityTheory.IsUnichainMDP P) (r : S → A → ℝ)
    {σ : ℕ → Matrix S A ℝ} (hσ : ProbabilityTheory.IsMarkovStrategy σ) {T : ℕ} (hT : 1 ≤ T)
    (s : S) :
    (1 / (T : ℝ)) *
        (∑ t ∈ Finset.range T,
          ProbabilityTheory.mdpStrategyTransitionOp P σ t
            (ProbabilityTheory.mdpPolicyCost r (σ t)) s) ≤
      optimalAverageReward hU r +
        2 * ‖ProbabilityTheory.optimalAverageBias hU (-r)‖ / (T : ℝ) := by
  have hlow := ProbabilityTheory.cesaro_mdpStrategyTransitionOp_ge_sub_div hU (-r) hσ hT s
  have hneg_sum :
      (∑ t ∈ Finset.range T,
        ProbabilityTheory.mdpStrategyTransitionOp P σ t
          (ProbabilityTheory.mdpPolicyCost (-r) (σ t)) s) =
      -(∑ t ∈ Finset.range T,
        ProbabilityTheory.mdpStrategyTransitionOp P σ t
          (ProbabilityTheory.mdpPolicyCost r (σ t)) s) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mdpPolicyCost_neg, map_neg, Pi.neg_apply]
  rw [hneg_sum, mul_neg] at hlow
  rw [optimalAverageReward_def]; linarith

/-- Optimality of `optimalAverageReward hU r` over arbitrary nonstationary Markov strategies
$\sigma : \mathbb{N} \to \mathrm{Matrix}\,S\,A\,\mathbb{R}$ (`Filter.limsup` upper bound). -/
theorem limsup_mdpStrategy_le_optimalAverageReward [DecidableEq S] [Nonempty A]
    {P : S → A → S → ℝ} (hU : ProbabilityTheory.IsUnichainMDP P) (r : S → A → ℝ)
    {σ : ℕ → Matrix S A ℝ} (hσ : ProbabilityTheory.IsMarkovStrategy σ) (s : S) :
    Filter.limsup (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T,
        ProbabilityTheory.mdpStrategyTransitionOp P σ t
          (ProbabilityTheory.mdpPolicyCost r (σ t)) s) Filter.atTop ≤
      optimalAverageReward hU r := by
  have hBdd := isBoundedUnder_cesaro_mdpStrategyTransitionOp_reward
    hU.isMDPTransitionKernel r hσ s
  refine le_of_forall_gt fun b hb ↦ lt_of_le_of_lt ?_
    (by linarith : optimalAverageReward hU r + (b - optimalAverageReward hU r) / 2 < b)
  refine limsup_le_of_le hBdd.2.isCoboundedUnder_le ?_
  let K := 2 * ‖ProbabilityTheory.optimalAverageBias hU (-r)‖
  have hlim : Filter.Tendsto (fun T : ℕ ↦ optimalAverageReward hU r + K / (T : ℝ))
      Filter.atTop (nhds (optimalAverageReward hU r)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := optimalAverageReward hU r)).add
      (tendsto_const_div_atTop_nhds_zero_nat K)
  filter_upwards [hlim.eventually (eventually_lt_nhds
    (by linarith : optimalAverageReward hU r <
      optimalAverageReward hU r + (b - optimalAverageReward hU r) / 2)),
    eventually_ge_atTop 1] with T hT hT1
  exact (cesaro_mdpStrategyTransitionOp_reward_le_add_div hU r hσ hT1 s).trans hT.le

end OptimalityAndBellmanResidual

section BellmanResidualAndPoisson

variable {S A : Type*}

/-- Reward-maximization average-cost optimality equation (ACOE) residual
$B(g, h)(s) = \max_{a \in A}\bigl(r(s, a) + \sum_{s' \in S} P(s, a, s')\,h(s')\bigr) - (g + h(s))$.
-/
noncomputable def bellmanResidual [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (r : S → A → ℝ) (g : ℝ) (h : S → ℝ) : S → ℝ :=
  fun s ↦ Finset.univ.sup' Finset.univ_nonempty (fun a ↦ r s a + ∑ s' : S, P s a s' * h s') -
    (g + h s)

/-- Definitional formula for `bellmanResidual`. -/
lemma bellmanResidual_def [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (r : S → A → ℝ) (g : ℝ) (h : S → ℝ) :
    bellmanResidual P r g h = fun s ↦
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ r s a + ∑ s' : S, P s a s' * h s') -
        (g + h s) := rfl

/-- Pointwise evaluation of `bellmanResidual` at state $s$. -/
@[simp, grind =]
lemma bellmanResidual_apply [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (r : S → A → ℝ) (g : ℝ) (h : S → ℝ) (s : S) :
    bellmanResidual P r g h s =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ r s a + ∑ s' : S, P s a s' * h s') -
        (g + h s) := rfl

/-- Vanishing of `bellmanResidual P r g h` is equivalent to `ProbabilityTheory.IsAvgBellmanSol`
for the negated cost problem `(-r, -g, -h)`. -/
theorem bellmanResidual_eq_zero_iff_isAvgBellmanSol [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (r : S → A → ℝ) (g : ℝ) (h : S → ℝ) :
    bellmanResidual P r g h = 0 ↔ ProbabilityTheory.IsAvgBellmanSol P (-r) (-g) (-h) := by
  rw [funext_iff, ProbabilityTheory.isAvgBellmanSol_iff]
  refine forall_congr' fun s ↦ ?_
  simp only [bellmanResidual_apply, Pi.zero_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hneg : (fun a : A ↦ -r s a + -∑ s' : S, P s a s' * h s') =
      fun a : A ↦ -(r s a + ∑ s' : S, P s a s' * h s') := by ext a; ring
  rw [hneg, inf'_neg_eq_neg_sup']
  exact ⟨fun hs ↦ by linarith, fun hs ↦ by linarith⟩

/-- Vanishing of `bellmanResidual P r g h` is equivalent to `ProbabilityTheory.SatisfiesACOE` at
zero shadow price. -/
theorem bellmanResidual_eq_zero_iff_satisfiesACOE [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (r : S → A → ℝ) (g : ℝ) (h : S → ℝ) :
    bellmanResidual P r g h = 0 ↔
      ProbabilityTheory.SatisfiesACOE r (fun _ _ ↦ 0)
        (fun a ↦ Matrix.mulVecLin (Matrix.of fun u v ↦ P u a v)) 0 g h := by
  rw [bellmanResidual_eq_zero_iff_isAvgBellmanSol,
    ProbabilityTheory.isAvgBellmanSol_iff_satisfiesACOE]
  simp

/-- Verification principle: if `bellmanResidual P r g h = 0` on a unichain MDP, then $g$ equals
`optimalAverageReward hU r`. -/
theorem eq_optimalAverageReward_of_bellmanResidual_eq_zero [Fintype S] [DecidableEq S] [Fintype A]
    [Nonempty A] {P : S → A → S → ℝ} (hU : ProbabilityTheory.IsUnichainMDP P) {r : S → A → ℝ}
    {g : ℝ} {h : S → ℝ} (hres : bellmanResidual P r g h = 0) :
    g = optimalAverageReward hU r := by
  have hsol := (bellmanResidual_eq_zero_iff_isAvgBellmanSol P r g h).mp hres
  have heq := ProbabilityTheory.eq_optimalAverageCost_of_isAvgBellmanSol hU hsol
  rw [optimalAverageReward_def]; linarith

/-- Reward-maximization deterministic policy Poisson equation
$g + h(s) = r(s, d(s)) + \sum_{s' \in S} P(s, d(s), s')\,h(s')$ for all $s \in S$. -/
def IsRewardPolicyPoisson [Fintype S] (P : S → A → S → ℝ) (r : S → A → ℝ) (d : S → A)
    (g : ℝ) (h : S → ℝ) : Prop :=
  ∀ s : S, g + h s = r s (d s) + ∑ s' : S, P s (d s) s' * h s'

/-- Definitional formula for `IsRewardPolicyPoisson`. -/
lemma isRewardPolicyPoisson_def [Fintype S] (P : S → A → S → ℝ) (r : S → A → ℝ) (d : S → A)
    (g : ℝ) (h : S → ℝ) :
    IsRewardPolicyPoisson P r d g h =
      (∀ s : S, g + h s = r s (d s) + ∑ s' : S, P s (d s) s' * h s') := rfl

/-- Pointwise characterization of `IsRewardPolicyPoisson`. -/
@[simp, grind =]
lemma isRewardPolicyPoisson_iff [Fintype S] (P : S → A → S → ℝ) (r : S → A → ℝ) (d : S → A)
    (g : ℝ) (h : S → ℝ) :
    IsRewardPolicyPoisson P r d g h ↔
      ∀ s : S, g + h s = r s (d s) + ∑ s' : S, P s (d s) s' * h s' := Iff.rfl

/-- Equivalence between `IsRewardPolicyPoisson` and `ProbabilityTheory.IsPolicyPoisson` on
`deterministicPolicyMatrix d`. -/
theorem isRewardPolicyPoisson_iff_isPolicyPoisson [Fintype S] [Fintype A] (P : S → A → S → ℝ)
    (r : S → A → ℝ) (d : S → A) (g : ℝ) (h : S → ℝ) :
    IsRewardPolicyPoisson P r d g h ↔
      ProbabilityTheory.IsPolicyPoisson P r (ProbabilityTheory.deterministicPolicyMatrix d) g h :=
  forall_congr' fun s ↦ by
    rw [ProbabilityTheory.mdpPolicyCost_deterministicPolicyMatrix]
    simp_rw [Matrix.mulVec, dotProduct,
      ProbabilityTheory.mdpPolicyTransitionMatrix_deterministicPolicyMatrix]

/-- Equivalence between `IsRewardPolicyPoisson` and `ProbabilityTheory.SatisfiesPolicyPoisson` at
zero shadow price. -/
theorem isRewardPolicyPoisson_iff_satisfiesPolicyPoisson [Fintype S]
    (P : S → A → S → ℝ) (r : S → A → ℝ) (d : S → A) (g : ℝ) (h : S → ℝ) :
    IsRewardPolicyPoisson P r d g h ↔
      ProbabilityTheory.SatisfiesPolicyPoisson r (fun _ _ ↦ 0)
        (fun a ↦ Matrix.mulVecLin (Matrix.of fun u v ↦ P u a v)) 0 d g h := by
  rw [isRewardPolicyPoisson_iff, ProbabilityTheory.satisfiesPolicyPoisson_iff]
  exact forall_congr' fun s ↦ by simp [ProbabilityTheory.averageQValue_apply, Matrix.mulVec,
    dotProduct]

/-- Matrix-vector characterization $(I - P_d) h = r_d - g \mathbf{1}$ of
`IsRewardPolicyPoisson`. -/
theorem isRewardPolicyPoisson_iff_one_sub_mulVec [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (r : S → A → ℝ) (d : S → A) (g : ℝ) (h : S → ℝ) :
    IsRewardPolicyPoisson P r d g h ↔
      (1 - policyTransitionMatrix P d) *ᵥ h = policyStageReward r d - g • (1 : S → ℝ) := by
  rw [isRewardPolicyPoisson_iff_isPolicyPoisson,
    ProbabilityTheory.isPolicyPoisson_iff_one_sub_mulVec, policyTransitionMatrix_def,
    policyStageReward_eq_mdpPolicyCost]

/-- On a unichain deterministic policy, `(detPolicyAverageReward r hPd, policyBias r hPd)` solves
`IsRewardPolicyPoisson`. -/
theorem isRewardPolicyPoisson_detPolicyAverageReward_policyBias [Fintype S] [DecidableEq S]
    [Fintype A] {P : S → A → S → ℝ} (r : S → A → ℝ) {d : S → A}
    (hPd : (policyTransitionMatrix P d).IsUnichain) :
    IsRewardPolicyPoisson P r d (detPolicyAverageReward r hPd)
      (ProbabilityTheory.policyBias r hPd) := by
  rw [isRewardPolicyPoisson_iff_isPolicyPoisson]
  exact ProbabilityTheory.isPolicyPoisson_policyAverageCost_policyBias r hPd

/-- Gain uniqueness for `IsRewardPolicyPoisson` on a unichain deterministic policy: any solution
`(g, h)` has `g = detPolicyAverageReward r hPd`. -/
theorem eq_detPolicyAverageReward_of_isRewardPolicyPoisson [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {r : S → A → ℝ} {d : S → A}
    (hPd : (policyTransitionMatrix P d).IsUnichain) {g : ℝ} {h : S → ℝ}
    (hPoiss : IsRewardPolicyPoisson P r d g h) :
    g = detPolicyAverageReward r hPd :=
  ProbabilityTheory.eq_policyAverageCost_of_isPolicyPoisson hPd
    ((isRewardPolicyPoisson_iff_isPolicyPoisson P r d g h).mp hPoiss)

/-- Bias uniqueness up to an additive constant for `IsRewardPolicyPoisson` on a unichain
deterministic policy. -/
theorem sub_eq_const_of_isRewardPolicyPoisson [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {r : S → A → ℝ} {d : S → A}
    (hPd : (policyTransitionMatrix P d).IsUnichain) {g₁ g₂ : ℝ} {h₁ h₂ : S → ℝ}
    (hPoiss₁ : IsRewardPolicyPoisson P r d g₁ h₁)
    (hPoiss₂ : IsRewardPolicyPoisson P r d g₂ h₂) :
    g₁ = g₂ ∧ ∃ c : ℝ, ∀ s : S, h₁ s = h₂ s + c := by
  obtain ⟨hg, c, hc⟩ := ProbabilityTheory.sub_eq_const_of_isPolicyPoisson hPd
    ((isRewardPolicyPoisson_iff_isPolicyPoisson P r d g₁ h₁).mp hPoiss₁)
    ((isRewardPolicyPoisson_iff_isPolicyPoisson P r d g₂ h₂).mp hPoiss₂)
  exact ⟨hg, c, fun s ↦ by linarith [hc s]⟩

end BellmanResidualAndPoisson

/-! ### 3. Separable MDP Structure, Rank-One Action Chains, and Irreducibility -/

section SeparableStructure

variable {S A : Type*}

/-- Additive state-action separable reward $r(s, a) = r_S(s) + r_A(a)$. -/
def separableReward (r_S : S → ℝ) (r_A : A → ℝ) : S → A → ℝ := fun s a ↦ r_S s + r_A a

/-- Definitional formula for `separableReward`. -/
lemma separableReward_def (r_S : S → ℝ) (r_A : A → ℝ) :
    separableReward r_S r_A = fun s a ↦ r_S s + r_A a := rfl

/-- Pointwise evaluation of `separableReward` at `(s, a)`. -/
@[simp, grind =]
lemma separableReward_apply (r_S : S → ℝ) (r_A : A → ℝ) (s : S) (a : A) :
    separableReward r_S r_A s a = r_S s + r_A a := rfl

/-- State-independent (totally separable) transition kernel $P(s, a, s') = P_A(a, s')$. -/
def separableKernel (P_A : A → S → ℝ) : S → A → S → ℝ := fun _ a s' ↦ P_A a s'

/-- Definitional formula for `separableKernel`. -/
lemma separableKernel_def (P_A : A → S → ℝ) :
    separableKernel P_A = fun _ a s' ↦ P_A a s' := rfl

/-- Pointwise evaluation of `separableKernel` at `(s, a, s')`. -/
@[simp, grind =]
lemma separableKernel_apply (P_A : A → S → ℝ) (s : S) (a : A) (s' : S) :
    separableKernel P_A s a s' = P_A a s' := rfl

/-- Rank-one transition matrix $P_A(a)_{s, s'} = P_A(a, s')$ induced by repeating action $a \in A$
at every state. -/
def separableActionMatrix (P_A : A → S → ℝ) (a : A) : Matrix S S ℝ :=
  Matrix.of fun _ s' ↦ P_A a s'

/-- Definitional formula for `separableActionMatrix`. -/
lemma separableActionMatrix_def (P_A : A → S → ℝ) (a : A) :
    separableActionMatrix P_A a = Matrix.of fun _ s' ↦ P_A a s' := rfl

/-- Entrywise evaluation of `separableActionMatrix`. -/
@[simp, grind =]
lemma separableActionMatrix_apply (P_A : A → S → ℝ) (a : A) (s s' : S) :
    separableActionMatrix P_A a s s' = P_A a s' := rfl

/-- Under `separableKernel P_A`, the constant policy `fun _ ↦ a` induces
`separableActionMatrix P_A a`. -/
theorem policyTransitionMatrix_const_separableKernel [Fintype A] (P_A : A → S → ℝ) (a : A) :
    policyTransitionMatrix (separableKernel P_A) (fun _ ↦ a) = separableActionMatrix P_A a := by
  ext s s'; simp

/-- If `P_A a` is a probability distribution on `S`, then `separableActionMatrix P_A a` is
row-stochastic. -/
theorem isStochasticMatrix_separableActionMatrix [Fintype S] {P_A : A → S → ℝ} {a : A}
    (hPa : ProbabilityTheory.IsProbDist (P_A a)) :
    ProbabilityTheory.IsStochasticMatrix (separableActionMatrix P_A a) :=
  ⟨fun _ s' ↦ hPa.nonneg s', fun _ ↦ hPa.sum_eq_one⟩

/-- If every `P_A a` is a probability distribution on `S`, then `separableKernel P_A` is an MDP
transition kernel. -/
theorem isMDPTransitionKernel_separableKernel [Fintype S] {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a)) :
    ProbabilityTheory.IsMDPTransitionKernel (separableKernel P_A) :=
  fun a ↦ isStochasticMatrix_separableActionMatrix (hP_A a)

/-- Idempotence of the rank-one stochastic matrix `separableActionMatrix P_A a`. -/
theorem separableActionMatrix_mul_self [Fintype S] {P_A : A → S → ℝ} {a : A}
    (hPa : ProbabilityTheory.IsProbDist (P_A a)) :
    separableActionMatrix P_A a * separableActionMatrix P_A a = separableActionMatrix P_A a := by
  ext s s'; simp [Matrix.mul_apply, ← Finset.sum_mul, hPa.sum_eq_one]

/-- Every positive power $k \ge 1$ of `separableActionMatrix P_A a` equals itself. -/
theorem separableActionMatrix_pow [Fintype S] [DecidableEq S] {P_A : A → S → ℝ} {a : A}
    (hPa : ProbabilityTheory.IsProbDist (P_A a)) {k : ℕ} (hk : 1 ≤ k) :
    (separableActionMatrix P_A a) ^ k = separableActionMatrix P_A a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, pow_succ, ih (Nat.le_add_right 1 m),
      separableActionMatrix_mul_self hPa]

/-- Multiplying any probability distribution $\nu$ on the right by `separableActionMatrix P_A a`
immediately projects onto `P_A a` in one step. -/
theorem vecMul_separableActionMatrix_of_isProbDist [Fintype S] (P_A : A → S → ℝ) (a : A)
    {ν : S → ℝ} (hν : ProbabilityTheory.IsProbDist ν) :
    ν ᵥ* separableActionMatrix P_A a = P_A a := by
  ext s'; simp [Matrix.vecMul, dotProduct, ← Finset.sum_mul, hν.sum_eq_one]

/-- When `P_A a` is a probability distribution, `P_A a` is stationary for
`separableActionMatrix P_A a`. -/
theorem isStationaryMeasure_separableActionMatrix [Fintype S] {P_A : A → S → ℝ} {a : A}
    (hPa : ProbabilityTheory.IsProbDist (P_A a)) :
    ProbabilityTheory.IsStationaryMeasure (separableActionMatrix P_A a) (P_A a) :=
  vecMul_separableActionMatrix_of_isProbDist P_A a hPa

/-- Uniqueness of the stationary probability distribution of `separableActionMatrix P_A a`: any
probability distribution $\pi_a$ stationary for `separableActionMatrix P_A a` equals `P_A a`. -/
theorem eq_of_isStationaryMeasure_separableActionMatrix [Fintype S] {P_A : A → S → ℝ} {a : A}
    {π_a : S → ℝ} (hprob : ProbabilityTheory.IsProbDist π_a)
    (hstat : ProbabilityTheory.IsStationaryMeasure (separableActionMatrix P_A a) π_a) :
    π_a = P_A a :=
  hstat.symm.trans (vecMul_separableActionMatrix_of_isProbDist P_A a hprob)

/-- For any family of probability distributions `P_A`, each rank-one action matrix
`separableActionMatrix P_A a` is unichain. -/
theorem isUnichain_separableActionMatrix [Fintype S] [DecidableEq S] {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a)) (a : A) :
    (separableActionMatrix P_A a).IsUnichain := by
  rw [Matrix.isUnichain_iff_existsUnique_stationary
    (isStochasticMatrix_separableActionMatrix (hP_A a))]
  exact ⟨P_A a, ⟨hP_A a, isStationaryMeasure_separableActionMatrix (hP_A a)⟩,
    fun _ ⟨hprob, hstat⟩ ↦ eq_of_isStationaryMeasure_separableActionMatrix hprob hstat⟩

/-- The unique stationary distribution of `separableActionMatrix P_A a` is `P_A a` itself. -/
theorem stationary_separableActionMatrix_eq [Fintype S] [DecidableEq S] {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a)) (a : A) :
    (isUnichain_separableActionMatrix hP_A a).stationary = P_A a :=
  ((isUnichain_separableActionMatrix hP_A a).eq_stationary (hP_A a)
    (isStationaryMeasure_separableActionMatrix (hP_A a))).symm

/-- Every constant policy `fun _ ↦ a` under `separableKernel P_A` induces a unichain transition
matrix, with stationary distribution `P_A a`. -/
theorem isUnichain_const_separableKernel [Fintype S] [DecidableEq S] [Fintype A] {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a)) (a : A) :
    (policyTransitionMatrix (separableKernel P_A) (fun _ ↦ a)).IsUnichain := by
  rw [policyTransitionMatrix_const_separableKernel]
  exact isUnichain_separableActionMatrix hP_A a

/-- For any unichain proof `hPd` of the constant policy `fun _ ↦ a` under `separableKernel P_A`,
its stationary distribution equals `P_A a`. -/
theorem stationary_const_separableKernel_eq [Fintype S] [DecidableEq S] [Fintype A]
    {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a)) (a : A)
    (hPd : (policyTransitionMatrix (separableKernel P_A) (fun _ ↦ a)).IsUnichain) :
    hPd.stationary = P_A a := by
  symm; refine hPd.eq_stationary (hP_A a) ?_
  rw [policyTransitionMatrix_const_separableKernel]
  exact isStationaryMeasure_separableActionMatrix (hP_A a)

/-- Characterization of irreducibility for a rank-one action matrix:
`separableActionMatrix P_A a` is irreducible if and only if `P_A a` has strictly positive support
on all of `S`. -/
theorem isIrreducible_separableActionMatrix_iff [Fintype S] {P_A : A → S → ℝ}
    {a : A} (hPa : ProbabilityTheory.IsProbDist (P_A a)) :
    (separableActionMatrix P_A a).IsIrreducible ↔ ∀ s' : S, 0 < P_A a s' := by
  classical
  constructor
  · intro hIrr s'
    obtain ⟨s₀⟩ := hPa.nonempty
    obtain ⟨k, hk1, hkpos⟩ := hIrr.hasAccess s₀ s'
    rwa [separableActionMatrix_pow hPa hk1, separableActionMatrix_apply] at hkpos
  · intro hpos
    have hnn : ∀ s s' : S, 0 ≤ separableActionMatrix P_A a s s' := fun _ s' ↦ (hpos s').le
    exact (Matrix.isIrreducible_iff_forall_hasAccess hnn).mpr
      fun _ s' ↦ Matrix.hasAccess_of_pos (hpos s')

/-- If every action matrix `separableActionMatrix P_A a` is irreducible, then every transition
probability `P_A a s'` is strictly positive. -/
theorem pos_of_isIrreducible_separableActionMatrix [Fintype S] {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) (a : A) (s' : S) :
    0 < P_A a s' :=
  (isIrreducible_separableActionMatrix_iff (hP_A a)).mp (hIrr a) s'

/-- Under actionwise irreducibility, every deterministic stationary policy `d : S → A` induces a
primitive transition matrix (all entries strictly positive in one step). -/
theorem isPrimitive_policyTransitionMatrix_separableKernel [Fintype S] [DecidableEq S] [Fintype A]
    {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) (d : S → A) :
    (policyTransitionMatrix (separableKernel P_A) d).IsPrimitive := by
  refine ⟨fun s s' ↦ ?_, 1, Nat.zero_lt_one, fun s s' ↦ ?_⟩
  · rw [policyTransitionMatrix_apply, separableKernel_apply]
    exact (pos_of_isIrreducible_separableActionMatrix hP_A hIrr (d s) s').le
  · rw [pow_one, policyTransitionMatrix_apply, separableKernel_apply]
    exact pos_of_isIrreducible_separableActionMatrix hP_A hIrr (d s) s'

/-- Under actionwise irreducibility, every deterministic stationary policy `d : S → A` induces an
irreducible transition matrix. -/
theorem isIrreducible_policyTransitionMatrix_separableKernel [Fintype S] [Fintype A]
    {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) (d : S → A) :
    (policyTransitionMatrix (separableKernel P_A) d).IsIrreducible := by
  classical
  exact (isPrimitive_policyTransitionMatrix_separableKernel hP_A hIrr d).isIrreducible

/-- Under actionwise irreducibility, every randomized stationary policy $\pi$ (`IsStochasticMatrix
π`) also induces an irreducible transition matrix. -/
theorem isIrreducible_mdpPolicyTransitionMatrix_separableKernel [Fintype S] [Fintype A]
    {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) {π : Matrix S A ℝ}
    (hπ : ProbabilityTheory.IsStochasticMatrix π) :
    (ProbabilityTheory.mdpPolicyTransitionMatrix (separableKernel P_A) π).IsIrreducible := by
  classical
  have hStoch := ProbabilityTheory.isStochasticMatrix_mdpPolicyTransitionMatrix
    (isMDPTransitionKernel_separableKernel hP_A) hπ
  rw [Matrix.isIrreducible_iff_forall_hasAccess hStoch.nonneg]
  intro s s'
  have hrow_prob : ProbabilityTheory.IsProbDist (fun a ↦ π s a) :=
    ⟨fun a ↦ hπ.nonneg s a, hπ.row_sum s⟩
  obtain ⟨a₀, ha₀⟩ := hrow_prob.exists_pos
  refine Matrix.hasAccess_of_pos ?_
  rw [ProbabilityTheory.mdpPolicyTransitionMatrix_apply]
  exact (Finset.sum_pos_iff_of_nonneg fun a _ ↦
    mul_nonneg ((hP_A a).nonneg s') (hπ.nonneg s a)).mpr
    ⟨a₀, Finset.mem_univ a₀,
      mul_pos (pos_of_isIrreducible_separableActionMatrix hP_A hIrr a₀ s') ha₀⟩

/-- Under actionwise irreducibility on a nonempty state space, `separableKernel P_A` forms a
unichain MDP (`ProbabilityTheory.IsUnichainMDP`). -/
theorem isUnichainMDP_separableKernel [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A]
    {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) :
    ProbabilityTheory.IsUnichainMDP (separableKernel P_A) :=
  ⟨isMDPTransitionKernel_separableKernel hP_A, fun d ↦
    (isIrreducible_policyTransitionMatrix_separableKernel hP_A hIrr d).isUnichain
      (isStochasticMatrix_policyTransitionMatrix
        (isMDPTransitionKernel_separableKernel hP_A) d)⟩

end SeparableStructure

/-! ### 4. Closed-Form Optimal Constant Policy and Bias for Totally Separable MDPs -/

section TotallySeparableOptimality

variable {S A : Type*} [Fintype S]

/-- Steady-state action objective $\pi_a^\top r_S + r_A(a)$ for action $a \in A$. -/
def separableActionObjective (r_S : S → ℝ) (r_A : A → ℝ) (π_A : A → S → ℝ) (a : A) : ℝ :=
  π_A a ⬝ᵥ r_S + r_A a

/-- Definitional formula for `separableActionObjective`. -/
lemma separableActionObjective_def (r_S : S → ℝ) (r_A : A → ℝ) (π_A : A → S → ℝ) :
    separableActionObjective r_S r_A π_A = fun a ↦ π_A a ⬝ᵥ r_S + r_A a := rfl

/-- Pointwise evaluation of `separableActionObjective` at action $a$. -/
@[simp, grind =]
lemma separableActionObjective_apply (r_S : S → ℝ) (r_A : A → ℝ) (π_A : A → S → ℝ) (a : A) :
    separableActionObjective r_S r_A π_A a = π_A a ⬝ᵥ r_S + r_A a := rfl

/-- Chosen optimal action $a^* \in \arg\max_{a \in A} (P_A(a)^\top r_S + r_A(a))$ for a totally
separable MDP. -/
noncomputable def separableOptimalAction [Fintype A] [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ)
    (P_A : A → S → ℝ) : A :=
  (Finset.exists_max_image Finset.univ (separableActionObjective r_S r_A P_A)
    Finset.univ_nonempty).choose

/-- Every action $a \in A$ has steady-state objective at most that of `separableOptimalAction`. -/
theorem separableOptimalAction_le [Fintype A] [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ)
    (P_A : A → S → ℝ) (a : A) :
    separableActionObjective r_S r_A P_A a ≤
      separableActionObjective r_S r_A P_A (separableOptimalAction r_S r_A P_A) :=
  (Finset.exists_max_image Finset.univ (separableActionObjective r_S r_A P_A)
    Finset.univ_nonempty).choose_spec.2 a (Finset.mem_univ a)

/-- `separableOptimalAction` maximizes `separableActionObjective r_S r_A P_A` on `Set.univ`. -/
theorem isMaxOn_separableOptimalAction [Fintype A] [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ)
    (P_A : A → S → ℝ) :
    IsMaxOn (separableActionObjective r_S r_A P_A) Set.univ
      (separableOptimalAction r_S r_A P_A) :=
  fun a _ ↦ separableOptimalAction_le r_S r_A P_A a

/-- Constant stationary policy $\pi^*(s) = a^*$ across all states $s \in S$. -/
noncomputable def separableOptimalPolicy [Fintype A] [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ)
    (P_A : A → S → ℝ) : S → A :=
  fun _ ↦ separableOptimalAction r_S r_A P_A

/-- Definitional formula for `separableOptimalPolicy`. -/
lemma separableOptimalPolicy_def [Fintype A] [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ)
    (P_A : A → S → ℝ) :
    separableOptimalPolicy r_S r_A P_A = fun _ ↦ separableOptimalAction r_S r_A P_A := rfl

/-- Pointwise evaluation of `separableOptimalPolicy` at state $s$. -/
@[simp, grind =]
lemma separableOptimalPolicy_apply [Fintype A] [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ)
    (P_A : A → S → ℝ) (s : S) :
    separableOptimalPolicy r_S r_A P_A s = separableOptimalAction r_S r_A P_A := rfl

/-- Optimal average reward $g^* = \max_{a \in A} (P_A(a)^\top r_S + r_A(a))$ of a totally
separable MDP. -/
noncomputable def separableOptimalGain [Fintype A] [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ)
    (P_A : A → S → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (separableActionObjective r_S r_A P_A)

/-- Definitional formula for `separableOptimalGain`. -/
lemma separableOptimalGain_def [Fintype A] [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ)
    (P_A : A → S → ℝ) :
    separableOptimalGain r_S r_A P_A =
      Finset.univ.sup' Finset.univ_nonempty (separableActionObjective r_S r_A P_A) := rfl

/-- For any global maximizer `a_star` of `separableActionObjective r_S r_A P_A`,
`separableOptimalGain` equals `separableActionObjective r_S r_A P_A a_star`. -/
theorem separableOptimalGain_eq_of_isMaxOn [Fintype A] [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ)
    (P_A : A → S → ℝ) {a_star : A}
    (hmax : IsMaxOn (separableActionObjective r_S r_A P_A) Set.univ a_star) :
    separableOptimalGain r_S r_A P_A = separableActionObjective r_S r_A P_A a_star :=
  le_antisymm (Finset.sup'_le _ _ fun a _ ↦ hmax (Set.mem_univ a))
    (Finset.le_sup' (separableActionObjective r_S r_A P_A) (Finset.mem_univ a_star))

/-- `separableOptimalGain` equals `separableActionObjective` evaluated at
`separableOptimalAction`. -/
theorem separableOptimalGain_eq_objective_separableOptimalAction [Fintype A] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) (P_A : A → S → ℝ) :
    separableOptimalGain r_S r_A P_A =
      separableActionObjective r_S r_A P_A (separableOptimalAction r_S r_A P_A) :=
  separableOptimalGain_eq_of_isMaxOn r_S r_A P_A (isMaxOn_separableOptimalAction r_S r_A P_A)

/-- Canonical centered optimal bias function $h^*(s) = r_S(s) - P_A(a^*)^\top r_S$ of a totally
separable MDP. -/
noncomputable def separableOptimalBias [Fintype A] [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ)
    (P_A : A → S → ℝ) : S → ℝ :=
  fun s ↦ r_S s - P_A (separableOptimalAction r_S r_A P_A) ⬝ᵥ r_S

/-- Definitional formula for `separableOptimalBias`. -/
lemma separableOptimalBias_def [Fintype A] [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ)
    (P_A : A → S → ℝ) :
    separableOptimalBias r_S r_A P_A =
      fun s ↦ r_S s - P_A (separableOptimalAction r_S r_A P_A) ⬝ᵥ r_S := rfl

/-- Pointwise evaluation of `separableOptimalBias` at state $s$. -/
@[simp, grind =]
lemma separableOptimalBias_apply [Fintype A] [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ)
    (P_A : A → S → ℝ) (s : S) :
    separableOptimalBias r_S r_A P_A s =
      r_S s - P_A (separableOptimalAction r_S r_A P_A) ⬝ᵥ r_S := rfl

private lemma add_sup'_eq_sup'_add [Fintype A] [Nonempty A] (c : ℝ) (f : A → ℝ) :
    c + Finset.univ.sup' Finset.univ_nonempty f =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ c + f a) := by
  refine le_antisymm ?_
    (Finset.sup'_le _ _ fun a _ ↦ add_le_add_right (Finset.le_sup' f (Finset.mem_univ a)) c)
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  rw [ha]; exact Finset.le_sup' (fun b ↦ c + f b) (Finset.mem_univ a)

/-- State-action Bellman decoupling: in a totally separable MDP, the state reward $r_S(s)$ pulls
outside the Bellman action maximization, leaving an inner maximization independent of $s$. -/
theorem separable_bellman_max_decomp [Fintype A] [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ)
    (P_A : A → S → ℝ) (h : S → ℝ) (s : S) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ separableReward r_S r_A s a + ∑ s' : S, separableKernel P_A s a s' * h s') =
      r_S s +
        Finset.univ.sup' Finset.univ_nonempty (fun a ↦ r_A a + ∑ s' : S, P_A a s' * h s') := by
  rw [add_sup'_eq_sup'_add]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun a _ ↦ by
    simp [separableReward_apply, separableKernel_apply, add_assoc]

/-- State-independent Bellman maximizer: for any candidate bias $h : S \to \mathbb{R}$, a single
action $a_0 \in A$ simultaneously attains the Bellman maximum at every state $s \in S$. -/
theorem exists_state_independent_maximizer_separable_bellman [Fintype A] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) (P_A : A → S → ℝ) (h : S → ℝ) :
    ∃ a₀ : A, ∀ s : S,
      separableReward r_S r_A s a₀ + ∑ s' : S, separableKernel P_A s a₀ s' * h s' =
        Finset.univ.sup' Finset.univ_nonempty
          (fun a ↦ separableReward r_S r_A s a + ∑ s' : S, separableKernel P_A s a s' * h s') := by
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a ↦ r_A a + ∑ s' : S, P_A a s' * h s')
  refine ⟨a₀, fun s ↦ ?_⟩
  rw [separable_bellman_max_decomp, ha₀]
  simp [separableReward_apply, separableKernel_apply, add_assoc]

/-- Long-run average reward under a constant policy `fun _ ↦ a` in a totally separable MDP:
$g(a) = \pi_a^\top (r_S + r_A(a)\mathbf{1}) = \pi_a^\top r_S + r_A(a)$. -/
theorem detPolicyAverageReward_const_separable [DecidableEq S] [Fintype A] (r_S : S → ℝ)
    (r_A : A → ℝ) {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a)) (a : A)
    (hPd : (policyTransitionMatrix (separableKernel P_A) (fun _ ↦ a)).IsUnichain) :
    detPolicyAverageReward (separableReward r_S r_A) hPd =
      (isUnichain_separableActionMatrix hP_A a).stationary ⬝ᵥ r_S + r_A a := by
  rw [detPolicyAverageReward_eq_sum, stationary_const_separableKernel_eq hP_A a hPd,
    stationary_separableActionMatrix_eq hP_A a]
  simp only [separableReward_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    (hP_A a).sum_eq_one, one_mul, dotProduct]

/-- Evaluation of `detPolicyAverageReward` for a constant policy directly as
`separableActionObjective r_S r_A P_A a`. -/
theorem detPolicyAverageReward_const_separable_eq_objective [DecidableEq S] [Fintype A]
    (r_S : S → ℝ) (r_A : A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a)) (a : A)
    (hPd : (policyTransitionMatrix (separableKernel P_A) (fun _ ↦ a)).IsUnichain) :
    detPolicyAverageReward (separableReward r_S r_A) hPd =
      separableActionObjective r_S r_A P_A a := by
  rw [detPolicyAverageReward_const_separable r_S r_A hP_A a hPd,
    stationary_separableActionMatrix_eq hP_A a, separableActionObjective_apply]

/-- Maximizing the constant-policy average reward over $a \in A$ yields `separableOptimalGain`,
attained at `separableOptimalAction`. -/
theorem sup'_detPolicyAverageReward_const_separable [DecidableEq S] [Fintype A] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a)) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun a : A ↦ detPolicyAverageReward (separableReward r_S r_A)
          (isUnichain_const_separableKernel hP_A a)) =
      separableOptimalGain r_S r_A P_A := by
  rw [separableOptimalGain_def]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun a _ ↦
    detPolicyAverageReward_const_separable_eq_objective r_S r_A hP_A a _

/-- Poisson compatibility (Fredholm orthogonality) condition for `separableOptimalAction`:
$\pi_{a^*}^\top (r_S + r_A(a^*)\mathbf{1} - g^* \mathbf{1}) = 0$. -/
theorem stationary_dotProduct_poisson_rhs_separable_eq_zero [DecidableEq S] [Fintype A]
    [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a)) :
    let a_star := separableOptimalAction r_S r_A P_A
    let g_star := separableOptimalGain r_S r_A P_A
    (isUnichain_separableActionMatrix hP_A a_star).stationary ⬝ᵥ
      (r_S + r_A a_star • (1 : S → ℝ) - g_star • (1 : S → ℝ)) = 0 := by
  dsimp only
  let a_star := separableOptimalAction r_S r_A P_A
  have h1 : P_A a_star ⬝ᵥ (1 : S → ℝ) = 1 := by
    simpa [dotProduct] using (hP_A a_star).sum_eq_one
  rw [stationary_separableActionMatrix_eq hP_A a_star, dotProduct_sub, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, h1, mul_one, mul_one,
    separableOptimalGain_eq_objective_separableOptimalAction, separableActionObjective_apply]
  ring

private lemma action_qvalue_separable_bias {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a)) (r_S : S → ℝ) (r_A : A → ℝ)
    (a_star a : A) (s : S) :
    let h_star : S → ℝ := fun u ↦ r_S u - P_A a_star ⬝ᵥ r_S
    separableReward r_S r_A s a + ∑ s' : S, separableKernel P_A s a s' * h_star s' =
      separableActionObjective r_S r_A P_A a + h_star s := by
  dsimp only
  simp only [separableReward_apply, separableKernel_apply, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, (hP_A a).sum_eq_one, one_mul, separableActionObjective_apply]
  change r_S s + r_A a + ((P_A a ⬝ᵥ r_S) - (P_A a_star ⬝ᵥ r_S)) =
    (P_A a ⬝ᵥ r_S + r_A a) + (r_S s - P_A a_star ⬝ᵥ r_S)
  ring

/-- For any action $a_0 \in A$, the pair $(P_A(a_0)^\top r_S + r_A(a_0),\, r_S - P_A(a_0)^\top r_S)$
solves the deterministic policy Poisson equation for the constant policy `fun _ ↦ a₀`. -/
theorem isRewardPolicyPoisson_const_separable {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a)) (r_S : S → ℝ) (r_A : A → ℝ) (a₀ : A) :
    IsRewardPolicyPoisson (separableKernel P_A) (separableReward r_S r_A) (fun _ ↦ a₀)
      (separableActionObjective r_S r_A P_A a₀) (fun s ↦ r_S s - P_A a₀ ⬝ᵥ r_S) :=
  fun s ↦ (action_qvalue_separable_bias hP_A r_S r_A a₀ a₀ s).symm

/-- `(separableOptimalGain, separableOptimalBias)` solves the policy Poisson equation for
`separableOptimalPolicy`. -/
theorem isRewardPolicyPoisson_separableOptimal [Fintype A] [Nonempty A] (r_S : S → ℝ)
    (r_A : A → ℝ) {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a)) :
    IsRewardPolicyPoisson (separableKernel P_A) (separableReward r_S r_A)
      (separableOptimalPolicy r_S r_A P_A) (separableOptimalGain r_S r_A P_A)
      (separableOptimalBias r_S r_A P_A) := by
  rw [separableOptimalGain_eq_objective_separableOptimalAction, separableOptimalPolicy_def,
    separableOptimalBias_def]
  exact isRewardPolicyPoisson_const_separable hP_A r_S r_A (separableOptimalAction r_S r_A P_A)

/-- `separableOptimalBias` is centered with respect to the stationary distribution of
`separableOptimalAction`. -/
theorem stationary_dotProduct_separableOptimalBias [Fintype A] [Nonempty A] (r_S : S → ℝ)
    (r_A : A → ℝ) {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a)) :
    P_A (separableOptimalAction r_S r_A P_A) ⬝ᵥ separableOptimalBias r_S r_A P_A = 0 := by
  set a_star := separableOptimalAction r_S r_A P_A
  have hsum : ∑ s : S, P_A a_star s = 1 := (hP_A a_star).sum_eq_one
  change ∑ s : S, P_A a_star s * (r_S s - P_A a_star ⬝ᵥ r_S) = 0
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, dotProduct]
  ring

/-- `separableOptimalBias` coincides exactly with the canonical deviation-matrix bias
`ProbabilityTheory.policyBias` of `separableOptimalPolicy`. -/
theorem separableOptimalBias_eq_policyBias [DecidableEq S] [Fintype A] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hPd : (policyTransitionMatrix (separableKernel P_A)
      (separableOptimalPolicy r_S r_A P_A)).IsUnichain) :
    separableOptimalBias r_S r_A P_A =
      ProbabilityTheory.policyBias (separableReward r_S r_A) hPd := by
  have hPoiss := (isRewardPolicyPoisson_iff_isPolicyPoisson (separableKernel P_A)
    (separableReward r_S r_A) (separableOptimalPolicy r_S r_A P_A)
    (separableOptimalGain r_S r_A P_A) (separableOptimalBias r_S r_A P_A)).mp
    (isRewardPolicyPoisson_separableOptimal r_S r_A hP_A)
  have hdecomp := ProbabilityTheory.eq_policyBias_add_dotProduct_of_isPolicyPoisson hPd hPoiss
  have hstat : ProbabilityTheory.policyStationary hPd =
      P_A (separableOptimalAction r_S r_A P_A) :=
    stationary_const_separableKernel_eq hP_A (separableOptimalAction r_S r_A P_A) hPd
  rw [hdecomp, hstat, stationary_dotProduct_separableOptimalBias r_S r_A hP_A, zero_smul, add_zero]

/-- Gain uniqueness and bias uniqueness up to an additive constant for any solution `(g, h)` of
`IsRewardPolicyPoisson` under `separableOptimalPolicy`. -/
theorem eq_add_const_of_isRewardPolicyPoisson_separable [Fintype A] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a)) {g : ℝ} {h : S → ℝ}
    (hPoiss : IsRewardPolicyPoisson (separableKernel P_A) (separableReward r_S r_A)
      (separableOptimalPolicy r_S r_A P_A) g h) :
    g = separableOptimalGain r_S r_A P_A ∧
      ∃ c : ℝ, ∀ s : S, h s = separableOptimalBias r_S r_A P_A s + c := by
  classical
  exact sub_eq_const_of_isRewardPolicyPoisson
    (isUnichain_const_separableKernel hP_A (separableOptimalAction r_S r_A P_A))
    hPoiss (isRewardPolicyPoisson_separableOptimal r_S r_A hP_A)

/-- Exact vanishing of the Bellman residual `bellmanResidual = 0` for any global maximizer
`a_star` of `separableActionObjective r_S r_A P_A`. -/
theorem bellmanResidual_separable_eq_zero_of_isMaxOn [Fintype A] [Nonempty A] (r_S : S → ℝ)
    (r_A : A → ℝ) {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    {a_star : A} (hmax : IsMaxOn (separableActionObjective r_S r_A P_A) Set.univ a_star) :
    bellmanResidual (separableKernel P_A) (separableReward r_S r_A)
      (separableActionObjective r_S r_A P_A a_star)
      (fun s ↦ r_S s - P_A a_star ⬝ᵥ r_S) = 0 := by
  ext s; rw [bellmanResidual_apply, Pi.zero_apply]
  have hcongr : Finset.univ.sup' Finset.univ_nonempty
      (fun a ↦ separableReward r_S r_A s a +
        ∑ s' : S, separableKernel P_A s a s' * (r_S s' - P_A a_star ⬝ᵥ r_S)) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ separableActionObjective r_S r_A P_A a + (r_S s - P_A a_star ⬝ᵥ r_S)) :=
    Finset.sup'_congr Finset.univ_nonempty rfl fun a _ ↦
      action_qvalue_separable_bias hP_A r_S r_A a_star a s
  rw [hcongr, le_antisymm
    (Finset.sup'_le _ _ fun a _ ↦ add_le_add_left (hmax (Set.mem_univ a)) _)
    (Finset.le_sup' (fun a ↦ separableActionObjective r_S r_A P_A a + (r_S s - P_A a_star ⬝ᵥ r_S))
      (Finset.mem_univ a_star)), sub_self]

/-- Exact vanishing of the Bellman residual `B(g*, h*) = 0` for `(separableOptimalGain,
separableOptimalBias)`. -/
theorem bellmanResidual_separableOptimal_eq_zero [Fintype A] [Nonempty A] (r_S : S → ℝ)
    (r_A : A → ℝ) {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a)) :
    bellmanResidual (separableKernel P_A) (separableReward r_S r_A)
      (separableOptimalGain r_S r_A P_A) (separableOptimalBias r_S r_A P_A) = 0 := by
  rw [separableOptimalGain_eq_objective_separableOptimalAction, separableOptimalBias_def]
  exact bellmanResidual_separable_eq_zero_of_isMaxOn r_S r_A hP_A
    (isMaxOn_separableOptimalAction r_S r_A P_A)

/-- Maximizer-general optimality theorem for totally separable MDPs: for any action $a^*$
maximizing $\pi_a^\top r_S + r_A(a)$ over $A$, the constant stationary policy $s \mapsto a^*$ is
average-optimal over all deterministic stationary, randomized stationary, and nonstationary Markov
strategies, with optimal average reward $g^* = \pi_{a^*}^\top r_S + r_A(a^*)$ and zero Bellman
residual $B(g^*, h^*) = 0$. -/
theorem totallySeparable_optimal_of_isMaxOn [DecidableEq S] [Nonempty S] [Fintype A] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) {a_star : A}
    (hmax : IsMaxOn (separableActionObjective r_S r_A P_A) Set.univ a_star) :
    let hU := isUnichainMDP_separableKernel hP_A hIrr
    let π_star : S → A := fun _ ↦ a_star
    let g_star : ℝ := separableActionObjective r_S r_A P_A a_star
    let h_star : S → ℝ := fun s ↦ r_S s - P_A a_star ⬝ᵥ r_S
    detPolicyAverageReward (separableReward r_S r_A) (hU.isUnichain_deterministic π_star) =
        optimalAverageReward hU (separableReward r_S r_A) ∧
      optimalAverageReward hU (separableReward r_S r_A) =
        Finset.univ.sup' Finset.univ_nonempty
          (fun a ↦ (isUnichain_separableActionMatrix hP_A a).stationary ⬝ᵥ r_S + r_A a) ∧
      optimalAverageReward hU (separableReward r_S r_A) = g_star ∧
      (∀ d : S → A,
        detPolicyAverageReward (separableReward r_S r_A) (hU.isUnichain_deterministic d) ≤
          detPolicyAverageReward (separableReward r_S r_A)
            (hU.isUnichain_deterministic π_star)) ∧
      (∀ (π : Matrix S A ℝ) (hπ : ProbabilityTheory.IsStochasticMatrix π),
        policyAverageReward (separableReward r_S r_A) (hU.isUnichain_stochastic hπ) ≤
          detPolicyAverageReward (separableReward r_S r_A)
            (hU.isUnichain_deterministic π_star)) ∧
      (∀ (σ : ℕ → Matrix S A ℝ), ProbabilityTheory.IsMarkovStrategy σ → ∀ s : S,
        Filter.limsup (fun T : ℕ ↦ (1 / (T : ℝ)) *
          ∑ t ∈ Finset.range T,
            ProbabilityTheory.mdpStrategyTransitionOp (separableKernel P_A) σ t
              (ProbabilityTheory.mdpPolicyCost (separableReward r_S r_A) (σ t)) s)
          Filter.atTop ≤
          detPolicyAverageReward (separableReward r_S r_A)
            (hU.isUnichain_deterministic π_star)) ∧
      bellmanResidual (separableKernel P_A) (separableReward r_S r_A) g_star h_star = 0 ∧
      IsRewardPolicyPoisson (separableKernel P_A) (separableReward r_S r_A)
        π_star g_star h_star := by
  dsimp only
  let hU := isUnichainMDP_separableKernel hP_A hIrr
  let π_star : S → A := fun _ ↦ a_star
  let g_star : ℝ := separableActionObjective r_S r_A P_A a_star
  let h_star : S → ℝ := fun s ↦ r_S s - P_A a_star ⬝ᵥ r_S
  have hres : bellmanResidual (separableKernel P_A) (separableReward r_S r_A) g_star h_star = 0 :=
    bellmanResidual_separable_eq_zero_of_isMaxOn r_S r_A hP_A hmax
  have hg_opt : optimalAverageReward hU (separableReward r_S r_A) = g_star :=
    (eq_optimalAverageReward_of_bellmanResidual_eq_zero hU hres).symm
  have hπ_opt :
      detPolicyAverageReward (separableReward r_S r_A) (hU.isUnichain_deterministic π_star) =
        optimalAverageReward hU (separableReward r_S r_A) :=
    (detPolicyAverageReward_const_separable_eq_objective r_S r_A hP_A a_star
      (hU.isUnichain_deterministic π_star)).trans hg_opt.symm
  have hsup_stat :
      Finset.univ.sup' Finset.univ_nonempty
          (fun a ↦ (isUnichain_separableActionMatrix hP_A a).stationary ⬝ᵥ r_S + r_A a) =
        g_star := by
    rw [Finset.sup'_congr Finset.univ_nonempty rfl fun a _ ↦ by
        rw [stationary_separableActionMatrix_eq hP_A a, ← separableActionObjective_apply],
      ← separableOptimalGain_def, separableOptimalGain_eq_of_isMaxOn r_S r_A P_A hmax]
  refine ⟨hπ_opt, hg_opt.trans hsup_stat.symm, hg_opt,
    fun d ↦ hπ_opt ▸ detPolicyAverageReward_le_optimalAverageReward hU (separableReward r_S r_A) d,
    fun _ hπ ↦ hπ_opt ▸
      policyAverageReward_le_optimalAverageReward hU (separableReward r_S r_A) hπ,
    fun _ hσ s ↦ hπ_opt ▸
      limsup_mdpStrategy_le_optimalAverageReward hU (separableReward r_S r_A) hσ s,
    hres, isRewardPolicyPoisson_const_separable hP_A r_S r_A a_star⟩

/-- Exact constant-policy average-optimality theorem for totally separable MDPs: if for every
action $a \in A$, the rank-one transition matrix $P_A(\cdot \mid a)$ is a probability distribution
inducing an irreducible Markov chain on $S$ with invariant distribution $\pi_a$, then the constant
stationary policy $\pi^*(s) = a^*$ with $a^* = \arg\max_{a \in A} (\pi_a^\top r_S + r_A(a))$ is
globally average-optimal, achieves optimal average reward
$g^* = \max_{a \in A} (\pi_a^\top r_S + r_A(a))$, and together with the centered bias $h^*$ solves
both the average-cost optimality equation $B(g^*, h^*) = 0$ and the policy Poisson equation
(uniquely up to an additive constant). -/
theorem totallySeparable_optimal_policy [DecidableEq S] [Nonempty S] [Fintype A] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) :
    let hU := isUnichainMDP_separableKernel hP_A hIrr
    let π_star := separableOptimalPolicy r_S r_A P_A
    let g_star := separableOptimalGain r_S r_A P_A
    let h_star := separableOptimalBias r_S r_A P_A
    detPolicyAverageReward (separableReward r_S r_A) (hU.isUnichain_deterministic π_star) =
        optimalAverageReward hU (separableReward r_S r_A) ∧
      optimalAverageReward hU (separableReward r_S r_A) =
        Finset.univ.sup' Finset.univ_nonempty
          (fun a ↦ (isUnichain_separableActionMatrix hP_A a).stationary ⬝ᵥ r_S + r_A a) ∧
      optimalAverageReward hU (separableReward r_S r_A) = g_star ∧
      (∀ d : S → A,
        detPolicyAverageReward (separableReward r_S r_A) (hU.isUnichain_deterministic d) ≤
          detPolicyAverageReward (separableReward r_S r_A)
            (hU.isUnichain_deterministic π_star)) ∧
      (∀ (π : Matrix S A ℝ) (hπ : ProbabilityTheory.IsStochasticMatrix π),
        policyAverageReward (separableReward r_S r_A) (hU.isUnichain_stochastic hπ) ≤
          detPolicyAverageReward (separableReward r_S r_A)
            (hU.isUnichain_deterministic π_star)) ∧
      (∀ (σ : ℕ → Matrix S A ℝ), ProbabilityTheory.IsMarkovStrategy σ → ∀ s : S,
        Filter.limsup (fun T : ℕ ↦ (1 / (T : ℝ)) *
          ∑ t ∈ Finset.range T,
            ProbabilityTheory.mdpStrategyTransitionOp (separableKernel P_A) σ t
              (ProbabilityTheory.mdpPolicyCost (separableReward r_S r_A) (σ t)) s)
          Filter.atTop ≤
          detPolicyAverageReward (separableReward r_S r_A)
            (hU.isUnichain_deterministic π_star)) ∧
      bellmanResidual (separableKernel P_A) (separableReward r_S r_A) g_star h_star = 0 ∧
      IsRewardPolicyPoisson (separableKernel P_A) (separableReward r_S r_A)
        π_star g_star h_star ∧
      (∀ g : ℝ, ∀ h : S → ℝ,
        IsRewardPolicyPoisson (separableKernel P_A) (separableReward r_S r_A)
          π_star g h →
        g = g_star ∧ ∃ c : ℝ, ∀ s : S, h s = h_star s + c) := by
  dsimp only
  have hmain := totallySeparable_optimal_of_isMaxOn r_S r_A hP_A hIrr
    (isMaxOn_separableOptimalAction r_S r_A P_A)
  dsimp only at hmain
  rw [← separableOptimalGain_eq_objective_separableOptimalAction] at hmain
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    bellmanResidual (separableKernel P_A) (separableReward r_S r_A)
      (separableOptimalGain r_S r_A P_A) (separableOptimalBias r_S r_A P_A) = 0 ∧
    IsRewardPolicyPoisson (separableKernel P_A) (separableReward r_S r_A)
      (separableOptimalPolicy r_S r_A P_A) (separableOptimalGain r_S r_A P_A)
      (separableOptimalBias r_S r_A P_A) at hmain
  rcases hmain with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
    fun _ _ hPoiss ↦ eq_add_const_of_isRewardPolicyPoisson_separable r_S r_A hP_A hPoiss⟩

/-- Companion formulation of constant-policy optimality parameterized directly by any given family
of stationary distributions $\pi_A : A \to S \to \mathbb{R}$ and any action $a^*$ maximizing
$\pi_a^\top r_S + r_A(a)$. -/
theorem totallySeparable_optimal_of_stationary [DecidableEq S] [Nonempty S] [Fintype A]
    [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) {π_A : A → S → ℝ}
    (hπ_prob : ∀ a, ProbabilityTheory.IsProbDist (π_A a))
    (hπ_stat : ∀ a, ProbabilityTheory.IsStationaryMeasure (separableActionMatrix P_A a) (π_A a))
    {a_star : A} (hmax : ∀ a : A, π_A a ⬝ᵥ r_S + r_A a ≤ π_A a_star ⬝ᵥ r_S + r_A a_star) :
    let hU := isUnichainMDP_separableKernel hP_A hIrr
    let π_star : S → A := fun _ ↦ a_star
    let g_star : ℝ := π_A a_star ⬝ᵥ r_S + r_A a_star
    let h_star : S → ℝ := fun s ↦ r_S s - π_A a_star ⬝ᵥ r_S
    detPolicyAverageReward (separableReward r_S r_A) (hU.isUnichain_deterministic π_star) =
        optimalAverageReward hU (separableReward r_S r_A) ∧
      optimalAverageReward hU (separableReward r_S r_A) = g_star ∧
      bellmanResidual (separableKernel P_A) (separableReward r_S r_A) g_star h_star = 0 ∧
      IsRewardPolicyPoisson (separableKernel P_A) (separableReward r_S r_A)
        π_star g_star h_star := by
  dsimp only
  have hπ_eq : ∀ a : A, π_A a = P_A a := fun a ↦
    eq_of_isStationaryMeasure_separableActionMatrix (hπ_prob a) (hπ_stat a)
  have hmax_P : IsMaxOn (separableActionObjective r_S r_A P_A) Set.univ a_star := fun a _ ↦ by
    change P_A a ⬝ᵥ r_S + r_A a ≤ P_A a_star ⬝ᵥ r_S + r_A a_star
    rw [← hπ_eq a, ← hπ_eq a_star]; exact hmax a
  obtain ⟨h1, _, h3, _, _, _, h7, h8⟩ :=
    totallySeparable_optimal_of_isMaxOn r_S r_A hP_A hIrr hmax_P
  rw [hπ_eq a_star]
  exact ⟨h1, h3, h7, h8⟩

end TotallySeparableOptimality

/-! ### 5. Intended-Domain `Fin 3 × Fin 2` Benchmark and Hypothesis Sharpness -/

section BenchmarkAndSharpness

/-- State-reward vector $(2, 5, -1)$ on `Fin 3` for the concrete totally separable benchmark. -/
def benchmarkStateReward : Fin 3 → ℝ | 0 => 2 | 1 => 5 | 2 => -1

/-- Action-reward vector $(1, 0)$ on `Fin 2`: action `0` gives higher immediate reward, whereas
action `1` concentrates stationary mass on the high-reward state `1`. -/
def benchmarkActionReward : Fin 2 → ℝ | 0 => 1 | 1 => 0

/-- Distinct non-uniform strictly positive transition distributions on `Fin 3` for each action in
`Fin 2`: $(1/2, 1/4, 1/4)$ under action `0` and $(1/6, 2/3, 1/6)$ under action `1`. -/
noncomputable def benchmarkActionDist : Fin 2 → Fin 3 → ℝ
  | 0, 0 => 1 / 2 | 0, 1 => 1 / 4 | 0, 2 => 1 / 4
  | 1, 0 => 1 / 6 | 1, 1 => 2 / 3 | 1, 2 => 1 / 6

/-- Every action distribution in `benchmarkActionDist` is a probability distribution on `Fin 3`. -/
theorem isProbDist_benchmarkActionDist (a : Fin 2) :
    ProbabilityTheory.IsProbDist (benchmarkActionDist a) := by
  rw [ProbabilityTheory.isProbDist_iff]
  exact ⟨fun s ↦ by fin_cases a <;> fin_cases s <;> norm_num [benchmarkActionDist],
    by fin_cases a <;> norm_num [Fin.sum_univ_three, benchmarkActionDist]⟩

/-- Every action matrix induced by `benchmarkActionDist` is irreducible on `Fin 3`. -/
theorem isIrreducible_benchmarkActionDist (a : Fin 2) :
    (separableActionMatrix benchmarkActionDist a).IsIrreducible := by
  rw [isIrreducible_separableActionMatrix_iff (isProbDist_benchmarkActionDist a)]
  intro s'; fin_cases a <;> fin_cases s' <;> norm_num [benchmarkActionDist]

/-- Exact joint intended-domain verification on `Fin 3 × Fin 2`: action `0` yields steady-state
objective `3`, action `1` yields strictly larger optimal gain `7 / 2` despite lower immediate
action reward, `separableOptimalAction = 1`, centered bias is `(-3/2, 3/2, -9/2)`, and the Bellman
residual vanishes identically. -/
theorem benchmark_totallySeparable_verification :
    let hU := isUnichainMDP_separableKernel
      isProbDist_benchmarkActionDist isIrreducible_benchmarkActionDist
    let r_S := benchmarkStateReward
    let r_A := benchmarkActionReward
    let P_A := benchmarkActionDist
    separableActionObjective r_S r_A P_A 0 = 3 ∧
      separableActionObjective r_S r_A P_A 1 = 7 / 2 ∧
      separableOptimalAction r_S r_A P_A = 1 ∧
      separableOptimalGain r_S r_A P_A = 7 / 2 ∧
      optimalAverageReward hU (separableReward r_S r_A) = 7 / 2 ∧
      separableOptimalBias r_S r_A P_A 0 = -3 / 2 ∧
      separableOptimalBias r_S r_A P_A 1 = 3 / 2 ∧
      separableOptimalBias r_S r_A P_A 2 = -9 / 2 ∧
      bellmanResidual (separableKernel P_A) (separableReward r_S r_A)
        (separableOptimalGain r_S r_A P_A) (separableOptimalBias r_S r_A P_A) = 0 := by
  dsimp only
  let hU := isUnichainMDP_separableKernel
    isProbDist_benchmarkActionDist isIrreducible_benchmarkActionDist
  let r_S := benchmarkStateReward; let r_A := benchmarkActionReward; let P_A := benchmarkActionDist
  have hobj0 : separableActionObjective r_S r_A P_A 0 = 3 := by
    norm_num [separableActionObjective_apply, dotProduct, Fin.sum_univ_three,
      r_S, r_A, P_A, benchmarkStateReward, benchmarkActionReward, benchmarkActionDist]
  have hobj1 : separableActionObjective r_S r_A P_A 1 = 7 / 2 := by
    norm_num [separableActionObjective_apply, dotProduct, Fin.sum_univ_three,
      r_S, r_A, P_A, benchmarkStateReward, benchmarkActionReward, benchmarkActionDist]
  have ha_opt : separableOptimalAction r_S r_A P_A = 1 := by
    have hle := separableOptimalAction_le r_S r_A P_A 1
    rcases Fin.exists_fin_two.mp ⟨separableOptimalAction r_S r_A P_A, rfl⟩ with ha | ha
    · exfalso; rw [ha, hobj0, hobj1] at hle; linarith
    · exact ha
  have hgain : separableOptimalGain r_S r_A P_A = 7 / 2 := by
    rw [separableOptimalGain_eq_objective_separableOptimalAction, ha_opt, hobj1]
  have hmain := totallySeparable_optimal_policy r_S r_A
    isProbDist_benchmarkActionDist isIrreducible_benchmarkActionDist
  refine ⟨hobj0, hobj1, ha_opt, hgain, hmain.2.2.1.trans hgain, ?_, ?_, ?_, hmain.2.2.2.2.2.2.1⟩ <;>
    (rw [separableOptimalBias_apply, ha_opt];
     norm_num [dotProduct, Fin.sum_univ_three, r_S, P_A, benchmarkStateReward, benchmarkActionDist])

/-- Sharpness of actionwise irreducibility: on `Fin 2 × Fin 2`, choosing `P_A 0 = (1, 0)` and
`P_A 1 = (0, 1)` leaves each rank-one action matrix unichain, yet the non-constant policy `d = id`
induces the identity matrix `1`, so `separableKernel P_A` is not a unichain MDP. -/
theorem not_isUnichainMDP_separableKernel_without_isIrreducible :
    ∃ P_A : Fin 2 → Fin 2 → ℝ,
      (∀ a, ProbabilityTheory.IsProbDist (P_A a)) ∧
      (∀ a, (separableActionMatrix P_A a).IsUnichain) ∧
      ¬ ProbabilityTheory.IsUnichainMDP (separableKernel P_A) := by
  let P_A : Fin 2 → Fin 2 → ℝ := fun a s' ↦ if a = s' then 1 else 0
  have hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a) := fun a ↦ by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun s' ↦ by fin_cases a <;> fin_cases s' <;> norm_num [P_A],
      by fin_cases a <;> norm_num [Fin.sum_univ_two, P_A]⟩
  refine ⟨P_A, hP_A, isUnichain_separableActionMatrix hP_A, fun hU ↦ ?_⟩
  have hid :
      ProbabilityTheory.mdpPolicyTransitionMatrix (separableKernel P_A)
        (ProbabilityTheory.deterministicPolicyMatrix (id : Fin 2 → Fin 2)) = 1 := by
    ext i j; rw [ProbabilityTheory.mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
    fin_cases i <;> fin_cases j <;> simp [separableKernel_apply, P_A]
  have hUni := hU.isUnichain_deterministic (id : Fin 2 → Fin 2)
  rw [hid] at hUni; exact Matrix.not_isUnichain_one_fin_two.2 hUni

end BenchmarkAndSharpness

end Papers.arxiv_2510_23335
