module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Delattre, Nicolas Fournier, "Markov
   Decision Processes: On the Convergence of the Monte-Carlo First-Visit Algorithm",
   arXiv:2501.08800, https://arxiv.org/abs/2501.08800, DOI: https://doi.org/10.1137/25m1726200.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite Markov Decision Processes, Policies, Trajectory Laws, and Value Functions

This module formalizes Setting 1 and Subsections 2.1–2.2 of Sylvain Delattre and Nicolas Fournier,
*Markov Decision Processes: On the Convergence of the Monte-Carlo First-Visit Algorithm*
(`arXiv:2501.08800`):

1. **Finite MDP setting**: a finite nonempty state space `X`, state-dependent finite nonempty
   action spaces `A x`, state-action pairs `StateAction X A = Σ x : X, A x`, transition laws
   `P : StateAction X A → PMF X`, square-integrable reward distributions
   `S : StateAction X A → X → Measure ℝ`, and discount factor `γ ∈ [0, 1)`.
2. **History-dependent and stationary Markov policies**: `History X A t`, `Policy X A`,
   `SMPolicy X A`, and `smToPolicy`.
3. **Canonical episode trajectory laws**: Ionescu–Tulcea trajectory measures
   `FiniteMDP.episodeLaw x pol` (`ℙ_{x, Π}`) and homogeneous Markov-chain path laws
   `FiniteMDP.episodeLawFromInit ν π` (`ℙ_{ν, π}`) on `EpisodePath X A = ℕ → StateAction X A × ℝ`,
   built on `ProbabilityTheory.Kernel.trajMeasure` and `TauCeti.Probability.markovChainLaw`.
4. **Discounted returns, value functions, `Q`-functions, and `L²` bounds**:
   `FiniteMDP.totalReward`, `FiniteMDP.truncReward`, `FiniteMDP.valuePolicy`,
   `FiniteMDP.truncValuePolicy`, `FiniteMDP.valueSM`, `FiniteMDP.optValue`, `FiniteMDP.qValueSM`,
   `FiniteMDP.optQValue`, uniform Minkowski `L²` bounds, and one-step Markov expectation
   identities.

## Main declarations

* `Papers.arxiv_2501_08800.StateAction`, `Papers.arxiv_2501_08800.EpisodeStep`,
  `Papers.arxiv_2501_08800.EpisodePath`, `Papers.arxiv_2501_08800.History`,
  `Papers.arxiv_2501_08800.Policy`, `Papers.arxiv_2501_08800.SMPolicy`,
  `Papers.arxiv_2501_08800.smToPolicy`, `Papers.arxiv_2501_08800.FiniteMDP`.
* `Papers.arxiv_2501_08800.FiniteMDP.meanReward`,
  `Papers.arxiv_2501_08800.FiniteMDP.instantReward`,
  `Papers.arxiv_2501_08800.FiniteMDP.policyReward`,
  `Papers.arxiv_2501_08800.FiniteMDP.policyTrans`,
  `Papers.arxiv_2501_08800.FiniteMDP.transEval`,
  `Papers.arxiv_2501_08800.FiniteMDP.policyTransEval`,
  `Papers.arxiv_2501_08800.FiniteMDP.secondMomentBound`.
* `Papers.arxiv_2501_08800.FiniteMDP.episodeLaw`,
  `Papers.arxiv_2501_08800.FiniteMDP.episodeLawFromInit`,
  `Papers.arxiv_2501_08800.FiniteMDP.episodeLaw_smToPolicy`.
* `Papers.arxiv_2501_08800.FiniteMDP.totalReward`,
  `Papers.arxiv_2501_08800.FiniteMDP.truncReward`,
  `Papers.arxiv_2501_08800.FiniteMDP.valuePolicy`,
  `Papers.arxiv_2501_08800.FiniteMDP.truncValuePolicy`,
  `Papers.arxiv_2501_08800.FiniteMDP.valueSM`,
  `Papers.arxiv_2501_08800.FiniteMDP.optValue`,
  `Papers.arxiv_2501_08800.FiniteMDP.qValueSM`,
  `Papers.arxiv_2501_08800.FiniteMDP.optQValue`,
  `Papers.arxiv_2501_08800.FiniteMDP.memLp_two_totalReward_episodeLaw`,
  `Papers.arxiv_2501_08800.FiniteMDP.integral_totalReward_sq_le_episodeLawFromInit`,
  `Papers.arxiv_2501_08800.FiniteMDP.tendsto_truncValuePolicy`,
  `Papers.arxiv_2501_08800.FiniteMDP.integral_totalReward_pure`,
  `Papers.arxiv_2501_08800.FiniteMDP.valueSM_eq_policyBellman`.

## Source correspondence

* Setting 1 (`\label{set}`, `\eqref{ttt}`) in `3revision.tex`
  (lines 250–262): `FiniteMDP`, `StateAction`, `FiniteMDP.meanReward`.
* Subsection 2.1 (`\label{mod}`, `\eqref{G}`, `\eqref{vpi}`) in `3revision.tex` (lines 246–312):
  `History`, `Policy`, `SMPolicy`, `smToPolicy`, `FiniteMDP.episodeLaw`, `FiniteMDP.totalReward`,
  `FiniteMDP.valuePolicy`, `FiniteMDP.valueSM`, `FiniteMDP.optValue`.
* Subsection 2.2 (`\label{opol}`, `\eqref{qstar1}`, `\eqref{rpiPpi}`, `\eqref{qpi}`,
  `\eqref{qstar}`) in `3revision.tex` (lines 313–337): `FiniteMDP.instantReward`,
  `FiniteMDP.policyReward`, `FiniteMDP.policyTrans`, `FiniteMDP.transEval`,
  `FiniteMDP.policyTransEval`, `FiniteMDP.qValueSM`, `FiniteMDP.optQValue`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Preorder ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_08800

/-! ### State-action spaces, histories, policies, and Setting 1 -/

/-- The finite set $\mathcal{Z} = \{(x, a) : x \in \mathcal{X},\, a \in \mathcal{A}_x\}$ of
admissible state-action pairs. -/
abbrev StateAction (X : Type*) (A : X → Type*) := Σ x : X, A x

/-- One step $((X_t, A_t), R_t)$ of an episode trajectory (with $R_0 = 0$ at $t = 0$). -/
abbrev EpisodeStep (X : Type*) (A : X → Type*) := StateAction X A × ℝ

/-- Infinite episode trajectory $t \mapsto ((X_t, A_t), R_t)$ on $\mathbb{N}$. -/
abbrev EpisodePath (X : Type*) (A : X → Type*) := ℕ → EpisodeStep X A

/-- The set $\mathcal{B}_t = \{(x_0, a_0, \dots, x_{t-1}, a_{t-1}, x_t)\}$ of admissible
state-action histories of length $t$ ending at state $x_t \in \mathcal{X}$. -/
abbrev History (X : Type*) (A : X → Type*) (t : ℕ) := (Fin t → StateAction X A) × X

/-- A general (history-dependent, randomized) policy $\Pi = (\Pi_t)_{t \ge 0}$, assigning a
probability measure $\Pi_t(h, \cdot)$ on $\mathcal{A}_{x_t}$ to every history $h \in \mathcal{B}_t$
ending at state $x_t$. -/
abbrev Policy (X : Type*) (A : X → Type*) :=
  (t : ℕ) → (h : History X A t) → PMF (A h.2)

/-- A stationary Markov (SM) policy $\pi = (\pi(x, \cdot))_{x \in \mathcal{X}}$, assigning a
probability measure on $\mathcal{A}_x$ to each state $x \in \mathcal{X}$. -/
abbrev SMPolicy (X : Type*) (A : X → Type*) := (x : X) → PMF (A x)

/-- Canonical embedding of a stationary Markov policy into the class of general policies. -/
def smToPolicy {X : Type*} {A : X → Type*} (π : SMPolicy X A) : Policy X A :=
  fun _ h ↦ π h.2

/-- Definitional unfolding of `smToPolicy`. -/
lemma smToPolicy_def {X : Type*} {A : X → Type*} (π : SMPolicy X A) :
    smToPolicy π = fun _ (h : History X A _) ↦ π h.2 := by rfl

/-- Evaluation of `smToPolicy` at time `t` and history `h`. -/
@[simp, grind =] lemma smToPolicy_apply {X : Type*} {A : X → Type*}
    (π : SMPolicy X A) (t : ℕ) (h : History X A t) :
    smToPolicy π t h = π h.2 := by rfl

/-- Initial state-action distribution `(X_0, A_0)` when starting at state `x` and choosing `A_0`
according to the stationary Markov policy `π`. -/
def initStateActionPMF {X : Type*} {A : X → Type*} (x : X) (π : SMPolicy X A) :
    PMF (StateAction X A) :=
  (π x).map fun a ↦ ⟨x, a⟩

/-- Definitional unfolding of `initStateActionPMF`. -/
lemma initStateActionPMF_def {X : Type*} {A : X → Type*} (x : X) (π : SMPolicy X A) :
    initStateActionPMF x π = (π x).map fun a ↦ ⟨x, a⟩ := by rfl

/-- Evaluation of `initStateActionPMF x π` at a pair `⟨x, a⟩`. -/
@[simp] lemma initStateActionPMF_apply_self {X : Type*} {A : X → Type*}
    (x : X) (π : SMPolicy X A) (a : A x) :
    initStateActionPMF x π ⟨x, a⟩ = π x a := by
  classical
  rw [initStateActionPMF_def, PMF.map_apply]
  refine (tsum_congr fun b ↦ ?_).trans (tsum_ite_eq a (π x))
  by_cases hba : b = a
  · subst hba; simp
  · have hne : (⟨x, a⟩ : StateAction X A) ≠ ⟨x, b⟩ := fun h ↦
      hba (eq_of_heq (Sigma.mk.inj h).2).symm
    rw [ite_eq_right hne, ite_eq_right hba]

/-- Evaluation of `initStateActionPMF x π` at a pair with first coordinate `y ≠ x`. -/
lemma initStateActionPMF_apply_of_ne {X : Type*} {A : X → Type*}
    {x y : X} (hxy : y ≠ x) (π : SMPolicy X A) (a : A y) :
    initStateActionPMF x π ⟨y, a⟩ = 0 := by
  classical
  rw [initStateActionPMF_def, PMF.map_apply]
  refine (tsum_congr fun b ↦ ?_).trans tsum_zero
  exact ite_eq_right fun h ↦ hxy (Sigma.mk.inj h).1

/-- Nonemptiness of `StateAction X A` given `[Nonempty X]` and `[∀ x, Nonempty (A x)]`. -/
lemma nonempty_stateAction {X : Type*} {A : X → Type*}
    [Nonempty X] [∀ x, Nonempty (A x)] : Nonempty (StateAction X A) :=
  let ⟨x⟩ := ‹Nonempty X›
  let ⟨a⟩ := ‹∀ x, Nonempty (A x)› x
  ⟨⟨x, a⟩⟩

/-- Nonemptiness of `Finset.univ` on `StateAction X A × X`. -/
lemma univ_nonempty_stateAction_prod {X : Type*} {A : X → Type*}
    [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)] :
    (Finset.univ : Finset (StateAction X A × X)).Nonempty := by
  obtain ⟨z⟩ := nonempty_stateAction (X := X) (A := A)
  obtain ⟨y⟩ := (inferInstance : Nonempty X)
  exact ⟨(z, y), Finset.mem_univ _⟩

/-- A finite discounted Markov decision process with state-dependent finite action sets and
square-integrable real reward distributions (Setting 1). -/
structure FiniteMDP (X : Type*) (A : X → Type*)
    [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)] where
  /-- Transition probability mass function $P(x, a, \cdot)$ on $\mathcal{X}$. -/
  P : StateAction X A → PMF X
  /-- Reward probability distribution $S(x, a, y, \cdot)$ on $\mathbb{R}$. -/
  S : StateAction X A → X → Measure ℝ
  /-- Each reward distribution $S(x, a, y, \cdot)$ is a probability measure. -/
  isProb_S : ∀ z y, IsProbabilityMeasure (S z y)
  /-- Each reward distribution has finite second moment
  $\int_{\mathbb{R}} r^2\,S(x,a,y,dr) < \infty$. -/
  sq_integrable_S : ∀ z y, Integrable (fun r : ℝ ↦ r ^ 2) (S z y)
  /-- Discount factor $\gamma \in [0, 1)$. -/
  γ : ℝ
  /-- Nonnegativity $0 \le \gamma$. -/
  γ_nonneg : 0 ≤ γ
  /-- Strict upper bound $\gamma < 1$. -/
  γ_lt_one : γ < 1

/-! ### Private finite-sum measure helpers -/

section MeasureSumHelpers

private lemma pmf_sum_eq_one {ι : Type*} [Fintype ι] (p : PMF ι) : ∑ i : ι, p i = 1 :=
  (tsum_fintype fun i ↦ p i).symm.trans p.tsum_coe

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, ν i) t = ∑ i ∈ s, ν i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma integrable_finset_sum_measure_aux {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} {ν : ι → Measure α} {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (ν i)) :
    Integrable f (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure_aux {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} {ν : ι → Measure α} {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (ν i)) :
    ∫ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ x, f x ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, integral_add_measure (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_measure_aux fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma lintegral_finset_sum_measure_aux {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫⁻ x, f x ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

end MeasureSumHelpers

/-! ### Mean rewards, transition operators, and second-moment bounds -/

section RewardsAndOperators

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  (M : FiniteMDP X A)

/-- Every reward distribution `M.S z y` has `id ∈ L²(M.S z y)`. -/
theorem FiniteMDP.memLp_two_id_S (z : StateAction X A) (y : X) :
    MemLp (id : ℝ → ℝ) 2 (M.S z y) := by
  have _ : IsProbabilityMeasure (M.S z y) := M.isProb_S z y
  exact (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (M.sq_integrable_S z y)

/-- Every reward distribution `M.S z y` has integrable identity function. -/
theorem FiniteMDP.integrable_id_S (z : StateAction X A) (y : X) :
    Integrable (id : ℝ → ℝ) (M.S z y) := by
  have _ : IsProbabilityMeasure (M.S z y) := M.isProb_S z y
  exact (M.memLp_two_id_S z y).integrable one_le_two

/-- Mean reward $g(x, a, y) = \int_{\mathbb{R}} r\,S(x, a, y, dr)$ given transition
$(x, a) \to y$. -/
def FiniteMDP.meanReward (z : StateAction X A) (y : X) : ℝ :=
  ∫ r, r ∂(M.S z y)

/-- Definitional unfolding of `FiniteMDP.meanReward`. -/
lemma FiniteMDP.meanReward_def (z : StateAction X A) (y : X) :
    M.meanReward z y = ∫ r, r ∂(M.S z y) := by rfl

/-- Mean instantaneous reward $r(x, a) = \sum_{y \in \mathcal{X}} P(x, a, y)\,g(x, a, y)$. -/
def FiniteMDP.instantReward (z : StateAction X A) : ℝ :=
  ∑ y : X, (M.P z y).toReal * M.meanReward z y

/-- Definitional unfolding of `FiniteMDP.instantReward`. -/
lemma FiniteMDP.instantReward_def (z : StateAction X A) :
    M.instantReward z = ∑ y : X, (M.P z y).toReal * M.meanReward z y := by rfl

/-- Mean instantaneous reward $r_\pi(x) = \sum_{a \in \mathcal{A}_x} r(x, a)\,\pi(x, a)$ under a
stationary Markov policy $\pi$. -/
def FiniteMDP.policyReward (π : SMPolicy X A) (x : X) : ℝ :=
  ∑ a : A x, M.instantReward ⟨x, a⟩ * (π x a).toReal

/-- Definitional unfolding of `FiniteMDP.policyReward`. -/
lemma FiniteMDP.policyReward_def (π : SMPolicy X A) (x : X) :
    M.policyReward π x = ∑ a : A x, M.instantReward ⟨x, a⟩ * (π x a).toReal := by rfl

/-- State-to-state transition probability
$P_\pi(x, y) = \sum_{a \in \mathcal{A}_x} P(x, a, y)\,\pi(x, a)$ under a stationary Markov
policy $\pi$. -/
def FiniteMDP.policyTrans (π : SMPolicy X A) (x y : X) : ℝ :=
  ∑ a : A x, (M.P ⟨x, a⟩ y).toReal * (π x a).toReal

/-- Definitional unfolding of `FiniteMDP.policyTrans`. -/
lemma FiniteMDP.policyTrans_def (π : SMPolicy X A) (x y : X) :
    M.policyTrans π x y = ∑ a : A x, (M.P ⟨x, a⟩ y).toReal * (π x a).toReal := by rfl

/-- Expected continuation value $Pf(x, a) = \sum_{y \in \mathcal{X}} P(x, a, y)\,f(y)$. -/
def FiniteMDP.transEval (f : X → ℝ) (z : StateAction X A) : ℝ :=
  ∑ y : X, (M.P z y).toReal * f y

/-- Definitional unfolding of `FiniteMDP.transEval`. -/
lemma FiniteMDP.transEval_def (f : X → ℝ) (z : StateAction X A) :
    M.transEval f z = ∑ y : X, (M.P z y).toReal * f y := by rfl

/-- Policy transition operator $P_\pi f(x) = \sum_{y \in \mathcal{X}} P_\pi(x, y)\,f(y)$. -/
def FiniteMDP.policyTransEval (π : SMPolicy X A) (f : X → ℝ) (x : X) : ℝ :=
  ∑ y : X, M.policyTrans π x y * f y

/-- Definitional unfolding of `FiniteMDP.policyTransEval`. -/
lemma FiniteMDP.policyTransEval_def (π : SMPolicy X A) (f : X → ℝ) (x : X) :
    M.policyTransEval π f x = ∑ y : X, M.policyTrans π x y * f y := by rfl

/-- Nonnegativity of `M.policyTrans π x y`. -/
lemma FiniteMDP.policyTrans_nonneg (π : SMPolicy X A) (x y : X) :
    0 ≤ M.policyTrans π x y :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Each row of `M.policyTrans π` sums to `1`. -/
@[simp] lemma FiniteMDP.sum_policyTrans_eq_one (π : SMPolicy X A) (x : X) :
    ∑ y : X, M.policyTrans π x y = 1 := by
  simp_rw [FiniteMDP.policyTrans_def]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, PMF.sum_toReal_eq_one]

/-- Averaging `M.transEval f ⟨x, a⟩` over `π x` gives `M.policyTransEval π f x`. -/
lemma FiniteMDP.policyTransEval_eq_sum_transEval (π : SMPolicy X A) (f : X → ℝ) (x : X) :
    M.policyTransEval π f x = ∑ a : A x, (π x a).toReal * M.transEval f ⟨x, a⟩ := by
  simp_rw [FiniteMDP.policyTransEval_def, FiniteMDP.policyTrans_def, FiniteMDP.transEval_def,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Uniform second-moment upper bound
$K = \max_{(x, a) \in \mathcal{Z},\, y \in \mathcal{X}} \int_{\mathbb{R}} r^2\,S(x, a, y, dr)$. -/
def FiniteMDP.secondMomentBound : ℝ :=
  Finset.univ.sup' (univ_nonempty_stateAction_prod (X := X) (A := A))
    fun p : StateAction X A × X ↦ ∫ r, r ^ 2 ∂(M.S p.1 p.2)

/-- Definitional unfolding of `FiniteMDP.secondMomentBound`. -/
lemma FiniteMDP.secondMomentBound_def :
    M.secondMomentBound =
      Finset.univ.sup' (univ_nonempty_stateAction_prod (X := X) (A := A))
        fun p : StateAction X A × X ↦ ∫ r, r ^ 2 ∂(M.S p.1 p.2) := by rfl

/-- Each reward distribution has second moment bounded by `M.secondMomentBound`. -/
lemma FiniteMDP.integral_sq_S_le_secondMomentBound (z : StateAction X A) (y : X) :
    ∫ r, r ^ 2 ∂(M.S z y) ≤ M.secondMomentBound := by
  rw [FiniteMDP.secondMomentBound_def]
  exact Finset.le_sup' (f := fun p : StateAction X A × X ↦ ∫ r, r ^ 2 ∂(M.S p.1 p.2))
    (Finset.mem_univ (z, y))

/-- Nonnegativity of `M.secondMomentBound`. -/
lemma FiniteMDP.secondMomentBound_nonneg : 0 ≤ M.secondMomentBound := by
  obtain ⟨z⟩ := nonempty_stateAction (X := X) (A := A)
  obtain ⟨y⟩ := (inferInstance : Nonempty X)
  exact (integral_nonneg fun r ↦ sq_nonneg r).trans (M.integral_sq_S_le_secondMomentBound z y)

/-- Uniform absolute mean-reward bound
$\|g\|_\infty = \max_{(x, a) \in \mathcal{Z},\, y \in \mathcal{X}} |g(x, a, y)|$. -/
def FiniteMDP.meanRewardBound : ℝ :=
  Finset.univ.sup' (univ_nonempty_stateAction_prod (X := X) (A := A))
    fun p : StateAction X A × X ↦ |M.meanReward p.1 p.2|

/-- Definitional unfolding of `FiniteMDP.meanRewardBound`. -/
lemma FiniteMDP.meanRewardBound_def :
    M.meanRewardBound =
      Finset.univ.sup' (univ_nonempty_stateAction_prod (X := X) (A := A))
        fun p : StateAction X A × X ↦ |M.meanReward p.1 p.2| := by rfl

/-- Every `|M.meanReward z y|` is bounded by `M.meanRewardBound`. -/
lemma FiniteMDP.abs_meanReward_le_meanRewardBound (z : StateAction X A) (y : X) :
    |M.meanReward z y| ≤ M.meanRewardBound := by
  rw [FiniteMDP.meanRewardBound_def]
  exact Finset.le_sup' (f := fun p : StateAction X A × X ↦ |M.meanReward p.1 p.2|)
    (Finset.mem_univ (z, y))

/-- Nonnegativity of `M.meanRewardBound`. -/
lemma FiniteMDP.meanRewardBound_nonneg : 0 ≤ M.meanRewardBound := by
  obtain ⟨z⟩ := nonempty_stateAction (X := X) (A := A)
  obtain ⟨y⟩ := (inferInstance : Nonempty X)
  exact (abs_nonneg _).trans (M.abs_meanReward_le_meanRewardBound z y)

/-- Strict positivity of `1 - M.γ`. -/
lemma FiniteMDP.one_sub_γ_pos : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one

/-- Cauchy–Schwarz bound `∫ |r| dS(z, y) ≤ √K`. -/
lemma FiniteMDP.integral_abs_S_le_sqrt_secondMomentBound (z : StateAction X A) (y : X) :
    ∫ r, |r| ∂(M.S z y) ≤ Real.sqrt M.secondMomentBound := by
  have _ : IsProbabilityMeasure (M.S z y) := M.isProb_S z y
  have habs2 : MemLp (fun r : ℝ ↦ |r|) (ENNReal.ofReal 2) (M.S z y) := by
    rw [ENNReal.ofReal_ofNat]
    exact (M.memLp_two_id_S z y).abs
  have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two (ae_of_all _ fun _ : ℝ ↦ zero_le_one)
    (ae_of_all _ fun r : ℝ ↦ abs_nonneg r) (memLp_const 1) habs2
  simp only [one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one,
    Real.one_rpow, Real.rpow_two, sq_abs] at h1
  rw [← Real.sqrt_eq_rpow] at h1
  exact h1.trans (Real.sqrt_le_sqrt (M.integral_sq_S_le_secondMomentBound z y))

/-- Total discounted return $G = \sum_{t \in \mathbb{N}} \gamma^t R_{t+1}$ along an episode path. -/
def FiniteMDP.totalReward (w : EpisodePath X A) : ℝ :=
  ∑' t : ℕ, M.γ ^ t * (w (t + 1)).2

/-- Definitional unfolding of `FiniteMDP.totalReward`. -/
lemma FiniteMDP.totalReward_def (w : EpisodePath X A) :
    M.totalReward w = ∑' t : ℕ, M.γ ^ t * (w (t + 1)).2 := by rfl

/-- Finite-horizon truncated discounted return $G_N = \sum_{t=0}^{N-1} \gamma^t R_{t+1}$. -/
def FiniteMDP.truncReward (N : ℕ) (w : EpisodePath X A) : ℝ :=
  ∑ t ∈ Finset.range N, M.γ ^ t * (w (t + 1)).2

/-- Definitional unfolding of `FiniteMDP.truncReward`. -/
lemma FiniteMDP.truncReward_def (N : ℕ) (w : EpisodePath X A) :
    M.truncReward N w = ∑ t ∈ Finset.range N, M.γ ^ t * (w (t + 1)).2 := by rfl

/-- One-step shift decomposition `G(w) = R_1(w) + γ G(shift w)` whenever the discounted reward
series is summable. -/
lemma FiniteMDP.totalReward_eq_add_mul_shift {w : EpisodePath X A}
    (hw : Summable fun t : ℕ ↦ M.γ ^ t * (w (t + 1)).2) :
    M.totalReward w = (w 1).2 + M.γ * M.totalReward (shift (EpisodeStep X A) w) := by
  rw [FiniteMDP.totalReward_def, hw.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, Nat.zero_add, FiniteMDP.totalReward_def, shift_apply,
    pow_succ', mul_assoc, tsum_mul_left]

end RewardsAndOperators

/-! ### Canonical episode trajectory laws -/

section EpisodeMeasurability

private lemma measurable_pairStep {X : Type*} {A : X → Type*}
    [∀ x, MeasurableSpace (A x)] (z : StateAction X A) :
    Measurable (fun r : ℝ ↦ (z, r)) :=
  measurable_const.prodMk measurable_id

/-- Discrete measurable space structure on `StateAction X A` when each `A x` is discrete. -/
lemma discreteMeasurableSpace_stateAction {X : Type*} {A : X → Type*}
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)] :
    DiscreteMeasurableSpace (StateAction X A) :=
  ⟨fun s ↦ by
    change MeasurableSet[⨅ x : X, MeasurableSpace.map (Sigma.mk x) _] s
    rw [MeasurableSpace.measurableSet_iInf]
    intro x
    exact @MeasurableSet.of_discrete (A x) _ _ (Sigma.mk x ⁻¹' s)⟩

/-- Initial distribution of `((X_0, A_0), 0)` from a PMF `ν` on `StateAction X A`. -/
def initFromPMF {X : Type*} {A : X → Type*}
    [Fintype X] [∀ x, Fintype (A x)] [∀ x, MeasurableSpace (A x)]
    (ν : PMF (StateAction X A)) : Measure (EpisodeStep X A) :=
  ∑ z : StateAction X A, ν z • Measure.dirac (z, (0 : ℝ))

/-- Definitional unfolding of `initFromPMF`. -/
lemma initFromPMF_def {X : Type*} {A : X → Type*}
    [Fintype X] [∀ x, Fintype (A x)] [∀ x, MeasurableSpace (A x)]
    (ν : PMF (StateAction X A)) :
    initFromPMF ν = ∑ z : StateAction X A, ν z • Measure.dirac (z, (0 : ℝ)) := by rfl

/-- Evaluation of `initFromPMF ν` on any measurable set. -/
lemma initFromPMF_apply {X : Type*} {A : X → Type*}
    [Fintype X] [∀ x, Fintype (A x)] [∀ x, MeasurableSpace (A x)]
    (ν : PMF (StateAction X A)) {s : Set (EpisodeStep X A)} (hs : MeasurableSet s) :
    initFromPMF ν s = ∑ z : StateAction X A, ν z * s.indicator 1 (z, (0 : ℝ)) := by
  rw [initFromPMF_def, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]

/-- Every `initFromPMF ν` is a probability measure. -/
theorem isProbabilityMeasure_initFromPMF {X : Type*} {A : X → Type*}
    [Fintype X] [∀ x, Fintype (A x)] [∀ x, MeasurableSpace (A x)]
    (ν : PMF (StateAction X A)) :
    IsProbabilityMeasure (initFromPMF ν) := by
  refine ⟨?_⟩
  rw [initFromPMF_apply ν MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  exact pmf_sum_eq_one ν

/-- `initFromPMF (PMF.pure z)` is the Dirac mass at `(z, 0)`. -/
@[simp] lemma initFromPMF_pure {X : Type*} {A : X → Type*}
    [Fintype X] [∀ x, Fintype (A x)] [∀ x, MeasurableSpace (A x)]
    (z : StateAction X A) :
    initFromPMF (PMF.pure z) = Measure.dirac (z, (0 : ℝ)) := by
  classical
  ext s hs
  rw [initFromPMF_apply (PMF.pure z) hs, Measure.dirac_apply' _ hs]
  have h : ∀ z' : StateAction X A,
      PMF.pure z z' * s.indicator 1 (z', (0 : ℝ)) =
        if z' = z then s.indicator 1 (z, (0 : ℝ)) else 0 := fun z' ↦ by
    by_cases hz : z' = z
    · subst hz; simp [PMF.pure_apply]
    · simp [PMF.pure_apply, hz]
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Initial step measure `((X_0, A_0), 0)` when starting from `x` under policy `pol`. -/
def initMeasure {X : Type*} {A : X → Type*}
    [Fintype X] [∀ x, Fintype (A x)] [∀ x, MeasurableSpace (A x)]
    (x : X) (pol : Policy X A) : Measure (EpisodeStep X A) :=
  initFromPMF ((pol 0 (Fin.elim0, x)).map fun a ↦ ⟨x, a⟩)

/-- Definitional unfolding of `initMeasure`. -/
lemma initMeasure_def {X : Type*} {A : X → Type*}
    [Fintype X] [∀ x, Fintype (A x)] [∀ x, MeasurableSpace (A x)]
    (x : X) (pol : Policy X A) :
    initMeasure x pol = initFromPMF ((pol 0 (Fin.elim0, x)).map fun a ↦ ⟨x, a⟩) := by rfl

/-- `initMeasure x pol` is a probability measure. -/
theorem isProbabilityMeasure_initMeasure {X : Type*} {A : X → Type*}
    [Fintype X] [∀ x, Fintype (A x)] [∀ x, MeasurableSpace (A x)]
    (x : X) (pol : Policy X A) :
    IsProbabilityMeasure (initMeasure x pol) :=
  isProbabilityMeasure_initFromPMF _

/-- Measurability of `M.totalReward`. -/
lemma FiniteMDP.measurable_totalReward {X : Type*} {A : X → Type*}
    [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
    [∀ x, MeasurableSpace (A x)] (M : FiniteMDP X A) :
    Measurable M.totalReward :=
  Measurable.tsum fun t ↦
    measurable_const.mul (measurable_snd.comp (measurable_pi_apply (t + 1)))

/-- Measurability of `M.truncReward N`. -/
lemma FiniteMDP.measurable_truncReward {X : Type*} {A : X → Type*}
    [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
    [∀ x, MeasurableSpace (A x)] (M : FiniteMDP X A) (N : ℕ) :
    Measurable (M.truncReward N) :=
  Finset.measurable_sum _ fun t _ ↦
    measurable_const.mul (measurable_snd.comp (measurable_pi_apply (t + 1)))

end EpisodeMeasurability

section StepDistribution

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  [∀ x, MeasurableSpace (A x)]
  (M : FiniteMDP X A)

/-- Single-step joint distribution of `((X_{t+1}, A_{t+1}), R_{t+1})` given current state-action
pair `z = (X_t, A_t)` and next-state action rule `act : (y : X) → PMF (A y)`. -/
def FiniteMDP.stepDistFrom (z : StateAction X A) (act : (y : X) → PMF (A y)) :
    Measure (EpisodeStep X A) :=
  ∑ z' : StateAction X A,
    (M.P z z'.1 * act z'.1 z'.2) • (M.S z z'.1).map (fun r : ℝ ↦ (z', r))

/-- Definitional unfolding of `FiniteMDP.stepDistFrom`. -/
lemma FiniteMDP.stepDistFrom_def (z : StateAction X A) (act : (y : X) → PMF (A y)) :
    M.stepDistFrom z act =
      ∑ z' : StateAction X A,
        (M.P z z'.1 * act z'.1 z'.2) • (M.S z z'.1).map (fun r : ℝ ↦ (z', r)) := by rfl

/-- Evaluation of `M.stepDistFrom z act` on any measurable set. -/
lemma FiniteMDP.stepDistFrom_apply (z : StateAction X A) (act : (y : X) → PMF (A y))
    {s : Set (EpisodeStep X A)} (hs : MeasurableSet s) :
    M.stepDistFrom z act s =
      ∑ z' : StateAction X A,
        M.P z z'.1 * act z'.1 z'.2 * M.S z z'.1 ((fun r : ℝ ↦ (z', r)) ⁻¹' s) := by
  rw [FiniteMDP.stepDistFrom_def, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_pairStep z') hs]

/-- Every one-step distribution `M.stepDistFrom z act` is a probability measure. -/
theorem FiniteMDP.isProbabilityMeasure_stepDistFrom
    (z : StateAction X A) (act : (y : X) → PMF (A y)) :
    IsProbabilityMeasure (M.stepDistFrom z act) := by
  refine ⟨?_⟩
  rw [M.stepDistFrom_apply z act MeasurableSet.univ]
  have h1 : ∀ z' : StateAction X A, M.S z z'.1 Set.univ = 1 := fun z' ↦
    @measure_univ _ _ (M.S z z'.1) (M.isProb_S z z'.1)
  simp_rw [Set.preimage_univ, h1, mul_one]
  rw [Fintype.sum_sigma]
  have hrow : ∀ y : X, ∑ a : A y, M.P z y * act y a = M.P z y := fun y ↦ by
    rw [← Finset.mul_sum, pmf_sum_eq_one, mul_one]
  simp_rw [hrow]
  exact pmf_sum_eq_one (M.P z)

/-- Integrability and exact evaluation of integrals against `M.stepDistFrom z act`. -/
theorem FiniteMDP.integrable_and_integral_stepDistFrom
    (z : StateAction X A) (act : (y : X) → PMF (A y))
    {f : EpisodeStep X A → ℝ} (hf_meas : Measurable f)
    (hf : ∀ z' : StateAction X A, Integrable (fun r : ℝ ↦ f (z', r)) (M.S z z'.1)) :
    Integrable f (M.stepDistFrom z act) ∧
      ∫ p, f p ∂(M.stepDistFrom z act) =
        ∑ y : X, (M.P z y).toReal *
          ∑ a : A y, (act y a).toReal * ∫ r, f (⟨y, a⟩, r) ∂(M.S z y) := by
  have hmap : ∀ z' : StateAction X A,
      Integrable f ((M.S z z'.1).map (fun r : ℝ ↦ (z', r))) := fun z' ↦
    (integrable_map_measure hf_meas.aestronglyMeasurable (measurable_pairStep z').aemeasurable).2
      (hf z')
  have hterm : ∀ z' : StateAction X A,
      Integrable f ((M.P z z'.1 * act z'.1 z'.2) • (M.S z z'.1).map (fun r : ℝ ↦ (z', r))) :=
    fun z' ↦ (hmap z').smul_measure
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
  refine ⟨?_, ?_⟩
  · rw [FiniteMDP.stepDistFrom_def]
    exact integrable_finset_sum_measure_aux fun z' _ ↦ hterm z'
  · rw [FiniteMDP.stepDistFrom_def, integral_finset_sum_measure_aux (fun z' _ ↦ hterm z'),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_mul, smul_eq_mul, mul_assoc,
      integral_map (measurable_pairStep ⟨y, a⟩).aemeasurable hf_meas.aestronglyMeasurable]

end StepDistribution

section EpisodeLaws

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
  (M : FiniteMDP X A)

/-- History-dependent transition kernel at step `n` for a general policy `pol`. -/
def FiniteMDP.policyStepKernel (pol : Policy X A) (n : ℕ) :
    Kernel ((i : Finset.Iic n) → EpisodeStep X A) (EpisodeStep X A) :=
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  Kernel.ofFunOfCountable
    (fun (v : Fin (n + 1) → StateAction X A) ↦
      M.stepDistFrom (v (Fin.last n)) fun y ↦ pol (n + 1) (v, y))
    |>.comap
      (fun (u : (i : Finset.Iic n) → EpisodeStep X A) (i : Fin (n + 1)) ↦
        (u ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩).1)
      (measurable_pi_iff.mpr fun _ ↦ measurable_fst.comp (measurable_pi_apply _))

/-- `M.policyStepKernel pol n` is a Markov kernel. -/
theorem FiniteMDP.isMarkovKernel_policyStepKernel (pol : Policy X A) (n : ℕ) :
    IsMarkovKernel (M.policyStepKernel pol n) := by
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  have _ : IsMarkovKernel
      (Kernel.ofFunOfCountable (fun (v : Fin (n + 1) → StateAction X A) ↦
        M.stepDistFrom (v (Fin.last n)) fun y ↦ pol (n + 1) (v, y))) :=
    ⟨fun v ↦ M.isProbabilityMeasure_stepDistFrom (v (Fin.last n)) fun y ↦ pol (n + 1) (v, y)⟩
  unfold FiniteMDP.policyStepKernel
  infer_instance

/-- Evaluation of `M.policyStepKernel pol n` at a prefix `u`. -/
lemma FiniteMDP.policyStepKernel_apply (pol : Policy X A) (n : ℕ)
    (u : (i : Finset.Iic n) → EpisodeStep X A) :
    M.policyStepKernel pol n u =
      M.stepDistFrom (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).1
        (fun y ↦ pol (n + 1)
          (fun i : Fin (n + 1) ↦ (u ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩).1, y)) := by
  rfl

/-- Canonical episode path law $\mathbb{P}_{x, \Pi}$ on `EpisodePath X A` for starting state `x`
and general policy `pol`, constructed via Mathlib's Ionescu–Tulcea `Kernel.trajMeasure`. -/
def FiniteMDP.episodeLaw (x : X) (pol : Policy X A) : Measure (EpisodePath X A) :=
  have _ : ∀ n, IsMarkovKernel (M.policyStepKernel pol n) := M.isMarkovKernel_policyStepKernel pol
  Kernel.trajMeasure (X := fun _ ↦ EpisodeStep X A) (initMeasure x pol) (M.policyStepKernel pol)

/-- Definitional unfolding of `FiniteMDP.episodeLaw`. -/
lemma FiniteMDP.episodeLaw_def (x : X) (pol : Policy X A) :
    M.episodeLaw x pol =
      @Kernel.trajMeasure (fun _ ↦ EpisodeStep X A) _ (initMeasure x pol)
        (M.policyStepKernel pol) (M.isMarkovKernel_policyStepKernel pol) := by rfl

/-- `M.episodeLaw x pol` is a probability measure. -/
theorem FiniteMDP.isProbabilityMeasure_episodeLaw (x : X) (pol : Policy X A) :
    IsProbabilityMeasure (M.episodeLaw x pol) := by
  have _ : ∀ n, IsMarkovKernel (M.policyStepKernel pol n) := M.isMarkovKernel_policyStepKernel pol
  have _ : IsProbabilityMeasure (initMeasure x pol) := isProbabilityMeasure_initMeasure x pol
  unfold FiniteMDP.episodeLaw
  infer_instance

/-- The time-0 marginal of `M.episodeLaw x pol` is `initMeasure x pol`. -/
theorem FiniteMDP.episodeLaw_map_eval_zero (x : X) (pol : Policy X A) :
    (M.episodeLaw x pol).map (fun w : EpisodePath X A ↦ w 0) = initMeasure x pol := by
  have _ : ∀ n, IsMarkovKernel (M.policyStepKernel pol n) := M.isMarkovKernel_policyStepKernel pol
  let eq0 : ((i : Finset.Iic 0) → EpisodeStep X A) ≃ᵐ EpisodeStep X A :=
    MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ EpisodeStep X A)
  rw [show (fun w : EpisodePath X A ↦ w 0) = eq0 ∘ frestrictLe 0 from rfl,
    ← Measure.map_map eq0.measurable (measurable_frestrictLe 0)]
  have hmap0 : (M.episodeLaw x pol).map (frestrictLe 0) = (initMeasure x pol).map eq0.symm := by
    unfold FiniteMDP.episodeLaw
    rw [Kernel.trajMeasure, Measure.map_bind (Kernel.aemeasurable _)
      (measurable_frestrictLe 0).aemeasurable]
    have hpart : (fun u : (i : Finset.Iic 0) → EpisodeStep X A ↦
        Measure.map (frestrictLe 0)
          (Kernel.traj (X := fun _ ↦ EpisodeStep X A) (M.policyStepKernel pol) 0 u)) =
        fun u ↦ Measure.dirac u := funext fun u ↦ by
      rw [Kernel.traj_map_frestrictLe_apply (X := fun _ ↦ EpisodeStep X A)
        (κ := M.policyStepKernel pol) 0 0 u, Kernel.partialTraj_self, Kernel.id_apply]
    rw [hpart]
    ext s hs
    rw [Measure.bind_apply hs Measure.measurable_dirac.aemeasurable]
    simp_rw [Measure.dirac_apply' _ hs]
    exact lintegral_indicator_one hs
  rw [hmap0, Measure.map_map eq0.measurable eq0.symm.measurable]
  simp [Function.comp_def]

/-- Stationary Markov one-step transition kernel on `EpisodeStep X A` induced by an SM policy `π`.
It depends only on the current state-action pair `z` (and not on the previous reward). -/
def FiniteMDP.smStepKernel (π : SMPolicy X A) :
    Kernel (EpisodeStep X A) (EpisodeStep X A) :=
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  (Kernel.ofFunOfCountable (fun z : StateAction X A ↦ M.stepDistFrom z π)).comap
    Prod.fst measurable_fst

/-- `M.smStepKernel π` is a Markov kernel. -/
theorem FiniteMDP.isMarkovKernel_smStepKernel (π : SMPolicy X A) :
    IsMarkovKernel (M.smStepKernel π) := by
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  have _ : IsMarkovKernel
      (Kernel.ofFunOfCountable (fun z : StateAction X A ↦ M.stepDistFrom z π)) :=
    ⟨fun z ↦ M.isProbabilityMeasure_stepDistFrom z π⟩
  unfold FiniteMDP.smStepKernel
  infer_instance

/-- Evaluation of `M.smStepKernel π` at `(z, r)`. -/
@[simp] lemma FiniteMDP.smStepKernel_apply (π : SMPolicy X A) (p : EpisodeStep X A) :
    M.smStepKernel π p = M.stepDistFrom p.1 π := by rfl

/-- Canonical episode path law $\mathbb{P}_{\nu, \pi}$ starting from `(X_0, A_0) ~ ν` under a
stationary Markov policy `π`, built as `TauCeti.Probability.markovChainLaw`. -/
def FiniteMDP.episodeLawFromInit (ν : PMF (StateAction X A)) (π : SMPolicy X A) :
    Measure (EpisodePath X A) :=
  have _ : IsMarkovKernel (M.smStepKernel π) := M.isMarkovKernel_smStepKernel π
  markovChainLaw (initFromPMF ν) (M.smStepKernel π)

/-- Definitional unfolding of `FiniteMDP.episodeLawFromInit`. -/
lemma FiniteMDP.episodeLawFromInit_def (ν : PMF (StateAction X A)) (π : SMPolicy X A) :
    M.episodeLawFromInit ν π =
      @markovChainLaw _ _ (initFromPMF ν) (M.smStepKernel π) (M.isMarkovKernel_smStepKernel π) := by
  rfl

/-- `M.episodeLawFromInit ν π` is a probability measure. -/
theorem FiniteMDP.isProbabilityMeasure_episodeLawFromInit
    (ν : PMF (StateAction X A)) (π : SMPolicy X A) :
    IsProbabilityMeasure (M.episodeLawFromInit ν π) := by
  have _ : IsMarkovKernel (M.smStepKernel π) := M.isMarkovKernel_smStepKernel π
  have _ : IsProbabilityMeasure (initFromPMF ν) := isProbabilityMeasure_initFromPMF ν
  unfold FiniteMDP.episodeLawFromInit
  infer_instance

/-- For a stationary Markov policy `π`, `M.episodeLaw x (smToPolicy π)` coincides with
`M.episodeLawFromInit (initStateActionPMF x π) π`. -/
theorem FiniteMDP.episodeLaw_smToPolicy (x : X) (π : SMPolicy X A) :
    M.episodeLaw x (smToPolicy π) = M.episodeLawFromInit (initStateActionPMF x π) π := by
  have _ : ∀ n, IsMarkovKernel (M.policyStepKernel (smToPolicy π) n) :=
    M.isMarkovKernel_policyStepKernel (smToPolicy π)
  have _ : IsMarkovKernel (M.smStepKernel π) := M.isMarkovKernel_smStepKernel π
  have _ : IsProbabilityMeasure (initMeasure x (smToPolicy π)) :=
    isProbabilityMeasure_initMeasure x (smToPolicy π)
  have _ : IsProbabilityMeasure (initFromPMF (initStateActionPMF x π)) :=
    isProbabilityMeasure_initFromPMF _
  have _ : IsProbabilityMeasure (M.episodeLaw x (smToPolicy π)) :=
    M.isProbabilityMeasure_episodeLaw x (smToPolicy π)
  unfold FiniteMDP.episodeLawFromInit
  refine Measure.eq_markovChainLaw (initFromPMF (initStateActionPMF x π)) (M.smStepKernel π)
    (M.episodeLaw_map_eval_zero x (smToPolicy π)) fun n ↦ ?_
  let e : ((i : Finset.Iic n) → EpisodeStep X A) → (Fin (n + 1) → EpisodeStep X A) :=
    fun u i ↦ u ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩
  have he : Measurable e := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hpair_eq : (fun w : EpisodePath X A ↦ ((fun i : Fin (n + 1) ↦ w i.1), w (n + 1))) =
      Prod.map e id ∘ (fun w ↦ (frestrictLe n w, w (n + 1))) := rfl
  have htraj : ((M.episodeLaw x (smToPolicy π)).map (frestrictLe n)) ⊗ₘ
      M.policyStepKernel (smToPolicy π) n =
    (M.episodeLaw x (smToPolicy π)).map (fun w ↦ (frestrictLe n w, w (n + 1))) := by
    unfold FiniteMDP.episodeLaw
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ ↦ EpisodeStep X A) (a := n)
  have _ : IsProbabilityMeasure ((M.episodeLaw x (smToPolicy π)).map (frestrictLe n)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_frestrictLe n).aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure ((M.episodeLaw x (smToPolicy π)).map
      (fun w (i : Fin (n + 1)) ↦ w i.1)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).aemeasurable).2 inferInstance
  rw [hpair_eq, ← Measure.map_map (he.prodMap measurable_id)
    ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))), ← htraj,
    show (fun w : EpisodePath X A ↦ (fun i : Fin (n + 1) ↦ w i.1)) = e ∘ frestrictLe n from rfl,
    ← Measure.map_map he (measurable_frestrictLe n)]
  ext s hs
  rw [Measure.map_apply (he.prodMap measurable_id) hs,
    Measure.compProd_apply (he.prodMap measurable_id hs),
    Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) he]
  rfl

/-- `M.episodeLawFromInit ν π` is the `ν`-mixture of `M.episodeLawFromInit (PMF.pure z) π`. -/
theorem FiniteMDP.episodeLawFromInit_eq_sum (ν : PMF (StateAction X A)) (π : SMPolicy X A) :
    M.episodeLawFromInit ν π =
      ∑ z : StateAction X A, ν z • M.episodeLawFromInit (PMF.pure z) π := by
  have _ : IsMarkovKernel (M.smStepKernel π) := M.isMarkovKernel_smStepKernel π
  unfold FiniteMDP.episodeLawFromInit
  simp_rw [Measure.markovChainLaw_eq_comp, initFromPMF_pure,
    Measure.dirac_bind (Kernel.measurable _)]
  ext s hs
  rw [initFromPMF_def, Measure.bind_apply hs (Kernel.aemeasurable _),
    measure_finset_sum_apply, lintegral_finset_sum_measure_aux]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [smul_apply, smul_eq_mul, lintegral_smul_measure, lintegral_dirac' _
    (Kernel.measurable_coe _ hs), smul_eq_mul]

/-- The `1`-step shift of `markovChainLaw (Measure.dirac (z, r)) (M.smStepKernel π)` depends only
on `z`, and equals `markovChainLaw (M.stepDistFrom z π) (M.smStepKernel π)`. -/
theorem FiniteMDP.map_shift_markovChainLaw_dirac (π : SMPolicy X A)
    (z : StateAction X A) (r : ℝ) :
    @Measure.map _ _ _ _ (shift (EpisodeStep X A))
      (@markovChainLaw _ _ (Measure.dirac (z, r)) (M.smStepKernel π)
        (M.isMarkovKernel_smStepKernel π)) =
      @markovChainLaw _ _ (M.stepDistFrom z π) (M.smStepKernel π)
        (M.isMarkovKernel_smStepKernel π) := by
  have _ : IsMarkovKernel (M.smStepKernel π) := M.isMarkovKernel_smStepKernel π
  have h1 := Measure.markovChainLaw_map_shift_iterate (Measure.dirac (z, r)) (M.smStepKernel π) 1
  simp only [Function.iterate_one, pow_one, Measure.dirac_bind (Kernel.measurable _),
    FiniteMDP.smStepKernel_apply] at h1
  exact h1

/-- One-step expectation under `M.episodeLaw x pol` of any measurable function of `w (t + 1)` whose
slices under `M.S z y` are integrable. -/
theorem FiniteMDP.integral_eval_succ_episodeLaw (x : X) (pol : Policy X A) (t : ℕ)
    {f : EpisodeStep X A → ℝ} (hf_meas : Measurable f)
    (hf : ∀ z : StateAction X A, ∀ z' : StateAction X A,
      Integrable (fun r : ℝ ↦ f (z', r)) (M.S z z'.1))
    (hfbdd : ∃ C : ℝ, ∀ z : StateAction X A, ∀ act : (y : X) → PMF (A y),
      ∫ p, ‖f p‖ ∂(M.stepDistFrom z act) ≤ C) :
    Integrable (fun w : EpisodePath X A ↦ f (w (t + 1))) (M.episodeLaw x pol) ∧
      ∫ w, f (w (t + 1)) ∂(M.episodeLaw x pol) =
        ∫ u, (∫ p, f p ∂(M.policyStepKernel pol t u))
          ∂((M.episodeLaw x pol).map (frestrictLe t)) := by
  have _ : ∀ n, IsMarkovKernel (M.policyStepKernel pol n) := M.isMarkovKernel_policyStepKernel pol
  have _ : IsProbabilityMeasure (initMeasure x pol) := isProbabilityMeasure_initMeasure x pol
  have _ : IsProbabilityMeasure (M.episodeLaw x pol) := M.isProbabilityMeasure_episodeLaw x pol
  let μ := M.episodeLaw x pol
  have hpair : (μ.map (frestrictLe t)) ⊗ₘ M.policyStepKernel pol t =
      μ.map (fun w : EpisodePath X A ↦ (frestrictLe t w, w (t + 1))) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (a := t)
  have hproj_meas : Measurable (fun w : EpisodePath X A ↦ (frestrictLe t w, w (t + 1))) :=
    (measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1))
  have _ : IsProbabilityMeasure (μ.map (frestrictLe t)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_frestrictLe t).aemeasurable).2 inferInstance
  have hcomp_int : Integrable (fun q : ((i : Finset.Iic t) → EpisodeStep X A) × EpisodeStep X A ↦
      f q.2) ((μ.map (frestrictLe t)) ⊗ₘ M.policyStepKernel pol t) := by
    rw [Measure.integrable_compProd_iff (f := fun q ↦ f q.2)
      (hf_meas.comp measurable_snd).aestronglyMeasurable]
    obtain ⟨C, hC⟩ := hfbdd
    have h1 : ∀ u, Integrable f (M.policyStepKernel pol t u) := fun u ↦
      (M.integrable_and_integral_stepDistFrom _ _ hf_meas fun z' ↦ hf _ z').1
    refine ⟨ae_of_all _ h1, ?_⟩
    have hmeas_int : StronglyMeasurable
        (fun u : (i : Finset.Iic t) → EpisodeStep X A ↦
          ∫ p, ‖f p‖ ∂(M.policyStepKernel pol t u)) :=
      StronglyMeasurable.integral_kernel_prod_right
        (hf_meas.norm.comp measurable_snd).stronglyMeasurable
    refine Integrable.of_bound hmeas_int.aestronglyMeasurable (max C 0) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), M.policyStepKernel_apply]
    exact (hC _ _).trans (le_max_left C 0)
  have hint_pair : Integrable (fun w : EpisodePath X A ↦ f (w (t + 1))) μ := by
    rw [hpair] at hcomp_int
    exact (integrable_map_measure (hf_meas.comp measurable_snd).aestronglyMeasurable
      hproj_meas.aemeasurable).1 hcomp_int
  refine ⟨hint_pair, ?_⟩
  have heq : ∫ w, f (w (t + 1)) ∂μ =
      ∫ q, f q.2 ∂(μ.map (fun w : EpisodePath X A ↦ (frestrictLe t w, w (t + 1)))) :=
    (integral_map hproj_meas.aemeasurable (hf_meas.comp measurable_snd).aestronglyMeasurable).symm
  rw [heq, ← hpair, Measure.integral_compProd hcomp_int]

omit [∀ x, DiscreteMeasurableSpace (A x)] in
private lemma FiniteMDP.integral_sq_stepDistFrom_le (M : FiniteMDP X A)
    (z : StateAction X A) (act : (y : X) → PMF (A y)) :
    ∫ p : EpisodeStep X A, p.2 ^ 2 ∂(M.stepDistFrom z act) ≤ M.secondMomentBound := by
  rw [(M.integrable_and_integral_stepDistFrom z act (measurable_snd.pow_const 2)
    (fun z' ↦ M.sq_integrable_S z z'.1)).2]
  calc ∑ y : X, (M.P z y).toReal * ∑ a : A y, (act y a).toReal * ∫ r, r ^ 2 ∂(M.S z y)
      ≤ ∑ y : X, (M.P z y).toReal * ∑ a : A y, (act y a).toReal * M.secondMomentBound := by
        gcongr with y _ a _
        exact M.integral_sq_S_le_secondMomentBound z y
    _ = M.secondMomentBound := by
        simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
          ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Uniform second-moment bound `E_{x, pol}[R_{t+1}^2] ≤ K` for every general policy `pol` and
step `t`. -/
theorem FiniteMDP.memLp_two_and_integral_reward_sq_le_episodeLaw
    (x : X) (pol : Policy X A) (t : ℕ) :
    MemLp (fun w : EpisodePath X A ↦ (w (t + 1)).2) 2 (M.episodeLaw x pol) ∧
      ∫ w, ((w (t + 1)).2) ^ 2 ∂(M.episodeLaw x pol) ≤ M.secondMomentBound := by
  have _ : IsProbabilityMeasure (M.episodeLaw x pol) := M.isProbabilityMeasure_episodeLaw x pol
  have _ : IsProbabilityMeasure ((M.episodeLaw x pol).map (frestrictLe t)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_frestrictLe t).aemeasurable).2 inferInstance
  have hres := M.integral_eval_succ_episodeLaw x pol t (f := fun p : EpisodeStep X A ↦ p.2 ^ 2)
    (measurable_snd.pow_const 2) (fun z z' ↦ M.sq_integrable_S z z'.1)
    ⟨M.secondMomentBound, fun z act ↦ by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using M.integral_sq_stepDistFrom_le z act⟩
  refine ⟨(memLp_two_iff_integrable_sq
    (measurable_snd.comp (measurable_pi_apply (t + 1))).aestronglyMeasurable).2 hres.1, ?_⟩
  rw [hres.2]
  calc ∫ u, (∫ p, p.2 ^ 2 ∂(M.policyStepKernel pol t u))
        ∂((M.episodeLaw x pol).map (frestrictLe t))
      ≤ ∫ _, M.secondMomentBound ∂((M.episodeLaw x pol).map (frestrictLe t)) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (integrable_const _) (ae_of_all _ fun u ↦ ?_)
        dsimp only; rw [M.policyStepKernel_apply]; exact M.integral_sq_stepDistFrom_le _ _
    _ = M.secondMomentBound := by simp

/-- Uniform second-moment bound `E_{ν, π}[R_{t+1}^2] ≤ K` under `M.episodeLawFromInit ν π`. -/
theorem FiniteMDP.memLp_two_and_integral_reward_sq_le_episodeLawFromInit
    (ν : PMF (StateAction X A)) (π : SMPolicy X A) (t : ℕ) :
    MemLp (fun w : EpisodePath X A ↦ (w (t + 1)).2) 2 (M.episodeLawFromInit ν π) ∧
      ∫ w, ((w (t + 1)).2) ^ 2 ∂(M.episodeLawFromInit ν π) ≤ M.secondMomentBound := by
  have _ : IsMarkovKernel (M.smStepKernel π) := M.isMarkovKernel_smStepKernel π
  have _ : IsProbabilityMeasure (initFromPMF ν) := isProbabilityMeasure_initFromPMF ν
  have _ : IsProbabilityMeasure (M.episodeLawFromInit ν π) :=
    M.isProbabilityMeasure_episodeLawFromInit ν π
  set μ := M.episodeLawFromInit ν π
  have hpair : μ.map (fun w : EpisodePath X A ↦ (w t, w (t + 1))) =
      (μ.map (fun w ↦ w t)) ⊗ₘ M.smStepKernel π :=
    markovChainLaw_map_pair_succ (initFromPMF ν) (M.smStepKernel π) t
  have hproj_meas : Measurable (fun w : EpisodePath X A ↦ (w t, w (t + 1))) :=
    (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
  have _ : IsProbabilityMeasure (μ.map (fun w ↦ w t)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply t).aemeasurable).2 inferInstance
  have hcomp_int : Integrable (fun q : EpisodeStep X A × EpisodeStep X A ↦ q.2.2 ^ 2)
      ((μ.map (fun w ↦ w t)) ⊗ₘ M.smStepKernel π) := by
    rw [Measure.integrable_compProd_iff (f := fun q : EpisodeStep X A × EpisodeStep X A ↦ q.2.2 ^ 2)
      ((measurable_snd.comp measurable_snd).pow_const 2).aestronglyMeasurable]
    refine ⟨ae_of_all _ fun p ↦ (M.integrable_and_integral_stepDistFrom p.1 π
      (measurable_snd.pow_const 2) (fun z' ↦ M.sq_integrable_S p.1 z'.1)).1, ?_⟩
    have hmeas_int : StronglyMeasurable
        (fun p : EpisodeStep X A ↦ ∫ q, ‖q.2 ^ 2‖ ∂(M.smStepKernel π p)) :=
      StronglyMeasurable.integral_kernel_prod_right
        ((measurable_snd.comp measurable_snd).pow_const 2).norm.stronglyMeasurable
    refine Integrable.of_bound hmeas_int.aestronglyMeasurable M.secondMomentBound
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), FiniteMDP.smStepKernel_apply]
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using M.integral_sq_stepDistFrom_le p.1 π
  have hint_sq : Integrable (fun w : EpisodePath X A ↦ ((w (t + 1)).2) ^ 2) μ := by
    refine (integrable_map_measure
      ((measurable_snd.comp measurable_snd).pow_const 2).aestronglyMeasurable
      hproj_meas.aemeasurable).1 ?_
    rw [hpair]; exact hcomp_int
  refine ⟨(memLp_two_iff_integrable_sq
    (measurable_snd.comp (measurable_pi_apply (t + 1))).aestronglyMeasurable).2 hint_sq, ?_⟩
  have heq : ∫ w, ((w (t + 1)).2) ^ 2 ∂μ =
      ∫ q : EpisodeStep X A × EpisodeStep X A, q.2.2 ^ 2 ∂(μ.map fun w ↦ (w t, w (t + 1))) :=
    (integral_map hproj_meas.aemeasurable
      ((measurable_snd.comp measurable_snd).pow_const 2).aestronglyMeasurable).symm
  rw [heq, hpair, Measure.integral_compProd hcomp_int]
  calc ∫ p, (∫ q, q.2 ^ 2 ∂(M.smStepKernel π p)) ∂(μ.map fun w ↦ w t)
      ≤ ∫ _, M.secondMomentBound ∂(μ.map fun w ↦ w t) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (integrable_const _) (ae_of_all _ fun p ↦ M.integral_sq_stepDistFrom_le p.1 π)
    _ = M.secondMomentBound := by simp

/-! ### Discounted returns, `L²` Minkowski bounds, and value functions -/

omit [∀ x, DiscreteMeasurableSpace (A x)] in
/-- General `L²` Minkowski and `L¹` tsum convergence lemma for `M.totalReward` under any probability
measure on `EpisodePath X A` whose per-step rewards have second moment bounded by `K`. -/
theorem FiniteMDP.totalReward_moments_of_step_sq_le
    {μ : Measure (EpisodePath X A)} [IsProbabilityMeasure μ]
    (hstep : ∀ t : ℕ, MemLp (fun w : EpisodePath X A ↦ (w (t + 1)).2) 2 μ ∧
      ∫ w, ((w (t + 1)).2) ^ 2 ∂μ ≤ M.secondMomentBound) :
    (∀ᵐ w ∂μ, Summable fun t : ℕ ↦ M.γ ^ t * (w (t + 1)).2) ∧
    Integrable M.totalReward μ ∧
    MemLp M.totalReward 2 μ ∧
    ∫ w, (M.totalReward w) ^ 2 ∂μ ≤ M.secondMomentBound / (1 - M.γ) ^ 2 ∧
    Tendsto (fun N ↦ ∫ w, M.truncReward N w ∂μ) atTop (𝓝 (∫ w, M.totalReward w ∂μ)) := by
  set K := M.secondMomentBound
  have hK : 0 ≤ K := M.secondMomentBound_nonneg
  have h1γ : 0 < 1 - M.γ := M.one_sub_γ_pos
  have hL2_norm : ∀ t : ℕ,
      eLpNorm (fun w : EpisodePath X A ↦ (w (t + 1)).2) 2 μ ≤ ENNReal.ofReal (Real.sqrt K) :=
    fun t ↦ by
      have hsq_int : Integrable (fun w : EpisodePath X A ↦ ((w (t + 1)).2) ^ 2) μ :=
        (memLp_two_iff_integrable_sq (hstep t).1.aestronglyMeasurable).1 (hstep t).1
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (hstep t).1.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs, one_div]
      have hlin : ∫⁻ w, ENNReal.ofReal |(w (t + 1)).2| ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal K := by
        have hcongr : (fun w : EpisodePath X A ↦ ENNReal.ofReal |(w (t + 1)).2| ^ (2 : ℝ)) =
            fun w ↦ ENNReal.ofReal (((w (t + 1)).2) ^ 2) := funext fun w ↦ by
          rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hstep t).2
      calc (∫⁻ w, ENNReal.ofReal |(w (t + 1)).2| ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹
          ≤ (ENNReal.ofReal K) ^ (2 : ℝ)⁻¹ := ENNReal.rpow_le_rpow hlin (by norm_num)
        _ = ENNReal.ofReal (Real.sqrt K) := by
            rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hK (by norm_num), one_div]
  have hL1_le : ∀ t : ℕ, ∫ w, |(w (t + 1)).2| ∂μ ≤ Real.sqrt K := fun t ↦ by
    have habs2 : MemLp (fun w : EpisodePath X A ↦ |(w (t + 1)).2|) (ENNReal.ofReal 2) μ := by
      rw [ENNReal.ofReal_ofNat]; exact (hstep t).1.abs
    have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      Real.HolderConjugate.two_two (ae_of_all _ fun _ : EpisodePath X A ↦ zero_le_one)
      (ae_of_all _ fun w : EpisodePath X A ↦ abs_nonneg (w (t + 1)).2) (memLp_const 1) habs2
    simp only [one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one,
      Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow, Real.sqrt_one] at h1
    exact h1.trans (Real.sqrt_le_sqrt (hstep t).2)
  have hterm_int : ∀ t : ℕ,
      Integrable (fun w : EpisodePath X A ↦ M.γ ^ t * (w (t + 1)).2) μ := fun t ↦
    ((hstep t).1.integrable one_le_two).const_mul (M.γ ^ t)
  have habs_term_meas : ∀ t : ℕ,
      Measurable (fun w : EpisodePath X A ↦ ENNReal.ofReal (M.γ ^ t * |(w (t + 1)).2|)) :=
    fun t ↦ ENNReal.measurable_ofReal.comp
      (measurable_const.mul (continuous_abs.measurable.comp
        (measurable_snd.comp (measurable_pi_apply (t + 1)))))
  have hlin_abs_sum :
      ∫⁻ w, (∑' t : ℕ, ENNReal.ofReal (M.γ ^ t * |(w (t + 1)).2|)) ∂μ < ⊤ := by
    rw [lintegral_tsum fun t ↦ (habs_term_meas t).aemeasurable]
    have hle : ∀ t : ℕ,
        ∫⁻ w, ENNReal.ofReal (M.γ ^ t * |(w (t + 1)).2|) ∂μ ≤
          ENNReal.ofReal (M.γ ^ t * Real.sqrt K) := fun t ↦ by
      have habs_int : Integrable (fun w : EpisodePath X A ↦ M.γ ^ t * |(w (t + 1)).2|) μ :=
        (hterm_int t).abs.congr (ae_of_all _ fun w ↦ by
          dsimp only
          rw [abs_mul, abs_of_nonneg (pow_nonneg M.γ_nonneg t)])
      rw [← ofReal_integral_eq_lintegral_ofReal habs_int
        (ae_of_all _ fun _ ↦ mul_nonneg (pow_nonneg M.γ_nonneg t) (abs_nonneg _)),
        integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hL1_le t)
        (pow_nonneg M.γ_nonneg t))
    calc ∑' t : ℕ, ∫⁻ w, ENNReal.ofReal (M.γ ^ t * |(w (t + 1)).2|) ∂μ
        ≤ ∑' t : ℕ, ENNReal.ofReal (M.γ ^ t * Real.sqrt K) := tsum_le_tsum hle
      _ = ENNReal.ofReal (∑' t : ℕ, M.γ ^ t * Real.sqrt K) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun t ↦ mul_nonneg (pow_nonneg M.γ_nonneg t) (Real.sqrt_nonneg K))
            ((summable_geometric_of_lt_one M.γ_nonneg M.γ_lt_one).mul_right _)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hsum_ae : ∀ᵐ w ∂μ, Summable fun t : ℕ ↦ M.γ ^ t * (w (t + 1)).2 := by
    filter_upwards [ae_lt_top (Measurable.tsum habs_term_meas) hlin_abs_sum.ne] with w hw
    have habs_sum : Summable fun t : ℕ ↦ M.γ ^ t * |(w (t + 1)).2| := by
      have hne : (∑' t : ℕ, ENNReal.ofReal (M.γ ^ t * |(w (t + 1)).2|)) ≠ ⊤ := hw.ne
      exact ENNReal.summable_toReal hne |>.congr fun t ↦
        ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg M.γ_nonneg t) (abs_nonneg _))
    refine Summable.of_norm ?_
    exact habs_sum.congr fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.γ_nonneg t)]
  let boundFn : EpisodePath X A → ℝ := fun w ↦
    (∑' t : ℕ, ENNReal.ofReal (M.γ ^ t * |(w (t + 1)).2|)).toReal
  have hbound_int : Integrable boundFn μ :=
    integrable_toReal_of_lintegral_ne_top (Measurable.tsum habs_term_meas).aemeasurable
      hlin_abs_sum.ne
  have htrunc_le_bound : ∀ N : ℕ, ∀ᵐ w ∂μ, ‖M.truncReward N w‖ ≤ boundFn w := fun N ↦ by
    filter_upwards [ae_lt_top (Measurable.tsum habs_term_meas) hlin_abs_sum.ne] with w hw
    calc ‖M.truncReward N w‖
        ≤ ∑ t ∈ Finset.range N, ‖M.γ ^ t * (w (t + 1)).2‖ := norm_sum_le _ _
      _ = ∑ t ∈ Finset.range N, M.γ ^ t * |(w (t + 1)).2| :=
          Finset.sum_congr rfl fun t _ ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.γ_nonneg t)]
      _ = (∑ t ∈ Finset.range N, ENNReal.ofReal (M.γ ^ t * |(w (t + 1)).2|)).toReal := by
          rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
          exact Finset.sum_congr rfl fun t _ ↦
            (ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg M.γ_nonneg t) (abs_nonneg _))).symm
      _ ≤ boundFn w :=
          ENNReal.toReal_mono hw.ne (sum_le_tsum (Finset.range N))
  have htrunc_ae_tend :
      ∀ᵐ w ∂μ, Tendsto (fun N ↦ M.truncReward N w) atTop (𝓝 (M.totalReward w)) :=
    hsum_ae.mono fun w hw ↦ hw.hasSum.tendsto_sum_nat
  have htot_int : Integrable M.totalReward μ := by
    refine hbound_int.mono' M.measurable_totalReward.aestronglyMeasurable ?_
    filter_upwards [htrunc_ae_tend, ae_all_iff.mpr htrunc_le_bound] with w hw hle
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hw)
      (Eventually.of_forall fun N ↦ hle N)
  have htrunc_tend : Tendsto (fun N ↦ ∫ w, M.truncReward N w ∂μ) atTop
      (𝓝 (∫ w, M.totalReward w ∂μ)) :=
    tendsto_integral_of_dominated_convergence boundFn
      (fun N ↦ (M.measurable_truncReward N).aestronglyMeasurable) hbound_int htrunc_le_bound
      htrunc_ae_tend
  have htrunc_L2 : ∀ N : ℕ,
      eLpNorm (M.truncReward N) 2 μ ≤ ENNReal.ofReal (Real.sqrt K / (1 - M.γ)) := fun N ↦ by
    have htr_eq : M.truncReward N = ∑ t ∈ Finset.range N, fun w : EpisodePath X A ↦
        M.γ ^ t * (w (t + 1)).2 := by
      ext w; simp [FiniteMDP.truncReward_def]
    calc eLpNorm (M.truncReward N) 2 μ
        = eLpNorm (∑ t ∈ Finset.range N, fun w : EpisodePath X A ↦
            M.γ ^ t * (w (t + 1)).2) 2 μ := by rw [htr_eq]
      _ ≤ ∑ t ∈ Finset.range N,
            eLpNorm (fun w : EpisodePath X A ↦ M.γ ^ t * (w (t + 1)).2) 2 μ :=
          eLpNorm_sum_le one_le_two
      _ ≤ ∑ t ∈ Finset.range N, ENNReal.ofReal (M.γ ^ t * Real.sqrt K) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          rw [show (fun w : EpisodePath X A ↦ M.γ ^ t * (w (t + 1)).2) =
              M.γ ^ t • (fun w : EpisodePath X A ↦ (w (t + 1)).2) from rfl,
            eLpNorm_const_smul, Real.eNorm_eq_ofReal (pow_nonneg M.γ_nonneg t),
            ENNReal.ofReal_mul (pow_nonneg M.γ_nonneg t)]
          exact mul_le_mul_of_nonneg_left (hL2_norm t) zero_le
      _ = ENNReal.ofReal ((∑ t ∈ Finset.range N, M.γ ^ t) * Real.sqrt K) := by
          rw [← ENNReal.ofReal_sum_of_nonneg
            (fun t _ ↦ mul_nonneg (pow_nonneg M.γ_nonneg t) (Real.sqrt_nonneg K)), Finset.sum_mul]
      _ ≤ ENNReal.ofReal (Real.sqrt K / (1 - M.γ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_eq_mul_inv, mul_comm (Real.sqrt K)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg K)
          calc ∑ t ∈ Finset.range N, M.γ ^ t
              ≤ ∑' t : ℕ, M.γ ^ t :=
                (summable_geometric_of_lt_one M.γ_nonneg M.γ_lt_one).sum_le_tsum _
                  (fun _ _ ↦ pow_nonneg M.γ_nonneg _)
            _ = (1 - M.γ)⁻¹ := tsum_geometric_of_lt_one M.γ_nonneg M.γ_lt_one
  have hlin_sq : ∫⁻ w, ENNReal.ofReal ((M.totalReward w) ^ 2) ∂μ ≤
      ENNReal.ofReal (K / (1 - M.γ) ^ 2) := by
    have htrunc_lin : ∀ N : ℕ,
        ∫⁻ w, ENNReal.ofReal ((M.truncReward N w) ^ 2) ∂μ ≤
          ENNReal.ofReal (K / (1 - M.γ) ^ 2) := fun N ↦ by
      have he := htrunc_L2 N
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (M.measurable_truncReward N).aestronglyMeasurable] at he
      simp only [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs, one_div] at he
      have hpow := ENNReal.rpow_le_rpow he (show (0 : ℝ) ≤ 2 by norm_num)
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one,
        ENNReal.rpow_two, ← ENNReal.ofReal_pow (div_nonneg (Real.sqrt_nonneg K) h1γ.le),
        div_pow, Real.sq_sqrt hK] at hpow
      have hcongr : (fun w : EpisodePath X A ↦ ENNReal.ofReal |M.truncReward N w| ^ (2 : ℝ)) =
          fun w ↦ ENNReal.ofReal ((M.truncReward N w) ^ 2) := by
        funext w
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rwa [hcongr] at hpow
    have hae_lim : ∀ᵐ w ∂μ,
        ENNReal.ofReal ((M.totalReward w) ^ 2) =
          liminf (fun N ↦ ENNReal.ofReal ((M.truncReward N w) ^ 2)) atTop := by
      filter_upwards [htrunc_ae_tend] with w hw
      have ht : Tendsto (fun N ↦ ENNReal.ofReal ((M.truncReward N w) ^ 2)) atTop
          (𝓝 (ENNReal.ofReal ((M.totalReward w) ^ 2))) :=
        (ENNReal.continuous_ofReal.comp (continuous_pow 2)).continuousAt.tendsto.comp hw
      exact ht.liminf_eq.symm
    calc ∫⁻ w, ENNReal.ofReal ((M.totalReward w) ^ 2) ∂μ
        = ∫⁻ w, liminf (fun N ↦ ENNReal.ofReal ((M.truncReward N w) ^ 2)) atTop ∂μ :=
          lintegral_congr_ae hae_lim
      _ ≤ liminf (fun N ↦ ∫⁻ w, ENNReal.ofReal ((M.truncReward N w) ^ 2) ∂μ) atTop :=
          lintegral_liminf_le fun N ↦
            ENNReal.measurable_ofReal.comp ((M.measurable_truncReward N).pow_const 2)
      _ ≤ ENNReal.ofReal (K / (1 - M.γ) ^ 2) :=
          liminf_le_of_frequently_le' (Frequently.of_forall htrunc_lin)
  have hsq_int : Integrable (fun w : EpisodePath X A ↦ (M.totalReward w) ^ 2) μ := by
    refine ⟨(M.measurable_totalReward.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (fun w : EpisodePath X A ↦ ‖(M.totalReward w) ^ 2‖ₑ) =
        fun w ↦ ENNReal.ofReal ((M.totalReward w) ^ 2) := by
      funext w
      rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [hcongr]
    exact lt_of_le_of_lt hlin_sq ENNReal.ofReal_lt_top
  have hmem2 : MemLp M.totalReward 2 μ :=
    (memLp_two_iff_integrable_sq M.measurable_totalReward.aestronglyMeasurable).2 hsq_int
  have hsq_le : ∫ w, (M.totalReward w) ^ 2 ∂μ ≤ K / (1 - M.γ) ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact hlin_sq
  exact ⟨hsum_ae, htot_int, hmem2, hsq_le, htrunc_tend⟩

/-- Value function $V_\Pi(x) = \mathbb{E}_{x, \Pi}[G]$ of a general policy `pol`. -/
def FiniteMDP.valuePolicy (pol : Policy X A) (x : X) : ℝ :=
  ∫ w, M.totalReward w ∂(M.episodeLaw x pol)

/-- Definitional unfolding of `FiniteMDP.valuePolicy`. -/
lemma FiniteMDP.valuePolicy_def (pol : Policy X A) (x : X) :
    M.valuePolicy pol x = ∫ w, M.totalReward w ∂(M.episodeLaw x pol) := by rfl

/-- Finite-horizon value function $V_\Pi^N(x) = \mathbb{E}_{x, \Pi}[G_N]$. -/
def FiniteMDP.truncValuePolicy (pol : Policy X A) (N : ℕ) (x : X) : ℝ :=
  ∫ w, M.truncReward N w ∂(M.episodeLaw x pol)

/-- Definitional unfolding of `FiniteMDP.truncValuePolicy`. -/
lemma FiniteMDP.truncValuePolicy_def (pol : Policy X A) (N : ℕ) (x : X) :
    M.truncValuePolicy pol N x = ∫ w, M.truncReward N w ∂(M.episodeLaw x pol) := by rfl

/-- Value function $V_\pi(x) = \mathbb{E}_{x, \pi}[G]$ of a stationary Markov policy `π`. -/
def FiniteMDP.valueSM (π : SMPolicy X A) (x : X) : ℝ :=
  M.valuePolicy (smToPolicy π) x

/-- Definitional unfolding of `FiniteMDP.valueSM`. -/
lemma FiniteMDP.valueSM_def (π : SMPolicy X A) (x : X) :
    M.valueSM π x = M.valuePolicy (smToPolicy π) x := by rfl

/-- Optimal value function $V^*(x) = \sup_{\Pi} V_\Pi(x)$. -/
def FiniteMDP.optValue (x : X) : ℝ :=
  sSup (Set.range fun pol : Policy X A ↦ M.valuePolicy pol x)

/-- Definitional unfolding of `FiniteMDP.optValue`. -/
lemma FiniteMDP.optValue_def (x : X) :
    M.optValue x = sSup (Set.range fun pol : Policy X A ↦ M.valuePolicy pol x) := by rfl

/-- State-action value function $Q_\pi(x, a) = r(x, a) + \gamma P V_\pi(x, a)$ of an SM policy
`π`. -/
def FiniteMDP.qValueSM (π : SMPolicy X A) (z : StateAction X A) : ℝ :=
  M.instantReward z + M.γ * M.transEval (M.valueSM π) z

/-- Definitional unfolding of `FiniteMDP.qValueSM`. -/
lemma FiniteMDP.qValueSM_def (π : SMPolicy X A) (z : StateAction X A) :
    M.qValueSM π z = M.instantReward z + M.γ * M.transEval (M.valueSM π) z := by rfl

/-- Optimal state-action value function $Q^*(x, a) = r(x, a) + \gamma P V^*(x, a)$. -/
def FiniteMDP.optQValue (z : StateAction X A) : ℝ :=
  M.instantReward z + M.γ * M.transEval M.optValue z

/-- Definitional unfolding of `FiniteMDP.optQValue`. -/
lemma FiniteMDP.optQValue_def (z : StateAction X A) :
    M.optQValue z = M.instantReward z + M.γ * M.transEval M.optValue z := by rfl

/-- `M.totalReward` belongs to `L²(M.episodeLaw x pol)` with second moment at most
`K / (1 - γ)^2`. -/
theorem FiniteMDP.memLp_two_totalReward_episodeLaw (x : X) (pol : Policy X A) :
    MemLp M.totalReward 2 (M.episodeLaw x pol) ∧
      ∫ w, (M.totalReward w) ^ 2 ∂(M.episodeLaw x pol) ≤ M.secondMomentBound / (1 - M.γ) ^ 2 := by
  have _ : IsProbabilityMeasure (M.episodeLaw x pol) := M.isProbabilityMeasure_episodeLaw x pol
  have h := M.totalReward_moments_of_step_sq_le
    (fun t ↦ M.memLp_two_and_integral_reward_sq_le_episodeLaw x pol t)
  exact ⟨h.2.2.1, h.2.2.2.1⟩

/-- `M.totalReward` belongs to `L²(M.episodeLawFromInit ν π)` with second moment at most
`K / (1 - γ)^2`. -/
theorem FiniteMDP.integral_totalReward_sq_le_episodeLawFromInit
    (ν : PMF (StateAction X A)) (π : SMPolicy X A) :
    MemLp M.totalReward 2 (M.episodeLawFromInit ν π) ∧
      ∫ w, (M.totalReward w) ^ 2 ∂(M.episodeLawFromInit ν π) ≤
        M.secondMomentBound / (1 - M.γ) ^ 2 := by
  have _ : IsProbabilityMeasure (M.episodeLawFromInit ν π) :=
    M.isProbabilityMeasure_episodeLawFromInit ν π
  have h := M.totalReward_moments_of_step_sq_le
    (fun t ↦ M.memLp_two_and_integral_reward_sq_le_episodeLawFromInit ν π t)
  exact ⟨h.2.2.1, h.2.2.2.1⟩

/-- Convergence of the finite-horizon truncated value `V_Π^N(x)` to `V_Π(x)` as `N → ∞`. -/
theorem FiniteMDP.tendsto_truncValuePolicy (pol : Policy X A) (x : X) :
    Tendsto (fun N ↦ M.truncValuePolicy pol N x) atTop (𝓝 (M.valuePolicy pol x)) := by
  have _ : IsProbabilityMeasure (M.episodeLaw x pol) := M.isProbabilityMeasure_episodeLaw x pol
  exact (M.totalReward_moments_of_step_sq_le
    (fun t ↦ M.memLp_two_and_integral_reward_sq_le_episodeLaw x pol t)).2.2.2.2

/-- Uniform bound `|V_Π(x)| ≤ √K / (1 - γ)` across all policies `pol` and states `x`. -/
theorem FiniteMDP.abs_valuePolicy_le (pol : Policy X A) (x : X) :
    |M.valuePolicy pol x| ≤ Real.sqrt M.secondMomentBound / (1 - M.γ) := by
  have _ : IsProbabilityMeasure (M.episodeLaw x pol) := M.isProbabilityMeasure_episodeLaw x pol
  have h2 := M.memLp_two_totalReward_episodeLaw x pol
  have habs2 : MemLp (fun w : EpisodePath X A ↦ |M.totalReward w|) (ENNReal.ofReal 2)
      (M.episodeLaw x pol) := by rw [ENNReal.ofReal_ofNat]; exact h2.1.abs
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two (ae_of_all _ fun _ : EpisodePath X A ↦ zero_le_one)
    (ae_of_all _ fun w : EpisodePath X A ↦ abs_nonneg (M.totalReward w)) (memLp_const 1) habs2
  simp only [one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one,
    Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow, Real.sqrt_one] at hcs
  calc |M.valuePolicy pol x|
      ≤ ∫ w, |M.totalReward w| ∂(M.episodeLaw x pol) := abs_integral_le_integral_abs
    _ ≤ Real.sqrt (∫ w, (M.totalReward w) ^ 2 ∂(M.episodeLaw x pol)) := hcs
    _ ≤ Real.sqrt (M.secondMomentBound / (1 - M.γ) ^ 2) := Real.sqrt_le_sqrt h2.2
    _ = Real.sqrt M.secondMomentBound / (1 - M.γ) := by
        rw [Real.sqrt_div M.secondMomentBound_nonneg, Real.sqrt_sq M.one_sub_γ_pos.le]

/-- Boundedness above of `{V_Π(x) | pol : Policy X A}` for every state `x`. -/
theorem FiniteMDP.bddAbove_range_valuePolicy (x : X) :
    BddAbove (Set.range fun pol : Policy X A ↦ M.valuePolicy pol x) :=
  ⟨Real.sqrt M.secondMomentBound / (1 - M.γ), by
    rintro _ ⟨pol, rfl⟩; exact (le_abs_self _).trans (M.abs_valuePolicy_le pol x)⟩

/-- Every policy value is at most the optimal value: `V_Π(x) ≤ V^*(x)`. -/
theorem FiniteMDP.valuePolicy_le_optValue (pol : Policy X A) (x : X) :
    M.valuePolicy pol x ≤ M.optValue x :=
  le_csSup (M.bddAbove_range_valuePolicy x) ⟨pol, rfl⟩

/-- Every stationary Markov policy value is at most the optimal value: `V_π(x) ≤ V^*(x)`. -/
theorem FiniteMDP.valueSM_le_optValue (π : SMPolicy X A) (x : X) :
    M.valueSM π x ≤ M.optValue x :=
  M.valuePolicy_le_optValue (smToPolicy π) x

/-- Exact invariance of `∫ G d(markovChainLaw (dirac (z, r)) (smStepKernel π))` in the unused
initial reward `r`, and its equality with `∫ G d(episodeLawFromInit (PMF.pure z) π)`. -/
theorem FiniteMDP.integral_totalReward_markovChainLaw_dirac
    (π : SMPolicy X A) (z : StateAction X A) (r : ℝ) :
    ∫ w, M.totalReward w ∂(@markovChainLaw _ _ (Measure.dirac (z, r)) (M.smStepKernel π)
        (M.isMarkovKernel_smStepKernel π)) =
      ∫ w, M.totalReward w ∂(M.episodeLawFromInit (PMF.pure z) π) := by
  have _ : IsMarkovKernel (M.smStepKernel π) := M.isMarkovKernel_smStepKernel π
  have h1 := M.map_shift_markovChainLaw_dirac π z r
  have h0 := M.map_shift_markovChainLaw_dirac π z 0
  let f : EpisodePath X A → ℝ := fun w ↦ ∑' t : ℕ, M.γ ^ t * (w t).2
  have hf_meas : Measurable f :=
    Measurable.tsum fun t ↦ measurable_const.mul (measurable_snd.comp (measurable_pi_apply t))
  have heq_f : ∀ w : EpisodePath X A, M.totalReward w = f (shift (EpisodeStep X A) w) := fun w ↦ by
    simp only [FiniteMDP.totalReward_def, f, shift_apply]
  simp_rw [heq_f]
  rw [← integral_map measurable_shift.aemeasurable hf_meas.aestronglyMeasurable, h1]
  unfold FiniteMDP.episodeLawFromInit
  rw [initFromPMF_pure,
    ← integral_map measurable_shift.aemeasurable hf_meas.aestronglyMeasurable, h0]

/-- Expected discounted return under `M.episodeLawFromInit ν π` is the `ν`-average of pure
starts. -/
theorem FiniteMDP.integral_totalReward_episodeLawFromInit
    (ν : PMF (StateAction X A)) (π : SMPolicy X A) :
    ∫ w, M.totalReward w ∂(M.episodeLawFromInit ν π) =
      ∑ z : StateAction X A, (ν z).toReal *
        ∫ w, M.totalReward w ∂(M.episodeLawFromInit (PMF.pure z) π) := by
  have hterm : ∀ z : StateAction X A,
      Integrable M.totalReward (ν z • M.episodeLawFromInit (PMF.pure z) π) := fun z ↦ by
    have _ : IsProbabilityMeasure (M.episodeLawFromInit (PMF.pure z) π) :=
      M.isProbabilityMeasure_episodeLawFromInit (PMF.pure z) π
    exact ((M.integral_totalReward_sq_le_episodeLawFromInit (PMF.pure z) π).1.integrable
      one_le_two).smul_measure (PMF.apply_ne_top ν z)
  rw [M.episodeLawFromInit_eq_sum ν π, integral_finset_sum_measure_aux (fun z _ ↦ hterm z)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul]

/-- Value of an SM policy as the `π x`-average of pure-start expectations from `⟨x, a⟩`. -/
lemma FiniteMDP.valueSM_eq_sum_pure (π : SMPolicy X A) (x : X) :
    M.valueSM π x =
      ∑ a : A x, (π x a).toReal *
        ∫ w, M.totalReward w ∂(M.episodeLawFromInit (PMF.pure ⟨x, a⟩) π) := by
  classical
  rw [FiniteMDP.valueSM_def, FiniteMDP.valuePolicy_def, M.episodeLaw_smToPolicy x π,
    M.integral_totalReward_episodeLawFromInit (initStateActionPMF x π) π, Fintype.sum_sigma]
  have h : ∀ y : X,
      ∑ a : A y, (initStateActionPMF x π ⟨y, a⟩).toReal *
          ∫ w, M.totalReward w ∂(M.episodeLawFromInit (PMF.pure ⟨y, a⟩) π) =
        if y = x then
          ∑ a : A y, (π y a).toReal *
            ∫ w, M.totalReward w ∂(M.episodeLawFromInit (PMF.pure ⟨y, a⟩) π)
        else 0 := fun y ↦ by
    by_cases hyx : y = x
    · subst hyx
      simp only [ite_true, initStateActionPMF_apply_self]
    · simp only [hyx, ite_false, initStateActionPMF_apply_of_ne hyx, ENNReal.toReal_zero,
        zero_mul, Finset.sum_const_zero]
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Fundamental identity: starting at `(X_0, A_0) = z` and following SM policy `π`, the expected
total discounted reward equals $Q_\pi(z) = r(z) + \gamma \sum_y P(z, y) V_\pi(y)$. -/
theorem FiniteMDP.integral_totalReward_pure (π : SMPolicy X A) (z : StateAction X A) :
    ∫ w, M.totalReward w ∂(M.episodeLawFromInit (PMF.pure z) π) = M.qValueSM π z := by
  have _ : IsMarkovKernel (M.smStepKernel π) := M.isMarkovKernel_smStepKernel π
  have _ : IsProbabilityMeasure (M.episodeLawFromInit (PMF.pure z) π) :=
    M.isProbabilityMeasure_episodeLawFromInit (PMF.pure z) π
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  set μ := M.episodeLawFromInit (PMF.pure z) π
  have hmom := M.totalReward_moments_of_step_sq_le
    (fun t ↦ M.memLp_two_and_integral_reward_sq_le_episodeLawFromInit (PMF.pure z) π t)
  have hshift_eq : μ.map (shift (EpisodeStep X A)) =
      markovChainLaw (M.stepDistFrom z π) (M.smStepKernel π) := by
    have h := M.map_shift_markovChainLaw_dirac π z 0
    simpa only [μ, FiniteMDP.episodeLawFromInit, initFromPMF_pure] using h
  have hR1_int : Integrable (fun w : EpisodePath X A ↦ (w 1).2) μ :=
    (M.memLp_two_and_integral_reward_sq_le_episodeLawFromInit (PMF.pure z) π 0).1.integrable
      one_le_two
  have hmap_int : Integrable M.totalReward (μ.map (shift (EpisodeStep X A))) := by
    have _ : IsProbabilityMeasure (M.stepDistFrom z π) := M.isProbabilityMeasure_stepDistFrom z π
    let f : EpisodePath X A → ℝ := fun w ↦ ∑' t : ℕ, M.γ ^ t * (w t).2
    have hf_meas : Measurable f :=
      Measurable.tsum fun t ↦ measurable_const.mul (measurable_snd.comp (measurable_pi_apply t))
    have htot_eq : M.totalReward = f ∘ shift (EpisodeStep X A) := funext fun w ↦ by
      simp only [FiniteMDP.totalReward_def, f, Function.comp_apply, shift_apply]
    have hshift_dirac : ∀ p : EpisodeStep X A,
        (markovChainLaw (Measure.dirac p) (M.smStepKernel π)).map (shift (EpisodeStep X A)) =
          (M.episodeLawFromInit (PMF.pure p.1) π).map (shift (EpisodeStep X A)) := fun p ↦ by
      rw [M.map_shift_markovChainLaw_dirac π p.1 p.2]
      have h0 := M.map_shift_markovChainLaw_dirac π p.1 0
      simpa only [FiniteMDP.episodeLawFromInit, initFromPMF_pure] using h0.symm
    rw [hshift_eq, Measure.markovChainLaw_eq_comp,
      Measure.integrable_bind_iff (Kernel.measurable _)
        M.measurable_totalReward.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun p ↦ ?_, ?_⟩
    · rw [Kernel.markovChainKernel_apply]
      have _ : IsProbabilityMeasure (M.episodeLawFromInit (PMF.pure p.1) π) :=
        M.isProbabilityMeasure_episodeLawFromInit (PMF.pure p.1) π
      have hint0 : Integrable M.totalReward (M.episodeLawFromInit (PMF.pure p.1) π) :=
        (M.integral_totalReward_sq_le_episodeLawFromInit (PMF.pure p.1) π).1.integrable one_le_two
      rw [htot_eq] at hint0 ⊢
      have hf_int := (integrable_map_measure hf_meas.aestronglyMeasurable
        measurable_shift.aemeasurable).2 hint0
      rw [← hshift_dirac p] at hf_int
      exact (integrable_map_measure hf_meas.aestronglyMeasurable
        measurable_shift.aemeasurable).1 hf_int
    · have hmeas_n : StronglyMeasurable (fun p : EpisodeStep X A ↦
          ∫ w, ‖M.totalReward w‖ ∂((M.smStepKernel π).markovChainKernel p)) :=
        StronglyMeasurable.integral_kernel_prod_right
          (M.measurable_totalReward.norm.comp measurable_snd).stronglyMeasurable
      refine Integrable.of_bound hmeas_n.aestronglyMeasurable
        (Real.sqrt M.secondMomentBound / (1 - M.γ)) (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        Kernel.markovChainKernel_apply]
      have heq_abs : ∫ w, ‖M.totalReward w‖ ∂markovChainLaw (Measure.dirac p) (M.smStepKernel π) =
          ∫ w, |M.totalReward w| ∂(M.episodeLawFromInit (PMF.pure p.1) π) := by
        simp_rw [Real.norm_eq_abs, htot_eq, Function.comp_apply]
        have habs_m : Measurable (fun w : EpisodePath X A ↦ |f w|) :=
          continuous_abs.measurable.comp hf_meas
        rw [← integral_map measurable_shift.aemeasurable (f := fun w ↦ |f w|)
          habs_m.aestronglyMeasurable, hshift_dirac p,
          integral_map measurable_shift.aemeasurable habs_m.aestronglyMeasurable]
      rw [heq_abs]
      have _ : IsProbabilityMeasure (M.episodeLawFromInit (PMF.pure p.1) π) :=
        M.isProbabilityMeasure_episodeLawFromInit (PMF.pure p.1) π
      have h2 := M.integral_totalReward_sq_le_episodeLawFromInit (PMF.pure p.1) π
      have habs2 : MemLp (fun w : EpisodePath X A ↦ |M.totalReward w|) (ENNReal.ofReal 2)
          (M.episodeLawFromInit (PMF.pure p.1) π) := by
        rw [ENNReal.ofReal_ofNat]; exact h2.1.abs
      have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
        Real.HolderConjugate.two_two (ae_of_all _ fun _ ↦ zero_le_one)
        (ae_of_all _ fun w ↦ abs_nonneg (M.totalReward w)) (memLp_const 1) habs2
      simp only [one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one,
        Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow, Real.sqrt_one] at hcs
      calc ∫ w, |M.totalReward w| ∂(M.episodeLawFromInit (PMF.pure p.1) π)
          ≤ Real.sqrt (∫ w, (M.totalReward w) ^ 2 ∂(M.episodeLawFromInit (PMF.pure p.1) π)) := hcs
        _ ≤ Real.sqrt (M.secondMomentBound / (1 - M.γ) ^ 2) := Real.sqrt_le_sqrt h2.2
        _ = Real.sqrt M.secondMomentBound / (1 - M.γ) := by
            rw [Real.sqrt_div M.secondMomentBound_nonneg, Real.sqrt_sq M.one_sub_γ_pos.le]
  have hshift_tot_int : Integrable (fun w : EpisodePath X A ↦
      M.totalReward (shift (EpisodeStep X A) w)) μ :=
    (integrable_map_measure M.measurable_totalReward.aestronglyMeasurable
      measurable_shift.aemeasurable).1 hmap_int
  have hdecomp : ∫ w, M.totalReward w ∂μ =
      ∫ w, (w 1).2 ∂μ + M.γ * ∫ w, M.totalReward (shift (EpisodeStep X A) w) ∂μ := by
    have hae : M.totalReward =ᵐ[μ]
        fun w ↦ (w 1).2 + M.γ * M.totalReward (shift (EpisodeStep X A) w) :=
      hmom.1.mono fun _ hw ↦ M.totalReward_eq_add_mul_shift hw
    rw [integral_congr_ae hae, integral_add hR1_int (hshift_tot_int.const_mul M.γ),
      integral_const_mul]
  have hR1_eq : ∫ w, (w 1).2 ∂μ = M.instantReward z := by
    have heval1 : μ.map (fun w : EpisodePath X A ↦ w 1) = M.stepDistFrom z π := by
      have h := Measure.markovChainLaw_map_eval (initFromPMF (PMF.pure z)) (M.smStepKernel π) 1
      simpa only [μ, FiniteMDP.episodeLawFromInit, initFromPMF_pure, pow_one,
        Measure.dirac_bind (Kernel.measurable _), FiniteMDP.smStepKernel_apply] using h
    rw [← integral_map (measurable_pi_apply 1).aemeasurable measurable_snd.aestronglyMeasurable,
      heval1, (M.integrable_and_integral_stepDistFrom z π measurable_snd
        (fun z' ↦ M.integrable_id_S z z'.1)).2, FiniteMDP.instantReward_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, FiniteMDP.meanReward_def]
  have hshift_eq_val : ∫ w, M.totalReward (shift (EpisodeStep X A) w) ∂μ =
      M.transEval (M.valueSM π) z := by
    rw [← integral_map measurable_shift.aemeasurable M.measurable_totalReward.aestronglyMeasurable,
      hshift_eq, Measure.markovChainLaw_eq_comp,
      Measure.integral_bind (Kernel.aemeasurable _) (by
        rwa [← Measure.markovChainLaw_eq_comp, ← hshift_eq])]
    have hfun_eq : (fun p : EpisodeStep X A ↦
        ∫ w, M.totalReward w ∂((M.smStepKernel π).markovChainKernel p)) =
        fun p ↦ ∫ w, M.totalReward w ∂(M.episodeLawFromInit (PMF.pure p.1) π) := funext fun p ↦ by
      rw [Kernel.markovChainKernel_apply]
      exact M.integral_totalReward_markovChainLaw_dirac π p.1 p.2
    rw [hfun_eq]
    have hmeas_q : Measurable (fun p : EpisodeStep X A ↦
        ∫ w, M.totalReward w ∂(M.episodeLawFromInit (PMF.pure p.1) π)) :=
      (Measurable.of_discrete (f := fun z' : StateAction X A ↦
        ∫ w, M.totalReward w ∂(M.episodeLawFromInit (PMF.pure z') π))).comp measurable_fst
    have hint_const : ∀ z' : StateAction X A, Integrable (fun _ : ℝ ↦
        ∫ w, M.totalReward w ∂(M.episodeLawFromInit (PMF.pure z') π)) (M.S z z'.1) := fun z' ↦
      have _ : IsProbabilityMeasure (M.S z z'.1) := M.isProb_S z z'.1
      integrable_const _
    rw [(M.integrable_and_integral_stepDistFrom z π hmeas_q hint_const).2,
      FiniteMDP.transEval_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [M.valueSM_eq_sum_pure π y]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have _ : IsProbabilityMeasure (M.S z y) := M.isProb_S z y
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hdecomp, hR1_eq, hshift_eq_val, FiniteMDP.qValueSM_def]

/-- Policy evaluation identity $V_\pi(x) = \sum_{a \in \mathcal{A}_x} Q_\pi(x, a)\,\pi(x, a)$. -/
theorem FiniteMDP.valueSM_eq_sum_qValueSM (π : SMPolicy X A) (x : X) :
    M.valueSM π x = ∑ a : A x, M.qValueSM π ⟨x, a⟩ * (π x a).toReal := by
  rw [M.valueSM_eq_sum_pure π x]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [M.integral_totalReward_pure π ⟨x, a⟩, mul_comm]

/-- Stationary Markov Bellman evaluation equation
$V_\pi(x) = r_\pi(x) + \gamma P_\pi V_\pi(x)$. -/
theorem FiniteMDP.valueSM_eq_policyBellman (π : SMPolicy X A) (x : X) :
    M.valueSM π x = M.policyReward π x + M.γ * M.policyTransEval π (M.valueSM π) x := by
  rw [M.valueSM_eq_sum_qValueSM π x, FiniteMDP.policyReward_def,
    M.policyTransEval_eq_sum_transEval π (M.valueSM π) x, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [FiniteMDP.qValueSM_def]; ring

end EpisodeLaws

end Papers.arxiv_2501_08800
