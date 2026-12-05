module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Cheng Lee, Francesco Orabona, "A Robust
   $\widetilde{\mathcal{O}}(1/\sqrt{T})$ Rate for Unprojected TD Learning with Linear Function
   Approximation", arXiv:2506.01052 (v3), https://arxiv.org/abs/2506.01052v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Definitions for Projection-Free Linear TD(0) Learning

Core definitions for discounted Markov Decision Processes (MDPs), stationary policies, induced
Markov chains, Bellman operators, weighted $L^2(\pi)$ and Dirichlet seminorms, linear function
approximation, projected Bellman fixed points, TD(0) semi-gradients, the gradient-splitting
potential function, and the projection-free TD(0) iteration of Lee and Orabona
(`arXiv:2506.01052v3`).

## Main declarations

* `DiscountedMDP`, `IsValidMDP`, `StationaryPolicy`, `IsValidPolicy`, `inducedMatrix`,
  `inducedReward`, `IsRewardBounded`, `bellmanOp`, `policyValue`, `mixingTime`:
  MDP, policy, value function, and mixing time setup (`arxiv.tex`, §3.1).
* `IsErgodicChain`, `dInner`, `dNormSq`, `dirichletNormSq`: ergodicity and weighted norms
  (`arxiv.tex`, §3.1–3.2).
* `featureMatrix`, `linearValue`, `HasIndependentFeatures`, `tdSemiGrad`, `stationarySemiGrad`,
  `IsProjectedBellmanFixedPoint`: linear TD(0) setup (`arxiv.tex`, §3.2).
* `tdPotential`, `tdStepsize`, `tdIterate`, `tdAvgIterate`, `rhoConst`, `IsValidHorizon`:
  potential function and projection-free TD(0) algorithm (`arxiv.tex`, Alg. 1, Thm. 4.2,
  Cor. 4.3, App. G).

## Source correspondence

`arxiv.tex` (`arXiv:2506.01052v3`):
* §3.1–3.2: `DiscountedMDP`, `IsValidMDP`,
  `StationaryPolicy`, `IsValidPolicy`, `inducedMatrix`, `inducedReward`, `IsRewardBounded`,
  `bellmanOp`, `policyValue`, `mixingTime`, `IsErgodicChain`, `dInner`, `dNormSq`,
  `dirichletNormSq`, `featureMatrix`, `linearValue`, `HasIndependentFeatures`, `tdSemiGrad`,
  `stationarySemiGrad`, `IsProjectedBellmanFixedPoint`.
* §4: `tdPotential`,
  `tdStepsize`, `tdIterate`, `tdAvgIterate`, `IsValidHorizon`.
* §5, App. C, App. G:
  `tdGradBoundSeq`, `rhoConst`.
-/

public section

namespace Papers.arxiv_2506_01052

open scoped BigOperators Matrix InnerProductSpace
open Finset

/-! ### 1. Discounted Markov Decision Processes and Induced Chains -/

/-- A finite-state discounted-reward Markov Decision Process $(S, A, P, r, \gamma)$. -/
@[ext]
structure DiscountedMDP (S A : Type*) where
  /-- Transition probability $P(s' \mid s, a)$. -/
  trans : S → A → S → ℝ
  /-- Deterministic one-step reward $r(s, a, s')$. -/
  reward : S → A → S → ℝ
  /-- Discount factor $\gamma \in (0, 1)$. -/
  gamma : ℝ

/-- Validity conditions for a discounted-reward MDP: $\gamma \in (0, 1)$, nonnegativity, and row
normalization of $P(\cdot \mid s, a)$. -/
def IsValidMDP {S A : Type*} [Fintype S] (mdp : DiscountedMDP S A) : Prop :=
  0 < mdp.gamma ∧ mdp.gamma < 1 ∧
    (∀ s a s', 0 ≤ mdp.trans s a s') ∧
    (∀ s a, ∑ s' : S, mdp.trans s a s' = 1)

lemma isValidMDP_def {S A : Type*} [Fintype S] (mdp : DiscountedMDP S A) :
    IsValidMDP mdp = (0 < mdp.gamma ∧ mdp.gamma < 1 ∧
      (∀ s a s', 0 ≤ mdp.trans s a s') ∧
      (∀ s a, ∑ s' : S, mdp.trans s a s' = 1)) := by
  delta IsValidMDP; rfl

/-- A stationary policy $\mu : S \times A \to \mathbb{R}$. -/
abbrev StationaryPolicy (S A : Type*) := S → A → ℝ

/-- A stationary policy is valid when $\mu(s, a) \ge 0$ and $\sum_a \mu(s, a) = 1$ for all $s$. -/
def IsValidPolicy {S A : Type*} [Fintype A] (μ : StationaryPolicy S A) : Prop :=
  (∀ s a, 0 ≤ μ s a) ∧ ∀ s, ∑ a : A, μ s a = 1

lemma isValidPolicy_def {S A : Type*} [Fintype A] (μ : StationaryPolicy S A) :
    IsValidPolicy μ = ((∀ s a, 0 ≤ μ s a) ∧ ∀ s, ∑ a : A, μ s a = 1) := by
  delta IsValidPolicy; rfl

/-- Policy-induced transition matrix $P^\mu(s, s') = \sum_{a \in A} \mu(s, a) P(s' \mid s, a)$. -/
def inducedMatrix {S A : Type*} [Fintype A] (mdp : DiscountedMDP S A)
    (μ : StationaryPolicy S A) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a : A, μ s a * mdp.trans s a s'

lemma inducedMatrix_def {S A : Type*} [Fintype A] (mdp : DiscountedMDP S A)
    (μ : StationaryPolicy S A) :
    inducedMatrix mdp μ = Matrix.of fun s s' ↦ ∑ a : A, μ s a * mdp.trans s a s' := by
  delta inducedMatrix; rfl

@[simp]
lemma inducedMatrix_apply {S A : Type*} [Fintype A] (mdp : DiscountedMDP S A)
    (μ : StationaryPolicy S A) (s s' : S) :
    inducedMatrix mdp μ s s' = ∑ a : A, μ s a * mdp.trans s a s' := by
  delta inducedMatrix; rfl

/-- Policy-induced state-pair reward $r^\mu(s, s') = \sum_{a \in A} \mu(s, a) r(s, a, s')$. -/
def inducedReward {S A : Type*} [Fintype A] (mdp : DiscountedMDP S A)
    (μ : StationaryPolicy S A) (s s' : S) : ℝ :=
  ∑ a : A, μ s a * mdp.reward s a s'

lemma inducedReward_def {S A : Type*} [Fintype A] (mdp : DiscountedMDP S A)
    (μ : StationaryPolicy S A) :
    inducedReward mdp μ = fun s s' ↦ ∑ a : A, μ s a * mdp.reward s a s' := by
  delta inducedReward; rfl

@[simp]
lemma inducedReward_apply {S A : Type*} [Fintype A] (mdp : DiscountedMDP S A)
    (μ : StationaryPolicy S A) (s s' : S) :
    inducedReward mdp μ s s' = ∑ a : A, μ s a * mdp.reward s a s' := by
  delta inducedReward; rfl

/-- Uniform upper bound $r_\infty \ge 0$ on policy-induced rewards
$|r^\mu(s, s')| \le r_\infty$ (`arxiv.tex:310,974`). -/
def IsRewardBounded {S A : Type*} [Fintype A] (mdp : DiscountedMDP S A)
    (μ : StationaryPolicy S A) (rInf : ℝ) : Prop :=
  0 ≤ rInf ∧ ∀ s s' : S, |inducedReward mdp μ s s'| ≤ rInf

lemma isRewardBounded_def {S A : Type*} [Fintype A] (mdp : DiscountedMDP S A)
    (μ : StationaryPolicy S A) (rInf : ℝ) :
    IsRewardBounded mdp μ rInf =
      (0 ≤ rInf ∧ ∀ s s' : S, |inducedReward mdp μ s s'| ≤ rInf) := by
  delta IsRewardBounded; rfl

/-- Bellman operator $(T^\mu V)(s) = \sum_{s'} P^\mu(s, s')(r^\mu(s, s') + \gamma V(s'))$. -/
def bellmanOp {S A : Type*} [Fintype S] [Fintype A] (mdp : DiscountedMDP S A)
    (μ : StationaryPolicy S A) (V : S → ℝ) (s : S) : ℝ :=
  ∑ s' : S, inducedMatrix mdp μ s s' * (inducedReward mdp μ s s' + mdp.gamma * V s')

lemma bellmanOp_def {S A : Type*} [Fintype S] [Fintype A] (mdp : DiscountedMDP S A)
    (μ : StationaryPolicy S A) :
    bellmanOp mdp μ = fun V s ↦
      ∑ s' : S, inducedMatrix mdp μ s s' * (inducedReward mdp μ s s' + mdp.gamma * V s') := by
  delta bellmanOp; rfl

@[simp]
lemma bellmanOp_apply {S A : Type*} [Fintype S] [Fintype A] (mdp : DiscountedMDP S A)
    (μ : StationaryPolicy S A) (V : S → ℝ) (s : S) :
    bellmanOp mdp μ V s =
      ∑ s' : S, inducedMatrix mdp μ s s' * (inducedReward mdp μ s s' + mdp.gamma * V s') := by
  delta bellmanOp; rfl

/-- Expected single-step reward $\bar{r}(s) = \sum_{s'} P^\mu(s, s') r^\mu(s, s')$
(`arxiv.tex:320`). -/
def expectedStepReward {S A : Type*} [Fintype S] [Fintype A] (mdp : DiscountedMDP S A)
    (μ : StationaryPolicy S A) (s : S) : ℝ :=
  ∑ s' : S, inducedMatrix mdp μ s s' * inducedReward mdp μ s s'

lemma expectedStepReward_def {S A : Type*} [Fintype S] [Fintype A] (mdp : DiscountedMDP S A)
    (μ : StationaryPolicy S A) :
    expectedStepReward mdp μ = fun s ↦
      ∑ s' : S, inducedMatrix mdp μ s s' * inducedReward mdp μ s s' := by
  delta expectedStepReward; rfl

@[simp]
lemma expectedStepReward_apply {S A : Type*} [Fintype S] [Fintype A] (mdp : DiscountedMDP S A)
    (μ : StationaryPolicy S A) (s : S) :
    expectedStepReward mdp μ s =
      ∑ s' : S, inducedMatrix mdp μ s s' * inducedReward mdp μ s s' := by
  delta expectedStepReward; rfl

/-- Policy value function $V^\mu(s) = \sum_{t=0}^\infty \gamma^t ((P^\mu)^t \bar{r})(s)$
(`arxiv.tex:325-326`). -/
noncomputable def policyValue {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A) (s : S) : ℝ :=
  ∑' t : ℕ, mdp.gamma ^ t * (((inducedMatrix mdp μ) ^ t) *ᵥ expectedStepReward mdp μ) s

lemma policyValue_def {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A) (s : S) :
    policyValue mdp μ s =
      ∑' t : ℕ, mdp.gamma ^ t * (((inducedMatrix mdp μ) ^ t) *ᵥ expectedStepReward mdp μ) s := by
  delta policyValue; rfl

/-- Mixing time $\tau(\varepsilon) = \min \{ t \in \mathbb{N} \mid C \alpha^t \le \varepsilon \}$
(`arxiv.tex:346`). -/
noncomputable def mixingTime (C α ε : ℝ) : ℕ :=
  sInf {t : ℕ | C * α ^ t ≤ ε}

lemma mixingTime_def (C α ε : ℝ) :
    mixingTime C α ε = sInf {t : ℕ | C * α ^ t ≤ ε} := by
  delta mixingTime; rfl

/-! ### 2. Ergodicity, Weighted Inner Product, and Dirichlet Seminorm -/

/-- Ergodicity assumption on a transition matrix $P$: irreducible and aperiodic (every state has
strictly positive return probabilities for all sufficiently large step counts). -/
def IsErgodicChain {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) : Prop :=
  P.IsIrreducible ∧ ∀ x : S, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (P ^ k) x x

lemma isErgodicChain_def {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) :
    IsErgodicChain P =
      (P.IsIrreducible ∧ ∀ x : S, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (P ^ k) x x) := by
  delta IsErgodicChain; rfl

@[simp]
lemma isErgodicChain_iff {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) :
    IsErgodicChain P ↔
      P.IsIrreducible ∧ ∀ x : S, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (P ^ k) x x := by
  delta IsErgodicChain; rfl

/-- Stationary weighted inner product $\langle V, V' \rangle_D = \sum_s \pi(s) V(s) V'(s)$. -/
def dInner {S : Type*} [Fintype S] (π V V' : S → ℝ) : ℝ :=
  ∑ s : S, π s * (V s * V' s)

lemma dInner_def {S : Type*} [Fintype S] (π V V' : S → ℝ) :
    dInner π V V' = ∑ s : S, π s * (V s * V' s) := by
  delta dInner; rfl

@[simp]
lemma dInner_apply {S : Type*} [Fintype S] (π V V' : S → ℝ) :
    dInner π V V' = ∑ s : S, π s * (V s * V' s) :=
  dInner_def π V V'

/-- Squared $D$-norm $\|V\|_D^2 = \sum_s \pi(s) V(s)^2$. -/
def dNormSq {S : Type*} [Fintype S] (π V : S → ℝ) : ℝ :=
  dInner π V V

lemma dNormSq_def {S : Type*} [Fintype S] (π V : S → ℝ) :
    dNormSq π V = ∑ s : S, π s * (V s * V s) := by
  delta dNormSq; exact dInner_def π V V

@[simp]
lemma dNormSq_apply {S : Type*} [Fintype S] (π V : S → ℝ) :
    dNormSq π V = ∑ s : S, π s * V s ^ 2 := by
  simp [dNormSq_def, sq]

/-- Squared Dirichlet seminorm
$\|V\|_{\mathrm{Dir}}^2 = \frac{1}{2} \sum_{s, s'} \pi(s) P(s, s') (V(s') - V(s))^2$. -/
noncomputable def dirichletNormSq {S : Type*} [Fintype S] (π : S → ℝ) (P : Matrix S S ℝ)
    (V : S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ s : S, ∑ s' : S, π s * P s s' * (V s' - V s) ^ 2

lemma dirichletNormSq_def {S : Type*} [Fintype S] (π : S → ℝ) (P : Matrix S S ℝ) (V : S → ℝ) :
    dirichletNormSq π P V =
      (1 / 2 : ℝ) * ∑ s : S, ∑ s' : S, π s * P s s' * (V s' - V s) ^ 2 := by
  delta dirichletNormSq; rfl

@[simp]
lemma dirichletNormSq_apply {S : Type*} [Fintype S] (π : S → ℝ) (P : Matrix S S ℝ) (V : S → ℝ) :
    dirichletNormSq π P V =
      (1 / 2 : ℝ) * ∑ s : S, ∑ s' : S, π s * P s s' * (V s' - V s) ^ 2 :=
  dirichletNormSq_def π P V

/-! ### 3. Linear Function Approximation and TD(0) Semi-Gradients -/

/-- Feature matrix $\Phi \in \mathbb{R}^{S \times d}$ with rows $\phi(s)^\top$. -/
def featureMatrix {S : Type*} {d : ℕ} (ϕ : S → EuclideanSpace ℝ (Fin d)) :
    Matrix S (Fin d) ℝ :=
  Matrix.of fun s i ↦ ϕ s i

lemma featureMatrix_def {S : Type*} {d : ℕ} (ϕ : S → EuclideanSpace ℝ (Fin d)) :
    featureMatrix ϕ = Matrix.of fun s i ↦ ϕ s i := by
  delta featureMatrix; rfl

@[simp]
lemma featureMatrix_apply {S : Type*} {d : ℕ} (ϕ : S → EuclideanSpace ℝ (Fin d))
    (s : S) (i : Fin d) :
    featureMatrix ϕ s i = ϕ s i := by
  delta featureMatrix; rfl

/-- Linear value function approximation $V_\theta(s) = \langle \theta, \phi(s) \rangle$. -/
noncomputable def linearValue {S : Type*} {d : ℕ} (ϕ : S → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (s : S) : ℝ :=
  inner ℝ θ (ϕ s)

lemma linearValue_def {S : Type*} {d : ℕ} (ϕ : S → EuclideanSpace ℝ (Fin d)) :
    linearValue ϕ = fun θ s ↦ inner ℝ θ (ϕ s) := by
  delta linearValue; rfl

@[simp]
lemma linearValue_apply {S : Type*} {d : ℕ} (ϕ : S → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (s : S) :
    linearValue ϕ θ s = inner ℝ θ (ϕ s) := by
  delta linearValue; rfl

/-- Independent and bounded features assumption: $\Phi$ has full column rank $d$ (equivalently
$\theta \mapsto \Phi \theta$ is injective) and $\|\phi(s)\|_2 \le \phi_\infty$ with
$\phi_\infty > 0$. -/
def HasIndependentFeatures {S : Type*} {d : ℕ} (ϕ : S → EuclideanSpace ℝ (Fin d))
    (ϕInf : ℝ) : Prop :=
  0 < ϕInf ∧ Function.Injective (featureMatrix ϕ).mulVec ∧ ∀ s : S, ‖ϕ s‖ ≤ ϕInf

lemma hasIndependentFeatures_def {S : Type*} {d : ℕ} (ϕ : S → EuclideanSpace ℝ (Fin d))
    (ϕInf : ℝ) :
    HasIndependentFeatures ϕ ϕInf =
      (0 < ϕInf ∧ Function.Injective (featureMatrix ϕ).mulVec ∧ ∀ s : S, ‖ϕ s‖ ≤ ϕInf) := by
  delta HasIndependentFeatures; rfl

/-- Sample TD(0) semi-gradient
$g(\theta, (s, s')) = (r^\mu(s, s') + \gamma V_\theta(s') - V_\theta(s))\,\phi(s)$. -/
noncomputable def tdSemiGrad {S A : Type*} [Fintype A] {d : ℕ}
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (o : S × S) :
    EuclideanSpace ℝ (Fin d) :=
  (inducedReward mdp μ o.1 o.2 + mdp.gamma * linearValue ϕ θ o.2 - linearValue ϕ θ o.1) • ϕ o.1

lemma tdSemiGrad_def {S A : Type*} [Fintype A] {d : ℕ}
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) :
    tdSemiGrad mdp μ ϕ = fun θ o ↦
      (inducedReward mdp μ o.1 o.2 + mdp.gamma * linearValue ϕ θ o.2 - linearValue ϕ θ o.1) •
        ϕ o.1 := by
  delta tdSemiGrad; rfl

@[simp]
lemma tdSemiGrad_apply {S A : Type*} [Fintype A] {d : ℕ}
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (o : S × S) :
    tdSemiGrad mdp μ ϕ θ o =
      (inducedReward mdp μ o.1 o.2 + mdp.gamma * linearValue ϕ θ o.2 - linearValue ϕ θ o.1) •
        ϕ o.1 := by
  delta tdSemiGrad; rfl

/-- Stationary TD(0) mean field
$\bar{g}(\theta) = \sum_{s, s'} \pi(s) P^\mu(s, s') g(\theta, (s, s'))$. -/
noncomputable def stationarySemiGrad {S A : Type*} [Fintype S] [Fintype A] {d : ℕ}
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ s : S, ∑ s' : S, (π s * inducedMatrix mdp μ s s') • tdSemiGrad mdp μ ϕ θ (s, s')

lemma stationarySemiGrad_def {S A : Type*} [Fintype S] [Fintype A] {d : ℕ}
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) :
    stationarySemiGrad mdp μ π ϕ = fun θ ↦
      ∑ s : S, ∑ s' : S, (π s * inducedMatrix mdp μ s s') • tdSemiGrad mdp μ ϕ θ (s, s') := by
  delta stationarySemiGrad; rfl

@[simp]
lemma stationarySemiGrad_apply {S A : Type*} [Fintype S] [Fintype A] {d : ℕ}
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    stationarySemiGrad mdp μ π ϕ θ =
      ∑ s : S, ∑ s' : S, (π s * inducedMatrix mdp μ s s') • tdSemiGrad mdp μ ϕ θ (s, s') := by
  delta stationarySemiGrad; rfl

/-- Projected Bellman fixed-point characterization of $\theta^*$:
$V_{\theta^*} = \Pi_D T^\mu(V_{\theta^*})$, i.e., $T^\mu(V_{\theta^*}) - V_{\theta^*}$ is
$D$-orthogonal to $\{V_\theta : \theta \in \mathbb{R}^d\}$. -/
def IsProjectedBellmanFixedPoint {S A : Type*} [Fintype S] [Fintype A] {d : ℕ}
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ θ : EuclideanSpace ℝ (Fin d),
    dInner π (linearValue ϕ θ)
      (fun s ↦ bellmanOp mdp μ (linearValue ϕ θStar) s - linearValue ϕ θStar s) = 0

lemma isProjectedBellmanFixedPoint_def {S A : Type*} [Fintype S] [Fintype A] {d : ℕ}
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d)) :
    IsProjectedBellmanFixedPoint mdp μ π ϕ θStar =
      (∀ θ : EuclideanSpace ℝ (Fin d),
        dInner π (linearValue ϕ θ)
          (fun s ↦ bellmanOp mdp μ (linearValue ϕ θStar) s - linearValue ϕ θStar s) = 0) := by
  delta IsProjectedBellmanFixedPoint; rfl

/-! ### 4. Potential Function and Projection-Free TD(0) Algorithm -/

/-- Liu--Olshevsky potential function
$f(\theta) = (1 - \gamma)\|V_\theta - V_{\theta^*}\|_D^2
  + \gamma \|V_\theta - V_{\theta^*}\|_{\mathrm{Dir}}^2$. -/
noncomputable def tdPotential {S A : Type*} [Fintype S] [Fintype A] {d : ℕ}
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θStar θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - mdp.gamma) * dNormSq π (fun s ↦ linearValue ϕ θ s - linearValue ϕ θStar s) +
    mdp.gamma *
      dirichletNormSq π (inducedMatrix mdp μ) (fun s ↦ linearValue ϕ θ s - linearValue ϕ θStar s)

lemma tdPotential_def {S A : Type*} [Fintype S] [Fintype A] {d : ℕ}
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d)) :
    tdPotential mdp μ π ϕ θStar = fun θ ↦
      (1 - mdp.gamma) * dNormSq π (fun s ↦ linearValue ϕ θ s - linearValue ϕ θStar s) +
        mdp.gamma * dirichletNormSq π (inducedMatrix mdp μ)
          (fun s ↦ linearValue ϕ θ s - linearValue ϕ θStar s) := by
  delta tdPotential; rfl

@[simp]
lemma tdPotential_apply {S A : Type*} [Fintype S] [Fintype A] {d : ℕ}
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θStar θ : EuclideanSpace ℝ (Fin d)) :
    tdPotential mdp μ π ϕ θStar θ =
      (1 - mdp.gamma) * dNormSq π (fun s ↦ linearValue ϕ θ s - linearValue ϕ θStar s) +
        mdp.gamma * dirichletNormSq π (inducedMatrix mdp μ)
          (fun s ↦ linearValue ϕ θ s - linearValue ϕ θStar s) := by
  delta tdPotential; rfl

/-- Projection-free TD(0) stepsize
$\eta_t = \frac{1}{c\,\phi_\infty^2 \log T \log(t + 3)\sqrt{t + 1}}$. -/
noncomputable def tdStepsize (c ϕInf : ℝ) (T t : ℕ) : ℝ :=
  1 / (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((t : ℝ) + 3) * Real.sqrt ((t : ℝ) + 1))

lemma tdStepsize_def (c ϕInf : ℝ) (T t : ℕ) :
    tdStepsize c ϕInf T t =
      1 / (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((t : ℝ) + 3) *
        Real.sqrt ((t : ℝ) + 1)) := by
  delta tdStepsize; rfl

@[simp]
lemma tdStepsize_apply (c ϕInf : ℝ) (T t : ℕ) :
    tdStepsize c ϕInf T t =
      1 / (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((t : ℝ) + 3) *
        Real.sqrt ((t : ℝ) + 1)) := by
  delta tdStepsize; rfl

/-- Projection-free TD(0) parameter trajectory along state sequence `(traj t)_{t \ge 0}`
initialized at $\theta_0 = 0$: $\theta_{t+1} = \theta_t + \eta_t g(\theta_t, (s_t, s_{t+1}))$. -/
noncomputable def tdIterate {S A : Type*} [Fintype A] {d : ℕ}
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (c ϕInf : ℝ) (T : ℕ) (traj : ℕ → S) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 =>
    let θt := tdIterate mdp μ ϕ c ϕInf T traj t
    θt + tdStepsize c ϕInf T t • tdSemiGrad mdp μ ϕ θt (traj t, traj (t + 1))

@[simp]
lemma tdIterate_zero {S A : Type*} [Fintype A] {d : ℕ}
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (c ϕInf : ℝ) (T : ℕ) (traj : ℕ → S) :
    tdIterate mdp μ ϕ c ϕInf T traj 0 = 0 := by
  simp [tdIterate]

@[simp]
lemma tdIterate_succ {S A : Type*} [Fintype A] {d : ℕ}
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (c ϕInf : ℝ) (T : ℕ) (traj : ℕ → S) (t : ℕ) :
    tdIterate mdp μ ϕ c ϕInf T traj (t + 1) =
      tdIterate mdp μ ϕ c ϕInf T traj t +
        tdStepsize c ϕInf T t •
          tdSemiGrad mdp μ ϕ (tdIterate mdp μ ϕ c ϕInf T traj t) (traj t, traj (t + 1)) := by
  simp [tdIterate]

/-- Stepsize-weighted average iterate
$\bar{\theta}_T = \frac{1}{\sum_{i=0}^{T-1} \eta_i} \sum_{k=0}^{T-1} \eta_k \theta_k$. -/
noncomputable def tdAvgIterate {d : ℕ} (c ϕInf : ℝ) (T : ℕ)
    (θs : ℕ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (∑ i ∈ range T, tdStepsize c ϕInf T i)⁻¹ •
    ∑ k ∈ range T, tdStepsize c ϕInf T k • θs k

lemma tdAvgIterate_def {d : ℕ} (c ϕInf : ℝ) (T : ℕ)
    (θs : ℕ → EuclideanSpace ℝ (Fin d)) :
    tdAvgIterate c ϕInf T θs =
      (∑ i ∈ range T, tdStepsize c ϕInf T i)⁻¹ •
        ∑ k ∈ range T, tdStepsize c ϕInf T k • θs k := by
  delta tdAvgIterate; rfl

/-- Envelope sequence $\ell(\theta) = r_\infty \phi_\infty + 2 \phi_\infty^2 \|\theta\|_2$. -/
noncomputable def tdGradBoundSeq {d : ℕ} (rInf ϕInf : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  rInf * ϕInf + 2 * ϕInf ^ 2 * ‖θ‖

lemma tdGradBoundSeq_def {d : ℕ} (rInf ϕInf : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    tdGradBoundSeq rInf ϕInf θ = rInf * ϕInf + 2 * ϕInf ^ 2 * ‖θ‖ := by
  delta tdGradBoundSeq; rfl

@[simp]
lemma tdGradBoundSeq_apply {d : ℕ} (rInf ϕInf : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    tdGradBoundSeq rInf ϕInf θ = rInf * ϕInf + 2 * ϕInf ^ 2 * ‖θ‖ := by
  delta tdGradBoundSeq; rfl

/-- Iterate-bound multiplier $\rho_c$ for $c > 15 + 18\sqrt{2}$ (`arxiv.tex:472,1577,1648-1650`). -/
noncomputable def rhoConst (c : ℝ) : ℝ :=
  (2 * c ^ 2 + 36 * c + 434) / (2 * (c ^ 2 - 30 * c - 423)) +
    Real.sqrt ((4 * c ^ 4 + 256 * c ^ 3 + 128 * c ^ 2 - 29808 * c - 4532) /
      (4 * (c ^ 2 - 30 * c - 423) ^ 2))

lemma rhoConst_def (c : ℝ) :
    rhoConst c =
      (2 * c ^ 2 + 36 * c + 434) / (2 * (c ^ 2 - 30 * c - 423)) +
        Real.sqrt ((4 * c ^ 4 + 256 * c ^ 3 + 128 * c ^ 2 - 29808 * c - 4532) /
          (4 * (c ^ 2 - 30 * c - 423) ^ 2)) := by
  delta rhoConst; rfl

/-- Horizon burn-in condition $\log T \ge \frac{2}{\log^3(1/\alpha)}$ with $T \ge 1$
(`arxiv.tex:470,1371,1567`). -/
def IsValidHorizon (T : ℕ) (α : ℝ) : Prop :=
  1 ≤ T ∧ 2 / Real.log (1 / α) ^ 3 ≤ Real.log (T : ℝ)

lemma isValidHorizon_def (T : ℕ) (α : ℝ) :
    IsValidHorizon T α =
      (1 ≤ T ∧ 2 / Real.log (1 / α) ^ 3 ≤ Real.log (T : ℝ)) := by
  delta IsValidHorizon; rfl

end Papers.arxiv_2506_01052
