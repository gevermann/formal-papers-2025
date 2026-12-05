module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoqin Zhao, Zan Li, Jiangbo Si, Rui Huang,
   Hang Hu, Tony Q. S. Quek, Naofal Al-Dhahir, "DRL-Based Robust Multi-Timescale Anti-Jamming
   Approaches under State Uncertainty", arXiv:2511.03305 (v1), https://arxiv.org/abs/2511.03305.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.WorstCaseBellman
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2511_03305.SystemModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projected Gradient Descent-Assisted DDQN (PGD-DDQN) and Worst-Case Bellman Contraction

Formalizes Section III (DDQN target and Bellman loss, PGD adversarial state perturbation,
worst-case Bellman operator $\mathcal{T}$ under bounded state uncertainty, Lemma 1 contraction
and unique fixed-point convergence, worst-case optimal policy formulation, and supervisory
regularization loss) and Appendix B (Proof of Lemma 1) of Haoqin Zhao, Zan Li, Jiangbo Si,
Rui Huang, Hang Hu, Tony Q. S. Quek, and Naofal Al-Dhahir,
"DRL-Based Robust Multi-Timescale Anti-Jamming Approaches under State Uncertainty"
(`arXiv:2511.03305v1`).

## Main declarations

- `Papers.arxiv_2511_03305.ddqnTarget`, `Papers.arxiv_2511_03305.ddqnBellmanLoss`:
  Double Deep Q-Network target value $y = r + \gamma Q_{\mathrm{tar}}(s', a^*; \theta')$ and
  squared Bellman error loss (Eq. (9)–(10), Eq. (21)).
- `Papers.arxiv_2511_03305.l2BallProject`, `Papers.arxiv_2511_03305.pgdPerturbLoss`,
  `Papers.arxiv_2511_03305.pgdStep`, `Papers.arxiv_2511_03305.pgdIterate`:
  Euclidean $\ell_2$-ball projection $\Pi_{B_{\varepsilon'}(x_0)}$, adversarial margin loss, and
  multi-step PGD perturbation updates staying inside $\bar{B}_{\varepsilon'}(s_0)$ (Eq. (11)–(12),
  (17)–(18)).
- `Papers.arxiv_2511_03305.channelPerturbRadius`, `Papers.arxiv_2511_03305.stateL2Ball`:
  per-channel observation error radius $\varepsilon' = I \cdot \varepsilon$ and closed $\ell_2$
  perturbation ball $\bar{B}_{\varepsilon'}(\mathrm{obs}(s))$ (Eq. (16)).
- `Papers.arxiv_2511_03305.lemma1_worstCaseBellman_contraction`,
  `Papers.arxiv_2511_03305.lemma1_unique_fixedPoint`,
  `Papers.arxiv_2511_03305.lemma1_exists_worstCase_perturbation`:
  Lemma 1 & Appendix B proving that the worst-case Bellman operator $\mathcal{T}$ is a
  $\gamma$-contraction on $(S \to \mathbb{R}, \|\cdot\|_\infty)$ with a unique fixed point
  $\tilde{V}_{\tilde{s}^*}^{\pi_f}$ attained by a worst-case perturbed state $\tilde{s}^*$
  (Eq. (13)–(14), Appendix B Eq. (B.1)–(B.5)).
- `Papers.arxiv_2511_03305.worstCase_value_le_nominal_value`,
  `Papers.arxiv_2511_03305.exists_worstCase_optimal_policy`:
  worst-case value lower bound and existence of a worst-case optimal policy $\pi^*$ (Eq. (15)).
- `Papers.arxiv_2511_03305.pgdRegLoss`, `Papers.arxiv_2511_03305.pgdTotalLoss`,
  `Papers.arxiv_2511_03305.pgd_action_alignment_of_regLoss_neg`:
  PGD-DDQN supervisory regularization loss $\mathcal{L}_*^f$, composite loss $\mathcal{L}_1^f$,
  and action-alignment certificate (Eq. (20)–(24)).

## Source correspondence

- `arXiv:2511.03305`:
  `DRL-Based_Robust_Multi-Timescale_Anti-Jamming_Approaches_under_State_Uncertainty.tex`:
  - Section III-A (Eq. (9)–(12)):
    `ddqnTarget`, `ddqnBellmanLoss`, `l2BallProject`, `pgdStep`, `pgdIterate`.
  - Section III-B (Eq. (13)–(15)) and Appendix B (Eq. (B.1)–(B.5)):
    `stateL2Ball`, `lemma1_worstCaseBellman_contraction`, `lemma1_unique_fixedPoint`,
    `lemma1_exists_worstCase_perturbation`, `worstCase_value_le_nominal_value`,
    `exists_worstCase_optimal_policy`.
  - Section III-C (Eq. (16)–(24)):
    `channelPerturbRadius`, `pgdPerturbLoss`, `pgdRegLoss`, `pgdTotalLoss`,
    `pgd_action_alignment_of_regLoss_neg`.
-/

public section
noncomputable section

open scoped NNReal

namespace Papers.arxiv_2511_03305

/-! ### Section III-A & III-C: DDQN Loss and PGD Perturbation Updates -/

section DDQNAndPGD

/-- Double Deep Q-Network (DDQN) target value
$y = r + \gamma \cdot Q_{\mathrm{tar}}(s', \arg\max_{a'} Q_{\mathrm{cur}}(s', a'; \theta); \theta')$
(Eq. (9)). -/
def ddqnTarget (r γ qTarNext : ℝ) : ℝ :=
  r + γ * qTarNext

/-- Squared Bellman error loss
$\mathcal{L}_{\mathrm{true}} = (y - Q_{\mathrm{cur}}(s, a; \theta))^2$ (Eq. (10), Eq. (21)). -/
def ddqnBellmanLoss (target qCur : ℝ) : ℝ :=
  (target - qCur) ^ 2

theorem ddqnBellmanLoss_nonneg (target qCur : ℝ) : 0 ≤ ddqnBellmanLoss target qCur := by
  unfold ddqnBellmanLoss
  exact sq_nonneg _

/-- Euclidean $\ell_2$-ball projection $\Pi_{B_{\varepsilon'}(x_0)}(x)$ in
`EuclideanSpace ℝ (Fin n)` onto the closed ball of radius $\varepsilon' \ge 0$ centered at $x_0$
(Eq. (12), Eq. (18)). -/
def l2BallProject {n : ℕ} (ε' : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if ‖x - x₀‖ ≤ ε' then x else x₀ + (ε' / ‖x - x₀‖) • (x - x₀)

/-- If $x$ already lies in $\bar{B}_{\varepsilon'}(x_0)$, `l2BallProject` leaves $x$ unchanged. -/
theorem l2BallProject_of_mem {n : ℕ} {ε' : ℝ} {x₀ x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall x₀ ε') :
    l2BallProject ε' x₀ x = x := by
  unfold l2BallProject
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- For every $\varepsilon' \ge 0$ and $x \in \mathbb{R}^n$, the projected point
$\Pi_{B_{\varepsilon'}(x_0)}(x)$ lies in the closed $\ell_2$ ball $\bar{B}_{\varepsilon'}(x_0)$. -/
theorem l2BallProject_mem_closedBall {n : ℕ} {ε' : ℝ} (hε : 0 ≤ ε')
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    l2BallProject ε' x₀ x ∈ Metric.closedBall x₀ ε' := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  unfold l2BallProject
  by_cases hle : ‖x - x₀‖ ≤ ε'
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
    exact hle
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
    have hpos : 0 < ‖x - x₀‖ := lt_of_le_of_lt hε (not_le.mp hle)
    have hne : ‖x - x₀‖ ≠ 0 := ne_of_gt hpos
    have hsub : x₀ + (ε' / ‖x - x₀‖) • (x - x₀) - x₀ = (ε' / ‖x - x₀‖) • (x - x₀) := by
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg hε (le_of_lt hpos)),
      div_mul_cancel₀ _ hne]

/-- Single-step Projected Gradient Descent (PGD) update
$\tilde{s}_{k+1} = \Pi_{B_{\varepsilon'}(s_0)}(\tilde{s}_k + \alpha \cdot
\mathrm{sign}(\nabla \mathcal{L}))$ (Eq. (12), Eq. (18)). -/
def pgdStep {n : ℕ} (ε' α : ℝ)
    (s₀ sCur gradSign : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  l2BallProject ε' s₀ (sCur + α • gradSign)

/-- Multi-step PGD trajectory initialized at $\tilde{s}_0 \in \bar{B}_{\varepsilon'}(s_0)$ with
step size $\alpha$ and sign-gradient sequence `gradSigns`. -/
def pgdIterate {n : ℕ} (ε' α : ℝ) (s₀ sInit : EuclideanSpace ℝ (Fin n))
    (gradSigns : ℕ → EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => l2BallProject ε' s₀ sInit
  | k + 1 => pgdStep ε' α s₀ (pgdIterate ε' α s₀ sInit gradSigns k) (gradSigns k)

/-- Every iterate of PGD remains inside the closed $\ell_2$ perturbation ball
$\bar{B}_{\varepsilon'}(s_0)$ whenever $\varepsilon' \ge 0$. -/
theorem pgdIterate_mem_closedBall {n : ℕ} {ε' : ℝ} (hε : 0 ≤ ε') (α : ℝ)
    (s₀ sInit : EuclideanSpace ℝ (Fin n))
    (gradSigns : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pgdIterate ε' α s₀ sInit gradSigns k ∈ Metric.closedBall s₀ ε' := by
  cases k with
  | zero => exact l2BallProject_mem_closedBall hε s₀ sInit
  | succ m => exact l2BallProject_mem_closedBall hε s₀ _

/-- Per-channel observation error radius $\varepsilon' = I \cdot \varepsilon$ induced by $I$
jammers each having power sensing error $\|\Delta p_{j,i}\|_2 \le \varepsilon$ (Eq. (16)). -/
def channelPerturbRadius (I : ℕ) (ε : ℝ) : ℝ := (I : ℝ) * ε

/-- When each of $I$ jammers has bounded power perturbation $\|\Delta p_{j,i}\|_2 \le \varepsilon$,
the single-channel perceived power perturbation lies in the closed $\ell_2$ ball of radius
$\varepsilon' = I \cdot \varepsilon$ in `EuclideanSpace ℝ (Fin 1)`. -/
theorem singleChannel_obs_mem_closedBall {I : ℕ} {ε : ℝ}
    {deltaP : Fin I → ℝ} (herr : IsBoundedJammerError ε deltaP)
    (sObs sTrue : EuclideanSpace ℝ (Fin 1))
    (hdiff : sObs.ofLp 0 - sTrue.ofLp 0 = ∑ i : Fin I, deltaP i) :
    sObs ∈ Metric.closedBall sTrue (channelPerturbRadius I ε) := by
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
    sq_abs]
  rw [Real.sqrt_sq_eq_abs]
  have hsub : (sObs - sTrue).ofLp 0 = ∑ i : Fin I, deltaP i := by
    simpa [PiLp.sub_apply] using hdiff
  rw [hsub]
  exact abs_sum_deltaP_le herr

end DDQNAndPGD

/-! ### Section III-B & Appendix B: Worst-Case Bellman Operator and Lemma 1 -/

section Lemma1WorstCaseBellman

/-- Closed $\ell_2$-norm perturbation ball
$B_{\varepsilon'}(s) = \{ \tilde{s} \in \mathbb{R}^n \mid
\|\tilde{s} - \mathrm{obs}(s)\|_2 \le \varepsilon' \}$
around the true state observation $\mathrm{obs}(s)$ (Section II-C, Section III-B). -/
def stateL2Ball {S : Type*} {n : ℕ}
    (obs : S → EuclideanSpace ℝ (Fin n)) (ε' : ℝ) (s : S) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall (obs s) ε'

/-- For $\varepsilon' \ge 0$, every perturbation ball $B_{\varepsilon'}(s)$ is nonempty (since
$\mathrm{obs}(s) \in B_{\varepsilon'}(s)$). -/
theorem stateL2Ball_nonempty {S : Type*} {n : ℕ}
    (obs : S → EuclideanSpace ℝ (Fin n)) {ε' : ℝ} (hε : 0 ≤ ε') (s : S) :
    (stateL2Ball obs ε' s).Nonempty :=
  ⟨obs s, Metric.mem_closedBall_self hε⟩

/-- In finite-dimensional Euclidean observation space `EuclideanSpace ℝ (Fin n)`, every closed
perturbation ball $B_{\varepsilon'}(s)$ is compact. -/
theorem stateL2Ball_isCompact {S : Type*} {n : ℕ}
    (obs : S → EuclideanSpace ℝ (Fin n)) (ε' : ℝ) (s : S) :
    IsCompact (stateL2Ball obs ε' s) :=
  isCompact_closedBall (obs s) ε'

/-- **Lemma 1 (Contraction Mapping, Section III-B & Appendix B Eq. (B.5))**: for any fixed policy
$\pi_f(a \mid \tilde{s})$, discount factor $\gamma \in [0, 1)$, and perturbation radius
$\varepsilon' \ge 0$, the worst-case Bellman operator $\mathcal{T}$ on `S → ℝ` is a
$\gamma$-contraction in the supremum norm. -/
theorem lemma1_worstCaseBellman_contraction {S A : Type*} [Fintype S] [Finite A] {n : ℕ}
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (obs : S → EuclideanSpace ℝ (Fin n)) {ε' : ℝ} (hε : 0 ≤ ε')
    (π : EuclideanSpace ℝ (Fin n) → PMF A) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0)
      (ProbabilityTheory.worstCaseBellmanOp P r γ (stateL2Ball obs ε') π) :=
  ProbabilityTheory.contractingWith_worstCaseBellmanOp P r hγ₀ hγ₁
    (stateL2Ball obs ε') (stateL2Ball_nonempty obs hε) π

/-- **Lemma 1 (Unique Fixed Point & Value-Iteration Convergence, Section III-B & Appendix B)**:
under $\gamma \in [0, 1)$ and $\varepsilon' \ge 0$, the worst-case Bellman operator $\mathcal{T}$
admits a unique fixed-point value function $\tilde{V}_{\tilde{s}^*}^{\pi_f}$ satisfying
$\mathcal{T} \tilde{V}_{\tilde{s}^*}^{\pi_f} = \tilde{V}_{\tilde{s}^*}^{\pi_f}$, and Bellman
iteration converges geometrically at rate $\gamma^k / (1 - \gamma)$. -/
theorem lemma1_unique_fixedPoint {S A : Type*} [Fintype S] [Finite A] {n : ℕ}
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (obs : S → EuclideanSpace ℝ (Fin n)) {ε' : ℝ} (hε : 0 ≤ ε')
    (π : EuclideanSpace ℝ (Fin n) → PMF A) :
    let vStar := ProbabilityTheory.worstCasePolicyValue P r hγ₀ hγ₁
      (stateL2Ball obs ε') (stateL2Ball_nonempty obs hε) π
    ProbabilityTheory.worstCaseBellmanOp P r γ (stateL2Ball obs ε') π vStar = vStar ∧
      (∀ v : S → ℝ,
        ProbabilityTheory.worstCaseBellmanOp P r γ (stateL2Ball obs ε') π v = v → v = vStar) ∧
      (∀ (v₀ : S → ℝ) (k : ℕ),
        ‖(ProbabilityTheory.worstCaseBellmanOp P r γ (stateL2Ball obs ε') π)^[k] v₀ - vStar‖ ≤
          γ ^ k / (1 - γ) *
            ‖ProbabilityTheory.worstCaseBellmanOp P r γ (stateL2Ball obs ε') π v₀ - v₀‖) := by
  refine ⟨ProbabilityTheory.worstCaseBellmanOp_worstCasePolicyValue P r hγ₀ hγ₁
      (stateL2Ball obs ε') (stateL2Ball_nonempty obs hε) π,
    fun v hv ↦ ProbabilityTheory.worstCasePolicyValue_unique P r hγ₀ hγ₁
      (stateL2Ball obs ε') (stateL2Ball_nonempty obs hε) π hv,
    fun v₀ k ↦ ProbabilityTheory.norm_iterate_worstCaseBellmanOp_sub_le P r hγ₀ hγ₁
      (stateL2Ball obs ε') (stateL2Ball_nonempty obs hε) π v₀ k⟩

/-- **Lemma 1 (Existence of Worst-Case Perturbed State $\tilde{s}^*$, Section III-B)**: when the
policy $\tilde{s} \mapsto \pi_f(a \mid \tilde{s})$ is continuous on the closed $\ell_2$
perturbation ball $\bar{B}_{\varepsilon'}(\mathrm{obs}(s))$, there exists a worst-case perturbed
state map $\tilde{s}^* : S \to \bar{B}_{\varepsilon'}(\mathrm{obs}(s))$ realizing
$\tilde{V}_{\tilde{s}^*}^{\pi_f}$ as the exact policy value under $\tilde{s}^*$. -/
theorem lemma1_exists_worstCase_perturbation {S A : Type*} [Fintype S] [Fintype A] {n : ℕ}
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (obs : S → EuclideanSpace ℝ (Fin n)) {ε' : ℝ} (hε : 0 ≤ ε')
    (π : EuclideanSpace ℝ (Fin n) → PMF A)
    (hπ : ∀ a : A, Continuous (fun sTilde : EuclideanSpace ℝ (Fin n) ↦ (π sTilde a).toReal)) :
    ∃ sStar : S → EuclideanSpace ℝ (Fin n),
      (∀ s, sStar s ∈ stateL2Ball obs ε' s) ∧
      ProbabilityTheory.worstCasePolicyValue P r hγ₀ hγ₁
          (stateL2Ball obs ε') (stateL2Ball_nonempty obs hε) π =
        ProbabilityTheory.randPolicyValue P r hγ₀ hγ₁ (fun s ↦ π (sStar s)) :=
  ProbabilityTheory.exists_worstCasePolicyValue_eq_randPolicyValue_of_isCompact
    P r hγ₀ hγ₁ (stateL2Ball obs ε') (stateL2Ball_isCompact obs ε')
    (stateL2Ball_nonempty obs hε) π hπ

/-- **Worst-Case Performance Degradation Bound (Section III-B)**: the worst-case perturbed value
function $\tilde{V}_{\tilde{s}^*}^{\pi_f}$ never exceeds the unperturbed value function
$V^{\pi_f}$ under true observations $\mathrm{obs}(s)$. -/
theorem worstCase_value_le_nominal_value {S A : Type*} [Fintype S] [Fintype A] {n : ℕ}
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (obs : S → EuclideanSpace ℝ (Fin n)) {ε' : ℝ} (hε : 0 ≤ ε')
    (π : EuclideanSpace ℝ (Fin n) → PMF A) :
    ProbabilityTheory.worstCasePolicyValue P r hγ₀ hγ₁
        (stateL2Ball obs ε') (stateL2Ball_nonempty obs hε) π ≤
      ProbabilityTheory.randPolicyValue P r hγ₀ hγ₁ (fun s ↦ π (obs s)) :=
  ProbabilityTheory.worstCasePolicyValue_le_randPolicyValue P r hγ₀ hγ₁
    (stateL2Ball obs ε') (stateL2Ball_nonempty obs hε) π obs
    (fun _ ↦ Metric.mem_closedBall_self hε)

/-- **Existence of Worst-Case Optimal Policy (Eq. (15))**: over any nonempty compact set
`policySet` of observation-dependent policies (for instance, neural-network policies
parameterized by a compact weight set) for which $\pi \mapsto \tilde{V}_{\tilde{s}^*}^{\pi}(s)$
is continuous, there exists an optimal robust policy $\pi^* \in \mathrm{policySet}$ maximizing
any state-weighted worst-case return. -/
theorem exists_worstCase_optimal_policy {S A : Type*} [Fintype S] [Finite A] {n : ℕ}
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (obs : S → EuclideanSpace ℝ (Fin n)) {ε' : ℝ} (hε : 0 ≤ ε')
    {policySet : Set (EuclideanSpace ℝ (Fin n) → PMF A)}
    [TopologicalSpace (EuclideanSpace ℝ (Fin n) → PMF A)]
    (hComp : IsCompact policySet) (hNe : policySet.Nonempty)
    (hcont : ∀ s : S, Continuous (fun π : EuclideanSpace ℝ (Fin n) → PMF A ↦
      ProbabilityTheory.worstCasePolicyValue P r hγ₀ hγ₁
        (stateL2Ball obs ε') (stateL2Ball_nonempty obs hε) π s))
    (w : S → ℝ) :
    ∃ πStar ∈ policySet, ∀ π ∈ policySet,
      ∑ s : S, w s * ProbabilityTheory.worstCasePolicyValue P r hγ₀ hγ₁
        (stateL2Ball obs ε') (stateL2Ball_nonempty obs hε) π s ≤
      ∑ s : S, w s * ProbabilityTheory.worstCasePolicyValue P r hγ₀ hγ₁
        (stateL2Ball obs ε') (stateL2Ball_nonempty obs hε) πStar s := by
  have hobj : Continuous (fun π : EuclideanSpace ℝ (Fin n) → PMF A ↦
      ∑ s : S, w s * ProbabilityTheory.worstCasePolicyValue P r hγ₀ hγ₁
        (stateL2Ball obs ε') (stateL2Ball_nonempty obs hε) π s) := by
    fun_prop
  exact hComp.exists_isMaxOn hNe hobj.continuousOn

end Lemma1WorstCaseBellman

/-! ### Section III-C: PGD Regularization and Supervisory Action Alignment -/

section PGDRegularization

private lemma erase_nonempty_of_one_lt {n : ℕ} (hn : 1 < n) (aStar : Fin n) :
    (Finset.univ.erase aStar).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hcard : (Finset.univ.erase aStar).card = 0 := by rw [hemp]; rfl
  rw [Finset.card_erase_of_mem (Finset.mem_univ aStar), Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- PGD adversarial margin loss
$\mathcal{L}(\tilde{s}, y) = \max_{a \ne a^*} (\tilde{Q}_{\mathrm{cur}}(\tilde{s}, a) -
\tilde{Q}_{\mathrm{cur}}(\tilde{s}, a^*))$ (Eq. (17)). -/
def pgdPerturbLoss {n : ℕ} (hn : 1 < n) (qPert : Fin n → ℝ) (aStar : Fin n) : ℝ :=
  (Finset.univ.erase aStar).sup' (erase_nonempty_of_one_lt hn aStar)
    fun a ↦ qPert a - qPert aStar

/-- PGD-DDQN supervisory regularization loss
$\mathcal{L}_*^f = \max \{ \max_{a \ne a^*} (\tilde{Q}_{\mathrm{cur}}(\tilde{s}^*, a) -
\tilde{Q}_{\mathrm{cur}}(\tilde{s}^*, a^*)), \delta \}$ with $\delta < 0$ (Eq. (20)). -/
def pgdRegLoss {n : ℕ} (hn : 1 < n) (qPert : Fin n → ℝ) (aStar : Fin n) (δ : ℝ) : ℝ :=
  max (pgdPerturbLoss hn qPert aStar) δ

/-- Composite PGD-DDQN training loss
$\mathcal{L}_1 = \omega_1 \mathcal{L}_{\mathrm{true}} + (1 - \omega_1) \mathcal{L}_*$
for frequency, power, and modulation networks (Eq. (22)–(24)). -/
def pgdTotalLoss (ω₁ lTrue lStar : ℝ) : ℝ :=
  ω₁ * lTrue + (1 - ω₁) * lStar

/-- The PGD regularization loss is bounded below by the negative margin threshold $\delta$. -/
theorem pgdRegLoss_ge_delta {n : ℕ} (hn : 1 < n) (qPert : Fin n → ℝ) (aStar : Fin n) (δ : ℝ) :
    δ ≤ pgdRegLoss hn qPert aStar δ := by
  unfold pgdRegLoss
  exact le_max_right _ _

/-- **PGD-DDQN Action Alignment Guarantee (Section III-C)**: whenever the supervisory
regularization loss satisfies $\mathcal{L}_* < 0$, every suboptimal action $a \ne a^*$ has
strictly lower perturbed Q-value
$\tilde{Q}_{\mathrm{cur}}(\tilde{s}^*, a) < \tilde{Q}_{\mathrm{cur}}(\tilde{s}^*, a^*)$,
guaranteeing that the greedy policy under $\tilde{s}^*$ selects the true-state optimal action
$a^*$. -/
theorem pgd_action_alignment_of_regLoss_neg {n : ℕ} (hn : 1 < n)
    {qPert : Fin n → ℝ} {aStar : Fin n} {δ : ℝ}
    (hreg : pgdRegLoss hn qPert aStar δ < 0) :
    ∀ a : Fin n, a ≠ aStar → qPert a < qPert aStar := by
  intro a ha
  have hpert : pgdPerturbLoss hn qPert aStar < 0 :=
    lt_of_le_of_lt (le_max_left _ _) hreg
  have hmem : a ∈ Finset.univ.erase aStar := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
  have hle : qPert a - qPert aStar ≤ pgdPerturbLoss hn qPert aStar :=
    Finset.le_sup' (fun b ↦ qPert b - qPert aStar) hmem
  linarith

end PGDRegularization

end Papers.arxiv_2511_03305
