module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nan Qi, Haoxuan Liu, Theodoros A. Tsiftsis, Alexandros-Apostolos A. Boulogeorgos, Fuhui Zhou,
Shi Jin, and Qihui Wu, "Coalition Formation for Heterogeneous Federated Learning Enabled Channel
Estimation in RIS-assisted Cell-free MIMO", arXiv:2502.05538 (v1),
https://arxiv.org/abs/2502.05538. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# DQN Coalition Formation State-Action-Reward and Qmix Monotonicity

This module formalizes Sections III-D.1 and III-D.2 (including Figure 7, `Qmix_CFFL4.jpg`) of
Nan Qi, Haoxuan Liu, Theodoros A. Tsiftsis, Alexandros-Apostolos A. Boulogeorgos, Fuhui Zhou,
Shi Jin, and Qihui Wu, *Coalition Formation for Heterogeneous Federated Learning Enabled Channel
Estimation in RIS-assisted Cell-free MIMO* (`arXiv:2502.05538v1`).

## Main declarations

- **DQN-enabled CFFL state, action, and reward (Section III-D.1)**:
  `dqnCoalitionMembers`, `dqnStandaloneMembers`, `dqnCoalitionSizes`,
  `sum_dqnCoalitionSizes_add_standalone`, `sum_dqnCoalitionSizes_le_card`,
  `avgNmse`, `cfflReward`, `cfflReward_lt_iff_avgNmse_lt`.
- **Qmix mixing network monotonicity and decentralized greedy execution (Section III-D.2 &
  Figure 7)**:
  `qmixMixingNetwork`, `qmixMixingNetwork_monotone`, `qmix_decentralized_execution_optimal`.

## Source correspondence

- `single_col.tex` (`arXiv:2502.05538v1`):
  Section III-D.1 ($S_t = \{C_t, D_t\}$, $A_t = \{C_t\}$, $R_t = 1 - \overline{e}$, lines 430–446)
  and Section III-D.2 & Figure 7 (`Qmix_CFFL4.jpg`, `\label{Qmix enables coalition formation}`,
  lines 433–456).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_05538

open scoped BigOperators

/-! ### 1. DQN-Enabled Coalition Formation State, Action, and Reward (Section III-D.1) -/

/-- Set of UEs choosing active coalition $j \in \{1, \dots, J\}$ under a DQN coalition choice
vector $C_t : K \to \mathrm{Fin}(J + 1)$, where $c_{k,t} = 0$ indicates standalone training and
$c_{k,t} = j + 1$ indicates joining coalition $j$ (Section III-D.1). -/
@[expose]
def dqnCoalitionMembers {K : Type*} [Fintype K] {J : ℕ}
    (C : K → Fin (J + 1)) (j : Fin J) : Finset K :=
  Finset.univ.filter (fun k ↦ C k = j.succ)

/-- Definitional expansion of `dqnCoalitionMembers`. -/
lemma dqnCoalitionMembers_def {K : Type*} [Fintype K] {J : ℕ}
    (C : K → Fin (J + 1)) (j : Fin J) :
    dqnCoalitionMembers C j = Finset.univ.filter (fun k ↦ C k = j.succ) := rfl

/-- Membership characterization for `dqnCoalitionMembers`. -/
@[simp, grind =]
lemma mem_dqnCoalitionMembers {K : Type*} [Fintype K] {J : ℕ}
    (C : K → Fin (J + 1)) (j : Fin J) (k : K) :
    k ∈ dqnCoalitionMembers C j ↔ C k = j.succ := by
  simp [dqnCoalitionMembers]

/-- Set of standalone UEs ($c_{k,t} = 0$) that do not join any coalition and train on their own
(Section III-D.1). -/
@[expose]
def dqnStandaloneMembers {K : Type*} [Fintype K] {J : ℕ}
    (C : K → Fin (J + 1)) : Finset K :=
  Finset.univ.filter (fun k ↦ C k = 0)

/-- Definitional expansion of `dqnStandaloneMembers`. -/
lemma dqnStandaloneMembers_def {K : Type*} [Fintype K] {J : ℕ}
    (C : K → Fin (J + 1)) :
    dqnStandaloneMembers C = Finset.univ.filter (fun k ↦ C k = 0) := rfl

/-- Membership characterization for `dqnStandaloneMembers`. -/
@[simp, grind =]
lemma mem_dqnStandaloneMembers {K : Type*} [Fintype K] {J : ℕ}
    (C : K → Fin (J + 1)) (k : K) :
    k ∈ dqnStandaloneMembers C ↔ C k = 0 := by
  simp [dqnStandaloneMembers]

/-- Coalition size vector $D_t \in \mathbb{N}^{1 \times J}$ recording the number of users in each
of the $J$ active coalitions at epoch $t$ (Section III-D.1). -/
@[expose]
def dqnCoalitionSizes {K : Type*} [Fintype K] {J : ℕ}
    (C : K → Fin (J + 1)) (j : Fin J) : ℕ :=
  (dqnCoalitionMembers C j).card

/-- Definitional expansion of `dqnCoalitionSizes`. -/
lemma dqnCoalitionSizes_def {K : Type*} [Fintype K] {J : ℕ}
    (C : K → Fin (J + 1)) (j : Fin J) :
    dqnCoalitionSizes C j = (dqnCoalitionMembers C j).card := rfl

/-- Exact user conservation identity for the DQN state $S_t = (C_t, D_t)$: the sum of active
coalition sizes $\sum_{j=1}^J D_{t,j}$ plus the number of standalone users ($c_{k,t} = 0$) equals
the total number of UEs $|K|$. -/
theorem sum_dqnCoalitionSizes_add_standalone {K : Type*} [Fintype K] {J : ℕ}
    (C : K → Fin (J + 1)) :
    (∑ j : Fin J, dqnCoalitionSizes C j) + (dqnStandaloneMembers C).card = Fintype.card K := by
  classical
  have htot :
      (∑ i : Fin (J + 1), (Finset.univ.filter (fun k : K ↦ C k = i)).card) = Fintype.card K := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext k
      simp
    · intro i _ i' _ hii'
      exact Finset.disjoint_filter.mpr fun k _ hk1 hk2 ↦ hii' (hk1.symm.trans hk2)
  rw [Fin.sum_univ_succ, add_comm] at htot
  exact htot

/-- The sum of active coalition sizes $\sum_{j=1}^J D_{t,j}$ never exceeds the total number of
users $|K|$. -/
theorem sum_dqnCoalitionSizes_le_card {K : Type*} [Fintype K] {J : ℕ}
    (C : K → Fin (J + 1)) :
    ∑ j : Fin J, dqnCoalitionSizes C j ≤ Fintype.card K := by
  rw [← sum_dqnCoalitionSizes_add_standalone C]
  exact Nat.le_add_right _ _

noncomputable section

/-- Average channel estimation NMSE $\overline{e} = \frac{1}{|K|} \sum_{k \in K} e_k$ across all
users after one epoch of CFFL (Section III-D.1). -/
def avgNmse {K : Type*} [Fintype K] (e : K → ℝ) : ℝ :=
  (1 / (Fintype.card K : ℝ)) * ∑ k : K, e k

/-- Definitional expansion of `avgNmse`. -/
lemma avgNmse_def {K : Type*} [Fintype K] (e : K → ℝ) :
    avgNmse e = (1 / (Fintype.card K : ℝ)) * ∑ k : K, e k := by rfl

/-- Reinforcement learning reward $R_t = 1 - \overline{e}$ for CFFL coalition formation
(Section III-D.1). -/
def cfflReward {K : Type*} [Fintype K] (e : K → ℝ) : ℝ :=
  1 - avgNmse e

/-- Definitional expansion of `cfflReward`. -/
lemma cfflReward_def {K : Type*} [Fintype K] (e : K → ℝ) :
    cfflReward e = 1 - avgNmse e := by rfl

/-- Zero per-user channel estimation NMSE yields zero average NMSE. -/
@[simp, grind =]
lemma avgNmse_zero {K : Type*} [Fintype K] :
    avgNmse (fun _ : K ↦ (0 : ℝ)) = 0 := by
  simp [avgNmse]

/-- Zero per-user channel estimation NMSE yields unit CFFL reward. -/
@[simp, grind =]
lemma cfflReward_zero_error {K : Type*} [Fintype K] :
    cfflReward (fun _ : K ↦ (0 : ℝ)) = 1 := by
  simp [cfflReward]

/-- Higher CFFL reinforcement learning reward $R_t$ strictly corresponds to lower average channel
estimation NMSE $\overline{e}$: $R_t(e_1) < R_t(e_2) \iff \overline{e}_2 < \overline{e}_1$. -/
theorem cfflReward_lt_iff_avgNmse_lt {K : Type*} [Fintype K] (e₁ e₂ : K → ℝ) :
    cfflReward e₁ < cfflReward e₂ ↔ avgNmse e₂ < avgNmse e₁ := by
  rw [cfflReward_def, cfflReward_def]
  exact sub_lt_sub_iff_left 1

/-! ### 2. Qmix Mixing Network Monotonicity and Decentralized Greedy Execution (Section III-D.2) -/

/-- Qmix centralized two-layer mixing network $Q_t^{\mathrm{tot}}(S_t, A_t)$ combining the $K$
agents' individual action-value functions $Q_t^1(s_t^1, a_t^1), \dots, Q_t^K(s_t^K, a_t^K)$ with
absolute-value-enforced non-negative hypernetwork weights $|W_1|, |W_2| \ge 0$ (Section III-D.2
and Figure 7, `Qmix_CFFL4.jpg`):
$$Q_t^{\mathrm{tot}} = \sum_{h \in H} |W_{2,h}| \,
  \sigma\!\left(\sum_{k \in K} |W_{1,h,k}| \, Q_t^k + b_{1,h}\right) + b_2.$$ -/
def qmixMixingNetwork {K H : Type*} [Fintype K] [Fintype H]
    (W₁ : H → K → ℝ) (b₁ : H → ℝ) (W₂ : H → ℝ) (b₂ : ℝ)
    (σ : ℝ → ℝ) (q : K → ℝ) : ℝ :=
  (∑ h : H, |W₂ h| * σ (∑ k : K, |W₁ h k| * q k + b₁ h)) + b₂

/-- Definitional expansion of `qmixMixingNetwork`. -/
lemma qmixMixingNetwork_def {K H : Type*} [Fintype K] [Fintype H]
    (W₁ : H → K → ℝ) (b₁ : H → ℝ) (W₂ : H → ℝ) (b₂ : ℝ)
    (σ : ℝ → ℝ) (q : K → ℝ) :
    qmixMixingNetwork W₁ b₁ W₂ b₂ σ q =
      (∑ h : H, |W₂ h| * σ (∑ k : K, |W₁ h k| * q k + b₁ h)) + b₂ := by rfl

/-- Because the Qmix hypernetwork passes $W_1$ and $W_2$ through absolute-value blocks $|\cdot|$
(Figure 7), the mixing network $Q_t^{\mathrm{tot}}$ is monotone non-decreasing with respect to
each agent's individual value $Q_t^k$ whenever the activation $\sigma$ is monotone. -/
theorem qmixMixingNetwork_monotone {K H : Type*} [Fintype K] [Fintype H]
    (W₁ : H → K → ℝ) (b₁ : H → ℝ) (W₂ : H → ℝ) (b₂ : ℝ)
    {σ : ℝ → ℝ} (hσ : Monotone σ) :
    Monotone (qmixMixingNetwork W₁ b₁ W₂ b₂ σ) := by
  intro q₁ q₂ hq
  rw [qmixMixingNetwork_def, qmixMixingNetwork_def]
  refine add_le_add (Finset.sum_le_sum fun h _ ↦ ?_) le_rfl
  refine mul_le_mul_of_nonneg_left (hσ ?_) (abs_nonneg (W₂ h))
  refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) le_rfl
  exact mul_le_mul_of_nonneg_left (hq k) (abs_nonneg (W₁ h k))

/-- **Qmix Decentralized Greedy Execution / Individual-Global-Max (IGM) Theorem**
(Section III-D.2 and Figure 7, Executing Phase):
If each user $k \in K$ independently selects a local action $a_*^k$ maximizing its own action-value
function $Q_t^k(a^k) \le Q_t^k(a_*^k)$, then the decentralized joint action profile
$a_* = (a_*^1, \dots, a_*^K)$ globally maximizes $Q_t^{\mathrm{tot}}$ across all joint action
profiles $a = (a^1, \dots, a^K)$ without requiring centralized execution through the mixing
network. -/
theorem qmix_decentralized_execution_optimal {K H A : Type*} [Fintype K] [Fintype H]
    (W₁ : H → K → ℝ) (b₁ : H → ℝ) (W₂ : H → ℝ) (b₂ : ℝ)
    {σ : ℝ → ℝ} (hσ : Monotone σ)
    (Q_local : K → A → ℝ) (a_star : K → A)
    (h_argmax : ∀ (k : K) (a : A), Q_local k a ≤ Q_local k (a_star k))
    (a : K → A) :
    qmixMixingNetwork W₁ b₁ W₂ b₂ σ (fun k ↦ Q_local k (a k)) ≤
      qmixMixingNetwork W₁ b₁ W₂ b₂ σ (fun k ↦ Q_local k (a_star k)) :=
  qmixMixingNetwork_monotone W₁ b₁ W₂ b₂ hσ (fun k ↦ h_argmax k (a k))

end

end Papers.arxiv_2502_05538
