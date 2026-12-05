module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra,
   "Corruption-Tolerant Asynchronous Q-Learning with Near-Optimal Rates", arXiv:2509.08933 (v2),
   https://arxiv.org/abs/2509.08933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Statistics.Robust.TrimmedMean.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Core Definitions for Corruption-Tolerant Asynchronous Q-Learning (`arXiv:2509.08933v2`)

Canonical MDP Bellman $Q$-operator, behavior-policy Markov chain stationary distribution and
minimum visitation probability $\lambda_{\min}$, dynamic per-state-action reward buffer and trimmed
mean estimator `TRIM`, adaptive thresholds $G_t$ and $\tilde{G}_t$, asynchronous Q-learning updates
(`Robust Async-Q`, `Robust Async-RAQ`, and subsampled Markov variants), error decomposition
$(\eta_{t,1}, \eta_{t,2}, \zeta_{t,1}, \zeta_{t,2}, \Delta_{t,1}, \Delta_{t,2})$, and the shared
deterministic induction for $\|Q_T - Q^*\|_\infty$.

## Main declarations

- `Papers.arxiv_2509_08933.bellmanQOp`, `Papers.arxiv_2509_08933.optQValue`:
  Bellman optimality $Q$-operator and optimal $Q$-function on canonical `PMF` MDP carriers.
- `Papers.arxiv_2509_08933.behaviorStateMatrix`,
  `Papers.arxiv_2509_08933.behaviorStationary`, `Papers.arxiv_2509_08933.minVisitProb`:
  behavior-chain transition matrix, stationary distribution $\pi$, and $\lambda_{\min} > 0$.
- `Papers.arxiv_2509_08933.rewardBuffer`, `Papers.arxiv_2509_08933.trimRewardEstimate`,
  `Papers.arxiv_2509_08933.burnInTime`, `Papers.arxiv_2509_08933.adaptiveThreshold`,
  `Papers.arxiv_2509_08933.agnosticThreshold`,
  `Papers.arxiv_2509_08933.agnosticMarkovThreshold`, `Papers.arxiv_2509_08933.asyncQIter`:
  dynamic buffer, trimmed mean proxy, burn-in time $\bar{T}$, thresholds (including
  `\label{eqn:Gt_mod_markovian}`), and Q-table iterates.
- `Papers.arxiv_2509_08933.norm_asyncQIter_sub_optQValue_le_of_delta_le`:
  deterministic contraction-unrolling bound from cumulative perturbation bounds.

## Source correspondence

Corresponds to `icml2026_final-v2.tex` (`arXiv:2509.08933v2`):
- Sections 2–4, Appendices A, B, C, E, F.

## Formalization notes

See `Papers/arxiv_2509_08933/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2509_08933/Errata.lean`.
-/

public section
noncomputable section

open scoped BigOperators NNReal
open Finset ProbabilityTheory

namespace Papers.arxiv_2509_08933

/-! ### 1. Bellman Q-Operator and Optimal Q-Value Function -/

section StateMaxQ
variable {S A : Type*} [Fintype A] [Nonempty A]

/-- Maximum over actions at a state $s$: $\max_{a \in A} Q(s, a)$. -/
def stateMaxQ (Q : S × A → ℝ) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q (s, a))

lemma stateMaxQ_def (Q : S × A → ℝ) (s : S) :
    stateMaxQ Q s = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q (s, a)) := (rfl)

lemma le_stateMaxQ (Q : S × A → ℝ) (s : S) (a : A) : Q (s, a) ≤ stateMaxQ Q s :=
  Finset.le_sup' (fun b ↦ Q (s, b)) (Finset.mem_univ a)

lemma stateMaxQ_sub_le [Fintype S] (Q₁ Q₂ : S × A → ℝ) (s : S) :
    |stateMaxQ Q₁ s - stateMaxQ Q₂ s| ≤ ‖Q₁ - Q₂‖ := by
  have h1 : stateMaxQ Q₁ s - stateMaxQ Q₂ s ≤ ‖Q₁ - Q₂‖ := by
    rw [stateMaxQ_def]
    refine sub_le_iff_le_add.mpr (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_)
    have hpt : Q₁ (s, a) - Q₂ (s, a) ≤ ‖Q₁ - Q₂‖ := by
      simpa [Real.norm_eq_abs] using (le_abs_self (Q₁ (s, a) - Q₂ (s, a))).trans
        (norm_le_pi_norm (Q₁ - Q₂) (s, a))
    linarith [le_stateMaxQ Q₂ s a]
  have h2 : stateMaxQ Q₂ s - stateMaxQ Q₁ s ≤ ‖Q₁ - Q₂‖ := by
    rw [stateMaxQ_def]
    refine sub_le_iff_le_add.mpr (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_)
    have hpt : Q₂ (s, a) - Q₁ (s, a) ≤ ‖Q₁ - Q₂‖ := by
      have h' : |Q₂ (s, a) - Q₁ (s, a)| ≤ ‖Q₁ - Q₂‖ := by
        simpa [Real.norm_eq_abs, abs_sub_comm] using norm_le_pi_norm (Q₁ - Q₂) (s, a)
      exact (le_abs_self (Q₂ (s, a) - Q₁ (s, a))).trans h'
    linarith [le_stateMaxQ Q₁ s a]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma abs_stateMaxQ_le [Fintype S] (Q : S × A → ℝ) (s : S) : |stateMaxQ Q s| ≤ ‖Q‖ := by
  have h := stateMaxQ_sub_le Q (0 : S × A → ℝ) s
  have hz : stateMaxQ (0 : S × A → ℝ) s = 0 := by simp [stateMaxQ]
  simpa [hz] using h

end StateMaxQ

section BellmanQ
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
  (P : S → A → PMF S) (R : S → A → ℝ)

/-- Bellman optimality operator $\mathcal{T}$ on state-action value functions $Q : S \times A \to
\mathbb{R}$, matching Eq. `eqn:Bellman`. -/
def bellmanQOp (γ : ℝ) (Q : S × A → ℝ) (sa : S × A) : ℝ :=
  bellmanActionVal P R γ (stateMaxQ Q) sa.1 sa.2

lemma bellmanQOp_def (γ : ℝ) (Q : S × A → ℝ) (sa : S × A) :
    bellmanQOp P R γ Q sa = bellmanActionVal P R γ (stateMaxQ Q) sa.1 sa.2 := (rfl)

@[simp]
lemma bellmanQOp_apply (γ : ℝ) (Q : S × A → ℝ) (s : S) (a : A) :
    bellmanQOp P R γ Q (s, a) =
      R s a + γ * ∑ s' : S, (P s a s').toReal * stateMaxQ Q s' := by
  rw [bellmanQOp_def, bellmanActionVal_def]

/-- Supremum-norm $\gamma$-contraction of `bellmanQOp` (`eqn:Bellmancontraction`). -/
theorem norm_bellmanQOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (Q₁ Q₂ : S × A → ℝ) :
    ‖bellmanQOp P R γ Q₁ - bellmanQOp P R γ Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))).mpr fun sa ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, ← Prod.mk.eta (p := sa), bellmanQOp_apply, bellmanQOp_apply]
  have hdiff :
      R sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * stateMaxQ Q₁ s' -
        (R sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * stateMaxQ Q₂ s') =
      γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * (stateMaxQ Q₁ s' - stateMaxQ Q₂ s') := by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hdiff, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  calc
    |∑ s' : S, (P sa.1 sa.2 s').toReal * (stateMaxQ Q₁ s' - stateMaxQ Q₂ s')|
      ≤ ∑ s' : S, |(P sa.1 sa.2 s').toReal * (stateMaxQ Q₁ s' - stateMaxQ Q₂ s')| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s' : S, (P sa.1 sa.2 s').toReal * |stateMaxQ Q₁ s' - stateMaxQ Q₂ s'| := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ s' : S, (P sa.1 sa.2 s').toReal * ‖Q₁ - Q₂‖ :=
        Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (stateMaxQ_sub_le Q₁ Q₂ s') ENNReal.toReal_nonneg
    _ = ‖Q₁ - Q₂‖ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Optimal state-action value function $Q^*$ derived from canonical `ProbabilityTheory.optValue`.
-/
def optQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (sa : S × A) : ℝ :=
  bellmanActionVal P R γ (optValue P R hγ₀ hγ₁) sa.1 sa.2

lemma optQValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (sa : S × A) :
    optQValue P R hγ₀ hγ₁ sa =
      bellmanActionVal P R γ (optValue P R hγ₀ hγ₁) sa.1 sa.2 := (rfl)

lemma stateMaxQ_optQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    stateMaxQ (optQValue P R hγ₀ hγ₁) s = optValue P R hγ₀ hγ₁ s := by
  have hfix := congrFun (optBellmanOp_optValue P R hγ₀ hγ₁) s
  simpa [stateMaxQ, optQValue, optBellmanOp_apply] using hfix

/-- Fixed-point equation $\mathcal{T} Q^* = Q^*$ (`eqn:Bellman`). -/
@[simp]
theorem bellmanQOp_optQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    bellmanQOp P R γ (optQValue P R hγ₀ hγ₁) = optQValue P R hγ₀ hγ₁ := by
  ext ⟨s, a⟩
  simp [bellmanQOp_apply, optQValue_def, stateMaxQ_optQValue, bellmanActionVal_def]

/-- Norm bound $\|Q^*\|_\infty \le \frac{\|R\|_\infty}{1 - \gamma}$. -/
theorem norm_optQValue_le [Nonempty S] {γ Rbar : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hR : ∀ s a, |R s a| ≤ Rbar) : ‖optQValue P R hγ₀ hγ₁‖ ≤ Rbar / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h0R : 0 ≤ Rbar := by
    obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
    obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
    exact (abs_nonneg _).trans (hR s₀ a₀)
  have hle : ‖optQValue P R hγ₀ hγ₁‖ ≤ Rbar + γ * ‖optQValue P R hγ₀ hγ₁‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ⟨s, a⟩ ↦ ?_
    rw [Real.norm_eq_abs]
    nth_rw 1 [← bellmanQOp_optQValue P R hγ₀ hγ₁]
    rw [bellmanQOp_apply]
    have hsum :
        |∑ s' : S, (P s a s').toReal * stateMaxQ (optQValue P R hγ₀ hγ₁) s'| ≤
          ‖optQValue P R hγ₀ hγ₁‖ := by
      calc
        |∑ s' : S, (P s a s').toReal * stateMaxQ (optQValue P R hγ₀ hγ₁) s'|
          ≤ ∑ s' : S, (P s a s').toReal * |stateMaxQ (optQValue P R hγ₀ hγ₁) s'| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun s' _ ↦ by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
        _ ≤ ∑ s' : S, (P s a s').toReal * ‖optQValue P R hγ₀ hγ₁‖ :=
            Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
              (abs_stateMaxQ_le _ s') ENNReal.toReal_nonneg
        _ = ‖optQValue P R hγ₀ hγ₁‖ := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    calc
      |R s a + γ * ∑ s' : S, (P s a s').toReal * stateMaxQ (optQValue P R hγ₀ hγ₁) s'|
        ≤ |R s a| + |γ * ∑ s' : S, (P s a s').toReal * stateMaxQ (optQValue P R hγ₀ hγ₁) s'| :=
          abs_add_le _ _
      _ = |R s a| + γ * |∑ s' : S, (P s a s').toReal * stateMaxQ (optQValue P R hγ₀ hγ₁) s'| := by
          rw [abs_mul, abs_of_nonneg hγ₀]
      _ ≤ Rbar + γ * ‖optQValue P R hγ₀ hγ₁‖ := by gcongr; exact hR s a
  rw [le_div_iff₀ h1γ]
  linarith

lemma norm_bellmanQOp_le {γ Rbar : ℝ} (hγ₀ : 0 ≤ γ) (hR : ∀ s a, |R s a| ≤ Rbar)
    (Q : S × A → ℝ) (h0R : 0 ≤ Rbar) : ‖bellmanQOp P R γ Q‖ ≤ Rbar + γ * ‖Q‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ⟨s, a⟩ ↦ ?_
  rw [Real.norm_eq_abs, bellmanQOp_apply]
  have hsum : |∑ s' : S, (P s a s').toReal * stateMaxQ Q s'| ≤ ‖Q‖ := by
    calc
      |∑ s' : S, (P s a s').toReal * stateMaxQ Q s'|
        ≤ ∑ s' : S, (P s a s').toReal * |stateMaxQ Q s'| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun s' _ ↦ by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
      _ ≤ ∑ s' : S, (P s a s').toReal * ‖Q‖ :=
          Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (abs_stateMaxQ_le Q s') ENNReal.toReal_nonneg
      _ = ‖Q‖ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  calc
    |R s a + γ * ∑ s' : S, (P s a s').toReal * stateMaxQ Q s'|
      ≤ |R s a| + γ * |∑ s' : S, (P s a s').toReal * stateMaxQ Q s'| := by
        simpa [abs_mul, abs_of_nonneg hγ₀] using abs_add_le (R s a)
          (γ * ∑ s' : S, (P s a s').toReal * stateMaxQ Q s')
    _ ≤ Rbar + γ * ‖Q‖ := by gcongr; exact hR s a

end BellmanQ

/-! ### 2. Behavior Policy Markov Chain and Minimum Visitation Probability -/

section BehaviorChain
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
  (P : S → A → PMF S) (μ : S → PMF A)

omit [Fintype S] [Nonempty S] in
/-- State transition matrix induced by the behavior policy $\mu$:
$P_\mu(s, s') = \sum_{a \in A} \mu(a \mid s) P(s' \mid s, a)$. -/
def behaviorStateMatrix : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a : A, (μ s a).toReal * (P s a s').toReal

omit [Fintype S] [Nonempty S] in
lemma behaviorStateMatrix_apply (s s' : S) :
    behaviorStateMatrix P μ s s' = ∑ a : A, (μ s a).toReal * (P s a s').toReal := (rfl)

omit [Nonempty S] in
theorem isStochasticMatrix_behaviorStateMatrix :
    IsStochasticMatrix (behaviorStateMatrix P μ) := by
  refine ⟨fun s s' ↦ Finset.sum_nonneg fun a _ ↦
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, fun s ↦ ?_⟩
  simp only [behaviorStateMatrix_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one]

/-- Stationary distribution $\pi$ of the behavior chain under irreducibility (`ass:ergodic`). -/
def behaviorStationary [DecidableEq S]
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) : S → ℝ :=
  (hIrr.isUnichain (isStochasticMatrix_behaviorStateMatrix P μ)).stationary

lemma behaviorStationary_def [DecidableEq S]
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) :
    behaviorStationary P μ hIrr =
      (hIrr.isUnichain (isStochasticMatrix_behaviorStateMatrix P μ)).stationary := (rfl)

lemma isProbDist_behaviorStationary [DecidableEq S]
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) :
    IsProbDist (behaviorStationary P μ hIrr) :=
  (hIrr.isUnichain (isStochasticMatrix_behaviorStateMatrix P μ)).isProbDist_stationary

lemma isStationaryMeasure_behaviorStationary [DecidableEq S]
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) :
    IsStationaryMeasure (behaviorStateMatrix P μ) (behaviorStationary P μ hIrr) :=
  (hIrr.isUnichain (isStochasticMatrix_behaviorStateMatrix P μ)).isStationaryMeasure_stationary

theorem behaviorStationary_pos [DecidableEq S]
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) (s : S) :
    0 < behaviorStationary P μ hIrr s := by
  let hU := hIrr.isUnichain (isStochasticMatrix_behaviorStateMatrix P μ)
  rw [behaviorStationary, hU.stationary_pos_iff_mem_uniqueClosedClass,
    hIrr.uniqueClosedClass_eq_univ hU]
  exact Set.mem_univ s

/-- Stationary state-action visitation probability $\lambda(s, a) = \pi(s) \mu(a \mid s)$. -/
def stateActionVisitProb [DecidableEq S]
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) (sa : S × A) : ℝ :=
  behaviorStationary P μ hIrr sa.1 * (μ sa.1 sa.2).toReal

lemma stateActionVisitProb_def [DecidableEq S]
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) (sa : S × A) :
    stateActionVisitProb P μ hIrr sa =
      behaviorStationary P μ hIrr sa.1 * (μ sa.1 sa.2).toReal := (rfl)

lemma stateActionVisitProb_pos [DecidableEq S]
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (hμ : ∀ s a, 0 < (μ s a).toReal) (sa : S × A) :
    0 < stateActionVisitProb P μ hIrr sa :=
  mul_pos (behaviorStationary_pos P μ hIrr sa.1) (hμ sa.1 sa.2)

lemma sum_stateActionVisitProb [DecidableEq S]
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) :
    ∑ sa : S × A, stateActionVisitProb P μ hIrr sa = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [stateActionVisitProb, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  exact (isProbDist_behaviorStationary P μ hIrr).sum_eq_one

lemma stateActionVisitProb_le_one [DecidableEq S]
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) (sa : S × A) :
    stateActionVisitProb P μ hIrr sa ≤ 1 := by
  have hnonneg : ∀ p : S × A, 0 ≤ stateActionVisitProb P μ hIrr p := fun p ↦
    mul_nonneg ((isProbDist_behaviorStationary P μ hIrr).nonneg p.1) ENNReal.toReal_nonneg
  calc
    stateActionVisitProb P μ hIrr sa
      ≤ ∑ p : S × A, stateActionVisitProb P μ hIrr p :=
        Finset.single_le_sum (fun p _ ↦ hnonneg p) (Finset.mem_univ sa)
    _ = 1 := sum_stateActionVisitProb P μ hIrr

/-- Minimum state-action visitation probability $\lambda_{\min} = \min_{s, a} \lambda(s, a)$. -/
def minVisitProb [Nonempty A] [DecidableEq S]
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (stateActionVisitProb P μ hIrr)

lemma minVisitProb_def [Nonempty A] [DecidableEq S]
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) :
    minVisitProb P μ hIrr =
      Finset.univ.inf' Finset.univ_nonempty (stateActionVisitProb P μ hIrr) := (rfl)

lemma minVisitProb_le [Nonempty A] [DecidableEq S]
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) (sa : S × A) :
    minVisitProb P μ hIrr ≤ stateActionVisitProb P μ hIrr sa :=
  Finset.inf'_le _ (Finset.mem_univ sa)

lemma minVisitProb_pos [Nonempty A] [DecidableEq S]
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (hμ : ∀ s a, 0 < (μ s a).toReal) : 0 < minVisitProb P μ hIrr := by
  rw [minVisitProb, Finset.lt_inf'_iff]
  intro sa _
  exact stateActionVisitProb_pos P μ hIrr hμ sa

lemma minVisitProb_le_one [Nonempty A] [DecidableEq S]
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) :
    minVisitProb P μ hIrr ≤ 1 := by
  obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  exact (minVisitProb_le P μ hIrr (s₀, a₀)).trans
    (stateActionVisitProb_le_one P μ hIrr (s₀, a₀))

end BehaviorChain

/-! ### 3. Dynamic Buffer, Trimmed Mean Proxy, Thresholds, and Async-Q Iterates -/

section AlgorithmDefs
variable {S A : Type*} [DecidableEq S] [DecidableEq A]

/-- Finset of visit times in $\{0, \dots, t\}$ where trajectory `tr` visits `(s, a)`. -/
def visitFinset (tr : ℕ → S × A) (t : ℕ) (sa : S × A) : Finset ℕ :=
  (Finset.range (t + 1)).filter (fun k ↦ tr k = sa)

lemma visitFinset_def (tr : ℕ → S × A) (t : ℕ) (sa : S × A) :
    visitFinset tr t sa = (Finset.range (t + 1)).filter (fun k ↦ tr k = sa) := (rfl)

@[simp]
lemma mem_visitFinset {tr : ℕ → S × A} {t : ℕ} {sa : S × A} {k : ℕ} :
    k ∈ visitFinset tr t sa ↔ k ≤ t ∧ tr k = sa := by
  simp [visitFinset]

/-- Number of visits $\mathcal{N}_t(s, a)$ to `(s, a)` up to and including time $t$. -/
def visitCount (tr : ℕ → S × A) (t : ℕ) (sa : S × A) : ℕ :=
  (visitFinset tr t sa).card

lemma visitCount_def (tr : ℕ → S × A) (t : ℕ) (sa : S × A) :
    visitCount tr t sa = (visitFinset tr t sa).card := (rfl)

lemma visitCount_le_succ (tr : ℕ → S × A) (t : ℕ) (sa : S × A) :
    visitCount tr t sa ≤ t + 1 := by
  rw [visitCount_def, visitFinset_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range (t + 1))

lemma visitCount_eq_sum_ite (tr : ℕ → S × A) (t : ℕ) (sa : S × A) :
    (visitCount tr t sa : ℝ) = ∑ k ∈ Finset.range (t + 1), if tr k = sa then (1 : ℝ) else 0 := by
  simp [visitCount, visitFinset]

/-- Chronological embedding `Fin (visitCount tr t sa) ↪o ℕ` enumerating `visitFinset tr t sa`. -/
def visitIndex (tr : ℕ → S × A) (t : ℕ) (sa : S × A) : Fin (visitCount tr t sa) ↪o ℕ :=
  (visitFinset tr t sa).orderEmbOfFin rfl

lemma visitIndex_def (tr : ℕ → S × A) (t : ℕ) (sa : S × A) :
    visitIndex tr t sa =
      (visitFinset tr t sa).orderEmbOfFin (visitCount_def tr t sa).symm := (rfl)

lemma visitIndex_mem (tr : ℕ → S × A) (t : ℕ) (sa : S × A) (i : Fin (visitCount tr t sa)) :
    visitIndex tr t sa i ∈ visitFinset tr t sa :=
  Finset.orderEmbOfFin_mem _ rfl i

lemma visitIndex_strictMono (tr : ℕ → S × A) (t : ℕ) (sa : S × A) :
    StrictMono (visitIndex tr t sa) :=
  (visitIndex tr t sa).strictMono

/-- Chronological reward buffer $\mathcal{D}_t(s, a)$ of length `visitCount tr t sa`. -/
def rewardBuffer (tr : ℕ → S × A) (y : ℕ → ℝ) (t : ℕ) (sa : S × A) :
    Fin (visitCount tr t sa) → ℝ :=
  fun i ↦ y (visitIndex tr t sa i)

lemma rewardBuffer_def (tr : ℕ → S × A) (y : ℕ → ℝ) (t : ℕ) (sa : S × A) :
    rewardBuffer tr y t sa = fun i ↦ y (visitIndex tr t sa i) := (rfl)

lemma rewardBuffer_apply (tr : ℕ → S × A) (y : ℕ → ℝ) (t : ℕ) (sa : S × A)
    (i : Fin (visitCount tr t sa)) :
    rewardBuffer tr y t sa i = y (visitIndex tr t sa i) := (rfl)

/-- Trimmed-mean reward estimate $\bar{r}_t(s_t, a_t) = \texttt{TRIM}[\mathcal{D}_t(s_t, a_t),
\varepsilon, \delta_1]$ (`algo:algo3` line 6). -/
def trimRewardEstimate (tr : ℕ → S × A) (y : ℕ → ℝ) (ε δ₁ : ℝ) (t : ℕ) : ℝ :=
  trimmedMeanHuber ε δ₁ (rewardBuffer tr y t (tr t))

lemma trimRewardEstimate_def (tr : ℕ → S × A) (y : ℕ → ℝ) (ε δ₁ : ℝ) (t : ℕ) :
    trimRewardEstimate tr y ε δ₁ t = trimmedMeanHuber ε δ₁ (rewardBuffer tr y t (tr t)) := (rfl)

/-- Burn-in time $\bar{T} = \lceil \frac{104}{3 \lambda_{\min}} \log(\frac{8 |S| |A| T}{\delta_1})
\rceil$ (`eqn:Tbar`). -/
def burnInTime (cardSA T : ℕ) (lamMin δ₁ : ℝ) : ℕ :=
  Nat.ceil ((104 / (3 * lamMin)) * Real.log (8 * cardSA * T / δ₁))

lemma burnInTime_def (cardSA T : ℕ) (lamMin δ₁ : ℝ) :
    burnInTime cardSA T lamMin δ₁ =
      Nat.ceil ((104 / (3 * lamMin)) * Real.log (8 * cardSA * T / δ₁)) := (rfl)

/-- Adaptive threshold $G_t$ for `Robust Async-Q` (`eqn:Gt`), using `trimmedMeanHuberConst` with
noise standard deviation bound $\bar{\sigma}$ in the leading term and $\tilde{\sigma}$ in the
additive offset. -/
def adaptiveThreshold (Tbar : ℕ) (σBar σTilde lamMin ε δ₁ : ℝ) (t : ℕ) : ℝ :=
  if t ≤ Tbar then 0
  else trimmedMeanHuberConst * σBar *
      (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * t)) + Real.sqrt ε) + σTilde

lemma adaptiveThreshold_def (Tbar : ℕ) (σBar σTilde lamMin ε δ₁ : ℝ) (t : ℕ) :
    adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁ t =
      if t ≤ Tbar then 0
      else trimmedMeanHuberConst * σBar *
          (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * t)) + Real.sqrt ε) + σTilde := (rfl)

lemma adaptiveThreshold_of_le {Tbar : ℕ} (σBar σTilde lamMin ε δ₁ : ℝ) {t : ℕ} (ht : t ≤ Tbar) :
    adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁ t = 0 := by
  simp [adaptiveThreshold_def, ht]

lemma adaptiveThreshold_of_gt {Tbar : ℕ} (σBar σTilde lamMin ε δ₁ : ℝ) {t : ℕ} (ht : Tbar < t) :
    adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁ t =
      trimmedMeanHuberConst * σBar *
        (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * t)) + Real.sqrt ε) + σTilde := by
  simp [adaptiveThreshold_def, not_le.mpr ht]

lemma adaptiveThreshold_nonneg (Tbar : ℕ) {σBar σTilde lamMin ε δ₁ : ℝ}
    (hσBar : 0 ≤ σBar) (hσTilde : 0 ≤ σTilde) (t : ℕ) :
    0 ≤ adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁ t := by
  rw [adaptiveThreshold]
  split_ifs
  · exact le_rfl
  · have hC : 0 ≤ trimmedMeanHuberConst := by linarith [one_le_trimmedMeanHuberConst]
    positivity

lemma adaptiveThreshold_le_of_guard {Tbar : ℕ} {σBar σTilde lamMin ε δ₁ : ℝ}
    (hσBar : 0 ≤ σBar) (hσ_le : σBar ≤ σTilde) (hε1 : ε < 1 / 2)
    {t : ℕ} (hlog : 4 * Real.log (8 / δ₁) / (3 * lamMin * t) ≤ 1) :
    adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁ t ≤ 3 * trimmedMeanHuberConst * σTilde := by
  have hσ : 0 ≤ σTilde := hσBar.trans hσ_le
  rw [adaptiveThreshold]
  split_ifs
  · have hC : 0 ≤ trimmedMeanHuberConst := by linarith [one_le_trimmedMeanHuberConst]
    positivity
  · have hC : 1 ≤ trimmedMeanHuberConst := one_le_trimmedMeanHuberConst
    have _hsq0 : 0 ≤ Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * t)) + Real.sqrt ε := by
      positivity
    have hsq1 : Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * t)) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hlog
    have hsq2 : Real.sqrt ε ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (show ε ≤ 1 by linarith)
    calc
      trimmedMeanHuberConst * σBar *
          (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * t)) + Real.sqrt ε) + σTilde
        ≤ trimmedMeanHuberConst * σTilde * (1 + 1) + σTilde := by gcongr
      _ = (2 * trimmedMeanHuberConst + 1) * σTilde := by ring
      _ ≤ (3 * trimmedMeanHuberConst) * σTilde := by gcongr; linarith
      _ = 3 * trimmedMeanHuberConst * σTilde := by ring

/-- Reward-agnostic adaptive threshold $\tilde{G}_t$ for `Robust Async-RAQ` (`eqn:Gt_mod`),
replacing $\bar{\sigma}$ and $\tilde{\sigma}$ by $m(t) = t^p$. -/
def agnosticThreshold (Tbar p : ℕ) (lamMin ε δ₁ : ℝ) (t : ℕ) : ℝ :=
  if t ≤ Tbar then 0
  else trimmedMeanHuberConst * ((t : ℝ) ^ p) *
      (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * t)) + Real.sqrt ε) + (t : ℝ) ^ p

lemma agnosticThreshold_def (Tbar p : ℕ) (lamMin ε δ₁ : ℝ) (t : ℕ) :
    agnosticThreshold Tbar p lamMin ε δ₁ t =
      if t ≤ Tbar then 0
      else trimmedMeanHuberConst * ((t : ℝ) ^ p) *
          (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * t)) + Real.sqrt ε) +
        (t : ℝ) ^ p := (rfl)

lemma agnosticThreshold_of_le {Tbar : ℕ} (p : ℕ) (lamMin ε δ₁ : ℝ) {t : ℕ} (ht : t ≤ Tbar) :
    agnosticThreshold Tbar p lamMin ε δ₁ t = 0 := by
  simp [agnosticThreshold_def, ht]

lemma agnosticThreshold_of_gt {Tbar : ℕ} (p : ℕ) (lamMin ε δ₁ : ℝ) {t : ℕ} (ht : Tbar < t) :
    agnosticThreshold Tbar p lamMin ε δ₁ t =
      trimmedMeanHuberConst * ((t : ℝ) ^ p) *
        (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * t)) + Real.sqrt ε) + (t : ℝ) ^ p := by
  simp [agnosticThreshold_def, not_le.mpr ht]

lemma agnosticThreshold_nonneg (Tbar p : ℕ) (lamMin ε δ₁ : ℝ) (t : ℕ) :
    0 ≤ agnosticThreshold Tbar p lamMin ε δ₁ t := by
  rw [agnosticThreshold]
  split_ifs
  · exact le_rfl
  · have hC : 0 ≤ trimmedMeanHuberConst := by linarith [one_le_trimmedMeanHuberConst]
    positivity

lemma agnosticThreshold_le_of_guard {Tbar p : ℕ} {lamMin ε δ₁ : ℝ} (hε1 : ε < 1 / 2)
    {t : ℕ} (hlog : 4 * Real.log (8 / δ₁) / (3 * lamMin * t) ≤ 1) :
    agnosticThreshold Tbar p lamMin ε δ₁ t ≤ 3 * trimmedMeanHuberConst * (t : ℝ) ^ p := by
  rw [agnosticThreshold]
  split_ifs
  · have hC : 0 ≤ trimmedMeanHuberConst := by linarith [one_le_trimmedMeanHuberConst]
    positivity
  · have hC : 1 ≤ trimmedMeanHuberConst := one_le_trimmedMeanHuberConst
    have hsq1 : Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * t)) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hlog
    have hsq2 : Real.sqrt ε ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (show ε ≤ 1 by linarith)
    have _htp : 0 ≤ (t : ℝ) ^ p := by positivity
    calc
      trimmedMeanHuberConst * (t : ℝ) ^ p *
          (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * t)) + Real.sqrt ε) + (t : ℝ) ^ p
        ≤ trimmedMeanHuberConst * (t : ℝ) ^ p * (1 + 1) + (t : ℝ) ^ p := by gcongr
      _ = (2 * trimmedMeanHuberConst + 1) * (t : ℝ) ^ p := by ring
      _ ≤ (3 * trimmedMeanHuberConst) * (t : ℝ) ^ p := by gcongr; linarith
      _ = 3 * trimmedMeanHuberConst * (t : ℝ) ^ p := by ring

lemma adaptiveThreshold_le_agnosticThreshold {Tbar p : ℕ} {σBar σTilde lamMin ε δ₁ : ℝ}
    {t : ℕ} (hσBar : σBar ≤ (t : ℝ) ^ p) (hσTilde : σTilde ≤ (t : ℝ) ^ p) :
    adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁ t ≤
      agnosticThreshold Tbar p lamMin ε δ₁ t := by
  rw [adaptiveThreshold, agnosticThreshold]
  split_ifs
  · exact le_rfl
  · have hC : 0 ≤ trimmedMeanHuberConst := by linarith [one_le_trimmedMeanHuberConst]
    have _hsq : 0 ≤ Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * t)) + Real.sqrt ε := by
      positivity
    calc
      trimmedMeanHuberConst * σBar *
          (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * t)) + Real.sqrt ε) + σTilde
        ≤ trimmedMeanHuberConst * (t : ℝ) ^ p *
            (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * t)) + Real.sqrt ε) + (t : ℝ) ^ p := by
          gcongr

/-- Reward-agnostic Markovian threshold $\widetilde{G}^{\texttt{M}}_t$ for `Robust Async-RAQ-M`
(`eqn:Gt_mod_markovian`), inflating the burn-in time to $\tau \bar{T}$ and the concentration
sample-size term by $\tau$ while preserving the truncation envelope $m(t) = t^p$. -/
def agnosticMarkovThreshold (τ Tbar p : ℕ) (lamMin ε δ₁ : ℝ) (t : ℕ) : ℝ :=
  if t ≤ τ * Tbar then 0
  else trimmedMeanHuberConst * ((t : ℝ) ^ p) *
      (Real.sqrt (4 * (τ : ℝ) * Real.log (8 / δ₁) / (3 * lamMin * t)) + Real.sqrt ε) +
    (t : ℝ) ^ p

lemma agnosticMarkovThreshold_def (τ Tbar p : ℕ) (lamMin ε δ₁ : ℝ) (t : ℕ) :
    agnosticMarkovThreshold τ Tbar p lamMin ε δ₁ t =
      if t ≤ τ * Tbar then 0
      else trimmedMeanHuberConst * ((t : ℝ) ^ p) *
          (Real.sqrt (4 * (τ : ℝ) * Real.log (8 / δ₁) / (3 * lamMin * t)) + Real.sqrt ε) +
        (t : ℝ) ^ p := (rfl)

lemma agnosticMarkovThreshold_of_le {τ Tbar : ℕ} (p : ℕ) (lamMin ε δ₁ : ℝ) {t : ℕ}
    (ht : t ≤ τ * Tbar) :
    agnosticMarkovThreshold τ Tbar p lamMin ε δ₁ t = 0 := by
  simp [agnosticMarkovThreshold_def, ht]

lemma agnosticMarkovThreshold_of_gt {τ Tbar : ℕ} (p : ℕ) (lamMin ε δ₁ : ℝ) {t : ℕ}
    (ht : τ * Tbar < t) :
    agnosticMarkovThreshold τ Tbar p lamMin ε δ₁ t =
      trimmedMeanHuberConst * ((t : ℝ) ^ p) *
        (Real.sqrt (4 * (τ : ℝ) * Real.log (8 / δ₁) / (3 * lamMin * t)) + Real.sqrt ε) +
      (t : ℝ) ^ p := by
  simp [agnosticMarkovThreshold_def, not_le.mpr ht]

lemma agnosticMarkovThreshold_nonneg (τ Tbar p : ℕ) (lamMin ε δ₁ : ℝ) (t : ℕ) :
    0 ≤ agnosticMarkovThreshold τ Tbar p lamMin ε δ₁ t := by
  rw [agnosticMarkovThreshold]
  split_ifs
  · exact le_rfl
  · have hC : 0 ≤ trimmedMeanHuberConst := by linarith [one_le_trimmedMeanHuberConst]
    positivity

lemma agnosticMarkovThreshold_mul_of_gt {τ Tbar : ℕ} (p : ℕ) (lamMin ε δ₁ : ℝ) {k : ℕ}
    (hτ : 0 < τ) (hk : Tbar < k) :
    agnosticMarkovThreshold τ Tbar p lamMin ε δ₁ (k * τ) =
      trimmedMeanHuberConst * (((k * τ : ℕ) : ℝ) ^ p) *
        (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * k)) + Real.sqrt ε) +
      ((k * τ : ℕ) : ℝ) ^ p := by
  have hgt : τ * Tbar < k * τ := by
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hk hτ
  rw [agnosticMarkovThreshold_of_gt p lamMin ε δ₁ hgt]
  have hτ_ne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
  have hfrac :
      4 * (τ : ℝ) * Real.log (8 / δ₁) / (3 * lamMin * ((k * τ : ℕ) : ℝ)) =
        4 * Real.log (8 / δ₁) / (3 * lamMin * k) := by
    push_cast
    calc
      4 * (τ : ℝ) * Real.log (8 / δ₁) / (3 * lamMin * ((k : ℝ) * (τ : ℝ)))
        = (4 * Real.log (8 / δ₁) * (τ : ℝ)) / ((3 * lamMin * k) * (τ : ℝ)) := by ring
      _ = 4 * Real.log (8 / δ₁) / (3 * lamMin * k) := mul_div_mul_right _ _ hτ_ne
  rw [hfrac]

lemma agnosticMarkovThreshold_le_of_guard {τ Tbar p : ℕ} {lamMin ε δ₁ : ℝ} (hε1 : ε < 1 / 2)
    {t : ℕ} (hlog : 4 * (τ : ℝ) * Real.log (8 / δ₁) / (3 * lamMin * t) ≤ 1) :
    agnosticMarkovThreshold τ Tbar p lamMin ε δ₁ t ≤
      3 * trimmedMeanHuberConst * (t : ℝ) ^ p := by
  rw [agnosticMarkovThreshold]
  split_ifs
  · have hC : 0 ≤ trimmedMeanHuberConst := by linarith [one_le_trimmedMeanHuberConst]
    positivity
  · have hC : 1 ≤ trimmedMeanHuberConst := one_le_trimmedMeanHuberConst
    have hsq1 : Real.sqrt (4 * (τ : ℝ) * Real.log (8 / δ₁) / (3 * lamMin * t)) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hlog
    have hsq2 : Real.sqrt ε ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (show ε ≤ 1 by linarith)
    have _htp : 0 ≤ (t : ℝ) ^ p := by positivity
    calc
      trimmedMeanHuberConst * (t : ℝ) ^ p *
          (Real.sqrt (4 * (τ : ℝ) * Real.log (8 / δ₁) / (3 * lamMin * t)) + Real.sqrt ε) +
          (t : ℝ) ^ p
        ≤ trimmedMeanHuberConst * (t : ℝ) ^ p * (1 + 1) + (t : ℝ) ^ p := by gcongr
      _ = (2 * trimmedMeanHuberConst + 1) * (t : ℝ) ^ p := by ring
      _ ≤ (3 * trimmedMeanHuberConst) * (t : ℝ) ^ p := by gcongr; linarith
      _ = 3 * trimmedMeanHuberConst * (t : ℝ) ^ p := by ring

lemma adaptiveThreshold_le_agnosticMarkovThreshold_mul {τ Tbar p : ℕ}
    {σBar σTilde lamMin ε δ₁ : ℝ} {k : ℕ} (hτ : 1 ≤ τ)
    (hσBar : σBar ≤ ((k * τ : ℕ) : ℝ) ^ p) (hσTilde : σTilde ≤ ((k * τ : ℕ) : ℝ) ^ p) :
    adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁ k ≤
      agnosticMarkovThreshold τ Tbar p lamMin ε δ₁ (k * τ) := by
  by_cases hk : k ≤ Tbar
  · rw [adaptiveThreshold_of_le σBar σTilde lamMin ε δ₁ hk]
    exact agnosticMarkovThreshold_nonneg τ Tbar p lamMin ε δ₁ (k * τ)
  · have hkt : Tbar < k := not_le.mp hk
    rw [adaptiveThreshold_of_gt σBar σTilde lamMin ε δ₁ hkt,
      agnosticMarkovThreshold_mul_of_gt p lamMin ε δ₁ hτ hkt]
    have hC : 0 ≤ trimmedMeanHuberConst := by linarith [one_le_trimmedMeanHuberConst]
    have _hsq : 0 ≤ Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * k)) + Real.sqrt ε := by
      positivity
    calc
      trimmedMeanHuberConst * σBar *
          (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * k)) + Real.sqrt ε) + σTilde
        ≤ trimmedMeanHuberConst * (((k * τ : ℕ) : ℝ) ^ p) *
            (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * k)) + Real.sqrt ε) +
            ((k * τ : ℕ) : ℝ) ^ p := by gcongr

/-- Thresholded reward proxy $\tilde{r}_t(s_t, a_t)$ (`algo:algo3` lines 7–11). -/
def thresholdedReward (G : ℕ → ℝ) (rBar : ℕ → ℝ) (t : ℕ) : ℝ :=
  if |rBar t| > G t then 0 else rBar t

lemma thresholdedReward_def (G : ℕ → ℝ) (rBar : ℕ → ℝ) (t : ℕ) :
    thresholdedReward G rBar t = if |rBar t| > G t then 0 else rBar t := (rfl)

@[simp]
lemma abs_thresholdedReward_le {G rBar : ℕ → ℝ} {t : ℕ} (hG : 0 ≤ G t) :
    |thresholdedReward G rBar t| ≤ G t := by
  rw [thresholdedReward]
  split_ifs with h
  · simpa using hG
  · exact not_lt.mp h

lemma thresholdedReward_eq_of_abs_le {G rBar : ℕ → ℝ} {t : ℕ} (h : |rBar t| ≤ G t) :
    thresholdedReward G rBar t = rBar t := by
  simp [thresholdedReward, not_lt.mpr h]

lemma thresholdedReward_eq_zero_of_gt {G rBar : ℕ → ℝ} {t : ℕ} (h : G t < |rBar t|) :
    thresholdedReward G rBar t = 0 := by
  simp [thresholdedReward, h]

/-- Single asynchronous $Q$-learning update step (`eqn:asyn_update_robust`). -/
def asyncQUpdate [Fintype A] [Nonempty A] (α γ : ℝ) (sa : S × A) (sNext : S) (rTilde : ℝ)
    (Q : S × A → ℝ) : S × A → ℝ :=
  fun p ↦ if p = sa then (1 - α) * Q p + α * (rTilde + γ * stateMaxQ Q sNext) else Q p

lemma asyncQUpdate_apply [Fintype A] [Nonempty A] (α γ : ℝ) (sa : S × A) (sNext : S) (rTilde : ℝ)
    (Q : S × A → ℝ) (p : S × A) :
    asyncQUpdate α γ sa sNext rTilde Q p =
      if p = sa then (1 - α) * Q p + α * (rTilde + γ * stateMaxQ Q sNext) else Q p := (rfl)

/-- Asynchronous Q-learning trajectory $\{Q_t\}_{t \ge 0}$ initialized at $Q_0$. -/
def asyncQIter [Fintype A] [Nonempty A] (α γ : ℝ) (tr : ℕ → S × A) (sNext : ℕ → S)
    (rTilde : ℕ → ℝ) (Q₀ : S × A → ℝ) : ℕ → S × A → ℝ
  | 0 => Q₀
  | t + 1 => asyncQUpdate α γ (tr t) (sNext t) (rTilde t) (asyncQIter α γ tr sNext rTilde Q₀ t)

@[simp]
lemma asyncQIter_zero [Fintype A] [Nonempty A] (α γ : ℝ) (tr : ℕ → S × A) (sNext : ℕ → S)
    (rTilde : ℕ → ℝ) (Q₀ : S × A → ℝ) : asyncQIter α γ tr sNext rTilde Q₀ 0 = Q₀ := (rfl)

lemma asyncQIter_succ [Fintype A] [Nonempty A] (α γ : ℝ) (tr : ℕ → S × A) (sNext : ℕ → S)
    (rTilde : ℕ → ℝ) (Q₀ : S × A → ℝ) (t : ℕ) :
    asyncQIter α γ tr sNext rTilde Q₀ (t + 1) =
      asyncQUpdate α γ (tr t) (sNext t) (rTilde t)
        (asyncQIter α γ tr sNext rTilde Q₀ t) := (rfl)

end AlgorithmDefs

/-! ### 4. Error Decomposition and Shared Deterministic Unrolling Induction -/

section ErrorDecomp
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]

omit [DecidableEq S] [DecidableEq A] in
/-- Asynchronous noise perturbation $\eta_{t,1}(s_t, a_t) = \gamma (\max_{a'} Q_t(s_{t+1}, a') -
\sum_{s'} P(s' \mid s_t, a_t) \max_{a'} Q_t(s', a'))$ (`eqn:drift_params_1`). -/
def etaNoise (P : S → A → PMF S) (γ : ℝ) (sa : S × A) (sNext : S) (Q : S × A → ℝ) : ℝ :=
  γ * (stateMaxQ Q sNext - ∑ s' : S, (P sa.1 sa.2 s').toReal * stateMaxQ Q s')

omit [DecidableEq S] [DecidableEq A] in
lemma etaNoise_def (P : S → A → PMF S) (γ : ℝ) (sa : S × A) (sNext : S) (Q : S × A → ℝ) :
    etaNoise P γ sa sNext Q =
      γ * (stateMaxQ Q sNext - ∑ s' : S, (P sa.1 sa.2 s').toReal * stateMaxQ Q s') := (rfl)

omit [DecidableEq S] [DecidableEq A] in
lemma abs_etaNoise_le {P : S → A → PMF S} {γ B : ℝ} (hγ₀ : 0 ≤ γ)
    (sa : S × A) (sNext : S) {Q : S × A → ℝ} (hQ : ‖Q‖ ≤ B) :
    |etaNoise P γ sa sNext Q| ≤ 2 * γ * B := by
  rw [etaNoise, abs_mul, abs_of_nonneg hγ₀]
  have h1 : |stateMaxQ Q sNext| ≤ B := (abs_stateMaxQ_le Q sNext).trans hQ
  have h2 : |∑ s' : S, (P sa.1 sa.2 s').toReal * stateMaxQ Q s'| ≤ B := by
    calc
      |∑ s' : S, (P sa.1 sa.2 s').toReal * stateMaxQ Q s'|
        ≤ ∑ s' : S, (P sa.1 sa.2 s').toReal * |stateMaxQ Q s'| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun s' _ ↦ by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
      _ ≤ ∑ s' : S, (P sa.1 sa.2 s').toReal * B :=
          Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left ((abs_stateMaxQ_le Q s').trans hQ) ENNReal.toReal_nonneg
      _ = B := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  calc
    γ * |stateMaxQ Q sNext - ∑ s' : S, (P sa.1 sa.2 s').toReal * stateMaxQ Q s'|
      ≤ γ * (|stateMaxQ Q sNext| + |∑ s' : S, (P sa.1 sa.2 s').toReal * stateMaxQ Q s'|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) hγ₀
    _ ≤ γ * (B + B) := by gcongr
    _ = 2 * γ * B := by ring

/-- Noise martingale-difference drift $\zeta_{t,1}(s, a)$ (`eqn:drift_params`). -/
def zetaNoise (P : S → A → PMF S) (R : S → A → ℝ) (γ : ℝ) (lam : S × A → ℝ)
    (sa : S × A) (sNext : S) (Q : S × A → ℝ) (p : S × A) : ℝ :=
  (if p = sa then etaNoise P γ sa sNext Q else 0) -
    ((if p = sa then (1 : ℝ) else 0) - lam p) * (Q p - bellmanQOp P R γ Q p)

lemma zetaNoise_def (P : S → A → PMF S) (R : S → A → ℝ) (γ : ℝ) (lam : S × A → ℝ)
    (sa : S × A) (sNext : S) (Q : S × A → ℝ) (p : S × A) :
    zetaNoise P R γ lam sa sNext Q p =
      (if p = sa then etaNoise P γ sa sNext Q else 0) -
        ((if p = sa then (1 : ℝ) else 0) - lam p) * (Q p - bellmanQOp P R γ Q p) := (rfl)

omit [Fintype S] [Fintype A] [Nonempty A] in
/-- Adversarial reward-bias drift $\zeta_{t,2}(s, a) = (\tilde{r}_t - R(s_t, a_t)) \mathbf{1}_t$
(`eqn:drift_params`). -/
def zetaAdv (R : S → A → ℝ) (sa : S × A) (rTilde : ℝ) (p : S × A) : ℝ :=
  if p = sa then rTilde - R sa.1 sa.2 else 0

omit [Fintype S] [Fintype A] [Nonempty A] in
lemma zetaAdv_apply (R : S → A → ℝ) (sa : S × A) (rTilde : ℝ) (p : S × A) :
    zetaAdv R sa rTilde p = if p = sa then rTilde - R sa.1 sa.2 else 0 := (rfl)

lemma norm_zetaNoise_le {P : S → A → PMF S} {R : S → A → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {lam : S × A → ℝ} (hlam : ∀ p, lam p ∈ Set.Icc (0 : ℝ) 1)
    {B : ℝ} (hB : 0 ≤ B) {Q : S × A → ℝ} (hQ : ‖Q‖ ≤ B) (hTQ : ‖bellmanQOp P R γ Q‖ ≤ B)
    (sa : S × A) (sNext : S) :
    ‖zetaNoise P R γ lam sa sNext Q‖ ≤ (2 * γ + 2) * B := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p ↦ ?_
  rw [Real.norm_eq_abs, zetaNoise]
  have h1 : |if p = sa then etaNoise P γ sa sNext Q else 0| ≤ 2 * γ * B := by
    split_ifs
    · exact abs_etaNoise_le hγ₀ sa sNext hQ
    · simpa using mul_nonneg (mul_nonneg (by norm_num) hγ₀) hB
  have hD : |(if p = sa then (1 : ℝ) else 0) - lam p| ≤ 1 := by
    have hp := hlam p
    rw [abs_le]
    split_ifs <;> constructor <;> linarith [hp.1, hp.2]
  have hQdiff : |Q p - bellmanQOp P R γ Q p| ≤ B + B := by
    have hQp : |Q p| ≤ B := (Real.norm_eq_abs _ ▸ norm_le_pi_norm Q p).trans hQ
    have hTQp : |bellmanQOp P R γ Q p| ≤ B :=
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm (bellmanQOp P R γ Q) p).trans hTQ
    exact (abs_sub _ _).trans (add_le_add hQp hTQp)
  have hsub_le :
      |(if p = sa then etaNoise P γ sa sNext Q else 0) -
          ((if p = sa then (1 : ℝ) else 0) - lam p) * (Q p - bellmanQOp P R γ Q p)| ≤
        |if p = sa then etaNoise P γ sa sNext Q else 0| +
          |(if p = sa then (1 : ℝ) else 0) - lam p| * |Q p - bellmanQOp P R γ Q p| := by
    simpa [abs_mul] using
      abs_sub (if p = sa then etaNoise P γ sa sNext Q else 0)
        (((if p = sa then (1 : ℝ) else 0) - lam p) * (Q p - bellmanQOp P R γ Q p))
  calc
    |(if p = sa then etaNoise P γ sa sNext Q else 0) -
        ((if p = sa then (1 : ℝ) else 0) - lam p) * (Q p - bellmanQOp P R γ Q p)|
      ≤ |if p = sa then etaNoise P γ sa sNext Q else 0| +
          |(if p = sa then (1 : ℝ) else 0) - lam p| * |Q p - bellmanQOp P R γ Q p| := hsub_le
    _ ≤ 2 * γ * B + 1 * (B + B) := by gcongr
    _ = (2 * γ + 2) * B := by ring

omit [Nonempty A] in
lemma norm_zetaAdv_le (R : S → A → ℝ) (sa : S × A) (rTilde : ℝ) :
    ‖zetaAdv R sa rTilde‖ = |rTilde - R sa.1 sa.2| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun p ↦ ?_) ?_
  · rw [Real.norm_eq_abs, zetaAdv]; split_ifs <;> simp
  · have h := norm_le_pi_norm (zetaAdv R sa rTilde) sa
    simpa [Real.norm_eq_abs, zetaAdv] using h

/-- Cumulative discounted drift $\Delta_t^{(i)}(s, a) = \alpha \sum_{k=0}^{t}
(1 - \alpha \lambda(s, a))^{t-k} \zeta_k(s, a)$ (`eqn:drift_params_final_element_wise`). -/
def deltaAccum (α : ℝ) (lam : S × A → ℝ) (ζ : ℕ → S × A → ℝ) (t : ℕ) (p : S × A) : ℝ :=
  α * ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k) * ζ k p

omit [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A] in
lemma deltaAccum_def (α : ℝ) (lam : S × A → ℝ) (ζ : ℕ → S × A → ℝ) (t : ℕ) (p : S × A) :
    deltaAccum α lam ζ t p =
      α * ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k) * ζ k p := (rfl)

/-- Exact error recursion (`eqn:final_before-recursion`) for `asyncQIter`. -/
lemma asyncQIter_sub_optQValue_step {P : S → A → PMF S} {R : S → A → ℝ} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (α : ℝ) (lam : S × A → ℝ)
    (tr : ℕ → S × A) (sNext : ℕ → S) (rTilde : ℕ → ℝ) (Q₀ : S × A → ℝ) (t : ℕ) (p : S × A) :
    let Q := asyncQIter α γ tr sNext rTilde Q₀
    let Qstar := optQValue P R hγ₀ hγ₁
    Q (t + 1) p - Qstar p =
      (1 - α * lam p) * (Q t p - Qstar p) +
        α * lam p * (bellmanQOp P R γ (Q t) p - bellmanQOp P R γ Qstar p) +
        α * (zetaNoise P R γ lam (tr t) (sNext t) (Q t) p +
          zetaAdv R (tr t) (rTilde t) p) := by
  intro Q Qstar
  rw [bellmanQOp_optQValue]
  change asyncQUpdate α γ (tr t) (sNext t) (rTilde t) (Q t) p - Qstar p = _
  rw [asyncQUpdate_apply, zetaNoise, zetaAdv]
  by_cases hp : p = tr t
  · subst hp
    simp only [↓reduceIte, bellmanQOp_def, bellmanActionVal_def]
    rw [etaNoise]
    ring
  · simp only [hp, ↓reduceIte, zero_sub]
    ring

/-- Unrolled error decomposition (`eqn:adversarial_final_recursion`) over $0, \dots, t$. -/
theorem asyncQIter_sub_optQValue_unroll {P : S → A → PMF S} {R : S → A → ℝ} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (α : ℝ) (lam : S × A → ℝ)
    (tr : ℕ → S × A) (sNext : ℕ → S) (rTilde : ℕ → ℝ) (Q₀ : S × A → ℝ) (t : ℕ) (p : S × A) :
    let Q := asyncQIter α γ tr sNext rTilde Q₀
    let Qstar := optQValue P R hγ₀ hγ₁
    Q (t + 1) p - Qstar p =
      (1 - α * lam p) ^ (t + 1) * (Q₀ p - Qstar p) +
        α * lam p * ∑ k ∈ Finset.range (t + 1),
          (1 - α * lam p) ^ (t - k) * (bellmanQOp P R γ (Q k) p - bellmanQOp P R γ Qstar p) +
        deltaAccum α lam (fun k q ↦ zetaNoise P R γ lam (tr k) (sNext k) (Q k) q) t p +
        deltaAccum α lam (fun k q ↦ zetaAdv R (tr k) (rTilde k) q) t p := by
  intro Q Qstar
  induction t with
  | zero =>
    have h0 := asyncQIter_sub_optQValue_step (P := P) (R := R) hγ₀ hγ₁ α lam tr sNext rTilde Q₀ 0 p
    simp [deltaAccum, Q, Qstar] at h0 ⊢
    linarith
  | succ t ih =>
    have hs := asyncQIter_sub_optQValue_step (P := P) (R := R) hγ₀ hγ₁ α lam tr sNext rTilde Q₀
      (t + 1) p
    have hsplit (f : ℕ → ℝ) :
        ∑ k ∈ Finset.range (t + 2), (1 - α * lam p) ^ (t + 1 - k) * f k =
          (1 - α * lam p) * ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k) * f k +
            f (t + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hkt : t + 1 - k = t - k + 1 := by omega
      rw [hkt, pow_succ']
      ring
    simp only [deltaAccum] at ih ⊢
    rw [hsplit (fun k ↦ bellmanQOp P R γ (Q k) p - bellmanQOp P R γ Qstar p),
      hsplit (fun k ↦ zetaNoise P R γ lam (tr k) (sNext k) (Q k) p),
      hsplit (fun k ↦ zetaAdv R (tr k) (rTilde k) p)]
    rw [hs, ih]
    ring

/-- Deterministic contraction induction (`eqn:new_claim_adversary`): if `‖Δ₁ k‖ + ‖Δ₂ k‖ ≤ Δ` for
all $k < T$, then `‖Q_T - Q^*‖_∞ ≤ (1 - α λ_min (1 - γ))^T ‖Q_0 - Q^*‖_∞ + Δ / (1 - γ)`. -/
theorem norm_asyncQIter_sub_optQValue_le_of_delta_le {P : S → A → PMF S} {R : S → A → ℝ} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {α lamMin : ℝ} (hα₀ : 0 ≤ α) (hlam₀ : 0 < lamMin)
    {lam : S × A → ℝ} (hlam_lo : ∀ p, lamMin ≤ lam p) (hlam_hi : ∀ p, α * lam p ≤ 1)
    (tr : ℕ → S × A) (sNext : ℕ → S) (rTilde : ℕ → ℝ) (Q₀ : S × A → ℝ)
    (T : ℕ) {Δ : ℝ} (hΔ₀ : 0 ≤ Δ)
    (hΔ : ∀ k < T,
      ‖deltaAccum α lam (fun j q ↦ zetaNoise P R γ lam (tr j) (sNext j)
        (asyncQIter α γ tr sNext rTilde Q₀ j) q) k‖ +
      ‖deltaAccum α lam (fun j q ↦ zetaAdv R (tr j) (rTilde j) q) k‖ ≤ Δ) :
    let Q := asyncQIter α γ tr sNext rTilde Q₀
    let Qstar := optQValue P R hγ₀ hγ₁
    ‖Q T - Qstar‖ ≤ (1 - α * lamMin * (1 - γ)) ^ T * ‖Q₀ - Qstar‖ + Δ / (1 - γ) := by
  intro Q Qstar
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hcontr : 0 ≤ 1 - α * lamMin * (1 - γ) := by
    obtain ⟨p₀⟩ := (show Nonempty (S × A) from ⟨tr 0⟩)
    have hle1 : α * lamMin ≤ 1 := (mul_le_mul_of_nonneg_left (hlam_lo p₀) hα₀).trans (hlam_hi p₀)
    nlinarith [mul_nonneg hα₀ hlam₀.le]
  have hclaim : ∀ t : ℕ, t ≤ T →
      ‖Q t - Qstar‖ ≤ (1 - α * lamMin * (1 - γ)) ^ t * ‖Q₀ - Qstar‖ + Δ / (1 - γ) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      cases t with
      | zero =>
        simp only [pow_zero, one_mul]
        change ‖Q₀ - Qstar‖ ≤ ‖Q₀ - Qstar‖ + Δ / (1 - γ)
        linarith [div_nonneg hΔ₀ h1γ.le]
      | succ t =>
        have hΔt := hΔ t ht
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p ↦ ?_
        rw [Pi.sub_apply, Real.norm_eq_abs,
          asyncQIter_sub_optQValue_unroll hγ₀ hγ₁ α lam tr sNext rTilde Q₀ t p]
        have hlam_p0 : 0 ≤ α * lam p := mul_nonneg hα₀ (hlam₀.le.trans (hlam_lo p))
        have h1lam : 0 ≤ 1 - α * lam p := sub_nonneg.mpr (hlam_hi p)
        have hgeom : α * lam p * ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k) =
            1 - (1 - α * lam p) ^ (t + 1) := by
          have hsum_rev :
              ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k) =
                ∑ r ∈ Finset.range (t + 1), (1 - α * lam p) ^ r := by
            refine Finset.sum_bij (fun k _ ↦ t - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
              (fun r hr ↦ ⟨t - r, ?_, ?_⟩) (fun _ _ ↦ rfl)
            · rw [Finset.mem_range] at hk ⊢; omega
            · rw [Finset.mem_range] at hk₁ hk₂; omega
            · rw [Finset.mem_range] at hr ⊢; omega
            · rw [Finset.mem_range] at hr; omega
          have hgs := geom_sum_mul_neg (1 - α * lam p) (t + 1)
          rw [sub_sub_cancel] at hgs
          rw [hsum_rev, mul_comm, hgs]
        have hgeom_le : α * lam p * ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k) ≤ 1 := by
          rw [hgeom]
          linarith [pow_nonneg h1lam (t + 1)]
        have hδ1 : |deltaAccum α lam (fun j q ↦
            zetaNoise P R γ lam (tr j) (sNext j) (Q j) q) t p| +
            |deltaAccum α lam (fun j q ↦ zetaAdv R (tr j) (rTilde j) q) t p| ≤ Δ := by
          have a1 : |deltaAccum α lam (fun j q ↦
              zetaNoise P R γ lam (tr j) (sNext j) (Q j) q) t p| ≤
              ‖deltaAccum α lam (fun j q ↦
                zetaNoise P R γ lam (tr j) (sNext j) (Q j) q) t‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (deltaAccum α lam (fun j q ↦
              zetaNoise P R γ lam (tr j) (sNext j) (Q j) q) t) p
          have a2 : |deltaAccum α lam (fun j q ↦ zetaAdv R (tr j) (rTilde j) q) t p| ≤
              ‖deltaAccum α lam (fun j q ↦ zetaAdv R (tr j) (rTilde j) q) t‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm
              (deltaAccum α lam (fun j q ↦ zetaAdv R (tr j) (rTilde j) q) t) p
          linarith
        have hbell_sum :
            |α * lam p * ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k) *
                (bellmanQOp P R γ (Q k) p - bellmanQOp P R γ Qstar p)| ≤
              α * γ * lam p * ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k) *
                ((1 - α * lamMin * (1 - γ)) ^ k * ‖Q₀ - Qstar‖ + Δ / (1 - γ)) := by
          rw [abs_mul, abs_of_nonneg hlam_p0]
          calc
            α * lam p * |∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k) *
                (bellmanQOp P R γ (Q k) p - bellmanQOp P R γ Qstar p)|
              ≤ α * lam p * ∑ k ∈ Finset.range (t + 1), |(1 - α * lam p) ^ (t - k) *
                  (bellmanQOp P R γ (Q k) p - bellmanQOp P R γ Qstar p)| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hlam_p0
            _ ≤ α * lam p * ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k) *
                  (γ * ((1 - α * lamMin * (1 - γ)) ^ k * ‖Q₀ - Qstar‖ + Δ / (1 - γ))) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) hlam_p0
                rw [Finset.mem_range] at hk
                rw [abs_mul, abs_of_nonneg (pow_nonneg h1lam _)]
                refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h1lam _)
                have hpt : |bellmanQOp P R γ (Q k) p - bellmanQOp P R γ Qstar p| ≤
                    ‖bellmanQOp P R γ (Q k) - bellmanQOp P R γ Qstar‖ := by
                  simpa [Real.norm_eq_abs] using
                    norm_le_pi_norm (bellmanQOp P R γ (Q k) - bellmanQOp P R γ Qstar) p
                have hcon := norm_bellmanQOp_sub_le P R hγ₀ (Q k) Qstar
                have hih := ih k (by omega) (by omega)
                exact hpt.trans (hcon.trans (mul_le_mul_of_nonneg_left hih hγ₀))
            _ = α * γ * lam p * ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k) *
                  ((1 - α * lamMin * (1 - γ)) ^ k * ‖Q₀ - Qstar‖ + Δ / (1 - γ)) := by
                have hfac :
                    ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k) *
                        (γ * ((1 - α * lamMin * (1 - γ)) ^ k * ‖Q₀ - Qstar‖ + Δ / (1 - γ))) =
                      γ * ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k) *
                        ((1 - α * lamMin * (1 - γ)) ^ k * ‖Q₀ - Qstar‖ + Δ / (1 - γ)) := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun k _ ↦ by ring
                rw [hfac]
                ring
        have htelescope :
            (1 - α * lam p) ^ (t + 1) + α * γ * lam p * ∑ k ∈ Finset.range (t + 1),
                (1 - α * lam p) ^ (t - k) * (1 - α * lamMin * (1 - γ)) ^ k ≤
              (1 - α * lamMin * (1 - γ)) ^ (t + 1) := by
          set u : ℝ := 1 - α * lam p
          set v : ℝ := 1 - α * lamMin * (1 - γ)
          have _huv : u ≤ v := by
            have h1 : lamMin * (1 - γ) ≤ lamMin := mul_le_of_le_one_right hlam₀.le (by linarith)
            have h2 : lamMin * (1 - γ) ≤ lam p := h1.trans (hlam_lo p)
            nlinarith
          have hag : α * γ * lam p ≤ v - u := by
            have h1 : (1 - γ) * lamMin ≤ (1 - γ) * lam p :=
              mul_le_mul_of_nonneg_left (hlam_lo p) h1γ.le
            nlinarith
          have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (t + 1), u ^ (t - k) * v ^ k :=
            Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg h1lam _) (pow_nonneg hcontr _)
          have hmul_tele :
              (v - u) * ∑ k ∈ Finset.range (t + 1), u ^ (t - k) * v ^ k =
                v ^ (t + 1) - u ^ (t + 1) := by
            have hdiff : ∀ n : ℕ,
                (v - u) * ∑ k ∈ Finset.range n, u ^ (n - 1 - k) * v ^ k = v ^ n - u ^ n := by
              intro n
              induction n with
              | zero => simp
              | succ n ihn =>
                rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
                  mul_add]
                have hshift :
                    ∑ x ∈ Finset.range n, u ^ (n - x) * v ^ x =
                      u * ∑ x ∈ Finset.range n, u ^ (n - 1 - x) * v ^ x := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun x hx ↦ ?_
                  rw [Finset.mem_range] at hx
                  have : n - x = n - 1 - x + 1 := by omega
                  rw [this, pow_succ']
                  ring
                rw [hshift, show (v - u) * (u * ∑ x ∈ Finset.range n, u ^ (n - 1 - x) * v ^ x) =
                    u * ((v - u) * ∑ x ∈ Finset.range n, u ^ (n - 1 - x) * v ^ x) by ring, ihn]
                ring
            simpa using hdiff (t + 1)
          have hle_tele :
              α * γ * lam p * ∑ k ∈ Finset.range (t + 1), u ^ (t - k) * v ^ k ≤
                v ^ (t + 1) - u ^ (t + 1) := by
            calc
              α * γ * lam p * ∑ k ∈ Finset.range (t + 1), u ^ (t - k) * v ^ k
                ≤ (v - u) * ∑ k ∈ Finset.range (t + 1), u ^ (t - k) * v ^ k :=
                  mul_le_mul_of_nonneg_right hag hsum_nonneg
              _ = v ^ (t + 1) - u ^ (t + 1) := hmul_tele
          linarith
        have h0p : |Q₀ p - Qstar p| ≤ ‖Q₀ - Qstar‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (Q₀ - Qstar) p
        have hsplit_bell :
            α * γ * lam p * ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k) *
                ((1 - α * lamMin * (1 - γ)) ^ k * ‖Q₀ - Qstar‖ + Δ / (1 - γ)) =
              (α * γ * lam p * ∑ k ∈ Finset.range (t + 1),
                  (1 - α * lam p) ^ (t - k) * (1 - α * lamMin * (1 - γ)) ^ k) * ‖Q₀ - Qstar‖ +
                γ * (α * lam p * ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k)) *
                  (Δ / (1 - γ)) := by
          rw [Finset.sum_congr rfl fun k _ ↦ show
              (1 - α * lam p) ^ (t - k) *
                  ((1 - α * lamMin * (1 - γ)) ^ k * ‖Q₀ - Qstar‖ + Δ / (1 - γ)) =
                ((1 - α * lam p) ^ (t - k) * (1 - α * lamMin * (1 - γ)) ^ k) * ‖Q₀ - Qstar‖ +
                  (1 - α * lam p) ^ (t - k) * (Δ / (1 - γ)) by ring,
            Finset.sum_add_distrib, mul_add, ← Finset.sum_mul, ← Finset.sum_mul]
          ring
        have hfirst : |(1 - α * lam p) ^ (t + 1) * (Q₀ p - Qstar p)| ≤
            (1 - α * lam p) ^ (t + 1) * ‖Q₀ - Qstar‖ := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg h1lam _)]
          exact mul_le_mul_of_nonneg_left h0p (pow_nonneg h1lam _)
        have htail :
            γ * (α * lam p * ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k)) *
                (Δ / (1 - γ)) + Δ ≤ Δ / (1 - γ) := by
          have h1 : γ * (α * lam p * ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k)) ≤
              γ := by
            calc
              γ * (α * lam p * ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k))
                ≤ γ * 1 := mul_le_mul_of_nonneg_left hgeom_le hγ₀
              _ = γ := mul_one γ
          have h2 :
              γ * (α * lam p * ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k)) *
                  (Δ / (1 - γ)) ≤ γ * (Δ / (1 - γ)) :=
            mul_le_mul_of_nonneg_right h1 (div_nonneg hΔ₀ h1γ.le)
          have h3 : γ * (Δ / (1 - γ)) + Δ = Δ / (1 - γ) := by
            field_simp [h1γ.ne']
            ring
          linarith
        have htri1 := abs_add_le
          ((1 - α * lam p) ^ (t + 1) * (Q₀ p - Qstar p) +
            α * lam p * ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k) *
              (bellmanQOp P R γ (Q k) p - bellmanQOp P R γ Qstar p))
          (deltaAccum α lam (fun j q ↦ zetaNoise P R γ lam (tr j) (sNext j) (Q j) q) t p +
            deltaAccum α lam (fun j q ↦ zetaAdv R (tr j) (rTilde j) q) t p)
        have htri2 := abs_add_le
          ((1 - α * lam p) ^ (t + 1) * (Q₀ p - Qstar p))
          (α * lam p * ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k) *
            (bellmanQOp P R γ (Q k) p - bellmanQOp P R γ Qstar p))
        have htri3 := abs_add_le
          (deltaAccum α lam (fun j q ↦ zetaNoise P R γ lam (tr j) (sNext j) (Q j) q) t p)
          (deltaAccum α lam (fun j q ↦ zetaAdv R (tr j) (rTilde j) q) t p)
        have heq_assoc :
            (1 - α * lam p) ^ (t + 1) * (Q₀ p - Qstar p) +
              α * lam p * ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k) *
                (bellmanQOp P R γ (Q k) p - bellmanQOp P R γ Qstar p) +
              deltaAccum α lam (fun j q ↦ zetaNoise P R γ lam (tr j) (sNext j) (Q j) q) t p +
              deltaAccum α lam (fun j q ↦ zetaAdv R (tr j) (rTilde j) q) t p =
            ((1 - α * lam p) ^ (t + 1) * (Q₀ p - Qstar p) +
              α * lam p * ∑ k ∈ Finset.range (t + 1), (1 - α * lam p) ^ (t - k) *
                (bellmanQOp P R γ (Q k) p - bellmanQOp P R γ Qstar p)) +
              (deltaAccum α lam (fun j q ↦ zetaNoise P R γ lam (tr j) (sNext j) (Q j) q) t p +
                deltaAccum α lam (fun j q ↦ zetaAdv R (tr j) (rTilde j) q) t p) := by ring
        rw [heq_assoc]
        have _hmain := htri1.trans (add_le_add htri2 htri3)
        have _hsub0 :
            (1 - α * lam p) ^ (t + 1) * ‖Q₀ - Qstar‖ +
              (α * γ * lam p * ∑ k ∈ Finset.range (t + 1),
                (1 - α * lam p) ^ (t - k) * (1 - α * lamMin * (1 - γ)) ^ k) * ‖Q₀ - Qstar‖ =
            ((1 - α * lam p) ^ (t + 1) +
              α * γ * lam p * ∑ k ∈ Finset.range (t + 1),
                (1 - α * lam p) ^ (t - k) * (1 - α * lamMin * (1 - γ)) ^ k) * ‖Q₀ - Qstar‖ := by
          ring
        have hmono0 :
            ((1 - α * lam p) ^ (t + 1) +
              α * γ * lam p * ∑ k ∈ Finset.range (t + 1),
                (1 - α * lam p) ^ (t - k) * (1 - α * lamMin * (1 - γ)) ^ k) * ‖Q₀ - Qstar‖ ≤
              (1 - α * lamMin * (1 - γ)) ^ (t + 1) * ‖Q₀ - Qstar‖ :=
          mul_le_mul_of_nonneg_right htelescope (norm_nonneg _)
        linarith
  exact hclaim T le_rfl

/-- Uniform boundedness of `asyncQIter` when `Q₀ = 0` and `|rTilde k| ≤ B` for `k < t`. -/
lemma norm_asyncQIter_le {α γ B : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hB : 0 ≤ B) (tr : ℕ → S × A) (sNext : ℕ → S) (rTilde : ℕ → ℝ) (t : ℕ)
    (hr : ∀ k < t, |rTilde k| ≤ B) :
    ‖asyncQIter α γ tr sNext rTilde 0 t‖ ≤ B / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  induction t with
  | zero =>
    simp only [asyncQIter_zero, norm_zero]
    exact div_nonneg hB h1γ.le
  | succ t ih =>
    have iht := ih (fun k hk ↦ hr k (Nat.lt_succ_of_lt hk))
    have hrt := hr t (Nat.lt_succ_self t)
    refine (pi_norm_le_iff_of_nonneg (div_nonneg hB h1γ.le)).mpr fun p ↦ ?_
    rw [Real.norm_eq_abs, asyncQIter_succ, asyncQUpdate_apply]
    split_ifs with hp
    · have hQ : |asyncQIter α γ tr sNext rTilde 0 t p| ≤ B / (1 - γ) :=
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm (asyncQIter α γ tr sNext rTilde 0 t) p).trans iht
      have hmax : |stateMaxQ (asyncQIter α γ tr sNext rTilde 0 t) (sNext t)| ≤ B / (1 - γ) :=
        (abs_stateMaxQ_le _ _).trans iht
      calc
        |(1 - α) * asyncQIter α γ tr sNext rTilde 0 t p +
            α * (rTilde t + γ * stateMaxQ (asyncQIter α γ tr sNext rTilde 0 t) (sNext t))|
          ≤ |(1 - α) * asyncQIter α γ tr sNext rTilde 0 t p| +
              |α * (rTilde t + γ * stateMaxQ (asyncQIter α γ tr sNext rTilde 0 t) (sNext t))| :=
            abs_add_le _ _
        _ ≤ (1 - α) * |asyncQIter α γ tr sNext rTilde 0 t p| +
              α * (|rTilde t| +
                γ * |stateMaxQ (asyncQIter α γ tr sNext rTilde 0 t) (sNext t)|) := by
            rw [abs_mul, abs_of_nonneg h1α, abs_mul, abs_of_nonneg hα₀]
            gcongr
            simpa [abs_mul, abs_of_nonneg hγ₀] using abs_add_le (rTilde t)
              (γ * stateMaxQ (asyncQIter α γ tr sNext rTilde 0 t) (sNext t))
        _ ≤ (1 - α) * (B / (1 - γ)) + α * (B + γ * (B / (1 - γ))) := by gcongr
        _ = B / (1 - γ) := by field_simp [h1γ.ne']; ring
    · exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (asyncQIter α γ tr sNext rTilde 0 t) p).trans iht

end ErrorDecomp

/-! ### 5. Non-Degenerate Two-State Behavior Chain Witness -/

section NonVacuityWitness

/-- Concrete two-state, two-action behavior transition kernel with uniform random actions and
symmetric lazy transition kernel: verifies Assumption 1 (`IsStochasticMatrix`, `IsIrreducible`,
`IsAperiodic`) is jointly inhabited on a nontrivial finite MDP. -/
theorem exists_nondegenerate_mdp_behavior_chain :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (μ : Fin 2 → PMF (Fin 2)) (R : Fin 2 → Fin 2 → ℝ)
      (hIrr : (behaviorStateMatrix P μ).IsIrreducible),
      IsStochasticMatrix (behaviorStateMatrix P μ) ∧
      (behaviorStateMatrix P μ).IsAperiodic ∧
      (∀ s a, 0 < (μ s a).toReal) ∧
      (∀ s a, |R s a| ≤ 1) ∧
      minVisitProb P μ hIrr = 1 / 4 := by
  let P₀ : Fin 2 → Fin 2 → PMF (Fin 2) := fun s _ ↦
    PMF.ofFintype (fun s' ↦ ((if s' = s then (3 / 4 : ℝ≥0) else (1 / 4 : ℝ≥0) : ℝ≥0) : ENNReal))
      (by
        exact_mod_cast
          (by fin_cases s <;> simp [Fin.sum_univ_two] <;> norm_num :
            ∑ s' : Fin 2, (if s' = s then (3 / 4 : ℝ≥0) else 1 / 4) = 1))
  let μ₀ : Fin 2 → PMF (Fin 2) := fun _ ↦
    PMF.ofFintype (fun _ ↦ ((1 / 2 : ℝ≥0) : ENNReal))
      (by
        rw [Fin.sum_univ_two]
        exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1))
  let R₀ : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 1 else 0
  have hStoch := isStochasticMatrix_behaviorStateMatrix P₀ μ₀
  have hPos : ∀ i j, 0 < behaviorStateMatrix P₀ μ₀ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [behaviorStateMatrix_apply, P₀, μ₀]
  have hIrr : (behaviorStateMatrix P₀ μ₀).IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos (fun i j ↦ hStoch.nonneg i j)]
    exact fun i j ↦ ⟨1, Nat.zero_lt_one, by simpa using hPos i j⟩
  have hAp : (behaviorStateMatrix P₀ μ₀).IsAperiodic := by
    rw [Matrix.isAperiodic_iff]
    intro x
    refine ⟨1, fun k hk ↦ ?_⟩
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_succ, Matrix.mul_apply]
      have hnonneg : ∀ j, 0 ≤ ((behaviorStateMatrix P₀ μ₀ ^ k) x j) *
          behaviorStateMatrix P₀ μ₀ j x := fun j ↦
        mul_nonneg ((hStoch.pow k).nonneg x j) (hStoch.nonneg j x)
      have hrow : ∑ j : Fin 2, (behaviorStateMatrix P₀ μ₀ ^ k) x j = 1 := (hStoch.pow k).row_sum x
      have hex : ∃ j : Fin 2, 0 < (behaviorStateMatrix P₀ μ₀ ^ k) x j := by
        by_contra! hle
        have hzero : ∑ j : Fin 2, (behaviorStateMatrix P₀ μ₀ ^ k) x j ≤ 0 :=
          Finset.sum_nonpos fun j _ ↦ hle j
        linarith
      obtain ⟨j₀, hj₀⟩ := hex
      exact lt_of_lt_of_le (mul_pos hj₀ (hPos j₀ x))
        (Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ j₀))
  have hμ : ∀ s a, 0 < (μ₀ s a).toReal := fun s a ↦ by simp [μ₀]
  have hR : ∀ s a, |R₀ s a| ≤ 1 := fun s a ↦ by fin_cases a <;> norm_num [R₀]
  have hU := hIrr.isUnichain hStoch
  have hstat_half : behaviorStationary P₀ μ₀ hIrr = fun _ ↦ (1 / 2 : ℝ) := by
    symm
    refine hU.eq_stationary ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩ ?_
    rw [isStationaryMeasure_iff]
    ext j
    fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, behaviorStateMatrix_apply, P₀, μ₀] <;>
      norm_num
  have hmin : minVisitProb P₀ μ₀ hIrr = 1 / 4 := by
    have hfn : stateActionVisitProb P₀ μ₀ hIrr = fun _ ↦ (1 / 4 : ℝ) := by
      ext sa
      rw [stateActionVisitProb, hstat_half]
      simp [μ₀]
      norm_num
    rw [minVisitProb, hfn]
    exact Finset.inf'_const Finset.univ_nonempty (1 / 4 : ℝ)
  exact ⟨P₀, μ₀, R₀, hIrr, hStoch, hAp, hμ, hR, hmin⟩

end NonVacuityWitness

end Papers.arxiv_2509_08933

end
end
