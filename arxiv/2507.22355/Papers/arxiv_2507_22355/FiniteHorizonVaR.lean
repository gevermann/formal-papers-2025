module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Jinyan Pan, "Markov Decision
   Processes with Value-at-Risk Criterion", arXiv:2507.22355, https://arxiv.org/abs/2507.22355.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22355.MDPModel
public import Papers.arxiv_2507_22355.Preliminaries

/-!
# Maximization of Finite-Horizon VaR MDPs ($\mathcal{M}_2$)

Formalization of Sections 2.3 and 4 (finite-horizon Value-at-Risk $\mathrm{VaR}^u(s_0)$ and
$\mathrm{VaR}^*(s_0)$, tail probability $F^u(s_0, \lambda_0)$, auxiliary probabilistic
minimization MDP $\hat{\mathcal{M}}_2(\lambda_0)$, augmented-state MDP $\tilde{\mathcal{M}}_2$
with state space $\mathcal{S} \times \mathbb{R}$, Bellman policy evaluation operator
$\mathbb{L}^\varphi$ and Bellman optimality operator $\mathbb{L}^*$, finite-horizon backward
dynamic programming Lemma 3, policy correspondence and value equivalence Lemma 4, optimization
equivalence Theorem 5, policy improvement rule Corollary 1, optimality condition Corollary 2,
and finite-step policy iteration Algorithm 2 / Theorem 6) of Li Xia and Jinyan Pan,
*Markov Decision Processes with Value-at-Risk Criterion* (`arXiv:2507.22355`).

## Main declarations

- `Papers.«arxiv-2507.22355».FiniteMDP.horizonCdf`, `horizonVaR`, `horizonOptimalVaR`,
  `horizonProbMinOpt`: finite-horizon tail probability $F^u(s_0, \lambda_0)$,
  $\mathrm{VaR}^u(s_0)$, $\mathrm{VaR}^*(s_0)$, and $F^*(s_0, \lambda_0)$.
- `Papers.«arxiv-2507.22355».AugPolicy`, `AugRMPolicy`, `AugDMPolicy`, `augPolicyValue`,
  `augOptValue`, `augBellmanOp`, `augBellmanOptOp`, `augPolicyEvalDP`, `augOptDP`,
  `augGreedyRule`: augmented-state MDP $\tilde{\mathcal{M}}_2$ on $\mathcal{S} \times \mathbb{R}$,
  Bellman operators $\mathbb{L}^\varphi, \mathbb{L}^*$, backward dynamic programming
  (`augDP_eval`, `augDP_opt`, Lemma 3).
- `Papers.«arxiv-2507.22355».augDMToDH`, `augDMToDHByInit`, `isLeast_augPolicyValue_DM`,
  `horizonCdf_augDMToDH_eq_augPolicyValue`, `horizonCdf_augDMToDHByInit_eq`,
  `horizonProbMin_attained_by_DH`: policy correspondence and value equivalence (Lemma 4) plus
  optimality over all randomized history-dependent policies $\mathcal{U}^{\mathrm{RH}}$.
- `Papers.«arxiv-2507.22355».horizonVaRMax_equiv`, `horizonVaRMax_equiv_at`,
  `exists_dhPolicy_horizonVaR_eq_horizonOptimalVaR_forall`, `horizonVaRMax_policyImprove`,
  `horizonVaRMax_policyImprove_forall`, `horizonVaRMax_opt_iff`, `horizonVaRMaxPiStep`,
  `horizonVaRMaxPiTrace`, `horizonVaRMax_pi_terminates_optimal`: Theorem 5, Corollaries 1–2,
  Algorithm 2, Theorem 6.

## Source correspondence

- `VaR_MDP_v11.tex`, Section 2.3 (lines 686–713) and Section 4
  (lines 1178–1770): `horizonCdf`, `horizonVaR`, `horizonOptimalVaR`, `horizonProbMinOpt`,
  `augBellmanOp`, `augBellmanOptOp`, `augDP_eval`, `augDP_opt`, `augDMToDH`, `augDMToDHByInit`,
  `horizonCdf_augDMToDH_eq_augPolicyValue`, `horizonVaRMax_equiv`, `horizonVaRMax_policyImprove`,
  `horizonVaRMax_policyImprove_forall`, `horizonVaRMax_opt_iff`, `horizonVaRMaxPiTrace`,
  `horizonVaRMax_pi_terminates_optimal`.
-/

@[expose] public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2507_22355

section FiniteHorizonDefinitions

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Finite-horizon tail probability $F^u(s_0, \lambda_0) := \mathbb{P}_{s_0}^u(R_{0:T} \le
\lambda_0)$ for policy `u : RHPolicy M`. -/
noncomputable def FiniteMDP.horizonCdf (M : FiniteMDP S A) (T : ℕ) (u : RHPolicy M)
    (s₀ : S) (η : ℝ) : ℝ :=
  (trajProb M u s₀).real {ω : Trajectory S A | accumReward M T ω ≤ η}

/-- Unfolding formula for `FiniteMDP.horizonCdf`. -/
lemma FiniteMDP.horizonCdf_def (M : FiniteMDP S A) (T : ℕ) (u : RHPolicy M) (s₀ : S)
    (η : ℝ) :
    M.horizonCdf T u s₀ η =
      (trajProb M u s₀).real {ω : Trajectory S A | accumReward M T ω ≤ η} := rfl

/-- `M.horizonCdf T u s₀ η` is nonnegative. -/
lemma FiniteMDP.horizonCdf_nonneg (M : FiniteMDP S A) (T : ℕ) (u : RHPolicy M) (s₀ : S)
    (η : ℝ) : 0 ≤ M.horizonCdf T u s₀ η := measureReal_nonneg

/-- `M.horizonCdf T u s₀ η` is at most `1`. -/
lemma FiniteMDP.horizonCdf_le_one (M : FiniteMDP S A) (T : ℕ) (u : RHPolicy M) (s₀ : S)
    (η : ℝ) : M.horizonCdf T u s₀ η ≤ 1 := measureReal_le_one

/-- Monotonicity of `M.horizonCdf T u s₀` in the threshold `η`. -/
lemma FiniteMDP.horizonCdf_mono (M : FiniteMDP S A) (T : ℕ) (u : RHPolicy M) (s₀ : S)
    {η₁ η₂ : ℝ} (h : η₁ ≤ η₂) : M.horizonCdf T u s₀ η₁ ≤ M.horizonCdf T u s₀ η₂ :=
  measureReal_mono fun _ hω ↦ hω.trans h

/-- Exact evaluation formula for `M.horizonCdf T u s₀ η` using `policyEvalFrom`. -/
theorem FiniteMDP.horizonCdf_eq_policyEvalFrom (M : FiniteMDP S A) (T : ℕ) (u : RHPolicy M)
    (s₀ : S) (η : ℝ) :
    M.horizonCdf T u s₀ η =
      policyEvalFrom M u T
        (fun x ↦ by classical exact if ∑ t : Fin T, M.reward (x t).1 (x t).2 ≤ η then 1 else 0)
        0 (History.nil s₀) := by
  classical
  let g : (Fin T → S × A) → ℝ :=
    fun x ↦ if ∑ t : Fin T, M.reward (x t).1 (x t).2 ≤ η then 1 else 0
  have hind : (fun ω : Trajectory S A ↦
      ({ω : Trajectory S A | accumReward M T ω ≤ η}).indicator (fun _ ↦ (1 : ℝ)) ω) =
      fun ω ↦ g (fun t : Fin T ↦ ω t) := by
    funext ω
    by_cases h : accumReward M T ω ≤ η
    · have h1 : ({ω : Trajectory S A | accumReward M T ω ≤ η}.indicator (fun _ ↦ (1 : ℝ)) ω) = 1 :=
        Set.indicator_of_mem h _
      have h2 : g (fun t : Fin T ↦ ω t) = 1 := by
        dsimp [g]; rw [← accumReward_def]; simp [h]
      rw [h1, h2]
    · have h1 : ({ω : Trajectory S A | accumReward M T ω ≤ η}.indicator (fun _ ↦ (1 : ℝ)) ω) = 0 :=
        Set.indicator_of_notMem h _
      have h2 : g (fun t : Fin T ↦ ω t) = 0 := by
        dsimp [g]; rw [← accumReward_def]; simp [h]
      rw [h1, h2]
  have hmeas : MeasurableSet {ω : Trajectory S A | accumReward M T ω ≤ η} :=
    measurable_accumReward M T measurableSet_Iic
  rw [FiniteMDP.horizonCdf_def, ← integral_indicator_one hmeas]
  change ∫ ω : Trajectory S A,
      {ω : Trajectory S A | accumReward M T ω ≤ η}.indicator (fun _ ↦ (1 : ℝ)) ω
        ∂trajProb M u s₀ = _
  rw [hind, integral_prefix_eq_policyEvalFrom]

/-- Finite-horizon Value-at-Risk $\mathrm{VaR}^u(s_0) := \inf\{\lambda \in \mathbb{R} :
\mathbb{P}_{s_0}^u(R_{0:T} \le \lambda) \ge \alpha\}$ at confidence level $\alpha$. -/
noncomputable def FiniteMDP.horizonVaR (M : FiniteMDP S A) (T : ℕ) (α : ℝ) (u : RHPolicy M)
    (s₀ : S) : ℝ :=
  rvVaR (trajProb M u s₀) α (accumReward M T)

/-- Unfolding formula for `FiniteMDP.horizonVaR`. -/
lemma FiniteMDP.horizonVaR_def (M : FiniteMDP S A) (T : ℕ) (α : ℝ) (u : RHPolicy M) (s₀ : S) :
    M.horizonVaR T α u s₀ = rvVaR (trajProb M u s₀) α (accumReward M T) := rfl

/-- Galois characterization of `horizonVaR`: $\mathrm{VaR}^u(s_0) \le \lambda_0 \iff
\alpha \le F^u(s_0, \lambda_0)$. -/
theorem FiniteMDP.horizonVaR_le_iff (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u : RHPolicy M) (s₀ : S) (η : ℝ) :
    M.horizonVaR T α u s₀ ≤ η ↔ α ≤ M.horizonCdf T u s₀ η :=
  rvVaR_le_iff_of_finite_range (trajProb M u s₀) (measurable_accumReward M T)
    (accumReward_mem_horizonRewardSupport_ae M u s₀ T) hα η

/-- Strict Galois characterization of `horizonVaR`:
$F^u(s_0, \lambda_0) < \alpha \iff \lambda_0 < \mathrm{VaR}^u(s_0)$. -/
theorem FiniteMDP.lt_horizonVaR_iff (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u : RHPolicy M) (s₀ : S) (η : ℝ) :
    η < M.horizonVaR T α u s₀ ↔ M.horizonCdf T u s₀ η < α :=
  lt_rvVaR_iff_of_finite_range (trajProb M u s₀) (measurable_accumReward M T)
    (accumReward_mem_horizonRewardSupport_ae M u s₀ T) hα η

/-- For `α ∈ (0, 1]`, `M.horizonVaR T α u s₀` always lies in `horizonRewardSupport M T`. -/
theorem FiniteMDP.horizonVaR_mem_horizonRewardSupport (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u : RHPolicy M) (s₀ : S) :
    M.horizonVaR T α u s₀ ∈ horizonRewardSupport M T :=
  rvVaR_mem_of_ae_mem_finset (trajProb M u s₀) (measurable_accumReward M T)
    (accumReward_mem_horizonRewardSupport_ae M u s₀ T) hα

/-- Simplification of `horizonVaR` over $\Lambda_0$:
$\mathrm{VaR}^u(s_0) = \min\{\lambda_0 \in \Lambda_0 : F^u(s_0, \lambda_0) \ge \alpha\}$. -/
theorem FiniteMDP.horizonVaR_eq_min' (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u : RHPolicy M) (s₀ : S)
    [DecidablePred fun η ↦ α ≤ M.horizonCdf T u s₀ η] :
    M.horizonVaR T α u s₀ =
      ((horizonRewardSupport M T).filter fun η ↦ α ≤ M.horizonCdf T u s₀ η).min'
        ⟨M.horizonVaR T α u s₀, Finset.mem_filter.mpr
          ⟨M.horizonVaR_mem_horizonRewardSupport T hα u s₀,
            (M.horizonVaR_le_iff T hα u s₀ _).mp le_rfl⟩⟩ := by
  have hne : ((horizonRewardSupport M T).filter fun η ↦ α ≤ M.horizonCdf T u s₀ η).Nonempty :=
    ⟨M.horizonVaR T α u s₀, Finset.mem_filter.mpr
      ⟨M.horizonVaR_mem_horizonRewardSupport T hα u s₀,
        (M.horizonVaR_le_iff T hα u s₀ _).mp le_rfl⟩⟩
  have hleast : IsLeast
      {η : ℝ | η ∈ (horizonRewardSupport M T : Set ℝ) ∧ α ≤ M.horizonCdf T u s₀ η}
      (M.horizonVaR T α u s₀) :=
    ⟨⟨M.horizonVaR_mem_horizonRewardSupport T hα u s₀,
      (M.horizonVaR_le_iff T hα u s₀ _).mp le_rfl⟩,
      fun _ hη ↦ (M.horizonVaR_le_iff T hα u s₀ _).mpr hη.2⟩
  have hmin := ((horizonRewardSupport M T).filter fun η ↦ α ≤ M.horizonCdf T u s₀ η).isLeast_min'
    hne
  have hset : (((horizonRewardSupport M T).filter fun η ↦ α ≤ M.horizonCdf T u s₀ η :
      Finset ℝ) : Set ℝ) =
      {η : ℝ | η ∈ (horizonRewardSupport M T : Set ℝ) ∧ α ≤ M.horizonCdf T u s₀ η} := by
    ext η; rw [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq, Finset.mem_coe]
  rw [hset] at hmin
  exact hleast.unique hmin

/-- Optimal finite-horizon VaR $\mathrm{VaR}^*(s_0) := \sup_{u \in \mathcal{U}^{\mathrm{RH}}}
\mathrm{VaR}^u(s_0)$ for $\mathcal{M}_2$. -/
noncomputable def FiniteMDP.horizonOptimalVaR (M : FiniteMDP S A) (T : ℕ) (α : ℝ)
    (s₀ : S) : ℝ :=
  sSup (Set.range fun u : RHPolicy M ↦ M.horizonVaR T α u s₀)

/-- Unfolding formula for `FiniteMDP.horizonOptimalVaR`. -/
lemma FiniteMDP.horizonOptimalVaR_def (M : FiniteMDP S A) (T : ℕ) (α : ℝ) (s₀ : S) :
    M.horizonOptimalVaR T α s₀ = sSup (Set.range fun u : RHPolicy M ↦ M.horizonVaR T α u s₀) :=
  rfl

/-- Optimal finite-horizon tail probability $F^*(s_0, \lambda_0) :=
\inf_{u \in \mathcal{U}^{\mathrm{RH}}} F^u(s_0, \lambda_0)$ for $\hat{\mathcal{M}}_2(\lambda_0)$.
-/
noncomputable def FiniteMDP.horizonProbMinOpt (M : FiniteMDP S A) (T : ℕ)
    (s₀ : S) (η : ℝ) : ℝ :=
  sInf (Set.range fun u : RHPolicy M ↦ M.horizonCdf T u s₀ η)

/-- Unfolding formula for `FiniteMDP.horizonProbMinOpt`. -/
lemma FiniteMDP.horizonProbMinOpt_def (M : FiniteMDP S A) (T : ℕ) (s₀ : S) (η : ℝ) :
    M.horizonProbMinOpt T s₀ η = sInf (Set.range fun u : RHPolicy M ↦ M.horizonCdf T u s₀ η) := rfl

/-- Upper bound `M.horizonProbMinOpt T s₀ η ≤ M.horizonCdf T u s₀ η` for `u : RHPolicy M`. -/
lemma FiniteMDP.horizonProbMinOpt_le (M : FiniteMDP S A) (T : ℕ) (s₀ : S) (η : ℝ)
    (u : RHPolicy M) : M.horizonProbMinOpt T s₀ η ≤ M.horizonCdf T u s₀ η :=
  csInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact M.horizonCdf_nonneg T v s₀ η⟩ ⟨u, rfl⟩

/-- Upper bound `M.horizonVaR T α u s₀ ≤ M.horizonOptimalVaR T α s₀` for `α ∈ (0, 1]` and
`u : RHPolicy M`. -/
lemma FiniteMDP.horizonVaR_le_horizonOptimalVaR (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u : RHPolicy M) (s₀ : S) :
    M.horizonVaR T α u s₀ ≤ M.horizonOptimalVaR T α s₀ := by
  have : Nonempty S := ⟨s₀⟩
  let maxR := (horizonRewardSupport M T).max' (horizonRewardSupport_nonempty M T)
  refine le_csSup ⟨maxR, ?_⟩ ⟨u, rfl⟩
  rintro _ ⟨v, rfl⟩
  exact (horizonRewardSupport M T).le_max' _ (M.horizonVaR_mem_horizonRewardSupport T hα v s₀)

end FiniteHorizonDefinitions

section AugmentedMDP

/-- Augmented state-action history $\tilde{h}_t = ((s_0, \lambda_0, a_0), \dots,
(s_{t-1}, \lambda_{t-1}, a_{t-1}), (s_t, \lambda_t))$ in $\tilde{\mathcal{S}} =
\mathcal{S} \times \mathbb{R}$. -/
@[ext]
structure AugHistory (S A : Type*) (t : ℕ) where
  /-- Sequence of past augmented `(state, target, action)` tuples at epochs `0, ..., t - 1`. -/
  pairs : Fin t → (S × ℝ) × A
  /-- Current augmented state `(s_t, λ_t)` at epoch `t`. -/
  last : S × ℝ

namespace AugHistory

/-- Empty augmented history at epoch `0` starting at `(s₀, λ₀)`. -/
def nil {S A : Type*} (s₀ : S) (η₀ : ℝ) : AugHistory S A 0 := ⟨Fin.elim0, (s₀, η₀)⟩

/-- Extend an augmented history by action `a` and next state `(s', λ')`. -/
def snoc {S A : Type*} {t : ℕ} (h : AugHistory S A t) (a : A) (s' : S) (η' : ℝ) :
    AugHistory S A (t + 1) :=
  ⟨Fin.snoc h.pairs (h.last, a), (s', η')⟩

@[simp]
lemma nil_last {S A : Type*} (s₀ : S) (η₀ : ℝ) :
    (nil (A := A) s₀ η₀).last = (s₀, η₀) := rfl

@[simp]
lemma snoc_last {S A : Type*} {t : ℕ} (h : AugHistory S A t) (a : A) (s' : S) (η' : ℝ) :
    (h.snoc a s' η').last = (s', η') := rfl

/-- Project an augmented history to the underlying original-MDP history in `History S A t`. -/
def toHistory {S A : Type*} {t : ℕ} (h : AugHistory S A t) : History S A t :=
  ⟨fun i ↦ ((h.pairs i).1.1, (h.pairs i).2), h.last.1⟩

@[simp]
lemma toHistory_nil {S A : Type*} (s₀ : S) (η₀ : ℝ) :
    (nil (A := A) s₀ η₀).toHistory = History.nil s₀ :=
  History.ext (funext fun i ↦ Fin.elim0 i) rfl

@[simp]
lemma toHistory_snoc {S A : Type*} {t : ℕ} (h : AugHistory S A t) (a : A) (s' : S) (η' : ℝ) :
    (h.snoc a s' η').toHistory = h.toHistory.snoc a s' := by
  refine History.ext (funext fun i ↦ ?_) rfl
  refine Fin.lastCases ?_ ?_ i
  · simp [snoc, toHistory, History.snoc_def]
  · intro j; simp [snoc, toHistory, History.snoc_def]

/-- Canonical lift of an original-MDP history `h : History S A t` to an augmented history with
initial remaining goal `η₀`. -/
def ofHistory {S A : Type*} [Fintype S] [Fintype A] {t : ℕ} (M : FiniteMDP S A) (η₀ : ℝ)
    (h : History S A t) : AugHistory S A t :=
  ⟨fun i ↦
      (( (h.pairs i).1,
        η₀ - ∑ j : Fin t, if j.1 < i.1 then M.reward (h.pairs j).1 (h.pairs j).2 else 0),
        (h.pairs i).2),
    (h.last, η₀ - ∑ j : Fin t, M.reward (h.pairs j).1 (h.pairs j).2)⟩

@[simp]
lemma ofHistory_last {S A : Type*} [Fintype S] [Fintype A] {t : ℕ} (M : FiniteMDP S A)
    (η₀ : ℝ) (h : History S A t) :
    (ofHistory M η₀ h).last =
      (h.last, η₀ - ∑ j : Fin t, M.reward (h.pairs j).1 (h.pairs j).2) := rfl

@[simp]
lemma ofHistory_nil {S A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A) (η₀ : ℝ)
    (s₀ : S) : ofHistory M η₀ (History.nil s₀) = nil s₀ η₀ := by
  refine AugHistory.ext (funext fun i ↦ Fin.elim0 i) ?_
  simp [ofHistory_last]

lemma ofHistory_snoc {S A : Type*} [Fintype S] [Fintype A] {t : ℕ} (M : FiniteMDP S A)
    (η₀ : ℝ) (h : History S A t) (a : A) (s' : S) :
    ofHistory M η₀ (h.snoc a s') =
      (ofHistory M η₀ h).snoc a s'
        ((ofHistory M η₀ h).last.2 - M.reward h.last a) := by
  refine AugHistory.ext (funext fun i ↦ ?_) ?_
  · refine Fin.lastCases ?_ ?_ i
    · simp only [ofHistory, snoc, Fin.snoc_last, History.snoc_pairs_last]
      congr 1; congr 1; congr 1
      rw [Fin.sum_univ_castSucc]
      have hlast : (if (Fin.last t : ℕ) < (Fin.last t : ℕ) then
          M.reward ((h.snoc a s').pairs (Fin.last t)).1
            ((h.snoc a s').pairs (Fin.last t)).2 else 0) = 0 := by
        simp
      have hcast : (∑ x : Fin t, if (x.castSucc : ℕ) < (Fin.last t : ℕ) then
            M.reward ((h.snoc a s').pairs x.castSucc).1 ((h.snoc a s').pairs x.castSucc).2
          else 0) = ∑ x : Fin t, M.reward (h.pairs x).1 (h.pairs x).2 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Fin.val_castSucc, Fin.val_last, x.isLt, ↓reduceIte, History.snoc_pairs_castSucc]
      rw [hcast, hlast, add_zero]
    · intro j
      simp only [ofHistory, snoc, Fin.snoc_castSucc, History.snoc_pairs_castSucc]
      congr 1; congr 1; congr 1
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ ((Fin.last t).1 < j.castSucc.1) := by
        simp only [Fin.val_last, Fin.val_castSucc]; omega
      have hcast : (∑ x : Fin t, if (x.castSucc : ℕ) < (j.castSucc : ℕ) then
            M.reward ((h.snoc a s').pairs x.castSucc).1 ((h.snoc a s').pairs x.castSucc).2
          else 0) =
          ∑ x : Fin t, if x.1 < j.1 then M.reward (h.pairs x).1 (h.pairs x).2 else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Fin.val_castSucc, History.snoc_pairs_castSucc]
      simp only [hlast, ↓reduceIte, add_zero, hcast]
  · simp only [ofHistory, snoc, History.snoc_last]
    congr 1
    rw [Fin.sum_univ_castSucc]
    simp only [History.snoc_pairs_castSucc, History.snoc_pairs_last]
    ring

@[simp]
lemma ofHistory_toHistory {S A : Type*} [Fintype S] [Fintype A] {t : ℕ} (M : FiniteMDP S A)
    (η₀ : ℝ) (h : History S A t) : (ofHistory M η₀ h).toHistory = h := by
  refine History.ext (funext fun i ↦ ?_) rfl
  simp [toHistory, ofHistory]

end AugHistory

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Randomized history-dependent policy $\tilde{u} \in \tilde{\mathcal{U}}^{\mathrm{RH}}$ for
the augmented MDP $\tilde{\mathcal{M}}_2$. -/
@[ext]
structure AugPolicy (M : FiniteMDP S A) where
  /-- Action distribution selected at epoch `t` given augmented history `h`. -/
  decide : (t : ℕ) → AugHistory S A t → PMF A
  mem_adm : ∀ t (h : AugHistory S A t) a, a ∈ (decide t h).support → a ∈ M.adm h.last.1

/-- Randomized Markov policy $\tilde{u} \in \tilde{\mathcal{U}}^{\mathrm{RM}}$ for
$\tilde{\mathcal{M}}_2$. -/
@[ext]
structure AugRMPolicy (M : FiniteMDP S A) where
  /-- Action distribution selected at epoch `t` in augmented state `(s, η)`. -/
  decide : ℕ → S → ℝ → PMF A
  mem_adm : ∀ t s η a, a ∈ (decide t s η).support → a ∈ M.adm s

/-- Deterministic Markov policy $\tilde{u} \in \tilde{\mathcal{U}}^{\mathrm{DM}}$ for
$\tilde{\mathcal{M}}_2$. -/
@[ext]
structure AugDMPolicy (M : FiniteMDP S A) where
  /-- Action selected at epoch `t` in augmented state `(s, η)`. -/
  decide : ℕ → S → ℝ → A
  mem_adm : ∀ t s η, decide t s η ∈ M.adm s

/-- Inclusion $\tilde{\mathcal{U}}^{\mathrm{RM}} \hookrightarrow
\tilde{\mathcal{U}}^{\mathrm{RH}}$. -/
def AugRMPolicy.toAugPolicy {M : FiniteMDP S A} (u : AugRMPolicy M) : AugPolicy M where
  decide t h := u.decide t h.last.1 h.last.2
  mem_adm t h := u.mem_adm t h.last.1 h.last.2

@[simp, grind =]
lemma AugRMPolicy.toAugPolicy_decide {M : FiniteMDP S A} (u : AugRMPolicy M)
    (t : ℕ) (h : AugHistory S A t) :
    u.toAugPolicy.decide t h = u.decide t h.last.1 h.last.2 := rfl

/-- Inclusion $\tilde{\mathcal{U}}^{\mathrm{DM}} \hookrightarrow
\tilde{\mathcal{U}}^{\mathrm{RM}}$. -/
noncomputable def AugDMPolicy.toAugRMPolicy {M : FiniteMDP S A} (u : AugDMPolicy M) :
    AugRMPolicy M where
  decide t s η := PMF.pure (u.decide t s η)
  mem_adm t s η a ha := by rw [PMF.mem_support_pure_iff] at ha; simpa [ha] using u.mem_adm t s η

@[simp, grind =]
lemma AugDMPolicy.toAugRMPolicy_decide {M : FiniteMDP S A} (u : AugDMPolicy M)
    (t : ℕ) (s : S) (η : ℝ) :
    u.toAugRMPolicy.decide t s η = PMF.pure (u.decide t s η) := rfl

/-- Inclusion $\tilde{\mathcal{U}}^{\mathrm{DM}} \hookrightarrow
\tilde{\mathcal{U}}^{\mathrm{RH}}$. -/
noncomputable def AugDMPolicy.toAugPolicy {M : FiniteMDP S A} (u : AugDMPolicy M) :
    AugPolicy M :=
  u.toAugRMPolicy.toAugPolicy

/-- Unfolding formula for `AugDMPolicy.toAugPolicy`. -/
lemma AugDMPolicy.toAugPolicy_def {M : FiniteMDP S A} (u : AugDMPolicy M) :
    u.toAugPolicy = u.toAugRMPolicy.toAugPolicy := rfl

@[simp]
lemma AugDMPolicy.toAugPolicy_decide {M : FiniteMDP S A} (u : AugDMPolicy M)
    (t : ℕ) (h : AugHistory S A t) :
    u.toAugPolicy.decide t h = PMF.pure (u.decide t h.last.1 h.last.2) := rfl

/-- Lift an original-MDP randomized history-dependent policy `u : RHPolicy M` to an augmented
policy in $\tilde{\mathcal{U}}^{\mathrm{RH}}$ ignoring the auxiliary state component. -/
def RHPolicy.toAugPolicy {M : FiniteMDP S A} (u : RHPolicy M) : AugPolicy M where
  decide t h := u.decide t h.toHistory
  mem_adm t h := u.mem_adm t h.toHistory

@[simp]
lemma RHPolicy.toAugPolicy_decide {M : FiniteMDP S A} (u : RHPolicy M)
    (t : ℕ) (h : AugHistory S A t) :
    u.toAugPolicy.decide t h = u.decide t h.toHistory := rfl

/-- Given an initial remaining goal `η₀ : ℝ`, any augmented policy `u : AugPolicy M` restricts to
a randomized history-dependent policy in $\mathcal{U}^{\mathrm{RH}}$ by tracking
$\lambda_t = \eta_0 - \sum_{\tau=0}^{t-1} r(s_\tau, a_\tau)$. -/
def AugPolicy.toRHPolicy {M : FiniteMDP S A} (u : AugPolicy M) (η₀ : ℝ) : RHPolicy M where
  decide t h := u.decide t (AugHistory.ofHistory M η₀ h)
  mem_adm t h := u.mem_adm t (AugHistory.ofHistory M η₀ h)

@[simp]
lemma AugPolicy.toRHPolicy_decide {M : FiniteMDP S A} (u : AugPolicy M) (η₀ : ℝ)
    (t : ℕ) (h : History S A t) :
    (u.toRHPolicy η₀).decide t h = u.decide t (AugHistory.ofHistory M η₀ h) := rfl

/-- Given an initial remaining goal `η₀ : ℝ`, any deterministic Markov policy
`u : AugDMPolicy M` induces a deterministic history-dependent policy in
$\mathcal{U}^{\mathrm{DH}}$ via
$u_t(s_0, a_0, \dots, s_t) := \tilde{u}_t(s_t, \eta_0 - \sum_{\tau=0}^{t-1} r(s_\tau, a_\tau))$.
-/
def augDMToDH {M : FiniteMDP S A} (u : AugDMPolicy M) (η₀ : ℝ) : DHPolicy M where
  decide t h := u.decide t h.last (η₀ - ∑ i : Fin t, M.reward (h.pairs i).1 (h.pairs i).2)
  mem_adm t h := u.mem_adm t h.last _

@[simp]
lemma augDMToDH_decide {M : FiniteMDP S A} (u : AugDMPolicy M) (η₀ : ℝ) (t : ℕ)
    (h : History S A t) :
    (augDMToDH u η₀).decide t h =
      u.decide t h.last (η₀ - ∑ i : Fin t, M.reward (h.pairs i).1 (h.pairs i).2) := rfl

/-- The randomized lift `(augDMToDH u η₀).toRHPolicy` coincides with `u.toAugPolicy.toRHPolicy η₀`.
-/
lemma augDMToDH_toRHPolicy_eq {M : FiniteMDP S A} (u : AugDMPolicy M) (η₀ : ℝ) :
    (augDMToDH u η₀).toRHPolicy = u.toAugPolicy.toRHPolicy η₀ := by
  ext t h a
  simp only [DHPolicy.toRHPolicy_decide, AugPolicy.toRHPolicy_decide,
    AugDMPolicy.toAugPolicy_decide, augDMToDH_decide, AugHistory.ofHistory_last]

/-- Given a state-dependent initial target function `η₀ : S → ℝ`, any augmented deterministic Markov
policy `u : AugDMPolicy M` induces a single deterministic history-dependent policy in
$\mathcal{U}^{\mathrm{DH}}$ across all initial states `s₀ = h.head`:
$u_t(s_0, a_0, \dots, s_t) := \tilde{u}_t(s_t, \eta_0(s_0) - \sum_{\tau=0}^{t-1}
r(s_\tau, a_\tau))$. -/
def augDMToDHByInit {M : FiniteMDP S A} (u : AugDMPolicy M) (η₀ : S → ℝ) : DHPolicy M where
  decide t h :=
    u.decide t h.last (η₀ h.head - ∑ i : Fin t, M.reward (h.pairs i).1 (h.pairs i).2)
  mem_adm t h := u.mem_adm t h.last _

@[simp]
lemma augDMToDHByInit_decide {M : FiniteMDP S A} (u : AugDMPolicy M) (η₀ : S → ℝ) (t : ℕ)
    (h : History S A t) :
    (augDMToDHByInit u η₀).decide t h =
      u.decide t h.last (η₀ h.head - ∑ i : Fin t, M.reward (h.pairs i).1 (h.pairs i).2) := rfl

/-- Finite-horizon augmented policy evaluation from epoch `t` and augmented history
`h : AugHistory S A t`: under the deterministic transition
$\lambda_{k+1} = \lambda_k - r(s_k, a_k)$ and terminal reward $\mathbf{1}\{0 \le \lambda_T\}$,
returns the expected total reward $V_t^{\tilde{u}}(h_t)$. -/
noncomputable def augPolicyValueFrom (M : FiniteMDP S A) (u : AugPolicy M) (T : ℕ)
    (t : ℕ) (h : AugHistory S A t) : ℝ :=
  if _ht : t < T then
    ∑ a ∈ M.adm h.last.1, (u.decide t h a).toReal *
      ∑ s' : S, M.trans h.last.1 a s' *
        augPolicyValueFrom M u T (t + 1) (h.snoc a s' (h.last.2 - M.reward h.last.1 a))
  else
    by classical exact if 0 ≤ h.last.2 then 1 else 0
termination_by T - t
decreasing_by omega

/-- Initial-epoch value $V_0^{\tilde{u}}(s_0, \lambda_0)$ of `u : AugPolicy M`. -/
noncomputable def augPolicyValue (M : FiniteMDP S A) (T : ℕ) (u : AugPolicy M)
    (s₀ : S) (η₀ : ℝ) : ℝ :=
  augPolicyValueFrom M u T 0 (AugHistory.nil s₀ η₀)

/-- Unfolding formula for `augPolicyValue`. -/
lemma augPolicyValue_def (M : FiniteMDP S A) (T : ℕ) (u : AugPolicy M) (s₀ : S) (η₀ : ℝ) :
    augPolicyValue M T u s₀ η₀ = augPolicyValueFrom M u T 0 (AugHistory.nil s₀ η₀) := rfl

/-- Step equation for `augPolicyValueFrom` when `t < T`. -/
lemma augPolicyValueFrom_lt (M : FiniteMDP S A) (u : AugPolicy M) (T : ℕ)
    {t : ℕ} (ht : t < T) (h : AugHistory S A t) :
    augPolicyValueFrom M u T t h =
      ∑ a ∈ M.adm h.last.1, (u.decide t h a).toReal *
        ∑ s' : S, M.trans h.last.1 a s' *
          augPolicyValueFrom M u T (t + 1) (h.snoc a s' (h.last.2 - M.reward h.last.1 a)) := by
  rw [augPolicyValueFrom, dite_eq_left ht]

/-- Terminal equation for `augPolicyValueFrom` when `T ≤ t`. -/
lemma augPolicyValueFrom_ge (M : FiniteMDP S A) (u : AugPolicy M) (T : ℕ)
    {t : ℕ} (ht : T ≤ t) (h : AugHistory S A t) :
    augPolicyValueFrom M u T t h =
      by classical exact if 0 ≤ h.last.2 then 1 else 0 := by
  rw [augPolicyValueFrom, dite_eq_right (Nat.not_lt.mpr ht)]

/-- Bellman policy-evaluation operator $\mathbb{L}^\varphi$ on
$v : \mathcal{S} \times \mathbb{R} \to \mathbb{R}$ for Markov decision rule $\varphi$. -/
noncomputable def augBellmanOp (M : FiniteMDP S A) (φ : S → ℝ → PMF A)
    (v : S → ℝ → ℝ) (s : S) (η : ℝ) : ℝ :=
  ∑ a ∈ M.adm s, (φ s η a).toReal * ∑ s' : S, M.trans s a s' * v s' (η - M.reward s a)

/-- Unfolding formula for `augBellmanOp`. -/
lemma augBellmanOp_def (M : FiniteMDP S A) (φ : S → ℝ → PMF A)
    (v : S → ℝ → ℝ) (s : S) (η : ℝ) :
    augBellmanOp M φ v s η =
      ∑ a ∈ M.adm s, (φ s η a).toReal * ∑ s' : S, M.trans s a s' * v s' (η - M.reward s a) :=
  rfl

/-- Bellman optimality operator $\mathbb{L}^*$ on
$v : \mathcal{S} \times \mathbb{R} \to \mathbb{R}$. -/
noncomputable def augBellmanOptOp (M : FiniteMDP S A) (v : S → ℝ → ℝ) (s : S) (η : ℝ) : ℝ :=
  (M.adm s).inf' (M.adm_nonempty s) fun a ↦ ∑ s' : S, M.trans s a s' * v s' (η - M.reward s a)

/-- Unfolding formula for `augBellmanOptOp`. -/
lemma augBellmanOptOp_def (M : FiniteMDP S A) (v : S → ℝ → ℝ) (s : S) (η : ℝ) :
    augBellmanOptOp M v s η =
      (M.adm s).inf' (M.adm_nonempty s) fun a ↦
        ∑ s' : S, M.trans s a s' * v s' (η - M.reward s a) := rfl

/-- Backward dynamic programming value function $V_t^{\tilde{u}}(s, \lambda)$ for
`u : AugRMPolicy M`. -/
noncomputable def augPolicyEvalDP (M : FiniteMDP S A) (u : AugRMPolicy M) (T : ℕ) :
    ℕ → S → ℝ → ℝ
  | t, s, η =>
    if _ht : t < T then
      augBellmanOp M (u.decide t) (augPolicyEvalDP M u T (t + 1)) s η
    else
      by classical exact if 0 ≤ η then 1 else 0
termination_by t => T - t
decreasing_by omega

/-- Recursion equation for `augPolicyEvalDP` when `t < T`. -/
lemma augPolicyEvalDP_lt (M : FiniteMDP S A) (u : AugRMPolicy M) (T : ℕ) {t : ℕ}
    (ht : t < T) (s : S) (η : ℝ) :
    augPolicyEvalDP M u T t s η =
      augBellmanOp M (u.decide t) (augPolicyEvalDP M u T (t + 1)) s η := by
  rw [augPolicyEvalDP, dite_eq_left ht]

/-- Terminal value of `augPolicyEvalDP` when `T ≤ t`. -/
lemma augPolicyEvalDP_ge (M : FiniteMDP S A) (u : AugRMPolicy M) (T : ℕ) {t : ℕ}
    (ht : T ≤ t) (s : S) (η : ℝ) :
    augPolicyEvalDP M u T t s η = by classical exact if 0 ≤ η then 1 else 0 := by
  rw [augPolicyEvalDP, dite_eq_right (Nat.not_lt.mpr ht)]

/-- Backward dynamic programming optimal value function $V_t^*(s, \lambda)$. -/
noncomputable def augOptDP (M : FiniteMDP S A) (T : ℕ) : ℕ → S → ℝ → ℝ
  | t, s, η =>
    if _ht : t < T then
      augBellmanOptOp M (augOptDP M T (t + 1)) s η
    else
      by classical exact if 0 ≤ η then 1 else 0
termination_by t => T - t
decreasing_by omega

/-- Recursion equation for `augOptDP` when `t < T`. -/
lemma augOptDP_lt (M : FiniteMDP S A) (T : ℕ) {t : ℕ} (ht : t < T) (s : S) (η : ℝ) :
    augOptDP M T t s η = augBellmanOptOp M (augOptDP M T (t + 1)) s η := by
  rw [augOptDP, dite_eq_left ht]

/-- Terminal value of `augOptDP` when `T ≤ t`. -/
lemma augOptDP_ge (M : FiniteMDP S A) (T : ℕ) {t : ℕ} (ht : T ≤ t) (s : S) (η : ℝ) :
    augOptDP M T t s η = by classical exact if 0 ≤ η then 1 else 0 := by
  rw [augOptDP, dite_eq_right (Nat.not_lt.mpr ht)]

/-- Optimal value $V_0^*(s_0, \lambda_0) := \inf_{\tilde{u} \in \tilde{\mathcal{U}}^{\mathrm{RH}}}
V_0^{\tilde{u}}(s_0, \lambda_0)$ of the augmented MDP $\tilde{\mathcal{M}}_2$. -/
noncomputable def augOptValue (M : FiniteMDP S A) (T : ℕ) (s₀ : S) (η₀ : ℝ) : ℝ :=
  sInf (Set.range fun u : AugPolicy M ↦ augPolicyValue M T u s₀ η₀)

/-- Unfolding formula for `augOptValue`. -/
lemma augOptValue_def (M : FiniteMDP S A) (T : ℕ) (s₀ : S) (η₀ : ℝ) :
    augOptValue M T s₀ η₀ = sInf (Set.range fun u : AugPolicy M ↦ augPolicyValue M T u s₀ η₀) :=
  rfl

/-- Deterministic Markov greedy policy $\tilde{u}^* \in \tilde{\mathcal{U}}^{\mathrm{DM}}$
attaining the minimum in $\mathbb{L}^* V_{t+1}^*(s_t, \lambda_t)$. -/
noncomputable def augGreedyRule (M : FiniteMDP S A) (T : ℕ) : AugDMPolicy M where
  decide t s η :=
    (Finset.exists_mem_eq_inf' (M.adm_nonempty s)
      (fun a ↦ ∑ s' : S, M.trans s a s' * augOptDP M T (t + 1) s' (η - M.reward s a))).choose
  mem_adm t s η :=
    (Finset.exists_mem_eq_inf' (M.adm_nonempty s)
      (fun a ↦ ∑ s' : S, M.trans s a s' * augOptDP M T (t + 1) s' (η - M.reward s a))).choose_spec.1

/-- `augGreedyRule M T` attains the infimum in `augBellmanOptOp`. -/
lemma augGreedyRule_spec (M : FiniteMDP S A) (T t : ℕ) (s : S) (η : ℝ) :
    ∑ s' : S, M.trans s ((augGreedyRule M T).decide t s η) s' *
        augOptDP M T (t + 1) s' (η - M.reward s ((augGreedyRule M T).decide t s η)) =
      augBellmanOptOp M (augOptDP M T (t + 1)) s η :=
  ((Finset.exists_mem_eq_inf' (M.adm_nonempty s)
    (fun a ↦ ∑ s' : S, M.trans s a s' *
      augOptDP M T (t + 1) s' (η - M.reward s a))).choose_spec.2).symm

/-- For any augmented randomized Markov policy $\tilde{u} \in \tilde{\mathcal{U}}^{\mathrm{RM}}$,
$V_t^{\tilde{u}}(h_t)$ depends only on `h.last = (s_t, λ_t)` and is computed by backward dynamic
programming via $\mathbb{L}^{\tilde{u}_t}$. -/
theorem augDP_eval (M : FiniteMDP S A) (u : AugRMPolicy M) (T t : ℕ)
    (h : AugHistory S A t) :
    augPolicyValueFrom M u.toAugPolicy T t h = augPolicyEvalDP M u T t h.last.1 h.last.2 := by
  have hdesc : ∀ k : ℕ, ∀ t ≤ T, T - t ≤ k →
      ∀ h' : AugHistory S A t,
        augPolicyValueFrom M u.toAugPolicy T t h' =
          augPolicyEvalDP M u T t h'.last.1 h'.last.2 := by
    intro k
    induction k with
    | zero =>
      intro t ht hk h'
      have heq : T ≤ t := by omega
      rw [augPolicyValueFrom_ge M u.toAugPolicy T heq, augPolicyEvalDP_ge M u T heq]
    | succ m ih =>
      intro t ht hk h'
      rcases lt_or_eq_of_le ht with hlt | rfl
      · rw [augPolicyValueFrom_lt M u.toAugPolicy T hlt, augPolicyEvalDP_lt M u T hlt,
          augBellmanOp_def]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        congr 1
        exact ih (t + 1) hlt (by omega) _
      · rw [augPolicyValueFrom_ge M u.toAugPolicy t le_rfl, augPolicyEvalDP_ge M u t le_rfl]
  by_cases ht : t ≤ T
  · exact hdesc (T - t) t ht le_rfl h
  · have hge : T ≤ t := Nat.le_of_not_le ht
    rw [augPolicyValueFrom_ge M u.toAugPolicy T hge, augPolicyEvalDP_ge M u T hge]

private lemma augPolicyValueFrom_ge_augOptDP (M : FiniteMDP S A) (u : AugPolicy M) (T t : ℕ)
    (h : AugHistory S A t) :
    augOptDP M T t h.last.1 h.last.2 ≤ augPolicyValueFrom M u T t h := by
  have hdesc : ∀ k : ℕ, ∀ t ≤ T, T - t ≤ k →
      ∀ h' : AugHistory S A t,
        augOptDP M T t h'.last.1 h'.last.2 ≤ augPolicyValueFrom M u T t h' := by
    intro k
    induction k with
    | zero =>
      intro t ht hk h'
      have heq : T ≤ t := by omega
      rw [augOptDP_ge M T heq, augPolicyValueFrom_ge M u T heq]
    | succ m ih =>
      intro t ht hk h'
      rcases lt_or_eq_of_le ht with hlt | rfl
      · rw [augOptDP_lt M T hlt, augPolicyValueFrom_lt M u T hlt]
        have h1 : augBellmanOptOp M (augOptDP M T (t + 1)) h'.last.1 h'.last.2 ≤
            ∑ a ∈ M.adm h'.last.1, (u.decide t h' a).toReal *
              ∑ s' : S, M.trans h'.last.1 a s' *
                augOptDP M T (t + 1) s' (h'.last.2 - M.reward h'.last.1 a) := by
          have hsum1 : ∑ a ∈ M.adm h'.last.1, (u.decide t h' a).toReal = 1 := by
            classical
            have hzero : ∀ a : A, a ∉ M.adm h'.last.1 → (u.decide t h' a).toReal = 0 :=
              fun a ha ↦ by
                have h0 : u.decide t h' a = 0 :=
                  (PMF.apply_eq_zero_iff _ _).mpr fun hs ↦ ha (u.mem_adm t h' a hs)
                simp [h0]
            rw [Finset.sum_subset (Finset.subset_univ (M.adm h'.last.1))
              (fun a _ ha ↦ hzero a ha)]
            have htot : (∑ a : A, u.decide t h' a) = 1 :=
              ((u.decide t h').hasSum_coe_one.unique (hasSum_fintype _)).symm
            have hreal : (∑ a : A, (u.decide t h' a).toReal) =
                (∑ a : A, u.decide t h' a).toReal := by
              rw [ENNReal.toReal_sum]
              intro a _; exact PMF.apply_ne_top (u.decide t h') a
            rw [hreal, htot, ENNReal.toReal_one]
          calc augBellmanOptOp M (augOptDP M T (t + 1)) h'.last.1 h'.last.2
              = ∑ a ∈ M.adm h'.last.1, (u.decide t h' a).toReal *
                  augBellmanOptOp M (augOptDP M T (t + 1)) h'.last.1 h'.last.2 := by
                rw [← Finset.sum_mul, hsum1, one_mul]
            _ ≤ _ := Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left
                (Finset.inf'_le (fun b ↦ ∑ s' : S, M.trans h'.last.1 b s' *
                  augOptDP M T (t + 1) s' (h'.last.2 - M.reward h'.last.1 b)) ha)
                ENNReal.toReal_nonneg
        refine h1.trans (Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left ?_
          ENNReal.toReal_nonneg)
        refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_
          (M.trans_nonneg h'.last.1 a ha s')
        exact ih (t + 1) hlt (by omega)
          (h'.snoc a s' (h'.last.2 - M.reward h'.last.1 a))
      · rw [augOptDP_ge M t le_rfl, augPolicyValueFrom_ge M u t le_rfl]
  by_cases ht : t ≤ T
  · exact hdesc (T - t) t ht le_rfl h
  · have hge : T ≤ t := Nat.le_of_not_le ht
    rw [augOptDP_ge M T hge, augPolicyValueFrom_ge M u T hge]

private lemma augPolicyEvalDP_augGreedyRule_eq_augOptDP (M : FiniteMDP S A) (T t : ℕ)
    (s : S) (η : ℝ) :
    augPolicyEvalDP M (augGreedyRule M T).toAugRMPolicy T t s η = augOptDP M T t s η := by
  classical
  have hdesc : ∀ k : ℕ, ∀ t ≤ T, T - t ≤ k → ∀ s η,
      augPolicyEvalDP M (augGreedyRule M T).toAugRMPolicy T t s η = augOptDP M T t s η := by
    intro k
    induction k with
    | zero =>
      intro t ht hk s η
      have hge : T ≤ t := by omega
      rw [augPolicyEvalDP_ge M _ T hge, augOptDP_ge M T hge]
    | succ m ih =>
      intro t ht hk s η
      rcases lt_or_eq_of_le ht with hlt | rfl
      · rw [augPolicyEvalDP_lt M _ T hlt, augOptDP_lt M T hlt, augBellmanOp_def]
        have hsingle : ∑ a ∈ M.adm s,
            (((augGreedyRule M T).toAugRMPolicy.decide t s η a).toReal *
              ∑ s' : S, M.trans s a s' *
                augPolicyEvalDP M (augGreedyRule M T).toAugRMPolicy T (t + 1) s'
                  (η - M.reward s a)) =
            ∑ s' : S, M.trans s ((augGreedyRule M T).decide t s η) s' *
              augPolicyEvalDP M (augGreedyRule M T).toAugRMPolicy T (t + 1) s'
                (η - M.reward s ((augGreedyRule M T).decide t s η)) := by
          rw [Finset.sum_eq_single ((augGreedyRule M T).decide t s η)]
          · simp [AugDMPolicy.toAugRMPolicy_decide]
          · intro a _ ha
            simp [AugDMPolicy.toAugRMPolicy_decide, PMF.pure_apply, ha]
          · intro hnot; exact False.elim (hnot ((augGreedyRule M T).mem_adm t s η))
        rw [hsingle]
        simp_rw [ih (t + 1) hlt (by omega)]
        exact augGreedyRule_spec M T t s η
      · rw [augPolicyEvalDP_ge M _ t le_rfl, augOptDP_ge M t le_rfl]
  by_cases ht : t ≤ T
  · exact hdesc (T - t) t ht le_rfl s η
  · have hge : T ≤ t := Nat.le_of_not_le ht
    rw [augPolicyEvalDP_ge M _ T hge, augOptDP_ge M T hge]

/-- Backward dynamic programming via `augOptDP M T` computes the augmented optimal value
$V_0^*(s_0, \lambda_0)$, and the deterministic Markov greedy policy `augGreedyRule M T` attains
$V_0^*(s_0, \lambda_0)$ for all $(s_0, \lambda_0) \in \mathcal{S} \times \mathbb{R}$. -/
theorem augDP_opt (M : FiniteMDP S A) (T : ℕ) (s₀ : S) (η₀ : ℝ) :
    augPolicyValue M T (augGreedyRule M T).toAugPolicy s₀ η₀ = augOptDP M T 0 s₀ η₀ ∧
      augOptValue M T s₀ η₀ = augOptDP M T 0 s₀ η₀ := by
  have hgreedy : augPolicyValue M T (augGreedyRule M T).toAugPolicy s₀ η₀ =
      augOptDP M T 0 s₀ η₀ := by
    rw [augPolicyValue_def, AugDMPolicy.toAugPolicy_def, augDP_eval]
    exact augPolicyEvalDP_augGreedyRule_eq_augOptDP M T 0 s₀ η₀
  have hopt : augOptValue M T s₀ η₀ = augOptDP M T 0 s₀ η₀ := by
    refine le_antisymm ?_ ?_
    · rw [← hgreedy]
      refine csInf_le ⟨augOptDP M T 0 s₀ η₀, ?_⟩ ⟨(augGreedyRule M T).toAugPolicy, rfl⟩
      rintro _ ⟨u, rfl⟩
      dsimp only
      rw [augPolicyValue_def]
      exact augPolicyValueFrom_ge_augOptDP M u T 0 (AugHistory.nil s₀ η₀)
    · refine le_csInf ⟨_, ⟨(augGreedyRule M T).toAugPolicy, rfl⟩⟩ ?_
      rintro _ ⟨u, rfl⟩
      dsimp only
      rw [augPolicyValue_def]
      exact augPolicyValueFrom_ge_augOptDP M u T 0 (AugHistory.nil s₀ η₀)
  exact ⟨hgreedy, hopt⟩

private lemma policyEvalFrom_toRHPolicy_eq_augPolicyValueFrom (M : FiniteMDP S A) (u : AugPolicy M)
    (T : ℕ) (η₀ : ℝ) :
    ∀ t ≤ T, ∀ h : History S A t,
      policyEvalFrom M (u.toRHPolicy η₀) T
        (fun x ↦ by classical exact if ∑ i : Fin T, M.reward (x i).1 (x i).2 ≤ η₀ then 1 else 0)
        t h =
      augPolicyValueFrom M u T t (AugHistory.ofHistory M η₀ h) := by
  classical
  have hdesc : ∀ k : ℕ, ∀ t ≤ T, T - t ≤ k → ∀ h : History S A t,
      policyEvalFrom M (u.toRHPolicy η₀) T
        (fun x ↦ if ∑ i : Fin T, M.reward (x i).1 (x i).2 ≤ η₀ then 1 else 0)
        t h =
      augPolicyValueFrom M u T t (AugHistory.ofHistory M η₀ h) := by
    intro k
    induction k with
    | zero =>
      intro t ht hk h
      have heq : t = T := by omega
      subst heq
      rw [policyEvalFrom_ge M (u.toRHPolicy η₀) t _ le_rfl,
        augPolicyValueFrom_ge M u t le_rfl]
      simp only [AugHistory.ofHistory_last, sub_nonneg]
    | succ m ih =>
      intro t ht hk h
      rcases lt_or_eq_of_le ht with hlt | heq
      · rw [policyEvalFrom_lt M (u.toRHPolicy η₀) T _ hlt,
          augPolicyValueFrom_lt M u T hlt]
        have hlast : (AugHistory.ofHistory M η₀ h).last.1 = h.last := rfl
        rw [hlast]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        congr 1
        have hsnoc := AugHistory.ofHistory_snoc M η₀ h a s'
        change _ = augPolicyValueFrom M u T (t + 1)
          ((AugHistory.ofHistory M η₀ h).snoc a s'
            ((AugHistory.ofHistory M η₀ h).last.2 - M.reward h.last a))
        rw [← hsnoc]
        exact ih (t + 1) hlt (by omega) (h.snoc a s')
      · subst heq
        rw [policyEvalFrom_ge M (u.toRHPolicy η₀) t _ le_rfl,
          augPolicyValueFrom_ge M u t le_rfl]
        simp only [AugHistory.ofHistory_last, sub_nonneg]
  exact fun t ht h ↦ hdesc (T - t) t ht le_rfl h

/-- Evaluating `u.toRHPolicy η₀` on `T`-horizon tail probabilities coincides with
`augPolicyValue M T u s₀ η₀`. -/
lemma horizonCdf_toRHPolicy_eq_augPolicyValue (M : FiniteMDP S A) (u : AugPolicy M)
    (T : ℕ) (s₀ : S) (η₀ : ℝ) :
    M.horizonCdf T (u.toRHPolicy η₀) s₀ η₀ = augPolicyValue M T u s₀ η₀ := by
  rw [FiniteMDP.horizonCdf_eq_policyEvalFrom, augPolicyValue_def]
  have h := policyEvalFrom_toRHPolicy_eq_augPolicyValueFrom M u T η₀ 0 (Nat.zero_le T)
    (History.nil s₀)
  simpa only [AugHistory.ofHistory_nil] using h

private lemma policyEvalFrom_eq_augPolicyValueFrom_lift (M : FiniteMDP S A) (u : RHPolicy M)
    (T : ℕ) (η₀ : ℝ) :
    ∀ t ≤ T, ∀ h : History S A t,
      policyEvalFrom M u T
        (fun x ↦ by classical exact if ∑ i : Fin T, M.reward (x i).1 (x i).2 ≤ η₀ then 1 else 0)
        t h =
      augPolicyValueFrom M u.toAugPolicy T t (AugHistory.ofHistory M η₀ h) := by
  classical
  have hdesc : ∀ k : ℕ, ∀ t ≤ T, T - t ≤ k → ∀ h : History S A t,
      policyEvalFrom M u T
        (fun x ↦ if ∑ i : Fin T, M.reward (x i).1 (x i).2 ≤ η₀ then 1 else 0)
        t h =
      augPolicyValueFrom M u.toAugPolicy T t (AugHistory.ofHistory M η₀ h) := by
    intro k
    induction k with
    | zero =>
      intro t ht hk h
      have heq : t = T := by omega
      subst heq
      rw [policyEvalFrom_ge M u t _ le_rfl, augPolicyValueFrom_ge M u.toAugPolicy t le_rfl]
      simp only [AugHistory.ofHistory_last, sub_nonneg]
    | succ m ih =>
      intro t ht hk h
      rcases lt_or_eq_of_le ht with hlt | heq
      · rw [policyEvalFrom_lt M u T _ hlt, augPolicyValueFrom_lt M u.toAugPolicy T hlt]
        have hlast : (AugHistory.ofHistory M η₀ h).last.1 = h.last := rfl
        rw [hlast]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hdec : u.decide t h a =
            u.toAugPolicy.decide t (AugHistory.ofHistory M η₀ h) a := by
          simp only [RHPolicy.toAugPolicy_decide, AugHistory.ofHistory_toHistory]
        rw [hdec]
        congr 1
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        congr 1
        have hsnoc := AugHistory.ofHistory_snoc M η₀ h a s'
        change _ = augPolicyValueFrom M u.toAugPolicy T (t + 1)
          ((AugHistory.ofHistory M η₀ h).snoc a s'
            ((AugHistory.ofHistory M η₀ h).last.2 - M.reward h.last a))
        rw [← hsnoc]
        exact ih (t + 1) hlt (by omega) (h.snoc a s')
      · subst heq
        rw [policyEvalFrom_ge M u t _ le_rfl, augPolicyValueFrom_ge M u.toAugPolicy t le_rfl]
        simp only [AugHistory.ofHistory_last, sub_nonneg]
  exact fun t ht h ↦ hdesc (T - t) t ht le_rfl h

/-- Lifting `u : RHPolicy M` to `u.toAugPolicy` preserves `T`-horizon tail probabilities at
target `η₀`. -/
lemma horizonCdf_eq_augPolicyValue_lift (M : FiniteMDP S A) (u : RHPolicy M)
    (T : ℕ) (s₀ : S) (η₀ : ℝ) :
    M.horizonCdf T u s₀ η₀ = augPolicyValue M T u.toAugPolicy s₀ η₀ := by
  rw [FiniteMDP.horizonCdf_eq_policyEvalFrom, augPolicyValue_def]
  have h := policyEvalFrom_eq_augPolicyValueFrom_lift M u T η₀ 0 (Nat.zero_le T) (History.nil s₀)
  simpa only [AugHistory.ofHistory_nil] using h

/-- Value equivalence between augmented deterministic Markov policies and induced deterministic
history-dependent policies: for any $\tilde{u} \in \tilde{\mathcal{U}}^{\mathrm{DM}}$ and
target level $\lambda_0 \in \mathbb{R}$, `augDMToDH u η₀` satisfies
$F^u(s_0, \lambda_0) = V_0^{\tilde{u}}(s_0, \lambda_0)$ for all $s_0 \in \mathcal{S}$. -/
theorem horizonCdf_augDMToDH_eq_augPolicyValue (M : FiniteMDP S A) (T : ℕ)
    (u : AugDMPolicy M) (s₀ : S) (η₀ : ℝ) :
    M.horizonCdf T (augDMToDH u η₀).toRHPolicy s₀ η₀ =
      augPolicyValue M T u.toAugPolicy s₀ η₀ := by
  rw [augDMToDH_toRHPolicy_eq, horizonCdf_toRHPolicy_eq_augPolicyValue]

private lemma policyEvalFrom_augDMToDHByInit_eq (M : FiniteMDP S A) (u : AugDMPolicy M)
    (η₀ : S → ℝ) (T : ℕ) (g : (Fin T → S × A) → ℝ) (s₀ : S) :
    ∀ t ≤ T, ∀ h : History S A t, h.head = s₀ →
      policyEvalFrom M (augDMToDHByInit u η₀).toRHPolicy T g t h =
        policyEvalFrom M (augDMToDH u (η₀ s₀)).toRHPolicy T g t h := by
  have hgen : ∀ k : ℕ, ∀ t ≤ T, T - t ≤ k → ∀ h : History S A t, h.head = s₀ →
      policyEvalFrom M (augDMToDHByInit u η₀).toRHPolicy T g t h =
        policyEvalFrom M (augDMToDH u (η₀ s₀)).toRHPolicy T g t h := by
    intro k
    induction k with
    | zero =>
      intro t ht hk h _
      have htT : t = T := by omega
      subst htT
      rw [policyEvalFrom_ge M _ t g le_rfl, policyEvalFrom_ge M _ t g le_rfl]
    | succ m ih =>
      intro t ht hk h hhead
      rcases lt_or_eq_of_le ht with hlt | htT
      · rw [policyEvalFrom_lt M _ T g hlt, policyEvalFrom_lt M _ T g hlt]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [DHPolicy.toRHPolicy_decide, DHPolicy.toRHPolicy_decide,
          augDMToDHByInit_decide, augDMToDH_decide, hhead]
        congr 1
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        congr 1
        exact ih (t + 1) hlt (by omega) (h.snoc a s') (by simp [hhead])
      · subst htT
        rw [policyEvalFrom_ge M _ t g le_rfl, policyEvalFrom_ge M _ t g le_rfl]
  exact fun t ht h hhead ↦ hgen (T - t) t ht le_rfl h hhead

/-- For each initial state `s₀ : S`, evaluating `augDMToDHByInit u η₀` from `s₀` agrees with
evaluating `augDMToDH u (η₀ s₀)` on `T`-horizon tail probabilities. -/
theorem horizonCdf_augDMToDHByInit_eq (M : FiniteMDP S A) (T : ℕ)
    (u : AugDMPolicy M) (η₀ : S → ℝ) (s₀ : S) (η : ℝ) :
    M.horizonCdf T (augDMToDHByInit u η₀).toRHPolicy s₀ η =
      M.horizonCdf T (augDMToDH u (η₀ s₀)).toRHPolicy s₀ η := by
  rw [FiniteMDP.horizonCdf_eq_policyEvalFrom, FiniteMDP.horizonCdf_eq_policyEvalFrom]
  exact policyEvalFrom_augDMToDHByInit_eq M u η₀ T _ s₀ 0 (Nat.zero_le T)
    (History.nil s₀) (History.head_nil s₀)

/-- For each initial state `s₀ : S`, `augDMToDHByInit u η₀` achieves the same finite-horizon VaR
as `augDMToDH u (η₀ s₀)`. -/
theorem horizonVaR_augDMToDHByInit_eq (M : FiniteMDP S A) (T : ℕ) (α : ℝ)
    (u : AugDMPolicy M) (η₀ : S → ℝ) (s₀ : S) :
    M.horizonVaR T α (augDMToDHByInit u η₀).toRHPolicy s₀ =
      M.horizonVaR T α (augDMToDH u (η₀ s₀)).toRHPolicy s₀ := by
  rw [FiniteMDP.horizonVaR_def, rvVaR_def, FiniteMDP.horizonVaR_def, rvVaR_def]
  have hset :
      {η : ℝ | α ≤ (trajProb M (augDMToDHByInit u η₀).toRHPolicy s₀).real
          {ω | accumReward M T ω ≤ η}} =
        {η : ℝ | α ≤ (trajProb M (augDMToDH u (η₀ s₀)).toRHPolicy s₀).real
          {ω | accumReward M T ω ≤ η}} := by
    ext η
    simp only [Set.mem_ofPred_eq, ← FiniteMDP.horizonCdf_def, horizonCdf_augDMToDHByInit_eq]
  rw [hset]

/-- The optimal value `augOptValue M T s₀ η₀` of the augmented MDP $\tilde{\mathcal{M}}_2$ is
attained by a deterministic Markov policy and equals the minimum over
$\tilde{\mathcal{U}}^{\mathrm{DM}}$. -/
theorem isLeast_augPolicyValue_DM (M : FiniteMDP S A) (T : ℕ) (s₀ : S) (η₀ : ℝ) :
    IsLeast (Set.range fun u : AugDMPolicy M ↦ augPolicyValue M T u.toAugPolicy s₀ η₀)
      (augOptValue M T s₀ η₀) := by
  refine ⟨⟨augGreedyRule M T, (augDP_opt M T s₀ η₀).1.trans (augDP_opt M T s₀ η₀).2.symm⟩, ?_⟩
  rintro _ ⟨u, rfl⟩
  dsimp only
  rw [(augDP_opt M T s₀ η₀).2, augPolicyValue_def]
  exact augPolicyValueFrom_ge_augOptDP M u.toAugPolicy T 0 (AugHistory.nil s₀ η₀)

/-- `augOptValue M T s₀ η₀` equals the infimum of $V_0^{\tilde{u}}(s_0, \lambda_0)$ over
deterministic Markov policies $\tilde{u} \in \tilde{\mathcal{U}}^{\mathrm{DM}}$. -/
theorem augOptValue_eq_sInf_DM (M : FiniteMDP S A) (T : ℕ) (s₀ : S) (η₀ : ℝ) :
    augOptValue M T s₀ η₀ =
      sInf (Set.range fun u : AugDMPolicy M ↦ augPolicyValue M T u.toAugPolicy s₀ η₀) :=
  (isLeast_augPolicyValue_DM M T s₀ η₀).csInf_eq.symm

/-- Every optimal deterministic Markov policy $\tilde{u}^* \in \tilde{\mathcal{U}}^{\mathrm{DM}}$
for $\tilde{\mathcal{M}}_2$ induces an optimal deterministic history-dependent policy
$u^* \in \mathcal{U}^{\mathrm{DH}}$ for $\hat{\mathcal{M}}_2(\lambda_0)$, and
$F^*(s_0, \lambda_0) = V_0^*(s_0, \lambda_0)$ for all
$(s_0, \lambda_0) \in \mathcal{S} \times \mathbb{R}$. -/
theorem horizonProbMin_eq_augOptValue_and_attained (M : FiniteMDP S A) (T : ℕ)
    (s₀ : S) (η₀ : ℝ) :
    M.horizonProbMinOpt T s₀ η₀ = augOptValue M T s₀ η₀ ∧
      ∀ uTilde : AugDMPolicy M,
        (∀ s η, augPolicyValue M T uTilde.toAugPolicy s η = augOptValue M T s η) →
        M.horizonCdf T (augDMToDH uTilde η₀).toRHPolicy s₀ η₀ = M.horizonProbMinOpt T s₀ η₀ := by
  have hle1 : M.horizonProbMinOpt T s₀ η₀ ≤ augOptValue M T s₀ η₀ := by
    refine le_csInf ⟨augPolicyValue M T (augGreedyRule M T).toAugPolicy s₀ η₀, _, rfl⟩ ?_
    rintro _ ⟨u, rfl⟩
    dsimp only
    rw [← horizonCdf_toRHPolicy_eq_augPolicyValue]
    exact M.horizonProbMinOpt_le T s₀ η₀ (u.toRHPolicy η₀)
  have hle2 : augOptValue M T s₀ η₀ ≤ M.horizonProbMinOpt T s₀ η₀ := by
    refine le_csInf ⟨M.horizonCdf T (Classical.arbitrary (RHPolicy M)) s₀ η₀, _, rfl⟩ ?_
    rintro _ ⟨u, rfl⟩
    dsimp only
    rw [horizonCdf_eq_augPolicyValue_lift]
    exact csInf_le ⟨0, by
      rintro _ ⟨v, rfl⟩
      dsimp only
      rw [← horizonCdf_toRHPolicy_eq_augPolicyValue]
      exact M.horizonCdf_nonneg T _ s₀ η₀⟩ ⟨u.toAugPolicy, rfl⟩
  have heq : M.horizonProbMinOpt T s₀ η₀ = augOptValue M T s₀ η₀ := le_antisymm hle1 hle2
  refine ⟨heq, fun uTilde huTilde ↦ ?_⟩
  rw [horizonCdf_augDMToDH_eq_augPolicyValue, huTilde s₀ η₀, heq]

/-- Canonical deterministic history-dependent policy attaining $F^*(s_0, \lambda_0)$ for
$\hat{\mathcal{M}}_2(\lambda_0)$ via `augGreedyRule M T`. -/
theorem horizonProbMin_attained_by_DH (M : FiniteMDP S A) (T : ℕ) (s₀ : S) (η₀ : ℝ) :
    ∃ uStar : DHPolicy M,
      M.horizonCdf T uStar.toRHPolicy s₀ η₀ = M.horizonProbMinOpt T s₀ η₀ ∧
      ∀ u : RHPolicy M,
        M.horizonCdf T uStar.toRHPolicy s₀ η₀ ≤ M.horizonCdf T u s₀ η₀ := by
  let uStar := augDMToDH (augGreedyRule M T) η₀
  have heq : M.horizonCdf T uStar.toRHPolicy s₀ η₀ = M.horizonProbMinOpt T s₀ η₀ :=
    (horizonProbMin_eq_augOptValue_and_attained M T s₀ η₀).2 (augGreedyRule M T)
      (fun s η ↦ (augDP_opt M T s η).1.trans (augDP_opt M T s η).2.symm)
  exact ⟨uStar, heq, fun u ↦ heq.le.trans (M.horizonProbMinOpt_le T s₀ η₀ u)⟩

/-- Note on policy evaluation over `Fin T`: on a finite horizon `T`, `M.horizonCdf T u s₀ η₀`
depends on a `DHPolicy M` only through its decisions at epochs `t < T`. -/
abbrev FiniteDHPolicy (M : FiniteMDP S A) (T : ℕ) : Type _ :=
  (t : Fin T) → (h : History S A t.1) → M.adm h.last

/-- Finite-type instance for `History S A t` when `S` and `A` are `Fintype`. -/
noncomputable instance instFintypeHistory (t : ℕ) : Fintype (History S A t) := by
  classical
  exact Fintype.ofEquiv ((Fin t → S × A) × S)
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun h ↦ (h.pairs, h.last), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finite-type instance for truncated deterministic history-dependent decision tables
`FiniteDHPolicy M T`. -/
noncomputable instance instFintypeFiniteDHPolicy (M : FiniteMDP S A) (T : ℕ) :
    Fintype (FiniteDHPolicy M T) := by
  classical
  exact Pi.instFintype

end AugmentedMDP

section FiniteHorizonMainTheorems

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Truncated deterministic history-dependent policy agreement on `[0, T)`: if `u₁, u₂ :
DHPolicy M` agree for all `t < T`, they induce identical `T`-horizon tail probabilities. -/
lemma horizonCdf_congr_lt (M : FiniteMDP S A) (T : ℕ) {u₁ u₂ : DHPolicy M}
    (heq : ∀ t < T, ∀ h : History S A t, u₁.decide t h = u₂.decide t h)
    (s₀ : S) (η : ℝ) :
    M.horizonCdf T u₁.toRHPolicy s₀ η = M.horizonCdf T u₂.toRHPolicy s₀ η := by
  rw [FiniteMDP.horizonCdf_eq_policyEvalFrom, FiniteMDP.horizonCdf_eq_policyEvalFrom]
  have hgen : ∀ k : ℕ, ∀ t ≤ T, T - t ≤ k → ∀ h : History S A t,
      policyEvalFrom M u₁.toRHPolicy T
        (fun x ↦ by classical exact if ∑ i : Fin T, M.reward (x i).1 (x i).2 ≤ η then 1 else 0)
        t h =
      policyEvalFrom M u₂.toRHPolicy T
        (fun x ↦ by classical exact if ∑ i : Fin T, M.reward (x i).1 (x i).2 ≤ η then 1 else 0)
        t h := by
    intro k
    induction k with
    | zero =>
      intro t ht hk h
      have htT : t = T := by omega
      subst htT
      rw [policyEvalFrom_ge M u₁.toRHPolicy t _ le_rfl,
        policyEvalFrom_ge M u₂.toRHPolicy t _ le_rfl]
    | succ m ih =>
      intro t ht hk h
      rcases lt_or_eq_of_le ht with hlt | htT
      · rw [policyEvalFrom_lt M u₁.toRHPolicy T _ hlt,
          policyEvalFrom_lt M u₂.toRHPolicy T _ hlt]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [DHPolicy.toRHPolicy_decide, DHPolicy.toRHPolicy_decide, heq t hlt h]
        congr 1
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        congr 1
        exact ih (t + 1) hlt (by omega) (h.snoc a s')
      · subst htT
        rw [policyEvalFrom_ge M u₁.toRHPolicy t _ le_rfl,
          policyEvalFrom_ge M u₂.toRHPolicy t _ le_rfl]
  exact hgen T 0 (Nat.zero_le T) le_rfl (History.nil s₀)

/-- Truncated deterministic history-dependent policy agreement on `[0, T)`: if `u₁, u₂ :
DHPolicy M` agree for all `t < T`, they induce identical `T`-horizon VaRs at any `α ∈ (0, 1]`. -/
lemma horizonVaR_congr_lt (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) {u₁ u₂ : DHPolicy M}
    (heq : ∀ t < T, ∀ h : History S A t, u₁.decide t h = u₂.decide t h)
    (s₀ : S) :
    M.horizonVaR T α u₁.toRHPolicy s₀ = M.horizonVaR T α u₂.toRHPolicy s₀ := by
  classical
  rw [M.horizonVaR_eq_min' T hα u₁.toRHPolicy s₀,
    M.horizonVaR_eq_min' T hα u₂.toRHPolicy s₀]
  have hfilt : (horizonRewardSupport M T).filter (fun η ↦ α ≤ M.horizonCdf T u₁.toRHPolicy s₀ η) =
      (horizonRewardSupport M T).filter (fun η ↦ α ≤ M.horizonCdf T u₂.toRHPolicy s₀ η) := by
    ext η
    simp [horizonCdf_congr_lt M T heq s₀ η]
  congr 1

/-- Project a `DHPolicy M` to its finite `[0, T)` decision table `FiniteDHPolicy M T`. -/
private def dhToFiniteDH {M : FiniteMDP S A} {T : ℕ} (u : DHPolicy M) : FiniteDHPolicy M T :=
  fun t h ↦ ⟨u.decide t.1 h, u.mem_adm t.1 h⟩

/-- Nonemptiness witness for the threshold filter defining `horizonLamStar M T hα s₀`. -/
lemma horizonVaRMax_equiv_exists_mem {M : FiniteMDP S A} (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (s₀ : S) [DecidablePred fun η ↦ α ≤ augOptValue M T s₀ η] :
    ((horizonRewardSupport M T).filter fun η ↦ α ≤ augOptValue M T s₀ η).Nonempty := by
  have : Nonempty S := ⟨s₀⟩
  let Λ₀ := horizonRewardSupport M T
  let maxR := Λ₀.max' (horizonRewardSupport_nonempty M T)
  refine ⟨maxR, Finset.mem_filter.mpr ⟨Λ₀.max'_mem (horizonRewardSupport_nonempty M T), ?_⟩⟩
  obtain ⟨uStar, heq, _⟩ := horizonProbMin_attained_by_DH M T s₀ maxR
  rw [← (horizonProbMin_eq_augOptValue_and_attained M T s₀ maxR).1, ← heq]
  have hle : M.horizonVaR T α uStar.toRHPolicy s₀ ≤ maxR :=
    Λ₀.le_max' _ (M.horizonVaR_mem_horizonRewardSupport T hα uStar.toRHPolicy s₀)
  exact (M.horizonVaR_le_iff T hα uStar.toRHPolicy s₀ maxR).mp hle

/-- Canonical threshold $\lambda^* = \min\{\lambda_0 \in \Lambda_0 : V_0^*(s_0, \lambda_0) \ge
\alpha\}$ for $\mathcal{M}_2$ at initial state `s₀`. -/
noncomputable def horizonLamStar (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (s₀ : S) : ℝ := by
  classical
  exact ((horizonRewardSupport M T).filter fun η ↦ α ≤ augOptValue M T s₀ η).min'
    (horizonVaRMax_equiv_exists_mem T hα s₀)

/-- Unfolding formula for `horizonLamStar`. -/
lemma horizonLamStar_def (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (s₀ : S) :
    horizonLamStar M T hα s₀ = by
      classical
      exact ((horizonRewardSupport M T).filter fun η ↦ α ≤ augOptValue M T s₀ η).min'
        (horizonVaRMax_equiv_exists_mem T hα s₀) := rfl

/-- Reformulation of `horizonLamStar M T hα s₀` in terms of the minimum over deterministic
Markov policies `AugDMPolicy M`. -/
lemma horizonLamStar_eq_min'_DM (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (s₀ : S)
    [DecidablePred fun η ↦ α ≤
      sInf (Set.range fun u : AugDMPolicy M ↦ augPolicyValue M T u.toAugPolicy s₀ η)] :
    horizonLamStar M T hα s₀ =
      ((horizonRewardSupport M T).filter fun η ↦
        α ≤ sInf (Set.range fun u : AugDMPolicy M ↦ augPolicyValue M T u.toAugPolicy s₀ η)).min'
        (by
          simpa [← augOptValue_eq_sInf_DM] using
            horizonVaRMax_equiv_exists_mem (M := M) T hα s₀) := by
  classical
  rw [horizonLamStar_def]
  congr 1
  ext η
  simp [augOptValue_eq_sInf_DM]

/-- Pointwise optimization equivalence at fixed initial state `s₀`:
$\mathrm{VaR}^*(s_0) = \mathrm{horizonLamStar}$, and any optimal deterministic Markov policy
$\tilde{u}^*$ of $\tilde{\mathcal{M}}_2$ induces a policy `augDMToDH uTilde (leftPred Λ₀ lamStar)`
optimal for $\mathcal{M}_2$ at initial state `s₀`. -/
theorem horizonVaRMax_equiv_at (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (s₀ : S) :
    let Λ₀ := horizonRewardSupport M T
    let lamStar := horizonLamStar M T hα s₀
    M.horizonOptimalVaR T α s₀ = lamStar ∧
      ∀ uTilde : AugDMPolicy M,
        (∀ s η, augPolicyValue M T uTilde.toAugPolicy s η = augOptValue M T s η) →
        M.horizonVaR T α (augDMToDH uTilde (leftPred Λ₀ lamStar)).toRHPolicy s₀ =
          M.horizonOptimalVaR T α s₀ := by
  classical
  have : Nonempty S := ⟨s₀⟩
  dsimp only
  let Λ₀ := horizonRewardSupport M T
  have hΛ_ne := horizonVaRMax_equiv_exists_mem (M := M) T hα s₀
  let lamStar := horizonLamStar M T hα s₀
  have hlamStar_def :
      lamStar = (Λ₀.filter fun η ↦ α ≤ augOptValue M T s₀ η).min' hΛ_ne := by
    dsimp only [lamStar, Λ₀]
    rw [horizonLamStar_def]
  have hlamStar_mem : lamStar ∈ Λ₀ := by
    rw [hlamStar_def]; exact (Finset.mem_filter.mp (Finset.min'_mem _ hΛ_ne)).1
  have hlamStar_prob : α ≤ augOptValue M T s₀ lamStar := by
    rw [hlamStar_def]; exact (Finset.mem_filter.mp (Finset.min'_mem _ hΛ_ne)).2
  have hle_all : ∀ u : RHPolicy M, M.horizonVaR T α u s₀ ≤ lamStar := fun u ↦ by
    have hFu : α ≤ M.horizonCdf T u s₀ lamStar :=
      hlamStar_prob.trans ((horizonProbMin_eq_augOptValue_and_attained M T s₀ lamStar).1 ▸
        M.horizonProbMinOpt_le T s₀ lamStar u)
    exact (M.horizonVaR_le_iff T hα u s₀ lamStar).mpr hFu
  have hopt_le : M.horizonOptimalVaR T α s₀ ≤ lamStar := by
    refine csSup_le ⟨M.horizonVaR T α (Classical.arbitrary (RHPolicy M)) s₀, _, rfl⟩ ?_
    rintro _ ⟨u, rfl⟩
    dsimp only
    exact hle_all u
  have hDH_opt : ∀ uTilde : AugDMPolicy M,
      (∀ s η, augPolicyValue M T uTilde.toAugPolicy s η = augOptValue M T s η) →
      lamStar ≤ M.horizonVaR T α (augDMToDH uTilde (leftPred Λ₀ lamStar)).toRHPolicy s₀ := by
    intro uTilde huTilde
    let uStar := augDMToDH uTilde (leftPred Λ₀ lamStar)
    by_cases hmin : lamStar = Λ₀.min' (horizonRewardSupport_nonempty M T)
    · have hle := Λ₀.min'_le _ (M.horizonVaR_mem_horizonRewardSupport T hα uStar.toRHPolicy s₀)
      exact hmin.le.trans hle
    · have hmin_lt : Λ₀.min' (horizonRewardSupport_nonempty M T) < lamStar :=
        lt_of_le_of_ne (Λ₀.min'_le _ hlamStar_mem) (Ne.symm hmin)
      have hpred_mem : leftPred Λ₀ lamStar ∈ Λ₀ :=
        mem_leftPred_of_min'_lt Λ₀ lamStar (horizonRewardSupport_nonempty M T) hmin_lt
      have hpred_lt : leftPred Λ₀ lamStar < lamStar := leftPred_lt Λ₀ lamStar
      have hlt_alpha : M.horizonCdf T uStar.toRHPolicy s₀ (leftPred Λ₀ lamStar) < α := by
        have h1 : M.horizonCdf T uStar.toRHPolicy s₀ (leftPred Λ₀ lamStar) =
            M.horizonProbMinOpt T s₀ (leftPred Λ₀ lamStar) :=
          (horizonProbMin_eq_augOptValue_and_attained M T s₀ (leftPred Λ₀ lamStar)).2
            uTilde huTilde
        have h2 : M.horizonProbMinOpt T s₀ (leftPred Λ₀ lamStar) =
            augOptValue M T s₀ (leftPred Λ₀ lamStar) :=
          (horizonProbMin_eq_augOptValue_and_attained M T s₀ (leftPred Λ₀ lamStar)).1
        rw [h1, h2]
        by_contra hge
        rw [not_lt] at hge
        have hle := Finset.min'_le (Λ₀.filter fun η ↦ α ≤ augOptValue M T s₀ η)
          (leftPred Λ₀ lamStar) (Finset.mem_filter.mpr ⟨hpred_mem, hge⟩)
        exact absurd (hlamStar_def.le.trans hle) hpred_lt.not_ge
      have hlt_var : leftPred Λ₀ lamStar < M.horizonVaR T α uStar.toRHPolicy s₀ :=
        (M.lt_horizonVaR_iff T hα uStar.toRHPolicy s₀ _).mpr hlt_alpha
      have hmem_u : M.horizonVaR T α uStar.toRHPolicy s₀ ∈ Λ₀ :=
        M.horizonVaR_mem_horizonRewardSupport T hα uStar.toRHPolicy s₀
      exact (leftPred_lt_iff_of_mem hmem_u).mp hlt_var
  have hgreedy_spec : ∀ s η,
      augPolicyValue M T (augGreedyRule M T).toAugPolicy s η = augOptValue M T s η :=
    fun s η ↦ (augDP_opt M T s η).1.trans (augDP_opt M T s η).2.symm
  have hle_opt : lamStar ≤ M.horizonOptimalVaR T α s₀ :=
    (hDH_opt (augGreedyRule M T) hgreedy_spec).trans
      (M.horizonVaR_le_horizonOptimalVaR T hα _ s₀)
  have hEq : M.horizonOptimalVaR T α s₀ = lamStar := le_antisymm hopt_le hle_opt
  refine ⟨hEq, fun uTilde huTilde ↦ ?_⟩
  rw [hEq]
  exact le_antisymm (hle_all _) (hDH_opt uTilde huTilde)

/-- Optimization equivalence between the finite-horizon VaR maximization MDP $\mathcal{M}_2$ and
the finite-horizon augmented MDP $\tilde{\mathcal{M}}_2$:
- $\mathrm{VaR}^*(s_0) = \min\{\lambda_0 \in \Lambda_0 : \min_{\tilde{u} \in
  \tilde{\mathcal{U}}^{\mathrm{DM}}} V_0^{\tilde{u}}(s_0, \lambda_0) \ge \alpha\}$ for all
  $s_0 \in \mathcal{S}$;
- if $\tilde{u}^* \in \tilde{\mathcal{U}}^{\mathrm{DM}}$ is optimal for
  $\tilde{\mathcal{M}}_2$, then $u^* := \mathrm{augDMToDHByInit}(\tilde{u}^*,
  s_0 \mapsto \mathrm{VaR}^*_-(s_0, \Lambda_0)) \in \mathcal{U}^{\mathrm{DH}}$ is globally
  optimal for $\mathcal{M}_2$ across every initial state $s_0 \in \mathcal{S}$. -/
theorem horizonVaRMax_equiv (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    let Λ₀ := horizonRewardSupport M T
    (∀ s₀ : S, M.horizonOptimalVaR T α s₀ = horizonLamStar M T hα s₀) ∧
      ∀ uTilde : AugDMPolicy M,
        (∀ s η, augPolicyValue M T uTilde.toAugPolicy s η = augOptValue M T s η) →
        let uStar := augDMToDHByInit uTilde fun s₀ ↦
          leftPred Λ₀ (M.horizonOptimalVaR T α s₀)
        ∀ s₀ : S, M.horizonVaR T α uStar.toRHPolicy s₀ = M.horizonOptimalVaR T α s₀ := by
  dsimp only
  refine ⟨fun s₀ ↦ (horizonVaRMax_equiv_at M T hα s₀).1, fun uTilde huTilde s₀ ↦ ?_⟩
  have hEq := (horizonVaRMax_equiv_at M T hα s₀).1
  have hPt := (horizonVaRMax_equiv_at M T hα s₀).2 uTilde huTilde
  rw [← hEq] at hPt
  rw [horizonVaR_augDMToDHByInit_eq]
  exact hPt

/-- Existence of a deterministic history-dependent optimal policy at initial state `s₀` for
$\mathcal{M}_2$. -/
theorem exists_dhPolicy_horizonVaR_eq_horizonOptimalVaR (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (s₀ : S) :
    ∃ uStar : DHPolicy M,
      M.horizonVaR T α uStar.toRHPolicy s₀ = M.horizonOptimalVaR T α s₀ := by
  have hThm := horizonVaRMax_equiv_at M T hα s₀
  dsimp only at hThm
  refine ⟨augDMToDH (augGreedyRule M T)
    (leftPred (horizonRewardSupport M T) (horizonLamStar M T hα s₀)), ?_⟩
  exact hThm.2 (augGreedyRule M T) fun s η ↦
    (augDP_opt M T s η).1.trans (augDP_opt M T s η).2.symm

/-- Global existence of a single deterministic history-dependent optimal policy attaining
`M.horizonOptimalVaR T α s₀` simultaneously for all initial states `s₀ : S` ($\mathcal{M}_2$). -/
theorem exists_dhPolicy_horizonVaR_eq_horizonOptimalVaR_forall (M : FiniteMDP S A) (T : ℕ)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ uStar : DHPolicy M,
      ∀ s₀ : S, M.horizonVaR T α uStar.toRHPolicy s₀ = M.horizonOptimalVaR T α s₀ := by
  have hThm := horizonVaRMax_equiv M T hα
  dsimp only at hThm
  refine ⟨augDMToDHByInit (augGreedyRule M T) fun s₀ ↦
      leftPred (horizonRewardSupport M T) (M.horizonOptimalVaR T α s₀), ?_⟩
  exact hThm.2 (augGreedyRule M T) fun s η ↦
    (augDP_opt M T s η).1.trans (augDP_opt M T s η).2.symm

/-- Pointwise policy improvement rule for finite-horizon VaR maximization: if
$F^{u'}(s_0, \mathrm{VaR}^u(s_0)) < \alpha$ at initial state `s₀`, then
$\mathrm{VaR}^{u'}(s_0) > \mathrm{VaR}^u(s_0)$. -/
theorem horizonVaRMax_policyImprove (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u u' : DHPolicy M) (s₀ : S)
    (himp : M.horizonCdf T u'.toRHPolicy s₀ (M.horizonVaR T α u.toRHPolicy s₀) < α) :
    M.horizonVaR T α u.toRHPolicy s₀ < M.horizonVaR T α u'.toRHPolicy s₀ :=
  (M.lt_horizonVaR_iff T hα u'.toRHPolicy s₀ (M.horizonVaR T α u.toRHPolicy s₀)).mpr himp

/-- Global policy improvement rule for finite-horizon VaR maximization: if
$F^{u'}(s_0, \mathrm{VaR}^u(s_0)) < \alpha$ for every initial state $s_0 \in \mathcal{S}$, then
$\mathrm{VaR}^{u'}(s_0) > \mathrm{VaR}^u(s_0)$ for all $s_0 \in \mathcal{S}$. -/
theorem horizonVaRMax_policyImprove_forall (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u u' : DHPolicy M)
    (himp : ∀ s₀ : S, M.horizonCdf T u'.toRHPolicy s₀ (M.horizonVaR T α u.toRHPolicy s₀) < α) :
    ∀ s₀ : S, M.horizonVaR T α u.toRHPolicy s₀ < M.horizonVaR T α u'.toRHPolicy s₀ :=
  fun s₀ ↦ horizonVaRMax_policyImprove M T hα u u' s₀ (himp s₀)

/-- Pointwise optimality condition at initial state `s₀`: $u^*$ attains
`M.horizonOptimalVaR T α s₀` iff $F^*(s_0, \mathrm{VaR}^{u^*}(s_0)) \ge \alpha$. -/
theorem horizonVaRMax_opt_iff_at (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (uStar : DHPolicy M) (s₀ : S) :
    M.horizonVaR T α uStar.toRHPolicy s₀ = M.horizonOptimalVaR T α s₀ ↔
      α ≤ M.horizonProbMinOpt T s₀ (M.horizonVaR T α uStar.toRHPolicy s₀) := by
  constructor
  · intro hopt
    obtain ⟨uMin, huMin_eq, _⟩ :=
      horizonProbMin_attained_by_DH M T s₀ (M.horizonVaR T α uStar.toRHPolicy s₀)
    rw [← huMin_eq]
    by_contra hlt
    rw [not_le] at hlt
    have himp := horizonVaRMax_policyImprove M T hα uStar uMin s₀ hlt
    have hle := M.horizonVaR_le_horizonOptimalVaR T hα uMin.toRHPolicy s₀
    linarith
  · intro hge
    refine le_antisymm (M.horizonVaR_le_horizonOptimalVaR T hα uStar.toRHPolicy s₀) ?_
    obtain ⟨uOpt, huOpt⟩ := exists_dhPolicy_horizonVaR_eq_horizonOptimalVaR M T hα s₀
    rw [← huOpt]
    have hFuOpt :
        α ≤ M.horizonCdf T uOpt.toRHPolicy s₀ (M.horizonVaR T α uStar.toRHPolicy s₀) :=
      hge.trans (M.horizonProbMinOpt_le T s₀ _ uOpt.toRHPolicy)
    by_contra hlt
    rw [not_le] at hlt
    have hlt' := (M.lt_horizonVaR_iff T hα uOpt.toRHPolicy s₀
      (M.horizonVaR T α uStar.toRHPolicy s₀)).mp hlt
    exact hlt'.not_ge hFuOpt

/-- Necessary and sufficient global optimality condition for $\mathcal{M}_2$: a policy
$u^* \in \mathcal{U}^{\mathrm{DH}}$ is optimal for $\mathcal{M}_2$ at every initial state
$s_0 \in \mathcal{S}$ if and only if $F^*(s_0, \mathrm{VaR}^{u^*}(s_0)) \ge \alpha$ for all
$s_0 \in \mathcal{S}$. -/
theorem horizonVaRMax_opt_iff (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (uStar : DHPolicy M) :
    (∀ s₀ : S, M.horizonVaR T α uStar.toRHPolicy s₀ = M.horizonOptimalVaR T α s₀) ↔
      ∀ s₀ : S, α ≤ M.horizonProbMinOpt T s₀ (M.horizonVaR T α uStar.toRHPolicy s₀) :=
  forall_congr' fun s₀ ↦ horizonVaRMax_opt_iff_at M T hα uStar s₀

/-! ### Policy Iteration and Finite-Step Convergence -/

/-- One policy-improvement step for finite-horizon VaR maximization at initial state `s₀`: sets
$\lambda_0^{(k)} = \mathrm{VaR}^u(s_0)$, solves the augmented MDP $\tilde{\mathcal{M}}_2$
via backward dynamic programming `augGreedyRule M T`, induces
$u' = \mathrm{augDMToDH}(\tilde{u}^*, \lambda_0^{(k)})$, and updates to $u'$ if
$F^*(s_0, \lambda_0^{(k)}) < \alpha$ (or keeps `u` otherwise). -/
noncomputable def horizonVaRMaxPiStep (M : FiniteMDP S A) (T : ℕ) (α : ℝ) (s₀ : S)
    (u : DHPolicy M) : DHPolicy M := by
  classical
  let q := M.horizonVaR T α u.toRHPolicy s₀
  let u' := augDMToDH (augGreedyRule M T) q
  exact if augOptDP M T 0 s₀ q < α then u' else u

/-- Unfolding formula for `horizonVaRMaxPiStep`. -/
lemma horizonVaRMaxPiStep_def (M : FiniteMDP S A) (T : ℕ) (α : ℝ) (s₀ : S)
    (u : DHPolicy M) :
    horizonVaRMaxPiStep M T α s₀ u = by
      classical
      let q := M.horizonVaR T α u.toRHPolicy s₀
      let u' := augDMToDH (augGreedyRule M T) q
      exact if augOptDP M T 0 s₀ q < α then u' else u := rfl

/-- Sequence of policies generated by finite-horizon VaR policy iteration starting from `u₀`. -/
noncomputable def horizonVaRMaxPiTrace (M : FiniteMDP S A) (T : ℕ) (α : ℝ) (s₀ : S)
    (u₀ : DHPolicy M) : ℕ → DHPolicy M
  | 0 => u₀
  | k + 1 => horizonVaRMaxPiStep M T α s₀ (horizonVaRMaxPiTrace M T α s₀ u₀ k)

@[simp]
lemma horizonVaRMaxPiTrace_zero (M : FiniteMDP S A) (T : ℕ) (α : ℝ) (s₀ : S)
    (u₀ : DHPolicy M) : horizonVaRMaxPiTrace M T α s₀ u₀ 0 = u₀ := rfl

@[simp]
lemma horizonVaRMaxPiTrace_succ (M : FiniteMDP S A) (T : ℕ) (α : ℝ) (s₀ : S)
    (u₀ : DHPolicy M) (k : ℕ) :
    horizonVaRMaxPiTrace M T α s₀ u₀ (k + 1) =
      horizonVaRMaxPiStep M T α s₀ (horizonVaRMaxPiTrace M T α s₀ u₀ k) := rfl

/-- If the stopping condition fails at step `k`, finite-horizon VaR policy iteration strictly
improves `horizonVaR`. -/
theorem horizonVaRMaxPiTrace_strict_improve (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (s₀ : S) (u₀ : DHPolicy M) (k : ℕ)
    (hnot : M.horizonProbMinOpt T s₀
      (M.horizonVaR T α (horizonVaRMaxPiTrace M T α s₀ u₀ k).toRHPolicy s₀) < α) :
    M.horizonVaR T α (horizonVaRMaxPiTrace M T α s₀ u₀ k).toRHPolicy s₀ <
      M.horizonVaR T α (horizonVaRMaxPiTrace M T α s₀ u₀ (k + 1)).toRHPolicy s₀ := by
  classical
  set uk := horizonVaRMaxPiTrace M T α s₀ u₀ k
  set q := M.horizonVaR T α uk.toRHPolicy s₀
  set u' := augDMToDH (augGreedyRule M T) q
  have hdp : augOptDP M T 0 s₀ q = M.horizonProbMinOpt T s₀ q := by
    rw [← (augDP_opt M T s₀ q).2,
      (horizonProbMin_eq_augOptValue_and_attained M T s₀ q).1]
  have hlt_dp : augOptDP M T 0 s₀ q < α := hdp ▸ hnot
  have hcdf_eq : M.horizonCdf T u'.toRHPolicy s₀ q = M.horizonProbMinOpt T s₀ q :=
    (horizonProbMin_eq_augOptValue_and_attained M T s₀ q).2 (augGreedyRule M T)
      fun s η ↦ (augDP_opt M T s η).1.trans (augDP_opt M T s η).2.symm
  have hlt_cdf : M.horizonCdf T u'.toRHPolicy s₀ q < α := hcdf_eq ▸ hnot
  have hstep : horizonVaRMaxPiTrace M T α s₀ u₀ (k + 1) = u' := by
    rw [horizonVaRMaxPiTrace_succ, horizonVaRMaxPiStep_def]
    dsimp only [uk, q, u']
    exact ite_eq_left hlt_dp
  rw [hstep]
  exact horizonVaRMax_policyImprove M T hα uk u' s₀ hlt_cdf

/-- Finite-horizon VaR policy iteration converges within at most
`Fintype.card (FiniteDHPolicy M T)` iterations to an optimal deterministic history-dependent
policy for $\mathcal{M}_2$ at initial state `s₀`. -/
theorem horizonVaRMax_pi_terminates_optimal (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (s₀ : S) (u₀ : DHPolicy M) :
    ∃ n ≤ Fintype.card (FiniteDHPolicy M T),
      α ≤ M.horizonProbMinOpt T s₀
        (M.horizonVaR T α (horizonVaRMaxPiTrace M T α s₀ u₀ n).toRHPolicy s₀) ∧
      M.horizonVaR T α (horizonVaRMaxPiTrace M T α s₀ u₀ n).toRHPolicy s₀ =
        M.horizonOptimalVaR T α s₀ := by
  by_contra hno
  push Not at hno
  have hfail : ∀ k ≤ Fintype.card (FiniteDHPolicy M T),
      M.horizonProbMinOpt T s₀
        (M.horizonVaR T α (horizonVaRMaxPiTrace M T α s₀ u₀ k).toRHPolicy s₀) < α :=
      fun k hk ↦ by
    by_contra hge
    rw [not_lt] at hge
    have hopt := (horizonVaRMax_opt_iff_at M T hα
      (horizonVaRMaxPiTrace M T α s₀ u₀ k) s₀).mpr hge
    exact (hno k hk hge) hopt
  have hmono : ∀ i j : ℕ, i < j → j ≤ Fintype.card (FiniteDHPolicy M T) →
      M.horizonVaR T α (horizonVaRMaxPiTrace M T α s₀ u₀ i).toRHPolicy s₀ <
        M.horizonVaR T α (horizonVaRMaxPiTrace M T α s₀ u₀ j).toRHPolicy s₀ := by
    intro i j hij hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    subst hd
    clear hij
    induction d with
    | zero => exact horizonVaRMaxPiTrace_strict_improve M T hα s₀ u₀ i (hfail i (by omega))
    | succ m ih =>
      refine (ih (by omega)).trans ?_
      exact horizonVaRMaxPiTrace_strict_improve M T hα s₀ u₀ (i + m + 1) (hfail _ (by omega))
  let f : Fin (Fintype.card (FiniteDHPolicy M T) + 1) → FiniteDHPolicy M T :=
    fun i ↦ dhToFiniteDH (horizonVaRMaxPiTrace M T α s₀ u₀ i.1)
  have hinj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have hval := hmono i.1 j.1 hlt (Nat.lt_succ_iff.mp j.2)
      have hcongr : ∀ t < T, ∀ h : History S A t,
          (horizonVaRMaxPiTrace M T α s₀ u₀ i.1).decide t h =
            (horizonVaRMaxPiTrace M T α s₀ u₀ j.1).decide t h := fun t ht h ↦ by
        have htij := congrFun (congrFun hij ⟨t, ht⟩) h
        simpa [f, dhToFiniteDH] using congrArg Subtype.val htij
      rw [horizonVaR_congr_lt M T hα hcongr s₀] at hval
      exact absurd hval (lt_irrefl _)
    · exact Fin.ext heq
    · have hval := hmono j.1 i.1 hgt (Nat.lt_succ_iff.mp i.2)
      have hcongr : ∀ t < T, ∀ h : History S A t,
          (horizonVaRMaxPiTrace M T α s₀ u₀ j.1).decide t h =
            (horizonVaRMaxPiTrace M T α s₀ u₀ i.1).decide t h := fun t ht h ↦ by
        have htji := congrFun (congrFun hij.symm ⟨t, ht⟩) h
        simpa [f, dhToFiniteDH] using congrArg Subtype.val htji
      rw [horizonVaR_congr_lt M T hα hcongr s₀] at hval
      exact absurd hval (lt_irrefl _)
  have hcard := Fintype.card_le_of_injective f hinj
  simp at hcard

end FiniteHorizonMainTheorems

end Papers.arxiv_2507_22355
