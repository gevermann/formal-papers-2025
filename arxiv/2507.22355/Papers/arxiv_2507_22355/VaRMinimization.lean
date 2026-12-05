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

public import Papers.arxiv_2507_22355.FiniteHorizonVaR
public import Papers.arxiv_2507_22355.SteadyStateVaR

/-!
# Extensions: Steady-State and Finite-Horizon VaR Minimization MDPs ($\mathcal{M}_3, \mathcal{M}_4$)

Formalization of Section 5 (steady-state VaR minimization $\mathcal{M}_3$, auxiliary
probabilistic maximization MDP $\hat{\mathcal{M}}_3(\lambda)$, deterministic attainment of
$\sup_{u \in \mathcal{U}^{\mathrm{RS}}} F^u(\lambda)$, optimization equivalence Theorem 7,
policy improvement and optimality rules Theorem 8, modified Algorithm 1 and finite-step
convergence; finite-horizon VaR minimization $\mathcal{M}_4$, auxiliary probabilistic maximization
MDP $\hat{\mathcal{M}}_4(\lambda_0)$, augmented-state maximization MDP $\tilde{\mathcal{M}}_4$
via backward dynamic programming, optimization equivalence Theorem 9, policy improvement and
optimality rules Theorem 10, modified Algorithm 2 and finite-step convergence) of Li Xia and
Jinyan Pan, *Markov Decision Processes with Value-at-Risk Criterion* (`arXiv:2507.22355`).

## Main declarations

- `Papers.«arxiv-2507.22355».FiniteMDP.steadyMinVaR`,
  `Papers.«arxiv-2507.22355».FiniteMDP.steadyProbMaxOpt`: optimal value $\mathrm{VaR}^*$ for
  $\mathcal{M}_3$ and $F^*(\lambda) = \sup_{u \in \mathcal{U}^{\mathrm{RS}}} F^u(\lambda)$ for
  $\hat{\mathcal{M}}_3(\lambda)$.
- `Papers.«arxiv-2507.22355».steadyProbMax_attained_by_DS`,
  `Papers.«arxiv-2507.22355».steadyProbMaxOpt_eq_sup'_DS`,
  `Papers.«arxiv-2507.22355».steadyVaRMin_equiv`,
  `Papers.«arxiv-2507.22355».steadyVaRMin_policyImprove`,
  `Papers.«arxiv-2507.22355».steadyVaRMin_opt_iff`,
  `Papers.«arxiv-2507.22355».steadyVaRMinPiStep`,
  `Papers.«arxiv-2507.22355».steadyVaRMinPiTrace`,
  `Papers.«arxiv-2507.22355».steadyVaRMin_pi_terminates_optimal`: Theorems 7–8 and modified
  Algorithm 1 for $\mathcal{M}_3$.
- `Papers.«arxiv-2507.22355».FiniteMDP.horizonMinVaR`,
  `Papers.«arxiv-2507.22355».FiniteMDP.horizonProbMaxOpt`,
  `Papers.«arxiv-2507.22355».augMaxOptDP`, `augMaxOptValue`, `augMaxGreedyRule`,
  `isGreatest_augPolicyValue_DM`, `horizonProbMax_attained_by_DH`, `horizonVaRMin_equiv`,
  `horizonVaRMin_equiv_at`, `exists_dhPolicy_horizonVaR_eq_horizonMinVaR_forall`,
  `horizonVaRMin_policyImprove`, `horizonVaRMin_opt_iff`, `horizonVaRMinPiStep`,
  `horizonVaRMinPiTrace`, `horizonVaRMin_pi_terminates_optimal`: Theorems 9–10 and modified
  Algorithm 2 for $\mathcal{M}_4$.

## Source correspondence

- `VaR_MDP_v11.tex`, Section 5 (lines 1776–2068):
  `steadyMinVaR`, `steadyProbMaxOpt`, `steadyProbMaxOpt_eq_sup'_DS`, `steadyVaRMin_equiv`,
  `steadyVaRMin_policyImprove`, `steadyVaRMin_opt_iff`, `steadyVaRMin_pi_terminates_optimal`,
  `horizonMinVaR`, `horizonProbMaxOpt`, `augMaxOptDP`, `augMaxOptValue`, `augMaxGreedyRule`,
  `isGreatest_augPolicyValue_DM`, `horizonVaRMin_equiv`, `horizonVaRMin_policyImprove`,
  `horizonVaRMin_opt_iff`, `horizonVaRMin_pi_terminates_optimal`.
-/

@[expose] public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2507_22355

/-! ### 1. Steady-State VaR Minimization MDPs ($\mathcal{M}_3$) -/

section SteadyStateMinimizationHelpers

variable {S A : Type*} [Fintype S] [Fintype A]

private noncomputable def projActionMin (M : FiniteMDP S A) (s : S) (a : A) : A :=
  by classical exact if a ∈ M.adm s then a else (M.adm_nonempty s).choose

private lemma projActionMin_mem (M : FiniteMDP S A) (s : S) (a : A) :
    projActionMin M s a ∈ M.adm s := by
  classical
  dsimp [projActionMin]
  split_ifs with h
  · exact h
  · exact (M.adm_nonempty s).choose_spec

private lemma projActionMin_of_mem (M : FiniteMDP S A) {s : S} {a : A} (ha : a ∈ M.adm s) :
    projActionMin M s a = a := by
  classical
  simp [projActionMin, ha]

private noncomputable def projKernelMin (M : FiniteMDP S A) (s : S) (a : A) (s' : S) : ℝ :=
  M.trans s (projActionMin M s a) s'

private lemma isMDPTransitionKernel_projKernelMin (M : FiniteMDP S A) :
    IsMDPTransitionKernel (projKernelMin M) := by
  rw [isMDPTransitionKernel_iff]
  intro a
  refine ⟨fun s s' ↦ M.trans_nonneg s _ (projActionMin_mem M s a) s',
    fun s ↦ M.trans_sum_eq_one s _ (projActionMin_mem M s a)⟩

private noncomputable def rspolicyToMatrixMin {M : FiniteMDP S A} (u : RSPolicy M) :
    Matrix S A ℝ :=
  Matrix.of fun s a ↦ (u.decide s a).toReal

private lemma isStochasticMatrix_rspolicyToMatrixMin {M : FiniteMDP S A} (u : RSPolicy M) :
    IsStochasticMatrix (rspolicyToMatrixMin u) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun s ↦ ?_⟩
  have h0 : ∑ a ∈ M.adm s, (u.decide s a).toReal = 1 := u.sum_adm_toReal_eq_one s
  rw [← h0]
  refine (Finset.sum_subset (Finset.subset_univ (M.adm s)) fun a _ ha ↦ ?_).symm
  have hpa : u.decide s a = 0 :=
    (PMF.apply_eq_zero_iff _ _).mpr fun hs ↦ ha (u.mem_adm s a hs)
  simp [rspolicyToMatrixMin, hpa]

private lemma mdpPolicyTransitionMatrix_projKernelMin_rspolicy {M : FiniteMDP S A}
    (u : RSPolicy M) :
    mdpPolicyTransitionMatrix (projKernelMin M) (rspolicyToMatrixMin u) = M.policyMatrix u := by
  classical
  ext s s'
  rw [mdpPolicyTransitionMatrix_apply, FiniteMDP.policyMatrix_apply]
  simp only [rspolicyToMatrixMin, Matrix.of_apply, projKernelMin]
  refine (Finset.sum_subset (Finset.subset_univ (M.adm s)) fun a _ ha ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun a ha ↦ by rw [projActionMin_of_mem M ha]; ring)
  have h0 : u.decide s a = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hs ↦ ha (u.mem_adm s a hs)
  simp [h0]

private noncomputable def dRuleToDSMin (M : FiniteMDP S A) (d : S → A) : DSPolicy M where
  decide s := projActionMin M s (d s)
  mem_adm s := projActionMin_mem M s (d s)

private lemma mdpPolicyTransitionMatrix_projKernelMin_det (M : FiniteMDP S A) (d : S → A) :
    mdpPolicyTransitionMatrix (projKernelMin M) (deterministicPolicyMatrix d) =
      M.policyMatrix (dRuleToDSMin M d).toRSPolicy := by
  classical
  ext s s'
  rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix, FiniteMDP.policyMatrix_apply]
  have hsingle : ∑ a ∈ M.adm s, (((dRuleToDSMin M d).toRSPolicy.decide s a).toReal *
      M.trans s a s') =
      M.trans s ((dRuleToDSMin M d).decide s) s' := by
    rw [Finset.sum_eq_single ((dRuleToDSMin M d).decide s)]
    · simp [DSPolicy.toRSPolicy_decide]
    · intro a _ ha
      simp [DSPolicy.toRSPolicy_decide, PMF.pure_apply, ha]
    · intro hnot; exact False.elim (hnot ((dRuleToDSMin M d).mem_adm s))
  exact hsingle.symm

end SteadyStateMinimizationHelpers

section SteadyStateMinimization

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Optimal value $\mathrm{VaR}^* := \inf_{u \in \mathcal{U}^{\mathrm{RS}}} \mathrm{VaR}^u$ of
the steady-state VaR minimization MDP $\mathcal{M}_3$. -/
noncomputable def FiniteMDP.steadyMinVaR {M : FiniteMDP S A} (hE : M.IsErgodic) (α : ℝ) : ℝ :=
  sInf (Set.range fun u : RSPolicy M ↦ M.steadyVaR hE α u)

/-- Unfolding formula for `FiniteMDP.steadyMinVaR`. -/
lemma FiniteMDP.steadyMinVaR_def {M : FiniteMDP S A} (hE : M.IsErgodic) (α : ℝ) :
    M.steadyMinVaR hE α = sInf (Set.range fun u : RSPolicy M ↦ M.steadyVaR hE α u) := rfl

/-- Optimal value $F^*(\lambda) := \sup_{u \in \mathcal{U}^{\mathrm{RS}}} F^u(\lambda)$ of the
auxiliary probabilistic maximization MDP $\hat{\mathcal{M}}_3(\lambda)$. -/
noncomputable def FiniteMDP.steadyProbMaxOpt {M : FiniteMDP S A} (hE : M.IsErgodic) (η : ℝ) : ℝ :=
  sSup (Set.range fun u : RSPolicy M ↦ M.steadyCdf hE u η)

/-- Unfolding formula for `FiniteMDP.steadyProbMaxOpt`. -/
lemma FiniteMDP.steadyProbMaxOpt_def {M : FiniteMDP S A} (hE : M.IsErgodic) (η : ℝ) :
    M.steadyProbMaxOpt hE η = sSup (Set.range fun u : RSPolicy M ↦ M.steadyCdf hE u η) := rfl

/-- Lower bound `M.steadyCdf hE u η ≤ M.steadyProbMaxOpt hE η` for every `u : RSPolicy M`. -/
lemma FiniteMDP.le_steadyProbMaxOpt {M : FiniteMDP S A} (hE : M.IsErgodic) (η : ℝ)
    (u : RSPolicy M) : M.steadyCdf hE u η ≤ M.steadyProbMaxOpt hE η := by
  refine le_csSup ⟨1, ?_⟩ ⟨u, rfl⟩
  rintro _ ⟨v, rfl⟩
  dsimp only
  rw [FiniteMDP.steadyCdf_def, finCdf_apply]
  have h1 : ∑ p : S × A,
      {ω : S × A | M.reward ω.1 ω.2 ≤ η}.indicator (M.steadyStateActionDist hE v) p ≤
      ∑ p : S × A, M.steadyStateActionDist hE v p := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    exact Set.indicator_le_self' (fun _ _ ↦ (M.isProbDist_steadyStateActionDist hE v).nonneg p) _
  exact h1.trans_eq (M.isProbDist_steadyStateActionDist hE v).sum_eq_one

/-- Lower bound `M.steadyMinVaR hE α ≤ M.steadyVaR hE α u` for `α ∈ (0, 1]` and `u : RSPolicy M`. -/
lemma FiniteMDP.steadyMinVaR_le_steadyVaR {M : FiniteMDP S A} (hE : M.IsErgodic)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u : RSPolicy M) :
    M.steadyMinVaR hE α ≤ M.steadyVaR hE α u := by
  have := hE.nonempty
  let minR := M.rewardSupport.min' M.rewardSupport_nonempty
  refine csInf_le ⟨minR, ?_⟩ ⟨u, rfl⟩
  rintro _ ⟨v, rfl⟩
  exact M.rewardSupport.min'_le _ (M.steadyVaR_mem_rewardSupport hE hα v)

private lemma isUnichainMDP_projKernelMin {M : FiniteMDP S A} (hE : M.IsErgodic) :
    IsUnichainMDP (projKernelMin M) := by
  refine ⟨isMDPTransitionKernel_projKernelMin M, fun d ↦ ?_⟩
  rw [mdpPolicyTransitionMatrix_projKernelMin_det]
  exact hE.isUnichain (dRuleToDSMin M d).toRSPolicy

private noncomputable def negThresholdCost (M : FiniteMDP S A) (η : ℝ) (s : S) (a : A) : ℝ :=
  by classical exact -(if M.reward s (projActionMin M s a) ≤ η then 1 else 0)

private lemma steadyCdf_eq_neg_policyAverageCost {M : FiniteMDP S A} (hE : M.IsErgodic)
    (u : RSPolicy M) (η : ℝ) :
    M.steadyCdf hE u η =
      -policyAverageCost (negThresholdCost M η)
        ((isUnichainMDP_projKernelMin hE).isUnichain_stochastic
          (isStochasticMatrix_rspolicyToMatrixMin u)) := by
  classical
  let hPπ := (isUnichainMDP_projKernelMin hE).isUnichain_stochastic
    (isStochasticMatrix_rspolicyToMatrixMin u)
  have hmat := mdpPolicyTransitionMatrix_projKernelMin_rspolicy u
  have hstat : policyStationary hPπ = M.steadyStateDist hE u := by
    have hstat_u := M.isStationaryMeasure_steadyStateDist hE u
    rw [← hmat] at hstat_u
    exact (eq_policyStationary hPπ (M.isProbDist_steadyStateDist hE u) hstat_u).symm
  rw [M.steadyCdf_eq_sum_adm hE u η, policyAverageCost_def, hstat, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mdpPolicyCost_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [← Finset.sum_subset (Finset.subset_univ (M.adm s)) fun a _ ha ↦ ?_]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp only [FiniteMDP.steadyStateActionDist_def, rspolicyToMatrixMin, Matrix.of_apply,
      negThresholdCost, projActionMin_of_mem M ha]
    ring
  · have h0 : u.decide s a = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hs ↦ ha (u.mem_adm s a hs)
    simp [rspolicyToMatrixMin, h0]

private lemma steadyCdf_det_eq_neg_policyAverageCost {M : FiniteMDP S A} (hE : M.IsErgodic)
    (d : S → A) (η : ℝ) :
    M.steadyCdf hE (dRuleToDSMin M d).toRSPolicy η =
      -policyAverageCost (negThresholdCost M η)
        ((isUnichainMDP_projKernelMin hE).isUnichain_deterministic d) := by
  classical
  let hPd := (isUnichainMDP_projKernelMin hE).isUnichain_deterministic d
  have hmat := mdpPolicyTransitionMatrix_projKernelMin_det M d
  have hstat : policyStationary hPd = M.steadyStateDist hE (dRuleToDSMin M d).toRSPolicy := by
    have hstat_u := M.isStationaryMeasure_steadyStateDist hE (dRuleToDSMin M d).toRSPolicy
    rw [← hmat] at hstat_u
    exact (eq_policyStationary hPd
      (M.isProbDist_steadyStateDist hE (dRuleToDSMin M d).toRSPolicy) hstat_u).symm
  rw [M.steadyCdf_eq_sum_adm hE _ η, policyAverageCost_deterministic, hstat,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single ((dRuleToDSMin M d).decide s)]
  · simp only [FiniteMDP.steadyStateActionDist_def, DSPolicy.toRSPolicy_decide, PMF.pure_apply,
      ↓reduceIte, ENNReal.toReal_one, mul_one, negThresholdCost]
    change _ * (if M.reward s (projActionMin M s (d s)) ≤ η then 1 else 0) =
      -(_ * -(if M.reward s (projActionMin M s (d s)) ≤ η then 1 else 0))
    split_ifs <;> ring
  · intro a _ ha
    simp [FiniteMDP.steadyStateActionDist_def, DSPolicy.toRSPolicy_decide, PMF.pure_apply, ha]
  · intro hnot; exact False.elim (hnot ((dRuleToDSMin M d).mem_adm s))

/-- **Deterministic attainment for $\hat{\mathcal{M}}_3(\lambda)$**: under `M.IsErgodic`, there
exists $u^* \in \mathcal{U}^{\mathrm{DS}}$ maximizing $F^u(\lambda)$ over all
$u \in \mathcal{U}^{\mathrm{RS}}$; in particular,
$F^*(\lambda) = \max_{u \in \mathcal{U}^{\mathrm{DS}}} F^u(\lambda)$. -/
theorem steadyProbMax_attained_by_DS {M : FiniteMDP S A} (hE : M.IsErgodic) (η : ℝ) :
    ∃ uStar : DSPolicy M,
      M.steadyCdf hE uStar.toRSPolicy η = M.steadyProbMaxOpt hE η ∧
      ∀ u : RSPolicy M, M.steadyCdf hE u η ≤ M.steadyCdf hE uStar.toRSPolicy η := by
  have : Nonempty S := hE.nonempty
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨a₀, _⟩ := M.adm_nonempty s₀
  have : Nonempty A := ⟨a₀⟩
  let hU := isUnichainMDP_projKernelMin hE
  let dStar := optimalAvgGreedyRule hU (negThresholdCost M η)
  let uStar := dRuleToDSMin M dStar
  have huStar_cost : M.steadyCdf hE uStar.toRSPolicy η =
      -optimalAverageCost hU (negThresholdCost M η) := by
    rw [steadyCdf_det_eq_neg_policyAverageCost hE dStar η,
      policyAverageCost_optimalAvgGreedyRule hU (negThresholdCost M η)]
  have hge_all : ∀ u : RSPolicy M, M.steadyCdf hE u η ≤ M.steadyCdf hE uStar.toRSPolicy η := by
    intro u
    rw [huStar_cost, steadyCdf_eq_neg_policyAverageCost hE u η]
    exact neg_le_neg (optimalAverageCost_le_policyAverageCost hU (negThresholdCost M η)
      (isStochasticMatrix_rspolicyToMatrixMin u))
  have heq_opt : M.steadyCdf hE uStar.toRSPolicy η = M.steadyProbMaxOpt hE η := by
    refine le_antisymm (M.le_steadyProbMaxOpt hE η uStar.toRSPolicy) ?_
    refine csSup_le ⟨M.steadyCdf hE uStar.toRSPolicy η, uStar.toRSPolicy, rfl⟩ ?_
    rintro _ ⟨u, rfl⟩
    exact hge_all u
  exact ⟨uStar, heq_opt, hge_all⟩

/-- Maximum characterization of `M.steadyProbMaxOpt hE η` over `DSPolicy M`. -/
theorem steadyProbMaxOpt_eq_sup'_DS {M : FiniteMDP S A} (hE : M.IsErgodic) (η : ℝ) :
    M.steadyProbMaxOpt hE η =
      Finset.univ.sup' Finset.univ_nonempty
        (fun u : DSPolicy M ↦ M.steadyCdf hE u.toRSPolicy η) := by
  obtain ⟨uStar, heq, hge⟩ := steadyProbMax_attained_by_DS hE η
  rw [← heq]
  exact le_antisymm
    (Finset.le_sup' (fun u : DSPolicy M ↦ M.steadyCdf hE u.toRSPolicy η) (Finset.mem_univ uStar))
    (Finset.sup'_le Finset.univ_nonempty (fun u : DSPolicy M ↦ M.steadyCdf hE u.toRSPolicy η)
      fun u _ ↦ hge u.toRSPolicy)

/-- Optimization equivalence between steady-state VaR minimization MDP $\mathcal{M}_3$ and
probabilistic maximization MDP $\hat{\mathcal{M}}_3(\lambda)$:
- $\mathrm{VaR}^* = \min\{\lambda \in \Lambda : F^*(\lambda) \ge \alpha\}$;
- any deterministic stationary policy $u^* \in \mathcal{U}^{\mathrm{DS}}$ optimal for
  $\hat{\mathcal{M}}_3(\mathrm{VaR}^*)$ is also optimal for $\mathcal{M}_3$. -/
theorem steadyVaRMin_equiv {M : FiniteMDP S A} (hE : M.IsErgodic)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    let Λ := M.rewardSupport
    have hΛ_ne : (Λ.filter fun η ↦ α ≤ M.steadyProbMaxOpt hE η).Nonempty := by
      have := hE.nonempty
      let maxR := Λ.max' M.rewardSupport_nonempty
      refine ⟨maxR, Finset.mem_filter.mpr ⟨Λ.max'_mem M.rewardSupport_nonempty, ?_⟩⟩
      obtain ⟨uStar, heq, _⟩ := steadyProbMax_attained_by_DS hE maxR
      rw [← heq]
      have hle : M.steadyVaR hE α uStar.toRSPolicy ≤ maxR :=
        Λ.le_max' _ (M.steadyVaR_mem_rewardSupport hE hα uStar.toRSPolicy)
      exact (M.steadyVaR_le_iff hE hα uStar.toRSPolicy maxR).mp hle
    let lamStar := by
      classical
      exact (Λ.filter fun η ↦ α ≤ M.steadyProbMaxOpt hE η).min' hΛ_ne
    M.steadyMinVaR hE α = lamStar ∧
      ∀ uStar : DSPolicy M,
        M.steadyCdf hE uStar.toRSPolicy lamStar = M.steadyProbMaxOpt hE lamStar →
        M.steadyVaR hE α uStar.toRSPolicy = M.steadyMinVaR hE α := by
  classical
  have := hE.nonempty
  dsimp only
  let Λ := M.rewardSupport
  have hΛ_ne : (Λ.filter fun η ↦ α ≤ M.steadyProbMaxOpt hE η).Nonempty := by
    let maxR := Λ.max' M.rewardSupport_nonempty
    refine ⟨maxR, Finset.mem_filter.mpr ⟨Λ.max'_mem M.rewardSupport_nonempty, ?_⟩⟩
    obtain ⟨uStar, heq, _⟩ := steadyProbMax_attained_by_DS hE maxR
    rw [← heq]
    exact (M.steadyVaR_le_iff hE hα uStar.toRSPolicy maxR).mp
      (Λ.le_max' _ (M.steadyVaR_mem_rewardSupport hE hα uStar.toRSPolicy))
  let lamStar := (Λ.filter fun η ↦ α ≤ M.steadyProbMaxOpt hE η).min' hΛ_ne
  have hlamStar_prob : α ≤ M.steadyProbMaxOpt hE lamStar :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hΛ_ne)).2
  have hge_all : ∀ u : RSPolicy M, lamStar ≤ M.steadyVaR hE α u := fun u ↦ by
    have hmem : M.steadyVaR hE α u ∈ Λ := M.steadyVaR_mem_rewardSupport hE hα u
    have hprob_u : α ≤ M.steadyCdf hE u (M.steadyVaR hE α u) :=
      (M.steadyVaR_le_iff hE hα u _).mp le_rfl
    have hprob_max : α ≤ M.steadyProbMaxOpt hE (M.steadyVaR hE α u) :=
      hprob_u.trans (M.le_steadyProbMaxOpt hE _ u)
    exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hmem, hprob_max⟩)
  have hle_opt : lamStar ≤ M.steadyMinVaR hE α := by
    refine le_csInf ⟨M.steadyVaR hE α (Classical.arbitrary (RSPolicy M)), _, rfl⟩ ?_
    rintro _ ⟨u, rfl⟩
    exact hge_all u
  have hDS_opt : ∀ uStar : DSPolicy M,
      M.steadyCdf hE uStar.toRSPolicy lamStar = M.steadyProbMaxOpt hE lamStar →
      M.steadyVaR hE α uStar.toRSPolicy ≤ lamStar := fun uStar huStar ↦ by
    have hprob : α ≤ M.steadyCdf hE uStar.toRSPolicy lamStar := huStar ▸ hlamStar_prob
    exact (M.steadyVaR_le_iff hE hα uStar.toRSPolicy lamStar).mpr hprob
  obtain ⟨uWit, huWit, _⟩ := steadyProbMax_attained_by_DS hE lamStar
  have hopt_le : M.steadyMinVaR hE α ≤ lamStar :=
    (M.steadyMinVaR_le_steadyVaR hE hα uWit.toRSPolicy).trans (hDS_opt uWit huWit)
  have hEq : M.steadyMinVaR hE α = lamStar := le_antisymm hopt_le hle_opt
  refine ⟨hEq, fun uStar huStar ↦ ?_⟩
  rw [hEq]
  exact le_antisymm (hDS_opt uStar huStar) (hge_all uStar.toRSPolicy)

/-- Existence of an optimal deterministic stationary policy for $\mathcal{M}_3$. -/
theorem exists_dsPolicy_steadyVaR_eq_steadyMinVaR {M : FiniteMDP S A} (hE : M.IsErgodic)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ uStar : DSPolicy M, M.steadyVaR hE α uStar.toRSPolicy = M.steadyMinVaR hE α := by
  classical
  have hThm := steadyVaRMin_equiv hE hα
  dsimp only at hThm
  set Λ := M.rewardSupport
  set lamStar := (Λ.filter fun η ↦ α ≤ M.steadyProbMaxOpt hE η).min' _
  obtain ⟨uStar, huStar, _⟩ := steadyProbMax_attained_by_DS hE lamStar
  exact ⟨uStar, hThm.2 uStar huStar⟩

/-- Policy improvement rule for $\mathcal{M}_3$: given $u \in \mathcal{U}^{\mathrm{DS}}$, if
$u' \in \mathcal{U}^{\mathrm{DS}}$ satisfies $F^{u'}(\mathrm{VaR}^u_-(\Lambda)) \ge \alpha$, then
$\mathrm{VaR}^{u'} < \mathrm{VaR}^u$. -/
theorem steadyVaRMin_policyImprove {M : FiniteMDP S A} (hE : M.IsErgodic)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u u' : DSPolicy M)
    (himp : α ≤ M.steadyCdf hE u'.toRSPolicy
      (leftPred M.rewardSupport (M.steadyVaR hE α u.toRSPolicy))) :
    M.steadyVaR hE α u'.toRSPolicy < M.steadyVaR hE α u.toRSPolicy :=
  ((M.steadyVaR_le_iff hE hα u'.toRSPolicy _).mpr himp).trans_lt
    (leftPred_lt M.rewardSupport (M.steadyVaR hE α u.toRSPolicy))

/-- Necessary and sufficient optimality condition for $\mathcal{M}_3$: a policy
$u^* \in \mathcal{U}^{\mathrm{DS}}$ is optimal for $\mathcal{M}_3$ if and only if
$F^*(\mathrm{VaR}^{u^*}_-(\Lambda)) < \alpha$. -/
theorem steadyVaRMin_opt_iff {M : FiniteMDP S A} (hE : M.IsErgodic)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (uStar : DSPolicy M) :
    M.steadyVaR hE α uStar.toRSPolicy = M.steadyMinVaR hE α ↔
      M.steadyProbMaxOpt hE
        (leftPred M.rewardSupport (M.steadyVaR hE α uStar.toRSPolicy)) < α := by
  constructor
  · intro hopt
    obtain ⟨uMax, huMax_eq, _⟩ :=
      steadyProbMax_attained_by_DS hE
        (leftPred M.rewardSupport (M.steadyVaR hE α uStar.toRSPolicy))
    rw [← huMax_eq]
    by_contra hge
    rw [not_lt] at hge
    have himp := steadyVaRMin_policyImprove hE hα uStar uMax hge
    have hle := M.steadyMinVaR_le_steadyVaR hE hα uMax.toRSPolicy
    linarith
  · intro hlt
    refine le_antisymm ?_ (M.steadyMinVaR_le_steadyVaR hE hα uStar.toRSPolicy)
    obtain ⟨uOpt, huOpt⟩ := exists_dsPolicy_steadyVaR_eq_steadyMinVaR hE hα
    rw [← huOpt]
    have hFuOpt :
        M.steadyCdf hE uOpt.toRSPolicy
          (leftPred M.rewardSupport (M.steadyVaR hE α uStar.toRSPolicy)) < α :=
      (M.le_steadyProbMaxOpt hE _ uOpt.toRSPolicy).trans_lt hlt
    by_contra hlt'
    rw [not_le] at hlt'
    have hmem : M.steadyVaR hE α uOpt.toRSPolicy ∈ M.rewardSupport :=
      M.steadyVaR_mem_rewardSupport hE hα uOpt.toRSPolicy
    have hle_pred := (le_leftPred_iff hmem).mpr hlt'
    have hge_alpha := (M.steadyVaR_le_iff hE hα uOpt.toRSPolicy _).mp hle_pred
    exact hFuOpt.not_ge hge_alpha

/-- Policy-improvement step for steady-state VaR minimization $\mathcal{M}_3$. -/
noncomputable def steadyVaRMinPiStep {M : FiniteMDP S A} (hE : M.IsErgodic) (α : ℝ)
    (u : DSPolicy M) : DSPolicy M := by
  classical
  let q := leftPred M.rewardSupport (M.steadyVaR hE α u.toRSPolicy)
  let u' := (steadyProbMax_attained_by_DS hE q).choose
  exact if α ≤ M.steadyCdf hE u'.toRSPolicy q then u' else u

/-- Unfolding formula for `steadyVaRMinPiStep`. -/
lemma steadyVaRMinPiStep_def {M : FiniteMDP S A} (hE : M.IsErgodic) (α : ℝ)
    (u : DSPolicy M) :
    steadyVaRMinPiStep hE α u = by
      classical
      let q := leftPred M.rewardSupport (M.steadyVaR hE α u.toRSPolicy)
      let u' := (steadyProbMax_attained_by_DS hE q).choose
      exact if α ≤ M.steadyCdf hE u'.toRSPolicy q then u' else u := rfl

/-- Sequence of policies generated by steady-state VaR minimization policy iteration for
$\mathcal{M}_3$. -/
noncomputable def steadyVaRMinPiTrace {M : FiniteMDP S A} (hE : M.IsErgodic) (α : ℝ)
    (u₀ : DSPolicy M) : ℕ → DSPolicy M
  | 0 => u₀
  | k + 1 => steadyVaRMinPiStep hE α (steadyVaRMinPiTrace hE α u₀ k)

@[simp]
lemma steadyVaRMinPiTrace_zero {M : FiniteMDP S A} (hE : M.IsErgodic) (α : ℝ)
    (u₀ : DSPolicy M) : steadyVaRMinPiTrace hE α u₀ 0 = u₀ := rfl

@[simp]
lemma steadyVaRMinPiTrace_succ {M : FiniteMDP S A} (hE : M.IsErgodic) (α : ℝ)
    (u₀ : DSPolicy M) (k : ℕ) :
    steadyVaRMinPiTrace hE α u₀ (k + 1) =
      steadyVaRMinPiStep hE α (steadyVaRMinPiTrace hE α u₀ k) := rfl

/-- If the stopping condition fails at step `k`, steady-state VaR minimization policy iteration
strictly decreases `steadyVaR`. -/
theorem steadyVaRMinPiTrace_strict_improve {M : FiniteMDP S A} (hE : M.IsErgodic)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u₀ : DSPolicy M) (k : ℕ)
    (hnot : α ≤ M.steadyProbMaxOpt hE
      (leftPred M.rewardSupport (M.steadyVaR hE α (steadyVaRMinPiTrace hE α u₀ k).toRSPolicy))) :
    M.steadyVaR hE α (steadyVaRMinPiTrace hE α u₀ (k + 1)).toRSPolicy <
      M.steadyVaR hE α (steadyVaRMinPiTrace hE α u₀ k).toRSPolicy := by
  classical
  set uk := steadyVaRMinPiTrace hE α u₀ k
  set q := leftPred M.rewardSupport (M.steadyVaR hE α uk.toRSPolicy)
  set u' := (steadyProbMax_attained_by_DS hE q).choose
  have hu'_eq : M.steadyCdf hE u'.toRSPolicy q = M.steadyProbMaxOpt hE q :=
    (steadyProbMax_attained_by_DS hE q).choose_spec.1
  have hge : α ≤ M.steadyCdf hE u'.toRSPolicy q := hu'_eq ▸ hnot
  have hstep : steadyVaRMinPiTrace hE α u₀ (k + 1) = u' := by
    rw [steadyVaRMinPiTrace_succ, steadyVaRMinPiStep_def]
    dsimp only [uk, q, u']
    exact ite_eq_left hge
  rw [hstep]
  exact steadyVaRMin_policyImprove hE hα uk u' hge

/-- Steady-state VaR minimization policy iteration terminates within at most
`Fintype.card (DSPolicy M)` iterations at an optimal deterministic stationary policy for
$\mathcal{M}_3$. -/
theorem steadyVaRMin_pi_terminates_optimal {M : FiniteMDP S A} (hE : M.IsErgodic)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u₀ : DSPolicy M) :
    ∃ n ≤ Fintype.card (DSPolicy M),
      M.steadyProbMaxOpt hE
        (leftPred M.rewardSupport (M.steadyVaR hE α (steadyVaRMinPiTrace hE α u₀ n).toRSPolicy)) <
        α ∧
      M.steadyVaR hE α (steadyVaRMinPiTrace hE α u₀ n).toRSPolicy =
        M.steadyMinVaR hE α := by
  by_contra hno
  push Not at hno
  have hfail : ∀ k ≤ Fintype.card (DSPolicy M),
      α ≤ M.steadyProbMaxOpt hE
        (leftPred M.rewardSupport
          (M.steadyVaR hE α (steadyVaRMinPiTrace hE α u₀ k).toRSPolicy)) := fun k hk ↦ by
    by_contra hlt
    rw [not_le] at hlt
    have hopt := (steadyVaRMin_opt_iff hE hα (steadyVaRMinPiTrace hE α u₀ k)).mpr hlt
    exact (hno k hk hlt) hopt
  have hmono : ∀ i j : ℕ, i < j → j ≤ Fintype.card (DSPolicy M) →
      M.steadyVaR hE α (steadyVaRMinPiTrace hE α u₀ j).toRSPolicy <
        M.steadyVaR hE α (steadyVaRMinPiTrace hE α u₀ i).toRSPolicy := by
    intro i j hij hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    subst hd
    clear hij
    induction d with
    | zero => exact steadyVaRMinPiTrace_strict_improve hE hα u₀ i (hfail i (by omega))
    | succ m ih =>
      exact (steadyVaRMinPiTrace_strict_improve hE hα u₀ (i + m + 1)
        (hfail _ (by omega))).trans (ih (by omega))
  let f : Fin (Fintype.card (DSPolicy M) + 1) → DSPolicy M :=
    fun i ↦ steadyVaRMinPiTrace hE α u₀ i.1
  have hinj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have hval := hmono i.1 j.1 hlt (Nat.lt_succ_iff.mp j.2)
      have heq_f : f i = f j := hij
      dsimp [f] at heq_f
      rw [heq_f] at hval
      exact absurd hval (lt_irrefl _)
    · exact Fin.ext heq
    · have hval := hmono j.1 i.1 hgt (Nat.lt_succ_iff.mp i.2)
      have heq_f : f i = f j := hij
      dsimp [f] at heq_f
      rw [heq_f] at hval
      exact absurd hval (lt_irrefl _)
  have hcard := Fintype.card_le_of_injective f hinj
  simp at hcard

end SteadyStateMinimization

/-! ### 2. Finite-Horizon VaR Minimization MDPs ($\mathcal{M}_4$) -/

section FiniteHorizonMinimization

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Optimal value $\mathrm{VaR}^*(s_0) := \inf_{u \in \mathcal{U}^{\mathrm{RH}}}
\mathrm{VaR}^u(s_0)$ of the finite-horizon VaR minimization MDP $\mathcal{M}_4$. -/
noncomputable def FiniteMDP.horizonMinVaR (M : FiniteMDP S A) (T : ℕ) (α : ℝ) (s₀ : S) : ℝ :=
  sInf (Set.range fun u : RHPolicy M ↦ M.horizonVaR T α u s₀)

/-- Unfolding formula for `FiniteMDP.horizonMinVaR`. -/
lemma FiniteMDP.horizonMinVaR_def (M : FiniteMDP S A) (T : ℕ) (α : ℝ) (s₀ : S) :
    M.horizonMinVaR T α s₀ = sInf (Set.range fun u : RHPolicy M ↦ M.horizonVaR T α u s₀) := rfl

/-- Optimal value $F^*(s_0, \lambda_0) := \sup_{u \in \mathcal{U}^{\mathrm{RH}}}
F^u(s_0, \lambda_0)$ of $\hat{\mathcal{M}}_4(\lambda_0)$. -/
noncomputable def FiniteMDP.horizonProbMaxOpt (M : FiniteMDP S A) (T : ℕ) (s₀ : S)
    (η : ℝ) : ℝ :=
  sSup (Set.range fun u : RHPolicy M ↦ M.horizonCdf T u s₀ η)

/-- Unfolding formula for `FiniteMDP.horizonProbMaxOpt`. -/
lemma FiniteMDP.horizonProbMaxOpt_def (M : FiniteMDP S A) (T : ℕ) (s₀ : S) (η : ℝ) :
    M.horizonProbMaxOpt T s₀ η = sSup (Set.range fun u : RHPolicy M ↦ M.horizonCdf T u s₀ η) := rfl

/-- Lower bound `M.horizonCdf T u s₀ η ≤ M.horizonProbMaxOpt T s₀ η` for `u : RHPolicy M`. -/
lemma FiniteMDP.le_horizonProbMaxOpt (M : FiniteMDP S A) (T : ℕ) (s₀ : S) (η : ℝ)
    (u : RHPolicy M) : M.horizonCdf T u s₀ η ≤ M.horizonProbMaxOpt T s₀ η :=
  le_csSup ⟨1, by rintro _ ⟨v, rfl⟩; exact M.horizonCdf_le_one T v s₀ η⟩ ⟨u, rfl⟩

/-- Lower bound `M.horizonMinVaR T α s₀ ≤ M.horizonVaR T α u s₀` for `α ∈ (0, 1]` and
`u : RHPolicy M`. -/
lemma FiniteMDP.horizonMinVaR_le_horizonVaR (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u : RHPolicy M) (s₀ : S) :
    M.horizonMinVaR T α s₀ ≤ M.horizonVaR T α u s₀ := by
  have : Nonempty S := ⟨s₀⟩
  let minR := (horizonRewardSupport M T).min' (horizonRewardSupport_nonempty M T)
  refine csInf_le ⟨minR, ?_⟩ ⟨u, rfl⟩
  rintro _ ⟨v, rfl⟩
  exact (horizonRewardSupport M T).min'_le _ (M.horizonVaR_mem_horizonRewardSupport T hα v s₀)

/-- Optimal value $V_0^*(s_0, \lambda_0) := \sup_{\tilde{u} \in \tilde{\mathcal{U}}^{\mathrm{RH}}}
V_0^{\tilde{u}}(s_0, \lambda_0)$ of the augmented maximization MDP $\tilde{\mathcal{M}}_4$. -/
noncomputable def augMaxOptValue (M : FiniteMDP S A) (T : ℕ) (s₀ : S) (η₀ : ℝ) : ℝ :=
  sSup (Set.range fun u : AugPolicy M ↦ augPolicyValue M T u s₀ η₀)

/-- Unfolding formula for `augMaxOptValue`. -/
lemma augMaxOptValue_def (M : FiniteMDP S A) (T : ℕ) (s₀ : S) (η₀ : ℝ) :
    augMaxOptValue M T s₀ η₀ = sSup (Set.range fun u : AugPolicy M ↦ augPolicyValue M T u s₀ η₀) :=
  rfl

/-- Bellman maximization optimality operator for $\tilde{\mathcal{M}}_4$. -/
noncomputable def augBellmanMaxOptOp (M : FiniteMDP S A) (v : S → ℝ → ℝ) (s : S)
    (η : ℝ) : ℝ :=
  (M.adm s).sup' (M.adm_nonempty s) fun a ↦ ∑ s' : S, M.trans s a s' * v s' (η - M.reward s a)

/-- Unfolding formula for `augBellmanMaxOptOp`. -/
lemma augBellmanMaxOptOp_def (M : FiniteMDP S A) (v : S → ℝ → ℝ) (s : S) (η : ℝ) :
    augBellmanMaxOptOp M v s η =
      (M.adm s).sup' (M.adm_nonempty s) fun a ↦
        ∑ s' : S, M.trans s a s' * v s' (η - M.reward s a) := rfl

/-- Backward dynamic programming optimal value function for $\tilde{\mathcal{M}}_4$. -/
noncomputable def augMaxOptDP (M : FiniteMDP S A) (T : ℕ) : ℕ → S → ℝ → ℝ
  | t, s, η =>
    if _ht : t < T then
      augBellmanMaxOptOp M (augMaxOptDP M T (t + 1)) s η
    else
      by classical exact if 0 ≤ η then 1 else 0
termination_by t => T - t
decreasing_by omega

/-- Recursion equation for `augMaxOptDP` when `t < T`. -/
lemma augMaxOptDP_lt (M : FiniteMDP S A) (T : ℕ) {t : ℕ} (ht : t < T) (s : S) (η : ℝ) :
    augMaxOptDP M T t s η = augBellmanMaxOptOp M (augMaxOptDP M T (t + 1)) s η := by
  rw [augMaxOptDP, dite_eq_left ht]

/-- Terminal value of `augMaxOptDP` when `T ≤ t`. -/
lemma augMaxOptDP_ge (M : FiniteMDP S A) (T : ℕ) {t : ℕ} (ht : T ≤ t) (s : S) (η : ℝ) :
    augMaxOptDP M T t s η = by classical exact if 0 ≤ η then 1 else 0 := by
  rw [augMaxOptDP, dite_eq_right (Nat.not_lt.mpr ht)]

/-- Deterministic Markov greedy policy $\tilde{u}^* \in \tilde{\mathcal{U}}^{\mathrm{DM}}$
maximizing $\mathbb{L} V_{t+1}^*(s_t, \lambda_t)$ for $\tilde{\mathcal{M}}_4$. -/
noncomputable def augMaxGreedyRule (M : FiniteMDP S A) (T : ℕ) : AugDMPolicy M where
  decide t s η :=
    (Finset.exists_mem_eq_sup' (M.adm_nonempty s)
      (fun a ↦ ∑ s' : S, M.trans s a s' * augMaxOptDP M T (t + 1) s' (η - M.reward s a))).choose
  mem_adm t s η :=
    (Finset.exists_mem_eq_sup' (M.adm_nonempty s)
      (fun a ↦ ∑ s' : S, M.trans s a s' *
        augMaxOptDP M T (t + 1) s' (η - M.reward s a))).choose_spec.1

/-- `augMaxGreedyRule M T` attains the supremum in `augBellmanMaxOptOp`. -/
lemma augMaxGreedyRule_spec (M : FiniteMDP S A) (T t : ℕ) (s : S) (η : ℝ) :
    ∑ s' : S, M.trans s ((augMaxGreedyRule M T).decide t s η) s' *
        augMaxOptDP M T (t + 1) s' (η - M.reward s ((augMaxGreedyRule M T).decide t s η)) =
      augBellmanMaxOptOp M (augMaxOptDP M T (t + 1)) s η :=
  ((Finset.exists_mem_eq_sup' (M.adm_nonempty s)
    (fun a ↦ ∑ s' : S, M.trans s a s' *
      augMaxOptDP M T (t + 1) s' (η - M.reward s a))).choose_spec.2).symm

private lemma augPolicyValueFrom_le_augMaxOptDP (M : FiniteMDP S A) (u : AugPolicy M) (T t : ℕ)
    (h : AugHistory S A t) :
    augPolicyValueFrom M u T t h ≤ augMaxOptDP M T t h.last.1 h.last.2 := by
  have hdesc : ∀ k : ℕ, ∀ t ≤ T, T - t ≤ k →
      ∀ h' : AugHistory S A t,
        augPolicyValueFrom M u T t h' ≤ augMaxOptDP M T t h'.last.1 h'.last.2 := by
    intro k
    induction k with
    | zero =>
      intro t ht hk h'
      have heq : T ≤ t := by omega
      rw [augPolicyValueFrom_ge M u T heq, augMaxOptDP_ge M T heq]
    | succ m ih =>
      intro t ht hk h'
      rcases lt_or_eq_of_le ht with hlt | rfl
      · rw [augPolicyValueFrom_lt M u T hlt, augMaxOptDP_lt M T hlt]
        have hstep : ∑ a ∈ M.adm h'.last.1, (u.decide t h' a).toReal *
            ∑ s' : S, M.trans h'.last.1 a s' *
              augPolicyValueFrom M u T (t + 1)
                (h'.snoc a s' (h'.last.2 - M.reward h'.last.1 a)) ≤
            ∑ a ∈ M.adm h'.last.1, (u.decide t h' a).toReal *
              ∑ s' : S, M.trans h'.last.1 a s' *
                augMaxOptDP M T (t + 1) s' (h'.last.2 - M.reward h'.last.1 a) := by
          refine Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_
            (M.trans_nonneg h'.last.1 a ha s')
          exact ih (t + 1) hlt (by omega)
            (h'.snoc a s' (h'.last.2 - M.reward h'.last.1 a))
        refine hstep.trans ?_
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
        calc ∑ a ∈ M.adm h'.last.1, (u.decide t h' a).toReal *
              ∑ s' : S, M.trans h'.last.1 a s' *
                augMaxOptDP M T (t + 1) s' (h'.last.2 - M.reward h'.last.1 a)
            ≤ ∑ a ∈ M.adm h'.last.1, (u.decide t h' a).toReal *
                augBellmanMaxOptOp M (augMaxOptDP M T (t + 1)) h'.last.1 h'.last.2 :=
              Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun b ↦ ∑ s' : S, M.trans h'.last.1 b s' *
                  augMaxOptDP M T (t + 1) s' (h'.last.2 - M.reward h'.last.1 b)) ha)
                ENNReal.toReal_nonneg
          _ = augBellmanMaxOptOp M (augMaxOptDP M T (t + 1)) h'.last.1 h'.last.2 := by
              rw [← Finset.sum_mul, hsum1, one_mul]
      · rw [augPolicyValueFrom_ge M u t le_rfl, augMaxOptDP_ge M t le_rfl]
  by_cases ht : t ≤ T
  · exact hdesc (T - t) t ht le_rfl h
  · have hge : T ≤ t := Nat.le_of_not_le ht
    rw [augPolicyValueFrom_ge M u T hge, augMaxOptDP_ge M T hge]

private lemma augPolicyEvalDP_augMaxGreedyRule_eq_augMaxOptDP (M : FiniteMDP S A) (T t : ℕ)
    (s : S) (η : ℝ) :
    augPolicyEvalDP M (augMaxGreedyRule M T).toAugRMPolicy T t s η = augMaxOptDP M T t s η := by
  classical
  have hdesc : ∀ k : ℕ, ∀ t ≤ T, T - t ≤ k → ∀ s η,
      augPolicyEvalDP M (augMaxGreedyRule M T).toAugRMPolicy T t s η = augMaxOptDP M T t s η := by
    intro k
    induction k with
    | zero =>
      intro t ht hk s η
      have hge : T ≤ t := by omega
      rw [augPolicyEvalDP_ge M _ T hge, augMaxOptDP_ge M T hge]
    | succ m ih =>
      intro t ht hk s η
      rcases lt_or_eq_of_le ht with hlt | rfl
      · rw [augPolicyEvalDP_lt M _ T hlt, augMaxOptDP_lt M T hlt, augBellmanOp_def]
        have hsingle : ∑ a ∈ M.adm s,
            (((augMaxGreedyRule M T).toAugRMPolicy.decide t s η a).toReal *
              ∑ s' : S, M.trans s a s' *
                augPolicyEvalDP M (augMaxGreedyRule M T).toAugRMPolicy T (t + 1) s'
                  (η - M.reward s a)) =
            ∑ s' : S, M.trans s ((augMaxGreedyRule M T).decide t s η) s' *
              augPolicyEvalDP M (augMaxGreedyRule M T).toAugRMPolicy T (t + 1) s'
                (η - M.reward s ((augMaxGreedyRule M T).decide t s η)) := by
          rw [Finset.sum_eq_single ((augMaxGreedyRule M T).decide t s η)]
          · simp [AugDMPolicy.toAugRMPolicy_decide]
          · intro a _ ha
            simp [AugDMPolicy.toAugRMPolicy_decide, PMF.pure_apply, ha]
          · intro hnot; exact False.elim (hnot ((augMaxGreedyRule M T).mem_adm t s η))
        rw [hsingle]
        simp_rw [ih (t + 1) hlt (by omega)]
        exact augMaxGreedyRule_spec M T t s η
      · rw [augPolicyEvalDP_ge M _ t le_rfl, augMaxOptDP_ge M t le_rfl]
  by_cases ht : t ≤ T
  · exact hdesc (T - t) t ht le_rfl s η
  · have hge : T ≤ t := Nat.le_of_not_le ht
    rw [augPolicyEvalDP_ge M _ T hge, augMaxOptDP_ge M T hge]

/-- Backward dynamic programming solves $\tilde{\mathcal{M}}_4$: `augMaxOptDP M T 0 s₀ η₀`
equals `augMaxOptValue M T s₀ η₀`, attained by `augMaxGreedyRule M T`. -/
theorem augMaxDP_opt (M : FiniteMDP S A) (T : ℕ) (s₀ : S) (η₀ : ℝ) :
    augPolicyValue M T (augMaxGreedyRule M T).toAugPolicy s₀ η₀ = augMaxOptDP M T 0 s₀ η₀ ∧
      augMaxOptValue M T s₀ η₀ = augMaxOptDP M T 0 s₀ η₀ := by
  have hgreedy : augPolicyValue M T (augMaxGreedyRule M T).toAugPolicy s₀ η₀ =
      augMaxOptDP M T 0 s₀ η₀ := by
    rw [augPolicyValue_def, AugDMPolicy.toAugPolicy_def, augDP_eval]
    exact augPolicyEvalDP_augMaxGreedyRule_eq_augMaxOptDP M T 0 s₀ η₀
  have hopt : augMaxOptValue M T s₀ η₀ = augMaxOptDP M T 0 s₀ η₀ := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, ⟨(augMaxGreedyRule M T).toAugPolicy, rfl⟩⟩ ?_
      rintro _ ⟨u, rfl⟩
      dsimp only
      rw [augPolicyValue_def]
      exact augPolicyValueFrom_le_augMaxOptDP M u T 0 (AugHistory.nil s₀ η₀)
    · rw [← hgreedy]
      refine le_csSup ⟨augMaxOptDP M T 0 s₀ η₀, ?_⟩ ⟨(augMaxGreedyRule M T).toAugPolicy, rfl⟩
      rintro _ ⟨u, rfl⟩
      dsimp only
      rw [augPolicyValue_def]
      exact augPolicyValueFrom_le_augMaxOptDP M u T 0 (AugHistory.nil s₀ η₀)
  exact ⟨hgreedy, hopt⟩

/-- The optimal value `augMaxOptValue M T s₀ η₀` of the augmented maximization MDP
$\tilde{\mathcal{M}}_4$ is attained by a deterministic Markov policy and equals the maximum over
$\tilde{\mathcal{U}}^{\mathrm{DM}}$. -/
theorem isGreatest_augPolicyValue_DM (M : FiniteMDP S A) (T : ℕ) (s₀ : S) (η₀ : ℝ) :
    IsGreatest (Set.range fun u : AugDMPolicy M ↦ augPolicyValue M T u.toAugPolicy s₀ η₀)
      (augMaxOptValue M T s₀ η₀) := by
  refine ⟨⟨augMaxGreedyRule M T,
    (augMaxDP_opt M T s₀ η₀).1.trans (augMaxDP_opt M T s₀ η₀).2.symm⟩, ?_⟩
  rintro _ ⟨u, rfl⟩
  dsimp only
  rw [(augMaxDP_opt M T s₀ η₀).2, augPolicyValue_def]
  exact augPolicyValueFrom_le_augMaxOptDP M u.toAugPolicy T 0 (AugHistory.nil s₀ η₀)

/-- `augMaxOptValue M T s₀ η₀` equals the supremum of $V_0^{\tilde{u}}(s_0, \lambda_0)$ over
deterministic Markov policies $\tilde{u} \in \tilde{\mathcal{U}}^{\mathrm{DM}}$. -/
theorem augMaxOptValue_eq_sSup_DM (M : FiniteMDP S A) (T : ℕ) (s₀ : S) (η₀ : ℝ) :
    augMaxOptValue M T s₀ η₀ =
      sSup (Set.range fun u : AugDMPolicy M ↦ augPolicyValue M T u.toAugPolicy s₀ η₀) :=
  (isGreatest_augPolicyValue_DM M T s₀ η₀).csSup_eq.symm

/-- Value equivalence $F^*(s_0, \lambda_0) = V_0^*(s_0, \lambda_0)$ for $\hat{\mathcal{M}}_4$
and $\tilde{\mathcal{M}}_4$, with deterministic history-dependent attainment. -/
theorem horizonProbMax_eq_augMaxOptValue_and_attained (M : FiniteMDP S A) (T : ℕ)
    (s₀ : S) (η₀ : ℝ) :
    M.horizonProbMaxOpt T s₀ η₀ = augMaxOptValue M T s₀ η₀ ∧
      ∀ uTilde : AugDMPolicy M,
        (∀ s η, augPolicyValue M T uTilde.toAugPolicy s η = augMaxOptValue M T s η) →
        M.horizonCdf T (augDMToDH uTilde η₀).toRHPolicy s₀ η₀ = M.horizonProbMaxOpt T s₀ η₀ := by
  have hle1 : augMaxOptValue M T s₀ η₀ ≤ M.horizonProbMaxOpt T s₀ η₀ := by
    refine csSup_le ⟨augPolicyValue M T (augMaxGreedyRule M T).toAugPolicy s₀ η₀, _, rfl⟩ ?_
    rintro _ ⟨u, rfl⟩
    dsimp only
    rw [← horizonCdf_toRHPolicy_eq_augPolicyValue]
    exact M.le_horizonProbMaxOpt T s₀ η₀ (u.toRHPolicy η₀)
  have hle2 : M.horizonProbMaxOpt T s₀ η₀ ≤ augMaxOptValue M T s₀ η₀ := by
    refine csSup_le ⟨M.horizonCdf T (Classical.arbitrary (RHPolicy M)) s₀ η₀, _, rfl⟩ ?_
    rintro _ ⟨u, rfl⟩
    dsimp only
    rw [horizonCdf_eq_augPolicyValue_lift]
    exact le_csSup ⟨1, by
      rintro _ ⟨v, rfl⟩
      dsimp only
      rw [← horizonCdf_toRHPolicy_eq_augPolicyValue]
      exact M.horizonCdf_le_one T _ s₀ η₀⟩ ⟨u.toAugPolicy, rfl⟩
  have heq : M.horizonProbMaxOpt T s₀ η₀ = augMaxOptValue M T s₀ η₀ := le_antisymm hle2 hle1
  refine ⟨heq, fun uTilde huTilde ↦ ?_⟩
  rw [horizonCdf_augDMToDH_eq_augPolicyValue, huTilde s₀ η₀, heq]

/-- Canonical deterministic history-dependent policy attaining $F^*(s_0, \lambda_0)$ for
$\hat{\mathcal{M}}_4(\lambda_0)$. -/
theorem horizonProbMax_attained_by_DH (M : FiniteMDP S A) (T : ℕ) (s₀ : S) (η₀ : ℝ) :
    ∃ uStar : DHPolicy M,
      M.horizonCdf T uStar.toRHPolicy s₀ η₀ = M.horizonProbMaxOpt T s₀ η₀ ∧
      ∀ u : RHPolicy M,
        M.horizonCdf T u s₀ η₀ ≤ M.horizonCdf T uStar.toRHPolicy s₀ η₀ := by
  let uStar := augDMToDH (augMaxGreedyRule M T) η₀
  have heq : M.horizonCdf T uStar.toRHPolicy s₀ η₀ = M.horizonProbMaxOpt T s₀ η₀ :=
    (horizonProbMax_eq_augMaxOptValue_and_attained M T s₀ η₀).2 (augMaxGreedyRule M T)
      (fun s η ↦ (augMaxDP_opt M T s η).1.trans (augMaxDP_opt M T s η).2.symm)
  exact ⟨uStar, heq, fun u ↦ (M.le_horizonProbMaxOpt T s₀ η₀ u).trans heq.symm.le⟩

/-- Nonemptiness witness for the threshold filter defining `horizonMinLamStar M T hα s₀`. -/
lemma horizonVaRMin_equiv_exists_mem (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (s₀ : S)
    [DecidablePred fun η ↦ α ≤ augMaxOptValue M T s₀ η] :
    ((horizonRewardSupport M T).filter fun η ↦ α ≤ augMaxOptValue M T s₀ η).Nonempty := by
  have : Nonempty S := ⟨s₀⟩
  let Λ₀ := horizonRewardSupport M T
  let maxR := Λ₀.max' (horizonRewardSupport_nonempty M T)
  refine ⟨maxR, Finset.mem_filter.mpr ⟨Λ₀.max'_mem (horizonRewardSupport_nonempty M T), ?_⟩⟩
  obtain ⟨uStar, heq, _⟩ := horizonProbMax_attained_by_DH M T s₀ maxR
  rw [← (horizonProbMax_eq_augMaxOptValue_and_attained M T s₀ maxR).1, ← heq]
  have hle : M.horizonVaR T α uStar.toRHPolicy s₀ ≤ maxR :=
    Λ₀.le_max' _ (M.horizonVaR_mem_horizonRewardSupport T hα uStar.toRHPolicy s₀)
  exact (M.horizonVaR_le_iff T hα uStar.toRHPolicy s₀ maxR).mp hle

/-- Canonical threshold $\lambda^* = \min\{\lambda_0 \in \Lambda_0 : V_0^*(s_0, \lambda_0) \ge
\alpha\}$ for $\mathcal{M}_4$ at initial state `s₀`. -/
noncomputable def horizonMinLamStar (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (s₀ : S) : ℝ := by
  classical
  exact ((horizonRewardSupport M T).filter fun η ↦ α ≤ augMaxOptValue M T s₀ η).min'
    (horizonVaRMin_equiv_exists_mem M T hα s₀)

/-- Unfolding formula for `horizonMinLamStar`. -/
lemma horizonMinLamStar_def (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (s₀ : S) :
    horizonMinLamStar M T hα s₀ = by
      classical
      exact ((horizonRewardSupport M T).filter fun η ↦ α ≤ augMaxOptValue M T s₀ η).min'
        (horizonVaRMin_equiv_exists_mem M T hα s₀) := rfl

/-- Reformulation of `horizonMinLamStar M T hα s₀` in terms of the maximum over deterministic
Markov policies `AugDMPolicy M`. -/
lemma horizonMinLamStar_eq_min'_DM (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (s₀ : S)
    [DecidablePred fun η ↦ α ≤
      sSup (Set.range fun u : AugDMPolicy M ↦ augPolicyValue M T u.toAugPolicy s₀ η)] :
    horizonMinLamStar M T hα s₀ =
      ((horizonRewardSupport M T).filter fun η ↦
        α ≤ sSup (Set.range fun u : AugDMPolicy M ↦ augPolicyValue M T u.toAugPolicy s₀ η)).min'
        (by
          simpa [← augMaxOptValue_eq_sSup_DM] using
            horizonVaRMin_equiv_exists_mem M T hα s₀) := by
  classical
  rw [horizonMinLamStar_def]
  congr 1
  ext η
  simp [augMaxOptValue_eq_sSup_DM]

/-- Pointwise optimization equivalence at fixed initial state `s₀`:
$\mathrm{VaR}^*(s_0) = \mathrm{horizonMinLamStar}$, and any optimal deterministic Markov policy
$\tilde{u}^*$ of $\tilde{\mathcal{M}}_4$ induces a policy `augDMToDH uTilde lamStar` optimal for
$\mathcal{M}_4$ at initial state `s₀`. -/
theorem horizonVaRMin_equiv_at (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (s₀ : S) :
    let lamStar := horizonMinLamStar M T hα s₀
    M.horizonMinVaR T α s₀ = lamStar ∧
      ∀ uTilde : AugDMPolicy M,
        (∀ s η, augPolicyValue M T uTilde.toAugPolicy s η = augMaxOptValue M T s η) →
        M.horizonVaR T α (augDMToDH uTilde lamStar).toRHPolicy s₀ =
          M.horizonMinVaR T α s₀ := by
  classical
  have : Nonempty S := ⟨s₀⟩
  dsimp only
  let Λ₀ := horizonRewardSupport M T
  have hΛ_ne := horizonVaRMin_equiv_exists_mem M T hα s₀
  let lamStar := horizonMinLamStar M T hα s₀
  have hlamStar_def :
      lamStar = (Λ₀.filter fun η ↦ α ≤ augMaxOptValue M T s₀ η).min' hΛ_ne := by
    dsimp only [lamStar, Λ₀]
    rw [horizonMinLamStar_def]
  have hlamStar_prob : α ≤ augMaxOptValue M T s₀ lamStar := by
    rw [hlamStar_def]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hΛ_ne)).2
  have hge_all : ∀ u : RHPolicy M, lamStar ≤ M.horizonVaR T α u s₀ := fun u ↦ by
    rw [hlamStar_def]
    have hmem : M.horizonVaR T α u s₀ ∈ Λ₀ :=
      M.horizonVaR_mem_horizonRewardSupport T hα u s₀
    have hprob_u : α ≤ M.horizonCdf T u s₀ (M.horizonVaR T α u s₀) :=
      (M.horizonVaR_le_iff T hα u s₀ _).mp le_rfl
    have hprob_max : α ≤ augMaxOptValue M T s₀ (M.horizonVaR T α u s₀) :=
      (horizonProbMax_eq_augMaxOptValue_and_attained M T s₀ _).1 ▸
        (hprob_u.trans (M.le_horizonProbMaxOpt T s₀ _ u))
    exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hmem, hprob_max⟩)
  have hle_opt : lamStar ≤ M.horizonMinVaR T α s₀ := by
    refine le_csInf ⟨M.horizonVaR T α (Classical.arbitrary (RHPolicy M)) s₀, _, rfl⟩ ?_
    rintro _ ⟨u, rfl⟩
    dsimp only
    exact hge_all u
  have hDH_opt : ∀ uTilde : AugDMPolicy M,
      (∀ s η, augPolicyValue M T uTilde.toAugPolicy s η = augMaxOptValue M T s η) →
      M.horizonVaR T α (augDMToDH uTilde lamStar).toRHPolicy s₀ ≤ lamStar := by
    intro uTilde huTilde
    have h1 : M.horizonCdf T (augDMToDH uTilde lamStar).toRHPolicy s₀ lamStar =
        M.horizonProbMaxOpt T s₀ lamStar :=
      (horizonProbMax_eq_augMaxOptValue_and_attained M T s₀ lamStar).2 uTilde huTilde
    have h2 : M.horizonProbMaxOpt T s₀ lamStar = augMaxOptValue M T s₀ lamStar :=
      (horizonProbMax_eq_augMaxOptValue_and_attained M T s₀ lamStar).1
    have hprob : α ≤ M.horizonCdf T (augDMToDH uTilde lamStar).toRHPolicy s₀ lamStar := by
      rw [h1, h2]
      exact hlamStar_prob
    exact (M.horizonVaR_le_iff T hα (augDMToDH uTilde lamStar).toRHPolicy s₀ lamStar).mpr hprob
  have hgreedy_spec : ∀ s η,
      augPolicyValue M T (augMaxGreedyRule M T).toAugPolicy s η = augMaxOptValue M T s η :=
    fun s η ↦ (augMaxDP_opt M T s η).1.trans (augMaxDP_opt M T s η).2.symm
  have hopt_le : M.horizonMinVaR T α s₀ ≤ lamStar :=
    (M.horizonMinVaR_le_horizonVaR T hα _ s₀).trans (hDH_opt (augMaxGreedyRule M T) hgreedy_spec)
  have hEq : M.horizonMinVaR T α s₀ = lamStar := le_antisymm hopt_le hle_opt
  refine ⟨hEq, fun uTilde huTilde ↦ ?_⟩
  rw [hEq]
  exact le_antisymm (hDH_opt uTilde huTilde) (hge_all _)

/-- Optimization equivalence between finite-horizon VaR minimization MDP $\mathcal{M}_4$ and
augmented maximization MDP $\tilde{\mathcal{M}}_4$:
- $\mathrm{VaR}^*(s_0) = \min\{\lambda_0 \in \Lambda_0 : \max_{\tilde{u} \in
  \tilde{\mathcal{U}}^{\mathrm{DM}}} V_0^{\tilde{u}}(s_0, \lambda_0) \ge \alpha\}$ for all
  $s_0 \in \mathcal{S}$;
- if $\tilde{u}^* \in \tilde{\mathcal{U}}^{\mathrm{DM}}$ is optimal for
  $\tilde{\mathcal{M}}_4$, then $u^* := \mathrm{augDMToDHByInit}(\tilde{u}^*,
  s_0 \mapsto \mathrm{VaR}^*(s_0)) \in \mathcal{U}^{\mathrm{DH}}$ is globally optimal for
  $\mathcal{M}_4$ across every initial state $s_0 \in \mathcal{S}$. -/
theorem horizonVaRMin_equiv (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    (∀ s₀ : S, M.horizonMinVaR T α s₀ = horizonMinLamStar M T hα s₀) ∧
      ∀ uTilde : AugDMPolicy M,
        (∀ s η, augPolicyValue M T uTilde.toAugPolicy s η = augMaxOptValue M T s η) →
        let uStar := augDMToDHByInit uTilde fun s₀ ↦ M.horizonMinVaR T α s₀
        ∀ s₀ : S, M.horizonVaR T α uStar.toRHPolicy s₀ = M.horizonMinVaR T α s₀ := by
  dsimp only
  refine ⟨fun s₀ ↦ (horizonVaRMin_equiv_at M T hα s₀).1, fun uTilde huTilde s₀ ↦ ?_⟩
  have hEq := (horizonVaRMin_equiv_at M T hα s₀).1
  have hPt := (horizonVaRMin_equiv_at M T hα s₀).2 uTilde huTilde
  rw [← hEq] at hPt
  rw [horizonVaR_augDMToDHByInit_eq]
  exact hPt

/-- Existence of a deterministic history-dependent optimal policy at initial state `s₀` for
$\mathcal{M}_4$. -/
theorem exists_dhPolicy_horizonVaR_eq_horizonMinVaR (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (s₀ : S) :
    ∃ uStar : DHPolicy M,
      M.horizonVaR T α uStar.toRHPolicy s₀ = M.horizonMinVaR T α s₀ := by
  have hThm := horizonVaRMin_equiv_at M T hα s₀
  dsimp only at hThm
  refine ⟨augDMToDH (augMaxGreedyRule M T) (horizonMinLamStar M T hα s₀), ?_⟩
  exact hThm.2 (augMaxGreedyRule M T) fun s η ↦
    (augMaxDP_opt M T s η).1.trans (augMaxDP_opt M T s η).2.symm

/-- Global existence of a single deterministic history-dependent policy simultaneously attaining
`M.horizonMinVaR T α s₀` at every initial state `s₀ : S` ($\mathcal{M}_4$). -/
theorem exists_dhPolicy_horizonVaR_eq_horizonMinVaR_forall (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ uStar : DHPolicy M,
      ∀ s₀ : S, M.horizonVaR T α uStar.toRHPolicy s₀ = M.horizonMinVaR T α s₀ := by
  have hThm := horizonVaRMin_equiv M T hα
  dsimp only at hThm
  refine ⟨augDMToDHByInit (augMaxGreedyRule M T) fun s₀ ↦ M.horizonMinVaR T α s₀, ?_⟩
  exact hThm.2 (augMaxGreedyRule M T) fun s η ↦
    (augMaxDP_opt M T s η).1.trans (augMaxDP_opt M T s η).2.symm

/-- Policy improvement rule for $\mathcal{M}_4$: given $u, u' \in \mathcal{U}^{\mathrm{DH}}$, if
$F^{u'}(s_0, \mathrm{VaR}^u_-(s_0, \Lambda_0)) \ge \alpha$, then
$\mathrm{VaR}^{u'}(s_0) < \mathrm{VaR}^u(s_0)$. -/
theorem horizonVaRMin_policyImprove (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u u' : DHPolicy M) (s₀ : S)
    (himp : α ≤ M.horizonCdf T u'.toRHPolicy s₀
      (leftPred (horizonRewardSupport M T) (M.horizonVaR T α u.toRHPolicy s₀))) :
    M.horizonVaR T α u'.toRHPolicy s₀ < M.horizonVaR T α u.toRHPolicy s₀ :=
  ((M.horizonVaR_le_iff T hα u'.toRHPolicy s₀ _).mpr himp).trans_lt
    (leftPred_lt (horizonRewardSupport M T) (M.horizonVaR T α u.toRHPolicy s₀))

/-- Pointwise necessary and sufficient optimality condition at initial state `s₀`: $u^*$ attains
`M.horizonMinVaR T α s₀` iff
$F^*(s_0, \mathrm{VaR}^{u^*}_-(s_0, \Lambda_0)) < \alpha$. -/
theorem horizonVaRMin_opt_iff_at (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (uStar : DHPolicy M) (s₀ : S) :
    M.horizonVaR T α uStar.toRHPolicy s₀ = M.horizonMinVaR T α s₀ ↔
      M.horizonProbMaxOpt T s₀
        (leftPred (horizonRewardSupport M T) (M.horizonVaR T α uStar.toRHPolicy s₀)) < α := by
  constructor
  · intro hopt
    obtain ⟨uMax, huMax_eq, _⟩ := horizonProbMax_attained_by_DH M T s₀
      (leftPred (horizonRewardSupport M T) (M.horizonVaR T α uStar.toRHPolicy s₀))
    rw [← huMax_eq]
    by_contra hge
    rw [not_lt] at hge
    have himp := horizonVaRMin_policyImprove M T hα uStar uMax s₀ hge
    have hle := M.horizonMinVaR_le_horizonVaR T hα uMax.toRHPolicy s₀
    linarith
  · intro hlt
    refine le_antisymm ?_ (M.horizonMinVaR_le_horizonVaR T hα uStar.toRHPolicy s₀)
    obtain ⟨uOpt, huOpt⟩ := exists_dhPolicy_horizonVaR_eq_horizonMinVaR M T hα s₀
    rw [← huOpt]
    have hFuOpt :
        M.horizonCdf T uOpt.toRHPolicy s₀
          (leftPred (horizonRewardSupport M T) (M.horizonVaR T α uStar.toRHPolicy s₀)) < α :=
      (M.le_horizonProbMaxOpt T s₀ _ uOpt.toRHPolicy).trans_lt hlt
    by_contra hlt'
    rw [not_le] at hlt'
    have hmem : M.horizonVaR T α uOpt.toRHPolicy s₀ ∈ horizonRewardSupport M T :=
      M.horizonVaR_mem_horizonRewardSupport T hα uOpt.toRHPolicy s₀
    have hle_pred := (le_leftPred_iff hmem).mpr hlt'
    have hge_alpha := (M.horizonVaR_le_iff T hα uOpt.toRHPolicy s₀ _).mp hle_pred
    exact hFuOpt.not_ge hge_alpha

/-- Necessary and sufficient global optimality condition for $\mathcal{M}_4$: a policy
$u^* \in \mathcal{U}^{\mathrm{DH}}$ is optimal for $\mathcal{M}_4$ at every initial state
$s_0 \in \mathcal{S}$ if and only if
$F^*(s_0, \mathrm{VaR}^{u^*}_-(s_0, \Lambda_0)) < \alpha$ for all $s_0 \in \mathcal{S}$. -/
theorem horizonVaRMin_opt_iff (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (uStar : DHPolicy M) :
    (∀ s₀ : S, M.horizonVaR T α uStar.toRHPolicy s₀ = M.horizonMinVaR T α s₀) ↔
      ∀ s₀ : S, M.horizonProbMaxOpt T s₀
        (leftPred (horizonRewardSupport M T) (M.horizonVaR T α uStar.toRHPolicy s₀)) < α :=
  forall_congr' fun s₀ ↦ horizonVaRMin_opt_iff_at M T hα uStar s₀

/-- Policy-improvement step for finite-horizon VaR minimization $\mathcal{M}_4$. -/
noncomputable def horizonVaRMinPiStep (M : FiniteMDP S A) (T : ℕ) (α : ℝ) (s₀ : S)
    (u : DHPolicy M) : DHPolicy M := by
  classical
  let q := leftPred (horizonRewardSupport M T) (M.horizonVaR T α u.toRHPolicy s₀)
  let u' := augDMToDH (augMaxGreedyRule M T) q
  exact if α ≤ augMaxOptDP M T 0 s₀ q then u' else u

/-- Unfolding formula for `horizonVaRMinPiStep`. -/
lemma horizonVaRMinPiStep_def (M : FiniteMDP S A) (T : ℕ) (α : ℝ) (s₀ : S)
    (u : DHPolicy M) :
    horizonVaRMinPiStep M T α s₀ u = by
      classical
      let q := leftPred (horizonRewardSupport M T) (M.horizonVaR T α u.toRHPolicy s₀)
      let u' := augDMToDH (augMaxGreedyRule M T) q
      exact if α ≤ augMaxOptDP M T 0 s₀ q then u' else u := rfl

/-- Sequence of policies generated by finite-horizon VaR minimization policy iteration for
$\mathcal{M}_4$. -/
noncomputable def horizonVaRMinPiTrace (M : FiniteMDP S A) (T : ℕ) (α : ℝ) (s₀ : S)
    (u₀ : DHPolicy M) : ℕ → DHPolicy M
  | 0 => u₀
  | k + 1 => horizonVaRMinPiStep M T α s₀ (horizonVaRMinPiTrace M T α s₀ u₀ k)

@[simp]
lemma horizonVaRMinPiTrace_zero (M : FiniteMDP S A) (T : ℕ) (α : ℝ) (s₀ : S)
    (u₀ : DHPolicy M) : horizonVaRMinPiTrace M T α s₀ u₀ 0 = u₀ := rfl

@[simp]
lemma horizonVaRMinPiTrace_succ (M : FiniteMDP S A) (T : ℕ) (α : ℝ) (s₀ : S)
    (u₀ : DHPolicy M) (k : ℕ) :
    horizonVaRMinPiTrace M T α s₀ u₀ (k + 1) =
      horizonVaRMinPiStep M T α s₀ (horizonVaRMinPiTrace M T α s₀ u₀ k) := rfl

/-- If the stopping condition fails at step `k`, finite-horizon VaR minimization policy iteration
strictly decreases `horizonVaR`. -/
theorem horizonVaRMinPiTrace_strict_improve (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (s₀ : S) (u₀ : DHPolicy M) (k : ℕ)
    (hnot : α ≤ M.horizonProbMaxOpt T s₀
      (leftPred (horizonRewardSupport M T)
        (M.horizonVaR T α (horizonVaRMinPiTrace M T α s₀ u₀ k).toRHPolicy s₀))) :
    M.horizonVaR T α (horizonVaRMinPiTrace M T α s₀ u₀ (k + 1)).toRHPolicy s₀ <
      M.horizonVaR T α (horizonVaRMinPiTrace M T α s₀ u₀ k).toRHPolicy s₀ := by
  classical
  set uk := horizonVaRMinPiTrace M T α s₀ u₀ k
  set q := leftPred (horizonRewardSupport M T) (M.horizonVaR T α uk.toRHPolicy s₀)
  set u' := augDMToDH (augMaxGreedyRule M T) q
  have hdp : augMaxOptDP M T 0 s₀ q = M.horizonProbMaxOpt T s₀ q := by
    rw [← (augMaxDP_opt M T s₀ q).2,
      (horizonProbMax_eq_augMaxOptValue_and_attained M T s₀ q).1]
  have hge_dp : α ≤ augMaxOptDP M T 0 s₀ q := hdp ▸ hnot
  have hcdf_eq : M.horizonCdf T u'.toRHPolicy s₀ q = M.horizonProbMaxOpt T s₀ q :=
    (horizonProbMax_eq_augMaxOptValue_and_attained M T s₀ q).2 (augMaxGreedyRule M T)
      fun s η ↦ (augMaxDP_opt M T s η).1.trans (augMaxDP_opt M T s η).2.symm
  have hge_cdf : α ≤ M.horizonCdf T u'.toRHPolicy s₀ q := hcdf_eq ▸ hnot
  have hstep : horizonVaRMinPiTrace M T α s₀ u₀ (k + 1) = u' := by
    rw [horizonVaRMinPiTrace_succ, horizonVaRMinPiStep_def]
    dsimp only [uk, q, u']
    exact ite_eq_left hge_dp
  rw [hstep]
  exact horizonVaRMin_policyImprove M T hα uk u' s₀ hge_cdf

/-- Finite-step convergence of finite-horizon VaR minimization policy iteration for $\mathcal{M}_4$
at initial state `s₀`. -/
theorem horizonVaRMin_pi_terminates_optimal (M : FiniteMDP S A) (T : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (s₀ : S) (u₀ : DHPolicy M) :
    ∃ n ≤ Fintype.card (FiniteDHPolicy M T),
      M.horizonProbMaxOpt T s₀
        (leftPred (horizonRewardSupport M T)
          (M.horizonVaR T α (horizonVaRMinPiTrace M T α s₀ u₀ n).toRHPolicy s₀)) < α ∧
      M.horizonVaR T α (horizonVaRMinPiTrace M T α s₀ u₀ n).toRHPolicy s₀ =
        M.horizonMinVaR T α s₀ := by
  by_contra hno
  push Not at hno
  have hfail : ∀ k ≤ Fintype.card (FiniteDHPolicy M T),
      α ≤ M.horizonProbMaxOpt T s₀
        (leftPred (horizonRewardSupport M T)
          (M.horizonVaR T α (horizonVaRMinPiTrace M T α s₀ u₀ k).toRHPolicy s₀)) :=
      fun k hk ↦ by
    by_contra hlt
    rw [not_le] at hlt
    have hopt := (horizonVaRMin_opt_iff_at M T hα
      (horizonVaRMinPiTrace M T α s₀ u₀ k) s₀).mpr hlt
    exact (hno k hk hlt) hopt
  have hmono : ∀ i j : ℕ, i < j → j ≤ Fintype.card (FiniteDHPolicy M T) →
      M.horizonVaR T α (horizonVaRMinPiTrace M T α s₀ u₀ j).toRHPolicy s₀ <
        M.horizonVaR T α (horizonVaRMinPiTrace M T α s₀ u₀ i).toRHPolicy s₀ := by
    intro i j hij hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    subst hd
    clear hij
    induction d with
    | zero => exact horizonVaRMinPiTrace_strict_improve M T hα s₀ u₀ i (hfail i (by omega))
    | succ m ih =>
      exact (horizonVaRMinPiTrace_strict_improve M T hα s₀ u₀ (i + m + 1)
        (hfail _ (by omega))).trans (ih (by omega))
  let f : Fin (Fintype.card (FiniteDHPolicy M T) + 1) → FiniteDHPolicy M T :=
    fun i ↦ fun t h ↦
      ⟨(horizonVaRMinPiTrace M T α s₀ u₀ i.1).decide t.1 h,
        (horizonVaRMinPiTrace M T α s₀ u₀ i.1).mem_adm t.1 h⟩
  have hinj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have hval := hmono i.1 j.1 hlt (Nat.lt_succ_iff.mp j.2)
      have hcongr : ∀ t < T, ∀ h : History S A t,
          (horizonVaRMinPiTrace M T α s₀ u₀ j.1).decide t h =
            (horizonVaRMinPiTrace M T α s₀ u₀ i.1).decide t h := fun t ht h ↦ by
        have htij := congrFun (congrFun hij.symm ⟨t, ht⟩) h
        simpa [f] using congrArg Subtype.val htij
      rw [horizonVaR_congr_lt M T hα hcongr s₀] at hval
      exact absurd hval (lt_irrefl _)
    · exact Fin.ext heq
    · have hval := hmono j.1 i.1 hgt (Nat.lt_succ_iff.mp i.2)
      have hcongr : ∀ t < T, ∀ h : History S A t,
          (horizonVaRMinPiTrace M T α s₀ u₀ j.1).decide t h =
            (horizonVaRMinPiTrace M T α s₀ u₀ i.1).decide t h := fun t ht h ↦ by
        have htji := congrFun (congrFun hij.symm ⟨t, ht⟩) h
        simpa [f] using congrArg Subtype.val htji
      rw [horizonVaR_congr_lt M T hα hcongr s₀] at hval
      exact absurd hval (lt_irrefl _)
  have hcard := Fintype.card_le_of_injective f hinj
  simp at hcard

end FiniteHorizonMinimization

end Papers.arxiv_2507_22355
