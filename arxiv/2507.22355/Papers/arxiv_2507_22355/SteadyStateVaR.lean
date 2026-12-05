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

public import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost
public import Papers.arxiv_2507_22355.MDPModel
public import Papers.arxiv_2507_22355.Preliminaries

/-!
# Maximization of Steady-State VaR MDPs ($\mathcal{M}_1$)

Formalization of Sections 2.3 and 3 (ergodicity assumption for randomized stationary policies,
limiting state-action distribution $\pi^u(s, a)$, steady-state reward $R^u_\infty$, steady-state
Value-at-Risk $\mathrm{VaR}^u$ and $\mathrm{VaR}^*$, auxiliary probabilistic minimization MDP
$\hat{\mathcal{M}}_1(\lambda)$ and its long-run average MDP equivalence, deterministic
attainment of $F^*(\lambda)$, optimization equivalence Theorem 1, policy improvement rule
Theorem 2, optimality condition Theorem 3, and finite-step policy iteration Algorithm 1 /
Theorem 4) of Li Xia and Jinyan Pan, *Markov Decision Processes with Value-at-Risk Criterion*
(`arXiv:2507.22355`).

## Main declarations

- `Papers.«arxiv-2507.22355».FiniteMDP.IsErgodic`: standing ergodicity assumption (every
  `u : RSPolicy M` induces an irreducible, aperiodic Markov matrix `M.policyMatrix u`).
- `Papers.«arxiv-2507.22355».FiniteMDP.steadyStateDist`,
  `Papers.«arxiv-2507.22355».FiniteMDP.steadyStateActionDist`,
  `Papers.«arxiv-2507.22355».tendsto_trajProb_state_action`: steady-state distribution
  $\pi^u(s, a)$ and convergence $\mathbb{P}_{s_0}^u(S_t = s, A_t = a) \to \pi^u(s, a)$.
- `Papers.«arxiv-2507.22355».FiniteMDP.steadyCdf`, `steadyVaR`, `steadyOptimalVaR`:
  $F^u(\lambda)$, $\mathrm{VaR}^u$, and $\mathrm{VaR}^*$ for $\mathcal{M}_1$.
- `Papers.«arxiv-2507.22355».FiniteMDP.steadyProbMinOpt`,
  `Papers.«arxiv-2507.22355».steadyProbMin_attained_by_DS`: auxiliary probabilistic minimization
  MDP $\hat{\mathcal{M}}_1(\lambda)$, average-MDP identification via `UnichainAverageCost`,
  and deterministic stationary attainment $F^*(\lambda) = \min_{u \in \mathcal{U}^{\mathrm{DS}}}
  F^u(\lambda)$.
- `Papers.«arxiv-2507.22355».steadyVaRMax_equiv`, `steadyVaRMax_policyImprove`,
  `steadyVaRMax_opt_iff`, `steadyVaRMaxPiStep`, `steadyVaRMaxPiTrace`,
  `steadyVaRMax_pi_terminates_optimal`: Theorems 1–4 and Algorithm 1.

## Source correspondence

- `VaR_MDP_v11.tex`, Section 2.3 (lines 642–685) and Section 3
  (lines 758–1163): `IsErgodic`, `steadyStateActionDist`, `steadyVaR`, `steadyOptimalVaR`,
  `steadyProbMinOpt`, `steadyVaRMax_equiv`, `steadyVaRMax_policyImprove`, `steadyVaRMax_opt_iff`,
  `steadyVaRMaxPiTrace`, `steadyVaRMax_pi_terminates_optimal`.
-/

@[expose] public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory Topology
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2507_22355

section SteadyStateDefinitions

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Standing ergodicity assumption: every randomized stationary policy
$u \in \mathcal{U}^{\mathrm{RS}}$ induces an irreducible and aperiodic transition matrix
`M.policyMatrix u` on a nonempty state space `S`. -/
def FiniteMDP.IsErgodic (M : FiniteMDP S A) : Prop :=
  Nonempty S ∧ ∀ u : RSPolicy M,
    (M.policyMatrix u).IsIrreducible ∧ (M.policyMatrix u).IsAperiodic

/-- Definitional equality for `FiniteMDP.IsErgodic`. -/
lemma FiniteMDP.isErgodic_def (M : FiniteMDP S A) :
    M.IsErgodic = (Nonempty S ∧ ∀ u : RSPolicy M,
      (M.policyMatrix u).IsIrreducible ∧ (M.policyMatrix u).IsAperiodic) := rfl

/-- Characterization of `FiniteMDP.IsErgodic`. -/
@[simp, grind =]
lemma FiniteMDP.isErgodic_iff (M : FiniteMDP S A) :
    M.IsErgodic ↔ Nonempty S ∧ ∀ u : RSPolicy M,
      (M.policyMatrix u).IsIrreducible ∧ (M.policyMatrix u).IsAperiodic := Iff.rfl

/-- An ergodic finite MDP has a nonempty state space. -/
lemma FiniteMDP.IsErgodic.nonempty {M : FiniteMDP S A} (hE : M.IsErgodic) : Nonempty S :=
  hE.1

/-- Under `M.IsErgodic`, every randomized stationary policy induces an irreducible matrix. -/
lemma FiniteMDP.IsErgodic.isIrreducible {M : FiniteMDP S A} (hE : M.IsErgodic)
    (u : RSPolicy M) : (M.policyMatrix u).IsIrreducible :=
  (hE.2 u).1

/-- Under `M.IsErgodic`, every randomized stationary policy induces an aperiodic matrix. -/
lemma FiniteMDP.IsErgodic.isAperiodic {M : FiniteMDP S A} (hE : M.IsErgodic)
    (u : RSPolicy M) : (M.policyMatrix u).IsAperiodic :=
  (hE.2 u).2

/-- Under `M.IsErgodic`, every stationary policy matrix `M.policyMatrix u` is unichain. -/
theorem FiniteMDP.IsErgodic.isUnichain {M : FiniteMDP S A} (hE : M.IsErgodic)
    (u : RSPolicy M) : (M.policyMatrix u).IsUnichain :=
  have := hE.nonempty
  (hE.isIrreducible u).isUnichain (isStochasticMatrix_policyMatrix M u)

/-- Unique stationary state distribution of `u : RSPolicy M` under `M.IsErgodic`. -/
noncomputable def FiniteMDP.steadyStateDist {M : FiniteMDP S A} (hE : M.IsErgodic)
    (u : RSPolicy M) : S → ℝ :=
  (hE.isUnichain u).stationary

/-- Unfolding formula for `FiniteMDP.steadyStateDist`. -/
lemma FiniteMDP.steadyStateDist_def {M : FiniteMDP S A} (hE : M.IsErgodic)
    (u : RSPolicy M) :
    M.steadyStateDist hE u = (hE.isUnichain u).stationary := rfl

/-- `M.steadyStateDist hE u` is a probability distribution on `S`. -/
theorem FiniteMDP.isProbDist_steadyStateDist {M : FiniteMDP S A} (hE : M.IsErgodic)
    (u : RSPolicy M) : IsProbDist (M.steadyStateDist hE u) :=
  (hE.isUnichain u).isProbDist_stationary

/-- `M.steadyStateDist hE u` is stationary for `M.policyMatrix u`. -/
theorem FiniteMDP.isStationaryMeasure_steadyStateDist {M : FiniteMDP S A} (hE : M.IsErgodic)
    (u : RSPolicy M) : IsStationaryMeasure (M.policyMatrix u) (M.steadyStateDist hE u) :=
  (hE.isUnichain u).isStationaryMeasure_stationary

/-- Limiting joint state-action distribution $\pi^u(s, a) := \pi^u(s) u(a \mid s)$ on
`S × A`. -/
noncomputable def FiniteMDP.steadyStateActionDist {M : FiniteMDP S A} (hE : M.IsErgodic)
    (u : RSPolicy M) (p : S × A) : ℝ :=
  M.steadyStateDist hE u p.1 * (u.decide p.1 p.2).toReal

/-- Unfolding formula for `FiniteMDP.steadyStateActionDist`. -/
lemma FiniteMDP.steadyStateActionDist_def {M : FiniteMDP S A} (hE : M.IsErgodic)
    (u : RSPolicy M) (p : S × A) :
    M.steadyStateActionDist hE u p = M.steadyStateDist hE u p.1 * (u.decide p.1 p.2).toReal := rfl

/-- `M.steadyStateActionDist hE u` is a probability distribution on `S × A`. -/
theorem FiniteMDP.isProbDist_steadyStateActionDist {M : FiniteMDP S A} (hE : M.IsErgodic)
    (u : RSPolicy M) : IsProbDist (M.steadyStateActionDist hE u) := by
  refine isProbDist_iff.mpr ⟨fun p ↦ mul_nonneg
      ((M.isProbDist_steadyStateDist hE u).nonneg p.1) ENNReal.toReal_nonneg, ?_⟩
  rw [Fintype.sum_prod_type]
  have hrow : ∀ s : S, ∑ a : A, M.steadyStateActionDist hE u (s, a) =
      M.steadyStateDist hE u s := fun s ↦ by
    have hsum1 : ∑ a : A, (u.decide s a).toReal = 1 := by
      have h0 : ∑ a ∈ M.adm s, (u.decide s a).toReal = 1 := u.sum_adm_toReal_eq_one s
      rw [← h0]
      refine (Finset.sum_subset (Finset.subset_univ (M.adm s)) fun a _ ha ↦ ?_).symm
      have hpa : u.decide s a = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun hs ↦ ha (u.mem_adm s a hs)
      simp [hpa]
    simp only [steadyStateActionDist_def, ← Finset.mul_sum, hsum1, mul_one]
  simp_rw [hrow]
  exact (M.isProbDist_steadyStateDist hE u).sum_eq_one

/-- For any inadmissible pair `(s, a)` (`a ∉ M.adm s`), `M.steadyStateActionDist hE u (s, a) = 0`.
-/
lemma FiniteMDP.steadyStateActionDist_eq_zero_of_notMem {M : FiniteMDP S A} (hE : M.IsErgodic)
    (u : RSPolicy M) {s : S} {a : A} (ha : a ∉ M.adm s) :
    M.steadyStateActionDist hE u (s, a) = 0 := by
  have h0 : u.decide s a = 0 :=
    (PMF.apply_eq_zero_iff _ _).mpr fun hs ↦ ha (u.mem_adm s a hs)
  simp [FiniteMDP.steadyStateActionDist_def, h0]

/-- Exact convergence $\mathbb{P}_{s_0}^u(S_t = s, A_t = a) \to \pi^u(s, a)$ for any initial
state `s₀` and policy `u : RSPolicy M` under `M.IsErgodic`. -/
theorem tendsto_trajProb_state_action {M : FiniteMDP S A} (hE : M.IsErgodic)
    (u : RSPolicy M) (s₀ s : S) (a : A) :
    Tendsto (fun t : ℕ ↦ (trajProb M u.toRHPolicy s₀).real {ω | ω t = (s, a)}) atTop
      (𝓝 (M.steadyStateActionDist hE u (s, a))) := by
  simp_rw [trajProb_state_action_eq_pow]
  exact ((hE.isUnichain u).tendsto_pow_of_isAperiodic (hE.isAperiodic u) s₀ s).mul_const _

/-- Steady-state CDF $F^u(\lambda) := \mathbb{P}(R^u_\infty \le \lambda)$ under stationary policy
`u : RSPolicy M`. -/
noncomputable def FiniteMDP.steadyCdf {M : FiniteMDP S A} (hE : M.IsErgodic)
    (u : RSPolicy M) (η : ℝ) : ℝ :=
  finCdf (M.steadyStateActionDist hE u) (fun p ↦ M.reward p.1 p.2) η

/-- Unfolding formula for `FiniteMDP.steadyCdf`. -/
lemma FiniteMDP.steadyCdf_def {M : FiniteMDP S A} (hE : M.IsErgodic)
    (u : RSPolicy M) (η : ℝ) :
    M.steadyCdf hE u η = finCdf (M.steadyStateActionDist hE u) (fun p ↦ M.reward p.1 p.2) η :=
  rfl

/-- Indicator-sum expansion $F^u(\lambda) = \sum_{(s,a) \in \mathcal{K}} \pi^u(s,a)
\mathbf{1}\{r(s,a) \le \lambda\}$. -/
theorem FiniteMDP.steadyCdf_eq_sum_adm {M : FiniteMDP S A} (hE : M.IsErgodic)
    (u : RSPolicy M) (η : ℝ) :
    M.steadyCdf hE u η =
      ∑ s : S, ∑ a ∈ M.adm s,
        M.steadyStateActionDist hE u (s, a) * (if M.reward s a ≤ η then 1 else 0) := by
  classical
  rw [steadyCdf_def, finCdf_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_subset (Finset.subset_univ (M.adm s)) fun a _ ha ↦ by
    simp [M.steadyStateActionDist_eq_zero_of_notMem hE u ha]]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Set.indicator_apply]

/-- Steady-state Value-at-Risk $\mathrm{VaR}^u := \inf\{\lambda \in \mathbb{R} :
\mathbb{P}(R^u_\infty \le \lambda) \ge \alpha\}$ at confidence level $\alpha$. -/
noncomputable def FiniteMDP.steadyVaR {M : FiniteMDP S A} (hE : M.IsErgodic)
    (α : ℝ) (u : RSPolicy M) : ℝ :=
  finVaR (M.steadyStateActionDist hE u) α (fun p ↦ M.reward p.1 p.2)

/-- Unfolding formula for `FiniteMDP.steadyVaR`. -/
lemma FiniteMDP.steadyVaR_def {M : FiniteMDP S A} (hE : M.IsErgodic)
    (α : ℝ) (u : RSPolicy M) :
    M.steadyVaR hE α u = finVaR (M.steadyStateActionDist hE u) α (fun p ↦ M.reward p.1 p.2) := rfl

/-- Galois characterization of `steadyVaR`: $\mathrm{VaR}^u \le \lambda \iff
\alpha \le F^u(\lambda)$. -/
theorem FiniteMDP.steadyVaR_le_iff {M : FiniteMDP S A} (hE : M.IsErgodic)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u : RSPolicy M) (η : ℝ) :
    M.steadyVaR hE α u ≤ η ↔ α ≤ M.steadyCdf hE u η :=
  finVaR_le_iff (M.isProbDist_steadyStateActionDist hE u) hα _ η

/-- Strict Galois characterization of `steadyVaR`:
$F^u(\lambda) < \alpha \iff \lambda < \mathrm{VaR}^u$. -/
theorem FiniteMDP.lt_steadyVaR_iff {M : FiniteMDP S A} (hE : M.IsErgodic)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u : RSPolicy M) (η : ℝ) :
    η < M.steadyVaR hE α u ↔ M.steadyCdf hE u η < α :=
  lt_finVaR_iff (M.isProbDist_steadyStateActionDist hE u) hα _ η

/-- For `α ∈ (0, 1]`, `M.steadyVaR hE α u` always lies in `M.rewardSupport`. -/
theorem FiniteMDP.steadyVaR_mem_rewardSupport {M : FiniteMDP S A} (hE : M.IsErgodic)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u : RSPolicy M) :
    M.steadyVaR hE α u ∈ M.rewardSupport := by
  have hprob := M.isProbDist_steadyStateActionDist hE u
  obtain ⟨⟨s, a⟩, hpos, hrew⟩ := exists_pos_eq_finVaR hprob hα (fun p ↦ M.reward p.1 p.2)
  have ha : a ∈ M.adm s := by
    by_contra hnot
    rw [M.steadyStateActionDist_eq_zero_of_notMem hE u hnot] at hpos
    exact lt_irrefl 0 hpos
  rw [FiniteMDP.steadyVaR_def, ← hrew]
  exact (M.mem_rewardSupport_iff _).mpr ⟨s, a, ha, rfl⟩

/-- Simplification of `steadyVaR` over $\Lambda$:
$\mathrm{VaR}^u = \min\{\lambda \in \Lambda : F^u(\lambda) \ge \alpha\}$. -/
theorem FiniteMDP.steadyVaR_eq_min' {M : FiniteMDP S A} (hE : M.IsErgodic)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u : RSPolicy M)
    [DecidablePred fun η ↦ α ≤ M.steadyCdf hE u η] :
    M.steadyVaR hE α u =
      (M.rewardSupport.filter fun η ↦ α ≤ M.steadyCdf hE u η).min'
        ⟨M.steadyVaR hE α u, Finset.mem_filter.mpr
          ⟨M.steadyVaR_mem_rewardSupport hE hα u,
            (M.steadyVaR_le_iff hE hα u _).mp le_rfl⟩⟩ := by
  have hleast : IsLeast
      {η : ℝ | η ∈ (M.rewardSupport : Set ℝ) ∧ α ≤ M.steadyCdf hE u η}
      (M.steadyVaR hE α u) :=
    ⟨⟨M.steadyVaR_mem_rewardSupport hE hα u, (M.steadyVaR_le_iff hE hα u _).mp le_rfl⟩,
      fun _ hη ↦ (M.steadyVaR_le_iff hE hα u _).mpr hη.2⟩
  have hmin := (M.rewardSupport.filter fun η ↦ α ≤ M.steadyCdf hE u η).isLeast_min'
    ⟨M.steadyVaR hE α u, Finset.mem_filter.mpr
      ⟨M.steadyVaR_mem_rewardSupport hE hα u, (M.steadyVaR_le_iff hE hα u _).mp le_rfl⟩⟩
  have hset : ((M.rewardSupport.filter fun η ↦ α ≤ M.steadyCdf hE u η : Finset ℝ) : Set ℝ) =
      {η : ℝ | η ∈ (M.rewardSupport : Set ℝ) ∧ α ≤ M.steadyCdf hE u η} := by
    ext η; rw [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq, Finset.mem_coe]
  rw [hset] at hmin
  exact hleast.unique hmin

/-- Optimal value $\mathrm{VaR}^* := \sup_{u \in \mathcal{U}^{\mathrm{RS}}} \mathrm{VaR}^u$ of the
steady-state VaR maximization MDP $\mathcal{M}_1$. -/
noncomputable def FiniteMDP.steadyOptimalVaR {M : FiniteMDP S A} (hE : M.IsErgodic)
    (α : ℝ) : ℝ :=
  sSup (Set.range fun u : RSPolicy M ↦ M.steadyVaR hE α u)

/-- Unfolding formula for `FiniteMDP.steadyOptimalVaR`. -/
lemma FiniteMDP.steadyOptimalVaR_def {M : FiniteMDP S A} (hE : M.IsErgodic) (α : ℝ) :
    M.steadyOptimalVaR hE α = sSup (Set.range fun u : RSPolicy M ↦ M.steadyVaR hE α u) := rfl

/-- Optimal value $F^*(\lambda) := \inf_{u \in \mathcal{U}^{\mathrm{RS}}} F^u(\lambda)$ of the
auxiliary probabilistic minimization MDP $\hat{\mathcal{M}}_1(\lambda)$. -/
noncomputable def FiniteMDP.steadyProbMinOpt {M : FiniteMDP S A} (hE : M.IsErgodic)
    (η : ℝ) : ℝ :=
  sInf (Set.range fun u : RSPolicy M ↦ M.steadyCdf hE u η)

/-- Unfolding formula for `FiniteMDP.steadyProbMinOpt`. -/
lemma FiniteMDP.steadyProbMinOpt_def {M : FiniteMDP S A} (hE : M.IsErgodic) (η : ℝ) :
    M.steadyProbMinOpt hE η = sInf (Set.range fun u : RSPolicy M ↦ M.steadyCdf hE u η) := rfl

/-- For every `u : RSPolicy M`, `M.steadyProbMinOpt hE η ≤ M.steadyCdf hE u η`. -/
lemma FiniteMDP.steadyProbMinOpt_le {M : FiniteMDP S A} (hE : M.IsErgodic) (η : ℝ)
    (u : RSPolicy M) : M.steadyProbMinOpt hE η ≤ M.steadyCdf hE u η := by
  refine csInf_le ⟨0, ?_⟩ ⟨u, rfl⟩
  rintro _ ⟨v, rfl⟩
  dsimp only
  rw [FiniteMDP.steadyCdf_def, finCdf_apply]
  exact Finset.sum_nonneg fun p _ ↦
    Set.indicator_nonneg (fun _ _ ↦ (M.isProbDist_steadyStateActionDist hE v).nonneg p) _

/-- For every `u : RSPolicy M`, `M.steadyVaR hE α u ≤ M.steadyOptimalVaR hE α`. -/
lemma FiniteMDP.steadyVaR_le_steadyOptimalVaR {M : FiniteMDP S A} (hE : M.IsErgodic)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u : RSPolicy M) :
    M.steadyVaR hE α u ≤ M.steadyOptimalVaR hE α := by
  have := hE.nonempty
  let maxR := M.rewardSupport.max' (M.rewardSupport_nonempty)
  refine le_csSup ⟨maxR, ?_⟩ ⟨u, rfl⟩
  rintro _ ⟨v, rfl⟩
  exact M.rewardSupport.le_max' _ (M.steadyVaR_mem_rewardSupport hE hα v)

end SteadyStateDefinitions

section AverageMDPBridge

variable {S A : Type*} [Fintype S] [Fintype A]

private noncomputable def projAction (M : FiniteMDP S A) (s : S) (a : A) : A :=
  by classical exact if a ∈ M.adm s then a else (M.adm_nonempty s).choose

private lemma projAction_mem (M : FiniteMDP S A) (s : S) (a : A) :
    projAction M s a ∈ M.adm s := by
  classical
  dsimp [projAction]
  split_ifs with h
  · exact h
  · exact (M.adm_nonempty s).choose_spec

private lemma projAction_of_mem (M : FiniteMDP S A) {s : S} {a : A} (ha : a ∈ M.adm s) :
    projAction M s a = a := by
  classical
  simp [projAction, ha]

/-- Projected MDP transition kernel `P̃(s, a, s') := M.trans s (projAction M s a) s'`. -/
private noncomputable def projKernel (M : FiniteMDP S A) (s : S) (a : A) (s' : S) : ℝ :=
  M.trans s (projAction M s a) s'

private lemma isMDPTransitionKernel_projKernel (M : FiniteMDP S A) :
    IsMDPTransitionKernel (projKernel M) := by
  rw [isMDPTransitionKernel_iff]
  intro a
  refine ⟨fun s s' ↦ M.trans_nonneg s _ (projAction_mem M s a) s',
    fun s ↦ M.trans_sum_eq_one s _ (projAction_mem M s a)⟩

/-- Projected policy matrix in `Matrix S A ℝ` associated to any `u : RSPolicy M`. -/
private noncomputable def rspolicyToMatrix {M : FiniteMDP S A} (u : RSPolicy M) : Matrix S A ℝ :=
  Matrix.of fun s a ↦ (u.decide s a).toReal

private lemma isStochasticMatrix_rspolicyToMatrix {M : FiniteMDP S A} (u : RSPolicy M) :
    IsStochasticMatrix (rspolicyToMatrix u) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun s ↦ ?_⟩
  have h0 : ∑ a ∈ M.adm s, (u.decide s a).toReal = 1 := u.sum_adm_toReal_eq_one s
  rw [← h0]
  refine (Finset.sum_subset (Finset.subset_univ (M.adm s)) fun a _ ha ↦ ?_).symm
  have hpa : u.decide s a = 0 :=
    (PMF.apply_eq_zero_iff _ _).mpr fun hs ↦ ha (u.mem_adm s a hs)
  simp [rspolicyToMatrix, hpa]

private lemma mdpPolicyTransitionMatrix_projKernel_rspolicy {M : FiniteMDP S A}
    (u : RSPolicy M) :
    mdpPolicyTransitionMatrix (projKernel M) (rspolicyToMatrix u) = M.policyMatrix u := by
  classical
  ext s s'
  rw [mdpPolicyTransitionMatrix_apply, FiniteMDP.policyMatrix_apply]
  simp only [rspolicyToMatrix, Matrix.of_apply, projKernel]
  refine (Finset.sum_subset (Finset.subset_univ (M.adm s)) fun a _ ha ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun a ha ↦ by rw [projAction_of_mem M ha]; ring)
  have h0 : u.decide s a = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hs ↦ ha (u.mem_adm s a hs)
  simp [h0]

/-- Projected deterministic decision rule `s ↦ projAction M s (d s)` as a `DSPolicy M`. -/
private noncomputable def dRuleToDS (M : FiniteMDP S A) (d : S → A) : DSPolicy M where
  decide s := projAction M s (d s)
  mem_adm s := projAction_mem M s (d s)

private lemma mdpPolicyTransitionMatrix_projKernel_det (M : FiniteMDP S A) (d : S → A) :
    mdpPolicyTransitionMatrix (projKernel M) (deterministicPolicyMatrix d) =
      M.policyMatrix (dRuleToDS M d).toRSPolicy := by
  classical
  ext s s'
  rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix, FiniteMDP.policyMatrix_apply]
  have hsingle : ∑ a ∈ M.adm s, (((dRuleToDS M d).toRSPolicy.decide s a).toReal *
      M.trans s a s') =
      M.trans s ((dRuleToDS M d).decide s) s' := by
    rw [Finset.sum_eq_single ((dRuleToDS M d).decide s)]
    · simp [DSPolicy.toRSPolicy_decide]
    · intro a _ ha
      simp [DSPolicy.toRSPolicy_decide, PMF.pure_apply, ha]
    · intro hnot; exact False.elim (hnot ((dRuleToDS M d).mem_adm s))
  exact hsingle.symm

private lemma isUnichainMDP_projKernel [DecidableEq S] {M : FiniteMDP S A} (hE : M.IsErgodic) :
    IsUnichainMDP (projKernel M) := by
  refine ⟨isMDPTransitionKernel_projKernel M, fun d ↦ ?_⟩
  rw [mdpPolicyTransitionMatrix_projKernel_det]
  exact hE.isUnichain (dRuleToDS M d).toRSPolicy

/-- Threshold cost function $r_\lambda(s, a) := \mathbf{1}\{r(s, a) \le \lambda\}$ evaluated on
the projected action `projAction M s a`. -/
private noncomputable def thresholdCost (M : FiniteMDP S A) (η : ℝ) (s : S) (a : A) : ℝ :=
  by classical exact if M.reward s (projAction M s a) ≤ η then 1 else 0

private lemma steadyCdf_eq_policyAverageCost [DecidableEq S] {M : FiniteMDP S A}
    (hE : M.IsErgodic) (u : RSPolicy M) (η : ℝ) :
    M.steadyCdf hE u η =
      policyAverageCost (thresholdCost M η)
        ((isUnichainMDP_projKernel hE).isUnichain_stochastic
          (isStochasticMatrix_rspolicyToMatrix u)) := by
  classical
  let hPπ := (isUnichainMDP_projKernel hE).isUnichain_stochastic
    (isStochasticMatrix_rspolicyToMatrix u)
  have hmat : mdpPolicyTransitionMatrix (projKernel M) (rspolicyToMatrix u) =
      M.policyMatrix u := mdpPolicyTransitionMatrix_projKernel_rspolicy u
  have hstat : policyStationary hPπ = M.steadyStateDist hE u := by
    have hstat_u := M.isStationaryMeasure_steadyStateDist hE u
    rw [← hmat] at hstat_u
    exact (eq_policyStationary hPπ (M.isProbDist_steadyStateDist hE u) hstat_u).symm
  rw [M.steadyCdf_eq_sum_adm hE u η, policyAverageCost_def, hstat]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mdpPolicyCost_apply, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (M.adm s)) fun a _ ha ↦ ?_]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp only [FiniteMDP.steadyStateActionDist_def, rspolicyToMatrix, Matrix.of_apply,
      thresholdCost, projAction_of_mem M ha]
    ring
  · have h0 : u.decide s a = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hs ↦ ha (u.mem_adm s a hs)
    simp [rspolicyToMatrix, h0]

private lemma steadyCdf_det_eq_policyAverageCost [DecidableEq S] {M : FiniteMDP S A}
    (hE : M.IsErgodic) (d : S → A) (η : ℝ) :
    M.steadyCdf hE (dRuleToDS M d).toRSPolicy η =
      policyAverageCost (thresholdCost M η)
        ((isUnichainMDP_projKernel hE).isUnichain_deterministic d) := by
  classical
  let hPd := (isUnichainMDP_projKernel hE).isUnichain_deterministic d
  have hmat := mdpPolicyTransitionMatrix_projKernel_det M d
  have hstat : policyStationary hPd = M.steadyStateDist hE (dRuleToDS M d).toRSPolicy := by
    have hstat_u := M.isStationaryMeasure_steadyStateDist hE (dRuleToDS M d).toRSPolicy
    rw [← hmat] at hstat_u
    exact (eq_policyStationary hPd
      (M.isProbDist_steadyStateDist hE (dRuleToDS M d).toRSPolicy) hstat_u).symm
  rw [M.steadyCdf_eq_sum_adm hE _ η, policyAverageCost_deterministic, hstat]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single ((dRuleToDS M d).decide s)]
  · simp only [FiniteMDP.steadyStateActionDist_def, DSPolicy.toRSPolicy_decide, PMF.pure_apply,
      ↓reduceIte, ENNReal.toReal_one, mul_one, thresholdCost]
    change _ * (if M.reward s (projAction M s (d s)) ≤ η then 1 else 0) =
      _ * (if M.reward s (projAction M s (d s)) ≤ η then 1 else 0)
    split_ifs <;> simp
  · intro a _ ha
    simp [FiniteMDP.steadyStateActionDist_def, DSPolicy.toRSPolicy_decide, PMF.pure_apply, ha]
  · intro hnot; exact False.elim (hnot ((dRuleToDS M d).mem_adm s))

/-- **Deterministic attainment for the auxiliary probabilistic minimization MDP**
$\hat{\mathcal{M}}_1(\lambda)$: under `M.IsErgodic`, there exists a deterministic stationary
policy $u^* \in \mathcal{U}^{\mathrm{DS}}$ minimizing $F^u(\lambda)$ over all
$u \in \mathcal{U}^{\mathrm{RS}}$; in particular,
$F^*(\lambda) = \min_{u \in \mathcal{U}^{\mathrm{DS}}} F^u(\lambda)$. -/
theorem steadyProbMin_attained_by_DS [DecidableEq S] {M : FiniteMDP S A} (hE : M.IsErgodic)
    (η : ℝ) :
    ∃ uStar : DSPolicy M,
      M.steadyCdf hE uStar.toRSPolicy η = M.steadyProbMinOpt hE η ∧
      ∀ u : RSPolicy M, M.steadyCdf hE uStar.toRSPolicy η ≤ M.steadyCdf hE u η := by
  have : Nonempty S := hE.nonempty
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨a₀, _⟩ := M.adm_nonempty s₀
  have : Nonempty A := ⟨a₀⟩
  let hU := isUnichainMDP_projKernel hE
  let dStar := optimalAvgGreedyRule hU (thresholdCost M η)
  let uStar := dRuleToDS M dStar
  have huStar_cost : M.steadyCdf hE uStar.toRSPolicy η =
      optimalAverageCost hU (thresholdCost M η) := by
    rw [steadyCdf_det_eq_policyAverageCost hE dStar η]
    exact policyAverageCost_optimalAvgGreedyRule hU (thresholdCost M η)
  have hle_all : ∀ u : RSPolicy M, M.steadyCdf hE uStar.toRSPolicy η ≤ M.steadyCdf hE u η := by
    intro u
    rw [huStar_cost, steadyCdf_eq_policyAverageCost hE u η]
    exact optimalAverageCost_le_policyAverageCost hU (thresholdCost M η)
      (isStochasticMatrix_rspolicyToMatrix u)
  have heq_opt : M.steadyCdf hE uStar.toRSPolicy η = M.steadyProbMinOpt hE η := by
    refine le_antisymm ?_ (M.steadyProbMinOpt_le hE η uStar.toRSPolicy)
    refine le_csInf ⟨M.steadyCdf hE uStar.toRSPolicy η, uStar.toRSPolicy, rfl⟩ ?_
    rintro _ ⟨u, rfl⟩
    exact hle_all u
  exact ⟨uStar, heq_opt, hle_all⟩

/-- Minimum characterization of `M.steadyProbMinOpt hE η` over `DSPolicy M`. -/
theorem steadyProbMinOpt_eq_inf'_DS [DecidableEq S] {M : FiniteMDP S A} (hE : M.IsErgodic)
    (η : ℝ) :
    M.steadyProbMinOpt hE η =
      Finset.univ.inf' Finset.univ_nonempty
        (fun u : DSPolicy M ↦ M.steadyCdf hE u.toRSPolicy η) := by
  obtain ⟨uStar, heq, hle⟩ := steadyProbMin_attained_by_DS hE η
  rw [← heq]
  exact le_antisymm
    (Finset.le_inf' _ _ fun u _ ↦ hle u.toRSPolicy)
    (Finset.inf'_le (fun u : DSPolicy M ↦ M.steadyCdf hE u.toRSPolicy η) (Finset.mem_univ uStar))

end AverageMDPBridge

section SteadyStateMainTheorems

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Optimization equivalence between the steady-state VaR maximization MDP $\mathcal{M}_1$ and
the auxiliary probabilistic minimization MDP $\hat{\mathcal{M}}_1(\lambda)$:
- $\mathrm{VaR}^* = \min\{\lambda \in \Lambda : F^*(\lambda) \ge \alpha\}$;
- any deterministic stationary policy $u^* \in \mathcal{U}^{\mathrm{DS}}$ optimal for
  $\hat{\mathcal{M}}_1(\lambda^*_-(\Lambda))$ is also optimal for $\mathcal{M}_1$, i.e.
  $\mathrm{VaR}^{u^*} = \mathrm{VaR}^*$. -/
theorem steadyVaRMax_equiv {M : FiniteMDP S A} (hE : M.IsErgodic)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    let Λ := M.rewardSupport
    have hΛ_ne : (Λ.filter fun η ↦ α ≤ M.steadyProbMinOpt hE η).Nonempty := by
      have := hE.nonempty
      let maxR := Λ.max' M.rewardSupport_nonempty
      refine ⟨maxR, Finset.mem_filter.mpr ⟨Λ.max'_mem M.rewardSupport_nonempty, ?_⟩⟩
      obtain ⟨uStar, heq, _⟩ := steadyProbMin_attained_by_DS hE maxR
      rw [← heq]
      have hle : M.steadyVaR hE α uStar.toRSPolicy ≤ maxR :=
        Λ.le_max' _ (M.steadyVaR_mem_rewardSupport hE hα uStar.toRSPolicy)
      exact (M.steadyVaR_le_iff hE hα uStar.toRSPolicy maxR).mp hle
    let lamStar := by
      classical
      exact (Λ.filter fun η ↦ α ≤ M.steadyProbMinOpt hE η).min' hΛ_ne
    M.steadyOptimalVaR hE α = lamStar ∧
      ∀ uStar : DSPolicy M,
        M.steadyCdf hE uStar.toRSPolicy (leftPred Λ lamStar) =
          M.steadyProbMinOpt hE (leftPred Λ lamStar) →
        M.steadyVaR hE α uStar.toRSPolicy = M.steadyOptimalVaR hE α := by
  classical
  have := hE.nonempty
  dsimp only
  let Λ := M.rewardSupport
  have hΛ_ne : (Λ.filter fun η ↦ α ≤ M.steadyProbMinOpt hE η).Nonempty := by
    let maxR := Λ.max' M.rewardSupport_nonempty
    refine ⟨maxR, Finset.mem_filter.mpr ⟨Λ.max'_mem M.rewardSupport_nonempty, ?_⟩⟩
    obtain ⟨uStar, heq, _⟩ := steadyProbMin_attained_by_DS hE maxR
    rw [← heq]
    exact (M.steadyVaR_le_iff hE hα uStar.toRSPolicy maxR).mp
      (Λ.le_max' _ (M.steadyVaR_mem_rewardSupport hE hα uStar.toRSPolicy))
  let lamStar := (Λ.filter fun η ↦ α ≤ M.steadyProbMinOpt hE η).min' hΛ_ne
  have hlamStar_mem : lamStar ∈ Λ := (Finset.mem_filter.mp (Finset.min'_mem _ hΛ_ne)).1
  have hlamStar_prob : α ≤ M.steadyProbMinOpt hE lamStar :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hΛ_ne)).2
  have hle_all : ∀ u : RSPolicy M, M.steadyVaR hE α u ≤ lamStar := fun u ↦ by
    have hFu : α ≤ M.steadyCdf hE u lamStar :=
      hlamStar_prob.trans (M.steadyProbMinOpt_le hE lamStar u)
    exact (M.steadyVaR_le_iff hE hα u lamStar).mpr hFu
  have hopt_le : M.steadyOptimalVaR hE α ≤ lamStar := by
    refine csSup_le ⟨M.steadyVaR hE α (Classical.arbitrary (RSPolicy M)), _, rfl⟩ ?_
    rintro _ ⟨u, rfl⟩
    exact hle_all u
  have hDS_opt : ∀ uStar : DSPolicy M,
      M.steadyCdf hE uStar.toRSPolicy (leftPred Λ lamStar) =
        M.steadyProbMinOpt hE (leftPred Λ lamStar) →
      lamStar ≤ M.steadyVaR hE α uStar.toRSPolicy := by
    intro uStar huStar
    by_cases hmin : lamStar = Λ.min' M.rewardSupport_nonempty
    · rw [hmin]
      exact Λ.min'_le _ (M.steadyVaR_mem_rewardSupport hE hα uStar.toRSPolicy)
    · have hmin_lt : Λ.min' M.rewardSupport_nonempty < lamStar :=
        lt_of_le_of_ne (Λ.min'_le _ hlamStar_mem) (Ne.symm hmin)
      have hpred_mem : leftPred Λ lamStar ∈ Λ :=
        mem_leftPred_of_min'_lt Λ lamStar M.rewardSupport_nonempty hmin_lt
      have hpred_lt : leftPred Λ lamStar < lamStar := leftPred_lt Λ lamStar
      have hlt_alpha : M.steadyCdf hE uStar.toRSPolicy (leftPred Λ lamStar) < α := by
        rw [huStar]
        by_contra hge
        rw [not_lt] at hge
        have hle := Finset.min'_le (Λ.filter fun η ↦ α ≤ M.steadyProbMinOpt hE η)
          (leftPred Λ lamStar) (Finset.mem_filter.mpr ⟨hpred_mem, hge⟩)
        exact hle.not_gt hpred_lt
      have hlt_var : leftPred Λ lamStar < M.steadyVaR hE α uStar.toRSPolicy :=
        (M.lt_steadyVaR_iff hE hα uStar.toRSPolicy _).mpr hlt_alpha
      have hmem_u : M.steadyVaR hE α uStar.toRSPolicy ∈ Λ :=
        M.steadyVaR_mem_rewardSupport hE hα uStar.toRSPolicy
      exact (leftPred_lt_iff_of_mem hmem_u).mp hlt_var
  obtain ⟨uWit, huWit, _⟩ := steadyProbMin_attained_by_DS hE (leftPred Λ lamStar)
  have hle_opt : lamStar ≤ M.steadyOptimalVaR hE α :=
    (hDS_opt uWit huWit).trans (M.steadyVaR_le_steadyOptimalVaR hE hα uWit.toRSPolicy)
  have hEq : M.steadyOptimalVaR hE α = lamStar := le_antisymm hopt_le hle_opt
  refine ⟨hEq, fun uStar huStar ↦ ?_⟩
  rw [hEq]
  exact le_antisymm (hle_all uStar.toRSPolicy) (hDS_opt uStar huStar)

/-- Under `M.IsErgodic` and `α ∈ (0, 1]`, there exists a deterministic stationary policy
attaining `M.steadyOptimalVaR hE α`. -/
theorem exists_dsPolicy_steadyVaR_eq_steadyOptimalVaR {M : FiniteMDP S A} (hE : M.IsErgodic)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ uStar : DSPolicy M, M.steadyVaR hE α uStar.toRSPolicy = M.steadyOptimalVaR hE α := by
  classical
  have hThm := steadyVaRMax_equiv hE hα
  dsimp only at hThm
  set Λ := M.rewardSupport
  set lamStar := (Λ.filter fun η ↦ α ≤ M.steadyProbMinOpt hE η).min' _
  obtain ⟨uStar, huStar, _⟩ := steadyProbMin_attained_by_DS hE (leftPred Λ lamStar)
  exact ⟨uStar, hThm.2 uStar huStar⟩

/-- Policy improvement rule for steady-state VaR maximization MDPs: given
$u \in \mathcal{U}^{\mathrm{DS}}$, if $u' \in \mathcal{U}^{\mathrm{DS}}$ satisfies
$F^{u'}(\mathrm{VaR}^u) < \alpha$, then $\mathrm{VaR}^{u'} > \mathrm{VaR}^u$. -/
theorem steadyVaRMax_policyImprove {M : FiniteMDP S A} (hE : M.IsErgodic)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u u' : DSPolicy M)
    (himp : M.steadyCdf hE u'.toRSPolicy (M.steadyVaR hE α u.toRSPolicy) < α) :
    M.steadyVaR hE α u.toRSPolicy < M.steadyVaR hE α u'.toRSPolicy :=
  (M.lt_steadyVaR_iff hE hα u'.toRSPolicy (M.steadyVaR hE α u.toRSPolicy)).mpr himp

/-- Necessary and sufficient optimality condition for $\mathcal{M}_1$: a policy
$u^* \in \mathcal{U}^{\mathrm{DS}}$ is optimal for $\mathcal{M}_1$ if and only if
$F^*(\mathrm{VaR}^{u^*}) \ge \alpha$. -/
theorem steadyVaRMax_opt_iff {M : FiniteMDP S A} (hE : M.IsErgodic)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (uStar : DSPolicy M) :
    M.steadyVaR hE α uStar.toRSPolicy = M.steadyOptimalVaR hE α ↔
      α ≤ M.steadyProbMinOpt hE (M.steadyVaR hE α uStar.toRSPolicy) := by
  constructor
  · intro hopt
    obtain ⟨uMin, huMin_eq, _⟩ :=
      steadyProbMin_attained_by_DS hE (M.steadyVaR hE α uStar.toRSPolicy)
    rw [← huMin_eq]
    by_contra hlt
    rw [not_le] at hlt
    have himp := steadyVaRMax_policyImprove hE hα uStar uMin hlt
    have hle := M.steadyVaR_le_steadyOptimalVaR hE hα uMin.toRSPolicy
    linarith
  · intro hge
    refine le_antisymm (M.steadyVaR_le_steadyOptimalVaR hE hα uStar.toRSPolicy) ?_
    obtain ⟨uOpt, huOpt⟩ := exists_dsPolicy_steadyVaR_eq_steadyOptimalVaR hE hα
    rw [← huOpt]
    have hFuOpt :
        α ≤ M.steadyCdf hE uOpt.toRSPolicy (M.steadyVaR hE α uStar.toRSPolicy) :=
      hge.trans (M.steadyProbMinOpt_le hE _ uOpt.toRSPolicy)
    by_contra hlt
    rw [not_le] at hlt
    have hlt' := (M.lt_steadyVaR_iff hE hα uOpt.toRSPolicy
      (M.steadyVaR hE α uStar.toRSPolicy)).mp hlt
    exact hlt'.not_ge hFuOpt

/-! ### Policy Iteration and Finite-Step Convergence -/

/-- One policy-improvement step for steady-state VaR maximization: given current policy
`u : DSPolicy M`, sets $\lambda_k = \mathrm{VaR}^u$, solves $\hat{\mathcal{M}}_1(\lambda_k)$
over $\mathcal{U}^{\mathrm{DS}}$, and returns an improved policy if $F^*(\lambda_k) < \alpha$
or keeps `u` if $F^*(\lambda_k) \ge \alpha$. -/
noncomputable def steadyVaRMaxPiStep {M : FiniteMDP S A} (hE : M.IsErgodic) (α : ℝ)
    (u : DSPolicy M) : DSPolicy M := by
  classical
  let q := M.steadyVaR hE α u.toRSPolicy
  let u' := (steadyProbMin_attained_by_DS hE q).choose
  exact if M.steadyCdf hE u'.toRSPolicy q < α then u' else u

/-- Unfolding formula for `steadyVaRMaxPiStep`. -/
lemma steadyVaRMaxPiStep_def {M : FiniteMDP S A} (hE : M.IsErgodic) (α : ℝ)
    (u : DSPolicy M) :
    steadyVaRMaxPiStep hE α u = by
      classical
      let q := M.steadyVaR hE α u.toRSPolicy
      let u' := (steadyProbMin_attained_by_DS hE q).choose
      exact if M.steadyCdf hE u'.toRSPolicy q < α then u' else u := rfl

/-- Sequence of policies generated by steady-state VaR policy iteration starting from `u₀`. -/
noncomputable def steadyVaRMaxPiTrace {M : FiniteMDP S A} (hE : M.IsErgodic) (α : ℝ)
    (u₀ : DSPolicy M) : ℕ → DSPolicy M
  | 0 => u₀
  | k + 1 => steadyVaRMaxPiStep hE α (steadyVaRMaxPiTrace hE α u₀ k)

@[simp]
lemma steadyVaRMaxPiTrace_zero {M : FiniteMDP S A} (hE : M.IsErgodic) (α : ℝ)
    (u₀ : DSPolicy M) : steadyVaRMaxPiTrace hE α u₀ 0 = u₀ := rfl

@[simp]
lemma steadyVaRMaxPiTrace_succ {M : FiniteMDP S A} (hE : M.IsErgodic) (α : ℝ)
    (u₀ : DSPolicy M) (k : ℕ) :
    steadyVaRMaxPiTrace hE α u₀ (k + 1) =
      steadyVaRMaxPiStep hE α (steadyVaRMaxPiTrace hE α u₀ k) := rfl

/-- If the stopping condition fails at step `k`, steady-state VaR policy iteration strictly
improves `steadyVaR`. -/
theorem steadyVaRMaxPiTrace_strict_improve {M : FiniteMDP S A} (hE : M.IsErgodic)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u₀ : DSPolicy M) (k : ℕ)
    (hnot : M.steadyProbMinOpt hE
      (M.steadyVaR hE α (steadyVaRMaxPiTrace hE α u₀ k).toRSPolicy) < α) :
    M.steadyVaR hE α (steadyVaRMaxPiTrace hE α u₀ k).toRSPolicy <
      M.steadyVaR hE α (steadyVaRMaxPiTrace hE α u₀ (k + 1)).toRSPolicy := by
  classical
  set uk := steadyVaRMaxPiTrace hE α u₀ k
  set q := M.steadyVaR hE α uk.toRSPolicy
  set u' := (steadyProbMin_attained_by_DS hE q).choose
  have hu'_eq : M.steadyCdf hE u'.toRSPolicy q = M.steadyProbMinOpt hE q :=
    (steadyProbMin_attained_by_DS hE q).choose_spec.1
  have hlt : M.steadyCdf hE u'.toRSPolicy q < α := hu'_eq ▸ hnot
  have hstep : steadyVaRMaxPiTrace hE α u₀ (k + 1) = u' := by
    rw [steadyVaRMaxPiTrace_succ, steadyVaRMaxPiStep_def]
    dsimp only [uk, q, u']
    exact ite_eq_left hlt
  rw [hstep]
  exact steadyVaRMax_policyImprove hE hα uk u' hlt

/-- Steady-state VaR policy iteration terminates within at most `Fintype.card (DSPolicy M)`
iterations at an optimal deterministic stationary policy for $\mathcal{M}_1$. -/
theorem steadyVaRMax_pi_terminates_optimal {M : FiniteMDP S A} (hE : M.IsErgodic)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u₀ : DSPolicy M) :
    ∃ n ≤ Fintype.card (DSPolicy M),
      α ≤ M.steadyProbMinOpt hE
        (M.steadyVaR hE α (steadyVaRMaxPiTrace hE α u₀ n).toRSPolicy) ∧
      M.steadyVaR hE α (steadyVaRMaxPiTrace hE α u₀ n).toRSPolicy =
        M.steadyOptimalVaR hE α := by
  by_contra hno
  push Not at hno
  have hfail : ∀ k ≤ Fintype.card (DSPolicy M),
      M.steadyProbMinOpt hE
        (M.steadyVaR hE α (steadyVaRMaxPiTrace hE α u₀ k).toRSPolicy) < α := fun k hk ↦ by
    by_contra hge
    rw [not_lt] at hge
    have hopt := (steadyVaRMax_opt_iff hE hα (steadyVaRMaxPiTrace hE α u₀ k)).mpr hge
    exact (hno k hk hge) hopt
  have hmono : ∀ i j : ℕ, i < j → j ≤ Fintype.card (DSPolicy M) →
      M.steadyVaR hE α (steadyVaRMaxPiTrace hE α u₀ i).toRSPolicy <
        M.steadyVaR hE α (steadyVaRMaxPiTrace hE α u₀ j).toRSPolicy := by
    intro i j hij hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    subst hd
    clear hij
    induction d with
    | zero => exact steadyVaRMaxPiTrace_strict_improve hE hα u₀ i (hfail i (by omega))
    | succ m ih =>
      refine (ih (by omega)).trans ?_
      exact steadyVaRMaxPiTrace_strict_improve hE hα u₀ (i + m + 1) (hfail _ (by omega))
  let f : Fin (Fintype.card (DSPolicy M) + 1) → DSPolicy M :=
    fun i ↦ steadyVaRMaxPiTrace hE α u₀ i.1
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

end SteadyStateMainTheorems

end Papers.arxiv_2507_22355
