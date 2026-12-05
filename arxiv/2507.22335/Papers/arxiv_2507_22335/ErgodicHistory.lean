module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia,
   "Team Variance Optimization of n-Player Stochastic Games with Separately Controlled Chains",
   arXiv:2507.22335 (v1, 2025-07-30), https://arxiv.org/abs/2507.22335v1.
   Original paper copyright (c) 2025 Li Xia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost

/-!
# Ergodic Markov Decision Processes and History-Dependent Randomized Policies

Finite ergodic Markov decision processes (MDPs) and history-dependent randomized policy spaces for
Li Xia's preprint *Team Variance Optimization of $n$-Player Stochastic Games with Separately
Controlled Chains* (`arXiv:2507.22335v1`):

1. **Finite ergodic MDPs and stationary distribution positivity**: `IsErgodicMDP`, ergodic
   permanence for randomized stationary policies (`IsErgodicMDP.isIrreducible_stochastic`),
   unichainness (`IsErgodicMDP.isUnichainMDP`), strict positivity of stationary distributions
   (`IsErgodicMDP.policyStationary_pos`, `IsErgodicMDP.policyStationary_deterministic_pos`), and
   nontrivial two-state witnesses (`ergodicTwoStateMDP`, `not_isErgodicMDP_absorbentUnichainMDP`).
2. **History-dependent randomized policies and Derman–Strauch marginal equivalence**: local
   observable histories (`LocalHistory`, `localHistorySuccEquiv`), history-dependent policies
   (`HistoryPolicy`, `IsHistoryPolicy`), trajectory and marginal laws (`historyDist`, `stateDist`,
   `stateActionDist`, `stateDist_succ`), stage costs and Cesàro averages (`historyStageCost`,
   `historyCesaroAvg`) with linearity lemmas, Markov/stationary/deterministic embeddings, the
   Derman–Strauch marginal equivalence theorem (`exists_isMarkovStrategy_stateActionDist_eq`), and
   optimality of `optimalAverageCost` (`optimalAverageCost_le_liminf_historyCesaroAvg`,
   `optimalAverageCost_le_of_tendsto_historyCesaroAvg`), proved under standard Lean axioms.

## Main declarations

* `IsErgodicMDP`, `IsErgodicMDP.isIrreducible_stochastic`,
  `isErgodicMDP_iff_forall_isStochasticMatrix`, `IsErgodicMDP.isUnichainMDP`,
  `IsErgodicMDP.policyStationary_pos`, `IsErgodicMDP.policyStationary_deterministic_pos`,
  `ergodicTwoStateMDP`, `isErgodicMDP_ergodicTwoStateMDP`,
  `not_isErgodicMDP_absorbentUnichainMDP`.
* `LocalHistory`, `LocalRewardHistory`, `HistoryPolicy`, `IsHistoryPolicy`, `historyDist`,
  `localHistorySuccEquiv`, `isProbDist_historyDist`, `stateDist`, `stateActionDist`,
  `stateDist_succ`, `historyStageCost`, `historyStageCost_add`, `historyStageCost_smul`,
  `historyCesaroAvg`, `historyCesaroAvg_add`, `historyCesaroAvg_smul`.
* `HistoryPolicy.ofRewardHistory`, `HistoryPolicy.ofMarkovStrategy`,
  `HistoryPolicy.ofMarkovDeterministic`, `HistoryPolicy.ofStationary`,
  `HistoryPolicy.ofDeterministic`, `historyStageCost_ofMarkovStrategy`,
  `historyStageCost_ofStationary`, `tendsto_historyCesaroAvg_ofStationary`,
  `exists_isMarkovStrategy_stateActionDist_eq`, `isBoundedUnder_historyCesaroAvg`,
  `optimalAverageCost_le_liminf_historyCesaroAvg`,
  `optimalAverageCost_le_of_tendsto_historyCesaroAvg`.

## Source correspondence

Corresponds to `TeamVarianceGame_v3.tex` (`arXiv:2507.22335v1`):
* Section `\label{section_model}`: local history spaces
  $\mathcal{H}_{i,t}$ and policy classes $\mathcal{U}_i^{\mathrm{HR}}, \mathcal{U}_i^{\mathrm{MR}},
  \mathcal{U}_i^{\mathrm{MD}}, \mathcal{U}_i^{\mathrm{SR}}, \mathcal{U}_i^{\mathrm{SD}}$.
* Section `\label{section_result}`: single-player long-run average optimality over
  $\mathcal{U}_i^{\mathrm{HR}}$ via Derman–Strauch marginal equivalence.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_22335

open Filter Finset Matrix ProbabilityTheory Topology
open scoped BigOperators Topology

/-! ### 1. Finite Ergodic MDP Predicate and Strict Positivity of Stationary Distributions -/

section ErgodicMDPBasic
variable {S A : Type*} [Fintype S] [Fintype A]

/-- A finite MDP transition kernel `P : S → A → S → ℝ` is an **ergodic MDP** if every
deterministic stationary policy induces an irreducible Markov chain. -/
def IsErgodicMDP (P : S → A → S → ℝ) : Prop :=
  IsMDPTransitionKernel P ∧
    ∀ d : S → A, (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsIrreducible

lemma isErgodicMDP_def (P : S → A → S → ℝ) :
    IsErgodicMDP P = (IsMDPTransitionKernel P ∧
      ∀ d : S → A, (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsIrreducible) := rfl
@[simp, grind =]
lemma isErgodicMDP_iff (P : S → A → S → ℝ) :
    IsErgodicMDP P ↔ IsMDPTransitionKernel P ∧
      ∀ d : S → A, (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsIrreducible :=
  Iff.rfl

/-- Every ergodic MDP has an MDP transition kernel. -/
lemma IsErgodicMDP.isMDPTransitionKernel {P : S → A → S → ℝ} (hE : IsErgodicMDP P) :
    IsMDPTransitionKernel P := hE.1
/-- In an ergodic MDP, every deterministic stationary policy induces an irreducible chain. -/
lemma IsErgodicMDP.isIrreducible_deterministic {P : S → A → S → ℝ} (hE : IsErgodicMDP P)
    (d : S → A) :
    (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsIrreducible := hE.2 d

private lemma pow_apply_pos_of_pos_le_support [DecidableEq S] {M N : Matrix S S ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hN : ∀ i j, 0 ≤ N i j) (hdom : ∀ i j, 0 < M i j → 0 < N i j) :
    ∀ k : ℕ, ∀ i j : S, 0 < (M ^ k) i j → 0 < (N ^ k) i j
  | 0, i, j, hij => by simpa [pow_zero] using hij
  | k + 1, i, j, hij => by
      rw [pow_succ, Matrix.mul_apply] at hij ⊢
      obtain ⟨l, _, hl⟩ := (Finset.sum_pos_iff_of_nonneg fun x _ ↦
        mul_nonneg (Matrix.pow_apply_nonneg hM k i x) (hM x j)).mp hij
      have h1 : 0 < (M ^ k) i l :=
        lt_of_le_of_ne (Matrix.pow_apply_nonneg hM k i l) fun h0 ↦ by simp [← h0] at hl
      have h2 : 0 < M l j :=
        lt_of_le_of_ne (hM l j) fun h0 ↦ by simp [← h0] at hl
      exact Finset.sum_pos' (fun x _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hN k i x) (hN x j))
        ⟨l, Finset.mem_univ l,
          mul_pos (pow_apply_pos_of_pos_le_support hM hN hdom k i l h1) (hdom l j h2)⟩

/-- **Ergodic permanence for randomized stationary policies:** in an ergodic MDP, every
row-stochastic stationary policy `π` induces an irreducible transition matrix `P^π`. -/
theorem IsErgodicMDP.isIrreducible_stochastic {P : S → A → S → ℝ} (hE : IsErgodicMDP P)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    (mdpPolicyTransitionMatrix P π).IsIrreducible := by
  classical
  have hex : ∀ s : S, ∃ a : A, 0 < π s a := fun s ↦ by
    by_contra hNo; push Not at hNo
    have hzero : ∑ a : A, π s a = 0 :=
      Finset.sum_eq_zero fun a _ ↦ le_antisymm (hNo a) (hπ.nonneg s a)
    linarith [hπ.row_sum s]
  choose d hd_pos using hex
  have hMd := hE.isIrreducible_deterministic d
  have hMπ_nn : ∀ i j, 0 ≤ mdpPolicyTransitionMatrix P π i j :=
    (isStochasticMatrix_mdpPolicyTransitionMatrix hE.isMDPTransitionKernel hπ).nonneg
  have hdom : ∀ i j : S,
      0 < mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d) i j →
        0 < mdpPolicyTransitionMatrix P π i j := fun i j hij ↦ by
    rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix] at hij
    rw [mdpPolicyTransitionMatrix_apply]
    exact Finset.sum_pos' (fun a _ ↦ mul_nonneg (hE.isMDPTransitionKernel.nonneg i a j)
      (hπ.nonneg i a)) ⟨d i, Finset.mem_univ _, mul_pos hij (hd_pos i)⟩
  rw [Matrix.isIrreducible_iff_exists_pow_pos hMπ_nn]
  intro i j
  obtain ⟨k, hk0, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hMd.nonneg).mp hMd i j
  exact ⟨k, hk0, pow_apply_pos_of_pos_le_support hMd.nonneg hMπ_nn hdom k i j hk⟩

/-- Equivalence between `IsErgodicMDP P` and irreducibility of every randomized stationary
policy. -/
theorem isErgodicMDP_iff_forall_isStochasticMatrix (P : S → A → S → ℝ) :
    IsErgodicMDP P ↔ IsMDPTransitionKernel P ∧
      ∀ π : Matrix S A ℝ, IsStochasticMatrix π → (mdpPolicyTransitionMatrix P π).IsIrreducible :=
  ⟨fun hE ↦ ⟨hE.isMDPTransitionKernel, fun _ hπ ↦ hE.isIrreducible_stochastic hπ⟩,
    fun ⟨hP, hS⟩ ↦ ⟨hP, fun d ↦ hS _ (isStochasticMatrix_deterministicPolicyMatrix d)⟩⟩

end ErgodicMDPBasic

section ErgodicMDPUnichain

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Every ergodic MDP on a nonempty state space is a unichain MDP. -/
theorem IsErgodicMDP.isUnichainMDP [Nonempty S] {P : S → A → S → ℝ} (hE : IsErgodicMDP P) :
    IsUnichainMDP P :=
  (isUnichainMDP_iff P).mpr ⟨hE.isMDPTransitionKernel, fun d ↦
    (hE.isIrreducible_deterministic d).isUnichain
      (isStochasticMatrix_mdpPolicyTransitionMatrix hE.isMDPTransitionKernel
        (isStochasticMatrix_deterministicPolicyMatrix d))⟩

/-- In an ergodic MDP on a nonempty state space, the stationary distribution of every randomized
stationary policy is strictly positive at every state. -/
theorem IsErgodicMDP.policyStationary_pos [Nonempty S] {P : S → A → S → ℝ} (hE : IsErgodicMDP P)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (s : S) :
    0 < policyStationary (hE.isUnichainMDP.isUnichain_stochastic hπ) s := by
  rw [policyStationary_pos_iff_mem_uniqueClosedClass,
    (hE.isIrreducible_stochastic hπ).uniqueClosedClass_eq_univ]
  trivial

/-- In an ergodic MDP on a nonempty state space, the stationary distribution of every
deterministic stationary policy is strictly positive at every state. -/
theorem IsErgodicMDP.policyStationary_deterministic_pos [Nonempty S] {P : S → A → S → ℝ}
    (hE : IsErgodicMDP P) (d : S → A) (s : S) :
    0 < policyStationary (hE.isUnichainMDP.isUnichain_deterministic d) s := by
  rw [policyStationary_pos_iff_mem_uniqueClosedClass,
    (hE.isIrreducible_deterministic d).uniqueClosedClass_eq_univ]
  trivial

end ErgodicMDPUnichain

section ErgodicMDPWitnesses

/-- Action-dependent ergodic two-state MDP transition kernel on `Fin 2 × Bool`. -/
noncomputable def ergodicTwoStateMDP : Fin 2 → Bool → Fin 2 → ℝ :=
  fun s a s' ↦ if a then (if s' = s then 1 / 4 else 3 / 4) else (if s' = s then 3 / 4 else 1 / 4)

lemma ergodicTwoStateMDP_def :
    ergodicTwoStateMDP = fun s a s' ↦
      if a then (if s' = s then 1 / 4 else 3 / 4) else (if s' = s then 3 / 4 else 1 / 4) := rfl

@[simp, grind =]
lemma ergodicTwoStateMDP_apply (s : Fin 2) (a : Bool) (s' : Fin 2) :
    ergodicTwoStateMDP s a s' =
      if a then (if s' = s then 1 / 4 else 3 / 4) else (if s' = s then 3 / 4 else 1 / 4) := rfl

/-- `ergodicTwoStateMDP` is an MDP transition kernel. -/
theorem isMDPTransitionKernel_ergodicTwoStateMDP : IsMDPTransitionKernel ergodicTwoStateMDP := by
  rw [isMDPTransitionKernel_iff]
  refine fun a ↦ ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · fin_cases s <;> cases a <;> fin_cases s' <;> norm_num [ergodicTwoStateMDP_apply]
  · fin_cases s <;> cases a <;> norm_num [ergodicTwoStateMDP_apply, Fin.sum_univ_two]

/-- Positive `[Nontrivial]` witness: `ergodicTwoStateMDP` is an ergodic MDP on `Fin 2 × Bool`. -/
theorem isErgodicMDP_ergodicTwoStateMDP :
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧ IsErgodicMDP ergodicTwoStateMDP := by
  refine ⟨inferInstance, inferInstance, isMDPTransitionKernel_ergodicTwoStateMDP, fun d ↦ ?_⟩
  have hStoch := isStochasticMatrix_mdpPolicyTransitionMatrix
    isMDPTransitionKernel_ergodicTwoStateMDP (isStochasticMatrix_deterministicPolicyMatrix d)
  rw [Matrix.isIrreducible_iff_exists_pow_pos hStoch.nonneg]
  intro i j
  refine ⟨1, Nat.zero_lt_one, ?_⟩
  rw [pow_one, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  fin_cases i <;> fin_cases j <;> cases d _ <;> norm_num [ergodicTwoStateMDP_apply]

/-- Negative `[Nontrivial]` witness: `absorbentUnichainMDP` is unichain but not ergodic. -/
theorem not_isErgodicMDP_absorbentUnichainMDP :
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧ ¬ IsErgodicMDP absorbentUnichainMDP :=
  ⟨inferInstance, inferInstance, fun hE ↦
    not_isIrreducible_absorbentUnichainMDP (fun _ ↦ true) (hE.isIrreducible_deterministic _)⟩

end ErgodicMDPWitnesses

/-! ### 2. History-Dependent Randomized Policies and Derman–Strauch Marginal Equivalence -/

section HistoryPolicies

/-- Local observable history `((s_0, a_0), ..., (s_{t-1}, a_{t-1}), s_t)` at epoch `t`. -/
abbrev LocalHistory (S A : Type*) (t : ℕ) := (Fin t → S × A) × S
/-- Local state-action-reward history `((s_0, a_0, r_0), ..., (s_{t-1}, a_{t-1}, r_{t-1}), s_t)`
at epoch `t`. -/
abbrev LocalRewardHistory (S A : Type*) (t : ℕ) := (Fin t → S × A × ℝ) × S
/-- History-dependent randomized decision rule family `u_t(· | h_t)`. -/
abbrev HistoryPolicy (S A : Type*) := ∀ t : ℕ, LocalHistory S A t → A → ℝ

/-- Equivalence splitting a length-`(t + 1)` local history `LocalHistory S A (t + 1)` into its
length-`t` prefix history `LocalHistory S A t`, step-`t` action `A`, and terminal state `S`. -/
def localHistorySuccEquiv (S A : Type*) (t : ℕ) :
    LocalHistory S A (t + 1) ≃ LocalHistory S A t × A × S where
  toFun h := ((fun k ↦ h.1 k.castSucc, (h.1 (Fin.last t)).1), (h.1 (Fin.last t)).2, h.2)
  invFun x := (Fin.snoc x.1.1 (x.1.2, x.2.1), x.2.2)
  left_inv h := by
    rcases h with ⟨seq, s⟩
    refine Prod.ext (funext fun k ↦ ?_) rfl
    refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp
  right_inv x := by
    rcases x with ⟨⟨seq, s⟩, a, s'⟩
    refine Prod.ext (Prod.ext (funext fun k ↦ ?_) ?_) (Prod.ext ?_ rfl) <;> simp

section HistoryTrajectories

variable {S A : Type*}

@[simp, grind =]
lemma localHistorySuccEquiv_apply (t : ℕ) (h : LocalHistory S A (t + 1)) :
    localHistorySuccEquiv S A t h =
      ((fun k ↦ h.1 k.castSucc, (h.1 (Fin.last t)).1), (h.1 (Fin.last t)).2, h.2) := rfl

@[simp, grind =]
lemma localHistorySuccEquiv_symm_apply (t : ℕ) (x : LocalHistory S A t × A × S) :
    (localHistorySuccEquiv S A t).symm x = (Fin.snoc x.1.1 (x.1.2, x.2.1), x.2.2) := rfl

/-- A history-dependent policy `u` is valid if `u t h` is a probability distribution on `A` for
every epoch `t` and local history `h`. -/
def IsHistoryPolicy [Fintype A] (u : HistoryPolicy S A) : Prop :=
  ∀ t h, IsProbDist (u t h)

lemma isHistoryPolicy_def [Fintype A] (u : HistoryPolicy S A) :
    IsHistoryPolicy u = (∀ t h, IsProbDist (u t h)) := rfl

@[simp, grind =]
lemma isHistoryPolicy_iff [Fintype A] (u : HistoryPolicy S A) :
    IsHistoryPolicy u ↔ ∀ t h, IsProbDist (u t h) := Iff.rfl

/-- At every epoch `t` and history `h`, a valid history policy gives a probability distribution. -/
lemma IsHistoryPolicy.isProbDist [Fintype A] {u : HistoryPolicy S A} (hu : IsHistoryPolicy u)
    (t : ℕ) (h : LocalHistory S A t) : IsProbDist (u t h) := hu t h

/-- Exact finite-horizon probability distribution over local histories `LocalHistory S A t`
induced by kernel `P`, initial state distribution `ν₀`, and history policy `u`. -/
def historyDist (P : S → A → S → ℝ) (ν₀ : S → ℝ) (u : HistoryPolicy S A) :
    ∀ t : ℕ, LocalHistory S A t → ℝ
  | 0, h => ν₀ h.2
  | t + 1, h =>
      let last := h.1 (Fin.last t)
      let pref : LocalHistory S A t := (fun k ↦ h.1 k.castSucc, last.1)
      historyDist P ν₀ u t pref * u t pref last.2 * P last.1 last.2 h.2

@[simp, grind =]
lemma historyDist_zero (P : S → A → S → ℝ) (ν₀ : S → ℝ) (u : HistoryPolicy S A)
    (h : LocalHistory S A 0) : historyDist P ν₀ u 0 h = ν₀ h.2 := rfl

@[simp, grind =]
lemma historyDist_succ (P : S → A → S → ℝ) (ν₀ : S → ℝ) (u : HistoryPolicy S A) (t : ℕ)
    (h : LocalHistory S A (t + 1)) :
    historyDist P ν₀ u (t + 1) h =
      historyDist P ν₀ u t (fun k ↦ h.1 k.castSucc, (h.1 (Fin.last t)).1) *
        u t (fun k ↦ h.1 k.castSucc, (h.1 (Fin.last t)).1) (h.1 (Fin.last t)).2 *
        P (h.1 (Fin.last t)).1 (h.1 (Fin.last t)).2 h.2 := rfl

/-- For an MDP transition kernel `P`, initial probability distribution `ν₀`, and valid history
policy `u`, `historyDist P ν₀ u t` is a probability distribution on `LocalHistory S A t`. -/
theorem isProbDist_historyDist [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {u : HistoryPolicy S A}
    (hu : IsHistoryPolicy u) (t : ℕ) : IsProbDist (historyDist P ν₀ u t) := by
  induction t with
  | zero =>
      rw [isProbDist_iff]
      refine ⟨fun h ↦ hν₀.nonneg h.2, ?_⟩
      rw [Fintype.sum_prod_type, Fintype.sum_unique]
      simpa only [historyDist_zero] using hν₀.sum_eq_one
  | succ t ih =>
      rw [isProbDist_iff]
      refine ⟨fun h ↦ mul_nonneg (mul_nonneg (ih.nonneg _) ((hu t _).nonneg _))
        (hP.nonneg _ _ _), ?_⟩
      rw [Fintype.sum_equiv (localHistorySuccEquiv S A t) (historyDist P ν₀ u (t + 1))
        (fun x ↦ historyDist P ν₀ u t x.1 * u t x.1 x.2.1 * P x.1.2 x.2.1 x.2.2) (fun _ ↦ rfl),
        Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun h _ ↦ ?_).trans ih.sum_eq_one
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hP.sum_eq_one, mul_one, ← Finset.mul_sum, (hu t h).sum_eq_one,
        mul_one]

end HistoryTrajectories

section HistoryMarginals

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Time-`t` state marginal distribution induced by `(P, ν₀, u)`. -/
def stateDist (P : S → A → S → ℝ) (ν₀ : S → ℝ) (u : HistoryPolicy S A) (t : ℕ) (s : S) : ℝ :=
  ∑ h : LocalHistory S A t, if h.2 = s then historyDist P ν₀ u t h else 0
lemma stateDist_def (P : S → A → S → ℝ) (ν₀ : S → ℝ) (u : HistoryPolicy S A) (t : ℕ) :
    stateDist P ν₀ u t =
      fun s ↦ ∑ h : LocalHistory S A t, if h.2 = s then historyDist P ν₀ u t h else 0 := rfl
lemma stateDist_apply (P : S → A → S → ℝ) (ν₀ : S → ℝ) (u : HistoryPolicy S A) (t : ℕ) (s : S) :
    stateDist P ν₀ u t s =
      ∑ h : LocalHistory S A t, if h.2 = s then historyDist P ν₀ u t h else 0 := rfl
@[simp, grind =]
lemma stateDist_zero (P : S → A → S → ℝ) (ν₀ : S → ℝ) (u : HistoryPolicy S A) (s : S) :
    stateDist P ν₀ u 0 s = ν₀ s := by
  rw [stateDist_apply, Fintype.sum_prod_type, Fintype.sum_unique]; simp [historyDist_zero]

/-- Time-`t` state–action marginal distribution induced by `(P, ν₀, u)`. -/
def stateActionDist (P : S → A → S → ℝ) (ν₀ : S → ℝ) (u : HistoryPolicy S A) (t : ℕ) (s : S)
    (a : A) : ℝ :=
  ∑ h : LocalHistory S A t, if h.2 = s then historyDist P ν₀ u t h * u t h a else 0
lemma stateActionDist_def (P : S → A → S → ℝ) (ν₀ : S → ℝ) (u : HistoryPolicy S A) (t : ℕ) :
    stateActionDist P ν₀ u t = fun s a ↦
      ∑ h : LocalHistory S A t, if h.2 = s then historyDist P ν₀ u t h * u t h a else 0 := rfl
lemma stateActionDist_apply (P : S → A → S → ℝ) (ν₀ : S → ℝ) (u : HistoryPolicy S A) (t : ℕ)
    (s : S) (a : A) :
    stateActionDist P ν₀ u t s a =
      ∑ h : LocalHistory S A t, if h.2 = s then historyDist P ν₀ u t h * u t h a else 0 := rfl

/-- `stateDist P ν₀ u t` is a probability distribution on `S`. -/
theorem isProbDist_stateDist {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ}
    (hν₀ : IsProbDist ν₀) {u : HistoryPolicy S A} (hu : IsHistoryPolicy u) (t : ℕ) :
    IsProbDist (stateDist P ν₀ u t) := by
  have hhd := isProbDist_historyDist hP hν₀ hu t
  rw [isProbDist_iff]
  refine ⟨fun s ↦ Finset.sum_nonneg fun h _ ↦ by split_ifs; exacts [hhd.nonneg h, le_rfl], ?_⟩
  simp_rw [stateDist_apply]; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; exact hhd.sum_eq_one

/-- Nonnegativity of `stateActionDist P ν₀ u t s a`. -/
theorem stateActionDist_nonneg {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ}
    (hν₀ : IsProbDist ν₀) {u : HistoryPolicy S A} (hu : IsHistoryPolicy u) (t : ℕ) (s : S)
    (a : A) : 0 ≤ stateActionDist P ν₀ u t s a := by
  have hhd := isProbDist_historyDist hP hν₀ hu t
  exact Finset.sum_nonneg fun h _ ↦ by
    split_ifs
    · exact mul_nonneg (hhd.nonneg h) ((hu t h).nonneg a)
    · exact le_rfl

/-- Marginalizing `stateActionDist` over actions recovers `stateDist`. -/
theorem sum_stateActionDist_action (P : S → A → S → ℝ) (ν₀ : S → ℝ) {u : HistoryPolicy S A}
    (hu : IsHistoryPolicy u) (t : ℕ) (s : S) :
    ∑ a : A, stateActionDist P ν₀ u t s a = stateDist P ν₀ u t s := by
  simp_rw [stateActionDist_apply, stateDist_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  by_cases hs : h.2 = s
  · simp only [hs, ↓reduceIte, ← Finset.mul_sum, (hu t h).sum_eq_one, mul_one]
  · simp [hs]

/-- Total mass of `stateActionDist P ν₀ u t` over `S × A` equals `1`. -/
theorem sum_stateActionDist {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ}
    (hν₀ : IsProbDist ν₀) {u : HistoryPolicy S A} (hu : IsHistoryPolicy u) (t : ℕ) :
    ∑ s : S, ∑ a : A, stateActionDist P ν₀ u t s a = 1 := by
  simp_rw [sum_stateActionDist_action P ν₀ hu t]
  exact (isProbDist_stateDist hP hν₀ hu t).sum_eq_one

/-- Exact one-step forward evolution of `stateDist` from `stateActionDist`. -/
theorem stateDist_succ (P : S → A → S → ℝ) (ν₀ : S → ℝ) (u : HistoryPolicy S A) (t : ℕ)
    (s' : S) :
    stateDist P ν₀ u (t + 1) s' =
      ∑ s : S, ∑ a : A, stateActionDist P ν₀ u t s a * P s a s' := by
  rw [stateDist_apply, Fintype.sum_equiv (localHistorySuccEquiv S A t)
    (fun h ↦ if h.2 = s' then historyDist P ν₀ u (t + 1) h else 0)
    (fun x ↦ if x.2.2 = s' then historyDist P ν₀ u t x.1 * u t x.1 x.2.1 * P x.1.2 x.2.1 x.2.2
      else 0) (fun _ ↦ rfl), Fintype.sum_prod_type]
  have h1 : ∀ h : LocalHistory S A t,
      (∑ y : A × S, if y.2 = s' then historyDist P ν₀ u t h * u t h y.1 * P h.2 y.1 y.2 else 0) =
        ∑ a : A, ∑ s : S,
          (if h.2 = s then historyDist P ν₀ u t h * u t h a else 0) * P s a s' := fun h ↦ by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_single h.2]
    · simp
    · intro s _ hs; simp [hs.symm]
    · intro hmem; exact (hmem (Finset.mem_univ h.2)).elim
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [stateActionDist_apply, Finset.sum_mul]

/-- Expected stage-`t` cost under `(P, ν₀, c, u)`. -/
def historyStageCost (P : S → A → S → ℝ) (ν₀ : S → ℝ) (c : S → A → ℝ) (u : HistoryPolicy S A)
    (t : ℕ) : ℝ :=
  ∑ s : S, ∑ a : A, stateActionDist P ν₀ u t s a * c s a

lemma historyStageCost_def (P : S → A → S → ℝ) (ν₀ : S → ℝ) (c : S → A → ℝ)
    (u : HistoryPolicy S A) :
    historyStageCost P ν₀ c u =
      fun t ↦ ∑ s : S, ∑ a : A, stateActionDist P ν₀ u t s a * c s a := rfl

lemma historyStageCost_apply (P : S → A → S → ℝ) (ν₀ : S → ℝ) (c : S → A → ℝ)
    (u : HistoryPolicy S A) (t : ℕ) :
    historyStageCost P ν₀ c u t =
      ∑ s : S, ∑ a : A, stateActionDist P ν₀ u t s a * c s a := rfl

/-- Additivity of `historyStageCost` in the one-step cost function `c₁ + c₂`. -/
@[simp, grind =]
theorem historyStageCost_add (P : S → A → S → ℝ) (ν₀ : S → ℝ) (c₁ c₂ : S → A → ℝ)
    (u : HistoryPolicy S A) (t : ℕ) :
    historyStageCost P ν₀ (c₁ + c₂) u t =
      historyStageCost P ν₀ c₁ u t + historyStageCost P ν₀ c₂ u t := by
  simp_rw [historyStageCost_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar-multiplication homogeneity of `historyStageCost` in the one-step cost function `k • c`.
-/
@[simp, grind =]
theorem historyStageCost_smul (P : S → A → S → ℝ) (ν₀ : S → ℝ) (k : ℝ) (c : S → A → ℝ)
    (u : HistoryPolicy S A) (t : ℕ) :
    historyStageCost P ν₀ (k • c) u t = k * historyStageCost P ν₀ c u t := by
  simp_rw [historyStageCost_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Finite-horizon Cesàro average expected cost over epochs `0, ..., T - 1`. -/
noncomputable def historyCesaroAvg (P : S → A → S → ℝ) (ν₀ : S → ℝ) (c : S → A → ℝ)
    (u : HistoryPolicy S A) (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, historyStageCost P ν₀ c u t

lemma historyCesaroAvg_def (P : S → A → S → ℝ) (ν₀ : S → ℝ) (c : S → A → ℝ)
    (u : HistoryPolicy S A) :
    historyCesaroAvg P ν₀ c u =
      fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, historyStageCost P ν₀ c u t := rfl

lemma historyCesaroAvg_apply (P : S → A → S → ℝ) (ν₀ : S → ℝ) (c : S → A → ℝ)
    (u : HistoryPolicy S A) (T : ℕ) :
    historyCesaroAvg P ν₀ c u T =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, historyStageCost P ν₀ c u t := rfl

/-- Additivity of `historyCesaroAvg` in the one-step cost function `c₁ + c₂`. -/
@[simp, grind =]
theorem historyCesaroAvg_add (P : S → A → S → ℝ) (ν₀ : S → ℝ) (c₁ c₂ : S → A → ℝ)
    (u : HistoryPolicy S A) (T : ℕ) :
    historyCesaroAvg P ν₀ (c₁ + c₂) u T =
      historyCesaroAvg P ν₀ c₁ u T + historyCesaroAvg P ν₀ c₂ u T := by
  simp_rw [historyCesaroAvg_apply, historyStageCost_add, Finset.sum_add_distrib, mul_add]

/-- Scalar-multiplication homogeneity of `historyCesaroAvg` in the one-step cost function `k • c`.
-/
@[simp, grind =]
theorem historyCesaroAvg_smul (P : S → A → S → ℝ) (ν₀ : S → ℝ) (k : ℝ) (c : S → A → ℝ)
    (u : HistoryPolicy S A) (T : ℕ) :
    historyCesaroAvg P ν₀ (k • c) u T = k * historyCesaroAvg P ν₀ c u T := by
  simp_rw [historyCesaroAvg_apply, historyStageCost_smul, ← Finset.mul_sum]
  ring

end HistoryMarginals

section HistoryEmbeddings
variable {S A : Type*}

/-- Embedding of a nonstationary Markov strategy `σ : ℕ → Matrix S A ℝ` as a `HistoryPolicy`. -/
def HistoryPolicy.ofMarkovStrategy (σ : ℕ → Matrix S A ℝ) : HistoryPolicy S A :=
  fun t h a ↦ σ t h.2 a
lemma HistoryPolicy.ofMarkovStrategy_def (σ : ℕ → Matrix S A ℝ) :
    HistoryPolicy.ofMarkovStrategy σ = fun t h a ↦ σ t h.2 a := rfl
@[simp, grind =] lemma HistoryPolicy.ofMarkovStrategy_apply (σ : ℕ → Matrix S A ℝ) (t : ℕ)
    (h : LocalHistory S A t) (a : A) : HistoryPolicy.ofMarkovStrategy σ t h a = σ t h.2 a := rfl

/-- Embedding of a stationary randomized policy `π : Matrix S A ℝ` as a `HistoryPolicy`. -/
def HistoryPolicy.ofStationary (π : Matrix S A ℝ) : HistoryPolicy S A := fun _ h a ↦ π h.2 a
lemma HistoryPolicy.ofStationary_def (π : Matrix S A ℝ) :
    HistoryPolicy.ofStationary π = fun _ h a ↦ π h.2 a := rfl
@[simp, grind =] lemma HistoryPolicy.ofStationary_apply (π : Matrix S A ℝ) (t : ℕ)
    (h : LocalHistory S A t) (a : A) : HistoryPolicy.ofStationary π t h a = π h.2 a := rfl

/-- Embedding of a stationary deterministic policy `d : S → A` as a `HistoryPolicy`. -/
noncomputable def HistoryPolicy.ofDeterministic (d : S → A) : HistoryPolicy S A :=
  HistoryPolicy.ofStationary (deterministicPolicyMatrix d)
lemma HistoryPolicy.ofDeterministic_def (d : S → A) :
    HistoryPolicy.ofDeterministic d = HistoryPolicy.ofStationary (deterministicPolicyMatrix d) :=
  rfl
@[simp, grind =] lemma HistoryPolicy.ofDeterministic_apply (d : S → A) (t : ℕ)
    (h : LocalHistory S A t) (a : A) :
    HistoryPolicy.ofDeterministic d t h a = deterministicPolicyMatrix d h.2 a := rfl

/-- Restriction of a policy observing state-action-reward histories `(s_l, a_l, r(s_l, a_l))`
to `HistoryPolicy S A` under reward function `r : S → A → ℝ`. -/
def HistoryPolicy.ofRewardHistory (r : S → A → ℝ)
    (v : ∀ t : ℕ, LocalRewardHistory S A t → A → ℝ) : HistoryPolicy S A :=
  fun t h a ↦ v t (fun k ↦ ((h.1 k).1, (h.1 k).2, r (h.1 k).1 (h.1 k).2), h.2) a
lemma HistoryPolicy.ofRewardHistory_def (r : S → A → ℝ)
    (v : ∀ t : ℕ, LocalRewardHistory S A t → A → ℝ) :
    HistoryPolicy.ofRewardHistory r v =
      fun t h a ↦ v t (fun k ↦ ((h.1 k).1, (h.1 k).2, r (h.1 k).1 (h.1 k).2), h.2) a := rfl
@[simp, grind =] lemma HistoryPolicy.ofRewardHistory_apply (r : S → A → ℝ)
    (v : ∀ t : ℕ, LocalRewardHistory S A t → A → ℝ) (t : ℕ) (h : LocalHistory S A t) (a : A) :
    HistoryPolicy.ofRewardHistory r v t h a =
      v t (fun k ↦ ((h.1 k).1, (h.1 k).2, r (h.1 k).1 (h.1 k).2), h.2) a := rfl

/-- Embedding of a Markovian deterministic policy `d : ℕ → S → A` ($\mathcal{U}^{\mathrm{MD}}$)
as a `HistoryPolicy`. -/
noncomputable def HistoryPolicy.ofMarkovDeterministic (d : ℕ → S → A) : HistoryPolicy S A :=
  HistoryPolicy.ofMarkovStrategy fun t ↦ deterministicPolicyMatrix (d t)
lemma HistoryPolicy.ofMarkovDeterministic_def (d : ℕ → S → A) :
    HistoryPolicy.ofMarkovDeterministic d =
      HistoryPolicy.ofMarkovStrategy fun t ↦ deterministicPolicyMatrix (d t) := rfl
@[simp, grind =] lemma HistoryPolicy.ofMarkovDeterministic_apply (d : ℕ → S → A) (t : ℕ)
    (h : LocalHistory S A t) (a : A) :
    HistoryPolicy.ofMarkovDeterministic d t h a = deterministicPolicyMatrix (d t) h.2 a := rfl

/-- Every state-action-reward history policy with probability distributions on actions induces a
valid `HistoryPolicy`. -/
theorem isHistoryPolicy_ofRewardHistory [Fintype A] (r : S → A → ℝ)
    {v : ∀ t : ℕ, LocalRewardHistory S A t → A → ℝ} (hv : ∀ t h, IsProbDist (v t h)) :
    IsHistoryPolicy (HistoryPolicy.ofRewardHistory r v) :=
  fun t _ ↦ hv t _

/-- Every Markov strategy embeds as a valid history-dependent policy. -/
theorem isHistoryPolicy_ofMarkovStrategy [Fintype A] {σ : ℕ → Matrix S A ℝ}
    (hσ : IsMarkovStrategy σ) : IsHistoryPolicy (HistoryPolicy.ofMarkovStrategy σ) :=
  fun t h ↦ isProbDist_iff.mpr ⟨fun a ↦ (hσ t).nonneg h.2 a, (hσ t).row_sum h.2⟩

/-- Every Markovian deterministic policy embeds as a valid history-dependent policy. -/
theorem isHistoryPolicy_ofMarkovDeterministic [Fintype A] (d : ℕ → S → A) :
    IsHistoryPolicy (HistoryPolicy.ofMarkovDeterministic d) :=
  isHistoryPolicy_ofMarkovStrategy fun t ↦ isStochasticMatrix_deterministicPolicyMatrix (d t)

/-- Every row-stochastic stationary policy embeds as a valid history-dependent policy. -/
theorem isHistoryPolicy_ofStationary [Fintype A] {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) : IsHistoryPolicy (HistoryPolicy.ofStationary π) :=
  isHistoryPolicy_ofMarkovStrategy (IsMarkovStrategy.stationary hπ)

/-- Every deterministic stationary policy embeds as a valid history-dependent policy. -/
theorem isHistoryPolicy_ofDeterministic [Fintype A] (d : S → A) :
    IsHistoryPolicy (HistoryPolicy.ofDeterministic d) :=
  isHistoryPolicy_ofStationary (isStochasticMatrix_deterministicPolicyMatrix d)
end HistoryEmbeddings

section HistoryOptimality

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

private lemma stateActionDist_ofMarkovStrategy
    (P : S → A → S → ℝ) (ν₀ : S → ℝ) (σ : ℕ → Matrix S A ℝ) (t : ℕ) (s : S) (a : A) :
    stateActionDist P ν₀ (HistoryPolicy.ofMarkovStrategy σ) t s a =
      stateDist P ν₀ (HistoryPolicy.ofMarkovStrategy σ) t s * σ t s a := by
  rw [stateActionDist_apply, stateDist_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  by_cases hs : h.2 = s <;> simp [hs]

private lemma sum_stateDist_ofMarkovStrategy_mul
    (P : S → A → S → ℝ) (ν₀ : S → ℝ) (σ : ℕ → Matrix S A ℝ) :
    ∀ (t : ℕ) (f : S → ℝ),
      ∑ s : S, stateDist P ν₀ (HistoryPolicy.ofMarkovStrategy σ) t s * f s =
        ∑ s₀ : S, ν₀ s₀ * mdpStrategyTransitionOp P σ t f s₀
  | 0, f => by simp [mdpStrategyTransitionOp_zero]
  | t + 1, f => by
      simp_rw [stateDist_succ, stateActionDist_ofMarkovStrategy, Finset.sum_mul]
      calc ∑ s' : S, ∑ s : S, ∑ a : A,
            stateDist P ν₀ (HistoryPolicy.ofMarkovStrategy σ) t s * σ t s a * P s a s' * f s'
          = ∑ s : S, stateDist P ν₀ (HistoryPolicy.ofMarkovStrategy σ) t s *
              (mdpPolicyTransitionMatrix P (σ t) *ᵥ f) s := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp_rw [Matrix.mulVec, dotProduct, mdpPolicyTransitionMatrix_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ s₀ : S, ν₀ s₀ * mdpStrategyTransitionOp P σ (t + 1) f s₀ := by
            rw [sum_stateDist_ofMarkovStrategy_mul P ν₀ σ t _]
            simp_rw [mdpStrategyTransitionOp_succ]

/-- Exact stage-cost identification for an embedded nonstationary Markov strategy. -/
theorem historyStageCost_ofMarkovStrategy (P : S → A → S → ℝ) (ν₀ : S → ℝ) (c : S → A → ℝ)
    (σ : ℕ → Matrix S A ℝ) (t : ℕ) :
    historyStageCost P ν₀ c (HistoryPolicy.ofMarkovStrategy σ) t =
      ∑ s : S, ν₀ s * mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s := by
  rw [historyStageCost_apply]
  trans ∑ s : S, stateDist P ν₀ (HistoryPolicy.ofMarkovStrategy σ) t s * mdpPolicyCost c (σ t) s
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [stateActionDist_ofMarkovStrategy, mdpPolicyCost_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  · exact sum_stateDist_ofMarkovStrategy_mul P ν₀ σ t _

/-- Exact stage-cost identification for an embedded stationary randomized policy. -/
theorem historyStageCost_ofStationary (P : S → A → S → ℝ) (ν₀ : S → ℝ) (c : S → A → ℝ)
    (π : Matrix S A ℝ) (t : ℕ) :
    historyStageCost P ν₀ c (HistoryPolicy.ofStationary π) t =
      ∑ s : S, ν₀ s * (((mdpPolicyTransitionMatrix P π) ^ t) *ᵥ mdpPolicyCost c π) s := by
  change historyStageCost P ν₀ c (HistoryPolicy.ofMarkovStrategy fun _ ↦ π) t = _
  rw [historyStageCost_ofMarkovStrategy]; simp_rw [mdpStrategyTransitionOp_stationary_eq_pow_mulVec]

/-- Cesàro average cost of an embedded unichain stationary policy converges to `policyAverageCost`.
-/
theorem tendsto_historyCesaroAvg_ofStationary {P : S → A → S → ℝ} (c : S → A → ℝ) {ν₀ : S → ℝ}
    (hν₀ : IsProbDist ν₀) {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    Tendsto (historyCesaroAvg P ν₀ c (HistoryPolicy.ofStationary π)) atTop
      (𝓝 (policyAverageCost c hPπ)) := by
  have hid : historyCesaroAvg P ν₀ c (HistoryPolicy.ofStationary π) = fun T : ℕ ↦
      ∑ s : S, ν₀ s * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        (((mdpPolicyTransitionMatrix P π) ^ t) *ᵥ mdpPolicyCost c π) s) := by
    funext T; rw [historyCesaroAvg_apply]; simp_rw [historyStageCost_ofStationary]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.mul_sum]; ring
  rw [hid]
  have hsum := tendsto_finsetSum Finset.univ fun s (_ : s ∈ Finset.univ) ↦
    (tendsto_const_nhds (x := ν₀ s)).mul (tendsto_cesaro_pow_mulVec_policyAverageCost c hPπ s)
  simpa only [← Finset.sum_mul, hν₀.sum_eq_one, one_mul] using hsum

/-- **Derman–Strauch marginal equivalence theorem:** for every history-dependent randomized policy
`u`, there exists a nonstationary Markov strategy `σ` generating the exact same state–action
marginal distribution at every epoch `t`. -/
theorem exists_isMarkovStrategy_stateActionDist_eq [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {u : HistoryPolicy S A}
    (hu : IsHistoryPolicy u) :
    ∃ σ : ℕ → Matrix S A ℝ, IsMarkovStrategy σ ∧
      ∀ t s a,
        stateActionDist P ν₀ (HistoryPolicy.ofMarkovStrategy σ) t s a =
          stateActionDist P ν₀ u t s a := by
  classical
  let a₀ : A := Classical.arbitrary A
  let σ : ℕ → Matrix S A ℝ := fun t ↦ Matrix.of fun s a ↦
    if 0 < stateDist P ν₀ u t s then stateActionDist P ν₀ u t s a / stateDist P ν₀ u t s
    else if a = a₀ then 1 else 0
  have hσ : IsMarkovStrategy σ := fun t ↦ (isStochasticMatrix_iff _).mpr ⟨fun s a ↦ by
    dsimp only [σ, Matrix.of_apply]
    split_ifs with hpos
    · exact div_nonneg (stateActionDist_nonneg hP hν₀ hu t s a) hpos.le
    · exact zero_le_one
    · exact le_rfl, fun s ↦ by
    dsimp only [σ, Matrix.of_apply]
    by_cases hpos : 0 < stateDist P ν₀ u t s
    · simp only [hpos, ↓reduceIte, ← Finset.sum_div, sum_stateActionDist_action P ν₀ hu t s,
        div_self hpos.ne']
    · simp [hpos]⟩
  have hkey (t : ℕ) (s : S) (a : A) :
      stateDist P ν₀ u t s * σ t s a = stateActionDist P ν₀ u t s a := by
    dsimp only [σ, Matrix.of_apply]
    by_cases hpos : 0 < stateDist P ν₀ u t s
    · simp only [hpos, ↓reduceIte, mul_div_cancel₀ _ hpos.ne']
    · have hs0 : stateDist P ν₀ u t s = 0 :=
        le_antisymm (not_lt.mp hpos) ((isProbDist_stateDist hP hν₀ hu t).nonneg s)
      have hsum0 : ∑ b : A, stateActionDist P ν₀ u t s b = 0 := by
        rw [sum_stateActionDist_action P ν₀ hu t s, hs0]
      rw [hs0, zero_mul, (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        stateActionDist_nonneg hP hν₀ hu t s b).mp hsum0 a (Finset.mem_univ a)]
  have hstate (t : ℕ) :
      ∀ s, stateDist P ν₀ (HistoryPolicy.ofMarkovStrategy σ) t s = stateDist P ν₀ u t s := by
    induction t with
    | zero => intro s; simp
    | succ t ih =>
        intro s'; rw [stateDist_succ, stateDist_succ]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        rw [stateActionDist_ofMarkovStrategy, ih s, hkey t s a]
  exact ⟨σ, hσ, fun t s a ↦ by rw [stateActionDist_ofMarkovStrategy, hstate t s, hkey t s a]⟩

/-- Uniform boundedness of `historyCesaroAvg P ν₀ c u`, guarding `Filter.liminf`. -/
theorem isBoundedUnder_historyCesaroAvg [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {u : HistoryPolicy S A} (hu : IsHistoryPolicy u) :
    IsBoundedUnder (· ≤ ·) atTop (historyCesaroAvg P ν₀ c u) ∧
      IsBoundedUnder (· ≥ ·) atTop (historyCesaroAvg P ν₀ c u) := by
  have : Nonempty S := hν₀.nonempty
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun sa : S × A ↦ |c sa.1 sa.2|)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans
    (Finset.le_sup' (fun sa : S × A ↦ |c sa.1 sa.2|)
      (Finset.mem_univ (Classical.arbitrary S, Classical.arbitrary A)))
  have hstage (t : ℕ) : |historyStageCost P ν₀ c u t| ≤ M := by
    rw [historyStageCost_apply]
    calc |∑ s : S, ∑ a : A, stateActionDist P ν₀ u t s a * c s a|
        ≤ ∑ s : S, ∑ a : A, |stateActionDist P ν₀ u t s a * c s a| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ s : S, ∑ a : A, stateActionDist P ν₀ u t s a * M :=
          Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ by
            rw [abs_mul, abs_of_nonneg (stateActionDist_nonneg hP hν₀ hu t s a)]
            exact mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun sa : S × A ↦ |c sa.1 sa.2|) (Finset.mem_univ (s, a)))
              (stateActionDist_nonneg hP hν₀ hu t s a)
      _ = M := by simp_rw [← Finset.sum_mul, sum_stateActionDist hP hν₀ hu t, one_mul]
  have habs (T : ℕ) : |historyCesaroAvg P ν₀ c u T| ≤ M := by
    rw [historyCesaroAvg_apply]
    by_cases hT : T = 0
    · subst hT; simp only [Nat.cast_zero, div_zero, zero_mul, abs_zero]; exact hM0
    · have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / (T : ℝ)) * |∑ t ∈ Finset.range T, historyStageCost P ν₀ c u t|
          ≤ (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, M :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun t _ ↦ hstage t)) (by positivity)
        _ = M := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hTpos.ne']
  exact ⟨⟨M, eventually_map.mpr <| Eventually.of_forall fun T ↦ (abs_le.mp (habs T)).2⟩,
    ⟨-M, eventually_map.mpr <| Eventually.of_forall fun T ↦ (abs_le.mp (habs T)).1⟩⟩

/-- **Optimality of `optimalAverageCost` over all history-dependent randomized policies:**
for every valid history policy `u`, `optimalAverageCost hU c ≤ liminf (historyCesaroAvg ...)`. -/
theorem optimalAverageCost_le_liminf_historyCesaroAvg [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {u : HistoryPolicy S A} (hu : IsHistoryPolicy u) :
    optimalAverageCost hU c ≤ Filter.liminf (historyCesaroAvg P ν₀ c u) atTop := by
  obtain ⟨σ, hσ, hmarg⟩ :=
    exists_isMarkovStrategy_stateActionDist_eq hU.isMDPTransitionKernel hν₀ hu
  have hces (T : ℕ) : historyCesaroAvg P ν₀ c u T =
      ∑ s : S, ν₀ s * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s) := by
    rw [historyCesaroAvg_apply]
    have hst (t : ℕ) : historyStageCost P ν₀ c u t =
        ∑ s : S, ν₀ s * mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s := by
      rw [← historyStageCost_ofMarkovStrategy]; simp_rw [historyStageCost_apply, hmarg]
    simp_rw [hst]; rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.mul_sum]; ring
  have hlow (T : ℕ) (hT : 1 ≤ T) :
      optimalAverageCost hU c - 2 * ‖optimalAverageBias hU c‖ / (T : ℝ) ≤
        historyCesaroAvg P ν₀ c u T := by
    rw [hces T]
    have hsum1 : optimalAverageCost hU c - 2 * ‖optimalAverageBias hU c‖ / (T : ℝ) =
        ∑ s : S, ν₀ s * (optimalAverageCost hU c - 2 * ‖optimalAverageBias hU c‖ / (T : ℝ)) := by
      rw [← Finset.sum_mul, hν₀.sum_eq_one, one_mul]
    rw [hsum1]
    exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (cesaro_mdpStrategyTransitionOp_ge_sub_div hU c hσ hT s) (hν₀.nonneg s)
  have hBdd := isBoundedUnder_historyCesaroAvg hU.isMDPTransitionKernel c hν₀ hu
  refine le_of_forall_lt fun b hb ↦ lt_of_lt_of_le
    (by linarith : b < optimalAverageCost hU c - (optimalAverageCost hU c - b) / 2)
    (le_liminf_of_le hBdd.1.isCoboundedUnder_ge ?_)
  have hlim :
      Tendsto (fun T : ℕ ↦ optimalAverageCost hU c - 2 * ‖optimalAverageBias hU c‖ / (T : ℝ))
        atTop (𝓝 (optimalAverageCost hU c)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := optimalAverageCost hU c)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (2 * ‖optimalAverageBias hU c‖))
  filter_upwards [hlim.eventually (eventually_gt_nhds
    (by linarith : optimalAverageCost hU c - (optimalAverageCost hU c - b) / 2 <
      optimalAverageCost hU c)), eventually_ge_atTop 1] with T hT hT1
  exact hT.le.trans (hlow T hT1)

/-- If the Cesàro average cost of a valid history policy `u` converges to `L`, then
`optimalAverageCost hU c ≤ L`. -/
theorem optimalAverageCost_le_of_tendsto_historyCesaroAvg [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀)
    {u : HistoryPolicy S A} (hu : IsHistoryPolicy u) {L : ℝ}
    (hL : Tendsto (historyCesaroAvg P ν₀ c u) atTop (𝓝 L)) :
    optimalAverageCost hU c ≤ L := by
  rw [← hL.liminf_eq]
  exact optimalAverageCost_le_liminf_historyCesaroAvg hU c hν₀ hu

end HistoryOptimality

end HistoryPolicies

end Papers.arxiv_2507_22335
