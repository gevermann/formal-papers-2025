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

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite Markov Decision Processes, Policy Classes, and Trajectory Laws

Formalization of Section 2.2 (discrete-time finite Markov decision processes, admissible
state-action pairs, the six policy classes $\mathcal{U}^{\mathrm{RH}},
\mathcal{U}^{\mathrm{RM}}, \mathcal{U}^{\mathrm{RS}}, \mathcal{U}^{\mathrm{DH}},
\mathcal{U}^{\mathrm{DM}}, \mathcal{U}^{\mathrm{DS}}$, the Ionescu–Tulcea trajectory probability
space $(\Omega, \mathcal{F}, \mathbb{P}_{s_0}^u)$, induced stationary transition matrices, and
finite-horizon accumulated reward support) of Li Xia and Jinyan Pan, *Markov Decision Processes
with Value-at-Risk Criterion* (`arXiv:2507.22355`).

## Main declarations

- `Papers.«arxiv-2507.22355».FiniteMDP`, `FiniteMDP.stepPMF`, `FiniteMDP.rewardSupport`:
  finite-state/finite-action MDP tuple, transition probability mass functions, and reward support
  $\Lambda$.
- `Papers.«arxiv-2507.22355».History`, `History.snoc`, `History.head`, `History.ofPrefix`:
  finite state-action histories $\mathcal{H}_t = \mathcal{K}^t \times \mathcal{S}$ and trajectory
  prefix extraction.
- `Papers.«arxiv-2507.22355».RHPolicy`, `RMPolicy`, `RSPolicy`, `DHPolicy`, `DMPolicy`,
  `DSPolicy`: the six admissible policy classes and canonical coherent inclusions.
- `Papers.«arxiv-2507.22355».Trajectory`, `stepKernel`, `initMeasure`, `trajProb`,
  `policyEvalFrom`, `integral_prefix_eq_policyEvalFrom`: Ionescu–Tulcea path measure
  $\mathbb{P}_{s_0}^u$ and exact finite-horizon expectation / prefix marginal formulas.
- `Papers.«arxiv-2507.22355».FiniteMDP.policyMatrix`, `isStochasticMatrix_policyMatrix`,
  `trajProb_state_eq_pow`, `trajProb_state_action_eq_pow`: induced stochastic matrix of a
  stationary policy and exact $t$-step state and state-action marginals.
- `Papers.«arxiv-2507.22355».accumReward`, `horizonRewardSupport`,
  `accumReward_mem_horizonRewardSupport_ae`: finite-horizon accumulated reward $R_{0:T}$ and its
  almost-sure finite support $\Lambda_0$.

## Source correspondence

- `VaR_MDP_v11.tex`, Section 2.2 (lines 538–618) and
  Section 4 (lines 1181–1185): `FiniteMDP`, `History`, `RHPolicy`, `RMPolicy`, `RSPolicy`,
  `DHPolicy`, `DMPolicy`, `DSPolicy`, `trajProb`, `accumReward`, `horizonRewardSupport`.
-/

@[expose] public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2507_22355

/-! ### 1. Finite MDPs, Transition PMFs, and Reward Support -/

/-- A discrete-time finite Markov decision process
$\langle \mathcal{S}, \mathcal{A}, (\mathcal{A}(s), s \in \mathcal{S}), P, r \rangle$ with
nonempty admissible action sets $\mathcal{A}(s) \subseteq \mathcal{A}$, transition probabilities
$P(\cdot \mid s, a)$ for admissible pairs $(s, a) \in \mathcal{K}$, and reward function
$r : \mathcal{S} \times \mathcal{A} \to \mathbb{R}$. -/
@[ext]
structure FiniteMDP (S A : Type*) [Fintype S] [Fintype A] where
  /-- Admissible action set $\mathcal{A}(s) \subseteq \mathcal{A}$ at each state `s`. -/
  adm : S → Finset A
  adm_nonempty : ∀ s, (adm s).Nonempty
  /-- Transition kernel $P(s' \mid s, a)$ giving the probability of `s'` from `(s, a)`. -/
  trans : S → A → S → ℝ
  trans_nonneg : ∀ s a, a ∈ adm s → ∀ s', 0 ≤ trans s a s'
  trans_sum_eq_one : ∀ s a, a ∈ adm s → ∑ s' : S, trans s a s' = 1
  /-- Instantaneous reward/cost $r(s, a)$ earned at state `s` under action `a`. -/
  reward : S → A → ℝ

namespace FiniteMDP

variable {S A : Type*} [Fintype S] [Fintype A]

/-- For any admissible state-action pair `(s, a)`, `M.trans s a` is a finite probability
distribution on `S`. -/
lemma isProbDist_trans (M : FiniteMDP S A) {s : S} {a : A} (ha : a ∈ M.adm s) :
    IsProbDist (M.trans s a) :=
  ⟨M.trans_nonneg s a ha, M.trans_sum_eq_one s a ha⟩

/-- Transition probability mass function at state `s` and action `a`: uses `M.trans s a` when
`a ∈ M.adm s` and defaults to `PMF.pure s` otherwise. -/
noncomputable def stepPMF (M : FiniteMDP S A) (s : S) (a : A) : PMF S :=
  by classical exact if h : a ∈ M.adm s then (M.isProbDist_trans h).toPMF else PMF.pure s

/-- Unfolding formula for `FiniteMDP.stepPMF`. -/
lemma stepPMF_def (M : FiniteMDP S A) (s : S) (a : A) :
    M.stepPMF s a =
      by classical exact if h : a ∈ M.adm s then (M.isProbDist_trans h).toPMF else PMF.pure s :=
  rfl

/-- For an admissible action `a ∈ M.adm s`, `M.stepPMF s a` has real point mass `M.trans s a s'`
at `s'`. -/
@[simp, grind =]
lemma stepPMF_apply_of_mem (M : FiniteMDP S A) {s : S} {a : A} (ha : a ∈ M.adm s) (s' : S) :
    (M.stepPMF s a s').toReal = M.trans s a s' := by
  classical
  rw [stepPMF_def, dite_eq_left ha, IsProbDist.toReal_toPMF_apply]

/-- For an inadmissible action `a ∉ M.adm s`, `M.stepPMF s a` equals `PMF.pure s`. -/
@[simp]
lemma stepPMF_of_notMem (M : FiniteMDP S A) {s : S} {a : A} (ha : a ∉ M.adm s) :
    M.stepPMF s a = PMF.pure s := by
  classical
  rw [stepPMF_def, dite_eq_right ha]

/-- Finite support of instantaneous rewards $\Lambda := \{r(s, a) : (s, a) \in \mathcal{K}\}$. -/
noncomputable def rewardSupport (M : FiniteMDP S A) : Finset ℝ :=
  by classical exact Finset.univ.biUnion fun s : S ↦ (M.adm s).image (M.reward s)

/-- Unfolding formula for `FiniteMDP.rewardSupport`. -/
lemma rewardSupport_def (M : FiniteMDP S A) :
    M.rewardSupport =
      by classical exact Finset.univ.biUnion fun s : S ↦ (M.adm s).image (M.reward s) :=
  rfl

/-- Membership characterization for `FiniteMDP.rewardSupport`. -/
@[simp, grind =]
lemma mem_rewardSupport_iff (M : FiniteMDP S A) (x : ℝ) :
    x ∈ M.rewardSupport ↔ ∃ s : S, ∃ a ∈ M.adm s, M.reward s a = x := by
  classical
  simp [rewardSupport_def]

/-- Whenever the state space is nonempty, `M.rewardSupport` is nonempty. -/
lemma rewardSupport_nonempty (M : FiniteMDP S A) [Nonempty S] : M.rewardSupport.Nonempty := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨a, ha⟩ := M.adm_nonempty s
  exact ⟨M.reward s a, (M.mem_rewardSupport_iff _).mpr ⟨s, a, ha, rfl⟩⟩

end FiniteMDP

/-! ### 2. Histories and the Six Policy Classes -/

/-- A state-action history $h_t = (s_0, a_0, \dots, s_{t-1}, a_{t-1}, s_t)$ at decision epoch
`t`. -/
@[ext]
structure History (S A : Type*) (t : ℕ) where
  /-- Sequence of past `(state, action)` pairs at epochs `0, ..., t - 1`. -/
  pairs : Fin t → S × A
  /-- Current state $s_t$ at epoch `t`. -/
  last : S

namespace History

/-- Empty history at epoch `0` starting in state `s₀`. -/
def nil {S A : Type*} (s₀ : S) : History S A 0 := ⟨Fin.elim0, s₀⟩

/-- Unfolding formula for `History.nil`. -/
lemma nil_def {S A : Type*} (s₀ : S) : nil (A := A) s₀ = ⟨Fin.elim0, s₀⟩ := rfl

@[simp, grind =]
lemma nil_last {S A : Type*} (s₀ : S) : (nil (A := A) s₀).last = s₀ := rfl

/-- Extend a length-`t` history `h` by taking action `a` from `h.last` and transitioning to
`s'`. -/
def snoc {S A : Type*} {t : ℕ} (h : History S A t) (a : A) (s' : S) : History S A (t + 1) :=
  ⟨Fin.snoc h.pairs (h.last, a), s'⟩

/-- Unfolding formula for `History.snoc`. -/
lemma snoc_def {S A : Type*} {t : ℕ} (h : History S A t) (a : A) (s' : S) :
    h.snoc a s' = ⟨Fin.snoc h.pairs (h.last, a), s'⟩ := rfl

@[simp, grind =]
lemma snoc_last {S A : Type*} {t : ℕ} (h : History S A t) (a : A) (s' : S) :
    (h.snoc a s').last = s' := rfl

@[simp, grind =]
lemma snoc_pairs_castSucc {S A : Type*} {t : ℕ} (h : History S A t) (a : A) (s' : S)
    (i : Fin t) : (h.snoc a s').pairs i.castSucc = h.pairs i := by
  simp [snoc_def]

@[simp, grind =]
lemma snoc_pairs_last {S A : Type*} {t : ℕ} (h : History S A t) (a : A) (s' : S) :
    (h.snoc a s').pairs (Fin.last t) = (h.last, a) := by
  simp [snoc_def]

/-- Initial state $s_0$ of a history `h : History S A t`. -/
def head {S A : Type*} {t : ℕ} (h : History S A t) : S :=
  if ht : 0 < t then (h.pairs ⟨0, ht⟩).1 else h.last

/-- Unfolding formula for `History.head`. -/
lemma head_def {S A : Type*} {t : ℕ} (h : History S A t) :
    h.head = if ht : 0 < t then (h.pairs ⟨0, ht⟩).1 else h.last := rfl

@[simp]
lemma head_nil {S A : Type*} (s₀ : S) : (nil (A := A) s₀).head = s₀ := rfl

@[simp]
lemma head_snoc {S A : Type*} {t : ℕ} (h : History S A t) (a : A) (s' : S) :
    (h.snoc a s').head = h.head := by
  cases t with
  | zero =>
    simp only [head_def, Nat.zero_lt_succ, ↓reduceDIte, lt_self_iff_false, snoc_def]
    have h0 : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1) = Fin.last 0 := rfl
    rw [h0, Fin.snoc_last]
  | succ n =>
    simp only [head_def, Nat.zero_lt_succ, ↓reduceDIte, snoc_def]
    have h0 : (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) =
        (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc]

/-- Extract a length-`t` history from a trajectory prefix `x : Π i : Iic t, S × A`, using
the first `t` state-action pairs and `(x t).1` as the current state `last`. -/
def ofPrefix {S A : Type*} {t : ℕ} (x : Π _ : Iic t, S × A) : History S A t :=
  ⟨fun i ↦ x ⟨i.1, mem_Iic.mpr (Nat.le_of_lt i.2)⟩, (x ⟨t, mem_Iic.mpr le_rfl⟩).1⟩

/-- Unfolding formula for `History.ofPrefix`. -/
lemma ofPrefix_def {S A : Type*} {t : ℕ} (x : Π _ : Iic t, S × A) :
    ofPrefix x =
      ⟨fun i ↦ x ⟨i.1, mem_Iic.mpr (Nat.le_of_lt i.2)⟩, (x ⟨t, mem_Iic.mpr le_rfl⟩).1⟩ := rfl

@[simp, grind =]
lemma ofPrefix_last {S A : Type*} {t : ℕ} (x : Π _ : Iic t, S × A) :
    (ofPrefix x).last = (x ⟨t, mem_Iic.mpr le_rfl⟩).1 := rfl

@[simp, grind =]
lemma ofPrefix_pairs {S A : Type*} {t : ℕ} (x : Π _ : Iic t, S × A) (i : Fin t) :
    (ofPrefix x).pairs i = x ⟨i.1, mem_Iic.mpr (Nat.le_of_lt i.2)⟩ := rfl

@[simp]
lemma ofPrefix_zero {S A : Type*} (x : Π _ : Iic 0, S × A) :
    ofPrefix x = nil (x ⟨0, mem_Iic.mpr le_rfl⟩).1 :=
  History.ext (funext fun i ↦ Fin.elim0 i) rfl

/-- Extracting the history of a `(t + 1)`-prefix agrees with extending the history of its
`t`-restriction by `(x t).2` and `(x (t + 1)).1`. -/
lemma ofPrefix_succ_eq_snoc {S A : Type*} {t : ℕ} (x : Π _ : Iic (t + 1), S × A) :
    ofPrefix x =
      (ofPrefix (frestrictLe₂ (π := fun _ ↦ S × A) t.le_succ x)).snoc
        (x ⟨t, mem_Iic.mpr t.le_succ⟩).2 (x ⟨t + 1, mem_Iic.mpr le_rfl⟩).1 := by
  refine History.ext (funext fun i ↦ ?_) rfl
  refine Fin.lastCases ?_ ?_ i
  · simp [snoc_def, ofPrefix_def]
  · intro j; simp [snoc_def, ofPrefix_def, frestrictLe₂_apply]

end History

section Policies

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Randomized history-dependent policy $u \in \mathcal{U}^{\mathrm{RH}}$: at each epoch `t`
and history `h`, selects an action distribution supported in `M.adm h.last`. -/
@[ext]
structure RHPolicy (M : FiniteMDP S A) where
  /-- Action distribution selected at epoch `t` given history `h`. -/
  decide : (t : ℕ) → History S A t → PMF A
  mem_adm : ∀ t (h : History S A t) a, a ∈ (decide t h).support → a ∈ M.adm h.last

/-- Randomized Markov policy $u \in \mathcal{U}^{\mathrm{RM}}$: action distributions depend
only on the current epoch `t` and current state `s`. -/
@[ext]
structure RMPolicy (M : FiniteMDP S A) where
  /-- Action distribution selected at epoch `t` in state `s`. -/
  decide : ℕ → S → PMF A
  mem_adm : ∀ t s a, a ∈ (decide t s).support → a ∈ M.adm s

/-- Randomized stationary policy $u \in \mathcal{U}^{\mathrm{RS}}$: action distributions depend
only on the current state `s`. -/
@[ext]
structure RSPolicy (M : FiniteMDP S A) where
  /-- Stationary action distribution selected in state `s`. -/
  decide : S → PMF A
  mem_adm : ∀ s a, a ∈ (decide s).support → a ∈ M.adm s

/-- Deterministic history-dependent policy $u \in \mathcal{U}^{\mathrm{DH}}$: chooses an
admissible action `decide t h ∈ M.adm h.last` for each epoch `t` and history `h`. -/
@[ext]
structure DHPolicy (M : FiniteMDP S A) where
  /-- Action selected at epoch `t` given history `h`. -/
  decide : (t : ℕ) → History S A t → A
  mem_adm : ∀ t (h : History S A t), decide t h ∈ M.adm h.last

/-- Deterministic Markov policy $u \in \mathcal{U}^{\mathrm{DM}}$: chooses an admissible action
`decide t s ∈ M.adm s` for each epoch `t` and state `s`. -/
@[ext]
structure DMPolicy (M : FiniteMDP S A) where
  /-- Action selected at epoch `t` in state `s`. -/
  decide : ℕ → S → A
  mem_adm : ∀ t s, decide t s ∈ M.adm s

/-- Deterministic stationary policy $u \in \mathcal{U}^{\mathrm{DS}}$: chooses an admissible
action `decide s ∈ M.adm s` for each state `s`. -/
@[ext]
structure DSPolicy (M : FiniteMDP S A) where
  /-- Stationary action selected in state `s`. -/
  decide : S → A
  mem_adm : ∀ s, decide s ∈ M.adm s

section PolicyAPI

variable {M : FiniteMDP S A}

/-- Sum of real action probabilities over `M.adm h.last` equals `1` for any `u : RHPolicy M`. -/
lemma RHPolicy.sum_adm_toReal_eq_one (u : RHPolicy M) (t : ℕ) (h : History S A t) :
    ∑ a ∈ M.adm h.last, (u.decide t h a).toReal = 1 := by
  classical
  have hzero : ∀ a : A, a ∉ M.adm h.last → (u.decide t h a).toReal = 0 := fun a ha ↦ by
    have h0 : u.decide t h a = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr fun hs ↦ ha (u.mem_adm t h a hs)
    simp [h0]
  rw [Finset.sum_subset (Finset.subset_univ (M.adm h.last)) (fun a _ ha ↦ hzero a ha)]
  exact PMF.sum_toReal_eq_one (u.decide t h)

/-- Sum of real action probabilities over `M.adm s` equals `1` for any `u : RSPolicy M`. -/
lemma RSPolicy.sum_adm_toReal_eq_one (u : RSPolicy M) (s : S) :
    ∑ a ∈ M.adm s, (u.decide s a).toReal = 1 := by
  classical
  have hzero : ∀ a : A, a ∉ M.adm s → (u.decide s a).toReal = 0 := fun a ha ↦ by
    have h0 : u.decide s a = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hs ↦ ha (u.mem_adm s a hs)
    simp [h0]
  rw [Finset.sum_subset (Finset.subset_univ (M.adm s)) (fun a _ ha ↦ hzero a ha)]
  exact PMF.sum_toReal_eq_one (u.decide s)

/-- Canonical inclusion $\mathcal{U}^{\mathrm{DS}} \hookrightarrow \mathcal{U}^{\mathrm{DM}}$. -/
def DSPolicy.toDMPolicy (u : DSPolicy M) : DMPolicy M where
  decide _ s := u.decide s
  mem_adm _ s := u.mem_adm s

/-- Canonical inclusion $\mathcal{U}^{\mathrm{DM}} \hookrightarrow \mathcal{U}^{\mathrm{DH}}$. -/
def DMPolicy.toDHPolicy (u : DMPolicy M) : DHPolicy M where
  decide t h := u.decide t h.last
  mem_adm t h := u.mem_adm t h.last

/-- Canonical inclusion $\mathcal{U}^{\mathrm{DS}} \hookrightarrow \mathcal{U}^{\mathrm{DH}}$. -/
def DSPolicy.toDHPolicy (u : DSPolicy M) : DHPolicy M := u.toDMPolicy.toDHPolicy

/-- Canonical inclusion $\mathcal{U}^{\mathrm{DS}} \hookrightarrow \mathcal{U}^{\mathrm{RS}}$. -/
noncomputable def DSPolicy.toRSPolicy (u : DSPolicy M) : RSPolicy M where
  decide s := PMF.pure (u.decide s)
  mem_adm s a ha := by rw [PMF.mem_support_pure_iff] at ha; simpa [ha] using u.mem_adm s

/-- Canonical inclusion $\mathcal{U}^{\mathrm{RS}} \hookrightarrow \mathcal{U}^{\mathrm{RM}}$. -/
def RSPolicy.toRMPolicy (u : RSPolicy M) : RMPolicy M where
  decide _ s := u.decide s
  mem_adm _ s := u.mem_adm s

/-- Canonical inclusion $\mathcal{U}^{\mathrm{RM}} \hookrightarrow \mathcal{U}^{\mathrm{RH}}$. -/
def RMPolicy.toRHPolicy (u : RMPolicy M) : RHPolicy M where
  decide t h := u.decide t h.last
  mem_adm t h := u.mem_adm t h.last

/-- Canonical inclusion $\mathcal{U}^{\mathrm{RS}} \hookrightarrow \mathcal{U}^{\mathrm{RH}}$. -/
def RSPolicy.toRHPolicy (u : RSPolicy M) : RHPolicy M := u.toRMPolicy.toRHPolicy

/-- Canonical inclusion $\mathcal{U}^{\mathrm{DS}} \hookrightarrow \mathcal{U}^{\mathrm{RH}}$. -/
noncomputable def DSPolicy.toRHPolicy (u : DSPolicy M) : RHPolicy M := u.toRSPolicy.toRHPolicy

/-- Canonical inclusion $\mathcal{U}^{\mathrm{DH}} \hookrightarrow \mathcal{U}^{\mathrm{RH}}$. -/
noncomputable def DHPolicy.toRHPolicy (u : DHPolicy M) : RHPolicy M where
  decide t h := PMF.pure (u.decide t h)
  mem_adm t h a ha := by rw [PMF.mem_support_pure_iff] at ha; simpa [ha] using u.mem_adm t h

/-- Canonical inclusion $\mathcal{U}^{\mathrm{DM}} \hookrightarrow \mathcal{U}^{\mathrm{RM}}$. -/
noncomputable def DMPolicy.toRMPolicy (u : DMPolicy M) : RMPolicy M where
  decide t s := PMF.pure (u.decide t s)
  mem_adm t s a ha := by rw [PMF.mem_support_pure_iff] at ha; simpa [ha] using u.mem_adm t s

@[simp]
lemma DMPolicy.toDHPolicy_toRHPolicy (u : DMPolicy M) :
    u.toDHPolicy.toRHPolicy = u.toRMPolicy.toRHPolicy := rfl

@[simp]
lemma DSPolicy.toDMPolicy_toRMPolicy (u : DSPolicy M) :
    u.toDMPolicy.toRMPolicy = u.toRSPolicy.toRMPolicy := rfl

@[simp]
lemma RSPolicy.toRMPolicy_toRHPolicy (u : RSPolicy M) :
    u.toRMPolicy.toRHPolicy = u.toRHPolicy := rfl

@[simp]
lemma DSPolicy.toRSPolicy_toRHPolicy (u : DSPolicy M) :
    u.toRSPolicy.toRHPolicy = u.toRHPolicy := rfl

@[simp]
lemma DSPolicy.toDHPolicy_toRHPolicy (u : DSPolicy M) :
    u.toDHPolicy.toRHPolicy = u.toRHPolicy := rfl

/-- Coherence between the deterministic and randomized inclusion chains from
$\mathcal{U}^{\mathrm{DS}}$ into $\mathcal{U}^{\mathrm{RH}}$. -/
theorem DSPolicy.toDMPolicy_toDHPolicy_toRHPolicy (u : DSPolicy M) :
    u.toDMPolicy.toDHPolicy.toRHPolicy = u.toRSPolicy.toRMPolicy.toRHPolicy := rfl

@[simp]
lemma DSPolicy.toRSPolicy_decide (u : DSPolicy M) (s : S) :
    u.toRSPolicy.decide s = PMF.pure (u.decide s) := rfl

@[simp]
lemma RSPolicy.toRHPolicy_decide (u : RSPolicy M) (t : ℕ) (h : History S A t) :
    u.toRHPolicy.decide t h = u.decide h.last := rfl

@[simp]
lemma DHPolicy.toRHPolicy_decide (u : DHPolicy M) (t : ℕ) (h : History S A t) :
    u.toRHPolicy.decide t h = PMF.pure (u.decide t h) := rfl

/-- Equivalence between deterministic stationary policies and choice functions `Π s, M.adm s`. -/
def DSPolicy.equivSigma (M : FiniteMDP S A) : DSPolicy M ≃ Π s : S, M.adm s where
  toFun u s := ⟨u.decide s, u.mem_adm s⟩
  invFun f := ⟨fun s ↦ (f s).1, fun s ↦ (f s).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma DSPolicy.equivSigma_apply (M : FiniteMDP S A) (u : DSPolicy M) (s : S) :
    DSPolicy.equivSigma M u s = ⟨u.decide s, u.mem_adm s⟩ := rfl

@[simp]
lemma DSPolicy.equivSigma_symm_apply (M : FiniteMDP S A) (f : Π s : S, M.adm s) (s : S) :
    ((DSPolicy.equivSigma M).symm f).decide s = (f s).1 := rfl

/-- Finite type instance for deterministic stationary policies `DSPolicy M`. -/
noncomputable instance (M : FiniteMDP S A) : Fintype (DSPolicy M) :=
  by classical exact Fintype.ofEquiv (Π s : S, M.adm s) (DSPolicy.equivSigma M).symm

/-- Nonemptiness of `DSPolicy M` from nonemptiness of every admissible action set `M.adm s`. -/
instance (M : FiniteMDP S A) : Nonempty (DSPolicy M) :=
  ⟨⟨fun s ↦ (M.adm_nonempty s).choose, fun s ↦ (M.adm_nonempty s).choose_spec⟩⟩

/-- Nonemptiness of `DMPolicy M` via canonical embedding of `DSPolicy M`. -/
noncomputable instance (M : FiniteMDP S A) : Nonempty (DMPolicy M) :=
  ⟨(Classical.arbitrary (DSPolicy M)).toDMPolicy⟩

/-- Nonemptiness of `DHPolicy M` via canonical embedding of `DSPolicy M`. -/
noncomputable instance (M : FiniteMDP S A) : Nonempty (DHPolicy M) :=
  ⟨(Classical.arbitrary (DSPolicy M)).toDHPolicy⟩

/-- Nonemptiness of `RSPolicy M` via canonical embedding of `DSPolicy M`. -/
noncomputable instance (M : FiniteMDP S A) : Nonempty (RSPolicy M) :=
  ⟨(Classical.arbitrary (DSPolicy M)).toRSPolicy⟩

/-- Nonemptiness of `RMPolicy M` via canonical embedding of `RSPolicy M`. -/
noncomputable instance (M : FiniteMDP S A) : Nonempty (RMPolicy M) :=
  ⟨(Classical.arbitrary (RSPolicy M)).toRMPolicy⟩

/-- Nonemptiness of `RHPolicy M` via canonical embedding of `RSPolicy M`. -/
noncomputable instance (M : FiniteMDP S A) : Nonempty (RHPolicy M) :=
  ⟨(Classical.arbitrary (RSPolicy M)).toRHPolicy⟩

end PolicyAPI

end Policies

/-! ### 3. Trajectory Probability Space via Ionescu–Tulcea -/

/-- Infinite state-action trajectory space $\Omega := (\mathcal{S} \times \mathcal{A})^\infty$
equipped with the discrete product $\sigma$-algebra (`⊤` on `S` and `A`). -/
def Trajectory (S A : Type*) : Type _ := ℕ → S × A

/-- Function-coercion instance viewing `Trajectory S A` as maps `ℕ → S × A`. -/
instance instFunLikeTrajectory (S A : Type*) :
    FunLike (Trajectory S A) ℕ (S × A) where
  coe ω := ω
  coe_injective _ _ h := h

/-- Discrete measurable space on `S × A` induced by `⊤` on `S` and `A`. -/
@[instance_reducible]
def discreteProdMS (S A : Type*) : MeasurableSpace (S × A) :=
  @Prod.instMeasurableSpace S A ⊤ ⊤

/-- Discrete measurable space on `Π i : Iic n, S × A`. -/
abbrev discretePrefixMS (S A : Type*) (n : ℕ) :
    MeasurableSpace (Π _ : Iic n, S × A) :=
  @MeasurableSpace.pi (Iic n) (fun _ ↦ S × A) (fun _ ↦ discreteProdMS S A)

/-- Discrete measurable space on `ℕ → S × A`. -/
abbrev discreteTrajMS (S A : Type*) : MeasurableSpace (ℕ → S × A) :=
  @MeasurableSpace.pi ℕ (fun _ ↦ S × A) (fun _ ↦ discreteProdMS S A)

/-- Product measurable space instance on `Trajectory S A`. -/
instance instMeasurableSpaceTrajectory (S A : Type*) :
    MeasurableSpace (Trajectory S A) :=
  discreteTrajMS S A

/-- Measurable equivalence identifying `Trajectory S A` with `ℕ → S × A`. -/
def trajEquiv (S A : Type*) :
    @MeasurableEquiv (Trajectory S A) (ℕ → S × A)
      (instMeasurableSpaceTrajectory S A) (discreteTrajMS S A) :=
  let _ : MeasurableSpace (ℕ → S × A) := discreteTrajMS S A
  { toFun := fun ω ↦ ω
    invFun := fun ω ↦ ω
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    measurable_toFun := @measurable_id (ℕ → S × A) (discreteTrajMS S A)
    measurable_invFun := @measurable_id (ℕ → S × A) (discreteTrajMS S A) }

@[simp]
lemma trajEquiv_apply {S A : Type*} (ω : Trajectory S A) (t : ℕ) :
    trajEquiv S A ω t = ω t := rfl

lemma trajEquiv_symm_apply {S A : Type*} (ω : ℕ → S × A) (t : ℕ) :
    let _ : MeasurableSpace (ℕ → S × A) := discreteTrajMS S A
    (trajEquiv S A).symm ω t = ω t := rfl

lemma measurableSingletonClass_discreteProdMS (S A : Type*) :
    @MeasurableSingletonClass (S × A) (discreteProdMS S A) := by
  let _ : MeasurableSpace S := ⊤
  let _ : MeasurableSpace A := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  change MeasurableSingletonClass (S × A)
  infer_instance

lemma discreteMeasurableSpace_discreteProdMS (S A : Type*) [Finite S] [Finite A] :
    @DiscreteMeasurableSpace (S × A) (discreteProdMS S A) := by
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  have _ : MeasurableSingletonClass (S × A) := measurableSingletonClass_discreteProdMS S A
  exact ⟨fun s ↦ (Set.toFinite s).measurableSet⟩

lemma measurableSingletonClass_discretePrefixMS (S A : Type*) (n : ℕ) :
    @MeasurableSingletonClass (Π _ : Iic n, S × A) (discretePrefixMS S A n) := by
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  have _ : MeasurableSingletonClass (S × A) := measurableSingletonClass_discreteProdMS S A
  change MeasurableSingletonClass (Π _ : Iic n, S × A)
  infer_instance

lemma discreteMeasurableSpace_discretePrefixMS (S A : Type*) [Finite S] [Finite A] (n : ℕ) :
    @DiscreteMeasurableSpace (Π _ : Iic n, S × A) (discretePrefixMS S A n) := by
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  have _ : MeasurableSingletonClass (Π _ : Iic n, S × A) :=
    measurableSingletonClass_discretePrefixMS S A n
  exact ⟨fun s ↦ (Set.toFinite s).measurableSet⟩

section TrajectoryMeasurability

variable {S A : Type*}

lemma Trajectory.measurable_eval (t : ℕ) :
    @Measurable (Trajectory S A) (S × A) _ (discreteProdMS S A) (fun ω ↦ ω t) :=
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  (@measurable_pi_apply ℕ (fun _ ↦ S × A) _ t).comp (trajEquiv S A).measurable

lemma Trajectory.measurable_comp_eval [Finite S] [Finite A] {β : Type*} [MeasurableSpace β]
    (t : ℕ) (f : S × A → β) :
    Measurable (fun ω : Trajectory S A ↦ f (ω t)) := by
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  have _ : DiscreteMeasurableSpace (S × A) := discreteMeasurableSpace_discreteProdMS S A
  exact Measurable.of_discrete.comp (Trajectory.measurable_eval t)

lemma Trajectory.measurable_prefix (T : ℕ) :
    @Measurable (Trajectory S A) (Fin T → S × A) _
      (@MeasurableSpace.pi (Fin T) (fun _ ↦ S × A) (fun _ ↦ discreteProdMS S A))
      (fun ω (t : Fin T) ↦ ω t) := by
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  exact measurable_pi_iff.mpr fun t ↦ Trajectory.measurable_eval t.1

lemma Trajectory.measurable_comp_prefix [Finite S] [Finite A] {β : Type*} [MeasurableSpace β]
    (T : ℕ) (f : (Fin T → S × A) → β) :
    Measurable (fun ω : Trajectory S A ↦ f (fun t : Fin T ↦ ω t)) := by
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  have _ : MeasurableSingletonClass (S × A) := measurableSingletonClass_discreteProdMS S A
  have _ : DiscreteMeasurableSpace (Fin T → S × A) :=
    ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  exact Measurable.of_discrete.comp (Trajectory.measurable_prefix T)

end TrajectoryMeasurability

/-- Extend a trajectory prefix `x : Π _ : Iic n, S × A` by `y : S × A` at epoch `n + 1`. -/
def prefixSnoc {S A : Type*} {n : ℕ} (x : Π _ : Iic n, S × A) (y : S × A) :
    Π _ : Iic (n + 1), S × A :=
  fun i ↦ if h : i.1 ≤ n then x ⟨i.1, mem_Iic.mpr h⟩ else y

@[simp]
lemma prefixSnoc_last {S A : Type*} {n : ℕ} (x : Π _ : Iic n, S × A) (y : S × A) :
    prefixSnoc x y ⟨n + 1, mem_Iic.mpr le_rfl⟩ = y := by
  have hnot : ¬ (n + 1 ≤ n) := by omega
  simp [prefixSnoc, hnot]

@[simp]
lemma prefixSnoc_frestrictLe {S A : Type*} (n : ℕ) (ω : ℕ → S × A) :
    prefixSnoc (frestrictLe (π := fun _ ↦ S × A) n ω) (ω (n + 1)) =
      frestrictLe (π := fun _ ↦ S × A) (n + 1) ω := by
  funext i
  simp only [prefixSnoc, frestrictLe_apply]
  split_ifs with h
  · rfl
  · have hi : i.1 = n + 1 := by
      have hle : i.1 ≤ n + 1 := mem_Iic.mp i.2
      omega
    rw [hi]

lemma history_ofPrefix_prefixSnoc {S A : Type*} {n : ℕ} (x : Π _ : Iic n, S × A) (y : S × A) :
    History.ofPrefix (prefixSnoc x y) =
      (History.ofPrefix x).snoc (x ⟨n, mem_Iic.mpr le_rfl⟩).2 y.1 := by
  refine History.ext (funext fun i ↦ ?_) ?_
  · refine Fin.lastCases ?_ ?_ i
    · simp [History.snoc_def, History.ofPrefix_def, prefixSnoc]
    · intro j; simp [History.snoc_def, History.ofPrefix_def, prefixSnoc, Nat.le_of_lt j.2]
  · simp [History.snoc_def, History.ofPrefix_def]

section TrajectoryMeasure

variable {S A : Type*} [Fintype S] [Fintype A]

private lemma integral_pmf_toMeasure {β : Type*} [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (p : PMF β) (f : β → ℝ) :
    ∫ y, f y ∂p.toMeasure = ∑ y : β, (p y).toReal * f y := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), smul_eq_mul]

/-- Step PMF at epoch `n` given prefix `(s_0, a_0, ..., s_n, a_n)`: samples `s_{n+1}` from
`M.stepPMF s_n a_n` and `a_{n+1}` from `u.decide (n + 1)` on the extended history. -/
noncomputable def stepPMFDist (M : FiniteMDP S A) (u : RHPolicy M) (n : ℕ)
    (x : Π _ : Iic n, S × A) : PMF (S × A) :=
  let sn := (x ⟨n, mem_Iic.mpr le_rfl⟩).1
  let an := (x ⟨n, mem_Iic.mpr le_rfl⟩).2
  let hn := History.ofPrefix x
  (M.stepPMF sn an).bind fun s' ↦ (u.decide (n + 1) (hn.snoc an s')).map (s', ·)

@[simp]
lemma stepPMFDist_apply (M : FiniteMDP S A) (u : RHPolicy M) (n : ℕ)
    (x : Π _ : Iic n, S × A) (s' : S) (a' : A) :
    stepPMFDist M u n x (s', a') =
      M.stepPMF (x ⟨n, mem_Iic.mpr le_rfl⟩).1 (x ⟨n, mem_Iic.mpr le_rfl⟩).2 s' *
        u.decide (n + 1)
          ((History.ofPrefix x).snoc (x ⟨n, mem_Iic.mpr le_rfl⟩).2 s') a' := by
  classical
  simp only [stepPMFDist, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single s']
  · rw [tsum_eq_single a']
    · simp
    · intro b hb; simp [hb.symm]
  · intro s'' hs
    refine mul_eq_zero_of_right _ ?_
    refine (tsum_congr fun a'' ↦ ?_).trans tsum_zero
    exact ite_eq_right (fun h ↦ hs (congrArg Prod.fst h).symm)

/-- Ionescu–Tulcea step kernel at epoch `n` under policy `u : RHPolicy M`. -/
noncomputable def stepKernel (M : FiniteMDP S A) (u : RHPolicy M) (n : ℕ) :
    @Kernel (Π _ : Iic n, S × A) (S × A)
      (discretePrefixMS S A n) (discreteProdMS S A) :=
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  @Kernel.ofFunOfCountable _ _ (discretePrefixMS S A n) (discreteProdMS S A) _
    (measurableSingletonClass_discretePrefixMS S A n)
    fun x ↦ (stepPMFDist M u n x).toMeasure

/-- Markov kernel instance for `stepKernel M u n`. -/
instance instIsMarkovKernel_stepKernel (M : FiniteMDP S A) (u : RHPolicy M) (n : ℕ) :
    @IsMarkovKernel _ _ (discretePrefixMS S A n) (discreteProdMS S A) (stepKernel M u n) :=
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  ⟨fun x ↦ by change IsProbabilityMeasure (stepPMFDist M u n x).toMeasure; infer_instance⟩

@[simp]
lemma stepKernel_apply_singleton (M : FiniteMDP S A) (u : RHPolicy M) (n : ℕ)
    (x : Π _ : Iic n, S × A) (s' : S) (a' : A) :
    let _ : MeasurableSpace (S × A) := discreteProdMS S A
    stepKernel M u n x {(s', a')} =
      M.stepPMF (x ⟨n, mem_Iic.mpr le_rfl⟩).1 (x ⟨n, mem_Iic.mpr le_rfl⟩).2 s' *
        u.decide (n + 1)
          ((History.ofPrefix x).snoc (x ⟨n, mem_Iic.mpr le_rfl⟩).2 s') a' := by
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  have _ : MeasurableSingletonClass (S × A) := measurableSingletonClass_discreteProdMS S A
  change (stepPMFDist M u n x).toMeasure {(s', a')} = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), stepPMFDist_apply]

/-- Initial state-action measure on `S × A` started at `s₀` under policy `u : RHPolicy M`. -/
noncomputable def initMeasure (M : FiniteMDP S A) (u : RHPolicy M) (s₀ : S) :
    @Measure (S × A) (discreteProdMS S A) :=
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  ((u.decide 0 (History.nil s₀)).map (s₀, ·)).toMeasure

/-- Probability measure instance for `initMeasure M u s₀`. -/
instance instIsProbabilityMeasure_initMeasure (M : FiniteMDP S A) (u : RHPolicy M) (s₀ : S) :
    @IsProbabilityMeasure (S × A) (discreteProdMS S A) (initMeasure M u s₀) := by
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  change IsProbabilityMeasure ((u.decide 0 (History.nil s₀)).map (s₀, ·)).toMeasure
  infer_instance

@[simp]
lemma initMeasure_apply_singleton [DecidableEq S] (M : FiniteMDP S A) (u : RHPolicy M)
    (s₀ s : S) (a : A) :
    let _ : MeasurableSpace (S × A) := discreteProdMS S A
    initMeasure M u s₀ {(s, a)} =
      if s = s₀ then u.decide 0 (History.nil s₀) a else 0 := by
  classical
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  have _ : MeasurableSingletonClass (S × A) := measurableSingletonClass_discreteProdMS S A
  change ((u.decide 0 (History.nil s₀)).map (s₀, ·)).toMeasure {(s, a)} = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply]
  by_cases hs : s = s₀
  · subst hs
    rw [ite_eq_left rfl, tsum_eq_single a]
    · simp
    · intro b hb; simp [Prod.mk.injEq, hb.symm]
  · rw [ite_eq_right hs]; simp [hs]

/-- Raw Ionescu–Tulcea trajectory measure on `ℕ → S × A` before transporting to `Trajectory`. -/
noncomputable def rawTrajProb (M : FiniteMDP S A) (u : RHPolicy M) (s₀ : S) :
    @Measure (ℕ → S × A) (discreteTrajMS S A) :=
  @Kernel.trajMeasure (fun _ ↦ S × A) (fun _ ↦ discreteProdMS S A)
    (initMeasure M u s₀) (stepKernel M u) (instIsMarkovKernel_stepKernel M u)

/-- Probability measure instance for `rawTrajProb M u s₀`. -/
instance instIsProbabilityMeasure_rawTrajProb (M : FiniteMDP S A) (u : RHPolicy M)
    (s₀ : S) : @IsProbabilityMeasure (ℕ → S × A) (discreteTrajMS S A) (rawTrajProb M u s₀) := by
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  rw [rawTrajProb]; infer_instance

/-- Ionescu–Tulcea trajectory probability measure $\mathbb{P}_{s_0}^u$ on `Trajectory S A`. -/
noncomputable def trajProb (M : FiniteMDP S A) (u : RHPolicy M) (s₀ : S) :
    Measure (Trajectory S A) :=
  let _ : MeasurableSpace (ℕ → S × A) := discreteTrajMS S A
  (rawTrajProb M u s₀).map (trajEquiv S A).symm

/-- Probability measure instance for `trajProb M u s₀`. -/
instance instIsProbabilityMeasure_trajProb (M : FiniteMDP S A) (u : RHPolicy M) (s₀ : S) :
    IsProbabilityMeasure (trajProb M u s₀) := by
  let _ : MeasurableSpace (ℕ → S × A) := discreteTrajMS S A
  have _ : IsProbabilityMeasure (rawTrajProb M u s₀) :=
    instIsProbabilityMeasure_rawTrajProb M u s₀
  rw [trajProb]; infer_instance

private lemma integral_trajProb_eq_raw (M : FiniteMDP S A) (u : RHPolicy M) (s₀ : S)
    (f : Trajectory S A → ℝ) (hf : Measurable f) :
    let _ : MeasurableSpace (ℕ → S × A) := discreteTrajMS S A
    ∫ ω, f ω ∂(trajProb M u s₀) =
      ∫ ω, f ((trajEquiv S A).symm ω) ∂(rawTrajProb M u s₀) := by
  let _ : MeasurableSpace (ℕ → S × A) := discreteTrajMS S A
  rw [trajProb, integral_map (trajEquiv S A).symm.measurable.aemeasurable hf.aestronglyMeasurable]

private lemma measureReal_trajProb_eq_raw (M : FiniteMDP S A) (u : RHPolicy M) (s₀ : S)
    {s : Set (Trajectory S A)} (hs : MeasurableSet s) :
    let _ : MeasurableSpace (ℕ → S × A) := discreteTrajMS S A
    (trajProb M u s₀).real s = (rawTrajProb M u s₀).real ((trajEquiv S A).symm ⁻¹' s) := by
  let _ : MeasurableSpace (ℕ → S × A) := discreteTrajMS S A
  rw [trajProb, Measure.real, Measure.real, Measure.map_apply (trajEquiv S A).symm.measurable hs]

private lemma rawTrajProb_map_eval_zero (M : FiniteMDP S A) (u : RHPolicy M) (s₀ : S) :
    let _ : MeasurableSpace (S × A) := discreteProdMS S A
    (rawTrajProb M u s₀).map (fun ω : ℕ → S × A ↦ ω 0) = initMeasure M u s₀ := by
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  have h0 : (rawTrajProb M u s₀).map (frestrictLe 0) =
      (initMeasure M u s₀).map (MeasurableEquiv.piUnique _).symm := by
    rw [rawTrajProb, Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_pi_apply 0) hs]
  have hpre : (fun ω : ℕ → S × A ↦ ω 0) ⁻¹' s =
      frestrictLe 0 ⁻¹' ((fun x : Π _ : Iic (0 : ℕ), S × A ↦ x ⟨0, mem_Iic.mpr le_rfl⟩) ⁻¹' s) :=
    rfl
  rw [hpre, ← Measure.map_apply (measurable_frestrictLe 0)
    ((measurable_pi_apply (⟨0, mem_Iic.mpr le_rfl⟩ : Iic (0 : ℕ))) hs), h0,
    Measure.map_apply (MeasurableEquiv.measurable _)
    ((measurable_pi_apply (⟨0, mem_Iic.mpr le_rfl⟩ : Iic (0 : ℕ))) hs)]
  rfl

/-- Exact epoch-`0` singleton probability under `trajProb M u s₀`. -/
theorem trajProb_real_eval_zero [DecidableEq S] (M : FiniteMDP S A) (u : RHPolicy M)
    (s₀ s : S) (a : A) :
    (trajProb M u s₀).real {ω | ω 0 = (s, a)} =
      if s = s₀ then (u.decide 0 (History.nil s₀) a).toReal else 0 := by
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  have _ : MeasurableSingletonClass (S × A) := measurableSingletonClass_discreteProdMS S A
  have hm : MeasurableSet {ω : Trajectory S A | ω 0 = (s, a)} :=
    (Trajectory.measurable_eval 0) (measurableSet_singleton (s, a))
  rw [measureReal_trajProb_eq_raw M u s₀ hm]
  have hpre : (trajEquiv S A).symm ⁻¹' {ω : Trajectory S A | ω 0 = (s, a)} =
      (fun ω : ℕ → S × A ↦ ω 0) ⁻¹' {(s, a)} := by ext ω; simp [trajEquiv_symm_apply]
  rw [Measure.real, hpre, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
    rawTrajProb_map_eval_zero, initMeasure_apply_singleton]
  split_ifs <;> simp

private lemma rawTrajProb_ae_mem_adm (M : FiniteMDP S A) (u : RHPolicy M) (s₀ : S) (t : ℕ) :
    let _ : MeasurableSpace (S × A) := discreteProdMS S A
    ∀ᵐ ω ∂(rawTrajProb M u s₀), (ω t).2 ∈ M.adm (ω t).1 := by
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  have _ : MeasurableSingletonClass (S × A) := measurableSingletonClass_discreteProdMS S A
  have _ : DiscreteMeasurableSpace (S × A) := discreteMeasurableSpace_discreteProdMS S A
  rw [ae_iff]
  let bad : Set (S × A) := {p | p.2 ∉ M.adm p.1}
  have hbad : MeasurableSet bad := DiscreteMeasurableSpace.forall_measurableSet _
  cases t with
  | zero =>
    have hpre : {ω : ℕ → S × A | ¬ (ω 0).2 ∈ M.adm (ω 0).1} =
        (fun ω : ℕ → S × A ↦ ω 0) ⁻¹' bad := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) hbad, rawTrajProb_map_eval_zero]
    change ((u.decide 0 (History.nil s₀)).map (s₀, ·)).toMeasure bad = 0
    rw [PMF.toMeasure_apply_eq_zero_iff]
    · rw [Set.disjoint_left]
      intro p hp
      rw [PMF.support_map, Set.mem_image] at hp
      obtain ⟨a, ha, rfl⟩ := hp
      exact fun hnot ↦ hnot (u.mem_adm 0 (History.nil s₀) a ha)
    · exact hbad
  | succ n =>
    have hpre : {ω : ℕ → S × A | ¬ (ω (n + 1)).2 ∈ M.adm (ω (n + 1)).1} =
        (fun ω : ℕ → S × A ↦ (frestrictLe n ω, ω (n + 1))) ⁻¹' (Set.univ ×ˢ bad) := by
      ext ω; simp [bad]
    have hm : Measurable (fun ω : ℕ → S × A ↦ (frestrictLe n ω, ω (n + 1))) :=
      (measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
    rw [hpre, ← Measure.map_apply hm (MeasurableSet.univ.prod hbad), rawTrajProb,
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.compProd_apply_prod .univ hbad]
    refine lintegral_eq_zero_iff' (by fun_prop) |>.mpr (ae_of_all _ fun x ↦ ?_)
    change (stepPMFDist M u n x).toMeasure bad = 0
    rw [PMF.toMeasure_apply_eq_zero_iff]
    · rw [Set.disjoint_left]
      intro p hp
      rw [stepPMFDist, PMF.support_bind] at hp
      simp only [Set.mem_iUnion, PMF.support_map, Set.mem_image, exists_prop] at hp
      obtain ⟨s', _, a', ha', rfl⟩ := hp
      exact fun hnot ↦ hnot (u.mem_adm (n + 1) _ a' ha')
    · exact hbad

/-- Almost surely under `trajProb M u s₀`, the chosen action `(ω t).2` is admissible in `(ω t).1`.
-/
theorem ae_mem_adm (M : FiniteMDP S A) (u : RHPolicy M) (s₀ : S) (t : ℕ) :
    ∀ᵐ ω ∂(trajProb M u s₀), (ω t).2 ∈ M.adm (ω t).1 := by
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  have _ : DiscreteMeasurableSpace (S × A) := discreteMeasurableSpace_discreteProdMS S A
  have hm : MeasurableSet {ω : Trajectory S A | (ω t).2 ∈ M.adm (ω t).1} := by
    change MeasurableSet ((fun ω : Trajectory S A ↦ ω t) ⁻¹' {p : S × A | p.2 ∈ M.adm p.1})
    exact (Trajectory.measurable_eval t) (DiscreteMeasurableSpace.forall_measurableSet _)
  rw [trajProb, ae_map_iff (trajEquiv S A).symm.measurable.aemeasurable hm]
  simpa [trajEquiv_symm_apply] using rawTrajProb_ae_mem_adm M u s₀ t

private lemma integral_frestrictLe_zero_raw (M : FiniteMDP S A) (u : RHPolicy M) (s₀ : S)
    (F : (Π _ : Iic (0 : ℕ), S × A) → ℝ) :
    let _ : MeasurableSpace (S × A) := discreteProdMS S A
    ∫ ω : ℕ → S × A, F (frestrictLe (π := fun _ ↦ S × A) 0 ω) ∂(rawTrajProb M u s₀) =
      ∑ a₀ ∈ M.adm s₀, (u.decide 0 (History.nil s₀) a₀).toReal *
        F (fun _ ↦ (s₀, a₀)) := by
  classical
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  have _ : MeasurableSingletonClass (S × A) := measurableSingletonClass_discreteProdMS S A
  have _ : DiscreteMeasurableSpace (S × A) := discreteMeasurableSpace_discreteProdMS S A
  let g : S × A → ℝ := fun p ↦ F (fun _ ↦ p)
  have hfg : (fun ω : ℕ → S × A ↦ F (frestrictLe (π := fun _ ↦ S × A) 0 ω)) =
      fun ω ↦ g (ω 0) := by
    ext ω; dsimp [g]
    refine congr_arg F (funext fun ⟨i, hi⟩ ↦ ?_)
    have hi0 : i = 0 := Nat.le_zero.mp (mem_Iic.mp hi)
    subst hi0; rfl
  rw [hfg, ← integral_map (measurable_pi_apply 0).aemeasurable
    (Measurable.of_discrete (f := g)).aestronglyMeasurable, rawTrajProb_map_eval_zero]
  change ∫ p, g p ∂((u.decide 0 (History.nil s₀)).map (s₀, ·)).toMeasure = _
  rw [integral_pmf_toMeasure]
  have hsum_adm : ∑ p : S × A, (((u.decide 0 (History.nil s₀)).map (s₀, ·)) p).toReal * g p =
      ∑ a₀ : A, (u.decide 0 (History.nil s₀) a₀).toReal * F (fun _ ↦ (s₀, a₀)) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s₀]
    · refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
      have hmap : ((u.decide 0 (History.nil s₀)).map (s₀, ·)) (s₀, a₀) =
          u.decide 0 (History.nil s₀) a₀ := by
        rw [PMF.map_apply, tsum_eq_single a₀]
        · simp
        · intro b hb; simp [Prod.mk.injEq, hb.symm]
      rw [hmap]
    · intro s' _ hs'
      refine Finset.sum_eq_zero fun a₀ _ ↦ ?_
      have h0 : ((u.decide 0 (History.nil s₀)).map (s₀, ·)) (s', a₀) = 0 := by
        rw [PMF.map_apply]; simp [Prod.ext_iff, hs']
      simp [h0]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ s₀))
  rw [hsum_adm]
  refine (Finset.sum_subset (Finset.subset_univ (M.adm s₀)) fun a _ hnot ↦ ?_).symm
  have h0 : u.decide 0 (History.nil s₀) a = 0 :=
    (PMF.apply_eq_zero_iff _ _).mpr fun hs ↦ hnot (u.mem_adm 0 (History.nil s₀) a hs)
  simp [h0]

/-- One-step Markov expectation identity on epoch-`0` prefixes. -/
theorem integral_frestrictLe_zero (M : FiniteMDP S A) (u : RHPolicy M) (s₀ : S)
    (F : (Π _ : Iic (0 : ℕ), S × A) → ℝ) :
    ∫ ω : Trajectory S A, F (frestrictLe (π := fun _ ↦ S × A) 0 (trajEquiv S A ω))
        ∂(trajProb M u s₀) =
      ∑ a₀ ∈ M.adm s₀, (u.decide 0 (History.nil s₀) a₀).toReal *
        F (fun _ ↦ (s₀, a₀)) := by
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  have hm : Measurable (fun ω : Trajectory S A ↦
      F (frestrictLe (π := fun _ ↦ S × A) 0 (trajEquiv S A ω))) :=
    (@Measurable.of_discrete _ _ _ _ (discreteMeasurableSpace_discretePrefixMS S A 0) F).comp
      ((measurable_frestrictLe 0).comp (trajEquiv S A).measurable)
  rw [integral_trajProb_eq_raw M u s₀ _ hm]
  simp only [MeasurableEquiv.apply_symm_apply]
  exact integral_frestrictLe_zero_raw M u s₀ F

private lemma integral_frestrictLe_succ_raw (M : FiniteMDP S A) (u : RHPolicy M) (s₀ : S)
    (n : ℕ) (F : (Π _ : Iic (n + 1), S × A) → ℝ) :
    let _ : MeasurableSpace (S × A) := discreteProdMS S A
    ∫ ω : ℕ → S × A, F (frestrictLe (π := fun _ ↦ S × A) (n + 1) ω) ∂(rawTrajProb M u s₀) =
      ∫ ω : ℕ → S × A, (∑ s' : S, (M.stepPMF (ω n).1 (ω n).2 s').toReal *
        ∑ a' ∈ M.adm s',
          (u.decide (n + 1) ((History.ofPrefix (frestrictLe (π := fun _ ↦ S × A) n ω)).snoc
            (ω n).2 s') a').toReal *
          F (prefixSnoc (frestrictLe (π := fun _ ↦ S × A) n ω) (s', a')))
        ∂(rawTrajProb M u s₀) := by
  classical
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  have _ : MeasurableSingletonClass (S × A) := measurableSingletonClass_discreteProdMS S A
  have _ : DiscreteMeasurableSpace (S × A) := discreteMeasurableSpace_discreteProdMS S A
  have _ : DiscreteMeasurableSpace (Π _ : Iic n, S × A) :=
    discreteMeasurableSpace_discretePrefixMS S A n
  let φ : (Π _ : Iic n, S × A) × (S × A) → ℝ := fun p ↦ F (prefixSnoc p.1 p.2)
  have hpre : (fun ω : ℕ → S × A ↦ F (frestrictLe (π := fun _ ↦ S × A) (n + 1) ω)) =
      fun ω ↦ φ (frestrictLe n ω, ω (n + 1)) := by ext ω; dsimp [φ]; rw [prefixSnoc_frestrictLe]
  have hm : Measurable (fun ω : ℕ → S × A ↦ (frestrictLe n ω, ω (n + 1))) :=
    (measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  have hφ_meas : AEStronglyMeasurable φ
      ((rawTrajProb M u s₀).map (fun ω ↦ (frestrictLe n ω, ω (n + 1)))) :=
    (Measurable.of_discrete (f := φ)).aestronglyMeasurable
  rw [hpre, ← integral_map hm.aemeasurable hφ_meas, rawTrajProb,
    ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.integral_compProd Integrable.of_finite]
  have hinner : ∀ x : Π _ : Iic n, S × A,
      (∫ y, φ (x, y) ∂stepKernel M u n x) =
        ∑ s' : S, (M.stepPMF (x ⟨n, mem_Iic.mpr le_rfl⟩).1
          (x ⟨n, mem_Iic.mpr le_rfl⟩).2 s').toReal *
          ∑ a' ∈ M.adm s',
            (u.decide (n + 1) ((History.ofPrefix x).snoc
              (x ⟨n, mem_Iic.mpr le_rfl⟩).2 s') a').toReal *
            F (prefixSnoc x (s', a')) := fun x ↦ by
    change ∫ y, F (prefixSnoc x y) ∂(stepPMFDist M u n x).toMeasure = _
    rw [integral_pmf_toMeasure, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [Finset.mul_sum]
    have hsub : ∑ a' : A, (stepPMFDist M u n x (s', a')).toReal * F (prefixSnoc x (s', a')) =
        ∑ a' ∈ M.adm s', (stepPMFDist M u n x (s', a')).toReal * F (prefixSnoc x (s', a')) := by
      refine (Finset.sum_subset (Finset.subset_univ (M.adm s')) fun a' _ hnot ↦ ?_).symm
      have h0 : u.decide (n + 1)
          ((History.ofPrefix x).snoc (x ⟨n, mem_Iic.mpr le_rfl⟩).2 s') a' = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun hs ↦ hnot (u.mem_adm (n + 1) _ a' hs)
      simp [stepPMFDist_apply, h0]
    rw [hsub]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [stepPMFDist_apply, ENNReal.toReal_mul, mul_assoc]
  simp_rw [hinner]
  rw [integral_map (measurable_frestrictLe n).aemeasurable
    (Measurable.of_discrete (f := fun x : Π _ : Iic n, S × A ↦
      ∑ s' : S, (M.stepPMF (x ⟨n, mem_Iic.mpr le_rfl⟩).1
        (x ⟨n, mem_Iic.mpr le_rfl⟩).2 s').toReal *
        ∑ a' ∈ M.adm s',
          (u.decide (n + 1) ((History.ofPrefix x).snoc
            (x ⟨n, mem_Iic.mpr le_rfl⟩).2 s') a').toReal *
          F (prefixSnoc x (s', a')))).aestronglyMeasurable]
  rfl

/-- One-step Markov peeling formula for functions of `(n + 1)`-prefixes under `trajProb M u s₀`. -/
theorem integral_frestrictLe_succ (M : FiniteMDP S A) (u : RHPolicy M) (s₀ : S)
    (n : ℕ) (F : (Π _ : Iic (n + 1), S × A) → ℝ) :
    ∫ ω : Trajectory S A, F (frestrictLe (π := fun _ ↦ S × A) (n + 1) (trajEquiv S A ω))
        ∂(trajProb M u s₀) =
      ∫ ω : Trajectory S A,
        (∑ s' : S, (M.stepPMF (ω n).1 (ω n).2 s').toReal *
          ∑ a' ∈ M.adm s',
            (u.decide (n + 1) ((History.ofPrefix
              (frestrictLe (π := fun _ ↦ S × A) n (trajEquiv S A ω))).snoc (ω n).2 s') a').toReal *
            F (prefixSnoc (frestrictLe (π := fun _ ↦ S × A) n (trajEquiv S A ω)) (s', a')))
        ∂(trajProb M u s₀) := by
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  let ψ : (Π _ : Iic n, S × A) → ℝ := fun x ↦
    ∑ s' : S, (M.stepPMF (x ⟨n, mem_Iic.mpr le_rfl⟩).1
      (x ⟨n, mem_Iic.mpr le_rfl⟩).2 s').toReal *
      ∑ a' ∈ M.adm s',
        (u.decide (n + 1) ((History.ofPrefix x).snoc
          (x ⟨n, mem_Iic.mpr le_rfl⟩).2 s') a').toReal *
        F (prefixSnoc x (s', a'))
  have hm1 : Measurable (fun ω : Trajectory S A ↦
      F (frestrictLe (π := fun _ ↦ S × A) (n + 1) (trajEquiv S A ω))) :=
    (@Measurable.of_discrete _ _ _ _
      (discreteMeasurableSpace_discretePrefixMS S A (n + 1)) F).comp
      ((measurable_frestrictLe (n + 1)).comp (trajEquiv S A).measurable)
  have hm2 : Measurable (fun ω : Trajectory S A ↦
      ψ (frestrictLe (π := fun _ ↦ S × A) n (trajEquiv S A ω))) :=
    (@Measurable.of_discrete _ _ _ _ (discreteMeasurableSpace_discretePrefixMS S A n) ψ).comp
      ((measurable_frestrictLe n).comp (trajEquiv S A).measurable)
  have hrhs : (fun ω : Trajectory S A ↦
      ∑ s' : S, (M.stepPMF (ω n).1 (ω n).2 s').toReal *
        ∑ a' ∈ M.adm s',
          (u.decide (n + 1) ((History.ofPrefix
            (frestrictLe (π := fun _ ↦ S × A) n (trajEquiv S A ω))).snoc (ω n).2 s') a').toReal *
          F (prefixSnoc (frestrictLe (π := fun _ ↦ S × A) n (trajEquiv S A ω)) (s', a'))) =
      fun ω ↦ ψ (frestrictLe (π := fun _ ↦ S × A) n (trajEquiv S A ω)) := rfl
  rw [hrhs, integral_trajProb_eq_raw M u s₀ _ hm1, integral_trajProb_eq_raw M u s₀ _ hm2]
  simp only [MeasurableEquiv.apply_symm_apply]
  exact integral_frestrictLe_succ_raw M u s₀ n F

/-- Exact one-step prefix probability recursion for `trajProb M u s₀`. -/
theorem trajProb_real_prefix_succ (M : FiniteMDP S A) (u : RHPolicy M) (s₀ : S) (n : ℕ)
    (x : Π _ : Iic n, S × A) (s' : S) (a' : A) :
    (trajProb M u s₀).real
        {ω : Trajectory S A |
          frestrictLe (π := fun _ ↦ S × A) (n + 1) (trajEquiv S A ω) = prefixSnoc x (s', a')} =
      (trajProb M u s₀).real
          {ω : Trajectory S A | frestrictLe (π := fun _ ↦ S × A) n (trajEquiv S A ω) = x} *
        ((M.stepPMF (x ⟨n, mem_Iic.mpr le_rfl⟩).1
            (x ⟨n, mem_Iic.mpr le_rfl⟩).2 s').toReal *
          (u.decide (n + 1)
            ((History.ofPrefix x).snoc (x ⟨n, mem_Iic.mpr le_rfl⟩).2 s') a').toReal) := by
  classical
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  have _ : MeasurableSingletonClass (S × A) := measurableSingletonClass_discreteProdMS S A
  have _ : MeasurableSingletonClass (Π _ : Iic n, S × A) :=
    measurableSingletonClass_discretePrefixMS S A n
  have _ : MeasurableSingletonClass (Π _ : Iic (n + 1), S × A) :=
    measurableSingletonClass_discretePrefixMS S A (n + 1)
  have hm1 : MeasurableSet {ω : Trajectory S A |
      frestrictLe (π := fun _ ↦ S × A) (n + 1) (trajEquiv S A ω) = prefixSnoc x (s', a')} :=
    ((measurable_frestrictLe (n + 1)).comp (trajEquiv S A).measurable)
      (measurableSet_singleton _)
  have hm2 : MeasurableSet {ω : Trajectory S A |
      frestrictLe (π := fun _ ↦ S × A) n (trajEquiv S A ω) = x} :=
    ((measurable_frestrictLe n).comp (trajEquiv S A).measurable)
      (measurableSet_singleton _)
  rw [measureReal_trajProb_eq_raw M u s₀ hm1, measureReal_trajProb_eq_raw M u s₀ hm2]
  have hpre : (trajEquiv S A).symm ⁻¹'
        {ω : Trajectory S A |
          frestrictLe (π := fun _ ↦ S × A) (n + 1) (trajEquiv S A ω) = prefixSnoc x (s', a')} =
      (fun ω : ℕ → S × A ↦ (frestrictLe n ω, ω (n + 1))) ⁻¹' ({x} ×ˢ {(s', a')}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, MeasurableEquiv.apply_symm_apply,
      Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · intro h
      refine ⟨funext fun ⟨i, hi⟩ ↦ ?_, ?_⟩
      · have hi' := congrFun h ⟨i, mem_Iic.mpr ((mem_Iic.mp hi).trans n.le_succ)⟩
        simpa [frestrictLe_apply, prefixSnoc, mem_Iic.mp hi] using hi'
      · have hn1 := congrFun h ⟨n + 1, mem_Iic.mpr le_rfl⟩
        have hnot : ¬ (n + 1 ≤ n) := by omega
        simpa [frestrictLe_apply, prefixSnoc, hnot] using hn1
    · rintro ⟨rfl, hsnd⟩; rw [← prefixSnoc_frestrictLe, hsnd]
  have hpre2 : (trajEquiv S A).symm ⁻¹'
        {ω : Trajectory S A | frestrictLe (π := fun _ ↦ S × A) n (trajEquiv S A ω) = x} =
      frestrictLe (π := fun _ ↦ S × A) n ⁻¹' {x} := by ext ω; simp
  have hm : Measurable (fun ω : ℕ → S × A ↦ (frestrictLe n ω, ω (n + 1))) :=
    (measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  rw [Measure.real, Measure.real, hpre, hpre2,
    ← Measure.map_apply hm ((measurableSet_singleton x).prod (measurableSet_singleton (s', a'))),
    rawTrajProb, ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton (s', a')),
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
    Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton x), smul_eq_mul,
    ENNReal.toReal_mul, stepKernel_apply_singleton, ENNReal.toReal_mul]

/-- Backward recursive evaluation of a `T`-horizon payoff `g : (Fin T → S × A) → ℝ` starting
from epoch `t` and history `h : History S A t` under policy `u : RHPolicy M`. -/
noncomputable def policyEvalFrom (M : FiniteMDP S A) (u : RHPolicy M) (T : ℕ)
    (g : (Fin T → S × A) → ℝ) (t : ℕ) (h : History S A t) : ℝ :=
  if ht : t < T then
    ∑ a ∈ M.adm h.last, (u.decide t h a).toReal *
      ∑ s' : S, M.trans h.last a s' * policyEvalFrom M u T g (t + 1) (h.snoc a s')
  else
    g (fun i : Fin T ↦ h.pairs ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_not_lt ht)⟩)
termination_by T - t
decreasing_by omega

/-- Step equation for `policyEvalFrom` when `t < T`. -/
lemma policyEvalFrom_lt (M : FiniteMDP S A) (u : RHPolicy M) (T : ℕ)
    (g : (Fin T → S × A) → ℝ) {t : ℕ} (ht : t < T) (h : History S A t) :
    policyEvalFrom M u T g t h =
      ∑ a ∈ M.adm h.last, (u.decide t h a).toReal *
        ∑ s' : S, M.trans h.last a s' * policyEvalFrom M u T g (t + 1) (h.snoc a s') := by
  rw [policyEvalFrom, dite_eq_left ht]

/-- Terminal equation for `policyEvalFrom` when `T ≤ t`. -/
lemma policyEvalFrom_ge (M : FiniteMDP S A) (u : RHPolicy M) (T : ℕ)
    (g : (Fin T → S × A) → ℝ) {t : ℕ} (ht : T ≤ t) (h : History S A t) :
    policyEvalFrom M u T g t h =
      g (fun i : Fin T ↦ h.pairs ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩) := by
  rw [policyEvalFrom, dite_eq_right (Nat.not_lt.mpr ht)]

private lemma integral_prefix_eq_policyEvalFrom_raw (M : FiniteMDP S A) (u : RHPolicy M)
    (s₀ : S) (T : ℕ) (g : (Fin T → S × A) → ℝ) :
    let _ : MeasurableSpace (S × A) := discreteProdMS S A
    ∫ ω : ℕ → S × A, g (fun t : Fin T ↦ ω t) ∂(rawTrajProb M u s₀) =
      policyEvalFrom M u T g 0 (History.nil s₀) := by
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  cases T with
  | zero =>
    have h0 : (fun ω : ℕ → S × A ↦ g (fun t : Fin 0 ↦ ω t)) = fun _ ↦ g Fin.elim0 := by
      funext ω; congr 1; funext t; exact Fin.elim0 t
    rw [h0, integral_const, probReal_univ, one_smul, policyEvalFrom_ge M u 0 g le_rfl]
    congr 1
  | succ n =>
    let W : (t : ℕ) → (Π _ : Iic t, S × A) → ℝ := fun t x ↦
      ∑ s' : S, M.trans (x ⟨t, mem_Iic.mpr le_rfl⟩).1 (x ⟨t, mem_Iic.mpr le_rfl⟩).2 s' *
        policyEvalFrom M u (n + 1) g (t + 1)
          ((History.ofPrefix x).snoc (x ⟨t, mem_Iic.mpr le_rfl⟩).2 s')
    have hstep : ∀ t : ℕ, t ≤ n →
        ∫ ω, W t (frestrictLe (π := fun _ ↦ S × A) t ω) ∂(rawTrajProb M u s₀) =
          ∫ ω, W n (frestrictLe (π := fun _ ↦ S × A) n ω) ∂(rawTrajProb M u s₀) := by
      intro t ht
      suffices hdesc : ∀ k : ℕ, t + k ≤ n →
          ∫ ω, W t (frestrictLe (π := fun _ ↦ S × A) t ω) ∂(rawTrajProb M u s₀) =
            ∫ ω, W (t + k) (frestrictLe (π := fun _ ↦ S × A) (t + k) ω)
              ∂(rawTrajProb M u s₀) by
        have hkn := hdesc (n - t) (by omega)
        rwa [show t + (n - t) = n by omega] at hkn
      intro k hk
      induction k with
      | zero => simp
      | succ m ih =>
        rw [ih (by omega)]
        set k' := t + m
        have hk'_lt : k' + 1 < n + 1 := by omega
        rw [show t + (m + 1) = k' + 1 by omega,
          integral_frestrictLe_succ_raw M u s₀ k' (W (k' + 1))]
        refine integral_congr_ae ?_
        filter_upwards [rawTrajProb_ae_mem_adm M u s₀ k'] with ω hadm
        dsimp [W]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [M.stepPMF_apply_of_mem hadm s']
        congr 1
        rw [policyEvalFrom_lt M u (n + 1) g hk'_lt]
        have hlast : ((History.ofPrefix (frestrictLe (π := fun _ ↦ S × A) k' ω)).snoc
            (ω k').2 s').last = s' := rfl
        change ∑ a ∈ M.adm _, _ = _
        rw [hlast]
        refine Finset.sum_congr rfl fun a' _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun s'' _ ↦ ?_
        simp only [prefixSnoc_last]
        congr 1
        rw [history_ofPrefix_prefixSnoc]
        rfl
    have hn_eq : ∫ ω, g (fun t : Fin (n + 1) ↦ ω t) ∂(rawTrajProb M u s₀) =
        ∫ ω, W n (frestrictLe (π := fun _ ↦ S × A) n ω) ∂(rawTrajProb M u s₀) := by
      refine integral_congr_ae ?_
      filter_upwards [rawTrajProb_ae_mem_adm M u s₀ n] with ω hadm
      dsimp [W]
      have hterm : ∀ s' : S,
          policyEvalFrom M u (n + 1) g (n + 1)
            ((History.ofPrefix (frestrictLe (π := fun _ ↦ S × A) n ω)).snoc (ω n).2 s') =
            g (fun t : Fin (n + 1) ↦ ω t) := fun s' ↦ by
        rw [policyEvalFrom_ge M u (n + 1) g le_rfl]
        congr 1
        funext i
        have hcast : (⟨i.1, Nat.lt_of_lt_of_le i.2 le_rfl⟩ : Fin (n + 1)) = i := rfl
        rw [hcast]
        refine Fin.lastCases ?_ ?_ i
        · simp [frestrictLe_apply]
        · intro j; simp [frestrictLe_apply]
      simp_rw [hterm, ← Finset.sum_mul, M.trans_sum_eq_one _ _ hadm, one_mul]
    rw [hn_eq, ← hstep 0 (Nat.zero_le n), integral_frestrictLe_zero_raw,
      policyEvalFrom_lt M u (n + 1) g (Nat.zero_lt_succ n) (History.nil s₀)]
    refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
    congr 1

/-- Exact finite-horizon expectation formula: for any `T` and `g : (Fin T → S × A) → ℝ`,
$\mathbb{E}_{s_0}^u[g((S_0, A_0), \dots, (S_{T-1}, A_{T-1}))]$ equals the recursive policy
evaluation `policyEvalFrom M u T g 0 (History.nil s₀)`. -/
theorem integral_prefix_eq_policyEvalFrom (M : FiniteMDP S A) (u : RHPolicy M) (s₀ : S)
    (T : ℕ) (g : (Fin T → S × A) → ℝ) :
    ∫ ω, g (fun t : Fin T ↦ ω t) ∂(trajProb M u s₀) =
      policyEvalFrom M u T g 0 (History.nil s₀) := by
  rw [integral_trajProb_eq_raw M u s₀ _ (Trajectory.measurable_comp_prefix T g)]
  simpa only [trajEquiv_symm_apply] using integral_prefix_eq_policyEvalFrom_raw M u s₀ T g

/-- Induced one-step state transition matrix $P^u(s' \mid s) := \sum_{a \in \mathcal{A}(s)}
u(a \mid s) P(s' \mid s, a)$ of a stationary policy $u \in \mathcal{U}^{\mathrm{RS}}$. -/
noncomputable def FiniteMDP.policyMatrix (M : FiniteMDP S A) (u : RSPolicy M) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a ∈ M.adm s, (u.decide s a).toReal * M.trans s a s'

/-- Unfolding formula for `FiniteMDP.policyMatrix`. -/
lemma FiniteMDP.policyMatrix_def (M : FiniteMDP S A) (u : RSPolicy M) :
    M.policyMatrix u =
      Matrix.of fun s s' ↦ ∑ a ∈ M.adm s, (u.decide s a).toReal * M.trans s a s' := rfl

@[simp, grind =]
lemma FiniteMDP.policyMatrix_apply (M : FiniteMDP S A) (u : RSPolicy M) (s s' : S) :
    M.policyMatrix u s s' = ∑ a ∈ M.adm s, (u.decide s a).toReal * M.trans s a s' := rfl

/-- The induced transition matrix `M.policyMatrix u` of any stationary policy is row-stochastic. -/
theorem isStochasticMatrix_policyMatrix (M : FiniteMDP S A) (u : RSPolicy M) :
    IsStochasticMatrix (M.policyMatrix u) := by
  refine ⟨fun s s' ↦ Finset.sum_nonneg fun a ha ↦
      mul_nonneg ENNReal.toReal_nonneg (M.trans_nonneg s a ha s'), fun s ↦ ?_⟩
  simp_rw [FiniteMDP.policyMatrix_apply]
  rw [Finset.sum_comm]
  have h1 : ∀ a ∈ M.adm s, ∑ s' : S, (u.decide s a).toReal * M.trans s a s' =
      (u.decide s a).toReal := fun a ha ↦ by
    rw [← Finset.mul_sum, M.trans_sum_eq_one s a ha, mul_one]
  rw [Finset.sum_congr rfl h1, u.sum_adm_toReal_eq_one s]

private lemma initMeasure_fst_singleton [DecidableEq S] (M : FiniteMDP S A) (u : RHPolicy M)
    (s₀ s : S) :
    let _ : MeasurableSpace (S × A) := discreteProdMS S A
    initMeasure M u s₀ {p : S × A | p.1 = s} = if s = s₀ then 1 else 0 := by
  classical
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  have hset : {p : S × A | p.1 = s} =
      ((Finset.univ.filter fun p : S × A ↦ p.1 = s) : Set (S × A)) := by ext; simp
  change ((u.decide 0 (History.nil s₀)).map (s₀, ·)).toMeasure {p : S × A | p.1 = s} = _
  rw [hset, PMF.toMeasure_apply_finset]
  have hfilt : Finset.univ.filter (fun p : S × A ↦ p.1 = s) =
      Finset.univ.image (fun a : A ↦ (s, a)) := by ext ⟨s', a'⟩; simp [eq_comm]
  rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2)]
  have hpmf : ∀ a : A, ((u.decide 0 (History.nil s₀)).map (s₀, ·)) (s, a) =
      if s = s₀ then u.decide 0 (History.nil s₀) a else 0 := fun a ↦ by
    rw [PMF.map_apply]
    by_cases hs : s = s₀
    · subst hs; rw [ite_eq_left rfl, tsum_eq_single a]
      · simp
      · intro b hb; simp [Prod.mk.injEq, hb.symm]
    · rw [ite_eq_right hs]
      have hne : ∀ b : A, (s, a) ≠ (s₀, b) := fun b h ↦ hs (congrArg Prod.fst h)
      simp [hne]
  simp_rw [hpmf]
  by_cases hs : s = s₀
  · subst hs; simp only [↓reduceIte]
    exact ((u.decide 0 (History.nil s)).hasSum_coe_one.unique (hasSum_fintype _)).symm
  · simp [hs]

private lemma stepKernel_rs_apply_fst (M : FiniteMDP S A) (u : RSPolicy M) (n : ℕ)
    (x : Π _ : Iic n, S × A) (s : S) :
    let _ : MeasurableSpace (S × A) := discreteProdMS S A
    stepKernel M u.toRHPolicy n x {p : S × A | p.1 = s} =
      M.stepPMF (x ⟨n, mem_Iic.mpr le_rfl⟩).1 (x ⟨n, mem_Iic.mpr le_rfl⟩).2 s := by
  classical
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  have _ : DiscreteMeasurableSpace (S × A) := discreteMeasurableSpace_discreteProdMS S A
  change (stepPMFDist M u.toRHPolicy n x).toMeasure {p : S × A | p.1 = s} = _
  rw [PMF.toMeasure_apply _ (DiscreteMeasurableSpace.forall_measurableSet _),
    tsum_eq_sum (s := Finset.univ) (fun _ h ↦ (h (Finset.mem_univ _)).elim),
    Fintype.sum_prod_type, Finset.sum_eq_single s]
  · have hrow : ∑ b : A, Set.indicator {p : S × A | p.1 = s}
        (⇑(stepPMFDist M u.toRHPolicy n x)) (s, b) =
        ∑ b : A, M.stepPMF (x ⟨n, mem_Iic.mpr le_rfl⟩).1
          (x ⟨n, mem_Iic.mpr le_rfl⟩).2 s * u.decide s b := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [stepPMFDist_apply, RSPolicy.toRHPolicy_decide]
    have hsum1 : ∑ b : A, u.decide s b = 1 :=
      ((u.decide s).hasSum_coe_one.unique (hasSum_fintype _)).symm
    rw [hrow, ← Finset.mul_sum, hsum1, mul_one]
  · intro s'' _ hs''
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [hs'']
  · intro hnot; exact False.elim (hnot (Finset.mem_univ s))

private lemma trajProb_real_state_action_of_state (M : FiniteMDP S A)
    (u : RSPolicy M) (s₀ s : S) (a : A) (t : ℕ) :
    (trajProb M u.toRHPolicy s₀).real {ω | ω t = (s, a)} =
      (trajProb M u.toRHPolicy s₀).real {ω | (ω t).1 = s} * (u.decide s a).toReal := by
  classical
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  have _ : MeasurableSingletonClass (S × A) := measurableSingletonClass_discreteProdMS S A
  have _ : DiscreteMeasurableSpace (S × A) := discreteMeasurableSpace_discreteProdMS S A
  have hm1 : MeasurableSet {ω : Trajectory S A | ω t = (s, a)} :=
    (Trajectory.measurable_eval t) (measurableSet_singleton (s, a))
  have hm2 : MeasurableSet {ω : Trajectory S A | (ω t).1 = s} :=
    (Trajectory.measurable_eval t)
      (DiscreteMeasurableSpace.forall_measurableSet (s := {p : S × A | p.1 = s}))
  rw [measureReal_trajProb_eq_raw M u.toRHPolicy s₀ hm1,
    measureReal_trajProb_eq_raw M u.toRHPolicy s₀ hm2]
  cases t with
  | zero =>
    rw [Measure.real, Measure.real]
    have hpre1 : (trajEquiv S A).symm ⁻¹' {ω : Trajectory S A | ω 0 = (s, a)} =
        (fun ω : ℕ → S × A ↦ ω 0) ⁻¹' {(s, a)} := by ext ω; simp [trajEquiv_symm_apply]
    have hpre2 : (trajEquiv S A).symm ⁻¹' {ω : Trajectory S A | (ω 0).1 = s} =
        (fun ω : ℕ → S × A ↦ ω 0) ⁻¹' {p : S × A | p.1 = s} := by
      ext ω; simp [trajEquiv_symm_apply]
    rw [hpre1, hpre2, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
      ← Measure.map_apply (measurable_pi_apply 0) (DiscreteMeasurableSpace.forall_measurableSet _),
      rawTrajProb_map_eval_zero, initMeasure_apply_singleton, initMeasure_fst_singleton]
    by_cases hs : s = s₀
    · subst hs; simp
    · simp [hs]
  | succ n =>
    rw [Measure.real, Measure.real]
    have hpre1 : (trajEquiv S A).symm ⁻¹' {ω : Trajectory S A | ω (n + 1) = (s, a)} =
        (fun ω : ℕ → S × A ↦ (frestrictLe n ω, ω (n + 1))) ⁻¹' (Set.univ ×ˢ {(s, a)}) := by
      ext ω; simp [trajEquiv_symm_apply]
    have hpre2 : (trajEquiv S A).symm ⁻¹' {ω : Trajectory S A | (ω (n + 1)).1 = s} =
        (fun ω : ℕ → S × A ↦ (frestrictLe n ω, ω (n + 1))) ⁻¹'
          (Set.univ ×ˢ {p : S × A | p.1 = s}) := by ext ω; simp [trajEquiv_symm_apply]
    have hm : Measurable (fun ω : ℕ → S × A ↦ (frestrictLe n ω, ω (n + 1))) :=
      (measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
    rw [hpre1, hpre2, ← Measure.map_apply hm (.univ |>.prod (measurableSet_singleton _)),
      ← Measure.map_apply hm (.univ |>.prod (DiscreteMeasurableSpace.forall_measurableSet _)),
      rawTrajProb, ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.compProd_apply_prod .univ (measurableSet_singleton _),
      Measure.compProd_apply_prod .univ (DiscreteMeasurableSpace.forall_measurableSet _),
      Measure.restrict_univ]
    have hker : ∀ x : Π _ : Iic n, S × A,
        stepKernel M u.toRHPolicy n x {(s, a)} =
          stepKernel M u.toRHPolicy n x {p : S × A | p.1 = s} * u.decide s a := fun x ↦ by
      rw [stepKernel_apply_singleton, stepKernel_rs_apply_fst, RSPolicy.toRHPolicy_decide,
        History.snoc_last]
    simp_rw [hker, lintegral_mul_const _ (Kernel.measurable_coe _
      (DiscreteMeasurableSpace.forall_measurableSet _)), ENNReal.toReal_mul]

/-- Exact $t$-step state marginal under stationary policy `u : RSPolicy M`:
$\mathbb{P}_{s_0}^u(S_t = s) = ((P^u)^t)_{s_0, s}$. -/
theorem trajProb_state_eq_pow [DecidableEq S] (M : FiniteMDP S A) (u : RSPolicy M)
    (s₀ s : S) (t : ℕ) :
    (trajProb M u.toRHPolicy s₀).real {ω | (ω t).1 = s} = (M.policyMatrix u ^ t) s₀ s := by
  classical
  let _ : MeasurableSpace (S × A) := discreteProdMS S A
  have _ : MeasurableSingletonClass (S × A) := measurableSingletonClass_discreteProdMS S A
  have _ : DiscreteMeasurableSpace (S × A) := discreteMeasurableSpace_discreteProdMS S A
  induction t generalizing s with
  | zero =>
    have hm0 : MeasurableSet {ω : Trajectory S A | (ω 0).1 = s} :=
      (Trajectory.measurable_eval 0)
        (DiscreteMeasurableSpace.forall_measurableSet (s := {p : S × A | p.1 = s}))
    rw [measureReal_trajProb_eq_raw M u.toRHPolicy s₀ hm0]
    have hpre : (trajEquiv S A).symm ⁻¹' {ω : Trajectory S A | (ω 0).1 = s} =
        (fun ω : ℕ → S × A ↦ ω 0) ⁻¹' {p : S × A | p.1 = s} := by
      ext ω; simp [trajEquiv_symm_apply]
    rw [Measure.real, hpre,
      ← Measure.map_apply (measurable_pi_apply 0) (DiscreteMeasurableSpace.forall_measurableSet _),
      rawTrajProb_map_eval_zero, initMeasure_fst_singleton, pow_zero, Matrix.one_apply]
    by_cases hs : s₀ = s
    · subst hs; simp
    · simp [hs, Ne.symm hs]
  | succ n ih =>
    have hm1 : MeasurableSet {ω : Trajectory S A | (ω (n + 1)).1 = s} :=
      (Trajectory.measurable_eval (n + 1))
        (DiscreteMeasurableSpace.forall_measurableSet (s := {p : S × A | p.1 = s}))
    rw [measureReal_trajProb_eq_raw M u.toRHPolicy s₀ hm1]
    have hpre : (trajEquiv S A).symm ⁻¹' {ω : Trajectory S A | (ω (n + 1)).1 = s} =
        (fun ω : ℕ → S × A ↦ (frestrictLe n ω, ω (n + 1))) ⁻¹'
          (Set.univ ×ˢ {p : S × A | p.1 = s}) := by ext ω; simp [trajEquiv_symm_apply]
    have hm : Measurable (fun ω : ℕ → S × A ↦ (frestrictLe n ω, ω (n + 1))) :=
      (measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
    rw [Measure.real, hpre,
      ← Measure.map_apply hm (.univ |>.prod (DiscreteMeasurableSpace.forall_measurableSet _)),
      rawTrajProb, ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.compProd_apply_prod .univ (DiscreteMeasurableSpace.forall_measurableSet _),
      Measure.restrict_univ]
    simp_rw [stepKernel_rs_apply_fst]
    have hl : (∫⁻ x : Π _ : Iic n, S × A, M.stepPMF (x ⟨n, mem_Iic.mpr le_rfl⟩).1
        (x ⟨n, mem_Iic.mpr le_rfl⟩).2 s
        ∂((rawTrajProb M u.toRHPolicy s₀).map (frestrictLe n))).toReal =
        ∫ ω : ℕ → S × A, (M.stepPMF (ω n).1 (ω n).2 s).toReal
          ∂(rawTrajProb M u.toRHPolicy s₀) := by
      have _ : DiscreteMeasurableSpace (Π _ : Iic n, S × A) :=
        discreteMeasurableSpace_discretePrefixMS S A n
      have hf_meas : Measurable (fun x : Π _ : Iic n, S × A ↦
          M.stepPMF (x ⟨n, mem_Iic.mpr le_rfl⟩).1 (x ⟨n, mem_Iic.mpr le_rfl⟩).2 s) :=
        Measurable.of_discrete
      rw [← integral_toReal hf_meas.aemeasurable (ae_of_all _ fun _ ↦ PMF.apply_lt_top _ _)]
      change ∫ x : Π _ : Iic n, S × A, (M.stepPMF (x ⟨n, mem_Iic.mpr le_rfl⟩).1
        (x ⟨n, mem_Iic.mpr le_rfl⟩).2 s).toReal ∂((rawTrajProb M u.toRHPolicy s₀).map
          (frestrictLe n)) = _
      rw [integral_map (measurable_frestrictLe n).aemeasurable
        (Measurable.of_discrete.aestronglyMeasurable)]
      rfl
    have hraw : (Kernel.trajMeasure (initMeasure M u.toRHPolicy s₀) (stepKernel M u.toRHPolicy)) =
        rawTrajProb M u.toRHPolicy s₀ := rfl
    rw [hraw, hl]
    have hae : (∫ ω : ℕ → S × A, (M.stepPMF (ω n).1 (ω n).2 s).toReal
          ∂(rawTrajProb M u.toRHPolicy s₀)) =
        ∑ s' : S, ∑ a : A, (trajProb M u.toRHPolicy s₀).real {ω | ω n = (s', a)} *
          (M.stepPMF s' a s).toReal := by
      have hmap : (∫ ω : ℕ → S × A, (M.stepPMF (ω n).1 (ω n).2 s).toReal
            ∂(rawTrajProb M u.toRHPolicy s₀)) =
          ∫ p : S × A, (M.stepPMF p.1 p.2 s).toReal
            ∂((rawTrajProb M u.toRHPolicy s₀).map (fun ω : ℕ → S × A ↦ ω n)) := by
        rw [integral_map (measurable_pi_apply n).aemeasurable
          (Measurable.of_discrete
            (f := fun p : S × A ↦ (M.stepPMF p.1 p.2 s).toReal)).aestronglyMeasurable]
      rw [hmap, integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      have hmn : MeasurableSet {ω : Trajectory S A | ω n = (s', a)} :=
        (Trajectory.measurable_eval n) (measurableSet_singleton (s', a))
      rw [measureReal_trajProb_eq_raw M u.toRHPolicy s₀ hmn, Measure.real,
        Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton _), smul_eq_mul]
      have hpre' : (trajEquiv S A).symm ⁻¹' {ω : Trajectory S A | ω n = (s', a)} =
          (fun ω : ℕ → S × A ↦ ω n) ⁻¹' {(s', a)} := by ext ω; simp [trajEquiv_symm_apply]
      rw [hpre']
      rfl
    rw [hae]
    simp_rw [trajProb_real_state_action_of_state M u s₀ _ _ n, ih, mul_assoc, ← Finset.mul_sum]
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    congr 1
    rw [FiniteMDP.policyMatrix_apply]
    refine (Finset.sum_subset (Finset.subset_univ (M.adm s')) fun a _ hnot ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun a ha ↦ by rw [M.stepPMF_apply_of_mem ha s])
    have h0 : u.decide s' a = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr fun hs ↦ hnot (u.mem_adm s' a hs)
    simp [h0]

/-- Exact $t$-step state-action marginal under stationary policy `u : RSPolicy M`:
$\mathbb{P}_{s_0}^u(S_t = s, A_t = a) = ((P^u)^t)_{s_0, s} \, u(a \mid s)$. -/
theorem trajProb_state_action_eq_pow [DecidableEq S] (M : FiniteMDP S A) (u : RSPolicy M)
    (s₀ s : S) (a : A) (t : ℕ) :
    (trajProb M u.toRHPolicy s₀).real {ω | ω t = (s, a)} =
      (M.policyMatrix u ^ t) s₀ s * (u.decide s a).toReal := by
  rw [trajProb_real_state_action_of_state, trajProb_state_eq_pow]

end TrajectoryMeasure

/-! ### 4. Finite-Horizon Accumulated Reward and Support $\Lambda_0$ -/

section FiniteHorizonReward

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Accumulated $T$-horizon reward $R_{0:T}(\omega) := \sum_{t=0}^{T-1} r(s_t, a_t)$ along
trajectory $\omega$. -/
def accumReward (M : FiniteMDP S A) (T : ℕ) (ω : Trajectory S A) : ℝ :=
  ∑ t : Fin T, M.reward (ω t).1 (ω t).2

/-- Unfolding formula for `accumReward`. -/
lemma accumReward_def (M : FiniteMDP S A) (T : ℕ) (ω : Trajectory S A) :
    accumReward M T ω = ∑ t : Fin T, M.reward (ω t).1 (ω t).2 := rfl

@[fun_prop]
lemma measurable_accumReward (M : FiniteMDP S A) (T : ℕ) :
    Measurable (accumReward M T) := by
  change Measurable (fun ω : Trajectory S A ↦ ∑ t : Fin T, M.reward (ω t).1 (ω t).2)
  exact Trajectory.measurable_comp_prefix (S := S) (A := A) T
    (fun x ↦ ∑ t : Fin T, M.reward (x t).1 (x t).2)

/-- Finite support $\Lambda_0 := \left\{\sum_{t=0}^{T-1} r(s_t, a_t) :
(s_t, a_t) \in \mathcal{K}\right\}$ of $T$-horizon accumulated rewards. -/
noncomputable def horizonRewardSupport (M : FiniteMDP S A) (T : ℕ) : Finset ℝ :=
  by classical
    exact Finset.univ.image fun f : Fin T → Σ s : S, M.adm s ↦
      ∑ t : Fin T, M.reward (f t).1 (f t).2.1

/-- Unfolding formula for `horizonRewardSupport`. -/
lemma horizonRewardSupport_def (M : FiniteMDP S A) (T : ℕ) :
    horizonRewardSupport M T =
      by classical
        exact Finset.univ.image fun f : Fin T → Σ s : S, M.adm s ↦
          ∑ t : Fin T, M.reward (f t).1 (f t).2.1 := rfl

/-- Membership characterization for `horizonRewardSupport`. -/
@[simp, grind =]
lemma mem_horizonRewardSupport_iff (M : FiniteMDP S A) (T : ℕ) (x : ℝ) :
    x ∈ horizonRewardSupport M T ↔
      ∃ f : Fin T → S × A, (∀ t, (f t).2 ∈ M.adm (f t).1) ∧
        ∑ t : Fin T, M.reward (f t).1 (f t).2 = x := by
  classical
  rw [horizonRewardSupport_def, Finset.mem_image]
  constructor
  · rintro ⟨f, _, rfl⟩
    exact ⟨fun t ↦ ((f t).1, (f t).2.1), fun t ↦ (f t).2.2, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fun t ↦ ⟨(f t).1, ⟨(f t).2, hf t⟩⟩, Finset.mem_univ _, rfl⟩

/-- Whenever `S` is nonempty, `horizonRewardSupport M T` is nonempty. -/
lemma horizonRewardSupport_nonempty (M : FiniteMDP S A) (T : ℕ) [Nonempty S] :
    (horizonRewardSupport M T).Nonempty := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨a, ha⟩ := M.adm_nonempty s
  exact ⟨∑ _ : Fin T, M.reward s a,
    (mem_horizonRewardSupport_iff M T _).mpr ⟨fun _ ↦ (s, a), fun _ ↦ ha, rfl⟩⟩

/-- At horizon `T = 1`, `horizonRewardSupport M 1` coincides with `M.rewardSupport`. -/
lemma horizonRewardSupport_one (M : FiniteMDP S A) :
    horizonRewardSupport M 1 = M.rewardSupport := by
  classical
  ext x
  rw [mem_horizonRewardSupport_iff, FiniteMDP.mem_rewardSupport_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨(f 0).1, (f 0).2, hf 0, by simp⟩
  · rintro ⟨s, a, ha, rfl⟩
    exact ⟨fun _ ↦ (s, a), fun _ ↦ ha, by simp⟩

/-- Almost surely under `trajProb M u s₀`, the $T$-horizon accumulated reward `accumReward M T ω`
lies in the finite set `horizonRewardSupport M T`. -/
theorem accumReward_mem_horizonRewardSupport_ae (M : FiniteMDP S A) (u : RHPolicy M)
    (s₀ : S) (T : ℕ) :
    ∀ᵐ ω ∂(trajProb M u s₀), accumReward M T ω ∈ (horizonRewardSupport M T : Set ℝ) := by
  have hae : ∀ᵐ ω ∂(trajProb M u s₀), ∀ t : Fin T, (ω t).2 ∈ M.adm (ω t).1 :=
    ae_all_iff.mpr fun t ↦ ae_mem_adm M u s₀ t
  filter_upwards [hae] with ω hω
  rw [Finset.mem_coe, mem_horizonRewardSupport_iff]
  exact ⟨fun t ↦ ω t, hω, rfl⟩

end FiniteHorizonReward

end Papers.arxiv_2507_22355
