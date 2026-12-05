module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Guo, Xin Wen, "Nonstationary
   nonzero-sum Markov games under a probability criterion", arXiv:2505.10126,
   https://arxiv.org/abs/2505.10126. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.Probability.Kernel.PMF

/-!
# Nonstationary Nonzero-Sum Markov Games: Model, Policies, and Process

This module formalizes the game model, admissible histories, policies, and Ionescu–Tulcea
stochastic process from Section 2 of
*Nonstationary nonzero-sum Markov games under a probability criterion* (arXiv:2505.10126) under
standard Lean axioms.

## Main declarations

- `NonstationaryMarkovGame`: nonstationary $N$-person Markov game carrier with stage state sets
  $S_n$, nonempty target set $D \subseteq \bigcap_{n \ge 0} S_n$, finite nonempty action sets
  $A_n^k(i)$, transition PMFs $p_n(\cdot \mid i, \bm{a})$, and nonnegative rational rewards
  $r_n^k(i, \bm{a})$.
- `NonstationaryMarkovGame.StagePoint`, `NonstationaryMarkovGame.Path`,
  `NonstationaryMarkovGame.History`: stage observations, sample paths, and admissible histories.
- `NonstationaryMarkovGame.Policy`, `NonstationaryMarkovGame.MarkovStepPolicy`,
  `NonstationaryMarkovGame.MarkovPolicy`, `NonstationaryMarkovGame.Multipolicy`,
  `NonstationaryMarkovGame.MarkovMultipolicy`: randomized history-dependent and Markov policies,
  embeddings, and kernel realizations.
- `NonstationaryMarkovGame.trajMeasure`, `NonstationaryMarkovGame.diracTrajMeasure`,
  `NonstationaryMarkovGame.condProb_actionValRV_eq`,
  `NonstationaryMarkovGame.condProb_playerGoalRV_succ_mem`,
  `NonstationaryMarkovGame.condProb_stateRV_succ_eq`: Ionescu–Tulcea trajectory measure and
  conditional transition laws.

## Source correspondence

- `\label{sec2}` (`\ref{model}`): `NonstationaryMarkovGame`, `JointAction`, `rewardVec`,
  `targetTransProb`.
- `\label{sec2}` (admissible histories $\mathbb{H}_n$, Definition 1): `History`, `Policy`,
  `MarkovStepPolicy`, `MarkovPolicy`, `IsMarkovPolicy`, `Multipolicy`, `MarkovMultipolicy`.
- `\label{sec2}` (`(\ref{measure})`, `(\ref{lambda})`, `(\ref{P})`): `trajMeasure`,
  `condProb_actionValRV_eq`, `condProb_playerGoalRV_succ_mem`, `condProb_stateRV_succ_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2505_10126

/-! ### 1. Nonstationary Markov game model -/

/-- A nonstationary $N$-person nonzero-sum discrete-time Markov game with state spaces
$S_n \subseteq \mathrm{State}$, nonempty target set $D \subseteq \bigcap_{n \ge 0} S_n$,
finite nonempty action sets $A_n^k(i)$, transition PMFs $p_n(\cdot \mid i, \bm{a})$, and
nonnegative rational rewards $r_n^k(i, \bm{a})$. -/
structure NonstationaryMarkovGame (N : ℕ) (State : Type*) (Act : ℕ → Fin N → Type*) where
  /-- Stage state spaces $S_n \subseteq \mathrm{State}$. -/
  S : ℕ → Set State
  /-- Target state set $D$. -/
  D : Set State
  hD_ne : D.Nonempty
  hD_sub : ∀ n, D ⊆ S n
  /-- Finite available action sets $A_n^k(i)$. -/
  avail : (n : ℕ) → (k : Fin N) → S n → Finset (Act n k)
  avail_nonempty : ∀ n k i, (avail n k i).Nonempty
  /-- One-step state transition PMF $p_n(\cdot \mid i, \bm{a})$ on $S_{n+1}$. -/
  trans : (n : ℕ) → (i : S n) → ((k : Fin N) → avail n k i) → PMF (S (n + 1))
  /-- Stage-$n$ rational reward function $r_n^k(i, \bm{a})$. -/
  reward : (n : ℕ) → (k : Fin N) → (i : S n) → ((k' : Fin N) → avail n k' i) → ℚ
  reward_nonneg : ∀ n k i a, 0 ≤ reward n k i a

namespace NonstationaryMarkovGame

section Basic

variable {N : ℕ} {State : Type*} {Act : ℕ → Fin N → Type*}
  (G : NonstationaryMarkovGame N State Act)

/-- Joint available action space $\bm{A}_n(i) = \prod_{k=1}^N A_n^k(i)$. -/
abbrev JointAction (n : ℕ) (i : G.S n) : Type _ := (k : Fin N) → G.avail n k i

/-- Complement $S_n \setminus D$ of the target set in stage $n$. -/
abbrev OutsideD (n : ℕ) : Type _ := {i : G.S n // i.1 ∉ G.D}

instance instNonemptyState (n : ℕ) : Nonempty (G.S n) :=
  let ⟨d, hd⟩ := G.hD_ne; ⟨⟨d, G.hD_sub n hd⟩⟩

instance instNonemptyAvail (n : ℕ) (k : Fin N) (i : G.S n) : Nonempty (G.avail n k i) :=
  ⟨(G.avail_nonempty n k i).choose, (G.avail_nonempty n k i).choose_spec⟩

instance instNonemptyJointAction (n : ℕ) (i : G.S n) : Nonempty (G.JointAction n i) :=
  ⟨fun k ↦ Classical.arbitrary (G.avail n k i)⟩

instance instFintypeJointAction (n : ℕ) (i : G.S n) : Fintype (G.JointAction n i) := by
  classical
  infer_instance

instance instMeasurableSpaceJointAction (n : ℕ) (i : G.S n) :
    MeasurableSpace (G.JointAction n i) := ⊤

/-- Stage reward vector $\bm{r}_n(i, \bm{a})$. -/
def rewardVec (n : ℕ) (i : G.S n) (a : G.JointAction n i) : Fin N → ℚ :=
  fun k ↦ G.reward n k i a

lemma rewardVec_def (n : ℕ) (i : G.S n) (a : G.JointAction n i) :
    G.rewardVec n i a = fun k ↦ G.reward n k i a := rfl

@[simp, grind =]
lemma rewardVec_apply (n : ℕ) (i : G.S n) (a : G.JointAction n i) (k : Fin N) :
    G.rewardVec n i a k = G.reward n k i a := rfl

/-- One-step target transition probability $p_n(D \mid i, \bm{a})$. -/
noncomputable def targetTransProb (n : ℕ) (i : G.S n) (a : G.JointAction n i) : ℝ :=
  ∑' j : G.S (n + 1), Set.indicator {j : G.S (n + 1) | j.1 ∈ G.D}
    (fun j ↦ (G.trans n i a j).toReal) j

lemma targetTransProb_def (n : ℕ) (i : G.S n) (a : G.JointAction n i) :
    G.targetTransProb n i a =
      ∑' j : G.S (n + 1), Set.indicator {j : G.S (n + 1) | j.1 ∈ G.D}
        (fun j ↦ (G.trans n i a j).toReal) j := rfl

/-- One-step outside-target transition probability $p_n(S_{n+1} \setminus D \mid i, \bm{a})$. -/
noncomputable def complTransProb (n : ℕ) (i : G.S n) (a : G.JointAction n i) : ℝ :=
  ∑' j : G.S (n + 1), Set.indicator {j : G.S (n + 1) | j.1 ∉ G.D}
    (fun j ↦ (G.trans n i a j).toReal) j

lemma complTransProb_def (n : ℕ) (i : G.S n) (a : G.JointAction n i) :
    G.complTransProb n i a =
      ∑' j : G.S (n + 1), Set.indicator {j : G.S (n + 1) | j.1 ∉ G.D}
        (fun j ↦ (G.trans n i a j).toReal) j := rfl

lemma summable_toReal_trans (n : ℕ) (i : G.S n) (a : G.JointAction n i) :
    Summable fun j : G.S (n + 1) ↦ (G.trans n i a j).toReal :=
  ENNReal.summable_toReal (G.trans n i a).tsum_coe_ne_top

lemma tsum_toReal_trans_eq_one (n : ℕ) (i : G.S n) (a : G.JointAction n i) :
    ∑' j : G.S (n + 1), (G.trans n i a j).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun j ↦ (G.trans n i a).apply_ne_top j),
    (G.trans n i a).tsum_coe, ENNReal.toReal_one]

lemma targetTransProb_nonneg (n : ℕ) (i : G.S n) (a : G.JointAction n i) :
    0 ≤ G.targetTransProb n i a :=
  tsum_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _

lemma complTransProb_nonneg (n : ℕ) (i : G.S n) (a : G.JointAction n i) :
    0 ≤ G.complTransProb n i a :=
  tsum_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _

lemma targetTransProb_add_complTransProb (n : ℕ) (i : G.S n)
    (a : G.JointAction n i) : G.targetTransProb n i a + G.complTransProb n i a = 1 := by
  classical
  have hs1 := (G.summable_toReal_trans n i a).indicator {j : G.S (n + 1) | j.1 ∈ G.D}
  have hs2 := (G.summable_toReal_trans n i a).indicator {j : G.S (n + 1) | j.1 ∉ G.D}
  rw [targetTransProb, complTransProb, ← hs1.tsum_add hs2]
  convert G.tsum_toReal_trans_eq_one n i a using 1
  refine tsum_congr fun j ↦ ?_
  by_cases hj : j.1 ∈ G.D <;> simp [hj]

lemma targetTransProb_le_one (n : ℕ) (i : G.S n) (a : G.JointAction n i) :
    G.targetTransProb n i a ≤ 1 := by
  linarith [G.complTransProb_nonneg n i a, G.targetTransProb_add_complTransProb n i a]

lemma complTransProb_eq_one_sub (n : ℕ) (i : G.S n) (a : G.JointAction n i) :
    G.complTransProb n i a = 1 - G.targetTransProb n i a := by
  linarith [G.targetTransProb_add_complTransProb n i a]

lemma complTransProb_eq_tsum_outsideD (n : ℕ) (i : G.S n)
    (a : G.JointAction n i) :
    G.complTransProb n i a = ∑' j : G.OutsideD (n + 1), (G.trans n i a j.1).toReal := by
  rw [complTransProb, ← tsum_subtype {j : G.S (n + 1) | j.1 ∉ G.D}
    fun j ↦ (G.trans n i a j).toReal]; rfl

end Basic

/-! ### 2. Stage space, sample paths, and admissible histories -/

section StageAndHistory

variable {N : ℕ} {State : Type*} {Act : ℕ → Fin N → Type*}
  (G : NonstationaryMarkovGame N State Act)

/-- A single stage-$n$ observation $(X_n, \bm{\Lambda}_n, \bm{Y}_n)$. -/
@[ext]
structure StagePoint (n : ℕ) where
  /-- Stage-$n$ state $X_n \in S_n$. -/
  state : G.S n
  /-- Stage-$n$ remaining profit goal $\bm{\Lambda}_n \in \mathbb{Q}^N$. -/
  goal : Fin N → ℚ
  /-- Stage-$n$ joint available action $\bm{Y}_n \in \bm{A}_n(X_n)$. -/
  action : G.JointAction n state

instance instMeasurableSpaceStagePoint (n : ℕ) : MeasurableSpace (G.StagePoint n) := ⊤

instance instNonemptyStagePoint (n : ℕ) : Nonempty (G.StagePoint n) :=
  let i : G.S n := Classical.arbitrary (G.S n); ⟨⟨i, 0, Classical.arbitrary (G.JointAction n i)⟩⟩

instance instCountableStagePoint [Countable State] (n : ℕ) : Countable (G.StagePoint n) := by
  refine Function.Injective.countable (β := Σ i : G.S n, (Fin N → ℚ) × G.JointAction n i)
    (f := fun p ↦ ⟨p.state, (p.goal, p.action)⟩) ?_
  rintro ⟨s₁, g₁, a₁⟩ ⟨s₂, g₂, a₂⟩ hpq; simp only [Sigma.mk.inj_iff] at hpq
  rcases hpq with ⟨rfl, h2⟩; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (eq_of_heq h2); rfl

/-- Transport a `StagePoint` along an equality of stage indices. -/
def castStagePoint {a b : ℕ} (h : a = b) (p : G.StagePoint a) : G.StagePoint b := h ▸ p

@[simp]
lemma castStagePoint_rfl {a : ℕ} (p : G.StagePoint a) : G.castStagePoint rfl p = p := rfl

/-- An infinite sample path $\omega = (X_n, \bm{\Lambda}_n, \bm{Y}_n)_{n \ge 0}$. -/
abbrev Path : Type _ := (n : ℕ) → G.StagePoint n

lemma castStagePoint_apply {a b : ℕ} (h : a = b) (ω : G.Path) :
    G.castStagePoint h (ω a) = ω b := by cases h; rfl

/-- An admissible history $h_n \in \mathbb{H}_n$ up to time $n$. -/
@[ext]
structure History (n : ℕ) where
  /-- Past stage observations up to time $n - 1$. -/
  past : ∀ m : Fin n, G.StagePoint m.1
  /-- Current stage-$n$ state $i_n \in S_n$. -/
  curState : G.S n
  /-- Current stage-$n$ goal vector $\bm{\lambda}_n \in \mathbb{Q}^N$. -/
  curGoal : Fin N → ℚ

instance instMeasurableSpaceHistory (n : ℕ) : MeasurableSpace (G.History n) := ⊤

instance instNonemptyHistory (n : ℕ) : Nonempty (G.History n) :=
  ⟨⟨fun m ↦ Classical.arbitrary (G.StagePoint m.1), Classical.arbitrary (G.S n), 0⟩⟩

instance instCountableHistory [Countable State] (n : ℕ) : Countable (G.History n) := by
  refine Function.Injective.countable
    (β := (∀ m : Fin n, G.StagePoint m.1) × G.S n × (Fin N → ℚ))
    (f := fun h ↦ (h.past, h.curState, h.curGoal)) ?_
  rintro ⟨p₁, s₁, g₁⟩ ⟨p₂, s₂, g₂⟩ hh; simp only [Prod.mk.injEq] at hh
  rcases hh with ⟨rfl, rfl, rfl⟩; rfl

/-- Initial history $(i_0, \bm{\lambda}_0) \in \mathbb{H}_0$. -/
abbrev History.zero (i : G.S 0) (lam : Fin N → ℚ) : G.History 0 := ⟨fun m ↦ Fin.elim0 m, i, lam⟩

lemma History.zero_curState (i : G.S 0) (lam : Fin N → ℚ) :
    (History.zero G i lam).curState = i := rfl

lemma History.zero_curGoal (i : G.S 0) (lam : Fin N → ℚ) :
    (History.zero G i lam).curGoal = lam := rfl

variable {G}

/-- Append one step to $h_n \in \mathbb{H}_n$ to form $h_{n+1} \in \mathbb{H}_{n+1}$. -/
abbrev History.snoc {n : ℕ} (h : G.History n) (a : G.JointAction n h.curState)
    (i : G.S (n + 1)) (lam : Fin N → ℚ) : G.History (n + 1) :=
  ⟨Fin.snoc h.past ⟨h.curState, h.curGoal, a⟩, i, lam⟩

lemma History.snoc_curState {n : ℕ} (h : G.History n) (a : G.JointAction n h.curState)
    (i : G.S (n + 1)) (lam : Fin N → ℚ) : (h.snoc a i lam).curState = i := rfl

lemma History.snoc_curGoal {n : ℕ} (h : G.History n) (a : G.JointAction n h.curState)
    (i : G.S (n + 1)) (lam : Fin N → ℚ) : (h.snoc a i lam).curGoal = lam := rfl

/-- Truncate $h_{n+1} \in \mathbb{H}_{n+1}$ to $h_n \in \mathbb{H}_n$. -/
abbrev History.init {n : ℕ} (h : G.History (n + 1)) : G.History n :=
  ⟨fun m ↦ h.past m.castSucc, (h.past (Fin.last n)).state, (h.past (Fin.last n)).goal⟩

/-- Action profile recorded at step $n$ in $h_{n+1} \in \mathbb{H}_{n+1}$. -/
abbrev History.lastAction {n : ℕ} (h : G.History (n + 1)) : G.JointAction n h.init.curState :=
  (h.past (Fin.last n)).action

@[simp]
lemma History.init_snoc {n : ℕ} (h : G.History n) (a : G.JointAction n h.curState)
    (i : G.S (n + 1)) (lam : Fin N → ℚ) : (h.snoc a i lam).init = h := by
  apply History.ext <;> [funext m; skip; skip] <;> simp

lemma History.snoc_init_lastAction {n : ℕ} (h : G.History (n + 1)) :
    h.init.snoc h.lastAction h.curState h.curGoal = h := by
  apply History.ext
  · funext m; refine Fin.lastCases (by simp; rfl) (fun j ↦ by simp) m
  · rfl
  · rfl

variable (G)

/-- Project a finite prefix on $\mathrm{Iic}\,n$ to $\mathbb{H}_n$. -/
abbrev prefixToHistory (n : ℕ) (x : (m : Finset.Iic n) → G.StagePoint m.1) : G.History n :=
  ⟨fun m ↦ x ⟨m.1, Finset.mem_Iic.2 (Nat.le_of_lt m.2)⟩,
    (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).state, (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).goal⟩

/-- Combine $h \in \mathbb{H}_n$ and $\bm{a} \in \bm{A}_n(i_n)$ into a prefix on
$\mathrm{Iic}\,n$. -/
def historyActionToPrefix {n : ℕ} (h : G.History n) (a : G.JointAction n h.curState) :
    (m : Finset.Iic n) → G.StagePoint m.1 :=
  fun m ↦ if hm : m.1 < n then h.past ⟨m.1, hm⟩
    else G.castStagePoint (le_antisymm (Finset.mem_Iic.1 m.2) (not_lt.1 hm)).symm
      ⟨h.curState, h.curGoal, a⟩

@[simp]
lemma historyActionToPrefix_apply_last {n : ℕ} (h : G.History n)
    (a : G.JointAction n h.curState) :
    G.historyActionToPrefix h a ⟨n, Finset.mem_Iic.2 le_rfl⟩ = ⟨h.curState, h.curGoal, a⟩ := by
  simp [historyActionToPrefix]

@[simp]
lemma prefixToHistory_historyActionToPrefix {n : ℕ} (h : G.History n)
    (a : G.JointAction n h.curState) : G.prefixToHistory n (G.historyActionToPrefix h a) = h := by
  apply History.ext <;> [funext m; skip; skip] <;> simp [historyActionToPrefix]

lemma historyActionToPrefix_prefixToHistory {n : ℕ}
    (x : (m : Finset.Iic n) → G.StagePoint m.1) :
    G.historyActionToPrefix (G.prefixToHistory n x)
      (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).action = x := by
  funext ⟨m, hm⟩; by_cases hlt : m < n
  · simp [historyActionToPrefix, hlt]
  · obtain rfl : n = m := (le_antisymm (Finset.mem_Iic.1 hm) (not_lt.1 hlt)).symm
    simp [historyActionToPrefix]

lemma frestrictLe₂_historyActionToPrefix_snoc {n : ℕ} (h : G.History n)
    (a : G.JointAction n h.curState) (i : G.S (n + 1)) (lam : Fin N → ℚ)
    (a' : G.JointAction (n + 1) i) :
    Preorder.frestrictLe₂ n.le_succ (G.historyActionToPrefix (h.snoc a i lam) a') =
      G.historyActionToPrefix h a := by
  funext ⟨m, hm⟩; rw [Preorder.frestrictLe₂_apply]
  by_cases hlt : m < n
  · simp only [historyActionToPrefix, hlt, ↓reduceDIte, Nat.lt_succ_of_lt hlt]
    unfold Fin.snoc; simp [hlt]
  · obtain rfl : n = m := (le_antisymm (Finset.mem_Iic.1 hm) (not_lt.1 hlt)).symm
    simp only [historyActionToPrefix, Nat.lt_succ_self n, ↓reduceDIte, lt_irrefl,
      castStagePoint_rfl]
    unfold Fin.snoc; simp

/-- State random variable $X_n(\omega)$. -/
def stateRV (n : ℕ) (ω : G.Path) : G.S n := (ω n).state

/-- Goal vector random variable $\bm{\Lambda}_n(\omega)$. -/
def goalRV (n : ℕ) (ω : G.Path) : Fin N → ℚ := (ω n).goal

/-- Player-$k$ goal random variable $\Lambda_n^k(\omega)$. -/
def playerGoalRV (k : Fin N) (n : ℕ) (ω : G.Path) : ℚ := (ω n).goal k

/-- Joint action value random variable $\bm{Y}_n(\omega)$ in $\prod_k A_n^k$. -/
def actionValRV (n : ℕ) (ω : G.Path) : (k : Fin N) → Act n k := fun k ↦ ((ω n).action k).1

/-- Player-$k$ action value random variable $Y_n^k(\omega)$ in $A_n^k$. -/
def playerActionValRV (k : Fin N) (n : ℕ) (ω : G.Path) : Act n k := ((ω n).action k).1

/-- Admissible history random variable $H_n(\omega) \in \mathbb{H}_n$. -/
def historyRV (n : ℕ) (ω : G.Path) : G.History n := G.prefixToHistory n (Preorder.frestrictLe n ω)

@[simp, grind =]
lemma stateRV_apply (n : ℕ) (ω : G.Path) : G.stateRV n ω = (ω n).state := rfl

@[simp, grind =]
lemma goalRV_apply (n : ℕ) (ω : G.Path) : G.goalRV n ω = (ω n).goal := rfl

@[simp, grind =]
lemma playerGoalRV_apply (k : Fin N) (n : ℕ) (ω : G.Path) :
    G.playerGoalRV k n ω = (ω n).goal k := rfl

@[simp, grind =]
lemma actionValRV_apply (n : ℕ) (ω : G.Path) :
    G.actionValRV n ω = fun k ↦ ((ω n).action k).1 := rfl

@[simp, grind =]
lemma playerActionValRV_apply (k : Fin N) (n : ℕ) (ω : G.Path) :
    G.playerActionValRV k n ω = ((ω n).action k).1 := rfl

@[simp, grind =]
lemma historyRV_apply (n : ℕ) (ω : G.Path) :
    G.historyRV n ω = G.prefixToHistory n (Preorder.frestrictLe n ω) := rfl

@[simp]
lemma historyRV_curState (n : ℕ) (ω : G.Path) : (G.historyRV n ω).curState = (ω n).state := rfl

@[simp]
lemma historyRV_curGoal (n : ℕ) (ω : G.Path) : (G.historyRV n ω).curGoal = (ω n).goal := rfl

@[fun_prop]
lemma measurable_goalRV (n : ℕ) : Measurable (G.goalRV n) :=
  (Measurable.of_discrete (f := StagePoint.goal)).comp (measurable_pi_apply n)

@[fun_prop]
lemma measurable_playerGoalRV (k : Fin N) (n : ℕ) : Measurable (G.playerGoalRV k n) :=
  (measurable_pi_apply k).comp (G.measurable_goalRV n)

@[fun_prop]
lemma measurable_historyRV [Countable State] (n : ℕ) : Measurable (G.historyRV n) :=
  (Measurable.of_discrete (f := G.prefixToHistory n)).comp (Preorder.measurable_frestrictLe n)

private lemma stagePoint_ext_val {n : ℕ} {p q : G.StagePoint n}
    (hs : p.state = q.state) (hg : p.goal = q.goal)
    (ha : ∀ k : Fin N, (p.action k).1 = (q.action k).1) : p = q := by
  rcases p with ⟨ps, pg, pa⟩; rcases q with ⟨qs, qg, qa⟩
  dsimp only at hs hg ha; subst hs hg; congr 1; funext k; exact Subtype.ext (ha k)

lemma historyRV_eq_and_actionValRV_eq_iff {n : ℕ} (h : G.History n)
    (a : G.JointAction n h.curState) (ω : G.Path) :
    (G.historyRV n ω = h ∧ G.actionValRV n ω = fun k ↦ (a k).1) ↔
      Preorder.frestrictLe n ω = G.historyActionToPrefix h a := by
  constructor
  · rintro ⟨hh, ha⟩; funext ⟨m, hm⟩
    by_cases hlt : m < n
    · have hp : (G.historyRV n ω).past ⟨m, hlt⟩ = h.past ⟨m, hlt⟩ := by rw [hh]
      simpa [historyRV, historyActionToPrefix, hlt] using hp
    · obtain rfl : n = m := (le_antisymm (Finset.mem_Iic.1 hm) (not_lt.1 hlt)).symm
      rw [Preorder.frestrictLe_apply, historyActionToPrefix_apply_last]
      have hs : (ω n).state = h.curState := by simpa [historyRV] using congrArg History.curState hh
      have hg : (ω n).goal = h.curGoal := by simpa [historyRV] using congrArg History.curGoal hh
      exact G.stagePoint_ext_val hs hg fun k ↦ by simpa [actionValRV] using congrFun ha k
  · intro hpre
    refine ⟨by rw [historyRV, hpre, prefixToHistory_historyActionToPrefix], funext fun k ↦ ?_⟩
    have hlast := congrArg (fun x : (m : Finset.Iic n) → G.StagePoint m.1 ↦
      ((x ⟨n, Finset.mem_Iic.2 le_rfl⟩).action k).1) hpre
    rw [historyActionToPrefix_apply_last] at hlast; exact hlast

end StageAndHistory

/-! ### 3. Randomized history-dependent and Markov policies -/

section Policies

variable {N : ℕ} {State : Type*} {Act : ℕ → Fin N → Type*}
  (G : NonstationaryMarkovGame N State Act)

/-- Randomized history-dependent policy $\pi^k \in \Pi^k$. -/
abbrev Policy (k : Fin N) : Type _ := (n : ℕ) → (h : G.History n) → PMF (G.avail n k h.curState)

/-- One-step randomized Markov decision rule $\phi_n^k \in \Phi_n^k$. -/
abbrev MarkovStepPolicy (k : Fin N) (n : ℕ) : Type _ :=
  (i : G.S n) → (Fin N → ℚ) → PMF (G.avail n k i)

/-- Randomized Markov policy $\phi^k \in \Pi_m^k$. -/
abbrev MarkovPolicy (k : Fin N) : Type _ := (n : ℕ) → G.MarkovStepPolicy k n

/-- Embed a Markov policy into history-dependent policies. -/
def markovToPolicy {k : Fin N} (φ : G.MarkovPolicy k) : G.Policy k :=
  fun n h ↦ φ n h.curState h.curGoal

@[simp, grind =]
lemma markovToPolicy_apply {k : Fin N} (φ : G.MarkovPolicy k) (n : ℕ) (h : G.History n) :
    G.markovToPolicy φ n h = φ n h.curState h.curGoal := rfl

lemma markovToPolicy_injective {k : Fin N} : Function.Injective (G.markovToPolicy (k := k)) := by
  intro φ ψ hEq; funext n i lam
  let h : G.History n := ⟨fun m ↦ Classical.arbitrary (G.StagePoint m.1), i, lam⟩
  simpa [markovToPolicy] using congrFun (congrFun hEq n) h

/-- Predicate identifying Markov policies inside $\Pi^k$. -/
def IsMarkovPolicy {k : Fin N} (π : G.Policy k) : Prop :=
  ∃ φ : G.MarkovPolicy k, π = G.markovToPolicy φ

lemma isMarkovPolicy_iff {k : Fin N} (π : G.Policy k) :
    G.IsMarkovPolicy π ↔ ∃ φ : G.MarkovPolicy k, ∀ n h, π n h = φ n h.curState h.curGoal := by
  simp [IsMarkovPolicy, funext_iff, markovToPolicy]

/-- History-dependent multipolicy $\bm{\pi} = (\pi^1, \dots, \pi^N) \in \bm{\Pi}$. -/
abbrev Multipolicy : Type _ := (k : Fin N) → G.Policy k

/-- Randomized Markov multipolicy $\bm{\phi} = (\phi^1, \dots, \phi^N) \in \bm{\Pi}_m$. -/
abbrev MarkovMultipolicy : Type _ := (k : Fin N) → G.MarkovPolicy k

/-- Embed a Markov multipolicy into history-dependent multipolicies. -/
def markovToMultipolicy (φ : G.MarkovMultipolicy) : G.Multipolicy :=
  fun k ↦ G.markovToPolicy (φ k)

@[simp, grind =]
lemma markovToMultipolicy_apply (φ : G.MarkovMultipolicy) (k : Fin N) :
    G.markovToMultipolicy φ k = G.markovToPolicy (φ k) := rfl

lemma markovToMultipolicy_injective : Function.Injective G.markovToMultipolicy := by
  intro φ ψ hEq; funext k; exact G.markovToPolicy_injective (congrFun hEq k)

/-- Replace player $k$'s policy in multipolicy $\bm{\pi}$ with $\pi'$. -/
def updateMultipolicy (π : G.Multipolicy) (k : Fin N) (π' : G.Policy k) : G.Multipolicy :=
  Function.update π k π'

lemma updateMultipolicy_def (π : G.Multipolicy) (k : Fin N) (π' : G.Policy k) :
    G.updateMultipolicy π k π' = Function.update π k π' := rfl

@[simp, grind =]
lemma updateMultipolicy_apply (π : G.Multipolicy) (k : Fin N) (π' : G.Policy k) (l : Fin N) :
    G.updateMultipolicy π k π' l = Function.update π k π' l := rfl

/-- Replace player $k$'s Markov policy in Markov multipolicy $\bm{\phi}$ with $\phi'$. -/
def updateMarkovMultipolicy (φ : G.MarkovMultipolicy) (k : Fin N) (φ' : G.MarkovPolicy k) :
    G.MarkovMultipolicy := Function.update φ k φ'

lemma updateMarkovMultipolicy_def (φ : G.MarkovMultipolicy) (k : Fin N) (φ' : G.MarkovPolicy k) :
    G.updateMarkovMultipolicy φ k φ' = Function.update φ k φ' := rfl

@[simp, grind =]
lemma updateMarkovMultipolicy_apply (φ : G.MarkovMultipolicy) (k : Fin N) (φ' : G.MarkovPolicy k)
    (l : Fin N) :
    G.updateMarkovMultipolicy φ k φ' l = Function.update φ k φ' l := rfl

lemma markovToMultipolicy_update (φ : G.MarkovMultipolicy) (k : Fin N) (φ' : G.MarkovPolicy k) :
    G.markovToMultipolicy (G.updateMarkovMultipolicy φ k φ') =
      G.updateMultipolicy (G.markovToMultipolicy φ) k (G.markovToPolicy φ') := by
  classical
  funext l; rcases eq_or_ne l k with rfl | hlk
  · simp [updateMultipolicy, updateMarkovMultipolicy]
  · simp [updateMultipolicy, updateMarkovMultipolicy, hlk]

/-- Markov kernel realization of $\pi_n^k$ from $\mathbb{H}_n$ to $A_n^k$. -/
noncomputable def policyStepKernel [Countable State] {k : Fin N} (π : G.Policy k) (n : ℕ)
    [MeasurableSpace (Act n k)] : Kernel (G.History n) (Act n k) :=
  Kernel.ofPMF fun h ↦ (π n h).map Subtype.val

instance instIsMarkovKernelPolicyStepKernel [Countable State] {k : Fin N} (π : G.Policy k)
    (n : ℕ) [MeasurableSpace (Act n k)] : IsMarkovKernel (G.policyStepKernel π n) := by
  unfold policyStepKernel; infer_instance

lemma policyStepKernel_avail_eq_one [Countable State] {k : Fin N} (π : G.Policy k) (n : ℕ)
    [MeasurableSpace (Act n k)] [MeasurableSingletonClass (Act n k)] (h : G.History n) :
    G.policyStepKernel π n h (G.avail n k h.curState : Set (Act n k)) = 1 := by
  rw [policyStepKernel, Kernel.ofPMF_apply,
    PMF.toMeasure_apply_eq_one_iff _ (G.avail n k h.curState).measurableSet, PMF.support_map]
  rintro a ⟨x, _, rfl⟩; exact x.2

/-- Markov kernel realization of $\phi_n^k$ from $S_n \times \mathbb{Q}^N$ to $A_n^k$. -/
noncomputable def markovStepKernel [Countable State] [MeasurableSpace State]
    [MeasurableSingletonClass State] {k : Fin N} {n : ℕ} (φ : G.MarkovStepPolicy k n)
    [MeasurableSpace (Act n k)] : Kernel (G.S n × (Fin N → ℚ)) (Act n k) :=
  Kernel.ofPMF fun p ↦ (φ p.1 p.2).map Subtype.val

lemma markovStepKernel_avail_eq_one [Countable State] [MeasurableSpace State]
    [MeasurableSingletonClass State] {k : Fin N} {n : ℕ} (φ : G.MarkovStepPolicy k n)
    [MeasurableSpace (Act n k)] [MeasurableSingletonClass (Act n k)] (i : G.S n)
    (lam : Fin N → ℚ) :
    G.markovStepKernel φ (i, lam) (G.avail n k i : Set (Act n k)) = 1 := by
  rw [markovStepKernel, Kernel.ofPMF_apply,
    PMF.toMeasure_apply_eq_one_iff _ (G.avail n k i).measurableSet, PMF.support_map]
  rintro a ⟨x, _, rfl⟩; exact x.2

end Policies

/-! ### 4. Ionescu–Tulcea stochastic process and conditional transition identities -/

section Process

variable {N : ℕ} {State : Type*} {Act : ℕ → Fin N → Type*}
  (G : NonstationaryMarkovGame N State Act)

lemma sum_prodPMF_eq_one {n : ℕ} {i : G.S n}
    (μ : (k : Fin N) → PMF (G.avail n k i)) :
    (∑ a : G.JointAction n i, ∏ k : Fin N, μ k (a k)) = 1 := by
  have h1 := (ProbabilityTheory.prodPMF μ).tsum_coe; rw [tsum_fintype] at h1
  simpa [ProbabilityTheory.prodPMF_apply] using h1

lemma sum_prodPMF_toReal_eq_one {n : ℕ} {i : G.S n}
    (μ : (k : Fin N) → PMF (G.avail n k i)) :
    ∑ a : G.JointAction n i, (ProbabilityTheory.prodPMF μ a).toReal = 1 := by
  have hts := (ProbabilityTheory.prodPMF μ).tsum_coe
  rw [tsum_fintype] at hts
  rw [← ENNReal.toReal_sum (fun a _ ↦ (ProbabilityTheory.prodPMF μ).apply_ne_top a),
    hts, ENNReal.toReal_one]

/-- Initial stage-$0$ PMF induced by $\gamma$ and $\bm{\pi}$. -/
noncomputable def initStagePMF (γ : PMF (G.S 0 × (Fin N → ℚ))) (π : G.Multipolicy) :
    PMF (G.StagePoint 0) :=
  γ.bind fun x ↦
    (ProbabilityTheory.prodPMF fun k ↦ π k 0 (History.zero G x.1 x.2)).map fun a ↦ ⟨x.1, x.2, a⟩

lemma initStagePMF_def (γ : PMF (G.S 0 × (Fin N → ℚ))) (π : G.Multipolicy) :
    G.initStagePMF γ π = γ.bind fun x ↦
      (ProbabilityTheory.prodPMF fun k ↦ π k 0 (History.zero G x.1 x.2)).map
        fun a ↦ ⟨x.1, x.2, a⟩ := rfl

lemma initStagePMF_apply (γ : PMF (G.S 0 × (Fin N → ℚ))) (π : G.Multipolicy)
    (p : G.StagePoint 0) :
    G.initStagePMF γ π p =
      γ (p.state, p.goal) * ∏ k : Fin N, π k 0 (History.zero G p.state p.goal) (p.action k) := by
  classical
  rcases p with ⟨ps, pg, pa⟩
  rw [initStagePMF, PMF.bind_apply, tsum_eq_single (ps, pg)]
  · rw [PMF.map_apply, tsum_eq_single pa]
    · simp [ProbabilityTheory.prodPMF_apply]
    · intro a ha; rw [ite_eq_right_iff]; intro hp; exact absurd (Eq.symm (by simpa using hp)) ha
  · intro x hx; rw [mul_eq_zero]; right; rw [PMF.map_apply]
    refine tsum_eq_zero_iff.2 fun a ↦ ite_eq_right_iff.2 fun hp ↦ ?_
    exact absurd (Prod.ext (congrArg StagePoint.state hp) (congrArg StagePoint.goal hp))
      (Ne.symm hx)

/-- One-step transition PMF from prefixes on $\mathrm{Iic}\,n$ to stage $n + 1$. -/
noncomputable def stepPMF (π : G.Multipolicy) (n : ℕ)
    (x : (m : Finset.Iic n) → G.StagePoint m.1) : PMF (G.StagePoint (n + 1)) :=
  let cur := x ⟨n, Finset.mem_Iic.2 le_rfl⟩
  let lamNext := cur.goal - G.rewardVec n cur.state cur.action
  (G.trans n cur.state cur.action).bind fun iNext ↦
    (ProbabilityTheory.prodPMF fun k ↦
      π k (n + 1) ((G.prefixToHistory n x).snoc cur.action iNext lamNext)).map
        fun aNext ↦ ⟨iNext, lamNext, aNext⟩

lemma stepPMF_apply (π : G.Multipolicy) (n : ℕ)
    (x : (m : Finset.Iic n) → G.StagePoint m.1) (q : G.StagePoint (n + 1)) :
    G.stepPMF π n x q =
      if q.goal = (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).goal -
          G.rewardVec n (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).state
            (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).action
      then G.trans n (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).state (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).action
          q.state * ∏ k : Fin N, π k (n + 1)
          ((G.prefixToHistory n x).snoc (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).action q.state q.goal)
          (q.action k)
      else 0 := by
  classical
  rcases q with ⟨qs, qg, qa⟩
  rw [stepPMF, PMF.bind_apply]; split_ifs with hgoal
  · dsimp only at hgoal; rw [tsum_eq_single qs]
    · rw [PMF.map_apply, tsum_eq_single qa]
      · rw [← hgoal]; simp [ProbabilityTheory.prodPMF_apply]
      · intro a ha; rw [ite_eq_right_iff]; intro hq
        simp only [StagePoint.mk.injEq, heq_eq_eq, true_and] at hq; exact absurd hq.2.symm ha
    · intro i hi; rw [mul_eq_zero]; right; rw [PMF.map_apply]
      refine tsum_eq_zero_iff.2 fun a ↦ ite_eq_right_iff.2 fun hq ↦ ?_
      exact absurd (congrArg StagePoint.state hq) (Ne.symm hi)
  · refine tsum_eq_zero_iff.2 fun _ ↦ ?_; rw [mul_eq_zero]; right; rw [PMF.map_apply]
    refine tsum_eq_zero_iff.2 fun a ↦ ite_eq_right_iff.2 fun hq ↦ ?_
    exact absurd (congrArg StagePoint.goal hq) hgoal

lemma stepPMF_map_state (π : G.Multipolicy) (n : ℕ)
    (x : (m : Finset.Iic n) → G.StagePoint m.1) :
    (G.stepPMF π n x).map StagePoint.state =
      G.trans n (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).state (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).action := by
  simp [stepPMF, PMF.map, Function.comp_def]

lemma stepPMF_map_goal (π : G.Multipolicy) (n : ℕ)
    (x : (m : Finset.Iic n) → G.StagePoint m.1) :
    (G.stepPMF π n x).map StagePoint.goal =
      PMF.pure ((x ⟨n, Finset.mem_Iic.2 le_rfl⟩).goal -
        G.rewardVec n (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).state
          (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).action) := by
  simp [stepPMF, PMF.map, Function.comp_def]

/-- Markov kernel induced by one-step transitions from finite prefixes on $\mathrm{Iic}\,n$. -/
noncomputable def stepKernel [Countable State] (π : G.Multipolicy) (n : ℕ) :
    Kernel ((m : Finset.Iic n) → G.StagePoint m.1) (G.StagePoint (n + 1)) :=
  Kernel.ofPMF (G.stepPMF π n)

lemma stepKernel_def [Countable State] (π : G.Multipolicy) (n : ℕ) :
    G.stepKernel π n = Kernel.ofPMF (G.stepPMF π n) := rfl

@[simp, grind =]
lemma stepKernel_apply [Countable State] (π : G.Multipolicy) (n : ℕ)
    (x : (m : Finset.Iic n) → G.StagePoint m.1) :
    G.stepKernel π n x = (G.stepPMF π n x).toMeasure := Kernel.ofPMF_apply _ _

instance instIsMarkovKernelStepKernel [Countable State] (π : G.Multipolicy) (n : ℕ) :
    IsMarkovKernel (G.stepKernel π n) := by unfold stepKernel; infer_instance

/-- Ionescu–Tulcea trajectory measure $\mathbb{P}_\gamma^{\bm{\pi}}$ on sample paths. -/
noncomputable def trajMeasure [Countable State] (γ : PMF (G.S 0 × (Fin N → ℚ)))
    (π : G.Multipolicy) : Measure G.Path :=
  ProbabilityTheory.Kernel.trajMeasure (G.initStagePMF γ π).toMeasure (G.stepKernel π)

lemma trajMeasure_def [Countable State] (γ : PMF (G.S 0 × (Fin N → ℚ))) (π : G.Multipolicy) :
    G.trajMeasure γ π =
      ProbabilityTheory.Kernel.trajMeasure (G.initStagePMF γ π).toMeasure (G.stepKernel π) := rfl

instance instIsProbabilityMeasureTrajMeasure [Countable State]
    (γ : PMF (G.S 0 × (Fin N → ℚ))) (π : G.Multipolicy) :
    IsProbabilityMeasure (G.trajMeasure γ π) := by unfold trajMeasure; infer_instance

/-- Point-mass trajectory measure $\mathbb{P}_{(i, \bm{\lambda})}^{\bm{\pi}}$. -/
noncomputable def diracTrajMeasure [Countable State] (i : G.S 0) (lam : Fin N → ℚ)
    (π : G.Multipolicy) : Measure G.Path := G.trajMeasure (PMF.pure (i, lam)) π

lemma diracTrajMeasure_def [Countable State] (i : G.S 0) (lam : Fin N → ℚ) (π : G.Multipolicy) :
    G.diracTrajMeasure i lam π = G.trajMeasure (PMF.pure (i, lam)) π := rfl

instance instIsProbabilityMeasureDiracTrajMeasure [Countable State] (i : G.S 0)
    (lam : Fin N → ℚ) (π : G.Multipolicy) :
    IsProbabilityMeasure (G.diracTrajMeasure i lam π) := by unfold diracTrajMeasure; infer_instance

/-- Probability $\mathbb{P}_\gamma^{\bm{\pi}}(H_n = h)$ of observing admissible history $h$. -/
noncomputable def historyProb [Countable State] (γ : PMF (G.S 0 × (Fin N → ℚ)))
    (π : G.Multipolicy) (n : ℕ) (h : G.History n) : ℝ :=
  (G.trajMeasure γ π).real {ω | G.historyRV n ω = h}

lemma historyProb_def [Countable State] (γ : PMF (G.S 0 × (Fin N → ℚ)))
    (π : G.Multipolicy) (n : ℕ) (h : G.History n) :
    G.historyProb γ π n h = (G.trajMeasure γ π).real {ω | G.historyRV n ω = h} := rfl

/-- Conditional probability $\mu(E \cap A) / \mu(A)$ for a measure $\mu$. -/
noncomputable def condProb {α : Type*} [MeasurableSpace α] (μ : Measure α) (E A : Set α) : ℝ :=
  μ.real (E ∩ A) / μ.real A

lemma condProb_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (E A : Set α) :
    condProb μ E A = μ.real (E ∩ A) / μ.real A := rfl

lemma measure_inter_eq_of_eq_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {E A : Set α} (hA : MeasurableSet A) (hA1 : μ A = 1) :
    μ (E ∩ A) = μ E := by
  have hsum := measure_inter_add_sdiff E hA (μ := μ)
  have h0 : μ (E \ A) = 0 :=
    measure_mono_null (fun _ h ↦ h.2) ((prob_compl_eq_zero_iff hA).2 hA1)
  rw [h0, add_zero] at hsum; exact hsum

lemma traj_frestrictLe_eq_one [Countable State] (π : G.Multipolicy) (n : ℕ)
    (x : (m : Finset.Iic n) → G.StagePoint m.1) :
    Kernel.traj (G.stepKernel π) n x {ω | Preorder.frestrictLe n ω = x} = 1 := by
  change Kernel.traj (G.stepKernel π) n x (Preorder.frestrictLe n ⁻¹' {x}) = 1
  rw [← Measure.map_apply (Preorder.measurable_frestrictLe n) (MeasurableSet.singleton x),
    ← Kernel.map_apply _ (Preorder.measurable_frestrictLe n), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Kernel.id_apply, Measure.dirac_apply' _ (MeasurableSet.singleton x)]
  simp

private lemma traj_frestrictLe_eq_zero [Countable State] (π : G.Multipolicy) (n : ℕ)
    {x y : (m : Finset.Iic n) → G.StagePoint m.1} (hy : y ≠ x) :
    Kernel.traj (G.stepKernel π) n y {ω | Preorder.frestrictLe n ω = x} = 0 := by
  change Kernel.traj (G.stepKernel π) n y (Preorder.frestrictLe n ⁻¹' {x}) = 0
  rw [← Measure.map_apply (Preorder.measurable_frestrictLe n) (MeasurableSet.singleton x),
    ← Kernel.map_apply _ (Preorder.measurable_frestrictLe n), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Kernel.id_apply, Measure.dirac_apply' _ (MeasurableSet.singleton x)]
  exact Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hy) _

lemma trajMeasure_eq_bind_map_frestrictLe [Countable State] (γ : PMF (G.S 0 × (Fin N → ℚ)))
    (π : G.Multipolicy) (n : ℕ) :
    G.trajMeasure γ π =
      (Kernel.traj (G.stepKernel π) n) ∘ₘ ((G.trajMeasure γ π).map (Preorder.frestrictLe n)) := by
  conv_lhs =>
    unfold trajMeasure Kernel.trajMeasure
    rw [← Kernel.traj_comp_partialTraj (κ := G.stepKernel π) (Nat.zero_le n), ← Measure.comp_assoc,
      ← Kernel.traj_map_frestrictLe (κ := G.stepKernel π) 0 n,
      ← Measure.map_comp _ _ (Preorder.measurable_frestrictLe n)]
  rfl

lemma trajMeasure_inter_prefix_eq [Countable State] (γ : PMF (G.S 0 × (Fin N → ℚ)))
    (π : G.Multipolicy) (n : ℕ) {E : Set G.Path} (hE : MeasurableSet E)
    (x : (m : Finset.Iic n) → G.StagePoint m.1) :
    G.trajMeasure γ π (E ∩ {ω | Preorder.frestrictLe n ω = x}) =
      G.trajMeasure γ π {ω | Preorder.frestrictLe n ω = x} *
        Kernel.traj (G.stepKernel π) n x E := by
  classical
  have hmpre : MeasurableSet {ω : G.Path | Preorder.frestrictLe n ω = x} :=
    (Preorder.measurable_frestrictLe n) (MeasurableSet.singleton x)
  conv_lhs => rw [G.trajMeasure_eq_bind_map_frestrictLe γ π n]
  rw [Measure.bind_apply (hE.inter hmpre) (Kernel.traj (G.stepKernel π) n).aemeasurable,
    lintegral_countable']
  have hterm : ∀ y : (m : Finset.Iic n) → G.StagePoint m.1,
      Kernel.traj (G.stepKernel π) n y (E ∩ {ω | Preorder.frestrictLe n ω = x}) *
        (G.trajMeasure γ π).map (Preorder.frestrictLe n) {y} =
      if y = x then G.trajMeasure γ π {ω | Preorder.frestrictLe n ω = x} *
        Kernel.traj (G.stepKernel π) n x E else 0 := by
    intro y; by_cases hy : y = x
    · subst hy
      have h1 : Kernel.traj (G.stepKernel π) n y {ω | Preorder.frestrictLe n ω = y} = 1 :=
        G.traj_frestrictLe_eq_one π n y
      rw [ite_eq_left rfl, measure_inter_eq_of_eq_one _ hmpre h1,
        Measure.map_apply (Preorder.measurable_frestrictLe n) (MeasurableSet.singleton y),
        mul_comm]
      rfl
    · have h0 : Kernel.traj (G.stepKernel π) n y {ω | Preorder.frestrictLe n ω = x} = 0 :=
        G.traj_frestrictLe_eq_zero π n hy
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h hy),
        measure_mono_null Set.inter_subset_right h0, zero_mul]
  simp_rw [hterm, tsum_ite_eq]

private lemma trajMeasure_prefix_and_next [Countable State] (γ : PMF (G.S 0 × (Fin N → ℚ)))
    (π : G.Multipolicy) (n : ℕ) (x : (m : Finset.Iic n) → G.StagePoint m.1)
    (S : Set (G.StagePoint (n + 1))) :
    G.trajMeasure γ π {ω | ω (n + 1) ∈ S ∧ Preorder.frestrictLe n ω = x} =
      G.trajMeasure γ π {ω | Preorder.frestrictLe n ω = x} * G.stepKernel π n x S := by
  classical
  have hcomp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (μ₀ := (G.initStagePMF γ π).toMeasure) (κ := G.stepKernel π) (a := n)
  change (G.trajMeasure γ π).map (Preorder.frestrictLe n) ⊗ₘ G.stepKernel π n =
    (G.trajMeasure γ π).map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1))) at hcomp
  have hpre : {ω : G.Path | ω (n + 1) ∈ S ∧ Preorder.frestrictLe n ω = x} =
      (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1))) ⁻¹' ({x} ×ˢ S) := by ext ω; simp [and_comm]
  have hm : MeasurableSet ({x} ×ˢ S) := (MeasurableSet.singleton x).prod .of_discrete
  rw [hpre, ← Measure.map_apply (by fun_prop) hm, ← hcomp, Measure.compProd_apply hm,
    lintegral_countable']
  have hterm : ∀ y : (m : Finset.Iic n) → G.StagePoint m.1,
      G.stepKernel π n y (Prod.mk y ⁻¹' ({x} ×ˢ S)) *
        (G.trajMeasure γ π).map (Preorder.frestrictLe n) {y} =
      if y = x then G.trajMeasure γ π {ω | Preorder.frestrictLe n ω = x} * G.stepKernel π n x S
      else 0 := by
    intro y; by_cases hy : y = x
    · subst hy; have hsub : Prod.mk y ⁻¹' ({y} ×ˢ S) = S := by ext q; simp
      rw [ite_eq_left rfl, hsub, Measure.map_apply (Preorder.measurable_frestrictLe n)
        (MeasurableSet.singleton y), mul_comm]; rfl
    · have hsub : Prod.mk y ⁻¹' ({x} ×ˢ S) = ∅ := by ext q; simp [hy]
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h hy), hsub, measure_empty, zero_mul]
  simp_rw [hterm, tsum_ite_eq]

lemma historyRV_eq_iUnion_prefix {n : ℕ} (h : G.History n) :
    {ω : G.Path | G.historyRV n ω = h} =
      ⋃ a : G.JointAction n h.curState, {ω | Preorder.frestrictLe n ω =
        G.historyActionToPrefix h a} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ← G.historyRV_eq_and_actionValRV_eq_iff h _ ω]
  refine ⟨fun hω ↦ ?_, fun ⟨_, hh, _⟩ ↦ hh⟩
  rw [← hω]; exact ⟨(ω n).action, rfl, funext fun k ↦ by simp⟩

lemma pairwise_disjoint_historyActionPrefix {n : ℕ} (h : G.History n) :
    Pairwise fun a b : G.JointAction n h.curState ↦
      Disjoint {ω : G.Path | Preorder.frestrictLe n ω = G.historyActionToPrefix h a}
        {ω : G.Path | Preorder.frestrictLe n ω = G.historyActionToPrefix h b} := by
  intro a b hab; rw [Set.disjoint_iff]; rintro ω ⟨h1, h2⟩
  have hlast := congrArg (fun x : (m : Finset.Iic n) → G.StagePoint m.1 ↦
    x ⟨n, Finset.mem_Iic.2 le_rfl⟩) (h1.symm.trans h2)
  simp only [historyActionToPrefix_apply_last, StagePoint.mk.injEq, heq_eq_eq, true_and] at hlast
  exact hab hlast

lemma trajMeasure_preimage_frestrictLe_zero [Countable State]
    (γ : PMF (G.S 0 × (Fin N → ℚ))) (π : G.Multipolicy)
    (x : (m : Finset.Iic 0) → G.StagePoint m.1) :
    G.trajMeasure γ π {ω | Preorder.frestrictLe 0 ω = x} =
      G.initStagePMF γ π (x ⟨0, Finset.mem_Iic.2 le_rfl⟩) := by
  have hmap : (G.trajMeasure γ π).map (Preorder.frestrictLe 0) =
      ((G.initStagePMF γ π).toMeasure).map (MeasurableEquiv.piUnique _).symm := by
    unfold trajMeasure Kernel.trajMeasure
    rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
  change (G.trajMeasure γ π) (Preorder.frestrictLe 0 ⁻¹' {x}) = _
  rw [← Measure.map_apply (Preorder.measurable_frestrictLe 0) (MeasurableSet.singleton x), hmap,
    Measure.map_apply (MeasurableEquiv.piUnique _).symm.measurable (MeasurableSet.singleton x)]
  have hpre : (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ G.StagePoint i.1)).symm ⁻¹' {x} =
      {x ⟨0, Finset.mem_Iic.2 le_rfl⟩} := by
    have hheq : ∀ (j₁ j₂ : Finset.Iic 0) (f : ∀ j : Finset.Iic 0, G.StagePoint j.1),
        j₁ = j₂ → HEq (f j₁) (f j₂) := fun j₁ j₂ f h ↦ by subst h; rfl
    have heval : ∀ p : G.StagePoint 0,
        (MeasurableEquiv.piUnique fun i : Finset.Iic 0 ↦ G.StagePoint i.1).symm p
          ⟨0, Finset.mem_Iic.2 le_rfl⟩ = p := fun p ↦ eq_of_heq
      ((hheq ⟨0, Finset.mem_Iic.2 le_rfl⟩ default _ (Subsingleton.elim _ _)).trans
        (heq_of_eq ((MeasurableEquiv.piUnique
          fun i : Finset.Iic 0 ↦ G.StagePoint i.1).apply_symm_apply p)))
    ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
    refine ⟨fun hp ↦ by simpa [heval p] using hp ⟨0, Finset.mem_Iic.2 le_rfl⟩, fun hp ⟨m, hm⟩ ↦ ?_⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.1 hm)
    simpa [heval p] using hp
  rw [hpre, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]

lemma trajMeasure_preimage_frestrictLe_succ [Countable State]
    (γ : PMF (G.S 0 × (Fin N → ℚ))) (π : G.Multipolicy) (n : ℕ)
    (x : (m : Finset.Iic (n + 1)) → G.StagePoint m.1) :
    G.trajMeasure γ π {ω | Preorder.frestrictLe (n + 1) ω = x} =
      G.trajMeasure γ π {ω | Preorder.frestrictLe n ω = Preorder.frestrictLe₂ n.le_succ x} *
        G.stepPMF π n (Preorder.frestrictLe₂ n.le_succ x) (x ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩) := by
  have hset : {ω : G.Path | Preorder.frestrictLe (n + 1) ω = x} =
      {ω | ω (n + 1) ∈ ({x ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩} : Set (G.StagePoint (n + 1))) ∧
        Preorder.frestrictLe n ω = Preorder.frestrictLe₂ n.le_succ x} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff]
    refine ⟨fun hx ↦ ⟨hx ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩, fun ⟨m, hm⟩ ↦ ?_⟩,
      fun ⟨h1, h2⟩ ⟨m, hm⟩ ↦ ?_⟩
    · simpa [Preorder.frestrictLe₂_apply] using
        hx ⟨m, Finset.mem_Iic.2 ((Finset.mem_Iic.1 hm).trans n.le_succ)⟩
    · rcases lt_or_eq_of_le (Finset.mem_Iic.1 hm) with hlt | rfl
      · exact h2 ⟨m, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 hlt)⟩
      · exact h1
  rw [hset, G.trajMeasure_prefix_and_next γ π n _ _]
  congr 1; exact Kernel.ofPMF_apply_singleton _ _ _

private lemma pmf_apply_history_congr {k : Fin N} {n : ℕ} {h₁ h₂ : G.History n} (hh : h₁ = h₂)
    (hs : h₁.curState = h₂.curState) (p : G.Policy k) (x : G.avail n k h₁.curState) :
    p n h₁ x = p n h₂ (hs ▸ x) := by subst hh; rfl

lemma trajMeasure_historyRV_zero [Countable State] (γ : PMF (G.S 0 × (Fin N → ℚ)))
    (π : G.Multipolicy) (h : G.History 0) :
    G.trajMeasure γ π {ω | G.historyRV 0 ω = h} = γ (h.curState, h.curGoal) := by
  rw [G.historyRV_eq_iUnion_prefix h, measure_iUnion (G.pairwise_disjoint_historyActionPrefix h)
    fun _ ↦ (Preorder.measurable_frestrictLe 0) (MeasurableSet.singleton _)]
  have hterm : ∀ a : G.JointAction 0 h.curState,
      G.trajMeasure γ π {ω | Preorder.frestrictLe 0 ω = G.historyActionToPrefix h a} =
        γ (h.curState, h.curGoal) * ∏ k : Fin N, π k 0 h (a k) := by
    intro a; rw [G.trajMeasure_preimage_frestrictLe_zero γ π, historyActionToPrefix_apply_last,
      G.initStagePMF_apply]
    have hzero : History.zero G h.curState h.curGoal = h := by
      apply History.ext <;> [exact Subsingleton.elim _ _; rfl; rfl]
    dsimp only; congr 1
    exact Finset.prod_congr rfl fun k _ ↦ G.pmf_apply_history_congr hzero rfl (π k) (a k)
  simp_rw [hterm, tsum_fintype, ← Finset.mul_sum, G.sum_prodPMF_eq_one, mul_one]

private lemma frestrictLe₂_historyActionToPrefix_self {n : ℕ} (h : G.History (n + 1))
    (a : G.JointAction (n + 1) h.curState) :
    Preorder.frestrictLe₂ n.le_succ (G.historyActionToPrefix h a) =
      G.historyActionToPrefix h.init h.lastAction := by
  funext ⟨m, hm⟩; rw [Preorder.frestrictLe₂_apply]
  by_cases hlt : m < n
  · simp [historyActionToPrefix, hlt, Nat.lt_succ_of_lt hlt]
  · obtain rfl : n = m := (le_antisymm (Finset.mem_Iic.1 hm) (not_lt.1 hlt)).symm
    simp only [historyActionToPrefix, Nat.lt_succ_self n, ↓reduceDIte, lt_irrefl,
      castStagePoint_rfl]
    have hheq : ∀ j₁ j₂ : Fin (n + 1), j₁ = j₂ → HEq (h.past j₁) (h.past j₂) :=
      fun j₁ j₂ h ↦ by subst h; rfl
    exact eq_of_heq (hheq _ (Fin.last n) (Fin.ext rfl))

private lemma stepPMF_historyActionToPrefix (π : G.Multipolicy) {n : ℕ}
    (h : G.History (n + 1)) (a : G.JointAction (n + 1) h.curState) :
    G.stepPMF π n (G.historyActionToPrefix h.init h.lastAction) ⟨h.curState, h.curGoal, a⟩ =
      if h.curGoal = h.init.curGoal - G.rewardVec n h.init.curState h.lastAction
      then G.trans n h.init.curState h.lastAction h.curState * ∏ k : Fin N, π k (n + 1) h (a k)
      else 0 := by
  have hsnoc : (G.prefixToHistory n (G.historyActionToPrefix h.init h.lastAction)).snoc
      ((G.historyActionToPrefix h.init h.lastAction ⟨n, Finset.mem_Iic.2 le_rfl⟩).action)
      h.curState h.curGoal = h := by
    apply History.ext
    · funext m; refine Fin.lastCases ?_ (fun j ↦ ?_) m
      · simp only [Fin.snoc_last, prefixToHistory]
        rw [G.historyActionToPrefix_apply_last]
      · simp [Fin.snoc_castSucc, prefixToHistory, historyActionToPrefix]
    · rfl
    · rfl
  rw [G.stepPMF_apply]
  have hprod : (∏ k : Fin N, π k (n + 1)
      ((G.prefixToHistory n (G.historyActionToPrefix h.init h.lastAction)).snoc
        (G.historyActionToPrefix h.init h.lastAction ⟨n, Finset.mem_Iic.2 le_rfl⟩).action
        h.curState h.curGoal) (a k)) = ∏ k : Fin N, π k (n + 1) h (a k) :=
    Finset.prod_congr rfl fun k _ ↦ G.pmf_apply_history_congr hsnoc rfl (π k) (a k)
  change (if h.curGoal = (G.historyActionToPrefix h.init h.lastAction ⟨n, _⟩).goal -
      G.rewardVec n (G.historyActionToPrefix h.init h.lastAction ⟨n, _⟩).state
        (G.historyActionToPrefix h.init h.lastAction ⟨n, _⟩).action
    then G.trans n (G.historyActionToPrefix h.init h.lastAction ⟨n, _⟩).state
        (G.historyActionToPrefix h.init h.lastAction ⟨n, _⟩).action h.curState *
      ∏ k : Fin N, π k (n + 1)
        ((G.prefixToHistory n (G.historyActionToPrefix h.init h.lastAction)).snoc
          (G.historyActionToPrefix h.init h.lastAction ⟨n, _⟩).action
          h.curState h.curGoal) (a k)
    else 0) = _
  rw [hprod, G.historyActionToPrefix_apply_last]

lemma trajMeasure_historyRV_succ [Countable State] (γ : PMF (G.S 0 × (Fin N → ℚ)))
    (π : G.Multipolicy) (n : ℕ) (h : G.History (n + 1)) :
    G.trajMeasure γ π {ω | G.historyRV (n + 1) ω = h} =
      G.trajMeasure γ π {ω | Preorder.frestrictLe n ω =
        G.historyActionToPrefix h.init h.lastAction} *
      (if h.curGoal = h.init.curGoal - G.rewardVec n h.init.curState h.lastAction
       then G.trans n h.init.curState h.lastAction h.curState else 0) := by
  classical
  rw [G.historyRV_eq_iUnion_prefix h, measure_iUnion (G.pairwise_disjoint_historyActionPrefix h)
    fun _ ↦ (Preorder.measurable_frestrictLe (n + 1)) (MeasurableSet.singleton _)]
  have hterm : ∀ a : G.JointAction (n + 1) h.curState,
      G.trajMeasure γ π {ω | Preorder.frestrictLe (n + 1) ω = G.historyActionToPrefix h a} =
        G.trajMeasure γ π {ω | Preorder.frestrictLe n ω =
          G.historyActionToPrefix h.init h.lastAction} *
        (if h.curGoal = h.init.curGoal - G.rewardVec n h.init.curState h.lastAction
         then G.trans n h.init.curState h.lastAction h.curState * ∏ k : Fin N, π k (n + 1) h (a k)
         else 0) := by
    intro a; rw [G.trajMeasure_preimage_frestrictLe_succ γ π n,
      G.frestrictLe₂_historyActionToPrefix_self h a, G.historyActionToPrefix_apply_last,
      G.stepPMF_historyActionToPrefix π h a]
  simp_rw [hterm, tsum_fintype, ← Finset.mul_sum]; congr 1
  split_ifs
  · rw [← Finset.mul_sum, G.sum_prodPMF_eq_one, mul_one]
  · simp [Finset.sum_const_zero]

lemma trajMeasure_historyRV_and_action_eq [Countable State]
    (γ : PMF (G.S 0 × (Fin N → ℚ))) (π : G.Multipolicy) (n : ℕ) (h : G.History n)
    (a : G.JointAction n h.curState) :
    G.trajMeasure γ π {ω | Preorder.frestrictLe n ω = G.historyActionToPrefix h a} =
      G.trajMeasure γ π {ω | G.historyRV n ω = h} * ∏ k : Fin N, π k n h (a k) := by
  classical
  cases n with
  | zero =>
    have hzero : History.zero G h.curState h.curGoal = h := by
      apply History.ext <;> [exact Subsingleton.elim _ _; rfl; rfl]
    rw [G.trajMeasure_preimage_frestrictLe_zero γ π, historyActionToPrefix_apply_last,
      G.initStagePMF_apply]
    dsimp only; rw [G.trajMeasure_historyRV_zero]; congr 1
    exact Finset.prod_congr rfl fun k _ ↦ G.pmf_apply_history_congr hzero rfl (π k) (a k)
  | succ m =>
    rw [G.trajMeasure_preimage_frestrictLe_succ γ π m,
      G.frestrictLe₂_historyActionToPrefix_self h a, G.historyActionToPrefix_apply_last,
      G.stepPMF_historyActionToPrefix π h a, G.trajMeasure_historyRV_succ]
    split_ifs <;> simp [mul_assoc]

/-- Conditional joint action distribution `P_γ^π(Y_n = a_n | H_n = h_n)`. -/
theorem condProb_actionValRV_eq [Countable State] (γ : PMF (G.S 0 × (Fin N → ℚ)))
    (π : G.Multipolicy) (n : ℕ) (h : G.History n) (a : G.JointAction n h.curState)
    (hpos : 0 < G.historyProb γ π n h) :
    condProb (G.trajMeasure γ π)
        {ω | G.actionValRV n ω = fun k ↦ (a k).1} {ω | G.historyRV n ω = h} =
      ∏ k : Fin N, (π k n h (a k)).toReal := by
  have hinter : {ω | G.actionValRV n ω = fun k ↦ (a k).1} ∩ {ω | G.historyRV n ω = h} =
      {ω | Preorder.frestrictLe n ω = G.historyActionToPrefix h a} := by
    ext ω; rw [Set.mem_inter_iff, and_comm]; exact G.historyRV_eq_and_actionValRV_eq_iff h a ω
  rw [historyProb, Measure.real] at hpos
  rw [condProb, hinter, Measure.real, Measure.real, G.trajMeasure_historyRV_and_action_eq γ π n h a,
    ENNReal.toReal_mul, ENNReal.toReal_prod, mul_div_cancel_left₀ _ hpos.ne']

/-- Conditional remaining-goal distribution `P_γ^π(Λ_{n+1}^k ∈ C | H_n = h_n, Y_n = a_n)`. -/
theorem condProb_playerGoalRV_succ_mem [Countable State] (γ : PMF (G.S 0 × (Fin N → ℚ)))
    (π : G.Multipolicy) (n : ℕ) (h : G.History n) (a : G.JointAction n h.curState)
    (k : Fin N) (C : Set ℚ)
    (hpos : 0 < (G.trajMeasure γ π).real
      {ω | G.historyRV n ω = h ∧ G.actionValRV n ω = fun l ↦ (a l).1}) :
    condProb (G.trajMeasure γ π) {ω | G.playerGoalRV k (n + 1) ω ∈ C}
        {ω | G.historyRV n ω = h ∧ G.actionValRV n ω = fun l ↦ (a l).1} =
      C.indicator (fun _ ↦ (1 : ℝ)) (h.curGoal k - G.reward n k h.curState a) := by
  classical
  have hcond : {ω | G.historyRV n ω = h ∧ G.actionValRV n ω = fun l ↦ (a l).1} =
      {ω | Preorder.frestrictLe n ω = G.historyActionToPrefix h a} := by
    ext ω; exact G.historyRV_eq_and_actionValRV_eq_iff h a ω
  rw [hcond] at hpos
  let x := G.historyActionToPrefix h a; let S : Set (G.StagePoint (n + 1)) := {q | q.goal k ∈ C}
  have hinter : {ω | G.playerGoalRV k (n + 1) ω ∈ C} ∩ {ω | Preorder.frestrictLe n ω = x} =
      {ω | ω (n + 1) ∈ S ∧ Preorder.frestrictLe n ω = x} := rfl
  have hstep : G.stepKernel π n x S =
      C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (h.curGoal k - G.reward n k h.curState a) := by
    rw [stepKernel, Kernel.ofPMF_apply]
    have hpreS : S = StagePoint.goal ⁻¹' {g | g k ∈ C} := rfl
    rw [hpreS, ← Measure.map_apply Measurable.of_discrete .of_discrete,
      PMF.toMeasure_map _ _ Measurable.of_discrete, G.stepPMF_map_goal, PMF.toMeasure_pure,
      Measure.dirac_apply' _ .of_discrete]
    have hxn : x ⟨n, Finset.mem_Iic.2 le_rfl⟩ = ⟨h.curState, h.curGoal, a⟩ :=
      G.historyActionToPrefix_apply_last h a
    have hpt : (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).goal -
        G.rewardVec n (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).state
          (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).action =
        h.curGoal - G.rewardVec n h.curState a := by rw [hxn]
    rw [hpt]; by_cases hC : h.curGoal k - G.reward n k h.curState a ∈ C
    · have hC' : h.curGoal - G.rewardVec n h.curState a ∈ {g : Fin N → ℚ | g k ∈ C} := hC
      simp [Set.indicator_of_mem hC, Set.indicator_of_mem hC']
    · have hC' : h.curGoal - G.rewardVec n h.curState a ∉ {g : Fin N → ℚ | g k ∈ C} := hC
      simp [Set.indicator_of_notMem hC, Set.indicator_of_notMem hC']
  rw [condProb, hcond, hinter, Measure.real, Measure.real,
    G.trajMeasure_prefix_and_next γ π n x S, hstep]
  dsimp only [x]; rw [Measure.real] at hpos
  by_cases hC : h.curGoal k - G.reward n k h.curState a ∈ C
  · simp [Set.indicator_of_mem hC, div_self hpos.ne']
  · simp [Set.indicator_of_notMem hC]

/-- Conditional next-state law `P_γ^π(X_{n+1} = j | H_n = h_n, Y_n = a_n)`. -/
theorem condProb_stateRV_succ_eq [Countable State] (γ : PMF (G.S 0 × (Fin N → ℚ)))
    (π : G.Multipolicy) (n : ℕ) (h : G.History n) (a : G.JointAction n h.curState)
    (j : G.S (n + 1))
    (hpos : 0 < (G.trajMeasure γ π).real
      {ω | G.historyRV n ω = h ∧ G.actionValRV n ω = fun l ↦ (a l).1}) :
    condProb (G.trajMeasure γ π) {ω | G.stateRV (n + 1) ω = j}
        {ω | G.historyRV n ω = h ∧ G.actionValRV n ω = fun l ↦ (a l).1} =
      (G.trans n h.curState a j).toReal := by
  have hcond : {ω | G.historyRV n ω = h ∧ G.actionValRV n ω = fun l ↦ (a l).1} =
      {ω | Preorder.frestrictLe n ω = G.historyActionToPrefix h a} := by
    ext ω; exact G.historyRV_eq_and_actionValRV_eq_iff h a ω
  rw [hcond] at hpos
  let x := G.historyActionToPrefix h a; let S : Set (G.StagePoint (n + 1)) := {q | q.state = j}
  have hinter : {ω | G.stateRV (n + 1) ω = j} ∩ {ω | Preorder.frestrictLe n ω = x} =
      {ω | ω (n + 1) ∈ S ∧ Preorder.frestrictLe n ω = x} := rfl
  have hstep : G.stepKernel π n x S = G.trans n h.curState a j := by
    let _ : MeasurableSpace (G.S (n + 1)) := ⊤; rw [stepKernel, Kernel.ofPMF_apply]
    have hpreS : S = StagePoint.state ⁻¹' {j} := rfl
    rw [hpreS, ← Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton j),
      PMF.toMeasure_map _ _ Measurable.of_discrete, G.stepPMF_map_state,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton j)]
    dsimp only [x]; rw [G.historyActionToPrefix_apply_last]
  rw [condProb, hcond, hinter, Measure.real, Measure.real,
    G.trajMeasure_prefix_and_next γ π n x S, hstep, ENNReal.toReal_mul]
  rw [Measure.real] at hpos; exact mul_div_cancel_left₀ _ hpos.ne'

end Process

end NonstationaryMarkovGame

end Papers.arxiv_2505_10126
