module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongnuan Tian, Rob Shone, "Stochastic
   dynamic job scheduling with interruptible setup and processing times: An approach based on
   queueing control", arXiv:2509.06578, https://arxiv.org/abs/2509.06578. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06578.Policies

/-!
# Non-Stationarity of Alternating Polling on $S$ and Augmented Polling MDP $\tilde{S}$

Figure 2 counterexample showing that alternating exhaustive polling cannot be represented as a
stationary policy on $S$, together with the augmented MDP state space $\tilde{S}$, uniformized
transitions, and cyclic exhaustive polling policy $\theta^{[P]}$ (`arXiv:2509.06578`).

## Main declarations

* `Papers.arxiv_2509_06578.fig2Network`,
  `Papers.arxiv_2509_06578.fig2_no_stationary_alternating_polling`: concrete 3-node network of
  Figure 2 and impossibility of deterministic stationary alternating exhaustive polling on $S$.
* `Papers.arxiv_2509_06578.AugmentedState`: augmented state $(v, w, \mathbf{x}) \in \tilde{S}$.
* `Papers.arxiv_2509_06578.SchedulingNetwork.augStepProb`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.augStepPMF`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.augStepExpect`: uniformized transitions on
  $\tilde{S}$ and exact marginalization onto `State P`.
* `Papers.arxiv_2509_06578.SchedulingNetwork.nextDemandPoint`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.pollingAction`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.pollingInvariant`: cyclic demand-point order,
  exhaustive polling policy $\theta^{[P]}$, and invariant set $\mathcal{I} \subseteq \tilde{S}$.

## Source correspondence

* Section 2, Figure `\label{fig2}` (lines 228–242) of
  `Tian_Shone_2025.tex`.
* Appendix A, Equation `\label{modified_state_space}` (lines 1102–1111).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_06578

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

section Figure2Counterexample

/-- Three-node path graph $0\text{--}2\text{--}1$ of Figure 2, with demand points $\{0, 1\}$
separated by a single intermediate stage $2$. -/
def fig2Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

private lemma fig2Graph_reachable_two (u : Fin 3) : fig2Graph.Reachable u 2 := by
  fin_cases u
  · exact Adj.reachable (by simp [fig2Graph])
  · exact Adj.reachable (by simp [fig2Graph])
  · exact Reachable.refl 2

/-- Connectedness of the Figure 2 path graph $0\text{--}2\text{--}1$. -/
lemma fig2Graph_connected : fig2Graph.Connected where
  preconnected u v := (fig2Graph_reachable_two u).trans (fig2Graph_reachable_two v).symm

/-- Concrete 3-node scheduling network of Figure 2 with demand points $D = \{0, 1\}$, intermediate
stage $N = \{2\}$, $\lambda_i = 1/4$, $\mu_i = 1$, $c_i = 1$, $\tau = 1$, and $\rho = 1/2 < 1$. -/
noncomputable def fig2Network : SchedulingNetwork (Fin 3) where
  graph := fig2Graph
  connected := fig2Graph_connected
  demandPoints := {0, 1}
  demandPoints_nonempty := ⟨0, by simp⟩
  arrivalRate _ := 1 / 4
  serviceRate _ := 1
  holdingCost _ := 1
  switchRate := 1
  arrivalRate_pos _ _ := by norm_num
  serviceRate_pos _ _ := by norm_num
  holdingCost_pos _ _ := by norm_num
  switchRate_pos := by norm_num

lemma fig2Network_intermediateStages : fig2Network.intermediateStages = {2} := by
  ext v
  simp only [SchedulingNetwork.mem_intermediateStages_iff, fig2Network, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases v <;> decide

lemma fig2Network_trafficIntensity_lt_one : fig2Network.trafficIntensity < 1 := by
  rw [SchedulingNetwork.trafficIntensity_def]
  have hsum : ∑ i : fig2Network.DemandPoint, fig2Network.lam i / fig2Network.mu i =
      ∑ _i : fig2Network.DemandPoint, (1 / 4 : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [SchedulingNetwork.lam_def, SchedulingNetwork.mu_def]; simp [fig2Network]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_coe]
  have hcard : fig2Network.demandPoints.card = 2 := by decide
  rw [hcard]; norm_num

/-- Empty-queue state at node `v` in `fig2Network`. -/
def fig2EmptyState (v : Fin 3) : State fig2Network := ⟨v, 0⟩

/-- In Figure 2, no deterministic stationary policy $\theta$ on $S$ can simultaneously choose
action $1$ at $(2, \mathbf{0})$ (required to continue $0 \to 2 \to 1$ after emptying node $0$) and
choose action $0$ at $(2, \mathbf{0})$ (required to continue $1 \to 2 \to 0$ after emptying node
$1$). -/
theorem fig2_no_stationary_alternating_polling :
    ¬ ∃ θ : StationaryPolicy fig2Network, θ ⟨2, 0⟩ = 1 ∧ θ ⟨2, 0⟩ = 0 := by
  rintro ⟨θ, h1, h0⟩
  exact absurd (h1.symm.trans h0) (by decide)

private lemma fig2_act_eq_of_stepProb_pos {θ : StationaryPolicy fig2Network} {v : Fin 3}
    (hv : v ≠ 2) (hpos : 0 < fig2Network.stepProb (fig2EmptyState 2) (θ (fig2EmptyState 2))
      (fig2EmptyState v)) : θ (fig2EmptyState 2) = v := by
  by_contra hne
  have hnmem : fig2EmptyState v ∉
      fig2Network.stepSupport (fig2EmptyState 2) (θ (fig2EmptyState 2)) := by
    rw [SchedulingNetwork.mem_stepSupport_iff]
    rintro (h | h | ⟨i, h⟩ | ⟨i, h⟩)
    · exact hv (congr_arg State.loc h)
    · exact hne (by simpa [fig2EmptyState] using (congr_arg State.loc h).symm)
    · exact hv (by simpa [fig2EmptyState] using (congr_arg State.loc h).symm)
    · exact hv (by simpa [fig2EmptyState] using (congr_arg State.loc h).symm)
  rw [fig2Network.stepProb_eq_zero_of_notMem_stepSupport hnmem] at hpos
  exact lt_irrefl 0 hpos

/-- Stronger transition-level form of Figure 2 non-stationarity: no deterministic stationary policy
$\theta$ on $S$ can assign positive one-step transition probability to both $(2, \mathbf{0}) \to
(1, \mathbf{0})$ and $(2, \mathbf{0}) \to (0, \mathbf{0})$. -/
theorem fig2_no_stationary_alternating_cycle :
    ¬ ∃ θ : StationaryPolicy fig2Network,
      0 < fig2Network.stepProb (fig2EmptyState 2) (θ (fig2EmptyState 2)) (fig2EmptyState 1) ∧
      0 < fig2Network.stepProb (fig2EmptyState 2) (θ (fig2EmptyState 2)) (fig2EmptyState 0) := by
  rintro ⟨θ, h21, h20⟩
  exact fig2_no_stationary_alternating_polling
    ⟨θ, fig2_act_eq_of_stepProb_pos (by decide) h21, fig2_act_eq_of_stepProb_pos (by decide) h20⟩

end Figure2Counterexample

/-- State $\tilde{\mathbf{x}} = (v, w, (x_i)_{i \in D}) \in \tilde{S}$ of the augmented MDP $\Psi$,
recording the server's location `loc`, the most recent demand point `lastEmpty` completed in the
cyclic polling order, and the queue lengths `queue` at demand points. -/
@[ext]
structure AugmentedState {V : Type*} [Fintype V] (P : SchedulingNetwork V) where
  /-- Current node $v \in V$ occupied by the server. -/
  loc : V
  /-- Most recent demand point $w \in D$ witnessed empty in the polling cycle. -/
  lastEmpty : P.DemandPoint
  /-- Queue length $x_i \in \mathbb{N}$ at demand point $i \in D$. -/
  queue : P.DemandPoint → ℕ

section AugmentedMDP

variable {V : Type*} [Fintype V]

/-- Projection $(v, w, \mathbf{x}) \mapsto (v, \mathbf{x})$ from $\tilde{S}$ onto $S$. -/
@[expose]
def AugmentedState.toState {P : SchedulingNetwork V} (s : AugmentedState P) : State P :=
  ⟨s.loc, s.queue⟩

@[simp] lemma AugmentedState.toState_loc {P : SchedulingNetwork V} (s : AugmentedState P) :
    s.toState.loc = s.loc := by rfl
@[simp] lemma AugmentedState.toState_queue {P : SchedulingNetwork V} (s : AugmentedState P) :
    s.toState.queue = s.queue := by rfl

/-- Equivalence between `AugmentedState P` and `V × P.DemandPoint × (P.DemandPoint → ℕ)`. -/
def AugmentedState.equivProd (P : SchedulingNetwork V) :
    AugmentedState P ≃ V × P.DemandPoint × (P.DemandPoint → ℕ) where
  toFun s := (s.loc, s.lastEmpty, s.queue)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

/-- Countability of the augmented state space $\tilde{S}$. -/
instance instCountableAugmentedState (P : SchedulingNetwork V) :
    Countable (AugmentedState P) := by
  have _ : Finite V := Finite.of_fintype V
  have _ : Finite P.DemandPoint := Finite.of_fintype P.DemandPoint
  exact (AugmentedState.equivProd P).injective.countable

/-- Decidable equality on `AugmentedState P` when `V` has decidable equality. -/
instance instDecidableEqAugmentedState [DecidableEq V] (P : SchedulingNetwork V) :
    DecidableEq (AugmentedState P) :=
  fun s t ↦ decidable_of_iff ((AugmentedState.equivProd P) s = (AugmentedState.equivProd P) t)
    (AugmentedState.equivProd P).injective.eq_iff

/-- Canonical discrete measurable space on `AugmentedState P`. -/
instance instMeasurableSpaceAugmentedState (P : SchedulingNetwork V) :
    MeasurableSpace (AugmentedState P) := ⊤

/-- Discrete measurable space instance on `AugmentedState P`. -/
instance instDiscreteMeasurableSpaceAugmentedState (P : SchedulingNetwork V) :
    DiscreteMeasurableSpace (AugmentedState P) := ⟨fun _ ↦ trivial⟩

/-- Inhabitation of `AugmentedState P`. -/
instance instNonemptyAugmentedState (P : SchedulingNetwork V) : Nonempty (AugmentedState P) :=
  let ⟨i⟩ := instNonemptyDemandPoint P
  ⟨⟨i.1, i, 0⟩⟩

/-- Order isomorphism between `Fin P.numDemandPoints` and `P.DemandPoint` induced by a priority
linear order on `V`. -/
noncomputable def SchedulingNetwork.demandOrderIso [LinearOrder V] (P : SchedulingNetwork V) :
    Fin P.numDemandPoints ≃o P.DemandPoint :=
  Fintype.orderIsoFinOfCardEq P.DemandPoint
    ((Fintype.card_coe P.demandPoints).trans P.numDemandPoints_def.symm)

/-- First demand point $i_0 \in D$ in the priority linear order on `V`. -/
noncomputable def SchedulingNetwork.firstDemandPoint [LinearOrder V]
    (P : SchedulingNetwork V) : P.DemandPoint :=
  P.demandOrderIso ⟨0, P.numDemandPoints_pos⟩

lemma SchedulingNetwork.firstDemandPoint_def [LinearOrder V] (P : SchedulingNetwork V) :
    P.firstDemandPoint = P.demandOrderIso ⟨0, P.numDemandPoints_pos⟩ := by rfl

/-- Next demand point after `w` in the repeating cyclic order $(1, 2, \dots, d, 1, \dots)$. -/
noncomputable def SchedulingNetwork.nextDemandPoint [LinearOrder V]
    (P : SchedulingNetwork V) (w : P.DemandPoint) : P.DemandPoint :=
  P.demandOrderIso ⟨((P.demandOrderIso.symm w).1 + 1) % P.numDemandPoints,
    Nat.mod_lt _ P.numDemandPoints_pos⟩

lemma SchedulingNetwork.nextDemandPoint_def [LinearOrder V]
    (P : SchedulingNetwork V) (w : P.DemandPoint) :
    P.nextDemandPoint w = P.demandOrderIso ⟨((P.demandOrderIso.symm w).1 + 1) % P.numDemandPoints,
      Nat.mod_lt _ P.numDemandPoints_pos⟩ := by rfl

lemma SchedulingNetwork.nextDemandPoint_eq_self_iff [LinearOrder V]
    (P : SchedulingNetwork V) (w : P.DemandPoint) :
    P.nextDemandPoint w = w ↔ P.numDemandPoints = 1 := by
  unfold SchedulingNetwork.nextDemandPoint
  have hlt : (P.demandOrderIso.symm w).1 < P.numDemandPoints := (P.demandOrderIso.symm w).2
  constructor
  · intro h
    have hidx := congr_arg (fun z ↦ (P.demandOrderIso.symm z).1) h
    simp only [OrderIso.symm_apply_apply] at hidx
    by_cases hwrap : (P.demandOrderIso.symm w).1 + 1 < P.numDemandPoints
    · rw [Nat.mod_eq_of_lt hwrap] at hidx; omega
    · have heq : (P.demandOrderIso.symm w).1 + 1 = P.numDemandPoints := by omega
      rw [heq, Nat.mod_self] at hidx; omega
  · intro hd
    apply P.demandOrderIso.symm.injective; ext
    simp only [OrderIso.symm_apply_apply, hd, Nat.mod_one]; omega

/-- Reference empty augmented state $\mathbf{z} = (1, 1, \mathbf{0}) \in \tilde{S}$. -/
noncomputable def SchedulingNetwork.refAugState [LinearOrder V]
    (P : SchedulingNetwork V) : AugmentedState P :=
  ⟨(P.firstDemandPoint).1, P.firstDemandPoint, 0⟩

@[simp] lemma SchedulingNetwork.refAugState_loc [LinearOrder V] (P : SchedulingNetwork V) :
    P.refAugState.loc = (P.firstDemandPoint).1 := by rfl
@[simp] lemma SchedulingNetwork.refAugState_lastEmpty [LinearOrder V] (P : SchedulingNetwork V) :
    P.refAugState.lastEmpty = P.firstDemandPoint := by rfl
@[simp] lemma SchedulingNetwork.refAugState_queue [LinearOrder V] (P : SchedulingNetwork V) :
    P.refAugState.queue = 0 := by rfl

@[simp] lemma SchedulingNetwork.holdingCostFn_refAugState [LinearOrder V]
    (P : SchedulingNetwork V) : P.holdingCostFn P.refAugState.toState = 0 := by
  rw [P.holdingCostFn_def]; simp [AugmentedState.toState]

/-- Augmented state obtained by an arrival at demand point `i`. -/
noncomputable def AugmentedState.incrQueue (P : SchedulingNetwork V) (s : AugmentedState P)
    (i : P.DemandPoint) : AugmentedState P :=
  ⟨s.loc, s.lastEmpty, (s.toState.incrQueue P i).queue⟩

@[simp] lemma AugmentedState.incrQueue_loc (P : SchedulingNetwork V) (s : AugmentedState P)
    (i : P.DemandPoint) : (s.incrQueue P i).loc = s.loc := by rfl
@[simp] lemma AugmentedState.incrQueue_lastEmpty (P : SchedulingNetwork V) (s : AugmentedState P)
    (i : P.DemandPoint) : (s.incrQueue P i).lastEmpty = s.lastEmpty := by rfl
@[simp] lemma AugmentedState.incrQueue_queue (P : SchedulingNetwork V) (s : AugmentedState P)
    (i : P.DemandPoint) : (s.incrQueue P i).queue = (s.toState.incrQueue P i).queue := by rfl
@[simp] lemma AugmentedState.incrQueue_toState (P : SchedulingNetwork V) (s : AugmentedState P)
    (i : P.DemandPoint) : (s.incrQueue P i).toState = s.toState.incrQueue P i := by ext <;> simp

/-- Augmented state obtained by a service completion at demand point `i`, advancing `lastEmpty` to
`i` when `i` is the active cyclic target and its last job completes ($x_i = 1$). -/
noncomputable def AugmentedState.serviceNext [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (i : P.DemandPoint) : AugmentedState P :=
  ⟨s.loc, if i = P.nextDemandPoint s.lastEmpty ∧ s.queue i = 1 then i else s.lastEmpty,
    (s.toState.decrQueue P i).queue⟩

@[simp] lemma AugmentedState.serviceNext_loc [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (i : P.DemandPoint) : (s.serviceNext P i).loc = s.loc := by rfl
@[simp] lemma AugmentedState.serviceNext_queue [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (i : P.DemandPoint) :
    (s.serviceNext P i).queue = (s.toState.decrQueue P i).queue := by rfl
@[simp] lemma AugmentedState.serviceNext_toState [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (i : P.DemandPoint) :
    (s.serviceNext P i).toState = s.toState.decrQueue P i := by ext <;> simp

lemma AugmentedState.serviceNext_lastEmpty_of_eq [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) {i : P.DemandPoint} (hi : i = P.nextDemandPoint s.lastEmpty)
    (hq1 : s.queue i = 1) : (s.serviceNext P i).lastEmpty = i := by
  subst hi; simp [AugmentedState.serviceNext, hq1]

lemma AugmentedState.serviceNext_lastEmpty_of_not [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) {i : P.DemandPoint}
    (h : ¬ (i = P.nextDemandPoint s.lastEmpty ∧ s.queue i = 1)) :
    (s.serviceNext P i).lastEmpty = s.lastEmpty := by simp [AugmentedState.serviceNext, h]

/-- Augmented state obtained by switching to adjacent node `a`, advancing `lastEmpty` to the active
cyclic target when arriving at that target with zero jobs present. -/
noncomputable def AugmentedState.switchNext [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) : AugmentedState P :=
  let target := P.nextDemandPoint s.lastEmpty
  ⟨a, if a = target.1 ∧ s.queue target = 0 then target else s.lastEmpty, s.queue⟩

@[simp] lemma AugmentedState.switchNext_loc [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) : (s.switchNext P a).loc = a := by rfl
@[simp] lemma AugmentedState.switchNext_queue [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) : (s.switchNext P a).queue = s.queue := by rfl
@[simp] lemma AugmentedState.switchNext_toState [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) :
    (s.switchNext P a).toState = s.toState.moveTo P a := by ext <;> simp

lemma AugmentedState.switchNext_lastEmpty_of_target_zero [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) {a : V}
    (h : a = (P.nextDemandPoint s.lastEmpty).1 ∧ s.queue (P.nextDemandPoint s.lastEmpty) = 0) :
    (s.switchNext P a).lastEmpty = P.nextDemandPoint s.lastEmpty := by
  simp [AugmentedState.switchNext, h]

lemma AugmentedState.switchNext_lastEmpty_of_not [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) {a : V}
    (h : ¬ (a = (P.nextDemandPoint s.lastEmpty).1 ∧ s.queue (P.nextDemandPoint s.lastEmpty) = 0)) :
    (s.switchNext P a).lastEmpty = s.lastEmpty := by simp [AugmentedState.switchNext, h]

/-- Off-diagonal transition rate on the augmented state space $\tilde{S}$. -/
noncomputable def SchedulingNetwork.augOffDiagRate [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) (t : AugmentedState P) : ℝ := by
  classical
  exact
    (∑ i : P.DemandPoint, if t = s.incrQueue P i then P.lam i else 0) +
    (if hD : s.loc ∈ P.demandPoints then
      if a = s.loc ∧ 0 < s.queue ⟨s.loc, hD⟩ ∧ t = s.serviceNext P ⟨s.loc, hD⟩ then
        P.mu ⟨s.loc, hD⟩ else 0 else 0) +
    (if P.graph.Adj s.loc a ∧ t = s.switchNext P a then P.switchRate else 0)

lemma SchedulingNetwork.augOffDiagRate_self [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) : P.augOffDiagRate s a s = 0 := by
  classical
  have harr : ∀ i : P.DemandPoint, s ≠ s.incrQueue P i := fun i heq ↦ by
    have hq := congr_fun (congr_arg State.queue (congr_arg AugmentedState.toState heq)) i
    simp at hq
  have hserv : ∀ hD : s.loc ∈ P.demandPoints,
      ¬ (a = s.loc ∧ 0 < s.queue ⟨s.loc, hD⟩ ∧ s = s.serviceNext P ⟨s.loc, hD⟩) := by
    rintro hD ⟨_, hpos, heq⟩
    have hq := congr_fun (congr_arg State.queue (congr_arg AugmentedState.toState heq)) ⟨s.loc, hD⟩
    simp only [AugmentedState.serviceNext_toState, State.decrQueue_queue_same,
      AugmentedState.toState_queue] at hq
    omega
  have hsw : ¬ (P.graph.Adj s.loc a ∧ s = s.switchNext P a) := by
    rintro ⟨hadj, heq⟩
    exact P.graph.loopless.irrefl s.loc ((congr_arg AugmentedState.loc heq) ▸ hadj)
  unfold SchedulingNetwork.augOffDiagRate
  simp [harr, hserv, hsw]

lemma SchedulingNetwork.augOffDiagRate_nonneg [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) (t : AugmentedState P) : 0 ≤ P.augOffDiagRate s a t := by
  classical
  unfold SchedulingNetwork.augOffDiagRate
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> linarith [P.lam_pos i]
  · by_cases hD : s.loc ∈ P.demandPoints
    · rw [dite_eq_left hD]; split_ifs; exacts [(P.mu_pos _).le, le_rfl]
    · rw [dite_eq_right hD]
  · split_ifs; exacts [P.switchRate_pos.le, le_rfl]

/-- Finite one-step support of transitions from `s` under action `a` on $\tilde{S}$. -/
noncomputable def SchedulingNetwork.augStepSupport [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) : Finset (AugmentedState P) := by
  classical
  exact insert s (insert (s.switchNext P a)
    ((Finset.univ.image (s.incrQueue P)) ∪ (Finset.univ.image (s.serviceNext P))))

lemma SchedulingNetwork.mem_augStepSupport_self [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) : s ∈ P.augStepSupport s a := by
  classical exact Finset.mem_insert_self s _

lemma SchedulingNetwork.incrQueue_mem_augStepSupport [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) (i : P.DemandPoint) :
    s.incrQueue P i ∈ P.augStepSupport s a := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

lemma SchedulingNetwork.serviceNext_mem_augStepSupport [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) (i : P.DemandPoint) :
    s.serviceNext P i ∈ P.augStepSupport s a := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

lemma SchedulingNetwork.switchNext_mem_augStepSupport [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) : s.switchNext P a ∈ P.augStepSupport s a := by
  classical exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

lemma SchedulingNetwork.augOffDiagRate_eq_zero_of_notMem_augStepSupport [LinearOrder V]
    (P : SchedulingNetwork V) {s : AugmentedState P} {a : V} {t : AugmentedState P}
    (ht : t ∉ P.augStepSupport s a) : P.augOffDiagRate s a t = 0 := by
  classical
  have h1 : ∀ i : P.DemandPoint, t ≠ s.incrQueue P i := fun i h ↦
    ht (h ▸ P.incrQueue_mem_augStepSupport s a i)
  have h2 : ∀ i : P.DemandPoint, t ≠ s.serviceNext P i := fun i h ↦
    ht (h ▸ P.serviceNext_mem_augStepSupport s a i)
  have h3 : t ≠ s.switchNext P a := fun h ↦ ht (h ▸ P.switchNext_mem_augStepSupport s a)
  unfold SchedulingNetwork.augOffDiagRate
  have hserv : (if hD : s.loc ∈ P.demandPoints then
      if a = s.loc ∧ 0 < s.queue ⟨s.loc, hD⟩ ∧ t = s.serviceNext P ⟨s.loc, hD⟩ then
        P.mu ⟨s.loc, hD⟩ else 0 else 0) = 0 := by
    split_ifs with hD hcond; exacts [absurd hcond.2.2 (h2 ⟨s.loc, hD⟩), rfl, rfl]
  rw [hserv]; simp [h1, h3]

lemma SchedulingNetwork.sum_augOffDiagRate_mul_augStepSupport [LinearOrder V]
    (P : SchedulingNetwork V) (s : AugmentedState P) (a : V) (g : AugmentedState P → ℝ) :
    ∑ t ∈ P.augStepSupport s a, P.augOffDiagRate s a t * g t =
      (∑ i : P.DemandPoint, P.lam i * g (s.incrQueue P i)) +
      P.serviceOutTerm s.toState a (fun i ↦ g (s.serviceNext P i)) +
      P.switchOutTerm s.toState a (g (s.switchNext P a)) := by
  classical
  let S := P.augStepSupport s a
  change ∑ t ∈ S, P.augOffDiagRate s a t * g t = _
  unfold SchedulingNetwork.augOffDiagRate
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_ite_eq' S (s.incrQueue P i)]
      exact ite_eq_left (P.incrQueue_mem_augStepSupport s a i)
    · by_cases hD : s.loc ∈ P.demandPoints
      · simp only [dite_eq_left hD, ite_mul, zero_mul]
        by_cases hcond : a = s.loc ∧ 0 < s.queue ⟨s.loc, hD⟩
        · rw [P.serviceOutTerm_of_serve hD hcond.1 hcond.2]
          simp only [hcond.1, hcond.2, true_and]
          rw [Finset.sum_ite_eq' S (s.serviceNext P ⟨s.loc, hD⟩)]
          exact ite_eq_left (P.serviceNext_mem_augStepSupport s a ⟨s.loc, hD⟩)
        · have hterm0 : P.serviceOutTerm s.toState a (fun i ↦ g (s.serviceNext P i)) = 0 := by
            by_cases ha : a = s.loc
            · exact P.serviceOutTerm_of_queue_zero a hD
                (Nat.eq_zero_of_not_pos fun hp ↦ hcond ⟨ha, hp⟩) _
            · exact P.serviceOutTerm_of_ne_loc ha _
          rw [hterm0]
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          split_ifs with ht
          · exact absurd ⟨ht.1, ht.2.1⟩ hcond
          · rfl
      · rw [P.serviceOutTerm_of_notMem a hD]
        simp [dite_eq_right hD]
  · by_cases hadj : P.graph.Adj s.loc a
    · rw [P.switchOutTerm_of_adj hadj]
      simp only [hadj, true_and, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq' S (s.switchNext P a)]
      exact ite_eq_left (P.switchNext_mem_augStepSupport s a)
    · rw [P.switchOutTerm_of_not_adj hadj]
      simp [hadj]

lemma SchedulingNetwork.sum_augOffDiagRate_augStepSupport [LinearOrder V]
    (P : SchedulingNetwork V) (s : AugmentedState P) (a : V) :
    ∑ t ∈ P.augStepSupport s a, P.augOffDiagRate s a t = P.totalOutRate s.toState a := by
  have h := P.sum_augOffDiagRate_mul_augStepSupport s a (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [h, P.totalOutRate_def, P.totalArrivalRate_def]

/-- Uniformized single-step transition probability on the augmented state space $\tilde{S}$. -/
noncomputable def SchedulingNetwork.augStepProb [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) (t : AugmentedState P) : ℝ := by
  classical
  exact if t = s then 1 - P.totalOutRate s.toState a * P.uniformizationStep
    else P.augOffDiagRate s a t * P.uniformizationStep

@[simp] lemma SchedulingNetwork.augStepProb_self [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) :
    P.augStepProb s a s = 1 - P.totalOutRate s.toState a * P.uniformizationStep := by
  simp [SchedulingNetwork.augStepProb]

lemma SchedulingNetwork.augStepProb_of_ne [LinearOrder V] (P : SchedulingNetwork V)
    {s t : AugmentedState P} (a : V) (h : t ≠ s) :
    P.augStepProb s a t = P.augOffDiagRate s a t * P.uniformizationStep := by
  simp [SchedulingNetwork.augStepProb, h]

lemma SchedulingNetwork.augStepProb_nonneg [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) (t : AugmentedState P) : 0 ≤ P.augStepProb s a t := by
  classical
  unfold SchedulingNetwork.augStepProb
  split_ifs with h
  · have hle := mul_le_mul_of_nonneg_right (P.totalOutRate_le s.toState a)
      P.uniformizationStep_pos.le
    rw [P.rate_sum_mul_uniformizationStep] at hle; linarith
  · exact mul_nonneg (P.augOffDiagRate_nonneg s a t) P.uniformizationStep_pos.le

lemma SchedulingNetwork.augStepProb_eq_zero_of_notMem_augStepSupport [LinearOrder V]
    (P : SchedulingNetwork V) {s : AugmentedState P} {a : V} {t : AugmentedState P}
    (ht : t ∉ P.augStepSupport s a) : P.augStepProb s a t = 0 := by
  have hne : t ≠ s := fun h ↦ ht (h ▸ P.mem_augStepSupport_self s a)
  rw [P.augStepProb_of_ne a hne, P.augOffDiagRate_eq_zero_of_notMem_augStepSupport ht, zero_mul]

lemma SchedulingNetwork.sum_augStepProb_augStepSupport [LinearOrder V]
    (P : SchedulingNetwork V) (s : AugmentedState P) (a : V) :
    ∑ t ∈ P.augStepSupport s a, P.augStepProb s a t = 1 := by
  classical
  rw [← Finset.sum_erase_add _ _ (P.mem_augStepSupport_self s a), P.augStepProb_self]
  have herase : ∑ t ∈ (P.augStepSupport s a).erase s, P.augStepProb s a t =
      (∑ t ∈ P.augStepSupport s a, P.augOffDiagRate s a t) * P.uniformizationStep := by
    rw [← Finset.sum_erase_add (P.augStepSupport s a) (fun t ↦ P.augOffDiagRate s a t)
      (P.mem_augStepSupport_self s a), P.augOffDiagRate_self, add_zero, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t ht ↦ P.augStepProb_of_ne a (Finset.ne_of_mem_erase ht)
  rw [herase, P.sum_augOffDiagRate_augStepSupport]; ring

/-- Probability mass function on `AugmentedState P` induced by action `a` at state `s`. -/
noncomputable def SchedulingNetwork.augStepPMF [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) : PMF (AugmentedState P) :=
  PMF.ofFinset (fun t ↦ ENNReal.ofReal (P.augStepProb s a t)) (P.augStepSupport s a)
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ P.augStepProb_nonneg s a t),
        P.sum_augStepProb_augStepSupport, ENNReal.ofReal_one])
    (fun t ht ↦ by rw [P.augStepProb_eq_zero_of_notMem_augStepSupport ht, ENNReal.ofReal_zero])

@[simp] lemma SchedulingNetwork.augStepPMF_apply [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) (t : AugmentedState P) :
    P.augStepPMF s a t = ENNReal.ofReal (P.augStepProb s a t) := by
  simp [SchedulingNetwork.augStepPMF]

/-- Expected value of `g : AugmentedState P → ℝ` after one step from `s` under action `a`. -/
noncomputable def SchedulingNetwork.augStepExpect [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) (g : AugmentedState P → ℝ) : ℝ :=
  ∑ t ∈ P.augStepSupport s a, P.augStepProb s a t * g t

lemma SchedulingNetwork.augStepExpect_def [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) (g : AugmentedState P → ℝ) :
    P.augStepExpect s a g = ∑ t ∈ P.augStepSupport s a, P.augStepProb s a t * g t := by rfl

@[simp] lemma SchedulingNetwork.augStepExpect_const [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) (c : ℝ) : P.augStepExpect s a (fun _ ↦ c) = c := by
  simp [SchedulingNetwork.augStepExpect, ← Finset.sum_mul, P.sum_augStepProb_augStepSupport]

lemma SchedulingNetwork.augStepExpect_mono [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) {g₁ g₂ : AugmentedState P → ℝ} (hle : ∀ t, g₁ t ≤ g₂ t) :
    P.augStepExpect s a g₁ ≤ P.augStepExpect s a g₂ :=
  Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hle t) (P.augStepProb_nonneg s a t)

lemma SchedulingNetwork.augStepExpect_add [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) (g₁ g₂ : AugmentedState P → ℝ) :
    P.augStepExpect s a (fun t ↦ g₁ t + g₂ t) =
      P.augStepExpect s a g₁ + P.augStepExpect s a g₂ := by
  simp [SchedulingNetwork.augStepExpect, mul_add, Finset.sum_add_distrib]

lemma SchedulingNetwork.augStepExpect_smul [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) (c : ℝ) (g : AugmentedState P → ℝ) :
    P.augStepExpect s a (fun t ↦ c * g t) = c * P.augStepExpect s a g := by
  simp only [SchedulingNetwork.augStepExpect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Generator decomposition of `augStepExpect` on $\tilde{S}$. -/
lemma SchedulingNetwork.augStepExpect_eq [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) (g : AugmentedState P → ℝ) :
    P.augStepExpect s a g = g s + P.uniformizationStep * (
      (∑ i : P.DemandPoint, P.lam i * (g (s.incrQueue P i) - g s)) +
      P.serviceOutTerm s.toState a (fun i ↦ g (s.serviceNext P i) - g s) +
      P.switchOutTerm s.toState a (g (s.switchNext P a) - g s)) := by
  classical
  unfold SchedulingNetwork.augStepExpect
  rw [← Finset.sum_erase_add _ _ (P.mem_augStepSupport_self s a), P.augStepProb_self]
  have herase : ∑ t ∈ (P.augStepSupport s a).erase s, P.augStepProb s a t * g t =
      P.uniformizationStep * (∑ t ∈ P.augStepSupport s a, P.augOffDiagRate s a t * g t) := by
    rw [← Finset.sum_erase_add (P.augStepSupport s a) (fun t ↦ P.augOffDiagRate s a t * g t)
      (P.mem_augStepSupport_self s a), P.augOffDiagRate_self, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [P.augStepProb_of_ne a (Finset.ne_of_mem_erase ht)]; ring
  rw [herase, P.sum_augOffDiagRate_mul_augStepSupport, P.totalOutRate_def, P.totalArrivalRate_def]
  have harr : ∑ i : P.DemandPoint, P.lam i * (g (s.incrQueue P i) - g s) =
      (∑ i : P.DemandPoint, P.lam i * g (s.incrQueue P i)) -
      (∑ i : P.DemandPoint, P.lam i) * g s := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have hserv : P.serviceOutTerm s.toState a (fun i ↦ g (s.serviceNext P i) - g s) =
      P.serviceOutTerm s.toState a (fun i ↦ g (s.serviceNext P i)) -
      P.serviceOutTerm s.toState a (fun _ ↦ 1) * g s := by
    by_cases hD : s.toState.loc ∈ P.demandPoints
    · by_cases hcond : a = s.toState.loc ∧ 0 < s.toState.queue ⟨s.toState.loc, hD⟩
      · rw [P.serviceOutTerm_of_serve hD hcond.1 hcond.2,
          P.serviceOutTerm_of_serve hD hcond.1 hcond.2,
          P.serviceOutTerm_of_serve hD hcond.1 hcond.2]; ring
      · by_cases ha : a = s.toState.loc
        · have hq0 := Nat.eq_zero_of_not_pos fun hpos ↦ hcond ⟨ha, hpos⟩
          rw [P.serviceOutTerm_of_queue_zero a hD hq0,
            P.serviceOutTerm_of_queue_zero a hD hq0,
            P.serviceOutTerm_of_queue_zero a hD hq0]; ring
        · rw [P.serviceOutTerm_of_ne_loc ha, P.serviceOutTerm_of_ne_loc ha,
            P.serviceOutTerm_of_ne_loc ha]; ring
    · rw [P.serviceOutTerm_of_notMem a hD, P.serviceOutTerm_of_notMem a hD,
        P.serviceOutTerm_of_notMem a hD]; ring
  have hsw : P.switchOutTerm s.toState a (g (s.switchNext P a) - g s) =
      P.switchOutTerm s.toState a (g (s.switchNext P a)) -
      P.switchOutTerm s.toState a 1 * g s := by
    by_cases hadj : P.graph.Adj s.toState.loc a
    · rw [P.switchOutTerm_of_adj hadj, P.switchOutTerm_of_adj hadj,
        P.switchOutTerm_of_adj hadj]; ring
    · rw [P.switchOutTerm_of_not_adj hadj, P.switchOutTerm_of_not_adj hadj,
        P.switchOutTerm_of_not_adj hadj]; ring
  rw [harr, hserv, hsw]; ring

/-- Projecting `toState` marginalizes `augStepExpect` identically onto `P.stepExpect`. -/
lemma SchedulingNetwork.augStepExpect_comp_toState [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) (h : State P → ℝ) :
    P.augStepExpect s a (fun t ↦ h t.toState) = P.stepExpect s.toState a h := by
  rw [P.augStepExpect_eq, P.stepExpect_eq]; simp

/-- Stationary exhaustive cyclic polling action $\theta^{[P]}(\tilde{\mathbf{x}})$ moving along the
tie-broken shortest path towards `nextDemandPoint s.lastEmpty` (and serving there once arrived). -/
noncomputable def SchedulingNetwork.pollingAction [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) : V :=
  P.shortestPathNext s.loc (P.nextDemandPoint s.lastEmpty).1

lemma SchedulingNetwork.pollingAction_def [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) :
    P.pollingAction s = P.shortestPathNext s.loc (P.nextDemandPoint s.lastEmpty).1 := by rfl

lemma SchedulingNetwork.pollingAction_mem_actionSet [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) : P.pollingAction s ∈ P.actionSet s.toState :=
  P.shortestPathNext_mem_actionSet s.toState _

/-- Invariant set $\mathcal{I} \subseteq \tilde{S}$ of the polling policy: whenever the server is
at the target demand point `nextDemandPoint w`, at least one job is present there (or $|D| = 1$). -/
def SchedulingNetwork.pollingInvariant [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) : Prop :=
  s.loc = (P.nextDemandPoint s.lastEmpty).1 →
    1 ≤ s.queue (P.nextDemandPoint s.lastEmpty) ∨ P.numDemandPoints = 1

lemma SchedulingNetwork.pollingInvariant_iff [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) :
    P.pollingInvariant s ↔ (s.loc = (P.nextDemandPoint s.lastEmpty).1 →
      1 ≤ s.queue (P.nextDemandPoint s.lastEmpty) ∨ P.numDemandPoints = 1) := by rfl

lemma SchedulingNetwork.pollingInvariant_refAugState [LinearOrder V] (P : SchedulingNetwork V) :
    P.pollingInvariant P.refAugState := fun hloc ↦
  Or.inr ((P.nextDemandPoint_eq_self_iff _).mp (Subtype.ext hloc.symm))

lemma SchedulingNetwork.pollingInvariant_incrQueue [LinearOrder V] (P : SchedulingNetwork V)
    {s : AugmentedState P} (hs : P.pollingInvariant s) (j : P.DemandPoint) :
    P.pollingInvariant (s.incrQueue P j) := by
  intro hloc
  rcases hs hloc with hq | hd
  · left
    simp only [AugmentedState.incrQueue_lastEmpty, AugmentedState.incrQueue_queue]
    by_cases hj : P.nextDemandPoint s.lastEmpty = j
    · rw [hj, State.incrQueue_queue_same]; omega
    · rw [State.incrQueue_queue_ne P s.toState hj, AugmentedState.toState_queue]; exact hq
  · exact Or.inr hd

lemma SchedulingNetwork.pollingInvariant_serviceNext [LinearOrder V] (P : SchedulingNetwork V)
    {s : AugmentedState P} (hD : s.loc ∈ P.demandPoints)
    (ha : P.pollingAction s = s.loc) (hqpos : 0 < s.queue ⟨s.loc, hD⟩) :
    P.pollingInvariant (s.serviceNext P ⟨s.loc, hD⟩) := by
  have hloc_t : s.loc = (P.nextDemandPoint s.lastEmpty).1 := by
    by_contra hne
    have hadj := P.adj_shortestPathNext_of_ne hne
    rw [← P.pollingAction_def, ha] at hadj
    exact P.graph.loopless.irrefl s.loc hadj
  have hi_eq : (⟨s.loc, hD⟩ : P.DemandPoint) = P.nextDemandPoint s.lastEmpty := Subtype.ext hloc_t
  by_cases hd : P.numDemandPoints = 1
  · exact fun _ ↦ Or.inr hd
  · intro hloc'
    by_cases hq1 : s.queue (P.nextDemandPoint s.lastEmpty) = 1
    · exfalso
      have hlast := s.serviceNext_lastEmpty_of_eq P hi_eq (hi_eq.symm ▸ hq1)
      rw [AugmentedState.serviceNext_loc, hlast] at hloc'
      exact hd ((P.nextDemandPoint_eq_self_iff ⟨s.loc, hD⟩).mp (Subtype.ext hloc'.symm))
    · left
      have hlast : (s.serviceNext P ⟨s.loc, hD⟩).lastEmpty = s.lastEmpty :=
        s.serviceNext_lastEmpty_of_not P (by rintro ⟨_, h1⟩; exact hq1 (hi_eq ▸ h1))
      rw [hlast, AugmentedState.serviceNext_queue, hi_eq, State.decrQueue_queue_same,
        AugmentedState.toState_queue]
      rw [hi_eq] at hqpos; omega

lemma SchedulingNetwork.pollingInvariant_switchNext [LinearOrder V] (P : SchedulingNetwork V)
    (s : AugmentedState P) : P.pollingInvariant (s.switchNext P (P.pollingAction s)) := by
  by_cases hd : P.numDemandPoints = 1
  · exact fun _ ↦ Or.inr hd
  · intro hloc'
    by_cases hcond : P.pollingAction s = (P.nextDemandPoint s.lastEmpty).1 ∧
        s.queue (P.nextDemandPoint s.lastEmpty) = 0
    · exfalso
      have hlast := s.switchNext_lastEmpty_of_target_zero P hcond
      rw [AugmentedState.switchNext_loc, hlast, hcond.1] at hloc'
      exact hd ((P.nextDemandPoint_eq_self_iff _).mp (Subtype.ext hloc'.symm))
    · left
      have hlast := s.switchNext_lastEmpty_of_not P hcond
      rw [hlast, AugmentedState.switchNext_queue]
      rw [AugmentedState.switchNext_loc, hlast] at hloc'
      exact Nat.pos_of_ne_zero fun h0 ↦ hcond ⟨hloc', h0⟩

end AugmentedMDP

end Papers.arxiv_2509_06578
