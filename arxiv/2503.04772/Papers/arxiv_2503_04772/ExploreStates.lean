module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Yin, Jing Gao, "Generating Millions
   Of Lean Theorems With Proofs By Exploring State Transition Graphs", arXiv:2503.04772,
   https://arxiv.org/abs/2503.04772. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Reachability.BreadthFirst
public import Papers.arxiv_2503_04772.StateGraph
import Mathlib.Data.List.Basic

/-!
# Algorithm 1 (`ExploreStates`) and Breadth-First State Graph Exploration

This module formalizes Algorithm 1 (`ExploreStates`) and its bounded exploration semantics from
Section 3.4 of Yin and Gao, *Generating Millions Of Lean Theorems With Proofs By Exploring
State Transition Graphs* (`arXiv:2503.04772`, `main.tex`
lines 258–314), connecting it to `Cslib.LTS` (`StateGraph.lean`) and
`Cslib.Reachability.search` (`CslibFrontier.Algorithms.Reachability.BreadthFirst`).

## Main definitions

- `TacticEngine`: a deterministic Lean client (`applyTactic : State → Tactic → Option State`),
  a `ProofFinished` test, a candidate tactic proposer, and a tactic length measure.
- `QueueEntry`, `EdgeRecord`, `ExplorationRun`, `popMinPriority`, `expandTactics`,
  `exploreStep`, and `exploreStates`: executable formalization of Algorithm 1
  (`main.tex:263–307`) with explicit transition budget (`leanNavigatorMaxTransitions = 200000`,
  `main.tex:313`).
- `TacticEngine.exploredGraph`: the discovered subgraph recorded in `state_dict`.
- `TacticEngine.proposedSucc`: successor list connecting `TacticEngine` to
  `Cslib.Reachability.search`.

## Main results

- `popMinPriority_eq_head_of_sorted` and `exploreStates_sorted_prio`: Algorithm 1's
  monotonically increasing `state_idx` priority queue maintains strict ascending order, so
  popping the lowest priority is exact FIFO / breadth-first dequeue (`main.tex:258, 269–305`).
- `exploreStates_sound_edges` and `exploredGraph_hasProof_sound`: every recorded edge and every
  proof extracted from the explored subgraph is valid in the true state transition graph.
- `exploreStates_transitions_le`: the transition count and recorded edge count never exceed the
  configured transition budget (`200,000` in `main.tex:313`).
- `canReach_of_mem_bfs_search` and `mem_bfs_search_iff_canReach_of_complete`: reachability
  soundness and finite-component completeness via `Cslib.Reachability.search`.
- `exploreStates_cycle_revisits`: without a visited set, Algorithm 1 revisits a 2-state cycle
  until exhausting the full transition budget, motivating the explicit cap in `main.tex:313`.
-/

public section

namespace Papers.arxiv_2503_04772

universe u v

/-- Maximum number of state transitions executed per theorem in LeanNavigator
(`main.tex:313`). -/
@[expose] def leanNavigatorMaxTransitions : ℕ := 200000

/-- A deterministic tactic-execution engine modeling an interactive Lean client (LeanDojo)
paired with a candidate tactic generator (`main.tex:265–312`). -/
@[ext]
structure TacticEngine (State : Type u) (Tactic : Type v) where
  /-- Applies a tactic to a state, returning `none` when the tactic errors (`main.tex:289–293`). -/
  applyTactic : State → Tactic → Option State
  /-- Decidable `ProofFinished` check (`main.tex:301`). -/
  isFinished : State → Bool
  /-- Candidate tactics proposed for a given state (`main.tex:279–285`). -/
  propose : State → List Tactic
  /-- Length of a tactic for shortest-proof tie-breaking (`main.tex:254`). -/
  tacticLen : Tactic → ℕ

/-- An entry in Algorithm 1's priority queue: `(priority, state, prefixFromInit)`
(`main.tex:269, 303`). -/
@[ext]
structure QueueEntry (State : Type u) (Tactic : Type v) where
  /-- Priority assigned when pushed (`0` for the initial state, then `state_idx`). -/
  priority : ℕ
  /-- The proof state queued for expansion. -/
  node : State
  /-- The tactic sequence from the initial state that reached `node`. -/
  pathPrefix : List Tactic
  deriving DecidableEq

/-- A transition record stored in `state_dict` (`main.tex:297–299`). -/
@[ext]
structure EdgeRecord (State : Type u) (Tactic : Type v) where
  /-- Source state `curr_state`. -/
  parent : State
  /-- Applied tactic. -/
  tactic : Tactic
  /-- Resulting state `next_state`. -/
  target : State
  /-- Full tactic sequence from the initial state to `target`. -/
  pathPrefix : List Tactic
  deriving DecidableEq

/-- Snapshot of Algorithm 1's mutable state (`main.tex:265–306`). -/
@[ext]
structure ExplorationRun (State : Type u) (Tactic : Type v) where
  /-- Pending priority queue of states to expand. -/
  queue : List (QueueEntry State Tactic)
  /-- Next priority counter `state_idx` (`main.tex:271, 305`). -/
  nextIdx : ℕ
  /-- Recorded transitions corresponding to `state_dict` (`main.tex:267, 299`). -/
  edges : List (EdgeRecord State Tactic)
  /-- Number of valid state transitions executed so far (`main.tex:313`). -/
  transitions : ℕ

/-! ### Priority-queue minimum extraction and FIFO equivalence -/

/-- Extracts the entry with the strictly smallest priority from a list (breaking ties by
earliest position), matching Algorithm 1 lines `main.tex:275–277`. -/
@[expose] def popMinPriority {State : Type u} {Tactic : Type v} :
    List (QueueEntry State Tactic) →
      Option (QueueEntry State Tactic × List (QueueEntry State Tactic))
  | [] => none
  | [e] => some (e, [])
  | e :: rest =>
    match popMinPriority rest with
    | none => some (e, rest)
    | some (m, rem) =>
      if e.priority ≤ m.priority then
        some (e, rest)
      else
        some (m, e :: rem)

/-- Predicate asserting that queue priorities are strictly increasing and all strictly below
`bound`. -/
def IsStrictlySortedPrio {State : Type u} {Tactic : Type v}
    (q : List (QueueEntry State Tactic)) (bound : ℕ) : Prop :=
  q.Pairwise (fun a b ↦ a.priority < b.priority) ∧ ∀ e ∈ q, e.priority < bound

private theorem popMinPriority_mem {State : Type u} {Tactic : Type v}
    {q : List (QueueEntry State Tactic)} {m : QueueEntry State Tactic}
    {rem : List (QueueEntry State Tactic)}
    (hpop : popMinPriority q = some (m, rem)) : m ∈ q := by
  induction q generalizing m rem with
  | nil => simp [popMinPriority] at hpop
  | cons e rest ih =>
    cases rest with
    | nil =>
      simp only [popMinPriority, Option.some.injEq, Prod.mk.injEq] at hpop
      exact hpop.1 ▸ List.mem_cons_self
    | cons e₂ rest₂ =>
      simp only [popMinPriority] at hpop
      cases hrec : popMinPriority (e₂ :: rest₂) with
      | none =>
        rw [hrec] at hpop
        simp only [Option.some.injEq, Prod.mk.injEq] at hpop
        exact hpop.1 ▸ List.mem_cons_self
      | some p =>
        cases p with
        | mk m' rem' =>
          rw [hrec] at hpop
          by_cases hle : e.priority ≤ m'.priority
          · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpop
            exact hpop.1 ▸ List.mem_cons_self
          · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpop
            exact List.mem_cons_of_mem _ (hpop.1 ▸ ih hrec)

/-- FIFO equivalence of Algorithm 1's priority queue (`main.tex:258, 275–277`): when priorities
are strictly increasing, extracting the minimum-priority entry pops the exact head of the
queue. -/
theorem popMinPriority_eq_head_of_sorted {State : Type u} {Tactic : Type v}
    (e : QueueEntry State Tactic) (rest : List (QueueEntry State Tactic))
    (hsort : (e :: rest).Pairwise (fun a b ↦ a.priority < b.priority)) :
    popMinPriority (e :: rest) = some (e, rest) := by
  cases rest with
  | nil => rfl
  | cons e₂ rest₂ =>
    simp only [popMinPriority]
    cases hrec : popMinPriority (e₂ :: rest₂) with
    | none => rfl
    | some p =>
      have hm : p.1 ∈ e₂ :: rest₂ := popMinPriority_mem hrec
      have hlt : e.priority < p.1.priority := (List.pairwise_cons.mp hsort).1 p.1 hm
      have hle : e.priority ≤ p.1.priority := le_of_lt hlt
      simp only [hle, ↓reduceIte]

private theorem isStrictlySortedPrio_append_single {State : Type u} {Tactic : Type v}
    {q : List (QueueEntry State Tactic)} {bound : ℕ}
    (h : IsStrictlySortedPrio q bound) (s : State) (pfx : List Tactic) :
    IsStrictlySortedPrio (q ++ [⟨bound, s, pfx⟩]) (bound + 1) := by
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨h.1, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact h.2 a ha
  · intro e he
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with hq | rfl
    · exact Nat.lt_succ_of_lt (h.2 e hq)
    · exact Nat.lt_succ_self bound

namespace TacticEngine

variable {State : Type u} {Tactic : Type v} (E : TacticEngine State Tactic)

/-- The canonical `ProofStateGraph` (`Cslib.LTS`) induced by a deterministic tactic engine
(`main.tex:64, 252, 289–301`). -/
def toProofStateGraph : ProofStateGraph State Tactic where
  lts := ⟨fun s t s' ↦ E.isFinished s = false ∧ E.applyTactic s t = some s'⟩
  finishedStates := {s | E.isFinished s = true}
  finished_terminal := by
    intro s hfin t s' htr
    have hf : E.isFinished s = false := htr.1
    rw [show E.isFinished s = true from hfin] at hf
    exact Bool.noConfusion hf
  tacticLen := E.tacticLen

/-- Every deterministic `TacticEngine` induces a `Cslib.LTS.Deterministic` transition system. -/
theorem toProofStateGraph_deterministic : E.toProofStateGraph.lts.Deterministic := by
  refine ⟨fun s t s₁ s₂ h₁ h₂ ↦ ?_⟩
  have heq : some s₁ = some s₂ := h₁.2.symm.trans h₂.2
  exact Option.some.inj heq

/-- Transition characterization for `E.toProofStateGraph`. -/
theorem toProofStateGraph_tr_iff {s s' : State} {t : Tactic} :
    E.toProofStateGraph.lts.Tr s t s' ↔
      E.isFinished s = false ∧ E.applyTactic s t = some s' := by rfl

/-- Finished-node characterization for `E.toProofStateGraph`. -/
@[simp]
theorem toProofStateGraph_isFinished_iff {s : State} :
    E.toProofStateGraph.isFinished s ↔ E.isFinished s = true := by
  rw [ProofStateGraph.isFinished_iff]
  rfl

/-- Tactic-length projection for `E.toProofStateGraph`. -/
@[simp]
theorem toProofStateGraph_tacticLen (t : Tactic) :
    E.toProofStateGraph.tacticLen t = E.tacticLen t := by rfl

/-- Initial `ExplorationRun` for `ExploreStates(theorem)` (`main.tex:265–271`). -/
@[expose] def initRun (init : State) : ExplorationRun State Tactic where
  queue := [⟨0, init, []⟩]
  nextIdx := 1
  edges := []
  transitions := 0

/-- Inner loop of Algorithm 1 (`main.tex:287–305`): tries each candidate tactic on `curr`,
recording valid transitions and pushing non-finished successors with monotonically increasing
`nextIdx` while respecting the transition `budget`. -/
@[expose] def expandTactics (E : TacticEngine State Tactic) (budget : ℕ)
    (curr : State) (currPrefix : List Tactic) :
    List Tactic → ExplorationRun State Tactic → ExplorationRun State Tactic
  | [], run => run
  | t :: rest, run =>
    if budget ≤ run.transitions then
      run
    else if E.isFinished curr then
      run
    else
      match E.applyTactic curr t with
      | none => expandTactics E budget curr currPrefix rest run
      | some nxt =>
        let newPrefix := currPrefix ++ [t]
        let recEdge : EdgeRecord State Tactic := ⟨curr, t, nxt, newPrefix⟩
        let run' : ExplorationRun State Tactic :=
          if E.isFinished nxt then
            { queue := run.queue
              nextIdx := run.nextIdx
              edges := run.edges ++ [recEdge]
              transitions := run.transitions + 1 }
          else
            { queue := run.queue ++ [⟨run.nextIdx, nxt, newPrefix⟩]
              nextIdx := run.nextIdx + 1
              edges := run.edges ++ [recEdge]
              transitions := run.transitions + 1 }
        expandTactics E budget curr currPrefix rest run'

/-- Single iteration of Algorithm 1's `while` loop (`main.tex:273–305`). -/
@[expose] def exploreStep (E : TacticEngine State Tactic) (budget : ℕ)
    (run : ExplorationRun State Tactic) : ExplorationRun State Tactic :=
  if budget ≤ run.transitions then
    run
  else
    match popMinPriority run.queue with
    | none => run
    | some (entry, rest) =>
      expandTactics E budget entry.node entry.pathPrefix (E.propose entry.node)
        { run with queue := rest }

/-- Bounded execution of Algorithm 1 (`ExploreStates`, `main.tex:263–307, 313`) for `iters`
loop iterations with transition budget `budget`. -/
@[expose] def exploreStates (E : TacticEngine State Tactic) (budget : ℕ) :
    ℕ → State → ExplorationRun State Tactic
  | 0, init => initRun init
  | iters + 1, init => exploreStep E budget (exploreStates E budget iters init)

/-- The subgraph of `E.toProofStateGraph` formed by the transitions recorded in `run.edges`
(`state_dict`, `main.tex:267, 299`). -/
def exploredGraphOfRun (run : ExplorationRun State Tactic) : ProofStateGraph State Tactic where
  lts := ⟨fun s t s' ↦ E.isFinished s = false ∧
    ∃ e ∈ run.edges, e.parent = s ∧ e.tactic = t ∧ e.target = s'⟩
  finishedStates := {s | E.isFinished s = true}
  finished_terminal := by
    intro s hfin t s' htr
    have hf : E.isFinished s = false := htr.1
    rw [show E.isFinished s = true from hfin] at hf
    exact Bool.noConfusion hf
  tacticLen := E.tacticLen

/-- The discovered state transition graph produced by `E.exploreStates budget iters init`. -/
def exploredGraph (budget iters : ℕ) (init : State) : ProofStateGraph State Tactic :=
  E.exploredGraphOfRun (E.exploreStates budget iters init)

/-- Transition characterization for `E.exploredGraph budget iters init`. -/
theorem exploredGraph_tr_iff {budget iters : ℕ} {init s s' : State} {t : Tactic} :
    (E.exploredGraph budget iters init).lts.Tr s t s' ↔
      E.isFinished s = false ∧
      ∃ e ∈ (E.exploreStates budget iters init).edges,
        e.parent = s ∧ e.tactic = t ∧ e.target = s' := by rfl

/-- Finished-node characterization for `E.exploredGraph budget iters init`. -/
@[simp]
theorem exploredGraph_isFinished_iff {budget iters : ℕ} {init s : State} :
    (E.exploredGraph budget iters init).isFinished s ↔ E.isFinished s = true := by
  rw [ProofStateGraph.isFinished_iff]
  rfl

/-! ### Invariant preservation for Algorithm 1 -/

private structure RunInvariant (init : State) (budget : ℕ)
    (run : ExplorationRun State Tactic) : Prop where
  sorted : IsStrictlySortedPrio run.queue run.nextIdx
  trans_le : run.transitions ≤ budget
  edges_len : run.edges.length = run.transitions
  queue_reach : ∀ q ∈ run.queue, E.toProofStateGraph.lts.MTr init q.pathPrefix q.node
  edges_tr : ∀ e ∈ run.edges, E.toProofStateGraph.lts.Tr e.parent e.tactic e.target
  edges_reach : ∀ e ∈ run.edges,
    E.toProofStateGraph.lts.MTr init e.pathPrefix e.target ∧
    ∃ p, e.pathPrefix = p ++ [e.tactic] ∧ E.toProofStateGraph.lts.MTr init p e.parent

private theorem initRun_invariant (init : State) (budget : ℕ) :
    E.RunInvariant init budget (initRun init) where
  sorted := ⟨List.pairwise_singleton _ _, by
    intro e he
    simp only [initRun, List.mem_singleton] at he
    subst he
    exact Nat.zero_lt_one⟩
  trans_le := Nat.zero_le budget
  edges_len := rfl
  queue_reach := by
    intro q hq
    simp only [initRun, List.mem_singleton] at hq
    subst hq
    exact .refl
  edges_tr := by intro e he; cases he
  edges_reach := by intro e he; cases he

private theorem expandTactics_invariant {init : State} {budget : ℕ}
    {curr : State} {currPrefix : List Tactic}
    (hcurr : E.toProofStateGraph.lts.MTr init currPrefix curr)
    (tactics : List Tactic) (run : ExplorationRun State Tactic)
    (hinv : E.RunInvariant init budget run) :
    E.RunInvariant init budget (E.expandTactics budget curr currPrefix tactics run) := by
  induction tactics generalizing run with
  | nil => exact hinv
  | cons t rest ih =>
    simp only [expandTactics]
    by_cases hbud : budget ≤ run.transitions
    · simp only [hbud, ↓reduceIte]; exact hinv
    · simp only [hbud, ↓reduceIte]
      by_cases hfin : E.isFinished curr = true
      · simp only [hfin, ↓reduceIte]; exact hinv
      · have hnf : E.isFinished curr = false := Bool.eq_false_iff.mpr hfin
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        cases happ : E.applyTactic curr t with
        | none => exact ih run hinv
        | some nxt =>
          have htr : E.toProofStateGraph.lts.Tr curr t nxt := ⟨hnf, happ⟩
          have hmtr_nxt : E.toProofStateGraph.lts.MTr init (currPrefix ++ [t]) nxt :=
            hcurr.stepR E.toProofStateGraph.lts htr
          have hinv' : E.RunInvariant init budget
              (if E.isFinished nxt then
                { queue := run.queue, nextIdx := run.nextIdx,
                  edges := run.edges ++ [⟨curr, t, nxt, currPrefix ++ [t]⟩],
                  transitions := run.transitions + 1 }
              else
                { queue := run.queue ++ [⟨run.nextIdx, nxt, currPrefix ++ [t]⟩],
                  nextIdx := run.nextIdx + 1,
                  edges := run.edges ++ [⟨curr, t, nxt, currPrefix ++ [t]⟩],
                  transitions := run.transitions + 1 }) := by
            split_ifs
            · refine ⟨hinv.sorted, Nat.succ_le_of_lt (Nat.lt_of_not_ge hbud),
                by simp [hinv.edges_len], hinv.queue_reach, ?_, ?_⟩
              · intro e he
                rw [List.mem_append, List.mem_singleton] at he
                rcases he with hold | rfl
                · exact hinv.edges_tr e hold
                · exact htr
              · intro e he
                rw [List.mem_append, List.mem_singleton] at he
                rcases he with hold | rfl
                · exact hinv.edges_reach e hold
                · exact ⟨hmtr_nxt, currPrefix, rfl, hcurr⟩
            · refine ⟨isStrictlySortedPrio_append_single hinv.sorted nxt (currPrefix ++ [t]),
                Nat.succ_le_of_lt (Nat.lt_of_not_ge hbud), by simp [hinv.edges_len], ?_, ?_, ?_⟩
              · intro q hq
                rw [List.mem_append, List.mem_singleton] at hq
                rcases hq with hold | rfl
                · exact hinv.queue_reach q hold
                · exact hmtr_nxt
              · intro e he
                rw [List.mem_append, List.mem_singleton] at he
                rcases he with hold | rfl
                · exact hinv.edges_tr e hold
                · exact htr
              · intro e he
                rw [List.mem_append, List.mem_singleton] at he
                rcases he with hold | rfl
                · exact hinv.edges_reach e hold
                · exact ⟨hmtr_nxt, currPrefix, rfl, hcurr⟩
          exact ih _ hinv'

private theorem exploreStep_invariant {init : State} {budget : ℕ}
    (run : ExplorationRun State Tactic) (hinv : E.RunInvariant init budget run) :
    E.RunInvariant init budget (E.exploreStep budget run) := by
  simp only [exploreStep]
  by_cases hbud : budget ≤ run.transitions
  · simp only [hbud, ↓reduceIte]; exact hinv
  · simp only [hbud, ↓reduceIte]
    cases hq : run.queue with
    | nil => simp only [popMinPriority]; exact hinv
    | cons e rest =>
      have hsort : (e :: rest).Pairwise (fun a b ↦ a.priority < b.priority) :=
        hq ▸ hinv.sorted.1
      rw [popMinPriority_eq_head_of_sorted e rest hsort]
      have he_reach : E.toProofStateGraph.lts.MTr init e.pathPrefix e.node :=
        hinv.queue_reach e (hq ▸ List.mem_cons_self)
      have hinv_rest : E.RunInvariant init budget { run with queue := rest } := by
        refine ⟨⟨(List.pairwise_cons.mp hsort).2, fun x hx ↦ hinv.sorted.2 x (hq ▸
            List.mem_cons_of_mem _ hx)⟩, hinv.trans_le, hinv.edges_len,
          fun q hqm ↦ hinv.queue_reach q (hq ▸ List.mem_cons_of_mem _ hqm),
          hinv.edges_tr, hinv.edges_reach⟩
      exact E.expandTactics_invariant he_reach (E.propose e.node) { run with queue := rest }
        hinv_rest

private theorem exploreStates_invariant (budget iters : ℕ) (init : State) :
    E.RunInvariant init budget (E.exploreStates budget iters init) := by
  induction iters with
  | zero => exact E.initRun_invariant init budget
  | succ n ih => exact E.exploreStep_invariant _ ih

/-- Algorithm 1 maintains strictly increasing priorities below `nextIdx`, so its priority queue
operates in exact FIFO / breadth-first order at every iteration (`main.tex:258, 269–305`). -/
theorem exploreStates_sorted_prio (budget iters : ℕ) (init : State) :
    IsStrictlySortedPrio (E.exploreStates budget iters init).queue
      (E.exploreStates budget iters init).nextIdx :=
  (E.exploreStates_invariant budget iters init).sorted

/-- Algorithm 1 respects the transition budget (`200,000` in `main.tex:313`) and records exactly
one edge per executed transition. -/
theorem exploreStates_transitions_le (budget iters : ℕ) (init : State) :
    (E.exploreStates budget iters init).transitions ≤ budget ∧
    (E.exploreStates budget iters init).edges.length =
      (E.exploreStates budget iters init).transitions :=
  ⟨(E.exploreStates_invariant budget iters init).trans_le,
    (E.exploreStates_invariant budget iters init).edges_len⟩

/-- Edge and prefix-path soundness of Algorithm 1 (`main.tex:297–299`): every recorded entry
in `state_dict` is a valid transition of `E.toProofStateGraph` whose recorded prefix witnesses
reachability from `init`. -/
theorem exploreStates_sound_edges (budget iters : ℕ) (init : State)
    {e : EdgeRecord State Tactic} (he : e ∈ (E.exploreStates budget iters init).edges) :
    E.toProofStateGraph.lts.Tr e.parent e.tactic e.target ∧
    E.toProofStateGraph.lts.MTr init e.pathPrefix e.target ∧
    ∃ p, e.pathPrefix = p ++ [e.tactic] ∧ E.toProofStateGraph.lts.MTr init p e.parent := by
  have hinv := E.exploreStates_invariant budget iters init
  exact ⟨hinv.edges_tr e he, (hinv.edges_reach e he).1, (hinv.edges_reach e he).2⟩

/-- Every queued state during Algorithm 1 is reachable from `init` via its recorded prefix. -/
theorem exploreStates_queue_reachable (budget iters : ℕ) (init : State)
    {q : QueueEntry State Tactic} (hq : q ∈ (E.exploreStates budget iters init).queue) :
    E.toProofStateGraph.lts.MTr init q.pathPrefix q.node :=
  (E.exploreStates_invariant budget iters init).queue_reach q hq

private theorem mtr_toProofStateGraph_of_explored {budget iters : ℕ} {init s₁ s₂ : State}
    {π : List Tactic} (hmtr : (E.exploredGraph budget iters init).lts.MTr s₁ π s₂) :
    E.toProofStateGraph.lts.MTr s₁ π s₂ := by
  induction hmtr with
  | refl => exact .refl
  | stepL htr _ ih =>
    rcases htr with ⟨_, e, he, rfl, rfl, rfl⟩
    exact .stepL (E.exploreStates_sound_edges budget iters init he).1 ih

/-- Soundness of generated theorems and proofs (§1 `main.tex:64`, §3.4 `main.tex:254–299`):
every proof extracted from the subgraph explored by Algorithm 1 is a valid proof in the true
Lean state transition graph `E.toProofStateGraph`. -/
theorem exploredGraph_hasProof_sound (budget iters : ℕ) (init s : State) (π : List Tactic)
    (hπ : (E.exploredGraph budget iters init).HasProof s π) :
    E.toProofStateGraph.HasProof s π := by
  rw [ProofStateGraph.hasProof_iff] at hπ ⊢
  rcases hπ with ⟨sf, hmtr, hfin⟩
  rw [E.exploredGraph_isFinished_iff] at hfin
  exact ⟨sf, E.mtr_toProofStateGraph_of_explored hmtr, E.toProofStateGraph_isFinished_iff.mpr hfin⟩

/-- Every state included in the depth-`k` dataset constructed from Algorithm 1's explored graph
genuinely belongs to the true depth-`k` dataset of `E.toProofStateGraph` (`main.tex:313`). -/
theorem exploredGraph_inDataset_sound (budget iters k : ℕ) (init s : State)
    (hs : (E.exploredGraph budget iters init).InDataset k s) :
    E.toProofStateGraph.InDataset k s := by
  rw [ProofStateGraph.inDataset_iff, ProofStateGraph.hasProofWithin_iff] at hs ⊢
  rcases hs with ⟨π, hπ, hlen⟩
  exact ⟨π, E.exploredGraph_hasProof_sound budget iters init s π hπ, hlen⟩

/-- Proof distance in the true state transition graph is bounded above by proof distance in the
explored subgraph. -/
theorem proofDistance_le_explored (budget iters : ℕ) (init s : State) :
    E.toProofStateGraph.proofDistance s ≤ (E.exploredGraph budget iters init).proofDistance s := by
  rw [ProofStateGraph.le_proofDistance_iff]
  intro π hπ
  exact E.toProofStateGraph.proofDistance_le_length
    (E.exploredGraph_hasProof_sound budget iters init s π hπ)

/-! ### Connection to `CslibFrontier.Algorithms.Reachability.BreadthFirst` -/

/-- The list of one-step successors generated by `E.propose` from `s` (empty when `s` is
`ProofFinished`), connecting `TacticEngine` to `Cslib.Reachability.search`. -/
@[expose] def proposedSucc (s : State) : List State :=
  if E.isFinished s then [] else (E.propose s).filterMap (E.applyTactic s)

private theorem canReach_of_reflTransGen_proposedSucc {init s : State}
    (h : Relation.ReflTransGen (fun b c ↦ c ∈ E.proposedSucc b) init s) :
    E.toProofStateGraph.lts.CanReach init s := by
  induction h with
  | refl => exact Cslib.LTS.CanReach.refl E.toProofStateGraph.lts init
  | @tail b c _ hstep ih =>
    rcases ih with ⟨π, hmtr⟩
    simp only [proposedSucc] at hstep
    by_cases hfin : E.isFinished b = true
    · simp only [hfin, ↓reduceIte, List.not_mem_nil] at hstep
    · have hnf : E.isFinished b = false := Bool.eq_false_iff.mpr hfin
      simp only [hnf, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap] at hstep
      rcases hstep with ⟨t, _, happ⟩
      exact ⟨π ++ [t], hmtr.stepR E.toProofStateGraph.lts ⟨hnf, happ⟩⟩

private theorem reflTransGen_proposedSucc_of_mtr
    (hcomp : ∀ s t s', E.toProofStateGraph.lts.Tr s t s' → t ∈ E.propose s)
    {init s : State} {π : List Tactic} (hmtr : E.toProofStateGraph.lts.MTr init π s) :
    Relation.ReflTransGen (fun b c ↦ c ∈ E.proposedSucc b) init s := by
  induction hmtr with
  | refl => exact .refl
  | @stepL s₁ t s₂ π' s₃ htr _ ih =>
    have hstep : s₂ ∈ E.proposedSucc s₁ := by
      simp only [proposedSucc, htr.1, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap]
      exact ⟨t, hcomp s₁ t s₂ htr, htr.2⟩
    exact Relation.ReflTransGen.head hstep ih

/-- Breadth-first reachability soundness via `Cslib.Reachability.search`
(`CslibFrontier.Algorithms.Reachability.BreadthFirst`): every state discovered by `rounds`
rounds of BFS over `E.proposedSucc` is reachable from `init` in `E.toProofStateGraph`. -/
theorem canReach_of_mem_bfs_search [DecidableEq State] {rounds : ℕ} {init s : State}
    (hs : s ∈ Cslib.Reachability.search E.proposedSucc rounds init) :
    E.toProofStateGraph.lts.CanReach init s :=
  E.canReach_of_reflTransGen_proposedSucc (Cslib.Reachability.reflTransGen_of_mem_search hs)

/-- Breadth-first reachability completeness on finite reachable components via
`Cslib.Reachability.mem_search_iff`: when `E.propose` includes every applicable tactic and at
most `bound ≤ rounds` distinct states are reachable from `init`, `Cslib.Reachability.search`
discovers the exact reachable component of `init` in `E.toProofStateGraph`. -/
theorem mem_bfs_search_iff_canReach_of_complete [DecidableEq State] {rounds bound : ℕ}
    {init s : State}
    (hcomp : ∀ u t v, E.toProofStateGraph.lts.Tr u t v → t ∈ E.propose u)
    (hbound : ∀ l : List State, l.Nodup →
      (∀ b ∈ l, E.toProofStateGraph.lts.CanReach init b) → l.length ≤ bound)
    (hrounds : bound ≤ rounds) :
    s ∈ Cslib.Reachability.search E.proposedSucc rounds init ↔
      E.toProofStateGraph.lts.CanReach init s := by
  have hbound' : ∀ l : List State, l.Nodup →
      (∀ b ∈ l, Relation.ReflTransGen (fun b c ↦ c ∈ E.proposedSucc b) init b) →
      l.length ≤ bound := fun l hnd hreach ↦
    hbound l hnd fun b hb ↦ E.canReach_of_reflTransGen_proposedSucc (hreach b hb)
  rw [Cslib.Reachability.mem_search_iff hbound' hrounds]
  exact ⟨E.canReach_of_reflTransGen_proposedSucc, fun ⟨_, hmtr⟩ ↦
    E.reflTransGen_proposedSucc_of_mtr hcomp hmtr⟩

end TacticEngine

/-! ### Cycle behavior motivating the transition budget (`main.tex:313`) -/

/-- A minimal 2-state cyclic tactic engine (`false ↔ true` under a single involutive tactic,
modeling repeated `rw [mul_comm]` or `rw [← one_mul]` / `rw [one_mul]`), with no finished
states. -/
@[expose] def twoStateCycleEngine : TacticEngine Bool Unit where
  applyTactic := fun b _ ↦ some (!b)
  isFinished := fun _ ↦ false
  propose := fun _ ↦ [()]
  tacticLen := fun _ ↦ 1

private theorem twoStateCycle_step (budget k : ℕ) (hk : k ≤ budget) :
    ∃ (b : Bool) (pfx : List Unit),
      (twoStateCycleEngine.exploreStates budget k false).queue = [⟨k, b, pfx⟩] ∧
      (twoStateCycleEngine.exploreStates budget k false).nextIdx = k + 1 ∧
      (twoStateCycleEngine.exploreStates budget k false).transitions = k := by
  induction k with
  | zero => exact ⟨false, [], rfl, rfl, rfl⟩
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨b, pfx, hq, hidx, htr⟩
    have hlt : ¬ budget ≤ k := by omega
    have hrun_eq : twoStateCycleEngine.exploreStates budget k false =
        ⟨[⟨k, b, pfx⟩], k + 1, (twoStateCycleEngine.exploreStates budget k false).edges, k⟩ := by
      cases h : twoStateCycleEngine.exploreStates budget k false
      simp only [h] at hq hidx htr
      subst hq hidx
      exact congrArg (ExplorationRun.mk _ _ _) htr
    have hstep :
        twoStateCycleEngine.exploreStates budget (k + 1) false =
          { queue := [⟨k + 1, !b, pfx ++ [()]⟩]
            nextIdx := k + 2
            edges := (twoStateCycleEngine.exploreStates budget k false).edges ++
              [⟨b, (), !b, pfx ++ [()]⟩]
            transitions := k + 1 } := by
      rw [TacticEngine.exploreStates, hrun_eq]
      simp only [TacticEngine.exploreStep, hlt, ↓reduceIte, popMinPriority,
        TacticEngine.expandTactics, twoStateCycleEngine, Bool.false_eq_true, List.nil_append]
    exact ⟨!b, pfx ++ [()], by rw [hstep], by rw [hstep], by rw [hstep]⟩

/-- Without a visited-state check, Algorithm 1 (`main.tex:301–305`) continually enqueues
revisited states on a 2-state cycle and exhausts the full transition budget `budget`
(`main.tex:313`). -/
theorem exploreStates_cycle_revisits (budget : ℕ) :
    (twoStateCycleEngine.exploreStates budget budget false).transitions = budget ∧
    (twoStateCycleEngine.exploreStates budget budget false).queue.length = 1 := by
  rcases twoStateCycle_step budget budget le_rfl with ⟨b, pfx, hq, _, htr⟩
  exact ⟨htr, by simp [hq]⟩

end Papers.arxiv_2503_04772
