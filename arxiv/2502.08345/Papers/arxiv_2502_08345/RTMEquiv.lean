module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jos C. M. Baeten, Bas Luttik, "The Queue
   Automaton Revisited", arXiv:2502.08345, https://arxiv.org/abs/2502.08345. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08345.RTM

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Queue Automata to RTMs, Theorem 3, Corollary 1, and Definition 12

This module completes Section 4 of Baeten and Luttik, *The Queue Automaton Revisited*
(`arXiv:2502.08345`), establishing Direction 2 of Theorem 3, full Theorem 3, Corollary 1, and
Definition 12 (function computation by deterministic queue automata).

## Main definitions

- `IOAction`, `IOAction.inputSeq`, `IOAction.outputSeq`: input/output action alphabet (Def. 12).
- `QueueAutomaton.PerformsComputation`, `QueueAutomaton.ComputesFunction`: deterministic queue
  automaton computations and computed functions (Definition 12).

## Main results

- `QueueAutomaton.exists_rtm_branchingBisim`: Theorem 3 (Direction 2) — every queue automaton has
  a branching-bisimilar reactive Turing machine.
- `isExecutable_iff_isQueueAutomatonProcess`: Theorem 3 — a process is executable iff it is the
  process of a queue automaton.
- `isComputableLanguage_iff_isQueueAutomatonLanguage` and `corollary1_executable_and_computable`:
  Corollary 1 — executable processes and computable languages coincide with those of queue automata.
-/

public section

namespace Papers.arxiv_2502_08345

universe u v

private theorem listBlank_mk_append_none' {D : Type u} (l : List (Option D)) :
    Turing.ListBlank.mk (l ++ [none]) = Turing.ListBlank.mk l := by
  exact (Quotient.sound' (Or.inl ⟨1, rfl⟩)).symm

/-! ## Theorem 3 (Direction 2): Every Queue Automaton has a branching-bisimilar RTM -/

namespace QueueAutomaton

/-- Encode a queue `q : List D` on a Turing tape: `[] ↦ □̌`, `δ ++ [d] ↦ □ δ ď □`. -/
private def queueToTape {D : Type u} (q : List D) : Turing.Tape (Option D) :=
  match q.reverse with
  | [] => default
  | d :: r => ⟨some d, Turing.ListBlank.mk (r.map some), Turing.ListBlank.mk []⟩

/-- Left-scanning intermediate tape for `scanLeft`: `leftScanTape l r` has `r` (non-empty) to the
right of the head and `l` ending at the head (or `none` if `l = []`). -/
private def leftScanTape {D : Type u} (l r : List D) : Turing.Tape (Option D) :=
  match l.reverse with
  | [] => ⟨none, Turing.ListBlank.mk [], Turing.ListBlank.mk (r.map some)⟩
  | x :: l' => ⟨some x, Turing.ListBlank.mk (l'.map some), Turing.ListBlank.mk (r.map some)⟩

/-- Right-scanning intermediate tape for `scanRight`: `rightScanTape l r` has `l` (non-empty) to
the left of the head and `r` starting at the head (or `none` if `r = []`). -/
private def rightScanTape {D : Type u} (l r : List D) : Turing.Tape (Option D) :=
  match r with
  | [] => ⟨none, Turing.ListBlank.mk (l.reverse.map some), Turing.ListBlank.mk []⟩
  | x :: r' => ⟨some x, Turing.ListBlank.mk (l.reverse.map some), Turing.ListBlank.mk (r'.map some)⟩

private theorem queueToTape_nil {D : Type u} : queueToTape ([] : List D) = default := rfl

private theorem queueToTape_append_singleton {D : Type u} (δ : List D) (d : D) :
    queueToTape (δ ++ [d]) =
      ⟨some d, Turing.ListBlank.mk (δ.reverse.map some), Turing.ListBlank.mk []⟩ := by
  simp [queueToTape]

private theorem queueToTape_write_none_move_left {D : Type u} (δ : List D) (d : D) :
    ((queueToTape (δ ++ [d])).write none).move .left = queueToTape δ := by
  rw [queueToTape_append_singleton]
  cases δ using List.reverseRecOn with
  | nil =>
    change Turing.Tape.mk none (Turing.ListBlank.mk []) (Turing.ListBlank.mk [none]) =
      Turing.Tape.mk none (Turing.ListBlank.mk []) (Turing.ListBlank.mk [])
    congr 1
    simpa using listBlank_mk_append_none' ([] : List (Option D))
  | append_singleton δ' x =>
    rw [queueToTape_append_singleton]
    simp only [Turing.Tape.write, Turing.Tape.move, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, Turing.ListBlank.head_mk, Turing.ListBlank.tail_mk,
      Turing.ListBlank.cons_mk, List.headI_cons, List.tail_cons]
    congr 1
    simpa using listBlank_mk_append_none' ([] : List (Option D))

private theorem default_write_none_move_left {D : Type u} :
    ((default : Turing.Tape (Option D)).write none).move .left = default := by
  change Turing.Tape.mk none (Turing.ListBlank.mk []) (Turing.ListBlank.mk [none]) =
    Turing.Tape.mk none (Turing.ListBlank.mk []) (Turing.ListBlank.mk [])
  congr 1
  simpa using listBlank_mk_append_none' ([] : List (Option D))

private theorem leftScanTape_move_left {D : Type u} (l' : List D) (x : D) (r : List D) :
    ((leftScanTape (l' ++ [x]) r).write (some x)).move .left = leftScanTape l' (x :: r) := by
  simp only [leftScanTape, List.reverse_append, List.reverse_singleton, List.singleton_append,
    Turing.Tape.write, Turing.Tape.move]
  cases h : l'.reverse with
  | nil =>
    simp [Turing.ListBlank.head_mk, Turing.ListBlank.tail_mk, Turing.ListBlank.cons_mk]
    rfl
  | cons y rest =>
    simp [Turing.ListBlank.head_mk, Turing.ListBlank.tail_mk, Turing.ListBlank.cons_mk]

private theorem leftScanTape_nil_write_move_right {D : Type u} (d : D) (r : List D) :
    ((leftScanTape [] r).write (some d)).move .right = rightScanTape [d] r := by
  cases r with
  | nil =>
    simp [leftScanTape, rightScanTape, Turing.Tape.write, Turing.Tape.move]
    rfl
  | cons x r' =>
    simp [leftScanTape, rightScanTape, Turing.Tape.write, Turing.Tape.move]

private theorem rightScanTape_move_right {D : Type u} (l : List D) (x : D) (r' : List D) :
    ((rightScanTape l (x :: r')).write (some x)).move .right = rightScanTape (l ++ [x]) r' := by
  cases r' with
  | nil =>
    simp [rightScanTape, Turing.Tape.write, Turing.Tape.move]
    rfl
  | cons y r'' =>
    simp [rightScanTape, Turing.Tape.write, Turing.Tape.move]

private theorem rightScanTape_nil_move_left {D : Type u} (l' : List D) (y : D) :
    ((rightScanTape (l' ++ [y]) []).write none).move .left = queueToTape (l' ++ [y]) := by
  rw [queueToTape_append_singleton]
  simp only [rightScanTape, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons, Turing.Tape.write, Turing.Tape.move, Turing.ListBlank.head_mk,
    Turing.ListBlank.tail_mk, Turing.ListBlank.cons_mk, List.headI_cons, List.tail_cons]
  congr 1
  simpa using listBlank_mk_append_none' ([] : List (Option D))

/-- Control state space for simulating a normal-form QA by an RTM (Theorem 3, Direction 2). -/
private inductive QARTMState (S : Type u) (K : ℕ) : Type u where
  | main (s : S) : QARTMState S K
  | scanRight (k : Fin K) : QARTMState S K
  | scanLeft (k : Fin K) : QARTMState S K

private instance instFiniteQARTMState {S : Type u} [Finite S] {K : ℕ} :
    Finite (QARTMState S K) := by
  let FK := ULift.{u, 0} (Fin K)
  let f : S ⊕ FK ⊕ FK → QARTMState S K := fun
    | .inl s => .main s
    | .inr (.inl k) => .scanRight k.down
    | .inr (.inr k) => .scanLeft k.down
  exact Finite.of_surjective f fun
    | .main s => ⟨.inl s, rfl⟩
    | .scanRight k => ⟨.inr (.inl ⟨k⟩), rfl⟩
    | .scanLeft k => ⟨.inr (.inr ⟨k⟩), rfl⟩

/-- Normal-form queue automaton to RTM construction (Theorem 3, Direction 2). -/
private theorem exists_rtm_branchingBisim_of_normalForm {A : Type v}
    (Q : QueueAutomaton.{u, v} A) (hNF : Q.IsNormalForm) :
    ∃ M : ReactiveTuringMachine.{u, v} A, Q.toProcessGraph.BranchingBisim M.toProcessGraph := by
  classical
  have := Q.stateFinite
  have := Q.dataFinite
  have := Q.stateNonempty
  have := Q.dataNonempty
  let tFinset : Finset (QATransition Q.State A Q.Data) := Q.transitions_finite.toFinset
  let K : ℕ := Fintype.card { u // u ∈ tFinset }
  let e : { u // u ∈ tFinset } ≃ Fin K := Fintype.equivFin { u // u ∈ tFinset }
  let getTr (k : Fin K) : QATransition Q.State A Q.Data := (e.symm k).1
  have hgetTr_mem (k : Fin K) : getTr k ∈ Q.transitions :=
    Q.transitions_finite.mem_toFinset.mp (e.symm k).2
  let State' := QARTMState Q.State K
  let TDeqElem : Set (RTMTransition State' A Q.Data) :=
    { tr | ∃ (k : Fin K) (d : Q.Data), (getTr k).head = .elem d ∧ (getTr k).enq = [] ∧
      tr = ⟨.main (getTr k).src, (getTr k).act, some d, none, .left, .main (getTr k).dst⟩ }
  let TDeqEmpty : Set (RTMTransition State' A Q.Data) :=
    { tr | ∃ k : Fin K, (getTr k).head = .empty ∧ (getTr k).enq = [] ∧
      tr = ⟨.main (getTr k).src, (getTr k).act, none, none, .left, .main (getTr k).dst⟩ }
  let TEnqEmpty : Set (RTMTransition State' A Q.Data) :=
    { tr | ∃ (k : Fin K) (d : Q.Data), (getTr k).head = .any ∧ (getTr k).enq = [d] ∧
      tr = ⟨.main (getTr k).src, (getTr k).act, none, some d, .right, .scanRight k⟩ }
  let TEnqNonempty : Set (RTMTransition State' A Q.Data) :=
    { tr | ∃ (k : Fin K) (d x : Q.Data), (getTr k).head = .any ∧ (getTr k).enq = [d] ∧
      tr = ⟨.main (getTr k).src, (getTr k).act, some x, some x, .left, .scanLeft k⟩ }
  let TLeftLoop : Set (RTMTransition State' A Q.Data) :=
    { tr | ∃ (k : Fin K) (d x : Q.Data), (getTr k).head = .any ∧ (getTr k).enq = [d] ∧
      tr = ⟨.scanLeft k, .tau, some x, some x, .left, .scanLeft k⟩ }
  let TLeftWrite : Set (RTMTransition State' A Q.Data) :=
    { tr | ∃ (k : Fin K) (d : Q.Data), (getTr k).head = .any ∧ (getTr k).enq = [d] ∧
      tr = ⟨.scanLeft k, .tau, none, some d, .right, .scanRight k⟩ }
  let TRightLoop : Set (RTMTransition State' A Q.Data) :=
    { tr | ∃ (k : Fin K) (d x : Q.Data), (getTr k).head = .any ∧ (getTr k).enq = [d] ∧
      tr = ⟨.scanRight k, .tau, some x, some x, .right, .scanRight k⟩ }
  let TRightDone : Set (RTMTransition State' A Q.Data) :=
    { tr | ∃ (k : Fin K) (d : Q.Data), (getTr k).head = .any ∧ (getTr k).enq = [d] ∧
      tr = ⟨.scanRight k, .tau, none, none, .left, .main (getTr k).dst⟩ }
  let T' : Set (RTMTransition State' A Q.Data) :=
    TDeqElem ∪ TDeqEmpty ∪ TEnqEmpty ∪ TEnqNonempty ∪
    TLeftLoop ∪ TLeftWrite ∪ TRightLoop ∪ TRightDone
  let M : ReactiveTuringMachine.{u, v} A :=
    { State := State'
      Data := Q.Data
      stateFinite := inferInstance
      stateNonempty := ⟨.main Q.init⟩
      actFinite := Q.actFinite
      actNonempty := Q.actNonempty
      dataFinite := Q.dataFinite
      dataNonempty := Q.dataNonempty
      transitions := T'
      init := .main Q.init
      final := fun s ↦ match s with | .main x => Q.final x | _ => False }
  let Sync : (Q.State × List Q.Data) → (State' × Turing.Tape (Option Q.Data)) → Prop :=
    fun p p' ↦ p'.1 = .main p.1 ∧ p'.2 = queueToTape p.2
  let Trans : (Q.State × List Q.Data) → (State' × Turing.Tape (Option Q.Data)) → Prop :=
    fun p p' ↦
      (∃ (k : Fin K) (d : Q.Data) (l r : List Q.Data),
        (getTr k).head = .any ∧ (getTr k).enq = [d] ∧ r ≠ [] ∧
        p.1 = (getTr k).dst ∧ p.2 = d :: (l ++ r) ∧
        p'.1 = .scanLeft k ∧ p'.2 = leftScanTape l r) ∨
      (∃ (k : Fin K) (d : Q.Data) (l r : List Q.Data),
        (getTr k).head = .any ∧ (getTr k).enq = [d] ∧ l ≠ [] ∧
        p.1 = (getTr k).dst ∧ p.2 = l ++ r ∧
        p'.1 = .scanRight k ∧ p'.2 = rightScanTape l r)
  have hconv_right : ∀ (k : Fin K) (d : Q.Data) (l r : List Q.Data),
      (getTr k).head = .any → (getTr k).enq = [d] → l ≠ [] →
      M.toProcessGraph.lts.TauSteps (.scanRight k, rightScanTape l r)
        (.main (getTr k).dst, queueToTape (l ++ r)) := by
    intro k d l r hkany hkenq hl
    induction r generalizing l with
    | nil =>
      cases l using List.reverseRecOn with
      | nil => exact False.elim (hl rfl)
      | append_singleton l' y =>
        refine .single _ ⟨⟨.scanRight k, .tau, none, none, .left, .main (getTr k).dst⟩,
          Or.inr ⟨k, d, hkany, hkenq, rfl⟩, rfl, rfl, rfl, rfl, ?_⟩
        simpa using (rightScanTape_nil_move_left l' y).symm
    | cons x r' ih =>
      have hst : M.toProcessGraph.lts.Tr (.scanRight k, rightScanTape l (x :: r'))
          .tau (.scanRight k, rightScanTape (l ++ [x]) r') := by
        refine ⟨⟨.scanRight k, .tau, some x, some x, .right, .scanRight k⟩,
          Or.inl (Or.inr ⟨k, d, x, hkany, hkenq, rfl⟩), rfl, rfl, rfl, rfl,
          (rightScanTape_move_right l x r').symm⟩
      simpa [List.append_assoc] using (ih (l ++ [x]) (by simp)).head _ hst
  refine ⟨M, ProcessGraph.BranchingBisim.of_het
    (IsBranchingBisimHet.of_synced Sync Trans ?_ ?_ ?_ ?_ ?_ ?_) (Or.inl ⟨rfl, rfl⟩)⟩
  · -- hsync_fwd
    rintro ⟨s, q⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ a ⟨t, q'⟩ ⟨u, hu, rfl, rfl, rfl, hsq⟩
    let k : Fin K := e ⟨u, Q.transitions_finite.mem_toFinset.mpr hu⟩
    have hk : getTr k = u := by simp [getTr, k]
    rcases hNF u hu with ⟨hany, d, henq⟩ | ⟨henq, hemp | ⟨d, helem⟩⟩
    · rw [hany, henq, stepQueue_any_iff] at hsq; rcases hsq with rfl
      cases q using List.reverseRecOn with
      | nil =>
        refine ⟨(.scanRight k, rightScanTape [d] []),
          ⟨⟨.main u.src, u.act, none, some d, .right, .scanRight k⟩,
            Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              ⟨k, d, by rw [hk, hany], by rw [hk, henq], by simp [hk]⟩))))),
            rfl, rfl, rfl, rfl, ?_⟩,
          Or.inr (Or.inr ⟨k, d, [d], [], by rw [hk, hany], by rw [hk, henq], by simp,
            by rw [hk], by simp, rfl, rfl⟩)⟩
        exact (leftScanTape_nil_write_move_right d []).symm
      | append_singleton δ x =>
        refine ⟨(.scanLeft k, leftScanTape δ [x]),
          ⟨⟨.main u.src, u.act, some x, some x, .left, .scanLeft k⟩,
            Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              ⟨k, d, x, by rw [hk, hany], by rw [hk, henq], by simp [hk]⟩)))),
            rfl, rfl, rfl, by simp [queueToTape_append_singleton], ?_⟩,
          Or.inr (Or.inl ⟨k, d, δ, [x], by rw [hk, hany], by rw [hk, henq], by simp,
            by rw [hk], by simp, rfl, rfl⟩)⟩
        rw [queueToTape_append_singleton]
        cases hδ : δ.reverse with
        | nil =>
          simp [leftScanTape, hδ, Turing.Tape.write, Turing.Tape.move]; rfl
        | cons y rest =>
          simp [leftScanTape, hδ, Turing.Tape.write, Turing.Tape.move]
    · rw [hemp, henq, stepQueue_empty_iff] at hsq; rcases hsq with ⟨rfl, rfl⟩
      refine ⟨(.main u.dst, default),
        ⟨⟨.main u.src, u.act, none, none, .left, .main u.dst⟩,
          Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            ⟨k, by rw [hk, hemp], by rw [hk, henq], by simp [hk]⟩)))))),
          rfl, rfl, rfl, rfl, default_write_none_move_left.symm⟩,
        Or.inl ⟨rfl, rfl⟩⟩
    · rw [helem, henq, stepQueue_elem_iff] at hsq
      rcases hsq with ⟨ζ, rfl, hq'⟩
      simp only [List.nil_append] at hq'; subst q'
      refine ⟨(.main u.dst, queueToTape ζ),
        ⟨⟨.main u.src, u.act, some d, none, .left, .main u.dst⟩,
          Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            ⟨k, d, by rw [hk, helem], by rw [hk, henq], by simp [hk]⟩)))))),
          rfl, rfl, rfl, by simp [queueToTape_append_singleton],
          (queueToTape_write_none_move_left ζ d).symm⟩,
        Or.inl ⟨rfl, rfl⟩⟩
  · -- hsync_bwd
    rintro ⟨s, q⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ a ⟨s', T'⟩ ⟨tr, htr, hsrc, hact, hdst, hhd, rfl⟩
    rcases htr with (((((((h | h) | h) | h) | h) | h) | h) | h)
    · rcases h with ⟨k, d, hkel, hkenq, rfl⟩
      rcases QARTMState.main.inj hsrc with rfl; rcases hact with rfl; rcases hdst with rfl
      cases q using List.reverseRecOn with
      | nil => simp [queueToTape] at hhd
      | append_singleton ζ x =>
        rw [queueToTape_append_singleton] at hhd
        have hx : x = d := Option.some.inj hhd; subst x
        exact Or.inl ⟨((getTr k).dst, ζ),
          ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl, by simp [hkel, hkenq, stepQueue_elem_iff]⟩,
          Or.inl ⟨rfl, queueToTape_write_none_move_left ζ d⟩⟩
    · rcases h with ⟨k, hkemp, hkenq, rfl⟩
      rcases QARTMState.main.inj hsrc with rfl; rcases hact with rfl; rcases hdst with rfl
      cases q using List.reverseRecOn with
      | nil =>
        exact Or.inl ⟨((getTr k).dst, []),
          ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl, by simp [hkemp, hkenq, stepQueue_empty_iff]⟩,
          Or.inl ⟨rfl, default_write_none_move_left⟩⟩
      | append_singleton ζ x =>
        rw [queueToTape_append_singleton] at hhd; cases hhd
    · rcases h with ⟨k, d, hkany, hkenq, rfl⟩
      rcases QARTMState.main.inj hsrc with rfl; rcases hact with rfl; rcases hdst with rfl
      cases q using List.reverseRecOn with
      | nil =>
        refine Or.inl ⟨((getTr k).dst, [d]),
          ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl, by simp [hkany, hkenq, stepQueue_any_iff]⟩,
          Or.inr (Or.inr ⟨k, d, [d], [], hkany, hkenq, by simp, rfl, by simp, rfl, ?_⟩)⟩
        exact leftScanTape_nil_write_move_right d []
      | append_singleton ζ x =>
        rw [queueToTape_append_singleton] at hhd; cases hhd
    · rcases h with ⟨k, d, x, hkany, hkenq, rfl⟩
      rcases QARTMState.main.inj hsrc with rfl; rcases hact with rfl; rcases hdst with rfl
      cases q using List.reverseRecOn with
      | nil => simp [queueToTape] at hhd
      | append_singleton ζ y =>
        rw [queueToTape_append_singleton] at hhd
        have hy : y = x := Option.some.inj hhd; subst y
        refine Or.inl ⟨((getTr k).dst, d :: (ζ ++ [x])),
          ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl,
            by simp [hkany, hkenq, stepQueue_any_iff]⟩,
          Or.inr (Or.inl ⟨k, d, ζ, [x], hkany, hkenq, by simp, rfl, rfl, rfl, ?_⟩)⟩
        rw [queueToTape_append_singleton]
        cases hζ : ζ.reverse with
        | nil => simp [leftScanTape, hζ, Turing.Tape.write, Turing.Tape.move]; rfl
        | cons z rest => simp [leftScanTape, hζ, Turing.Tape.write, Turing.Tape.move]
    · rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
  · -- hsync_term
    rintro ⟨s, q⟩ ⟨_, _⟩ ⟨rfl, _⟩; rfl
  · -- htrans_not_term
    rintro ⟨t, q⟩ ⟨_, _⟩ (⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩) ht <;> exact ht
  · -- htrans_bwd
    rintro ⟨t, q⟩ ⟨_, _⟩ ht a ⟨s', T'⟩ ⟨tr, htr, hsrc, hact, hdst, hhd, rfl⟩
    rcases ht with ⟨k, d, l, r, hkany, hkenq, hr, rfl, rfl, rfl, rfl⟩ |
      ⟨k, d, l, r, hkany, hkenq, hl, rfl, rfl, rfl, rfl⟩
    · -- scanLeft
      rcases htr with (((((((h | h) | h) | h) | h) | h) | h) | h)
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨k', d', x, _, _, rfl⟩
        have hk' : k' = k := QARTMState.scanLeft.inj hsrc; subst k'
        rcases hact with rfl; rcases hdst with rfl
        cases l using List.reverseRecOn with
        | nil => simp [leftScanTape] at hhd
        | append_singleton l' y =>
          simp only [leftScanTape, List.reverse_append, List.reverse_singleton,
            List.singleton_append] at hhd
          have hy : y = x := Option.some.inj hhd; subst y
          exact ⟨rfl, Or.inr (Or.inl ⟨k, d, l', x :: r, hkany, hkenq, by simp, rfl,
            by simp [List.append_assoc], rfl, leftScanTape_move_left l' x r⟩)⟩
      · rcases h with ⟨k', d', _, hkenq', rfl⟩
        have hk' : k' = k := QARTMState.scanLeft.inj hsrc; subst k'
        rcases hact with rfl; rcases hdst with rfl
        have hd' : d' = d := (List.cons.inj (hkenq'.symm.trans hkenq)).1; subst d'
        cases l using List.reverseRecOn with
        | nil =>
          exact ⟨rfl, Or.inr (Or.inr ⟨k, d, [d], r, hkany, hkenq, by simp, rfl, by simp, rfl,
            leftScanTape_nil_write_move_right d r⟩)⟩
        | append_singleton l' y =>
          simp only [leftScanTape, List.reverse_append, List.reverse_singleton,
            List.singleton_append] at hhd
          cases hhd
      · rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
    · -- scanRight
      rcases htr with (((((((h | h) | h) | h) | h) | h) | h) | h)
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨k', d', x, _, _, rfl⟩
        have hk' : k' = k := QARTMState.scanRight.inj hsrc; subst k'
        rcases hact with rfl; rcases hdst with rfl
        cases r with
        | nil => simp [rightScanTape] at hhd
        | cons y r' =>
          simp only [rightScanTape] at hhd
          have hy : y = x := Option.some.inj hhd; subst y
          exact ⟨rfl, Or.inr (Or.inr ⟨k, d, l ++ [x], r', hkany, hkenq, by simp, rfl,
            by simp [List.append_assoc], rfl, rightScanTape_move_right l x r'⟩)⟩
      · rcases h with ⟨k', d', _, _, rfl⟩
        have hk' : k' = k := QARTMState.scanRight.inj hsrc; subst k'
        rcases hact with rfl; rcases hdst with rfl
        cases r with
        | nil =>
          cases l using List.reverseRecOn with
          | nil => exact False.elim (hl rfl)
          | append_singleton l' y =>
            exact ⟨rfl, Or.inl ⟨rfl, by simpa using rightScanTape_nil_move_left l' y⟩⟩
        | cons y r' => simp [rightScanTape] at hhd
  · -- htrans_conv
    rintro ⟨t, q⟩ ⟨_, _⟩ ht
    rcases ht with ⟨k, d, l, r, hkany, hkenq, hr, rfl, rfl, rfl, rfl⟩ |
      ⟨k, d, l, r, hkany, hkenq, hl, rfl, rfl, rfl, rfl⟩
    · refine ⟨(.main (getTr k).dst, queueToTape (d :: (l ++ r))), ?_, ⟨rfl, rfl⟩⟩
      change M.toProcessGraph.lts.TauSteps _ _
      induction l using List.reverseRecOn generalizing r with
      | nil =>
        have hst : M.toProcessGraph.lts.Tr (.scanLeft k, leftScanTape [] r)
            .tau (.scanRight k, rightScanTape [d] r) := by
          refine ⟨⟨.scanLeft k, .tau, none, some d, .right, .scanRight k⟩,
            Or.inl (Or.inl (Or.inr ⟨k, d, hkany, hkenq, rfl⟩)), rfl, rfl, rfl, rfl,
            (leftScanTape_nil_write_move_right d r).symm⟩
        simpa using (hconv_right k d [d] r hkany hkenq (by simp)).head _ hst
      | append_singleton l' x ih =>
        have hst : M.toProcessGraph.lts.Tr (.scanLeft k, leftScanTape (l' ++ [x]) r)
            .tau (.scanLeft k, leftScanTape l' (x :: r)) := by
          refine ⟨⟨.scanLeft k, .tau, some x, some x, .left, .scanLeft k⟩,
            Or.inl (Or.inl (Or.inl (Or.inr ⟨k, d, x, hkany, hkenq, rfl⟩))), rfl, rfl, rfl,
            by simp [leftScanTape], (leftScanTape_move_left l' x r).symm⟩
        simpa [List.append_assoc] using (ih (x :: r) (by simp)).head _ hst
    · exact ⟨(.main (getTr k).dst, queueToTape (l ++ r)),
        hconv_right k d l r hkany hkenq hl, ⟨rfl, rfl⟩⟩

/-- Theorem 3 (Direction 2): Every queue automaton `Q` has a branching-bisimilar reactive Turing
machine `M`. -/
theorem exists_rtm_branchingBisim {A : Type v} (Q : QueueAutomaton.{u, v} A) :
    ∃ M : ReactiveTuringMachine.{u, v} A, Q.toProcessGraph.BranchingBisim M.toProcessGraph := by
  obtain ⟨Q', hNF, hQQ', _⟩ := Q.exists_normalForm_branchingBisim
  obtain ⟨M, hQ'M⟩ := Q'.exists_rtm_branchingBisim_of_normalForm hNF
  exact ⟨M, hQQ'.trans hQ'M⟩

end QueueAutomaton

/-! ## Theorem 3 and Corollary 1 -/

/-- Theorem 3: A process is executable if and only if it is the process of a queue automaton. -/
theorem isExecutable_iff_isQueueAutomatonProcess {A : Type v} (G : ProcessGraph.{u, v} A) :
    IsExecutable G ↔ IsQueueAutomatonProcess G := by
  constructor
  · rintro ⟨M, hGM⟩
    obtain ⟨Q, hMQ⟩ := M.exists_queueAutomaton_branchingBisim
    exact ⟨Q, hGM.trans hMQ⟩
  · rintro ⟨Q, hGQ⟩
    obtain ⟨M, hQM⟩ := Q.exists_rtm_branchingBisim
    exact ⟨M, hGQ.trans hQM⟩

/-- Corollary 1 (language part): A language is computable if and only if it is the language of a
queue automaton. -/
theorem isComputableLanguage_iff_isQueueAutomatonLanguage {A : Type v} (L : Language A) :
    IsComputableLanguage L ↔ IsQueueAutomatonLanguage L := by
  constructor
  · rintro ⟨M, rfl⟩
    obtain ⟨Q, hMQ⟩ := M.exists_queueAutomaton_branchingBisim
    exact ⟨Q, hMQ.language_eq.symm⟩
  · rintro ⟨Q, rfl⟩
    obtain ⟨M, hQM⟩ := Q.exists_rtm_branchingBisim
    exact ⟨M, hQM.language_eq.symm⟩

/-- Corollary 1: A process is executable iff it is the process of a queue automaton, and a
language is computable iff it is the language of a queue automaton. -/
theorem corollary1_executable_and_computable {A : Type v} (G : ProcessGraph.{u, v} A)
    (L : Language A) :
    (IsExecutable G ↔ IsQueueAutomatonProcess G) ∧
    (IsComputableLanguage L ↔ IsQueueAutomatonLanguage L) :=
  ⟨isExecutable_iff_isQueueAutomatonProcess G,
   isComputableLanguage_iff_isQueueAutomatonLanguage L⟩

/-! ## Definition 12: Computations and computable functions on queue automata -/

/-- Input/output action alphabet over data `D` with designated input port `i` and output port `o`
(Definition 12). -/
inductive IOAction (D : Type u) : Type u where
  /-- Input data element `d` on port `i` (`i?d`). -/
  | inp (d : D) : IOAction D
  /-- Output data element `d` on port `o` (`o!d`). -/
  | out (d : D) : IOAction D
  /-- Output empty-string signal `o!ε` (used e.g. in Example 4). -/
  | outEmpty : IOAction D
  deriving DecidableEq

/-- Extract the input data sequence from a trace of `IOAction`s. -/
@[expose]
def IOAction.inputSeq {D : Type u} : List (IOAction D) → List D
  | [] => []
  | .inp d :: w => d :: inputSeq w
  | .out _ :: w => inputSeq w
  | .outEmpty :: w => inputSeq w

/-- Extract the output data sequence from a trace of `IOAction`s. -/
@[expose]
def IOAction.outputSeq {D : Type u} : List (IOAction D) → List D
  | [] => []
  | .inp _ :: w => outputSeq w
  | .out d :: w => d :: outputSeq w
  | .outEmpty :: w => outputSeq w

/-- A queue automaton over `A` performs a computation relative to input/output projections
`inOf : A → Option I` and `outOf : A → Option (List O)` if its process graph is deterministic
and every action appearing in every accepted word is an input or output action (Definition 12). -/
@[expose]
def QueueAutomaton.PerformsComputation {A : Type v} {I O : Type u}
    (Q : QueueAutomaton.{u, v} A) (inOf : A → Option I) (outOf : A → Option (List O)) : Prop :=
  Q.toProcessGraph.IsDeterministic ∧
  ∀ w ∈ Q.language, ∀ a ∈ w, (inOf a).isSome ∨ (outOf a).isSome

/-- A queue automaton computes `f : List I → List O` on domain `dom ⊆ I*` if it performs a
computation and for every `w ∈ dom`, accepted traces with input `w` exist and all produce output
`f w` (Definition 12). -/
@[expose]
def QueueAutomaton.ComputesFunction {A : Type v} {I O : Type u}
    (Q : QueueAutomaton.{u, v} A) (inOf : A → Option I) (outOf : A → Option (List O))
    (dom : Set (List I)) (f : List I → List O) : Prop :=
  Q.PerformsComputation inOf outOf ∧
  ∀ w ∈ dom,
    (∃ u ∈ Q.language, u.filterMap inOf = w ∧ (u.filterMap outOf).flatten = f w) ∧
    (∀ u ∈ Q.language, u.filterMap inOf = w → (u.filterMap outOf).flatten = f w)

end Papers.arxiv_2502_08345
