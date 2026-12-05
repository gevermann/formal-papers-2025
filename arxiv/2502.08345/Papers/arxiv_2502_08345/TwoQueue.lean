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

public import Papers.arxiv_2502_08345.QueueAutomaton

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Two-Queue Automata and Reduction to One Queue

This module formalizes Definition 9 and Theorem 2 (`2qtoq`) of Section 3 of Baeten and Luttik,
*The Queue Automaton Revisited* (`arXiv:2502.08345`).

## Main definitions

- `TwoQueueTransition`, `TwoQueueAutomaton`, `TwoQueueAutomaton.toProcessGraph`: queue automaton
  with two queues and its process graph (Definition 9).

## Main results

- `TwoQueueAutomaton.exists_oneQueue_branchingBisim`: Theorem 2 (`2qtoq`) — every queue automaton
  with two queues has a branching-bisimilar queue automaton with one queue.
-/

public section

namespace Papers.arxiv_2502_08345

universe u v

/-- A transition `s →^{a[(h₁, h₂) / (enq₁, enq₂)]} t` of a two-queue automaton (Definition 9). -/
@[ext]
structure TwoQueueTransition (S : Type u) (A : Type v) (D : Type u) where
  /-- Source control state. -/
  src : S
  /-- Action label in `𝒜_τ`. -/
  act : ActTau A
  /-- Guard/dequeue for queue 1. -/
  head₁ : QueueHead D
  /-- Guard/dequeue for queue 2. -/
  head₂ : QueueHead D
  /-- Enqueue string for queue 1. -/
  enq₁ : List D
  /-- Enqueue string for queue 2. -/
  enq₂ : List D
  /-- Target control state. -/
  dst : S

/-- A queue automaton with two queues `Q = (𝒮, 𝒜, 𝒟, →, ↑, ↓)` (Definition 9). -/
structure TwoQueueAutomaton (A : Type v) where
  /-- Control state set `𝒮`. -/
  State : Type u
  /-- Data alphabet `𝒟`. -/
  Data : Type u
  /-- `𝒮` is finite. -/
  stateFinite : Finite State
  /-- `𝒮` is non-empty. -/
  stateNonempty : Nonempty State
  /-- `𝒜` is finite. -/
  actFinite : Finite A
  /-- `𝒜` is non-empty. -/
  actNonempty : Nonempty A
  /-- `𝒟` is finite. -/
  dataFinite : Finite Data
  /-- `𝒟` is non-empty. -/
  dataNonempty : Nonempty Data
  /-- Finite transition relation `→`. -/
  transitions : Set (TwoQueueTransition State A Data)
  /-- The transition set is finite. -/
  transitions_finite : transitions.Finite
  /-- Initial control state `↑`. -/
  init : State
  /-- Final (accepting) control states `↓`. -/
  final : State → Prop

namespace TwoQueueAutomaton

variable {A : Type v} (Q : TwoQueueAutomaton.{u, v} A)

/-- The process graph of a two-queue automaton (Definition 9; full configuration space, strongly
bisimilar to its reachable restriction via `ProcessGraph.reachablePart_strongBisim`). -/
@[expose]
def toProcessGraph : ProcessGraph.{u, v} A where
  State := Q.State × List Q.Data × List Q.Data
  lts :=
    { Tr := fun p a p' ↦
        ∃ u ∈ Q.transitions, u.src = p.1 ∧ u.act = a ∧ u.dst = p'.1 ∧
          stepQueue u.head₁ u.enq₁ p.2.1 p'.2.1 ∧
          stepQueue u.head₂ u.enq₂ p.2.2 p'.2.2
      Term := fun p ↦ Q.final p.1 }
  init := (Q.init, [], [])

/-- Transition characterization for `TwoQueueAutomaton.toProcessGraph`. -/
theorem toProcessGraph_tr_iff {p p' : Q.State × List Q.Data × List Q.Data} {a : ActTau A} :
    Q.toProcessGraph.lts.Tr p a p' ↔
      ∃ u ∈ Q.transitions, u.src = p.1 ∧ u.act = a ∧ u.dst = p'.1 ∧
        stepQueue u.head₁ u.enq₁ p.2.1 p'.2.1 ∧
        stepQueue u.head₂ u.enq₂ p.2.2 p'.2.2 := Iff.rfl

/-- Termination characterization for `TwoQueueAutomaton.toProcessGraph`. -/
@[simp]
theorem toProcessGraph_term_iff {p : Q.State × List Q.Data × List Q.Data} :
    Q.toProcessGraph.lts.Term p ↔ Q.final p.1 := Iff.rfl

/-! ## Helpers for head-caching one-queue simulation -/

private def splitRight {D : Type u} : List D → List D × Option D
  | [] => ([], none)
  | [d] => ([], some d)
  | a :: b :: l =>
    let p := splitRight (b :: l)
    (a :: p.1, p.2)

private def joinRight {D : Type u} (r : List D) (h : Option D) : List D :=
  match h with
  | none => []
  | some d => r ++ [d]

private theorem splitRight_append_singleton {D : Type u} (r : List D) (d : D) :
    splitRight (r ++ [d]) = (r, some d) := by
  induction r with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      change (let p := splitRight ((b :: t') ++ [d]); (a :: p.1, p.2)) = (a :: b :: t', some d)
      rw [ih]

private theorem joinRight_splitRight {D : Type u} (l : List D) :
    joinRight (splitRight l).1 (splitRight l).2 = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton r d _ =>
    rw [splitRight_append_singleton]
    rfl

private theorem splitRight_fst_eq_nil_of_snd_none {D : Type u} {l : List D}
    (h : (splitRight l).2 = none) : (splitRight l).1 = [] := by
  cases l using List.reverseRecOn with
  | nil => rfl
  | append_singleton r d =>
    rw [splitRight_append_singleton] at h
    cases h

/-- Data alphabet for the one-queue simulation in Theorem 2: `𝒟 ∪ {⋈, $}`. -/
private inductive TwoQData (D : Type u) : Type u where
  | data (d : D) : TwoQData D
  | sep : TwoQData D
  | dollar : TwoQData D
  deriving DecidableEq

private instance instFiniteTwoQData {D : Type u} [Finite D] : Finite (TwoQData D) := by
  let f : D ⊕ ULift.{u, 0} Bool → TwoQData D := fun
    | .inl d => .data d
    | .inr ⟨false⟩ => .sep
    | .inr ⟨true⟩ => .dollar
  exact Finite.of_surjective f fun
    | .data d => ⟨.inl d, rfl⟩
    | .sep => ⟨.inr ⟨false⟩, rfl⟩
    | .dollar => ⟨.inr ⟨true⟩, rfl⟩

/-- Whether a cached queue head `h : Option D` matches a guard `m : QueueHead D`. -/
private def matchesHead {D : Type u} : QueueHead D → Option D → Prop
  | .empty, none => True
  | .empty, some _ => False
  | .any, _ => True
  | .elem d, some e => d = e
  | .elem _, none => False

/-- State space for the head-caching one-queue automaton simulating a two-queue automaton. -/
private inductive TwoQState (S : Type u) (D : Type u) (K : ℕ) : Type u where
  | init' : TwoQState S D K
  | main (s : S) (h₁ h₂ : Option D) : TwoQState S D K
  | q2Pop (k : Fin K) (h₁ : Option D) : TwoQState S D K
  | q2Copy (k : Fin K) (h₁ h₂' : Option D) : TwoQState S D K
  | q2PutEmpty (k : Fin K) (h₁ : Option D) : TwoQState S D K
  | q1Pop (k : Fin K) (h₂' : Option D) : TwoQState S D K
  | q1Copy (k : Fin K) (h₁' h₂' : Option D) : TwoQState S D K
  | q1PutEmpty (k : Fin K) (h₂' : Option D) : TwoQState S D K

private instance instFiniteTwoQState {S D : Type u} [Finite S] [Finite D] {K : ℕ} :
    Finite (TwoQState S D K) := by
  let FK := ULift.{u, 0} (Fin K)
  let f : ULift.{u, 0} Unit ⊕ (S × Option D × Option D) ⊕ (FK × Option D) ⊕
      (FK × Option D × Option D) ⊕ (FK × Option D) ⊕ (FK × Option D) ⊕
      (FK × Option D × Option D) ⊕ (FK × Option D) → TwoQState S D K := fun
    | .inl _ => .init'
    | .inr (.inl (s, h₁, h₂)) => .main s h₁ h₂
    | .inr (.inr (.inl (k, h₁))) => .q2Pop k.down h₁
    | .inr (.inr (.inr (.inl (k, h₁, h₂')))) => .q2Copy k.down h₁ h₂'
    | .inr (.inr (.inr (.inr (.inl (k, h₁))))) => .q2PutEmpty k.down h₁
    | .inr (.inr (.inr (.inr (.inr (.inl (k, h₂')))))) => .q1Pop k.down h₂'
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (k, h₁', h₂'))))))) => .q1Copy k.down h₁' h₂'
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (k, h₂'))))))) => .q1PutEmpty k.down h₂'
  refine Finite.of_surjective f fun
    | .init' => ⟨.inl ⟨()⟩, rfl⟩
    | .main s h₁ h₂ => ⟨.inr (.inl (s, h₁, h₂)), rfl⟩
    | .q2Pop k h₁ => ⟨.inr (.inr (.inl (⟨k⟩, h₁))), rfl⟩
    | .q2Copy k h₁ h₂' => ⟨.inr (.inr (.inr (.inl (⟨k⟩, h₁, h₂')))), rfl⟩
    | .q2PutEmpty k h₁ => ⟨.inr (.inr (.inr (.inr (.inl (⟨k⟩, h₁))))), rfl⟩
    | .q1Pop k h₂' => ⟨.inr (.inr (.inr (.inr (.inr (.inl (⟨k⟩, h₂')))))), rfl⟩
    | .q1Copy k h₁' h₂' => ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl (⟨k⟩, h₁', h₂'))))))), rfl⟩
    | .q1PutEmpty k h₂' => ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨k⟩, h₂'))))))), rfl⟩

private def phase2Entry {S D : Type u} {K : ℕ} (m₂ : QueueHead D)
    (k : Fin K) (h₁ h₂ : Option D) : TwoQState S D K :=
  match m₂, h₂ with
  | .elem _, _ => .q2Pop k h₁
  | .empty, _ => .q2PutEmpty k h₁
  | .any, none => .q2PutEmpty k h₁
  | .any, some e => .q2Copy k h₁ (some e)

private def phase1Entry {S D : Type u} {K : ℕ} (m₁ : QueueHead D)
    (k : Fin K) (h₁ h₂' : Option D) : TwoQState S D K :=
  match m₁, h₁ with
  | .elem _, _ => .q1Pop k h₂'
  | .empty, _ => .q1PutEmpty k h₂'
  | .any, none => .q1PutEmpty k h₂'
  | .any, some d => .q1Copy k (some d) h₂'

private theorem twoQData_append_ne {D : Type u} {l₁ l₂ : List (TwoQData D)} {x y : TwoQData D}
    (hne : x ≠ y) : l₁ ++ [x] ≠ l₂ ++ [y] := by
  intro h
  exact hne (List.cons.inj (List.append_inj_right' h rfl)).1

/-- Theorem 2 (`2qtoq`): For every queue automaton with two queues `Q`, there exists a queue
automaton with one queue `M` whose process graph is branching bisimilar to `Q`.

Implementation note: to ensure every auxiliary `τ`-transition in `M` is strictly inert even when
`Q` is non-deterministic or terminates in non-empty states, `M` caches the head symbols
`(h₁, h₂) ∈ Option 𝒟 × Option 𝒟` of both queues in its finite control state and stores only the
remainders `r₁ ⋈ r₂` in the single queue. Every enabled transition of `Q` then fires its action
`a` immediately without prior committing `τ`-steps, followed by a deterministic inert `τ`-rotation
that updates both queue remainders and extracts the new cached heads. -/
theorem exists_oneQueue_branchingBisim {A : Type v} (Q : TwoQueueAutomaton.{u, v} A) :
    ∃ M : QueueAutomaton.{u, v} A, Q.toProcessGraph.BranchingBisim M.toProcessGraph := by
  classical
  have := Q.stateFinite
  have := Q.dataFinite
  have := Q.stateNonempty
  have := Q.dataNonempty
  let tFinset : Finset (TwoQueueTransition Q.State A Q.Data) := Q.transitions_finite.toFinset
  let K : ℕ := Fintype.card { u // u ∈ tFinset }
  let e : { u // u ∈ tFinset } ≃ Fin K := Fintype.equivFin { u // u ∈ tFinset }
  let getTr (k : Fin K) : TwoQueueTransition Q.State A Q.Data := (e.symm k).1
  have hgetTr_mem (k : Fin K) : getTr k ∈ Q.transitions :=
    Q.transitions_finite.mem_toFinset.mp (e.symm k).2
  let State' := TwoQState Q.State Q.Data K
  let Data' := TwoQData Q.Data
  let TInit : Set (QATransition State' A Data') :=
    { ⟨.init', .tau, .empty, [.sep], .main Q.init none none⟩ }
  let TStart : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (h₁ h₂ : Option Q.Data),
      matchesHead (getTr k).head₁ h₁ ∧ matchesHead (getTr k).head₂ h₂ ∧
      tr = ⟨.main (getTr k).src h₁ h₂, (getTr k).act, .any, [.dollar],
        phase2Entry (S := Q.State) (getTr k).head₂ k h₁ h₂⟩ }
  let TQ2PopData : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (h₁ : Option Q.Data) (x : Q.Data),
      tr = ⟨.q2Pop k h₁, .tau, .elem (.data x), [], .q2Copy k h₁ (some x)⟩ }
  let TQ2PopSep : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (h₁ : Option Q.Data),
      let sp := splitRight (getTr k).enq₂
      tr = ⟨.q2Pop k h₁, .tau, .elem .sep, .sep :: sp.1.map .data,
        phase1Entry (getTr k).head₁ k h₁ sp.2⟩ }
  let TQ2CopyData : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (h₁ h₂' : Option Q.Data) (x : Q.Data),
      tr = ⟨.q2Copy k h₁ h₂', .tau, .elem (.data x), [.data x], .q2Copy k h₁ h₂'⟩ }
  let TQ2CopySep : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (h₁ h₂' : Option Q.Data),
      tr = ⟨.q2Copy k h₁ h₂', .tau, .elem .sep, .sep :: (getTr k).enq₂.map .data,
        phase1Entry (getTr k).head₁ k h₁ h₂'⟩ }
  let TQ2EmptySep : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (h₁ : Option Q.Data),
      let sp := splitRight (getTr k).enq₂
      tr = ⟨.q2PutEmpty k h₁, .tau, .elem .sep, .sep :: sp.1.map .data,
        phase1Entry (getTr k).head₁ k h₁ sp.2⟩ }
  let TQ1PopData : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (h₂' : Option Q.Data) (x : Q.Data),
      tr = ⟨.q1Pop k h₂', .tau, .elem (.data x), [], .q1Copy k (some x) h₂'⟩ }
  let TQ1PopDollar : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (h₂' : Option Q.Data),
      let sp := splitRight (getTr k).enq₁
      tr = ⟨.q1Pop k h₂', .tau, .elem .dollar, sp.1.map .data,
        .main (getTr k).dst sp.2 h₂'⟩ }
  let TQ1CopyData : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (h₁' h₂' : Option Q.Data) (x : Q.Data),
      tr = ⟨.q1Copy k h₁' h₂', .tau, .elem (.data x), [.data x], .q1Copy k h₁' h₂'⟩ }
  let TQ1CopyDollar : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (h₁' h₂' : Option Q.Data),
      tr = ⟨.q1Copy k h₁' h₂', .tau, .elem .dollar, (getTr k).enq₁.map .data,
        .main (getTr k).dst h₁' h₂'⟩ }
  let TQ1EmptyDollar : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (h₂' : Option Q.Data),
      let sp := splitRight (getTr k).enq₁
      tr = ⟨.q1PutEmpty k h₂', .tau, .elem .dollar, sp.1.map .data,
        .main (getTr k).dst sp.2 h₂'⟩ }
  let T' : Set (QATransition State' A Data') :=
    TInit ∪ TStart ∪ TQ2PopData ∪ TQ2PopSep ∪ TQ2CopyData ∪ TQ2CopySep ∪ TQ2EmptySep ∪
    TQ1PopData ∪ TQ1PopDollar ∪ TQ1CopyData ∪ TQ1CopyDollar ∪ TQ1EmptyDollar
  have hT'_fin : T'.Finite := by
    have h1 : TInit.Finite := Set.finite_singleton _
    have h2 : TStart.Finite := (Set.finite_univ.image
      (fun p : Fin K × Option Q.Data × Option Q.Data ↦
        (⟨.main (getTr p.1).src p.2.1 p.2.2, (getTr p.1).act, .any, [.dollar],
          phase2Entry (S := Q.State) (getTr p.1).head₂ p.1 p.2.1 p.2.2⟩ :
            QATransition State' A Data'))).subset
      (by rintro _ ⟨k, h₁, h₂, _, _, rfl⟩; exact ⟨(k, h₁, h₂), trivial, rfl⟩)
    have h3 : TQ2PopData.Finite := (Set.finite_univ.image
      (fun p : Fin K × Option Q.Data × Q.Data ↦
        (⟨.q2Pop p.1 p.2.1, .tau, .elem (.data p.2.2), [], .q2Copy p.1 p.2.1 (some p.2.2)⟩ :
          QATransition State' A Data'))).subset
      (by rintro _ ⟨k, h₁, x, rfl⟩; exact ⟨(k, h₁, x), trivial, rfl⟩)
    have h4 : TQ2PopSep.Finite := (Set.finite_univ.image (fun p : Fin K × Option Q.Data ↦
      let sp := splitRight (getTr p.1).enq₂
      (⟨.q2Pop p.1 p.2, .tau, .elem .sep, .sep :: sp.1.map .data,
        phase1Entry (getTr p.1).head₁ p.1 p.2 sp.2⟩ : QATransition State' A Data'))).subset
      (by rintro _ ⟨k, h₁, rfl⟩; exact ⟨(k, h₁), trivial, rfl⟩)
    have h5 : TQ2CopyData.Finite := (Set.finite_univ.image
      (fun p : Fin K × Option Q.Data × Option Q.Data × Q.Data ↦
        (⟨.q2Copy p.1 p.2.1 p.2.2.1, .tau, .elem (.data p.2.2.2), [.data p.2.2.2],
          .q2Copy p.1 p.2.1 p.2.2.1⟩ : QATransition State' A Data'))).subset
      (by rintro _ ⟨k, h₁, h₂', x, rfl⟩; exact ⟨(k, h₁, h₂', x), trivial, rfl⟩)
    have h6 : TQ2CopySep.Finite := (Set.finite_univ.image
      (fun p : Fin K × Option Q.Data × Option Q.Data ↦
        (⟨.q2Copy p.1 p.2.1 p.2.2, .tau, .elem .sep, .sep :: (getTr p.1).enq₂.map .data,
          phase1Entry (getTr p.1).head₁ p.1 p.2.1 p.2.2⟩ : QATransition State' A Data'))).subset
      (by rintro _ ⟨k, h₁, h₂', rfl⟩; exact ⟨(k, h₁, h₂'), trivial, rfl⟩)
    have h7 : TQ2EmptySep.Finite := (Set.finite_univ.image (fun p : Fin K × Option Q.Data ↦
      let sp := splitRight (getTr p.1).enq₂
      (⟨.q2PutEmpty p.1 p.2, .tau, .elem .sep, .sep :: sp.1.map .data,
        phase1Entry (getTr p.1).head₁ p.1 p.2 sp.2⟩ : QATransition State' A Data'))).subset
      (by rintro _ ⟨k, h₁, rfl⟩; exact ⟨(k, h₁), trivial, rfl⟩)
    have h8 : TQ1PopData.Finite := (Set.finite_univ.image
      (fun p : Fin K × Option Q.Data × Q.Data ↦
        (⟨.q1Pop p.1 p.2.1, .tau, .elem (.data p.2.2), [], .q1Copy p.1 (some p.2.2) p.2.1⟩ :
          QATransition State' A Data'))).subset
      (by rintro _ ⟨k, h₂', x, rfl⟩; exact ⟨(k, h₂', x), trivial, rfl⟩)
    have h9 : TQ1PopDollar.Finite := (Set.finite_univ.image (fun p : Fin K × Option Q.Data ↦
      let sp := splitRight (getTr p.1).enq₁
      (⟨.q1Pop p.1 p.2, .tau, .elem .dollar, sp.1.map .data,
        .main (getTr p.1).dst sp.2 p.2⟩ : QATransition State' A Data'))).subset
      (by rintro _ ⟨k, h₂', rfl⟩; exact ⟨(k, h₂'), trivial, rfl⟩)
    have h10 : TQ1CopyData.Finite := (Set.finite_univ.image
      (fun p : Fin K × Option Q.Data × Option Q.Data × Q.Data ↦
        (⟨.q1Copy p.1 p.2.1 p.2.2.1, .tau, .elem (.data p.2.2.2), [.data p.2.2.2],
          .q1Copy p.1 p.2.1 p.2.2.1⟩ : QATransition State' A Data'))).subset
      (by rintro _ ⟨k, h₁', h₂', x, rfl⟩; exact ⟨(k, h₁', h₂', x), trivial, rfl⟩)
    have h11 : TQ1CopyDollar.Finite := (Set.finite_univ.image
      (fun p : Fin K × Option Q.Data × Option Q.Data ↦
        (⟨.q1Copy p.1 p.2.1 p.2.2, .tau, .elem .dollar, (getTr p.1).enq₁.map .data,
          .main (getTr p.1).dst p.2.1 p.2.2⟩ : QATransition State' A Data'))).subset
      (by rintro _ ⟨k, h₁', h₂', rfl⟩; exact ⟨(k, h₁', h₂'), trivial, rfl⟩)
    have h12 : TQ1EmptyDollar.Finite := (Set.finite_univ.image (fun p : Fin K × Option Q.Data ↦
      let sp := splitRight (getTr p.1).enq₁
      (⟨.q1PutEmpty p.1 p.2, .tau, .elem .dollar, sp.1.map .data,
        .main (getTr p.1).dst sp.2 p.2⟩ : QATransition State' A Data'))).subset
      (by rintro _ ⟨k, h₂', rfl⟩; exact ⟨(k, h₂'), trivial, rfl⟩)
    exact ((((((((((h1.union h2).union h3).union h4).union h5).union h6).union h7).union
      h8).union h9).union h10).union h11).union h12
  let M : QueueAutomaton.{u, v} A :=
    { State := State'
      Data := Data'
      stateFinite := inferInstance
      stateNonempty := ⟨.init'⟩
      actFinite := Q.actFinite
      actNonempty := Q.actNonempty
      dataFinite := inferInstance
      dataNonempty := ⟨.sep⟩
      transitions := T'
      transitions_finite := hT'_fin
      init := .init'
      final := fun s ↦ match s with | .main x _ _ => Q.final x | _ => False }
  let targetQ1 (k : Fin K) (r₁ : List Q.Data) (h₁ : Option Q.Data) : List Q.Data :=
    match (getTr k).head₁, h₁ with
    | .empty, _ => (getTr k).enq₁
    | .elem _, _ => (getTr k).enq₁ ++ r₁
    | .any, none => (getTr k).enq₁
    | .any, some d => (getTr k).enq₁ ++ r₁ ++ [d]
  let Sync : (Q.State × List Q.Data × List Q.Data) → (State' × List Data') → Prop :=
    fun p p' ↦ ∃ (r₁ r₂ : List Q.Data) (h₁ h₂ : Option Q.Data),
      (h₁ = none → r₁ = []) ∧ (h₂ = none → r₂ = []) ∧
      p.2.1 = joinRight r₁ h₁ ∧ p.2.2 = joinRight r₂ h₂ ∧
      p'.1 = .main p.1 h₁ h₂ ∧
      p'.2 = r₁.map .data ++ [.sep] ++ r₂.map .data
  let Trans : (Q.State × List Q.Data × List Q.Data) → (State' × List Data') → Prop :=
    fun p p' ↦
      (p = (Q.init, [], []) ∧ p' = (.init', [])) ∨
      (∃ (k : Fin K) (r₁ r₂ : List Q.Data) (h₁ : Option Q.Data),
        matchesHead (getTr k).head₁ h₁ ∧ (h₁ = none → r₁ = []) ∧
        p.1 = (getTr k).dst ∧ p.2.1 = targetQ1 k r₁ h₁ ∧ p.2.2 = (getTr k).enq₂ ++ r₂ ∧
        p'.1 = .q2Pop k h₁ ∧
        p'.2 = [.dollar] ++ r₁.map .data ++ [.sep] ++ r₂.map .data) ∨
      (∃ (k : Fin K) (r₁ l₂₁ l₂₂ : List Q.Data) (h₁ : Option Q.Data) (d₂' : Q.Data),
        matchesHead (getTr k).head₁ h₁ ∧ (h₁ = none → r₁ = []) ∧
        p.1 = (getTr k).dst ∧ p.2.1 = targetQ1 k r₁ h₁ ∧
        p.2.2 = (getTr k).enq₂ ++ l₂₁ ++ l₂₂ ++ [d₂'] ∧
        p'.1 = .q2Copy k h₁ (some d₂') ∧
        p'.2 = l₂₂.map .data ++ [.dollar] ++ r₁.map .data ++ [.sep] ++ l₂₁.map .data) ∨
      (∃ (k : Fin K) (r₁ : List Q.Data) (h₁ : Option Q.Data),
        matchesHead (getTr k).head₁ h₁ ∧ (h₁ = none → r₁ = []) ∧
        p.1 = (getTr k).dst ∧ p.2.1 = targetQ1 k r₁ h₁ ∧ p.2.2 = (getTr k).enq₂ ∧
        p'.1 = .q2PutEmpty k h₁ ∧
        p'.2 = [.dollar] ++ r₁.map .data ++ [.sep]) ∨
      (∃ (k : Fin K) (r₁ r₂' : List Q.Data) (h₂' : Option Q.Data),
        (h₂' = none → r₂' = []) ∧
        p.1 = (getTr k).dst ∧ p.2.1 = (getTr k).enq₁ ++ r₁ ∧ p.2.2 = joinRight r₂' h₂' ∧
        p'.1 = .q1Pop k h₂' ∧
        p'.2 = [.sep] ++ r₂'.map .data ++ [.dollar] ++ r₁.map .data) ∨
      (∃ (k : Fin K) (l₁₁ l₁₂ r₂' : List Q.Data) (d₁' : Q.Data) (h₂' : Option Q.Data),
        (h₂' = none → r₂' = []) ∧
        p.1 = (getTr k).dst ∧ p.2.1 = (getTr k).enq₁ ++ l₁₁ ++ l₁₂ ++ [d₁'] ∧
        p.2.2 = joinRight r₂' h₂' ∧
        p'.1 = .q1Copy k (some d₁') h₂' ∧
        p'.2 = l₁₂.map .data ++ [.sep] ++ r₂'.map .data ++ [.dollar] ++ l₁₁.map .data) ∨
      (∃ (k : Fin K) (r₂' : List Q.Data) (h₂' : Option Q.Data),
        (h₂' = none → r₂' = []) ∧
        p.1 = (getTr k).dst ∧ p.2.1 = (getTr k).enq₁ ∧ p.2.2 = joinRight r₂' h₂' ∧
        p'.1 = .q1PutEmpty k h₂' ∧
        p'.2 = [.sep] ++ r₂'.map .data ++ [.dollar])
  have hconv_q1Copy : ∀ (k : Fin K) (l₁₁ l₁₂ r₂' : List Q.Data) (d₁' : Q.Data)
      (h₂' : Option Q.Data),
      M.toProcessGraph.lts.TauSteps
        (.q1Copy k (some d₁') h₂',
          l₁₂.map .data ++ [.sep] ++ r₂'.map .data ++ [.dollar] ++ l₁₁.map .data)
        (.main (getTr k).dst (some d₁') h₂',
          ((getTr k).enq₁ ++ l₁₁ ++ l₁₂).map .data ++ [.sep] ++ r₂'.map .data) := by
    intro k l₁₁
    induction l₁₁ using List.reverseRecOn with
    | nil =>
      intro l₁₂ r₂' d₁' h₂'
      refine .single _ ⟨⟨.q1Copy k (some d₁') h₂', .tau, .elem .dollar, (getTr k).enq₁.map .data,
        .main (getTr k).dst (some d₁') h₂'⟩,
        Or.inl (Or.inr ⟨k, some d₁', h₂', rfl⟩), rfl, rfl, rfl,
        ⟨l₁₂.map .data ++ [.sep] ++ r₂'.map .data, by simp [List.append_assoc],
          by simp [List.append_assoc]⟩⟩
    | append_singleton l₁₁' x ih =>
      intro l₁₂ r₂' d₁' h₂'
      have hst : M.toProcessGraph.lts.Tr
          (.q1Copy k (some d₁') h₂',
            l₁₂.map .data ++ [.sep] ++ r₂'.map .data ++ [.dollar] ++ (l₁₁' ++ [x]).map .data)
          .tau
          (.q1Copy k (some d₁') h₂',
            (x :: l₁₂).map .data ++ [.sep] ++ r₂'.map .data ++ [.dollar] ++ l₁₁'.map .data) := by
        refine ⟨⟨.q1Copy k (some d₁') h₂', .tau, .elem (.data x), [.data x],
          .q1Copy k (some d₁') h₂'⟩, Or.inl (Or.inl (Or.inr ⟨k, some d₁', h₂', x, rfl⟩)),
          rfl, rfl, rfl,
          ⟨l₁₂.map .data ++ [.sep] ++ r₂'.map .data ++ [.dollar] ++ l₁₁'.map .data,
            by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
      simpa [List.append_assoc] using (ih (x :: l₁₂) r₂' d₁' h₂').head _ hst
  have hconv_q1Pop : ∀ (k : Fin K) (r₁ r₂' : List Q.Data) (h₂' : Option Q.Data),
      (h₂' = none → r₂' = []) →
      ∃ p', M.toProcessGraph.lts.TauSteps
        (.q1Pop k h₂', [.sep] ++ r₂'.map .data ++ [.dollar] ++ r₁.map .data) p' ∧
        Sync ((getTr k).dst, (getTr k).enq₁ ++ r₁, joinRight r₂' h₂') p' := by
    intro k r₁ r₂' h₂' hr₂'
    cases r₁ using List.reverseRecOn with
    | nil =>
      let sp := splitRight (getTr k).enq₁
      refine ⟨(.main (getTr k).dst sp.2 h₂', sp.1.map .data ++ [.sep] ++ r₂'.map .data),
        .single _ ⟨⟨.q1Pop k h₂', .tau, .elem .dollar, sp.1.map .data,
          .main (getTr k).dst sp.2 h₂'⟩,
          Or.inl (Or.inl (Or.inl (Or.inr ⟨k, h₂', rfl⟩))), rfl, rfl, rfl,
          ⟨[.sep] ++ r₂'.map .data, by simp, by simp [List.append_assoc]⟩⟩,
        ⟨sp.1, r₂', sp.2, h₂', splitRight_fst_eq_nil_of_snd_none, hr₂',
          by simp [sp, joinRight_splitRight], rfl, rfl, rfl⟩⟩
    | append_singleton r₁' x =>
      have hst : M.toProcessGraph.lts.Tr
          (.q1Pop k h₂', [.sep] ++ r₂'.map .data ++ [.dollar] ++ (r₁' ++ [x]).map .data)
          .tau (.q1Copy k (some x) h₂', [.sep] ++ r₂'.map .data ++ [.dollar] ++ r₁'.map .data) := by
        refine ⟨⟨.q1Pop k h₂', .tau, .elem (.data x), [], .q1Copy k (some x) h₂'⟩,
          Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, h₂', x, rfl⟩)))), rfl, rfl, rfl,
          ⟨[.sep] ++ r₂'.map .data ++ [.dollar] ++ r₁'.map .data,
            by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
      have htail : M.toProcessGraph.lts.TauSteps
          (.q1Copy k (some x) h₂', [.sep] ++ r₂'.map .data ++ [.dollar] ++ r₁'.map .data)
          (.main (getTr k).dst (some x) h₂',
            ((getTr k).enq₁ ++ r₁').map .data ++ [.sep] ++ r₂'.map .data) := by
        simpa [List.append_assoc] using hconv_q1Copy k r₁' [] r₂' x h₂'
      refine ⟨(.main (getTr k).dst (some x) h₂',
        ((getTr k).enq₁ ++ r₁').map .data ++ [.sep] ++ r₂'.map .data), htail.head _ hst,
        ⟨(getTr k).enq₁ ++ r₁', r₂', some x, h₂', by simp, hr₂',
          by simp [joinRight, List.append_assoc], rfl, rfl, rfl⟩⟩
  have hconv_q1Empty : ∀ (k : Fin K) (r₂' : List Q.Data) (h₂' : Option Q.Data),
      (h₂' = none → r₂' = []) →
      ∃ p', M.toProcessGraph.lts.TauSteps
        (.q1PutEmpty k h₂', [.sep] ++ r₂'.map .data ++ [.dollar]) p' ∧
        Sync ((getTr k).dst, (getTr k).enq₁, joinRight r₂' h₂') p' := by
    intro k r₂' h₂' hr₂'
    let sp := splitRight (getTr k).enq₁
    refine ⟨(.main (getTr k).dst sp.2 h₂', sp.1.map .data ++ [.sep] ++ r₂'.map .data),
      .single _ ⟨⟨.q1PutEmpty k h₂', .tau, .elem .dollar, sp.1.map .data,
        .main (getTr k).dst sp.2 h₂'⟩,
        Or.inr ⟨k, h₂', rfl⟩, rfl, rfl, rfl,
        ⟨[.sep] ++ r₂'.map .data, by simp, by simp [List.append_assoc]⟩⟩,
      ⟨sp.1, r₂', sp.2, h₂', splitRight_fst_eq_nil_of_snd_none, hr₂',
        by simp [sp, joinRight_splitRight], rfl, rfl, rfl⟩⟩
  have hconv_phase1 : ∀ (k : Fin K) (r₁ r₂' : List Q.Data) (h₁ h₂' : Option Q.Data),
      matchesHead (getTr k).head₁ h₁ → (h₁ = none → r₁ = []) → (h₂' = none → r₂' = []) →
      ∃ p', M.toProcessGraph.lts.TauSteps
        (phase1Entry (getTr k).head₁ k h₁ h₂',
          [.sep] ++ r₂'.map .data ++ [.dollar] ++ r₁.map .data) p' ∧
        Sync ((getTr k).dst, targetQ1 k r₁ h₁, joinRight r₂' h₂') p' := by
    intro k r₁ r₂' h₁ h₂' hm₁ hr₁ hr₂'
    cases hm : (getTr k).head₁ with
    | empty =>
      cases h₁ with
      | some _ => simp [hm, matchesHead] at hm₁
      | none =>
        have hr : r₁ = [] := hr₁ rfl
        subst hr
        simpa [phase1Entry, hm, targetQ1] using hconv_q1Empty k r₂' h₂' hr₂'
    | elem d =>
      cases h₁ with
      | none => simp [hm, matchesHead] at hm₁
      | some e =>
        simpa [phase1Entry, hm, targetQ1] using hconv_q1Pop k r₁ r₂' h₂' hr₂'
    | any =>
      cases h₁ with
      | none =>
        have hr : r₁ = [] := hr₁ rfl
        subst hr
        simpa [phase1Entry, hm, targetQ1] using hconv_q1Empty k r₂' h₂' hr₂'
      | some d =>
        refine ⟨(.main (getTr k).dst (some d) h₂',
          ((getTr k).enq₁ ++ r₁).map .data ++ [.sep] ++ r₂'.map .data),
          by simpa [phase1Entry, hm, List.append_assoc] using hconv_q1Copy k r₁ [] r₂' d h₂',
          ⟨(getTr k).enq₁ ++ r₁, r₂', some d, h₂', by simp, hr₂',
            by simp [targetQ1, hm, joinRight, List.append_assoc], rfl, rfl, rfl⟩⟩
  have hconv_q2Copy : ∀ (k : Fin K) (r₁ l₂₁ l₂₂ : List Q.Data) (h₁ : Option Q.Data) (d₂' : Q.Data),
      matchesHead (getTr k).head₁ h₁ → (h₁ = none → r₁ = []) →
      ∃ p', M.toProcessGraph.lts.TauSteps
        (.q2Copy k h₁ (some d₂'),
          l₂₂.map .data ++ [.dollar] ++ r₁.map .data ++ [.sep] ++ l₂₁.map .data) p' ∧
        Sync ((getTr k).dst, targetQ1 k r₁ h₁, (getTr k).enq₂ ++ l₂₁ ++ l₂₂ ++ [d₂']) p' := by
    intro k r₁ l₂₁
    induction l₂₁ using List.reverseRecOn with
    | nil =>
      intro l₂₂ h₁ d₂' hm₁ hr₁
      have hst : M.toProcessGraph.lts.Tr
          (.q2Copy k h₁ (some d₂'),
            l₂₂.map .data ++ [.dollar] ++ r₁.map .data ++ [.sep] ++ [].map .data)
          .tau
          (phase1Entry (getTr k).head₁ k h₁ (some d₂'),
            [.sep] ++ ((getTr k).enq₂ ++ l₂₂).map .data ++ [.dollar] ++ r₁.map .data) := by
        refine ⟨⟨.q2Copy k h₁ (some d₂'), .tau, .elem .sep, .sep :: (getTr k).enq₂.map .data,
          phase1Entry (getTr k).head₁ k h₁ (some d₂')⟩,
          Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, h₁, some d₂', rfl⟩)))))),
          rfl, rfl, rfl,
          ⟨l₂₂.map .data ++ [.dollar] ++ r₁.map .data, by simp [List.append_assoc],
            by simp [List.append_assoc]⟩⟩
      obtain ⟨p', hτ, hsy⟩ :=
        hconv_phase1 k r₁ ((getTr k).enq₂ ++ l₂₂) h₁ (some d₂') hm₁ hr₁ (by simp)
      exact ⟨p', hτ.head _ hst, by simpa [joinRight, List.append_assoc] using hsy⟩
    | append_singleton l₂₁' x ih =>
      intro l₂₂ h₁ d₂' hm₁ hr₁
      have hst : M.toProcessGraph.lts.Tr
          (.q2Copy k h₁ (some d₂'),
            l₂₂.map .data ++ [.dollar] ++ r₁.map .data ++ [.sep] ++ (l₂₁' ++ [x]).map .data)
          .tau
          (.q2Copy k h₁ (some d₂'),
            (x :: l₂₂).map .data ++ [.dollar] ++ r₁.map .data ++ [.sep] ++ l₂₁'.map .data) := by
        refine ⟨⟨.q2Copy k h₁ (some d₂'), .tau, .elem (.data x), [.data x],
          .q2Copy k h₁ (some d₂')⟩,
          Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            ⟨k, h₁, some d₂', x, rfl⟩))))))), rfl, rfl, rfl,
          ⟨l₂₂.map .data ++ [.dollar] ++ r₁.map .data ++ [.sep] ++ l₂₁'.map .data,
            by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
      obtain ⟨p', hτ, hsy⟩ := ih (x :: l₂₂) h₁ d₂' hm₁ hr₁
      exact ⟨p', hτ.head _ hst, by simpa [List.append_assoc] using hsy⟩
  -- Build the branching bisimulation
  refine ⟨M, ProcessGraph.BranchingBisim.of_het
    (IsBranchingBisimHet.of_synced Sync Trans ?_ ?_ ?_ ?_ ?_ ?_) (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · -- hsync_fwd
    rintro ⟨s, q₁, q₂⟩ ⟨_, _⟩ ⟨r₁, r₂, h₁, h₂, hr₁, hr₂, rfl, rfl, rfl, rfl⟩
      a ⟨t, q₁', q₂'⟩ ⟨u, hu, rfl, rfl, rfl, hsq₁, hsq₂⟩
    let k : Fin K := e ⟨u, Q.transitions_finite.mem_toFinset.mpr hu⟩
    have hk : getTr k = u := by simp [getTr, k]
    have hm₁ : matchesHead (getTr k).head₁ h₁ := by
      rw [hk]; cases hh₁ : u.head₁ with
      | empty =>
        rw [hh₁] at hsq₁; cases h₁ with
        | none => trivial
        | some d => simp [joinRight, stepQueue_empty_iff] at hsq₁
      | any => trivial
      | elem d =>
        rw [hh₁] at hsq₁; rcases hsq₁ with ⟨ζ, hq, _⟩; cases h₁ with
        | none => simp [joinRight] at hq
        | some e =>
          simp only [joinRight] at hq
          exact (List.cons.inj (List.append_inj_right' hq rfl)).1.symm
    have hq₁' : q₁' = targetQ1 k r₁ h₁ := by
      simp only [targetQ1, hk]
      cases hh₁ : u.head₁ with
      | empty =>
        rw [hh₁] at hsq₁; cases h₁ with
        | none => exact hsq₁.2
        | some d => simp [joinRight, stepQueue_empty_iff] at hsq₁
      | any =>
        rw [hh₁] at hsq₁; cases h₁ with
        | none => simpa [joinRight] using hsq₁
        | some d => simpa [joinRight, List.append_assoc] using hsq₁
      | elem d =>
        rw [hh₁] at hsq₁; rcases hsq₁ with ⟨ζ, hq, hq'⟩; cases h₁ with
        | none => simp [joinRight] at hq
        | some e =>
          simp only [joinRight] at hq
          have hζ := List.append_inj_left' hq rfl
          subst hζ; exact hq'
    have hm₂ : matchesHead (getTr k).head₂ h₂ := by
      rw [hk]; cases hh₂ : u.head₂ with
      | empty =>
        rw [hh₂] at hsq₂; cases h₂ with
        | none => trivial
        | some d => simp [joinRight, stepQueue_empty_iff] at hsq₂
      | any => trivial
      | elem d =>
        rw [hh₂] at hsq₂; rcases hsq₂ with ⟨ζ, hq, _⟩; cases h₂ with
        | none => simp [joinRight] at hq
        | some e =>
          simp only [joinRight] at hq
          exact (List.cons.inj (List.append_inj_right' hq rfl)).1.symm
    refine ⟨(phase2Entry (S := Q.State) (getTr k).head₂ k h₁ h₂,
        [.dollar] ++ r₁.map .data ++ [.sep] ++ r₂.map .data), ?_, ?_⟩
    · refine ⟨⟨.main u.src h₁ h₂, u.act, .any, [.dollar],
        phase2Entry (S := Q.State) (getTr k).head₂ k h₁ h₂⟩, ?_, rfl, rfl, rfl,
        by simp [List.append_assoc]⟩
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Or.inr ⟨k, h₁, h₂, hm₁, hm₂, by simp [hk]⟩))))))))))
    · refine Or.inr ?_
      cases hh₂ : u.head₂ with
      | elem d =>
        rw [hh₂] at hsq₂; rcases hsq₂ with ⟨ζ, hq, rfl⟩
        cases h₂ with
        | none => simp [joinRight] at hq
        | some e =>
          simp only [joinRight] at hq
          have hζ := List.append_inj_left' hq rfl
          subst hζ
          exact Or.inr (Or.inl ⟨k, r₁, r₂, h₁, hm₁, hr₁, by rw [hk], hq₁', by rw [hk],
            by simp [phase2Entry, hk, hh₂], rfl⟩)
      | empty =>
        rw [hh₂] at hsq₂; rcases hsq₂ with ⟨hq, rfl⟩
        cases h₂ with
        | some e => simp [joinRight] at hq
        | none =>
          have hr₂nil : r₂ = [] := hr₂ rfl
          subst hr₂nil
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, r₁, h₁, hm₁, hr₁, by rw [hk], hq₁',
            by rw [hk], by simp [phase2Entry, hk, hh₂], by simp⟩)))
      | any =>
        rw [hh₂] at hsq₂; rcases hsq₂ with rfl
        cases h₂ with
        | none =>
          have hr₂nil : r₂ = [] := hr₂ rfl
          subst hr₂nil
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, r₁, h₁, hm₁, hr₁, by rw [hk], hq₁',
            by simp [hk, joinRight], by simp [phase2Entry, hk, hh₂], by simp⟩)))
        | some e =>
          exact Or.inr (Or.inr (Or.inl ⟨k, r₁, r₂, [], h₁, e, hm₁, hr₁, by rw [hk], hq₁',
            by simp [hk, joinRight, List.append_assoc], by simp [phase2Entry, hk, hh₂], by simp⟩))
  · -- hsync_bwd
    rintro ⟨s, q₁, q₂⟩ ⟨_, _⟩ ⟨r₁, r₂, h₁, h₂, hr₁, hr₂, rfl, rfl, rfl, rfl⟩
      a ⟨s', q'⟩ ⟨tr, htr, hsrc, hact, hdst, hsq⟩
    rcases htr with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · rcases h with rfl; cases hsrc
    · rcases h with ⟨k, h₁', h₂', hm₁, hm₂, rfl⟩
      obtain ⟨hs, hh₁', hh₂'⟩ := TwoQState.main.inj hsrc
      rcases hs with rfl; subst h₁'; subst h₂'
      rcases hact with rfl; rcases hdst with rfl; rcases hsq with rfl
      have hsq₁ : stepQueue (getTr k).head₁ (getTr k).enq₁ (joinRight r₁ h₁)
          (targetQ1 k r₁ h₁) := by
        cases hh₁ : (getTr k).head₁ <;> cases h₁ <;>
          simp [hh₁, matchesHead, targetQ1, joinRight, stepQueue_empty_iff,
            stepQueue_elem_iff, List.append_assoc] at hm₁ ⊢
        simp [hm₁]
      cases hh₂ : (getTr k).head₂ with
      | elem d =>
        cases h₂ with
        | none => simp [hh₂, matchesHead] at hm₂
        | some e =>
          simp only [hh₂, matchesHead] at hm₂; subst hm₂
          refine Or.inl ⟨((getTr k).dst, targetQ1 k r₁ h₁, (getTr k).enq₂ ++ r₂),
            ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl, hsq₁,
              by simp [hh₂, joinRight, stepQueue_elem_iff]⟩,
            Or.inr (Or.inr (Or.inl ⟨k, r₁, r₂, h₁, hm₁, hr₁, rfl, rfl, rfl,
              by simp [phase2Entry], by simp⟩))⟩
      | empty =>
        cases h₂ with
        | some e => simp [hh₂, matchesHead] at hm₂
        | none =>
          have hr₂nil : r₂ = [] := hr₂ rfl; subst hr₂nil
          refine Or.inl ⟨((getTr k).dst, targetQ1 k r₁ h₁, (getTr k).enq₂),
            ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl, hsq₁,
              by simp [hh₂, joinRight, stepQueue_empty_iff]⟩,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, r₁, h₁, hm₁, hr₁, rfl, rfl, rfl,
              by simp [phase2Entry], by simp⟩))))⟩
      | any =>
        cases h₂ with
        | none =>
          have hr₂nil : r₂ = [] := hr₂ rfl; subst hr₂nil
          refine Or.inl ⟨((getTr k).dst, targetQ1 k r₁ h₁, (getTr k).enq₂),
            ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl, hsq₁, by simp [hh₂, joinRight]⟩,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, r₁, h₁, hm₁, hr₁, rfl, rfl, rfl,
              by simp [phase2Entry], by simp⟩))))⟩
        | some e =>
          refine Or.inl ⟨((getTr k).dst, targetQ1 k r₁ h₁, (getTr k).enq₂ ++ r₂ ++ [e]),
            ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl, hsq₁,
              by simp [hh₂, joinRight, List.append_assoc]⟩,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨k, r₁, r₂, [], h₁, e, hm₁, hr₁, rfl, rfl,
              by simp [List.append_assoc], by simp [phase2Entry], by simp⟩)))⟩
    · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, rfl⟩; cases hsrc
  · -- hsync_term
    rintro ⟨s, q₁, q₂⟩ ⟨_, _⟩ ⟨_, _, _, _, _, _, _, _, rfl, _⟩
    rfl
  · -- htrans_not_term
    rintro ⟨s, q₁, q₂⟩ ⟨s', q'⟩ ht hterm
    rcases ht with ⟨_, h⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, rfl, _⟩ |
      ⟨_, _, _, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ |
      ⟨_, _, _, _, _, _, _, rfl, _⟩
    · cases h; exact hterm
    all_goals exact hterm
  · -- htrans_bwd
    rintro ⟨s, q₁, q₂⟩ ⟨s', q'⟩ ht a ⟨s'', q''⟩ ⟨tr, htr, hsrc, hact, hdst, hsq⟩
    rcases ht with ⟨hp, hp'⟩ |
      ⟨k, r₁, r₂, h₁, hm₁, hr₁, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨k, r₁, l₂₁, l₂₂, h₁, d₂', hm₁, hr₁, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨k, r₁, h₁, hm₁, hr₁, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨k, r₁, r₂', h₂', hr₂', rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨k, l₁₁, l₁₂, r₂', d₁', h₂', hr₂', rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨k, r₂', h₂', hr₂', rfl, rfl, rfl, rfl, rfl⟩
    · -- init'
      cases hp; cases hp'
      rcases htr with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
      · rcases h with rfl; rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨_, rfl⟩
        exact ⟨rfl, Or.inl ⟨[], [], none, none, fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl, rfl, rfl⟩⟩
      · rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
    · -- q2Pop
      rcases htr with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
      · rcases h with rfl; cases hsrc
      · rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨k', h₁', x, rfl⟩
        obtain ⟨hk', hh₁'⟩ := TwoQState.q2Pop.inj hsrc
        subst k'; subst h₁'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, hq''⟩
        simp only [List.nil_append] at hq''; subst q''
        cases r₂ using List.reverseRecOn with
        | nil =>
          simp only [List.map_nil, List.append_nil] at hqeq
          exact False.elim (twoQData_append_ne (by intro h; cases h) hqeq)
        | append_singleton r₂' y =>
          have hqeq' : ([.dollar] ++ r₁.map .data ++ [.sep] ++ r₂'.map .data) ++ [.data y] =
              ζ' ++ [.data x] := by simpa [List.append_assoc] using hqeq
          have hζ := List.append_inj_left' hqeq' rfl
          have hy := TwoQData.data.inj (List.cons.inj (List.append_inj_right' hqeq' rfl)).1
          subst y; subst hζ
          exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨k, r₁, r₂', [], h₁, x, hm₁, hr₁, rfl, rfl,
            by simp [List.append_assoc], rfl, by simp [List.append_assoc]⟩)))⟩
      · rcases h with ⟨k', h₁', rfl⟩
        obtain ⟨hk', hh₁'⟩ := TwoQState.q2Pop.inj hsrc
        subst k'; subst h₁'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, rfl⟩
        cases r₂ using List.reverseRecOn with
        | nil =>
          simp only [List.map_nil, List.append_nil] at hqeq
          have hζ := List.append_inj_left' hqeq rfl; subst hζ
          let sp := splitRight (getTr k).enq₂
          have hsp_join : (getTr k).enq₂ ++ [] = joinRight sp.1 sp.2 := by
            simp [sp, joinRight_splitRight]
          refine ⟨rfl, Or.inr ?_⟩
          cases hh₁ : (getTr k).head₁ with
          | elem d =>
            cases h₁ with
            | none => simp [hh₁, matchesHead] at hm₁
            | some e =>
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, r₁, sp.1, sp.2,
                splitRight_fst_eq_nil_of_snd_none, rfl, by simp [targetQ1, hh₁], hsp_join,
                by simp [phase1Entry, sp], by simp [List.append_assoc, sp]⟩))))
          | empty =>
            cases h₁ with
            | some e => simp [hh₁, matchesHead] at hm₁
            | none =>
              have hr₁nil : r₁ = [] := hr₁ rfl; subst hr₁nil
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, sp.1, sp.2,
                splitRight_fst_eq_nil_of_snd_none, rfl, by simp [targetQ1, hh₁], hsp_join,
                by simp [phase1Entry, sp], by simp [sp]⟩)))))
          | any =>
            cases h₁ with
            | none =>
              have hr₁nil : r₁ = [] := hr₁ rfl; subst hr₁nil
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, sp.1, sp.2,
                splitRight_fst_eq_nil_of_snd_none, rfl, by simp [targetQ1, hh₁], hsp_join,
                by simp [phase1Entry, sp], by simp [sp]⟩)))))
            | some d =>
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, r₁, [], sp.1, d, sp.2,
                splitRight_fst_eq_nil_of_snd_none, rfl,
                by simp [targetQ1, hh₁, List.append_assoc], hsp_join,
                by simp [phase1Entry, sp], by simp [List.append_assoc, sp]⟩)))))
        | append_singleton r₂' y =>
          have hqeq' : ([.dollar] ++ r₁.map .data ++ [.sep] ++ r₂'.map .data) ++ [.data y] =
              ζ' ++ [.sep] := by simpa [List.append_assoc] using hqeq
          exact False.elim (twoQData_append_ne (by intro h; cases h) hqeq')
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
    · -- q2Copy
      rcases htr with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
      · rcases h with rfl; cases hsrc
      · rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨k', h₁', h₂', x, rfl⟩
        obtain ⟨hk', hh₁', hh₂'⟩ := TwoQState.q2Copy.inj hsrc
        subst k'; subst h₁'; subst h₂'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, rfl⟩
        cases l₂₁ using List.reverseRecOn with
        | nil =>
          simp only [List.map_nil, List.append_nil] at hqeq
          exact False.elim (twoQData_append_ne (by intro h; cases h) hqeq)
        | append_singleton l₂₁' y =>
          have hqeq' : (l₂₂.map .data ++ [.dollar] ++ r₁.map .data ++ [.sep] ++ l₂₁'.map .data) ++
              [.data y] = ζ' ++ [.data x] := by simpa [List.append_assoc] using hqeq
          have hζ := List.append_inj_left' hqeq' rfl
          have hy := TwoQData.data.inj (List.cons.inj (List.append_inj_right' hqeq' rfl)).1
          subst y; subst hζ
          exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨k, r₁, l₂₁', x :: l₂₂, h₁, d₂', hm₁, hr₁,
            rfl, rfl, by simp [List.append_assoc], rfl, by simp [List.append_assoc]⟩)))⟩
      · rcases h with ⟨k', h₁', h₂', rfl⟩
        obtain ⟨hk', hh₁', hh₂'⟩ := TwoQState.q2Copy.inj hsrc
        subst k'; subst h₁'; subst h₂'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, rfl⟩
        cases l₂₁ using List.reverseRecOn with
        | nil =>
          simp only [List.map_nil, List.append_nil] at hqeq
          have hζ := List.append_inj_left' hqeq rfl; subst hζ
          refine ⟨rfl, Or.inr ?_⟩
          cases hh₁ : (getTr k).head₁ with
          | elem d =>
            cases h₁ with
            | none => simp [hh₁, matchesHead] at hm₁
            | some e =>
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, r₁, (getTr k).enq₂ ++ l₂₂, some d₂',
                by simp, rfl, by simp [targetQ1, hh₁], by simp [joinRight, List.append_assoc],
                by simp [phase1Entry], by simp [List.append_assoc]⟩))))
          | empty =>
            cases h₁ with
            | some e => simp [hh₁, matchesHead] at hm₁
            | none =>
              have hr₁nil : r₁ = [] := hr₁ rfl; subst hr₁nil
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, (getTr k).enq₂ ++ l₂₂,
                some d₂', by simp, rfl, by simp [targetQ1, hh₁],
                by simp [joinRight, List.append_assoc], by simp [phase1Entry],
                by simp [List.append_assoc]⟩)))))
          | any =>
            cases h₁ with
            | none =>
              have hr₁nil : r₁ = [] := hr₁ rfl; subst hr₁nil
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, (getTr k).enq₂ ++ l₂₂,
                some d₂', by simp, rfl, by simp [targetQ1, hh₁],
                by simp [joinRight, List.append_assoc], by simp [phase1Entry],
                by simp [List.append_assoc]⟩)))))
            | some d =>
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, r₁, [],
                (getTr k).enq₂ ++ l₂₂, d, some d₂', by simp, rfl,
                by simp [targetQ1, hh₁, List.append_assoc],
                by simp [joinRight, List.append_assoc], by simp [phase1Entry],
                by simp [List.append_assoc]⟩)))))
        | append_singleton l₂₁' y =>
          have hqeq' : (l₂₂.map .data ++ [.dollar] ++ r₁.map .data ++ [.sep] ++ l₂₁'.map .data) ++
              [.data y] = ζ' ++ [.sep] := by simpa [List.append_assoc] using hqeq
          exact False.elim (twoQData_append_ne (by intro h; cases h) hqeq')
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
    · -- q2PutEmpty
      rcases htr with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
      · rcases h with rfl; cases hsrc
      · rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨k', h₁', rfl⟩
        obtain ⟨hk', hh₁'⟩ := TwoQState.q2PutEmpty.inj hsrc
        subst k'; subst h₁'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, rfl⟩
        have hζ := List.append_inj_left' hqeq rfl; subst hζ
        let sp := splitRight (getTr k).enq₂
        have hsp_join : (getTr k).enq₂ = joinRight sp.1 sp.2 := by
          simp [sp, joinRight_splitRight]
        refine ⟨rfl, Or.inr ?_⟩
        cases hh₁ : (getTr k).head₁ with
        | elem d =>
          cases h₁ with
          | none => simp [hh₁, matchesHead] at hm₁
          | some e =>
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, r₁, sp.1, sp.2,
              splitRight_fst_eq_nil_of_snd_none, rfl, by simp [targetQ1, hh₁], hsp_join,
              by simp [phase1Entry, sp], by simp [List.append_assoc, sp]⟩))))
        | empty =>
          cases h₁ with
          | some e => simp [hh₁, matchesHead] at hm₁
          | none =>
            have hr₁nil : r₁ = [] := hr₁ rfl; subst hr₁nil
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, sp.1, sp.2,
              splitRight_fst_eq_nil_of_snd_none, rfl, by simp [targetQ1, hh₁], hsp_join,
              by simp [phase1Entry, sp], by simp [sp]⟩)))))
        | any =>
          cases h₁ with
          | none =>
            have hr₁nil : r₁ = [] := hr₁ rfl; subst hr₁nil
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, sp.1, sp.2,
              splitRight_fst_eq_nil_of_snd_none, rfl, by simp [targetQ1, hh₁], hsp_join,
              by simp [phase1Entry, sp], by simp [sp]⟩)))))
          | some d =>
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, r₁, [], sp.1, d, sp.2,
              splitRight_fst_eq_nil_of_snd_none, rfl,
              by simp [targetQ1, hh₁, List.append_assoc], hsp_join,
              by simp [phase1Entry, sp], by simp [List.append_assoc, sp]⟩)))))
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
    · -- q1Pop
      rcases htr with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
      · rcases h with rfl; cases hsrc
      · rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨k', h₂'', x, rfl⟩
        obtain ⟨hk', hh₂''⟩ := TwoQState.q1Pop.inj hsrc
        subst k'; subst h₂''
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, hq''⟩
        simp only [List.nil_append] at hq''; subst q''
        cases r₁ using List.reverseRecOn with
        | nil =>
          simp only [List.map_nil, List.append_nil] at hqeq
          exact False.elim (twoQData_append_ne (by intro h; cases h) hqeq)
        | append_singleton r₁' y =>
          have hqeq' : ([.sep] ++ r₂'.map .data ++ [.dollar] ++ r₁'.map .data) ++ [.data y] =
              ζ' ++ [.data x] := by simpa [List.append_assoc] using hqeq
          have hζ := List.append_inj_left' hqeq' rfl
          have hy := TwoQData.data.inj (List.cons.inj (List.append_inj_right' hqeq' rfl)).1
          subst y; subst hζ
          exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, r₁', [], r₂',
            x, h₂', hr₂', rfl, by simp [List.append_assoc], rfl, rfl,
            by simp [List.append_assoc]⟩))))))⟩
      · rcases h with ⟨k', h₂'', rfl⟩
        obtain ⟨hk', hh₂''⟩ := TwoQState.q1Pop.inj hsrc
        subst k'; subst h₂''
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, rfl⟩
        cases r₁ using List.reverseRecOn with
        | nil =>
          simp only [List.map_nil, List.append_nil] at hqeq
          have hζ := List.append_inj_left' hqeq rfl; subst hζ
          let sp := splitRight (getTr k).enq₁
          exact ⟨rfl, Or.inl ⟨sp.1, r₂', sp.2, h₂', splitRight_fst_eq_nil_of_snd_none, hr₂',
            by simp [sp, joinRight_splitRight], rfl, rfl, by simp [sp, List.append_assoc]⟩⟩
        | append_singleton r₁' y =>
          have hqeq' : ([.sep] ++ r₂'.map .data ++ [.dollar] ++ r₁'.map .data) ++ [.data y] =
              ζ' ++ [.dollar] := by simpa [List.append_assoc] using hqeq
          exact False.elim (twoQData_append_ne (by intro h; cases h) hqeq')
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
    · -- q1Copy
      rcases htr with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
      · rcases h with rfl; cases hsrc
      · rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨k', h₁'', h₂'', x, rfl⟩
        obtain ⟨hk', hh₁'', hh₂''⟩ := TwoQState.q1Copy.inj hsrc
        subst k'; subst h₁''; subst h₂''
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, rfl⟩
        cases l₁₁ using List.reverseRecOn with
        | nil =>
          simp only [List.map_nil, List.append_nil] at hqeq
          exact False.elim (twoQData_append_ne (by intro h; cases h) hqeq)
        | append_singleton l₁₁' y =>
          have hqeq' : (l₁₂.map .data ++ [.sep] ++ r₂'.map .data ++ [.dollar] ++ l₁₁'.map .data) ++
              [.data y] = ζ' ++ [.data x] := by simpa [List.append_assoc] using hqeq
          have hζ := List.append_inj_left' hqeq' rfl
          have hy := TwoQData.data.inj (List.cons.inj (List.append_inj_right' hqeq' rfl)).1
          subst y; subst hζ
          exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, l₁₁', x :: l₁₂,
            r₂', d₁', h₂', hr₂', rfl, by simp [List.append_assoc], rfl, rfl,
            by simp [List.append_assoc]⟩))))))⟩
      · rcases h with ⟨k', h₁'', h₂'', rfl⟩
        obtain ⟨hk', hh₁'', hh₂''⟩ := TwoQState.q1Copy.inj hsrc
        subst k'; subst h₁''; subst h₂''
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, rfl⟩
        cases l₁₁ using List.reverseRecOn with
        | nil =>
          simp only [List.map_nil, List.append_nil] at hqeq
          have hζ := List.append_inj_left' hqeq rfl; subst hζ
          exact ⟨rfl, Or.inl ⟨(getTr k).enq₁ ++ l₁₂, r₂', some d₁', h₂', by simp, hr₂',
            by simp [joinRight, List.append_assoc], rfl, rfl, by simp [List.append_assoc]⟩⟩
        | append_singleton l₁₁' y =>
          have hqeq' : (l₁₂.map .data ++ [.sep] ++ r₂'.map .data ++ [.dollar] ++ l₁₁'.map .data) ++
              [.data y] = ζ' ++ [.dollar] := by simpa [List.append_assoc] using hqeq
          exact False.elim (twoQData_append_ne (by intro h; cases h) hqeq')
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
    · -- q1PutEmpty
      rcases htr with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
      · rcases h with rfl; cases hsrc
      · rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨k', h₂'', rfl⟩
        obtain ⟨hk', hh₂''⟩ := TwoQState.q1PutEmpty.inj hsrc
        subst k'; subst h₂''
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, rfl⟩
        have hζ := List.append_inj_left' hqeq rfl; subst hζ
        let sp := splitRight (getTr k).enq₁
        exact ⟨rfl, Or.inl ⟨sp.1, r₂', sp.2, h₂', splitRight_fst_eq_nil_of_snd_none, hr₂',
          by simp [sp, joinRight_splitRight], rfl, rfl, by simp [sp, List.append_assoc]⟩⟩
  · -- htrans_conv
    rintro ⟨s, q₁, q₂⟩ ⟨s', q'⟩ ht
    rcases ht with ⟨hp, hp'⟩ |
      ⟨k, r₁, r₂, h₁, hm₁, hr₁, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨k, r₁, l₂₁, l₂₂, h₁, d₂', hm₁, hr₁, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨k, r₁, h₁, hm₁, hr₁, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨k, r₁, r₂', h₂', hr₂', rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨k, l₁₁, l₁₂, r₂', d₁', h₂', hr₂', rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨k, r₂', h₂', hr₂', rfl, rfl, rfl, rfl, rfl⟩
    · -- init'
      cases hp; cases hp'
      refine ⟨(.main Q.init none none, [.sep]),
        .single _ ⟨⟨.init', .tau, .empty, [.sep], .main Q.init none none⟩,
          Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            rfl)))))))))), rfl, rfl, rfl, ⟨rfl, rfl⟩⟩,
        ⟨[], [], none, none, fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl, rfl, rfl⟩⟩
    · -- q2Pop
      cases r₂ using List.reverseRecOn with
      | nil =>
        let sp := splitRight (getTr k).enq₂
        have hst : M.toProcessGraph.lts.Tr
            (.q2Pop k h₁, [.dollar] ++ r₁.map .data ++ [.sep] ++ [].map .data)
            .tau
            (phase1Entry (getTr k).head₁ k h₁ sp.2,
              [.sep] ++ sp.1.map .data ++ [.dollar] ++ r₁.map .data) := by
          refine ⟨⟨.q2Pop k h₁, .tau, .elem .sep, .sep :: sp.1.map .data,
            phase1Entry (getTr k).head₁ k h₁ sp.2⟩,
            Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              ⟨k, h₁, rfl⟩)))))))), rfl, rfl, rfl,
            ⟨[.dollar] ++ r₁.map .data, by simp, by simp [List.append_assoc]⟩⟩
        obtain ⟨p', hτ, hsy⟩ :=
          hconv_phase1 k r₁ sp.1 h₁ sp.2 hm₁ hr₁ splitRight_fst_eq_nil_of_snd_none
        exact ⟨p', hτ.head _ hst, by simpa [sp, joinRight_splitRight] using hsy⟩
      | append_singleton r₂' x =>
        have hst : M.toProcessGraph.lts.Tr
            (.q2Pop k h₁, [.dollar] ++ r₁.map .data ++ [.sep] ++ (r₂' ++ [x]).map .data)
            .tau
            (.q2Copy k h₁ (some x), [.dollar] ++ r₁.map .data ++ [.sep] ++ r₂'.map .data) := by
          refine ⟨⟨.q2Pop k h₁, .tau, .elem (.data x), [], .q2Copy k h₁ (some x)⟩,
            Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              ⟨k, h₁, x, rfl⟩))))))))), rfl, rfl, rfl,
            ⟨[.dollar] ++ r₁.map .data ++ [.sep] ++ r₂'.map .data,
              by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
        obtain ⟨p', hτ, hsy⟩ := hconv_q2Copy k r₁ r₂' [] h₁ x hm₁ hr₁
        have hτ' : M.toProcessGraph.lts.TauSteps
            (.q2Copy k h₁ (some x), [.dollar] ++ r₁.map .data ++ [.sep] ++ r₂'.map .data) p' := by
          simpa [List.append_assoc] using hτ
        exact ⟨p', hτ'.head _ hst, by simpa [List.append_assoc] using hsy⟩
    · -- q2Copy
      exact hconv_q2Copy k r₁ l₂₁ l₂₂ h₁ d₂' hm₁ hr₁
    · -- q2PutEmpty
      let sp := splitRight (getTr k).enq₂
      have hst : M.toProcessGraph.lts.Tr
          (.q2PutEmpty k h₁, [.dollar] ++ r₁.map .data ++ [.sep])
          .tau
          (phase1Entry (getTr k).head₁ k h₁ sp.2,
            [.sep] ++ sp.1.map .data ++ [.dollar] ++ r₁.map .data) := by
        refine ⟨⟨.q2PutEmpty k h₁, .tau, .elem .sep, .sep :: sp.1.map .data,
          phase1Entry (getTr k).head₁ k h₁ sp.2⟩,
          Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, h₁, rfl⟩))))), rfl, rfl, rfl,
          ⟨[.dollar] ++ r₁.map .data, by simp, by simp [List.append_assoc]⟩⟩
      obtain ⟨p', hτ, hsy⟩ :=
        hconv_phase1 k r₁ sp.1 h₁ sp.2 hm₁ hr₁ splitRight_fst_eq_nil_of_snd_none
      exact ⟨p', hτ.head _ hst, by simpa [sp, joinRight_splitRight] using hsy⟩
    · -- q1Pop
      exact hconv_q1Pop k r₁ r₂' h₂' hr₂'
    · -- q1Copy
      refine ⟨(.main (getTr k).dst (some d₁') h₂',
        ((getTr k).enq₁ ++ l₁₁ ++ l₁₂).map .data ++ [.sep] ++ r₂'.map .data),
        hconv_q1Copy k l₁₁ l₁₂ r₂' d₁' h₂',
        ⟨(getTr k).enq₁ ++ l₁₁ ++ l₁₂, r₂', some d₁', h₂', by simp, hr₂',
          by simp [joinRight, List.append_assoc], rfl, rfl, rfl⟩⟩
    · -- q1PutEmpty
      exact hconv_q1Empty k r₂' h₂' hr₂'

end TwoQueueAutomaton

end Papers.arxiv_2502_08345
