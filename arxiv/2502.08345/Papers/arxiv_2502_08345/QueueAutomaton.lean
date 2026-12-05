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

public import Papers.arxiv_2502_08345.LTS

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Queue Automata and Normal Forms

This module formalizes Definitions 5–8 and Lemmas 1–2 of Section 3 (Queue Automata) of
Baeten and Luttik, *The Queue Automaton Revisited* (`arXiv:2502.08345`).

## Main definitions

- `QueueHead`, `QATransition`, `QueueAutomaton`: queue automaton (Definition 5).
- `stepQueue`, `QueueAutomaton.toProcessGraph`: process graph of a queue automaton (Definition 6).
- `QueueAutomaton.language`, `QueueAutomaton.process`: accepted language and process
  (Definition 7).
- `QATransition.IsSingletonEnqueue`, `QATransition.IsSeparateDequeue`,
  `QueueAutomaton.IsNormalForm`: singleton enqueues and separate dequeues (Definition 8).

## Main results

- `QueueAutomaton.exists_noAny_branchingBisim`: Lemma 1 (`stardollar`) — eliminating `a[*/δ]`
  transitions preserves the process (and language).
- `QueueAutomaton.exists_normalForm_branchingBisim`: Lemma 2 (`singenqsepdeq`) — every queue
  automaton has a branching-bisimilar normal-form queue automaton (only singleton enqueues and
  separate dequeues) with the same process and language.
- `QueueAutomaton.exists_typeZero_strongBisim`: any queue automaton in universe `u` has a strongly
  bisimilar copy in universe `0`.
-/

public section

namespace Papers.arxiv_2502_08345

universe u v

/-! ## Definitions 5, 6, 7: Queue automata, their process graphs, languages, and processes -/

/-- Queue head test/dequeue mode `𝒟 ∪ {ε, *}` in a queue automaton transition (Definition 5). -/
inductive QueueHead (D : Type u) : Type u where
  /-- Require empty queue (`ε`). -/
  | empty : QueueHead D
  /-- Enqueue without inspecting or dequeueing the head (`*`). -/
  | any : QueueHead D
  /-- Require and dequeue `d` at the head of the queue (`d ∈ 𝒟`). -/
  | elem (d : D) : QueueHead D
  deriving DecidableEq

/-- A single transition `s →^{a[h / enq]} t` of a queue automaton (Definition 5). -/
@[ext]
structure QATransition (S : Type u) (A : Type v) (D : Type u) where
  /-- Source control state. -/
  src : S
  /-- Action label in `𝒜_τ`. -/
  act : ActTau A
  /-- Queue head guard / dequeue symbol in `𝒟 ∪ {ε, *}`. -/
  head : QueueHead D
  /-- String `δ ∈ 𝒟*` enqueued onto the tail (left) of the queue. -/
  enq : List D
  /-- Target control state. -/
  dst : S

/-- A queue automaton `Q = (𝒮, 𝒜, 𝒟, →, ↑, ↓)` (Definition 5). -/
structure QueueAutomaton (A : Type v) where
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
  /-- Finite transition relation `→ ⊆ 𝒮 × 𝒜_τ × (𝒟 ∪ {ε, *}) × 𝒟* × 𝒮`. -/
  transitions : Set (QATransition State A Data)
  /-- The transition set is finite. -/
  transitions_finite : transitions.Finite
  /-- Initial control state `↑ ∈ 𝒮`. -/
  init : State
  /-- Final (accepting) control states `↓ ⊆ 𝒮`. -/
  final : State → Prop

/-- Single-queue update relation matching Definition 6:
queue tail (enqueue end) is on the left (`δ ++ ζ`) and head (dequeue end) is on the right
(`ζ ++ [d]`). -/
@[expose]
def stepQueue {D : Type u} (h : QueueHead D) (enq : List D) (q q' : List D) : Prop :=
  match h with
  | .empty => q = [] ∧ q' = enq
  | .any => q' = enq ++ q
  | .elem d => ∃ ζ, q = ζ ++ [d] ∧ q' = enq ++ ζ

/-- Characterization of `stepQueue` for an empty-queue guard `ε/δ`. -/
theorem stepQueue_empty_iff {D : Type u} {enq q q' : List D} :
    stepQueue .empty enq q q' ↔ q = [] ∧ q' = enq := Iff.rfl

/-- Characterization of `stepQueue` for an unconditional enqueue `*/δ`. -/
@[simp]
theorem stepQueue_any_iff {D : Type u} {enq q q' : List D} :
    stepQueue .any enq q q' ↔ q' = enq ++ q := Iff.rfl

/-- Characterization of `stepQueue` for a dequeue transition `d/δ`. -/
theorem stepQueue_elem_iff {D : Type u} {d : D} {enq q q' : List D} :
    stepQueue (.elem d) enq q q' ↔ ∃ ζ, q = ζ ++ [d] ∧ q' = enq ++ ζ := Iff.rfl

namespace QueueAutomaton

variable {A : Type v} (Q : QueueAutomaton.{u, v} A)

/-- The process graph associated with a queue automaton `Q` (Definition 6). -/
@[expose]
def toProcessGraph : ProcessGraph.{u, v} A where
  State := Q.State × List Q.Data
  lts :=
    { Tr := fun p a p' ↦
        ∃ u ∈ Q.transitions, u.src = p.1 ∧ u.act = a ∧ u.dst = p'.1 ∧
          stepQueue u.head u.enq p.2 p'.2
      Term := fun p ↦ Q.final p.1 }
  init := (Q.init, [])

/-- Transition characterization for `Q.toProcessGraph`. -/
theorem toProcessGraph_tr_iff {p p' : Q.State × List Q.Data} {a : ActTau A} :
    Q.toProcessGraph.lts.Tr p a p' ↔
      ∃ u ∈ Q.transitions, u.src = p.1 ∧ u.act = a ∧ u.dst = p'.1 ∧
        stepQueue u.head u.enq p.2 p'.2 := Iff.rfl

/-- Termination characterization for `Q.toProcessGraph`. -/
@[simp]
theorem toProcessGraph_term_iff {p : Q.State × List Q.Data} :
    Q.toProcessGraph.lts.Term p ↔ Q.final p.1 := Iff.rfl

/-- The language accepted by a queue automaton `Q`, `ℒ(Q)` (Definition 7). -/
@[expose]
def language : Language A :=
  Q.toProcessGraph.language

/-- The process of a queue automaton `Q`, `𝒫(Q)` (Definition 7). -/
@[expose]
def process : ProcessGraph.Process.{u, v} A :=
  Q.toProcessGraph.toProcess

/-- A queue automaton has no `a[*/δ]`-labelled transitions. -/
@[expose]
def HasNoAnyTransitions : Prop :=
  ∀ u ∈ Q.transitions, u.head ≠ .any

/-- Every queue automaton in universe `u` has a strongly bisimilar copy in universe `0`. -/
theorem exists_typeZero_strongBisim :
    ∃ Q₀ : QueueAutomaton.{0, v} A, Q.toProcessGraph.StrongBisim Q₀.toProcessGraph := by
  classical
  have := Q.stateFinite
  have := Q.dataFinite
  have := Q.stateNonempty
  have := Q.dataNonempty
  let _ : Fintype Q.State := Fintype.ofFinite Q.State
  let _ : Fintype Q.Data := Fintype.ofFinite Q.Data
  let eS : Q.State ≃ Fin (Fintype.card Q.State) := Fintype.equivFin Q.State
  let eD : Q.Data ≃ Fin (Fintype.card Q.Data) := Fintype.equivFin Q.Data
  let mapHead : QueueHead Q.Data → QueueHead (Fin (Fintype.card Q.Data)) := fun
    | .empty => .empty
    | .any => .any
    | .elem d => .elem (eD d)
  let mapTr : QATransition Q.State A Q.Data →
      QATransition (Fin (Fintype.card Q.State)) A (Fin (Fintype.card Q.Data)) := fun u ↦
    ⟨eS u.src, u.act, mapHead u.head, u.enq.map eD, eS u.dst⟩
  let Q₀ : QueueAutomaton.{0, v} A :=
    { State := Fin (Fintype.card Q.State)
      Data := Fin (Fintype.card Q.Data)
      stateFinite := inferInstance
      stateNonempty := ⟨eS Q.init⟩
      actFinite := Q.actFinite
      actNonempty := Q.actNonempty
      dataFinite := inferInstance
      dataNonempty := ⟨eD Q.dataNonempty.some⟩
      transitions := mapTr '' Q.transitions
      transitions_finite := Q.transitions_finite.image mapTr
      init := eS Q.init
      final := fun s ↦ Q.final (eS.symm s) }
  refine ⟨Q₀, ProcessGraph.StrongBisim.of_het (R := fun p p' ↦ p'.1 = eS p.1 ∧ p'.2 = p.2.map eD)
    ⟨?_, ?_, ?_, ?_⟩ ⟨rfl, rfl⟩⟩
  · rintro ⟨s, q⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ a ⟨t, q'⟩ ⟨u, hu, rfl, rfl, rfl, hsq⟩
    refine ⟨(eS u.dst, q'.map eD), ⟨mapTr u, ⟨u, hu, rfl⟩, rfl, rfl, rfl, ?_⟩, ⟨rfl, rfl⟩⟩
    cases hh : u.head with
    | empty =>
      rw [hh] at hsq; rcases hsq with ⟨rfl, rfl⟩; simp [mapTr, mapHead, hh, stepQueue_empty_iff]
    | any =>
      rw [hh] at hsq; rcases hsq with rfl; simp [mapTr, mapHead, hh]
    | elem d =>
      rw [hh] at hsq; rcases hsq with ⟨ζ, rfl, rfl⟩
      simp [mapTr, mapHead, hh, stepQueue_elem_iff]
  · rintro ⟨s, q⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ a ⟨t₀, q₀'⟩ ⟨tr, ⟨u, hu, rfl⟩, hsrc, hact, hdst, hsq⟩
    have hs : u.src = s := eS.injective hsrc
    subst hs; rcases hact with rfl; rcases hdst with rfl
    cases hh : u.head with
    | empty =>
      simp only [mapTr, mapHead, hh, stepQueue_empty_iff] at hsq
      rcases hsq with ⟨hqnil, rfl⟩
      have hq : q = [] := List.map_eq_nil_iff.mp hqnil; subst hq
      exact ⟨(u.dst, u.enq), ⟨u, hu, rfl, rfl, rfl, by simp [hh, stepQueue_empty_iff]⟩, ⟨rfl, rfl⟩⟩
    | any =>
      simp only [mapTr, mapHead, hh, stepQueue_any_iff] at hsq
      rcases hsq with rfl
      exact ⟨(u.dst, u.enq ++ q), ⟨u, hu, rfl, rfl, rfl, by simp [hh]⟩, ⟨rfl, by simp⟩⟩
    | elem d =>
      simp only [mapTr, mapHead, hh, stepQueue_elem_iff] at hsq
      rcases hsq with ⟨ζ₀, hqeq, rfl⟩
      cases q using List.reverseRecOn with
      | nil => simp at hqeq
      | append_singleton ζ x =>
        simp only [List.map_append, List.map_singleton] at hqeq
        have hζ := List.append_inj_left' hqeq rfl
        have hx := eD.injective (List.cons.inj (List.append_inj_right' hqeq rfl)).1
        subst hx
        exact ⟨(u.dst, u.enq ++ ζ), ⟨u, hu, rfl, rfl, rfl, by simp [hh, stepQueue_elem_iff]⟩,
          ⟨rfl, by simp [← hζ]⟩⟩
  · rintro ⟨s, q⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ ht
    simpa [Q₀] using ht
  · rintro ⟨s, q⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ ht
    simpa [Q₀] using ht

end QueueAutomaton

/-! ## Definition 8: Singleton enqueues and separate dequeues -/

namespace QATransition

variable {S : Type u} {A : Type v} {D : Type u}

/-- A transition is a singleton enqueue iff it has the form `a[*/d]` for some `d ∈ 𝒟`
(Definition 8). -/
@[expose]
def IsSingletonEnqueue (u : QATransition S A D) : Prop :=
  u.head = .any ∧ ∃ d : D, u.enq = [d]

/-- A transition is a separate dequeue iff it has the form `a[ε/ε]` or `a[d/ε]` (Definition 8). -/
@[expose]
def IsSeparateDequeue (u : QATransition S A D) : Prop :=
  u.enq = [] ∧ (u.head = .empty ∨ ∃ d : D, u.head = .elem d)

end QATransition

/-- A queue automaton has only singleton enqueues and separate dequeues (Definition 8). -/
@[expose]
def QueueAutomaton.IsNormalForm {A : Type v} (Q : QueueAutomaton.{u, v} A) : Prop :=
  ∀ u ∈ Q.transitions, u.IsSingletonEnqueue ∨ u.IsSeparateDequeue

/-! ## Shared list helpers -/

private theorem list_append_none_eq_append_some {D : Type u} {l₁ l₂ : List (Option D)} {d : D} :
    l₁ ++ [none] ≠ l₂ ++ [some d] := by
  intro h
  have h' := List.append_inj_right' h rfl
  cases (List.cons.inj h').1

/-! ## Lemma 1 (`stardollar`): Eliminating `a[*/δ]` transitions -/

namespace QueueAutomaton

/-- Lemma 1 (`stardollar`): For every queue automaton `Q`, there exists a queue automaton `Q'`
without any `a[*/δ]`-labelled transitions whose process graph is branching bisimilar to `Q`
(hence having the same process and language). -/
theorem exists_noAny_branchingBisim {A : Type v} (Q : QueueAutomaton.{u, v} A) :
    ∃ Q' : QueueAutomaton.{u, v} A,
      Q'.HasNoAnyTransitions ∧ Q.toProcessGraph.BranchingBisim Q'.toProcessGraph := by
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
  let State' := Q.State ⊕ ULift.{u, 0} (Fin K)
  let Data' := Option Q.Data
  let T1 : Set (QATransition State' A Data') :=
    (fun k : Fin K ↦
      match (getTr k).head with
      | .empty => ⟨.inl (getTr k).src, (getTr k).act, .empty, (getTr k).enq.map some,
          .inl (getTr k).dst⟩
      | .elem d => ⟨.inl (getTr k).src, (getTr k).act, .elem (some d), (getTr k).enq.map some,
          .inl (getTr k).dst⟩
      | .any => ⟨.inl (getTr k).src, (getTr k).act, .empty, (getTr k).enq.map some,
          .inl (getTr k).dst⟩) '' Set.univ
  let T2 : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (d : Q.Data), (getTr k).head = .any ∧
      tr = ⟨.inl (getTr k).src, (getTr k).act, .elem (some d), [some d, none],
        .inr (ULift.up k)⟩ }
  let T3 : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (d : Q.Data), (getTr k).head = .any ∧
      tr = ⟨.inr (ULift.up k), .tau, .elem (some d), [some d], .inr (ULift.up k)⟩ }
  let T4 : Set (QATransition State' A Data') :=
    { tr | ∃ k : Fin K, (getTr k).head = .any ∧
      tr = ⟨.inr (ULift.up k), .tau, .elem none, (getTr k).enq.map some, .inl (getTr k).dst⟩ }
  let T' : Set (QATransition State' A Data') := T1 ∪ T2 ∪ T3 ∪ T4
  have hT'_fin : T'.Finite := by
    have h1 : T1.Finite := Set.finite_univ.image _
    have h2 : T2.Finite := by
      refine (Set.finite_univ.image (fun p : Fin K × Q.Data ↦
        (⟨.inl (getTr p.1).src, (getTr p.1).act, .elem (some p.2), [some p.2, none],
          .inr (ULift.up p.1)⟩ : QATransition State' A Data'))).subset ?_
      rintro _ ⟨k, d, _, rfl⟩
      exact ⟨(k, d), trivial, rfl⟩
    have h3 : T3.Finite := by
      refine (Set.finite_univ.image (fun p : Fin K × Q.Data ↦
        (⟨.inr (ULift.up p.1), .tau, .elem (some p.2), [some p.2],
          .inr (ULift.up p.1)⟩ : QATransition State' A Data'))).subset ?_
      rintro _ ⟨k, d, _, rfl⟩
      exact ⟨(k, d), trivial, rfl⟩
    have h4 : T4.Finite := by
      refine (Set.finite_univ.image (fun k : Fin K ↦
        (⟨.inr (ULift.up k), .tau, .elem none, (getTr k).enq.map some,
          .inl (getTr k).dst⟩ : QATransition State' A Data'))).subset ?_
      rintro _ ⟨k, _, rfl⟩
      exact ⟨k, trivial, rfl⟩
    exact ((h1.union h2).union h3).union h4
  let Q' : QueueAutomaton.{u, v} A :=
    { State := State'
      Data := Data'
      stateFinite := inferInstance
      stateNonempty := ⟨.inl Q.init⟩
      actFinite := Q.actFinite
      actNonempty := Q.actNonempty
      dataFinite := inferInstance
      dataNonempty := ⟨none⟩
      transitions := T'
      transitions_finite := hT'_fin
      init := .inl Q.init
      final := fun s ↦ match s with | .inl x => Q.final x | .inr _ => False }
  refine ⟨Q', ?_, ?_⟩
  · intro tr htr
    rcases htr with ((⟨k, _, rfl⟩ | ⟨k, d, _, rfl⟩) | ⟨k, d, _, rfl⟩) | ⟨k, _, rfl⟩
    · cases h : (getTr k).head <;> simp [h]
    · simp
    · simp
    · simp
  · let Sync : (Q.State × List Q.Data) → (State' × List Data') → Prop :=
      fun p p' ↦ p'.1 = .inl p.1 ∧ p'.2 = p.2.map some
    let Trans : (Q.State × List Q.Data) → (State' × List Data') → Prop :=
      fun p p' ↦ ∃ (k : Fin K) (d : Q.Data) (ζ₁ ζ₂ : List Q.Data),
        (getTr k).head = .any ∧ p.1 = (getTr k).dst ∧
        p.2 = (getTr k).enq ++ ζ₁ ++ ζ₂ ++ [d] ∧
        p'.1 = .inr (ULift.up k) ∧
        p'.2 = ζ₂.map some ++ [some d, none] ++ ζ₁.map some
    refine ProcessGraph.BranchingBisim.of_het
      (IsBranchingBisimHet.of_synced Sync Trans ?_ ?_ ?_ ?_ ?_ ?_) (Or.inl ⟨rfl, rfl⟩)
    · -- hsync_fwd
      rintro ⟨s, q⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ a ⟨t, q'⟩ ⟨u, hu, rfl, rfl, rfl, hsq⟩
      let k : Fin K := e ⟨u, Q.transitions_finite.mem_toFinset.mpr hu⟩
      have hk : getTr k = u := by simp [getTr, k]
      cases hh : u.head with
      | empty =>
        rw [hh] at hsq
        rcases hsq with ⟨rfl, rfl⟩
        refine ⟨(.inl u.dst, u.enq.map some), ?_, Or.inl ⟨rfl, rfl⟩⟩
        refine ⟨⟨.inl u.src, u.act, .empty, u.enq.map some, .inl u.dst⟩, ?_, rfl, rfl, rfl,
          ⟨rfl, rfl⟩⟩
        exact Or.inl (Or.inl (Or.inl ⟨k, trivial, by simp [hk, hh]⟩))
      | elem d =>
        rw [hh] at hsq
        rcases hsq with ⟨ζ, rfl, rfl⟩
        refine ⟨(.inl u.dst, (u.enq ++ ζ).map some), ?_, Or.inl ⟨rfl, rfl⟩⟩
        refine ⟨⟨.inl u.src, u.act, .elem (some d), u.enq.map some, .inl u.dst⟩, ?_,
          rfl, rfl, rfl, ⟨ζ.map some, by simp, by simp⟩⟩
        exact Or.inl (Or.inl (Or.inl ⟨k, trivial, by simp [hk, hh]⟩))
      | any =>
        rw [hh] at hsq
        rcases hsq with rfl
        cases q using List.reverseRecOn with
        | nil =>
          refine ⟨(.inl u.dst, u.enq.map some), ?_, Or.inl ⟨rfl, by simp⟩⟩
          refine ⟨⟨.inl u.src, u.act, .empty, u.enq.map some, .inl u.dst⟩, ?_, rfl, rfl, rfl,
            ⟨rfl, rfl⟩⟩
          exact Or.inl (Or.inl (Or.inl ⟨k, trivial, by simp [hk, hh]⟩))
        | append_singleton ζ d =>
          refine ⟨(.inr (ULift.up k), [some d, none] ++ ζ.map some), ?_,
            Or.inr ⟨k, d, ζ, [], by rw [hk, hh], by rw [hk], by simp [hk], rfl, by simp⟩⟩
          refine ⟨⟨.inl u.src, u.act, .elem (some d), [some d, none], .inr (ULift.up k)⟩, ?_,
            rfl, rfl, rfl, ⟨ζ.map some, by simp, by simp⟩⟩
          exact Or.inl (Or.inl (Or.inr ⟨k, d, by rw [hk, hh], by simp [hk]⟩))
    · -- hsync_bwd
      rintro ⟨s, q⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ a ⟨s', q'⟩ ⟨tr, htr, hsrc, hact, hdst, hsq⟩
      rcases htr with ((⟨k, _, rfl⟩ | ⟨k, d, hkany, rfl⟩) | ⟨k, d, _, rfl⟩) | ⟨k, _, rfl⟩
      · cases hh : (getTr k).head with
        | empty =>
          simp only [hh] at hsrc hact hdst hsq
          rcases Sum.inl.inj hsrc with rfl; rcases hact with rfl; rcases hdst with rfl
          rcases hsq with ⟨hqnil, rfl⟩
          have hq : q = [] := List.map_eq_nil_iff.mp hqnil
          subst hq
          exact Or.inl ⟨((getTr k).dst, (getTr k).enq),
            ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl, by simp [hh, stepQueue_empty_iff]⟩,
            Or.inl ⟨rfl, rfl⟩⟩
        | elem d =>
          simp only [hh] at hsrc hact hdst hsq
          rcases Sum.inl.inj hsrc with rfl; rcases hact with rfl; rcases hdst with rfl
          rcases hsq with ⟨ζ', hqeq, rfl⟩
          cases q using List.reverseRecOn with
          | nil => simp at hqeq
          | append_singleton ζ x =>
            simp only [List.map_append, List.map_singleton] at hqeq
            have hζ := List.append_inj_left' hqeq rfl
            have hx := Option.some.inj (List.cons.inj (List.append_inj_right' hqeq rfl)).1
            subst hx
            exact Or.inl ⟨((getTr k).dst, (getTr k).enq ++ ζ),
              ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl, by simp [hh, stepQueue_elem_iff]⟩,
              Or.inl ⟨rfl, by simp [← hζ]⟩⟩
        | any =>
          simp only [hh] at hsrc hact hdst hsq
          rcases Sum.inl.inj hsrc with rfl; rcases hact with rfl; rcases hdst with rfl
          rcases hsq with ⟨hqnil, rfl⟩
          have hq : q = [] := List.map_eq_nil_iff.mp hqnil
          subst hq
          exact Or.inl ⟨((getTr k).dst, (getTr k).enq),
            ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl, by simp [hh]⟩,
            Or.inl ⟨rfl, rfl⟩⟩
      · rcases Sum.inl.inj hsrc with rfl; rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, rfl⟩
        cases q using List.reverseRecOn with
        | nil => simp at hqeq
        | append_singleton ζ x =>
          simp only [List.map_append, List.map_singleton] at hqeq
          have hζ := List.append_inj_left' hqeq rfl
          have hx : x = d := Option.some.inj (List.cons.inj (List.append_inj_right' hqeq rfl)).1
          subst x
          exact Or.inl ⟨((getTr k).dst, (getTr k).enq ++ ζ ++ [d]),
            ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl, by simp [hkany, List.append_assoc]⟩,
            Or.inr ⟨k, d, ζ, [], hkany, rfl, by simp, rfl, by simp [← hζ]⟩⟩
      · cases hsrc
      · cases hsrc
    · -- hsync_term
      rintro ⟨s, q⟩ ⟨_, _⟩ ⟨rfl, rfl⟩
      rfl
    · -- htrans_not_term
      rintro ⟨t, q⟩ ⟨_, _⟩ ⟨k, d, ζ₁, ζ₂, _, _, _, rfl, _⟩ ht
      exact ht
    · -- htrans_bwd
      rintro ⟨t, q⟩ ⟨_, _⟩ ⟨k, d, ζ₁, ζ₂, hkany, rfl, rfl, rfl, rfl⟩ a ⟨s', q'⟩
        ⟨tr, htr, hsrc, hact, hdst, hsq⟩
      rcases htr with ((⟨k', _, rfl⟩ | ⟨k', d', _, rfl⟩) | ⟨k', x, _, rfl⟩) | ⟨k', _, rfl⟩
      · cases hh : (getTr k').head <;> simp [hh] at hsrc
      · cases hsrc
      · have hk' : k' = k := ULift.up.inj (Sum.inr.inj hsrc)
        subst k'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, rfl⟩
        cases ζ₁ using List.reverseRecOn with
        | nil =>
          simp only [List.map_nil, List.append_nil] at hqeq
          have hbad : (ζ₂.map some ++ [some d]) ++ [none] = ζ' ++ [some x] := by
            simpa [List.append_assoc] using hqeq
          exact False.elim (list_append_none_eq_append_some hbad)
        | append_singleton ζ₁' y =>
          have hqeq' : (ζ₂.map some ++ [some d, none] ++ ζ₁'.map some) ++ [some y] =
              ζ' ++ [some x] := by
            simpa [List.append_assoc] using hqeq
          have hζ := List.append_inj_left' hqeq' rfl
          have hy := Option.some.inj (List.cons.inj (List.append_inj_right' hqeq' rfl)).1
          subst hy
          refine ⟨rfl, Or.inr ⟨k, d, ζ₁', y :: ζ₂, hkany, rfl, ?_, rfl, ?_⟩⟩
          · simp [List.append_assoc]
          · simp [← hζ, List.append_assoc]
      · have hk' : k' = k := ULift.up.inj (Sum.inr.inj hsrc)
        subst k'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, rfl⟩
        cases ζ₁ using List.reverseRecOn with
        | nil =>
          have hqeq' : (ζ₂.map some ++ [some d]) ++ [none] = ζ' ++ [none] := by
            simpa [List.append_assoc] using hqeq
          have hζ := List.append_inj_left' hqeq' rfl
          exact ⟨rfl, Or.inl ⟨rfl, by simp [← hζ, List.append_assoc]⟩⟩
        | append_singleton ζ₁' y =>
          have hqeq' : (ζ₂.map some ++ [some d, none] ++ ζ₁'.map some) ++ [some y] =
              ζ' ++ [none] := by
            simpa [List.append_assoc] using hqeq
          exact False.elim (list_append_none_eq_append_some hqeq'.symm)
    · -- htrans_conv
      rintro ⟨t, q⟩ ⟨_, _⟩ ⟨k, d, ζ₁, ζ₂, hkany, rfl, rfl, rfl, rfl⟩
      refine ⟨(.inl (getTr k).dst, ((getTr k).enq ++ ζ₁ ++ ζ₂ ++ [d]).map some), ?_,
        ⟨rfl, rfl⟩⟩
      induction ζ₁ using List.reverseRecOn generalizing ζ₂ with
      | nil =>
        refine .single _ ⟨⟨.inr (ULift.up k), .tau, .elem none, (getTr k).enq.map some,
          .inl (getTr k).dst⟩, Or.inr ⟨k, hkany, rfl⟩, rfl, rfl, rfl, ?_⟩
        exact ⟨ζ₂.map some ++ [some d], by simp [List.append_assoc], by simp [List.append_assoc]⟩
      | append_singleton ζ₁' x ih =>
        have hstep : Q'.toProcessGraph.lts.Tr
            (.inr (ULift.up k), ζ₂.map some ++ [some d, none] ++ (ζ₁' ++ [x]).map some)
            .tau
            (.inr (ULift.up k), (x :: ζ₂).map some ++ [some d, none] ++ ζ₁'.map some) := by
          refine ⟨⟨.inr (ULift.up k), .tau, .elem (some x), [some x], .inr (ULift.up k)⟩,
            Or.inl (Or.inr ⟨k, x, hkany, rfl⟩), rfl, rfl, rfl, ?_⟩
          exact ⟨ζ₂.map some ++ [some d, none] ++ ζ₁'.map some,
            by simp [List.append_assoc], by simp [List.append_assoc]⟩
        have hrest : Q'.toProcessGraph.lts.TauSteps
            (.inr (ULift.up k), (x :: ζ₂).map some ++ [some d, none] ++ ζ₁'.map some)
            (.inl (getTr k).dst, ((getTr k).enq ++ (ζ₁' ++ [x]) ++ ζ₂ ++ [d]).map some) := by
          have h := ih (x :: ζ₂)
          simp only [List.append_assoc, List.cons_append] at h ⊢
          exact h
        exact hrest.head _ hstep

/-! ## Lemma 2 (`singenqsepdeq`): Normal form with singleton enqueues and separate dequeues -/

/-- State type for the normal-form construction in Lemma 2. -/
private inductive NFState (S : Type u) (D : Type u) (K N : ℕ) : Type u where
  | main (s : S) : NFState S D K N
  | recycle (k : Fin K) : NFState S D K N
  | recyclePut (k : Fin K) (d : D) : NFState S D K N
  | enq (k : Fin K) (i : Fin (N + 1)) : NFState S D K N

private instance instFiniteNFState {S D : Type u} [Finite S] [Finite D] {K N : ℕ} :
    Finite (NFState S D K N) := by
  let f : S ⊕ ULift.{u, 0} (Fin K) ⊕ (ULift.{u, 0} (Fin K) × D) ⊕
      (ULift.{u, 0} (Fin K) × ULift.{u, 0} (Fin (N + 1))) → NFState S D K N := fun
    | .inl s => .main s
    | .inr (.inl k) => .recycle k.down
    | .inr (.inr (.inl (k, d))) => .recyclePut k.down d
    | .inr (.inr (.inr (k, i))) => .enq k.down i.down
  refine Finite.of_surjective f fun
    | .main s => ⟨.inl s, rfl⟩
    | .recycle k => ⟨.inr (.inl ⟨k⟩), rfl⟩
    | .recyclePut k d => ⟨.inr (.inr (.inl (⟨k⟩, d))), rfl⟩
    | .enq k i => ⟨.inr (.inr (.inr (⟨k⟩, ⟨i⟩))), rfl⟩

/-- Lemma 2 (`singenqsepdeq`): Every queue automaton `Q` has a queue automaton `Q'` containing
only singleton enqueues and separate dequeues with the same process (branching bisimilar) and
the same language. -/
theorem exists_normalForm_branchingBisim {A : Type v} (Q : QueueAutomaton.{u, v} A) :
    ∃ Q' : QueueAutomaton.{u, v} A,
      Q'.IsNormalForm ∧
      Q.toProcessGraph.BranchingBisim Q'.toProcessGraph ∧
      Q.language = Q'.language := by
  classical
  have := Q.stateFinite
  have := Q.dataFinite
  have := Q.actFinite
  have := Q.stateNonempty
  have := Q.dataNonempty
  let tFinset : Finset (QATransition Q.State A Q.Data) := Q.transitions_finite.toFinset
  let K : ℕ := Fintype.card { u // u ∈ tFinset }
  let e : { u // u ∈ tFinset } ≃ Fin K := Fintype.equivFin { u // u ∈ tFinset }
  let getTr (k : Fin K) : QATransition Q.State A Q.Data := (e.symm k).1
  have hgetTr_mem (k : Fin K) : getTr k ∈ Q.transitions :=
    Q.transitions_finite.mem_toFinset.mp (e.symm k).2
  let N : ℕ := tFinset.sup (fun u ↦ u.enq.length)
  have hlen_le (k : Fin K) : (getTr k).enq.length ≤ N :=
    Finset.le_sup (f := fun u : QATransition Q.State A Q.Data ↦ u.enq.length) (e.symm k).2
  let State' := NFState Q.State Q.Data K N
  let Data' := Option Q.Data
  -- Group 1: `a[*/ε]` transitions (start recycle with `$`, rotate, drop `$`).
  let TRecStart : Set (QATransition State' A Data') :=
    { tr | ∃ k : Fin K, (getTr k).head = .any ∧ (getTr k).enq = [] ∧
      tr = ⟨.main (getTr k).src, (getTr k).act, .any, [none], .recycle k⟩ }
  let TRecDone : Set (QATransition State' A Data') :=
    { tr | ∃ k : Fin K, (getTr k).head = .any ∧ (getTr k).enq = [] ∧
      tr = ⟨.recycle k, .tau, .elem none, [], .main (getTr k).dst⟩ }
  let TRecPop : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (d : Q.Data), (getTr k).head = .any ∧ (getTr k).enq = [] ∧
      tr = ⟨.recycle k, .tau, .elem (some d), [], .recyclePut k d⟩ }
  let TRecPush : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (d : Q.Data), (getTr k).head = .any ∧ (getTr k).enq = [] ∧
      tr = ⟨.recyclePut k d, .tau, .any, [some d], .recycle k⟩ }
  -- Group 2: `a[*/δ]` with `δ` nonempty.
  let TAnyOne : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (d : Q.Data), (getTr k).head = .any ∧ (getTr k).enq = [d] ∧
      tr = ⟨.main (getTr k).src, (getTr k).act, .any, [some d], .main (getTr k).dst⟩ }
  let TAnyStart : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (m : Fin (N + 1)) (h : m.val + 1 < (getTr k).enq.length),
      (getTr k).head = .any ∧ m.val + 2 = (getTr k).enq.length ∧
      tr = ⟨.main (getTr k).src, (getTr k).act, .any,
        [some ((getTr k).enq[m.val + 1]'h)], .enq k m⟩ }
  -- Group 3: `a[ε/δ]` and `a[d/δ]`.
  let TDeqDirect : Set (QATransition State' A Data') :=
    { tr | ∃ k : Fin K, (getTr k).enq = [] ∧
      ((getTr k).head = .empty ∧
        tr = ⟨.main (getTr k).src, (getTr k).act, .empty, [], .main (getTr k).dst⟩ ∨
       ∃ d : Q.Data, (getTr k).head = .elem d ∧
        tr = ⟨.main (getTr k).src, (getTr k).act, .elem (some d), [], .main (getTr k).dst⟩) }
  let TDeqStart : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (m : Fin (N + 1)), m.val + 1 = (getTr k).enq.length ∧
      ((getTr k).head = .empty ∧
        tr = ⟨.main (getTr k).src, (getTr k).act, .empty, [], .enq k m⟩ ∨
       ∃ d : Q.Data, (getTr k).head = .elem d ∧
        tr = ⟨.main (getTr k).src, (getTr k).act, .elem (some d), [], .enq k m⟩) }
  -- Shared enqueue chain from `.enq k m`.
  let TEnqZero : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (h : 0 < (getTr k).enq.length),
      tr = ⟨.enq k ⟨0, Nat.zero_lt_succ N⟩, .tau, .any,
        [some ((getTr k).enq[0]'h)], .main (getTr k).dst⟩ }
  let TEnqSucc : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (m : Fin (N + 1)) (h : m.val + 1 < (getTr k).enq.length),
      tr = ⟨.enq k ⟨m.val + 1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt h) (hlen_le k))⟩,
        .tau, .any, [some ((getTr k).enq[m.val + 1]'h)], .enq k m⟩ }
  let T' : Set (QATransition State' A Data') :=
    TRecStart ∪ TRecDone ∪ TRecPop ∪ TRecPush ∪
    TAnyOne ∪ TAnyStart ∪ TDeqDirect ∪ TDeqStart ∪ TEnqZero ∪ TEnqSucc
  have hT'_fin : T'.Finite := by
    have hfinite_of_bound : ∀ S : Set (QATransition State' A Data'),
        (∀ tr ∈ S, tr.enq.length ≤ 1) → S.Finite := by
      intro S hS
      let _ : Fintype State' := Fintype.ofFinite State'
      let _ : Fintype A := Fintype.ofFinite A
      let _ : Fintype Data' := Fintype.ofFinite Data'
      let _ : Fintype (QueueHead Data') :=
        Fintype.ofEquiv (Option (Option Data'))
          { toFun := fun | none => .empty | some none => .any | some (some x) => .elem x
            invFun := fun | .empty => none | .any => some none | .elem x => some (some x)
            left_inv := fun o ↦ by cases o with | none => rfl | some o' => cases o' <;> rfl
            right_inv := fun h ↦ by cases h <;> rfl }
      let enc : State' × ActTau A × QueueHead Data' × Option Data' × State' →
          QATransition State' A Data' := fun ⟨s, a, h, o, t⟩ ↦
        ⟨s, a, h, o.elim [] (fun x ↦ [x]), t⟩
      refine (Set.finite_univ.image enc).subset fun tr htr ↦ ?_
      have hle := hS tr htr
      cases hq : tr.enq with
      | nil => exact ⟨(tr.src, tr.act, tr.head, none, tr.dst), trivial, by cases tr; simp_all [enc]⟩
      | cons x xs =>
        cases xs with
        | nil =>
          exact ⟨(tr.src, tr.act, tr.head, some x, tr.dst), trivial, by cases tr; simp_all [enc]⟩
        | cons _ _ => simp [hq] at hle
    refine hfinite_of_bound T' fun tr htr ↦ ?_
    rcases htr with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · rcases h with ⟨_, _, _, rfl⟩; simp
    · rcases h with ⟨_, _, _, rfl⟩; simp
    · rcases h with ⟨_, _, _, _, rfl⟩; simp
    · rcases h with ⟨_, _, _, _, rfl⟩; simp
    · rcases h with ⟨_, _, _, _, rfl⟩; simp
    · rcases h with ⟨_, _, _, _, _, rfl⟩; simp
    · rcases h with ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ <;> simp
    · rcases h with ⟨_, _, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ <;> simp
    · rcases h with ⟨_, _, rfl⟩; simp
    · rcases h with ⟨_, _, _, rfl⟩; simp
  let Q' : QueueAutomaton.{u, v} A :=
    { State := State'
      Data := Data'
      stateFinite := inferInstance
      stateNonempty := ⟨.main Q.init⟩
      actFinite := Q.actFinite
      actNonempty := Q.actNonempty
      dataFinite := inferInstance
      dataNonempty := ⟨none⟩
      transitions := T'
      transitions_finite := hT'_fin
      init := .main Q.init
      final := fun s ↦ match s with | .main x => Q.final x | _ => False }
  have hNF : Q'.IsNormalForm := by
    intro tr htr
    rcases htr with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · rcases h with ⟨_, _, _, rfl⟩; exact Or.inl ⟨rfl, none, rfl⟩
    · rcases h with ⟨_, _, _, rfl⟩; exact Or.inr ⟨rfl, Or.inr ⟨none, rfl⟩⟩
    · rcases h with ⟨_, d, _, _, rfl⟩; exact Or.inr ⟨rfl, Or.inr ⟨some d, rfl⟩⟩
    · rcases h with ⟨_, d, _, _, rfl⟩; exact Or.inl ⟨rfl, some d, rfl⟩
    · rcases h with ⟨_, d, _, _, rfl⟩; exact Or.inl ⟨rfl, some d, rfl⟩
    · rcases h with ⟨k, m, hm, _, _, rfl⟩
      exact Or.inl ⟨rfl, some ((getTr k).enq[m.val + 1]'hm), rfl⟩
    · rcases h with ⟨_, _, ⟨_, rfl⟩ | ⟨d, _, rfl⟩⟩
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · exact Or.inr ⟨rfl, Or.inr ⟨some d, rfl⟩⟩
    · rcases h with ⟨_, _, _, ⟨_, rfl⟩ | ⟨d, _, rfl⟩⟩
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · exact Or.inr ⟨rfl, Or.inr ⟨some d, rfl⟩⟩
    · rcases h with ⟨k, h0, rfl⟩
      exact Or.inl ⟨rfl, some ((getTr k).enq[0]'h0), rfl⟩
    · rcases h with ⟨k, m, hm, rfl⟩
      exact Or.inl ⟨rfl, some ((getTr k).enq[m.val + 1]'hm), rfl⟩
  have hBB : Q.toProcessGraph.BranchingBisim Q'.toProcessGraph := by
    let Sync : (Q.State × List Q.Data) → (State' × List Data') → Prop :=
      fun p p' ↦ p'.1 = .main p.1 ∧ p'.2 = p.2.map some
    let Trans : (Q.State × List Q.Data) → (State' × List Data') → Prop :=
      fun p p' ↦
        (∃ (k : Fin K) (ζ₁ ζ₂ : List Q.Data),
          (getTr k).head = .any ∧ (getTr k).enq = [] ∧ p.1 = (getTr k).dst ∧
          p.2 = ζ₁ ++ ζ₂ ∧ p'.1 = .recycle k ∧
          p'.2 = ζ₂.map some ++ [none] ++ ζ₁.map some) ∨
        (∃ (k : Fin K) (d : Q.Data) (ζ₁ ζ₂ : List Q.Data),
          (getTr k).head = .any ∧ (getTr k).enq = [] ∧ p.1 = (getTr k).dst ∧
          p.2 = ζ₁ ++ [d] ++ ζ₂ ∧ p'.1 = .recyclePut k d ∧
          p'.2 = ζ₂.map some ++ [none] ++ ζ₁.map some) ∨
        (∃ (k : Fin K) (m : Fin (N + 1)) (ζ : List Q.Data),
          m.val < (getTr k).enq.length ∧ p.1 = (getTr k).dst ∧
          p.2 = (getTr k).enq ++ ζ ∧ p'.1 = .enq k m ∧
          p'.2 = ((getTr k).enq.drop (m.val + 1) ++ ζ).map some)
    refine ProcessGraph.BranchingBisim.of_het
      (IsBranchingBisimHet.of_synced Sync Trans ?_ ?_ ?_ ?_ ?_ ?_) (Or.inl ⟨rfl, rfl⟩)
    · -- hsync_fwd
      rintro ⟨s, q⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ a ⟨t, q'⟩ ⟨u, hu, rfl, rfl, rfl, hsq⟩
      let k : Fin K := e ⟨u, Q.transitions_finite.mem_toFinset.mpr hu⟩
      have hk : getTr k = u := by simp [getTr, k]
      cases hh : u.head with
      | any =>
        rw [hh] at hsq
        rcases hsq with rfl
        cases hlen : u.enq.length with
        | zero =>
          have he : u.enq = [] := List.eq_nil_of_length_eq_zero hlen
          refine ⟨(.recycle k, none :: q.map some), ?_, Or.inr (Or.inl ⟨k, q, [],
            by rw [hk, hh], by rw [hk, he], by rw [hk], by simp [he], rfl, by simp⟩)⟩
          refine ⟨⟨.main u.src, u.act, .any, [none], .recycle k⟩, ?_, rfl, rfl, rfl, rfl⟩
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            ⟨k, by rw [hk, hh], by rw [hk, he], by simp [hk]⟩))))))))
        | succ m =>
          cases m with
          | zero =>
            rcases List.length_eq_one_iff.mp hlen with ⟨d, hd⟩
            refine ⟨(.main u.dst, some d :: q.map some), ?_, Or.inl ⟨rfl, by simp [hd]⟩⟩
            refine ⟨⟨.main u.src, u.act, .any, [some d], .main u.dst⟩, ?_, rfl, rfl, rfl, rfl⟩
            exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              ⟨k, d, by rw [hk, hh], by rw [hk, hd], by simp [hk]⟩)))))
          | succ m' =>
            have hm'lt : m' + 1 < (getTr k).enq.length := by rw [hk, hlen]; omega
            have hm'N : m' < N + 1 := by
              have := hlen_le k; rw [hk, hlen] at this; omega
            let mFin : Fin (N + 1) := ⟨m', hm'N⟩
            have hdrop : (getTr k).enq.drop (m' + 1) = [(getTr k).enq[m' + 1]'hm'lt] := by
              have hlen' : (getTr k).enq.length = m' + 2 := by rw [hk, hlen]
              refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
              · simp [hlen']
              · have hi0 : i = 0 := by simpa using hi₂
                subst hi0; simp
            refine ⟨(.enq k mFin, some ((getTr k).enq[m' + 1]'hm'lt) :: q.map some), ?_,
              Or.inr (Or.inr (Or.inr ⟨k, mFin, q, by dsimp [mFin]; omega, by rw [hk], by rw [hk],
                rfl, ?_⟩))⟩
            · refine ⟨⟨.main u.src, u.act, .any, [some ((getTr k).enq[m' + 1]'hm'lt)], .enq k mFin⟩,
                ?_, rfl, rfl, rfl, rfl⟩
              exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                ⟨k, mFin, hm'lt, by rw [hk, hh], by dsimp [mFin]; rw [hk, hlen],
                  by simp [hk, mFin]⟩))))
            · simp [mFin, hdrop]
      | empty =>
        rw [hh] at hsq
        rcases hsq with ⟨rfl, rfl⟩
        cases hlen : u.enq.length with
        | zero =>
          have he : u.enq = [] := List.eq_nil_of_length_eq_zero hlen
          refine ⟨(.main u.dst, []), ?_, Or.inl ⟨rfl, by simp [he]⟩⟩
          refine ⟨⟨.main u.src, u.act, .empty, [], .main u.dst⟩, ?_, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, by rw [hk, he],
            Or.inl ⟨by rw [hk, hh], by simp [hk]⟩⟩)))
        | succ m =>
          have hmN : m < N + 1 := by
            have := hlen_le k; rw [hk, hlen] at this; omega
          let mFin : Fin (N + 1) := ⟨m, hmN⟩
          refine ⟨(.enq k mFin, []), ?_, Or.inr (Or.inr (Or.inr ⟨k, mFin, [],
            by dsimp [mFin]; rw [hk, hlen]; omega, by rw [hk], by simp [hk], rfl, ?_⟩))⟩
          · refine ⟨⟨.main u.src, u.act, .empty, [], .enq k mFin⟩, ?_, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
            exact Or.inl (Or.inl (Or.inr ⟨k, mFin, by dsimp [mFin]; rw [hk, hlen],
              Or.inl ⟨by rw [hk, hh], by simp [hk]⟩⟩))
          · simp [mFin, hk, hlen]
      | elem d =>
        rw [hh] at hsq
        rcases hsq with ⟨ζ, rfl, rfl⟩
        cases hlen : u.enq.length with
        | zero =>
          have he : u.enq = [] := List.eq_nil_of_length_eq_zero hlen
          refine ⟨(.main u.dst, ζ.map some), ?_, Or.inl ⟨rfl, by simp [he]⟩⟩
          refine ⟨⟨.main u.src, u.act, .elem (some d), [], .main u.dst⟩, ?_, rfl, rfl, rfl,
            ⟨ζ.map some, by simp, by simp⟩⟩
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, by rw [hk, he],
            Or.inr ⟨d, by rw [hk, hh], by simp [hk]⟩⟩)))
        | succ m =>
          have hmN : m < N + 1 := by
            have := hlen_le k; rw [hk, hlen] at this; omega
          let mFin : Fin (N + 1) := ⟨m, hmN⟩
          refine ⟨(.enq k mFin, ζ.map some), ?_, Or.inr (Or.inr (Or.inr ⟨k, mFin, ζ,
            by dsimp [mFin]; rw [hk, hlen]; omega, by rw [hk], by rw [hk], rfl, ?_⟩))⟩
          · refine ⟨⟨.main u.src, u.act, .elem (some d), [], .enq k mFin⟩, ?_, rfl, rfl, rfl,
              ⟨ζ.map some, by simp, by simp⟩⟩
            exact Or.inl (Or.inl (Or.inr ⟨k, mFin, by dsimp [mFin]; rw [hk, hlen],
              Or.inr ⟨d, by rw [hk, hh], by simp [hk]⟩⟩))
          · simp [mFin, hk, hlen]
    · -- hsync_bwd
      rintro ⟨s, q⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ a ⟨s', q'⟩ ⟨tr, htr, hsrc, hact, hdst, hsq⟩
      rcases htr with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · rcases h with ⟨k, hkany, hkenq, rfl⟩
        rcases NFState.main.inj hsrc with rfl; rcases hact with rfl; rcases hdst with rfl
        rcases hsq with rfl
        exact Or.inl ⟨((getTr k).dst, q), ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl,
          by simp [hkany, hkenq]⟩,
          Or.inr (Or.inl ⟨k, q, [], hkany, hkenq, rfl, by simp, rfl, by simp⟩)⟩
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨k, d, hkany, hkenq, rfl⟩
        rcases NFState.main.inj hsrc with rfl; rcases hact with rfl; rcases hdst with rfl
        rcases hsq with rfl
        exact Or.inl ⟨((getTr k).dst, d :: q), ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl,
          by simp [hkany, hkenq]⟩, Or.inl ⟨rfl, by simp⟩⟩
      · rcases h with ⟨k, m, hmlt, hkany, hmlen, rfl⟩
        rcases NFState.main.inj hsrc with rfl; rcases hact with rfl; rcases hdst with rfl
        rcases hsq with rfl
        have hdrop : (getTr k).enq.drop (m.val + 1) = [(getTr k).enq[m.val + 1]'hmlt] := by
          refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
          · simp [← hmlen]
          · have hi0 : i = 0 := by simpa using hi₂
            subst hi0; simp
        exact Or.inl ⟨((getTr k).dst, (getTr k).enq ++ q), ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl,
          by simp [hkany]⟩, Or.inr (Or.inr (Or.inr ⟨k, m, q, by omega, rfl, rfl, rfl,
            by simp [hdrop]⟩))⟩
      · rcases h with ⟨k, hkenq, ⟨hkemp, rfl⟩ | ⟨d, hkel, rfl⟩⟩
        · rcases NFState.main.inj hsrc with rfl; rcases hact with rfl; rcases hdst with rfl
          rcases hsq with ⟨hqnil, rfl⟩
          have hq : q = [] := List.map_eq_nil_iff.mp hqnil
          subst hq
          exact Or.inl ⟨((getTr k).dst, []), ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl,
            by simp [hkemp, hkenq, stepQueue_empty_iff]⟩, Or.inl ⟨rfl, rfl⟩⟩
        · rcases NFState.main.inj hsrc with rfl; rcases hact with rfl; rcases hdst with rfl
          rcases hsq with ⟨ζ', hqeq, rfl⟩
          cases q using List.reverseRecOn with
          | nil => simp at hqeq
          | append_singleton ζ x =>
            simp only [List.map_append, List.map_singleton] at hqeq
            have hζ := List.append_inj_left' hqeq rfl
            have hx := Option.some.inj (List.cons.inj (List.append_inj_right' hqeq rfl)).1
            subst hx
            exact Or.inl ⟨((getTr k).dst, ζ), ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl,
              by simp [hkel, hkenq, stepQueue_elem_iff]⟩, Or.inl ⟨rfl, by simp [← hζ]⟩⟩
      · rcases h with ⟨k, m, hmlen, ⟨hkemp, rfl⟩ | ⟨d, hkel, rfl⟩⟩
        · rcases NFState.main.inj hsrc with rfl; rcases hact with rfl; rcases hdst with rfl
          rcases hsq with ⟨hqnil, rfl⟩
          have hq : q = [] := List.map_eq_nil_iff.mp hqnil
          subst hq
          exact Or.inl ⟨((getTr k).dst, (getTr k).enq), ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl,
            by simp [hkemp, stepQueue_empty_iff]⟩,
            Or.inr (Or.inr (Or.inr ⟨k, m, [], by omega, rfl, by simp, rfl, by simp [hmlen]⟩))⟩
        · rcases NFState.main.inj hsrc with rfl; rcases hact with rfl; rcases hdst with rfl
          rcases hsq with ⟨ζ', hqeq, rfl⟩
          cases q using List.reverseRecOn with
          | nil => simp at hqeq
          | append_singleton ζ x =>
            simp only [List.map_append, List.map_singleton] at hqeq
            have hζ := List.append_inj_left' hqeq rfl
            have hx := Option.some.inj (List.cons.inj (List.append_inj_right' hqeq rfl)).1
            subst hx
            exact Or.inl ⟨((getTr k).dst, (getTr k).enq ++ ζ),
              ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl, by simp [hkel, stepQueue_elem_iff]⟩,
              Or.inr (Or.inr (Or.inr ⟨k, m, ζ, by omega, rfl, rfl, rfl, by simp [hmlen, ← hζ]⟩))⟩
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
    · -- hsync_term
      rintro ⟨s, q⟩ ⟨_, _⟩ ⟨rfl, rfl⟩
      rfl
    · -- htrans_not_term
      rintro ⟨t, q⟩ ⟨_, _⟩ (⟨_, _, _, _, _, _, _, rfl, _⟩ |
        ⟨_, _, _, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, rfl, _⟩) ht <;> exact ht
    · -- htrans_bwd
      rintro ⟨t, q⟩ ⟨_, _⟩ ht a ⟨s', q'⟩ ⟨tr, htr, hsrc, hact, hdst, hsq⟩
      rcases ht with ⟨k, ζ₁, ζ₂, hkany, hkenq, rfl, rfl, rfl, rfl⟩ |
        ⟨k, d, ζ₁, ζ₂, hkany, hkenq, rfl, rfl, rfl, rfl⟩ |
        ⟨k, m, ζ, hmlt, rfl, rfl, rfl, rfl⟩
      · -- recycle k
        rcases htr with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
        · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
        · rcases h with ⟨k', _, _, rfl⟩
          have hk' : k' = k := NFState.recycle.inj hsrc; subst k'
          rcases hact with rfl; rcases hdst with rfl
          rcases hsq with ⟨ζ', hqeq, hq'⟩
          cases ζ₁ using List.reverseRecOn with
          | nil =>
            simp only [List.map_nil, List.append_nil] at hqeq
            have hζ := List.append_inj_left' hqeq rfl
            simp only [List.nil_append] at hq'
            exact ⟨rfl, Or.inl ⟨rfl, by rw [hq', ← hζ]; simp⟩⟩
          | append_singleton ζ₁' x =>
            have hqeq' : (ζ₂.map some ++ [none] ++ ζ₁'.map some) ++ [some x] = ζ' ++ [none] := by
              simpa [List.append_assoc] using hqeq
            exact False.elim (list_append_none_eq_append_some hqeq'.symm)
        · rcases h with ⟨k', d, _, _, rfl⟩
          have hk' : k' = k := NFState.recycle.inj hsrc; subst k'
          rcases hact with rfl; rcases hdst with rfl
          rcases hsq with ⟨ζ', hqeq, hq'⟩
          cases ζ₁ using List.reverseRecOn with
          | nil =>
            simp only [List.map_nil, List.append_nil] at hqeq
            exact False.elim (list_append_none_eq_append_some hqeq)
          | append_singleton ζ₁' x =>
            have hqeq' : (ζ₂.map some ++ [none] ++ ζ₁'.map some) ++ [some x] = ζ' ++ [some d] := by
              simpa [List.append_assoc] using hqeq
            have hζ := List.append_inj_left' hqeq' rfl
            have hx : x = d :=
              Option.some.inj (List.cons.inj (List.append_inj_right' hqeq' rfl)).1
            subst x
            simp only [List.nil_append] at hq'
            exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨k, d, ζ₁', ζ₂, hkany, hkenq, rfl,
              by simp [List.append_assoc], rfl, by rw [hq', ← hζ]⟩))⟩
        · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
        · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
        · rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc
        · rcases h with ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ <;> cases hsrc
        · rcases h with ⟨_, _, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ <;> cases hsrc
        · rcases h with ⟨_, _, rfl⟩; cases hsrc
        · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · -- recyclePut k d
        rcases htr with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
        · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
        · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
        · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
        · rcases h with ⟨k', d', _, _, rfl⟩
          obtain ⟨hk', hd'⟩ := NFState.recyclePut.inj hsrc
          subst k'; subst d'
          rcases hact with rfl; rcases hdst with rfl; rcases hsq with rfl
          exact ⟨rfl, Or.inr (Or.inl ⟨k, ζ₁, d :: ζ₂, hkany, hkenq, rfl,
            by simp [List.append_assoc], rfl, by simp [List.append_assoc]⟩)⟩
        · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
        · rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc
        · rcases h with ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ <;> cases hsrc
        · rcases h with ⟨_, _, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ <;> cases hsrc
        · rcases h with ⟨_, _, rfl⟩; cases hsrc
        · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · -- enq k m
        rcases htr with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
        · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
        · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
        · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
        · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
        · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
        · rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc
        · rcases h with ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ <;> cases hsrc
        · rcases h with ⟨_, _, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ <;> cases hsrc
        · rcases h with ⟨k', h0, rfl⟩
          obtain ⟨hk', hm0⟩ := NFState.enq.inj hsrc
          subst k'
          rcases hact with rfl; rcases hdst with rfl; rcases hsq with rfl
          have hmv : m.val = 0 := congrArg Fin.val hm0.symm
          have hcons : (getTr k).enq[0]'h0 :: (getTr k).enq.drop 1 = (getTr k).enq := by
            simpa using (List.cons_getElem_drop_succ (h := h0))
          refine ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩
          simp only [hmv, zero_add, List.singleton_append, ← List.map_cons, ← List.cons_append,
            hcons]
        · rcases h with ⟨k', m', hm'lt, rfl⟩
          obtain ⟨hk', hmm'⟩ := NFState.enq.inj hsrc
          subst k'
          rcases hact with rfl; rcases hdst with rfl; rcases hsq with rfl
          have hmv : m.val = m'.val + 1 := congrArg Fin.val hmm'.symm
          have hcons : (getTr k).enq[m'.val + 1]'hm'lt :: (getTr k).enq.drop (m'.val + 2) =
              (getTr k).enq.drop (m'.val + 1) := by
            rw [← List.cons_getElem_drop_succ (h := hm'lt)]
          refine ⟨rfl, Or.inr (Or.inr (Or.inr ⟨k, m', ζ, by omega, rfl, rfl, rfl, ?_⟩))⟩
          simp only [hmv, List.singleton_append, ← List.map_cons, ← List.cons_append, hcons]
    · -- htrans_conv
      rintro ⟨t, q⟩ ⟨_, _⟩ ht
      rcases ht with ⟨k, ζ₁, ζ₂, hkany, hkenq, rfl, rfl, rfl, rfl⟩ |
        ⟨k, d, ζ₁, ζ₂, hkany, hkenq, rfl, rfl, rfl, rfl⟩ |
        ⟨k, m, ζ, hmlt, rfl, rfl, rfl, rfl⟩
      · -- recycle k
        refine ⟨(.main (getTr k).dst, (ζ₁ ++ ζ₂).map some), ?_, ⟨rfl, rfl⟩⟩
        induction ζ₁ using List.reverseRecOn generalizing ζ₂ with
        | nil =>
          refine .single _ ⟨⟨.recycle k, .tau, .elem none, [], .main (getTr k).dst⟩,
            Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              ⟨k, hkany, hkenq, rfl⟩)))))))), rfl, rfl, rfl, ⟨ζ₂.map some, by simp, by simp⟩⟩
        | append_singleton ζ₁' x ih =>
          have hs1 : Q'.toProcessGraph.lts.Tr
              (.recycle k, ζ₂.map some ++ [none] ++ (ζ₁' ++ [x]).map some)
              .tau (.recyclePut k x, ζ₂.map some ++ [none] ++ ζ₁'.map some) := by
            refine ⟨⟨.recycle k, .tau, .elem (some x), [], .recyclePut k x⟩,
              Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                ⟨k, x, hkany, hkenq, rfl⟩))))))), rfl, rfl, rfl,
              ⟨ζ₂.map some ++ [none] ++ ζ₁'.map some, by simp [List.append_assoc], by simp⟩⟩
          have hs2 : Q'.toProcessGraph.lts.Tr
              (.recyclePut k x, ζ₂.map some ++ [none] ++ ζ₁'.map some)
              .tau (.recycle k, (x :: ζ₂).map some ++ [none] ++ ζ₁'.map some) := by
            refine ⟨⟨.recyclePut k x, .tau, .any, [some x], .recycle k⟩,
              Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                ⟨k, x, hkany, hkenq, rfl⟩)))))), rfl, rfl, rfl, by simp [List.append_assoc]⟩
          have hrest : Q'.toProcessGraph.lts.TauSteps
              (.recycle k, (x :: ζ₂).map some ++ [none] ++ ζ₁'.map some)
              (.main (getTr k).dst, ((ζ₁' ++ [x]) ++ ζ₂).map some) := by
            have h := ih (x :: ζ₂)
            simp only [List.append_assoc, List.cons_append] at h ⊢
            exact h
          exact (hrest.head _ hs2).head _ hs1
      · -- recyclePut k d
        have hs2 : Q'.toProcessGraph.lts.Tr
            (.recyclePut k d, ζ₂.map some ++ [none] ++ ζ₁.map some)
            .tau (.recycle k, (d :: ζ₂).map some ++ [none] ++ ζ₁.map some) := by
          refine ⟨⟨.recyclePut k d, .tau, .any, [some d], .recycle k⟩,
            Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              ⟨k, d, hkany, hkenq, rfl⟩)))))), rfl, rfl, rfl, by simp [List.append_assoc]⟩
        refine ⟨(.main (getTr k).dst, (ζ₁ ++ [d] ++ ζ₂).map some), ?_, ⟨rfl, rfl⟩⟩
        have hrec : ∀ (l₁ l₂ : List Q.Data),
            Q'.toProcessGraph.lts.TauSteps
              (.recycle k, l₂.map some ++ [none] ++ l₁.map some)
              (.main (getTr k).dst, (l₁ ++ l₂).map some) := by
          intro l₁
          induction l₁ using List.reverseRecOn with
          | nil =>
            intro l₂
            refine .single _ ⟨⟨.recycle k, .tau, .elem none, [], .main (getTr k).dst⟩,
              Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                ⟨k, hkany, hkenq, rfl⟩)))))))), rfl, rfl, rfl, ⟨l₂.map some, by simp, by simp⟩⟩
          | append_singleton l₁' x ih =>
            intro l₂
            have h1 : Q'.toProcessGraph.lts.Tr
                (.recycle k, l₂.map some ++ [none] ++ (l₁' ++ [x]).map some)
                .tau (.recyclePut k x, l₂.map some ++ [none] ++ l₁'.map some) := by
              refine ⟨⟨.recycle k, .tau, .elem (some x), [], .recyclePut k x⟩,
                Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                  ⟨k, x, hkany, hkenq, rfl⟩))))))), rfl, rfl, rfl,
                ⟨l₂.map some ++ [none] ++ l₁'.map some, by simp [List.append_assoc], by simp⟩⟩
            have h2 : Q'.toProcessGraph.lts.Tr
                (.recyclePut k x, l₂.map some ++ [none] ++ l₁'.map some)
                .tau (.recycle k, (x :: l₂).map some ++ [none] ++ l₁'.map some) := by
              refine ⟨⟨.recyclePut k x, .tau, .any, [some x], .recycle k⟩,
                Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                  ⟨k, x, hkany, hkenq, rfl⟩)))))), rfl, rfl, rfl, by simp [List.append_assoc]⟩
            have hrest : Q'.toProcessGraph.lts.TauSteps
                (.recycle k, (x :: l₂).map some ++ [none] ++ l₁'.map some)
                (.main (getTr k).dst, ((l₁' ++ [x]) ++ l₂).map some) := by
              have h := ih (x :: l₂)
              simp only [List.append_assoc, List.cons_append] at h ⊢
              exact h
            exact (hrest.head _ h2).head _ h1
        have htail : Q'.toProcessGraph.lts.TauSteps
            (.recycle k, (d :: ζ₂).map some ++ [none] ++ ζ₁.map some)
            (.main (getTr k).dst, (ζ₁ ++ [d] ++ ζ₂).map some) := by
          have h := hrec ζ₁ (d :: ζ₂)
          simp only [List.append_assoc, List.cons_append] at h ⊢
          exact h
        exact htail.head _ hs2
      · -- enq k m
        refine ⟨(.main (getTr k).dst, ((getTr k).enq ++ ζ).map some), ?_, ⟨rfl, rfl⟩⟩
        have hchain : ∀ (mv : ℕ) (hmv : mv < N + 1) (hmlt : mv < (getTr k).enq.length),
            Q'.toProcessGraph.lts.TauSteps
              (.enq k ⟨mv, hmv⟩, ((getTr k).enq.drop (mv + 1) ++ ζ).map some)
              (.main (getTr k).dst, ((getTr k).enq ++ ζ).map some) := by
          intro mv
          induction mv with
          | zero =>
            intro hmv hmlt
            have hcons : (getTr k).enq[0]'hmlt :: (getTr k).enq.drop 1 = (getTr k).enq := by
              simpa using (List.cons_getElem_drop_succ (h := hmlt))
            refine .single _ ⟨⟨.enq k ⟨0, hmv⟩, .tau, .any,
              [some ((getTr k).enq[0]'hmlt)], .main (getTr k).dst⟩,
              Or.inl (Or.inr ⟨k, hmlt, rfl⟩), rfl, rfl, rfl, ?_⟩
            simp only [stepQueue_any_iff, zero_add, List.singleton_append, ← List.map_cons,
              ← List.cons_append, hcons]
          | succ mv' ih =>
            intro hmv hmlt
            have hcons : (getTr k).enq[mv' + 1]'hmlt :: (getTr k).enq.drop (mv' + 2) =
                (getTr k).enq.drop (mv' + 1) := by
              rw [← List.cons_getElem_drop_succ (h := hmlt)]
            have hstep : Q'.toProcessGraph.lts.Tr
                (.enq k ⟨mv' + 1, hmv⟩, ((getTr k).enq.drop (mv' + 2) ++ ζ).map some)
                .tau
                (.enq k ⟨mv', by omega⟩, ((getTr k).enq.drop (mv' + 1) ++ ζ).map some) := by
              refine ⟨⟨.enq k ⟨mv' + 1, hmv⟩, .tau, .any,
                [some ((getTr k).enq[mv' + 1]'hmlt)], .enq k ⟨mv', by omega⟩⟩,
                Or.inr ⟨k, ⟨mv', by omega⟩, hmlt, rfl⟩, rfl, rfl, rfl, ?_⟩
              simp only [stepQueue_any_iff, List.singleton_append, ← List.map_cons,
                ← List.cons_append, hcons]
            exact (ih (by omega) (by omega)).head _ hstep
        exact hchain m.val m.isLt hmlt
  exact ⟨Q', hNF, hBB, hBB.language_eq⟩

end QueueAutomaton

end Papers.arxiv_2502_08345
