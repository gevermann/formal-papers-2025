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

public import Mathlib.Computability.TuringMachine.Tape
public import Papers.arxiv_2502_08345.QueueAutomaton

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Reactive Turing Machines and Simulation by Queue Automata

This module formalizes Definitions 10–11 and Direction 1 of Theorem 3 in Section 4 of Baeten and
Luttik, *The Queue Automaton Revisited* (`arXiv:2502.08345`), using Mathlib's `Turing.Tape` and
`Turing.Dir` as canonical tape carriers.

## Main definitions

- `RTMTransition`, `ReactiveTuringMachine`: reactive Turing machine (Definition 10).
- `ReactiveTuringMachine.toProcessGraph`, `IsExecutable`, `IsComputableLanguage`: process graph
  of an RTM, executable processes, and computable languages (Definition 11).
- `IsQueueAutomatonProcess`, `IsQueueAutomatonLanguage`: processes and languages of queue automata.

## Main results

- `ReactiveTuringMachine.exists_typeZero_strongBisim`: universe normalization for RTMs.
- `ReactiveTuringMachine.exists_queueAutomaton_branchingBisim`: Theorem 3 (Direction 1) — every RTM
  has a branching-bisimilar queue automaton.
-/

public section

namespace Papers.arxiv_2502_08345

universe u v

/-! ## Definitions 10 & 11: Reactive Turing Machines and their process graphs -/

/-- A transition `s →^{a[read / write]dir} t` of a reactive Turing machine (Definition 10).
Blank `□` is represented by `none : Option D`, and data elements `d ∈ 𝒟` by `some d`. -/
@[ext]
structure RTMTransition (S : Type u) (A : Type v) (D : Type u) where
  /-- Source control state. -/
  src : S
  /-- Action label in `𝒜_τ`. -/
  act : ActTau A
  /-- Tape symbol read under the head (`𝒟_□`). -/
  read : Option D
  /-- Tape symbol written under the head (`𝒟_□`). -/
  write : Option D
  /-- Head movement direction (`L` or `R`). -/
  dir : Turing.Dir
  /-- Target control state. -/
  dst : S

/-- A reactive Turing machine `M = (𝒮, 𝒜, 𝒟, →, ↑, ↓)` (Definition 10). -/
structure ReactiveTuringMachine (A : Type v) where
  /-- Control state set `𝒮`. -/
  State : Type u
  /-- Data alphabet `𝒟` (excluding the blank symbol `□ = none`). -/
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
  /-- Transition relation `→ ⊆ 𝒮 × 𝒜_τ × 𝒟_□ × 𝒟_□ × {L, R} × 𝒮`. -/
  transitions : Set (RTMTransition State A Data)
  /-- Initial control state `↑ ∈ 𝒮`. -/
  init : State
  /-- Final (accepting) control states `↓ ⊆ 𝒮`. -/
  final : State → Prop

/-- Build a `Turing.Tape (Option D)` from finite left string `δ`, marked head `d`, and right
string `ζ`, matching `□^ω δ ď ζ □^ω` in Section 4. -/
def tapeOfLists {D : Type u} (δ : List (Option D)) (d : Option D) (ζ : List (Option D)) :
    Turing.Tape (Option D) :=
  ⟨d, Turing.ListBlank.mk δ.reverse, Turing.ListBlank.mk ζ⟩

/-- Moving left on `tapeOfLists δ d ζ` after writing `e` matches `(δ^<) e ζ` (Definition 11). -/
theorem tapeOfLists_write_move_left {D : Type u} (δ : List (Option D)) (d e : Option D)
    (ζ : List (Option D)) :
    ((tapeOfLists δ d ζ).write e).move .left =
      match δ.reverse with
      | [] => tapeOfLists [] none (e :: ζ)
      | x :: l => tapeOfLists l.reverse x (e :: ζ) := by
  cases h : δ.reverse with
  | nil =>
    simp [tapeOfLists, Turing.Tape.write, Turing.Tape.move, h]
    rfl
  | cons x l =>
    simp [tapeOfLists, Turing.Tape.write, Turing.Tape.move, h]

/-- Moving right on `tapeOfLists δ d ζ` after writing `e` matches `δ e (>ζ)` (Definition 11). -/
theorem tapeOfLists_write_move_right {D : Type u} (δ : List (Option D)) (d e : Option D)
    (ζ : List (Option D)) :
    ((tapeOfLists δ d ζ).write e).move .right =
      match ζ with
      | [] => tapeOfLists (δ ++ [e]) none []
      | x :: r => tapeOfLists (δ ++ [e]) x r := by
  cases ζ with
  | nil =>
    simp [tapeOfLists, Turing.Tape.write, Turing.Tape.move]
    rfl
  | cons x r =>
    simp [tapeOfLists, Turing.Tape.write, Turing.Tape.move]

private theorem listBlank_mk_append_none {D : Type u} (l : List (Option D)) :
    Turing.ListBlank.mk (l ++ [none]) = Turing.ListBlank.mk l := by
  exact (Quotient.sound' (Or.inl ⟨1, rfl⟩)).symm

private theorem listBlank_mk_reverse_cons_none {D : Type u} (l : List (Option D)) :
    Turing.ListBlank.mk (none :: l).reverse = Turing.ListBlank.mk l.reverse := by
  simpa [List.reverse_cons] using listBlank_mk_append_none l.reverse

namespace ReactiveTuringMachine

variable {A : Type v} (M : ReactiveTuringMachine.{u, v} A)

/-- The transition set of any RTM is automatically finite since `𝒮, 𝒜, 𝒟` are finite. -/
theorem transitions_finite : M.transitions.Finite := by
  classical
  have := M.stateFinite
  have := M.actFinite
  have := M.dataFinite
  let _ : Fintype M.State := Fintype.ofFinite M.State
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype M.Data := Fintype.ofFinite M.Data
  let _ : Fintype Turing.Dir :=
    Fintype.ofEquiv Bool
      { toFun := fun b ↦ if b then .right else .left
        invFun := fun | .left => false | .right => true
        left_inv := fun b ↦ by cases b <;> rfl
        right_inv := fun d ↦ by cases d <;> rfl }
  let enc : M.State × ActTau A × Option M.Data × Option M.Data × Turing.Dir × M.State →
      RTMTransition M.State A M.Data := fun ⟨s, a, r, w, d, t⟩ ↦ ⟨s, a, r, w, d, t⟩
  refine (Set.finite_univ.image enc).subset fun u _ ↦ ?_
  exact ⟨(u.src, u.act, u.read, u.write, u.dir, u.dst), trivial, rfl⟩

/-- The process graph associated with an RTM `M` (Definition 11). -/
@[expose]
def toProcessGraph : ProcessGraph.{u, v} A where
  State := M.State × Turing.Tape (Option M.Data)
  lts :=
    { Tr := fun p a p' ↦
        ∃ u ∈ M.transitions, u.src = p.1 ∧ u.act = a ∧ u.dst = p'.1 ∧
          p.2.head = u.read ∧ p'.2 = (p.2.write u.write).move u.dir
      Term := fun p ↦ M.final p.1 }
  init := (M.init, default)

/-- Transition characterization for `M.toProcessGraph`. -/
theorem toProcessGraph_tr_iff {p p' : M.State × Turing.Tape (Option M.Data)} {a : ActTau A} :
    M.toProcessGraph.lts.Tr p a p' ↔
      ∃ u ∈ M.transitions, u.src = p.1 ∧ u.act = a ∧ u.dst = p'.1 ∧
        p.2.head = u.read ∧ p'.2 = (p.2.write u.write).move u.dir := Iff.rfl

/-- Termination characterization for `M.toProcessGraph`. -/
@[simp]
theorem toProcessGraph_term_iff {p : M.State × Turing.Tape (Option M.Data)} :
    M.toProcessGraph.lts.Term p ↔ M.final p.1 := Iff.rfl

/-- Language accepted by an RTM `M`. -/
@[expose]
def language : Language A :=
  M.toProcessGraph.language

/-- Every RTM in universe `u` has a strongly bisimilar copy in universe `0`. -/
theorem exists_typeZero_strongBisim :
    ∃ M₀ : ReactiveTuringMachine.{0, v} A, M.toProcessGraph.StrongBisim M₀.toProcessGraph := by
  classical
  have := M.stateFinite
  have := M.dataFinite
  have := M.stateNonempty
  have := M.dataNonempty
  let _ : Fintype M.State := Fintype.ofFinite M.State
  let _ : Fintype M.Data := Fintype.ofFinite M.Data
  let eS : M.State ≃ Fin (Fintype.card M.State) := Fintype.equivFin M.State
  let eD : M.Data ≃ Fin (Fintype.card M.Data) := Fintype.equivFin M.Data
  let pD : Turing.PointedMap (Option M.Data) (Option (Fin (Fintype.card M.Data))) :=
    ⟨Option.map eD, rfl⟩
  let mapTr : RTMTransition M.State A M.Data →
      RTMTransition (Fin (Fintype.card M.State)) A (Fin (Fintype.card M.Data)) := fun u ↦
    ⟨eS u.src, u.act, Option.map eD u.read, Option.map eD u.write, u.dir, eS u.dst⟩
  let M₀ : ReactiveTuringMachine.{0, v} A :=
    { State := Fin (Fintype.card M.State)
      Data := Fin (Fintype.card M.Data)
      stateFinite := inferInstance
      stateNonempty := ⟨eS M.init⟩
      actFinite := M.actFinite
      actNonempty := M.actNonempty
      dataFinite := inferInstance
      dataNonempty := ⟨eD M.dataNonempty.some⟩
      transitions := mapTr '' M.transitions
      init := eS M.init
      final := fun s ↦ M.final (eS.symm s) }
  refine ⟨M₀, ProcessGraph.StrongBisim.of_het
    (R := fun p p' ↦ p'.1 = eS p.1 ∧ p'.2 = p.2.map pD) ⟨?_, ?_, ?_, ?_⟩ ⟨rfl, by rfl⟩⟩
  · rintro ⟨s, T⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ a ⟨t, T'⟩ ⟨u, hu, rfl, rfl, rfl, hhd, rfl⟩
    refine ⟨(eS u.dst, ((T.write u.write).move u.dir).map pD),
      ⟨mapTr u, ⟨u, hu, rfl⟩, rfl, rfl, rfl, ?_, ?_⟩, ⟨rfl, rfl⟩⟩
    · exact congrArg (Option.map eD) hhd
    · rw [Turing.Tape.map_move, Turing.Tape.map_write]
  · rintro ⟨s, T⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ a ⟨t₀, T₀'⟩ ⟨tr, ⟨u, hu, rfl⟩, hsrc, hact, hdst, hhd, rfl⟩
    have hs : u.src = s := eS.injective hsrc
    subst hs; rcases hact with rfl; rcases hdst with rfl
    have hhd' : T.head = u.read := by
      exact Option.map_injective eD.injective hhd
    refine ⟨(u.dst, (T.write u.write).move u.dir),
      ⟨u, hu, rfl, rfl, rfl, hhd', rfl⟩, ⟨rfl, ?_⟩⟩
    rw [Turing.Tape.map_move, Turing.Tape.map_write]
  · rintro ⟨s, T⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ ht
    simpa [M₀] using ht
  · rintro ⟨s, T⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ ht
    simpa [M₀] using ht

end ReactiveTuringMachine

/-- A process graph is executable iff it is branching bisimilar to the process graph of some
reactive Turing machine (Definition 11). -/
@[expose]
def IsExecutable {A : Type v} (G : ProcessGraph.{u, v} A) : Prop :=
  ∃ M : ReactiveTuringMachine.{0, v} A, G.BranchingBisim M.toProcessGraph

/-- A language is computable iff it is the language of some reactive Turing machine
(Definition 11). -/
@[expose]
def IsComputableLanguage {A : Type v} (L : Language A) : Prop :=
  ∃ M : ReactiveTuringMachine.{0, v} A, M.language = L

/-- A process graph is the process of a queue automaton iff it is branching bisimilar to the
process graph of some queue automaton. -/
@[expose]
def IsQueueAutomatonProcess {A : Type v} (G : ProcessGraph.{u, v} A) : Prop :=
  ∃ Q : QueueAutomaton.{0, v} A, G.BranchingBisim Q.toProcessGraph

/-- A language is the language of a queue automaton iff `L = ℒ(Q)` for some queue automaton `Q`. -/
@[expose]
def IsQueueAutomatonLanguage {A : Type v} (L : Language A) : Prop :=
  ∃ Q : QueueAutomaton.{0, v} A, Q.language = L

/-- Executability is invariant under branching bisimilarity. -/
theorem IsExecutable.of_branchingBisim {A : Type v} {G₁ : ProcessGraph.{u, v} A}
    {G₂ : ProcessGraph.{_, v} A} (h : G₁.BranchingBisim G₂) (hex : IsExecutable G₂) :
    IsExecutable G₁ := by
  rcases hex with ⟨M, hM⟩
  exact ⟨M, h.trans hM⟩

/-! ## Theorem 3 (Direction 1): Every RTM has a branching-bisimilar Queue Automaton -/

namespace ReactiveTuringMachine

/-- Data alphabet for simulating an RTM by a queue automaton: `𝒟_□ ∪ {⋈, $}`. -/
private inductive RTMQData (D : Type u) : Type u where
  | sym (x : Option D) : RTMQData D
  | sep : RTMQData D
  | dollar : RTMQData D
  deriving DecidableEq

private instance instFiniteRTMQData {D : Type u} [Finite D] : Finite (RTMQData D) := by
  let f : Option D ⊕ ULift.{u, 0} Bool → RTMQData D := fun
    | .inl x => .sym x
    | .inr ⟨false⟩ => .sep
    | .inr ⟨true⟩ => .dollar
  exact Finite.of_surjective f fun
    | .sym x => ⟨.inl x, rfl⟩
    | .sep => ⟨.inr ⟨false⟩, rfl⟩
    | .dollar => ⟨.inr ⟨true⟩, rfl⟩

/-- Control state space for simulating an RTM by a queue automaton (Theorem 3, Direction 1). -/
private inductive RTMQState (S : Type u) (D : Type u) (K : ℕ) : Type u where
  | init' : RTMQState S D K
  | main (s : S) : RTMQState S D K
  | left1 (k : Fin K) : RTMQState S D K
  | left2 (k : Fin K) : RTMQState S D K
  | right1 (k : Fin K) : RTMQState S D K
  | right2 (k : Fin K) : RTMQState S D K
  | right3 (k : Fin K) (g : Option D) : RTMQState S D K
  | right4 (k : Fin K) : RTMQState S D K

private instance instFiniteRTMQState {S D : Type u} [Finite S] [Finite D] {K : ℕ} :
    Finite (RTMQState S D K) := by
  let FK := ULift.{u, 0} (Fin K)
  let f : ULift.{u, 0} Unit ⊕ S ⊕ FK ⊕ FK ⊕ FK ⊕ FK ⊕ (FK × Option D) ⊕ FK →
      RTMQState S D K := fun
    | .inl _ => .init'
    | .inr (.inl s) => .main s
    | .inr (.inr (.inl k)) => .left1 k.down
    | .inr (.inr (.inr (.inl k))) => .left2 k.down
    | .inr (.inr (.inr (.inr (.inl k)))) => .right1 k.down
    | .inr (.inr (.inr (.inr (.inr (.inl k))))) => .right2 k.down
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (k, g))))))) => .right3 k.down g
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) => .right4 k.down
  refine Finite.of_surjective f fun
    | .init' => ⟨.inl ⟨()⟩, rfl⟩
    | .main s => ⟨.inr (.inl s), rfl⟩
    | .left1 k => ⟨.inr (.inr (.inl ⟨k⟩)), rfl⟩
    | .left2 k => ⟨.inr (.inr (.inr (.inl ⟨k⟩))), rfl⟩
    | .right1 k => ⟨.inr (.inr (.inr (.inr (.inl ⟨k⟩)))), rfl⟩
    | .right2 k => ⟨.inr (.inr (.inr (.inr (.inr (.inl ⟨k⟩))))), rfl⟩
    | .right3 k g => ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl (⟨k⟩, g))))))), rfl⟩
    | .right4 k => ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨k⟩)))))), rfl⟩

private theorem rtmQData_append_ne {D : Type u} {l₁ l₂ : List (RTMQData D)} {x y : RTMQData D}
    (hne : x ≠ y) : l₁ ++ [x] ≠ l₂ ++ [y] := by
  intro h
  exact hne (List.cons.inj (List.append_inj_right' h rfl)).1

/-- Theorem 3 (Direction 1): Every reactive Turing machine `M` has a branching-bisimilar
queue automaton `Q`. -/
theorem exists_queueAutomaton_branchingBisim {A : Type v} (M : ReactiveTuringMachine.{u, v} A) :
    ∃ Q : QueueAutomaton.{u, v} A, M.toProcessGraph.BranchingBisim Q.toProcessGraph := by
  classical
  have := M.stateFinite
  have := M.dataFinite
  have := M.stateNonempty
  have := M.dataNonempty
  let tFinset : Finset (RTMTransition M.State A M.Data) := M.transitions_finite.toFinset
  let K : ℕ := Fintype.card { u // u ∈ tFinset }
  let e : { u // u ∈ tFinset } ≃ Fin K := Fintype.equivFin { u // u ∈ tFinset }
  let getTr (k : Fin K) : RTMTransition M.State A M.Data := (e.symm k).1
  have hgetTr_mem (k : Fin K) : getTr k ∈ M.transitions :=
    M.transitions_finite.mem_toFinset.mp (e.symm k).2
  let State' := RTMQState M.State M.Data K
  let Data' := RTMQData M.Data
  let TInit : Set (QATransition State' A Data') :=
    { ⟨.init', .tau, .empty, [.sep, .sym none], .main M.init⟩ }
  -- Left-move transitions
  let TLStart : Set (QATransition State' A Data') :=
    { tr | ∃ k : Fin K, (getTr k).dir = .left ∧
      tr = ⟨.main (getTr k).src, (getTr k).act, .elem (.sym (getTr k).read), [.dollar],
        .left1 k⟩ }
  let TL1Loop : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (f : Option M.Data), (getTr k).dir = .left ∧
      tr = ⟨.left1 k, .tau, .elem (.sym f), [.sym f], .left1 k⟩ }
  let TL1Sep : Set (QATransition State' A Data') :=
    { tr | ∃ k : Fin K, (getTr k).dir = .left ∧
      tr = ⟨.left1 k, .tau, .elem .sep, [.sym (getTr k).write, .sep, .sym none], .left2 k⟩ }
  let TL2Loop : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (f : Option M.Data), (getTr k).dir = .left ∧
      tr = ⟨.left2 k, .tau, .elem (.sym f), [.sym f], .left2 k⟩ }
  let TL2Done : Set (QATransition State' A Data') :=
    { tr | ∃ k : Fin K, (getTr k).dir = .left ∧
      tr = ⟨.left2 k, .tau, .elem .dollar, [], .main (getTr k).dst⟩ }
  -- Right-move transitions
  let TRStart : Set (QATransition State' A Data') :=
    { tr | ∃ k : Fin K, (getTr k).dir = .right ∧
      tr = ⟨.main (getTr k).src, (getTr k).act, .elem (.sym (getTr k).read),
        [.sym (getTr k).write, .dollar], .right1 k⟩ }
  let TR1Loop : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (f : Option M.Data), (getTr k).dir = .right ∧
      tr = ⟨.right1 k, .tau, .elem (.sym f), [.sym f], .right1 k⟩ }
  let TR1Sep : Set (QATransition State' A Data') :=
    { tr | ∃ k : Fin K, (getTr k).dir = .right ∧
      tr = ⟨.right1 k, .tau, .elem .sep, [.sep], .right2 k⟩ }
  let TR2Blank : Set (QATransition State' A Data') :=
    { tr | ∃ k : Fin K, (getTr k).dir = .right ∧
      tr = ⟨.right2 k, .tau, .elem .dollar, [.sym none, .dollar], .right4 k⟩ }
  let TR2Pop : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (g : Option M.Data), (getTr k).dir = .right ∧
      tr = ⟨.right2 k, .tau, .elem (.sym g), [], .right3 k g⟩ }
  let TR3Loop : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (g f : Option M.Data), (getTr k).dir = .right ∧
      tr = ⟨.right3 k g, .tau, .elem (.sym f), [.sym f], .right3 k g⟩ }
  let TR3Done : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (g : Option M.Data), (getTr k).dir = .right ∧
      tr = ⟨.right3 k g, .tau, .elem .dollar, [.sym g, .dollar], .right4 k⟩ }
  let TR4Loop : Set (QATransition State' A Data') :=
    { tr | ∃ (k : Fin K) (f : Option M.Data), (getTr k).dir = .right ∧
      tr = ⟨.right4 k, .tau, .elem (.sym f), [.sym f], .right4 k⟩ }
  let TR4Sep : Set (QATransition State' A Data') :=
    { tr | ∃ k : Fin K, (getTr k).dir = .right ∧
      tr = ⟨.right4 k, .tau, .elem .sep, [.sep], .right4 k⟩ }
  let TR4Done : Set (QATransition State' A Data') :=
    { tr | ∃ k : Fin K, (getTr k).dir = .right ∧
      tr = ⟨.right4 k, .tau, .elem .dollar, [], .main (getTr k).dst⟩ }
  let T' : Set (QATransition State' A Data') :=
    TInit ∪ TLStart ∪ TL1Loop ∪ TL1Sep ∪ TL2Loop ∪ TL2Done ∪
    TRStart ∪ TR1Loop ∪ TR1Sep ∪ TR2Blank ∪ TR2Pop ∪ TR3Loop ∪ TR3Done ∪ TR4Loop ∪ TR4Sep ∪ TR4Done
  have hT'_fin : T'.Finite := by
    have h0 : TInit.Finite := Set.finite_singleton _
    have h1 : TLStart.Finite := (Set.finite_univ.image (fun k : Fin K ↦
      (⟨.main (getTr k).src, (getTr k).act, .elem (.sym (getTr k).read), [.dollar], .left1 k⟩ :
        QATransition State' A Data'))).subset (by rintro _ ⟨k, _, rfl⟩; exact ⟨k, trivial, rfl⟩)
    have h2 : TL1Loop.Finite := (Set.finite_univ.image (fun p : Fin K × Option M.Data ↦
      (⟨.left1 p.1, .tau, .elem (.sym p.2), [.sym p.2], .left1 p.1⟩ :
        QATransition State' A Data'))).subset
      (by rintro _ ⟨k, f, _, rfl⟩; exact ⟨(k, f), trivial, rfl⟩)
    have h3 : TL1Sep.Finite := (Set.finite_univ.image (fun k : Fin K ↦
      (⟨.left1 k, .tau, .elem .sep, [.sym (getTr k).write, .sep, .sym none], .left2 k⟩ :
        QATransition State' A Data'))).subset (by rintro _ ⟨k, _, rfl⟩; exact ⟨k, trivial, rfl⟩)
    have h4 : TL2Loop.Finite := (Set.finite_univ.image (fun p : Fin K × Option M.Data ↦
      (⟨.left2 p.1, .tau, .elem (.sym p.2), [.sym p.2], .left2 p.1⟩ :
        QATransition State' A Data'))).subset
      (by rintro _ ⟨k, f, _, rfl⟩; exact ⟨(k, f), trivial, rfl⟩)
    have h5 : TL2Done.Finite := (Set.finite_univ.image (fun k : Fin K ↦
      (⟨.left2 k, .tau, .elem .dollar, [], .main (getTr k).dst⟩ :
        QATransition State' A Data'))).subset (by rintro _ ⟨k, _, rfl⟩; exact ⟨k, trivial, rfl⟩)
    have h6 : TRStart.Finite := (Set.finite_univ.image (fun k : Fin K ↦
      (⟨.main (getTr k).src, (getTr k).act, .elem (.sym (getTr k).read),
        [.sym (getTr k).write, .dollar], .right1 k⟩ :
        QATransition State' A Data'))).subset (by rintro _ ⟨k, _, rfl⟩; exact ⟨k, trivial, rfl⟩)
    have h7 : TR1Loop.Finite := (Set.finite_univ.image (fun p : Fin K × Option M.Data ↦
      (⟨.right1 p.1, .tau, .elem (.sym p.2), [.sym p.2], .right1 p.1⟩ :
        QATransition State' A Data'))).subset
      (by rintro _ ⟨k, f, _, rfl⟩; exact ⟨(k, f), trivial, rfl⟩)
    have h8 : TR1Sep.Finite := (Set.finite_univ.image (fun k : Fin K ↦
      (⟨.right1 k, .tau, .elem .sep, [.sep], .right2 k⟩ :
        QATransition State' A Data'))).subset (by rintro _ ⟨k, _, rfl⟩; exact ⟨k, trivial, rfl⟩)
    have h9 : TR2Blank.Finite := (Set.finite_univ.image (fun k : Fin K ↦
      (⟨.right2 k, .tau, .elem .dollar, [.sym none, .dollar], .right4 k⟩ :
        QATransition State' A Data'))).subset (by rintro _ ⟨k, _, rfl⟩; exact ⟨k, trivial, rfl⟩)
    have h10 : TR2Pop.Finite := (Set.finite_univ.image (fun p : Fin K × Option M.Data ↦
      (⟨.right2 p.1, .tau, .elem (.sym p.2), [], .right3 p.1 p.2⟩ :
        QATransition State' A Data'))).subset
      (by rintro _ ⟨k, g, _, rfl⟩; exact ⟨(k, g), trivial, rfl⟩)
    have h11 : TR3Loop.Finite := (Set.finite_univ.image
      (fun p : Fin K × Option M.Data × Option M.Data ↦
        (⟨.right3 p.1 p.2.1, .tau, .elem (.sym p.2.2), [.sym p.2.2], .right3 p.1 p.2.1⟩ :
          QATransition State' A Data'))).subset
      (by rintro _ ⟨k, g, f, _, rfl⟩; exact ⟨(k, g, f), trivial, rfl⟩)
    have h12 : TR3Done.Finite := (Set.finite_univ.image (fun p : Fin K × Option M.Data ↦
      (⟨.right3 p.1 p.2, .tau, .elem .dollar, [.sym p.2, .dollar], .right4 p.1⟩ :
        QATransition State' A Data'))).subset
      (by rintro _ ⟨k, g, _, rfl⟩; exact ⟨(k, g), trivial, rfl⟩)
    have h13 : TR4Loop.Finite := (Set.finite_univ.image (fun p : Fin K × Option M.Data ↦
      (⟨.right4 p.1, .tau, .elem (.sym p.2), [.sym p.2], .right4 p.1⟩ :
        QATransition State' A Data'))).subset
      (by rintro _ ⟨k, f, _, rfl⟩; exact ⟨(k, f), trivial, rfl⟩)
    have h14 : TR4Sep.Finite := (Set.finite_univ.image (fun k : Fin K ↦
      (⟨.right4 k, .tau, .elem .sep, [.sep], .right4 k⟩ :
        QATransition State' A Data'))).subset (by rintro _ ⟨k, _, rfl⟩; exact ⟨k, trivial, rfl⟩)
    have h15 : TR4Done.Finite := (Set.finite_univ.image (fun k : Fin K ↦
      (⟨.right4 k, .tau, .elem .dollar, [], .main (getTr k).dst⟩ :
        QATransition State' A Data'))).subset (by rintro _ ⟨k, _, rfl⟩; exact ⟨k, trivial, rfl⟩)
    exact ((((((((((((((h0.union h1).union h2).union h3).union h4).union h5).union h6).union
      h7).union h8).union h9).union h10).union h11).union h12).union h13).union h14).union h15
  let Q : QueueAutomaton.{u, v} A :=
    { State := State'
      Data := Data'
      stateFinite := inferInstance
      stateNonempty := ⟨.init'⟩
      actFinite := M.actFinite
      actNonempty := M.actNonempty
      dataFinite := inferInstance
      dataNonempty := ⟨.sep⟩
      transitions := T'
      transitions_finite := hT'_fin
      init := .init'
      final := fun s ↦ match s with | .main x => M.final x | _ => False }
  let Sync : (M.State × Turing.Tape (Option M.Data)) → (State' × List Data') → Prop :=
    fun p p' ↦ ∃ (δ ζ : List (Option M.Data)),
      p.2 = tapeOfLists δ p.2.head ζ ∧
      p'.1 = .main p.1 ∧
      p'.2 = ζ.reverse.map .sym ++ [.sep] ++ δ.map .sym ++ [.sym p.2.head]
  let Trans : (M.State × Turing.Tape (Option M.Data)) → (State' × List Data') → Prop :=
    fun p p' ↦
      (p = (M.init, default) ∧ p' = (.init', [])) ∨
      -- left1: rotating δ₁ to δ₂
      (∃ (k : Fin K) (δ₁ δ₂ ζ : List (Option M.Data)),
        (getTr k).dir = .left ∧ p.1 = (getTr k).dst ∧
        p.2 = ((tapeOfLists (δ₁ ++ δ₂) (getTr k).read ζ).write (getTr k).write).move .left ∧
        p'.1 = .left1 k ∧
        p'.2 = δ₂.map .sym ++ [.dollar] ++ ζ.reverse.map .sym ++ [.sep] ++ δ₁.map .sym) ∨
      -- left2: rotating ζ₁ to ζ₂ (where ζ.reverse = ζ₁ ++ ζ₂)
      (∃ (k : Fin K) (δ ζ₁ ζ₂ : List (Option M.Data)),
        (getTr k).dir = .left ∧ p.1 = (getTr k).dst ∧
        p.2 = ((tapeOfLists δ (getTr k).read (ζ₁ ++ ζ₂).reverse).write (getTr k).write).move .left ∧
        p'.1 = .left2 k ∧
        p'.2 = ζ₂.map .sym ++ [.sym (getTr k).write, .sep, .sym none] ++ δ.map .sym ++
          [.dollar] ++ ζ₁.map .sym) ∨
      -- right1: rotating δ₁ to δ₂
      (∃ (k : Fin K) (δ₁ δ₂ ζ : List (Option M.Data)),
        (getTr k).dir = .right ∧ p.1 = (getTr k).dst ∧
        p.2 = ((tapeOfLists (δ₁ ++ δ₂) (getTr k).read ζ).write (getTr k).write).move .right ∧
        p'.1 = .right1 k ∧
        p'.2 = δ₂.map .sym ++ [.sym (getTr k).write, .dollar] ++ ζ.reverse.map .sym ++ [.sep] ++
          δ₁.map .sym) ∨
      -- right2: at head of ζ.reverse
      (∃ (k : Fin K) (δ ζ : List (Option M.Data)),
        (getTr k).dir = .right ∧ p.1 = (getTr k).dst ∧
        p.2 = ((tapeOfLists δ (getTr k).read ζ).write (getTr k).write).move .right ∧
        p'.1 = .right2 k ∧
        p'.2 = [.sep] ++ δ.map .sym ++ [.sym (getTr k).write, .dollar] ++ ζ.reverse.map .sym) ∨
      -- right3: rotating ζ'₁ to ζ'₂ after popping g (where ζ = g :: (ζ'₁ ++ ζ'₂).reverse)
      (∃ (k : Fin K) (δ ζ₁ ζ₂ : List (Option M.Data)) (g : Option M.Data),
        (getTr k).dir = .right ∧ p.1 = (getTr k).dst ∧
        p.2 = ((tapeOfLists δ (getTr k).read (g :: (ζ₁ ++ ζ₂).reverse)).write
          (getTr k).write).move .right ∧
        p'.1 = .right3 k g ∧
        p'.2 = ζ₂.map .sym ++ [.sep] ++ δ.map .sym ++ [.sym (getTr k).write, .dollar] ++
          ζ₁.map .sym) ∨
      -- right4: rotating full payload `w = ζ'.reverse ++ [sep] ++ δ ++ [e]` past `[hd, dollar]`
      (∃ (k : Fin K) (w₁ w₂ : List Data') (δ ζ' : List (Option M.Data)) (hd : Option M.Data),
        (getTr k).dir = .right ∧ p.1 = (getTr k).dst ∧
        p.2 = tapeOfLists (δ ++ [(getTr k).write]) hd ζ' ∧
        w₁ ++ w₂ = ζ'.reverse.map .sym ++ [.sep] ++ (δ ++ [(getTr k).write]).map .sym ∧
        (∀ x ∈ w₁, x ≠ .dollar) ∧
        p'.1 = .right4 k ∧
        p'.2 = w₂ ++ [.sym hd, .dollar] ++ w₁)
  -- Helper: final result of `left2` matches `Sync`!
  have hleft2_sync : ∀ (k : Fin K) (δ ζr : List (Option M.Data)),
      Sync ((getTr k).dst,
        ((tapeOfLists δ (getTr k).read ζr.reverse).write (getTr k).write).move .left)
        (.main (getTr k).dst,
          ζr.map .sym ++ [.sym (getTr k).write, .sep, .sym none] ++ δ.map .sym) := by
    intro k δ ζr
    cases δ using List.reverseRecOn with
    | nil =>
      refine ⟨[], (getTr k).write :: ζr.reverse, ?_, rfl, ?_⟩
      · rw [tapeOfLists_write_move_left]
        rfl
      · rw [tapeOfLists_write_move_left]
        simp [tapeOfLists, List.reverse_cons, List.append_assoc]
    | append_singleton δ' x =>
      have hrev : (δ' ++ [x]).reverse = x :: δ'.reverse := by simp
      refine ⟨none :: δ', (getTr k).write :: ζr.reverse, ?_, rfl, ?_⟩
      · rw [tapeOfLists_write_move_left, hrev]
        simp only [List.reverse_reverse, tapeOfLists, listBlank_mk_reverse_cons_none]
      · rw [tapeOfLists_write_move_left, hrev]
        simp [tapeOfLists, List.append_assoc]
  -- Helper: final result of `right4` matches `Sync`!
  have hright4_sync : ∀ (k : Fin K) (δ ζ' : List (Option M.Data)) (hd : Option M.Data),
      Sync ((getTr k).dst, tapeOfLists (δ ++ [(getTr k).write]) hd ζ')
        (.main (getTr k).dst,
          ζ'.reverse.map .sym ++ [.sep] ++ (δ ++ [(getTr k).write]).map .sym ++ [.sym hd]) := by
    intro k δ ζ' hd
    refine ⟨δ ++ [(getTr k).write], ζ', rfl, rfl, ?_⟩
    simp [tapeOfLists, List.append_assoc]
  -- Helper: `w = ζ'.reverse.map .sym ++ [.sep] ++ ...` contains no `.dollar`.
  have hno_dollar : ∀ (δ ζ' : List (Option M.Data)) (e : Option M.Data),
      ∀ x ∈ (ζ'.reverse.map .sym ++ [.sep] ++ (δ ++ [e]).map .sym : List Data'), x ≠ .dollar := by
    intro δ ζ' e x hx
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with (⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩ <;> intro h <;> cases h
  -- Convergence helpers
  have hconv_left2 : ∀ (k : Fin K) (δ ζ₁ ζ₂ : List (Option M.Data)),
      (getTr k).dir = .left →
      Q.toProcessGraph.lts.TauSteps
        (.left2 k, ζ₂.map .sym ++ [.sym (getTr k).write, .sep, .sym none] ++ δ.map .sym ++
          [.dollar] ++ ζ₁.map .sym)
        (.main (getTr k).dst,
          (ζ₁ ++ ζ₂).map .sym ++ [.sym (getTr k).write, .sep, .sym none] ++ δ.map .sym) := by
    intro k δ ζ₁
    induction ζ₁ using List.reverseRecOn with
    | nil =>
      intro ζ₂ hdir
      refine .single _ ⟨⟨.left2 k, .tau, .elem .dollar, [], .main (getTr k).dst⟩,
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Or.inr ⟨k, hdir, rfl⟩)))))))))), rfl, rfl, rfl,
        ⟨ζ₂.map .sym ++ [.sym (getTr k).write, .sep, .sym none] ++ δ.map .sym,
          by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
    | append_singleton ζ₁' x ih =>
      intro ζ₂ hdir
      have hst : Q.toProcessGraph.lts.Tr
          (.left2 k, ζ₂.map .sym ++ [.sym (getTr k).write, .sep, .sym none] ++ δ.map .sym ++
            [.dollar] ++ (ζ₁' ++ [x]).map .sym)
          .tau
          (.left2 k, (x :: ζ₂).map .sym ++ [.sym (getTr k).write, .sep, .sym none] ++
            δ.map .sym ++ [.dollar] ++ ζ₁'.map .sym) := by
        refine ⟨⟨.left2 k, .tau, .elem (.sym x), [.sym x], .left2 k⟩,
          Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inl (Or.inr ⟨k, x, hdir, rfl⟩))))))))))), rfl, rfl, rfl,
          ⟨ζ₂.map .sym ++ [.sym (getTr k).write, .sep, .sym none] ++ δ.map .sym ++
            [.dollar] ++ ζ₁'.map .sym, by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
      simpa [List.append_assoc] using (ih (x :: ζ₂) hdir).head _ hst
  have hconv_right4 : ∀ (k : Fin K) (w₁ w₂ : List Data') (hd : Option M.Data),
      (getTr k).dir = .right → (∀ x ∈ w₁, x ≠ .dollar) →
      Q.toProcessGraph.lts.TauSteps
        (.right4 k, w₂ ++ [.sym hd, .dollar] ++ w₁)
        (.main (getTr k).dst, w₁ ++ w₂ ++ [.sym hd]) := by
    intro k w₁
    induction w₁ using List.reverseRecOn with
    | nil =>
      intro w₂ hd hdir _
      refine .single _ ⟨⟨.right4 k, .tau, .elem .dollar, [], .main (getTr k).dst⟩,
        Or.inr ⟨k, hdir, rfl⟩, rfl, rfl, rfl,
        ⟨w₂ ++ [.sym hd], by simp [List.append_assoc], by simp⟩⟩
    | append_singleton w₁' x ih =>
      intro w₂ hd hdir hnd
      have hx : x ≠ .dollar := hnd x (List.mem_append_right _ (List.mem_singleton_self _))
      have hnd' : ∀ y ∈ w₁', y ≠ .dollar := fun y hy ↦ hnd y (List.mem_append_left _ hy)
      have hst : Q.toProcessGraph.lts.Tr
          (.right4 k, w₂ ++ [.sym hd, .dollar] ++ (w₁' ++ [x]))
          .tau (.right4 k, (x :: w₂) ++ [.sym hd, .dollar] ++ w₁') := by
        cases x with
        | dollar => exact False.elim (hx rfl)
        | sym f =>
          refine ⟨⟨.right4 k, .tau, .elem (.sym f), [.sym f], .right4 k⟩,
            Or.inl (Or.inl (Or.inr ⟨k, f, hdir, rfl⟩)), rfl, rfl, rfl,
            ⟨w₂ ++ [.sym hd, .dollar] ++ w₁', by simp [List.append_assoc],
              by simp [List.append_assoc]⟩⟩
        | sep =>
          refine ⟨⟨.right4 k, .tau, .elem .sep, [.sep], .right4 k⟩,
            Or.inl (Or.inr ⟨k, hdir, rfl⟩), rfl, rfl, rfl,
            ⟨w₂ ++ [.sym hd, .dollar] ++ w₁', by simp [List.append_assoc],
              by simp [List.append_assoc]⟩⟩
      simpa [List.append_assoc] using (ih (x :: w₂) hd hdir hnd').head _ hst
  have hconv_right3 : ∀ (k : Fin K) (δ ζ₁ ζ₂ : List (Option M.Data)) (g : Option M.Data),
      (getTr k).dir = .right →
      Q.toProcessGraph.lts.TauSteps
        (.right3 k g, ζ₂.map .sym ++ [.sep] ++ δ.map .sym ++ [.sym (getTr k).write, .dollar] ++
          ζ₁.map .sym)
        (.main (getTr k).dst,
          (ζ₁ ++ ζ₂).map .sym ++ [.sep] ++ (δ ++ [(getTr k).write]).map .sym ++ [.sym g]) := by
    intro k δ ζ₁
    induction ζ₁ using List.reverseRecOn with
    | nil =>
      intro ζ₂ g hdir
      have hst : Q.toProcessGraph.lts.Tr
          (.right3 k g, ζ₂.map .sym ++ [.sep] ++ δ.map .sym ++ [.sym (getTr k).write, .dollar] ++
            [].map .sym)
          .tau
          (.right4 k, [] ++ [.sym g, .dollar] ++
            (ζ₂.map .sym ++ [.sep] ++ (δ ++ [(getTr k).write]).map .sym)) := by
        refine ⟨⟨.right3 k g, .tau, .elem .dollar, [.sym g, .dollar], .right4 k⟩,
          Or.inl (Or.inl (Or.inl (Or.inr ⟨k, g, hdir, rfl⟩))), rfl, rfl, rfl,
          ⟨ζ₂.map .sym ++ [.sep] ++ δ.map .sym ++ [.sym (getTr k).write],
            by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
      have hnd : ∀ x ∈ (ζ₂.map .sym ++ [.sep] ++ (δ ++ [(getTr k).write]).map .sym : List Data'),
          x ≠ .dollar := by
        simpa [List.reverse_reverse] using hno_dollar δ ζ₂.reverse (getTr k).write
      simpa [List.append_assoc] using (hconv_right4 k _ [] g hdir hnd).head _ hst
    | append_singleton ζ₁' x ih =>
      intro ζ₂ g hdir
      have hst : Q.toProcessGraph.lts.Tr
          (.right3 k g, ζ₂.map .sym ++ [.sep] ++ δ.map .sym ++ [.sym (getTr k).write, .dollar] ++
            (ζ₁' ++ [x]).map .sym)
          .tau
          (.right3 k g, (x :: ζ₂).map .sym ++ [.sep] ++ δ.map .sym ++
            [.sym (getTr k).write, .dollar] ++ ζ₁'.map .sym) := by
        refine ⟨⟨.right3 k g, .tau, .elem (.sym x), [.sym x], .right3 k g⟩,
          Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, g, x, hdir, rfl⟩)))), rfl, rfl, rfl,
          ⟨ζ₂.map .sym ++ [.sep] ++ δ.map .sym ++ [.sym (getTr k).write, .dollar] ++ ζ₁'.map .sym,
            by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
      simpa [List.append_assoc] using (ih (x :: ζ₂) g hdir).head _ hst
  -- Build the branching bisimulation
  refine ⟨Q, ProcessGraph.BranchingBisim.of_het
    (IsBranchingBisimHet.of_synced Sync Trans ?_ ?_ ?_ ?_ ?_ ?_) (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · -- hsync_fwd
    rintro ⟨s, T⟩ ⟨_, _⟩ ⟨δ, ζ, hT, rfl, rfl⟩ a ⟨t, T'⟩ ⟨u, hu, rfl, rfl, rfl, hhd, rfl⟩
    let k : Fin K := e ⟨u, M.transitions_finite.mem_toFinset.mpr hu⟩
    have hk : getTr k = u := by simp [getTr, k]
    cases hd : u.dir with
    | left =>
      refine ⟨(.left1 k, [.dollar] ++ ζ.reverse.map .sym ++ [.sep] ++ δ.map .sym), ?_,
        Or.inr (Or.inr (Or.inl ⟨k, δ, [], ζ, by rw [hk, hd], by rw [hk],
          by rw [hk, hT, hhd, List.append_nil], rfl, by simp [List.append_assoc]⟩))⟩
      refine ⟨⟨.main u.src, u.act, .elem (.sym u.read), [.dollar], .left1 k⟩,
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, by rw [hk, hd], by simp [hk]⟩)))))))))))))),
        rfl, rfl, rfl, ⟨ζ.reverse.map .sym ++ [.sep] ++ δ.map .sym,
          by rw [hhd], by simp [List.append_assoc]⟩⟩
    | right =>
      refine ⟨(.right1 k, [.sym u.write, .dollar] ++ ζ.reverse.map .sym ++ [.sep] ++ δ.map .sym),
        ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, δ, [], ζ, by rw [hk, hd], by rw [hk],
          by rw [hk, hT, hhd, List.append_nil], rfl, by simp [hk, List.append_assoc]⟩))))⟩
      refine ⟨⟨.main u.src, u.act, .elem (.sym u.read), [.sym u.write, .dollar], .right1 k⟩,
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          ⟨k, by rw [hk, hd], by simp [hk]⟩))))))))),
        rfl, rfl, rfl, ⟨ζ.reverse.map .sym ++ [.sep] ++ δ.map .sym,
          by rw [hhd], by simp [List.append_assoc]⟩⟩
  · -- hsync_bwd
    rintro ⟨s, T⟩ ⟨_, _⟩ ⟨δ, ζ, hT, rfl, rfl⟩ a ⟨s', q'⟩ ⟨tr, htr, hsrc, hact, hdst, hsq⟩
    rcases htr with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
      h) | h) | h) | h)
    · rcases h with rfl; cases hsrc
    · rcases h with ⟨k, hdir, rfl⟩
      rcases RTMQState.main.inj hsrc with rfl; rcases hact with rfl; rcases hdst with rfl
      rcases hsq with ⟨ζ', hqeq, rfl⟩
      have hζ := List.append_inj_left' hqeq rfl
      have hhd := RTMQData.sym.inj (List.cons.inj (List.append_inj_right' hqeq rfl)).1
      dsimp only at hT hhd
      subst hζ
      refine Or.inl ⟨((getTr k).dst, (T.write (getTr k).write).move .left),
        ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl, hhd, by rw [hdir]⟩,
        Or.inr (Or.inr (Or.inl ⟨k, δ, [], ζ, hdir, rfl, by rw [hT, hhd, List.append_nil],
          rfl, by simp [List.append_assoc]⟩))⟩
    · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, rfl⟩; cases hsrc
    · rcases h with ⟨k, hdir, rfl⟩
      rcases RTMQState.main.inj hsrc with rfl; rcases hact with rfl; rcases hdst with rfl
      rcases hsq with ⟨ζ', hqeq, rfl⟩
      have hζ := List.append_inj_left' hqeq rfl
      have hhd := RTMQData.sym.inj (List.cons.inj (List.append_inj_right' hqeq rfl)).1
      dsimp only at hT hhd
      subst hζ
      refine Or.inl ⟨((getTr k).dst, (T.write (getTr k).write).move .right),
        ⟨getTr k, hgetTr_mem k, rfl, rfl, rfl, hhd, by rw [hdir]⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, δ, [], ζ, hdir, rfl,
          by rw [hT, hhd, List.append_nil], rfl, by simp [List.append_assoc]⟩))))⟩
    · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, rfl⟩; cases hsrc
    · rcases h with ⟨_, _, rfl⟩; cases hsrc
  · -- hsync_term
    rintro ⟨s, T⟩ ⟨_, _⟩ ⟨_, _, _, rfl, _⟩
    rfl
  · -- htrans_not_term
    rintro ⟨s, T⟩ ⟨s', q'⟩ ht hterm
    rcases ht with ⟨_, h⟩ | ⟨_, _, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl, _⟩ |
      ⟨_, _, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, rfl, _⟩ |
      ⟨_, _, _, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, _⟩
    · cases h; exact hterm
    all_goals exact hterm
  · -- htrans_bwd
    rintro ⟨s, T⟩ ⟨s', q'⟩ ht a ⟨s'', q''⟩ ⟨tr, htr, hsrc, hact, hdst, hsq⟩
    rcases ht with ⟨hp, hp'⟩ |
      ⟨k, δ₁, δ₂, ζ, hdir, rfl, rfl, rfl, rfl⟩ |
      ⟨k, δ, ζ₁, ζ₂, hdir, rfl, rfl, rfl, rfl⟩ |
      ⟨k, δ₁, δ₂, ζ, hdir, rfl, rfl, rfl, rfl⟩ |
      ⟨k, δ, ζ, hdir, rfl, rfl, rfl, rfl⟩ |
      ⟨k, δ, ζ₁, ζ₂, g, hdir, rfl, rfl, rfl, rfl⟩ |
      ⟨k, w₁, w₂, δ, ζ', hd, hdir, rfl, rfl, hw, hnd, rfl, rfl⟩
    · -- init'
      cases hp; cases hp'
      rcases htr with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
        h) | h) | h) | h)
      · rcases h with rfl; rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨_, rfl⟩
        exact ⟨rfl, Or.inl ⟨[], [], rfl, rfl, rfl⟩⟩
      all_goals (first
        | (rcases h with ⟨_, _, rfl⟩; cases hsrc)
        | (rcases h with ⟨_, _, _, rfl⟩; cases hsrc)
        | (rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc))
    · -- left1
      rcases htr with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
        h) | h) | h) | h)
      · rcases h with rfl; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨k', f, _, rfl⟩
        have hk' := RTMQState.left1.inj hsrc; subst k'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, rfl⟩
        cases δ₁ using List.reverseRecOn with
        | nil =>
          simp only [List.map_nil, List.append_nil] at hqeq
          exact False.elim (rtmQData_append_ne (by intro h; cases h) hqeq)
        | append_singleton δ₁' y =>
          have hqeq' : (δ₂.map .sym ++ [.dollar] ++ ζ.reverse.map .sym ++ [.sep] ++ δ₁'.map .sym) ++
              [.sym y] = ζ' ++ [.sym f] := by simpa [List.append_assoc] using hqeq
          have hζ := List.append_inj_left' hqeq' rfl
          have hy := RTMQData.sym.inj (List.cons.inj (List.append_inj_right' hqeq' rfl)).1
          subst y; subst hζ
          exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨k, δ₁', f :: δ₂, ζ, hdir, rfl,
            by simp [List.append_assoc], rfl, by simp [List.append_assoc]⟩))⟩
      · rcases h with ⟨k', _, rfl⟩
        have hk' := RTMQState.left1.inj hsrc; subst k'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, rfl⟩
        cases δ₁ using List.reverseRecOn with
        | nil =>
          simp only [List.map_nil, List.append_nil] at hqeq
          have hζ := List.append_inj_left' hqeq rfl; subst hζ
          exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨k, δ₂, ζ.reverse, [], hdir, rfl,
            by simp, rfl, by simp [List.append_assoc]⟩)))⟩
        | append_singleton δ₁' y =>
          have hqeq' : (δ₂.map .sym ++ [.dollar] ++ ζ.reverse.map .sym ++ [.sep] ++ δ₁'.map .sym) ++
              [.sym y] = ζ' ++ [.sep] := by simpa [List.append_assoc] using hqeq
          exact False.elim (rtmQData_append_ne (by intro h; cases h) hqeq')
      all_goals (first
        | (rcases h with ⟨_, _, rfl⟩; cases hsrc)
        | (rcases h with ⟨_, _, _, rfl⟩; cases hsrc)
        | (rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc))
    · -- left2
      rcases htr with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
        h) | h) | h) | h)
      · rcases h with rfl; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨k', f, _, rfl⟩
        have hk' := RTMQState.left2.inj hsrc; subst k'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, rfl⟩
        cases ζ₁ using List.reverseRecOn with
        | nil =>
          simp only [List.map_nil, List.append_nil] at hqeq
          exact False.elim (rtmQData_append_ne (by intro h; cases h) hqeq)
        | append_singleton ζ₁' y =>
          have hqeq' : (ζ₂.map .sym ++ [.sym (getTr k).write, .sep, .sym none] ++ δ.map .sym ++
              [.dollar] ++ ζ₁'.map .sym) ++ [.sym y] = ζ' ++ [.sym f] := by
            simpa [List.append_assoc] using hqeq
          have hζ := List.append_inj_left' hqeq' rfl
          have hy := RTMQData.sym.inj (List.cons.inj (List.append_inj_right' hqeq' rfl)).1
          subst y; subst hζ
          exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨k, δ, ζ₁', f :: ζ₂, hdir, rfl,
            by simp [List.append_assoc], rfl, by simp [List.append_assoc]⟩)))⟩
      · rcases h with ⟨k', _, rfl⟩
        have hk' := RTMQState.left2.inj hsrc; subst k'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, hq''⟩
        simp only [List.nil_append] at hq''; subst q''
        cases ζ₁ using List.reverseRecOn with
        | nil =>
          simp only [List.map_nil, List.append_nil] at hqeq
          have hζ := List.append_inj_left' hqeq rfl; subst hζ
          exact ⟨rfl, Or.inl (by simpa [List.append_assoc] using hleft2_sync k δ ζ₂)⟩
        | append_singleton ζ₁' y =>
          have hqeq' : (ζ₂.map .sym ++ [.sym (getTr k).write, .sep, .sym none] ++ δ.map .sym ++
              [.dollar] ++ ζ₁'.map .sym) ++ [.sym y] = ζ' ++ [.dollar] := by
            simpa [List.append_assoc] using hqeq
          exact False.elim (rtmQData_append_ne (by intro h; cases h) hqeq')
      all_goals (first
        | (rcases h with ⟨_, _, rfl⟩; cases hsrc)
        | (rcases h with ⟨_, _, _, rfl⟩; cases hsrc)
        | (rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc))
    · -- right1
      rcases htr with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
        h) | h) | h) | h)
      · rcases h with rfl; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨k', f, _, rfl⟩
        have hk' := RTMQState.right1.inj hsrc; subst k'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, rfl⟩
        cases δ₁ using List.reverseRecOn with
        | nil =>
          simp only [List.map_nil, List.append_nil] at hqeq
          exact False.elim (rtmQData_append_ne (by intro h; cases h) hqeq)
        | append_singleton δ₁' y =>
          have hqeq' : (δ₂.map .sym ++ [.sym (getTr k).write, .dollar] ++ ζ.reverse.map .sym ++
              [.sep] ++ δ₁'.map .sym) ++ [.sym y] = ζ' ++ [.sym f] := by
            simpa [List.append_assoc] using hqeq
          have hζ := List.append_inj_left' hqeq' rfl
          have hy := RTMQData.sym.inj (List.cons.inj (List.append_inj_right' hqeq' rfl)).1
          subst y; subst hζ
          exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, δ₁', f :: δ₂, ζ, hdir, rfl,
            by simp [List.append_assoc], rfl, by simp [List.append_assoc]⟩))))⟩
      · rcases h with ⟨k', _, rfl⟩
        have hk' := RTMQState.right1.inj hsrc; subst k'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, rfl⟩
        cases δ₁ using List.reverseRecOn with
        | nil =>
          simp only [List.map_nil, List.append_nil] at hqeq
          have hζ := List.append_inj_left' hqeq rfl; subst hζ
          exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, δ₂, ζ, hdir, rfl,
            by simp, rfl, by simp [List.append_assoc]⟩)))))⟩
        | append_singleton δ₁' y =>
          have hqeq' : (δ₂.map .sym ++ [.sym (getTr k).write, .dollar] ++ ζ.reverse.map .sym ++
              [.sep] ++ δ₁'.map .sym) ++ [.sym y] = ζ' ++ [.sep] := by
            simpa [List.append_assoc] using hqeq
          exact False.elim (rtmQData_append_ne (by intro h; cases h) hqeq')
      all_goals (first
        | (rcases h with ⟨_, _, rfl⟩; cases hsrc)
        | (rcases h with ⟨_, _, _, rfl⟩; cases hsrc)
        | (rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc))
    · -- right2
      rcases htr with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
        h) | h) | h) | h)
      · rcases h with rfl; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨k', _, rfl⟩
        have hk' := RTMQState.right2.inj hsrc; subst k'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨qRest, hqeq, rfl⟩
        cases ζ with
        | nil =>
          have hqeq' : ([.sep] ++ δ.map .sym ++ [.sym (getTr k).write]) ++ [.dollar] =
              qRest ++ [.dollar] := by simpa [List.append_assoc] using hqeq
          have hζ := List.append_inj_left' hqeq' rfl; subst hζ
          refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨k, [.sep] ++ (δ ++ [(getTr k).write]).map .sym, [], δ, [], none, hdir, rfl,
              by simp [tapeOfLists_write_move_right], by simp,
              by simpa using hno_dollar δ [] (getTr k).write, rfl, by simp⟩))))))⟩
        | cons g ζ₂ =>
          have hqeq' : ([.sep] ++ δ.map .sym ++ [.sym (getTr k).write, .dollar] ++
              ζ₂.reverse.map .sym) ++ [.sym g] = qRest ++ [.dollar] := by
            simpa [List.append_assoc] using hqeq
          exact False.elim (rtmQData_append_ne (by intro h; cases h) hqeq')
      · rcases h with ⟨k', g, _, rfl⟩
        have hk' := RTMQState.right2.inj hsrc; subst k'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨qRest, hqeq, hq''⟩
        simp only [List.nil_append] at hq''; subst q''
        cases ζ with
        | nil =>
          have hqeq' : ([.sep] ++ δ.map .sym ++ [.sym (getTr k).write]) ++ [.dollar] =
              qRest ++ [.sym g] := by simpa [List.append_assoc] using hqeq
          exact False.elim (rtmQData_append_ne (by intro h; cases h) hqeq')
        | cons g' ζ₂ =>
          have hqeq' : ([.sep] ++ δ.map .sym ++ [.sym (getTr k).write, .dollar] ++
              ζ₂.reverse.map .sym) ++ [.sym g'] = qRest ++ [.sym g] := by
            simpa [List.append_assoc] using hqeq
          have hζ := List.append_inj_left' hqeq' rfl
          have hg := RTMQData.sym.inj (List.cons.inj (List.append_inj_right' hqeq' rfl)).1
          subst g'; subst hζ
          exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨k, δ, ζ₂.reverse, [], g, hdir, rfl, by simp, rfl, by simp [List.append_assoc]⟩))))))⟩
      all_goals (first
        | (rcases h with ⟨_, _, rfl⟩; cases hsrc)
        | (rcases h with ⟨_, _, _, rfl⟩; cases hsrc)
        | (rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc))
    · -- right3
      rcases htr with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
        h) | h) | h) | h)
      · rcases h with rfl; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨k', g', f, _, rfl⟩
        obtain ⟨hk', hg'⟩ := RTMQState.right3.inj hsrc
        subst k'; subst g'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, rfl⟩
        cases ζ₁ using List.reverseRecOn with
        | nil =>
          have hqeq' : (ζ₂.map .sym ++ [.sep] ++ δ.map .sym ++ [.sym (getTr k).write]) ++
              [.dollar] = ζ' ++ [.sym f] := by simpa [List.append_assoc] using hqeq
          exact False.elim (rtmQData_append_ne (by intro h; cases h) hqeq')
        | append_singleton ζ₁' y =>
          have hqeq' : (ζ₂.map .sym ++ [.sep] ++ δ.map .sym ++ [.sym (getTr k).write, .dollar] ++
              ζ₁'.map .sym) ++ [.sym y] = ζ' ++ [.sym f] := by simpa [List.append_assoc] using hqeq
          have hζ := List.append_inj_left' hqeq' rfl
          have hy := RTMQData.sym.inj (List.cons.inj (List.append_inj_right' hqeq' rfl)).1
          subst y; subst hζ
          exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨k, δ, ζ₁', f :: ζ₂, g, hdir, rfl, by simp [List.append_assoc], rfl,
              by simp [List.append_assoc]⟩))))))⟩
      · rcases h with ⟨k', g', _, rfl⟩
        obtain ⟨hk', hg'⟩ := RTMQState.right3.inj hsrc
        subst k'; subst g'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨ζ', hqeq, rfl⟩
        cases ζ₁ using List.reverseRecOn with
        | nil =>
          have hqeq' : (ζ₂.map .sym ++ [.sep] ++ δ.map .sym ++ [.sym (getTr k).write]) ++
              [.dollar] = ζ' ++ [.dollar] := by simpa [List.append_assoc] using hqeq
          have hζ := List.append_inj_left' hqeq' rfl; subst hζ
          refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨k, ζ₂.map .sym ++ [.sep] ++ (δ ++ [(getTr k).write]).map .sym, [], δ, ζ₂.reverse, g,
              hdir, rfl, by simp [tapeOfLists_write_move_right], by simp [List.append_assoc],
              by simpa [List.reverse_reverse] using hno_dollar δ ζ₂.reverse (getTr k).write,
              rfl, by simp [List.append_assoc]⟩))))))⟩
        | append_singleton ζ₁' y =>
          have hqeq' : (ζ₂.map .sym ++ [.sep] ++ δ.map .sym ++ [.sym (getTr k).write, .dollar] ++
              ζ₁'.map .sym) ++ [.sym y] = ζ' ++ [.dollar] := by
            simpa [List.append_assoc] using hqeq
          exact False.elim (rtmQData_append_ne (by intro h; cases h) hqeq')
      all_goals (first
        | (rcases h with ⟨_, _, rfl⟩; cases hsrc)
        | (rcases h with ⟨_, _, _, rfl⟩; cases hsrc))
    · -- right4
      rcases htr with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
        h) | h) | h) | h)
      · rcases h with rfl; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨k', f, _, rfl⟩
        have hk' := RTMQState.right4.inj hsrc; subst k'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨qRest, hqeq, rfl⟩
        cases w₁ using List.reverseRecOn with
        | nil =>
          have hqeq' : (w₂ ++ [.sym hd]) ++ [.dollar] = qRest ++ [.sym f] := by
            simpa [List.append_assoc] using hqeq
          exact False.elim (rtmQData_append_ne (by intro h; cases h) hqeq')
        | append_singleton w₁' x =>
          have hqeq' : (w₂ ++ [.sym hd, .dollar] ++ w₁') ++ [x] = qRest ++ [.sym f] := by
            simpa [List.append_assoc] using hqeq
          have hζ := List.append_inj_left' hqeq' rfl
          have hx := (List.cons.inj (List.append_inj_right' hqeq' rfl)).1
          subst hx; subst hζ
          exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨k, w₁', .sym f :: w₂, δ, ζ', hd, hdir, rfl, rfl, by simpa [List.append_assoc] using hw,
              fun y hy ↦ hnd y (List.mem_append_left _ hy), rfl,
              by simp [List.append_assoc]⟩))))))⟩
      · rcases h with ⟨k', _, rfl⟩
        have hk' := RTMQState.right4.inj hsrc; subst k'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨qRest, hqeq, rfl⟩
        cases w₁ using List.reverseRecOn with
        | nil =>
          have hqeq' : (w₂ ++ [.sym hd]) ++ [.dollar] = qRest ++ [.sep] := by
            simpa [List.append_assoc] using hqeq
          exact False.elim (rtmQData_append_ne (by intro h; cases h) hqeq')
        | append_singleton w₁' x =>
          have hqeq' : (w₂ ++ [.sym hd, .dollar] ++ w₁') ++ [x] = qRest ++ [.sep] := by
            simpa [List.append_assoc] using hqeq
          have hζ := List.append_inj_left' hqeq' rfl
          have hx := (List.cons.inj (List.append_inj_right' hqeq' rfl)).1
          subst hx; subst hζ
          exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨k, w₁', .sep :: w₂, δ, ζ', hd, hdir, rfl, rfl, by simpa [List.append_assoc] using hw,
              fun y hy ↦ hnd y (List.mem_append_left _ hy), rfl,
              by simp [List.append_assoc]⟩))))))⟩
      · rcases h with ⟨k', _, rfl⟩
        have hk' := RTMQState.right4.inj hsrc; subst k'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨qRest, hqeq, hq''⟩
        simp only [List.nil_append] at hq''; subst q''
        cases w₁ using List.reverseRecOn with
        | nil =>
          have hqeq' : (w₂ ++ [.sym hd]) ++ [.dollar] = qRest ++ [.dollar] := by
            simpa [List.append_assoc] using hqeq
          have hζ := List.append_inj_left' hqeq' rfl; subst hζ
          simp only [List.nil_append] at hw
          exact ⟨rfl, Or.inl (by simpa [hw, List.append_assoc] using hright4_sync k δ ζ' hd)⟩
        | append_singleton w₁' x =>
          have hqeq' : (w₂ ++ [.sym hd, .dollar] ++ w₁') ++ [x] = qRest ++ [.dollar] := by
            simpa [List.append_assoc] using hqeq
          have hx := (List.cons.inj (List.append_inj_right' hqeq' rfl)).1
          exact False.elim (hnd x (List.mem_append_right _ (List.mem_singleton_self _)) hx)
  · -- htrans_conv
    rintro ⟨s, T⟩ ⟨s', q'⟩ ht
    rcases ht with ⟨hp, hp'⟩ |
      ⟨k, δ₁, δ₂, ζ, hdir, rfl, rfl, rfl, rfl⟩ |
      ⟨k, δ, ζ₁, ζ₂, hdir, rfl, rfl, rfl, rfl⟩ |
      ⟨k, δ₁, δ₂, ζ, hdir, rfl, rfl, rfl, rfl⟩ |
      ⟨k, δ, ζ, hdir, rfl, rfl, rfl, rfl⟩ |
      ⟨k, δ, ζ₁, ζ₂, g, hdir, rfl, rfl, rfl, rfl⟩ |
      ⟨k, w₁, w₂, δ, ζ', hd, hdir, rfl, rfl, hw, hnd, rfl, rfl⟩
    · -- init'
      cases hp; cases hp'
      exact ⟨(.main M.init, [.sep, .sym none]),
        .single _ ⟨⟨.init', .tau, .empty, [.sep, .sym none], .main M.init⟩,
          Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))))))))))),
          rfl, rfl, rfl, ⟨rfl, rfl⟩⟩,
        ⟨[], [], rfl, rfl, rfl⟩⟩
    · -- left1
      refine ⟨(.main (getTr k).dst,
        ζ.reverse.map .sym ++ [.sym (getTr k).write, .sep, .sym none] ++ (δ₁ ++ δ₂).map .sym),
        ?_, by simpa using hleft2_sync k (δ₁ ++ δ₂) ζ.reverse⟩
      change Q.toProcessGraph.lts.TauSteps _ _
      induction δ₁ using List.reverseRecOn generalizing δ₂ with
      | nil =>
        have hst : Q.toProcessGraph.lts.Tr
            (.left1 k, δ₂.map .sym ++ [.dollar] ++ ζ.reverse.map .sym ++ [.sep] ++ [].map .sym)
            .tau
            (.left2 k, [].map .sym ++ [.sym (getTr k).write, .sep, .sym none] ++ δ₂.map .sym ++
              [.dollar] ++ ζ.reverse.map .sym) := by
          refine ⟨⟨.left1 k, .tau, .elem .sep, [.sym (getTr k).write, .sep, .sym none], .left2 k⟩,
            Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
              (Or.inl (Or.inl (Or.inr ⟨k, hdir, rfl⟩)))))))))))), rfl, rfl, rfl,
            ⟨δ₂.map .sym ++ [.dollar] ++ ζ.reverse.map .sym, by simp [List.append_assoc],
              by simp [List.append_assoc]⟩⟩
        simpa [List.append_assoc] using (hconv_left2 k δ₂ ζ.reverse [] hdir).head _ hst
      | append_singleton δ₁' x ih =>
        have hst : Q.toProcessGraph.lts.Tr
            (.left1 k, δ₂.map .sym ++ [.dollar] ++ ζ.reverse.map .sym ++ [.sep] ++
              (δ₁' ++ [x]).map .sym)
            .tau
            (.left1 k, (x :: δ₂).map .sym ++ [.dollar] ++ ζ.reverse.map .sym ++ [.sep] ++
              δ₁'.map .sym) := by
          refine ⟨⟨.left1 k, .tau, .elem (.sym x), [.sym x], .left1 k⟩,
            Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
              (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, x, hdir, rfl⟩))))))))))))), rfl, rfl, rfl,
            ⟨δ₂.map .sym ++ [.dollar] ++ ζ.reverse.map .sym ++ [.sep] ++ δ₁'.map .sym,
              by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
        simpa [List.append_assoc] using (ih (x :: δ₂)).head _ hst
    · -- left2
      exact ⟨(.main (getTr k).dst,
        (ζ₁ ++ ζ₂).map .sym ++ [.sym (getTr k).write, .sep, .sym none] ++ δ.map .sym),
        hconv_left2 k δ ζ₁ ζ₂ hdir, hleft2_sync k δ (ζ₁ ++ ζ₂)⟩
    · -- right1
      have hfrom2 : ∀ d : List (Option M.Data),
          ∃ p', Q.toProcessGraph.lts.TauSteps
            (.right2 k, [.sep] ++ d.map .sym ++ [.sym (getTr k).write, .dollar] ++
              ζ.reverse.map .sym) p' ∧
            Sync ((getTr k).dst,
              ((tapeOfLists d (getTr k).read ζ).write (getTr k).write).move .right) p' := by
        intro d
        cases ζ with
        | nil =>
          have hst : Q.toProcessGraph.lts.Tr
              (.right2 k, [.sep] ++ d.map .sym ++ [.sym (getTr k).write, .dollar] ++
                [].reverse.map .sym)
              .tau
              (.right4 k, [] ++ [.sym none, .dollar] ++
                ([.sep] ++ (d ++ [(getTr k).write]).map .sym)) := by
            refine ⟨⟨.right2 k, .tau, .elem .dollar, [.sym none, .dollar], .right4 k⟩,
              Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, hdir, rfl⟩)))))),
              rfl, rfl, rfl, ⟨[.sep] ++ d.map .sym ++ [.sym (getTr k).write],
                by simp [List.append_assoc], by simp⟩⟩
          have hnd : ∀ x ∈ ([.sep] ++ (d ++ [(getTr k).write]).map .sym : List Data'),
              x ≠ .dollar := by simpa using hno_dollar d [] (getTr k).write
          refine ⟨_, (hconv_right4 k _ [] none hdir hnd).head _ hst, ?_⟩
          simpa [tapeOfLists_write_move_right, List.append_assoc] using
            hright4_sync k d [] none
        | cons g ζ' =>
          have hst : Q.toProcessGraph.lts.Tr
              (.right2 k, [.sep] ++ d.map .sym ++ [.sym (getTr k).write, .dollar] ++
                (g :: ζ').reverse.map .sym)
              .tau
              (.right3 k g, [].map .sym ++ [.sep] ++ d.map .sym ++
                [.sym (getTr k).write, .dollar] ++ ζ'.reverse.map .sym) := by
            refine ⟨⟨.right2 k, .tau, .elem (.sym g), [], .right3 k g⟩,
              Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, g, hdir, rfl⟩))))),
              rfl, rfl, rfl, ⟨[.sep] ++ d.map .sym ++ [.sym (getTr k).write, .dollar] ++
                ζ'.reverse.map .sym, by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
          refine ⟨_, (hconv_right3 k d ζ'.reverse [] g hdir).head _ hst, ?_⟩
          simpa [tapeOfLists_write_move_right, List.append_assoc] using hright4_sync k d ζ' g
      induction δ₁ using List.reverseRecOn generalizing δ₂ with
      | nil =>
        have hst : Q.toProcessGraph.lts.Tr
            (.right1 k, δ₂.map .sym ++ [.sym (getTr k).write, .dollar] ++ ζ.reverse.map .sym ++
              [.sep] ++ [].map .sym)
            .tau
            (.right2 k, [.sep] ++ δ₂.map .sym ++ [.sym (getTr k).write, .dollar] ++
              ζ.reverse.map .sym) := by
          refine ⟨⟨.right1 k, .tau, .elem .sep, [.sep], .right2 k⟩,
            Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, hdir, rfl⟩))))))),
            rfl, rfl, rfl, ⟨δ₂.map .sym ++ [.sym (getTr k).write, .dollar] ++ ζ.reverse.map .sym,
              by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
        obtain ⟨p', hτ, hsy⟩ := hfrom2 δ₂
        exact ⟨p', hτ.head _ hst, by simpa using hsy⟩
      | append_singleton δ₁' x ih =>
        have hst : Q.toProcessGraph.lts.Tr
            (.right1 k, δ₂.map .sym ++ [.sym (getTr k).write, .dollar] ++ ζ.reverse.map .sym ++
              [.sep] ++ (δ₁' ++ [x]).map .sym)
            .tau
            (.right1 k, (x :: δ₂).map .sym ++ [.sym (getTr k).write, .dollar] ++
              ζ.reverse.map .sym ++ [.sep] ++ δ₁'.map .sym) := by
          refine ⟨⟨.right1 k, .tau, .elem (.sym x), [.sym x], .right1 k⟩,
            Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              ⟨k, x, hdir, rfl⟩)))))))), rfl, rfl, rfl,
            ⟨δ₂.map .sym ++ [.sym (getTr k).write, .dollar] ++ ζ.reverse.map .sym ++
              [.sep] ++ δ₁'.map .sym, by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
        obtain ⟨p', hτ, hsy⟩ := ih (x :: δ₂)
        exact ⟨p', hτ.head _ hst, by simpa [List.append_assoc] using hsy⟩
    · -- right2
      cases ζ with
      | nil =>
        have hst : Q.toProcessGraph.lts.Tr
            (.right2 k, [.sep] ++ δ.map .sym ++ [.sym (getTr k).write, .dollar] ++
              [].reverse.map .sym)
            .tau
            (.right4 k, [] ++ [.sym none, .dollar] ++
              ([.sep] ++ (δ ++ [(getTr k).write]).map .sym)) := by
          refine ⟨⟨.right2 k, .tau, .elem .dollar, [.sym none, .dollar], .right4 k⟩,
            Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, hdir, rfl⟩)))))),
            rfl, rfl, rfl, ⟨[.sep] ++ δ.map .sym ++ [.sym (getTr k).write],
              by simp [List.append_assoc], by simp⟩⟩
        have hnd : ∀ x ∈ ([.sep] ++ (δ ++ [(getTr k).write]).map .sym : List Data'),
            x ≠ .dollar := by simpa using hno_dollar δ [] (getTr k).write
        refine ⟨_, (hconv_right4 k _ [] none hdir hnd).head _ hst, ?_⟩
        simpa [tapeOfLists_write_move_right, List.append_assoc] using hright4_sync k δ [] none
      | cons g ζ' =>
        have hst : Q.toProcessGraph.lts.Tr
            (.right2 k, [.sep] ++ δ.map .sym ++ [.sym (getTr k).write, .dollar] ++
              (g :: ζ').reverse.map .sym)
            .tau
            (.right3 k g, [].map .sym ++ [.sep] ++ δ.map .sym ++
              [.sym (getTr k).write, .dollar] ++ ζ'.reverse.map .sym) := by
          refine ⟨⟨.right2 k, .tau, .elem (.sym g), [], .right3 k g⟩,
            Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, g, hdir, rfl⟩))))),
            rfl, rfl, rfl, ⟨[.sep] ++ δ.map .sym ++ [.sym (getTr k).write, .dollar] ++
              ζ'.reverse.map .sym, by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
        refine ⟨_, (hconv_right3 k δ ζ'.reverse [] g hdir).head _ hst, ?_⟩
        simpa [tapeOfLists_write_move_right, List.append_assoc] using hright4_sync k δ ζ' g
    · -- right3
      refine ⟨_, hconv_right3 k δ ζ₁ ζ₂ g hdir, ?_⟩
      simpa [tapeOfLists_write_move_right, List.reverse_reverse, List.append_assoc] using
        hright4_sync k δ (ζ₁ ++ ζ₂).reverse g
    · -- right4
      refine ⟨_, hconv_right4 k w₁ w₂ hd hdir hnd, ?_⟩
      simpa [hw, List.append_assoc] using hright4_sync k δ ζ' hd

end ReactiveTuringMachine

end Papers.arxiv_2502_08345
