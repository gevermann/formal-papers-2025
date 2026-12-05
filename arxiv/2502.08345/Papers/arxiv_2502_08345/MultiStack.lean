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

public import Papers.arxiv_2502_08345.RTMEquiv

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Reactive Multi-Stack Machines and Simulation by Queue Automata

This auxiliary module provides reactive `k`-stack machines and proves that every reactive
`k`-stack machine has a branching-bisimilar queue automaton (and hence an executable process).
It is used as the intermediate compilation layer from Mathlib's `Turing.PartrecToTM2` 4-stack
Turing machine to reactive Turing machines for Theorem 4 of Baeten and Luttik,
*The Queue Automaton Revisited* (`arXiv:2502.08345`).

## Main definitions

- `StackOp`, `MultiStackTransition`, `ReactiveMultiStack`: reactive `k`-stack machines.
- `stepStacks`, `ReactiveMultiStack.toProcessGraph`: operational semantics of a reactive
  `k`-stack machine.

## Main results

- `ReactiveMultiStack.exists_queueAutomaton_branchingBisim`: every reactive `k`-stack machine has
  a branching-bisimilar queue automaton (via head-caching and cyclic-rotation queue encoding).
- `ReactiveMultiStack.isExecutable`: the process graph of every reactive `k`-stack machine is
  executable.
-/

public section

namespace Papers.arxiv_2502_08345

universe u v

/-! ## Reactive `k`-stack machines -/

/-- Operations on `k` finite stacks over data alphabet `D`. -/
inductive StackOp (k : ℕ) (D : Type u) : Type u where
  /-- Leave all stacks unchanged. -/
  | nop : StackOp k D
  /-- Guard that stack `i` is empty, leaving all stacks unchanged. -/
  | testEmpty (i : Fin k) : StackOp k D
  /-- Push `d` onto the top of stack `i`. -/
  | push (i : Fin k) (d : D) : StackOp k D
  /-- Pop `d` from the top of stack `i`. -/
  | pop (i : Fin k) (d : D) : StackOp k D
  deriving DecidableEq

/-- A transition of a reactive `k`-stack machine. -/
@[ext]
structure MultiStackTransition (S : Type u) (A : Type v) (k : ℕ) (D : Type u) where
  /-- Source control state. -/
  src : S
  /-- Action label in `𝒜_τ`. -/
  act : ActTau A
  /-- Stack operation performed on the `k` stacks. -/
  op : StackOp k D
  /-- Target control state. -/
  dst : S

/-- Update relation on `k` stacks `Fin k → List D` for a single `StackOp`. -/
@[expose]
def stepStacks {k : ℕ} {D : Type u} (op : StackOp k D) (st st' : Fin k → List D) : Prop :=
  match op with
  | .nop => st' = st
  | .testEmpty i => st i = [] ∧ st' = st
  | .push i d => st' = Function.update st i (d :: st i)
  | .pop i d => ∃ r, st i = d :: r ∧ st' = Function.update st i r

/-- Characterization of `stepStacks .nop`. -/
theorem stepStacks_nop_iff {k : ℕ} {D : Type u} {st st' : Fin k → List D} :
    stepStacks .nop st st' ↔ st' = st := Iff.rfl

/-- Characterization of `stepStacks (.testEmpty i)`. -/
theorem stepStacks_testEmpty_iff {k : ℕ} {D : Type u} {i : Fin k} {st st' : Fin k → List D} :
    stepStacks (.testEmpty i) st st' ↔ st i = [] ∧ st' = st := Iff.rfl

/-- Characterization of `stepStacks (.push i d)`. -/
theorem stepStacks_push_iff {k : ℕ} {D : Type u} {i : Fin k} {d : D} {st st' : Fin k → List D} :
    stepStacks (.push i d) st st' ↔ st' = Function.update st i (d :: st i) := Iff.rfl

/-- Characterization of `stepStacks (.pop i d)`. -/
theorem stepStacks_pop_iff {k : ℕ} {D : Type u} {i : Fin k} {d : D} {st st' : Fin k → List D} :
    stepStacks (.pop i d) st st' ↔ ∃ r, st i = d :: r ∧ st' = Function.update st i r := Iff.rfl

/-- A finite-control reactive machine equipped with `k` stacks over a finite data alphabet. -/
structure ReactiveMultiStack (k : ℕ) (A : Type v) where
  /-- Control state set. -/
  State : Type u
  /-- Stack alphabet. -/
  Data : Type u
  /-- `State` is finite. -/
  stateFinite : Finite State
  /-- `State` is non-empty. -/
  stateNonempty : Nonempty State
  /-- Action alphabet `A` is finite. -/
  actFinite : Finite A
  /-- Action alphabet `A` is non-empty. -/
  actNonempty : Nonempty A
  /-- `Data` is finite. -/
  dataFinite : Finite Data
  /-- `Data` is non-empty. -/
  dataNonempty : Nonempty Data
  /-- Transition relation. -/
  transitions : Set (MultiStackTransition State A k Data)
  /-- Initial control state. -/
  init : State
  /-- Accepting control states. -/
  final : State → Prop

namespace ReactiveMultiStack

variable {k : ℕ} {A : Type v} (M : ReactiveMultiStack.{u, v} k A)

/-- The transition set of a reactive `k`-stack machine is automatically finite. -/
theorem transitions_finite : M.transitions.Finite := by
  classical
  have := M.stateFinite
  have := M.actFinite
  have := M.dataFinite
  let _ : Fintype M.State := Fintype.ofFinite M.State
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype M.Data := Fintype.ofFinite M.Data
  let fOp : Unit ⊕ Fin k ⊕ (Fin k × M.Data) ⊕ (Fin k × M.Data) → StackOp k M.Data := fun
    | .inl () => .nop
    | .inr (.inl i) => .testEmpty i
    | .inr (.inr (.inl ⟨i, d⟩)) => .push i d
    | .inr (.inr (.inr ⟨i, d⟩)) => .pop i d
  have hOpFin : Finite (StackOp k M.Data) :=
    Finite.of_surjective fOp fun
      | .nop => ⟨.inl (), rfl⟩
      | .testEmpty i => ⟨.inr (.inl i), rfl⟩
      | .push i d => ⟨.inr (.inr (.inl ⟨i, d⟩)), rfl⟩
      | .pop i d => ⟨.inr (.inr (.inr ⟨i, d⟩)), rfl⟩
  let _ : Fintype (StackOp k M.Data) := Fintype.ofFinite (StackOp k M.Data)
  let enc : M.State × ActTau A × StackOp k M.Data × M.State →
      MultiStackTransition M.State A k M.Data := fun ⟨s, a, o, t⟩ ↦ ⟨s, a, o, t⟩
  refine (Set.finite_univ.image enc).subset fun u _ ↦ ?_
  exact ⟨(u.src, u.act, u.op, u.dst), trivial, rfl⟩

/-- Process graph associated with a reactive `k`-stack machine `M`. -/
@[expose]
def toProcessGraph : ProcessGraph.{u, v} A where
  State := M.State × (Fin k → List M.Data)
  lts :=
    { Tr := fun p a p' ↦
        ∃ u ∈ M.transitions, u.src = p.1 ∧ u.act = a ∧ u.dst = p'.1 ∧ stepStacks u.op p.2 p'.2
      Term := fun p ↦ M.final p.1 }
  init := (M.init, fun _ ↦ [])

/-! ## Simulation of a reactive `k`-stack machine by a single-queue automaton -/

/-- Queue alphabet for simulating `k` stacks: data symbols and one separator `sep i` per stack. -/
private inductive MSQData (k : ℕ) (D : Type u) : Type u where
  | sym (d : D) : MSQData k D
  | sep (i : Fin k) : MSQData k D
  deriving DecidableEq

private instance instFiniteMSQData {k : ℕ} {D : Type u} [Finite D] : Finite (MSQData k D) := by
  let f : D ⊕ ULift.{u, 0} (Fin k) → MSQData k D := fun
    | .inl d => .sym d
    | .inr i => .sep i.down
  exact Finite.of_surjective f fun
    | .sym d => ⟨.inl d, rfl⟩
    | .sep i => ⟨.inr ⟨i⟩, rfl⟩

/-- Reconstruct a stack from its cached top `Option D` and remainder `List D`. -/
private def joinLeft {D : Type u} (top : Option D) (rest : List D) : List D :=
  match top with
  | none => []
  | some d => d :: rest

/-- Canonical ring layout of `k` stack remainders in a single queue:
`[(rest 0).reverse, sep 0, (rest 1).reverse, sep 1, ..., (rest (k-1)).reverse, sep (k-1)]`. -/
private def blockOf {k : ℕ} {D : Type u} (rest : Fin k → List D) (i : Fin k) : List (MSQData k D) :=
  (rest i).reverse.map .sym ++ [.sep i]

private def canonQueue {k : ℕ} {D : Type u} (rest : Fin k → List D) : List (MSQData k D) :=
  ((List.finRange k).map (blockOf rest)).flatten

/-- `IsCyclicRot l q` means `q` is a cyclic rotation of `l`. -/
private def IsCyclicRot {α : Type*} (l q : List α) : Prop :=
  ∃ u v, l = u ++ v ∧ q = v ++ u

private theorem isCyclicRot_refl {α : Type*} (l : List α) : IsCyclicRot l l :=
  ⟨[], l, rfl, (List.append_nil l).symm⟩

private theorem isCyclicRot_of_append_singleton {α : Type*} {l front : List α} {x : α}
    (h : IsCyclicRot l (front ++ [x])) : IsCyclicRot l (x :: front) := by
  rcases h with ⟨u, v, rfl, hq⟩
  cases u using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil] at hq
    exact ⟨front, [x], by simp [hq], rfl⟩
  | append_singleton u' y =>
    have hq' : front ++ [x] = (v ++ u') ++ [y] := by simpa [List.append_assoc] using hq
    have hf := List.append_inj_left' hq' rfl
    have hy := (List.cons.inj (List.append_inj_right' hq' rfl)).1
    subst y
    exact ⟨u', [x] ++ v, by simp [List.append_assoc], by simp [hf]⟩

private theorem finRange_split {k : ℕ} (i : Fin k) :
    List.finRange k =
      (List.finRange k).take i.val ++ [i] ++ (List.finRange k).drop (i.val + 1) := by
  have hi : i.val < (List.finRange k).length := by simp
  have hget : (List.finRange k)[i.val]'hi = i := by simp
  conv_lhs => rw [← List.take_append_drop i.val (List.finRange k)]
  rw [List.drop_eq_getElem_cons hi, hget, List.append_assoc]
  rfl

private def preBlocks {k : ℕ} {D : Type u} (rest : Fin k → List D) (i : Fin k) :
    List (MSQData k D) :=
  (((List.finRange k).take i.val).map (blockOf rest)).flatten

private def sufBlocks {k : ℕ} {D : Type u} (rest : Fin k → List D) (i : Fin k) :
    List (MSQData k D) :=
  (((List.finRange k).drop (i.val + 1)).map (blockOf rest)).flatten

private theorem canonQueue_split {k : ℕ} {D : Type u} (rest : Fin k → List D) (i : Fin k) :
    canonQueue rest =
      preBlocks rest i ++ (rest i).reverse.map .sym ++ [.sep i] ++ sufBlocks rest i := by
  unfold canonQueue preBlocks sufBlocks
  conv_lhs => rw [finRange_split i]
  simp [blockOf, List.append_assoc]

private theorem sep_not_mem_preBlocks {k : ℕ} {D : Type u} (rest : Fin k → List D) (i : Fin k) :
    MSQData.sep i ∉ preBlocks rest i := by
  intro h
  simp only [preBlocks, List.mem_flatten, List.mem_map] at h
  rcases h with ⟨_, ⟨j, hj, rfl⟩, hmem⟩
  have hlt : j.val < i.val := by
    rw [List.mem_iff_getElem] at hj
    rcases hj with ⟨idx, hidx, rfl⟩
    simp only [List.length_take, List.length_finRange] at hidx
    simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]
    omega
  simp only [blockOf, List.mem_append, List.mem_map, List.mem_singleton] at hmem
  rcases hmem with ⟨_, _, hc⟩ | hc
  · cases hc
  · have := MSQData.sep.inj hc
    omega

private theorem sep_not_mem_sufBlocks {k : ℕ} {D : Type u} (rest : Fin k → List D) (i : Fin k) :
    MSQData.sep i ∉ sufBlocks rest i := by
  intro h
  simp only [sufBlocks, List.mem_flatten, List.mem_map] at h
  rcases h with ⟨_, ⟨j, hj, rfl⟩, hmem⟩
  have hgt : i.val < j.val := by
    rw [List.mem_iff_getElem] at hj
    rcases hj with ⟨idx, hidx, rfl⟩
    simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]
    omega
  simp only [blockOf, List.mem_append, List.mem_map, List.mem_singleton] at hmem
  rcases hmem with ⟨_, _, hc⟩ | hc
  · cases hc
  · have := MSQData.sep.inj hc
    omega

private theorem preBlocks_update {k : ℕ} {D : Type u} (rest : Fin k → List D) (i : Fin k)
    (r' : List D) : preBlocks (Function.update rest i r') i = preBlocks rest i := by
  unfold preBlocks
  congr 1
  refine List.map_congr_left fun j hj ↦ ?_
  have hne : j ≠ i := by
    rw [List.mem_iff_getElem] at hj
    rcases hj with ⟨idx, hidx, rfl⟩
    simp only [List.length_take, List.length_finRange] at hidx
    intro heq
    have := congrArg Fin.val heq
    simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast] at this
    omega
  simp [blockOf, Function.update_of_ne hne]

private theorem sufBlocks_update {k : ℕ} {D : Type u} (rest : Fin k → List D) (i : Fin k)
    (r' : List D) : sufBlocks (Function.update rest i r') i = sufBlocks rest i := by
  unfold sufBlocks
  congr 1
  refine List.map_congr_left fun j hj ↦ ?_
  have hne : j ≠ i := by
    rw [List.mem_iff_getElem] at hj
    rcases hj with ⟨idx, hidx, rfl⟩
    intro heq
    have := congrArg Fin.val heq
    simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast] at this
    omega
  simp [blockOf, Function.update_of_ne hne]

private theorem isCyclicRot_split_sep {k : ℕ} {D : Type u} {rest : Fin k → List D}
    {q : List (MSQData k D)} (i : Fin k) (hrot : IsCyclicRot (canonQueue rest) q) :
    ∃ w₁ w₂, q = w₁ ++ [.sep i] ++ w₂ ∧
      w₂ ++ w₁ = sufBlocks rest i ++ preBlocks rest i ++ (rest i).reverse.map .sym ∧
      .sep i ∉ w₂ := by
  rcases hrot with ⟨u, v, huv, rfl⟩
  have hsplit := canonQueue_split rest i
  rw [hsplit] at huv
  let P := preBlocks rest i ++ (rest i).reverse.map .sym
  let S := sufBlocks rest i
  have huv' : u ++ v = P ++ [.sep i] ++ S := by simpa [P, S, List.append_assoc] using huv.symm
  have hnotP : MSQData.sep i ∉ P := by
    simp only [P, List.mem_append, List.mem_map, not_or]
    exact ⟨sep_not_mem_preBlocks rest i, by rintro ⟨_, _, hc⟩; cases hc⟩
  have hnotS : MSQData.sep i ∉ S := sep_not_mem_sufBlocks rest i
  by_cases hle : u.length ≤ P.length
  · have hP : P = u ++ P.drop u.length := by
      have htake : u = P.take u.length := by
        have h1 := congrArg (List.take u.length) huv'
        rw [List.take_left, List.append_assoc, List.take_append_of_le_length hle] at h1
        exact h1
      conv_lhs => rw [← List.take_append_drop u.length P, ← htake]
    have hv : v = P.drop u.length ++ [.sep i] ++ S := by
      have h1 : u ++ v = u ++ (P.drop u.length ++ [.sep i] ++ S) := by
        rw [huv', hP]; simp [List.append_assoc]
      exact List.append_cancel_left h1
    refine ⟨P.drop u.length, S ++ u, by simp [hv, List.append_assoc], ?_, ?_⟩
    · simp only [List.append_assoc]
      rw [← hP]
    · simp only [List.mem_append, not_or]
      refine ⟨hnotS, fun hu ↦ hnotP ?_⟩
      rw [hP]; exact List.mem_append_left _ hu
  · have hlt : P.length < u.length := Nat.lt_of_not_ge hle
    have hP1 : (P ++ [MSQData.sep i]).length ≤ u.length := by simp; omega
    have hu : u = P ++ [.sep i] ++ u.drop (P.length + 1) := by
      have h1 := congrArg (List.take (P.length + 1)) huv'
      have hlen : (P ++ [MSQData.sep i]).length = P.length + 1 := by simp
      rw [← hlen, List.take_append_of_le_length hP1, List.take_left] at h1
      conv_lhs => rw [← List.take_append_drop (P.length + 1) u, ← hlen, h1, hlen]
    have hS : S = u.drop (P.length + 1) ++ v := by
      have h1 : (P ++ [.sep i]) ++ (u.drop (P.length + 1) ++ v) = (P ++ [.sep i]) ++ S := by
        rw [← huv', hu]; simp [List.append_assoc]
      exact (List.append_cancel_left h1).symm
    refine ⟨v ++ P, u.drop (P.length + 1), by rw [hu]; simp [List.append_assoc], ?_, ?_⟩
    · simp only [List.append_assoc]
      rw [← List.append_assoc (u.drop (P.length + 1)) v P, ← hS]
    · intro hmem
      exact hnotS (hS ▸ List.mem_append_left _ hmem)

private theorem last_of_blockList {k : ℕ} {D : Type u} (rest : Fin k → List D) (is : List (Fin k)) :
    let L := (is.map (blockOf rest)).flatten
    L = [] ∨ ∃ front j, L = front ++ [.sep j] := by
  induction is using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton is' j _ =>
    refine Or.inr ⟨(is'.map (blockOf rest)).flatten ++ (rest j).reverse.map .sym, j, ?_⟩
    simp [blockOf, List.append_assoc]

private theorem sep_suf_pre_ends_in_sep {k : ℕ} {D : Type u} (rest : Fin k → List D) (i : Fin k) :
    ∃ front j, [.sep i] ++ sufBlocks rest i ++ preBlocks rest i = front ++ [.sep j] := by
  rcases last_of_blockList rest ((List.finRange k).take i.val) with hpre | ⟨f, j, hpre⟩
  · rcases last_of_blockList rest ((List.finRange k).drop (i.val + 1)) with hsuf | ⟨f, j, hsuf⟩
    · exact ⟨[], i, by dsimp only [preBlocks, sufBlocks]; rw [hpre, hsuf]; simp⟩
    · exact ⟨[.sep i] ++ f, j,
        by dsimp only [preBlocks, sufBlocks]; rw [hpre, hsuf]; simp⟩
  · exact ⟨[.sep i] ++ sufBlocks rest i ++ f, j,
      by dsimp only [preBlocks]; rw [hpre]; simp [List.append_assoc]⟩

/-- Control state space for the 1-queue automaton simulating a reactive `k`-stack machine. -/
private inductive MSQState (S : Type u) (k : ℕ) (D : Type u) (K : ℕ) : Type u where
  | init' : MSQState S k D K
  | main (s : S) (top : Fin k → Option D) : MSQState S k D K
  | pushWait (idx : Fin K) (top' : Fin k → Option D) (oldTop : D) : MSQState S k D K
  | popFind (idx : Fin K) (top : Fin k → Option D) : MSQState S k D K
  | popTake (idx : Fin K) (top : Fin k → Option D) : MSQState S k D K

private instance instFiniteMSQState {S : Type u} {k : ℕ} {D : Type u} {K : ℕ}
    [Finite S] [Finite D] : Finite (MSQState S k D K) := by
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype D := Fintype.ofFinite D
  let Top := Fin k → Option D
  let FK := ULift.{u, 0} (Fin K)
  let f : ULift.{u, 0} Unit ⊕ (S × Top) ⊕ (FK × Top × D) ⊕ (FK × Top) ⊕ (FK × Top) →
      MSQState S k D K := fun
    | .inl _ => .init'
    | .inr (.inl ⟨s, t⟩) => .main s t
    | .inr (.inr (.inl ⟨idx, t, d⟩)) => .pushWait idx.down t d
    | .inr (.inr (.inr (.inl ⟨idx, t⟩))) => .popFind idx.down t
    | .inr (.inr (.inr (.inr ⟨idx, t⟩))) => .popTake idx.down t
  exact Finite.of_surjective f fun
    | .init' => ⟨.inl ⟨()⟩, rfl⟩
    | .main s t => ⟨.inr (.inl ⟨s, t⟩), rfl⟩
    | .pushWait idx t d => ⟨.inr (.inr (.inl ⟨⟨idx⟩, t, d⟩)), rfl⟩
    | .popFind idx t => ⟨.inr (.inr (.inr (.inl ⟨⟨idx⟩, t⟩))), rfl⟩
    | .popTake idx t => ⟨.inr (.inr (.inr (.inr ⟨⟨idx⟩, t⟩))), rfl⟩

/-- Every reactive `k`-stack machine has a branching-bisimilar single-queue automaton. -/
theorem exists_queueAutomaton_branchingBisim :
    ∃ Q : QueueAutomaton.{u, v} A, M.toProcessGraph.BranchingBisim Q.toProcessGraph := by
  classical
  have := M.stateFinite
  have := M.dataFinite
  have := M.actFinite
  have := M.stateNonempty
  have := M.dataNonempty
  have := M.actNonempty
  let tFinset : Finset (MultiStackTransition M.State A k M.Data) := M.transitions_finite.toFinset
  let K : ℕ := Fintype.card { u // u ∈ tFinset }
  let e : { u // u ∈ tFinset } ≃ Fin K := Fintype.equivFin { u // u ∈ tFinset }
  let getTr (idx : Fin K) : MultiStackTransition M.State A k M.Data := (e.symm idx).1
  have hgetTr_mem (idx : Fin K) : getTr idx ∈ M.transitions :=
    M.transitions_finite.mem_toFinset.mp (e.symm idx).2
  let State' := MSQState M.State k M.Data K
  let Data' := MSQData k M.Data
  let initQueue : List Data' := (List.finRange k).map .sep
  have hinitQueue : initQueue = canonQueue (fun _ : Fin k ↦ ([] : List M.Data)) := by
    simp only [initQueue, canonQueue]
    induction (List.finRange k) with
    | nil => rfl
    | cons j js ih => simp [blockOf, ih]
  let TInit : Set (QATransition State' A Data') :=
    { ⟨.init', .tau, .empty, initQueue, .main M.init (fun _ ↦ none)⟩ }
  let TMainNop : Set (QATransition State' A Data') :=
    { tr | ∃ (idx : Fin K) (top : Fin k → Option M.Data),
      (getTr idx).op = .nop ∧
      tr = ⟨.main (getTr idx).src top, (getTr idx).act, .any, [], .main (getTr idx).dst top⟩ }
  let TMainTest : Set (QATransition State' A Data') :=
    { tr | ∃ (idx : Fin K) (i : Fin k) (top : Fin k → Option M.Data),
      (getTr idx).op = .testEmpty i ∧ top i = none ∧
      tr = ⟨.main (getTr idx).src top, (getTr idx).act, .any, [], .main (getTr idx).dst top⟩ }
  let TMainPushEmpty : Set (QATransition State' A Data') :=
    { tr | ∃ (idx : Fin K) (i : Fin k) (d : M.Data) (top : Fin k → Option M.Data),
      (getTr idx).op = .push i d ∧ top i = none ∧
      tr = ⟨.main (getTr idx).src top, (getTr idx).act, .any, [],
        .main (getTr idx).dst (Function.update top i (some d))⟩ }
  let TMainPushNonempty : Set (QATransition State' A Data') :=
    { tr | ∃ (idx : Fin K) (i : Fin k) (d oldTop : M.Data) (top : Fin k → Option M.Data),
      (getTr idx).op = .push i d ∧ top i = some oldTop ∧
      tr = ⟨.main (getTr idx).src top, (getTr idx).act, .any, [],
        .pushWait idx (Function.update top i (some d)) oldTop⟩ }
  let TMainPop : Set (QATransition State' A Data') :=
    { tr | ∃ (idx : Fin K) (i : Fin k) (d : M.Data) (top : Fin k → Option M.Data),
      (getTr idx).op = .pop i d ∧ top i = some d ∧
      tr = ⟨.main (getTr idx).src top, (getTr idx).act, .any, [], .popFind idx top⟩ }
  let TPushRot : Set (QATransition State' A Data') :=
    { tr | ∃ (idx : Fin K) (i : Fin k) (d oldTop : M.Data) (top' : Fin k → Option M.Data)
        (x : Data'),
      (getTr idx).op = .push i d ∧ x ≠ .sep i ∧
      tr = ⟨.pushWait idx top' oldTop, .tau, .elem x, [x], .pushWait idx top' oldTop⟩ }
  let TPushDone : Set (QATransition State' A Data') :=
    { tr | ∃ (idx : Fin K) (i : Fin k) (d oldTop : M.Data) (top' : Fin k → Option M.Data),
      (getTr idx).op = .push i d ∧
      tr = ⟨.pushWait idx top' oldTop, .tau, .elem (.sep i), [.sym oldTop, .sep i],
        .main (getTr idx).dst top'⟩ }
  let TPopRot : Set (QATransition State' A Data') :=
    { tr | ∃ (idx : Fin K) (i : Fin k) (d : M.Data) (top : Fin k → Option M.Data) (x : Data'),
      (getTr idx).op = .pop i d ∧ x ≠ .sep i ∧
      tr = ⟨.popFind idx top, .tau, .elem x, [x], .popFind idx top⟩ }
  let TPopFound : Set (QATransition State' A Data') :=
    { tr | ∃ (idx : Fin K) (i : Fin k) (d : M.Data) (top : Fin k → Option M.Data),
      (getTr idx).op = .pop i d ∧
      tr = ⟨.popFind idx top, .tau, .elem (.sep i), [.sep i], .popTake idx top⟩ }
  let TPopTakeSym : Set (QATransition State' A Data') :=
    { tr | ∃ (idx : Fin K) (i : Fin k) (d x : M.Data) (top : Fin k → Option M.Data),
      (getTr idx).op = .pop i d ∧
      tr = ⟨.popTake idx top, .tau, .elem (.sym x), [],
        .main (getTr idx).dst (Function.update top i (some x))⟩ }
  let TPopTakeSep : Set (QATransition State' A Data') :=
    { tr | ∃ (idx : Fin K) (i j : Fin k) (d : M.Data) (top : Fin k → Option M.Data),
      (getTr idx).op = .pop i d ∧
      tr = ⟨.popTake idx top, .tau, .elem (.sep j), [.sep j],
        .main (getTr idx).dst (Function.update top i none)⟩ }
  let T' : Set (QATransition State' A Data') :=
    TInit ∪ TMainNop ∪ TMainTest ∪ TMainPushEmpty ∪ TMainPushNonempty ∪ TMainPop ∪
    TPushRot ∪ TPushDone ∪ TPopRot ∪ TPopFound ∪ TPopTakeSym ∪ TPopTakeSep
  have hT'_fin : T'.Finite := by
    let _ : Fintype State' := Fintype.ofFinite State'
    let _ : Fintype A := Fintype.ofFinite A
    let _ : Fintype Data' := Fintype.ofFinite Data'
    let _ : Fintype (QueueHead Data') :=
      Fintype.ofEquiv (Option (Option Data'))
        { toFun := fun | none => .empty | some none => .any | some (some x) => .elem x
          invFun := fun | .empty => none | .any => some none | .elem x => some (some x)
          left_inv := fun o ↦ by cases o with | none => rfl | some o' => cases o' <;> rfl
          right_inv := fun h ↦ by cases h <;> rfl }
    let enqVals : Set (List Data') :=
      {[], initQueue} ∪ (Set.range fun x : Data' ↦ [x]) ∪
        (Set.range fun p : M.Data × Fin k ↦ [.sym p.1, .sep p.2])
    have henq_fin : enqVals.Finite := by
      refine (((Set.finite_singleton _).union (Set.finite_singleton _)).union
        (Set.finite_range _)).union (Set.finite_range _)
    let _ : Fintype { l : List Data' // l ∈ enqVals } := henq_fin.fintype
    let enc : State' × ActTau A × QueueHead Data' × { l : List Data' // l ∈ enqVals } × State' →
        QATransition State' A Data' := fun ⟨s, a, h, l, t⟩ ↦ ⟨s, a, h, l.1, t⟩
    refine (Set.finite_univ.image enc).subset fun tr htr ↦ ?_
    have hmem : tr.enq ∈ enqVals := by
      rcases htr with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
      · rcases h with rfl; exact Or.inl (Or.inl (Or.inr rfl))
      · rcases h with ⟨_, _, _, rfl⟩; exact Or.inl (Or.inl (Or.inl rfl))
      · rcases h with ⟨_, _, _, _, _, rfl⟩; exact Or.inl (Or.inl (Or.inl rfl))
      · rcases h with ⟨_, _, _, _, _, _, rfl⟩; exact Or.inl (Or.inl (Or.inl rfl))
      · rcases h with ⟨_, _, _, _, _, _, _, rfl⟩; exact Or.inl (Or.inl (Or.inl rfl))
      · rcases h with ⟨_, _, _, _, _, _, rfl⟩; exact Or.inl (Or.inl (Or.inl rfl))
      · rcases h with ⟨_, _, _, _, _, x, _, _, rfl⟩; exact Or.inl (Or.inr ⟨x, rfl⟩)
      · rcases h with ⟨_, i, _, oldTop, _, _, rfl⟩; exact Or.inr ⟨(oldTop, i), rfl⟩
      · rcases h with ⟨_, _, _, _, x, _, _, rfl⟩; exact Or.inl (Or.inr ⟨x, rfl⟩)
      · rcases h with ⟨_, i, _, _, _, rfl⟩; exact Or.inl (Or.inr ⟨.sep i, rfl⟩)
      · rcases h with ⟨_, _, _, _, _, _, rfl⟩; exact Or.inl (Or.inl (Or.inl rfl))
      · rcases h with ⟨_, _, j, _, _, _, rfl⟩; exact Or.inl (Or.inr ⟨.sep j, rfl⟩)
    exact ⟨(tr.src, tr.act, tr.head, ⟨tr.enq, hmem⟩, tr.dst), trivial, rfl⟩
  let Q : QueueAutomaton.{u, v} A :=
    { State := State'
      Data := Data'
      stateFinite := inferInstance
      stateNonempty := ⟨.init'⟩
      actFinite := M.actFinite
      actNonempty := M.actNonempty
      dataFinite := inferInstance
      dataNonempty := ⟨.sym M.dataNonempty.some⟩
      transitions := T'
      transitions_finite := hT'_fin
      init := .init'
      final := fun s ↦ match s with | .main x _ => M.final x | _ => False }
  let Sync : (M.State × (Fin k → List M.Data)) → (State' × List Data') → Prop :=
    fun ⟨s, st⟩ ⟨s', q'⟩ ↦
      ∃ (top : Fin k → Option M.Data) (rest : Fin k → List M.Data),
        (∀ i, top i = none → rest i = []) ∧
        (∀ i, st i = joinLeft (top i) (rest i)) ∧
        s' = .main s top ∧
        IsCyclicRot (canonQueue rest) q'
  let Trans : (M.State × (Fin k → List M.Data)) → (State' × List Data') → Prop :=
    fun ⟨s, st⟩ ⟨s', q'⟩ ↦
      ((s, st) = (M.init, fun _ ↦ []) ∧ (s', q') = (.init', [])) ∨
      (∃ (idx : Fin K) (i : Fin k) (d oldTop : M.Data)
          (top : Fin k → Option M.Data) (rest : Fin k → List M.Data) (w₁ w₂ : List Data'),
        (getTr idx).op = .push i d ∧
        top i = some oldTop ∧
        (∀ j, top j = none → rest j = []) ∧
        s = (getTr idx).dst ∧
        (∀ j, st j = Function.update (fun l ↦ joinLeft (top l) (rest l)) i
          (d :: oldTop :: rest i) j) ∧
        s' = .pushWait idx (Function.update top i (some d)) oldTop ∧
        q' = w₁ ++ [.sep i] ++ w₂ ∧
        w₂ ++ w₁ = sufBlocks rest i ++ preBlocks rest i ++ (rest i).reverse.map .sym ∧
        .sep i ∉ w₂) ∨
      (∃ (idx : Fin K) (i : Fin k) (d : M.Data)
          (top : Fin k → Option M.Data) (rest : Fin k → List M.Data) (w₁ w₂ : List Data'),
        (getTr idx).op = .pop i d ∧
        top i = some d ∧
        (∀ j, top j = none → rest j = []) ∧
        s = (getTr idx).dst ∧
        (∀ j, st j = Function.update (fun l ↦ joinLeft (top l) (rest l)) i (rest i) j) ∧
        s' = .popFind idx top ∧
        q' = w₁ ++ [.sep i] ++ w₂ ∧
        w₂ ++ w₁ = sufBlocks rest i ++ preBlocks rest i ++ (rest i).reverse.map .sym ∧
        .sep i ∉ w₂) ∨
      (∃ (idx : Fin K) (i : Fin k) (d : M.Data)
          (top : Fin k → Option M.Data) (rest : Fin k → List M.Data),
        (getTr idx).op = .pop i d ∧
        top i = some d ∧
        (∀ j, top j = none → rest j = []) ∧
        s = (getTr idx).dst ∧
        (∀ j, st j = Function.update (fun l ↦ joinLeft (top l) (rest l)) i (rest i) j) ∧
        s' = .popTake idx top ∧
        q' = [.sep i] ++ sufBlocks rest i ++ preBlocks rest i ++ (rest i).reverse.map .sym)
  -- Helper: finish `pushWait` to `Sync`.
  have hpush_rot_sync : ∀ (i : Fin k) (oldTop : M.Data) (rest : Fin k → List M.Data),
      IsCyclicRot (canonQueue (Function.update rest i (oldTop :: rest i)))
        ([.sym oldTop, .sep i] ++ sufBlocks rest i ++ preBlocks rest i ++
          (rest i).reverse.map .sym) := by
    intro i oldTop rest
    refine ⟨preBlocks rest i ++ (rest i).reverse.map .sym,
      [.sym oldTop, .sep i] ++ sufBlocks rest i, ?_, ?_⟩
    · rw [canonQueue_split, preBlocks_update, sufBlocks_update, Function.update_self]
      simp [List.append_assoc]
    · simp [List.append_assoc]
  -- Helper: finish `popTake` to `Sync`.
  have hpopTake_conv : ∀ (idx : Fin K) (i : Fin k) (d : M.Data)
      (top : Fin k → Option M.Data) (rest : Fin k → List M.Data),
      (getTr idx).op = .pop i d →
      (∀ j, top j = none → rest j = []) →
      ∃ p', Q.toProcessGraph.lts.TauSteps
        (.popTake idx top,
          [.sep i] ++ sufBlocks rest i ++ preBlocks rest i ++ (rest i).reverse.map .sym) p' ∧
        Sync ((getTr idx).dst,
          Function.update (fun l ↦ joinLeft (top l) (rest l)) i (rest i)) p' := by
    intro idx i d top rest hop htr
    cases hr : rest i with
    | nil =>
      obtain ⟨front, j, hfront⟩ := sep_suf_pre_ends_in_sep rest i
      refine ⟨(.main (getTr idx).dst (Function.update top i none), .sep j :: front),
        .single _ ⟨⟨.popTake idx top, .tau, .elem (.sep j), [.sep j],
            .main (getTr idx).dst (Function.update top i none)⟩,
          Or.inr ⟨idx, i, j, d, top, hop, rfl⟩, rfl, rfl, rfl,
          ⟨front, by simpa [hr, List.append_assoc] using hfront, rfl⟩⟩,
        Function.update top i none, rest, ?_, ?_, rfl, ?_⟩
      · intro l hl
        by_cases hli : l = i
        · subst hli; exact hr
        · rw [Function.update_of_ne hli] at hl; exact htr l hl
      · intro l
        by_cases hli : l = i
        · subst hli; simp [joinLeft]
        · simp [Function.update_of_ne hli]
      · apply isCyclicRot_of_append_singleton
        rw [← hfront]
        refine ⟨preBlocks rest i, [.sep i] ++ sufBlocks rest i, ?_, by simp⟩
        rw [canonQueue_split rest i, hr]; simp [List.append_assoc]
    | cons x r' =>
      refine ⟨(.main (getTr idx).dst (Function.update top i (some x)),
          [.sep i] ++ sufBlocks rest i ++ preBlocks rest i ++ r'.reverse.map .sym),
        .single _ ⟨⟨.popTake idx top, .tau, .elem (.sym x), [],
            .main (getTr idx).dst (Function.update top i (some x))⟩,
          Or.inl (Or.inr ⟨idx, i, d, x, top, hop, rfl⟩), rfl, rfl, rfl,
          ⟨[.sep i] ++ sufBlocks rest i ++ preBlocks rest i ++ r'.reverse.map .sym,
            by simp [List.append_assoc], rfl⟩⟩,
        Function.update top i (some x), Function.update rest i r', ?_, ?_, rfl, ?_⟩
      · intro l hl
        by_cases hli : l = i
        · subst hli; simp at hl
        · rw [Function.update_of_ne hli] at hl ⊢; exact htr l hl
      · intro l
        by_cases hli : l = i
        · subst hli; simp [joinLeft]
        · simp [Function.update_of_ne hli]
      · refine ⟨preBlocks rest i ++ r'.reverse.map .sym, [.sep i] ++ sufBlocks rest i, ?_,
          by simp [List.append_assoc]⟩
        rw [canonQueue_split, preBlocks_update, sufBlocks_update, Function.update_self]
        simp [List.append_assoc]
  refine ⟨Q, ProcessGraph.BranchingBisim.of_het
    (IsBranchingBisimHet.of_synced Sync Trans ?_ ?_ ?_ ?_ ?_ ?_) (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · -- hsync_fwd
    rintro ⟨s, st⟩ ⟨s', q'⟩ ⟨top, rest, htr, hst, rfl, hrot⟩ a ⟨t, st'⟩
      ⟨u, hu, rfl, rfl, rfl, hstep⟩
    let idx : Fin K := e ⟨u, M.transitions_finite.mem_toFinset.mpr hu⟩
    have hidx : getTr idx = u := by simp [getTr, idx]
    cases hop : u.op with
    | nop =>
      rw [hop] at hstep; subst hstep
      refine ⟨(.main u.dst top, q'),
        ⟨⟨.main u.src top, u.act, .any, [], .main u.dst top⟩,
          Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inr ⟨idx, top, by rw [hidx, hop], by simp [hidx]⟩)))))))))),
          rfl, rfl, rfl, rfl⟩,
        Or.inl ⟨top, rest, htr, hst, rfl, hrot⟩⟩
    | testEmpty i =>
      rw [hop] at hstep; rcases hstep with ⟨hemp, rfl⟩
      have htop : top i = none := by
        have := hst i; rw [hemp] at this; cases h : top i <;> simp [h, joinLeft] at this ⊢
      refine ⟨(.main u.dst top, q'),
        ⟨⟨.main u.src top, u.act, .any, [], .main u.dst top⟩,
          Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inr ⟨idx, i, top, by rw [hidx, hop], htop, by simp [hidx]⟩))))))))),
          rfl, rfl, rfl, rfl⟩,
        Or.inl ⟨top, rest, htr, hst, rfl, hrot⟩⟩
    | push i d =>
      rw [hop] at hstep; subst hstep
      cases hti : top i with
      | none =>
        have hri : rest i = [] := htr i hti
        refine ⟨(.main u.dst (Function.update top i (some d)), q'),
          ⟨⟨.main u.src top, u.act, .any, [], .main u.dst (Function.update top i (some d))⟩,
            Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
              (Or.inr ⟨idx, i, d, top, by rw [hidx, hop], hti, by simp [hidx]⟩)))))))),
            rfl, rfl, rfl, rfl⟩,
          Or.inl ⟨Function.update top i (some d), rest, ?_, ?_, rfl, hrot⟩⟩
        · intro j hj
          by_cases hji : j = i
          · subst hji; simp at hj
          · rw [Function.update_of_ne hji] at hj; exact htr j hj
        · intro j
          by_cases hji : j = i
          · subst hji; simp [hst j, hti, hri, joinLeft]
          · simp [Function.update_of_ne hji, hst j]
      | some oldTop =>
        obtain ⟨w₁, w₂, hq, hw, hnot⟩ := isCyclicRot_split_sep i hrot
        refine ⟨(.pushWait idx (Function.update top i (some d)) oldTop, q'),
          ⟨⟨.main u.src top, u.act, .any, [],
              .pushWait idx (Function.update top i (some d)) oldTop⟩,
            Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
              (Or.inr ⟨idx, i, d, oldTop, top, by rw [hidx, hop], hti, by simp [hidx]⟩))))))),
            rfl, rfl, rfl, rfl⟩,
          Or.inr (Or.inr (Or.inl ⟨idx, i, d, oldTop, top, rest, w₁, w₂, by rw [hidx, hop], hti,
            htr, by rw [hidx], ?_, rfl, hq, hw, hnot⟩))⟩
        intro j
        by_cases hji : j = i
        · subst hji; simp [hst j, hti, joinLeft]
        · simp [Function.update_of_ne hji, hst j]
    | pop i d =>
      rw [hop] at hstep; rcases hstep with ⟨r, hsti, rfl⟩
      have hti : top i = some d ∧ rest i = r := by
        dsimp only at hsti
        have := hst i; rw [hsti] at this
        cases h : top i with
        | none => simp [h, joinLeft] at this
        | some e =>
          simp only [h, joinLeft, List.cons.injEq] at this
          exact ⟨by rw [this.1], this.2.symm⟩
      obtain ⟨w₁, w₂, hq, hw, hnot⟩ := isCyclicRot_split_sep i hrot
      refine ⟨(.popFind idx top, q'),
        ⟨⟨.main u.src top, u.act, .any, [], .popFind idx top⟩,
          Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inr ⟨idx, i, d, top, by rw [hidx, hop], hti.1, by simp [hidx]⟩)))))),
          rfl, rfl, rfl, rfl⟩,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨idx, i, d, top, rest, w₁, w₂, by rw [hidx, hop], hti.1,
          htr, by rw [hidx], ?_, rfl, hq, hw, hnot⟩)))⟩
      intro j
      by_cases hji : j = i
      · subst hji; simp [hti.2]
      · simp [Function.update_of_ne hji, hst j]
  · -- hsync_bwd
    rintro ⟨s, st⟩ ⟨s', q'⟩ ⟨top, rest, htr, hst, rfl, hrot⟩ a ⟨s'', q''⟩
      ⟨tr, htrm, hsrc, hact, hdst, hsq⟩
    rcases htrm with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · rcases h with rfl; cases hsrc
    · rcases h with ⟨idx, top', hop, rfl⟩
      obtain ⟨hs, htop'⟩ := MSQState.main.inj hsrc
      rcases hs with rfl; subst top'
      rcases hact with rfl; rcases hdst with rfl; rcases hsq with rfl
      exact Or.inl ⟨((getTr idx).dst, st),
        ⟨getTr idx, hgetTr_mem idx, rfl, rfl, rfl, by simp [hop, stepStacks]⟩,
        Or.inl ⟨top, rest, htr, hst, rfl, hrot⟩⟩
    · rcases h with ⟨idx, i, top', hop, hti, rfl⟩
      obtain ⟨hs, htop'⟩ := MSQState.main.inj hsrc
      rcases hs with rfl; subst top'
      rcases hact with rfl; rcases hdst with rfl; rcases hsq with rfl
      exact Or.inl ⟨((getTr idx).dst, st),
        ⟨getTr idx, hgetTr_mem idx, rfl, rfl, rfl,
          by simp [hop, stepStacks, hst i, hti, joinLeft]⟩,
        Or.inl ⟨top, rest, htr, hst, rfl, hrot⟩⟩
    · rcases h with ⟨idx, i, d, top', hop, hti, rfl⟩
      obtain ⟨hs, htop'⟩ := MSQState.main.inj hsrc
      rcases hs with rfl; subst top'
      rcases hact with rfl; rcases hdst with rfl; rcases hsq with rfl
      have hri : rest i = [] := htr i hti
      refine Or.inl ⟨((getTr idx).dst, Function.update st i (d :: st i)),
        ⟨getTr idx, hgetTr_mem idx, rfl, rfl, rfl, by simp [hop, stepStacks]⟩,
        Or.inl ⟨Function.update top i (some d), rest, ?_, ?_, rfl, hrot⟩⟩
      · intro j hj
        by_cases hji : j = i
        · subst hji; simp at hj
        · rw [Function.update_of_ne hji] at hj; exact htr j hj
      · intro j
        by_cases hji : j = i
        · subst hji; simp [hst j, hti, hri, joinLeft]
        · simp [Function.update_of_ne hji, hst j]
    · rcases h with ⟨idx, i, d, oldTop, top', hop, hti, rfl⟩
      obtain ⟨hs, htop'⟩ := MSQState.main.inj hsrc
      rcases hs with rfl; subst top'
      rcases hact with rfl; rcases hdst with rfl; rcases hsq with rfl
      obtain ⟨w₁, w₂, hq, hw, hnot⟩ := isCyclicRot_split_sep i hrot
      refine Or.inl ⟨((getTr idx).dst, Function.update st i (d :: st i)),
        ⟨getTr idx, hgetTr_mem idx, rfl, rfl, rfl, by simp [hop, stepStacks]⟩,
        Or.inr (Or.inr (Or.inl ⟨idx, i, d, oldTop, top, rest, w₁, w₂, hop, hti, htr, rfl,
          ?_, rfl, by simpa using hq, hw, hnot⟩))⟩
      intro j
      by_cases hji : j = i
      · subst hji; simp [hst j, hti, joinLeft]
      · simp [Function.update_of_ne hji, hst j]
    · rcases h with ⟨idx, i, d, top', hop, hti, rfl⟩
      obtain ⟨hs, htop'⟩ := MSQState.main.inj hsrc
      rcases hs with rfl; subst top'
      rcases hact with rfl; rcases hdst with rfl; rcases hsq with rfl
      obtain ⟨w₁, w₂, hq, hw, hnot⟩ := isCyclicRot_split_sep i hrot
      refine Or.inl ⟨((getTr idx).dst, Function.update st i (rest i)),
        ⟨getTr idx, hgetTr_mem idx, rfl, rfl, rfl,
          by simp [hop, stepStacks, hst i, hti, joinLeft]⟩,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨idx, i, d, top, rest, w₁, w₂, hop, hti, htr, rfl,
          ?_, rfl, by simpa using hq, hw, hnot⟩)))⟩
      intro j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji, hst j]
    all_goals (first
      | (rcases h with ⟨_, _, _, _, _, _, rfl⟩; cases hsrc)
      | (rcases h with ⟨_, _, _, _, _, _, _, rfl⟩; cases hsrc)
      | (rcases h with ⟨_, _, _, _, _, _, _, _, rfl⟩; cases hsrc))
  · -- hsync_term
    rintro ⟨s, st⟩ ⟨s', q'⟩ ⟨_, _, _, _, rfl, _⟩; rfl
  · -- htrans_not_term
    rintro ⟨s, st⟩ ⟨s', q'⟩ ht hterm
    rcases ht with ⟨_, h⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩
    · cases h; exact hterm
    all_goals exact hterm
  · -- htrans_bwd
    rintro ⟨s, st⟩ ⟨s', q'⟩ ht a ⟨s'', q''⟩ ⟨tr, htrm, hsrc, hact, hdst, hsq⟩
    rcases ht with ⟨hp, hp'⟩ |
      ⟨idx, i, d, oldTop, top, rest, w₁, w₂, hop, hti, htr, rfl, hst, rfl, rfl, hw, hnot⟩ |
      ⟨idx, i, d, top, rest, w₁, w₂, hop, hti, htr, rfl, hst, rfl, rfl, hw, hnot⟩ |
      ⟨idx, i, d, top, rest, hop, hti, htr, rfl, hst, rfl, rfl⟩
    · -- init'
      cases hp; cases hp'
      rcases htrm with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
      · rcases h with rfl; rcases hact with rfl; rcases hdst with rfl; rcases hsq with ⟨_, rfl⟩
        exact ⟨rfl, Or.inl ⟨fun _ ↦ none, fun _ ↦ [], fun _ _ ↦ rfl, fun _ ↦ rfl, rfl,
          by rw [hinitQueue]; exact isCyclicRot_refl _⟩⟩
      all_goals (first
        | (rcases h with ⟨_, _, _, rfl⟩; cases hsrc)
        | (rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc)
        | (rcases h with ⟨_, _, _, _, _, _, rfl⟩; cases hsrc)
        | (rcases h with ⟨_, _, _, _, _, _, _, rfl⟩; cases hsrc)
        | (rcases h with ⟨_, _, _, _, _, _, _, _, rfl⟩; cases hsrc))
    · -- pushWait
      rcases htrm with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
      · rcases h with rfl; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨idx', i', d', oldTop', top'', x, hop', hxne, rfl⟩
        obtain ⟨hidx', htop'', hold'⟩ := MSQState.pushWait.inj hsrc
        subst idx'; subst top''; subst oldTop'
        have hi' : i' = i := by rw [hop] at hop'; exact (StackOp.push.inj hop').1.symm
        subst i'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨qRest, hqeq, rfl⟩
        cases w₂ using List.reverseRecOn with
        | nil =>
          simp only [List.append_nil] at hqeq
          have := (List.cons.inj (List.append_inj_right' hqeq rfl)).1
          exact False.elim (hxne this.symm)
        | append_singleton w₂' y =>
          have hqeq' : (w₁ ++ [.sep i] ++ w₂') ++ [y] = qRest ++ [x] := by
            simpa [List.append_assoc] using hqeq
          have hqRest := List.append_inj_left' hqeq' rfl
          have hy := (List.cons.inj (List.append_inj_right' hqeq' rfl)).1
          subst y; subst hqRest
          exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨idx, i, d, oldTop, top, rest, x :: w₁, w₂',
            hop, hti, htr, rfl, hst, rfl, by simp [List.append_assoc],
            by simpa [List.append_assoc] using hw,
            fun hm ↦ hnot (List.mem_append_left _ hm)⟩))⟩
      · rcases h with ⟨idx', i', d', oldTop', top'', hop', rfl⟩
        obtain ⟨hidx', htop'', hold'⟩ := MSQState.pushWait.inj hsrc
        subst idx'; subst top''; subst oldTop'
        have hi' : i' = i := by rw [hop] at hop'; exact (StackOp.push.inj hop').1.symm
        subst i'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨qRest, hqeq, rfl⟩
        cases w₂ using List.reverseRecOn with
        | nil =>
          simp only [List.append_nil] at hqeq hw
          have hqRest := List.append_inj_left' hqeq rfl; subst hqRest
          refine ⟨rfl, Or.inl ⟨Function.update top i (some d),
            Function.update rest i (oldTop :: rest i), ?_, ?_, rfl, ?_⟩⟩
          · intro j hj
            by_cases hji : j = i
            · subst hji; simp at hj
            · rw [Function.update_of_ne hji] at hj ⊢; exact htr j hj
          · intro j
            by_cases hji : j = i
            · subst hji; simp [hst j, joinLeft]
            · simp [hst j, Function.update_of_ne hji]
          · simpa [hw, List.append_assoc] using hpush_rot_sync i oldTop rest
        | append_singleton w₂' y =>
          have hqeq' : (w₁ ++ [.sep i] ++ w₂') ++ [y] = qRest ++ [.sep i] := by
            simpa [List.append_assoc] using hqeq
          have hy := (List.cons.inj (List.append_inj_right' hqeq' rfl)).1
          exact False.elim (hnot (hy ▸ List.mem_append_right _ (List.mem_singleton_self _)))
      all_goals (first
        | (rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc)
        | (rcases h with ⟨_, _, _, _, _, _, rfl⟩; cases hsrc)
        | (rcases h with ⟨_, _, _, _, _, _, _, rfl⟩; cases hsrc))
    · -- popFind
      rcases htrm with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
      · rcases h with rfl; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨idx', i', d', top', x, hop', hxne, rfl⟩
        obtain ⟨hidx', htop'⟩ := MSQState.popFind.inj hsrc
        subst idx'; subst top'
        have hi' : i' = i := by rw [hop] at hop'; exact (StackOp.pop.inj hop').1.symm
        subst i'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨qRest, hqeq, rfl⟩
        cases w₂ using List.reverseRecOn with
        | nil =>
          simp only [List.append_nil] at hqeq
          have := (List.cons.inj (List.append_inj_right' hqeq rfl)).1
          exact False.elim (hxne this.symm)
        | append_singleton w₂' y =>
          have hqeq' : (w₁ ++ [.sep i] ++ w₂') ++ [y] = qRest ++ [x] := by
            simpa [List.append_assoc] using hqeq
          have hqRest := List.append_inj_left' hqeq' rfl
          have hy := (List.cons.inj (List.append_inj_right' hqeq' rfl)).1
          subst y; subst hqRest
          exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨idx, i, d, top, rest, x :: w₁, w₂',
            hop, hti, htr, rfl, hst, rfl, by simp [List.append_assoc],
            by simpa [List.append_assoc] using hw,
            fun hm ↦ hnot (List.mem_append_left _ hm)⟩)))⟩
      · rcases h with ⟨idx', i', d', top', hop', rfl⟩
        obtain ⟨hidx', htop'⟩ := MSQState.popFind.inj hsrc
        subst idx'; subst top'
        have hi' : i' = i := by rw [hop] at hop'; exact (StackOp.pop.inj hop').1.symm
        subst i'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨qRest, hqeq, rfl⟩
        cases w₂ using List.reverseRecOn with
        | nil =>
          simp only [List.append_nil] at hqeq hw
          have hqRest := List.append_inj_left' hqeq rfl; subst hqRest
          exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨idx, i, d, top, rest, hop, hti, htr, rfl,
            hst, rfl, by simp [hw, List.append_assoc]⟩)))⟩
        | append_singleton w₂' y =>
          have hqeq' : (w₁ ++ [.sep i] ++ w₂') ++ [y] = qRest ++ [.sep i] := by
            simpa [List.append_assoc] using hqeq
          have hy := (List.cons.inj (List.append_inj_right' hqeq' rfl)).1
          exact False.elim (hnot (hy ▸ List.mem_append_right _ (List.mem_singleton_self _)))
      · rcases h with ⟨_, _, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, _, rfl⟩; cases hsrc
    · -- popTake
      rcases htrm with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
      · rcases h with rfl; cases hsrc
      · rcases h with ⟨_, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨_, _, _, _, _, rfl⟩; cases hsrc
      · rcases h with ⟨idx', i', d', x, top', hop', rfl⟩
        obtain ⟨hidx', htop'⟩ := MSQState.popTake.inj hsrc
        subst idx'; subst top'
        have hi' : i' = i := by rw [hop] at hop'; exact (StackOp.pop.inj hop').1.symm
        subst i'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨qRest, hqeq, hq''⟩
        dsimp only at hq''
        rw [List.nil_append] at hq''; subst q''
        cases hr : rest i with
        | nil =>
          obtain ⟨front, j, hfront⟩ := sep_suf_pre_ends_in_sep rest i
          dsimp only at hqeq
          rw [hr, List.reverse_nil, List.map_nil, List.append_nil, hfront] at hqeq
          have := (List.cons.inj (List.append_inj_right' hqeq rfl)).1
          cases this
        | cons y r' =>
          have hqeq' : ([.sep i] ++ sufBlocks rest i ++ preBlocks rest i ++ r'.reverse.map .sym) ++
              [.sym y] = qRest ++ [.sym x] := by simpa [hr, List.append_assoc] using hqeq
          have hqRest := List.append_inj_left' hqeq' rfl
          have hy := MSQData.sym.inj (List.cons.inj (List.append_inj_right' hqeq' rfl)).1
          subst y; subst hqRest
          refine ⟨rfl, Or.inl ⟨Function.update top i (some x), Function.update rest i r',
            ?_, ?_, rfl, ?_⟩⟩
          · intro l hl
            by_cases hli : l = i
            · subst hli; simp at hl
            · rw [Function.update_of_ne hli] at hl ⊢; exact htr l hl
          · intro l
            by_cases hli : l = i
            · subst hli; simp [hst l, hr, joinLeft]
            · simp [hst l, Function.update_of_ne hli]
          · refine ⟨preBlocks rest i ++ r'.reverse.map .sym, [.sep i] ++ sufBlocks rest i, ?_,
              by simp [List.append_assoc]⟩
            rw [canonQueue_split, preBlocks_update, sufBlocks_update, Function.update_self]
            simp [List.append_assoc]
      · rcases h with ⟨idx', i', j, d', top', hop', rfl⟩
        obtain ⟨hidx', htop'⟩ := MSQState.popTake.inj hsrc
        subst idx'; subst top'
        have hi' : i' = i := by rw [hop] at hop'; exact (StackOp.pop.inj hop').1.symm
        subst i'
        rcases hact with rfl; rcases hdst with rfl
        rcases hsq with ⟨qRest, hqeq, rfl⟩
        cases hr : rest i with
        | nil =>
          simp only [hr, List.reverse_nil, List.map_nil, List.append_nil] at hqeq
          refine ⟨rfl, Or.inl ⟨Function.update top i none, rest, ?_, ?_, rfl, ?_⟩⟩
          · intro l hl
            by_cases hli : l = i
            · subst hli; exact hr
            · rw [Function.update_of_ne hli] at hl; exact htr l hl
          · intro l
            by_cases hli : l = i
            · subst hli; simp [hst l, hr, joinLeft]
            · simp [hst l, Function.update_of_ne hli]
          · apply isCyclicRot_of_append_singleton
            change IsCyclicRot (canonQueue rest) (qRest ++ [.sep j])
            rw [← hqeq]
            refine ⟨preBlocks rest i, [.sep i] ++ sufBlocks rest i, ?_, by simp⟩
            rw [canonQueue_split rest i, hr]; simp [List.append_assoc]
        | cons y r' =>
          have hqeq' : ([.sep i] ++ sufBlocks rest i ++ preBlocks rest i ++ r'.reverse.map .sym) ++
              [.sym y] = qRest ++ [.sep j] := by simpa [hr, List.append_assoc] using hqeq
          have := (List.cons.inj (List.append_inj_right' hqeq' rfl)).1
          cases this
  · -- htrans_conv
    rintro ⟨s, st⟩ ⟨s', q'⟩ ht
    rcases ht with ⟨hp, hp'⟩ |
      ⟨idx, i, d, oldTop, top, rest, w₁, w₂, hop, hti, htr, rfl, hst, rfl, rfl, hw, hnot⟩ |
      ⟨idx, i, d, top, rest, w₁, w₂, hop, hti, htr, rfl, hst, rfl, rfl, hw, hnot⟩ |
      ⟨idx, i, d, top, rest, hop, hti, htr, rfl, hst, rfl, rfl⟩
    · -- init'
      cases hp; cases hp'
      exact ⟨(.main M.init (fun _ ↦ none), initQueue),
        .single _ ⟨⟨.init', .tau, .empty, initQueue, .main M.init (fun _ ↦ none)⟩,
          Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inl rfl)))))))))), rfl, rfl, rfl, ⟨rfl, rfl⟩⟩,
        ⟨fun _ ↦ none, fun _ ↦ [], fun _ _ ↦ rfl, fun _ ↦ rfl, rfl,
          by rw [hinitQueue]; exact isCyclicRot_refl _⟩⟩
    · -- pushWait
      refine ⟨(.main (getTr idx).dst (Function.update top i (some d)),
          [.sym oldTop, .sep i] ++ sufBlocks rest i ++ preBlocks rest i ++
            (rest i).reverse.map .sym),
        ?_, ⟨Function.update top i (some d), Function.update rest i (oldTop :: rest i), ?_, ?_,
          rfl, hpush_rot_sync i oldTop rest⟩⟩
      · induction w₂ using List.reverseRecOn generalizing w₁ with
        | nil =>
          simp only [List.append_nil, List.nil_append] at hw ⊢
          refine .single _ ⟨⟨.pushWait idx (Function.update top i (some d)) oldTop, .tau,
              .elem (.sep i), [.sym oldTop, .sep i],
              .main (getTr idx).dst (Function.update top i (some d))⟩,
            Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              ⟨idx, i, d, oldTop, Function.update top i (some d), hop, rfl⟩)))),
            rfl, rfl, rfl, ⟨w₁, rfl, by simp [hw, List.append_assoc]⟩⟩
        | append_singleton w₂' x ih =>
          have hxne : x ≠ .sep i := fun h ↦
            hnot (h ▸ List.mem_append_right _ (List.mem_singleton_self _))
          have hst1 : Q.toProcessGraph.lts.Tr
              (.pushWait idx (Function.update top i (some d)) oldTop,
                w₁ ++ [.sep i] ++ (w₂' ++ [x])) .tau
              (.pushWait idx (Function.update top i (some d)) oldTop,
                (x :: w₁) ++ [.sep i] ++ w₂') := by
            refine ⟨⟨.pushWait idx (Function.update top i (some d)) oldTop, .tau,
                .elem x, [x], .pushWait idx (Function.update top i (some d)) oldTop⟩,
              Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                ⟨idx, i, d, oldTop, Function.update top i (some d), x, hop, hxne, rfl⟩))))),
              rfl, rfl, rfl, ⟨w₁ ++ [.sep i] ++ w₂', by simp [List.append_assoc],
                by simp [List.append_assoc]⟩⟩
          exact (ih (x :: w₁) (by simpa [List.append_assoc] using hw)
            (fun hm ↦ hnot (List.mem_append_left _ hm))).head _ hst1
      · intro j hj
        by_cases hji : j = i
        · subst hji; simp at hj
        · rw [Function.update_of_ne hji] at hj ⊢; exact htr j hj
      · intro j
        by_cases hji : j = i
        · subst hji; simp [hst j, joinLeft]
        · simp [hst j, Function.update_of_ne hji]
    · -- popFind
      have hreach : Q.toProcessGraph.lts.TauSteps (.popFind idx top, w₁ ++ [.sep i] ++ w₂)
          (.popTake idx top,
            [.sep i] ++ sufBlocks rest i ++ preBlocks rest i ++ (rest i).reverse.map .sym) := by
        induction w₂ using List.reverseRecOn generalizing w₁ with
        | nil =>
          simp only [List.append_nil, List.nil_append] at hw ⊢
          refine .single _ ⟨⟨.popFind idx top, .tau, .elem (.sep i), [.sep i], .popTake idx top⟩,
            Or.inl (Or.inl (Or.inr ⟨idx, i, d, top, hop, rfl⟩)), rfl, rfl, rfl,
            ⟨w₁, rfl, by simp [hw, List.append_assoc]⟩⟩
        | append_singleton w₂' x ih =>
          have hxne : x ≠ .sep i := fun h ↦
            hnot (h ▸ List.mem_append_right _ (List.mem_singleton_self _))
          have hst1 : Q.toProcessGraph.lts.Tr (.popFind idx top, w₁ ++ [.sep i] ++ (w₂' ++ [x]))
              .tau (.popFind idx top, (x :: w₁) ++ [.sep i] ++ w₂') := by
            refine ⟨⟨.popFind idx top, .tau, .elem x, [x], .popFind idx top⟩,
              Or.inl (Or.inl (Or.inl (Or.inr ⟨idx, i, d, top, x, hop, hxne, rfl⟩))), rfl, rfl, rfl,
              ⟨w₁ ++ [.sep i] ++ w₂', by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
          exact (ih (x :: w₁) (by simpa [List.append_assoc] using hw)
            (fun hm ↦ hnot (List.mem_append_left _ hm))).head _ hst1
      obtain ⟨p', hτ, hsy⟩ := hpopTake_conv idx i d top rest hop htr
      have hst_eq : st = Function.update (fun l ↦ joinLeft (top l) (rest l)) i (rest i) :=
        funext hst
      exact ⟨p', hreach.trans Q.toProcessGraph.lts hτ, hst_eq ▸ hsy⟩
    · -- popTake
      obtain ⟨p', hτ, hsy⟩ := hpopTake_conv idx i d top rest hop htr
      have hst_eq : st = Function.update (fun l ↦ joinLeft (top l) (rest l)) i (rest i) :=
        funext hst
      exact ⟨p', hτ, hst_eq ▸ hsy⟩

/-- Every reactive `k`-stack machine generates an executable process. -/
theorem isExecutable : IsExecutable M.toProcessGraph := by
  rw [isExecutable_iff_isQueueAutomatonProcess]
  obtain ⟨Q, hMQ⟩ := M.exists_queueAutomaton_branchingBisim
  obtain ⟨Q₀, hQQ₀⟩ := Q.exists_typeZero_strongBisim
  exact ⟨Q₀, hMQ.trans hQQ₀.toBranching⟩

end ReactiveMultiStack

end Papers.arxiv_2502_08345
