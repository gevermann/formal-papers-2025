module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Padraig Corcoran, Rhyd Lewis, "An Analysis
   of the Correctness and Computational Complexity of Path Planning in Payment Channel
   Networks", arXiv:2501.11419, https://arxiv.org/abs/2501.11419. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Dijkstra.Cost
public import CslibFrontier.Algorithms.Lean.Dijkstra.Memory
public import CslibFrontier.Algorithms.Lean.Dijkstra.Native.Fibonacci.Memory
public import Papers.arxiv_2501_11419.DijkstraCorrectness
import CslibFrontier.Algorithms.WordRAM.Dijkstra.ListEncode
import CslibFrontier.DataStructure.StateTransition.TotalCost
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computational Complexity of Algorithms 1' and 1 (Lemma 6 and Theorem 8)

Formalizes the unidirectional computational complexity results of Sections 4–5 of `arXiv:2501.11419`
using `CslibFrontier`'s verified Dijkstra `StateTransitionSpec`, `CostHoare`, `Asymptotics.IsBigO`,
and framed word-RAM `FibonacciHeap`:

- Adjacency-list time-dependent networks (`TDNListInstance`) and Lightning Networks
  (`LNListInstance`), with automatic finite fee bound `LNListInstance.maxFeasibleFee`.
- Operational `StateTransitionSpec.Client` implementations of **Algorithm 1'** (`alg1PrimeClient`)
  and **Algorithm 1** (`alg1Client`), with exact client identity `alg1Client_eq_alg1PrimeClient`.
- Shared potential-function verification machinery (`TDNRuns`, `GoodTDN`, `tdnScan_runs`,
  `spec_runClient_bind`, `spec_runClient_setDist`) also reused by `BidirectionalComplexity.lean`.
- **Lemma 6** (`thm:unidirectional_complexity`, `main.tex:249-256`): `alg1Prime_complexity_bigO`
  and concrete linked Fibonacci-heap memory bound `alg1Prime_fibonacci_memory_complexity`.
- **Theorem 8** (`main.tex:265-270`): `alg1_complexity_bigO` and
  `alg1_fibonacci_memory_complexity`.
-/

public section

namespace Papers.arxiv_2501_11419

open TauCeti
open Cslib.DataStructure Cslib.DataStructure.PriorityQueue Cslib.DataStructure.Memory
open Cslib.WordRAM
open Cslib.Algorithms.Dijkstra (ListInstance)
open Cslib.Algorithms.Lean.Dijkstra
  (spec queue getDist setDist degree edge OpKind kind rateBound maxCount charge budget
    budget_mono)
open Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci (framed opCharge)

/-! ## Adjacency-list TDN and LN instances -/

/-- An adjacency-list time-dependent network (TDN) on `Fin n` with transpose-graph adjacency lists
`adj`, time-dependent extended travel-time function `travelTime` (`none` = `∞`, `some d` = finite
delay `d`), start vertex `start` (`t`), target vertex `goal` (`s`), and departure time `depart`
(`a`). -/
@[ext]
structure TDNListInstance where
  /-- Number of vertices `|V|`. -/
  n : ℕ
  /-- Outgoing adjacency lists of the transpose graph `G^T`. -/
  adj : Fin n → List (Fin n × ℕ)
  /-- Time-dependent arc travel time (`none` represents `∞`). -/
  travelTime : Fin n → Fin n → ℕ → Option ℕ
  /-- Search origin `t` in `G^T`. -/
  start : Fin n
  /-- Search destination `s` in `G^T`. -/
  goal : Fin n
  /-- Initial departure time / payment amount `a`. -/
  depart : ℕ

namespace TDNListInstance

/-- Total number of directed arcs `|E| = ∑ u, (adj u).length`. -/
@[expose] def m (T : TDNListInstance) : ℕ :=
  ∑ u : Fin T.n, (T.adj u).length

/-- Underlying `Cslib.Algorithms.Dijkstra.ListInstance` carrying `n`, `adj`, and `start`. -/
abbrev toListInstance (T : TDNListInstance) : ListInstance where
  n := T.n
  adj := T.adj
  source := T.start

/-- Underlying mathematical `TimeDependentNetwork (Fin T.n) ℕ` from `Defs.lean`. -/
abbrev toTDN (T : TDNListInstance) : TimeDependentNetwork (Fin T.n) ℕ where
  graph := ⟨fun u v => ∃ c, (v, c) ∈ T.adj u⟩
  travelTime u v x := (T.travelTime u v x).elim ⊤ (↑)

/-- Initial state of `spec T.n K V` for `T`: empty priority queue, empty distance table, and
adjacency lists `T.adj`. -/
abbrev init {K V : ℕ} (T : TDNListInstance) : (spec T.n K V).State :=
  Cslib.Algorithms.Lean.Dijkstra.init T.toListInstance

/-- Explicit triple form of `TDNListInstance.init`. -/
theorem init_eq_tuple {K V : ℕ} (T : TDNListInstance) :
    T.init (K := K) (V := V) = (IndexedMinPQ.empty T.n, Dictionary.empty T.n, T.adj) := rfl

/-- `TDNListInstance.init` coincides with `Cslib.Algorithms.Lean.Dijkstra.init`. -/
theorem init_eq_dijkstra {K V : ℕ} (T : TDNListInstance) :
    T.init (K := K) (V := V) = Cslib.Algorithms.Lean.Dijkstra.init T.toListInstance := rfl

/-- Postcondition stating that the distance table of state `s` records the exact optimal TDN cost
from `T.start` to `T.goal` (or `none` iff no finite-time walk exists), while preserving `T.adj`. -/
abbrev HasGoalDist {K V : ℕ} (T : TDNListInstance) (s : (spec T.n K V).State) : Prop :=
  s.2.2 = T.adj ∧
    ((s.2.1 T.goal = none ∧
        ∀ q : ArrowWalk T.toTDN.graph.AdjHom T.start T.goal,
          tdnArrivalTime T.toTDN q (T.depart : WithTop ℕ) = ⊤) ∨
      (∃ d : ℕ, s.2.1 T.goal = some d ∧
        ∃ q : ArrowWalk T.toTDN.graph.AdjHom T.start T.goal,
          tdnArrivalTime T.toTDN q (T.depart : WithTop ℕ) = ((T.depart + d : ℕ) : WithTop ℕ) ∧
          IsMinTimeTDNPath T.toTDN T.start T.goal T.depart q))

end TDNListInstance

/-- An adjacency-list Lightning Network transpose instance on `Fin n` with integer-valued fee map
`fee` and arc balances `balance`. -/
@[ext]
structure LNListInstance where
  /-- Number of vertices `|V|`. -/
  n : ℕ
  /-- Outgoing adjacency lists of the transpose graph `G^T`. -/
  adj : Fin n → List (Fin n × ℕ)
  /-- Transpose fee map `f'((u, v), x)` for `x : ℕ`. -/
  fee : Fin n → Fin n → ℕ → ℕ
  /-- Transpose arc balance map `b'(u, v)`. -/
  balance : Fin n → Fin n → ℕ
  /-- Search origin `t` in `G^T`. -/
  start : Fin n
  /-- Search destination `s` in `G^T`. -/
  goal : Fin n
  /-- Payment amount `a`. -/
  depart : ℕ

namespace LNListInstance

/-- Total number of directed arcs `|E| = ∑ u, (adj u).length`. -/
@[expose] def m (L : LNListInstance) : ℕ :=
  ∑ u : Fin L.n, (L.adj u).length

/-- Sum expression for the arc count `L.m`. -/
theorem m_eq_sum (L : LNListInstance) : L.m = ∑ u : Fin L.n, (L.adj u).length := rfl

/-- Underlying `TDNListInstance` with balance-barrier travel time `f^∞`. -/
abbrev toBarrierTDN (L : LNListInstance) : TDNListInstance where
  n := L.n
  adj := L.adj
  travelTime u v x := if x ≤ L.balance u v then some (L.fee u v x) else none
  start := L.start
  goal := L.goal
  depart := L.depart

/-- Maximum finite fee evaluated on any feasible arc-amount pair `(u, v, x)` with `x ≤ b'(u, v)`.
Automatically finite because every channel balance `b'(u, v)` is finite. -/
def maxFeasibleFee (L : LNListInstance) : ℕ :=
  (Finset.univ : Finset (Fin L.n)).sup fun u =>
    ((L.adj u).map fun e => (Finset.Iic (L.balance u e.1)).sup fun x => L.fee u e.1 x).foldr max 0

/-- Every feasible arc-amount evaluation `L.fee u v x` (`x ≤ L.balance u v`) is bounded by
`L.maxFeasibleFee`. -/
theorem le_maxFeasibleFee (L : LNListInstance) {u v : Fin L.n} {c x : ℕ}
    (hmem : (v, c) ∈ L.adj u) (hbal : x ≤ L.balance u v) :
    L.fee u v x ≤ L.maxFeasibleFee := by
  have h1 : L.fee u v x ≤ (Finset.Iic (L.balance u v)).sup (fun y => L.fee u v y) :=
    Finset.le_sup (f := fun y => L.fee u v y) (Finset.mem_Iic.mpr hbal)
  have hlist : ∀ (l : List ℕ) (a : ℕ), a ∈ l → a ≤ l.foldr max 0 := by
    intro l a ha
    induction l with
    | nil => cases ha
    | cons b bs ih =>
      rcases List.mem_cons.mp ha with rfl | hmem'
      · exact le_max_left _ _
      · exact (ih hmem').trans (le_max_right _ _)
  have h2 : (Finset.Iic (L.balance u v)).sup (fun y => L.fee u v y) ≤
      ((L.adj u).map fun e =>
        (Finset.Iic (L.balance u e.1)).sup fun y => L.fee u e.1 y).foldr max 0 :=
    hlist _ _ (List.mem_map.mpr ⟨(v, c), hmem, rfl⟩)
  exact (h1.trans h2).trans (Finset.le_sup (f := fun w : Fin L.n =>
    ((L.adj w).map fun e =>
      (Finset.Iic (L.balance w e.1)).sup fun y => L.fee w e.1 y).foldr max 0) (Finset.mem_univ u))

/-- Consistency of `L.fee` implies extended consistency of `L.toBarrierTDN`. -/
theorem toBarrierTDN_isConsistent (L : LNListInstance)
    (hcons : IsConsistentFee L.toBarrierTDN.toTDN.graph L.fee) :
    IsConsistentExtFee L.toBarrierTDN.toTDN.graph L.toBarrierTDN.toTDN.travelTime := by
  have heq : L.toBarrierTDN.toTDN.travelTime = withBarrier L.balance L.fee := by
    funext u v x
    by_cases h : x ≤ L.balance u v
    · simp [h]
    · simp [h]
  rw [heq]
  exact withBarrier_isConsistent hcons

/-- Every finite travel time in `L.toBarrierTDN` is bounded by `L.maxFeasibleFee`. -/
theorem toBarrierTDN_travelTime_le (L : LNListInstance) {u v : Fin L.n} {b x c : ℕ}
    (hmem : (v, b) ∈ L.adj u) (ht : L.toBarrierTDN.travelTime u v x = some c) :
    c ≤ L.maxFeasibleFee := by
  dsimp only [toBarrierTDN] at ht
  split_ifs at ht with hbal
  · cases ht; exact L.le_maxFeasibleFee hmem hbal

end LNListInstance

/-! ## Operational `StateTransitionSpec` Clients: Algorithms 1' and 1 -/

section UnidirectionalClients

variable {n K V : ℕ}

/-- Relax the `i`-th outgoing arc from `u` at tentative cost `du` in **Algorithm 1'**
(Definition 2, `main.tex:238-240`). -/
@[expose] def tdnRelaxEdge (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (u : Fin n) (du i : ℕ) : (spec n K V).Client Unit := do
  let (v, _) ← edge u i
  match travelTime u v (depart + du) with
  | none => pure ()
  | some c =>
    match ← getDist v with
    | none =>
      setDist v (du + c)
      queue (.insert v (du + c))
    | some dv =>
      if du + c < dv then
        setDist v (du + c)
        queue (.decreaseKey v (du + c))

/-- Relax all outgoing arcs of `u` in **Algorithm 1'**. -/
@[expose] def tdnScan (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (u : Fin n) (du : ℕ) : (spec n K V).Client Unit := do
  let d ← degree u
  (List.range d).forM (tdnRelaxEdge travelTime depart u du)

/-- Main priority-queue loop of **Algorithm 1'** with early termination when `u = goal`. -/
@[expose] def tdnLoop (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ) (goal : Fin n) :
    ℕ → (spec n K V).Client Unit
  | 0 => pure ()
  | k + 1 => do
    match ← queue .extractMin with
    | none => pure ()
    | some (u, du) =>
      if u = goal then pure ()
      else
        tdnScan travelTime depart u du
        tdnLoop travelTime depart goal k

/-- **Algorithm 1'** (Definition 2, `main.tex:238-240`) as a verified client of
`Cslib.Algorithms.Lean.Dijkstra.spec`. -/
@[expose] def alg1PrimeClient (T : TDNListInstance) : (spec T.n K V).Client Unit := do
  setDist T.start 0
  queue (.insert T.start 0)
  tdnLoop T.travelTime T.depart T.goal T.n

/-- Relax the `i`-th outgoing arc from `u` at tentative cost `du` in **Algorithm 1**
(`alg:dijkstra_alg`, `main.tex:168-189`), performing the `O(1)` balance check
`depart + du ≤ balance u v` explicitly. -/
@[expose] def lnRelaxEdge (fee : Fin n → Fin n → ℕ → ℕ) (balance : Fin n → Fin n → ℕ) (depart : ℕ)
    (u : Fin n) (du i : ℕ) : (spec n K V).Client Unit := do
  let (v, _) ← edge u i
  if depart + du ≤ balance u v then
    let c := fee u v (depart + du)
    match ← getDist v with
    | none =>
      setDist v (du + c)
      queue (.insert v (du + c))
    | some dv =>
      if du + c < dv then
        setDist v (du + c)
        queue (.decreaseKey v (du + c))
  else
    pure ()

/-- Relax all outgoing arcs of `u` in **Algorithm 1**. -/
@[expose] def lnScan (fee : Fin n → Fin n → ℕ → ℕ) (balance : Fin n → Fin n → ℕ) (depart : ℕ)
    (u : Fin n) (du : ℕ) : (spec n K V).Client Unit := do
  let d ← degree u
  (List.range d).forM (lnRelaxEdge fee balance depart u du)

/-- Main priority-queue loop of **Algorithm 1**. -/
@[expose] def lnLoop (fee : Fin n → Fin n → ℕ → ℕ) (balance : Fin n → Fin n → ℕ) (depart : ℕ)
    (goal : Fin n) : ℕ → (spec n K V).Client Unit
  | 0 => pure ()
  | k + 1 => do
    match ← queue .extractMin with
    | none => pure ()
    | some (u, du) =>
      if u = goal then pure ()
      else
        lnScan fee balance depart u du
        lnLoop fee balance depart goal k

/-- **Algorithm 1** (`alg:dijkstra_alg`, `main.tex:168-189`) as a verified client of
`Cslib.Algorithms.Lean.Dijkstra.spec`. -/
@[expose] def alg1Client (L : LNListInstance) : (spec L.n K V).Client Unit := do
  setDist L.start 0
  queue (.insert L.start 0)
  lnLoop L.fee L.balance L.depart L.goal L.n

/-- Exact operational identity between `lnScan` and `tdnScan` on `L.toBarrierTDN`. -/
theorem lnScan_eq_tdnScan (L : LNListInstance) :
    lnScan (K := K) (V := V) L.fee L.balance L.depart =
      tdnScan (K := K) (V := V) L.toBarrierTDN.travelTime L.depart := by
  have hrelax : lnRelaxEdge (K := K) (V := V) L.fee L.balance L.depart =
      tdnRelaxEdge (K := K) (V := V) L.toBarrierTDN.travelTime L.depart := by
    funext u du i
    unfold lnRelaxEdge tdnRelaxEdge
    congr 1; funext ⟨v, _⟩
    by_cases h : L.depart + du ≤ L.balance u v <;> simp [h]
  funext u du
  unfold lnScan tdnScan
  rw [hrelax]

/-- Exact operational client identity between **Algorithm 1** on `L` and **Algorithm 1'** on
`L.toBarrierTDN` (`main.tex:265-270`). -/
theorem alg1Client_eq_alg1PrimeClient (L : LNListInstance) :
    alg1Client (K := K) (V := V) L = alg1PrimeClient (K := K) (V := V) L.toBarrierTDN := by
  have hloop : ∀ k, lnLoop (K := K) (V := V) L.fee L.balance L.depart L.goal k =
      tdnLoop (K := K) (V := V) L.toBarrierTDN.travelTime L.depart L.goal k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [lnLoop, tdnLoop]
      congr 1; funext res
      cases res with
      | none => rfl
      | some ud =>
        dsimp only
        split_ifs with h
        · rfl
        · rw [lnScan_eq_tdnScan, ih]
  unfold alg1Client alg1PrimeClient
  simp only [hloop]

end UnidirectionalClients

/-! ## Shared potential-function complexity and TDN invariant core -/

section ComplexityCore

variable {n K V : ℕ} (rate : OpKind → ℕ) {pU pQ : ℕ}

/-- Weighted sum of operation rates across a history of `spec n K V`. -/
@[expose] def opWeight (hist : List (spec n K V).Op) : ℕ :=
  (hist.map fun o => rate (kind o)).sum

/-- Number of unreached vertices (`dm v = none`) in a distance map. -/
@[expose] def unreachedCount (dm : Dictionary.State n) : ℕ :=
  (Finset.univ.filter fun v => dm v = none).card

/-- Every vertex is unreached in `Dictionary.empty n`. -/
theorem unreachedCount_empty (n : ℕ) : unreachedCount (Dictionary.empty n) = n := by
  simp [unreachedCount, Dictionary.empty]

/-- Amortized potential `pU * (# unreached) + pQ * (# queued)` on states of `spec n K V`. -/
@[expose] def tdnPot (pU pQ : ℕ) (s : (spec n K V).State) : ℕ :=
  pU * unreachedCount s.2.1 + pQ * (IndexedMinPQ.dom s.1).card

/-- Component evaluation of `tdnPot` on any state of `spec n K V`. -/
theorem tdnPot_eq (pU pQ : ℕ) (s : (spec n K V).State) :
    tdnPot (K := K) (V := V) pU pQ s =
      pU * unreachedCount s.2.1 + pQ * (IndexedMinPQ.dom s.1).card := rfl

/-- Amortized execution judgment: client `p` from `s` is admissible, reaches `s'`, and has
weighted rate at most `b` relative to `tdnPot pU pQ`. -/
abbrev TDNRuns (pU pQ : ℕ) (s : (spec n K V).State) (p : (spec n K V).Client Unit)
    (s' : (spec n K V).State) (b : ℕ) : Prop :=
  (spec n K V).ValidHistory s ((spec n K V).clientHistory s p) ∧
    (spec n K V).clientState s p = s' ∧
    opWeight rate ((spec n K V).clientHistory s p) + tdnPot pU pQ s' ≤ b + tdnPot pU pQ s

/-- Per-edge amortized rate for Algorithm 1' and Algorithm 1. -/
@[expose] def tdnEdgeRate (pU pQ : ℕ) : ℕ :=
  rate .graph + 2 * rate .distance + rate .decreaseKey + (rate .insert + pQ - pU)

/-- Expansion of `tdnEdgeRate` into individual operation rates. -/
theorem tdnEdgeRate_eq (pU pQ : ℕ) :
    tdnEdgeRate rate pU pQ =
      rate .graph + 2 * rate .distance + rate .decreaseKey + (rate .insert + pQ - pU) := rfl

/-- Additivity of `opWeight` over list append. -/
theorem opWeight_append (xs ys : List (spec n K V).Op) :
    opWeight rate (xs ++ ys) = opWeight rate xs + opWeight rate ys := by
  simp only [opWeight, List.map_append, List.sum_append]

/-- Cons law for `opWeight`. -/
theorem opWeight_cons (o : (spec n K V).Op) (xs : List (spec n K V).Op) :
    opWeight rate (o :: xs) = rate (kind o) + opWeight rate xs := by
  simp only [opWeight, List.map_cons, List.sum_cons]

/-- Empty history has zero `opWeight`. -/
theorem opWeight_nil : opWeight rate ([] : List (spec n K V).Op) = 0 := by rfl

/-- Bind expansion for `runClient` on `spec n K V`. -/
theorem spec_runClient_bind {α β : Type} (s : (spec n K V).State) (p : (spec n K V).Client α)
    (k : α → (spec n K V).Client β) :
    (spec n K V).runClient s (p >>= k) =
      ((spec n K V).clientResult ((spec n K V).clientState s p) (k ((spec n K V).clientResult s p)),
        (spec n K V).clientState ((spec n K V).clientState s p) (k ((spec n K V).clientResult s p)),
        (spec n K V).clientHistory s p ++
          (spec n K V).clientHistory ((spec n K V).clientState s p)
            (k ((spec n K V).clientResult s p))) :=
  StateTransitionSpec.runClient_bind p k s

/-- `runClient` equation for `queue (.insert v d) >>= k`. -/
theorem spec_runClient_insert_bind {α : Type} (s : (spec n K V).State) (v : Fin n) (d : ℕ)
    (k : Unit → (spec n K V).Client α) :
    (spec n K V).runClient s ((queue (.insert v d) : (spec n K V).Client Unit) >>= k) =
      let (r, s', os) := (spec n K V).runClient (Function.update s.1 v (some d), s.2) (k ())
      (r, s', .inl (.insert v d) :: os) := by rfl

private theorem spec_runClient_insert (s : (spec n K V).State) (v : Fin n) (d : ℕ) :
    (spec n K V).runClient (α := Unit) s (queue (.insert v d)) =
      ((), (Function.update s.1 v (some d), s.2), [.inl (.insert v d)]) := rfl

private theorem spec_runClient_decreaseKey (s : (spec n K V).State) (v : Fin n) (d : ℕ) :
    (spec n K V).runClient (α := Unit) s (queue (.decreaseKey v d)) =
      ((), (Function.update s.1 v (some d), s.2), [.inl (.decreaseKey v d)]) := rfl

private theorem spec_runClient_getDist_bind {α : Type} (s : (spec n K V).State) (v : Fin n)
    (k : Option ℕ → (spec n K V).Client α) :
    (spec n K V).runClient s (getDist v >>= k) =
      let (r, s', os) := (spec n K V).runClient s (k (s.2.1 v))
      (r, s', .inr (.inl (.query v)) :: os) := rfl

/-- `runClient` equation for `setDist v d >>= k`. -/
theorem spec_runClient_setDist_bind {α : Type} (s : (spec n K V).State) (v : Fin n) (d : ℕ)
    (k : Unit → (spec n K V).Client α) :
    (spec n K V).runClient s (setDist v d >>= k) =
      let (r, s', os) :=
        (spec n K V).runClient (s.1, Function.update s.2.1 v (some d), s.2.2) (k ())
      (r, s', .inr (.inl (.insert v d)) :: os) := by rfl

/-- `runClient` equation for standalone `setDist v d`. -/
theorem spec_runClient_setDist (s : (spec n K V).State) (v : Fin n) (d : ℕ) :
    (spec n K V).runClient (α := Unit) s (setDist v d) =
      ((), (s.1, Function.update s.2.1 v (some d), s.2.2), [.inr (.inl (.insert v d))]) := by rfl

/-- `runClient` equation for `edge u i >>= k`. -/
theorem spec_runClient_edge_bind {α : Type} (s : (spec n K V).State) (u : Fin n) (i : ℕ)
    (k : Fin n × ℕ → (spec n K V).Client α) :
    (spec n K V).runClient s (edge u i >>= k) =
      let (r, s', os) := (spec n K V).runClient s (k (AdjacencyList.step s.2.2 (.edge u i)).2)
      (r, s', .inr (.inr (.edge u i)) :: os) := by rfl

/-- `runClient` equation for `degree u >>= k`. -/
theorem spec_runClient_degree_bind {α : Type} (s : (spec n K V).State) (u : Fin n)
    (k : ℕ → (spec n K V).Client α) :
    (spec n K V).runClient s (degree u >>= k) =
      let (r, s', os) := (spec n K V).runClient s (k (s.2.2 u).length)
      (r, s', .inr (.inr (.degree u)) :: os) := by rfl

/-- Sequential composition for `TDNRuns`. -/
theorem TDNRuns.bind {s s₁ s₂ : (spec n K V).State} {p q : (spec n K V).Client Unit}
    {b₁ b₂ : ℕ} (h₁ : TDNRuns rate pU pQ s p s₁ b₁) (h₂ : TDNRuns rate pU pQ s₁ q s₂ b₂) :
    TDNRuns rate pU pQ s (p >>= fun _ => q) s₂ (b₁ + b₂) := by
  obtain ⟨hv₁, rfl, hw₁⟩ := h₁
  obtain ⟨hv₂, rfl, hw₂⟩ := h₂
  refine ⟨?_, ?_, ?_⟩
  · simp only [StateTransitionSpec.clientHistory, spec_runClient_bind,
      StateTransitionSpec.validHistory_append, StateTransitionSpec.run_runClient]
    exact ⟨hv₁, hv₂⟩
  · simp only [StateTransitionSpec.clientState, spec_runClient_bind]
  · rw [StateTransitionSpec.clientHistory, spec_runClient_bind, opWeight_append]; omega

/-- Trivial `TDNRuns` judgment for `pure ()`. -/
theorem TDNRuns.pure (s : (spec n K V).State) : TDNRuns rate pU pQ s (pure ()) s 0 :=
  ⟨trivial, rfl, le_rfl⟩

/-- Monotonicity of `TDNRuns` in the rate bound. -/
theorem TDNRuns.mono {s s' : (spec n K V).State} {p : (spec n K V).Client Unit} {b b' : ℕ}
    (h : TDNRuns rate pU pQ s p s' b) (hb : b ≤ b') : TDNRuns rate pU pQ s p s' b' :=
  ⟨h.1, h.2.1, by have := h.2.2; omega⟩

/-- Construct `TDNRuns` from an explicit `runClient` evaluation. -/
theorem TDNRuns.of_runClient {s s' : (spec n K V).State} {p : (spec n K V).Client Unit}
    {hist : List (spec n K V).Op} {b : ℕ} (h : (spec n K V).runClient s p = ((), s', hist))
    (hv : (spec n K V).ValidHistory s hist)
    (hw : opWeight rate hist + tdnPot pU pQ s' ≤ b + tdnPot pU pQ s) :
    TDNRuns rate pU pQ s p s' b :=
  ⟨by rwa [StateTransitionSpec.clientHistory, h],
    by rw [StateTransitionSpec.clientState, h],
    by rwa [StateTransitionSpec.clientHistory, h]⟩

/-- Lift one primitive operation followed by a continuation into `TDNRuns`. -/
theorem TDNRuns.lift_bind {s s' : (spec n K V).State} (o : (spec n K V).Op)
    {k : (spec n K V).Result o → (spec n K V).Client Unit} {b B : ℕ} (hv : (spec n K V).valid s o)
    (h : TDNRuns rate pU pQ ((spec n K V).stepFn s o).1 (k ((spec n K V).stepFn s o).2) s' b)
    (hB : rate (kind o) + tdnPot pU pQ ((spec n K V).stepFn s o).1 + b ≤ B + tdnPot pU pQ s) :
    TDNRuns rate pU pQ s (PFunctor.FreeM.lift o >>= k) s' B := by
  obtain ⟨hv', hs', hw'⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient_lift_bind',
      StateTransitionSpec.validHistory_cons]
    exact ⟨hv, hv'⟩
  · simpa only [StateTransitionSpec.clientState, StateTransitionSpec.runClient_lift_bind'] using hs'
  · simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient_lift_bind'] at hw' ⊢
    rw [opWeight_cons]
    omega

/-- Lift a read-only primitive operation followed by a continuation into `TDNRuns`. -/
theorem TDNRuns.lift_bind_of_eq {s s' : (spec n K V).State} (o : (spec n K V).Op)
    {k : (spec n K V).Result o → (spec n K V).Client Unit} {b : ℕ} (hv : (spec n K V).valid s o)
    (hs : ((spec n K V).stepFn s o).1 = s)
    (h : TDNRuns rate pU pQ ((spec n K V).stepFn s o).1 (k ((spec n K V).stepFn s o).2) s' b) :
    TDNRuns rate pU pQ s (PFunctor.FreeM.lift o >>= k) s' (rate (kind o) + b) :=
  TDNRuns.lift_bind rate o hv h (by rw [hs]; omega)

private def relaxOpt (x : ℕ) : Option ℕ → Option ℕ
  | none => some x
  | some d => some (min x d)

/-- Priority queue synchronized with settled set `S` and distance map `dm`. -/
@[expose] def syncQ (S : Finset (Fin n)) (dm : Dictionary.State n) : IndexedMinPQ.State n :=
  fun v => if v ∈ S then none else dm v

/-- Pointwise characterization of `syncQ S dm` on settled and unsettled vertices. -/
theorem syncQ_apply (S : Finset (Fin n)) (dm : Dictionary.State n) (v : Fin n) :
    syncQ S dm v = if v ∈ S then none else dm v := rfl

/-- Reaching an unreached vertex decreases `unreachedCount` by `1`. -/
theorem unreachedCount_update_of_none {dm : Dictionary.State n} {v : Fin n} (hv : dm v = none)
    (x : ℕ) : unreachedCount (Function.update dm v (some x)) + 1 = unreachedCount dm := by
  have hsub : (Finset.univ.filter fun w => Function.update dm v (some x) w = none) =
      (Finset.univ.filter fun w => dm w = none).erase v := by
    ext w
    rcases eq_or_ne w v with rfl | hw <;> simp [*]
  rw [unreachedCount, hsub, unreachedCount]
  exact Finset.card_erase_add_one (by simpa using hv)

/-- Updating an already-reached vertex preserves `unreachedCount`. -/
theorem unreachedCount_update_of_some {dm : Dictionary.State n} {v : Fin n} {d : ℕ}
    (hv : dm v = some d) (x : ℕ) :
    unreachedCount (Function.update dm v (some x)) = unreachedCount dm := by
  unfold unreachedCount
  congr 1
  ext w
  rcases eq_or_ne w v with rfl | hw <;> simp [*]

/-- Setting any vertex's distance never increases `unreachedCount`. -/
theorem unreachedCount_update_le (dm : Dictionary.State n) (v : Fin n) (x : ℕ) :
    unreachedCount (Function.update dm v (some x)) ≤ unreachedCount dm := by
  rcases h : dm v with _ | d
  · have := unreachedCount_update_of_none h x; omega
  · rw [unreachedCount_update_of_some h x]

private theorem syncQ_update {S : Finset (Fin n)} {dm : Dictionary.State n} {v : Fin n}
    (hv : v ∉ S) (x : Option ℕ) :
    Function.update (syncQ S dm) v x = syncQ S (Function.update dm v x) := by
  funext w
  rcases eq_or_ne w v with rfl | hw <;> simp [syncQ, *]

/-- If `dm v = none`, then the domain of `dm` has strictly fewer than `n` vertices. -/
theorem dict_card_dom_lt {dm : Dictionary.State n} {v : Fin n} (hv : dm v = none) :
    (Dictionary.dom dm).card < n := by
  have := Finset.card_lt_univ_of_notMem (s := Dictionary.dom dm) (x := v)
    (by simp [Dictionary.dom, hv])
  rwa [Fintype.card_fin] at this

private def tdnRelaxOpt (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (u : Fin n) (du : ℕ) (v : Fin n) (cur : Option ℕ) : Option ℕ :=
  match travelTime u v (depart + du) with
  | none => cur
  | some c => relaxOpt (du + c) cur

/-- Functional specification of relaxing the list `es` of outgoing edges from `(u, du)`. -/
def tdnScanMap (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (u : Fin n) (du : ℕ) (es : List (Fin n × ℕ)) (dm : Dictionary.State n) :
    Dictionary.State n :=
  es.foldl (fun dm (v, _) => Function.update dm v (tdnRelaxOpt travelTime depart u du v (dm v))) dm

private theorem tdnScanMap_append_singleton (travelTime : Fin n → Fin n → ℕ → Option ℕ)
    (depart : ℕ) (u : Fin n) (du : ℕ) (es : List (Fin n × ℕ)) (v : Fin n) (b : ℕ)
    (dm : Dictionary.State n) :
    tdnScanMap travelTime depart u du (es ++ [(v, b)]) dm =
      Function.update (tdnScanMap travelTime depart u du es dm) v
        (tdnRelaxOpt travelTime depart u du v (tdnScanMap travelTime depart u du es dm v)) := by
  rw [tdnScanMap, List.foldl_append]
  rfl

private theorem tdnRelaxEdge_runs (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (S : Finset (Fin n)) (dm : Dictionary.State n) (adj : AdjacencyList.State n)
    {u v : Fin n} {du b i : ℕ} (hi : i < (adj u).length) (hvb : (adj u)[i] = (v, b))
    (hS : ∀ c, travelTime u v (depart + du) = some c → v ∈ S →
      ∃ dv, dm v = some dv ∧ dv ≤ du + c)
    (hbound : ∀ c, travelTime u v (depart + du) = some c → du + c ≤ K ∧ du + c < V) :
    TDNRuns rate pU pQ (syncQ S dm, dm, adj)
      (tdnRelaxEdge (K := K) (V := V) travelTime depart u du i)
      (syncQ S (Function.update dm v (tdnRelaxOpt travelTime depart u du v (dm v))),
        Function.update dm v (tdnRelaxOpt travelTime depart u du v (dm v)), adj)
      (tdnEdgeRate rate pU pQ) := by
  rcases ht : travelTime u v (depart + du) with _ | c
  · have hrun : (spec n K V).runClient (syncQ S dm, dm, adj)
        (tdnRelaxEdge travelTime depart u du i) =
        ((), (syncQ S dm, dm, adj), [.inr (.inr (.edge u i))]) := by
      simp only [tdnRelaxEdge, spec_runClient_edge_bind, AdjacencyList.step_edge _ _ hi, hvb, ht]
      rfl
    have hupd : Function.update dm v (tdnRelaxOpt travelTime depart u du v (dm v)) = dm := by
      simp [tdnRelaxOpt, ht]
    rw [hupd]
    refine TDNRuns.of_runClient rate hrun ?_ ?_
    · simp [StateTransitionSpec.validHistory_cons, AdjacencyList.valid, hi]
    · simp only [opWeight_cons rate, opWeight_nil rate, kind, tdnEdgeRate]
      omega
  · obtain ⟨hK, hV⟩ := hbound c ht
    rcases hdm : dm v with _ | dv
    · have hvS : v ∉ S := fun h => by obtain ⟨dv, h1, _⟩ := hS c ht h; simp [hdm] at h1
      have hrun : (spec n K V).runClient (syncQ S dm, dm, adj)
          (tdnRelaxEdge travelTime depart u du i) =
          ((), (Function.update (syncQ S dm) v (some (du + c)),
            Function.update dm v (some (du + c)), adj),
            [.inr (.inr (.edge u i)), .inr (.inl (.query v)),
              .inr (.inl (.insert v (du + c))), .inl (.insert v (du + c))]) := by
        simp only [tdnRelaxEdge, spec_runClient_edge_bind, AdjacencyList.step_edge _ _ hi, hvb, ht,
          spec_runClient_getDist_bind, hdm, spec_runClient_setDist_bind, spec_runClient_insert]
      have hq : (IndexedMinPQ.dom (syncQ S (Function.update dm v (some (du + c))))).card =
          (IndexedMinPQ.dom (syncQ S dm)).card + 1 := by
        rw [← syncQ_update hvS, IndexedMinPQ.dom_insert, Finset.card_insert_of_notMem]
        simp [syncQ, hvS, hdm]
      rw [syncQ_update hvS] at hrun
      simp only [tdnRelaxOpt, ht, relaxOpt]
      refine TDNRuns.of_runClient rate hrun ?_ ?_
      · simp [StateTransitionSpec.validHistory_cons, AdjacencyList.valid, Dictionary.valid,
          IndexedMinPQ.valid, hi, hvb, hdm, dict_card_dom_lt hdm, hV, hK, syncQ, hvS]
      · have := unreachedCount_update_of_none hdm (du + c)
        simp only [opWeight_cons rate, opWeight_nil rate, tdnPot, hq, ← this, Nat.mul_succ, kind,
          tdnEdgeRate]
        omega
    · by_cases hlt : du + c < dv
      · have hvS : v ∉ S := fun h => by
          obtain ⟨dv', h1, h2⟩ := hS c ht h
          rw [hdm, Option.some_inj] at h1
          omega
        have hrun : (spec n K V).runClient (syncQ S dm, dm, adj)
            (tdnRelaxEdge travelTime depart u du i) =
            ((), (Function.update (syncQ S dm) v (some (du + c)),
              Function.update dm v (some (du + c)), adj),
              [.inr (.inr (.edge u i)), .inr (.inl (.query v)),
                .inr (.inl (.insert v (du + c))), .inl (.decreaseKey v (du + c))]) := by
          simp only [tdnRelaxEdge, spec_runClient_edge_bind, AdjacencyList.step_edge _ _ hi, hvb,
            ht, spec_runClient_getDist_bind, hdm, hlt, ite_true, spec_runClient_setDist_bind,
            spec_runClient_decreaseKey]
        have hq : (IndexedMinPQ.dom (syncQ S (Function.update dm v (some (du + c))))).card =
            (IndexedMinPQ.dom (syncQ S dm)).card := by
          rw [← syncQ_update hvS, IndexedMinPQ.dom_decreaseKey]
          exact IndexedMinPQ.mem_dom_iff.mpr ⟨dv, by simp [syncQ, hvS, hdm]⟩
        rw [syncQ_update hvS] at hrun
        simp only [tdnRelaxOpt, ht, relaxOpt, min_eq_left hlt.le]
        refine TDNRuns.of_runClient rate hrun ?_ ?_
        · simp [StateTransitionSpec.validHistory_cons, AdjacencyList.valid, Dictionary.valid,
            IndexedMinPQ.valid, hi, hvb, hdm, hV, hK, syncQ, hvS, hlt.le]
        · simp only [opWeight_cons rate, opWeight_nil rate, tdnPot, hq,
            unreachedCount_update_of_some hdm, kind, tdnEdgeRate]
          omega
      · have hrun : (spec n K V).runClient (syncQ S dm, dm, adj)
            (tdnRelaxEdge travelTime depart u du i) =
            ((), (syncQ S dm, dm, adj), [.inr (.inr (.edge u i)), .inr (.inl (.query v))]) := by
          simp only [tdnRelaxEdge, spec_runClient_edge_bind, AdjacencyList.step_edge _ _ hi, hvb,
            ht, spec_runClient_getDist_bind, hdm, hlt, ite_false]
          rfl
        simp only [tdnRelaxOpt, ht, relaxOpt, min_eq_right (Nat.le_of_not_lt hlt), ← hdm,
          Function.update_eq_self]
        refine TDNRuns.of_runClient rate hrun ?_ ?_
        · simp [StateTransitionSpec.validHistory_cons, AdjacencyList.valid, hi]
        · simp only [opWeight_cons rate, opWeight_nil rate, kind, tdnEdgeRate]
          omega

/-- Relaxing outgoing edges from `(u, du)` leaves any vertex whose current distance cannot improve
unchanged. -/
theorem tdnScanMap_of_le (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (u : Fin n) (du : ℕ) {dm : Dictionary.State n} {v : Fin n} {dv : ℕ} (es : List (Fin n × ℕ))
    (hv : dm v = some dv)
    (hle : ∀ c, travelTime u v (depart + du) = some c → dv ≤ du + c) :
    tdnScanMap travelTime depart u du es dm v = some dv := by
  induction es generalizing dm with
  | nil => exact hv
  | cons e es ih =>
    obtain ⟨w, _⟩ := e
    refine ih ?_
    dsimp only
    by_cases hw : v = w
    · subst hw
      rw [Function.update_self]
      unfold tdnRelaxOpt
      cases ht : travelTime u v (depart + du) with
      | none => exact hv
      | some c => simp only [hv, relaxOpt, min_eq_right (hle c ht)]
    · rw [Function.update_of_ne hw, hv]

private theorem forM_tdnRelaxEdge_runs (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (S : Finset (Fin n)) (dm : Dictionary.State n) (adj : AdjacencyList.State n)
    (u : Fin n) (du : ℕ)
    (hset : ∀ v b c, (v, b) ∈ adj u → travelTime u v (depart + du) = some c →
      v ∈ S → ∃ dv, dm v = some dv ∧ dv ≤ du + c)
    (hbound : ∀ v b c, (v, b) ∈ adj u → travelTime u v (depart + du) = some c →
      du + c ≤ K ∧ du + c < V) {k : ℕ} (hk : k ≤ (adj u).length) :
    TDNRuns rate pU pQ (syncQ S dm, dm, adj)
      ((List.range k).forM (tdnRelaxEdge (K := K) (V := V) travelTime depart u du))
      (syncQ S (tdnScanMap travelTime depart u du ((adj u).take k) dm),
        tdnScanMap travelTime depart u du ((adj u).take k) dm, adj)
      (k * tdnEdgeRate rate pU pQ) := by
  induction k with
  | zero => simpa [tdnScanMap] using TDNRuns.pure rate (syncQ S dm, dm, adj)
  | succ k ih =>
    have hk' : k < (adj u).length := hk
    rcases hvb : (adj u)[k] with ⟨v, b⟩
    have hmem : (v, b) ∈ adj u := hvb ▸ List.getElem_mem hk'
    have htake : (adj u).take (k + 1) = (adj u).take k ++ [(v, b)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk', hvb]
      rfl
    have hS : ∀ c, travelTime u v (depart + du) = some c → v ∈ S →
        ∃ dv, tdnScanMap travelTime depart u du ((adj u).take k) dm v = some dv ∧ dv ≤ du + c := by
      intro c ht hvS
      obtain ⟨dv, hdv, hle⟩ := hset v b c hmem ht hvS
      refine ⟨dv, tdnScanMap_of_le travelTime depart u du _ hdv fun c' ht' => ?_, hle⟩
      have : c' = c := Option.some.inj (ht'.symm.trans ht)
      subst this; exact hle
    have hedge := tdnRelaxEdge_runs rate travelTime depart S
      (tdnScanMap travelTime depart u du ((adj u).take k) dm) adj hk' hvb hS
      (fun c ht => hbound v b c hmem ht) (pU := pU) (pQ := pQ)
    rw [List.range_succ]
    change TDNRuns rate pU pQ _ (forM (List.range k ++ [k]) (tdnRelaxEdge travelTime depart u du))
      _ _
    rw [List.forM_append, List.forM_cons, List.forM_nil, htake, tdnScanMap_append_singleton]
    exact ((ih hk'.le).bind rate (hedge.bind rate (TDNRuns.pure rate _))).mono rate
      (Nat.le_of_eq (by ring))

/-- Amortized `TDNRuns` bound for scanning all outgoing arcs of `(u, du)`. -/
theorem tdnScan_runs (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (S : Finset (Fin n)) (dm : Dictionary.State n) (adj : AdjacencyList.State n)
    (u : Fin n) (du : ℕ)
    (hset : ∀ v b c, (v, b) ∈ adj u → travelTime u v (depart + du) = some c →
      v ∈ S → ∃ dv, dm v = some dv ∧ dv ≤ du + c)
    (hbound : ∀ v b c, (v, b) ∈ adj u → travelTime u v (depart + du) = some c →
      du + c ≤ K ∧ du + c < V) :
    TDNRuns rate pU pQ (syncQ S dm, dm, adj)
      (tdnScan (K := K) (V := V) travelTime depart u du)
      (syncQ S (tdnScanMap travelTime depart u du (adj u) dm),
        tdnScanMap travelTime depart u du (adj u) dm, adj)
      (rate .graph + (adj u).length * tdnEdgeRate rate pU pQ) := by
  have h := forM_tdnRelaxEdge_runs rate travelTime depart S dm adj u du hset hbound
    (pU := pU) (pQ := pQ) (k := (adj u).length) le_rfl
  rw [List.take_length] at h
  exact TDNRuns.lift_bind_of_eq rate (.inr (.inr (.degree u))) trivial rfl h

/-- Tentative distance map `Fin n → WithTop ℕ` induced by a `Dictionary.State n`. -/
@[expose] def tentativeDist (dm : Dictionary.State n) (v : Fin n) : WithTop ℕ :=
  (dm v).elim ⊤ (↑)

/-- Unreached vertices have tentative distance `⊤`. -/
theorem tentativeDist_of_none {dm : Dictionary.State n} {v : Fin n} (h : dm v = none) :
    tentativeDist dm v = ⊤ := by
  simp only [tentativeDist, h, Option.elim_none]

/-- Reached vertices have finite tentative distance `(d : WithTop ℕ)`. -/
theorem tentativeDist_of_some {dm : Dictionary.State n} {v : Fin n} {d : ℕ}
    (h : dm v = some d) : tentativeDist dm v = (d : WithTop ℕ) := by
  simp only [tentativeDist, h, Option.elim_some]

private theorem tentativeDist_tdnScanMap_le (travelTime : Fin n → Fin n → ℕ → Option ℕ)
    (depart : ℕ) (u : Fin n) (du : ℕ) (es : List (Fin n × ℕ)) (dm : Dictionary.State n)
    (v : Fin n) :
    tentativeDist (tdnScanMap travelTime depart u du es dm) v ≤ tentativeDist dm v := by
  induction es generalizing dm with
  | nil => exact le_rfl
  | cons e es ih =>
    obtain ⟨w, _⟩ := e
    refine (ih _).trans ?_
    by_cases hw : v = w
    · subst hw
      simp only [tentativeDist, Function.update_self, tdnRelaxOpt]
      cases travelTime u v (depart + du) with
      | none => exact le_rfl
      | some c =>
        cases dm v with
        | none => exact le_top
        | some d => exact WithTop.coe_le_coe.mpr (min_le_right _ _)
    · simp only [tentativeDist, Function.update_of_ne hw]
      exact le_rfl

private theorem tentativeDist_tdnScanMap_of_mem (travelTime : Fin n → Fin n → ℕ → Option ℕ)
    (depart : ℕ) (u : Fin n) (du : ℕ) (es : List (Fin n × ℕ)) (dm : Dictionary.State n)
    {v : Fin n} {b c : ℕ} (hmem : (v, b) ∈ es) (ht : travelTime u v (depart + du) = some c) :
    tentativeDist (tdnScanMap travelTime depart u du es dm) v ≤ ((du + c : ℕ) : WithTop ℕ) := by
  induction es generalizing dm with
  | nil => cases hmem
  | cons e es ih =>
    obtain ⟨w, b'⟩ := e
    rcases List.mem_cons.mp hmem with heq | hmem'
    · cases heq
      refine (tentativeDist_tdnScanMap_le travelTime depart u du es _ v).trans ?_
      simp only [tentativeDist, Function.update_self, tdnRelaxOpt, ht, relaxOpt]
      cases dm v with
      | none => exact le_rfl
      | some d => exact WithTop.coe_le_coe.mpr (min_le_left _ _)
    · exact ih _ hmem'

private theorem tdnScanMap_mem_or_old (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (u : Fin n) (du : ℕ) (es : List (Fin n × ℕ)) (dm : Dictionary.State n) {v : Fin n} {d : ℕ}
    (h : tdnScanMap travelTime depart u du es dm v = some d) :
    dm v = some d ∨
      ∃ b c, (v, b) ∈ es ∧ travelTime u v (depart + du) = some c ∧ d = du + c := by
  induction es generalizing dm with
  | nil => exact Or.inl h
  | cons e es ih =>
    obtain ⟨w, b⟩ := e
    rcases ih _ h with hold | ⟨b', c', hmem', ht', hd'⟩
    · dsimp only at hold
      by_cases hw : v = w
      · rw [hw, Function.update_self] at hold
        rw [hw]
        unfold tdnRelaxOpt at hold
        cases ht : travelTime u w (depart + du) with
        | none => rw [ht] at hold; exact Or.inl hold
        | some c =>
          rw [ht] at hold
          cases hdm : dm w with
          | none =>
            simp only [hdm, relaxOpt] at hold
            exact Or.inr ⟨b, c, List.mem_cons_self, rfl, (Option.some.inj hold).symm⟩
          | some d₀ =>
            simp only [hdm, relaxOpt] at hold
            have hmin := Option.some.inj hold
            rcases min_cases (du + c) d₀ with ⟨heq, _⟩ | ⟨heq, _⟩
            · exact Or.inr ⟨b, c, List.mem_cons_self, rfl, by omega⟩
            · exact Or.inl (by congr 1; omega)
      · rw [Function.update_of_ne hw] at hold
        exact Or.inl hold
    · exact Or.inr ⟨b', c', List.mem_cons_of_mem _ hmem', ht', hd'⟩

/-- Running loop invariant on `Dictionary.State T.n` for consistent TDN Dijkstra clients. -/
structure GoodTDN (T : TDNListInstance) (Wmax : ℕ) (S : Finset (Fin T.n))
    (dm : Dictionary.State T.n) : Prop where
  /-- Origin `T.start` has tentative cost `0`. -/
  source_zero : dm T.start = some 0
  /-- Every settled vertex is reached. -/
  reached : ∀ v ∈ S, dm v ≠ none
  /-- Every settled vertex has cost at most every unsettled vertex. -/
  settled_le_unsettled : ∀ w ∈ S, ∀ v ∉ S, tentativeDist dm w ≤ tentativeDist dm v
  /-- Every settled vertex achieves the global minimum arrival time from `T.start`. -/
  lower_bound : ∀ v ∈ S, ∀ q : ArrowWalk T.toTDN.graph.AdjHom T.start v,
    (T.depart : WithTop ℕ) + tentativeDist dm v ≤ tdnArrivalTime T.toTDN q (T.depart : WithTop ℕ)
  /-- Every outgoing arc from a settled vertex has been relaxed. -/
  relaxed : ∀ w ∈ S, ∀ dw, dm w = some dw → ∀ v, T.toTDN.graph.Adj w v →
    tentativeDist dm v ≤ (dw : WithTop ℕ) + T.toTDN.travelTime w v (T.depart + dw)
  /-- Every finite tentative cost is realized by an actual directed walk from `T.start`. -/
  achievable : ∀ v d, dm v = some d →
    ∃ q : ArrowWalk T.toTDN.graph.AdjHom T.start v,
      tdnArrivalTime T.toTDN q (T.depart : WithTop ℕ) = ((T.depart + d : ℕ) : WithTop ℕ)
  /-- Every finite tentative cost is bounded by `S.card * Wmax`. -/
  bound : ∀ v d, dm v = some d → d ≤ S.card * Wmax

/-- Cut lemma for `GoodTDN` on consistent TDNs. -/
theorem GoodTDN.cut {T : TDNListInstance} {Wmax : ℕ} {S : Finset (Fin T.n)}
    {dm : Dictionary.State T.n} (h : GoodTDN T Wmax S dm)
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    {v : Fin T.n} (q : ArrowWalk T.toTDN.graph.AdjHom T.start v) (hv : v ∉ S) :
    ∃ x, x ∉ S ∧
      (T.depart : WithTop ℕ) + tentativeDist dm x ≤
        tdnArrivalTime T.toTDN q (T.depart : WithTop ℕ) := by
  induction q with
  | nil =>
    refine ⟨T.start, hv, ?_⟩
    change (T.depart : WithTop ℕ) + tentativeDist dm T.start ≤
      tdnArrivalTime T.toTDN (ArrowWalk.nil T.start) (T.depart : WithTop ℕ)
    rw [tentativeDist_of_some h.source_zero, tdnArrivalTime_nil]
    change ((T.depart + 0 : ℕ) : WithTop ℕ) ≤ _
    rw [add_zero]
  | @cons u w q e ih =>
    change ∃ x, x ∉ S ∧
      (T.depart : WithTop ℕ) + tentativeDist dm x ≤
        tdnArrivalTime T.toTDN (ArrowWalk.cons q e) (T.depart : WithTop ℕ)
    rw [tdnArrivalTime_cons]
    by_cases hu : u ∈ S
    · obtain ⟨du, hdu⟩ := Option.ne_none_iff_exists'.mp (h.reached u hu)
      have hrel := h.relaxed u hu du hdu w e.down
      have hlb := h.lower_bound u hu q
      rw [tentativeDist_of_some hdu] at hlb
      have hstep : extArcStep T.toTDN.travelTime u w ((T.depart + du : ℕ) : WithTop ℕ) ≤
          extArcStep T.toTDN.travelTime u w (tdnArrivalTime T.toTDN q (T.depart : WithTop ℕ)) :=
        (isConsistentExtFee_iff_monotone.mp hcons e.down) hlb
      refine ⟨w, hv, ?_⟩
      calc
        (T.depart : WithTop ℕ) + tentativeDist dm w
          ≤ (T.depart : WithTop ℕ) +
              ((du : WithTop ℕ) + T.toTDN.travelTime u w (T.depart + du)) :=
            (withTop_add_le_add_iff_left T.depart _ _).mpr hrel
        _ = extArcStep T.toTDN.travelTime u w ((T.depart + du : ℕ) : WithTop ℕ) :=
            withTop_add_arcStep T.toTDN.travelTime u w T.depart du
        _ ≤ extArcStep T.toTDN.travelTime u w
              (tdnArrivalTime T.toTDN q (T.depart : WithTop ℕ)) := hstep
    · obtain ⟨x, hx, hxq⟩ := ih hu
      refine ⟨x, hx, hxq.trans ?_⟩
      have hmono := le_tdnArrivalTime T.toTDN ((ArrowWalk.nil u).cons e)
        (tdnArrivalTime T.toTDN q (T.depart : WithTop ℕ))
      simpa only [tdnArrivalTime_cons, tdnArrivalTime_nil] using hmono

/-- Optimality of a minimum-cost unsettled vertex under `GoodTDN`. -/
theorem GoodTDN.min_unsettled_optimal {T : TDNListInstance} {Wmax : ℕ}
    {S : Finset (Fin T.n)} {dm : Dictionary.State T.n} (h : GoodTDN T Wmax S dm)
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    {u : Fin T.n} (hu : u ∉ S) (hmin : ∀ v ∉ S, tentativeDist dm u ≤ tentativeDist dm v)
    (q : ArrowWalk T.toTDN.graph.AdjHom T.start u) :
    (T.depart : WithTop ℕ) + tentativeDist dm u ≤
      tdnArrivalTime T.toTDN q (T.depart : WithTop ℕ) := by
  obtain ⟨x, hx, hxq⟩ := h.cut hcons q hu
  exact ((withTop_add_le_add_iff_left T.depart _ _).mpr (hmin x hx)).trans hxq

/-- Preservation of `GoodTDN` when visiting the minimum-key vertex `(u, du)` from `syncQ S dm`. -/
theorem GoodTDN.visit {T : TDNListInstance} {Wmax : ℕ}
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    (hW : ∀ u v b x c, (v, b) ∈ T.adj u → T.travelTime u v x = some c → c ≤ Wmax)
    (hK : T.n * Wmax ≤ K) (hV : T.n * Wmax < V)
    {S : Finset (Fin T.n)} {dm : Dictionary.State T.n} (hgood : GoodTDN T Wmax S dm)
    {u : Fin T.n} {du : ℕ} (hf : IndexedMinPQ.findMin (syncQ S dm) = some (u, du)) :
    u ∉ S ∧ dm u = some du ∧
      (∀ v ∉ S, tentativeDist dm u ≤ tentativeDist dm v) ∧
      (∀ v b c, (v, b) ∈ T.adj u → T.travelTime u v (T.depart + du) = some c →
        v ∈ insert u S → ∃ dv, dm v = some dv ∧ dv ≤ du + c) ∧
      (∀ v b c, (v, b) ∈ T.adj u → T.travelTime u v (T.depart + du) = some c →
        du + c ≤ K ∧ du + c < V) ∧
      GoodTDN T Wmax (insert u S) (tdnScanMap T.travelTime T.depart u du (T.adj u) dm) := by
  have hqu := IndexedMinPQ.findMin_eq_some_state hf
  have huS : u ∉ S := fun h => by simp [syncQ, h] at hqu
  have hdu : dm u = some du := by simpa [syncQ, huS] using hqu
  have hDu : tentativeDist dm u = (du : WithTop ℕ) := tentativeDist_of_some hdu
  have hmin : ∀ v ∉ S, tentativeDist dm u ≤ tentativeDist dm v := by
    intro v hv
    rcases hdv : dm v with _ | dv
    · exact tentativeDist_of_none hdv ▸ le_top
    · rw [tentativeDist_of_some hdv, hDu]
      exact WithTop.coe_le_coe.mpr
        (IndexedMinPQ.findMin_key_le hf (v := v) (k' := dv) (by simp [syncQ, hv, hdv]))
  have hset : ∀ v b c, (v, b) ∈ T.adj u → T.travelTime u v (T.depart + du) = some c →
      v ∈ insert u S → ∃ dv, dm v = some dv ∧ dv ≤ du + c := by
    intro v _ c _ _ hv
    rcases Finset.mem_insert.mp hv with hvu | hvS
    · rw [hvu]; exact ⟨du, hdu, Nat.le_add_right du c⟩
    · obtain ⟨dv, hdv⟩ := Option.ne_none_iff_exists'.mp (hgood.reached v hvS)
      have hle : tentativeDist dm v ≤ tentativeDist dm u :=
        hgood.settled_le_unsettled v hvS u huS
      rw [tentativeDist_of_some hdv, hDu, Nat.cast_le] at hle
      exact ⟨dv, hdv, hle.trans (Nat.le_add_right du c)⟩
  have hcard : S.card + 1 ≤ T.n := by
    simpa [Finset.card_insert_of_notMem huS] using Finset.card_le_univ (insert u S)
  have hduW : du ≤ S.card * Wmax := hgood.bound u du hdu
  have hbound : ∀ v b c, (v, b) ∈ T.adj u → T.travelTime u v (T.depart + du) = some c →
      du + c ≤ K ∧ du + c < V := by
    intro v b c hmem ht
    have hc : c ≤ Wmax := hW u v b (T.depart + du) c hmem ht
    have hle : du + c ≤ T.n * Wmax :=
      calc du + c ≤ S.card * Wmax + Wmax := by omega
        _ = (S.card + 1) * Wmax := by ring
        _ ≤ T.n * Wmax := Nat.mul_le_mul_right Wmax hcard
    omega
  set dm' := tdnScanMap T.travelTime T.depart u du (T.adj u) dm
  have hsettled_eq : ∀ w ∈ insert u S, dm' w = dm w := by
    intro w hw
    rcases Finset.mem_insert.mp hw with hwu | hwS
    · rw [hwu]
      exact (tdnScanMap_of_le _ _ _ _ _ hdu fun c _ => Nat.le_add_right du c).trans hdu.symm
    · obtain ⟨dw, hdw⟩ := Option.ne_none_iff_exists'.mp (hgood.reached w hwS)
      have hle : tentativeDist dm w ≤ tentativeDist dm u :=
        hgood.settled_le_unsettled w hwS u huS
      rw [tentativeDist_of_some hdw, hDu, Nat.cast_le] at hle
      exact (tdnScanMap_of_le _ _ _ _ _ hdw fun c _ =>
        hle.trans (Nat.le_add_right du c)).trans hdw.symm
  refine ⟨huS, hdu, hmin, hset, hbound, ?_⟩
  refine
    { source_zero := tdnScanMap_of_le _ _ _ _ _ hgood.source_zero fun c _ => Nat.zero_le _
      reached := fun v hv => by
        rw [hsettled_eq v hv]
        rcases Finset.mem_insert.mp hv with hvu | hvS
        · rw [hvu]; simp [hdu]
        · exact hgood.reached v hvS
      settled_le_unsettled := fun w hw v hv => by
        have hdmw : dm' w = dm w := hsettled_eq w hw
        have hw_le_u : tentativeDist dm w ≤ tentativeDist dm u := by
          rcases Finset.mem_insert.mp hw with hwu | hwS
          · rw [hwu]
          · exact hgood.settled_le_unsettled w hwS u huS
        have hvS : v ∉ S := fun h => hv (Finset.mem_insert_of_mem h)
        change tentativeDist dm' w ≤ tentativeDist dm' v
        rw [tentativeDist, hdmw]
        change tentativeDist dm w ≤ tentativeDist dm' v
        cases hdv' : dm' v with
        | none => rw [tentativeDist_of_none hdv']; exact le_top
        | some dv' =>
          rw [tentativeDist_of_some hdv']
          rcases tdnScanMap_mem_or_old _ _ _ _ _ _ hdv' with hold | ⟨_, c, _, _, rfl⟩
          · exact hw_le_u.trans (tentativeDist_of_some hold ▸ hmin v hvS)
          · exact hw_le_u.trans (by rw [hDu]; exact WithTop.coe_le_coe.mpr (Nat.le_add_right du c))
      lower_bound := fun v hv q => by
        have hdmv : dm' v = dm v := hsettled_eq v hv
        change (T.depart : WithTop ℕ) + tentativeDist dm' v ≤ _
        rw [tentativeDist, hdmv]
        change (T.depart : WithTop ℕ) + tentativeDist dm v ≤ _
        rcases Finset.mem_insert.mp hv with hvu | hvS
        · subst hvu
          exact hgood.min_unsettled_optimal hcons huS hmin q
        · exact hgood.lower_bound v hvS q
      relaxed := fun w hw dw hdw v hadj => by
        rw [hsettled_eq w hw] at hdw
        rcases Finset.mem_insert.mp hw with hwu | hwS
        · subst hwu
          have hdw' : dw = du := Option.some.inj (hdw.symm.trans hdu)
          subst hdw'
          obtain ⟨b, hmem⟩ := hadj
          cases ht : T.travelTime w v (T.depart + dw) with
          | none =>
            have : T.toTDN.travelTime w v (T.depart + dw) = ⊤ := by simp [ht]
            rw [this, WithTop.add_top]
            exact le_top
          | some c =>
            have htrav : T.toTDN.travelTime w v (T.depart + dw) = (c : WithTop ℕ) := by simp [ht]
            rw [htrav, ← Nat.cast_add]
            exact tentativeDist_tdnScanMap_of_mem _ _ _ _ _ _ hmem ht
        · exact (tentativeDist_tdnScanMap_le _ _ _ _ _ _ v).trans
            (hgood.relaxed w hwS dw hdw v hadj)
      achievable := fun v d hd => by
        rcases tdnScanMap_mem_or_old _ _ _ _ _ _ hd with hold | ⟨b, c, hmem, ht, rfl⟩
        · exact hgood.achievable v d hold
        · obtain ⟨qu, hqu⟩ := hgood.achievable u du hdu
          refine ⟨ArrowWalk.cons qu ⟨⟨b, hmem⟩⟩, ?_⟩
          rw [tdnArrivalTime_cons, hqu]
          have hcoe : ((T.depart + du : ℕ) : WithTop ℕ) = WithTop.some (T.depart + du) := rfl
          have htrav : T.toTDN.travelTime u v (T.depart + du) = (c : WithTop ℕ) := by simp [ht]
          rw [hcoe, extArcStep_coe, htrav, ← hcoe, ← Nat.cast_add, add_assoc]
      bound := fun v d hd => by
        rw [Finset.card_insert_of_notMem huS]
        rcases tdnScanMap_mem_or_old _ _ _ _ _ _ hd with hold | ⟨b, c, hmem, ht, rfl⟩
        · have := hgood.bound v d hold
          have : S.card * Wmax ≤ (S.card + 1) * Wmax :=
            Nat.mul_le_mul_right Wmax (Nat.le_succ _)
          omega
        · have hc : c ≤ Wmax := hW u v b (T.depart + du) c hmem ht
          calc du + c ≤ S.card * Wmax + Wmax := by omega
            _ = (S.card + 1) * Wmax := by ring }

/-- Initial `GoodTDN` state after inserting `T.start` at cost `0`. -/
theorem GoodTDN.init (T : TDNListInstance) (Wmax : ℕ) :
    GoodTDN T Wmax ∅ (Function.update (Dictionary.empty T.n) T.start (some 0)) where
  source_zero := by simp
  reached := fun _ hv => absurd hv (Finset.notMem_empty _)
  settled_le_unsettled := fun _ hw => absurd hw (Finset.notMem_empty _)
  lower_bound := fun _ hv => absurd hv (Finset.notMem_empty _)
  relaxed := fun _ hw => absurd hw (Finset.notMem_empty _)
  achievable := fun v d hd => by
    by_cases hv : v = T.start
    · rw [hv] at hd ⊢
      have hd0 : d = 0 := Option.some.inj (by simpa using hd.symm)
      subst hd0
      exact ⟨ArrowWalk.nil T.start, by rw [tdnArrivalTime_nil, add_zero]⟩
    · simp [Function.update_of_ne hv, Dictionary.empty] at hd
  bound := fun v d hd => by
    by_cases hv : v = T.start
    · rw [hv] at hd
      have hd0 : d = 0 := Option.some.inj (by simpa using hd.symm)
      omega
    · simp [Function.update_of_ne hv, Dictionary.empty] at hd

private theorem tdnLoop_runs (T : TDNListInstance) {Wmax : ℕ}
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    (hW : ∀ u v b x c, (v, b) ∈ T.adj u → T.travelTime u v x = some c → c ≤ Wmax)
    (hK : T.n * Wmax ≤ K) (hV : T.n * Wmax < V) (k : ℕ) :
    ∀ (S : Finset (Fin T.n)) (dm : Dictionary.State T.n),
      GoodTDN T Wmax S dm → T.goal ∉ S → T.n - S.card ≤ k →
      ∃ s', T.HasGoalDist (K := K) (V := V) s' ∧
        TDNRuns rate pU pQ (syncQ S dm, dm, T.adj)
          (tdnLoop (K := K) (V := V) T.travelTime T.depart T.goal k) s'
          (k * (rate .extractMin + rate .graph - pQ) + (pQ - rate .graph) +
            (∑ v ∈ Sᶜ, (T.adj v).length) * tdnEdgeRate rate pU pQ) := by
  induction k with
  | zero =>
    intro S dm _ hgoal hk
    have hcard : S.card ≤ T.n := by simpa using Finset.card_le_univ S
    have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simp; omega)
    exact absurd (hSu ▸ Finset.mem_univ T.goal) hgoal
  | succ k ih =>
    intro S dm hgood hgoal hk
    rw [tdnLoop]
    rcases hf : IndexedMinPQ.findMin (syncQ S dm) with _ | ⟨u, du⟩
    · have hq : ∀ v, syncQ S dm v = none := fun v =>
        IndexedMinPQ.notMem_dom_iff.mp
          (IndexedMinPQ.findMin_eq_none_iff.mp hf ▸ Finset.notMem_empty v)
      have hnone : ∀ v ∉ S, dm v = none := fun v hv => by simpa [syncQ, hv] using hq v
      have hdist : T.HasGoalDist (K := K) (V := V) (IndexedMinPQ.empty T.n, dm, T.adj) := by
        refine ⟨rfl, Or.inl ⟨hnone T.goal hgoal, fun q => ?_⟩⟩
        obtain ⟨x, hx, hxq⟩ := hgood.cut hcons q hgoal
        rw [tentativeDist_of_none (hnone x hx), WithTop.add_top] at hxq
        exact WithTop.top_le_iff.mp hxq
      refine ⟨(IndexedMinPQ.empty T.n, dm, T.adj), hdist,
        TDNRuns.lift_bind rate (b := 0) (.inl .extractMin) trivial ?_ ?_⟩
      · simp only [IndexedMinPQ.step, hf]
        exact funext hq ▸ TDNRuns.pure rate _
      · simp only [IndexedMinPQ.step, hf, kind, add_one_mul]
        omega
    · obtain ⟨huS, hdu, hmin, hset, hbound, hgood'⟩ := hgood.visit hcons hW hK hV hf
      have hsync : Function.update (syncQ S dm) u none = syncQ (insert u S) dm := by
        funext v
        rcases eq_or_ne v u with rfl | hv <;> simp [syncQ, *]
      have hcard : (IndexedMinPQ.dom (syncQ (insert u S) dm)).card + 1 =
          (IndexedMinPQ.dom (syncQ S dm)).card := by
        rw [← hsync, IndexedMinPQ.dom_erase_update]
        exact Finset.card_erase_add_one (IndexedMinPQ.findMin_mem_dom hf)
      by_cases hug : u = T.goal
      · subst hug
        obtain ⟨q, hq⟩ := hgood.achievable T.goal du hdu
        have hdist : T.HasGoalDist (K := K) (V := V) (syncQ (insert T.goal S) dm, dm, T.adj) := by
          refine ⟨rfl, Or.inr ⟨du, hdu, q, hq, ?_⟩⟩
          rw [isMinTimeTDNPath_iff]
          intro q'
          change tdnArrivalTime T.toTDN q (T.depart : WithTop ℕ) ≤
            tdnArrivalTime T.toTDN q' (T.depart : WithTop ℕ)
          rw [hq, Nat.cast_add, ← tentativeDist_of_some hdu]
          exact hgood.min_unsettled_optimal hcons huS hmin q'
        refine ⟨(syncQ (insert T.goal S) dm, dm, T.adj), hdist,
          TDNRuns.lift_bind rate (b := 0) (.inl .extractMin) trivial ?_ ?_⟩
        · simp only [IndexedMinPQ.step, hf, ↓reduceIte]
          rw [hsync]
          exact TDNRuns.pure rate _
        · simp only [IndexedMinPQ.step, hf, kind, add_one_mul]
          rw [hsync]
          simp only [tdnPot, ← hcard, Nat.mul_succ]
          omega
      · obtain ⟨s', hs', hrest⟩ := ih (insert u S)
          (tdnScanMap T.travelTime T.depart u du (T.adj u) dm) hgood'
          (by simp only [Finset.mem_insert, not_or]; exact ⟨Ne.symm hug, hgoal⟩)
          (by rw [Finset.card_insert_of_notMem huS]; omega)
        refine ⟨s', hs', ?_⟩
        refine TDNRuns.lift_bind rate (.inl .extractMin) trivial
          (b := rate .graph + (T.adj u).length * tdnEdgeRate rate pU pQ +
            (k * (rate .extractMin + rate .graph - pQ) + (pQ - rate .graph) +
              (∑ v ∈ (insert u S)ᶜ, (T.adj v).length) * tdnEdgeRate rate pU pQ)) ?_ ?_
        · simp only [IndexedMinPQ.step, hf, ite_eq_right hug]
          rw [hsync]
          exact (tdnScan_runs rate T.travelTime T.depart (insert u S) dm T.adj u du hset
            hbound).bind rate hrest
        · have hsum : (∑ v ∈ Sᶜ, (T.adj v).length) * tdnEdgeRate rate pU pQ =
              (T.adj u).length * tdnEdgeRate rate pU pQ +
                (∑ v ∈ (insert u S)ᶜ, (T.adj v).length) * tdnEdgeRate rate pU pQ := by
            rw [← add_mul, Finset.compl_insert,
              Finset.add_sum_erase Sᶜ (fun v => (T.adj v).length) (Finset.mem_compl.mpr huS)]
          simp only [IndexedMinPQ.step, hf, kind]
          rw [hsync, hsum, add_one_mul]
          simp only [tdnPot, ← hcard, Nat.mul_succ]
          omega

private theorem alg1PrimeClient_runs (T : TDNListInstance) {Wmax : ℕ}
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    (hW : ∀ u v b x c, (v, b) ∈ T.adj u → T.travelTime u v x = some c → c ≤ Wmax)
    (hK : T.n * Wmax ≤ K) (hV : T.n * Wmax < V) :
    ∃ s', T.HasGoalDist (K := K) (V := V) s' ∧
      TDNRuns rate pU pQ (T.init (K := K) (V := V)) (alg1PrimeClient (K := K) (V := V) T) s'
        (rate .distance + (rate .insert + pQ - pU) +
          (T.n * (rate .extractMin + rate .graph - pQ) + (pQ - rate .graph) +
            T.m * tdnEdgeRate rate pU pQ)) := by
  have hn : 0 < T.n := T.start.pos
  set dm₀ := Function.update (Dictionary.empty T.n) T.start (some 0) with hdm₀
  obtain ⟨s', hs', hv, hst, hw⟩ :=
    tdnLoop_runs rate T hcons hW hK hV T.n ∅ dm₀ (GoodTDN.init T Wmax) (Finset.notMem_empty _)
      (by simp)
  refine ⟨s', hs', ?_⟩
  have hq₀ : Function.update (IndexedMinPQ.empty T.n) T.start (some 0) = syncQ ∅ dm₀ := by
    funext v
    rcases eq_or_ne v T.start with rfl | hv' <;>
      simp [syncQ, dm₀, IndexedMinPQ.empty, Dictionary.empty, *]
  have hrun : (spec T.n K V).runClient (T.init (K := K) (V := V)) (alg1PrimeClient T) =
      ((spec T.n K V).clientResult (syncQ ∅ dm₀, dm₀, T.adj)
          (tdnLoop T.travelTime T.depart T.goal T.n),
        (spec T.n K V).clientState (syncQ ∅ dm₀, dm₀, T.adj)
          (tdnLoop T.travelTime T.depart T.goal T.n),
        [.inr (.inl (.insert T.start 0)), .inl (.insert T.start 0)] ++
          (spec T.n K V).clientHistory (syncQ ∅ dm₀, dm₀, T.adj)
            (tdnLoop T.travelTime T.depart T.goal T.n)) := by
    simp only [alg1PrimeClient, TDNListInstance.init, Cslib.Algorithms.Lean.Dijkstra.init,
      TDNListInstance.toListInstance, spec_runClient_setDist_bind]
    rw [spec_runClient_insert_bind, ← hdm₀, hq₀]
    rfl
  have hunr : unreachedCount dm₀ + 1 = unreachedCount (Dictionary.empty T.n) :=
    unreachedCount_update_of_none rfl 0
  have hsum : ∑ v ∈ (∅ : Finset (Fin T.n))ᶜ, (T.adj v).length = T.m := by
    simp [TDNListInstance.m]
  refine TDNRuns.of_runClient rate (hrun.trans (by rw [hst])) ?_ ?_
  · simp only [List.cons_append, List.nil_append, StateTransitionSpec.validHistory_cons]
    refine ⟨⟨Or.inl ?_, by omega⟩, ⟨rfl, Nat.zero_le K⟩, ?_⟩
    · simp [Dictionary.dom, Dictionary.empty, TDNListInstance.init,
        Cslib.Algorithms.Lean.Dijkstra.init, TDNListInstance.toListInstance, hn]
    · simpa only [StateTransitionSpec.stepFn, IndexedMinPQ.step, hq₀, TDNListInstance.init,
        Cslib.Algorithms.Lean.Dijkstra.init, TDNListInstance.toListInstance] using hv
  · have hpot₀ : tdnPot pU pQ (T.init (K := K) (V := V)) = pU * (unreachedCount dm₀ + 1) := by
      simp only [tdnPot, TDNListInstance.init, Cslib.Algorithms.Lean.Dijkstra.init,
        TDNListInstance.toListInstance, IndexedMinPQ.dom_empty, Finset.card_empty, mul_zero,
        add_zero, ← hunr]
    have hpot₁ : tdnPot (K := K) (V := V) pU pQ (syncQ ∅ dm₀, dm₀, T.adj) =
        pU * unreachedCount dm₀ + pQ := by
      simp [tdnPot, ← hq₀, IndexedMinPQ.dom_insert, IndexedMinPQ.dom_empty]
    simp only [opWeight_append rate, opWeight_cons rate, opWeight_nil rate, hpot₀, kind,
      Nat.mul_succ]
    rw [hsum, hpot₁] at hw
    omega

end ComplexityCore

/-! ## Headline Unidirectional Complexity Theorems: Lemma 6 and Theorem 8 -/

section UnidirectionalComplexity

/-- Correctness of the operational `alg1PrimeClient` on any consistent `TDNListInstance`. -/
theorem alg1PrimeClient_correct {K V Wmax : ℕ} (T : TDNListInstance)
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    (hW : ∀ u v b x c, (v, b) ∈ T.adj u → T.travelTime u v x = some c → c ≤ Wmax)
    (hK : T.n * Wmax ≤ K) (hV : T.n * Wmax < V) :
    (spec T.n K V).ValidHistory T.init
        ((spec T.n K V).clientHistory T.init (alg1PrimeClient T)) ∧
      T.HasGoalDist ((spec T.n K V).clientState T.init (alg1PrimeClient T)) := by
  obtain ⟨s', hs', hv, hst, _⟩ :=
    alg1PrimeClient_runs (fun _ => 0) (pU := 0) (pQ := 0) T hcons hW hK hV
  exact ⟨hv, hst ▸ hs'⟩

/-- Weighted operation-count bound for **Algorithm 1'**: matches `rateBound` from
`CslibFrontier`. -/
theorem sum_rate_alg1PrimeClient_le {K V Wmax : ℕ} (T : TDNListInstance)
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    (hW : ∀ u v b x c, (v, b) ∈ T.adj u → T.travelTime u v x = some c → c ≤ Wmax)
    (hK : T.n * Wmax ≤ K) (hV : T.n * Wmax < V) (rate : OpKind → ℕ) :
    (((spec T.n K V).clientHistory T.init (alg1PrimeClient T)).map
        fun o => rate (kind o)).sum ≤ rateBound rate T.n T.m := by
  change opWeight rate _ ≤ _
  refine le_min ?_ ?_
  · obtain ⟨s', _, _, _, hw⟩ :=
      alg1PrimeClient_runs rate (pU := rate .insert) (pQ := 0) T hcons hW hK hV
    have hpot : tdnPot (rate .insert) 0 (T.init (K := K) (V := V)) = rate .insert * T.n := by
      simp [tdnPot, unreachedCount, TDNListInstance.init, Cslib.Algorithms.Lean.Dijkstra.init,
        TDNListInstance.toListInstance, Dictionary.empty, IndexedMinPQ.dom_empty]
    simp only [hpot, tdnEdgeRate, Nat.add_zero, Nat.sub_self, Nat.sub_zero, Nat.zero_sub] at hw
    nlinarith [Nat.zero_le (tdnPot (K := K) (V := V) (rate .insert) 0 s')]
  · obtain ⟨s', _, _, _, hw⟩ :=
      alg1PrimeClient_runs rate (pU := 0) (pQ := rate .extractMin + rate .graph) T hcons hW hK hV
    have hpot : tdnPot 0 (rate .extractMin + rate .graph) (T.init (K := K) (V := V)) = 0 := by
      simp [tdnPot, TDNListInstance.init, Cslib.Algorithms.Lean.Dijkstra.init,
        TDNListInstance.toListInstance, IndexedMinPQ.dom_empty]
    simp only [hpot, tdnEdgeRate, Nat.sub_zero, Nat.sub_self, Nat.add_sub_cancel, mul_zero,
      Nat.add_zero, Nat.zero_add] at hw
    nlinarith [Nat.zero_le (tdnPot (K := K) (V := V) 0 (rate .extractMin + rate .graph) s')]

/-- Per-kind operation-count bound for **Algorithm 1'**: at most `min n (m + 1)` inserts,
`min n (m + 2)` extract-mins, `m` decrease-keys, `0` inspects, `2 m + 1` distance queries, and
`min (n + m) (2 m + 1)` graph queries. -/
theorem countP_kind_alg1PrimeClient_le {K V Wmax : ℕ} (T : TDNListInstance)
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    (hW : ∀ u v b x c, (v, b) ∈ T.adj u → T.travelTime u v x = some c → c ≤ Wmax)
    (hK : T.n * Wmax ≤ K) (hV : T.n * Wmax < V) (k : OpKind) :
    ((spec T.n K V).clientHistory T.init (alg1PrimeClient T)).countP (kind · = k) ≤
      maxCount T.n T.m k := by
  have h := sum_rate_alg1PrimeClient_le T hcons hW hK hV fun k' => if k' = k then 1 else 0
  simp only [List.sum_map_ite, List.map_const', List.sum_replicate, smul_eq_mul, mul_one,
    List.map_const', mul_zero, add_zero, ← List.countP_eq_length_filter] at h
  cases k <;> simpa [rateBound, maxCount] using h

/-- Total cost bound for **Algorithm 1'** under any operation charge function. -/
theorem totalCost_alg1PrimeClient_le {K V Wmax : ℕ} (T : TDNListInstance)
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    (hW : ∀ u v b x c, (v, b) ∈ T.adj u → T.travelTime u v x = some c → c ≤ Wmax)
    (hK : T.n * Wmax ≤ K) (hV : T.n * Wmax < V)
    (cost : (spec T.n K V).State → (spec T.n K V).Op → ℕ) (rate : OpKind → ℕ)
    (hcost : ∀ s o, kind o ≠ .inspect → cost s o ≤ rate (kind o)) :
    (spec T.n K V).totalCost cost T.init ((spec T.n K V).clientHistory T.init (alg1PrimeClient T)) ≤
      rateBound rate T.n T.m := by
  refine ((spec T.n K V).totalCost_le_sum_map cost (fun o => rate (kind o)) fun s o ho =>
    hcost s o fun hk => ?_).trans (sum_rate_alg1PrimeClient_le T hcons hW hK hV rate)
  have h := countP_kind_alg1PrimeClient_le T hcons hW hK hV .inspect
  simp only [maxCount, Nat.le_zero, List.countP_eq_zero, decide_eq_true_eq] at h
  exact h o ho hk

/-- `CostHoare` specification for **Algorithm 1'** against any priority-queue charge model. -/
theorem costHoare_alg1PrimeClient {K V Wmax : ℕ} (T : TDNListInstance)
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    (hW : ∀ u v b x c, (v, b) ∈ T.adj u → T.travelTime u v x = some c → c ≤ Wmax)
    (hK : T.n * Wmax ≤ K) (hV : T.n * Wmax < V)
    (pqCharge : IndexedMinPQ.State T.n → IndexedMinPQ.Op T.n → ℕ) {cI cE cD : ℕ}
    (hI : ∀ q v k, pqCharge q (.insert v k) ≤ cI)
    (hE : ∀ q, pqCharge q .extractMin ≤ cE)
    (hD : ∀ q v k, pqCharge q (.decreaseKey v k) ≤ cD) :
    (spec T.n K V).CostHoare (charge pqCharge) (· = T.init) (alg1PrimeClient T)
      (fun _ => T.HasGoalDist) (fun _ => budget cI cE cD T.n T.m) := by
  rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
  refine ⟨fun _ hs₀ => hs₀ ▸ alg1PrimeClient_correct T hcons hW hK hV, ?_⟩
  rintro _ rfl
  let rate : OpKind → ℕ
    | .insert => cI
    | .extractMin => cE
    | .decreaseKey => cD
    | .inspect => 0
    | .distance => 1
    | .graph => 1
  refine (totalCost_alg1PrimeClient_le T hcons hW hK hV _ rate fun s o ho => ?_).trans
    (le_of_eq ?_)
  · rcases o with (_ | _ | _ | _ | _) | (_ | _)
    exacts [absurd rfl ho, absurd rfl ho, hI s.1 _ _, hD s.1 _ _, hE s.1, le_rfl, le_rfl]
  · simp only [rateBound, budget, rate]
    congr 1 <;> ring

private theorem isBigO_budget_linearithmic (C : ℕ) :
    let c (n : ℕ) : ℕ := C * (Nat.log 2 n + 1)
    (fun ((n, m) : ℕ × ℕ) => (budget C (c n) C n m : ℝ))
      =O[Filter.comap Prod.fst Filter.atTop]
      (fun ((n, m) : ℕ × ℕ) => ((m : ℝ) + (n : ℝ) * (Nat.log 2 n : ℝ))) := by
  intro c
  refine Asymptotics.IsBigO.of_bound ((5 * C + 6 : ℕ) : ℝ) (Filter.eventually_comap.mpr ?_)
  filter_upwards [Filter.eventually_ge_atTop 2] with _ hb ⟨n, m⟩ rfl
  have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hb)
  have hC : C ≤ C * Nat.log 2 n := Nat.le_mul_of_pos_right C hL
  have hbud : budget C (c n) C n m ≤ (5 * C + 6) * (m + n * Nat.log 2 n) := by
    refine (min_le_left _ _).trans ?_
    simp only [c]
    generalize Nat.log 2 n = L at hL hC ⊢
    nlinarith [Nat.mul_le_mul_left n hC, Nat.le_mul_of_pos_right n hL]
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hbud

/-- **Lemma 6** (`thm:unidirectional_complexity`, `main.tex:249-256`):
With Fibonacci-heap-style priority-queue charges (`O(1)` amortized insert and decrease-key,
`O(log |V|)` amortized extract-min), **Algorithm 1'** for computing a lowest-fee path in any
consistent TDN / barrier-fee LN has time complexity `O(|E| + |V| log |V|)`. -/
theorem alg1Prime_complexity_bigO (C : ℕ) :
    ∃ f : ℕ × ℕ → ℕ, Monotone f ∧
      (fun p => (f p : ℝ)) =O[Filter.comap Prod.fst Filter.atTop]
        (fun ((n, m) : ℕ × ℕ) => ((m : ℝ) + (n : ℝ) * (Nat.log 2 n : ℝ))) ∧
      ∀ (T : TDNListInstance) (K V Wmax : ℕ),
        IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime →
        (∀ u v b x c, (v, b) ∈ T.adj u → T.travelTime u v x = some c → c ≤ Wmax) →
        T.n * Wmax ≤ K → T.n * Wmax < V →
        ∀ pqCharge : IndexedMinPQ.State T.n → IndexedMinPQ.Op T.n → ℕ,
          (∀ q v k, pqCharge q (.insert v k) ≤ C) →
          (∀ q, pqCharge q .extractMin ≤ C * (Nat.log 2 T.n + 1)) →
          (∀ q v k, pqCharge q (.decreaseKey v k) ≤ C) →
          (spec T.n K V).CostHoare (charge pqCharge) (· = T.init) (alg1PrimeClient T)
            (fun _ => T.HasGoalDist) (fun _ => f (T.n, T.m)) := by
  let c (n : ℕ) : ℕ := C * (Nat.log 2 n + 1)
  refine ⟨fun (n, m) => budget C (c n) C n m, ?_, isBigO_budget_linearithmic C,
    fun T K V Wmax hcons hW hK hV pqCharge hI hE hD =>
      costHoare_alg1PrimeClient T hcons hW hK hV pqCharge hI hE hD⟩
  rintro ⟨n, m⟩ ⟨n', m'⟩ ⟨hn, hm⟩
  exact budget_mono le_rfl
    (Nat.mul_le_mul_left C (Nat.add_le_add_right (Nat.log_mono_right hn) 1)) le_rfl hn hm

/-- **Theorem 8** (`main.tex:265-270`):
**Algorithm 1** for computing a lowest-fee path in any consistent LN `L` has time complexity
`O(|E| + |V| log |V|)`, proved directly from Lemma 6 via the exact equivalence
`alg1Client L = alg1PrimeClient L.toBarrierTDN`. -/
theorem alg1_complexity_bigO (C : ℕ) :
    ∃ f : ℕ × ℕ → ℕ, Monotone f ∧
      (fun p => (f p : ℝ)) =O[Filter.comap Prod.fst Filter.atTop]
        (fun ((n, m) : ℕ × ℕ) => ((m : ℝ) + (n : ℝ) * (Nat.log 2 n : ℝ))) ∧
      ∀ (L : LNListInstance) (K V : ℕ),
        IsConsistentFee L.toBarrierTDN.toTDN.graph L.fee →
        L.n * L.maxFeasibleFee ≤ K → L.n * L.maxFeasibleFee < V →
        ∀ pqCharge : IndexedMinPQ.State L.n → IndexedMinPQ.Op L.n → ℕ,
          (∀ q v k, pqCharge q (.insert v k) ≤ C) →
          (∀ q, pqCharge q .extractMin ≤ C * (Nat.log 2 L.n + 1)) →
          (∀ q v k, pqCharge q (.decreaseKey v k) ≤ C) →
          (spec L.n K V).CostHoare (charge pqCharge) (· = L.toBarrierTDN.init) (alg1Client L)
            (fun _ => L.toBarrierTDN.HasGoalDist) (fun _ => f (L.n, L.m)) := by
  obtain ⟨f, hmono, hbigO, hspec⟩ := alg1Prime_complexity_bigO C
  refine ⟨f, hmono, hbigO, fun L K V hcons hK hV pqCharge hI hE hD => ?_⟩
  rw [alg1Client_eq_alg1PrimeClient]
  refine hspec L.toBarrierTDN K V L.maxFeasibleFee (L.toBarrierTDN_isConsistent hcons)
    (fun _ _ _ _ _ hmem ht => L.toBarrierTDN_travelTime_le hmem ht) hK hV pqCharge hI hE hD

/-! ### Concrete linked Fibonacci-heap memory complexity (Lemma 6 & Theorem 8) -/

/-- Amortized operation charge upper bounds for `CslibFrontier`'s verified Fibonacci heap. -/
@[expose] def fibOpRate (n : ℕ) : OpKind → ℕ
  | .insert => 43
  | .extractMin => 92 * (Nat.log 2 n + 1)
  | .decreaseKey => 104
  | .inspect => 0
  | .distance => 1
  | .graph => 3

/-- Operation-by-operation values of `fibOpRate n`. -/
theorem fibOpRate_vals (n : ℕ) :
    fibOpRate n .insert = 43 ∧ fibOpRate n .extractMin = 92 * (Nat.log 2 n + 1) ∧
      fibOpRate n .decreaseKey = 104 ∧ fibOpRate n .distance = 1 ∧ fibOpRate n .graph = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Every non-inspect operation of `Native.Fibonacci.opCharge` is bounded by `fibOpRate n`. -/
theorem opCharge_le_fibOpRate {n K V : ℕ} (s : (spec n K V).State)
    (o : (spec n K V).Op) (ho : kind o ≠ .inspect) :
    opCharge n K V s o ≤ fibOpRate n (kind o) := by
  rcases o with (_ | _ | _ | _ | _) | ((_ | _) | (_ | _))
  · exact absurd rfl ho
  · exact absurd rfl ho
  · exact le_rfl
  · exact le_rfl
  · exact Nat.mul_le_mul_left 92 (Nat.add_le_add_right
      (Nat.log_mono_right ((Finset.card_le_card (Finset.subset_univ _)).trans (by simp))) 1)
  all_goals exact le_rfl

private theorem fibRateBound_le (n m : ℕ) (hn : 0 < n) :
    rateBound (fibOpRate n) n m ≤ 400 * (m + min n (m + 1) * (Nat.log 2 n + 1)) := by
  have hL : 1 ≤ Nat.log 2 n + 1 := by omega
  by_cases h : n ≤ m + 1
  · rw [Nat.min_eq_left h]
    refine (min_le_left _ _).trans ?_
    dsimp only [fibOpRate]
    nlinarith only [hn, hL]
  · rw [Nat.min_eq_right (by omega)]
    refine (min_le_right _ _).trans ?_
    dsimp only [fibOpRate]
    nlinarith only [h, hL]

/-- Concrete verified **Fibonacci-heap** word-RAM memory complexity of **Algorithm 1'** (Lemma 6):
linking `alg1PrimeClient T` to `CslibFrontier`'s framed Fibonacci heap, distance table, and
adjacency list produces a valid memory trace that computes the exact optimal goal distance with
total memory cost at most `400 * (|E| + min |V| (|E| + 1) * (⌊log₂ |V|⌋ + 1))`. -/
theorem alg1Prime_fibonacci_memory_complexity (T : TDNListInstance) {w Wmax : ℕ}
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    (hW : ∀ u v b x c, (v, b) ∈ T.adj u → T.travelTime u v x = some c → c ≤ Wmax)
    (hfit : Fits w (8 * (T.n + T.m + 2) * (Wmax + 2))) :
    let G := T.toListInstance
    let s₀ := Memory.State.init G.encode
    let f := s₀.frontier
    let K := T.n * Wmax
    let s₁ : Memory.State := ⟨s₀.mem, f + T.n + (9 * T.n + 5)⟩
    let prog := link (Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci.methods T.n K (K + 1) w
      (f + T.n) ⟨f, T.n⟩ (Cslib.Algorithms.Lean.Dijkstra.Memory.inputGraph T.n T.m))
      (alg1PrimeClient (K := K) (V := K + 1) T)
    (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ prog) ∧
      (Memory.spec w).totalCost Memory.charge s₁ ((Memory.spec w).clientHistory s₁ prog) ≤
        400 * (T.m + min T.n (T.m + 1) * (Nat.log 2 T.n + 1)) := by
  intro G s₀ f K s₁ prog
  have hf : s₀.frontier = T.n + 2 * T.m + 4 :=
    Cslib.Algorithms.Lean.Dijkstra.Memory.frontier_init G
  have hend : Fits w (f + T.n + (9 * T.n + 5)) := hfit.of_le <| by
    dsimp only [f]; rw [hf]; nlinarith only
  have hn : Fits w T.n := hend.of_le (by dsimp only [f]; omega)
  have hK1 : Fits w (K + 1) := hfit.of_le (by dsimp only [K]; nlinarith only)
  have hK : Fits w K := hK1.of_le (by omega)
  have hT : Dictionary.Memory.Valid ⟨f, T.n⟩ w T.n (K + 1) := ⟨rfl, hK1⟩
  have hA : (Cslib.Algorithms.Lean.Dijkstra.Memory.inputGraph T.n T.m).Valid T.n := ⟨rfl⟩
  let M := framed hn hK (f + T.n) hT hA T.adj
  obtain ⟨hinv, habs⟩ :=
    Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci.inv_input G hn hK hT hA hend
  obtain ⟨hvalid, _⟩ := alg1PrimeClient_correct (K := K) (V := K + 1) T hcons hW le_rfl (by omega)
  rw [TDNListInstance.init, ← habs] at hvalid
  obtain ⟨hvE, -, -, -⟩ := M.simulates_client (alg1PrimeClient T) hinv hvalid
  have hcost := (Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci.amortized (base := f + T.n)
    hn hK hT hA T.adj).client (alg1PrimeClient T) hinv hvalid
  have hcost' := totalCost_alg1PrimeClient_le (K := K) (V := K + 1) T hcons hW le_rfl (by omega)
    (opCharge T.n K (K + 1)) (fibOpRate T.n) opCharge_le_fibOpRate
  rw [TDNListInstance.init, ← habs] at hcost'
  have hz : ZeroAbove s₀ := zeroAbove_init _
  have hp : (FibonacciHeap.potential T.n ((FibonacciHeap.layout T.n (f + T.n)).abs s₁) + 0) +
      (0 + 0) = 0 := by
    change 24 * (s₀.mem (f + T.n + 9 * T.n + 2) +
      2 * s₀.mem (f + T.n + 9 * T.n + 3)) + 0 + (0 + 0) = 0
    rw [hz _ (by dsimp only [f]; omega), hz _ (by dsimp only [f]; omega)]
  rw [hp, Nat.add_zero] at hcost
  refine ⟨hvE, ((Nat.le_add_right _ _).trans (hcost.trans hcost')).trans ?_⟩
  exact fibRateBound_le T.n T.m T.start.pos

/-- Concrete verified **Fibonacci-heap** word-RAM memory complexity of **Algorithm 1**
(**Theorem 8**, `main.tex:265-270`). -/
theorem alg1_fibonacci_memory_complexity (L : LNListInstance) {w : ℕ}
    (hcons : IsConsistentFee L.toBarrierTDN.toTDN.graph L.fee)
    (hfit : Fits w (8 * (L.n + L.m + 2) * (L.maxFeasibleFee + 2))) :
    let G := L.toBarrierTDN.toListInstance
    let s₀ := Memory.State.init G.encode
    let f := s₀.frontier
    let K := L.n * L.maxFeasibleFee
    let s₁ : Memory.State := ⟨s₀.mem, f + L.n + (9 * L.n + 5)⟩
    let prog := link (Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci.methods L.n K (K + 1) w
      (f + L.n) ⟨f, L.n⟩ (Cslib.Algorithms.Lean.Dijkstra.Memory.inputGraph L.n L.m))
      (alg1Client (K := K) (V := K + 1) L)
    (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ prog) ∧
      (Memory.spec w).totalCost Memory.charge s₁ ((Memory.spec w).clientHistory s₁ prog) ≤
        400 * (L.m + min L.n (L.m + 1) * (Nat.log 2 L.n + 1)) := by
  dsimp only
  rw [alg1Client_eq_alg1PrimeClient]
  exact alg1Prime_fibonacci_memory_complexity L.toBarrierTDN
    (L.toBarrierTDN_isConsistent hcons)
    (fun _ _ _ _ _ hmem ht => L.toBarrierTDN_travelTime_le hmem ht) hfit

end UnidirectionalComplexity

end Papers.arxiv_2501_11419
