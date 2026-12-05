module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiu Yuan, Youhuan Li, Lei Zou, Linglin
   Yang, "ShareDP: Finding k Disjoint Paths for Multiple Vertex Pairs", arXiv:2502.16506,
   https://arxiv.org/abs/2502.16506. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16506.MergedGraph
import Mathlib.Data.List.TakeDrop

/-!
# Combined Bidirectional BFS and the Complete `ShareDP` Algorithm

This module formalizes Section 5.2 (*Combine Traversals*, `main.tex:385-396`) and Appendix A
(`Algorithm 1: ShareDP`, `main.tex:601-647`) of
*ShareDP: Finding k Disjoint Paths for Multiple Vertex Pairs* (`arXiv:2502.16506`):

* `BiBFSState`, `initBiBFS`, `forwardExpandFrontier`, `backwardExpandFrontier`,
  `sharedBiBFSOfList`, and `reconstructPath`: query-set-tagged combined bidirectional BFS over
  the implicit merged split-graph (`main.tex:610-642`).
* `sharedBiBFSOfList_sound`, `sharedBiBFSOfList_complete`, and `sharedBiBFSOfList_isSome_iff`:
  soundness (reconstructed paths are simple augmenting paths in each query's split-graph),
  completeness (every query admitting an augmenting path meets within `≤ |V|` bidirectional
  waves), and exact equivalence with per-query split-graph search.
* `shareDPOfList` (computable over any exhaustive vertex list `verts`) and `shareDP`
  (polymorphic over any `[Fintype V]`): the complete `k`-iteration `ShareDP` algorithm
  (`main.tex:601-647`), together with end-to-end soundness, completeness, maximality,
  batch-`k`DP specification satisfaction (`shareDP_satisfies_batchKDP`), and Menger duality
  (`shareDP_length_eq_iff_forall_isVertexCut`).
-/

public section

namespace Papers.arxiv_2502_16506

open Cslib.Algorithms.Lean.MaxFlow

section BiBFSDefs

variable {V Q : Type*}

/-- Query-set-tagged state for combined bidirectional BFS across all queries `q : Q`
(Algorithm 1, `main.tex:611-618`). -/
@[ext]
structure BiBFSState (V Q : Type*) where
  /-- Forward visited query set `s-seen` at each split vertex. -/
  sSeen : SplitVertex V → Finset Q
  /-- Forward frontier queue `s-queue` at each split vertex. -/
  sQueue : SplitVertex V → Finset Q
  /-- Backward visited query set `t-seen` at each split vertex. -/
  tSeen : SplitVertex V → Finset Q
  /-- Backward frontier queue `t-queue` at each split vertex. -/
  tQueue : SplitVertex V → Finset Q
  /-- Queries `undone` that have not yet met between forward and backward searches. -/
  undone : Finset Q
  /-- Meeting vertex `joint` for each completed query (`none` while undone). -/
  joint : Q → Option (SplitVertex V)
  /-- Forward predecessor `pred` of `u` for query `q`. -/
  pred : SplitVertex V → Q → Option (SplitVertex V)
  /-- Backward successor `succ` of `u` for query `q`. -/
  succ : SplitVertex V → Q → Option (SplitVertex V)
  /-- Forward discovery wave level of `u` for query `q`. -/
  sLevel : SplitVertex V → Q → ℕ
  /-- Backward discovery wave level of `u` for query `q`. -/
  tLevel : SplitVertex V → Q → ℕ

/-- Enumerate all split vertices `inV v` and `outV v` from a vertex list `verts`. -/
@[expose] def splitNodes (verts : List V) : List (SplitVertex V) :=
  verts.flatMap fun v => [.inV v, .outV v]

/-- Initialize the bidirectional BFS state for query batch `qs`: mark `(s_q, out)` in
`s-seen`/`s-queue`, mark `(t_q, in)` in `t-seen`/`t-queue`, and set `undone = Q`
(Algorithm 1, `main.tex:611-618`). -/
@[expose] def initBiBFS [Fintype Q] [DecidableEq V] (qs : Q → BatchQuery V) :
    BiBFSState V Q where
  sSeen x := Finset.univ.filter fun q => x = .outV (qs q).src
  sQueue x := Finset.univ.filter fun q => x = .outV (qs q).src
  tSeen x := Finset.univ.filter fun q => x = .inV (qs q).tgt
  tQueue x := Finset.univ.filter fun q => x = .inV (qs q).tgt
  undone := Finset.univ
  joint _ := none
  pred _ _ := none
  succ _ _ := none
  sLevel _ _ := 0
  tLevel _ _ := 0

/-- Single forward edge expansion from frontier vertex `v` (carrying active query subset `B_init`)
to candidate neighbor `u` at wave `level` (Section 5.2 & Algorithm 1, `main.tex:393-395, 626`). -/
@[expose] def forwardExpandEdge [DecidableEq V] [DecidableEq Q] (G : Digraph V)
    [DecidableRel G.Adj] (st : MergedSplitState V Q) (level : ℕ) (v : SplitVertex V)
    (B_init : Finset Q) (u : SplitVertex V)
    (acc : BiBFSState V Q × (SplitVertex V → Finset Q)) :
    BiBFSState V Q × (SplitVertex V → Finset Q) :=
  let bfs := acc.1
  let sNext := acc.2
  let B := B_init ∩ bfs.undone
  let B' := mergedOutNeighbors G st v B u
  let D := B' \ bfs.sSeen u
  let meet := D ∩ bfs.tSeen u
  let bfs' : BiBFSState V Q :=
    { bfs with
      sSeen := fun x => if x = u then bfs.sSeen u ∪ D else bfs.sSeen x
      undone := bfs.undone \ meet
      joint := fun q => if q ∈ meet then some u else bfs.joint q
      pred := fun x q => if x = u ∧ q ∈ D then some v else bfs.pred x q
      sLevel := fun x q => if x = u ∧ q ∈ D then level + 1 else bfs.sLevel x q }
  let sNext' : SplitVertex V → Finset Q :=
    fun x => if x = u then sNext u ∪ (D \ meet) else sNext x
  (bfs', sNext')

/-- Forward frontier expansion `ForwardExpandFrontier(v, B, G, {P})` over all candidate target
nodes `nodes` (Algorithm 1, `main.tex:626`). -/
@[expose] def forwardExpandFrontier [DecidableEq V] [DecidableEq Q] (G : Digraph V)
    [DecidableRel G.Adj] (st : MergedSplitState V Q) (nodes : List (SplitVertex V))
    (level : ℕ) (v : SplitVertex V) (B_init : Finset Q)
    (acc : BiBFSState V Q × (SplitVertex V → Finset Q)) :
    BiBFSState V Q × (SplitVertex V → Finset Q) :=
  nodes.foldl (fun cur u => forwardExpandEdge G st level v B_init u cur) acc

/-- One complete forward BFS wave expanding every frontier vertex in `s-queue` and swapping
`s-queue` with `s-nextqueue` (Algorithm 1, `main.tex:624-637`). -/
@[expose] def forwardWave [DecidableEq V] [DecidableEq Q] (G : Digraph V)
    [DecidableRel G.Adj] (st : MergedSplitState V Q) (nodes : List (SplitVertex V))
    (level : ℕ) (bfs : BiBFSState V Q) : BiBFSState V Q :=
  let origQueue := bfs.sQueue
  let res := nodes.foldl
    (fun acc v => forwardExpandFrontier G st nodes level v (origQueue v) acc)
    (bfs, fun _ => ∅)
  { res.1 with sQueue := res.2 }

/-- Single backward edge expansion from backward frontier vertex `v` to candidate predecessor `u`
at wave `level` (symmetric counterpart of `forwardExpandEdge`, `main.tex:638`). -/
@[expose] def backwardExpandEdge [DecidableEq V] [DecidableEq Q] (G : Digraph V)
    [DecidableRel G.Adj] (st : MergedSplitState V Q) (level : ℕ) (v : SplitVertex V)
    (B_init : Finset Q) (u : SplitVertex V)
    (acc : BiBFSState V Q × (SplitVertex V → Finset Q)) :
    BiBFSState V Q × (SplitVertex V → Finset Q) :=
  let bfs := acc.1
  let tNext := acc.2
  let B := B_init ∩ bfs.undone
  let B' := mergedInNeighbors G st v B u
  let D := B' \ bfs.tSeen u
  let meet := D ∩ bfs.sSeen u
  let bfs' : BiBFSState V Q :=
    { bfs with
      tSeen := fun x => if x = u then bfs.tSeen u ∪ D else bfs.tSeen x
      undone := bfs.undone \ meet
      joint := fun q => if q ∈ meet then some u else bfs.joint q
      succ := fun x q => if x = u ∧ q ∈ D then some v else bfs.succ x q
      tLevel := fun x q => if x = u ∧ q ∈ D then level + 1 else bfs.tLevel x q }
  let tNext' : SplitVertex V → Finset Q :=
    fun x => if x = u then tNext u ∪ (D \ meet) else tNext x
  (bfs', tNext')

/-- Backward frontier expansion over all candidate predecessors `nodes` (`main.tex:638`). -/
@[expose] def backwardExpandFrontier [DecidableEq V] [DecidableEq Q] (G : Digraph V)
    [DecidableRel G.Adj] (st : MergedSplitState V Q) (nodes : List (SplitVertex V))
    (level : ℕ) (v : SplitVertex V) (B_init : Finset Q)
    (acc : BiBFSState V Q × (SplitVertex V → Finset Q)) :
    BiBFSState V Q × (SplitVertex V → Finset Q) :=
  nodes.foldl (fun cur u => backwardExpandEdge G st level v B_init u cur) acc

/-- One complete backward BFS wave expanding `t-queue` and swapping `t-queue` with `t-nextqueue`
(Algorithm 1, `main.tex:638`). -/
@[expose] def backwardWave [DecidableEq V] [DecidableEq Q] (G : Digraph V)
    [DecidableRel G.Adj] (st : MergedSplitState V Q) (nodes : List (SplitVertex V))
    (level : ℕ) (bfs : BiBFSState V Q) : BiBFSState V Q :=
  let origQueue := bfs.tQueue
  let res := nodes.foldl
    (fun acc v => backwardExpandFrontier G st nodes level v (origQueue v) acc)
    (bfs, fun _ => ∅)
  { res.1 with tQueue := res.2 }

/-- Predicate matching the `while` guard of Algorithm 1 (`main.tex:621`): `undone ≠ ∅` and
both `s-queue` and `t-queue` are nonempty on `nodes`. -/
@[expose] def biBFSActive (nodes : List (SplitVertex V)) (bfs : BiBFSState V Q) : Bool :=
  decide bfs.undone.Nonempty &&
    nodes.any (fun x => decide (bfs.sQueue x).Nonempty) &&
    nodes.any (fun x => decide (bfs.tQueue x).Nonempty)

/-- Bounded loop executing at most `fuel` bidirectional waves (starting from wave `level`),
halting early as soon as `biBFSActive` becomes `false` (Algorithm 1, `main.tex:621-639`). -/
@[expose] def sharedBiBFSLoop [DecidableEq V] [DecidableEq Q] (G : Digraph V)
    [DecidableRel G.Adj] (st : MergedSplitState V Q) (nodes : List (SplitVertex V)) :
    ℕ → ℕ → BiBFSState V Q → BiBFSState V Q
  | 0, _, bfs => bfs
  | fuel + 1, level, bfs =>
    if biBFSActive nodes bfs then
      let bfs1 := forwardWave G st nodes level bfs
      let bfs2 := backwardWave G st nodes level bfs1
      sharedBiBFSLoop G st nodes fuel (level + 1) bfs2
    else
      bfs

/-- Run combined bidirectional BFS on merged split-graph state `st` for up to `verts.length`
waves (sufficient to meet along any simple path of length `≤ 2 * |V| - 1`). -/
@[expose] def sharedBiBFSOfList [Fintype Q] [DecidableEq V] [DecidableEq Q] (verts : List V)
    (G : Digraph V) [DecidableRel G.Adj] (qs : Q → BatchQuery V) (st : MergedSplitState V Q) :
    BiBFSState V Q :=
  sharedBiBFSLoop G st (splitNodes verts) verts.length 0 (initBiBFS qs)

/-- Trace forward `pred` pointers backwards from `x` for at most `steps` steps, returning the
reversed prefix ending at `x`. -/
@[expose] def tracePredRev (bfs : BiBFSState V Q) (q : Q) :
    ℕ → SplitVertex V → List (SplitVertex V)
  | 0, x => [x]
  | steps + 1, x =>
    match bfs.pred x q with
    | some p => x :: tracePredRev bfs q steps p
    | none => [x]

/-- Trace backward `succ` pointers forwards from `x` for at most `steps` steps. -/
@[expose] def traceSucc (bfs : BiBFSState V Q) (q : Q) :
    ℕ → SplitVertex V → List (SplitVertex V)
  | 0, x => [x]
  | steps + 1, x =>
    match bfs.succ x q with
    | some s => x :: traceSucc bfs q steps s
    | none => [x]

/-- Reconstruct an augmenting path for query `q` from `joint`, `pred`, and `succ`
(Algorithm 1, `main.tex:642`), returning `none` if `q` did not meet. -/
@[expose] def reconstructPath (bfs : BiBFSState V Q) (q : Q) :
    Option (List (SplitVertex V)) :=
  match bfs.joint q with
  | none => none
  | some m =>
    let fwd := (tracePredRev bfs q (bfs.sLevel m q) m).reverse
    let bwd := traceSucc bfs q (bfs.tLevel m q) m
    some (fwd ++ bwd.tail)

end BiBFSDefs

section BiBFSProofs

/-- Existence of a directed walk of exact length `k` in relation `r` from `a` to `b`. -/
private inductive HasWalkLen {α : Type*} (r : α → α → Prop) : α → α → ℕ → Prop
  | zero (a : α) : HasWalkLen r a a 0
  | step {a b c : α} {k : ℕ} : HasWalkLen r a b k → r b c → HasWalkLen r a c (k + 1)

private theorem hasWalkLen_rev_step {α : Type*} {r : α → α → Prop} {a b c : α} {k : ℕ}
    (hab : r a b) (hbc : HasWalkLen r b c k) : HasWalkLen r a c (k + 1) := by
  induction hbc with
  | zero => exact (HasWalkLen.zero a).step hab
  | step _ hcd ih => exact ih.step hcd

private theorem hasWalkLen_of_list {α : Type*} {r : α → α → Prop} :
    ∀ {l : List α} {a b : α}, l.head? = some a → l.getLast? = some b → l.IsChain r →
      HasWalkLen r a b (l.length - 1)
  | [], _, _, h, _, _ => by simp at h
  | [x], a, b, ha, hb, _ => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    simp only [List.getLast?_singleton, Option.some.injEq] at hb
    subst ha; subst hb
    exact HasWalkLen.zero x
  | x :: y :: rest, a, b, ha, hb, hch => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rw [List.isChain_cons_cons] at hch
    have hrec := hasWalkLen_of_list (l := y :: rest) rfl (by simpa using hb) hch.2
    have hlen : (x :: y :: rest).length - 1 = ((y :: rest).length - 1) + 1 := by simp
    rw [hlen]
    exact hasWalkLen_rev_step hch.1 hrec

private theorem mem_splitNodes {V : Type*} {verts : List V} (hverts : ∀ v, v ∈ verts)
    (x : SplitVertex V) : x ∈ splitNodes verts := by
  simp only [splitNodes, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  cases x with
  | inV v => exact ⟨v, hverts v, Or.inl rfl⟩
  | outV v => exact ⟨v, hverts v, Or.inr rfl⟩

variable {V Q : Type*} [Fintype V] [DecidableEq V] [DecidableEq Q]

/-- Wave invariant holding before wave `r` of combined bidirectional BFS. -/
private structure BiBFSInv (G : Digraph V) (qs : Q → BatchQuery V) (st : MergedSplitState V Q)
    (rS rT : ℕ) (bfs : BiBFSState V Q) : Prop where
  src_seen : ∀ q, q ∈ bfs.sSeen (.outV (qs q).src) ∧ bfs.sLevel (.outV (qs q).src) q = 0 ∧
    bfs.pred (.outV (qs q).src) q = none
  tgt_seen : ∀ q, q ∈ bfs.tSeen (.inV (qs q).tgt) ∧ bfs.tLevel (.inV (qs q).tgt) q = 0 ∧
    bfs.succ (.inV (qs q).tgt) q = none
  sLevel_le : ∀ x q, q ∈ bfs.sSeen x → bfs.sLevel x q ≤ rS
  tLevel_le : ∀ x q, q ∈ bfs.tSeen x → bfs.tLevel x q ≤ rT
  pred_spec : ∀ x q, q ∈ bfs.sSeen x → x ≠ .outV (qs q).src →
    ∃ v, bfs.pred x q = some v ∧ q ∈ bfs.sSeen v ∧
      (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj v x ∧
      bfs.sLevel v q < bfs.sLevel x q
  succ_spec : ∀ x q, q ∈ bfs.tSeen x → x ≠ .inV (qs q).tgt →
    ∃ w, bfs.succ x q = some w ∧ q ∈ bfs.tSeen w ∧
      (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj x w ∧
      bfs.tLevel w q < bfs.tLevel x q
  undone_disj : ∀ q ∈ bfs.undone, bfs.joint q = none ∧ ∀ x, q ∈ bfs.sSeen x → q ∉ bfs.tSeen x
  done_joint : ∀ q, q ∉ bfs.undone →
    ∃ m, bfs.joint q = some m ∧ q ∈ bfs.sSeen m ∧ q ∈ bfs.tSeen m ∧
      ∀ x, q ∈ bfs.sSeen x → q ∈ bfs.tSeen x → x = m
  sQueue_sub : ∀ x q, q ∈ bfs.sQueue x → q ∈ bfs.sSeen x ∧ bfs.sLevel x q ≤ rS
  tQueue_sub : ∀ x q, q ∈ bfs.tQueue x → q ∈ bfs.tSeen x ∧ bfs.tLevel x q ≤ rT
  sFrontier : ∀ q ∈ bfs.undone, ∀ x y, q ∈ bfs.sSeen x →
    (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj x y →
    q ∉ bfs.sSeen y → q ∈ bfs.sQueue x
  tFrontier : ∀ q ∈ bfs.undone, ∀ x y, q ∈ bfs.tSeen y →
    (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj x y →
    q ∉ bfs.tSeen x → q ∈ bfs.tQueue y
  sCov : ∀ q ∈ bfs.undone, ∀ x d, d ≤ rS →
    HasWalkLen (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj
      (.outV (qs q).src) x d → q ∈ bfs.sSeen x
  tCov : ∀ q ∈ bfs.undone, ∀ x d, d ≤ rT →
    HasWalkLen (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj
      x (.inV (qs q).tgt) d → q ∈ bfs.tSeen x

private theorem biBFSInv_init [Fintype Q] (G : Digraph V) (qs : Q → BatchQuery V)
    (st : MergedSplitState V Q) : BiBFSInv G qs st 0 0 (initBiBFS qs) where
  src_seen q := by simp [initBiBFS]
  tgt_seen q := by simp [initBiBFS]
  sLevel_le _ _ _ := Nat.zero_le _
  tLevel_le _ _ _ := Nat.zero_le _
  pred_spec x q hx hne := by
    simp only [initBiBFS, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact absurd hx hne
  succ_spec x q hx hne := by
    simp only [initBiBFS, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact absurd hx hne
  undone_disj q _ := ⟨rfl, fun x hx ht => by
    simp only [initBiBFS, Finset.mem_filter, Finset.mem_univ, true_and] at hx ht
    rw [hx] at ht
    cases ht⟩
  done_joint q h := by simp [initBiBFS] at h
  sQueue_sub x q hx := ⟨by simpa [initBiBFS] using hx, Nat.zero_le _⟩
  tQueue_sub x q hx := ⟨by simpa [initBiBFS] using hx, Nat.zero_le _⟩
  sFrontier q _ x _ hx _ _ := by simpa [initBiBFS] using hx
  tFrontier q _ _ y hy _ _ := by simpa [initBiBFS] using hy
  sCov q _ x d hd hw := by
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
    subst hd0
    cases hw
    simp [initBiBFS]
  tCov q _ x d hd hw := by
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
    subst hd0
    cases hw
    simp [initBiBFS]

/-- Intermediate invariant maintained during a forward wave at level `r`. -/
private structure FwdStepInv (G : Digraph V) (qs : Q → BatchQuery V) (st : MergedSplitState V Q)
    (r : ℕ) (origSSeen origSQueue : SplitVertex V → Finset Q) (origUndone : Finset Q)
    (bfs : BiBFSState V Q) (sNext : SplitVertex V → Finset Q) : Prop where
  src_seen : ∀ q, q ∈ bfs.sSeen (.outV (qs q).src) ∧ bfs.sLevel (.outV (qs q).src) q = 0 ∧
    bfs.pred (.outV (qs q).src) q = none
  tgt_seen : ∀ q, q ∈ bfs.tSeen (.inV (qs q).tgt) ∧ bfs.tLevel (.inV (qs q).tgt) q = 0 ∧
    bfs.succ (.inV (qs q).tgt) q = none
  sSeen_mono : ∀ x q, q ∈ origSSeen x → q ∈ bfs.sSeen x
  sLevel_le : ∀ x q, q ∈ bfs.sSeen x → bfs.sLevel x q ≤ r + 1
  sLevel_orig : ∀ x q, q ∈ origSSeen x → bfs.sLevel x q ≤ r
  tLevel_le : ∀ x q, q ∈ bfs.tSeen x → bfs.tLevel x q ≤ r
  pred_spec : ∀ x q, q ∈ bfs.sSeen x → x ≠ .outV (qs q).src →
    ∃ v, bfs.pred x q = some v ∧ q ∈ bfs.sSeen v ∧
      (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj v x ∧
      bfs.sLevel v q < bfs.sLevel x q
  succ_spec : ∀ x q, q ∈ bfs.tSeen x → x ≠ .inV (qs q).tgt →
    ∃ w, bfs.succ x q = some w ∧ q ∈ bfs.tSeen w ∧
      (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj x w ∧
      bfs.tLevel w q < bfs.tLevel x q
  undone_sub : bfs.undone ⊆ origUndone
  undone_disj : ∀ q ∈ bfs.undone, bfs.joint q = none ∧ ∀ x, q ∈ bfs.sSeen x → q ∉ bfs.tSeen x
  done_joint : ∀ q, q ∉ bfs.undone →
    ∃ m, bfs.joint q = some m ∧ q ∈ bfs.sSeen m ∧ q ∈ bfs.tSeen m ∧
      ∀ x, q ∈ bfs.sSeen x → q ∈ bfs.tSeen x → x = m
  sNext_sub : ∀ x q, q ∈ sNext x → q ∈ bfs.sSeen x ∧ bfs.sLevel x q ≤ r + 1
  sNext_new : ∀ x q, q ∈ bfs.undone → q ∈ bfs.sSeen x → q ∉ origSSeen x → q ∈ sNext x
  tQueue_sub : ∀ x q, q ∈ bfs.tQueue x → q ∈ bfs.tSeen x ∧ bfs.tLevel x q ≤ r
  tFrontier : ∀ q ∈ bfs.undone, ∀ x y, q ∈ bfs.tSeen y →
    (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj x y →
    q ∉ bfs.tSeen x → q ∈ bfs.tQueue y
  tCov : ∀ q ∈ bfs.undone, ∀ x d, d ≤ r →
    HasWalkLen (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj
      x (.inV (qs q).tgt) d → q ∈ bfs.tSeen x

private theorem forwardExpandEdge_inv {G : Digraph V} [DecidableRel G.Adj]
    {qs : Q → BatchQuery V} {st : MergedSplitState V Q} (hst : IsValidMergedState G qs st)
    {r : ℕ} {origSSeen origSQueue : SplitVertex V → Finset Q} {origUndone : Finset Q}
    (horigQ : ∀ x q, q ∈ origSQueue x → q ∈ origSSeen x)
    {bfs : BiBFSState V Q} {sNext : SplitVertex V → Finset Q}
    (hinv : FwdStepInv G qs st r origSSeen origSQueue origUndone bfs sNext)
    (v u : SplitVertex V) :
    let res := forwardExpandEdge G st r v (origSQueue v) u (bfs, sNext)
    FwdStepInv G qs st r origSSeen origSQueue origUndone res.1 res.2 ∧
    (∀ x q, q ∈ bfs.sSeen x → q ∈ res.1.sSeen x) ∧
    (res.1.undone ⊆ bfs.undone) ∧
    (∀ q ∈ res.1.undone, q ∈ origSQueue v →
      (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj v u →
      q ∈ res.1.sSeen u) := by
  dsimp only [forwardExpandEdge]
  set B := origSQueue v ∩ bfs.undone
  set B' := mergedOutNeighbors G st v B u
  set D := B' \ bfs.sSeen u
  set meet := D ∩ bfs.tSeen u
  have hD_prop : ∀ q ∈ D, q ∈ origSQueue v ∧ q ∈ bfs.undone ∧
      (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj v u ∧ q ∉ bfs.sSeen u := by
    intro q hq
    obtain ⟨hqB', hnot⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hqB, hadj⟩ := (mem_mergedOutNeighbors_iff hst v u B q).mp hqB'
    obtain ⟨hqQ, hqund⟩ := Finset.mem_inter.mp hqB
    exact ⟨hqQ, hqund, hadj, hnot⟩
  have hseen_mono : ∀ x q, q ∈ bfs.sSeen x →
      q ∈ (if x = u then bfs.sSeen u ∪ D else bfs.sSeen x) := by
    intro x q hx
    split_ifs with hxu
    · subst hxu; exact Finset.mem_union_left _ hx
    · exact hx
  have hund_sub : bfs.undone \ meet ⊆ bfs.undone := Finset.sdiff_subset
  refine ⟨?_, hseen_mono, hund_sub, ?_⟩
  · refine
      { src_seen := fun q => ⟨hseen_mono _ _ (hinv.src_seen q).1, ?_, ?_⟩
        tgt_seen := hinv.tgt_seen
        sSeen_mono := fun x q hx => hseen_mono x q (hinv.sSeen_mono x q hx)
        sLevel_le := fun x q hx => ?_
        sLevel_orig := fun x q hx => ?_
        tLevel_le := hinv.tLevel_le
        pred_spec := fun x q hx hne => ?_
        succ_spec := hinv.succ_spec
        undone_sub := hund_sub.trans hinv.undone_sub
        undone_disj := fun q hq => ?_
        done_joint := fun q hq => ?_
        sNext_sub := fun x q hx => ?_
        sNext_new := fun x q hqu hxs hnot => ?_
        tQueue_sub := hinv.tQueue_sub
        tFrontier := fun q hq => hinv.tFrontier q (hund_sub hq)
        tCov := fun q hq => hinv.tCov q (hund_sub hq) }
    · dsimp only
      split_ifs with h
      · exact absurd (h.1 ▸ (hinv.src_seen q).1) (hD_prop q h.2).2.2.2
      · exact (hinv.src_seen q).2.1
    · dsimp only
      split_ifs with h
      · exact absurd (h.1 ▸ (hinv.src_seen q).1) (hD_prop q h.2).2.2.2
      · exact (hinv.src_seen q).2.2
    · by_cases h : x = u ∧ q ∈ D
      · simp [h]
      · simp only [h, ↓reduceIte]
        have hx' : q ∈ bfs.sSeen x := by
          by_cases hxu : x = u
          · subst hxu
            simp only [↓reduceIte, Finset.mem_union] at hx
            exact hx.elim id fun hqD => absurd ⟨rfl, hqD⟩ h
          · simpa [hxu] using hx
        exact hinv.sLevel_le x q hx'
    · have hnotD : ¬ (x = u ∧ q ∈ D) := fun ⟨hxu, hqD⟩ =>
        (hD_prop q hqD).2.2.2 (hxu ▸ hinv.sSeen_mono x q hx)
      simp only [hnotD, ↓reduceIte]
      exact hinv.sLevel_orig x q hx
    · by_cases h : x = u ∧ q ∈ D
      · rcases h with ⟨rfl, hqD⟩
        obtain ⟨hqQ, _, hadj, hnot⟩ := hD_prop q hqD
        have hv_orig : q ∈ origSSeen v := horigQ v q hqQ
        have hv_seen : q ∈ bfs.sSeen v := hinv.sSeen_mono v q hv_orig
        have hvu : v ≠ x := fun hEq => hnot (hEq ▸ hv_seen)
        refine ⟨v, by simp [hqD], hseen_mono v q hv_seen, hadj, ?_⟩
        simp only [true_and, hqD, ↓reduceIte, hvu, false_and]
        exact Nat.lt_succ_of_le (hinv.sLevel_orig v q hv_orig)
      · have hx' : q ∈ bfs.sSeen x := by
          by_cases hxu : x = u
          · subst hxu
            simp only [↓reduceIte, Finset.mem_union] at hx
            exact hx.elim id fun hqD => absurd ⟨rfl, hqD⟩ h
          · simpa [hxu] using hx
        obtain ⟨w, hpred, hw_seen, hadj, hlt⟩ := hinv.pred_spec x q hx' hne
        have hnotw : ¬ (w = u ∧ q ∈ D) := fun ⟨hwu, hqD⟩ =>
          (hD_prop q hqD).2.2.2 (hwu ▸ hw_seen)
        refine ⟨w, by simp [h, hpred], hseen_mono w q hw_seen, hadj, ?_⟩
        simp only [h, hnotw, ↓reduceIte]
        exact hlt
    · obtain ⟨hqu, hnotm⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hjoint, hdisj⟩ := hinv.undone_disj q hqu
      refine ⟨by simp [hnotm, hjoint], fun x hx ht => ?_⟩
      by_cases hxu : x = u
      · subst hxu
        simp only [↓reduceIte, Finset.mem_union] at hx
        rcases hx with hx' | hqD
        · exact hdisj x hx' ht
        · exact hnotm (Finset.mem_inter.mpr ⟨hqD, ht⟩)
      · simp only [hxu, ↓reduceIte] at hx
        exact hdisj x hx ht
    · by_cases hqm : q ∈ meet
      · obtain ⟨hqD, hqt⟩ := Finset.mem_inter.mp hqm
        obtain ⟨_, hqund, _, _⟩ := hD_prop q hqD
        obtain ⟨_, hdisj⟩ := hinv.undone_disj q hqund
        refine ⟨u, by simp [hqm], by simp [hqD], hqt, fun x hx hxt => ?_⟩
        by_contra hxu
        simp only [hxu, ↓reduceIte] at hx
        exact hdisj x hx hxt
      · have hnotu : q ∉ bfs.undone := fun hu => hq (Finset.mem_sdiff.mpr ⟨hu, hqm⟩)
        have hnotD : q ∉ D := fun hqD => hnotu (hD_prop q hqD).2.1
        obtain ⟨m, hjm, hms, hmt, huniq⟩ := hinv.done_joint q hnotu
        refine ⟨m, by simp [hqm, hjm], hseen_mono m q hms, hmt, fun x hx hxt => ?_⟩
        have hx' : q ∈ bfs.sSeen x := by
          by_cases hxu : x = u
          · subst hxu
            simp only [↓reduceIte, Finset.mem_union] at hx
            exact hx.elim id fun hD => absurd hD hnotD
          · simpa [hxu] using hx
        exact huniq x hx' hxt
    · by_cases hxu : x = u
      · subst hxu
        simp only [↓reduceIte, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
        rcases hx with hx' | ⟨hqD, _⟩
        · obtain ⟨h1, h2⟩ := hinv.sNext_sub x q hx'
          have hnotD : q ∉ D := fun hqD => (hD_prop q hqD).2.2.2 h1
          exact ⟨Or.inl h1, by simp [hnotD, h2]⟩
        · exact ⟨Or.inr hqD, by simp [hqD]⟩
      · simp only [hxu, ↓reduceIte] at hx ⊢
        exact hinv.sNext_sub x q hx
    · obtain ⟨hqu', hnotm⟩ := Finset.mem_sdiff.mp hqu
      by_cases hxu : x = u
      · subst hxu
        simp only [↓reduceIte, Finset.mem_union] at hxs ⊢
        rcases hxs with hxs' | hqD
        · exact Or.inl (hinv.sNext_new x q hqu' hxs' hnot)
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hqD, hnotm⟩)
      · simp only [hxu, ↓reduceIte] at hxs ⊢
        exact hinv.sNext_new x q hqu' hxs hnot
  · intro q hq hqQ hadj
    obtain ⟨hqu, _⟩ := Finset.mem_sdiff.mp hq
    simp only [↓reduceIte, Finset.mem_union]
    by_cases hseen : q ∈ bfs.sSeen u
    · exact Or.inl hseen
    · refine Or.inr (Finset.mem_sdiff.mpr ⟨?_, hseen⟩)
      exact (mem_mergedOutNeighbors_iff hst v u B q).mpr ⟨Finset.mem_inter.mpr ⟨hqQ, hqu⟩, hadj⟩

private theorem forwardExpandFrontier_inv {G : Digraph V} [DecidableRel G.Adj]
    {qs : Q → BatchQuery V} {st : MergedSplitState V Q} (hst : IsValidMergedState G qs st)
    {r : ℕ} {origSSeen origSQueue : SplitVertex V → Finset Q} {origUndone : Finset Q}
    (horigQ : ∀ x q, q ∈ origSQueue x → q ∈ origSSeen x) (v : SplitVertex V) :
    ∀ (us : List (SplitVertex V)) (bfs : BiBFSState V Q) (sNext : SplitVertex V → Finset Q),
      FwdStepInv G qs st r origSSeen origSQueue origUndone bfs sNext →
      let res := forwardExpandFrontier G st us r v (origSQueue v) (bfs, sNext)
      FwdStepInv G qs st r origSSeen origSQueue origUndone res.1 res.2 ∧
      (∀ x q, q ∈ bfs.sSeen x → q ∈ res.1.sSeen x) ∧
      (res.1.undone ⊆ bfs.undone) ∧
      (∀ u ∈ us, ∀ q ∈ res.1.undone, q ∈ origSQueue v →
        (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj v u → q ∈ res.1.sSeen u)
  | [], bfs, sNext, hinv => ⟨hinv, fun _ _ h => h, Finset.Subset.rfl, fun _ h => by simp at h⟩
  | u :: rest, bfs, sNext, hinv => by
    obtain ⟨hinv1, hmono1, hund1, hcov1⟩ :=
      forwardExpandEdge_inv hst horigQ hinv v u
    set res1 := forwardExpandEdge G st r v (origSQueue v) u (bfs, sNext)
    obtain ⟨hinv2, hmono2, hund2, hcov2⟩ :=
      forwardExpandFrontier_inv hst horigQ v rest res1.1 res1.2 hinv1
    refine ⟨hinv2, fun x q hx => hmono2 x q (hmono1 x q hx), hund2.trans hund1, ?_⟩
    intro u' hu' q hq hqQ hadj
    rcases List.mem_cons.mp hu' with rfl | hu''
    · exact hmono2 u' q (hcov1 q (hund2 hq) hqQ hadj)
    · exact hcov2 u' hu'' q hq hqQ hadj

private theorem forwardWave_inv {G : Digraph V} [DecidableRel G.Adj]
    {qs : Q → BatchQuery V} {st : MergedSplitState V Q} (hst : IsValidMergedState G qs st)
    {verts : List V} (hverts : ∀ v, v ∈ verts) {r : ℕ} {bfs : BiBFSState V Q}
    (hinv : BiBFSInv G qs st r r bfs) :
    BiBFSInv G qs st (r + 1) r (forwardWave G st (splitNodes verts) r bfs) := by
  have horigQ : ∀ x q, q ∈ bfs.sQueue x → q ∈ bfs.sSeen x := fun x q h => (hinv.sQueue_sub x q h).1
  have hinit : FwdStepInv G qs st r bfs.sSeen bfs.sQueue bfs.undone bfs (fun _ => ∅) :=
    { src_seen := hinv.src_seen
      tgt_seen := hinv.tgt_seen
      sSeen_mono := fun _ _ h => h
      sLevel_le := fun x q hx => Nat.le_succ_of_le (hinv.sLevel_le x q hx)
      sLevel_orig := hinv.sLevel_le
      tLevel_le := hinv.tLevel_le
      pred_spec := hinv.pred_spec
      succ_spec := hinv.succ_spec
      undone_sub := Finset.Subset.rfl
      undone_disj := hinv.undone_disj
      done_joint := hinv.done_joint
      sNext_sub := fun _ _ h => by simp at h
      sNext_new := fun _ _ _ h1 h2 => absurd h1 h2
      tQueue_sub := hinv.tQueue_sub
      tFrontier := hinv.tFrontier
      tCov := hinv.tCov }
  have hfold : ∀ (vs : List (SplitVertex V)) (cur : BiBFSState V Q)
      (sNext : SplitVertex V → Finset Q),
      FwdStepInv G qs st r bfs.sSeen bfs.sQueue bfs.undone cur sNext →
      let res := vs.foldl (fun acc v =>
        forwardExpandFrontier G st (splitNodes verts) r v (bfs.sQueue v) acc) (cur, sNext)
      FwdStepInv G qs st r bfs.sSeen bfs.sQueue bfs.undone res.1 res.2 ∧
      (∀ x q, q ∈ cur.sSeen x → q ∈ res.1.sSeen x) ∧
      (res.1.undone ⊆ cur.undone) ∧
      (∀ v ∈ vs, ∀ u, ∀ q ∈ res.1.undone, q ∈ bfs.sQueue v →
        (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj v u →
        q ∈ res.1.sSeen u) := by
    intro vs
    induction vs with
    | nil =>
      intro cur sNext hc
      exact ⟨hc, fun _ _ h => h, Finset.Subset.rfl, fun _ h => by simp at h⟩
    | cons v rest ih =>
      intro cur sNext hc
      obtain ⟨h1, hm1, hu1, hc1⟩ :=
        forwardExpandFrontier_inv hst horigQ v (splitNodes verts) cur sNext hc
      set res1 := forwardExpandFrontier G st (splitNodes verts) r v (bfs.sQueue v) (cur, sNext)
      obtain ⟨h2, hm2, hu2, hc2⟩ := ih res1.1 res1.2 h1
      refine ⟨h2, fun x q hx => hm2 x q (hm1 x q hx), hu2.trans hu1, ?_⟩
      intro v' hv' u q hq hqQ hadj
      rcases List.mem_cons.mp hv' with rfl | hv''
      · exact hm2 u q (hc1 u (mem_splitNodes hverts u) q (hu2 hq) hqQ hadj)
      · exact hc2 v' hv'' u q hq hqQ hadj
  obtain ⟨hfin, _, _, hcov_all⟩ := hfold (splitNodes verts) bfs (fun _ => ∅) hinit
  unfold forwardWave
  refine
    { src_seen := hfin.src_seen
      tgt_seen := hfin.tgt_seen
      sLevel_le := hfin.sLevel_le
      tLevel_le := hfin.tLevel_le
      pred_spec := hfin.pred_spec
      succ_spec := hfin.succ_spec
      undone_disj := hfin.undone_disj
      done_joint := hfin.done_joint
      sQueue_sub := hfin.sNext_sub
      tQueue_sub := hfin.tQueue_sub
      sFrontier := fun q hq x y hx hadj hnoty => ?_
      tFrontier := hfin.tFrontier
      sCov := fun q hq x d hd hw => ?_
      tCov := hfin.tCov }
  · refine hfin.sNext_new x q hq hx fun hx0 => hnoty ?_
    by_cases hxq : q ∈ bfs.sQueue x
    · exact hcov_all x (mem_splitNodes hverts x) y q hq hxq hadj
    · by_contra hnoty'
      exact hxq (hinv.sFrontier q (hfin.undone_sub hq) x y hx0 hadj
        fun hy0 => hnoty' (hfin.sSeen_mono y q hy0))
  · cases hw with
    | zero => exact (hfin.src_seen q).1
    | step hw' hadj =>
      rename_i v d'
      have hv0 : q ∈ bfs.sSeen v := hinv.sCov q (hfin.undone_sub hq) v d' (by omega) hw'
      by_cases hx0 : q ∈ bfs.sSeen x
      · exact hfin.sSeen_mono x q hx0
      · have hvq : q ∈ bfs.sQueue v := hinv.sFrontier q (hfin.undone_sub hq) v x hv0 hadj hx0
        exact hcov_all v (mem_splitNodes hverts v) x q hq hvq hadj

/-- Intermediate invariant maintained during a backward wave at level `r` (after `forwardWave`
already advanced `rS` to `r + 1`). -/
private structure BwdStepInv (G : Digraph V) (qs : Q → BatchQuery V) (st : MergedSplitState V Q)
    (r : ℕ) (origTSeen origTQueue : SplitVertex V → Finset Q) (origUndone : Finset Q)
    (bfs : BiBFSState V Q) (tNext : SplitVertex V → Finset Q) : Prop where
  src_seen : ∀ q, q ∈ bfs.sSeen (.outV (qs q).src) ∧ bfs.sLevel (.outV (qs q).src) q = 0 ∧
    bfs.pred (.outV (qs q).src) q = none
  tgt_seen : ∀ q, q ∈ bfs.tSeen (.inV (qs q).tgt) ∧ bfs.tLevel (.inV (qs q).tgt) q = 0 ∧
    bfs.succ (.inV (qs q).tgt) q = none
  tSeen_mono : ∀ x q, q ∈ origTSeen x → q ∈ bfs.tSeen x
  sLevel_le : ∀ x q, q ∈ bfs.sSeen x → bfs.sLevel x q ≤ r + 1
  tLevel_le : ∀ x q, q ∈ bfs.tSeen x → bfs.tLevel x q ≤ r + 1
  tLevel_orig : ∀ x q, q ∈ origTSeen x → bfs.tLevel x q ≤ r
  pred_spec : ∀ x q, q ∈ bfs.sSeen x → x ≠ .outV (qs q).src →
    ∃ v, bfs.pred x q = some v ∧ q ∈ bfs.sSeen v ∧
      (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj v x ∧
      bfs.sLevel v q < bfs.sLevel x q
  succ_spec : ∀ x q, q ∈ bfs.tSeen x → x ≠ .inV (qs q).tgt →
    ∃ w, bfs.succ x q = some w ∧ q ∈ bfs.tSeen w ∧
      (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj x w ∧
      bfs.tLevel w q < bfs.tLevel x q
  undone_sub : bfs.undone ⊆ origUndone
  undone_disj : ∀ q ∈ bfs.undone, bfs.joint q = none ∧ ∀ x, q ∈ bfs.sSeen x → q ∉ bfs.tSeen x
  done_joint : ∀ q, q ∉ bfs.undone →
    ∃ m, bfs.joint q = some m ∧ q ∈ bfs.sSeen m ∧ q ∈ bfs.tSeen m ∧
      ∀ x, q ∈ bfs.sSeen x → q ∈ bfs.tSeen x → x = m
  tNext_sub : ∀ x q, q ∈ tNext x → q ∈ bfs.tSeen x ∧ bfs.tLevel x q ≤ r + 1
  tNext_new : ∀ x q, q ∈ bfs.undone → q ∈ bfs.tSeen x → q ∉ origTSeen x → q ∈ tNext x
  sQueue_sub : ∀ x q, q ∈ bfs.sQueue x → q ∈ bfs.sSeen x ∧ bfs.sLevel x q ≤ r + 1
  sFrontier : ∀ q ∈ bfs.undone, ∀ x y, q ∈ bfs.sSeen x →
    (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj x y →
    q ∉ bfs.sSeen y → q ∈ bfs.sQueue x
  sCov : ∀ q ∈ bfs.undone, ∀ x d, d ≤ r + 1 →
    HasWalkLen (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj
      (.outV (qs q).src) x d → q ∈ bfs.sSeen x

private theorem backwardExpandEdge_inv {G : Digraph V} [DecidableRel G.Adj]
    {qs : Q → BatchQuery V} {st : MergedSplitState V Q} (hst : IsValidMergedState G qs st)
    {r : ℕ} {origTSeen origTQueue : SplitVertex V → Finset Q} {origUndone : Finset Q}
    (horigQ : ∀ x q, q ∈ origTQueue x → q ∈ origTSeen x)
    {bfs : BiBFSState V Q} {tNext : SplitVertex V → Finset Q}
    (hinv : BwdStepInv G qs st r origTSeen origTQueue origUndone bfs tNext)
    (v u : SplitVertex V) :
    let res := backwardExpandEdge G st r v (origTQueue v) u (bfs, tNext)
    BwdStepInv G qs st r origTSeen origTQueue origUndone res.1 res.2 ∧
    (∀ x q, q ∈ bfs.tSeen x → q ∈ res.1.tSeen x) ∧
    (res.1.undone ⊆ bfs.undone) ∧
    (∀ q ∈ res.1.undone, q ∈ origTQueue v →
      (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj u v →
      q ∈ res.1.tSeen u) := by
  dsimp only [backwardExpandEdge]
  set B := origTQueue v ∩ bfs.undone
  set B' := mergedInNeighbors G st v B u
  set D := B' \ bfs.tSeen u
  set meet := D ∩ bfs.sSeen u
  have hD_prop : ∀ q ∈ D, q ∈ origTQueue v ∧ q ∈ bfs.undone ∧
      (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj u v ∧ q ∉ bfs.tSeen u := by
    intro q hq
    obtain ⟨hqB', hnot⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hqB, hadj⟩ := (mem_mergedInNeighbors_iff hst v u B q).mp hqB'
    obtain ⟨hqQ, hqund⟩ := Finset.mem_inter.mp hqB
    exact ⟨hqQ, hqund, hadj, hnot⟩
  have hseen_mono : ∀ x q, q ∈ bfs.tSeen x →
      q ∈ (if x = u then bfs.tSeen u ∪ D else bfs.tSeen x) := by
    intro x q hx
    split_ifs with hxu
    · subst hxu; exact Finset.mem_union_left _ hx
    · exact hx
  have hund_sub : bfs.undone \ meet ⊆ bfs.undone := Finset.sdiff_subset
  refine ⟨?_, hseen_mono, hund_sub, ?_⟩
  · refine
      { src_seen := hinv.src_seen
        tgt_seen := fun q => ⟨hseen_mono _ _ (hinv.tgt_seen q).1, ?_, ?_⟩
        tSeen_mono := fun x q hx => hseen_mono x q (hinv.tSeen_mono x q hx)
        sLevel_le := hinv.sLevel_le
        tLevel_le := fun x q hx => ?_
        tLevel_orig := fun x q hx => ?_
        pred_spec := hinv.pred_spec
        succ_spec := fun x q hx hne => ?_
        undone_sub := hund_sub.trans hinv.undone_sub
        undone_disj := fun q hq => ?_
        done_joint := fun q hq => ?_
        tNext_sub := fun x q hx => ?_
        tNext_new := fun x q hqu hxt hnot => ?_
        sQueue_sub := hinv.sQueue_sub
        sFrontier := fun q hq => hinv.sFrontier q (hund_sub hq)
        sCov := fun q hq => hinv.sCov q (hund_sub hq) }
    · dsimp only
      split_ifs with h
      · exact absurd (h.1 ▸ (hinv.tgt_seen q).1) (hD_prop q h.2).2.2.2
      · exact (hinv.tgt_seen q).2.1
    · dsimp only
      split_ifs with h
      · exact absurd (h.1 ▸ (hinv.tgt_seen q).1) (hD_prop q h.2).2.2.2
      · exact (hinv.tgt_seen q).2.2
    · by_cases h : x = u ∧ q ∈ D
      · simp [h]
      · simp only [h, ↓reduceIte]
        have hx' : q ∈ bfs.tSeen x := by
          by_cases hxu : x = u
          · subst hxu
            simp only [↓reduceIte, Finset.mem_union] at hx
            exact hx.elim id fun hqD => absurd ⟨rfl, hqD⟩ h
          · simpa [hxu] using hx
        exact hinv.tLevel_le x q hx'
    · have hnotD : ¬ (x = u ∧ q ∈ D) := fun ⟨hxu, hqD⟩ =>
        (hD_prop q hqD).2.2.2 (hxu ▸ hinv.tSeen_mono x q hx)
      simp only [hnotD, ↓reduceIte]
      exact hinv.tLevel_orig x q hx
    · by_cases h : x = u ∧ q ∈ D
      · rcases h with ⟨rfl, hqD⟩
        obtain ⟨hqQ, _, hadj, hnot⟩ := hD_prop q hqD
        have hv_orig : q ∈ origTSeen v := horigQ v q hqQ
        have hv_seen : q ∈ bfs.tSeen v := hinv.tSeen_mono v q hv_orig
        have hvu : v ≠ x := fun hEq => hnot (hEq ▸ hv_seen)
        refine ⟨v, by simp [hqD], hseen_mono v q hv_seen, hadj, ?_⟩
        simp only [true_and, hqD, ↓reduceIte, hvu, false_and]
        exact Nat.lt_succ_of_le (hinv.tLevel_orig v q hv_orig)
      · have hx' : q ∈ bfs.tSeen x := by
          by_cases hxu : x = u
          · subst hxu
            simp only [↓reduceIte, Finset.mem_union] at hx
            exact hx.elim id fun hqD => absurd ⟨rfl, hqD⟩ h
          · simpa [hxu] using hx
        obtain ⟨w, hsucc, hw_seen, hadj, hlt⟩ := hinv.succ_spec x q hx' hne
        have hnotw : ¬ (w = u ∧ q ∈ D) := fun ⟨hwu, hqD⟩ =>
          (hD_prop q hqD).2.2.2 (hwu ▸ hw_seen)
        refine ⟨w, by simp [h, hsucc], hseen_mono w q hw_seen, hadj, ?_⟩
        simp only [h, hnotw, ↓reduceIte]
        exact hlt
    · obtain ⟨hqu, hnotm⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hjoint, hdisj⟩ := hinv.undone_disj q hqu
      refine ⟨by simp [hnotm, hjoint], fun x hxs hxt => ?_⟩
      by_cases hxu : x = u
      · subst hxu
        simp only [↓reduceIte, Finset.mem_union] at hxt
        rcases hxt with hxt' | hqD
        · exact hdisj x hxs hxt'
        · exact hnotm (Finset.mem_inter.mpr ⟨hqD, hxs⟩)
      · simp only [hxu, ↓reduceIte] at hxt
        exact hdisj x hxs hxt
    · by_cases hqm : q ∈ meet
      · obtain ⟨hqD, hqs⟩ := Finset.mem_inter.mp hqm
        obtain ⟨_, hqund, _, _⟩ := hD_prop q hqD
        obtain ⟨_, hdisj⟩ := hinv.undone_disj q hqund
        refine ⟨u, by simp [hqm], hqs, by simp [hqD], fun x hxs hxt => ?_⟩
        by_contra hxu
        simp only [hxu, ↓reduceIte] at hxt
        exact hdisj x hxs hxt
      · have hnotu : q ∉ bfs.undone := fun hu => hq (Finset.mem_sdiff.mpr ⟨hu, hqm⟩)
        have hnotD : q ∉ D := fun hqD => hnotu (hD_prop q hqD).2.1
        obtain ⟨m, hjm, hms, hmt, huniq⟩ := hinv.done_joint q hnotu
        refine ⟨m, by simp [hqm, hjm], hms, hseen_mono m q hmt, fun x hxs hxt => ?_⟩
        have hxt' : q ∈ bfs.tSeen x := by
          by_cases hxu : x = u
          · subst hxu
            simp only [↓reduceIte, Finset.mem_union] at hxt
            exact hxt.elim id fun hD => absurd hD hnotD
          · simpa [hxu] using hxt
        exact huniq x hxs hxt'
    · by_cases hxu : x = u
      · subst hxu
        simp only [↓reduceIte, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
        rcases hx with hx' | ⟨hqD, _⟩
        · obtain ⟨h1, h2⟩ := hinv.tNext_sub x q hx'
          have hnotD : q ∉ D := fun hqD => (hD_prop q hqD).2.2.2 h1
          exact ⟨Or.inl h1, by simp [hnotD, h2]⟩
        · exact ⟨Or.inr hqD, by simp [hqD]⟩
      · simp only [hxu, ↓reduceIte] at hx ⊢
        exact hinv.tNext_sub x q hx
    · obtain ⟨hqu', hnotm⟩ := Finset.mem_sdiff.mp hqu
      by_cases hxu : x = u
      · subst hxu
        simp only [↓reduceIte, Finset.mem_union] at hxt ⊢
        rcases hxt with hxt' | hqD
        · exact Or.inl (hinv.tNext_new x q hqu' hxt' hnot)
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hqD, hnotm⟩)
      · simp only [hxu, ↓reduceIte] at hxt ⊢
        exact hinv.tNext_new x q hqu' hxt hnot
  · intro q hq hqQ hadj
    obtain ⟨hqu, _⟩ := Finset.mem_sdiff.mp hq
    simp only [↓reduceIte, Finset.mem_union]
    by_cases hseen : q ∈ bfs.tSeen u
    · exact Or.inl hseen
    · refine Or.inr (Finset.mem_sdiff.mpr ⟨?_, hseen⟩)
      exact (mem_mergedInNeighbors_iff hst v u B q).mpr ⟨Finset.mem_inter.mpr ⟨hqQ, hqu⟩, hadj⟩

private theorem backwardExpandFrontier_inv {G : Digraph V} [DecidableRel G.Adj]
    {qs : Q → BatchQuery V} {st : MergedSplitState V Q} (hst : IsValidMergedState G qs st)
    {r : ℕ} {origTSeen origTQueue : SplitVertex V → Finset Q} {origUndone : Finset Q}
    (horigQ : ∀ x q, q ∈ origTQueue x → q ∈ origTSeen x) (v : SplitVertex V) :
    ∀ (us : List (SplitVertex V)) (bfs : BiBFSState V Q) (tNext : SplitVertex V → Finset Q),
      BwdStepInv G qs st r origTSeen origTQueue origUndone bfs tNext →
      let res := backwardExpandFrontier G st us r v (origTQueue v) (bfs, tNext)
      BwdStepInv G qs st r origTSeen origTQueue origUndone res.1 res.2 ∧
      (∀ x q, q ∈ bfs.tSeen x → q ∈ res.1.tSeen x) ∧
      (res.1.undone ⊆ bfs.undone) ∧
      (∀ u ∈ us, ∀ q ∈ res.1.undone, q ∈ origTQueue v →
        (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj u v → q ∈ res.1.tSeen u)
  | [], bfs, tNext, hinv => ⟨hinv, fun _ _ h => h, Finset.Subset.rfl, fun _ h => by simp at h⟩
  | u :: rest, bfs, tNext, hinv => by
    obtain ⟨hinv1, hmono1, hund1, hcov1⟩ :=
      backwardExpandEdge_inv hst horigQ hinv v u
    set res1 := backwardExpandEdge G st r v (origTQueue v) u (bfs, tNext)
    obtain ⟨hinv2, hmono2, hund2, hcov2⟩ :=
      backwardExpandFrontier_inv hst horigQ v rest res1.1 res1.2 hinv1
    refine ⟨hinv2, fun x q hx => hmono2 x q (hmono1 x q hx), hund2.trans hund1, ?_⟩
    intro u' hu' q hq hqQ hadj
    rcases List.mem_cons.mp hu' with rfl | hu''
    · exact hmono2 u' q (hcov1 q (hund2 hq) hqQ hadj)
    · exact hcov2 u' hu'' q hq hqQ hadj

private theorem hasWalkLen_split_first {α : Type*} {r : α → α → Prop} {a c : α} {d : ℕ}
    (hw : HasWalkLen r a c (d + 1)) : ∃ b, r a b ∧ HasWalkLen r b c d := by
  generalize hk : d + 1 = k at hw
  induction hw generalizing d with
  | zero => omega
  | step hwx hxy ih =>
    rename_i x y m
    cases m with
    | zero =>
      cases hwx
      have hd0 : d = 0 := by omega
      subst hd0
      exact ⟨y, hxy, HasWalkLen.zero y⟩
    | succ m' =>
      have hm : m' + 1 = d := by omega
      obtain ⟨b, hab, hbx⟩ := ih (d := m') rfl
      exact ⟨b, hab, hm ▸ hbx.step hxy⟩

private theorem backwardWave_inv {G : Digraph V} [DecidableRel G.Adj]
    {qs : Q → BatchQuery V} {st : MergedSplitState V Q} (hst : IsValidMergedState G qs st)
    {verts : List V} (hverts : ∀ v, v ∈ verts) {r : ℕ} {bfs : BiBFSState V Q}
    (hinv : BiBFSInv G qs st (r + 1) r bfs) :
    BiBFSInv G qs st (r + 1) (r + 1) (backwardWave G st (splitNodes verts) r bfs) := by
  have horigQ : ∀ x q, q ∈ bfs.tQueue x → q ∈ bfs.tSeen x := fun x q h => (hinv.tQueue_sub x q h).1
  have hinit : BwdStepInv G qs st r bfs.tSeen bfs.tQueue bfs.undone bfs (fun _ => ∅) :=
    { src_seen := hinv.src_seen
      tgt_seen := hinv.tgt_seen
      tSeen_mono := fun _ _ h => h
      sLevel_le := hinv.sLevel_le
      tLevel_le := fun x q hx => Nat.le_succ_of_le (hinv.tLevel_le x q hx)
      tLevel_orig := hinv.tLevel_le
      pred_spec := hinv.pred_spec
      succ_spec := hinv.succ_spec
      undone_sub := Finset.Subset.rfl
      undone_disj := hinv.undone_disj
      done_joint := hinv.done_joint
      tNext_sub := fun _ _ h => by simp at h
      tNext_new := fun _ _ _ h1 h2 => absurd h1 h2
      sQueue_sub := hinv.sQueue_sub
      sFrontier := hinv.sFrontier
      sCov := hinv.sCov }
  have hfold : ∀ (vs : List (SplitVertex V)) (cur : BiBFSState V Q)
      (tNext : SplitVertex V → Finset Q),
      BwdStepInv G qs st r bfs.tSeen bfs.tQueue bfs.undone cur tNext →
      let res := vs.foldl (fun acc v =>
        backwardExpandFrontier G st (splitNodes verts) r v (bfs.tQueue v) acc) (cur, tNext)
      BwdStepInv G qs st r bfs.tSeen bfs.tQueue bfs.undone res.1 res.2 ∧
      (∀ x q, q ∈ cur.tSeen x → q ∈ res.1.tSeen x) ∧
      (res.1.undone ⊆ cur.undone) ∧
      (∀ v ∈ vs, ∀ u, ∀ q ∈ res.1.undone, q ∈ bfs.tQueue v →
        (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj u v →
        q ∈ res.1.tSeen u) := by
    intro vs
    induction vs with
    | nil =>
      intro cur tNext hc
      exact ⟨hc, fun _ _ h => h, Finset.Subset.rfl, fun _ h => by simp at h⟩
    | cons v rest ih =>
      intro cur tNext hc
      obtain ⟨h1, hm1, hu1, hc1⟩ :=
        backwardExpandFrontier_inv hst horigQ v (splitNodes verts) cur tNext hc
      set res1 := backwardExpandFrontier G st (splitNodes verts) r v (bfs.tQueue v) (cur, tNext)
      obtain ⟨h2, hm2, hu2, hc2⟩ := ih res1.1 res1.2 h1
      refine ⟨h2, fun x q hx => hm2 x q (hm1 x q hx), hu2.trans hu1, ?_⟩
      intro v' hv' u q hq hqQ hadj
      rcases List.mem_cons.mp hv' with rfl | hv''
      · exact hm2 u q (hc1 u (mem_splitNodes hverts u) q (hu2 hq) hqQ hadj)
      · exact hc2 v' hv'' u q hq hqQ hadj
  obtain ⟨hfin, _, _, hcov_all⟩ := hfold (splitNodes verts) bfs (fun _ => ∅) hinit
  unfold backwardWave
  refine
    { src_seen := hfin.src_seen
      tgt_seen := hfin.tgt_seen
      sLevel_le := hfin.sLevel_le
      tLevel_le := hfin.tLevel_le
      pred_spec := hfin.pred_spec
      succ_spec := hfin.succ_spec
      undone_disj := hfin.undone_disj
      done_joint := hfin.done_joint
      sQueue_sub := hfin.sQueue_sub
      tQueue_sub := hfin.tNext_sub
      sFrontier := hfin.sFrontier
      tFrontier := fun q hq x y hy hadj hnotx => ?_
      sCov := hfin.sCov
      tCov := fun q hq x d hd hw => ?_ }
  · refine hfin.tNext_new y q hq hy fun hy0 => hnotx ?_
    by_cases hyq : q ∈ bfs.tQueue y
    · exact hcov_all y (mem_splitNodes hverts y) x q hq hyq hadj
    · by_contra hnotx'
      exact hyq (hinv.tFrontier q (hfin.undone_sub hq) x y hy0 hadj
        fun hx0 => hnotx' (hfin.tSeen_mono x q hx0))
  · cases d with
    | zero =>
      cases hw
      exact (hfin.tgt_seen q).1
    | succ d' =>
      obtain ⟨b, hxb, hwb⟩ := hasWalkLen_split_first hw
      have hb0 : q ∈ bfs.tSeen b := hinv.tCov q (hfin.undone_sub hq) b d' (by omega) hwb
      by_cases hx0 : q ∈ bfs.tSeen x
      · exact hfin.tSeen_mono x q hx0
      · have hbq : q ∈ bfs.tQueue b := hinv.tFrontier q (hfin.undone_sub hq) x b hb0 hxb hx0
        exact hcov_all b (mem_splitNodes hverts b) x q hq hbq hxb

private theorem sharedBiBFSLoop_inv {G : Digraph V} [DecidableRel G.Adj]
    {qs : Q → BatchQuery V} {st : MergedSplitState V Q} (hst : IsValidMergedState G qs st)
    {verts : List V} (hverts : ∀ v, v ∈ verts) :
    ∀ (fuel level : ℕ) (bfs : BiBFSState V Q), BiBFSInv G qs st level level bfs →
      let res := sharedBiBFSLoop G st (splitNodes verts) fuel level bfs
      ∃ r, BiBFSInv G qs st r r res ∧
        (r = level + fuel ∨ biBFSActive (splitNodes verts) res = false)
  | 0, level, bfs, hinv => ⟨level, hinv, Or.inl (Nat.add_zero level).symm⟩
  | fuel + 1, level, bfs, hinv => by
    simp only [sharedBiBFSLoop]
    split_ifs with hact
    · have h1 := forwardWave_inv hst hverts hinv
      have h2 := backwardWave_inv hst hverts h1
      obtain ⟨r, hr, hcase⟩ :=
        sharedBiBFSLoop_inv hst hverts fuel (level + 1) _ h2
      refine ⟨r, hr, hcase.imp (fun h => by omega) id⟩
    · exact ⟨level, hinv, Or.inr (Bool.eq_false_iff.mpr hact)⟩

private theorem tracePredRev_spec {G : Digraph V} {qs : Q → BatchQuery V}
    {st : MergedSplitState V Q} {rS rT : ℕ} {bfs : BiBFSState V Q}
    (hinv : BiBFSInv G qs st rS rT bfs) (q : Q) :
    ∀ (k : ℕ) (x : SplitVertex V), q ∈ bfs.sSeen x → bfs.sLevel x q ≤ k →
      let l := tracePredRev bfs q k x
      l.Nodup ∧ l.head? = some x ∧ l.getLast? = some (.outV (qs q).src) ∧
      (∀ y ∈ l, q ∈ bfs.sSeen y ∧ bfs.sLevel y q ≤ bfs.sLevel x q) ∧
      l.IsChain (fun a b => (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj b a)
  | 0, x, hx, hlev => by
    have hxeq : x = .outV (qs q).src := by
      by_contra hne
      obtain ⟨v, _, _, _, hlt⟩ := hinv.pred_spec x q hx hne
      omega
    subst hxeq
    refine ⟨List.nodup_singleton _, rfl, rfl, fun y hy => ?_, List.isChain_singleton _⟩
    simp only [tracePredRev, List.mem_singleton] at hy
    subst hy
    exact ⟨hx, le_rfl⟩
  | k + 1, x, hx, hlev => by
    by_cases hxs : x = .outV (qs q).src
    · subst hxs
      have hnone : bfs.pred (.outV (qs q).src) q = none := (hinv.src_seen q).2.2
      simp only [tracePredRev, hnone]
      refine ⟨List.nodup_singleton _, rfl, rfl, fun y hy => ?_, List.isChain_singleton _⟩
      simp only [List.mem_singleton] at hy
      subst hy
      exact ⟨hx, le_rfl⟩
    · obtain ⟨v, hpred, hv_seen, hadj, hlt⟩ := hinv.pred_spec x q hx hxs
      obtain ⟨ih_nd, ih_head, ih_last, ih_mem, ih_ch⟩ :=
        tracePredRev_spec hinv q k v hv_seen (by omega)
      have hne_tail : tracePredRev bfs q k v ≠ [] := by
        intro hEq; rw [hEq] at ih_head; simp at ih_head
      simp only [tracePredRev, hpred]
      refine ⟨List.nodup_cons.mpr ⟨fun hxm => ?_, ih_nd⟩, rfl, ?_, ?_, ?_⟩
      · have := (ih_mem x hxm).2
        omega
      · rw [List.getLast?_cons_of_ne_nil hne_tail]
        exact ih_last
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨hx, le_rfl⟩
        · exact ⟨(ih_mem y hy').1, le_trans (ih_mem y hy').2 (le_of_lt hlt)⟩
      · rcases htr : tracePredRev bfs q k v with _ | ⟨a, rest⟩
        · exact absurd htr hne_tail
        · have hav : a = v := by
            rw [htr] at ih_head
            exact Option.some.inj ih_head
          subst hav
          rw [htr] at ih_ch
          exact List.isChain_cons_cons.mpr ⟨hadj, ih_ch⟩

private theorem traceSucc_spec {G : Digraph V} {qs : Q → BatchQuery V}
    {st : MergedSplitState V Q} {rS rT : ℕ} {bfs : BiBFSState V Q}
    (hinv : BiBFSInv G qs st rS rT bfs) (q : Q) :
    ∀ (k : ℕ) (x : SplitVertex V), q ∈ bfs.tSeen x → bfs.tLevel x q ≤ k →
      let l := traceSucc bfs q k x
      l.Nodup ∧ l.head? = some x ∧ l.getLast? = some (.inV (qs q).tgt) ∧
      (∀ y ∈ l, q ∈ bfs.tSeen y ∧ bfs.tLevel y q ≤ bfs.tLevel x q) ∧
      l.IsChain (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj
  | 0, x, hx, hlev => by
    have hxeq : x = .inV (qs q).tgt := by
      by_contra hne
      obtain ⟨w, _, _, _, hlt⟩ := hinv.succ_spec x q hx hne
      omega
    subst hxeq
    refine ⟨List.nodup_singleton _, rfl, rfl, fun y hy => ?_, List.isChain_singleton _⟩
    simp only [traceSucc, List.mem_singleton] at hy
    subst hy
    exact ⟨hx, le_rfl⟩
  | k + 1, x, hx, hlev => by
    by_cases hxt : x = .inV (qs q).tgt
    · subst hxt
      have hnone : bfs.succ (.inV (qs q).tgt) q = none := (hinv.tgt_seen q).2.2
      simp only [traceSucc, hnone]
      refine ⟨List.nodup_singleton _, rfl, rfl, fun y hy => ?_, List.isChain_singleton _⟩
      simp only [List.mem_singleton] at hy
      subst hy
      exact ⟨hx, le_rfl⟩
    · obtain ⟨w, hsucc, hw_seen, hadj, hlt⟩ := hinv.succ_spec x q hx hxt
      obtain ⟨ih_nd, ih_head, ih_last, ih_mem, ih_ch⟩ :=
        traceSucc_spec hinv q k w hw_seen (by omega)
      have hne_tail : traceSucc bfs q k w ≠ [] := by
        intro hEq; rw [hEq] at ih_head; simp at ih_head
      simp only [traceSucc, hsucc]
      refine ⟨List.nodup_cons.mpr ⟨fun hxm => ?_, ih_nd⟩, rfl, ?_, ?_, ?_⟩
      · have := (ih_mem x hxm).2
        omega
      · rw [List.getLast?_cons_of_ne_nil hne_tail]
        exact ih_last
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨hx, le_rfl⟩
        · exact ⟨(ih_mem y hy').1, le_trans (ih_mem y hy').2 (le_of_lt hlt)⟩
      · rcases htr : traceSucc bfs q k w with _ | ⟨a, rest⟩
        · exact absurd htr hne_tail
        · have haw : a = w := by
            rw [htr] at ih_head
            exact Option.some.inj ih_head
          subst haw
          rw [htr] at ih_ch
          exact List.isChain_cons_cons.mpr ⟨hadj, ih_ch⟩

private theorem isChain_reverse_iff {α : Type*} {r : α → α → Prop} {l : List α} :
    l.reverse.IsChain r ↔ l.IsChain (fun a b => r b a) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rcases rest with _ | ⟨b, rest'⟩
    · simp
    · rw [List.reverse_cons, List.isChain_cons_cons, List.isChain_append, ih]
      have hlast : (b :: rest').reverse.getLast? = some b := by
        rw [List.getLast?_reverse, List.head?_cons]
      constructor
      · intro ⟨h1, _, h3⟩
        exact ⟨h3 b (by simp) a rfl, h1⟩
      · intro ⟨hab, h1⟩
        refine ⟨h1, List.isChain_singleton a, fun x hx y hy => ?_⟩
        rw [hlast] at hx
        simp only [Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx; subst hy
        exact hab

private theorem reconstructPath_sound_of_inv {G : Digraph V} {qs : Q → BatchQuery V}
    {st : MergedSplitState V Q} {rS rT : ℕ} {bfs : BiBFSState V Q}
    (hinv : BiBFSInv G qs st rS rT bfs) {q : Q} {π : List (SplitVertex V)}
    (hrec : reconstructPath bfs q = some π) :
    (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).IsDipath
      (.outV (qs q).src) (.inV (qs q).tgt) π := by
  unfold reconstructPath at hrec
  cases hjm : bfs.joint q with
  | none => rw [hjm] at hrec; simp at hrec
  | some m =>
    rw [hjm] at hrec
    have hπ : π = (tracePredRev bfs q (bfs.sLevel m q) m).reverse ++
        (traceSucc bfs q (bfs.tLevel m q) m).tail := (Option.some.inj hrec).symm
    subst hπ
    have hnotu : q ∉ bfs.undone := fun hu => by
      have hnone := (hinv.undone_disj q hu).1
      rw [hjm] at hnone
      simp at hnone
    obtain ⟨m', hjm', hms, hmt, huniq⟩ := hinv.done_joint q hnotu
    have hmm : m' = m := Option.some.inj (hjm'.symm.trans hjm)
    rw [hmm] at hms hmt huniq
    obtain ⟨hnd1, hh1, hl1, hmem1, hch1⟩ := tracePredRev_spec hinv q (bfs.sLevel m q) m hms le_rfl
    obtain ⟨hnd2, hh2, hl2, hmem2, hch2⟩ := traceSucc_spec hinv q (bfs.tLevel m q) m hmt le_rfl
    set fwd := (tracePredRev bfs q (bfs.sLevel m q) m).reverse
    set bwd := traceSucc bfs q (bfs.tLevel m q) m
    rcases hbwd : bwd with _ | ⟨b0, btail⟩
    · rw [hbwd] at hh2; simp at hh2
    · have hb0 : b0 = m := by rw [hbwd] at hh2; exact Option.some.inj hh2
      rw [hb0] at hbwd
      rw [hbwd] at hnd2 hl2 hmem2 hch2
      obtain ⟨hm_not_btail, hnd_btail⟩ := List.nodup_cons.mp hnd2
      have hfwd_nd : fwd.Nodup := List.nodup_reverse.mpr hnd1
      have hfwd_head : fwd.head? = some (.outV (qs q).src) := by
        simp [fwd, List.head?_reverse, hl1]
      have hfwd_last : fwd.getLast? = some m := by
        simp [fwd, List.getLast?_reverse, hh1]
      have hfwd_ne : fwd ≠ [] := by
        intro hEq; rw [hEq] at hfwd_head; simp at hfwd_head
      have hfwd_ch : fwd.IsChain (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj :=
        isChain_reverse_iff.mpr hch1
      have hdisj : ∀ x ∈ fwd, ∀ y ∈ btail, x ≠ y := by
        intro x hxf y hyb hxy
        subst hxy
        have hxs : q ∈ bfs.sSeen x := (hmem1 x (List.mem_reverse.mp hxf)).1
        have hxt : q ∈ bfs.tSeen x := (hmem2 x (List.mem_cons_of_mem _ hyb)).1
        exact hm_not_btail (huniq x hxs hxt ▸ hyb)
      rw [List.tail_cons]
      refine ⟨List.nodup_append.mpr ⟨hfwd_nd, hnd_btail, hdisj⟩, ?_, ?_, ?_⟩
      · rw [List.head?_append_of_ne_nil _ hfwd_ne]
        exact hfwd_head
      · rcases hbt : btail with _ | ⟨b1, brest⟩
        · simp only [List.append_nil]
          have hmt_eq : m = .inV (qs q).tgt := by
            rw [hbt] at hl2
            exact Option.some.inj hl2
          rw [hfwd_last, hmt_eq]
        · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          rw [hbt] at hl2
          simpa using hl2
      · rw [List.isChain_append]
        refine ⟨hfwd_ch, ?_, fun x hx y hy => ?_⟩
        · rcases hbt : btail with _ | ⟨b1, brest⟩
          · simp
          · rw [hbt, List.isChain_cons_cons] at hch2
            exact hch2.2
        · rw [hfwd_last] at hx
          simp only [Option.mem_def, Option.some.injEq] at hx
          subst hx
          rcases hbt : btail with _ | ⟨b1, brest⟩
          · rw [hbt] at hy; simp at hy
          · rw [hbt] at hy hch2
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            subst hy
            exact (List.isChain_cons_cons.mp hch2).1

private theorem active_of_undone_and_dipath {G : Digraph V} {qs : Q → BatchQuery V}
    {st : MergedSplitState V Q} {r : ℕ} {bfs : BiBFSState V Q}
    (hinv : BiBFSInv G qs st r r bfs) {verts : List V} (hverts : ∀ v, v ∈ verts)
    {q : Q} (hqu : q ∈ bfs.undone) {π : List (SplitVertex V)}
    (hπ : (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).IsDipath
      (.outV (qs q).src) (.inV (qs q).tgt) π) :
    biBFSActive (splitNodes verts) bfs = true := by
  have h1 : bfs.undone.Nonempty := ⟨q, hqu⟩
  have hdisj := (hinv.undone_disj q hqu).2
  have hnot_s_tgt : q ∉ bfs.sSeen (.inV (qs q).tgt) :=
    fun h => hdisj _ h (hinv.tgt_seen q).1
  have hnot_t_src : q ∉ bfs.tSeen (.outV (qs q).src) :=
    hdisj _ (hinv.src_seen q).1
  obtain ⟨e1, he1, he1s, he1n⟩ := exists_mem_pathArcs_boundary (fun x => q ∈ bfs.sSeen x)
    hπ.2.1 hπ.2.2.1 (hinv.src_seen q).1 hnot_s_tgt
  have hadj1 := (forall_mem_pathArcs_iff_isChain.mpr hπ.2.2.2) e1 he1
  have hq_sQ : q ∈ bfs.sQueue e1.1 := hinv.sFrontier q hqu e1.1 e1.2 he1s hadj1 he1n
  have h2 : (splitNodes verts).any (fun x => decide (bfs.sQueue x).Nonempty) = true :=
    List.any_eq_true.mpr ⟨e1.1, mem_splitNodes hverts e1.1, decide_eq_true ⟨q, hq_sQ⟩⟩
  obtain ⟨e2, he2, he2n, he2t⟩ := exists_mem_pathArcs_boundary (fun x => q ∉ bfs.tSeen x)
    hπ.2.1 hπ.2.2.1 hnot_t_src (not_not.mpr (hinv.tgt_seen q).1)
  have hadj2 := (forall_mem_pathArcs_iff_isChain.mpr hπ.2.2.2) e2 he2
  have hq_tQ : q ∈ bfs.tQueue e2.2 :=
    hinv.tFrontier q hqu e2.1 e2.2 (not_not.mp he2t) hadj2 he2n
  have h3 : (splitNodes verts).any (fun x => decide (bfs.tQueue x).Nonempty) = true :=
    List.any_eq_true.mpr ⟨e2.2, mem_splitNodes hverts e2.2, decide_eq_true ⟨q, hq_tQ⟩⟩
  simp [biBFSActive, h1, h2, h3]

private theorem not_undone_of_full_waves {G : Digraph V} {qs : Q → BatchQuery V}
    {st : MergedSplitState V Q} {r : ℕ} {bfs : BiBFSState V Q}
    (hinv : BiBFSInv G qs st r r bfs) (hr : Fintype.card V ≤ r) {q : Q}
    {π : List (SplitVertex V)}
    (hπ : (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).IsDipath
      (.outV (qs q).src) (.inV (qs q).tgt) π) :
    q ∉ bfs.undone := by
  intro hqu
  have hlen_le : π.length ≤ 2 * Fintype.card V := by
    rw [← card_splitVertex]
    exact hπ.1.length_le_card
  have hlen_pos : 0 < π.length := by
    rcases π with _ | ⟨_, _⟩
    · have hhead := hπ.2.1; simp at hhead
    · simp
  let m : ℕ := min r (π.length - 1)
  have hm_lt : m < π.length := by omega
  let mid : SplitVertex V := π[m]'hm_lt
  have hpref : (π.take (m + 1)).head? = some (.outV (qs q).src) ∧
      (π.take (m + 1)).getLast? = some mid ∧
      (π.take (m + 1)).IsChain (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj ∧
      (π.take (m + 1)).length = m + 1 := by
    refine ⟨?_, ?_, hπ.2.2.2.take _, List.length_take_of_le (by omega)⟩
    · rw [List.head?_take]
      simp [hπ.2.1]
    · rw [List.getLast?_eq_getElem?]
      simp only [List.length_take_of_le (show m + 1 ≤ π.length by omega), Nat.add_sub_cancel,
        List.getElem?_take_of_lt (Nat.lt_succ_self m), List.getElem?_eq_getElem hm_lt]
      rfl
  have hw1 : HasWalkLen (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj
      (.outV (qs q).src) mid m := by
    have h := hasWalkLen_of_list hpref.1 hpref.2.1 hpref.2.2.1
    rw [hpref.2.2.2] at h
    simpa using h
  have hsuff : (π.drop m).head? = some mid ∧
      (π.drop m).getLast? = some (.inV (qs q).tgt) ∧
      (π.drop m).IsChain (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj ∧
      (π.drop m).length = π.length - m := by
    refine ⟨?_, ?_, hπ.2.2.2.drop _, List.length_drop⟩
    · rw [List.head?_drop, List.getElem?_eq_getElem hm_lt]
    · rw [List.getLast?_drop]
      simp [show ¬ π.length ≤ m by omega, hπ.2.2.1]
  have hw2 : HasWalkLen (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).Adj
      mid (.inV (qs q).tgt) (π.length - 1 - m) := by
    have h := hasWalkLen_of_list hsuff.1 hsuff.2.1 hsuff.2.2.1
    rw [hsuff.2.2.2] at h
    have hsub : π.length - m - 1 = π.length - 1 - m := by omega
    rwa [hsub] at h
  have hm_le : m ≤ r := Nat.min_le_left _ _
  have hrem_le : π.length - 1 - m ≤ r := by omega
  have hms : q ∈ bfs.sSeen mid := hinv.sCov q hqu mid m hm_le hw1
  have hmt : q ∈ bfs.tSeen mid := hinv.tCov q hqu mid (π.length - 1 - m) hrem_le hw2
  exact (hinv.undone_disj q hqu).2 mid hms hmt

/-- **Combined bidirectional BFS soundness** (Section 5.2, Algorithm 1,
`main.tex:385-396, 610-642`): whenever
`reconstructPath (sharedBiBFSOfList verts G qs st) q = some π`, `π` is a genuine simple
`outV (qs q).src`–`inV (qs q).tgt` augmenting path in query `q`'s split-graph. -/
theorem sharedBiBFSOfList_sound [Fintype Q] {G : Digraph V} [DecidableRel G.Adj]
    {qs : Q → BatchQuery V} {st : MergedSplitState V Q} (hst : IsValidMergedState G qs st)
    {verts : List V} (hverts : ∀ v, v ∈ verts) {q : Q} {π : List (SplitVertex V)}
    (hrec : reconstructPath (sharedBiBFSOfList verts G qs st) q = some π) :
    (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).IsDipath
      (.outV (qs q).src) (.inV (qs q).tgt) π := by
  obtain ⟨r, hr, _⟩ := sharedBiBFSLoop_inv hst hverts verts.length 0 (initBiBFS qs)
    (biBFSInv_init G qs st)
  exact reconstructPath_sound_of_inv hr hrec

/-- **Combined bidirectional BFS completeness**: if query `q` admits an augmenting path in its
individual split-graph, then `sharedBiBFSOfList` is guaranteed to find a meeting vertex and
reconstruct a valid augmenting path for `q`. -/
theorem sharedBiBFSOfList_complete [Fintype Q] {G : Digraph V} [DecidableRel G.Adj]
    {qs : Q → BatchQuery V} {st : MergedSplitState V Q} (hst : IsValidMergedState G qs st)
    {verts : List V} (hverts : ∀ v, v ∈ verts) {q : Q} {π : List (SplitVertex V)}
    (hπ : (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).IsDipath
      (.outV (qs q).src) (.inV (qs q).tgt) π) :
    (reconstructPath (sharedBiBFSOfList verts G qs st) q).isSome := by
  obtain ⟨r, hr, hterm⟩ := sharedBiBFSLoop_inv hst hverts verts.length 0 (initBiBFS qs)
    (biBFSInv_init G qs st)
  have hnotu : q ∉ (sharedBiBFSOfList verts G qs st).undone := by
    rcases hterm with hr_eq | hstop
    · have hcard : Fintype.card V ≤ verts.length := by
        have hsub : (Finset.univ : Finset V) ⊆ verts.toFinset := fun v _ =>
          List.mem_toFinset.mpr (hverts v)
        exact (Finset.card_le_card hsub).trans (List.toFinset_card_le verts)
      exact not_undone_of_full_waves hr (by omega) hπ
    · intro hqu
      have hact := active_of_undone_and_dipath hr hverts hqu hπ
      rw [hstop] at hact
      cases hact
  obtain ⟨m, hjm, _, _, _⟩ := hr.done_joint q hnotu
  unfold sharedBiBFSOfList
  simp [reconstructPath, hjm]

/-- **Batch-sharing equivalence**: combined bidirectional BFS over the merged split-graph
succeeds for query `q` if and only if query `q`'s individual split-graph admits an augmenting
path. -/
theorem sharedBiBFSOfList_isSome_iff [Fintype Q] {G : Digraph V} [DecidableRel G.Adj]
    {qs : Q → BatchQuery V} {st : MergedSplitState V Q} (hst : IsValidMergedState G qs st)
    {verts : List V} (hverts : ∀ v, v ∈ verts) (q : Q) :
    (reconstructPath (sharedBiBFSOfList verts G qs st) q).isSome ↔
      ∃ π, (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).IsDipath
        (.outV (qs q).src) (.inV (qs q).tgt) π := by
  constructor
  · intro h
    cases hrec : reconstructPath (sharedBiBFSOfList verts G qs st) q with
    | none => rw [hrec] at h; simp at h
    | some π => exact ⟨π, sharedBiBFSOfList_sound hst hverts hrec⟩
  · rintro ⟨π, hπ⟩
    exact sharedBiBFSOfList_complete hst hverts hπ

end BiBFSProofs

section ShareDPAlgorithm

variable {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]

/-- One iteration of the outer loop of `ShareDP` (Algorithm 1, `main.tex:608-644`): execute
combined bidirectional BFS on `st`, reconstruct augmenting paths for all completed queries, and
update the merged split-graph via batched edge cancellation. -/
@[expose] def shareDPIterOfList (verts : List V) (G : Digraph V) [DecidableRel G.Adj]
    (qs : Q → BatchQuery V) (st : MergedSplitState V Q) : MergedSplitState V Q :=
  let bfs := sharedBiBFSOfList verts G qs st
  let paths := fun q => reconstructPath bfs q
  batchAugmentOfList verts st paths

/-- State of the merged split-graph after `i` iterations of `ShareDP`
(Algorithm 1, `main.tex:607-644`). -/
@[expose] def shareDPStateOfList (verts : List V) (G : Digraph V) [DecidableRel G.Adj]
    (qs : Q → BatchQuery V) : ℕ → MergedSplitState V Q
  | 0 => initMergedState qs
  | i + 1 => shareDPIterOfList verts G qs (shareDPStateOfList verts G qs i)

/-- Complete computable `ShareDP` algorithm over an explicit vertex enumeration `verts`
(Algorithm 1, `main.tex:601-647`): run `k` iterations of combined bidirectional BFS and batched
edge-cancellation updates, then extract disjoint paths for every query `q` from `isS` and
`nexthops`. -/
@[expose] def shareDPOfList (verts : List V) (G : Digraph V) [DecidableRel G.Adj]
    (qs : Q → BatchQuery V) (k : ℕ) : Q → List (List V) :=
  let finalSt := shareDPStateOfList verts G qs k
  fun q => extractPathsOfList verts (queryEdges finalSt q) (qs q).src (qs q).tgt

/-- Polymorphic `ShareDP` algorithm over any finite vertex type `[Fintype V]`
(Algorithm 1, `main.tex:601-647`). -/
noncomputable def shareDP (G : Digraph V) [DecidableRel G.Adj] (qs : Q → BatchQuery V)
    (k : ℕ) : Q → List (List V) :=
  shareDPOfList Finset.univ.toList G qs k

/-- Inductive invariant of `shareDPStateOfList` across all `k` iterations. -/
theorem shareDPStateOfList_spec {G : Digraph V} [DecidableRel G.Adj] {qs : Q → BatchQuery V}
    (hqs : ∀ q, (qs q).src ≠ (qs q).tgt) {verts : List V} (hverts : ∀ v, v ∈ verts) :
    ∀ k : ℕ,
      let st := shareDPStateOfList verts G qs k
      IsValidMergedState G qs st ∧
      ∀ q : Q,
        flowValue (qs q).src (queryEdges st q) ≤ k ∧
        ∀ m ≤ k, m ≤ flowValue (qs q).src (queryEdges st q) ↔
          HasKDisjointPaths G (qs q).src (qs q).tgt m
  | 0 => by
    dsimp only [shareDPStateOfList]
    refine ⟨isValidMergedState_init G qs, fun q =>
      ⟨by rw [flowValue_initMergedState], fun m hm => ?_⟩⟩
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    rw [flowValue_initMergedState]
    refine ⟨fun _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      fun _ => le_rfl⟩
  | k + 1 => by
    obtain ⟨hst, hq_ih⟩ := shareDPStateOfList_spec (G := G) hqs hverts k
    set st := shareDPStateOfList verts G qs k
    set bfs := sharedBiBFSOfList verts G qs st
    have hpaths : ∀ q π, reconstructPath bfs q = some π →
        (fullSplitDigraph G (qs q).src (qs q).tgt (queryEdges st q)).IsDipath
          (.outV (qs q).src) (.inV (qs q).tgt) π :=
      fun q π hrec => sharedBiBFSOfList_sound hst hverts hrec
    obtain ⟨hst', hupd⟩ := batchAugmentOfList_spec hst hverts hpaths
    refine ⟨hst', fun q => ?_⟩
    obtain ⟨hle_k, hiff_k⟩ := hq_ih q
    have hq_upd := hupd q
    set r := flowValue (qs q).src (queryEdges st q)
    cases hrec : reconstructPath bfs q with
    | some π =>
      rw [hrec] at hq_upd
      have hr' : flowValue (qs q).src (queryEdges (shareDPStateOfList verts G qs (k + 1)) q) =
          r + 1 := hq_upd.2
      have hhas_succ : HasKDisjointPaths G (qs q).src (qs q).tgt (r + 1) :=
        (exists_fullSplitDigraph_dipath_iff_hasKDisjointPaths_succ (hqs q) (hst.query_flow q)).mp
          ⟨π, hpaths q π hrec⟩
      have hr_eq : r = k := by
        by_contra hne
        have hlt : r + 1 ≤ k := by omega
        have hle := (hiff_k (r + 1) hlt).mpr hhas_succ
        omega
      refine ⟨by omega, fun m hm => ?_⟩
      rw [hr', hr_eq]
      exact ⟨fun _ => hasKDisjointPaths_of_le hm (hr_eq ▸ hhas_succ), fun _ => hm⟩
    | none =>
      rw [hrec] at hq_upd
      have hr' : flowValue (qs q).src (queryEdges (shareDPStateOfList verts G qs (k + 1)) q) = r :=
        hq_upd.2
      have hno_succ : ¬ HasKDisjointPaths G (qs q).src (qs q).tgt (r + 1) := by
        intro hhas
        obtain ⟨π, hπ⟩ :=
          (exists_fullSplitDigraph_dipath_iff_hasKDisjointPaths_succ (hqs q) (hst.query_flow q)).mpr
            hhas
        have hsome := sharedBiBFSOfList_complete hst hverts hπ
        rw [hrec] at hsome
        simp at hsome
      refine ⟨by omega, fun m hm => ?_⟩
      rw [hr']
      constructor
      · intro hmr
        exact (hiff_k m (hmr.trans hle_k)).mp hmr
      · intro hhas
        by_contra hlt
        have hle_succ : r + 1 ≤ m := by omega
        exact hno_succ (hasKDisjointPaths_of_le hle_succ hhas)

/-- **End-to-end correctness and completeness of computable `shareDPOfList`**
(Algorithm 1, `main.tex:601-647`): for any finite directed graph `G`, exhaustive vertex
enumeration `verts`, parameter `k`, and query batch `qs` with distinct source/target pairs,
`shareDPOfList verts G qs k` satisfies `IsBatchKDPResult G k qs`. -/
theorem shareDPOfList_satisfies_batchKDP {G : Digraph V} [DecidableRel G.Adj]
    {qs : Q → BatchQuery V} (hqs : ∀ q, (qs q).src ≠ (qs q).tgt) {verts : List V}
    (hverts : ∀ v, v ∈ verts) (k : ℕ) :
    IsBatchKDPResult G k qs (shareDPOfList verts G qs k) := by
  obtain ⟨hst, hspec⟩ := shareDPStateOfList_spec (G := G) hqs hverts k
  intro q
  obtain ⟨hle, hiff⟩ := hspec q
  have hlen : (shareDPOfList verts G qs k q).length =
      flowValue (qs q).src (queryEdges (shareDPStateOfList verts G qs k) q) :=
    extractPathsOfList_length hverts _ (qs q).src (qs q).tgt
  refine ⟨extractPathsOfList_isKDisjointPaths (hst.query_flow q) hverts, hlen ▸ hle,
    fun m hm => hlen ▸ hiff m hm⟩

/-- **End-to-end correctness and completeness of `ShareDP`** (Algorithm 1, `main.tex:601-647`):
for any finite directed graph `G`, parameter `k`, and batch of queries `qs` with distinct
source/target vertices, `shareDP G qs k` satisfies `IsBatchKDPResult G k qs`. -/
theorem shareDP_satisfies_batchKDP {G : Digraph V} [DecidableRel G.Adj]
    {qs : Q → BatchQuery V} (hqs : ∀ q, (qs q).src ≠ (qs q).tgt) (k : ℕ) :
    IsBatchKDPResult G k qs (shareDP G qs k) :=
  shareDPOfList_satisfies_batchKDP hqs (fun v => Finset.mem_toList.mpr (Finset.mem_univ v)) k

/-- **Soundness of `ShareDP`**: for every query `q`, `shareDP G qs k q` returns a list of
distinct, pairwise internally vertex-disjoint (and arc-disjoint) simple directed
`(qs q).src`–`(qs q).tgt` paths in `G` of length at most `k`. -/
theorem shareDP_sound {G : Digraph V} [DecidableRel G.Adj] {qs : Q → BatchQuery V}
    (hqs : ∀ q, (qs q).src ≠ (qs q).tgt) (k : ℕ) (q : Q) :
    IsKDisjointPaths G (qs q).src (qs q).tgt (shareDP G qs k q).length
      (fun i => (shareDP G qs k q)[i.1]) ∧
    (shareDP G qs k q).length ≤ k := by
  have h := shareDP_satisfies_batchKDP (G := G) hqs k q
  exact ⟨h.1, h.2.1⟩

/-- **Completeness of `ShareDP`**: for every query `q`, `shareDP G qs k q` returns `k` disjoint
paths if and only if `G` admits `k` distinct, pairwise internally vertex-disjoint simple
`(qs q).src`–`(qs q).tgt` paths. -/
theorem shareDP_length_eq_iff {G : Digraph V} [DecidableRel G.Adj] {qs : Q → BatchQuery V}
    (hqs : ∀ q, (qs q).src ≠ (qs q).tgt) (k : ℕ) (q : Q) :
    (shareDP G qs k q).length = k ↔ HasKDisjointPaths G (qs q).src (qs q).tgt k := by
  have h := shareDP_satisfies_batchKDP (G := G) hqs k q
  have hle := h.2.1
  have hiff := h.2.2 k le_rfl
  constructor
  · intro heq; exact hiff.mp (by omega)
  · intro hhas; exact le_antisymm hle (hiff.mpr hhas)

/-- **Menger duality for `ShareDP`**: when `(qs q).src` and `(qs q).tgt` are non-adjacent in `G`,
`shareDP G qs k q` returns `k` disjoint paths if and only if every `(qs q).src`–`(qs q).tgt`
vertex cut of `G` has cardinality at least `k`. -/
theorem shareDP_length_eq_iff_forall_isVertexCut {G : Digraph V} [DecidableRel G.Adj]
    {qs : Q → BatchQuery V} (hqs : ∀ q, (qs q).src ≠ (qs q).tgt) (k : ℕ) (q : Q)
    (hadj : ¬ G.Adj (qs q).src (qs q).tgt) :
    (shareDP G qs k q).length = k ↔
      ∀ T : Finset V, G.IsVertexCut (qs q).src (qs q).tgt T → k ≤ T.card :=
  (shareDP_length_eq_iff hqs k q).trans
    (hasKDisjointPaths_iff_forall_isVertexCut (hqs q) hadj k)

end ShareDPAlgorithm

end Papers.arxiv_2502_16506

