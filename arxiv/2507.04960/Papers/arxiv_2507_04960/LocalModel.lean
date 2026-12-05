module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marthe Bonamy, Cyril Gavoille, Timothé
   Picavet, Alexandra Wesolek, "Distributed Approximation Algorithms for Minimum Dominating Set
   in Locally Nice Graphs", arXiv:2507.04960, https://arxiv.org/abs/2507.04960. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2507_04960.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Deterministic `LOCAL` Model, Uniform Approximations, and Ball Gathering

This module formalizes the deterministic `LOCAL` model for Minimum Dominating Set (Section 2 of
Bonamy, Gavoille, Picavet, and Wesolek, `arXiv:2507.04960`) on top of `CslibFrontier`'s canonical
`Cslib.Distributed.LocalGraph.BroadcastProtocol`:

- Protocol combinators (`BroadcastProtocol.freezeAfter`, `BroadcastProtocol.prod`), independence of
  `LocallyFinite` instances, isomorphism invariance, and the fundamental `r`-round locality theorem
  (`BroadcastProtocol.run_eq_of_induce_ball`, `BroadcastProtocol.run_eq_of_ball_iso`).
- Deterministic `LOCAL` MDS algorithms (`LocalMDSAlg`), global `α`-approximations (`IsApprox`),
  and `k`-uniform `α`-approximations (`IsUniformApprox`, `main.tex:297`).
- Universal full-information labeled ball-gathering protocol (`LabeledBall`,
  `labeledBallGatherProtocol`, `ballGatherProtocol`) proving that in `T + 1` rounds each node
  recovers the exact induced ball `G[N^T[u]]` together with all vertices and labels in `N^{T+1}[u]`
  and all edges incident to `N^T[u]`.
- The depth-2 tree impossibility theorem (`not_isUniformApprox_zero_of_contains_trees`,
  `main.tex:299`): no graph class containing all finite trees admits a `0`-uniform constant-factor
  approximation algorithm for MDS.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_04960

open SimpleGraph Cslib.Distributed.LocalGraph

/-! ### 1. `BroadcastProtocol` Combinators and Locality -/

section ProtocolLocality

/-- Running a `BroadcastProtocol` produces the same states regardless of the chosen
`SimpleGraph.LocallyFinite` instance. -/
theorem broadcastProtocol_state_eq_of_locallyFinite {V I S M O : Type*}
    (P : BroadcastProtocol I S M O) (G : SimpleGraph V)
    (inst₁ inst₂ : G.LocallyFinite) (x : V → I) (r : ℕ) (u : V) :
    @BroadcastProtocol.state V I S M O P G inst₁ x r u =
      @BroadcastProtocol.state V I S M O P G inst₂ x r u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [@BroadcastProtocol.state_succ V I S M O P G inst₁,
      @BroadcastProtocol.state_succ V I S M O P G inst₂, ih u]
    have hfin : @SimpleGraph.neighborFinset V G u (inst₁ u) =
        @SimpleGraph.neighborFinset V G u (inst₂ u) := by
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    rw [hfin]
    congr 1
    exact Multiset.map_congr rfl fun w _ => by rw [ih w]

/-- Running a `BroadcastProtocol` produces the same outputs regardless of the chosen
`SimpleGraph.LocallyFinite` instance. -/
theorem broadcastProtocol_run_eq_of_locallyFinite {V I S M O : Type*}
    (P : BroadcastProtocol I S M O) (G : SimpleGraph V)
    (inst₁ inst₂ : G.LocallyFinite) (x : V → I) (r : ℕ) (u : V) :
    @BroadcastProtocol.run V I S M O P G inst₁ x r u =
      @BroadcastProtocol.run V I S M O P G inst₂ x r u :=
  congrArg P.output (broadcastProtocol_state_eq_of_locallyFinite P G inst₁ inst₂ x r u)

/-- Freeze a `BroadcastProtocol` after round `t`: for rounds `≥ t`, local states remain constant. -/
def broadcastFreezeAfter {I S M O : Type*} (P : BroadcastProtocol I S M O) (t : ℕ) :
    BroadcastProtocol I S M O where
  init := P.init
  send := P.send
  recv k s msgs := if k < t then P.recv k s msgs else s
  output := P.output

private theorem broadcastFreezeAfter_state_le {V I S M O : Type*}
    (P : BroadcastProtocol I S M O) (t : ℕ) (G : SimpleGraph V) [G.LocallyFinite]
    (x : V → I) {r : ℕ} (hr : r ≤ t) (u : V) :
    (broadcastFreezeAfter P t).state G x r u = P.state G x r u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    have hlt : r < t := by omega
    rw [BroadcastProtocol.state_succ, BroadcastProtocol.state_succ]
    change (if r < t then P.recv r ((broadcastFreezeAfter P t).state G x r u)
      ((G.neighborFinset u).val.map fun w => P.send r ((broadcastFreezeAfter P t).state G x r w))
      else _) = _
    rw [ite_eq_left_iff.mpr (fun h => absurd hlt h), ih (by omega) u]
    congr 1
    exact Multiset.map_congr rfl fun w _ => by rw [ih (by omega) w]

/-- After round `t`, `broadcastFreezeAfter P t` maintains the round-`t` state of `P`. -/
theorem broadcastFreezeAfter_state_ge {V I S M O : Type*}
    (P : BroadcastProtocol I S M O) (t : ℕ) (G : SimpleGraph V) [G.LocallyFinite]
    (x : V → I) {r : ℕ} (hr : t ≤ r) (u : V) :
    (broadcastFreezeAfter P t).state G x r u = P.state G x t u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction k with
  | zero => simpa using broadcastFreezeAfter_state_le P t G x le_rfl u
  | succ k ih =>
    rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
    have hnot : ¬ t + k < t := by omega
    change (if t + k < t then _ else (broadcastFreezeAfter P t).state G x (t + k) u) = _
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), ih]

/-- For every `r ≥ t`, `broadcastFreezeAfter P t` outputs the exact round-`t` output of `P`. -/
theorem broadcastFreezeAfter_run_ge {V I S M O : Type*}
    (P : BroadcastProtocol I S M O) (t : ℕ) (G : SimpleGraph V) [G.LocallyFinite]
    (x : V → I) {r : ℕ} (hr : t ≤ r) (u : V) :
    (broadcastFreezeAfter P t).run G x r u = P.run G x t u :=
  congrArg P.output (broadcastFreezeAfter_state_ge P t G x hr u)

/-- Parallel composition of two `BroadcastProtocol`s sharing the same input type `I`. -/
def broadcastProd {I S₁ M₁ O₁ S₂ M₂ O₂ : Type*}
    (P₁ : BroadcastProtocol I S₁ M₁ O₁) (P₂ : BroadcastProtocol I S₂ M₂ O₂) :
    BroadcastProtocol I (S₁ × S₂) (M₁ × M₂) (O₁ × O₂) where
  init x := (P₁.init x, P₂.init x)
  send k p := (P₁.send k p.1, P₂.send k p.2)
  recv k p msgs := (P₁.recv k p.1 (msgs.map Prod.fst), P₂.recv k p.2 (msgs.map Prod.snd))
  output p := (P₁.output p.1, P₂.output p.2)

/-- Parallel composition tracks both component states independently in every round. -/
theorem broadcastProd_state {V I S₁ M₁ O₁ S₂ M₂ O₂ : Type*}
    (P₁ : BroadcastProtocol I S₁ M₁ O₁) (P₂ : BroadcastProtocol I S₂ M₂ O₂)
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → I) (r : ℕ) (u : V) :
    (broadcastProd P₁ P₂).state G x r u = (P₁.state G x r u, P₂.state G x r u) := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [BroadcastProtocol.state_succ, BroadcastProtocol.state_succ, BroadcastProtocol.state_succ]
    change (P₁.recv r ((broadcastProd P₁ P₂).state G x r u).1 _,
      P₂.recv r ((broadcastProd P₁ P₂).state G x r u).2 _) = _
    rw [ih u]
    apply Prod.ext
    · change P₁.recv r (P₁.state G x r u) _ = P₁.recv r (P₁.state G x r u) _
      congr 1
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun w _ => by
        change P₁.send r ((broadcastProd P₁ P₂).state G x r w).1 = P₁.send r (P₁.state G x r w)
        rw [ih w]
    · change P₂.recv r (P₂.state G x r u) _ = P₂.recv r (P₂.state G x r u) _
      congr 1
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun w _ => by
        change P₂.send r ((broadcastProd P₁ P₂).state G x r w).2 = P₂.send r (P₂.state G x r w)
        rw [ih w]

/-- Parallel composition outputs the pair of component outputs in every round. -/
theorem broadcastProd_run {V I S₁ M₁ O₁ S₂ M₂ O₂ : Type*}
    (P₁ : BroadcastProtocol I S₁ M₁ O₁) (P₂ : BroadcastProtocol I S₂ M₂ O₂)
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → I) (r : ℕ) (u : V) :
    (broadcastProd P₁ P₂).run G x r u = (P₁.run G x r u, P₂.run G x r u) := by
  rw [BroadcastProtocol.run, broadcastProd_state]
  rfl

/-- Every graph isomorphism `G₁ ≃g G₂` is a `GraphCovering`. -/
theorem iso_toGraphCovering {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : GraphCovering G₁ G₂ e where
  surjective := e.surjective
  adj h := e.map_rel_iff.mpr h
  injOn_neighborSet _ _ _ _ _ h := e.injective h
  surjOn_neighborSet u v hv :=
    ⟨e.symm v, e.map_rel_iff.mp (by simpa using hv), e.apply_symm_apply v⟩

/-- Isomorphism invariance of `BroadcastProtocol.run`. -/
private theorem broadcastProtocol_run_eq_of_iso {V₁ V₂ I S M O : Type*}
    (P : BroadcastProtocol I S M O) {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] (e : G₁ ≃g G₂)
    {x₁ : V₁ → I} {x₂ : V₂ → I} (hx : ∀ u, x₁ u = x₂ (e u)) (r : ℕ) (u : V₁) :
    P.run G₁ x₁ r u = P.run G₂ x₂ r (e u) :=
  P.run_eq_of_graphCovering (iso_toGraphCovering e) hx r u

/-- Fundamental `r`-round locality of `BroadcastProtocol.state`: whenever `closedBall G r u ⊆ s`,
every vertex `w ∈ closedBall G (r - t) u` has the exact same round-`t` state in `G` and in
`G.induce s`. -/
theorem broadcastProtocol_state_eq_of_induce_ball {V I S M O : Type*}
    (P : BroadcastProtocol I S M O) (G : SimpleGraph V) [G.LocallyFinite]
    {s : Set V} [(G.induce s).LocallyFinite] (x : V → I) {r : ℕ} {u : V}
    (hs : closedBall G r u ⊆ s) :
    ∀ {t : ℕ}, t ≤ r → ∀ {w : V} (hw : w ∈ closedBall G (r - t) u),
      P.state G x t w =
        P.state (G.induce s) (x ∘ Subtype.val) t
          ⟨w, hs (closedBall_mono (Nat.sub_le r t) u hw)⟩ := by
  intro t
  induction t with
  | zero =>
    intro _ w _
    rfl
  | succ t ih =>
    intro htr w hw
    rw [BroadcastProtocol.state_succ, BroadcastProtocol.state_succ]
    have hws : w ∈ closedBall G (r - t) u :=
      closedBall_mono (Nat.sub_le_sub_left (Nat.le_succ t) r) u hw
    rw [ih (by omega) hws]
    congr 1
    have hnbhd : ∀ z : V, G.Adj w z → z ∈ closedBall G (r - t) u := by
      intro z hwz
      rw [mem_closedBall_iff]
      have h1 : G.edist w z ≤ 1 := by
        rw [edist_eq_one_iff_adj.mpr hwz]
      have h2 : G.edist u z ≤ ((r - (t + 1) + 1 : ℕ) : ℕ∞) := by
        calc
          G.edist u z ≤ G.edist u w + G.edist w z := G.edist_triangle
          _ ≤ ((r - (t + 1) : ℕ) : ℕ∞) + 1 := add_le_add (mem_closedBall_iff.mp hw) h1
          _ = ((r - (t + 1) + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]
      have h3 : r - (t + 1) + 1 = r - t := by omega
      rwa [h3] at h2
    have hmap_val :
        ((G.induce s).neighborFinset
          ⟨w, hs (closedBall_mono (Nat.sub_le r (t + 1)) u hw)⟩).val.map Subtype.val =
        (G.neighborFinset w).val := by
      classical
      have hinj : Set.InjOn (Subtype.val : s → V)
          (((G.induce s).neighborFinset
            ⟨w, hs (closedBall_mono (Nat.sub_le r (t + 1)) u hw)⟩ : Finset s) : Set s) :=
        fun _ _ _ _ h => Subtype.ext h
      have himg : ((G.induce s).neighborFinset
            ⟨w, hs (closedBall_mono (Nat.sub_le r (t + 1)) u hw)⟩).image Subtype.val =
          G.neighborFinset w := by
        ext z
        simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, induce_adj]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ha
        · intro hwz
          exact ⟨⟨z, hs (closedBall_mono (Nat.sub_le r t) u (hnbhd z hwz))⟩, hwz, rfl⟩
      rw [← himg, Finset.image_val_of_injOn hinj]
    have hcongr :
        ((G.induce s).neighborFinset
            ⟨w, hs (closedBall_mono (Nat.sub_le r (t + 1)) u hw)⟩).val.map
          (fun a => P.send t (P.state (G.induce s) (x ∘ Subtype.val) t a)) =
        ((G.induce s).neighborFinset
            ⟨w, hs (closedBall_mono (Nat.sub_le r (t + 1)) u hw)⟩).val.map
          ((fun z => P.send t (P.state G x t z)) ∘ Subtype.val) := by
      refine Multiset.map_congr rfl fun a ha => ?_
      dsimp only [Function.comp_apply]
      have hwz : G.Adj w a.1 := ((G.induce s).mem_neighborFinset _ _).mp ha
      rw [ih (by omega) (hnbhd a.1 hwz)]
    rw [hcongr, ← Multiset.map_map, hmap_val]

/-- Fundamental `r`-round locality of `BroadcastProtocol.run`: the round-`r` output of `u` depends
only on any induced subgraph `G.induce s` containing `closedBall G r u`. -/
theorem broadcastProtocol_run_eq_of_induce_ball {V I S M O : Type*}
    (P : BroadcastProtocol I S M O) (G : SimpleGraph V) [G.LocallyFinite]
    {s : Set V} [(G.induce s).LocallyFinite] (x : V → I) {r : ℕ} {u : V}
    (hs : closedBall G r u ⊆ s) :
    P.run G x r u =
      P.run (G.induce s) (x ∘ Subtype.val) r ⟨u, hs (self_mem_closedBall G r u)⟩ := by
  have hu : u ∈ closedBall G (r - r) u := by simp
  exact congrArg P.output (broadcastProtocol_state_eq_of_induce_ball P G x hs le_rfl hu)

/-- If two vertices have isomorphic input-labeled radius-`r` balls, any `r`-round
`BroadcastProtocol` produces the same output at both vertices. -/
theorem broadcastProtocol_run_eq_of_ball_iso {V₁ V₂ I S M O : Type*}
    (P : BroadcastProtocol I S M O) {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite]
    {x₁ : V₁ → I} {x₂ : V₂ → I} {r : ℕ} {u₁ : V₁} {u₂ : V₂}
    [(G₁.induce (closedBall G₁ r u₁)).LocallyFinite]
    [(G₂.induce (closedBall G₂ r u₂)).LocallyFinite]
    (φ : G₁.induce (closedBall G₁ r u₁) ≃g G₂.induce (closedBall G₂ r u₂))
    (hcenter : φ ⟨u₁, self_mem_closedBall G₁ r u₁⟩ = ⟨u₂, self_mem_closedBall G₂ r u₂⟩)
    (hx : ∀ a, x₁ a.1 = x₂ (φ a).1) :
    P.run G₁ x₁ r u₁ = P.run G₂ x₂ r u₂ := by
  rw [broadcastProtocol_run_eq_of_induce_ball P G₁ x₁ Set.Subset.rfl,
    broadcastProtocol_run_eq_of_induce_ball P G₂ x₂ Set.Subset.rfl,
    broadcastProtocol_run_eq_of_iso P φ (x₁ := x₁ ∘ Subtype.val) (x₂ := x₂ ∘ Subtype.val)
      (fun a => hx a) r ⟨u₁, self_mem_closedBall G₁ r u₁⟩, hcenter]

end ProtocolLocality

/-! ### 2. Deterministic `LOCAL` MDS Algorithms and Uniform Approximations -/

section LocalMDS

/-- A deterministic synchronous `LOCAL` algorithm returning a vertex subset (encoded as a Boolean
indicator per vertex) in `rounds` rounds on graphs equipped with unique `ℕ` vertex identifiers. -/
structure LocalMDSAlg where
  /-- Local node state type. -/
  State : Type
  /-- Broadcast message type. -/
  Msg : Type
  /-- Underlying `CslibFrontier` broadcast `LOCAL` protocol taking vertex IDs in `ℕ`. -/
  protocol : BroadcastProtocol ℕ State Msg Bool
  /-- Number of synchronous communication rounds. -/
  rounds : ℕ

namespace LocalMDSAlg

/-- The vertex subset outputted by `A` on a finite graph `G` with identifier assignment `id`. -/
noncomputable def outputSet (A : LocalMDSAlg) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (id : V → ℕ) : Set V :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  {v : V | A.protocol.run G id A.rounds v = true}

/-- Membership in `A.outputSet G id` agrees with `A.protocol.run` for any `LocallyFinite`
instance. -/
theorem mem_outputSet_iff (A : LocalMDSAlg) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (id : V → ℕ) (v : V) :
    v ∈ A.outputSet G id ↔ A.protocol.run G id A.rounds v = true := by
  unfold outputSet
  simp only [Set.mem_ofPred_eq]
  rw [broadcastProtocol_run_eq_of_locallyFinite A.protocol G _ ‹G.LocallyFinite› id A.rounds v]

/-- Isomorphism equivariance of `LocalMDSAlg.outputSet`. -/
theorem outputSet_iso (A : LocalMDSAlg) {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {idG : V → ℕ} {idH : W → ℕ}
    (hid : ∀ v, idG v = idH (e v)) :
    e '' A.outputSet G idG = A.outputSet H idH := by
  classical
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_outputSet_iff] at hv ⊢
    rwa [← broadcastProtocol_run_eq_of_iso A.protocol e hid A.rounds v]
  · intro hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [mem_outputSet_iff] at hw ⊢
    have hrun := broadcastProtocol_run_eq_of_iso A.protocol e hid A.rounds (e.symm w)
    rw [e.apply_symm_apply] at hrun
    exact hrun.trans hw

/-- Locality of `LocalMDSAlg.outputSet`: if `closedBall G A.rounds u ⊆ s`, then `u`'s membership
in `A.outputSet G id` agrees with its membership in `A.outputSet (G.induce s)
  (id ∘ Subtype.val)`. -/
theorem mem_outputSet_induce_iff (A : LocalMDSAlg) {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s : Set V} [Fintype s] (id : V → ℕ) {u : V}
    (hs : closedBall G A.rounds u ⊆ s) :
    u ∈ A.outputSet G id ↔
      ⟨u, hs (self_mem_closedBall G A.rounds u)⟩ ∈ A.outputSet (G.induce s) (id ∘ Subtype.val) := by
  classical
  rw [mem_outputSet_iff, mem_outputSet_iff]
  rw [broadcastProtocol_run_eq_of_induce_ball A.protocol G id hs]

end LocalMDSAlg

/-- `A` is a (global) `α`-approximation algorithm for MDS on graph class `C` if for every
`G ∈ C` and every injective vertex-ID assignment `id`, `A` outputs a dominating set of `G` of size
at most `α * MDS(G)`. -/
def IsApprox (A : LocalMDSAlg) (C : GraphClass) (α : ℝ) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), C.mem n G →
    ∀ (id : Fin n → ℕ), Function.Injective id →
      Dominates G (A.outputSet G id) Set.univ ∧
        ((A.outputSet G id).ncard : ℝ) ≤ α * (mdsGraph G : ℝ)

/-- Characterization of `IsApprox`. -/
theorem isApprox_iff {A : LocalMDSAlg} {C : GraphClass} {α : ℝ} :
    IsApprox A C α ↔
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)), C.mem n G →
        ∀ (id : Fin n → ℕ), Function.Injective id →
          Dominates G (A.outputSet G id) Set.univ ∧
            ((A.outputSet G id).ncard : ℝ) ≤ α * (mdsGraph G : ℝ) := by
  rfl

/-- `A` is a `k`-uniform `α`-approximation algorithm for MDS on graph class `C` (`main.tex:297`)
if for every `G ∈ C` and every injective vertex-ID assignment `id`, `A` outputs a dominating set
of `G` satisfying `|A(G) ∩ W| ≤ α * MDS(G, N^k[W])` for all `W ⊆ V(G)`. -/
def IsUniformApprox (A : LocalMDSAlg) (C : GraphClass) (k : ℕ) (α : ℝ) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), C.mem n G →
    ∀ (id : Fin n → ℕ), Function.Injective id →
      Dominates G (A.outputSet G id) Set.univ ∧
        ∀ W : Set (Fin n),
          ((A.outputSet G id ∩ W).ncard : ℝ) ≤ α * (mds G (closedBallSet G k W) : ℝ)

/-- Characterization of `IsUniformApprox`. -/
theorem isUniformApprox_iff {A : LocalMDSAlg} {C : GraphClass} {k : ℕ} {α : ℝ} :
    IsUniformApprox A C k α ↔
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)), C.mem n G →
        ∀ (id : Fin n → ℕ), Function.Injective id →
          Dominates G (A.outputSet G id) Set.univ ∧
            ∀ W : Set (Fin n),
              ((A.outputSet G id ∩ W).ncard : ℝ) ≤ α * (mds G (closedBallSet G k W) : ℝ) := by
  rfl

/-- Transfer `IsUniformApprox` to any finite graph `G` in `C` in any universe. -/
theorem IsUniformApprox.eval {A : LocalMDSAlg} {C : GraphClass} {k : ℕ} {α : ℝ}
    (hA : IsUniformApprox A C k α) {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : C.Contains G) {id : V → ℕ} (hid : Function.Injective id) :
    Dominates G (A.outputSet G id) Set.univ ∧
      ∀ W : Set V,
        ((A.outputSet G id ∩ W).ncard : ℝ) ≤ α * (mds G (closedBallSet G k W) : ℝ) := by
  obtain ⟨n, e, hmem⟩ := (C.contains_iff G).mp hG
  let H : SimpleGraph (Fin n) := G.comap e.symm
  let φ : G ≃g H := { toEquiv := e, map_rel_iff' := by intro a b; simp [H] }
  have hid' : Function.Injective (id ∘ e.symm) := hid.comp e.symm.injective
  have hmatch : ∀ v : V, id v = (id ∘ e.symm) (φ v) := fun v => by simp [φ]
  have hout : φ '' A.outputSet G id = A.outputSet H (id ∘ e.symm) :=
    A.outputSet_iso φ hmatch
  obtain ⟨hdomH, hunifH⟩ := hA H hmem (id ∘ e.symm) hid'
  constructor
  · rw [dominates_iff]
    intro v _
    have hv := ((dominates_iff H).mp hdomH) (Set.mem_univ (φ v))
    rcases mem_closedNbhdSet_iff.mp hv with hmemH | ⟨y, hyH, hyadj⟩
    · rw [← hout] at hmemH
      obtain ⟨u, hu, huv⟩ := hmemH
      exact mem_closedNbhdSet_iff.mpr (Or.inl (φ.injective huv ▸ hu))
    · rw [← hout] at hyH
      obtain ⟨x, hx, rfl⟩ := hyH
      exact mem_closedNbhdSet_iff.mpr (Or.inr ⟨x, hx, φ.map_rel_iff.mp hyadj⟩)
  · intro W
    have hball : φ '' closedBallSet G k W = closedBallSet H k (φ '' W) := by
      ext y
      simp only [Set.mem_image, mem_closedBallSet_iff]
      constructor
      · rintro ⟨u, ⟨v, hv, hvu⟩, rfl⟩
        exact ⟨φ v, ⟨v, hv, rfl⟩, by simpa [φ.edist_eq] using hvu⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, hvy⟩
        refine ⟨φ.symm y, ⟨v, hv, ?_⟩, φ.apply_symm_apply y⟩
        rw [← φ.edist_eq, φ.apply_symm_apply]
        exact hvy
    have hinter : φ '' (A.outputSet G id ∩ W) = A.outputSet H (id ∘ e.symm) ∩ (φ '' W) := by
      rw [Set.image_inter φ.injective, hout]
    have hcard : (A.outputSet G id ∩ W).ncard =
        (A.outputSet H (id ∘ e.symm) ∩ (φ '' W)).ncard := by
      rw [← hinter, Set.ncard_image_of_injective _ φ.injective]
    have hmds : mds H (closedBallSet H k (φ '' W)) = mds G (closedBallSet G k W) := by
      rw [← hball, iso_mds_eq φ]
    rw [hcard, ← hmds]
    exact hunifH (φ '' W)

/-- Every `k`-uniform `α`-approximation is a global `α`-approximation. -/
theorem IsUniformApprox.isApprox {A : LocalMDSAlg} {C : GraphClass} {k : ℕ} {α : ℝ}
    (hA : IsUniformApprox A C k α) : IsApprox A C α := by
  intro n G hG id hid
  obtain ⟨hdom, hunif⟩ := hA G hG id hid
  refine ⟨hdom, ?_⟩
  have h1 := hunif Set.univ
  have huniv : closedBallSet G k Set.univ = Set.univ := by
    ext v
    simp only [mem_closedBallSet_iff, Set.mem_univ, true_and, iff_true]
    exact ⟨v, by simp⟩
  simpa [huniv, mdsGraph_eq] using h1

/-- Monotonicity of `IsUniformApprox` in the uniformity radius `k` (for `α ≥ 0`). -/
theorem IsUniformApprox.mono_k {A : LocalMDSAlg} {C : GraphClass} {k₁ k₂ : ℕ} {α : ℝ}
    (hA : IsUniformApprox A C k₁ α) (hk : k₁ ≤ k₂) (hα : 0 ≤ α) :
    IsUniformApprox A C k₂ α := by
  intro n G hG id hid
  obtain ⟨hdom, hunif⟩ := hA G hG id hid
  refine ⟨hdom, fun W => ?_⟩
  have hsub : closedBallSet G k₁ W ⊆ closedBallSet G k₂ W := closedBallSet_mono hk Set.Subset.rfl
  have hmds : (mds G (closedBallSet G k₁ W) : ℝ) ≤ (mds G (closedBallSet G k₂ W) : ℝ) :=
    Nat.cast_le.mpr (mds_mono G hsub)
  exact le_trans (hunif W) (mul_le_mul_of_nonneg_left hmds hα)

/-- Monotonicity of `IsUniformApprox` in the approximation factor `α`. -/
theorem IsUniformApprox.mono_alpha {A : LocalMDSAlg} {C : GraphClass} {k : ℕ} {α₁ α₂ : ℝ}
    (hA : IsUniformApprox A C k α₁) (hα : α₁ ≤ α₂) :
    IsUniformApprox A C k α₂ := by
  intro n G hG id hid
  obtain ⟨hdom, hunif⟩ := hA G hG id hid
  refine ⟨hdom, fun W => ?_⟩
  exact le_trans (hunif W) (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _))

/-- Monotonicity of `IsApprox` in the approximation factor `α`. -/
theorem IsApprox.mono_alpha {A : LocalMDSAlg} {C : GraphClass} {α₁ α₂ : ℝ}
    (hA : IsApprox A C α₁) (hα : α₁ ≤ α₂) : IsApprox A C α₂ := by
  intro n G hG id hid
  obtain ⟨hdom, hcard⟩ := hA G hG id hid
  exact ⟨hdom, le_trans hcard (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _))⟩

end LocalMDS

/-! ### 3. Universal Labeled Ball-Gathering Protocol -/

section BallGathering

/-- Local view gathered by a node during full-information flooding: the node's own identifier
`center`, the discovered vertex identifiers `verts`, the discovered undirected edges `edges`, and
the discovered `(id, label)` pairs `labels`. -/
@[ext]
structure LabeledBall (L : Type) where
  /-- Identifier of the centering node. -/
  center : ℕ
  /-- Set of vertex identifiers gathered so far. -/
  verts : Finset ℕ
  /-- Set of undirected edges (between vertex identifiers) gathered so far. -/
  edges : Finset (Sym2 ℕ)
  /-- Set of `(id, label)` pairs gathered so far. -/
  labels : Finset (ℕ × L)
  deriving DecidableEq

/-- Full-information flooding protocol gathering `(id, label)` pairs and incident edges. -/
def labeledBallGatherProtocol (L : Type) [DecidableEq L] :
    BroadcastProtocol (ℕ × L) (LabeledBall L) (LabeledBall L) (LabeledBall L) where
  init p := { center := p.1, verts := {p.1}, edges := ∅, labels := {p} }
  send _ s := s
  recv _ s msgs :=
    let ms := msgs.toFinset
    { center := s.center
      verts := s.verts ∪ ms.biUnion LabeledBall.verts
      edges := s.edges ∪ ms.biUnion LabeledBall.edges ∪
        ms.image (fun m => s(s.center, m.center))
      labels := s.labels ∪ ms.biUnion LabeledBall.labels }
  output s := s

/-- `labeledBallGatherProtocol.run` agrees with its `state` since `output = id`. -/
theorem labeledBallGather_run_eq_state {V : Type*} {L : Type} [DecidableEq L]
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → ℕ × L) (r : ℕ) (u : V) :
    (labeledBallGatherProtocol L).run G x r u =
      (labeledBallGatherProtocol L).state G x r u := by
  rfl

/-- Unlabeled ball-gathering protocol taking raw `ℕ` vertex identifiers. -/
def ballGatherProtocol :
    BroadcastProtocol ℕ (LabeledBall Unit) (LabeledBall Unit) (LabeledBall Unit) :=
  (labeledBallGatherProtocol Unit).comapInput (fun i => (i, ()))

/-- `ballGatherProtocol.run` agrees with `labeledBallGatherProtocol Unit` on `()` labels. -/
theorem ballGatherProtocol_run {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (id : V → ℕ) (r : ℕ) (u : V) :
    ballGatherProtocol.run G id r u =
      (labeledBallGatherProtocol Unit).run G (fun v => (id v, ())) r u := by
  unfold ballGatherProtocol
  rw [BroadcastProtocol.comapInput_run]
  rfl

/-- The simple graph on `ℕ` reconstructed from a `LabeledBall`. -/
def LabeledBall.toGraph {L : Type} (b : LabeledBall L) : SimpleGraph ℕ where
  Adj i j := i ≠ j ∧ i ∈ b.verts ∧ j ∈ b.verts ∧ s(i, j) ∈ b.edges
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, Sym2.eq_swap ▸ h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization in `LabeledBall.toGraph`. -/
theorem LabeledBall.toGraph_adj {L : Type} {b : LabeledBall L} {i j : ℕ} :
    b.toGraph.Adj i j ↔ i ≠ j ∧ i ∈ b.verts ∧ j ∈ b.verts ∧ s(i, j) ∈ b.edges := by
  rfl

/-- Decidability of adjacency in `LabeledBall.toGraph`. -/
instance LabeledBall.instDecidableRelToGraph {L : Type} (b : LabeledBall L) :
    DecidableRel b.toGraph.Adj := fun i j =>
  decidable_of_iff (i ≠ j ∧ i ∈ b.verts ∧ j ∈ b.verts ∧ s(i, j) ∈ b.edges)
    LabeledBall.toGraph_adj.symm

/-- Helper: `G.edist u w ≤ r + 1` iff either `G.edist u w ≤ r` or `u` has a neighbor `z` with
`G.edist z w ≤ r`. -/
private theorem edist_le_succ_iff {V : Type*} {G : SimpleGraph V} {r : ℕ} {u w : V} :
    G.edist u w ≤ ((r + 1 : ℕ) : ℕ∞) ↔
      G.edist u w ≤ (r : ℕ∞) ∨ ∃ z : V, G.Adj u z ∧ G.edist z w ≤ (r : ℕ∞) := by
  constructor
  · intro h
    by_cases hle : G.edist u w ≤ (r : ℕ∞)
    · exact Or.inl hle
    · right
      have hne : G.edist u w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top (r + 1)) h
      obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne
      cases p with
      | nil =>
        exfalso
        apply hle
        rw [← hp]
        simp
      | @cons _ z _ huz q =>
        refine ⟨z, huz, ?_⟩
        have hlen : q.length + 1 ≤ r + 1 := by
          have h1 : ((q.length + 1 : ℕ) : ℕ∞) ≤ ((r + 1 : ℕ) : ℕ∞) := by
            rw [← Walk.length_cons huz q, hp]
            exact h
          exact Nat.cast_le.mp h1
        exact le_trans (G.edist_le q) (Nat.cast_le.mpr (by omega))
  · rintro (h | ⟨z, huz, hzw⟩)
    · exact le_trans h (Nat.cast_le.mpr (Nat.le_succ r))
    · calc
        G.edist u w ≤ G.edist u z + G.edist z w := G.edist_triangle
        _ ≤ 1 + (r : ℕ∞) := add_le_add (by rw [edist_eq_one_iff_adj.mpr huz]) hzw
        _ = ((r + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]

/-- The `center` field of `labeledBallGatherProtocol` always equals the node's own identifier. -/
theorem labeledBallGather_center {V : Type*} {L : Type} [DecidableEq L]
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → ℕ × L) (r : ℕ) (u : V) :
    ((labeledBallGatherProtocol L).state G x r u).center = (x u).1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [BroadcastProtocol.state_succ]
    exact ih

/-- After `r` rounds, `verts` equals the set of identifiers of vertices in `closedBall G r u`. -/
theorem labeledBallGather_mem_verts_iff {V : Type*} {L : Type} [DecidableEq L]
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → ℕ × L) (r : ℕ) (u : V) (i : ℕ) :
    i ∈ ((labeledBallGatherProtocol L).state G x r u).verts ↔
      ∃ w ∈ closedBall G r u, (x w).1 = i := by
  induction r generalizing u with
  | zero =>
    simp [labeledBallGatherProtocol, eq_comm]
  | succ r ih =>
    rw [BroadcastProtocol.state_succ]
    change i ∈ ((labeledBallGatherProtocol L).state G x r u).verts ∪
      (((G.neighborFinset u).val.map fun z =>
        (labeledBallGatherProtocol L).state G x r z).toFinset).biUnion LabeledBall.verts ↔ _
    simp only [Finset.mem_union, Finset.mem_biUnion, Multiset.mem_toFinset, Multiset.mem_map,
      Finset.mem_val, SimpleGraph.mem_neighborFinset]
    rw [ih u]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨b, ⟨z, huz, rfl⟩, hib⟩)
      · exact ⟨w, closedBall_mono (Nat.le_succ r) u hw, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := (ih z).mp hib
        exact ⟨w, mem_closedBall_iff.mpr
          (edist_le_succ_iff.mpr (Or.inr ⟨z, huz, mem_closedBall_iff.mp hw⟩)), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      rcases edist_le_succ_iff.mp (mem_closedBall_iff.mp hw) with hle | ⟨z, huz, hzw⟩
      · exact Or.inl ⟨w, mem_closedBall_iff.mpr hle, rfl⟩
      · exact Or.inr ⟨_, ⟨z, huz, rfl⟩, (ih z).mpr ⟨w, mem_closedBall_iff.mpr hzw, rfl⟩⟩

/-- After `r` rounds, `labels` equals the set of `(id, label)` pairs in `closedBall G r u`. -/
theorem labeledBallGather_mem_labels_iff {V : Type*} {L : Type} [DecidableEq L]
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → ℕ × L) (r : ℕ) (u : V) (p : ℕ × L) :
    p ∈ ((labeledBallGatherProtocol L).state G x r u).labels ↔
      ∃ w ∈ closedBall G r u, x w = p := by
  induction r generalizing u with
  | zero =>
    simp [labeledBallGatherProtocol, eq_comm]
  | succ r ih =>
    rw [BroadcastProtocol.state_succ]
    change p ∈ ((labeledBallGatherProtocol L).state G x r u).labels ∪
      (((G.neighborFinset u).val.map fun z =>
        (labeledBallGatherProtocol L).state G x r z).toFinset).biUnion LabeledBall.labels ↔ _
    simp only [Finset.mem_union, Finset.mem_biUnion, Multiset.mem_toFinset, Multiset.mem_map,
      Finset.mem_val, SimpleGraph.mem_neighborFinset]
    rw [ih u]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨b, ⟨z, huz, rfl⟩, hpb⟩)
      · exact ⟨w, closedBall_mono (Nat.le_succ r) u hw, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := (ih z).mp hpb
        exact ⟨w, mem_closedBall_iff.mpr
          (edist_le_succ_iff.mpr (Or.inr ⟨z, huz, mem_closedBall_iff.mp hw⟩)), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      rcases edist_le_succ_iff.mp (mem_closedBall_iff.mp hw) with hle | ⟨z, huz, hzw⟩
      · exact Or.inl ⟨w, mem_closedBall_iff.mpr hle, rfl⟩
      · exact Or.inr ⟨_, ⟨z, huz, rfl⟩, (ih z).mpr ⟨w, mem_closedBall_iff.mpr hzw, rfl⟩⟩

/-- After `r + 1` rounds, `edges` consists of all edges of `G` with at least one endpoint in
`closedBall G r u`. -/
theorem labeledBallGather_mem_edges_iff {V : Type*} {L : Type} [DecidableEq L]
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → ℕ × L) (r : ℕ) (u : V) (e : Sym2 ℕ) :
    e ∈ ((labeledBallGatherProtocol L).state G x (r + 1) u).edges ↔
      ∃ a b : V, G.Adj a b ∧ a ∈ closedBall G r u ∧ e = s((x a).1, (x b).1) := by
  induction r generalizing u with
  | zero =>
    rw [BroadcastProtocol.state_succ]
    change e ∈ ((labeledBallGatherProtocol L).state G x 0 u).edges ∪
      (((G.neighborFinset u).val.map fun z =>
        (labeledBallGatherProtocol L).state G x 0 z).toFinset).biUnion LabeledBall.edges ∪
      (((G.neighborFinset u).val.map fun z =>
        (labeledBallGatherProtocol L).state G x 0 z).toFinset).image
          (fun m => s(((labeledBallGatherProtocol L).state G x 0 u).center, m.center)) ↔ _
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Multiset.mem_toFinset,
      Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset,
      labeledBallGather_center]
    constructor
    · rintro ((h0 | ⟨b, ⟨z, _, rfl⟩, h0⟩) | ⟨b, ⟨z, huz, rfl⟩, rfl⟩)
      · exact absurd h0 (Finset.notMem_empty _)
      · exact absurd h0 (Finset.notMem_empty _)
      · exact ⟨u, z, huz, self_mem_closedBall G 0 u, rfl⟩
    · rintro ⟨a, b, hab, ha, rfl⟩
      rw [closedBall_zero, Set.mem_singleton_iff] at ha
      subst ha
      exact Or.inr ⟨_, ⟨b, hab, rfl⟩, rfl⟩
  | succ r ih =>
    rw [BroadcastProtocol.state_succ]
    change e ∈ ((labeledBallGatherProtocol L).state G x (r + 1) u).edges ∪
      (((G.neighborFinset u).val.map fun z =>
        (labeledBallGatherProtocol L).state G x (r + 1) z).toFinset).biUnion LabeledBall.edges ∪
      (((G.neighborFinset u).val.map fun z =>
        (labeledBallGatherProtocol L).state G x (r + 1) z).toFinset).image
          (fun m => s(((labeledBallGatherProtocol L).state G x (r + 1) u).center, m.center)) ↔ _
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Multiset.mem_toFinset,
      Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset,
      labeledBallGather_center]
    rw [ih u]
    constructor
    · rintro ((⟨a, b, hab, ha, rfl⟩ | ⟨m, ⟨z, huz, rfl⟩, hem⟩) | ⟨m, ⟨z, huz, rfl⟩, rfl⟩)
      · exact ⟨a, b, hab, closedBall_mono (Nat.le_succ r) u ha, rfl⟩
      · obtain ⟨a, b, hab, ha, rfl⟩ := (ih z).mp hem
        exact ⟨a, b, hab, mem_closedBall_iff.mpr
          (edist_le_succ_iff.mpr (Or.inr ⟨z, huz, mem_closedBall_iff.mp ha⟩)), rfl⟩
      · exact ⟨u, z, huz, self_mem_closedBall G (r + 1) u, by rw [labeledBallGather_center]⟩
    · rintro ⟨a, b, hab, ha, rfl⟩
      rcases edist_le_succ_iff.mp (mem_closedBall_iff.mp ha) with hle | ⟨z, huz, hza⟩
      · exact Or.inl (Or.inl ⟨a, b, hab, mem_closedBall_iff.mpr hle, rfl⟩)
      · exact Or.inl (Or.inr ⟨_, ⟨z, huz, rfl⟩,
          (ih z).mpr ⟨a, b, hab, mem_closedBall_iff.mpr hza, rfl⟩⟩)

/-- For injective vertex IDs, if `b` is the `(T + 1)`-round output of `labeledBallGatherProtocol`
at `u`, then adjacency in `b.toGraph` implies adjacency in `G` and coincides with `G`-adjacency
whenever at least one endpoint lies in `closedBall G T u`. -/
theorem labeledBallGather_toGraph_adj_iff {V : Type*} {L : Type} [DecidableEq L]
    (G : SimpleGraph V) [G.LocallyFinite] {id : V → ℕ} (hid : Function.Injective id)
    (lab : V → L) (T : ℕ) (u a c : V) :
    ((labeledBallGatherProtocol L).run G (fun v => (id v, lab v)) (T + 1) u).toGraph.Adj
        (id a) (id c) ↔
      G.Adj a c ∧ (a ∈ closedBall G T u ∨ c ∈ closedBall G T u) := by
  let x : V → ℕ × L := fun v => (id v, lab v)
  change (id a ≠ id c ∧ id a ∈ ((labeledBallGatherProtocol L).state G x (T + 1) u).verts ∧
    id c ∈ ((labeledBallGatherProtocol L).state G x (T + 1) u).verts ∧
    s(id a, id c) ∈ ((labeledBallGatherProtocol L).state G x (T + 1) u).edges) ↔ _
  rw [labeledBallGather_mem_verts_iff, labeledBallGather_mem_verts_iff,
    labeledBallGather_mem_edges_iff]
  constructor
  · rintro ⟨_, _, _, p, q, hpq, hp, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : a = p := hid h1
      have hc : c = q := hid h2
      subst ha; subst hc
      exact ⟨hpq, Or.inl hp⟩
    · have ha : a = q := hid h1
      have hc : c = p := hid h2
      subst ha; subst hc
      exact ⟨hpq.symm, Or.inr hp⟩
  · rintro ⟨hac, ha | hc⟩
    · have hca_ball : c ∈ closedBall G (T + 1) u := by
        rw [mem_closedBall_iff]
        calc
          G.edist u c ≤ G.edist u a + G.edist a c := G.edist_triangle
          _ ≤ (T : ℕ∞) + 1 :=
            add_le_add (mem_closedBall_iff.mp ha) (by rw [edist_eq_one_iff_adj.mpr hac])
          _ = ((T + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]
      exact ⟨fun h => hac.ne (hid h), ⟨a, closedBall_mono (Nat.le_succ T) u ha, rfl⟩,
        ⟨c, hca_ball, rfl⟩, ⟨a, c, hac, ha, rfl⟩⟩
    · have ha_ball : a ∈ closedBall G (T + 1) u := by
        rw [mem_closedBall_iff]
        calc
          G.edist u a ≤ G.edist u c + G.edist c a := G.edist_triangle
          _ ≤ (T : ℕ∞) + 1 :=
            add_le_add (mem_closedBall_iff.mp hc) (by rw [edist_eq_one_iff_adj.mpr hac.symm])
          _ = ((T + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]
      exact ⟨fun h => hac.ne (hid h), ⟨a, ha_ball, rfl⟩,
        ⟨c, closedBall_mono (Nat.le_succ T) u hc, rfl⟩, ⟨c, a, hac.symm, hc, Sym2.eq_swap⟩⟩

/-- In the `(T + 1)`-round gathered graph `b.toGraph`, the radius-`r` closed ball around `b.center`
equals `id '' closedBall G r u` for every `r ≤ T + 1`. -/
theorem labeledBallGather_closedBall_eq {V : Type*} {L : Type} [DecidableEq L]
    (G : SimpleGraph V) [G.LocallyFinite] {id : V → ℕ} (hid : Function.Injective id)
    (lab : V → L) (T : ℕ) (u : V) {r : ℕ} (hr : r ≤ T + 1) :
    closedBall ((labeledBallGatherProtocol L).run G (fun v => (id v, lab v)) (T + 1) u).toGraph
        r (((labeledBallGatherProtocol L).run G (fun v => (id v, lab v)) (T + 1) u).center) =
      id '' closedBall G r u := by
  set b := (labeledBallGatherProtocol L).run G (fun v => (id v, lab v)) (T + 1) u
  have hcenter : b.center = id u := labeledBallGather_center G (fun v => (id v, lab v)) (T + 1) u
  rw [hcenter]
  induction r with
  | zero =>
    simp
  | succ r ih =>
    ext i
    rw [mem_closedBall_iff, edist_le_succ_iff]
    constructor
    · rintro (hle | ⟨j, hij, hji⟩)
      · have hi : i ∈ id '' closedBall G r u := by
          rw [← ih (by omega)]
          exact mem_closedBall_iff.mpr hle
        obtain ⟨w, hw, rfl⟩ := hi
        exact ⟨w, closedBall_mono (Nat.le_succ r) u hw, rfl⟩
      · have hj_vert : j ∈ b.verts := hij.2.2.1
        obtain ⟨z, hz, rfl⟩ :=
          (labeledBallGather_mem_verts_iff G (fun v => (id v, lab v)) (T + 1) u j).mp hj_vert
        have huz : G.Adj u z :=
          ((labeledBallGather_toGraph_adj_iff G hid lab T u u z).mp hij).1
        -- Pull the `b.toGraph` walk of length `≤ r` from `id z` to `i` back to `G`
        have hne : b.toGraph.edist (id z) i ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top r) hji
        obtain ⟨p, hp⟩ := b.toGraph.exists_walk_of_edist_ne_top hne
        have hplen : p.length ≤ r := Nat.cast_le.mp (hp.symm ▸ hji)
        suffices hpull : ∀ {k₁ k₂ : ℕ} (q : b.toGraph.Walk k₁ k₂) (a : V),
            id a = k₁ → ∃ w : V, id w = k₂ ∧ G.edist a w ≤ (q.length : ℕ∞) by
          obtain ⟨w, rfl, hzw⟩ := hpull p z rfl
          refine ⟨w, ?_, rfl⟩
          rw [mem_closedBall_iff]
          calc
            G.edist u w ≤ G.edist u z + G.edist z w := G.edist_triangle
            _ ≤ 1 + (r : ℕ∞) := add_le_add (by rw [edist_eq_one_iff_adj.mpr huz])
                (le_trans hzw (Nat.cast_le.mpr hplen))
            _ = ((r + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]
        intro k₁ k₂ q
        induction q with
        | nil =>
          intro a ha
          exact ⟨a, ha, by simp⟩
        | @cons m₁ m₂ m₃ hm₁₂ q' ihq =>
          intro a ha
          subst ha
          have hm₂_vert : m₂ ∈ b.verts := hm₁₂.2.2.1
          obtain ⟨a', _, rfl⟩ :=
            (labeledBallGather_mem_verts_iff G (fun v => (id v, lab v)) (T + 1) u m₂).mp hm₂_vert
          have haa' : G.Adj a a' :=
            ((labeledBallGather_toGraph_adj_iff G hid lab T u a a').mp hm₁₂).1
          obtain ⟨w, rfl, hrest⟩ := ihq a' rfl
          refine ⟨w, rfl, ?_⟩
          calc
            G.edist a w ≤ G.edist a a' + G.edist a' w := G.edist_triangle
            _ ≤ 1 + (q'.length : ℕ∞) := add_le_add (by rw [edist_eq_one_iff_adj.mpr haa']) hrest
            _ = ((q'.length + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]
    · rintro ⟨w, hw, rfl⟩
      have hne_uw : G.edist u w ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top (r + 1)) (mem_closedBall_iff.mp hw)
      obtain ⟨q0, hq0⟩ := G.exists_walk_of_edist_ne_top hne_uw
      have hq0len : q0.length ≤ r + 1 :=
        Nat.cast_le.mp (hq0.symm ▸ mem_closedBall_iff.mp hw)
      cases q0 with
      | nil =>
        left
        have : id u ∈ id '' closedBall G r u := ⟨u, self_mem_closedBall G r u, rfl⟩
        rw [← ih (by omega)] at this
        exact mem_closedBall_iff.mp this
      | @cons _ z' _ huz' q1 =>
        right
        have hq1len : q1.length ≤ r := by simp only [Walk.length_cons] at hq0len; omega
        have hadj' : b.toGraph.Adj (id u) (id z') :=
          (labeledBallGather_toGraph_adj_iff G hid lab T u u z').mpr
            ⟨huz', Or.inl (self_mem_closedBall G T u)⟩
        have hlift : ∀ {a c : V} (q : G.Walk a c) (d : ℕ),
            a ∈ closedBall G d u → d + q.length ≤ T + 1 →
            b.toGraph.edist (id a) (id c) ≤ (q.length : ℕ∞) := by
          intro a c q
          induction q with
          | nil =>
            intro _ _ _
            simp
          | @cons x y c' hxy q' ihq =>
            intro d hx hdlen
            simp only [Walk.length_cons] at hdlen
            have hxT : x ∈ closedBall G T u := closedBall_mono (by omega) u hx
            have hxy_b : b.toGraph.Adj (id x) (id y) :=
              (labeledBallGather_toGraph_adj_iff G hid lab T u x y).mpr ⟨hxy, Or.inl hxT⟩
            have hy_ball : y ∈ closedBall G (d + 1) u := by
              rw [mem_closedBall_iff]
              calc
                G.edist u y ≤ G.edist u x + G.edist x y := G.edist_triangle
                _ ≤ (d : ℕ∞) + 1 :=
                  add_le_add (mem_closedBall_iff.mp hx) (by rw [edist_eq_one_iff_adj.mpr hxy])
                _ = ((d + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]
            have hrest := ihq (d + 1) hy_ball (by omega)
            calc
              b.toGraph.edist (id x) (id c') ≤
                  b.toGraph.edist (id x) (id y) + b.toGraph.edist (id y) (id c') :=
                b.toGraph.edist_triangle
              _ ≤ 1 + (q'.length : ℕ∞) :=
                add_le_add (by rw [edist_eq_one_iff_adj.mpr hxy_b]) hrest
              _ = ((q'.length + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]
        have hz'_ball : z' ∈ closedBall G 1 u := by
          rw [mem_closedBall_iff, edist_eq_one_iff_adj.mpr huz']
          rfl
        exact ⟨id z', hadj',
          le_trans (hlift q1 1 hz'_ball (by omega)) (Nat.cast_le.mpr hq1len)⟩

/-- After `T + 1` rounds of `labeledBallGatherProtocol`, for every `r ≤ T`, the induced subgraph
on `closedBall b.toGraph r b.center` is canonically isomorphic to `G.induce (closedBall G r u)`. -/
noncomputable def labeledBallGather_ballIso {V : Type*} {L : Type} [DecidableEq L]
    (G : SimpleGraph V) [G.LocallyFinite] {id : V → ℕ} (hid : Function.Injective id)
    (lab : V → L) (T : ℕ) (u : V) {r : ℕ} (hr : r ≤ T) :
    G.induce (closedBall G r u) ≃g
      ((labeledBallGatherProtocol L).run G (fun v => (id v, lab v)) (T + 1) u).toGraph.induce
        (closedBall
          ((labeledBallGatherProtocol L).run G (fun v => (id v, lab v)) (T + 1) u).toGraph r
          ((labeledBallGatherProtocol L).run G (fun v => (id v, lab v)) (T + 1) u).center) :=
  let b := (labeledBallGatherProtocol L).run G (fun v => (id v, lab v)) (T + 1) u
  have hball := labeledBallGather_closedBall_eq G hid lab T u (r := r) (by omega)
  { toEquiv :=
      { toFun := fun x => ⟨id x.1, hball ▸ ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y =>
          have hy : y.1 ∈ id '' closedBall G r u := hball ▸ y.2
          ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩
        left_inv := fun x => by
          apply Subtype.ext
          have hy : id x.1 ∈ id '' closedBall G r u := ⟨x.1, x.2, rfl⟩
          exact hid (Classical.choose_spec hy).2
        right_inv := fun y => by
          apply Subtype.ext
          have hy : y.1 ∈ id '' closedBall G r u := hball ▸ y.2
          exact (Classical.choose_spec hy).2 }
    map_rel_iff' := by
      intro x y
      change b.toGraph.Adj (id x.1) (id y.1) ↔ G.Adj x.1 y.1
      rw [labeledBallGather_toGraph_adj_iff G hid lab T u x.1 y.1]
      exact ⟨fun h => h.1, fun h => ⟨h, Or.inl (closedBall_mono hr u x.2)⟩⟩ }

/-- `closedBall b.toGraph r b.center` is always finite (in fact contained in `insert b.center
b.verts`). -/
theorem LabeledBall.closedBall_subset_insert_verts {L : Type} (b : LabeledBall L) (r : ℕ) :
    closedBall b.toGraph r b.center ⊆ (insert b.center b.verts : Finset ℕ) := by
  intro i hi
  by_cases heq : i = b.center
  · subst heq; simp
  · have hne : b.toGraph.edist b.center i ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top r) (mem_closedBall_iff.mp hi)
    obtain ⟨p, _⟩ := b.toGraph.exists_walk_of_edist_ne_top hne
    have hverts : ∀ {a c : ℕ} (q : b.toGraph.Walk a c), a ≠ c → c ∈ b.verts := by
      intro a c q
      induction q with
      | nil => intro h; exact absurd rfl h
      | @cons x y z hxy q' ih =>
        intro _
        by_cases hyz : y = z
        · subst hyz; exact hxy.2.2.1
        · exact ih hyz
    exact Finset.mem_insert_of_mem (hverts p (Ne.symm heq))

/-- Finite instance on `closedBall b.toGraph r b.center`. -/
noncomputable instance LabeledBall.instFintypeClosedBall {L : Type} (b : LabeledBall L) (r : ℕ) :
    Fintype (closedBall b.toGraph r b.center) :=
  Set.Finite.fintype ((insert b.center b.verts : Finset ℕ).finite_toSet.subset
    (b.closedBall_subset_insert_verts r))

end BallGathering

/-! ### 4. Impossibility of `0`-Uniform Approximations on Trees (`main.tex:299`) -/

section ZeroUniformImpossibility

/-- The depth-2 tree `T_{a, b}` from `main.tex:299`: a root (`Sum.inl ()`), `a` depth-1 vertices
(`Sum.inr (Sum.inl i)`), and `b` depth-2 leaves (`Sum.inr (Sum.inr (i, j))`) attached to each
depth-1 vertex `i`. -/
def depthTwoTree (a b : ℕ) : SimpleGraph (Unit ⊕ Fin a ⊕ (Fin a × Fin b)) where
  Adj u v :=
    match u, v with
    | Sum.inl (), Sum.inr (Sum.inl _) => True
    | Sum.inr (Sum.inl _), Sum.inl () => True
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (i', _)) => i = i'
    | Sum.inr (Sum.inr (i', _)), Sum.inr (Sum.inl i) => i = i'
    | _, _ => False
  symm := ⟨by
    rintro (⟨⟩ | i | ⟨i, j⟩) (⟨⟩ | i' | ⟨i', j'⟩) h <;> exact h⟩
  loopless := ⟨by
    rintro (⟨⟩ | i | ⟨i, j⟩) h <;> exact h⟩

/-- `depthTwoTree a b` is connected. -/
theorem depthTwoTree_connected (a b : ℕ) : (depthTwoTree a b).Connected := by
  refine ⟨fun u v => ?_⟩
  have hroot : ∀ w, (depthTwoTree a b).Reachable (Sum.inl ()) w := by
    rintro (⟨⟩ | i | ⟨i, j⟩)
    · exact Reachable.refl _
    · exact Adj.reachable trivial
    · exact (Adj.reachable (v := Sum.inr (Sum.inl i)) trivial).trans
        (Adj.reachable rfl)
  exact (hroot u).symm.trans (hroot v)

/-- `depthTwoTree a b` is acyclic, hence a tree. -/
theorem depthTwoTree_isTree (a b : ℕ) : (depthTwoTree a b).IsTree := by
  refine ⟨depthTwoTree_connected a b, fun v c hc => ?_⟩
  -- Every vertex `w` has a unique path to the root; no simple cycle can exist.
  -- Check by case analysis on the first step of a cycle starting at a leaf, depth-1, or root:
  -- since every leaf has degree 1 and every depth-1 vertex has only the root and leaves as
  -- neighbors, any cycle must pass through a depth-1 vertex and return immediately.
  have hleaf_deg : ∀ (i : Fin a) (j : Fin b) (w : Unit ⊕ Fin a ⊕ (Fin a × Fin b)),
      (depthTwoTree a b).Adj (Sum.inr (Sum.inr (i, j))) w → w = Sum.inr (Sum.inl i) := by
    rintro i j (⟨⟩ | i' | ⟨i', j'⟩) h
    · exact h.elim
    · cases h; rfl
    · exact h.elim
  have hmid_nbhd : ∀ (i : Fin a) (w : Unit ⊕ Fin a ⊕ (Fin a × Fin b)),
      (depthTwoTree a b).Adj (Sum.inr (Sum.inl i)) w →
        w = Sum.inl () ∨ ∃ j : Fin b, w = Sum.inr (Sum.inr (i, j)) := by
    rintro i (⟨⟩ | i' | ⟨i', j'⟩) h
    · exact Or.inl rfl
    · exact h.elim
    · cases h; exact Or.inr ⟨j', rfl⟩
  have hroot_nbhd : ∀ (w : Unit ⊕ Fin a ⊕ (Fin a × Fin b)),
      (depthTwoTree a b).Adj (Sum.inl ()) w → ∃ i : Fin a, w = Sum.inr (Sum.inl i) := by
    rintro (⟨⟩ | i | ⟨i, j⟩) h
    · exact h.elim
    · exact ⟨i, rfl⟩
    · exact h.elim
  -- Any cycle `c` has length ≥ 3 and no repeated edges/vertices; in `depthTwoTree`, no vertex of
  -- degree 1 can lie on a cycle, so `c` stays inside `{root} ∪ depth-1`, which is a star!
  have hnot_leaf : ∀ (i : Fin a) (j : Fin b), Sum.inr (Sum.inr (i, j)) ∉ c.support := by
    intro i j hmem
    classical
    let c' := c.rotate (Sum.inr (Sum.inr (i, j))) hmem
    have hc' : c'.IsCycle := (Walk.isCycle_rotate hmem).mpr hc
    have hlast_edge : ∀ {u w : Unit ⊕ Fin a ⊕ (Fin a × Fin b)}
        (q : (depthTwoTree a b).Walk u w),
        w = Sum.inr (Sum.inr (i, j)) → 1 ≤ q.length →
        s(Sum.inr (Sum.inl i), Sum.inr (Sum.inr (i, j))) ∈ q.edges := by
      intro u w q
      induction q with
      | nil => intro _ h; simp at h
      | @cons x y z hxy q' ih =>
        intro hz _
        subst hz
        cases q' with
        | nil =>
          have hx : x = Sum.inr (Sum.inl i) := hleaf_deg i j x hxy.symm
          subst hx
          simp [Walk.edges_cons]
        | cons hyz q'' =>
          exact List.mem_cons_of_mem _ (ih rfl (by simp))
    cases hce : c' with
    | nil => exact hc'.ne_nil hce
    | @cons _ w _ h1 q =>
      have hw : w = Sum.inr (Sum.inl i) := hleaf_deg i j w h1
      subst hw
      have hqlen : 1 ≤ q.length := by
        have hlen := hc'.three_le_length
        rw [hce, Walk.length_cons] at hlen
        omega
      have hmem_e : s(Sum.inr (Sum.inl i), Sum.inr (Sum.inr (i, j))) ∈ q.edges :=
        hlast_edge q rfl hqlen
      have hnd := hc'.edges_nodup
      rw [hce, Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1 (Sym2.eq_swap ▸ hmem_e)
  -- Now every vertex on `c` is either `root` or depth-1; every edge connects `root` and depth-1,
  -- so `root` must appear twice in `c.support.tail` (since `c.length ≥ 3`), contradiction!
  rcases v with ⟨⟩ | i | ⟨i, j⟩
  · cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ w₁ _ h1 q1 =>
      obtain ⟨i₁, rfl⟩ := hroot_nbhd w₁ h1
      cases q1 with
      | @cons _ w₂ _ h2 q2 =>
        have hw2 : w₂ = Sum.inl () := by
          rcases hmid_nbhd i₁ w₂ h2 with rfl | ⟨j, rfl⟩
          · rfl
          · exact (hnot_leaf i₁ j (by simp)).elim
        subst hw2
        cases q2 with
        | nil =>
          have := hc.three_le_length; simp at this
        | @cons _ w₃ _ h3 q3 =>
          have hnd := hc.support_nodup
          simp [Walk.support_cons] at hnd
  · cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ w₁ _ h1 q1 =>
      have hw1 : w₁ = Sum.inl () := by
        rcases hmid_nbhd i w₁ h1 with rfl | ⟨j, rfl⟩
        · rfl
        · exact (hnot_leaf i j (by simp)).elim
      subst hw1
      cases q1 with
      | @cons _ w₂ _ h2 q2 =>
        obtain ⟨i₂, rfl⟩ := hroot_nbhd w₂ h2
        cases q2 with
        | nil =>
          have := hc.three_le_length; simp at this
        | @cons _ w₃ _ h3 q3 =>
          have hw3 : w₃ = Sum.inl () := by
            rcases hmid_nbhd i₂ w₃ h3 with rfl | ⟨j, rfl⟩
            · rfl
            · exact (hnot_leaf i₂ j (by simp)).elim
          subst hw3
          have hnd := hc.support_nodup
          simp [Walk.support_cons] at hnd
  · exact hnot_leaf i j c.start_mem_support

/-- **Impossibility of `0`-uniform constant-factor MDS approximations on trees** (`main.tex:299`):
if a graph class `C` contains all finite trees, then for every `α : ℝ` no `LOCAL` algorithm is a
`0`-uniform `α`-approximation on `C`. -/
theorem not_isUniformApprox_zero_of_contains_trees {C : GraphClass}
    (htrees : ∀ {n : ℕ} (T : SimpleGraph (Fin n)), T.IsTree → C.mem n T)
    (α : ℝ) (A : LocalMDSAlg) :
    ¬ IsUniformApprox A C 0 α := by
  classical
  intro hA
  set m : ℕ := Nat.ceil (max α 0)
  have hm_ge : α ≤ (m : ℝ) := le_trans (le_max_left α 0) (Nat.le_ceil _)
  let a : ℕ := m + 1
  let b : ℕ := m * m + 3
  let T := depthTwoTree a b
  have hT_tree : T.IsTree := depthTwoTree_isTree a b
  have hT_mem : C.Contains T := by
    let e := Fintype.equivFin (Unit ⊕ Fin a ⊕ (Fin a × Fin b))
    rw [C.contains_iff]
    refine ⟨_, e, htrees (T.comap e.symm) ?_⟩
    let iso : T ≃g T.comap e.symm := { toEquiv := e, map_rel_iff' := by intro x y; simp }
    exact (iso.isTree_iff).mp hT_tree
  let id : (Unit ⊕ Fin a ⊕ (Fin a × Fin b)) → ℕ :=
    fun v => (Fintype.equivFin _ v).val
  have hid : Function.Injective id := Fin.val_injective.comp (Fintype.equivFin _).injective
  obtain ⟨hdom, hunif⟩ := hA.eval hT_mem hid
  set D : Set (Unit ⊕ Fin a ⊕ (Fin a × Fin b)) := A.outputSet T id
  -- `MDS(T) ≤ a`: the `a` depth-1 vertices dominate `T`.
  let midFin : Finset (Unit ⊕ Fin a ⊕ (Fin a × Fin b)) :=
    Finset.univ.image (fun i : Fin a => Sum.inr (Sum.inl i))
  have hmid_dom : Dominates T (midFin : Set _) Set.univ := by
    rw [dominates_iff]
    intro v _
    rcases v with ⟨⟩ | i | ⟨i, j⟩
    · refine mem_closedNbhdSet_iff.mpr (Or.inr ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), ?_, trivial⟩)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
    · exact mem_closedNbhdSet_iff.mpr (Or.inl (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
    · refine mem_closedNbhdSet_iff.mpr (Or.inr ⟨Sum.inr (Sum.inl i), ?_, rfl⟩)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hmdsT : mdsGraph T ≤ a := by
    rw [mdsGraph_eq]
    calc
      mds T Set.univ ≤ midFin.card := mds_le_card hmid_dom
      _ ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_image_le
      _ = a := Fintype.card_fin a
  -- Global approximation bound `|D| ≤ α * a ≤ m * (m + 1)`.
  have hD_le : (D.ncard : ℝ) ≤ (m : ℝ) * (a : ℝ) := by
    have huniv : closedBallSet T 0 Set.univ = Set.univ := by simp
    have h1 := hunif Set.univ
    rw [Set.inter_univ, huniv] at h1
    have hmds_real : (mds T Set.univ : ℝ) ≤ (a : ℝ) :=
      Nat.cast_le.mpr (mdsGraph_eq T ▸ hmdsT)
    calc
      (D.ncard : ℝ) ≤ α * (mds T Set.univ : ℝ) := h1
      _ ≤ (m : ℝ) * (mds T Set.univ : ℝ) :=
        mul_le_mul_of_nonneg_right hm_ge (Nat.cast_nonneg _)
      _ ≤ (m : ℝ) * (a : ℝ) := mul_le_mul_of_nonneg_left hmds_real (Nat.cast_nonneg _)
  -- Every depth-1 vertex must belong to `D`; otherwise its `b` leaves force `|D| > m * (m + 1)`.
  have hall_mid : ∀ i : Fin a, Sum.inr (Sum.inl i) ∈ D := by
    intro i₀
    by_contra hnot
    -- Every leaf `(i₀, j)` has only `Sum.inr (Sum.inl i₀)` as neighbor, so it must be in `D`.
    have hleaves : ∀ j : Fin b, Sum.inr (Sum.inr (i₀, j)) ∈ D := by
      intro j
      rcases mem_closedNbhdSet_iff.mp
        (((dominates_iff T).mp hdom) (Set.mem_univ (Sum.inr (Sum.inr (i₀, j))))) with
        hin | ⟨x, hxD, hxadj⟩
      · exact hin
      · rcases x with ⟨⟩ | i' | ⟨i', j'⟩
        · exact hxadj.elim
        · cases hxadj
          exact absurd hxD hnot
        · exact hxadj.elim
    -- For every other branch `i ≠ i₀`, pick one vertex in `D ∩ ({mid i} ∪ {leaves of i})`.
    have hbranch : ∀ i : Fin a, ∃ v ∈ D,
        v = Sum.inr (Sum.inl i) ∨ ∃ j : Fin b, v = Sum.inr (Sum.inr (i, j)) := by
      intro i
      rcases mem_closedNbhdSet_iff.mp
        (((dominates_iff T).mp hdom) (Set.mem_univ (Sum.inr (Sum.inr (i, ⟨0, by omega⟩))))) with
        hin | ⟨x, hxD, hxadj⟩
      · exact ⟨_, hin, Or.inr ⟨⟨0, by omega⟩, rfl⟩⟩
      · rcases x with ⟨⟩ | i' | ⟨i', j'⟩
        · exact hxadj.elim
        · cases hxadj
          exact ⟨_, hxD, Or.inl rfl⟩
        · exact hxadj.elim
    choose pick hpickD hpickBranch using hbranch
    let L₀ : Finset (Unit ⊕ Fin a ⊕ (Fin a × Fin b)) :=
      Finset.univ.image (fun j : Fin b => Sum.inr (Sum.inr (i₀, j)))
    let P_other : Finset (Unit ⊕ Fin a ⊕ (Fin a × Fin b)) :=
      (Finset.univ.erase i₀).image pick
    have hdisj : Disjoint L₀ P_other := by
      rw [Finset.disjoint_left]
      intro v hvL hvP
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvL
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hvP
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      rcases hpickBranch i with h1 | ⟨j', h1⟩
      · rw [h1] at heq; cases heq
      · rw [h1] at heq; cases heq; exact hne rfl
    have hL₀_card : L₀.card = b := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl), Finset.card_fin]
    have hP_card : P_other.card = a - 1 := by
      have hinj : Set.InjOn pick (Finset.univ.erase i₀ : Set (Fin a)) := by
        intro i₁ _ i₂ _ heq
        rcases hpickBranch i₁ with h1 | ⟨j₁, h1⟩ <;> rcases hpickBranch i₂ with h2 | ⟨j₂, h2⟩
        · rw [h1, h2] at heq; cases heq; rfl
        · rw [h1, h2] at heq; cases heq
        · rw [h1, h2] at heq; cases heq
        · rw [h1, h2] at heq; cases heq; rfl
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_fin]
    have hsub : ((L₀ ∪ P_other : Finset _) : Set _) ⊆ D := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvL | hvP
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvL
        exact hleaves j
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvP
        exact hpickD i
    have hD_ge : b + (a - 1) ≤ D.ncard := by
      have h1 : (L₀ ∪ P_other).card = b + (a - 1) := by
        rw [Finset.card_union_of_disjoint hdisj, hL₀_card, hP_card]
      rw [← h1, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (Set.toFinite D)
    have hD_ge_real : ((b + (a - 1) : ℕ) : ℝ) ≤ (D.ncard : ℝ) := Nat.cast_le.mpr hD_ge
    have hcontra : (m : ℝ) * (a : ℝ) < ((b + (a - 1) : ℕ) : ℝ) := by
      have : m * a < b + (a - 1) := by
        dsimp [a, b]
        nlinarith
      exact_mod_cast this
    linarith
  -- Now take `W = midFin` (size `a = m + 1`), dominated by `{root}` so `MDS(T, N^0[W]) ≤ 1`.
  let rootFin : Finset (Unit ⊕ Fin a ⊕ (Fin a × Fin b)) := {Sum.inl ()}
  have hroot_dom : Dominates T (rootFin : Set _) (midFin : Set _) := by
    rw [dominates_iff]
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact mem_closedNbhdSet_iff.mpr (Or.inr ⟨Sum.inl (), by simp [rootFin], trivial⟩)
  have hmds_mid : mds T (closedBallSet T 0 (midFin : Set _)) ≤ 1 := by
    rw [closedBallSet_zero]
    exact le_trans (mds_le_card hroot_dom) (by simp [rootFin])
  have hmid_sub : (midFin : Set _) ⊆ D := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact hall_mid i
  have hinter_card : (D ∩ (midFin : Set _)).ncard = a := by
    rw [Set.inter_eq_right.mpr hmid_sub, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl), Finset.card_fin]
  have hbound := hunif (midFin : Set _)
  rw [hinter_card] at hbound
  have hmds_le_one : (mds T (closedBallSet T 0 (midFin : Set _)) : ℝ) ≤ 1 := by
    exact_mod_cast hmds_mid
  have hbound' : (a : ℝ) ≤ (m : ℝ) := by
    calc
      (a : ℝ) ≤ α * (mds T (closedBallSet T 0 (midFin : Set _)) : ℝ) := hbound
      _ ≤ (m : ℝ) * (mds T (closedBallSet T 0 (midFin : Set _)) : ℝ) :=
        mul_le_mul_of_nonneg_right hm_ge (Nat.cast_nonneg _)
      _ ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hmds_le_one (Nat.cast_nonneg _)
      _ = (m : ℝ) := mul_one _
  have : (a : ℝ) = (m : ℝ) + 1 := by simp [a]
  linarith

end ZeroUniformImpossibility

end Papers.arxiv_2507_04960
