module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, Mahdi
   Qaempanah, Mohammad Amin Raeisi, "New Parallel and Streaming Algorithms for Directed Densest
   Subgraph", arXiv:2509.21729, https://arxiv.org/abs/2509.21729. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21729.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Word-Counted Synchronous MPC Model, Combinators, and Word Codecs

This module formalizes the synchronous Massively Parallel Computation (MPC) model of
Mitrović–Pan–Qaempanah–Raeisi (`arXiv:2509.21729`, Section 2, `main.tex:374-383`) together with
compositional combinators (`MPCProtocol.seq`, `MPCProtocol.iter`, `TypedRound`), concrete
injective word encodings (`WordCodec`), and an in-place deterministic `B`-ary tree all-reduce and
exclusive prefix-sum protocol (`mpcTreeAllReduce`) running in `2 H` synchronous rounds.

## Main definitions

* `Papers.arxiv_2509_21729.MPCProtocol`: synchronous `N`-machine MPC protocol with per-machine
  word capacity `S` and `R` synchronous communication rounds operating on raw `List ℕ` word
  buffers.
* `Papers.arxiv_2509_21729.MPCProtocol.ValidOn`: strict per-round local-memory, sent-word, and
  received-word capacity bounds `≤ S` on every machine at every round.
* `Papers.arxiv_2509_21729.RandomizedMPCProtocol`: probability distribution (`PMF`) over
  deterministic `MPCProtocol` instances.
* `Papers.arxiv_2509_21729.MPCEdgePartition`: arbitrary initial distribution of the edges of a
  directed graph `G` across `N` machines with at most `S / 2` edges (`≤ S` words) per machine.
* `Papers.arxiv_2509_21729.WordCodec`, `encWordLists`, `decWordLists`: injective length-prefixed
  word-buffer codecs.
* `Papers.arxiv_2509_21729.mpcTreeAllReduce`: in-place deterministic `2 H`-round `B`-ary tree
  all-reduce and exclusive prefix-sum protocol over any associative monoid `(M, op, one)`.

## Main results

* `Papers.arxiv_2509_21729.MPCProtocol.seq_validOn`, `MPCProtocol.seq_run`: compositional
  sequencing preserves `ValidOn` and exact execution semantics.
* `Papers.arxiv_2509_21729.MPCProtocol.iter_validOn`: iterated sequential execution preserves
  `ValidOn`.
* `Papers.arxiv_2509_21729.mpcTreeAllReduce_validOn`, `mpcTreeAllReduce_correct`: `2 H`-round
  `B`-ary tree all-reduce obeys strict `≤ S` memory and bandwidth bounds and computes exact global
  aggregates and exclusive prefix sums on all `N` machines.
-/

public section

namespace Papers.arxiv_2509_21729

section CoreModel

/-- A deterministic synchronous Massively Parallel Computation (MPC) protocol on `N` machines with
per-machine word capacity `S`, running for `R` synchronous rounds and producing distributed output
in `Out`. Machine states and network messages are concrete word buffers `List ℕ`. -/
structure MPCProtocol (N S R : ℕ) (Out : Type*) where
  /-- Initial local state of machine `p` constructed from its local input words. -/
  init : Fin N → List ℕ → List ℕ
  /-- Local computation and outgoing message generation at round `r` on machine `p`: returns
  `(keptState, outbox)` where each `(q, payload)` sends `payload` to machine `q`. -/
  send : Fin R → Fin N → List ℕ → List ℕ × List (Fin N × List ℕ)
  /-- Post-communication local update at round `r` on machine `q` given `(keptState, inbox)`. -/
  recv : Fin R → Fin N → List ℕ → List (Fin N × List ℕ) → List ℕ
  /-- Output extracted from the final distributed machine states. -/
  output : (Fin N → List ℕ) → Out

/-- Synchronous message delivery: collects all `(sender, payload)` pairs addressed to `q`. -/
@[expose] def inboxOf {N : ℕ} (outboxes : Fin N → List (Fin N × List ℕ)) (q : Fin N) :
    List (Fin N × List ℕ) :=
  (List.finRange N).flatMap fun p ↦
    (outboxes p).filterMap fun msg ↦ if msg.1 = q then some (p, msg.2) else none

/-- Synchronous state of all `N` machines after `k ≤ R` rounds of `P` on `input`. -/
@[expose] def MPCProtocol.execAt {N S R : ℕ} {Out : Type*} (P : MPCProtocol N S R Out)
    (input : Fin N → List ℕ) : (k : ℕ) → k ≤ R → Fin N → List ℕ
  | 0, _ => fun p ↦ P.init p (input p)
  | k + 1, hk =>
    let st := P.execAt input k (Nat.le_of_succ_le hk)
    let r : Fin R := ⟨k, hk⟩
    let sent := fun p ↦ P.send r p (st p)
    fun q ↦ P.recv r q (sent q).1 (inboxOf (fun p ↦ (sent p).2) q)

/-- Final distributed state after all `R` rounds of `P`. -/
@[expose] def MPCProtocol.finalState {N S R : ℕ} {Out : Type*} (P : MPCProtocol N S R Out)
    (input : Fin N → List ℕ) : Fin N → List ℕ :=
  P.execAt input R le_rfl

/-- Output of `P` after running `R` synchronous rounds on `input`. -/
@[expose] def MPCProtocol.run {N S R : ℕ} {Out : Type*} (P : MPCProtocol N S R Out)
    (input : Fin N → List ℕ) : Out :=
  P.output (P.finalState input)

/-- Word cost of an outbox or inbox: charges `1` routing-address word plus payload length per
message. -/
@[expose] def msgListWords {N : ℕ} (msgs : List (Fin N × List ℕ)) : ℕ :=
  (msgs.map fun m ↦ m.2.length + 1).sum

/-- Expansion of `inboxOf` as a `flatMap` over all senders. -/
theorem inboxOf_eq {N : ℕ} (outboxes : Fin N → List (Fin N × List ℕ)) (q : Fin N) :
    inboxOf outboxes q =
      (List.finRange N).flatMap fun p ↦
        (outboxes p).filterMap fun msg ↦ if msg.1 = q then some (p, msg.2) else none :=
  rfl

/-- Initial state at round `0` of `MPCProtocol.execAt`. -/
theorem MPCProtocol.execAt_zero {N S R : ℕ} {Out : Type*} (P : MPCProtocol N S R Out)
    (input : Fin N → List ℕ) (hk : 0 ≤ R) :
    P.execAt input 0 hk = fun p ↦ P.init p (input p) :=
  rfl

/-- Single-round transition of `MPCProtocol.execAt`. -/
theorem MPCProtocol.execAt_succ {N S R : ℕ} {Out : Type*} (P : MPCProtocol N S R Out)
    (input : Fin N → List ℕ) (k : ℕ) (hk : k + 1 ≤ R) :
    P.execAt input (k + 1) hk =
      let st := P.execAt input k (Nat.le_of_succ_le hk)
      let r : Fin R := ⟨k, hk⟩
      let sent := fun p ↦ P.send r p (st p)
      fun q ↦ P.recv r q (sent q).1 (inboxOf (fun p ↦ (sent p).2) q) :=
  rfl

/-- `finalState` equals `execAt` at the terminal round `R`. -/
theorem MPCProtocol.finalState_eq {N S R : ℕ} {Out : Type*} (P : MPCProtocol N S R Out)
    (input : Fin N → List ℕ) :
    P.finalState input = P.execAt input R le_rfl :=
  rfl

/-- `run` applies `output` to `finalState`. -/
theorem MPCProtocol.run_eq {N S R : ℕ} {Out : Type*} (P : MPCProtocol N S R Out)
    (input : Fin N → List ℕ) :
    P.run input = P.output (P.finalState input) :=
  rfl

/-- Empty message list has `0` word cost. -/
theorem msgListWords_nil {N : ℕ} : msgListWords (N := N) [] = 0 :=
  rfl

/-- Word cost of a single message `(dst, payload)`. -/
theorem msgListWords_singleton {N : ℕ} (m : Fin N × List ℕ) :
    msgListWords [m] = m.2.length + 1 := by
  simp [msgListWords]

/-- Additivity of `msgListWords` over `List.append`. -/
theorem msgListWords_append {N : ℕ} (ms₁ ms₂ : List (Fin N × List ℕ)) :
    msgListWords (ms₁ ++ ms₂) = msgListWords ms₁ + msgListWords ms₂ := by
  simp [msgListWords, List.map_append, List.sum_append]

/-- Additivity of `msgListWords` over `List.flatMap`. -/
theorem msgListWords_flatMap {N : ℕ} {α : Type*} (l : List α) (f : α → List (Fin N × List ℕ)) :
    msgListWords (l.flatMap f) = (l.map fun p ↦ msgListWords (f p)).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, msgListWords_append, List.map_cons, List.sum_cons, ih]

/-- `msgListWords` depends only on the payload lengths (`Prod.snd`). -/
theorem msgListWords_eq_sum_snd {N : ℕ} (msgs : List (Fin N × List ℕ)) :
    msgListWords msgs = ((msgs.map Prod.snd).map fun w ↦ w.length + 1).sum := by
  dsimp only [msgListWords]
  rw [List.map_map]
  rfl

/-- Strict per-round MPC memory and communication capacity invariant: on `input`, every machine
holds at most `S` words initially and after every round, and sends and receives at most `S` words
in every synchronous round. -/
structure MPCProtocol.ValidOn {N S R : ℕ} {Out : Type*} (P : MPCProtocol N S R Out)
    (input : Fin N → List ℕ) : Prop where
  /-- Every machine's initial input fits in `S` words. -/
  input_le : ∀ p, (input p).length ≤ S
  /-- Every machine's local state after every round `k ≤ R` fits in `S` words. -/
  state_le : ∀ k (hk : k ≤ R) p, (P.execAt input k hk p).length ≤ S
  /-- Every machine sends at most `S` words in every round `r : Fin R`. -/
  send_le : ∀ (r : Fin R) (p : Fin N),
    msgListWords (P.send r p (P.execAt input r.val r.isLt.le p)).2 ≤ S
  /-- Every machine receives at most `S` words in every round `r : Fin R`. -/
  recv_le : ∀ (r : Fin R) (q : Fin N),
    msgListWords
      (inboxOf (fun p ↦ (P.send r p (P.execAt input r.val r.isLt.le p)).2) q) ≤ S

/-- Every machine's final state after a valid protocol fits in `S` words. -/
theorem MPCProtocol.ValidOn.finalState_le {N S R : ℕ} {Out : Type*}
    {P : MPCProtocol N S R Out} {input : Fin N → List ℕ}
    (h : P.ValidOn input) (p : Fin N) : (P.finalState input p).length ≤ S :=
  h.state_le R le_rfl p

/-- A randomized synchronous MPC protocol: a probability distribution (`PMF`) over deterministic
`MPCProtocol` instances. -/
abbrev RandomizedMPCProtocol (N S R : ℕ) (Out : Type*) : Type _ :=
  PMF (MPCProtocol N S R Out)

/-- Arbitrary initial distribution of the directed edges of `G` across `N` machines, with at most
`S / 2` edges (`≤ S` words) on each machine. -/
structure MPCEdgePartition {V : Type*} (N S : ℕ) (G : Digraph V) where
  /-- Edges initially stored on machine `p`. -/
  edges : Fin N → List (V × V)
  /-- No machine holds duplicate edges. -/
  nodup : ∀ p, (edges p).Nodup
  /-- Distinct machines hold disjoint edge sets. -/
  disjoint : ∀ p₁ p₂ e, e ∈ edges p₁ → e ∈ edges p₂ → p₁ = p₂
  /-- The union across all machines equals the edge set of `G`. -/
  mem_iff : ∀ e : V × V, (∃ p, e ∈ edges p) ↔ G.Adj e.1 e.2
  /-- Every machine's edge list fits in `S` words (`2` words per edge). -/
  mem_le : ∀ p, 2 * (edges p).length ≤ S

/-- Encode a list of directed edges into a raw word buffer (`2` words per edge) via `eV`.
-/
def encodeEdgeList {V : Type*} {n : ℕ} (eV : V ≃ Fin n) : List (V × V) → List ℕ
  | [] => []
  | (u, v) :: rest => (eV u).val :: (eV v).val :: encodeEdgeList eV rest

/-- Decode a raw word buffer back into directed edges via `eV : V ≃ Fin n`. -/
def decodeEdgeList {V : Type*} {n : ℕ} (eV : V ≃ Fin n) : List ℕ → List (V × V)
  | a :: b :: rest =>
    if ha : a < n then
      if hb : b < n then (eV.symm ⟨a, ha⟩, eV.symm ⟨b, hb⟩) :: decodeEdgeList eV rest
      else decodeEdgeList eV rest
    else decodeEdgeList eV rest
  | _ => []

/-- Exact word length of `encodeEdgeList`. -/
theorem encodeEdgeList_length {V : Type*} {n : ℕ} (eV : V ≃ Fin n) :
    ∀ es : List (V × V), (encodeEdgeList eV es).length = 2 * es.length
  | [] => rfl
  | _ :: rest => by
      simp only [encodeEdgeList, List.length_cons, encodeEdgeList_length eV rest]
      omega

/-- `decodeEdgeList` is a left inverse to `encodeEdgeList`. -/
theorem decodeEdgeList_encodeEdgeList {V : Type*} {n : ℕ} (eV : V ≃ Fin n) :
    ∀ es : List (V × V), decodeEdgeList eV (encodeEdgeList eV es) = es
  | [] => rfl
  | (u, v) :: rest => by
      simp only [encodeEdgeList, decodeEdgeList, (eV u).isLt, (eV v).isLt, dite_true,
        Fin.eta, Equiv.symm_apply_apply, decodeEdgeList_encodeEdgeList eV rest]

/-- Encode an `MPCEdgePartition` across `N_in` machines and pad to `N ≥ N_in` machines. -/
@[expose] def encodeEdgePartition {V : Type*} {n N_in N S : ℕ} {G : Digraph V}
    (eV : V ≃ Fin n) (_hN : N_in ≤ N) (part : MPCEdgePartition N_in S G) :
    Fin N → List ℕ :=
  fun p ↦ if h : p.val < N_in then encodeEdgeList eV (part.edges ⟨p.val, h⟩) else []

/-- Per-machine value of `encodeEdgePartition`. -/
theorem encodeEdgePartition_apply {V : Type*} {n N_in N S : ℕ} {G : Digraph V}
    (eV : V ≃ Fin n) (hN : N_in ≤ N) (part : MPCEdgePartition N_in S G) (p : Fin N) :
    encodeEdgePartition eV hN part p =
      if h : p.val < N_in then encodeEdgeList eV (part.edges ⟨p.val, h⟩) else [] :=
  rfl

/-- Every machine's encoded input from an `MPCEdgePartition` has length at most `S`. -/
theorem encodeEdgePartition_length_le {V : Type*} {n N_in N S : ℕ} {G : Digraph V}
    (eV : V ≃ Fin n) (hN : N_in ≤ N) (part : MPCEdgePartition N_in S G) (p : Fin N) :
    (encodeEdgePartition eV hN part p).length ≤ S := by
  dsimp only [encodeEdgePartition]
  split_ifs with h
  · rw [encodeEdgeList_length]
    exact part.mem_le ⟨p.val, h⟩
  · exact Nat.zero_le S

/-- Every finite directed graph admits an `MPCEdgePartition` across `⌈2 m / S⌉ + 1` machines
whenever `2 ≤ S`. -/
theorem exists_mpcEdgePartition {V : Type*} [Fintype V] (G : Digraph V) {S : ℕ} (hS : 2 ≤ S) :
    let m := (edgesBetween G Finset.univ Finset.univ).card
    let cap := S / 2
    Nonempty (MPCEdgePartition (m / cap + 1) S G) := by
  classical
  set es := (edgesBetween G Finset.univ Finset.univ).toList
  set m := (edgesBetween G Finset.univ Finset.univ).card
  set cap := S / 2
  have hcap_pos : 0 < cap := by omega
  have hlen : es.length = m := Finset.length_toList _
  have hnd : es.Nodup := Finset.nodup_toList _
  let chunk : Fin (m / cap + 1) → List (V × V) := fun p ↦ (es.drop (p.val * cap)).take cap
  refine ⟨⟨chunk, ?_, ?_, ?_, ?_⟩⟩
  · intro p
    exact hnd.drop.take
  · intro p₁ p₂ e h1 h2
    obtain ⟨i₁, hi₁, he₁⟩ := List.getElem_of_mem h1
    obtain ⟨i₂, hi₂, he₂⟩ := List.getElem_of_mem h2
    have hi₁_cap : i₁ < cap := by
      dsimp only [chunk] at hi₁
      have := List.length_take_le cap (es.drop (p₁.val * cap)); omega
    have hi₂_cap : i₂ < cap := by
      dsimp only [chunk] at hi₂
      have := List.length_take_le cap (es.drop (p₂.val * cap)); omega
    have hidx1 : p₁.val * cap + i₁ < es.length := by
      dsimp only [chunk] at hi₁
      have hlt : i₁ < (es.drop (p₁.val * cap)).length :=
        lt_of_lt_of_le hi₁ (List.length_take_le' _ _)
      rw [List.length_drop] at hlt; omega
    have hidx2 : p₂.val * cap + i₂ < es.length := by
      dsimp only [chunk] at hi₂
      have hlt : i₂ < (es.drop (p₂.val * cap)).length :=
        lt_of_lt_of_le hi₂ (List.length_take_le' _ _)
      rw [List.length_drop] at hlt; omega
    have hget1 : es[p₁.val * cap + i₁]'hidx1 = e := by
      simpa [chunk, List.getElem_take, List.getElem_drop] using he₁
    have hget2 : es[p₂.val * cap + i₂]'hidx2 = e := by
      simpa [chunk, List.getElem_take, List.getElem_drop] using he₂
    have heq_idx : p₁.val * cap + i₁ = p₂.val * cap + i₂ :=
      congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨p₁.val * cap + i₁, hidx1⟩) (a₂ := ⟨p₂.val * cap + i₂, hidx2⟩)
        (hget1.trans hget2.symm))
    have hp_eq : p₁.val = p₂.val := by
      have h1' : (p₁.val * cap + i₁) / cap = p₁.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hcap_pos, Nat.div_eq_of_lt hi₁_cap, add_zero]
      have h2' : (p₂.val * cap + i₂) / cap = p₂.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hcap_pos, Nat.div_eq_of_lt hi₂_cap, add_zero]
      rw [← h1', ← h2', heq_idx]
    exact Fin.ext hp_eq
  · intro e
    constructor
    · rintro ⟨p, hp⟩
      have hmem : e ∈ es := List.mem_of_mem_drop (List.mem_of_mem_take hp)
      rw [Finset.mem_toList, mem_edgesBetween] at hmem
      exact hmem.2.2
    · intro hadj
      have hmem : e ∈ es := by
        rw [Finset.mem_toList, mem_edgesBetween]
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, hadj⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
      have hp_lt : idx / cap < m / cap + 1 := by
        have hle : idx / cap ≤ m / cap := Nat.div_le_div_right (by omega : idx ≤ m)
        omega
      let p : Fin (m / cap + 1) := ⟨idx / cap, hp_lt⟩
      refine ⟨p, ?_⟩
      have hrem : idx % cap < cap := Nat.mod_lt idx hcap_pos
      have hsum : p.val * cap + idx % cap = idx := by
        dsimp only [p]; rw [mul_comm]; exact Nat.div_add_mod idx cap
      have hlen_c : idx % cap < (chunk p).length := by
        dsimp only [chunk]
        rw [List.length_take, List.length_drop]
        omega
      have hget : (chunk p)[idx % cap]'hlen_c = es[idx]'hidx := by
        simp only [chunk, List.getElem_take, List.getElem_drop, hsum]
      rw [← hget]
      exact List.getElem_mem hlen_c
  · intro p
    have hle : (chunk p).length ≤ cap := List.length_take_le cap _
    omega

end CoreModel

section Combinators

/-- Pure local 0-round MPC protocol transforming each machine's local buffer via `f`. -/
def MPCProtocol.localStep {N S : ℕ} (f : Fin N → List ℕ → List ℕ) :
    MPCProtocol N S 0 (Fin N → List ℕ) where
  init := f
  send r := Fin.elim0 r
  recv r := Fin.elim0 r
  output := id

/-- `localStep` is `ValidOn input` whenever inputs and outputs fit in `S` words. -/
theorem MPCProtocol.localStep_validOn {N S : ℕ} (f : Fin N → List ℕ → List ℕ)
    (input : Fin N → List ℕ) (hin : ∀ p, (input p).length ≤ S)
    (hout : ∀ p, (f p (input p)).length ≤ S) :
    (MPCProtocol.localStep (S := S) f).ValidOn input := by
  refine ⟨hin, ?_, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
  intro k hk p
  have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
  subst hk0
  exact hout p

/-- Final state of `localStep`. -/
theorem MPCProtocol.localStep_finalState {N S : ℕ} (f : Fin N → List ℕ → List ℕ)
    (input : Fin N → List ℕ) :
    (MPCProtocol.localStep (S := S) f).finalState input = fun p ↦ f p (input p) := by
  rfl

/-- Post-process the distributed output of an MPC protocol without adding communication rounds. -/
def MPCProtocol.mapOutput {N S R : ℕ} {Out₁ Out₂ : Type*}
    (P : MPCProtocol N S R Out₁) (g : Out₁ → Out₂) : MPCProtocol N S R Out₂ where
  init := P.init
  send := P.send
  recv := P.recv
  output st := g (P.output st)

/-- `mapOutput` preserves `execAt`. -/
theorem MPCProtocol.mapOutput_execAt {N S R : ℕ} {Out₁ Out₂ : Type*}
    (P : MPCProtocol N S R Out₁) (g : Out₁ → Out₂) (input : Fin N → List ℕ) :
    ∀ k (hk : k ≤ R), (P.mapOutput g).execAt input k hk = P.execAt input k hk
  | 0, _ => rfl
  | k + 1, hk => by
      dsimp only [MPCProtocol.execAt]
      rw [MPCProtocol.mapOutput_execAt P g input k (Nat.le_of_succ_le hk)]
      rfl

/-- `mapOutput` preserves `ValidOn`. -/
theorem MPCProtocol.mapOutput_validOn {N S R : ℕ} {Out₁ Out₂ : Type*}
    {P : MPCProtocol N S R Out₁} {input : Fin N → List ℕ}
    (hV : P.ValidOn input) (g : Out₁ → Out₂) : (P.mapOutput g).ValidOn input := by
  refine ⟨hV.input_le, ?_, ?_, ?_⟩
  · intro k hk p; rw [MPCProtocol.mapOutput_execAt]; exact hV.state_le k hk p
  · intro r p; rw [MPCProtocol.mapOutput_execAt]; exact hV.send_le r p
  · intro r q
    have h := hV.recv_le r q
    have heq : (fun p ↦ ((P.mapOutput g).send r p
        ((P.mapOutput g).execAt input r.val r.isLt.le p)).2) =
        fun p ↦ (P.send r p (P.execAt input r.val r.isLt.le p)).2 := by
      funext p; rw [MPCProtocol.mapOutput_execAt]; rfl
    rw [heq]; exact h

/-- `mapOutput` composes with `run`. -/
theorem MPCProtocol.mapOutput_run {N S R : ℕ} {Out₁ Out₂ : Type*}
    (P : MPCProtocol N S R Out₁) (g : Out₁ → Out₂) (input : Fin N → List ℕ) :
    (P.mapOutput g).run input = g (P.run input) := by
  dsimp only [MPCProtocol.run, MPCProtocol.finalState]
  rw [MPCProtocol.mapOutput_execAt]
  rfl

/-- Sequential composition `P₁.seq P₂`: runs `P₁` for `R₁` rounds, applies `P₂.init` locally at
the round boundary (0 extra rounds), and runs `P₂` for `R₂` rounds. -/
def MPCProtocol.seq {N S R₁ R₂ : ℕ} {Out : Type*}
    (P₁ : MPCProtocol N S R₁ (Fin N → List ℕ)) (P₂ : MPCProtocol N S R₂ Out) :
    MPCProtocol N S (R₁ + R₂) Out where
  init p inp :=
    if R₁ = 0 then P₂.init p (P₁.init p inp) else P₁.init p inp
  send r p st :=
    if h : r.val < R₁ then P₁.send ⟨r.val, h⟩ p st
    else P₂.send ⟨r.val - R₁, by omega⟩ p st
  recv r q st inbox :=
    if h : r.val < R₁ then
      let st' := P₁.recv ⟨r.val, h⟩ q st inbox
      if r.val + 1 = R₁ then P₂.init q st' else st'
    else P₂.recv ⟨r.val - R₁, by omega⟩ q st inbox
  output := P₂.output

private theorem seq_execAt_lt {N S R₁ R₂ : ℕ} {Out : Type*}
    (P₁ : MPCProtocol N S R₁ (Fin N → List ℕ)) (P₂ : MPCProtocol N S R₂ Out)
    (input : Fin N → List ℕ) :
    ∀ k (hk : k < R₁),
      (P₁.seq P₂).execAt input k (by omega) = P₁.execAt input k hk.le
  | 0, hk => by
      funext p
      simp only [MPCProtocol.execAt, MPCProtocol.seq, ite_eq_right (by omega : R₁ ≠ 0)]
  | k + 1, hk => by
      have hk' : k < R₁ := by omega
      have hih := seq_execAt_lt P₁ P₂ input k hk'
      funext q
      dsimp only [MPCProtocol.execAt]
      rw [hih]
      simp only [MPCProtocol.seq, hk', dite_true, ite_eq_right (by omega : k + 1 ≠ R₁)]

private theorem execAt_congr {N S R : ℕ} {Out : Type*} (P : MPCProtocol N S R Out)
    (input : Fin N → List ℕ) {k₁ k₂ : ℕ} (h : k₁ = k₂) (h₁ : k₁ ≤ R) (h₂ : k₂ ≤ R) :
    P.execAt input k₁ h₁ = P.execAt input k₂ h₂ := by
  subst h; rfl

private theorem seq_execAt_ge {N S R₁ R₂ : ℕ} {Out : Type*}
    (P₁ : MPCProtocol N S R₁ (Fin N → List ℕ)) (P₂ : MPCProtocol N S R₂ Out)
    (input : Fin N → List ℕ) :
    ∀ j (hj : j ≤ R₂),
      (P₁.seq P₂).execAt input (R₁ + j) (Nat.add_le_add_left hj R₁) =
        P₂.execAt (P₁.finalState input) j hj
  | 0, _ => by
      rcases Nat.eq_zero_or_pos R₁ with rfl | hpos
      · funext p
        simp [MPCProtocol.execAt, MPCProtocol.finalState, MPCProtocol.seq]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have hprev := seq_execAt_lt P₁ P₂ input k (Nat.lt_succ_self k)
        funext q
        dsimp only [Nat.add_zero, MPCProtocol.execAt, MPCProtocol.finalState]
        rw [hprev]
        simp only [MPCProtocol.seq, Nat.lt_succ_self k, dite_true, ↓reduceIte]
  | j + 1, hj => by
      have hih := seq_execAt_ge P₁ P₂ input j (Nat.le_of_succ_le hj)
      have hnot : ¬(R₁ + j < R₁) := by omega
      have hsub : R₁ + j - R₁ = j := by omega
      have hstep : (P₁.seq P₂).execAt input (R₁ + (j + 1)) (Nat.add_le_add_left hj R₁) =
          (P₁.seq P₂).execAt input ((R₁ + j) + 1) (by omega) :=
        execAt_congr _ _ (Nat.add_assoc R₁ j 1).symm _ _
      rw [hstep]
      funext q
      dsimp only [MPCProtocol.execAt]
      rw [hih]
      simp only [MPCProtocol.seq, hnot, dite_false, hsub]

/-- `P₁.seq P₂` runs `P₂` on the final distributed state of `P₁`. -/
theorem MPCProtocol.seq_finalState {N S R₁ R₂ : ℕ} {Out : Type*}
    (P₁ : MPCProtocol N S R₁ (Fin N → List ℕ)) (P₂ : MPCProtocol N S R₂ Out)
    (input : Fin N → List ℕ) :
    (P₁.seq P₂).finalState input = P₂.finalState (P₁.finalState input) :=
  seq_execAt_ge P₁ P₂ input R₂ le_rfl

/-- `P₁.seq P₂` runs `P₂` on the final distributed state of `P₁`. -/
theorem MPCProtocol.seq_run {N S R₁ R₂ : ℕ} {Out : Type*}
    (P₁ : MPCProtocol N S R₁ (Fin N → List ℕ)) (P₂ : MPCProtocol N S R₂ Out)
    (input : Fin N → List ℕ) :
    (P₁.seq P₂).run input = P₂.run (P₁.finalState input) := by
  dsimp only [MPCProtocol.run]
  rw [MPCProtocol.seq_finalState]
  rfl

/-- Sequential composition preserves `ValidOn`. -/
theorem MPCProtocol.seq_validOn {N S R₁ R₂ : ℕ} {Out : Type*}
    {P₁ : MPCProtocol N S R₁ (Fin N → List ℕ)} {P₂ : MPCProtocol N S R₂ Out}
    {input : Fin N → List ℕ}
    (h1 : P₁.ValidOn input) (h2 : P₂.ValidOn (P₁.finalState input)) :
    (P₁.seq P₂).ValidOn input := by
  refine ⟨h1.input_le, ?_, ?_, ?_⟩
  · intro k hk p
    by_cases hlt : k < R₁
    · rw [seq_execAt_lt P₁ P₂ input k hlt]
      exact h1.state_le k hlt.le p
    · have hj : k - R₁ ≤ R₂ := by omega
      have hst : (P₁.seq P₂).execAt input k hk = P₂.execAt (P₁.finalState input) (k - R₁) hj := by
        rw [execAt_congr _ _ (by omega : k = R₁ + (k - R₁)) hk (Nat.add_le_add_left hj R₁)]
        exact seq_execAt_ge P₁ P₂ input (k - R₁) hj
      rw [hst]
      exact h2.state_le (k - R₁) hj p
  · intro r p
    by_cases hlt : r.val < R₁
    · rw [seq_execAt_lt P₁ P₂ input r.val hlt]
      simpa [MPCProtocol.seq, hlt] using h1.send_le ⟨r.val, hlt⟩ p
    · have hj : r.val - R₁ < R₂ := by omega
      have hst : (P₁.seq P₂).execAt input r.val r.isLt.le =
          P₂.execAt (P₁.finalState input) (r.val - R₁) hj.le := by
        rw [execAt_congr _ _ (by omega : r.val = R₁ + (r.val - R₁)) r.isLt.le
          (Nat.add_le_add_left hj.le R₁)]
        exact seq_execAt_ge P₁ P₂ input (r.val - R₁) hj.le
      rw [hst]
      simpa [MPCProtocol.seq, hlt] using h2.send_le ⟨r.val - R₁, hj⟩ p
  · intro r q
    by_cases hlt : r.val < R₁
    · have hst := seq_execAt_lt P₁ P₂ input r.val hlt
      have heq : (fun p ↦ ((P₁.seq P₂).send r p ((P₁.seq P₂).execAt input r.val r.isLt.le p)).2) =
          fun p ↦ (P₁.send ⟨r.val, hlt⟩ p (P₁.execAt input r.val hlt.le p)).2 := by
        funext p; rw [hst]; simp [MPCProtocol.seq, hlt]
      rw [heq]
      exact h1.recv_le ⟨r.val, hlt⟩ q
    · have hj : r.val - R₁ < R₂ := by omega
      have hst : (P₁.seq P₂).execAt input r.val r.isLt.le =
          P₂.execAt (P₁.finalState input) (r.val - R₁) hj.le := by
        rw [execAt_congr _ _ (by omega : r.val = R₁ + (r.val - R₁)) r.isLt.le
          (Nat.add_le_add_left hj.le R₁)]
        exact seq_execAt_ge P₁ P₂ input (r.val - R₁) hj.le
      have hfn : (fun p ↦ ((P₁.seq P₂).send r p ((P₁.seq P₂).execAt input r.val r.isLt.le p)).2) =
          fun p ↦ (P₂.send ⟨r.val - R₁, hj⟩ p
            (P₂.execAt (P₁.finalState input) (r.val - R₁) hj.le p)).2 := by
        funext p; rw [hst]; simp [MPCProtocol.seq, hlt]
      rw [hfn]
      exact h2.recv_le ⟨r.val - R₁, hj⟩ q

/-- Transport an MPC protocol across a round-count equality `R₁ = R₂`. -/
def MPCProtocol.castRounds {N S R₁ R₂ : ℕ} {Out : Type*}
    (h : R₁ = R₂) (P : MPCProtocol N S R₁ Out) : MPCProtocol N S R₂ Out :=
  h ▸ P

/-- `castRounds` preserves `run`. -/
theorem MPCProtocol.castRounds_finalState {N S R₁ R₂ : ℕ} {Out : Type*}
    (h : R₁ = R₂) (P : MPCProtocol N S R₁ Out) (input : Fin N → List ℕ) :
    (P.castRounds h).finalState input = P.finalState input := by
  subst h; rfl

/-- `castRounds` preserves `run`. -/
theorem MPCProtocol.castRounds_run {N S R₁ R₂ : ℕ} {Out : Type*}
    (h : R₁ = R₂) (P : MPCProtocol N S R₁ Out) (input : Fin N → List ℕ) :
    (P.castRounds h).run input = P.run input := by
  subst h; rfl

/-- `castRounds` preserves `ValidOn`. -/
theorem MPCProtocol.castRounds_validOn {N S R₁ R₂ : ℕ} {Out : Type*}
    (h : R₁ = R₂) {P : MPCProtocol N S R₁ Out} {input : Fin N → List ℕ}
    (hV : P.ValidOn input) : (P.castRounds h).ValidOn input := by
  subst h; exact hV

/-- Iterated sequential composition of `k` protocols of `R₀` rounds each, producing a
`(k * R₀)`-round protocol. -/
def MPCProtocol.iter {N S R₀ : ℕ} :
    (k : ℕ) → (Fin k → MPCProtocol N S R₀ (Fin N → List ℕ)) →
      MPCProtocol N S (k * R₀) (Fin N → List ℕ)
  | 0, _ => (MPCProtocol.localStep fun _ s ↦ s).castRounds (by simp)
  | k + 1, Ps =>
    ((MPCProtocol.iter k fun i ↦ Ps i.castSucc).seq (Ps (Fin.last k))).castRounds
      (by rw [Nat.succ_mul])

/-- Final state of `MPCProtocol.iter` equals sequential fold of `finalState`. -/
theorem MPCProtocol.iter_finalState {N S R₀ : ℕ} :
    ∀ (k : ℕ) (Ps : Fin k → MPCProtocol N S R₀ (Fin N → List ℕ)) (input : Fin N → List ℕ),
      (MPCProtocol.iter k Ps).finalState input =
        (List.finRange k).foldl (fun st i ↦ (Ps i).finalState st) input
  | 0, _, _ => by
      simp [MPCProtocol.iter, MPCProtocol.castRounds_finalState, MPCProtocol.localStep_finalState]
  | k + 1, Ps, input => by
      rw [MPCProtocol.iter, MPCProtocol.castRounds_finalState, MPCProtocol.seq_finalState,
        MPCProtocol.iter_finalState k (fun i ↦ Ps i.castSucc) input]
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_map]

/-- Iterated sequential composition preserves `ValidOn` whenever each step is `ValidOn` the state
produced by the preceding steps. -/
theorem MPCProtocol.iter_validOn {N S R₀ : ℕ} :
    ∀ (k : ℕ) (Ps : Fin k → MPCProtocol N S R₀ (Fin N → List ℕ)) (input : Fin N → List ℕ),
      (∀ p, (input p).length ≤ S) →
      (∀ i : Fin k,
        let prev := (List.finRange i.val).foldl
          (fun st j ↦ (Ps ⟨j.val, lt_trans j.isLt i.isLt⟩).finalState st) input
        (Ps i).ValidOn prev) →
      (MPCProtocol.iter k Ps).ValidOn input
  | 0, _, input, hin, _ =>
      MPCProtocol.castRounds_validOn _ (MPCProtocol.localStep_validOn _ input hin hin)
  | k + 1, Ps, input, hin, hstep => by
      apply MPCProtocol.castRounds_validOn
      apply MPCProtocol.seq_validOn
      · exact MPCProtocol.iter_validOn k (fun i ↦ Ps i.castSucc) input hin fun i ↦
          hstep i.castSucc
      · rw [MPCProtocol.iter_finalState]
        have hlast := hstep (Fin.last k)
        exact hlast

/-- Single-machine 0-round MPC protocol (for small graphs `n < N₀(ε, δ)` fitting on 1 machine). -/
def MPCProtocol.singleMachine {S : ℕ} {Out : Type*} (eval : List ℕ → Out) :
    MPCProtocol 1 S 0 Out where
  init _ inp := inp
  send r := Fin.elim0 r
  recv r := Fin.elim0 r
  output st := eval (st 0)

/-- `singleMachine` is `ValidOn` whenever machine 0's input fits in `S` words. -/
theorem MPCProtocol.singleMachine_validOn {S : ℕ} {Out : Type*} (eval : List ℕ → Out)
    (input : Fin 1 → List ℕ) (hin : (input 0).length ≤ S) :
    (MPCProtocol.singleMachine (S := S) eval).ValidOn input := by
  refine ⟨fun p ↦ by fin_cases p; exact hin, ?_, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
  intro k hk p
  have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
  subst hk0
  fin_cases p
  exact hin

/-- Output of `singleMachine`. -/
theorem MPCProtocol.singleMachine_run {S : ℕ} {Out : Type*} (eval : List ℕ → Out)
    (input : Fin 1 → List ℕ) :
    (MPCProtocol.singleMachine (S := S) eval).run input = eval (input 0) := by
  rfl

end Combinators

section WordCodecs

/-- Concrete injective encoding of values of type `α` into machine words `List ℕ`. -/
structure WordCodec (α : Type*) where
  /-- Encode a value as a word list. -/
  encode : α → List ℕ
  /-- Decode a word list back into `α`. -/
  decode : List ℕ → α
  /-- Decoding is a left inverse to encoding. -/
  left_inv : ∀ a, decode (encode a) = a

/-- Length-prefixed encoding of a pair of word lists (`1 + a.length + b.length` words). -/
def encPair (a b : List ℕ) : List ℕ :=
  a.length :: (a ++ b)

/-- Inverse of `encPair`. -/
def decPair : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | k :: rest => (rest.take k, rest.drop k)

/-- `decPair` is a left inverse to `encPair`. -/
theorem decPair_encPair (a b : List ℕ) : decPair (encPair a b) = (a, b) := by
  simp [decPair, encPair]

/-- Exact word length of `encPair`. -/
theorem encPair_length (a b : List ℕ) : (encPair a b).length = 1 + a.length + b.length := by
  simp only [encPair, List.length_cons, List.length_append]; omega

/-- Length-prefixed encoding of a list of word lists (`∑ l, (l.length + 1)` words). -/
def encWordLists : List (List ℕ) → List ℕ
  | [] => []
  | l :: rest => l.length :: (l ++ encWordLists rest)

/-- Inverse of `encWordLists`. -/
def decWordLists : List ℕ → List (List ℕ)
  | [] => []
  | k :: rest => rest.take k :: decWordLists (rest.drop k)
termination_by l => l.length
decreasing_by
  simp only [List.length_cons, List.length_drop]
  omega

/-- `decWordLists` is a left inverse to `encWordLists`. -/
theorem decWordLists_encWordLists : ∀ xs : List (List ℕ), decWordLists (encWordLists xs) = xs
  | [] => by simp [encWordLists, decWordLists]
  | l :: rest => by
      rw [encWordLists, decWordLists, List.take_left, List.drop_left,
        decWordLists_encWordLists rest]

/-- Exact word length of `encWordLists`. -/
theorem encWordLists_length :
    ∀ xs : List (List ℕ), (encWordLists xs).length = (xs.map fun l ↦ l.length + 1).sum
  | [] => rfl
  | l :: rest => by
      simp only [encWordLists, List.length_cons, List.length_append, List.map_cons, List.sum_cons,
        encWordLists_length rest]
      omega

/-- Compile a single typed synchronous communication round (with concrete `WordCodec`s for local
states and message payloads) into a genuine 1-round raw-word `MPCProtocol N S 1`. -/
def typedRound {N S : ℕ} {St Msg : Type*}
    (cSt : WordCodec St) (cMsg : WordCodec Msg)
    (sendFn : Fin N → St → St × List (Fin N × Msg))
    (recvFn : Fin N → St → List (Fin N × Msg) → St) :
    MPCProtocol N S 1 (Fin N → List ℕ) where
  init _ raw := raw
  send _ p raw :=
    let res := sendFn p (cSt.decode raw)
    (cSt.encode res.1, res.2.map fun m ↦ (m.1, cMsg.encode m.2))
  recv _ q rawKept rawInbox :=
    let inbox := rawInbox.map fun m ↦ (m.1, cMsg.decode m.2)
    cSt.encode (recvFn q (cSt.decode rawKept) inbox)
  output := id

/-- Exact typed execution of `typedRound`. -/
theorem typedRound_finalState {N S : ℕ} {St Msg : Type*}
    (cSt : WordCodec St) (cMsg : WordCodec Msg)
    (sendFn : Fin N → St → St × List (Fin N × Msg))
    (recvFn : Fin N → St → List (Fin N × Msg) → St)
    (st : Fin N → St) (q : Fin N) :
    (typedRound (S := S) cSt cMsg sendFn recvFn).finalState (fun p ↦ cSt.encode (st p)) q =
      cSt.encode (recvFn q (sendFn q (st q)).1
        ((List.finRange N).flatMap fun p ↦
          ((sendFn p (st p)).2).filterMap fun msg ↦
            if msg.1 = q then some (p, msg.2) else none)) := by
  dsimp only [MPCProtocol.finalState, MPCProtocol.execAt, typedRound]
  rw [cSt.left_inv, cSt.left_inv]
  congr 1
  congr 1
  · simp only [inboxOf, List.map_flatMap]
    congr 1
    funext p
    rw [cSt.left_inv]
    induction (sendFn p (st p)).2 with
    | nil => rfl
    | cons m ms ih =>
      simp only [List.map_cons, List.filterMap_cons]
      split_ifs
      · simp only [List.map_cons, cMsg.left_inv]; exact congrArg _ ih
      · exact ih

/-- `typedRound` is `ValidOn` whenever input states, output states, sent messages, and received
messages fit within `S` words under `cSt` and `cMsg`. -/
theorem typedRound_validOn {N S : ℕ} {St Msg : Type*}
    (cSt : WordCodec St) (cMsg : WordCodec Msg)
    (sendFn : Fin N → St → St × List (Fin N × Msg))
    (recvFn : Fin N → St → List (Fin N × Msg) → St)
    (st : Fin N → St)
    (hin : ∀ p, (cSt.encode (st p)).length ≤ S)
    (hsend : ∀ p, (((sendFn p (st p)).2).map fun m ↦ (cMsg.encode m.2).length + 1).sum ≤ S)
    (hrecv : ∀ q,
      let inQ := (List.finRange N).flatMap fun p ↦
        ((sendFn p (st p)).2).filterMap fun msg ↦ if msg.1 = q then some (p, msg.2) else none
      (inQ.map fun m ↦ (cMsg.encode m.2).length + 1).sum ≤ S)
    (hout : ∀ q,
      let inQ := (List.finRange N).flatMap fun p ↦
        ((sendFn p (st p)).2).filterMap fun msg ↦ if msg.1 = q then some (p, msg.2) else none
      (cSt.encode (recvFn q (sendFn q (st q)).1 inQ)).length ≤ S) :
    (typedRound (S := S) cSt cMsg sendFn recvFn).ValidOn (fun p ↦ cSt.encode (st p)) := by
  refine ⟨hin, ?_, ?_, ?_⟩
  · intro k hk p
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact hin p
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [show (typedRound (S := S) cSt cMsg sendFn recvFn).execAt
          (fun p ↦ cSt.encode (st p)) 1 hk p =
          (typedRound (S := S) cSt cMsg sendFn recvFn).finalState
            (fun p ↦ cSt.encode (st p)) p from rfl,
        typedRound_finalState]
      exact hout p
  · intro r p
    have hr0 : r.val = 0 := by omega
    have hst : (typedRound (S := S) cSt cMsg sendFn recvFn).execAt
        (fun x ↦ cSt.encode (st x)) r.val r.isLt.le p = cSt.encode (st p) := by
      rw [execAt_congr _ _ hr0 r.isLt.le (Nat.zero_le 1)]; rfl
    change msgListWords
      (((sendFn p (cSt.decode ((typedRound (S := S) cSt cMsg sendFn recvFn).execAt
        (fun x ↦ cSt.encode (st x)) r.val r.isLt.le p))).2).map
          fun m ↦ (m.1, cMsg.encode m.2)) ≤ S
    rw [hst, cSt.left_inv]
    simpa [msgListWords, List.map_map, Function.comp_def] using hsend p
  · intro r q
    have hr0 : r.val = 0 := by omega
    have hst : ∀ p, (typedRound (S := S) cSt cMsg sendFn recvFn).execAt
        (fun x ↦ cSt.encode (st x)) r.val r.isLt.le p = cSt.encode (st p) := fun p ↦ by
      rw [execAt_congr _ _ hr0 r.isLt.le (Nat.zero_le 1)]; rfl
    have hfn : (fun p ↦ ((typedRound (S := S) cSt cMsg sendFn recvFn).send r p
        ((typedRound (S := S) cSt cMsg sendFn recvFn).execAt
          (fun x ↦ cSt.encode (st x)) r.val r.isLt.le p)).2) =
        fun p ↦ ((sendFn p (st p)).2).map fun m ↦ (m.1, cMsg.encode m.2) := by
      funext p
      rw [hst p]
      simp [typedRound, cSt.left_inv]
    rw [hfn]
    have heq : msgListWords (inboxOf
        (fun p ↦ ((sendFn p (st p)).2).map fun m ↦ (m.1, cMsg.encode m.2)) q) =
        (((List.finRange N).flatMap fun p ↦
          ((sendFn p (st p)).2).filterMap fun msg ↦
            if msg.1 = q then some (p, msg.2) else none).map
              fun m ↦ (cMsg.encode m.2).length + 1).sum := by
      simp only [msgListWords, inboxOf, List.map_flatMap]
      congr 1
      congr 1
      funext p
      induction (sendFn p (st p)).2 with
      | nil => rfl
      | cons m ms ih =>
        simp only [List.map_cons, List.filterMap_cons]
        split_ifs
        · simp only [List.map_cons]; exact congrArg _ ih
        · exact ih
    rw [heq]
    exact hrecv q

end WordCodecs

end Papers.arxiv_2509_21729
