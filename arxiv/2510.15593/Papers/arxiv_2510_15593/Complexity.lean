module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Sievers, George Skretas, Georg
   Tennigkeit, "Temporal Graph Reconfiguration for Always-Connected Graphs", arXiv:2510.15593,
   https://arxiv.org/abs/2510.15593. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Papers.arxiv_2510_15593.DecisionAlgorithm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# Complexity-Theoretic Formulation of `LCR` and `LCSR` (`LCR ∈ P`)

Binary-encoded decision problems **Layered Connectivity Reconfiguration** (`LCR`, Section 3) and
**Layered Connectivity Shortest Reconfiguration** (`LCSR`, Section 4) of Sievers, Skretas, and
Tennigkeit, *Temporal Graph Reconfiguration for Always-Connected Graphs* (`arXiv:2510.15593`),
formalized in the multi-tape Turing machine complexity framework of `Cslib.Complexity`.

## Main definitions

* `LCRInstance`, `LCSRInstance`: encoded instances of `LCR` and `LCSR`, with lifetimes, vertex
  identifiers, timestamps, and step bounds encoded in binary.
* `encTemporalEdge`, `encLCRInstance`, `encLCSRInstance`: canonical binary encodings into
  `List Bool`.
* `LCRInstance.toTemporalGraph₁`, `LCRInstance.toTemporalGraph₂`: mathematical temporal graphs
  represented by an `LCRInstance`.
* `LCR`, `LCSR`: the decision problems as sets of instances.
* `decideLCR`: executable polynomial-time Boolean decider for `LCR`.

## Main results

* `decideLCR_eq_true_iff`: `decideLCR x = true ↔ x ∈ LCR`.
* `computableInPolyTime_decideLCR`: `decideLCR` is computable in polynomial time.
* `LCR_mem_P` (`thm:main_result`, complexity-theoretic form):
  `LCR ∈ Cslib.Complexity.P encLCRInstance`.
-/

public section

namespace Papers.arxiv_2510_15593

open Turing.MultiTapeTM
open TemporalGraph

/-! ### Encoded Instances and Decision Problems -/

/-- An encoded instance of **Layered Connectivity Reconfiguration** (`LCR`), specifying declared
vertex identifiers, a lifetime `T`, and two temporal edge lists of entries `((u, v), t)`. -/
@[ext]
structure LCRInstance where
  /-- The declared vertices of both temporal graphs (possibly with repetitions). -/
  vertices : List ℕ
  /-- The lifetime `T` (number of snapshots, indexed by `0, …, T - 1`). -/
  lifetime : ℕ
  /-- Temporal edges `((u, v), t)` of the first temporal graph `𝒢₁`. -/
  edges₁ : List ((ℕ × ℕ) × ℕ)
  /-- Temporal edges `((u, v), t)` of the second temporal graph `𝒢₂`. -/
  edges₂ : List ((ℕ × ℕ) × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- An encoded instance of **Layered Connectivity Shortest Reconfiguration** (`LCSR`), pairing an
`LCRInstance` with a maximum reconfiguration length `bound`. -/
@[ext]
structure LCSRInstance where
  /-- The underlying temporal graph reconfiguration instance. -/
  lcr : LCRInstance
  /-- The maximum allowed reconfiguration sequence length `ℓ`. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Standard binary encoding of a temporal edge `((u, v), t)`. -/
def encTemporalEdge : ((ℕ × ℕ) × ℕ) ↪ List Bool :=
  encPair (encPair encNat encNat) encNat

/-- Equality identifying `encTemporalEdge` with the nested pair encoding. -/
theorem encTemporalEdge_eq :
    encTemporalEdge = encPair (encPair encNat encNat) encNat := by
  rfl

/-- Underlying tuple representation of an `LCRInstance`. -/
private def lcrToTuple (x : LCRInstance) :
    (List ℕ × ℕ) × (List ((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ)) :=
  ((x.vertices, x.lifetime), (x.edges₁, x.edges₂))

/-- Tuple encoding corresponding to `lcrToTuple`. -/
private def encLCRTuple :
    ((List ℕ × ℕ) × (List ((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ))) ↪ List Bool :=
  encPair (encPair (encList encNat) encNat)
    (encPair (encList encTemporalEdge) (encList encTemporalEdge))

/-- Standard binary encoding of an `LCRInstance`. -/
def encLCRInstance : LCRInstance ↪ List Bool :=
  Function.Embedding.trans
    ⟨lcrToTuple, fun a b h => by
      cases a; cases b
      simp only [lcrToTuple, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rfl⟩
    encLCRTuple

/-- Standard binary encoding of an `LCSRInstance` (with `bound` encoded in binary). -/
def encLCSRInstance : LCSRInstance ↪ List Bool :=
  Function.Embedding.trans
    ⟨fun x => (x.lcr, x.bound), fun a b h => by
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl⟩
    (encPair encLCRInstance encNat)

/-- The simple graph induced by a temporal edge list `es` at snapshot time `t` on the declared
vertices `verts`. Self-loops and edges with undeclared endpoints are ignored. -/
def snapshotFromList (verts : List ℕ) (es : List ((ℕ × ℕ) × ℕ)) (t : ℕ) :
    SimpleGraph {v // v ∈ verts} where
  Adj u v := u.1 ≠ v.1 ∧ (((u.1, v.1), t) ∈ es ∨ ((v.1, u.1), t) ∈ es)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency in `snapshotFromList verts es t`. -/
theorem snapshotFromList_adj {verts : List ℕ} {es : List ((ℕ × ℕ) × ℕ)} {t : ℕ}
    {u v : {v // v ∈ verts}} :
    (snapshotFromList verts es t).Adj u v ↔
      u.1 ≠ v.1 ∧ (((u.1, v.1), t) ∈ es ∨ ((v.1, u.1), t) ∈ es) :=
  Iff.rfl

/-- The first temporal graph `𝒢₁` represented by an `LCRInstance`. -/
def LCRInstance.toTemporalGraph₁ (x : LCRInstance) :
    TemporalGraph {v // v ∈ x.vertices} x.lifetime where
  snapshot t := snapshotFromList x.vertices x.edges₁ t.val

/-- The second temporal graph `𝒢₂` represented by an `LCRInstance`. -/
def LCRInstance.toTemporalGraph₂ (x : LCRInstance) :
    TemporalGraph {v // v ∈ x.vertices} x.lifetime where
  snapshot t := snapshotFromList x.vertices x.edges₂ t.val

/-- Snapshot `t` of `x.toTemporalGraph₁`. -/
theorem LCRInstance.snapshot_toTemporalGraph₁ (x : LCRInstance) (t : Fin x.lifetime) :
    x.toTemporalGraph₁.snapshot t = snapshotFromList x.vertices x.edges₁ t.val := by
  rfl

/-- Snapshot `t` of `x.toTemporalGraph₂`. -/
theorem LCRInstance.snapshot_toTemporalGraph₂ (x : LCRInstance) (t : Fin x.lifetime) :
    x.toTemporalGraph₂.snapshot t = snapshotFromList x.vertices x.edges₂ t.val := by
  rfl

/-- **Layered Connectivity Reconfiguration (`LCR`, Section 3):** the set of instances whose two
temporal graphs `𝒢₁` and `𝒢₂` are always-connected and mutually reconfigurable. -/
def LCR : Set LCRInstance :=
  {x | Reconfigurable x.toTemporalGraph₁ x.toTemporalGraph₂}

/-- Membership characterization for `LCR`. -/
theorem mem_LCR_iff {x : LCRInstance} :
    x ∈ LCR ↔ Reconfigurable x.toTemporalGraph₁ x.toTemporalGraph₂ :=
  Iff.rfl

/-- **Layered Connectivity Shortest Reconfiguration (`LCSR`, Section 4):** the set of instances
`(𝒢₁, 𝒢₂, ℓ)` admitting a valid reconfiguration sequence from `𝒢₁` to `𝒢₂` of length at most `ℓ`.
-/
def LCSR : Set LCSRInstance :=
  {x | ∃ seq, ValidReconfSeq x.lcr.toTemporalGraph₁ x.lcr.toTemporalGraph₂ seq ∧
    seqLength seq ≤ x.bound}

/-- Membership characterization for `LCSR`. -/
theorem mem_LCSR_iff {x : LCSRInstance} :
    x ∈ LCSR ↔ ∃ seq, ValidReconfSeq x.lcr.toTemporalGraph₁ x.lcr.toTemporalGraph₂ seq ∧
      seqLength seq ≤ x.bound :=
  Iff.rfl

/-! ### Polynomial-Time Encoding Projections and Constructors -/

/-- Projecting `vertices` from an `LCRInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_lcr_vertices :
    ComputableInPolyTime LCRInstance.vertices encLCRInstance (encList encNat) := by
  have ht : ComputableInPolyTime lcrToTuple encLCRInstance encLCRTuple :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.fst (encList encNat) encNat).comp
    ((ComputableInPolyTime.fst (encPair (encList encNat) encNat)
      (encPair (encList encTemporalEdge) (encList encTemporalEdge))).comp ht)

/-- Projecting `lifetime` from an `LCRInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_lcr_lifetime :
    ComputableInPolyTime LCRInstance.lifetime encLCRInstance encNat := by
  have ht : ComputableInPolyTime lcrToTuple encLCRInstance encLCRTuple :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.snd (encList encNat) encNat).comp
    ((ComputableInPolyTime.fst (encPair (encList encNat) encNat)
      (encPair (encList encTemporalEdge) (encList encTemporalEdge))).comp ht)

/-- Projecting `edges₁` from an `LCRInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_lcr_edges₁ :
    ComputableInPolyTime LCRInstance.edges₁ encLCRInstance (encList encTemporalEdge) := by
  have ht : ComputableInPolyTime lcrToTuple encLCRInstance encLCRTuple :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.fst (encList encTemporalEdge) (encList encTemporalEdge)).comp
    ((ComputableInPolyTime.snd (encPair (encList encNat) encNat)
      (encPair (encList encTemporalEdge) (encList encTemporalEdge))).comp ht)

/-- Projecting `edges₂` from an `LCRInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_lcr_edges₂ :
    ComputableInPolyTime LCRInstance.edges₂ encLCRInstance (encList encTemporalEdge) := by
  have ht : ComputableInPolyTime lcrToTuple encLCRInstance encLCRTuple :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.snd (encList encTemporalEdge) (encList encTemporalEdge)).comp
    ((ComputableInPolyTime.snd (encPair (encList encNat) encNat)
      (encPair (encList encTemporalEdge) (encList encTemporalEdge))).comp ht)

/-- Constructing an `LCRInstance` from polynomial-time components is polynomial-time. -/
theorem computableInPolyTime_lcr_mk {α : Type} {enc : α ↪ List Bool}
    {v : α → List ℕ} {T : α → ℕ} {e₁ e₂ : α → List ((ℕ × ℕ) × ℕ)}
    (hv : ComputableInPolyTime v enc (encList encNat))
    (hT : ComputableInPolyTime T enc encNat)
    (he₁ : ComputableInPolyTime e₁ enc (encList encTemporalEdge))
    (he₂ : ComputableInPolyTime e₂ enc (encList encTemporalEdge)) :
    ComputableInPolyTime (fun a => LCRInstance.mk (v a) (T a) (e₁ a) (e₂ a)) enc
      encLCRInstance :=
  ((hv.prod hT).prod (he₁.prod he₂)).of_enc_eq fun _ => rfl

/-- Projecting `lcr` from an `LCSRInstance` is polynomial-time. -/
theorem computableInPolyTime_lcsr_lcr :
    ComputableInPolyTime LCSRInstance.lcr encLCSRInstance encLCRInstance := by
  have ht : ComputableInPolyTime (fun x : LCSRInstance => (x.lcr, x.bound))
      encLCSRInstance (encPair encLCRInstance encNat) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact ht.fst'

/-- Projecting `bound` from an `LCSRInstance` is polynomial-time. -/
theorem computableInPolyTime_lcsr_bound :
    ComputableInPolyTime LCSRInstance.bound encLCSRInstance encNat := by
  have ht : ComputableInPolyTime (fun x : LCSRInstance => (x.lcr, x.bound))
      encLCSRInstance (encPair encLCRInstance encNat) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact ht.snd'

/-- Constructing an `LCSRInstance` from polynomial-time components is polynomial-time. -/
theorem computableInPolyTime_lcsr_mk {α : Type} {enc : α ↪ List Bool}
    {lcr : α → LCRInstance} {bound : α → ℕ}
    (hlcr : ComputableInPolyTime lcr enc encLCRInstance)
    (hbound : ComputableInPolyTime bound enc encNat) :
    ComputableInPolyTime (fun a => LCSRInstance.mk (lcr a) (bound a)) enc encLCSRInstance :=
  (hlcr.prod hbound).of_enc_eq fun _ => rfl

/-! ### Executable Polynomial-Time Decider for `LCR` -/

/-- Executable adjacency test in snapshot `t` of `es`, optionally deleting the undirected edge
`{forb.1, forb.2}` (passing `forb = (0, 0)` deletes no edge because self-loops are excluded). -/
def adjDelBool (es : List ((ℕ × ℕ) × ℕ)) (t : ℕ) (forb : ℕ × ℕ) (u v : ℕ) : Bool :=
  decide (u ≠ v) &&
  !(decide ((u = forb.1 ∧ v = forb.2) ∨ (u = forb.2 ∧ v = forb.1))) &&
  (decide (((u, v), t) ∈ es) || decide (((v, u), t) ∈ es))

/-- One BFS-style expansion step of the reachable vertex list `R` inside `V`. -/
def reachStep (V : List ℕ) (es : List ((ℕ × ℕ) × ℕ)) (t : ℕ) (forb : ℕ × ℕ)
    (R : List ℕ) : List ℕ :=
  V.filter fun v => decide (v ∈ R) || R.any fun w => adjDelBool es t forb w v

/-- Vertices of `V` reachable from `s` in snapshot `t` of `es` with edge `{forb.1, forb.2}`
removed. -/
def reachList (V : List ℕ) (es : List ((ℕ × ℕ) × ℕ)) (t : ℕ) (forb : ℕ × ℕ) (s : ℕ) : List ℕ :=
  (reachStep V es t forb)^[V.length] (V.filter fun v => decide (v = s))

/-- Executable connectivity test for snapshot `t` of `(V, es)`. -/
def isSnapshotConnectedBool (V : List ℕ) (es : List ((ℕ × ℕ) × ℕ)) (t : ℕ) : Bool :=
  !V.isEmpty && V.all fun v => decide (v ∈ reachList V es t (0, 0) (V.headD 0))

/-- Active temporal edges of `es`: edges between distinct declared vertices of `V` whose timestamp
appears in `times`. -/
def activeEdges (V : List ℕ) (times : List ℕ) (es : List ((ℕ × ℕ) × ℕ)) :
    List ((ℕ × ℕ) × ℕ) :=
  es.filter fun p =>
    decide (p.1.1 ∈ V) && decide (p.1.2 ∈ V) && decide (p.1.1 ≠ p.1.2) && decide (p.2 ∈ times)

/-- Executable non-bridge test for an active temporal edge `p = ((u, v), t)` in `(V, es)`. -/
def isNonBridgeEdgeBool (V : List ℕ) (es : List ((ℕ × ℕ) × ℕ)) (p : (ℕ × ℕ) × ℕ) : Bool :=
  decide (p.1.2 ∈ reachList V es p.2 p.1 p.1.1)

/-- Executable test for whether edge `q` crosses the reachability partition of bridge `p` in
`(V, es)`. -/
def isCrossingBool (V : List ℕ) (es : List ((ℕ × ℕ) × ℕ)) (p q : (ℕ × ℕ) × ℕ) : Bool :=
  let R := reachList V es p.2 p.1 p.1.1
  (decide (q.1.1 ∈ R) && !decide (q.1.2 ∈ R)) ||
  (decide (q.1.2 ∈ R) && !decide (q.1.1 ∈ R))

/-- One saturation round of the changeability fixed point on `act`. -/
def changeStep (V : List ℕ) (es : List ((ℕ × ℕ) × ℕ)) (act : List ((ℕ × ℕ) × ℕ))
    (S : List ((ℕ × ℕ) × ℕ)) : List ((ℕ × ℕ) × ℕ) :=
  act.filter fun p =>
    decide (p ∈ S) ||
    (!isNonBridgeEdgeBool V es p && S.any fun q => isCrossingBool V es p q)

/-- The list of changeable active edges computed by iterating `changeStep` `act.length` times. -/
def changeableList (V : List ℕ) (es : List ((ℕ × ℕ) × ℕ)) (act : List ((ℕ × ℕ) × ℕ)) :
    List ((ℕ × ℕ) × ℕ) :=
  (changeStep V es act)^[act.length] (act.filter (isNonBridgeEdgeBool V es))

/-- Executable polynomial-time Boolean decider for `LCR`. -/
def decideLCR (x : LCRInstance) : Bool :=
  if x.lifetime == 0 then
    true
  else if x.vertices.isEmpty then
    false
  else if !(x.vertices.any fun u => x.vertices.any fun v => decide (u ≠ v)) then
    true
  else
    let tCap := min x.edges₁.length x.lifetime
    if !(tCap == x.lifetime) then
      false
    else
      let times := List.range tCap
      let act := activeEdges x.vertices times x.edges₁
      let chg := changeableList x.vertices x.edges₁ act
      times.all (fun t => isSnapshotConnectedBool x.vertices x.edges₁ t) &&
      times.all (fun t => isSnapshotConnectedBool x.vertices x.edges₂ t) &&
      x.vertices.all (fun u => x.vertices.all fun v =>
        times.countP (fun t => adjDelBool x.edges₁ t (0, 0) u v) ==
        times.countP (fun t => adjDelBool x.edges₂ t (0, 0) u v)) &&
      act.all fun p => adjDelBool x.edges₂ p.2 (0, 0) p.1.1 p.1.2 || decide (p ∈ chg)

/-! ### Mathematical Correctness of `decideLCR` -/

private theorem adjDelBool_eq_true_iff_full {V : List ℕ} {es : List ((ℕ × ℕ) × ℕ)} {t : ℕ}
    {u v : {w // w ∈ V}} :
    adjDelBool es t (0, 0) u.1 v.1 = true ↔ (snapshotFromList V es t).Adj u v := by
  simp only [adjDelBool, snapshotFromList_adj, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨hne, _⟩, hadj⟩
    exact ⟨hne, hadj⟩
  · rintro ⟨hne, hadj⟩
    refine ⟨⟨hne, ?_⟩, hadj⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact hne (h1.trans h2.symm)

private theorem adjDelBool_eq_true_iff_del {V : List ℕ} {es : List ((ℕ × ℕ) × ℕ)} {t : ℕ}
    {a b : {w // w ∈ V}} {u v : {w // w ∈ V}} :
    adjDelBool es t (a.1, b.1) u.1 v.1 = true ↔
      ((snapshotFromList V es t).deleteEdges {s(a, b)}).Adj u v := by
  simp only [adjDelBool, SimpleGraph.deleteEdges_adj, snapshotFromList_adj, Set.mem_singleton_iff,
    Sym2.eq_iff, Subtype.ext_iff, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    decide_eq_true_eq, decide_eq_false_iff_not]
  tauto

private theorem reachStep_sublist (V : List ℕ) (es : List ((ℕ × ℕ) × ℕ)) (t : ℕ)
    (forb : ℕ × ℕ) (R : List ℕ) :
    List.Sublist (reachStep V es t forb R) V :=
  List.filter_sublist

private theorem reachStep_iterate_sublist (V : List ℕ) (es : List ((ℕ × ℕ) × ℕ)) (t : ℕ)
    (forb : ℕ × ℕ) (s : ℕ) (k : ℕ) :
    List.Sublist ((reachStep V es t forb)^[k] (V.filter fun v => decide (v = s))) V := by
  cases k with
  | zero => exact List.filter_sublist
  | succ m =>
    rw [Function.iterate_succ_apply']
    exact reachStep_sublist V es t forb _

private theorem mem_reachStep_iterate_iff {V : List ℕ} {es : List ((ℕ × ℕ) × ℕ)} {t : ℕ}
    {forb : ℕ × ℕ} {H : SimpleGraph {w // w ∈ V}}
    (hadj : ∀ u v : {w // w ∈ V}, adjDelBool es t forb u.1 v.1 = true ↔ H.Adj u v)
    {s : {w // w ∈ V}} (k : ℕ) {u : {w // w ∈ V}} :
    u.1 ∈ (reachStep V es t forb)^[k] (V.filter fun v => decide (v = s.1)) ↔
      ∃ w : H.Walk s u, w.length ≤ k := by
  induction k generalizing u with
  | zero =>
    simp only [Function.iterate_zero, id_eq, List.mem_filter, decide_eq_true_eq, u.2, true_and]
    constructor
    · intro hus
      have heq : s = u := Subtype.ext hus.symm
      subst heq
      exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
    · rintro ⟨w, hw⟩
      have h0 : w.length = 0 := Nat.eq_zero_of_le_zero hw
      have heq : s = u := SimpleGraph.Walk.eq_of_length_eq_zero h0
      exact congrArg Subtype.val heq.symm
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    simp only [reachStep, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      u.2, true_and]
    constructor
    · rintro (hm | ⟨w, hwR, hw_adj⟩)
      · obtain ⟨p, hp⟩ := (ih (u := u)).mp hm
        exact ⟨p, hp.trans (Nat.le_succ m)⟩
      · have hwV : w ∈ V := (reachStep_iterate_sublist V es t forb s.1 m).subset hwR
        obtain ⟨p, hp⟩ := (ih (u := ⟨w, hwV⟩)).mp hwR
        have hadj' : H.Adj ⟨w, hwV⟩ u := (hadj ⟨w, hwV⟩ u).mp hw_adj
        exact ⟨p.concat hadj', by rw [SimpleGraph.Walk.length_concat]; omega⟩
    · rintro ⟨p, hp⟩
      have hrev : p.reverse.length ≤ m + 1 := by
        rw [SimpleGraph.Walk.length_reverse]
        exact hp
      exact match p.reverse, hrev with
      | .nil, _ => Or.inl ((ih (u := _)).mpr ⟨SimpleGraph.Walk.nil, Nat.zero_le m⟩)
      | .cons hux q, hlen => by
        rw [SimpleGraph.Walk.length_cons] at hlen
        refine Or.inr ⟨_, (ih (u := _)).mpr ⟨q.reverse, ?_⟩, (hadj _ _).mpr hux.symm⟩
        rw [SimpleGraph.Walk.length_reverse]
        omega

private theorem mem_reachList_iff {V : List ℕ} {es : List ((ℕ × ℕ) × ℕ)} {t : ℕ}
    {forb : ℕ × ℕ} {H : SimpleGraph {w // w ∈ V}}
    (hadj : ∀ u v : {w // w ∈ V}, adjDelBool es t forb u.1 v.1 = true ↔ H.Adj u v)
    {s u : {w // w ∈ V}} :
    u.1 ∈ reachList V es t forb s.1 ↔ H.Reachable s u := by
  rw [reachList, mem_reachStep_iterate_iff hadj V.length]
  constructor
  · rintro ⟨w, _⟩
    exact ⟨w⟩
  · rintro ⟨w⟩
    let q := w.toPath
    refine ⟨q.1, ?_⟩
    have hnodup : q.1.support.Nodup := q.2.support_nodup
    have hcard : q.1.support.length ≤ Fintype.card {w // w ∈ V} := by
      have hfin : q.1.support.toFinset.card ≤ Fintype.card {w // w ∈ V} :=
        Finset.card_le_univ _
      rwa [List.toFinset_card_of_nodup hnodup] at hfin
    have hVcard : Fintype.card {w // w ∈ V} ≤ V.length := by
      classical
      have h1 : Fintype.card {w // w ∈ V} = V.toFinset.card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm)
      rw [h1]
      exact V.toFinset_card_le
    have hlen : q.1.support.length = q.1.length + 1 := SimpleGraph.Walk.length_support q.1
    omega

private theorem isSnapshotConnectedBool_eq_true_iff {V : List ℕ} {es : List ((ℕ × ℕ) × ℕ)}
    {t : ℕ} :
    isSnapshotConnectedBool V es t = true ↔ (snapshotFromList V es t).Connected := by
  cases V with
  | nil =>
    simp only [isSnapshotConnectedBool, List.isEmpty_nil, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, false_iff]
    intro hconn
    obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
    exact List.not_mem_nil hv
  | cons s rest =>
    simp only [isSnapshotConnectedBool, List.isEmpty_cons, Bool.not_false, Bool.true_and,
      List.headD_cons, List.all_eq_true]
    have hs : s ∈ s :: rest := List.mem_cons_self
    constructor
    · intro hall
      refine { preconnected := fun u v => ?_, nonempty := ⟨⟨s, hs⟩⟩ }
      have hu : (snapshotFromList (s :: rest) es t).Reachable ⟨s, hs⟩ u :=
        (mem_reachList_iff (fun a b => adjDelBool_eq_true_iff_full) (s := ⟨s, hs⟩) (u := u)).mp
          (of_decide_eq_true (hall u.1 u.2))
      have hv : (snapshotFromList (s :: rest) es t).Reachable ⟨s, hs⟩ v :=
        (mem_reachList_iff (fun a b => adjDelBool_eq_true_iff_full) (s := ⟨s, hs⟩) (u := v)).mp
          (of_decide_eq_true (hall v.1 v.2))
      exact hu.symm.trans hv
    · intro hconn v hv
      exact decide_eq_true ((mem_reachList_iff (fun a b => adjDelBool_eq_true_iff_full)
        (s := ⟨s, hs⟩) (u := ⟨v, hv⟩)).mpr (hconn ⟨s, hs⟩ ⟨v, hv⟩))

private theorem isNonBridgeEdgeBool_eq_true_iff {x : LCRInstance}
    {u v : {w // w ∈ x.vertices}} {t : Fin x.lifetime}
    (he : (s(u, v), t) ∈ x.toTemporalGraph₁.edges) :
    isNonBridgeEdgeBool x.vertices x.edges₁ ((u.1, v.1), t.val) = true ↔
      x.toTemporalGraph₁.IsNonBridge s(u, v) t := by
  rw [isNonBridgeEdgeBool, decide_eq_true_eq,
    mem_reachList_iff (H := (snapshotFromList x.vertices x.edges₁ t.val).deleteEdges {s(u, v)})
      (fun a b => adjDelBool_eq_true_iff_del),
    isNonBridge_iff, and_iff_right he, LCRInstance.snapshot_toTemporalGraph₁,
    SimpleGraph.isBridge_iff, not_not]

private theorem isCrossingBool_eq_true_iff {x : LCRInstance}
    (h₁ : x.toTemporalGraph₁.AlwaysConnected)
    {u v u' v' : {w // w ∈ x.vertices}} {t : Fin x.lifetime} {t' : ℕ}
    (hb : x.toTemporalGraph₁.IsBridge s(u, v) t) :
    isCrossingBool x.vertices x.edges₁ ((u.1, v.1), t.val) ((u'.1, v'.1), t') = true ↔
      x.toTemporalGraph₁.IsCrossingEdge u v t s(u', v') := by
  have hR : ∀ w : {z // z ∈ x.vertices},
      w.1 ∈ reachList x.vertices x.edges₁ t.val (u.1, v.1) u.1 ↔
        w ∈ x.toTemporalGraph₁.reachComp u s(u, v) t := by
    intro w
    rw [mem_reachList_iff (H := (snapshotFromList x.vertices x.edges₁ t.val).deleteEdges {s(u, v)})
      (fun a b => adjDelBool_eq_true_iff_del), mem_reachComp_iff]
    rfl
  simp only [isCrossingBool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, hR, not_mem_reachComp_iff h₁ hb]
  rw [isCrossingEdge_mk_iff]
  tauto

private theorem changeStep_sublist (V : List ℕ) (es : List ((ℕ × ℕ) × ℕ))
    (act S : List ((ℕ × ℕ) × ℕ)) :
    List.Sublist (changeStep V es act S) act :=
  List.filter_sublist

private theorem changeStep_iterate_sublist (V : List ℕ) (es : List ((ℕ × ℕ) × ℕ))
    (act : List ((ℕ × ℕ) × ℕ)) (k : ℕ) :
    List.Sublist ((changeStep V es act)^[k] (act.filter (isNonBridgeEdgeBool V es))) act := by
  cases k with
  | zero => exact List.filter_sublist
  | succ m =>
    rw [Function.iterate_succ_apply']
    exact changeStep_sublist V es act _

private theorem mem_activeEdges_iff {V : List ℕ} {T : ℕ} {es : List ((ℕ × ℕ) × ℕ)}
    {p : (ℕ × ℕ) × ℕ} :
    p ∈ activeEdges V (List.range T) es ↔
      p ∈ es ∧ p.1.1 ∈ V ∧ p.1.2 ∈ V ∧ p.1.1 ≠ p.1.2 ∧ p.2 < T := by
  simp only [activeEdges, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
  tauto

private theorem exists_activeEdge_of_mem_edges {x : LCRInstance}
    {e : Sym2 {v // v ∈ x.vertices}} {t : Fin x.lifetime}
    (he : (e, t) ∈ x.toTemporalGraph₁.edges) :
    ∃ p ∈ activeEdges x.vertices (List.range x.lifetime) x.edges₁,
      ∃ (hu : p.1.1 ∈ x.vertices) (hv : p.1.2 ∈ x.vertices) (ht : p.2 < x.lifetime),
        s(⟨p.1.1, hu⟩, ⟨p.1.2, hv⟩) = e ∧ (⟨p.2, ht⟩ : Fin x.lifetime) = t := by
  obtain ⟨u, v⟩ := e
  have hadj : u.1 ≠ v.1 ∧ (((u.1, v.1), t.val) ∈ x.edges₁ ∨ ((v.1, u.1), t.val) ∈ x.edges₁) := by
    simpa only [mem_edges_iff, LCRInstance.snapshot_toTemporalGraph₁, SimpleGraph.mem_edgeSet,
      snapshotFromList_adj] using he
  rcases hadj.2 with h1 | h2
  · refine ⟨((u.1, v.1), t.val), mem_activeEdges_iff.mpr ⟨h1, u.2, v.2, hadj.1, t.2⟩,
      u.2, v.2, t.2, rfl, Fin.ext rfl⟩
  · refine ⟨((v.1, u.1), t.val), mem_activeEdges_iff.mpr ⟨h2, v.2, u.2, hadj.1.symm, t.2⟩,
      v.2, u.2, t.2, Sym2.eq_swap, Fin.ext rfl⟩

private theorem edgeCount_le_length_activeEdges (x : LCRInstance) :
    x.toTemporalGraph₁.edgeCount ≤
      (activeEdges x.vertices (List.range x.lifetime) x.edges₁).length := by
  classical
  let act := activeEdges x.vertices (List.range x.lifetime) x.edges₁
  let f : {p // p ∈ act} → Sym2 {v // v ∈ x.vertices} × Fin x.lifetime := fun ⟨p, hp⟩ =>
    let h := mem_activeEdges_iff.mp hp
    (s(⟨p.1.1, h.2.1⟩, ⟨p.1.2, h.2.2.1⟩), ⟨p.2, h.2.2.2.2⟩)
  have hsub : x.toTemporalGraph₁.edgeFinset ⊆ Finset.univ.image f := by
    intro q hq
    rw [mem_edgeFinset] at hq
    obtain ⟨p, hp, hu, hv, ht, heq, hteq⟩ := exists_activeEdge_of_mem_edges hq
    rw [Finset.mem_image]
    refine ⟨⟨p, hp⟩, Finset.mem_univ _, ?_⟩
    exact Prod.ext heq hteq
  calc x.toTemporalGraph₁.edgeCount
      = x.toTemporalGraph₁.edgeFinset.card := edgeCount_eq _
    _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset {p // p ∈ act}).card := Finset.card_image_le
    _ = act.toFinset.card := by
        rw [Finset.card_univ, ← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm)
    _ ≤ act.length := act.toFinset_card_le

private theorem mem_changeStep_iterate_iff {x : LCRInstance}
    (h₁ : x.toTemporalGraph₁.AlwaysConnected) (k : ℕ)
    {p : (ℕ × ℕ) × ℕ} (hp : p ∈ activeEdges x.vertices (List.range x.lifetime) x.edges₁)
    (hu : p.1.1 ∈ x.vertices) (hv : p.1.2 ∈ x.vertices) (ht : p.2 < x.lifetime) :
    p ∈ (changeStep x.vertices x.edges₁
          (activeEdges x.vertices (List.range x.lifetime) x.edges₁))^[k]
        ((activeEdges x.vertices (List.range x.lifetime) x.edges₁).filter
          (isNonBridgeEdgeBool x.vertices x.edges₁)) ↔
      ∃ j ≤ k, x.toTemporalGraph₁.IsKChangeable s(⟨p.1.1, hu⟩, ⟨p.1.2, hv⟩) ⟨p.2, ht⟩ j := by
  have hmem_e : ∀ {q : (ℕ × ℕ) × ℕ}
      (hq : q ∈ activeEdges x.vertices (List.range x.lifetime) x.edges₁)
      (huq : q.1.1 ∈ x.vertices) (hvq : q.1.2 ∈ x.vertices) (htq : q.2 < x.lifetime),
      (s(⟨q.1.1, huq⟩, ⟨q.1.2, hvq⟩), (⟨q.2, htq⟩ : Fin x.lifetime)) ∈
        x.toTemporalGraph₁.edges := by
    intro q hq huq hvq htq
    have hq' := mem_activeEdges_iff.mp hq
    rw [mem_edges_iff, LCRInstance.snapshot_toTemporalGraph₁, SimpleGraph.mem_edgeSet,
      snapshotFromList_adj]
    exact ⟨hq'.2.2.2.1, Or.inl hq'.1⟩
  revert p hp hu hv ht
  induction k with
  | zero =>
    intro p hp hu hv ht
    simp only [Function.iterate_zero, id_eq, List.mem_filter, hp, true_and]
    rw [isNonBridgeEdgeBool_eq_true_iff (hmem_e hp hu hv ht)]
    constructor
    · intro hnb
      exact ⟨0, le_rfl, (isKChangeable_zero_iff h₁).mpr hnb⟩
    · rintro ⟨j, hj, hchg⟩
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      exact (isKChangeable_zero_iff h₁).mp hchg
  | succ m ih =>
    intro p hp hu hv ht
    rw [Function.iterate_succ_apply']
    simp only [changeStep, List.mem_filter, hp, true_and, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true]
    constructor
    · rintro (hm | ⟨hnotnb, q, hqS, hcross⟩)
      · obtain ⟨j, hj, hchg⟩ := (ih hp hu hv ht).mp hm
        exact ⟨j, hj.trans (Nat.le_succ m), hchg⟩
      · have hq_act : q ∈ activeEdges x.vertices (List.range x.lifetime) x.edges₁ :=
          (changeStep_iterate_sublist x.vertices x.edges₁ _ m).subset hqS
        have hq' := mem_activeEdges_iff.mp hq_act
        have hb : x.toTemporalGraph₁.IsBridge s(⟨p.1.1, hu⟩, ⟨p.1.2, hv⟩) ⟨p.2, ht⟩ := by
          rcases isBridge_or_isNonBridge (hmem_e hp hu hv ht) with hb | hnb
          · exact hb
          · exact absurd ((isNonBridgeEdgeBool_eq_true_iff (hmem_e hp hu hv ht)).mpr hnb)
              (by simp [hnotnb])
        obtain ⟨j, hj, hchg_q⟩ := (ih hq_act hq'.2.1 hq'.2.2.1 hq'.2.2.2.2).mp hqS
        have hcross' :
            x.toTemporalGraph₁.IsCrossingEdge ⟨p.1.1, hu⟩ ⟨p.1.2, hv⟩ ⟨p.2, ht⟩
              s(⟨q.1.1, hq'.2.1⟩, ⟨q.1.2, hq'.2.2.1⟩) :=
          (isCrossingBool_eq_true_iff h₁ (t' := q.2) hb).mp hcross
        by_cases hprev : ∃ l ≤ j,
            x.toTemporalGraph₁.IsKChangeable s(⟨p.1.1, hu⟩, ⟨p.1.2, hv⟩) ⟨p.2, ht⟩ l
        · obtain ⟨l, hl, hcl⟩ := hprev
          exact ⟨l, hl.trans (hj.trans (Nat.le_succ m)), hcl⟩
        · refine ⟨j + 1, Nat.succ_le_succ hj, ?_⟩
          rw [isKChangeable_succ_iff (hmem_e hp hu hv ht) (fun l hl hcl => hprev ⟨l, hl, hcl⟩)]
          exact ⟨s(⟨q.1.1, hq'.2.1⟩, ⟨q.1.2, hq'.2.2.1⟩), ⟨q.2, hq'.2.2.2.2⟩, hchg_q, hcross'⟩
    · rintro ⟨j, hj, hchg⟩
      by_cases hjm : j ≤ m
      · exact Or.inl ((ih hp hu hv ht).mpr ⟨j, hjm, hchg⟩)
      · have hjeq : j = m + 1 := by omega
        subst hjeq
        right
        have hnot_le : ∀ l ≤ m,
            ¬x.toTemporalGraph₁.IsKChangeable s(⟨p.1.1, hu⟩, ⟨p.1.2, hv⟩) ⟨p.2, ht⟩ l := by
          intro l hl hcl
          exact hchg.not_lt (by omega) hcl.canTurn
        have hnotnb : isNonBridgeEdgeBool x.vertices x.edges₁ p = false := by
          cases hval : isNonBridgeEdgeBool x.vertices x.edges₁ p with
          | false => rfl
          | true =>
            have hnb := (isNonBridgeEdgeBool_eq_true_iff (hmem_e hp hu hv ht)).mp hval
            exact absurd ((isKChangeable_zero_iff h₁).mpr hnb) (hnot_le 0 (Nat.zero_le m))
        have hb : x.toTemporalGraph₁.IsBridge s(⟨p.1.1, hu⟩, ⟨p.1.2, hv⟩) ⟨p.2, ht⟩ := by
          rcases isBridge_or_isNonBridge (hmem_e hp hu hv ht) with hb | hnb
          · exact hb
          · exact absurd ((isKChangeable_zero_iff h₁).mpr hnb) (hnot_le 0 (Nat.zero_le m))
        rw [isKChangeable_succ_iff (hmem_e hp hu hv ht) hnot_le] at hchg
        rcases hchg with ⟨e', t', hchg', hcross'⟩
        obtain ⟨q, hq_act, huq, hvq, htq, heq', hteq'⟩ :=
          exists_activeEdge_of_mem_edges hchg'.mem_edges
        refine ⟨hnotnb, q, (ih hq_act huq hvq htq).mpr ⟨m, le_rfl, ?_⟩, ?_⟩
        · simpa only [heq', hteq'] using hchg'
        · exact (isCrossingBool_eq_true_iff h₁ (u' := ⟨q.1.1, huq⟩) (v' := ⟨q.1.2, hvq⟩)
            (t' := q.2) hb).mpr (heq' ▸ hcross')

private theorem mem_changeableList_iff {x : LCRInstance}
    (h₁ : x.toTemporalGraph₁.AlwaysConnected)
    {p : (ℕ × ℕ) × ℕ} (hp : p ∈ activeEdges x.vertices (List.range x.lifetime) x.edges₁)
    (hu : p.1.1 ∈ x.vertices) (hv : p.1.2 ∈ x.vertices) (ht : p.2 < x.lifetime) :
    p ∈ changeableList x.vertices x.edges₁
        (activeEdges x.vertices (List.range x.lifetime) x.edges₁) ↔
      x.toTemporalGraph₁.IsChangeable s(⟨p.1.1, hu⟩, ⟨p.1.2, hv⟩) ⟨p.2, ht⟩ := by
  classical
  rw [changeableList, mem_changeStep_iterate_iff h₁ _ hp hu hv ht,
    isChangeable_iff_exists_canTurn]
  constructor
  · rintro ⟨j, _, hj⟩
    exact ⟨hj.mem_edges, j, hj.canTurn⟩
  · rintro ⟨hmem, hex⟩
    set j := Nat.find hex
    have hj : x.toTemporalGraph₁.IsKChangeable s(⟨p.1.1, hu⟩, ⟨p.1.2, hv⟩) ⟨p.2, ht⟩ j :=
      isKChangeable_iff.mpr ⟨hmem, Nat.find_spec hex, fun l hl => Nat.find_min hex hl⟩
    have hj_lt : j < x.toTemporalGraph₁.edgeCount := isKChangeable_lt_edgeCount h₁ hj
    have hle : x.toTemporalGraph₁.edgeCount ≤
        (activeEdges x.vertices (List.range x.lifetime) x.edges₁).length :=
      edgeCount_le_length_activeEdges x
    exact ⟨j, by omega, hj⟩

private theorem countP_range_eq_multiplicity {V : List ℕ} {T : ℕ} {es : List ((ℕ × ℕ) × ℕ)}
    {u v : {w // w ∈ V}} :
    (List.range T).countP (fun t => adjDelBool es t (0, 0) u.1 v.1) =
      (TemporalGraph.mk (fun t : Fin T => snapshotFromList V es t.val)).multiplicity s(u, v) := by
  classical
  have h1 : (List.range T).countP (fun t => adjDelBool es t (0, 0) u.1 v.1) =
      ((List.range T).filter fun t => adjDelBool es t (0, 0) u.1 v.1).length :=
    List.countP_eq_length_filter ..
  rw [h1, multiplicity_eq]
  have hnodup : ((List.range T).filter fun t => adjDelBool es t (0, 0) u.1 v.1).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun t ht => ⟨t, by
      rw [List.mem_toFinset, List.mem_filter, List.mem_range] at ht
      exact ht.1⟩) (fun t ht => ?_) (fun t₁ _ t₂ _ h => by simpa using h) (fun t ht => ?_)
  · rw [List.mem_toFinset, List.mem_filter, List.mem_range] at ht
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [mem_edges_iff, SimpleGraph.mem_edgeSet]
    exact adjDelBool_eq_true_iff_full.mp ht.2
  · rw [Finset.mem_filter] at ht
    refine ⟨t.val, ?_, Fin.ext rfl⟩
    rw [List.mem_toFinset, List.mem_filter, List.mem_range]
    refine ⟨t.2, adjDelBool_eq_true_iff_full.mpr ?_⟩
    simpa only [mem_edges_iff, SimpleGraph.mem_edgeSet] using ht.2

private theorem lifetime_le_length_edges₁_of_two_vertices {x : LCRInstance}
    (htwo : ∃ u ∈ x.vertices, ∃ v ∈ x.vertices, u ≠ v)
    (h₁ : x.toTemporalGraph₁.AlwaysConnected) :
    x.lifetime ≤ x.edges₁.length := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := htwo
  have hsub : Finset.range x.lifetime ⊆ (x.edges₁.map Prod.snd).toFinset := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hconn := h₁.snapshot ⟨t, ht⟩
    obtain ⟨w⟩ := hconn ⟨u, hu⟩ ⟨v, hv⟩
    cases w with
    | nil => exact absurd rfl huv
    | @cons _ z _ hadj _ =>
      rw [LCRInstance.snapshot_toTemporalGraph₁, snapshotFromList_adj] at hadj
      rw [List.mem_toFinset, List.mem_map]
      rcases hadj.2 with h1 | h2
      · exact ⟨((u, z.1), t), h1, rfl⟩
      · exact ⟨((z.1, u), t), h2, rfl⟩
  calc x.lifetime
      = (Finset.range x.lifetime).card := (Finset.card_range x.lifetime).symm
    _ ≤ (x.edges₁.map Prod.snd).toFinset.card := Finset.card_le_card hsub
    _ ≤ (x.edges₁.map Prod.snd).length := List.toFinset_card_le _
    _ = x.edges₁.length := List.length_map Prod.snd

/-- **Correctness of `decideLCR`:** `decideLCR x = true` if and only if `x ∈ LCR`. -/
theorem decideLCR_eq_true_iff (x : LCRInstance) :
    decideLCR x = true ↔ x ∈ LCR := by
  rw [mem_LCR_iff]
  unfold decideLCR
  by_cases hT0 : x.lifetime = 0
  · simp only [hT0, beq_self_eq_true, ↓reduceIte, true_iff]
    have h1 : x.toTemporalGraph₁.AlwaysConnected :=
      alwaysConnected_iff.mpr fun t => Fin.elim0 (hT0 ▸ t)
    have heq : x.toTemporalGraph₁ = x.toTemporalGraph₂ := by
      ext t
      exact Fin.elim0 (hT0 ▸ t)
    rw [← heq]
    exact reconfigurable_iff.mpr ⟨[x.toTemporalGraph₁], validReconfSeq_singleton h1⟩
  · have hT0b : (x.lifetime == 0) = false := beq_false_of_ne hT0
    simp only [hT0b, Bool.false_eq_true, ↓reduceIte]
    by_cases hVempty : x.vertices = []
    · simp only [hVempty, List.isEmpty_nil, ↓reduceIte, Bool.false_eq_true, false_iff]
      intro hrec
      obtain ⟨seq, hseq⟩ := reconfigurable_iff.mp hrec
      have hconn := hseq.alwaysConnected_src.snapshot ⟨0, Nat.pos_of_ne_zero hT0⟩
      obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
      rw [hVempty] at hv
      exact List.not_mem_nil hv
    · have hVeb : x.vertices.isEmpty = false := by
        cases hV : x.vertices with
        | nil => exact absurd hV hVempty
        | cons _ _ => rfl
      simp only [hVeb, Bool.false_eq_true, ↓reduceIte]
      by_cases htwo : ∃ u ∈ x.vertices, ∃ v ∈ x.vertices, u ≠ v
      · have htwob : (x.vertices.any fun u => x.vertices.any fun v => decide (u ≠ v)) = true := by
          rw [List.any_eq_true]
          obtain ⟨u, hu, v, hv, huv⟩ := htwo
          exact ⟨u, hu, List.any_eq_true.mpr ⟨v, hv, decide_eq_true huv⟩⟩
        simp only [htwob, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hcap : min x.edges₁.length x.lifetime = x.lifetime
        · rw [hcap]
          simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
            Bool.or_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨⟨hc1, hc2⟩, hmult_b⟩, hdiff_b⟩
            have h1 : x.toTemporalGraph₁.AlwaysConnected := alwaysConnected_iff.mpr fun t =>
              isSnapshotConnectedBool_eq_true_iff.mp (hc1 t.val t.2)
            have h2 : x.toTemporalGraph₂.AlwaysConnected := alwaysConnected_iff.mpr fun t =>
              isSnapshotConnectedBool_eq_true_iff.mp (hc2 t.val t.2)
            have hmult : SameEdgeMultiplicity x.toTemporalGraph₁ x.toTemporalGraph₂ :=
              sameEdgeMultiplicity_iff.mpr fun e => by
                obtain ⟨u, v⟩ := e
                have hcnt := hmult_b u.1 u.2 v.1 v.2
                rw [countP_range_eq_multiplicity (u := u) (v := v),
                  countP_range_eq_multiplicity (u := u) (v := v)] at hcnt
                exact hcnt
            rw [reconfigurable_iff_all_diff_changeable h1 h2 hmult]
            intro ⟨e, t⟩ hp
            rcases mem_diffEdges.mp hp with ⟨he1, he2⟩
            obtain ⟨p, hp_act, hu, hv, ht, heq, hteq⟩ := exists_activeEdge_of_mem_edges he1
            rcases hdiff_b p hp_act with hadj2 | hchg
            · exfalso
              apply he2
              rw [← heq, ← hteq, mem_edges_iff, LCRInstance.snapshot_toTemporalGraph₂,
                SimpleGraph.mem_edgeSet]
              exact adjDelBool_eq_true_iff_full.mp hadj2
            · have hchg' := (mem_changeableList_iff h1 hp_act hu hv ht).mp hchg
              simpa only [heq, hteq] using hchg'
          · intro hrec
            obtain ⟨seq, hseq⟩ := reconfigurable_iff.mp hrec
            have h1 := hseq.alwaysConnected_src
            have h2 := hseq.alwaysConnected_dst
            have hmult := hseq.sameEdgeMultiplicity
            have hall := (reconfigurable_iff_all_diff_changeable h1 h2 hmult).mp hrec
            refine ⟨⟨⟨fun t ht => isSnapshotConnectedBool_eq_true_iff.mpr (h1.snapshot ⟨t, ht⟩),
              fun t ht => isSnapshotConnectedBool_eq_true_iff.mpr (h2.snapshot ⟨t, ht⟩)⟩,
              fun u hu v hv => ?_⟩, fun p hp => ?_⟩
            · rw [countP_range_eq_multiplicity (u := ⟨u, hu⟩) (v := ⟨v, hv⟩),
                countP_range_eq_multiplicity (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)]
              exact sameEdgeMultiplicity_iff.mp hmult s(⟨u, hu⟩, ⟨v, hv⟩)
            · have h := mem_activeEdges_iff.mp hp
              let u : {w // w ∈ x.vertices} := ⟨p.1.1, h.2.1⟩
              let v : {w // w ∈ x.vertices} := ⟨p.1.2, h.2.2.1⟩
              let t : Fin x.lifetime := ⟨p.2, h.2.2.2.2⟩
              have he1 : (s(u, v), t) ∈ x.toTemporalGraph₁.edges := by
                rw [mem_edges_iff, LCRInstance.snapshot_toTemporalGraph₁, SimpleGraph.mem_edgeSet,
                  snapshotFromList_adj]
                exact ⟨h.2.2.2.1, Or.inl h.1⟩
              by_cases he2 : (s(u, v), t) ∈ x.toTemporalGraph₂.edges
              · left
                exact adjDelBool_eq_true_iff_full.mpr (by
                  simpa only [mem_edges_iff, LCRInstance.snapshot_toTemporalGraph₂,
                    SimpleGraph.mem_edgeSet] using he2)
              · right
                exact (mem_changeableList_iff h1 hp h.2.1 h.2.2.1 h.2.2.2.2).mpr
                  (hall (s(u, v), t) (mem_diffEdges.mpr ⟨he1, he2⟩))
        · have hcapb : (min x.edges₁.length x.lifetime == x.lifetime) = false :=
            beq_false_of_ne hcap
          simp only [hcapb, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
          intro hrec
          obtain ⟨seq, hseq⟩ := reconfigurable_iff.mp hrec
          have hle := lifetime_le_length_edges₁_of_two_vertices htwo hseq.alwaysConnected_src
          exact hcap (Nat.min_eq_right hle)
      · have htwob :
            (x.vertices.any fun u => x.vertices.any fun v => decide (u ≠ v)) = false := by
          cases h : x.vertices.any fun u => x.vertices.any fun v => decide (u ≠ v) with
          | false => rfl
          | true =>
            exfalso
            obtain ⟨u, hu, hinner⟩ := List.any_eq_true.mp h
            obtain ⟨v, hv, huv⟩ := List.any_eq_true.mp hinner
            exact htwo ⟨u, hu, v, hv, of_decide_eq_true huv⟩
        simp only [htwob, Bool.not_false, ↓reduceIte, true_iff]
        have hsub : ∀ u v : {w // w ∈ x.vertices}, u = v := fun u v => by
          apply Subtype.ext
          by_contra hne
          exact htwo ⟨u.1, u.2, v.1, v.2, hne⟩
        have hne : Nonempty {w // w ∈ x.vertices} := by
          cases hV : x.vertices with
          | nil => exact absurd hV hVempty
          | cons a _ => exact ⟨⟨a, List.mem_cons_self⟩⟩
        have h1 : x.toTemporalGraph₁.AlwaysConnected := alwaysConnected_iff.mpr fun _ =>
          { preconnected := fun u v => by rw [hsub u v]
            nonempty := hne }
        have heq : x.toTemporalGraph₁ = x.toTemporalGraph₂ := by
          ext t u v
          have huv := congrArg Subtype.val (hsub u v)
          simp only [LCRInstance.snapshot_toTemporalGraph₁, LCRInstance.snapshot_toTemporalGraph₂,
            snapshotFromList_adj, huv, ne_eq, not_true_eq_false, false_and]
        rw [← heq]
        exact reconfigurable_iff.mpr ⟨[x.toTemporalGraph₁], validReconfSeq_singleton h1⟩

/-! ### Polynomial-Time Computability of `decideLCR` -/

@[local fun_prop]
private theorem computableInPolyTime_allWithInput {α γ : Type}
    {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {list : γ → List α} {test : γ → α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime (fun p : γ × α => test p.1 p.2)
      (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).all (test x)) encIn encBool :=
  ComputableInPolyTime.allWith htest ComputableInPolyTime.id' hlist

@[local fun_prop]
private theorem computableInPolyTime_adjDelBool :
    ComputableInPolyTime
      (fun p : (((List ((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
        adjDelBool p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encList encTemporalEdge) encNat)
        (encPair encNat encNat)) encNat) encNat) encBool := by
  unfold adjDelBool
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_adjDelBool_comp {γ : Type} {enc : γ ↪ List Bool}
    {es : γ → List ((ℕ × ℕ) × ℕ)} {t : γ → ℕ} {forb : γ → ℕ × ℕ} {u v : γ → ℕ}
    (hes : ComputableInPolyTime es enc (encList encTemporalEdge))
    (ht : ComputableInPolyTime t enc encNat)
    (hforb : ComputableInPolyTime forb enc (encPair encNat encNat))
    (hu : ComputableInPolyTime u enc encNat)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => adjDelBool (es x) (t x) (forb x) (u x) (v x)) enc encBool :=
  computableInPolyTime_adjDelBool.comp ((((hes.prod ht).prod hforb).prod hu).prod hv)

@[local fun_prop]
private theorem computableInPolyTime_reachStep :
    ComputableInPolyTime
      (fun p : (List ℕ × (List ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ)))) × List ℕ =>
        reachStep p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair (encPair (encList encNat) (encPair (encList encTemporalEdge)
        (encPair encNat (encPair encNat encNat)))) (encList encNat))
      (encList encNat) := by
  unfold reachStep
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_reachList :
    ComputableInPolyTime
      (fun p : (((List ℕ × List ((ℕ × ℕ) × ℕ)) × ℕ) × (ℕ × ℕ)) × ℕ =>
        reachList p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encList encNat) (encList encTemporalEdge)) encNat)
        (encPair encNat encNat)) encNat)
      (encList encNat) := by
  let encIn := encPair (encPair (encPair (encPair (encList encNat) (encList encTemporalEdge))
    encNat) (encPair encNat encNat)) encNat
  let encPar := encPair (encList encNat) (encPair (encList encTemporalEdge)
    (encPair encNat (encPair encNat encNat)))
  let par : ((((List ℕ × List ((ℕ × ℕ) × ℕ)) × ℕ) × (ℕ × ℕ)) × ℕ) →
      (List ℕ × (List ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ)))) :=
    fun p => (p.1.1.1.1, (p.1.1.1.2, (p.1.1.2, p.1.2)))
  have hV : ComputableInPolyTime
      (fun p : ((((List ℕ × List ((ℕ × ℕ) × ℕ)) × ℕ) × (ℕ × ℕ)) × ℕ) => p.1.1.1.1)
      encIn (encList encNat) := by fun_prop
  have hpar : ComputableInPolyTime par encIn encPar := by
    dsimp only [par, encIn, encPar]
    fun_prop
  have hcount : ComputableInPolyTime
      (fun p : ((((List ℕ × List ((ℕ × ℕ) × ℕ)) × ℕ) × (ℕ × ℕ)) × ℕ) => p.1.1.1.1.length)
      encIn encUnary := by fun_prop
  have hinit : ComputableInPolyTime
      (fun p : ((((List ℕ × List ((ℕ × ℕ) × ℕ)) × ℕ) × (ℕ × ℕ)) × ℕ) =>
        p.1.1.1.1.filter fun v => decide (v = p.2))
      encIn (encList encNat) := by fun_prop
  have hbound : PolyBounded (fun p => (encIn p).length)
      (fun p => (encList encNat p.1.1.1.1).length) :=
    hV.polyBounded_length
  exact ComputableInPolyTime.iterateWith (encIn := encIn) (encState := encList encNat)
    (encPar := encPar) (par := par) (count := fun p => p.1.1.1.1.length)
    (init := fun p => p.1.1.1.1.filter fun v => decide (v = p.2))
    (step := fun q R => reachStep q.1 q.2.1 q.2.2.1 q.2.2.2 R)
    hpar hcount hinit computableInPolyTime_reachStep hbound fun p i _ =>
      length_encList_sublist encNat (reachStep_iterate_sublist _ _ _ _ _ i)

@[local fun_prop]
private theorem computableInPolyTime_reachList_comp {γ : Type} {enc : γ ↪ List Bool}
    {V : γ → List ℕ} {es : γ → List ((ℕ × ℕ) × ℕ)} {t : γ → ℕ} {forb : γ → ℕ × ℕ} {s : γ → ℕ}
    (hV : ComputableInPolyTime V enc (encList encNat))
    (hes : ComputableInPolyTime es enc (encList encTemporalEdge))
    (ht : ComputableInPolyTime t enc encNat)
    (hforb : ComputableInPolyTime forb enc (encPair encNat encNat))
    (hs : ComputableInPolyTime s enc encNat) :
    ComputableInPolyTime (fun x => reachList (V x) (es x) (t x) (forb x) (s x))
      enc (encList encNat) :=
  computableInPolyTime_reachList.comp ((((hV.prod hes).prod ht).prod hforb).prod hs)

@[local fun_prop]
private theorem computableInPolyTime_isSnapshotConnectedBool {γ : Type} {enc : γ ↪ List Bool}
    {V : γ → List ℕ} {es : γ → List ((ℕ × ℕ) × ℕ)} {t : γ → ℕ}
    (hV : ComputableInPolyTime V enc (encList encNat))
    (hes : ComputableInPolyTime es enc (encList encTemporalEdge))
    (ht : ComputableInPolyTime t enc encNat) :
    ComputableInPolyTime (fun x => isSnapshotConnectedBool (V x) (es x) (t x)) enc encBool := by
  unfold isSnapshotConnectedBool
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_isNonBridgeEdgeBool {γ : Type} {enc : γ ↪ List Bool}
    {V : γ → List ℕ} {es : γ → List ((ℕ × ℕ) × ℕ)} {p : γ → (ℕ × ℕ) × ℕ}
    (hV : ComputableInPolyTime V enc (encList encNat))
    (hes : ComputableInPolyTime es enc (encList encTemporalEdge))
    (hp : ComputableInPolyTime p enc encTemporalEdge) :
    ComputableInPolyTime (fun x => isNonBridgeEdgeBool (V x) (es x) (p x)) enc encBool := by
  unfold isNonBridgeEdgeBool
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_isCrossingBool {γ : Type} {enc : γ ↪ List Bool}
    {V : γ → List ℕ} {es : γ → List ((ℕ × ℕ) × ℕ)} {p q : γ → (ℕ × ℕ) × ℕ}
    (hV : ComputableInPolyTime V enc (encList encNat))
    (hes : ComputableInPolyTime es enc (encList encTemporalEdge))
    (hp : ComputableInPolyTime p enc encTemporalEdge)
    (hq : ComputableInPolyTime q enc encTemporalEdge) :
    ComputableInPolyTime (fun x => isCrossingBool (V x) (es x) (p x) (q x)) enc encBool := by
  unfold isCrossingBool
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_changeStep :
    ComputableInPolyTime
      (fun p : (List ℕ × (List ((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ))) × List ((ℕ × ℕ) × ℕ) =>
        changeStep p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encList encNat) (encPair (encList encTemporalEdge)
        (encList encTemporalEdge))) (encList encTemporalEdge))
      (encList encTemporalEdge) := by
  unfold changeStep
  fun_prop

private theorem computableInPolyTime_changeableList :
    ComputableInPolyTime
      (fun p : (List ℕ × List ((ℕ × ℕ) × ℕ)) × List ((ℕ × ℕ) × ℕ) =>
        changeableList p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList encTemporalEdge)) (encList encTemporalEdge))
      (encList encTemporalEdge) := by
  let encIn := encPair (encPair (encList encNat) (encList encTemporalEdge))
    (encList encTemporalEdge)
  let encPar := encPair (encList encNat)
    (encPair (encList encTemporalEdge) (encList encTemporalEdge))
  let par : (List ℕ × List ((ℕ × ℕ) × ℕ)) × List ((ℕ × ℕ) × ℕ) →
      List ℕ × (List ((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ)) :=
    fun p => (p.1.1, (p.1.2, p.2))
  have hact : ComputableInPolyTime
      (fun p : (List ℕ × List ((ℕ × ℕ) × ℕ)) × List ((ℕ × ℕ) × ℕ) => p.2)
      encIn (encList encTemporalEdge) := by fun_prop
  have hpar : ComputableInPolyTime par encIn encPar := by
    dsimp only [par, encIn, encPar]
    fun_prop
  have hcount : ComputableInPolyTime
      (fun p : (List ℕ × List ((ℕ × ℕ) × ℕ)) × List ((ℕ × ℕ) × ℕ) => p.2.length)
      encIn encUnary := by fun_prop
  have hinit : ComputableInPolyTime
      (fun p : (List ℕ × List ((ℕ × ℕ) × ℕ)) × List ((ℕ × ℕ) × ℕ) =>
        p.2.filter (isNonBridgeEdgeBool p.1.1 p.1.2))
      encIn (encList encTemporalEdge) := by fun_prop
  exact ComputableInPolyTime.iterateWith (encIn := encIn) (encState := encList encTemporalEdge)
    (encPar := encPar) (par := par) (count := fun p => p.2.length)
    (init := fun p => p.2.filter (isNonBridgeEdgeBool p.1.1 p.1.2))
    (step := fun q S => changeStep q.1 q.2.1 q.2.2 S)
    hpar hcount hinit computableInPolyTime_changeStep hact.polyBounded_length fun p i _ =>
      length_encList_sublist encTemporalEdge (changeStep_iterate_sublist _ _ _ i)

private theorem computableInPolyTime_changeableList_comp {γ : Type} {enc : γ ↪ List Bool}
    {V : γ → List ℕ} {es act : γ → List ((ℕ × ℕ) × ℕ)}
    (hV : ComputableInPolyTime V enc (encList encNat))
    (hes : ComputableInPolyTime es enc (encList encTemporalEdge))
    (hact : ComputableInPolyTime act enc (encList encTemporalEdge)) :
    ComputableInPolyTime (fun x => changeableList (V x) (es x) (act x))
      enc (encList encTemporalEdge) :=
  ComputableInPolyTime.of_enc_eq
    (ComputableInPolyTime.trans ((hV.prod hes).prod hact) computableInPolyTime_changeableList)
    fun _ => rfl

@[local fun_prop]
private theorem computableInPolyTime_activeEdges {γ : Type} {enc : γ ↪ List Bool}
    {V times : γ → List ℕ} {es : γ → List ((ℕ × ℕ) × ℕ)}
    (hV : ComputableInPolyTime V enc (encList encNat))
    (htimes : ComputableInPolyTime times enc (encList encNat))
    (hes : ComputableInPolyTime es enc (encList encTemporalEdge)) :
    ComputableInPolyTime (fun x => activeEdges (V x) (times x) (es x))
      enc (encList encTemporalEdge) := by
  unfold activeEdges
  fun_prop

/-- **Polynomial-time computability of `decideLCR`.** -/
@[fun_prop]
theorem computableInPolyTime_decideLCR :
    ComputableInPolyTime decideLCR encLCRInstance encBool := by
  have htCap_u : ComputableInPolyTime
      (fun x : LCRInstance => min x.edges₁.length x.lifetime) encLCRInstance encUnary := by
    fun_prop
  have htCap_b : ComputableInPolyTime
      (fun x : LCRInstance => min x.edges₁.length x.lifetime) encLCRInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp htCap_u
  have htimes_u : ComputableInPolyTime
      (fun x : LCRInstance => List.range (min x.edges₁.length x.lifetime))
      encLCRInstance (encList encUnary) :=
    ComputableInPolyTime.range.comp htCap_u
  have htimes : ComputableInPolyTime
      (fun x : LCRInstance => List.range (min x.edges₁.length x.lifetime))
      encLCRInstance (encList encNat) := by
    have hmap := ComputableInPolyTime.mapWithInput (f := fun (_ : LCRInstance) (n : ℕ) => n)
      htimes_u (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd encLCRInstance encUnary))
    simpa only [List.map_id'] using hmap
  have hcap_eq : ComputableInPolyTime
      (fun x : LCRInstance => min x.edges₁.length x.lifetime == x.lifetime)
      encLCRInstance encBool :=
    htCap_b.beq computableInPolyTime_lcr_lifetime
  have hact : ComputableInPolyTime
      (fun x : LCRInstance =>
        activeEdges x.vertices (List.range (min x.edges₁.length x.lifetime)) x.edges₁)
      encLCRInstance (encList encTemporalEdge) :=
    computableInPolyTime_activeEdges computableInPolyTime_lcr_vertices htimes
      computableInPolyTime_lcr_edges₁
  have hchg : ComputableInPolyTime
      (fun x : LCRInstance =>
        changeableList x.vertices x.edges₁
          (activeEdges x.vertices (List.range (min x.edges₁.length x.lifetime)) x.edges₁))
      encLCRInstance (encList encTemporalEdge) :=
    computableInPolyTime_changeableList_comp computableInPolyTime_lcr_vertices
      computableInPolyTime_lcr_edges₁ hact
  have hbody : ComputableInPolyTime
      (fun x : LCRInstance =>
        let times := List.range (min x.edges₁.length x.lifetime)
        let act := activeEdges x.vertices times x.edges₁
        let chg := changeableList x.vertices x.edges₁ act
        times.all (fun t => isSnapshotConnectedBool x.vertices x.edges₁ t) &&
        times.all (fun t => isSnapshotConnectedBool x.vertices x.edges₂ t) &&
        x.vertices.all (fun u => x.vertices.all fun v =>
          times.countP (fun t => adjDelBool x.edges₁ t (0, 0) u v) ==
          times.countP (fun t => adjDelBool x.edges₂ t (0, 0) u v)) &&
        act.all fun p => adjDelBool x.edges₂ p.2 (0, 0) p.1.1 p.1.2 || decide (p ∈ chg))
      encLCRInstance encBool := by
    dsimp only
    have hc1 : ComputableInPolyTime
        (fun x : LCRInstance => (List.range (min x.edges₁.length x.lifetime)).all
          fun t => isSnapshotConnectedBool x.vertices x.edges₁ t)
        encLCRInstance encBool :=
      computableInPolyTime_allWithInput htimes (by fun_prop)
    have hc2 : ComputableInPolyTime
        (fun x : LCRInstance => (List.range (min x.edges₁.length x.lifetime)).all
          fun t => isSnapshotConnectedBool x.vertices x.edges₂ t)
        encLCRInstance encBool :=
      computableInPolyTime_allWithInput htimes (by fun_prop)
    have hmult : ComputableInPolyTime
        (fun x : LCRInstance => x.vertices.all fun u => x.vertices.all fun v =>
          (List.range (min x.edges₁.length x.lifetime)).countP
            (fun t => adjDelBool x.edges₁ t (0, 0) u v) ==
          (List.range (min x.edges₁.length x.lifetime)).countP
            (fun t => adjDelBool x.edges₂ t (0, 0) u v))
        encLCRInstance encBool := by
      refine computableInPolyTime_allWithInput computableInPolyTime_lcr_vertices ?_
      refine computableInPolyTime_allWithInput (by fun_prop) ?_
      have htimes2 : ComputableInPolyTime
          (fun p : (LCRInstance × ℕ) × ℕ => List.range (min p.1.1.edges₁.length p.1.1.lifetime))
          (encPair (encPair encLCRInstance encNat) encNat) (encList encNat) :=
        htimes.comp ((ComputableInPolyTime.fst encLCRInstance encNat).comp
          (ComputableInPolyTime.fst (encPair encLCRInstance encNat) encNat))
      have hcnt1 : ComputableInPolyTime
          (fun p : (LCRInstance × ℕ) × ℕ =>
            (List.range (min p.1.1.edges₁.length p.1.1.lifetime)).countP
              fun t => adjDelBool p.1.1.edges₁ t (0, 0) p.1.2 p.2)
          (encPair (encPair encLCRInstance encNat) encNat) encUnary :=
        ComputableInPolyTime.countPWithInput htimes2 (by fun_prop)
      have hcnt2 : ComputableInPolyTime
          (fun p : (LCRInstance × ℕ) × ℕ =>
            (List.range (min p.1.1.edges₁.length p.1.1.lifetime)).countP
              fun t => adjDelBool p.1.1.edges₂ t (0, 0) p.1.2 p.2)
          (encPair (encPair encLCRInstance encNat) encNat) encUnary :=
        ComputableInPolyTime.countPWithInput htimes2 (by fun_prop)
      exact ComputableInPolyTime.unary_beq hcnt1 hcnt2
    have hdiff : ComputableInPolyTime
        (fun x : LCRInstance =>
          (activeEdges x.vertices (List.range (min x.edges₁.length x.lifetime)) x.edges₁).all
            fun p => adjDelBool x.edges₂ p.2 (0, 0) p.1.1 p.1.2 ||
              decide (p ∈ changeableList x.vertices x.edges₁
                (activeEdges x.vertices (List.range (min x.edges₁.length x.lifetime)) x.edges₁)))
        encLCRInstance encBool := by
      refine computableInPolyTime_allWithInput hact ?_
      have hchg2 : ComputableInPolyTime
          (fun p : LCRInstance × ((ℕ × ℕ) × ℕ) =>
            changeableList p.1.vertices p.1.edges₁
              (activeEdges p.1.vertices (List.range (min p.1.edges₁.length p.1.lifetime))
                p.1.edges₁))
          (encPair encLCRInstance encTemporalEdge) (encList encTemporalEdge) :=
        hchg.comp (ComputableInPolyTime.fst encLCRInstance encTemporalEdge)
      have hmem : ComputableInPolyTime
          (fun p : LCRInstance × ((ℕ × ℕ) × ℕ) =>
            decide (p.2 ∈ changeableList p.1.vertices p.1.edges₁
              (activeEdges p.1.vertices (List.range (min p.1.edges₁.length p.1.lifetime))
                p.1.edges₁)))
          (encPair encLCRInstance encTemporalEdge) encBool :=
        ComputableInPolyTime.decide_mem hchg2
          (ComputableInPolyTime.snd encLCRInstance encTemporalEdge)
      exact ComputableInPolyTime.bool_or' (by fun_prop) hmem
    fun_prop
  unfold decideLCR
  have h1 : ComputableInPolyTime (fun x : LCRInstance => x.lifetime == 0)
      encLCRInstance encBool :=
    computableInPolyTime_lcr_lifetime.beq (ComputableInPolyTime.const 0)
  have h2 : ComputableInPolyTime (fun x : LCRInstance => x.vertices.isEmpty)
      encLCRInstance encBool :=
    (ComputableInPolyTime.listIsEmpty' encNat).comp computableInPolyTime_lcr_vertices
  have h3 : ComputableInPolyTime
      (fun x : LCRInstance => !(x.vertices.any fun u => x.vertices.any fun v => decide (u ≠ v)))
      encLCRInstance encBool := by fun_prop
  have h4 : ComputableInPolyTime
      (fun x : LCRInstance => !(min x.edges₁.length x.lifetime == x.lifetime))
      encLCRInstance encBool :=
    ComputableInPolyTime.bool_not.comp hcap_eq
  exact ComputableInPolyTime.ite h1 (ComputableInPolyTime.const true)
    (ComputableInPolyTime.ite h2 (ComputableInPolyTime.const false)
      (ComputableInPolyTime.ite h3 (ComputableInPolyTime.const true)
        (ComputableInPolyTime.ite h4 (ComputableInPolyTime.const false) hbody)))

/-- **Theorem (`thm:main_result`, complexity-theoretic form, `main.tex:263-266, 371-381`):**
the Layered Connectivity Reconfiguration problem `LCR` belongs to the complexity class `P`. -/
theorem LCR_mem_P : LCR ∈ Cslib.Complexity.P encLCRInstance :=
  Cslib.Complexity.mem_P.mpr ⟨decideLCR, computableInPolyTime_decideLCR,
    fun x => (decideLCR_eq_true_iff x).symm⟩

end Papers.arxiv_2510_15593
