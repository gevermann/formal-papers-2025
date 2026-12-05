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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-!
# Temporal Graphs and Always-Connected Reconfiguration

Core mathematical definitions for Sievers, Skretas, and Tennigkeit,
*Temporal Graph Reconfiguration for Always-Connected Graphs* (`arXiv:2510.15593`, Section 2:
Preliminaries).

A temporal graph `𝒢 = (V, ℰ)` with lifetime `T : ℕ` is represented canonically by its family of
static snapshots `snapshot : Fin T → SimpleGraph V`, which corresponds bijectively to edge sets
`ℰ ⊆ binom(V, 2) × [T]`.

## Main definitions

* `TemporalGraph`: temporal graph on vertex type `V` with `T` snapshots.
* `TemporalGraph.edges`, `TemporalGraph.edgeFinset`, `TemporalGraph.edgeCount`: the temporal edge
  set `ℰ` and its cardinality `M = |ℰ|`.
* `TemporalGraph.AlwaysConnected`: every snapshot `𝒢(t)` is connected.
* `TemporalGraph.IsBridge`, `TemporalGraph.IsNonBridge`: bridge and non-bridge temporal edges.
* `TemporalGraph.deleteEdge`, `TemporalGraph.relabelEdge`: edge deletion `𝒢 - (e, t)` and
  relabeling `(e, t) ↦ (e, t')`.
* `TemporalGraph.RelabelStep`, `TemporalGraph.ValidStep`, `TemporalGraph.ValidReconfSeq`:
  single edge relabeling operations and valid reconfiguration sequences.
* `TemporalGraph.multiplicity`, `TemporalGraph.SameEdgeMultiplicity`, `TemporalGraph.diffEdges`,
  `TemporalGraph.diffCount`: edge multiplicities and the difference `δ(𝒢₁, 𝒢₂)`.

## Main results

* `TemporalGraph.isBridge_iff_not_connected_deleteEdges`: in an always-connected temporal graph,
  `(e, t) ∈ ℰ` is a bridge iff deleting `e` from `𝒢(t)` disconnects `𝒢(t)`.
* `TemporalGraph.relabelStep_symm`, `TemporalGraph.validStep_symm`: edge relabelings are
  reversible.
* `TemporalGraph.validStep_iff_nonBridge`: a relabeling on an always-connected graph is valid iff
  it relabels a non-bridge.
* `TemporalGraph.validReconfSeq_reverse`, `TemporalGraph.validReconfSeq_append`: reversal and
  concatenation of valid reconfiguration sequences.
* `TemporalGraph.diffCount_eq_zero_iff`: under equal edge multiplicities, `δ(𝒢₁, 𝒢₂) = 0` iff
  `𝒢₁ = 𝒢₂`.
-/

public section

namespace Papers.arxiv_2510_15593

universe u

/-- A temporal graph `𝒢 = (V, ℰ)` with vertex set `V` and lifetime `T`, represented canonically by
its `T` static snapshots `𝒢(t) : SimpleGraph V` (`t : Fin T`). -/
@[ext]
structure TemporalGraph (V : Type u) (T : ℕ) where
  /-- The static snapshot graph `𝒢(t)` at time step `t : Fin T`. -/
  snapshot : Fin T → SimpleGraph V

namespace TemporalGraph

variable {V : Type u} {T : ℕ}

/-- The set of temporal edges `ℰ ⊆ binom(V, 2) × Fin T` of a temporal graph `𝒢`. -/
def edges (G : TemporalGraph V T) : Set (Sym2 V × Fin T) :=
  {p | p.1 ∈ (G.snapshot p.2).edgeSet}

/-- Membership in `G.edges` is membership in the corresponding snapshot's edge set. -/
@[simp]
theorem mem_edges_iff {G : TemporalGraph V T} {e : Sym2 V} {t : Fin T} :
    (e, t) ∈ G.edges ↔ e ∈ (G.snapshot t).edgeSet :=
  Iff.rfl

/-- Two temporal graphs are equal iff they have the same set of temporal edges. -/
theorem eq_iff_edges_eq {G₁ G₂ : TemporalGraph V T} :
    G₁ = G₂ ↔ G₁.edges = G₂.edges := by
  constructor
  · rintro rfl; rfl
  · intro h
    ext t u v
    have hmem : (s(u, v), t) ∈ G₁.edges ↔ (s(u, v), t) ∈ G₂.edges := by rw [h]
    simpa only [mem_edges_iff, SimpleGraph.mem_edgeSet] using hmem

/-- Construct a temporal graph from an explicit set of temporal edges (ignoring diagonal pairs). -/
def ofEdgeSet (E : Set (Sym2 V × Fin T)) : TemporalGraph V T where
  snapshot t := SimpleGraph.fromEdgeSet {e | (e, t) ∈ E}

/-- A non-diagonal pair belongs to `ofEdgeSet E` iff it belongs to `E`. -/
theorem mem_edges_ofEdgeSet {E : Set (Sym2 V × Fin T)} {e : Sym2 V} {t : Fin T} :
    (e, t) ∈ (ofEdgeSet E).edges ↔ (e, t) ∈ E ∧ ¬e.IsDiag := by
  simp only [mem_edges_iff, ofEdgeSet, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
    Set.mem_ofPred_eq]
  rfl

/-- A temporal graph is *always-connected* if every snapshot `𝒢(t)` is connected. -/
def AlwaysConnected (G : TemporalGraph V T) : Prop :=
  ∀ t : Fin T, (G.snapshot t).Connected

/-- Extract connectivity of the `t`-th snapshot from `AlwaysConnected`. -/
theorem AlwaysConnected.snapshot {G : TemporalGraph V T} (hG : G.AlwaysConnected) (t : Fin T) :
    (G.snapshot t).Connected :=
  hG t

/-- Characterization of `AlwaysConnected`. -/
theorem alwaysConnected_iff {G : TemporalGraph V T} :
    G.AlwaysConnected ↔ ∀ t : Fin T, (G.snapshot t).Connected :=
  Iff.rfl

/-- A temporal edge `(e, t)` is a *bridge* in `G` if `(e, t) ∈ G.edges` and `e` is a bridge of the
snapshot `G.snapshot t`. -/
def IsBridge (G : TemporalGraph V T) (e : Sym2 V) (t : Fin T) : Prop :=
  (e, t) ∈ G.edges ∧ (G.snapshot t).IsBridge e

/-- A bridge edge belongs to `G.edges`. -/
theorem IsBridge.mem_edges {G : TemporalGraph V T} {e : Sym2 V} {t : Fin T}
    (h : G.IsBridge e t) : (e, t) ∈ G.edges :=
  h.1

/-- A bridge edge is a bridge in snapshot `t`. -/
theorem IsBridge.snapshot_isBridge {G : TemporalGraph V T} {e : Sym2 V} {t : Fin T}
    (h : G.IsBridge e t) : (G.snapshot t).IsBridge e :=
  h.2

/-- Characterization of `TemporalGraph.IsBridge`. -/
theorem isBridge_iff {G : TemporalGraph V T} {e : Sym2 V} {t : Fin T} :
    G.IsBridge e t ↔ (e, t) ∈ G.edges ∧ (G.snapshot t).IsBridge e :=
  Iff.rfl

/-- A temporal edge `(e, t)` is a *non-bridge* in `G` if `(e, t) ∈ G.edges` and `e` is not a
bridge of the snapshot `G.snapshot t`. -/
def IsNonBridge (G : TemporalGraph V T) (e : Sym2 V) (t : Fin T) : Prop :=
  (e, t) ∈ G.edges ∧ ¬(G.snapshot t).IsBridge e

/-- A non-bridge edge belongs to `G.edges`. -/
theorem IsNonBridge.mem_edges {G : TemporalGraph V T} {e : Sym2 V} {t : Fin T}
    (h : G.IsNonBridge e t) : (e, t) ∈ G.edges :=
  h.1

/-- A non-bridge edge is not a bridge in snapshot `t`. -/
theorem IsNonBridge.not_isBridge {G : TemporalGraph V T} {e : Sym2 V} {t : Fin T}
    (h : G.IsNonBridge e t) : ¬(G.snapshot t).IsBridge e :=
  h.2

/-- Characterization of `TemporalGraph.IsNonBridge`. -/
theorem isNonBridge_iff {G : TemporalGraph V T} {e : Sym2 V} {t : Fin T} :
    G.IsNonBridge e t ↔ (e, t) ∈ G.edges ∧ ¬(G.snapshot t).IsBridge e :=
  Iff.rfl

/-- Every temporal edge in `G` is either a bridge or a non-bridge. -/
theorem isBridge_or_isNonBridge {G : TemporalGraph V T} {e : Sym2 V} {t : Fin T}
    (he : (e, t) ∈ G.edges) : G.IsBridge e t ∨ G.IsNonBridge e t := by
  by_cases hb : (G.snapshot t).IsBridge e
  · exact Or.inl ⟨he, hb⟩
  · exact Or.inr ⟨he, hb⟩

/-- A temporal edge cannot be both a bridge and a non-bridge. -/
theorem not_isBridge_and_isNonBridge {G : TemporalGraph V T} {e : Sym2 V} {t : Fin T} :
    ¬(G.IsBridge e t ∧ G.IsNonBridge e t) :=
  fun ⟨h₁, h₂⟩ => h₂.2 h₁.2

/-- Deleting `(e, t)` from an always-connected temporal graph keeps snapshot `t` connected iff
`(e, t)` is a non-bridge. -/
theorem connected_deleteEdges_iff_not_isBridge {G : TemporalGraph V T}
    (hG : G.AlwaysConnected) {e : Sym2 V} {t : Fin T} (he : (e, t) ∈ G.edges) :
    ((G.snapshot t).deleteEdges {e}).Connected ↔ ¬(G.snapshot t).IsBridge e := by
  constructor
  · intro hconn hb
    obtain ⟨u, v⟩ := e
    rw [SimpleGraph.isBridge_iff] at hb
    exact hb (hconn u v)
  · intro hnb
    exact (hG t).preconnected.connected_deleteEdges_of_not_isBridge hnb

/-- In an always-connected temporal graph, `(e, t) ∈ ℰ` is a bridge iff deleting `e` disconnects
the snapshot `𝒢(t)`. -/
theorem isBridge_iff_not_connected_deleteEdges {G : TemporalGraph V T}
    (hG : G.AlwaysConnected) {e : Sym2 V} {t : Fin T} (he : (e, t) ∈ G.edges) :
    G.IsBridge e t ↔ ¬((G.snapshot t).deleteEdges {e}).Connected := by
  rw [IsBridge, and_iff_right he, connected_deleteEdges_iff_not_isBridge hG he, not_not]

/-- Deleting a temporal edge `(e, t)` from `G`, written `𝒢 - (e, t)` in Section 2. -/
noncomputable def deleteEdge (G : TemporalGraph V T) (e : Sym2 V) (t : Fin T) :
    TemporalGraph V T where
  snapshot s :=
    if s = t then (G.snapshot t).deleteEdges {e} else G.snapshot s

/-- Snapshot of `G.deleteEdge e t` at time `t`. -/
@[simp]
theorem snapshot_deleteEdge_self (G : TemporalGraph V T) (e : Sym2 V) (t : Fin T) :
    (G.deleteEdge e t).snapshot t = (G.snapshot t).deleteEdges {e} := by
  simp only [deleteEdge, ↓reduceIte]

/-- Snapshot of `G.deleteEdge e t` at time `s ≠ t`. -/
@[simp]
theorem snapshot_deleteEdge_ne (G : TemporalGraph V T) (e : Sym2 V) {s t : Fin T} (h : s ≠ t) :
    (G.deleteEdge e t).snapshot s = G.snapshot s := by
  simp only [deleteEdge, h, ↓reduceIte]

/-- Adding a static edge `e` to snapshot `t'` of `G`. -/
noncomputable def addEdge (G : TemporalGraph V T) (e : Sym2 V) (t' : Fin T) :
    TemporalGraph V T where
  snapshot s :=
    if s = t' then G.snapshot t' ⊔ SimpleGraph.fromEdgeSet {e} else G.snapshot s

/-- Snapshot of `G.addEdge e t'` at time `t'`. -/
@[simp]
theorem snapshot_addEdge_self (G : TemporalGraph V T) (e : Sym2 V) (t' : Fin T) :
    (G.addEdge e t').snapshot t' = G.snapshot t' ⊔ SimpleGraph.fromEdgeSet {e} := by
  simp only [addEdge, ↓reduceIte]

/-- Snapshot of `G.addEdge e t'` at time `s ≠ t'`. -/
@[simp]
theorem snapshot_addEdge_ne (G : TemporalGraph V T) (e : Sym2 V) {s t' : Fin T} (h : s ≠ t') :
    (G.addEdge e t').snapshot s = G.snapshot s := by
  simp only [addEdge, h, ↓reduceIte]

/-- Relabeling a temporal edge `(e, t) ↦ (e, t')`: removes `e` from snapshot `t` and inserts `e`
into snapshot `t'`. -/
noncomputable def relabelEdge (G : TemporalGraph V T) (e : Sym2 V) (t t' : Fin T) :
    TemporalGraph V T :=
  (G.deleteEdge e t).addEdge e t'

/-- Snapshot of `relabelEdge G e t t'` at time `t` when `t ≠ t'`. -/
theorem snapshot_relabelEdge_src (G : TemporalGraph V T) (e : Sym2 V) {t t' : Fin T}
    (hne : t ≠ t') :
    (G.relabelEdge e t t').snapshot t = (G.snapshot t).deleteEdges {e} := by
  simp only [relabelEdge, snapshot_addEdge_ne _ _ hne, snapshot_deleteEdge_self]

/-- Snapshot of `relabelEdge G e t t'` at time `t'` when `t ≠ t'`. -/
theorem snapshot_relabelEdge_dst (G : TemporalGraph V T) (e : Sym2 V) {t t' : Fin T}
    (hne : t ≠ t') :
    (G.relabelEdge e t t').snapshot t' = G.snapshot t' ⊔ SimpleGraph.fromEdgeSet {e} := by
  simp only [relabelEdge, snapshot_addEdge_self, snapshot_deleteEdge_ne _ _ hne.symm]

/-- Snapshot of `relabelEdge G e t t'` at any time `s` distinct from `t` and `t'`. -/
theorem snapshot_relabelEdge_other (G : TemporalGraph V T) (e : Sym2 V) {s t t' : Fin T}
    (hst : s ≠ t) (hst' : s ≠ t') :
    (G.relabelEdge e t t').snapshot s = G.snapshot s := by
  simp only [relabelEdge, snapshot_addEdge_ne _ _ hst', snapshot_deleteEdge_ne _ _ hst]

/-- A single edge relabeling operation `(e, t) ↦ (e, t')` transforming `G₁` into `G₂`:
`(e, t)` is present in `G₁`, `(e, t')` is absent from `G₁`, and `G₂ = G₁.relabelEdge e t t'`. -/
def RelabelStep (G₁ G₂ : TemporalGraph V T) (e : Sym2 V) (t t' : Fin T) : Prop :=
  (e, t) ∈ G₁.edges ∧ (e, t') ∉ G₁.edges ∧ G₂ = G₁.relabelEdge e t t'

/-- The source edge of a `RelabelStep` is present in `G₁`. -/
theorem RelabelStep.mem_src {G₁ G₂ : TemporalGraph V T} {e : Sym2 V} {t t' : Fin T}
    (h : RelabelStep G₁ G₂ e t t') : (e, t) ∈ G₁.edges :=
  h.1

/-- The target edge of a `RelabelStep` is absent from `G₁`. -/
theorem RelabelStep.notMem_dst {G₁ G₂ : TemporalGraph V T} {e : Sym2 V} {t t' : Fin T}
    (h : RelabelStep G₁ G₂ e t t') : (e, t') ∉ G₁.edges :=
  h.2.1

/-- The resulting graph of a `RelabelStep` equals `G₁.relabelEdge e t t'`. -/
theorem RelabelStep.eq_relabelEdge {G₁ G₂ : TemporalGraph V T} {e : Sym2 V} {t t' : Fin T}
    (h : RelabelStep G₁ G₂ e t t') : G₂ = G₁.relabelEdge e t t' :=
  h.2.2

/-- Characterization of `RelabelStep`. -/
theorem relabelStep_iff {G₁ G₂ : TemporalGraph V T} {e : Sym2 V} {t t' : Fin T} :
    RelabelStep G₁ G₂ e t t' ↔
      (e, t) ∈ G₁.edges ∧ (e, t') ∉ G₁.edges ∧ G₂ = G₁.relabelEdge e t t' :=
  Iff.rfl

/-- Any `RelabelStep` changes the time label (`t ≠ t'`). -/
theorem RelabelStep.ne_time {G₁ G₂ : TemporalGraph V T} {e : Sym2 V} {t t' : Fin T}
    (h : RelabelStep G₁ G₂ e t t') : t ≠ t' := by
  rintro rfl
  exact h.2.1 h.1

/-- Any `RelabelStep` acts on a non-diagonal unordered pair (`¬e.IsDiag`). -/
theorem RelabelStep.not_isDiag {G₁ G₂ : TemporalGraph V T} {e : Sym2 V} {t t' : Fin T}
    (h : RelabelStep G₁ G₂ e t t') : ¬e.IsDiag :=
  (G₁.snapshot t).not_isDiag_of_mem_edgeSet h.1

/-- The exact edge set of `G₂` after `RelabelStep G₁ G₂ e t t'`. -/
theorem RelabelStep.edges_eq {G₁ G₂ : TemporalGraph V T} {e : Sym2 V} {t t' : Fin T}
    (h : RelabelStep G₁ G₂ e t t') :
    G₂.edges = insert (e, t') (G₁.edges \ {(e, t)}) := by
  rcases h with ⟨hsrc, hdst, rfl⟩
  have hne : t ≠ t' := fun heq => hdst (heq ▸ hsrc)
  have hnd : ¬e.IsDiag := (G₁.snapshot t).not_isDiag_of_mem_edgeSet hsrc
  ext ⟨e', s⟩
  simp only [mem_edges_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  by_cases hst' : s = t'
  · subst hst'
    rw [snapshot_relabelEdge_dst G₁ e hne, SimpleGraph.edgeSet_sup,
      SimpleGraph.edgeSet_fromEdgeSet]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (hmem | ⟨rfl, _⟩)
      · exact Or.inr ⟨hmem, fun ⟨_, ht⟩ => hne.symm ht⟩
      · exact Or.inl ⟨rfl, trivial⟩
    · rintro (⟨rfl, _⟩ | ⟨hmem, _⟩)
      · exact Or.inr ⟨rfl, hnd⟩
      · exact Or.inl hmem
  · by_cases hst : s = t
    · subst hst
      rw [snapshot_relabelEdge_src G₁ e hne, SimpleGraph.edgeSet_deleteEdges]
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, hne, and_false, false_or, and_true]
    · rw [snapshot_relabelEdge_other G₁ e hst hst']
      simp only [hst', hst, and_false, false_or, not_false_eq_true, and_true]

/-- Edge relabeling operations are reversible: `(e, t) ↦ (e, t')` reverses to `(e, t') ↦ (e, t)`. -/
theorem RelabelStep.symm {G₁ G₂ : TemporalGraph V T} {e : Sym2 V} {t t' : Fin T}
    (h : RelabelStep G₁ G₂ e t t') : RelabelStep G₂ G₁ e t' t := by
  have hedges := h.edges_eq
  have hne := h.ne_time
  have hmem₂ : (e, t') ∈ G₂.edges := by rw [hedges]; exact Set.mem_insert _ _
  have hnmem₂ : (e, t) ∉ G₂.edges := by
    rw [hedges]
    rintro (heq | ⟨_, hne'⟩)
    · exact hne (Prod.mk.inj heq).2
    · exact hne' rfl
  refine ⟨hmem₂, hnmem₂, ?_⟩
  have hback : RelabelStep G₂ (G₂.relabelEdge e t' t) e t' t := ⟨hmem₂, hnmem₂, rfl⟩
  rw [eq_iff_edges_eq, hback.edges_eq, hedges]
  ext p
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · intro hp
    by_cases hpt : p = (e, t)
    · exact Or.inl hpt
    · refine Or.inr ⟨Or.inr ⟨hp, hpt⟩, ?_⟩
      rintro rfl
      exact h.2.1 hp
  · rintro (rfl | ⟨(rfl | ⟨hp, _⟩), hne'⟩)
    · exact h.1
    · exact (hne' rfl).elim
    · exact hp

/-- Adding an edge preserves connectedness of a snapshot. -/
theorem connected_sup_fromEdgeSet {H : SimpleGraph V} (hH : H.Connected) (s : Set (Sym2 V)) :
    (H ⊔ SimpleGraph.fromEdgeSet s).Connected :=
  { preconnected := fun u v => (hH u v).mono le_sup_left
    nonempty := hH.nonempty }

/-- A relabeling operation on an always-connected temporal graph preserves always-connectedness
iff the relabeled edge is a non-bridge. -/
theorem RelabelStep.alwaysConnected_iff_isNonBridge {G₁ G₂ : TemporalGraph V T}
    {e : Sym2 V} {t t' : Fin T} (hG₁ : G₁.AlwaysConnected) (hstep : RelabelStep G₁ G₂ e t t') :
    G₂.AlwaysConnected ↔ G₁.IsNonBridge e t := by
  have hne := hstep.ne_time
  rcases hstep with ⟨hsrc, _, rfl⟩
  constructor
  · intro hG₂
    refine ⟨hsrc, ?_⟩
    have ht : ((G₁.snapshot t).deleteEdges {e}).Connected := by
      simpa only [snapshot_relabelEdge_src G₁ e hne] using hG₂ t
    exact (connected_deleteEdges_iff_not_isBridge hG₁ hsrc).mp ht
  · intro hnb s
    by_cases hst : s = t
    · subst hst
      rw [snapshot_relabelEdge_src G₁ e hne]
      exact (connected_deleteEdges_iff_not_isBridge hG₁ hsrc).mpr hnb.2
    · by_cases hst' : s = t'
      · subst hst'
        rw [snapshot_relabelEdge_dst G₁ e hne]
        exact connected_sup_fromEdgeSet (hG₁ s) {e}
      · rw [snapshot_relabelEdge_other G₁ e hst hst']
        exact hG₁ s

/-- A *valid reconfiguration step* transforms an always-connected temporal graph `G₁` into an
always-connected temporal graph `G₂` via a single edge relabeling operation. -/
def ValidStep (G₁ G₂ : TemporalGraph V T) : Prop :=
  G₁.AlwaysConnected ∧ G₂.AlwaysConnected ∧ ∃ e t t', RelabelStep G₁ G₂ e t t'

/-- The source graph of a valid step is always-connected. -/
theorem ValidStep.alwaysConnected_src {G₁ G₂ : TemporalGraph V T} (h : ValidStep G₁ G₂) :
    G₁.AlwaysConnected :=
  h.1

/-- The target graph of a valid step is always-connected. -/
theorem ValidStep.alwaysConnected_dst {G₁ G₂ : TemporalGraph V T} (h : ValidStep G₁ G₂) :
    G₂.AlwaysConnected :=
  h.2.1

/-- A valid step is realized by a single edge relabeling operation. -/
theorem ValidStep.exists_relabelStep {G₁ G₂ : TemporalGraph V T} (h : ValidStep G₁ G₂) :
    ∃ e t t', RelabelStep G₁ G₂ e t t' :=
  h.2.2

/-- Constructor for `ValidStep`. -/
theorem ValidStep.of_relabelStep {G₁ G₂ : TemporalGraph V T}
    (h₁ : G₁.AlwaysConnected) (h₂ : G₂.AlwaysConnected) {e : Sym2 V} {t t' : Fin T}
    (hr : RelabelStep G₁ G₂ e t t') : ValidStep G₁ G₂ :=
  ⟨h₁, h₂, e, t, t', hr⟩

/-- Characterization of a valid step on an always-connected graph via relabeling a non-bridge. -/
theorem validStep_iff_nonBridge {G₁ G₂ : TemporalGraph V T} :
    ValidStep G₁ G₂ ↔
      G₁.AlwaysConnected ∧ ∃ e t t', RelabelStep G₁ G₂ e t t' ∧ G₁.IsNonBridge e t := by
  constructor
  · rintro ⟨h₁, h₂, e, t, t', hstep⟩
    exact ⟨h₁, e, t, t', hstep, (hstep.alwaysConnected_iff_isNonBridge h₁).mp h₂⟩
  · rintro ⟨h₁, e, t, t', hstep, hnb⟩
    exact ⟨h₁, (hstep.alwaysConnected_iff_isNonBridge h₁).mpr hnb, e, t, t', hstep⟩

/-- Valid reconfiguration steps are reversible. -/
theorem ValidStep.symm {G₁ G₂ : TemporalGraph V T} (h : ValidStep G₁ G₂) :
    ValidStep G₂ G₁ := by
  rcases h with ⟨h₁, h₂, e, t, t', hstep⟩
  exact ⟨h₂, h₁, e, t', t, hstep.symm⟩

/-- Length of a reconfiguration sequence `(𝒢⁰, 𝒢¹, …, 𝒢ᵏ)` is the number of transitions `k`. -/
def seqLength (seq : List (TemporalGraph V T)) : ℕ :=
  seq.length - 1

/-- A *valid reconfiguration sequence* from `G₁` to `G₂` is a nonempty list of always-connected
temporal graphs `(𝒢⁰, 𝒢¹, …, 𝒢ᵏ)` starting at `G₁` and ending at `G₂` such that consecutive
graphs are related by `ValidStep`. -/
def ValidReconfSeq (G₁ G₂ : TemporalGraph V T) (seq : List (TemporalGraph V T)) : Prop :=
  G₁.AlwaysConnected ∧
    seq.head? = some G₁ ∧
    seq.getLast? = some G₂ ∧
    ∀ i (hi : i + 1 < seq.length), ValidStep seq[i] seq[i + 1]

/-- The starting graph of a valid reconfiguration sequence is always-connected. -/
theorem ValidReconfSeq.alwaysConnected_src {G₁ G₂ : TemporalGraph V T}
    {seq : List (TemporalGraph V T)} (h : ValidReconfSeq G₁ G₂ seq) : G₁.AlwaysConnected :=
  h.1

/-- The `head?` of a valid reconfiguration sequence from `G₁` to `G₂` is `some G₁`. -/
theorem ValidReconfSeq.head?_eq {G₁ G₂ : TemporalGraph V T}
    {seq : List (TemporalGraph V T)} (h : ValidReconfSeq G₁ G₂ seq) : seq.head? = some G₁ :=
  h.2.1

/-- The `getLast?` of a valid reconfiguration sequence from `G₁` to `G₂` is `some G₂`. -/
theorem ValidReconfSeq.getLast?_eq {G₁ G₂ : TemporalGraph V T}
    {seq : List (TemporalGraph V T)} (h : ValidReconfSeq G₁ G₂ seq) : seq.getLast? = some G₂ :=
  h.2.2.1

/-- Each consecutive pair in a valid reconfiguration sequence is a `ValidStep`. -/
theorem ValidReconfSeq.step {G₁ G₂ : TemporalGraph V T} {seq : List (TemporalGraph V T)}
    (h : ValidReconfSeq G₁ G₂ seq) (i : ℕ) (hi : i + 1 < seq.length) :
    ValidStep seq[i] seq[i + 1] :=
  h.2.2.2 i hi

/-- Characterization of `seqLength`. -/
theorem seqLength_eq (seq : List (TemporalGraph V T)) :
    seqLength seq = seq.length - 1 := by
  rfl

/-- Length of a singleton sequence is `0`. -/
@[simp]
theorem seqLength_singleton (G : TemporalGraph V T) : seqLength [G] = 0 := by
  rfl

/-- Length of `G :: seq` when `seq` is nonempty. -/
theorem seqLength_cons_of_pos {G : TemporalGraph V T} {seq : List (TemporalGraph V T)}
    (hpos : 0 < seq.length) : seqLength (G :: seq) = seqLength seq + 1 := by
  simp only [seqLength, List.length_cons]
  omega

/-- Length of `seq ++ [G]` when `seq` is nonempty. -/
theorem seqLength_snoc_of_pos {G : TemporalGraph V T} {seq : List (TemporalGraph V T)}
    (hpos : 0 < seq.length) : seqLength (seq ++ [G]) = seqLength seq + 1 := by
  simp only [seqLength, List.length_append, List.length_singleton]
  omega

/-- Length of a taken prefix `seq.take (k + 1)` when `k < seq.length`. -/
theorem seqLength_take {seq : List (TemporalGraph V T)} {k : ℕ} (hk : k < seq.length) :
    seqLength (seq.take (k + 1)) = k := by
  simp only [seqLength, List.length_take_of_le (by omega : k + 1 ≤ seq.length), Nat.add_sub_cancel]

/-- A valid reconfiguration sequence is nonempty (`0 < seq.length`). -/
theorem ValidReconfSeq.length_pos {G₁ G₂ : TemporalGraph V T} {seq : List (TemporalGraph V T)}
    (h : ValidReconfSeq G₁ G₂ seq) : 0 < seq.length := by
  cases seq with
  | nil => exact absurd h.2.1 (by simp only [List.head?_nil, reduceCtorEq, not_false_eq_true])
  | cons _ _ => simp only [List.length_cons]; omega

/-- The first element of a valid reconfiguration sequence from `G₁` to `G₂` is `G₁`. -/
theorem ValidReconfSeq.getElem_zero {G₁ G₂ : TemporalGraph V T} {seq : List (TemporalGraph V T)}
    (h : ValidReconfSeq G₁ G₂ seq) : seq[0]'(h.length_pos) = G₁ := by
  cases seq with
  | nil => exact (Nat.not_lt_zero _ h.length_pos).elim
  | cons g gs =>
    have hhead := h.2.1
    simp only [List.head?_cons, Option.some.injEq] at hhead
    exact hhead

/-- The last element of a valid reconfiguration sequence from `G₁` to `G₂` is `G₂`. -/
theorem ValidReconfSeq.getElem_last {G₁ G₂ : TemporalGraph V T} {seq : List (TemporalGraph V T)}
    (h : ValidReconfSeq G₁ G₂ seq) :
    seq[seq.length - 1]'(Nat.sub_lt h.length_pos Nat.one_pos) = G₂ := by
  have hne : seq ≠ [] := List.ne_nil_of_length_pos h.length_pos
  have hlast := h.2.2.1
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
  simpa only [List.getLast_eq_getElem] using hlast

/-- Every intermediate graph in a valid reconfiguration sequence is always-connected. -/
theorem ValidReconfSeq.alwaysConnected_getElem {G₁ G₂ : TemporalGraph V T}
    {seq : List (TemporalGraph V T)} (h : ValidReconfSeq G₁ G₂ seq)
    (i : ℕ) (hi : i < seq.length) : seq[i].AlwaysConnected := by
  cases i with
  | zero =>
    rw [h.getElem_zero]
    exact h.1
  | succ j =>
    exact (h.2.2.2 j hi).2.1

/-- The target graph of a valid reconfiguration sequence is always-connected. -/
theorem ValidReconfSeq.alwaysConnected_dst {G₁ G₂ : TemporalGraph V T}
    {seq : List (TemporalGraph V T)} (h : ValidReconfSeq G₁ G₂ seq) :
    G₂.AlwaysConnected := by
  rw [← h.getElem_last]
  exact h.alwaysConnected_getElem _ _

/-- A valid reconfiguration sequence of length `0` has `G₁ = G₂`. -/
theorem ValidReconfSeq.eq_of_seqLength_zero {G₁ G₂ : TemporalGraph V T}
    {seq : List (TemporalGraph V T)} (h : ValidReconfSeq G₁ G₂ seq) (hlen : seqLength seq = 0) :
    G₁ = G₂ := by
  have hpos := h.length_pos
  have h1 : seq.length = 1 := by simp only [seqLength] at hlen; omega
  have h0 := h.getElem_zero
  have hl := h.getElem_last
  simp only [h1, Nat.sub_self] at hl
  exact h0.symm.trans hl

/-- The trivial length-`0` valid reconfiguration sequence from an always-connected `G` to itself. -/
theorem validReconfSeq_singleton {G : TemporalGraph V T} (hG : G.AlwaysConnected) :
    ValidReconfSeq G G [G] := by
  refine ⟨hG, rfl, rfl, ?_⟩
  intro i hi
  simp only [List.length_singleton] at hi
  omega

/-- A single valid step yields a length-`1` valid reconfiguration sequence. -/
theorem validReconfSeq_pair {G₁ G₂ : TemporalGraph V T} (h : ValidStep G₁ G₂) :
    ValidReconfSeq G₁ G₂ [G₁, G₂] := by
  refine ⟨h.1, rfl, rfl, ?_⟩
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  have hi0 : i = 0 := by omega
  subst hi0
  exact h

/-- Prepending a valid step to a valid reconfiguration sequence. -/
theorem ValidReconfSeq.cons {G₀ G₁ G₂ : TemporalGraph V T} {seq : List (TemporalGraph V T)}
    (hstep : ValidStep G₀ G₁) (hseq : ValidReconfSeq G₁ G₂ seq) :
    ValidReconfSeq G₀ G₂ (G₀ :: seq) := by
  have hne : seq ≠ [] := List.ne_nil_of_length_pos hseq.length_pos
  refine ⟨hstep.1, rfl, ?_, ?_⟩
  · rw [List.getLast?_cons_of_ne_nil hne]
    exact hseq.2.2.1
  · intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      rw [hseq.getElem_zero]
      exact hstep
    | succ j =>
      simp only [List.getElem_cons_succ]
      exact hseq.2.2.2 j (by simp only [List.length_cons] at hi; omega)

/-- Appending a valid step to the end of a valid reconfiguration sequence. -/
theorem ValidReconfSeq.snoc {G₁ G₂ G₃ : TemporalGraph V T} {seq : List (TemporalGraph V T)}
    (hseq : ValidReconfSeq G₁ G₂ seq) (hstep : ValidStep G₂ G₃) :
    ValidReconfSeq G₁ G₃ (seq ++ [G₃]) := by
  have hne : seq ≠ [] := List.ne_nil_of_length_pos hseq.length_pos
  refine ⟨hseq.1, ?_, ?_, ?_⟩
  · rw [List.head?_append_of_ne_nil _ hne]
    exact hseq.2.1
  · simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < seq.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact hseq.2.2.2 i hlt
    · have hi_eq : i = seq.length - 1 := by omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simp only [hi_eq, hseq.getElem_last, List.getElem_singleton]
      exact hstep

/-- Reversing a valid reconfiguration sequence yields a valid reconfiguration sequence in the
opposite direction with the same length. -/
theorem ValidReconfSeq.reverse {G₁ G₂ : TemporalGraph V T} {seq : List (TemporalGraph V T)}
    (hseq : ValidReconfSeq G₁ G₂ seq) : ValidReconfSeq G₂ G₁ seq.reverse := by
  refine ⟨hseq.alwaysConnected_dst, ?_, ?_, ?_⟩
  · rw [List.head?_reverse]
    exact hseq.2.2.1
  · rw [List.getLast?_reverse]
    exact hseq.2.1
  · intro i hi
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have hidx : seq.length - 1 - (i + 1) + 1 = seq.length - 1 - i := by omega
    have hstep := hseq.2.2.2 (seq.length - 1 - (i + 1)) (by omega)
    simpa only [hidx] using hstep.symm

/-- Sequence length is preserved under reversal. -/
@[simp]
theorem seqLength_reverse (seq : List (TemporalGraph V T)) :
    seqLength seq.reverse = seqLength seq := by
  simp only [seqLength, List.length_reverse]

/-- Concatenating two valid reconfiguration sequences sharing the midpoint `G₂` (dropping the
duplicate copy of `G₂`). -/
theorem ValidReconfSeq.append {G₁ G₂ G₃ : TemporalGraph V T}
    {seq₁ seq₂ : List (TemporalGraph V T)}
    (h₁ : ValidReconfSeq G₁ G₂ seq₁) (h₂ : ValidReconfSeq G₂ G₃ seq₂) :
    ValidReconfSeq G₁ G₃ (seq₁ ++ seq₂.tail) := by
  cases seq₂ with
  | nil => exact (Nat.not_lt_zero _ h₂.length_pos).elim
  | cons g gs =>
    have hg : g = G₂ := by
      have hh := h₂.2.1
      simp only [List.head?_cons, Option.some.injEq] at hh
      exact hh
    subst hg
    simp only [List.tail_cons]
    cases gs with
    | nil =>
      have h23 : g = G₃ := by
        have hl := h₂.2.2.1
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        exact hl
      subst h23
      simpa only [List.append_nil] using h₁
    | cons g' gs' =>
      have hne₁ : seq₁ ≠ [] := List.ne_nil_of_length_pos h₁.length_pos
      refine ⟨h₁.1, ?_, ?_, ?_⟩
      · rw [List.head?_append_of_ne_nil _ hne₁]
        exact h₁.2.1
      · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        have hl := h₂.2.2.1
        rwa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at hl
      · intro i hi
        simp only [List.length_append] at hi
        by_cases hlt : i + 1 < seq₁.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
          exact h₁.2.2.2 i hlt
        · by_cases heq : i + 1 = seq₁.length
          · have hi_eq : i = seq₁.length - 1 := by omega
            have hidx : i + 1 - seq₁.length = 0 := by omega
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have hleft : seq₁[i]'(by omega) = g := by
              simpa only [hi_eq] using h₁.getElem_last
            have hright : (g' :: gs')[i + 1 - seq₁.length]'(by omega) = g' := by
              simp only [hidx, List.getElem_cons_zero]
            rw [hleft, hright]
            simpa only [Nat.zero_add, List.getElem_cons_zero, List.getElem_cons_succ] using
              h₂.2.2.2 0 (by simp only [List.length_cons]; omega)
          · have hge : seq₁.length ≤ i := by omega
            rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
            have hstep :=
              h₂.2.2.2 (i - seq₁.length + 1) (by simp only [List.length_cons] at hi ⊢; omega)
            have hidx : i + 1 - seq₁.length = i - seq₁.length + 1 := by omega
            simpa only [List.getElem_cons_succ, hidx] using hstep

/-- Length of a concatenated valid reconfiguration sequence is the sum of the two lengths. -/
theorem seqLength_append_tail {G₁ G₂ G₃ : TemporalGraph V T}
    {seq₁ seq₂ : List (TemporalGraph V T)}
    (h₁ : ValidReconfSeq G₁ G₂ seq₁) (h₂ : ValidReconfSeq G₂ G₃ seq₂) :
    seqLength (seq₁ ++ seq₂.tail) = seqLength seq₁ + seqLength seq₂ := by
  have hp₁ := h₁.length_pos
  have hp₂ := h₂.length_pos
  simp only [seqLength, List.length_append, List.length_tail]
  omega

/-- Taking a prefix of length `k + 1` of a valid reconfiguration sequence yields a valid
reconfiguration sequence of length `k`. -/
theorem ValidReconfSeq.take {G₁ G₂ : TemporalGraph V T} {seq : List (TemporalGraph V T)}
    (h : ValidReconfSeq G₁ G₂ seq) {k : ℕ} (hk : k < seq.length) :
    ValidReconfSeq G₁ (seq[k]'hk) (seq.take (k + 1)) := by
  have hlen : (seq.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
  have hne : seq.take (k + 1) ≠ [] := by
    intro hnil
    have h0 : (seq.take (k + 1)).length = 0 := by rw [hnil]; rfl
    omega
  refine ⟨h.1, ?_, ?_, ?_⟩
  · rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero, List.getElem_take, h.getElem_zero]
  · rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem, Option.some.injEq]
    simp only [List.getElem_take, hlen, Nat.add_sub_cancel]
  · intro i hi
    simp only [List.getElem_take]
    exact h.2.2.2 i (by omega)

/-- Existence of a valid reconfiguration sequence between `G₁` and `G₂`. -/
def Reconfigurable (G₁ G₂ : TemporalGraph V T) : Prop :=
  ∃ seq, ValidReconfSeq G₁ G₂ seq

/-- Characterization of `Reconfigurable`. -/
theorem reconfigurable_iff {G₁ G₂ : TemporalGraph V T} :
    Reconfigurable G₁ G₂ ↔ ∃ seq, ValidReconfSeq G₁ G₂ seq :=
  Iff.rfl

/-- `Reconfigurable` is symmetric. -/
theorem Reconfigurable.symm {G₁ G₂ : TemporalGraph V T} (h : Reconfigurable G₁ G₂) :
    Reconfigurable G₂ G₁ := by
  rcases h with ⟨seq, hseq⟩
  exact ⟨seq.reverse, hseq.reverse⟩

/-- `Reconfigurable` is transitive. -/
theorem Reconfigurable.trans {G₁ G₂ G₃ : TemporalGraph V T}
    (h₁ : Reconfigurable G₁ G₂) (h₂ : Reconfigurable G₂ G₃) :
    Reconfigurable G₁ G₃ := by
  rcases h₁ with ⟨seq₁, hseq₁⟩
  rcases h₂ with ⟨seq₂, hseq₂⟩
  exact ⟨seq₁ ++ seq₂.tail, hseq₁.append hseq₂⟩

/-- The number of time steps at which the static edge `e` is active in `G`. -/
noncomputable def multiplicity (G : TemporalGraph V T) (e : Sym2 V) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Fin T => (e, t) ∈ G.edges).card

/-- Standing assumption (Section 2): `G₁` and `G₂` have the same number of temporal edges between
every pair of vertices. -/
def SameEdgeMultiplicity (G₁ G₂ : TemporalGraph V T) : Prop :=
  ∀ e : Sym2 V, G₁.multiplicity e = G₂.multiplicity e

/-- Characterization of `SameEdgeMultiplicity`. -/
theorem sameEdgeMultiplicity_iff {G₁ G₂ : TemporalGraph V T} :
    SameEdgeMultiplicity G₁ G₂ ↔ ∀ e : Sym2 V, G₁.multiplicity e = G₂.multiplicity e :=
  Iff.rfl

/-- Characterization of `multiplicity`. -/
theorem multiplicity_eq (G : TemporalGraph V T) (e : Sym2 V) :
    G.multiplicity e =
      let _ := Classical.decPred fun t : Fin T => (e, t) ∈ G.edges
      (Finset.univ.filter fun t : Fin T => (e, t) ∈ G.edges).card := by
  rfl

/-- `SameEdgeMultiplicity` is reflexive. -/
theorem sameEdgeMultiplicity_refl (G : TemporalGraph V T) : SameEdgeMultiplicity G G :=
  fun _ => rfl

/-- `SameEdgeMultiplicity` is symmetric. -/
theorem SameEdgeMultiplicity.symm {G₁ G₂ : TemporalGraph V T} (h : SameEdgeMultiplicity G₁ G₂) :
    SameEdgeMultiplicity G₂ G₁ :=
  fun e => (h e).symm

/-- `SameEdgeMultiplicity` is transitive. -/
theorem SameEdgeMultiplicity.trans {G₁ G₂ G₃ : TemporalGraph V T}
    (h₁ : SameEdgeMultiplicity G₁ G₂) (h₂ : SameEdgeMultiplicity G₂ G₃) :
    SameEdgeMultiplicity G₁ G₃ :=
  fun e => (h₁ e).trans (h₂ e)

/-- A single edge relabeling preserves edge multiplicities for every pair of vertices. -/
theorem RelabelStep.sameEdgeMultiplicity {G₁ G₂ : TemporalGraph V T} {e : Sym2 V} {t t' : Fin T}
    (h : RelabelStep G₁ G₂ e t t') : SameEdgeMultiplicity G₁ G₂ := by
  classical
  intro e'
  have hedges := h.edges_eq
  by_cases hee : e' = e
  · subst hee
    set s₁ := Finset.univ.filter fun s : Fin T => (e', s) ∈ G₁.edges
    set s₂ := Finset.univ.filter fun s : Fin T => (e', s) ∈ G₂.edges
    change s₁.card = s₂.card
    have hs₂ : s₂ = insert t' (s₁.erase t) := by
      ext s
      simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase, hedges, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        Prod.mk.injEq, true_and]
      tauto
    have ht₁ : t ∈ s₁ := by simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and]; exact h.1
    have ht'₁ : t' ∉ s₁.erase t := by
      simp only [s₁, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro _ hmem
      exact h.2.1 hmem
    rw [hs₂, Finset.card_insert_of_notMem ht'₁, Finset.card_erase_add_one ht₁]
  · simp only [multiplicity]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hedges, Set.mem_insert_iff,
      Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq, hee, false_and, false_or,
      not_false_eq_true, and_true]

/-- Any valid reconfiguration sequence preserves edge multiplicities. -/
theorem ValidReconfSeq.sameEdgeMultiplicity {G₁ G₂ : TemporalGraph V T}
    {seq : List (TemporalGraph V T)} (h : ValidReconfSeq G₁ G₂ seq) :
    SameEdgeMultiplicity G₁ G₂ := by
  have hall : ∀ i (hi : i < seq.length), SameEdgeMultiplicity G₁ seq[i] := by
    intro i hi
    induction i with
    | zero =>
      rw [h.getElem_zero]
      exact sameEdgeMultiplicity_refl G₁
    | succ j ih =>
      have hstep := h.2.2.2 j hi
      rcases hstep.2.2 with ⟨e, t, t', hr⟩
      exact (ih (by omega)).trans hr.sameEdgeMultiplicity
  rw [← h.getElem_last]
  exact hall _ _

/-- If `G₁` and `G₂` have the same edge multiplicity and `(e, t) ∈ ℰ₁ \ ℰ₂`, then there exists a
time `t'` with `(e, t') ∈ ℰ₂ \ ℰ₁`. -/
theorem exists_mem_edges_right_of_mem_diff {G₁ G₂ : TemporalGraph V T}
    (hmult : SameEdgeMultiplicity G₁ G₂) {e : Sym2 V} {t : Fin T}
    (hmem : (e, t) ∈ G₁.edges) (hnmem : (e, t) ∉ G₂.edges) :
    ∃ t' : Fin T, (e, t') ∈ G₂.edges ∧ (e, t') ∉ G₁.edges := by
  classical
  set s₁ := Finset.univ.filter fun s : Fin T => (e, s) ∈ G₁.edges
  set s₂ := Finset.univ.filter fun s : Fin T => (e, s) ∈ G₂.edges
  have hcard : s₁.card = s₂.card := hmult e
  by_contra hcontra
  push Not at hcontra
  have hsub : s₂ ⊆ s₁ := by
    intro s hs
    simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact hcontra s hs
  have heq : s₂ = s₁ := Finset.eq_of_subset_of_card_le hsub hcard.le
  have ht₁ : t ∈ s₁ := by simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and]; exact hmem
  rw [← heq] at ht₁
  simp only [s₂, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁
  exact hnmem ht₁

section Finite

variable [Fintype V]

/-- The finite set of temporal edges `ℰ` of `G`. -/
noncomputable def edgeFinset (G : TemporalGraph V T) : Finset (Sym2 V × Fin T) := by
  classical
  exact Finset.univ.filter fun p => p ∈ G.edges

/-- Membership in `G.edgeFinset` matches membership in `G.edges`. -/
@[simp]
theorem mem_edgeFinset {G : TemporalGraph V T} {p : Sym2 V × Fin T} :
    p ∈ G.edgeFinset ↔ p ∈ G.edges := by
  classical
  simp only [edgeFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The total number of temporal edges `M = |ℰ|`. -/
noncomputable def edgeCount (G : TemporalGraph V T) : ℕ :=
  G.edgeFinset.card

/-- `G.edgeCount` equals `G.edgeFinset.card`. -/
theorem edgeCount_eq (G : TemporalGraph V T) : G.edgeCount = G.edgeFinset.card := by
  rfl

/-- A single edge relabeling preserves the total edge count `M`. -/
theorem RelabelStep.edgeCount_eq {G₁ G₂ : TemporalGraph V T} {e : Sym2 V} {t t' : Fin T}
    (h : RelabelStep G₁ G₂ e t t') : G₂.edgeCount = G₁.edgeCount := by
  classical
  have hedges := h.edges_eq
  have hfin : G₂.edgeFinset = insert (e, t') (G₁.edgeFinset.erase (e, t)) := by
    ext p
    simp only [mem_edgeFinset, Finset.mem_insert, Finset.mem_erase, hedges,
      Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    tauto
  have hmem : (e, t) ∈ G₁.edgeFinset := mem_edgeFinset.mpr h.1
  have hnmem : (e, t') ∉ G₁.edgeFinset.erase (e, t) := by
    simp only [Finset.mem_erase, mem_edgeFinset, not_and]
    intro _ hm
    exact h.2.1 hm
  simp only [edgeCount, hfin, Finset.card_insert_of_notMem hnmem, Finset.card_erase_add_one hmem]

/-- Any valid reconfiguration sequence preserves the total edge count `M`. -/
theorem ValidReconfSeq.edgeCount_eq {G₁ G₂ : TemporalGraph V T}
    {seq : List (TemporalGraph V T)} (h : ValidReconfSeq G₁ G₂ seq) :
    G₂.edgeCount = G₁.edgeCount := by
  have hall : ∀ i (hi : i < seq.length), seq[i].edgeCount = G₁.edgeCount := by
    intro i hi
    induction i with
    | zero => rw [h.getElem_zero]
    | succ j ih =>
      rcases (h.2.2.2 j hi).2.2 with ⟨e, t, t', hr⟩
      exact hr.edgeCount_eq.trans (ih (by omega))
  rw [← h.getElem_last]
  exact hall _ _

/-- The finite set of temporal edges in `G₁` that are not in `G₂`, i.e., `ℰ₁ \ ℰ₂`. -/
noncomputable def diffEdges (G₁ G₂ : TemporalGraph V T) : Finset (Sym2 V × Fin T) := by
  classical
  exact G₁.edgeFinset \ G₂.edgeFinset

/-- Membership in `diffEdges G₁ G₂`. -/
@[simp]
theorem mem_diffEdges {G₁ G₂ : TemporalGraph V T} {p : Sym2 V × Fin T} :
    p ∈ diffEdges G₁ G₂ ↔ p ∈ G₁.edges ∧ p ∉ G₂.edges := by
  classical
  simp only [diffEdges, Finset.mem_sdiff, mem_edgeFinset]

/-- The difference `δ(𝒢₁, 𝒢₂) = |ℰ₁ \ ℰ₂|` (Section 3). -/
noncomputable def diffCount (G₁ G₂ : TemporalGraph V T) : ℕ :=
  (diffEdges G₁ G₂).card

/-- `diffCount G₁ G₂` equals `(diffEdges G₁ G₂).card`. -/
theorem diffCount_eq (G₁ G₂ : TemporalGraph V T) :
    diffCount G₁ G₂ = (diffEdges G₁ G₂).card := by
  rfl

/-- `δ(𝒢₁, 𝒢₂) ≤ M₁`. -/
theorem diffCount_le_edgeCount (G₁ G₂ : TemporalGraph V T) :
    diffCount G₁ G₂ ≤ G₁.edgeCount := by
  classical
  exact Finset.card_le_card Finset.sdiff_subset

/-- Under `SameEdgeMultiplicity`, `δ(𝒢₁, 𝒢₂) = 0` iff `𝒢₁ = 𝒢₂`. -/
theorem diffCount_eq_zero_iff {G₁ G₂ : TemporalGraph V T}
    (hmult : SameEdgeMultiplicity G₁ G₂) :
    diffCount G₁ G₂ = 0 ↔ G₁ = G₂ := by
  classical
  constructor
  · intro h0
    have hempty : diffEdges G₁ G₂ = ∅ := Finset.card_eq_zero.mp h0
    rw [eq_iff_edges_eq]
    ext ⟨e, t⟩
    constructor
    · intro h1
      by_contra h2
      have hmem : (e, t) ∈ diffEdges G₁ G₂ := mem_diffEdges.mpr ⟨h1, h2⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
    · intro h2
      by_contra h1
      obtain ⟨t', ht'1, ht'2⟩ := exists_mem_edges_right_of_mem_diff hmult.symm h2 h1
      have hmem : (e, t') ∈ diffEdges G₁ G₂ := mem_diffEdges.mpr ⟨ht'1, ht'2⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
  · rintro rfl
    simp only [diffCount, diffEdges, Finset.sdiff_self, Finset.card_empty]

end Finite

end TemporalGraph

end Papers.arxiv_2510_15593
