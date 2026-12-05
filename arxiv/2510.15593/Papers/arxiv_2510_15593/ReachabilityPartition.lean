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

public import Papers.arxiv_2510_15593.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Reachability Partitions of Bridges

Formalization of Section 2 (`sec:reachability_partition`, `main.tex:180-254`) of Sievers, Skretas,
and Tennigkeit, *Temporal Graph Reconfiguration for Always-Connected Graphs* (`arXiv:2510.15593`).

## Main definitions

* `TemporalGraph.reachComp`: the reachability component `Comp(u, e, t)` of `u` in `𝒢(t) - (e, t)`.
* `TemporalGraph.IsCrossingEdge`: an edge `e'` crossing the reachability partition of a bridge
  `(s(u, v), t)`.

## Main results

* `TemporalGraph.disjoint_reachComp`, `TemporalGraph.union_reachComp_eq_univ`,
  `TemporalGraph.natCard_connectedComponent_deleteEdges_bridge`: for any bridge `(s(u, v), t)` in
  an always-connected temporal graph, `Comp(u, s(u, v), t)` and `Comp(v, s(u, v), t)` partition
  `V` into the exact two connected components of `𝒢(t) - (s(u, v), t)`.
* `TemporalGraph.relabel_turns_bridge_to_nonBridge_iff` (`lm:cut_edges`): a valid edge relabeling
  `(e', t') ↦ (e', t)` turns a bridge `(s(u, v), t)` into a non-bridge iff `e'` is a crossing edge
  in the reachability partition of `(s(u, v), t)`.
* `TemporalGraph.reachComp_relabel_eq_of_isBridge` (`lm:reachability_partition_unchanged`): any
  valid edge relabeling that leaves `(s(u, v), t)` a bridge preserves its reachability partition.
* `TemporalGraph.reachComp_eq_of_validReconfSeq_isBridge`: multi-step invariance along any valid
  reconfiguration sequence throughout which `(s(u, v), t)` remains a bridge.
-/

public section

namespace Papers.arxiv_2510_15593

namespace TemporalGraph

universe u

variable {V : Type u} {T : ℕ}

/-- The reachability component `Comp(u, e, t)` (`main.tex:196-200`): the set of vertices reachable
from `u` in the snapshot `𝒢(t) - (e, t)`. -/
def reachComp (G : TemporalGraph V T) (u : V) (e : Sym2 V) (t : Fin T) : Set V :=
  {x | ((G.snapshot t).deleteEdges {e}).Reachable u x}

/-- Membership in `reachComp G u e t`. -/
@[simp]
theorem mem_reachComp_iff {G : TemporalGraph V T} {u x : V} {e : Sym2 V} {t : Fin T} :
    x ∈ G.reachComp u e t ↔ ((G.snapshot t).deleteEdges {e}).Reachable u x :=
  Iff.rfl

/-- Every vertex lies in its own reachability component. -/
theorem mem_reachComp_self (G : TemporalGraph V T) (u : V) (e : Sym2 V) (t : Fin T) :
    u ∈ G.reachComp u e t :=
  SimpleGraph.Reachable.refl u

/-- For a bridge `(s(u, v), t)`, `Comp(u, s(u, v), t)` and `Comp(v, s(u, v), t)` are disjoint. -/
theorem disjoint_reachComp {G : TemporalGraph V T} {u v : V} {t : Fin T}
    (hbr : G.IsBridge s(u, v) t) :
    Disjoint (G.reachComp u s(u, v) t) (G.reachComp v s(u, v) t) := by
  rw [Set.disjoint_left]
  intro x hux hvx
  have hnot : ¬((G.snapshot t).deleteEdges {s(u, v)}).Reachable u v :=
    SimpleGraph.isBridge_iff.mp hbr.snapshot_isBridge
  exact hnot (hux.trans hvx.symm)

/-- For a bridge `(s(u, v), t)` in an always-connected temporal graph, every vertex belongs to
either `Comp(u, s(u, v), t)` or `Comp(v, s(u, v), t)`. -/
theorem mem_reachComp_or_mem_reachComp {G : TemporalGraph V T} (hG : G.AlwaysConnected)
    {u v : V} {t : Fin T} (x : V) :
    x ∈ G.reachComp u s(u, v) t ∨ x ∈ G.reachComp v s(u, v) t := by
  obtain ⟨p, hp⟩ := ((hG.snapshot t) u x).exists_isPath
  by_cases hmem : s(u, v) ∈ p.edges
  · cases p with
    | nil => simp only [SimpleGraph.Walk.edges_nil, List.not_mem_nil] at hmem
    | @cons _ w _ hadj p' =>
      have hu_not : u ∉ p'.support := by
        have hnd := hp.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hnot_in : s(u, v) ∉ p'.edges := by
        intro h
        exact hu_not (p'.fst_mem_support_of_mem_edges h)
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      have hsw : s(u, v) = s(u, w) := hmem.resolve_right hnot_in
      have hwv : w = v := by
        rcases Sym2.eq_iff.mp hsw with ⟨_, h⟩ | ⟨h₁, h₂⟩
        · exact h.symm
        · exact h₁.symm.trans h₂.symm
      subst hwv
      refine Or.inr ?_
      rw [mem_reachComp_iff, SimpleGraph.reachable_deleteEdges_iff_exists_walk]
      exact ⟨p', hnot_in⟩
  · refine Or.inl ?_
    rw [mem_reachComp_iff, SimpleGraph.reachable_deleteEdges_iff_exists_walk]
    exact ⟨p, hmem⟩

/-- The reachability components of a bridge cover the entire vertex set `V`. -/
theorem union_reachComp_eq_univ {G : TemporalGraph V T} (hG : G.AlwaysConnected)
    {u v : V} {t : Fin T} :
    G.reachComp u s(u, v) t ∪ G.reachComp v s(u, v) t = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  exact mem_reachComp_or_mem_reachComp hG x

/-- For a bridge `(s(u, v), t)` in an always-connected temporal graph, `Comp(u, s(u, v), t)` and
`Comp(v, s(u, v), t)` are complements of each other. -/
theorem not_mem_reachComp_iff {G : TemporalGraph V T} (hG : G.AlwaysConnected)
    {u v : V} {t : Fin T} (hbr : G.IsBridge s(u, v) t) (x : V) :
    x ∉ G.reachComp u s(u, v) t ↔ x ∈ G.reachComp v s(u, v) t := by
  constructor
  · intro h
    exact (mem_reachComp_or_mem_reachComp hG x).resolve_left h
  · intro hv hu
    exact Set.disjoint_left.mp (disjoint_reachComp hbr) hu hv

/-- Deleting a bridge `(s(u, v), t)` from an always-connected temporal graph increases the number
of connected components of snapshot `t` from `1` to `2` (`main.tex:173, 204`). -/
theorem natCard_connectedComponent_deleteEdges_bridge {G : TemporalGraph V T}
    (hG : G.AlwaysConnected) {u v : V} {t : Fin T} (hbr : G.IsBridge s(u, v) t) :
    Nat.card (((G.snapshot t).deleteEdges {s(u, v)}).ConnectedComponent) = 2 := by
  classical
  set H := (G.snapshot t).deleteEdges {s(u, v)}
  have hne : H.connectedComponentMk u ≠ H.connectedComponentMk v := by
    intro h
    exact SimpleGraph.isBridge_iff.mp hbr.snapshot_isBridge (SimpleGraph.ConnectedComponent.exact h)
  let e : Bool ≃ H.ConnectedComponent :=
    { toFun := fun b => if b then H.connectedComponentMk u else H.connectedComponentMk v
      invFun := fun c => decide (c = H.connectedComponentMk u)
      left_inv := fun b => by
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true, decide_eq_true_eq,
          decide_eq_false_iff_not, Ne.symm hne, not_false_eq_true]
      right_inv := fun c => by
        refine c.ind fun x => ?_
        rcases mem_reachComp_or_mem_reachComp hG (u := u) (v := v) (t := t) x with hx | hx
        · have hc : H.connectedComponentMk x = H.connectedComponentMk u :=
            SimpleGraph.ConnectedComponent.eq.mpr hx.symm
          simp only [hc, decide_true, ↓reduceIte]
        · have hc : H.connectedComponentMk x = H.connectedComponentMk v :=
            SimpleGraph.ConnectedComponent.eq.mpr hx.symm
          simp only [hc, Ne.symm hne, decide_false, Bool.false_eq_true, ↓reduceIte] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- An edge `e'` is a *crossing edge* in the reachability partition of `(s(u, v), t)`
(`main.tex:202`) if one endpoint lies in `Comp(u, s(u, v), t)` and the other lies in
`Comp(v, s(u, v), t)`. -/
def IsCrossingEdge (G : TemporalGraph V T) (u v : V) (t : Fin T) (e' : Sym2 V) : Prop :=
  ∃ x y, e' = s(x, y) ∧
    ((x ∈ G.reachComp u s(u, v) t ∧ y ∈ G.reachComp v s(u, v) t) ∨
      (x ∈ G.reachComp v s(u, v) t ∧ y ∈ G.reachComp u s(u, v) t))

/-- Characterization of `IsCrossingEdge` on an explicit pair `s(x, y)`. -/
theorem isCrossingEdge_mk_iff {G : TemporalGraph V T} {u v x y : V} {t : Fin T} :
    G.IsCrossingEdge u v t s(x, y) ↔
      (x ∈ G.reachComp u s(u, v) t ∧ y ∈ G.reachComp v s(u, v) t) ∨
        (x ∈ G.reachComp v s(u, v) t ∧ y ∈ G.reachComp u s(u, v) t) := by
  constructor
  · rintro ⟨a, b, heq, h⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.symm.imp And.symm And.symm
  · intro h
    exact ⟨x, y, rfl, h⟩

/-- `IsCrossingEdge` is symmetric in `u` and `v`. -/
theorem IsCrossingEdge.symm {G : TemporalGraph V T} {u v : V} {t : Fin T} {e' : Sym2 V}
    (h : G.IsCrossingEdge u v t e') : G.IsCrossingEdge v u t e' := by
  rcases h with ⟨x, y, rfl, hxy⟩
  refine ⟨x, y, rfl, ?_⟩
  rw [Sym2.eq_swap]
  exact hxy.symm

/-- If `(s(u, v), t)` is a bridge and `e' ≠ s(u, v)` is a crossing edge in its reachability
partition, then `(e', t)` is not present in `G`. -/
theorem not_mem_edges_of_isCrossingEdge {G : TemporalGraph V T} {u v : V} {t : Fin T}
    (hbr : G.IsBridge s(u, v) t) {e' : Sym2 V} (hne : e' ≠ s(u, v))
    (hcross : G.IsCrossingEdge u v t e') : (e', t) ∉ G.edges := by
  intro hmem
  rcases hcross with ⟨x, y, rfl, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
  · have hadj : ((G.snapshot t).deleteEdges {s(u, v)}).Adj x y :=
      SimpleGraph.deleteEdges_adj.mpr ⟨(G.snapshot t).mem_edgeSet.mp (mem_edges_iff.mp hmem), hne⟩
    exact Set.disjoint_left.mp (disjoint_reachComp hbr) (hx.trans hadj.reachable) hy
  · have hadj : ((G.snapshot t).deleteEdges {s(u, v)}).Adj x y :=
      SimpleGraph.deleteEdges_adj.mpr ⟨(G.snapshot t).mem_edgeSet.mp (mem_edges_iff.mp hmem), hne⟩
    exact Set.disjoint_left.mp (disjoint_reachComp hbr) (hy.trans hadj.symm.reachable) hx

/-- **Lemma (`lm:cut_edges`, Bridges and Reachability Partition, `main.tex:215-230`).**
Given an always-connected temporal graph `G` and a bridge `(s(u, v), t)`, a valid edge relabeling
operation `(e', t') ↦ (e', t)` on `G` turns `(s(u, v), t)` into a non-bridge if and only if `e'`
is a crossing edge in the reachability partition of `(s(u, v), t)`. -/
theorem relabel_turns_bridge_to_nonBridge_iff {G G' : TemporalGraph V T}
    (hG : G.AlwaysConnected) {u v : V} {t t' : Fin T} {e' : Sym2 V}
    (hbr : G.IsBridge s(u, v) t) (hstep : RelabelStep G G' e' t' t)
    (hG' : G'.AlwaysConnected) :
    G'.IsNonBridge s(u, v) t ↔ G.IsCrossingEdge u v t e' := by
  have hne_t : t' ≠ t := hstep.ne_time
  have hne_e : e' ≠ s(u, v) := by
    intro heq
    subst heq
    exact hstep.notMem_dst hbr.mem_edges
  have hnd_e' : ¬e'.IsDiag := hstep.not_isDiag
  have hmem' : (s(u, v), t) ∈ G'.edges := by
    rw [hstep.edges_eq]
    exact Set.mem_insert_of_mem _ ⟨hbr.mem_edges, fun heq => hne_t (Prod.mk.inj heq).2.symm⟩
  have hsnap' : G'.snapshot t = G.snapshot t ⊔ SimpleGraph.fromEdgeSet {e'} := by
    rw [hstep.eq_relabelEdge, snapshot_relabelEdge_dst G e' hne_t]
  have hdel' : (G'.snapshot t).deleteEdges {s(u, v)} =
      (G.snapshot t).deleteEdges {s(u, v)} ⊔ SimpleGraph.fromEdgeSet {e'} := by
    rw [hsnap']
    ext a b
    simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨(hadj | ⟨heq, hne⟩), hns⟩
      · exact Or.inl ⟨hadj, hns⟩
      · exact Or.inr ⟨heq, hne⟩
    · rintro (⟨hadj, hns⟩ | ⟨heq, hne⟩)
      · exact ⟨Or.inl hadj, hns⟩
      · refine ⟨Or.inr ⟨heq, hne⟩, ?_⟩
        rw [heq]
        exact hne_e
  obtain ⟨x, y⟩ := e'
  have hxy_ne : x ≠ y := by
    intro heq
    subst heq
    exact hnd_e' (Sym2.mk_isDiag_iff.mpr rfl)
  rw [isNonBridge_iff, and_iff_right hmem', ← connected_deleteEdges_iff_not_isBridge hG' hmem',
    hdel', isCrossingEdge_mk_iff]
  constructor
  · intro hconn
    by_contra hnot
    have hnot1 : ¬(x ∈ G.reachComp u s(u, v) t ∧ y ∈ G.reachComp v s(u, v) t) :=
      fun h => hnot (Or.inl h)
    have hnot2 : ¬(x ∈ G.reachComp v s(u, v) t ∧ y ∈ G.reachComp u s(u, v) t) :=
      fun h => hnot (Or.inr h)
    have hsame : (x ∈ G.reachComp u s(u, v) t ∧ y ∈ G.reachComp u s(u, v) t) ∨
        (x ∈ G.reachComp v s(u, v) t ∧ y ∈ G.reachComp v s(u, v) t) := by
      rcases mem_reachComp_or_mem_reachComp hG (u := u) (v := v) (t := t) x with hx | hx <;>
        rcases mem_reachComp_or_mem_reachComp hG (u := u) (v := v) (t := t) y with hy | hy
      · exact Or.inl ⟨hx, hy⟩
      · exact (hnot1 ⟨hx, hy⟩).elim
      · exact (hnot2 ⟨hx, hy⟩).elim
      · exact Or.inr ⟨hx, hy⟩
    have hreach_xy : ((G.snapshot t).deleteEdges {s(u, v)}).Reachable x y := by
      rcases hsame with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact hx.symm.trans hy
      · exact hx.symm.trans hy
    have huv : ((G.snapshot t).deleteEdges {s(u, v)} ⊔
        SimpleGraph.fromEdgeSet {s(x, y)}).Reachable u v := hconn u v
    have htransfer : ∀ {a b : V},
        ((G.snapshot t).deleteEdges {s(u, v)} ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Walk a b →
        ((G.snapshot t).deleteEdges {s(u, v)}).Reachable a b := by
      intro a b w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj _ ih =>
        refine SimpleGraph.Reachable.trans ?_ ih
        rcases hadj with hadj | ⟨heq, _⟩
        · exact hadj.reachable
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hreach_xy
          · exact hreach_xy.symm
    obtain ⟨w⟩ := huv
    exact SimpleGraph.isBridge_iff.mp hbr.snapshot_isBridge (htransfer w)
  · intro hcross
    have hxy_adj : ((G.snapshot t).deleteEdges {s(u, v)} ⊔
        SimpleGraph.fromEdgeSet {s(x, y)}).Adj x y :=
      Or.inr ⟨rfl, hxy_ne⟩
    have huv_new : ((G.snapshot t).deleteEdges {s(u, v)} ⊔
        SimpleGraph.fromEdgeSet {s(x, y)}).Reachable u v := by
      rcases hcross with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact ((hx.mono le_sup_left).trans hxy_adj.reachable).trans (hy.symm.mono le_sup_left)
      · exact ((hy.mono le_sup_left).trans hxy_adj.symm.reachable).trans (hx.symm.mono le_sup_left)
    refine { preconnected := fun a b => ?_, nonempty := (hG.snapshot t).nonempty }
    have ha : ((G.snapshot t).deleteEdges {s(u, v)} ⊔
        SimpleGraph.fromEdgeSet {s(x, y)}).Reachable u a := by
      rcases mem_reachComp_or_mem_reachComp hG (u := u) (v := v) (t := t) a with h | h
      · exact h.mono le_sup_left
      · exact huv_new.trans (h.mono le_sup_left)
    have hb : ((G.snapshot t).deleteEdges {s(u, v)} ⊔
        SimpleGraph.fromEdgeSet {s(x, y)}).Reachable u b := by
      rcases mem_reachComp_or_mem_reachComp hG (u := u) (v := v) (t := t) b with h | h
      · exact h.mono le_sup_left
      · exact huv_new.trans (h.mono le_sup_left)
    exact ha.symm.trans hb

/-- **Lemma (`lm:reachability_partition_unchanged`, Reachability Partition invariant,
`main.tex:234-253`).**
Given an always-connected temporal graph `G` and a bridge `(s(u, v), t)`, any valid edge relabeling
operation `(e', t₁) ↦ (e', t₂)` leaving `(s(u, v), t)` a bridge does not change its reachability
partition. -/
theorem reachComp_relabel_eq_of_isBridge {G G' : TemporalGraph V T}
    (hG : G.AlwaysConnected) (hG' : G'.AlwaysConnected)
    {u v : V} {t t₁ t₂ : Fin T} {e' : Sym2 V}
    (hbr : G.IsBridge s(u, v) t) (hstep : RelabelStep G G' e' t₁ t₂)
    (hbr' : G'.IsBridge s(u, v) t) :
    G'.reachComp u s(u, v) t = G.reachComp u s(u, v) t := by
  have hne : t₁ ≠ t₂ := hstep.ne_time
  by_cases ht₁ : t = t₁
  · subst ht₁
    have hle : (G'.snapshot t).deleteEdges {s(u, v)} ≤ (G.snapshot t).deleteEdges {s(u, v)} := by
      rw [hstep.eq_relabelEdge, snapshot_relabelEdge_src G e' hne]
      exact SimpleGraph.deleteEdges_mono (SimpleGraph.deleteEdges_le _)
    ext a
    constructor
    · intro ha
      exact ha.mono hle
    · intro ha
      by_contra ha'
      have hv' : a ∈ G'.reachComp v s(u, v) t := (not_mem_reachComp_iff hG' hbr' a).mp ha'
      have hv : a ∈ G.reachComp v s(u, v) t := hv'.mono hle
      exact Set.disjoint_left.mp (disjoint_reachComp hbr) ha hv
  · by_cases ht₂ : t = t₂
    · subst ht₂
      have hle : (G.snapshot t).deleteEdges {s(u, v)} ≤ (G'.snapshot t).deleteEdges {s(u, v)} := by
        rw [hstep.eq_relabelEdge, snapshot_relabelEdge_dst G e' hne]
        exact SimpleGraph.deleteEdges_mono le_sup_left
      ext a
      constructor
      · intro ha'
        by_contra ha
        have hv : a ∈ G.reachComp v s(u, v) t := (not_mem_reachComp_iff hG hbr a).mp ha
        have hv' : a ∈ G'.reachComp v s(u, v) t := hv.mono hle
        exact Set.disjoint_left.mp (disjoint_reachComp hbr') ha' hv'
      · intro ha
        exact ha.mono hle
    · have hsnap : G'.snapshot t = G.snapshot t := by
        rw [hstep.eq_relabelEdge, snapshot_relabelEdge_other G e' ht₁ ht₂]
      simp only [reachComp, hsnap]

/-- Corollary of `lm:reachability_partition_unchanged` for the crossing-edge predicate: a valid
relabeling that keeps `(s(u, v), t)` a bridge preserves which static edges cross its reachability
partition. -/
theorem isCrossingEdge_relabel_iff_of_isBridge {G G' : TemporalGraph V T}
    (hG : G.AlwaysConnected) (hG' : G'.AlwaysConnected)
    {u v : V} {t t₁ t₂ : Fin T} {e' f : Sym2 V}
    (hbr : G.IsBridge s(u, v) t) (hstep : RelabelStep G G' e' t₁ t₂)
    (hbr' : G'.IsBridge s(u, v) t) :
    G'.IsCrossingEdge u v t f ↔ G.IsCrossingEdge u v t f := by
  have hu := reachComp_relabel_eq_of_isBridge hG hG' hbr hstep hbr'
  have hbr_sw : G.IsBridge s(v, u) t := by rwa [Sym2.eq_swap]
  have hbr'_sw : G'.IsBridge s(v, u) t := by rwa [Sym2.eq_swap]
  have hv_sw := reachComp_relabel_eq_of_isBridge hG hG' hbr_sw hstep hbr'_sw
  have hv : G'.reachComp v s(u, v) t = G.reachComp v s(u, v) t := by
    simpa only [Sym2.eq_swap] using hv_sw
  simp only [IsCrossingEdge, hu, hv]

/-- Multi-step invariance of the reachability partition along any valid reconfiguration sequence
throughout which `(s(u, v), t)` remains a bridge. -/
theorem reachComp_eq_of_validReconfSeq_isBridge {G₁ G₂ : TemporalGraph V T}
    {seq : List (TemporalGraph V T)} (hseq : ValidReconfSeq G₁ G₂ seq)
    {u v : V} {t : Fin T}
    (hall : ∀ i (hi : i < seq.length), seq[i].IsBridge s(u, v) t) :
    G₂.reachComp u s(u, v) t = G₁.reachComp u s(u, v) t := by
  have hind : ∀ i (hi : i < seq.length),
      seq[i].reachComp u s(u, v) t = G₁.reachComp u s(u, v) t := by
    intro i hi
    induction i with
    | zero => rw [hseq.getElem_zero]
    | succ j ih =>
      have hstep := hseq.step j hi
      rcases hstep.exists_relabelStep with ⟨e', t₁, t₂, hr⟩
      have hstep_eq := reachComp_relabel_eq_of_isBridge hstep.alwaysConnected_src
        hstep.alwaysConnected_dst (hall j (by omega)) hr (hall (j + 1) hi)
      exact hstep_eq.trans (ih (by omega))
  rw [← hseq.getElem_last]
  exact hind _ _

/-- Multi-step invariance of `IsCrossingEdge` along any valid reconfiguration sequence throughout
which `(s(u, v), t)` remains a bridge. -/
theorem isCrossingEdge_iff_of_validReconfSeq_isBridge {G₁ G₂ : TemporalGraph V T}
    {seq : List (TemporalGraph V T)} (hseq : ValidReconfSeq G₁ G₂ seq)
    {u v : V} {t : Fin T} {f : Sym2 V}
    (hall : ∀ i (hi : i < seq.length), seq[i].IsBridge s(u, v) t) :
    G₂.IsCrossingEdge u v t f ↔ G₁.IsCrossingEdge u v t f := by
  have hu := reachComp_eq_of_validReconfSeq_isBridge hseq hall
  have hall_sw : ∀ i (hi : i < seq.length), seq[i].IsBridge s(v, u) t := by
    intro i hi; simpa only [Sym2.eq_swap] using hall i hi
  have hv_sw := reachComp_eq_of_validReconfSeq_isBridge hseq hall_sw
  have hv : G₂.reachComp v s(u, v) t = G₁.reachComp v s(u, v) t := by
    simpa only [Sym2.eq_swap] using hv_sw
  simp only [IsCrossingEdge, hu, hv]

end TemporalGraph

end Papers.arxiv_2510_15593
