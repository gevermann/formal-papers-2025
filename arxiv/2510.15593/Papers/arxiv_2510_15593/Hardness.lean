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

public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2510_15593.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.FinCases
import Papers.arxiv_2510_15593.HardnessReverse

/-!
# NP-Hardness of `LCSR` for Lifetime `T = 2` (Section 4)

Formalizes the Section 4 Theorem (`main.tex:388-390`, proof `392-471`) of Sievers, Skretas, and
Tennigkeit, *Temporal Graph Reconfiguration for Always-Connected Graphs* (`arXiv:2510.15593`):
the Layered Connectivity Shortest Reconfiguration problem (`LCSR`) is NP-hard, even when the
lifetime is restricted to `T = 2`.

We construct an explicit polynomial-time Karp reduction
`vertexCoverToLCSR : Cslib.Complexity.VertexCoverInstance → LCSRInstance` implementing the
Section 4 gadget on `3 n + 7 m` vertices and step bound `2 k + 4 m` (with constant-size always-
connected `T = 2` gadgets for the boundary cases `k > n` and `n = 0`), prove its correctness via
`NormalizedGraph.exists_vertexCover_iff_exists_reconfSeq_le` and equivalence transport of temporal
graphs, prove polynomial-time computability in `Turing.MultiTapeTM.ComputableInPolyTime`, and
compose with `Cslib.Complexity.VertexCover_npHard`.

## Main definitions

* `TemporalGraph.mapEquiv`: transport of a temporal graph along a vertex bijection.
* `vertexCoverToLCSR`: executable polynomial-time reduction from `Cslib.Complexity.VertexCover` to
  `LCSR` with lifetime `2`.

## Main results

* `vertexCoverToLCSR_lifetime`: every reduced instance has lifetime `T = 2`.
* `vertexCoverToLCSR_alwaysConnected`: every reduced instance has always-connected endpoints.
* `vertexCoverToLCSR_mem_iff`: `x ∈ Cslib.Complexity.VertexCover ↔ vertexCoverToLCSR x ∈ LCSR`.
* `computableInPolyTime_vertexCoverToLCSR`: `vertexCoverToLCSR` runs in polynomial time.
* `polyTimeReducible_VertexCover_LCSR`, `polyTimeReducible_VertexCover_LCSR_lifetime_two`:
  polynomial-time Karp reductions from `VertexCover` to `LCSR` (and its `T = 2` restriction).
* `LCSR_npHard`, `LCSR_lifetime_two_npHard` (`thm:np_hard`): NP-hardness of `LCSR`, even for
  lifetime `T = 2`.
-/

public section

namespace Papers.arxiv_2510_15593

open Turing.MultiTapeTM
open TemporalGraph

/-! ### Transporting Temporal Graphs and Reconfiguration Sequences Along Bijections -/

/-- Transport a temporal graph `G` along a vertex bijection `f : V ≃ W`. -/
def TemporalGraph.mapEquiv {V W : Type*} {T : ℕ} (f : V ≃ W)
    (G : TemporalGraph V T) : TemporalGraph W T where
  snapshot t := (G.snapshot t).comap f.symm

/-- Snapshot `t` of `G.mapEquiv f` is `(G.snapshot t).comap f.symm`. -/
theorem TemporalGraph.snapshot_mapEquiv {V W : Type*} {T : ℕ} (f : V ≃ W)
    (G : TemporalGraph V T) (t : Fin T) :
    (G.mapEquiv f).snapshot t = (G.snapshot t).comap f.symm := by
  rfl

private theorem mapEquiv_symm_mapEquiv {V W : Type*} {T : ℕ} (f : V ≃ W)
    (G : TemporalGraph V T) : (G.mapEquiv f).mapEquiv f.symm = G := by
  apply TemporalGraph.ext
  funext t
  ext x y
  simp only [TemporalGraph.snapshot_mapEquiv, SimpleGraph.comap_adj, Equiv.symm_symm,
    Equiv.symm_apply_apply]

private theorem mem_edges_mapEquiv {V W : Type*} {T : ℕ} (f : V ≃ W)
    (G : TemporalGraph V T) (e : Sym2 W) (t : Fin T) :
    (e, t) ∈ (G.mapEquiv f).edges ↔ (Sym2.map f.symm e, t) ∈ G.edges := by
  obtain ⟨x, y⟩ := e
  change (s(x, y), t) ∈ (G.mapEquiv f).edges ↔ (s(f.symm x, f.symm y), t) ∈ G.edges
  simp only [mem_edges_iff, SimpleGraph.mem_edgeSet, TemporalGraph.snapshot_mapEquiv,
    SimpleGraph.comap_adj]

private theorem mapEquiv_alwaysConnected {V W : Type*} {T : ℕ} (f : V ≃ W)
    {G : TemporalGraph V T} (hG : G.AlwaysConnected) :
    (G.mapEquiv f).AlwaysConnected := by
  rw [alwaysConnected_iff]
  intro t
  have ht := hG.snapshot t
  have hne : Nonempty W := ht.nonempty.map f
  refine { preconnected := fun x y => ?_, nonempty := hne }
  obtain ⟨w⟩ := ht (f.symm x) (f.symm y)
  have hmap : ∀ {a b : V}, (G.snapshot t).Walk a b →
      ((G.mapEquiv f).snapshot t).Reachable (f a) (f b) := by
    intro a b walk
    induction walk with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hadj _ ih =>
      refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih
      rw [TemporalGraph.snapshot_mapEquiv, SimpleGraph.comap_adj,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hadj
  simpa only [Equiv.apply_symm_apply] using hmap w

private theorem mapEquiv_relabelStep {V W : Type*} {T : ℕ} (f : V ≃ W)
    {G₁ G₂ : TemporalGraph V T} {e : Sym2 V} {t t' : Fin T}
    (h : RelabelStep G₁ G₂ e t t') :
    RelabelStep (G₁.mapEquiv f) (G₂.mapEquiv f) (Sym2.map f e) t t' := by
  have hcancel : Sym2.map f.symm (Sym2.map f e) = e := by
    rw [Sym2.map_map]; simp
  have hsrc : (Sym2.map f e, t) ∈ (G₁.mapEquiv f).edges := by
    rw [mem_edges_mapEquiv, hcancel]; exact h.mem_src
  have hdst : (Sym2.map f e, t') ∉ (G₁.mapEquiv f).edges := by
    rw [mem_edges_mapEquiv, hcancel]; exact h.notMem_dst
  refine relabelStep_iff.mpr ⟨hsrc, hdst, ?_⟩
  have hr : RelabelStep (G₁.mapEquiv f) ((G₁.mapEquiv f).relabelEdge (Sym2.map f e) t t')
      (Sym2.map f e) t t' := relabelStep_iff.mpr ⟨hsrc, hdst, rfl⟩
  apply eq_iff_edges_eq.mpr
  ext ⟨e', s⟩
  rw [hr.edges_eq, mem_edges_mapEquiv, h.edges_eq]
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq,
    mem_edges_mapEquiv]
  have hinj : Sym2.map f.symm e' = e ↔ e' = Sym2.map f e := by
    constructor
    · intro heq; rw [← heq, Sym2.map_map]; simp
    · intro heq; rw [heq, hcancel]
  simp only [hinj]

private theorem mapEquiv_validStep {V W : Type*} {T : ℕ} (f : V ≃ W)
    {G₁ G₂ : TemporalGraph V T} (h : ValidStep G₁ G₂) :
    ValidStep (G₁.mapEquiv f) (G₂.mapEquiv f) := by
  obtain ⟨e, t, t', hr⟩ := h.exists_relabelStep
  exact ValidStep.of_relabelStep (mapEquiv_alwaysConnected f h.alwaysConnected_src)
    (mapEquiv_alwaysConnected f h.alwaysConnected_dst) (mapEquiv_relabelStep f hr)

private theorem validReconfSeq_tail_cons_gen {V : Type*} {T : ℕ}
    {G₁ G₂ A B : TemporalGraph V T} {rest : List (TemporalGraph V T)}
    (hseq : ValidReconfSeq G₁ G₂ (A :: B :: rest)) :
    A = G₁ ∧ ValidStep A B ∧ ValidReconfSeq B G₂ (B :: rest) := by
  have hA : A = G₁ := by
    have hh := hseq.head?_eq
    simp only [List.head?_cons, Option.some.injEq] at hh
    exact hh
  have hstep : ValidStep A B := by
    simpa only [Nat.zero_add, List.getElem_cons_zero, List.getElem_cons_succ] using
      hseq.step 0 (by simp)
  have htail : ValidReconfSeq B G₂ (B :: rest) := by
    have hrev := hseq.reverse
    have hlen_rev : (B :: rest).length - 1 < (A :: B :: rest).reverse.length := by simp
    have htake := hrev.take hlen_rev
    have htake_eq :
        (A :: B :: rest).reverse.take ((B :: rest).length - 1 + 1) = (B :: rest).reverse := by
      rw [List.reverse_cons, List.take_append_of_le_length (by simp)]
      simp
    have hidx_eq : (A :: B :: rest).reverse[(B :: rest).length - 1]'hlen_rev = B := by
      have hsub : (A :: B :: rest).length - 1 - ((B :: rest).length - 1) = 1 := by simp
      rw [List.getElem_reverse]
      simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [htake_eq, hidx_eq] at htake
    simpa only [List.reverse_reverse] using htake.reverse
  exact ⟨hA, hstep, htail⟩

private theorem mapEquiv_validReconfSeq {V W : Type*} {T : ℕ} (f : V ≃ W)
    {G₁ G₂ : TemporalGraph V T} {seq : List (TemporalGraph V T)}
    (hseq : ValidReconfSeq G₁ G₂ seq) :
    ValidReconfSeq (G₁.mapEquiv f) (G₂.mapEquiv f) (seq.map (TemporalGraph.mapEquiv f)) := by
  induction seq generalizing G₁ with
  | nil => exact (Nat.not_lt_zero _ hseq.length_pos).elim
  | cons A tail ih =>
    cases tail with
    | nil =>
      have heq : G₁ = G₂ := hseq.eq_of_seqLength_zero (seqLength_singleton A)
      have hA : A = G₁ := by
        have hh := hseq.head?_eq; simp only [List.head?_cons, Option.some.injEq] at hh; exact hh
      subst heq; subst hA
      exact validReconfSeq_singleton (mapEquiv_alwaysConnected f hseq.alwaysConnected_src)
    | cons B rest =>
      obtain ⟨rfl, hstep, htail⟩ := validReconfSeq_tail_cons_gen hseq
      simpa only [List.map_cons] using ValidReconfSeq.cons (mapEquiv_validStep f hstep) (ih htail)

private theorem exists_validReconfSeq_le_iff_mapEquiv {V W : Type*} {T : ℕ} (f : V ≃ W)
    (G₁ G₂ : TemporalGraph V T) (k : ℕ) :
    (∃ seq, ValidReconfSeq G₁ G₂ seq ∧ seqLength seq ≤ k) ↔
    (∃ seq, ValidReconfSeq (G₁.mapEquiv f) (G₂.mapEquiv f) seq ∧ seqLength seq ≤ k) := by
  constructor
  · rintro ⟨seq, hseq, hlen⟩
    refine ⟨seq.map (TemporalGraph.mapEquiv f), mapEquiv_validReconfSeq f hseq, ?_⟩
    simpa only [seqLength_eq, List.length_map] using hlen
  · rintro ⟨seq, hseq, hlen⟩
    have hback := mapEquiv_validReconfSeq f.symm hseq
    rw [mapEquiv_symm_mapEquiv, mapEquiv_symm_mapEquiv] at hback
    refine ⟨seq.map (TemporalGraph.mapEquiv f.symm), hback, ?_⟩
    simpa only [seqLength_eq, List.length_map] using hlen

/-! ### Executable Reduction Components -/

private theorem list_getD_eq {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) (d : α) :
    l.getD i d = l[i]'hi := by
  simp [List.getD, hi]

private theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp

/-- Executable consecutive pairs of a list of natural numbers via `List.range` and `List.getD`. -/
private def consecPairsExec (l : List ℕ) : List (ℕ × ℕ) :=
  (List.range (l.length - 1)).map fun i => (l.getD i 0, l.getD (i + 1) 0)

private theorem mem_consecPairsExec_iff {l : List ℕ} {a b : ℕ} :
    (a, b) ∈ consecPairsExec l ↔ (a, b) ∈ consecPairs l := by
  rw [consecPairsExec, List.mem_map, mem_consecPairs_iff]
  constructor
  · rintro ⟨i, hi, heq⟩
    rw [List.mem_range] at hi
    have hlt : i + 1 < l.length := by omega
    rw [list_getD_eq _ (by omega), list_getD_eq _ hlt] at heq
    rcases Prod.mk.inj heq with ⟨ha, hb⟩
    exact ⟨i, hlt, ha, hb⟩
  · rintro ⟨i, hi, ha, hb⟩
    refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
    rw [list_getD_eq _ (by omega), list_getD_eq _ hi, ha, hb]

/-- Canonical duplicate-free list of ordered edge indices `(i, j)` (`i < j < n`) for a
`Cslib.Complexity.Graph`, referencing `G.distinctVertices`. -/
private def canonEdgeIndices (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let vs := G.distinctVertices
  let n := vs.length
  (List.range n).flatMap fun i =>
    ((List.range n).filter fun j =>
      decide (i < j) && G.adjBool (vs.getD i 0) (vs.getD j 0)).map fun j => (i, j)

/-- Vertex-gadget edges (Item 1 of `main.tex:405-406`). -/
private def vertGadgetEdges (n : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (List.range n).flatMap fun v =>
    [((3 * v + 2, 3 * v), 0), ((3 * v + 2, 3 * v), 1),
     ((3 * v, 3 * v + 1), 1), ((3 * v + 1, 3 * v + 2), 1)]

/-- Common edge-gadget `*`-edges `{e₁, e₂}` (Item 2 of `main.tex:407-409`). -/
private def edgeGadgetCommonEdges (n m : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (List.range m).flatMap fun j =>
    [((3 * n + 7 * j + 1, 3 * n + 7 * j + 2), 0),
     ((3 * n + 7 * j + 1, 3 * n + 7 * j + 2), 1)]

/-- Edge-gadget edges specific to `𝒢₁` (`main.tex:408`). -/
private def edgeGadgetFlipEdges₁ (n m : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (List.range m).flatMap fun j =>
    [((3 * n + 7 * j, 3 * n + 7 * j + 1), 0),
     ((3 * n + 7 * j, 3 * n + 7 * j + 2), 1)]

/-- Edge-gadget edges specific to `𝒢₂` (`main.tex:409`). -/
private def edgeGadgetFlipEdges₂ (n m : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (List.range m).flatMap fun j =>
    [((3 * n + 7 * j, 3 * n + 7 * j + 1), 1),
     ((3 * n + 7 * j, 3 * n + 7 * j + 2), 0)]

/-- Vertex codes along the 1-transition path of vertex `v` (`main.tex:410`). -/
private def pathVertCodes (n : ℕ) (es : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  3 * v ::
    (((List.range es.length).flatMap fun j =>
        let e := es.getD j (0, 0)
        (if e.1 == v then [3 * n + 7 * j + 3, 3 * n + 7 * j + 4] else []) ++
        (if e.2 == v then [3 * n + 7 * j + 5, 3 * n + 7 * j + 6] else [])) ++
      [3 * v + 1])

/-- 1-transition edges (Item 3 of `main.tex:410`). -/
private def trans1Edges (n : ℕ) (es : List (ℕ × ℕ)) : List ((ℕ × ℕ) × ℕ) :=
  (List.range n).flatMap fun v =>
    (consecPairsExec (pathVertCodes n es v)).map fun p => (p, 0)

/-- 2-transition edges (Item 4 of `main.tex:412`). -/
private def trans2Edges (n m : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (List.range m).flatMap fun j =>
    [((3 * n + 7 * j, 3 * n + 7 * j + 3), 1),
     ((3 * n + 7 * j + 2, 3 * n + 7 * j + 4), 1),
     ((3 * n + 7 * j, 3 * n + 7 * j + 5), 1),
     ((3 * n + 7 * j + 2, 3 * n + 7 * j + 6), 1)]

/-- Spine vertex codes (`main.tex:414`). -/
private def spineVertCodes (n m : ℕ) : List ℕ :=
  (List.range n).map (fun v => 3 * v + 2) ++ (List.range m).map (fun j => 3 * n + 7 * j)

/-- `*`-spine edges (Item 5 of `main.tex:414`). -/
private def spineEdges (n m : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (consecPairsExec (spineVertCodes n m)).flatMap fun p => [(p, 0), (p, 1)]

/-- Assembled `LCRInstance` for a normalized graph on `n` vertices and ordered edge list `es`. -/
private def buildGadgetLCR (n : ℕ) (es : List (ℕ × ℕ)) : LCRInstance :=
  let m := es.length
  let common :=
    vertGadgetEdges n ++ edgeGadgetCommonEdges n m ++
      trans1Edges n es ++ trans2Edges n m ++ spineEdges n m
  { vertices := List.range (3 * n + 7 * m)
    lifetime := 2
    edges₁ := common ++ edgeGadgetFlipEdges₁ n m
    edges₂ := common ++ edgeGadgetFlipEdges₂ n m }

/-- Fixed always-connected `T = 2` NO-instance of `LCSR` (used when `k > |V|`). -/
private def gadgetNoInstance : LCSRInstance :=
  { lcr :=
      { vertices := [0, 1, 2]
        lifetime := 2
        edges₁ := [((0, 1), 0), ((1, 2), 0), ((0, 1), 1), ((1, 2), 1), ((0, 2), 1)]
        edges₂ := [((0, 1), 0), ((1, 2), 0), ((0, 2), 0), ((0, 1), 1), ((1, 2), 1)] }
    bound := 0 }

/-- Fixed always-connected `T = 2` YES-instance of `LCSR` (used when `|V| = 0` and `k = 0`). -/
private def gadgetYesEmptyInstance : LCSRInstance :=
  { lcr := { vertices := [0], lifetime := 2, edges₁ := [], edges₂ := [] }
    bound := 0 }

/-- **Section 4 polynomial-time Karp reduction (`main.tex:405-415`)** from
`Cslib.Complexity.VertexCover` to `LCSR` with lifetime `T = 2`. -/
def vertexCoverToLCSR (x : Cslib.Complexity.VertexCoverInstance) : LCSRInstance :=
  let n := x.graph.distinctVertices.length
  if decide (n < x.k) then
    gadgetNoInstance
  else if n == 0 then
    gadgetYesEmptyInstance
  else
    let es := canonEdgeIndices x.graph
    { lcr := buildGadgetLCR n es
      bound := 2 * x.k + 4 * es.length }

/-! ### Equivalence Between `buildGadgetLCR` and `NormalizedGraph.gadgetGraph₁/₂` -/

private def canonFinEdges (G : Cslib.Complexity.Graph) :
    List (Fin G.distinctVertices.length × Fin G.distinctVertices.length) :=
  (List.finRange G.distinctVertices.length).flatMap fun i =>
    ((List.finRange G.distinctVertices.length).filter fun j =>
      decide (i.val < j.val) &&
        G.adjBool (G.distinctVertices.getD i.val 0) (G.distinctVertices.getD j.val 0)).map
      fun j => (i, j)

private theorem map_canonFinEdges_eq (G : Cslib.Complexity.Graph) :
    (canonFinEdges G).map (fun e => (e.1.val, e.2.val)) = canonEdgeIndices G := by
  unfold canonFinEdges canonEdgeIndices
  dsimp only
  have hfr : (List.finRange G.distinctVertices.length).map Fin.val =
      List.range G.distinctVertices.length := map_val_finRange _
  rw [List.map_flatMap, ← hfr, List.flatMap_map]
  congr 1
  funext i
  rw [List.filter_map, List.map_map, List.map_map]
  rfl

private theorem nodup_canonFinEdges (G : Cslib.Complexity.Graph) :
    (canonFinEdges G).Nodup := by
  unfold canonFinEdges
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ((List.nodup_finRange _).filter _).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange _).imp ?_
  intro i₁ i₂ hne p h1 h2
  rw [List.mem_map] at h1 h2
  rcases h1 with ⟨_, _, rfl⟩
  rcases h2 with ⟨_, _, heq⟩
  exact hne (Prod.mk.inj heq).1.symm

private def toNormalizedGraph (G : Cslib.Complexity.Graph)
    (hn : 0 < G.distinctVertices.length) : NormalizedGraph where
  n := G.distinctVertices.length
  hn := hn
  edges := canonFinEdges G
  edges_lt := by
    intro e he
    simp only [canonFinEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at he
    rcases he with ⟨i, j, ⟨hij, _⟩, rfl⟩
    exact hij
  edges_nodup := nodup_canonFinEdges G

private def gadgetVertexSubtypeEquiv (n m : ℕ) :
    GadgetVertex n m ≃ {v : ℕ // v ∈ List.range (3 * n + 7 * m)} :=
  (gadgetVertexEquiv n m).trans
    { toFun := fun i => ⟨i.val, List.mem_range.mpr i.2⟩
      invFun := fun v => ⟨v.1, List.mem_range.mp v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem gadgetVertexSubtypeEquiv_val {n m : ℕ} (x : GadgetVertex n m) :
    (gadgetVertexSubtypeEquiv n m x).val = gadgetVertexCode x := by
  simp [gadgetVertexSubtypeEquiv]

private theorem pathVertCodes_eq_map (G : NormalizedGraph) (v : Fin G.n) :
    pathVertCodes G.n (G.edges.map fun e => (e.1.val, e.2.val)) v.val =
      (G.pathVerts v).map gadgetVertexCode := by
  rw [pathVertCodes, G.pathVerts_eq, List.map_cons, List.map_append, List.map_singleton,
    List.length_map]
  congr 1
  congr 1
  have hfr : (List.finRange G.edges.length).map Fin.val = List.range G.edges.length :=
    map_val_finRange _
  rw [← hfr, List.flatMap_map, List.map_flatMap]
  have hinc : (G.incList v).flatMap (fun p =>
      ([GadgetVertex.ep p.1 p.2, GadgetVertex.ep' p.1 p.2] :
        List (GadgetVertex G.n G.edges.length)).map gadgetVertexCode) =
      (List.finRange G.edges.length).flatMap fun j =>
        (if G.edges[j.val].1.val == v.val then
          [3 * G.n + 7 * j.val + 3, 3 * G.n + 7 * j.val + 4] else []) ++
        (if G.edges[j.val].2.val == v.val then
          [3 * G.n + 7 * j.val + 5, 3 * G.n + 7 * j.val + 6] else []) := by
    have hinc_eq : G.incList v =
        (List.finRange G.edges.length).flatMap fun j =>
          ([(j, false), (j, true)]).filter fun p => decide (G.endpoint p.1 p.2 = v) := by
      rw [G.incList_eq]
      have hsub : ∀ l : List (Fin G.edges.length),
          ((l.flatMap fun j => [(j, false), (j, true)]).filter fun p =>
              decide (G.endpoint p.1 p.2 = v)) =
            l.flatMap fun j =>
              ([(j, false), (j, true)]).filter fun p => decide (G.endpoint p.1 p.2 = v) := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih => simp only [List.flatMap_cons, List.filter_append, ih]
      exact hsub (List.finRange G.edges.length)
    rw [hinc_eq, List.flatMap_assoc]
    congr 1
    funext j
    simp only [List.filter_cons, List.filter_nil, G.endpoint_false, G.endpoint_true,
      Fin.ext_iff]
    have hepf : gadgetVertexCode (.ep j false) = 3 * G.n + 7 * j.val + 3 := rfl
    have hepf' : gadgetVertexCode (.ep' j false) = 3 * G.n + 7 * j.val + 4 := rfl
    have hept : gadgetVertexCode (.ep j true) = 3 * G.n + 7 * j.val + 5 := rfl
    have hept' : gadgetVertexCode (.ep' j true) = 3 * G.n + 7 * j.val + 6 := rfl
    by_cases h1 : G.edges[j.val].1.val = v.val <;>
      by_cases h2 : G.edges[j.val].2.val = v.val <;>
      simp [h1, h2, hepf, hepf', hept, hept']
  rw [hinc]
  congr 1
  funext j
  have hget : (G.edges.map fun e => (e.1.val, e.2.val)).getD j.val (0, 0) =
      (G.edges[j.val].1.val, G.edges[j.val].2.val) := by
    rw [list_getD_eq _ (by simp [j.2]), List.getElem_map]
  simp only [hget]

private theorem spineVertCodes_eq_map (G : NormalizedGraph) :
    spineVertCodes G.n G.edges.length = G.spineVerts.map gadgetVertexCode := by
  rw [spineVertCodes, G.spineVerts_eq, List.map_append, List.map_map, List.map_map]
  have h1 : (List.finRange G.n).map Fin.val = List.range G.n := map_val_finRange _
  have h2 : (List.finRange G.edges.length).map Fin.val = List.range G.edges.length :=
    map_val_finRange _
  rw [← h1, ← h2, List.map_map, List.map_map]
  rfl

private theorem consecPairs_map_iff {α β : Type*} (f : α → β) (hf : Function.Injective f)
    {l : List α} {x y : α} :
    (f x, f y) ∈ consecPairs (l.map f) ↔ (x, y) ∈ consecPairs l := by
  rw [mem_consecPairs_iff, mem_consecPairs_iff]
  simp only [List.length_map]
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    rw [List.getElem_map] at h1 h2
    exact ⟨i, hi, hf h1, hf h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨i, hi, by rw [List.getElem_map, h1], by rw [List.getElem_map, h2]⟩

private theorem mem_buildGadgetLCR_edges_iff (G : NormalizedGraph)
    (gx gy : GadgetVertex G.n G.edges.length) (t : Fin 2) :
    let esNat := G.edges.map fun e => (e.1.val, e.2.val)
    let inst := buildGadgetLCR G.n esNat
    (G.gadgetEdgePred ∅ s(gx, gy) t ↔
      ((gadgetVertexCode gx, gadgetVertexCode gy), t.val) ∈ inst.edges₁ ∨
      ((gadgetVertexCode gy, gadgetVertexCode gx), t.val) ∈ inst.edges₁) ∧
    (G.gadgetEdgePred Finset.univ s(gx, gy) t ↔
      ((gadgetVertexCode gx, gadgetVertexCode gy), t.val) ∈ inst.edges₂ ∨
      ((gadgetVertexCode gy, gadgetVertexCode gx), t.val) ∈ inst.edges₂) := by
  intro esNat inst
  have hinj := gadgetVertexCode_injective (n := G.n) (m := G.edges.length)
  have hm : esNat.length = G.edges.length := List.length_map _
  have hpair_eq : ∀ (a b c d : GadgetVertex G.n G.edges.length),
      ((gadgetVertexCode a, gadgetVertexCode b) = (gadgetVertexCode c, gadgetVertexCode d) ∨
       (gadgetVertexCode b, gadgetVertexCode a) = (gadgetVertexCode c, gadgetVertexCode d)) ↔
      s(a, b) = s(c, d) := by
    intro a b c d
    rw [Sym2.eq_iff]
    simp only [Prod.mk.injEq, hinj.eq_iff]
    tauto
  have hcode_pair : ∀ (a b : GadgetVertex G.n G.edges.length) (x y : ℕ),
      (gadgetVertexCode a = x ∧ gadgetVertexCode b = y) ∨
      (gadgetVertexCode b = x ∧ gadgetVertexCode a = y) →
      ∀ (c d : GadgetVertex G.n G.edges.length),
        gadgetVertexCode c = x → gadgetVertexCode d = y → s(a, b) = s(c, d) := by
    intro a b x y hor c d hc hd
    rw [← hc, ← hd] at hor
    exact (hpair_eq a b c d).mp (by rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
  -- Helper equivalences for each edge list
  have hvert : (((gadgetVertexCode gx, gadgetVertexCode gy), t.val) ∈ vertGadgetEdges G.n ∨
      ((gadgetVertexCode gy, gadgetVertexCode gx), t.val) ∈ vertGadgetEdges G.n) ↔
      (∃ v : Fin G.n, s(gx, gy) = s(.v3 v, .v1 v)) ∨
      (t = 1 ∧ ∃ v : Fin G.n, G.IsActEdge v s(gx, gy)) := by
    simp only [vertGadgetEdges, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (⟨v, hv, h⟩ | ⟨v, hv, h⟩)
      · let vf : Fin G.n := ⟨v, hv⟩
        rcases h with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, ht⟩ | ⟨⟨h1, h2⟩, ht⟩
        · exact Or.inl ⟨vf, hcode_pair gx gy _ _ (Or.inl ⟨h1, h2⟩) (.v3 vf) (.v1 vf) rfl rfl⟩
        · exact Or.inl ⟨vf, hcode_pair gx gy _ _ (Or.inl ⟨h1, h2⟩) (.v3 vf) (.v1 vf) rfl rfl⟩
        · exact Or.inr ⟨Fin.ext ht, vf, (G.isActEdge_iff _ _).mpr
            (Or.inl (hcode_pair gx gy _ _ (Or.inl ⟨h1, h2⟩) (.v1 vf) (.v2 vf) rfl rfl))⟩
        · exact Or.inr ⟨Fin.ext ht, vf, (G.isActEdge_iff _ _).mpr
            (Or.inr (hcode_pair gx gy _ _ (Or.inl ⟨h1, h2⟩) (.v2 vf) (.v3 vf) rfl rfl))⟩
      · let vf : Fin G.n := ⟨v, hv⟩
        rcases h with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, ht⟩ | ⟨⟨h1, h2⟩, ht⟩
        · exact Or.inl ⟨vf, hcode_pair gx gy _ _ (Or.inr ⟨h1, h2⟩) (.v3 vf) (.v1 vf) rfl rfl⟩
        · exact Or.inl ⟨vf, hcode_pair gx gy _ _ (Or.inr ⟨h1, h2⟩) (.v3 vf) (.v1 vf) rfl rfl⟩
        · exact Or.inr ⟨Fin.ext ht, vf, (G.isActEdge_iff _ _).mpr
            (Or.inl (hcode_pair gx gy _ _ (Or.inr ⟨h1, h2⟩) (.v1 vf) (.v2 vf) rfl rfl))⟩
        · exact Or.inr ⟨Fin.ext ht, vf, (G.isActEdge_iff _ _).mpr
            (Or.inr (hcode_pair gx gy _ _ (Or.inr ⟨h1, h2⟩) (.v2 vf) (.v3 vf) rfl rfl))⟩
    · rintro (⟨v, heq⟩ | ⟨rfl, v, hact⟩)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine Or.inl ⟨v.val, v.2, ?_⟩
          fin_cases t
          · exact Or.inl ⟨⟨rfl, rfl⟩, rfl⟩
          · exact Or.inr (Or.inl ⟨⟨rfl, rfl⟩, rfl⟩)
        · refine Or.inr ⟨v.val, v.2, ?_⟩
          fin_cases t
          · exact Or.inl ⟨⟨rfl, rfl⟩, rfl⟩
          · exact Or.inr (Or.inl ⟨⟨rfl, rfl⟩, rfl⟩)
      · rw [G.isActEdge_iff] at hact
        rcases hact with heq | heq <;> rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨v.val, v.2, Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl⟩, rfl⟩))⟩
        · exact Or.inr ⟨v.val, v.2, Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl⟩, rfl⟩))⟩
        · exact Or.inl ⟨v.val, v.2, Or.inr (Or.inr (Or.inr ⟨⟨rfl, rfl⟩, rfl⟩))⟩
        · exact Or.inr ⟨v.val, v.2, Or.inr (Or.inr (Or.inr ⟨⟨rfl, rfl⟩, rfl⟩))⟩
  have hedgeC : (((gadgetVertexCode gx, gadgetVertexCode gy), t.val) ∈
        edgeGadgetCommonEdges G.n G.edges.length ∨
      ((gadgetVertexCode gy, gadgetVertexCode gx), t.val) ∈
        edgeGadgetCommonEdges G.n G.edges.length) ↔
      ∃ j : Fin G.edges.length, s(gx, gy) = s(.e1 j, .e2 j) := by
    simp only [edgeGadgetCommonEdges, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (⟨j, hj, ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩⟩ | ⟨j, hj, ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩⟩)
      · exact ⟨⟨j, hj⟩, hcode_pair gx gy _ _ (Or.inl ⟨h1, h2⟩) (.e1 ⟨j, hj⟩) (.e2 ⟨j, hj⟩) rfl rfl⟩
      · exact ⟨⟨j, hj⟩, hcode_pair gx gy _ _ (Or.inl ⟨h1, h2⟩) (.e1 ⟨j, hj⟩) (.e2 ⟨j, hj⟩) rfl rfl⟩
      · exact ⟨⟨j, hj⟩, hcode_pair gx gy _ _ (Or.inr ⟨h1, h2⟩) (.e1 ⟨j, hj⟩) (.e2 ⟨j, hj⟩) rfl rfl⟩
      · exact ⟨⟨j, hj⟩, hcode_pair gx gy _ _ (Or.inr ⟨h1, h2⟩) (.e1 ⟨j, hj⟩) (.e2 ⟨j, hj⟩) rfl rfl⟩
    · rintro ⟨j, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine Or.inl ⟨j.val, j.2, ?_⟩
        fin_cases t
        · exact Or.inl ⟨⟨rfl, rfl⟩, rfl⟩
        · exact Or.inr ⟨⟨rfl, rfl⟩, rfl⟩
      · refine Or.inr ⟨j.val, j.2, ?_⟩
        fin_cases t
        · exact Or.inl ⟨⟨rfl, rfl⟩, rfl⟩
        · exact Or.inr ⟨⟨rfl, rfl⟩, rfl⟩
  have htrans1 : (((gadgetVertexCode gx, gadgetVertexCode gy), t.val) ∈ trans1Edges G.n esNat ∨
      ((gadgetVertexCode gy, gadgetVertexCode gx), t.val) ∈ trans1Edges G.n esNat) ↔
      t = 0 ∧ ∃ v : Fin G.n, G.IsTrans1Edge v s(gx, gy) := by
    simp only [trans1Edges, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro (⟨v, hv, p, hp, hpeq, ht⟩ | ⟨v, hv, p, hp, hpeq, ht⟩)
      · subst hpeq
        rw [mem_consecPairsExec_iff, pathVertCodes_eq_map G ⟨v, hv⟩,
          consecPairs_map_iff _ hinj] at hp
        exact ⟨Fin.ext ht.symm, ⟨v, hv⟩, (G.isTrans1Edge_iff _ _).mpr ⟨(gx, gy), hp, rfl⟩⟩
      · subst hpeq
        rw [mem_consecPairsExec_iff, pathVertCodes_eq_map G ⟨v, hv⟩,
          consecPairs_map_iff _ hinj] at hp
        exact ⟨Fin.ext ht.symm, ⟨v, hv⟩, (G.isTrans1Edge_iff _ _).mpr ⟨(gy, gx), hp, Sym2.eq_swap⟩⟩
    · rintro ⟨rfl, v, ht1⟩
      rw [G.isTrans1Edge_iff] at ht1
      rcases ht1 with ⟨⟨a, b⟩, hp, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine Or.inl ⟨v.val, v.2, (gadgetVertexCode gx, gadgetVertexCode gy), ?_, rfl, rfl⟩
        rw [mem_consecPairsExec_iff, pathVertCodes_eq_map G v, consecPairs_map_iff _ hinj]
        exact hp
      · refine Or.inr ⟨v.val, v.2, (gadgetVertexCode gy, gadgetVertexCode gx), ?_, rfl, rfl⟩
        rw [mem_consecPairsExec_iff, pathVertCodes_eq_map G v, consecPairs_map_iff _ hinj]
        exact hp
  have htrans2 : (((gadgetVertexCode gx, gadgetVertexCode gy), t.val) ∈
        trans2Edges G.n G.edges.length ∨
      ((gadgetVertexCode gy, gadgetVertexCode gx), t.val) ∈
        trans2Edges G.n G.edges.length) ↔
      t = 1 ∧ ∃ v : Fin G.n, G.IsTrans2Edge v s(gx, gy) := by
    simp only [trans2Edges, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · let jf : Fin G.edges.length := ⟨j, hj⟩
        rcases h with ⟨⟨h1, h2⟩, ht⟩ | ⟨⟨h1, h2⟩, ht⟩ | ⟨⟨h1, h2⟩, ht⟩ | ⟨⟨h1, h2⟩, ht⟩
        · exact ⟨Fin.ext ht, G.endpoint jf false, (G.isTrans2Edge_iff _ _).mpr
            ⟨jf, false, rfl, Or.inl (hcode_pair gx gy _ _ (Or.inl ⟨h1, h2⟩) (.e0 jf) (.ep jf false)
              rfl rfl)⟩⟩
        · exact ⟨Fin.ext ht, G.endpoint jf false, (G.isTrans2Edge_iff _ _).mpr
            ⟨jf, false, rfl, Or.inr (hcode_pair gx gy _ _ (Or.inl ⟨h1, h2⟩) (.e2 jf) (.ep' jf false)
              rfl rfl)⟩⟩
        · exact ⟨Fin.ext ht, G.endpoint jf true, (G.isTrans2Edge_iff _ _).mpr
            ⟨jf, true, rfl, Or.inl (hcode_pair gx gy _ _ (Or.inl ⟨h1, h2⟩) (.e0 jf) (.ep jf true)
              rfl rfl)⟩⟩
        · exact ⟨Fin.ext ht, G.endpoint jf true, (G.isTrans2Edge_iff _ _).mpr
            ⟨jf, true, rfl, Or.inr (hcode_pair gx gy _ _ (Or.inl ⟨h1, h2⟩) (.e2 jf) (.ep' jf true)
              rfl rfl)⟩⟩
      · let jf : Fin G.edges.length := ⟨j, hj⟩
        rcases h with ⟨⟨h1, h2⟩, ht⟩ | ⟨⟨h1, h2⟩, ht⟩ | ⟨⟨h1, h2⟩, ht⟩ | ⟨⟨h1, h2⟩, ht⟩
        · exact ⟨Fin.ext ht, G.endpoint jf false, (G.isTrans2Edge_iff _ _).mpr
            ⟨jf, false, rfl, Or.inl (hcode_pair gx gy _ _ (Or.inr ⟨h1, h2⟩) (.e0 jf) (.ep jf false)
              rfl rfl)⟩⟩
        · exact ⟨Fin.ext ht, G.endpoint jf false, (G.isTrans2Edge_iff _ _).mpr
            ⟨jf, false, rfl, Or.inr (hcode_pair gx gy _ _ (Or.inr ⟨h1, h2⟩) (.e2 jf) (.ep' jf false)
              rfl rfl)⟩⟩
        · exact ⟨Fin.ext ht, G.endpoint jf true, (G.isTrans2Edge_iff _ _).mpr
            ⟨jf, true, rfl, Or.inl (hcode_pair gx gy _ _ (Or.inr ⟨h1, h2⟩) (.e0 jf) (.ep jf true)
              rfl rfl)⟩⟩
        · exact ⟨Fin.ext ht, G.endpoint jf true, (G.isTrans2Edge_iff _ _).mpr
            ⟨jf, true, rfl, Or.inr (hcode_pair gx gy _ _ (Or.inr ⟨h1, h2⟩) (.e2 jf) (.ep' jf true)
              rfl rfl)⟩⟩
    · rintro ⟨rfl, v, ht2⟩
      rw [G.isTrans2Edge_iff] at ht2
      rcases ht2 with ⟨j, b, _, heq | heq⟩ <;> cases b <;>
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨j.val, j.2, Or.inl ⟨⟨rfl, rfl⟩, rfl⟩⟩
      · exact Or.inr ⟨j.val, j.2, Or.inl ⟨⟨rfl, rfl⟩, rfl⟩⟩
      · exact Or.inl ⟨j.val, j.2, Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl⟩, rfl⟩))⟩
      · exact Or.inr ⟨j.val, j.2, Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl⟩, rfl⟩))⟩
      · exact Or.inl ⟨j.val, j.2, Or.inr (Or.inl ⟨⟨rfl, rfl⟩, rfl⟩)⟩
      · exact Or.inr ⟨j.val, j.2, Or.inr (Or.inl ⟨⟨rfl, rfl⟩, rfl⟩)⟩
      · exact Or.inl ⟨j.val, j.2, Or.inr (Or.inr (Or.inr ⟨⟨rfl, rfl⟩, rfl⟩))⟩
      · exact Or.inr ⟨j.val, j.2, Or.inr (Or.inr (Or.inr ⟨⟨rfl, rfl⟩, rfl⟩))⟩
  have hspine : (((gadgetVertexCode gx, gadgetVertexCode gy), t.val) ∈
        spineEdges G.n G.edges.length ∨
      ((gadgetVertexCode gy, gadgetVertexCode gx), t.val) ∈
        spineEdges G.n G.edges.length) ↔
      G.IsSpineEdge s(gx, gy) := by
    simp only [spineEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq]
    constructor
    · rintro (⟨p, hp, ⟨hpeq, _⟩ | ⟨hpeq, _⟩⟩ | ⟨p, hp, ⟨hpeq, _⟩ | ⟨hpeq, _⟩⟩)
      · subst hpeq
        rw [mem_consecPairsExec_iff, spineVertCodes_eq_map G, consecPairs_map_iff _ hinj] at hp
        exact (G.isSpineEdge_iff _).mpr ⟨(gx, gy), hp, rfl⟩
      · subst hpeq
        rw [mem_consecPairsExec_iff, spineVertCodes_eq_map G, consecPairs_map_iff _ hinj] at hp
        exact (G.isSpineEdge_iff _).mpr ⟨(gx, gy), hp, rfl⟩
      · subst hpeq
        rw [mem_consecPairsExec_iff, spineVertCodes_eq_map G, consecPairs_map_iff _ hinj] at hp
        exact (G.isSpineEdge_iff _).mpr ⟨(gy, gx), hp, Sym2.eq_swap⟩
      · subst hpeq
        rw [mem_consecPairsExec_iff, spineVertCodes_eq_map G, consecPairs_map_iff _ hinj] at hp
        exact (G.isSpineEdge_iff _).mpr ⟨(gy, gx), hp, Sym2.eq_swap⟩
    · intro hsp
      rw [G.isSpineEdge_iff] at hsp
      rcases hsp with ⟨⟨a, b⟩, hp, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine Or.inl ⟨(gadgetVertexCode gx, gadgetVertexCode gy), ?_, ?_⟩
        · rw [mem_consecPairsExec_iff, spineVertCodes_eq_map G, consecPairs_map_iff _ hinj]
          exact hp
        · fin_cases t
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
      · refine Or.inr ⟨(gadgetVertexCode gy, gadgetVertexCode gx), ?_, ?_⟩
        · rw [mem_consecPairsExec_iff, spineVertCodes_eq_map G, consecPairs_map_iff _ hinj]
          exact hp
        · fin_cases t
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
  have hflip1 : (((gadgetVertexCode gx, gadgetVertexCode gy), t.val) ∈
        edgeGadgetFlipEdges₁ G.n G.edges.length ∨
      ((gadgetVertexCode gy, gadgetVertexCode gx), t.val) ∈
        edgeGadgetFlipEdges₁ G.n G.edges.length) ↔
      (∃ j : Fin G.edges.length, s(gx, gy) = s(.e0 j, .e1 j) ∧ (t = 0 ↔ j ∉ (∅ : Finset _))) ∨
      (∃ j : Fin G.edges.length, s(gx, gy) = s(.e0 j, .e2 j) ∧ (t = 1 ↔ j ∉ (∅ : Finset _))) := by
    simp only [edgeGadgetFlipEdges₁, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq, Finset.notMem_empty, not_false_eq_true, iff_true]
    constructor
    · rintro (⟨j, hj, ⟨⟨h1, h2⟩, ht⟩ | ⟨⟨h1, h2⟩, ht⟩⟩ | ⟨j, hj, ⟨⟨h1, h2⟩, ht⟩ | ⟨⟨h1, h2⟩, ht⟩⟩)
      · exact Or.inl ⟨⟨j, hj⟩, hcode_pair gx gy _ _ (Or.inl ⟨h1, h2⟩) (.e0 ⟨j, hj⟩) (.e1 ⟨j, hj⟩)
          rfl rfl, Fin.ext ht⟩
      · exact Or.inr ⟨⟨j, hj⟩, hcode_pair gx gy _ _ (Or.inl ⟨h1, h2⟩) (.e0 ⟨j, hj⟩) (.e2 ⟨j, hj⟩)
          rfl rfl, Fin.ext ht⟩
      · exact Or.inl ⟨⟨j, hj⟩, hcode_pair gx gy _ _ (Or.inr ⟨h1, h2⟩) (.e0 ⟨j, hj⟩) (.e1 ⟨j, hj⟩)
          rfl rfl, Fin.ext ht⟩
      · exact Or.inr ⟨⟨j, hj⟩, hcode_pair gx gy _ _ (Or.inr ⟨h1, h2⟩) (.e0 ⟨j, hj⟩) (.e2 ⟨j, hj⟩)
          rfl rfl, Fin.ext ht⟩
    · rintro (⟨j, heq, ht⟩ | ⟨j, heq, ht⟩)
      · subst ht
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨j.val, j.2, Or.inl ⟨⟨rfl, rfl⟩, rfl⟩⟩
        · exact Or.inr ⟨j.val, j.2, Or.inl ⟨⟨rfl, rfl⟩, rfl⟩⟩
      · subst ht
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨j.val, j.2, Or.inr ⟨⟨rfl, rfl⟩, rfl⟩⟩
        · exact Or.inr ⟨j.val, j.2, Or.inr ⟨⟨rfl, rfl⟩, rfl⟩⟩
  have hflip2 : (((gadgetVertexCode gx, gadgetVertexCode gy), t.val) ∈
        edgeGadgetFlipEdges₂ G.n G.edges.length ∨
      ((gadgetVertexCode gy, gadgetVertexCode gx), t.val) ∈
        edgeGadgetFlipEdges₂ G.n G.edges.length) ↔
      (∃ j : Fin G.edges.length,
        s(gx, gy) = s(.e0 j, .e1 j) ∧ (t = 0 ↔ j ∉ (Finset.univ : Finset _))) ∨
      (∃ j : Fin G.edges.length,
        s(gx, gy) = s(.e0 j, .e2 j) ∧ (t = 1 ↔ j ∉ (Finset.univ : Finset _))) := by
    simp only [edgeGadgetFlipEdges₂, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq, Finset.mem_univ, not_true_eq_false, iff_false]
    constructor
    · rintro (⟨j, hj, ⟨⟨h1, h2⟩, ht⟩ | ⟨⟨h1, h2⟩, ht⟩⟩ | ⟨j, hj, ⟨⟨h1, h2⟩, ht⟩ | ⟨⟨h1, h2⟩, ht⟩⟩)
      · exact Or.inl ⟨⟨j, hj⟩, hcode_pair gx gy _ _ (Or.inl ⟨h1, h2⟩) (.e0 ⟨j, hj⟩) (.e1 ⟨j, hj⟩)
          rfl rfl, fun h0 => by rw [h0] at ht; simp at ht⟩
      · exact Or.inr ⟨⟨j, hj⟩, hcode_pair gx gy _ _ (Or.inl ⟨h1, h2⟩) (.e0 ⟨j, hj⟩) (.e2 ⟨j, hj⟩)
          rfl rfl, fun h1' => by rw [h1'] at ht; simp at ht⟩
      · exact Or.inl ⟨⟨j, hj⟩, hcode_pair gx gy _ _ (Or.inr ⟨h1, h2⟩) (.e0 ⟨j, hj⟩) (.e1 ⟨j, hj⟩)
          rfl rfl, fun h0 => by rw [h0] at ht; simp at ht⟩
      · exact Or.inr ⟨⟨j, hj⟩, hcode_pair gx gy _ _ (Or.inr ⟨h1, h2⟩) (.e0 ⟨j, hj⟩) (.e2 ⟨j, hj⟩)
          rfl rfl, fun h1' => by rw [h1'] at ht; simp at ht⟩
    · rintro (⟨j, heq, ht⟩ | ⟨j, heq, ht⟩)
      · have ht1 : t = 1 := by
          fin_cases t
          · exact (ht rfl).elim
          · rfl
        subst ht1
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨j.val, j.2, Or.inl ⟨⟨rfl, rfl⟩, rfl⟩⟩
        · exact Or.inr ⟨j.val, j.2, Or.inl ⟨⟨rfl, rfl⟩, rfl⟩⟩
      · have ht0 : t = 0 := by
          fin_cases t
          · rfl
          · exact (ht rfl).elim
        subst ht0
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨j.val, j.2, Or.inr ⟨⟨rfl, rfl⟩, rfl⟩⟩
        · exact Or.inr ⟨j.val, j.2, Or.inr ⟨⟨rfl, rfl⟩, rfl⟩⟩
  constructor
  · rw [G.gadgetEdgePred_iff]
    simp only [inst, buildGadgetLCR, hm, List.mem_append]
    constructor
    · rintro (h | h | h | h | h | h | h | h)
      · rcases hvert.mpr (Or.inl h) with h' | h'
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h')))))
        · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h')))))
      · rcases hvert.mpr (Or.inr h) with h' | h'
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h')))))
        · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h')))))
      · rcases hedgeC.mpr h with h' | h'
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h')))))
        · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h')))))
      · rcases hflip1.mpr (Or.inl h) with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr (Or.inr h')
      · rcases hflip1.mpr (Or.inr h) with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr (Or.inr h')
      · rcases htrans1.mpr h with h' | h'
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h'))))
        · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h'))))
      · rcases htrans2.mpr h with h' | h'
        · exact Or.inl (Or.inl (Or.inl (Or.inr h')))
        · exact Or.inr (Or.inl (Or.inl (Or.inr h')))
      · rcases hspine.mpr h with h' | h'
        · exact Or.inl (Or.inl (Or.inr h'))
        · exact Or.inr (Or.inl (Or.inr h'))
    · rintro ((((((h | h) | h) | h) | h) | h) | (((((h | h) | h) | h) | h) | h))
      · exact (hvert.mp (Or.inl h)).elim Or.inl (fun h' => Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inl (hedgeC.mp (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (htrans1.mp (Or.inl h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (htrans2.mp (Or.inl h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hspine.mp (Or.inl h))))))))
      · rcases hflip1.mp (Or.inl h) with h' | h'
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
      · exact (hvert.mp (Or.inr h)).elim Or.inl (fun h' => Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inl (hedgeC.mp (Or.inr h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (htrans1.mp (Or.inr h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (htrans2.mp (Or.inr h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hspine.mp (Or.inr h))))))))
      · rcases hflip1.mp (Or.inr h) with h' | h'
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
  · rw [G.gadgetEdgePred_iff]
    simp only [inst, buildGadgetLCR, hm, List.mem_append]
    constructor
    · rintro (h | h | h | h | h | h | h | h)
      · rcases hvert.mpr (Or.inl h) with h' | h'
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h')))))
        · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h')))))
      · rcases hvert.mpr (Or.inr h) with h' | h'
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h')))))
        · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h')))))
      · rcases hedgeC.mpr h with h' | h'
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h')))))
        · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h')))))
      · rcases hflip2.mpr (Or.inl h) with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr (Or.inr h')
      · rcases hflip2.mpr (Or.inr h) with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr (Or.inr h')
      · rcases htrans1.mpr h with h' | h'
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h'))))
        · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h'))))
      · rcases htrans2.mpr h with h' | h'
        · exact Or.inl (Or.inl (Or.inl (Or.inr h')))
        · exact Or.inr (Or.inl (Or.inl (Or.inr h')))
      · rcases hspine.mpr h with h' | h'
        · exact Or.inl (Or.inl (Or.inr h'))
        · exact Or.inr (Or.inl (Or.inr h'))
    · rintro ((((((h | h) | h) | h) | h) | h) | (((((h | h) | h) | h) | h) | h))
      · exact (hvert.mp (Or.inl h)).elim Or.inl (fun h' => Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inl (hedgeC.mp (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (htrans1.mp (Or.inl h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (htrans2.mp (Or.inl h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hspine.mp (Or.inl h))))))))
      · rcases hflip2.mp (Or.inl h) with h' | h'
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
      · exact (hvert.mp (Or.inr h)).elim Or.inl (fun h' => Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inl (hedgeC.mp (Or.inr h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (htrans1.mp (Or.inr h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (htrans2.mp (Or.inr h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hspine.mp (Or.inr h))))))))
      · rcases hflip2.mp (Or.inr h) with h' | h'
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))

private theorem buildGadgetLCR_toTemporalGraph_eq (G : NormalizedGraph)
    (esNat : List (ℕ × ℕ)) (hes : (G.edges.map fun e => (e.1.val, e.2.val)) = esNat) :
    let inst := buildGadgetLCR G.n esNat
    let e : GadgetVertex G.n G.edges.length ≃ {v // v ∈ inst.vertices} :=
      (gadgetVertexSubtypeEquiv G.n G.edges.length).trans
        (Equiv.subtypeEquivRight fun _ => by simp [inst, buildGadgetLCR, ← hes])
    G.gadgetGraph₁.mapEquiv e = inst.toTemporalGraph₁ ∧
    G.gadgetGraph₂.mapEquiv e = inst.toTemporalGraph₂ := by
  subst hes
  intro inst e
  have he_val : ∀ x : {v // v ∈ inst.vertices},
      gadgetVertexCode (e.symm x) = x.1 := by
    intro x
    have h1 := gadgetVertexSubtypeEquiv_val (e.symm x)
    have h2 : (e (e.symm x)).1 = x.1 := congrArg Subtype.val (e.apply_symm_apply x)
    simpa [e] using h1.symm.trans h2
  have h1 : G.gadgetGraph₁.mapEquiv e = inst.toTemporalGraph₁ := by
    apply TemporalGraph.ext; funext t; ext x y
    have hsnap : inst.toTemporalGraph₁.snapshot t =
        snapshotFromList inst.vertices inst.edges₁ t.val :=
      LCRInstance.snapshot_toTemporalGraph₁ inst t
    rw [TemporalGraph.snapshot_mapEquiv, SimpleGraph.comap_adj, G.adj_gadgetGraph₁,
      hsnap, snapshotFromList_adj]
    have hm := (mem_buildGadgetLCR_edges_iff G (e.symm x) (e.symm y) t).1
    rw [he_val x, he_val y] at hm
    constructor
    · intro hpred
      have hne : e.symm x ≠ e.symm y := (G.gadgetGraph₁.snapshot t).ne_of_adj
        (G.adj_gadgetGraph₁.mpr hpred)
      refine ⟨fun hxy => hne (congrArg e.symm (Subtype.ext hxy)), hm.mp hpred⟩
    · exact fun h => hm.mpr h.2
  have h2 : G.gadgetGraph₂.mapEquiv e = inst.toTemporalGraph₂ := by
    apply TemporalGraph.ext; funext t; ext x y
    have hsnap : inst.toTemporalGraph₂.snapshot t =
        snapshotFromList inst.vertices inst.edges₂ t.val :=
      LCRInstance.snapshot_toTemporalGraph₂ inst t
    rw [TemporalGraph.snapshot_mapEquiv, SimpleGraph.comap_adj, G.adj_gadgetGraph₂,
      hsnap, snapshotFromList_adj]
    have hm := (mem_buildGadgetLCR_edges_iff G (e.symm x) (e.symm y) t).2
    rw [he_val x, he_val y] at hm
    constructor
    · intro hpred
      have hne : e.symm x ≠ e.symm y := (G.gadgetGraph₂.snapshot t).ne_of_adj
        (G.adj_gadgetGraph₂.mpr hpred)
      refine ⟨fun hxy => hne (congrArg e.symm (Subtype.ext hxy)), hm.mp hpred⟩
    · exact fun h => hm.mpr h.2
  exact ⟨h1, h2⟩

/-! ### Standing Properties & Correctness of `vertexCoverToLCSR` -/

/-- Every instance produced by `vertexCoverToLCSR` has lifetime `T = 2`. -/
theorem vertexCoverToLCSR_lifetime (x : Cslib.Complexity.VertexCoverInstance) :
    (vertexCoverToLCSR x).lcr.lifetime = 2 := by
  unfold vertexCoverToLCSR
  dsimp only
  split_ifs <;> rfl

private theorem gadgetNoInstance_alwaysConnected :
    gadgetNoInstance.lcr.toTemporalGraph₁.AlwaysConnected ∧
    gadgetNoInstance.lcr.toTemporalGraph₂.AlwaysConnected := by
  have hconn : ∀ es : List ((ℕ × ℕ) × ℕ),
      (((0, 1), 0) ∈ es ∧ ((1, 2), 0) ∈ es ∧ ((0, 1), 1) ∈ es ∧ ((1, 2), 1) ∈ es) →
      ∀ t : Fin 2, (snapshotFromList [0, 1, 2] es t.val).Connected := by
    intro es ⟨h01_0, h12_0, h01_1, h12_1⟩ t
    have h01 : (snapshotFromList [0, 1, 2] es t.val).Adj ⟨0, by simp⟩ ⟨1, by simp⟩ := by
      rw [snapshotFromList_adj]; fin_cases t <;> simp [h01_0, h01_1]
    have h12 : (snapshotFromList [0, 1, 2] es t.val).Adj ⟨1, by simp⟩ ⟨2, by simp⟩ := by
      rw [snapshotFromList_adj]; fin_cases t <;> simp [h12_0, h12_1]
    have hr : ∀ a : {v // v ∈ ([0, 1, 2] : List ℕ)},
        (snapshotFromList [0, 1, 2] es t.val).Reachable ⟨0, by simp⟩ a := by
      rintro ⟨v, hv⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
    exact { preconnected := fun a b => (hr a).symm.trans (hr b), nonempty := ⟨⟨0, by simp⟩⟩ }
  refine ⟨?_, ?_⟩
  · rw [alwaysConnected_iff]
    intro t
    rw [LCRInstance.snapshot_toTemporalGraph₁]
    exact hconn gadgetNoInstance.lcr.edges₁ (by simp [gadgetNoInstance]) t
  · rw [alwaysConnected_iff]
    intro t
    rw [LCRInstance.snapshot_toTemporalGraph₂]
    exact hconn gadgetNoInstance.lcr.edges₂ (by simp [gadgetNoInstance]) t

private theorem gadgetNoInstance_notMem_LCSR : gadgetNoInstance ∉ LCSR := by
  rw [mem_LCSR_iff]
  rintro ⟨seq, hseq, hlen⟩
  have h0 : seqLength seq = 0 := Nat.eq_zero_of_le_zero hlen
  have heq := hseq.eq_of_seqLength_zero h0
  let t0 : Fin gadgetNoInstance.lcr.lifetime := ⟨0, by simp [gadgetNoInstance]⟩
  have hadj : (gadgetNoInstance.lcr.toTemporalGraph₁.snapshot t0).Adj
      ⟨0, by simp [gadgetNoInstance]⟩ ⟨2, by simp [gadgetNoInstance]⟩ ↔
      (gadgetNoInstance.lcr.toTemporalGraph₂.snapshot t0).Adj
      ⟨0, by simp [gadgetNoInstance]⟩ ⟨2, by simp [gadgetNoInstance]⟩ := by
    rw [heq]
  rw [LCRInstance.snapshot_toTemporalGraph₁, LCRInstance.snapshot_toTemporalGraph₂,
    snapshotFromList_adj, snapshotFromList_adj] at hadj
  simp [gadgetNoInstance, t0] at hadj

private theorem gadgetYesEmptyInstance_eq :
    gadgetYesEmptyInstance.lcr.toTemporalGraph₁ = gadgetYesEmptyInstance.lcr.toTemporalGraph₂ := by
  apply TemporalGraph.ext; funext t
  rw [LCRInstance.snapshot_toTemporalGraph₁, LCRInstance.snapshot_toTemporalGraph₂]
  rfl

private theorem gadgetYesEmptyInstance_alwaysConnected :
    gadgetYesEmptyInstance.lcr.toTemporalGraph₁.AlwaysConnected ∧
    gadgetYesEmptyInstance.lcr.toTemporalGraph₂.AlwaysConnected := by
  have h1 : gadgetYesEmptyInstance.lcr.toTemporalGraph₁.AlwaysConnected := by
    rw [alwaysConnected_iff]
    intro t
    refine { preconnected := fun a b => ?_, nonempty := ⟨⟨0, by simp [gadgetYesEmptyInstance]⟩⟩ }
    have ha : a.1 = 0 := by simpa [gadgetYesEmptyInstance] using a.2
    have hb : b.1 = 0 := by simpa [gadgetYesEmptyInstance] using b.2
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst hab
    exact SimpleGraph.Reachable.refl _
  exact ⟨h1, gadgetYesEmptyInstance_eq ▸ h1⟩

private theorem gadgetYesEmptyInstance_mem_LCSR : gadgetYesEmptyInstance ∈ LCSR := by
  rw [mem_LCSR_iff, ← gadgetYesEmptyInstance_eq]
  exact ⟨[gadgetYesEmptyInstance.lcr.toTemporalGraph₁],
    validReconfSeq_singleton gadgetYesEmptyInstance_alwaysConnected.1,
    by simp [gadgetYesEmptyInstance]⟩

/-- Every instance produced by `vertexCoverToLCSR` has always-connected temporal graphs `𝒢₁` and
`𝒢₂`. -/
theorem vertexCoverToLCSR_alwaysConnected (x : Cslib.Complexity.VertexCoverInstance) :
    (vertexCoverToLCSR x).lcr.toTemporalGraph₁.AlwaysConnected ∧
    (vertexCoverToLCSR x).lcr.toTemporalGraph₂.AlwaysConnected := by
  by_cases h1 : x.graph.distinctVertices.length < x.k
  · have hEq : vertexCoverToLCSR x = gadgetNoInstance := by
      simp [vertexCoverToLCSR, h1]
    rw [hEq]
    exact gadgetNoInstance_alwaysConnected
  · by_cases h2 : x.graph.distinctVertices.length = 0
    · have hk0 : x.k = 0 := by omega
      have hEq : vertexCoverToLCSR x = gadgetYesEmptyInstance := by
        simp [vertexCoverToLCSR, h2, hk0]
      rw [hEq]
      exact gadgetYesEmptyInstance_alwaysConnected
    · have hn : 0 < x.graph.distinctVertices.length := Nat.pos_of_ne_zero h2
      have hEq : vertexCoverToLCSR x =
          { lcr := buildGadgetLCR x.graph.distinctVertices.length (canonEdgeIndices x.graph)
            bound := 2 * x.k + 4 * (canonEdgeIndices x.graph).length } := by
        simp [vertexCoverToLCSR, h1, h2]
      rw [hEq]
      let G := toNormalizedGraph x.graph hn
      have hmap := buildGadgetLCR_toTemporalGraph_eq G (canonEdgeIndices x.graph)
        (map_canonFinEdges_eq x.graph)
      dsimp only [G, toNormalizedGraph] at hmap
      refine ⟨?_, ?_⟩
      · dsimp only; rw [← hmap.1]; exact mapEquiv_alwaysConnected _ G.gadgetGraph₁_alwaysConnected
      · dsimp only; rw [← hmap.2]; exact mapEquiv_alwaysConnected _ G.gadgetGraph₂_alwaysConnected

/-- **Correctness of the Section 4 reduction (`main.tex:421-468`):**
`x ∈ VertexCover ↔ vertexCoverToLCSR x ∈ LCSR`. -/
theorem vertexCoverToLCSR_mem_iff (x : Cslib.Complexity.VertexCoverInstance) :
    x ∈ Cslib.Complexity.VertexCover ↔ vertexCoverToLCSR x ∈ LCSR := by
  rw [Cslib.Complexity.mem_VertexCover_iff_exists_card_le]
  have hcard_eq : x.graph.distinctVertices.length = x.graph.vertices.toFinset.card :=
    x.graph.length_distinctVertices
  unfold vertexCoverToLCSR
  dsimp only
  split_ifs with hk hn0
  · -- Case k > n: NO-instance on both sides
    simp only [decide_eq_true_eq] at hk
    constructor
    · intro h; omega
    · intro h; exact (gadgetNoInstance_notMem_LCSR h).elim
  · -- Case k ≤ n and n = 0: k = 0, YES-instance on both sides
    simp only [decide_eq_true_eq, not_lt] at hk
    simp only [beq_iff_eq] at hn0
    constructor
    · intro _; exact gadgetYesEmptyInstance_mem_LCSR
    · intro _
      refine ⟨by omega, ∅, fun _ h => (Finset.notMem_empty _ h).elim, ?_, by simp⟩
      intro u hu
      have hmem : u ∈ x.graph.distinctVertices := x.graph.mem_distinctVertices.mpr hu
      have hnil : x.graph.distinctVertices = [] := List.eq_nil_of_length_eq_zero hn0
      rw [hnil] at hmem
      simp at hmem
  · -- Main case: 0 < n and k ≤ n
    simp only [decide_eq_true_eq, not_lt] at hk
    simp only [beq_iff_eq] at hn0
    have hn : 0 < x.graph.distinctVertices.length := by omega
    let G := toNormalizedGraph x.graph hn
    have hes : (G.edges.map fun e => (e.1.val, e.2.val)) = canonEdgeIndices x.graph :=
      map_canonFinEdges_eq x.graph
    have hm : (canonEdgeIndices x.graph).length = G.edges.length := by
      rw [← hes, List.length_map]
    have hmap := buildGadgetLCR_toTemporalGraph_eq G (canonEdgeIndices x.graph) hes
    let inst := buildGadgetLCR G.n (canonEdgeIndices x.graph)
    rw [mem_LCSR_iff]
    change _ ↔ ∃ seq, TemporalGraph.ValidReconfSeq (T := 2)
      inst.toTemporalGraph₁ inst.toTemporalGraph₂ seq ∧
      seqLength seq ≤ 2 * x.k + 4 * (canonEdgeIndices x.graph).length
    rw [hm, ← hmap.1, ← hmap.2, ← exists_validReconfSeq_le_iff_mapEquiv,
      ← G.exists_vertexCover_iff_exists_reconfSeq_le x.k]
    have hle : x.k ≤ x.graph.vertices.toFinset.card := by omega
    rw [and_iff_right hle]
    let vs := x.graph.distinctVertices
    have hnd : vs.Nodup := x.graph.nodup_distinctVertices
    constructor
    · rintro ⟨S, hSV, hS, hScard⟩
      let C : Finset (Fin G.n) := Finset.univ.filter fun i => vs[i.val] ∈ S
      have hC_card : C.card ≤ S.card := by
        have hinj : ∀ a ∈ C, ∀ b ∈ C, vs[a.val] = vs[b.val] → a = b := fun a _ b _ h =>
          Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
        calc C.card = (C.image fun i : Fin G.n => vs[i.val]).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ S.card := Finset.card_le_card fun v hv => by
              rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
              exact (Finset.mem_filter.mp hi).2
      refine ⟨C, le_trans hC_card hScard, ?_⟩
      intro j
      let p : Fin x.graph.distinctVertices.length × Fin x.graph.distinctVertices.length :=
        G.edges[j.val]
      have hmem_e : p ∈ canonFinEdges x.graph := List.getElem_mem j.2
      simp only [canonFinEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hmem_e
      rcases hmem_e with ⟨i₁, i₂, ⟨_, hadjB⟩, heq⟩
      rw [list_getD_eq _ i₁.2, list_getD_eq _ i₂.2,
        x.graph.adjBool_eq_true_iff] at hadjB
      have hcov := hS vs[i₁.val] (x.graph.mem_distinctVertices.mp (List.getElem_mem i₁.2))
        vs[i₂.val] (x.graph.mem_distinctVertices.mp (List.getElem_mem i₂.2)) hadjB
      change p.1 ∈ C ∨ p.2 ∈ C
      rw [← heq]
      rcases hcov with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    · rintro ⟨C, hCcard, hCcov⟩
      let S : Finset ℕ := C.image fun i : Fin G.n => vs[i.val]
      refine ⟨S, ?_, ?_, (Finset.card_image_le).trans hCcard⟩
      · intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        exact x.graph.mem_distinctVertices.mp (List.getElem_mem i.2)
      · intro u hu v hv hadj
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (x.graph.mem_distinctVertices.mpr hu)
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (x.graph.mem_distinctVertices.mpr hv)
        have hne : i ≠ j := fun heq => by subst heq; exact x.graph.toSimpleGraph.ne_of_adj hadj rfl
        have hcov_pair : ∀ (a b : Fin G.n), a.val < b.val →
            x.graph.toSimpleGraph.Adj vs[a.val] vs[b.val] → a ∈ C ∨ b ∈ C := by
          intro a b hab hadj'
          have hmem : (a, b) ∈ G.edges := by
            let a' : Fin x.graph.distinctVertices.length := a
            let b' : Fin x.graph.distinctVertices.length := b
            change (a', b') ∈ canonFinEdges x.graph
            simp only [canonFinEdges, List.mem_flatMap, List.mem_finRange, true_and,
              List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨a', b', ⟨hab, ?_⟩, rfl⟩
            rwa [list_getD_eq _ a'.2, list_getD_eq _ b'.2, x.graph.adjBool_eq_true_iff]
          obtain ⟨r, hr, hreq⟩ := List.mem_iff_getElem.mp hmem
          have hc := hCcov ⟨r, hr⟩
          simpa [hreq] using hc
        rcases Nat.lt_or_gt_of_ne hne with hij | hji
        · exact (hcov_pair ⟨i, hi⟩ ⟨j, hj⟩ hij hadj).imp (Finset.mem_image_of_mem _)
            (Finset.mem_image_of_mem _)
        · exact (hcov_pair ⟨j, hj⟩ ⟨i, hi⟩ hji hadj.symm).symm.imp (Finset.mem_image_of_mem _)
            (Finset.mem_image_of_mem _)

/-! ### Polynomial-Time Computability of `vertexCoverToLCSR` -/

private theorem computableInPolyTime_consecPairsExec :
    ComputableInPolyTime consecPairsExec (encList encNat) (encList (encPair encNat encNat)) := by
  unfold consecPairsExec
  have hlen : ComputableInPolyTime (fun l : List ℕ => l.length) (encList encNat) encUnary := by
    fun_prop
  have hsub : ComputableInPolyTime (fun l : List ℕ => l.length - 1) (encList encNat) encUnary :=
    ComputableInPolyTime.unary_sub' hlen (ComputableInPolyTime.const 1)
  have hrng : ComputableInPolyTime (fun l : List ℕ => List.range (l.length - 1))
      (encList encNat) (encList encUnary) :=
    ComputableInPolyTime.range.comp hsub
  refine ComputableInPolyTime.mapWithInput hrng ?_
  have hl : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1)
      (encPair (encList encNat) encUnary) (encList encNat) :=
    ComputableInPolyTime.fst (encList encNat) encUnary
  have hi : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2)
      (encPair (encList encNat) encUnary) encUnary :=
    ComputableInPolyTime.snd (encList encNat) encUnary
  have hi1 : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2 + 1)
      (encPair (encList encNat) encUnary) encUnary :=
    ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1)
  exact (ComputableInPolyTime.listGetDWithInput hl hi 0).prod
    (ComputableInPolyTime.listGetDWithInput hl hi1 0)

private theorem computableInPolyTime_canonEdgeIndices :
    ComputableInPolyTime canonEdgeIndices Cslib.Complexity.encGraph
      (encList (encPair encUnary encUnary)) := by
  unfold canonEdgeIndices
  dsimp only
  have hvs : ComputableInPolyTime Cslib.Complexity.Graph.distinctVertices
      Cslib.Complexity.encGraph (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      Cslib.Complexity.encGraph encUnary := by fun_prop
  have hrng : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => List.range G.distinctVertices.length)
      Cslib.Complexity.encGraph (encList encUnary) :=
    ComputableInPolyTime.range.comp hn
  refine ComputableInPolyTime.flatMapWithInput hrng ?_
  have hrng1 : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => List.range p.1.distinctVertices.length)
      (encPair Cslib.Complexity.encGraph encUnary) (encList encUnary) :=
    hrng.comp (ComputableInPolyTime.fst Cslib.Complexity.encGraph encUnary)
  have hfilt : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        (List.range p.1.distinctVertices.length).filter fun j =>
          decide (p.2 < j) &&
            p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0))
      (encPair Cslib.Complexity.encGraph encUnary) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hrng1 ?_
    let encP := encPair (encPair Cslib.Complexity.encGraph encUnary) encUnary
    have hG : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1)
        encP Cslib.Complexity.encGraph :=
      (ComputableInPolyTime.fst Cslib.Complexity.encGraph encUnary).comp
        (ComputableInPolyTime.fst (encPair Cslib.Complexity.encGraph encUnary) encUnary)
    have hi : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.2)
        encP encUnary :=
      (ComputableInPolyTime.snd Cslib.Complexity.encGraph encUnary).comp
        (ComputableInPolyTime.fst (encPair Cslib.Complexity.encGraph encUnary) encUnary)
    have hj : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.2)
        encP encUnary :=
      ComputableInPolyTime.snd (encPair Cslib.Complexity.encGraph encUnary) encUnary
    have hlt : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => decide (q.1.2 < q.2))
        encP encBool :=
      ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hi)
        (ComputableInPolyTime.unary_to_binary.comp hj)
    have hvs' : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1.distinctVertices)
        encP (encList encNat) := hvs.comp hG
    have hui : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.1.2 0)
        encP encNat := ComputableInPolyTime.listGetDWithInput hvs' hi 0
    have huj : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.2 0)
        encP encNat := ComputableInPolyTime.listGetDWithInput hvs' hj 0
    have hadj : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
          q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0) (q.1.1.distinctVertices.getD q.2 0))
        encP encBool :=
      Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hG hui huj
    exact ComputableInPolyTime.bool_and' hlt hadj
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  have hi : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.2)
      (encPair (encPair Cslib.Complexity.encGraph encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd Cslib.Complexity.encGraph encUnary).comp
      (ComputableInPolyTime.fst (encPair Cslib.Complexity.encGraph encUnary) encUnary)
  have hj : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.2)
      (encPair (encPair Cslib.Complexity.encGraph encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd (encPair Cslib.Complexity.encGraph encUnary) encUnary
  exact hi.prod hj

private theorem poly_cons {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {h : α → β} {t : α → List β}
    (hh : ComputableInPolyTime h encA encB) (ht : ComputableInPolyTime t encA (encList encB)) :
    ComputableInPolyTime (fun a => h a :: t a) encA (encList encB) :=
  (ComputableInPolyTime.cons encB).comp (hh.prod ht)

private theorem poly_append {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {l r : α → List β}
    (hl : ComputableInPolyTime l encA (encList encB))
    (hr : ComputableInPolyTime r encA (encList encB)) :
    ComputableInPolyTime (fun a => l a ++ r a) encA (encList encB) :=
  (ComputableInPolyTime.listAppend encB).comp (hl.prod hr)

private theorem poly_u2b {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime f enc encNat :=
  ComputableInPolyTime.unary_to_binary.comp hf

private theorem poly_edge {α : Type} {enc : α ↪ List Bool} {u v t : α → ℕ}
    (hu : ComputableInPolyTime u enc encNat) (hv : ComputableInPolyTime v enc encNat)
    (ht : ComputableInPolyTime t enc encNat) :
    ComputableInPolyTime (fun a => ((u a, v a), t a)) enc encTemporalEdge := by
  rw [encTemporalEdge_eq]
  exact (hu.prod hv).prod ht

private theorem poly_const_mul {α : Type} {enc : α ↪ List Bool} (c : ℕ) {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun a => c * f a) enc encUnary :=
  ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c) hf

private theorem poly_add_const {α : Type} {enc : α ↪ List Bool} {f : α → ℕ} (c : ℕ)
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun a => f a + c) enc encUnary :=
  ComputableInPolyTime.unary_add' hf (ComputableInPolyTime.const c)

private theorem computableInPolyTime_buildGadgetLCR :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => buildGadgetLCR p.1 p.2)
      (encPair encUnary (encList (encPair encUnary encUnary))) encLCRInstance := by
  let encP := encPair encUnary (encList (encPair encUnary encUnary))
  have hn : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.1) encP encUnary :=
    ComputableInPolyTime.fst encUnary (encList (encPair encUnary encUnary))
  have hes : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.2) encP
      (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.snd encUnary (encList (encPair encUnary encUnary))
  have hm : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.2.length) encP encUnary := by
    fun_prop
  have hrng_n : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => List.range p.1)
      encP (encList encUnary) := ComputableInPolyTime.range.comp hn
  have hrng_m : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => List.range p.2.length)
      encP (encList encUnary) := ComputableInPolyTime.range.comp hm
  have hverts : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => List.range (3 * p.1 + 7 * p.2.length))
      encP (encList encNat) := by
    have htot : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => 3 * p.1 + 7 * p.2.length)
        encP encUnary :=
      ComputableInPolyTime.unary_add' (poly_const_mul 3 hn) (poly_const_mul 7 hm)
    have hmap : ComputableInPolyTime
        (fun p : ℕ × List (ℕ × ℕ) => (List.range (3 * p.1 + 7 * p.2.length)).map fun n => n)
        encP (encList encNat) :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp htot)
        (poly_u2b (ComputableInPolyTime.snd encP encUnary))
    simpa only [List.map_id'] using hmap
  have h_vertGadget : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => vertGadgetEdges p.1) encP (encList encTemporalEdge) := by
    unfold vertGadgetEdges
    refine ComputableInPolyTime.flatMapWithInput hrng_n ?_
    have hv := ComputableInPolyTime.snd encP encUnary
    have h3v := poly_const_mul 3 hv
    have h0 := poly_u2b h3v
    have h1 := poly_u2b (poly_add_const 1 h3v)
    have h2 := poly_u2b (poly_add_const 2 h3v)
    exact poly_cons (poly_edge h2 h0 (ComputableInPolyTime.const 0))
      (poly_cons (poly_edge h2 h0 (ComputableInPolyTime.const 1))
        (poly_cons (poly_edge h0 h1 (ComputableInPolyTime.const 1))
          (poly_cons (poly_edge h1 h2 (ComputableInPolyTime.const 1))
            (ComputableInPolyTime.const []))))
  have h_edgeCommon : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => edgeGadgetCommonEdges p.1 p.2.length)
      encP (encList encTemporalEdge) := by
    unfold edgeGadgetCommonEdges
    refine ComputableInPolyTime.flatMapWithInput hrng_m ?_
    have hn' := hn.comp (ComputableInPolyTime.fst encP encUnary)
    have hj := ComputableInPolyTime.snd encP encUnary
    have hbase := ComputableInPolyTime.unary_add' (poly_const_mul 3 hn') (poly_const_mul 7 hj)
    have h1 := poly_u2b (poly_add_const 1 hbase)
    have h2 := poly_u2b (poly_add_const 2 hbase)
    exact poly_cons (poly_edge h1 h2 (ComputableInPolyTime.const 0))
      (poly_cons (poly_edge h1 h2 (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.const []))
  have h_flip1 : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => edgeGadgetFlipEdges₁ p.1 p.2.length)
      encP (encList encTemporalEdge) := by
    unfold edgeGadgetFlipEdges₁
    refine ComputableInPolyTime.flatMapWithInput hrng_m ?_
    have hn' := hn.comp (ComputableInPolyTime.fst encP encUnary)
    have hj := ComputableInPolyTime.snd encP encUnary
    have hbase := ComputableInPolyTime.unary_add' (poly_const_mul 3 hn') (poly_const_mul 7 hj)
    have h0 := poly_u2b hbase
    have h1 := poly_u2b (poly_add_const 1 hbase)
    have h2 := poly_u2b (poly_add_const 2 hbase)
    exact poly_cons (poly_edge h0 h1 (ComputableInPolyTime.const 0))
      (poly_cons (poly_edge h0 h2 (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.const []))
  have h_flip2 : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => edgeGadgetFlipEdges₂ p.1 p.2.length)
      encP (encList encTemporalEdge) := by
    unfold edgeGadgetFlipEdges₂
    refine ComputableInPolyTime.flatMapWithInput hrng_m ?_
    have hn' := hn.comp (ComputableInPolyTime.fst encP encUnary)
    have hj := ComputableInPolyTime.snd encP encUnary
    have hbase := ComputableInPolyTime.unary_add' (poly_const_mul 3 hn') (poly_const_mul 7 hj)
    have h0 := poly_u2b hbase
    have h1 := poly_u2b (poly_add_const 1 hbase)
    have h2 := poly_u2b (poly_add_const 2 hbase)
    exact poly_cons (poly_edge h0 h1 (ComputableInPolyTime.const 1))
      (poly_cons (poly_edge h0 h2 (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.const []))
  have h_trans2 : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => trans2Edges p.1 p.2.length)
      encP (encList encTemporalEdge) := by
    unfold trans2Edges
    refine ComputableInPolyTime.flatMapWithInput hrng_m ?_
    have hn' := hn.comp (ComputableInPolyTime.fst encP encUnary)
    have hj := ComputableInPolyTime.snd encP encUnary
    have hbase := ComputableInPolyTime.unary_add' (poly_const_mul 3 hn') (poly_const_mul 7 hj)
    have h0 := poly_u2b hbase
    have h2 := poly_u2b (poly_add_const 2 hbase)
    have h3 := poly_u2b (poly_add_const 3 hbase)
    have h4 := poly_u2b (poly_add_const 4 hbase)
    have h5 := poly_u2b (poly_add_const 5 hbase)
    have h6 := poly_u2b (poly_add_const 6 hbase)
    exact poly_cons (poly_edge h0 h3 (ComputableInPolyTime.const 1))
      (poly_cons (poly_edge h2 h4 (ComputableInPolyTime.const 1))
        (poly_cons (poly_edge h0 h5 (ComputableInPolyTime.const 1))
          (poly_cons (poly_edge h2 h6 (ComputableInPolyTime.const 1))
            (ComputableInPolyTime.const []))))
  have h_spine : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => spineEdges p.1 p.2.length)
      encP (encList encTemporalEdge) := by
    unfold spineEdges spineVertCodes
    have hs1 : ComputableInPolyTime
        (fun p : ℕ × List (ℕ × ℕ) => (List.range p.1).map fun v => 3 * v + 2)
        encP (encList encNat) :=
      ComputableInPolyTime.mapWithInput hrng_n
        (poly_u2b (poly_add_const 2 (poly_const_mul 3 (ComputableInPolyTime.snd encP encUnary))))
    have hs2 : ComputableInPolyTime
        (fun p : ℕ × List (ℕ × ℕ) => (List.range p.2.length).map fun j => 3 * p.1 + 7 * j)
        encP (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput hrng_m ?_
      have hn' := hn.comp (ComputableInPolyTime.fst encP encUnary)
      have hj := ComputableInPolyTime.snd encP encUnary
      exact poly_u2b (ComputableInPolyTime.unary_add' (poly_const_mul 3 hn') (poly_const_mul 7 hj))
    have hcp := computableInPolyTime_consecPairsExec.comp (poly_append hs1 hs2)
    refine ComputableInPolyTime.flatMapWithInput hcp ?_
    have hp := ComputableInPolyTime.snd encP (encPair encNat encNat)
    have hp0 : ComputableInPolyTime
        (fun q : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => (q.2, 0))
        (encPair encP (encPair encNat encNat)) encTemporalEdge := by
      rw [encTemporalEdge_eq]
      exact hp.prod (ComputableInPolyTime.const 0)
    have hp1 : ComputableInPolyTime
        (fun q : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => (q.2, 1))
        (encPair encP (encPair encNat encNat)) encTemporalEdge := by
      rw [encTemporalEdge_eq]
      exact hp.prod (ComputableInPolyTime.const 1)
    exact poly_cons hp0 (poly_cons hp1 (ComputableInPolyTime.const []))
  have h_trans1 : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => trans1Edges p.1 p.2)
      encP (encList encTemporalEdge) := by
    unfold trans1Edges
    refine ComputableInPolyTime.flatMapWithInput hrng_n ?_
    let encPV := encPair encP encUnary
    have hpv_codes : ComputableInPolyTime
        (fun q : (ℕ × List (ℕ × ℕ)) × ℕ => pathVertCodes q.1.1 q.1.2 q.2)
        encPV (encList encNat) := by
      unfold pathVertCodes
      have hv := ComputableInPolyTime.snd encP encUnary
      have h3v := poly_const_mul 3 hv
      have hstart := poly_u2b h3v
      have hend := poly_cons (poly_u2b (poly_add_const 1 h3v)) (ComputableInPolyTime.const [])
      have hrng_m' := hrng_m.comp (ComputableInPolyTime.fst encP encUnary)
      have hmid : ComputableInPolyTime
          (fun q : (ℕ × List (ℕ × ℕ)) × ℕ =>
            (List.range q.1.2.length).flatMap fun j =>
              let e := q.1.2.getD j (0, 0)
              (if e.1 == q.2 then [3 * q.1.1 + 7 * j + 3, 3 * q.1.1 + 7 * j + 4] else []) ++
              (if e.2 == q.2 then [3 * q.1.1 + 7 * j + 5, 3 * q.1.1 + 7 * j + 6] else []))
          encPV (encList encNat) := by
        refine ComputableInPolyTime.flatMapWithInput hrng_m' ?_
        let encPVJ := encPair encPV encUnary
        have hp_fst := ComputableInPolyTime.fst encPV encUnary
        have hn'' := hn.comp ((ComputableInPolyTime.fst encP encUnary).comp hp_fst)
        have hes'' := hes.comp ((ComputableInPolyTime.fst encP encUnary).comp hp_fst)
        have hv'' := (ComputableInPolyTime.snd encP encUnary).comp hp_fst
        have hj := ComputableInPolyTime.snd encPV encUnary
        have he := ComputableInPolyTime.listGetDWithInput hes'' hj (0, 0)
        have he1 := (ComputableInPolyTime.fst encUnary encUnary).comp he
        have he2 := (ComputableInPolyTime.snd encUnary encUnary).comp he
        have hbase := ComputableInPolyTime.unary_add' (poly_const_mul 3 hn'') (poly_const_mul 7 hj)
        have h3 := poly_u2b (poly_add_const 3 hbase)
        have h4 := poly_u2b (poly_add_const 4 hbase)
        have h5 := poly_u2b (poly_add_const 5 hbase)
        have h6 := poly_u2b (poly_add_const 6 hbase)
        have hpart1 := ComputableInPolyTime.ite
          (ComputableInPolyTime.unary_beq he1 hv'')
          (poly_cons h3 (poly_cons h4 (ComputableInPolyTime.const [])))
          (ComputableInPolyTime.const [])
        have hpart2 := ComputableInPolyTime.ite
          (ComputableInPolyTime.unary_beq he2 hv'')
          (poly_cons h5 (poly_cons h6 (ComputableInPolyTime.const [])))
          (ComputableInPolyTime.const [])
        exact poly_append hpart1 hpart2
      exact poly_cons hstart (poly_append hmid hend)
    have hcp := computableInPolyTime_consecPairsExec.comp hpv_codes
    refine ComputableInPolyTime.mapWithInput hcp ?_
    rw [encTemporalEdge_eq]
    exact (ComputableInPolyTime.snd encPV (encPair encNat encNat)).prod
      (ComputableInPolyTime.const 0)
  have hcommon := poly_append (poly_append (poly_append (poly_append h_vertGadget h_edgeCommon)
    h_trans1) h_trans2) h_spine
  unfold buildGadgetLCR
  dsimp only
  exact computableInPolyTime_lcr_mk hverts (ComputableInPolyTime.const 2)
    (poly_append hcommon h_flip1) (poly_append hcommon h_flip2)

/-- **Polynomial-time computability of `vertexCoverToLCSR`.** -/
@[fun_prop]
theorem computableInPolyTime_vertexCoverToLCSR :
    ComputableInPolyTime vertexCoverToLCSR
      Cslib.Complexity.encVertexCoverInstance encLCSRInstance := by
  have hG : ComputableInPolyTime Cslib.Complexity.VertexCoverInstance.graph
      Cslib.Complexity.encVertexCoverInstance Cslib.Complexity.encGraph := by fun_prop
  have hk : ComputableInPolyTime Cslib.Complexity.VertexCoverInstance.k
      Cslib.Complexity.encVertexCoverInstance encNat := by fun_prop
  have hn : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance => x.graph.distinctVertices.length)
      Cslib.Complexity.encVertexCoverInstance encUnary := by fun_prop
  have hes : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance => canonEdgeIndices x.graph)
      Cslib.Complexity.encVertexCoverInstance (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_canonEdgeIndices.comp hG
  have hm : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance => (canonEdgeIndices x.graph).length)
      Cslib.Complexity.encVertexCoverInstance encUnary := by fun_prop
  have hcond1 : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance =>
        decide (x.graph.distinctVertices.length < x.k))
      Cslib.Complexity.encVertexCoverInstance encBool :=
    ComputableInPolyTime.binary_lt' (poly_u2b hn) hk
  have hcond2 : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance =>
        x.graph.distinctVertices.length == 0)
      Cslib.Complexity.encVertexCoverInstance encBool :=
    ComputableInPolyTime.unary_beq hn (ComputableInPolyTime.const 0)
  have hlcr : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance =>
        buildGadgetLCR x.graph.distinctVertices.length (canonEdgeIndices x.graph))
      Cslib.Complexity.encVertexCoverInstance encLCRInstance :=
    computableInPolyTime_buildGadgetLCR.comp (hn.prod hes)
  have h2k : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance => 2 * x.k)
      Cslib.Complexity.encVertexCoverInstance encNat := by
    have hadd := ComputableInPolyTime.binary_add' hk hk
    exact hadd.of_enc_eq fun x => congrArg encNat (by omega)
  have h4m : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance => 4 * (canonEdgeIndices x.graph).length)
      Cslib.Complexity.encVertexCoverInstance encNat :=
    poly_u2b (poly_const_mul 4 hm)
  have hbound : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance =>
        2 * x.k + 4 * (canonEdgeIndices x.graph).length)
      Cslib.Complexity.encVertexCoverInstance encNat :=
    ComputableInPolyTime.binary_add' h2k h4m
  have hmain : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance =>
        LCSRInstance.mk
          (buildGadgetLCR x.graph.distinctVertices.length (canonEdgeIndices x.graph))
          (2 * x.k + 4 * (canonEdgeIndices x.graph).length))
      Cslib.Complexity.encVertexCoverInstance encLCSRInstance :=
    computableInPolyTime_lcsr_mk hlcr hbound
  unfold vertexCoverToLCSR
  dsimp only
  exact ComputableInPolyTime.ite hcond1 (ComputableInPolyTime.const gadgetNoInstance)
    (ComputableInPolyTime.ite hcond2 (ComputableInPolyTime.const gadgetYesEmptyInstance) hmain)

/-! ### Polynomial-Time Reductions and Section 4 NP-Hardness Theorem -/

/-- `VertexCover` polynomial-time reduces to `LCSR`. -/
theorem polyTimeReducible_VertexCover_LCSR :
    Cslib.Complexity.PolyTimeReducible Cslib.Complexity.encVertexCoverInstance encLCSRInstance
      Cslib.Complexity.VertexCover LCSR :=
  ⟨vertexCoverToLCSR, computableInPolyTime_vertexCoverToLCSR, vertexCoverToLCSR_mem_iff⟩

/-- `VertexCover` polynomial-time reduces to `LCSR` restricted to lifetime `T = 2`. -/
theorem polyTimeReducible_VertexCover_LCSR_lifetime_two :
    Cslib.Complexity.PolyTimeReducible Cslib.Complexity.encVertexCoverInstance encLCSRInstance
      Cslib.Complexity.VertexCover {x ∈ LCSR | x.lcr.lifetime = 2} :=
  ⟨vertexCoverToLCSR, computableInPolyTime_vertexCoverToLCSR, fun x =>
    ⟨fun hx => ⟨(vertexCoverToLCSR_mem_iff x).mp hx, vertexCoverToLCSR_lifetime x⟩,
     fun hx => (vertexCoverToLCSR_mem_iff x).mpr hx.1⟩⟩

/-- **Section 4 Theorem (`main.tex:388-390`):**
the Layered Connectivity Shortest Reconfiguration problem (`LCSR`) is NP-hard. -/
theorem LCSR_npHard : Cslib.Complexity.NPHard encLCSRInstance LCSR :=
  Cslib.Complexity.VertexCover_npHard.trans polyTimeReducible_VertexCover_LCSR

/-- **Section 4 Theorem (lifetime `T = 2` restriction, `main.tex:386-390`):**
the Layered Connectivity Shortest Reconfiguration problem (`LCSR`) is NP-hard even when restricted
to temporal graphs of lifetime `T = 2`. -/
theorem LCSR_lifetime_two_npHard :
    Cslib.Complexity.NPHard encLCSRInstance {x ∈ LCSR | x.lcr.lifetime = 2} :=
  Cslib.Complexity.VertexCover_npHard.trans polyTimeReducible_VertexCover_LCSR_lifetime_two

end Papers.arxiv_2510_15593
