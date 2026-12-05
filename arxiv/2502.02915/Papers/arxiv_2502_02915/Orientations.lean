module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "On a trace formula for counting
   Eulerian cycles", arXiv:2502.02915, https://arxiv.org/abs/2502.02915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Degree
public import Mathlib.Data.Fintype.Basic
public import TauCeti.Combinatorics.Graph.Serre.Basic
public import TauCeti.Combinatorics.Graph.Serre.Cycle.Basis
public import TauCeti.Combinatorics.Graph.Serre.Multigraph
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.Graph.Serre.Path.Basic

/-!
# Orientations, Spanning Trees, Genus, and Vertex Degrees of Finite Serre Graphs

Foundational combinatorics for finite connected multigraphs modeled as `TauCeti.SerreGraph`s:
orientations, undirected edges `Γ.Edge`, the co-tree genus formula `|O \ T.darts| = m - n + 1`,
spanning forests induced by spanning trees, and vertex degrees.

## Main declarations

* `instFintypeEdge`, `instDecidableEqEdge`: scoped finiteness and decidable equality for `Γ.Edge`.
* `edgeRep`, `edge_edgeRep`: canonical dart representative for each undirected edge.
* `exists_isOrientation`, `orientationEdgeEquiv`, `dartEquivOrientationProdBool`,
  `dartEquivEdgeProdBool`, `card_darts_eq_two_mul_card_edge`: existence of orientations and the
  `2 : 1` decomposition of darts over undirected edges.
* `genus`, `genus_def`, `isSpanningForest_inter_spanningTree`, `card_vertex_le_card_edge_add_one`,
  `natCard_coTree_eq_genus`, `card_coTree_eq_genus`: first Betti number `m - n + 1` and co-tree
  cardinality identity.
* `vertexDeg`, `vertexDeg_def`, `card_src_eq_orientation_sum`, `vertexDeg_eq_toGraph_degree`:
  vertex degrees in Serre and multigraph presentations.

## Source correspondence

Source file: `CountingEuerian.tex`:
* Section 1 & Section 2.1: `exists_isOrientation`, `orientationEdgeEquiv`, `genus`,
  `natCard_coTree_eq_genus`, `card_coTree_eq_genus`, `vertexDeg`, `vertexDeg_eq_toGraph_degree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02915

open Finset TauCeti TauCeti.SerreGraph

/-- Scoped finiteness of undirected edges `Γ.Edge` from finiteness of darts `Γ.E`. -/
noncomputable scoped instance instFintypeEdge (Γ : SerreGraph) [Fintype Γ.E] : Fintype Γ.Edge := by
  classical exact Fintype.ofSurjective Γ.edge Γ.edge_surjective

/-- Scoped classical decidable equality on undirected edges `Γ.Edge`. -/
noncomputable scoped instance instDecidableEqEdge (Γ : SerreGraph) : DecidableEq Γ.Edge :=
  Classical.decEq Γ.Edge

/-- Canonical dart representative of an undirected edge `q : Γ.Edge`. -/
noncomputable def edgeRep (Γ : SerreGraph) (q : Γ.Edge) : Γ.E :=
  Classical.choose (Γ.edge_surjective q)

/-- The canonical dart representative `edgeRep Γ q` projects to `q`. -/
@[simp]
theorem edge_edgeRep (Γ : SerreGraph) (q : Γ.Edge) : Γ.edge (edgeRep Γ q) = q :=
  Classical.choose_spec (Γ.edge_surjective q)

/-- Every Serre graph admits an orientation choosing one dart from each reverse pair. -/
theorem exists_isOrientation (Γ : SerreGraph) : ∃ O : Set Γ.E, Γ.IsOrientation O := by
  refine ⟨Set.range (edgeRep Γ), (Γ.isOrientation_iff _).mpr fun e => ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq⟩ ⟨q', hq'⟩
    have hqq : q = Γ.edge e := by rw [← edge_edgeRep Γ q, hq]
    have hqq' : q' = Γ.edge e := by rw [← edge_edgeRep Γ q', hq', Γ.edge_rev]
    exact Γ.rev_ne e (hq'.symm.trans (by rw [hqq', ← hqq, hq]))
  · intro hnot
    rcases (Γ.edge_eq_iff _ _).mp (edge_edgeRep Γ (Γ.edge e)) with h | h
    · exact ⟨Γ.edge e, h⟩
    · exact (hnot ⟨Γ.edge e, h⟩).elim

/-- An orientation identifies its positively oriented darts bijectively with `Γ.Edge`. -/
noncomputable def orientationEdgeEquiv (Γ : SerreGraph) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) : O ≃ Γ.Edge where
  toFun e := Γ.edge e.1
  invFun q := by
    classical
    let d := edgeRep Γ q
    exact if h : d ∈ O then ⟨d, h⟩ else ⟨Γ.rev d, (IsOrientation.mem_rev_iff Γ hO d).mpr h⟩
  left_inv e := by
    classical
    let d := edgeRep Γ (Γ.edge e.1)
    rcases (Γ.edge_eq_iff d e.1).mp (edge_edgeRep Γ (Γ.edge e.1)) with h | h
    · have hd : d ∈ O := h ▸ e.2
      change (if h' : d ∈ O then ⟨d, h'⟩ else _) = e
      rw [dite_eq_left hd]; exact Subtype.ext h
    · have hnd : d ∉ O := h ▸ IsOrientation.rev_notMem_of_mem Γ hO e.1 e.2
      change (if h' : d ∈ O then ⟨d, h'⟩ else _) = e
      rw [dite_eq_right hnd]; exact Subtype.ext (by simp [d, h])
  right_inv q := by classical dsimp only; split_ifs <;> simp [edge_edgeRep]

@[simp]
theorem orientationEdgeEquiv_apply (Γ : SerreGraph) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (e : O) : orientationEdgeEquiv Γ hO e = Γ.edge e.1 := (rfl)

@[simp]
theorem edge_orientationEdgeEquiv_symm (Γ : SerreGraph) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (q : Γ.Edge) :
    Γ.edge ((orientationEdgeEquiv Γ hO).symm q).1 = q :=
  (orientationEdgeEquiv Γ hO).apply_symm_apply q

/-- An orientation decomposes all darts into `O × Bool`. -/
noncomputable def dartEquivOrientationProdBool (Γ : SerreGraph) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) : O × Bool ≃ Γ.E where
  toFun p := if p.2 then p.1.1 else Γ.rev p.1.1
  invFun e := by
    classical
    exact if he : e ∈ O then (⟨e, he⟩, true)
      else (⟨Γ.rev e, (IsOrientation.mem_rev_iff Γ hO e).mpr he⟩, false)
  left_inv p := by
    classical
    rcases p with ⟨⟨e, he⟩, _ | _⟩
    · have hnot : Γ.rev e ∉ O := IsOrientation.rev_notMem_of_mem Γ hO e he
      change (if h : Γ.rev e ∈ O then _ else _) = _
      rw [dite_eq_right hnot]; simp
    · change (if h : e ∈ O then _ else _) = _
      rw [dite_eq_left he]; rfl
  right_inv e := by
    classical
    dsimp only; by_cases he : e ∈ O
    · rw [dite_eq_left he]; rfl
    · rw [dite_eq_right he]; simp

/-- Every Serre graph admits a bijection `Γ.Edge × Bool ≃ Γ.E`. -/
noncomputable def dartEquivEdgeProdBool (Γ : SerreGraph) : Γ.Edge × Bool ≃ Γ.E :=
  let hO := (exists_isOrientation Γ).choose_spec
  ((orientationEdgeEquiv Γ hO).symm.prodCongr (Equiv.refl Bool)).trans
    (dartEquivOrientationProdBool Γ hO)

/-- The number of darts in a finite Serre graph is twice the number of undirected edges. -/
theorem card_darts_eq_two_mul_card_edge (Γ : SerreGraph) [Fintype Γ.E] [Fintype Γ.Edge] :
    Fintype.card Γ.E = 2 * Fintype.card Γ.Edge := by
  rw [← Fintype.card_congr (dartEquivEdgeProdBool Γ), Fintype.card_prod, Fintype.card_bool,
    mul_comm]

/-- The genus (first Betti number) `m + 1 - n` of a finite Serre graph. -/
def genus (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.Edge] : ℕ :=
  Fintype.card Γ.Edge + 1 - Fintype.card Γ.V

/-- Unfolding characterization of `genus`. -/
theorem genus_def (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.Edge] :
    genus Γ = Fintype.card Γ.Edge + 1 - Fintype.card Γ.V := (rfl)

private theorem isChain_ne_rev_of_nodup {Γ : SerreGraph} :
    ∀ l : List Γ.E, (l.map fun e => s(Γ.src e, Γ.tgt e)).Nodup →
      l.IsChain fun e f => f ≠ Γ.rev e
  | [], _ => by simp
  | [_], _ => by simp
  | e :: f :: t, hl => by
    rw [List.map_cons, List.nodup_cons] at hl
    exact List.isChain_cons_cons.mpr
      ⟨fun h => hl.1 (by simp [h, Γ.src_rev, Γ.tgt_rev, Sym2.eq_swap]),
        isChain_ne_rev_of_nodup (f :: t) hl.2⟩

private theorem exists_path_darts_in_of_simpleWalk {Γ : SerreGraph} {S : Set Γ.E}
    (hS : ∀ e ∈ S, Γ.rev e ∈ S) {a b : Γ.V} (p : (Γ.supportGraph S).Walk a b) :
    ∃ q : Γ.Path a b, (∀ e ∈ Path.darts Γ q, e ∈ S) ∧
      (Path.darts Γ q).map (fun e => s(Γ.src e, Γ.tgt e)) = p.edges := by
  induction p with
  | nil => exact ⟨.nil, by simp, by simp⟩
  | @cons a c b hadj p ih =>
    obtain ⟨q, hqS, hqed⟩ := ih; rw [supportGraph_adj] at hadj
    obtain ⟨e, heS, hsrc, htgt⟩ : ∃ e ∈ S, Γ.src e = a ∧ Γ.tgt e = c := by
      rcases hadj.2 with ⟨e, he, hs, ht⟩ | ⟨e, he, hs, ht⟩
      · exact ⟨e, he, hs, ht⟩
      · exact ⟨Γ.rev e, hS e he, by simp [ht], by simp [hs]⟩
    refine ⟨(@Quiver.Hom.toPath Γ.V Γ.toQuiver a c ⟨e, hsrc, htgt⟩).comp q, fun d hd => ?_, ?_⟩
    · simp only [Path.darts_comp, Path.darts_toPath, List.mem_append, List.mem_singleton] at hd
      exact hd.elim (· ▸ heS) (hqS d)
    · simp [Path.darts_comp, Path.darts_toPath, SimpleGraph.Walk.edges_cons, hqed, hsrc, htgt]

private theorem isAcyclic_supportGraph_spanningTree (Γ : SerreGraph) (T : Γ.SpanningTree) :
    (Γ.supportGraph T.darts).IsAcyclic := by
  intro u c hc
  obtain ⟨q, hqT, hqed⟩ := exists_path_darts_in_of_simpleWalk T.rev_mem c
  have hred : Path.IsReduced Γ q := (Path.isReduced_iff_isChain Γ q).mpr
    (isChain_ne_rev_of_nodup _ (hqed ▸ hc.isTrail.edges_nodup))
  have hnil := (Γ.isAcyclic_restrict_iff T.darts T.rev_mem).mp T.isTree.isAcyclic u q hred hqT
  have hlen : c.length = 0 := by
    have := congrArg List.length hqed; simpa [Path.length_darts, hnil] using this.symm
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | cons _ _ => simp at hlen

private theorem reachable_supportGraph_of_spanningTree {Γ : SerreGraph} {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (T : Γ.SpanningTree) (a b : Γ.V) :
    (Γ.supportGraph (O ∩ T.darts)).Reachable a b := by
  suffices h : ∀ {x y : Γ.V} (p : Γ.Path x y), (∀ e ∈ Path.darts Γ p, e ∈ T.darts) →
      (Γ.supportGraph (O ∩ T.darts)).Reachable x y from
    h (T.path a b) fun _ hd => T.mem_of_mem_darts_path hd
  intro x y p hp
  induction p with
  | nil => exact SimpleGraph.Reachable.refl x
  | @cons x z y e ih =>
    have heT := hp e.1 (by simp)
    have hne : x ≠ z := by
      have := T.src_ne_tgt heT; rwa [e.2.1, e.2.2] at this
    have hadj : (Γ.supportGraph (O ∩ T.darts)).Adj x z := by
      rw [supportGraph_adj]; refine ⟨hne, ?_⟩
      by_cases heO : e.1 ∈ O
      · exact Or.inl ⟨e.1, ⟨heO, heT⟩, e.2.1, e.2.2⟩
      · exact Or.inr ⟨Γ.rev e.1, ⟨(IsOrientation.mem_rev_iff Γ hO e.1).mpr heO,
          T.rev_mem e.1 heT⟩, by simp [e.2.2], by simp [e.2.1]⟩
    exact (ih fun d hd => hp d (by simp [hd])).trans hadj.reachable

/-- Given an orientation `O` and a spanning tree `T`, `O ∩ T.darts` is a spanning forest
of `O`. -/
theorem isSpanningForest_inter_spanningTree {Γ : SerreGraph} {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (T : Γ.SpanningTree) :
    Γ.IsSpanningForest O (O ∩ T.darts) where
  subset := Set.inter_subset_left
  src_ne_tgt _ he := T.src_ne_tgt he.2
  endpoints_injOn e he f hf hsym := by
    let pe : Γ.Path (Γ.src e) (Γ.tgt e) := @Quiver.Hom.toPath Γ.V Γ.toQuiver _ _ (Γ.dart e)
    rcases Sym2.eq_iff.mp hsym with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · let df : @Quiver.Hom Γ.V Γ.toQuiver (Γ.src e) (Γ.tgt e) := ⟨f, hs.symm, ht.symm⟩
      let pf : Γ.Path (Γ.src e) (Γ.tgt e) := @Quiver.Hom.toPath Γ.V Γ.toQuiver _ _ df
      have hpe : pe = pf := T.eq_of_isReduced (Path.isReduced_toPath Γ (Γ.dart e))
        (Path.isReduced_toPath Γ df) (by simpa [pe] using he.2) (by simpa [pf, df] using hf.2)
      simpa [pe, pf, df] using congrArg (Path.darts Γ) hpe
    · let df : @Quiver.Hom Γ.V Γ.toQuiver (Γ.src e) (Γ.tgt e) :=
        ⟨Γ.rev f, (Γ.src_rev f).trans hs.symm, (Γ.tgt_rev f).trans ht.symm⟩
      let pf : Γ.Path (Γ.src e) (Γ.tgt e) := @Quiver.Hom.toPath Γ.V Γ.toQuiver _ _ df
      have hpe : pe = pf := T.eq_of_isReduced (Path.isReduced_toPath Γ (Γ.dart e))
        (Path.isReduced_toPath Γ df) (by simpa [pe] using he.2)
        (by simpa [pf, df] using T.rev_mem f hf.2)
      have hrev : e = Γ.rev f := by simpa [pe, pf, df] using congrArg (Path.darts Γ) hpe
      exact False.elim (IsOrientation.rev_notMem_of_mem Γ hO f hf.1 (hrev ▸ he.1))
  isAcyclic := (isAcyclic_supportGraph_spanningTree Γ T).anti
    (Γ.supportGraph_mono Set.inter_subset_right)
  reachable_eq := by
    ext a b
    exact ⟨fun h => h.mono (Γ.supportGraph_mono Set.inter_subset_left),
      fun _ => reachable_supportGraph_of_spanningTree hO T a b⟩

private theorem card_connectedComponent_supportGraph_eq_one {Γ : SerreGraph}
    (hconn : Γ.Connected) {O : Set Γ.E} (hO : Γ.IsOrientation O) :
    Nat.card (Γ.supportGraph O).ConnectedComponent = 1 := by
  obtain ⟨T⟩ := Γ.exists_spanningTree hconn
  have hF := isSpanningForest_inter_spanningTree hO T
  have hreach : ∀ a b : Γ.V, (Γ.supportGraph O).Reachable a b := fun a b => by
    rw [← hF.reachable_eq]; exact reachable_supportGraph_of_spanningTree hO T a b
  have _ : Nonempty (Γ.supportGraph O).ConnectedComponent :=
    ⟨(Γ.supportGraph O).connectedComponentMk (Γ.connected_iff.mp hconn).1.some⟩
  have _ : Subsingleton (Γ.supportGraph O).ConnectedComponent :=
    ⟨Quot.ind fun a => Quot.ind fun b => SimpleGraph.ConnectedComponent.eq.mpr (hreach a b)⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

/-- In a finite connected Serre graph, `Fintype.card Γ.V ≤ Fintype.card Γ.Edge + 1`. -/
theorem card_vertex_le_card_edge_add_one (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.Edge]
    (hconn : Γ.Connected) : Fintype.card Γ.V ≤ Fintype.card Γ.Edge + 1 := by
  obtain ⟨O, hO⟩ := exists_isOrientation Γ
  obtain ⟨T⟩ := Γ.exists_spanningTree hconn
  have hF := isSpanningForest_inter_spanningTree hO T
  have hcard := hF.card_add_card_connectedComponent
  rw [card_connectedComponent_supportGraph_eq_one hconn hO, Nat.card_eq_fintype_card (α := Γ.V),
    Nat.card_coe_set_eq] at hcard
  have _ : Finite O := Finite.of_equiv Γ.Edge (orientationEdgeEquiv Γ hO).symm
  let _ : Fintype O := Fintype.ofFinite O
  have hO_fin : O.Finite := Set.toFinite O
  have hle : (O ∩ T.darts).ncard ≤ Fintype.card Γ.Edge := by
    rw [← Fintype.card_congr (orientationEdgeEquiv Γ hO), ← Nat.card_eq_fintype_card (α := O),
      Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard Set.inter_subset_left hO_fin
  omega

/-- For a spanning tree `T` and orientation `O`, `Nat.card ↥(O \ T.darts) = genus Γ`. -/
theorem natCard_coTree_eq_genus (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.Edge]
    {O : Set Γ.E} (hO : Γ.IsOrientation O) (T : Γ.SpanningTree) :
    Nat.card ↥(O \ T.darts) = genus Γ := by
  have hconn : Γ.Connected := Γ.nonempty_spanningTree_iff.mp ⟨T⟩
  have hF := isSpanningForest_inter_spanningTree hO T
  have hcard := hF.card_add_card_connectedComponent
  rw [card_connectedComponent_supportGraph_eq_one hconn hO, Nat.card_eq_fintype_card (α := Γ.V),
    Nat.card_coe_set_eq] at hcard
  have _ : Finite O := Finite.of_equiv Γ.Edge (orientationEdgeEquiv Γ hO).symm
  let _ : Fintype O := Fintype.ofFinite O
  have hO_fin : O.Finite := Set.toFinite O
  have hsdiff := Set.ncard_sdiff_add_ncard_of_subset
    (Set.inter_subset_left : O ∩ T.darts ⊆ O) hO_fin
  have hdiff : O \ (O ∩ T.darts) = O \ T.darts := by ext x; simp
  rw [hdiff] at hsdiff
  have hO_card : O.ncard = Fintype.card Γ.Edge := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (orientationEdgeEquiv Γ hO),
      Nat.card_eq_fintype_card]
  have _ := (Γ.connected_iff.mp hconn).1
  have hV_pos : 1 ≤ Fintype.card Γ.V := Fintype.card_pos
  have h1 : (O ∩ T.darts).ncard + 1 = Fintype.card Γ.V := hcard
  have h2 : (O \ T.darts).ncard + (O ∩ T.darts).ncard = Fintype.card Γ.Edge :=
    hsdiff.trans hO_card
  rw [Nat.card_coe_set_eq, genus_def]
  omega

/-- For a spanning tree `T` and orientation `O`, `Fintype.card ↥(O \ T.darts) = genus Γ`. -/
theorem card_coTree_eq_genus (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.Edge]
    {O : Set Γ.E} (hO : Γ.IsOrientation O) (T : Γ.SpanningTree) [Fintype ↥(O \ T.darts)] :
    Fintype.card ↥(O \ T.darts) = genus Γ := by
  rw [← Nat.card_eq_fintype_card]; exact natCard_coTree_eq_genus Γ hO T

/-- The degree of a vertex `v` in a finite Serre graph, counting darts starting at `v`. -/
def vertexDeg (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V] (v : Γ.V) : ℕ :=
  #{e : Γ.E | Γ.src e = v}

/-- Unfolding characterization of `vertexDeg`. -/
theorem vertexDeg_def (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V] (v : Γ.V) :
    vertexDeg Γ v = #{e : Γ.E | Γ.src e = v} := (rfl)

/-- Vertex degree expressed via outgoing plus incoming darts in an orientation `O`. -/
theorem card_src_eq_orientation_sum (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    {O : Set Γ.E} (hO : Γ.IsOrientation O) [Fintype O] (v : Γ.V) :
    vertexDeg Γ v = #{e : O | Γ.src e.1 = v} + #{e : O | Γ.tgt e.1 = v} := by
  classical
  let φ := dartEquivOrientationProdBool Γ hO
  have hbij : #{e : Γ.E | Γ.src e = v} = #{p : O × Bool | Γ.src (φ p) = v} := by
    refine Finset.card_bij (fun e _ => φ.symm e) (fun e he => by simpa using he)
      (fun _ _ _ _ h => φ.symm.injective h)
      (fun p hp => ⟨φ p, by simpa using hp, φ.symm_apply_apply p⟩)
  rw [vertexDeg_def, hbij, ← Fintype.card_subtype (fun p : O × Bool => Γ.src (φ p) = v),
    ← Fintype.card_subtype (fun e : O => Γ.src e.1 = v),
    ← Fintype.card_subtype (fun e : O => Γ.tgt e.1 = v), ← Fintype.card_sum]
  refine Fintype.card_congr
    { toFun := fun ⟨⟨e, b⟩, h⟩ => by
        cases b
        · exact Sum.inr ⟨e, by simpa [φ, dartEquivOrientationProdBool, Γ.src_rev] using h⟩
        · exact Sum.inl ⟨e, by simpa [φ, dartEquivOrientationProdBool] using h⟩
      invFun := by
        rintro (⟨e, h⟩ | ⟨e, h⟩)
        · exact ⟨(e, true), by simpa [φ, dartEquivOrientationProdBool] using h⟩
        · exact ⟨(e, false), by simpa [φ, dartEquivOrientationProdBool, Γ.src_rev] using h⟩
      left_inv := by rintro ⟨⟨_, _ | _⟩, _⟩ <;> rfl
      right_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl }

/-- The Serre vertex degree agrees with `Γ.toGraph.degree v`. -/
theorem vertexDeg_eq_toGraph_degree (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V] (v : Γ.V) :
    vertexDeg Γ v = Γ.toGraph.degree v := by
  classical
  let _ : Fintype Γ.Edge := inferInstance
  obtain ⟨O, hO⟩ := exists_isOrientation Γ
  let _ : Fintype O := Fintype.ofFinite O
  let _ : Fintype Γ.toGraph.edgeSet :=
    Fintype.ofEquiv Γ.Edge ⟨fun q => ⟨q, by simp⟩, fun q => q.1, fun _ => rfl, fun _ => rfl⟩
  let eqv : Γ.toGraph.edgeSet ≃ O :=
    ⟨fun q => (orientationEdgeEquiv Γ hO).symm q.1, fun e => ⟨Γ.edge e.1, by simp⟩,
      fun q => Subtype.ext (edge_orientationEdgeEquiv_symm Γ hO q.1),
      fun e => (orientationEdgeEquiv Γ hO).symm_apply_apply e⟩
  let o : Γ.toGraph.Orientation :=
    { tail := fun q => ⟨Γ.src (eqv q).1, by simp⟩
      head := fun q => ⟨Γ.tgt (eqv q).1, by simp⟩
      isLink := fun q => by
        rw [toGraph_isLink, ← edgeEnds_edge]
        exact congrArg Γ.edgeEnds (edge_orientationEdgeEquiv_symm Γ hO q.1).symm }
  have hout : o.outdegree ⟨v, by simp⟩ = #{e : O | Γ.src e.1 = v} := by
    rw [Graph.Orientation.outdegree_def]
    refine Finset.card_bij (fun q _ => eqv q) (fun q hq => by simpa [o, Subtype.ext_iff] using hq)
      (fun _ _ _ _ h => eqv.injective h)
      (fun e he => ⟨eqv.symm e, by simpa [o, eqv, Subtype.ext_iff] using he,
        eqv.apply_symm_apply e⟩)
  have hin : o.indegree ⟨v, by simp⟩ = #{e : O | Γ.tgt e.1 = v} := by
    rw [Graph.Orientation.indegree_def]
    refine Finset.card_bij (fun q _ => eqv q) (fun q hq => by simpa [o, Subtype.ext_iff] using hq)
      (fun _ _ _ _ h => eqv.injective h)
      (fun e he => ⟨eqv.symm e, by simpa [o, eqv, Subtype.ext_iff] using he,
        eqv.apply_symm_apply e⟩)
  rw [card_src_eq_orientation_sum Γ hO v, ← hout, ← hin, add_comm]
  exact o.indegree_add_outdegree_eq_degree ⟨v, by simp⟩

end Papers.arxiv_2502_02915
