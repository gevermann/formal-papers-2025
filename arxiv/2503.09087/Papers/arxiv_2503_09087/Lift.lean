module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "Shortest Circuits in Homology
   Classes of Graphs", arXiv:2503.09087, https://arxiv.org/abs/2503.09087. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Eulerian
public import Papers.arxiv_2503_09087.Metrics

import Mathlib.Tactic.Ring

/-!
# Partial Orientations, Graph Lifts, and Direction-Consistent Circuits

This module formalizes partial orientations `PartialOrient`, the induced partial orientation
`\mfrako(\alpha)` and support subgraph `supp(\alpha)` of a `1`-chain, connectivity and universality
(`IsConnected`, `IsUniversal`, `IsFlow`), directed out/in-degrees of `\alpha`, the lifted
multigraph `liftGraph` and digraph `liftDigraph` / `univLiftDigraph` (`D:lift`), and Lemma
`L:dcc` on minimal-length circuits in `C_G(\alpha, ‖\alpha‖)`.

## Main declarations

- `edgeInducedGraph`, `PartialOrient`, `PartialOrient.IsConnected`, `PartialOrient.IsUniversal`,
  `PartialOrient.outDarts`, `PartialOrient.inDarts`: partial orientations and support subgraphs.
- `suppEdges`, `suppGraph`, `alphaOrient`, `IsConnected`, `IsUniversal`, `IsFlow`: induced
  support, partial orientation `\mfrako(\alpha)`, and nowhere-zero flows (`D:lift`(i),(iv)).
- `alphaOutDeg`, `alphaInDeg`, `vertexDeg_eq_alphaOutDeg_sub_alphaInDeg`,
  `alphaOutDeg_eq_alphaInDeg_of_mem_H1`: out- and in-degrees of `\alpha` (`D:lift`(iii)).
- `LiftedEdge`, `liftGraph`, `liftDigraph`, `univLiftDigraph`, `liftOrient`, `card_liftedEdge`,
  `liftDigraph_isBalanced_iff`: parallel-edge graph/digraph lift (`D:lift`(ii)).
- `circuitSetOfClassLen_empty_of_lt`, `isAdmissible_alphaOrient_of_mem_circuitSetOfClassLen`,
  `isDirectionConsistent_of_mem_circuitSetOfClassLen`,
  `isConnected_of_nonempty_circuitSetOfClassLen`: minimal-length circuit properties (`L:dcc`).

## Source correspondence

- `DCC-arxiv.tex`, Section 2 (`L182--194`), `D:lift` (`L186--194`).
- `DCC-arxiv.tex`, Section 3, Lemma `L:dcc` (`L245--247`), and Algorithm `A:DCC` (`L276`).
-/

public section

open Set
open scoped BigOperators Graph

namespace Papers.arxiv_2503_09087

universe u v

/-! ### Edge-Induced Subgraphs and Partial Orientations -/

section PartialOrients

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- Edge-induced subgraph of `G` on `S ∩ E(G)` discarding all isolated vertices. -/
noncomputable def edgeInducedGraph (S : Set β) : Graph α β where
  vertexSet := {v | ∃ e ∈ S, G.Inc e v}
  IsLink e x y := e ∈ S ∧ G.IsLink e x y
  edgeSet := S ∩ E(G)
  isLink_symm _ _ := ⟨fun _ _ ⟨he, h⟩ ↦ ⟨he, h.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := G.eq_or_eq_of_isLink_of_isLink h1.2 h2.2
  edge_mem_iff_exists_isLink e := by
    constructor
    · rintro ⟨heS, heE⟩
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet heE
      exact ⟨x, y, heS, hxy⟩
    · rintro ⟨x, y, heS, hxy⟩
      exact ⟨heS, hxy.edge_mem⟩
  left_mem_of_isLink _ _ _ h := ⟨_, h.1, h.2.inc_left⟩

@[simp] theorem vertexSet_edgeInducedGraph (S : Set β) :
    V(edgeInducedGraph G S) = {v | ∃ e ∈ S, G.Inc e v} := by
  rw [edgeInducedGraph]

@[simp] theorem edgeSet_edgeInducedGraph (S : Set β) :
    E(edgeInducedGraph G S) = S ∩ E(G) := by
  rw [edgeInducedGraph]

@[simp] theorem edgeInducedGraph_isLink (S : Set β) (e : β) (x y : α) :
    (edgeInducedGraph G S).IsLink e x y ↔ e ∈ S ∧ G.IsLink e x y := by
  rw [edgeInducedGraph]

theorem edgeInducedGraph_inc (S : Set β) (e : β) (x : α) :
    (edgeInducedGraph G S).Inc e x ↔ e ∈ S ∧ G.Inc e x := by
  simp only [Graph.Inc, edgeInducedGraph_isLink]
  constructor
  · rintro ⟨y, he, h⟩; exact ⟨he, y, h⟩
  · rintro ⟨he, y, h⟩; exact ⟨y, he, h⟩

theorem edgeInducedGraph_le (S : Set β) : edgeInducedGraph G S ≤ G where
  vertexSet_mono := by
    rintro v ⟨e, _, hv⟩
    exact hv.vertex_mem
  isLink_mono _ _ _ h := h.2

theorem edgeInducedGraph_noIsolated (S : Set β) :
    NoIsolatedVertices (edgeInducedGraph G S) := by
  rw [noIsolatedVertices_def]
  intro v ⟨e, heS, hv⟩
  exact ⟨e, ((edgeInducedGraph G S).mem_incidenceSet v e).mpr
    ((edgeInducedGraph_inc G S e v).mpr ⟨heS, hv⟩)⟩

/-- Reachability inside `edgeInducedGraph G S` along any Serre walk whose darts have edges in
`S`. -/
theorem edgeInducedGraph_reachable_of_serrePath {S : Set β} {a b : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a b)
    (hp : ∀ d ∈ TauCeti.SerreGraph.Path.darts G.toSerreGraph p, d.1.1 ∈ S)
    (ha : a.1 ∈ V(edgeInducedGraph G S)) :
    (edgeInducedGraph G S).Reachable a.1 b.1 := by
  induction p with
  | nil => exact Graph.Reachable.refl ha
  | @cons x y q f ih =>
    have hq : ∀ d ∈ TauCeti.SerreGraph.Path.darts G.toSerreGraph q, d.1.1 ∈ S := fun d hd ↦
      hp d (by rw [TauCeti.SerreGraph.Path.darts_cons]; exact List.mem_append_left [f.1] hd)
    have hf : f.1.1.1 ∈ S :=
      hp f.1 (by rw [TauCeti.SerreGraph.Path.darts_cons]; simp)
    have hGlink : G.IsLink f.1.1.1 x.1 y.1 :=
      (G.toSerreGraph_isLink f.1 x y).mpr (.inl f.2)
    have hSlink : (edgeInducedGraph G S).IsLink f.1.1.1 x.1 y.1 :=
      (edgeInducedGraph_isLink G S f.1.1.1 x.1 y.1).mpr ⟨hf, hGlink⟩
    exact (ih hq).trans hSlink.reachable

/-- A partial orientation of `G` is an orientation of a subgraph `H ≤ G` with no isolated
vertices (`S:Prelim`, `L182--184`). -/
@[ext]
structure PartialOrient (G : Graph α β) where
  /-- Support subgraph `H ≤ G`. -/
  supp : Graph α β
  /-- `supp` is a subgraph of `G`. -/
  supp_le : supp ≤ G
  /-- `supp` has no isolated vertices. -/
  noIsolated : NoIsolatedVertices supp
  /-- Oriented darts of `G.toSerreGraph` supported on `E(supp)`. -/
  darts : Set G.toSerreGraph.E
  /-- Every dart in `darts` has underlying edge in `E(supp)`. -/
  darts_subset : ∀ d ∈ darts, d.1.1 ∈ E(supp)
  /-- Each edge in `E(supp)` receives exactly one of its two Serre orientations. -/
  darts_ori : ∀ d : G.toSerreGraph.E, d.1.1 ∈ E(supp) →
    (d ∈ darts ↔ G.toSerreGraph.rev d ∉ darts)

namespace PartialOrient

variable {G}

/-- A partial orientation is connected if its support subgraph is connected. -/
def IsConnected (o : PartialOrient G) : Prop :=
  o.supp.Connected

theorem isConnected_def (o : PartialOrient G) : o.IsConnected ↔ o.supp.Connected :=
  Iff.rfl

/-- A partial orientation is universal if its support is all of `G`. -/
def IsUniversal (o : PartialOrient G) : Prop :=
  o.supp = G

theorem isUniversal_def (o : PartialOrient G) : o.IsUniversal ↔ o.supp = G :=
  Iff.rfl

/-- A universal partial orientation defines a full Serre orientation of `G`. -/
theorem isOrientation_of_isUniversal {o : PartialOrient G} (ho : o.IsUniversal) :
    G.toSerreGraph.IsOrientation o.darts := by
  rw [TauCeti.SerreGraph.isOrientation_iff]
  intro d
  exact o.darts_ori d (by rw [ho]; exact d.1.2)

/-- Outgoing darts `Out_o(v)` of a partial orientation `o` at vertex `v` (`A:DCC`, `L276`). -/
def outDarts (o : PartialOrient G) (v : G.toSerreGraph.V) : Set G.toSerreGraph.E :=
  {d ∈ o.darts | G.toSerreGraph.src d = v}

/-- Incoming darts `In_o(v)` of a partial orientation `o` at vertex `v`. -/
def inDarts (o : PartialOrient G) (v : G.toSerreGraph.V) : Set G.toSerreGraph.E :=
  {d ∈ o.darts | G.toSerreGraph.tgt d = v}

@[simp] theorem mem_outDarts_iff (o : PartialOrient G) (v : G.toSerreGraph.V)
    (d : G.toSerreGraph.E) :
    d ∈ o.outDarts v ↔ d ∈ o.darts ∧ G.toSerreGraph.src d = v :=
  Iff.rfl

@[simp] theorem mem_inDarts_iff (o : PartialOrient G) (v : G.toSerreGraph.V)
    (d : G.toSerreGraph.E) :
    d ∈ o.inDarts v ↔ d ∈ o.darts ∧ G.toSerreGraph.tgt d = v :=
  Iff.rfl

end PartialOrient

end PartialOrients

/-! ### Support, Induced Partial Orientation, Connectivity, and Lifts (`D:lift`) -/

section ChainLifts

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- Underlying edge set of a `1`-chain `c`, consisting of edges with nonzero multiplicity. -/
def suppEdges (c : Chain1 G) : Set β :=
  {e | ∃ he : e ∈ E(G), c ⟨(⟨e, he⟩, true), rfl⟩ ≠ 0}

theorem mem_suppEdges_iff (c : Chain1 G) (e : β) :
    e ∈ suppEdges G c ↔ ∃ d : G.toSerreGraph.E, d.1.1 = e ∧ 0 < dartDeg G c d := by
  constructor
  · rintro ⟨he, hne⟩
    have hc : c ⟨(⟨e, he⟩, true), rfl⟩ ≠ 0 := hne
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · refine ⟨(⟨e, he⟩, false), rfl, ?_⟩
      change 0 < dartDeg G c (G.toSerreGraph.rev (⟨(⟨e, he⟩, true), rfl⟩ : canonOrient G).1)
      rw [dartDeg_rev, dartDeg_pos]
      omega
    · refine ⟨(⟨e, he⟩, true), rfl, ?_⟩
      change 0 < dartDeg G c (⟨(⟨e, he⟩, true), rfl⟩ : canonOrient G).1
      rw [dartDeg_pos]
      exact hgt
  · rintro ⟨⟨⟨e', he'⟩, b⟩, rfl, hpos⟩
    refine ⟨he', ?_⟩
    cases b
    · have h1 : (⟨e', he'⟩, false) =
          G.toSerreGraph.rev (⟨(⟨e', he'⟩, true), rfl⟩ : canonOrient G).1 := by
        simp
      rw [h1, dartDeg_rev, dartDeg_pos] at hpos
      intro h0
      rw [h0] at hpos
      omega
    · change 0 < dartDeg G c (⟨(⟨e', he'⟩, true), rfl⟩ : canonOrient G).1 at hpos
      rw [dartDeg_pos] at hpos
      exact hpos.ne'

theorem suppEdges_subset_edgeSet (c : Chain1 G) : suppEdges G c ⊆ E(G) :=
  fun _ ⟨he, _⟩ ↦ he

theorem suppEdges_nonempty_iff (c : Chain1 G) :
    (suppEdges G c).Nonempty ↔ c ≠ 0 := by
  constructor
  · rintro ⟨e, he, hne⟩ hc
    apply hne
    rw [hc]
    rfl
  · intro hc
    have hex : ∃ x : canonOrient G, c x ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hc (Finsupp.ext h0)
    obtain ⟨⟨⟨⟨e, he⟩, b⟩, hb⟩, hne⟩ := hex
    have hb' : b = true := hb
    subst hb'
    exact ⟨e, he, hne⟩

/-- Support subgraph `supp(α)` of a `1`-chain `α` (`D:lift`(i)). -/
noncomputable def suppGraph (c : Chain1 G) : Graph α β :=
  edgeInducedGraph G (suppEdges G c)

theorem suppGraph_le (c : Chain1 G) : suppGraph G c ≤ G :=
  edgeInducedGraph_le G (suppEdges G c)

theorem suppGraph_noIsolated (c : Chain1 G) : NoIsolatedVertices (suppGraph G c) :=
  edgeInducedGraph_noIsolated G (suppEdges G c)

@[simp] theorem edgeSet_suppGraph (c : Chain1 G) :
    E(suppGraph G c) = suppEdges G c := by
  rw [suppGraph, edgeSet_edgeInducedGraph, inter_eq_left.mpr (suppEdges_subset_edgeSet G c)]

@[simp] theorem vertexSet_suppGraph (c : Chain1 G) :
    V(suppGraph G c) = {v | ∃ e ∈ suppEdges G c, G.Inc e v} := by
  rw [suppGraph, vertexSet_edgeInducedGraph]

theorem vertexSet_suppGraph_nonempty_iff (c : Chain1 G) :
    V(suppGraph G c).Nonempty ↔ c ≠ 0 := by
  rw [← suppEdges_nonempty_iff G c]
  constructor
  · rintro ⟨v, e, he, _⟩; exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet (suppEdges_subset_edgeSet G c he)
    exact ⟨x, e, he, hxy.inc_left⟩

/-- Induced partial orientation `\mfrako(α)` of a `1`-chain `α` (`D:lift`(i)). -/
noncomputable def alphaOrient (c : Chain1 G) : PartialOrient G where
  supp := suppGraph G c
  supp_le := suppGraph_le G c
  noIsolated := suppGraph_noIsolated G c
  darts := {d : G.toSerreGraph.E | 0 < dartDeg G c d}
  darts_subset := by
    intro d hd
    rw [edgeSet_suppGraph, mem_suppEdges_iff]
    exact ⟨d, rfl, hd⟩
  darts_ori := by
    intro d hd
    rw [edgeSet_suppGraph, mem_suppEdges_iff] at hd
    obtain ⟨d₀, heq, hpos⟩ := hd
    have hc : dartDeg G c d ≠ 0 := by
      obtain ⟨e, b⟩ := d
      obtain ⟨e₀, b₀⟩ := d₀
      have hee : e = e₀ := Subtype.ext heq.symm
      subst hee
      cases b <;> cases b₀ <;>
        [exact hpos.ne';
         (rw [show (e, false) = G.toSerreGraph.rev (e, true) by simp, dartDeg_rev]; omega);
         (rw [show (e, true) = G.toSerreGraph.rev (e, false) by simp, dartDeg_rev]; omega);
         exact hpos.ne']
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, dartDeg_rev]
    omega

@[simp] theorem supp_alphaOrient (c : Chain1 G) :
    (alphaOrient G c).supp = suppGraph G c := by
  rw [alphaOrient]

@[simp] theorem mem_alphaOrient_darts_iff (c : Chain1 G) (d : G.toSerreGraph.E) :
    d ∈ (alphaOrient G c).darts ↔ 0 < dartDeg G c d := by
  rw [alphaOrient]; rfl

/-- A `1`-chain `α` is connected if `supp(α)` is a connected graph (`D:lift`(i)). -/
def IsConnected (c : Chain1 G) : Prop :=
  (suppGraph G c).Connected

theorem isConnected_def (c : Chain1 G) :
    IsConnected G c ↔ (suppGraph G c).Connected :=
  Iff.rfl

/-- A `1`-chain `α` is universal on `G` if `supp(α) = G` (`D:lift`(i)). -/
def IsUniversal (c : Chain1 G) : Prop :=
  suppGraph G c = G

theorem isUniversal_def (c : Chain1 G) :
    IsUniversal G c ↔ suppGraph G c = G :=
  Iff.rfl

theorem IsUniversal.noIsolated {c : Chain1 G} (hc : IsUniversal G c) :
    NoIsolatedVertices G := by
  rw [isUniversal_def] at hc
  rw [← hc]
  exact suppGraph_noIsolated G c

theorem IsUniversal.isOrientation {c : Chain1 G} (hc : IsUniversal G c) :
    G.toSerreGraph.IsOrientation (alphaOrient G c).darts := by
  rw [isUniversal_def] at hc
  exact (alphaOrient G c).isOrientation_of_isUniversal
    (by rw [PartialOrient.isUniversal_def, supp_alphaOrient]; exact hc)

theorem IsUniversal.edgeSet_eq {c : Chain1 G} (hc : IsUniversal G c) :
    suppEdges G c = E(G) := by
  rw [isUniversal_def] at hc
  rw [← edgeSet_suppGraph G c, hc]

theorem IsUniversal.dartDeg_ne_zero {c : Chain1 G} (hc : IsUniversal G c)
    (d : G.toSerreGraph.E) : dartDeg G c d ≠ 0 := by
  have hed : d.1.1 ∈ suppEdges G c := by rw [hc.edgeSet_eq]; exact d.1.2
  rw [mem_suppEdges_iff] at hed
  obtain ⟨d₀, heq, hpos⟩ := hed
  obtain ⟨e, b⟩ := d
  obtain ⟨e₀, b₀⟩ := d₀
  have hee : e = e₀ := Subtype.ext heq.symm
  subst hee
  cases b <;> cases b₀
  · exact hpos.ne'
  · rw [show (e, false) = G.toSerreGraph.rev (e, true) by simp, dartDeg_rev]; omega
  · rw [show (e, true) = G.toSerreGraph.rev (e, false) by simp, dartDeg_rev]; omega
  · exact hpos.ne'

/-- A `1`-chain `α` is a (nowhere-zero) flow on `G` if it is universal and in `H_1(G, ℤ)`
(`D:lift`(iv)). -/
def IsFlow (c : Chain1 G) : Prop :=
  IsUniversal G c ∧ c ∈ H1 G

@[simp] theorem isFlow_iff (c : Chain1 G) :
    IsFlow G c ↔ IsUniversal G c ∧ c ∈ H1 G :=
  Iff.rfl

/-- Out-degree `deg^+_α(v)` of `α` with respect to its induced partial orientation `\mfrako(α)`
(`D:lift`(iii)). -/
noncomputable def alphaOutDeg (c : Chain1 G) (v : G.toSerreGraph.V) : ℤ :=
  c.sum fun e val ↦
    @ite ℤ (0 < val ∧ G.toSerreGraph.src e.1 = v) (Classical.propDecidable _) val
      (@ite ℤ (val < 0 ∧ G.toSerreGraph.tgt e.1 = v) (Classical.propDecidable _) (-val) 0)

/-- In-degree `deg^-_α(v)` of `α` with respect to its induced partial orientation `\mfrako(α)`
(`D:lift`(iii)). -/
noncomputable def alphaInDeg (c : Chain1 G) (v : G.toSerreGraph.V) : ℤ :=
  c.sum fun e val ↦
    @ite ℤ (0 < val ∧ G.toSerreGraph.tgt e.1 = v) (Classical.propDecidable _) val
      (@ite ℤ (val < 0 ∧ G.toSerreGraph.src e.1 = v) (Classical.propDecidable _) (-val) 0)

theorem alphaOutDeg_def (c : Chain1 G) (v : G.toSerreGraph.V) :
    alphaOutDeg G c v = c.sum fun e val ↦
      @ite ℤ (0 < val ∧ G.toSerreGraph.src e.1 = v) (Classical.propDecidable _) val
        (@ite ℤ (val < 0 ∧ G.toSerreGraph.tgt e.1 = v) (Classical.propDecidable _) (-val) 0) := by
  rw [alphaOutDeg]

theorem alphaInDeg_def (c : Chain1 G) (v : G.toSerreGraph.V) :
    alphaInDeg G c v = c.sum fun e val ↦
      @ite ℤ (0 < val ∧ G.toSerreGraph.tgt e.1 = v) (Classical.propDecidable _) val
        (@ite ℤ (val < 0 ∧ G.toSerreGraph.src e.1 = v) (Classical.propDecidable _) (-val) 0) := by
  rw [alphaInDeg]

theorem alphaOutDeg_nonneg (c : Chain1 G) (v : G.toSerreGraph.V) :
    0 ≤ alphaOutDeg G c v := by
  classical
  rw [alphaOutDeg, Finsupp.sum]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  split_ifs <;> omega

theorem alphaInDeg_nonneg (c : Chain1 G) (v : G.toSerreGraph.V) :
    0 ≤ alphaInDeg G c v := by
  classical
  rw [alphaInDeg, Finsupp.sum]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  split_ifs <;> omega

theorem vertexDeg_eq_alphaOutDeg_sub_alphaInDeg (c : Chain1 G) (v : G.toSerreGraph.V) :
    vertexDeg G c v = alphaOutDeg G c v - alphaInDeg G c v := by
  classical
  have hO := canonOrient_isOrientation G
  have hdeg := vertexDeg_eq_orientOutDeg_sub_orientInDeg G (canonOrient G) hO c v
  rw [hdeg]
  let c' := chainEquivOrient G (canonOrient G) hO c
  have hc' : ∀ e : canonOrient G, c' e = c e := fun e ↦ by
    simp [c', chainEquivOrient_apply, dartDeg_pos]
  rw [orientOutDeg_def, orientInDeg_def]
  change (c'.sum fun d val ↦ if G.toSerreGraph.src d.1 = v then val else 0) -
      (c'.sum fun d val ↦ if G.toSerreGraph.tgt d.1 = v then val else 0) =
    alphaOutDeg G c v - alphaInDeg G c v
  have hsupp : c'.support = c.support := by
    ext e
    simp [Finsupp.mem_support_iff, hc']
  simp only [Finsupp.sum, alphaOutDeg, alphaInDeg, hsupp]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [hc' e]
  by_cases hs : G.toSerreGraph.src e.1 = v <;>
    by_cases ht : G.toSerreGraph.tgt e.1 = v <;>
    · split_ifs <;> simp_all <;> omega

theorem alphaOutDeg_eq_alphaInDeg_of_mem_H1 {c : Chain1 G} (hc : c ∈ H1 G)
    (v : G.toSerreGraph.V) :
    alphaOutDeg G c v = alphaInDeg G c v := by
  have hv : vertexDeg G c v = 0 := (mem_H1_iff G c).mp hc v
  rw [vertexDeg_eq_alphaOutDeg_sub_alphaInDeg] at hv
  omega

theorem alphaOutDeg_add_alphaInDeg_pos_of_mem_vertexSet {c : Chain1 G}
    {v : G.toSerreGraph.V} (hv : v.1 ∈ V(suppGraph G c)) :
    0 < alphaOutDeg G c v + alphaInDeg G c v := by
  classical
  rw [vertexSet_suppGraph] at hv
  obtain ⟨e, ⟨heE, hce⟩, hinc⟩ := hv
  let ce : canonOrient G := ⟨(⟨e, heE⟩, true), rfl⟩
  have hceS : ce ∈ c.support := Finsupp.mem_support_iff.mpr hce
  have hst : G.toSerreGraph.src ce.1 = v ∨ G.toSerreGraph.tgt ce.1 = v := by
    obtain ⟨y, hy⟩ := hinc
    rcases (G.toSerreGraph_isLink ce.1 v ⟨y, hy.right_mem⟩).mp hy with ⟨hs, _⟩ | ⟨_, ht⟩
    · exact Or.inl hs
    · exact Or.inr ht
  have hterm : 0 <
      (@ite ℤ (0 < c ce ∧ G.toSerreGraph.src ce.1 = v) (Classical.propDecidable _) (c ce)
        (@ite ℤ (c ce < 0 ∧ G.toSerreGraph.tgt ce.1 = v) (Classical.propDecidable _)
          (-c ce) 0)) +
      (@ite ℤ (0 < c ce ∧ G.toSerreGraph.tgt ce.1 = v) (Classical.propDecidable _) (c ce)
        (@ite ℤ (c ce < 0 ∧ G.toSerreGraph.src ce.1 = v) (Classical.propDecidable _)
          (-c ce) 0)) := by
    rcases hst with hs | ht <;> rcases lt_or_gt_of_ne hce with hlt | hgt <;>
      · split_ifs <;> simp_all <;> omega
  have hnonneg : ∀ x ∈ c.support, 0 ≤
      (@ite ℤ (0 < c x ∧ G.toSerreGraph.src x.1 = v) (Classical.propDecidable _) (c x)
        (@ite ℤ (c x < 0 ∧ G.toSerreGraph.tgt x.1 = v) (Classical.propDecidable _)
          (-c x) 0)) +
      (@ite ℤ (0 < c x ∧ G.toSerreGraph.tgt x.1 = v) (Classical.propDecidable _) (c x)
        (@ite ℤ (c x < 0 ∧ G.toSerreGraph.src x.1 = v) (Classical.propDecidable _)
          (-c x) 0)) := by
    intro x _
    split_ifs <;> omega
  rw [alphaOutDeg, alphaInDeg, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun x hx ↦ hnonneg x hx) hceS)

theorem alphaOutDeg_pos_of_mem_H1 {c : Chain1 G} (hc : c ∈ H1 G)
    {v : G.toSerreGraph.V} (hv : v.1 ∈ V(suppGraph G c)) :
    0 < alphaOutDeg G c v := by
  have hsum := alphaOutDeg_add_alphaInDeg_pos_of_mem_vertexSet G hv
  rw [← alphaOutDeg_eq_alphaInDeg_of_mem_H1 G hc v] at hsum
  omega

theorem outDarts_alphaOrient_nonempty_of_mem_H1 {c : Chain1 G} (hc : c ∈ H1 G)
    {v : G.toSerreGraph.V} (hv : v.1 ∈ V(suppGraph G c)) :
    ((alphaOrient G c).outDarts v).Nonempty := by
  classical
  have hpos := alphaOutDeg_pos_of_mem_H1 G hc hv
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hzero : alphaOutDeg G c v = 0 := by
    rw [alphaOutDeg, Finsupp.sum]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    split_ifs with h1 h2
    · have hd : e.1 ∈ (alphaOrient G c).outDarts v :=
        ⟨by rw [mem_alphaOrient_darts_iff, dartDeg_pos]; exact h1.1, h1.2⟩
      rw [hemp] at hd
      exact absurd hd (Set.notMem_empty _)
    · have hd : G.toSerreGraph.rev e.1 ∈ (alphaOrient G c).outDarts v :=
        ⟨by rw [mem_alphaOrient_darts_iff, dartDeg_rev, dartDeg_pos]; omega,
          by rw [TauCeti.SerreGraph.src_rev]; exact h2.2⟩
      rw [hemp] at hd
      exact absurd hd (Set.notMem_empty _)
    · rfl
  omega

/-- Parallel edges in the lifted multigraph `\widetilde{G(α)}` (`D:lift`(ii)). -/
@[ext]
structure LiftedEdge (G : Graph α β) (c : Chain1 G) where
  /-- Underlying positively oriented dart in `\mfrako(α)`. -/
  dart : G.toSerreGraph.E
  /-- Positivity certificate `0 < deg_α(dart)`. -/
  pos : 0 < dartDeg G c dart
  /-- Parallel copy index `0 ≤ copy < deg_α(dart)`. -/
  copy : Fin (dartDeg G c dart).toNat

private noncomputable def liftEdgeToSigma (c : Chain1 G) (l : LiftedEdge G c) :
    Σ e : c.support, Fin (c e.1).natAbs :=
  if h : l.dart.2 = true then
    let e : canonOrient G := ⟨l.dart, h⟩
    have hpos : 0 < c e := by
      rw [← dartDeg_pos G c e]
      exact l.pos
    ⟨⟨e, Finsupp.mem_support_iff.mpr hpos.ne'⟩,
     ⟨l.copy.1, by
       have hl : l.copy.1 < (c e).toNat :=
         l.copy.isLt.trans_eq (congrArg Int.toNat (dartDeg_pos G c e))
       dsimp only
       omega⟩⟩
  else
    let e : canonOrient G := ⟨G.toSerreGraph.rev l.dart,
      by simp [Bool.eq_false_of_not_eq_true h]⟩
    have hce : c e = -dartDeg G c l.dart := by
      rw [← dartDeg_pos G c e, dartDeg_rev]
    have hpos := l.pos
    have hl : l.copy.1 < (dartDeg G c l.dart).toNat := l.copy.isLt
    ⟨⟨e, Finsupp.mem_support_iff.mpr (by omega)⟩,
     ⟨l.copy.1, by dsimp only; omega⟩⟩

private noncomputable def sigmaToLiftEdge (c : Chain1 G)
    (s : Σ e : c.support, Fin (c e.1).natAbs) : LiftedEdge G c :=
  if h : 0 < c s.1.1 then
    { dart := s.1.1.1
      pos := by rw [dartDeg_pos]; exact h
      copy := ⟨s.2.1, by
        have hs := s.2.isLt
        rw [dartDeg_pos]
        omega⟩ }
  else
    have hneg : c s.1.1 < 0 := by
      have hne := Finsupp.mem_support_iff.mp s.1.2
      omega
    { dart := G.toSerreGraph.rev s.1.1.1
      pos := by rw [dartDeg_rev, dartDeg_pos]; omega
      copy := ⟨s.2.1, by
        have hs := s.2.isLt
        rw [dartDeg_rev, dartDeg_pos]
        omega⟩ }

private theorem liftEdgeToSigma_pos {c : Chain1 G} (l : LiftedEdge G c)
    (h : l.dart.2 = true) :
    (liftEdgeToSigma G c l).1.1 = ⟨l.dart, h⟩ ∧
      (liftEdgeToSigma G c l).2.1 = l.copy.1 := by
  dsimp only [liftEdgeToSigma]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact ⟨rfl, rfl⟩

private theorem liftEdgeToSigma_neg {c : Chain1 G} (l : LiftedEdge G c)
    (h : l.dart.2 = false) :
    (liftEdgeToSigma G c l).1.1 = ⟨G.toSerreGraph.rev l.dart, by simp [h]⟩ ∧
      (liftEdgeToSigma G c l).2.1 = l.copy.1 := by
  dsimp only [liftEdgeToSigma]
  rw [dite_eq_right_of_eq_false (eq_false (by simp [h]))]
  exact ⟨rfl, rfl⟩

private theorem sigmaToLiftEdge_pos {c : Chain1 G}
    (s : Σ e : c.support, Fin (c e.1).natAbs) (h : 0 < c s.1.1) :
    (sigmaToLiftEdge G c s).dart = s.1.1.1 ∧
      (sigmaToLiftEdge G c s).copy.1 = s.2.1 := by
  dsimp only [sigmaToLiftEdge]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact ⟨rfl, rfl⟩

private theorem sigmaToLiftEdge_neg {c : Chain1 G}
    (s : Σ e : c.support, Fin (c e.1).natAbs) (h : ¬ 0 < c s.1.1) :
    (sigmaToLiftEdge G c s).dart = G.toSerreGraph.rev s.1.1.1 ∧
      (sigmaToLiftEdge G c s).copy.1 = s.2.1 := by
  dsimp only [sigmaToLiftEdge]
  rw [dite_eq_right_of_eq_false (eq_false h)]
  exact ⟨rfl, rfl⟩

private theorem liftedEdge_ext {c : Chain1 G} {a b : LiftedEdge G c}
    (hd : a.dart = b.dart) (hc : a.copy.1 = b.copy.1) : a = b := by
  obtain ⟨da, pa, ka⟩ := a
  obtain ⟨db, pb, kb⟩ := b
  dsimp only at hd hc
  subst hd
  exact congrArg (LiftedEdge.mk da pa) (Fin.ext hc)

private theorem sigmaEdge_ext {c : Chain1 G}
    {a b : Σ e : c.support, Fin (c e.1).natAbs}
    (h1 : a.1.1.1 = b.1.1.1) (h2 : a.2.1 = b.2.1) : a = b := by
  obtain ⟨⟨⟨ea, ha⟩, ma⟩, ka⟩ := a
  obtain ⟨⟨⟨eb, hb⟩, mb⟩, kb⟩ := b
  dsimp only at h1 h2
  subst h1
  exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))

private noncomputable def liftedEdgeEquivSigma (c : Chain1 G) :
    LiftedEdge G c ≃ Σ e : c.support, Fin (c e.1).natAbs where
  toFun := liftEdgeToSigma G c
  invFun := sigmaToLiftEdge G c
  left_inv l := by
    obtain ⟨⟨e, b⟩, hpos, k⟩ := l
    cases b
    · obtain ⟨hfst, hsnd⟩ := liftEdgeToSigma_neg G ⟨(e, false), hpos, k⟩ rfl
      have hlt : c (liftEdgeToSigma G c ⟨(e, false), hpos, k⟩).1.1 < 0 := by
        rw [hfst]
        have hp := hpos
        rw [show (e, false) = G.toSerreGraph.rev
            (⟨(e, true), rfl⟩ : canonOrient G).1 by simp,
          dartDeg_rev, dartDeg_pos] at hp
        simpa using hp
      obtain ⟨hd, hc⟩ := sigmaToLiftEdge_neg G _ hlt.not_gt
      exact liftedEdge_ext G (by rw [hd, hfst]; simp) (hc.trans hsnd)
    · obtain ⟨hfst, hsnd⟩ := liftEdgeToSigma_pos G ⟨(e, true), hpos, k⟩ rfl
      have hgt : 0 < c (liftEdgeToSigma G c ⟨(e, true), hpos, k⟩).1.1 := by
        rw [hfst]
        change 0 < dartDeg G c (⟨(e, true), rfl⟩ : canonOrient G).1 at hpos
        rw [dartDeg_pos] at hpos
        exact hpos
      obtain ⟨hd, hc⟩ := sigmaToLiftEdge_pos G _ hgt
      exact liftedEdge_ext G (by rw [hd, hfst]) (hc.trans hsnd)
  right_inv s := by
    obtain ⟨⟨⟨⟨e, b⟩, hb⟩, hmem⟩, k⟩ := s
    have hb' : b = true := hb
    subst hb'
    by_cases h : 0 < c ⟨(e, true), hb⟩
    · obtain ⟨hd, hc⟩ := sigmaToLiftEdge_pos G ⟨⟨⟨(e, true), hb⟩, hmem⟩, k⟩ h
      obtain ⟨hfst, hsnd⟩ := liftEdgeToSigma_pos G _ (by rw [hd])
      exact sigmaEdge_ext G ((congrArg Subtype.val hfst).trans hd) (hsnd.trans hc)
    · obtain ⟨hd, hc⟩ := sigmaToLiftEdge_neg G ⟨⟨⟨(e, true), hb⟩, hmem⟩, k⟩ h
      obtain ⟨hfst, hsnd⟩ := liftEdgeToSigma_neg G _ (by rw [hd]; exact rfl)
      exact sigmaEdge_ext G
        ((congrArg Subtype.val hfst).trans (by dsimp only; rw [hd]; simp)) (hsnd.trans hc)

private theorem liftedEdgeEquivSigma_fst_pos {c : Chain1 G} (l : LiftedEdge G c)
    (h : l.dart.2 = true) :
    (liftedEdgeEquivSigma G c l).1.1 = ⟨l.dart, h⟩ :=
  (liftEdgeToSigma_pos G l h).1

private theorem liftedEdgeEquivSigma_fst_neg {c : Chain1 G} (l : LiftedEdge G c)
    (h : l.dart.2 = false) :
    (liftedEdgeEquivSigma G c l).1.1 =
      ⟨G.toSerreGraph.rev l.dart, by simp [h]⟩ :=
  (liftEdgeToSigma_neg G l h).1

private theorem liftedEdgeEquivSigma_symm_dart_pos {c : Chain1 G}
    (s : Σ e : c.support, Fin (c e.1).natAbs) (h : 0 < c s.1.1) :
    ((liftedEdgeEquivSigma G c).symm s).dart = s.1.1.1 :=
  (sigmaToLiftEdge_pos G s h).1

private theorem liftedEdgeEquivSigma_symm_dart_neg {c : Chain1 G}
    (s : Σ e : c.support, Fin (c e.1).natAbs) (h : c s.1.1 < 0) :
    ((liftedEdgeEquivSigma G c).symm s).dart = G.toSerreGraph.rev s.1.1.1 :=
  (sigmaToLiftEdge_neg G s h.not_gt).1

noncomputable instance instFiniteLiftedEdge (c : Chain1 G) : Finite (LiftedEdge G c) :=
  Finite.of_equiv _ (liftedEdgeEquivSigma G c).symm

noncomputable instance instFintypeLiftedEdge (c : Chain1 G) : Fintype (LiftedEdge G c) := by
  classical
  exact Fintype.ofFinite (LiftedEdge G c)

/-- Total number of parallel edges in `\widetilde{G(α)}` equals `‖α‖` (`D:lift`(ii)). -/
theorem card_liftedEdge (c : Chain1 G) :
    Fintype.card (LiftedEdge G c) = edgeNorm G c := by
  classical
  rw [Fintype.card_congr (liftedEdgeEquivSigma G c), Fintype.card_sigma]
  simp only [Fintype.card_fin, edgeNorm_def, Finsupp.sum]
  exact Finset.sum_coe_sort c.support (fun e ↦ (c e).natAbs)

/-- Lifted undirected multigraph `\widetilde{G(α)}` (`D:lift`(ii)). -/
noncomputable def liftGraph (c : Chain1 G) : Graph α (LiftedEdge G c) where
  vertexSet := V(suppGraph G c)
  IsLink l x y :=
    ((G.toSerreGraph.src l.dart).1 = x ∧ (G.toSerreGraph.tgt l.dart).1 = y) ∨
      ((G.toSerreGraph.src l.dart).1 = y ∧ (G.toSerreGraph.tgt l.dart).1 = x)
  edgeSet := Set.univ
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink l _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl h3
    · exact Or.inr h3
    · exact Or.inr h4
    · exact Or.inl h4
  edge_mem_iff_exists_isLink l := by
    simp only [Set.mem_univ, true_iff]
    exact ⟨(G.toSerreGraph.src l.dart).1, (G.toSerreGraph.tgt l.dart).1, Or.inl ⟨rfl, rfl⟩⟩
  left_mem_of_isLink l x _ h := by
    have he : l.dart.1.1 ∈ suppEdges G c :=
      (mem_suppEdges_iff G c l.dart.1.1).mpr ⟨l.dart, rfl, l.pos⟩
    have hlink : G.IsLink l.dart.1.1 (G.toSerreGraph.src l.dart).1
        (G.toSerreGraph.tgt l.dart).1 :=
      (G.toSerreGraph_isLink l.dart _ _).mpr (.inl ⟨rfl, rfl⟩)
    rw [vertexSet_suppGraph]
    rcases h with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact ⟨l.dart.1.1, he, hlink.inc_left⟩
    · exact ⟨l.dart.1.1, he, hlink.inc_right⟩

@[simp] theorem vertexSet_liftGraph (c : Chain1 G) :
    V(liftGraph G c) = V(suppGraph G c) := by
  rw [liftGraph]

@[simp] theorem edgeSet_liftGraph (c : Chain1 G) :
    E(liftGraph G c) = Set.univ := by
  rw [liftGraph]

@[simp] theorem liftGraph_isLink (c : Chain1 G) (l : LiftedEdge G c) (x y : α) :
    (liftGraph G c).IsLink l x y ↔
      ((G.toSerreGraph.src l.dart).1 = x ∧ (G.toSerreGraph.tgt l.dart).1 = y) ∨
        ((G.toSerreGraph.src l.dart).1 = y ∧ (G.toSerreGraph.tgt l.dart).1 = x) := by
  rw [liftGraph]

/-- Lifted Eulerian-candidate directed multigraph `\widetilde{G(α)}_{\widetilde{\mfrako(α)}}`
on vertex set `V(supp(α))` (`D:lift`(ii)). -/
noncomputable def liftDigraph (c : Chain1 G) :
    DirectedMultigraph V(suppGraph G c) (LiftedEdge G c) where
  src l := ⟨(G.toSerreGraph.src l.dart).1, by
    have he : l.dart.1.1 ∈ suppEdges G c :=
      (mem_suppEdges_iff G c l.dart.1.1).mpr ⟨l.dart, rfl, l.pos⟩
    have hlink : G.IsLink l.dart.1.1 (G.toSerreGraph.src l.dart).1
        (G.toSerreGraph.tgt l.dart).1 :=
      (G.toSerreGraph_isLink l.dart _ _).mpr (.inl ⟨rfl, rfl⟩)
    rw [vertexSet_suppGraph]
    exact ⟨l.dart.1.1, he, hlink.inc_left⟩⟩
  tgt l := ⟨(G.toSerreGraph.tgt l.dart).1, by
    have he : l.dart.1.1 ∈ suppEdges G c :=
      (mem_suppEdges_iff G c l.dart.1.1).mpr ⟨l.dart, rfl, l.pos⟩
    have hlink : G.IsLink l.dart.1.1 (G.toSerreGraph.src l.dart).1
        (G.toSerreGraph.tgt l.dart).1 :=
      (G.toSerreGraph_isLink l.dart _ _).mpr (.inl ⟨rfl, rfl⟩)
    rw [vertexSet_suppGraph]
    exact ⟨l.dart.1.1, he, hlink.inc_right⟩⟩

@[simp] theorem liftDigraph_src_val (c : Chain1 G) (l : LiftedEdge G c) :
    ((liftDigraph G c).src l).1 = (G.toSerreGraph.src l.dart).1 := by
  rw [liftDigraph]

@[simp] theorem liftDigraph_tgt_val (c : Chain1 G) (l : LiftedEdge G c) :
    ((liftDigraph G c).tgt l).1 = (G.toSerreGraph.tgt l.dart).1 := by
  rw [liftDigraph]

/-- Lifted directed multigraph indexed directly by `V(G)` (matching `L_α(G)` when `α` is
universal). -/
noncomputable def univLiftDigraph (c : Chain1 G) :
    DirectedMultigraph G.toSerreGraph.V (LiftedEdge G c) where
  src l := G.toSerreGraph.src l.dart
  tgt l := G.toSerreGraph.tgt l.dart

@[simp] theorem univLiftDigraph_src (c : Chain1 G) (l : LiftedEdge G c) :
    (univLiftDigraph G c).src l = G.toSerreGraph.src l.dart := by
  rw [univLiftDigraph]

@[simp] theorem univLiftDigraph_tgt (c : Chain1 G) (l : LiftedEdge G c) :
    (univLiftDigraph G c).tgt l = G.toSerreGraph.tgt l.dart := by
  rw [univLiftDigraph]

/-- Lifted orientation `\widetilde{\mfrako(α)}` on `\widetilde{G(α)}` (`D:lift`(ii)). -/
def liftOrient (c : Chain1 G) : Set (liftGraph G c).toSerreGraph.E :=
  {d : (liftGraph G c).toSerreGraph.E |
    ((liftGraph G c).toSerreGraph.src d).1 = ((liftDigraph G c).src d.1.1).1 ∧
      ((liftGraph G c).toSerreGraph.tgt d).1 = ((liftDigraph G c).tgt d.1.1).1 ∧
      (((liftDigraph G c).src d.1.1).1 = ((liftDigraph G c).tgt d.1.1).1 → d.2 = true)}

@[simp] theorem mem_liftOrient_iff (c : Chain1 G) (d : (liftGraph G c).toSerreGraph.E) :
    d ∈ liftOrient G c ↔
      ((liftGraph G c).toSerreGraph.src d).1 = ((liftDigraph G c).src d.1.1).1 ∧
        ((liftGraph G c).toSerreGraph.tgt d).1 = ((liftDigraph G c).tgt d.1.1).1 ∧
        (((liftDigraph G c).src d.1.1).1 = ((liftDigraph G c).tgt d.1.1).1 → d.2 = true) := by
  rw [liftOrient]; rfl

theorem liftOrient_isOrientation (c : Chain1 G) :
    (liftGraph G c).toSerreGraph.IsOrientation (liftOrient G c) := by
  rw [TauCeti.SerreGraph.isOrientation_iff]
  intro ⟨⟨l, hl⟩, b⟩
  let u : (liftGraph G c).toSerreGraph.V :=
    ⟨((liftDigraph G c).src l).1, by rw [vertexSet_liftGraph]; exact ((liftDigraph G c).src l).2⟩
  let v : (liftGraph G c).toSerreGraph.V :=
    ⟨((liftDigraph G c).tgt l).1, by rw [vertexSet_liftGraph]; exact ((liftDigraph G c).tgt l).2⟩
  have hlink : (liftGraph G c).IsLink l u.1 v.1 :=
    (liftGraph_isLink G c l u.1 v.1).mpr (.inl ⟨rfl, rfl⟩)
  have hst := ((liftGraph G c).toSerreGraph_isLink (⟨l, hl⟩, true) u v).mp hlink
  have hfalse_eq : ((⟨l, hl⟩, false) : (liftGraph G c).toSerreGraph.E) =
      (liftGraph G c).toSerreGraph.rev (⟨l, hl⟩, true) := by
    rw [Graph.toSerreGraph_rev]
    rfl
  have hsrcF : (liftGraph G c).toSerreGraph.src (⟨l, hl⟩, false) =
      (liftGraph G c).toSerreGraph.tgt (⟨l, hl⟩, true) := by
    rw [hfalse_eq, TauCeti.SerreGraph.src_rev]
  have htgtF : (liftGraph G c).toSerreGraph.tgt (⟨l, hl⟩, false) =
      (liftGraph G c).toSerreGraph.src (⟨l, hl⟩, true) := by
    rw [hfalse_eq, TauCeti.SerreGraph.tgt_rev]
  rcases hst with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · have hs1 : ((liftGraph G c).toSerreGraph.src (⟨l, hl⟩, true)).1 =
        ((liftDigraph G c).src l).1 := congrArg Subtype.val hs
    have ht1 : ((liftGraph G c).toSerreGraph.tgt (⟨l, hl⟩, true)).1 =
        ((liftDigraph G c).tgt l).1 := congrArg Subtype.val ht
    have hsF1 : ((liftGraph G c).toSerreGraph.src (⟨l, hl⟩, false)).1 =
        ((liftDigraph G c).tgt l).1 := by rw [hsrcF, ht1]
    have htF1 : ((liftGraph G c).toSerreGraph.tgt (⟨l, hl⟩, false)).1 =
        ((liftDigraph G c).src l).1 := by rw [htgtF, hs1]
    have hT : (⟨l, hl⟩, true) ∈ liftOrient G c := by
      rw [mem_liftOrient_iff]
      exact ⟨hs1, ht1, fun _ ↦ rfl⟩
    by_cases hloop : ((liftDigraph G c).src l).1 = ((liftDigraph G c).tgt l).1
    · have hF : (⟨l, hl⟩, false) ∉ liftOrient G c := by
        rw [mem_liftOrient_iff]
        intro h
        exact Bool.false_ne_true (h.2.2 hloop)
      cases b
      · rw [Graph.toSerreGraph_rev, Bool.not_false]
        exact ⟨fun h ↦ absurd h hF, fun h ↦ absurd hT h⟩
      · rw [Graph.toSerreGraph_rev, Bool.not_true]
        exact ⟨fun _ ↦ hF, fun _ ↦ hT⟩
    · have hF : (⟨l, hl⟩, false) ∉ liftOrient G c := by
        rw [mem_liftOrient_iff]
        intro h
        dsimp only at h
        exact hloop (hsF1.symm.trans h.1).symm
      cases b
      · rw [Graph.toSerreGraph_rev, Bool.not_false]
        exact ⟨fun h ↦ absurd h hF, fun h ↦ absurd hT h⟩
      · rw [Graph.toSerreGraph_rev, Bool.not_true]
        exact ⟨fun _ ↦ hF, fun _ ↦ hT⟩
  · have hs1 : ((liftGraph G c).toSerreGraph.src (⟨l, hl⟩, true)).1 =
        ((liftDigraph G c).tgt l).1 := congrArg Subtype.val hs
    have ht1 : ((liftGraph G c).toSerreGraph.tgt (⟨l, hl⟩, true)).1 =
        ((liftDigraph G c).src l).1 := congrArg Subtype.val ht
    have hsF1 : ((liftGraph G c).toSerreGraph.src (⟨l, hl⟩, false)).1 =
        ((liftDigraph G c).src l).1 := by rw [hsrcF, ht1]
    have htF1 : ((liftGraph G c).toSerreGraph.tgt (⟨l, hl⟩, false)).1 =
        ((liftDigraph G c).tgt l).1 := by rw [htgtF, hs1]
    by_cases hloop : ((liftDigraph G c).src l).1 = ((liftDigraph G c).tgt l).1
    · have hT : (⟨l, hl⟩, true) ∈ liftOrient G c := by
        rw [mem_liftOrient_iff]
        exact ⟨hs1.trans hloop.symm, ht1.trans hloop, fun _ ↦ rfl⟩
      have hF : (⟨l, hl⟩, false) ∉ liftOrient G c := by
        rw [mem_liftOrient_iff]
        intro h
        exact Bool.false_ne_true (h.2.2 hloop)
      cases b
      · rw [Graph.toSerreGraph_rev, Bool.not_false]
        exact ⟨fun h ↦ absurd h hF, fun h ↦ absurd hT h⟩
      · rw [Graph.toSerreGraph_rev, Bool.not_true]
        exact ⟨fun _ ↦ hF, fun _ ↦ hT⟩
    · have hT : (⟨l, hl⟩, true) ∉ liftOrient G c := by
        rw [mem_liftOrient_iff]
        intro h
        dsimp only at h
        exact hloop (hs1.symm.trans h.1).symm
      have hF : (⟨l, hl⟩, false) ∈ liftOrient G c := by
        rw [mem_liftOrient_iff]
        exact ⟨hsF1, htF1, fun h ↦ absurd h hloop⟩
      cases b
      · rw [Graph.toSerreGraph_rev, Bool.not_false]
        exact ⟨fun _ ↦ hT, fun _ ↦ hF⟩
      · rw [Graph.toSerreGraph_rev, Bool.not_true]
        exact ⟨fun h ↦ absurd h hT, fun h ↦ absurd hF h⟩

private def outEdgePred (c : Chain1 G) (v : G.toSerreGraph.V) (e : canonOrient G) : Prop :=
  (0 < c e ∧ G.toSerreGraph.src e.1 = v) ∨ (c e < 0 ∧ G.toSerreGraph.tgt e.1 = v)

private noncomputable def outEdgeEquiv (c : Chain1 G) (v : G.toSerreGraph.V) :
    {l : LiftedEdge G c // (univLiftDigraph G c).src l = v} ≃
      Σ e : {e : c.support // outEdgePred G c v e.1}, Fin (c e.1.1).natAbs where
  toFun p := by
    obtain ⟨⟨⟨e, b⟩, hpos, k⟩, hl⟩ := p
    have hsrc : G.toSerreGraph.src (e, b) = v := hl
    let l : LiftedEdge G c := ⟨(e, b), hpos, k⟩
    let s := liftedEdgeEquivSigma G c l
    refine ⟨⟨s.1, ?_⟩, s.2⟩
    cases b
    · have hlt : c ⟨(e, true), rfl⟩ < 0 := by
        have hp := hpos
        rw [show (e, false) = G.toSerreGraph.rev
            (⟨(e, true), rfl⟩ : canonOrient G).1 by simp,
          dartDeg_rev, dartDeg_pos] at hp
        omega
      have htgt : G.toSerreGraph.tgt (e, true) = v := by
        rw [← hsrc, show (e, false) = G.toSerreGraph.rev (e, true) from rfl,
          TauCeti.SerreGraph.src_rev]
      have hs1 : s.1.1 = ⟨(e, true), rfl⟩ := by
        rw [liftedEdgeEquivSigma_fst_neg G l rfl]
        apply Subtype.ext
        simp [l]
      rw [outEdgePred, hs1]
      exact Or.inr ⟨hlt, htgt⟩
    · have hgt : 0 < c ⟨(e, true), rfl⟩ := by
        change 0 < dartDeg G c (⟨(e, true), rfl⟩ : canonOrient G).1 at hpos
        rw [dartDeg_pos] at hpos
        exact hpos
      have hs1 : s.1.1 = ⟨(e, true), rfl⟩ := liftedEdgeEquivSigma_fst_pos G l rfl
      rw [outEdgePred, hs1]
      exact Or.inl ⟨hgt, hsrc⟩
  invFun q :=
    ⟨(liftedEdgeEquivSigma G c).symm ⟨q.1.1, q.2⟩, by
      rw [univLiftDigraph_src]
      rcases q.1.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [liftedEdgeEquivSigma_symm_dart_pos G _ h1]
        exact h2
      · rw [liftedEdgeEquivSigma_symm_dart_neg G _ h1, TauCeti.SerreGraph.src_rev]
        exact h2⟩
  left_inv p := by
    apply Subtype.ext
    exact (liftedEdgeEquivSigma G c).left_inv p.1
  right_inv q := by
    have h := (liftedEdgeEquivSigma G c).right_inv ⟨q.1.1, q.2⟩
    apply Sigma.ext
    · apply Subtype.ext
      exact congrArg Sigma.fst h
    · exact (Sigma.ext_iff.mp h).2

private def inEdgePred (c : Chain1 G) (v : G.toSerreGraph.V) (e : canonOrient G) : Prop :=
  (0 < c e ∧ G.toSerreGraph.tgt e.1 = v) ∨ (c e < 0 ∧ G.toSerreGraph.src e.1 = v)

private noncomputable def inEdgeEquiv (c : Chain1 G) (v : G.toSerreGraph.V) :
    {l : LiftedEdge G c // (univLiftDigraph G c).tgt l = v} ≃
      Σ e : {e : c.support // inEdgePred G c v e.1}, Fin (c e.1.1).natAbs where
  toFun p := by
    obtain ⟨⟨⟨e, b⟩, hpos, k⟩, hl⟩ := p
    have htgt : G.toSerreGraph.tgt (e, b) = v := hl
    let l : LiftedEdge G c := ⟨(e, b), hpos, k⟩
    let s := liftedEdgeEquivSigma G c l
    refine ⟨⟨s.1, ?_⟩, s.2⟩
    cases b
    · have hlt : c ⟨(e, true), rfl⟩ < 0 := by
        have hp := hpos
        rw [show (e, false) = G.toSerreGraph.rev
            (⟨(e, true), rfl⟩ : canonOrient G).1 by simp,
          dartDeg_rev, dartDeg_pos] at hp
        omega
      have hsrc : G.toSerreGraph.src (e, true) = v := by
        rw [← htgt, show (e, false) = G.toSerreGraph.rev (e, true) from rfl,
          TauCeti.SerreGraph.tgt_rev]
      have hs1 : s.1.1 = ⟨(e, true), rfl⟩ := by
        rw [liftedEdgeEquivSigma_fst_neg G l rfl]
        apply Subtype.ext
        simp [l]
      rw [inEdgePred, hs1]
      exact Or.inr ⟨hlt, hsrc⟩
    · have hgt : 0 < c ⟨(e, true), rfl⟩ := by
        change 0 < dartDeg G c (⟨(e, true), rfl⟩ : canonOrient G).1 at hpos
        rw [dartDeg_pos] at hpos
        exact hpos
      have hs1 : s.1.1 = ⟨(e, true), rfl⟩ := liftedEdgeEquivSigma_fst_pos G l rfl
      rw [inEdgePred, hs1]
      exact Or.inl ⟨hgt, htgt⟩
  invFun q :=
    ⟨(liftedEdgeEquivSigma G c).symm ⟨q.1.1, q.2⟩, by
      rw [univLiftDigraph_tgt]
      rcases q.1.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [liftedEdgeEquivSigma_symm_dart_pos G _ h1]
        exact h2
      · rw [liftedEdgeEquivSigma_symm_dart_neg G _ h1, TauCeti.SerreGraph.tgt_rev]
        exact h2⟩
  left_inv p := by
    apply Subtype.ext
    exact (liftedEdgeEquivSigma G c).left_inv p.1
  right_inv q := by
    have h := (liftedEdgeEquivSigma G c).right_inv ⟨q.1.1, q.2⟩
    apply Sigma.ext
    · apply Subtype.ext
      exact congrArg Sigma.fst h
    · exact (Sigma.ext_iff.mp h).2

private theorem univLiftDigraph_outdeg_eq [DecidableEq G.toSerreGraph.V] (c : Chain1 G)
    (v : G.toSerreGraph.V) :
    ((univLiftDigraph G c).outdeg v : ℤ) = alphaOutDeg G c v := by
  classical
  rw [DirectedMultigraph.outdeg_def, DirectedMultigraph.outEdges_def, alphaOutDeg, Finsupp.sum]
  have hcard : (Finset.univ.filter fun l : LiftedEdge G c ↦ (univLiftDigraph G c).src l = v).card =
      Fintype.card {l : LiftedEdge G c // (univLiftDigraph G c).src l = v} := by
    rw [Fintype.card_subtype]
  let eFilt : {e : c.support // outEdgePred G c v e.1} ≃
      ↥(Finset.filter (outEdgePred G c v) c.support) :=
    { toFun := fun e ↦ ⟨e.1.1, Finset.mem_filter.mpr ⟨e.1.2, e.2⟩⟩
      invFun := fun e ↦ ⟨⟨e.1, (Finset.mem_filter.mp e.2).1⟩, (Finset.mem_filter.mp e.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [hcard, Fintype.card_congr (outEdgeEquiv G c v), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : (∑ e : {e : c.support // outEdgePred G c v e.1}, (c e.1.1).natAbs) =
      ∑ e ∈ Finset.filter (outEdgePred G c v) c.support, (c e).natAbs := by
    rw [← Finset.sum_coe_sort (Finset.filter (outEdgePred G c v) c.support) (fun e ↦ (c e).natAbs)]
    exact Fintype.sum_equiv eFilt _ _ (fun _ ↦ rfl)
  rw [hsum, Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Nat.cast_ite, Nat.cast_zero]
  by_cases hpred : outEdgePred G c v e
  · simp only [hpred, ↓reduceIte]
    dsimp only [outEdgePred] at hpred
    rcases hpred with ⟨hpos, hsrc⟩ | ⟨hneg, htgt⟩
    · simp only [hpos, hsrc, and_self, ↓reduceIte]
      omega
    · have hnot : ¬ (0 < c e ∧ G.toSerreGraph.src e.1 = v) := fun h ↦ absurd h.1 hneg.not_gt
      simp only [hnot, hneg, htgt, and_self, ↓reduceIte]
      omega
  · simp only [hpred, ↓reduceIte]
    dsimp only [outEdgePred] at hpred
    have h1 : ¬ (0 < c e ∧ G.toSerreGraph.src e.1 = v) := fun h ↦ hpred (Or.inl h)
    have h2 : ¬ (c e < 0 ∧ G.toSerreGraph.tgt e.1 = v) := fun h ↦ hpred (Or.inr h)
    simp only [h1, h2, ↓reduceIte]

private theorem univLiftDigraph_indeg_eq [DecidableEq G.toSerreGraph.V] (c : Chain1 G)
    (v : G.toSerreGraph.V) :
    ((univLiftDigraph G c).indeg v : ℤ) = alphaInDeg G c v := by
  classical
  rw [DirectedMultigraph.indeg_def, DirectedMultigraph.inEdges_def, alphaInDeg, Finsupp.sum]
  have hcard : (Finset.univ.filter fun l : LiftedEdge G c ↦ (univLiftDigraph G c).tgt l = v).card =
      Fintype.card {l : LiftedEdge G c // (univLiftDigraph G c).tgt l = v} := by
    rw [Fintype.card_subtype]
  let eFilt : {e : c.support // inEdgePred G c v e.1} ≃
      ↥(Finset.filter (inEdgePred G c v) c.support) :=
    { toFun := fun e ↦ ⟨e.1.1, Finset.mem_filter.mpr ⟨e.1.2, e.2⟩⟩
      invFun := fun e ↦ ⟨⟨e.1, (Finset.mem_filter.mp e.2).1⟩, (Finset.mem_filter.mp e.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [hcard, Fintype.card_congr (inEdgeEquiv G c v), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : (∑ e : {e : c.support // inEdgePred G c v e.1}, (c e.1.1).natAbs) =
      ∑ e ∈ Finset.filter (inEdgePred G c v) c.support, (c e).natAbs := by
    rw [← Finset.sum_coe_sort (Finset.filter (inEdgePred G c v) c.support) (fun e ↦ (c e).natAbs)]
    exact Fintype.sum_equiv eFilt _ _ (fun _ ↦ rfl)
  rw [hsum, Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Nat.cast_ite, Nat.cast_zero]
  by_cases hpred : inEdgePred G c v e
  · simp only [hpred, ↓reduceIte]
    dsimp only [inEdgePred] at hpred
    rcases hpred with ⟨hpos, htgt⟩ | ⟨hneg, hsrc⟩
    · simp only [hpos, htgt, and_self, ↓reduceIte]
      omega
    · have hnot : ¬ (0 < c e ∧ G.toSerreGraph.tgt e.1 = v) := fun h ↦ absurd h.1 hneg.not_gt
      simp only [hnot, hneg, hsrc, and_self, ↓reduceIte]
      omega
  · simp only [hpred, ↓reduceIte]
    dsimp only [inEdgePred] at hpred
    have h1 : ¬ (0 < c e ∧ G.toSerreGraph.tgt e.1 = v) := fun h ↦ hpred (Or.inl h)
    have h2 : ¬ (c e < 0 ∧ G.toSerreGraph.src e.1 = v) := fun h ↦ hpred (Or.inr h)
    simp only [h1, h2, ↓reduceIte]

theorem univLiftDigraph_outdeg [DecidableEq G.toSerreGraph.V] (c : Chain1 G)
    (v : G.toSerreGraph.V) :
    ((univLiftDigraph G c).outdeg v : ℤ) = alphaOutDeg G c v :=
  univLiftDigraph_outdeg_eq G c v

theorem univLiftDigraph_indeg [DecidableEq G.toSerreGraph.V] (c : Chain1 G)
    (v : G.toSerreGraph.V) :
    ((univLiftDigraph G c).indeg v : ℤ) = alphaInDeg G c v :=
  univLiftDigraph_indeg_eq G c v

theorem univLiftDigraph_isBalanced_iff [DecidableEq G.toSerreGraph.V] (c : Chain1 G) :
    (univLiftDigraph G c).IsBalanced ↔ c ∈ H1 G := by
  rw [DirectedMultigraph.isBalanced_iff, mem_H1_iff]
  refine forall_congr' fun v ↦ ?_
  rw [vertexDeg_eq_alphaOutDeg_sub_alphaInDeg, ← univLiftDigraph_outdeg G c v,
    ← univLiftDigraph_indeg G c v]
  omega

theorem liftDigraph_outdeg [DecidableEq α] [DecidableEq G.toSerreGraph.V] (c : Chain1 G)
    (v : V(suppGraph G c)) :
    (liftDigraph G c).outdeg v =
      (univLiftDigraph G c).outdeg ⟨v.1, (suppGraph_le G c).vertexSet_mono v.2⟩ := by
  classical
  rw [DirectedMultigraph.outdeg_def, DirectedMultigraph.outdeg_def]
  congr 1
  ext l
  rw [DirectedMultigraph.mem_outEdges, DirectedMultigraph.mem_outEdges, univLiftDigraph_src]
  exact ⟨fun h ↦ Subtype.ext ((liftDigraph_src_val G c l).symm.trans (congrArg Subtype.val h)),
    fun h ↦ Subtype.ext ((liftDigraph_src_val G c l).trans (congrArg Subtype.val h))⟩

theorem liftDigraph_indeg [DecidableEq α] [DecidableEq G.toSerreGraph.V] (c : Chain1 G)
    (v : V(suppGraph G c)) :
    (liftDigraph G c).indeg v =
      (univLiftDigraph G c).indeg ⟨v.1, (suppGraph_le G c).vertexSet_mono v.2⟩ := by
  classical
  rw [DirectedMultigraph.indeg_def, DirectedMultigraph.indeg_def]
  congr 1
  ext l
  rw [DirectedMultigraph.mem_inEdges, DirectedMultigraph.mem_inEdges, univLiftDigraph_tgt]
  exact ⟨fun h ↦ Subtype.ext ((liftDigraph_tgt_val G c l).symm.trans (congrArg Subtype.val h)),
    fun h ↦ Subtype.ext ((liftDigraph_tgt_val G c l).trans (congrArg Subtype.val h))⟩

theorem liftDigraph_outdeg_pos_of_mem_H1 [DecidableEq α] {c : Chain1 G} (hc : c ∈ H1 G)
    (v : V(suppGraph G c)) : 0 < (liftDigraph G c).outdeg v := by
  let _ : DecidableEq G.toSerreGraph.V := Classical.typeDecidableEq G.toSerreGraph.V
  have hpos := alphaOutDeg_pos_of_mem_H1 G hc
    (v := ⟨v.1, (suppGraph_le G c).vertexSet_mono v.2⟩) v.2
  rw [← univLiftDigraph_outdeg, ← liftDigraph_outdeg] at hpos
  exact_mod_cast hpos

theorem liftDigraph_isBalanced_iff [DecidableEq α] (c : Chain1 G) :
    (liftDigraph G c).IsBalanced ↔ c ∈ H1 G := by
  let _ : DecidableEq G.toSerreGraph.V := Classical.typeDecidableEq G.toSerreGraph.V
  rw [DirectedMultigraph.isBalanced_iff, ← univLiftDigraph_isBalanced_iff G c,
    DirectedMultigraph.isBalanced_iff]
  constructor
  · intro hbal v
    by_cases hv : v.1 ∈ V(suppGraph G c)
    · have h := hbal ⟨v.1, hv⟩
      rw [liftDigraph_indeg, liftDigraph_outdeg] at h
      exact h
    · classical
      have hout0 : (univLiftDigraph G c).outdeg v = 0 := by
        rw [DirectedMultigraph.outdeg_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro l hl
        rw [DirectedMultigraph.mem_outEdges, univLiftDigraph_src] at hl
        exact hv (hl ▸ ((liftDigraph G c).src l).2)
      have hin0 : (univLiftDigraph G c).indeg v = 0 := by
        rw [DirectedMultigraph.indeg_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro l hl
        rw [DirectedMultigraph.mem_inEdges, univLiftDigraph_tgt] at hl
        exact hv (hl ▸ ((liftDigraph G c).tgt l).2)
      rw [hin0, hout0]
  · intro hbal v
    rw [liftDigraph_indeg, liftDigraph_outdeg]
    exact hbal ⟨v.1, (suppGraph_le G c).vertexSet_mono v.2⟩

end ChainLifts

/-! ### Minimal-Length Circuits and Direction Consistency (`L:dcc`) -/

section DCCLemma

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- For `l < ‖α‖`, `C_G(α, l)` is empty (`L:dcc`). -/
theorem circuitSetOfClassLen_empty_of_lt (c : Chain1 G) {l : ℕ} (hl : l < edgeNorm G c) :
    circuitSetOfClassLen G c l = ∅ := by
  ext C
  simp only [mem_circuitSetOfClassLen_iff, mem_empty_iff_false, iff_false]
  rintro ⟨rfl, rfl⟩
  have hle := edgeNorm_pathAb_le_length G C.path
  rw [← Circuit.length_eq_path_length, ← Circuit.ab_def] at hle
  omega

/-- Every circuit in `C_G(α, ‖α‖)` is `\mfrako(α)`-admissible (`L:dcc`). -/
theorem isAdmissible_alphaOrient_of_mem_circuitSetOfClassLen {c : Chain1 G}
    {C : Circuit G} (hC : C ∈ circuitSetOfClassLen G c (edgeNorm G c)) :
    IsAdmissible G (alphaOrient G c).darts C.path := by
  rw [mem_circuitSetOfClassLen_iff] at hC
  rcases hC with ⟨hlen, rfl⟩
  have hmetric : IsMetric G (fun _ ↦ (1 : ℝ)) := by
    rw [isMetric_def]
    exact fun _ _ ↦ zero_lt_one
  have heq : l1Norm G (fun _ ↦ (1 : ℝ)) (pathAb G C.path) =
      pathLength G (fun _ ↦ (1 : ℝ)) C.path := by
    rw [l1Norm_one_eq_edgeNorm, pathLength_one, ← Circuit.length_eq_path_length,
      ← Circuit.ab_def, hlen]
  have hall := (l1Norm_pathAb_eq_pathLength_iff G (fun _ ↦ (1 : ℝ)) hmetric C.path).mp heq
  rw [isAdmissible_def]
  intro d hd
  rw [mem_alphaOrient_darts_iff, Circuit.ab_def]
  exact hall d hd

/-- Every circuit in `C_G(α, ‖α‖)` is direction-consistent (`L:dcc`). -/
theorem isDirectionConsistent_of_mem_circuitSetOfClassLen {c : Chain1 G}
    {C : Circuit G} (hC : C ∈ circuitSetOfClassLen G c (edgeNorm G c)) :
    IsDirectionConsistent G C.path := by
  have hadm := isAdmissible_alphaOrient_of_mem_circuitSetOfClassLen G hC
  rw [isAdmissible_def] at hadm
  have hno : ∀ d ∈ TauCeti.SerreGraph.Path.darts G.toSerreGraph C.path,
      G.toSerreGraph.rev d ∉ TauCeti.SerreGraph.Path.darts G.toSerreGraph C.path := by
    intro d hd hrev
    have hd1 : d ∈ (alphaOrient G c).darts := hadm d hd
    have hd2 : G.toSerreGraph.rev d ∈ (alphaOrient G c).darts := hadm _ hrev
    rw [mem_alphaOrient_darts_iff] at hd1 hd2
    rw [dartDeg_rev] at hd2
    omega
  exact (isDirectionConsistent_iff_no_rev G C.path).mpr hno

/-- If `C_G(α, ‖α‖)` is nonempty for nonzero `α`, then `α` is connected (`L:dcc`). -/
theorem isConnected_of_nonempty_circuitSetOfClassLen {c : Chain1 G} (hc : c ≠ 0)
    (hne : (circuitSetOfClassLen G c (edgeNorm G c)).Nonempty) :
    IsConnected G c := by
  obtain ⟨C, hC⟩ := hne
  have hadm := isAdmissible_alphaOrient_of_mem_circuitSetOfClassLen G hC
  rw [isAdmissible_def] at hadm
  rw [mem_circuitSetOfClassLen_iff] at hC
  rcases hC with ⟨_, hab⟩
  have hdarts_mem : ∀ d ∈ TauCeti.SerreGraph.Path.darts G.toSerreGraph C.path,
      d.1.1 ∈ suppEdges G c := fun d hd ↦
    (mem_suppEdges_iff G c d.1.1).mpr ⟨d, rfl, (mem_alphaOrient_darts_iff G c d).mp (hadm d hd)⟩
  have hbase_mem : C.base.1 ∈ V(suppGraph G c) := by
    let d0 := C.darts.head C.darts_ne_nil
    have hd0_mem : d0 ∈ TauCeti.SerreGraph.Path.darts G.toSerreGraph C.path := by
      rw [← C.darts_def]
      exact List.head_mem C.darts_ne_nil
    have hsrc : G.toSerreGraph.src d0 = C.base := C.head_src_eq_base
    have hlink : G.IsLink d0.1.1 C.base.1 (G.toSerreGraph.tgt d0).1 :=
      (G.toSerreGraph_isLink d0 C.base (G.toSerreGraph.tgt d0)).mpr (.inl ⟨hsrc, rfl⟩)
    rw [vertexSet_suppGraph]
    exact ⟨d0.1.1, hdarts_mem d0 hd0_mem, hlink.inc_left⟩
  have hpath_reach : ∀ v ∈ V(suppGraph G c),
      (suppGraph G c).Reachable C.base.1 v := by
    intro v hv
    rw [vertexSet_suppGraph] at hv
    obtain ⟨e, ⟨heE, hce⟩, hinc⟩ := hv
    have hex_dart : ∃ d ∈ TauCeti.SerreGraph.Path.darts G.toSerreGraph C.path, d.1.1 = e := by
      classical
      let ce : canonOrient G := ⟨(⟨e, heE⟩, true), rfl⟩
      have hce' : c ce ≠ 0 := hce
      rw [← hab, Circuit.ab_def] at hce'
      by_contra hnone
      push Not at hnone
      have hzero : pathAb G C.path ce = 0 := by
        rw [pathAb_eq_sum_darts]
        have helem : ∀ d ∈ TauCeti.SerreGraph.Path.darts G.toSerreGraph C.path,
            dartChain G d ce = 0 := by
          intro d hd
          have hne_edge : d.1.1 ≠ e := hnone d hd
          have hd1 : ce.1 ≠ d := fun h ↦
            hne_edge (congrArg (fun x : G.toSerreGraph.E ↦ x.1.1) h.symm)
          have hd2 : ce.1 ≠ G.toSerreGraph.rev d := fun h ↦ by
            have := congrArg (fun x : G.toSerreGraph.E ↦ x.1.1) h
            simp at this
            exact hne_edge this.symm
          simpa [dartDeg_pos] using dartDeg_dartChain_of_ne G hd1 hd2
        clear hnone hce'
        generalize TauCeti.SerreGraph.Path.darts G.toSerreGraph C.path = ds at helem ⊢
        induction ds with
        | nil => simp
        | cons d ds ih =>
          simp only [List.map_cons, List.sum_cons, Finsupp.add_apply]
          rw [helem d List.mem_cons_self,
            ih (fun x hx ↦ helem x (List.mem_cons_of_mem d hx)), add_zero]
      exact hce' hzero
    obtain ⟨d, hd_path, rfl⟩ := hex_dart
    obtain ⟨q, r, hsplit⟩ :=
      TauCeti.SerreGraph.Path.exists_eq_cons_comp_of_mem_darts G.toSerreGraph C.path hd_path
    have hq_mem : ∀ x ∈ TauCeti.SerreGraph.Path.darts G.toSerreGraph q,
        x.1.1 ∈ suppEdges G c := fun x hx ↦ by
      apply hdarts_mem x
      rw [hsplit, TauCeti.SerreGraph.Path.darts_comp, TauCeti.SerreGraph.Path.darts_cons]
      exact List.mem_append_left _ (List.mem_append_left _ hx)
    have hreach_src : (suppGraph G c).Reachable C.base.1 (G.toSerreGraph.src d).1 :=
      edgeInducedGraph_reachable_of_serrePath G q hq_mem hbase_mem
    have hd_supp : d.1.1 ∈ suppEdges G c := hdarts_mem d hd_path
    have hlink_d : (suppGraph G c).IsLink d.1.1 (G.toSerreGraph.src d).1
        (G.toSerreGraph.tgt d).1 := by
      rw [suppGraph, edgeInducedGraph_isLink]
      exact ⟨hd_supp, (G.toSerreGraph_isLink d _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
    have hGlink : G.IsLink d.1.1 (G.toSerreGraph.src d).1 (G.toSerreGraph.tgt d).1 :=
      (G.toSerreGraph_isLink d _ _).mpr (.inl ⟨rfl, rfl⟩)
    obtain ⟨w, hw⟩ := hinc
    rcases G.eq_or_eq_of_isLink_of_isLink hw hGlink with h_eq | h_eq
    · rw [h_eq]
      exact hreach_src
    · rw [h_eq]
      exact hreach_src.trans hlink_d.reachable
  rw [isConnected_def, Graph.connected_iff_forall_reachable]
  refine ⟨(vertexSet_suppGraph_nonempty_iff G c).mpr hc, fun x y hx hy ↦ ?_⟩
  exact (hpath_reach x hx).symm.trans (hpath_reach y hy)

end DCCLemma

end Papers.arxiv_2503_09087
