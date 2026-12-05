module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alexander Castro Guevara, "The
   Poisson's Problems on graphs", arXiv:2505.17289, https://arxiv.org/abs/2505.17289. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Vector Calculus and Maximum Principle on Finite Simple Graphs

This module formalizes the discrete vector calculus, divergence theorem, integration by parts,
discrete Laplacian, and maximum principle on finite simple graphs from Section 2 of
*The Poisson's Problems on graphs* (`arXiv:2505.17289`).

## Main declarations

- **Edge orientations and incidence**: `EdgeOrientation`, `EdgeOrientation.src`,
  `EdgeOrientation.dst`, `EdgeOrientation.adj_src_dst`, `EdgeOrientation.src_ne_dst`,
  `EdgeOrientation.mem_edgeSet_iff`, `nonempty_edgeOrientation`, `edgeOrientationOfLinearOrder`,
  `pathGraphOrientation`, `incidenceEdges`, `mem_incidenceEdges_iff_src_or_dst`,
  `card_incidenceEdges_eq_degree`.
- **Vertex and edge boundaries**: `vertexPosBoundary`, `vertexNegBoundary`, `vertexBoundary`,
  `vertexBoundary_eq_pos_union_neg`, `edgeBoundary`, `normal`.
- **Discrete vector calculus and integration**: `grad`, `edgeAvg`, `measureSet`,
  `integralMeasure`, `div`, `div_eq_sum_normal`, `degIntegral`, `boundaryIntegral`,
  `degIntegral_div_eq_boundaryIntegral` (Divergence's Theorem), `edgeDot`, `div_edgeAvg_mul`,
  `degIntegral_mul_div_eq_boundaryIntegral_sub` (Integration by Parts).
- **Discrete Laplacian and maximum principle**: `laplacian`, `IsSubharmonicOn`,
  `IsSuperharmonicOn`, `IsHarmonicOn`, `div_grad_eq_laplacian`, `le_neighbor_avg_of_subharmonic`,
  `vertexBoundary_nonempty`, `maximum_principle`, `minimum_principle`,
  `eq_on_closure_of_laplacian_eq_of_eq_on_boundary`, `nonneg_of_superharmonic_of_boundary_nonneg`.

## Source correspondence

Corresponds to Section 2 (Preliminaries, Divergence's Theorem, Integration by Parts, and Maximum
Principle) of `arXiv:2505.17289`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2505_17289

/-! ### Edge Orientations -/

section Orientation

variable {V : Type*}

/-- An orientation of a simple graph `G`, assigning a `G.Dart` (an ordered pair of adjacent
vertices) to every undirected edge `e : G.edgeSet` whose underlying unordered pair is `e`. -/
@[ext]
structure EdgeOrientation (G : SimpleGraph V) where
  /-- The chosen oriented dart for each undirected edge of `G`. -/
  orient : G.edgeSet → G.Dart
  /-- The underlying unordered pair of the chosen dart coincides with the edge. -/
  edge_orient : ∀ e : G.edgeSet, (orient e).edge = (e : Sym2 V)

attribute [simp] EdgeOrientation.edge_orient

namespace EdgeOrientation

variable {G : SimpleGraph V} (o : EdgeOrientation G)

/-- The initial vertex $e_-$ of an edge under orientation `o`. -/
def src (e : G.edgeSet) : V := (o.orient e).fst

/-- The terminal vertex $e_+$ of an edge under orientation `o`. -/
def dst (e : G.edgeSet) : V := (o.orient e).snd

theorem src_def (e : G.edgeSet) : o.src e = (o.orient e).fst := rfl

theorem dst_def (e : G.edgeSet) : o.dst e = (o.orient e).snd := rfl

theorem adj_src_dst (e : G.edgeSet) : G.Adj (o.src e) (o.dst e) := (o.orient e).adj

@[simp]
theorem src_ne_dst (e : G.edgeSet) : o.src e ≠ o.dst e := (o.orient e).fst_ne_snd

@[simp]
theorem dst_ne_src (e : G.edgeSet) : o.dst e ≠ o.src e := (o.orient e).snd_ne_fst

theorem edge_eq_mk_src_dst (e : G.edgeSet) : (e : Sym2 V) = s(o.src e, o.dst e) :=
  (o.edge_orient e).symm

@[simp]
theorem src_mem_edge (e : G.edgeSet) : o.src e ∈ (e : Sym2 V) := by
  rw [o.edge_eq_mk_src_dst e]
  exact Sym2.mem_mk_left _ _

@[simp]
theorem dst_mem_edge (e : G.edgeSet) : o.dst e ∈ (e : Sym2 V) := by
  rw [o.edge_eq_mk_src_dst e]
  exact Sym2.mem_mk_right _ _

theorem mem_edgeSet_iff (e : G.edgeSet) (v : V) :
    v ∈ (e : Sym2 V) ↔ o.src e = v ∨ o.dst e = v := by
  rw [o.edge_eq_mk_src_dst e, Sym2.mem_iff]
  simp [eq_comm]

theorem edge_eq_mk_iff (e : G.edgeSet) (u v : V) :
    (e : Sym2 V) = s(u, v) ↔ (o.src e = u ∧ o.dst e = v) ∨ (o.src e = v ∧ o.dst e = u) := by
  rw [← o.edge_orient e, SimpleGraph.dart_edge_eq_mk'_iff']
  rfl

theorem ext_endpoints {e₁ e₂ : G.edgeSet}
    (h : (o.src e₁ = o.src e₂ ∧ o.dst e₁ = o.dst e₂) ∨
      (o.src e₁ = o.dst e₂ ∧ o.dst e₁ = o.src e₂)) : e₁ = e₂ := by
  apply Subtype.ext
  rw [o.edge_eq_mk_src_dst e₁, o.edge_eq_mk_src_dst e₂]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Sym2.eq_swap]

end EdgeOrientation

/-- Every simple graph admits at least one edge orientation. -/
instance nonempty_edgeOrientation (G : SimpleGraph V) : Nonempty (EdgeOrientation G) := by
  refine ⟨⟨fun e => ⟨(e : Sym2 V).out, ?_⟩, fun e => ?_⟩⟩
  · have he : (e : Sym2 V) ∈ G.edgeSet := e.prop
    rwa [← (e : Sym2 V).mk_fst_out_snd_out, SimpleGraph.mem_edgeSet] at he
  · exact (e : Sym2 V).mk_fst_out_snd_out

/-- Constructive orientation of a simple graph on a linearly ordered vertex type, orienting each
edge from its smaller endpoint to its larger endpoint. -/
def edgeOrientationOfLinearOrder [LinearOrder V] (G : SimpleGraph V) : EdgeOrientation G :=
  let pair : Sym2 V → V × V :=
    Sym2.lift ⟨fun a b => if a ≤ b then (a, b) else (b, a), fun a b => by
      by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a
      · have hab : a = b := le_antisymm h1 h2
        subst hab
        simp
      · simp [h1, h2]
      · simp [h1, h2]
      · exact False.elim ((le_total a b).elim h1 h2)⟩
  have hmk : ∀ z : Sym2 V, s((pair z).1, (pair z).2) = z := by
    refine Sym2.ind fun a b => ?_
    change s((if a ≤ b then (a, b) else (b, a)).1,
      (if a ≤ b then (a, b) else (b, a)).2) = s(a, b)
    split_ifs
    · rfl
    · exact Sym2.eq_swap
  { orient := fun e => ⟨pair (e : Sym2 V), by
      have he : (e : Sym2 V) ∈ G.edgeSet := e.prop
      rwa [← hmk (e : Sym2 V), SimpleGraph.mem_edgeSet] at he⟩
    edge_orient := fun e => hmk (e : Sym2 V) }

instance instInhabitedEdgeOrientationOfLinearOrder [LinearOrder V] (G : SimpleGraph V) :
    Inhabited (EdgeOrientation G) :=
  ⟨edgeOrientationOfLinearOrder G⟩

theorem edgeOrientationOfLinearOrder_src_lt_dst [LinearOrder V] (G : SimpleGraph V)
    (e : G.edgeSet) :
    (edgeOrientationOfLinearOrder G).src e < (edgeOrientationOfLinearOrder G).dst e := by
  have hne := (edgeOrientationOfLinearOrder G).src_ne_dst e
  obtain ⟨z, hz⟩ := e
  have hle : ∀ w : Sym2 V, ∀ (hw : w ∈ G.edgeSet),
      (edgeOrientationOfLinearOrder G).src ⟨w, hw⟩ ≤
        (edgeOrientationOfLinearOrder G).dst ⟨w, hw⟩ := by
    intro w
    refine Sym2.ind (fun a b _ => ?_) w
    change (if a ≤ b then (a, b) else (b, a)).1 ≤ (if a ≤ b then (a, b) else (b, a)).2
    split_ifs with hab
    · exact hab
    · exact le_of_not_ge hab
  exact lt_of_le_of_ne (hle z hz) hne

/-- Canonical increasing orientation of the path graph `SimpleGraph.pathGraph n` on `Fin n`. -/
def pathGraphOrientation (n : ℕ) : EdgeOrientation (SimpleGraph.pathGraph n) :=
  edgeOrientationOfLinearOrder (SimpleGraph.pathGraph n)

theorem pathGraphOrientation_src_lt_dst (n : ℕ) (e : (SimpleGraph.pathGraph n).edgeSet) :
    (pathGraphOrientation n).src e < (pathGraphOrientation n).dst e :=
  edgeOrientationOfLinearOrder_src_lt_dst (SimpleGraph.pathGraph n) e

theorem pathGraphOrientation_dst_eq_src_add_one (n : ℕ)
    (e : (SimpleGraph.pathGraph n).edgeSet) :
    ((pathGraphOrientation n).dst e : ℕ) = ((pathGraphOrientation n).src e : ℕ) + 1 := by
  have hadj := SimpleGraph.pathGraph_adj.mp ((pathGraphOrientation n).adj_src_dst e)
  have hlt : ((pathGraphOrientation n).src e : ℕ) < ((pathGraphOrientation n).dst e : ℕ) :=
    pathGraphOrientation_src_lt_dst n e
  omega

end Orientation

/-! ### Incidence Edges, Boundaries, and Outward Normal -/

section Normal

variable {V : Type*} [DecidableEq V]

/-- Outward unit normal $\nu_D(e)$ on an edge relative to `D` and orientation `o`: `+1` if
$e_- \in D$ and $e_+ \notin D$, `-1` if $e_+ \in D$ and $e_- \notin D$, and `0` otherwise. -/
noncomputable def normal {G : SimpleGraph V} (o : EdgeOrientation G) (D : Finset V)
    (e : G.edgeSet) : ℝ :=
  if o.src e ∈ D ∧ o.dst e ∉ D then 1
  else if o.dst e ∈ D ∧ o.src e ∉ D then -1
  else 0

theorem normal_def {G : SimpleGraph V} (o : EdgeOrientation G) (D : Finset V) (e : G.edgeSet) :
    normal o D e =
      if o.src e ∈ D ∧ o.dst e ∉ D then 1
      else if o.dst e ∈ D ∧ o.src e ∉ D then -1
      else 0 :=
  rfl

@[simp]
theorem normal_of_src_mem_dst_notMem {G : SimpleGraph V} {o : EdgeOrientation G} {D : Finset V}
    {e : G.edgeSet} (hsrc : o.src e ∈ D) (hdst : o.dst e ∉ D) : normal o D e = 1 := by
  simp [normal, hsrc, hdst]

@[simp]
theorem normal_of_dst_mem_src_notMem {G : SimpleGraph V} {o : EdgeOrientation G} {D : Finset V}
    {e : G.edgeSet} (hdst : o.dst e ∈ D) (hsrc : o.src e ∉ D) : normal o D e = -1 := by
  simp [normal, hsrc, hdst]

theorem normal_eq_indicator_sub {G : SimpleGraph V} (o : EdgeOrientation G) (D : Finset V)
    (e : G.edgeSet) :
    normal o D e = (if o.src e ∈ D then (1 : ℝ) else 0) - (if o.dst e ∈ D then 1 else 0) := by
  rw [normal]
  by_cases hsrc : o.src e ∈ D <;> by_cases hdst : o.dst e ∈ D <;> simp [hsrc, hdst]

end Normal

section IncidenceAndBoundaries

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of edges of `G` incident to vertex `v`, representing $\partial\{v\}$. -/
def incidenceEdges (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset G.edgeSet :=
  Finset.univ.filter fun e : G.edgeSet => v ∈ (e : Sym2 V)

@[simp]
theorem mem_incidenceEdges_iff (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} {e : G.edgeSet} :
    e ∈ incidenceEdges G v ↔ v ∈ (e : Sym2 V) := by
  simp [incidenceEdges]

theorem mem_incidenceEdges_iff_src_or_dst (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : EdgeOrientation G) {v : V} {e : G.edgeSet} :
    e ∈ incidenceEdges G v ↔ o.src e = v ∨ o.dst e = v := by
  rw [mem_incidenceEdges_iff, o.mem_edgeSet_iff]

theorem card_incidenceEdges_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (incidenceEdges G v).card = G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree v]
  refine Finset.card_bij (fun e _ => (e : Sym2 V)) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff]
    exact (mem_incidenceEdges_iff G).mp he
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro z hz
    rw [SimpleGraph.mem_incidenceFinset] at hz
    exact ⟨⟨z, G.incidenceSet_subset v hz⟩, (mem_incidenceEdges_iff G).mpr hz.2, rfl⟩

theorem incidenceEdges_eq_filter_src_disjUnion_dst (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : EdgeOrientation G) (v : V) :
    incidenceEdges G v =
      (Finset.univ.filter fun e : G.edgeSet => o.src e = v).disjUnion
        (Finset.univ.filter fun e : G.edgeSet => o.dst e = v)
        (Finset.disjoint_filter.mpr fun e _ hsrc hdst =>
          o.src_ne_dst e (hsrc.trans hdst.symm)) := by
  ext e
  simp [mem_incidenceEdges_iff_src_or_dst G o]

omit [DecidableEq V] in
private lemma degree_pos_of_src_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (o : EdgeOrientation G) {e : G.edgeSet} {v : V} (h : o.src e = v) : 0 < G.degree v := by
  classical
  rw [← card_incidenceEdges_eq_degree G v]
  exact Finset.card_pos.mpr ⟨e, (mem_incidenceEdges_iff_src_or_dst G o).mpr (Or.inl h)⟩

omit [DecidableEq V] in
private lemma degree_pos_of_dst_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (o : EdgeOrientation G) {e : G.edgeSet} {v : V} (h : o.dst e = v) : 0 < G.degree v := by
  classical
  rw [← card_incidenceEdges_eq_degree G v]
  exact Finset.card_pos.mpr ⟨e, (mem_incidenceEdges_iff_src_or_dst G o).mpr (Or.inr h)⟩

theorem sum_incidenceEdges_otherEnd (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : EdgeOrientation G) (v : V) (f : V → ℝ) :
    (∑ e : G.edgeSet with o.src e = v, f (o.dst e)) +
      (∑ e : G.edgeSet with o.dst e = v, f (o.src e)) =
      ∑ w ∈ G.neighborFinset v, f w := by
  have h1 : ∑ e : G.edgeSet with o.src e = v, f (o.dst e) =
      ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet => o.src e = v),
        f (if o.src e = v then o.dst e else o.src e) := by
    refine Finset.sum_congr rfl fun e he => ?_
    simp [(Finset.mem_filter.mp he).2]
  have h2 : ∑ e : G.edgeSet with o.dst e = v, f (o.src e) =
      ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet => o.dst e = v),
        f (if o.src e = v then o.dst e else o.src e) := by
    refine Finset.sum_congr rfl fun e he => ?_
    have hdst : o.dst e = v := (Finset.mem_filter.mp he).2
    have hne : o.src e ≠ v := fun h => o.src_ne_dst e (h.trans hdst.symm)
    simp [hne]
  rw [h1, h2]
  have hsplit : (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet => o.src e = v),
      f (if o.src e = v then o.dst e else o.src e)) +
      (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet => o.dst e = v),
        f (if o.src e = v then o.dst e else o.src e)) =
      ∑ e ∈ incidenceEdges G v, f (if o.src e = v then o.dst e else o.src e) := by
    rw [incidenceEdges_eq_filter_src_disjUnion_dst G o v, Finset.sum_disjUnion]
  rw [hsplit]
  refine Finset.sum_bij (fun e _ => if o.src e = v then o.dst e else o.src e) ?_ ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_neighborFinset]
    rcases (mem_incidenceEdges_iff_src_or_dst G o).mp he with hsrc | hdst
    · simp only [hsrc, ↓reduceIte]
      exact hsrc ▸ o.adj_src_dst e
    · have hne : o.src e ≠ v := fun h => o.src_ne_dst e (h.trans hdst.symm)
      simp only [hne, ↓reduceIte]
      exact hdst ▸ (o.adj_src_dst e).symm
  · intro e₁ he₁ e₂ he₂ heq
    have hpair : ∀ e ∈ incidenceEdges G v,
        (e : Sym2 V) = s(v, if o.src e = v then o.dst e else o.src e) := by
      intro e he
      rw [o.edge_eq_mk_src_dst e]
      rcases (mem_incidenceEdges_iff_src_or_dst G o).mp he with hsrc | hdst
      · simp [hsrc]
      · have hne : o.src e ≠ v := fun h => o.src_ne_dst e (h.trans hdst.symm)
        simp [hne, hdst, Sym2.eq_swap]
    exact Subtype.ext ((hpair e₁ he₁).trans (by rw [heq, ← hpair e₂ he₂]))
  · intro w hw
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    refine ⟨⟨s(v, w), hadj⟩, (mem_incidenceEdges_iff G).mpr (Sym2.mem_mk_left v w), ?_⟩
    rcases (o.edge_eq_mk_iff ⟨s(v, w), hadj⟩ v w).mp rfl with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · simp [hs, hd]
    · have hne : w ≠ v := hadj.ne.symm
      simp [hs, hne]
  · intro e _
    rfl

/-- The positive vertex boundary $\partial_+ D$: vertices outside `D` that are the terminal
endpoint $e_+$ of an edge whose initial endpoint $e_-$ lies in `D`. -/
def vertexPosBoundary {G : SimpleGraph V} [DecidableRel G.Adj] (o : EdgeOrientation G)
    (D : Finset V) : Finset V :=
  Finset.univ.filter fun v => v ∉ D ∧ ∃ e : G.edgeSet, o.dst e = v ∧ o.src e ∈ D

/-- The negative vertex boundary $\partial_- D$: vertices outside `D` that are the initial
endpoint $e_-$ of an edge whose terminal endpoint $e_+$ lies in `D`. -/
def vertexNegBoundary {G : SimpleGraph V} [DecidableRel G.Adj] (o : EdgeOrientation G)
    (D : Finset V) : Finset V :=
  Finset.univ.filter fun v => v ∉ D ∧ ∃ e : G.edgeSet, o.src e = v ∧ o.dst e ∈ D

/-- The vertex boundary $\partial D$ of `D`: vertices outside `D` adjacent to at least one
vertex in `D`. -/
def vertexBoundary (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Finset V :=
  Finset.univ.filter fun v => v ∉ D ∧ ∃ w ∈ D, G.Adj v w

@[simp]
theorem mem_vertexPosBoundary_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (o : EdgeOrientation G) {D : Finset V} {v : V} :
    v ∈ vertexPosBoundary o D ↔ v ∉ D ∧ ∃ e : G.edgeSet, o.dst e = v ∧ o.src e ∈ D := by
  simp [vertexPosBoundary]

@[simp]
theorem mem_vertexNegBoundary_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (o : EdgeOrientation G) {D : Finset V} {v : V} :
    v ∈ vertexNegBoundary o D ↔ v ∉ D ∧ ∃ e : G.edgeSet, o.src e = v ∧ o.dst e ∈ D := by
  simp [vertexNegBoundary]

@[simp]
theorem mem_vertexBoundary_iff (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V} {v : V} :
    v ∈ vertexBoundary G D ↔ v ∉ D ∧ ∃ w ∈ D, G.Adj v w := by
  simp [vertexBoundary]

theorem vertexBoundary_def (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :
    vertexBoundary G D = Finset.univ.filter fun v => v ∉ D ∧ ∃ w ∈ D, G.Adj v w :=
  rfl

theorem notMem_of_mem_vertexBoundary {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V}
    {v : V} (hv : v ∈ vertexBoundary G D) : v ∉ D :=
  ((mem_vertexBoundary_iff G).mp hv).1

theorem disjoint_vertexBoundary (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :
    Disjoint D (vertexBoundary G D) :=
  Finset.disjoint_right.mpr fun _ hv => notMem_of_mem_vertexBoundary hv

@[simp]
theorem vertexBoundary_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    vertexBoundary G ∅ = ∅ := by
  ext v
  simp

theorem vertexBoundary_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    vertexBoundary G {v} = G.neighborFinset v := by
  ext w
  simp only [mem_vertexBoundary_iff, Finset.mem_singleton, exists_eq_left,
    SimpleGraph.mem_neighborFinset]
  exact ⟨fun ⟨_, hadj⟩ => hadj.symm, fun hadj => ⟨hadj.ne.symm, hadj.symm⟩⟩

theorem vertexBoundary_eq_pos_union_neg (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : EdgeOrientation G) (D : Finset V) :
    vertexBoundary G D = vertexPosBoundary o D ∪ vertexNegBoundary o D := by
  ext v
  simp only [mem_vertexBoundary_iff, Finset.mem_union, mem_vertexPosBoundary_iff,
    mem_vertexNegBoundary_iff]
  constructor
  · rintro ⟨hvD, w, hwD, hadj⟩
    let e : G.edgeSet := ⟨s(v, w), hadj⟩
    rcases (o.edge_eq_mk_iff e v w).mp rfl with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact Or.inr ⟨hvD, e, hs, hd ▸ hwD⟩
    · exact Or.inl ⟨hvD, e, hd, hs ▸ hwD⟩
  · rintro (⟨hvD, e, hd, hsD⟩ | ⟨hvD, e, hs, hdD⟩)
    · exact ⟨hvD, o.src e, hsD, hd ▸ (o.adj_src_dst e).symm⟩
    · exact ⟨hvD, o.dst e, hdD, hs ▸ o.adj_src_dst e⟩

/-- The edge boundary of `D`: edges having one endpoint in `D` and the other outside `D`. -/
def edgeBoundary {G : SimpleGraph V} [DecidableRel G.Adj] (o : EdgeOrientation G)
    (D : Finset V) : Finset G.edgeSet :=
  Finset.univ.filter fun e => (o.src e ∈ D ∧ o.dst e ∉ D) ∨ (o.dst e ∈ D ∧ o.src e ∉ D)

@[simp]
theorem mem_edgeBoundary_iff {G : SimpleGraph V} [DecidableRel G.Adj] (o : EdgeOrientation G)
    {D : Finset V} {e : G.edgeSet} :
    e ∈ edgeBoundary o D ↔ (o.src e ∈ D ∧ o.dst e ∉ D) ∨ (o.dst e ∈ D ∧ o.src e ∉ D) := by
  simp [edgeBoundary]

theorem edgeBoundary_def {G : SimpleGraph V} [DecidableRel G.Adj] (o : EdgeOrientation G)
    (D : Finset V) :
    edgeBoundary o D =
      Finset.univ.filter fun e => (o.src e ∈ D ∧ o.dst e ∉ D) ∨ (o.dst e ∈ D ∧ o.src e ∉ D) :=
  rfl

theorem edgeBoundary_singleton (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : EdgeOrientation G) (v : V) :
    edgeBoundary o {v} = incidenceEdges G v := by
  ext e
  rw [mem_incidenceEdges_iff_src_or_dst G o]
  simp only [mem_edgeBoundary_iff, Finset.mem_singleton]
  constructor
  · rintro (⟨hs, _⟩ | ⟨hd, _⟩)
    · exact Or.inl hs
    · exact Or.inr hd
  · rintro (hs | hd)
    · exact Or.inl ⟨hs, fun hd => o.src_ne_dst e (hs.trans hd.symm)⟩
    · exact Or.inr ⟨hd, fun hs => o.src_ne_dst e (hs.trans hd.symm)⟩

theorem normal_of_notMem_edgeBoundary {G : SimpleGraph V} [DecidableRel G.Adj]
    (o : EdgeOrientation G) {D : Finset V} {e : G.edgeSet} (he : e ∉ edgeBoundary o D) :
    normal o D e = 0 := by
  rw [mem_edgeBoundary_iff, not_or] at he
  simp [normal, he.1, he.2]

end IncidenceAndBoundaries

/-! ### Discrete Vector Calculus, Divergence Theorem, and Integration by Parts -/

section VectorCalculus

variable {V : Type*}

/-- The discrete gradient $DU(e) = U(e_+) - U(e_-)$ of a scalar field `U : V → ℝ`. -/
noncomputable def grad {G : SimpleGraph V} (o : EdgeOrientation G) (U : V → ℝ)
    (e : G.edgeSet) : ℝ :=
  U (o.dst e) - U (o.src e)

/-- The edge average $\overline{U}(e) = \frac{1}{2}(U(e_+) + U(e_-))$ of `U : V → ℝ`. -/
noncomputable def edgeAvg {G : SimpleGraph V} (o : EdgeOrientation G) (U : V → ℝ)
    (e : G.edgeSet) : ℝ :=
  (U (o.dst e) + U (o.src e)) / 2

theorem grad_def {G : SimpleGraph V} (o : EdgeOrientation G) (U : V → ℝ) (e : G.edgeSet) :
    grad o U e = U (o.dst e) - U (o.src e) :=
  rfl

theorem edgeAvg_def {G : SimpleGraph V} (o : EdgeOrientation G) (U : V → ℝ) (e : G.edgeSet) :
    edgeAvg o U e = (U (o.dst e) + U (o.src e)) / 2 :=
  rfl

@[simp]
theorem grad_add {G : SimpleGraph V} (o : EdgeOrientation G) (u w : V → ℝ) (e : G.edgeSet) :
    grad o (u + w) e = grad o u e + grad o w e := by
  simp only [grad, Pi.add_apply]
  ring

@[simp]
theorem grad_sub {G : SimpleGraph V} (o : EdgeOrientation G) (u w : V → ℝ) (e : G.edgeSet) :
    grad o (u - w) e = grad o u e - grad o w e := by
  simp only [grad, Pi.sub_apply]
  ring

@[simp]
theorem grad_neg {G : SimpleGraph V} (o : EdgeOrientation G) (u : V → ℝ) (e : G.edgeSet) :
    grad o (-u) e = -grad o u e := by
  simp only [grad, Pi.neg_apply]
  ring

@[simp]
theorem grad_smul {G : SimpleGraph V} (o : EdgeOrientation G) (c : ℝ) (u : V → ℝ)
    (e : G.edgeSet) : grad o (c • u) e = c * grad o u e := by
  simp only [grad, Pi.smul_apply, smul_eq_mul]
  ring

@[simp]
theorem grad_const {G : SimpleGraph V} (o : EdgeOrientation G) (c : ℝ) (e : G.edgeSet) :
    grad o (fun _ => c) e = 0 := by
  simp [grad]

@[simp]
theorem edgeAvg_add {G : SimpleGraph V} (o : EdgeOrientation G) (u w : V → ℝ) (e : G.edgeSet) :
    edgeAvg o (u + w) e = edgeAvg o u e + edgeAvg o w e := by
  simp only [edgeAvg, Pi.add_apply]
  ring

@[simp]
theorem edgeAvg_sub {G : SimpleGraph V} (o : EdgeOrientation G) (u w : V → ℝ) (e : G.edgeSet) :
    edgeAvg o (u - w) e = edgeAvg o u e - edgeAvg o w e := by
  simp only [edgeAvg, Pi.sub_apply]
  ring

@[simp]
theorem edgeAvg_neg {G : SimpleGraph V} (o : EdgeOrientation G) (u : V → ℝ) (e : G.edgeSet) :
    edgeAvg o (-u) e = -edgeAvg o u e := by
  simp only [edgeAvg, Pi.neg_apply]
  ring

@[simp]
theorem edgeAvg_smul {G : SimpleGraph V} (o : EdgeOrientation G) (c : ℝ) (u : V → ℝ)
    (e : G.edgeSet) : edgeAvg o (c • u) e = c * edgeAvg o u e := by
  simp only [edgeAvg, Pi.smul_apply, smul_eq_mul]
  ring

@[simp]
theorem edgeAvg_const {G : SimpleGraph V} (o : EdgeOrientation G) (c : ℝ) (e : G.edgeSet) :
    edgeAvg o (fun _ => c) e = c := by
  simp only [edgeAvg]
  ring

/-- The measure $\mu(D) = \sum_{v \in D} \mu(v)$ of a vertex subset `D`. -/
noncomputable def measureSet (μ : V → ℝ) (D : Finset V) : ℝ :=
  ∑ v ∈ D, μ v

theorem measureSet_def (μ : V → ℝ) (D : Finset V) : measureSet μ D = ∑ v ∈ D, μ v := rfl

@[simp]
theorem measureSet_empty (μ : V → ℝ) : measureSet μ ∅ = 0 := by simp [measureSet]

theorem measureSet_nonneg {μ : V → ℝ} (hμ : ∀ v, 0 ≤ μ v) (D : Finset V) :
    0 ≤ measureSet μ D :=
  Finset.sum_nonneg fun v _ => hμ v

section FintypeMeasure

variable [Fintype V]

/-- The integral $\int_G U \, d\mu = \sum_{v \in V} U(v) \mu(v)$ of a scalar field `U` with
respect to a vertex weight `μ`. -/
noncomputable def integralMeasure (μ U : V → ℝ) : ℝ :=
  ∑ v : V, U v * μ v

theorem integralMeasure_def (μ U : V → ℝ) : integralMeasure μ U = ∑ v : V, U v * μ v := rfl

@[simp]
theorem integralMeasure_add (μ u w : V → ℝ) :
    integralMeasure μ (u + w) = integralMeasure μ u + integralMeasure μ w := by
  simp [integralMeasure, add_mul, Finset.sum_add_distrib]

@[simp]
theorem integralMeasure_smul (μ : V → ℝ) (c : ℝ) (u : V → ℝ) :
    integralMeasure μ (c • u) = c * integralMeasure μ u := by
  simp [integralMeasure, mul_assoc, Finset.mul_sum]

/-- The degree-weighted integral $\int_D U(v) \, dv = \sum_{v \in D} U(v) \deg_G(v)$. -/
noncomputable def degIntegral (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (U : V → ℝ) : ℝ :=
  ∑ v ∈ D, U v * (G.degree v : ℝ)

theorem degIntegral_def (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (U : V → ℝ) :
    degIntegral G D U = ∑ v ∈ D, U v * (G.degree v : ℝ) :=
  rfl

@[simp]
theorem degIntegral_empty (G : SimpleGraph V) [DecidableRel G.Adj] (U : V → ℝ) :
    degIntegral G ∅ U = 0 := by
  simp [degIntegral]

@[simp]
theorem degIntegral_add (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (u w : V → ℝ) :
    degIntegral G D (u + w) = degIntegral G D u + degIntegral G D w := by
  simp [degIntegral, add_mul, Finset.sum_add_distrib]

@[simp]
theorem degIntegral_sub (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (u w : V → ℝ) :
    degIntegral G D (u - w) = degIntegral G D u - degIntegral G D w := by
  simp [degIntegral, sub_mul, Finset.sum_sub_distrib]

@[simp]
theorem degIntegral_neg (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (u : V → ℝ) :
    degIntegral G D (-u) = -degIntegral G D u := by
  simp [degIntegral]

@[simp]
theorem degIntegral_smul (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (c : ℝ)
    (u : V → ℝ) : degIntegral G D (c • u) = c * degIntegral G D u := by
  simp [degIntegral, mul_assoc, Finset.mul_sum]

end FintypeMeasure

section FiniteCalculus

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The discrete divergence $\nabla \cdot i(v)$ of an edge field `i : G.edgeSet → ℝ` at vertex
`v`. Yields `0` at isolated vertices (`G.degree v = 0`). -/
noncomputable def div (o : EdgeOrientation G) (i : G.edgeSet → ℝ) (v : V) : ℝ :=
  ((∑ e : G.edgeSet with o.src e = v, i e) -
    (∑ e : G.edgeSet with o.dst e = v, i e)) / (G.degree v : ℝ)

theorem div_def (o : EdgeOrientation G) (i : G.edgeSet → ℝ) (v : V) :
    div o i v = ((∑ e : G.edgeSet with o.src e = v, i e) -
      (∑ e : G.edgeSet with o.dst e = v, i e)) / (G.degree v : ℝ) :=
  rfl

theorem div_mul_degree (o : EdgeOrientation G) (i : G.edgeSet → ℝ) (v : V) :
    div o i v * (G.degree v : ℝ) =
      (∑ e : G.edgeSet with o.src e = v, i e) -
        (∑ e : G.edgeSet with o.dst e = v, i e) := by
  by_cases hdeg : G.degree v = 0
  · have h1 : ∀ e ∈ Finset.univ, o.src e ≠ v := fun e _ h =>
      (Nat.ne_of_gt (degree_pos_of_src_eq o h)) hdeg
    have h2 : ∀ e ∈ Finset.univ, o.dst e ≠ v := fun e _ h =>
      (Nat.ne_of_gt (degree_pos_of_dst_eq o h)) hdeg
    simp [div, hdeg, Finset.filter_eq_empty_iff.mpr h1, Finset.filter_eq_empty_iff.mpr h2]
  · rw [div, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hdeg)]

theorem div_eq_sum_normal (o : EdgeOrientation G) (i : G.edgeSet → ℝ) (v : V) :
    div o i v = (∑ e ∈ incidenceEdges G v, i e * normal o {v} e) / (G.degree v : ℝ) := by
  rw [div, incidenceEdges_eq_filter_src_disjUnion_dst G o v, Finset.sum_disjUnion]
  congr 1
  have h1 : ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet => o.src e = v),
      i e * normal o {v} e = ∑ e : G.edgeSet with o.src e = v, i e := by
    refine Finset.sum_congr rfl fun e he => ?_
    have hsrc : o.src e = v := (Finset.mem_filter.mp he).2
    have hdst : o.dst e ≠ v := fun h => o.src_ne_dst e (hsrc.trans h.symm)
    rw [normal_of_src_mem_dst_notMem (by simp [hsrc]) (by simp [hdst]), mul_one]
  have h2 : ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet => o.dst e = v),
      i e * normal o {v} e = - ∑ e : G.edgeSet with o.dst e = v, i e := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have hdst : o.dst e = v := (Finset.mem_filter.mp he).2
    have hsrc : o.src e ≠ v := fun h => o.src_ne_dst e (h.trans hdst.symm)
    rw [normal_of_dst_mem_src_notMem (by simp [hdst]) (by simp [hsrc])]
    ring
  rw [h1, h2, sub_eq_add_neg]

@[simp]
theorem div_add (o : EdgeOrientation G) (i j : G.edgeSet → ℝ) (v : V) :
    div o (i + j) v = div o i v + div o j v := by
  simp only [div, Pi.add_apply, Finset.sum_add_distrib]
  ring

@[simp]
theorem div_sub (o : EdgeOrientation G) (i j : G.edgeSet → ℝ) (v : V) :
    div o (i - j) v = div o i v - div o j v := by
  simp only [div, Pi.sub_apply, Finset.sum_sub_distrib]
  ring

@[simp]
theorem div_neg (o : EdgeOrientation G) (i : G.edgeSet → ℝ) (v : V) :
    div o (-i) v = -div o i v := by
  simp only [div, Pi.neg_apply, Finset.sum_neg_distrib]
  ring

@[simp]
theorem div_smul (o : EdgeOrientation G) (c : ℝ) (i : G.edgeSet → ℝ) (v : V) :
    div o (c • i) v = c * div o i v := by
  simp only [div, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- The boundary flux integral $\int_{\partial D} i \cdot \nu \, dS =
\sum_{e \in \partial D} i(e) \nu_D(e)$. -/
noncomputable def boundaryIntegral (o : EdgeOrientation G) (D : Finset V)
    (i : G.edgeSet → ℝ) : ℝ :=
  ∑ e ∈ edgeBoundary o D, i e * normal o D e

theorem boundaryIntegral_def (o : EdgeOrientation G) (D : Finset V) (i : G.edgeSet → ℝ) :
    boundaryIntegral o D i = ∑ e ∈ edgeBoundary o D, i e * normal o D e :=
  rfl

@[simp]
theorem boundaryIntegral_empty (o : EdgeOrientation G) (i : G.edgeSet → ℝ) :
    boundaryIntegral o ∅ i = 0 := by
  simp [boundaryIntegral, edgeBoundary]

@[simp]
theorem boundaryIntegral_add (o : EdgeOrientation G) (D : Finset V) (i j : G.edgeSet → ℝ) :
    boundaryIntegral o D (i + j) = boundaryIntegral o D i + boundaryIntegral o D j := by
  simp [boundaryIntegral, add_mul, Finset.sum_add_distrib]

@[simp]
theorem boundaryIntegral_sub (o : EdgeOrientation G) (D : Finset V) (i j : G.edgeSet → ℝ) :
    boundaryIntegral o D (i - j) = boundaryIntegral o D i - boundaryIntegral o D j := by
  simp [boundaryIntegral, sub_mul, Finset.sum_sub_distrib]

@[simp]
theorem boundaryIntegral_smul (o : EdgeOrientation G) (D : Finset V) (c : ℝ)
    (i : G.edgeSet → ℝ) :
    boundaryIntegral o D (c • i) = c * boundaryIntegral o D i := by
  simp [boundaryIntegral, mul_assoc, Finset.mul_sum]

/-- **Divergence's Theorem on graphs**: for any edge field `i` and vertex subset `D`, the
degree-weighted integral of `div o i` over `D` equals the boundary flux integral of `i` over
`edgeBoundary o D`. -/
theorem degIntegral_div_eq_boundaryIntegral (o : EdgeOrientation G) (D : Finset V)
    (i : G.edgeSet → ℝ) :
    degIntegral G D (div o i) = boundaryIntegral o D i := by
  rw [degIntegral]
  simp_rw [div_mul_degree o i, Finset.sum_sub_distrib]
  have hsrc : ∑ v ∈ D, ∑ e : G.edgeSet with o.src e = v, i e =
      ∑ e : G.edgeSet, if o.src e ∈ D then i e else 0 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp
  have hdst : ∑ v ∈ D, ∑ e : G.edgeSet with o.dst e = v, i e =
      ∑ e : G.edgeSet, if o.dst e ∈ D then i e else 0 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp
  have hbd : boundaryIntegral o D i = ∑ e : G.edgeSet, i e * normal o D e := by
    rw [boundaryIntegral]
    refine Finset.sum_subset (Finset.subset_univ (edgeBoundary o D)) fun e _ he => ?_
    rw [normal_of_notMem_edgeBoundary o he, mul_zero]
  rw [hsrc, hdst, ← Finset.sum_sub_distrib, hbd]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [normal_eq_indicator_sub]
  by_cases h1 : o.src e ∈ D <;> by_cases h2 : o.dst e ∈ D <;> simp [h1, h2]

/-- The local inner product $(i \cdot j)(v) = \frac{1}{2 \deg_G(v)} \sum_{e \in \partial\{v\}}
i(e) j(e)$ of two edge fields at vertex `v`. Yields `0` when `G.degree v = 0`. -/
noncomputable def edgeDot (o : EdgeOrientation G) (i j : G.edgeSet → ℝ) (v : V) : ℝ :=
  (∑ e : G.edgeSet with o.src e = v ∨ o.dst e = v, i e * j e) / (2 * (G.degree v : ℝ))

theorem edgeDot_def (o : EdgeOrientation G) (i j : G.edgeSet → ℝ) (v : V) :
    edgeDot o i j v = (∑ e ∈ incidenceEdges G v, i e * j e) / (2 * (G.degree v : ℝ)) := by
  have hfilt : (Finset.univ.filter fun e : G.edgeSet => o.src e = v ∨ o.dst e = v) =
      incidenceEdges G v := by
    ext e
    simp [mem_incidenceEdges_iff_src_or_dst G o]
  rw [edgeDot, hfilt]

theorem edgeDot_comm (o : EdgeOrientation G) (i j : G.edgeSet → ℝ) (v : V) :
    edgeDot o i j v = edgeDot o j i v := by
  simp only [edgeDot_def, mul_comm (i _) (j _)]

theorem edgeDot_self_nonneg (o : EdgeOrientation G) (i : G.edgeSet → ℝ) (v : V) :
    0 ≤ edgeDot o i i v := by
  rw [edgeDot_def]
  refine div_nonneg (Finset.sum_nonneg fun e _ => mul_self_nonneg (i e)) ?_
  positivity

/-- Discrete product rule for the divergence of `edgeAvg o U * i`. -/
theorem div_edgeAvg_mul (o : EdgeOrientation G) (U : V → ℝ) (i : G.edgeSet → ℝ) (v : V) :
    div o (fun e => edgeAvg o U e * i e) v =
      U v * div o i v + edgeDot o i (grad o U) v := by
  by_cases hdeg : G.degree v = 0
  · simp [div, edgeDot_def, hdeg]
  · have hdeg' : (G.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg
    have hnum1 : 2 * ∑ e : G.edgeSet with o.src e = v, edgeAvg o U e * i e =
        2 * U v * (∑ e : G.edgeSet with o.src e = v, i e) +
          ∑ e : G.edgeSet with o.src e = v, i e * grad o U e := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e he => ?_
      have hsrc : o.src e = v := (Finset.mem_filter.mp he).2
      rw [edgeAvg, grad, hsrc]
      ring
    have hnum2 : 2 * ∑ e : G.edgeSet with o.dst e = v, edgeAvg o U e * i e =
        2 * U v * (∑ e : G.edgeSet with o.dst e = v, i e) -
          ∑ e : G.edgeSet with o.dst e = v, i e * grad o U e := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e he => ?_
      have hdst : o.dst e = v := (Finset.mem_filter.mp he).2
      rw [edgeAvg, grad, hdst]
      ring
    have hinc : (∑ e : G.edgeSet with o.src e = v, i e * grad o U e) +
        (∑ e : G.edgeSet with o.dst e = v, i e * grad o U e) =
        ∑ e ∈ incidenceEdges G v, i e * grad o U e := by
      rw [incidenceEdges_eq_filter_src_disjUnion_dst G o v, Finset.sum_disjUnion]
    rw [div, div, edgeDot_def]
    field_simp
    linarith [hnum1, hnum2, hinc]

/-- **Integration by Parts on graphs**: for any scalar field `U`, edge field `i`, and vertex
subset `D`, $\int_D U (\nabla \cdot i) = \int_{\partial D} (\overline{U} i \cdot \nu) -
\int_D (i \cdot DU)$. -/
theorem degIntegral_mul_div_eq_boundaryIntegral_sub (o : EdgeOrientation G) (D : Finset V)
    (U : V → ℝ) (i : G.edgeSet → ℝ) :
    degIntegral G D (fun v => U v * div o i v) =
      boundaryIntegral o D (fun e => edgeAvg o U e * i e) -
        degIntegral G D (edgeDot o i (grad o U)) := by
  have hdiv := degIntegral_div_eq_boundaryIntegral o D (fun e => edgeAvg o U e * i e)
  have hprod : degIntegral G D (div o (fun e => edgeAvg o U e * i e)) =
      degIntegral G D (fun v => U v * div o i v) +
        degIntegral G D (edgeDot o i (grad o U)) := by
    simp only [degIntegral]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [div_edgeAvg_mul o U i v, add_mul]
  linarith

end FiniteCalculus

end VectorCalculus

/-! ### Discrete Laplacian, Subharmonicity, and Maximum Principle -/

section LaplacianBasics

variable {V : Type*} [Fintype V]

/-- The discrete Laplacian $\Delta U(v) = \frac{1}{\deg_G(v)} \sum_{w \sim v} (U(w) - U(v))$
at vertex `v`. Yields `0` when `G.degree v = 0`. -/
noncomputable def laplacian (G : SimpleGraph V) [DecidableRel G.Adj] (U : V → ℝ) (v : V) : ℝ :=
  (∑ w ∈ G.neighborFinset v, (U w - U v)) / (G.degree v : ℝ)

theorem laplacian_def (G : SimpleGraph V) [DecidableRel G.Adj] (U : V → ℝ) (v : V) :
    laplacian G U v = (∑ w ∈ G.neighborFinset v, (U w - U v)) / (G.degree v : ℝ) :=
  rfl

theorem laplacian_mul_degree (G : SimpleGraph V) [DecidableRel G.Adj] (U : V → ℝ) (v : V) :
    laplacian G U v * (G.degree v : ℝ) = ∑ w ∈ G.neighborFinset v, (U w - U v) := by
  by_cases hdeg : G.degree v = 0
  · simp [laplacian, hdeg, Finset.card_eq_zero.mp hdeg]
  · rw [laplacian, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hdeg)]

theorem laplacian_eq_neighbor_avg_sub (G : SimpleGraph V) [DecidableRel G.Adj] (U : V → ℝ)
    {v : V} (hdeg : 0 < G.degree v) :
    laplacian G U v = (∑ w ∈ G.neighborFinset v, U w) / (G.degree v : ℝ) - U v := by
  have hdeg' : (G.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdeg)
  rw [laplacian, Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree,
    nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hdeg']

@[simp]
theorem laplacian_add (G : SimpleGraph V) [DecidableRel G.Adj] (u w : V → ℝ) (v : V) :
    laplacian G (u + w) v = laplacian G u v + laplacian G w v := by
  simp only [laplacian, Pi.add_apply]
  have hsum : ∑ x ∈ G.neighborFinset v, (u x + w x - (u v + w v)) =
      (∑ x ∈ G.neighborFinset v, (u x - u v)) + ∑ x ∈ G.neighborFinset v, (w x - w v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsum, add_div]

@[simp]
theorem laplacian_sub (G : SimpleGraph V) [DecidableRel G.Adj] (u w : V → ℝ) (v : V) :
    laplacian G (u - w) v = laplacian G u v - laplacian G w v := by
  simp only [laplacian, Pi.sub_apply]
  have hsum : ∑ x ∈ G.neighborFinset v, (u x - w x - (u v - w v)) =
      (∑ x ∈ G.neighborFinset v, (u x - u v)) - ∑ x ∈ G.neighborFinset v, (w x - w v) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsum, sub_div]

@[simp]
theorem laplacian_neg (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ) (v : V) :
    laplacian G (-u) v = -laplacian G u v := by
  simp only [laplacian, Pi.neg_apply]
  have hsum : ∑ x ∈ G.neighborFinset v, (-u x - -u v) =
      - ∑ x ∈ G.neighborFinset v, (u x - u v) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsum, neg_div]

@[simp]
theorem laplacian_smul (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (u : V → ℝ) (v : V) :
    laplacian G (c • u) v = c * laplacian G u v := by
  simp only [laplacian, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ x ∈ G.neighborFinset v, (c * u x - c * u v) =
      c * ∑ x ∈ G.neighborFinset v, (u x - u v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsum, mul_div_assoc]

@[simp]
theorem laplacian_const (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (v : V) :
    laplacian G (fun _ => c) v = 0 := by
  simp [laplacian]

/-- `U` is subharmonic on `D` if `0 ≤ laplacian G U v` for every `v ∈ D`. -/
def IsSubharmonicOn (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (U : V → ℝ) : Prop :=
  ∀ v ∈ D, 0 ≤ laplacian G U v

/-- `U` is superharmonic on `D` if `laplacian G U v ≤ 0` for every `v ∈ D`. -/
def IsSuperharmonicOn (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (U : V → ℝ) : Prop :=
  ∀ v ∈ D, laplacian G U v ≤ 0

/-- `U` is harmonic on `D` if `laplacian G U v = 0` for every `v ∈ D`. -/
def IsHarmonicOn (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (U : V → ℝ) : Prop :=
  ∀ v ∈ D, laplacian G U v = 0

theorem isSubharmonicOn_def (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (U : V → ℝ) :
    IsSubharmonicOn G D U ↔ ∀ v ∈ D, 0 ≤ laplacian G U v :=
  Iff.rfl

theorem isSuperharmonicOn_def (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (U : V → ℝ) : IsSuperharmonicOn G D U ↔ ∀ v ∈ D, laplacian G U v ≤ 0 :=
  Iff.rfl

theorem isHarmonicOn_def (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (U : V → ℝ) :
    IsHarmonicOn G D U ↔ ∀ v ∈ D, laplacian G U v = 0 :=
  Iff.rfl

theorem isHarmonicOn_iff_sub_and_super (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (U : V → ℝ) : IsHarmonicOn G D U ↔ IsSubharmonicOn G D U ∧ IsSuperharmonicOn G D U := by
  refine ⟨fun h => ⟨fun v hv => le_of_eq (h v hv).symm, fun v hv => le_of_eq (h v hv)⟩, ?_⟩
  rintro ⟨hsub, hsup⟩ v hv
  exact le_antisymm (hsup v hv) (hsub v hv)

theorem isSuperharmonicOn_iff_neg_subharmonic (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (U : V → ℝ) :
    IsSuperharmonicOn G D U ↔ IsSubharmonicOn G D (-U) := by
  simp [IsSuperharmonicOn, IsSubharmonicOn]

theorem isSubharmonicOn_iff_neg_superharmonic (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (U : V → ℝ) :
    IsSubharmonicOn G D U ↔ IsSuperharmonicOn G D (-U) := by
  simp [IsSubharmonicOn, IsSuperharmonicOn]

theorem isHarmonicOn_const (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (c : ℝ) :
    IsHarmonicOn G D (fun _ => c) := fun _ _ => laplacian_const G c _

theorem isSubharmonicOn_const (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (c : ℝ) :
    IsSubharmonicOn G D (fun _ => c) := fun _ _ => le_of_eq (laplacian_const G c _).symm

theorem IsSubharmonicOn.mono {G : SimpleGraph V} [DecidableRel G.Adj] {D D' : Finset V}
    {U : V → ℝ} (hsub : IsSubharmonicOn G D U) (hD : D' ⊆ D) : IsSubharmonicOn G D' U :=
  fun v hv => hsub v (hD hv)

theorem IsSuperharmonicOn.mono {G : SimpleGraph V} [DecidableRel G.Adj] {D D' : Finset V}
    {U : V → ℝ} (hsup : IsSuperharmonicOn G D U) (hD : D' ⊆ D) : IsSuperharmonicOn G D' U :=
  fun v hv => hsup v (hD hv)

theorem IsHarmonicOn.mono {G : SimpleGraph V} [DecidableRel G.Adj] {D D' : Finset V}
    {U : V → ℝ} (hharm : IsHarmonicOn G D U) (hD : D' ⊆ D) : IsHarmonicOn G D' U :=
  fun v hv => hharm v (hD hv)

theorem IsSubharmonicOn.add {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V} {u w : V → ℝ}
    (hu : IsSubharmonicOn G D u) (hw : IsSubharmonicOn G D w) : IsSubharmonicOn G D (u + w) :=
  fun v hv => by rw [laplacian_add]; exact add_nonneg (hu v hv) (hw v hv)

theorem IsSubharmonicOn.smul {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V} {c : ℝ}
    {u : V → ℝ} (hc : 0 ≤ c) (hu : IsSubharmonicOn G D u) : IsSubharmonicOn G D (c • u) :=
  fun v hv => by rw [laplacian_smul]; exact mul_nonneg hc (hu v hv)

theorem IsHarmonicOn.sub {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V} {u w : V → ℝ}
    (hu : IsHarmonicOn G D u) (hw : IsHarmonicOn G D w) : IsHarmonicOn G D (u - w) :=
  fun v hv => by rw [laplacian_sub, hu v hv, hw v hv, sub_self]

theorem degree_mul_le_sum_neighbor_of_subharmonic (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : Finset V} {U : V → ℝ} (hsub : IsSubharmonicOn G D U) {v : V} (hv : v ∈ D) :
    (G.degree v : ℝ) * U v ≤ ∑ w ∈ G.neighborFinset v, U w := by
  have hnonneg : 0 ≤ ∑ w ∈ G.neighborFinset v, (U w - U v) := by
    rw [← laplacian_mul_degree G U v]
    exact mul_nonneg (hsub v hv) (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree,
    nsmul_eq_mul] at hnonneg
  linarith

/-- At any interior vertex `v ∈ D` of positive degree, a subharmonic function satisfies the
mean-value inequality `U v ≤ (∑ w ~ v, U w) / G.degree v`. -/
theorem le_neighbor_avg_of_subharmonic (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V}
    {U : V → ℝ} (hsub : IsSubharmonicOn G D U) {v : V} (hv : v ∈ D) (hdeg : 0 < G.degree v) :
    U v ≤ (∑ w ∈ G.neighborFinset v, U w) / (G.degree v : ℝ) := by
  have hlap := hsub v hv
  rw [laplacian_eq_neighbor_avg_sub G U hdeg] at hlap
  linarith

/-- On a connected graph, any vertex `v ∈ D` avoiding `infty` has positive degree, so a
subharmonic function on `D` satisfies the mean-value inequality at `v`. -/
theorem le_neighbor_avg_of_subharmonic_of_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hinfty : infty ∉ D) {U : V → ℝ}
    (hsub : IsSubharmonicOn G D U) {v : V} (hv : v ∈ D) :
    U v ≤ (∑ w ∈ G.neighborFinset v, U w) / (G.degree v : ℝ) := by
  have hne : v ≠ infty := fun h => hinfty (h ▸ hv)
  have hdeg : 0 < G.degree v := (hconn.preconnected v infty).degree_pos_left hne
  exact le_neighbor_avg_of_subharmonic G hsub hv hdeg

/-- At any interior vertex `v ∈ D` of positive degree, a superharmonic function is bounded below
by its neighbor average `(∑ w ~ v, U w) / G.degree v`. -/
theorem neighbor_avg_le_of_superharmonic (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V}
    {U : V → ℝ} (hsup : IsSuperharmonicOn G D U) {v : V} (hv : v ∈ D) (hdeg : 0 < G.degree v) :
    (∑ w ∈ G.neighborFinset v, U w) / (G.degree v : ℝ) ≤ U v := by
  have hlap := hsup v hv
  rw [laplacian_eq_neighbor_avg_sub G U hdeg] at hlap
  linarith

/-- At any interior vertex `v ∈ D` of positive degree, a harmonic function equals its neighbor
average `(∑ w ~ v, U w) / G.degree v`. -/
theorem eq_neighbor_avg_of_harmonic (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V}
    {U : V → ℝ} (hharm : IsHarmonicOn G D U) {v : V} (hv : v ∈ D) (hdeg : 0 < G.degree v) :
    U v = (∑ w ∈ G.neighborFinset v, U w) / (G.degree v : ℝ) := by
  have hlap := hharm v hv
  rw [laplacian_eq_neighbor_avg_sub G U hdeg] at hlap
  linarith

end LaplacianBasics

section MaximumPrinciple

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Identity $\nabla \cdot DU(v) = \Delta U(v)$ relating the divergence of the gradient to the
discrete Laplacian. -/
theorem div_grad_eq_laplacian (G : SimpleGraph V) [DecidableRel G.Adj] (o : EdgeOrientation G)
    (U : V → ℝ) (v : V) :
    div o (grad o U) v = laplacian G U v := by
  rw [div, laplacian]
  congr 1
  have hsrc : ∑ e : G.edgeSet with o.src e = v, grad o U e =
      ∑ e : G.edgeSet with o.src e = v, (U (o.dst e) - U v) := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [grad, (Finset.mem_filter.mp he).2]
  have hdst : - ∑ e : G.edgeSet with o.dst e = v, grad o U e =
      ∑ e : G.edgeSet with o.dst e = v, (U (o.src e) - U v) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [grad, (Finset.mem_filter.mp he).2]
    ring
  rw [sub_eq_add_neg, hsrc, hdst]
  exact sum_incidenceEdges_otherEnd G o v (fun w => U w - U v)

/-- Green's first identity on graphs: integration by parts specialized to `i = grad o W`. -/
theorem degIntegral_mul_laplacian_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : EdgeOrientation G) (D : Finset V) (U W : V → ℝ) :
    degIntegral G D (fun v => U v * laplacian G W v) =
      boundaryIntegral o D (fun e => edgeAvg o U e * grad o W e) -
        degIntegral G D (edgeDot o (grad o W) (grad o U)) := by
  simp_rw [← div_grad_eq_laplacian G o W]
  exact degIntegral_mul_div_eq_boundaryIntegral_sub o D U (grad o W)

private lemma exists_mem_vertexBoundary_eq_of_walk (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : Finset V} {U : V → ℝ} {M : ℝ} (hsub : IsSubharmonicOn G D U)
    (hmax : ∀ v ∈ D ∪ vertexBoundary G D, U v ≤ M) :
    ∀ {a b : V}, a ∈ D → b ∉ D → G.Walk a b → U a = M →
      ∃ w ∈ vertexBoundary G D, U w = M
  | a, _, ha, hb, .nil, _ => False.elim (hb ha)
  | a, _, ha, hb, .cons (v := c) hadj q, hUa => by
    have hle : ∀ z ∈ G.neighborFinset a, U z - U a ≤ 0 := by
      intro z hz
      have hadj_az : G.Adj a z := (G.mem_neighborFinset a z).mp hz
      have hz_cl : z ∈ D ∪ vertexBoundary G D := by
        by_cases hzD : z ∈ D
        · exact Finset.mem_union_left _ hzD
        · exact Finset.mem_union_right _
            ((mem_vertexBoundary_iff G).mpr ⟨hzD, a, ha, hadj_az.symm⟩)
      linarith [hmax z hz_cl]
    have hsum_nonneg : 0 ≤ ∑ z ∈ G.neighborFinset a, (U z - U a) := by
      rw [← laplacian_mul_degree G U a]
      exact mul_nonneg (hsub a ha) (Nat.cast_nonneg _)
    have hsum_zero : ∑ z ∈ G.neighborFinset a, (U z - U a) = 0 :=
      le_antisymm (Finset.sum_nonpos hle) hsum_nonneg
    have hzero : ∀ z ∈ G.neighborFinset a, U z - U a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos hle).mp hsum_zero
    have hUc : U c = M := by
      linarith [hzero c ((G.mem_neighborFinset a c).mpr hadj)]
    by_cases hc : c ∈ D
    · exact exists_mem_vertexBoundary_eq_of_walk G hsub hmax hc hb q hUc
    · exact ⟨c, (mem_vertexBoundary_iff G).mpr ⟨hc, a, ha, hadj.symm⟩, hUc⟩

/-- **Maximum Principle**: in a finite connected graph, any function `U` that is subharmonic on a
nonempty proper subset `D` (avoiding `infty`) attains its maximum on `D ∪ vertexBoundary G D` at
some boundary vertex in `vertexBoundary G D`. -/
theorem maximum_principle (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    {D : Finset V} (infty : V) (hD_ne : D.Nonempty) (hinfty : infty ∉ D) {U : V → ℝ}
    (hsub : IsSubharmonicOn G D U) :
    ∃ w ∈ vertexBoundary G D, ∀ v ∈ D ∪ vertexBoundary G D, U v ≤ U w := by
  have hcl_ne : (D ∪ vertexBoundary G D).Nonempty := hD_ne.mono Finset.subset_union_left
  obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := Finset.exists_max_image (D ∪ vertexBoundary G D) U hcl_ne
  rcases Finset.mem_union.mp hv₀_mem with hv₀_D | hv₀_bdy
  · obtain ⟨p⟩ := hconn.preconnected v₀ infty
    obtain ⟨w, hw_bdy, hw_eq⟩ :=
      exists_mem_vertexBoundary_eq_of_walk G hsub hv₀_max hv₀_D hinfty p rfl
    exact ⟨w, hw_bdy, fun v hv => hw_eq ▸ hv₀_max v hv⟩
  · exact ⟨v₀, hv₀_bdy, hv₀_max⟩

/-- Nonemptiness of the vertex boundary `vertexBoundary G D` for any nonempty proper subset
`D` (avoiding `infty`) in a finite connected graph. -/
theorem vertexBoundary_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    {D : Finset V} (infty : V) (hD_ne : D.Nonempty) (hinfty : infty ∉ D) :
    (vertexBoundary G D).Nonempty := by
  obtain ⟨w, hw, _⟩ := maximum_principle G hconn infty hD_ne hinfty (isSubharmonicOn_const G D 0)
  exact ⟨w, hw⟩

/-- **Minimum Principle**: in a finite connected graph, any function `U` that is superharmonic on a
nonempty proper subset `D` (avoiding `infty`) attains its minimum on `D ∪ vertexBoundary G D` at
some boundary vertex in `vertexBoundary G D`. -/
theorem minimum_principle (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    {D : Finset V} (infty : V) (hD_ne : D.Nonempty) (hinfty : infty ∉ D) {U : V → ℝ}
    (hsup : IsSuperharmonicOn G D U) :
    ∃ w ∈ vertexBoundary G D, ∀ v ∈ D ∪ vertexBoundary G D, U w ≤ U v := by
  have hsub : IsSubharmonicOn G D (-U) := (isSuperharmonicOn_iff_neg_subharmonic G D U).mp hsup
  obtain ⟨w, hw, hmax⟩ := maximum_principle G hconn infty hD_ne hinfty hsub
  refine ⟨w, hw, fun v hv => ?_⟩
  have hle := hmax v hv
  simp only [Pi.neg_apply] at hle
  linarith

/-- **Nonpositivity principle**: if `U` is subharmonic on `D` (avoiding `infty`) and nonpositive
on `vertexBoundary G D`, then `U ≤ 0` on `D ∪ vertexBoundary G D`. -/
theorem nonpos_of_subharmonic_of_boundary_nonpos (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hinfty : infty ∉ D) {U : V → ℝ}
    (hsub : IsSubharmonicOn G D U) (hbdy : ∀ y ∈ vertexBoundary G D, U y ≤ 0) :
    ∀ v ∈ D ∪ vertexBoundary G D, U v ≤ 0 := by
  by_cases hD_ne : D.Nonempty
  · obtain ⟨w, hw_bdy, hw_max⟩ := maximum_principle G hconn infty hD_ne hinfty hsub
    intro v hv
    exact (hw_max v hv).trans (hbdy w hw_bdy)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hD_ne]
    simp

/-- **Nonnegativity principle**: if `U` is superharmonic on `D` (avoiding `infty`) and nonnegative
on `vertexBoundary G D`, then `0 ≤ U` on `D ∪ vertexBoundary G D`. -/
theorem nonneg_of_superharmonic_of_boundary_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hinfty : infty ∉ D) {U : V → ℝ}
    (hsup : IsSuperharmonicOn G D U) (hbdy : ∀ y ∈ vertexBoundary G D, 0 ≤ U y) :
    ∀ v ∈ D ∪ vertexBoundary G D, 0 ≤ U v := by
  have hbdy' : ∀ y ∈ vertexBoundary G D, (-U) y ≤ 0 := fun y hy => by
    simp only [Pi.neg_apply]
    linarith [hbdy y hy]
  have hnp := nonpos_of_subharmonic_of_boundary_nonpos G hconn infty hinfty
    ((isSuperharmonicOn_iff_neg_subharmonic G D U).mp hsup) hbdy'
  intro v hv
  have hle := hnp v hv
  simp only [Pi.neg_apply] at hle
  linarith

/-- **Comparison principle**: if `laplacian G w ≤ laplacian G u` on `D` and `u ≤ w` on
`vertexBoundary G D`, then `u ≤ w` on `D ∪ vertexBoundary G D`. -/
theorem le_on_closure_of_laplacian_ge_of_le_on_boundary (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hinfty : infty ∉ D) {u w : V → ℝ}
    (hlap : ∀ v ∈ D, laplacian G w v ≤ laplacian G u v)
    (hbdy : ∀ y ∈ vertexBoundary G D, u y ≤ w y) :
    ∀ v ∈ D ∪ vertexBoundary G D, u v ≤ w v := by
  have hsub : IsSubharmonicOn G D (u - w) := fun v hv => by
    rw [laplacian_sub]
    linarith [hlap v hv]
  have hnp := nonpos_of_subharmonic_of_boundary_nonpos G hconn infty hinfty hsub
    (fun y hy => by simp only [Pi.sub_apply]; linarith [hbdy y hy])
  intro v hv
  have hv' := hnp v hv
  simp only [Pi.sub_apply] at hv'
  linarith

/-- **Dirichlet uniqueness**: if `u` and `w` have equal discrete Laplacian on a nonempty proper
subset `D` (avoiding `infty`) of a finite connected graph and agree on `vertexBoundary G D`, then
they agree on `D ∪ vertexBoundary G D`. -/
theorem eq_on_closure_of_laplacian_eq_of_eq_on_boundary (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hD_ne : D.Nonempty) (hinfty : infty ∉ D)
    {u w : V → ℝ} (hlap : ∀ v ∈ D, laplacian G u v = laplacian G w v)
    (hbdy : ∀ y ∈ vertexBoundary G D, u y = w y) :
    ∀ v ∈ D ∪ vertexBoundary G D, u v = w v := by
  have hharm : IsHarmonicOn G D (u - w) := fun v hv => by
    rw [laplacian_sub, hlap v hv, sub_self]
  have hsub : IsSubharmonicOn G D (u - w) :=
    ((isHarmonicOn_iff_sub_and_super G D (u - w)).mp hharm).1
  have hsup : IsSuperharmonicOn G D (u - w) :=
    ((isHarmonicOn_iff_sub_and_super G D (u - w)).mp hharm).2
  obtain ⟨y₁, hy₁_bdy, hy₁_max⟩ := maximum_principle G hconn infty hD_ne hinfty hsub
  obtain ⟨y₂, hy₂_bdy, hy₂_min⟩ := minimum_principle G hconn infty hD_ne hinfty hsup
  intro v hv
  have hle : u v - w v ≤ 0 := by
    have h1 := hy₁_max v hv
    simp only [Pi.sub_apply] at h1
    linarith [hbdy y₁ hy₁_bdy]
  have hge : 0 ≤ u v - w v := by
    have h2 := hy₂_min v hv
    simp only [Pi.sub_apply] at h2
    linarith [hbdy y₂ hy₂_bdy]
  linarith

/-- If `U` is harmonic on `D` (avoiding `infty`) and vanishes on `vertexBoundary G D`, then `U`
vanishes on `D ∪ vertexBoundary G D`. -/
theorem eq_zero_of_harmonic_of_boundary_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hD_ne : D.Nonempty) (hinfty : infty ∉ D)
    {U : V → ℝ} (hharm : IsHarmonicOn G D U) (hbdy : ∀ y ∈ vertexBoundary G D, U y = 0) :
    ∀ v ∈ D ∪ vertexBoundary G D, U v = 0 :=
  eq_on_closure_of_laplacian_eq_of_eq_on_boundary G hconn infty hD_ne hinfty
    (fun v hv => by rw [hharm v hv, laplacian_const]) hbdy

end MaximumPrinciple

section Examples

/-- Non-vacuity witness on `SimpleGraph.pathGraph 4`: the domain `D = {0, 1, 2}` avoiding
`infty = 3` has nonempty boundary `{3}`, and `U(k) = k` is subharmonic on `D`, attaining its
maximum at `3`. -/
theorem pathGraph_four_subharmonic_witness :
    let G := SimpleGraph.pathGraph 4
    let D : Finset (Fin 4) := {0, 1, 2}
    let U : Fin 4 → ℝ := fun k => (k : ℝ)
    G.Connected ∧ D.Nonempty ∧ (3 : Fin 4) ∉ D ∧
      IsSubharmonicOn G D U ∧ vertexBoundary G D = {3} ∧
      ∀ v ∈ D ∪ vertexBoundary G D, U v ≤ U 3 := by
  refine ⟨SimpleGraph.connected_pathGraph_add_one 3, ⟨0, by simp⟩, by decide, ?_, ?_, ?_⟩
  · intro v hv
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by simpa using hv
    rcases hv' with rfl | rfl | rfl
    · have hnbr : (SimpleGraph.pathGraph 4).neighborFinset 0 = {1} := by
        ext w; fin_cases w <;> simp [SimpleGraph.pathGraph_adj]
      have hdeg : (SimpleGraph.pathGraph 4).degree 0 = 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr]; simp
      simp [laplacian, hnbr, hdeg]
    · have hnbr : (SimpleGraph.pathGraph 4).neighborFinset 1 = {0, 2} := by
        ext w; fin_cases w <;> simp [SimpleGraph.pathGraph_adj]
      have hdeg : (SimpleGraph.pathGraph 4).degree 1 = 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr]; simp
      simp [laplacian, hnbr, hdeg]
    · have hnbr : (SimpleGraph.pathGraph 4).neighborFinset 2 = {1, 3} := by
        ext w; fin_cases w <;> simp [SimpleGraph.pathGraph_adj]
      have hdeg : (SimpleGraph.pathGraph 4).degree 2 = 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr]; simp
      simp [laplacian, hnbr, hdeg]; norm_num
  · ext w
    fin_cases w <;> simp [vertexBoundary, SimpleGraph.pathGraph_adj]
  · intro v _
    fin_cases v <;> norm_num

end Examples

end Papers.arxiv_2505_17289
