module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avi Kadria, Liam Roditty, Aaron Sidford,
   Virginia Vassilevska Williams, Uri Zwick, "Improved girth approximation in weighted
   undirected graphs", arXiv:2507.13869, https://arxiv.org/abs/2507.13869. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Cycle
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.WithBot

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Preliminaries for Weighted Girth Approximation (`arXiv:2507.13869`)

Core definitions and structural lemmas from Section 2 (`sec:prelim`) of Kadria, Roditty,
Sidford, Vassilevska Williams, and Zwick, *Improved girth approximation in weighted undirected
graphs* (`arXiv:2507.13869`), built on `SimpleGraph.WeightedGraph`, `SimpleGraph.walkLength`,
`SimpleGraph.vertexDist`, and `SimpleGraph.MetricGraph.IsShortestCycle` from `CslibFrontier`.

## Main definitions

- `weightedGirth`: length of a shortest simple cycle in a weighted graph (`0` if acyclic).
- `maxEdgeWeight`: maximum edge length `M(C)` along a walk or cycle `C`.
- `distToSet`: distance `δ(u, A)` from a vertex `u` to a finite vertex set `A` in `WithTop ℝ`.
- `distToEdge`: distance `δ(u, (v, w)) = min(δ(u, v), δ(u, w)) + ℓ(v, w)`.
- `ballVertices`, `ballGraph`, `openBallVertices`, `openBallGraph`: closed and open ball graphs
  `G_r(u)` and `G_{<r}(u)`.
- `VertexHierarchy`: nested hierarchy `V = A_0 ⊇ A_1 ⊇ ⋯ ⊇ A_k = ∅`, level `a(u)`, and closest
  witness `p_i(u)`.
- `clusterVertices`, `IsClusterDart`, `clusterGraph`, `clusterBallGraph`, `clusterOpenBallGraph`:
  Thorup–Zwick cluster graphs `CL(u)` and radius-truncated cluster subgraphs.

## Main results

- `cycle_subset_ballGraph`: Lemma `lem:main` (`main.tex:278-292`).
- `shortestPath_subset_cluster`: Lemma `L-shortest-path-cluster` (`main.tex:305-311`).
-/

public section

namespace Papers.arxiv_2507_13869

open SimpleGraph SimpleGraph.MetricGraph

universe u

section WeightedGirthAndMaxEdge

variable {V : Type u} (W : WeightedGraph V)

/-- The weighted girth of `W`: the infimum of lengths of simple cycles in `W.graph`
(`0` when `W.graph` is acyclic). -/
noncomputable def weightedGirth : ℝ :=
  sInf { r : ℝ | ∃ (v₀ : V) (c : W.graph.Walk v₀ v₀), c.IsCycle ∧ walkLength W.weight c = r }

/-- The maximum edge weight `M(p)` along a walk `p` (`0` for the nil walk). -/
def maxEdgeWeight {a b : V} (p : W.graph.Walk a b) : ℝ :=
  p.edges.foldr (fun e acc ↦ max (W.weight e) acc) 0

variable {W}

/-- Every simple cycle has length at least `weightedGirth W`. -/
theorem weightedGirth_le_walkLength {v₀ : V} {c : W.graph.Walk v₀ v₀} (hc : c.IsCycle) :
    weightedGirth W ≤ walkLength W.weight c := by
  refine csInf_le ⟨0, ?_⟩ ⟨v₀, c, hc, rfl⟩
  rintro _ ⟨_, c', _, rfl⟩
  exact walkLength_nonneg W.weight W.weight_nonneg c'

/-- Any shortest cycle achieves `weightedGirth W`. -/
theorem weightedGirth_eq_walkLength_of_isShortestCycle {v₀ : V} {c : W.graph.Walk v₀ v₀}
    (hc : IsShortestCycle W c) : weightedGirth W = walkLength W.weight c := by
  refine le_antisymm (weightedGirth_le_walkLength hc.1) ?_
  refine le_csInf ⟨walkLength W.weight c, v₀, c, hc.1, rfl⟩ ?_
  rintro _ ⟨_, c', hc', rfl⟩
  exact hc.2 c' hc'

/-- On a finite graph with a cycle, there exists a shortest cycle achieving `weightedGirth W`. -/
theorem exists_isShortestCycle_eq_weightedGirth [Finite V] (hc : ¬ W.graph.IsAcyclic) :
    ∃ (v₀ : V) (c : W.graph.Walk v₀ v₀),
      IsShortestCycle W c ∧ walkLength W.weight c = weightedGirth W := by
  obtain ⟨v₀, c, hsc⟩ := exists_isShortestCycle (W := W) hc
  exact ⟨v₀, c, hsc, (weightedGirth_eq_walkLength_of_isShortestCycle hsc).symm⟩

/-- On a finite graph containing a cycle, `weightedGirth W` is strictly positive. -/
theorem weightedGirth_pos [Finite V] (hc : ¬ W.graph.IsAcyclic) : 0 < weightedGirth W := by
  obtain ⟨_, c, hsc, hlen⟩ := exists_isShortestCycle_eq_weightedGirth (W := W) hc
  rw [← hlen]
  exact walkLength_pos_of_not_nil hsc.1.not_nil

private lemma foldr_max_nonneg (l : List (Sym2 V)) :
    0 ≤ l.foldr (fun e acc ↦ max (W.weight e) acc) 0 := by
  induction l with
  | nil => exact le_rfl
  | cons e es ih => exact le_max_of_le_right ih

private lemma le_foldr_max {l : List (Sym2 V)} {e : Sym2 V} (he : e ∈ l) :
    W.weight e ≤ l.foldr (fun x acc ↦ max (W.weight x) acc) 0 := by
  induction l with
  | nil => cases he
  | cons x xs ih =>
    simp only [List.mem_cons] at he
    simp only [List.foldr_cons]
    rcases he with rfl | hmem
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hmem)

private lemma exists_mem_eq_foldr_max {l : List (Sym2 V)} (hne : l ≠ [])
    (hpos : ∀ e ∈ l, 0 < W.weight e) :
    ∃ e ∈ l, W.weight e = l.foldr (fun x acc ↦ max (W.weight x) acc) 0 := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨x, List.mem_cons_self, ?_⟩
      simp only [List.foldr_cons, List.foldr_nil]
      exact (max_eq_left (hpos x List.mem_cons_self).le).symm
    | cons y ys =>
      obtain ⟨e, he, hval⟩ := ih (List.cons_ne_nil y ys)
        (fun z hz ↦ hpos z (List.mem_cons_of_mem x hz))
      simp only [List.foldr_cons]
      by_cases hle : W.weight x ≤ (y :: ys).foldr (fun z acc ↦ max (W.weight z) acc) 0
      · exact ⟨e, List.mem_cons_of_mem x he, hval.trans (max_eq_right hle).symm⟩
      · exact ⟨x, List.mem_cons_self, (max_eq_left (le_of_not_ge hle)).symm⟩

/-- `maxEdgeWeight` is always nonnegative. -/
theorem maxEdgeWeight_nonneg {a b : V} (p : W.graph.Walk a b) : 0 ≤ maxEdgeWeight W p :=
  foldr_max_nonneg p.edges

/-- Every edge on a walk has weight at most `maxEdgeWeight`. -/
theorem weight_le_maxEdgeWeight {a b : V} {p : W.graph.Walk a b} {e : Sym2 V}
    (he : e ∈ p.edges) : W.weight e ≤ maxEdgeWeight W p :=
  le_foldr_max he

/-- Every non-nil walk has an edge attaining `maxEdgeWeight`. -/
theorem exists_mem_edges_weight_eq_maxEdgeWeight {a b : V} {p : W.graph.Walk a b}
    (hp : ¬ p.Nil) : ∃ e ∈ p.edges, W.weight e = maxEdgeWeight W p := by
  have hne : p.edges ≠ [] := by
    cases p with
    | nil => exact absurd .nil hp
    | cons _ _ => simp
  refine exists_mem_eq_foldr_max hne fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ x y => exact W.weight_pos (p.edges_subset_edgeSet he)

/-- Every cycle has an adjacent pair `(x, y)` on the cycle attaining `maxEdgeWeight`. -/
theorem exists_adj_mem_edges_weight_eq_maxEdgeWeight {v₀ : V} {c : W.graph.Walk v₀ v₀}
    (hc : c.IsCycle) :
    ∃ x y : V, W.graph.Adj x y ∧ s(x, y) ∈ c.edges ∧ W.weight s(x, y) = maxEdgeWeight W c := by
  obtain ⟨e, he, hval⟩ := exists_mem_edges_weight_eq_maxEdgeWeight hc.not_nil
  induction e using Sym2.ind with
  | _ x y =>
    exact ⟨x, y, c.edges_subset_edgeSet he, he, hval⟩

/-- `maxEdgeWeight` of a cycle is strictly positive. -/
theorem maxEdgeWeight_pos {v₀ : V} {c : W.graph.Walk v₀ v₀} (hc : c.IsCycle) :
    0 < maxEdgeWeight W c := by
  obtain ⟨x, y, hadj, _, hval⟩ := exists_adj_mem_edges_weight_eq_maxEdgeWeight hc
  rw [← hval]
  exact W.weight_pos hadj

/-- Splitting a walk at any edge `s(x, y) ∈ p.edges` yields a prefix and suffix whose weights plus
`W.weight s(x, y)` sum to `walkLength W.weight p`. -/
theorem split_walk_at_edge {a b x y : V} (p : W.graph.Walk a b) (he : s(x, y) ∈ p.edges) :
    (∃ (p₁ : W.graph.Walk a x) (p₂ : W.graph.Walk y b),
        walkLength W.weight p₁ + W.weight s(x, y) + walkLength W.weight p₂ =
          walkLength W.weight p) ∨
    (∃ (p₁ : W.graph.Walk a y) (p₂ : W.graph.Walk x b),
        walkLength W.weight p₁ + W.weight s(x, y) + walkLength W.weight p₂ =
          walkLength W.weight p) := by
  induction p with
  | nil => simp at he
  | @cons u v w hadj q ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | hmem
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left
        refine ⟨.nil, q, ?_⟩
        simp [walkLength_cons]
      · right
        refine ⟨.nil, q, ?_⟩
        simp [walkLength_cons, Sym2.eq_swap]
    · rcases ih hmem with ⟨p₁, p₂, hlen⟩ | ⟨p₁, p₂, hlen⟩
      · left
        refine ⟨.cons hadj p₁, p₂, ?_⟩
        rw [walkLength_cons, walkLength_cons]
        linarith
      · right
        refine ⟨.cons hadj p₁, p₂, ?_⟩
        rw [walkLength_cons, walkLength_cons]
        linarith

private lemma path_last_edge_of_mem_edges_end {u w : V} (q : W.graph.Walk u w) (hq : q.IsPath)
    {t : V} (ht : s(w, t) ∈ q.edges) :
    ∃ (a : V) (ha : W.graph.Adj a w) (q₀ : W.graph.Walk u a),
      q = q₀.concat ha ∧ a = t := by
  induction q with
  | nil => simp at ht
  | @cons u₁ u₂ u₃ h₁ q₁ ih₁ =>
    rw [Walk.edges_cons, List.mem_cons] at ht
    rcases ht with heq1 | hmem1
    · rw [Sym2.eq_iff] at heq1
      rcases heq1 with ⟨h31, h2t⟩ | ⟨h32, h1t⟩
      · exfalso
        subst h31
        have hnd := hq.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (Walk.end_mem_support q₁)
      · subst h32
        cases q₁ with
        | nil => exact ⟨u₁, h₁, .nil, rfl, h1t.symm⟩
        | cons h₂ q₂ =>
          exfalso
          have hnd := (Walk.IsPath.of_cons hq).support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (Walk.end_mem_support q₂)
    · obtain ⟨a, ha, q₀, hq₁, rfl⟩ := ih₁ (Walk.IsPath.of_cons hq) hmem1
      exact ⟨a, ha, .cons h₁ q₀, by rw [hq₁]; rfl, rfl⟩

/-- Removing an edge `s(x, y)` from a cycle `c` yields a simple path between `x` and `y` avoiding
`s(x, y)` whose edges all belong to `c` and whose length is
`walkLength W.weight c - W.weight s(x, y)`. -/
theorem exists_isPath_of_cycle_remove_edge {v₀ x y : V} {c : W.graph.Walk v₀ v₀}
    (hc : c.IsCycle) (he : s(x, y) ∈ c.edges) :
    ∃ q : W.graph.Walk x y,
      q.IsPath ∧ s(x, y) ∉ q.edges ∧ (∀ e ∈ q.edges, e ∈ c.edges) ∧
        walkLength W.weight q + W.weight s(x, y) = walkLength W.weight c := by
  classical
  have hxy_adj : W.graph.Adj x y := c.edges_subset_edgeSet he
  have hxy_ne : x ≠ y := hxy_adj.ne
  have hx_mem : x ∈ c.support := Walk.fst_mem_support_of_mem_edges c he
  let cr : W.graph.Walk x x := c.rotate x hx_mem
  have hcr_cyc : cr.IsCycle := hc.rotate hx_mem
  have hcr_edges : cr.edges.Perm c.edges := (Walk.rotate_edges c x hx_mem).perm
  have hcr_len : walkLength W.weight cr = walkLength W.weight c := by
    unfold walkLength
    exact (hcr_edges.map W.weight).sum_eq
  have he_cr : s(x, y) ∈ cr.edges := hcr_edges.mem_iff.mpr he
  cases hcr_eq : cr with
  | nil =>
    rw [hcr_eq] at hcr_cyc
    exact absurd .nil hcr_cyc.not_nil
  | @cons _ z _ hadj p =>
    have hcr_tail_path : p.IsPath := by
      have hp' := hcr_cyc
      rw [hcr_eq] at hp'
      simpa using hp'.isPath_tail
    have hcr_nodup : (s(x, z) :: p.edges).Nodup := by
      have ht := hcr_cyc.isTrail.edges_nodup
      rw [hcr_eq, Walk.edges_cons] at ht
      exact ht
    have hcons_len : W.weight s(x, z) + walkLength W.weight p = walkLength W.weight c := by
      rw [← hcr_len, hcr_eq, walkLength_cons]
    have he_mem' : s(x, y) = s(x, z) ∨ s(x, y) ∈ p.edges := by
      rw [hcr_eq, Walk.edges_cons, List.mem_cons] at he_cr
      exact he_cr
    rcases he_mem' with heq | hmem_p
    · have hyz : y = z := by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨hxz, hyx⟩
        · exact h
        · exact absurd hyx.symm hxy_ne
      subst hyz
      refine ⟨p.reverse, hcr_tail_path.reverse, ?_, ?_, ?_⟩
      · rw [Walk.edges_reverse, List.mem_reverse]
        exact (List.nodup_cons.mp hcr_nodup).1
      · intro e he'
        rw [Walk.edges_reverse, List.mem_reverse] at he'
        exact hcr_edges.mem_iff.mp
          (by rw [hcr_eq, Walk.edges_cons]; exact List.mem_cons_of_mem _ he')
      · rw [walkLength_reverse]
        linarith
    · have hrev_cyc : cr.reverse.IsCycle := hcr_cyc.reverse
      have hrev_edges : cr.reverse.edges.Perm c.edges := by
        have h1 : cr.reverse.edges.Perm cr.edges := by
          rw [Walk.edges_reverse]
          exact List.reverse_perm _
        exact h1.trans hcr_edges
      have hrev_len : walkLength W.weight cr.reverse = walkLength W.weight c := by
        rw [walkLength_reverse, hcr_len]
      cases hrev_eq : cr.reverse with
      | nil =>
        rw [hrev_eq] at hrev_cyc
        exact absurd .nil hrev_cyc.not_nil
      | @cons _ z' _ hadj' p' =>
        have hp'_path : p'.IsPath := by
          have hp2 := hrev_cyc
          rw [hrev_eq] at hp2
          simpa using hp2.isPath_tail
        have hrev_nodup : (s(x, z') :: p'.edges).Nodup := by
          have ht := hrev_cyc.isTrail.edges_nodup
          rw [hrev_eq, Walk.edges_cons] at ht
          exact ht
        have hnot_in_p' : s(x, y) ∉ p'.edges := by
          intro hin
          obtain ⟨a, ha, q₀, hp'_eq, rfl⟩ := path_last_edge_of_mem_edges_end p' hp'_path hin
          have hfirst_cr : cr = Walk.cons ha.symm (q₀.reverse.concat hadj'.symm) := by
            have h1 : cr = cr.reverse.reverse := cr.reverse_reverse.symm
            rw [h1, hrev_eq, hp'_eq, Walk.reverse_cons, Walk.reverse_concat]
            rfl
          have heq_first : s(a, x) = s(x, z) := by
            have h2 := congrArg Walk.edges (hcr_eq.symm.trans hfirst_cr)
            simp only [Walk.edges_cons, List.cons.injEq] at h2
            rw [Sym2.eq_swap]
            exact h2.1.symm
          rw [Sym2.eq_swap] at heq_first
          exact (List.nodup_cons.mp hcr_nodup).1 (heq_first ▸ hmem_p)
        have he_rev : s(x, y) ∈ cr.reverse.edges := hrev_edges.mem_iff.mpr he
        rw [hrev_eq, Walk.edges_cons, List.mem_cons] at he_rev
        have heq' : s(x, y) = s(x, z') := he_rev.resolve_right hnot_in_p'
        have hyz' : y = z' := by
          rw [Sym2.eq_iff] at heq'
          rcases heq' with ⟨_, h⟩ | ⟨_, hyx⟩
          · exact h
          · exact absurd hyx.symm hxy_ne
        subst hyz'
        refine ⟨p'.reverse, hp'_path.reverse, ?_, ?_, ?_⟩
        · rw [Walk.edges_reverse, List.mem_reverse]
          exact (List.nodup_cons.mp hrev_nodup).1
        · intro e he'
          rw [Walk.edges_reverse, List.mem_reverse] at he'
          exact hrev_edges.mem_iff.mp
            (by rw [hrev_eq, Walk.edges_cons]; exact List.mem_cons_of_mem _ he')
        · rw [walkLength_reverse, ← hrev_len, hrev_eq, walkLength_cons]
          linarith

/-- On any cycle `c`, `maxEdgeWeight W c < walkLength W.weight c` because a cycle has at least
3 edges, all with strictly positive weights. -/
theorem maxEdgeWeight_lt_walkLength {v₀ : V} {c : W.graph.Walk v₀ v₀} (hc : c.IsCycle) :
    maxEdgeWeight W c < walkLength W.weight c := by
  obtain ⟨x, y, hadj, he, hval⟩ := exists_adj_mem_edges_weight_eq_maxEdgeWeight hc
  obtain ⟨q, -, -, -, hlen⟩ := exists_isPath_of_cycle_remove_edge hc he
  have hq_not_nil : ¬ q.Nil := by
    intro hnil
    cases q with
    | nil => exact hadj.ne rfl
    | cons _ _ => exact absurd hnil (by simp)
  have hq_pos : 0 < walkLength W.weight q := walkLength_pos_of_not_nil hq_not_nil
  linarith

end WeightedGirthAndMaxEdge

section DistanceAndBalls

variable {V : Type u} (W : WeightedGraph V)

/-- Distance `δ(u, A)` from vertex `u` to a finite vertex set `A`, taking value `⊤` when `A = ∅`. -/
noncomputable def distToSet (A : Finset V) (u : V) : WithTop ℝ :=
  A.inf fun v ↦ (vertexDist W.graph W.weight u v : WithTop ℝ)

/-- Distance `δ(u, (v, w)) = min(δ(u, v), δ(u, w)) + ℓ(v, w)` from a vertex `u` to an edge. -/
noncomputable def distToEdge (u : V) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun v w ↦ min (vertexDist W.graph W.weight u v) (vertexDist W.graph W.weight u w) +
      W.weight s(v, w), fun v w ↦ by dsimp only; rw [min_comm, Sym2.eq_swap]⟩ e

/-- Closed ball vertex set `V_r(u) = { v ∈ V | δ(u, v) ≤ r }`. -/
def ballVertices (u : V) (r : ℝ) : Set V :=
  { v : V | vertexDist W.graph W.weight u v ≤ r }

/-- Open ball vertex set `V_{<r}(u) = { v ∈ V | δ(u, v) < r }`. -/
def openBallVertices (u : V) (r : ℝ) : Set V :=
  { v : V | vertexDist W.graph W.weight u v < r }

/-- Closed ball graph `G_r(u) = (V_r(u), E_r(u))` viewed as a spanning subgraph of `W.graph`. -/
def ballGraph (u : V) (r : ℝ) : SimpleGraph V where
  Adj v w := W.graph.Adj v w ∧ distToEdge W u s(v, w) ≤ r
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

/-- Open ball graph `G_{<r}(u) = (V_{<r}(u), E_{<r}(u))` viewed as a spanning subgraph of
`W.graph`. -/
def openBallGraph (u : V) (r : ℝ) : SimpleGraph V where
  Adj v w := W.graph.Adj v w ∧ distToEdge W u s(v, w) < r
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

variable {W}

@[simp]
theorem distToSet_empty (u : V) : distToSet W ∅ u = ⊤ :=
  Finset.inf_empty

@[simp]
theorem distToEdge_mk (u v w : V) :
    distToEdge W u s(v, w) =
      min (vertexDist W.graph W.weight u v) (vertexDist W.graph W.weight u w) +
        W.weight s(v, w) := by
  simp [distToEdge]

theorem distToSet_le_of_mem {A : Finset V} {u v : V} (hv : v ∈ A) :
    distToSet W A u ≤ (vertexDist W.graph W.weight u v : WithTop ℝ) :=
  Finset.inf_le hv

theorem le_distToSet_iff {A : Finset V} {u : V} {d : WithTop ℝ} :
    d ≤ distToSet W A u ↔ ∀ v ∈ A, d ≤ (vertexDist W.graph W.weight u v : WithTop ℝ) :=
  Finset.le_inf_iff

theorem lt_distToSet_iff {A : Finset V} {u : V} {r : ℝ} :
    (r : WithTop ℝ) < distToSet W A u ↔ ∀ v ∈ A, r < vertexDist W.graph W.weight u v := by
  constructor
  · intro h v hv
    exact WithTop.coe_lt_coe.mp (lt_of_lt_of_le h (distToSet_le_of_mem hv))
  · intro h
    by_cases hA : A.Nonempty
    · obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_inf A hA
        (fun w ↦ (vertexDist W.graph W.weight u w : WithTop ℝ))
      change distToSet W A u = (vertexDist W.graph W.weight u v : WithTop ℝ) at heq
      rw [heq]
      exact WithTop.coe_lt_coe.mpr (h v hv)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA, distToSet_empty]
      exact WithTop.coe_lt_top r

theorem exists_mem_distToSet_eq {A : Finset V} (hA : A.Nonempty) (u : V) :
    ∃ v ∈ A, (vertexDist W.graph W.weight u v : WithTop ℝ) = distToSet W A u := by
  obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_inf A hA
    (fun w ↦ (vertexDist W.graph W.weight u w : WithTop ℝ))
  exact ⟨v, hv, heq.symm⟩

theorem distToSet_self_eq_zero {A : Finset V} {u : V} (hu : u ∈ A) :
    distToSet W A u = (0 : ℝ) := by
  refine le_antisymm ?_ ?_
  · exact (distToSet_le_of_mem hu).trans_eq (by rw [vertexDist_self W.weight_nonneg])
  · rw [le_distToSet_iff]
    intro v _
    exact WithTop.coe_le_coe.mpr (vertexDist_nonneg W.weight_nonneg u v)

theorem distToSet_anti {A B : Finset V} (hAB : A ⊆ B) (u : V) :
    distToSet W B u ≤ distToSet W A u :=
  Finset.inf_mono hAB

/-- Triangle inequality for vertex-to-set distance: `δ(u, A) ≤ δ(v, A) + δ(u, v)`. -/
theorem distToSet_triangle (A : Finset V) (u v : V) :
    distToSet W A u ≤ distToSet W A v + (vertexDist W.graph W.weight u v : WithTop ℝ) := by
  by_cases hA : A.Nonempty
  · obtain ⟨w, hw, heq⟩ := exists_mem_distToSet_eq (W := W) hA v
    rw [← heq]
    calc distToSet W A u
        ≤ (vertexDist W.graph W.weight u w : WithTop ℝ) := distToSet_le_of_mem hw
      _ ≤ ((vertexDist W.graph W.weight v w +
            vertexDist W.graph W.weight u v : ℝ) : WithTop ℝ) := by
          refine WithTop.coe_le_coe.mpr ?_
          have htri := vertexDist_triangle W.weight_nonneg (W.connected u v) (W.connected v w)
          linarith
      _ = (vertexDist W.graph W.weight v w : WithTop ℝ) +
            (vertexDist W.graph W.weight u v : WithTop ℝ) := WithTop.coe_add _ _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, distToSet_empty]
    simp

/-- Membership characterization of the closed ball `V_r(u)`. -/
theorem mem_ballVertices_iff {u v : V} {r : ℝ} :
    v ∈ ballVertices W u r ↔ vertexDist W.graph W.weight u v ≤ r :=
  Iff.rfl

/-- Characterization of adjacency in the closed ball graph `G_{≤r}(u)`. -/
theorem ballGraph_adj_iff {u v w : V} {r : ℝ} :
    (ballGraph W u r).Adj v w ↔ W.graph.Adj v w ∧ distToEdge W u s(v, w) ≤ r :=
  Iff.rfl

/-- Characterization of adjacency in the open ball graph `G_{<r}(u)`. -/
theorem openBallGraph_adj_iff {u v w : V} {r : ℝ} :
    (openBallGraph W u r).Adj v w ↔ W.graph.Adj v w ∧ distToEdge W u s(v, w) < r :=
  Iff.rfl

theorem ballGraph_le (u : V) (r : ℝ) : ballGraph W u r ≤ W.graph :=
  fun _ _ h ↦ h.1

theorem openBallGraph_le (u : V) (r : ℝ) : openBallGraph W u r ≤ W.graph :=
  fun _ _ h ↦ h.1

theorem openBallGraph_le_ballGraph (u : V) (r : ℝ) : openBallGraph W u r ≤ ballGraph W u r :=
  fun _ _ h ↦ ⟨h.1, h.2.le⟩

theorem ballGraph_mono (u : V) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    ballGraph W u r₁ ≤ ballGraph W u r₂ :=
  fun _ _ h ↦ ⟨h.1, h.2.trans hr⟩

/-- Both endpoints of an edge in `G_r(u)` lie in `V_r(u)`. -/
theorem ballGraph_adj_mem_ballVertices {u v w : V} {r : ℝ} (h : (ballGraph W u r).Adj v w) :
    v ∈ ballVertices W u r ∧ w ∈ ballVertices W u r := by
  have hle : min (vertexDist W.graph W.weight u v) (vertexDist W.graph W.weight u w) +
      W.weight s(v, w) ≤ r := by
    simpa [ballGraph] using h.2
  have hwpos : 0 ≤ W.weight s(v, w) := W.weight_nonneg h.1
  have htri_v : vertexDist W.graph W.weight u v ≤
      vertexDist W.graph W.weight u w + W.weight s(v, w) := by
    have h1 := vertexDist_triangle W.weight_nonneg (W.connected u w) (W.connected w v)
    have h2 := vertexDist_adj_le W.weight_nonneg h.1.symm
    rw [Sym2.eq_swap] at h2
    linarith
  have htri_w : vertexDist W.graph W.weight u w ≤
      vertexDist W.graph W.weight u v + W.weight s(v, w) := by
    have h1 := vertexDist_triangle W.weight_nonneg (W.connected u v) (W.connected v w)
    have h2 := vertexDist_adj_le W.weight_nonneg h.1
    linarith
  constructor
  · change vertexDist W.graph W.weight u v ≤ r
    rcases le_total (vertexDist W.graph W.weight u v) (vertexDist W.graph W.weight u w) with h1 | h2
    · rw [min_eq_left h1] at hle; linarith
    · rw [min_eq_right h2] at hle; linarith
  · change vertexDist W.graph W.weight u w ≤ r
    rcases le_total (vertexDist W.graph W.weight u v) (vertexDist W.graph W.weight u w) with h1 | h2
    · rw [min_eq_left h1] at hle; linarith
    · rw [min_eq_right h2] at hle; linarith

/-- **Lemma `lem:main`** (`main.tex:278-292`): If `C` is a cycle in `W` intersecting `V_r(u)`
(for any `r ≥ 0`, generalizing `r > 0`), then every edge and vertex of `C` lies in
`G_{r + (ℓ(C) + M(C)) / 2}(u)`. -/
theorem cycle_subset_ballGraph {v₀ u v : V} {r : ℝ} {c : W.graph.Walk v₀ v₀}
    (hc : c.IsCycle) (hv_mem : v ∈ c.support) (hv_ball : v ∈ ballVertices W u r) :
    (∀ x y : V, s(x, y) ∈ c.edges →
      (ballGraph W u (r + (walkLength W.weight c + maxEdgeWeight W c) / 2)).Adj x y) ∧
    (∀ z ∈ c.support,
      z ∈ ballVertices W u (r + (walkLength W.weight c + maxEdgeWeight W c) / 2)) := by
  classical
  have hedges : ∀ x y : V, s(x, y) ∈ c.edges →
      (ballGraph W u (r + (walkLength W.weight c + maxEdgeWeight W c) / 2)).Adj x y := by
    intro x y hxy
    have hadj : W.graph.Adj x y := c.edges_subset_edgeSet hxy
    refine ⟨hadj, ?_⟩
    rw [distToEdge_mk]
    let cr : W.graph.Walk v v := c.rotate v hv_mem
    have hcr_perm : cr.edges.Perm c.edges := (Walk.rotate_edges c v hv_mem).perm
    have hcr_len : walkLength W.weight cr = walkLength W.weight c := by
      unfold walkLength
      exact (hcr_perm.map W.weight).sum_eq
    have hxy_cr : s(x, y) ∈ cr.edges := hcr_perm.mem_iff.mpr hxy
    have hsum_le : vertexDist W.graph W.weight v x + W.weight s(x, y) +
        vertexDist W.graph W.weight v y ≤ walkLength W.weight c := by
      rcases split_walk_at_edge cr hxy_cr with ⟨p₁, p₂, hlen⟩ | ⟨p₁, p₂, hlen⟩
      · have h1 := vertexDist_le W.weight_nonneg p₁
        have h2 := vertexDist_le W.weight_nonneg p₂.reverse
        rw [walkLength_reverse] at h2
        linarith
      · have h1 := vertexDist_le W.weight_nonneg p₁
        have h2 := vertexDist_le W.weight_nonneg p₂.reverse
        rw [walkLength_reverse] at h2
        linarith
    have hmin_v : min (vertexDist W.graph W.weight v x) (vertexDist W.graph W.weight v y) ≤
        (walkLength W.weight c - W.weight s(x, y)) / 2 := by
      rcases le_total (vertexDist W.graph W.weight v x)
          (vertexDist W.graph W.weight v y) with h1 | h2
      · rw [min_eq_left h1]; linarith
      · rw [min_eq_right h2]; linarith
    have htri_x := vertexDist_triangle W.weight_nonneg (W.connected u v) (W.connected v x)
    have htri_y := vertexDist_triangle W.weight_nonneg (W.connected u v) (W.connected v y)
    have hmin_u : min (vertexDist W.graph W.weight u x) (vertexDist W.graph W.weight u y) ≤
        vertexDist W.graph W.weight u v +
          min (vertexDist W.graph W.weight v x) (vertexDist W.graph W.weight v y) := by
      rcases le_total (vertexDist W.graph W.weight v x)
          (vertexDist W.graph W.weight v y) with h1 | h2
      · rw [min_eq_left h1]; exact (min_le_left _ _).trans htri_x
      · rw [min_eq_right h2]; exact (min_le_right _ _).trans htri_y
    have hmax : W.weight s(x, y) ≤ maxEdgeWeight W c := weight_le_maxEdgeWeight hxy
    have huv : vertexDist W.graph W.weight u v ≤ r := hv_ball
    linarith
  refine ⟨hedges, fun z hz ↦ ?_⟩
  let cr : W.graph.Walk z z := c.rotate z hz
  have hcr_cyc : cr.IsCycle := hc.rotate hz
  have hcr_perm : cr.edges.Perm c.edges := (Walk.rotate_edges c z hz).perm
  cases hcr_eq : cr with
  | nil =>
    rw [hcr_eq] at hcr_cyc
    exact absurd .nil hcr_cyc.not_nil
  | @cons _ w _ hadj _ =>
    have hmem : s(z, w) ∈ c.edges := hcr_perm.mem_iff.mp (by rw [hcr_eq, Walk.edges_cons]; simp)
    exact (ballGraph_adj_mem_ballVertices (hedges z w hmem)).1

end DistanceAndBalls

section HierarchyAndClusters

variable {V : Type u}

/-- A nested hierarchy `V = A_0 ⊇ A_1 ⊇ ⋯ ⊇ A_k = ∅` of finite vertex sets (`k ≥ 1`). -/
@[ext]
structure VertexHierarchy (V : Type u) (k : ℕ) where
  /-- The number of levels `k` is at least `1`. -/
  hk : 1 ≤ k
  /-- The `i`-th vertex set `A_i` for `0 ≤ i ≤ k`. -/
  sets : Fin (k + 1) → Finset V
  /-- `A_0 = V`. -/
  mem_sets_zero : ∀ v : V, v ∈ sets 0
  /-- `A_k = ∅`. -/
  sets_last : sets (Fin.last k) = ∅
  /-- Monotonicity: `A_{i+1} ⊆ A_i`. -/
  antitone : ∀ i : Fin k, sets i.succ ⊆ sets i.castSucc

namespace VertexHierarchy

variable {k : ℕ} (H : VertexHierarchy V k)

/-- Monotonicity of the hierarchy sets across arbitrary indices `i ≤ j`. -/
theorem sets_subset_of_le {i j : Fin (k + 1)} (hij : i ≤ j) : H.sets j ⊆ H.sets i := by
  rcases i with ⟨a, ha⟩
  rcases j with ⟨b, hb⟩
  change a ≤ b at hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact Finset.Subset.rfl
  | succ d ih =>
    have h1 : a + d < k := by omega
    have hstep := H.antitone ⟨a + d, h1⟩
    exact hstep.trans (ih (by omega) (by omega))

/-- Every vertex belongs to `A_i \ A_{i+1}` for some unique `i : Fin k`. -/
theorem exists_level (u : V) :
    ∃ i : Fin k, u ∈ H.sets i.castSucc ∧ u ∉ H.sets i.succ := by
  classical
  have hex : ∃ j : ℕ, ∃ hj : j ≤ k, u ∉ H.sets ⟨j, Nat.lt_succ_of_le hj⟩ :=
    ⟨k, le_rfl, by rw [show (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (k + 1)) = Fin.last k from rfl,
      H.sets_last]; simp⟩
  let m := Nat.find hex
  have hm_spec : ∃ hj : m ≤ k, u ∉ H.sets ⟨m, Nat.lt_succ_of_le hj⟩ := Nat.find_spec hex
  obtain ⟨hm_le, hm_not⟩ := hm_spec
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hmem0 : u ∈ H.sets ⟨m, Nat.lt_succ_of_le hm_le⟩ := by
      have : (⟨m, Nat.lt_succ_of_le hm_le⟩ : Fin (k + 1)) = 0 := Fin.ext hm0
      rw [this]
      exact H.mem_sets_zero u
    exact hm_not hmem0
  refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
  · by_contra hnot
    have hlt : m - 1 < m := by omega
    exact Nat.find_min hex hlt ⟨by omega, hnot⟩
  · have hsucc_eq : (⟨m - 1, by omega⟩ : Fin k).succ = ⟨m, Nat.lt_succ_of_le hm_le⟩ := by
      ext
      simp only [Fin.val_succ]
      omega
    rw [hsucc_eq]
    exact hm_not

/-- The unique level `a(u) = i` such that `u ∈ A_i \ A_{i+1}`. -/
noncomputable def level (u : V) : Fin k :=
  (H.exists_level u).choose

theorem mem_sets_level (u : V) : u ∈ H.sets (H.level u).castSucc :=
  (H.exists_level u).choose_spec.1

theorem not_mem_sets_level_succ (u : V) : u ∉ H.sets (H.level u).succ :=
  (H.exists_level u).choose_spec.2

/-- Characterization of `H.level u`: `H.level u = i ↔ u ∈ A_i ∧ u ∉ A_{i+1}`. -/
theorem level_eq_iff (u : V) (i : Fin k) :
    H.level u = i ↔ u ∈ H.sets i.castSucc ∧ u ∉ H.sets i.succ := by
  constructor
  · rintro rfl; exact ⟨H.mem_sets_level u, H.not_mem_sets_level_succ u⟩
  · rintro ⟨hin, hout⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (H.level u).succ ≤ i.castSucc := by
        change (H.level u).val + 1 ≤ i.val
        exact hlt
      exact H.not_mem_sets_level_succ u (H.sets_subset_of_le hle hin)
    · have hle : i.succ ≤ (H.level u).castSucc := by
        change i.val + 1 ≤ (H.level u).val
        exact hgt
      exact hout (H.sets_subset_of_le hle (H.mem_sets_level u))

/-- Witness `p_i(u) ∈ A_i` minimizing `δ(u, v)` over `v ∈ A_i`, breaking ties lexicographically
under `[LinearOrder V]` (`none` when `A_i = ∅`). -/
noncomputable def closestInLevel [LinearOrder V] (W : WeightedGraph V)
    (i : Fin (k + 1)) (u : V) : Option V :=
  if h : (H.sets i).Nonempty then
    let mins := (H.sets i).filter fun v ↦
      (vertexDist W.graph W.weight u v : WithTop ℝ) = distToSet W (H.sets i) u
    have hmins : mins.Nonempty := by
      obtain ⟨v, hv, heq⟩ := exists_mem_distToSet_eq (W := W) h u
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, heq⟩⟩
    some (mins.min' hmins)
  else
    none

theorem closestInLevel_isSome_iff [LinearOrder V] (W : WeightedGraph V)
    (i : Fin (k + 1)) (u : V) :
    (H.closestInLevel W i u).isSome ↔ (H.sets i).Nonempty := by
  unfold closestInLevel
  split_ifs with h <;> simp [h]

theorem closestInLevel_mem [LinearOrder V] {W : WeightedGraph V} {i : Fin (k + 1)} {u v : V}
    (hv : H.closestInLevel W i u = some v) : v ∈ H.sets i := by
  unfold closestInLevel at hv
  split_ifs at hv with h
  · simp only [Option.some.injEq] at hv
    have hmem := Finset.min'_mem
      ((H.sets i).filter fun x ↦
        (vertexDist W.graph W.weight u x : WithTop ℝ) = distToSet W (H.sets i) u)
      (by
        obtain ⟨x, hx, heq⟩ := exists_mem_distToSet_eq (W := W) h u
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, heq⟩⟩)
    rw [hv] at hmem
    exact (Finset.mem_filter.mp hmem).1

theorem closestInLevel_dist [LinearOrder V] {W : WeightedGraph V} {i : Fin (k + 1)} {u v : V}
    (hv : H.closestInLevel W i u = some v) :
    (vertexDist W.graph W.weight u v : WithTop ℝ) = distToSet W (H.sets i) u := by
  unfold closestInLevel at hv
  split_ifs at hv with h
  · simp only [Option.some.injEq] at hv
    have hmem := Finset.min'_mem
      ((H.sets i).filter fun x ↦
        (vertexDist W.graph W.weight u x : WithTop ℝ) = distToSet W (H.sets i) u)
      (by
        obtain ⟨x, hx, heq⟩ := exists_mem_distToSet_eq (W := W) h u
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, heq⟩⟩)
    rw [hv] at hmem
    exact (Finset.mem_filter.mp hmem).2

end VertexHierarchy

variable (W : WeightedGraph V) {k : ℕ} (H : VertexHierarchy V k)

/-- Cluster vertex set `CL_V(u) = { v ∈ V | δ(u, v) < δ(v, A_{a(u)+1}) }`. -/
noncomputable def clusterVertices [Fintype V] (u : V) : Finset V :=
  let _ := Classical.decPred fun v : V ↦
    (vertexDist W.graph W.weight u v : WithTop ℝ) < distToSet W (H.sets (H.level u).succ) v
  Finset.univ.filter fun v ↦
    (vertexDist W.graph W.weight u v : WithTop ℝ) < distToSet W (H.sets (H.level u).succ) v

/-- Directed cluster edge predicate `(v, w) ∈ CL_E(u)` (`main.tex:299, 463`):
`W.graph.Adj v w` and `δ(u, v) + ℓ(v, w) < δ(w, A_{a(u)+1})`. -/
def IsClusterDart (u v w : V) : Prop :=
  W.graph.Adj v w ∧
    ((vertexDist W.graph W.weight u v + W.weight s(v, w) : ℝ) : WithTop ℝ) <
      distToSet W (H.sets (H.level u).succ) w

/-- Undirected cluster graph `CL(u)` whose edges are those admitting a cluster dart. -/
def clusterGraph (u : V) : SimpleGraph V where
  Adj v w := IsClusterDart W H u v w ∨ IsClusterDart W H u w v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.1.ne rfl) (fun h2 ↦ h2.1.ne rfl)⟩

/-- Radius-truncated cluster graph `CL_{≤r}(u)`: edges admitting a cluster dart `(v, w)` with
heap key `δ(u, v) + ℓ(v, w) ≤ r`. -/
def clusterBallGraph (u : V) (r : ℝ) : SimpleGraph V where
  Adj v w :=
    (IsClusterDart W H u v w ∧ vertexDist W.graph W.weight u v + W.weight s(v, w) ≤ r) ∨
    (IsClusterDart W H u w v ∧ vertexDist W.graph W.weight u w + W.weight s(w, v) ≤ r)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.1.1.ne rfl) (fun h2 ↦ h2.1.1.ne rfl)⟩

/-- Strict radius-truncated cluster graph `CL_{<r}(u)`: edges admitting a cluster dart `(v, w)`
with heap key `δ(u, v) + ℓ(v, w) < r`. -/
def clusterOpenBallGraph (u : V) (r : ℝ) : SimpleGraph V where
  Adj v w :=
    (IsClusterDart W H u v w ∧ vertexDist W.graph W.weight u v + W.weight s(v, w) < r) ∨
    (IsClusterDart W H u w v ∧ vertexDist W.graph W.weight u w + W.weight s(w, v) < r)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.1.1.ne rfl) (fun h2 ↦ h2.1.1.ne rfl)⟩

variable {W H}

theorem mem_clusterVertices_iff [Fintype V] {u v : V} :
    v ∈ clusterVertices W H u ↔
      (vertexDist W.graph W.weight u v : WithTop ℝ) < distToSet W (H.sets (H.level u).succ) v := by
  simp [clusterVertices]

/-- Characterization of directed cluster edges `(v, w) ∈ CL_E(u)`. -/
theorem isClusterDart_iff {u v w : V} :
    IsClusterDart W H u v w ↔
      W.graph.Adj v w ∧
        ((vertexDist W.graph W.weight u v + W.weight s(v, w) : ℝ) : WithTop ℝ) <
          distToSet W (H.sets (H.level u).succ) w :=
  Iff.rfl

theorem self_mem_clusterVertices [Fintype V] (u : V) : u ∈ clusterVertices W H u := by
  rw [mem_clusterVertices_iff, vertexDist_self W.weight_nonneg, lt_distToSet_iff]
  intro w hw
  have hne : u ≠ w := fun h ↦ H.not_mem_sets_level_succ u (h ▸ hw)
  exact vertexDist_pos_of_ne W.weight_pos (W.connected u w) hne

/-- Both endpoints of any cluster dart `(v, w) ∈ CL_E(u)` belong to `CL_V(u)`. -/
theorem isClusterDart_endpoints_mem [Fintype V] {u v w : V} (h : IsClusterDart W H u v w) :
    v ∈ clusterVertices W H u ∧ w ∈ clusterVertices W H u := by
  rw [mem_clusterVertices_iff, mem_clusterVertices_iff]
  constructor
  · have htri := distToSet_triangle (W := W) (H.sets (H.level u).succ) w v
    have hlt : ((vertexDist W.graph W.weight u v + W.weight s(v, w) : ℝ) : WithTop ℝ) <
        distToSet W (H.sets (H.level u).succ) v +
          (vertexDist W.graph W.weight w v : WithTop ℝ) :=
      lt_of_lt_of_le h.2 htri
    rw [lt_distToSet_iff]
    intro a ha
    have hle : distToSet W (H.sets (H.level u).succ) v +
        (vertexDist W.graph W.weight w v : WithTop ℝ) ≤
        (vertexDist W.graph W.weight v a : WithTop ℝ) +
        (vertexDist W.graph W.weight w v : WithTop ℝ) :=
      add_le_add (distToSet_le_of_mem ha) le_rfl
    have h1 := lt_of_lt_of_le hlt hle
    rw [← WithTop.coe_add, WithTop.coe_lt_coe] at h1
    have hvw := vertexDist_adj_le W.weight_nonneg h.1.symm
    rw [Sym2.eq_swap] at hvw
    linarith
  · have htri := vertexDist_triangle W.weight_nonneg (W.connected u v) (W.connected v w)
    have hvw := vertexDist_adj_le W.weight_nonneg h.1
    exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr (by linarith)) h.2

/-- Characterization of adjacency in the undirected cluster graph `CL(u)`. -/
theorem clusterGraph_adj_iff {u v w : V} :
    (clusterGraph W H u).Adj v w ↔ IsClusterDart W H u v w ∨ IsClusterDart W H u w v :=
  Iff.rfl

/-- Characterization of adjacency in the closed radius-truncated cluster graph `CL_{≤r}(u)`. -/
theorem clusterBallGraph_adj_iff {u v w : V} {r : ℝ} :
    (clusterBallGraph W H u r).Adj v w ↔
      (IsClusterDart W H u v w ∧ vertexDist W.graph W.weight u v + W.weight s(v, w) ≤ r) ∨
      (IsClusterDart W H u w v ∧ vertexDist W.graph W.weight u w + W.weight s(w, v) ≤ r) :=
  Iff.rfl

/-- Characterization of adjacency in the strict radius-truncated cluster graph `CL_{<r}(u)`. -/
theorem clusterOpenBallGraph_adj_iff {u v w : V} {r : ℝ} :
    (clusterOpenBallGraph W H u r).Adj v w ↔
      (IsClusterDart W H u v w ∧ vertexDist W.graph W.weight u v + W.weight s(v, w) < r) ∨
      (IsClusterDart W H u w v ∧ vertexDist W.graph W.weight u w + W.weight s(w, v) < r) :=
  Iff.rfl

theorem clusterGraph_le (u : V) : clusterGraph W H u ≤ W.graph :=
  fun _ _ h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1.symm)

theorem clusterBallGraph_le_clusterGraph (u : V) (r : ℝ) :
    clusterBallGraph W H u r ≤ clusterGraph W H u :=
  fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1)

theorem clusterOpenBallGraph_le_clusterBallGraph (u : V) (r : ℝ) :
    clusterOpenBallGraph W H u r ≤ clusterBallGraph W H u r :=
  fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1.1, h1.2.le⟩) (fun h2 ↦ Or.inr ⟨h2.1, h2.2.le⟩)

theorem clusterBallGraph_mono (u : V) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    clusterBallGraph W H u r₁ ≤ clusterBallGraph W H u r₂ :=
  fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1.1, h1.2.trans hr⟩) (fun h2 ↦ Or.inr ⟨h2.1, h2.2.trans hr⟩)

/-- **Lemma `L-shortest-path-cluster`** (`main.tex:305-311`): If `v ∈ CL_V(u)` and `p` is a
shortest path from `u` to `v`, then every vertex on `p` belongs to `CL_V(u)`, and every edge
along `p` is a cluster dart in `CL(u)` with key at most `δ(u, v)`. -/
theorem shortestPath_subset_cluster [Fintype V] {u v : V} (hv : v ∈ clusterVertices W H u)
    (p : W.graph.Walk u v) (hp : walkLength W.weight p = vertexDist W.graph W.weight u v) :
    (∀ x ∈ p.support, x ∈ clusterVertices W H u) ∧
    (∀ x y : V, s(x, y) ∈ p.edges →
      (clusterBallGraph W H u (vertexDist W.graph W.weight u v)).Adj x y) := by
  classical
  have hv_lt : (vertexDist W.graph W.weight u v : WithTop ℝ) <
      distToSet W (H.sets (H.level u).succ) v :=
    mem_clusterVertices_iff.mp hv
  constructor
  · intro x hx
    rw [mem_clusterVertices_iff, lt_distToSet_iff]
    intro w hw
    have hvw : vertexDist W.graph W.weight u v < vertexDist W.graph W.weight v w := by
      rw [lt_distToSet_iff] at hv_lt
      exact hv_lt w hw
    have hsplit : walkLength W.weight (p.takeUntil x hx) + walkLength W.weight (p.dropUntil x hx) =
        walkLength W.weight p := by
      rw [← walkLength_append, Walk.take_spec]
    have hux : vertexDist W.graph W.weight u x ≤ walkLength W.weight (p.takeUntil x hx) :=
      vertexDist_le W.weight_nonneg _
    have hxv : vertexDist W.graph W.weight x v ≤ walkLength W.weight (p.dropUntil x hx) :=
      vertexDist_le W.weight_nonneg _
    have htri := vertexDist_triangle W.weight_nonneg (W.connected v x) (W.connected x w)
    rw [vertexDist_comm v x] at htri
    linarith
  · intro x y hxy
    rcases split_walk_at_edge p hxy with ⟨p₁, p₂, hlen⟩ | ⟨p₁, p₂, hlen⟩
    · left
      have h1 := vertexDist_le W.weight_nonneg p₁
      have h2 := vertexDist_le W.weight_nonneg p₂
      have h2_nn : 0 ≤ walkLength W.weight p₂ := walkLength_nonneg W.weight W.weight_nonneg p₂
      refine ⟨⟨p.edges_subset_edgeSet hxy, ?_⟩, by linarith⟩
      rw [lt_distToSet_iff]
      intro w hw
      rw [lt_distToSet_iff] at hv_lt
      have hvw := hv_lt w hw
      have htri := vertexDist_triangle W.weight_nonneg (W.connected v y) (W.connected y w)
      rw [vertexDist_comm v y] at htri
      linarith
    · right
      have h1 := vertexDist_le W.weight_nonneg p₁
      have h2 := vertexDist_le W.weight_nonneg p₂
      have h2_nn : 0 ≤ walkLength W.weight p₂ := walkLength_nonneg W.weight W.weight_nonneg p₂
      have hsym : W.weight s(y, x) = W.weight s(x, y) := by rw [Sym2.eq_swap]
      refine ⟨⟨(p.edges_subset_edgeSet hxy).symm, ?_⟩, by linarith⟩
      rw [lt_distToSet_iff]
      intro w hw
      rw [lt_distToSet_iff] at hv_lt
      have hvw := hv_lt w hw
      have htri := vertexDist_triangle W.weight_nonneg (W.connected v x) (W.connected x w)
      rw [vertexDist_comm v x] at htri
      linarith

end HierarchyAndClusters

end Papers.arxiv_2507_13869
