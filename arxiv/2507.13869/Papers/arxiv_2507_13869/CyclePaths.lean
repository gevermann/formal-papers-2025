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

public import Papers.arxiv_2507_13869.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith

/-!
# Compact Cycle Reconstruction and Minimum Cluster-Cycle Radii (`arXiv:2507.13869`)

Implements the compact cycle triplet representation from Section 2.5 (`sub-cycle`,
`main.tex:375-380`), cycle reconstruction from two shortest paths and a closing edge, and existence
of the minimum cluster-cycle radius `r > 0` from Lemma `L-ClusterOrCycle` (`main.tex:385`).

## Main definitions

- `CycleTriplet`: compact cycle witness `(u, v, w)` with length upper bound `bound`.
- `IsMinClusterCycleRadius`: predicate stating that `r > 0` is the smallest radius for which
  `CL_{≤r}(u)` contains a cycle.

## Main results

- `exists_cycle_of_two_paths_and_edge`: closing two walks avoiding `(v, w)` into a simple cycle.
- `isPath_of_walkLength_eq_vertexDist`: shortest walks in positively weighted graphs are paths.
- `not_mem_edges_of_isPath_last_ne`: checking that an incident edge is absent from a simple path.
- `exists_isMinClusterCycleRadius`: existence of the minimum cluster-cycle radius on finite graphs.
-/

public section

namespace Papers.arxiv_2507_13869

open SimpleGraph

universe u

variable {V : Type u}

/-- Compact representation `(u, v, w)` of a detected cycle together with length upper bound
`bound = d(u, v) + ℓ(v, w) + d(u, w)` (`main.tex:379`). -/
@[ext]
structure CycleTriplet (V : Type u) where
  /-- Root vertex `u` of the shortest-path tree. -/
  root : V
  /-- First endpoint `v` of the closing edge. -/
  fst : V
  /-- Second endpoint `w` of the closing edge. -/
  snd : V
  /-- Upper bound `d(u, v) + ℓ(v, w) + d(u, w)` on the cycle length. -/
  bound : ℝ

/-- Closing two walks from `u` to `v` and `u` to `w` that both avoid edge `s(v, w)` produces a
genuine simple cycle using only edges from `{s(v, w)} ∪ p₁.edges ∪ p₂.edges`, of length at most
`walkLength W.weight p₁ + W.weight s(v, w) + walkLength W.weight p₂`. -/
theorem exists_cycle_of_two_paths_and_edge {W : WeightedGraph V} {u v w : V}
    (hadj : W.graph.Adj v w) (p₁ : W.graph.Walk u v) (p₂ : W.graph.Walk u w)
    (hp₁ : s(v, w) ∉ p₁.edges) (hp₂ : s(v, w) ∉ p₂.edges) :
    ∃ c : W.graph.Walk w w,
      c.IsCycle ∧
      walkLength W.weight c ≤
        walkLength W.weight p₁ + W.weight s(v, w) + walkLength W.weight p₂ ∧
      ∀ e ∈ c.edges, e = s(v, w) ∨ e ∈ p₁.edges ∨ e ∈ p₂.edges := by
  classical
  let q : W.graph.Walk v w := (p₁.reverse.append p₂).bypass
  have hq_path : q.IsPath := Walk.bypass_isPath _
  have hq_edges_sub : ∀ e ∈ q.edges, e ∈ p₁.edges ∨ e ∈ p₂.edges := by
    intro e he
    have hmem := (Walk.edges_bypass_sublist_edges _).subset he
    rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at hmem
    exact hmem
  have hq_not_mem : s(w, v) ∉ q.edges := by
    intro hin
    rw [Sym2.eq_swap] at hin
    rcases hq_edges_sub s(v, w) hin with h1 | h2
    · exact hp₁ h1
    · exact hp₂ h2
  let c : W.graph.Walk w w := Walk.cons hadj.symm q
  have hc_cyc : c.IsCycle := (Walk.cons_isCycle_iff q hadj.symm).mpr ⟨hq_path, hq_not_mem⟩
  have hc_len : walkLength W.weight c ≤
      walkLength W.weight p₁ + W.weight s(v, w) + walkLength W.weight p₂ := by
    have hq_le : walkLength W.weight q ≤ walkLength W.weight p₁ + walkLength W.weight p₂ := by
      calc walkLength W.weight q
          ≤ walkLength W.weight (p₁.reverse.append p₂) :=
            walkLength_bypass_le W.weight W.weight_nonneg _
        _ = walkLength W.weight p₁ + walkLength W.weight p₂ := by
            rw [walkLength_append, walkLength_reverse]
    have hc_eq : walkLength W.weight c = W.weight s(w, v) + walkLength W.weight q :=
      walkLength_cons W.weight hadj.symm q
    rw [Sym2.eq_swap] at hc_eq
    linarith
  refine ⟨c, hc_cyc, hc_len, fun e he ↦ ?_⟩
  rw [Walk.edges_cons, List.mem_cons] at he
  rcases he with rfl | he'
  · left; exact Sym2.eq_swap
  · exact Or.inr (hq_edges_sub e he')

/-- Any walk achieving `vertexDist` on a positively weighted graph is automatically a simple
path. -/
theorem isPath_of_walkLength_eq_vertexDist {W : WeightedGraph V} {u v : V}
    {p : W.graph.Walk u v} (hp : walkLength W.weight p = vertexDist W.graph W.weight u v) :
    p.IsPath := by
  classical
  by_contra hnot
  have hlt_len : p.bypass.length < p.length := by
    have hle : p.bypass.length ≤ p.length := Walk.length_bypass_le_length p
    have hne : p.bypass.length ≠ p.length := by
      intro heq
      have hpeq : p.bypass = p := by
        have hsub : p.bypass.support.Sublist p.support :=
          Walk.support_bypass_sublist_support p
        have hsup_len : p.bypass.support.length = p.support.length := by
          simp [Walk.length_support, heq]
        exact Walk.ext_support (hsub.eq_of_length hsup_len)
      exact hnot (hpeq ▸ Walk.bypass_isPath p)
    omega
  have hsub : p.bypass.edges.Sublist p.edges := Walk.edges_bypass_sublist_edges p
  have hlt_edges : p.bypass.edges.length < p.edges.length := by
    simp [Walk.length_edges, hlt_len]
  have hstrict_sum : ∀ {l₁ l₂ : List (Sym2 V)}, l₁.Sublist l₂ → l₁.length < l₂.length →
      (∀ e ∈ l₂, 0 < W.weight e) → (l₁.map W.weight).sum < (l₂.map W.weight).sum := by
    intro l₁ l₂ hsub'
    induction hsub' with
    | slnil => intro hlt; simp at hlt
    | @cons l₁' l₂' a hsub'' ih =>
      intro hlt hpos
      have ha_pos : 0 < W.weight a := hpos a List.mem_cons_self
      have hle : (l₁'.map W.weight).sum ≤ (l₂'.map W.weight).sum :=
        List.Sublist.sum_le_sum (hsub''.map W.weight) fun x hx ↦ by
          rw [List.mem_map] at hx
          obtain ⟨e, he, rfl⟩ := hx
          exact (hpos e (List.mem_cons_of_mem a he)).le
      simp only [List.map_cons, List.sum_cons]
      linarith
    | @cons_cons l₁' l₂' a hsub'' ih =>
      intro hlt hpos
      simp only [List.length_cons] at hlt
      have hih := ih (by omega) fun e he ↦ hpos e (List.mem_cons_of_mem a he)
      simp only [List.map_cons, List.sum_cons]
      linarith
  have hpos_edges : ∀ e ∈ p.edges, 0 < W.weight e := by
    intro e he
    induction e using Sym2.ind with
    | _ x y => exact W.weight_pos (p.edges_subset_edgeSet he)
  have hstrict : walkLength W.weight p.bypass < walkLength W.weight p :=
    hstrict_sum hsub hlt_edges hpos_edges
  have hle := vertexDist_le W.weight_nonneg p.bypass
  linarith

/-- On a simple path ending at `v`, an edge `s(v, w)` cannot belong to `p.edges` if the path does
not end with the step `w → v`. -/
theorem not_mem_edges_of_isPath_last_ne {W : WeightedGraph V} {u v w : V}
    {p : W.graph.Walk u v} (hp : p.IsPath)
    (hlast : ∀ (a : V) (ha : W.graph.Adj a v) (q₀ : W.graph.Walk u a), p = q₀.concat ha → a ≠ w) :
    s(v, w) ∉ p.edges := by
  intro hin
  have hstep : ∀ {x y : V} (q : W.graph.Walk x y), q.IsPath →
      ∀ {t : V}, s(y, t) ∈ q.edges →
        ∃ (a : V) (ha : W.graph.Adj a y) (q₀ : W.graph.Walk x a), q = q₀.concat ha ∧ a = t := by
    intro x y q hq
    induction q with
    | nil => intro t ht; simp at ht
    | @cons u₁ u₂ u₃ h₁ q₁ ih₁ =>
      intro t ht
      rw [Walk.edges_cons, List.mem_cons] at ht
      rcases ht with heq | hmem
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h31, _⟩ | ⟨h32, h1t⟩
        · exfalso
          subst h31
          have hnd := hq.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (Walk.end_mem_support q₁)
        · subst h32
          cases q₁ with
          | nil => exact ⟨u₁, h₁, .nil, rfl, h1t.symm⟩
          | cons _ q₂ =>
            exfalso
            have hnd := (Walk.IsPath.of_cons hq).support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (Walk.end_mem_support q₂)
      · obtain ⟨a, ha, q₀, hq₁, rfl⟩ := ih₁ (Walk.IsPath.of_cons hq) hmem
        exact ⟨a, ha, .cons h₁ q₀, by rw [hq₁]; rfl, rfl⟩
  obtain ⟨a, ha, q₀, hp_eq, rfl⟩ := hstep p hp hin
  exact hlast a ha q₀ hp_eq rfl

/-- Predicate stating that `r > 0` is the smallest radius for which `CL_{≤r}(u)` contains a
cycle (`main.tex:385`). -/
def IsMinClusterCycleRadius {k : ℕ} (W : WeightedGraph V) (H : VertexHierarchy V k)
    (u : V) (r : ℝ) : Prop :=
  0 < r ∧ ¬ (clusterBallGraph W H u r).IsAcyclic ∧ (clusterOpenBallGraph W H u r).IsAcyclic

/-- Characterization of `IsMinClusterCycleRadius`. -/
theorem isMinClusterCycleRadius_iff {k : ℕ} {W : WeightedGraph V} {H : VertexHierarchy V k}
    {u : V} {r : ℝ} :
    IsMinClusterCycleRadius W H u r ↔
      0 < r ∧ ¬ (clusterBallGraph W H u r).IsAcyclic ∧ (clusterOpenBallGraph W H u r).IsAcyclic :=
  Iff.rfl

/-- Whenever `CL(u)` contains a cycle on a finite graph, there exists a smallest radius `r > 0`
such that `CL_{≤r}(u)` contains a cycle. -/
theorem exists_isMinClusterCycleRadius [Finite V] {k : ℕ} {W : WeightedGraph V}
    {H : VertexHierarchy V k} {u : V} (hcyc : ¬ (clusterGraph W H u).IsAcyclic) :
    ∃ r : ℝ, IsMinClusterCycleRadius W H u r := by
  classical
  let _ := Fintype.ofFinite V
  let allKeys : Finset ℝ :=
    (Finset.univ : Finset (V × V)).image fun p ↦
      vertexDist W.graph W.weight u p.1 + W.weight s(p.1, p.2)
  let cycKeys : Finset ℝ :=
    allKeys.filter fun r ↦ 0 < r ∧ ¬ (clusterBallGraph W H u r).IsAcyclic
  have hne : cycKeys.Nonempty := by
    obtain ⟨v₀, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hcyc
    cases hce : c with
    | nil => rw [hce] at hc; exact absurd .nil hc.not_nil
    | @cons _ w₁ _ hadj₁ _ =>
      have hpos_keys : (allKeys.filter fun r ↦ 0 < r).Nonempty := by
        rw [clusterGraph_adj_iff] at hadj₁
        rcases hadj₁ with h1 | h2
        · refine ⟨vertexDist W.graph W.weight u v₀ + W.weight s(v₀, w₁),
            Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(v₀, w₁), Finset.mem_univ _, rfl⟩, ?_⟩⟩
          linarith [vertexDist_nonneg W.weight_nonneg u v₀,
            W.weight_pos (isClusterDart_iff.mp h1).1]
        · refine ⟨vertexDist W.graph W.weight u w₁ + W.weight s(w₁, v₀),
            Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(w₁, v₀), Finset.mem_univ _, rfl⟩, ?_⟩⟩
          linarith [vertexDist_nonneg W.weight_nonneg u w₁,
            W.weight_pos (isClusterDart_iff.mp h2).1]
      obtain ⟨rmax, hrmax_mem, hrmax_ge⟩ :=
        (allKeys.filter fun r ↦ 0 < r).exists_max_image id hpos_keys
      obtain ⟨hrmax_all, hrmax_pos⟩ := Finset.mem_filter.mp hrmax_mem
      refine ⟨rmax, Finset.mem_filter.mpr ⟨hrmax_all, hrmax_pos, ?_⟩⟩
      intro hacyc
      have hle_graph : clusterGraph W H u ≤ clusterBallGraph W H u rmax := by
        intro a b hab
        rw [clusterGraph_adj_iff] at hab
        rw [clusterBallGraph_adj_iff]
        rcases hab with h1 | h2
        · left
          refine ⟨h1, hrmax_ge _ (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩, ?_⟩)⟩
          linarith [vertexDist_nonneg W.weight_nonneg u a, W.weight_pos (isClusterDart_iff.mp h1).1]
        · right
          refine ⟨h2, hrmax_ge _ (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨(b, a), Finset.mem_univ _, rfl⟩, ?_⟩)⟩
          linarith [vertexDist_nonneg W.weight_nonneg u b, W.weight_pos (isClusterDart_iff.mp h2).1]
      exact hcyc (hacyc.anti hle_graph)
  obtain ⟨r, hr_mem, hr_min⟩ := cycKeys.exists_min_image id hne
  obtain ⟨_, hr_pos, hr_cyc⟩ := Finset.mem_filter.mp hr_mem
  refine ⟨r, hr_pos, hr_cyc, ?_⟩
  intro v₀ c hc
  have hkeys_lt : ∀ x y : V, (clusterOpenBallGraph W H u r).Adj x y →
      ∃ r' ∈ allKeys, 0 < r' ∧ r' < r ∧ (clusterBallGraph W H u r').Adj x y := by
    intro x y hxy
    rw [clusterOpenBallGraph_adj_iff] at hxy
    rcases hxy with ⟨h1, hlt1⟩ | ⟨h2, hlt2⟩
    · refine ⟨vertexDist W.graph W.weight u x + W.weight s(x, y),
        Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩, ?_, hlt1,
        clusterBallGraph_adj_iff.mpr (Or.inl ⟨h1, le_rfl⟩)⟩
      linarith [vertexDist_nonneg W.weight_nonneg u x, W.weight_pos (isClusterDart_iff.mp h1).1]
    · refine ⟨vertexDist W.graph W.weight u y + W.weight s(y, x),
        Finset.mem_image.mpr ⟨(y, x), Finset.mem_univ _, rfl⟩, ?_, hlt2,
        clusterBallGraph_adj_iff.mpr (Or.inr ⟨h2, le_rfl⟩)⟩
      linarith [vertexDist_nonneg W.weight_nonneg u y, W.weight_pos (isClusterDart_iff.mp h2).1]
  let smallKeys : Finset ℝ := allKeys.filter fun r' ↦ 0 < r' ∧ r' < r
  have hsmall_ne : smallKeys.Nonempty := by
    cases hce : c with
    | nil => rw [hce] at hc; exact absurd .nil hc.not_nil
    | @cons _ w₁ _ hadj₁ _ =>
      obtain ⟨r', hr'1, hr'2, hr'3, _⟩ := hkeys_lt v₀ w₁ hadj₁
      exact ⟨r', Finset.mem_filter.mpr ⟨hr'1, hr'2, hr'3⟩⟩
  obtain ⟨r', hr'_mem, hr'_max⟩ := smallKeys.exists_max_image id hsmall_ne
  obtain ⟨hr'_all, hr'_pos, hr'_lt⟩ := Finset.mem_filter.mp hr'_mem
  have hsub : clusterOpenBallGraph W H u r ≤ clusterBallGraph W H u r' := by
    intro x y hxy
    obtain ⟨r0, hr0_all, hr0_pos, hr0_lt, hball0⟩ := hkeys_lt x y hxy
    have hle : r0 ≤ r' := hr'_max r0 (Finset.mem_filter.mpr ⟨hr0_all, hr0_pos, hr0_lt⟩)
    exact clusterBallGraph_mono u hle hball0
  have hr'_cyc : ¬ (clusterBallGraph W H u r').IsAcyclic := by
    intro hacyc
    exact hacyc (c.mapLe hsub) ((Walk.isCycle_mapLe hsub).mpr hc)
  have hr'_in : r' ∈ cycKeys := Finset.mem_filter.mpr ⟨hr'_all, hr'_pos, hr'_cyc⟩
  have hle_r : r ≤ r' := hr_min r' hr'_in
  linarith

end Papers.arxiv_2507_13869
