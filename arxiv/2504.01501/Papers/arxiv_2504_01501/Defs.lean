module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran,
   "Vertex-Based Localization of Erdős-Gallai Theorems for Paths and Cycles", arXiv:2504.01501,
   https://arxiv.org/abs/2504.01501. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Vertex-Based Localization of Erdős–Gallai Theorems

This module defines the vertex-localized path and cycle weights (`vertexPathWeight`,
`vertexCycleWeight`), circumference (`graphCircumference`, `circumferenceVertex`), block graphs
(`IsBlockGraph`), and parent-dominated block graphs (`IsParentDominatedBlockGraph`) on canonical
`Mathlib` and `TauCeti` simple-graph carriers.

## Main declarations

- `Papers.arxiv_2504_01501.vertexPathWeight`: maximum length `p(v)` of a simple path in `G`
  containing vertex `v`.
- `Papers.arxiv_2504_01501.vertexCycleWeight`: maximum length `c(v)` of a simple cycle in `G`
  containing vertex `v`, or `2` when `v` lies in no cycle.
- `Papers.arxiv_2504_01501.graphCircumference`,
  `Papers.arxiv_2504_01501.circumferenceVertex`: maximum vertex cycle weight across `V` and a
  vertex attaining it.
- `Papers.arxiv_2504_01501.IsBlockGraph`: connected simple graphs whose blocks are cliques.
- `Papers.arxiv_2504_01501.IsParentDominatedBlockGraph`: block graphs whose block-cut tree admits
  a maximum-order root block along which block cardinalities are non-increasing.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.01501`):
- Definition 1.8 (block graph): `IsBlockGraph`.
- Remark 1.9 and Definition 1.10 (block tree and parent-dominated block graph):
  `IsParentDominatedBlockGraph`.
- Section 2 vertex path weight `p(v)`: `vertexPathWeight`.
- Section 2 vertex cycle weight `c(v)` and circumference `c(u)`: `vertexCycleWeight`,
  `graphCircumference`, `circumferenceVertex`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2504_01501

open Finset SimpleGraph

@[expose] public section

/-! ### Vertex Path Weight `p(v)` -/

section VertexPathWeight

variable {V : Type*}

private lemma walk_isPath_length_lt_card [Fintype V] {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) : p.length < Fintype.card V := by
  classical
  have hle : p.support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at hle
  omega

/-- The finset of lengths `r ≤ Fintype.card V` of simple paths in `G` passing through `v`. -/
noncomputable def pathLengthsAt [Fintype V] (G : SimpleGraph V) (v : V) : Finset ℕ := by
  classical
  exact (Finset.Icc 0 (Fintype.card V)).filter fun r ↦
    ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ v ∈ p.support ∧ p.length = r

/-- `0` is always a valid path length through `v` (via the trivial walk). -/
theorem zero_mem_pathLengthsAt [Fintype V] (G : SimpleGraph V) (v : V) :
    0 ∈ pathLengthsAt G v := by
  classical
  simp only [pathLengthsAt, mem_filter, mem_Icc, zero_le, true_and]
  exact ⟨v, v, .nil, .nil, by simp, rfl⟩

/-- The vertex-localized path weight `p(v)`: the maximum length (number of edges) of a simple path
in `G` that contains `v`. -/
noncomputable def vertexPathWeight [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (pathLengthsAt G v).max' ⟨0, zero_mem_pathLengthsAt G v⟩

/-- Definitional expansion of `vertexPathWeight`. -/
lemma vertexPathWeight_def [Fintype V] (G : SimpleGraph V) (v : V) :
    vertexPathWeight G v = (pathLengthsAt G v).max' ⟨0, zero_mem_pathLengthsAt G v⟩ := rfl

/-- Any simple path containing `v` has length at most `vertexPathWeight G v`. -/
theorem le_vertexPathWeight [Fintype V] {G : SimpleGraph V} {a b v : V}
    {p : G.Walk a b} (hp : p.IsPath) (hv : v ∈ p.support) :
    p.length ≤ vertexPathWeight G v := by
  classical
  refine Finset.le_max' (pathLengthsAt G v) p.length ?_
  simp only [pathLengthsAt, mem_filter, mem_Icc, zero_le, true_and]
  exact ⟨(walk_isPath_length_lt_card hp).le, a, b, p, hp, hv, rfl⟩

/-- Every vertex `v` lies on a simple path in `G` of length `vertexPathWeight G v`. -/
theorem exists_isPath_length_eq_vertexPathWeight [Fintype V] (G : SimpleGraph V) (v : V) :
    ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ v ∈ p.support ∧ p.length = vertexPathWeight G v := by
  classical
  have hmem := Finset.max'_mem (pathLengthsAt G v) ⟨0, zero_mem_pathLengthsAt G v⟩
  simp only [pathLengthsAt, mem_filter, mem_Icc] at hmem
  exact hmem.2

/-- Upper-bound characterization of `vertexPathWeight G v`. -/
theorem vertexPathWeight_le_iff [Fintype V] (G : SimpleGraph V) (v : V) (k : ℕ) :
    vertexPathWeight G v ≤ k ↔
      ∀ ⦃a b : V⦄ (p : G.Walk a b), p.IsPath → v ∈ p.support → p.length ≤ k := by
  refine ⟨fun h a b p hp hv ↦ (le_vertexPathWeight hp hv).trans h, fun h ↦ ?_⟩
  obtain ⟨a, b, p, hp, hv, hlen⟩ := exists_isPath_length_eq_vertexPathWeight G v
  exact hlen ▸ h p hp hv

/-- In a finite graph, `vertexPathWeight G v < Fintype.card V`. -/
theorem vertexPathWeight_lt_card [Fintype V] (G : SimpleGraph V) (v : V) :
    vertexPathWeight G v < Fintype.card V := by
  obtain ⟨_, _, p, hp, _, hlen⟩ := exists_isPath_length_eq_vertexPathWeight G v
  exact hlen ▸ walk_isPath_length_lt_card hp

/-- Monotonicity of `vertexPathWeight` under spanning subgraphs. -/
theorem vertexPathWeight_mono_of_le [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H) (v : V) :
    vertexPathWeight G v ≤ vertexPathWeight H v := by
  obtain ⟨a, b, p, hp, hv, hlen⟩ := exists_isPath_length_eq_vertexPathWeight G v
  have hp' : (p.map (Hom.ofLE hGH)).IsPath := hp.map Function.injective_id
  have hv' : v ∈ (p.map (Hom.ofLE hGH)).support := by simpa using hv
  have hle := le_vertexPathWeight hp' hv'
  rwa [Walk.length_map, hlen] at hle

/-- Monotonicity of `vertexPathWeight` under vertex-induced subgraphs. -/
theorem vertexPathWeight_induce_le [Fintype V] (G : SimpleGraph V) (S : Set V) [Fintype S]
    (v : S) : vertexPathWeight (G.induce S) v ≤ vertexPathWeight G v := by
  obtain ⟨a, b, p, hp, hv, hlen⟩ := exists_isPath_length_eq_vertexPathWeight (G.induce S) v
  have hp' : (p.map (Embedding.induce S).toHom).IsPath := hp.map Subtype.val_injective
  have hv' : (v : V) ∈ (p.map (Embedding.induce S).toHom).support := by
    rw [Walk.support_map]
    exact List.mem_map.mpr ⟨v, hv, rfl⟩
  have hle := le_vertexPathWeight hp' hv'
  rwa [Walk.length_map, hlen] at hle

/-- Graph isomorphisms preserve `vertexPathWeight`. -/
theorem Iso.vertexPathWeight_eq {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    vertexPathWeight H (e v) = vertexPathWeight G v := by
  apply le_antisymm
  · obtain ⟨a, b, p, hp, hv, hlen⟩ := exists_isPath_length_eq_vertexPathWeight H (e v)
    have hp' : (p.map e.symm.toHom).IsPath := hp.map e.symm.injective
    have hv' : v ∈ (p.map e.symm.toHom).support := by
      rw [Walk.support_map]
      exact List.mem_map.mpr ⟨e v, hv, e.symm_apply_apply v⟩
    have hle := le_vertexPathWeight hp' hv'
    rwa [Walk.length_map, hlen] at hle
  · obtain ⟨a, b, p, hp, hv, hlen⟩ := exists_isPath_length_eq_vertexPathWeight G v
    have hp' : (p.map e.toHom).IsPath := hp.map e.injective
    have hv' : e v ∈ (p.map e.toHom).support := by
      rw [Walk.support_map]
      exact List.mem_map.mpr ⟨v, hv, rfl⟩
    have hle := le_vertexPathWeight hp' hv'
    rwa [Walk.length_map, hlen] at hle

/-- Every vertex in the empty graph has path weight `0`. -/
@[simp]
theorem vertexPathWeight_bot [Fintype V] (v : V) :
    vertexPathWeight (⊥ : SimpleGraph V) v = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [vertexPathWeight_le_iff]
  intro a b p _ _
  cases p with
  | nil => rfl
  | cons hadj _ => exact False.elim hadj

/-- Canonical path `m → m - 1 → ... → 0` in the complete graph on `Fin (n + 1)`. -/
private def topFinPathFrom (n : ℕ) :
    ∀ (m : ℕ) (hm : m < n + 1), (⊤ : SimpleGraph (Fin (n + 1))).Walk ⟨m, hm⟩ 0
  | 0, _ => .nil
  | m + 1, hm => Walk.cons (by simp [Fin.ext_iff]) (topFinPathFrom n m (by omega))

private lemma topFinPathFrom_length (n : ℕ) :
    ∀ (m : ℕ) (hm : m < n + 1), (topFinPathFrom n m hm).length = m
  | 0, _ => rfl
  | m + 1, hm => by simp [topFinPathFrom, topFinPathFrom_length n m (by omega)]

private lemma topFinPathFrom_val_le (n : ℕ) :
    ∀ (m : ℕ) (hm : m < n + 1) (x : Fin (n + 1)),
      x ∈ (topFinPathFrom n m hm).support → x.1 ≤ m
  | 0, _, x, hx => by simp_all [topFinPathFrom]
  | m + 1, hm, x, hx => by
    simp only [topFinPathFrom, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.le_refl (m + 1)
    · have := topFinPathFrom_val_le n m (by omega) x hx
      omega

private lemma topFinPathFrom_isPath (n : ℕ) :
    ∀ (m : ℕ) (hm : m < n + 1), (topFinPathFrom n m hm).IsPath
  | 0, _ => .nil
  | m + 1, hm =>
    (topFinPathFrom_isPath n m (by omega)).cons fun hmem ↦ by
      have := topFinPathFrom_val_le n m (by omega) ⟨m + 1, hm⟩ hmem
      dsimp at this
      omega

private lemma topFinPathFrom_mem_support (n : ℕ) :
    ∀ (m : ℕ) (hm : m < n + 1) (j : ℕ) (hj : j ≤ m),
      (⟨j, by omega⟩ : Fin (n + 1)) ∈ (topFinPathFrom n m hm).support
  | 0, _, j, hj => by
    have : j = 0 := by omega
    subst this
    simp [topFinPathFrom]
  | m + 1, hm, j, hj => by
    simp only [topFinPathFrom, Walk.support_cons, List.mem_cons]
    by_cases hjm : j ≤ m
    · exact Or.inr (topFinPathFrom_mem_support n m (by omega) j hjm)
    · have : j = m + 1 := by omega
      subst this
      exact Or.inl rfl

/-- Every vertex in a complete graph `⊤` on `V` has path weight `Fintype.card V - 1`. -/
theorem vertexPathWeight_top [Fintype V] (v : V) :
    vertexPathWeight (⊤ : SimpleGraph V) v = Fintype.card V - 1 := by
  classical
  apply le_antisymm
  · have := vertexPathWeight_lt_card (⊤ : SimpleGraph V) v
    omega
  · obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 1 :=
      ⟨Fintype.card V - 1, by have := Fintype.card_pos_iff.mpr ⟨v⟩; omega⟩
    let e : Fin (n + 1) ≃ V := (Fintype.equivFinOfCardEq hn).symm
    let i₀ : Fin (n + 1) := e.symm v
    let q := topFinPathFrom n n (Nat.lt_succ_self n)
    have hq_path : q.IsPath := topFinPathFrom_isPath n n (Nat.lt_succ_self n)
    have hq_mem : i₀ ∈ q.support :=
      topFinPathFrom_mem_support n n (Nat.lt_succ_self n) i₀.1 (by omega)
    have hq_len : q.length = n := topFinPathFrom_length n n (Nat.lt_succ_self n)
    let iso : (⊤ : SimpleGraph (Fin (n + 1))) ≃g (⊤ : SimpleGraph V) :=
      { toEquiv := e, map_rel_iff' := e.injective.ne_iff }
    have hv_eq : iso i₀ = v := e.apply_symm_apply v
    have hmem_map : v ∈ (q.map iso.toHom).support := by
      rw [Walk.support_map, ← hv_eq]
      exact List.mem_map.mpr ⟨i₀, hq_mem, rfl⟩
    have hle := le_vertexPathWeight (hq_path.map iso.injective) hmem_map
    rw [Walk.length_map, hq_len] at hle
    omega

end VertexPathWeight

/-! ### Vertex Cycle Weight `c(v)` and Circumference -/

section VertexCycleWeight

variable {V : Type*}

private lemma walk_isCycle_length_le_card [Fintype V] {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) : c.length ≤ Fintype.card V := by
  classical
  have hle : c.support.tail.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support] at hle
  omega

/-- The finset of cycle lengths through `v` in `G`, together with the baseline value `2`. -/
noncomputable def cycleLengthsAt [Fintype V] (G : SimpleGraph V) (v : V) : Finset ℕ := by
  classical
  exact insert 2 ((Finset.Icc 3 (Fintype.card V)).filter fun r ↦
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ v ∈ c.support ∧ c.length = r)

/-- `2` is always present in `cycleLengthsAt G v`. -/
theorem two_mem_cycleLengthsAt [Fintype V] (G : SimpleGraph V) (v : V) :
    2 ∈ cycleLengthsAt G v := by
  classical
  exact Finset.mem_insert_self 2 _

/-- The vertex-localized cycle weight `c(v)`: the maximum length of a simple cycle in `G`
containing `v`, or `2` if `v` lies in no cycle of `G`. -/
noncomputable def vertexCycleWeight [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (cycleLengthsAt G v).max' ⟨2, two_mem_cycleLengthsAt G v⟩

/-- Definitional expansion of `vertexCycleWeight`. -/
lemma vertexCycleWeight_def [Fintype V] (G : SimpleGraph V) (v : V) :
    vertexCycleWeight G v = (cycleLengthsAt G v).max' ⟨2, two_mem_cycleLengthsAt G v⟩ := rfl

/-- Every vertex has cycle weight at least `2`. -/
theorem two_le_vertexCycleWeight [Fintype V] (G : SimpleGraph V) (v : V) :
    2 ≤ vertexCycleWeight G v :=
  Finset.le_max' (cycleLengthsAt G v) 2 (two_mem_cycleLengthsAt G v)

/-- Any simple cycle containing `v` has length at most `vertexCycleWeight G v`. -/
theorem le_vertexCycleWeight [Fintype V] {G : SimpleGraph V} {u v : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hv : v ∈ c.support) :
    c.length ≤ vertexCycleWeight G v := by
  classical
  refine Finset.le_max' (cycleLengthsAt G v) c.length ?_
  simp only [cycleLengthsAt, mem_insert, mem_filter, mem_Icc]
  exact Or.inr ⟨⟨hc.three_le_length, walk_isCycle_length_le_card hc⟩, u, c, hc, hv, rfl⟩

/-- If `2 < vertexCycleWeight G v`, then `v` belongs to a simple cycle of length
`vertexCycleWeight G v`. -/
theorem exists_isCycle_of_two_lt_vertexCycleWeight [Fintype V] {G : SimpleGraph V} {v : V}
    (hv : 2 < vertexCycleWeight G v) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ v ∈ c.support ∧ c.length = vertexCycleWeight G v := by
  classical
  have hmem := Finset.max'_mem (cycleLengthsAt G v) ⟨2, two_mem_cycleLengthsAt G v⟩
  simp only [cycleLengthsAt, mem_insert, mem_filter, mem_Icc] at hmem
  rcases hmem with h2 | ⟨_, hcyc⟩
  · have hveq : vertexCycleWeight G v = 2 := h2
    exact absurd hveq (by omega)
  · exact hcyc

/-- `vertexCycleWeight G v = 2` if and only if `v` does not lie on any simple cycle of `G`. -/
theorem vertexCycleWeight_eq_two_iff [Fintype V] (G : SimpleGraph V) (v : V) :
    vertexCycleWeight G v = 2 ↔ ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → v ∉ c.support := by
  refine ⟨fun h u c hc hv ↦ ?_, fun h ↦ ?_⟩
  · have hle := le_vertexCycleWeight hc hv
    have h3 := hc.three_le_length
    omega
  · apply le_antisymm _ (two_le_vertexCycleWeight G v)
    by_contra hlt
    push Not at hlt
    obtain ⟨u, c, hc, hv, _⟩ := exists_isCycle_of_two_lt_vertexCycleWeight hlt
    exact h c hc hv

/-- Upper-bound characterization of `vertexCycleWeight G v` for `2 ≤ k`. -/
theorem vertexCycleWeight_le_iff [Fintype V] (G : SimpleGraph V) (v : V) {k : ℕ} (hk : 2 ≤ k) :
    vertexCycleWeight G v ≤ k ↔
      ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → v ∈ c.support → c.length ≤ k := by
  refine ⟨fun h u c hc hv ↦ (le_vertexCycleWeight hc hv).trans h, fun h ↦ ?_⟩
  by_cases h2 : vertexCycleWeight G v = 2
  · omega
  · have hgt : 2 < vertexCycleWeight G v := by have := two_le_vertexCycleWeight G v; omega
    obtain ⟨u, c, hc, hv, hlen⟩ := exists_isCycle_of_two_lt_vertexCycleWeight hgt
    exact hlen ▸ h c hc hv

/-- Every non-isolated vertex `v` is the starting vertex of a simple path of length
`vertexCycleWeight G v - 1`. -/
theorem exists_isPath_from_length_eq_vertexCycleWeight_sub_one [Fintype V] {G : SimpleGraph V}
    {v : V} (hiso : ¬ G.IsIsolated v) :
    ∃ (w : V) (p : G.Walk v w), p.IsPath ∧ p.length = vertexCycleWeight G v - 1 := by
  by_cases h2 : vertexCycleWeight G v = 2
  · rw [h2]
    rw [IsIsolated, not_forall] at hiso
    obtain ⟨w, hadj⟩ := hiso
    push Not at hadj
    exact ⟨w, Walk.cons hadj .nil, Walk.IsPath.cons .nil (by simp [hadj.ne]), rfl⟩
  · have hgt : 2 < vertexCycleWeight G v := by have := two_le_vertexCycleWeight G v; omega
    obtain ⟨u, c, hc, hv, hlen⟩ := exists_isCycle_of_two_lt_vertexCycleWeight hgt
    obtain ⟨w, p, hp, hplen, _⟩ := hc.exists_isPath_from_mem_support hv
    exact ⟨w, p, hp, hlen ▸ hplen⟩

/-- Monotonicity of `vertexCycleWeight` under spanning subgraphs. -/
theorem vertexCycleWeight_mono_of_le [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H) (v : V) :
    vertexCycleWeight G v ≤ vertexCycleWeight H v := by
  by_cases h2 : vertexCycleWeight G v = 2
  · rw [h2]; exact two_le_vertexCycleWeight H v
  · have hgt : 2 < vertexCycleWeight G v := by have := two_le_vertexCycleWeight G v; omega
    obtain ⟨u, c, hc, hv, hlen⟩ := exists_isCycle_of_two_lt_vertexCycleWeight hgt
    have hc' : (c.map (Hom.ofLE hGH)).IsCycle := hc.map Function.injective_id
    have hv' : v ∈ (c.map (Hom.ofLE hGH)).support := by simpa using hv
    have hle := le_vertexCycleWeight hc' hv'
    rwa [Walk.length_map, hlen] at hle

/-- Monotonicity of `vertexCycleWeight` under vertex-induced subgraphs. -/
theorem vertexCycleWeight_induce_le [Fintype V] (G : SimpleGraph V) (S : Set V) [Fintype S]
    (v : S) : vertexCycleWeight (G.induce S) v ≤ vertexCycleWeight G v := by
  by_cases h2 : vertexCycleWeight (G.induce S) v = 2
  · rw [h2]; exact two_le_vertexCycleWeight G v
  · have hgt : 2 < vertexCycleWeight (G.induce S) v := by
      have := two_le_vertexCycleWeight (G.induce S) v; omega
    obtain ⟨u, c, hc, hv, hlen⟩ := exists_isCycle_of_two_lt_vertexCycleWeight hgt
    have hc' : (c.map (Embedding.induce S).toHom).IsCycle := hc.map Subtype.val_injective
    have hv' : (v : V) ∈ (c.map (Embedding.induce S).toHom).support := by
      rw [Walk.support_map]
      exact List.mem_map.mpr ⟨v, hv, rfl⟩
    have hle := le_vertexCycleWeight hc' hv'
    rwa [Walk.length_map, hlen] at hle

/-- Graph isomorphisms preserve `vertexCycleWeight`. -/
theorem Iso.vertexCycleWeight_eq {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    vertexCycleWeight H (e v) = vertexCycleWeight G v := by
  apply le_antisymm
  · rw [vertexCycleWeight_le_iff _ _ (two_le_vertexCycleWeight G v)]
    intro u c hc hv
    have hc' : (c.map e.symm.toHom).IsCycle := hc.map e.symm.injective
    have hv' : v ∈ (c.map e.symm.toHom).support := by
      rw [Walk.support_map]
      exact List.mem_map.mpr ⟨e v, hv, e.symm_apply_apply v⟩
    have hle := le_vertexCycleWeight hc' hv'
    rwa [Walk.length_map] at hle
  · rw [vertexCycleWeight_le_iff _ _ (two_le_vertexCycleWeight H (e v))]
    intro u c hc hv
    have hc' : (c.map e.toHom).IsCycle := hc.map e.injective
    have hv' : e v ∈ (c.map e.toHom).support := by
      rw [Walk.support_map]
      exact List.mem_map.mpr ⟨v, hv, rfl⟩
    have hle := le_vertexCycleWeight hc' hv'
    rwa [Walk.length_map] at hle

/-- Every vertex in an acyclic finite graph has cycle weight `2`. -/
theorem IsAcyclic.vertexCycleWeight_eq_two [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (v : V) : vertexCycleWeight G v = 2 :=
  (vertexCycleWeight_eq_two_iff G v).mpr fun _ c hc _ ↦ hG c hc

/-- The graph circumference parameter `max_{v ∈ V} c(v)` for a nonempty finite graph. -/
noncomputable def graphCircumference [Fintype V] [Nonempty V] (G : SimpleGraph V) : ℕ :=
  (Finset.univ.image (vertexCycleWeight G)).max' (Finset.univ_nonempty.image _)

/-- Definitional unfolding of `graphCircumference`. -/
theorem graphCircumference_def [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    graphCircumference G =
      (Finset.univ.image (vertexCycleWeight G)).max' (Finset.univ_nonempty.image _) := rfl

/-- A canonical vertex attaining `graphCircumference G`. -/
noncomputable def circumferenceVertex [Fintype V] [Nonempty V] (G : SimpleGraph V) : V :=
  (Finset.exists_max_image Finset.univ (vertexCycleWeight G) Finset.univ_nonempty).choose

/-- Every vertex cycle weight is bounded above by `graphCircumference G`. -/
theorem vertexCycleWeight_le_graphCircumference [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (v : V) : vertexCycleWeight G v ≤ graphCircumference G :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))

/-- `circumferenceVertex G` attains `graphCircumference G`. -/
theorem vertexCycleWeight_circumferenceVertex [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    vertexCycleWeight G (circumferenceVertex G) = graphCircumference G := by
  apply le_antisymm (vertexCycleWeight_le_graphCircumference G _)
  have hspec :=
    (Finset.exists_max_image Finset.univ (vertexCycleWeight G) Finset.univ_nonempty).choose_spec
  refine Finset.max'_le _ _ _ fun y hy ↦ ?_
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
  exact hspec.2 w (Finset.mem_univ w)

end VertexCycleWeight

/-! ### Block Graphs and Parent-Dominated Block Graphs -/

section BlockGraphs

variable {V : Type*}

/-- A simple graph `G` is a *block graph* if `G` is connected and every block of `G` is a
clique. -/
def IsBlockGraph (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ B : Set V, G.IsBlock B → G.IsClique B

/-- Definitional characterization of `IsBlockGraph`. -/
lemma isBlockGraph_def (G : SimpleGraph V) :
    IsBlockGraph G = (G.Connected ∧ ∀ B : Set V, G.IsBlock B → G.IsClique B) := rfl

/-- Logical characterization of `IsBlockGraph`. -/
theorem isBlockGraph_iff {G : SimpleGraph V} :
    IsBlockGraph G ↔ G.Connected ∧ ∀ B : Set V, G.IsBlock B → G.IsClique B := Iff.rfl

/-- A block graph `G` is a *parent-dominated block graph* if its block-cut tree can be rooted at a
block `B₀` of maximum cardinality such that every non-root block `B` has cardinality at most that
of its parent block (the unique block adjacent to the cut vertex separating `B` from `B₀` on the
unique path from `B₀` to `B` in `G.blockCutGraph`). -/
def IsParentDominatedBlockGraph (G : SimpleGraph V) : Prop :=
  IsBlockGraph G ∧ ∃ B₀ : G.BlockVertex,
    (∀ B : G.BlockVertex, (B : Set V).ncard ≤ (B₀ : Set V).ncard) ∧
    ∀ (B C : G.BlockVertex) (c : G.CutVertex) (p : G.blockCutGraph.Walk (.inl B₀) (.inl B)),
      p.IsPath → (.inl C : G.BlockCutVertex) ∈ p.support →
      (.inr c : G.BlockCutVertex) ∈ p.support →
      G.blockCutGraph.Adj (.inl C) (.inr c) → G.blockCutGraph.Adj (.inr c) (.inl B) →
      (.inl C : G.BlockCutVertex) ≠ .inl B →
      (B : Set V).ncard ≤ (C : Set V).ncard

/-- Definitional characterization of `IsParentDominatedBlockGraph`. -/
lemma isParentDominatedBlockGraph_def (G : SimpleGraph V) :
    IsParentDominatedBlockGraph G =
      (IsBlockGraph G ∧ ∃ B₀ : G.BlockVertex,
        (∀ B : G.BlockVertex, (B : Set V).ncard ≤ (B₀ : Set V).ncard) ∧
        ∀ (B C : G.BlockVertex) (c : G.CutVertex) (p : G.blockCutGraph.Walk (.inl B₀) (.inl B)),
          p.IsPath → (.inl C : G.BlockCutVertex) ∈ p.support →
          (.inr c : G.BlockCutVertex) ∈ p.support →
          G.blockCutGraph.Adj (.inl C) (.inr c) → G.blockCutGraph.Adj (.inr c) (.inl B) →
          (.inl C : G.BlockCutVertex) ≠ .inl B →
          (B : Set V).ncard ≤ (C : Set V).ncard) := rfl

/-- Every parent-dominated block graph is a block graph. -/
theorem IsParentDominatedBlockGraph.isBlockGraph {G : SimpleGraph V}
    (hG : IsParentDominatedBlockGraph G) : IsBlockGraph G := hG.1

/-- Every nonempty complete graph `⊤` is a parent-dominated block graph. -/
theorem isParentDominatedBlockGraph_top [Nonempty V] :
    IsParentDominatedBlockGraph (⊤ : SimpleGraph V) := by
  have huniv_block : (⊤ : SimpleGraph V).IsBlock Set.univ := by
    rw [isBlock_iff]
    refine ⟨(induceUnivIso (⊤ : SimpleGraph V)).connected_iff.mpr connected_top,
      fun v ↦ ?_, fun C _ _ hsub ↦ Set.Subset.antisymm hsub (Set.subset_univ C)⟩
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    rintro ⟨u, w, huv, hwv, _, hp⟩
    by_cases huw : u = w
    · subst huw
      have hnil := hp .nil
      rw [Walk.support_nil, List.mem_singleton] at hnil
      exact huv hnil.symm
    · have hadj : ((⊤ : SimpleGraph V).induce Set.univ).Adj u w := by simp [huw]
      have hmem := hp (Walk.cons hadj .nil)
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with rfl | rfl
      · exact huv rfl
      · exact hwv rfl
  have huniq : ∀ B : Set V, (⊤ : SimpleGraph V).IsBlock B → B = Set.univ := fun B hB ↦
    hB.eq_of_subset huniv_block.connected huniv_block.not_isCutVertex (Set.subset_univ B)
  refine ⟨⟨connected_top, fun B _ _ _ _ _ huv ↦ huv⟩, ⟨Set.univ, huniv_block⟩, fun B ↦ ?_, ?_⟩
  · rw [huniq B.1 B.2]
  · intro B C _ _ _ _ _ _ _ hne
    exfalso
    exact hne (congrArg Sum.inl (Subtype.ext ((huniq C.1 C.2).trans (huniq B.1 B.2).symm)))

/-- Non-vacuity witness on `Fin 3`: `⊤` is a parent-dominated block graph with `c(v) = 3`. -/
theorem nonvacuity_top_fin_three :
    IsParentDominatedBlockGraph (⊤ : SimpleGraph (Fin 3)) ∧
      graphCircumference (⊤ : SimpleGraph (Fin 3)) = 3 := by
  refine ⟨isParentDominatedBlockGraph_top, ?_⟩
  apply le_antisymm
  · rw [graphCircumference, Finset.max'_le_iff]
    intro y hy
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    rw [vertexCycleWeight_le_iff _ _ (by omega)]
    intro u c hc _
    exact (walk_isCycle_length_le_card hc).trans (by simp)
  · let c : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
      Walk.cons (v := (1 : Fin 3)) (by decide)
        (Walk.cons (v := (2 : Fin 3)) (by decide) (Walk.cons (v := (0 : Fin 3)) (by decide) .nil))
    have hc : c.IsCycle :=
      Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' (by decide), by decide⟩
    exact (le_vertexCycleWeight hc (by simp [c])).trans
      (vertexCycleWeight_le_graphCircumference _ 0)

end BlockGraphs

end

end Papers.arxiv_2504_01501
