module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Kalinowski, Monika Pilśniak,
   Magdalena Prorok, "Distinguishing symmetric digraphs by proper arc-colourings of type I",
   arXiv:2506.13979, https://arxiv.org/abs/2506.13979, DOI:
   https://doi.org/10.1016/j.disc.2025.114816. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13979.DegreeFiveSix
public import Papers.arxiv_2506_13979.DegreeFour
public import Papers.arxiv_2506_13979.LargeDegrees
public import Papers.arxiv_2506_13979.SpecialFamilies
public import Papers.arxiv_2506_13979.TwoPathOnly

/-!
# Main Distinguishing Arc-Chromatic Index Bounds and Domain Instantiations

This module assembles the case analyses for maximum degrees `Δ ≤ 2`, `Δ ∈ {3, 4}`, `Δ ∈ {5, 6}`,
and `Δ ≥ 7` into the paper's headline upper bounds for both type-I and 2-path-free distinguishing
arc-colourings of connected symmetric digraphs, derives the strict gap on odd paths, and provides
concrete non-degenerate instantiations on genuine connected graphs.

## Main declarations

- `Papers.arxiv_2506_13979.distTypeIArcChromaticIndex_le_ceil_two_sqrt_maxDegree`:
  For every finite connected graph `G`, `χ'_{D_{1,2}}(G.toDigraph) ≤ ⌈2 √(Δ(G))⌉₊`.
- `Papers.arxiv_2506_13979.distTwoPathArcChromaticIndex_le_ceil_two_sqrt_maxDegree`:
  For every finite connected graph `G`, `χ'_{D_2}(G.toDigraph) ≤ ⌈2 √(Δ(G))⌉₊`.
- `Papers.arxiv_2506_13979.distTwoPath_lt_distTypeI_pathGraph_odd`
  (for every `k ≥ 1`, `χ'_{D_2}(P_{2k+1}.toDigraph) < χ'_{D_{1,2}}(P_{2k+1}.toDigraph)`).
- `Papers.arxiv_2506_13979.main_bounds_concrete_witnesses`:
  Joint non-vacuity and concrete domain instantiations of the main bounds and `BFSState` /
  `BFSStageSlice` structures on `K_4`, `K_5`, `K_{4,4}`, `K_7`, `K_{10}`, and `K_{14}`.

## Source correspondence

Corresponds to `arxiv_version.tex` (`arXiv:2506.13979v1`):
- Theorem 4 (lines 173–175) & Section 3 (lines 199–306):
  `distTypeIArcChromaticIndex_le_ceil_two_sqrt_maxDegree`.
- Section 4, Proposition 8 (lines 363–366):
  `distTwoPathArcChromaticIndex_le_ceil_two_sqrt_maxDegree`.
- Section 4, odd-path strict inequality (line 377):
  `distTwoPath_lt_distTypeI_pathGraph_odd`.

## Formalization notes

None in the statements assembled here; see `README.md#formalization-notes` for notes on
the Section 3 `m₁` table and the unguarded Section 4 conjecture.
-/

public section

namespace Papers.arxiv_2506_13979

/-- **Main Theorem** (Theorem 4): for every finite connected simple graph `G` of maximum
degree `Δ = G.maxDegree`, the distinguishing chromatic index of type I of its symmetric digraph
satisfies `χ'_{D_{1,2}}(G.toDigraph) ≤ ⌈2 √Δ⌉₊`. -/
theorem distTypeIArcChromaticIndex_le_ceil_two_sqrt_maxDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    G.toDigraph.distTypeIArcChromaticIndex ≤ ⌈2 * Real.sqrt G.maxDegree⌉₊ := by
  by_cases h2 : G.maxDegree ≤ 2
  · exact distTypeIArcChromaticIndex_le_of_maxDegree_le_two G hG h2
  · by_cases h4 : G.maxDegree ≤ 4
    · exact distTypeIArcChromaticIndex_le_of_maxDegree_three_or_four G hG (by omega) h4
    · by_cases h6 : G.maxDegree ≤ 6
      · exact distTypeIArcChromaticIndex_le_of_maxDegree_five_or_six G hG (by omega) h6
      · exact distTypeIArcChromaticIndex_le_of_maxDegree_ge_seven G hG (by omega)

/-- For every finite connected simple graph `G` of maximum degree `Δ = G.maxDegree`, the
distinguishing chromatic index forbidding monochromatic 2-paths only satisfies
`χ'_{D_2}(G.toDigraph) ≤ ⌈2 √Δ⌉₊`. -/
theorem distTwoPathArcChromaticIndex_le_ceil_two_sqrt_maxDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    G.toDigraph.distTwoPathArcChromaticIndex ≤ ⌈2 * Real.sqrt G.maxDegree⌉₊ :=
  (distTwoPathArcChromaticIndex_le_distTypeIArcChromaticIndex G hG).trans
    (distTypeIArcChromaticIndex_le_ceil_two_sqrt_maxDegree G hG)

/-- For every `k ≥ 1`, the odd-order symmetric directed path satisfies the strict inequality
`χ'_{D_2}(P_{2k+1}.toDigraph) < χ'_{D_{1,2}}(P_{2k+1}.toDigraph)` (specifically `2 < 3`). -/
theorem distTwoPath_lt_distTypeI_pathGraph_odd {k : ℕ}
    (hk : 1 ≤ k) :
    (SimpleGraph.pathGraph (2 * k + 1)).toDigraph.distTwoPathArcChromaticIndex <
      (SimpleGraph.pathGraph (2 * k + 1)).toDigraph.distTypeIArcChromaticIndex := by
  rw [distTwoPathArcChromaticIndex_pathGraph_odd hk,
    distTypeIArcChromaticIndex_pathGraph_odd hk]
  omega

private lemma completeGraph_connected_fin {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.completeGraph (Fin n)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact ⟨.nil⟩
  · exact ⟨.cons huv .nil⟩

private lemma completeBipartiteGraph_four_four_connected :
    (completeBipartiteGraph (Fin 4) (Fin 4)).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  rcases u with i | j <;> rcases v with i' | j'
  · exact ⟨.cons (v := Sum.inr 0) (Or.inl ⟨rfl, rfl⟩) (.cons (Or.inr ⟨rfl, rfl⟩) .nil)⟩
  · exact ⟨.cons (Or.inl ⟨rfl, rfl⟩) .nil⟩
  · exact ⟨.cons (Or.inr ⟨rfl, rfl⟩) .nil⟩
  · exact ⟨.cons (v := Sum.inl 0) (Or.inr ⟨rfl, rfl⟩) (.cons (Or.inl ⟨rfl, rfl⟩) .nil)⟩

private lemma completeBipartiteGraph_four_four_degree
    [DecidableRel (completeBipartiteGraph (Fin 4) (Fin 4)).Adj] (v : Fin 4 ⊕ Fin 4) :
    (completeBipartiteGraph (Fin 4) (Fin 4)).degree v = 4 := by
  cases v with
  | inl i =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : (completeBipartiteGraph (Fin 4) (Fin 4)).neighborFinset (Sum.inl i) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x; cases x <;> simp [SimpleGraph.mem_neighborFinset]
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  | inr j =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : (completeBipartiteGraph (Fin 4) (Fin 4)).neighborFinset (Sum.inr j) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x; cases x <;> simp [SimpleGraph.mem_neighborFinset]
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma completeBipartiteGraph_four_four_maxDegree
    [DecidableRel (completeBipartiteGraph (Fin 4) (Fin 4)).Adj] :
    (completeBipartiteGraph (Fin 4) (Fin 4)).maxDegree = 4 := by
  obtain ⟨v, hv⟩ := exists_vertex_degree_eq_maxDegree (completeBipartiteGraph (Fin 4) (Fin 4))
  rw [← hv, completeBipartiteGraph_four_four_degree]

/-- Concrete intended-domain non-vacuity check: instantiates the main upper bounds across all
degree regimes (`K_4`, `K_{4,4}`, `K_7`, `K_{10}`, `K_{14}`) and exhibits concrete non-degenerate
inhabitants of `BFSState` and `BFSStageSlice` on `K_{4,4}`. -/
theorem main_bounds_concrete_witnesses :
    ((SimpleGraph.completeGraph (Fin 4)).toDigraph.distTypeIArcChromaticIndex ≤
        ⌈2 * Real.sqrt (SimpleGraph.completeGraph (Fin 4)).maxDegree⌉₊) ∧
    ((SimpleGraph.completeGraph (Fin 5)).toDigraph.distTypeIArcChromaticIndex ≤
        ⌈2 * Real.sqrt (SimpleGraph.completeGraph (Fin 5)).maxDegree⌉₊) ∧
    ((SimpleGraph.completeGraph (Fin 7)).toDigraph.distTypeIArcChromaticIndex ≤
        ⌈2 * Real.sqrt (SimpleGraph.completeGraph (Fin 7)).maxDegree⌉₊) ∧
    ((SimpleGraph.completeGraph (Fin 10)).toDigraph.distTypeIArcChromaticIndex ≤
        ⌈2 * Real.sqrt (SimpleGraph.completeGraph (Fin 10)).maxDegree⌉₊) ∧
    ((SimpleGraph.completeGraph (Fin 14)).toDigraph.distTwoPathArcChromaticIndex ≤
        ⌈2 * Real.sqrt (SimpleGraph.completeGraph (Fin 14)).maxDegree⌉₊) ∧
    ∀ [DecidableRel (completeBipartiteGraph (Fin 4) (Fin 4)).Adj],
      ((completeBipartiteGraph (Fin 4) (Fin 4)).toDigraph.distTypeIArcChromaticIndex ≤
          ⌈2 * Real.sqrt (completeBipartiteGraph (Fin 4) (Fin 4)).maxDegree⌉₊) ∧
      Nonempty (BFSState (completeBipartiteGraph (Fin 4) (Fin 4)) 4 (Sum.inl 0)) ∧
      Nonempty (BFSStageSlice (completeBipartiteGraph (Fin 4) (Fin 4)) (Sum.inl 0)
        (insert (Sum.inl 0)
          ((completeBipartiteGraph (Fin 4) (Fin 4)).neighborFinset (Sum.inl 0)))) := by
  refine ⟨distTypeIArcChromaticIndex_le_ceil_two_sqrt_maxDegree _
      (completeGraph_connected_fin (by omega)),
    distTypeIArcChromaticIndex_le_ceil_two_sqrt_maxDegree _
      (completeGraph_connected_fin (by omega)),
    distTypeIArcChromaticIndex_le_ceil_two_sqrt_maxDegree _
      (completeGraph_connected_fin (by omega)),
    distTypeIArcChromaticIndex_le_ceil_two_sqrt_maxDegree _
      (completeGraph_connected_fin (by omega)),
    distTwoPathArcChromaticIndex_le_ceil_two_sqrt_maxDegree _
      (completeGraph_connected_fin (by omega)),
    ?_⟩
  intro _
  have hK44_conn := completeBipartiteGraph_four_four_connected
  have hw : (completeBipartiteGraph (Fin 4) (Fin 4)).degree (Sum.inl 0) =
      (completeBipartiteGraph (Fin 4) (Fin 4)).maxDegree := by
    rw [completeBipartiteGraph_four_four_degree, completeBipartiteGraph_four_four_maxDegree]
  have hΔ4 : (completeBipartiteGraph (Fin 4) (Fin 4)).maxDegree = 4 :=
    completeBipartiteGraph_four_four_maxDegree
  let st : BFSState (completeBipartiteGraph (Fin 4) (Fin 4)) 4 (Sum.inl 0) :=
    BFSState.init (completeBipartiteGraph (Fin 4) (Fin 4)) hw (by omega) (by omega) (by omega)
  have hS : st.S ≠ Finset.univ := by
    intro huniv
    have hmem : (Sum.inl 1 : Fin 4 ⊕ Fin 4) ∈ st.S := by rw [huniv]; exact Finset.mem_univ _
    rw [BFSState.init_S, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hmem
    rcases hmem with h0 | hadj
    · exact absurd h0 (by decide)
    · exact absurd hadj (by simp [completeBipartiteGraph])
  have hslice : BFSStageSlice (completeBipartiteGraph (Fin 4) (Fin 4)) (Sum.inl 0) st.S :=
    st.nextSlice hK44_conn hS
  rw [BFSState.init_S] at hslice
  exact ⟨distTypeIArcChromaticIndex_le_ceil_two_sqrt_maxDegree _ hK44_conn, ⟨st⟩, ⟨hslice⟩⟩

end Papers.arxiv_2506_13979
