module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Antichain
public import Mathlib.Order.Cover
public import Papers.arxiv_2504_00301.DCGraph

/-!
# Maximal Edges, Minimal Missing Edges, Antichains, and Stanley Coverings

This module formalizes the maximal edges $m(G)$ and minimal missing edges $M(G)$ of a downward
closed graph $G \in \mathrm{DC}_N$, proves Proposition 5.2
characterizing when $E(G_1) \Delta E(G_2)$ is an antichain for the nesting poset $(E_N, \preceq_E)$,
and characterizes covering relations in the Stanley lattice (`arXiv:2504.00301`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2504_00301.DCGraph.maximalEdges`,
  `Papers.arxiv_2504_00301.DCGraph.mem_maximalEdges_iff_rightEnd`
- `Papers.arxiv_2504_00301.DCGraph.minimalMissingEdges`,
  `Papers.arxiv_2504_00301.DCGraph.mem_minimalMissingEdges_iff_insert_lower`,
  `Papers.arxiv_2504_00301.DCGraph.mem_minimalMissingEdges_iff_rightEnd`
- `Papers.arxiv_2504_00301.sdiff_subset_maximal_minimal_iff_isAntichain`
- `Papers.arxiv_2504_00301.src_injective_on_symmDiff_of_isAntichain`,
  `Papers.arxiv_2504_00301.card_symmDiff_le_pred_of_isAntichain`
- `Papers.arxiv_2504_00301.covBy_iff_lt_and_card_symmDiff_eq_one`,
  `Papers.arxiv_2504_00301.covBy_or_covBy_iff_isAntichain_and_card_symmDiff_eq_one`

## Source correspondence

- `main.tex`:
  - `\label{subsec:LBMproperties}` (line 253): `covBy_iff_lt_and_card_symmDiff_eq_one`,
    `covBy_or_covBy_iff_isAntichain_and_card_symmDiff_eq_one`.
  - `\label{subsec:solving}` (lines 988–996): `DCGraph.maximalEdges`,
    `DCGraph.mem_maximalEdges_iff_rightEnd`.
  - `\label{sec:adjacency}` & `\label{prop:equivalentcharac}` (lines 1165–1195):
    `DCGraph.minimalMissingEdges`, `DCGraph.mem_minimalMissingEdges_iff_insert_lower`,
    `sdiff_subset_maximal_minimal_iff_isAntichain`, `src_injective_on_symmDiff_of_isAntichain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00301

namespace DCGraph

/-- The set $m(G)$ of maximal directed edges of `G` with respect to the nesting order. -/
def maximalEdges {N : ℕ} (G : DCGraph N) : Finset (DirectedEdge N) :=
  G.edges.filter fun e ↦ ∀ e' ∈ G.edges, e ≤ e' → e' = e

/-- Definitional unfolding of `DCGraph.maximalEdges`. -/
theorem maximalEdges_def {N : ℕ} (G : DCGraph N) :
    G.maximalEdges = G.edges.filter fun e ↦ ∀ e' ∈ G.edges, e ≤ e' → e' = e := by rfl

@[simp, grind =]
theorem mem_maximalEdges_iff {N : ℕ} {G : DCGraph N} {e : DirectedEdge N} :
    e ∈ G.maximalEdges ↔ e ∈ G.edges ∧ ∀ e' ∈ G.edges, e ≤ e' → e' = e := by
  rw [maximalEdges_def, Finset.mem_filter]

/-- Every maximal edge of `G` is an edge of `G`. -/
theorem maximalEdges_subset_edges {N : ℕ} (G : DCGraph N) : G.maximalEdges ⊆ G.edges := by
  rw [maximalEdges_def]; exact Finset.filter_subset _ _

/-- Every edge `e ∈ G.edges` is nested inside at least one maximal edge `e' ∈ G.maximalEdges`. -/
theorem exists_mem_maximalEdges_ge {N : ℕ} {G : DCGraph N} {e : DirectedEdge N}
    (he : e ∈ G.edges) : ∃ e' ∈ G.maximalEdges, e ≤ e' := by
  let S := G.edges.filter fun d ↦ e ≤ d
  obtain ⟨e', he'S, hmax⟩ := Finset.exists_max_image S (fun d ↦ d.dst.val - d.src.val)
    ⟨e, Finset.mem_filter.mpr ⟨he, le_rfl⟩⟩
  rcases Finset.mem_filter.mp he'S with ⟨he'G, hee'⟩
  refine ⟨e', mem_maximalEdges_iff.mpr ⟨he'G, fun d hdG he'd ↦ ?_⟩, hee'⟩
  have hspan := hmax d (Finset.mem_filter.mpr ⟨hdG, hee'.trans he'd⟩)
  rw [DirectedEdge.le_iff, Fin.le_def, Fin.le_def] at he'd
  have hlt := Fin.lt_def.mp e'.src_lt_dst
  exact DirectedEdge.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Characterization of `G.maximalEdges` via `G.rightEnd` and `G.prevRightEnd`: `e ∈ m(G)` iff
`e.dst = G.rightEnd e.src` and `G.prevRightEnd e.src < G.rightEnd e.src`. -/
theorem mem_maximalEdges_iff_rightEnd {N : ℕ} {G : DCGraph N} {e : DirectedEdge N} :
    e ∈ G.maximalEdges ↔
      e.dst = G.rightEnd e.src ∧ G.prevRightEnd e.src < G.rightEnd e.src := by
  rw [mem_maximalEdges_iff, mem_edges_iff_le_rightEnd]
  constructor
  · rintro ⟨hle, hmax⟩
    have hlt_re : e.src < G.rightEnd e.src := e.src_lt_dst.trans_le hle
    have hd_mem : DirectedEdge.mk' e.src (G.rightEnd e.src) hlt_re ∈ G.edges := by
      rw [mem_edges_iff_le_rightEnd, DirectedEdge.src_mk', DirectedEdge.dst_mk']
    have hd_eq := hmax _ hd_mem (DirectedEdge.le_iff.mpr
      ⟨by rw [DirectedEdge.src_mk'], by rw [DirectedEdge.dst_mk']; exact hle⟩)
    have hdst : e.dst = G.rightEnd e.src := by
      have h := congrArg DirectedEdge.dst hd_eq
      rw [DirectedEdge.dst_mk'] at h
      exact h.symm
    refine ⟨hdst, ?_⟩
    rw [prevRightEnd_def]
    split_ifs with h0
    · have hi0 : (⟨0, Nat.zero_lt_of_lt e.src.isLt⟩ : Fin N) = e.src := Fin.ext h0.symm
      rw [hi0]; exact hlt_re
    · by_contra! hge
      have hs_pos : 0 < e.src.val := Nat.pos_of_ne_zero h0
      let i' : Fin N := ⟨e.src.val - 1, by omega⟩
      have hpeq : G.rightEnd i' = G.rightEnd e.src :=
        le_antisymm (G.rightEnd_mono (Fin.le_def.mpr (by dsimp [i']; omega))) hge
      have hi'lt : i' < e.dst := Fin.lt_def.mpr
        (by have hs := Fin.lt_def.mp e.src_lt_dst; dsimp [i']; omega)
      have hd'_mem : DirectedEdge.mk' i' e.dst hi'lt ∈ G.edges := by
        rw [mem_edges_iff_le_rightEnd, DirectedEdge.src_mk', DirectedEdge.dst_mk', hdst, hpeq]
      have hd'_le : e ≤ DirectedEdge.mk' i' e.dst hi'lt := by
        refine DirectedEdge.le_iff.mpr ⟨?_, by rw [DirectedEdge.dst_mk']⟩
        simp only [DirectedEdge.src_mk', Fin.le_def, i']
        omega
      have hd'_eq := hmax _ hd'_mem hd'_le
      have hsrc := congrArg DirectedEdge.src hd'_eq
      rw [DirectedEdge.src_mk'] at hsrc
      have hval_eq : i'.val = e.src.val := congrArg Fin.val hsrc
      dsimp [i'] at hval_eq; omega
  · rintro ⟨hdst, hprev⟩
    refine ⟨hdst.le, fun e' he' hle ↦ ?_⟩
    rw [mem_edges_iff_le_rightEnd] at he'; rw [DirectedEdge.le_iff] at hle
    have hsrc_eq : e'.src = e.src := by
      rcases eq_or_lt_of_le hle.1 with heq | hlt
      · exact heq
      · exfalso
        have hlt' := Fin.lt_def.mp hlt
        have h0 : e.src.val ≠ 0 := by omega
        rw [prevRightEnd_def] at hprev
        simp only [h0, ↓reduceDIte] at hprev
        have hle_pred : e'.src ≤ ⟨e.src.val - 1, by omega⟩ := Fin.le_def.mpr (by dsimp; omega)
        have hchain := (hdst.symm.le.trans hle.2).trans (he'.trans (G.rightEnd_mono hle_pred))
        exact (hprev.trans_le hchain).false
    exact DirectedEdge.ext hsrc_eq (le_antisymm (he'.trans (by rw [hsrc_eq, ← hdst])) hle.2)

/-- At most one maximal edge of `G` can start at any given source vertex `i`. -/
theorem src_injective_on_maximalEdges {N : ℕ} (G : DCGraph N) :
    Set.InjOn DirectedEdge.src (G.maximalEdges : Set (DirectedEdge N)) := fun _ he₁ _ he₂ hsrc ↦
  DirectedEdge.ext hsrc (by
    rw [(mem_maximalEdges_iff_rightEnd.mp he₁).1, (mem_maximalEdges_iff_rightEnd.mp he₂).1, hsrc])

@[simp]
theorem maximalEdges_empty (N : ℕ) : (empty N).maximalEdges = ∅ := by
  ext e; simp only [mem_maximalEdges_iff, edges_empty, Finset.notMem_empty, false_and]

@[simp]
theorem maximalEdges_complete (N : ℕ) :
    (complete N).maximalEdges =
      if h : 1 < N then
        {DirectedEdge.mk' ⟨0, by omega⟩ ⟨N - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))}
      else ∅ := by
  ext e; split_ifs with h
  · rw [mem_maximalEdges_iff_rightEnd, Finset.mem_singleton]
    simp only [rightEnd_complete, prevRightEnd_def, Fin.lt_def]
    split_ifs with h0
    · refine ⟨fun ⟨hdst, _⟩ ↦ DirectedEdge.ext
        (by rw [DirectedEdge.src_mk']; exact Fin.ext h0)
        (by rw [DirectedEdge.dst_mk']; exact hdst), fun he ↦ ?_⟩
      rw [he, DirectedEdge.dst_mk']; dsimp; omega
    · simp only [lt_self_iff_false, and_false, false_iff]
      intro he
      have hsrc := congrArg DirectedEdge.src he
      rw [DirectedEdge.src_mk'] at hsrc
      exact h0 (congrArg Fin.val hsrc)
  · simp only [mem_maximalEdges_iff, Finset.notMem_empty, iff_false]
    have hs := e.src.isLt; have hd := e.dst.isLt; have hlt := Fin.lt_def.mp e.src_lt_dst; omega

@[simp]
theorem maximalEdges_line (N : ℕ) : (line N).maximalEdges = (line N).edges := by
  ext e; rw [mem_maximalEdges_iff]
  refine ⟨And.left, fun he ↦ ⟨he, fun e' he' hle ↦ ?_⟩⟩
  rw [mem_edges_line] at he he'; rw [DirectedEdge.le_iff, Fin.le_def, Fin.le_def] at hle
  exact DirectedEdge.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- The set $M(G)$ of minimal missing directed edges of `G` (minimal elements of
$E_N \setminus E(G)$). -/
def minimalMissingEdges {N : ℕ} (G : DCGraph N) : Finset (DirectedEdge N) :=
  Finset.univ.filter fun e ↦ e ∉ G.edges ∧ ∀ e' ∉ G.edges, e' ≤ e → e' = e

/-- Definitional unfolding of `DCGraph.minimalMissingEdges`. -/
theorem minimalMissingEdges_def {N : ℕ} (G : DCGraph N) :
    G.minimalMissingEdges =
      Finset.univ.filter fun e ↦ e ∉ G.edges ∧ ∀ e' ∉ G.edges, e' ≤ e → e' = e := by rfl

@[simp, grind =]
theorem mem_minimalMissingEdges_iff {N : ℕ} {G : DCGraph N} {e : DirectedEdge N} :
    e ∈ G.minimalMissingEdges ↔ e ∉ G.edges ∧ ∀ e' ∉ G.edges, e' ≤ e → e' = e := by
  simp only [minimalMissingEdges_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `G.edges` and `G.minimalMissingEdges` are disjoint. -/
theorem disjoint_edges_minimalMissingEdges {N : ℕ} (G : DCGraph N) :
    Disjoint G.edges G.minimalMissingEdges :=
  Finset.disjoint_left.mpr fun _ he hm ↦ (mem_minimalMissingEdges_iff.mp hm).1 he

/-- Every non-edge `e ∉ G.edges` contains at least one `e' ∈ G.minimalMissingEdges` (`e' ≤ e`). -/
theorem exists_mem_minimalMissingEdges_le {N : ℕ} {G : DCGraph N} {e : DirectedEdge N}
    (he : e ∉ G.edges) : ∃ e' ∈ G.minimalMissingEdges, e' ≤ e := by
  let S := Finset.univ.filter fun d : DirectedEdge N ↦ d ∉ G.edges ∧ d ≤ e
  obtain ⟨e', he'S, hmin⟩ := Finset.exists_min_image S (fun d ↦ d.dst.val - d.src.val)
    ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he, le_rfl⟩⟩
  rcases Finset.mem_filter.mp he'S with ⟨_, he'G, he'e⟩
  refine ⟨e', mem_minimalMissingEdges_iff.mpr ⟨he'G, fun d hdG hde' ↦ ?_⟩, he'e⟩
  have hspan := hmin d (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hdG, hde'.trans he'e⟩)
  rw [DirectedEdge.le_iff, Fin.le_def, Fin.le_def] at hde'
  have hlt := Fin.lt_def.mp d.src_lt_dst
  exact DirectedEdge.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Equivalence between `e ∈ G.minimalMissingEdges` and `insert e G.edges` being downward closed
with `e ∉ G.edges`. -/
theorem mem_minimalMissingEdges_iff_insert_lower {N : ℕ} {G : DCGraph N} {e : DirectedEdge N} :
    e ∈ G.minimalMissingEdges ↔
      e ∉ G.edges ∧ ∀ ⦃d d' : DirectedEdge N⦄, d' ≤ d → d ∈ insert e G.edges →
        d' ∈ insert e G.edges := by
  rw [mem_minimalMissingEdges_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin d d' hle hd ↦ ?_, fun hlow e' he' hle ↦ ?_⟩
  · rcases Finset.mem_insert.mp hd with rfl | hdG
    · by_cases hd'G : d' ∈ G.edges
      · exact Finset.mem_insert_of_mem hd'G
      · exact Finset.mem_insert.mpr (Or.inl (hmin d' hd'G hle))
    · exact Finset.mem_insert_of_mem (G.lower' hle hdG)
  · exact (Finset.mem_insert.mp (hlow hle (Finset.mem_insert_self e G.edges))).resolve_right he'

/-- Adjoining `e ∈ G.minimalMissingEdges` to `G` yields a downward closed graph. -/
def insertMinimalMissingEdge {N : ℕ} (G : DCGraph N) {e : DirectedEdge N}
    (he : e ∈ G.minimalMissingEdges) : DCGraph N where
  edges := insert e G.edges
  lower' := (mem_minimalMissingEdges_iff_insert_lower.mp he).2

@[simp, grind =]
theorem edges_insertMinimalMissingEdge {N : ℕ} (G : DCGraph N) {e : DirectedEdge N}
    (he : e ∈ G.minimalMissingEdges) :
    (G.insertMinimalMissingEdge he).edges = insert e G.edges := by rfl

/-- Characterization of `G.minimalMissingEdges` via `G.rightEnd`. -/
theorem mem_minimalMissingEdges_iff_rightEnd {N : ℕ} {G : DCGraph N} {e : DirectedEdge N} :
    e ∈ G.minimalMissingEdges ↔
      e.dst.val = (G.rightEnd e.src).val + 1 ∧
        ∀ h : e.src.val + 1 < N, e.dst ≤ G.rightEnd ⟨e.src.val + 1, h⟩ := by
  rw [mem_minimalMissingEdges_iff]
  constructor
  · rintro ⟨hne, hmin⟩
    rw [mem_edges_iff_le_rightEnd, not_le, Fin.lt_def] at hne
    have hre_ge := Fin.le_def.mp (G.le_rightEnd e.src); have hdst_N := e.dst.isLt
    let j₀ : Fin N := ⟨(G.rightEnd e.src).val + 1, by omega⟩
    let d₀ : DirectedEdge N := DirectedEdge.mk' e.src j₀ (Fin.lt_def.mpr (by dsimp [j₀]; omega))
    have hd₀_not : d₀ ∉ G.edges := by
      rw [mem_edges_iff_le_rightEnd, not_le]
      simp only [d₀, j₀, DirectedEdge.src_mk', DirectedEdge.dst_mk', Fin.lt_def]
      omega
    have hd₀_eq := hmin d₀ hd₀_not (DirectedEdge.le_iff.mpr
      ⟨by simp only [d₀, DirectedEdge.src_mk']; exact le_rfl,
        by simp only [d₀, j₀, DirectedEdge.dst_mk', Fin.le_def]; omega⟩)
    have hdst_eq : e.dst.val = (G.rightEnd e.src).val + 1 := by
      have h := congrArg DirectedEdge.dst hd₀_eq
      dsimp only [d₀] at h
      rw [DirectedEdge.dst_mk'] at h
      exact (congrArg Fin.val h).symm
    refine ⟨hdst_eq, fun h ↦ ?_⟩
    rcases eq_or_lt_of_le (show e.src.val + 1 ≤ e.dst.val by omega) with heq1 | hlt1
    · have hfin : (⟨e.src.val + 1, h⟩ : Fin N) = e.dst := Fin.ext heq1
      rw [hfin]; exact G.le_rightEnd e.dst
    · let d₁ : DirectedEdge N := DirectedEdge.mk' ⟨e.src.val + 1, h⟩ e.dst (Fin.lt_def.mpr hlt1)
      have hd₁_ne : d₁ ≠ e := fun heq ↦ by
        have hs := congrArg DirectedEdge.src heq
        dsimp only [d₁] at hs
        rw [DirectedEdge.src_mk'] at hs
        have hsv := congrArg Fin.val hs
        dsimp at hsv; omega
      have hd₁_mem : d₁ ∈ G.edges := by
        by_contra hd₁_not
        exact hd₁_ne (hmin d₁ hd₁_not (DirectedEdge.le_iff.mpr
          ⟨by simp only [d₁, DirectedEdge.src_mk', Fin.le_def]; exact Nat.le_succ _,
            by simp only [d₁, DirectedEdge.dst_mk']; exact le_rfl⟩))
      have hle := mem_edges_iff_le_rightEnd.mp hd₁_mem
      dsimp only [d₁] at hle
      rwa [DirectedEdge.dst_mk', DirectedEdge.src_mk'] at hle
  · rintro ⟨hdst_eq, hsucc⟩
    refine ⟨by rw [mem_edges_iff_le_rightEnd, not_le, Fin.lt_def]; omega, fun e' he' hle ↦ ?_⟩
    rw [mem_edges_iff_le_rightEnd, not_le, Fin.lt_def] at he'; rw [DirectedEdge.le_iff] at hle
    have hsrc_eq : e'.src = e.src := by
      rcases eq_or_lt_of_le hle.1 with heq | hlt
      · exact heq.symm
      · exfalso
        have hlt_val := Fin.lt_def.mp hlt
        have hN1 : e.src.val + 1 < N := Nat.lt_of_le_of_lt hlt_val e'.src.isLt
        have hchain := hle.2.trans ((hsucc hN1).trans (G.rightEnd_mono (Fin.le_def.mpr hlt_val)))
        exact (Nat.lt_of_le_of_lt (Fin.le_def.mp hchain) he').false
    have hdst_le := Fin.le_def.mp hle.2; rw [hsrc_eq] at he'
    exact DirectedEdge.ext hsrc_eq (Fin.ext (by omega))

/-- At most one minimal missing edge of `G` can start at any given source vertex `i`. -/
theorem src_injective_on_minimalMissingEdges {N : ℕ} (G : DCGraph N) :
    Set.InjOn DirectedEdge.src (G.minimalMissingEdges : Set (DirectedEdge N)) :=
  fun _ he₁ _ he₂ hsrc ↦ DirectedEdge.ext hsrc (Fin.ext (by
    rw [(mem_minimalMissingEdges_iff_rightEnd.mp he₁).1,
      (mem_minimalMissingEdges_iff_rightEnd.mp he₂).1, hsrc]))

@[simp]
theorem minimalMissingEdges_complete (N : ℕ) : (complete N).minimalMissingEdges = ∅ := by
  ext e; simp only [mem_minimalMissingEdges_iff, edges_complete, Finset.mem_univ, not_true_eq_false,
    false_and, Finset.notMem_empty]

@[simp]
theorem minimalMissingEdges_empty (N : ℕ) :
    (empty N).minimalMissingEdges = (line N).edges := by
  ext e; rw [mem_minimalMissingEdges_iff_rightEnd, mem_edges_line]
  simp only [rightEnd_empty, Fin.le_def]
  exact ⟨And.left, fun h ↦ ⟨h, fun _ ↦ by omega⟩⟩

@[simp]
theorem minimalMissingEdges_line (N : ℕ) :
    (line N).minimalMissingEdges =
      Finset.univ.filter fun e : DirectedEdge N ↦ e.dst.val = e.src.val + 2 := by
  ext e; rw [mem_minimalMissingEdges_iff_rightEnd]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hlt := Fin.lt_def.mp e.src_lt_dst; have hdN := e.dst.isLt
  have hs1 : e.src.val + 1 < N := by omega
  have hre1 : (line N).rightEnd e.src = ⟨e.src.val + 1, hs1⟩ := by
    rw [rightEnd_line]; split_ifs; rfl
  rw [hre1]
  refine ⟨And.left, fun hdst ↦ ⟨hdst, fun h ↦ ?_⟩⟩
  have hs2 : (⟨e.src.val + 1, h⟩ : Fin N).val + 1 < N := by dsimp; omega
  rw [rightEnd_line]
  split_ifs
  rw [Fin.le_def]
  dsimp at hdst ⊢
  omega

end DCGraph

/-- **Antichain characterization of relative maximal and minimal missing edges**
(Proposition 5.2).
`G₁.edges \ G₂.edges ⊆ G₁.maximalEdges` and `G₂.edges \ G₁.edges ⊆ G₁.minimalMissingEdges` hold
jointly iff `symmDiff G₁.edges G₂.edges` is an antichain in `(DirectedEdge N, ≤)`. -/
theorem sdiff_subset_maximal_minimal_iff_isAntichain {N : ℕ} (G₁ G₂ : DCGraph N) :
    G₁.edges \ G₂.edges ⊆ G₁.maximalEdges ∧ G₂.edges \ G₁.edges ⊆ G₁.minimalMissingEdges ↔
      IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N)) := by
  rw [← Finset.coe_symmDiff]
  constructor
  · rintro ⟨hmax, hmin⟩ a ha b hb hne hle
    rw [Finset.mem_coe, Finset.mem_symmDiff] at ha hb
    rcases ha with ⟨ha₁, ha₂⟩ | ⟨ha₂, ha₁⟩ <;> rcases hb with ⟨hb₁, hb₂⟩ | ⟨hb₂, hb₁⟩
    · exact hne ((DCGraph.mem_maximalEdges_iff.mp (hmax (Finset.mem_sdiff.mpr ⟨ha₁, ha₂⟩))).2
        b hb₁ hle).symm
    · exact ha₂ (G₂.lower' hle hb₂)
    · exact ha₁ (G₁.lower' hle hb₁)
    · exact hne ((DCGraph.mem_minimalMissingEdges_iff.mp
        (hmin (Finset.mem_sdiff.mpr ⟨hb₂, hb₁⟩))).2 a ha₁ hle)
  · intro hanti
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · rcases Finset.mem_sdiff.mp he with ⟨he₁, he₂⟩
      refine DCGraph.mem_maximalEdges_iff.mpr ⟨he₁, fun e' he'₁ hle ↦ ?_⟩
      by_contra hne
      have he'₂ : e' ∉ G₂.edges := fun hm ↦ he₂ (G₂.lower' hle hm)
      exact hanti (Finset.mem_coe.mpr (Finset.mem_symmDiff.mpr (Or.inl ⟨he₁, he₂⟩)))
        (Finset.mem_coe.mpr (Finset.mem_symmDiff.mpr (Or.inl ⟨he'₁, he'₂⟩))) (Ne.symm hne) hle
    · rcases Finset.mem_sdiff.mp he with ⟨he₂, he₁⟩
      refine DCGraph.mem_minimalMissingEdges_iff.mpr ⟨he₁, fun e' he'₁ hle ↦ ?_⟩
      by_contra hne
      have he'₂ : e' ∈ G₂.edges := G₂.lower' hle he₂
      exact hanti (Finset.mem_coe.mpr (Finset.mem_symmDiff.mpr (Or.inr ⟨he'₂, he'₁⟩)))
        (Finset.mem_coe.mpr (Finset.mem_symmDiff.mpr (Or.inr ⟨he₂, he₁⟩))) hne hle

/-- Whenever `symmDiff G₁.edges G₂.edges` is an antichain for the nesting order, `DirectedEdge.src`
is injective on `symmDiff G₁.edges G₂.edges`. -/
theorem src_injective_on_symmDiff_of_isAntichain {N : ℕ} {G₁ G₂ : DCGraph N}
    (hanti : IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N))) :
    Set.InjOn DirectedEdge.src (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N)) := by
  intro e₁ he₁ e₂ he₂ hsrc
  by_contra hne
  rcases le_total e₁.dst e₂.dst with hdst | hdst
  · exact hanti he₁ he₂ hne (DirectedEdge.le_iff.mpr ⟨hsrc.symm.le, hdst⟩)
  · exact hanti he₂ he₁ (Ne.symm hne) (DirectedEdge.le_iff.mpr ⟨hsrc.le, hdst⟩)

/-- Whenever `symmDiff G₁.edges G₂.edges` is an antichain, its cardinality is at most `N - 1`. -/
theorem card_symmDiff_le_pred_of_isAntichain {N : ℕ} {G₁ G₂ : DCGraph N}
    (hanti : IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N))) :
    (symmDiff G₁.edges G₂.edges).card ≤ N - 1 := by
  let srcInit : DirectedEdge N → Fin (N - 1) := fun e ↦
    ⟨e.src.val, by have hlt := Fin.lt_def.mp e.src_lt_dst; have hd := e.dst.isLt; omega⟩
  have hinj : Set.InjOn srcInit ((symmDiff G₁.edges G₂.edges : Finset (DirectedEdge N)) :
      Set (DirectedEdge N)) := by
    rw [Finset.coe_symmDiff]
    intro e₁ he₁ e₂ he₂ h
    have hval : (srcInit e₁).val = (srcInit e₂).val := congrArg Fin.val h
    exact src_injective_on_symmDiff_of_isAntichain hanti he₁ he₂ (Fin.ext hval)
  calc
    (symmDiff G₁.edges G₂.edges).card = ((symmDiff G₁.edges G₂.edges).image srcInit).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = N - 1 := Finset.card_fin (N - 1)

/-- If `(symmDiff G₁.edges G₂.edges).card = 1`, then `symmDiff G₁.edges G₂.edges` is an antichain
and `G₁ < G₂ ∨ G₂ < G₁`. -/
theorem isAntichain_and_lt_or_gt_of_card_symmDiff_eq_one {N : ℕ} {G₁ G₂ : DCGraph N}
    (hcard : (symmDiff G₁.edges G₂.edges).card = 1) :
    IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N)) ∧
      (G₁ < G₂ ∨ G₂ < G₁) := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  have hanti : IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N)) := by
    rw [← Finset.coe_symmDiff, he, Finset.coe_singleton]
    exact Set.Subsingleton.isAntichain Set.subsingleton_singleton _
  refine ⟨hanti, ?_⟩
  rcases Finset.mem_symmDiff.mp (he ▸ Finset.mem_singleton_self e) with ⟨he₁, he₂⟩ | ⟨he₂, he₁⟩
  · refine Or.inr (DCGraph.lt_iff_edges_ssubset.mpr (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩))
    · intro d hd₂; by_contra hd₁
      have hd_eq : d = e :=
        Finset.mem_singleton.mp (he ▸ Finset.mem_symmDiff.mpr (Or.inr ⟨hd₂, hd₁⟩))
      exact he₂ (hd_eq ▸ hd₂)
    · exact fun hsub_eq ↦ he₂ (hsub_eq ▸ he₁)
  · refine Or.inl (DCGraph.lt_iff_edges_ssubset.mpr (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩))
    · intro d hd₁; by_contra hd₂
      have hd_eq : d = e :=
        Finset.mem_singleton.mp (he ▸ Finset.mem_symmDiff.mpr (Or.inl ⟨hd₁, hd₂⟩))
      exact he₁ (hd_eq ▸ hd₁)
    · exact fun hsub_eq ↦ he₁ (hsub_eq.symm ▸ he₂)

/-- **Stanley lattice covering characterization.** `G₂` covers `G₁` (`CovBy G₁ G₂`) in `DCGraph N`
if and only if `G₁ < G₂` and `(symmDiff G₁.edges G₂.edges).card = 1`. -/
theorem covBy_iff_lt_and_card_symmDiff_eq_one {N : ℕ} (G₁ G₂ : DCGraph N) :
    CovBy G₁ G₂ ↔ G₁ < G₂ ∧ (symmDiff G₁.edges G₂.edges).card = 1 := by
  constructor
  · intro hcov
    have hssub : G₁.edges ⊂ G₂.edges := DCGraph.lt_iff_edges_ssubset.mp hcov.lt
    obtain ⟨d, hd₂, hd₁⟩ := Finset.exists_of_ssubset hssub
    obtain ⟨e, he_min, hed⟩ := G₁.exists_mem_minimalMissingEdges_le hd₁
    have he₂ : e ∈ G₂.edges := G₂.lower' hed hd₂
    have he₁ : e ∉ G₁.edges := (DCGraph.mem_minimalMissingEdges_iff.mp he_min).1
    let H := G₁.insertMinimalMissingEdge he_min
    have hG₁H : G₁ < H := by
      rw [DCGraph.lt_iff_edges_ssubset, DCGraph.edges_insertMinimalMissingEdge]
      exact Finset.ssubset_insert he₁
    have hHG₂ : H ≤ G₂ := by
      rw [DCGraph.le_iff_edges_subset, DCGraph.edges_insertMinimalMissingEdge]
      exact Finset.insert_subset he₂ hssub.subset
    have hG₂_edges : G₂.edges = insert e G₁.edges := by
      rw [← eq_of_le_of_not_lt hHG₂ (hcov.2 hG₁H), DCGraph.edges_insertMinimalMissingEdge]
    refine ⟨hcov.lt, ?_⟩
    have hsym : symmDiff G₁.edges G₂.edges = {e} := by
      ext x; rw [hG₂_edges, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
      · rcases h with ⟨hx₁, hx₂⟩ | ⟨rfl | hx₁, hx₁'⟩
        · exact absurd (Or.inr hx₁) hx₂
        · rfl
        · exact absurd hx₁ hx₁'
      · subst hx
        exact Or.inr ⟨Or.inl rfl, he₁⟩
    rw [hsym, Finset.card_singleton]
  · rintro ⟨hlt, hcard⟩
    refine ⟨hlt, fun H h₁H hHG₂ ↦ ?_⟩
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
    rw [DCGraph.lt_iff_edges_ssubset] at h₁H hHG₂
    obtain ⟨x, hxH, hx₁⟩ := Finset.exists_of_ssubset h₁H
    obtain ⟨y, hy₂, hyH⟩ := Finset.exists_of_ssubset hHG₂
    have hx_eq : x = e := Finset.mem_singleton.mp
      (he ▸ Finset.mem_symmDiff.mpr (Or.inr ⟨hHG₂.subset hxH, hx₁⟩))
    have hy_eq : y = e := Finset.mem_singleton.mp
      (he ▸ Finset.mem_symmDiff.mpr (Or.inr ⟨hy₂, fun hy₁ ↦ hyH (h₁H.subset hy₁)⟩))
    exact hyH (hy_eq ▸ hx_eq ▸ hxH)

/-- Two downward closed graphs are adjacent in the Hasse diagram of the Stanley lattice
(`CovBy G₁ G₂ ∨ CovBy G₂ G₁`) if and only if `(symmDiff G₁.edges G₂.edges).card = 1`. -/
theorem covBy_or_covBy_iff_card_symmDiff_eq_one {N : ℕ} (G₁ G₂ : DCGraph N) :
    (CovBy G₁ G₂ ∨ CovBy G₂ G₁) ↔ (symmDiff G₁.edges G₂.edges).card = 1 := by
  rw [covBy_iff_lt_and_card_symmDiff_eq_one, covBy_iff_lt_and_card_symmDiff_eq_one]
  refine ⟨fun h ↦ ?_, fun hcard ↦ ?_⟩
  · rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · rwa [symmDiff_comm]
  · rcases (isAntichain_and_lt_or_gt_of_card_symmDiff_eq_one hcard).2 with hlt | hgt
    · exact Or.inl ⟨hlt, hcard⟩
    · exact Or.inr ⟨hgt, by rwa [symmDiff_comm]⟩

/-- Two downward closed graphs cover one another in the Stanley lattice if and only if
`symmDiff G₁.edges G₂.edges` is an antichain of cardinality `1`. -/
theorem covBy_or_covBy_iff_isAntichain_and_card_symmDiff_eq_one {N : ℕ} (G₁ G₂ : DCGraph N) :
    (CovBy G₁ G₂ ∨ CovBy G₂ G₁) ↔
      IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N)) ∧
        (symmDiff G₁.edges G₂.edges).card = 1 := by
  rw [covBy_or_covBy_iff_card_symmDiff_eq_one]
  exact ⟨fun h ↦ ⟨(isAntichain_and_lt_or_gt_of_card_symmDiff_eq_one h).1, h⟩, And.right⟩

end Papers.arxiv_2504_00301

end
