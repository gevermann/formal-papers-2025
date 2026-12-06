module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Clow, Sean Kim, Ladislav Stacho,
   "A Note on Large Degenerate Induced Subgraphs in Sparse Graphs", arXiv:2511.13693,
   https://arxiv.org/abs/2511.13693. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DegeneracyRatio

import Mathlib.Algebra.BigOperators.Field

/-!
# Large Degenerate Induced Subgraphs in Sparse Graphs (`arXiv:2511.13693`)

Formalization of Sections 1, 2, and the degeneracy/girth parts of Section 4 of Alexander Clow,
Sean Kim, and Ladislav Stacho, *"A Note on Large Degenerate Induced Subgraphs in Sparse Graphs"*
(`main.tex`), built over `PaperLib.Combinatorics.SimpleGraph`
(`Degeneracy`, `InducedDegenerate`, and `DegeneracyRatio`).

## Main declarations

All declarations live inside `namespace Papers.arxiv_2511_13693`:

- **Vertex-ordering and base-case characterizations**:
  `Papers.arxiv_2511_13693.isSubgraphDegenerate_iff_exists_laterNeighbor_card_le`,
  `Papers.arxiv_2511_13693.zero_one_degenerate_characterization`.
- **Alon–Kahn–Seymour (1987) and average-degree / edge bounds**:
  `Papers.arxiv_2511_13693.aks_degree_sum_and_caro_wei`,
  `Papers.arxiv_2511_13693.aks_tightness_disjointUnion_cliques`,
  `Papers.arxiv_2511_13693.aks_average_degree_lower_bound`,
  `Papers.arxiv_2511_13693.k_degenerate_avg_degree_le`,
  `Papers.arxiv_2511_13693.k_degenerate_avg_degree_lt_of_pos`,
  `Papers.arxiv_2511_13693.card_edgeFinset_le_sub_choose_two_of_isSubgraphDegenerate`,
  `Papers.arxiv_2511_13693.aks_k_degenerate_lower_bound`.
- **Line 94 erratum disproof and maximally `k`-degenerate witnesses**:
  `Papers.arxiv_2511_13693.erratum_line94_no_equality_of_pos`,
  `Papers.arxiv_2511_13693.erratum_line94_k2_witness`,
  `Papers.arxiv_2511_13693.erratum_line94_k4_witness`.
- **Main degeneracy theorem and Section 1 corollaries**:
  `Papers.arxiv_2511_13693.thm_main_degen`,
  `Papers.arxiv_2511_13693.thm_main_degen_isDegenerate`,
  `Papers.arxiv_2511_13693.thm_main_degen_bound`,
  `Papers.arxiv_2511_13693.alpha_d_k_two_sided_bounds`,
  `Papers.arxiv_2511_13693.alpha_one_k_two_sided_bounds`,
  `Papers.arxiv_2511_13693.inducedDegenerateNum_ge_of_min_indepNum`,
  `Papers.arxiv_2511_13693.alpha_one_three_eq_half`,
  `Papers.arxiv_2511_13693.subdivided_k4_ratio_witness`.
- **Section 4 conjectures, settled cases, and tightness**:
  `Papers.arxiv_2511_13693.conj_two_degen_iff`,
  `Papers.arxiv_2511_13693.conj_degeneracy_ratio_iff`,
  `Papers.arxiv_2511_13693.conj_girth_iff`,
  `Papers.arxiv_2511_13693.degeneracy_ratio_conjectures_settled_cases`,
  `Papers.arxiv_2511_13693.girth_three_and_disjoint_cycle_tightness`.
- **Joint intended-domain non-vacuity witnesses**:
  `Papers.arxiv_2511_13693.nonvacuity_subdivided_k4_witness`,
  `Papers.arxiv_2511_13693.nonvacuity_completeGraph_fin_four_witness`,
  `Papers.arxiv_2511_13693.nonvacuity_disjoint_sum_k4_p4_witness`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (lines 69–75) and Section 2 (lines 211–214):
  `Papers.arxiv_2511_13693.isSubgraphDegenerate_iff_exists_laterNeighbor_card_le`,
  `Papers.arxiv_2511_13693.zero_one_degenerate_characterization`.
- Section 1 (lines 78–96):
  `Papers.arxiv_2511_13693.aks_degree_sum_and_caro_wei`,
  `Papers.arxiv_2511_13693.aks_tightness_disjointUnion_cliques`,
  `Papers.arxiv_2511_13693.aks_average_degree_lower_bound`,
  `Papers.arxiv_2511_13693.k_degenerate_avg_degree_le`,
  `Papers.arxiv_2511_13693.k_degenerate_avg_degree_lt_of_pos`,
  `Papers.arxiv_2511_13693.card_edgeFinset_le_sub_choose_two_of_isSubgraphDegenerate`,
  `Papers.arxiv_2511_13693.aks_k_degenerate_lower_bound`.
- Theorem 1.1 (`main.tex:139–147`, proof `main.tex:217–284`):
  `Papers.arxiv_2511_13693.thm_main_degen`,
  `Papers.arxiv_2511_13693.thm_main_degen_isDegenerate`,
  `Papers.arxiv_2511_13693.thm_main_degen_bound`.
- Section 1 corollaries and $\alpha_d(k)$ bounds (`main.tex:150–174`):
  `Papers.arxiv_2511_13693.alpha_d_k_two_sided_bounds`,
  `Papers.arxiv_2511_13693.alpha_one_k_two_sided_bounds`,
  `Papers.arxiv_2511_13693.inducedDegenerateNum_ge_of_min_indepNum`,
  `Papers.arxiv_2511_13693.alpha_one_three_eq_half`,
  `Papers.arxiv_2511_13693.subdivided_k4_ratio_witness`.
- Section 4 (Conjectures 4.1, 4.2, and 4.5; `main.tex:394–455`):
  `Papers.arxiv_2511_13693.conj_two_degen_iff`,
  `Papers.arxiv_2511_13693.conj_degeneracy_ratio_iff`,
  `Papers.arxiv_2511_13693.conj_girth_iff`,
  `Papers.arxiv_2511_13693.degeneracy_ratio_conjectures_settled_cases`, and
  `Papers.arxiv_2511_13693.girth_three_and_disjoint_cycle_tightness`.

## Formalization Notes

- `main.tex` line 94 asserts:
  *"Observe that every $k$-degenerate graph has average degree at most $2k$, with equality for
  any maximally $k$-degenerate graph."*
  This equality claim is false for every nonempty finite $k$-degenerate graph whenever `k > 0`:
  since the first (or last) vertex in a $k$-degeneracy ordering has at most `0` earlier neighbors,
  `|E(G)| ≤ k * (|V(G)| - 1)` (and `|E(G)| ≤ k * |V(G)| - k * (k + 1) / 2` when `k ≤ |V(G)|`),
  so the average degree satisfies `D ≤ 2k - 2k / |V(G)| < 2k`. Equality holds only at `k = 0` (for
  edgeless graphs). Formalized by `Papers.arxiv_2511_13693.erratum_line94_no_equality_of_pos`,
  with concrete maximally `1`-degenerate witness `completeGraph (Fin 2)`
  (`Papers.arxiv_2511_13693.erratum_line94_k2_witness`) and maximally `3`-degenerate witness
  `completeGraph (Fin 4)` (`Papers.arxiv_2511_13693.erratum_line94_k4_witness`).
- Line 165 prints the weaker bound `\alpha_d(G) ≥ (d - 1)n / (k + 1)` under the minimum-possible
  independence-number hypothesis `\alpha_0(G) = n / (k + 1)`, whereas the proof via the
  complementary partition actually yields `(d + 1)n / (k + 1)`; both inequalities are recorded in
  `Papers.arxiv_2511_13693.inducedDegenerateNum_ge_of_min_indepNum`.
- Line 359 omits the cardinality bars in `X ≥ (d + 1)|R|` (see `SurfaceBounds.lean`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2511_13693

open SimpleGraph

/-! ### 1. Ordering and Base-Case Characterizations -/

section Characterizations

private lemma exists_isDegeneracyOrdering_fintype_of_isSubgraphDegenerate {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hdeg : G.IsSubgraphDegenerate k) :
    ∃ ord : Fin (Fintype.card V) ≃ V, G.IsDegeneracyOrdering k ord := by
  obtain ⟨ord₀, hord₀⟩ := hdeg.isDegenerate
  let eCard : Fin (Fintype.card V) ≃ Fin (Nat.card V) :=
    (Fin.castOrderIso Fintype.card_eq_nat_card).toEquiv
  let ord : Fin (Fintype.card V) ≃ V := eCard.trans ord₀
  refine ⟨ord, fun i ↦ ?_⟩
  have hsub : eCard '' {j : Fin (Fintype.card V) | j < i ∧ G.Adj (ord j) (ord i)} ⊆
      {j₀ : Fin (Nat.card V) | j₀ < eCard i ∧ G.Adj (ord₀ j₀) (ord₀ (eCard i))} := by
    rintro _ ⟨j, ⟨hjlt, hadj⟩, rfl⟩
    exact ⟨(Fin.castOrderIso Fintype.card_eq_nat_card).lt_iff_lt.mpr hjlt, hadj⟩
  calc ({j : Fin (Fintype.card V) | j < i ∧ G.Adj (ord j) (ord i)} :
          Set (Fin (Fintype.card V))).ncard
      = (eCard '' {j : Fin (Fintype.card V) | j < i ∧ G.Adj (ord j) (ord i)}).ncard :=
        (Set.ncard_image_of_injective _ eCard.injective).symm
    _ ≤ ({j₀ : Fin (Nat.card V) | j₀ < eCard i ∧ G.Adj (ord₀ j₀) (ord₀ (eCard i))} :
          Set (Fin (Nat.card V))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ k := hord₀ (eCard i)

/-- A finite simple graph `G` is `k`-subgraph-degenerate if and only if its vertices admit a
linear ordering `ord : Fin (Fintype.card V) ≃ V` such that every vertex has at most `k` neighbors
appearing later in the ordering. -/
theorem isSubgraphDegenerate_iff_exists_laterNeighbor_card_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    G.IsSubgraphDegenerate k ↔
      ∃ ord : Fin (Fintype.card V) ≃ V,
        ∀ i : Fin (Fintype.card V),
          ({j : Fin (Fintype.card V) | i < j ∧ G.Adj (ord i) (ord j)} :
            Set (Fin (Fintype.card V))).ncard ≤ k := by
  constructor
  · intro hdeg
    obtain ⟨ord₀, hord₀⟩ := exists_isDegeneracyOrdering_fintype_of_isSubgraphDegenerate hdeg
    let ord : Fin (Fintype.card V) ≃ V := Fin.revOrderIso.toEquiv.trans ord₀
    refine ⟨ord, fun i ↦ ?_⟩
    have himg : Fin.rev '' {j : Fin (Fintype.card V) | i < j ∧ G.Adj (ord i) (ord j)} ⊆
        {j₀ : Fin (Fintype.card V) | j₀ < Fin.rev i ∧
          G.Adj (ord₀ j₀) (ord₀ (Fin.rev i))} := by
      rintro _ ⟨j, ⟨hij, hadj⟩, rfl⟩
      exact ⟨Fin.rev_lt_rev.mpr hij, hadj.symm⟩
    calc ({j : Fin (Fintype.card V) | i < j ∧ G.Adj (ord i) (ord j)} :
            Set (Fin (Fintype.card V))).ncard
        = (Fin.rev '' {j : Fin (Fintype.card V) | i < j ∧ G.Adj (ord i) (ord j)}).ncard :=
          (Set.ncard_image_of_injective _ Fin.rev_injective).symm
      _ ≤ ({j₀ : Fin (Fintype.card V) | j₀ < Fin.rev i ∧
            G.Adj (ord₀ j₀) (ord₀ (Fin.rev i))} : Set (Fin (Fintype.card V))).ncard :=
          Set.ncard_le_ncard himg (Set.toFinite _)
      _ ≤ k := isDegeneracyOrdering_iff.mp hord₀ (Fin.rev i)
  · rintro ⟨ord, hord⟩
    let ord₀ : Fin (Fintype.card V) ≃ V := Fin.revOrderIso.toEquiv.trans ord
    have hdeg₀ : G.IsDegeneracyOrdering k ord₀ := by
      rw [isDegeneracyOrdering_iff]
      intro i
      have himg : Fin.rev '' {j : Fin (Fintype.card V) | j < i ∧ G.Adj (ord₀ j) (ord₀ i)} ⊆
          {j₀ : Fin (Fintype.card V) | Fin.rev i < j₀ ∧
            G.Adj (ord (Fin.rev i)) (ord j₀)} := by
        rintro _ ⟨j, ⟨hji, hadj⟩, rfl⟩
        exact ⟨Fin.rev_lt_rev.mpr hji, hadj.symm⟩
      calc ({j : Fin (Fintype.card V) | j < i ∧ G.Adj (ord₀ j) (ord₀ i)} :
              Set (Fin (Fintype.card V))).ncard
          = (Fin.rev '' {j : Fin (Fintype.card V) |
              j < i ∧ G.Adj (ord₀ j) (ord₀ i)}).ncard :=
            (Set.ncard_image_of_injective _ Fin.rev_injective).symm
        _ ≤ ({j₀ : Fin (Fintype.card V) | Fin.rev i < j₀ ∧
              G.Adj (ord (Fin.rev i)) (ord j₀)} : Set (Fin (Fintype.card V))).ncard :=
            Set.ncard_le_ncard himg (Set.toFinite _)
        _ ≤ k := hord (Fin.rev i)
    exact hdeg₀.isSubgraphDegenerate

/-- Base-case characterizations for `0`- and `1`-degenerate finite graphs: `0`-degeneracy
is equivalent to edgelessness (`G = ⊥`) and `a₀(G) = G.indepNum`, while `1`-degeneracy is
equivalent to acyclicity (`G.IsAcyclic`) and `a₁(G) + G.feedbackVertexNum = |V(G)|`. -/
theorem zero_one_degenerate_characterization {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (G.IsSubgraphDegenerate 0 ↔ G = ⊥) ∧
    G.inducedDegenerateNum 0 = G.indepNum ∧
    (G.IsSubgraphDegenerate 1 ↔ G.IsAcyclic) ∧
    (G.inducedDegenerateNum 1 : ℕ∞) + G.feedbackVertexNum = Fintype.card V :=
  ⟨isSubgraphDegenerate_zero_iff_eq_bot,
   inducedDegenerateNum_zero_eq_indepNum G,
   isSubgraphDegenerate_one_iff_isAcyclic,
   inducedDegenerateNum_one_add_feedbackVertexNum G⟩

end Characterizations

/-! ### 2. Alon–Kahn–Seymour (1987), Edge/Average-Degree Bounds, and Line 94 Erratum -/

section AlonKahnSeymourAndBounds

/-- **Alon–Kahn–Seymour degree-sum lower bound and Caro–Wei specialization**: for any finite
simple graph `G` and `d : ℕ`, `a_d(G) ≥ ∑ v, min 1 ((d + 1) / (deg(v) + 1))`, and at `d = 0`
this recovers the Caro–Wei independence bound `G.indepNum ≥ ∑ v, 1 / (deg(v) + 1)`. -/
theorem aks_degree_sum_and_caro_wei {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    ∑ v : V, min (1 : ℝ) (((d : ℝ) + 1) / ((G.degree v : ℝ) + 1)) ≤
      (G.inducedDegenerateNum d : ℝ) ∧
    ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1) ≤ (G.indepNum : ℝ) :=
  ⟨sum_min_one_div_degree_add_one_le_inducedDegenerateNum G d,
   sum_inv_degree_add_one_le_indepNum G⟩

/-- **Tightness of Alon–Kahn–Seymour on disjoint unions of cliques**: for any finite indexed
family of cliques `⊤ : SimpleGraph (Fin (s i))`, the Alon–Kahn–Seymour degree sum equals
`inducedDegenerateNum d` exactly. -/
theorem aks_tightness_disjointUnion_cliques {ι : Type*} [Fintype ι] (s : ι → ℕ) (d : ℕ)
    [DecidableRel
      (SimpleGraph.disjointUnion fun i : ι ↦ (⊤ : SimpleGraph (Fin (s i)))).Adj] :
    ∑ v : (Σ i : ι, Fin (s i)),
        min (1 : ℝ) (((d : ℝ) + 1) /
          (((SimpleGraph.disjointUnion fun i ↦ (⊤ : SimpleGraph (Fin (s i)))).degree v : ℝ) +
            1)) =
      ((SimpleGraph.disjointUnion fun i ↦ (⊤ : SimpleGraph (Fin (s i)))).inducedDegenerateNum d :
        ℝ) := by
  classical
  have h := sum_min_one_div_degree_add_one_disjointUnion_top s d
  have h1 :
      ∑ v : (Σ i : ι, Fin (s i)),
          min (1 : ℝ) (((d : ℝ) + 1) /
            (((SimpleGraph.disjointUnion fun i ↦
              (⊤ : SimpleGraph (Fin (s i)))).degree v : ℝ) + 1)) =
        ∑ v : (Σ i : ι, Fin (s i)),
          min (1 : ℝ) (((d : ℝ) + 1) /
            ((((SimpleGraph.disjointUnion fun i ↦
              (⊤ : SimpleGraph (Fin (s i)))).neighborSet v).ncard : ℝ) + 1)) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [ncard_neighborSet]
  have h2 :
      ∑ v : (Σ i : ι, Fin (s i)),
          min (1 : ℝ) (((d : ℝ) + 1) /
            ((((SimpleGraph.disjointUnion fun i ↦
              (⊤ : SimpleGraph (Fin (s i)))).neighborSet v).ncard : ℝ) + 1)) =
        ((SimpleGraph.disjointUnion fun i ↦
          (⊤ : SimpleGraph (Fin (s i)))).inducedDegenerateNum d : ℝ) := by
    simpa only [← ncard_neighborSet] using h
  exact h1.trans h2

/-- **Alon–Kahn–Seymour average-degree lower bound**: if `G` is a nonempty finite graph whose
average degree `D = (∑ v, deg(v)) / |V(G)|` satisfies `2 * d ≤ D`, then
`(d + 1) * |V(G)| / (D + 1) ≤ a_d(G)`. -/
theorem aks_average_degree_lower_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (havg : 2 * (d : ℝ) ≤ (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)) :
    (((d : ℝ) + 1) * (Fintype.card V : ℝ)) /
        ((∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) + 1) ≤
      (G.inducedDegenerateNum d : ℝ) :=
  card_div_sum_degree_div_card_add_one_le_inducedDegenerateNum G havg

/-- Every finite `k`-subgraph-degenerate graph has average degree at most `2 * k`. -/
theorem k_degenerate_avg_degree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hdeg : G.IsSubgraphDegenerate k) :
    (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) ≤ 2 * (k : ℝ) :=
  hdeg.sum_degree_div_card_le

/-- Every nonempty finite `k`-subgraph-degenerate graph with `0 < k` has average degree strictly
less than `2 * k`. -/
theorem k_degenerate_avg_degree_lt_of_pos {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hkpos : 0 < k)
    (hdeg : G.IsSubgraphDegenerate k) :
    (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) < 2 * (k : ℝ) :=
  hdeg.sum_degree_div_card_lt hkpos

private lemma natCard_edgeSet_eq_sum_card_earlierNeighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ord : Fin (Fintype.card V) ≃ V) :
    Nat.card G.edgeSet = ∑ i : Fin (Fintype.card V), #(G.earlierNeighborFinset ord i) := by
  rw [Nat.card_eq_fintype_card, G.card_edgeSet]
  exact G.card_edgeFinset_eq_sum_card_earlierNeighborFinset ord

/-- Sharp edge bound for finite `k`-subgraph-degenerate graphs with `k ≤ |V(G)|`:
`#G.edgeFinset ≤ k * |V(G)| - k * (k + 1) / 2`. -/
theorem card_edgeFinset_le_sub_choose_two_of_isSubgraphDegenerate {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ}
    (hdeg : G.IsSubgraphDegenerate k) (hk : k ≤ Fintype.card V) :
    #G.edgeFinset ≤ k * Fintype.card V - k * (k + 1) / 2 := by
  classical
  obtain ⟨ord, hord⟩ := exists_isDegeneracyOrdering_fintype_of_isSubgraphDegenerate hdeg
  have hsum_edges : #G.edgeFinset =
      ∑ i : Fin (Fintype.card V), #(G.earlierNeighborFinset ord i) := by
    rw [← G.card_edgeSet, ← Nat.card_eq_fintype_card]
    exact natCard_edgeSet_eq_sum_card_earlierNeighborFinset G ord
  have hterm : ∀ i : Fin (Fintype.card V), #(G.earlierNeighborFinset ord i) ≤ min i.val k :=
    fun i ↦ le_min (G.card_earlierNeighborFinset_le ord i)
      ((isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp hord) i)
  have hsum_min : (∑ i : Fin (Fintype.card V), min i.val k) =
      ∑ i ∈ Finset.range (Fintype.card V), min i k :=
    Fin.sum_univ_eq_sum_range (fun i ↦ min i k) (Fintype.card V)
  have hsplit : Finset.range (Fintype.card V) = Finset.range k ∪ Finset.Ico k (Fintype.card V) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k (Fintype.card V)) :=
    Finset.disjoint_left.mpr fun m hm1 hm2 ↦
      (Nat.not_lt_of_ge (Finset.mem_Ico.mp hm2).1) (Finset.mem_range.mp hm1)
  have htwo_sum_aux : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, i = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Nat.add_sub_cancel]
      cases r with
      | zero => simp
      | succ s => simp only [Nat.add_sub_cancel]; ring
  have htwo_sum := htwo_sum_aux k
  have hsum1 : ∑ i ∈ Finset.range k, min i k = ∑ i ∈ Finset.range k, i :=
    Finset.sum_congr rfl fun i hi ↦ min_eq_left (Finset.mem_range.mp hi).le
  have hsum2 : ∑ i ∈ Finset.Ico k (Fintype.card V), min i k = (Fintype.card V - k) * k := by
    calc ∑ i ∈ Finset.Ico k (Fintype.card V), min i k
        = ∑ _i ∈ Finset.Ico k (Fintype.card V), k :=
          Finset.sum_congr rfl fun i hi ↦ min_eq_right (Finset.mem_Ico.mp hi).1
      _ = (Fintype.card V - k) * k := by simp [Nat.card_Ico]
  have heven2 : k * (k + 1) % 2 = 0 := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show (m + m) * (m + m + 1) = 2 * (m * (m + m + 1)) by ring]; omega
    · rw [show (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) by ring]; omega
  have hcalc_nat : ∑ i ∈ Finset.range k, i + (Fintype.card V - k) * k =
      k * Fintype.card V - k * (k + 1) / 2 := by
    have hmul_sub : (Fintype.card V - k) * k = k * Fintype.card V - k * k := by
      rw [Nat.sub_mul, mul_comm]
    have hkk_le : k * k ≤ k * Fintype.card V := Nat.mul_le_mul_left k hk
    have h2sum : k * (k - 1) + k * (k + 1) = 2 * (k * k) := by
      cases k with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    omega
  calc #G.edgeFinset
      = ∑ i : Fin (Fintype.card V), #(G.earlierNeighborFinset ord i) := hsum_edges
    _ ≤ ∑ i : Fin (Fintype.card V), min i.val k := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ∑ i ∈ Finset.range (Fintype.card V), min i k := hsum_min
    _ = ∑ i ∈ Finset.range k, min i k + ∑ i ∈ Finset.Ico k (Fintype.card V), min i k := by
        rw [hsplit, Finset.sum_union hdisj]
    _ = ∑ i ∈ Finset.range k, i + (Fintype.card V - k) * k := by rw [hsum1, hsum2]
    _ = k * Fintype.card V - k * (k + 1) / 2 := hcalc_nat

/-- **Disproof of line-94 equality claim**: no nonempty finite `k`-subgraph-degenerate graph with
`k > 0` can have average degree equal to `2 * k`. -/
theorem erratum_line94_no_equality_of_pos {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hkpos : 0 < k)
    (hdeg : G.IsSubgraphDegenerate k) :
    (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) ≠ 2 * (k : ℝ) :=
  (k_degenerate_avg_degree_lt_of_pos G hkpos hdeg).ne

/-- **Concrete maximally `1`-degenerate counterexample to line-94 equality**:
`completeGraph (Fin 2)` (`K₂`) is maximally `1`-degenerate with
`#K₂.edgeFinset = 1 * 2 - 1 * 2 / 2 = 1`, yet has average degree `1 ≠ 2 * 1`. -/
theorem erratum_line94_k2_witness :
    let K2 := completeGraph (Fin 2)
    K2.IsSubgraphDegenerate 1 ∧
    K2.degeneracy = 1 ∧
    (∀ H : SimpleGraph (Fin 2), K2 ≤ H → H.IsSubgraphDegenerate 1 → H = K2) ∧
    #K2.edgeFinset = 1 * Fintype.card (Fin 2) - 1 * (1 + 1) / 2 ∧
    (∑ v : Fin 2, (K2.degree v : ℝ)) / (Fintype.card (Fin 2) : ℝ) = 1 ∧
    (∑ v : Fin 2, (K2.degree v : ℝ)) / (Fintype.card (Fin 2) : ℝ) ≠ 2 * ((1 : ℕ) : ℝ) := by
  intro K2
  have hdeg_eq : K2.degeneracy = 1 := by
    have htop := degeneracy_top_of_finite (V := Fin 2)
    simpa [K2, completeGraph] using htop
  have hdeg1 : K2.IsSubgraphDegenerate 1 :=
    hdeg_eq ▸ K2.isSubgraphDegenerate_degeneracy_of_finite
  have hmax : ∀ H : SimpleGraph (Fin 2), K2 ≤ H → H.IsSubgraphDegenerate 1 → H = K2 :=
    fun H hle _ ↦ le_antisymm le_top hle
  have hedge : #K2.edgeFinset = 1 * Fintype.card (Fin 2) - 1 * (1 + 1) / 2 := by
    decide
  have hsum : (∑ v : Fin 2, (K2.degree v : ℝ)) = 2 := by
    have hnat : ∑ v : Fin 2, K2.degree v = 2 := by decide
    exact_mod_cast hnat
  have havg : (∑ v : Fin 2, (K2.degree v : ℝ)) / (Fintype.card (Fin 2) : ℝ) = 1 := by
    rw [hsum, Fintype.card_fin]
    norm_num
  refine ⟨hdeg1, hdeg_eq, hmax, hedge, havg, erratum_line94_no_equality_of_pos K2 (by omega) hdeg1⟩

/-- **Concrete maximally `3`-degenerate counterexample to line-94 equality**:
`completeGraph (Fin 4)` (`K₄`) is maximally `3`-degenerate with
`#K₄.edgeFinset = 3 * 4 - 3 * 4 / 2 = 6`, yet has average degree `3 ≠ 2 * 3`. -/
theorem erratum_line94_k4_witness :
    let K4 := completeGraph (Fin 4)
    K4.IsSubgraphDegenerate 3 ∧
    K4.degeneracy = 3 ∧
    (∀ H : SimpleGraph (Fin 4), K4 ≤ H → H.IsSubgraphDegenerate 3 → H = K4) ∧
    #K4.edgeFinset = 3 * Fintype.card (Fin 4) - 3 * (3 + 1) / 2 ∧
    (∑ v : Fin 4, (K4.degree v : ℝ)) / (Fintype.card (Fin 4) : ℝ) = 3 ∧
    (∑ v : Fin 4, (K4.degree v : ℝ)) / (Fintype.card (Fin 4) : ℝ) ≠ 2 * ((3 : ℕ) : ℝ) := by
  intro K4
  have hdeg_eq : K4.degeneracy = 3 := degeneracy_witness_completeGraph_fin_four.1
  have hdeg3 : K4.IsSubgraphDegenerate 3 :=
    hdeg_eq ▸ K4.isSubgraphDegenerate_degeneracy_of_finite
  have hmax : ∀ H : SimpleGraph (Fin 4), K4 ≤ H → H.IsSubgraphDegenerate 3 → H = K4 :=
    fun H hle _ ↦ le_antisymm le_top hle
  have hedge : #K4.edgeFinset = 3 * Fintype.card (Fin 4) - 3 * (3 + 1) / 2 := by
    decide
  have hsum : (∑ v : Fin 4, (K4.degree v : ℝ)) = 12 := by
    have hnat : ∑ v : Fin 4, K4.degree v = 12 := by decide
    exact_mod_cast hnat
  have havg : (∑ v : Fin 4, (K4.degree v : ℝ)) / (Fintype.card (Fin 4) : ℝ) = 3 := by
    rw [hsum, Fintype.card_fin]
    norm_num
  refine ⟨hdeg3, hdeg_eq, hmax, hedge, havg, erratum_line94_no_equality_of_pos K4 (by omega) hdeg3⟩

/-- **Alon–Kahn–Seymour `k`-degenerate lower bound**: for `d < k`, every finite
`k`-subgraph-degenerate graph satisfies `((d + 1) * |V(G)|) / (2 * k + 1) ≤ a_d(G)`. -/
theorem aks_k_degenerate_lower_bound {V : Type*} [Fintype V] (G : SimpleGraph V) {d k : ℕ}
    (hdk : d < k) (hdeg : G.IsSubgraphDegenerate k) :
    ((d : ℝ) + 1) * (Fintype.card V : ℝ) / (2 * (k : ℝ) + 1) ≤
      (G.inducedDegenerateNum d : ℝ) := by
  have hnat : (d + 1) * Fintype.card V ≤ (2 * k + 1) * G.inducedDegenerateNum d :=
    hdeg.mul_inducedDegenerateNum_ge_two_mul hdk.le
  have hreal : ((d : ℝ) + 1) * (Fintype.card V : ℝ) ≤
      (2 * (k : ℝ) + 1) * (G.inducedDegenerateNum d : ℝ) := by exact_mod_cast hnat
  rw [div_le_iff₀ (by positivity)]
  linarith

end AlonKahnSeymourAndBounds

/-! ### 3. Main Degeneracy Theorem and Section 1 Corollaries -/

section MainDegeneracyTheorem

/-- **Main degeneracy bound**: for non-negative integers `d < k`, every finite
`k`-subgraph-degenerate graph `G` satisfies
`a_d(G) ≥ max ((d + 1) * |V(G)| / (k + d + 1), |V(G)| - a_{k - d - 1}(G))`. -/
theorem thm_main_degen_bound {V : Type*} [Fintype V] (G : SimpleGraph V) {d k : ℕ}
    (hdk : d < k) (hdeg : G.IsSubgraphDegenerate k) :
    max (((d : ℝ) + 1) * (Fintype.card V : ℝ) / ((k : ℝ) + (d : ℝ) + 1))
        ((Fintype.card V : ℝ) - (G.inducedDegenerateNum (k - d - 1) : ℝ)) ≤
      (G.inducedDegenerateNum d : ℝ) := by
  refine max_le ?_ ?_
  · have hmul : ((d : ℝ) + 1) * (Fintype.card V : ℝ) ≤
        ((k : ℝ) + (d : ℝ) + 1) * (G.inducedDegenerateNum d : ℝ) := by
      exact_mod_cast mul_inducedDegenerateNum_ge_of_isSubgraphDegenerate hdeg d
    rw [div_le_iff₀ (by positivity)]
    linarith
  · have hadd : (Fintype.card V : ℝ) ≤
        (G.inducedDegenerateNum d : ℝ) + (G.inducedDegenerateNum (k - d - 1) : ℝ) := by
      exact_mod_cast card_le_inducedDegenerateNum_add_of_isSubgraphDegenerate hdk hdeg
    linarith

/-- **Main degeneracy theorem**: for non-negative integers `d < k`, every finite
`k`-subgraph-degenerate graph `G` satisfies
`a_d(G) ≥ max ((d + 1) * |V(G)| / (k + d + 1), |V(G)| - a_{k - d - 1}(G))`, and admits a
vertex partition `V(G) = X ⊔ Y` into a `d`-subgraph-degenerate induced subgraph `G[X]` and a
`(k - d - 1)`-subgraph-degenerate induced subgraph `G[Y]`. -/
theorem thm_main_degen {V : Type*} [Fintype V] (G : SimpleGraph V) {d k : ℕ}
    (hdk : d < k) (hdeg : G.IsSubgraphDegenerate k) :
    max (((d : ℝ) + 1) * (Fintype.card V : ℝ) / ((k : ℝ) + (d : ℝ) + 1))
        ((Fintype.card V : ℝ) - (G.inducedDegenerateNum (k - d - 1) : ℝ)) ≤
      (G.inducedDegenerateNum d : ℝ) ∧
    ∃ X Y : Finset V, Disjoint X Y ∧ (X : Set V) ∪ (Y : Set V) = Set.univ ∧
      (G.induce (X : Set V)).IsSubgraphDegenerate d ∧
      (G.induce (Y : Set V)).IsSubgraphDegenerate (k - d - 1) := by
  classical
  obtain ⟨X, Y, hdisj, huniv, hX, hY⟩ := exists_partition_isSubgraphDegenerate_sub hdk hdeg
  have hset : (X : Set V) ∪ (Y : Set V) = Set.univ := by
    rw [← Finset.coe_union, huniv, Finset.coe_univ]
  exact ⟨thm_main_degen_bound G hdk hdeg, X, Y, hdisj, hset, hX, hY⟩

/-- **Main degeneracy theorem (ordering formulation)**: for non-negative integers `d < k`, every
finite `k`-degenerate graph `G` satisfies
`a_d(G) ≥ max ((d + 1) * |V(G)| / (k + d + 1), |V(G)| - a_{k - d - 1}(G))`, and admits a
vertex partition `V(G) = X ⊔ Y` into a `d`-degenerate induced subgraph `G[X]` and a
`(k - d - 1)`-degenerate induced subgraph `G[Y]`. -/
theorem thm_main_degen_isDegenerate {V : Type*} [Fintype V] (G : SimpleGraph V) {d k : ℕ}
    (hdk : d < k) (hdeg : G.IsDegenerate k) :
    max (((d : ℝ) + 1) * (Fintype.card V : ℝ) / ((k : ℝ) + (d : ℝ) + 1))
        ((Fintype.card V : ℝ) - (G.inducedDegenerateNum (k - d - 1) : ℝ)) ≤
      (G.inducedDegenerateNum d : ℝ) ∧
    ∃ X Y : Finset V, Disjoint X Y ∧ (X : Set V) ∪ (Y : Set V) = Set.univ ∧
      (G.induce (X : Set V)).IsDegenerate d ∧
      (G.induce (Y : Set V)).IsDegenerate (k - d - 1) := by
  obtain ⟨hbound, X, Y, hdisj, huniv, hX, hY⟩ :=
    thm_main_degen G hdk hdeg.isSubgraphDegenerate
  exact ⟨hbound, X, Y, hdisj, huniv,
    isSubgraphDegenerate_iff_isDegenerate.mp hX,
    isSubgraphDegenerate_iff_isDegenerate.mp hY⟩

/-- Two-sided bounds on the infimal degeneracy ratio `α_d(k)` for `d < k`:
`0 < α_d(k)` and `(d + 1) / (k + d + 1) ≤ α_d(k) ≤ (d + 1) / (k + 1)`. -/
theorem alpha_d_k_two_sided_bounds {d k : ℕ} (hdk : d < k) :
    0 < degeneracyInducedRatioInf d k ∧
    ((d : ℝ) + 1) / ((k : ℝ) + (d : ℝ) + 1) ≤ degeneracyInducedRatioInf d k ∧
    degeneracyInducedRatioInf d k ≤ ((d : ℝ) + 1) / ((k : ℝ) + 1) := by
  have hlow : ((d : ℝ) + 1) / ((k : ℝ) + (d : ℝ) + 1) ≤ degeneracyInducedRatioInf d k :=
    div_le_degeneracyInducedRatioInf d k
  have hup : degeneracyInducedRatioInf d k ≤ ((d : ℝ) + 1) / ((k : ℝ) + 1) :=
    degeneracyInducedRatioInf_le_div_add_one hdk.le
  have hpos : 0 < ((d : ℝ) + 1) / ((k : ℝ) + (d : ℝ) + 1) := by positivity
  exact ⟨lt_of_lt_of_le hpos hlow, hlow, hup⟩

/-- Two-sided bounds on `α₁(k)` for all `k : ℕ`: `2 / (k + 2) ≤ α₁(k) ≤ 2 / (k + 1)`. -/
theorem alpha_one_k_two_sided_bounds (k : ℕ) :
    2 / ((k : ℝ) + 2) ≤ degeneracyInducedRatioInf 1 k ∧
    degeneracyInducedRatioInf 1 k ≤ 2 / ((k : ℝ) + 1) :=
  degeneracyInducedRatioInf_one_bounds k

/-- Sharpened bound when `G` is finite, `k`-subgraph-degenerate (`d < k`), and achieves the
minimum possible independence number `G.indepNum = |V(G)| / (k + 1)`: both the sharp lower bound
`a_d(G) ≥ (d + 1) * |V(G)| / (k + 1)` and the weaker printed bound
`a_d(G) ≥ (d - 1) * |V(G)| / (k + 1)` hold. -/
theorem inducedDegenerateNum_ge_of_min_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V)
    {d k : ℕ} (hdk : d < k) (hdeg : G.IsSubgraphDegenerate k)
    (hind : (G.indepNum : ℝ) = (Fintype.card V : ℝ) / ((k : ℝ) + 1)) :
    ((d : ℝ) + 1) * (Fintype.card V : ℝ) / ((k : ℝ) + 1) ≤ (G.inducedDegenerateNum d : ℝ) ∧
    ((d : ℝ) - 1) * (Fintype.card V : ℝ) / ((k : ℝ) + 1) ≤ (G.inducedDegenerateNum d : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hmul_real : ((k : ℝ) + 1) * (G.indepNum : ℝ) = (Fintype.card V : ℝ) := by
    rw [hind, mul_div_cancel₀ _ hkpos.ne']
  have hmul_nat : (k + 1) * G.indepNum ≤ Fintype.card V := by
    have hnat_eq : (k + 1) * G.indepNum = Fintype.card V := by exact_mod_cast hmul_real
    exact hnat_eq.le
  have hsharp_nat : (d + 1) * Fintype.card V ≤ (k + 1) * G.inducedDegenerateNum d :=
    mul_inducedDegenerateNum_ge_of_indepNum_le hdk hdeg hmul_nat
  have hsharp_real : ((d : ℝ) + 1) * (Fintype.card V : ℝ) ≤
      ((k : ℝ) + 1) * (G.inducedDegenerateNum d : ℝ) := by exact_mod_cast hsharp_nat
  have h1 : ((d : ℝ) + 1) * (Fintype.card V : ℝ) / ((k : ℝ) + 1) ≤
      (G.inducedDegenerateNum d : ℝ) := by
    rw [div_le_iff₀ hkpos]
    linarith
  have hnonneg : 0 ≤ (Fintype.card V : ℝ) / ((k : ℝ) + 1) := by positivity
  have hcmp : ((d : ℝ) - 1) * (Fintype.card V : ℝ) / ((k : ℝ) + 1) ≤
      ((d : ℝ) + 1) * (Fintype.card V : ℝ) / ((k : ℝ) + 1) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hnonneg
  exact ⟨h1, hcmp.trans h1⟩

/-- Exact value `α₁(3) = 1 / 2`, backed by `|V(G)| - a₁(G) ≤ a₁(G)` for every finite
`3`-subgraph-degenerate graph `G`. -/
theorem alpha_one_three_eq_half :
    degeneracyInducedRatioInf 1 3 = 1 / 2 ∧
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      G.IsSubgraphDegenerate 3 →
        (Fintype.card V : ℝ) - (G.inducedDegenerateNum 1 : ℝ) ≤ (G.inducedDegenerateNum 1 : ℝ) := by
  refine ⟨degeneracyInducedRatioInf_one_three, fun {V} _ G h3 ↦ ?_⟩
  have hadd := card_le_inducedDegenerateNum_add_of_isSubgraphDegenerate (d := 1) (k := 3)
    (by omega) h3
  have hcast : (Fintype.card V : ℝ) ≤
      (G.inducedDegenerateNum 1 : ℝ) + (G.inducedDegenerateNum 1 : ℝ) := by
    exact_mod_cast hadd
  linarith

/-- Witness for `α₁(2) ≤ 3 / 5 < 2 / 3`: subdividing one edge of `K₄` produces a `5`-vertex
graph of degeneracy `2` with maximum induced forest order `a₁(K₄') = 3`. -/
theorem subdivided_k4_ratio_witness :
    let K4' := (completeGraph (Fin 4)).subdivideEdge s(0, 1)
    K4'.degeneracy = 2 ∧
    K4'.inducedDegenerateNum 1 = 3 ∧
    degeneracyInducedRatioInf 1 2 ≤ 3 / 5 ∧
    degeneracyInducedRatioInf 1 2 < 2 / 3 := by
  intro K4'
  have hle := degeneracyInducedRatioInf_one_two_le_three_fifths
  exact ⟨degeneracy_subdivideEdge_completeGraph_fin_four,
    inducedDegenerateNum_one_subdivideEdge_completeGraph_fin_four,
    hle, lt_of_le_of_lt hle (by norm_num)⟩

end MainDegeneracyTheorem

/-! ### 4. Section 4 Conjectures, Settled Cases, and Tightness -/

section Section4Conjectures

/-- Conjecture 4.1 (`main.tex:399`): `α₁(2) = 3 / 5`, formalized as
`SimpleGraph.TwoDegenerateInducedForestConjecture`. -/
theorem conj_two_degen_iff :
    TwoDegenerateInducedForestConjecture ↔
      degeneracyInducedRatioInf 1 2 = 3 / 5 :=
  twoDegenerateInducedForestConjecture_iff

/-- Conjecture 4.2 (`main.tex:403`): for all `k ≥ 3` and `d < k`,
`α_d(k) = (d + 1) / (k + 1)`, formalized as
`SimpleGraph.DegeneracyInducedRatioConjecture`. -/
theorem conj_degeneracy_ratio_iff :
    DegeneracyInducedRatioConjecture ↔
      ∀ k : ℕ, 3 ≤ k → ∀ d : ℕ, d < k →
        degeneracyInducedRatioInf d k = ((d : ℝ) + 1) / ((k : ℝ) + 1) :=
  Iff.rfl

/-- Conjecture 4.5 (`main.tex:452`): for all `k ≥ 3`, every finite graph
`G` of girth at least `k` satisfies `α₁(G) ≥ |V(G)| - |E(G)| / k`, formalized as
`SimpleGraph.GirthInducedForestRatioConjecture`. -/
theorem conj_girth_iff.{u} :
    GirthInducedForestRatioConjecture.{u} ↔
      ∀ k : ℕ, 3 ≤ k → ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        (k : ℕ∞) ≤ G.egirth →
          (Fintype.card V : ℝ) - (Nat.card G.edgeSet : ℝ) / (k : ℝ) ≤
            (G.inducedDegenerateNum 1 : ℝ) :=
  Iff.rfl

/-- Settled cases of the degeneracy induced-ratio conjectures: `α₁(3) = (1 + 1) / (3 + 1) = 1 / 2`
holds unconditionally, while `α₁(2) = (1 + 1) / (2 + 1) = 2 / 3` fails unconditionally. -/
theorem degeneracy_ratio_conjectures_settled_cases :
    DegeneracyInducedRatioConjectureFor 3 1 ∧ ¬ DegeneracyInducedRatioConjectureFor 2 1 :=
  ⟨degeneracyInducedRatioConjectureFor_three_one, not_degeneracyInducedRatioConjectureFor_two_one⟩

/-- Unconditional `k = 3` base case of the girth-forest conjecture (`|V(G)| - |E(G)| / 3 ≤ a₁(G)`
for all finite graphs), together with tightness for every `k ≥ 3` and `t : ℕ` on the disjoint
union of `t` copies of `cycleGraph k`. -/
theorem girth_three_and_disjoint_cycle_tightness.{u} :
    GirthInducedForestRatioConjectureFor.{u} 3 ∧
    ∀ {k : ℕ}, 3 ≤ k → ∀ t : ℕ,
      let U := SimpleGraph.disjointUnion fun _ : Fin t ↦ cycleGraph k
      (k : ℕ∞) ≤ U.egirth ∧
      (Fintype.card (Σ _ : Fin t, Fin k) : ℝ) - (#U.edgeFinset : ℝ) / (k : ℝ) =
        (U.inducedDegenerateNum 1 : ℝ) :=
  ⟨girthInducedForestRatioConjectureFor_three,
   fun hk t ↦ card_sub_card_edgeFinset_div_eq_inducedDegenerateNum_disjointUnion_cycleGraph hk t⟩

end Section4Conjectures

/-! ### 5. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma subdivideEdge_k4_indepNum_eq_two :
    ((completeGraph (Fin 4)).subdivideEdge s(0, 1)).indepNum = 2 := by
  classical
  let K4' := (completeGraph (Fin 4)).subdivideEdge s(0, 1)
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := K4'.exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    let C1 : Finset (Fin 4 ⊕ Unit) := {Sum.inl 0, Sum.inl 2, Sum.inl 3}
    let C2 : Finset (Fin 4 ⊕ Unit) := {Sum.inl 1, Sum.inr ()}
    have hC1 : (S ∩ C1).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
      rw [Finset.mem_inter] at hx hy
      by_contra hne
      have hadj : K4'.Adj x y := by
        have hx' := hx.2; have hy' := hy.2
        simp only [C1, Finset.mem_insert, Finset.mem_singleton] at hx' hy'
        rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
          first
          | exact (hne rfl).elim
          | exact (subdivideEdge_adj_inl_inl _ _ _ _).mpr ⟨by decide, by decide⟩
      exact hS.isIndepSet hx.1 hy.1 hne hadj
    have hC2 : (S ∩ C2).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
      rw [Finset.mem_inter] at hx hy
      by_contra hne
      have hadj : K4'.Adj x y := by
        have hx' := hx.2; have hy' := hy.2
        simp only [C2, Finset.mem_insert, Finset.mem_singleton] at hx' hy'
        rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
        · exact (hne rfl).elim
        · exact (subdivideEdge_adj_inl_inr _ _ _ _).mpr (by decide)
        · exact (subdivideEdge_adj_inr_inl _ _ _ _).mpr (by decide)
        · exact (hne rfl).elim
      exact hS.isIndepSet hx.1 hy.1 hne hadj
    have hcov : S ⊆ (S ∩ C1) ∪ (S ∩ C2) := fun x hx ↦ by
      rcases x with (x | ⟨⟩)
      · fin_cases x
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, by simp [C1]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by simp [C2]⟩)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, by simp [C1]⟩)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, by simp [C1]⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by simp [C2]⟩)
    calc S.card ≤ ((S ∩ C1) ∪ (S ∩ C2)).card := Finset.card_le_card hcov
      _ ≤ (S ∩ C1).card + (S ∩ C2).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add hC1 hC2
  · let S0 : Finset (Fin 4 ⊕ Unit) := {Sum.inl 0, Sum.inl 1}
    have hS0 : K4'.IsIndepSet (S0 : Set (Fin 4 ⊕ Unit)) := by
      intro x hx y hy hne hadj
      simp only [S0, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hne rfl
      · exact ((subdivideEdge_adj_inl_inl _ _ _ _).mp hadj).2 rfl
      · exact ((subdivideEdge_adj_inl_inl _ _ _ _).mp hadj).2 Sym2.eq_swap
      · exact hne rfl
    have hcard : S0.card = 2 := by decide
    simpa [hcard] using hS0.card_le_indepNum

private def subdividedK4Fin5 : SimpleGraph (Fin 5) :=
  ((completeGraph (Fin 4)).subdivideEdge s(0, 1)).comap
    (fun i ↦ if h : i.val < 4 then Sum.inl ⟨i.val, h⟩ else Sum.inr ())

private def subdividedK4Fin5Iso :
    subdividedK4Fin5 ≃g (completeGraph (Fin 4)).subdivideEdge s(0, 1) where
  toFun := fun i ↦ if h : i.val < 4 then Sum.inl ⟨i.val, h⟩ else Sum.inr ()
  invFun := fun
    | Sum.inl j => ⟨j.val, by omega⟩
    | Sum.inr () => ⟨4, by omega⟩
  left_inv := fun i ↦ by fin_cases i <;> rfl
  right_inv := fun x ↦ by
    rcases x with j | ⟨⟩
    · fin_cases j <;> rfl
    · rfl
  map_rel_iff' := Iff.rfl

/-- Joint non-vacuity and tightness witness on `K₄'` (`completeGraph (Fin 4)` with one edge
subdivided, realized on `Fin 5`) at `k = 2, d = 1`: all hypotheses of the main degeneracy theorem
hold jointly, and the bound `max (2 * 5 / 4, 5 - a₀(K₄')) = max (5 / 2) (5 - 2) = 3 = a₁(K₄')`
is tight. -/
theorem nonvacuity_subdivided_k4_witness :
    ∃ K4' : SimpleGraph (Fin 5),
      Nonempty (K4' ≃g (completeGraph (Fin 4)).subdivideEdge s(0, 1)) ∧
      1 < 2 ∧
      K4'.IsSubgraphDegenerate 2 ∧
      Fintype.card (Fin 5) = 5 ∧
      K4'.inducedDegenerateNum (2 - 1 - 1) = 2 ∧
      K4'.inducedDegenerateNum 1 = 3 ∧
      max (((1 : ℝ) + 1) * (Fintype.card (Fin 5) : ℝ) / ((2 : ℝ) + (1 : ℝ) + 1))
          ((Fintype.card (Fin 5) : ℝ) - (K4'.inducedDegenerateNum (2 - 1 - 1) : ℝ)) =
        (K4'.inducedDegenerateNum 1 : ℝ) := by
  let K4' := subdividedK4Fin5
  let iso := subdividedK4Fin5Iso
  have hdeg : K4'.IsSubgraphDegenerate 2 :=
    iso.isSubgraphDegenerate_iff.mpr
      (degeneracy_subdivideEdge_completeGraph_fin_four ▸
        ((completeGraph (Fin 4)).subdivideEdge s(0, 1)).isSubgraphDegenerate_degeneracy_of_finite)
  have ha0 : K4'.inducedDegenerateNum (2 - 1 - 1) = 2 := by
    change K4'.inducedDegenerateNum 0 = 2
    rw [iso.inducedDegenerateNum_eq, inducedDegenerateNum_zero_eq_indepNum]
    exact subdivideEdge_k4_indepNum_eq_two
  have ha1 : K4'.inducedDegenerateNum 1 = 3 := by
    rw [iso.inducedDegenerateNum_eq]
    exact inducedDegenerateNum_one_subdivideEdge_completeGraph_fin_four
  have hcard : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  refine ⟨K4', ⟨iso⟩, by omega, hdeg, hcard, ha0, ha1, ?_⟩
  rw [hcard, ha0, ha1]
  norm_num

/-- Joint non-vacuity and tightness witness on `completeGraph (Fin 4)` (`K₄`) at `k = 3, d = 1`:
all hypotheses of both the main degeneracy theorem and the minimum-independence-number corollary
hold simultaneously (`indepNum = 4 / 4 = 1`), and `(1 + 1) * 4 / (3 + 1) = 2 = a₁(K₄)`. -/
theorem nonvacuity_completeGraph_fin_four_witness :
    let K4 := completeGraph (Fin 4)
    1 < 3 ∧
    K4.IsSubgraphDegenerate 3 ∧
    (K4.indepNum : ℝ) = (Fintype.card (Fin 4) : ℝ) / ((3 : ℝ) + 1) ∧
    K4.inducedDegenerateNum 1 = 2 ∧
    ((1 : ℝ) + 1) * (Fintype.card (Fin 4) : ℝ) / ((3 : ℝ) + 1) =
      (K4.inducedDegenerateNum 1 : ℝ) := by
  intro K4
  have hdeg : K4.IsSubgraphDegenerate 3 :=
    degeneracy_witness_completeGraph_fin_four.1 ▸ K4.isSubgraphDegenerate_degeneracy_of_finite
  have hind0 : K4.indepNum = 1 := by
    rw [← inducedDegenerateNum_zero_eq_indepNum]
    exact inducedDegenerateNum_witness_completeGraph_fin_four.1
  have hind : (K4.indepNum : ℝ) = (Fintype.card (Fin 4) : ℝ) / ((3 : ℝ) + 1) := by
    rw [hind0, Fintype.card_fin]
    norm_num
  have ha1 : K4.inducedDegenerateNum 1 = 2 :=
    inducedDegenerateNum_witness_completeGraph_fin_four.2.1
  refine ⟨by omega, hdeg, hind, ha1, ?_⟩
  rw [ha1, Fintype.card_fin]
  norm_num

/-- Joint non-vacuity witness on the disconnected mixed-degeneracy graph `K₄ ⊕g P₄` at
`k = 3, d = 1`: all hypotheses of the main degeneracy theorem hold simultaneously,
`degeneracy = 3`, `a₁(K₄ ⊕g P₄) = 6`, and a witnessing partition `(X, Y)` exists. -/
theorem nonvacuity_disjoint_sum_k4_p4_witness :
    let G := (completeGraph (Fin 4)) ⊕g (pathGraph 4)
    1 < 3 ∧
    G.IsSubgraphDegenerate 3 ∧
    G.degeneracy = 3 ∧
    G.inducedDegenerateNum 1 = 6 ∧
    max (((1 : ℝ) + 1) * (Fintype.card (Fin 4 ⊕ Fin 4) : ℝ) / ((3 : ℝ) + (1 : ℝ) + 1))
        ((Fintype.card (Fin 4 ⊕ Fin 4) : ℝ) - (G.inducedDegenerateNum (3 - 1 - 1) : ℝ)) ≤
      (G.inducedDegenerateNum 1 : ℝ) ∧
    ∃ X Y : Finset (Fin 4 ⊕ Fin 4), Disjoint X Y ∧ X ∪ Y = Finset.univ ∧
      (G.induce (X : Set (Fin 4 ⊕ Fin 4))).IsSubgraphDegenerate 1 ∧
      (G.induce (Y : Set (Fin 4 ⊕ Fin 4))).IsSubgraphDegenerate (3 - 1 - 1) := by
  intro G
  have hK4 : (completeGraph (Fin 4)).IsSubgraphDegenerate 3 :=
    degeneracy_witness_completeGraph_fin_four.1 ▸
      (completeGraph (Fin 4)).isSubgraphDegenerate_degeneracy_of_finite
  have hP4 : (pathGraph 4).IsSubgraphDegenerate 3 :=
    degeneracy_witness_pathGraph_four.2.2.1.isSubgraphDegenerate.mono (by omega)
  have hG : G.IsSubgraphDegenerate 3 := hK4.sum hP4
  have hG_eq : G.degeneracy = 3 := by
    refine le_antisymm hG.degeneracy_le ?_
    let emb : completeGraph (Fin 4) ↪g G :=
      { toFun := Sum.inl
        inj' := Sum.inl_injective
        map_rel_iff' := by intro _ _; rfl }
    have hle := degeneracy_le_of_embedding emb
    rwa [degeneracy_witness_completeGraph_fin_four.1] at hle
  obtain ⟨hbound, X, Y, hdisj, huniv, hX, hY⟩ := thm_main_degen G (d := 1) (k := 3) (by omega) hG
  have huniv_fin : X ∪ Y = Finset.univ := Finset.coe_inj.mp (by
    simpa [Finset.coe_union] using huniv)
  exact ⟨by omega, hG, hG_eq, inducedDegenerateNum_sum_witness_fin_four,
    by simpa using hbound, X, Y, hdisj, huniv_fin, hX, hY⟩

end NonVacuityWitnesses

end Papers.arxiv_2511_13693
