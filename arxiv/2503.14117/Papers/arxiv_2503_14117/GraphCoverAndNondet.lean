module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno P. Cavalar, Igor C. Oliveira,
   "Boolean Circuit Complexity and Two-Dimensional Cover Problems", arXiv:2503.14117,
   https://arxiv.org/abs/2503.14117, DOI: https://doi.org/10.1145/3718746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14117.Transference
public import Papers.arxiv_2503_14117.FusionCharacterization
public import CslibFrontier.Computability.Circuit.Fusion.Graph.Random
public import CslibFrontier.Computability.Circuit.Fusion.Graph.Inequality
public import CslibFrontier.Computability.Circuit.Fusion.Converse
public import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Graph Cover Complexity, Random Graphs, Inequality Lower Bound, and Nondeterministic Fusion

This module formalizes Section 1 (Lemma 1, Theorem 2) and Sections 4.1–4.3 (Propositions 36, 38,
40, 47; Theorems 37, 45; Claim 41; Lemmas 39, 42, 43, 48; Definitions 44, 46; Corollary 49) of
Bruno P. Cavalar and Igor C. Oliveira, *"Boolean Circuit Complexity and Two-Dimensional Cover
Problems"* (`arXiv:2503.14117`), bridged 1:1 to `Cslib.Circuits.Fusion.Graph` and
`Cslib.Circuits.Fusion.conondeterministicAndComplexity_bounds`.

## Main definitions

* `Papers.arxiv_2503_14117.neqGraph`, `neqBoolFn`, `eqBoolFn`: the `2^n × 2^n` inequality graph
  `G_NEQ` and Boolean functions `NEQ_{2n}` and `EQ_{2n}`.
* `Papers.arxiv_2503_14117.canonicalSemiFilter`, `canonicalSemiFilters`, `canonicalCoverComp`:
  canonical semi-filters `F_e` and canonical cover complexity `ρ_can(G, G_{N,N})`.
* `Papers.arxiv_2503_14117.IsSemiUltraFilter`, `ultraCoverComp`: semi-ultra-filters
  (Definition 44) and conondeterministic cover complexity `ρ_ultra(A, B)` (Definition 46).
* `Papers.arxiv_2503_14117.conondetSizeAnd`, `nondetSizeOr`: conondeterministic AND-gate
  and nondeterministic OR-gate De Morgan circuit complexities (`main.tex:1296`).

## Main results

* Section 4.1 & Section 1: `random_graph_interComp_high_prob` & `random_graph_interComp_aas`
  (Proposition 36), `random_graph_coverComp_high_prob` & `random_graph_coverComp_aas`
  (Theorem 37 / Theorem 2), `coverComp_bipartite_le_boolSizeAnd` (Proposition 38),
  `coverComp_bipartite_le_bool_coverComp` (Lemma 39), `transference_intro_lemma` (Lemma 1).
* Section 4.2: `neqGraph_canonical_covered_iff` (Claim 41), `neqGraph_canonical_covered_sdiff`
  (Lemma 42), `neqGraph_canonical_covered_compl` (Lemma 43), `neqGraph_cover_complexity`
  (Proposition 40).
* Section 4.3: `karchmer_conondet_characterization` (Theorem 45 with `c = 3`),
  `canonicalCoverComp_le_ultraCoverComp_neqGraph` (Proposition 47),
  `ultraCoverComp_bipartite_le_bool_ultraCoverComp` (Lemma 48), and `neq_tight_relations`
  (Corollary 49 + cyclic AND complexity `= n`).
-/

public section

namespace Papers.arxiv_2503_14117

open Cslib Cslib.Probability Cslib.Circuits Cslib.Circuits.Fusion Cslib.Circuits.Boolean

/-! ## 1. Section 4.1 & Section 1: Random Graphs and Cover Transference -/

/-- Exact equality between `coverComp G (bipartiteStarGens N N)` and
`Cslib.Circuits.Fusion.pairCoverComplexity (G : Set (Fin N × Fin N)) Graph.sources`. -/
theorem coverComp_bipartiteStarGens_eq_cslib {N : ℕ} (G : Finset (Fin N × Fin N)) :
    coverComp G (bipartiteStarGens N N) =
      pairCoverComplexity (G : Set (Fin N × Fin N)) (Graph.sources (V := Fin N)) := by
  refine coverComp_eq_cslib_pairCoverComplexity G (bipartiteStarGens N N)
    (Graph.sources (V := Fin N)) ?_ ?_
  · intro S hS
    rcases mem_bipartiteStarGens_iff.mp hS with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · refine ⟨Fin.castAdd (Fintype.card (Fin N)) (Fintype.equivFin (Fin N) u), ?_⟩
      rw [Graph.row_source]
      ext ⟨a, b⟩; simp [mem_rowStar]
    · refine ⟨Fin.natAdd (Fintype.card (Fin N)) (Fintype.equivFin (Fin N) v), ?_⟩
      rw [Graph.column_source]
      ext ⟨a, b⟩; simp [mem_colStar]
  · intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · let u := (Fintype.equivFin (Fin N)).symm j
      refine ⟨rowStar N N u, rowStar_mem_bipartiteStarGens N N u, ?_⟩
      have hju : Fintype.equivFin (Fin N) u = j := (Fintype.equivFin (Fin N)).apply_symm_apply j
      rw [← hju, Graph.row_source]
      ext ⟨a, b⟩; simp [mem_rowStar]
    · let v := (Fintype.equivFin (Fin N)).symm j
      refine ⟨colStar N N v, colStar_mem_bipartiteStarGens N N v, ?_⟩
      have hjv : Fintype.equivFin (Fin N) v = j := (Fintype.equivFin (Fin N)).apply_symm_apply j
      rw [← hjv, Graph.column_source]
      ext ⟨a, b⟩; simp [mem_colStar]

/-- Bijective transport of uniform PMF probabilities from `Set (Fin N × Fin N)` to
`Finset (Fin N × Fin N)`. -/
private theorem uniform_finset_toOuterMeasure_eq_set {N : ℕ}
    (P : Finset (Fin N × Fin N) → Prop) :
    ((PMF.uniformOfFintype (Finset (Fin N × Fin N))).toOuterMeasure {G | P G}).toReal =
      ((PMF.uniformOfFintype (Set (Fin N × Fin N))).toOuterMeasure
        {S | ∃ G : Finset (Fin N × Fin N), (G : Set (Fin N × Fin N)) = S ∧ P G}).toReal := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcard_univ :
      (Fintype.card (Finset (Fin N × Fin N)) : ℝ) = Fintype.card (Set (Fin N × Fin N)) := by
    simp [Fintype.card_finset, Fintype.card_set]
  rw [hcard_univ]
  congr 1
  norm_cast
  refine Finset.card_bij (fun G _ ↦ (G : Set (Fin N × Fin N))) ?_ ?_ ?_
  · intro G hG
    have hPG : P G := (Finset.mem_filter.mp hG).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, G, rfl, hPG⟩
  · intro G₁ _ G₂ _ heq
    exact Finset.coe_injective heq
  · intro S hS
    rcases (Finset.mem_filter.mp hS).2 with ⟨G, rfl, hPG⟩
    exact ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ G, hPG⟩, rfl⟩

/-- **Theorem 37 & Theorem 2 (Quantitative form, `t:cover_complex_random_graph`,
`thm:intro_random_graph`)**: for every `N ≥ 16`, a uniformly random bipartite graph
`G ⊆ Fin N × Fin N` satisfies `⌊N / 16⌋ < ρ(G, G_{N,N}) ≤ N` with probability at least
`1 - 2 ^ (-N)`. -/
theorem random_graph_coverComp_high_prob {N : ℕ} (hN : 16 ≤ N) :
    1 - (1 / 2 : ℝ) ^ N ≤
      ((PMF.uniformOfFintype (Finset (Fin N × Fin N))).toOuterMeasure
        {G | ((N / 16 : ℕ) : ℕ∞) < coverComp G (bipartiteStarGens N N) ∧
          coverComp G (bipartiteStarGens N N) ≤ N}).toReal := by
  classical
  rw [uniform_finset_toOuterMeasure_eq_set]
  have hset_eq :
      {S : Set (Fin N × Fin N) | ∃ G : Finset (Fin N × Fin N),
        (G : Set (Fin N × Fin N)) = S ∧
        ((N / 16 : ℕ) : ℕ∞) < coverComp G (bipartiteStarGens N N) ∧
        coverComp G (bipartiteStarGens N N) ≤ N} =
      {S : Set (Fin N × Fin N) |
        ((N / 16 : ℕ) : ℕ∞) < pairCoverComplexity S (Graph.sources (V := Fin N)) ∧
        pairCoverComplexity S (Graph.sources (V := Fin N)) ≤ N} := by
    ext S
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨G, rfl, h1, h2⟩
      rw [coverComp_bipartiteStarGens_eq_cslib] at h1 h2
      exact ⟨h1, h2⟩
    · intro ⟨h1, h2⟩
      refine ⟨S.toFinset, Set.coe_toFinset S, ?_⟩
      rw [coverComp_bipartiteStarGens_eq_cslib, Set.coe_toFinset]
      exact ⟨h1, h2⟩
  rw [hset_eq]
  exact Graph.random_cover_complexity hN

/-- **Theorem 37 & Theorem 2 (Asymptotically almost surely, `t:cover_complex_random_graph`,
`thm:intro_random_graph`)**: `ℙ[⌊N / 16⌋ < ρ(G, G_{N,N}) ≤ N] → 1` as `N → ∞`. -/
theorem random_graph_coverComp_aas :
    Filter.Tendsto (fun N : ℕ ↦
      ((PMF.uniformOfFintype (Finset (Fin N × Fin N))).toOuterMeasure
        {G | ((N / 16 : ℕ) : ℕ∞) < coverComp G (bipartiteStarGens N N) ∧
          coverComp G (bipartiteStarGens N N) ≤ N}).toReal)
      Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto (fun N : ℕ ↦ 1 - (1 / 2 : ℝ) ^ N) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨16, fun N hN ↦ random_graph_coverComp_high_prob hN⟩
  · exact Filter.Eventually.of_forall fun N ↦ by
      have hle : ((PMF.uniformOfFintype (Finset (Fin N × Fin N))).toOuterMeasure
          {G | ((N / 16 : ℕ) : ℕ∞) < coverComp G (bipartiteStarGens N N) ∧
            coverComp G (bipartiteStarGens N N) ≤ N}) ≤ 1 := by
        calc _ ≤ (PMF.uniformOfFintype (Finset (Fin N × Fin N))).toOuterMeasure Set.univ :=
              MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)
          _ = 1 := by simp [ENNReal.mul_inv_cancel]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- **Proposition 36 (Quantitative form, `p:intersection_random_graph`)**: for every `N ≥ 16`,
a uniformly random bipartite graph `G ⊆ Fin N × Fin N` satisfies
`⌊N / 16⌋ < D_∩(G | G_{N,N}) ≤ N` with probability at least `1 - 2 ^ (-N)`. -/
theorem random_graph_interComp_high_prob {N : ℕ} (hN : 16 ≤ N) :
    1 - (1 / 2 : ℝ) ^ N ≤
      ((PMF.uniformOfFintype (Finset (Fin N × Fin N))).toOuterMeasure
        {G | ((N / 16 : ℕ) : ℕ∞) < interComp G (bipartiteStarGens N N) ∧
          interComp G (bipartiteStarGens N N) ≤ N}).toReal := by
  have hsub : {G : Finset (Fin N × Fin N) |
        ((N / 16 : ℕ) : ℕ∞) < coverComp G (bipartiteStarGens N N) ∧
        coverComp G (bipartiteStarGens N N) ≤ N} ⊆
      {G : Finset (Fin N × Fin N) |
        ((N / 16 : ℕ) : ℕ∞) < interComp G (bipartiteStarGens N N) ∧
        interComp G (bipartiteStarGens N N) ≤ N} := by
    intro G ⟨h1, _⟩
    refine ⟨lt_of_lt_of_le h1 (coverComp_le_interComp G (bipartiteStarGens N N)), ?_⟩
    by_cases hG : G.Nonempty
    · exact interComp_bipartiteStarGens_le_left hG
    · rw [Finset.not_nonempty_iff_eq_empty.mp hG]
      have h0 : GeneratesFrom (bipartiteStarGens N N) ∅
          [⟨.inter, rowStar N N ⟨0, by omega⟩, rowStar N N ⟨1, by omega⟩⟩] := by
        rw [generatesFrom_iff]
        refine ⟨List.cons_ne_nil _ _, (validSteps_singleton _ _).mpr
          ⟨rowStar_mem_bipartiteStarGens N N _, rowStar_mem_bipartiteStarGens N N _⟩, ?_⟩
        ext ⟨u, v⟩
        simp only [List.getLast_singleton, GenStep.eval_inter, Finset.mem_inter, mem_rowStar,
          Finset.notMem_empty, iff_false, not_and]
        intro h0 h1'
        have : (⟨0, by omega⟩ : Fin N) = ⟨1, by omega⟩ := h0.symm.trans h1'
        simp [Fin.ext_iff] at this
      have hle1 : interComp (∅ : Finset (Fin N × Fin N)) (bipartiteStarGens N N) ≤ 1 := by
        simpa using interComp_le h0
      exact hle1.trans (by exact_mod_cast (by omega : 1 ≤ N))
  have hle_m :
      (PMF.uniformOfFintype (Finset (Fin N × Fin N))).toOuterMeasure
        {G | ((N / 16 : ℕ) : ℕ∞) < coverComp G (bipartiteStarGens N N) ∧
          coverComp G (bipartiteStarGens N N) ≤ N} ≤
      (PMF.uniformOfFintype (Finset (Fin N × Fin N))).toOuterMeasure
        {G | ((N / 16 : ℕ) : ℕ∞) < interComp G (bipartiteStarGens N N) ∧
          interComp G (bipartiteStarGens N N) ≤ N} :=
    MeasureTheory.OuterMeasure.mono _ hsub
  have hne_top :
      (PMF.uniformOfFintype (Finset (Fin N × Fin N))).toOuterMeasure
        {G | ((N / 16 : ℕ) : ℕ∞) < interComp G (bipartiteStarGens N N) ∧
          interComp G (bipartiteStarGens N N) ≤ N} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by
      calc _ ≤ (PMF.uniformOfFintype (Finset (Fin N × Fin N))).toOuterMeasure Set.univ :=
            MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)
        _ = 1 := by simp [ENNReal.mul_inv_cancel])
  exact (random_graph_coverComp_high_prob hN).trans (ENNReal.toReal_mono hne_top hle_m)

/-- **Proposition 36 (Asymptotically almost surely, `p:intersection_random_graph`)**:
`ℙ[⌊N / 16⌋ < D_∩(G | G_{N,N}) ≤ N] → 1` as `N → ∞`. -/
theorem random_graph_interComp_aas :
    Filter.Tendsto (fun N : ℕ ↦
      ((PMF.uniformOfFintype (Finset (Fin N × Fin N))).toOuterMeasure
        {G | ((N / 16 : ℕ) : ℕ∞) < interComp G (bipartiteStarGens N N) ∧
          interComp G (bipartiteStarGens N N) ≤ N}).toReal)
      Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto (fun N : ℕ ↦ 1 - (1 / 2 : ℝ) ^ N) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨16, fun N hN ↦ random_graph_interComp_high_prob hN⟩
  · exact Filter.Eventually.of_forall fun N ↦ by
      have hle : ((PMF.uniformOfFintype (Finset (Fin N × Fin N))).toOuterMeasure
          {G | ((N / 16 : ℕ) : ℕ∞) < interComp G (bipartiteStarGens N N) ∧
            interComp G (bipartiteStarGens N N) ≤ N}) ≤ 1 := by
        calc _ ≤ (PMF.uniformOfFintype (Finset (Fin N × Fin N))).toOuterMeasure Set.univ :=
              MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)
          _ = 1 := by simp [ENNReal.mul_inv_cancel]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- **Existence of hard bipartite graphs (Theorem 2 / Theorem 37)**: for every `N ≥ 16`,
there exists a non-trivial bipartite graph `G ⊆ Fin N × Fin N` with
`⌊N / 16⌋ < ρ(G, G_{N,N}) ≤ N` (and hence `⌊N / 16⌋ < D_∩^∘ = ρ ≤ D_∩ ≤ N`). -/
theorem exists_hard_bipartite_cover {N : ℕ} (hN : 16 ≤ N) :
    ∃ G : Finset (Fin N × Fin N),
      IsNontrivial G ∧
      ((N / 16 : ℕ) : ℕ∞) < coverComp G (bipartiteStarGens N N) ∧
      coverComp G (bipartiteStarGens N N) ≤ N := by
  classical
  have hpos : (0 : ℝ) <
      ((PMF.uniformOfFintype (Finset (Fin N × Fin N))).toOuterMeasure
        {G | ((N / 16 : ℕ) : ℕ∞) < coverComp G (bipartiteStarGens N N) ∧
          coverComp G (bipartiteStarGens N N) ≤ N}).toReal := by
    have hpow : (1 / 2 : ℝ) ^ N < 1 := by
      have : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    linarith [random_graph_coverComp_high_prob hN]
  have hne : {G : Finset (Fin N × Fin N) |
      ((N / 16 : ℕ) : ℕ∞) < coverComp G (bipartiteStarGens N N) ∧
      coverComp G (bipartiteStarGens N N) ≤ N}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp] at hpos
    simp at hpos
  obtain ⟨G, hG1, hG2⟩ := hne
  have hnt : IsNontrivial G := by
    rw [isNontrivial_iff]
    refine ⟨?_, ?_⟩
    · intro hG0
      subst hG0
      have hcov0 : IsCover (∅ : Finset (Fin N × Fin N)) (bipartiteStarGens N N) ∅ := by
        rw [isCover_iff]
        exact ⟨Finset.empty_subset _, fun _ _ _ a ha ↦ absurd ha (Finset.notMem_empty a)⟩
      have hle0 : coverComp (∅ : Finset (Fin N × Fin N)) (bipartiteStarGens N N) ≤ 0 := by
        simpa using coverComp_le hcov0
      have h0lt : ((N / 16 : ℕ) : ℕ∞) < 0 := lt_of_lt_of_le hG1 hle0
      exact not_lt_bot h0lt
    · intro hGuniv
      subst hGuniv
      have hcov0 : IsCover (Finset.univ : Finset (Fin N × Fin N)) (bipartiteStarGens N N) ∅ := by
        rw [isCover_iff]
        refine ⟨Finset.empty_subset _, fun F hSF _ _ _ _ ↦ ?_⟩
        have hneU := nonempty_of_isSemiFilter hSF
        rw [Finset.sdiff_self] at hneU
        exact Finset.not_nonempty_empty hneU
      have hle0 : coverComp (Finset.univ : Finset (Fin N × Fin N)) (bipartiteStarGens N N) ≤ 0 := by
        simpa using coverComp_le hcov0
      have h0lt : ((N / 16 : ℕ) : ℕ∞) < 0 := lt_of_lt_of_le hG1 hle0
      exact not_lt_bot h0lt
  exact ⟨G, hnt, hG1, hG2⟩

/-- **Proposition 38 (`p:graph_approach`, `main.tex:1160`)**: for every `n` and bipartite graph
`G ⊆ Fin (2 ^ n) × Fin (2 ^ n)`,
`ρ(G, G_{2^n, 2^n}) ≤ D_∩(f_G⁻¹(1) | B_{2n}) = size_∧(f_G)`. -/
theorem coverComp_bipartite_le_boolSizeAnd {n : ℕ} (G : Finset (Fin (2 ^ n) × Fin (2 ^ n))) :
    coverComp G (bipartiteStarGens (2 ^ n) (2 ^ n)) ≤ boolSizeAnd (graphBoolFn G) := by
  rw [boolSizeAnd_eq_interComp, boolTrueSet_graphBoolFn]
  exact (coverComp_le_interComp G (bipartiteStarGens (2 ^ n) (2 ^ n))).trans
    (graph_to_circuit_interComp G)

/-- **Lemma 39 (`l:fusion_magnification`, Fusion Transference Lemma, `main.tex:1174`)**:
for every `n` and bipartite graph `G ⊆ Fin (2 ^ n) × Fin (2 ^ n)`,
`ρ(G, G_{2^n, 2^n}) ≤ ρ(f_G⁻¹(1), B_{2n})`. -/
theorem coverComp_bipartite_le_bool_coverComp {n : ℕ} (G : Finset (Fin (2 ^ n) × Fin (2 ^ n))) :
    coverComp G (bipartiteStarGens (2 ^ n) (2 ^ n)) ≤
      coverComp (boolTrueSet (graphBoolFn G)) (deMorganGens (2 * n)) := by
  rw [boolTrueSet_graphBoolFn, coverComp_eq_restrictedCoverComp, coverComp_eq_restrictedCoverComp]
  refine restrictedCoverComp_le_of_bijective_union_pullback (binaryPairEquiv n) G
    (bipartiteStarGens (2 ^ n) (2 ^ n)) (deMorganGens (2 * n)) (fun _ ↦ True) (fun _ ↦ True)
    (fun _ _ _ ↦ trivial) fun L hL ↦ ?_
  obtain ⟨S, _, hSsub, hpre⟩ := preimage_deMorganGens_eq_star_union n L hL
  refine ⟨S, hSsub, ?_⟩
  rw [← hpre]
  ext p; simp

/-- **Lemma 1 (`lem:transf_intro`, `main.tex:275`)**: combined intersection and cover
transference from bipartite graphs `G ⊆ Fin (2 ^ n) × Fin (2 ^ n)` to Boolean functions
`f_G : {0, 1}^{2n} → {0, 1}`. -/
theorem transference_intro_lemma {n : ℕ} (G : Finset (Fin (2 ^ n) × Fin (2 ^ n))) :
    interComp G (bipartiteStarGens (2 ^ n) (2 ^ n)) ≤ boolSizeAnd (graphBoolFn G) ∧
    coverComp G (bipartiteStarGens (2 ^ n) (2 ^ n)) ≤
      coverComp (boolTrueSet (graphBoolFn G)) (deMorganGens (2 * n)) := by
  refine ⟨?_, coverComp_bipartite_le_bool_coverComp G⟩
  rw [boolSizeAnd_eq_interComp, boolTrueSet_graphBoolFn]
  exact graph_to_circuit_interComp G

/-! ## 2. Section 4.2: Canonical Semi-Filters and Exact Complexity of `G_NEQ` -/

/-- The `2^n × 2^n` inequality bipartite graph `G_NEQ = {(u, v) | u ≠ v}` (`main.tex:1199`). -/
def neqGraph (n : ℕ) : Finset (Fin (2 ^ n) × Fin (2 ^ n)) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2

/-- Membership characterization of `neqGraph n`. -/
@[simp]
theorem mem_neqGraph {n : ℕ} (p : Fin (2 ^ n) × Fin (2 ^ n)) :
    p ∈ neqGraph n ↔ p.1 ≠ p.2 := by
  simp [neqGraph]

/-- `neqGraph n` is non-trivial for every `1 ≤ n`. -/
theorem isNontrivial_neqGraph {n : ℕ} (hn : 1 ≤ n) : IsNontrivial (neqGraph n) := by
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  rw [isNontrivial_iff]
  refine ⟨Finset.Nonempty.ne_empty ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩, ?_⟩
  intro huniv
  have hmem : (⟨0, by omega⟩, ⟨0, by omega⟩) ∈ neqGraph n := by rw [huniv]; exact Finset.mem_univ _
  simp at hmem

/-- Boolean inequality function `NEQ_{2n} : {0, 1}^{2n} → {0, 1}` associated with `neqGraph n`. -/
noncomputable def neqBoolFn (n : ℕ) : Assignment (2 * n) → Bool :=
  graphBoolFn (neqGraph n)

/-- Boolean equality function `EQ_{2n} = ¬ NEQ_{2n}` (`main.tex:1347`). -/
noncomputable def eqBoolFn (n : ℕ) : Assignment (2 * n) → Bool :=
  fun z ↦ !(neqBoolFn n z)

/-- Explicit bit-wise formula for `neqBoolFn n`: true iff the first `n` bits differ from the
last `n` bits (`main.tex:1260`). -/
theorem neqBoolFn_eq_true_iff {n : ℕ} (z : Assignment (2 * n)) :
    neqBoolFn n z = true ↔
      ∃ i : Fin n, z (Fin.cast (by omega) (Fin.castAdd n i)) ≠
        z (Fin.cast (by omega) (Fin.natAdd n i)) := by
  rw [neqBoolFn, graphBoolFn_eq_true_iff, mem_neqGraph]
  let p := (binaryPairEquiv n).symm z
  have hz : z = binaryPairEquiv n p := ((binaryPairEquiv n).apply_symm_apply z).symm
  have hbij : p.1 ≠ p.2 ↔ (finTwoPowEquiv n p.1) ≠ (finTwoPowEquiv n p.2) :=
    (finTwoPowEquiv n).injective.ne_iff.symm
  change p.1 ≠ p.2 ↔ _
  rw [hbij, ne_eq, funext_iff, not_forall]
  refine exists_congr fun i ↦ ?_
  have h1 : z (Fin.cast (by omega) (Fin.castAdd n i)) = finTwoPowEquiv n p.1 i := by
    rw [hz]; exact binaryPairEquiv_left p i
  have h2 : z (Fin.cast (by omega) (Fin.natAdd n i)) = finTwoPowEquiv n p.2 i := by
    rw [hz]; exact binaryPairEquiv_right p i
  rw [h1, h2]

/-- Canonical semi-filter `F_e` associated with an edge `e = (u, v)` of a bipartite graph
`G ⊆ Fin N × Fin M` (`main.tex:1225`): `{W ⊆ Gᶜ | R_u ∩ Gᶜ ⊆ W ∨ C_v ∩ Gᶜ ⊆ W}`. -/
def canonicalSemiFilter {N M : ℕ} (G : Finset (Fin N × Fin M)) (e : Fin N × Fin M) :
    Finset (Finset (Fin N × Fin M)) :=
  let U := Finset.univ \ G
  U.powerset.filter fun W ↦ rowStar N M e.1 ∩ U ⊆ W ∨ colStar N M e.2 ∩ U ⊆ W

/-- Membership characterization of `canonicalSemiFilter`. -/
theorem mem_canonicalSemiFilter {N M : ℕ} (G : Finset (Fin N × Fin M))
    (e : Fin N × Fin M) (W : Finset (Fin N × Fin M)) :
    W ∈ canonicalSemiFilter G e ↔
      W ⊆ Finset.univ \ G ∧
      (rowStar N M e.1 ∩ (Finset.univ \ G) ⊆ W ∨ colStar N M e.2 ∩ (Finset.univ \ G) ⊆ W) := by
  simp [canonicalSemiFilter]

/-- Predicate of canonical semi-filters `F_can^G` (`main.tex:1239`). -/
def canonicalSemiFilters {N M : ℕ} (G : Finset (Fin N × Fin M))
    (F : Finset (Finset (Fin N × Fin M))) : Prop :=
  ∃ e ∈ G, F = canonicalSemiFilter G e ∧ IsSemiFilter (Finset.univ \ G) F

/-- Canonical cover complexity `ρ_can(G, G_{N,M})` (`main.tex:1249`). -/
noncomputable def canonicalCoverComp {N M : ℕ} (G : Finset (Fin N × Fin M)) : ℕ∞ :=
  restrictedCoverComp G (bipartiteStarGens N M) (canonicalSemiFilters G)

/-- Canonical cover complexity lower-bounds unrestricted cover complexity (`main.tex:1250`). -/
theorem canonicalCoverComp_le_coverComp {N M : ℕ} (G : Finset (Fin N × Fin M)) :
    canonicalCoverComp G ≤ coverComp G (bipartiteStarGens N M) := by
  rw [canonicalCoverComp, coverComp_eq_restrictedCoverComp]
  exact restrictedCoverComp_mono_pred G (bipartiteStarGens N M) fun _ _ ↦ trivial

/-- For `G = neqGraph n`, the complement row `R_u ∩ Gᶜ` is the singleton `{(u, u)}`. -/
theorem rowStar_inter_compl_neqGraph {n : ℕ} (u : Fin (2 ^ n)) :
    rowStar (2 ^ n) (2 ^ n) u ∩ (Finset.univ \ neqGraph n) = {(u, u)} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_inter, mem_rowStar, Finset.mem_sdiff, Finset.mem_univ, true_and,
    mem_neqGraph, not_ne_iff, Finset.mem_singleton, Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm.trans h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.trans h2.symm⟩⟩

/-- For `G = neqGraph n`, the complement column `C_v ∩ Gᶜ` is the singleton `{(v, v)}`. -/
theorem colStar_inter_compl_neqGraph {n : ℕ} (v : Fin (2 ^ n)) :
    colStar (2 ^ n) (2 ^ n) v ∩ (Finset.univ \ neqGraph n) = {(v, v)} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_inter, mem_colStar, Finset.mem_sdiff, Finset.mem_univ, true_and,
    mem_neqGraph, not_ne_iff, Finset.mem_singleton, Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.trans h1, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1.trans h2.symm⟩⟩

/-- Every edge `e = (u, v) ∈ neqGraph n` defines a valid canonical semi-filter `F_e` above `e`. -/
theorem isSemiFilter_canonical_neqGraph {n : ℕ} {e : Fin (2 ^ n) × Fin (2 ^ n)}
    (_he : e ∈ neqGraph n) :
    IsSemiFilter (Finset.univ \ neqGraph n) (canonicalSemiFilter (neqGraph n) e) ∧
    IsAbove (bipartiteStarGens (2 ^ n) (2 ^ n)) (Finset.univ \ neqGraph n) e
      (canonicalSemiFilter (neqGraph n) e) := by
  let U := Finset.univ \ neqGraph n
  have hru : rowStar (2 ^ n) (2 ^ n) e.1 ∩ U = {(e.1, e.1)} := rowStar_inter_compl_neqGraph e.1
  have hcv : colStar (2 ^ n) (2 ^ n) e.2 ∩ U = {(e.2, e.2)} := colStar_inter_compl_neqGraph e.2
  constructor
  · rw [isSemiFilter_iff]
    refine ⟨fun W hW ↦ (mem_canonicalSemiFilter _ _ _).mp hW |>.1, ?_, ?_, ?_⟩
    · refine ⟨U, (mem_canonicalSemiFilter _ _ _).mpr ⟨Finset.Subset.refl U, Or.inl ?_⟩⟩
      exact Finset.inter_subset_right
    · intro X Y hX hXY hYU
      refine (mem_canonicalSemiFilter _ _ _).mpr ⟨hYU, ?_⟩
      rcases ((mem_canonicalSemiFilter _ _ _).mp hX).2 with h1 | h2
      · exact Or.inl (h1.trans hXY)
      · exact Or.inr (h2.trans hXY)
    · intro hemp
      rcases ((mem_canonicalSemiFilter _ _ _).mp hemp).2 with h1 | h2
      · rw [hru] at h1
        exact Finset.notMem_empty (e.1, e.1) (h1 (Finset.mem_singleton_self _))
      · rw [hcv] at h2
        exact Finset.notMem_empty (e.2, e.2) (h2 (Finset.mem_singleton_self _))
  · rw [isAbove_iff]
    intro S hS heS
    rcases mem_bipartiteStarGens_iff.mp hS with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · have hu : e.1 = u := by simpa [mem_rowStar] using heS
      subst hu
      exact (mem_canonicalSemiFilter _ _ _).mpr
        ⟨Finset.inter_subset_right, Or.inl (Finset.Subset.refl _)⟩
    · have hv : e.2 = v := by simpa [mem_colStar] using heS
      subst hv
      exact (mem_canonicalSemiFilter _ _ _).mpr
        ⟨Finset.inter_subset_right, Or.inr (Finset.Subset.refl _)⟩

/-- **Claim 41 (`c:egde_elim`, `main.tex:1264`)**: for `e = (u, v) ∈ neqGraph n` and any pair
`(E, H)` of subsets of `U = (neqGraph n)ᶜ`, `F_e` is covered by `(E, H)` iff each of
`R_u ∩ U` and `C_v ∩ U` lies in precisely one of `E` and `H` and neither contains both. -/
theorem neqGraph_canonical_covered_iff {n : ℕ} {e : Fin (2 ^ n) × Fin (2 ^ n)}
    {E H : Finset (Fin (2 ^ n) × Fin (2 ^ n))}
    (hE : E ⊆ Finset.univ \ neqGraph n) (hH : H ⊆ Finset.univ \ neqGraph n) :
    ¬ PreservesPair (canonicalSemiFilter (neqGraph n) e) (E, H) ↔
      let U := Finset.univ \ neqGraph n
      let Ru := rowStar (2 ^ n) (2 ^ n) e.1 ∩ U
      let Cv := colStar (2 ^ n) (2 ^ n) e.2 ∩ U
      (Ru ⊆ E ∧ ¬ Ru ⊆ H ∧ Cv ⊆ H ∧ ¬ Cv ⊆ E) ∨
      (Cv ⊆ E ∧ ¬ Cv ⊆ H ∧ Ru ⊆ H ∧ ¬ Ru ⊆ E) := by
  dsimp only
  rw [preservesPair_iff]
  simp only [not_imp, mem_canonicalSemiFilter, hE, hH, true_and,
    Finset.inter_subset_left.trans hE, Finset.subset_inter_iff]
  tauto

/-- **Lemma 42 (`main.tex:1276`)**: every canonical semi-filter of `neqGraph n` covered by
`(E, H)` is also covered by the disjoint pair `(E \ H, H \ E)`. -/
theorem neqGraph_canonical_covered_sdiff {n : ℕ} {e : Fin (2 ^ n) × Fin (2 ^ n)}
    {E H : Finset (Fin (2 ^ n) × Fin (2 ^ n))}
    (hE : E ⊆ Finset.univ \ neqGraph n) (hH : H ⊆ Finset.univ \ neqGraph n)
    (hcov : ¬ PreservesPair (canonicalSemiFilter (neqGraph n) e) (E, H)) :
    ¬ PreservesPair (canonicalSemiFilter (neqGraph n) e) (E \ H, H \ E) := by
  have hru : rowStar (2 ^ n) (2 ^ n) e.1 ∩ (Finset.univ \ neqGraph n) = {(e.1, e.1)} :=
    rowStar_inter_compl_neqGraph e.1
  have hcv : colStar (2 ^ n) (2 ^ n) e.2 ∩ (Finset.univ \ neqGraph n) = {(e.2, e.2)} :=
    colStar_inter_compl_neqGraph e.2
  rw [neqGraph_canonical_covered_iff hE hH] at hcov
  rw [neqGraph_canonical_covered_iff (Finset.sdiff_subset.trans hE) (Finset.sdiff_subset.trans hH)]
  dsimp only at hcov ⊢
  rw [hru, hcv] at hcov ⊢
  simp only [Finset.singleton_subset_iff, Finset.mem_sdiff] at hcov ⊢
  tauto

/-- **Lemma 43 (`main.tex:1282`)**: every canonical semi-filter of `neqGraph n` covered by a
disjoint pair `(E, H)` is also covered by the complementary partition `(E, U \ E)`. -/
theorem neqGraph_canonical_covered_compl {n : ℕ} {e : Fin (2 ^ n) × Fin (2 ^ n)}
    {E H : Finset (Fin (2 ^ n) × Fin (2 ^ n))}
    (hE : E ⊆ Finset.univ \ neqGraph n) (hH : H ⊆ Finset.univ \ neqGraph n)
    (hdisj : Disjoint E H)
    (hcov : ¬ PreservesPair (canonicalSemiFilter (neqGraph n) e) (E, H)) :
    ¬ PreservesPair (canonicalSemiFilter (neqGraph n) e) (E, (Finset.univ \ neqGraph n) \ E) := by
  have hru : rowStar (2 ^ n) (2 ^ n) e.1 ∩ (Finset.univ \ neqGraph n) = {(e.1, e.1)} :=
    rowStar_inter_compl_neqGraph e.1
  have hcv : colStar (2 ^ n) (2 ^ n) e.2 ∩ (Finset.univ \ neqGraph n) = {(e.2, e.2)} :=
    colStar_inter_compl_neqGraph e.2
  have hHsub : H ⊆ (Finset.univ \ neqGraph n) \ E := fun x hx ↦
    Finset.mem_sdiff.mpr ⟨hH hx, Finset.disjoint_right.mp hdisj hx⟩
  rw [neqGraph_canonical_covered_iff hE hH] at hcov
  rw [neqGraph_canonical_covered_iff hE Finset.sdiff_subset]
  dsimp only at hcov ⊢
  rw [hru, hcv] at hcov ⊢
  simp only [Finset.singleton_subset_iff, Finset.mem_sdiff] at hcov ⊢
  rcases hcov with ⟨h1, _, h3, h4⟩ | ⟨h1, _, h3, h4⟩
  · left
    have hmem := Finset.mem_sdiff.mp (hHsub h3)
    exact ⟨h1, fun h ↦ h.2 h1, ⟨Finset.mem_sdiff.mp hmem.1, hmem.2⟩, h4⟩
  · right
    have hmem := Finset.mem_sdiff.mp (hHsub h3)
    exact ⟨h1, fun h ↦ h.2 h1, ⟨Finset.mem_sdiff.mp hmem.1, hmem.2⟩, h4⟩

/-- Upper bound `size_∧(NEQ_{2n}) ≤ n` for `1 ≤ n` via `a ⊕ b = (a ∨ b) ∧ (¬a ∨ ¬b)`
(`main.tex:1260`). -/
theorem neqBoolFn_boolSizeAnd_le {n : ℕ} (hn : 1 ≤ n) :
    boolSizeAnd (neqBoolFn n) ≤ (n : ℕ∞) := by
  rw [boolSizeAnd_eq_interComp]
  let B := deMorganGens (2 * n)
  let xorSet : Fin n → Finset (Assignment (2 * n)) := fun i ↦
    (litSet (Fin.cast (by omega) (Fin.castAdd n i)) true ∪
      litSet (Fin.cast (by omega) (Fin.natAdd n i)) true) ∩
    (litSet (Fin.cast (by omega) (Fin.castAdd n i)) false ∪
      litSet (Fin.cast (by omega) (Fin.natAdd n i)) false)
  have hxor_mem : ∀ (i : Fin n) (z : Assignment (2 * n)),
      z ∈ xorSet i ↔
        z (Fin.cast (by omega) (Fin.castAdd n i)) ≠
        z (Fin.cast (by omega) (Fin.natAdd n i)) := by
    intro i z
    simp only [xorSet, Finset.mem_inter, Finset.mem_union, mem_litSet]
    cases z (Fin.cast (by omega) (Fin.castAdd n i)) <;>
      cases z (Fin.cast (by omega) (Fin.natAdd n i)) <;> simp
  have hxor_step : ∀ i : Fin n,
      ∃ P : List (GenStep (Assignment (2 * n))),
        ValidSteps B P ∧ xorSet i ∈ endPool B P ∧ interCount P = 1 := by
    intro i
    let l1 : Fin (2 * n) := Fin.cast (by omega) (Fin.castAdd n i)
    let r1 : Fin (2 * n) := Fin.cast (by omega) (Fin.natAdd n i)
    let s1 : GenStep (Assignment (2 * n)) := ⟨.union, litSet l1 true, litSet r1 true⟩
    let s2 : GenStep (Assignment (2 * n)) := ⟨.union, litSet l1 false, litSet r1 false⟩
    let s3 : GenStep (Assignment (2 * n)) := ⟨.inter, s1.eval, s2.eval⟩
    refine ⟨[s1, s2, s3], ?_, ?_, by simp [s1, s2, s3]⟩
    · rw [validSteps_cons, validSteps_cons, validSteps_singleton]
      refine ⟨litSet_mem_deMorganGens l1 true, litSet_mem_deMorganGens r1 true,
        Finset.mem_insert_of_mem (litSet_mem_deMorganGens l1 false),
        Finset.mem_insert_of_mem (litSet_mem_deMorganGens r1 false),
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.mem_insert_self _ _⟩
    · rw [endPool_cons, endPool_cons, endPool_cons, endPool_nil]
      have h3 : s3.eval = xorSet i := by
        dsimp only [s3, s1, s2, l1, r1, xorSet]
        rw [GenStep.eval_inter, GenStep.eval_union, GenStep.eval_union]
      rw [← h3]
      exact Finset.mem_insert_self _ _
  have hall : ∀ (S : Finset (Fin n)),
      ∃ P : List (GenStep (Assignment (2 * n))),
        ValidSteps B P ∧ (∀ i ∈ S, xorSet i ∈ endPool B P) ∧ interCount P ≤ S.card := by
    intro S
    induction S using Finset.induction with
    | empty =>
      exact ⟨[], by simp, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
    | @insert i T hiT ih =>
      obtain ⟨P₁, hv₁, hm₁, hc₁⟩ := ih
      obtain ⟨P₂, hv₂, hm₂, hc₂⟩ := hxor_step i
      have hv₂' : ValidSteps (endPool B P₁) P₂ := validSteps_mono (subset_endPool B P₁) hv₂
      refine ⟨P₁ ++ P₂, (validSteps_append B P₁ P₂).mpr ⟨hv₁, hv₂'⟩, fun j hj ↦ ?_, ?_⟩
      · rw [endPool_append]
        rcases Finset.mem_insert.mp hj with rfl | hjT
        · exact endPool_mono (subset_endPool B P₁) P₂ hm₂
        · exact subset_endPool _ P₂ (hm₁ j hjT)
      · rw [interCount_append, Finset.card_insert_of_notMem hiT]
        omega
  obtain ⟨P₀, hv₀, hm₀, hc₀⟩ := hall Finset.univ
  have hneU : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨P₁, hv₁, hm₁, hc₁⟩ := mem_endPool_biUnion_zero_inter (endPool B P₀) Finset.univ xorSet
    hneU (fun i hi ↦ hm₀ i hi)
  have hbiEq : Finset.univ.biUnion xorSet = boolTrueSet (neqBoolFn n) := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hxor_mem, mem_boolTrueSet,
      neqBoolFn_eq_true_iff]
  rw [hbiEq] at hm₁
  have hv_all : ValidSteps B (P₀ ++ P₁) := (validSteps_append B P₀ P₁).mpr ⟨hv₀, hv₁⟩
  have hm_all : boolTrueSet (neqBoolFn n) ∈ endPool B (P₀ ++ P₁) := by
    rw [endPool_append]; exact hm₁
  have hle := interComp_le_of_mem_endPool hv_all hm_all
  have hcnt : interCount (P₀ ++ P₁) ≤ n := by
    rw [interCount_append, hc₁.1]; simpa using hc₀
  exact hle.trans (by exact_mod_cast hcnt)

/-- **Proposition 40 (`prop:NEQ_lb`, `main.tex:1255`)**: for every `1 ≤ n`,
`ρ_can(G_NEQ, G_{2^n, 2^n}) = ρ(G_NEQ, G_{2^n, 2^n}) = D_∩(G_NEQ | G_{2^n, 2^n}) = n`. -/
theorem neqGraph_cover_complexity {n : ℕ} (hn : 1 ≤ n) :
    canonicalCoverComp (neqGraph n) = (n : ℕ∞) ∧
    coverComp (neqGraph n) (bipartiteStarGens (2 ^ n) (2 ^ n)) = (n : ℕ∞) ∧
    interComp (neqGraph n) (bipartiteStarGens (2 ^ n) (2 ^ n)) = (n : ℕ∞) := by
  have hlow : (n : ℕ∞) ≤ canonicalCoverComp (neqGraph n) := by
    rw [canonicalCoverComp, le_restrictedCoverComp_iff]
    intro Λ hΛ
    rw [isRestrictedCover_iff] at hΛ
    classical
    let sig : Fin (2 ^ n) → (↥Λ → Bool) := fun u p ↦ decide ((u, u) ∈ p.1.1)
    have hinj : Function.Injective sig := by
      intro u v huv
      by_contra hne
      have he : (u, v) ∈ neqGraph n := (mem_neqGraph _).mpr hne
      obtain ⟨hSF, habove⟩ := isSemiFilter_canonical_neqGraph he
      have hpres : Preserves (canonicalSemiFilter (neqGraph n) (u, v)) Λ := by
        rw [preserves_iff]
        intro p hp
        have hp_sub := Finset.mem_product.mp (hΛ.1 hp)
        have hE : p.1 ⊆ Finset.univ \ neqGraph n := Finset.mem_powerset.mp hp_sub.1
        have hH : p.2 ⊆ Finset.univ \ neqGraph n := Finset.mem_powerset.mp hp_sub.2
        by_contra hcov
        rw [neqGraph_canonical_covered_iff hE hH] at hcov
        dsimp only at hcov
        rw [rowStar_inter_compl_neqGraph u, colStar_inter_compl_neqGraph v] at hcov
        simp only [Finset.singleton_subset_iff] at hcov
        have heq_p : decide ((u, u) ∈ p.1) = decide ((v, v) ∈ p.1) := congrFun huv ⟨p, hp⟩
        rcases hcov with ⟨huE, _, _, hvE⟩ | ⟨hvE, _, _, huE⟩
        · rw [decide_eq_true huE, decide_eq_false hvE] at heq_p
          exact Bool.false_ne_true heq_p.symm
        · rw [decide_eq_true hvE, decide_eq_false huE] at heq_p
          exact Bool.false_ne_true heq_p
      exact hΛ.2 (canonicalSemiFilter (neqGraph n) (u, v)) hSF ⟨(u, v), he, rfl, hSF⟩
        hpres (u, v) he habove
    have hcard : 2 ^ n ≤ 2 ^ Λ.card := by
      have h1 := Fintype.card_le_of_injective sig hinj
      simpa [Fintype.card_fun, Fintype.card_coe] using h1
    exact_mod_cast (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hcard
  have hcan_cov := canonicalCoverComp_le_coverComp (neqGraph n)
  have hcov_int := coverComp_le_interComp (neqGraph n) (bipartiteStarGens (2 ^ n) (2 ^ n))
  have hint_up : interComp (neqGraph n) (bipartiteStarGens (2 ^ n) (2 ^ n)) ≤ (n : ℕ∞) :=
    (transference_intro_lemma (neqGraph n)).1.trans (neqBoolFn_boolSizeAnd_le hn)
  exact ⟨le_antisymm (hcan_cov.trans (hcov_int.trans hint_up)) hlow,
    le_antisymm (hcov_int.trans hint_up) (hlow.trans hcan_cov),
    le_antisymm hint_up (hlow.trans (hcan_cov.trans hcov_int))⟩

/-! ## 3. Section 4.3: Semi-Ultra-Filters, Theorem 45, and Corollary 49 -/

/-- **Definition 44 (`main.tex:1300`, Semi-ultra-filter)**: a family `F` over `U` satisfies
the ultra property if for every `S ⊆ U`, either `S ∈ F` or `U \ S ∈ F`. -/
def IsSemiUltraFilter {Γ : Type*} [DecidableEq Γ]
    (U : Finset Γ) (F : Finset (Finset Γ)) : Prop :=
  ∀ S ⊆ U, S ∈ F ∨ U \ S ∈ F

/-- Unfolding characterization of `IsSemiUltraFilter`. -/
theorem isSemiUltraFilter_iff {Γ : Type*} [DecidableEq Γ]
    (U : Finset Γ) (F : Finset (Finset Γ)) :
    IsSemiUltraFilter U F ↔ ∀ S ⊆ U, S ∈ F ∨ U \ S ∈ F := by rfl

/-- **Definition 46 (`main.tex:1315`, Conondeterministic Cover Complexity `ρ_ultra(A, B)`)**:
minimum size in `ℕ∞` of a pair cover defeating all semi-ultra-filters over `Aᶜ` above
some `a ∈ A`. -/
noncomputable def ultraCoverComp {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) : ℕ∞ :=
  restrictedCoverComp A B (IsSemiUltraFilter (Finset.univ \ A))

/-- `ρ_ultra(A, B) ≤ ρ(A, B)` (`main.tex:1319`). -/
theorem ultraCoverComp_le_coverComp {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) :
    ultraCoverComp A B ≤ coverComp A B := by
  rw [ultraCoverComp, coverComp_eq_restrictedCoverComp]
  exact restrictedCoverComp_mono_pred A B fun _ _ ↦ trivial

/-- Exact bridge between `ultraCoverComp` and
`Cslib.Circuits.Fusion.pairCoverComplexity ... Semifilter.IsUltra`. -/
theorem ultraCoverComp_eq_cslib_pairCoverComplexity {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {m : ℕ}
    (A : Finset Γ) (B : Finset (Finset Γ)) (input : Fin m → Set Γ)
    (hB : ∀ G ∈ B, ∃ i : Fin m, input i = (G : Set Γ))
    (hin : ∀ i : Fin m, ∃ G ∈ B, (G : Set Γ) = input i) :
    ultraCoverComp A B =
      pairCoverComplexity (A : Set Γ) input Semifilter.IsUltra := by
  refine restrictedCoverComp_eq_cslib_pairCoverComplexity A B input hB hin
    (IsSemiUltraFilter (Finset.univ \ A)) Semifilter.IsUltra fun F ↦ ?_
  rw [isSemiUltraFilter_iff]
  constructor
  · intro hU S hSU
    have hcompl : finsetToCslibSet A ((Finset.univ \ A) \ S) = (finsetToCslibSet A S)ᶜ := by
      ext ⟨x, hx⟩
      simp [mem_finsetToCslibSet, show x ∉ A from hx]
    rcases hU (finsetToCslibSet A S) with h1 | h2
    · exact Or.inl ((mem_cslibToFinsetSemifilter A F S).mpr ⟨hSU, h1⟩)
    · rw [← hcompl] at h2
      exact Or.inr ((mem_cslibToFinsetSemifilter A F ((Finset.univ \ A) \ S)).mpr
        ⟨Finset.sdiff_subset, h2⟩)
  · intro hU s
    let S := cslibSetToFinset A s
    have hSU : S ⊆ Finset.univ \ A := cslibSetToFinset_subset A s
    have hs_eq : finsetToCslibSet A S = s := by
      ext ⟨x, hx⟩
      rw [mem_finsetToCslibSet, mem_cslibSetToFinset]
      exact ⟨fun ⟨_, hxs⟩ ↦ hxs, fun hxs ↦ ⟨hx, hxs⟩⟩
    have hsc_eq : finsetToCslibSet A ((Finset.univ \ A) \ S) = sᶜ := by
      rw [← hs_eq]
      ext ⟨x, hx⟩
      simp [mem_finsetToCslibSet, show x ∉ A from hx]
    rcases hU S hSU with h1 | h2
    · left; rw [← hs_eq]; exact ((mem_cslibToFinsetSemifilter A F S).mp h1).2
    · right; rw [← hsc_eq]; exact ((mem_cslibToFinsetSemifilter A F _).mp h2).2

/-- Conondeterministic AND-gate complexity `conondet-size_∧(f)` (`main.tex:1296`):
minimum number of AND gates in a De Morgan circuit `D(x, y)` such that
`f x = true ↔ ∀ y, D (Fin.append x y) = true`. -/
noncomputable def conondetSizeAnd {n : ℕ} (f : Assignment n → Bool) : ℕ∞ :=
  ⨅ (w : ℕ), ⨅ (D : {D : Assignment (n + w) → Bool //
      ∀ x : Assignment n, f x = true ↔ ∀ y : Assignment w, D (Fin.append x y) = true}),
    boolSizeAnd D.1

/-- Nondeterministic OR-gate complexity `nondet-size_∨(g)` (`main.tex:1296`):
minimum number of OR gates in a De Morgan circuit `C(x, y)` such that
`g x = true ↔ ∃ y, C (Fin.append x y) = true`. -/
noncomputable def nondetSizeOr {n : ℕ} (g : Assignment n → Bool) : ℕ∞ :=
  ⨅ (w : ℕ), ⨅ (C : {C : Assignment (n + w) → Bool //
      ∀ x : Assignment n, g x = true ↔ ∃ y : Assignment w, C (Fin.append x y) = true}),
    boolSizeOr C.1

/-- Deterministic upper bound `nondet-size_∨(g) ≤ size_∨(g)` (taking `w = 0`). -/
theorem nondetSizeOr_le_boolSizeOr {n : ℕ} (g : Assignment n → Bool) :
    nondetSizeOr g ≤ boolSizeOr g := by
  refine iInf_le_of_le 0 (iInf_le_of_le ⟨g, fun x ↦ ?_⟩ (le_refl _))
  have happ : ∀ y : Assignment 0, Fin.append x y = x := fun y ↦ by
    funext i; exact Fin.append_left x y i
  simp [happ]

/-- Exact De Morgan duality `conondet-size_∧(f) = nondet-size_∨(¬f)` (`main.tex:1296`). -/
theorem conondetSizeAnd_eq_nondetSizeOr_not {n : ℕ} (f : Assignment n → Bool) :
    conondetSizeAnd f = nondetSizeOr (fun x ↦ !f x) := by
  apply le_antisymm
  · refine le_iInf fun w ↦ le_iInf fun ⟨C, hC⟩ ↦ ?_
    refine iInf_le_of_le w (iInf_le_of_le ⟨fun z ↦ !C z, fun x ↦ ?_⟩ ?_)
    · have h1 : f x = true ↔ ¬ ((!f x) = true) := by cases f x <;> simp
      have hCx := hC x
      dsimp only at hCx
      rw [h1, hCx, not_exists]
      refine forall_congr' fun y ↦ ?_
      dsimp only
      cases C (Fin.append x y) <;> simp
    · rw [boolSizeAnd_eq_boolSizeOr_not]
      have heq : (fun z ↦ !(!C z)) = C := by funext z; simp
      rw [heq]
  · refine le_iInf fun w ↦ le_iInf fun ⟨D, hD⟩ ↦ ?_
    refine iInf_le_of_le w (iInf_le_of_le ⟨fun z ↦ !D z, fun x ↦ ?_⟩ ?_)
    · have h1 : ((!f x) = true) ↔ ¬ (f x = true) := by cases f x <;> simp
      dsimp only
      rw [h1, hD x, not_forall]
      refine exists_congr fun y ↦ ?_
      cases D (Fin.append x y) <;> simp
    · rw [boolSizeAnd_eq_boolSizeOr_not]

/-- Helper: `AltFormula.literals` enumerates exactly `deMorganGens m`. -/
private theorem deMorganGens_eq_altLiterals (m : ℕ) :
    (∀ G ∈ deMorganGens m, ∃ i : Fin (m + m),
      ({x : Assignment m | AltFormula.literals x i = true} : Set _) = (G : Set _)) ∧
    (∀ i : Fin (m + m), ∃ G ∈ deMorganGens m,
      (G : Set (Assignment m)) = {x : Assignment m | AltFormula.literals x i = true}) := by
  constructor
  · intro G hG
    rcases mem_deMorganGens_iff.mp hG with ⟨k, b, rfl⟩
    cases b with
    | true =>
      refine ⟨Fin.castAdd m k, ?_⟩
      ext x
      simp [AltFormula.literals, Fin.append_left, mem_litSet]
    | false =>
      refine ⟨Fin.natAdd m k, ?_⟩
      ext x
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_litSet, AltFormula.literals,
        Fin.append_right]
      cases x k <;> simp
  · intro i
    refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) i
    · refine ⟨litSet k true, litSet_mem_deMorganGens k true, ?_⟩
      ext x
      simp [AltFormula.literals, Fin.append_left, mem_litSet]
    · refine ⟨litSet k false, litSet_mem_deMorganGens k false, ?_⟩
      ext x
      simp only [Finset.mem_coe, mem_litSet, Set.mem_ofPred_eq, AltFormula.literals,
        Fin.append_right]
      cases x k <;> simp

/-- Exact bridge `conondetSizeAnd f = Cslib.Circuits.Boolean.econondeterministicAndComplexity f`
for every `n : ℕ` and every Boolean function `f : Assignment n → Bool` (including constants and
`n = 0`). -/
theorem conondetSizeAnd_eq_cslib {n : ℕ} (f : Assignment n → Bool) :
    conondetSizeAnd f = econondeterministicAndComplexity f := by
  apply le_antisymm
  · rw [le_econondeterministicAndComplexity_iff]
    intro a g hg c hc
    by_cases hf0 : ∀ x : Assignment n, f x = false
    · let D : Assignment (n + 1) → Bool := fun z ↦ z (Fin.natAdd n 0)
      have hD : ∀ x : Assignment n,
          f x = true ↔ ∀ y : Assignment 1, D (Fin.append x y) = true := by
        intro x
        rw [hf0 x]
        simp only [Bool.false_eq_true, false_iff, not_forall]
        exact ⟨fun _ ↦ false, by simp [D, Fin.append_right]⟩
      have hDtrue : boolTrueSet D = litSet (Fin.natAdd n 0) true := by
        ext z; simp [D, mem_boolTrueSet, mem_litSet]
      have h0 : boolSizeAnd D = 0 := by
        rw [boolSizeAnd_eq_interComp, hDtrue]
        have hstep : GeneratesFrom (deMorganGens (n + 1)) (litSet (Fin.natAdd n 0) true)
            [⟨.union, litSet (Fin.natAdd n 0) true, litSet (Fin.natAdd n 0) true⟩] := by
          rw [generatesFrom_iff]
          exact ⟨List.cons_ne_nil _ _, (validSteps_singleton _ _).mpr
            ⟨litSet_mem_deMorganGens _ true, litSet_mem_deMorganGens _ true⟩, by simp⟩
        exact nonpos_iff_eq_zero.mp (by simpa using interComp_le hstep)
      calc conondetSizeAnd f ≤ boolSizeAnd D := iInf_le_of_le 1 (iInf_le_of_le ⟨D, hD⟩ (le_refl _))
        _ = 0 := h0
        _ ≤ (c.program.cost Monotone.andCost : ℕ∞) := bot_le
    · by_cases hf1 : ∀ x : Assignment n, f x = true
      · let D : Assignment (n + 1) → Bool := fun _ ↦ true
        have hD : ∀ x : Assignment n,
            f x = true ↔ ∀ y : Assignment 1, D (Fin.append x y) = true :=
          fun x ↦ by simp [D, hf1 x]
        have hDtrue : boolTrueSet D = Finset.univ := by ext z; simp [D, mem_boolTrueSet]
        have h0 : boolSizeAnd D = 0 := by
          rw [boolSizeAnd_eq_interComp, hDtrue]
          have hstep : GeneratesFrom (deMorganGens (n + 1)) Finset.univ
              [⟨.union, litSet (Fin.natAdd n 0) true, litSet (Fin.natAdd n 0) false⟩] := by
            rw [generatesFrom_iff]
            refine ⟨List.cons_ne_nil _ _, (validSteps_singleton _ _).mpr
              ⟨litSet_mem_deMorganGens _ true, litSet_mem_deMorganGens _ false⟩, ?_⟩
            ext z; simp only [List.getLast_singleton, GenStep.eval_union, Finset.mem_union,
              mem_litSet, Finset.mem_univ, iff_true]
            cases z (Fin.natAdd n 0) <;> simp
          exact nonpos_iff_eq_zero.mp (by simpa using interComp_le hstep)
        calc conondetSizeAnd f ≤ boolSizeAnd D :=
              iInf_le_of_le 1 (iInf_le_of_le ⟨D, hD⟩ (le_refl _))
          _ = 0 := h0
          _ ≤ (c.program.cost Monotone.andCost : ℕ∞) := bot_le
      · push Not at hf0 hf1
        obtain ⟨x₁, hx₁⟩ := hf0
        obtain ⟨x₀, hx₀⟩ := hf1
        have hx₁t : f x₁ = true := Bool.eq_true_of_not_eq_false hx₁
        have hx₀f : f x₀ = false := Bool.eq_false_of_not_eq_true hx₀
        have hg_iff : ∀ x : Assignment n,
            f x = true ↔ ∀ y : Assignment a, g (Fin.append x y) = true := by
          intro x
          rw [← hg, forallGuess, decide_eq_true_eq]
        have hg_nt : IsNontrivial (boolTrueSet g) := by
          rw [isNontrivial_iff]
          refine ⟨Finset.Nonempty.ne_empty ⟨Fin.append x₁ (fun _ ↦ false), ?_⟩, ?_⟩
          · rw [mem_boolTrueSet]; exact (hg_iff x₁).mp hx₁t _
          · intro huniv
            have hfalse : ¬ (∀ y : Assignment a, g (Fin.append x₀ y) = true) := by
              rw [← hg_iff x₀, hx₀f]; exact Bool.false_ne_true
            apply hfalse
            intro y
            have hm : Fin.append x₀ y ∈ boolTrueSet g := by rw [huniv]; exact Finset.mem_univ _
            exact (mem_boolTrueSet g _).mp hm
        have hbr := interComp_eq_cslib_ecomplexityFrom hg_nt (deMorganGens (n + a))
          (fun i ↦ {z : Assignment (n + a) | AltFormula.literals z i = true})
          (deMorganGens_eq_altLiterals (n + a)).1 (deMorganGens_eq_altLiterals (n + a)).2
        have hcomp_set : c.ComputesFrom (Monotone.setInterpretation (Assignment (n + a)))
            (fun _ : Unit ↦ fun _ : Fin 1 ↦ (boolTrueSet g : Set (Assignment (n + a))))
            (fun _ : Unit ↦ fun i : Fin ((n + a) + (n + a)) ↦
              {z : Assignment (n + a) | AltFormula.literals z i = true}) := by
          intro _
          have hev := (Monotone.eval_setOf_iff_computesFrom c AltFormula.literals (single g)).mpr hc
          funext o
          have ho : o = 0 := Subsingleton.elim o 0
          subst ho
          rw [congrFun hev 0]
          ext z; simp [single, mem_boolTrueSet]
        calc conondetSizeAnd f ≤ boolSizeAnd g :=
              iInf_le_of_le a (iInf_le_of_le ⟨g, hg_iff⟩ (le_refl _))
          _ = interComp (boolTrueSet g) (deMorganGens (n + a)) := boolSizeAnd_eq_interComp g
          _ = ecomplexityFrom (Monotone.setInterpretation (Assignment (n + a)))
                Monotone.andCost
                (fun _ : Unit ↦ fun _ : Fin 1 ↦ (boolTrueSet g : Set (Assignment (n + a))))
                (fun _ : Unit ↦ fun i ↦ {z | AltFormula.literals z i = true}) := hbr
          _ ≤ (c.program.cost Monotone.andCost : ℕ∞) :=
              ecomplexityFrom_le_of_computesFrom c hcomp_set
  · refine le_iInf fun w ↦ le_iInf fun ⟨D, hD⟩ ↦ ?_
    have hfg : forallGuess D = f := by
      funext x
      rw [forallGuess, Bool.eq_iff_iff, decide_eq_true_eq]
      exact (hD x).symm
    refine (econondeterministicAndComplexity_le_ecomplexityFrom D hfg).trans ?_
    by_cases hDnt : IsNontrivial (boolTrueSet D)
    · have hbr := interComp_eq_cslib_ecomplexityFrom hDnt (deMorganGens (n + w))
        (fun i ↦ {z : Assignment (n + w) | AltFormula.literals z i = true})
        (deMorganGens_eq_altLiterals (n + w)).1 (deMorganGens_eq_altLiterals (n + w)).2
      rw [boolSizeAnd_eq_interComp, hbr, le_ecomplexityFrom_iff]
      intro c hc
      have hc_set : c.eval (Monotone.setInterpretation (Assignment (n + w)))
          (fun i ↦ {z | AltFormula.literals z i = true}) =
          fun o : Fin 1 ↦ {z | single D z o = true} := by
        funext o
        have ho : o = 0 := Subsingleton.elim o 0
        subst ho
        have hco := congrFun (hc ()) 0
        rw [hco]
        ext z; simp [single, mem_boolTrueSet]
      have hc_bool : c.ComputesFrom Monotone.interpretation (single D) AltFormula.literals :=
        (Monotone.eval_setOf_iff_computesFrom c AltFormula.literals (single D)).mp hc_set
      exact ecomplexityFrom_le_of_computesFrom c hc_bool
    · rw [isNontrivial_iff] at hDnt
      have hconst : (∀ z, D z = false) ∨ (∀ z, D z = true) := by
        by_cases h0 : boolTrueSet D = ∅
        · left; intro z; by_contra hz
          have hm : z ∈ boolTrueSet D := (mem_boolTrueSet D z).mpr (Bool.eq_true_of_not_eq_false hz)
          rw [h0] at hm; exact Finset.notMem_empty z hm
        · right
          have hu : boolTrueSet D = Finset.univ := by by_contra hnu; exact hDnt ⟨h0, hnu⟩
          intro z
          exact (mem_boolTrueSet D z).mp (by rw [hu]; exact Finset.mem_univ z)
      rcases hconst with hc0 | hc1
      · let c : Circuit Monotone.signature ((n + w) + (n + w)) 1 :=
          (Monotone.const false).toCircuit
        have hc : c.ComputesFrom Monotone.interpretation (single D) AltFormula.literals := by
          intro z; funext o; have ho : o = 0 := Subsingleton.elim o 0; subst ho
          simp [c, Formula.eval_toCircuit, Monotone.const, Monotone.interpretation, single, hc0 z]
        have hcost0 : c.program.cost Monotone.andCost = 0 := by
          simp [c, Formula.cost_toCircuit, Monotone.const]
        exact (ecomplexityFrom_le_of_computesFrom c hc).trans (by rw [hcost0]; exact bot_le)
      · let c : Circuit Monotone.signature ((n + w) + (n + w)) 1 :=
          (Monotone.const true).toCircuit
        have hc : c.ComputesFrom Monotone.interpretation (single D) AltFormula.literals := by
          intro z; funext o; have ho : o = 0 := Subsingleton.elim o 0; subst ho
          simp [c, Formula.eval_toCircuit, Monotone.const, Monotone.interpretation, single, hc1 z]
        have hcost0 : c.program.cost Monotone.andCost = 0 := by
          simp [c, Formula.cost_toCircuit, Monotone.const]
        exact (ecomplexityFrom_le_of_computesFrom c hc).trans (by rw [hcost0]; exact bot_le)

/-- **Theorem 45 (`main.tex:1306`, Karchmer 1993)**: there exists a universal constant `c ≥ 1`
(explicitly `c = 3`) such that for every `n : ℕ` and every Boolean function
`f : Assignment n → Bool`,
`ρ_ultra(f, B_n) ≤ conondet-size_∧(f) = nondet-size_∨(¬f) ≤ c * ρ_ultra(f, B_n)`. -/
theorem karchmer_conondet_characterization :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (n : ℕ) (f : Assignment n → Bool),
      ultraCoverComp (boolTrueSet f) (deMorganGens n) ≤ conondetSizeAnd f ∧
      conondetSizeAnd f = nondetSizeOr (fun x ↦ !f x) ∧
      nondetSizeOr (fun x ↦ !f x) ≤ (c : ℕ∞) * ultraCoverComp (boolTrueSet f) (deMorganGens n) := by
  refine ⟨3, by omega, fun n f ↦ ?_⟩
  have hset : (boolTrueSet f : Set (Assignment n)) = {x : Assignment n | f x = true} := by
    ext x; simp [mem_boolTrueSet]
  have hu : ultraCoverComp (boolTrueSet f) (deMorganGens n) =
      pairCoverComplexity {x : Assignment n | f x = true}
        (fun i ↦ {x : Assignment n | AltFormula.literals x i = true}) Semifilter.IsUltra := by
    rw [← hset]
    exact ultraCoverComp_eq_cslib_pairCoverComplexity (boolTrueSet f) (deMorganGens n)
      (fun i ↦ {x | AltFormula.literals x i = true})
      (deMorganGens_eq_altLiterals n).1 (deMorganGens_eq_altLiterals n).2
  have hb := conondeterministicAndComplexity_bounds f
  have hdual := conondetSizeAnd_eq_nondetSizeOr_not f
  rw [conondetSizeAnd_eq_cslib, hu]
  refine ⟨hb.1, ?_, ?_⟩
  · rw [← conondetSizeAnd_eq_cslib, hdual]
  · rw [← hdual, conondetSizeAnd_eq_cslib]; exact hb.2

/-- **Proposition 47 (`main.tex:1321`)**: every canonical semi-filter of `G_NEQ` is a
semi-ultra-filter, so `ρ_can(G_NEQ, G_{2^n, 2^n}) ≤ ρ_ultra(G_NEQ, G_{2^n, 2^n})`. -/
theorem canonicalCoverComp_le_ultraCoverComp_neqGraph (n : ℕ) :
    canonicalCoverComp (neqGraph n) ≤
      ultraCoverComp (neqGraph n) (bipartiteStarGens (2 ^ n) (2 ^ n)) := by
  refine restrictedCoverComp_mono_pred (neqGraph n) (bipartiteStarGens (2 ^ n) (2 ^ n)) ?_
  rintro F ⟨e, _, rfl, _⟩
  rw [isSemiUltraFilter_iff]
  intro S hSU
  have hru := rowStar_inter_compl_neqGraph (n := n) e.1
  have huU : (e.1, e.1) ∈ Finset.univ \ neqGraph n := by simp
  by_cases hmem : (e.1, e.1) ∈ S
  · left
    exact (mem_canonicalSemiFilter _ _ _).mpr
      ⟨hSU, Or.inl (by rw [hru]; exact Finset.singleton_subset_iff.mpr hmem)⟩
  · right
    exact (mem_canonicalSemiFilter _ _ _).mpr ⟨Finset.sdiff_subset,
      Or.inl (by
        rw [hru]
        exact Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨huU, hmem⟩))⟩

/-- **Lemma 48 (`l:nondet_fusion_magnification`, `main.tex:1334`)**: for every `n` and
bipartite graph `G ⊆ Fin (2 ^ n) × Fin (2 ^ n)`,
`ρ_ultra(G, G_{2^n, 2^n}) ≤ ρ_ultra(f_G⁻¹(1), B_{2n})`. -/
theorem ultraCoverComp_bipartite_le_bool_ultraCoverComp {n : ℕ}
    (G : Finset (Fin (2 ^ n) × Fin (2 ^ n))) :
    ultraCoverComp G (bipartiteStarGens (2 ^ n) (2 ^ n)) ≤
      ultraCoverComp (boolTrueSet (graphBoolFn G)) (deMorganGens (2 * n)) := by
  rw [boolTrueSet_graphBoolFn]
  refine restrictedCoverComp_le_of_bijective_union_pullback (binaryPairEquiv n) G
    (bipartiteStarGens (2 ^ n) (2 ^ n)) (deMorganGens (2 * n))
    (IsSemiUltraFilter (Finset.univ \ G))
    (IsSemiUltraFilter (Finset.univ \ G.image (binaryPairEquiv n)))
    ?_ fun L hL ↦ ?_
  · intro F _ hUF
    rw [isSemiUltraFilter_iff] at hUF ⊢
    intro T hTU
    let φ := binaryPairEquiv n
    let S : Finset (Fin (2 ^ n) × Fin (2 ^ n)) := Finset.univ.filter fun p ↦ φ p ∈ T
    have hSU : S ⊆ Finset.univ \ G := by
      intro p hp
      have hφp := hTU (Finset.mem_filter.mp hp).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, fun hpG ↦ ?_⟩
      exact (Finset.mem_sdiff.mp hφp).2 (Finset.mem_image_of_mem φ hpG)
    have himgS : S.image φ = T := by
      ext z
      simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨p, hp, hpz⟩ ↦ hpz ▸ hp,
        fun hz ↦ ⟨φ.symm z, by simpa using hz, φ.apply_symm_apply z⟩⟩
    have himgSc : ((Finset.univ \ G) \ S).image φ = (Finset.univ \ G.image φ) \ T := by
      ext z
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, S,
        Finset.mem_filter]
      constructor
      · rintro ⟨p, ⟨hpG, hpT⟩, rfl⟩
        exact ⟨fun ⟨q, hqG, hqp⟩ ↦ hpG (φ.injective hqp ▸ hqG), hpT⟩
      · rintro ⟨hzG, hzT⟩
        refine ⟨φ.symm z, ⟨fun hmem ↦ hzG ⟨φ.symm z, hmem, φ.apply_symm_apply z⟩, ?_⟩,
          φ.apply_symm_apply z⟩
        simpa using hzT
    rcases hUF S hSU with h1 | h2
    · exact Or.inl (Finset.mem_image.mpr ⟨S, h1, himgS⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨(Finset.univ \ G) \ S, h2, himgSc⟩)
  · obtain ⟨S, _, hSsub, hpre⟩ := preimage_deMorganGens_eq_star_union n L hL
    refine ⟨S, hSsub, ?_⟩
    rw [← hpre]
    ext p; simp

/-- **Corollary 49 (`c:tight_relations`, `main.tex:1349–1363`)**: for every `1 ≤ n`, all eight
measures in the chain for `G_NEQ`, `NEQ_{2n}`, and `EQ_{2n}` — as well as the cyclic AND-gate
complexity `D_∩^∘(NEQ_{2n} | B_{2n})` — are squeezed between `n` and `n` (hence all equal `n`). -/
theorem neq_tight_relations {n : ℕ} (hn : 1 ≤ n) :
    (n : ℕ∞) ≤ canonicalCoverComp (neqGraph n) ∧
    canonicalCoverComp (neqGraph n) ≤
      ultraCoverComp (neqGraph n) (bipartiteStarGens (2 ^ n) (2 ^ n)) ∧
    ultraCoverComp (neqGraph n) (bipartiteStarGens (2 ^ n) (2 ^ n)) ≤
      ultraCoverComp (boolTrueSet (neqBoolFn n)) (deMorganGens (2 * n)) ∧
    ultraCoverComp (boolTrueSet (neqBoolFn n)) (deMorganGens (2 * n)) ≤
      conondetSizeAnd (neqBoolFn n) ∧
    conondetSizeAnd (neqBoolFn n) ≤ nondetSizeOr (eqBoolFn n) ∧
    nondetSizeOr (eqBoolFn n) ≤ boolSizeOr (eqBoolFn n) ∧
    boolSizeOr (eqBoolFn n) ≤ boolSizeAnd (neqBoolFn n) ∧
    boolSizeAnd (neqBoolFn n) ≤ (n : ℕ∞) ∧
    nondetSizeOr (eqBoolFn n) = (n : ℕ∞) ∧
    cyclicInterComp (boolTrueSet (neqBoolFn n)) (deMorganGens (2 * n)) = (n : ℕ∞) := by
  obtain ⟨_, _, hk⟩ := karchmer_conondet_characterization
  have h1 : (n : ℕ∞) ≤ canonicalCoverComp (neqGraph n) :=
    le_of_eq (neqGraph_cover_complexity hn).1.symm
  have h2 : canonicalCoverComp (neqGraph n) ≤
      ultraCoverComp (neqGraph n) (bipartiteStarGens (2 ^ n) (2 ^ n)) :=
    canonicalCoverComp_le_ultraCoverComp_neqGraph n
  have h3 : ultraCoverComp (neqGraph n) (bipartiteStarGens (2 ^ n) (2 ^ n)) ≤
      ultraCoverComp (boolTrueSet (neqBoolFn n)) (deMorganGens (2 * n)) :=
    ultraCoverComp_bipartite_le_bool_ultraCoverComp (neqGraph n)
  have h4 : ultraCoverComp (boolTrueSet (neqBoolFn n)) (deMorganGens (2 * n)) ≤
      conondetSizeAnd (neqBoolFn n) := (hk (2 * n) (neqBoolFn n)).1
  have h5 : conondetSizeAnd (neqBoolFn n) ≤ nondetSizeOr (eqBoolFn n) :=
    le_of_eq (conondetSizeAnd_eq_nondetSizeOr_not (neqBoolFn n))
  have h6 : nondetSizeOr (eqBoolFn n) ≤ boolSizeOr (eqBoolFn n) :=
    nondetSizeOr_le_boolSizeOr (eqBoolFn n)
  have h7 : boolSizeOr (eqBoolFn n) ≤ boolSizeAnd (neqBoolFn n) :=
    le_of_eq (boolSizeAnd_eq_boolSizeOr_not (neqBoolFn n)).symm
  have h8 : boolSizeAnd (neqBoolFn n) ≤ (n : ℕ∞) := neqBoolFn_boolSizeAnd_le hn
  have hnd_eq : nondetSizeOr (eqBoolFn n) = (n : ℕ∞) :=
    le_antisymm (h6.trans (h7.trans h8)) (h1.trans (h2.trans (h3.trans (h4.trans h5))))
  have hnt_bool : IsNontrivial (boolTrueSet (neqBoolFn n)) := by
    rw [neqBoolFn, boolTrueSet_graphBoolFn]
    have hnt_g := isNontrivial_neqGraph hn
    rw [isNontrivial_iff] at hnt_g ⊢
    rcases hnt_g with ⟨hne, hnu⟩
    constructor
    · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact Finset.Nonempty.ne_empty ⟨binaryPairEquiv n p, Finset.mem_image_of_mem _ hp⟩
    · intro huniv
      apply hnu
      ext p
      simp only [Finset.mem_univ, iff_true]
      have hm : binaryPairEquiv n p ∈ (neqGraph n).image (binaryPairEquiv n) := by
        rw [huniv]; exact Finset.mem_univ _
      rcases Finset.mem_image.mp hm with ⟨q, hq, hqp⟩
      exact (binaryPairEquiv n).injective hqp ▸ hq
  have hcyc_eq : cyclicInterComp (boolTrueSet (neqBoolFn n)) (deMorganGens (2 * n)) = (n : ℕ∞) := by
    rw [← coverComp_eq_cyclicInterComp hnt_bool]
    have hlow_c : (n : ℕ∞) ≤ coverComp (boolTrueSet (neqBoolFn n)) (deMorganGens (2 * n)) :=
      h1.trans (h2.trans (h3.trans (ultraCoverComp_le_coverComp _ _)))
    have hup_c : coverComp (boolTrueSet (neqBoolFn n)) (deMorganGens (2 * n)) ≤ (n : ℕ∞) := by
      have h8' : interComp (boolTrueSet (neqBoolFn n)) (deMorganGens (2 * n)) ≤ (n : ℕ∞) := by
        rwa [← boolSizeAnd_eq_interComp]
      exact (coverComp_le_interComp _ _).trans h8'
    exact le_antisymm hup_c hlow_c
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hnd_eq, hcyc_eq⟩

/-! ## 4. Non-Degenerate Concrete Witnesses -/

/-- **Figure 1 (`fig:chessboard`, `main.tex:529`)**: the `5 × 5` chessboard graph
`{(i, j) : Fin 5 × Fin 5 | (i.val + j.val) % 2 = 0}` is non-trivial and has intersection
complexity at most `2` over `bipartiteStarGens 5 5` (using one intersection for the even-row
even-column block and one for the odd-row odd-column block). -/
theorem chessboard_five_witness :
    let C : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p ↦ (p.1.val + p.2.val) % 2 = 0
    IsNontrivial C ∧ interComp C (bipartiteStarGens 5 5) ≤ 2 := by
  intro C
  constructor
  · rw [isNontrivial_iff]
    refine ⟨Finset.Nonempty.ne_empty ⟨(0, 0), by simp [C]⟩, fun huniv ↦ ?_⟩
    have hm : ((0 : Fin 5), (1 : Fin 5)) ∈ C := by rw [huniv]; exact Finset.mem_univ _
    simp [C] at hm
  · let B := bipartiteStarGens 5 5
    let RE := ({0, 2, 4} : Finset (Fin 5)).biUnion (rowStar 5 5)
    let RO := ({1, 3} : Finset (Fin 5)).biUnion (rowStar 5 5)
    let CE := ({0, 2, 4} : Finset (Fin 5)).biUnion (colStar 5 5)
    let CO := ({1, 3} : Finset (Fin 5)).biUnion (colStar 5 5)
    obtain ⟨P1, hv1, hm1, hc1⟩ := mem_endPool_biUnion_zero_inter B {0, 2, 4} (rowStar 5 5)
      (by simp) (fun i _ ↦ rowStar_mem_bipartiteStarGens 5 5 i)
    obtain ⟨P2, hv2, hm2, hc2⟩ := mem_endPool_biUnion_zero_inter (endPool B P1) {1, 3} (rowStar 5 5)
      (by simp) (fun i _ ↦ subset_endPool B P1 (rowStar_mem_bipartiteStarGens 5 5 i))
    obtain ⟨P3, hv3, hm3, hc3⟩ := mem_endPool_biUnion_zero_inter (endPool (endPool B P1) P2)
      {0, 2, 4} (colStar 5 5) (by simp)
      (fun j _ ↦ subset_endPool _ P2 (subset_endPool B P1 (colStar_mem_bipartiteStarGens 5 5 j)))
    obtain ⟨P4, hv4, hm4, hc4⟩ := mem_endPool_biUnion_zero_inter
      (endPool (endPool (endPool B P1) P2) P3) {1, 3} (colStar 5 5) (by simp)
      (fun j _ ↦ subset_endPool _ P3 (subset_endPool _ P2
        (subset_endPool B P1 (colStar_mem_bipartiteStarGens 5 5 j))))
    let P_base := P1 ++ P2 ++ P3 ++ P4
    have hv_base : ValidSteps B P_base := by
      dsimp only [P_base]
      rw [validSteps_append, validSteps_append, validSteps_append,
        endPool_append, endPool_append, endPool_append]
      exact ⟨⟨⟨hv1, hv2⟩, hv3⟩, hv4⟩
    have hRE : RE ∈ endPool B P_base := by
      dsimp only [P_base]; rw [endPool_append, endPool_append, endPool_append]
      exact subset_endPool _ P4 (subset_endPool _ P3 (subset_endPool _ P2 hm1))
    have hRO : RO ∈ endPool B P_base := by
      dsimp only [P_base]; rw [endPool_append, endPool_append, endPool_append]
      exact subset_endPool _ P4 (subset_endPool _ P3 hm2)
    have hCE : CE ∈ endPool B P_base := by
      dsimp only [P_base]; rw [endPool_append, endPool_append, endPool_append]
      exact subset_endPool _ P4 hm3
    have hCO : CO ∈ endPool B P_base := by
      dsimp only [P_base]; rw [endPool_append, endPool_append, endPool_append]; exact hm4
    let s1 : GenStep (Fin 5 × Fin 5) := ⟨.inter, RE, CE⟩
    let s2 : GenStep (Fin 5 × Fin 5) := ⟨.inter, RO, CO⟩
    let s3 : GenStep (Fin 5 × Fin 5) := ⟨.union, s1.eval, s2.eval⟩
    have hv_end : ValidSteps (endPool B P_base) [s1, s2, s3] := by
      rw [validSteps_cons, validSteps_cons, validSteps_singleton]
      exact ⟨hRE, hCE, Finset.mem_insert_of_mem hRO, Finset.mem_insert_of_mem hCO,
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.mem_insert_self _ _⟩
    have hCeq : s3.eval = C := by
      ext ⟨i, j⟩
      dsimp only [s3, s1, s2, RE, RO, CE, CO, C]
      rw [GenStep.eval_union, GenStep.eval_inter, GenStep.eval_inter]
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_insert,
        Finset.mem_singleton, mem_rowStar, mem_colStar, Finset.mem_filter, Finset.mem_univ,
        true_and]
      fin_cases i <;> fin_cases j <;> decide
    have hm_end : C ∈ endPool B (P_base ++ [s1, s2, s3]) := by
      rw [endPool_append, endPool_cons, endPool_cons, endPool_cons, endPool_nil, ← hCeq]
      exact Finset.mem_insert_self _ _
    have hcnt : interCount (P_base ++ [s1, s2, s3]) = 2 := by
      simp [P_base, interCount_append, hc1, hc2, hc3, hc4, s1, s2, s3]
    exact (interComp_le_of_mem_endPool ((validSteps_append B P_base _).mpr ⟨hv_base, hv_end⟩)
      hm_end).trans (by exact_mod_cast le_of_eq hcnt)

/-- Concrete non-vacuous witness for `neqGraph 2` (`4 × 4` inequality graph): non-trivial, with
all cover, nondeterministic, cyclic, and acyclic intersection complexities equal to `2`. -/
theorem neqGraph_two_witness :
    IsNontrivial (neqGraph 2) ∧
    canonicalCoverComp (neqGraph 2) = 2 ∧
    nondetSizeOr (eqBoolFn 2) = 2 ∧
    cyclicInterComp (boolTrueSet (neqBoolFn 2)) (deMorganGens 4) = 2 := by
  have h := neq_tight_relations (n := 2) (by omega)
  exact ⟨isNontrivial_neqGraph (by omega), (neqGraph_cover_complexity (by omega)).1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

end Papers.arxiv_2503_14117
