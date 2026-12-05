module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22701.Defs
public import TauCeti.MeasureTheory.MeasurableSpace.List

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Stable Matchings, Greedy Uniqueness, Exchangeability, and Limiting Typical Moments

Structural, measure-theoretic, and distributional foundations for bipartite stable matchings on
$K_{n,n}$ and the limiting rescaled typical matching cost $W$, proved under standard Lean axioms.

## Main declarations

* `bipartiteSubgraph`, `bipartiteSubgraphUniv`, `isBipartiteMatching_iff_isMatching`,
  `isPerfectMatching_bipartiteSubgraphUniv_iff`: bridge to `SimpleGraph.Subgraph.IsMatching` and
  `SimpleGraph.Subgraph.IsPerfectMatching`.
* `IsStableMatching.leftPartner_isSome`, `IsStableMatching.rightPartner_isSome`,
  `IsStableMatching.existsUnique_right`, `IsStableMatching.existsUnique_left`,
  `IsStableMatching.isPerfectMatching`: stability implies perfectness.
* `length_greedyEdgeList`, `nodup_map_fst_greedyEdgeList`, `nodup_map_snd_greedyEdgeList`,
  `mem_map_fst_greedyEdgeList`, `mem_map_snd_greedyEdgeList`,
  `isBipartiteMatching_greedyMatchingSet`, `sortedMatchedCost_mono`,
  `sortedMatchedCost_strictMono`, `leftMatchingCost_greedyMatchingSet`,
  `sum_comp_matchingCost_eq_sum_sortedMatchedCost`, `totalMatchingCost_eq_sum_matchingCost`,
  `measurable_greedyEdgeList`, `measurable_matchingCost`, `measurable_sortedMatchedCost`,
  `measurable_totalMatchingCost`, `greedyEdgeList_comp_of_strictMonoOn`,
  `matchingCost_comp_of_strictMonoOn`, `sortedMatchedCost_comp_of_strictMonoOn`,
  `isStableMatching_greedyMatchingSet`, `isStableMatching_iff_eq_greedyMatchingSet`,
  `existsUnique_isStableMatching`: greedy algorithm invariants, measurability, and uniqueness.
* `ae_injective_bipartiteCostMeasure`, `map_matchingCost_eq`,
  `mul_integral_comp_matchingCost_eq_sum`,
  `mul_integral_matchingCost_eq_integral_totalMatchingCost`,
  `mul_measureReal_matchingCost_mem_eq_sum`: atomlessness and vertex exchangeability.
* `instIsProbabilityMeasureTypicalLimit`, `instNullSingletonClassTypicalLimit`,
  `hasTypicalLimitLaw_id`, `HasTypicalLimitLaw.map_eq`, `HasTypicalLimitLaw.integrable_rpow`,
  `HasTypicalLimitLaw.integral_rpow`: limiting typical cost law $W$ and fractional moments.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`),
Section 1 (`\label{Wlim}` at line 338, `\label{momf}` at line 373, `\label{YY}` at line 478)
and Section 2 (lines 563–614).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### SimpleGraph Matching Bridge -/

/-- Spanned subgraph of `bipartiteGraph n` induced by an edge set $M \subseteq V_n \times V_n'$. -/
def bipartiteSubgraph {n : ℕ} (M : Set (Fin n × Fin n)) : (bipartiteGraph n).Subgraph where
  verts := {x | (∃ u v, x = Sum.inl u ∧ (u, v) ∈ M) ∨ (∃ u v, x = Sum.inr v ∧ (u, v) ∈ M)}
  Adj x y := (∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u, v) ∈ M) ∨
    (∃ u v, x = Sum.inr v ∧ y = Sum.inl u ∧ (u, v) ∈ M)
  adj_sub := by
    rintro _ _ (⟨_, _, rfl, rfl, -⟩ | ⟨_, _, rfl, rfl, -⟩)
    exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]
  edge_vert := by
    rintro _ _ (⟨u, v, rfl, rfl, h⟩ | ⟨u, v, rfl, rfl, h⟩)
    exacts [Or.inl ⟨u, v, rfl, h⟩, Or.inr ⟨u, v, rfl, h⟩]
  symm := ⟨by
    rintro _ _ (⟨u, v, rfl, rfl, h⟩ | ⟨u, v, rfl, rfl, h⟩)
    exacts [Or.inr ⟨u, v, rfl, rfl, h⟩, Or.inl ⟨u, v, rfl, rfl, h⟩]⟩

/-- Spanning subgraph of `bipartiteGraph n` on `Set.univ` with edges given by $M$. -/
def bipartiteSubgraphUniv {n : ℕ} (M : Set (Fin n × Fin n)) : (bipartiteGraph n).Subgraph where
  verts := Set.univ
  Adj x y := (∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u, v) ∈ M) ∨
    (∃ u v, x = Sum.inr v ∧ y = Sum.inl u ∧ (u, v) ∈ M)
  adj_sub := by
    rintro _ _ (⟨_, _, rfl, rfl, -⟩ | ⟨_, _, rfl, rfl, -⟩)
    exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]
  edge_vert := fun _ ↦ mem_univ _
  symm := ⟨by
    rintro _ _ (⟨u, v, rfl, rfl, h⟩ | ⟨u, v, rfl, rfl, h⟩)
    exacts [Or.inr ⟨u, v, rfl, rfl, h⟩, Or.inl ⟨u, v, rfl, rfl, h⟩]⟩

/-- Vertex set of `bipartiteSubgraph M`. -/
@[simp] theorem bipartiteSubgraph_verts {n : ℕ} (M : Set (Fin n × Fin n)) :
    (bipartiteSubgraph M).verts =
      {x | (∃ u v, x = Sum.inl u ∧ (u, v) ∈ M) ∨ (∃ u v, x = Sum.inr v ∧ (u, v) ∈ M)} := by rfl

/-- Adjacency relation of `bipartiteSubgraph M`. -/
@[simp] theorem bipartiteSubgraph_adj {n : ℕ} (M : Set (Fin n × Fin n)) (x y : Fin n ⊕ Fin n) :
    (bipartiteSubgraph M).Adj x y ↔ (∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u, v) ∈ M) ∨
      (∃ u v, x = Sum.inr v ∧ y = Sum.inl u ∧ (u, v) ∈ M) := by rfl

/-- Vertex set of `bipartiteSubgraphUniv M`. -/
@[simp] theorem bipartiteSubgraphUniv_verts {n : ℕ} (M : Set (Fin n × Fin n)) :
    (bipartiteSubgraphUniv M).verts = Set.univ := by rfl

/-- Adjacency relation of `bipartiteSubgraphUniv M`. -/
@[simp] theorem bipartiteSubgraphUniv_adj {n : ℕ} (M : Set (Fin n × Fin n)) (x y : Fin n ⊕ Fin n) :
    (bipartiteSubgraphUniv M).Adj x y ↔ (∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u, v) ∈ M) ∨
      (∃ u v, x = Sum.inr v ∧ y = Sum.inl u ∧ (u, v) ∈ M) := by rfl

private lemma bipAdj_inl_iff {n : ℕ} {M : Set (Fin n × Fin n)} {u : Fin n} {y : Fin n ⊕ Fin n} :
    ((∃ u' v, (Sum.inl u : Fin n ⊕ Fin n) = Sum.inl u' ∧ y = Sum.inr v ∧ (u', v) ∈ M) ∨
      (∃ u' v, (Sum.inl u : Fin n ⊕ Fin n) = Sum.inr v ∧ y = Sum.inl u' ∧ (u', v) ∈ M)) ↔
      ∃ v, y = Sum.inr v ∧ (u, v) ∈ M :=
  ⟨by rintro (⟨_, v, ⟨rfl⟩, rfl, h⟩ | ⟨_, _, ⟨⟩, -⟩); exact ⟨v, rfl, h⟩,
   by rintro ⟨v, rfl, h⟩; exact Or.inl ⟨u, v, rfl, rfl, h⟩⟩

private lemma bipAdj_inr_iff {n : ℕ} {M : Set (Fin n × Fin n)} {v : Fin n} {y : Fin n ⊕ Fin n} :
    ((∃ u v', (Sum.inr v : Fin n ⊕ Fin n) = Sum.inl u ∧ y = Sum.inr v' ∧ (u, v') ∈ M) ∨
      (∃ u v', (Sum.inr v : Fin n ⊕ Fin n) = Sum.inr v' ∧ y = Sum.inl u ∧ (u, v') ∈ M)) ↔
      ∃ u, y = Sum.inl u ∧ (u, v) ∈ M :=
  ⟨by rintro (⟨_, _, ⟨⟩, -⟩ | ⟨u, _, ⟨rfl⟩, rfl, h⟩); exact ⟨u, rfl, h⟩,
   by rintro ⟨u, rfl, h⟩; exact Or.inr ⟨u, v, rfl, rfl, h⟩⟩

/-- `IsBipartiteMatching M` holds if and only if `bipartiteSubgraph M` is a graph matching. -/
theorem isBipartiteMatching_iff_isMatching {n : ℕ} {M : Set (Fin n × Fin n)} :
    IsBipartiteMatching M ↔ (bipartiteSubgraph M).IsMatching := by
  rw [isBipartiteMatching_iff]
  refine ⟨fun ⟨hL, hR⟩ x hx ↦ ?_, fun hM ↦ ⟨fun u v₁ v₂ h₁ h₂ ↦ ?_, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩⟩
  · rcases (bipartiteSubgraph_verts M ▸ hx) with ⟨u, v, rfl, huv⟩ | ⟨u, v, rfl, huv⟩
    · refine ⟨Sum.inr v, (bipartiteSubgraph_adj M _ _).mpr (bipAdj_inl_iff.mpr ⟨v, rfl, huv⟩),
        fun y hy ↦ ?_⟩
      obtain ⟨v', rfl, h'⟩ := bipAdj_inl_iff.mp ((bipartiteSubgraph_adj M _ _).mp hy)
      exact congrArg Sum.inr (hL h' huv)
    · refine ⟨Sum.inl u, (bipartiteSubgraph_adj M _ _).mpr (bipAdj_inr_iff.mpr ⟨u, rfl, huv⟩),
        fun y hy ↦ ?_⟩
      obtain ⟨u', rfl, h'⟩ := bipAdj_inr_iff.mp ((bipartiteSubgraph_adj M _ _).mp hy)
      exact congrArg Sum.inl (hR h' huv)
  · exact Sum.inr.inj (hM.eq_of_adj_left ((bipartiteSubgraph_adj M _ _).mpr
      (Or.inl ⟨u, v₁, rfl, rfl, h₁⟩)) ((bipartiteSubgraph_adj M _ _).mpr
      (Or.inl ⟨u, v₂, rfl, rfl, h₂⟩)))
  · exact Sum.inl.inj (hM.eq_of_adj_left ((bipartiteSubgraph_adj M _ _).mpr
      (Or.inr ⟨u₁, v, rfl, rfl, h₁⟩)) ((bipartiteSubgraph_adj M _ _).mpr
      (Or.inr ⟨u₂, v, rfl, rfl, h₂⟩)))

private lemma leftPartner_isSome_iff_exists {n : ℕ} {M : Set (Fin n × Fin n)} {v : Fin n} :
    (leftPartner M v).isSome ↔ ∃ v', (v, v') ∈ M := by
  rw [Option.isSome_iff_ne_none, Ne, leftPartner_eq_none_iff]; push Not; rfl

private lemma rightPartner_isSome_iff_exists {n : ℕ} {M : Set (Fin n × Fin n)} {v' : Fin n} :
    (rightPartner M v').isSome ↔ ∃ v, (v, v') ∈ M := by
  rw [Option.isSome_iff_ne_none, Ne, rightPartner_eq_none_iff]; push Not; rfl

/-- Characterization of perfect matchings on `bipartiteGraph n` via `leftPartner`, `rightPartner`,
and `IsBipartiteMatching`. -/
theorem isPerfectMatching_bipartiteSubgraphUniv_iff {n : ℕ} {M : Set (Fin n × Fin n)} :
    ((∀ v, (leftPartner M v).isSome) ∧ (∀ v', (rightPartner M v').isSome) ∧
      IsBipartiteMatching M) ↔ (bipartiteSubgraphUniv M).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff, isBipartiteMatching_iff]
  refine ⟨fun ⟨hLs, hRs, hL, hR⟩ x ↦ ?_, fun hall ↦ ⟨fun u ↦ ?_, fun v ↦ ?_,
    fun u v₁ v₂ h₁ h₂ ↦ ?_, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩⟩
  · rcases x with u | v
    · obtain ⟨v, huv⟩ := leftPartner_isSome_iff_exists.mp (hLs u)
      refine ⟨Sum.inr v, (bipartiteSubgraphUniv_adj M _ _).mpr (Or.inl ⟨u, v, rfl, rfl, huv⟩),
        fun y hy ↦ ?_⟩
      obtain ⟨v', rfl, h'⟩ := bipAdj_inl_iff.mp ((bipartiteSubgraphUniv_adj M _ _).mp hy)
      exact congrArg Sum.inr (hL h' huv)
    · obtain ⟨u, huv⟩ := rightPartner_isSome_iff_exists.mp (hRs v)
      refine ⟨Sum.inl u, (bipartiteSubgraphUniv_adj M _ _).mpr (Or.inr ⟨u, v, rfl, rfl, huv⟩),
        fun y hy ↦ ?_⟩
      obtain ⟨u', rfl, h'⟩ := bipAdj_inr_iff.mp ((bipartiteSubgraphUniv_adj M _ _).mp hy)
      exact congrArg Sum.inl (hR h' huv)
  · obtain ⟨y, hy, -⟩ := hall (Sum.inl u)
    obtain ⟨v, -, huv⟩ := bipAdj_inl_iff.mp ((bipartiteSubgraphUniv_adj M _ _).mp hy)
    exact leftPartner_isSome_iff_exists.mpr ⟨v, huv⟩
  · obtain ⟨y, hy, -⟩ := hall (Sum.inr v)
    obtain ⟨u, -, huv⟩ := bipAdj_inr_iff.mp ((bipartiteSubgraphUniv_adj M _ _).mp hy)
    exact rightPartner_isSome_iff_exists.mpr ⟨u, huv⟩
  · exact Sum.inr.inj ((hall (Sum.inl u)).unique ((bipartiteSubgraphUniv_adj M _ _).mpr
      (Or.inl ⟨u, v₁, rfl, rfl, h₁⟩)) ((bipartiteSubgraphUniv_adj M _ _).mpr
      (Or.inl ⟨u, v₂, rfl, rfl, h₂⟩)))
  · exact Sum.inl.inj ((hall (Sum.inr v)).unique ((bipartiteSubgraphUniv_adj M _ _).mpr
      (Or.inr ⟨u₁, v, rfl, rfl, h₁⟩)) ((bipartiteSubgraphUniv_adj M _ _).mpr
      (Or.inr ⟨u₂, v, rfl, rfl, h₂⟩)))

/-! ### Stability Implies Perfectness -/

private lemma card_leftMatched_eq_card_rightMatched {n : ℕ} {M : Set (Fin n × Fin n)}
    (hM : IsBipartiteMatching M) :
    (Finset.univ.filter fun v ↦ (leftPartner M v).isSome).card =
      (Finset.univ.filter fun v' ↦ (rightPartner M v').isSome).card := by
  refine Finset.card_bij (fun v hv ↦ (leftPartner M v).get (Finset.mem_filter.mp hv).2)
    (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rightPartner_isSome_iff_exists.mpr
      ⟨v, leftPartner_mem_of_some (Option.some_get (Finset.mem_filter.mp hv).2).symm⟩⟩)
    (fun v₁ hv₁ v₂ hv₂ heq ↦ (isBipartiteMatching_iff.mp hM).2
      (leftPartner_mem_of_some (Option.some_get (Finset.mem_filter.mp hv₁).2).symm)
      (heq ▸ leftPartner_mem_of_some (Option.some_get (Finset.mem_filter.mp hv₂).2).symm))
    fun v' hv' ↦ ?_
  let u := (rightPartner M v').get (Finset.mem_filter.mp hv').2
  have hsome := hM.leftPartner_eq_some_iff.mpr
    (rightPartner_mem_of_some (Option.some_get (Finset.mem_filter.mp hv').2).symm)
  have hu : u ∈ Finset.univ.filter fun v ↦ (leftPartner M v).isSome :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsome]; rfl⟩
  exact ⟨u, hu, Option.some.inj ((Option.some_get (Finset.mem_filter.mp hu).2).trans hsome)⟩

/-- Every left vertex is matched in a stable matching of $(K_{n,n}, \omega)$. -/
theorem IsStableMatching.leftPartner_isSome {n : ℕ} {M : Set (Fin n × Fin n)}
    {ω : Fin n × Fin n → ℝ} (hM : IsStableMatching M ω) (v : Fin n) :
    (leftPartner M v).isSome = true := by
  rcases isStableMatching_iff.mp hM with ⟨hbip, hstab⟩
  by_contra hv
  have hv_none : leftPartner M v = none := Option.not_isSome_iff_eq_none.mp hv
  have hvL : v ∉ Finset.univ.filter (fun u : Fin n ↦ (leftPartner M u).isSome) := by simp [hv_none]
  have hR_lt : (Finset.univ.filter fun u' : Fin n ↦ (rightPartner M u').isSome).card <
      (Finset.univ : Finset (Fin n)).card := by
    rw [← card_leftMatched_eq_card_rightMatched hbip]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun h ↦ hvL (by rw [h]; exact Finset.mem_univ v)⟩)
  obtain ⟨v', hv'R⟩ : ∃ v' : Fin n,
      v' ∉ Finset.univ.filter fun u' : Fin n ↦ (rightPartner M u').isSome := by
    by_contra! hall; exact lt_irrefl _ (Finset.eq_univ_of_forall hall ▸ hR_lt)
  have hv'_none : rightPartner M v' = none := Option.not_isSome_iff_eq_none.mp
    fun hs ↦ hv'R (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
  refine hstab (v, v') (isUnstablePair_iff.mpr ⟨leftPartner_eq_none_iff.mp hv_none v', ?_⟩)
  rw [leftMatchingCost_def, rightMatchingCost_def, hv_none, hv'_none, min_self]
  exact EReal.coe_lt_top _

/-- Every right vertex is matched in a stable matching of $(K_{n,n}, \omega)$. -/
theorem IsStableMatching.rightPartner_isSome {n : ℕ} {M : Set (Fin n × Fin n)}
    {ω : Fin n × Fin n → ℝ} (hM : IsStableMatching M ω) (v' : Fin n) :
    (rightPartner M v').isSome = true := by
  have hR_card : (Finset.univ.filter fun u' : Fin n ↦ (rightPartner M u').isSome).card =
      (Finset.univ : Finset (Fin n)).card := by
    rw [← card_leftMatched_eq_card_rightMatched (isStableMatching_iff.mp hM).1,
      Finset.eq_univ_of_forall fun u ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM.leftPartner_isSome u⟩]
  have hmem : v' ∈ Finset.univ.filter fun u' : Fin n ↦ (rightPartner M u').isSome := by
    rw [Finset.eq_univ_of_card _ hR_card]; exact Finset.mem_univ v'
  exact (Finset.mem_filter.mp hmem).2

/-- Every left vertex has a unique matched right partner in a stable matching. -/
theorem IsStableMatching.existsUnique_right {n : ℕ} {M : Set (Fin n × Fin n)}
    {ω : Fin n × Fin n → ℝ} (hM : IsStableMatching M ω) (v : Fin n) :
    ∃! v' : Fin n, (v, v') ∈ M :=
  let ⟨v', hv'⟩ := leftPartner_isSome_iff_exists.mp (hM.leftPartner_isSome v)
  ⟨v', hv', fun _ hw ↦ (isBipartiteMatching_iff.mp (isStableMatching_iff.mp hM).1).1 hw hv'⟩

/-- Every right vertex has a unique matched left partner in a stable matching. -/
theorem IsStableMatching.existsUnique_left {n : ℕ} {M : Set (Fin n × Fin n)}
    {ω : Fin n × Fin n → ℝ} (hM : IsStableMatching M ω) (v' : Fin n) :
    ∃! v : Fin n, (v, v') ∈ M :=
  let ⟨v, hv⟩ := rightPartner_isSome_iff_exists.mp (hM.rightPartner_isSome v')
  ⟨v, hv, fun _ hu ↦ (isBipartiteMatching_iff.mp (isStableMatching_iff.mp hM).1).2 hu hv⟩

/-- Every stable matching of $(K_{n,n}, \omega)$ induces a perfect matching of
`bipartiteGraph n`. -/
theorem IsStableMatching.isPerfectMatching {n : ℕ} {M : Set (Fin n × Fin n)}
    {ω : Fin n × Fin n → ℝ} (hM : IsStableMatching M ω) :
    (bipartiteSubgraphUniv M).IsPerfectMatching :=
  isPerfectMatching_bipartiteSubgraphUniv_iff.mp
    ⟨hM.leftPartner_isSome, hM.rightPartner_isSome, (isStableMatching_iff.mp hM).1⟩

/-! ### Greedy Algorithm Combinatorial Invariants and Monotonicity -/

private lemma greedyBetter_refl {n : ℕ} (ω : Fin n × Fin n → ℝ) (e : Fin n × Fin n) :
    greedyBetter ω e e = true := greedyBetter_eq_true_iff.mpr (Or.inr ⟨rfl, le_rfl⟩)

private lemma greedyBetter_trans {n : ℕ} {ω : Fin n × Fin n → ℝ} {e₁ e₂ e₃ : Fin n × Fin n}
    (h₁₂ : greedyBetter ω e₁ e₂ = true) (h₂₃ : greedyBetter ω e₂ e₃ = true) :
    greedyBetter ω e₁ e₃ = true := by
  rw [greedyBetter_eq_true_iff] at h₁₂ h₂₃ ⊢
  rcases h₁₂ with h₁₂ | ⟨h₁₂, hi₁₂⟩ <;> rcases h₂₃ with h₂₃ | ⟨h₂₃, hi₂₃⟩
  exacts [Or.inl (h₁₂.trans h₂₃), Or.inl (h₁₂.trans_eq h₂₃), Or.inl (h₁₂.symm ▸ h₂₃),
    Or.inr ⟨h₁₂.trans h₂₃, hi₁₂.trans hi₂₃⟩]

private lemma greedyBetter_antisymm {n : ℕ} {ω : Fin n × Fin n → ℝ} {e₁ e₂ : Fin n × Fin n}
    (h₁₂ : greedyBetter ω e₁ e₂ = true) (h₂₁ : greedyBetter ω e₂ e₁ = true) : e₁ = e₂ := by
  rw [greedyBetter_eq_true_iff] at h₁₂ h₂₁
  rcases h₁₂ with h₁₂ | ⟨h₁₂, hi₁₂⟩ <;> rcases h₂₁ with h₂₁ | ⟨h₂₁, hi₂₁⟩
  exacts [(h₁₂.trans h₂₁).false.elim, (h₁₂.trans_eq h₂₁).false.elim, (h₁₂ ▸ h₂₁).false.elim,
    finProdFinEquiv.injective (le_antisymm hi₁₂ hi₂₁)]

private lemma greedyBetter_total {n : ℕ} (ω : Fin n × Fin n → ℝ) (e₁ e₂ : Fin n × Fin n) :
    greedyBetter ω e₁ e₂ = true ∨ greedyBetter ω e₂ e₁ = true := by
  simp only [greedyBetter_eq_true_iff]
  rcases lt_trichotomy (ω e₁) (ω e₂) with h | h | h
  exacts [Or.inl (Or.inl h), (le_total (finProdFinEquiv e₁) (finProdFinEquiv e₂)).imp
    (fun hi ↦ Or.inr ⟨h, hi⟩) (fun hi ↦ Or.inr ⟨h.symm, hi⟩), Or.inr (Or.inl h)]

private lemma le_of_greedyBetter {n : ℕ} {ω : Fin n × Fin n → ℝ} {e₁ e₂ : Fin n × Fin n}
    (h : greedyBetter ω e₁ e₂ = true) : ω e₁ ≤ ω e₂ :=
  (greedyBetter_eq_true_iff.mp h).elim le_of_lt fun h' ↦ h'.1.le

private lemma lt_of_greedyBetter_of_injective {n : ℕ} {ω : Fin n × Fin n → ℝ}
    (hω : Function.Injective ω) {e₁ e₂ : Fin n × Fin n}
    (h : greedyBetter ω e₁ e₂ = true) (hne : e₁ ≠ e₂) : ω e₁ < ω e₂ :=
  (greedyBetter_eq_true_iff.mp h).elim id fun h' ↦ False.elim (hne (hω h'.1))

private lemma pickMinEdge_eq_none_iff {n : ℕ} {ω : Fin n × Fin n → ℝ}
    {l : List (Fin n × Fin n)} : pickMinEdge ω l = none ↔ l = [] := by
  induction l with
  | nil => simp
  | cons e es =>
    rw [pickMinEdge_cons]; cases pickMinEdge ω es with
    | none => simp
    | some _ => dsimp only; split_ifs <;> simp

private lemma pickMinEdge_mem_and_min {n : ℕ} {ω : Fin n × Fin n → ℝ}
    {l : List (Fin n × Fin n)} {m : Fin n × Fin n} (h : pickMinEdge ω l = some m) :
    m ∈ l ∧ ∀ x ∈ l, greedyBetter ω m x = true := by
  induction l generalizing m with
  | nil => simp at h
  | cons e es ih =>
    rw [pickMinEdge_cons] at h
    cases hes : pickMinEdge ω es with
    | none =>
      rw [hes] at h; dsimp only at h; rw [← Option.some.inj h, pickMinEdge_eq_none_iff.mp hes]
      exact ⟨List.mem_cons_self, fun x hx ↦ List.mem_singleton.mp hx ▸ greedyBetter_refl ω e⟩
    | some b =>
      rw [hes] at h; dsimp only at h; obtain ⟨hb_mem, hb_min⟩ := ih hes
      split_ifs at h with hgb <;> rw [← Option.some.inj h]
      · exact ⟨List.mem_cons_self, fun x hx ↦ (List.mem_cons.mp hx).elim
          (fun hxe ↦ hxe ▸ greedyBetter_refl ω e)
          (fun hxes ↦ greedyBetter_trans hgb (hb_min x hxes))⟩
      · exact ⟨List.mem_cons_of_mem e hb_mem, fun x hx ↦ (List.mem_cons.mp hx).elim
          (fun hxe ↦ hxe ▸ (greedyBetter_total ω e b).resolve_left hgb) (hb_min x)⟩

private lemma pickMinEdge_eq_some_iff {n : ℕ} {ω : Fin n × Fin n → ℝ}
    {l : List (Fin n × Fin n)} {m : Fin n × Fin n} :
    pickMinEdge ω l = some m ↔ m ∈ l ∧ ∀ x ∈ l, greedyBetter ω m x = true := by
  refine ⟨pickMinEdge_mem_and_min, fun ⟨hm, hmin⟩ ↦ ?_⟩
  cases h : pickMinEdge ω l with
  | none => cases pickMinEdge_eq_none_iff.mp h ▸ hm
  | some m' =>
    obtain ⟨hm', hmin'⟩ := pickMinEdge_mem_and_min h
    exact congrArg some (greedyBetter_antisymm (hmin' m hm) (hmin m' hm'))

private lemma mem_residualEdges_iff {n : ℕ} {acc : List (Fin n × Fin n)} {e : Fin n × Fin n} :
    e ∈ residualEdges acc ↔ e.1 ∉ acc.map Prod.fst ∧ e.2 ∉ acc.map Prod.snd := by
  rw [residualEdges_def, List.mem_filter, decide_eq_true_eq, allBipartiteEdges_def, List.mem_map]
  exact ⟨fun h ↦ h.2,
    fun h ↦ ⟨⟨finProdFinEquiv e, List.mem_finRange _, finProdFinEquiv.symm_apply_apply e⟩, h⟩⟩

private lemma residualEdges_ne_nil {n : ℕ} {acc : List (Fin n × Fin n)} (h : acc.length < n) :
    residualEdges acc ≠ [] := by
  classical
  have hex : ∀ f : Fin n × Fin n → Fin n, ∃ u : Fin n, u ∉ acc.map f := fun f ↦ by
    by_contra! hall
    have hle := List.toFinset_card_le (acc.map f)
    rw [Finset.eq_univ_of_forall fun u ↦ List.mem_toFinset.mpr (hall u), Finset.card_univ,
      Fintype.card_fin, List.length_map] at hle; omega
  obtain ⟨u, hu⟩ := hex Prod.fst; obtain ⟨v, hv⟩ := hex Prod.snd
  exact List.ne_nil_of_mem ((mem_residualEdges_iff (e := (u, v))).mpr ⟨hu, hv⟩)

private def IsGreedyRun {n : ℕ} (ω : Fin n × Fin n → ℝ) :
    List (Fin n × Fin n) → List (Fin n × Fin n) → Prop
  | _, [] => True
  | acc, e :: es => pickMinEdge ω (residualEdges acc) = some e ∧ IsGreedyRun ω (e :: acc) es

private lemma greedySteps_eq_reverse_append {n : ℕ} (ω : Fin n × Fin n → ℝ) :
    ∀ (k : ℕ) (acc : List (Fin n × Fin n)), acc.length + k ≤ n →
      ∃ es, greedySteps ω k acc = acc.reverse ++ es ∧ es.length = k ∧ IsGreedyRun ω acc es
  | 0, _, _ => ⟨[], by simp, rfl, trivial⟩
  | k + 1, acc, hk => by
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp
      (mt pickMinEdge_eq_none_iff.mp (residualEdges_ne_nil (acc := acc) (by omega)))
    obtain ⟨es, hes_eq, hes_len, hes_run⟩ :=
      greedySteps_eq_reverse_append ω k (e :: acc) (by simp; omega)
    refine ⟨e :: es, ?_, by simp [hes_len], he, hes_run⟩
    rw [greedySteps_succ, he]; dsimp only
    rw [hes_eq, List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma isGreedyRun_greedyEdgeList {n : ℕ} (ω : Fin n × Fin n → ℝ) :
    (greedyEdgeList ω).length = n ∧ IsGreedyRun ω [] (greedyEdgeList ω) := by
  obtain ⟨es, hes_eq, hes_len, hes_run⟩ := greedySteps_eq_reverse_append ω n [] (by simp)
  rw [greedyEdgeList_def] at *; simp only [List.reverse_nil, List.nil_append] at hes_eq
  exact hes_eq ▸ ⟨hes_len, hes_run⟩

private lemma isGreedyRun_not_mem_acc {n : ℕ} {ω : Fin n × Fin n → ℝ} :
    ∀ {acc es : List (Fin n × Fin n)}, IsGreedyRun ω acc es →
      ∀ x ∈ es, x.1 ∉ acc.map Prod.fst ∧ x.2 ∉ acc.map Prod.snd
  | _, [], _, _, hx => by cases hx
  | _, _ :: _, ⟨he, hrun⟩, x, hx => (List.mem_cons.mp hx).elim
      (fun h ↦ h ▸ mem_residualEdges_iff.mp (pickMinEdge_mem_and_min he).1) fun hxes ↦ by
        have hsub := isGreedyRun_not_mem_acc hrun x hxes
        simp only [List.map_cons, List.mem_cons, not_or] at hsub; exact ⟨hsub.1.2, hsub.2.2⟩

private lemma isGreedyRun_nodup {n : ℕ} {ω : Fin n × Fin n → ℝ} :
    ∀ {acc es : List (Fin n × Fin n)}, IsGreedyRun ω acc es →
      (es.map Prod.fst).Nodup ∧ (es.map Prod.snd).Nodup
  | _, [], _ => ⟨List.nodup_nil, List.nodup_nil⟩
  | _, _ :: _, ⟨_, hrun⟩ =>
    let ⟨hd1, hd2⟩ := isGreedyRun_nodup hrun
    ⟨List.nodup_cons.mpr ⟨fun h ↦ let ⟨x, hx, hxe⟩ := List.mem_map.mp h
        (isGreedyRun_not_mem_acc hrun x hx).1 (List.mem_cons.mpr (Or.inl hxe)), hd1⟩,
     List.nodup_cons.mpr ⟨fun h ↦ let ⟨x, hx, hxe⟩ := List.mem_map.mp h
        (isGreedyRun_not_mem_acc hrun x hx).2 (List.mem_cons.mpr (Or.inl hxe)), hd2⟩⟩

private lemma isGreedyRun_pairwise {n : ℕ} {ω : Fin n × Fin n → ℝ} :
    ∀ {acc es : List (Fin n × Fin n)}, IsGreedyRun ω acc es →
      es.Pairwise (fun a b ↦ greedyBetter ω a b = true ∧ a ≠ b)
  | _, [], _ => List.Pairwise.nil
  | _, _ :: _, ⟨he, hrun⟩ => List.pairwise_cons.mpr ⟨fun x hx ↦ by
      have hnot := isGreedyRun_not_mem_acc hrun x hx
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      exact ⟨(pickMinEdge_mem_and_min he).2 x (mem_residualEdges_iff.mpr ⟨hnot.1.2, hnot.2.2⟩),
        fun h ↦ hnot.1.1 (congrArg Prod.fst h.symm)⟩, isGreedyRun_pairwise hrun⟩

/-- The greedy algorithm on $(K_{n,n}, \omega)$ selects $n$ edges. -/
@[simp] theorem length_greedyEdgeList {n : ℕ} (ω : Fin n × Fin n → ℝ) :
    (greedyEdgeList ω).length = n := (isGreedyRun_greedyEdgeList ω).1

/-- No two edges in `greedyEdgeList ω` share a left endpoint. -/
theorem nodup_map_fst_greedyEdgeList {n : ℕ} (ω : Fin n × Fin n → ℝ) :
    ((greedyEdgeList ω).map Prod.fst).Nodup :=
  (isGreedyRun_nodup (isGreedyRun_greedyEdgeList ω).2).1

/-- No two edges in `greedyEdgeList ω` share a right endpoint. -/
theorem nodup_map_snd_greedyEdgeList {n : ℕ} (ω : Fin n × Fin n → ℝ) :
    ((greedyEdgeList ω).map Prod.snd).Nodup :=
  (isGreedyRun_nodup (isGreedyRun_greedyEdgeList ω).2).2

private lemma mem_of_nodup_length {n : ℕ} {l : List (Fin n)} (hd : l.Nodup) (hl : l.length = n)
    (v : Fin n) : v ∈ l := by
  classical
  have hc : l.toFinset.card = (Finset.univ : Finset (Fin n)).card := by
    rw [List.toFinset_card_of_nodup hd, hl, Finset.card_univ, Fintype.card_fin]
  exact List.mem_toFinset.mp (Finset.eq_univ_of_card _ hc ▸ Finset.mem_univ v)

/-- Every left vertex $v \in V_n$ occurs as a left endpoint in `greedyEdgeList ω`. -/
@[simp] theorem mem_map_fst_greedyEdgeList {n : ℕ} (ω : Fin n × Fin n → ℝ) (v : Fin n) :
    v ∈ (greedyEdgeList ω).map Prod.fst :=
  mem_of_nodup_length (nodup_map_fst_greedyEdgeList ω) (by simp) v

/-- Every right vertex $v' \in V_n'$ occurs as a right endpoint in `greedyEdgeList ω`. -/
@[simp] theorem mem_map_snd_greedyEdgeList {n : ℕ} (ω : Fin n × Fin n → ℝ) (v' : Fin n) :
    v' ∈ (greedyEdgeList ω).map Prod.snd :=
  mem_of_nodup_length (nodup_map_snd_greedyEdgeList ω) (by simp) v'

private lemma eq_of_mem_nodup_map {α β : Type*} {l : List α} {f : α → β} (hd : (l.map f).Nodup)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hf : f x = f y) : x = y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  exact Fin.mk.inj ((List.nodup_iff_injective_get.mp hd)
    (a₁ := ⟨i, by rw [List.length_map]; exact hi⟩)
    (a₂ := ⟨j, by rw [List.length_map]; exact hj⟩) (by simpa using hf)) ▸ rfl

private lemma getElem_greedyEdgeList_inj {n : ℕ} {ω : Fin n × Fin n → ℝ} {i j : ℕ}
    (hi : i < (greedyEdgeList ω).length) (hj : j < (greedyEdgeList ω).length)
    (h : (greedyEdgeList ω)[i] = (greedyEdgeList ω)[j]) : i = j :=
  Fin.mk.inj ((List.nodup_iff_injective_get.mp
    ((nodup_map_fst_greedyEdgeList ω).of_map Prod.fst)) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)

/-- The set of edges selected by the greedy algorithm is a bipartite matching on $K_{n,n}$. -/
theorem isBipartiteMatching_greedyMatchingSet {n : ℕ} (ω : Fin n × Fin n → ℝ) :
    IsBipartiteMatching (greedyMatchingSet ω) :=
  isBipartiteMatching_iff.mpr
    ⟨fun _ _ _ h₁ h₂ ↦ congrArg Prod.snd (eq_of_mem_nodup_map (nodup_map_fst_greedyEdgeList ω)
      (mem_greedyMatchingSet_iff.mp h₁) (mem_greedyMatchingSet_iff.mp h₂) rfl),
     fun _ _ _ h₁ h₂ ↦ congrArg Prod.fst (eq_of_mem_nodup_map (nodup_map_snd_greedyEdgeList ω)
      (mem_greedyMatchingSet_iff.mp h₁) (mem_greedyMatchingSet_iff.mp h₂) rfl)⟩

private lemma sortedMatchedCost_eq_getElem {n k : ℕ} (ω : Fin n × Fin n → ℝ)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    sortedMatchedCost ω k =
      ω ((greedyEdgeList ω)[k - 1]'(by rw [length_greedyEdgeList]; omega)) := by
  rw [sortedMatchedCost_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hk1, hkn⟩),
    List.getElem?_eq_getElem (by rw [length_greedyEdgeList]; omega)]

/-- Edge costs along the greedy matching are non-decreasing in $1 \le j \le k \le n$. -/
theorem sortedMatchedCost_mono {n j k : ℕ} (ω : Fin n × Fin n → ℝ)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hkn : k ≤ n) :
    sortedMatchedCost ω j ≤ sortedMatchedCost ω k := by
  rw [sortedMatchedCost_eq_getElem ω hj1 (hjk.trans hkn),
    sortedMatchedCost_eq_getElem ω (hj1.trans hjk) hkn]
  rcases eq_or_lt_of_le hjk with rfl | hjlt
  · exact le_rfl
  · exact le_of_greedyBetter ((List.pairwise_iff_getElem.mp
      (isGreedyRun_pairwise (isGreedyRun_greedyEdgeList ω).2) (j - 1) (k - 1)
      (by rw [length_greedyEdgeList]; omega) (by rw [length_greedyEdgeList]; omega) (by omega)).1)

/-- For injective edge weights, greedy matched edge costs are strictly increasing in
$1 \le j < k \le n$. -/
theorem sortedMatchedCost_strictMono {n j k : ℕ} {ω : Fin n × Fin n → ℝ}
    (hω : Function.Injective ω) (hj1 : 1 ≤ j) (hjk : j < k) (hkn : k ≤ n) :
    sortedMatchedCost ω j < sortedMatchedCost ω k := by
  rw [sortedMatchedCost_eq_getElem ω hj1 (hjk.le.trans hkn),
    sortedMatchedCost_eq_getElem ω (hj1.trans hjk.le) hkn]
  have hpw := List.pairwise_iff_getElem.mp (isGreedyRun_pairwise (isGreedyRun_greedyEdgeList ω).2)
    (j - 1) (k - 1) (by rw [length_greedyEdgeList]; omega)
    (by rw [length_greedyEdgeList]; omega) (by omega)
  exact lt_of_greedyBetter_of_injective hω hpw.1 hpw.2

private lemma find_greedyEdgeList_eq_some_of_mem {n : ℕ} {ω : Fin n × Fin n → ℝ}
    {e : Fin n × Fin n} (he : e ∈ greedyEdgeList ω) :
    (greedyEdgeList ω).find? (fun x ↦ x.1 == e.1) = some e := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := fun x : Fin n × Fin n ↦ x.1 == e.1)).mpr
      ⟨e, he, beq_self_eq_true e.1⟩)
  exact hy.trans (congrArg some (eq_of_mem_nodup_map (nodup_map_fst_greedyEdgeList ω)
    (List.mem_of_find?_eq_some hy) he
    (beq_iff_eq.mp (List.find?_some (p := fun x : Fin n × Fin n ↦ x.1 == e.1) hy))))

private lemma matchingCost_eq_of_mem {n : ℕ} {ω : Fin n × Fin n → ℝ} {e : Fin n × Fin n}
    (he : e ∈ greedyEdgeList ω) : matchingCost ω e.1 = ω e := by
  rw [matchingCost_def, find_greedyEdgeList_eq_some_of_mem he]

/-- Extended left matching cost in `greedyMatchingSet ω` equals the real `matchingCost ω v`. -/
@[simp] theorem leftMatchingCost_greedyMatchingSet {n : ℕ} (ω : Fin n × Fin n → ℝ) (v : Fin n) :
    leftMatchingCost (greedyMatchingSet ω) ω v = (matchingCost ω v : EReal) := by
  obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp (mem_map_fst_greedyEdgeList ω v)
  rw [leftMatchingCost_def, (isBipartiteMatching_greedyMatchingSet ω).leftPartner_eq_some_iff.mpr
    (mem_greedyMatchingSet_iff.mpr he_mem), matchingCost_eq_of_mem he_mem]

/-- Pointwise sum identity $\sum_{v \in V_n} g(c(v)) = \sum_{k=1}^n g(Y_k)$. -/
theorem sum_comp_matchingCost_eq_sum_sortedMatchedCost {n : ℕ} (ω : Fin n × Fin n → ℝ)
    (g : ℝ → ℝ) :
    ∑ v : Fin n, g (matchingCost ω v) = ∑ k ∈ Finset.Icc 1 n, g (sortedMatchedCost ω k) := by
  let idxFst : Fin n → Fin n := fun i ↦
    ((greedyEdgeList ω)[i.1]'(by rw [length_greedyEdgeList]; exact i.2)).1
  have hinj : Function.Injective idxFst := fun i j hij ↦ Fin.ext <|
    getElem_greedyEdgeList_inj _ _ (eq_of_mem_nodup_map (nodup_map_fst_greedyEdgeList ω)
      (List.getElem_mem _) (List.getElem_mem _) hij)
  let eFst : Fin n ≃ Fin n := Equiv.ofBijective idxFst hinj.bijective_of_finite
  rw [← Equiv.sum_comp eFst (fun v ↦ g (matchingCost ω v))]
  have hstep : ∑ i : Fin n, g (matchingCost ω (eFst i)) =
      ∑ i : Fin n, g (sortedMatchedCost ω (i.1 + 1)) := Finset.sum_congr rfl fun i _ ↦ by
    have hm := matchingCost_eq_of_mem
      (List.getElem_mem (l := greedyEdgeList ω) (by rw [length_greedyEdgeList]; exact i.2))
    dsimp [eFst, idxFst]
    rw [hm, sortedMatchedCost_eq_getElem ω (k := i.1 + 1) (by omega) (by omega)]; simp
  rw [hstep]; symm
  refine Finset.sum_bij (fun k hk ↦ ⟨k - 1, by rw [Finset.mem_Icc] at hk; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
    (fun i _ ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; simp⟩) fun k hk ↦ ?_
  · rw [Finset.mem_Icc] at hk₁ hk₂; have hv := congrArg Fin.val heq; dsimp at hv; omega
  · rw [Finset.mem_Icc] at hk; exact congrArg (fun j ↦ g (sortedMatchedCost ω j)) (by dsimp; omega)

/-- Total matching cost $C_{n,n}(\omega)$ equals $\sum_{v \in V_n} c(v)$. -/
theorem totalMatchingCost_eq_sum_matchingCost {n : ℕ} (ω : Fin n × Fin n → ℝ) :
    totalMatchingCost ω = ∑ v : Fin n, matchingCost ω v := by
  rw [totalMatchingCost_def]; exact (sum_comp_matchingCost_eq_sum_sortedMatchedCost ω id).symm

/-! ### Measurability and Strict-Monotone Transformation Invariance -/

private lemma measurable_bind_finite {Ω ι β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Finite ι] [MeasurableSpace β]
    {g : Ω → ι} (hg : Measurable g) {F : ι → Ω → β} (hF : ∀ i, Measurable (F i)) :
    Measurable (fun ω ↦ F (g ω) ω) := fun s hs ↦ by
  rw [show (fun ω ↦ F (g ω) ω) ⁻¹' s = ⋃ i : ι, g ⁻¹' {i} ∩ F i ⁻¹' s by ext ω; simp]
  exact MeasurableSet.iUnion fun i ↦ (hg (measurableSet_singleton i)).inter (hF i hs)

private lemma measurable_greedyBetter {n : ℕ} (e₁ e₂ : Fin n × Fin n) :
    Measurable (fun ω : Fin n × Fin n → ℝ ↦ greedyBetter ω e₁ e₂) := by
  classical
  have hset : MeasurableSet {ω : Fin n × Fin n → ℝ | greedyBetter ω e₁ e₂ = true} := by
    simp only [greedyBetter_eq_true_iff]
    exact (measurableSet_lt (measurable_pi_apply e₁) (measurable_pi_apply e₂)).union
      ((measurableSet_eq_fun (measurable_pi_apply e₁) (measurable_pi_apply e₂)).inter
        (MeasurableSet.const _))
  intro s _
  rw [show s = (if true ∈ s then {true} else ∅) ∪ (if false ∈ s then {false} else ∅) by
    ext b; cases b <;> simp, Set.preimage_union]
  refine MeasurableSet.union (by split_ifs; exacts [hset, by simp]) ?_
  split_ifs
  · exact (Set.ext fun _ ↦ Bool.eq_false_iff :
      (fun ω ↦ greedyBetter ω e₁ e₂) ⁻¹' {false} = {ω | greedyBetter ω e₁ e₂ = true}ᶜ) ▸ hset.compl
  · simp

private lemma measurable_pickMinEdge_getD {n : ℕ} (d : Fin n × Fin n) :
    ∀ l : List (Fin n × Fin n), Measurable (fun ω : Fin n × Fin n → ℝ ↦ (pickMinEdge ω l).getD d)
  | [] => by simp [pickMinEdge_nil]
  | [_] => by simp [pickMinEdge_cons, pickMinEdge_nil]
  | e :: e' :: es => by
    have hfn : (fun ω : Fin n × Fin n → ℝ ↦ (pickMinEdge ω (e :: e' :: es)).getD d) =
        fun ω ↦ if greedyBetter ω e ((pickMinEdge ω (e' :: es)).getD d) then e
          else (pickMinEdge ω (e' :: es)).getD d := funext fun ω ↦ by
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp
        (mt pickMinEdge_eq_none_iff.mp (List.cons_ne_nil e' es))
      rw [pickMinEdge_cons, hb]; dsimp only [Option.getD_some]; split_ifs <;> rfl
    rw [hfn]
    exact measurable_bind_finite (F := fun b ω ↦ if greedyBetter ω e b then e else b)
      (measurable_pickMinEdge_getD d (e' :: es)) fun b ↦
      measurable_bind_finite (F := fun bv _ ↦ if bv then e else b)
        (measurable_greedyBetter e b) fun bv ↦ by cases bv <;> exact measurable_const

private lemma measurable_greedySteps {n : ℕ} :
    ∀ (k : ℕ) (acc : List (Fin n × Fin n)),
      Measurable (fun ω : Fin n × Fin n → ℝ ↦ greedySteps ω k acc)
  | 0, _ => by simp [greedySteps_zero]
  | k + 1, acc => by
    cases hres : residualEdges acc with
    | nil =>
      have hfn : (fun ω : Fin n × Fin n → ℝ ↦ greedySteps ω (k + 1) acc) = fun _ ↦ acc.reverse :=
        funext fun ω ↦ by rw [greedySteps_succ, hres, pickMinEdge_nil]
      rw [hfn]; exact measurable_const
    | cons d ds =>
      have hfn : (fun ω : Fin n × Fin n → ℝ ↦ greedySteps ω (k + 1) acc) =
          fun ω ↦ greedySteps ω k (((pickMinEdge ω (d :: ds)).getD d) :: acc) := funext fun ω ↦ by
        obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp
          (mt pickMinEdge_eq_none_iff.mp (List.cons_ne_nil d ds))
        rw [greedySteps_succ, hres, he]; rfl
      rw [hfn]
      exact measurable_bind_finite (F := fun e ω ↦ greedySteps ω k (e :: acc))
        (measurable_pickMinEdge_getD d (d :: ds)) fun e ↦ measurable_greedySteps k (e :: acc)

/-- `greedyEdgeList` is measurable into the discrete space `List (Fin n × Fin n)`. -/
theorem measurable_greedyEdgeList {n : ℕ} : Measurable (greedyEdgeList (n := n)) := by
  rw [funext greedyEdgeList_def]; exact measurable_greedySteps n []

/-- The vertex matching cost `matchingCost · v` is measurable. -/
theorem measurable_matchingCost {n : ℕ} (v : Fin n) :
    Measurable (fun ω : Fin n × Fin n → ℝ ↦ matchingCost ω v) := by
  let sel : List (Fin n × Fin n) → Fin n × Fin n := fun l ↦
    (l.find? (fun e ↦ e.1 == v)).getD (v, v)
  have hfn : (fun ω : Fin n × Fin n → ℝ ↦ matchingCost ω v) =
      fun ω ↦ ω (sel (greedyEdgeList ω)) := funext fun ω ↦ by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (mem_map_fst_greedyEdgeList ω v)
    rw [matchingCost_eq_of_mem he]; simp [sel, find_greedyEdgeList_eq_some_of_mem he]
  rw [hfn]
  exact measurable_bind_finite (F := fun e ω ↦ ω e)
    ((Measurable.of_discrete (f := sel)).comp measurable_greedyEdgeList) measurable_pi_apply

/-- The $k$-th sorted matched edge cost `sortedMatchedCost · k` is measurable. -/
theorem measurable_sortedMatchedCost {n : ℕ} (k : ℕ) :
    Measurable (fun ω : Fin n × Fin n → ℝ ↦ sortedMatchedCost ω k) := by
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · let v₀ : Fin n := ⟨0, by omega⟩
    let sel : List (Fin n × Fin n) → Fin n × Fin n := fun l ↦ (l[k - 1]?).getD (v₀, v₀)
    have hfn : (fun ω : Fin n × Fin n → ℝ ↦ sortedMatchedCost ω k) =
        fun ω ↦ ω (sel (greedyEdgeList ω)) := funext fun ω ↦ by
      have hlt : k - 1 < (greedyEdgeList ω).length := by rw [length_greedyEdgeList]; omega
      rw [sortedMatchedCost_eq_getElem ω hk.1 hk.2]; simp [sel, List.getElem?_eq_getElem hlt]
    rw [hfn]
    exact measurable_bind_finite (F := fun e ω ↦ ω e)
      ((Measurable.of_discrete (f := sel)).comp measurable_greedyEdgeList) measurable_pi_apply
  · have hfn : (fun ω : Fin n × Fin n → ℝ ↦ sortedMatchedCost ω k) = fun _ ↦ 0 :=
      funext fun ω ↦ by rw [sortedMatchedCost_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hk h)]
    rw [hfn]; exact measurable_const

/-- The total matching cost `totalMatchingCost` is measurable. -/
theorem measurable_totalMatchingCost {n : ℕ} : Measurable (totalMatchingCost (n := n)) := by
  rw [funext totalMatchingCost_def]
  exact Finset.measurable_sum _ fun k _ ↦ measurable_sortedMatchedCost k

private lemma pickMinEdge_comp_of_strictMonoOn {n : ℕ} {g : ℝ → ℝ} {S : Set ℝ}
    (hg : StrictMonoOn g S) {ω : Fin n × Fin n → ℝ} (hω : ∀ e, ω e ∈ S) :
    ∀ l : List (Fin n × Fin n), pickMinEdge (g ∘ ω) l = pickMinEdge ω l
  | [] => by simp
  | e :: es => by
    rw [pickMinEdge_cons, pickMinEdge_cons, pickMinEdge_comp_of_strictMonoOn hg hω es]
    cases pickMinEdge ω es with
    | none => rfl
    | some b =>
      dsimp only
      have hgb : greedyBetter (g ∘ ω) e b = greedyBetter ω e b := by
        rw [Bool.eq_iff_iff, greedyBetter_eq_true_iff, greedyBetter_eq_true_iff]
        simp only [Function.comp_apply, hg.lt_iff_lt (hω e) (hω b), hg.injOn.eq_iff (hω e) (hω b)]
      rw [hgb]

private lemma greedySteps_comp_of_strictMonoOn {n : ℕ} {g : ℝ → ℝ} {S : Set ℝ}
    (hg : StrictMonoOn g S) {ω : Fin n × Fin n → ℝ} (hω : ∀ e, ω e ∈ S) :
    ∀ (k : ℕ) (acc : List (Fin n × Fin n)), greedySteps (g ∘ ω) k acc = greedySteps ω k acc
  | 0, _ => by simp
  | k + 1, acc => by
    rw [greedySteps_succ, greedySteps_succ, pickMinEdge_comp_of_strictMonoOn hg hω]
    cases pickMinEdge ω (residualEdges acc) with
    | none => rfl
    | some e => exact greedySteps_comp_of_strictMonoOn hg hω k (e :: acc)

/-- Strictly increasing transformations on a set containing all edge weights preserve
`greedyEdgeList`. -/
theorem greedyEdgeList_comp_of_strictMonoOn {n : ℕ} {g : ℝ → ℝ} {S : Set ℝ}
    (hg : StrictMonoOn g S) {ω : Fin n × Fin n → ℝ} (hω : ∀ e, ω e ∈ S) :
    greedyEdgeList (g ∘ ω) = greedyEdgeList ω := by
  rw [greedyEdgeList_def, greedyEdgeList_def]; exact greedySteps_comp_of_strictMonoOn hg hω n []

/-- Under a strictly increasing transformation $g$, $c_{g \circ \omega}(v) = g(c_\omega(v))$. -/
theorem matchingCost_comp_of_strictMonoOn {n : ℕ} {g : ℝ → ℝ} {S : Set ℝ}
    (hg : StrictMonoOn g S) {ω : Fin n × Fin n → ℝ} (hω : ∀ e, ω e ∈ S) (v : Fin n) :
    matchingCost (g ∘ ω) v = g (matchingCost ω v) := by
  obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp (mem_map_fst_greedyEdgeList ω v)
  have he' : e ∈ greedyEdgeList (g ∘ ω) := by rwa [greedyEdgeList_comp_of_strictMonoOn hg hω]
  rw [matchingCost_eq_of_mem he', matchingCost_eq_of_mem he_mem]; rfl

/-- Under a strictly increasing transformation $g$, $Y_k(g \circ \omega) = g(Y_k(\omega))$ for
$1 \le k \le n$. -/
theorem sortedMatchedCost_comp_of_strictMonoOn {n k : ℕ} {g : ℝ → ℝ} {S : Set ℝ}
    (hg : StrictMonoOn g S) {ω : Fin n × Fin n → ℝ} (hω : ∀ e, ω e ∈ S)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    sortedMatchedCost (g ∘ ω) k = g (sortedMatchedCost ω k) := by
  rw [sortedMatchedCost_eq_getElem (g ∘ ω) hk1 hkn, sortedMatchedCost_eq_getElem ω hk1 hkn]
  have hget := congrArg (fun l ↦ l[k - 1]?) (greedyEdgeList_comp_of_strictMonoOn hg hω)
  rw [List.getElem?_eq_getElem (by rw [length_greedyEdgeList]; omega),
    List.getElem?_eq_getElem (by rw [length_greedyEdgeList]; omega)] at hget
  simp only [Function.comp_apply, Option.some.inj hget]

/-! ### Existence and Uniqueness of Stable Matchings -/

private lemma isGreedyRun_split {n : ℕ} {ω : Fin n × Fin n → ℝ} :
    ∀ {acc l₁ l₂ : List (Fin n × Fin n)}, IsGreedyRun ω acc (l₁ ++ l₂) →
      IsGreedyRun ω (l₁.reverse ++ acc) l₂
  | _, [], _, h => by simpa using h
  | _, _ :: _, _, ⟨_, hrun⟩ => by
    simpa [List.reverse_cons, List.append_assoc] using isGreedyRun_split hrun

private lemma not_mem_take_reverse_map {n : ℕ} {ω : Fin n × Fin n → ℝ}
    {f : Fin n × Fin n → Fin n} (hd : ((greedyEdgeList ω).map f).Nodup)
    {i m : ℕ} (hi : i < (greedyEdgeList ω).length) (hmi : m ≤ i) {v : Fin n}
    (hf : f ((greedyEdgeList ω)[i]) = v) :
    v ∉ ((greedyEdgeList ω).take m).reverse.map f := by
  rw [List.map_reverse, List.mem_reverse, List.mem_map]; rintro ⟨x, hx, hxf⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hjm : j < m := by rw [List.length_take] at hj; omega
  rw [List.getElem_take] at hxf
  have hji := getElem_greedyEdgeList_inj (lt_of_lt_of_le hjm hmi |>.trans hi) hi
    (eq_of_mem_nodup_map hd (List.getElem_mem _) (List.getElem_mem _) (hxf.trans hf.symm))
  omega

/-- `greedyMatchingSet ω` is a stable matching on $(K_{n,n}, \omega)$ for any edge weights
$\omega$. -/
theorem isStableMatching_greedyMatchingSet {n : ℕ} (ω : Fin n × Fin n → ℝ) :
    IsStableMatching (greedyMatchingSet ω) ω := by
  rw [isStableMatching_iff]; refine ⟨isBipartiteMatching_greedyMatchingSet ω, fun e hunstab ↦ ?_⟩
  rcases isUnstablePair_iff.mp hunstab with ⟨_, hlt_min⟩
  obtain ⟨e₁, he₁_mem, he₁_fst⟩ := List.mem_map.mp (mem_map_fst_greedyEdgeList ω e.1)
  obtain ⟨e₂, he₂_mem, he₂_snd⟩ := List.mem_map.mp (mem_map_snd_greedyEdgeList ω e.2)
  have hlp := (isBipartiteMatching_greedyMatchingSet ω).leftPartner_eq_some_iff.mpr
    (mem_greedyMatchingSet_iff.mpr (show (e.1, e₁.2) ∈ greedyEdgeList ω by
      rwa [← he₁_fst, Prod.mk.eta]))
  have hrp := (isBipartiteMatching_greedyMatchingSet ω).rightPartner_eq_some_iff.mpr
    (mem_greedyMatchingSet_iff.mpr (show (e₂.1, e.2) ∈ greedyEdgeList ω by
      rwa [← he₂_snd, Prod.mk.eta]))
  rw [leftMatchingCost_def, rightMatchingCost_def, hlp, hrp] at hlt_min; dsimp only at hlt_min
  rw [show (e.1, e₁.2) = e₁ by rw [← he₁_fst, Prod.mk.eta],
    show (e₂.1, e.2) = e₂ by rw [← he₂_snd, Prod.mk.eta], lt_min_iff, EReal.coe_lt_coe_iff,
    EReal.coe_lt_coe_iff] at hlt_min
  obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem he₁_mem
  obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem he₂_mem
  let L := greedyEdgeList ω; let m := min i₁ i₂
  have hm : m < L.length := lt_of_le_of_lt (min_le_left _ _) hi₁
  have hrun_tail := isGreedyRun_split (l₁ := L.take m) (l₂ := L[m] :: L.drop (m + 1)) (acc := [])
    (by rw [← List.drop_eq_getElem_cons hm, List.take_append_drop]
        exact (isGreedyRun_greedyEdgeList ω).2)
  simp only [List.append_nil] at hrun_tail
  have hle := le_of_greedyBetter ((pickMinEdge_mem_and_min hrun_tail.1).2 e
    (mem_residualEdges_iff.mpr
      ⟨not_mem_take_reverse_map (nodup_map_fst_greedyEdgeList ω) hi₁ (min_le_left _ _) he₁_fst,
       not_mem_take_reverse_map (nodup_map_snd_greedyEdgeList ω) hi₂ (min_le_right _ _) he₂_snd⟩))
  rcases min_choice i₁ i₂ with hm_eq | hm_eq
  · have h' : ω L[i₁] ≤ ω e := by simpa [m, hm_eq] using hle
    linarith [hlt_min.1]
  · have h' : ω L[i₂] ≤ ω e := by simpa [m, hm_eq] using hle
    linarith [hlt_min.2]

private lemma isGreedyRun_subset_of_stable {n : ℕ} {ω : Fin n × Fin n → ℝ}
    (hω : Function.Injective ω) {M : Set (Fin n × Fin n)} (hM : IsStableMatching M ω) :
    ∀ {acc es : List (Fin n × Fin n)}, IsGreedyRun ω acc es → (∀ a ∈ acc, a ∈ M) → ∀ x ∈ es, x ∈ M
  | _, [], _, _, _, hx => by cases hx
  | acc, e :: es, ⟨he_pick, hrun⟩, hacc, x, hx => by
    have he_mem_M : e ∈ M := by
      by_contra he_not
      rcases isStableMatching_iff.mp hM with ⟨hbip, hstab⟩
      obtain ⟨he_res, he_min⟩ := pickMinEdge_mem_and_min he_pick
      obtain ⟨hu_acc, hv_acc⟩ := mem_residualEdges_iff.mp he_res
      obtain ⟨v', hv'_M⟩ := leftPartner_isSome_iff_exists.mp (hM.leftPartner_isSome e.1)
      obtain ⟨u', hu'_M⟩ := rightPartner_isSome_iff_exists.mp (hM.rightPartner_isSome e.2)
      have hv'_not : v' ∉ acc.map Prod.snd := by
        rw [List.mem_map]; rintro ⟨a, ha, hs⟩
        exact hu_acc (List.mem_map.mpr
          ⟨a, ha, (isBipartiteMatching_iff.mp hbip).2 (hacc a ha) (by rwa [hs])⟩)
      have hu'_not : u' ∉ acc.map Prod.fst := by
        rw [List.mem_map]; rintro ⟨a, ha, hf⟩
        exact hv_acc (List.mem_map.mpr
          ⟨a, ha, (isBipartiteMatching_iff.mp hbip).1 (hacc a ha) (by rwa [hf])⟩)
      have hlt1 := lt_of_greedyBetter_of_injective hω
        (he_min (e.1, v') (mem_residualEdges_iff.mpr ⟨hu_acc, hv'_not⟩)) fun h ↦ he_not (h ▸ hv'_M)
      have hlt2 := lt_of_greedyBetter_of_injective hω
        (he_min (u', e.2) (mem_residualEdges_iff.mpr ⟨hu'_not, hv_acc⟩)) fun h ↦ he_not (h ▸ hu'_M)
      refine hstab e (isUnstablePair_iff.mpr ⟨he_not, ?_⟩)
      rw [leftMatchingCost_def, rightMatchingCost_def, hbip.leftPartner_eq_some_iff.mpr hv'_M,
        hbip.rightPartner_eq_some_iff.mpr hu'_M]; dsimp only
      exact lt_min (EReal.coe_lt_coe_iff.mpr hlt1) (EReal.coe_lt_coe_iff.mpr hlt2)
    exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ he_mem_M) fun hxes ↦
      isGreedyRun_subset_of_stable hω hM hrun
        (fun a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h ▸ he_mem_M) (hacc a)) x hxes

/-- For injective edge costs $\omega$, `greedyMatchingSet ω` is the unique stable matching of
$(K_{n,n}, \omega)$. -/
theorem isStableMatching_iff_eq_greedyMatchingSet {n : ℕ} {ω : Fin n × Fin n → ℝ}
    (hω : Function.Injective ω) {M : Set (Fin n × Fin n)} :
    IsStableMatching M ω ↔ M = greedyMatchingSet ω := by
  refine ⟨fun hM ↦ Set.Subset.antisymm (fun e heM ↦ ?_) (fun e heG ↦
    isGreedyRun_subset_of_stable hω hM (isGreedyRun_greedyEdgeList ω).2 (by simp) e
      (mem_greedyMatchingSet_iff.mp heG)), fun h ↦ h ▸ isStableMatching_greedyMatchingSet ω⟩
  obtain ⟨g, hg_mem, hg_fst⟩ := List.mem_map.mp (mem_map_fst_greedyEdgeList ω e.1)
  have hgM := isGreedyRun_subset_of_stable hω hM (isGreedyRun_greedyEdgeList ω).2 (by simp) g hg_mem
  have heq_snd : e.2 = g.2 := (isBipartiteMatching_iff.mp (isStableMatching_iff.mp hM).1).1 heM
    (by rwa [← hg_fst, Prod.mk.eta])
  exact Prod.ext hg_fst.symm heq_snd ▸ mem_greedyMatchingSet_iff.mpr hg_mem

/-- Existence and uniqueness of the stable matching on $(K_{n,n}, \omega)$ for injective
$\omega$. -/
theorem existsUnique_isStableMatching {n : ℕ} {ω : Fin n × Fin n → ℝ}
    (hω : Function.Injective ω) : ∃! M : Set (Fin n × Fin n), IsStableMatching M ω :=
  ⟨greedyMatchingSet ω, isStableMatching_greedyMatchingSet ω,
    fun _ hM ↦ (isStableMatching_iff_eq_greedyMatchingSet hω).mp hM⟩

/-! ### Product Measure Atomlessness and Vertex Exchangeability -/

/-- `bipartiteCostMeasure μ n` is a probability measure whenever $\mu$ is a probability measure. -/
scoped instance instIsProbabilityMeasureBipartiteCost (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (bipartiteCostMeasure μ n) := by
  rw [bipartiteCostMeasure_def]; infer_instance

private lemma map_pair_pi_eq_prod {ι : Type*} [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {i j : ι} (hij : i ≠ j) :
    (Measure.pi fun _ : ι ↦ μ).map (fun ω : ι → ℝ ↦ (ω i, ω j)) = μ.prod μ := by
  classical
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hs.prod ht)]
  have hpre : (fun ω : ι → ℝ ↦ (ω i, ω j)) ⁻¹' (s ×ˢ t) =
      Set.univ.pi (fun k : ι ↦ if k = i then s else if k = j then t else Set.univ) := by
    ext ω; simp only [mem_preimage, mem_prod, Set.mem_pi, mem_univ, forall_true_left]
    refine ⟨fun ⟨hsi, htj⟩ k ↦ ?_, fun h ↦ ⟨by simpa using h i, by simpa [hij.symm] using h j⟩⟩
    split_ifs with hki hkj; exacts [hki ▸ hsi, hkj ▸ htj, trivial]
  rw [hpre, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∏ x ∈ (Finset.univ.erase i).erase j,
      μ (if x = i then s else if x = j then t else Set.univ) = 1 :=
    Finset.prod_eq_one fun x hx ↦ by
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]
  simp [hij.symm, hrest]

/-- Under an atomless i.i.d.\ product measure `bipartiteCostMeasure μ n`, edge weights are a.e.\
injective. -/
theorem ae_injective_bipartiteCostMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (n : ℕ) :
    ∀ᵐ ω ∂bipartiteCostMeasure μ n, Function.Injective ω := by
  rw [bipartiteCostMeasure_def]
  have hpair : ∀ e₁ e₂ : Fin n × Fin n, e₁ ≠ e₂ →
      ∀ᵐ ω ∂Measure.pi (fun _ : Fin n × Fin n ↦ μ), ω e₁ ≠ ω e₂ := fun e₁ e₂ hne ↦ by
    have hdiag : (μ.prod μ) (Set.diagonal ℝ) = 0 := by
      rw [Measure.prod_apply measurableSet_diagonal]
      have hsing : ∀ x : ℝ, μ (Prod.mk x ⁻¹' Set.diagonal ℝ) = 0 := fun x ↦ by
        rw [show Prod.mk x ⁻¹' Set.diagonal ℝ = {x} by ext y; simp [eq_comm], measure_singleton]
      simp [hsing]
    rw [ae_iff, show {ω : Fin n × Fin n → ℝ | ¬ ω e₁ ≠ ω e₂} =
      (fun ω ↦ (ω e₁, ω e₂)) ⁻¹' Set.diagonal ℝ by ext ω; simp,
      ← Measure.map_apply ((measurable_pi_apply e₁).prodMk (measurable_pi_apply e₂))
        measurableSet_diagonal, map_pair_pi_eq_prod μ hne, hdiag]
  have hall : ∀ᵐ ω ∂Measure.pi (fun _ : Fin n × Fin n ↦ μ),
      ∀ e₁ e₂ : Fin n × Fin n, e₁ ≠ e₂ → ω e₁ ≠ ω e₂ := by
    rw [ae_all_iff]; intro e₁; rw [ae_all_iff]; intro e₂
    by_cases hne : e₁ = e₂
    · subst hne; simp
    · filter_upwards [hpair e₁ e₂ hne] with _ hω _ using hω
  filter_upwards [hall] with ω hω e₁ e₂ heq
  exact Classical.not_not.mp fun hne ↦ hω e₁ e₂ hne heq

private lemma greedySteps_comp_leftPerm {n : ℕ} {ω : Fin n × Fin n → ℝ}
    (hω : Function.Injective ω) (σ : Equiv.Perm (Fin n)) :
    ∀ (k : ℕ) (acc : List (Fin n × Fin n)), acc.length + k ≤ n →
      greedySteps (ω ∘ Prod.map σ id) k (acc.map (Prod.map σ.symm id)) =
        (greedySteps ω k acc).map (Prod.map σ.symm id)
  | 0, _, _ => by simp [List.map_reverse]
  | k + 1, acc, hk => by
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp
      (mt (pickMinEdge_eq_none_iff (ω := ω)).mp (residualEdges_ne_nil (acc := acc) (by omega)))
    obtain ⟨hm_res, hm_min⟩ := pickMinEdge_mem_and_min hm
    have hmem_iff : ∀ x : Fin n × Fin n,
        x ∈ residualEdges (acc.map (Prod.map σ.symm id)) ↔ Prod.map σ id x ∈ residualEdges acc := by
      intro x; rw [mem_residualEdges_iff, mem_residualEdges_iff, List.map_map, List.map_map]
      change (x.1 ∉ acc.map (⇑σ.symm ∘ Prod.fst) ∧ x.2 ∉ acc.map Prod.snd) ↔ _
      rw [← List.map_map]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (by simpa using List.mem_map_of_mem (f := σ.symm) h), h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 ?_, h2⟩⟩
      obtain ⟨u, hu, heq⟩ := List.mem_map.mp h
      simpa [(show σ x.1 = u by simpa using (congrArg σ heq).symm)] using hu
    have hm_inv : Prod.map (⇑σ) (id : Fin n → Fin n) (Prod.map (⇑σ.symm) id m) = m := by
      rcases m with ⟨_, _⟩; simp
    have hpick' : pickMinEdge (ω ∘ Prod.map σ id) (residualEdges (acc.map (Prod.map σ.symm id))) =
        some (Prod.map σ.symm id m) := pickMinEdge_eq_some_iff.mpr
      ⟨(hmem_iff _).mpr (hm_inv.symm ▸ hm_res), fun x hx ↦ by
        have hle' : (ω ∘ Prod.map σ id) (Prod.map σ.symm id m) ≤ (ω ∘ Prod.map σ id) x := by
          dsimp only [Function.comp_apply]; rw [hm_inv]
          exact le_of_greedyBetter (hm_min _ ((hmem_iff x).mp hx))
        exact greedyBetter_eq_true_iff.mpr ((lt_or_eq_of_le hle').imp id fun heq' ↦
          ⟨heq', (hω.comp (σ.injective.prodMap Function.injective_id)) heq' ▸ le_rfl⟩)⟩
    rw [greedySteps_succ, greedySteps_succ, hm, hpick']; dsimp only
    exact greedySteps_comp_leftPerm hω σ k (m :: acc) (by simp; omega)

private lemma matchingCost_comp_leftPerm_of_injective {n : ℕ} {ω : Fin n × Fin n → ℝ}
    (hω : Function.Injective ω) (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    matchingCost (ω ∘ Prod.map σ id) v = matchingCost ω (σ v) := by
  have hlist : greedyEdgeList (ω ∘ Prod.map σ id) =
      (greedyEdgeList ω).map (Prod.map σ.symm id) := by
    rw [greedyEdgeList_def, greedyEdgeList_def]; exact greedySteps_comp_leftPerm hω σ n [] (by simp)
  obtain ⟨e, he_mem, he_fst⟩ := List.mem_map.mp (mem_map_fst_greedyEdgeList ω (σ v))
  have hm1 := matchingCost_eq_of_mem (hlist ▸ List.mem_map_of_mem (f := Prod.map σ.symm id) he_mem)
  have hm2 := matchingCost_eq_of_mem he_mem
  have hfst' : (Prod.map σ.symm id e).1 = v := by simp [he_fst]
  rw [hfst'] at hm1; rw [he_fst] at hm2; rw [hm1, hm2]; rcases e with ⟨_, _⟩; simp

private def leftSwapEquiv {n : ℕ} (u v : Fin n) : (Fin n × Fin n → ℝ) ≃ᵐ (Fin n × Fin n → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ)
    (Equiv.prodCongr (Equiv.swap u v) (Equiv.refl (Fin n)))).symm

private lemma measurePreserving_leftSwap (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}
    (u v : Fin n) :
    MeasurePreserving (leftSwapEquiv u v) (bipartiteCostMeasure μ n)
      (bipartiteCostMeasure μ n) := by
  rw [bipartiteCostMeasure_def]
  exact (measurePreserving_piCongrLeft (fun _ : Fin n × Fin n ↦ μ) _).symm

private lemma matchingCost_leftSwap_ae (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {n : ℕ} (u v : Fin n) :
    (fun ω ↦ matchingCost (leftSwapEquiv u v ω) u) =ᵐ[bipartiteCostMeasure μ n]
      (fun ω ↦ matchingCost ω v) := by
  filter_upwards [ae_injective_bipartiteCostMeasure μ n] with ω hω
  have happly : leftSwapEquiv u v ω = ω ∘ Prod.map (Equiv.swap u v) id := by ext ⟨_, _⟩; rfl
  rw [happly, matchingCost_comp_leftPerm_of_injective hω (Equiv.swap u v) u, Equiv.swap_apply_left]

/-- Under an atomless i.i.d.\ product measure `bipartiteCostMeasure μ n`, $c(v)$ has the same
distribution for all $v \in V_n$. -/
theorem map_matchingCost_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {n : ℕ} (v₁ v₂ : Fin n) :
    (bipartiteCostMeasure μ n).map (fun ω ↦ matchingCost ω v₁) =
      (bipartiteCostMeasure μ n).map (fun ω ↦ matchingCost ω v₂) := by
  calc (bipartiteCostMeasure μ n).map (fun ω ↦ matchingCost ω v₁)
    _ = ((bipartiteCostMeasure μ n).map (leftSwapEquiv v₁ v₂)).map (fun ω ↦ matchingCost ω v₁) := by
        rw [(measurePreserving_leftSwap μ v₁ v₂).map_eq]
    _ = (bipartiteCostMeasure μ n).map (fun ω ↦ matchingCost (leftSwapEquiv v₁ v₂ ω) v₁) :=
        Measure.map_map (measurable_matchingCost v₁) (leftSwapEquiv v₁ v₂).measurable
    _ = (bipartiteCostMeasure μ n).map (fun ω ↦ matchingCost ω v₂) :=
        Measure.map_congr (matchingCost_leftSwap_ae μ v₁ v₂)

private lemma integrable_comp_matchingCost_of_sortedMatchedCost (μ : Measure ℝ)
    {n : ℕ} (v : Fin n) {g : ℝ → ℝ}
    (hg : ∀ k ∈ Finset.Icc 1 n,
      Integrable (fun ω ↦ g (sortedMatchedCost ω k)) (bipartiteCostMeasure μ n)) :
    Integrable (fun ω ↦ g (matchingCost ω v)) (bipartiteCostMeasure μ n) := by
  let E : ℕ → Set (Fin n × Fin n → ℝ) := fun k ↦
    {ω | k - 1 < (greedyEdgeList ω).length ∧ ((greedyEdgeList ω).getD (k - 1) (v, v)).1 = v}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦ by
    let p : List (Fin n × Fin n) → Bool := fun l ↦
      decide (k - 1 < l.length ∧ (l.getD (k - 1) (v, v)).1 = v)
    convert (Measurable.of_discrete (f := p)).comp measurable_greedyEdgeList
      (measurableSet_singleton true) using 1; ext ω; simp [E, p]
  refine (integrable_finsetSum _ fun k hk ↦ (hg k hk).indicator (hE_meas k)).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  obtain ⟨e, he_mem, he_fst⟩ := List.mem_map.mp (mem_map_fst_greedyEdgeList ω v)
  obtain ⟨i, hi, he_get⟩ := List.getElem_of_mem he_mem
  have hi_n : i < n := by rwa [length_greedyEdgeList] at hi
  dsimp only; rw [Finset.sum_eq_single (i + 1)]
  · have hmemE : ω ∈ E (i + 1) := ⟨hi, by
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he_get, he_fst]⟩
    rw [Set.indicator_of_mem hmemE, sortedMatchedCost_eq_getElem ω (by omega) (by omega)]
    have hm := matchingCost_eq_of_mem he_mem; rw [he_fst, ← he_get] at hm
    simpa using (congrArg g hm).symm
  · intro k hk hne; rw [Finset.mem_Icc] at hk
    refine Set.indicator_of_notMem (fun hmemE ↦ hne ?_) _
    rcases hmemE with ⟨hlt, hget⟩; rw [List.getD_eq_getElem _ _ hlt] at hget
    have hji := getElem_greedyEdgeList_inj hlt hi (eq_of_mem_nodup_map
      (nodup_map_fst_greedyEdgeList ω) (List.getElem_mem _) (List.getElem_mem _)
      (hget.trans (he_get.symm ▸ he_fst).symm))
    omega
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

/-- Under atomless i.i.d.\ edge costs, $n\,\mathbb{E}[g(c(v))] = \sum_{k=1}^n \mathbb{E}[g(Y_k)]$
whenever each $g(Y_k)$ ($1 \le k \le n$) is integrable. -/
theorem mul_integral_comp_matchingCost_eq_sum (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {n : ℕ} (v : Fin n) (g : ℝ → ℝ)
    (hg : ∀ k ∈ Finset.Icc 1 n,
      Integrable (fun ω ↦ g (sortedMatchedCost ω k)) (bipartiteCostMeasure μ n)) :
    (n : ℝ) * ∫ ω, g (matchingCost ω v) ∂bipartiteCostMeasure μ n =
      ∑ k ∈ Finset.Icc 1 n, ∫ ω, g (sortedMatchedCost ω k) ∂bipartiteCostMeasure μ n := by
  let P := bipartiteCostMeasure μ n
  have heq_int : ∀ u : Fin n, ∫ ω, g (matchingCost ω u) ∂P = ∫ ω, g (matchingCost ω v) ∂P :=
    fun u ↦ by
      rw [← (measurePreserving_leftSwap μ u v).integral_comp' (fun ω ↦ g (matchingCost ω u))]
      exact integral_congr_ae ((matchingCost_leftSwap_ae μ u v).mono fun _ h ↦ congrArg g h)
  calc (n : ℝ) * ∫ ω, g (matchingCost ω v) ∂P
    _ = ∑ u : Fin n, ∫ ω, g (matchingCost ω u) ∂P := by simp [heq_int]
    _ = ∫ ω, (∑ u : Fin n, g (matchingCost ω u)) ∂P := (integral_finsetSum _ fun u _ ↦
        integrable_comp_matchingCost_of_sortedMatchedCost μ u hg).symm
    _ = ∫ ω, (∑ k ∈ Finset.Icc 1 n, g (sortedMatchedCost ω k)) ∂P := by
        simp_rw [sum_comp_matchingCost_eq_sum_sortedMatchedCost]
    _ = ∑ k ∈ Finset.Icc 1 n, ∫ ω, g (sortedMatchedCost ω k) ∂P := integral_finsetSum _ hg

/-- Under atomless i.i.d.\ edge costs, $n\,\mathbb{E}[c(v)] = \mathbb{E}[C_{n,n}]$ whenever $c(v)$
is integrable. -/
theorem mul_integral_matchingCost_eq_integral_totalMatchingCost (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {n : ℕ} (v : Fin n)
    (hint : Integrable (fun ω ↦ matchingCost ω v) (bipartiteCostMeasure μ n)) :
    (n : ℝ) * ∫ ω, matchingCost ω v ∂bipartiteCostMeasure μ n =
      ∫ ω, totalMatchingCost ω ∂bipartiteCostMeasure μ n := by
  let P := bipartiteCostMeasure μ n
  have hint_u : ∀ u : Fin n, Integrable (fun ω ↦ matchingCost ω u) P := fun u ↦
    (((measurePreserving_leftSwap μ v u).integrable_comp_emb
      (leftSwapEquiv v u).measurableEmbedding).mpr hint).congr (matchingCost_leftSwap_ae μ v u)
  have heq_int : ∀ u : Fin n, ∫ ω, matchingCost ω u ∂P = ∫ ω, matchingCost ω v ∂P := fun u ↦ by
    rw [← (measurePreserving_leftSwap μ u v).integral_comp' (fun ω ↦ matchingCost ω u)]
    exact integral_congr_ae (matchingCost_leftSwap_ae μ u v)
  calc (n : ℝ) * ∫ ω, matchingCost ω v ∂P
    _ = ∑ u : Fin n, ∫ ω, matchingCost ω u ∂P := by simp [heq_int]
    _ = ∫ ω, (∑ u : Fin n, matchingCost ω u) ∂P := (integral_finsetSum _ fun u _ ↦ hint_u u).symm
    _ = ∫ ω, totalMatchingCost ω ∂P := by simp_rw [← totalMatchingCost_eq_sum_matchingCost]

/-- Under atomless i.i.d.\ edge costs, $n\,\mathbb{P}(c(v) \in B) = \sum_{k=1}^n
\mathbb{P}(Y_k \in B)$ for any measurable set $B \subseteq \mathbb{R}$. -/
theorem mul_measureReal_matchingCost_mem_eq_sum (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {n : ℕ} (v : Fin n) {B : Set ℝ} (hB : MeasurableSet B) :
    (n : ℝ) * (bipartiteCostMeasure μ n).real {ω | matchingCost ω v ∈ B} =
      ∑ k ∈ Finset.Icc 1 n,
        (bipartiteCostMeasure μ n).real {ω | sortedMatchedCost ω k ∈ B} := by
  let g : ℝ → ℝ := B.indicator 1
  have hg_int : ∀ k ∈ Finset.Icc 1 n,
      Integrable (fun ω ↦ g (sortedMatchedCost ω k)) (bipartiteCostMeasure μ n) := fun k _ ↦
    Integrable.of_bound
      ((measurable_const.indicator hB).comp (measurable_sortedMatchedCost k)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ by
        by_cases h : sortedMatchedCost ω k ∈ B <;> simp [g, h])
  have hmain := mul_integral_comp_matchingCost_eq_sum μ v g hg_int
  have hind : ∀ X : (Fin n × Fin n → ℝ) → ℝ, Measurable X →
      ∫ ω, g (X ω) ∂bipartiteCostMeasure μ n = (bipartiteCostMeasure μ n).real {ω | X ω ∈ B} :=
    fun X hX ↦ by
      rw [show (fun ω ↦ g (X ω)) = (X ⁻¹' B).indicator 1 by
        ext ω; by_cases h : X ω ∈ B <;> simp [g, h], integral_indicator_one (hB.preimage hX)]
      rfl
  rw [hind _ (measurable_matchingCost v)] at hmain
  simpa only [hind _ (measurable_sortedMatchedCost _)] using hmain

/-! ### Typical Limit Law $W$ and Fractional Moment Formula -/

private lemma measurable_typicalLimitDensity :
    Measurable (fun x : ℝ ↦ if 0 ≤ x then ENNReal.ofReal ((1 + x) ^ (-2 : ℝ)) else 0) :=
  Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private lemma typicalLimitMeasure_Iio_zero : typicalLimitMeasure (Iio 0) = 0 := by
  rw [typicalLimitMeasure_def, withDensity_apply _ measurableSet_Iio]
  exact setLIntegral_eq_zero measurableSet_Iio fun x hx ↦ by simp [not_le.mpr hx]

private lemma typicalLimitMeasure_Ici_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    typicalLimitMeasure (Ici x) = ENNReal.ofReal (1 / (1 + x)) := by
  rw [typicalLimitMeasure_def, withDensity_apply _ measurableSet_Ici,
    ← restrict_Ioi_eq_restrict_Ici]
  have hcongr : ∫⁻ y in Ioi x, (if 0 ≤ y then ENNReal.ofReal ((1 + y) ^ (-2 : ℝ)) else 0) =
      ∫⁻ y in Ioi x, ENNReal.ofReal ((1 + y) ^ (-2 : ℝ)) :=
    setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by simp [hx.trans (mem_Ioi.mp hy).le]
  rw [hcongr]
  have hint : IntegrableOn (fun y : ℝ ↦ (1 + y) ^ (-2 : ℝ)) (Ioi x) := by
    simpa [add_comm] using
      integrableOn_add_rpow_Ioi_of_lt (a := -2) (c := x) (m := 1) (by norm_num) (by linarith)
  have hderiv : ∀ y ∈ Ici x, HasDerivAt (fun t : ℝ ↦ -(1 + t)⁻¹) ((1 + y) ^ (-2 : ℝ)) y :=
    fun y hy ↦ by
      have hpos : 0 < 1 + y := by linarith [mem_Ici.mp hy]
      have hd := (((hasDerivAt_id y).const_add 1).inv hpos.ne').neg
      have heq_d : -(-1 / (1 + id y) ^ 2) = (1 + y) ^ (-2 : ℝ) := by
        rw [id_eq, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
          Real.rpow_natCast]; ring
      exact heq_d ▸ hd
  have htend : Tendsto (fun t : ℝ ↦ -(1 + t)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop (tendsto_id (α := ℝ)))).neg
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi x)] fun y : ℝ ↦ (1 + y) ^ (-2 : ℝ) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
      Real.rpow_nonneg (by linarith [mem_Ioi.mp hy]) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend, sub_neg_eq_add, zero_add, one_div]

/-- `typicalLimitMeasure` is a probability measure on $\mathbb{R}$. -/
scoped instance instIsProbabilityMeasureTypicalLimit :
    IsProbabilityMeasure typicalLimitMeasure := ⟨by
  rw [← Iio_union_Ici (a := (0 : ℝ)),
    measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_le.mpr h1) h2) measurableSet_Ici,
    typicalLimitMeasure_Iio_zero, typicalLimitMeasure_Ici_of_nonneg le_rfl]; norm_num⟩

/-- `typicalLimitMeasure` assigns measure zero to singletons. -/
scoped instance instNullSingletonClassTypicalLimit :
    NullSingletonClass typicalLimitMeasure := ⟨fun x ↦ by
  rw [typicalLimitMeasure_def, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_singleton', lintegral_zero_measure]⟩

/-- The identity random variable under `typicalLimitMeasure` satisfies `HasTypicalLimitLaw`. -/
theorem hasTypicalLimitLaw_id : HasTypicalLimitLaw (id : ℝ → ℝ) typicalLimitMeasure := by
  rw [hasTypicalLimitLaw_iff]; refine ⟨measurable_id.aemeasurable, ?_, fun x hx ↦ ?_⟩
  · rw [ae_iff, show {y : ℝ | ¬ 0 ≤ id y} = Iio 0 by ext y; simp, typicalLimitMeasure_Iio_zero]
  · change typicalLimitMeasure.real (Ici x) = 1 / (1 + x)
    rw [Measure.real, typicalLimitMeasure_Ici_of_nonneg hx, ENNReal.toReal_ofReal (by positivity)]

/-- Any random variable $W$ satisfying `HasTypicalLimitLaw W P'` under a probability measure $P'$
has law `P'.map W = typicalLimitMeasure`. -/
theorem HasTypicalLimitLaw.map_eq {Ω' : Type*} [MeasurableSpace Ω'] {W : Ω' → ℝ}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (hW : HasTypicalLimitLaw W P') :
    P'.map W = typicalLimitMeasure := by
  rcases hasTypicalLimitLaw_iff.mp hW with ⟨hm, hnn, htail⟩
  refine (typicalLimitMeasure.ext_of_Ici (P'.map W) fun x ↦ ?_).symm
  rw [Measure.map_apply_of_aemeasurable hm measurableSet_Ici]
  rcases le_or_gt 0 x with hx | hx
  · change typicalLimitMeasure (Ici x) = P' {ω' | x ≤ W ω'}
    rw [typicalLimitMeasure_Ici_of_nonneg hx, ← htail x hx, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top P' _)]
  · have htl : typicalLimitMeasure (Ici x) = 1 := le_antisymm prob_le_one <|
      (by rw [typicalLimitMeasure_Ici_of_nonneg le_rfl]; norm_num :
        (1 : ℝ≥0∞) = typicalLimitMeasure (Ici 0)).trans_le (measure_mono (Ici_subset_Ici.mpr hx.le))
    have hp : P' (W ⁻¹' Ici x) = 1 := measure_univ (μ := P') ▸
      measure_congr (ae_eq_univ.mpr (by filter_upwards [hnn] with _ h using hx.le.trans h))
    rw [htl, hp]

private lemma typicalLimitDensity_smul_rpow_eq {a : ℝ} (ha : 0 < a) :
    (fun y : ℝ ↦ (if 0 ≤ y then ENNReal.ofReal ((1 + y) ^ (-2 : ℝ)) else 0).toReal • y ^ a) =
      (Ioi (0 : ℝ)).indicator (fun y ↦
        y ^ ((a + 1) - 1) * (1 + y) ^ (-((a + 1) + (1 - a)))) := by
  ext y; by_cases hy : 0 < y
  · simp only [Set.indicator_of_mem (mem_Ioi.mpr hy), hy.le, ↓reduceIte, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) _)]; ring_nf
  · simp only [mem_Ioi, hy, not_false_eq_true, Set.indicator_of_notMem, smul_eq_mul]
    rcases lt_or_eq_of_le (not_lt.mp hy) with hlt | rfl
    · simp [not_le.mpr hlt]
    · simp [Real.zero_rpow ha.ne']

/-- For $0 < p < d$, $W^{p/d}$ is integrable under any probability space realizing
`HasTypicalLimitLaw W P'`. -/
theorem HasTypicalLimitLaw.integrable_rpow {Ω' : Type*} [MeasurableSpace Ω'] {W : Ω' → ℝ}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (hW : HasTypicalLimitLaw W P') {p d : ℝ}
    (hp : 0 < p) (hpd : p < d) : Integrable (fun ω' ↦ (W ω') ^ (p / d)) P' := by
  have hd : 0 < d := hp.trans hpd
  have htyp : Integrable (fun y : ℝ ↦ y ^ (p / d)) typicalLimitMeasure := by
    rw [typicalLimitMeasure_def, integrable_withDensity_iff measurable_typicalLimitDensity
      (Filter.Eventually.of_forall fun x ↦ by split_ifs <;> simp),
      show (fun x : ℝ ↦ x ^ (p / d) *
        (if 0 ≤ x then ENNReal.ofReal ((1 + x) ^ (-2 : ℝ)) else 0).toReal) = fun y ↦
        (if 0 ≤ y then ENNReal.ofReal ((1 + y) ^ (-2 : ℝ)) else 0).toReal • y ^ (p / d) by
        ext x; simp [mul_comm],
      typicalLimitDensity_smul_rpow_eq (div_pos hp hd), integrable_indicator_iff measurableSet_Ioi]
    exact (TauCeti.integrableOn_rpow_mul_one_add_rpow_iff (by positivity)).mpr
      (sub_pos.mpr ((div_lt_one hd).mpr hpd))
  rw [← hW.map_eq] at htyp
  exact (integrable_map_measure
    (Measurable.pow_const measurable_id (p / d)).aestronglyMeasurable
    (hasTypicalLimitLaw_iff.mp hW).1).mp htyp

/-- Fractional moment formula: for $0 < p < d$,
$\mathbb{E}[W^{p/d}] = \frac{p \pi}{d \sin(p \pi / d)}$. -/
theorem HasTypicalLimitLaw.integral_rpow {Ω' : Type*} [MeasurableSpace Ω'] {W : Ω' → ℝ}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (hW : HasTypicalLimitLaw W P') {p d : ℝ}
    (hp : 0 < p) (hpd : p < d) :
    ∫ ω', (W ω') ^ (p / d) ∂P' = p * Real.pi / (d * Real.sin (p * Real.pi / d)) := by
  have hd : 0 < d := hp.trans hpd
  have ha : 0 < p / d := div_pos hp hd
  have hmap : ∫ y, y ^ (p / d) ∂(P'.map W) = ∫ ω', (W ω') ^ (p / d) ∂P' :=
    integral_map (hasTypicalLimitLaw_iff.mp hW).1
      (Measurable.pow_const measurable_id (p / d)).aestronglyMeasurable
  rw [← hmap, hW.map_eq, typicalLimitMeasure_def,
    integral_withDensity_eq_integral_toReal_smul measurable_typicalLimitDensity
      (Filter.Eventually.of_forall fun x ↦ by split_ifs <;> simp),
    typicalLimitDensity_smul_rpow_eq ha, integral_indicator measurableSet_Ioi,
    TauCeti.integral_rpow_mul_one_add_rpow (by positivity) (sub_pos.mpr ((div_lt_one hd).mpr hpd))]
  change Real.Gamma (p / d + 1) * Real.Gamma (1 - p / d) / Real.Gamma ((p / d + 1) + (1 - p / d)) =
    p * Real.pi / (d * Real.sin (p * Real.pi / d))
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [show (p / d + 1) + (1 - p / d) = 2 by ring, hG2, div_one, Real.Gamma_add_one ha.ne',
    mul_assoc, Real.Gamma_mul_Gamma_one_sub (p / d), show Real.pi * (p / d) = p * Real.pi / d by
      ring]
  field_simp [hd.ne']

end Papers.arxiv_2510_22701
