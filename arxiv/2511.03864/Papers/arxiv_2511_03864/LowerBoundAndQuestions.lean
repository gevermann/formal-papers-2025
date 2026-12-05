module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Martin Milanič, Paweł Rzążewski,
   "Induced matching treewidth and tree-independence number, revisited", arXiv:2511.03864 (v1),
   https://arxiv.org/abs/2511.03864v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.GraphMinor.TreeIndependence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exponential Lower Bound in `t` and Open Questions on Induced Matching Treewidth

This module formalizes the concluding section of Alon, Milanič, and Rzążewski
(`arXiv:2511.03864v1`), establishing that tree-independence number on `K_{t, t}`-free graphs
cannot be bounded from above by any polynomial in both induced matching treewidth and `t`,
together with the accompanying sharpness remarks for matching and independent-set extraction and
connections to the open polynomial boundedness conjectures.

1. **Induced matching graph `t K₂` (`matchingGraph`)**: disjoint union of `t` edges, equivalence
   of `(matchingGraph t)`-freeness with absence of `t`-edge induced matchings, and the upper
   bound `G.inducedMatchingTreewidth < t` on finite `(matchingGraph t)`-free graphs (`t ≥ 1`).
2. **Probabilistic bipartite construction (`randomBipartiteSide`, `bipartiteOfEdges`)**:
   counting cylinder events in `Finset (Fin n × Fin n)` of cardinality `2 ^ (n * n - k)` to
   bound the numbers of bipartite graphs with sides of size `n = ⌊2 ^ (t / 3)⌋₊` containing an
   induced `K_{t, t}`, an edgeless `t × t` cross-pair, or an induced `t K₂`, proving existence
   of a bipartite `K_{t, t}`-free and `t K₂`-free expander for all `t ≥ 21`.
3. **Separator exclusion and exponential `treeIndepNum` lower bound**: ruling out disconnected
   partitions of `Sᶜ` with parts of size `≥ 2 * t` when `S.ncard < n - 2 * t`, deducing absence
   of small half-balanced separators, bounding bag independence on bipartite graphs, and proving
   existence of `K_{t, t}`-free, `t K₂`-free graphs with `treeIndepNum ≥ c₁ * 2 ^ (c₂ * t)` for
   all `t ≥ 1` (hence ruling out any two-parameter polynomial upper bound in `μ` and `t`), as
   well as the exponential sharpness remarks for induced-matching and independent-set extraction.
4. **Open questions and conditional consequences**: connecting `matchingGraph`, `bipartiteOfEdges`,
   and the exponential lower bound to `SimpleGraph.InducedMatchingTreewidthPolyBicliqueConjecture`,
   `SimpleGraph.InducedMatchingTreewidthBicliqueNumPolyConjecture`,
   `SimpleGraph.inducedMatchingTreewidthPolyBicliqueConjecture_iff_bicliqueNumPoly`, and
   `SimpleGraph.InducedMatchingTreewidthPolyChiBoundedConjecture`.

## Main declarations

* `Papers.arxiv_2511_03864.matchingGraph`,
  `Papers.arxiv_2511_03864.isInducedSubgraphFree_matchingGraph_iff`,
  `Papers.arxiv_2511_03864.inducedMatchingTreewidth_lt_of_isInducedSubgraphFree_matchingGraph`.
* `Papers.arxiv_2511_03864.randomBipartiteSide`,
  `Papers.arxiv_2511_03864.bipartiteOfEdges`,
  `Papers.arxiv_2511_03864.natCard_not_bicliqueFree_bipartiteOfEdges_le`,
  `Papers.arxiv_2511_03864.natCard_exists_disjoint_biclique_bipartiteOfEdges_le`,
  `Papers.arxiv_2511_03864.natCard_not_matchingFree_bipartiteOfEdges_le`,
  `Papers.arxiv_2511_03864.exists_good_bipartiteOfEdges`.
* `Papers.arxiv_2511_03864.not_exists_disjoint_partition_compl_of_bipartite_expander`,
  `Papers.arxiv_2511_03864.not_isHalfBalancedSeparator_bipartiteOfEdges_of_ncard_lt`,
  `Papers.arxiv_2511_03864.sub_div_two_le_treeIndepNum_bipartiteOfEdges`,
  `Papers.arxiv_2511_03864.exists_bipartite_bicliqueFree_matchingFree_treeIndepNum_ge`,
  `Papers.arxiv_2511_03864.exists_bicliqueFree_matchingFree_exp_treeIndepNum`,
  `Papers.arxiv_2511_03864.not_exists_two_var_poly_treeIndepNum_bound`.
* `Papers.arxiv_2511_03864.not_exists_two_var_poly_matching_extraction_bound`,
  `Papers.arxiv_2511_03864.exists_bicliqueFree_pair_indepSets_no_common_indepSet`,
  `Papers.arxiv_2511_03864.exists_poly_eval_ge_exp_of_polyBicliqueConjecture`,
  `Papers.arxiv_2511_03864.exists_poly_bicliqueNum_bound_on_matchingFree_of_conjecture`,
  `Papers.arxiv_2511_03864.exists_poly_chiBounded_on_matchingFree_of_conjecture`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.03864v1`,
lines 263–321):

* Preliminary `t K₂`-free observation (line 266) — `matchingGraph`,
  `isInducedSubgraphFree_matchingGraph_iff`,
  `inducedMatchingTreewidth_lt_of_isInducedSubgraphFree_matchingGraph`.
* `\label{lem:nopoly}` and two-parameter non-polynomiality (lines 265, 268–296) —
  `randomBipartiteSide`, `bipartiteOfEdges`, `exists_good_bipartiteOfEdges`,
  `not_exists_disjoint_partition_compl_of_bipartite_expander`,
  `not_isHalfBalancedSeparator_bipartiteOfEdges_of_ncard_lt`,
  `sub_div_two_le_treeIndepNum_bipartiteOfEdges`,
  `exists_bipartite_bicliqueFree_matchingFree_treeIndepNum_ge`,
  `exists_bicliqueFree_matchingFree_exp_treeIndepNum`,
  `not_exists_two_var_poly_treeIndepNum_bound`.
* Sharpness remarks on `M(s, t)` and `N(s, s, 2)` (line 298) —
  `not_exists_two_var_poly_matching_extraction_bound`,
  `exists_bicliqueFree_pair_indepSets_no_common_indepSet`.
* `\label{question2}`, unnumbered biclique-number question and equivalence, and
  `\label{question3}` (lines 300–320) —
  `SimpleGraph.InducedMatchingTreewidthPolyBicliqueConjecture`,
  `SimpleGraph.InducedMatchingTreewidthBicliqueNumPolyConjecture`,
  `SimpleGraph.inducedMatchingTreewidthPolyBicliqueConjecture_iff_bicliqueNumPoly`,
  `SimpleGraph.InducedMatchingTreewidthPolyChiBoundedConjecture`, together with
  `exists_poly_eval_ge_exp_of_polyBicliqueConjecture`,
  `exists_poly_bicliqueNum_bound_on_matchingFree_of_conjecture`,
  `exists_poly_chiBounded_on_matchingFree_of_conjecture`, and
  `chromaticNumber_toNat_bipartiteOfEdges_le_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03864

open Finset SimpleGraph

/-! ### 1. Induced Matching Graph `t K₂` and Induced Matching Treewidth Bound -/

section MatchingGraph

/-- The *`t`-edge matching graph* `t K₂`, modeled on `Σ _ : Fin t, Fin 2` as the disjoint union
of `t` copies of the complete graph `⊤ : SimpleGraph (Fin 2)`. -/
def matchingGraph (t : ℕ) : SimpleGraph (Σ _ : Fin t, Fin 2) :=
  SimpleGraph.disjointUnion fun _ : Fin t ↦ (⊤ : SimpleGraph (Fin 2))

/-- Definitional expansion of `matchingGraph`. -/
lemma matchingGraph_def (t : ℕ) :
    matchingGraph t = SimpleGraph.disjointUnion fun _ : Fin t ↦ (⊤ : SimpleGraph (Fin 2)) := by
  rfl

/-- Two vertices of `matchingGraph t` are adjacent iff they lie in the same `Fin t` component and
have distinct `Fin 2` endpoints. -/
@[simp]
theorem matchingGraph_adj (t : ℕ) (x y : Σ _ : Fin t, Fin 2) :
    (matchingGraph t).Adj x y ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := by
  rcases x with ⟨i, a⟩
  rcases y with ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    simp [matchingGraph_def]
  · simp only [hij, false_and, iff_false]
    exact SimpleGraph.not_disjointUnion_adj_of_ne _ hij

/-- A simple graph `G` is `(matchingGraph t)`-free as an induced subgraph if and only if `G` has
no induced matching of cardinality `t`. -/
theorem isInducedSubgraphFree_matchingGraph_iff {V : Type*} {G : SimpleGraph V} {t : ℕ} :
    G.IsInducedSubgraphFree (matchingGraph t) ↔
      ¬ ∃ M : Finset (Sym2 V), #M = t ∧ G.IsInducedMatching (M : Set (Sym2 V)) := by
  rw [matchingGraph_def]
  exact SimpleGraph.isInducedSubgraphFree_disjointUnion_top_fin_two_iff

/-- Every finite `(matchingGraph t)`-free graph (`1 ≤ t`) has induced matching treewidth strictly
less than `t`. -/
theorem inducedMatchingTreewidth_lt_of_isInducedSubgraphFree_matchingGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) (hfree : G.IsInducedSubgraphFree (matchingGraph t)) :
    G.inducedMatchingTreewidth < t := by
  rw [matchingGraph_def] at hfree
  exact SimpleGraph.inducedMatchingTreewidth_lt_of_isInducedSubgraphFree_matching ht hfree

end MatchingGraph

/-! ### 2. Bipartite Side Parameter `⌊2 ^ (t / 3)⌋₊` and Arithmetic Bounds -/

section SideBounds

/-- Side cardinality `⌊(2 : ℝ) ^ ((t : ℝ) / 3)⌋₊` of the random balanced bipartite graph used in
the exponential lower-bound construction. -/
noncomputable def randomBipartiteSide (t : ℕ) : ℕ :=
  ⌊(2 : ℝ) ^ ((t : ℝ) / 3)⌋₊

/-- Definitional expansion of `randomBipartiteSide`. -/
lemma randomBipartiteSide_def (t : ℕ) :
    randomBipartiteSide t = ⌊(2 : ℝ) ^ ((t : ℝ) / 3)⌋₊ := by
  rfl

/-- For every `t : ℕ`, `(randomBipartiteSide t) ^ 3 ≤ 2 ^ t`. -/
theorem randomBipartiteSide_pow_three_le (t : ℕ) :
    (randomBipartiteSide t) ^ 3 ≤ 2 ^ t := by
  have hle : (randomBipartiteSide t : ℝ) ≤ (2 : ℝ) ^ ((t : ℝ) / 3) := by
    rw [randomBipartiteSide_def]
    exact Nat.floor_le (by positivity)
  have hpow : ((randomBipartiteSide t : ℝ)) ^ (3 : ℕ) ≤
      ((2 : ℝ) ^ ((t : ℝ) / 3)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hle 3
  have hrhs : ((2 : ℝ) ^ ((t : ℝ) / 3)) ^ (3 : ℕ) = ((2 ^ t : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((t : ℝ) / 3)) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : (t : ℝ) / 3 * (3 : ℕ) = (t : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have hcast : (((randomBipartiteSide t) ^ 3 : ℕ) : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := by
    simpa [Nat.cast_pow, hrhs] using hpow
  exact_mod_cast hcast

/-- Integer power lower bound `2 ^ (t / 3) ≤ randomBipartiteSide t`. -/
theorem two_pow_div_three_le_randomBipartiteSide (t : ℕ) :
    2 ^ (t / 3) ≤ randomBipartiteSide t := by
  rw [randomBipartiteSide_def]
  apply Nat.le_floor
  have hdiv_real : ((t / 3 : ℕ) : ℝ) ≤ (t : ℝ) / 3 := by
    have hcast : (3 : ℝ) * ((t / 3 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.mul_div_le t 3
    linarith
  calc
    ((2 ^ (t / 3) : ℕ) : ℝ) = (2 : ℝ) ^ ((t / 3 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ ((t : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv_real

private lemma six_mul_succ_add_five_le_two_pow {m : ℕ} (hm : 6 ≤ m) :
    6 * (m + 1) + 5 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk_pow : 6 ≤ 2 ^ k := by omega
    calc
      6 * (k + 1 + 1) + 5 = (6 * (k + 1) + 5) + 6 := by ring
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih hk_pow
      _ = 2 ^ (k + 1) := by ring

/-- For every `t ≥ 21`, `4 * t + 1 ≤ randomBipartiteSide t`. -/
theorem four_mul_add_one_le_randomBipartiteSide {t : ℕ} (ht : 21 ≤ t) :
    4 * t + 1 ≤ randomBipartiteSide t := by
  set q := t / 3
  have hm := six_mul_succ_add_five_le_two_pow (m := q - 1) (by omega)
  have h2q : 2 ^ q = 2 * 2 ^ (q - 1) := by
    conv_lhs => rw [show q = (q - 1) + 1 by omega]
    ring
  have hlin : 4 * t + 1 ≤ 2 ^ q := by omega
  exact hlin.trans (two_pow_div_three_le_randomBipartiteSide t)

/-- For every `t ≥ 21`, `(2 : ℝ) ^ ((t : ℝ) / 6) ≤ ((randomBipartiteSide t : ℝ) - 2 * t) / 2`. -/
theorem rpow_div_six_le_randomBipartiteSide_sub {t : ℕ} (ht : 21 ≤ t) :
    (2 : ℝ) ^ ((t : ℝ) / 6) ≤ ((randomBipartiteSide t : ℝ) - 2 * (t : ℝ)) / 2 := by
  set m := t / 3 - 1
  have hlin_m : 6 * (m + 1) + 5 ≤ 2 ^ m := six_mul_succ_add_five_le_two_pow (by omega)
  have h2q : 2 ^ (t / 3) = 2 ^ m + 2 ^ m := by
    conv_lhs => rw [show t / 3 = m + 1 by omega]
    ring
  have h2m_split : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    ring
  have hle_side : 2 ^ (t / 3) ≤ randomBipartiteSide t :=
    two_pow_div_three_le_randomBipartiteSide t
  have hnat_bound : 2 * t + 2 * 2 ^ (m - 1) ≤ randomBipartiteSide t := by omega
  have hreal_bound : ((2 ^ (m - 1) : ℕ) : ℝ) ≤
      ((randomBipartiteSide t : ℝ) - 2 * (t : ℝ)) / 2 := by
    have hcast : (2 : ℝ) * (t : ℝ) + 2 * ((2 ^ (m - 1) : ℕ) : ℝ) ≤
        (randomBipartiteSide t : ℝ) := by exact_mod_cast hnat_bound
    linarith
  have hexp_le : (t : ℝ) / 6 ≤ ((m - 1 : ℕ) : ℝ) := by
    have hcast : (t : ℝ) ≤ 6 * ((m - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show t ≤ 6 * (m - 1) by omega)
    linarith
  calc
    (2 : ℝ) ^ ((t : ℝ) / 6) ≤ (2 : ℝ) ^ ((m - 1 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    _ = ((2 ^ (m - 1) : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ ((randomBipartiteSide t : ℝ) - 2 * (t : ℝ)) / 2 := hreal_bound

end SideBounds

/-! ### 3. Bipartite Graph Model on `Fin n ⊕ Fin n` and Bad-Event Counting -/

section BipartiteModelAndCounting

/-- Balanced bipartite graph on `Fin n ⊕ Fin n` whose cross-edges between `Sum.inl` and `Sum.inr`
are specified by `E : Finset (Fin n × Fin n)`. -/
def bipartiteOfEdges (n : ℕ) (E : Finset (Fin n × Fin n)) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inr b => (a, b) ∈ E
    | Sum.inr b, Sum.inl a => (a, b) ∈ E
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y ↦ by rcases x with a | b <;> rcases y with c | d <;> simp⟩
  loopless := ⟨fun x ↦ by rcases x with a | b <;> simp⟩

/-- Definitional expansion of `(bipartiteOfEdges n E).Adj`. -/
lemma bipartiteOfEdges_def (n : ℕ) (E : Finset (Fin n × Fin n)) (x y : Fin n ⊕ Fin n) :
    (bipartiteOfEdges n E).Adj x y = match x, y with
      | Sum.inl a, Sum.inr b => (a, b) ∈ E
      | Sum.inr b, Sum.inl a => (a, b) ∈ E
      | Sum.inl _, Sum.inl _ => False
      | Sum.inr _, Sum.inr _ => False := by
  rfl

@[simp]
theorem bipartiteOfEdges_adj_inl_inr (n : ℕ) (E : Finset (Fin n × Fin n)) (a b : Fin n) :
    (bipartiteOfEdges n E).Adj (Sum.inl a) (Sum.inr b) ↔ (a, b) ∈ E := by
  rfl

@[simp]
theorem bipartiteOfEdges_adj_inr_inl (n : ℕ) (E : Finset (Fin n × Fin n)) (b a : Fin n) :
    (bipartiteOfEdges n E).Adj (Sum.inr b) (Sum.inl a) ↔ (a, b) ∈ E := by
  rfl

@[simp]
theorem not_bipartiteOfEdges_adj_inl_inl (n : ℕ) (E : Finset (Fin n × Fin n)) (a b : Fin n) :
    ¬ (bipartiteOfEdges n E).Adj (Sum.inl a) (Sum.inl b) := by
  rw [bipartiteOfEdges_def]; exact not_false

@[simp]
theorem not_bipartiteOfEdges_adj_inr_inr (n : ℕ) (E : Finset (Fin n × Fin n)) (a b : Fin n) :
    ¬ (bipartiteOfEdges n E).Adj (Sum.inr a) (Sum.inr b) := by
  rw [bipartiteOfEdges_def]; exact not_false

/-- `bipartiteOfEdges n E` is bipartite with parts `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem isBipartiteWith_bipartiteOfEdges (n : ℕ) (E : Finset (Fin n × Fin n)) :
    (bipartiteOfEdges n E).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr (by rintro _ ⟨a, rfl⟩ ⟨b, h⟩; cases h)
  mem_of_adj x y hadj := by
    rcases x with a | b <;> rcases y with c | d <;> simp at hadj
    · exact Or.inl ⟨⟨a, rfl⟩, ⟨d, rfl⟩⟩
    · exact Or.inr ⟨⟨b, rfl⟩, ⟨c, rfl⟩⟩

/-- Every `bipartiteOfEdges n E` is bipartite (`Colorable 2`). -/
theorem isBipartite_bipartiteOfEdges (n : ℕ) (E : Finset (Fin n × Fin n)) :
    (bipartiteOfEdges n E).IsBipartite :=
  (isBipartiteWith_bipartiteOfEdges n E).isBipartite

/-- Exact cylinder-set count in `Finset (Fin n × Fin n)`: for disjoint `P` and `Q`, the number of
edge sets `E` containing `P` and disjoint from `Q` equals `2 ^ (n * n - #(P ∪ Q))`. -/
theorem card_filter_subset_and_disjoint {n : ℕ} {P Q : Finset (Fin n × Fin n)}
    (hPQ : Disjoint P Q) :
    #(Finset.univ.filter fun E : Finset (Fin n × Fin n) ↦ P ⊆ E ∧ Disjoint Q E) =
      2 ^ (n * n - #(P ∪ Q)) := by
  let R : Finset (Fin n × Fin n) := Finset.univ \ (P ∪ Q)
  have hbij : #(Finset.univ.filter fun E : Finset (Fin n × Fin n) ↦ P ⊆ E ∧ Disjoint Q E) =
      #R.powerset := by
    refine Finset.card_bij (fun E _ ↦ E \ P) (fun E hE ↦ ?_) (fun E₁ hE₁ E₂ hE₂ heq ↦ ?_)
      (fun F hF ↦ ?_)
    · obtain ⟨-, hPE, hQE⟩ := Finset.mem_filter.mp hE
      rw [Finset.mem_powerset]
      intro x hx
      obtain ⟨hxE, hxP⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxPQ ↦ ?_⟩
      rcases Finset.mem_union.mp hxPQ with hxP' | hxQ
      · exact hxP hxP'
      · exact Finset.disjoint_left.mp hQE hxQ hxE
    · obtain ⟨-, hPE₁, -⟩ := Finset.mem_filter.mp hE₁
      obtain ⟨-, hPE₂, -⟩ := Finset.mem_filter.mp hE₂
      rw [← Finset.sdiff_union_of_subset hPE₁, ← Finset.sdiff_union_of_subset hPE₂, heq]
    · have hFR : F ⊆ R := Finset.mem_powerset.mp hF
      have hFP : Disjoint F P := Finset.disjoint_left.mpr fun x hxF hxP ↦
        (Finset.mem_sdiff.mp (hFR hxF)).2 (Finset.mem_union_left Q hxP)
      have hFQ : Disjoint Q F := Finset.disjoint_right.mpr fun x hxF hxQ ↦
        (Finset.mem_sdiff.mp (hFR hxF)).2 (Finset.mem_union_right P hxQ)
      refine ⟨F ∪ P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right,
        Finset.disjoint_union_right.mpr ⟨hFQ, hPQ.symm⟩⟩, Finset.union_sdiff_cancel_right hFP⟩
  rw [hbij, Finset.card_powerset]
  congr 1
  simp [R, Finset.card_sdiff, Fintype.card_prod, Fintype.card_fin]

private lemma biclique_finsets_of_inl_image {n t : ℕ} {E : Finset (Fin n × Fin n)}
    (f : completeBipartiteGraph (Fin t) (Fin t) ↪g bipartiteOfEdges n E)
    {i₀ : Fin t} {a₀ : Fin n} (h0 : f (Sum.inl i₀) = Sum.inl a₀) :
    ∃ X ∈ Finset.powersetCard t Finset.univ, ∃ Y ∈ Finset.powersetCard t Finset.univ,
      X ×ˢ Y ⊆ E := by
  have hinr (j : Fin t) : ∃ b : Fin n, f (Sum.inr j) = Sum.inr b := by
    have hadj : (bipartiteOfEdges n E).Adj (f (Sum.inl i₀)) (f (Sum.inr j)) :=
      f.map_adj_iff.mpr (by simp)
    rw [h0] at hadj
    rcases hfj : f (Sum.inr j) with a | b
    · rw [hfj] at hadj; simp at hadj
    · exact ⟨b, rfl⟩
  choose b hb using hinr
  have hinl (i : Fin t) : ∃ a : Fin n, f (Sum.inl i) = Sum.inl a := by
    have hadj : (bipartiteOfEdges n E).Adj (f (Sum.inl i)) (f (Sum.inr i₀)) :=
      f.map_adj_iff.mpr (by simp)
    rw [hb i₀] at hadj
    rcases hfi : f (Sum.inl i) with a | b'
    · exact ⟨a, rfl⟩
    · rw [hfi] at hadj; simp at hadj
  choose a ha using hinl
  have ha_inj : Function.Injective a := fun i₁ i₂ heq ↦
    Sum.inl_injective (f.injective ((ha i₁).trans ((congrArg Sum.inl heq).trans (ha i₂).symm)))
  have hb_inj : Function.Injective b := fun j₁ j₂ heq ↦
    Sum.inr_injective (f.injective ((hb j₁).trans ((congrArg Sum.inr heq).trans (hb j₂).symm)))
  let X : Finset (Fin n) := Finset.univ.map ⟨a, ha_inj⟩
  let Y : Finset (Fin n) := Finset.univ.map ⟨b, hb_inj⟩
  refine ⟨X, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [X]⟩,
    Y, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [Y]⟩, ?_⟩
  rintro ⟨x, y⟩ hp
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hy
  have hadj : (bipartiteOfEdges n E).Adj (f (Sum.inl i)) (f (Sum.inr j)) :=
    f.map_adj_iff.mpr (by simp)
  rwa [ha i, hb j] at hadj

private lemma exists_biclique_finsets_of_not_bicliqueFree {n t : ℕ} (ht : 1 ≤ t)
    {E : Finset (Fin n × Fin n)}
    (hnot : ¬ (bipartiteOfEdges n E).IsInducedSubgraphFree
      (completeBipartiteGraph (Fin t) (Fin t))) :
    ∃ X ∈ Finset.powersetCard t Finset.univ, ∃ Y ∈ Finset.powersetCard t Finset.univ,
      X ×ˢ Y ⊆ E := by
  rw [SimpleGraph.isInducedSubgraphFree_def, SimpleGraph.IsIndContained, not_not] at hnot
  obtain ⟨f⟩ := hnot
  let i₀ : Fin t := ⟨0, by omega⟩
  rcases h0 : f (Sum.inl i₀) with a₀ | b₀
  · exact biclique_finsets_of_inl_image f h0
  · let swapEmb : completeBipartiteGraph (Fin t) (Fin t) ↪g
        completeBipartiteGraph (Fin t) (Fin t) :=
      { toFun := Equiv.sumComm (Fin t) (Fin t)
        inj' := (Equiv.sumComm (Fin t) (Fin t)).injective
        map_rel_iff' := by intro x y; rcases x with a | a <;> rcases y with b | b <;> simp }
    have hadj : (bipartiteOfEdges n E).Adj (f (Sum.inl i₀)) (f (Sum.inr i₀)) :=
      f.map_adj_iff.mpr (by simp)
    rw [h0] at hadj
    rcases h1 : f (Sum.inr i₀) with a₁ | b₁
    · exact biclique_finsets_of_inl_image (f.comp swapEmb) (by simpa [swapEmb] using h1)
    · rw [h1] at hadj; simp at hadj

/-- Upper bound on the number of edge sets `E ⊆ Fin n × Fin n` for which `bipartiteOfEdges n E`
contains an induced copy of `K_{t, t}` (`1 ≤ t`): at most `(n.choose t) ^ 2 * 2 ^ (n * n - t * t)`.
-/
theorem natCard_not_bicliqueFree_bipartiteOfEdges_le (n : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    Nat.card {E : Finset (Fin n × Fin n) //
        ¬ (bipartiteOfEdges n E).IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t))} ≤
      (n.choose t) ^ 2 * 2 ^ (n * n - t * t) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let pairs := Finset.powersetCard t (Finset.univ : Finset (Fin n)) ×ˢ
    Finset.powersetCard t (Finset.univ : Finset (Fin n))
  let cyl (p : Finset (Fin n) × Finset (Fin n)) : Finset (Finset (Fin n × Fin n)) :=
    Finset.univ.filter fun E ↦ p.1 ×ˢ p.2 ⊆ E ∧ Disjoint (∅ : Finset (Fin n × Fin n)) E
  refine (Finset.card_le_card (t := pairs.biUnion cyl) fun E hE ↦ ?_).trans ?_
  · obtain ⟨-, hnot⟩ := Finset.mem_filter.mp hE
    obtain ⟨X, hX, Y, hY, hXY⟩ := exists_biclique_finsets_of_not_bicliqueFree ht hnot
    exact Finset.mem_biUnion.mpr ⟨(X, Y), Finset.mem_product.mpr ⟨hX, hY⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ E, hXY, Finset.disjoint_empty_left E⟩⟩
  · have hcard_pairs : #pairs = (n.choose t) ^ 2 := by
      simp [pairs, Finset.card_product, Finset.card_powersetCard, Fintype.card_fin, sq]
    calc
      #(pairs.biUnion cyl) ≤ ∑ p ∈ pairs, #(cyl p) := Finset.card_biUnion_le
      _ = ∑ p ∈ pairs, 2 ^ (n * n - t * t) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        obtain ⟨hX, hY⟩ := Finset.mem_product.mp hp
        rw [card_filter_subset_and_disjoint (Finset.disjoint_empty_right _)]
        simp [(Finset.mem_powersetCard.mp hX).2, (Finset.mem_powersetCard.mp hY).2]
      _ = (n.choose t) ^ 2 * 2 ^ (n * n - t * t) := by
        rw [Finset.sum_const, hcard_pairs, smul_eq_mul]

private lemma card_filter_exists_disjoint_biclique_le (n t : ℕ)
    (inst : DecidablePred fun E : Finset (Fin n × Fin n) ↦
      ∃ X ∈ Finset.powersetCard t Finset.univ, ∃ Y ∈ Finset.powersetCard t Finset.univ,
        Disjoint (X ×ˢ Y) E) :
    #(@Finset.filter _ _ inst Finset.univ) ≤ (n.choose t) ^ 2 * 2 ^ (n * n - t * t) := by
  let pairs := Finset.powersetCard t (Finset.univ : Finset (Fin n)) ×ˢ
    Finset.powersetCard t (Finset.univ : Finset (Fin n))
  let cyl (p : Finset (Fin n) × Finset (Fin n)) : Finset (Finset (Fin n × Fin n)) :=
    Finset.univ.filter fun E ↦ (∅ : Finset (Fin n × Fin n)) ⊆ E ∧ Disjoint (p.1 ×ˢ p.2) E
  refine (Finset.card_le_card (t := pairs.biUnion cyl) fun E hE ↦ ?_).trans ?_
  · obtain ⟨-, X, hX, Y, hY, hdisj⟩ := @Finset.mem_filter _ _ inst _ E |>.mp hE
    exact Finset.mem_biUnion.mpr ⟨(X, Y), Finset.mem_product.mpr ⟨hX, hY⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ E, Finset.empty_subset E, hdisj⟩⟩
  · have hcard_pairs : #pairs = (n.choose t) ^ 2 := by
      simp [pairs, Finset.card_product, Finset.card_powersetCard, Fintype.card_fin, sq]
    calc
      #(pairs.biUnion cyl) ≤ ∑ p ∈ pairs, #(cyl p) := Finset.card_biUnion_le
      _ = ∑ p ∈ pairs, 2 ^ (n * n - t * t) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        obtain ⟨hX, hY⟩ := Finset.mem_product.mp hp
        rw [card_filter_subset_and_disjoint (Finset.disjoint_empty_left _)]
        simp [(Finset.mem_powersetCard.mp hX).2, (Finset.mem_powersetCard.mp hY).2]
      _ = (n.choose t) ^ 2 * 2 ^ (n * n - t * t) := by
        rw [Finset.sum_const, hcard_pairs, smul_eq_mul]

/-- Upper bound on the number of edge sets `E ⊆ Fin n × Fin n` having `t`-subsets `X, Y` with no
edge between them: at most `(n.choose t) ^ 2 * 2 ^ (n * n - t * t)`. -/
theorem natCard_exists_disjoint_biclique_bipartiteOfEdges_le (n t : ℕ) :
    Nat.card {E : Finset (Fin n × Fin n) //
        ∃ X ∈ Finset.powersetCard t Finset.univ, ∃ Y ∈ Finset.powersetCard t Finset.univ,
          Disjoint (X ×ˢ Y) E} ≤
      (n.choose t) ^ 2 * 2 ^ (n * n - t * t) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_filter_exists_disjoint_biclique_le n t _

private lemma exists_matching_embeddings_of_not_matchingFree {n t : ℕ}
    {E : Finset (Fin n × Fin n)}
    (hnot : ¬ (bipartiteOfEdges n E).IsInducedSubgraphFree (matchingGraph t)) :
    ∃ a b : Fin t ↪ Fin n, ∀ r s : Fin t, (a r, b s) ∈ E ↔ r = s := by
  rw [SimpleGraph.isInducedSubgraphFree_def, SimpleGraph.IsIndContained, not_not] at hnot
  obtain ⟨f⟩ := hnot
  have hex (r : Fin t) : ∃ p : Fin n × Fin n,
      (∃ u : Fin 2, f ⟨r, u⟩ = Sum.inl p.1) ∧ (∃ v : Fin 2, f ⟨r, v⟩ = Sum.inr p.2) := by
    have hadj : (bipartiteOfEdges n E).Adj (f ⟨r, 0⟩) (f ⟨r, 1⟩) := f.map_adj_iff.mpr (by simp)
    rcases h0 : f ⟨r, 0⟩ with a | b <;> rcases h1 : f ⟨r, 1⟩ with c | d
    · rw [h0, h1] at hadj; simp at hadj
    · exact ⟨(a, d), ⟨0, h0⟩, ⟨1, h1⟩⟩
    · exact ⟨(c, b), ⟨1, h1⟩, ⟨0, h0⟩⟩
    · rw [h0, h1] at hadj; simp at hadj
  choose p hpL hpR using hex
  have ha_inj : Function.Injective (fun r ↦ (p r).1) := fun r₁ r₂ heq ↦ by
    obtain ⟨u₁, hu₁⟩ := hpL r₁; obtain ⟨u₂, hu₂⟩ := hpL r₂
    exact congrArg Sigma.fst (f.injective (hu₁.trans ((congrArg Sum.inl heq).trans hu₂.symm)))
  have hb_inj : Function.Injective (fun s ↦ (p s).2) := fun s₁ s₂ heq ↦ by
    obtain ⟨v₁, hv₁⟩ := hpR s₁; obtain ⟨v₂, hv₂⟩ := hpR s₂
    exact congrArg Sigma.fst (f.injective (hv₁.trans ((congrArg Sum.inr heq).trans hv₂.symm)))
  refine ⟨⟨fun r ↦ (p r).1, ha_inj⟩, ⟨fun s ↦ (p s).2, hb_inj⟩, fun r s ↦ ?_⟩
  change ((p r).1, (p s).2) ∈ E ↔ r = s
  obtain ⟨u, hu⟩ := hpL r; obtain ⟨v, hv⟩ := hpR s
  have hadj_iff : ((p r).1, (p s).2) ∈ E ↔ (matchingGraph t).Adj ⟨r, u⟩ ⟨s, v⟩ := by
    rw [← f.map_adj_iff, hu, hv, bipartiteOfEdges_adj_inl_inr]
  rw [hadj_iff, matchingGraph_adj]
  refine ⟨fun h ↦ h.1, fun hrs ↦ ⟨hrs, ?_⟩⟩
  subst hrs; intro huv; subst huv; rw [hu] at hv; cases hv

/-- Upper bound on the number of edge sets `E ⊆ Fin n × Fin n` for which `bipartiteOfEdges n E`
contains an induced copy of `matchingGraph t` (`t K₂`): at most
`(n.choose t) ^ 2 * t.factorial * 2 ^ (n * n - t * t)`. -/
theorem natCard_not_matchingFree_bipartiteOfEdges_le (n t : ℕ) :
    Nat.card {E : Finset (Fin n × Fin n) //
        ¬ (bipartiteOfEdges n E).IsInducedSubgraphFree (matchingGraph t)} ≤
      (n.choose t) ^ 2 * t.factorial * 2 ^ (n * n - t * t) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let S := Finset.powersetCard t (Finset.univ : Finset (Fin n))
  let idxSet : Finset ({X // X ∈ S} × {Y // Y ∈ S} × Equiv.Perm (Fin t)) :=
    S.attach ×ˢ (S.attach ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin t))))
  let enumOf (X : {X // X ∈ S}) : Fin t ≃ X.1 :=
    (Fintype.equivFinOfCardEq (by simp [(Finset.mem_powersetCard.mp X.2).2])).symm
  let matchEdges (w : {X // X ∈ S} × {Y // Y ∈ S} × Equiv.Perm (Fin t)) :
      Finset (Fin n × Fin n) :=
    Finset.univ.image fun i : Fin t ↦ ((enumOf w.1 i).1, (enumOf w.2.1 (w.2.2 i)).1)
  let cyl (w : {X // X ∈ S} × {Y // Y ∈ S} × Equiv.Perm (Fin t)) :
      Finset (Finset (Fin n × Fin n)) :=
    Finset.univ.filter fun E ↦
      matchEdges w ⊆ E ∧ Disjoint ((w.1.1 ×ˢ w.2.1.1) \ matchEdges w) E
  have hP_sub (w : {X // X ∈ S} × {Y // Y ∈ S} × Equiv.Perm (Fin t)) :
      matchEdges w ⊆ w.1.1 ×ˢ w.2.1.1 := fun q hq ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_product.mpr ⟨(enumOf w.1 i).2, (enumOf w.2.1 (w.2.2 i)).2⟩
  refine (Finset.card_le_card (t := idxSet.biUnion cyl) fun E hE ↦ ?_).trans ?_
  · obtain ⟨-, hnot⟩ := Finset.mem_filter.mp hE
    obtain ⟨a, b, hab⟩ := exists_matching_embeddings_of_not_matchingFree hnot
    let X : Finset (Fin n) := Finset.univ.map a
    let Y : Finset (Fin n) := Finset.univ.map b
    have hXS : X ∈ S := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [X]⟩
    have hYS : Y ∈ S := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [Y]⟩
    let aEqv : Fin t ≃ X :=
      Equiv.ofBijective (fun r ↦ ⟨a r, Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩)
        ⟨fun r₁ r₂ h ↦ a.injective (Subtype.ext_iff.mp h), fun ⟨x, hx⟩ ↦ by
          obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hx; exact ⟨r, rfl⟩⟩
    let bEqv : Fin t ≃ Y :=
      Equiv.ofBijective (fun s ↦ ⟨b s, Finset.mem_map.mpr ⟨s, Finset.mem_univ s, rfl⟩⟩)
        ⟨fun s₁ s₂ h ↦ b.injective (Subtype.ext_iff.mp h), fun ⟨y, hy⟩ ↦ by
          obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hy; exact ⟨s, rfl⟩⟩
    let Xsub : {X // X ∈ S} := ⟨X, hXS⟩
    let Ysub : {Y // Y ∈ S} := ⟨Y, hYS⟩
    let σ : Equiv.Perm (Fin t) :=
      ((enumOf Xsub).trans aEqv.symm).trans (bEqv.trans (enumOf Ysub).symm)
    let w : {X // X ∈ S} × {Y // Y ∈ S} × Equiv.Perm (Fin t) := (Xsub, Ysub, σ)
    have hw_mem : w ∈ idxSet :=
      Finset.mem_product.mpr ⟨Finset.mem_attach S Xsub,
        Finset.mem_product.mpr ⟨Finset.mem_attach S Ysub, Finset.mem_univ σ⟩⟩
    have hmem_iff (i j : Fin t) :
        ((enumOf Xsub i).1, (enumOf Ysub j).1) ∈ E ↔ j = σ i := by
      let r := aEqv.symm (enumOf Xsub i)
      let s := bEqv.symm (enumOf Ysub j)
      have ha_r : a r = (enumOf Xsub i).1 := congrArg Subtype.val (aEqv.apply_symm_apply _)
      have hb_s : b s = (enumOf Ysub j).1 := congrArg Subtype.val (bEqv.apply_symm_apply _)
      rw [← ha_r, ← hb_s, hab r s]
      refine ⟨fun hrs ↦ ?_, fun hj ↦ ?_⟩
      · change j = (enumOf Ysub).symm (bEqv r)
        rw [hrs]
        change j = (enumOf Ysub).symm (bEqv (bEqv.symm (enumOf Ysub j)))
        simp
      · have hb_eq : bEqv s = bEqv r := by
          change bEqv (bEqv.symm (enumOf Ysub j)) = bEqv r
          rw [bEqv.apply_symm_apply, hj]
          exact (enumOf Ysub).apply_symm_apply _
        exact bEqv.injective hb_eq.symm
    refine Finset.mem_biUnion.mpr ⟨w, hw_mem, Finset.mem_filter.mpr
      ⟨Finset.mem_univ E, fun q hq ↦ ?_, Finset.disjoint_left.mpr fun q hq hqE ↦ ?_⟩⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
      exact (hmem_iff i (σ i)).mpr rfl
    · obtain ⟨hqXY, hqNot⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hqXY
      let i := (enumOf Xsub).symm ⟨q.1, hx⟩
      let j := (enumOf Ysub).symm ⟨q.2, hy⟩
      have hq1 : (enumOf Xsub i).1 = q.1 :=
        congrArg Subtype.val ((enumOf Xsub).apply_symm_apply ⟨q.1, hx⟩)
      have hq2 : (enumOf Ysub j).1 = q.2 :=
        congrArg Subtype.val ((enumOf Ysub).apply_symm_apply ⟨q.2, hy⟩)
      have hqE' : ((enumOf Xsub i).1, (enumOf Ysub j).1) ∈ E := by rwa [hq1, hq2]
      have hj : j = σ i := (hmem_iff i j).mp hqE'
      exact hqNot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i,
        Prod.ext hq1 ((congrArg (fun k ↦ (enumOf Ysub k).1) hj.symm).trans hq2)⟩)
  · have hcard_idx : #idxSet = (n.choose t) ^ 2 * t.factorial := by
      simp only [idxSet, Finset.card_product, Finset.card_attach, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin]
      have hS_card : #S = n.choose t := by simp [S, Finset.card_powersetCard, Fintype.card_fin]
      rw [hS_card]; ring
    calc
      #(idxSet.biUnion cyl) ≤ ∑ w ∈ idxSet, #(cyl w) := Finset.card_biUnion_le
      _ = ∑ w ∈ idxSet, 2 ^ (n * n - t * t) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [card_filter_subset_and_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (hP_sub w)]
        simp [(Finset.mem_powersetCard.mp w.1.2).2, (Finset.mem_powersetCard.mp w.2.1.2).2]
      _ = (n.choose t) ^ 2 * t.factorial * 2 ^ (n * n - t * t) := by
        rw [Finset.sum_const, hcard_idx, smul_eq_mul]

private lemma sum_bad_factors_lt_two_pow_sq {t : ℕ} (ht : 21 ≤ t) :
    let n := randomBipartiteSide t
    (n.choose t) ^ 2 + (n.choose t) ^ 2 + (n.choose t) ^ 2 * t.factorial < 2 ^ (t * t) := by
  intro n
  have hfac_pos : 1 ≤ t.factorial := Nat.factorial_pos t
  have hchoose_fac : n.choose t * t.factorial = n.descFactorial t := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  have hdesc_le : n.descFactorial t ≤ n ^ t := Nat.descFactorial_le_pow n t
  have hchoose_le : n.choose t ≤ n ^ t :=
    (Nat.le_mul_of_pos_right _ hfac_pos).trans (hchoose_fac.le.trans hdesc_le)
  have hsq_le : (n.choose t) ^ 2 ≤ n ^ (2 * t) := by
    calc
      (n.choose t) ^ 2 ≤ (n ^ t) ^ 2 := Nat.pow_le_pow_left hchoose_le 2
      _ = n ^ (2 * t) := by ring
  have hsq_fac_le : (n.choose t) ^ 2 * t.factorial ≤ n ^ (2 * t) := by
    calc
      (n.choose t) ^ 2 * t.factorial ≤ (n.choose t) ^ 2 * (t.factorial) ^ 2 :=
        Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.le_mul_of_pos_right _ hfac_pos)
      _ = (n.descFactorial t) ^ 2 := by rw [← hchoose_fac]; ring
      _ ≤ (n ^ t) ^ 2 := Nat.pow_le_pow_left hdesc_le 2
      _ = n ^ (2 * t) := by ring
  have hsum_le : (n.choose t) ^ 2 + (n.choose t) ^ 2 + (n.choose t) ^ 2 * t.factorial ≤
      3 * n ^ (2 * t) := by omega
  have hcube_lt : (3 * n ^ (2 * t)) ^ 3 < (2 ^ (t * t)) ^ 3 := by
    have hn3 : n ^ 3 ≤ 2 ^ t := randomBipartiteSide_pow_three_le t
    calc
      (3 * n ^ (2 * t)) ^ 3 = 27 * (n ^ 3) ^ (2 * t) := by ring
      _ ≤ 27 * (2 ^ t) ^ (2 * t) := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hn3 (2 * t))
      _ = 27 * 2 ^ (2 * t * t) := by ring
      _ < 64 * 2 ^ (2 * t * t) := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = 2 ^ (2 * t * t + 6) := by ring
      _ ≤ 2 ^ (3 * (t * t)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      _ = (2 ^ (t * t)) ^ 3 := by ring
  by_contra hge
  exact (Nat.pow_le_pow_left ((Nat.not_lt.mp hge).trans hsum_le) 3).not_gt hcube_lt

/-- Probabilistic existence of a bipartite graph on `Fin n ⊕ Fin n` (`n = randomBipartiteSide t`,
`t ≥ 21`) that is simultaneously induced-`K_{t, t}`-free, induced-`(matchingGraph t)`-free, and
has at least one edge between every pair of `t`-subsets of its two sides. -/
theorem exists_good_bipartiteOfEdges {t : ℕ} (ht : 21 ≤ t) :
    ∃ E : Finset (Fin (randomBipartiteSide t) × Fin (randomBipartiteSide t)),
      (bipartiteOfEdges (randomBipartiteSide t) E).IsInducedSubgraphFree
        (completeBipartiteGraph (Fin t) (Fin t)) ∧
      (bipartiteOfEdges (randomBipartiteSide t) E).IsInducedSubgraphFree (matchingGraph t) ∧
      ∀ X ∈ Finset.powersetCard t Finset.univ, ∀ Y ∈ Finset.powersetCard t Finset.univ,
        ¬ Disjoint (X ×ˢ Y) E := by
  classical
  let n := randomBipartiteSide t
  have ht1 : 1 ≤ t := by omega
  have htn : t ≤ n := by have := four_mul_add_one_le_randomBipartiteSide ht; omega
  have htt : t * t ≤ n * n := Nat.mul_le_mul htn htn
  let bad₁ : Finset (Finset (Fin n × Fin n)) := Finset.univ.filter fun E ↦
    ¬ (bipartiteOfEdges n E).IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t))
  let inst₂ : DecidablePred (fun E : Finset (Fin n × Fin n) ↦
      ∃ X ∈ Finset.powersetCard t Finset.univ, ∃ Y ∈ Finset.powersetCard t Finset.univ,
        Disjoint (X ×ˢ Y) E) := Classical.decPred _
  let bad₂ : Finset (Finset (Fin n × Fin n)) := @Finset.filter _ _ inst₂ Finset.univ
  let bad₃ : Finset (Finset (Fin n × Fin n)) := Finset.univ.filter fun E ↦
    ¬ (bipartiteOfEdges n E).IsInducedSubgraphFree (matchingGraph t)
  have hb₁ : #bad₁ ≤ (n.choose t) ^ 2 * 2 ^ (n * n - t * t) := by
    simpa [bad₁, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      natCard_not_bicliqueFree_bipartiteOfEdges_le n ht1
  have hb₂ : #bad₂ ≤ (n.choose t) ^ 2 * 2 ^ (n * n - t * t) :=
    card_filter_exists_disjoint_biclique_le n t inst₂
  have hb₃ : #bad₃ ≤ (n.choose t) ^ 2 * t.factorial * 2 ^ (n * n - t * t) := by
    simpa [bad₃, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      natCard_not_matchingFree_bipartiteOfEdges_le n t
  have hunion_lt : #(bad₁ ∪ bad₂ ∪ bad₃) < #(Finset.univ : Finset (Finset (Fin n × Fin n))) := by
    have hcard_univ : #(Finset.univ : Finset (Finset (Fin n × Fin n))) =
        2 ^ (t * t) * 2 ^ (n * n - t * t) := by
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_prod, Fintype.card_fin,
        ← pow_add, Nat.add_sub_of_le htt]
    have hsum_bad : #(bad₁ ∪ bad₂ ∪ bad₃) ≤
        ((n.choose t) ^ 2 + (n.choose t) ^ 2 + (n.choose t) ^ 2 * t.factorial) *
          2 ^ (n * n - t * t) := by
      calc
        #(bad₁ ∪ bad₂ ∪ bad₃) ≤ #(bad₁ ∪ bad₂) + #bad₃ := Finset.card_union_le _ _
        _ ≤ #bad₁ + #bad₂ + #bad₃ := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (n.choose t) ^ 2 * 2 ^ (n * n - t * t) +
              (n.choose t) ^ 2 * 2 ^ (n * n - t * t) +
              (n.choose t) ^ 2 * t.factorial * 2 ^ (n * n - t * t) :=
          Nat.add_le_add (Nat.add_le_add hb₁ hb₂) hb₃
        _ = ((n.choose t) ^ 2 + (n.choose t) ^ 2 + (n.choose t) ^ 2 * t.factorial) *
              2 ^ (n * n - t * t) := by ring
    rw [hcard_univ]
    exact lt_of_le_of_lt hsum_bad
      (Nat.mul_lt_mul_of_pos_right (sum_bad_factors_lt_two_pow_sq ht) (by positivity))
  obtain ⟨E, -, hEnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
  have hnot₁ : E ∉ bad₁ := fun h ↦ hEnot (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hnot₂ : E ∉ bad₂ := fun h ↦ hEnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hnot₃ : E ∉ bad₃ := fun h ↦ hEnot (Finset.mem_union_right _ h)
  refine ⟨E, ?_, ?_, fun X hX Y hY hdisj ↦ ?_⟩
  · by_contra h; exact hnot₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ E, h⟩)
  · by_contra h; exact hnot₃ (Finset.mem_filter.mpr ⟨Finset.mem_univ E, h⟩)
  · exact hnot₂ (@Finset.mem_filter _ _ inst₂ Finset.univ E |>.mpr
      ⟨Finset.mem_univ E, X, hX, Y, hY, hdisj⟩)

end BipartiteModelAndCounting

/-! ### 4. Separator Exclusion and Exponential `treeIndepNum` Lower Bound -/

section SeparatorAndLowerBound

private lemma ncard_sum_eq_add_card_filter (n : ℕ) (U : Set (Fin n ⊕ Fin n))
    [DecidablePred (· ∈ U)] :
    U.ncard = #(Finset.univ.filter fun a : Fin n ↦ Sum.inl a ∈ U) +
      #(Finset.univ.filter fun b : Fin n ↦ Sum.inr b ∈ U) := by
  let UA : Finset (Fin n) := Finset.univ.filter fun a ↦ Sum.inl a ∈ U
  let UB : Finset (Fin n) := Finset.univ.filter fun b ↦ Sum.inr b ∈ U
  have hcoe : ((UA.disjSum UB : Finset (Fin n ⊕ Fin n)) : Set (Fin n ⊕ Fin n)) = U := by
    ext x; rcases x with a | b <;> simp [UA, UB]
  have hncard : U.ncard = ((UA.disjSum UB : Finset (Fin n ⊕ Fin n)) : Set (Fin n ⊕ Fin n)).ncard :=
    congrArg Set.ncard hcoe.symm
  rw [hncard, Set.ncard_coe_finset, Finset.card_disjSum]

private lemma card_filter_partition_compl {n : ℕ} {S W Z : Set (Fin n ⊕ Fin n)}
    (hWZ_disj : Disjoint W Z) (hWZ_union : W ∪ Z = Sᶜ) (ι : Fin n → Fin n ⊕ Fin n)
    [DecidablePred (· ∈ S)] [DecidablePred (· ∈ W)] [DecidablePred (· ∈ Z)] :
    #(Finset.univ.filter fun a : Fin n ↦ ι a ∈ S) +
      (#(Finset.univ.filter fun a : Fin n ↦ ι a ∈ W) +
        #(Finset.univ.filter fun a : Fin n ↦ ι a ∈ Z)) = n := by
  let FS := Finset.univ.filter fun a : Fin n ↦ ι a ∈ S
  let FW := Finset.univ.filter fun a : Fin n ↦ ι a ∈ W
  let FZ := Finset.univ.filter fun a : Fin n ↦ ι a ∈ Z
  have hdisj_WZ : Disjoint FW FZ := Finset.disjoint_left.mpr fun a haW haZ ↦
    Set.disjoint_left.mp hWZ_disj (Finset.mem_filter.mp haW).2 (Finset.mem_filter.mp haZ).2
  have hdisj_S : Disjoint FS (FW ∪ FZ) := Finset.disjoint_left.mpr fun a haS haWZ ↦ by
    have haCompl : ι a ∈ Sᶜ := by
      rw [← hWZ_union]
      rcases Finset.mem_union.mp haWZ with haW | haZ
      · exact Or.inl (Finset.mem_filter.mp haW).2
      · exact Or.inr (Finset.mem_filter.mp haZ).2
    exact haCompl (Finset.mem_filter.mp haS).2
  have hunion : FS ∪ (FW ∪ FZ) = Finset.univ := by
    ext a
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, FS, FW, FZ, Finset.mem_filter,
      true_and]
    by_cases ha : ι a ∈ S
    · exact Or.inl ha
    · have haCompl : ι a ∈ W ∪ Z := by rw [hWZ_union]; exact ha
      exact Or.inr ((Set.mem_union _ _ _).mp haCompl)
  calc
    #FS + (#FW + #FZ) = #FS + #(FW ∪ FZ) := by rw [Finset.card_union_of_disjoint hdisj_WZ]
    _ = #(FS ∪ (FW ∪ FZ)) := (Finset.card_union_of_disjoint hdisj_S).symm
    _ = n := by rw [hunion, Finset.card_univ, Fintype.card_fin]

/-- If `bipartiteOfEdges n E` has at least one edge between every pair of `t`-subsets of its two
sides, then after removing any vertex set `S` with `S.ncard + 2 * t < n`, `Sᶜ` cannot be
partitioned into disjoint sets `W` and `Z` of size `≥ 2 * t` with no edge between them. -/
theorem not_exists_disjoint_partition_compl_of_bipartite_expander {n t : ℕ}
    {E : Finset (Fin n × Fin n)}
    (hexp : ∀ X ∈ Finset.powersetCard t Finset.univ, ∀ Y ∈ Finset.powersetCard t Finset.univ,
      ¬ Disjoint (X ×ˢ Y) E)
    {S : Set (Fin n ⊕ Fin n)} (hS : S.ncard + 2 * t < n) :
    ¬ ∃ W Z : Set (Fin n ⊕ Fin n), Disjoint W Z ∧ W ∪ Z = Sᶜ ∧
      2 * t ≤ W.ncard ∧ 2 * t ≤ Z.ncard ∧
      ∀ u ∈ W, ∀ v ∈ Z, ¬ (bipartiteOfEdges n E).Adj u v := by
  classical
  rintro ⟨W, Z, hWZ_disj, hWZ_union, hW_card, hZ_card, hno_adj⟩
  have hS_sum := ncard_sum_eq_add_card_filter n S
  have hW_sum := ncard_sum_eq_add_card_filter n W
  have hZ_sum := ncard_sum_eq_add_card_filter n Z
  have hA_part := card_filter_partition_compl hWZ_disj hWZ_union Sum.inl
  have hB_part := card_filter_partition_compl hWZ_disj hWZ_union Sum.inr
  let WA := Finset.univ.filter fun a : Fin n ↦ Sum.inl a ∈ W
  let WB := Finset.univ.filter fun b : Fin n ↦ Sum.inr b ∈ W
  let ZA := Finset.univ.filter fun a : Fin n ↦ Sum.inl a ∈ Z
  let ZB := Finset.univ.filter fun b : Fin n ↦ Sum.inr b ∈ Z
  have hnot_WA_ZB : ¬ (t ≤ #WA ∧ t ≤ #ZB) := by
    rintro ⟨htWA, htZB⟩
    obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq htWA
    obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq htZB
    obtain ⟨⟨a, b⟩, habXY, habE⟩ := Finset.not_disjoint_iff.mp (hexp X
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, hXcard⟩) Y
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Y, hYcard⟩))
    obtain ⟨haX, hbY⟩ := Finset.mem_product.mp habXY
    exact hno_adj (Sum.inl a) ((Finset.mem_filter.mp (hXsub haX)).2)
      (Sum.inr b) ((Finset.mem_filter.mp (hYsub hbY)).2) habE
  have hnot_ZA_WB : ¬ (t ≤ #ZA ∧ t ≤ #WB) := by
    rintro ⟨htZA, htWB⟩
    obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq htZA
    obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq htWB
    obtain ⟨⟨a, b⟩, habXY, habE⟩ := Finset.not_disjoint_iff.mp (hexp X
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, hXcard⟩) Y
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Y, hYcard⟩))
    obtain ⟨haX, hbY⟩ := Finset.mem_product.mp habXY
    exact hno_adj (Sum.inr b) ((Finset.mem_filter.mp (hYsub hbY)).2)
      (Sum.inl a) ((Finset.mem_filter.mp (hXsub haX)).2) habE
  change W.ncard = #WA + #WB at hW_sum
  change Z.ncard = #ZA + #ZB at hZ_sum
  change _ + (#WA + #ZA) = n at hA_part
  change _ + (#WB + #ZB) = n at hB_part
  omega

/-- No vertex subset `S` of size `< n - 2 * t` (`4 * t < n`) can be a half-balanced separator in
a bipartite expander `bipartiteOfEdges n E`. -/
theorem not_isHalfBalancedSeparator_bipartiteOfEdges_of_ncard_lt {n t : ℕ}
    {E : Finset (Fin n × Fin n)} (hn : 4 * t < n)
    (hexp : ∀ X ∈ Finset.powersetCard t Finset.univ, ∀ Y ∈ Finset.powersetCard t Finset.univ,
      ¬ Disjoint (X ×ˢ Y) E)
    {S : Set (Fin n ⊕ Fin n)} (hS : S.ncard < n - 2 * t) :
    ¬ (bipartiteOfEdges n E).IsHalfBalancedSeparator S := by
  classical
  intro hsep
  have hS_add : S.ncard + 2 * t < n := by omega
  let G := bipartiteOfEdges n E
  let H := G.induce Sᶜ
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  let U (C : H.ConnectedComponent) : Set (Fin n ⊕ Fin n) := Subtype.val '' C.supp
  have hU_sub (C : H.ConnectedComponent) : U C ⊆ Sᶜ := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hU_ncard (C : H.ConnectedComponent) : (U C).ncard ≤ n := by
    have h2 : 2 * C.supp.ncard ≤ Nat.card (Fin n ⊕ Fin n) :=
      (SimpleGraph.isHalfBalancedSeparator_iff.mp hsep) C
    have hcard_V : Nat.card (Fin n ⊕ Fin n) = 2 * n := by
      simp [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, two_mul]
    have himg : (U C).ncard = C.supp.ncard :=
      Set.ncard_image_of_injective C.supp Subtype.coe_injective
    omega
  have hU_disj {C₁ C₂ : H.ConnectedComponent} (hne : C₁ ≠ C₂) : Disjoint (U C₁) (U C₂) :=
    Set.disjoint_left.mpr fun _ ⟨x₁, hx₁, hval₁⟩ ⟨x₂, hx₂, hval₂⟩ ↦ by
      have hx_eq : x₁ = x₂ := Subtype.ext (hval₁.trans hval₂.symm)
      rw [ConnectedComponent.mem_supp_iff] at hx₁ hx₂
      exact hne (hx₁.symm.trans (hx_eq ▸ hx₂))
  let Wf (F : Finset H.ConnectedComponent) : Set (Fin n ⊕ Fin n) := ⋃ C ∈ F, U C
  have hWf_sub (F : Finset H.ConnectedComponent) : Wf F ⊆ Sᶜ :=
    Set.iUnion₂_subset fun C _ ↦ hU_sub C
  have hWf_no_adj (F : Finset H.ConnectedComponent) :
      ∀ u ∈ Wf F, ∀ v ∈ Sᶜ \ Wf F, ¬ G.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨C, hCF, x, hxC, rfl⟩ := Set.mem_iUnion₂.mp hu
    let y : (Sᶜ : Set (Fin n ⊕ Fin n)) := ⟨v, hv.1⟩
    have hreach : H.Reachable x y := Adj.reachable hadj
    have hyC : y ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hxC ⊢
      exact (ConnectedComponent.eq.mpr hreach.symm).trans hxC
    exact hv.2 (Set.mem_iUnion₂.mpr ⟨C, hCF, y, hyC, rfl⟩)
  have hSc_ncard : n + 2 * t < Sᶜ.ncard := by
    have htot : S.ncard + Sᶜ.ncard = 2 * n := by
      rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
        Set.union_compl_self, Set.ncard_univ]
      simp [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, two_mul]
    omega
  have hWf_univ : Wf Finset.univ = Sᶜ := by
    apply Set.Subset.antisymm (hWf_sub Finset.univ)
    intro v hv
    let x : (Sᶜ : Set (Fin n ⊕ Fin n)) := ⟨v, hv⟩
    exact Set.mem_iUnion₂.mpr ⟨H.connectedComponentMk x, Finset.mem_univ _, x, by simp, rfl⟩
  by_cases hbig : ∃ C : H.ConnectedComponent, 2 * t ≤ (U C).ncard
  · obtain ⟨C, hC_ge⟩ := hbig
    have hWZ_sum : (Wf {C}).ncard + (Sᶜ \ Wf {C}).ncard = Sᶜ.ncard := by
      rw [← Set.ncard_union_eq disjoint_sdiff_self_right (Set.toFinite _) (Set.toFinite _),
        Set.union_sdiff_cancel (hWf_sub {C})]
    have hW_eq : Wf {C} = U C := by simp [Wf]
    have hW_le : (Wf {C}).ncard ≤ n := hW_eq ▸ hU_ncard C
    have hW_ge : 2 * t ≤ (Wf {C}).ncard := hW_eq ▸ hC_ge
    exact not_exists_disjoint_partition_compl_of_bipartite_expander hexp hS_add
      ⟨Wf {C}, Sᶜ \ Wf {C}, disjoint_sdiff_self_right,
        Set.union_sdiff_cancel (hWf_sub {C}), hW_ge, by omega, hWf_no_adj {C}⟩
  · push Not at hbig
    have hacc (A : Finset H.ConnectedComponent) :
        (Wf A).ncard < 2 * t ∨
          ∃ F ⊆ A, 2 * t ≤ (Wf F).ncard ∧ (Wf F).ncard < 4 * t := by
      induction A using Finset.induction_on with
      | empty =>
        by_cases ht0 : t = 0
        · exfalso
          obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (s := Sᶜ) (by omega)
          let x : (Sᶜ : Set (Fin n ⊕ Fin n)) := ⟨v, hv⟩
          exact Nat.not_lt_zero _ (ht0 ▸ hbig (H.connectedComponentMk x))
        · left
          have hempty : Wf ∅ = ∅ := by simp [Wf]
          rw [hempty, Set.ncard_empty]; omega
      | @insert C A hCA ih =>
        rcases ih with hlt | ⟨F, hFA, hF_ge, hF_lt⟩
        · have hdisj_CA : Disjoint (U C) (Wf A) :=
            Set.disjoint_iUnion₂_right.mpr fun C' hC'A ↦ hU_disj fun heq ↦ hCA (heq ▸ hC'A)
          have hins_eq : Wf (insert C A) = U C ∪ Wf A := by ext x; simp [Wf]
          have hins_ncard : (Wf (insert C A)).ncard = (U C).ncard + (Wf A).ncard := by
            rw [hins_eq, Set.ncard_union_eq hdisj_CA (Set.toFinite _) (Set.toFinite _)]
          have hUC_lt := hbig C
          by_cases hins_lt : (Wf (insert C A)).ncard < 2 * t
          · exact Or.inl hins_lt
          · exact Or.inr ⟨insert C A, Finset.Subset.refl _, by omega, by omega⟩
        · exact Or.inr ⟨F, hFA.trans (Finset.subset_insert C A), hF_ge, hF_lt⟩
    rcases hacc Finset.univ with hlt_univ | ⟨F, -, hF_ge, hF_lt⟩
    · rw [hWf_univ] at hlt_univ; omega
    · have hWZ_sum : (Wf F).ncard + (Sᶜ \ Wf F).ncard = Sᶜ.ncard := by
        rw [← Set.ncard_union_eq disjoint_sdiff_self_right (Set.toFinite _) (Set.toFinite _),
          Set.union_sdiff_cancel (hWf_sub F)]
      exact not_exists_disjoint_partition_compl_of_bipartite_expander hexp hS_add
        ⟨Wf F, Sᶜ \ Wf F, disjoint_sdiff_self_right,
          Set.union_sdiff_cancel (hWf_sub F), hF_ge, by omega, hWf_no_adj F⟩

/-- For every subset `B` of `Fin n ⊕ Fin n`,
`B.ncard ≤ 2 * ((bipartiteOfEdges n E).induce B).indepNum` because `B` is the disjoint union of
two independent sets (`B ∩ range inl` and `B ∩ range inr`). -/
theorem ncard_le_two_mul_indepNum_induce_bipartiteOfEdges (n : ℕ) (E : Finset (Fin n × Fin n))
    (B : Set (Fin n ⊕ Fin n)) :
    B.ncard ≤ 2 * ((bipartiteOfEdges n E).induce B).indepNum := by
  classical
  let G := bipartiteOfEdges n E
  let BA : Finset (Fin n) := Finset.univ.filter fun a ↦ Sum.inl a ∈ B
  let BB : Finset (Fin n) := Finset.univ.filter fun b ↦ Sum.inr b ∈ B
  have hB_sum : B.ncard = #BA + #BB := ncard_sum_eq_add_card_filter n B
  have haB (a : {x // x ∈ BA}) : Sum.inl a.1 ∈ B := by
    have h := a.2; simp only [BA, Finset.mem_filter, Finset.mem_univ, true_and] at h; exact h
  have hbB (b : {x // x ∈ BB}) : Sum.inr b.1 ∈ B := by
    have h := b.2; simp only [BB, Finset.mem_filter, Finset.mem_univ, true_and] at h; exact h
  let SA : Finset B := BA.attach.map
    ⟨fun a ↦ ⟨Sum.inl a.1, haB a⟩,
      fun a₁ a₂ h ↦ Subtype.ext (Sum.inl_injective (Subtype.ext_iff.mp h))⟩
  let SB : Finset B := BB.attach.map
    ⟨fun b ↦ ⟨Sum.inr b.1, hbB b⟩,
      fun b₁ b₂ h ↦ Subtype.ext (Sum.inr_injective (Subtype.ext_iff.mp h))⟩
  have hSA_ind : (G.induce B).IsIndepSet (SA : Set B) := fun x hx y hy _ hadj ↦ by
    obtain ⟨a₁, -, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨a₂, -, rfl⟩ := Finset.mem_map.mp hy
    exact not_bipartiteOfEdges_adj_inl_inl n E a₁.1 a₂.1 hadj
  have hSB_ind : (G.induce B).IsIndepSet (SB : Set B) := fun x hx y hy _ hadj ↦ by
    obtain ⟨b₁, -, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b₂, -, rfl⟩ := Finset.mem_map.mp hy
    exact not_bipartiteOfEdges_adj_inr_inr n E b₁.1 b₂.1 hadj
  have hA_le : #BA ≤ (G.induce B).indepNum :=
    (show #SA = #BA by simp [SA]) ▸ hSA_ind.card_le_indepNum
  have hB_le : #BB ≤ (G.induce B).indepNum :=
    (show #SB = #BB by simp [SB]) ▸ hSB_ind.card_le_indepNum
  change B.ncard ≤ 2 * (G.induce B).indepNum
  omega

/-- Every bipartite expander `bipartiteOfEdges n E` (`4 * t < n`) satisfies the linear
tree-independence lower bound `((n : ℝ) - 2 * t) / 2 ≤ ((bipartiteOfEdges n E).treeIndepNum : ℝ)`.
-/
theorem sub_div_two_le_treeIndepNum_bipartiteOfEdges {n t : ℕ} {E : Finset (Fin n × Fin n)}
    (hn : 4 * t < n)
    (hexp : ∀ X ∈ Finset.powersetCard t Finset.univ, ∀ Y ∈ Finset.powersetCard t Finset.univ,
      ¬ Disjoint (X ×ˢ Y) E) :
    ((n : ℝ) - 2 * (t : ℝ)) / 2 ≤ ((bipartiteOfEdges n E).treeIndepNum : ℝ) := by
  let G := bipartiteOfEdges n E
  obtain ⟨m, T, X, hTD⟩ := SimpleGraph.hasTreeIndepNumLe_iff.mp G.hasTreeIndepNumLe_treeIndepNum
  rw [SimpleGraph.isTreeDecompositionOfIndepLe_iff_indepNum] at hTD
  obtain ⟨i, hsep⟩ := hTD.1.exists_bag_isHalfBalancedSeparator
  have hbag_ge : n - 2 * t ≤ (X i).ncard := by
    by_contra hlt
    exact not_isHalfBalancedSeparator_bipartiteOfEdges_of_ncard_lt hn hexp
      (Nat.not_le.mp hlt) hsep
  have hbag_ind : (X i).ncard ≤ 2 * G.treeIndepNum :=
    (ncard_le_two_mul_indepNum_induce_bipartiteOfEdges n E (X i)).trans
      (Nat.mul_le_mul_left 2 (hTD.2 i))
  have hcast : (n : ℝ) ≤ 2 * (G.treeIndepNum : ℝ) + 2 * (t : ℝ) := by
    exact_mod_cast (show n ≤ 2 * G.treeIndepNum + 2 * t by omega)
  linarith

/-- Explicit `t ≥ 21` exponential lower bound: there exists a balanced bipartite graph `G` on
`Fin n ⊕ Fin n` that is `K_{t, t}`-free and `(matchingGraph t)`-free with
`(2 : ℝ) ^ ((t : ℝ) / 6) ≤ (G.treeIndepNum : ℝ)`. -/
theorem exists_bipartite_bicliqueFree_matchingFree_treeIndepNum_ge {t : ℕ} (ht : 21 ≤ t) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n ⊕ Fin n)),
      G.IsBipartite ∧
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) ∧
      G.IsInducedSubgraphFree (matchingGraph t) ∧
      (2 : ℝ) ^ ((t : ℝ) / 6) ≤ (G.treeIndepNum : ℝ) := by
  obtain ⟨E, hbic, hmat, hexp⟩ := exists_good_bipartiteOfEdges ht
  have hn : 4 * t < randomBipartiteSide t := by
    have := four_mul_add_one_le_randomBipartiteSide ht; omega
  exact ⟨randomBipartiteSide t, bipartiteOfEdges (randomBipartiteSide t) E,
    isBipartite_bipartiteOfEdges _ E, hbic, hmat,
    (rpow_div_six_le_randomBipartiteSide_sub ht).trans
      (sub_div_two_le_treeIndepNum_bipartiteOfEdges hn hexp)⟩

private lemma isInducedSubgraphFree_of_iso {V W U : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {K : SimpleGraph U} (e : G ≃g H) (hH : H.IsInducedSubgraphFree K) :
    G.IsInducedSubgraphFree K := by
  rw [SimpleGraph.isInducedSubgraphFree_def] at hH ⊢
  rintro ⟨f⟩; exact hH ⟨e.toEmbedding.comp f⟩

private lemma reindex_sum_fin_graph {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) :
    ∃ G' : SimpleGraph (Fin (2 * n)), Nonempty (G' ≃g G) := by
  let eqv : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
    (Fintype.equivFinOfCardEq (by simp [two_mul])).symm
  exact ⟨G.comap eqv, ⟨{ toEquiv := eqv, map_rel_iff' := Iff.rfl }⟩⟩

/-- For all integers `t ≥ 1`, there exist positive constants `c₁, c₂ > 0` (independent of `t`)
and a finite graph `G` on `Fin N` that is induced-`K_{t, t}`-free and
induced-`(matchingGraph t)`-free with `c₁ * 2 ^ (c₂ * t) ≤ G.treeIndepNum`. -/
theorem exists_bicliqueFree_matchingFree_exp_treeIndepNum :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      ∀ t : ℕ, 1 ≤ t →
        ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
          G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) ∧
          G.IsInducedSubgraphFree (matchingGraph t) ∧
          c₁ * (2 : ℝ) ^ (c₂ * (t : ℝ)) ≤ (G.treeIndepNum : ℝ) := by
  refine ⟨(2 : ℝ) ^ (-(21 : ℝ) / 6), (1 : ℝ) / 6, by positivity, by norm_num, fun t ht ↦ ?_⟩
  by_cases ht21 : 21 ≤ t
  · obtain ⟨n, G₀, -, hbic₀, hmat₀, htree₀⟩ :=
      exists_bipartite_bicliqueFree_matchingFree_treeIndepNum_ge ht21
    obtain ⟨G, ⟨e⟩⟩ := reindex_sum_fin_graph G₀
    refine ⟨2 * n, G, isInducedSubgraphFree_of_iso e hbic₀,
      isInducedSubgraphFree_of_iso e hmat₀, ?_⟩
    rw [e.treeIndepNum_eq, show (1 : ℝ) / 6 * (t : ℝ) = (t : ℝ) / 6 by ring]
    have hc₁_le : (2 : ℝ) ^ (-(21 : ℝ) / 6) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_zero 2)
    calc
      (2 : ℝ) ^ (-(21 : ℝ) / 6) * (2 : ℝ) ^ ((t : ℝ) / 6)
        ≤ 1 * (2 : ℝ) ^ ((t : ℝ) / 6) := mul_le_mul_of_nonneg_right hc₁_le (by positivity)
      _ ≤ (G₀.treeIndepNum : ℝ) := by simpa using htree₀
  · refine ⟨1, ⊥, ?_, ?_, ?_⟩
    · rw [SimpleGraph.isInducedSubgraphFree_def]
      rintro ⟨f⟩
      exact f.map_adj_iff.mpr (show (completeBipartiteGraph (Fin t) (Fin t)).Adj
        (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨0, by omega⟩) by simp)
    · rw [SimpleGraph.isInducedSubgraphFree_def]
      rintro ⟨f⟩
      exact f.map_adj_iff.mpr (show (matchingGraph t).Adj
        ⟨⟨0, by omega⟩, 0⟩ ⟨⟨0, by omega⟩, 1⟩ by simp)
    · rw [SimpleGraph.treeIndepNum_bot, Nat.cast_one,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hexp_nonpos : -(21 : ℝ) / 6 + (1 : ℝ) / 6 * (t : ℝ) ≤ 0 := by
        have : (t : ℝ) ≤ 21 := by exact_mod_cast (show t ≤ 21 by omega)
        linarith
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_nonpos).trans_eq
        (Real.rpow_zero 2)

private lemma two_mul_add_one_le_two_pow_succ : ∀ k : ℕ, 2 * k + 1 ≤ 2 ^ (k + 1)
  | 0 => by norm_num
  | k + 1 => by
    have ih := two_mul_add_one_le_two_pow_succ k
    have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega

private lemma sq_le_two_pow_add_two : ∀ k : ℕ, k ^ 2 ≤ 2 ^ (k + 2)
  | 0 => by norm_num
  | k + 1 =>
    calc
      (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ 2 ^ (k + 2) + 2 ^ (k + 1) :=
        Nat.add_le_add (sq_le_two_pow_add_two k) (two_mul_add_one_le_two_pow_succ k)
      _ ≤ 2 ^ (k + 2) + 2 ^ (k + 2) :=
        Nat.add_le_add_left (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)) _
      _ = 2 ^ (k + 1 + 2) := by ring

private lemma id_lt_two_pow : ∀ k : ℕ, k < 2 ^ k
  | 0 => by norm_num
  | k + 1 => by
    have ih := id_lt_two_pow k
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

private lemma exists_nat_poly_lt_two_pow (p : Polynomial ℝ) :
    ∃ m : ℕ, 4 ≤ m ∧ ∀ x : ℝ, 1 ≤ x → x ≤ 12 * (m : ℝ) → p.eval x < ((2 ^ m : ℕ) : ℝ) := by
  let S : ℝ := ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|
  let d := p.natDegree
  let B := ⌈S⌉₊ + 1
  let C := B * 12 ^ d + 1
  let k := C + d + 4
  let m := 2 ^ k
  have hm4 : 4 ≤ m := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hexp_bound : C + d * k ≤ m := by
    calc
      C + d * k = C + d * (C + d + 4) := rfl
      _ ≤ (C + d + 2) ^ 2 := by nlinarith
      _ ≤ 2 ^ (C + d + 2 + 2) := sq_le_two_pow_add_two (C + d + 2)
      _ = m := rfl
  have hlt_nat : C * m ^ d < 2 ^ m := by
    calc
      C * m ^ d < 2 ^ C * (2 ^ k) ^ d :=
        Nat.mul_lt_mul_of_pos_right (id_lt_two_pow C) (by positivity)
      _ = 2 ^ (C + d * k) := by rw [← pow_mul, ← pow_add, mul_comm k d]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hexp_bound
  refine ⟨m, hm4, fun x hx1 hxm ↦ ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have heval : p.eval x ≤ (B : ℝ) * x ^ d := by
    have hsum : p.eval x ≤ S * x ^ d := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc
        p.coeff i * x ^ i ≤ |p.coeff i| * x ^ i :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hx0 i)
        _ ≤ |p.coeff i| * x ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hi_le) (abs_nonneg _)
    have hSB : S ≤ (B : ℝ) := (Nat.le_ceil S).trans (by push_cast [B]; linarith)
    exact hsum.trans (mul_le_mul_of_nonneg_right hSB (pow_nonneg hx0 d))
  have hCmd : (B : ℝ) * x ^ d < ((C * m ^ d : ℕ) : ℝ) := by
    have hpow : x ^ d ≤ (12 * (m : ℝ)) ^ d := pow_le_pow_left₀ hx0 hxm d
    have hm_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := by exact_mod_cast (show 0 < m ^ d by positivity)
    calc
      (B : ℝ) * x ^ d ≤ (B : ℝ) * (12 * (m : ℝ)) ^ d :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ = ((B * 12 ^ d : ℕ) : ℝ) * ((m ^ d : ℕ) : ℝ) := by push_cast; ring
      _ < (C : ℝ) * ((m ^ d : ℕ) : ℝ) := by
        apply mul_lt_mul_of_pos_right _ hm_pos
        exact_mod_cast Nat.lt_succ_self (B * 12 ^ d)
      _ = ((C * m ^ d : ℕ) : ℝ) := by push_cast; rfl
  exact (heval.trans_lt hCmd).trans_le (by exact_mod_cast hlt_nat.le)

/-- Tree-independence number on `K_{t, t}`-free graphs cannot be upper-bounded by any polynomial
in both the induced matching treewidth `μ` and `t`. -/
theorem not_exists_two_var_poly_treeIndepNum_bound :
    ¬ ∃ p : Polynomial ℝ, ∀ (t μ : ℕ), 1 ≤ t → 1 ≤ μ →
      ∀ (N : ℕ) (G : SimpleGraph (Fin N)),
        G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) →
        G.inducedMatchingTreewidth ≤ μ →
        (G.treeIndepNum : ℝ) ≤ p.eval ((μ + t : ℕ) : ℝ) := by
  rintro ⟨p, hp⟩
  obtain ⟨m, hm4, hm_lt⟩ := exists_nat_poly_lt_two_pow p
  let t := 6 * m
  have ht21 : 21 ≤ t := by omega
  have ht1 : 1 ≤ t := by omega
  obtain ⟨n, G₀, -, hbic₀, hmat₀, htree₀⟩ :=
    exists_bipartite_bicliqueFree_matchingFree_treeIndepNum_ge ht21
  obtain ⟨G, ⟨e⟩⟩ := reindex_sum_fin_graph G₀
  have htw : G.inducedMatchingTreewidth ≤ t :=
    (inducedMatchingTreewidth_lt_of_isInducedSubgraphFree_matchingGraph ht1
      (isInducedSubgraphFree_of_iso e hmat₀)).le
  have hupper := hp t t ht1 ht1 (2 * n) G (isInducedSubgraphFree_of_iso e hbic₀) htw
  have hlower : ((2 ^ m : ℕ) : ℝ) ≤ (G.treeIndepNum : ℝ) := by
    rw [e.treeIndepNum_eq]
    have hexp : (t : ℝ) / 6 = (m : ℝ) := by
      have : (t : ℝ) = 6 * (m : ℝ) := by exact_mod_cast (rfl : t = 6 * m)
      linarith
    calc
      ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
        rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      _ = (2 : ℝ) ^ ((t : ℝ) / 6) := by rw [hexp]
      _ ≤ (G₀.treeIndepNum : ℝ) := htree₀
  have hpoly_lt := hm_lt ((t + t : ℕ) : ℝ)
    (by exact_mod_cast (show 1 ≤ t + t by omega))
    (by exact_mod_cast (show t + t ≤ 12 * m by omega))
  exact hpoly_lt.not_ge (hlower.trans hupper)

end SeparatorAndLowerBound

/-! ### 5. Extraction Sharpness Remarks and Connections to Open Questions -/

section RemarksAndOpenQuestions

private lemma exists_cross_matching_of_expander {n t : ℕ} {E : Finset (Fin n × Fin n)}
    (htn : t ≤ n)
    (hexp : ∀ X ∈ Finset.powersetCard t Finset.univ, ∀ Y ∈ Finset.powersetCard t Finset.univ,
      ¬ Disjoint (X ×ˢ Y) E) :
    ∀ k ≤ n - t + 1, ∃ P : Finset (Fin n × Fin n),
      #P = k ∧ P ⊆ E ∧
        (P : Set (Fin n × Fin n)).Pairwise fun p q ↦ p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  intro k hk
  induction k with
  | zero => exact ⟨∅, Finset.card_empty, Finset.empty_subset E, by simp⟩
  | succ k ih =>
    obtain ⟨P, hP_card, hPE, hP_pair⟩ := ih (by omega)
    let U₁ : Finset (Fin n) := P.image Prod.fst
    let U₂ : Finset (Fin n) := P.image Prod.snd
    have hU₁ : t ≤ #(Finset.univ \ U₁) := by
      have hle : #U₁ ≤ k := hP_card ▸ Finset.card_image_le
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
    have hU₂ : t ≤ #(Finset.univ \ U₂) := by
      have hle : #U₂ ≤ k := hP_card ▸ Finset.card_image_le
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq hU₁
    obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hU₂
    obtain ⟨⟨a, b⟩, habXY, habE⟩ := Finset.not_disjoint_iff.mp (hexp X
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, hXcard⟩) Y
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Y, hYcard⟩))
    obtain ⟨haX, hbY⟩ := Finset.mem_product.mp habXY
    have haNot : a ∉ U₁ := (Finset.mem_sdiff.mp (hXsub haX)).2
    have hbNot : b ∉ U₂ := (Finset.mem_sdiff.mp (hYsub hbY)).2
    have habNotP : (a, b) ∉ P := fun hmem ↦ haNot (Finset.mem_image.mpr ⟨(a, b), hmem, rfl⟩)
    refine ⟨insert (a, b) P, Finset.card_insert_of_notMem habNotP ▸ congrArg Nat.succ hP_card,
      Finset.insert_subset_iff.mpr ⟨habE, hPE⟩, ?_⟩
    rw [Finset.coe_insert]
    refine hP_pair.insert fun q hq _ ↦ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro h; exact haNot (Finset.mem_image.mpr ⟨q, hq, h.symm⟩)
    · intro h; exact hbNot (Finset.mem_image.mpr ⟨q, hq, h.symm⟩)
    · intro h; exact haNot (Finset.mem_image.mpr ⟨q, hq, h⟩)
    · intro h; exact hbNot (Finset.mem_image.mpr ⟨q, hq, h⟩)

/-- Sharpness of bipartite induced-matching extraction: there is no polynomial `p` in `s + t`
such that every finite bipartite `K_{t, t}`-free graph containing a matching of size at least
`p(s + t)` contains an induced matching of size `s + 1`. -/
theorem not_exists_two_var_poly_matching_extraction_bound :
    ¬ ∃ p : Polynomial ℝ, ∀ (s t : ℕ), 1 ≤ s → 1 ≤ t →
      ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (M : Finset (Sym2 (Fin N))),
        G.IsBipartite →
        G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) →
        G.IsMatchingSet (M : Set (Sym2 (Fin N))) →
        p.eval ((s + t : ℕ) : ℝ) ≤ (#M : ℝ) →
        ∃ M' : Finset (Sym2 (Fin N)),
          #M' = s + 1 ∧ G.IsInducedMatching (M' : Set (Sym2 (Fin N))) := by
  rintro ⟨p, hp⟩
  obtain ⟨m, hm4, hm_lt⟩ := exists_nat_poly_lt_two_pow p
  let t := 6 * m
  let s := t - 1
  have ht21 : 21 ≤ t := by omega
  have hs1 : 1 ≤ s := by omega
  have ht1 : 1 ≤ t := by omega
  let n := randomBipartiteSide t
  have hn4 : 4 * t + 1 ≤ n := four_mul_add_one_le_randomBipartiteSide ht21
  obtain ⟨E, hbic₀, hmat₀, hexp⟩ := exists_good_bipartiteOfEdges ht21
  obtain ⟨P, hP_card, hPE, hP_pair⟩ := exists_cross_matching_of_expander (by omega) hexp
    (n - t + 1) le_rfl
  let G₀ := bipartiteOfEdges n E
  let edgeEmb : Fin n × Fin n ↪ Sym2 (Fin n ⊕ Fin n) :=
    ⟨fun q ↦ s(Sum.inl q.1, Sum.inr q.2), fun q₁ q₂ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, -⟩
      · exact Prod.ext (Sum.inl_injective h1) (Sum.inr_injective h2)
      · cases h1⟩
  let M₀ : Finset (Sym2 (Fin n ⊕ Fin n)) := P.map edgeEmb
  have hM₀_match : G₀.IsMatchingSet (M₀ : Set (Sym2 (Fin n ⊕ Fin n))) := by
    rw [SimpleGraph.isMatchingSet_iff]
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · obtain ⟨q, hqP, rfl⟩ := Finset.mem_map.mp he
      change s(Sum.inl q.1, Sum.inr q.2) ∈ G₀.edgeSet
      rw [SimpleGraph.mem_edgeSet]
      exact hPE hqP
    · obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_map.mp he₁
      obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_map.mp he₂
      obtain ⟨hne1, hne2⟩ := hP_pair hq₁ hq₂ (fun h ↦ hne (congrArg edgeEmb h))
      refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
      change v ∈ s(Sum.inl q₁.1, Sum.inr q₁.2) at hv₁
      change v ∈ s(Sum.inl q₂.1, Sum.inr q₂.2) at hv₂
      rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hv₂ with h | h
      · exact hne1 (Sum.inl_injective h)
      · cases h
      · cases h
      · exact hne2 (Sum.inr_injective h)
  obtain ⟨G, ⟨e⟩⟩ := reindex_sum_fin_graph G₀
  let M : Finset (Sym2 (Fin (2 * n))) :=
    M₀.map ⟨Sym2.map e.symm, Sym2.map.injective e.symm.injective⟩
  have hM_match : G.IsMatchingSet (M : Set (Sym2 (Fin (2 * n)))) := by
    have hcoe : (M : Set (Sym2 (Fin (2 * n)))) =
        Sym2.map e.symm '' (M₀ : Set (Sym2 (Fin n ⊕ Fin n))) := by ext; simp [M]
    rw [hcoe]; exact (e.symm.isMatchingSet_image_iff _).mpr hM₀_match
  have hG_bip : G.IsBipartite := by
    obtain ⟨c, hc⟩ := isBipartite_bipartiteOfEdges n E
    exact ⟨c ∘ e, fun hadj ↦ hc (e.map_adj_iff.mpr hadj)⟩
  have hM_card : #M = n - t + 1 := by simp [M, M₀, hP_card]
  have h2m_le : ((2 ^ m : ℕ) : ℝ) ≤ (#M : ℝ) := by
    have hrpow := rpow_div_six_le_randomBipartiteSide_sub ht21
    have hexp_t : (t : ℝ) / 6 = (m : ℝ) := by
      have : (t : ℝ) = 6 * (m : ℝ) := by exact_mod_cast (rfl : t = 6 * m)
      linarith
    have h2m_real : ((2 ^ m : ℕ) : ℝ) ≤ ((n : ℝ) - 2 * (t : ℝ)) / 2 := by
      calc
        ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
          rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
        _ = (2 : ℝ) ^ ((t : ℝ) / 6) := by rw [hexp_t]
        _ ≤ ((n : ℝ) - 2 * (t : ℝ)) / 2 := hrpow
    have hcast : (n : ℝ) ≤ 2 * (#M : ℝ) + 2 * (t : ℝ) := by
      exact_mod_cast (show n ≤ 2 * #M + 2 * t by omega)
    linarith
  have hpoly_le : p.eval ((s + t : ℕ) : ℝ) ≤ (#M : ℝ) :=
    (hm_lt ((s + t : ℕ) : ℝ)
      (by exact_mod_cast (show 1 ≤ s + t by omega))
      (by exact_mod_cast (show s + t ≤ 12 * m by omega))).le.trans h2m_le
  obtain ⟨M', hM'_card, hM'_ind⟩ := hp s t hs1 ht1 (2 * n) G M hG_bip
    (isInducedSubgraphFree_of_iso e hbic₀) hM_match hpoly_le
  have hmat_free : G.IsInducedSubgraphFree (matchingGraph t) :=
    isInducedSubgraphFree_of_iso e hmat₀
  rw [isInducedSubgraphFree_matchingGraph_iff] at hmat_free
  exact hmat_free ⟨M', by omega, hM'_ind⟩

/-- Exponential sharpness for extracting a joint independent set from `m = 2` independent sets in
a `K_{s, s}`-free graph (`s ≥ 21`): there exist a finite `K_{s, s}`-free graph `G` and two
disjoint independent sets `I₁, I₂` each of size `⌊2 ^ (s / 3)⌋₊ ≥ 2 ^ (s / 6)` such that no
independent set `I` of `G` satisfies `s ≤ (I ∩ I₁).ncard` and `s ≤ (I ∩ I₂).ncard`. -/
theorem exists_bicliqueFree_pair_indepSets_no_common_indepSet {s : ℕ} (hs : 21 ≤ s) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n ⊕ Fin n)) (I₁ I₂ : Set (Fin n ⊕ Fin n)),
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin s) (Fin s)) ∧
      G.IsIndepSet I₁ ∧ G.IsIndepSet I₂ ∧
      (2 : ℝ) ^ ((s : ℝ) / 6) ≤ (I₁.ncard : ℝ) ∧
      (2 : ℝ) ^ ((s : ℝ) / 6) ≤ (I₂.ncard : ℝ) ∧
      ¬ ∃ I : Set (Fin n ⊕ Fin n), G.IsIndepSet I ∧
        s ≤ (I ∩ I₁).ncard ∧ s ≤ (I ∩ I₂).ncard := by
  classical
  let n := randomBipartiteSide s
  obtain ⟨E, hbic, -, hexp⟩ := exists_good_bipartiteOfEdges hs
  let G := bipartiteOfEdges n E
  let I₁ : Set (Fin n ⊕ Fin n) := Set.range Sum.inl
  let I₂ : Set (Fin n ⊕ Fin n) := Set.range Sum.inr
  have hI₁_ind : G.IsIndepSet I₁ := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ hadj; exact not_bipartiteOfEdges_adj_inl_inl n E a b hadj
  have hI₂_ind : G.IsIndepSet I₂ := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ hadj; exact not_bipartiteOfEdges_adj_inr_inr n E a b hadj
  have hncard₁ : I₁.ncard = n := by
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hncard₂ : I₂.ncard = n := by
    rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hexp_n : (2 : ℝ) ^ ((s : ℝ) / 6) ≤ (n : ℝ) := by
    have hr := rpow_div_six_le_randomBipartiteSide_sub hs
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    change (2 : ℝ) ^ ((s : ℝ) / 6) ≤ ((n : ℝ) - 2 * (s : ℝ)) / 2 at hr
    linarith
  refine ⟨n, G, I₁, I₂, hbic, hI₁_ind, hI₂_ind,
    by rw [hncard₁]; exact hexp_n, by rw [hncard₂]; exact hexp_n, ?_⟩
  rintro ⟨I, hI_ind, hI₁_ge, hI₂_ge⟩
  let A : Finset (Fin n) := Finset.univ.filter fun a ↦ Sum.inl a ∈ I
  let B : Finset (Fin n) := Finset.univ.filter fun b ↦ Sum.inr b ∈ I
  have hA_card : s ≤ #A := by
    have h1 := ncard_sum_eq_add_card_filter n (I ∩ I₁)
    have hB0 : #(Finset.univ.filter fun b : Fin n ↦ Sum.inr b ∈ I ∩ I₁) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro b - ⟨-, a, h⟩; cases h
    have hA_eq : #(Finset.univ.filter fun a : Fin n ↦ Sum.inl a ∈ I ∩ I₁) = #A :=
      congrArg Finset.card (by ext a; simp [A, I₁])
    omega
  have hB_card : s ≤ #B := by
    have h2 := ncard_sum_eq_add_card_filter n (I ∩ I₂)
    have hA0 : #(Finset.univ.filter fun a : Fin n ↦ Sum.inl a ∈ I ∩ I₂) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro a - ⟨-, b, h⟩; cases h
    have hB_eq : #(Finset.univ.filter fun b : Fin n ↦ Sum.inr b ∈ I ∩ I₂) = #B :=
      congrArg Finset.card (by ext b; simp [B, I₂])
    omega
  obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq hA_card
  obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hB_card
  obtain ⟨⟨a, b⟩, habXY, habE⟩ := Finset.not_disjoint_iff.mp (hexp X
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, hXcard⟩) Y
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Y, hYcard⟩))
  obtain ⟨haX, hbY⟩ := Finset.mem_product.mp habXY
  exact hI_ind ((Finset.mem_filter.mp (hXsub haX)).2)
    ((Finset.mem_filter.mp (hYsub hbY)).2) (by simp) habE

/-- Under `SimpleGraph.InducedMatchingTreewidthPolyBicliqueConjecture.{u}`, for every `μ ≥ 21`
any polynomial `p` bounding `treeIndepNum` in terms of `t` on `K_{t, t}`-free graphs of induced
matching treewidth `≤ μ` must satisfy `(2 : ℝ) ^ ((μ : ℝ) / 6) ≤ p.eval (μ : ℝ)`, witnessing that
the dependence on `μ` in any such bound is at least exponential. -/
theorem exists_poly_eval_ge_exp_of_polyBicliqueConjecture.{u}
    (hConj : SimpleGraph.InducedMatchingTreewidthPolyBicliqueConjecture.{u})
    {μ : ℕ} (hμ : 21 ≤ μ) :
    ∃ p : Polynomial ℝ,
      (∀ {V : Type u} [Finite V] (G : SimpleGraph V) (t : ℕ), 1 ≤ t →
        G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) →
        G.inducedMatchingTreewidth ≤ μ → (G.treeIndepNum : ℝ) ≤ p.eval (t : ℝ)) ∧
      (2 : ℝ) ^ ((μ : ℝ) / 6) ≤ p.eval (μ : ℝ) := by
  have hμ1 : 1 ≤ μ := by omega
  obtain ⟨p, hp⟩ := (SimpleGraph.inducedMatchingTreewidthPolyBicliqueConjecture_iff.mp hConj) μ hμ1
  refine ⟨p, hp, ?_⟩
  obtain ⟨n, G₀, -, hbic₀, hmat₀, htree₀⟩ :=
    exists_bipartite_bicliqueFree_matchingFree_treeIndepNum_ge hμ
  let G : SimpleGraph (ULift.{u} (Fin n ⊕ Fin n)) := G₀.comap Equiv.ulift
  let e : G ≃g G₀ := { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
  have htw : G.inducedMatchingTreewidth ≤ μ :=
    (inducedMatchingTreewidth_lt_of_isInducedSubgraphFree_matchingGraph hμ1
      (isInducedSubgraphFree_of_iso e hmat₀)).le
  have hbound := hp G μ hμ1 (isInducedSubgraphFree_of_iso e hbic₀) htw
  rw [e.treeIndepNum_eq] at hbound
  exact htree₀.trans hbound

/-- Assuming `SimpleGraph.InducedMatchingTreewidthPolyBicliqueConjecture.{u}`, the equivalent
induced-biclique-number conjecture yields for every `μ ≥ 1` a polynomial `p` bounding
`G.treeIndepNum` in terms of `G.inducedBicliqueNum` across all finite
`(matchingGraph (μ + 1))`-free graphs, while attaining values `≥ 2 ^ (μ / 6)` below `μ` whenever
`21 ≤ μ`. -/
theorem exists_poly_bicliqueNum_bound_on_matchingFree_of_conjecture.{u}
    (hConj : SimpleGraph.InducedMatchingTreewidthPolyBicliqueConjecture.{u})
    {μ : ℕ} (hμ : 1 ≤ μ) :
    ∃ p : Polynomial ℝ,
      (∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree (matchingGraph (μ + 1)) →
        (G.treeIndepNum : ℝ) ≤ p.eval (G.inducedBicliqueNum : ℝ)) ∧
      (21 ≤ μ → ∃ s < μ, (2 : ℝ) ^ ((μ : ℝ) / 6) ≤ p.eval (s : ℝ)) := by
  have hEquiv :=
    SimpleGraph.inducedMatchingTreewidthPolyBicliqueConjecture_iff_bicliqueNumPoly.{u}.mp hConj
  obtain ⟨p, hp⟩ :=
    (SimpleGraph.inducedMatchingTreewidthBicliqueNumPolyConjecture_iff.mp hEquiv) μ hμ
  refine ⟨p, fun {V} _ G hfree ↦ ?_, fun hμ21 ↦ ?_⟩
  · have hlt :=
      inducedMatchingTreewidth_lt_of_isInducedSubgraphFree_matchingGraph (Nat.le_add_left 1 μ) hfree
    exact hp G (Nat.lt_succ_iff.mp hlt)
  · obtain ⟨n, G₀, -, hbic₀, hmat₀, htree₀⟩ :=
      exists_bipartite_bicliqueFree_matchingFree_treeIndepNum_ge hμ21
    let G : SimpleGraph (ULift.{u} (Fin n ⊕ Fin n)) := G₀.comap Equiv.ulift
    let e : G ≃g G₀ := { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
    have htw : G.inducedMatchingTreewidth ≤ μ :=
      (inducedMatchingTreewidth_lt_of_isInducedSubgraphFree_matchingGraph hμ
        (isInducedSubgraphFree_of_iso e hmat₀)).le
    have hs_lt : G.inducedBicliqueNum < μ :=
      (SimpleGraph.inducedBicliqueNum_lt_iff_isInducedSubgraphFree hμ).mpr
        (isInducedSubgraphFree_of_iso e hbic₀)
    refine ⟨G.inducedBicliqueNum, hs_lt, ?_⟩
    have hbound := hp G htw
    rw [e.treeIndepNum_eq] at hbound
    exact htree₀.trans hbound

/-- Every balanced bipartite model `bipartiteOfEdges n E` has chromatic number at most `2` and
clique number at most `2`, confirming that the exponential `treeIndepNum` lower-bound family is
uniformly `2`-colorable. -/
theorem chromaticNumber_toNat_bipartiteOfEdges_le_two (n : ℕ) (E : Finset (Fin n × Fin n)) :
    (bipartiteOfEdges n E).chromaticNumber.toNat ≤ 2 ∧
      (bipartiteOfEdges n E).cliqueNum ≤ 2 := by
  refine ⟨SimpleGraph.chromaticNumber_toNat_le_iff_colorable.mpr
    (isBipartite_bipartiteOfEdges n E), ?_⟩
  obtain ⟨S, hS⟩ := (bipartiteOfEdges n E).exists_isNClique_cliqueNum
  obtain ⟨c, hc⟩ := isBipartite_bipartiteOfEdges n E
  have hinj : Set.InjOn c (S : Set (Fin n ⊕ Fin n)) := fun u hu v hv heq ↦ by
    by_contra hne
    exact hc (hS.isClique hu hv hne) heq
  have hcard : #S ≤ 2 := by
    classical
    have h := Finset.card_image_of_injOn hinj
    have himg : #(S.image c) ≤ Fintype.card (Fin 2) := Finset.card_le_univ _
    rw [Fintype.card_fin] at himg
    omega
  simpa [hS.card_eq] using hcard

/-- Assuming `SimpleGraph.InducedMatchingTreewidthPolyChiBoundedConjecture.{u}`, for every
`μ ≥ 1` there exists a polynomial `p` such that every finite `(matchingGraph (μ + 1))`-free graph
`G` satisfies `(G.chromaticNumber.toNat : ℝ) ≤ p.eval (G.cliqueNum : ℝ)` and is
`⌊p.eval (G.cliqueNum : ℝ)⌋₊`-colorable. -/
theorem exists_poly_chiBounded_on_matchingFree_of_conjecture.{u}
    (hConj : SimpleGraph.InducedMatchingTreewidthPolyChiBoundedConjecture.{u})
    {μ : ℕ} (hμ : 1 ≤ μ) :
    ∃ p : Polynomial ℝ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (matchingGraph (μ + 1)) →
      (G.chromaticNumber.toNat : ℝ) ≤ p.eval (G.cliqueNum : ℝ) ∧
        G.Colorable ⌊p.eval (G.cliqueNum : ℝ)⌋₊ := by
  obtain ⟨p, hp⟩ :=
    (SimpleGraph.inducedMatchingTreewidthPolyChiBoundedConjecture_iff.mp hConj) μ hμ
  refine ⟨p, fun {V} _ G hfree ↦ ?_⟩
  have hlt :=
    inducedMatchingTreewidth_lt_of_isInducedSubgraphFree_matchingGraph (Nat.le_add_left 1 μ) hfree
  have hchi := hp G G.cliqueNum (Nat.lt_succ_iff.mp hlt) le_rfl
  exact ⟨hchi, SimpleGraph.chromaticNumber_toNat_le_iff_colorable.mp (Nat.le_floor hchi)⟩

end RemarksAndOpenQuestions

end Papers.arxiv_2511_03864
