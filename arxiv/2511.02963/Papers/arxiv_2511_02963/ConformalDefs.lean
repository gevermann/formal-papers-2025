module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walner Mendonça, Meysam Miralaei,
   Guilherme O. Mota, "Graphs with asymmetric Ramsey properties", arXiv:2511.02963v1,
   https://arxiv.org/abs/2511.02963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_02963/README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import PaperLib.Combinatorics.SimpleGraph.Density

/-!
# Linear and $k$-Conformal Uniform Hypergraphs, Pair-Covers, and Ramsey Avoidance

This module develops the combinatorial hypergraph definitions, Ramsey-equivalence predicates, and
deterministic lemmas underlying the construction of graphs with asymmetric Ramsey properties from
pruned uniform hypergraphs, formalized under standard Lean axioms after Walner Mendonça, Meysam
Miralaei, and Guilherme O. Mota, *"Graphs with asymmetric Ramsey properties"*,
`arXiv:2511.02963v1` (`https://arxiv.org/abs/2511.02963v1`).

1. **Linear and $k$-conformal uniform hypergraphs and primal graphs**: `IsLinear`,
   `IsCliqueConformal`, `isNClique_primalGraph_of_mem_edges`, `primalGraph_mono`, unique hyperedge
   containment of adjacent vertex pairs, upward propagation of conformality from `ℓ ≥ 3` to
   `k ≥ ℓ` in linear hypergraphs, and `K_k`-freeness of the primal graph when `r < k`.
2. **Deterministic Ramsey avoidance and Ramsey equivalence**: edge-coloring transfer from complete
   graphs showing linear `ℓ`-conformal `s`-uniform hypergraphs (`3 ≤ ℓ ≤ k`,
   `s < SimpleGraph.cliqueRamsey k ℓ`) avoid `(K_k, K_ℓ)`, the diagonal case
   `s = SimpleGraph.cliqueRamsey k k - 1`, and `IsRamseyEquivalent` / `IsRamseyEquivalent₂`.
3. **Pair-covers, pair-traces, and the $2$-density exponent bound**: `IsPairCover`,
   `perfectPairCover`, `IsNontrivialPairCover`, `pairTrace`, and `pairCoverAlpha`, proving
   `k - 2 ≤ pairCoverAlpha k 𝒞` via `SimpleGraph.maximalTwoDensity` on `K_k`.
4. **Deterministic alteration to linear $k$-conformal subhypergraphs**: `overlappingEdgePairs`,
   `coverRealizations`, and `exists_linear_isCliqueConformal_subhypergraph_card_ge`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2511_02963`:
- `IsLinear`, `isLinear_iff_card_inter_le_one`, `isLinear_mono`, `isLinear_empty`,
  `eq_of_isLinear_of_mem_of_mem_of_ne`, `toHypergraph_adj`, `toHypergraph_primalGraph_adj`,
  `isNClique_primalGraph_of_mem_edges`, `primalGraph_mono`
- `IsCliqueConformal`, `isCliqueConformal_iff`, `not_isNClique_primalGraph_empty`,
  `isCliqueConformal_empty_of_two_le`, `isCliqueConformal_empty_of_three_le`,
  `isCliqueConformal_of_isLinear_of_le`,
  `not_isContained_completeGraph_of_isCliqueConformal_of_lt`
- `not_isEdgeRamsey₂_primalGraph_of_isLinear_of_isCliqueConformal`,
  `not_isEdgeRamsey₂_diag_primalGraph_of_isLinear_of_isCliqueConformal`,
  `IsRamseyEquivalent`, `IsRamseyEquivalent₂`
- `IsPairCover`, `perfectPairCover`, `isPairCover_perfectPairCover`, `IsNontrivialPairCover`,
  `two_le_card_of_isNontrivialPairCover`, `isNontrivialPairCover_perfectPairCover`,
  `pairCoverAlpha`, `pairCoverAlpha_perfectPairCover`, `pairCoverAlpha_ge_sub_two`,
  `pairCoverAlpha_ge_sub_two_of_isNontrivialPairCover`
- `pairTrace`, `isPairCover_pairTrace_of_isClique`, `isNontrivialPairCover_pairTrace_of_isClique`,
  `overlappingEdgePairs`, `pair_mem_overlappingEdgePairs_iff`, `coverRealizations`,
  `exists_linear_isCliqueConformal_subhypergraph_card_ge`,
  `exists_nonempty_isLinear_isCliqueConformal_fin_five`

## Source correspondence

Corresponds to `main.tex`:
- Introduction (Ramsey equivalence): `IsRamseyEquivalent`, `IsRamseyEquivalent₂`.
- Sections `\label{sec:mono}` and `\label{sec:hyper}` (primal-graph cliques and monotonicity):
  `isNClique_primalGraph_of_mem_edges`, `primalGraph_mono`.
- Section `\label{sec:hyper}` (linear and $k$-conformal hypergraphs, pair-covers, pair-trace):
  `IsLinear`, `IsCliqueConformal`, `IsPairCover`, `perfectPairCover`, `IsNontrivialPairCover`,
  `pairTrace`.
- Claim `\label{claim:nice-upper-bound}`: `pairCoverAlpha`, `pairCoverAlpha_perfectPairCover`,
  `pairCoverAlpha_ge_sub_two`, `pairCoverAlpha_ge_sub_two_of_isNontrivialPairCover`.
- Theorem `\label{k-pair-Helly}`: `overlappingEdgePairs`,
  `coverRealizations`, `exists_linear_isCliqueConformal_subhypergraph_card_ge`.
- Theorems `\label{thm:part2}` and `\label{thm:generalization}`:
  `isCliqueConformal_of_isLinear_of_le`,
  `not_isEdgeRamsey₂_primalGraph_of_isLinear_of_isCliqueConformal`,
  `not_isEdgeRamsey₂_diag_primalGraph_of_isLinear_of_isCliqueConformal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02963

open TauCeti SimpleGraph Finset
open scoped Finset SimpleGraph

/-! ### 1. Linear and $k$-Conformal Uniform Hypergraphs and Primal Graphs -/

/-- An `r`-uniform hypergraph `H` is *linear* if any two distinct hyperedges of `H` share at most
one vertex, defined via `H.toHypergraph.IsLinear`. -/
def IsLinear {r : ℕ} {V : Type*} (H : UniformHypergraph r V) : Prop := H.toHypergraph.IsLinear

/-- Definitional unfolding of `IsLinear`. -/
theorem isLinear_def {r : ℕ} {V : Type*} (H : UniformHypergraph r V) :
    IsLinear H ↔ H.toHypergraph.IsLinear := Iff.rfl

/-- Finset intersection characterization of `IsLinear`: distinct hyperedges of `H` intersect in at
most one vertex. -/
theorem isLinear_iff_card_inter_le_one {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} :
    IsLinear H ↔ ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ → #(e₁ ∩ e₂) ≤ 1 := by
  rw [isLinear_def, Hypergraph.isLinear_def]
  constructor
  · intro hlin e₁ he₁ e₂ he₂ hne
    rw [Finset.card_le_one_iff]; intro u v hu hv
    obtain ⟨hu₁, hu₂⟩ := Finset.mem_inter.mp hu; obtain ⟨hv₁, hv₂⟩ := Finset.mem_inter.mp hv
    exact hlin (UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr he₁)
      (UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr he₂)
      (Finset.coe_injective.ne hne) ⟨hu₁, hu₂⟩ ⟨hv₁, hv₂⟩
  · intro hcard s₁ hs₁ s₂ hs₂ hsne u hu v hv
    rw [UniformHypergraph.toHypergraph_edgeSet] at hs₁ hs₂
    obtain ⟨e₁, he₁, rfl⟩ := hs₁; obtain ⟨e₂, he₂, rfl⟩ := hs₂
    exact Finset.card_le_one_iff.mp (hcard e₁ he₁ e₂ he₂ fun h ↦ hsne (congrArg SetLike.coe h))
      (Finset.mem_inter.mpr hu) (Finset.mem_inter.mpr hv)

/-- Subhypergraph monotonicity of `IsLinear`. -/
theorem isLinear_mono {r : ℕ} {V : Type*} {H₁ H₂ : UniformHypergraph r V}
    (hsub : H₁.edges ⊆ H₂.edges) (hlin : IsLinear H₂) : IsLinear H₁ := by
  rw [isLinear_def, Hypergraph.isLinear_def] at hlin ⊢
  intro s₁ hs₁ s₂ hs₂ hsne; rw [UniformHypergraph.toHypergraph_edgeSet] at hs₁ hs₂
  obtain ⟨e₁, he₁, rfl⟩ := hs₁; obtain ⟨e₂, he₂, rfl⟩ := hs₂
  exact hlin (UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr (hsub he₁))
    (UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr (hsub he₂)) hsne

/-- The empty `r`-uniform hypergraph is linear. -/
@[simp]
theorem isLinear_empty {r : ℕ} {V : Type*} : IsLinear (UniformHypergraph.empty r V) := by
  rw [isLinear_def, Hypergraph.isLinear_def]
  intro s hs; simp [UniformHypergraph.toHypergraph_edgeSet] at hs

/-- In a linear uniform hypergraph, any two distinct vertices `u ≠ v` belong together to at most
one hyperedge. -/
theorem eq_of_isLinear_of_mem_of_mem_of_ne {r : ℕ} {V : Type*} {H : UniformHypergraph r V}
    (hlin : IsLinear H) {e₁ e₂ : Finset V} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) {u v : V}
    (huv : u ≠ v) (hu₁ : u ∈ e₁) (hv₁ : v ∈ e₁) (hu₂ : u ∈ e₂) (hv₂ : v ∈ e₂) : e₁ = e₂ := by
  by_contra hne
  exact huv (Hypergraph.IsLinear.inter_subsingleton hlin
    (UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr he₁)
    (UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr he₂) (Finset.coe_injective.ne hne)
    ⟨hu₁, hu₂⟩ ⟨hv₁, hv₂⟩)

/-- Two vertices are adjacent in `H.toHypergraph` iff they lie in a common hyperedge of `H`. -/
theorem toHypergraph_adj {r : ℕ} {V : Type*} {H : UniformHypergraph r V} {u v : V} :
    H.toHypergraph.Adj u v ↔ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e := by
  simp only [Hypergraph.Adj, UniformHypergraph.toHypergraph_edgeSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨e, he, rfl⟩, hu, hv⟩ ↦ ⟨e, he, hu, hv⟩,
    fun ⟨e, he, hu, hv⟩ ↦ ⟨e, ⟨e, he, rfl⟩, hu, hv⟩⟩

/-- Two vertices are adjacent in `H.toHypergraph.primalGraph` iff they are distinct and lie in a
common hyperedge of `H.edges`. -/
theorem toHypergraph_primalGraph_adj {r : ℕ} {V : Type*} {H : UniformHypergraph r V} {u v : V} :
    H.toHypergraph.primalGraph.Adj u v ↔ u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e := by
  rw [Hypergraph.primalGraph_adj, toHypergraph_adj]

/-- Every hyperedge `E ∈ H.edges` of an `s`-uniform hypergraph `H` forms an `s`-clique in
`H.toHypergraph.primalGraph`. -/
theorem isNClique_primalGraph_of_mem_edges {s : ℕ} {V : Type*} {H : UniformHypergraph s V}
    {E : Finset V} (hE : E ∈ H.edges) : H.toHypergraph.primalGraph.IsNClique s E := by
  rw [SimpleGraph.isNClique_iff]
  refine ⟨fun u hu v hv huv ↦ Hypergraph.primalGraph_adj.mpr
    ⟨huv, (E : Set V), UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr hE, hu, hv⟩,
    H.edge_card E hE⟩

/-- Monotonicity of `H.toHypergraph.primalGraph` under hyperedge inclusion. -/
theorem primalGraph_mono {s : ℕ} {V : Type*} {H₀ H : UniformHypergraph s V}
    (h : H₀.edges ⊆ H.edges) : H₀.toHypergraph.primalGraph ≤ H.toHypergraph.primalGraph := by
  intro u v hadj; rw [Hypergraph.primalGraph_adj] at hadj ⊢
  obtain ⟨hne, e, he, hu, hv⟩ := hadj; rw [UniformHypergraph.toHypergraph_edgeSet] at he
  obtain ⟨f, hf, rfl⟩ := he
  exact ⟨hne, (f : Set V), UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr (h hf), hu, hv⟩

/-- An `r`-uniform hypergraph `H` is *`k`-conformal* (`IsCliqueConformal H k`) if every `k`-clique
in its primal graph `H.toHypergraph.primalGraph` is contained in some hyperedge `E ∈ H.edges`. -/
def IsCliqueConformal {r : ℕ} {V : Type*} (H : UniformHypergraph r V) (k : ℕ) : Prop :=
  ∀ S : Finset V, H.toHypergraph.primalGraph.IsNClique k S → ∃ E ∈ H.edges, S ⊆ E

/-- Definitional unfolding of `IsCliqueConformal`. -/
theorem isCliqueConformal_def {r : ℕ} {V : Type*} (H : UniformHypergraph r V) (k : ℕ) :
    IsCliqueConformal H k ↔
      ∀ S : Finset V, H.toHypergraph.primalGraph.IsNClique k S → ∃ E ∈ H.edges, S ⊆ E := Iff.rfl

/-- Characterization of `IsCliqueConformal` via `k`-cliques in the primal graph. -/
@[simp, grind =]
theorem isCliqueConformal_iff {r : ℕ} {V : Type*} {H : UniformHypergraph r V} {k : ℕ} :
    IsCliqueConformal H k ↔
      ∀ S : Finset V, H.toHypergraph.primalGraph.IsNClique k S → ∃ E ∈ H.edges, S ⊆ E := Iff.rfl

/-- For `2 ≤ k`, the primal graph of `UniformHypergraph.empty r V` has no `k`-cliques. -/
theorem not_isNClique_primalGraph_empty {r : ℕ} {V : Type*} {k : ℕ} (hk : 2 ≤ k) (S : Finset V) :
    ¬ (UniformHypergraph.empty r V).toHypergraph.primalGraph.IsNClique k S := by
  intro hS
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by rw [hS.card_eq]; omega)
  have hadj := (toHypergraph_primalGraph_adj.mp (hS.isClique hu hv huv)).2
  simp at hadj

/-- For `2 ≤ k`, the empty `r`-uniform hypergraph is vacuously `k`-conformal. -/
theorem isCliqueConformal_empty_of_two_le {r : ℕ} {V : Type*} {k : ℕ} (hk : 2 ≤ k) :
    IsCliqueConformal (UniformHypergraph.empty r V) k :=
  fun S hS ↦ (not_isNClique_primalGraph_empty hk S hS).elim

/-- For `3 ≤ k`, the empty `r`-uniform hypergraph is `k`-conformal. -/
theorem isCliqueConformal_empty_of_three_le {r : ℕ} {V : Type*} {k : ℕ} (hk : 3 ≤ k) :
    IsCliqueConformal (UniformHypergraph.empty r V) k :=
  isCliqueConformal_empty_of_two_le (by omega)

/-- **Upward conformality of linear uniform hypergraphs.** If `H` is linear and `ℓ`-conformal with
`3 ≤ ℓ ≤ k`, then `H` is `k`-conformal. -/
theorem isCliqueConformal_of_isLinear_of_le {r ℓ k : ℕ} {V : Type*} {H : UniformHypergraph r V}
    (hlin : IsLinear H) (hℓ : 3 ≤ ℓ) (hℓk : ℓ ≤ k) (hconf : IsCliqueConformal H ℓ) :
    IsCliqueConformal H k := by
  classical
  rw [isCliqueConformal_iff] at hconf ⊢; intro S hS
  obtain ⟨T₀, hT₀S, hT₀card⟩ := Finset.exists_subset_card_eq (hℓk.trans_eq hS.card_eq.symm)
  obtain ⟨E, hE, hT₀E⟩ := hconf T₀ ⟨hS.isClique.subset hT₀S, hT₀card⟩
  refine ⟨E, hE, fun z hzS ↦ ?_⟩
  by_cases hzT₀ : z ∈ T₀
  · exact hT₀E hzT₀
  · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < #T₀)
    have hcard_sdiff : 0 < #(T₀ \ {u, v}) := by
      have hle := Finset.card_le_card_sdiff_add_card (s := T₀) (t := {u, v})
      have hpair : #({u, v} : Finset V) = 2 := Finset.card_pair huv
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_sdiff
    obtain ⟨hwT₀, hwuv⟩ := Finset.mem_sdiff.mp hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwuv
    let T₁ : Finset V := insert z (T₀.erase w)
    have hT₁S : T₁ ⊆ S := Finset.insert_subset hzS ((Finset.erase_subset w T₀).trans hT₀S)
    have hT₁card : #T₁ = ℓ := by
      rw [Finset.card_insert_of_notMem (fun h ↦ hzT₀ (Finset.mem_of_mem_erase h)),
        Finset.card_erase_add_one hwT₀, hT₀card]
    obtain ⟨E', hE', hT₁E'⟩ := hconf T₁ ⟨hS.isClique.subset hT₁S, hT₁card⟩
    have huT₁ : u ∈ T₁ := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hwuv.1, hu⟩)
    have hvT₁ : v ∈ T₁ := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hwuv.2, hv⟩)
    have hEE' : E' = E := eq_of_isLinear_of_mem_of_mem_of_ne hlin hE' hE huv
      (hT₁E' huT₁) (hT₁E' hvT₁) (hT₀E hu) (hT₀E hv)
    exact hEE' ▸ hT₁E' (Finset.mem_insert_self z _)

/-- If `H : UniformHypergraph r V` is `k`-conformal and `r < k`, then its primal graph contains no
copy of `K_k`. -/
theorem not_isContained_completeGraph_of_isCliqueConformal_of_lt {r k : ℕ} {V : Type*}
    {H : UniformHypergraph r V} (hconf : IsCliqueConformal H k) (hrk : r < k) :
    ¬ ((⊤ : SimpleGraph (Fin k)) ⊑ H.toHypergraph.primalGraph) := by
  rintro ⟨f⟩
  let S : Finset V := Finset.univ.map f.toEmbedding
  have hScl : H.toHypergraph.primalGraph.IsNClique k S := by
    refine ⟨fun x hx y hy hxy ↦ ?_, by simp [S]⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hy
    exact f.toHom.map_adj (fun hij ↦ hxy (congrArg f hij))
  obtain ⟨E, hE, hSE⟩ := hconf S hScl
  have hle : k ≤ r := by
    calc k = #S := by simp [S]
      _ ≤ #E := Finset.card_le_card hSE
      _ = r := H.edge_card E hE
  omega

/-! ### 2. Deterministic Ramsey Avoidance and Ramsey Equivalence -/

private lemma localColor_eq_of_eq {s : ℕ} {V : Type*} (C₀ : TopEdgeLabeling (Fin s) (Fin 2))
    {H : UniformHypergraph s V} (φ : ∀ E : {E // E ∈ H.edges}, E.1 ≃ Fin s)
    {E₁ E₂ : {E // E ∈ H.edges}} (hE : E₁ = E₂) {x y : V} (hxy : x ≠ y)
    (hx₁ : x ∈ E₁.1) (hy₁ : y ∈ E₁.1) (hx₂ : x ∈ E₂.1) (hy₂ : y ∈ E₂.1) :
    C₀.get (φ E₁ ⟨x, hx₁⟩) (φ E₁ ⟨y, hy₁⟩)
      (fun h ↦ hxy (congrArg Subtype.val ((φ E₁).injective h))) =
    C₀.get (φ E₂ ⟨x, hx₂⟩) (φ E₂ ⟨y, hy₂⟩)
      (fun h ↦ hxy (congrArg Subtype.val ((φ E₂).injective h))) := by
  subst hE; rfl

/-- **Deterministic Ramsey avoidance of linear conformal hypergraphs.** If `3 ≤ ℓ ≤ k`,
`s < SimpleGraph.cliqueRamsey k ℓ`, and `H : UniformHypergraph s V` is linear and `ℓ`-conformal,
then `H.toHypergraph.primalGraph` is not two-color edge-Ramsey for `(K_k, K_ℓ)`. -/
theorem not_isEdgeRamsey₂_primalGraph_of_isLinear_of_isCliqueConformal {s k ℓ : ℕ} {V : Type*}
    (hℓ : 3 ≤ ℓ) (hℓk : ℓ ≤ k) (hs : s < SimpleGraph.cliqueRamsey k ℓ)
    {H : UniformHypergraph s V} (hlin : IsLinear H) (hconf : IsCliqueConformal H ℓ) :
    ¬ H.toHypergraph.primalGraph.IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin ℓ)) := by
  have hnotTop := SimpleGraph.lt_cliqueRamsey_iff.mp hs
  rw [SimpleGraph.isEdgeRamsey₂_iff] at hnotTop ⊢
  simp only [not_forall, not_or] at hnotTop ⊢
  obtain ⟨C₀, hC₀0, hC₀1⟩ := hnotTop
  let φ : ∀ E : {E // E ∈ H.edges}, E.1 ≃ Fin s := fun E ↦
    Fintype.equivFinOfCardEq ((Fintype.card_coe E.1).trans (H.edge_card E.1 E.2))
  let G := H.toHypergraph.primalGraph
  let pickE (x y : V) (hadj : G.Adj x y) : {E : Finset V // E ∈ H.edges ∧ x ∈ E ∧ y ∈ E} :=
    ⟨Classical.choose (toHypergraph_primalGraph_adj.mp hadj).2,
      Classical.choose_spec (toHypergraph_primalGraph_adj.mp hadj).2⟩
  let f (x y : V) (hadj : G.Adj x y) : Fin 2 :=
    let E := pickE x y hadj
    C₀.get (φ ⟨E.1, E.2.1⟩ ⟨x, E.2.2.1⟩) (φ ⟨E.1, E.2.1⟩ ⟨y, E.2.2.2⟩)
      (fun h ↦ hadj.ne (congrArg Subtype.val ((φ ⟨E.1, E.2.1⟩).injective h)))
  have hf_symm : ∀ (x y : V) (hadj : G.Adj x y), f y x hadj.symm = f x y hadj := by
    intro x y hadj
    let E₁ := pickE y x hadj.symm; let E₂ := pickE x y hadj
    have hEq : (⟨E₁.1, E₁.2.1⟩ : {E // E ∈ H.edges}) = ⟨E₂.1, E₂.2.1⟩ :=
      Subtype.ext (eq_of_isLinear_of_mem_of_mem_of_ne hlin E₁.2.1 E₂.2.1 hadj.ne
        E₁.2.2.2 E₁.2.2.1 E₂.2.2.1 E₂.2.2.2)
    change C₀.get (φ ⟨E₁.1, E₁.2.1⟩ ⟨y, E₁.2.2.1⟩) (φ ⟨E₁.1, E₁.2.1⟩ ⟨x, E₁.2.2.2⟩) _ =
      C₀.get (φ ⟨E₂.1, E₂.2.1⟩ ⟨x, E₂.2.2.1⟩) (φ ⟨E₂.1, E₂.2.1⟩ ⟨y, E₂.2.2.2⟩) _
    rw [localColor_eq_of_eq C₀ φ hEq hadj.ne.symm E₁.2.2.1 E₁.2.2.2 E₂.2.2.2 E₂.2.2.1,
      EdgeLabeling.get_comm]
  let C : G.EdgeLabeling (Fin 2) := EdgeLabeling.mk f hf_symm
  have htransfer : ∀ {m : ℕ} (c : Fin 2), IsCliqueConformal H m →
      (⊤ : SimpleGraph (Fin m)) ⊑ C.labelGraph c →
      (⊤ : SimpleGraph (Fin m)) ⊑ C₀.labelGraph c := by
    intro m c hconfm ⟨g⟩
    let S : Finset V := Finset.univ.map g.toEmbedding
    have hScl : G.IsNClique m S := by
      refine ⟨fun u hu v hv huv ↦ ?_, by simp [S]⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hu; obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hv
      exact C.labelGraph_le (g.toHom.map_adj (fun hij ↦ huv (congrArg g hij)))
    obtain ⟨E, hE, hSE⟩ := hconfm S hScl
    have hgE : ∀ i : Fin m, g i ∈ E := fun i ↦
      hSE (Finset.mem_map_of_mem g.toEmbedding (Finset.mem_univ i))
    let g₀ : Fin m → Fin s := fun i ↦ φ ⟨E, hE⟩ ⟨g i, hgE i⟩
    have hg₀_inj : Function.Injective g₀ := fun i j h ↦
      g.injective (congrArg Subtype.val ((φ ⟨E, hE⟩).injective h))
    refine ⟨⟨⟨g₀, fun {i j} hij ↦ ?_⟩, hg₀_inj⟩⟩
    obtain ⟨hadjG, hcol⟩ := (EdgeLabeling.labelGraph_adj (g i) (g j)).mp (g.toHom.map_adj hij)
    change C.get (g i) (g j) hadjG = c at hcol; rw [EdgeLabeling.get_mk] at hcol
    let Ep := pickE (g i) (g j) hadjG
    have hEp : (⟨Ep.1, Ep.2.1⟩ : {E // E ∈ H.edges}) = ⟨E, hE⟩ :=
      Subtype.ext (eq_of_isLinear_of_mem_of_mem_of_ne hlin Ep.2.1 hE hadjG.ne
        Ep.2.2.1 Ep.2.2.2 (hgE i) (hgE j))
    have hget : C₀.get (g₀ i) (g₀ j) (hg₀_inj.ne hij) = c := by
      rw [← hcol]
      exact (localColor_eq_of_eq C₀ φ hEp hadjG.ne Ep.2.2.1 Ep.2.2.2 (hgE i) (hgE j)).symm
    exact (TopEdgeLabeling.labelGraph_adj (g₀ i) (g₀ j)).mpr ⟨hg₀_inj.ne hij, hget⟩
  have hconfk := isCliqueConformal_of_isLinear_of_le hlin hℓ hℓk hconf
  exact ⟨C, fun h0 ↦ hC₀0 (htransfer 0 hconfk h0), fun h1 ↦ hC₀1 (htransfer 1 hconf h1)⟩

/-- **Diagonal Ramsey avoidance of linear $k$-conformal hypergraphs.** For `3 ≤ k` and
`s = SimpleGraph.cliqueRamsey k k - 1`, any linear `k`-conformal `s`-uniform hypergraph `H` has
primal graph avoiding monochromatic `K_k` in some two-coloring of its edges. -/
theorem not_isEdgeRamsey₂_diag_primalGraph_of_isLinear_of_isCliqueConformal {k : ℕ} {V : Type*}
    (hk : 3 ≤ k) {H : UniformHypergraph (SimpleGraph.cliqueRamsey k k - 1) V}
    (hlin : IsLinear H) (hconf : IsCliqueConformal H k) :
    ¬ H.toHypergraph.primalGraph.IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin k)) := by
  have hpos : 0 < SimpleGraph.cliqueRamsey k k :=
    lt_of_le_of_lt (Nat.zero_le _) (SimpleGraph.two_pow_div_two_lt_cliqueRamsey hk)
  exact not_isEdgeRamsey₂_primalGraph_of_isLinear_of_isCliqueConformal hk le_rfl (by omega)
    hlin hconf

/-- Two graphs `H₁` and `H₂` are *Ramsey-equivalent* (in universe `u`) if every finite graph `G`
on `V : Type u` satisfies `G → (H₁, H₁)` if and only if `G → (H₂, H₂)`. -/
def IsRamseyEquivalent.{u} {W₁ W₂ : Type*} (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.IsEdgeRamsey₂ H₁ H₁ ↔ G.IsEdgeRamsey₂ H₂ H₂

/-- Definitional unfolding of `IsRamseyEquivalent`. -/
theorem isRamseyEquivalent_def.{u} {W₁ W₂ : Type*} (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    IsRamseyEquivalent.{u} H₁ H₂ ↔ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      G.IsEdgeRamsey₂ H₁ H₁ ↔ G.IsEdgeRamsey₂ H₂ H₂ := Iff.rfl

/-- Characterization of `IsRamseyEquivalent`. -/
@[simp, grind =]
theorem isRamseyEquivalent_iff.{u} {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} :
    IsRamseyEquivalent.{u} H₁ H₂ ↔ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      G.IsEdgeRamsey₂ H₁ H₁ ↔ G.IsEdgeRamsey₂ H₂ H₂ := Iff.rfl

/-- Two pairs of graphs `(F₁, H₁)` and `(F₂, H₂)` are *Ramsey-equivalent* (in universe `u`) if
every finite graph `G` on `V : Type u` satisfies `G → (F₁, H₁)` if and only if `G → (F₂, H₂)`. -/
def IsRamseyEquivalent₂.{u} {W₁ U₁ W₂ U₂ : Type*} (F₁ : SimpleGraph W₁)
    (H₁ : SimpleGraph U₁) (F₂ : SimpleGraph W₂) (H₂ : SimpleGraph U₂) : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.IsEdgeRamsey₂ F₁ H₁ ↔ G.IsEdgeRamsey₂ F₂ H₂

/-- Definitional unfolding of `IsRamseyEquivalent₂`. -/
theorem isRamseyEquivalent₂_def.{u} {W₁ U₁ W₂ U₂ : Type*} (F₁ : SimpleGraph W₁)
    (H₁ : SimpleGraph U₁) (F₂ : SimpleGraph W₂) (H₂ : SimpleGraph U₂) :
    IsRamseyEquivalent₂.{u} F₁ H₁ F₂ H₂ ↔ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      G.IsEdgeRamsey₂ F₁ H₁ ↔ G.IsEdgeRamsey₂ F₂ H₂ := Iff.rfl

/-- Characterization of `IsRamseyEquivalent₂`. -/
@[simp, grind =]
theorem isRamseyEquivalent₂_iff.{u} {W₁ U₁ W₂ U₂ : Type*} {F₁ : SimpleGraph W₁}
    {H₁ : SimpleGraph U₁} {F₂ : SimpleGraph W₂} {H₂ : SimpleGraph U₂} :
    IsRamseyEquivalent₂.{u} F₁ H₁ F₂ H₂ ↔ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      G.IsEdgeRamsey₂ F₁ H₁ ↔ G.IsEdgeRamsey₂ F₂ H₂ := Iff.rfl

/-! ### 3. Pair-Covers and the $2$-Density Exponent Bound -/

/-- A finite family `𝒞` of subsets of `S` is a *pair-cover* of `S` if every `A ∈ 𝒞` is contained
in `S` and every pair of distinct elements `x ≠ y` in `S` lies in at least one `A ∈ 𝒞`. -/
def IsPairCover {V : Type*} (S : Finset V) (𝒞 : Finset (Finset V)) : Prop :=
  (∀ A ∈ 𝒞, A ⊆ S) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ A ∈ 𝒞, x ∈ A ∧ y ∈ A

/-- Definitional unfolding of `IsPairCover`. -/
theorem isPairCover_def {V : Type*} (S : Finset V) (𝒞 : Finset (Finset V)) :
    IsPairCover S 𝒞 ↔
      (∀ A ∈ 𝒞, A ⊆ S) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ A ∈ 𝒞, x ∈ A ∧ y ∈ A := Iff.rfl

/-- Characterization of `IsPairCover`. -/
@[simp, grind =]
theorem isPairCover_iff {V : Type*} {S : Finset V} {𝒞 : Finset (Finset V)} :
    IsPairCover S 𝒞 ↔
      (∀ A ∈ 𝒞, A ⊆ S) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ A ∈ 𝒞, x ∈ A ∧ y ∈ A := Iff.rfl

/-- `IsPairCover S 𝒞` is decidable when equality on `V` is decidable. -/
instance instDecidableIsPairCover {V : Type*} [DecidableEq V] (S : Finset V)
    (𝒞 : Finset (Finset V)) : Decidable (IsPairCover S 𝒞) :=
  decidable_of_iff' _ isPairCover_iff

/-- The *perfect pair-cover* `S.powersetCard 2` of `S`, consisting of all `2`-element subsets. -/
def perfectPairCover {V : Type*} (S : Finset V) : Finset (Finset V) := S.powersetCard 2

/-- Definitional unfolding of `perfectPairCover`. -/
theorem perfectPairCover_def {V : Type*} (S : Finset V) :
    perfectPairCover S = S.powersetCard 2 := by rfl

/-- Membership characterization for `perfectPairCover`. -/
@[simp, grind =]
theorem mem_perfectPairCover_iff {V : Type*} {S A : Finset V} :
    A ∈ perfectPairCover S ↔ A ⊆ S ∧ #A = 2 := by
  rw [perfectPairCover_def, Finset.mem_powersetCard]

/-- The cardinality of `perfectPairCover S` equals `(#S).choose 2`. -/
@[simp]
theorem card_perfectPairCover {V : Type*} (S : Finset V) :
    #(perfectPairCover S) = (#S).choose 2 := by
  rw [perfectPairCover_def, Finset.card_powersetCard]

/-- For every finset `S`, `perfectPairCover S` is a pair-cover of `S`. -/
theorem isPairCover_perfectPairCover {V : Type*} (S : Finset V) :
    IsPairCover S (perfectPairCover S) := by
  classical
  rw [isPairCover_iff]
  refine ⟨fun A hA ↦ (mem_perfectPairCover_iff.mp hA).1, fun x hx y hy hxy ↦ ?_⟩
  refine ⟨{x, y}, mem_perfectPairCover_iff.mpr ⟨fun z hz ↦ ?_, Finset.card_pair hxy⟩,
    Finset.mem_insert_self x {y}, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
  rcases Finset.mem_insert.mp hz with rfl | hz'
  · exact hx
  · exact Finset.mem_singleton.mp hz' ▸ hy

/-- A family `𝒞` is a *non-trivial pair-cover* of `S` if `IsPairCover S 𝒞` and `𝒞 ≠ {S}`. -/
def IsNontrivialPairCover {V : Type*} (S : Finset V) (𝒞 : Finset (Finset V)) : Prop :=
  IsPairCover S 𝒞 ∧ 𝒞 ≠ {S}

/-- Definitional unfolding of `IsNontrivialPairCover`. -/
theorem isNontrivialPairCover_def {V : Type*} (S : Finset V) (𝒞 : Finset (Finset V)) :
    IsNontrivialPairCover S 𝒞 ↔ IsPairCover S 𝒞 ∧ 𝒞 ≠ {S} := Iff.rfl

/-- Characterization of `IsNontrivialPairCover`. -/
@[simp, grind =]
theorem isNontrivialPairCover_iff {V : Type*} {S : Finset V} {𝒞 : Finset (Finset V)} :
    IsNontrivialPairCover S 𝒞 ↔ IsPairCover S 𝒞 ∧ 𝒞 ≠ {S} := Iff.rfl

/-- `IsNontrivialPairCover S 𝒞` is decidable when equality on `V` is decidable. -/
instance instDecidableIsNontrivialPairCover {V : Type*} [DecidableEq V] (S : Finset V)
    (𝒞 : Finset (Finset V)) : Decidable (IsNontrivialPairCover S 𝒞) :=
  decidable_of_iff' _ isNontrivialPairCover_iff

/-- Every non-trivial pair-cover `𝒞` of a set `S` with `3 ≤ #S` contains at least two subsets. -/
theorem two_le_card_of_isNontrivialPairCover {V : Type*} {S : Finset V} {𝒞 : Finset (Finset V)}
    (hS : 3 ≤ #S) (h𝒞 : IsNontrivialPairCover S 𝒞) : 2 ≤ #𝒞 := by
  classical
  obtain ⟨⟨hsub, hcov⟩, hne⟩ := h𝒞
  by_contra! hlt
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := Finset.one_lt_card.mp (by omega : 1 < #S)
  obtain ⟨A₀, hA₀, -⟩ := hcov x₀ hx₀ y₀ hy₀ hxy₀
  have hpos : 0 < #𝒞 := Finset.card_pos.mpr ⟨A₀, hA₀⟩
  obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp (by omega : #𝒞 = 1)
  have hAS : A = S := by
    refine Finset.Subset.antisymm (hsub A (mem_singleton_self A)) fun x hx ↦ ?_
    have herase : 0 < #(S.erase x) := by rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp herase
    obtain ⟨hyx, hyS⟩ := Finset.mem_erase.mp hy
    obtain ⟨B, hB, hxB, -⟩ := hcov x hx y hyS hyx.symm
    exact (Finset.mem_singleton.mp hB) ▸ hxB
  exact hne (hAS ▸ rfl)

/-- When `3 ≤ #S`, `perfectPairCover S` is a non-trivial pair-cover of `S`. -/
theorem isNontrivialPairCover_perfectPairCover {V : Type*} {S : Finset V} (hS : 3 ≤ #S) :
    IsNontrivialPairCover S (perfectPairCover S) := by
  refine ⟨isPairCover_perfectPairCover S, fun hEq ↦ ?_⟩
  have hcard := (mem_perfectPairCover_iff.mp (hEq ▸ Finset.mem_singleton_self S)).2
  omega

/-- The exponent functional `α(𝒞) = ((#𝒞 : ℝ) - 1) / m₂(K_k) + ∑ A ∈ 𝒞, ((#A : ℝ) - 2)` associated
to a family `𝒞` and target clique order `k`. -/
noncomputable def pairCoverAlpha {V : Type*} (k : ℕ) (𝒞 : Finset (Finset V)) : ℝ :=
  ((#𝒞 : ℝ) - 1) / (⊤ : SimpleGraph (Fin k)).maximalTwoDensity + ∑ A ∈ 𝒞, ((#A : ℝ) - 2)

/-- Definitional unfolding of `pairCoverAlpha`. -/
theorem pairCoverAlpha_def {V : Type*} (k : ℕ) (𝒞 : Finset (Finset V)) :
    pairCoverAlpha k 𝒞 = ((#𝒞 : ℝ) - 1) / (⊤ : SimpleGraph (Fin k)).maximalTwoDensity +
      ∑ A ∈ 𝒞, ((#A : ℝ) - 2) := by rfl

private lemma two_mul_choose_two_cast (n : ℕ) :
    (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have hnat : 2 * (m + 1).choose 2 = (m + 1) * m := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
    have hcast : ((2 * (m + 1).choose 2 : ℕ) : ℝ) = (((m + 1) * m : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    push_cast at hcast ⊢; linarith

/-- For `#S = k ≥ 3`, `pairCoverAlpha k (perfectPairCover S) = k - 2`. -/
theorem pairCoverAlpha_perfectPairCover {V : Type*} {S : Finset V} {k : ℕ} (hSk : #S = k)
    (hk : 3 ≤ k) : pairCoverAlpha k (perfectPairCover S) = (k : ℝ) - 2 := by
  rw [pairCoverAlpha_def, card_perfectPairCover, hSk,
    SimpleGraph.maximalTwoDensity_top (by simpa using hk), Fintype.card_fin]
  have hsum : ∑ A ∈ perfectPairCover S, ((#A : ℝ) - 2) = 0 :=
    Finset.sum_eq_zero fun A hA ↦ by rw [(mem_perfectPairCover_iff.mp hA).2]; norm_num
  rw [hsum, add_zero]
  have hkr : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hch := two_mul_choose_two_cast k
  rw [div_eq_iff (by linarith)]; nlinarith

/-- **Pair-cover $2$-density exponent lower bound.** For any `S` with `#S = k ≥ 3` and any
pair-cover `𝒞` of `S` with `∀ A ∈ 𝒞, 2 ≤ #A`, `(k : ℝ) - 2 ≤ pairCoverAlpha k 𝒞`. -/
theorem pairCoverAlpha_ge_sub_two {V : Type*} {S : Finset V} {𝒞 : Finset (Finset V)} {k : ℕ}
    (hSk : #S = k) (hk : 3 ≤ k) (hcov : IsPairCover S 𝒞) (hcard : ∀ A ∈ 𝒞, 2 ≤ #A) :
    (k : ℝ) - 2 ≤ pairCoverAlpha k 𝒞 := by
  classical
  set m : ℝ := (⊤ : SimpleGraph (Fin k)).maximalTwoDensity
  have hm : m = ((k : ℝ) + 1) / 2 := by
    simpa [m] using SimpleGraph.maximalTwoDensity_top (V := Fin k) (by simpa using hk)
  have hkr : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hm_pos : 0 < m := by linarith
  have hcov_pairs : S.powersetCard 2 ⊆ 𝒞.biUnion (fun A ↦ A.powersetCard 2) := by
    intro P hP
    obtain ⟨hPS, hP2⟩ := Finset.mem_powersetCard.mp hP
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP2
    obtain ⟨A, hA, hxA, hyA⟩ := hcov.2 x (hPS (Finset.mem_insert_self x {y}))
      y (hPS (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))) hxy
    refine Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_powersetCard.mpr ⟨fun z hz ↦ ?_, hP2⟩⟩
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hxA
    · exact Finset.mem_singleton.mp hz' ▸ hyA
  have hnat_sum : k.choose 2 ≤ ∑ A ∈ 𝒞, (#A).choose 2 := by
    calc k.choose 2 = #(S.powersetCard 2) := by rw [Finset.card_powersetCard, hSk]
      _ ≤ #(𝒞.biUnion (fun A ↦ A.powersetCard 2)) := Finset.card_le_card hcov_pairs
      _ ≤ ∑ A ∈ 𝒞, #(A.powersetCard 2) := Finset.card_biUnion_le
      _ = ∑ A ∈ 𝒞, (#A).choose 2 := by simp_rw [Finset.card_powersetCard]
  have hreal_sum : (k.choose 2 : ℝ) ≤ ∑ A ∈ 𝒞, (1 + m * ((#A : ℝ) - 2)) := by
    calc (k.choose 2 : ℝ) ≤ (∑ A ∈ 𝒞, (#A).choose 2 : ℕ) := Nat.cast_le.mpr hnat_sum
      _ = ∑ A ∈ 𝒞, ((#A).choose 2 : ℝ) := by push_cast; rfl
      _ ≤ ∑ A ∈ 𝒞, (1 + m * ((#A : ℝ) - 2)) := Finset.sum_le_sum fun A hA ↦ by
          have hA2 : (2 : ℝ) ≤ (#A : ℝ) := Nat.ofNat_le_cast.mpr (hcard A hA)
          have hAk : (#A : ℝ) ≤ (k : ℝ) :=
            Nat.cast_le.mpr ((Finset.card_le_card (hcov.1 A hA)).trans_eq hSk)
          have hAch := two_mul_choose_two_cast #A
          nlinarith
  have hexpand : ∑ A ∈ 𝒞, (1 + m * ((#A : ℝ) - 2)) =
      (#𝒞 : ℝ) + m * ∑ A ∈ 𝒞, ((#A : ℝ) - 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_one, ← Finset.mul_sum]
  have hkch := two_mul_choose_two_cast k
  have hk_id : (k.choose 2 : ℝ) - 1 = m * ((k : ℝ) - 2) := by nlinarith
  rw [pairCoverAlpha_def, show (⊤ : SimpleGraph (Fin k)).maximalTwoDensity = m from rfl]
  have hmul_le : ((k : ℝ) - 2 - ∑ A ∈ 𝒞, ((#A : ℝ) - 2)) * m ≤ (#𝒞 : ℝ) - 1 := by linarith
  have hdiv := (le_div_iff₀ hm_pos).mpr hmul_le
  linarith

/-- Specialization of `pairCoverAlpha_ge_sub_two` to non-trivial pair-covers whose members each
have size at least `2`. -/
theorem pairCoverAlpha_ge_sub_two_of_isNontrivialPairCover {V : Type*} {S : Finset V}
    {𝒞 : Finset (Finset V)} {k : ℕ} (h𝒞 : IsNontrivialPairCover S 𝒞) (hSk : #S = k) (hk : 3 ≤ k)
    (hcard : ∀ A ∈ 𝒞, 2 ≤ #A) : (k : ℝ) - 2 ≤ pairCoverAlpha k 𝒞 :=
  pairCoverAlpha_ge_sub_two hSk hk h𝒞.1 hcard

/-! ### 4. Pair-Traces and Deterministic Alteration to Linear Conformal Subhypergraphs -/

/-- The *pair-trace* `pairTrace H S = {E ∩ S : E ∈ H.edges, 2 ≤ #(E ∩ S)}` of a uniform hypergraph
`H` on a vertex subset `S`. -/
def pairTrace {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) (S : Finset V) :
    Finset (Finset V) :=
  (H.edges.image (· ∩ S)).filter (fun A ↦ 2 ≤ #A)

/-- Definitional unfolding of `pairTrace`. -/
theorem pairTrace_def {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    (S : Finset V) : pairTrace H S = (H.edges.image (· ∩ S)).filter (fun A ↦ 2 ≤ #A) := by rfl

/-- Membership characterization for `pairTrace`. -/
@[simp, grind =]
theorem mem_pairTrace_iff {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    {S A : Finset V} : A ∈ pairTrace H S ↔ (∃ E ∈ H.edges, E ∩ S = A) ∧ 2 ≤ #A := by
  simp [pairTrace_def]

/-- If `S` is a clique in `H.toHypergraph.primalGraph`, then `pairTrace H S` is a pair-cover. -/
theorem isPairCover_pairTrace_of_isClique {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {S : Finset V}
    (hcl : H.toHypergraph.primalGraph.IsClique (S : Set V)) : IsPairCover S (pairTrace H S) := by
  rw [isPairCover_iff]
  refine ⟨fun A hA ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · obtain ⟨⟨E, -, rfl⟩, -⟩ := mem_pairTrace_iff.mp hA
    exact Finset.inter_subset_right
  · obtain ⟨-, E, hE, hxE, hyE⟩ := toHypergraph_primalGraph_adj.mp (hcl hx hy hxy)
    have hxES : x ∈ E ∩ S := Finset.mem_inter.mpr ⟨hxE, hx⟩
    have hyES : y ∈ E ∩ S := Finset.mem_inter.mpr ⟨hyE, hy⟩
    exact ⟨E ∩ S, mem_pairTrace_iff.mpr ⟨⟨E, hE, rfl⟩,
      Finset.one_lt_card.mpr ⟨x, hxES, y, hyES, hxy⟩⟩, hxES, hyES⟩

/-- If `S` is a clique in `H.toHypergraph.primalGraph` not contained in any hyperedge of `H`, then
`pairTrace H S` is a non-trivial pair-cover of `S`. -/
theorem isNontrivialPairCover_pairTrace_of_isClique {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {S : Finset V}
    (hcl : H.toHypergraph.primalGraph.IsClique (S : Set V)) (hno : ∀ E ∈ H.edges, ¬ S ⊆ E) :
    IsNontrivialPairCover S (pairTrace H S) := by
  refine ⟨isPairCover_pairTrace_of_isClique hcl, fun hEq ↦ ?_⟩
  obtain ⟨⟨E, hE, hES⟩, -⟩ := mem_pairTrace_iff.mp (hEq ▸ Finset.mem_singleton_self S)
  exact hno E hE (fun x hx ↦ (Finset.mem_inter.mp (hES ▸ hx)).1)

/-- The finite set of unordered pairs `{e₁, e₂}` of distinct hyperedges of `H` sharing at least
two vertices. -/
def overlappingEdgePairs {s : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph s V) :
    Finset (Finset (Finset V)) :=
  (H.edges.powersetCard 2).filter (fun P ↦ ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → 2 ≤ #(e₁ ∩ e₂))

/-- Definitional unfolding of `overlappingEdgePairs`. -/
theorem overlappingEdgePairs_def {s : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph s V) :
    overlappingEdgePairs H = (H.edges.powersetCard 2).filter
      (fun P ↦ ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → 2 ≤ #(e₁ ∩ e₂)) := by rfl

/-- Membership characterization for `overlappingEdgePairs`. -/
@[simp, grind =]
theorem mem_overlappingEdgePairs_iff {s : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph s V} {P : Finset (Finset V)} :
    P ∈ overlappingEdgePairs H ↔
      (P ⊆ H.edges ∧ #P = 2) ∧ ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → 2 ≤ #(e₁ ∩ e₂) := by
  simp [overlappingEdgePairs_def]

/-- Explicit pair membership characterization for `overlappingEdgePairs H`. -/
theorem pair_mem_overlappingEdgePairs_iff {s : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph s V} {e₁ e₂ : Finset V} :
    {e₁, e₂} ∈ overlappingEdgePairs H ↔
      e₁ ∈ H.edges ∧ e₂ ∈ H.edges ∧ e₁ ≠ e₂ ∧ 2 ≤ #(e₁ ∩ e₂) := by
  rw [mem_overlappingEdgePairs_iff]
  by_cases hne : e₁ = e₂
  · subst hne; simp
  · rw [Finset.card_pair hne]
    refine ⟨fun ⟨⟨hsub, _⟩, hov⟩ ↦ ⟨hsub (Finset.mem_insert_self e₁ {e₂}),
      hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)), hne,
      hov e₁ (Finset.mem_insert_self e₁ {e₂})
        e₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)) hne⟩,
      fun ⟨he₁, he₂, _, h2⟩ ↦ ⟨⟨fun e he ↦ ?_, rfl⟩, fun a ha b hb hab ↦ ?_⟩⟩
    · rcases Finset.mem_insert.mp he with rfl | he'
      · exact he₁
      · exact Finset.mem_singleton.mp he' ▸ he₂
    · rcases Finset.mem_insert.mp ha with ha1 | ha2 <;>
        rcases Finset.mem_insert.mp hb with hb1 | hb2
      · exact (hab (ha1.trans hb1.symm)).elim
      · rw [ha1, Finset.mem_singleton.mp hb2]; exact h2
      · rw [Finset.mem_singleton.mp ha2, hb1, Finset.inter_comm]; exact h2
      · exact (hab ((Finset.mem_singleton.mp ha2).trans
          (Finset.mem_singleton.mp hb2).symm)).elim

/-- The finite family `{ℰ ∈ H.edges.powersetCard #𝒞 | ℰ.image (· ∩ S) = 𝒞}` of `#𝒞`-subsets of
`H.edges` whose traces on `S` realize `𝒞`. -/
def coverRealizations {s : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph s V)
    (S : Finset V) (𝒞 : Finset (Finset V)) : Finset (Finset (Finset V)) :=
  (H.edges.powersetCard #𝒞).filter (fun ℰ ↦ ℰ.image (· ∩ S) = 𝒞)

/-- Definitional unfolding of `coverRealizations`. -/
theorem coverRealizations_def {s : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph s V)
    (S : Finset V) (𝒞 : Finset (Finset V)) :
    coverRealizations H S 𝒞 =
      (H.edges.powersetCard #𝒞).filter (fun ℰ ↦ ℰ.image (· ∩ S) = 𝒞) := by rfl

/-- Membership characterization for `coverRealizations`. -/
@[simp, grind =]
theorem mem_coverRealizations_iff {s : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph s V} {S : Finset V} {𝒞 ℰ : Finset (Finset V)} :
    ℰ ∈ coverRealizations H S 𝒞 ↔ (ℰ ⊆ H.edges ∧ #ℰ = #𝒞) ∧ ℰ.image (· ∩ S) = 𝒞 := by
  simp [coverRealizations_def]

/-- **Deterministic hyperedge-deletion bound to linear $k$-conformal subhypergraphs.** Deleting at
most one hyperedge per overlapping pair in `overlappingEdgePairs H` and at most one hyperedge per
non-trivial pair-cover realization in `coverRealizations H S 𝒞` yields a linear `k`-conformal
subhypergraph `H₀` of `H` (`3 ≤ k`). -/
theorem exists_linear_isCliqueConformal_subhypergraph_card_ge {s k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (H : UniformHypergraph s V) (hk : 3 ≤ k) :
    ∃ H₀ : UniformHypergraph s V,
      H₀.edges ⊆ H.edges ∧ IsLinear H₀ ∧ IsCliqueConformal H₀ k ∧
      #H.edges ≤ #H₀.edges + #(overlappingEdgePairs H) +
        ∑ S ∈ (Finset.univ : Finset V).powersetCard k,
          ∑ 𝒞 ∈ (S.powerset.filter (fun A ↦ 2 ≤ #A)).powerset.filter
              (fun 𝒞 ↦ IsNontrivialPairCover S 𝒞),
            #(coverRealizations H S 𝒞) := by
  let del : Finset (Finset V) → Finset (Finset V) := fun B ↦
    if h : B.Nonempty then {Classical.choose h} else ∅
  have hdel_card : ∀ B : Finset (Finset V), #(del B) ≤ 1 := fun B ↦ by
    dsimp only [del]; split_ifs <;> simp
  have hdel_mem : ∀ {B : Finset (Finset V)} (h : B.Nonempty),
      Classical.choose h ∈ B ∧ Classical.choose h ∈ del B := fun {B} h ↦
    ⟨Classical.choose_spec h, by simp [del, h]⟩
  let ntCovers (S : Finset V) : Finset (Finset (Finset V)) :=
    (S.powerset.filter (fun A ↦ 2 ≤ #A)).powerset.filter (fun 𝒞 ↦ IsNontrivialPairCover S 𝒞)
  let D₁ : Finset (Finset V) := (overlappingEdgePairs H).biUnion del
  let D₂ : Finset (Finset V) :=
    ((Finset.univ : Finset V).powersetCard k).biUnion fun S ↦
      (ntCovers S).biUnion fun 𝒞 ↦ (coverRealizations H S 𝒞).biUnion del
  let H₀ : UniformHypergraph s V :=
    ⟨H.edges \ (D₁ ∪ D₂), fun e he ↦ H.edge_card e (Finset.sdiff_subset he)⟩
  refine ⟨H₀, Finset.sdiff_subset, ?_, ?_, ?_⟩
  · rw [isLinear_iff_card_inter_le_one]
    intro e₁ he₁ e₂ he₂ hne
    by_contra! hgt
    have hp : {e₁, e₂} ∈ overlappingEdgePairs H :=
      pair_mem_overlappingEdgePairs_iff.mpr
        ⟨Finset.sdiff_subset he₁, Finset.sdiff_subset he₂, hne, hgt⟩
    have hneP : ({e₁, e₂} : Finset (Finset V)).Nonempty := Finset.insert_nonempty e₁ {e₂}
    obtain ⟨heP, heDel⟩ := hdel_mem hneP
    have heD₁ : Classical.choose hneP ∈ D₁ := Finset.mem_biUnion.mpr ⟨{e₁, e₂}, hp, heDel⟩
    rcases Finset.mem_insert.mp heP with hEq | hEq'
    · exact (Finset.mem_sdiff.mp (hEq ▸ he₁)).2 (Finset.mem_union_left D₂ heD₁)
    · obtain hEq := Finset.mem_singleton.mp hEq'
      exact (Finset.mem_sdiff.mp (hEq ▸ he₂)).2 (Finset.mem_union_left D₂ heD₁)
  · rw [isCliqueConformal_iff]
    intro S hScl
    by_contra hno; push Not at hno
    have hSmem : S ∈ (Finset.univ : Finset V).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScl.card_eq⟩
    let 𝒞 : Finset (Finset V) := pairTrace H₀ S
    have h𝒞nt : IsNontrivialPairCover S 𝒞 :=
      isNontrivialPairCover_pairTrace_of_isClique hScl.isClique hno
    have h𝒞mem : 𝒞 ∈ ntCovers S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun A hA ↦ ?_, h𝒞nt⟩
      obtain ⟨⟨E, -, rfl⟩, hA2⟩ := mem_pairTrace_iff.mp hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hA2⟩
    have hEx : ∀ A : {A // A ∈ 𝒞}, ∃ E ∈ H₀.edges, E ∩ S = A.1 := fun A ↦
      (mem_pairTrace_iff.mp A.2).1
    let pickE (A : {A // A ∈ 𝒞}) : Finset V := Classical.choose (hEx A)
    have hpick_mem : ∀ A : {A // A ∈ 𝒞}, pickE A ∈ H₀.edges := fun A ↦
      (Classical.choose_spec (hEx A)).1
    have hpick_inter : ∀ A : {A // A ∈ 𝒞}, pickE A ∩ S = A.1 := fun A ↦
      (Classical.choose_spec (hEx A)).2
    have hpick_inj : Set.InjOn pickE (𝒞.attach : Set {A // A ∈ 𝒞}) := fun A _ B _ hAB ↦
      Subtype.ext ((hpick_inter A).symm.trans ((congrArg (· ∩ S) hAB).trans (hpick_inter B)))
    let ℰ : Finset (Finset V) := 𝒞.attach.image pickE
    have hℰ_sub_H₀ : ℰ ⊆ H₀.edges := fun E hE ↦ by
      obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp hE; exact hpick_mem A
    have hℰ_card : #ℰ = #𝒞 := by rw [Finset.card_image_of_injOn hpick_inj, Finset.card_attach]
    have hℰ_img : ℰ.image (· ∩ S) = 𝒞 := by
      rw [Finset.image_image, show ((· ∩ S) ∘ pickE) = Subtype.val from funext hpick_inter,
        Finset.attach_image_val]
    have hℰ_real : ℰ ∈ coverRealizations H S 𝒞 :=
      mem_coverRealizations_iff.mpr ⟨⟨hℰ_sub_H₀.trans Finset.sdiff_subset, hℰ_card⟩, hℰ_img⟩
    have h𝒞_two : 2 ≤ #𝒞 := two_le_card_of_isNontrivialPairCover (hScl.card_eq ▸ hk) h𝒞nt
    have hℰ_ne : ℰ.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨heℰ, heDel⟩ := hdel_mem hℰ_ne
    have heD₂ : Classical.choose hℰ_ne ∈ D₂ :=
      Finset.mem_biUnion.mpr ⟨S, hSmem, Finset.mem_biUnion.mpr
        ⟨𝒞, h𝒞mem, Finset.mem_biUnion.mpr ⟨ℰ, hℰ_real, heDel⟩⟩⟩
    exact (Finset.mem_sdiff.mp (hℰ_sub_H₀ heℰ)).2 (Finset.mem_union_right D₁ heD₂)
  · have hcov : H.edges ⊆ H₀.edges ∪ D₁ ∪ D₂ := fun e he ↦ by
      by_cases heD : e ∈ D₁ ∪ D₂
      · rcases Finset.mem_union.mp heD with h1 | h2
        · exact Finset.mem_union_left D₂ (Finset.mem_union_right H₀.edges h1)
        · exact Finset.mem_union_right _ h2
      · exact Finset.mem_union_left D₂ (Finset.mem_union_left D₁ (Finset.mem_sdiff.mpr ⟨he, heD⟩))
    have hD₁ : #D₁ ≤ #(overlappingEdgePairs H) := by
      calc #D₁ ≤ ∑ P ∈ overlappingEdgePairs H, #(del P) := Finset.card_biUnion_le
        _ ≤ ∑ _P ∈ overlappingEdgePairs H, 1 := Finset.sum_le_sum fun P _ ↦ hdel_card P
        _ = #(overlappingEdgePairs H) := by simp
    have hD₂ : #D₂ ≤ ∑ S ∈ (Finset.univ : Finset V).powersetCard k,
        ∑ 𝒞 ∈ ntCovers S, #(coverRealizations H S 𝒞) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun S _ ↦ ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun 𝒞 _ ↦ ?_)
      calc #((coverRealizations H S 𝒞).biUnion del)
          ≤ ∑ ℰ ∈ coverRealizations H S 𝒞, #(del ℰ) := Finset.card_biUnion_le
        _ ≤ ∑ _ℰ ∈ coverRealizations H S 𝒞, 1 := Finset.sum_le_sum fun ℰ _ ↦ hdel_card ℰ
        _ = #(coverRealizations H S 𝒞) := by simp
    have hunion1 : #H.edges ≤ #(H₀.edges ∪ D₁ ∪ D₂) := Finset.card_le_card hcov
    have hunion2 : #(H₀.edges ∪ D₁ ∪ D₂) ≤ #(H₀.edges ∪ D₁) + #D₂ := Finset.card_union_le _ _
    have hunion3 : #(H₀.edges ∪ D₁) ≤ #H₀.edges + #D₁ := Finset.card_union_le _ _
    dsimp only [ntCovers] at hD₂; omega

/-- Concrete `k = 3`, `s = 5` non-vacuity witness on `Fin 5`: `UniformHypergraph.complete 5` on
`Fin 5` has nonempty edge set, is linear and `3`-conformal, and its primal graph avoids
monochromatic `K₃` in some two-coloring since `5 < SimpleGraph.cliqueRamsey 3 3 = 6`. -/
theorem exists_nonempty_isLinear_isCliqueConformal_fin_five :
    ∃ H : UniformHypergraph 5 (Fin 5),
      H.edges.Nonempty ∧ IsLinear H ∧ IsCliqueConformal H 3 ∧
        ¬ H.toHypergraph.primalGraph.IsEdgeRamsey₂
          (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) := by
  let H : UniformHypergraph 5 (Fin 5) := UniformHypergraph.complete 5 (Fin 5)
  have hlin : IsLinear H := isLinear_iff_card_inter_le_one.mpr fun e₁ he₁ e₂ he₂ hne ↦ by
    have h1 : e₁ = Finset.univ :=
      Finset.eq_univ_of_card e₁ (UniformHypergraph.mem_edges_complete.mp he₁)
    have h2 : e₂ = Finset.univ :=
      Finset.eq_univ_of_card e₂ (UniformHypergraph.mem_edges_complete.mp he₂)
    exact (hne (h1.trans h2.symm)).elim
  have hconf : IsCliqueConformal H 3 := isCliqueConformal_iff.mpr fun S _ ↦
    ⟨Finset.univ, UniformHypergraph.mem_edges_complete.mpr (Fintype.card_fin 5),
      Finset.subset_univ S⟩
  have hs : 5 < SimpleGraph.cliqueRamsey 3 3 := by
    rw [SimpleGraph.cliqueRamsey_three_three]; decide
  exact ⟨H, ⟨Finset.univ, UniformHypergraph.mem_edges_complete.mpr (Fintype.card_fin 5)⟩,
    hlin, hconf,
    not_isEdgeRamsey₂_primalGraph_of_isLinear_of_isCliqueConformal
      (by decide) le_rfl hs hlin hconf⟩

end Papers.arxiv_2511_02963
