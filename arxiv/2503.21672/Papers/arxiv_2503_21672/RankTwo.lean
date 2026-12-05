module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Galliot, Valentin Gledel, Aline
   Parreau, "The Avoider-Enforcer game on hypergraphs of rank 3", arXiv:2503.21672,
   https://arxiv.org/abs/2503.21672. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21672.RankTwoStructure
public import Papers.arxiv_2503_21672.StrategicPrinciples

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FinCases

/-!
# Rank-2 Hypergraphs and Graphs (Section 3)

Complete outcome classification for Avoider–Enforcer games on finite simple graphs and finite
hypergraphs of rank at most `2`, corresponding to Section `\ref{sec:rank2}` of
`arXiv:2503.21672v1`:

- Subgraph monotonicity transport along `SimpleGraph.Copy` (`H ⊑ G`) via hypergraph images.
- Elementary graph outcomes (Proposition `\ref{prop:graphs}`): $P_1, P_2$ have outcome
  `.avoider`; the bull, $C_5$, and all pseudo-stars have outcome `.secondLast`; the 3-sunlet,
  $C_4$, and $2P_3$ have outcome `.enforcer`.
- Connected-component decomposition of `G.toHypergraph` over `Finset G.ConnectedComponent` via
  `theo_union`.
- Characterizations of `AvoiderWinsLast` (Proposition `\ref{prop:graphs_A}`),
  `AvoiderWinsSecondLast` (Proposition `\ref{prop:graphs_E}`), and full three-way outcome
  classification (Theorem `\ref{theo:graphs}`).
- Reduction of arbitrary finite rank-2 hypergraphs (`H.IsBounded 2`) to `2`-uniform hypergraphs
  via `0`-edges and `1`-edge deletions (`prop_one_edge_*`).

## Main declarations

- `Papers.arxiv_2503_21672.outcome_pathGraph_one`,
  `Papers.arxiv_2503_21672.outcome_pathGraph_two`,
  `Papers.arxiv_2503_21672.outcome_pathGraph_three`,
  `Papers.arxiv_2503_21672.outcome_twoP3Graph`,
  `Papers.arxiv_2503_21672.outcome_cycleGraph_four`,
  `Papers.arxiv_2503_21672.outcome_bullGraph`,
  `Papers.arxiv_2503_21672.outcome_threeSunletGraph`,
  `Papers.arxiv_2503_21672.outcome_isPseudoStar`,
  `Papers.arxiv_2503_21672.prop_graphs`
- `Papers.arxiv_2503_21672.outcome_toHypergraph_eq_avoider_iff_components`,
  `Papers.arxiv_2503_21672.outcome_toHypergraph_eq_secondLast_iff_components`,
  `Papers.arxiv_2503_21672.outcome_toHypergraph_eq_enforcer_iff_components`
- `Papers.arxiv_2503_21672.prop_graphs_A`, `Papers.arxiv_2503_21672.prop_graphs_E`,
  `Papers.arxiv_2503_21672.theo_graphs`
- `Papers.arxiv_2503_21672.outcome_toHypergraph_eq_avoider_iff`,
  `Papers.arxiv_2503_21672.outcome_toHypergraph_eq_enforcer_iff`,
  `Papers.arxiv_2503_21672.outcome_toHypergraph_eq_secondLast_iff`
- `Papers.arxiv_2503_21672.outcome_rank2_eq_avoider_iff`,
  `Papers.arxiv_2503_21672.outcome_rank2_eq_secondLast_iff`,
  `Papers.arxiv_2503_21672.outcome_rank2_eq_enforcer_iff`

## Source correspondence

- `main.tex` (`arXiv:2503.21672v1`, Section `\ref{sec:rank2}`,
  lines 480–596): Proposition `\ref{prop:graphs}`, Theorem `\ref{theo:graphs}`, Proposition
  `\ref{prop:graphs_A}`, Proposition `\ref{prop:graphs_E}`, and the rank-2 reduction to
  `2`-uniform hypergraphs via Proposition `\ref{prop:1-edge}`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Hypergraph SimpleGraph

namespace Papers.arxiv_2503_21672

section SubgraphMonotonicity

variable {U V W : Type*}

private noncomputable def hypergraphImageIso {H : Hypergraph U} {f : U → V}
    (hf : Function.Injective f) : H.Iso (H.image f) :=
  let eqv : V(H) ≃ V(H.image f) := Equiv.Set.image f V(H) hf
  Hypergraph.Iso.ofBijectiveEdges eqv
    (fun e he ↦ by
      have heV := H.subset_vertexSet_of_mem_edgeSet he
      have heq : Hypergraph.mapSet eqv e = f '' e := by
        ext w; rw [Hypergraph.mem_mapSet_iff]
        exact ⟨fun ⟨v, hve, hw⟩ ↦ ⟨v.1, hve, hw⟩,
          fun ⟨x, hxe, hw⟩ ↦ ⟨⟨x, heV hxe⟩, hxe, hw⟩⟩
      exact heq ▸ ⟨e, he, rfl⟩)
    (fun t ⟨e, he, ht⟩ ↦ by
      subst ht; have heV := H.subset_vertexSet_of_mem_edgeSet he
      suffices h : Hypergraph.mapSet eqv.symm (f '' e) = e by rwa [h]
      ext x; rw [Hypergraph.mem_mapSet_iff]
      refine ⟨fun ⟨w, ⟨z, hze, hfz⟩, hwx⟩ ↦ ?_,
        fun hxe ↦ ⟨⟨f x, ⟨x, heV hxe, rfl⟩⟩, ⟨x, hxe, rfl⟩,
          congrArg Subtype.val (eqv.symm_apply_apply ⟨x, heV hxe⟩)⟩⟩
      have hwz : eqv.symm w = ⟨z, heV hze⟩ := eqv.symm_apply_eq.mpr (Subtype.ext hfz.symm)
      exact (by simpa [hwz] using hwx : z = x) ▸ hze)

private lemma copy_image_isSubhypergraph {H : SimpleGraph U} {G : SimpleGraph V}
    (f : SimpleGraph.Copy H G) :
    (H.toHypergraph.image f).IsSubhypergraph G.toHypergraph := by
  refine ⟨by simp, fun t ht ↦ ?_⟩
  rcases Hypergraph.mem_edgeSet_image.mp ht with ⟨e, he, rfl⟩
  rcases (SimpleGraph.toHypergraph_edgeSet H ▸ he) with ⟨u, v, huv, rfl⟩
  have himg : (f '' ({u, v} : Set U) : Set V) = {f u, f v} := by simp
  rw [himg, SimpleGraph.pair_mem_toHypergraph_edgeSet_iff]
  exact f.toHom.map_rel huv

/-- Subgraph monotonicity for `EnforcerWinsLast` on `SimpleGraph.toHypergraph`. -/
theorem isContained_enforcerWinsLast [Finite V] {H : SimpleGraph U} {G : SimpleGraph V}
    (hsub : H ⊑ G) (hwin : EnforcerWinsLast H.toHypergraph) :
    EnforcerWinsLast G.toHypergraph := by
  obtain ⟨f⟩ := hsub
  exact prop_monotonicity_enforcerWinsLast (copy_image_isSubhypergraph f) (Set.toFinite _)
    ((iso_enforcerWinsLast_iff (hypergraphImageIso f.injective)).mp hwin)

/-- Subgraph monotonicity for `EnforcerWinsSecondLast` on `SimpleGraph.toHypergraph`. -/
theorem isContained_enforcerWinsSecondLast [Finite V] {H : SimpleGraph U} {G : SimpleGraph V}
    (hsub : H ⊑ G) (hwin : EnforcerWinsSecondLast H.toHypergraph) :
    EnforcerWinsSecondLast G.toHypergraph := by
  obtain ⟨f⟩ := hsub
  exact prop_monotonicity_enforcerWinsSecondLast (copy_image_isSubhypergraph f) (Set.toFinite _)
    ((iso_enforcerWinsSecondLast_iff (hypergraphImageIso f.injective)).mp hwin)

/-- Subgraph antitonicity for `AvoiderWinsLast` on `SimpleGraph.toHypergraph`. -/
theorem isContained_avoiderWinsLast {H : SimpleGraph U} {G : SimpleGraph V}
    (hsub : H ⊑ G) (hwin : AvoiderWinsLast G.toHypergraph) :
    AvoiderWinsLast H.toHypergraph := by
  obtain ⟨f⟩ := hsub
  exact (iso_avoiderWinsLast_iff (hypergraphImageIso f.injective)).mpr
    (avoiderWinsLast_of_isSubhypergraph (copy_image_isSubhypergraph f) hwin)

/-- Subgraph antitonicity for `AvoiderWinsSecondLast` on `SimpleGraph.toHypergraph`. -/
theorem isContained_avoiderWinsSecondLast {H : SimpleGraph U} {G : SimpleGraph V}
    (hsub : H ⊑ G) (hwin : AvoiderWinsSecondLast G.toHypergraph) :
    AvoiderWinsSecondLast H.toHypergraph := by
  obtain ⟨f⟩ := hsub
  exact (iso_avoiderWinsSecondLast_iff (hypergraphImageIso f.injective)).mpr
    (avoiderWinsSecondLast_of_isSubhypergraph (copy_image_isSubhypergraph f) hwin)

/-- Subgraph monotonicity for outcome `.enforcer` on `SimpleGraph.toHypergraph`. -/
theorem isContained_outcome_eq_enforcer [Finite V] {H : SimpleGraph U} {G : SimpleGraph V}
    (hsub : H ⊑ G) (h : outcome H.toHypergraph = .enforcer) :
    outcome G.toHypergraph = .enforcer :=
  outcome_eq_enforcer_iff.mpr
    (isContained_enforcerWinsLast hsub (outcome_eq_enforcer_iff.mp h))

/-- Subgraph antitonicity for outcome `.avoider` on `SimpleGraph.toHypergraph`. -/
theorem isContained_outcome_eq_avoider {H : SimpleGraph U} {G : SimpleGraph V}
    (hsub : H ⊑ G) (h : outcome G.toHypergraph = .avoider) :
    outcome H.toHypergraph = .avoider :=
  outcome_eq_avoider_iff.mpr
    (isContained_avoiderWinsLast hsub (outcome_eq_avoider_iff.mp h))

/-- Subgraph monotonicity for outcome `≠ .avoider` on `SimpleGraph.toHypergraph`. -/
theorem isContained_outcome_ne_avoider [Finite V] {H : SimpleGraph U} {G : SimpleGraph V}
    (hsub : H ⊑ G) (h : outcome H.toHypergraph ≠ .avoider) :
    outcome G.toHypergraph ≠ .avoider := by
  have hV : V(H.toHypergraph).Finite := by
    obtain ⟨f⟩ := hsub
    have : Finite U := Finite.of_injective f f.injective
    exact Set.toFinite _
  rw [Ne, outcome_eq_avoider_iff, avoiderWinsLast_iff_not_enforcerWinsSecondLast (Set.toFinite _),
    Classical.not_not]
  refine isContained_enforcerWinsSecondLast hsub ?_
  rwa [← Classical.not_not (a := EnforcerWinsSecondLast H.toHypergraph),
    ← avoiderWinsLast_iff_not_enforcerWinsSecondLast hV, ← outcome_eq_avoider_iff]

/-- Subgraph antitonicity for outcome `≠ .enforcer` on `SimpleGraph.toHypergraph`. -/
theorem isContained_outcome_ne_enforcer [Finite V] {H : SimpleGraph U} {G : SimpleGraph V}
    (hsub : H ⊑ G) (h : outcome G.toHypergraph ≠ .enforcer) :
    outcome H.toHypergraph ≠ .enforcer := by
  have hV : V(H.toHypergraph).Finite := by
    obtain ⟨f⟩ := hsub
    have : Finite U := Finite.of_injective f f.injective
    exact Set.toFinite _
  rw [Ne, outcome_eq_enforcer_iff, enforcerWinsLast_iff_not_avoiderWinsSecondLast hV,
    Classical.not_not]
  refine isContained_avoiderWinsSecondLast hsub ?_
  rwa [← Classical.not_not (a := AvoiderWinsSecondLast G.toHypergraph),
    ← enforcerWinsLast_iff_not_avoiderWinsSecondLast (Set.toFinite _), ← outcome_eq_enforcer_iff]

end SubgraphMonotonicity

section ElementaryGraphOutcomes

variable {V : Type*}

private lemma enforcerWins_false_of_singleton_edge {K : Hypergraph V} (a : V)
    (hV : V(K) = {a}) (he : {a} ∈ E(K)) : EnforcerWins false K :=
  .avoStep ⟨a, hV ▸ Set.mem_singleton a⟩ fun x hx ↦ by
    rw [hV, Set.mem_singleton_iff] at hx
    subst hx
    exact .base true (by simp [hV]) (mem_contractVertex_edgeSet_iff.mpr ⟨{x}, he, Set.sdiff_self⟩)

private lemma enforcerWins_false_of_pair_singletons {K : Hypergraph V} (a b : V) (hab : a ≠ b)
    (hV : V(K) = {a, b}) (ha : {a} ∈ E(K)) (hb : {b} ∈ E(K)) : EnforcerWins false K := by
  refine .avoStep ⟨a, hV ▸ Set.mem_insert a {b}⟩ fun x hx ↦ ?_
  rcases (by simpa [hV] using hx : x = a ∨ x = b) with rfl | rfl
  · exact enforcerWins_of_empty_mem (by rw [contractVertex_vertexSet, hV]; exact Set.toFinite _)
      (mem_contractVertex_edgeSet_iff.mpr ⟨{x}, ha, Set.sdiff_self⟩) true
  · exact enforcerWins_of_empty_mem (by rw [contractVertex_vertexSet, hV]; exact Set.toFinite _)
      (mem_contractVertex_edgeSet_iff.mpr ⟨{x}, hb, Set.sdiff_self⟩) true

private lemma avoiderWins_false_of_three_avoid {K : Hypergraph V} (a b c : V)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hV : V(K) = {a, b, c})
    (hcond : ∀ e ∈ E(K), c ∈ e ∨ ∃ u ∈ e, ∃ v ∈ e, u ≠ v) : AvoiderWins false K := by
  refine .enfStep ⟨a, hV ▸ Set.mem_insert a _⟩ fun y hy ↦ ?_
  have hitTwo : ∀ {y₀ x₁ x₂ : V}, y₀ ≠ x₁ → x₁ ≠ x₂ → y₀ ≠ x₂ → V(K) = {y₀, x₁, x₂} →
      (∀ e ∈ E(K), y₀ ∉ e → x₂ ∈ e) → AvoiderWins true (deleteVertex K y₀) :=
    fun {y₀ x₁ x₂} h1 h2 h3 hVy₀ hx₂ ↦
      .avoStep x₁ (by simp [hVy₀, h1.symm]) (.enfStep ⟨x₂, by
          simp only [contractVertex_vertexSet, deleteVertex_vertexSet, hVy₀, Set.mem_sdiff,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨⟨by simp, h3.symm⟩, h2.symm⟩⟩ fun z hz ↦ by
        have hzeq : z = x₂ := by
          simp only [contractVertex_vertexSet, deleteVertex_vertexSet, hVy₀, Set.mem_sdiff,
            Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          grind
        subst hzeq
        refine .base true (by
          ext v; simp only [deleteVertex_vertexSet, contractVertex_vertexSet, hVy₀, Set.mem_sdiff,
            Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          grind) fun hemp ↦ ?_
        obtain ⟨hcd, -⟩ := mem_deleteVertex_edgeSet_iff.mp hemp
        obtain ⟨e, he, he0⟩ := mem_contractVertex_edgeSet_iff.mp hcd
        obtain ⟨heK, hye⟩ := mem_deleteVertex_edgeSet_iff.mp he
        exact h2.symm (Set.mem_singleton_iff.mp
          (Set.sdiff_eq_empty.mp he0 (hx₂ e heK hye))))
  have htwo : ∀ {y₀ x₁ x₂ : V} (e : Set V), e ∈ E(K) → y₀ ∉ e → V(K) = {y₀, x₁, x₂} →
      (∃ u ∈ e, ∃ v ∈ e, u ≠ v) → x₂ ∈ e := fun e he hye hVy₀ ⟨u, hue, v, hve, huv⟩ ↦ by
    have hu := hVy₀ ▸ K.mem_vertexSet_of_mem_edgeSet he hue
    have hv := hVy₀ ▸ K.mem_vertexSet_of_mem_edgeSet he hve
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv; grind
  rcases (by simpa [hV] using hy : y = a ∨ y = b ∨ y = c) with hya | hyb | hyc
  · rw [hya]; exact hitTwo hab hbc hac hV fun e he hye ↦ (hcond e he).elim id (htwo e he hye hV)
  · have hV' : V(K) = {b, a, c} := by rw [hV]; ext v; simp [Set.mem_insert_iff]; tauto
    rw [hyb]; exact hitTwo hab.symm hac hbc hV'
      fun e he hye ↦ (hcond e he).elim id (htwo e he hye hV')
  · have hV' : V(K) = {c, a, b} := by rw [hV]; ext v; simp [Set.mem_insert_iff]; tauto
    rw [hyc]; exact hitTwo hac.symm hab hbc.symm hV'
      fun e he hye ↦ (hcond e he).elim (fun hc ↦ (hye hc).elim) (htwo e he hye hV')

/-- Outcome of the 1-vertex path $P_1$: $o(P_1) = \mathcal{A}$. -/
theorem outcome_pathGraph_one :
    outcome (SimpleGraph.pathGraph 1).toHypergraph = .avoider := by
  refine prop_pairing (Set.toFinite _) (P := ∅) ((isPairing_def _ _).mpr
    ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun e he ↦ ?_⟩)
  rcases (SimpleGraph.toHypergraph_edgeSet _ ▸ he) with ⟨u, v, huv, _⟩
  exact (huv.ne (Subsingleton.elim u v)).elim

/-- Outcome of the 2-vertex path $P_2$: $o(P_2) = \mathcal{A}$. -/
theorem outcome_pathGraph_two :
    outcome (SimpleGraph.pathGraph 2).toHypergraph = .avoider := by
  refine prop_pairing (Set.toFinite _) (P := {({0, 1} : Set (Fin 2))}) ((isPairing_def _ _).mpr
    ⟨?_, Set.pairwiseDisjoint_singleton _ _, fun e he ↦ ?_⟩)
  · rintro _ rfl; exact ⟨Set.subset_univ _, Set.ncard_pair (by decide)⟩
  · rcases (SimpleGraph.toHypergraph_edgeSet _ ▸ he) with ⟨u, v, huv, rfl⟩
    refine ⟨{0, 1}, rfl, ?_⟩
    fin_cases u <;> fin_cases v <;> first | exact (huv.ne rfl).elim | simp [Set.pair_comm]

/-- Any graph isomorphic to $P_1$ or $P_2$ has outcome $\mathcal{A}$. -/
theorem outcome_isP1OrP2Graph {G : SimpleGraph V} (h : IsP1OrP2Graph G) :
    outcome G.toHypergraph = .avoider :=
  ((isP1OrP2Graph_def G).mp h).elim
    (fun ⟨e⟩ ↦ (iso_outcome_eq (isoToHypergraphIso e)).trans outcome_pathGraph_one)
    (fun ⟨e⟩ ↦ (iso_outcome_eq (isoToHypergraphIso e)).trans outcome_pathGraph_two)

/-- Any finite graph whose connected components are all $P_1$ or $P_2$ admits a pairing and has
outcome $\mathcal{A}$. -/
theorem outcome_toHypergraph_eq_avoider_of_forall_isP1OrP2Graph [Finite V] {G : SimpleGraph V}
    (h : ∀ C : G.ConnectedComponent, IsP1OrP2Graph C.toSimpleGraph) :
    outcome G.toHypergraph = .avoider := by
  refine prop_pairing (Set.toFinite _) (P := E(G.toHypergraph)) ((isPairing_def _ _).mpr
    ⟨?_, ?_, fun e he ↦ ⟨e, he, Subset.rfl⟩⟩)
  · rintro _ ⟨u, v, huv, rfl⟩; exact ⟨Set.subset_univ _, Set.ncard_pair huv.ne⟩
  · intro e₁ he₁ e₂ he₂ hne
    change Disjoint e₁ e₂
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have hex : ∀ e ∈ E(G.toHypergraph), w ∈ e → ∃ z, G.Adj w z ∧ e = {w, z} := by
      rintro _ ⟨u, v, huv, rfl⟩ hw
      rcases hw with rfl | rfl
      · exact ⟨v, huv, rfl⟩
      · exact ⟨u, huv.symm, Set.pair_comm u w⟩
    obtain ⟨a, hwa, rfl⟩ := hex e₁ he₁ hw₁
    obtain ⟨b, hwb, rfl⟩ := hex e₂ he₂ hw₂
    have hab : a ≠ b := fun hEq ↦ hne (hEq ▸ rfl)
    exact ((not_pathGraph_three_isContained_iff_components G).mpr h)
      ((pathGraph_three_isContained_iff G).mpr ⟨w, a, b, hab, hwa, hwb⟩)

private lemma fin_mem_of_nodup_card {n : ℕ} {l : List (Fin n)} (hnd : l.Nodup)
    (hlen : l.length = n) (z : Fin n) : z ∈ l := by
  have hcard : l.toFinset.card = Fintype.card (Fin n) := by
    rw [List.card_toFinset, hnd.dedup, hlen, Fintype.card_fin]
  exact List.mem_toFinset.mp ((Finset.eq_univ_of_card l.toFinset hcard).symm ▸ Finset.mem_univ z)

/-- Outcome of the 3-vertex path $P_3$: $o(P_3) = \mathcal{SL}$. -/
theorem outcome_pathGraph_three :
    outcome (SimpleGraph.pathGraph 3).toHypergraph = .secondLast := by
  let P3 := (SimpleGraph.pathGraph 3).toHypergraph
  have ho : IsOdd P3 := (isOdd_def _).mpr ⟨Set.toFinite _, by
    rw [Hypergraph.order_def, SimpleGraph.toHypergraph_vertexSet, Set.ncard_univ, Nat.card_fin]
    exact ⟨1, rfl⟩⟩
  have hAs : AvoiderWinsSecondLast P3 := by
    refine prop_lastmove_avoider ⟨1, Set.mem_univ _, (iso_avoiderWinsLast_iff
      (deleteVertexToHypergraphIso (SimpleGraph.pathGraph 3) 1)).mpr ?_⟩
    refine outcome_eq_avoider_iff.mp ((outcome_eq_avoider_iff_first_and_second
      (Set.toFinite _)).mpr ⟨avoiderWins_of_edgeSet_empty (Set.toFinite _) ?_ true,
        avoiderWins_of_edgeSet_empty (Set.toFinite _) ?_ false⟩)
    all_goals
      ext e; simp only [SimpleGraph.toHypergraph_edgeSet, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, huv, -⟩
      simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
        Set.mem_ofPred_eq] at huv hu hv
      fin_cases u <;> fin_cases v <;> revert huv hu hv <;> decide
  have hEs : EnforcerWinsSecondLast P3 := by
    refine (enforcerWinsSecondLast_def _).mpr
      (Or.inr ⟨ho, .avoStep ⟨0, Set.mem_univ _⟩ fun x _ ↦ ?_⟩)
    have hit : ∀ (y z : Fin 3), x ≠ y → y ≠ z → x ≠ z → ({x, z} : Set (Fin 3)) ∈ E(P3) →
        EnforcerWins true (contractVertex P3 x) := fun y z hxy hyz hxz he ↦ by
      have huniv := fin_mem_of_nodup_card (l := [x, y, z]) (by simp [hxy, hyz, hxz]) rfl
      refine .enfStep y (by simp [P3, hxy.symm]) (enforcerWins_false_of_singleton_edge z
        (by
          ext v
          have hv : v = x ∨ v = y ∨ v = z := by simpa using huniv v
          simp only [deleteVertex_vertexSet, contractVertex_vertexSet,
            SimpleGraph.toHypergraph_vertexSet, Set.mem_sdiff, Set.mem_univ,
            Set.mem_singleton_iff, true_and, P3]
          rcases hv with rfl | rfl | rfl <;> grind)
        (mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr ⟨{x, z}, he,
          by ext v; simp [hxz]⟩, by simp [hyz]⟩))
    fin_cases x
    · exact hit 2 1 (by decide) (by decide) (by decide)
        (SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr (by decide))
    · exact hit 0 2 (by decide) (by decide) (by decide)
        (SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr (by decide))
    · exact hit 0 1 (by decide) (by decide) (by decide)
        (SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr (by decide))
  exact (outcome_eq_secondLast_iff ho.finite).mpr ⟨hAs, hEs⟩

/-- Outcome of $2P_3$: $o(2P_3) = \mathcal{E}$. -/
theorem outcome_twoP3Graph : outcome twoP3Graph.toHypergraph = .enforcer := by
  rw [sum_toHypergraph_eq_hypergraphSum, theo_union_sum (Set.toFinite _) (Set.toFinite _),
    outcome_pathGraph_three, unionOutcome_secondLast_self]

/-- Outcome of the 4-cycle $C_4$: $o(C_4) = \mathcal{E}$. -/
theorem outcome_cycleGraph_four :
    outcome (SimpleGraph.cycleGraph 4).toHypergraph = .enforcer := by
  have hEq : (SimpleGraph.cycleGraph 4).toHypergraph = figSecondPlayerEnforcerHypergraph := by
    ext e
    · simp [figSecondPlayerEnforcerHypergraph_vertexSet]
    · simp only [SimpleGraph.toHypergraph_edgeSet, Set.mem_ofPred_eq,
        figSecondPlayerEnforcerHypergraph_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, v, huv, rfl⟩
        fin_cases u <;> fin_cases v <;> dsimp at huv ⊢
        all_goals first
          | exact absurd huv (by decide)
          | exact Or.inl rfl
          | exact Or.inl (Set.pair_comm _ _)
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inl (Set.pair_comm _ _))
          | exact Or.inr (Or.inr (Or.inl rfl))
          | exact Or.inr (Or.inr (Or.inl (Set.pair_comm _ _)))
          | exact Or.inr (Or.inr (Or.inr rfl))
          | exact Or.inr (Or.inr (Or.inr (Set.pair_comm _ _)))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, 1, by decide, rfl⟩
        · exact ⟨1, 2, by decide, rfl⟩
        · exact ⟨2, 3, by decide, rfl⟩
        · exact ⟨3, 0, by decide, rfl⟩
  exact (congrArg outcome hEq).trans outcome_figSecondPlayerEnforcerHypergraph

/-- Outcome of the bull graph: $o(\text{bull}) = \mathcal{SL}$. -/
theorem outcome_bullGraph : outcome bullGraph.toHypergraph = .secondLast := by
  let B := bullGraph.toHypergraph
  have ho : IsOdd B := (isOdd_def _).mpr ⟨Set.toFinite _, by
    rw [Hypergraph.order_def, SimpleGraph.toHypergraph_vertexSet, Set.ncard_univ, Nat.card_fin]
    exact ⟨2, rfl⟩⟩
  have hEs : EnforcerWinsSecondLast B :=
    isContained_enforcerWinsSecondLast pathGraph_three_isContained_bullGraph
      ((outcome_eq_secondLast_iff (Set.toFinite _)).mp outcome_pathGraph_three).2
  have hAs : AvoiderWinsSecondLast B := by
    refine (avoiderWinsSecondLast_def _).mpr
      (Or.inr ⟨ho, .enfStep ⟨0, Set.mem_univ _⟩ fun w _ ↦ ?_⟩)
    have step : ∀ (p c a b : Fin 5), ([w, p, c, a, b] : List (Fin 5)).Nodup →
        (∀ u v, bullGraph.Adj u v → (u = p → v = c) ∧ (v = p → u = c)) →
        AvoiderWins true (deleteVertex B w) := by
      intro p c a b hnd hadj
      have huniv := fin_mem_of_nodup_card hnd rfl
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      rcases hnd with ⟨⟨hwp, hwc, hwa, hwb⟩, ⟨hpc, hpa, hpb⟩, ⟨hca, hcb⟩, hab, _⟩
      refine .avoStep p (by simp [B, Ne.symm hwp])
        (avoiderWins_false_of_three_avoid a b c hab (Ne.symm hcb) (Ne.symm hca) (by
          ext v
          have hv : v = w ∨ v = p ∨ v = c ∨ v = a ∨ v = b := by simpa using huniv v
          simp only [contractVertex_vertexSet, deleteVertex_vertexSet,
            SimpleGraph.toHypergraph_vertexSet, Set.mem_sdiff, Set.mem_univ,
            Set.mem_singleton_iff, true_and, Set.mem_insert_iff, B]
          rcases hv with rfl | rfl | rfl | rfl | rfl <;> grind) fun e he ↦ by
          obtain ⟨e₀, he₀, rfl⟩ := mem_contractVertex_edgeSet_iff.mp he
          obtain ⟨he₀B, -⟩ := mem_deleteVertex_edgeSet_iff.mp he₀
          rcases (SimpleGraph.toHypergraph_edgeSet _ ▸ he₀B) with ⟨u, v, huv, rfl⟩
          by_cases hpu : p = u
          · have hvc : v = c := (hadj u v huv).1 hpu.symm
            subst hvc
            exact Or.inl ⟨Set.mem_insert_of_mem u (Set.mem_singleton v), Ne.symm hpc⟩
          · by_cases hpv : p = v
            · have huc : u = c := (hadj u v huv).2 hpv.symm
              subst huc
              exact Or.inl ⟨Set.mem_insert u {v}, Ne.symm hpc⟩
            · exact Or.inr ⟨u, ⟨Set.mem_insert u {v}, fun h ↦ hpu h.symm⟩,
                v, ⟨Set.mem_insert_of_mem u (Set.mem_singleton v), fun h ↦ hpv h.symm⟩, huv.ne⟩)
    fin_cases w
    · exact step 4 1 2 3 (by decide) (by decide)
    · exact step 3 0 2 4 (by decide) (by decide)
    · exact step 3 0 1 4 (by decide) (by decide)
    · exact step 4 1 0 2 (by decide) (by decide)
    · exact step 3 0 1 2 (by decide) (by decide)
  exact (outcome_eq_secondLast_iff ho.finite).mpr ⟨hAs, hEs⟩

private lemma sdiff4_eq_pair {α : Type*} {s : Set α} {a b c d u v x y : α}
    (hs : s = {a, b, c, d})
    (hperm : ∀ z, z = a ∨ z = b ∨ z = c ∨ z = d ↔ z = u ∨ z = v ∨ z = x ∨ z = y)
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) :
    (s \ {x}) \ {y} = {u, v} := by
  rw [hs]; ext z
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, hperm z]
  exact ⟨fun ⟨⟨h, hx⟩, hy⟩ ↦ by rcases h with rfl | rfl | rfl | rfl <;> tauto,
    fun h ↦ by rcases h with rfl | rfl <;> tauto⟩

/-- Outcome of the 3-sunlet graph: $o(\text{3-sunlet}) = \mathcal{E}$. -/
theorem outcome_threeSunletGraph : outcome threeSunletGraph.toHypergraph = .enforcer := by
  let S := threeSunletGraph.toHypergraph
  have he : IsEven S := (isEven_def _).mpr ⟨Set.toFinite _, by
    rw [Hypergraph.order_def, SimpleGraph.toHypergraph_vertexSet, Set.ncard_univ, Nat.card_fin]
    exact ⟨3, rfl⟩⟩
  have hcyc : ∀ (c₀ p₀ c₁ c₂ q₁ q₂ : Fin 6),
      ([c₀, p₀, c₁, c₂, q₁, q₂] : List (Fin 6)).Nodup →
      threeSunletGraph.Adj c₀ c₁ → threeSunletGraph.Adj c₀ c₂ →
      threeSunletGraph.Adj c₁ q₁ → threeSunletGraph.Adj c₂ q₂ →
      EnforcerWins true (contractVertex S c₀) := by
    intro c₀ p₀ c₁ c₂ q₁ q₂ hnd h01 h02 h1q h2q
    have huniv := fin_mem_of_nodup_card hnd rfl
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases hnd with ⟨⟨h0p, h0c1, h0c2, h0q1, h0q2⟩, ⟨hpc1, hpc2, hpq1, hpq2⟩,
      ⟨hc12, hc1q1, hc1q2⟩, ⟨hc2q1, hc2q2⟩, hq12, _⟩
    have sing (w : Fin 6) (hw : threeSunletGraph.Adj c₀ w) (hw0 : w ≠ c₀) (hwp : w ≠ p₀) :
        ({w} : Set (Fin 6)) ∈ E(deleteVertex (contractVertex S c₀) p₀) :=
      mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr ⟨{c₀, w},
        SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr hw, by
          ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; grind⟩,
        fun h ↦ hwp (Set.mem_singleton_iff.mp h).symm⟩
    have pairE (u v : Fin 6) (huv : threeSunletGraph.Adj u v) (hu : u ≠ c₀) (hv : v ≠ c₀)
        (hup : u ≠ p₀) (hvp : v ≠ p₀) :
        ({u, v} : Set (Fin 6)) ∈ E(deleteVertex (contractVertex S c₀) p₀) :=
      mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr ⟨{u, v},
        SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr huv, by
          ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
            and_iff_left_iff_imp]; rintro (rfl | rfl) <;> assumption⟩,
        by rintro (rfl | rfl) <;> [exact hup rfl; exact hvp rfl]⟩
    have hV4 : V(deleteVertex (contractVertex S c₀) p₀) = {c₁, c₂, q₁, q₂} := by
      ext z
      have hz : z = c₀ ∨ z = p₀ ∨ z = c₁ ∨ z = c₂ ∨ z = q₁ ∨ z = q₂ := by simpa using huniv z
      simp only [deleteVertex_vertexSet, contractVertex_vertexSet,
        SimpleGraph.toHypergraph_vertexSet, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
        true_and, Set.mem_insert_iff, S]
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> grind
    refine .enfStep p₀ (by simp [S, Ne.symm h0p]) (.avoStep ⟨c₁, hV4 ▸ by simp⟩ fun a ha ↦ ?_)
    have hVcon (w : Fin 6) : V(contractVertex (deleteVertex (contractVertex S c₀) p₀) w) =
        V(deleteVertex (contractVertex S c₀) p₀) \ {w} := contractVertex_vertexSet _ w
    have ha' : a ∈ ({c₁, c₂, q₁, q₂} : Set (Fin 6)) := hV4 ▸ ha
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ha' :
        a = c₁ ∨ a = c₂ ∨ a = q₁ ∨ a = q₂) with ha_eq | ha_eq | ha_eq | ha_eq <;> subst a
    · exact enforcerWins_of_empty_mem (Set.toFinite _) (mem_contractVertex_edgeSet_iff.mpr
        ⟨{c₁}, sing c₁ h01 (Ne.symm h0c1) (Ne.symm hpc1), Set.sdiff_self⟩) true
    · exact enforcerWins_of_empty_mem (Set.toFinite _) (mem_contractVertex_edgeSet_iff.mpr
        ⟨{c₂}, sing c₂ h02 (Ne.symm h0c2) (Ne.symm hpc2), Set.sdiff_self⟩) true
    · refine .enfStep q₂ (by
        rw [hVcon, hV4]; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        grind) (enforcerWins_false_of_pair_singletons c₁ c₂ hc12 ?_ ?_ ?_)
      · rw [deleteVertex_vertexSet, hVcon]
        exact sdiff4_eq_pair hV4 (fun _ ↦ by tauto) hc1q1 hc1q2 hc2q1 hc2q2
      · exact mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr
          ⟨{c₁, q₁}, pairE c₁ q₁ h1q (Ne.symm h0c1) (Ne.symm h0q1) (Ne.symm hpc1) (Ne.symm hpq1),
            by
              ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
              grind⟩,
          by simp only [Set.mem_singleton_iff]; grind⟩
      · exact mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr
          ⟨{c₂}, sing c₂ h02 (Ne.symm h0c2) (Ne.symm hpc2), by
            ext z; simp only [Set.mem_sdiff, Set.mem_singleton_iff]; grind⟩,
          by simp only [Set.mem_singleton_iff]; grind⟩
    · refine .enfStep q₁ (by
        rw [hVcon, hV4]; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        grind) (enforcerWins_false_of_pair_singletons c₁ c₂ hc12 ?_ ?_ ?_)
      · rw [deleteVertex_vertexSet, hVcon]
        exact sdiff4_eq_pair hV4 (fun _ ↦ by tauto) hc1q2 hc1q1 hc2q2 hc2q1
      · exact mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr
          ⟨{c₁}, sing c₁ h01 (Ne.symm h0c1) (Ne.symm hpc1), by
            ext z; simp only [Set.mem_sdiff, Set.mem_singleton_iff]; grind⟩,
          by simp only [Set.mem_singleton_iff]; grind⟩
      · exact mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr
          ⟨{c₂, q₂}, pairE c₂ q₂ h2q (Ne.symm h0c2) (Ne.symm h0q2) (Ne.symm hpc2) (Ne.symm hpq2),
            by
              ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
              grind⟩,
          by simp only [Set.mem_singleton_iff]; grind⟩
  have hpen : ∀ (p₀ c₀ c₁ c₂ q₁ q₂ : Fin 6),
      ([p₀, c₀, c₁, c₂, q₁, q₂] : List (Fin 6)).Nodup →
      threeSunletGraph.Adj p₀ c₀ → threeSunletGraph.Adj c₁ c₂ → threeSunletGraph.Adj c₂ q₂ →
      EnforcerWins true (contractVertex S p₀) := by
    intro p₀ c₀ c₁ c₂ q₁ q₂ hnd hp0 h12 h2q
    have huniv := fin_mem_of_nodup_card hnd rfl
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases hnd with ⟨⟨hp0c0, hp0c1, hp0c2, hp0q1, hp0q2⟩, ⟨hc0c1, hc0c2, hc0q1, hc0q2⟩,
      ⟨hc12, hc1q1, hc1q2⟩, ⟨hc2q1, hc2q2⟩, hq12, _⟩
    have hc0E : ({c₀} : Set (Fin 6)) ∈ E(deleteVertex (contractVertex S p₀) q₁) :=
      mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr ⟨{p₀, c₀},
        SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr hp0, by
          ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; grind⟩,
        fun h ↦ hc0q1 (Set.mem_singleton_iff.mp h).symm⟩
    have pairE (u v : Fin 6) (huv : threeSunletGraph.Adj u v) (hu : u ≠ p₀) (hv : v ≠ p₀)
        (huq : u ≠ q₁) (hvq : v ≠ q₁) :
        ({u, v} : Set (Fin 6)) ∈ E(deleteVertex (contractVertex S p₀) q₁) :=
      mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr ⟨{u, v},
        SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr huv, by
          ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
            and_iff_left_iff_imp]; rintro (rfl | rfl) <;> assumption⟩,
        by rintro (rfl | rfl) <;> [exact huq rfl; exact hvq rfl]⟩
    have hV4 : V(deleteVertex (contractVertex S p₀) q₁) = {c₀, c₁, c₂, q₂} := by
      ext z
      have hz : z = p₀ ∨ z = c₀ ∨ z = c₁ ∨ z = c₂ ∨ z = q₁ ∨ z = q₂ := by simpa using huniv z
      simp only [deleteVertex_vertexSet, contractVertex_vertexSet,
        SimpleGraph.toHypergraph_vertexSet, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
        true_and, Set.mem_insert_iff, S]
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> grind
    refine .enfStep q₁ (by simp [S, Ne.symm hp0q1]) (.avoStep ⟨c₀, hV4 ▸ by simp⟩ fun a ha ↦ ?_)
    have hVcon (w : Fin 6) : V(contractVertex (deleteVertex (contractVertex S p₀) q₁) w) =
        V(deleteVertex (contractVertex S p₀) q₁) \ {w} := contractVertex_vertexSet _ w
    have ha' : a ∈ ({c₀, c₁, c₂, q₂} : Set (Fin 6)) := hV4 ▸ ha
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ha' :
        a = c₀ ∨ a = c₁ ∨ a = c₂ ∨ a = q₂) with ha_eq | ha_eq | ha_eq | ha_eq <;> subst a
    · exact enforcerWins_of_empty_mem (Set.toFinite _) (mem_contractVertex_edgeSet_iff.mpr
        ⟨{c₀}, hc0E, Set.sdiff_self⟩) true
    · refine .enfStep q₂ (by
        rw [hVcon, hV4]; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        grind) (enforcerWins_false_of_pair_singletons c₀ c₂ hc0c2 ?_ ?_ ?_)
      · rw [deleteVertex_vertexSet, hVcon]
        exact sdiff4_eq_pair hV4 (fun _ ↦ by tauto) hc0c1 hc0q2 (Ne.symm hc12) hc2q2
      · exact mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr
          ⟨{c₀}, hc0E, by
            ext z; simp only [Set.mem_sdiff, Set.mem_singleton_iff]; grind⟩,
          by simp only [Set.mem_singleton_iff]; grind⟩
      · exact mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr
          ⟨{c₁, c₂}, pairE c₁ c₂ h12 (Ne.symm hp0c1) (Ne.symm hp0c2) hc1q1 hc2q1, by
            ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; grind⟩,
          by simp only [Set.mem_singleton_iff]; grind⟩
    · refine .enfStep q₂ (by
        rw [hVcon, hV4]; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        grind) (enforcerWins_false_of_pair_singletons c₀ c₁ hc0c1 ?_ ?_ ?_)
      · rw [deleteVertex_vertexSet, hVcon]
        exact sdiff4_eq_pair hV4 (fun _ ↦ by tauto) hc0c2 hc0q2 hc12 hc1q2
      · exact mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr
          ⟨{c₀}, hc0E, by
            ext z; simp only [Set.mem_sdiff, Set.mem_singleton_iff]; grind⟩,
          by simp only [Set.mem_singleton_iff]; grind⟩
      · exact mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr
          ⟨{c₁, c₂}, pairE c₁ c₂ h12 (Ne.symm hp0c1) (Ne.symm hp0c2) hc1q1 hc2q1, by
            ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; grind⟩,
          by simp only [Set.mem_singleton_iff]; grind⟩
    · refine .enfStep c₁ (by
        rw [hVcon, hV4]; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        grind) (enforcerWins_false_of_pair_singletons c₀ c₂ hc0c2 ?_ ?_ ?_)
      · rw [deleteVertex_vertexSet, hVcon]
        exact sdiff4_eq_pair hV4 (fun _ ↦ by tauto) hc0q2 hc0c1 hc2q2 (Ne.symm hc12)
      · exact mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr
          ⟨{c₀}, hc0E, by
            ext z; simp only [Set.mem_sdiff, Set.mem_singleton_iff]; grind⟩,
          by simp only [Set.mem_singleton_iff]; grind⟩
      · exact mem_deleteVertex_edgeSet_iff.mpr ⟨mem_contractVertex_edgeSet_iff.mpr
          ⟨{c₂, q₂}, pairE c₂ q₂ h2q (Ne.symm hp0c2) (Ne.symm hp0q2) hc2q1 (Ne.symm hq12), by
            ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; grind⟩,
          by simp only [Set.mem_singleton_iff]; grind⟩
  refine outcome_eq_enforcer_iff.mpr
    ((enforcerWinsLast_def _).mpr (Or.inl ⟨he, .avoStep ⟨0, Set.mem_univ _⟩ fun a₁ _ ↦ ?_⟩))
  fin_cases a₁
  · exact hcyc 0 3 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hcyc 1 4 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hcyc 2 5 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hpen 3 0 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
  · exact hpen 4 1 0 2 3 5 (by decide) (by decide) (by decide) (by decide)
  · exact hpen 5 2 0 1 3 4 (by decide) (by decide) (by decide) (by decide)

/-- Every pseudo-star has outcome $\mathcal{SL}$. -/
theorem outcome_isPseudoStar {G : SimpleGraph V} (h : IsPseudoStar G) :
    outcome G.toHypergraph = .secondLast := by
  have : Finite V := ((isPseudoStar_def G).mp h).2.1
  have hEs : EnforcerWinsSecondLast G.toHypergraph :=
    isContained_enforcerWinsSecondLast (pathGraph_three_isContained_of_isPseudoStar h)
      ((outcome_eq_secondLast_iff (Set.toFinite _)).mp outcome_pathGraph_three).2
  obtain ⟨y, hy⟩ := h.exists_components_isP1OrP2Graph
  have hAs : AvoiderWinsSecondLast G.toHypergraph :=
    prop_lastmove_avoider ⟨y, Set.mem_univ _,
      (iso_avoiderWinsLast_iff (deleteVertexToHypergraphIso G y)).mpr
        (outcome_eq_avoider_iff.mp (outcome_toHypergraph_eq_avoider_of_forall_isP1OrP2Graph hy))⟩
  exact (outcome_eq_secondLast_iff (Set.toFinite _)).mpr ⟨hAs, hEs⟩

/-- Every `IsSLComponentGraph` ($C_5$, bull, or pseudo-star) has outcome $\mathcal{SL}$. -/
theorem outcome_isSLComponentGraph {G : SimpleGraph V} (h : IsSLComponentGraph G) :
    outcome G.toHypergraph = .secondLast := by
  rcases (isSLComponentGraph_def G).mp h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | hps
  · exact (iso_outcome_eq (isoToHypergraphIso e)).trans outcome_cycleGraph_five
  · exact (iso_outcome_eq (isoToHypergraphIso e)).trans outcome_bullGraph
  · exact outcome_isPseudoStar hps

/-- Proposition `\ref{prop:graphs}`: outcomes of $P_1, P_2$, the bull, $C_5$, pseudo-stars,
the 3-sunlet, $C_4$, and $2P_3$. -/
theorem prop_graphs :
    outcome (SimpleGraph.pathGraph 1).toHypergraph = .avoider ∧
    outcome (SimpleGraph.pathGraph 2).toHypergraph = .avoider ∧
    outcome bullGraph.toHypergraph = .secondLast ∧
    outcome (SimpleGraph.cycleGraph 5).toHypergraph = .secondLast ∧
    (∀ G : SimpleGraph V, IsPseudoStar G → outcome G.toHypergraph = .secondLast) ∧
    outcome threeSunletGraph.toHypergraph = .enforcer ∧
    outcome (SimpleGraph.cycleGraph 4).toHypergraph = .enforcer ∧
    outcome twoP3Graph.toHypergraph = .enforcer :=
  ⟨outcome_pathGraph_one, outcome_pathGraph_two, outcome_bullGraph, outcome_cycleGraph_five,
    fun _ h ↦ outcome_isPseudoStar h, outcome_threeSunletGraph, outcome_cycleGraph_four,
    outcome_twoP3Graph⟩

end ElementaryGraphOutcomes

section ComponentDecomposition

variable {V : Type*}

private def induceSuppEquiv (G : SimpleGraph V) (C : G.ConnectedComponent) :
    V(G.toHypergraph.induce C.supp) ≃ V(C.toSimpleGraph.toHypergraph) where
  toFun v := ⟨⟨v.1, v.2.2⟩, Set.mem_univ _⟩
  invFun w := ⟨w.1.1, Set.mem_univ _, w.1.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

private def induceSuppToHypergraphIso (G : SimpleGraph V) (C : G.ConnectedComponent) :
    (G.toHypergraph.induce C.supp).Iso C.toSimpleGraph.toHypergraph :=
  Hypergraph.Iso.ofBijectiveEdges (induceSuppEquiv G C)
    (fun e he ↦ by
      rw [Hypergraph.mem_induce_edgeSet_iff] at he
      rcases (SimpleGraph.toHypergraph_edgeSet G ▸ he.1) with ⟨u, v, huv, rfl⟩
      have hu : u ∈ C.supp := he.2 (Set.mem_insert u {v})
      have hv : v ∈ C.supp := he.2 (Set.mem_insert_of_mem u (Set.mem_singleton v))
      have heq : Hypergraph.mapSet (induceSuppEquiv G C) ({u, v} : Set V) =
          ({⟨u, hu⟩, ⟨v, hv⟩} : Set C) := by
        ext w; rw [Hypergraph.mem_mapSet_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨x, hxu | hxv, hEq⟩
          · exact Or.inl (Subtype.ext ((congrArg Subtype.val hEq).symm.trans hxu))
          · exact Or.inr (Subtype.ext
              ((congrArg Subtype.val hEq).symm.trans (Set.mem_singleton_iff.mp hxv)))
        · rintro (rfl | rfl)
          · exact ⟨⟨u, Set.mem_univ _, hu⟩, Or.inl rfl, rfl⟩
          · exact ⟨⟨v, Set.mem_univ _, hv⟩, Or.inr rfl, rfl⟩
      rw [heq, SimpleGraph.pair_mem_toHypergraph_edgeSet_iff]
      exact huv)
    (fun f hf ↦ by
      rcases (SimpleGraph.toHypergraph_edgeSet _ ▸ hf) with ⟨u, v, huv, rfl⟩
      have heq : Hypergraph.mapSet (induceSuppEquiv G C).symm ({u, v} : Set C) =
          ({u.1, v.1} : Set V) := by
        ext z; rw [Hypergraph.mem_mapSet_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨x, hxu | hxv, hEq⟩
          · exact Or.inl (hEq.symm.trans (congrArg Subtype.val hxu))
          · exact Or.inr (hEq.symm.trans (congrArg Subtype.val (Set.mem_singleton_iff.mp hxv)))
        · rintro (rfl | rfl)
          · exact ⟨⟨u, Set.mem_univ _⟩, Or.inl rfl, rfl⟩
          · exact ⟨⟨v, Set.mem_univ _⟩, Or.inr rfl, rfl⟩
      rw [heq, Hypergraph.mem_induce_edgeSet_iff, SimpleGraph.pair_mem_toHypergraph_edgeSet_iff]
      exact ⟨huv, Set.pair_subset u.2 v.2⟩)

private lemma outcome_induce_empty (G : SimpleGraph V) :
    outcome (G.toHypergraph.induce (⋃ C ∈ (∅ : Finset G.ConnectedComponent), C.supp)) =
      .avoider := by
  let H0 := G.toHypergraph.induce (⋃ C ∈ (∅ : Finset G.ConnectedComponent), C.supp)
  have hE : E(H0) = ∅ := by
    ext e
    simp only [H0, Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      Hypergraph.mem_induce_edgeSet_iff, Set.subset_empty_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro he rfl
    rcases (SimpleGraph.toHypergraph_edgeSet G ▸ he) with ⟨u, v, _, huv_eq⟩
    exact (huv_eq ▸ Set.mem_insert u {v} : u ∈ (∅ : Set V)).elim
  have hV : V(H0).Finite := by simp [H0]
  exact (outcome_eq_avoider_iff_first_and_second hV).mpr
    ⟨avoiderWins_of_edgeSet_empty hV hE true, avoiderWins_of_edgeSet_empty hV hE false⟩

private lemma outcome_induce_insert [Finite V] (G : SimpleGraph V)
    [DecidableEq G.ConnectedComponent] {C : G.ConnectedComponent}
    {S : Finset G.ConnectedComponent} (hCS : C ∉ S) :
    outcome (G.toHypergraph.induce (⋃ C' ∈ insert C S, C'.supp)) =
      unionOutcome (outcome C.toSimpleGraph.toHypergraph)
        (outcome (G.toHypergraph.induce (⋃ C' ∈ S, C'.supp))) := by
  let U : Set V := ⋃ C' ∈ S, C'.supp
  have hdisj : Disjoint V(G.toHypergraph.induce C.supp) V(G.toHypergraph.induce U) := by
    rw [Set.disjoint_left]
    rintro v ⟨_, hvC⟩ ⟨_, hvU⟩
    simp only [U, Set.mem_iUnion] at hvU
    obtain ⟨C', hC'S, hvC'⟩ := hvU
    have hne : C ≠ C' := fun h ↦ hCS (h ▸ hC'S)
    exact Set.disjoint_left.mp (G.pairwise_disjoint_supp_connectedComponent hne) hvC hvC'
  have hunion : G.toHypergraph.induce (⋃ C' ∈ insert C S, C'.supp) =
      hypergraphUnion (G.toHypergraph.induce C.supp) (G.toHypergraph.induce U) := by
    have hset : (⋃ C' ∈ insert C S, C'.supp) = C.supp ∪ U := by
      ext v
      simp only [U, Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
      constructor
      · rintro ⟨C', rfl | hC', hv⟩
        · exact Or.inl hv
        · exact Or.inr ⟨C', hC', hv⟩
      · rintro (hv | ⟨C', hC', hv⟩)
        · exact ⟨C, Or.inl rfl, hv⟩
        · exact ⟨C', Or.inr hC', hv⟩
    rw [hset]
    ext x
    · simp only [Hypergraph.induce_vertexSet, SimpleGraph.toHypergraph_vertexSet,
        hypergraphUnion_vertexSet, Set.univ_inter, Set.mem_union]
    · simp only [Hypergraph.mem_induce_edgeSet_iff, hypergraphUnion_edgeSet, Set.mem_union]
      refine ⟨?_, ?_⟩
      · rintro ⟨he, hesub⟩
        rcases (SimpleGraph.toHypergraph_edgeSet G ▸ he) with ⟨u, v, huv, rfl⟩
        have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
          SimpleGraph.ConnectedComponent.sound huv.reachable
        have hu : u ∈ C.supp ∪ U := hesub (Set.mem_insert u {v})
        rcases hu with huC | huU
        · have hCC : G.connectedComponentMk u = C :=
            (SimpleGraph.ConnectedComponent.mem_supp_iff C u).mp huC
          have hvC : v ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff C v).mpr
            (hCC ▸ hcomp.symm)
          exact Or.inl ⟨he, Set.pair_subset huC hvC⟩
        · simp only [U, Set.mem_iUnion] at huU
          obtain ⟨C', hC'S, huC'⟩ := huU
          have hCC' : G.connectedComponentMk u = C' :=
            (SimpleGraph.ConnectedComponent.mem_supp_iff C' u).mp huC'
          have hvC' : v ∈ C'.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff C' v).mpr
            (hCC' ▸ hcomp.symm)
          exact Or.inr ⟨he, Set.pair_subset
            (Set.mem_biUnion hC'S huC') (Set.mem_biUnion hC'S hvC')⟩
      · rintro (⟨he, hsub⟩ | ⟨he, hsub⟩)
        · exact ⟨he, hsub.trans Set.subset_union_left⟩
        · exact ⟨he, hsub.trans Set.subset_union_right⟩
  rw [hunion, theo_union (Set.toFinite _) (Set.toFinite _) hdisj,
    iso_outcome_eq (induceSuppToHypergraphIso G C)]

private lemma outcome_induce_components_eq_avoider [Finite V] (G : SimpleGraph V)
    (S : Finset G.ConnectedComponent) :
    outcome (G.toHypergraph.induce (⋃ C ∈ S, C.supp)) = .avoider ↔
      ∀ C ∈ S, outcome C.toSimpleGraph.toHypergraph = .avoider := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [outcome_induce_empty G]
    simp
  | @insert C S hCS ih =>
    rw [outcome_induce_insert G hCS]
    have htab (o₁ o₂ : Outcome) :
        unionOutcome o₁ o₂ = .avoider ↔ o₁ = .avoider ∧ o₂ = .avoider := by
      cases o₁ <;> cases o₂ <;> simp
    simp [htab, ih]

private lemma outcome_induce_components_eq_secondLast [Finite V] (G : SimpleGraph V)
    (S : Finset G.ConnectedComponent) :
    outcome (G.toHypergraph.induce (⋃ C ∈ S, C.supp)) = .secondLast ↔
      ∃ C₀ ∈ S, outcome C₀.toSimpleGraph.toHypergraph = .secondLast ∧
        ∀ C ∈ S, C ≠ C₀ → outcome C.toSimpleGraph.toHypergraph = .avoider := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [outcome_induce_empty G]
    simp
  | @insert C S hCS ih =>
    rw [outcome_induce_insert G hCS]
    have htab (o₁ o₂ : Outcome) :
        unionOutcome o₁ o₂ = .secondLast ↔
          (o₁ = .secondLast ∧ o₂ = .avoider) ∨ (o₁ = .avoider ∧ o₂ = .secondLast) := by
      cases o₁ <;> cases o₂ <;> simp
    rw [htab, outcome_induce_components_eq_avoider, ih]
    constructor
    · rintro (⟨hC, hS⟩ | ⟨hC, C₀, hC₀S, hC₀, hrest⟩)
      · refine ⟨C, Finset.mem_insert_self C S, hC, fun C' hC' hne ↦ ?_⟩
        exact hS C' ((Finset.mem_insert.mp hC').resolve_left hne)
      · refine ⟨C₀, Finset.mem_insert_of_mem hC₀S, hC₀, fun C' hC' hne ↦ ?_⟩
        rcases Finset.mem_insert.mp hC' with rfl | hC'S
        · exact hC
        · exact hrest C' hC'S hne
    · rintro ⟨C₀, hC₀, hC₀SL, hrest⟩
      rcases Finset.mem_insert.mp hC₀ with rfl | hC₀S
      · exact Or.inl ⟨hC₀SL, fun C' hC'S ↦ hrest C' (Finset.mem_insert_of_mem hC'S)
          (fun h ↦ hCS (h ▸ hC'S))⟩
      · refine Or.inr ⟨hrest C (Finset.mem_insert_self C S) (fun h ↦ hCS (h ▸ hC₀S)), C₀, hC₀S,
          hC₀SL, fun C' hC'S hne ↦ hrest C' (Finset.mem_insert_of_mem hC'S) hne⟩

private lemma outcome_induce_components_eq_enforcer [Finite V] (G : SimpleGraph V)
    (S : Finset G.ConnectedComponent) :
    outcome (G.toHypergraph.induce (⋃ C ∈ S, C.supp)) = .enforcer ↔
      (∃ C ∈ S, outcome C.toSimpleGraph.toHypergraph = .enforcer) ∨
        ∃ C₁ ∈ S, ∃ C₂ ∈ S, C₁ ≠ C₂ ∧
          outcome C₁.toSimpleGraph.toHypergraph ≠ .avoider ∧
          outcome C₂.toSimpleGraph.toHypergraph ≠ .avoider := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [outcome_induce_empty G]
    simp
  | @insert C S hCS ih =>
    rw [outcome_induce_insert G hCS]
    have htab (o₁ o₂ : Outcome) :
        unionOutcome o₁ o₂ = .enforcer ↔
          o₁ = .enforcer ∨ o₂ = .enforcer ∨ (o₁ ≠ .avoider ∧ o₂ ≠ .avoider) := by
      cases o₁ <;> cases o₂ <;> simp
    rw [htab, ih]
    constructor
    · rintro (hE | (⟨C', hC', hCE⟩ | ⟨C₁, hC₁, C₂, hC₂, hne, h1, h2⟩) | ⟨hCne, hSne⟩)
      · exact Or.inl ⟨C, Finset.mem_insert_self C S, hE⟩
      · exact Or.inl ⟨C', Finset.mem_insert_of_mem hC', hCE⟩
      · exact Or.inr ⟨C₁, Finset.mem_insert_of_mem hC₁, C₂, Finset.mem_insert_of_mem hC₂, hne,
          h1, h2⟩
      · have hnot : ¬ ∀ C' ∈ S, outcome C'.toSimpleGraph.toHypergraph = .avoider := by
          intro hall
          exact hSne ((outcome_induce_components_eq_avoider G S).mpr hall)
        push Not at hnot
        obtain ⟨C', hC'S, hC'ne⟩ := hnot
        exact Or.inr ⟨C, Finset.mem_insert_self C S, C', Finset.mem_insert_of_mem hC'S,
          fun h ↦ hCS (h ▸ hC'S), hCne, hC'ne⟩
    · rintro (⟨C', hC', hCE⟩ | ⟨C₁, hC₁, C₂, hC₂, hne, h1, h2⟩)
      · rcases Finset.mem_insert.mp hC' with rfl | hC'S
        · exact Or.inl hCE
        · exact Or.inr (Or.inl (Or.inl ⟨C', hC'S, hCE⟩))
      · rcases Finset.mem_insert.mp hC₁ with rfl | hC₁S <;>
          rcases Finset.mem_insert.mp hC₂ with rfl | hC₂S
        · exact (hne rfl).elim
        · refine Or.inr (Or.inr ⟨h1, fun hAv ↦ ?_⟩)
          exact h2 ((outcome_induce_components_eq_avoider G S).mp hAv C₂ hC₂S)
        · refine Or.inr (Or.inr ⟨h2, fun hAv ↦ ?_⟩)
          exact h1 ((outcome_induce_components_eq_avoider G S).mp hAv C₁ hC₁S)
        · exact Or.inr (Or.inl (Or.inr ⟨C₁, hC₁S, C₂, hC₂S, hne, h1, h2⟩))

private lemma finite_connectedComponent [Finite V] (G : SimpleGraph V) :
    Finite G.ConnectedComponent :=
  Finite.of_surjective G.connectedComponentMk fun C ↦
    let ⟨v, hv⟩ := C.nonempty_supp
    ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff C v).mp hv⟩

private lemma induce_univ_components_eq (G : SimpleGraph V) [Finite G.ConnectedComponent] :
    G.toHypergraph.induce
      (⋃ C ∈ (Set.toFinite (Set.univ : Set G.ConnectedComponent)).toFinset, C.supp) =
      G.toHypergraph := by
  have huniv :
      (⋃ C ∈ (Set.toFinite (Set.univ : Set G.ConnectedComponent)).toFinset, C.supp) =
        Set.univ := by
    ext v
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_univ, exists_true_left,
      iff_true]
    exact ⟨G.connectedComponentMk v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ v).mpr rfl⟩
  rw [huniv]
  ext x <;> simp

/-- Component decomposition for outcome `.avoider`: `o(G) = \mathcal{A}` iff every connected
component has outcome `.avoider`. -/
theorem outcome_toHypergraph_eq_avoider_iff_components [Finite V] (G : SimpleGraph V) :
    outcome G.toHypergraph = .avoider ↔
      ∀ C : G.ConnectedComponent, outcome C.toSimpleGraph.toHypergraph = .avoider := by
  classical
  have _ := finite_connectedComponent G
  let S := (Set.toFinite (Set.univ : Set G.ConnectedComponent)).toFinset
  have h := outcome_induce_components_eq_avoider G S
  rw [induce_univ_components_eq G] at h
  simpa [S] using h

/-- Component decomposition for outcome `.secondLast`: `o(G) = \mathcal{SL}` iff exactly one
connected component has outcome `.secondLast` and all others have outcome `.avoider`. -/
theorem outcome_toHypergraph_eq_secondLast_iff_components [Finite V] (G : SimpleGraph V) :
    outcome G.toHypergraph = .secondLast ↔
      ∃ C₀ : G.ConnectedComponent, outcome C₀.toSimpleGraph.toHypergraph = .secondLast ∧
        ∀ C : G.ConnectedComponent, C ≠ C₀ → outcome C.toSimpleGraph.toHypergraph = .avoider := by
  classical
  have _ := finite_connectedComponent G
  let S := (Set.toFinite (Set.univ : Set G.ConnectedComponent)).toFinset
  have h := outcome_induce_components_eq_secondLast G S
  rw [induce_univ_components_eq G] at h
  simpa [S] using h

/-- Component decomposition for outcome `.enforcer`: `o(G) = \mathcal{E}` iff some connected
component has outcome `.enforcer` or two distinct components both have outcome `≠ .avoider`. -/
theorem outcome_toHypergraph_eq_enforcer_iff_components [Finite V] (G : SimpleGraph V) :
    outcome G.toHypergraph = .enforcer ↔
      (∃ C : G.ConnectedComponent, outcome C.toSimpleGraph.toHypergraph = .enforcer) ∨
        ∃ C₁ C₂ : G.ConnectedComponent, C₁ ≠ C₂ ∧
          outcome C₁.toSimpleGraph.toHypergraph ≠ .avoider ∧
          outcome C₂.toSimpleGraph.toHypergraph ≠ .avoider := by
  classical
  have _ := finite_connectedComponent G
  let S := (Set.toFinite (Set.univ : Set G.ConnectedComponent)).toFinset
  have h := outcome_induce_components_eq_enforcer G S
  rw [induce_univ_components_eq G] at h
  simpa [S] using h

end ComponentDecomposition

section CompleteCharacterization

variable {V : Type*}

private lemma tfae_three {p₁ p₂ p₃ : Prop}
    (h13 : p₁ → p₃) (h32 : p₃ → p₂) (h21 : p₂ → p₁) :
    List.TFAE [p₁, p₂, p₃] := by
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    constructor <;> intro h <;> tauto

/-- Proposition `\ref{prop:graphs_A}`: for any finite simple graph `G`, the following are
equivalent: (1) Avoider wins on `G` as last player, (2) every connected component of `G` is
$P_1$ or $P_2$, and (3) `G` does not contain $P_3$ as a subgraph. -/
theorem prop_graphs_A [Finite V] (G : SimpleGraph V) :
    List.TFAE
      [AvoiderWinsLast G.toHypergraph,
       ∀ C : G.ConnectedComponent, IsP1OrP2Graph C.toSimpleGraph,
       ¬ (SimpleGraph.pathGraph 3 ⊑ G)] := by
  have h13 : AvoiderWinsLast G.toHypergraph → ¬ (SimpleGraph.pathGraph 3 ⊑ G) := by
    intro hA hp3
    have hP3 := outcome_eq_avoider_iff.mpr (isContained_avoiderWinsLast hp3 hA)
    rw [outcome_pathGraph_three] at hP3
    cases hP3
  have h32 : ¬ (SimpleGraph.pathGraph 3 ⊑ G) →
      ∀ C : G.ConnectedComponent, IsP1OrP2Graph C.toSimpleGraph :=
    (not_pathGraph_three_isContained_iff_components G).mp
  have h21 : (∀ C : G.ConnectedComponent, IsP1OrP2Graph C.toSimpleGraph) →
      AvoiderWinsLast G.toHypergraph := fun h ↦
    outcome_eq_avoider_iff.mp (outcome_toHypergraph_eq_avoider_of_forall_isP1OrP2Graph h)
  exact tfae_three h13 h32 h21

/-- Outcome `.avoider` iff $P_3$-free for finite simple graphs. -/
theorem outcome_toHypergraph_eq_avoider_iff [Finite V] (G : SimpleGraph V) :
    outcome G.toHypergraph = .avoider ↔ ¬ (SimpleGraph.pathGraph 3 ⊑ G) :=
  outcome_eq_avoider_iff.trans ((prop_graphs_A G).out 1 3)

/-- Proposition `\ref{prop:graphs_E}`: for any finite simple graph `G`, the following are
equivalent: (1) Avoider wins on `G` as second-to-last player, (2) every connected component of
`G` is $P_1$ or $P_2$ except for at most one which is $C_5$, the bull, or a pseudo-star, and
(3) `G` avoids $2P_3$, $C_4$, and the 3-sunlet as subgraphs. -/
theorem prop_graphs_E [Finite V] (G : SimpleGraph V) :
    List.TFAE
      [AvoiderWinsSecondLast G.toHypergraph,
       (∀ C : G.ConnectedComponent,
          IsP1OrP2Graph C.toSimpleGraph ∨ IsSLComponentGraph C.toSimpleGraph) ∧
          {C : G.ConnectedComponent | IsSLComponentGraph C.toSimpleGraph}.Subsingleton,
       ¬ (twoP3Graph ⊑ G) ∧ ¬ (SimpleGraph.cycleGraph 4 ⊑ G) ∧ ¬ (threeSunletGraph ⊑ G)] := by
  have h13 : AvoiderWinsSecondLast G.toHypergraph →
      ¬ (twoP3Graph ⊑ G) ∧ ¬ (SimpleGraph.cycleGraph 4 ⊑ G) ∧ ¬ (threeSunletGraph ⊑ G) := by
    intro hAs
    refine ⟨fun h2 ↦ ?_, fun h4 ↦ ?_, fun hs ↦ ?_⟩
    · exact (enforcerWinsLast_iff_not_avoiderWinsSecondLast (Set.toFinite _)).mp
        (outcome_eq_enforcer_iff.mp outcome_twoP3Graph)
        (isContained_avoiderWinsSecondLast h2 hAs)
    · exact (enforcerWinsLast_iff_not_avoiderWinsSecondLast (Set.toFinite _)).mp
        (outcome_eq_enforcer_iff.mp outcome_cycleGraph_four)
        (isContained_avoiderWinsSecondLast h4 hAs)
    · exact (enforcerWinsLast_iff_not_avoiderWinsSecondLast (Set.toFinite _)).mp
        (outcome_eq_enforcer_iff.mp outcome_threeSunletGraph)
        (isContained_avoiderWinsSecondLast hs hAs)
  have h32 :
      (¬ (twoP3Graph ⊑ G) ∧ ¬ (SimpleGraph.cycleGraph 4 ⊑ G) ∧ ¬ (threeSunletGraph ⊑ G)) →
        (∀ C : G.ConnectedComponent,
          IsP1OrP2Graph C.toSimpleGraph ∨ IsSLComponentGraph C.toSimpleGraph) ∧
          {C : G.ConnectedComponent | IsSLComponentGraph C.toSimpleGraph}.Subsingleton :=
    (not_forbidden_rank2_isContained_iff_components G).mp
  have h21 :
      ((∀ C : G.ConnectedComponent,
          IsP1OrP2Graph C.toSimpleGraph ∨ IsSLComponentGraph C.toSimpleGraph) ∧
          {C : G.ConnectedComponent | IsSLComponentGraph C.toSimpleGraph}.Subsingleton) →
        AvoiderWinsSecondLast G.toHypergraph := by
    rintro ⟨hcomp, hsub⟩
    rw [← Classical.not_not (a := AvoiderWinsSecondLast G.toHypergraph),
      ← enforcerWinsLast_iff_not_avoiderWinsSecondLast (Set.toFinite _),
      ← outcome_eq_enforcer_iff]
    by_cases hex : ∃ C₀ : G.ConnectedComponent, IsSLComponentGraph C₀.toSimpleGraph
    · obtain ⟨C₀, hC₀⟩ := hex
      have hSL : outcome G.toHypergraph = .secondLast :=
        (outcome_toHypergraph_eq_secondLast_iff_components G).mpr
          ⟨C₀, outcome_isSLComponentGraph hC₀, fun C hne ↦ by
            have hnot : ¬ IsSLComponentGraph C.toSimpleGraph := fun hC ↦ hne (hsub hC hC₀)
            exact outcome_isP1OrP2Graph ((hcomp C).resolve_right hnot)⟩
      rw [hSL]
      decide
    · push Not at hex
      have hAv : outcome G.toHypergraph = .avoider :=
        (outcome_toHypergraph_eq_avoider_iff_components G).mpr fun C ↦
          outcome_isP1OrP2Graph ((hcomp C).resolve_right (hex C))
      rw [hAv]
      decide
  exact tfae_three h13 h32 h21

/-- Outcome `.enforcer` iff $2P_3$, $C_4$, or the 3-sunlet is a subgraph, for finite simple
graphs. -/
theorem outcome_toHypergraph_eq_enforcer_iff [Finite V] (G : SimpleGraph V) :
    outcome G.toHypergraph = .enforcer ↔
      twoP3Graph ⊑ G ∨ SimpleGraph.cycleGraph 4 ⊑ G ∨ threeSunletGraph ⊑ G := by
  have hE : AvoiderWinsSecondLast G.toHypergraph ↔
      ¬ (twoP3Graph ⊑ G) ∧ ¬ (SimpleGraph.cycleGraph 4 ⊑ G) ∧ ¬ (threeSunletGraph ⊑ G) :=
    (prop_graphs_E G).out 1 3
  rw [outcome_eq_enforcer_iff,
    enforcerWinsLast_iff_not_avoiderWinsSecondLast (Set.toFinite _), hE]
  tauto

/-- Outcome `.secondLast` iff $P_3$ is a subgraph while $2P_3$, $C_4$, and the 3-sunlet are
avoided, for finite simple graphs. -/
theorem outcome_toHypergraph_eq_secondLast_iff [Finite V] (G : SimpleGraph V) :
    outcome G.toHypergraph = .secondLast ↔
      SimpleGraph.pathGraph 3 ⊑ G ∧
        ¬ (twoP3Graph ⊑ G) ∧ ¬ (SimpleGraph.cycleGraph 4 ⊑ G) ∧ ¬ (threeSunletGraph ⊑ G) := by
  have hA := outcome_toHypergraph_eq_avoider_iff G
  have hE := outcome_toHypergraph_eq_enforcer_iff G
  cases ho : outcome G.toHypergraph <;>
    simp only [ho, reduceCtorEq, false_iff, true_iff] at hA hE ⊢ <;> tauto

/-- Theorem `\ref{theo:graphs}`: complete forbidden-subgraph characterization of the game outcome
on any finite simple graph `G`. -/
theorem theo_graphs [Finite V] (G : SimpleGraph V) :
    (¬ (SimpleGraph.pathGraph 3 ⊑ G) → outcome G.toHypergraph = .avoider) ∧
    (twoP3Graph ⊑ G ∨ SimpleGraph.cycleGraph 4 ⊑ G ∨ threeSunletGraph ⊑ G →
      outcome G.toHypergraph = .enforcer) ∧
    (SimpleGraph.pathGraph 3 ⊑ G ∧
        ¬ (twoP3Graph ⊑ G) ∧ ¬ (SimpleGraph.cycleGraph 4 ⊑ G) ∧ ¬ (threeSunletGraph ⊑ G) →
      outcome G.toHypergraph = .secondLast) :=
  ⟨(outcome_toHypergraph_eq_avoider_iff G).mpr,
   (outcome_toHypergraph_eq_enforcer_iff G).mpr,
   (outcome_toHypergraph_eq_secondLast_iff G).mpr⟩

end CompleteCharacterization

section RankTwoHypergraphs

variable {V : Type*}

/-- Any finite hypergraph containing the empty hyperedge has outcome `.enforcer`. -/
theorem outcome_eq_enforcer_of_empty_mem {H : Hypergraph V} (hV : V(H).Finite)
    (hemp : ∅ ∈ E(H)) : outcome H = .enforcer :=
  (outcome_eq_enforcer_iff_first_and_second hV).mpr
    ⟨enforcerWins_of_empty_mem hV hemp true, enforcerWins_of_empty_mem hV hemp false⟩

/-- Any finite hypergraph containing two distinct singleton hyperedges `{y}` and `{z}` has
outcome `.enforcer`. -/
theorem outcome_eq_enforcer_of_two_one_edges {H : Hypergraph V} (hV : V(H).Finite) {y z : V}
    (hyz : y ≠ z) (hy : {y} ∈ E(H)) (hz : {z} ∈ E(H)) : outcome H = .enforcer := by
  rw [outcome_eq_enforcer_iff, enforcerWinsLast_iff_not_avoiderWinsSecondLast hV]
  intro hAs
  rw [prop_one_edge_avoiderWinsSecondLast_iff hy] at hAs
  have hz' : {z} ∈ E(deleteVertex H y) :=
    mem_deleteVertex_edgeSet_iff.mpr ⟨hz, fun h ↦ hyz (Set.mem_singleton_iff.mp h)⟩
  exact prop_one_edge_not_avoiderWinsLast hz' hAs

/-- A rank-2 hypergraph with no `0`-edges or `1`-edges is `2`-uniform. -/
theorem isUniform_two_of_isBounded_two {H : Hypergraph V} (hb : H.IsBounded 2)
    (h0 : ∅ ∉ E(H)) (h1 : ∀ y : V, {y} ∉ E(H)) : H.IsUniform 2 := by
  intro e he
  have hfin := hb.finite_of_mem he
  have hle := hb.ncard_le he
  refine ⟨hfin, ?_⟩
  have hne0 : e.ncard ≠ 0 := fun hc ↦ h0 (((Set.ncard_eq_zero hfin).mp hc) ▸ he)
  have hne1 : e.ncard ≠ 1 := fun hc ↦ by
    obtain ⟨y, rfl⟩ := Set.ncard_eq_one.mp hc
    exact h1 y he
  omega

/-- Deleting the unique `1`-edge `{y}` from a `0`-edge-free rank-2 hypergraph yields a
`2`-uniform hypergraph. -/
theorem isUniform_two_deleteVertex_of_unique_one_edge {H : Hypergraph V} (hb : H.IsBounded 2)
    (h0 : ∅ ∉ E(H)) {y : V} (huniq : ∀ z : V, {z} ∈ E(H) → z = y) :
    (deleteVertex H y).IsUniform 2 := by
  refine isUniform_two_of_isBounded_two (deleteVertex_isBounded hb y) ?_ fun z hz ↦ ?_
  · intro hemp; exact h0 (mem_deleteVertex_edgeSet_iff.mp hemp).1
  · obtain ⟨hzH, hyz⟩ := mem_deleteVertex_edgeSet_iff.mp hz
    exact hyz (Set.mem_singleton_iff.mpr (huniq z hzH).symm)

/-- A `2`-uniform hypergraph `H` is isomorphic to `(toSimpleGraph H).toHypergraph`. -/
noncomputable def isoToSimpleGraphToHypergraph {H : Hypergraph V} (hu : H.IsUniform 2) :
    H.Iso (toSimpleGraph H).toHypergraph :=
  let emb := Function.Embedding.subtype (fun x ↦ x ∈ V(H))
  have heq : (toSimpleGraph H).toHypergraph.image emb = H := by
    rw [← SimpleGraph.toHypergraphMap_eq_image, toSimpleGraph_toHypergraphMap hu]
  let φ : ((toSimpleGraph H).toHypergraph.image emb).Iso (toSimpleGraph H).toHypergraph :=
    (hypergraphImageIso (H := (toSimpleGraph H).toHypergraph) emb.injective).symm
  Eq.mp (congrArg (fun X ↦ X.Iso (toSimpleGraph H).toHypergraph) heq) φ

/-- Outcome reduction for a `2`-uniform hypergraph `H`: $o(H) = o(\mathrm{toSimpleGraph}(H))$. -/
theorem outcome_eq_toSimpleGraph_of_isUniform_two {H : Hypergraph V} (hu : H.IsUniform 2) :
    outcome H = outcome (toSimpleGraph H).toHypergraph :=
  iso_outcome_eq (isoToSimpleGraphToHypergraph hu)

/-- Unique-`1`-edge `.secondLast` criterion for finite rank-2 hypergraphs: if `∅ ∉ E(H)` and
`{y}` is the unique `1`-edge of `H`, then $o(H) = \mathcal{SL}$ iff
`toSimpleGraph (deleteVertex H y)` avoids $P_3$. -/
theorem outcome_unique_one_edge_eq_secondLast_iff {H : Hypergraph V} (hV : V(H).Finite)
    (hb : H.IsBounded 2) (h0 : ∅ ∉ E(H)) {y : V} (hy : {y} ∈ E(H))
    (huniq : ∀ z : V, {z} ∈ E(H) → z = y) :
    outcome H = .secondLast ↔ ¬ (SimpleGraph.pathGraph 3 ⊑ toSimpleGraph (deleteVertex H y)) := by
  have hu : (deleteVertex H y).IsUniform 2 :=
    isUniform_two_deleteVertex_of_unique_one_edge hb h0 huniq
  have hVy : V(deleteVertex H y).Finite := finite_vertexSet_deleteVertex hV y
  have _ : Finite V(deleteVertex H y) := hVy.to_subtype
  rw [outcome_eq_secondLast_iff hV, and_iff_left (prop_one_edge_enforcerWinsSecondLast hV hy),
    prop_one_edge_avoiderWinsSecondLast_iff hy, ← outcome_eq_avoider_iff,
    outcome_eq_toSimpleGraph_of_isUniform_two hu, outcome_toHypergraph_eq_avoider_iff]

/-- Unique-`1`-edge `.enforcer` criterion for finite rank-2 hypergraphs: if `∅ ∉ E(H)` and `{y}`
is the unique `1`-edge of `H`, then $o(H) = \mathcal{E}$ iff `toSimpleGraph (deleteVertex H y)`
contains $P_3$. -/
theorem outcome_unique_one_edge_eq_enforcer_iff {H : Hypergraph V} (hV : V(H).Finite)
    (hb : H.IsBounded 2) (h0 : ∅ ∉ E(H)) {y : V} (hy : {y} ∈ E(H))
    (huniq : ∀ z : V, {z} ∈ E(H) → z = y) :
    outcome H = .enforcer ↔ SimpleGraph.pathGraph 3 ⊑ toSimpleGraph (deleteVertex H y) := by
  have hneA : outcome H ≠ .avoider := by
    rw [Ne, outcome_eq_avoider_iff]; exact prop_one_edge_not_avoiderWinsLast hy
  have hSL := outcome_unique_one_edge_eq_secondLast_iff hV hb h0 hy huniq
  cases ho : outcome H <;> simp_all

/-- Complete characterization of `.avoider` for finite rank-2 hypergraphs. -/
theorem outcome_rank2_eq_avoider_iff {H : Hypergraph V} (hV : V(H).Finite)
    (hb : H.IsBounded 2) :
    outcome H = .avoider ↔
      ∅ ∉ E(H) ∧ (∀ y : V, {y} ∉ E(H)) ∧ ¬ (SimpleGraph.pathGraph 3 ⊑ toSimpleGraph H) := by
  have _ : Finite V(H) := hV.to_subtype
  constructor
  · intro ho
    have h0 : ∅ ∉ E(H) := fun hemp ↦ by
      have hE := outcome_eq_enforcer_of_empty_mem hV hemp
      simp [ho] at hE
    have h1 : ∀ y : V, {y} ∉ E(H) := fun y hy ↦
      prop_one_edge_not_avoiderWinsLast hy (outcome_eq_avoider_iff.mp ho)
    have hu := isUniform_two_of_isBounded_two hb h0 h1
    rw [outcome_eq_toSimpleGraph_of_isUniform_two hu, outcome_toHypergraph_eq_avoider_iff] at ho
    exact ⟨h0, h1, ho⟩
  · rintro ⟨h0, h1, hp3⟩
    have hu := isUniform_two_of_isBounded_two hb h0 h1
    rw [outcome_eq_toSimpleGraph_of_isUniform_two hu, outcome_toHypergraph_eq_avoider_iff]
    exact hp3

/-- Complete characterization of `.secondLast` for finite rank-2 hypergraphs. -/
theorem outcome_rank2_eq_secondLast_iff {H : Hypergraph V} (hV : V(H).Finite)
    (hb : H.IsBounded 2) :
    outcome H = .secondLast ↔
      ∅ ∉ E(H) ∧
        (((∀ y : V, {y} ∉ E(H)) ∧ SimpleGraph.pathGraph 3 ⊑ toSimpleGraph H ∧
            ¬ (twoP3Graph ⊑ toSimpleGraph H) ∧
            ¬ (SimpleGraph.cycleGraph 4 ⊑ toSimpleGraph H) ∧
            ¬ (threeSunletGraph ⊑ toSimpleGraph H)) ∨
          (∃ y : V, {y} ∈ E(H) ∧ (∀ z : V, {z} ∈ E(H) → z = y) ∧
            ¬ (SimpleGraph.pathGraph 3 ⊑ toSimpleGraph (deleteVertex H y)))) := by
  have _ : Finite V(H) := hV.to_subtype
  constructor
  · intro ho
    have h0 : ∅ ∉ E(H) := fun hemp ↦ by
      have hE := outcome_eq_enforcer_of_empty_mem hV hemp
      simp [ho] at hE
    refine ⟨h0, ?_⟩
    by_cases h1 : ∃ y : V, {y} ∈ E(H)
    · obtain ⟨y, hy⟩ := h1
      have huniq : ∀ z : V, {z} ∈ E(H) → z = y := fun z hz ↦ by
        by_contra hzy
        have hE := outcome_eq_enforcer_of_two_one_edges hV hzy hz hy
        simp [ho] at hE
      exact Or.inr ⟨y, hy, huniq,
        (outcome_unique_one_edge_eq_secondLast_iff hV hb h0 hy huniq).mp ho⟩
    · push Not at h1
      have hu := isUniform_two_of_isBounded_two hb h0 h1
      rw [outcome_eq_toSimpleGraph_of_isUniform_two hu,
        outcome_toHypergraph_eq_secondLast_iff] at ho
      exact Or.inl ⟨h1, ho⟩
  · rintro ⟨h0, ⟨h1, hg⟩ | ⟨y, hy, huniq, hp3⟩⟩
    · have hu := isUniform_two_of_isBounded_two hb h0 h1
      rw [outcome_eq_toSimpleGraph_of_isUniform_two hu, outcome_toHypergraph_eq_secondLast_iff]
      exact hg
    · exact (outcome_unique_one_edge_eq_secondLast_iff hV hb h0 hy huniq).mpr hp3

/-- Complete characterization of `.enforcer` for finite rank-2 hypergraphs. -/
theorem outcome_rank2_eq_enforcer_iff {H : Hypergraph V} (hV : V(H).Finite)
    (hb : H.IsBounded 2) :
    outcome H = .enforcer ↔
      ∅ ∈ E(H) ∨
        (∃ y z : V, y ≠ z ∧ {y} ∈ E(H) ∧ {z} ∈ E(H)) ∨
        (∃ y : V, {y} ∈ E(H) ∧ (∀ z : V, {z} ∈ E(H) → z = y) ∧
          SimpleGraph.pathGraph 3 ⊑ toSimpleGraph (deleteVertex H y)) ∨
        ((∀ y : V, {y} ∉ E(H)) ∧
          (twoP3Graph ⊑ toSimpleGraph H ∨ SimpleGraph.cycleGraph 4 ⊑ toSimpleGraph H ∨
            threeSunletGraph ⊑ toSimpleGraph H)) := by
  have _ : Finite V(H) := hV.to_subtype
  by_cases h0 : ∅ ∈ E(H)
  · exact iff_of_true (outcome_eq_enforcer_of_empty_mem hV h0) (Or.inl h0)
  · by_cases h1 : ∃ y : V, {y} ∈ E(H)
    · obtain ⟨y, hy⟩ := h1
      by_cases h2 : ∃ z : V, z ≠ y ∧ {z} ∈ E(H)
      · obtain ⟨z, hzy, hz⟩ := h2
        exact iff_of_true (outcome_eq_enforcer_of_two_one_edges hV hzy hz hy)
          (Or.inr (Or.inl ⟨z, y, hzy, hz, hy⟩))
      · push Not at h2
        have huniq : ∀ z : V, {z} ∈ E(H) → z = y := fun z hz ↦ by
          by_contra hzy; exact h2 z hzy hz
        rw [outcome_unique_one_edge_eq_enforcer_iff hV hb h0 hy huniq]
        refine ⟨fun hp3 ↦ Or.inr (Or.inr (Or.inl ⟨y, hy, huniq, hp3⟩)), ?_⟩
        rintro (h0' | ⟨a, b, hab, ha, hb'⟩ | ⟨a, ha, _, hp3⟩ | ⟨hno, -⟩)
        · exact (h0 h0').elim
        · exact (hab ((huniq a ha).trans (huniq b hb').symm)).elim
        · obtain rfl := huniq a ha
          exact hp3
        · exact (hno y hy).elim
    · push Not at h1
      have hu := isUniform_two_of_isBounded_two hb h0 h1
      rw [outcome_eq_toSimpleGraph_of_isUniform_two hu, outcome_toHypergraph_eq_enforcer_iff]
      constructor
      · intro h; exact Or.inr (Or.inr (Or.inr ⟨h1, h⟩))
      · rintro (h0' | ⟨y, _, _, hy, _⟩ | ⟨y, hy, _⟩ | ⟨_, h⟩)
        · exact (h0 h0').elim
        · exact (h1 y hy).elim
        · exact (h1 y hy).elim
        · exact h

end RankTwoHypergraphs

end Papers.arxiv_2503_21672
