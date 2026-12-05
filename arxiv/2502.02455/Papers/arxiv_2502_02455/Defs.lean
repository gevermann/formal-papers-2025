module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "A note on Ordered
   Ruzsa-Szemer\'edi graphs", arXiv:2502.02455 (v1), https://arxiv.org/abs/2502.02455. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Ordered Ruzsa–Szemerédi and Ruzsa–Szemerédi Graphs: Core Definitions

Core definitions and equivalent characterizations for Ordered Ruzsa–Szemerédi (`ORS`) and
Ruzsa–Szemerédi (`RS`) graphs on Mathlib's `SimpleGraph`, built directly on the canonical shared
carriers `SimpleGraph.IsMatchingSet`, `SimpleGraph.IsInducedMatching`, and
`SimpleGraph.Subgraph.IsMatching`. Formalizes the Abstract and Section 1 (Definitions 1.1 and 1.2
and the comparison $\mathrm{RS}(n, r) \le \mathrm{ORS}(n, r)$) of Kevin Pratt, *"A note on Ordered
Ruzsa-Szemerédi graphs"* (`arXiv:2502.02455v1`), under standard Lean axioms.

## Main declarations

- **Vertex support and induced-subgraph characterizations**:
  - `Papers.arxiv_2502_02455.matchingVerts`: vertex support `{v : V | ∃ e ∈ M, v ∈ e}` of an
    edge set `M : Set (Sym2 V)`, with `matchingVerts_finite`,
    `ncard_matchingVerts_eq_two_mul_card`, `two_mul_card_le_of_isMatchingSet`,
    `not_mem_of_ne_of_isMatchingSet`, and `eq_of_mem_of_mem_of_isMatchingSet`.
  - `Papers.arxiv_2502_02455.matchingSubgraph`,
    `Papers.arxiv_2502_02455.matchingSubgraph_isMatching_iff`,
    `Papers.arxiv_2502_02455.isInducedMatching_iff_forall_mem_edgeSet`, and
    `Papers.arxiv_2502_02455.induce_matchingVerts_isMatching_iff_isInducedMatching`.
  - `Papers.arxiv_2502_02455.mapEdgeFinset`.
- **Ordered Ruzsa–Szemerédi (`ORS`) graphs and extremal function `ors`**:
  - `Papers.arxiv_2502_02455.IsORSDecomposition`, `Papers.arxiv_2502_02455.IsORSGraph`,
    `Papers.arxiv_2502_02455.ors`, `isORSDecomposition_iff_disjoint_induce_edgeSet`,
    `isORSDecomposition_iff_suffix_isInducedMatching`, `IsORSGraph.of_iso`, `Iso.isORSGraph_iff`.
- **Ruzsa–Szemerédi (`RS`) graphs and extremal function `rs`**:
  - `Papers.arxiv_2502_02455.IsRSDecomposition`, `Papers.arxiv_2502_02455.IsRSGraph`,
    `Papers.arxiv_2502_02455.rs`, `isRSDecomposition_iff_isInducedMatching`,
    `isRSDecomposition_iff_forall_ne`, `IsRSGraph.of_iso`, `Iso.isRSGraph_iff`.
- **Comparison**:
  - `IsRSDecomposition.isORSDecomposition`, `IsRSGraph.isORSGraph`.

## Source correspondence

- Abstract (`ors.tex` lines 85–86): `isORSDecomposition_iff_suffix_isInducedMatching`,
  `isRSDecomposition_iff_isInducedMatching`.
- Section 1, Definition 1.1 (`ors.tex` lines 94–98): `IsORSDecomposition`, `IsORSGraph`, `ors`.
- Section 1, Definition 1.2 (`ors.tex` lines 104–108): `IsRSDecomposition`, `IsRSGraph`, `rs`.
- Section 1, inclusion of `RS` in `ORS` (`ors.tex` line 113):
  `IsRSDecomposition.isORSDecomposition`, `IsRSGraph.isORSGraph`.
-/

public section

namespace Papers.arxiv_2502_02455

open SimpleGraph

/-! ### 1. Vertex Supports and `SimpleGraph.IsMatchingSet` Helpers -/

section MatchingSupport

variable {V W : Type*}

private lemma exists_eq_mk_of_mem {e : Sym2 V} {u : V} (hu : u ∈ e) :
    ∃ v : V, e = s(u, v) := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact ⟨b, rfl⟩
    · exact ⟨a, Sym2.eq_swap⟩

/-- The vertex support of an edge set `M : Set (Sym2 V)`, consisting of all vertices incident to at
least one edge in `M`. -/
def matchingVerts (M : Set (Sym2 V)) : Set V :=
  {v : V | ∃ e ∈ M, v ∈ e}

/-- Definitional expansion of `matchingVerts`. -/
lemma matchingVerts_def (M : Set (Sym2 V)) :
    matchingVerts M = {v : V | ∃ e ∈ M, v ∈ e} := by rfl

/-- Membership characterization for `matchingVerts`. -/
@[simp, grind =]
theorem mem_matchingVerts {M : Set (Sym2 V)} {v : V} :
    v ∈ matchingVerts M ↔ ∃ e ∈ M, v ∈ e := Iff.rfl

/-- If `e ∈ M` and `v ∈ e`, then `v ∈ matchingVerts M`. -/
theorem mem_matchingVerts_of_mem {M : Set (Sym2 V)} {e : Sym2 V} {v : V}
    (he : e ∈ M) (hv : v ∈ e) : v ∈ matchingVerts M := ⟨e, he, hv⟩

/-- Monotonicity of `matchingVerts` with respect to edge-set inclusion. -/
theorem matchingVerts_mono {M₁ M₂ : Set (Sym2 V)} (h : M₁ ⊆ M₂) :
    matchingVerts M₁ ⊆ matchingVerts M₂ :=
  fun _ ⟨e, he, hv⟩ ↦ ⟨e, h he, hv⟩

/-- The vertex support of the empty edge set is empty. -/
@[simp]
theorem matchingVerts_empty : matchingVerts (∅ : Set (Sym2 V)) = ∅ := by ext v; simp

/-- The vertex support of a singleton edge set `{e}` is the set of endpoints of `e`. -/
@[simp]
theorem matchingVerts_singleton (e : Sym2 V) :
    matchingVerts ({e} : Set (Sym2 V)) = {v : V | v ∈ e} := by ext v; simp

/-- The vertex support of a binary union of edge sets is the union of their vertex supports. -/
@[simp]
theorem matchingVerts_union (M₁ M₂ : Set (Sym2 V)) :
    matchingVerts (M₁ ∪ M₂) = matchingVerts M₁ ∪ matchingVerts M₂ := by
  ext v; simp [or_and_right, exists_or]

/-- The vertex support of an indexed union of edge sets is the union of their vertex supports. -/
theorem matchingVerts_iUnion {ι : Sort*} (M : ι → Set (Sym2 V)) :
    matchingVerts (⋃ i, M i) = ⋃ i, matchingVerts (M i) := by
  ext v
  simp only [mem_matchingVerts, Set.mem_iUnion]
  exact ⟨fun ⟨e, ⟨i, he⟩, hv⟩ ↦ ⟨i, e, he, hv⟩, fun ⟨i, e, he, hv⟩ ↦ ⟨e, ⟨i, he⟩, hv⟩⟩

/-- Inserting an edge `s(u, v)` adds `{u, v}` to the vertex support. -/
theorem matchingVerts_insert_mk (u v : V) (M : Set (Sym2 V)) :
    matchingVerts (insert s(u, v) M) = ({u, v} : Set V) ∪ matchingVerts M := by
  ext x; simp [Sym2.mem_iff, or_and_right, exists_or]

/-- The set of endpoints of a single unordered pair `e : Sym2 V` is finite. -/
theorem finite_setOf_mem_sym2 (e : Sym2 V) : ({v : V | v ∈ e}).Finite := by
  induction e using Sym2.ind with
  | _ u v =>
    have hEq : ({x : V | x ∈ s(u, v)} : Set V) = {u, v} := by ext x; simp
    rw [hEq]; exact (Set.finite_singleton v).insert u

/-- The vertex support of any finite edge set `M : Finset (Sym2 V)` is a finite set. -/
theorem matchingVerts_finite (M : Finset (Sym2 V)) :
    (matchingVerts (M : Set (Sym2 V))).Finite := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | @insert e M _ ih =>
    rw [Finset.coe_insert, ← Set.singleton_union, matchingVerts_union, matchingVerts_singleton]
    exact (finite_setOf_mem_sym2 e).union ih

/-- Distinct edges in a `SimpleGraph.IsMatchingSet` share no vertices. -/
theorem not_mem_of_ne_of_isMatchingSet {G : SimpleGraph V} {M : Set (Sym2 V)}
    (h : G.IsMatchingSet M) {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M) (hne : e₁ ≠ e₂)
    {u : V} (hu : u ∈ e₁) : u ∉ e₂ :=
  Set.disjoint_left.mp (h.2 he₁ he₂ hne) hu

/-- Two edges in a `SimpleGraph.IsMatchingSet` that share a common vertex are equal. -/
theorem eq_of_mem_of_mem_of_isMatchingSet {G : SimpleGraph V} {M : Set (Sym2 V)}
    (h : G.IsMatchingSet M) {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M)
    {u : V} (hu₁ : u ∈ e₁) (hu₂ : u ∈ e₂) : e₁ = e₂ := by
  by_contra hne
  exact not_mem_of_ne_of_isMatchingSet h he₁ he₂ hne hu₁ hu₂

/-- Every induced matching of `G` is a `SimpleGraph.IsMatchingSet` of `G`. -/
theorem isMatchingSet_of_isInducedMatching {G : SimpleGraph V} {M : Set (Sym2 V)}
    (h : G.IsInducedMatching M) : G.IsMatchingSet M :=
  ⟨h.subset_edgeSet, fun _ he₁ _ he₂ hne ↦ Set.disjoint_left.mpr fun _ hu ↦
    h.not_mem_of_ne he₁ he₂ hne hu⟩

/-- A matching set `M` of `G` is an induced matching of `G` if and only if every edge of `G`
whose endpoints both lie in `matchingVerts M` belongs to `M`. -/
theorem isInducedMatching_iff_forall_mem_edgeSet {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) :
    G.IsInducedMatching M ↔
      ∀ e ∈ G.edgeSet, (∀ v ∈ e, v ∈ matchingVerts M) → e ∈ M := by
  constructor
  · intro hInd e he hverts
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := he
      obtain ⟨e₁, he₁, hu⟩ := hverts u (Sym2.mem_mk_left u v)
      obtain ⟨e₂, he₂, hv⟩ := hverts v (Sym2.mem_mk_right u v)
      by_cases hne : e₁ = e₂
      · subst hne
        obtain ⟨w, rfl⟩ := exists_eq_mk_of_mem hu
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact absurd rfl huv.ne
        · exact he₁
      · exact absurd huv (hInd.not_adj he₁ he₂ hne hu hv)
  · intro hclosed
    refine ⟨hM.1, fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ ?_⟩
    refine ⟨fun huv ↦ not_mem_of_ne_of_isMatchingSet hM he₁ he₂ hne hu (huv ▸ hv), fun hadj ↦ ?_⟩
    have he_mem : s(u, v) ∈ M := by
      refine hclosed s(u, v) hadj fun w hw ↦ ?_
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact ⟨e₁, he₁, hu⟩
      · exact ⟨e₂, he₂, hv⟩
    have he₁_eq : e₁ = s(u, v) :=
      eq_of_mem_of_mem_of_isMatchingSet hM he₁ he_mem hu (Sym2.mem_mk_left u v)
    have he₂_eq : e₂ = s(u, v) :=
      eq_of_mem_of_mem_of_isMatchingSet hM he₂ he_mem hv (Sym2.mem_mk_right u v)
    exact hne (he₁_eq.trans he₂_eq.symm)

/-- The canonical `G.Subgraph` associated to a subset `M ⊆ G.edgeSet`, with vertex set
`matchingVerts M` and edge relation `s(u, v) ∈ M`. -/
def matchingSubgraph (G : SimpleGraph V) (M : Set (Sym2 V)) (hM : M ⊆ G.edgeSet) :
    G.Subgraph where
  verts := matchingVerts M
  Adj u v := s(u, v) ∈ M
  adj_sub {u v} h := hM h
  edge_vert {u v} h := ⟨s(u, v), h, Sym2.mem_mk_left u v⟩
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩

/-- The vertex set of `matchingSubgraph G M hM` is `matchingVerts M`. -/
@[simp]
theorem matchingSubgraph_verts (G : SimpleGraph V) (M : Set (Sym2 V)) (hM : M ⊆ G.edgeSet) :
    (matchingSubgraph G M hM).verts = matchingVerts M := by rfl

/-- Two vertices `u, v` are adjacent in `matchingSubgraph G M hM` if and only if `s(u, v) ∈ M`. -/
@[simp]
theorem matchingSubgraph_adj {G : SimpleGraph V} {M : Set (Sym2 V)} (hM : M ⊆ G.edgeSet)
    {u v : V} : (matchingSubgraph G M hM).Adj u v ↔ s(u, v) ∈ M := Iff.rfl

/-- The edge set of `matchingSubgraph G M hM` is `M`. -/
@[simp]
theorem matchingSubgraph_edgeSet (G : SimpleGraph V) (M : Set (Sym2 V)) (hM : M ⊆ G.edgeSet) :
    (matchingSubgraph G M hM).edgeSet = M := by
  ext e; induction e using Sym2.ind with | _ u v => rfl

/-- Equivalence between Mathlib's `SimpleGraph.Subgraph.IsMatching` on `matchingSubgraph G M hM`
and `SimpleGraph.IsMatchingSet G M`. -/
theorem matchingSubgraph_isMatching_iff {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : M ⊆ G.edgeSet) :
    (matchingSubgraph G M hM).IsMatching ↔ G.IsMatchingSet M := by
  constructor
  · intro hMatch
    refine ⟨hM, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_⟩
    obtain ⟨v₁, rfl⟩ := exists_eq_mk_of_mem hu₁
    obtain ⟨v₂, rfl⟩ := exists_eq_mk_of_mem hu₂
    exact hne ((hMatch.eq_of_adj_left he₁ he₂) ▸ rfl)
  · intro hEdge v hv
    obtain ⟨e, he, hve⟩ := hv
    obtain ⟨w, rfl⟩ := exists_eq_mk_of_mem hve
    refine ⟨w, he, fun y hy ↦ ?_⟩
    have heq : s(v, w) = s(v, y) :=
      eq_of_mem_of_mem_of_isMatchingSet hEdge he hy (Sym2.mem_mk_left v w) (Sym2.mem_mk_left v y)
    rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_right v y) with rfl | rfl
    · exact False.elim ((hM hy : G.Adj y y).ne rfl)
    · rfl

/-- The vertex support of a finite matching set `M` in `G` has cardinality `2 * M.card`. -/
theorem ncard_matchingVerts_eq_two_mul_card {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    (matchingVerts (M : Set (Sym2 V))).ncard = 2 * M.card := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | @insert e M he ih =>
    have hM' : G.IsMatchingSet (M : Set (Sym2 V)) := hM.mono (by simp)
    have he_mem : e ∈ ((insert e M : Finset (Sym2 V)) : Set (Sym2 V)) :=
      Finset.mem_coe.mpr (Finset.mem_insert_self e M)
    have he_edge : e ∈ G.edgeSet := hM.1 he_mem
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := (he_edge : G.Adj u v).ne
      have hdisj : Disjoint ({u, v} : Set V) (matchingVerts (M : Set (Sym2 V))) := by
        rw [Set.disjoint_left]
        rintro x hx ⟨e', he', hxe'⟩
        have he'_mem : e' ∈ ((insert s(u, v) M : Finset (Sym2 V)) : Set (Sym2 V)) :=
          Finset.mem_coe.mpr (Finset.mem_insert_of_mem he')
        exact not_mem_of_ne_of_isMatchingSet hM he_mem he'_mem
          (fun hEq ↦ he (hEq ▸ he')) (by simpa using hx) hxe'
      rw [Finset.coe_insert, matchingVerts_insert_mk,
        Set.ncard_union_eq hdisj ((Set.finite_singleton v).insert u) (matchingVerts_finite M),
        Set.ncard_pair huv, ih hM', Finset.card_insert_of_notMem he, Nat.mul_add, Nat.mul_one,
        Nat.add_comm]

/-- For any finite matching set `M` in a graph `G` on a finite vertex type `V`,
`2 * M.card ≤ Fintype.card V`. -/
theorem two_mul_card_le_of_isMatchingSet [Fintype V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    2 * M.card ≤ Fintype.card V := by
  rw [← ncard_matchingVerts_eq_two_mul_card hM, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ

/-- Mapping a finset of edges along an injective vertex map via `Sym2.map`. -/
def mapEdgeFinset (f : V ↪ W) (M : Finset (Sym2 V)) : Finset (Sym2 W) :=
  M.map ⟨Sym2.map f, Sym2.map.injective f.injective⟩

/-- Definitional expansion of `mapEdgeFinset`. -/
lemma mapEdgeFinset_def (f : V ↪ W) (M : Finset (Sym2 V)) :
    mapEdgeFinset f M = M.map ⟨Sym2.map f, Sym2.map.injective f.injective⟩ := by rfl

@[simp]
theorem card_mapEdgeFinset (f : V ↪ W) (M : Finset (Sym2 V)) :
    (mapEdgeFinset f M).card = M.card := Finset.card_map _

@[simp]
theorem coe_mapEdgeFinset (f : V ↪ W) (M : Finset (Sym2 V)) :
    (mapEdgeFinset f M : Set (Sym2 W)) = Sym2.map f '' (M : Set (Sym2 V)) := by
  ext e; simp [mapEdgeFinset]

@[simp]
theorem matchingVerts_image_sym2Map (f : V → W) (M : Set (Sym2 V)) :
    matchingVerts (Sym2.map f '' M) = f '' matchingVerts M := by
  ext w
  simp only [mem_matchingVerts, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hw⟩
    rcases Sym2.mem_map.mp hw with ⟨v, hv, rfl⟩
    exact ⟨v, ⟨e, he, hv⟩, rfl⟩
  · rintro ⟨v, ⟨e, he, hv⟩, rfl⟩
    exact ⟨Sym2.map f e, ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨v, hv, rfl⟩⟩

end MatchingSupport

/-! ### 2. Induced-Subgraph Characterization of Induced Matchings -/

section InducedSubgraphMatching

variable {V : Type*}

/-- An edge `e ∈ G.edgeSet` belongs to the edge set of the induced subgraph
`((⊤ : G.Subgraph).induce S)` if and only if both endpoints of `e` lie in `S`. -/
theorem mem_induce_top_edgeSet_iff {G : SimpleGraph V} {S : Set V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) :
    e ∈ ((⊤ : G.Subgraph).induce S).edgeSet ↔ ∀ v ∈ e, v ∈ S := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := he
    simp only [Subgraph.mem_edgeSet, Subgraph.induce_adj, Subgraph.top_adj, huv, and_true,
      Sym2.mem_iff, forall_eq_or_imp, forall_eq]

/-- For an edge subset `N ⊆ G.edgeSet`, the induced subgraph `((⊤ : G.Subgraph).induce S)` has
edge set disjoint from `N` if and only if no edge of `N` has all its endpoints in `S`. -/
theorem disjoint_induce_top_edgeSet_iff {G : SimpleGraph V} {S : Set V} {N : Set (Sym2 V)}
    (hN : N ⊆ G.edgeSet) :
    Disjoint (((⊤ : G.Subgraph).induce S).edgeSet) N ↔
      ∀ e ∈ N, ¬ (∀ v ∈ e, v ∈ S) := by
  rw [Set.disjoint_right]
  refine ⟨fun h e heN hall ↦ h heN ((mem_induce_top_edgeSet_iff (hN heN)).mpr hall),
    fun h e heN heInd ↦ h e heN ((mem_induce_top_edgeSet_iff (hN heN)).mp heInd)⟩

/-- For a matching set `M` of `G`, the subgraph `((⊤ : G.Subgraph).induce (matchingVerts M))` of `G`
induced by `M` is a matching (in the sense of `SimpleGraph.Subgraph.IsMatching`) if and only if
`G.IsInducedMatching M`. -/
theorem induce_matchingVerts_isMatching_iff_isInducedMatching
    {G : SimpleGraph V} {M : Set (Sym2 V)} (hM : G.IsMatchingSet M) :
    ((⊤ : G.Subgraph).induce (matchingVerts M)).IsMatching ↔ G.IsInducedMatching M := by
  constructor
  · intro hInd
    refine ⟨hM.1, fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ ?_⟩
    refine ⟨fun huv ↦ not_mem_of_ne_of_isMatchingSet hM he₁ he₂ hne hu (huv ▸ hv), fun hadj ↦ ?_⟩
    obtain ⟨w, rfl⟩ := exists_eq_mk_of_mem hu
    have hadj_uw : ((⊤ : G.Subgraph).induce (matchingVerts M)).Adj u w :=
      ⟨⟨s(u, w), he₁, Sym2.mem_mk_left u w⟩,
        ⟨s(u, w), he₁, Sym2.mem_mk_right u w⟩, hM.1 he₁⟩
    have hadj_uv : ((⊤ : G.Subgraph).induce (matchingVerts M)).Adj u v :=
      ⟨⟨s(u, w), he₁, Sym2.mem_mk_left u w⟩, ⟨e₂, he₂, hv⟩, hadj⟩
    have hvw : w = v := hInd.eq_of_adj_left hadj_uw hadj_uv
    exact not_mem_of_ne_of_isMatchingSet hM he₁ he₂ hne (hvw ▸ Sym2.mem_mk_right u w) hv
  · intro hInd
    have hEq : ((⊤ : G.Subgraph).induce (matchingVerts M)) =
        matchingSubgraph G M hM.1 := by
      ext x y
      · simp [matchingSubgraph]
      · simp only [Subgraph.induce_adj, Subgraph.top_adj, matchingSubgraph_adj]
        refine ⟨fun ⟨hx, hy, hadj⟩ ↦
          (isInducedMatching_iff_forall_mem_edgeSet hM).mp hInd s(x, y) hadj fun z hz ↦ ?_,
          fun hxy ↦ ⟨⟨s(x, y), hxy, Sym2.mem_mk_left x y⟩,
            ⟨s(x, y), hxy, Sym2.mem_mk_right x y⟩, hM.1 hxy⟩⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact hx
        · exact hy
    rw [hEq, matchingSubgraph_isMatching_iff hM.1]
    exact hM

end InducedSubgraphMatching

/-! ### 3. Ordered Ruzsa–Szemerédi (`ORS`) Graphs and `ors` -/

section ORS

variable {V W : Type*}

/-- An `(r, t)`-ordered Ruzsa–Szemerédi (`ORS`) decomposition of a simple graph `G` is a family of
`t` pairwise disjoint matching sets `M : Fin t → Finset (Sym2 V)` partitioning `G.edgeSet`, each of
cardinality `r`, such that for every `i < j`, the subgraph of `G` induced by `M i` contains no edge
from `M j`. -/
def IsORSDecomposition (G : SimpleGraph V) (r t : ℕ) (M : Fin t → Finset (Sym2 V)) : Prop :=
  (G.edgeSet = ⋃ i : Fin t, (M i : Set (Sym2 V))) ∧
  (Pairwise fun i j : Fin t ↦ Disjoint (M i) (M j)) ∧
  (∀ i : Fin t, (M i).card = r ∧ G.IsMatchingSet (M i : Set (Sym2 V))) ∧
  (∀ i j : Fin t, i < j →
    ∀ e ∈ M j, ¬ (∀ v ∈ e, v ∈ matchingVerts (M i : Set (Sym2 V))))

/-- Definitional expansion of `IsORSDecomposition`. -/
lemma isORSDecomposition_def (G : SimpleGraph V) (r t : ℕ) (M : Fin t → Finset (Sym2 V)) :
    IsORSDecomposition G r t M =
      ((G.edgeSet = ⋃ i : Fin t, (M i : Set (Sym2 V))) ∧
      (Pairwise fun i j : Fin t ↦ Disjoint (M i) (M j)) ∧
      (∀ i : Fin t, (M i).card = r ∧ G.IsMatchingSet (M i : Set (Sym2 V))) ∧
      (∀ i j : Fin t, i < j →
        ∀ e ∈ M j, ¬ (∀ v ∈ e, v ∈ matchingVerts (M i : Set (Sym2 V))))) := by rfl

/-- Logical characterization of `IsORSDecomposition`. -/
theorem isORSDecomposition_iff {G : SimpleGraph V} {r t : ℕ} {M : Fin t → Finset (Sym2 V)} :
    IsORSDecomposition G r t M ↔
      (G.edgeSet = ⋃ i : Fin t, (M i : Set (Sym2 V))) ∧
      (Pairwise fun i j : Fin t ↦ Disjoint (M i) (M j)) ∧
      (∀ i : Fin t, (M i).card = r ∧ G.IsMatchingSet (M i : Set (Sym2 V))) ∧
      (∀ i j : Fin t, i < j →
        ∀ e ∈ M j, ¬ (∀ v ∈ e, v ∈ matchingVerts (M i : Set (Sym2 V)))) := Iff.rfl

/-- The matchings in an `ORS` decomposition cover `G.edgeSet`. -/
theorem IsORSDecomposition.edgeSet_eq {G : SimpleGraph V} {r t : ℕ} {M : Fin t → Finset (Sym2 V)}
    (h : IsORSDecomposition G r t M) :
    G.edgeSet = ⋃ i : Fin t, (M i : Set (Sym2 V)) := h.1

/-- The matchings in an `ORS` decomposition are pairwise disjoint. -/
theorem IsORSDecomposition.pairwise_disjoint {G : SimpleGraph V} {r t : ℕ}
    {M : Fin t → Finset (Sym2 V)} (h : IsORSDecomposition G r t M) :
    Pairwise fun i j : Fin t ↦ Disjoint (M i) (M j) := h.2.1

/-- Each matching `M i` in an `(r, t)`-`ORS` decomposition has cardinality `r`. -/
theorem IsORSDecomposition.card_eq {G : SimpleGraph V} {r t : ℕ} {M : Fin t → Finset (Sym2 V)}
    (h : IsORSDecomposition G r t M) (i : Fin t) : (M i).card = r := (h.2.2.1 i).1

/-- Each `M i` in an `ORS` decomposition is a matching set of `G`. -/
theorem IsORSDecomposition.isMatchingSet {G : SimpleGraph V} {r t : ℕ}
    {M : Fin t → Finset (Sym2 V)} (h : IsORSDecomposition G r t M) (i : Fin t) :
    G.IsMatchingSet (M i : Set (Sym2 V)) := (h.2.2.1 i).2

/-- In an `ORS` decomposition, no edge of `M j` (`j > i`) has both endpoints in
`matchingVerts (M i)`. -/
theorem IsORSDecomposition.not_forall_mem_matchingVerts_of_lt {G : SimpleGraph V} {r t : ℕ}
    {M : Fin t → Finset (Sym2 V)} (h : IsORSDecomposition G r t M) {i j : Fin t} (hij : i < j)
    {e : Sym2 V} (he : e ∈ M j) :
    ¬ (∀ v ∈ e, v ∈ matchingVerts (M i : Set (Sym2 V))) := h.2.2.2 i j hij e he

/-- In an `ORS` decomposition, the edge set of the subgraph of `G` induced by `M i` is disjoint
from `M j` whenever `i < j`. -/
theorem IsORSDecomposition.disjoint_induce_edgeSet_of_lt {G : SimpleGraph V} {r t : ℕ}
    {M : Fin t → Finset (Sym2 V)} (h : IsORSDecomposition G r t M) {i j : Fin t} (hij : i < j) :
    Disjoint (((⊤ : G.Subgraph).induce (matchingVerts (M i : Set (Sym2 V)))).edgeSet)
      (M j : Set (Sym2 V)) :=
  (disjoint_induce_top_edgeSet_iff (h.isMatchingSet j).1).mpr (h.2.2.2 i j hij)

/-- Equivalence of `IsORSDecomposition` with the explicit induced-subgraph edge-set disjointness
condition `Disjoint (((⊤ : G.Subgraph).induce (matchingVerts (M i))).edgeSet) (M j)` for `i < j`. -/
theorem isORSDecomposition_iff_disjoint_induce_edgeSet
    {G : SimpleGraph V} {r t : ℕ} {M : Fin t → Finset (Sym2 V)} :
    IsORSDecomposition G r t M ↔
      (G.edgeSet = ⋃ i : Fin t, (M i : Set (Sym2 V))) ∧
      (Pairwise fun i j : Fin t ↦ Disjoint (M i) (M j)) ∧
      (∀ i : Fin t, (M i).card = r ∧ G.IsMatchingSet (M i : Set (Sym2 V))) ∧
      (∀ i j : Fin t, i < j →
        Disjoint (((⊤ : G.Subgraph).induce (matchingVerts (M i : Set (Sym2 V)))).edgeSet)
          (M j : Set (Sym2 V))) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun _ _ hij ↦ h.disjoint_induce_edgeSet_of_lt hij⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun i j hij ↦
      (disjoint_induce_top_edgeSet_iff (h3 j).2.1).mp (h4 i j hij)⟩⟩

/-- Equivalence of `IsORSDecomposition` with the suffix-union induced-matching formulation from the
Abstract: `M i` is an induced matching in the subgraph formed by `⋃ j ≥ i, M j`. -/
theorem isORSDecomposition_iff_suffix_isInducedMatching
    {G : SimpleGraph V} {r t : ℕ} {M : Fin t → Finset (Sym2 V)} :
    IsORSDecomposition G r t M ↔
      (G.edgeSet = ⋃ i : Fin t, (M i : Set (Sym2 V))) ∧
      (Pairwise fun i j : Fin t ↦ Disjoint (M i) (M j)) ∧
      (∀ i : Fin t, (M i).card = r ∧ G.IsMatchingSet (M i : Set (Sym2 V))) ∧
      (∀ i : Fin t,
        (SimpleGraph.fromEdgeSet
          (⋃ j : {j : Fin t // i ≤ j}, (M j.1 : Set (Sym2 V)))).IsInducedMatching
          (M i : Set (Sym2 V))) := by
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun i ↦ ?_⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun i j hij e he hall ↦ ?_⟩⟩
  · let H := SimpleGraph.fromEdgeSet (⋃ j : {j : Fin t // i ≤ j}, (M j.1 : Set (Sym2 V)))
    have hH_edgeSet : H.edgeSet = ⋃ j : {j : Fin t // i ≤ j}, (M j.1 : Set (Sym2 V)) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
      rintro e ⟨_, ⟨⟨j, _⟩, rfl⟩, he⟩
      exact G.not_isDiag_of_mem_edgeSet ((h3 j).2.1 he)
    have hMi_H : H.IsMatchingSet (M i : Set (Sym2 V)) := by
      refine ⟨fun e he ↦ ?_, (h3 i).2.2⟩
      rw [hH_edgeSet, Set.mem_iUnion]; exact ⟨⟨i, le_rfl⟩, he⟩
    rw [isInducedMatching_iff_forall_mem_edgeSet hMi_H]
    intro e he hall
    rw [hH_edgeSet, Set.mem_iUnion] at he
    rcases he with ⟨⟨j, hij⟩, hej⟩
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact hej
    · exact False.elim (h4 i j hlt e hej hall)
  · let H := SimpleGraph.fromEdgeSet (⋃ k : {k : Fin t // i ≤ k}, (M k.1 : Set (Sym2 V)))
    have hMi_H : H.IsMatchingSet (M i : Set (Sym2 V)) := isMatchingSet_of_isInducedMatching (h4 i)
    have he_H : e ∈ H.edgeSet := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact ⟨Set.mem_iUnion.mpr ⟨⟨j, le_of_lt hij⟩, he⟩,
        G.not_isDiag_of_mem_edgeSet ((h3 j).2.1 he)⟩
    have he_Mi : e ∈ (M i : Set (Sym2 V)) :=
      (isInducedMatching_iff_forall_mem_edgeSet hMi_H).mp (h4 i) e he_H hall
    exact Finset.disjoint_left.mp (h2 (ne_of_lt hij)) he_Mi he

/-- A simple graph `G` is an `(r, t)`-ordered Ruzsa–Szemerédi (`ORS`) graph if it admits an
`(r, t)`-`ORS` decomposition. -/
def IsORSGraph (G : SimpleGraph V) (r t : ℕ) : Prop :=
  ∃ M : Fin t → Finset (Sym2 V), IsORSDecomposition G r t M

/-- Definitional expansion of `IsORSGraph`. -/
lemma isORSGraph_def (G : SimpleGraph V) (r t : ℕ) :
    IsORSGraph G r t = ∃ M : Fin t → Finset (Sym2 V), IsORSDecomposition G r t M := by rfl

/-- Logical characterization of `IsORSGraph`. -/
theorem isORSGraph_iff {G : SimpleGraph V} {r t : ℕ} :
    IsORSGraph G r t ↔ ∃ M : Fin t → Finset (Sym2 V), IsORSDecomposition G r t M := Iff.rfl

/-- A graph `G` is an `(r, 0)`-`ORS` graph if and only if `G = ⊥`. -/
@[simp]
theorem isORSGraph_zero_iff {G : SimpleGraph V} {r : ℕ} :
    IsORSGraph G r 0 ↔ G = ⊥ := by
  refine ⟨fun ⟨_, h1, _, _, _⟩ ↦ ?_, ?_⟩
  · rw [← SimpleGraph.edgeSet_inj, h1]; simp
  · rintro rfl
    exact ⟨Fin.elim0, by simp, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- A graph `G` is a `(0, t)`-`ORS` graph if and only if `G = ⊥`. -/
@[simp]
theorem isORSGraph_zero_left_iff {G : SimpleGraph V} {t : ℕ} :
    IsORSGraph G 0 t ↔ G = ⊥ := by
  constructor
  · rintro ⟨M, h1, _, h3, _⟩
    rw [← SimpleGraph.edgeSet_inj, h1, SimpleGraph.edgeSet_bot, Set.iUnion_eq_empty]
    intro i; simp [Finset.card_eq_zero.mp (h3 i).1]
  · rintro rfl
    refine ⟨fun _ ↦ ∅, by simp, fun _ _ _ ↦ Finset.disjoint_empty_left _,
      fun _ ↦ ⟨rfl, by simp⟩, fun _ _ _ _ he ↦ False.elim (Finset.notMem_empty _ he)⟩

/-- Graph isomorphisms transport `ORS` decompositions. -/
theorem IsORSDecomposition.of_iso {G : SimpleGraph V} {H : SimpleGraph W} {r t : ℕ}
    {M : Fin t → Finset (Sym2 V)} (h : IsORSDecomposition G r t M) (φ : G ≃g H) :
    IsORSDecomposition H r t (fun i ↦ mapEdgeFinset φ.toEquiv.toEmbedding (M i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_iUnion, coe_mapEdgeFinset, Set.mem_image, SimpleGraph.mem_edgeSet]
      constructor
      · intro huv
        have hpre : G.Adj (φ.symm u) (φ.symm v) := by simpa using φ.symm.map_adj_iff.mpr huv
        have hmem : s(φ.symm u, φ.symm v) ∈ ⋃ i : Fin t, (M i : Set (Sym2 V)) := by
          rw [← h.1]; exact hpre
        rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
        refine ⟨i, s(φ.symm u, φ.symm v), hi, ?_⟩
        change s(φ (φ.symm u), φ (φ.symm v)) = s(u, v); simp
      · rintro ⟨i, e', he', heq⟩
        have he'_G : e' ∈ G.edgeSet := (h.isMatchingSet i).1 he'
        induction e' using Sym2.ind with
        | _ x y =>
          change s(u, v) ∈ H.edgeSet
          rw [← heq]; exact φ.map_adj_iff.mpr he'_G
  · intro i j hij
    rw [← Finset.disjoint_coe, coe_mapEdgeFinset, coe_mapEdgeFinset]
    exact Set.disjoint_image_of_injective (Sym2.map.injective φ.injective)
      (Finset.disjoint_coe.mpr (h.2.1 hij))
  · intro i
    rw [card_mapEdgeFinset, coe_mapEdgeFinset]
    exact ⟨h.card_eq i, (φ.isMatchingSet_image_iff _).mpr (h.isMatchingSet i)⟩
  · intro i j hij e he hall
    have he' : e ∈ Sym2.map φ '' (M j : Set (Sym2 V)) := by
      simpa [coe_mapEdgeFinset] using (Finset.mem_coe.mpr he)
    rcases he' with ⟨e₀, he₀, rfl⟩
    refine h.2.2.2 i j hij e₀ he₀ fun v hv ↦ ?_
    have hφv : (φ v : W) ∈ matchingVerts (Sym2.map φ '' (M i : Set (Sym2 V))) := by
      simpa [coe_mapEdgeFinset] using hall (φ v) (Sym2.mem_map.mpr ⟨v, hv, rfl⟩)
    rw [matchingVerts_image_sym2Map] at hφv
    rcases hφv with ⟨v', hv', hEq⟩
    cases φ.injective hEq; exact hv'

/-- Graph isomorphisms preserve `IsORSGraph`. -/
theorem IsORSGraph.of_iso {G : SimpleGraph V} {H : SimpleGraph W} {r t : ℕ}
    (h : IsORSGraph G r t) (φ : G ≃g H) : IsORSGraph H r t :=
  let ⟨_, hM⟩ := h; ⟨_, hM.of_iso φ⟩

/-- Isomorphic graphs have the same `(r, t)`-`ORS` status. -/
theorem Iso.isORSGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {r t : ℕ} :
    IsORSGraph G r t ↔ IsORSGraph H r t :=
  ⟨fun h ↦ h.of_iso φ, fun h ↦ h.of_iso φ.symm⟩

/-- $\mathrm{ORS}(n, r)$: the maximum $t$ for which there exists an $n$-vertex
$(r, t)$-$\mathrm{ORS}$ graph. -/
noncomputable def ors (n r : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ G : SimpleGraph (Fin n), IsORSGraph G r t}

/-- Definitional expansion of `ors`. -/
lemma ors_def (n r : ℕ) :
    ors n r = sSup {t : ℕ | ∃ G : SimpleGraph (Fin n), IsORSGraph G r t} := by rfl

end ORS

/-! ### 4. Ruzsa–Szemerédi (`RS`) Graphs and `rs` -/

section RS

variable {V W : Type*}

/-- An `(r, t)` Ruzsa–Szemerédi (`RS`) decomposition of a simple graph `G` is a family of `t`
pairwise disjoint matching sets `M : Fin t → Finset (Sym2 V)` partitioning `G.edgeSet`, each of
cardinality `r`, such that for every `i`, the subgraph of `G` induced by `M i` is a matching. -/
def IsRSDecomposition (G : SimpleGraph V) (r t : ℕ) (M : Fin t → Finset (Sym2 V)) : Prop :=
  (G.edgeSet = ⋃ i : Fin t, (M i : Set (Sym2 V))) ∧
  (Pairwise fun i j : Fin t ↦ Disjoint (M i) (M j)) ∧
  (∀ i : Fin t, (M i).card = r ∧ G.IsMatchingSet (M i : Set (Sym2 V))) ∧
  (∀ i : Fin t, ((⊤ : G.Subgraph).induce (matchingVerts (M i : Set (Sym2 V)))).IsMatching)

/-- Definitional expansion of `IsRSDecomposition`. -/
lemma isRSDecomposition_def (G : SimpleGraph V) (r t : ℕ) (M : Fin t → Finset (Sym2 V)) :
    IsRSDecomposition G r t M =
      ((G.edgeSet = ⋃ i : Fin t, (M i : Set (Sym2 V))) ∧
      (Pairwise fun i j : Fin t ↦ Disjoint (M i) (M j)) ∧
      (∀ i : Fin t, (M i).card = r ∧ G.IsMatchingSet (M i : Set (Sym2 V))) ∧
      (∀ i : Fin t,
        ((⊤ : G.Subgraph).induce (matchingVerts (M i : Set (Sym2 V)))).IsMatching)) := by
  rfl

/-- Logical characterization of `IsRSDecomposition`. -/
theorem isRSDecomposition_iff {G : SimpleGraph V} {r t : ℕ} {M : Fin t → Finset (Sym2 V)} :
    IsRSDecomposition G r t M ↔
      (G.edgeSet = ⋃ i : Fin t, (M i : Set (Sym2 V))) ∧
      (Pairwise fun i j : Fin t ↦ Disjoint (M i) (M j)) ∧
      (∀ i : Fin t, (M i).card = r ∧ G.IsMatchingSet (M i : Set (Sym2 V))) ∧
      (∀ i : Fin t, ((⊤ : G.Subgraph).induce (matchingVerts (M i : Set (Sym2 V)))).IsMatching) :=
  Iff.rfl

/-- The matchings in an `RS` decomposition cover `G.edgeSet`. -/
theorem IsRSDecomposition.edgeSet_eq {G : SimpleGraph V} {r t : ℕ} {M : Fin t → Finset (Sym2 V)}
    (h : IsRSDecomposition G r t M) :
    G.edgeSet = ⋃ i : Fin t, (M i : Set (Sym2 V)) := h.1

/-- The matchings in an `RS` decomposition are pairwise disjoint. -/
theorem IsRSDecomposition.pairwise_disjoint {G : SimpleGraph V} {r t : ℕ}
    {M : Fin t → Finset (Sym2 V)} (h : IsRSDecomposition G r t M) :
    Pairwise fun i j : Fin t ↦ Disjoint (M i) (M j) := h.2.1

/-- Each matching `M i` in an `(r, t)`-`RS` decomposition has cardinality `r`. -/
theorem IsRSDecomposition.card_eq {G : SimpleGraph V} {r t : ℕ} {M : Fin t → Finset (Sym2 V)}
    (h : IsRSDecomposition G r t M) (i : Fin t) : (M i).card = r := (h.2.2.1 i).1

/-- Each `M i` in an `RS` decomposition is a matching set of `G`. -/
theorem IsRSDecomposition.isMatchingSet {G : SimpleGraph V} {r t : ℕ}
    {M : Fin t → Finset (Sym2 V)} (h : IsRSDecomposition G r t M) (i : Fin t) :
    G.IsMatchingSet (M i : Set (Sym2 V)) := (h.2.2.1 i).2

/-- For every `i`, the subgraph of `G` induced by `M i` in an `RS` decomposition is a matching. -/
theorem IsRSDecomposition.induce_isMatching {G : SimpleGraph V} {r t : ℕ}
    {M : Fin t → Finset (Sym2 V)} (h : IsRSDecomposition G r t M) (i : Fin t) :
    ((⊤ : G.Subgraph).induce (matchingVerts (M i : Set (Sym2 V)))).IsMatching := h.2.2.2 i

/-- Equivalence of `IsRSDecomposition` with the `SimpleGraph.IsInducedMatching` formulation from the
Abstract: each `M i` is an induced matching in `G`. -/
theorem isRSDecomposition_iff_isInducedMatching
    {G : SimpleGraph V} {r t : ℕ} {M : Fin t → Finset (Sym2 V)} :
    IsRSDecomposition G r t M ↔
      (G.edgeSet = ⋃ i : Fin t, (M i : Set (Sym2 V))) ∧
      (Pairwise fun i j : Fin t ↦ Disjoint (M i) (M j)) ∧
      (∀ i : Fin t, (M i).card = r ∧ G.IsMatchingSet (M i : Set (Sym2 V))) ∧
      (∀ i : Fin t, G.IsInducedMatching (M i : Set (Sym2 V))) := by
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun i ↦
    (induce_matchingVerts_isMatching_iff_isInducedMatching (h3 i).2).mp (h4 i)⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun i ↦
      (induce_matchingVerts_isMatching_iff_isInducedMatching (h3 i).2).mpr (h4 i)⟩⟩

/-- Every matching `M i` in an `RS` decomposition is an induced matching of `G`. -/
theorem IsRSDecomposition.isInducedMatching {G : SimpleGraph V} {r t : ℕ}
    {M : Fin t → Finset (Sym2 V)} (h : IsRSDecomposition G r t M) (i : Fin t) :
    G.IsInducedMatching (M i : Set (Sym2 V)) :=
  (isRSDecomposition_iff_isInducedMatching.mp h).2.2.2 i

/-- Equivalence of `IsRSDecomposition` with the all-pairs cross-edge exclusion property: for every
`i ≠ j`, the subgraph of `G` induced by `M i` includes no edge from `M j`. -/
theorem isRSDecomposition_iff_forall_ne
    {G : SimpleGraph V} {r t : ℕ} {M : Fin t → Finset (Sym2 V)} :
    IsRSDecomposition G r t M ↔
      (G.edgeSet = ⋃ i : Fin t, (M i : Set (Sym2 V))) ∧
      (Pairwise fun i j : Fin t ↦ Disjoint (M i) (M j)) ∧
      (∀ i : Fin t, (M i).card = r ∧ G.IsMatchingSet (M i : Set (Sym2 V))) ∧
      (∀ i j : Fin t, i ≠ j →
        ∀ e ∈ M j, ¬ (∀ v ∈ e, v ∈ matchingVerts (M i : Set (Sym2 V)))) := by
  rw [isRSDecomposition_iff_isInducedMatching]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun i j hij e he hall ↦ ?_⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun i ↦ ?_⟩⟩
  · have he_Mi : e ∈ (M i : Set (Sym2 V)) :=
      (isInducedMatching_iff_forall_mem_edgeSet (h3 i).2).mp (h4 i) e ((h3 j).2.1 he) hall
    exact Finset.disjoint_left.mp (h2 hij) he_Mi he
  · rw [isInducedMatching_iff_forall_mem_edgeSet (h3 i).2]
    intro e he hall
    rw [h1, Set.mem_iUnion] at he
    rcases he with ⟨j, hej⟩
    by_cases hij : i = j
    · subst hij; exact hej
    · exact False.elim (h4 i j hij e hej hall)

/-- In an `RS` decomposition, for any `i ≠ j`, no edge of `M j` has both endpoints in
`matchingVerts (M i)`. -/
theorem IsRSDecomposition.not_forall_mem_matchingVerts_of_ne {G : SimpleGraph V} {r t : ℕ}
    {M : Fin t → Finset (Sym2 V)} (h : IsRSDecomposition G r t M) {i j : Fin t} (hij : i ≠ j)
    {e : Sym2 V} (he : e ∈ M j) :
    ¬ (∀ v ∈ e, v ∈ matchingVerts (M i : Set (Sym2 V))) :=
  (isRSDecomposition_iff_forall_ne.mp h).2.2.2 i j hij e he

/-- A simple graph `G` is an `(r, t)` Ruzsa–Szemerédi (`RS`) graph if it admits an `(r, t)`-`RS`
decomposition. -/
def IsRSGraph (G : SimpleGraph V) (r t : ℕ) : Prop :=
  ∃ M : Fin t → Finset (Sym2 V), IsRSDecomposition G r t M

/-- Definitional expansion of `IsRSGraph`. -/
lemma isRSGraph_def (G : SimpleGraph V) (r t : ℕ) :
    IsRSGraph G r t = ∃ M : Fin t → Finset (Sym2 V), IsRSDecomposition G r t M := by rfl

/-- Logical characterization of `IsRSGraph`. -/
theorem isRSGraph_iff {G : SimpleGraph V} {r t : ℕ} :
    IsRSGraph G r t ↔ ∃ M : Fin t → Finset (Sym2 V), IsRSDecomposition G r t M := Iff.rfl

/-- A graph `G` is an `(r, 0)`-`RS` graph if and only if `G = ⊥`. -/
@[simp]
theorem isRSGraph_zero_iff {G : SimpleGraph V} {r : ℕ} :
    IsRSGraph G r 0 ↔ G = ⊥ := by
  refine ⟨fun ⟨_, h1, _, _, _⟩ ↦ ?_, ?_⟩
  · rw [← SimpleGraph.edgeSet_inj, h1]; simp
  · rintro rfl
    exact ⟨Fin.elim0, by simp, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- A graph `G` is a `(0, t)`-`RS` graph if and only if `G = ⊥`. -/
@[simp]
theorem isRSGraph_zero_left_iff {G : SimpleGraph V} {t : ℕ} :
    IsRSGraph G 0 t ↔ G = ⊥ := by
  constructor
  · rintro ⟨M, h1, _, h3, _⟩
    rw [← SimpleGraph.edgeSet_inj, h1, SimpleGraph.edgeSet_bot, Set.iUnion_eq_empty]
    intro i; simp [Finset.card_eq_zero.mp (h3 i).1]
  · rintro rfl
    exact ⟨fun _ ↦ ∅, isRSDecomposition_iff_isInducedMatching.mpr
      ⟨by simp, fun _ _ _ ↦ Finset.disjoint_empty_left _,
        fun _ ↦ ⟨rfl, by simp⟩, fun _ ↦ by simp⟩⟩

/-- Every `(r, t)`-`RS` decomposition is an `(r, t)`-`ORS` decomposition. -/
theorem IsRSDecomposition.isORSDecomposition {G : SimpleGraph V} {r t : ℕ}
    {M : Fin t → Finset (Sym2 V)} (h : IsRSDecomposition G r t M) :
    IsORSDecomposition G r t M :=
  ⟨h.1, h.2.1, h.2.2.1, fun _ _ hij _ he ↦
    h.not_forall_mem_matchingVerts_of_ne (ne_of_lt hij) he⟩

/-- Every `(r, t)`-`RS` graph is an `(r, t)`-`ORS` graph. -/
theorem IsRSGraph.isORSGraph {G : SimpleGraph V} {r t : ℕ} (h : IsRSGraph G r t) :
    IsORSGraph G r t :=
  let ⟨M, hM⟩ := h; ⟨M, hM.isORSDecomposition⟩

/-- Graph isomorphisms transport `RS` decompositions. -/
theorem IsRSDecomposition.of_iso {G : SimpleGraph V} {H : SimpleGraph W} {r t : ℕ}
    {M : Fin t → Finset (Sym2 V)} (h : IsRSDecomposition G r t M) (φ : G ≃g H) :
    IsRSDecomposition H r t (fun i ↦ mapEdgeFinset φ.toEquiv.toEmbedding (M i)) := by
  have hORS' := h.isORSDecomposition.of_iso φ
  refine isRSDecomposition_iff_isInducedMatching.mpr ⟨hORS'.1, hORS'.2.1, hORS'.2.2.1, fun i ↦ ?_⟩
  rw [coe_mapEdgeFinset]; exact (h.isInducedMatching i).of_iso φ

/-- Graph isomorphisms preserve `IsRSGraph`. -/
theorem IsRSGraph.of_iso {G : SimpleGraph V} {H : SimpleGraph W} {r t : ℕ}
    (h : IsRSGraph G r t) (φ : G ≃g H) : IsRSGraph H r t :=
  let ⟨_, hM⟩ := h; ⟨_, hM.of_iso φ⟩

/-- Isomorphic graphs have the same `(r, t)`-`RS` status. -/
theorem Iso.isRSGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {r t : ℕ} :
    IsRSGraph G r t ↔ IsRSGraph H r t :=
  ⟨fun h ↦ h.of_iso φ, fun h ↦ h.of_iso φ.symm⟩

/-- $\mathrm{RS}(n, r)$: the maximum $t$ for which there exists an $n$-vertex $(r, t)$-$\mathrm{RS}$
graph. -/
noncomputable def rs (n r : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ G : SimpleGraph (Fin n), IsRSGraph G r t}

/-- Definitional expansion of `rs`. -/
lemma rs_def (n r : ℕ) :
    rs n r = sSup {t : ℕ | ∃ G : SimpleGraph (Fin n), IsRSGraph G r t} := by rfl

end RS

end Papers.arxiv_2502_02455
