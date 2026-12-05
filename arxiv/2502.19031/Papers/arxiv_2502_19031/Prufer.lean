module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Clarke, Alexander Milner, "Computing
   all minimal Markov bases in Macaulay2", arXiv:2502.19031, https://arxiv.org/abs/2502.19031v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Constructive Prüfer Bijection and Weighted Spanning-Tree Enumeration

This module formalizes the spanning-tree, Prüfer-sequence, and edge-choice enumeration theory
underlying the `allMarkovBases` algorithms of Clarke and Milner (`arXiv:2502.19031v1`, Section 2.2)
under standard Lean axioms:

1. **Spanning trees, minimal connectivity, and star trees**:
   - `spanningTreeFinset G` collects all spanning subgraphs `T ≤ G` that are trees, characterized on
     `⊤` by `T.IsTree`;
   - `minimal_connected_iff_isTree` records the equivalence between inclusion-minimal connected
     graphs and trees;
   - `starTree v₀` constructs the star spanning tree centered at `v₀`, computes its vertex degrees
     (`Fintype.card V - 1` at `v₀` and `1` elsewhere), and witnesses that when `3 ≤ Fintype.card V`,
     every undirected edge can be avoided by some spanning tree of `⊤`.
2. **Constructive Prüfer decoding, encoding, and Cayley's formula**:
   - `pruferEdges S s` and `pruferSequence s` implement the computable recursive Prüfer decoder,
     verified on the paper's six-vertex Macaulay2 example `[0, 0, 2, 4]`;
   - `pruferTree s` builds the simple graph decoded from `s : Fin (Fintype.card V - 2) → V`,
     establishing `edgeSet_pruferTree`, `isTree_pruferTree`, and the degree-multiplicity formula
     `(pruferTree s).degree v = 1 + (List.ofFn s).count v`;
   - `pruferEncodeList` and `pruferEncode` implement constructive minimum-leaf deletion, proving
     mutual inverse identities (`pruferEncodeList_pruferEdges`, `pruferEdges_pruferEncodeList`,
     `pruferEncode_pruferTree`, `pruferTree_pruferEncode`) and bundling `pruferEquiv`;
   - `card_spanningTreeFinset_top` deduces Cayley's formula `|V| ^ (|V| - 2)` for arbitrary finite
     vertex types without any linear-order hypothesis.
3. **Edge choice functions and modified Prüfer counting**:
   - `EdgeChoice α e` and `TreeEdgeChoices α T` formalize endpoint-indexed choice functions on
     edges and spanning trees, with cardinality `∏ c, |α c| ^ (T.degree c)` via incident-neighbor
     currying (`treeEdgeChoicesEquivPiNeighborSet`);
   - `modifiedPruferEquiv` and `sum_spanningTreeFinset_card_treeEdgeChoices` establish the modified
     Prüfer bijection and weighted spanning-tree count `(∏ c, |α c|) * (∑ c, |α c|) ^ (|C| - 2)`;
   - `natCard_treeEdgeChoices_starTree`, `card_treeEdgeChoices_starTree_ne`, and
     `natCard_treeEdgeChoices_eq_const_iff` compare edge-choice counts across star spanning trees
     and characterize when all spanning trees carry equal choice-function counts.

## Main declarations

- `Papers.arxiv_2502_19031.spanningTreeFinset`
- `Papers.arxiv_2502_19031.minimal_connected_iff_isTree`
- `Papers.arxiv_2502_19031.starTree`, `Papers.arxiv_2502_19031.isTree_starTree`,
  `Papers.arxiv_2502_19031.degree_starTree_self`,
  `Papers.arxiv_2502_19031.degree_starTree_of_ne`,
  `Papers.arxiv_2502_19031.not_adj_starTree_of_ne`,
  `Papers.arxiv_2502_19031.exists_mem_spanningTreeFinset_top_notMem_edgeSet`
- `Papers.arxiv_2502_19031.pruferEdges`, `Papers.arxiv_2502_19031.pruferSequence`,
  `Papers.arxiv_2502_19031.pruferSequence_example`
- `Papers.arxiv_2502_19031.pruferTree`, `Papers.arxiv_2502_19031.edgeSet_pruferTree`,
  `Papers.arxiv_2502_19031.isTree_pruferTree`,
  `Papers.arxiv_2502_19031.natCard_neighborSet_pruferTree`,
  `Papers.arxiv_2502_19031.degree_pruferTree`
- `Papers.arxiv_2502_19031.pruferEncodeList`, `Papers.arxiv_2502_19031.pruferEncode`,
  `Papers.arxiv_2502_19031.pruferEquiv`,
  `Papers.arxiv_2502_19031.card_spanningTreeFinset_top`
- `Papers.arxiv_2502_19031.EdgeChoice`, `Papers.arxiv_2502_19031.card_edgeChoice`,
  `Papers.arxiv_2502_19031.TreeEdgeChoices`, `Papers.arxiv_2502_19031.card_treeEdgeChoices`
- `Papers.arxiv_2502_19031.modifiedPruferEquiv`,
  `Papers.arxiv_2502_19031.sum_spanningTreeFinset_card_treeEdgeChoices`,
  `Papers.arxiv_2502_19031.card_treeEdgeChoices_starTree_ne`,
  `Papers.arxiv_2502_19031.natCard_treeEdgeChoices_eq_const_iff`

## Source correspondence

- `main.tex` (`arXiv:2502.19031v1`), Section 2.1 (line 257):
  `minimal_connected_iff_isTree`.
- `main.tex` (`arXiv:2502.19031v1`), Section 2.2, Algorithm 1
  (lines 295–307): `spanningTreeFinset`, `EdgeChoice`, `TreeEdgeChoices`, `card_edgeChoice`,
  `card_treeEdgeChoices`.
- `main.tex` (`arXiv:2502.19031v1`), Section 2.2 and Figure 2
  (lines 317–328), citing Prüfer [Prü18]: `pruferEdges`, `pruferSequence`,
  `pruferSequence_example`, `pruferSequence_0123`, `pruferSequence_0123_ne_example`, `pruferTree`,
  `pruferEncodeList`, `pruferEncode`, `pruferEquiv`, `card_spanningTreeFinset_top`.
- `main.tex` (`arXiv:2502.19031v1`), Section 2.2 (lines 331–338),
  citing Charalambous–Katsabekis–Thoma [CKT07]: `modifiedPruferEquiv`,
  `sum_spanningTreeFinset_card_treeEdgeChoices`.
- `main.tex` (`arXiv:2502.19031v1`), Section 2.3 (lines 344–398):
  `starTree`, `exists_mem_spanningTreeFinset_top_notMem_edgeSet`,
  `card_treeEdgeChoices_starTree_ne`, `natCard_treeEdgeChoices_eq_const_iff`.

## Formalization Notes

- `main.tex` (`arXiv:2502.19031v1`), Section 2.2, line 317:
  The prose refers to "the sequence $\{0,1,2,3\}$" immediately before listing `i6`
  (`pruferSequence {0,0,2,4}`, line 319) and Figure 2 (`{0,0,2,4}`, line 326). On `Fin 6`,
  `[0, 1, 2, 3]` decodes to the path `{s(0, 4), s(1, 0), s(2, 1), s(3, 2), s(3, 5)}` rather than
  `{s(0, 1), s(0, 3), s(0, 2), s(4, 2), s(4, 5)}` (`pruferSequence_0123`,
  `pruferSequence_0123_ne_example`), whereas `[0, 0, 2, 4]` produces the displayed output
  (`pruferSequence_example`).
-/

public section

namespace Papers.arxiv_2502_19031

/-! ### 1. Spanning Trees, Minimal Connectivity, and Star Spanning Trees -/

section SpanningTrees

/-- The finset of spanning trees of a simple graph `G` on a finite vertex type `V`, consisting of
all spanning subgraphs `T ≤ G` that are trees. -/
noncomputable def spanningTreeFinset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (SimpleGraph V) :=
  ({T : SimpleGraph V | T ≤ G ∧ T.IsTree} : Set (SimpleGraph V)).toFinite.toFinset

/-- Definitional unfolding of `spanningTreeFinset`. -/
theorem spanningTreeFinset_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    spanningTreeFinset G =
      ({T : SimpleGraph V | T ≤ G ∧ T.IsTree} : Set (SimpleGraph V)).toFinite.toFinset := by
  rfl

@[simp, grind =]
theorem mem_spanningTreeFinset_iff {V : Type*} [Fintype V] {G T : SimpleGraph V} :
    T ∈ spanningTreeFinset G ↔ T ≤ G ∧ T.IsTree := by
  simp [spanningTreeFinset]

/-- Membership in `spanningTreeFinset ⊤` reduces to `SimpleGraph.IsTree`. -/
@[grind =]
theorem mem_spanningTreeFinset_top_iff {V : Type*} [Fintype V] {T : SimpleGraph V} :
    T ∈ spanningTreeFinset (⊤ : SimpleGraph V) ↔ T.IsTree := by
  simp

/-- A simple graph is inclusion-minimally connected if and only if it is a tree. -/
theorem minimal_connected_iff_isTree {V : Type*} {G : SimpleGraph V} :
    Minimal SimpleGraph.Connected G ↔ G.IsTree :=
  SimpleGraph.isTree_iff_minimal_connected.symm

/-- The star graph on `V` centered at `v₀`, where two distinct vertices are adjacent if and only if
at least one of them equals `v₀`. -/
@[expose] def starTree {V : Type*} (v₀ : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (x = v₀ ∨ y = v₀)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `starTree`. -/
theorem starTree_def {V : Type*} (v₀ : V) :
    starTree v₀ =
      SimpleGraph.mk (fun x y ↦ x ≠ y ∧ (x = v₀ ∨ y = v₀))
        ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩ ⟨fun _ h ↦ h.1 rfl⟩ :=
  rfl

@[simp, grind =]
theorem starTree_adj {V : Type*} (v₀ x y : V) :
    (starTree v₀).Adj x y ↔ x ≠ y ∧ (x = v₀ ∨ y = v₀) :=
  Iff.rfl

/-- Decidable adjacency instance on `starTree v₀` for types with decidable equality. -/
instance instDecidableRelStarTreeAdj {V : Type*} [DecidableEq V] (v₀ : V) :
    DecidableRel (starTree v₀).Adj :=
  fun _ _ ↦ instDecidableAnd

/-- Two vertices both distinct from the center `v₀` are non-adjacent in `starTree v₀`. -/
theorem not_adj_starTree_of_ne {V : Type*} {v₀ x y : V} (hx : x ≠ v₀) (hy : y ≠ v₀) :
    ¬ (starTree v₀).Adj x y := by
  rintro ⟨_, rfl | rfl⟩
  · exact hx rfl
  · exact hy rfl

private lemma reachable_starTree_center {V : Type*} (v₀ x : V) :
    (starTree v₀).Reachable v₀ x := by
  by_cases hx : x = v₀
  · subst hx; exact .rfl
  · exact SimpleGraph.Adj.reachable ⟨Ne.symm hx, Or.inl rfl⟩

/-- For every center `v₀ : V`, the star graph `starTree v₀` is a tree. -/
theorem isTree_starTree {V : Type*} (v₀ : V) : (starTree v₀).IsTree := by
  have _ : Nonempty V := ⟨v₀⟩
  refine ⟨⟨fun x y ↦ (reachable_starTree_center v₀ x).symm.trans
    (reachable_starTree_center v₀ y)⟩, ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro x y hadj
  have hleaf : ∀ u w : V, u ≠ v₀ →
      ¬ ((starTree v₀).deleteEdges {s(v₀, u)}).Reachable w u ∨ w = u := by
    intro u w hu
    by_contra h
    push Not at h
    rcases h with ⟨⟨p⟩, hwu⟩
    have ⟨r⟩ : ((starTree v₀).deleteEdges {s(v₀, u)}).Reachable u w := p.reverse.reachable
    cases r with
    | nil => exact hwu rfl
    | @cons _ _ _ hfirst _ =>
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, starTree_adj] at hfirst
      rcases hfirst with ⟨⟨_, rfl | rfl⟩, hne_edge⟩
      · exact hu rfl
      · exact hne_edge Sym2.eq_swap
  rcases hadj.2 with rfl | rfl
  · rw [SimpleGraph.isBridge_iff]
    exact fun hreach ↦ (hleaf y x hadj.1.symm).elim (· hreach) hadj.1
  · rw [SimpleGraph.isBridge_iff, Sym2.eq_swap]
    exact fun hreach ↦ (hleaf x y hadj.1).elim (· hreach.symm) (hadj.1 ∘ Eq.symm)

/-- For every `v₀ : V` on a finite type `V`, `starTree v₀` belongs to `spanningTreeFinset ⊤`. -/
theorem mem_spanningTreeFinset_top_starTree {V : Type*} [Fintype V] (v₀ : V) :
    starTree v₀ ∈ spanningTreeFinset (⊤ : SimpleGraph V) :=
  mem_spanningTreeFinset_top_iff.mpr (isTree_starTree v₀)

/-- On a finite vertex type with `3 ≤ Fintype.card V`, for every unordered pair `e : Sym2 V`, there
exists a spanning tree of `⊤` that avoids `e`. -/
theorem exists_mem_spanningTreeFinset_top_notMem_edgeSet {V : Type*} [Fintype V]
    (hV : 3 ≤ Fintype.card V) (e : Sym2 V) :
    ∃ T ∈ spanningTreeFinset (⊤ : SimpleGraph V), e ∉ T.edgeSet := by
  classical
  induction e using Sym2.ind with
  | _ x y =>
    have hcard : ({x, y} : Finset V).card ≤ 2 := Finset.card_insert_le x {y}
    have hne : (Finset.univ \ ({x, y} : Finset V)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have := Finset.card_le_card hempty
      rw [Finset.card_univ] at this
      omega
    obtain ⟨v₀, hv₀⟩ := hne
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hv₀
    refine ⟨starTree v₀, mem_spanningTreeFinset_top_starTree v₀, ?_⟩
    rw [SimpleGraph.mem_edgeSet]
    exact not_adj_starTree_of_ne (fun h ↦ hv₀.2 (Or.inl h.symm)) (fun h ↦ hv₀.2 (Or.inr h.symm))

/-- The neighborhood of the center `v₀` in `starTree v₀` is `{v₀}ᶜ`. -/
@[simp]
theorem neighborSet_starTree_self {V : Type*} (v₀ : V) :
    (starTree v₀).neighborSet v₀ = {v₀}ᶜ := by
  ext w
  simp [SimpleGraph.mem_neighborSet, eq_comm]

/-- For `v ≠ v₀`, the neighborhood of `v` in `starTree v₀` is the singleton `{v₀}`. -/
theorem neighborSet_starTree_of_ne {V : Type*} {v₀ v : V} (hv : v ≠ v₀) :
    (starTree v₀).neighborSet v = {v₀} := by
  ext w
  simp only [SimpleGraph.mem_neighborSet, starTree_adj, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h.resolve_left hv, fun hw ↦ ⟨hw ▸ hv, Or.inr hw⟩⟩

/-- The degree of the center `v₀` in `starTree v₀` equals `Fintype.card V - 1`. -/
theorem degree_starTree_self {V : Type*} [Fintype V] (v₀ : V)
    [Fintype ((starTree v₀).neighborSet v₀)] :
    (starTree v₀).degree v₀ = Fintype.card V - 1 := by
  rw [← SimpleGraph.ncard_neighborSet, neighborSet_starTree_self,
    Set.ncard_compl ({v₀} : Set V), Set.ncard_singleton, Nat.card_eq_fintype_card]

/-- Every non-center vertex `v ≠ v₀` has degree `1` in `starTree v₀`. -/
theorem degree_starTree_of_ne {V : Type*} {v₀ v : V} (hv : v ≠ v₀)
    [Fintype ((starTree v₀).neighborSet v)] :
    (starTree v₀).degree v = 1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_eq_one_iff.mpr
    ⟨⟨v₀, by simp [hv]⟩, fun ⟨w, hw⟩ ↦ Subtype.ext (neighborSet_starTree_of_ne hv ▸ hw)⟩

end SpanningTrees

/-! ### 2. Constructive Prüfer Decoding, Encoding, and Bijection -/

section PruferBijection

/-- Constructively decode a sequence `s : List V` on an active vertex finset `S : Finset V` into
a finset of undirected edges in `Sym2 V` by iteratively pairing the minimum element of
`S \ s.toFinset` with the head of `s`, and joining the two remaining vertices when `s = []`. -/
@[expose] def pruferEdges {V : Type*} [LinearOrder V] (S : Finset V) : List V → Finset (Sym2 V)
  | [] => if h : S.Nonempty then {s(S.min' h, S.max' h)} else ∅
  | p :: s =>
      if h : (S \ (p :: s).toFinset).Nonempty then
        let ℓ := (S \ (p :: s).toFinset).min' h
        insert s(ℓ, p) (pruferEdges (S.erase ℓ) s)
      else ∅

@[simp]
theorem pruferEdges_nil {V : Type*} [LinearOrder V] (S : Finset V) :
    pruferEdges S [] = if h : S.Nonempty then {s(S.min' h, S.max' h)} else ∅ :=
  rfl

theorem pruferEdges_cons {V : Type*} [LinearOrder V] (S : Finset V) (p : V) (s : List V) :
    pruferEdges S (p :: s) =
      if h : (S \ (p :: s).toFinset).Nonempty then
        let ℓ := (S \ (p :: s).toFinset).min' h
        insert s(ℓ, p) (pruferEdges (S.erase ℓ) s)
      else ∅ :=
  rfl

/-- Decode a Prüfer sequence `s : List (Fin n)` into the edge finset of the associated labeled
spanning tree on `Fin n`, matching `pruferSequence` in the `allMarkovBases` Macaulay2 package. -/
@[expose] def pruferSequence {n : ℕ} (s : List (Fin n)) : Finset (Sym2 (Fin n)) :=
  pruferEdges Finset.univ s

/-- Definitional unfolding of `pruferSequence`. -/
theorem pruferSequence_def {n : ℕ} (s : List (Fin n)) :
    pruferSequence s = pruferEdges Finset.univ s :=
  rfl

/-- Concrete verification of the Macaulay2 example `pruferSequence {0, 0, 2, 4}` on `Fin 6`. -/
theorem pruferSequence_example :
    pruferSequence ([0, 0, 2, 4] : List (Fin 6)) =
      {s(0, 1), s(0, 3), s(0, 2), s(4, 2), s(4, 5)} := by
  decide

/-- Decoding the sequence `[0, 1, 2, 3]` on `Fin 6` yields the path on `4 - 0 - 1 - 2 - 3 - 5`. -/
theorem pruferSequence_0123 :
    pruferSequence ([0, 1, 2, 3] : List (Fin 6)) =
      {s(0, 4), s(1, 0), s(2, 1), s(3, 2), s(3, 5)} := by
  decide

/-- On `Fin 6`, `pruferSequence [0, 1, 2, 3]` differs from the tree `{s(0,1), s(0,3), s(0,2),
s(4,2), s(4,5)}` of listing `o6` and Figure 2 (`pruferSequence [0, 0, 2, 4]`). -/
theorem pruferSequence_0123_ne_example :
    pruferSequence ([0, 1, 2, 3] : List (Fin 6)) ≠
      {s(0, 1), s(0, 3), s(0, 2), s(4, 2), s(4, 5)} := by
  decide

private lemma sdiff_toFinset_nonempty {V : Type*} [DecidableEq V] {S : Finset V} {L : List V}
    (hcard : L.length < S.card) : (S \ L.toFinset).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
  have hle : S.card ≤ L.length := (Finset.card_le_card h).trans L.toFinset_card_le
  omega

private lemma card_eq_two_min'_max' {V : Type*} [LinearOrder V] {S : Finset V}
    (hcard : S.card = 2) :
    ∃ hS : S.Nonempty, S.min' hS < S.max' hS ∧ S = {S.min' hS, S.max' hS} := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨hS, ?_⟩
  obtain ⟨x, y, hxy, hSeq⟩ := Finset.card_eq_two.mp hcard
  have hpair : ∀ u v : V, u < v → S = {u, v} → S.min' hS = u ∧ S.max' hS = v := by
    intro u v huv hSuv
    refine ⟨le_antisymm (Finset.min'_le S u (by simp [hSuv]))
        (Finset.le_min' S hS u fun z hz ↦ ?_),
      le_antisymm (Finset.max'_le S hS v fun z hz ↦ ?_)
        (Finset.le_max' S v (by simp [hSuv]))⟩
    · rw [hSuv, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact le_rfl
      · exact huv.le
    · rw [hSuv, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact huv.le
      · exact le_rfl
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨hmin, hmax⟩ := hpair x y hlt hSeq
    rw [hmin, hmax]; exact ⟨hlt, hSeq⟩
  · exact (hxy rfl).elim
  · have hSeq' : S = {y, x} := hSeq.trans (Finset.pair_comm x y)
    obtain ⟨hmin, hmax⟩ := hpair y x hgt hSeq'
    rw [hmin, hmax]; exact ⟨hgt, hSeq'⟩

private lemma pruferEdges_cons_of_nonempty {V : Type*} [LinearOrder V] (S : Finset V) (p : V)
    (s : List V) (h : (S \ (p :: s).toFinset).Nonempty) :
    pruferEdges S (p :: s) =
      insert s((S \ (p :: s).toFinset).min' h, p)
        (pruferEdges (S.erase ((S \ (p :: s).toFinset).min' h)) s) := by
  rw [pruferEdges_cons]
  split_ifs
  rfl

private lemma pruferEdges_nil_of_nonempty {V : Type*} [LinearOrder V] (S : Finset V)
    (h : S.Nonempty) :
    pruferEdges S [] = {s(S.min' h, S.max' h)} := by
  rw [pruferEdges_nil]
  split_ifs
  rfl

private lemma pruferConsStep_spec {V : Type*} [LinearOrder V] {S : Finset V} {p : V} {s : List V}
    (hsub : ∀ x ∈ p :: s, x ∈ S) (hcard : S.card = (p :: s).length + 2)
    (hne : (S \ (p :: s).toFinset).Nonempty) :
    let ℓ := (S \ (p :: s).toFinset).min' hne
    ℓ ∈ S ∧ ℓ ∉ p :: s ∧ p ∈ S ∧ ℓ ≠ p ∧ p ∈ S.erase ℓ ∧
      (∀ x ∈ s, x ∈ S.erase ℓ) ∧ (S.erase ℓ).card = s.length + 2 := by
  intro ℓ
  have hℓ_mem : ℓ ∈ S \ (p :: s).toFinset := Finset.min'_mem _ hne
  rw [Finset.mem_sdiff, List.mem_toFinset] at hℓ_mem
  have hpS : p ∈ S := hsub p List.mem_cons_self
  have hℓ_ne_p : ℓ ≠ p := fun h ↦ hℓ_mem.2 (h ▸ List.mem_cons_self)
  refine ⟨hℓ_mem.1, hℓ_mem.2, hpS, hℓ_ne_p, Finset.mem_erase.mpr ⟨hℓ_ne_p.symm, hpS⟩,
    fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hℓ_mem.2 (h ▸ List.mem_cons_of_mem p hx),
      hsub x (List.mem_cons_of_mem p hx)⟩, ?_⟩
  rw [Finset.card_erase_of_mem hℓ_mem.1]; simp only [List.length_cons] at hcard; omega

private lemma pruferEdges_mem_subset_and_not_isDiag {V : Type*} [LinearOrder V] :
    ∀ (s : List V) (S : Finset V), (∀ x ∈ s, x ∈ S) → S.card = s.length + 2 →
      ∀ e ∈ pruferEdges S s, (∀ v ∈ e, v ∈ S) ∧ ¬ e.IsDiag
  | [], S, _, hcard => by
      obtain ⟨hS, hlt, _⟩ := card_eq_two_min'_max' hcard
      rw [pruferEdges_nil_of_nonempty S hS]
      intro e he
      rw [Finset.mem_singleton] at he
      subst he
      refine ⟨fun v hv ↦ ?_, Sym2.mk_isDiag_iff.not.mpr hlt.ne⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact Finset.min'_mem S hS
      · exact Finset.max'_mem S hS
  | p :: s, S, hsub, hcard => by
      have hne : (S \ (p :: s).toFinset).Nonempty := sdiff_toFinset_nonempty (by simp [hcard])
      obtain ⟨hℓS, _, hpS, hℓ_ne_p, _, hsub', hcard'⟩ := pruferConsStep_spec hsub hcard hne
      rw [pruferEdges_cons_of_nonempty S p s hne]
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · refine ⟨fun v hv ↦ ?_, Sym2.mk_isDiag_iff.not.mpr hℓ_ne_p⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact hℓS
        · exact hpS
      · obtain ⟨hmem', hdiag'⟩ := pruferEdges_mem_subset_and_not_isDiag s _ hsub' hcard' e he'
        exact ⟨fun v hv ↦ Finset.mem_of_mem_erase (hmem' v hv), hdiag'⟩

private lemma card_pruferEdges {V : Type*} [LinearOrder V] :
    ∀ (s : List V) (S : Finset V), (∀ x ∈ s, x ∈ S) → S.card = s.length + 2 →
      (pruferEdges S s).card = s.length + 1
  | [], S, _, hcard => by
      obtain ⟨hS, _, _⟩ := card_eq_two_min'_max' hcard
      rw [pruferEdges_nil_of_nonempty S hS]; simp
  | p :: s, S, hsub, hcard => by
      have hne : (S \ (p :: s).toFinset).Nonempty := sdiff_toFinset_nonempty (by simp [hcard])
      obtain ⟨_, _, _, _, _, hsub', hcard'⟩ := pruferConsStep_spec hsub hcard hne
      set ℓ := (S \ (p :: s).toFinset).min' hne
      have hnotMem : s(ℓ, p) ∉ pruferEdges (S.erase ℓ) s := fun hm ↦
        (Finset.notMem_erase ℓ S)
          ((pruferEdges_mem_subset_and_not_isDiag s (S.erase ℓ) hsub' hcard' _ hm).1 ℓ
            (Sym2.mem_mk_left ℓ p))
      rw [pruferEdges_cons_of_nonempty S p s hne, Finset.card_insert_of_notMem hnotMem,
        card_pruferEdges s (S.erase ℓ) hsub' hcard']
      simp [Nat.add_comm]

private lemma reachable_fromEdgeSet_pruferEdges {V : Type*} [LinearOrder V] :
    ∀ (s : List V) (S : Finset V), (∀ x ∈ s, x ∈ S) → S.card = s.length + 2 →
      ∀ u ∈ S, ∀ v ∈ S,
        (SimpleGraph.fromEdgeSet (pruferEdges S s : Set (Sym2 V))).Reachable u v
  | [], S, _, hcard => by
      obtain ⟨hS, hlt, hSeq⟩ := card_eq_two_min'_max' hcard
      set a := S.min' hS
      set b := S.max' hS
      have hadj : (SimpleGraph.fromEdgeSet (pruferEdges S [] : Set (Sym2 V))).Adj a b := by
        rw [SimpleGraph.fromEdgeSet_adj, pruferEdges_nil_of_nonempty S hS]
        exact ⟨Finset.mem_coe.mpr (Finset.mem_singleton_self _), hlt.ne⟩
      intro u hu v hv
      rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact .rfl
      · exact hadj.reachable
      · exact hadj.symm.reachable
      · exact .rfl
  | p :: s, S, hsub, hcard => by
      have hne : (S \ (p :: s).toFinset).Nonempty := sdiff_toFinset_nonempty (by simp [hcard])
      obtain ⟨_, _, _, hℓ_ne_p, hp_er, hsub', hcard'⟩ := pruferConsStep_spec hsub hcard hne
      set ℓ := (S \ (p :: s).toFinset).min' hne
      set G := SimpleGraph.fromEdgeSet (pruferEdges S (p :: s) : Set (Sym2 V))
      set G' := SimpleGraph.fromEdgeSet (pruferEdges (S.erase ℓ) s : Set (Sym2 V))
      have hle : G' ≤ G := by
        apply SimpleGraph.fromEdgeSet_mono
        rw [pruferEdges_cons_of_nonempty S p s hne, Finset.coe_insert]
        exact Set.subset_insert _ _
      have hadj : G.Adj ℓ p := by
        rw [SimpleGraph.fromEdgeSet_adj, pruferEdges_cons_of_nonempty S p s hne]
        exact ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _), hℓ_ne_p⟩
      have hreach_p : ∀ x ∈ S, G.Reachable p x := fun x hx ↦ by
        by_cases hxℓ : x = ℓ
        · subst hxℓ; exact hadj.symm.reachable
        · exact (reachable_fromEdgeSet_pruferEdges s (S.erase ℓ) hsub' hcard' p hp_er x
            (Finset.mem_erase.mpr ⟨hxℓ, hx⟩)).mono hle
      exact fun u hu v hv ↦ (hreach_p u hu).symm.trans (hreach_p v hv)

private lemma filter_adj_fromEdgeSet_pruferEdges_card {V : Type*} [LinearOrder V] :
    ∀ (s : List V) (S : Finset V), (∀ x ∈ s, x ∈ S) → S.card = s.length + 2 →
      ∀ v ∈ S,
        (S.filter ((SimpleGraph.fromEdgeSet (pruferEdges S s : Set (Sym2 V))).Adj v)).card =
          1 + s.count v
  | [], S, _, hcard => by
      obtain ⟨hS, hlt, hSeq⟩ := card_eq_two_min'_max' hcard
      let a := S.min' hS
      let b := S.max' hS
      let G := SimpleGraph.fromEdgeSet (pruferEdges S [] : Set (Sym2 V))
      have hadj_iff : ∀ x y : V, G.Adj x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        intro x y
        change (s(x, y) ∈ (pruferEdges S [] : Set (Sym2 V)) ∧ x ≠ y) ↔
          (x = a ∧ y = b) ∨ (x = b ∧ y = a)
        rw [pruferEdges_nil_of_nonempty S hS, Finset.coe_singleton, Set.mem_singleton_iff,
          Sym2.eq_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts
          [hlt.ne, hlt.ne']⟩⟩
      intro v hv
      change (S.filter (G.Adj v)).card = 1 + ([] : List V).count v
      have hv_ab : v = a ∨ v = b := by
        rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at hv; exact hv
      rcases hv_ab with rfl | rfl
      · have hf : S.filter (G.Adj a) = {b} := by
          ext w
          have hwS : w ∈ S ↔ w = a ∨ w = b := by
            rw [hSeq, Finset.mem_insert, Finset.mem_singleton]
          rw [Finset.mem_filter, Finset.mem_singleton, hwS, hadj_iff]
          exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ (hlt.ne h2.1).elim),
            fun hw ↦ ⟨Or.inr hw, Or.inl ⟨rfl, hw⟩⟩⟩
        rw [hf]; simp
      · have hf : S.filter (G.Adj b) = {a} := by
          ext w
          have hwS : w ∈ S ↔ w = a ∨ w = b := by
            rw [hSeq, Finset.mem_insert, Finset.mem_singleton]
          rw [Finset.mem_filter, Finset.mem_singleton, hwS, hadj_iff]
          exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ (hlt.ne h1.1.symm).elim) (fun h2 ↦ h2.2),
            fun hw ↦ ⟨Or.inl hw, Or.inr ⟨rfl, hw⟩⟩⟩
        rw [hf]; simp
  | p :: s, S, hsub, hcard => by
      have hne : (S \ (p :: s).toFinset).Nonempty := sdiff_toFinset_nonempty (by simp [hcard])
      obtain ⟨hℓS, hℓ_notMem_ps, hpS, hℓ_ne_p, hp_er, hsub', hcard'⟩ :=
        pruferConsStep_spec hsub hcard hne
      set ℓ := (S \ (p :: s).toFinset).min' hne
      let G := SimpleGraph.fromEdgeSet (pruferEdges S (p :: s) : Set (Sym2 V))
      let G' := SimpleGraph.fromEdgeSet (pruferEdges (S.erase ℓ) s : Set (Sym2 V))
      have hadj_G : ∀ x y : V, G.Adj x y ↔ (s(x, y) = s(ℓ, p) ∧ x ≠ y) ∨ G'.Adj x y := by
        intro x y
        change (s(x, y) ∈ (pruferEdges S (p :: s) : Set (Sym2 V)) ∧ x ≠ y) ↔
          (s(x, y) = s(ℓ, p) ∧ x ≠ y) ∨
            (s(x, y) ∈ (pruferEdges (S.erase ℓ) s : Set (Sym2 V)) ∧ x ≠ y)
        rw [pruferEdges_cons_of_nonempty S p s hne, Finset.coe_insert, Set.mem_insert_iff]
        tauto
      have hnot_G'_ℓ : ∀ w : V, ¬ G'.Adj ℓ w := fun w hw ↦ by
        exact (Finset.notMem_erase ℓ S)
          ((pruferEdges_mem_subset_and_not_isDiag s (S.erase ℓ) hsub' hcard' _ hw.1).1 ℓ
            (Sym2.mem_mk_left ℓ w))
      intro v hv
      change (S.filter (G.Adj v)).card = 1 + (p :: s).count v
      by_cases hvℓ : v = ℓ
      · subst hvℓ
        have hf : S.filter (G.Adj ℓ) = {p} := by
          ext w
          rw [Finset.mem_filter, Finset.mem_singleton, hadj_G]
          constructor
          · rintro ⟨_, ⟨heq, hne'⟩ | hw'⟩
            · rcases Sym2.eq_iff.mp heq with ⟨_, hwp⟩ | ⟨_, hwℓ⟩
              · exact hwp
              · exact (hne' hwℓ.symm).elim
            · exact (hnot_G'_ℓ w hw').elim
          · rintro rfl
            exact ⟨hpS, Or.inl ⟨rfl, hℓ_ne_p⟩⟩
        rw [hf, Finset.card_singleton, List.count_eq_zero.mpr hℓ_notMem_ps]
      · by_cases hvp : v = p
        · subst hvp
          have hf : S.filter (G.Adj v) = insert ℓ ((S.erase ℓ).filter (G'.Adj v)) := by
            ext w
            rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase, hadj_G]
            constructor
            · rintro ⟨hwS, ⟨heq, _⟩ | hw'⟩
              · rcases Sym2.eq_iff.mp heq with ⟨hvℓ', _⟩ | ⟨_, hwℓ⟩
                · exact (hvℓ hvℓ').elim
                · exact Or.inl hwℓ
              · exact Or.inr ⟨⟨fun h ↦ hnot_G'_ℓ v (h ▸ hw').symm, hwS⟩, hw'⟩
            · rintro (rfl | ⟨⟨_, hwS⟩, hw'⟩)
              · exact ⟨hℓS, Or.inl ⟨Sym2.eq_swap, hvℓ⟩⟩
              · exact ⟨hwS, Or.inr hw'⟩
          have hℓ_notMem : ℓ ∉ (S.erase ℓ).filter (G'.Adj v) := by simp
          rw [hf, Finset.card_insert_of_notMem hℓ_notMem,
            filter_adj_fromEdgeSet_pruferEdges_card s (S.erase ℓ) hsub' hcard' v hp_er,
            List.count_cons_self]
          omega
        · have hv_er : v ∈ S.erase ℓ := Finset.mem_erase.mpr ⟨hvℓ, hv⟩
          have hf : S.filter (G.Adj v) = (S.erase ℓ).filter (G'.Adj v) := by
            ext w
            rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_erase, hadj_G]
            constructor
            · rintro ⟨hwS, ⟨heq, _⟩ | hw'⟩
              · rcases Sym2.eq_iff.mp heq with ⟨hvℓ', _⟩ | ⟨hvp', _⟩
                · exact (hvℓ hvℓ').elim
                · exact (hvp hvp').elim
              · exact ⟨⟨fun h ↦ hnot_G'_ℓ v (h ▸ hw').symm, hwS⟩, hw'⟩
            · rintro ⟨⟨_, hwS⟩, hw'⟩
              exact ⟨hwS, Or.inr hw'⟩
          rw [hf, filter_adj_fromEdgeSet_pruferEdges_card s (S.erase ℓ) hsub' hcard' v hv_er,
            List.count_cons_of_ne (Ne.symm hvp)]

/-- The labeled graph on `V` decoded from a Prüfer sequence `s : Fin (Fintype.card V - 2) → V`
via `pruferEdges Finset.univ (List.ofFn s)`. -/
@[expose] def pruferTree {V : Type*} [Fintype V] [LinearOrder V]
    (s : Fin (Fintype.card V - 2) → V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (pruferEdges Finset.univ (List.ofFn s) : Set (Sym2 V))

/-- Definitional unfolding of `pruferTree`. -/
theorem pruferTree_def {V : Type*} [Fintype V] [LinearOrder V]
    (s : Fin (Fintype.card V - 2) → V) :
    pruferTree s = SimpleGraph.fromEdgeSet (pruferEdges Finset.univ (List.ofFn s) : Set (Sym2 V)) :=
  rfl

/-- Decidable adjacency instance for `pruferTree s`. -/
instance instDecidableRelPruferTreeAdj {V : Type*} [Fintype V] [LinearOrder V]
    (s : Fin (Fintype.card V - 2) → V) : DecidableRel (pruferTree s).Adj := by
  rw [pruferTree_def]
  infer_instance

/-- When `2 ≤ Fintype.card V`, the edge set of `pruferTree s` equals
`pruferEdges Finset.univ (List.ofFn s)` (since no diagonal edges occur). -/
theorem edgeSet_pruferTree {V : Type*} [Fintype V] [LinearOrder V] (hV : 2 ≤ Fintype.card V)
    (s : Fin (Fintype.card V - 2) → V) :
    (pruferTree s).edgeSet = (pruferEdges Finset.univ (List.ofFn s) : Set (Sym2 V)) := by
  rw [pruferTree_def, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  intro e he
  rw [Finset.mem_coe] at he
  have hcard : (Finset.univ : Finset V).card = (List.ofFn s).length + 2 := by
    rw [Finset.card_univ, List.length_ofFn]; omega
  exact (pruferEdges_mem_subset_and_not_isDiag (List.ofFn s) Finset.univ
    (fun _ _ ↦ Finset.mem_univ _) hcard e he).2

/-- When `2 ≤ Fintype.card V`, every Prüfer sequence `s : Fin (Fintype.card V - 2) → V` decodes to
a tree on `V`. -/
theorem isTree_pruferTree {V : Type*} [Fintype V] [LinearOrder V] (hV : 2 ≤ Fintype.card V)
    (s : Fin (Fintype.card V - 2) → V) : (pruferTree s).IsTree := by
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hcard : (Finset.univ : Finset V).card = (List.ofFn s).length + 2 := by
    rw [Finset.card_univ, List.length_ofFn]; omega
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ reachable_fromEdgeSet_pruferEdges (List.ofFn s) Finset.univ
    (fun _ _ ↦ Finset.mem_univ _) hcard u (Finset.mem_univ u) v (Finset.mem_univ v)⟩, ?_⟩
  rw [edgeSet_pruferTree hV s, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    card_pruferEdges (List.ofFn s) Finset.univ (fun _ _ ↦ Finset.mem_univ _) hcard,
    List.length_ofFn, Nat.card_eq_fintype_card]
  omega

/-- For `2 ≤ Fintype.card V`, the neighborhood cardinality of `v` in `pruferTree s` equals
`1 + (List.ofFn s).count v`. -/
theorem natCard_neighborSet_pruferTree {V : Type*} [Fintype V] [LinearOrder V]
    (hV : 2 ≤ Fintype.card V) (s : Fin (Fintype.card V - 2) → V) (v : V) :
    Nat.card ((pruferTree s).neighborSet v) = 1 + (List.ofFn s).count v := by
  have hcard : (Finset.univ : Finset V).card = (List.ofFn s).length + 2 := by
    rw [Finset.card_univ, List.length_ofFn]; omega
  have hset : ((Finset.univ.filter ((pruferTree s).Adj v) : Finset V) : Set V) =
      (pruferTree s).neighborSet v := by
    ext w; simp [SimpleGraph.mem_neighborSet]
  rw [← hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact filter_adj_fromEdgeSet_pruferEdges_card (List.ofFn s) Finset.univ
    (fun _ _ ↦ Finset.mem_univ _) hcard v (Finset.mem_univ v)

/-- For `2 ≤ Fintype.card V`, the degree of each vertex `v : V` in `pruferTree s` equals
`1 + (List.ofFn s).count v`. -/
theorem degree_pruferTree {V : Type*} [Fintype V] [LinearOrder V] (hV : 2 ≤ Fintype.card V)
    (s : Fin (Fintype.card V - 2) → V) (v : V) [Fintype ((pruferTree s).neighborSet v)] :
    (pruferTree s).degree v = 1 + (List.ofFn s).count v := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact natCard_neighborSet_pruferTree hV s v

private noncomputable def pruferNeighbors {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) :
    Finset V := by
  classical
  exact S.filter (G.Adj v)

private noncomputable def pruferLeaves {V : Type*} (G : SimpleGraph V) (S : Finset V) : Finset V :=
  S.filter (fun v ↦ (pruferNeighbors G S v).card = 1)

private lemma mem_pruferNeighbors_iff {V : Type*} (G : SimpleGraph V) (S : Finset V) (v w : V) :
    w ∈ pruferNeighbors G S v ↔ w ∈ S ∧ G.Adj v w := by
  simp [pruferNeighbors]

private lemma mem_pruferLeaves_iff {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) :
    v ∈ pruferLeaves G S ↔ v ∈ S ∧ (pruferNeighbors G S v).card = 1 := by
  simp [pruferLeaves]

private lemma pruferNeighbors_eq_filter {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V)
    [DecidablePred (G.Adj v)] :
    pruferNeighbors G S v = S.filter (G.Adj v) := by
  ext w; simp [mem_pruferNeighbors_iff]

private noncomputable def pruferEncodeAux {V : Type*} [LinearOrder V] (G : SimpleGraph V) :
    ℕ → Finset V → List V
  | 0, _ => []
  | k + 1, S =>
      if h : (pruferLeaves G S).Nonempty then
        if hn : (pruferNeighbors G S ((pruferLeaves G S).min' h)).Nonempty then
          (pruferNeighbors G S ((pruferLeaves G S).min' h)).min' hn ::
            pruferEncodeAux G k (S.erase ((pruferLeaves G S).min' h))
        else []
      else []

private lemma pruferEncodeAux_step {V : Type*} [LinearOrder V] (G : SimpleGraph V) (k : ℕ)
    (S : Finset V) (h : (pruferLeaves G S).Nonempty)
    (hn : (pruferNeighbors G S ((pruferLeaves G S).min' h)).Nonempty) :
    pruferEncodeAux G (k + 1) S =
      (pruferNeighbors G S ((pruferLeaves G S).min' h)).min' hn ::
        pruferEncodeAux G k (S.erase ((pruferLeaves G S).min' h)) := by
  rw [pruferEncodeAux]
  split_ifs
  rfl

/-- Constructive Prüfer encoding of a graph `G : SimpleGraph V` on an active vertex finset
`S : Finset V`, iteratively deleting the minimum vertex of degree `1` in `G.induce S` and recording
its unique neighbor in `S` for `S.card - 2` steps. -/
noncomputable def pruferEncodeList {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    (S : Finset V) : List V :=
  pruferEncodeAux G (S.card - 2) S

/-- Definitional unfolding of `pruferEncodeList` on vertex finsets of cardinality at most `2`. -/
theorem pruferEncodeList_of_card_le_two {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    {S : Finset V} (hS : S.card ≤ 2) : pruferEncodeList G S = [] := by
  rw [pruferEncodeList, Nat.sub_eq_zero_of_le hS, pruferEncodeAux]

private lemma pruferEncodeAux_congr {V : Type*} [LinearOrder V] {G₁ G₂ : SimpleGraph V} :
    ∀ (k : ℕ) (S : Finset V), (∀ u ∈ S, ∀ v ∈ S, G₁.Adj u v ↔ G₂.Adj u v) →
      pruferEncodeAux G₁ k S = pruferEncodeAux G₂ k S
  | 0, _, _ => rfl
  | k + 1, S, hadj => by
      have hnbr : ∀ v ∈ S, pruferNeighbors G₁ S v = pruferNeighbors G₂ S v := fun v hv ↦ by
        ext u; simp only [mem_pruferNeighbors_iff]; exact and_congr_right fun hu ↦ hadj v hv u hu
      have hleaves : pruferLeaves G₁ S = pruferLeaves G₂ S := by
        ext v; simp only [mem_pruferLeaves_iff]; exact and_congr_right fun hv ↦ by rw [hnbr v hv]
      by_cases h : (pruferLeaves G₂ S).Nonempty
      · have h₁ : (pruferLeaves G₁ S).Nonempty := hleaves ▸ h
        have hmin : (pruferLeaves G₁ S).min' h₁ = (pruferLeaves G₂ S).min' h := by congr 1
        set ℓ := (pruferLeaves G₂ S).min' h
        have hℓS : ℓ ∈ S := (mem_pruferLeaves_iff G₂ S ℓ).mp (Finset.min'_mem _ h) |>.1
        have hnbrℓ : pruferNeighbors G₁ S ((pruferLeaves G₁ S).min' h₁) = pruferNeighbors G₂ S ℓ :=
          by rw [hmin]; exact hnbr ℓ hℓS
        by_cases hn : (pruferNeighbors G₂ S ℓ).Nonempty
        · have hn₁ : (pruferNeighbors G₁ S ((pruferLeaves G₁ S).min' h₁)).Nonempty := hnbrℓ ▸ hn
          rw [pruferEncodeAux_step G₁ k S h₁ hn₁, pruferEncodeAux_step G₂ k S h hn]
          have hmin_nbr : (pruferNeighbors G₁ S ((pruferLeaves G₁ S).min' h₁)).min' hn₁ =
              (pruferNeighbors G₂ S ℓ).min' hn := by congr 1
          rw [hmin_nbr, hmin, pruferEncodeAux_congr k (S.erase ℓ) fun u hu v hv ↦
            hadj u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)]
        · have hn₁ : ¬ (pruferNeighbors G₁ S ((pruferLeaves G₁ S).min' h₁)).Nonempty := hnbrℓ ▸ hn
          have hL : pruferEncodeAux G₁ (k + 1) S = [] := by
            rw [pruferEncodeAux]; split_ifs; rfl
          have hR : pruferEncodeAux G₂ (k + 1) S = [] := by
            rw [pruferEncodeAux]; split_ifs; rfl
          rw [hL, hR]
      · have h₁ : ¬ (pruferLeaves G₁ S).Nonempty := hleaves ▸ h
        have hL : pruferEncodeAux G₁ (k + 1) S = [] := by
          rw [pruferEncodeAux]; split_ifs; rfl
        have hR : pruferEncodeAux G₂ (k + 1) S = [] := by
          rw [pruferEncodeAux]; split_ifs; rfl
        rw [hL, hR]

private lemma pruferEncodeAux_fromEdgeSet_pruferEdges {V : Type*} [LinearOrder V] :
    ∀ (s : List V) (S : Finset V), (∀ x ∈ s, x ∈ S) → S.card = s.length + 2 →
      pruferEncodeAux (SimpleGraph.fromEdgeSet (pruferEdges S s : Set (Sym2 V))) s.length S = s
  | [], S, _, _ => rfl
  | p :: s, S, hsub, hcard => by
      have hne : (S \ (p :: s).toFinset).Nonempty := sdiff_toFinset_nonempty (by simp [hcard])
      obtain ⟨_, _, hpS, hℓ_ne_p, _, hsub', hcard'⟩ := pruferConsStep_spec hsub hcard hne
      set ℓ := (S \ (p :: s).toFinset).min' hne
      let G := SimpleGraph.fromEdgeSet (pruferEdges S (p :: s) : Set (Sym2 V))
      let G' := SimpleGraph.fromEdgeSet (pruferEdges (S.erase ℓ) s : Set (Sym2 V))
      have hleaves : pruferLeaves G S = S \ (p :: s).toFinset := by
        ext v
        rw [mem_pruferLeaves_iff, Finset.mem_sdiff, List.mem_toFinset]
        refine and_congr_right fun hv ↦ ?_
        rw [pruferNeighbors_eq_filter,
          filter_adj_fromEdgeSet_pruferEdges_card (p :: s) S hsub hcard v hv, Nat.add_eq_left,
          List.count_eq_zero]
      have hnbrs : pruferNeighbors G S ℓ = {p} := by
        ext w
        rw [mem_pruferNeighbors_iff, Finset.mem_singleton]
        change w ∈ S ∧ (s(ℓ, w) ∈ (pruferEdges S (p :: s) : Set (Sym2 V)) ∧ ℓ ≠ w) ↔ w = p
        rw [pruferEdges_cons_of_nonempty S p s hne, Finset.coe_insert, Set.mem_insert_iff,
          Finset.mem_coe, Sym2.eq_iff]
        constructor
        · rintro ⟨_, (⟨_, hwp⟩ | ⟨_, hwℓ⟩) | hw', hne'⟩
          · exact hwp
          · exact (hne' hwℓ.symm).elim
          · exact ((Finset.notMem_erase ℓ S)
              ((pruferEdges_mem_subset_and_not_isDiag s (S.erase ℓ) hsub' hcard' _ hw').1 ℓ
                (Sym2.mem_mk_left ℓ w))).elim
        · rintro rfl
          exact ⟨hpS, Or.inl (Or.inl ⟨rfl, rfl⟩), hℓ_ne_p⟩
      have hadj_er : ∀ u ∈ S.erase ℓ, ∀ v ∈ S.erase ℓ, G.Adj u v ↔ G'.Adj u v := by
        intro u hu v hv
        rw [Finset.mem_erase] at hu hv
        change (s(u, v) ∈ (pruferEdges S (p :: s) : Set (Sym2 V)) ∧ u ≠ v) ↔
          (s(u, v) ∈ (pruferEdges (S.erase ℓ) s : Set (Sym2 V)) ∧ u ≠ v)
        rw [pruferEdges_cons_of_nonempty S p s hne, Finset.coe_insert, Set.mem_insert_iff]
        refine and_congr_left fun _ ↦ ⟨?_, Or.inr⟩
        rintro (heq | hmem)
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact (hu.1 rfl).elim
          · exact (hv.1 rfl).elim
        · exact hmem
      have hleaves_ne : (pruferLeaves G S).Nonempty := hleaves ▸ hne
      have hmin_eq : (pruferLeaves G S).min' hleaves_ne = ℓ := by congr 1
      have hnbrs_ne : (pruferNeighbors G S ((pruferLeaves G S).min' hleaves_ne)).Nonempty := by
        rw [hmin_eq, hnbrs]; exact Finset.singleton_nonempty p
      simp only [List.length_cons]
      rw [pruferEncodeAux_step G s.length S hleaves_ne hnbrs_ne]
      have hmin_p :
          (pruferNeighbors G S ((pruferLeaves G S).min' hleaves_ne)).min' hnbrs_ne = p := by
        have hmem_p : (pruferNeighbors G S ((pruferLeaves G S).min' hleaves_ne)).min' hnbrs_ne ∈
            ({p} : Finset V) := by
          rw [← hnbrs, ← hmin_eq]; exact Finset.min'_mem _ hnbrs_ne
        exact Finset.mem_singleton.mp hmem_p
      rw [hmin_p, hmin_eq, pruferEncodeAux_congr s.length (S.erase ℓ) hadj_er,
        pruferEncodeAux_fromEdgeSet_pruferEdges s (S.erase ℓ) hsub' hcard']

/-- Encoding the graph decoded from a valid Prüfer list `s` on `S` recovers `s`. -/
theorem pruferEncodeList_pruferEdges {V : Type*} [LinearOrder V] (S : Finset V) (s : List V)
    (hsub : ∀ x ∈ s, x ∈ S) (hcard : S.card = s.length + 2) :
    pruferEncodeList (SimpleGraph.fromEdgeSet (pruferEdges S s : Set (Sym2 V))) S = s := by
  rw [pruferEncodeList, show S.card - 2 = s.length by omega]
  exact pruferEncodeAux_fromEdgeSet_pruferEdges s S hsub hcard

private lemma degree_induce_eq_card_pruferNeighbors {V : Type*} (G : SimpleGraph V)
    (S : Finset V) (v : S) [Fintype ((G.induce (S : Set V)).neighborSet v)] :
    (G.induce (S : Set V)).degree v = (pruferNeighbors G S v.1).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hmap : ((G.induce (S : Set V)).neighborFinset v).map (Function.Embedding.subtype _) =
      pruferNeighbors G S v.1 := by
    ext u
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
      Function.Embedding.coe_subtype, mem_pruferNeighbors_iff]
    exact ⟨fun ⟨w, hw, heq⟩ ↦ heq ▸ ⟨w.2, hw⟩, fun ⟨huS, hadj⟩ ↦ ⟨⟨u, huS⟩, hadj, rfl⟩⟩
  rw [← hmap, Finset.card_map]

private def induceEraseIso {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    {ℓ : V} (hℓ : ℓ ∈ S) :
    G.induce (S.erase ℓ : Set V) ≃g
      (G.induce (S : Set V)).induce ({(⟨ℓ, hℓ⟩ : (S : Set V))}ᶜ : Set (S : Set V)) where
  toFun x := ⟨⟨x.1, Finset.mem_of_mem_erase x.2⟩,
    fun h ↦ (Finset.ne_of_mem_erase x.2) (congrArg Subtype.val h)⟩
  invFun y := ⟨y.1.1, Finset.mem_erase.mpr ⟨fun h ↦ y.2 (Subtype.ext h), y.1.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma pruferEncodeAux_spec_of_isTree {V : Type*} [LinearOrder V] (G : SimpleGraph V) :
    ∀ (k : ℕ) (S : Finset V), S.card = k + 2 → (G.induce (S : Set V)).IsTree →
      (pruferEncodeAux G k S).length = k ∧
        (∀ x ∈ pruferEncodeAux G k S, x ∈ S) ∧
        (∀ u ∈ S, ∀ v ∈ S, s(u, v) ∈ pruferEdges S (pruferEncodeAux G k S) ↔ G.Adj u v)
  | 0, S, hcard, hT => by
      obtain ⟨hS, hlt, hSeq⟩ := card_eq_two_min'_max' hcard
      let a := S.min' hS
      let b := S.max' hS
      have haS : a ∈ S := Finset.min'_mem S hS
      have hbS : b ∈ S := Finset.max'_mem S hS
      have hadj_ab : G.Adj a b := by
        obtain ⟨p, hp⟩ := hT.connected.exists_isPath ⟨a, haS⟩ ⟨b, hbS⟩
        have hnot_nil : ¬ p.Nil := fun hnil ↦
          hlt.ne (congrArg Subtype.val (hp.nil_iff_eq.mp hnil))
        have hstep := p.adj_snd hnot_nil
        let z : V := (p.snd).1
        have hzS : z ∈ S := (p.snd).2
        have hadj_az : G.Adj a z := hstep
        rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at hzS
        rcases hzS with hza | hzb
        · exact (hadj_az.ne hza.symm).elim
        · change G.Adj a (S.max' hS); rwa [← hzb]
      refine ⟨rfl, by simp [pruferEncodeAux], fun u hu v hv ↦ ?_⟩
      rw [pruferEncodeAux, pruferEdges_nil_of_nonempty S hS, Finset.mem_singleton, Sym2.eq_iff]
      change ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ↔ G.Adj u v
      rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact ⟨fun h ↦ (h.elim (hlt.ne ∘ And.right) (hlt.ne ∘ And.left)).elim,
          fun h ↦ (SimpleGraph.irrefl G h).elim⟩
      · exact ⟨fun _ ↦ hadj_ab, fun _ ↦ Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨fun _ ↦ hadj_ab.symm, fun _ ↦ Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨fun h ↦ (h.elim (hlt.ne' ∘ And.left) (hlt.ne' ∘ And.right)).elim,
          fun h ↦ (SimpleGraph.irrefl G h).elim⟩
  | k + 1, S, hcard, hT => by
      classical
      have hnt : Nontrivial (S : Set V) := by
        rw [← Fintype.one_lt_card_iff_nontrivial]
        change 1 < Fintype.card S
        rw [Fintype.card_coe]; omega
      obtain ⟨⟨v₀, hv₀⟩, hdeg₀⟩ := hT.exists_vert_degree_one_of_nontrivial
      rw [degree_induce_eq_card_pruferNeighbors G S ⟨v₀, hv₀⟩] at hdeg₀
      have hleaves_ne : (pruferLeaves G S).Nonempty :=
        ⟨v₀, (mem_pruferLeaves_iff G S v₀).mpr ⟨hv₀, hdeg₀⟩⟩
      let ℓ := (pruferLeaves G S).min' hleaves_ne
      obtain ⟨hℓS, hℓ_card1⟩ :=
        (mem_pruferLeaves_iff G S ℓ).mp (Finset.min'_mem (pruferLeaves G S) hleaves_ne)
      obtain ⟨p, hp_singleton⟩ := Finset.card_eq_one.mp hℓ_card1
      have hnbrs_ne : (pruferNeighbors G S ℓ).Nonempty :=
        hp_singleton ▸ Finset.singleton_nonempty p
      have hmin_p : (pruferNeighbors G S ℓ).min' hnbrs_ne = p :=
        Finset.mem_singleton.mp (hp_singleton ▸ Finset.min'_mem _ hnbrs_ne)
      obtain ⟨hpS, hadj_ℓp⟩ := (mem_pruferNeighbors_iff G S ℓ p).mp
        (hp_singleton ▸ Finset.mem_singleton_self p)
      have hℓ_ne_p : ℓ ≠ p := hadj_ℓp.ne
      have hℓ_unique : ∀ w ∈ S, G.Adj ℓ w ↔ w = p := fun w hwS ↦
        ⟨fun hadj ↦ Finset.mem_singleton.mp
          (hp_singleton ▸ (mem_pruferNeighbors_iff G S ℓ w).mpr ⟨hwS, hadj⟩),
         fun h ↦ h ▸ hadj_ℓp⟩
      have hdeg_ℓ : (G.induce (S : Set V)).degree ⟨ℓ, hℓS⟩ = 1 := by
        rw [degree_induce_eq_card_pruferNeighbors G S ⟨ℓ, hℓS⟩]; exact hℓ_card1
      have hT' : (G.induce (S.erase ℓ : Set V)).IsTree :=
        (induceEraseIso G S hℓS).isTree_iff.mpr
          ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg_ℓ, hT.isAcyclic.induce _⟩
      have hcard' : (S.erase ℓ).card = k + 2 := by rw [Finset.card_erase_of_mem hℓS]; omega
      obtain ⟨hlen', hsub', hedges'⟩ := pruferEncodeAux_spec_of_isTree G k (S.erase ℓ) hcard' hT'
      let s' := pruferEncodeAux G k (S.erase ℓ)
      have hlen_s' : s'.length = k := hlen'
      have hcard_s' : (S.erase ℓ).card = s'.length + 2 := by omega
      have hstep_eq : pruferEncodeAux G (k + 1) S = p :: s' := by
        rw [pruferEncodeAux_step G k S hleaves_ne hnbrs_ne]
        exact congrArg (· :: s') hmin_p
      rw [hstep_eq]
      refine ⟨by rw [List.length_cons, hlen_s'], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hpS
        · exact Finset.mem_of_mem_erase (hsub' x hx')
      · have hsdiff_ne : (S \ (p :: s').toFinset).Nonempty :=
          sdiff_toFinset_nonempty (by simp [hcard, hlen_s'])
        have hℓ_in_sdiff : ℓ ∈ S \ (p :: s').toFinset := by
          rw [Finset.mem_sdiff, List.mem_toFinset]
          refine ⟨hℓS, fun hm ↦ ?_⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hℓ_ne_p rfl
          · exact (Finset.notMem_erase ℓ S) (hsub' ℓ hm')
        have hmin_sdiff : (S \ (p :: s').toFinset).min' hsdiff_ne = ℓ := by
          apply le_antisymm (Finset.min'_le _ _ hℓ_in_sdiff)
          refine Finset.le_min' _ hsdiff_ne _ fun w hw ↦ ?_
          by_cases hwℓ : w = ℓ
          · exact hwℓ.symm.le
          · rw [Finset.mem_sdiff, List.mem_toFinset] at hw
            have hw_er : w ∈ S.erase ℓ := Finset.mem_erase.mpr ⟨hwℓ, hw.1⟩
            have hwp : w ≠ p := fun h ↦ hw.2 (h ▸ List.mem_cons_self)
            have hw_not_s' : w ∉ s' := fun h ↦ hw.2 (List.mem_cons_of_mem p h)
            let G' := SimpleGraph.fromEdgeSet (pruferEdges (S.erase ℓ) s' : Set (Sym2 V))
            have hf_eq : pruferNeighbors G S w = (S.erase ℓ).filter (G'.Adj w) := by
              ext z
              rw [mem_pruferNeighbors_iff, Finset.mem_filter, Finset.mem_erase,
                SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
              constructor
              · rintro ⟨hzS, hadj⟩
                have hzℓ : z ≠ ℓ := fun h ↦ hwp ((hℓ_unique w hw.1).mp (h ▸ hadj).symm)
                exact ⟨⟨hzℓ, hzS⟩, (hedges' w hw_er z (Finset.mem_erase.mpr ⟨hzℓ, hzS⟩)).mpr hadj,
                  hadj.ne⟩
              · rintro ⟨⟨hzℓ, hzS⟩, hmem, _⟩
                exact ⟨hzS, (hedges' w hw_er z (Finset.mem_erase.mpr ⟨hzℓ, hzS⟩)).mp hmem⟩
            have hw_deg1 : (pruferNeighbors G S w).card = 1 := by
              rw [hf_eq, filter_adj_fromEdgeSet_pruferEdges_card s' (S.erase ℓ) hsub' hcard_s' w
                hw_er, List.count_eq_zero.mpr hw_not_s']
            exact Finset.min'_le (pruferLeaves G S) w
              ((mem_pruferLeaves_iff G S w).mpr ⟨hw.1, hw_deg1⟩)
        intro u hu v hv
        rw [pruferEdges_cons_of_nonempty S p s' hsdiff_ne, hmin_sdiff, Finset.mem_insert,
          Sym2.eq_iff]
        by_cases huℓ : u = ℓ
        · subst huℓ
          by_cases hvℓ : v = ℓ
          · subst hvℓ
            refine ⟨?_, fun h ↦ (SimpleGraph.irrefl G h).elim⟩
            rintro ((⟨_, heq⟩ | ⟨heq, _⟩) | hm)
            · exact (hℓ_ne_p heq).elim
            · exact (hℓ_ne_p heq).elim
            · exact ((Finset.notMem_erase ℓ S)
                ((pruferEdges_mem_subset_and_not_isDiag s' (S.erase ℓ) hsub' hcard_s' _ hm).1 ℓ
                  (Sym2.mem_mk_left ℓ ℓ))).elim
          · rw [hℓ_unique v hv]
            constructor
            · rintro ((⟨_, hvp⟩ | ⟨_, hvℓ'⟩) | hm)
              · exact hvp
              · exact (hvℓ hvℓ').elim
              · exact ((Finset.notMem_erase ℓ S)
                  ((pruferEdges_mem_subset_and_not_isDiag s' (S.erase ℓ) hsub' hcard_s' _ hm).1 ℓ
                    (Sym2.mem_mk_left ℓ v))).elim
            · rintro rfl
              exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · by_cases hvℓ : v = ℓ
          · subst hvℓ
            rw [SimpleGraph.adj_comm, hℓ_unique u hu]
            constructor
            · rintro ((⟨huℓ', _⟩ | ⟨hup, _⟩) | hm)
              · exact (huℓ huℓ').elim
              · exact hup
              · exact ((Finset.notMem_erase ℓ S)
                  ((pruferEdges_mem_subset_and_not_isDiag s' (S.erase ℓ) hsub' hcard_s' _ hm).1 ℓ
                    (Sym2.mem_mk_right u ℓ))).elim
            · rintro rfl
              exact Or.inl (Or.inr ⟨rfl, rfl⟩)
          · have hu_er : u ∈ S.erase ℓ := Finset.mem_erase.mpr ⟨huℓ, hu⟩
            have hv_er : v ∈ S.erase ℓ := Finset.mem_erase.mpr ⟨hvℓ, hv⟩
            rw [← hedges' u hu_er v hv_er]
            exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim (fun h2 ↦ (huℓ h2.1).elim)
              (fun h2 ↦ (hvℓ h2.2).elim)) id, Or.inr⟩

/-- For any induced tree `G.induce S` on `S : Finset V` with `2 ≤ S.card`, decoding
`pruferEncodeList G S` on `S` recovers the exact induced adjacency relation of `G` on `S`. -/
theorem pruferEdges_pruferEncodeList {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    (S : Finset V) (hS : 2 ≤ S.card) (hT : (G.induce (S : Set V)).IsTree) :
    ∀ u ∈ S, ∀ v ∈ S, s(u, v) ∈ pruferEdges S (pruferEncodeList G S) ↔ G.Adj u v :=
  (pruferEncodeAux_spec_of_isTree G (S.card - 2) S (by omega) hT).2.2

private lemma isTree_induce_univ {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) :
    (G.induce ((Finset.univ : Finset V) : Set V)).IsTree := by
  let iso : G ≃g G.induce ((Finset.univ : Finset V) : Set V) :=
    { toFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact iso.isTree_iff.mp hG

/-- Constructively encode a spanning tree `T ∈ spanningTreeFinset (⊤ : SimpleGraph V)` on a finite
linearly ordered vertex type `V` (`2 ≤ Fintype.card V`) into its Prüfer sequence
`Fin (Fintype.card V - 2) → V`. -/
noncomputable def pruferEncode {V : Type*} [Fintype V] [LinearOrder V]
    (hV : 2 ≤ Fintype.card V) (T : spanningTreeFinset (⊤ : SimpleGraph V)) :
    Fin (Fintype.card V - 2) → V :=
  have hlen : (pruferEncodeList T.1 Finset.univ).length = Fintype.card V - 2 :=
    (pruferEncodeAux_spec_of_isTree T.1 (Fintype.card V - 2) Finset.univ
      (by rw [Finset.card_univ]; omega)
      (isTree_induce_univ (mem_spanningTreeFinset_top_iff.mp T.2))).1
  fun i ↦ (pruferEncodeList T.1 Finset.univ)[i.1]'(by omega)

/-- Converting `pruferEncode hV T` to a list yields `pruferEncodeList T.1 Finset.univ`. -/
theorem ofFn_pruferEncode {V : Type*} [Fintype V] [LinearOrder V] (hV : 2 ≤ Fintype.card V)
    (T : spanningTreeFinset (⊤ : SimpleGraph V)) :
    List.ofFn (pruferEncode hV T) = pruferEncodeList T.1 Finset.univ := by
  have hlen : (pruferEncodeList T.1 Finset.univ).length = Fintype.card V - 2 :=
    (pruferEncodeAux_spec_of_isTree T.1 (Fintype.card V - 2) Finset.univ
      (by rw [Finset.card_univ]; omega)
      (isTree_induce_univ (mem_spanningTreeFinset_top_iff.mp T.2))).1
  apply List.ext_getElem (by rw [List.length_ofFn, hlen])
  intro i hi₁ hi₂
  simp [pruferEncode]

/-- Decoding `pruferEncode hV T` via `pruferTree` recovers the spanning tree `T.1`. -/
theorem pruferTree_pruferEncode {V : Type*} [Fintype V] [LinearOrder V] (hV : 2 ≤ Fintype.card V)
    (T : spanningTreeFinset (⊤ : SimpleGraph V)) :
    pruferTree (pruferEncode hV T) = T.1 := by
  have hT_ind := isTree_induce_univ (mem_spanningTreeFinset_top_iff.mp T.2)
  ext u v
  rw [pruferTree_def, ofFn_pruferEncode, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
    pruferEdges_pruferEncodeList T.1 Finset.univ (by rw [Finset.card_univ]; exact hV) hT_ind
      u (Finset.mem_univ u) v (Finset.mem_univ v)]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.ne⟩⟩

/-- Encoding `pruferTree s` via `pruferEncode` recovers the original Prüfer sequence `s`. -/
theorem pruferEncode_pruferTree {V : Type*} [Fintype V] [LinearOrder V] (hV : 2 ≤ Fintype.card V)
    (s : Fin (Fintype.card V - 2) → V) :
    pruferEncode hV ⟨pruferTree s, mem_spanningTreeFinset_top_iff.mpr (isTree_pruferTree hV s)⟩ =
      s := by
  apply List.ofFn_injective
  rw [ofFn_pruferEncode]
  change pruferEncodeList (pruferTree s) Finset.univ = List.ofFn s
  rw [pruferTree_def]
  exact pruferEncodeList_pruferEdges Finset.univ (List.ofFn s) (fun _ _ ↦ Finset.mem_univ _)
    (by rw [Finset.card_univ, List.length_ofFn]; omega)

/-- On a finite linearly ordered vertex type with `2 ≤ Fintype.card V`, `pruferTree` is injective.
-/
theorem pruferTree_injective {V : Type*} [Fintype V] [LinearOrder V] (hV : 2 ≤ Fintype.card V) :
    Function.Injective (pruferTree : (Fin (Fintype.card V - 2) → V) → SimpleGraph V) := by
  intro s₁ s₂ h
  have hsub : (⟨pruferTree s₁, mem_spanningTreeFinset_top_iff.mpr (isTree_pruferTree hV s₁)⟩ :
      spanningTreeFinset (⊤ : SimpleGraph V)) =
    ⟨pruferTree s₂, mem_spanningTreeFinset_top_iff.mpr (isTree_pruferTree hV s₂)⟩ :=
    Subtype.ext h
  simpa [pruferEncode_pruferTree hV] using congrArg (pruferEncode hV) hsub

/-- Constructive Prüfer bijection between sequences `Fin (Fintype.card V - 2) → V` and labeled
spanning trees of the complete graph on `V` when `2 ≤ Fintype.card V`. -/
noncomputable def pruferEquiv (V : Type*) [Fintype V] [LinearOrder V]
    (hV : 2 ≤ Fintype.card V) :
    (Fin (Fintype.card V - 2) → V) ≃ spanningTreeFinset (⊤ : SimpleGraph V) where
  toFun s := ⟨pruferTree s, mem_spanningTreeFinset_top_iff.mpr (isTree_pruferTree hV s)⟩
  invFun := pruferEncode hV
  left_inv := pruferEncode_pruferTree hV
  right_inv T := Subtype.ext (pruferTree_pruferEncode hV T)

@[simp, grind =]
theorem pruferEquiv_apply {V : Type*} [Fintype V] [LinearOrder V] (hV : 2 ≤ Fintype.card V)
    (s : Fin (Fintype.card V - 2) → V) :
    (pruferEquiv V hV s).1 = pruferTree s := by
  rfl

@[simp, grind =]
theorem pruferEquiv_symm_apply {V : Type*} [Fintype V] [LinearOrder V] (hV : 2 ≤ Fintype.card V)
    (T : spanningTreeFinset (⊤ : SimpleGraph V)) :
    (pruferEquiv V hV).symm T = pruferEncode hV T := by
  rfl

/-- Cayley's labeled tree formula: for any finite vertex type `V` with `2 ≤ Fintype.card V`, the
complete graph `⊤ : SimpleGraph V` has `(Fintype.card V) ^ (Fintype.card V - 2)` spanning trees. -/
theorem card_spanningTreeFinset_top {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V) :
    (spanningTreeFinset (⊤ : SimpleGraph V)).card =
      (Fintype.card V) ^ (Fintype.card V - 2) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let _ : LinearOrder V := LinearOrder.lift' e e.injective
  rw [← Fintype.card_coe, ← Fintype.card_congr (pruferEquiv V hV), Fintype.card_fun,
    Fintype.card_fin]

/-- On a finite vertex type of cardinality `1`, `⊤ : SimpleGraph V` has a unique spanning tree. -/
theorem card_spanningTreeFinset_top_of_card_eq_one {V : Type*} [Fintype V]
    (hV : Fintype.card V = 1) :
    (spanningTreeFinset (⊤ : SimpleGraph V)).card = 1 := by
  have _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV.le
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [Finset.card_eq_one]
  refine ⟨⊥, Finset.ext fun G ↦ ?_⟩
  simp only [mem_spanningTreeFinset_top_iff, Finset.mem_singleton]
  exact ⟨fun _ ↦ Subsingleton.elim G ⊥, fun h ↦ h ▸ SimpleGraph.IsTree.of_subsingleton⟩

/-- On any finite nonempty vertex type `V`, `⊤ : SimpleGraph V` has
`(Fintype.card V) ^ (Fintype.card V - 2)` spanning trees. -/
theorem card_spanningTreeFinset_top_of_nonempty {V : Type*} [Fintype V] [Nonempty V] :
    (spanningTreeFinset (⊤ : SimpleGraph V)).card =
      (Fintype.card V) ^ (Fintype.card V - 2) := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  rcases eq_or_lt_of_le hpos with h1 | h2
  · rw [card_spanningTreeFinset_top_of_card_eq_one h1.symm, ← h1]; simp
  · exact card_spanningTreeFinset_top h2

/-- On an empty vertex type `V`, `spanningTreeFinset (⊤ : SimpleGraph V)` is empty. -/
@[simp]
theorem card_spanningTreeFinset_top_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] :
    (spanningTreeFinset (⊤ : SimpleGraph V)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro T hT
  exact isEmpty_iff.mp ‹IsEmpty V› (mem_spanningTreeFinset_top_iff.mp hT).connected.nonempty.some

end PruferBijection

/-! ### 3. Edge Choice Functions and the Modified Prüfer Counting Formula -/

section EdgeChoices

/-- A choice function on an undirected edge `e : Sym2 C` with respect to a type family
`α : C → Type*`, selecting one representative in `α c` for each endpoint `c ∈ e`. -/
@[expose] def EdgeChoice {C : Type*} (α : C → Type*) (e : Sym2 C) : Type _ :=
  ∀ c : {x : C // x ∈ e}, α c.1

/-- Definitional unfolding of `EdgeChoice`. -/
theorem edgeChoice_def {C : Type*} (α : C → Type*) (e : Sym2 C) :
    EdgeChoice α e = ∀ c : {x : C // x ∈ e}, α c.1 :=
  rfl

/-- Finite-type instance for `EdgeChoice α e` when `C` and each fiber `α c` are finite. -/
noncomputable instance instFintypeEdgeChoice {C : Type*} [Fintype C] (α : C → Type*)
    [∀ c, Fintype (α c)] (e : Sym2 C) : Fintype (EdgeChoice α e) := by
  classical
  change Fintype (∀ c : {x : C // x ∈ e}, α c.1)
  infer_instance

/-- Equivalence between choice functions on a non-diagonal edge `s(c₁, c₂)` (`c₁ ≠ c₂`) and pairs
in `α c₁ × α c₂`. -/
noncomputable def edgeChoiceEquivProd {C : Type*} (α : C → Type*) {c₁ c₂ : C} (hne : c₁ ≠ c₂) :
    EdgeChoice α s(c₁, c₂) ≃ α c₁ × α c₂ := by
  classical
  refine
    { toFun := fun f ↦ (f ⟨c₁, Sym2.mem_mk_left c₁ c₂⟩, f ⟨c₂, Sym2.mem_mk_right c₁ c₂⟩)
      invFun := fun p ⟨x, hx⟩ ↦
        if h₁ : x = c₁ then Eq.rec (motive := fun z _ ↦ α z) p.1 h₁.symm
        else
          have h₂ : x = c₂ := (Sym2.mem_iff.mp hx).resolve_left h₁
          Eq.rec (motive := fun z _ ↦ α z) p.2 h₂.symm
      left_inv := fun f ↦ ?_
      right_inv := fun ⟨a₁, a₂⟩ ↦ ?_ }
  · funext ⟨x, hx⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · simp
    · simp [hne.symm]
  · simp [hne.symm]

/-- The number of choice functions on an edge `s(c₁, c₂)` with `c₁ ≠ c₂` equals
`Fintype.card (α c₁) * Fintype.card (α c₂)`. -/
theorem card_edgeChoice {C : Type*} [Fintype C] (α : C → Type*) [∀ c, Fintype (α c)] {c₁ c₂ : C}
    (hne : c₁ ≠ c₂) :
    Fintype.card (EdgeChoice α s(c₁, c₂)) = Fintype.card (α c₁) * Fintype.card (α c₂) := by
  rw [Fintype.card_congr (edgeChoiceEquivProd α hne), Fintype.card_prod]

/-- A family of edge choice functions on all edges of a simple graph `T : SimpleGraph C` with
respect to `α : C → Type*`. -/
@[expose] def TreeEdgeChoices {C : Type*} (α : C → Type*) (T : SimpleGraph C) : Type _ :=
  ∀ e : T.edgeSet, EdgeChoice α e.1

/-- Definitional unfolding of `TreeEdgeChoices`. -/
theorem treeEdgeChoices_def {C : Type*} (α : C → Type*) (T : SimpleGraph C) :
    TreeEdgeChoices α T = ∀ e : T.edgeSet, EdgeChoice α e.1 :=
  rfl

/-- Canonical bijection regrouping edge choice functions on `T` by endpoint `c : C` and incident
neighbor `w ∈ T.neighborSet c`. -/
noncomputable def treeEdgeChoicesEquivPiNeighborSet {C : Type*} (α : C → Type*)
    (T : SimpleGraph C) :
    TreeEdgeChoices α T ≃ ∀ c : C, T.neighborSet c → α c where
  toFun F c w := F ⟨s(c, w.1), T.mem_edgeSet.mpr w.2⟩ ⟨c, Sym2.mem_mk_left c w.1⟩
  invFun g e x :=
    g x.1 ⟨Sym2.Mem.other x.2, by
      rw [SimpleGraph.mem_neighborSet, ← T.mem_edgeSet, Sym2.other_spec x.2]
      exact e.2⟩
  left_inv F := by
    funext ⟨e_val, e_prop⟩ ⟨x_val, x_prop⟩
    have haux : ∀ (e' : Sym2 C) (he' : e_val = e') (hmem' : e' ∈ T.edgeSet) (hx' : x_val ∈ e'),
        F ⟨e', hmem'⟩ ⟨x_val, hx'⟩ = F ⟨e_val, e_prop⟩ ⟨x_val, x_prop⟩ := by
      rintro _ rfl _ _
      rfl
    exact haux _ (Sym2.other_spec x_prop).symm _ _
  right_inv g := by
    funext c w
    have hw : Sym2.Mem.other (Sym2.mem_mk_left c w.1) = w.1 := by
      have hspec := Sym2.other_spec (Sym2.mem_mk_left c w.1)
      rcases Sym2.eq_iff.mp hspec with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact (w.2.ne h1).elim
    exact congrArg (g c) (Subtype.ext hw)

/-- Finite-type instance for `TreeEdgeChoices α T` when `C` and each fiber `α c` are finite. -/
noncomputable instance instFintypeTreeEdgeChoices {C : Type*} [Fintype C] (α : C → Type*)
    [∀ c, Fintype (α c)] (T : SimpleGraph C) : Fintype (TreeEdgeChoices α T) := by
  classical
  exact Fintype.ofEquiv (∀ c : C, T.neighborSet c → α c)
    (treeEdgeChoicesEquivPiNeighborSet α T).symm

/-- For any graph `T : SimpleGraph C`, `Nat.card (TreeEdgeChoices α T)` equals
`∏ c : C, (Fintype.card (α c)) ^ Nat.card (T.neighborSet c)`. -/
theorem natCard_treeEdgeChoices {C : Type*} [Fintype C] (α : C → Type*) [∀ c, Fintype (α c)]
    (T : SimpleGraph C) :
    Nat.card (TreeEdgeChoices α T) =
      ∏ c : C, (Fintype.card (α c)) ^ Nat.card (T.neighborSet c) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (treeEdgeChoicesEquivPiNeighborSet α T),
    Fintype.card_pi]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [Fintype.card_fun, Nat.card_eq_fintype_card]

/-- For any graph `T : SimpleGraph C` with decidable adjacency, the number of edge-choice families
on `T` equals `∏ c : C, (Fintype.card (α c)) ^ (T.degree c)`. -/
theorem card_treeEdgeChoices {C : Type*} [Fintype C] (α : C → Type*) [∀ c, Fintype (α c)]
    (T : SimpleGraph C) [DecidableRel T.Adj] :
    Fintype.card (TreeEdgeChoices α T) = ∏ c : C, (Fintype.card (α c)) ^ (T.degree c) := by
  rw [← Nat.card_eq_fintype_card, natCard_treeEdgeChoices]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

private lemma count_ofFn_eq_card_subtype {V : Type*} [DecidableEq V] :
    ∀ {n : ℕ} (s : Fin n → V) (v : V),
      (List.ofFn s).count v = Fintype.card {i : Fin n // s i = v}
  | 0, _, _ => by simp
  | n + 1, s, v => by
      rw [List.ofFn_succ, List.count_cons, count_ofFn_eq_card_subtype (fun i ↦ s i.succ) v]
      let eqv : {i : Fin (n + 1) // s i = v} ≃
          ({u : Unit // s 0 = v} ⊕ {i : Fin n // s i.succ = v}) :=
        { toFun := fun ⟨i, hi⟩ ↦
            Fin.cases (motive := fun k ↦ s k = v →
                {u : Unit // s 0 = v} ⊕ {j : Fin n // s j.succ = v})
              (fun h0 ↦ Sum.inl ⟨(), h0⟩) (fun j hj ↦ Sum.inr ⟨j, hj⟩) i hi
          invFun := fun
            | Sum.inl ⟨(), h0⟩ => ⟨0, h0⟩
            | Sum.inr ⟨j, hj⟩ => ⟨j.succ, hj⟩
          left_inv := fun ⟨i, hi⟩ ↦ by
            cases i using Fin.cases with
            | zero => rfl
            | succ j => rfl
          right_inv := fun
            | Sum.inl ⟨(), _⟩ => rfl
            | Sum.inr ⟨_, _⟩ => rfl }
      rw [Fintype.card_congr eqv, Fintype.card_sum, Nat.add_comm]
      congr 1
      by_cases h0 : s 0 = v <;> simp [h0]

/-- Modified Prüfer bijection between `(∀ c : C, α c) × (Fin (Fintype.card C - 2) → Σ c : C, α c)`
and pairs `(T, F)` consisting of a spanning tree `T` of `⊤ : SimpleGraph C` together with an
edge-choice family `F : TreeEdgeChoices α T.1` (`2 ≤ Fintype.card C`). -/
noncomputable def modifiedPruferEquiv {C : Type*} [Fintype C] (α : C → Type*)
    (hC : 2 ≤ Fintype.card C) :
    ((∀ c : C, α c) × (Fin (Fintype.card C - 2) → Σ c : C, α c)) ≃
      (Σ T : spanningTreeFinset (⊤ : SimpleGraph C), TreeEdgeChoices α T.1) := by
  let e : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let _ : LinearOrder C := LinearOrder.lift' e e.injective
  let k := Fintype.card C - 2
  have hcard_opt : ∀ (s : Fin k → C) (c : C),
      Fintype.card (Option {i : Fin k // s i = c}) =
        Fintype.card ((pruferTree s).neighborSet c) := fun s c ↦ by
    rw [Fintype.card_option, ← count_ofFn_eq_card_subtype s c, ← Nat.card_eq_fintype_card,
      natCard_neighborSet_pruferTree hC s c, Nat.add_comm]
  let fiberEquiv : ∀ s : Fin k → C,
      ((∀ c : C, α c) × (∀ i : Fin k, α (s i))) ≃ TreeEdgeChoices α (pruferTree s) := fun s ↦
    let step1 : ((∀ c : C, α c) × (∀ i : Fin k, α (s i))) ≃
        ((∀ c : C, α c) × (∀ c : C, {i : Fin k // s i = c} → α c)) :=
      Equiv.prodCongr (Equiv.refl _)
        { toFun := fun g c j ↦ j.2 ▸ g j.1
          invFun := fun h i ↦ h (s i) ⟨i, rfl⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun h ↦ by funext c ⟨i, hi⟩; subst hi; rfl }
    let step2 : ((∀ c : C, α c) × (∀ c : C, {i : Fin k // s i = c} → α c)) ≃
        (∀ c : C, Option {i : Fin k // s i = c} → α c) :=
      { toFun := fun ⟨f₀, f₁⟩ c o ↦ Option.casesOn o (f₀ c) (f₁ c)
        invFun := fun F ↦ (fun c ↦ F c none, fun c j ↦ F c (some j))
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun F ↦ by
          funext c o
          cases o <;> rfl }
    let step3 : (∀ c : C, Option {i : Fin k // s i = c} → α c) ≃
        (∀ c : C, (pruferTree s).neighborSet c → α c) :=
      Equiv.piCongrRight fun c ↦
        Equiv.arrowCongr (Fintype.equivOfCardEq (hcard_opt s c)) (Equiv.refl (α c))
    ((step1.trans step2).trans step3).trans
      (treeEdgeChoicesEquivPiNeighborSet α (pruferTree s)).symm
  let prodSigma : ((∀ c : C, α c) × (Fin k → Σ c : C, α c)) ≃
      (Σ s : Fin k → C, (∀ c : C, α c) × (∀ i : Fin k, α (s i))) :=
    { toFun := fun ⟨f₀, f₁⟩ ↦ ⟨fun i ↦ (f₁ i).1, (f₀, fun i ↦ (f₁ i).2)⟩
      invFun := fun ⟨s, f₀, g⟩ ↦ (f₀, fun i ↦ ⟨s i, g i⟩)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  exact prodSigma.trans (Equiv.sigmaCongr (pruferEquiv C hC) fiberEquiv)

/-- Modified Prüfer counting formula: for `2 ≤ Fintype.card C`, summing
`Nat.card (TreeEdgeChoices α T)` over all spanning trees `T` of `⊤ : SimpleGraph C` yields
`(∏ c : C, Fintype.card (α c)) * (∑ c : C, Fintype.card (α c)) ^ (Fintype.card C - 2)`. -/
theorem sum_spanningTreeFinset_card_treeEdgeChoices {C : Type*} [Fintype C] (α : C → Type*)
    [∀ c, Fintype (α c)] (hC : 2 ≤ Fintype.card C) :
    ∑ T ∈ spanningTreeFinset (⊤ : SimpleGraph C), Nat.card (TreeEdgeChoices α T) =
      (∏ c : C, Fintype.card (α c)) *
        (∑ c : C, Fintype.card (α c)) ^ (Fintype.card C - 2) := by
  classical
  have hsum :
      ∑ T ∈ spanningTreeFinset (⊤ : SimpleGraph C), Nat.card (TreeEdgeChoices α T) =
        ∑ T : spanningTreeFinset (⊤ : SimpleGraph C), Fintype.card (TreeEdgeChoices α T.1) := by
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun T _ ↦ Nat.card_eq_fintype_card
  rw [hsum, ← Fintype.card_sigma, Fintype.card_congr (modifiedPruferEquiv α hC).symm,
    Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, Fintype.card_fin, Fintype.card_sigma]

/-- On `2 ≤ Fintype.card C`, the number of edge-choice families on the star tree `starTree c₀`
equals `(∏ c : C, Fintype.card (α c)) * (Fintype.card (α c₀)) ^ (Fintype.card C - 2)`. -/
theorem natCard_treeEdgeChoices_starTree {C : Type*} [Fintype C] (α : C → Type*)
    [∀ c, Fintype (α c)] (hC : 2 ≤ Fintype.card C) (c₀ : C) :
    Nat.card (TreeEdgeChoices α (starTree c₀)) =
      (∏ c : C, Fintype.card (α c)) * (Fintype.card (α c₀)) ^ (Fintype.card C - 2) := by
  classical
  rw [Nat.card_eq_fintype_card, card_treeEdgeChoices α (starTree c₀)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀)]
  have hdeg₀ : (starTree c₀).degree c₀ = 1 + (Fintype.card C - 2) := by
    rw [degree_starTree_self c₀]; omega
  have herase : ∏ c ∈ Finset.univ.erase c₀, (Fintype.card (α c)) ^ ((starTree c₀).degree c) =
      ∏ c ∈ Finset.univ.erase c₀, Fintype.card (α c) := by
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    rw [degree_starTree_of_ne (Finset.ne_of_mem_erase hc), pow_one]
  rw [hdeg₀, pow_add, pow_one, herase, mul_right_comm,
    Finset.mul_prod_erase Finset.univ (fun c ↦ Fintype.card (α c)) (Finset.mem_univ c₀)]

/-- When `3 ≤ Fintype.card C`, all fibers `α c` are nonempty, and `|α c₁| ≠ |α c₂|`, the star
spanning trees centered at `c₁` and `c₂` admit different numbers of edge-choice families. -/
theorem card_treeEdgeChoices_starTree_ne {C : Type*} [Fintype C] (α : C → Type*)
    [∀ c, Fintype (α c)] [∀ c, Nonempty (α c)] (hC : 3 ≤ Fintype.card C) {c₁ c₂ : C}
    (hne : Fintype.card (α c₁) ≠ Fintype.card (α c₂)) :
    Nat.card (TreeEdgeChoices α (starTree c₁)) ≠ Nat.card (TreeEdgeChoices α (starTree c₂)) := by
  rw [natCard_treeEdgeChoices_starTree α (by omega) c₁,
    natCard_treeEdgeChoices_starTree α (by omega) c₂]
  have hprod_pos : 0 < ∏ c : C, Fintype.card (α c) := by
    classical
    rw [← Fintype.card_pi]
    exact Fintype.card_pos
  intro heq
  have hpow := Nat.eq_of_mul_eq_mul_left hprod_pos heq
  have hexp : Fintype.card C - 2 ≠ 0 := by omega
  exact hne ((Nat.pow_left_strictMono hexp).injective hpow)

/-- For nonempty finite fibers `α c`, every pair of spanning trees of `⊤ : SimpleGraph C` admits
the same number of edge-choice families if and only if `Fintype.card C ≤ 2` or all fibers `α c`
have equal cardinality. -/
theorem natCard_treeEdgeChoices_eq_const_iff {C : Type*} [Fintype C] (α : C → Type*)
    [∀ c, Fintype (α c)] [∀ c, Nonempty (α c)] :
    (∀ T₁ ∈ spanningTreeFinset (⊤ : SimpleGraph C),
      ∀ T₂ ∈ spanningTreeFinset (⊤ : SimpleGraph C),
        Nat.card (TreeEdgeChoices α T₁) = Nat.card (TreeEdgeChoices α T₂)) ↔
      Fintype.card C ≤ 2 ∨ ∀ c₁ c₂ : C, Fintype.card (α c₁) = Fintype.card (α c₂) := by
  classical
  constructor
  · intro h
    by_cases hC : Fintype.card C ≤ 2
    · exact Or.inl hC
    · refine Or.inr fun c₁ c₂ ↦ by_contra fun hne ↦ ?_
      exact card_treeEdgeChoices_starTree_ne α (by omega) hne
        (h (starTree c₁) (mem_spanningTreeFinset_top_starTree c₁)
           (starTree c₂) (mem_spanningTreeFinset_top_starTree c₂))
  · rintro (hC | heq_card)
    · intro T₁ hT₁ T₂ hT₂
      rw [mem_spanningTreeFinset_top_iff] at hT₁ hT₂
      have _ : Nonempty C := hT₁.connected.nonempty
      have hpos : 1 ≤ Fintype.card C := Fintype.card_pos
      have hcard_one : (spanningTreeFinset (⊤ : SimpleGraph C)).card = 1 := by
        rcases eq_or_lt_of_le hpos with h1 | h2
        · exact card_spanningTreeFinset_top_of_card_eq_one h1.symm
        · have h2' : Fintype.card C = 2 := by omega
          rw [card_spanningTreeFinset_top (by omega), h2']; simp
      obtain ⟨T₀, hT₀⟩ := Finset.card_eq_one.mp hcard_one
      have h1 : T₁ = T₀ := Finset.mem_singleton.mp (hT₀ ▸ mem_spanningTreeFinset_top_iff.mpr hT₁)
      have h2 : T₂ = T₀ := Finset.mem_singleton.mp (hT₀ ▸ mem_spanningTreeFinset_top_iff.mpr hT₂)
      rw [h1, h2]
    · intro T₁ hT₁ T₂ hT₂
      rw [mem_spanningTreeFinset_top_iff] at hT₁ hT₂
      have ⟨c₀⟩ : Nonempty C := hT₁.connected.nonempty
      have hval : ∀ T : SimpleGraph C, T.IsTree →
          Nat.card (TreeEdgeChoices α T) =
            (Fintype.card (α c₀)) ^ (2 * (Fintype.card C - 1)) := fun T hT ↦ by
        rw [Nat.card_eq_fintype_card, card_treeEdgeChoices α T]
        have hcongr : ∏ c : C, (Fintype.card (α c)) ^ (T.degree c) =
            ∏ c : C, (Fintype.card (α c₀)) ^ (T.degree c) :=
          Finset.prod_congr rfl fun c _ ↦ by rw [heq_card c c₀]
        rw [hcongr, Finset.prod_pow_eq_pow_sum, T.sum_degrees_eq_twice_card_edges]
        have hce := hT.card_edgeFinset
        have hedge : T.edgeFinset.card = Fintype.card C - 1 := by omega
        rw [hedge]
      rw [hval T₁ hT₁, hval T₂ hT₂]

end EdgeChoices

end Papers.arxiv_2502_19031

end
