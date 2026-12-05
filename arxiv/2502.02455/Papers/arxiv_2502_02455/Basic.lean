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

public import Papers.arxiv_2502_02455.Defs

/-!
# Structural API, Monotonicity, Vertex Deletion, and Separation for `ORS` and `RS` Graphs

Structural properties of the extremal functions `ors n r` and `rs n r` from Section 1 and the
vertex-deletion/matching-shrinking reductions from Section 2 of Kevin Pratt, *"A note on Ordered
Ruzsa-Szemerédi graphs"* (`arXiv:2502.02455v1`), proved under standard Lean axioms.

## Main declarations

- **Comparison, bounds, and attainment**:
  - `rs_le_ors`, `mul_le_choose_two_of_isORSGraph`, `le_choose_two_of_isORSGraph`,
    `le_choose_two_of_isRSGraph`, `ors_le_choose_two`, `rs_le_choose_two`.
  - `ors_zero_right`, `rs_zero_right`, `ors_spec`, `rs_spec`,
    `exists_isORSGraph_iff_le_ors`, `exists_isRSGraph_iff_le_rs`.
  - `ors_eq_zero_of_lt_two_mul`, `rs_eq_zero_of_lt_two_mul`,
    `standardMatchingFinset`, `one_le_rs_of_two_mul_le`, `one_le_ors_of_two_mul_le`.
- **Matching-shrinking and vertex-deletion reductions**:
  - `IsORSGraph.of_le_left`, `IsRSGraph.of_le_left`, `ors_anti_right`, `rs_anti_right`.
  - `restrictEdgeFinset`, `sub_le_card_restrictEdgeFinset_of_isMatchingSet`,
    `IsORSGraph.vertex_delete`, `IsRSGraph.vertex_delete`,
    `ors_le_ors_of_le_sub`, `rs_le_rs_of_le_sub`.
- **Concrete graph-level separation witness on `Fin 6`**:
  - `sepGraph`, `sepMatching`, `isORSDecomposition_sepGraph`, `isORSGraph_sepGraph`,
    `not_isRSDecomposition_sepGraph`, `not_isRSGraph_sepGraph`.

## Source correspondence

- Section 1, comparison $\mathrm{RS}(n, r) \le \mathrm{ORS}(n, r)$ (`ors.tex` line 113):
  `rs_le_ors`.
- Section 2, vertex-deletion and matching-shrinking reductions (`ors.tex` line 145):
  `IsRSGraph.of_le_left`, `IsRSGraph.vertex_delete`, `rs_anti_right`, `rs_le_rs_of_le_sub`.
-/

public section

namespace Papers.arxiv_2502_02455

open SimpleGraph

/-! ### 1. Upper Bounds, Comparison, and Attainment -/

section BoundsAndAttainment

variable {V : Type*}

/-- On a finite vertex type `V`, any `(r, t)`-`ORS` graph has
`t * r ≤ (Fintype.card V).choose 2`. -/
theorem mul_le_choose_two_of_isORSGraph [Fintype V] {G : SimpleGraph V} {r t : ℕ}
    (h : IsORSGraph G r t) :
    t * r ≤ (Fintype.card V).choose 2 := by
  classical
  rcases isORSGraph_iff.mp h with ⟨M, hM⟩
  have hEdgeFinset : G.edgeFinset = Finset.univ.biUnion M := by
    rw [← Finset.coe_inj, SimpleGraph.coe_edgeFinset, hM.edgeSet_eq, Finset.coe_biUnion]; simp
  have hcard : G.edgeFinset.card = t * r := by
    rw [hEdgeFinset, Finset.card_biUnion (fun i _ j _ hij ↦ hM.pairwise_disjoint hij)]
    simp [fun i ↦ hM.card_eq i]
  rw [← hcard]
  exact G.card_edgeFinset_le_card_choose_two

/-- On a finite vertex type `V`, if `0 < r` and `G` is an `(r, t)`-`ORS` graph, then
`t ≤ (Fintype.card V).choose 2`. -/
theorem le_choose_two_of_isORSGraph [Fintype V] {G : SimpleGraph V} {r t : ℕ}
    (hr : 0 < r) (h : IsORSGraph G r t) :
    t ≤ (Fintype.card V).choose 2 :=
  (Nat.le_mul_of_pos_right t hr).trans (mul_le_choose_two_of_isORSGraph h)

/-- On a finite vertex type `V`, if `0 < r` and `G` is an `(r, t)`-`RS` graph, then
`t ≤ (Fintype.card V).choose 2`. -/
theorem le_choose_two_of_isRSGraph [Fintype V] {G : SimpleGraph V} {r t : ℕ}
    (hr : 0 < r) (h : IsRSGraph G r t) :
    t ≤ (Fintype.card V).choose 2 :=
  le_choose_two_of_isORSGraph hr h.isORSGraph

/-- For `0 < r`, the set of achievable `t` for `n`-vertex `(r, t)`-`ORS` graphs is bounded above. -/
theorem bddAbove_isORSGraph_set (n : ℕ) {r : ℕ} (hr : 0 < r) :
    BddAbove {t : ℕ | ∃ G : SimpleGraph (Fin n), IsORSGraph G r t} :=
  ⟨n.choose 2, fun _ ⟨_, hG⟩ ↦ by simpa using le_choose_two_of_isORSGraph hr hG⟩

/-- For `0 < r`, the set of achievable `t` for `n`-vertex `(r, t)`-`RS` graphs is bounded above. -/
theorem bddAbove_isRSGraph_set (n : ℕ) {r : ℕ} (hr : 0 < r) :
    BddAbove {t : ℕ | ∃ G : SimpleGraph (Fin n), IsRSGraph G r t} :=
  ⟨n.choose 2, fun _ ⟨_, hG⟩ ↦ by simpa using le_choose_two_of_isRSGraph hr hG⟩

/-- The set of achievable `t` for `n`-vertex `(r, t)`-`ORS` graphs is nonempty (containing `0`). -/
theorem nonempty_isORSGraph_set (n r : ℕ) :
    {t : ℕ | ∃ G : SimpleGraph (Fin n), IsORSGraph G r t}.Nonempty :=
  ⟨0, ⊥, isORSGraph_zero_iff.mpr rfl⟩

/-- The set of achievable `t` for `n`-vertex `(r, t)`-`RS` graphs is nonempty (containing `0`). -/
theorem nonempty_isRSGraph_set (n r : ℕ) :
    {t : ℕ | ∃ G : SimpleGraph (Fin n), IsRSGraph G r t}.Nonempty :=
  ⟨0, ⊥, isRSGraph_zero_iff.mpr rfl⟩

/-- For `r = 0`, the `Nat.sSup` convention for the unbounded set of achievable `t` gives
`ors n 0 = 0`. -/
@[simp]
theorem ors_zero_right (n : ℕ) : ors n 0 = 0 := by
  have hEq : {t : ℕ | ∃ G : SimpleGraph (Fin n), IsORSGraph G 0 t} = Set.univ := by ext t; simp
  rw [ors_def, hEq]
  exact Nat.sSup_of_not_bddAbove fun ⟨B, hB⟩ ↦ Nat.not_succ_le_self B (hB (Set.mem_univ (B + 1)))

/-- For `r = 0`, the `Nat.sSup` convention for the unbounded set of achievable `t` gives
`rs n 0 = 0`. -/
@[simp]
theorem rs_zero_right (n : ℕ) : rs n 0 = 0 := by
  have hEq : {t : ℕ | ∃ G : SimpleGraph (Fin n), IsRSGraph G 0 t} = Set.univ := by ext t; simp
  rw [rs_def, hEq]
  exact Nat.sSup_of_not_bddAbove fun ⟨B, hB⟩ ↦ Nat.not_succ_le_self B (hB (Set.mem_univ (B + 1)))

/-- If `0 < r` and `G` is an `(r, t)`-`ORS` graph on `Fin n`, then `t ≤ ors n r`. -/
theorem le_ors_of_isORSGraph {n r t : ℕ} (hr : 0 < r) {G : SimpleGraph (Fin n)}
    (hG : IsORSGraph G r t) : t ≤ ors n r := by
  rw [ors_def]
  exact le_csSup (bddAbove_isORSGraph_set n hr) ⟨G, hG⟩

/-- If `0 < r` and `G` is an `(r, t)`-`RS` graph on `Fin n`, then `t ≤ rs n r`. -/
theorem le_rs_of_isRSGraph {n r t : ℕ} (hr : 0 < r) {G : SimpleGraph (Fin n)}
    (hG : IsRSGraph G r t) : t ≤ rs n r := by
  rw [rs_def]
  exact le_csSup (bddAbove_isRSGraph_set n hr) ⟨G, hG⟩

/-- Fundamental comparison inequality: $\mathrm{RS}(n, r) \le \mathrm{ORS}(n, r)$ for all
$n, r \in \mathbb{N}$ (`ors.tex` line 113). -/
theorem rs_le_ors (n r : ℕ) : rs n r ≤ ors n r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [rs_def, ors_def]
    exact csSup_le_csSup (bddAbove_isORSGraph_set n hr) (nonempty_isRSGraph_set n r)
      fun _ ⟨G, hG⟩ ↦ ⟨G, hG.isORSGraph⟩

/-- Upper bound `ors n r ≤ n.choose 2` for all `n, r : ℕ`. -/
theorem ors_le_choose_two (n r : ℕ) : ors n r ≤ n.choose 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [ors_def]
    exact csSup_le (nonempty_isORSGraph_set n r) fun _ ⟨_, hG⟩ ↦ by
      simpa using le_choose_two_of_isORSGraph hr hG

/-- Upper bound `rs n r ≤ n.choose 2` for all `n, r : ℕ`. -/
theorem rs_le_choose_two (n r : ℕ) : rs n r ≤ n.choose 2 :=
  (rs_le_ors n r).trans (ors_le_choose_two n r)

private def IsRelDecomposition {t : ℕ} (rel : Fin t → Fin t → Prop) (G : SimpleGraph V) (r : ℕ)
    (M : Fin t → Finset (Sym2 V)) : Prop :=
  (G.edgeSet = ⋃ i : Fin t, (M i : Set (Sym2 V))) ∧
  (Pairwise fun i j : Fin t ↦ Disjoint (M i) (M j)) ∧
  (∀ i : Fin t, (M i).card = r ∧ G.IsMatchingSet (M i : Set (Sym2 V))) ∧
  (∀ i j : Fin t, rel i j →
    ∀ e ∈ M j, ¬ (∀ v ∈ e, v ∈ matchingVerts (M i : Set (Sym2 V))))

private lemma IsRelDecomposition.of_le_right {r t t' : ℕ} {rel : Fin t → Fin t → Prop}
    {rel' : Fin t' → Fin t' → Prop} {G : SimpleGraph V} {M : Fin t → Finset (Sym2 V)}
    (h : IsRelDecomposition rel G r M) (ht' : t' ≤ t)
    (hrel : ∀ i j : Fin t', rel' i j → rel (Fin.castLE ht' i) (Fin.castLE ht' j)) :
    ∃ (G' : SimpleGraph V) (M' : Fin t' → Finset (Sym2 V)),
      G' ≤ G ∧ IsRelDecomposition rel' G' r M' := by
  rcases h with ⟨h1, h2, h3, h4⟩
  let M' : Fin t' → Finset (Sym2 V) := fun i ↦ M (Fin.castLE ht' i)
  let G' : SimpleGraph V := SimpleGraph.fromEdgeSet (⋃ i : Fin t', (M' i : Set (Sym2 V)))
  have hG'_edgeSet : G'.edgeSet = ⋃ i : Fin t', (M' i : Set (Sym2 V)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    rintro e ⟨_, ⟨i, rfl⟩, he⟩
    exact G.not_isDiag_of_mem_edgeSet ((h3 (Fin.castLE ht' i)).2.1 he)
  have hle : G' ≤ G := by
    rw [← SimpleGraph.edgeSet_subset_edgeSet, hG'_edgeSet, h1]
    rintro e ⟨_, ⟨i, rfl⟩, he⟩
    exact Set.mem_iUnion.mpr ⟨Fin.castLE ht' i, he⟩
  refine ⟨G', M', hle, hG'_edgeSet, fun _ _ hij ↦ h2 ((Fin.castLEEmb ht').injective.ne hij),
    fun i ↦ ⟨(h3 (Fin.castLE ht' i)).1, fun e he ↦ ?_, (h3 (Fin.castLE ht' i)).2.2⟩,
    fun i j hij ↦ h4 _ _ (hrel i j hij)⟩
  rw [hG'_edgeSet]; exact Set.mem_iUnion.mpr ⟨i, he⟩

/-- Downward closure in the number of matchings `t` for `ORS` graphs. -/
theorem IsORSGraph.of_le_right {G : SimpleGraph V} {r t t' : ℕ}
    (h : IsORSGraph G r t) (ht' : t' ≤ t) :
    ∃ G' : SimpleGraph V, G' ≤ G ∧ IsORSGraph G' r t' := by
  rcases isORSGraph_iff.mp h with ⟨M, hM⟩
  obtain ⟨G', M', hle, hM'⟩ := IsRelDecomposition.of_le_right (rel := (· < ·)) (rel' := (· < ·))
    (isORSDecomposition_iff.mp hM) ht' (fun _ _ hij ↦ hij)
  exact ⟨G', hle, isORSGraph_iff.mpr ⟨M', isORSDecomposition_iff.mpr hM'⟩⟩

/-- Downward closure in the number of matchings `t` for `RS` graphs. -/
theorem IsRSGraph.of_le_right {G : SimpleGraph V} {r t t' : ℕ}
    (h : IsRSGraph G r t) (ht' : t' ≤ t) :
    ∃ G' : SimpleGraph V, G' ≤ G ∧ IsRSGraph G' r t' := by
  rcases isRSGraph_iff.mp h with ⟨M, hM⟩
  obtain ⟨G', M', hle, hM'⟩ :=
    IsRelDecomposition.of_le_right (rel := (· ≠ ·)) (rel' := (· ≠ ·))
      (isRSDecomposition_iff_forall_ne.mp hM) ht'
      (fun _ _ hij ↦ (Fin.castLEEmb ht').injective.ne hij)
  exact ⟨G', hle, isRSGraph_iff.mpr ⟨M', isRSDecomposition_iff_forall_ne.mpr hM'⟩⟩

/-- The supremum `ors n r` is always attained by a concrete graph `G : SimpleGraph (Fin n)`. -/
theorem ors_spec (n r : ℕ) :
    ∃ G : SimpleGraph (Fin n), IsORSGraph G r (ors n r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨⊥, isORSGraph_zero_left_iff.mpr rfl⟩
  · rw [ors_def]
    exact Nat.sSup_mem (nonempty_isORSGraph_set n r) (bddAbove_isORSGraph_set n hr)

/-- The supremum `rs n r` is always attained by a concrete graph `G : SimpleGraph (Fin n)`. -/
theorem rs_spec (n r : ℕ) :
    ∃ G : SimpleGraph (Fin n), IsRSGraph G r (rs n r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨⊥, isRSGraph_zero_left_iff.mpr rfl⟩
  · rw [rs_def]
    exact Nat.sSup_mem (nonempty_isRSGraph_set n r) (bddAbove_isRSGraph_set n hr)

/-- For `0 < r`, an `n`-vertex `(r, t)`-`ORS` graph exists if and only if `t ≤ ors n r`. -/
theorem exists_isORSGraph_iff_le_ors {n r t : ℕ} (hr : 0 < r) :
    (∃ G : SimpleGraph (Fin n), IsORSGraph G r t) ↔ t ≤ ors n r := by
  refine ⟨fun ⟨G, hG⟩ ↦ le_ors_of_isORSGraph hr hG, fun ht ↦ ?_⟩
  obtain ⟨G, hG⟩ := ors_spec n r
  obtain ⟨G', _, hG'⟩ := hG.of_le_right ht
  exact ⟨G', hG'⟩

/-- For `0 < r`, an `n`-vertex `(r, t)`-`RS` graph exists if and only if `t ≤ rs n r`. -/
theorem exists_isRSGraph_iff_le_rs {n r t : ℕ} (hr : 0 < r) :
    (∃ G : SimpleGraph (Fin n), IsRSGraph G r t) ↔ t ≤ rs n r := by
  refine ⟨fun ⟨G, hG⟩ ↦ le_rs_of_isRSGraph hr hG, fun ht ↦ ?_⟩
  obtain ⟨G, hG⟩ := rs_spec n r
  obtain ⟨G', _, hG'⟩ := hG.of_le_right ht
  exact ⟨G', hG'⟩

/-- If `n < 2 * r`, no `n`-vertex `(r, t)`-`ORS` graph with `0 < t` exists, so `ors n r = 0`. -/
theorem ors_eq_zero_of_lt_two_mul {n r : ℕ} (h : n < 2 * r) : ors n r = 0 := by
  obtain ⟨G, hG⟩ := ors_spec n r
  rcases isORSGraph_iff.mp hG with ⟨M, hM⟩
  by_contra hne
  have hpos : 0 < ors n r := Nat.pos_of_ne_zero hne
  have hcard := two_mul_card_le_of_isMatchingSet (hM.isMatchingSet ⟨0, hpos⟩)
  rw [hM.card_eq ⟨0, hpos⟩, Fintype.card_fin] at hcard; omega

/-- If `n < 2 * r`, then `rs n r = 0`. -/
theorem rs_eq_zero_of_lt_two_mul {n r : ℕ} (h : n < 2 * r) : rs n r = 0 := by
  have hle := rs_le_ors n r
  rw [ors_eq_zero_of_lt_two_mul h] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- The `i`-th disjoint edge `s(2*i, 2*i + 1)` on `Fin n` when `2 * r ≤ n`. -/
def standardMatchingEdge {n r : ℕ} (h : 2 * r ≤ n) (i : Fin r) : Sym2 (Fin n) :=
  s(⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩)

/-- Injectivity of `standardMatchingEdge h`. -/
theorem standardMatchingEdge_injective {n r : ℕ} (h : 2 * r ≤ n) :
    Function.Injective (standardMatchingEdge h) := by
  intro i j hij
  have hmem : (⟨2 * i.1, by omega⟩ : Fin n) ∈ standardMatchingEdge h j :=
    hij ▸ Sym2.mem_mk_left _ _
  simp only [standardMatchingEdge, Sym2.mem_iff, Fin.ext_iff] at hmem
  ext; omega

/-- Explicit finite matching of size `r` on `Fin n` consisting of `s(2*i, 2*i + 1)` for
`0 ≤ i < r`, assuming `2 * r ≤ n`. -/
def standardMatchingFinset (n r : ℕ) (h : 2 * r ≤ n) : Finset (Sym2 (Fin n)) :=
  Finset.univ.map ⟨standardMatchingEdge h, standardMatchingEdge_injective h⟩

/-- The explicit matching `standardMatchingFinset n r h` has cardinality `r`. -/
@[simp]
theorem card_standardMatchingFinset (n r : ℕ) (h : 2 * r ≤ n) :
    (standardMatchingFinset n r h).card = r := by simp [standardMatchingFinset]

/-- No edge in `standardMatchingFinset n r h` is a diagonal self-loop. -/
theorem not_isDiag_of_mem_standardMatchingFinset {n r : ℕ} {h : 2 * r ≤ n} {e : Sym2 (Fin n)}
    (he : e ∈ standardMatchingFinset n r h) : ¬ e.IsDiag := by
  simp only [standardMatchingFinset, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk] at he
  rcases he with ⟨i, rfl⟩
  simp only [standardMatchingEdge, Sym2.mk_isDiag_iff, Fin.ext_iff]; omega

/-- The explicit matching `standardMatchingFinset n r h` is a matching set in its spanned graph. -/
theorem isMatchingSet_standardMatchingFinset (n r : ℕ) (h : 2 * r ≤ n) :
    (SimpleGraph.fromEdgeSet (standardMatchingFinset n r h : Set (Sym2 (Fin n)))).IsMatchingSet
      (standardMatchingFinset n r h : Set (Sym2 (Fin n))) := by
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_⟩
  · rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨he, not_isDiag_of_mem_standardMatchingFinset (Finset.mem_coe.mp he)⟩
  · simp only [standardMatchingFinset, Finset.coe_map, Function.Embedding.coeFn_mk,
      Finset.coe_univ, Set.image_univ, Set.mem_range] at he₁ he₂
    rcases he₁ with ⟨i, rfl⟩; rcases he₂ with ⟨j, rfl⟩
    simp only [standardMatchingEdge, SetLike.mem_coe, Sym2.mem_iff, Fin.ext_iff] at hu₁ hu₂
    have hij : i = j := by ext; omega
    exact hne (congrArg (standardMatchingEdge h) hij)

/-- Whenever `2 * r ≤ n`, there exists an `(r, 1)`-`RS` graph on `Fin n`. -/
theorem exists_isRSGraph_one_of_two_mul_le {n r : ℕ} (h : 2 * r ≤ n) :
    ∃ G : SimpleGraph (Fin n), IsRSGraph G r 1 := by
  let M₀ := standardMatchingFinset n r h
  let G := SimpleGraph.fromEdgeSet (M₀ : Set (Sym2 (Fin n)))
  have hG_edgeSet : G.edgeSet = (M₀ : Set (Sym2 (Fin n))) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    exact fun _ he ↦ not_isDiag_of_mem_standardMatchingFinset (Finset.mem_coe.mp he)
  refine ⟨G, isRSGraph_iff.mpr ⟨fun _ ↦ M₀, isRSDecomposition_iff_forall_ne.mpr ⟨?_, ?_, ?_, ?_⟩⟩⟩
  · rw [hG_edgeSet]; ext e; simp
  · intro i j hij; exact absurd (Subsingleton.elim i j) hij
  · intro _
    exact ⟨card_standardMatchingFinset n r h, isMatchingSet_standardMatchingFinset n r h⟩
  · intro i j hij; exact absurd (Subsingleton.elim i j) hij

/-- Whenever `0 < r` and `2 * r ≤ n`, `1 ≤ rs n r`. -/
theorem one_le_rs_of_two_mul_le {n r : ℕ} (hr : 0 < r) (h : 2 * r ≤ n) :
    1 ≤ rs n r :=
  let ⟨_, hG⟩ := exists_isRSGraph_one_of_two_mul_le h
  le_rs_of_isRSGraph hr hG

/-- Whenever `0 < r` and `2 * r ≤ n`, `1 ≤ ors n r`. -/
theorem one_le_ors_of_two_mul_le {n r : ℕ} (hr : 0 < r) (h : 2 * r ≤ n) :
    1 ≤ ors n r :=
  (one_le_rs_of_two_mul_le hr h).trans (rs_le_ors n r)

end BoundsAndAttainment

/-! ### 2. Matching-Shrinking and Vertex-Deletion Reductions -/

section ShrinkingAndDeletion

variable {V : Type*}

private lemma IsRelDecomposition.of_le_left {r r' t : ℕ} {rel : Fin t → Fin t → Prop}
    {G : SimpleGraph V} {M : Fin t → Finset (Sym2 V)}
    (h : IsRelDecomposition rel G r M) (hr' : r' ≤ r) :
    ∃ (G' : SimpleGraph V) (M' : Fin t → Finset (Sym2 V)),
      G' ≤ G ∧ IsRelDecomposition rel G' r' M' := by
  rcases h with ⟨h1, h2, h3, h4⟩
  have hex : ∀ i : Fin t, ∃ S : Finset (Sym2 V), S ⊆ M i ∧ S.card = r' := fun i ↦
    Finset.exists_subset_card_eq ((h3 i).1 ▸ hr')
  choose M' hM'_sub hM'_card using hex
  let G' : SimpleGraph V := SimpleGraph.fromEdgeSet (⋃ i : Fin t, (M' i : Set (Sym2 V)))
  have hG'_edgeSet : G'.edgeSet = ⋃ i : Fin t, (M' i : Set (Sym2 V)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    rintro e ⟨_, ⟨i, rfl⟩, he⟩
    exact G.not_isDiag_of_mem_edgeSet ((h3 i).2.1 (hM'_sub i he))
  have hle : G' ≤ G := by
    rw [← SimpleGraph.edgeSet_subset_edgeSet, hG'_edgeSet, h1]
    rintro e ⟨_, ⟨i, rfl⟩, he⟩
    exact Set.mem_iUnion.mpr ⟨i, hM'_sub i he⟩
  refine ⟨G', M', hle, hG'_edgeSet, fun i j hij ↦ (h2 hij).mono (hM'_sub i) (hM'_sub j),
    fun i ↦ ⟨hM'_card i, fun e he ↦ ?_, ((h3 i).2.mono (Finset.coe_subset.mpr (hM'_sub i))).2⟩,
    fun i j hij e he hall ↦ h4 i j hij e (hM'_sub j he) fun v hv ↦
      matchingVerts_mono (Finset.coe_subset.mpr (hM'_sub i)) (hall v hv)⟩
  rw [hG'_edgeSet]; exact Set.mem_iUnion.mpr ⟨i, he⟩

/-- Matching-shrinking for `ORS` graphs: if `r' ≤ r` and `G` is an `(r, t)`-`ORS` graph, then
shrinking each matching `M i` to size `r'` yields an `(r', t)`-`ORS` subgraph `G' ≤ G`. -/
theorem IsORSGraph.of_le_left {G : SimpleGraph V} {r r' t : ℕ}
    (h : IsORSGraph G r t) (hr' : r' ≤ r) :
    ∃ G' : SimpleGraph V, G' ≤ G ∧ IsORSGraph G' r' t := by
  rcases isORSGraph_iff.mp h with ⟨M, hM⟩
  obtain ⟨G', M', hle, hM'⟩ :=
    IsRelDecomposition.of_le_left (rel := (· < ·)) (isORSDecomposition_iff.mp hM) hr'
  exact ⟨G', hle, isORSGraph_iff.mpr ⟨M', isORSDecomposition_iff.mpr hM'⟩⟩

/-- Matching-shrinking for `RS` graphs: if `r' ≤ r` and `G` is an `(r, t)`-`RS` graph, then
shrinking each matching `M i` to size `r'` yields an `(r', t)`-`RS` subgraph `G' ≤ G`. -/
theorem IsRSGraph.of_le_left {G : SimpleGraph V} {r r' t : ℕ}
    (h : IsRSGraph G r t) (hr' : r' ≤ r) :
    ∃ G' : SimpleGraph V, G' ≤ G ∧ IsRSGraph G' r' t := by
  rcases isRSGraph_iff.mp h with ⟨M, hM⟩
  obtain ⟨G', M', hle, hM'⟩ :=
    IsRelDecomposition.of_le_left (rel := (· ≠ ·)) (isRSDecomposition_iff_forall_ne.mp hM) hr'
  exact ⟨G', hle, isRSGraph_iff.mpr ⟨M', isRSDecomposition_iff_forall_ne.mpr hM'⟩⟩

/-- Antitonicity of `ors n r` in the matching size `r` for `0 < r' ≤ r`. -/
theorem ors_anti_right {n r r' : ℕ} (hr' : 0 < r') (hrr' : r' ≤ r) :
    ors n r ≤ ors n r' := by
  obtain ⟨G, hG⟩ := ors_spec n r
  obtain ⟨G', _, hG'⟩ := hG.of_le_left hrr'
  exact le_ors_of_isORSGraph hr' hG'

/-- Antitonicity of `rs n r` in the matching size `r` for `0 < r' ≤ r`. -/
theorem rs_anti_right {n r r' : ℕ} (hr' : 0 < r') (hrr' : r' ≤ r) :
    rs n r ≤ rs n r' := by
  obtain ⟨G, hG⟩ := rs_spec n r
  obtain ⟨G', _, hG'⟩ := hG.of_le_left hrr'
  exact le_rs_of_isRSGraph hr' hG'

/-- Restricting a finset of edges `K : Finset (Sym2 (Fin M))` to `Fin N` along
`Fin.castLEEmb hNM`. -/
def restrictEdgeFinset {N M : ℕ} (hNM : N ≤ M) (K : Finset (Sym2 (Fin M))) :
    Finset (Sym2 (Fin N)) :=
  Finset.univ.filter fun e : Sym2 (Fin N) ↦ Sym2.map (Fin.castLEEmb hNM) e ∈ K

/-- Definitional expansion of `restrictEdgeFinset`. -/
lemma restrictEdgeFinset_def {N M : ℕ} (hNM : N ≤ M) (K : Finset (Sym2 (Fin M))) :
    restrictEdgeFinset hNM K =
      Finset.univ.filter (fun e : Sym2 (Fin N) ↦ Sym2.map (Fin.castLEEmb hNM) e ∈ K) := by rfl

@[simp]
theorem mem_restrictEdgeFinset {N M : ℕ} {hNM : N ≤ M} {K : Finset (Sym2 (Fin M))}
    {e : Sym2 (Fin N)} :
    e ∈ restrictEdgeFinset hNM K ↔ Sym2.map (Fin.castLEEmb hNM) e ∈ K := by
  simp [restrictEdgeFinset]

/-- Mapping `restrictEdgeFinset hNM K` back to `Fin M` selects the edges of `K` whose endpoints
both have index `< N`. -/
theorem mapEdgeFinset_restrictEdgeFinset {N M : ℕ} (hNM : N ≤ M) (K : Finset (Sym2 (Fin M))) :
    mapEdgeFinset (Fin.castLEEmb hNM) (restrictEdgeFinset hNM K) =
      K.filter (fun e : Sym2 (Fin M) ↦ ∀ v ∈ e, v.1 < N) := by
  classical
  ext e
  simp only [mapEdgeFinset_def, Finset.mem_map, mem_restrictEdgeFinset, Function.Embedding.coeFn_mk,
    Finset.mem_filter]
  constructor
  · rintro ⟨e₀, he₀, rfl⟩
    refine ⟨he₀, fun v hv ↦ ?_⟩
    rcases Sym2.mem_map.mp hv with ⟨u, _, rfl⟩
    exact u.2
  · rintro ⟨heK, hall⟩
    induction e using Sym2.ind with
    | _ u v =>
      refine ⟨s(⟨u.1, hall u (Sym2.mem_mk_left u v)⟩, ⟨v.1, hall v (Sym2.mem_mk_right u v)⟩),
        by simpa using heK, by simp⟩

/-- Deleting the `M - N` vertices `{N, …, M - 1}` from `Fin M` removes at most `M - N` edges from
any matching set `K`, so `(restrictEdgeFinset hNM K).card ≥ K.card - (M - N)`. -/
theorem sub_le_card_restrictEdgeFinset_of_isMatchingSet {N M : ℕ} (hNM : N ≤ M)
    {G : SimpleGraph (Fin M)} {K : Finset (Sym2 (Fin M))}
    (hK : G.IsMatchingSet (K : Set (Sym2 (Fin M)))) :
    K.card - (M - N) ≤ (restrictEdgeFinset hNM K).card := by
  classical
  let p : Sym2 (Fin M) → Prop := fun e ↦ ∀ v ∈ e, v.1 < N
  let K_bad := K.filter (fun e ↦ ¬ p e)
  have hcard_eq : (restrictEdgeFinset hNM K).card = (K.filter p).card := by
    rw [← card_mapEdgeFinset (Fin.castLEEmb hNM), mapEdgeFinset_restrictEdgeFinset]
  have hpart : (K.filter p).card + K_bad.card = K.card :=
    Finset.card_filter_add_card_filter_not p
  have hex : ∀ e : K_bad, ∃ v : Fin M, v ∈ e.1 ∧ N ≤ v.1 := by
    rintro ⟨e, he⟩
    have hnot : ¬ ∀ v ∈ e, v.1 < N := (Finset.mem_filter.mp he).2
    push Not at hnot; exact hnot
  choose vBad hvBad_mem hvBad_ge using hex
  let toHigh : K_bad → Fin (M - N) := fun e ↦
    ⟨(vBad e).1 - N, by
      have hlt : (vBad e).1 < M := (vBad e).2
      have hge : N ≤ (vBad e).1 := hvBad_ge e
      omega⟩
  have hInj : Function.Injective toHigh := by
    intro e₁ e₂ hEq
    have hvEq : vBad e₁ = vBad e₂ := by
      ext
      have hval : (vBad e₁).1 - N = (vBad e₂).1 - N := congrArg Fin.val hEq
      have hge₁ := hvBad_ge e₁; have hge₂ := hvBad_ge e₂; omega
    have he₁K : e₁.1 ∈ (K : Set (Sym2 (Fin M))) := (Finset.mem_filter.mp e₁.2).1
    have he₂K : e₂.1 ∈ (K : Set (Sym2 (Fin M))) := (Finset.mem_filter.mp e₂.2).1
    exact Subtype.ext (eq_of_mem_of_mem_of_isMatchingSet hK he₁K he₂K
      (hvBad_mem e₁) (hvEq ▸ hvBad_mem e₂))
  have hbad_le : K_bad.card ≤ M - N := by
    simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective toHigh hInj
  omega

private lemma IsRelDecomposition.vertex_delete {N M r r' t : ℕ} {rel : Fin t → Fin t → Prop}
    (hNM : N ≤ M) {G : SimpleGraph (Fin M)} {K : Fin t → Finset (Sym2 (Fin M))}
    (hK : IsRelDecomposition rel G r K) (hr' : r' ≤ r - (M - N)) :
    ∃ (G' : SimpleGraph (Fin N)) (M' : Fin t → Finset (Sym2 (Fin N))),
      IsRelDecomposition rel G' r' M' := by
  rcases hK with ⟨_, h2, h3, h4⟩
  let K_N : Fin t → Finset (Sym2 (Fin N)) := fun i ↦ restrictEdgeFinset hNM (K i)
  have hcard_le : ∀ i : Fin t, r' ≤ (K_N i).card := fun i ↦ by
    have hle := sub_le_card_restrictEdgeFinset_of_isMatchingSet hNM (h3 i).2
    rw [(h3 i).1] at hle; exact hr'.trans hle
  choose M' hM'_sub hM'_card using fun i ↦ Finset.exists_subset_card_eq (hcard_le i)
  let G' : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (⋃ i : Fin t, (M' i : Set (Sym2 (Fin N))))
  have hG'_edgeSet : G'.edgeSet = ⋃ i : Fin t, (M' i : Set (Sym2 (Fin N))) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    rintro e ⟨_, ⟨i, rfl⟩, he⟩ hdiag
    exact G.not_isDiag_of_mem_edgeSet
      ((h3 i).2.1 (mem_restrictEdgeFinset.mp (hM'_sub i he))) (Sym2.IsDiag.map hdiag)
  refine ⟨G', M', hG'_edgeSet, ?_, ?_, ?_⟩
  · intro i j hij
    exact Finset.disjoint_left.mpr fun _ hei hej ↦ Finset.disjoint_left.mp (h2 hij)
      (mem_restrictEdgeFinset.mp (hM'_sub i hei)) (mem_restrictEdgeFinset.mp (hM'_sub j hej))
  · intro i
    refine ⟨hM'_card i, fun e he ↦ ?_,
      fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_⟩
    · rw [hG'_edgeSet]; exact Set.mem_iUnion.mpr ⟨i, he⟩
    · exact not_mem_of_ne_of_isMatchingSet (h3 i).2
        (mem_restrictEdgeFinset.mp (hM'_sub i he₁))
        (mem_restrictEdgeFinset.mp (hM'_sub i he₂))
        (fun hEq ↦ hne (Sym2.map.injective (Fin.castLEEmb hNM).injective hEq))
        (Sym2.mem_map.mpr ⟨u, hu₁, rfl⟩) (Sym2.mem_map.mpr ⟨u, hu₂, rfl⟩)
  · intro i j hij e he hall
    refine h4 i j hij (Sym2.map (Fin.castLEEmb hNM) e)
      (mem_restrictEdgeFinset.mp (hM'_sub j he)) fun w hw ↦ ?_
    rcases Sym2.mem_map.mp hw with ⟨v, hv, rfl⟩
    obtain ⟨e', he', hve'⟩ := mem_matchingVerts.mp (hall v hv)
    exact mem_matchingVerts.mpr ⟨Sym2.map (Fin.castLEEmb hNM) e',
      mem_restrictEdgeFinset.mp (hM'_sub i he'), Sym2.mem_map.mpr ⟨v, hve', rfl⟩⟩

/-- Vertex-deletion reduction for `ORS` graphs (`ors.tex` line 145). -/
theorem IsORSGraph.vertex_delete {N M r r' t : ℕ} (hNM : N ≤ M)
    {G : SimpleGraph (Fin M)} (hG : IsORSGraph G r t) (hr' : r' ≤ r - (M - N)) :
    ∃ G' : SimpleGraph (Fin N), IsORSGraph G' r' t := by
  rcases isORSGraph_iff.mp hG with ⟨K, hK⟩
  obtain ⟨G', M', hM'⟩ :=
    IsRelDecomposition.vertex_delete (rel := (· < ·)) hNM (isORSDecomposition_iff.mp hK) hr'
  exact ⟨G', isORSGraph_iff.mpr ⟨M', isORSDecomposition_iff.mpr hM'⟩⟩

/-- Vertex-deletion reduction for `RS` graphs (`ors.tex` line 145). -/
theorem IsRSGraph.vertex_delete {N M r r' t : ℕ} (hNM : N ≤ M)
    {G : SimpleGraph (Fin M)} (hG : IsRSGraph G r t) (hr' : r' ≤ r - (M - N)) :
    ∃ G' : SimpleGraph (Fin N), IsRSGraph G' r' t := by
  rcases isRSGraph_iff.mp hG with ⟨K, hK⟩
  obtain ⟨G', M', hM'⟩ :=
    IsRelDecomposition.vertex_delete (rel := (· ≠ ·)) hNM
      (isRSDecomposition_iff_forall_ne.mp hK) hr'
  exact ⟨G', isRSGraph_iff.mpr ⟨M', isRSDecomposition_iff_forall_ne.mpr hM'⟩⟩

/-- Vertex-deletion inequality for `ors`: if `N ≤ M`, `0 < r'`, and `r' ≤ r - (M - N)`, then
`ors M r ≤ ors N r'`. -/
theorem ors_le_ors_of_le_sub {N M r r' : ℕ} (hNM : N ≤ M) (hr' : 0 < r')
    (hsub : r' ≤ r - (M - N)) :
    ors M r ≤ ors N r' := by
  obtain ⟨G, hG⟩ := ors_spec M r
  obtain ⟨G', hG'⟩ := hG.vertex_delete hNM hsub
  exact le_ors_of_isORSGraph hr' hG'

/-- Vertex-deletion inequality for `rs`: if `N ≤ M`, `0 < r'`, and `r' ≤ r - (M - N)`, then
`rs M r ≤ rs N r'`. -/
theorem rs_le_rs_of_le_sub {N M r r' : ℕ} (hNM : N ≤ M) (hr' : 0 < r')
    (hsub : r' ≤ r - (M - N)) :
    rs M r ≤ rs N r' := by
  obtain ⟨G, hG⟩ := rs_spec M r
  obtain ⟨G', hG'⟩ := hG.vertex_delete hNM hsub
  exact le_rs_of_isRSGraph hr' hG'

end ShrinkingAndDeletion

/-! ### 3. Concrete Graph-Level Separation Witness (`IsORSGraph` vs. `IsRSGraph`) -/

section SeparationWitness

/-- First matching `M₀ = {s(0, 1), s(2, 3)}` on `Fin 6` for the `(2, 2)`-`ORS` separation
witness. -/
def sepMatchingZero : Finset (Sym2 (Fin 6)) :=
  {s(0, 1), s(2, 3)}

/-- Second matching `M₁ = {s(0, 4), s(1, 5)}` on `Fin 6` for the `(2, 2)`-`ORS` separation
witness. -/
def sepMatchingOne : Finset (Sym2 (Fin 6)) :=
  {s(0, 4), s(1, 5)}

/-- The `2`-matching family `M : Fin 2 → Finset (Sym2 (Fin 6))` with `M 0 = {s(0, 1), s(2, 3)}`
and `M 1 = {s(0, 4), s(1, 5)}`. -/
def sepMatching (i : Fin 2) : Finset (Sym2 (Fin 6)) :=
  if i = 0 then sepMatchingZero else sepMatchingOne

/-- The `6`-vertex graph spanned by `sepMatching 0 ∪ sepMatching 1`
(isomorphic to $P_4 \sqcup K_2$). -/
def sepGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet (⋃ i : Fin 2, (sepMatching i : Set (Sym2 (Fin 6))))

private lemma not_isDiag_of_mem_sepMatching :
    ∀ i : Fin 2, ∀ e ∈ sepMatching i, ¬ e.IsDiag := by decide

private lemma sepGraph_edgeSet :
    sepGraph.edgeSet = ⋃ i : Fin 2, (sepMatching i : Set (Sym2 (Fin 6))) := by
  rw [sepGraph, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  rintro e ⟨_, ⟨i, rfl⟩, he⟩
  exact not_isDiag_of_mem_sepMatching i e (Finset.mem_coe.mp he)

private lemma sepMatching_disjoint :
    Pairwise fun i j : Fin 2 ↦ Disjoint (sepMatching i) (sepMatching j) := by
  intro i j hij; revert i j hij; decide

private lemma sepMatching_card :
    ∀ i : Fin 2, (sepMatching i).card = 2 := by decide

private lemma sepMatching_vertex_disjoint :
    ∀ (i : Fin 2) ⦃e₁⦄, e₁ ∈ sepMatching i → ∀ ⦃e₂⦄, e₂ ∈ sepMatching i → e₁ ≠ e₂ →
      ∀ ⦃u⦄, u ∈ e₁ → u ∉ e₂ := by decide

private lemma sepMatching_ors_cond :
    ∀ i j : Fin 2, i < j →
      ∀ e ∈ sepMatching j, ¬ (∀ v ∈ e, ∃ e' ∈ sepMatching i, v ∈ e') := by decide

/-- `sepMatching` is a `(2, 2)`-`ORS` decomposition of `sepGraph`: the subgraph induced by
`M₀ = {s(0, 1), s(2, 3)}` has vertex support `{0, 1, 2, 3}`, which contains neither `s(0, 4)`
nor `s(1, 5)` from `M₁`. -/
theorem isORSDecomposition_sepGraph :
    IsORSDecomposition sepGraph 2 2 sepMatching := by
  refine isORSDecomposition_iff.mpr
    ⟨sepGraph_edgeSet, sepMatching_disjoint, fun i ↦ ⟨sepMatching_card i, ?_, ?_⟩, ?_⟩
  · intro e he; rw [sepGraph_edgeSet]; exact Set.mem_iUnion.mpr ⟨i, he⟩
  · intro e₁ he₁ e₂ he₂ hne
    exact Set.disjoint_left.mpr fun u hu₁ hu₂ ↦
      sepMatching_vertex_disjoint i (Finset.mem_coe.mp he₁) (Finset.mem_coe.mp he₂) hne hu₁ hu₂
  · intro i j hij e he hall
    refine sepMatching_ors_cond i j hij e he fun v hv ↦ ?_
    obtain ⟨e', he', hve'⟩ := mem_matchingVerts.mp (hall v hv)
    exact ⟨e', Finset.mem_coe.mp he', hve'⟩

/-- `sepGraph` is a `(2, 2)`-`ORS` graph on `Fin 6`. -/
theorem isORSGraph_sepGraph : IsORSGraph sepGraph 2 2 :=
  isORSGraph_iff.mpr ⟨sepMatching, isORSDecomposition_sepGraph⟩

/-- `sepMatching` is **not** an `RS` decomposition of `sepGraph`: the edge `s(0, 1) ∈ M₀` has both
endpoints in `matchingVerts M₁ = {0, 1, 4, 5}`. -/
theorem not_isRSDecomposition_sepGraph :
    ¬ IsRSDecomposition sepGraph 2 2 sepMatching := by
  intro hRS
  have hnot := hRS.not_forall_mem_matchingVerts_of_ne (by decide : (1 : Fin 2) ≠ 0)
    (by decide : s((0 : Fin 6), (1 : Fin 6)) ∈ sepMatching 0)
  refine hnot fun v hv ↦ ?_
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact mem_matchingVerts.mpr ⟨s(0, 4), by decide, Sym2.mem_mk_left 0 4⟩
  · exact mem_matchingVerts.mpr ⟨s(1, 5), by decide, Sym2.mem_mk_left 1 5⟩

/-- Graph-level separation: `sepGraph` admits **no** `(2, 2)`-`RS` decomposition at all, proving
that `IsORSGraph` is strictly weaker than `IsRSGraph`. -/
theorem not_isRSGraph_sepGraph : ¬ IsRSGraph sepGraph 2 2 := by
  intro hRS
  rcases isRSGraph_iff.mp hRS with ⟨M, hM⟩
  have h01_E : s((0 : Fin 6), (1 : Fin 6)) ∈ sepGraph.edgeSet := by
    rw [sepGraph_edgeSet]; exact Set.mem_iUnion.mpr ⟨0, by decide⟩
  have h04_E : s((0 : Fin 6), (4 : Fin 6)) ∈ sepGraph.edgeSet := by
    rw [sepGraph_edgeSet]; exact Set.mem_iUnion.mpr ⟨1, by decide⟩
  have h15_E : s((1 : Fin 6), (5 : Fin 6)) ∈ sepGraph.edgeSet := by
    rw [sepGraph_edgeSet]; exact Set.mem_iUnion.mpr ⟨1, by decide⟩
  rw [hM.edgeSet_eq] at h01_E h04_E h15_E
  rcases Set.mem_iUnion.mp h01_E with ⟨i, hi01⟩
  rcases Set.mem_iUnion.mp h04_E with ⟨j, hj04⟩
  rcases Set.mem_iUnion.mp h15_E with ⟨k, hk15⟩
  have hji : j ≠ i := by
    rintro rfl
    exact not_mem_of_ne_of_isMatchingSet (hM.isMatchingSet j) hi01 hj04 (by decide)
      (Sym2.mem_mk_left 0 1) (Sym2.mem_mk_left 0 4)
  have hki : k ≠ i := by
    rintro rfl
    exact not_mem_of_ne_of_isMatchingSet (hM.isMatchingSet k) hi01 hk15 (by decide)
      (Sym2.mem_mk_right 0 1) (Sym2.mem_mk_left 1 5)
  have hjk : k = j := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  subst hjk
  refine hM.not_forall_mem_matchingVerts_of_ne hji (Finset.mem_coe.mp hi01) fun v hv ↦ ?_
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact mem_matchingVerts.mpr ⟨s(0, 4), hj04, Sym2.mem_mk_left 0 4⟩
  · exact mem_matchingVerts.mpr ⟨s(1, 5), hk15, Sym2.mem_mk_left 1 5⟩

end SeparationWitness

end Papers.arxiv_2502_02455
