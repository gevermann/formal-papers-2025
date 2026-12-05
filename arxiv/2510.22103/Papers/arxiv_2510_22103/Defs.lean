module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Carrion, Melissa M. Fuentes,
   Zaphenath Joseph, Alexander Nappo, "EKR-Type Theorems for Pendant Graph Constructions",
   arXiv:2510.22103v1, https://arxiv.org/abs/2510.22103v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.Shifting
public import PaperLib.Combinatorics.SimpleGraph.DisjointCliques
public import PaperLib.Combinatorics.SimpleGraph.ErdosKoRado
public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Independent $r$-Sets and Pendant Graph Constructions

This module binds the paper's graph-theoretic and extremal set-theoretic notation directly to the
canonical `PaperLib` carriers and defines the generalized pendant graph construction
$G^{\mathbf{s}}$ under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Canonical EKR carriers**: aliases `indepFinsets`, `indepStar`, `IsIntersectingIndep`, `IsREKR`,
   and `IsStrictlyREKR` transparently to `SimpleGraph.indepSetsOfCard`, `SimpleGraph.indepStar`,
   `SimpleGraph.IsIntersectingIndepFamily`, `SimpleGraph.IsEKR`, and `SimpleGraph.IsStrictlyEKR`
   (`PaperLib.Combinatorics.SimpleGraph.ErdosKoRado`), together with `IsLargestIntersectingIndep`
   and `maxIndepStarCard`.
2. **Pendant and generalized pendant graph constructions**: aliases `pendantGraph` ($G^*$) to
   `SimpleGraph.coronaK1` (`PaperLib.Combinatorics.VertexSpan.Metric`) and `disjointCliques`
   ($n K_m$) to `SimpleGraph.uniformDisjointCliques`
   (`PaperLib.Combinatorics.SimpleGraph.DisjointCliques`), defines the generalized pendant graph
   `genPendantGraph G s` ($G^{\mathbf{s}}$) attaching a clique $K_{s(v)}$ to each base vertex `v`,
   specializes `uniformPendantGraph G m` ($G^m$), and builds the canonical graph isomorphism
   `pendantGraphIsoUniformOne` ($G^* \simeq_g G^{\mathbf{1}}$).

## Main declarations

- `Papers.arxiv_2510_22103.indepFinsets`, `Papers.arxiv_2510_22103.indepStar`,
  `Papers.arxiv_2510_22103.IsIntersectingIndep`,
  `Papers.arxiv_2510_22103.IsLargestIntersectingIndep`,
  `Papers.arxiv_2510_22103.maxIndepStarCard`, `Papers.arxiv_2510_22103.IsREKR`,
  `Papers.arxiv_2510_22103.IsStrictlyREKR`.
- `Papers.arxiv_2510_22103.pendantGraph`, `Papers.arxiv_2510_22103.genPendantGraph`,
  `Papers.arxiv_2510_22103.uniformPendantGraph`,
  `Papers.arxiv_2510_22103.pendantGraphIsoUniformOne`,
  `Papers.arxiv_2510_22103.pendantCompleteGraph`,
  `Papers.arxiv_2510_22103.uniformPendantCompleteGraph`,
  `Papers.arxiv_2510_22103.genPendantCompleteGraph`,
  `Papers.arxiv_2510_22103.disjointCliques`, `Papers.arxiv_2510_22103.pendantPathGraph`.

## Source correspondence

From `arXiv:2510.22103v1`, Section 1 (Introduction) and
Section 3.

## Formalization notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2510_22103

/-! ### 1. Independent `r`-sets, `r`-stars, and the `r`-EKR properties -/

section IndepEKR

/-- The family $\mathcal{I}^{(r)}(G)$ of `r`-element independent vertex subsets of `G`
(canonical alias for `SimpleGraph.indepSetsOfCard`). -/
noncomputable abbrev indepFinsets {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    Finset (Finset V) :=
  G.indepSetsOfCard r

/-- Definitional unfolding of `indepFinsets`. -/
theorem indepFinsets_def {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    indepFinsets G r = G.indepSetsOfCard r := rfl

/-- The `r`-star $\mathcal{I}^{(r)}_v(G) = \{A \in \mathcal{I}^{(r)}(G) : v \in A\}$ centered at
`v` (canonical alias for `SimpleGraph.indepStar`). -/
noncomputable abbrev indepStar {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) (v : V) :
    Finset (Finset V) :=
  G.indepStar r v

/-- Definitional unfolding of `indepStar`. -/
theorem indepStar_def {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) (v : V) :
    indepStar G r v = G.indepStar r v := rfl

/-- Predicate stating that `𝒜` is a pairwise intersecting subfamily of `indepFinsets G r`
(canonical alias for `SimpleGraph.IsIntersectingIndepFamily`). -/
abbrev IsIntersectingIndep {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (𝒜 : Finset (Finset V)) : Prop :=
  G.IsIntersectingIndepFamily r 𝒜

/-- Definitional unfolding of `IsIntersectingIndep`. -/
theorem isIntersectingIndep_def {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (𝒜 : Finset (Finset V)) :
    IsIntersectingIndep G r 𝒜 = G.IsIntersectingIndepFamily r 𝒜 := rfl

/-- A finite simple graph `G` has the `r`-EKR property (Holroyd, Spencer, and Talbot, 2005)
(canonical alias for `SimpleGraph.IsEKR`). -/
abbrev IsREKR {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) : Prop :=
  G.IsEKR r

/-- Definitional unfolding of `IsREKR`. -/
theorem isREKR_def {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    IsREKR G r = G.IsEKR r := rfl

/-- A finite simple graph `G` is strictly `r`-EKR (canonical alias for `SimpleGraph.IsStrictlyEKR`).
-/
abbrev IsStrictlyREKR {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) : Prop :=
  G.IsStrictlyEKR r

/-- Definitional unfolding of `IsStrictlyREKR`. -/
theorem isStrictlyREKR_def {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    IsStrictlyREKR G r = G.IsStrictlyEKR r := rfl

/-- A finite vertex subset belongs to `indepFinsets G 1` if and only if it is a singleton. -/
theorem mem_indepFinsets_one {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Finset V} :
    A ∈ indepFinsets G 1 ↔ ∃ v : V, A = {v} := by
  rw [SimpleGraph.mem_indepSetsOfCard_iff, SimpleGraph.isNIndepSet_iff, Finset.card_eq_one]
  refine ⟨fun h ↦ h.2, ?_⟩
  rintro ⟨v, rfl⟩
  exact ⟨by simp, ⟨v, rfl⟩⟩

/-- Every `1`-star of `G` has cardinality `1`. -/
theorem card_indepStar_one {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    #(indepStar G 1 v) = 1 := by
  rw [indepStar, SimpleGraph.indepStar_one, Finset.card_singleton]

/-- Every `r`-star is star-contained with center `v`. -/
theorem isStarFamily_indepStar {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) (v : V) :
    (indepStar G r v : Set (Finset V)).IsStarFamily :=
  Set.isStarFamily_iff.mpr ⟨v, fun _A hA ↦ (SimpleGraph.mem_indepStar_iff.mp hA).2⟩

/-- Every `r`-star is pairwise non-disjoint without any decidability assumption on `V`. -/
theorem not_disjoint_of_mem_indepStar {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ} {v : V}
    {A B : Finset V} (hA : A ∈ indepStar G r v) (hB : B ∈ indepStar G r v) : ¬ Disjoint A B :=
  Finset.not_disjoint_iff.mpr
    ⟨v, (SimpleGraph.mem_indepStar_iff.mp hA).2, (SimpleGraph.mem_indepStar_iff.mp hB).2⟩

/-- Characterization of `IsIntersectingIndep` via `Finset` non-disjointness (no `[DecidableEq V]`).
-/
theorem isIntersectingIndep_iff_not_disjoint {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    {𝒜 : Finset (Finset V)} :
    IsIntersectingIndep G r 𝒜 ↔
      𝒜 ⊆ indepFinsets G r ∧ ∀ ⦃A⦄, A ∈ 𝒜 → ∀ ⦃B⦄, B ∈ 𝒜 → ¬ Disjoint A B := by
  classical
  dsimp only [IsIntersectingIndep]
  rw [SimpleGraph.isIntersectingIndepFamily_iff]
  rfl

/-- Every intersecting `0`-independent family is empty. -/
theorem eq_empty_of_isIntersectingIndep_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    {𝒜 : Finset (Finset V)} (h𝒜 : IsIntersectingIndep G 0 𝒜) : 𝒜 = ∅ := by
  obtain ⟨hsub, hint⟩ := isIntersectingIndep_iff_not_disjoint.mp h𝒜
  rw [Finset.eq_empty_iff_forall_notMem]
  intro A hA
  have hA0 : A = ∅ := Finset.mem_singleton.mp (SimpleGraph.indepSetsOfCard_zero G ▸ hsub hA)
  exact hint hA hA (hA0 ▸ disjoint_bot_left)

/-- Every intersecting `1`-independent family has cardinality at most `1`. -/
theorem card_le_one_of_isIntersectingIndep_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    {𝒜 : Finset (Finset V)} (h𝒜 : IsIntersectingIndep G 1 𝒜) : #𝒜 ≤ 1 := by
  obtain ⟨hsub, hint⟩ := isIntersectingIndep_iff_not_disjoint.mp h𝒜
  refine Finset.card_le_one.mpr fun A hA B hB ↦ ?_
  obtain ⟨u, rfl⟩ := mem_indepFinsets_one.mp (hsub hA)
  obtain ⟨w, rfl⟩ := mem_indepFinsets_one.mp (hsub hB)
  obtain ⟨x, hxu, hxw⟩ := Finset.not_disjoint_iff.mp (hint hA hB)
  rw [(Finset.mem_singleton.mp hxu).symm, (Finset.mem_singleton.mp hxw).symm]

/-- Every nonempty intersecting `1`-independent family coincides with a `1`-star. -/
theorem eq_indepStar_of_isIntersectingIndep_one_nonempty {V : Type*} [Fintype V]
    {G : SimpleGraph V} {𝒜 : Finset (Finset V)} (h𝒜 : IsIntersectingIndep G 1 𝒜)
    (hne : 𝒜.Nonempty) : ∃ v : V, 𝒜 = indepStar G 1 v := by
  obtain ⟨A, hA⟩ := hne
  obtain ⟨v, rfl⟩ := mem_indepFinsets_one.mp ((isIntersectingIndep_iff_not_disjoint.mp h𝒜).1 hA)
  refine ⟨v, ?_⟩
  rw [indepStar, SimpleGraph.indepStar_one]
  exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hA)
    (by simpa using card_le_one_of_isIntersectingIndep_one h𝒜)).symm

/-- Predicate stating that `𝒜` has maximum cardinality among all intersecting `r`-independent
families of `G`. -/
def IsLargestIntersectingIndep {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (𝒜 : Finset (Finset V)) : Prop :=
  IsIntersectingIndep G r 𝒜 ∧ ∀ ℬ, IsIntersectingIndep G r ℬ → #ℬ ≤ #𝒜

/-- Definitional unfolding of `IsLargestIntersectingIndep`. -/
theorem isLargestIntersectingIndep_def {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (𝒜 : Finset (Finset V)) :
    IsLargestIntersectingIndep G r 𝒜 =
      (IsIntersectingIndep G r 𝒜 ∧ ∀ ℬ, IsIntersectingIndep G r ℬ → #ℬ ≤ #𝒜) := by rfl

@[simp, grind =]
theorem isLargestIntersectingIndep_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    {𝒜 : Finset (Finset V)} :
    IsLargestIntersectingIndep G r 𝒜 ↔
      IsIntersectingIndep G r 𝒜 ∧ ∀ ℬ, IsIntersectingIndep G r ℬ → #ℬ ≤ #𝒜 := by rfl

/-- The maximum cardinality $\max_{v \in V(G)} |\mathcal{I}^{(r)}_v(G)|$ of an `r`-star in `G`
(`0` when `V` is empty). -/
noncomputable def maxIndepStarCard {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) : ℕ :=
  Finset.univ.sup (fun v : V ↦ #(indepStar G r v))

/-- Definitional unfolding of `maxIndepStarCard`. -/
theorem maxIndepStarCard_def {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    maxIndepStarCard G r = Finset.univ.sup (fun v : V ↦ #(indepStar G r v)) := by rfl

/-- Every `r`-star of `G` has cardinality at most `maxIndepStarCard G r`. -/
theorem card_indepStar_le_maxIndepStarCard {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (v : V) : #(indepStar G r v) ≤ maxIndepStarCard G r :=
  Finset.le_sup (f := fun u : V ↦ #(indepStar G r u)) (Finset.mem_univ v)

/-- On a nonempty vertex set, some vertex `v` attains `#(indepStar G r v) = maxIndepStarCard G r`.
-/
theorem exists_card_indepStar_eq_maxIndepStarCard {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (r : ℕ) :
    ∃ v : V, #(indepStar G r v) = maxIndepStarCard G r := by
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun u : V ↦ #(indepStar G r u))
  exact ⟨v, hv.symm⟩

/-- On a nonempty graph `G`, `IsREKR G r` is equivalent to every intersecting `r`-independent
family having cardinality at most `maxIndepStarCard G r`. -/
theorem isREKR_iff_forall_card_le_maxIndepStarCard {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {r : ℕ} :
    IsREKR G r ↔ ∀ 𝒜, IsIntersectingIndep G r 𝒜 → #𝒜 ≤ maxIndepStarCard G r := by
  dsimp only [IsREKR]
  rw [SimpleGraph.isEKR_def]
  constructor
  · rintro ⟨v, hv⟩ 𝒜 h𝒜
    exact (hv 𝒜 h𝒜).trans (card_indepStar_le_maxIndepStarCard G r v)
  · intro h
    obtain ⟨v, hv⟩ := exists_card_indepStar_eq_maxIndepStarCard G r
    exact ⟨v, fun 𝒜 h𝒜 ↦ hv ▸ h 𝒜 h𝒜⟩

/-- An intersecting `r`-independent family strictly exceeding `maxIndepStarCard G r` refutes
`IsREKR G r`. -/
theorem not_isREKR_of_lt_card {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    {𝒜 : Finset (Finset V)} (h𝒜 : IsIntersectingIndep G r 𝒜) (hgt : maxIndepStarCard G r < #𝒜) :
    ¬ IsREKR G r := by
  dsimp only [IsREKR]
  rw [SimpleGraph.isEKR_def]
  rintro ⟨v, hv⟩
  exact ((hv 𝒜 h𝒜).trans (card_indepStar_le_maxIndepStarCard G r v)).not_gt hgt

/-- Failure of `IsREKR G r` implies failure of `IsStrictlyREKR G r`. -/
theorem not_isStrictlyREKR_of_not_isREKR {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    (h : ¬ IsREKR G r) : ¬ IsStrictlyREKR G r :=
  mt SimpleGraph.IsStrictlyEKR.isEKR h

/-- `IsStrictlyREKR G r` holds if and only if every largest intersecting `r`-independent family of
`G` is star-contained (`Set.IsStarFamily`). -/
theorem isStrictlyREKR_iff_forall_isStarFamily {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r : ℕ} :
    IsStrictlyREKR G r ↔
      ∀ 𝒜, IsLargestIntersectingIndep G r 𝒜 → (𝒜 : Set (Finset V)).IsStarFamily := by
  dsimp only [IsStrictlyREKR]
  rw [SimpleGraph.isStrictlyEKR_def]
  constructor
  · intro h 𝒜 h𝒜
    obtain ⟨v, rfl⟩ := h 𝒜 h𝒜.1 h𝒜.2
    exact isStarFamily_indepStar G r v
  · intro h 𝒜 h𝒜 hmax
    obtain ⟨v, hv⟩ := Set.isStarFamily_iff.mp (h 𝒜 ⟨h𝒜, hmax⟩)
    have hsub : 𝒜 ⊆ indepStar G r v := fun A hA ↦
      SimpleGraph.mem_indepStar_iff.mpr
        ⟨SimpleGraph.mem_indepSetsOfCard_iff.mp
          ((isIntersectingIndep_iff_not_disjoint.mp h𝒜).1 hA), hv hA⟩
    exact ⟨v, Finset.eq_of_subset_of_card_le hsub
      (hmax _ (G.isIntersectingIndepFamily_indepStar r v))⟩

end IndepEKR

/-! ### 2. Pendant and generalized pendant graph constructions -/

section PendantGraphs

/-- The pendant graph $G^*$ of a simple graph `G` on `V` (canonical alias for
`SimpleGraph.coronaK1 G`). -/
abbrev pendantGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ V) :=
  G.coronaK1

/-- The generalized pendant graph $G^{\mathbf{s}}$ obtained from `G` by attaching to each base
vertex `v : V` a clique $K_{s(v)}$ indexed by `Fin (s v)`, adjacent to `Sum.inl v` and to no other
base vertex. -/
def genPendantGraph {V : Type*} (G : SimpleGraph V) (s : V → ℕ) :
    SimpleGraph (V ⊕ Σ v : V, Fin (s v)) where
  Adj
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr p => u = p.1
    | Sum.inr p, Sum.inl u => p.1 = u
    | Sum.inr p, Sum.inr q => p.1 = q.1 ∧ p ≠ q
  symm := ⟨fun x y ↦ by
    cases x <;> cases y
    · exact fun h ↦ h.symm
    · exact Eq.symm
    · exact Eq.symm
    · exact fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x ↦ by
    cases x with
    | inl u => exact G.loopless.irrefl u
    | inr _ => exact fun h ↦ h.2 rfl⟩

/-- Definitional case decomposition of adjacency in `genPendantGraph G s`. -/
theorem genPendantGraph_def {V : Type*} (G : SimpleGraph V) (s : V → ℕ)
    (x y : V ⊕ Σ v : V, Fin (s v)) :
    (genPendantGraph G s).Adj x y =
      match x, y with
      | Sum.inl u, Sum.inl v => G.Adj u v
      | Sum.inl u, Sum.inr p => u = p.1
      | Sum.inr p, Sum.inl u => p.1 = u
      | Sum.inr p, Sum.inr q => p.1 = q.1 ∧ p ≠ q := by rfl

@[simp, grind =]
theorem genPendantGraph_adj_inl_inl {V : Type*} {G : SimpleGraph V} {s : V → ℕ} {u v : V} :
    (genPendantGraph G s).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := by rfl

@[simp, grind =]
theorem genPendantGraph_adj_inl_inr {V : Type*} {G : SimpleGraph V} {s : V → ℕ} {u : V}
    {p : Σ v : V, Fin (s v)} :
    (genPendantGraph G s).Adj (Sum.inl u) (Sum.inr p) ↔ u = p.1 := by rfl

@[simp, grind =]
theorem genPendantGraph_adj_inr_inl {V : Type*} {G : SimpleGraph V} {s : V → ℕ}
    {p : Σ v : V, Fin (s v)} {u : V} :
    (genPendantGraph G s).Adj (Sum.inr p) (Sum.inl u) ↔ p.1 = u := by rfl

@[simp, grind =]
theorem genPendantGraph_adj_inr_inr {V : Type*} {G : SimpleGraph V} {s : V → ℕ}
    {p q : Σ v : V, Fin (s v)} :
    (genPendantGraph G s).Adj (Sum.inr p) (Sum.inr q) ↔ p.1 = q.1 ∧ p ≠ q := by rfl

instance instDecidableRelGenPendantGraphAdj {V : Type*} (G : SimpleGraph V) (s : V → ℕ)
    [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (genPendantGraph G s).Adj
  | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable (G.Adj u v))
  | Sum.inl u, Sum.inr p => inferInstanceAs (Decidable (u = p.1))
  | Sum.inr p, Sum.inl u => inferInstanceAs (Decidable (p.1 = u))
  | Sum.inr p, Sum.inr q => inferInstanceAs (Decidable (p.1 = q.1 ∧ p ≠ q))

/-- The uniform generalized pendant graph $G^m = G^{m \mathbf{1}}$ attaching a clique $K_m$ to each
base vertex of `G`. -/
abbrev uniformPendantGraph {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    SimpleGraph (V ⊕ Σ _ : V, Fin m) :=
  genPendantGraph G (fun _ ↦ m)

/-- The canonical graph isomorphism $G^* \simeq_g G^{\mathbf{1}}$ identifying each pendant vertex
`Sum.inr v` of `pendantGraph G` with `Sum.inr ⟨v, 0⟩` in `uniformPendantGraph G 1`. -/
def pendantGraphIsoUniformOne {V : Type*} (G : SimpleGraph V) :
    pendantGraph G ≃g uniformPendantGraph G 1 where
  toFun := Sum.map id (fun v ↦ ⟨v, 0⟩)
  invFun := Sum.map id Sigma.fst
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with v | ⟨v, i⟩
    · rfl
    · simp [Subsingleton.elim i 0]
  map_rel_iff' {x y} := by
    cases x <;> cases y
    · exact G.coronaK1_adj_inl_inl _ _ |>.symm
    · exact G.coronaK1_adj_inl_inr _ _ |>.symm
    · exact G.coronaK1_adj_inr_inl _ _ |>.symm
    · simp [G.not_coronaK1_adj_inr_inr]

@[simp]
theorem pendantGraphIsoUniformOne_apply {V : Type*} (G : SimpleGraph V) (x : V ⊕ V) :
    pendantGraphIsoUniformOne G x = Sum.map id (fun v : V ↦ (⟨v, 0⟩ : Σ _ : V, Fin 1)) x := by rfl

@[simp]
theorem pendantGraphIsoUniformOne_symm_apply {V : Type*} (G : SimpleGraph V)
    (y : V ⊕ Σ _ : V, Fin 1) :
    (pendantGraphIsoUniformOne G).symm y = Sum.map id Sigma.fst y := by rfl

/-- The pendant complete graph $K_n^*$ on `Fin n ⊕ Fin n`. -/
abbrev pendantCompleteGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) :=
  pendantGraph (⊤ : SimpleGraph (Fin n))

/-- The uniform generalized pendant complete graph $K_n^m$ attaching $K_m$ to each vertex of
$K_n$. -/
abbrev uniformPendantCompleteGraph (n m : ℕ) : SimpleGraph (Fin n ⊕ Σ _ : Fin n, Fin m) :=
  uniformPendantGraph (⊤ : SimpleGraph (Fin n)) m

/-- The generalized pendant complete graph $K_n^{\mathbf{s}}$ attaching $K_{s(i)}$ to each vertex
`i` of $K_n$. -/
abbrev genPendantCompleteGraph (n : ℕ) (s : Fin n → ℕ) :
    SimpleGraph (Fin n ⊕ Σ i : Fin n, Fin (s i)) :=
  genPendantGraph (⊤ : SimpleGraph (Fin n)) s

/-- The disjoint union $n K_m$ of `n` copies of $K_m$ (canonical alias for
`SimpleGraph.uniformDisjointCliques n m`). -/
abbrev disjointCliques (n m : ℕ) : SimpleGraph (Fin n × Fin m) :=
  SimpleGraph.uniformDisjointCliques n m

/-- The pendant path graph $P_n^*$ on `Fin n ⊕ Fin n`. -/
abbrev pendantPathGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) :=
  pendantGraph (SimpleGraph.pathGraph n)

end PendantGraphs

end Papers.arxiv_2510_22103
