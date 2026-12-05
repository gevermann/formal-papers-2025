module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Hunter, Teng Liu, Aleksa Milojević,
   Benny Sudakov, "Cyclic Subsets of Tournaments", arXiv:2508.03634,
   https://arxiv.org/abs/2508.03634v1, DOI: https://doi.org/10.1002/rsa.70056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Probability.Combinatorics.SetBernoulli.Basic

import PaperLib.Combinatorics.Digraph.TournamentSemidegree
import TauCeti.Combinatorics.Graph.Matching.Capacitated

/-!
# Cyclic Subsets of Tournaments: Structural Partitions, Bad Events, and Set-Bernoulli Bounds

Foundational definitions and combinatorial-probabilistic infrastructure for random induced
subtournaments `T_p = T[S]` sampled under `ProbabilityTheory.setBernoulli`:

1. **Balanced bipartitions** (`IsBalancedBipartition`).
2. **Induced minimum semidegree on `Set V`, `ε`-good partitions, connectors, matchings, and bad
   events** (`induceMinSemidegree`, `IsEpsGoodPartition`, `IsConnector`,
   `HasArcMatchingBetween`, `arcCountBetween_le_of_not_hasArcMatchingBetween`,
   `badEvent1`–`badEvent4`).
3. **Exact `setBernoulli` finite-subset probability bounds**
   (`measurableSet_set_of_finite`,
   `setBernoulli_real_univ_half`,
   `setBernoulli_real_not_adj_of_hasArcMatchingBetween`,
   `setBernoulli_real_not_adj_of_outNeighbor_ge`).

## Main declarations

- `IsBalancedBipartition`, `isBalancedBipartition_iff_of_two_le_card`,
  `IsBalancedBipartition.card_eq_div_or_add_one`,
  `exists_isBalancedBipartition_inter_card_ge`
- `induceMinSemidegree`, `le_induceMinSemidegree_iff`,
  `real_le_induceMinSemidegree_iff`
- `IsEpsGoodPartition`, `IsEpsGoodPartition.card_X_le`,
  `IsEpsGoodPartition.mono`, `IsEpsGoodPartition.reverse`
- `IsConnector`, `HasArcMatchingBetween`,
  `arcCountBetween_le_of_not_hasArcMatchingBetween`
- `badEvent1`–`badEvent4`,
  `badEvent3_iff_not_exists_isDirectedPathFromTo`,
  `badEvent4_iff_not_exists_isDirectedPathFromTo`, `badEvent4_iff_badEvent3`
- `measurableSet_set_of_finite`,
  `setBernoulli_real_univ_half`,
  `setBernoulli_real_univ_half_ncard_finset`,
  `setBernoulli_real_univ_half_card_filter`,
  `setBernoulli_real_not_adj_of_hasArcMatchingBetween`,
  `setBernoulli_real_not_adj_of_outNeighbor_ge`

## Source correspondence

- `main.tex`:
  - Section 1: uniform `p = 1 / 2` random subset
    measure and `p`-biased random subtournament `T_p` via `ProbabilityTheory.setBernoulli`,
    `setBernoulli_real_univ_half`.
  - Section 2:
    `IsBalancedBipartition`, `exists_isBalancedBipartition_inter_card_ge`,
    `IsEpsGoodPartition`, `IsConnector`, `HasArcMatchingBetween`.
  - Section 4:
    `induceMinSemidegree`, `badEvent1`–`badEvent4`,
    `setBernoulli_real_not_adj_of_hasArcMatchingBetween`,
    `setBernoulli_real_not_adj_of_outNeighbor_ge`.
  - Section 5:
    `arcCountBetween_le_of_not_hasArcMatchingBetween`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_03634

open Digraph Finset Function ProbabilityTheory Relation
open scoped Graph ProbabilityTheory


/-! ### 1. Balanced Bipartitions and Tournament Cut Identities -/

section BalancedBipartition

variable {V : Type*}

/-- Finite subsets `A` and `B` of `V` form a balanced bipartition of `V` if both parts are
nonempty, disjoint, cover `Set.univ`, and have cardinalities differing by at most `1`. -/
def IsBalancedBipartition (A B : Finset V) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ (A : Set V) ∪ (B : Set V) = Set.univ ∧
    A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1

/-- Definitional unfolding of `Digraph.IsBalancedBipartition`. -/
lemma isBalancedBipartition_def (A B : Finset V) :
    IsBalancedBipartition A B =
      (A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ (A : Set V) ∪ (B : Set V) = Set.univ ∧
        A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1) := by rfl

/-- Logical characterization of `Digraph.IsBalancedBipartition`. -/
@[simp, grind =]
theorem isBalancedBipartition_iff {A B : Finset V} :
    IsBalancedBipartition A B ↔
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ (A : Set V) ∪ (B : Set V) = Set.univ ∧
        A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1 := by rfl

/-- Swapping the two parts preserves `Digraph.IsBalancedBipartition`. -/
theorem IsBalancedBipartition.symm {A B : Finset V} (h : IsBalancedBipartition A B) :
    IsBalancedBipartition B A :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [Set.union_comm]; exact h.2.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

/-- The two parts of a balanced bipartition on a finite type sum in size to `Fintype.card V`. -/
theorem IsBalancedBipartition.card_add_card [Fintype V] {A B : Finset V}
    (h : IsBalancedBipartition A B) : A.card + B.card = Fintype.card V := by
  classical
  have hunion : A ∪ B = Finset.univ := by
    rw [← Finset.coe_inj, Finset.coe_union, Finset.coe_univ]; exact h.2.2.2.1
  rw [← Finset.card_union_of_disjoint h.2.2.1, hunion, Finset.card_univ]

/-- Any type admitting a balanced bipartition has at least `2` elements. -/
theorem IsBalancedBipartition.two_le_card [Fintype V] {A B : Finset V}
    (h : IsBalancedBipartition A B) : 2 ≤ Fintype.card V := by
  have hA : 1 ≤ A.card := Finset.one_le_card.mpr h.1
  have hB : 1 ≤ B.card := Finset.one_le_card.mpr h.2.1
  have hsum := h.card_add_card; omega

/-- On a finite type with `2 ≤ Fintype.card V`, the nonemptiness conditions in
`Digraph.IsBalancedBipartition` follow automatically from covering `Set.univ` and the balance
inequalities. -/
theorem isBalancedBipartition_iff_of_two_le_card [Fintype V] (hV : 2 ≤ Fintype.card V)
    {A B : Finset V} :
    IsBalancedBipartition A B ↔
      Disjoint A B ∧ (A : Set V) ∪ (B : Set V) = Set.univ ∧
        A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1 := by
  refine ⟨fun h ↦ h.2.2, fun ⟨hdisj, hunion, hAB, hBA⟩ ↦ ?_⟩
  classical
  have huniv : A ∪ B = Finset.univ := by
    rw [← Finset.coe_inj, Finset.coe_union, Finset.coe_univ]; exact hunion
  have hsum : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
  exact ⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega), hdisj, hunion, hAB, hBA⟩

/-- In any balanced bipartition `(A, B)` of `V`, the size of `A` is either `⌊|V| / 2⌋` or
`⌊(|V| + 1) / 2⌋`. -/
theorem IsBalancedBipartition.card_eq_div_or_add_one [Fintype V] {A B : Finset V}
    (h : IsBalancedBipartition A B) :
    A.card = Fintype.card V / 2 ∨ A.card = (Fintype.card V + 1) / 2 := by
  have hsum := h.card_add_card; have hAB := h.2.2.2.2.1; have hBA := h.2.2.2.2.2; omega

/-- On any finite type `V` with `2 ≤ Fintype.card V` and any finite subset `X : Finset V`, there
exists a balanced bipartition `(A, B)` with `A.card = Fintype.card V / 2` capturing at least
`min X.card (Fintype.card V / 2)` vertices of `X` inside `A`. -/
theorem exists_isBalancedBipartition_inter_card_ge [Fintype V] (hV : 2 ≤ Fintype.card V)
    (X : Finset V) :
    ∃ A B : Finset V, IsBalancedBipartition A B ∧ A.card = Fintype.card V / 2 ∧
      min X.card (Fintype.card V / 2) ≤ ((A : Set V) ∩ (X : Set V)).ncard := by
  classical
  let m : ℕ := Fintype.card V / 2
  obtain ⟨X₀, hX₀X, hX₀card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left X.card m)
  have hm_le : m - min X.card m ≤ (Finset.univ \ X₀).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X₀), Finset.card_univ, hX₀card]
    have := Nat.div_le_self (Fintype.card V) 2; have := Nat.min_le_right X.card m; omega
  obtain ⟨Y, hY, hYcard⟩ := Finset.exists_subset_card_eq hm_le
  let A : Finset V := X₀ ∪ Y
  have hAcard : A.card = m := by
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun x hx hy ↦ (Finset.mem_sdiff.mp (hY hy)).2 hx), hX₀card, hYcard]
    have := Nat.min_le_right X.card m; omega
  have hBcard : (Finset.univ \ A).card = Fintype.card V - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hAcard]
  have hbal : IsBalancedBipartition A (Finset.univ \ A) :=
    (isBalancedBipartition_iff_of_two_le_card hV).mpr ⟨disjoint_sdiff_self_right,
      by ext x; simp, by rw [hAcard, hBcard]; omega, by rw [hAcard, hBcard]; omega⟩
  refine ⟨A, Finset.univ \ A, hbal, hAcard, ?_⟩
  rw [← hX₀card, ← Set.ncard_coe_finset X₀]
  exact Set.ncard_le_ncard (fun x hx ↦ ⟨Finset.mem_coe.mpr (Finset.mem_union_left Y hx),
    Finset.mem_coe.mpr (hX₀X hx)⟩) (X.finite_toSet.subset Set.inter_subset_right)

end BalancedBipartition

/-! ### 2. Induced Minimum Semidegree on `Set V` -/

section InduceMinSemidegree

/-- The minimum semidegree `δ^0(D[U])` of the subdigraph induced on an arbitrary subset `U : Set V`
of a finite vertex type `V`, defined canonically via `Fintype.ofFinite U`. -/
noncomputable def induceMinSemidegree {V : Type*} [Finite V] (D : Digraph V) (U : Set V) : ℕ :=
  let _ : Fintype U := Fintype.ofFinite U; (D.induce U).minSemidegree

/-- Definitional unfolding of `Digraph.induceMinSemidegree`. -/
lemma induceMinSemidegree_def {V : Type*} [Finite V] (D : Digraph V) (U : Set V) :
    induceMinSemidegree D U =
      (let _ : Fintype U := Fintype.ofFinite U; (D.induce U).minSemidegree) := by rfl

/-- `Digraph.induceMinSemidegree` agrees with `(D.induce U).minSemidegree` for any `Fintype U`
instance. -/
theorem induceMinSemidegree_eq_minSemidegree {V : Type*} [Finite V] (D : Digraph V) (U : Set V)
    [Fintype U] : induceMinSemidegree D U = (D.induce U).minSemidegree := by
  rw [induceMinSemidegree_def]; congr!

/-- Coercion of a `Finset V` into `Digraph.induceMinSemidegree` reduces to `minSemidegree` on
`D.induce (A : Set V)`. -/
@[simp]
theorem induceMinSemidegree_coe {V : Type*} [Finite V] (D : Digraph V) (A : Finset V) :
    induceMinSemidegree D (A : Set V) = (D.induce (A : Set V)).minSemidegree :=
  induceMinSemidegree_eq_minSemidegree D (A : Set V)

/-- The induced minimum semidegree on the empty vertex set is `0`. -/
@[simp]
theorem induceMinSemidegree_empty {V : Type*} [Finite V] (D : Digraph V) :
    induceMinSemidegree D (∅ : Set V) = 0 := by
  rw [induceMinSemidegree_eq_minSemidegree, minSemidegree_def, minOutDegree_def, minInDegree_def,
    Set.range_eq_empty_iff.mpr inferInstance, Set.range_eq_empty_iff.mpr inferInstance,
    Nat.sInf_empty, min_self]

/-- The induced minimum semidegree on `Set.univ` equals `D.minSemidegree`. -/
@[simp]
theorem induceMinSemidegree_univ {V : Type*} [Fintype V] (D : Digraph V) :
    induceMinSemidegree D (Set.univ : Set V) = D.minSemidegree := by
  rw [induceMinSemidegree_eq_minSemidegree]
  let φ : (D.induce (Set.univ : Set V)).Iso D :=
    { toEquiv := Equiv.Set.univ V, map_rel_iff' := by simp }
  have hout : Set.range (D.induce (Set.univ : Set V)).outDegree = Set.range D.outDegree :=
    (congrArg Set.range (funext fun u ↦ (φ.outDegree_eq u).symm)).trans
      (φ.toEquiv.surjective.range_comp D.outDegree)
  have hin : Set.range (D.induce (Set.univ : Set V)).inDegree = Set.range D.inDegree :=
    (congrArg Set.range (funext fun u ↦ (φ.inDegree_eq u).symm)).trans
      (φ.toEquiv.surjective.range_comp D.inDegree)
  rw [minSemidegree_def, minSemidegree_def, minOutDegree_def, minOutDegree_def,
    minInDegree_def, minInDegree_def, hout, hin]

/-- Arc reversal preserves `Digraph.induceMinSemidegree` on every vertex subset `U`. -/
@[simp]
theorem induceMinSemidegree_reverse {V : Type*} [Finite V] (D : Digraph V) (U : Set V) :
    induceMinSemidegree D.reverse U = induceMinSemidegree D U := by
  let _ : Fintype U := Fintype.ofFinite U
  rw [induceMinSemidegree_eq_minSemidegree, induceMinSemidegree_eq_minSemidegree,
    ← reverse_induce, minSemidegree_reverse]

private lemma outDegree_induce_eq_ncard {V : Type*} (D : Digraph V) (U : Set V)
    [Fintype U] (u : U) : (D.induce U).outDegree u = (D.outNeighborSet u.1 ∩ U).ncard := by
  rw [outDegree_def, ← Set.ncard_image_of_injective _ Subtype.val_injective]; congr 1; ext w
  simp only [Set.mem_image, mem_outNeighborSet_iff, induce_adj, Set.mem_inter_iff]
  exact ⟨fun ⟨x, hx, hxw⟩ ↦ hxw ▸ ⟨hx, x.2⟩, fun ⟨hw, hwU⟩ ↦ ⟨⟨w, hwU⟩, hw, rfl⟩⟩

private lemma inDegree_induce_eq_ncard {V : Type*} (D : Digraph V) (U : Set V)
    [Fintype U] (u : U) : (D.induce U).inDegree u = (D.inNeighborSet u.1 ∩ U).ncard := by
  simpa [← reverse_induce] using outDegree_induce_eq_ncard D.reverse U u

/-- For a nonempty subset `U : Set V` of a finite vertex type, `k ≤ induceMinSemidegree D U` holds
if and only if every `u ∈ U` has at least `k` out-neighbors in `U` and at least `k` in-neighbors
in `U`. -/
theorem le_induceMinSemidegree_iff {V : Type*} [Finite V] {D : Digraph V} {U : Set V}
    (hU : U.Nonempty) {k : ℕ} :
    k ≤ induceMinSemidegree D U ↔
      ∀ u ∈ U, k ≤ (D.outNeighborSet u ∩ U).ncard ∧ k ≤ (D.inNeighborSet u ∩ U).ncard := by
  let _ : Fintype U := Fintype.ofFinite U
  have : Nonempty U := hU.to_subtype
  rw [induceMinSemidegree_eq_minSemidegree, le_minSemidegree_iff]
  exact ⟨fun h u hu ↦ by
      simpa [outDegree_induce_eq_ncard, inDegree_induce_eq_ncard] using h ⟨u, hu⟩,
    fun h u ↦ by simpa [outDegree_induce_eq_ncard, inDegree_induce_eq_ncard] using h u.1 u.2⟩

/-- Real-valued characterization of `Digraph.induceMinSemidegree` on a nonempty subset `U`. -/
theorem real_le_induceMinSemidegree_iff {V : Type*} [Finite V] {D : Digraph V} {U : Set V}
    (hU : U.Nonempty) {r : ℝ} :
    r ≤ (induceMinSemidegree D U : ℝ) ↔
      ∀ u ∈ U, r ≤ ((D.outNeighborSet u ∩ U).ncard : ℝ) ∧
        r ≤ ((D.inNeighborSet u ∩ U).ncard : ℝ) := by
  let _ : Fintype U := Fintype.ofFinite U
  have : Nonempty U := hU.to_subtype
  rw [induceMinSemidegree_eq_minSemidegree, real_le_minSemidegree_iff]
  exact ⟨fun h u hu ↦ by
      simpa [outDegree_induce_eq_ncard, inDegree_induce_eq_ncard] using h ⟨u, hu⟩,
    fun h u ↦ by simpa [outDegree_induce_eq_ncard, inDegree_induce_eq_ncard] using h u.1 u.2⟩

/-- Every vertex `u ∈ U` has at least `induceMinSemidegree D U` out-neighbors in `U`. -/
theorem induceMinSemidegree_le_ncard_outNeighborSet {V : Type*} [Finite V] (D : Digraph V)
    {U : Set V} {u : V} (hu : u ∈ U) : induceMinSemidegree D U ≤ (D.outNeighborSet u ∩ U).ncard :=
  ((le_induceMinSemidegree_iff ⟨u, hu⟩).mp le_rfl u hu).1

/-- Every vertex `u ∈ U` has at least `induceMinSemidegree D U` in-neighbors in `U`. -/
theorem induceMinSemidegree_le_ncard_inNeighborSet {V : Type*} [Finite V] (D : Digraph V)
    {U : Set V} {u : V} (hu : u ∈ U) : induceMinSemidegree D U ≤ (D.inNeighborSet u ∩ U).ncard :=
  ((le_induceMinSemidegree_iff ⟨u, hu⟩).mp le_rfl u hu).2

end InduceMinSemidegree

/-! ### 3. `ε`-Good Partitions, `k`-Connectors, Arc Matchings, and Bad Events -/

section PartitionsConnectorsAndEvents

/-- Three finite subsets `A, B, X` of a finite vertex type `V` form an `ε`-good partition of `D`
if `A, B, X` pairwise disjointly partition `V`, `|A|, |B| ≥ (1 - ε) |V| / 2`,
`δ^0(D[A]), δ^0(D[B]) ≥ (1 / 6 - ε) |V|`, and `e_D(A, B) ≥ (1 - ε) |A| |B|`. -/
def IsEpsGoodPartition {V : Type*} [Fintype V] (D : Digraph V) (ε : ℝ) (A B X : Finset V) : Prop :=
  Disjoint A B ∧ Disjoint A X ∧ Disjoint B X ∧ (A : Set V) ∪ (B : Set V) ∪ (X : Set V) = Set.univ ∧
    (1 - ε) * (Fintype.card V : ℝ) / 2 ≤ (A.card : ℝ) ∧
    (1 - ε) * (Fintype.card V : ℝ) / 2 ≤ (B.card : ℝ) ∧
    (1 / 6 - ε) * (Fintype.card V : ℝ) ≤ ((D.induce (A : Set V)).minSemidegree : ℝ) ∧
    (1 / 6 - ε) * (Fintype.card V : ℝ) ≤ ((D.induce (B : Set V)).minSemidegree : ℝ) ∧
    (1 - ε) * (A.card : ℝ) * (B.card : ℝ) ≤ (D.arcCountBetween A B : ℝ)

/-- Definitional unfolding of `Digraph.IsEpsGoodPartition`. -/
lemma isEpsGoodPartition_def {V : Type*} [Fintype V] (D : Digraph V) (ε : ℝ) (A B X : Finset V) :
    IsEpsGoodPartition D ε A B X = (Disjoint A B ∧ Disjoint A X ∧ Disjoint B X ∧
      (A : Set V) ∪ (B : Set V) ∪ (X : Set V) = Set.univ ∧
      (1 - ε) * (Fintype.card V : ℝ) / 2 ≤ (A.card : ℝ) ∧
      (1 - ε) * (Fintype.card V : ℝ) / 2 ≤ (B.card : ℝ) ∧
      (1 / 6 - ε) * (Fintype.card V : ℝ) ≤ ((D.induce (A : Set V)).minSemidegree : ℝ) ∧
      (1 / 6 - ε) * (Fintype.card V : ℝ) ≤ ((D.induce (B : Set V)).minSemidegree : ℝ) ∧
      (1 - ε) * (A.card : ℝ) * (B.card : ℝ) ≤ (D.arcCountBetween A B : ℝ)) := by rfl

/-- Logical characterization of `Digraph.IsEpsGoodPartition`. -/
@[simp, grind =]
theorem isEpsGoodPartition_iff {V : Type*} [Fintype V] {D : Digraph V} {ε : ℝ} {A B X : Finset V} :
    IsEpsGoodPartition D ε A B X ↔ Disjoint A B ∧ Disjoint A X ∧ Disjoint B X ∧
      (A : Set V) ∪ (B : Set V) ∪ (X : Set V) = Set.univ ∧
      (1 - ε) * (Fintype.card V : ℝ) / 2 ≤ (A.card : ℝ) ∧
      (1 - ε) * (Fintype.card V : ℝ) / 2 ≤ (B.card : ℝ) ∧
      (1 / 6 - ε) * (Fintype.card V : ℝ) ≤ ((D.induce (A : Set V)).minSemidegree : ℝ) ∧
      (1 / 6 - ε) * (Fintype.card V : ℝ) ≤ ((D.induce (B : Set V)).minSemidegree : ℝ) ∧
      (1 - ε) * (A.card : ℝ) * (B.card : ℝ) ≤ (D.arcCountBetween A B : ℝ) := by rfl

/-- The three parts of an `ε`-good partition have total cardinality `Fintype.card V`. -/
theorem IsEpsGoodPartition.card_add_card_add_card {V : Type*} [Fintype V] {D : Digraph V} {ε : ℝ}
    {A B X : Finset V} (h : IsEpsGoodPartition D ε A B X) :
    A.card + B.card + X.card = Fintype.card V := by
  classical
  have hunion : A ∪ B ∪ X = Finset.univ := by
    rw [← Finset.coe_inj, Finset.coe_union, Finset.coe_union, Finset.coe_univ]; exact h.2.2.2.1
  have hdisjABX : Disjoint (A ∪ B) X := Finset.disjoint_union_left.mpr ⟨h.2.1, h.2.2.1⟩
  rw [← Finset.card_union_of_disjoint h.1, ← Finset.card_union_of_disjoint hdisjABX,
    hunion, Finset.card_univ]

/-- In an `ε`-good partition `(A, B, X)` of `D`, the exceptional part `X` has size at most
`ε * Fintype.card V`. -/
theorem IsEpsGoodPartition.card_X_le {V : Type*} [Fintype V] {D : Digraph V} {ε : ℝ}
    {A B X : Finset V} (h : IsEpsGoodPartition D ε A B X) :
    (X.card : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
  have hsum : (A.card : ℝ) + (B.card : ℝ) + (X.card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast h.card_add_card_add_card
  linarith [h.2.2.2.2.1, h.2.2.2.2.2.1]

/-- Weakening `ε₁ ≤ ε₂` preserves `Digraph.IsEpsGoodPartition`. -/
theorem IsEpsGoodPartition.mono {V : Type*} [Fintype V] {D : Digraph V} {ε₁ ε₂ : ℝ}
    {A B X : Finset V} (h : IsEpsGoodPartition D ε₁ A B X) (hε : ε₁ ≤ ε₂) :
    IsEpsGoodPartition D ε₂ A B X := by
  obtain ⟨hAB, hAX, hBX, hunion, hA, hB, hdegA, hdegB, harc⟩ := h
  have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hAB_nn : (0 : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by positivity
  refine ⟨hAB, hAX, hBX, hunion, by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right (show 1 - ε₂ ≤ 1 - ε₁ by linarith) hAB_nn
  linarith

/-- Reversing all arcs of `D` and swapping `A` and `B` preserves `Digraph.IsEpsGoodPartition`. -/
theorem IsEpsGoodPartition.reverse {V : Type*} [Fintype V] {D : Digraph V} {ε : ℝ}
    {A B X : Finset V} (h : IsEpsGoodPartition D ε A B X) :
    IsEpsGoodPartition D.reverse ε B A X := by
  obtain ⟨hAB, hAX, hBX, hunion, hA, hB, hdegA, hdegB, harc⟩ := h
  refine ⟨hAB.symm, hBX, hAX, by rwa [Set.union_comm (B : Set V) (A : Set V)], hB, hA, ?_, ?_, ?_⟩
  · simpa only [← reverse_induce, minSemidegree_reverse] using hdegB
  · simpa only [← reverse_induce, minSemidegree_reverse] using hdegA
  · rw [arcCountBetween_reverse]; linarith

/-- In a tournament `D` with an `ε`-good partition `(A, B, X)`, the number of backward arcs
`D.arcCountBetween B A` is at most `ε * A.card * B.card`. -/
theorem IsEpsGoodPartition.arcCountBetween_symm_le {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {ε : ℝ} {A B X : Finset V} (h : IsEpsGoodPartition D ε A B X) :
    (D.arcCountBetween B A : ℝ) ≤ ε * (A.card : ℝ) * (B.card : ℝ) := by
  have htot : (D.arcCountBetween A B : ℝ) + (D.arcCountBetween B A : ℝ) =
      (A.card : ℝ) * (B.card : ℝ) := by exact_mod_cast hD.arcCountBetween_add_symm_eq_mul h.1
  linarith [h.2.2.2.2.2.2.2.2]

/-- A vertex `v` is a `k`-connector from `B` to `A` in `D` if `v` has at least `k` out-neighbors
in `A` and at least `k` in-neighbors in `B`. -/
def IsConnector {V : Type*} (D : Digraph V) (A B : Finset V) (k : ℕ) (v : V) : Prop :=
  k ≤ (D.outNeighborSet v ∩ (A : Set V)).ncard ∧ k ≤ (D.inNeighborSet v ∩ (B : Set V)).ncard

/-- Definitional unfolding of `Digraph.IsConnector`. -/
lemma isConnector_def {V : Type*} (D : Digraph V) (A B : Finset V) (k : ℕ) (v : V) :
    IsConnector D A B k v =
      (k ≤ (D.outNeighborSet v ∩ (A : Set V)).ncard ∧
        k ≤ (D.inNeighborSet v ∩ (B : Set V)).ncard) := by rfl

/-- Logical characterization of `Digraph.IsConnector`. -/
@[simp, grind =]
theorem isConnector_iff {V : Type*} {D : Digraph V} {A B : Finset V} {k : ℕ} {v : V} :
    IsConnector D A B k v ↔
      k ≤ (D.outNeighborSet v ∩ (A : Set V)).ncard ∧
        k ≤ (D.inNeighborSet v ∩ (B : Set V)).ncard := by rfl

/-- Lowering the degree threshold `k₁ ≤ k₂` preserves `Digraph.IsConnector`. -/
theorem IsConnector.mono {V : Type*} {D : Digraph V} {A B : Finset V} {k₁ k₂ : ℕ} {v : V}
    (h : IsConnector D A B k₂ v) (hk : k₁ ≤ k₂) : IsConnector D A B k₁ v :=
  ⟨hk.trans h.1, hk.trans h.2⟩

/-- Reversing all arcs of `D` and swapping `A` and `B` preserves `Digraph.IsConnector`. -/
theorem IsConnector.reverse {V : Type*} {D : Digraph V} {A B : Finset V} {k : ℕ} {v : V}
    (h : IsConnector D A B k v) : IsConnector D.reverse B A k v := by
  rw [isConnector_iff, outNeighborSet_reverse, inNeighborSet_reverse]; exact ⟨h.2, h.1⟩

/-- A digraph `D` has an arc matching of size at least `k` directed from `B` to `A` if there exist
at least `k` arcs `(b, a)` of `D` with `b ∈ B`, `a ∈ A`, and pairwise distinct tails and heads. -/
def HasArcMatchingBetween {V : Type*} (D : Digraph V) (B A : Finset V) (k : ℕ) : Prop :=
  ∃ M : Finset (V × V), k ≤ M.card ∧ (∀ e ∈ M, e.1 ∈ B ∧ e.2 ∈ A ∧ D.Adj e.1 e.2) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)

/-- Definitional unfolding of `Digraph.HasArcMatchingBetween`. -/
lemma hasArcMatchingBetween_def {V : Type*} (D : Digraph V) (B A : Finset V) (k : ℕ) :
    HasArcMatchingBetween D B A k =
      (∃ M : Finset (V × V), k ≤ M.card ∧ (∀ e ∈ M, e.1 ∈ B ∧ e.2 ∈ A ∧ D.Adj e.1 e.2) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)) := by rfl

/-- Logical characterization of `Digraph.HasArcMatchingBetween`. -/
@[simp, grind =]
theorem hasArcMatchingBetween_iff {V : Type*} {D : Digraph V} {B A : Finset V} {k : ℕ} :
    HasArcMatchingBetween D B A k ↔
      ∃ M : Finset (V × V), k ≤ M.card ∧ (∀ e ∈ M, e.1 ∈ B ∧ e.2 ∈ A ∧ D.Adj e.1 e.2) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) := by rfl

/-- Every digraph admits the empty arc matching of size `0` between any `B` and `A`. -/
theorem HasArcMatchingBetween.zero {V : Type*} (D : Digraph V) (B A : Finset V) :
    HasArcMatchingBetween D B A 0 :=
  ⟨∅, Nat.zero_le _, by simp, by simp⟩

/-- Lowering the size threshold `k₁ ≤ k₂` preserves `Digraph.HasArcMatchingBetween`. -/
theorem HasArcMatchingBetween.mono {V : Type*} {D : Digraph V} {B A : Finset V} {k₁ k₂ : ℕ}
    (h : HasArcMatchingBetween D B A k₂) (hk : k₁ ≤ k₂) : HasArcMatchingBetween D B A k₁ :=
  let ⟨M, hcard, hsub, hpair⟩ := h; ⟨M, hk.trans hcard, hsub, hpair⟩

/-- Reversing all arcs of `D` swaps the source and target parts of `Digraph.HasArcMatchingBetween`.
-/
theorem HasArcMatchingBetween.reverse {V : Type*} {D : Digraph V} {B A : Finset V} {k : ℕ}
    (h : HasArcMatchingBetween D B A k) : HasArcMatchingBetween D.reverse A B k := by
  classical
  obtain ⟨M, hcard, hsub, hpair⟩ := h
  refine ⟨M.image Prod.swap, by rwa [Finset.card_image_of_injective M Prod.swap_injective],
    fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hfB, hfA, hadj⟩ := hsub f hf; exact ⟨hfA, hfB, hadj⟩
  · obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp he₂
    have hne' : f₁ ≠ f₂ := fun hEq ↦ hne (congrArg Prod.swap hEq)
    exact ⟨(hpair f₁ hf₁ f₂ hf₂ hne').2, (hpair f₁ hf₁ f₂ hf₂ hne').1⟩

/-- **König bipartite degree-sum bound**: if `B` and `A` are disjoint finite vertex sets such that
`D` contains no arc matching of size `k` directed from `B` to `A`, every `b ∈ B` has at most `d`
out-neighbors in `A`, and every `a ∈ A` has at most `d` in-neighbors in `B`, then
`D.arcCountBetween B A ≤ k * d`. -/
theorem arcCountBetween_le_of_not_hasArcMatchingBetween {V : Type*} {D : Digraph V}
    {B A : Finset V} {k d : ℕ} (hdisj : Disjoint B A)
    (hmatch : ¬ HasArcMatchingBetween D B A k)
    (hout : ∀ b ∈ B, (D.outNeighborSet b ∩ (A : Set V)).ncard ≤ d)
    (hin : ∀ a ∈ A, (D.inNeighborSet a ∩ (B : Set V)).ncard ≤ d) :
    D.arcCountBetween B A ≤ k * d := by
  classical
  let arcFinset : Finset (V × V) := (B ×ˢ A).filter fun e ↦ D.Adj e.1 e.2
  let G : Graph V (V × V) :=
    { vertexSet := ((B ∪ A : Finset V) : Set V)
      edgeSet := (arcFinset : Set (V × V))
      IsLink := fun e x y ↦ e ∈ arcFinset ∧ ((e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x))
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ ⟨h.1, h.2.symm⟩⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h1 h2 ↦ by grind
      edge_mem_iff_exists_isLink := fun e ↦
        ⟨fun he ↦ ⟨e.1, e.2, he, .inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, h⟩ ↦ h.1⟩
      left_mem_of_isLink := fun e x y h ↦ by
        have heBA := Finset.mem_product.mp (Finset.mem_filter.mp h.1).1
        rcases h.2 with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Finset.mem_coe.mpr (Finset.mem_union_left A heBA.1)
        · exact Finset.mem_coe.mpr (Finset.mem_union_right B heBA.2) }
  let L : Finset V(G) := B.attach.map
    ⟨fun b ↦ ⟨b.1, Finset.mem_coe.mpr (Finset.mem_union_left A b.2)⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let R : Finset V(G) := A.attach.map
    ⟨fun a ↦ ⟨a.1, Finset.mem_coe.mpr (Finset.mem_union_right B a.2)⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hmemL : ∀ v : V(G), v ∈ L ↔ v.1 ∈ B := fun v ↦ by
    simp only [L, Finset.mem_map, Finset.mem_attach, true_and]
    exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ b.2, fun hvB ↦ ⟨⟨v.1, hvB⟩, rfl⟩⟩
  have hmemR : ∀ v : V(G), v ∈ R ↔ v.1 ∈ A := fun v ↦ by
    simp only [R, Finset.mem_map, Finset.mem_attach, true_and]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hvA ↦ ⟨⟨v.1, hvA⟩, rfl⟩⟩
  have hLR : G.IsBipartition L R := by
    refine ⟨Finset.disjoint_left.mpr fun v hvL hvR ↦
        Finset.disjoint_left.mp hdisj ((hmemL v).mp hvL) ((hmemR v).mp hvR),
      fun v ↦ (Finset.mem_union.mp (Finset.mem_coe.mp v.2)).imp (hmemL v).mpr (hmemR v).mpr,
      fun {e x y} he ↦ ?_⟩
    have heBA := Finset.mem_product.mp (Finset.mem_filter.mp he.1).1
    rcases he.2 with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact .inl ⟨(hmemL x).mpr (hx ▸ heBA.1), (hmemR y).mpr (hy ▸ heBA.2)⟩
    · exact .inr ⟨(hmemR x).mpr (hx ▸ heBA.2), (hmemL y).mpr (hy ▸ heBA.1)⟩
  obtain ⟨x, C, hx, hC, hsum⟩ := hLR.exists_isCapacitatedMatching_isVertexCover_sum_eq (fun _ ↦ 1)
  let M₀ : Finset E(G) := Finset.univ.filter fun e ↦ x e ≠ 0
  have hM₀_match : G.IsMatching (M₀ : Set E(G)) := hx.supportFinset_isMatching hLR.loopless
  have hM₀_card : M₀.card = C.card := by
    have h1 := hx.sum_eq_card_support
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one] at h1; exact h1.symm
  let M : Finset (V × V) := M₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hC_lt : C.card < k := by
    by_contra hge
    refine hmatch ⟨M, by rw [Finset.card_map, hM₀_card]; omega, fun e he ↦ ?_,
      fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he
      obtain ⟨heBA, hadj⟩ := Finset.mem_filter.mp e'.2
      exact ⟨(Finset.mem_product.mp heBA).1, (Finset.mem_product.mp heBA).2, hadj⟩
    · obtain ⟨e₁', he₁', rfl⟩ := Finset.mem_map.mp he₁
      obtain ⟨e₂', he₂', rfl⟩ := Finset.mem_map.mp he₂
      have hne' : e₁' ≠ e₂' := fun hEq ↦ hne (congrArg Subtype.val hEq)
      have hlink₁ : G.IsLink e₁'.1 e₁'.1.1 e₁'.1.2 := ⟨e₁'.2, .inl ⟨rfl, rfl⟩⟩
      have hlink₂ : G.IsLink e₂'.1 e₂'.1.1 e₂'.1.2 := ⟨e₂'.2, .inl ⟨rfl, rfl⟩⟩
      exact ⟨fun h1 ↦ hne' (hM₀_match.eq_of_inc he₁' he₂' hlink₁.inc_left (h1 ▸ hlink₂.inc_left)),
        fun h2 ↦ hne' (hM₀_match.eq_of_inc he₁' he₂' hlink₁.inc_right (h2 ▸ hlink₂.inc_right))⟩
  let C' : Finset V := C.map ⟨Subtype.val, Subtype.val_injective⟩
  have hsub_arcs : arcFinset ⊆ (((C' ∩ B) ×ˢ A).filter fun e ↦ D.Adj e.1 e.2) ∪
      ((B ×ˢ (C' ∩ A)).filter fun e ↦ D.Adj e.1 e.2) := fun e he ↦ by
    obtain ⟨heBA, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨heB, heA⟩ := Finset.mem_product.mp heBA
    let uB : V(G) := ⟨e.1, Finset.mem_coe.mpr (Finset.mem_union_left A heB)⟩
    let vA : V(G) := ⟨e.2, Finset.mem_coe.mpr (Finset.mem_union_right B heA)⟩
    have hlink : G.IsLink e uB.1 vA.1 := ⟨he, .inl ⟨rfl, rfl⟩⟩
    rcases Graph.isVertexCover_def.mp hC hlink with huC | hvC
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨uB, huC, rfl⟩, heB⟩,
          heA⟩, hadj⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨heB, Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨vA, hvC, rfl⟩,
          heA⟩⟩, hadj⟩)
  have hB_bound : D.arcCountBetween (C' ∩ B) A ≤ (C' ∩ B).card * d := by
    rw [arcCountBetween_eq_sum_outNeighbor]
    exact (Finset.sum_le_sum fun b hb ↦ hout b (Finset.mem_inter.mp hb).2).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
  have hA_bound : D.arcCountBetween B (C' ∩ A) ≤ (C' ∩ A).card * d := by
    rw [arcCountBetween_eq_sum_inNeighbor]
    exact (Finset.sum_le_sum fun a ha ↦ hin a (Finset.mem_inter.mp ha).2).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
  have hcardC : (C' ∩ B).card + (C' ∩ A).card ≤ k := by
    rw [← Finset.card_union_of_disjoint
      (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)]
    exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
      Finset.inter_subset_left)).trans ((Finset.card_map _).le.trans hC_lt.le)
  have hcov_card : D.arcCountBetween B A ≤
      D.arcCountBetween (C' ∩ B) A + D.arcCountBetween B (C' ∩ A) := by
    rw [D.arcCountBetween_eq_card_filter B A, D.arcCountBetween_eq_card_filter,
      D.arcCountBetween_eq_card_filter]
    exact (Finset.card_le_card hsub_arcs).trans (Finset.card_union_le _ _)
  exact hcov_card.trans ((Nat.add_le_add hB_bound hA_bound).trans
    ((Nat.add_mul _ _ _).symm.le.trans (Nat.mul_le_mul_right d hcardC)))

/-- First bad event on a sampled vertex set `S : Set V`: at least one fifth of `S` lies in `X`,
`(S.ncard : ℝ) / 5 ≤ ((S ∩ X).ncard : ℝ)`. -/
def badEvent1 {V : Type*} (X : Finset V) (S : Set V) : Prop :=
  (S.ncard : ℝ) / 5 ≤ ((S ∩ (X : Set V)).ncard : ℝ)

/-- Definitional unfolding of `Digraph.badEvent1`. -/
lemma badEvent1_def {V : Type*} (X : Finset V) (S : Set V) :
    badEvent1 X S = ((S.ncard : ℝ) / 5 ≤ ((S ∩ (X : Set V)).ncard : ℝ)) := by rfl

/-- Logical characterization of `Digraph.badEvent1`. -/
@[simp, grind =]
theorem badEvent1_iff {V : Type*} {X : Finset V} {S : Set V} :
    badEvent1 X S ↔ (S.ncard : ℝ) / 5 ≤ ((S ∩ (X : Set V)).ncard : ℝ) := by rfl

/-- Second bad event on a sampled vertex set `S : Set V`: the induced minimum semidegree fails
`δ^0(D[A ∩ S]) ≥ (3 / 10) |A ∩ S|`, `δ^0(D[B ∩ S]) ≥ (3 / 10) |B ∩ S|`, or
`δ^0(D[S]) ≥ |S| / 5`. -/
def badEvent2 {V : Type*} [Finite V] (D : Digraph V) (A B : Finset V) (S : Set V) : Prop :=
  (induceMinSemidegree D ((A : Set V) ∩ S) : ℝ) < (3 / 10 : ℝ) * (((A : Set V) ∩ S).ncard : ℝ) ∨
    (induceMinSemidegree D ((B : Set V) ∩ S) : ℝ) < (3 / 10 : ℝ) * (((B : Set V) ∩ S).ncard : ℝ) ∨
    (induceMinSemidegree D S : ℝ) < (S.ncard : ℝ) / 5

/-- Definitional unfolding of `Digraph.badEvent2`. -/
lemma badEvent2_def {V : Type*} [Finite V] (D : Digraph V) (A B : Finset V) (S : Set V) :
    badEvent2 D A B S = ((induceMinSemidegree D ((A : Set V) ∩ S) : ℝ) <
        (3 / 10 : ℝ) * (((A : Set V) ∩ S).ncard : ℝ) ∨
      (induceMinSemidegree D ((B : Set V) ∩ S) : ℝ) <
        (3 / 10 : ℝ) * (((B : Set V) ∩ S).ncard : ℝ) ∨
      (induceMinSemidegree D S : ℝ) < (S.ncard : ℝ) / 5) := by rfl

/-- Logical characterization of `Digraph.badEvent2`. -/
@[simp, grind =]
theorem badEvent2_iff {V : Type*} [Finite V] {D : Digraph V} {A B : Finset V} {S : Set V} :
    badEvent2 D A B S ↔ (induceMinSemidegree D ((A : Set V) ∩ S) : ℝ) <
        (3 / 10 : ℝ) * (((A : Set V) ∩ S).ncard : ℝ) ∨
      (induceMinSemidegree D ((B : Set V) ∩ S) : ℝ) <
        (3 / 10 : ℝ) * (((B : Set V) ∩ S).ncard : ℝ) ∨
      (induceMinSemidegree D S : ℝ) < (S.ncard : ℝ) / 5 := by rfl

/-- Third bad event on a sampled vertex set `S : Set V`: `D.induce S` has no directed walk from
`A ∩ S` to `B ∩ S`. -/
def badEvent3 {V : Type*} (D : Digraph V) (A B : Finset V) (S : Set V) : Prop :=
  ¬ ∃ (a b : S), a.1 ∈ A ∧ b.1 ∈ B ∧ Relation.ReflTransGen (D.induce S).Adj a b

/-- Definitional unfolding of `Digraph.badEvent3`. -/
lemma badEvent3_def {V : Type*} (D : Digraph V) (A B : Finset V) (S : Set V) :
    badEvent3 D A B S =
      ¬ ∃ (a b : S), a.1 ∈ A ∧ b.1 ∈ B ∧ Relation.ReflTransGen (D.induce S).Adj a b := by rfl

/-- Logical characterization of `Digraph.badEvent3`. -/
@[simp, grind =]
theorem badEvent3_iff {V : Type*} {D : Digraph V} {A B : Finset V} {S : Set V} :
    badEvent3 D A B S ↔
      ¬ ∃ (a b : S), a.1 ∈ A ∧ b.1 ∈ B ∧ Relation.ReflTransGen (D.induce S).Adj a b := by rfl

/-- Fourth bad event on a sampled vertex set `S : Set V`: `D.induce S` has no directed walk from
`B ∩ S` to `A ∩ S`. -/
def badEvent4 {V : Type*} (D : Digraph V) (A B : Finset V) (S : Set V) : Prop :=
  ¬ ∃ (b a : S), b.1 ∈ B ∧ a.1 ∈ A ∧ Relation.ReflTransGen (D.induce S).Adj b a

/-- Definitional unfolding of `Digraph.badEvent4`. -/
lemma badEvent4_def {V : Type*} (D : Digraph V) (A B : Finset V) (S : Set V) :
    badEvent4 D A B S =
      ¬ ∃ (b a : S), b.1 ∈ B ∧ a.1 ∈ A ∧ Relation.ReflTransGen (D.induce S).Adj b a := by rfl

/-- Logical characterization of `Digraph.badEvent4`. -/
@[simp, grind =]
theorem badEvent4_iff {V : Type*} {D : Digraph V} {A B : Finset V} {S : Set V} :
    badEvent4 D A B S ↔
      ¬ ∃ (b a : S), b.1 ∈ B ∧ a.1 ∈ A ∧ Relation.ReflTransGen (D.induce S).Adj b a := by rfl

private lemma list_split_first_mem {α : Type*} {w : α} :
    ∀ {L : List α}, w ∈ L → ∃ L₁ L₂ : List α, L = L₁ ++ w :: L₂ ∧ w ∉ L₁
  | [], hw => nomatch hw
  | a :: t, hw => by
    classical
    if haw : a = w then exact haw ▸ ⟨[], t, rfl, by simp⟩
    else
      obtain ⟨L₁, L₂, hEq, hwL₁⟩ :=
        list_split_first_mem ((List.mem_cons.mp hw).resolve_left (Ne.symm haw))
      exact ⟨a :: L₁, L₂, by rw [hEq]; rfl, by simp [Ne.symm haw, hwL₁]⟩

private lemma prefix_isDirectedPathFromTo {W : Type*} {E : Digraph W} {P L₁ L₂ : List W}
    {u v w : W} (hP : E.IsDirectedPathFromTo P u v) (hEq : P = L₁ ++ w :: L₂) :
    E.IsDirectedPathFromTo (L₁ ++ [w]) u w := by
  have hsub : List.Sublist (L₁ ++ [w]) P := by
    rw [hEq]; exact (List.Sublist.refl L₁).append (List.Sublist.cons_cons w (List.nil_sublist L₂))
  have hpref : L₁ ++ [w] <+: P := ⟨L₂, by rw [hEq]; simp [List.append_assoc]⟩
  have hhead : (L₁ ++ [w]).head? = some u := by
    cases L₁ <;> { have h := hP.2.1; rw [hEq] at h; simpa using h }
  exact ⟨⟨by simp, hP.1.nodup.sublist hsub, hP.1.isChain.prefix hpref⟩,
    hhead, List.getLast?_concat⟩

private lemma reflTransGen_of_isChain_head_getLast {W : Type*} {E : Digraph W} :
    ∀ {P : List W} {u v : W}, P.IsChain E.Adj → P.head? = some u → P.getLast? = some v →
      Relation.ReflTransGen E.Adj u v
  | [], _, _, _, hu, _ => by simp at hu
  | [x], u, v, _, hu, hv => by
    obtain rfl : x = u := by simpa using hu
    obtain rfl : x = v := by simpa using hv
    exact .refl
  | x :: y :: rest, u, v, hchain, hu, hv => by
    obtain rfl : x = u := by simpa using hu
    obtain ⟨hxy, hrest⟩ := List.isChain_cons_cons.mp hchain
    exact .head hxy (reflTransGen_of_isChain_head_getLast hrest rfl (by simpa using hv))

/-- Reflexive-transitive reachability `ReflTransGen D.Adj u v` holds if and only if there exists a
simple directed path `P` from `u` to `v` in `D`. -/
theorem reflTransGen_iff_exists_isDirectedPathFromTo {W : Type*} {E : Digraph W} {u v : W} :
    Relation.ReflTransGen E.Adj u v ↔ ∃ P : List W, E.IsDirectedPathFromTo P u v := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨P, hP⟩ ↦ reflTransGen_of_isChain_head_getLast hP.1.isChain hP.2.1 hP.2.2⟩
  induction h with
  | refl => exact ⟨[u], isDirectedPath_singleton E u, rfl, rfl⟩
  | @tail x y _ hxy ih =>
    obtain ⟨P, hP⟩ := ih
    if hy : y ∈ P then
      obtain ⟨L₁, _, hEq, _⟩ := list_split_first_mem hy
      exact ⟨L₁ ++ [y], prefix_isDirectedPathFromTo hP hEq⟩
    else
      have hxy_ne : x ≠ y := fun hEq ↦ hy (hEq ▸ List.mem_of_getLast? hP.2.2)
      have hpair : E.IsDirectedPathFromTo [x, y] x y :=
        ⟨⟨by simp, List.nodup_cons.mpr ⟨by simp [hxy_ne], List.nodup_singleton y⟩,
          List.isChain_cons_cons.mpr ⟨hxy, List.isChain_singleton y⟩⟩, rfl, rfl⟩
      exact ⟨P ++ [y], hP.append_tail hpair (by simp [hy])⟩

/-- `Digraph.badEvent3` holds if and only if no simple directed path in `D.induce S` starts in
`A ∩ S` and ends in `B ∩ S`. -/
theorem badEvent3_iff_not_exists_isDirectedPathFromTo {V : Type*} {D : Digraph V} {A B : Finset V}
    {S : Set V} :
    badEvent3 D A B S ↔
      ¬ ∃ (a b : S) (P : List S), a.1 ∈ A ∧ b.1 ∈ B ∧
        (D.induce S).IsDirectedPathFromTo P a b := by
  rw [badEvent3_iff]
  exact not_congr ⟨fun ⟨a, b, ha, hb, hr⟩ ↦
      let ⟨P, hP⟩ := reflTransGen_iff_exists_isDirectedPathFromTo.mp hr; ⟨a, b, P, ha, hb, hP⟩,
    fun ⟨a, b, P, ha, hb, hP⟩ ↦
      ⟨a, b, ha, hb, reflTransGen_iff_exists_isDirectedPathFromTo.mpr ⟨P, hP⟩⟩⟩

/-- `Digraph.badEvent4` on `(A, B)` is equivalent to `Digraph.badEvent3` with `B` and `A` swapped.
-/
theorem badEvent4_iff_badEvent3 {V : Type*} {D : Digraph V} {A B : Finset V} {S : Set V} :
    badEvent4 D A B S ↔ badEvent3 D B A S := by rfl

/-- `Digraph.badEvent4` holds if and only if no simple directed path in `D.induce S` starts in
`B ∩ S` and ends in `A ∩ S`. -/
theorem badEvent4_iff_not_exists_isDirectedPathFromTo {V : Type*} {D : Digraph V} {A B : Finset V}
    {S : Set V} :
    badEvent4 D A B S ↔
      ¬ ∃ (b a : S) (P : List S), b.1 ∈ B ∧ a.1 ∈ A ∧
        (D.induce S).IsDirectedPathFromTo P b a :=
  badEvent4_iff_badEvent3.trans badEvent3_iff_not_exists_isDirectedPathFromTo

/-- `Digraph.badEvent4` in `D` is equivalent to `Digraph.badEvent3` in `D.reverse`. -/
theorem badEvent4_iff_reverse_badEvent3 {V : Type*} {D : Digraph V} {A B : Finset V} {S : Set V} :
    badEvent4 D A B S ↔ badEvent3 D.reverse A B S := by
  rw [badEvent4_iff, badEvent3_iff]
  exact not_congr ⟨fun ⟨b, a, hb, ha, h⟩ ↦
      ⟨a, b, ha, hb, by rwa [← reverse_induce, reflTransGen_reverse_iff]⟩,
    fun ⟨a, b, ha, hb, h⟩ ↦
      ⟨b, a, hb, ha, by rwa [← reverse_induce, reflTransGen_reverse_iff] at h⟩⟩

end PartitionsConnectorsAndEvents

/-! ### 4. Set-Bernoulli Finite-Subset Probability Bounds -/

section SetBernoulliBounds

open MeasureTheory unitInterval
open scoped ENNReal Finset

/-- Every event `E : Set (Set V)` on a finite vertex type `V` is measurable in `Set V`. -/
theorem measurableSet_set_of_finite {V : Type*} [Finite V] (E : Set (Set V)) : MeasurableSet E :=
  (Set.toFinite E).measurableSet

/-- Under the uniform subset measure `setBer(Set.univ, 1 / 2)` on a finite type `V`, the real
probability of any event `E : Set (Set V)` equals `(E.ncard : ℝ) / 2 ^ Fintype.card V`. -/
theorem setBernoulli_real_univ_half {V : Type*} [Fintype V] (E : Set (Set V)) :
    (setBer((Set.univ : Set V), ⟨1 / 2, by norm_num⟩)).real E =
      (E.ncard : ℝ) / (2 : ℝ) ^ Fintype.card V := by
  have hfin : E.Finite := Set.toFinite E
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have hrewrite : E = ⋃ s ∈ hfin.toFinset, ({s} : Set (Set V)) := by ext s; simp [hfin.mem_toFinset]
  conv_lhs => rw [hrewrite]
  rw [measureReal_biUnion_finset (by intro x _ y _ hxy; exact Set.disjoint_singleton.mpr hxy)
    (fun s _ ↦ measurableSet_set_of_finite {s})]
  have hsingle : ∀ s ∈ hfin.toFinset,
      (setBer((Set.univ : Set V), p)).real {s} = ((2 : ℝ) ^ Fintype.card V)⁻¹ := fun s _ ↦ by
    rw [setBernoulli_real_singleton p (Set.subset_univ s) Set.finite_univ]
    have hp1 : (p : ℝ) = (2 : ℝ)⁻¹ := by norm_num [p]
    have hp2 : (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
    have hcard : s.ncard + ((Set.univ : Set V) \ s).ncard = Fintype.card V := by
      rw [Set.ncard_sdiff' (Set.subset_univ s) Set.finite_univ, Set.ncard_univ,
        Nat.card_eq_fintype_card]
      have hle := Set.ncard_le_ncard (Set.subset_univ s) Set.finite_univ
      rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hle; omega
    rw [hp1, hp2, ← pow_add, hcard, inv_pow]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card E hfin, div_eq_mul_inv]

/-- `Finset`-indexed `Set.ncard` form of `ProbabilityTheory.setBernoulli_real_univ_half`. -/
theorem setBernoulli_real_univ_half_ncard_finset {V : Type*} [Fintype V] (E : Set (Set V)) :
    (setBer((Set.univ : Set V), ⟨1 / 2, by norm_num⟩)).real E =
      (({S : Finset V | (S : Set V) ∈ E} : Set (Finset V)).ncard : ℝ) /
        (2 : ℝ) ^ Fintype.card V := by
  classical
  have himg : (fun S : Finset V ↦ (S : Set V)) ''
      ({S : Finset V | (S : Set V) ∈ E} : Set (Finset V)) = E := by
    ext s; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨S, hS, hEq⟩ ↦ hEq ▸ hS, fun hs ↦ ⟨s.toFinset, by simpa using hs, by simp⟩⟩
  have hcard : E.ncard = ({S : Finset V | (S : Set V) ∈ E} : Set (Finset V)).ncard := by
    conv_lhs => rw [← himg]; exact Set.ncard_image_of_injective _ Finset.coe_injective
  rw [setBernoulli_real_univ_half, hcard]

/-- `Finset.filter` cardinality form of `ProbabilityTheory.setBernoulli_real_univ_half`. -/
theorem setBernoulli_real_univ_half_card_filter {V : Type*} [Fintype V] (E : Set (Set V))
    [DecidablePred fun S : Finset V ↦ (S : Set V) ∈ E] :
    (setBer((Set.univ : Set V), ⟨1 / 2, by norm_num⟩)).real E =
      ((Finset.univ.filter fun S : Finset V ↦ (S : Set V) ∈ E).card : ℝ) /
        (2 : ℝ) ^ Fintype.card V := by
  rw [setBernoulli_real_univ_half_ncard_finset]; congr 2
  rw [← Set.ncard_coe_finset]; congr 1; ext S; simp

private lemma setBernoulli_real_forall_not_mem_of_matching {V : Type*} (p : unitInterval)
    {B A : Finset V} (hdisj : Disjoint B A) :
    ∀ (M : Finset (V × V)), (∀ e ∈ M, e.1 ∈ B ∧ e.2 ∈ A) →
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) →
      (setBer((Set.univ : Set V), p)).real {S : Set V | ∀ e ∈ M, ¬ (e.1 ∈ S ∧ e.2 ∈ S)} =
        (1 - (p : ℝ) ^ 2) ^ M.card := by
  classical
  intro M; induction M using Finset.cons_induction with
  | empty =>
    intro _ _; rw [show {S : Set V | ∀ e ∈ (∅ : Finset (V × V)), ¬ (e.1 ∈ S ∧ e.2 ∈ S)} = Set.univ
      by ext S; simp, Finset.card_empty, pow_zero, probReal_univ]
  | cons e₀ M' he₀ ih =>
    intro hsub hpair
    have he₀BA : e₀.1 ∈ B ∧ e₀.2 ∈ A := hsub e₀ (Finset.mem_cons_self e₀ M')
    have hsub' : ∀ e ∈ M', e.1 ∈ B ∧ e.2 ∈ A := fun e he ↦ hsub e (Finset.mem_cons_of_mem he)
    have hpair' : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 :=
      fun e₁ h₁ e₂ h₂ hne ↦ hpair e₁ (Finset.mem_cons_of_mem h₁) e₂ (Finset.mem_cons_of_mem h₂) hne
    let pair₀ : Finset V := {e₀.1, e₀.2}
    let v₁ : Set V := (pair₀ : Set V)
    let U₁ : Set (Set V) := ({S : Set V | (pair₀ : Set V) ⊆ S})ᶜ
    let U₂ : Set (Set V) := {S : Set V | ∀ e ∈ M', ¬ (e.1 ∈ S ∧ e.2 ∈ S)}
    have hm₂ : MeasurableSet U₂ := by
      rw [show U₂ = ⋂ e ∈ M', ({S : Set V | (({e.1, e.2} : Finset V) : Set V) ⊆ S})ᶜ by
        ext S; simp [U₂, Set.subset_def]]
      exact M'.measurableSet_biInter fun e _ ↦ (measurableSet_subset_finset _).compl
    have hpre₁ : (fun S : Set V ↦ S ∩ v₁) ⁻¹' U₁ = U₁ := by
      ext S; simp [U₁, v₁, pair₀, Set.subset_def]
    have hdisj_M' : ∀ e ∈ M', e.1 ∈ v₁ᶜ ∧ e.2 ∈ v₁ᶜ := fun e he ↦ by
      have hp := hpair e₀ (Finset.mem_cons_self e₀ M') e (Finset.mem_cons_of_mem he)
        (fun hEq ↦ he₀ (hEq ▸ he))
      have heBA := hsub' e he
      have h12 : e.1 ≠ e₀.2 := fun hEq ↦ Finset.disjoint_left.mp hdisj heBA.1 (hEq ▸ he₀BA.2)
      have h21 : e.2 ≠ e₀.1 := fun hEq ↦ Finset.disjoint_left.mp hdisj he₀BA.1 (hEq.symm ▸ heBA.2)
      simp [v₁, pair₀, hp.1.symm, hp.2.symm, h12, h21]
    have hpre₂ : (fun S : Set V ↦ S ∩ v₁ᶜ) ⁻¹' U₂ = U₂ := by
      ext S; simp only [Set.mem_preimage, U₂, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact forall₂_congr fun e he ↦ not_congr
        ⟨fun h ↦ ⟨h.1.1, h.2.1⟩, fun h ↦ ⟨⟨h.1, (hdisj_M' e he).1⟩, ⟨h.2, (hdisj_M' e he).2⟩⟩⟩
    have hsplit : {S : Set V | ∀ e ∈ Finset.cons e₀ M' he₀, ¬ (e.1 ∈ S ∧ e.2 ∈ S)} =
        ((fun S : Set V ↦ S ∩ v₁) ⁻¹' U₁) ∩ ((fun S : Set V ↦ S ∩ v₁ᶜ) ⁻¹' U₂) := by
      rw [hpre₁, hpre₂]; ext S; simp [U₁, U₂, pair₀, Set.subset_def]
    have hind := indepFun_inter_setBernoulli (Set.univ : Set V) p (disjoint_compl_right (a := v₁))
    have hmul : (setBer((Set.univ : Set V), p)).real
        (((fun S : Set V ↦ S ∩ v₁) ⁻¹' U₁) ∩ ((fun S : Set V ↦ S ∩ v₁ᶜ) ⁻¹' U₂)) =
        (setBer((Set.univ : Set V), p)).real U₁ * (setBer((Set.univ : Set V), p)).real U₂ := by
      rw [measureReal_def, hind.measure_inter_preimage_eq_mul U₁ U₂
        (measurableSet_subset_finset pair₀).compl hm₂, hpre₁, hpre₂, ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def]
    have hne₀ : e₀.1 ≠ e₀.2 := fun hEq ↦ Finset.disjoint_left.mp hdisj he₀BA.1 (hEq ▸ he₀BA.2)
    have hU₁_prob : (setBer((Set.univ : Set V), p)).real U₁ = 1 - (p : ℝ) ^ 2 := by
      rw [probReal_compl_eq_one_sub (measurableSet_subset_finset pair₀),
        setBernoulli_real_subset_finset p (Set.subset_univ _), Finset.card_pair hne₀]
    rw [hsplit, hmul, hU₁_prob, ih hsub' hpair', Finset.card_cons]; ring

/-- **Matching arc-avoidance bound**: if `B` and `A` are disjoint and `D` contains an arc matching
of size at least `k` from `B` to `A`, then the `setBer(Set.univ, p)` probability that no arc of `D`
from `B` to `A` has both endpoints in `S` is at most `(1 - p ^ 2) ^ k`. -/
theorem setBernoulli_real_not_adj_of_hasArcMatchingBetween {V : Type*} {D : Digraph V}
    (p : unitInterval) {B A : Finset V} {k : ℕ} (hdisj : Disjoint B A)
    (hM : HasArcMatchingBetween D B A k) :
    (setBer((Set.univ : Set V), p)).real
      {S : Set V | ∀ b ∈ B, ∀ a ∈ A, b ∈ S → a ∈ S → ¬ D.Adj b a} ≤ (1 - (p : ℝ) ^ 2) ^ k := by
  obtain ⟨M, hk, hsub, hpair⟩ := hM
  have hmono_set : {S : Set V | ∀ b ∈ B, ∀ a ∈ A, b ∈ S → a ∈ S → ¬ D.Adj b a} ⊆
      {S : Set V | ∀ e ∈ M, ¬ (e.1 ∈ S ∧ e.2 ∈ S)} := fun S hS e he ⟨he1, he2⟩ ↦
    let ⟨heB, heA, hadj⟩ := hsub e he; hS e.1 heB e.2 heA he1 he2 hadj
  have hprob_M := setBernoulli_real_forall_not_mem_of_matching p hdisj M
    (fun e he ↦ ⟨(hsub e he).1, (hsub e he).2.1⟩) hpair
  exact (measureReal_mono hmono_set (measure_ne_top _ _)).trans
    (hprob_M.le.trans (pow_le_pow_of_le_one (by nlinarith [p.2.1, p.2.2])
      (by nlinarith [sq_nonneg (p : ℝ)]) hk))

private lemma setBernoulli_real_not_adj_subset_aux {V : Type*} (D : Digraph V) (p : unitInterval)
    {B : Finset V} (m : ℕ) :
    ∀ (A' : Finset V), Disjoint A' B →
      (∀ a ∈ A', m ≤ (D.outNeighborSet a ∩ (B : Set V)).ncard) →
      (setBer((Set.univ : Set V), p)).real
        {S : Set V | ∀ a ∈ A', ∀ b ∈ B, a ∈ S → b ∈ S → ¬ D.Adj a b} ≤
          (1 - (p : ℝ)) ^ A'.card + (1 - (p : ℝ)) ^ m := by
  classical
  intro A'; induction A' using Finset.cons_induction with
  | empty =>
    intro _ _; rw [show {S : Set V | ∀ a ∈ (∅ : Finset V), ∀ b ∈ B, a ∈ S → b ∈ S → ¬ D.Adj a b} =
      Set.univ by ext S; simp, Finset.card_empty, pow_zero, probReal_univ]
    linarith [pow_nonneg (sub_nonneg.mpr p.2.2) m]
  | cons a₀ A'' ha₀ ih =>
    intro hdisj' hout'
    have ha₀_notB : a₀ ∉ B := Finset.disjoint_left.mp hdisj' (Finset.mem_cons_self a₀ A'')
    have hdisj'' : Disjoint A'' B := hdisj'.mono_left (Finset.subset_cons ha₀)
    have hout'' : ∀ a ∈ A'', m ≤ (D.outNeighborSet a ∩ (B : Set V)).ncard :=
      fun a ha ↦ hout' a (Finset.mem_cons_of_mem ha)
    let N₀ : Finset V := B.filter (D.Adj a₀)
    have hm_le_N₀ : m ≤ N₀.card := by
      rw [← Set.ncard_coe_finset N₀, show ((N₀ : Set V)) = D.outNeighborSet a₀ ∩ (B : Set V) by
        ext b; simp [N₀, and_comm]]
      exact hout' a₀ (Finset.mem_cons_self a₀ A'')
    let v₁ : Set V := ({a₀} : Set V)
    let v₂ : Set V := ((A'' ∪ B : Finset V) : Set V)
    have hv_disj : Disjoint v₁ v₂ := by
      rw [Set.disjoint_singleton_left, Finset.mem_coe, Finset.mem_union]
      exact not_or.mpr ⟨ha₀, ha₀_notB⟩
    let U₁ : Set (Set V) := {S : Set V | Disjoint (({a₀} : Finset V) : Set V) S}
    let U₂ : Set (Set V) := {S : Set V | ∀ a ∈ A'', ∀ b ∈ B, a ∈ S → b ∈ S → ¬ D.Adj a b}
    have hm₁ : MeasurableSet U₁ := measurableSet_disjoint_finset {a₀}
    have hm₂ : MeasurableSet U₂ := by
      rw [show U₂ = ⋂ a ∈ A'', ⋂ b ∈ B.filter (D.Adj a),
          ({S : Set V | (({a, b} : Finset V) : Set V) ⊆ S})ᶜ by
        ext S; simp only [U₂, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter,
          Set.mem_compl_iff, Set.subset_def, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton]
        exact forall₂_congr fun a _ ↦ ⟨fun h b ⟨hbB, hadj⟩ hsub ↦
            h b hbB (hsub a (.inl rfl)) (hsub b (.inr rfl)) hadj,
          fun h b hbB haS hbS hadj ↦ h b ⟨hbB, hadj⟩ fun x hx ↦
            hx.elim (fun hxa ↦ hxa ▸ haS) (fun hxb ↦ hxb ▸ hbS)⟩]
      exact A''.measurableSet_biInter fun a _ ↦
        (B.filter (D.Adj a)).measurableSet_biInter fun _ _ ↦ (measurableSet_subset_finset _).compl
    have hpre₁ : (fun S : Set V ↦ S ∩ v₁) ⁻¹' U₁ = U₁ := by ext S; simp [U₁, v₁]
    have hpre₂ : (fun S : Set V ↦ S ∩ v₂) ⁻¹' U₂ = U₂ := by
      ext S; simp only [Set.mem_preimage, U₂, Set.mem_ofPred_eq, Set.mem_inter_iff, v₂,
        Finset.mem_coe, Finset.mem_union]
      exact forall₂_congr fun a ha ↦ forall₂_congr fun b hb ↦ by simp [ha, hb]
    let W : Set (Set V) := {S : Set V | (({a₀} : Finset V) : Set V) ⊆ S ∧ Disjoint (N₀ : Set V) S}
    have hcover : {S : Set V | ∀ a ∈ Finset.cons a₀ A'' ha₀, ∀ b ∈ B, a ∈ S → b ∈ S → ¬ D.Adj a b}
        ⊆ (U₁ ∩ U₂) ∪ W := fun S hS ↦ by
      by_cases ha₀S : a₀ ∈ S
      · refine .inr ⟨by simpa using ha₀S, Set.disjoint_left.mpr fun b hbN₀ hbS ↦ ?_⟩
        obtain ⟨hbB, hadj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hbN₀)
        exact hS a₀ (Finset.mem_cons_self a₀ A'') b hbB ha₀S hbS hadj
      · exact .inl ⟨by simpa [U₁] using ha₀S, fun a ha b hb ↦ hS a (Finset.mem_cons_of_mem ha) b hb⟩
    have hind := indepFun_inter_setBernoulli (Set.univ : Set V) p hv_disj
    have hU₁₂_prob : (setBer((Set.univ : Set V), p)).real (U₁ ∩ U₂) =
        (1 - (p : ℝ)) * (setBer((Set.univ : Set V), p)).real U₂ := by
      have hmul : (setBer((Set.univ : Set V), p)).real
          (((fun S : Set V ↦ S ∩ v₁) ⁻¹' U₁) ∩ ((fun S : Set V ↦ S ∩ v₂) ⁻¹' U₂)) =
          (setBer((Set.univ : Set V), p)).real U₁ * (setBer((Set.univ : Set V), p)).real U₂ := by
        rw [measureReal_def, hind.measure_inter_preimage_eq_mul U₁ U₂ hm₁ hm₂, hpre₁, hpre₂,
          ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
      rw [hpre₁, hpre₂] at hmul
      rw [hmul, setBernoulli_real_disjoint_finset p (Set.subset_univ _), Finset.card_singleton,
        pow_one]
    have hdisj_a₀N₀ : Disjoint ({a₀} : Finset V) N₀ :=
      Finset.disjoint_singleton_left.mpr fun h ↦ ha₀_notB (Finset.mem_filter.mp h).1
    have hW_prob : (setBer((Set.univ : Set V), p)).real W ≤ (p : ℝ) * (1 - (p : ℝ)) ^ m := by
      rw [setBernoulli_real_subset_inter_disjoint_finset p (Set.subset_univ _)
        (Set.subset_univ _) hdisj_a₀N₀, Finset.card_singleton, pow_one]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]) hm_le_N₀) p.2.1
    have hstep1 :=
      (measureReal_mono hcover (measure_ne_top (setBer((Set.univ : Set V), p)) _)).trans
        (measureReal_union_le (U₁ ∩ U₂) W)
    have hstep2 : (setBer((Set.univ : Set V), p)).real (U₁ ∩ U₂) +
        (setBer((Set.univ : Set V), p)).real W ≤
        (1 - (p : ℝ)) * ((1 - (p : ℝ)) ^ A''.card + (1 - (p : ℝ)) ^ m) +
          (p : ℝ) * (1 - (p : ℝ)) ^ m := by
      rw [hU₁₂_prob]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (ih hdisj'' hout'') (sub_nonneg.mpr p.2.2)) hW_prob
    exact hstep1.trans (hstep2.trans_eq (by rw [Finset.card_cons, pow_succ']; ring))

/-- **Bipartite out-degree arc-avoidance bound**: if `A` and `B` are disjoint, `A' ⊆ A`, and every
`a ∈ A'` has at least `m` out-neighbors in `B`, then the `setBer(Set.univ, p)` probability that no
arc of `D` from `A` to `B` has both endpoints in `S` is at most `(1 - p) ^ A'.card + (1 - p) ^ m`.
-/
theorem setBernoulli_real_not_adj_of_outNeighbor_ge {V : Type*} {D : Digraph V}
    (p : unitInterval) {A B A' : Finset V} {m : ℕ} (hdisj : Disjoint A B) (hA' : A' ⊆ A)
    (hout : ∀ a ∈ A', m ≤ (D.outNeighborSet a ∩ (B : Set V)).ncard) :
    (setBer((Set.univ : Set V), p)).real
      {S : Set V | ∀ a ∈ A, ∀ b ∈ B, a ∈ S → b ∈ S → ¬ D.Adj a b} ≤
        (1 - (p : ℝ)) ^ A'.card + (1 - (p : ℝ)) ^ m := by
  have hmono : {S : Set V | ∀ a ∈ A, ∀ b ∈ B, a ∈ S → b ∈ S → ¬ D.Adj a b} ⊆
      {S : Set V | ∀ a ∈ A', ∀ b ∈ B, a ∈ S → b ∈ S → ¬ D.Adj a b} := fun _ hS a ha ↦ hS a (hA' ha)
  exact (measureReal_mono hmono (measure_ne_top _ _)).trans
    (setBernoulli_real_not_adj_subset_aux D p m A' (hdisj.mono_left hA') hout)

end SetBernoulliBounds

end Papers.arxiv_2508_03634
