module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sukrit Chakraborty, Prasanta Choudhury,
   Arindam Mukherjee, "Shortest Paths in a Weighted Simplicial Complex", arXiv:2506.12921v1,
   https://arxiv.org/abs/2506.12921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Weighted Simplicial Complexes, Neighbors, and Degrees

This file formalizes Section 2.1 of Chakraborty, Choudhury, and Mukherjee,
*Shortest Paths in a Weighted Simplicial Complex* (`arXiv:2506.12921v1`):

- Finite abstract simplicial complexes via Mathlib's `AbstractSimplicialComplex` and
  TauCeti's `AbstractSimplicialComplex.dimension` and `AbstractSimplicialComplex.skeleton`.
- The complete `(d - 1)`-skeleton `d`-complex model (Equation (1), `main.tex:280`).
- Weighted `d`-complexes (`WeightedDComplex`, Definition 2) with real-valued weights on
  `d`-simplices.
- Neighbor relation `σ ~ σ'` (`IsNeighbor`), upper-adjacency `SimpleGraph` (`neighborGraph`),
  simplex degree `deg_X(σ)` (`degree`), and neighbor set `S_σ` (`neighborSet`).
- The neighbor-cardinality identity `|S_σ| = d * deg_X(σ)`, total directed and undirected
  neighbor-pair counts `d * (d + 1) * |X^d|` and `Nat.choose (d + 1) 2 * |X^d|`, and the
  `d = 1` specialization to simple graphs.
-/

public section

namespace Papers.arxiv_2506_12921

section Simplices

variable {ι : Type*}

/-- A `k`-simplex of an abstract simplicial complex `K` is a face of `K` with `k + 1` vertices
(so its combinatorial dimension is `|σ| - 1 = k`). -/
abbrev SimplexOfDim (K : AbstractSimplicialComplex ι) (k : ℕ) : Type _ :=
  {σ : Finset ι // σ ∈ K ∧ σ.card = k + 1}

/-- The type of `k`-simplices of a complex on a finite vertex type is finite. -/
theorem finite_simplexOfDim [Finite ι] (K : AbstractSimplicialComplex ι) (k : ℕ) :
    Finite (SimplexOfDim K k) := by
  cases nonempty_fintype ι
  infer_instance

private theorem set_finite_finset [Finite ι] (s : Set (Finset ι)) : s.Finite := by
  cases nonempty_fintype ι
  exact Set.toFinite s

private theorem set_finite_simplex [Finite ι] {K : AbstractSimplicialComplex ι} {k : ℕ}
    (s : Set (SimplexOfDim K k)) : s.Finite := by
  cases nonempty_fintype ι
  exact Set.toFinite s

/-- The cardinality of a `(d - 1)`-simplex equals `d` whenever `1 ≤ d`. -/
theorem card_eq_of_simplexOfDim_pred {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d)
    (σ : SimplexOfDim K (d - 1)) : σ.1.card = d := by
  have h := σ.2.2
  omega

/-- The finite set `X_k` of all `k`-simplices of a finite abstract simplicial complex `K`. -/
noncomputable def kSimplices (K : AbstractSimplicialComplex ι) [Finite ι] (k : ℕ) :
    Finset (Finset ι) :=
  (set_finite_finset {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1}).toFinset

/-- Membership in `kSimplices K k` is equivalent to being a face of `K` of cardinality `k + 1`. -/
theorem mem_kSimplices {K : AbstractSimplicialComplex ι} [Finite ι] {k : ℕ} {σ : Finset ι} :
    σ ∈ kSimplices K k ↔ σ ∈ K ∧ σ.card = k + 1 :=
  Set.Finite.mem_toFinset _

/-- The finite set of all bundled `k`-simplices of a finite abstract simplicial complex `K`. -/
noncomputable def allSimplices (K : AbstractSimplicialComplex ι) [Finite ι] (k : ℕ) :
    Finset (SimplexOfDim K k) :=
  (set_finite_simplex (Set.univ : Set (SimplexOfDim K k))).toFinset

/-- Every `k`-simplex belongs to `allSimplices K k`. -/
theorem mem_allSimplices {K : AbstractSimplicialComplex ι} [Finite ι] {k : ℕ}
    (σ : SimplexOfDim K k) : σ ∈ allSimplices K k :=
  (Set.Finite.mem_toFinset _).mpr trivial

/-- The number of `k`-simplices in `kSimplices K k` equals `Nat.card (SimplexOfDim K k)`. -/
theorem card_kSimplices (K : AbstractSimplicialComplex ι) [Finite ι] (k : ℕ) :
    (kSimplices K k).card = Nat.card (SimplexOfDim K k) := by
  classical
  cases nonempty_fintype ι
  rw [Nat.card_eq_fintype_card, ← Finset.card_attach (s := kSimplices K k)]
  refine Finset.card_bij (fun s _ => ⟨s.1, mem_kSimplices.mp s.2⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro a _ b _ h
    exact Subtype.ext (Subtype.mk.inj h)
  · intro σ _
    exact ⟨⟨σ.1, mem_kSimplices.mpr σ.2⟩, Finset.mem_attach _ _, rfl⟩

/-- The cardinality of `allSimplices K k` equals `Nat.card (SimplexOfDim K k)`. -/
theorem card_allSimplices (K : AbstractSimplicialComplex ι) [Finite ι] (k : ℕ) :
    (allSimplices K k).card = Nat.card (SimplexOfDim K k) := by
  classical
  cases nonempty_fintype ι
  rw [Nat.card_eq_fintype_card]
  have huniv : allSimplices K k = Finset.univ := by
    ext x
    simp [mem_allSimplices]
  rw [huniv, Finset.card_univ]

/-- A `d`-complex with a complete `(d - 1)`-dimensional skeleton (Equation `eqn:complex`):
its `(d - 1)`-skeleton contains every nonempty subset of size at most `d`, and no face has
more than `d + 1` vertices. -/
def IsCompleteSkeletonDComplex (K : AbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.skeleton (d - 1) = (⊤ : AbstractSimplicialComplex ι).skeleton (d - 1) ∧
    ∀ σ ∈ K, σ.card ≤ d + 1

/-- Construct the `d`-complex with complete `(d - 1)`-skeleton and prescribed set `Xd` of
`d`-simplices (Equation `eqn:complex`: `X = (⋃_{k=0}^{d-1} X_k) ∪ X^d`). -/
def completeSkeletonComplex (d : ℕ) (hd : 1 ≤ d) (Xd : Set (Finset ι))
    (hXd : ∀ τ ∈ Xd, τ.card = d + 1) : AbstractSimplicialComplex ι where
  faces := {σ : Finset ι | σ.Nonempty ∧ σ.card ≤ d} ∪ Xd
  isRelLowerSet_faces := by
    intro σ hσ
    rcases hσ with ⟨hne, hle⟩ | hmem
    · refine ⟨hne, fun τ hτσ hτ => Or.inl ⟨hτ, (Finset.card_le_card hτσ).trans hle⟩⟩
    · have hcard : σ.card = d + 1 := hXd σ hmem
      refine ⟨Finset.card_pos.mp (by omega), fun τ hτσ hτ => ?_⟩
      by_cases heq : τ = σ
      · exact Or.inr (heq ▸ hmem)
      · have hlt : τ.card < σ.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hτσ, heq⟩)
        exact Or.inl ⟨hτ, by omega⟩
  singleton_mem v := Or.inl ⟨Finset.singleton_nonempty v, by simp [hd]⟩

/-- Membership in `completeSkeletonComplex d hd Xd hXd`. -/
theorem mem_completeSkeletonComplex {d : ℕ} {hd : 1 ≤ d} {Xd : Set (Finset ι)}
    {hXd : ∀ τ ∈ Xd, τ.card = d + 1} {σ : Finset ι} :
    σ ∈ completeSkeletonComplex d hd Xd hXd ↔ (σ.Nonempty ∧ σ.card ≤ d) ∨ σ ∈ Xd :=
  Iff.rfl

/-- `completeSkeletonComplex` satisfies `IsCompleteSkeletonDComplex`. -/
theorem isCompleteSkeletonDComplex_completeSkeletonComplex {d : ℕ} (hd : 1 ≤ d)
    (Xd : Set (Finset ι)) (hXd : ∀ τ ∈ Xd, τ.card = d + 1) :
    IsCompleteSkeletonDComplex (completeSkeletonComplex d hd Xd hXd) d := by
  refine ⟨?_, ?_⟩
  · refine SetLike.ext fun σ => ?_
    simp only [AbstractSimplicialComplex.mem_skeleton, mem_completeSkeletonComplex]
    have hd1 : d - 1 + 1 = d := by omega
    rw [hd1]
    constructor
    · rintro ⟨(⟨hne, _⟩ | hmem), hle⟩
      · exact ⟨hne, hle⟩
      · have := hXd σ hmem
        omega
    · rintro ⟨hne, hle⟩
      exact ⟨Or.inl ⟨hne, hle⟩, hle⟩
  · intro σ hσ
    rcases mem_completeSkeletonComplex.mp hσ with ⟨_, hle⟩ | hmem
    · omega
    · exact le_of_eq (hXd σ hmem)

/-- The dimension of `completeSkeletonComplex d hd Xd hXd` is at most `d`. -/
theorem dimension_completeSkeletonComplex_le {d : ℕ} (hd : 1 ≤ d) (Xd : Set (Finset ι))
    (hXd : ∀ τ ∈ Xd, τ.card = d + 1) :
    (completeSkeletonComplex d hd Xd hXd).dimension ≤ (d : WithBot ℕ∞) := by
  rw [AbstractSimplicialComplex.dimension_le_iff]
  intro σ hσ
  have hle : σ.card ≤ d + 1 :=
    (isCompleteSkeletonDComplex_completeSkeletonComplex hd Xd hXd).2 σ hσ
  exact_mod_cast (show σ.card - 1 ≤ d by omega)

/-- If `Xd` is nonempty, then `completeSkeletonComplex d hd Xd hXd` has dimension exactly `d`. -/
theorem dimension_completeSkeletonComplex_eq {d : ℕ} (hd : 1 ≤ d) {Xd : Set (Finset ι)}
    (hXd : ∀ τ ∈ Xd, τ.card = d + 1) (hne : Xd.Nonempty) :
    (completeSkeletonComplex d hd Xd hXd).dimension = (d : WithBot ℕ∞) := by
  refine le_antisymm (dimension_completeSkeletonComplex_le hd Xd hXd) ?_
  obtain ⟨τ, hτ⟩ := hne
  have hmem : τ ∈ completeSkeletonComplex d hd Xd hXd := Or.inr hτ
  have hcard : τ.card - 1 = d := by have := hXd τ hτ; omega
  simpa only [hcard] using AbstractSimplicialComplex.le_dimension hmem

/-- The `(d - 1)`-simplices of `completeSkeletonComplex` are precisely all `d`-element subsets
of the vertex set. -/
theorem kSimplices_pred_completeSkeletonComplex [Fintype ι] {d : ℕ} (hd : 1 ≤ d)
    (Xd : Set (Finset ι)) (hXd : ∀ τ ∈ Xd, τ.card = d + 1) :
    kSimplices (completeSkeletonComplex d hd Xd hXd) (d - 1) =
      Finset.powersetCard d Finset.univ := by
  ext σ
  simp only [mem_kSimplices, mem_completeSkeletonComplex, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  have hd1 : d - 1 + 1 = d := by omega
  rw [hd1]
  constructor
  · exact fun h => h.2
  · intro hcard
    exact ⟨Or.inl ⟨Finset.card_pos.mp (by omega), le_of_eq hcard⟩, hcard⟩

/-- The `d`-simplices of `completeSkeletonComplex` are precisely the members of `Xd`. -/
theorem mem_kSimplices_completeSkeletonComplex [Finite ι] {d : ℕ} (hd : 1 ≤ d)
    (Xd : Set (Finset ι)) (hXd : ∀ τ ∈ Xd, τ.card = d + 1) {τ : Finset ι} :
    τ ∈ kSimplices (completeSkeletonComplex d hd Xd hXd) d ↔ τ ∈ Xd := by
  simp only [mem_kSimplices, mem_completeSkeletonComplex]
  constructor
  · rintro ⟨⟨_, hle⟩ | hmem, hcard⟩
    · omega
    · exact hmem
  · intro hmem
    exact ⟨Or.inr hmem, hXd τ hmem⟩

end Simplices

section WeightedComplex

variable {ι : Type*}

/-- A weighted `d`-complex `(X, w)` (Definition 2 of `arXiv:2506.12921v1`): an abstract
simplicial complex `complex` together with a real-valued weight function `weight` on its
`d`-simplices. -/
@[ext]
structure WeightedDComplex (ι : Type*) (d : ℕ) where
  /-- The underlying abstract simplicial complex `X`. -/
  complex : AbstractSimplicialComplex ι
  /-- The weight function `w : X^d → ℝ` assigning a real weight to each `d`-simplex. -/
  weight : SimplexOfDim complex d → ℝ

/-- A weighted `d`-complex has a nonnegative weight function if `0 ≤ w(τ)` for every
`d`-simplex `τ ∈ X^d`. -/
def WeightedDComplex.NonnegWeight {d : ℕ} (W : WeightedDComplex ι d) : Prop :=
  ∀ τ : SimplexOfDim W.complex d, 0 ≤ W.weight τ

/-- Characterization of `WeightedDComplex.NonnegWeight`. -/
theorem WeightedDComplex.nonnegWeight_iff {d : ℕ} {W : WeightedDComplex ι d} :
    W.NonnegWeight ↔ ∀ τ : SimplexOfDim W.complex d, 0 ≤ W.weight τ :=
  Iff.rfl

/-- Every `d`-simplex in a nonnegatively weighted `d`-complex has nonnegative weight. -/
theorem WeightedDComplex.NonnegWeight.weight_nonneg {d : ℕ} {W : WeightedDComplex ι d}
    (hw : W.NonnegWeight) (τ : SimplexOfDim W.complex d) : 0 ≤ W.weight τ :=
  hw τ

end WeightedComplex

section NeighborsAndDegree

variable {ι : Type*}

/-- Two `(d - 1)`-simplices `σ` and `σ'` of `K` are neighbors (`σ ~ σ'`) if their union
`σ ∪ σ'` is a `d`-simplex of `K`. -/
def IsNeighbor [DecidableEq ι] (K : AbstractSimplicialComplex ι) (d : ℕ)
    (σ σ' : SimplexOfDim K (d - 1)) : Prop :=
  σ.1 ∪ σ'.1 ∈ K ∧ (σ.1 ∪ σ'.1).card = d + 1

/-- Characterization of `IsNeighbor K d σ σ'`. -/
theorem isNeighbor_iff [DecidableEq ι] {K : AbstractSimplicialComplex ι} {d : ℕ}
    {σ σ' : SimplexOfDim K (d - 1)} :
    IsNeighbor K d σ σ' ↔ σ.1 ∪ σ'.1 ∈ K ∧ (σ.1 ∪ σ'.1).card = d + 1 :=
  Iff.rfl

/-- The unique `d`-simplex `σ ∪ σ'` witnessing that `σ` and `σ'` are neighbors. -/
def IsNeighbor.toDSimplex [DecidableEq ι] {K : AbstractSimplicialComplex ι} {d : ℕ}
    {σ σ' : SimplexOfDim K (d - 1)} (h : IsNeighbor K d σ σ') : SimplexOfDim K d :=
  ⟨σ.1 ∪ σ'.1, h⟩

/-- The underlying vertex set of `h.toDSimplex` is `σ ∪ σ'`. -/
@[simp]
theorem IsNeighbor.toDSimplex_val [DecidableEq ι] {K : AbstractSimplicialComplex ι} {d : ℕ}
    {σ σ' : SimplexOfDim K (d - 1)} (h : IsNeighbor K d σ σ') :
    h.toDSimplex.1 = σ.1 ∪ σ'.1 := by
  rfl

/-- The neighbor relation `σ ~ σ'` is symmetric. -/
theorem isNeighbor_symm [DecidableEq ι] {K : AbstractSimplicialComplex ι} {d : ℕ}
    {σ σ' : SimplexOfDim K (d - 1)} (h : IsNeighbor K d σ σ') : IsNeighbor K d σ' σ := by
  simpa only [IsNeighbor, Finset.union_comm] using h

/-- Symmetry of the neighbor relation produces the same `d`-simplex. -/
theorem IsNeighbor.toDSimplex_symm [DecidableEq ι] {K : AbstractSimplicialComplex ι} {d : ℕ}
    {σ σ' : SimplexOfDim K (d - 1)} (h : IsNeighbor K d σ σ') :
    (isNeighbor_symm h).toDSimplex = h.toDSimplex :=
  Subtype.ext (Finset.union_comm _ _)

/-- No `(d - 1)`-simplex is a neighbor of itself when `1 ≤ d`. -/
theorem isNeighbor_irrefl [DecidableEq ι] {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) (σ : SimplexOfDim K (d - 1)) : ¬ IsNeighbor K d σ σ := by
  intro h
  have h1 : σ.1.card = d := card_eq_of_simplexOfDim_pred hd σ
  have h2 : (σ.1 ∪ σ.1).card = d + 1 := h.2
  rw [Finset.union_idempotent, h1] at h2
  omega

/-- Two distinct `(d - 1)`-faces of a common `d`-simplex `τ` have union equal to `τ`. -/
theorem union_eq_of_subset_dSimplex [DecidableEq ι] {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) {σ σ' : SimplexOfDim K (d - 1)} {τ : SimplexOfDim K d}
    (hσ : σ.1 ⊆ τ.1) (hσ' : σ'.1 ⊆ τ.1) (hne : σ ≠ σ') :
    σ.1 ∪ σ'.1 = τ.1 := by
  have hsub : σ.1 ∪ σ'.1 ⊆ τ.1 := Finset.union_subset hσ hσ'
  have hcσ : σ.1.card = d := card_eq_of_simplexOfDim_pred hd σ
  have hcσ' : σ'.1.card = d := card_eq_of_simplexOfDim_pred hd σ'
  have hnot : ¬ σ'.1 ⊆ σ.1 := by
    intro hle
    exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hle (by omega)).symm)
  obtain ⟨x, hxσ', hxσ⟩ := Finset.not_subset.mp hnot
  have hssub : σ.1 ⊂ σ.1 ∪ σ'.1 := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq => ?_⟩
    exact hxσ (heq ▸ Finset.mem_union_right _ hxσ')
  have hlt : σ.1.card < (σ.1 ∪ σ'.1).card := Finset.card_lt_card hssub
  have hcard_le : τ.1.card ≤ (σ.1 ∪ σ'.1).card := by
    have := τ.2.2
    omega
  exact Finset.eq_of_subset_of_card_le hsub hcard_le

/-- Two distinct `(d - 1)`-faces of a common `d`-simplex are neighbors. -/
theorem isNeighbor_of_subset_dSimplex [DecidableEq ι] {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) {σ σ' : SimplexOfDim K (d - 1)} {τ : SimplexOfDim K d}
    (hσ : σ.1 ⊆ τ.1) (hσ' : σ'.1 ⊆ τ.1) (hne : σ ≠ σ') :
    IsNeighbor K d σ σ' := by
  have hunion := union_eq_of_subset_dSimplex hd hσ hσ' hne
  rw [IsNeighbor, hunion]
  exact τ.2

/-- The upper-adjacency (neighbor) `SimpleGraph` on the `(d - 1)`-simplices of `K`, where
`σ` and `σ'` are adjacent iff `σ ∪ σ' ∈ X^d`. -/
def neighborGraph [DecidableEq ι] (K : AbstractSimplicialComplex ι) (d : ℕ) (hd : 1 ≤ d) :
    SimpleGraph (SimplexOfDim K (d - 1)) where
  Adj σ σ' := IsNeighbor K d σ σ'
  symm := ⟨fun _ _ => isNeighbor_symm⟩
  loopless := ⟨isNeighbor_irrefl hd⟩

/-- Adjacency in `neighborGraph K d hd` is equivalent to `IsNeighbor K d`. -/
theorem neighborGraph_adj [DecidableEq ι] {K : AbstractSimplicialComplex ι} {d : ℕ}
    {hd : 1 ≤ d} {σ σ' : SimplexOfDim K (d - 1)} :
    (neighborGraph K d hd).Adj σ σ' ↔ IsNeighbor K d σ σ' :=
  Iff.rfl

/-- The set of `d`-simplices containing a given `(d - 1)`-simplex `σ`. -/
noncomputable def incidentDSimplices (K : AbstractSimplicialComplex ι) [Finite ι] (d : ℕ)
    (σ : SimplexOfDim K (d - 1)) : Finset (SimplexOfDim K d) :=
  (set_finite_simplex {τ : SimplexOfDim K d | σ.1 ⊆ τ.1}).toFinset

/-- Membership in `incidentDSimplices K d σ`. -/
theorem mem_incidentDSimplices {K : AbstractSimplicialComplex ι} [Finite ι] {d : ℕ}
    {σ : SimplexOfDim K (d - 1)} {τ : SimplexOfDim K d} :
    τ ∈ incidentDSimplices K d σ ↔ σ.1 ⊆ τ.1 :=
  Set.Finite.mem_toFinset _

/-- The degree `deg_X(σ)` of a `(d - 1)`-simplex `σ`, counting the number of `d`-simplices
containing `σ`. -/
noncomputable def degree (K : AbstractSimplicialComplex ι) [Finite ι] (d : ℕ)
    (σ : SimplexOfDim K (d - 1)) : ℕ :=
  (incidentDSimplices K d σ).card

/-- `deg_X(σ)` equals the indicator sum `∑ τ ∈ X^d, 1_{σ ⊂ τ}` from Section 2.1 of
`arXiv:2506.12921v1`. -/
theorem degree_eq_sum_indicator (K : AbstractSimplicialComplex ι) [Finite ι] [DecidableEq ι]
    {d : ℕ} (hd : 1 ≤ d) (σ : SimplexOfDim K (d - 1)) :
    degree K d σ = ∑ τ ∈ kSimplices K d, if σ.1 ⊂ τ then 1 else 0 := by
  classical
  rw [degree, ← Finset.card_filter]
  refine Finset.card_bij (fun τ _ => τ.1) ?_ ?_ ?_
  · intro τ hτ
    have hsub : σ.1 ⊆ τ.1 := mem_incidentDSimplices.mp hτ
    have hcσ : σ.1.card = d := card_eq_of_simplexOfDim_pred hd σ
    have hcτ : τ.1.card = d + 1 := τ.2.2
    have hssub : σ.1 ⊂ τ.1 :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => by rw [h] at hcσ; omega⟩
    exact Finset.mem_filter.mpr ⟨mem_kSimplices.mpr τ.2, hssub⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro τ hτ
    obtain ⟨hmem, hssub⟩ := Finset.mem_filter.mp hτ
    exact ⟨⟨τ, mem_kSimplices.mp hmem⟩, mem_incidentDSimplices.mpr hssub.subset, rfl⟩

/-- The set `S_σ = {σ' ∈ X_{d-1} | σ' ~ σ}` of neighbors of `σ`. -/
noncomputable def neighborSet (K : AbstractSimplicialComplex ι) [Finite ι] [DecidableEq ι]
    (d : ℕ) (σ : SimplexOfDim K (d - 1)) : Finset (SimplexOfDim K (d - 1)) :=
  (set_finite_simplex {σ' : SimplexOfDim K (d - 1) | IsNeighbor K d σ σ'}).toFinset

/-- Membership in `neighborSet K d σ`. -/
theorem mem_neighborSet {K : AbstractSimplicialComplex ι} [Finite ι] [DecidableEq ι]
    {d : ℕ} {σ σ' : SimplexOfDim K (d - 1)} :
    σ' ∈ neighborSet K d σ ↔ IsNeighbor K d σ σ' :=
  Set.Finite.mem_toFinset _

/-- If `τ` is a `d`-simplex containing `σ` and `u ∈ σ`, then `τ \ {u}` is a `(d - 1)`-simplex
of `K` whose union with `σ` is `τ`. -/
private theorem erase_mem_simplexOfDim_and_union [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d)
    {σ : SimplexOfDim K (d - 1)} {τ : SimplexOfDim K d} (hστ : σ.1 ⊆ τ.1)
    {u : ι} (hu : u ∈ σ.1) :
    (τ.1.erase u ∈ K ∧ (τ.1.erase u).card = d - 1 + 1) ∧ σ.1 ∪ τ.1.erase u = τ.1 := by
  have huτ : u ∈ τ.1 := hστ hu
  have hcard : (τ.1.erase u).card = d := by
    rw [Finset.card_erase_of_mem huτ, τ.2.2]
    omega
  have hne : (τ.1.erase u).Nonempty := Finset.card_pos.mp (by omega)
  have hmem : τ.1.erase u ∈ K :=
    (K.isRelLowerSet_faces τ.2.1).2 (Finset.erase_subset u τ.1) hne
  have hunion : σ.1 ∪ τ.1.erase u = τ.1 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (hx | ⟨_, hx⟩)
      · exact hστ hx
      · exact hx
    · intro hx
      by_cases hxu : x = u
      · exact Or.inl (hxu ▸ hu)
      · exact Or.inr ⟨hxu, hx⟩
  exact ⟨⟨hmem, by omega⟩, hunion⟩

/-- **Neighbor cardinality identity** (Section 2.1 of `arXiv:2506.12921v1`): for any `d ≥ 1` and
any `(d - 1)`-simplex `σ`, the number of neighbors of `σ` satisfies `|S_σ| = d * deg_X(σ)`. -/
theorem card_neighborSet_eq_mul_degree (K : AbstractSimplicialComplex ι) [Finite ι]
    [DecidableEq ι] {d : ℕ} (hd : 1 ≤ d) (σ : SimplexOfDim K (d - 1)) :
    (neighborSet K d σ).card = d * degree K d σ := by
  have hbij : (incidentDSimplices K d σ ×ˢ σ.1).card = (neighborSet K d σ).card := by
    refine Finset.card_bij
      (fun (p : SimplexOfDim K d × ι)
           (hp : p ∈ incidentDSimplices K d σ ×ˢ σ.1) =>
        ⟨p.1.1.erase p.2,
          (erase_mem_simplexOfDim_and_union hd
            (mem_incidentDSimplices.mp (Finset.mem_product.mp hp).1)
            (Finset.mem_product.mp hp).2).1⟩)
      ?_ ?_ ?_
    · intro p hp
      obtain ⟨hτ, hu⟩ := Finset.mem_product.mp hp
      have hunion := (erase_mem_simplexOfDim_and_union hd
        (mem_incidentDSimplices.mp hτ) hu).2
      rw [mem_neighborSet, IsNeighbor, hunion]
      exact p.1.2
    · intro p₁ hp₁ p₂ hp₂ hEq
      obtain ⟨hτ₁, hu₁⟩ := Finset.mem_product.mp hp₁
      obtain ⟨hτ₂, hu₂⟩ := Finset.mem_product.mp hp₂
      have hsub₁ := mem_incidentDSimplices.mp hτ₁
      have hsub₂ := mem_incidentDSimplices.mp hτ₂
      have he : p₁.1.1.erase p₁.2 = p₂.1.1.erase p₂.2 := congrArg Subtype.val hEq
      have hunion₁ := (erase_mem_simplexOfDim_and_union hd hsub₁ hu₁).2
      have hunion₂ := (erase_mem_simplexOfDim_and_union hd hsub₂ hu₂).2
      have hτeq : p₁.1 = p₂.1 := Subtype.ext (by rw [← hunion₁, he, hunion₂])
      have hu1_in : p₁.2 ∈ p₂.1.1 := hτeq ▸ hsub₁ hu₁
      have hu1_not : p₁.2 ∉ p₂.1.1.erase p₂.2 := by
        rw [← he]
        exact Finset.notMem_erase p₁.2 p₁.1.1
      have hueq : p₁.2 = p₂.2 := by
        by_contra hne
        exact hu1_not (Finset.mem_erase.mpr ⟨hne, hu1_in⟩)
      exact Prod.ext hτeq hueq
    · intro σ' hσ'
      have hnb : IsNeighbor K d σ σ' := mem_neighborSet.mp hσ'
      let τ : SimplexOfDim K d := ⟨σ.1 ∪ σ'.1, hnb⟩
      have hsub' : σ'.1 ⊆ τ.1 := Finset.subset_union_right
      have hdiff_card : (τ.1 \ σ'.1).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub', τ.2.2, card_eq_of_simplexOfDim_pred hd σ']
        omega
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hu_mem : u ∈ τ.1 \ σ'.1 := hu_eq ▸ Finset.mem_singleton_self u
      obtain ⟨huτ, huσ'⟩ := Finset.mem_sdiff.mp hu_mem
      have huσ : u ∈ σ.1 := by
        rcases Finset.mem_union.mp huτ with h | h
        · exact h
        · exact absurd h huσ'
      refine ⟨(τ, u), Finset.mem_product.mpr ⟨mem_incidentDSimplices.mpr Finset.subset_union_left,
        huσ⟩, Subtype.ext ?_⟩
      ext x
      simp only [Finset.mem_erase]
      constructor
      · rintro ⟨hxu, hxτ⟩
        by_contra hxσ'
        have : x ∈ ({u} : Finset ι) := hu_eq ▸ Finset.mem_sdiff.mpr ⟨hxτ, hxσ'⟩
        exact hxu (Finset.mem_singleton.mp this)
      · intro hxσ'
        exact ⟨fun hxu => huσ' (hxu ▸ hxσ'), hsub' hxσ'⟩
  rw [← hbij, Finset.card_product, card_eq_of_simplexOfDim_pred hd σ, degree, mul_comm]

/-- Double-counting incidence between `(d - 1)`-simplices and `d`-simplices:
`∑_{σ ∈ X_{d-1}} deg_X(σ) = (d + 1) * |X^d|`. -/
theorem sum_degree_eq_mul_card (K : AbstractSimplicialComplex ι) [Finite ι]
    {d : ℕ} (hd : 1 ≤ d) :
    ∑ σ ∈ allSimplices K (d - 1), degree K d σ =
      (d + 1) * Nat.card (SimplexOfDim K d) := by
  classical
  cases nonempty_fintype ι
  have h1 : ∀ σ : SimplexOfDim K (d - 1),
      degree K d σ = ∑ τ : SimplexOfDim K d, if σ.1 ⊆ τ.1 then 1 else 0 := by
    intro σ
    rw [degree, ← Finset.card_filter]
    congr 1
    ext τ
    simp [mem_incidentDSimplices]
  have huniv : allSimplices K (d - 1) = Finset.univ := by
    ext x
    simp [mem_allSimplices]
  rw [huniv]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hface : ∀ τ : SimplexOfDim K d,
      (∑ σ : SimplexOfDim K (d - 1), if σ.1 ⊆ τ.1 then 1 else 0) = d + 1 := by
    intro τ
    rw [← Finset.card_filter]
    have hbij : (Finset.univ.filter fun σ : SimplexOfDim K (d - 1) => σ.1 ⊆ τ.1).card =
        τ.1.card := by
      refine Finset.card_bij (fun σ hσ => ?_) ?_ ?_ ?_
      · exact (Finset.card_eq_one.mp (by
          have hsub : σ.1 ⊆ τ.1 := (Finset.mem_filter.mp hσ).2
          rw [Finset.card_sdiff_of_subset hsub, τ.2.2, card_eq_of_simplexOfDim_pred hd σ]
          omega)).choose
      · intro σ hσ
        have hspec := (Finset.card_eq_one.mp (by
          have hsub : σ.1 ⊆ τ.1 := (Finset.mem_filter.mp hσ).2
          rw [Finset.card_sdiff_of_subset hsub, τ.2.2, card_eq_of_simplexOfDim_pred hd σ]
          omega)).choose_spec
        have hmem : _ ∈ τ.1 \ σ.1 := hspec ▸ Finset.mem_singleton_self _
        exact (Finset.mem_sdiff.mp hmem).1
      · intro σ₁ hσ₁ σ₂ hσ₂ heq
        have hsub₁ : σ₁.1 ⊆ τ.1 := (Finset.mem_filter.mp hσ₁).2
        have hsub₂ : σ₂.1 ⊆ τ.1 := (Finset.mem_filter.mp hσ₂).2
        have hs₁ := (Finset.card_eq_one.mp (by
          rw [Finset.card_sdiff_of_subset hsub₁, τ.2.2, card_eq_of_simplexOfDim_pred hd σ₁]
          omega)).choose_spec
        have hs₂ := (Finset.card_eq_one.mp (by
          rw [Finset.card_sdiff_of_subset hsub₂, τ.2.2, card_eq_of_simplexOfDim_pred hd σ₂]
          omega)).choose_spec
        have hdiff : τ.1 \ σ₁.1 = τ.1 \ σ₂.1 := by rw [hs₁, hs₂, heq]
        refine Subtype.ext ?_
        ext x
        constructor
        · intro hx
          have hxτ := hsub₁ hx
          by_contra hx₂
          have : x ∈ τ.1 \ σ₂.1 := Finset.mem_sdiff.mpr ⟨hxτ, hx₂⟩
          rw [← hdiff] at this
          exact (Finset.mem_sdiff.mp this).2 hx
        · intro hx
          have hxτ := hsub₂ hx
          by_contra hx₁
          have : x ∈ τ.1 \ σ₁.1 := Finset.mem_sdiff.mpr ⟨hxτ, hx₁⟩
          rw [hdiff] at this
          exact (Finset.mem_sdiff.mp this).2 hx
      · intro u hu
        have hcard : (τ.1.erase u).card = d := by
          rw [Finset.card_erase_of_mem hu, τ.2.2]; omega
        have hmem : τ.1.erase u ∈ K :=
          (K.isRelLowerSet_faces τ.2.1).2 (Finset.erase_subset u τ.1)
            (Finset.card_pos.mp (by omega))
        let σ : SimplexOfDim K (d - 1) := ⟨τ.1.erase u, hmem, by omega⟩
        have hσ : σ ∈ Finset.univ.filter (fun s : SimplexOfDim K (d - 1) => s.1 ⊆ τ.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.erase_subset u τ.1⟩
        refine ⟨σ, hσ, ?_⟩
        have hs := (Finset.card_eq_one.mp (by
          rw [Finset.card_sdiff_of_subset (Finset.erase_subset u τ.1), τ.2.2,
            card_eq_of_simplexOfDim_pred hd σ]
          omega)).choose_spec
        have hu_in : u ∈ τ.1 \ σ.1 :=
          Finset.mem_sdiff.mpr ⟨hu, Finset.notMem_erase u τ.1⟩
        rw [hs, Finset.mem_singleton] at hu_in
        exact hu_in.symm
    rw [hbij, τ.2.2]
  simp_rw [hface]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

/-- Total number of directed neighbor pairs `(σ, σ')` with `σ ~ σ'` equals
`d * (d + 1) * |X^d|`. -/
theorem sum_card_neighborSet_eq (K : AbstractSimplicialComplex ι) [Finite ι] [DecidableEq ι]
    {d : ℕ} (hd : 1 ≤ d) :
    ∑ σ ∈ allSimplices K (d - 1), (neighborSet K d σ).card =
      d * (d + 1) * Nat.card (SimplexOfDim K d) := by
  simp_rw [card_neighborSet_eq_mul_degree K hd, ← Finset.mul_sum,
    sum_degree_eq_mul_card K hd, mul_assoc]

/-- The number of unordered neighbor pairs (edges of `neighborGraph K d hd`) equals
`Nat.choose (d + 1) 2 * |X^d|`. -/
theorem card_neighborGraph_edgeFinset [Finite ι] [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {d : ℕ} (hd : 1 ≤ d)
    [Fintype (SimplexOfDim K (d - 1))] [DecidableRel (neighborGraph K d hd).Adj] :
    (neighborGraph K d hd).edgeFinset.card =
      Nat.choose (d + 1) 2 * Nat.card (SimplexOfDim K d) := by
  classical
  have hhand := (neighborGraph K d hd).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ σ : SimplexOfDim K (d - 1),
      (neighborGraph K d hd).degree σ = (neighborSet K d σ).card := by
    intro σ
    rw [SimpleGraph.degree]
    congr 1
    ext σ'
    simp [SimpleGraph.mem_neighborFinset, neighborGraph_adj, mem_neighborSet]
  simp_rw [hdeg] at hhand
  have hsum := sum_card_neighborSet_eq K hd
  have huniv : allSimplices K (d - 1) = Finset.univ := by
    ext x
    simp [mem_allSimplices]
  rw [huniv] at hsum
  have htwo : 2 * (neighborGraph K d hd).edgeFinset.card =
      d * (d + 1) * Nat.card (SimplexOfDim K d) := by
    omega
  have hchoose : 2 * Nat.choose (d + 1) 2 = d * (d + 1) := by
    rw [Nat.choose_two_right, mul_comm d (d + 1)]
    have heven : 2 ∣ (d + 1) * d := Nat.even_mul_pred_self (d + 1) |>.two_dvd
    simpa [Nat.add_sub_cancel] using Nat.mul_div_cancel' heven
  have hmul : 2 * (neighborGraph K d hd).edgeFinset.card =
      2 * (Nat.choose (d + 1) 2 * Nat.card (SimplexOfDim K d)) := by
    rw [htwo, ← mul_assoc, hchoose]
  omega

/-- The 1-skeleton simple graph of an abstract simplicial complex `K`: vertices `u ≠ v` are
adjacent iff `{u, v} ∈ K`. -/
def oneSkeletonGraph [DecidableEq ι] (K : AbstractSimplicialComplex ι) : SimpleGraph ι where
  Adj u v := u ≠ v ∧ ({u, v} : Finset ι) ∈ K
  symm := ⟨fun u v h => ⟨h.1.symm, Finset.pair_comm u v ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- When `d = 1`, `neighborGraph K 1` is isomorphic to the 1-skeleton simple graph
`oneSkeletonGraph K`, confirming that 1-complexes recover weighted graphs. -/
noncomputable def neighborGraphDimOneIso [DecidableEq ι] (K : AbstractSimplicialComplex ι) :
    neighborGraph K 1 (le_refl 1) ≃g oneSkeletonGraph K where
  toFun σ := (Finset.card_eq_one.mp σ.2.2).choose
  invFun v := ⟨{v}, K.singleton_mem v, Finset.card_singleton v⟩
  left_inv σ := by
    refine Subtype.ext ?_
    exact (Finset.card_eq_one.mp σ.2.2).choose_spec.symm
  right_inv v := by
    have h := (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec
    exact Finset.singleton_injective h.symm
  map_rel_iff' := by
    intro σ₁ σ₂
    have h₁ := (Finset.card_eq_one.mp σ₁.2.2).choose_spec
    have h₂ := (Finset.card_eq_one.mp σ₂.2.2).choose_spec
    set u := (Finset.card_eq_one.mp σ₁.2.2).choose
    set v := (Finset.card_eq_one.mp σ₂.2.2).choose
    have hunion : σ₁.1 ∪ σ₂.1 = {u, v} := by
      rw [h₁, h₂]
      ext x
      simp
    change (u ≠ v ∧ ({u, v} : Finset ι) ∈ K) ↔ (σ₁.1 ∪ σ₂.1 ∈ K ∧ (σ₁.1 ∪ σ₂.1).card = 2)
    rw [hunion]
    constructor
    · rintro ⟨hne, hmem⟩
      exact ⟨hmem, Finset.card_pair hne⟩
    · rintro ⟨hmem, hcard⟩
      refine ⟨fun heq => ?_, hmem⟩
      rw [heq] at hcard
      simp at hcard

end NeighborsAndDegree

end Papers.arxiv_2506_12921
