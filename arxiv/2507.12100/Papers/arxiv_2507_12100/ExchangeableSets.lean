module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Siyue Liu, Roshan Raj,
   László A. Végh, "Matroids are Equitable", arXiv:2507.12100, https://arxiv.org/abs/2507.12100.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Matroid.ExchangeDigraph
public import PaperLib.Computability.QueryComplexity.StepCountedOracle

import PaperLib.Combinatorics.Digraph.Components
import PaperLib.Combinatorics.Matroid.Rank

/-!
# Pairwise Exchange Digraphs, Exchangeable Sets, and Polynomial-Time Cycle Finding

This module formalizes the core exchangeability machinery from Sections 1 and 3 of
*Matroids are Equitable* (`arXiv:2507.12100`) under standard Lean axioms:

1. **Base partitions and the pairwise exchange digraph**:
   `IsBasePartition` and `pairExchangeDigraph` modeling $D(B_1, B_2)$ on disjoint bases $B_1, B_2$,
   bridging directly to `Matroid.exchangeDigraph`.
2. **Exchangeable and $(t, S)$-exchangeable sets**:
   `IsExchangeableSet` and `IsTExchangeableSet`, together with cardinality preservation and
   rebalancing identities for symmetric differences on $S$ and disjoint sets $S'$.
3. **Cycles and exchangeable sets**:
   `IsChordlessCycle`, `minimalCycle_isExchangeable`, `minimalCycle_containing_isExchangeable`,
   and `cycle_exists_isExchangeable` via Schrijver's unique exchange matching theorem
   (`Matroid.IsBase.isBase_of_unique_exchangeMatching`).
4. **Existence of $(t, S)$-exchangeable sets**:
   `exists_inNeighbor_of_notMem_closure`, `exists_outNeighbor_of_ncard_inter_lt`, and
   `exists_isTExchangeableSet` via SCC averaging on $D(B_1, B_2)[S]$, fundamental-circuit closure
   (Claims 1 and 2), and cycle extraction.
5. **Polynomial-time independence-oracle algorithm**:
   `findExchangeableSetAlg` using `QueryComplexity.OracleAlg`, with correctness
   (`findExchangeableSetAlg_spec`), quadratic query bound (`findExchangeableSetAlg_queries_le`),
   and polynomial step bound (`findExchangeableSetAlg_steps_le`).
-/

public section

open Finset Function Matroid QueryComplexity Relation Set

namespace Papers.arxiv_2507_12100

/-! ### 1. Base Partitions and Pairwise Exchange Digraph -/

section BasePartition

variable {ι α : Type*} {M : Matroid α} {B : ι → Set α}

/-- A family `B : ι → Set α` is a base partition of `M` if every `B i` is a base of `M`, the
bases are pairwise disjoint, and their union is the ground set `M.E`. -/
def IsBasePartition (M : Matroid α) (B : ι → Set α) : Prop :=
  (∀ i, M.IsBase (B i)) ∧ Pairwise (Disjoint on B) ∧ (⋃ i, B i) = M.E

theorem isBasePartition_def (M : Matroid α) (B : ι → Set α) :
    IsBasePartition M B =
      ((∀ i, M.IsBase (B i)) ∧ Pairwise (Disjoint on B) ∧ (⋃ i, B i) = M.E) := by rfl

@[simp, grind =]
theorem isBasePartition_iff :
    IsBasePartition M B ↔
      (∀ i, M.IsBase (B i)) ∧ Pairwise (Disjoint on B) ∧ (⋃ i, B i) = M.E := Iff.rfl

theorem IsBasePartition.isBase (h : IsBasePartition M B) (i : ι) : M.IsBase (B i) := h.1 i

theorem IsBasePartition.pairwise_disjoint (h : IsBasePartition M B) : Pairwise (Disjoint on B) :=
  h.2.1

theorem IsBasePartition.disjoint_of_ne (h : IsBasePartition M B) {i j : ι} (hij : i ≠ j) :
    Disjoint (B i) (B j) := h.2.1 hij

theorem IsBasePartition.iUnion_eq (h : IsBasePartition M B) : (⋃ i, B i) = M.E := h.2.2

end BasePartition

section PairExchangeDigraph

variable {α : Type*} {M : Matroid α} {B₁ B₂ : Set α} {x y : α}

/-- The pairwise exchange digraph `D(B₁, B₂)` between two bases `B₁` and `B₂` of `M`: an arc
`x → y` goes from `B₁` to `B₂` if `insert y (B₁ \ {x})` is a base, or from `B₂` to `B₁` if
`insert y (B₂ \ {x})` is a base. -/
def pairExchangeDigraph (M : Matroid α) (B₁ B₂ : Set α) : Digraph α where
  Adj x y :=
    (x ∈ B₁ ∧ y ∈ B₂ ∧ M.IsBase (insert y (B₁ \ {x}))) ∨
      (x ∈ B₂ ∧ y ∈ B₁ ∧ M.IsBase (insert y (B₂ \ {x})))

theorem pairExchangeDigraph_def (M : Matroid α) (B₁ B₂ : Set α) :
    pairExchangeDigraph M B₁ B₂ =
      ⟨fun x y ↦ (x ∈ B₁ ∧ y ∈ B₂ ∧ M.IsBase (insert y (B₁ \ {x}))) ∨
        (x ∈ B₂ ∧ y ∈ B₁ ∧ M.IsBase (insert y (B₂ \ {x})))⟩ := by rfl

@[simp, grind =]
theorem pairExchangeDigraph_adj :
    (pairExchangeDigraph M B₁ B₂).Adj x y ↔
      (x ∈ B₁ ∧ y ∈ B₂ ∧ M.IsBase (insert y (B₁ \ {x}))) ∨
        (x ∈ B₂ ∧ y ∈ B₁ ∧ M.IsBase (insert y (B₂ \ {x}))) := Iff.rfl

theorem pairExchangeDigraph_symm (M : Matroid α) (B₁ B₂ : Set α) :
    pairExchangeDigraph M B₁ B₂ = pairExchangeDigraph M B₂ B₁ := by ext x y; simp [or_comm]

theorem pairExchangeDigraph_isLoopless (hdisj : Disjoint B₁ B₂) :
    (pairExchangeDigraph M B₁ B₂).IsLoopless := by
  rw [Digraph.isLoopless_iff]
  rintro x (⟨hx₁, hx₂, -⟩ | ⟨hx₂, hx₁, -⟩) <;> exact Set.disjoint_left.mp hdisj hx₁ hx₂

/-- From a vertex `x ∈ B₁`, arcs of `pairExchangeDigraph M B₁ B₂` coincide with arcs of
`M.exchangeDigraph B₁` landing in `B₂`. -/
theorem pairExchangeDigraph_adj_of_mem_left (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hdisj : Disjoint B₁ B₂) (hx : x ∈ B₁) :
    (pairExchangeDigraph M B₁ B₂).Adj x y ↔ y ∈ B₂ ∧ (M.exchangeDigraph B₁).Adj x y := by
  have hx₂ : x ∉ B₂ := Set.disjoint_left.mp hdisj hx
  rw [pairExchangeDigraph_adj]
  constructor
  · rintro (⟨_, hy₂, hb⟩ | ⟨hx₂', -⟩)
    · exact ⟨hy₂, (hB₁.exchangeDigraph_adj_iff_isBase hx
        ⟨hB₂.subset_ground hy₂, Set.disjoint_right.mp hdisj hy₂⟩).mpr hb⟩
    · exact absurd hx₂' hx₂
  · exact fun ⟨hy₂, hadj⟩ ↦ Or.inl ⟨hx, hy₂, (hB₁.exchangeDigraph_adj_iff_isBase hx
      ⟨hB₂.subset_ground hy₂, Set.disjoint_right.mp hdisj hy₂⟩).mp hadj⟩

/-- From a vertex `x ∈ B₂`, arcs of `pairExchangeDigraph M B₁ B₂` coincide with arcs of
`M.exchangeDigraph B₂` landing in `B₁`. -/
theorem pairExchangeDigraph_adj_of_mem_right (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hdisj : Disjoint B₁ B₂) (hx : x ∈ B₂) :
    (pairExchangeDigraph M B₁ B₂).Adj x y ↔ y ∈ B₁ ∧ (M.exchangeDigraph B₂).Adj x y := by
  rw [pairExchangeDigraph_symm]; exact pairExchangeDigraph_adj_of_mem_left hB₂ hB₁ hdisj.symm hx

end PairExchangeDigraph

/-! ### 2. Exchangeable Sets and Rebalancing API -/

section ExchangeableSet

variable {α : Type*} {M : Matroid α} {B₁ B₂ S S' X : Set α} {t : α}

/-- A set `X ⊆ B₁ ∪ B₂` is exchangeable for bases `B₁` and `B₂` of `M` if both `symmDiff B₁ X`
and `symmDiff B₂ X` are bases of `M`. -/
def IsExchangeableSet (M : Matroid α) (B₁ B₂ X : Set α) : Prop :=
  X ⊆ B₁ ∪ B₂ ∧ M.IsBase (symmDiff B₁ X) ∧ M.IsBase (symmDiff B₂ X)

theorem isExchangeableSet_def (M : Matroid α) (B₁ B₂ X : Set α) :
    IsExchangeableSet M B₁ B₂ X =
      (X ⊆ B₁ ∪ B₂ ∧ M.IsBase (symmDiff B₁ X) ∧ M.IsBase (symmDiff B₂ X)) := by rfl

@[simp, grind =]
theorem isExchangeableSet_iff :
    IsExchangeableSet M B₁ B₂ X ↔
      X ⊆ B₁ ∪ B₂ ∧ M.IsBase (symmDiff B₁ X) ∧ M.IsBase (symmDiff B₂ X) := Iff.rfl

theorem IsExchangeableSet.subset_union (h : IsExchangeableSet M B₁ B₂ X) : X ⊆ B₁ ∪ B₂ := h.1

theorem IsExchangeableSet.symmDiff_left (h : IsExchangeableSet M B₁ B₂ X) :
    M.IsBase (symmDiff B₁ X) := h.2.1

theorem IsExchangeableSet.symmDiff_right (h : IsExchangeableSet M B₁ B₂ X) :
    M.IsBase (symmDiff B₂ X) := h.2.2

/-- Exchangeability is symmetric in `B₁` and `B₂`. -/
theorem IsExchangeableSet.symm (h : IsExchangeableSet M B₁ B₂ X) :
    IsExchangeableSet M B₂ B₁ X :=
  ⟨by simpa [Set.union_comm] using h.1, h.2.2, h.2.1⟩

/-- If `B₁` and `B₂` are disjoint and `X ⊆ B₁ ∪ B₂`, then `symmDiff B₁ X` and `symmDiff B₂ X`
remain disjoint. -/
theorem IsExchangeableSet.disjoint_symmDiff (hdisj : Disjoint B₁ B₂)
    (h : IsExchangeableSet M B₁ B₂ X) :
    Disjoint (symmDiff B₁ X) (symmDiff B₂ X) := by
  rw [Set.disjoint_left]
  intro e he₁ he₂
  rw [Set.mem_symmDiff] at he₁ he₂
  rcases he₁ with ⟨h1, hnX⟩ | ⟨hX, hn1⟩
  · rcases he₂ with ⟨h2, -⟩ | ⟨hX', -⟩
    · exact Set.disjoint_left.mp hdisj h1 h2
    · exact hnX hX'
  · rcases he₂ with ⟨-, hnX⟩ | ⟨-, hn2⟩
    · exact hnX hX
    · rcases h.1 hX with h1 | h2 <;> [exact hn1 h1; exact hn2 h2]

/-- If `B₁` and `B₂` are disjoint and `X ⊆ B₁ ∪ B₂`, then the symmetric differences preserve the
union `B₁ ∪ B₂`. -/
theorem IsExchangeableSet.union_symmDiff (hdisj : Disjoint B₁ B₂)
    (h : IsExchangeableSet M B₁ B₂ X) :
    symmDiff B₁ X ∪ symmDiff B₂ X = B₁ ∪ B₂ := by
  ext e; simp only [Set.mem_union, Set.mem_symmDiff]
  constructor
  · rintro ((⟨h1, -⟩ | ⟨hX, -⟩) | (⟨h2, -⟩ | ⟨hX, -⟩))
    · exact Or.inl h1
    · exact h.1 hX
    · exact Or.inr h2
    · exact h.1 hX
  · rintro (h1 | h2)
    · by_cases hX : e ∈ X
      · exact Or.inr (Or.inr ⟨hX, Set.disjoint_left.mp hdisj h1⟩)
      · exact Or.inl (Or.inl ⟨h1, hX⟩)
    · by_cases hX : e ∈ X
      · exact Or.inl (Or.inr ⟨hX, Set.disjoint_right.mp hdisj h2⟩)
      · exact Or.inr (Or.inl ⟨h2, hX⟩)

private lemma symmDiff_eq_sdiff_union_inter {B₁ B₂ X : Set α} (hdisj : Disjoint B₁ B₂)
    (hsub : X ⊆ B₁ ∪ B₂) :
    symmDiff B₁ X = (B₁ \ (X ∩ B₁)) ∪ (X ∩ B₂) := by
  ext e; simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
  constructor
  · rintro (⟨h1, hnX⟩ | ⟨hX, hn1⟩)
    · exact Or.inl ⟨h1, fun h ↦ hnX h.1⟩
    · exact Or.inr ⟨hX, (hsub hX).resolve_left hn1⟩
  · rintro (⟨h1, hnot⟩ | ⟨hX, h2⟩)
    · exact Or.inl ⟨h1, fun hX ↦ hnot ⟨hX, h1⟩⟩
    · exact Or.inr ⟨hX, Set.disjoint_right.mp hdisj h2⟩

/-- An exchangeable set `X` for disjoint bases `B₁, B₂` of a finite-rank matroid meets `B₁` and
`B₂` in the same number of elements. -/
theorem IsExchangeableSet.ncard_inter_eq [M.RankFinite] (hB₁ : M.IsBase B₁)
    (hdisj : Disjoint B₁ B₂) (hX : IsExchangeableSet M B₁ B₂ X) :
    (X ∩ B₁).ncard = (X ∩ B₂).ncard := by
  have heq := symmDiff_eq_sdiff_union_inter hdisj hX.subset_union
  have hdisj' : Disjoint (B₁ \ (X ∩ B₁)) (X ∩ B₂) :=
    hdisj.mono Set.sdiff_subset inter_subset_right
  have hcard₁ : (B₁ \ (X ∩ B₁)).ncard + (X ∩ B₁).ncard = B₁.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset inter_subset_right hB₁.finite
  have hcard₂ : (B₁ \ (X ∩ B₁)).ncard + (X ∩ B₂).ncard = (symmDiff B₁ X).ncard := by
    rw [heq, Set.ncard_union_eq hdisj' hB₁.finite.sdiff
      (hX.symmDiff_left.finite.subset (heq ▸ Set.subset_union_right))]
  have hrank : B₁.ncard = (symmDiff B₁ X).ncard := by
    rw [hB₁.ncard_eq_rank, hX.symmDiff_left.ncard_eq_rank]
  omega

/-- A set `X` is `(t, S)`-exchangeable for `B₁` and `B₂` if `t ∈ (B₁ ∪ B₂) \ S`, `t ∈ X`,
`X ⊆ insert t S`, and `X` is exchangeable for `B₁` and `B₂`. -/
def IsTExchangeableSet (M : Matroid α) (B₁ B₂ S : Set α) (t : α) (X : Set α) : Prop :=
  t ∈ (B₁ ∪ B₂) \ S ∧ t ∈ X ∧ X ⊆ insert t S ∧ IsExchangeableSet M B₁ B₂ X

/-- Definitional unfolding of `IsTExchangeableSet`. -/
theorem isTExchangeableSet_def (M : Matroid α) (B₁ B₂ S : Set α) (t : α) (X : Set α) :
    IsTExchangeableSet M B₁ B₂ S t X =
      (t ∈ (B₁ ∪ B₂) \ S ∧ t ∈ X ∧ X ⊆ insert t S ∧ IsExchangeableSet M B₁ B₂ X) := by rfl

/-- Characterization of `IsTExchangeableSet`. -/
@[simp, grind =]
theorem isTExchangeableSet_iff :
    IsTExchangeableSet M B₁ B₂ S t X ↔
      t ∈ (B₁ ∪ B₂) \ S ∧ t ∈ X ∧ X ⊆ insert t S ∧ IsExchangeableSet M B₁ B₂ X := Iff.rfl

/-- Extract `t ∈ (B₁ ∪ B₂) \ S` from `IsTExchangeableSet`. -/
theorem IsTExchangeableSet.mem_sdiff (h : IsTExchangeableSet M B₁ B₂ S t X) :
    t ∈ (B₁ ∪ B₂) \ S := h.1

/-- Extract `t ∈ X` from `IsTExchangeableSet`. -/
theorem IsTExchangeableSet.mem (h : IsTExchangeableSet M B₁ B₂ S t X) : t ∈ X := h.2.1

/-- Extract `X ⊆ insert t S` from `IsTExchangeableSet`. -/
theorem IsTExchangeableSet.subset_insert (h : IsTExchangeableSet M B₁ B₂ S t X) :
    X ⊆ insert t S := h.2.2.1

/-- Extract `IsExchangeableSet M B₁ B₂ X` from `IsTExchangeableSet`. -/
theorem IsTExchangeableSet.isExchangeableSet (h : IsTExchangeableSet M B₁ B₂ S t X) :
    IsExchangeableSet M B₁ B₂ X := h.2.2.2

private lemma isTExchangeableSet_inter_S_counts [M.RankFinite] (hB₁ : M.IsBase B₁)
    (hdisj : Disjoint B₁ B₂) (ht : t ∈ B₁ \ S) (hX : IsTExchangeableSet M B₁ B₂ S t X) :
    (X ∩ B₁ ∩ S).ncard + 1 = (X ∩ B₂ ∩ S).ncard := by
  have h1 : X ∩ B₁ = insert t (X ∩ B₁ ∩ S) := by
    ext e; simp only [Set.mem_inter_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨heX, heB₁⟩
      rcases hX.subset_insert heX with rfl | heS
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨heX, heB₁⟩, heS⟩
    · rintro (rfl | ⟨⟨heX, heB₁⟩, -⟩)
      · exact ⟨hX.mem, ht.1⟩
      · exact ⟨heX, heB₁⟩
  have h2 : X ∩ B₂ = X ∩ B₂ ∩ S := by
    ext e; simp only [Set.mem_inter_iff]
    refine ⟨fun ⟨heX, heB₂⟩ ↦ ⟨⟨heX, heB₂⟩, ?_⟩, fun h ↦ h.1⟩
    rcases hX.subset_insert heX with rfl | heS
    · exact absurd heB₂ (Set.disjoint_left.mp hdisj ht.1)
    · exact heS
  have ht_not : t ∉ X ∩ B₁ ∩ S := fun h ↦ ht.2 h.2
  have hcard := hX.isExchangeableSet.ncard_inter_eq hB₁ hdisj
  rw [h1, h2, Set.ncard_insert_of_notMem ht_not
    (hB₁.finite.subset (inter_subset_left.trans inter_subset_right))] at hcard
  exact hcard

/-- Swapping a `(t, S)`-exchangeable set with `t ∈ B₁ \ S` increases `|(B₁ ∆ X) ∩ S|` by `1`. -/
theorem IsTExchangeableSet.ncard_symmDiff_left_inter [M.RankFinite] (hB₁ : M.IsBase B₁)
    (hB₂ : M.IsBase B₂) (hdisj : Disjoint B₁ B₂) (ht : t ∈ B₁ \ S)
    (hX : IsTExchangeableSet M B₁ B₂ S t X) :
    ((symmDiff B₁ X) ∩ S).ncard = (B₁ ∩ S).ncard + 1 := by
  have heq : (symmDiff B₁ X) ∩ S = ((B₁ ∩ S) \ (X ∩ B₁ ∩ S)) ∪ (X ∩ B₂ ∩ S) := by
    rw [symmDiff_eq_sdiff_union_inter hdisj hX.isExchangeableSet.subset_union]
    ext e; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]; tauto
  have hdisj' : Disjoint ((B₁ ∩ S) \ (X ∩ B₁ ∩ S)) (X ∩ B₂ ∩ S) :=
    hdisj.mono (Set.sdiff_subset.trans inter_subset_left)
      (inter_subset_left.trans inter_subset_right)
  have hfin₁ : (B₁ ∩ S).Finite := hB₁.finite.subset inter_subset_left
  have hsub : X ∩ B₁ ∩ S ⊆ B₁ ∩ S := fun _ h ↦ ⟨h.1.2, h.2⟩
  have hdiff := Set.ncard_sdiff_add_ncard_of_subset hsub hfin₁
  have hcnt := isTExchangeableSet_inter_S_counts hB₁ hdisj ht hX
  rw [heq, Set.ncard_union_eq hdisj' hfin₁.sdiff
    (hB₂.finite.subset (inter_subset_left.trans inter_subset_right))]
  omega

/-- Swapping a `(t, S)`-exchangeable set with `t ∈ B₁ \ S` decreases `|(B₂ ∆ X) ∩ S|` by `1`. -/
theorem IsTExchangeableSet.ncard_symmDiff_right_inter [M.RankFinite] (hB₁ : M.IsBase B₁)
    (hB₂ : M.IsBase B₂) (hdisj : Disjoint B₁ B₂) (ht : t ∈ B₁ \ S)
    (hX : IsTExchangeableSet M B₁ B₂ S t X) :
    ((symmDiff B₂ X) ∩ S).ncard + 1 = (B₂ ∩ S).ncard := by
  have heq : (symmDiff B₂ X) ∩ S = ((B₂ ∩ S) \ (X ∩ B₂ ∩ S)) ∪ (X ∩ B₁ ∩ S) := by
    rw [symmDiff_eq_sdiff_union_inter hdisj.symm
      (by simpa [Set.union_comm] using hX.isExchangeableSet.subset_union)]
    ext e; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]; tauto
  have hdisj' : Disjoint ((B₂ ∩ S) \ (X ∩ B₂ ∩ S)) (X ∩ B₁ ∩ S) :=
    hdisj.symm.mono (Set.sdiff_subset.trans inter_subset_left)
      (inter_subset_left.trans inter_subset_right)
  have hfin₂ : (B₂ ∩ S).Finite := hB₂.finite.subset inter_subset_left
  have hsub : X ∩ B₂ ∩ S ⊆ B₂ ∩ S := fun _ h ↦ ⟨h.1.2, h.2⟩
  have hdiff := Set.ncard_sdiff_add_ncard_of_subset hsub hfin₂
  have hcnt := isTExchangeableSet_inter_S_counts hB₁ hdisj ht hX
  rw [heq, Set.ncard_union_eq hdisj' hfin₂.sdiff
    (hB₁.finite.subset (inter_subset_left.trans inter_subset_right))]
  omega

/-- On any set `S'` disjoint from `S` with `t ∉ S'`, swapping a `(t, S)`-exchangeable set leaves
both intersections with `S'` unchanged in cardinality. -/
theorem IsTExchangeableSet.ncard_symmDiff_disjoint_of_notMem (hSS' : Disjoint S S')
    (ht' : t ∉ S') (hX : IsTExchangeableSet M B₁ B₂ S t X) :
    ((symmDiff B₁ X) ∩ S').ncard = (B₁ ∩ S').ncard ∧
      ((symmDiff B₂ X) ∩ S').ncard = (B₂ ∩ S').ncard := by
  have hXS' : ∀ e ∈ S', e ∉ X := fun e heS' heX ↦
    (hX.subset_insert heX).elim (fun h ↦ ht' (h ▸ heS')) (fun h ↦ Set.disjoint_left.mp hSS' h heS')
  have hEq : ∀ B : Set α, (symmDiff B X) ∩ S' = B ∩ S' := fun B ↦ by
    ext e; simp only [Set.mem_inter_iff, Set.mem_symmDiff]
    exact ⟨fun ⟨h, heS'⟩ ↦ ⟨h.elim And.left (fun hX' ↦ absurd hX'.1 (hXS' e heS')), heS'⟩,
      fun ⟨hB, heS'⟩ ↦ ⟨Or.inl ⟨hB, hXS' e heS'⟩, heS'⟩⟩
  exact ⟨by rw [hEq B₁], by rw [hEq B₂]⟩

/-- On any set `S'` disjoint from `S` containing `t ∈ B₁ \ S`, swapping a `(t, S)`-exchangeable
set transfers `t` from `B₁ ∩ S'` to `B₂ ∩ S'`, decreasing `|(B₁ ∆ X) ∩ S'|` by `1` and increasing
`|(B₂ ∆ X) ∩ S'|` by `1`. -/
theorem IsTExchangeableSet.ncard_symmDiff_disjoint_of_mem [M.RankFinite] (hB₁ : M.IsBase B₁)
    (hB₂ : M.IsBase B₂) (hdisj : Disjoint B₁ B₂) (ht : t ∈ B₁ \ S)
    (hSS' : Disjoint S S') (ht' : t ∈ S') (hX : IsTExchangeableSet M B₁ B₂ S t X) :
    ((symmDiff B₁ X) ∩ S').ncard + 1 = (B₁ ∩ S').ncard ∧
      ((symmDiff B₂ X) ∩ S').ncard = (B₂ ∩ S').ncard + 1 := by
  have hXS' : ∀ e ∈ S', e ∈ X ↔ e = t := fun e heS' ↦
    ⟨fun heX ↦ (hX.subset_insert heX).elim id (fun h ↦ absurd heS' (Set.disjoint_left.mp hSS' h)),
      fun h ↦ h ▸ hX.mem⟩
  have h1 : (symmDiff B₁ X) ∩ S' = (B₁ ∩ S') \ {t} := by
    ext e; simp only [Set.mem_inter_iff, Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases heS' : e ∈ S'
    · rw [hXS' e heS']
      exact ⟨fun ⟨h, _⟩ ↦ h.elim (fun ⟨h1, hne⟩ ↦ ⟨⟨h1, heS'⟩, hne⟩)
          (fun ⟨rfl, hn1⟩ ↦ absurd ht.1 hn1),
        fun ⟨⟨h1, _⟩, hne⟩ ↦ ⟨Or.inl ⟨h1, hne⟩, heS'⟩⟩
    · simp [heS']
  have h2 : (symmDiff B₂ X) ∩ S' = insert t (B₂ ∩ S') := by
    ext e; simp only [Set.mem_inter_iff, Set.mem_symmDiff, Set.mem_insert_iff]
    by_cases heS' : e ∈ S'
    · rw [hXS' e heS']
      constructor
      · rintro ⟨⟨h2, _⟩ | ⟨rfl, _⟩, _⟩
        · exact Or.inr ⟨h2, heS'⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨h2, _⟩)
        · exact ⟨Or.inr ⟨rfl, Set.disjoint_left.mp hdisj ht.1⟩, heS'⟩
        · exact ⟨Or.inl ⟨h2, fun h ↦ Set.disjoint_left.mp hdisj ht.1 (h ▸ h2)⟩, heS'⟩
    · exact ⟨fun ⟨_, h⟩ ↦ absurd h heS',
        fun h ↦ h.elim (fun h ↦ absurd (h ▸ ht') heS') (fun ⟨_, h⟩ ↦ absurd h heS')⟩
  have htB₁ : t ∈ B₁ ∩ S' := ⟨ht.1, ht'⟩
  have htB₂ : t ∉ B₂ ∩ S' := fun h ↦ Set.disjoint_left.mp hdisj ht.1 h.1
  exact ⟨by rw [h1, Set.ncard_sdiff_singleton_add_one htB₁ (hB₁.finite.subset inter_subset_left)],
    by rw [h2, Set.ncard_insert_of_notMem htB₂ (hB₂.finite.subset inter_subset_left)]⟩

end ExchangeableSet

/-! ### 3. Cycles and Exchangeable Sets -/

section Cycles

variable {α : Type*} {M : Matroid α} {B₁ B₂ : Set α}

/-- A directed cycle `C` in a digraph `D` is chordless if the only arcs of `D` between vertices
of `C` are the consecutive cycle arcs `C[i] → C[(i + 1) % C.length]`. -/
def IsChordlessCycle (D : Digraph α) (C : List α) : Prop :=
  D.IsDirectedCycle C ∧
    ∀ i j : Fin C.length, D.Adj C[i] C[j] → j.val = (i.val + 1) % C.length

/-- Definitional unfolding of `IsChordlessCycle`. -/
theorem isChordlessCycle_def (D : Digraph α) (C : List α) :
    IsChordlessCycle D C =
      (D.IsDirectedCycle C ∧
        ∀ i j : Fin C.length, D.Adj C[i] C[j] → j.val = (i.val + 1) % C.length) := by rfl

/-- Characterization of `IsChordlessCycle`. -/
@[simp, grind =]
theorem isChordlessCycle_iff {D : Digraph α} {C : List α} :
    IsChordlessCycle D C ↔
      D.IsDirectedCycle C ∧
        ∀ i j : Fin C.length, D.Adj C[i] C[j] → j.val = (i.val + 1) % C.length := Iff.rfl

private def setEqEquiv {s t : Set α} (h : s = t) : ↑s ≃ ↑t where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma isDirectedCycle_adj_mod {D : Digraph α} {C : List α} (hC : D.IsDirectedCycle C)
    (i : Fin C.length) :
    D.Adj C[i] (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega))) := by
  have hchain := List.isChain_iff_getElem.mp hC.isChain
  by_cases hi : i.val + 1 < C.length
  · simpa [Nat.mod_eq_of_lt hi] using hchain i.val hi
  · have hlen : 0 < C.length := List.length_pos_iff.mpr hC.ne_nil
    have hi' : i.val = C.length - 1 := by have := i.isLt; omega
    have hmod : (i.val + 1) % C.length = 0 := by
      rw [show i.val + 1 = C.length by omega, Nat.mod_self]
    have hlast : C[i] = C.getLast hC.ne_nil := by simp [List.getLast_eq_getElem, hi']
    have hhead : C[(i.val + 1) % C.length]'(Nat.mod_lt _ hlen) =
        C.head hC.ne_nil := by simp [hmod, List.head_eq_getElem_zero]
    rw [hlast, hhead]; exact hC.adj_getLast_head

private lemma perm_eq_one_of_le {k : ℕ} (p : Equiv.Perm (Fin k))
    (hle : ∀ r : Fin k, (p r).val ≤ r.val) : p = 1 := by
  have hsum : ∑ r : Fin k, (p r).val = ∑ r : Fin k, r.val :=
    Equiv.sum_comp p (fun r : Fin k ↦ r.val)
  have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun r _ ↦ hle r)).mp hsum
  ext r; exact heq r (Finset.mem_univ r)

private lemma cycle_alternating (hdisj : Disjoint B₁ B₂) {C : List α}
    (hC : (pairExchangeDigraph M B₁ B₂).IsDirectedCycle C)
    (h0 : C[0]'(List.length_pos_iff.mpr hC.ne_nil) ∈ B₁) :
    (∀ i : Fin C.length, (i.val % 2 = 0 → C[i] ∈ B₁) ∧ (i.val % 2 = 1 → C[i] ∈ B₂)) ∧
      C.length % 2 = 0 := by
  have halt : ∀ n (hn : n < C.length),
      (n % 2 = 0 → C[n] ∈ B₁) ∧ (n % 2 = 1 → C[n] ∈ B₂) := by
    intro n; induction n with
    | zero => intro _; exact ⟨fun _ ↦ h0, fun h ↦ by omega⟩
    | succ m ih =>
      intro hm
      have hadj := List.isChain_iff_getElem.mp hC.isChain m hm
      have ⟨ih0, ih1⟩ := ih (by omega)
      refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
      · rcases hadj with ⟨hm1, -⟩ | ⟨_, hnext, -⟩
        · exact absurd (ih1 (by omega)) (Set.disjoint_left.mp hdisj hm1)
        · exact hnext
      · rcases hadj with ⟨_, hnext, -⟩ | ⟨hm2, -⟩
        · exact hnext
        · exact absurd hm2 (Set.disjoint_left.mp hdisj (ih0 (by omega)))
  have hlen : 0 < C.length := List.length_pos_iff.mpr hC.ne_nil
  have hlast_adj : (pairExchangeDigraph M B₁ B₂).Adj C[C.length - 1] C[0] := by
    have := hC.adj_getLast_head
    rwa [List.getLast_eq_getElem, List.head_eq_getElem_zero] at this
  have hlast2 : C[C.length - 1] ∈ B₂ := by
    rcases hlast_adj with ⟨_, h02, -⟩ | ⟨hlast2, -⟩
    · exact absurd h02 (Set.disjoint_left.mp hdisj h0)
    · exact hlast2
  have heven : C.length % 2 = 0 := by
    by_contra hodd
    exact Set.disjoint_left.mp hdisj ((halt (C.length - 1) (by omega)).1 (by omega)) hlast2
  exact ⟨fun i ↦ halt i.val i.isLt, heven⟩

/-- Core unique-matching argument for a cycle in `D(B₁, B₂)` starting in `B₁` with no forward
chords (`j > i + 1`) and no shortcut chords back to `C[0]` (`i + 1 < C.length`). -/
private lemma no_forward_chords_isExchangeable (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hdisj : Disjoint B₁ B₂) {C : List α}
    (hC : (pairExchangeDigraph M B₁ B₂).IsDirectedCycle C)
    (h0 : C[0]'(List.length_pos_iff.mpr hC.ne_nil) ∈ B₁)
    (hnofwd : ∀ i j : Fin C.length, i.val + 1 < j.val →
      ¬ (pairExchangeDigraph M B₁ B₂).Adj C[i] C[j])
    (hno0 : ∀ i : Fin C.length, i.val + 1 < C.length →
      ¬ (pairExchangeDigraph M B₁ B₂).Adj C[i] (C[0]'(List.length_pos_iff.mpr hC.ne_nil))) :
    IsExchangeableSet M B₁ B₂ {v | v ∈ C} := by
  let D := pairExchangeDigraph M B₁ B₂
  let U : Set α := {v | v ∈ C}
  have ⟨halt, heven⟩ := cycle_alternating hdisj hC h0
  have hUsub : U ⊆ B₁ ∪ B₂ := by
    intro v hv; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact if hp : i % 2 = 0 then Or.inl ((halt ⟨i, hi⟩).1 hp)
      else Or.inr ((halt ⟨i, hi⟩).2 (by dsimp; omega))
  let k : ℕ := C.length / 2
  have hlen : C.length = 2 * k := by omega
  have h2k_lt : ∀ r : Fin k, 2 * r.val < C.length := fun r ↦ by have := r.isLt; omega
  have h2k1_lt : ∀ r : Fin k, 2 * r.val + 1 < C.length := fun r ↦ by have := r.isLt; omega
  have hmem_even : ∀ r : Fin k, C[2 * r.val]'(h2k_lt r) ∈ B₁ ∩ U := fun r ↦
    ⟨(halt ⟨2 * r.val, h2k_lt r⟩).1 (by dsimp; omega), List.getElem_mem (h2k_lt r)⟩
  have hmem_odd : ∀ r : Fin k, C[2 * r.val + 1]'(h2k1_lt r) ∈ B₂ ∩ U := fun r ↦
    ⟨(halt ⟨2 * r.val + 1, h2k1_lt r⟩).2 (by dsimp; omega), List.getElem_mem (h2k1_lt r)⟩
  let e₁ : Fin k ≃ ↑(B₁ ∩ U) := Equiv.ofBijective
    (fun r : Fin k ↦ ⟨C[2 * r.val]'(h2k_lt r), hmem_even r⟩)
    ⟨fun r₁ r₂ h ↦ Fin.ext (by
        have := (List.Nodup.getElem_inj_iff hC.nodup).mp (congrArg Subtype.val h); omega),
      fun ⟨v, hv₁, hvU⟩ ↦ by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvU
        have hev : i % 2 = 0 := by
          by_contra hodd
          exact Set.disjoint_left.mp hdisj hv₁ ((halt ⟨i, hi⟩).2 (by dsimp; omega))
        refine ⟨⟨i / 2, by change i / 2 < C.length / 2; omega⟩, Subtype.ext ?_⟩
        dsimp; congr 1; omega⟩
  let e₂ : Fin k ≃ ↑(B₂ ∩ U) := Equiv.ofBijective
    (fun r : Fin k ↦ ⟨C[2 * r.val + 1]'(h2k1_lt r), hmem_odd r⟩)
    ⟨fun r₁ r₂ h ↦ Fin.ext (by
        have := (List.Nodup.getElem_inj_iff hC.nodup).mp (congrArg Subtype.val h); omega),
      fun ⟨v, hv₂, hvU⟩ ↦ by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvU
        have hodd : i % 2 = 1 := by
          by_contra hev
          exact Set.disjoint_left.mp hdisj ((halt ⟨i, hi⟩).1 (by dsimp; omega)) hv₂
        refine ⟨⟨i / 2, by change i / 2 < C.length / 2; omega⟩, Subtype.ext ?_⟩
        dsimp; congr 1; omega⟩
  have hs_a : ∀ B : Set α, B \ symmDiff B U = B ∩ U := fun B ↦ by
    ext x; simp only [Set.mem_sdiff, Set.mem_symmDiff, Set.mem_inter_iff]; tauto
  have hs_b : ∀ {A B : Set α}, Disjoint A B → U ⊆ A ∪ B → symmDiff A U \ A = B ∩ U :=
    fun {A B} hAB hsub ↦ by
      ext x; simp only [Set.mem_sdiff, Set.mem_symmDiff, Set.mem_inter_iff]
      exact ⟨fun ⟨h, hnA⟩ ↦ h.elim (fun ⟨hA, _⟩ ↦ absurd hA hnA)
          (fun ⟨hU, _⟩ ↦ ⟨(hsub hU).resolve_left hnA, hU⟩),
        fun ⟨hB, hU⟩ ↦ ⟨Or.inr ⟨hU, Set.disjoint_right.mp hAB hB⟩, Set.disjoint_right.mp hAB hB⟩⟩
  have hs1a := hs_a B₁
  have hs1b := hs_b hdisj hUsub
  have hs2a := hs_a B₂
  have hs2b := hs_b hdisj.symm (by simpa [Set.union_comm] using hUsub)
  have hfinU : U.Finite := C.finite_toSet
  have hbase₁ : M.IsBase (symmDiff B₁ U) := by
    refine hB₁.isBase_of_unique_exchangeMatching (hfinU.subset (hs1a ▸ inter_subset_right)) ?_
    rw [Matroid.isUniqueExchangeMatching_iff]
    let c₁ := setEqEquiv hs1a
    let c₂ := setEqEquiv hs1b
    let f₁ := (c₁.trans e₁.symm).trans (e₂.trans c₂.symm)
    refine ⟨f₁, Matroid.isExchangeMatching_iff.mpr fun x ↦ ?_, fun g hg ↦ ?_⟩
    · set r := e₁.symm (c₁ x)
      have hx : x.1 = C[2 * r.val]'(h2k_lt r) :=
        congrArg Subtype.val (e₁.apply_symm_apply (c₁ x)).symm
      rw [hx]; exact ((pairExchangeDigraph_adj_of_mem_left hB₁ hB₂ hdisj (hmem_even r).1).mp
        (List.isChain_iff_getElem.mp hC.isChain (2 * r.val) (h2k1_lt r))).2
    · dsimp only at hg; rw [Matroid.isExchangeMatching_iff] at hg
      let p : Equiv.Perm (Fin k) := ((e₁.trans c₁.symm).trans g).trans (c₂.trans e₂.symm)
      have hp1 : p = 1 := perm_eq_one_of_le p fun r ↦ by
        by_contra hgt
        have hgx : (g (c₁.symm (e₁ r))).1 = C[2 * (p r).val + 1]'(h2k1_lt (p r)) :=
          congrArg Subtype.val (e₂.apply_symm_apply (c₂ (g (c₁.symm (e₁ r))))).symm
        exact hnofwd ⟨2 * r.val, h2k_lt r⟩ ⟨2 * (p r).val + 1, h2k1_lt (p r)⟩
          (by change 2 * r.val + 1 < 2 * (p r).val + 1; omega)
          ((pairExchangeDigraph_adj_of_mem_left hB₁ hB₂ hdisj (hmem_even r).1).mpr
            ⟨(hmem_odd (p r)).1, hgx ▸ hg (c₁.symm (e₁ r))⟩)
      ext x
      simpa [p, f₁, c₁, c₂, setEqEquiv] using
        congrArg (fun q : Equiv.Perm (Fin k) ↦ (e₂ (q (e₁.symm (c₁ x)))).1) hp1
  have hbase₂ : M.IsBase (symmDiff B₂ U) := by
    refine hB₂.isBase_of_unique_exchangeMatching (hfinU.subset (hs2a ▸ inter_subset_right)) ?_
    rw [Matroid.isUniqueExchangeMatching_iff]
    have : NeZero k := ⟨by have := List.length_pos_iff.mpr hC.ne_nil; omega⟩
    let shift : Equiv.Perm (Fin k) := Equiv.addRight (1 : Fin k)
    have hsh_val : ∀ r : Fin k, (shift r).val = (r.val + 1) % k := fun r ↦ by
      change (r + (1 : Fin k)).val = (r.val + 1) % k
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    let d₁ := setEqEquiv hs2a
    let d₂ := setEqEquiv hs2b
    let f₂ := ((d₁.trans e₂.symm).trans shift).trans (e₁.trans d₂.symm)
    refine ⟨f₂, Matroid.isExchangeMatching_iff.mpr fun x ↦ ?_, fun g hg ↦ ?_⟩
    · set r := e₂.symm (d₁ x)
      have hx : x.1 = C[2 * r.val + 1]'(h2k1_lt r) :=
        congrArg Subtype.val (e₂.apply_symm_apply (d₁ x)).symm
      have hidx : 2 * (shift r).val = (2 * r.val + 1 + 1) % C.length := by
        rw [hsh_val r]
        by_cases h : r.val + 1 < k
        · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]; omega
        · have hr : r.val + 1 = k := by have := r.isLt; omega
          rw [hr, Nat.mod_self, show 2 * r.val + 1 + 1 = C.length by omega, Nat.mod_self]
      have hadj : D.Adj C[2 * r.val + 1] C[2 * (shift r).val] := by
        have h1 := isDirectedCycle_adj_mod hC ⟨2 * r.val + 1, h2k1_lt r⟩
        have hget : C[2 * (shift r).val]'(h2k_lt (shift r)) =
            C[(2 * r.val + 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by congr 1
        rwa [hget]
      rw [hx]
      exact ((pairExchangeDigraph_adj_of_mem_right hB₁ hB₂ hdisj (hmem_odd r).1).mp hadj).2
    · dsimp only at hg; rw [Matroid.isExchangeMatching_iff] at hg
      let q : Equiv.Perm (Fin k) :=
        (((e₂.trans d₁.symm).trans g).trans (d₂.trans e₁.symm)).trans shift.symm
      have hq1 : q = 1 := perm_eq_one_of_le q fun r ↦ by
        by_contra hgt
        have hgx : (g (d₁.symm (e₂ r))).1 = C[2 * (shift (q r)).val]'(h2k_lt (shift (q r))) := by
          have h1 : shift (q r) = e₁.symm (d₂ (g (d₁.symm (e₂ r)))) := by simp [q]
          exact congrArg Subtype.val (h1 ▸ (e₁.apply_symm_apply _).symm)
        have hadj_D : D.Adj C[2 * r.val + 1] C[2 * (shift (q r)).val] :=
          (pairExchangeDigraph_adj_of_mem_right hB₁ hB₂ hdisj (hmem_odd r).1).mpr
            ⟨(hmem_even (shift (q r))).1, hgx ▸ hg (d₁.symm (e₂ r))⟩
        by_cases hqlast : (q r).val + 1 < k
        · have hsh : (shift (q r)).val = (q r).val + 1 := by
            rw [hsh_val, Nat.mod_eq_of_lt hqlast]
          exact hnofwd ⟨2 * r.val + 1, h2k1_lt r⟩
            ⟨2 * (shift (q r)).val, h2k_lt (shift (q r))⟩
            (by change 2 * r.val + 1 + 1 < 2 * (shift (q r)).val; omega) hadj_D
        · have hsh0 : (shift (q r)).val = 0 := by
            rw [hsh_val, show (q r).val + 1 = k by have := (q r).isLt; omega, Nat.mod_self]
          have h0eq : C[2 * (shift (q r)).val]'(h2k_lt (shift (q r))) =
              C[0]'(List.length_pos_iff.mpr hC.ne_nil) := by congr 1; omega
          exact hno0 ⟨2 * r.val + 1, h2k1_lt r⟩
            (by change 2 * r.val + 1 + 1 < C.length; have := (q r).isLt; omega) (h0eq ▸ hadj_D)
      ext x
      simpa [q, f₂, d₁, d₂, setEqEquiv] using
        congrArg (fun p : Equiv.Perm (Fin k) ↦ (e₁ (shift (p (e₂.symm (d₁ x))))).1) hq1
  exact ⟨hUsub, hbase₁, hbase₂⟩

private lemma isChain_append_of_adj {R : α → α → Prop} {L₁ L₂ : List α}
    (h₁ : L₁.IsChain R) (h₂ : L₂.IsChain R) (hne₁ : L₁ ≠ []) (hne₂ : L₂ ≠ [])
    (hadj : R (L₁.getLast hne₁) (L₂.head hne₂)) :
    (L₁ ++ L₂).IsChain R := by
  induction L₁ with
  | nil => exact absurd rfl hne₁
  | cons a t ih =>
    cases t with
    | nil =>
      cases L₂ with
      | nil => exact absurd rfl hne₂
      | cons b s => exact List.IsChain.cons_cons (by simpa using hadj) h₂
    | cons b t' =>
      exact List.IsChain.cons_cons (List.isChain_cons_cons.mp h₁).1
        (ih (List.isChain_cons_cons.mp h₁).2 (List.cons_ne_nil _ _) (by simpa using hadj))

private lemma no_forward_chords_isExchangeable_wlog (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hdisj : Disjoint B₁ B₂) {C : List α}
    (hC : (pairExchangeDigraph M B₁ B₂).IsDirectedCycle C)
    (hnofwd : ∀ i j : Fin C.length, i.val + 1 < j.val →
      ¬ (pairExchangeDigraph M B₁ B₂).Adj C[i] C[j])
    (hno0 : ∀ i : Fin C.length, i.val + 1 < C.length →
      ¬ (pairExchangeDigraph M B₁ B₂).Adj C[i] (C[0]'(List.length_pos_iff.mpr hC.ne_nil))) :
    IsExchangeableSet M B₁ B₂ {v | v ∈ C} := by
  have hlen : 0 < C.length := List.length_pos_iff.mpr hC.ne_nil
  rcases isDirectedCycle_adj_mod hC ⟨0, hlen⟩ with ⟨h0₁, -⟩ | ⟨h0₂, -⟩
  · exact no_forward_chords_isExchangeable hB₁ hB₂ hdisj hC h0₁ hnofwd hno0
  · rw [pairExchangeDigraph_symm] at hC
    exact (no_forward_chords_isExchangeable hB₂ hB₁ hdisj.symm hC h0₂
      (by simpa [pairExchangeDigraph_symm] using hnofwd)
      (by simpa [pairExchangeDigraph_symm] using hno0)).symm

private lemma length_lt_of_ssubset_nodup {L₁ L₂ : List α} (h₁ : L₁.Nodup) (h₂ : L₂.Nodup)
    (hss : {v | v ∈ L₁} ⊂ {v | v ∈ L₂}) : L₁.length < L₂.length := by
  classical
  have hfc : L₁.toFinset ⊂ L₂.toFinset := Finset.ssubset_iff_subset_ne.mpr
    ⟨fun v hv ↦ List.mem_toFinset.mpr (hss.1 (List.mem_toFinset.mp hv)), fun heq ↦
      hss.2 fun v hv ↦ List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr hv)⟩
  have hcard := Finset.card_lt_card hfc
  rwa [List.toFinset_card_of_nodup h₁, List.toFinset_card_of_nodup h₂] at hcard

/-- **Lemma (`lem:minimalCycleExchange`)**: the vertex set of any chordless cycle in
`D(B₁, B₂)` is exchangeable for disjoint bases `B₁` and `B₂`. -/
theorem minimalCycle_isExchangeable (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hdisj : Disjoint B₁ B₂) {C : List α}
    (hC : IsChordlessCycle (pairExchangeDigraph M B₁ B₂) C) :
    IsExchangeableSet M B₁ B₂ {v | v ∈ C} := by
  have hlen : 0 < C.length := List.length_pos_iff.mpr hC.1.ne_nil
  refine no_forward_chords_isExchangeable_wlog hB₁ hB₂ hdisj hC.1 (fun i j hlt hadj ↦ ?_)
    (fun i hlt hadj ↦ ?_)
  · have := hC.2 i j hadj; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  · have := hC.2 i ⟨0, hlen⟩ hadj; dsimp only at this; rw [Nat.mod_eq_of_lt hlt] at this; omega

/-- **Lemma (`lem:CycleImpliesExchangibility`, part 2)**: if `C` is a directed cycle in `D(B₁, B₂)`
containing `t` such that no directed cycle `C'` contains `t` with vertex set strictly contained in
`{v | v ∈ C}`, then `{v | v ∈ C}` is exchangeable for `B₁` and `B₂`. -/
theorem minimalCycle_containing_isExchangeable (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hdisj : Disjoint B₁ B₂) {C : List α} {t : α}
    (hC : (pairExchangeDigraph M B₁ B₂).IsDirectedCycle C) (ht : t ∈ C)
    (hmin : ∀ C' : List α, (pairExchangeDigraph M B₁ B₂).IsDirectedCycle C' → t ∈ C' →
      ¬ ({v | v ∈ C'} ⊂ {v | v ∈ C})) :
    IsExchangeableSet M B₁ B₂ {v | v ∈ C} := by
  classical
  let R := C.rotate (C.idxOf t)
  have hR : (pairExchangeDigraph M B₁ B₂).IsDirectedCycle R := hC.rotate _
  have hRset : {v | v ∈ R} = {v | v ∈ C} := by ext v; simp [R]
  have hRlen : 0 < R.length := List.length_pos_iff.mpr hR.ne_nil
  have hidx : C.idxOf t < C.length := List.idxOf_lt_length_of_mem ht
  have hR0 : R[0] = t := by simp [R, List.getElem_rotate, Nat.mod_eq_of_lt hidx]
  rw [← hRset]
  have hminR : ∀ C' : List α, (pairExchangeDigraph M B₁ B₂).IsDirectedCycle C' → R[0] ∈ C' →
      ¬ ({v | v ∈ C'} ⊂ {v | v ∈ R}) := by simpa [hR0, hRset] using hmin
  have hss : ∀ {C' : List α}, C'.Sublist R → C'.length < R.length →
      {v | v ∈ C'} ⊂ {v | v ∈ R} := fun {C'} hsub hlt ↦
    ⟨fun _ hv ↦ hsub.subset hv, fun hrev ↦ by
      have hc := Finset.card_le_card (s := R.toFinset) (t := C'.toFinset)
        fun _ hv ↦ List.mem_toFinset.mpr (hrev (List.mem_toFinset.mp hv))
      rw [List.toFinset_card_of_nodup hR.nodup,
        List.toFinset_card_of_nodup (hR.nodup.sublist hsub)] at hc; omega⟩
  refine no_forward_chords_isExchangeable_wlog hB₁ hB₂ hdisj hR (fun i j hlt hadj ↦ ?_)
    (fun i hlt hadj ↦ ?_)
  · let C' := R.take (i.val + 1) ++ R.drop j.val
    have hne₁ : R.take (i.val + 1) ≠ [] := by intro h; simpa using congrArg List.length h
    have hne₂ : R.drop j.val ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
    have hne' : C' ≠ [] := List.append_ne_nil_of_left_ne_nil hne₁ _
    have hsub : C'.Sublist R := by
      have hdrop := List.take_append_drop (j.val - (i.val + 1)) (R.drop (i.val + 1))
      rw [List.drop_drop, show i.val + 1 + (j.val - (i.val + 1)) = j.val by omega] at hdrop
      have h1 : R = R.take (i.val + 1) ++
          ((R.drop (i.val + 1)).take (j.val - (i.val + 1)) ++ R.drop j.val) := by
        rw [hdrop, List.take_append_drop]
      exact h1 ▸ List.Sublist.append_left (List.sublist_append_right _ _) _
    have hch' := isChain_append_of_adj (hR.isChain.take _) (hR.isChain.drop _) hne₁ hne₂ (by
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
      simpa [List.length_take_of_le (by omega : i.val + 1 ≤ R.length)] using hadj)
    have hhead' : C'.head hne' = R[0] := by
      rw [List.head_append_of_ne_nil hne₁, List.head_eq_getElem_zero]; simp
    have hclose : (pairExchangeDigraph M B₁ B₂).Adj (C'.getLast hne') (C'.head hne') := by
      rw [List.getLast_append_of_ne_nil _ hne₂, List.getLast_drop, hhead',
        ← List.head_eq_getElem_zero (hl := hR.ne_nil)]
      exact hR.adj_getLast_head
    have hlen' : C'.length < R.length := by
      simp [C', List.length_take_of_le (by omega : i.val + 1 ≤ R.length)]; omega
    exact hminR C' ⟨hne', hR.nodup.sublist hsub, hch', hclose⟩ (hhead' ▸ List.head_mem hne')
      (hss hsub hlen')
  · let C' := R.take (i.val + 1)
    have hne' : C' ≠ [] := by intro h; simpa [C'] using congrArg List.length h
    have hl : C'.length = i.val + 1 := List.length_take_of_le (by omega)
    have hhead' : C'.head hne' = R[0] := by rw [List.head_eq_getElem_zero]; simp [C']
    exact hminR C' ⟨hne', hR.nodup.sublist (List.take_sublist _ _), hR.isChain.take _, by
        rw [List.getLast_eq_getElem, hhead']; simpa [C', hl] using hadj⟩
      (hhead' ▸ List.head_mem hne') (hss (List.take_sublist _ _) (by omega))

/-- **Lemma (`lem:CycleImpliesExchangibility`, part 1)**: every directed cycle `C` in `D(B₁, B₂)`
containing `t` contains an exchangeable subset `U ⊆ {v | v ∈ C}` with `t ∈ U`. -/
theorem cycle_exists_isExchangeable (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hdisj : Disjoint B₁ B₂) {C : List α} {t : α}
    (hC : (pairExchangeDigraph M B₁ B₂).IsDirectedCycle C) (ht : t ∈ C) :
    ∃ U ⊆ {v | v ∈ C}, t ∈ U ∧ IsExchangeableSet M B₁ B₂ U := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ C' : List α, (pairExchangeDigraph M B₁ B₂).IsDirectedCycle C' ∧
      t ∈ C' ∧ {v | v ∈ C'} ⊆ {v | v ∈ C} ∧ C'.length = n
  have hex : ∃ n, P n := ⟨C.length, C, hC, ht, subset_rfl, rfl⟩
  obtain ⟨C₀, hC₀, ht₀, hsub₀, hlen₀⟩ := Nat.find_spec hex
  exact ⟨{v | v ∈ C₀}, hsub₀, ht₀,
    minimalCycle_containing_isExchangeable hB₁ hB₂ hdisj hC₀ ht₀ fun C' hC' ht' hss ↦
      Nat.find_min hex (hlen₀ ▸ length_lt_of_ssubset_nodup hC'.nodup hC₀.nodup hss)
        ⟨C', hC', ht', hss.1.trans hsub₀, rfl⟩⟩

end Cycles

/-! ### 4. Existence of a `(t, S)`-Exchangeable Set (`thm:exchangable`) -/

section Existence

variable {α : Type*} {M : Matroid α} {B₁ B₂ S : Set α}

private lemma exists_isDirectedPathFromTo_of_reflTransGen {W : Type*} {D : Digraph W} {u v : W}
    (h : ReflTransGen D.Adj u v) : ∃ P : List W, D.IsDirectedPathFromTo P u v := by
  classical
  induction h with
  | refl => exact ⟨[u], Digraph.isDirectedPath_singleton D u, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨P, hP, hhead, hlast⟩ := ih
    by_cases hc : c ∈ P
    · let idx := P.idxOf c
      have hidx : idx < P.length := List.idxOf_lt_length_of_mem hc
      let Q := P.take (idx + 1)
      have hQ : D.IsDirectedPath Q := hP.take (by omega)
      have hQhead : Q.head? = some u := by
        cases P with
        | nil => exact absurd rfl hP.ne_nil
        | cons a t => simpa [Q] using hhead
      have hQlast : Q.getLast? = some c := by
        rw [List.getLast?_eq_some_getLast hQ.ne_nil, List.getLast_eq_getElem]
        have hl : Q.length = idx + 1 := List.length_take_of_le (by omega)
        simp only [Q, hl, Nat.add_sub_cancel, List.getElem_take, Option.some.injEq]
        exact List.getElem_idxOf hidx
      exact ⟨Q, hQ, hQhead, hQlast⟩
    · let Q := P ++ [c]
      have hne : Q ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hnd : Q.Nodup := List.nodup_append.mpr
        ⟨hP.nodup, List.nodup_singleton c, fun x hx y hy hxy ↦ by
          subst hxy; exact hc (List.mem_singleton.mp hy ▸ hx)⟩
      have hch : Q.IsChain D.Adj := by
        refine isChain_append_of_adj hP.isChain (List.isChain_singleton c) hP.ne_nil
          (List.cons_ne_nil _ _) ?_
        have hl : P.getLast hP.ne_nil = b :=
          Option.some_injective _ (by rw [← List.getLast?_eq_some_getLast hP.ne_nil, hlast])
        simpa [hl] using hbc
      exact ⟨Q, ⟨hne, hnd, hch⟩, by rw [List.head?_append_of_ne_nil _ hP.ne_nil]; exact hhead,
        by simp [Q]⟩

/-- **Claim 1 (`claim:1`)**: for disjoint bases `B₁, B₂` of `M` and any subset `K`, every
`t ∈ (B₁ \ (B₁ ∩ K)) \ M.closure (B₂ \ (B₂ ∩ K))` has an in-neighbor `x ∈ B₂ ∩ K` in
`pairExchangeDigraph M B₁ B₂`. -/
theorem exists_inNeighbor_of_notMem_closure (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hdisj : Disjoint B₁ B₂) {K : Set α} {t : α}
    (ht : t ∈ (B₁ \ (B₁ ∩ K)) \ M.closure (B₂ \ (B₂ ∩ K))) :
    ∃ x ∈ B₂ ∩ K, (pairExchangeDigraph M B₁ B₂).Adj x t := by
  obtain ⟨htH₁, ht_ncl⟩ := ht
  by_contra hno; push Not at hno
  have hcl := hB₂.mem_closure_inNeighbors_exchangeDigraph
    ⟨hB₁.subset_ground htH₁.1, Set.disjoint_left.mp hdisj htH₁.1⟩
  refine ht_ncl (M.closure_subset_closure (fun x hx ↦ ?_) hcl)
  have hxB₂ : x ∈ B₂ := (Matroid.exchangeDigraph_adj.mp hx).1
  exact ⟨hxB₂, fun hxK₂ ↦ hno x hxK₂
    ((pairExchangeDigraph_adj_of_mem_right hB₁ hB₂ hdisj hxB₂).mpr ⟨htH₁.1, hx⟩)⟩

/-- **Claim 2 (`claim:2`)**: for disjoint bases `B₁, B₂` of a finite-rank matroid `M` and any
subset `K` with `|B₁ ∩ K| < |B₂ ∩ K|`, there exist `t ∈ (B₁ \ (B₁ ∩ K)) \ M.closure (B₂ \ (B₂ ∩ K))`
and `y ∈ B₂ ∩ K` with an arc `t → y` in `pairExchangeDigraph M B₁ B₂`. -/
theorem exists_outNeighbor_of_ncard_inter_lt [M.RankFinite] (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hdisj : Disjoint B₁ B₂) {K : Set α} (hKlt : (B₁ ∩ K).ncard < (B₂ ∩ K).ncard) :
    ∃ t ∈ (B₁ \ (B₁ ∩ K)) \ M.closure (B₂ \ (B₂ ∩ K)),
      ∃ y ∈ B₂ ∩ K, (pairExchangeDigraph M B₁ B₂).Adj t y := by
  classical
  let K₁ := B₁ ∩ K; let K₂ := B₂ ∩ K; let H₁ := B₁ \ K₁; let H₂ := B₂ \ K₂
  change K₁.ncard < K₂.ncard at hKlt
  by_contra hno; push Not at hno
  have hK₂cl : K₂ ⊆ M.closure (K₁ ∪ H₂) := fun y hyK₂ ↦ by
    have hcl := hB₁.mem_closure_inNeighbors_exchangeDigraph
      ⟨hB₂.subset_ground hyK₂.1, Set.disjoint_right.mp hdisj hyK₂.1⟩
    have hy1 : y ∈ M.closure (K₁ ∪ M.closure H₂) := M.closure_subset_closure (fun t ht ↦ by
      have htB₁ : t ∈ B₁ := (Matroid.exchangeDigraph_adj.mp ht).1
      have hadj := (pairExchangeDigraph_adj_of_mem_left hB₁ hB₂ hdisj htB₁).mpr ⟨hyK₂.1, ht⟩
      exact if htK₁ : t ∈ K₁ then Or.inl htK₁
        else Or.inr (by_contra fun ht_ncl ↦ hno t ⟨⟨htB₁, htK₁⟩, ht_ncl⟩ y hyK₂ hadj)) hcl
    have heq : M.closure (K₁ ∪ M.closure H₂) = M.closure (K₁ ∪ H₂) := subset_antisymm
      ((M.closure_subset_closure (Set.union_subset
        (M.subset_closure_of_subset' Set.subset_union_left
          (inter_subset_left.trans hB₁.subset_ground))
        (M.closure_subset_closure Set.subset_union_right))).trans_eq (M.closure_closure _))
      (M.closure_subset_closure (Set.union_subset_union_right K₁
        (M.subset_closure H₂ (Set.sdiff_subset.trans hB₂.subset_ground))))
    exact heq ▸ hy1
  have hB₂cl : B₂ ⊆ M.closure (K₁ ∪ H₂) := fun y hyB₂ ↦
    if hyK₂ : y ∈ K₂ then hK₂cl hyK₂
    else M.subset_closure_of_subset' Set.subset_union_right
      (Set.sdiff_subset.trans hB₂.subset_ground) ⟨hyB₂, hyK₂⟩
  have hrk1 : B₂.ncard ≤ M.rk (K₁ ∪ H₂) := by
    calc B₂.ncard = M.rk B₂ := hB₂.indep.rk_eq_ncard.symm
      _ ≤ M.rk (M.closure (K₁ ∪ H₂)) := M.rk_mono hB₂cl
      _ = M.rk (K₁ ∪ H₂) := M.rk_closure_eq _
  have hsub := M.rk_submod K₁ H₂
  rw [(hB₁.indep.subset inter_subset_left).rk_eq_ncard,
    (hB₂.indep.subset Set.sdiff_subset).rk_eq_ncard] at hsub
  change M.rk (K₁ ∩ H₂) + M.rk (K₁ ∪ H₂) ≤ K₁.ncard + H₂.ncard at hsub
  have hB₂card : H₂.ncard + K₂.ncard = B₂.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset inter_subset_left hB₂.finite
  omega

/-- Core SCC + closure argument from `thm:exchangable`: whenever `|B₁ ∩ S| < |B₂ ∩ S|`, there
exists `t ∈ B₁ \ S` and a directed cycle `C` in `D(B₁, B₂)` with `t ∈ C` and `C ⊆ insert t S`. -/
private lemma exists_cycle_of_ncard_lt [M.RankFinite] (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hdisj : Disjoint B₁ B₂) (hlt : (B₁ ∩ S).ncard < (B₂ ∩ S).ncard) :
    ∃ t ∈ B₁ \ S, ∃ C : List α,
      (pairExchangeDigraph M B₁ B₂).IsDirectedCycle C ∧ t ∈ C ∧ ∀ v ∈ C, v ∈ insert t S := by
  classical
  let D := pairExchangeDigraph M B₁ B₂
  let V : Set α := S ∩ (B₁ ∪ B₂)
  have hVfin : V.Finite := (hB₁.finite.union hB₂.finite).subset inter_subset_right
  let _ : Fintype V := hVfin.fintype
  let D_V : Digraph V := D.induce V
  let _ : Fintype D_V.SCC := Fintype.ofSurjective D_V.toSCC D_V.toSCC_surjective
  have hsum_card : ∀ (B : Set α), B ⊆ B₁ ∪ B₂ →
      ∑ K : D_V.SCC, (K.finset.filter (fun v : V ↦ v.1 ∈ B)).card = (B ∩ S).ncard := by
    intro B hBsub
    have hdisjK : Set.PairwiseDisjoint (↑(Finset.univ : Finset D_V.SCC) : Set D_V.SCC)
        (fun K : D_V.SCC ↦ K.finset.filter (fun v : V ↦ v.1 ∈ B)) := fun _ _ _ _ hne ↦
      (Digraph.SCC.disjoint_finset_of_ne hne).mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)
    rw [← Finset.card_biUnion hdisjK]
    have hbiU : (Finset.univ : Finset D_V.SCC).biUnion
        (fun K : D_V.SCC ↦ K.finset.filter (fun v : V ↦ v.1 ∈ B)) =
        Finset.univ.filter (fun v : V ↦ v.1 ∈ B) := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨_, _, hvB⟩ ↦ hvB, fun hvB ↦ ⟨D_V.toSCC v, by simp, hvB⟩⟩
    rw [hbiU]
    have himg : ((Finset.univ.filter (fun v : V ↦ v.1 ∈ B)).image Subtype.val : Set α) =
        B ∩ S := by
      ext x
      simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
        Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨x, hxS, _⟩, hxB, rfl⟩; exact ⟨hxB, hxS⟩
      · rintro ⟨hxB, hxS⟩; exact ⟨⟨x, hxS, hBsub hxB⟩, hxB, rfl⟩
    rw [← himg, Set.ncard_coe_finset, Finset.card_image_of_injective _ Subtype.val_injective]
  have hsum_lt :
      ∑ K : D_V.SCC, (K.finset.filter (fun v : V ↦ v.1 ∈ B₁)).card <
        ∑ K : D_V.SCC, (K.finset.filter (fun v : V ↦ v.1 ∈ B₂)).card := by
    rw [hsum_card B₁ Set.subset_union_left, hsum_card B₂ Set.subset_union_right]; exact hlt
  obtain ⟨K_scc, -, hKlt_fin⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  let K : Set α := Subtype.val '' K_scc.carrier
  have hKsubS : K ⊆ S := by rintro _ ⟨v, -, rfl⟩; exact v.2.1
  have hKi_card : ∀ (B : Set α),
      (K_scc.finset.filter (fun v : V ↦ v.1 ∈ B)).card = (B ∩ K).ncard := fun B ↦ by
    have himg : ((K_scc.finset.filter (fun v : V ↦ v.1 ∈ B)).image Subtype.val : Set α) =
        B ∩ K := by
      ext x
      simp only [Finset.coe_image, Finset.coe_filter, Digraph.SCC.mem_finset, Set.mem_image,
        Set.mem_ofPred_eq, Set.mem_inter_iff, K, Digraph.SCC.mem_carrier]
      constructor
      · rintro ⟨v, ⟨hvK, hvB⟩, rfl⟩; exact ⟨hvB, v, hvK, rfl⟩
      · rintro ⟨hxB, v, hvK, rfl⟩; exact ⟨v, ⟨hvK, hxB⟩, rfl⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, ← Set.ncard_coe_finset, himg]
  have hKlt : (B₁ ∩ K).ncard < (B₂ ∩ K).ncard := by
    rw [← hKi_card B₁, ← hKi_card B₂]; exact hKlt_fin
  -- Assemble the cycle in `K ∪ {t}` and prove `t ∉ S`.
  obtain ⟨t, ⟨htH₁, ht_ncl⟩, y, hyK₂, hty⟩ :=
    exists_outNeighbor_of_ncard_inter_lt hB₁ hB₂ hdisj hKlt
  obtain ⟨x, hxK₂, hxt⟩ := exists_inNeighbor_of_notMem_closure hB₁ hB₂ hdisj ⟨htH₁, ht_ncl⟩
  have ht_nK : t ∉ K := fun htK ↦ htH₁.2 ⟨htH₁.1, htK⟩
  obtain ⟨xV, hxV_mem, rfl⟩ := hxK₂.2
  obtain ⟨yV, hyV_mem, rfl⟩ := hyK₂.2
  have ht_nS : t ∉ S := fun htS ↦ ht_nK ⟨⟨t, htS, Or.inl htH₁.1⟩,
    Digraph.SCC.mem_carrier_of_reflTransGen_between hxV_mem hyV_mem
      (ReflTransGen.single (Digraph.induce_adj.mpr hxt))
      (ReflTransGen.single (Digraph.induce_adj.mpr hty)), rfl⟩
  obtain ⟨P₀, hP₀⟩ := exists_isDirectedPathFromTo_of_reflTransGen
    ((Digraph.isStronglyConnected_induce_scc K_scc).reflTransGen ⟨yV, hyV_mem⟩ ⟨xV, hxV_mem⟩)
  let P : List α := (P₀.map Subtype.val).map Subtype.val
  have hP : D.IsDirectedPathFromTo P yV.1 xV.1 := (hP₀.map_subtypeVal).map_subtypeVal
  have hP_K : ∀ v ∈ P, v ∈ K := fun v hv ↦ by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
    exact ⟨u.1, u.2, rfl⟩
  let C : List α := t :: P
  have hCne : C ≠ [] := List.cons_ne_nil _ _
  have hCch : C.IsChain D.Adj := by
    change (t :: P).IsChain D.Adj
    cases hPeq : P with
    | nil => exact absurd hPeq hP.isDirectedPath.ne_nil
    | cons a s =>
      have ha : a = yV.1 := Option.some_injective _ (by simpa [hPeq] using hP.head?_eq)
      exact List.IsChain.cons_cons (ha ▸ hty) (hPeq ▸ hP.isDirectedPath.isChain)
  have hCclose : D.Adj (C.getLast hCne) (C.head hCne) := by
    have hlast : C.getLast hCne = xV.1 := by
      rw [List.getLast_cons hP.isDirectedPath.ne_nil]
      exact Option.some_injective _
        (by rw [← List.getLast?_eq_some_getLast hP.isDirectedPath.ne_nil, hP.getLast?_eq])
    rw [hlast, show C.head hCne = t from rfl]
    exact hxt
  refine ⟨t, ⟨htH₁.1, ht_nS⟩, C,
    ⟨hCne, List.nodup_cons.mpr ⟨fun htP ↦ ht_nK (hP_K t htP), hP.isDirectedPath.nodup⟩,
      hCch, hCclose⟩, List.mem_cons_self, fun v hv ↦ ?_⟩
  rcases List.mem_cons.mp hv with rfl | hvP
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (hKsubS (hP_K v hvP))

/-- **Theorem (`thm:exchangable`, existence)**: for disjoint bases `B₁, B₂` of a finite-rank
matroid `M` and any set `S` with `|B₁ ∩ S| < |B₂ ∩ S|`, there exist `t ∈ B₁ \ S` and a
`(t, S)`-exchangeable set `X` for `B₁` and `B₂`. -/
theorem exists_isTExchangeableSet [M.RankFinite] (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hdisj : Disjoint B₁ B₂) (hlt : (B₁ ∩ S).ncard < (B₂ ∩ S).ncard) :
    ∃ t ∈ B₁ \ S, ∃ X, IsTExchangeableSet M B₁ B₂ S t X := by
  obtain ⟨t, ht, C, hC, htC, hCS⟩ := exists_cycle_of_ncard_lt hB₁ hB₂ hdisj hlt
  obtain ⟨X, hXC, htX, hXex⟩ := cycle_exists_isExchangeable hB₁ hB₂ hdisj hC htC
  exact ⟨t, ht, X, ⟨⟨Or.inl ht.1, ht.2⟩, htX, hXC.trans hCS, hXex⟩⟩

end Existence

/-! ### 5. Polynomial-Time Independence-Oracle Algorithm (`thm:exchangable`) -/

section Algorithm

variable {α : Type*} [DecidableEq α]

/-- One layered BFS relaxation step for shortest directed walks in `U` from an out-neighbor of
`t`. -/
private noncomputable def reachStep (adj : α → α → Bool) (U : Finset α)
    (prev : α → Option (List α)) (v : α) : Option (List α) :=
  match prev v with
  | some P => some P
  | none =>
    if v ∈ U then
      match U.toList.find? (fun u ↦ (prev u).isSome && adj u v) with
      | some u => (prev u).map (fun P ↦ P ++ [v])
      | none => none
    else none

/-- Iterated BFS table: `reach adj U t k v` stores a shortest nonempty directed walk in `U` of
length at most `k + 1` starting at an out-neighbor of `t` and ending at `v`. -/
private noncomputable def reach (adj : α → α → Bool) (U : Finset α) (t : α) :
    ℕ → α → Option (List α)
  | 0 => fun v ↦ if v ∈ U ∧ adj t v then some [v] else none
  | k + 1 => reachStep adj U (reach adj U t k)

/-- Pick a shortest list from a list of candidate lists. -/
private def pickShortest : List (List α) → Option (List α)
  | [] => none
  | P :: Ps =>
    match pickShortest Ps with
    | none => some P
    | some Q => if P.length ≤ Q.length then some P else some Q

/-- Find a shortest directed cycle in `adj` starting at `t` with all other vertices in `U`. -/
private noncomputable def shortestCycleFrom (adj : α → α → Bool) (U : Finset α) (t : α) :
    Option (List α) :=
  let table := reach adj U t U.card
  let cands := U.toList.filterMap fun v ↦ if adj v t then table v else none
  (pickShortest cands).map (t :: ·)

/-- Convert queried `B₁' → B₂'` and `B₂' → B₁'` boolean matrices into a boolean adjacency
function on `α`. -/
private noncomputable def buildAdj (B₁' B₂' : Finset α)
    (m₁ : Fin B₁'.toList.length → Fin B₂'.toList.length → Bool)
    (m₂ : Fin B₂'.toList.length → Fin B₁'.toList.length → Bool) (x y : α) : Bool :=
  if hx₁ : x ∈ B₁'.toList then
    if hy₂ : y ∈ B₂'.toList then
      m₁ ⟨B₁'.toList.idxOf x, List.idxOf_lt_length_of_mem hx₁⟩
        ⟨B₂'.toList.idxOf y, List.idxOf_lt_length_of_mem hy₂⟩
    else false
  else if hx₂ : x ∈ B₂'.toList then
    if hy₁ : y ∈ B₁'.toList then
      m₂ ⟨B₂'.toList.idxOf x, List.idxOf_lt_length_of_mem hx₂⟩
        ⟨B₁'.toList.idxOf y, List.idxOf_lt_length_of_mem hy₁⟩
    else false
  else false

/-- Query all exchange pairs `(x, y)` from `A` to `B` via `OracleAlg.forRange`. -/
private noncomputable def queryMatrix (A B : Finset α) :
    OracleAlg (Finset α) (fun _ ↦ Bool) (Fin A.toList.length → Fin B.toList.length → Bool) :=
  OracleAlg.forRange fun i : Fin A.toList.length ↦
    OracleAlg.forRange fun j : Fin B.toList.length ↦
      OracleAlg.singleQuery (insert B.toList[j] (A.erase A.toList[i]))

private lemma queryMatrix_steps_le (A B : Finset α) (O : Finset α → Bool) :
    (queryMatrix A B).steps O ≤ A.card * B.card := by
  refine (OracleAlg.steps_forRange_le (B := B.card) fun i ↦ ?_).trans ?_
  · refine (OracleAlg.steps_forRange_le (B := 1) fun j ↦ by simp).trans ?_
    rw [mul_one, Finset.length_toList]
  · rw [Finset.length_toList]

/-- Polynomial-time step-counted independence-oracle algorithm for `thm:exchangable`: queries all
basis-exchange edges of `D(B₁ ∩ E, B₂ ∩ E)` (at most `2 |E|²` queries) and searches for a
shortest directed cycle containing some `t ∈ (B₁ ∩ E) \ (S ∩ E)` inside `(S ∩ E) ∪ {t}` using
layered BFS. -/
noncomputable def findExchangeableSetAlg (E B₁ B₂ S : Finset α) :
    OracleAlg (Finset α) (fun _ ↦ Bool) (Option (α × Finset α)) :=
  let B₁' := B₁ ∩ E
  let B₂' := B₂ ∩ E
  let S' := S ∩ E
  let extraCost := (B₁' \ S').card * (S'.card ^ 3 + S'.card + 1)
  ((queryMatrix B₁' B₂').bind fun m₁ ↦
    (queryMatrix B₂' B₁').map fun m₂ ↦ (m₁, m₂)).mapWithCost extraCost fun ⟨m₁, m₂⟩ ↦
      let adj := buildAdj B₁' B₂' m₁ m₂
      (B₁' \ S').toList.findSome? fun t ↦
        (shortestCycleFrom adj (S'.erase t) t).map fun C ↦ (t, C.toFinset)

/-- `findExchangeableSetAlg` issues at most `2 * E.card ^ 2` independence-oracle queries. -/
theorem findExchangeableSetAlg_queries_le (E B₁ B₂ S : Finset α) (O : Finset α → Bool) :
    (findExchangeableSetAlg E B₁ B₂ S).queries O ≤ 2 * E.card ^ 2 := by
  dsimp only [findExchangeableSetAlg]
  rw [OracleAlg.queries_mapWithCost, OracleAlg.queries_bind, OracleAlg.queries_map]
  have h1 : (queryMatrix (B₁ ∩ E) (B₂ ∩ E)).queries O ≤ E.card * E.card :=
    (OracleAlg.queries_le_steps _ O).trans ((queryMatrix_steps_le _ _ O).trans
      (Nat.mul_le_mul (Finset.card_le_card Finset.inter_subset_right)
        (Finset.card_le_card Finset.inter_subset_right)))
  have h2 : (queryMatrix (B₂ ∩ E) (B₁ ∩ E)).queries O ≤ E.card * E.card :=
    (OracleAlg.queries_le_steps _ O).trans ((queryMatrix_steps_le _ _ O).trans
      (Nat.mul_le_mul (Finset.card_le_card Finset.inter_subset_right)
        (Finset.card_le_card Finset.inter_subset_right)))
  have hsq : E.card ^ 2 = E.card * E.card := sq E.card
  omega

/-- `findExchangeableSetAlg` runs in polynomial total steps (`≤ |E|⁴ + 3|E|² + |E|`). -/
theorem findExchangeableSetAlg_steps_le (E B₁ B₂ S : Finset α) (O : Finset α → Bool) :
    (findExchangeableSetAlg E B₁ B₂ S).steps O ≤ E.card ^ 4 + 3 * E.card ^ 2 + E.card := by
  dsimp only [findExchangeableSetAlg]
  rw [OracleAlg.steps_mapWithCost, OracleAlg.steps_bind, OracleAlg.steps_map]
  have h1 : (queryMatrix (B₁ ∩ E) (B₂ ∩ E)).steps O ≤ E.card * E.card :=
    (queryMatrix_steps_le _ _ O).trans (Nat.mul_le_mul
      (Finset.card_le_card Finset.inter_subset_right)
      (Finset.card_le_card Finset.inter_subset_right))
  have h2 : (queryMatrix (B₂ ∩ E) (B₁ ∩ E)).steps O ≤ E.card * E.card :=
    (queryMatrix_steps_le _ _ O).trans (Nat.mul_le_mul
      (Finset.card_le_card Finset.inter_subset_right)
      (Finset.card_le_card Finset.inter_subset_right))
  have hc1 : ((B₁ ∩ E) \ (S ∩ E)).card ≤ E.card :=
    Finset.card_le_card (Finset.sdiff_subset.trans Finset.inter_subset_right)
  have hc2 : (S ∩ E).card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
  have hextra : ((B₁ ∩ E) \ (S ∩ E)).card * ((S ∩ E).card ^ 3 + (S ∩ E).card + 1) ≤
      E.card * (E.card ^ 3 + E.card + 1) :=
    Nat.mul_le_mul hc1 (by have := Nat.pow_le_pow_left hc2 3; omega)
  have hpoly : E.card * E.card + E.card * E.card + E.card * (E.card ^ 3 + E.card + 1) =
      E.card ^ 4 + 3 * E.card ^ 2 + E.card := by ring
  omega

/-- A nonempty directed walk in `U` from an out-neighbor of `t` to `v`. -/
private def IsWalkFromOut (adj : α → α → Bool) (U : Finset α) (t v : α) (Q : List α) : Prop :=
  ∃ hne : Q ≠ [], (∀ w ∈ Q, w ∈ U) ∧ Q.IsChain (fun a b ↦ adj a b = true) ∧
    adj t (Q.head hne) = true ∧ Q.getLast hne = v

private lemma reach_spec (adj : α → α → Bool) (U : Finset α) (t : α) :
    ∀ k v,
      (∀ P, reach adj U t k v = some P →
        IsWalkFromOut adj U t v P ∧ P.length ≤ k + 1 ∧
          ∀ Q, IsWalkFromOut adj U t v Q → P.length ≤ Q.length) ∧
      (∀ Q, IsWalkFromOut adj U t v Q → Q.length ≤ k + 1 → (reach adj U t k v).isSome) := by
  intro k; induction k with
  | zero =>
    intro v; constructor
    · intro P hP
      simp only [reach] at hP
      split_ifs at hP with h
      obtain rfl := Option.some_injective _ hP
      exact ⟨⟨List.cons_ne_nil _ _, fun w hw ↦ by simpa [List.mem_singleton.mp hw] using h.1,
        List.isChain_singleton v, by simpa using h.2, rfl⟩, le_rfl,
        fun Q ⟨hne, _⟩ ↦ Nat.succ_le_of_lt (List.length_pos_iff.mpr hne)⟩
    · intro Q ⟨hne, hQU, _, hhead, hlast⟩ hlen
      cases Q with
      | nil => exact absurd rfl hne
      | cons a s =>
        cases s with
        | nil =>
          have hav : a = v := by simpa using hlast
          subst hav
          have hadj : adj t a = true := by simpa using hhead
          simp [reach, hQU a List.mem_cons_self, hadj]
        | cons _ _ => simp at hlen
  | succ k ih =>
    intro v; constructor
    · intro P hP
      simp only [reach, reachStep] at hP
      cases hprev : reach adj U t k v with
      | some P₀ =>
        rw [hprev] at hP; dsimp only at hP
        obtain rfl := Option.some_injective _ hP
        obtain ⟨hw, hlen, hmin⟩ := (ih v).1 P₀ hprev
        exact ⟨hw, by omega, hmin⟩
      | none =>
        rw [hprev] at hP; dsimp only at hP
        split_ifs at hP with hvU
        cases hfind : U.toList.find? (fun u ↦ (reach adj U t k u).isSome && adj u v) with
        | none => simp [hfind] at hP
        | some u =>
          rw [hfind] at hP; dsimp only at hP
          have hcond := List.find?_some hfind
          simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hcond
          obtain ⟨⟨P₀, hP₀⟩, huv⟩ := hcond
          simp only [hP₀, Option.map_some, Option.some.injEq] at hP
          subst hP
          obtain ⟨⟨hne₀, hP₀U, hP₀ch, hP₀head, hP₀last⟩, hP₀len, _⟩ := (ih u).1 P₀ hP₀
          have hne : P₀ ++ [v] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
          have hwalk : IsWalkFromOut adj U t v (P₀ ++ [v]) :=
            ⟨hne, fun w hw ↦ (List.mem_append.mp hw).elim (hP₀U w)
              (fun h ↦ by simpa [List.mem_singleton.mp h] using hvU),
              isChain_append_of_adj hP₀ch (List.isChain_singleton v) hne₀ (List.cons_ne_nil _ _)
                (by simpa [hP₀last] using huv),
              by rwa [List.head_append_of_ne_nil hne₀], by simp⟩
          refine ⟨hwalk, by simp; omega, fun Q hQ ↦ ?_⟩
          have hQgt : k + 1 < Q.length := by
            by_contra hle
            have hsome := (ih v).2 Q hQ (by omega)
            rw [hprev] at hsome; simp at hsome
          simp; omega
    · intro Q hQ hQlen
      simp only [reach, reachStep]
      cases hprev : reach adj U t k v with
      | some P₀ => simp
      | none =>
        dsimp only
        have hQgt : k + 1 < Q.length := by
          by_contra hle
          have hsome := (ih v).2 Q hQ (by omega)
          rw [hprev] at hsome; simp at hsome
        obtain ⟨hne, hQU, hQch, hQhead, hQlast⟩ := hQ
        have hvU : v ∈ U := hQU v (hQlast ▸ List.getLast_mem hne)
        simp only [hvU, ite_true]
        let Q' := Q.dropLast
        have hQ'len : Q'.length = Q.length - 1 := List.length_dropLast
        have hQ'ne : Q' ≠ [] := by intro h; simp [h] at hQ'len; omega
        let u := Q'.getLast hQ'ne
        have huU : u ∈ U := hQU u (List.dropLast_subset Q (List.getLast_mem hQ'ne))
        have hQ'ch : Q'.IsChain (fun a b ↦ adj a b = true) := by
          simpa [Q', List.dropLast_eq_take] using hQch.take (Q.length - 1)
        have hQ'head : adj t (Q'.head hQ'ne) = true := by
          have hh : Q'.head hQ'ne = Q.head hne := by
            simp [Q', List.head_eq_getElem_zero, List.dropLast_eq_take]
          rwa [hh]
        have huv : adj u v = true := by
          have hch_idx := List.isChain_iff_getElem.mp hQch (Q.length - 2) (by omega)
          have h1 : Q[Q.length - 2]'(by omega) = u := by
            simp only [u, List.getLast_eq_getElem, Q', List.dropLast_eq_take,
              List.length_take_of_le (by omega : Q.length - 1 ≤ Q.length), List.getElem_take]
            congr 1
          have h2 : Q[Q.length - 2 + 1]'(by omega) = v := by
            rw [← hQlast, List.getLast_eq_getElem]; congr 1; omega
          rwa [h1, h2] at hch_idx
        have husome : (reach adj U t k u).isSome :=
          (ih u).2 Q' ⟨hQ'ne, fun w hw ↦ hQU w (List.dropLast_subset Q hw), hQ'ch, hQ'head, rfl⟩
            (by omega)
        cases hfind : U.toList.find? (fun u' ↦ (reach adj U t k u').isSome && adj u' v) with
        | none =>
          exact absurd (List.find?_eq_none.mp hfind u (Finset.mem_toList.mpr huU))
            (by simp [husome, huv])
        | some u' =>
          have hcond := List.find?_some hfind
          simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hcond
          obtain ⟨⟨P₀, hP₀⟩, _⟩ := hcond
          simp [hP₀]

omit [DecidableEq α] in
private lemma nodup_of_min_walk {adj : α → α → Bool} {U : Finset α} {t v : α} {P : List α}
    (hP : IsWalkFromOut adj U t v P) (hmin : ∀ Q, IsWalkFromOut adj U t v Q → P.length ≤ Q.length) :
    P.Nodup := by
  classical
  by_contra hnd
  rw [List.nodup_iff_injective_getElem] at hnd
  simp only [Function.Injective, not_forall] at hnd
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnd
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij_eq.symm (Ne.symm hij_ne) (by omega)
  obtain ⟨hne, hPU, hPch, hPhead, hPlast⟩ := hP
  let Q := P.take i.val ++ P.drop j.val
  have hne₂ : P.drop j.val ≠ [] := by
    intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
  have hQne : Q ≠ [] := List.append_ne_nil_of_right_ne_nil _ hne₂
  have hQU : ∀ w ∈ Q, w ∈ U := fun w hw ↦
    (List.mem_append.mp hw).elim (fun h ↦ hPU w (List.mem_of_mem_take h))
      (fun h ↦ hPU w (List.mem_of_mem_drop h))
  have hQch : Q.IsChain (fun a b ↦ adj a b = true) := by
    by_cases hi0 : i.val = 0
    · simpa [Q, hi0] using hPch.drop j.val
    · have hne₁ : P.take i.val ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_take] at this; omega
      refine isChain_append_of_adj (hPch.take i.val) (hPch.drop j.val) hne₁ hne₂ ?_
      have hlast₁ : (P.take i.val).getLast hne₁ = P[i.val - 1]'(by omega) := by
        rw [List.getLast_eq_getElem]; simp [List.length_take_of_le (by omega : i.val ≤ P.length)]
      have hhead₂ : (P.drop j.val).head hne₂ = P[j.val]'j.isLt := by
        rw [List.head_eq_getElem_zero]; simp
      rw [hlast₁, hhead₂, ← hij_eq]
      simpa [show i.val - 1 + 1 = i.val by omega] using
        List.isChain_iff_getElem.mp hPch (i.val - 1) (by omega)
  have hQhead : adj t (Q.head hQne) = true := by
    by_cases hi0 : i.val = 0
    · have h1 : Q.head hQne = P[j.val]'j.isLt := by simp [Q, hi0, List.head_eq_getElem_zero]
      have h2 : P.head hne = P[i.val]'i.isLt := by rw [List.head_eq_getElem_zero]; simp [hi0]
      rw [h1, ← hij_eq, ← h2]; exact hPhead
    · have hne₁ : P.take i.val ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_take] at this; omega
      have h1 : Q.head hQne = P.head hne := by
        rw [List.head_append_of_ne_nil hne₁, List.head_eq_getElem_zero, List.head_eq_getElem_zero]
        simp
      rw [h1]; exact hPhead
  have hQlast : Q.getLast hQne = v := by
    rw [List.getLast_append_of_ne_nil _ hne₂, List.getLast_drop]; exact hPlast
  have hQlen : Q.length < P.length := by
    simp [Q, List.length_take_of_le (by omega : i.val ≤ P.length), List.length_drop]; omega
  have := hmin Q ⟨hQne, hQU, hQch, hQhead, hQlast⟩
  omega

omit [DecidableEq α] in
private lemma pickShortest_spec {L : List (List α)} {P : List α} (h : pickShortest L = some P) :
    P ∈ L ∧ ∀ Q ∈ L, P.length ≤ Q.length := by
  induction L generalizing P with
  | nil => simp [pickShortest] at h
  | cons A As ih =>
    simp only [pickShortest] at h
    cases hrec : pickShortest As with
    | none =>
      rw [hrec] at h; dsimp only at h
      obtain rfl := Option.some_injective _ h
      have hAs : As = [] := by
        cases As with
        | nil => rfl
        | cons B Bs =>
          simp only [pickShortest] at hrec
          cases hBs : pickShortest Bs with
          | none => rw [hBs] at hrec; simp at hrec
          | some _ => rw [hBs] at hrec; dsimp only at hrec; split_ifs at hrec
      simp [hAs]
    | some B =>
      rw [hrec] at h; dsimp only at h
      obtain ⟨hBmem, hBmin⟩ := ih hrec
      split_ifs at h with hle
      · obtain rfl := Option.some_injective _ h
        exact ⟨List.mem_cons_self, fun Q hQ ↦
          (List.mem_cons.mp hQ).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ hle.trans (hBmin Q h))⟩
      · obtain rfl := Option.some_injective _ h
        exact ⟨List.mem_cons_of_mem _ hBmem, fun Q hQ ↦
          (List.mem_cons.mp hQ).elim (fun h ↦ by subst h; omega) (hBmin Q)⟩

omit [DecidableEq α] in
private lemma pickShortest_isSome {L : List (List α)} (hne : L ≠ []) :
    (pickShortest L).isSome := by
  cases L with
  | nil => exact absurd rfl hne
  | cons A As =>
    simp only [pickShortest]
    cases pickShortest As with
    | none => simp
    | some B => dsimp only; split_ifs <;> simp

private lemma shortestCycleFrom_spec {D : Digraph α} {adj : α → α → Bool}
    (hadj : ∀ x y, adj x y = true ↔ D.Adj x y) (hloop : D.IsLoopless)
    {U : Finset α} {t : α} (htU : t ∉ U) :
    (∀ C, shortestCycleFrom adj U t = some C →
      D.IsDirectedCycle C ∧ t ∈ C ∧ (∀ v ∈ C, v ∈ insert t (U : Set α)) ∧
        ∀ C', D.IsDirectedCycle C' → t ∈ C' → (∀ v ∈ C', v ∈ insert t (U : Set α)) →
          C.length ≤ C'.length) ∧
    ((∃ C', D.IsDirectedCycle C' ∧ t ∈ C' ∧ ∀ v ∈ C', v ∈ insert t (U : Set α)) →
      (shortestCycleFrom adj U t).isSome) := by
  let table := reach adj U t U.card
  let cands := U.toList.filterMap fun v ↦ if adj v t then table v else none
  have hcand_of_cycle : ∀ C', D.IsDirectedCycle C' → t ∈ C' →
      (∀ v ∈ C', v ∈ insert t (U : Set α)) → ∃ P' ∈ cands, P'.length + 1 ≤ C'.length := by
    intro C' hC' htC' hC'sub
    let idx := C'.idxOf t
    let R := C'.rotate idx
    have hR : D.IsDirectedCycle R := hC'.rotate idx
    have hRlen : 2 ≤ R.length := hR.two_le_length_of_isLoopless hloop
    have hidx : idx < C'.length := List.idxOf_lt_length_of_mem htC'
    have hR0 : R[0]'(by omega) = t := by
      simp only [R, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hidx]
      exact List.getElem_idxOf hidx
    cases hReq : R with
    | nil => exact absurd hReq hR.ne_nil
    | cons a Q =>
      have ha : a = t := by simpa [hReq] using hR0
      subst a
      have hQne : Q ≠ [] := by intro h; rw [hReq, h] at hRlen; simp at hRlen
      have hQnd : Q.Nodup := (List.nodup_cons.mp (hReq ▸ hR.nodup)).2
      have ht_nQ : t ∉ Q := (List.nodup_cons.mp (hReq ▸ hR.nodup)).1
      have hQU : ∀ w ∈ Q, w ∈ U := fun w hw ↦
        (hC'sub w (List.mem_rotate.mp (hReq ▸ List.mem_cons_of_mem _ hw))).elim
          (fun h ↦ absurd (h ▸ hw) ht_nQ) id
      have hQlenU : Q.length ≤ U.card := by
        rw [← List.toFinset_card_of_nodup hQnd]
        exact Finset.card_le_card fun w hw ↦ hQU w (List.mem_toFinset.mp hw)
      have hQch : Q.IsChain (fun u w ↦ adj u w = true) :=
        ((List.isChain_cons.mp (hReq ▸ hR.isChain)).2).imp fun _ _ h ↦ (hadj _ _).mpr h
      have hQhead : adj t (Q.head hQne) = true := by
        rw [List.head_eq_getElem_zero]
        have hlenQ : 0 < Q.length := List.length_pos_iff.mpr hQne
        have h1 := List.isChain_iff_getElem.mp (hReq ▸ hR.isChain) 0 (by simp; omega)
        exact (hadj _ _).mpr (by simpa using h1)
      let v := Q.getLast hQne
      have hvU : v ∈ U := hQU v (List.getLast_mem hQne)
      have hvt : adj v t = true := by
        have hclose := hR.adj_getLast_head
        have hlast : R.getLast hR.ne_nil = v := by simp [hReq, List.getLast_cons hQne, v]
        have hhead : R.head hR.ne_nil = t := by simp [hReq]
        rw [hlast, hhead] at hclose
        exact (hadj _ _).mpr hclose
      have hwalk : IsWalkFromOut adj U t v Q := ⟨hQne, hQU, hQch, hQhead, rfl⟩
      obtain ⟨P', hP'⟩ := Option.isSome_iff_exists.mp
        ((reach_spec adj U t U.card v).2 Q hwalk (by omega))
      have hP'min := ((reach_spec adj U t U.card v).1 P' hP').2.2 Q hwalk
      have hP'mem : P' ∈ cands :=
        List.mem_filterMap.mpr ⟨v, Finset.mem_toList.mpr hvU, by simp [table, hvt, hP']⟩
      have hlenC' : Q.length + 1 = C'.length := by
        have : R.length = C'.length := List.length_rotate C' idx
        rw [hReq] at this; simpa using this
      exact ⟨P', hP'mem, by omega⟩
  constructor
  · intro C hC
    simp only [shortestCycleFrom, Option.map_eq_some_iff] at hC
    obtain ⟨P, hPpick, rfl⟩ := hC
    obtain ⟨hPmem, hPmin⟩ := pickShortest_spec hPpick
    obtain ⟨v, _, hvcond⟩ := List.mem_filterMap.mp hPmem
    split_ifs at hvcond with hvt
    obtain ⟨hPwalk, _, hPminW⟩ := (reach_spec adj U t U.card v).1 P hvcond
    have hPnd : P.Nodup := nodup_of_min_walk hPwalk hPminW
    obtain ⟨hPne, hPU, hPch, hPhead, hPlast⟩ := hPwalk
    have hCne : t :: P ≠ [] := List.cons_ne_nil _ _
    have hCch : (t :: P).IsChain D.Adj := by
      cases hPeq : P with
      | nil => exact absurd hPeq hPne
      | cons b s =>
        exact List.IsChain.cons_cons ((hadj _ _).mp (by simpa [hPeq] using hPhead))
          ((hPeq ▸ hPch).imp fun _ _ h ↦ (hadj _ _).mp h)
    have hCclose : D.Adj ((t :: P).getLast hCne) ((t :: P).head hCne) := by
      rw [List.getLast_cons hPne, hPlast]; exact (hadj _ _).mp hvt
    refine ⟨⟨hCne, List.nodup_cons.mpr ⟨fun htP ↦ htU (hPU t htP), hPnd⟩, hCch, hCclose⟩,
      List.mem_cons_self, fun w hw ↦
        (List.mem_cons.mp hw).elim (fun h ↦ h ▸ mem_insert _ _)
          (fun h ↦ mem_insert_of_mem _ (hPU w h)),
      fun C' hC' htC' hC'sub ↦ ?_⟩
    obtain ⟨P', hP'mem, hP'le⟩ := hcand_of_cycle C' hC' htC' hC'sub
    have := hPmin P' hP'mem; simp; omega
  · rintro ⟨C', hC', htC', hC'sub⟩
    obtain ⟨P', hP'mem, _⟩ := hcand_of_cycle C' hC' htC' hC'sub
    simp only [shortestCycleFrom, Option.isSome_map]
    exact pickShortest_isSome (List.ne_nil_of_mem hP'mem)

/-- **Theorem (`thm:exchangable`, algorithmic correctness)**: running `findExchangeableSetAlg`
with an independence oracle `O` for `M` on disjoint bases `B₁, B₂ ⊆ E` with
`(B₁ ∩ S).card < (B₂ ∩ S).card` outputs `some (t, X)` with `t ∈ B₁ \ S` and
`IsTExchangeableSet M B₁ B₂ S t X`. -/
theorem findExchangeableSetAlg_spec {M : Matroid α} {E B₁ B₂ S : Finset α}
    (hB₁ : M.IsBase (B₁ : Set α)) (hB₂ : M.IsBase (B₂ : Set α))
    (hdisj : Disjoint (B₁ : Set α) (B₂ : Set α))
    (hBE : B₁ ∪ B₂ ⊆ E) (hlt : (B₁ ∩ S).card < (B₂ ∩ S).card)
    {O : Finset α → Bool} (hO : ∀ T : Finset α, O T = true ↔ M.Indep (T : Set α)) :
    ∃ t X, (findExchangeableSetAlg E B₁ B₂ S).run O = some (t, X) ∧
      t ∈ B₁ \ S ∧ IsTExchangeableSet M (B₁ : Set α) (B₂ : Set α) (S : Set α) t (X : Set α) := by
  have : M.RankFinite := hB₁.rankFinite_of_finite B₁.finite_toSet
  have hB₁E : B₁ ∩ E = B₁ := Finset.inter_eq_left.mpr (Finset.subset_union_left.trans hBE)
  have hB₂E : B₂ ∩ E = B₂ := Finset.inter_eq_left.mpr (Finset.subset_union_right.trans hBE)
  let S' := S ∩ E
  let D := pairExchangeDigraph M (B₁ : Set α) (B₂ : Set α)
  let m₁ : Fin B₁.toList.length → Fin B₂.toList.length → Bool :=
    fun i j ↦ O (insert B₂.toList[j] (B₁.erase B₁.toList[i]))
  let m₂ : Fin B₂.toList.length → Fin B₁.toList.length → Bool :=
    fun j i ↦ O (insert B₁.toList[i] (B₂.erase B₂.toList[j]))
  have hrun : (findExchangeableSetAlg E B₁ B₂ S).run O =
      (B₁ \ S').toList.findSome? fun t ↦
        (shortestCycleFrom (buildAdj B₁ B₂ m₁ m₂) (S'.erase t) t).map fun C ↦
          (t, C.toFinset) := by
    dsimp only [findExchangeableSetAlg]; rw [hB₁E, hB₂E]; simp [queryMatrix, S', m₁, m₂]
  have hadj : ∀ x y, buildAdj B₁ B₂ m₁ m₂ x y = true ↔ D.Adj x y := fun x y ↦ by
    simp only [buildAdj, Finset.mem_toList]
    by_cases hx₁ : x ∈ B₁
    · have hx₂ : x ∉ B₂ := Set.disjoint_left.mp hdisj hx₁
      by_cases hy₂ : y ∈ B₂
      · simp only [hx₁, hy₂, ↓reduceDIte, m₁, Fin.getElem_fin, List.getElem_idxOf, hO,
          Finset.coe_insert, Finset.coe_erase, pairExchangeDigraph_adj, D]
        exact ⟨fun h ↦ Or.inl ⟨hx₁, hy₂,
            hB₁.exchange_isBase_of_indep (Set.disjoint_right.mp hdisj hy₂) h⟩,
          fun h ↦ h.elim (fun ⟨_, _, hb⟩ ↦ hb.indep) (fun ⟨hx₂', _⟩ ↦ absurd hx₂' hx₂)⟩
      · simp only [hx₁, hy₂, ↓reduceDIte, Bool.false_eq_true, false_iff, pairExchangeDigraph_adj, D]
        rintro (⟨_, hy₂', _⟩ | ⟨hx₂', _⟩) <;> [exact hy₂ hy₂'; exact hx₂ hx₂']
    · by_cases hx₂ : x ∈ B₂
      · by_cases hy₁ : y ∈ B₁
        · simp only [hx₁, hx₂, hy₁, ↓reduceDIte, m₂, Fin.getElem_fin, List.getElem_idxOf, hO,
            Finset.coe_insert, Finset.coe_erase, pairExchangeDigraph_adj, D]
          exact ⟨fun h ↦ Or.inr ⟨hx₂, hy₁,
              hB₂.exchange_isBase_of_indep (Set.disjoint_left.mp hdisj hy₁) h⟩,
            fun h ↦ h.elim (fun ⟨hx₁', _⟩ ↦ absurd hx₁' hx₁) (fun ⟨_, _, hb⟩ ↦ hb.indep)⟩
        · simp only [hx₁, hx₂, hy₁, ↓reduceDIte, Bool.false_eq_true, false_iff,
            pairExchangeDigraph_adj, D]
          rintro (⟨hx₁', _⟩ | ⟨_, hy₁', _⟩) <;> [exact hx₁ hx₁'; exact hy₁ hy₁']
      · simp only [hx₁, hx₂, ↓reduceDIte, Bool.false_eq_true, false_iff, pairExchangeDigraph_adj, D]
        rintro (⟨hx₁', _⟩ | ⟨hx₂', _⟩) <;> [exact hx₁ hx₁'; exact hx₂ hx₂']
  have hltS' : ((B₁ : Set α) ∩ (S' : Set α)).ncard < ((B₂ : Set α) ∩ (S' : Set α)).ncard := by
    have h1 : B₁ ∩ S' = B₁ ∩ S := by
      rw [← hB₁E]; ext x; simp [S']; tauto
    have h2 : B₂ ∩ S' = B₂ ∩ S := by
      rw [← hB₂E]; ext x; simp [S']; tauto
    rw [← Finset.coe_inter, ← Finset.coe_inter, h1, h2, Set.ncard_coe_finset,
      Set.ncard_coe_finset]
    exact hlt
  obtain ⟨t₀, ht₀, C₀, hC₀, ht₀C₀, hC₀sub⟩ := exists_cycle_of_ncard_lt hB₁ hB₂ hdisj hltS'
  have ht₀_some := (shortestCycleFrom_spec hadj (pairExchangeDigraph_isLoopless hdisj)
    (Finset.notMem_erase t₀ S')).2 ⟨C₀, hC₀, ht₀C₀, fun v hv ↦ by
      rcases hC₀sub v hv with rfl | hvS'
      · exact mem_insert _ _
      · exact if hvt : v = t₀ then hvt ▸ mem_insert _ _
          else mem_insert_of_mem _ (Finset.mem_erase.mpr ⟨hvt, hvS'⟩)⟩
  obtain ⟨⟨t, X⟩, hres⟩ : ∃ p, (findExchangeableSetAlg E B₁ B₂ S).run O = some p := by
    rw [hrun]
    obtain ⟨C₁, hC₁⟩ := Option.isSome_iff_exists.mp ht₀_some
    cases hfind : (B₁ \ S').toList.findSome? (fun t ↦
        (shortestCycleFrom (buildAdj B₁ B₂ m₁ m₂) (S'.erase t) t).map fun C ↦
          (t, C.toFinset)) with
    | some p => exact ⟨p, rfl⟩
    | none =>
      have hnone := List.findSome?_eq_none_iff.mp hfind t₀
        (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ht₀))
      simp [hC₁] at hnone
  obtain ⟨t', ht'mem, hmap⟩ := List.exists_of_findSome?_eq_some (hrun ▸ hres)
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hmap
  obtain ⟨C, hCshort, ht_eq, hX_eq⟩ := hmap
  subst t'; subst hX_eq
  rw [Finset.mem_toList, Finset.mem_sdiff] at ht'mem
  have ht_nS : t ∉ S := fun htS ↦
    ht'mem.2 (Finset.mem_inter.mpr ⟨htS, hBE (Finset.mem_union_left _ ht'mem.1)⟩)
  obtain ⟨hCcyc, htC, hCsub, hCmin⟩ :=
    (shortestCycleFrom_spec hadj (pairExchangeDigraph_isLoopless hdisj)
      (Finset.notMem_erase t S')).1 C hCshort
  refine ⟨t, C.toFinset, hres, Finset.mem_sdiff.mpr ⟨ht'mem.1, ht_nS⟩, ?_⟩
  have hCset : (C.toFinset : Set α) = {v | v ∈ C} := by ext v; simp
  rw [hCset]
  exact ⟨⟨Or.inl ht'mem.1, ht_nS⟩, htC, fun v hv ↦
      (hCsub v hv).elim (fun h ↦ h ▸ mem_insert _ _)
        (fun h ↦ mem_insert_of_mem _ (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).1),
    minimalCycle_containing_isExchangeable hB₁ hB₂ hdisj hCcyc htC fun C' hC' htC' hss ↦ by
      have := hCmin C' hC' htC' (fun v hv ↦ hCsub v (hss.1 hv))
      have := length_lt_of_ssubset_nodup hC'.nodup hCcyc.nodup hss; omega⟩

end Algorithm

end Papers.arxiv_2507_12100
