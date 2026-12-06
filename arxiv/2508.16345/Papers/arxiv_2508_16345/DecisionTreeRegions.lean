module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asger Horn Brorholt, Andreas Holck
   Høeg-Petersen, Peter Gjøl Jensen, Kim Guldstrand Larsen, Marius Mikučionis, Christian
   Schilling, Andrzej Wąsowski, "Uppaal Coshy: Automatic Synthesis of Compact Shields for
   Hybrid Systems", arXiv:2508.16345 (v1), https://arxiv.org/abs/2508.16345v1, DOI:
   https://doi.org/10.1007/978-3-032-09524-4_7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Int.Interval

/-!
# Axis-Aligned Decision Trees, Rectangular Index Regions, and Expansion Rules

This module formalizes under standard Lean axioms the geometric and combinatorial foundations
for compact shield representation via axis-aligned binary decision trees and rectangular index
regions in `arXiv:2508.16345v1`:
1. **Decision trees and state boxes**: `AxisDecisionTree`, `AxisDecisionTree.eval`,
   `AxisDecisionTree.EquivalentOn`, `CellsSimilar`, `StateBox`, and `AxisDecisionTree.leafBoxes`.
2. **Bounds tables and index regions**: `BoundsTable`, `BoundsTable.stateAt`,
   `BoundsTable.cellOfState`, `IndexRegion`, discrete/continuous correspondence, and
   `exampleMatrixBounds`.
3. **Expansion rules and rectangular differences**: `cells_sdiff_empty_or_rectangular_iff`,
   `toStateSet_sdiff_empty_or_rectangular_iff`, `IndexRegion.sdiffResidual`, `IsLegalExpansion`,
   and the 2D expansion-rule benchmark configurations (`expansionExample*`).
4. **Tree reconstruction**: `regionsToDecisionTree`, `regionsToDecisionTree_eval_eq`, and
   `leafBoxes_regionsToDecisionTree_refines`.

## Main declarations

* `Papers.arxiv_2508_16345.AxisDecisionTree`
* `Papers.arxiv_2508_16345.StateBox`
* `Papers.arxiv_2508_16345.BoundsTable`
* `Papers.arxiv_2508_16345.IndexRegion`
* `Papers.arxiv_2508_16345.cells_sdiff_empty_or_rectangular_iff`
* `Papers.arxiv_2508_16345.toStateSet_sdiff_empty_or_rectangular_iff`
* `Papers.arxiv_2508_16345.IsLegalExpansion`
* `Papers.arxiv_2508_16345.regionsToDecisionTree`
* `Papers.arxiv_2508_16345.regionsToDecisionTree_eval_eq`
* `Papers.arxiv_2508_16345.leafBoxes_regionsToDecisionTree_refines`

## Source correspondence

* Section 4 (`maxparts_new.tex:1-52`) — `AxisDecisionTree`, `CellsSimilar`,
  `StateBox`, `AxisDecisionTree.leafBoxes`, `BoundsTable`, `IndexRegion`.
* Section 4.1 (`maxparts_new.tex:30-49`) — `exampleMatrixBounds`,
  `exampleMatrixBounds_stateAt_zero_two`.
* Definition 2 (`maxparts_new.tex:59-71`) — `SatisfiesRule1`, `SatisfiesRule2`,
  `SatisfiesRule3`, `IsLegalExpansion`, `cells_sdiff_empty_or_rectangular_iff`,
  `toStateSet_sdiff_empty_or_rectangular_iff`, `IndexRegion.sdiffResidual`.
* Section 4.2 (`maxparts_new.tex:73-114`) — `expansionExampleOrigRegions`,
  `expansionExampleFixedRegions`, `expansionExampleCellAction`, `expansionExample_legal`,
  `expansionExample_rule1_violation`, `expansionExample_rule2_violation`,
  `expansionExample_rule3_sdiff_decomposition`, `expansionExample_rule3_violation`.
* Appendix E (`master.tex:924-942`) — `regionsToDecisionTree`,
  `regionsToDecisionTree_eval_eq`, `leafBoxes_regionsToDecisionTree_refines`.

## Formalization Notes

None. -/

public section

namespace Papers.arxiv_2508_16345

/-! ### 1. Axis-aligned binary decision trees and state-space boxes -/

/-- Binary decision tree over `EuclideanSpace ℝ (Fin k)` whose inner nodes test `s dim < bound`
and whose leaves prescribe allowed action sets in `Set A`. -/
inductive AxisDecisionTree (k : ℕ) (A : Type*) where
  /-- Leaf returning a constant set of allowed actions. -/
  | leaf (actions : Set A) : AxisDecisionTree k A
  /-- Inner split node branching to `left` when `s dim < bound` and `right` otherwise. -/
  | node (dim : Fin k) (bound : ℝ) (left right : AxisDecisionTree k A) : AxisDecisionTree k A

section DecisionTree
variable {k : ℕ} {A : Type*}

/-- Evaluate an axis-aligned binary decision tree `T` at a state `s ∈ ℝ^k`. -/
noncomputable def AxisDecisionTree.eval (T : AxisDecisionTree k A)
    (s : EuclideanSpace ℝ (Fin k)) : Set A :=
  match T with
  | .leaf actions => actions
  | .node dim bound left right =>
    by classical exact if s dim < bound then left.eval s else right.eval s
@[simp, grind =] theorem AxisDecisionTree.eval_leaf (actions : Set A)
    (s : EuclideanSpace ℝ (Fin k)) : (AxisDecisionTree.leaf actions).eval s = actions := by rfl
@[grind =] theorem AxisDecisionTree.eval_node (dim : Fin k) (bound : ℝ)
    (left right : AxisDecisionTree k A) (s : EuclideanSpace ℝ (Fin k)) :
    (AxisDecisionTree.node dim bound left right).eval s =
      by classical exact if s dim < bound then left.eval s else right.eval s := by rfl
@[simp, grind =] theorem AxisDecisionTree.eval_node_of_lt (dim : Fin k) (bound : ℝ)
    (left right : AxisDecisionTree k A) {s : EuclideanSpace ℝ (Fin k)} (h : s dim < bound) :
    (AxisDecisionTree.node dim bound left right).eval s = left.eval s := by
  classical simp [AxisDecisionTree.eval_node, h]
@[simp, grind =] theorem AxisDecisionTree.eval_node_of_le (dim : Fin k) (bound : ℝ)
    (left right : AxisDecisionTree k A) {s : EuclideanSpace ℝ (Fin k)} (h : bound ≤ s dim) :
    (AxisDecisionTree.node dim bound left right).eval s = right.eval s := by
  classical simp [AxisDecisionTree.eval_node, not_lt.mpr h]

/-- Regional functionality equivalence of two decision trees on a domain `D`. -/
def AxisDecisionTree.EquivalentOn (T₁ T₂ : AxisDecisionTree k A)
    (D : Set (EuclideanSpace ℝ (Fin k))) : Prop := ∀ s ∈ D, T₁.eval s = T₂.eval s
theorem AxisDecisionTree.equivalentOn_def (T₁ T₂ : AxisDecisionTree k A)
    (D : Set (EuclideanSpace ℝ (Fin k))) :
    T₁.EquivalentOn T₂ D = ∀ s ∈ D, T₁.eval s = T₂.eval s := by rfl
@[simp, grind =] theorem AxisDecisionTree.equivalentOn_iff {T₁ T₂ : AxisDecisionTree k A}
    {D : Set (EuclideanSpace ℝ (Fin k))} :
    T₁.EquivalentOn T₂ D ↔ ∀ s ∈ D, T₁.eval s = T₂.eval s := Iff.rfl
theorem AxisDecisionTree.EquivalentOn.refl (T : AxisDecisionTree k A)
    (D : Set (EuclideanSpace ℝ (Fin k))) : T.EquivalentOn T D := fun _ _ ↦ rfl
theorem AxisDecisionTree.EquivalentOn.symm {T₁ T₂ : AxisDecisionTree k A}
    {D : Set (EuclideanSpace ℝ (Fin k))} (h : T₁.EquivalentOn T₂ D) : T₂.EquivalentOn T₁ D :=
  fun s hs ↦ (h s hs).symm
theorem AxisDecisionTree.EquivalentOn.trans {T₁ T₂ T₃ : AxisDecisionTree k A}
    {D : Set (EuclideanSpace ℝ (Fin k))}
    (h₁₂ : T₁.EquivalentOn T₂ D) (h₂₃ : T₂.EquivalentOn T₃ D) : T₁.EquivalentOn T₃ D :=
  fun s hs ↦ (h₁₂ s hs).trans (h₂₃ s hs)
theorem AxisDecisionTree.EquivalentOn.mono {T₁ T₂ : AxisDecisionTree k A}
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin k))}
    (hsub : D₁ ⊆ D₂) (h : T₁.EquivalentOn T₂ D₂) : T₁.EquivalentOn T₂ D₁ :=
  fun s hs ↦ h s (hsub hs)

/-- Similarity of two cells `C₁` and `C₂` under a nondeterministic strategy `σ`. -/
def CellsSimilar (σ : EuclideanSpace ℝ (Fin k) → Set A)
    (C₁ C₂ : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  ∃ acts : Set A, (∀ s ∈ C₁, σ s = acts) ∧ (∀ s ∈ C₂, σ s = acts)
theorem cellsSimilar_def (σ : EuclideanSpace ℝ (Fin k) → Set A)
    (C₁ C₂ : Set (EuclideanSpace ℝ (Fin k))) : CellsSimilar σ C₁ C₂ =
      ∃ acts : Set A, (∀ s ∈ C₁, σ s = acts) ∧ (∀ s ∈ C₂, σ s = acts) := by rfl
@[simp, grind =] theorem cellsSimilar_iff {σ : EuclideanSpace ℝ (Fin k) → Set A}
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin k))} :
    CellsSimilar σ C₁ C₂ ↔ ∃ acts : Set A, (∀ s ∈ C₁, σ s = acts) ∧ (∀ s ∈ C₂, σ s = acts) :=
  Iff.rfl
theorem CellsSimilar.symm {σ : EuclideanSpace ℝ (Fin k) → Set A}
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin k))} (h : CellsSimilar σ C₁ C₂) :
    CellsSimilar σ C₂ C₁ := let ⟨acts, h₁, h₂⟩ := h; ⟨acts, h₂, h₁⟩
/-- Transitivity of `CellsSimilar` across a nonempty intermediate cell `C₂`. -/
theorem CellsSimilar.trans {σ : EuclideanSpace ℝ (Fin k) → Set A}
    {C₁ C₂ C₃ : Set (EuclideanSpace ℝ (Fin k))} (h₂ : C₂.Nonempty)
    (h₁₂ : CellsSimilar σ C₁ C₂) (h₂₃ : CellsSimilar σ C₂ C₃) : CellsSimilar σ C₁ C₃ := by
  rcases h₂, h₁₂, h₂₃ with ⟨⟨s₀, hs₀⟩, ⟨acts₁, hC₁, hC₂⟩, ⟨acts₂, hC₂', hC₃⟩⟩
  have heq : acts₁ = acts₂ := (hC₂ s₀ hs₀).symm.trans (hC₂' s₀ hs₀)
  exact ⟨acts₁, hC₁, fun s hs ↦ (hC₃ s hs).trans heq.symm⟩

/-- Number of inner split nodes in an axis-aligned binary decision tree. -/
def AxisDecisionTree.innerNodeCount : AxisDecisionTree k A → ℕ
  | .leaf _ => 0
  | .node _ _ left right => left.innerNodeCount + right.innerNodeCount + 1
@[simp, grind =] theorem AxisDecisionTree.innerNodeCount_leaf (actions : Set A) :
    (AxisDecisionTree.leaf (k := k) actions).innerNodeCount = 0 := by rfl
@[simp, grind =] theorem AxisDecisionTree.innerNodeCount_node (dim : Fin k) (bound : ℝ)
    (left right : AxisDecisionTree k A) :
    (AxisDecisionTree.node dim bound left right).innerNodeCount =
      left.innerNodeCount + right.innerNodeCount + 1 := by rfl

/-- Number of leaf nodes in an axis-aligned binary decision tree. -/
def AxisDecisionTree.leafCount : AxisDecisionTree k A → ℕ
  | .leaf _ => 1
  | .node _ _ left right => left.leafCount + right.leafCount
@[simp, grind =] theorem AxisDecisionTree.leafCount_leaf (actions : Set A) :
    (AxisDecisionTree.leaf (k := k) actions).leafCount = 1 := by rfl
@[simp, grind =] theorem AxisDecisionTree.leafCount_node (dim : Fin k) (bound : ℝ)
    (left right : AxisDecisionTree k A) :
    (AxisDecisionTree.node dim bound left right).leafCount = left.leafCount + right.leafCount := by
  rfl
/-- Every binary decision tree has one more leaf than inner split nodes. -/
theorem AxisDecisionTree.leafCount_eq_innerNodeCount_add_one (T : AxisDecisionTree k A) :
    T.leafCount = T.innerNodeCount + 1 := by
  induction T with
  | leaf _ => rfl
  | node _ _ _ _ ihl ihr => simp only [leafCount_node, innerNodeCount_node, ihl, ihr]; omega
end DecisionTree

/-- Half-open axis-aligned rectangular box `∏ᵢ [lo i, hi i)` in `EuclideanSpace ℝ (Fin k)`. -/
@[ext] structure StateBox (k : ℕ) where
  /-- Inclusive lower coordinate bound in each state dimension. -/
  lo : Fin k → ℝ
  /-- Exclusive upper coordinate bound in each state dimension. -/
  hi : Fin k → ℝ

section LeafBoxes
variable {k : ℕ} {A : Type*}

/-- Subset of `EuclideanSpace ℝ (Fin k)` represented by the half-open box `B`. -/
def StateBox.toSet (B : StateBox k) : Set (EuclideanSpace ℝ (Fin k)) :=
  {s | ∀ i, B.lo i ≤ s i ∧ s i < B.hi i}
theorem StateBox.toSet_def (B : StateBox k) :
    B.toSet = {s | ∀ i, B.lo i ≤ s i ∧ s i < B.hi i} := by rfl
@[simp, grind =] theorem StateBox.mem_toSet_iff {B : StateBox k} {s : EuclideanSpace ℝ (Fin k)} :
    s ∈ B.toSet ↔ ∀ i, B.lo i ≤ s i ∧ s i < B.hi i := Iff.rfl

/-- Coordinatewise strict-inequality witness characterizing nonemptiness of `B.toSet`. -/
def StateBox.IsNonempty (B : StateBox k) : Prop := ∀ i, B.lo i < B.hi i
theorem StateBox.isNonempty_def (B : StateBox k) : B.IsNonempty = ∀ i, B.lo i < B.hi i := by rfl
@[simp, grind =] theorem StateBox.isNonempty_iff {B : StateBox k} :
    B.IsNonempty ↔ ∀ i, B.lo i < B.hi i := Iff.rfl
/-- `B.toSet` is nonempty if and only if `B.lo i < B.hi i` in every dimension `i`. -/
theorem StateBox.toSet_nonempty_iff_isNonempty (B : StateBox k) :
    B.toSet.Nonempty ↔ B.IsNonempty :=
  ⟨fun ⟨_, hs⟩ i ↦ lt_of_le_of_lt (hs i).1 (hs i).2,
    fun h ↦ ⟨WithLp.toLp 2 B.lo, fun i ↦ ⟨le_rfl, h i⟩⟩⟩

/-- Partitioning of `B` induced by `T`, pruning empty branches outside `(B.lo dim, B.hi dim)`. -/
noncomputable def AxisDecisionTree.leafBoxes (T : AxisDecisionTree k A) (B : StateBox k) :
    List (StateBox k × Set A) :=
  match T with
  | .leaf actions => [(B, actions)]
  | .node dim bound left right => by
    classical
    exact if B.hi dim ≤ bound then left.leafBoxes B
      else if bound ≤ B.lo dim then right.leafBoxes B
      else left.leafBoxes ⟨B.lo, Function.update B.hi dim bound⟩ ++
        right.leafBoxes ⟨Function.update B.lo dim bound, B.hi⟩
@[simp, grind =] theorem AxisDecisionTree.leafBoxes_leaf (actions : Set A) (B : StateBox k) :
    (AxisDecisionTree.leaf actions).leafBoxes B = [(B, actions)] := by rfl

/-- Unfolding `AxisDecisionTree.leafBoxes` when an interior split strictly divides `B`. -/
theorem AxisDecisionTree.leafBoxes_node_of_lt_of_lt (dim : Fin k) (bound : ℝ)
    (left right : AxisDecisionTree k A) {B : StateBox k}
    (hlo : B.lo dim < bound) (hhi : bound < B.hi dim) :
    (AxisDecisionTree.node dim bound left right).leafBoxes B =
      left.leafBoxes ⟨B.lo, Function.update B.hi dim bound⟩ ++
        right.leafBoxes ⟨Function.update B.lo dim bound, B.hi⟩ := by
  classical
  change (if B.hi dim ≤ bound then left.leafBoxes B else if bound ≤ B.lo dim then right.leafBoxes B
    else _) = _
  simp [not_le.mpr hhi, not_le.mpr hlo]

/-- Every leaf box produced by `T.leafBoxes B` on a nonempty bounding box `B` is nonempty. -/
theorem AxisDecisionTree.leafBoxes_isNonempty_of_mem (T : AxisDecisionTree k A) {B : StateBox k}
    (hB : B.IsNonempty) {x : StateBox k × Set A} (hx : x ∈ T.leafBoxes B) : x.1.IsNonempty := by
  classical
  induction T generalizing B with
  | leaf _ => simp only [leafBoxes_leaf, List.mem_singleton] at hx; subst hx; exact hB
  | node dim bound left right ihl ihr =>
    change x ∈ (if B.hi dim ≤ bound then left.leafBoxes B else if bound ≤ B.lo dim then _ else _)
      at hx; split_ifs at hx with h1 h2
    · exact ihl hB hx
    · exact ihr hB hx
    · rcases List.mem_append.mp hx with hxl | hxr
      · refine ihl (fun i ↦ ?_) hxl; rcases eq_or_ne i dim with rfl | hi
        · simpa using not_le.mp h2
        · simpa [hi] using hB i
      · refine ihr (fun i ↦ ?_) hxr; rcases eq_or_ne i dim with rfl | hi
        · simpa using not_le.mp h1
        · simpa [hi] using hB i
private lemma splitBoxLeft_subset {B : StateBox k} {dim : Fin k} {bound : ℝ}
    (hhi : bound < B.hi dim) :
    (⟨B.lo, Function.update B.hi dim bound⟩ : StateBox k).toSet ⊆ B.toSet := fun s hs i ↦ by
  rcases eq_or_ne i dim with rfl | hi
  · exact ⟨(hs i).1, lt_trans (by simpa using (hs i).2) hhi⟩
  · simpa [hi] using hs i
private lemma splitBoxRight_subset {B : StateBox k} {dim : Fin k} {bound : ℝ}
    (hlo : B.lo dim < bound) :
    (⟨Function.update B.lo dim bound, B.hi⟩ : StateBox k).toSet ⊆ B.toSet := fun s hs i ↦ by
  rcases eq_or_ne i dim with rfl | hi
  · exact ⟨le_trans (le_of_lt hlo) (by simpa using (hs i).1), (hs i).2⟩
  · simpa [hi] using hs i
/-- Every leaf box in `T.leafBoxes B` is a subset of `B`. -/
theorem AxisDecisionTree.leafBoxes_subset_of_mem (T : AxisDecisionTree k A) (B : StateBox k)
    {x : StateBox k × Set A} (hx : x ∈ T.leafBoxes B) : x.1.toSet ⊆ B.toSet := by classical
  induction T generalizing B with
  | leaf _ => simp only [leafBoxes_leaf, List.mem_singleton] at hx; subst hx; exact Set.Subset.rfl
  | node dim bound left right ihl ihr =>
    change x ∈ (if B.hi dim ≤ bound then left.leafBoxes B else if bound ≤ B.lo dim then _ else _)
      at hx; split_ifs at hx with h1 h2
    · exact ihl B hx
    · exact ihr B hx
    · rcases List.mem_append.mp hx with hxl | hxr
      · exact (ihl _ hxl).trans (splitBoxLeft_subset (not_le.mp h1))
      · exact (ihr _ hxr).trans (splitBoxRight_subset (not_le.mp h2))
/-- On every leaf box `(L, acts) ∈ T.leafBoxes B`, `T.eval` evaluates constantly to `acts`. -/
theorem AxisDecisionTree.leafBoxes_eval_eq_of_mem (T : AxisDecisionTree k A) (B : StateBox k)
    {x : StateBox k × Set A} (hx : x ∈ T.leafBoxes B)
    {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ x.1.toSet) : T.eval s = x.2 := by classical
  induction T generalizing B with
  | leaf _ => simp only [leafBoxes_leaf, List.mem_singleton] at hx; subst hx; rfl
  | node dim bound left right ihl ihr =>
    change x ∈ (if B.hi dim ≤ bound then left.leafBoxes B else if bound ≤ B.lo dim then _ else _)
      at hx; split_ifs at hx with h1 h2
    · rw [eval_node_of_lt _ _ _ _ (lt_of_lt_of_le (leafBoxes_subset_of_mem left B hx hs dim).2 h1)]
      exact ihl B hx
    · rw [eval_node_of_le _ _ _ _ (le_trans h2 (leafBoxes_subset_of_mem right B hx hs dim).1)]
      exact ihr B hx
    · rcases List.mem_append.mp hx with hxl | hxr
      · rw [eval_node_of_lt _ _ _ _ (by simpa using (leafBoxes_subset_of_mem left _ hxl hs dim).2)]
        exact ihl _ hxl
      · rw [eval_node_of_le _ _ _ _ (by simpa using (leafBoxes_subset_of_mem right _ hxr hs dim).1)]
        exact ihr _ hxr
/-- All leaf boxes produced by `T.leafBoxes B` are pairwise disjoint. -/
theorem AxisDecisionTree.leafBoxes_pairwise_disjoint (T : AxisDecisionTree k A) (B : StateBox k) :
    (T.leafBoxes B).Pairwise (fun x y ↦ Disjoint x.1.toSet y.1.toSet) := by classical
  induction T generalizing B with
  | leaf _ => simp
  | node dim bound left right ihl ihr =>
    change List.Pairwise _
      (if B.hi dim ≤ bound then left.leafBoxes B else if bound ≤ B.lo dim then _ else _)
    split_ifs with h1 h2
    · exact ihl B
    · exact ihr B
    · refine List.pairwise_append.mpr ⟨ihl _, ihr _, fun x hx y hy ↦ Set.disjoint_left.mpr ?_⟩
      intro s hsx hsy
      exact not_lt_of_ge (by simpa using (leafBoxes_subset_of_mem right _ hy hsy dim).1)
        (by simpa using (leafBoxes_subset_of_mem left _ hx hsx dim).2)
/-- The union of all leaf boxes in `T.leafBoxes B` equals `B.toSet`. -/
theorem AxisDecisionTree.leafBoxes_biUnion_toSet (T : AxisDecisionTree k A) (B : StateBox k) :
    (⋃ x ∈ T.leafBoxes B, x.1.toSet) = B.toSet := by classical
  induction T generalizing B with
  | leaf _ => simp
  | node dim bound left right ihl ihr =>
    change (⋃ x ∈ (if B.hi dim ≤ bound then left.leafBoxes B
      else if bound ≤ B.lo dim then _ else _), x.1.toSet) = B.toSet
    split_ifs with h1 h2
    · exact ihl B
    · exact ihr B
    · have hU : ∀ (l₁ l₂ : List (StateBox k × Set A)),
          (⋃ x ∈ l₁ ++ l₂, x.1.toSet) = (⋃ x ∈ l₁, x.1.toSet) ∪ (⋃ x ∈ l₂, x.1.toSet) := by
        intro l₁ l₂; ext s; simp [or_and_right, exists_or]
      rw [hU, ihl, ihr]; refine Set.Subset.antisymm
        (Set.union_subset (splitBoxLeft_subset (not_le.mp h1))
          (splitBoxRight_subset (not_le.mp h2))) fun s hs ↦ ?_
      by_cases hslt : s dim < bound
      · refine Or.inl fun i ↦ ?_; rcases eq_or_ne i dim with rfl | hi
        · exact ⟨(hs i).1, by simpa using hslt⟩
        · simpa [hi] using hs i
      · refine Or.inr fun i ↦ ?_; rcases eq_or_ne i dim with rfl | hi
        · exact ⟨by simpa using not_lt.mp hslt, (hs i).2⟩
        · simpa [hi] using hs i
end LeafBoxes

/-! ### 2. Bounds table `M` and discrete index-pair regions `R = (p^min, p^max)` -/

/-- Discrete rectangular region `R = (pMin, pMax)` in integer grid-index coordinates `ℤ^k`. -/
@[ext] structure IndexRegion (k : ℕ) where
  /-- Inclusive minimal corner index vector `p^{\min} ∈ ℤ^k`. -/
  pMin : Fin k → ℤ
  /-- Exclusive maximal corner index vector `p^{\max} ∈ ℤ^k`. -/
  pMax : Fin k → ℤ

/-- Computable decidable equality on `IndexRegion k`. -/
instance instDecidableEqIndexRegion {k : ℕ} : DecidableEq (IndexRegion k) :=
  fun a b ↦ decidable_of_iff (a.pMin = b.pMin ∧ a.pMax = b.pMax)
    (by constructor <;> [exact fun ⟨h1, h2⟩ ↦ IndexRegion.ext h1 h2; exact fun h ↦ h ▸ ⟨rfl, rfl⟩])

/-- Axis-aligned grid bounds table `M` storing strictly increasing coordinate thresholds per
dimension, together with the number `size i` of elementary grid intervals in dimension `i`. -/
structure BoundsTable (k : ℕ) where
  /-- Number of elementary grid intervals `[bound i j, bound i (j + 1))` in dimension `i`. -/
  size : Fin k → ℕ
  /-- Strictly increasing coordinate threshold map `ℤ → ℝ` in each dimension `i`. -/
  bound : Fin k → ℤ → ℝ
  /-- Strict monotonicity of `bound i` along grid indices in each dimension `i`. -/
  strictMono_bound : ∀ i, StrictMono (bound i)

/-- Extend `Fin (n + 1) → ℝ` coordinate bounds to `ℤ` with unit slope outside `{0, …, n}`. -/
@[expose, nolint defsWithUnderscore] def BoundsTable.extendFinBounds {n : ℕ}
    (f : Fin (n + 1) → ℝ) (z : ℤ) : ℝ :=
  if z < 0 then f ⟨0, Nat.zero_lt_succ n⟩ + (z : ℝ)
  else if h : z.toNat ≤ n then f ⟨z.toNat, Nat.lt_succ_of_le h⟩
  else f ⟨n, Nat.lt_succ_self n⟩ + ((z - (n : ℤ)) : ℝ)
private lemma strictMono_extendFinBounds {n : ℕ} {f : Fin (n + 1) → ℝ}
    (hf : StrictMono f) : StrictMono (BoundsTable.extendFinBounds f) := by
  refine strictMono_int_of_lt_succ fun z ↦ ?_
  unfold BoundsTable.extendFinBounds; split_ifs
  · push_cast; linarith
  · have hzeq : z = -1 := by omega
    subst hzeq; simp
  · omega
  · omega
  · exact hf (show z.toNat < (z + 1).toNat by omega)
  · have hzeq : z = (n : ℤ) := by omega
    subst hzeq; have hle0 : (n : ℤ).toNat ≤ n := by simp
    have hfin : (⟨(n : ℤ).toNat, Nat.lt_succ_of_le hle0⟩ : Fin (n + 1)) =
        ⟨n, Nat.lt_succ_self n⟩ := by ext; simp
    rw [hfin]; push_cast; linarith
  · omega
  · omega
  · push_cast; linarith

/-- Construct a `BoundsTable k` from finite strictly increasing bounds `Fin (size i + 1) → ℝ`. -/
@[expose, nolint defsWithUnderscore] def BoundsTable.ofFinBounds {k : ℕ} (size : Fin k → ℕ)
    (vals : ∀ i : Fin k, Fin (size i + 1) → ℝ)
    (hmono : ∀ i : Fin k, StrictMono (vals i)) : BoundsTable k where
  size := size
  bound i := BoundsTable.extendFinBounds (vals i)
  strictMono_bound := by intro i; exact strictMono_extendFinBounds (hmono i)
@[simp, grind =] theorem BoundsTable.ofFinBounds_size {k : ℕ} (size : Fin k → ℕ)
    (vals : ∀ i : Fin k, Fin (size i + 1) → ℝ) (hmono : ∀ i : Fin k, StrictMono (vals i)) :
    (BoundsTable.ofFinBounds size vals hmono).size = size := by rfl
@[simp, grind =] theorem BoundsTable.ofFinBounds_bound_coe {k : ℕ} (size : Fin k → ℕ)
    (vals : ∀ i : Fin k, Fin (size i + 1) → ℝ) (hmono : ∀ i : Fin k, StrictMono (vals i))
    (i : Fin k) (m : Fin (size i + 1)) :
    (BoundsTable.ofFinBounds size vals hmono).bound i (m : ℤ) = vals i m := by
  have hnot0 : ¬ (m : ℤ) < 0 := not_lt.mpr (Int.natCast_nonneg m.1)
  have hle : (m : ℤ).toNat ≤ size i := by
    simp only [Int.toNat_natCast]; exact Nat.le_of_lt_succ m.isLt
  simp only [BoundsTable.ofFinBounds, BoundsTable.extendFinBounds, hnot0, hle,
    ↓reduceIte, ↓reduceDIte]; congr 1

private lemma exampleRowStrictMono : StrictMono (![(0 : ℝ), 2, 3, 4] : Fin 4 → ℝ) := by
  intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num
/-- Concrete 2D bounds matrix with thresholds `(0, 2, 3, 4)` in both coordinates. -/
@[expose, nolint defsWithUnderscore] def exampleMatrixBounds : BoundsTable 2 :=
  BoundsTable.ofFinBounds (fun _ ↦ 3) (fun _ ↦ ![(0 : ℝ), 2, 3, 4])
    (by intro _; exact exampleRowStrictMono)

section Regions
variable {k : ℕ}

/-- Euclidean grid corner state `s^p = (M_{1, p_1}, …, M_{k, p_k})` for `p ∈ ℤ^k`. -/
def BoundsTable.stateAt (M : BoundsTable k) (p : Fin k → ℤ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i ↦ M.bound i (p i))
theorem BoundsTable.stateAt_def (M : BoundsTable k) (p : Fin k → ℤ) :
    M.stateAt p = WithLp.toLp 2 (fun i ↦ M.bound i (p i)) := by rfl
@[simp, grind =] theorem BoundsTable.stateAt_apply (M : BoundsTable k) (p : Fin k → ℤ)
    (i : Fin k) : M.stateAt p i = M.bound i (p i) := by rfl
/-- Strict monotonicity of `M.bound` makes `M.stateAt` injective on `ℤ^k`. -/
theorem BoundsTable.stateAt_injective (M : BoundsTable k) : Function.Injective M.stateAt :=
  fun _ _ hpq ↦ funext fun i ↦
    (M.strictMono_bound i).injective (congr_arg (fun s : EuclideanSpace ℝ (Fin k) ↦ s i) hpq)
/-- Zero-based index `(0, 2)` (1-based `(1, 3)`) maps to `(0, 3)` in `exampleMatrixBounds`. -/
theorem exampleMatrixBounds_stateAt_zero_two :
    exampleMatrixBounds.stateAt ![0, 2] = !₂[(0 : ℝ), 3] := by
  have h0 := BoundsTable.ofFinBounds_bound_coe (fun _ : Fin 2 ↦ 3)
    (fun _ ↦ ![(0 : ℝ), 2, 3, 4]) (by intro _; exact exampleRowStrictMono) 0 (0 : Fin 4)
  have h1 := BoundsTable.ofFinBounds_bound_coe (fun _ : Fin 2 ↦ 3)
    (fun _ ↦ ![(0 : ℝ), 2, 3, 4]) (by intro _; exact exampleRowStrictMono) 1 (2 : Fin 4)
  ext i; fin_cases i <;> [exact h0; exact h1]

/-- Full grid domain region `(0, size)` of a `BoundsTable`. -/
def BoundsTable.domainRegion (M : BoundsTable k) : IndexRegion k := ⟨0, fun i ↦ (M.size i : ℤ)⟩
theorem BoundsTable.domainRegion_def (M : BoundsTable k) :
    M.domainRegion = ⟨0, fun i ↦ (M.size i : ℤ)⟩ := by rfl
@[simp, grind =] theorem BoundsTable.domainRegion_pMin (M : BoundsTable k) :
    M.domainRegion.pMin = 0 := by rfl
@[simp, grind =] theorem BoundsTable.domainRegion_pMax (M : BoundsTable k) (i : Fin k) :
    M.domainRegion.pMax i = (M.size i : ℤ) := by rfl

/-- Discrete set of elementary cell indices `p ∈ ℤ^k` contained in `R = (pMin, pMax)`. -/
def IndexRegion.cells (R : IndexRegion k) : Set (Fin k → ℤ) :=
  {p | ∀ i, R.pMin i ≤ p i ∧ p i < R.pMax i}
theorem IndexRegion.cells_def (R : IndexRegion k) :
    R.cells = {p | ∀ i, R.pMin i ≤ p i ∧ p i < R.pMax i} := by rfl
@[simp, grind =] theorem IndexRegion.mem_cells_iff {R : IndexRegion k} {p : Fin k → ℤ} :
    p ∈ R.cells ↔ ∀ i, R.pMin i ≤ p i ∧ p i < R.pMax i := Iff.rfl

/-- Finite set of elementary cell indices contained in `R`. -/
@[expose, nolint defsWithUnderscore]
def IndexRegion.cellsFinset (R : IndexRegion k) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Ico (R.pMin i) (R.pMax i)
@[simp, grind =] theorem IndexRegion.mem_cellsFinset_iff {R : IndexRegion k} {p : Fin k → ℤ} :
    p ∈ R.cellsFinset ↔ p ∈ R.cells := by simp [IndexRegion.cellsFinset]
@[simp] theorem IndexRegion.coe_cellsFinset (R : IndexRegion k) :
    (R.cellsFinset : Set (Fin k → ℤ)) = R.cells := Set.ext fun _ ↦ R.mem_cellsFinset_iff
/-- Every discrete index region contains only finitely many integer cell indices. -/
theorem IndexRegion.finite_cells (R : IndexRegion k) : R.cells.Finite :=
  R.coe_cellsFinset ▸ R.cellsFinset.finite_toSet

/-- Discrete cell count `∏ᵢ (pMax i - pMin i).toNat` of an `IndexRegion`. -/
def IndexRegion.discreteVolume (R : IndexRegion k) : ℕ :=
  ∏ i : Fin k, (R.pMax i - R.pMin i).toNat
theorem IndexRegion.discreteVolume_def (R : IndexRegion k) :
    R.discreteVolume = ∏ i : Fin k, (R.pMax i - R.pMin i).toNat := by rfl

/-- An index region `R` is valid (nonempty) when `R.pMin i < R.pMax i` in every dimension `i`. -/
@[expose, nolint defsWithUnderscore]
def IndexRegion.IsValid (R : IndexRegion k) : Prop := ∀ i, R.pMin i < R.pMax i
theorem IndexRegion.isValid_def (R : IndexRegion k) : R.IsValid = ∀ i, R.pMin i < R.pMax i := by rfl
@[simp, grind =] theorem IndexRegion.isValid_iff {R : IndexRegion k} :
    R.IsValid ↔ ∀ i, R.pMin i < R.pMax i := Iff.rfl
/-- Computable decidability of `IndexRegion.IsValid`. -/
instance instDecidablePredIsValid : DecidablePred (@IndexRegion.IsValid k) :=
  fun R ↦ inferInstanceAs (Decidable (∀ i, R.pMin i < R.pMax i))
theorem IndexRegion.pMin_mem_cells {R : IndexRegion k} (hR : R.IsValid) : R.pMin ∈ R.cells :=
  fun i ↦ ⟨le_rfl, hR i⟩
/-- Discrete cell nonemptiness is equivalent to `R.IsValid`. -/
theorem IndexRegion.cells_nonempty_iff_isValid (R : IndexRegion k) :
    R.cells.Nonempty ↔ R.IsValid :=
  ⟨fun ⟨_, hp⟩ i ↦ lt_of_le_of_lt (hp i).1 (hp i).2, fun hR ↦ ⟨R.pMin, R.pMin_mem_cells hR⟩⟩
theorem IndexRegion.cells_eq_empty_of_not_isValid {R : IndexRegion k} (hR : ¬ R.IsValid) :
    R.cells = ∅ := Set.not_nonempty_iff_eq_empty.mp (mt R.cells_nonempty_iff_isValid.mp hR)

/-- `R` lies within the grid bounds of `M` when `0 ≤ R.pMin i` and `R.pMax i ≤ M.size i`. -/
@[expose, nolint defsWithUnderscore]
def IndexRegion.InGrid (M : BoundsTable k) (R : IndexRegion k) : Prop :=
  ∀ i, 0 ≤ R.pMin i ∧ R.pMax i ≤ (M.size i : ℤ)
theorem IndexRegion.inGrid_def (M : BoundsTable k) (R : IndexRegion k) :
    R.InGrid M = ∀ i, 0 ≤ R.pMin i ∧ R.pMax i ≤ (M.size i : ℤ) := by rfl
@[simp, grind =] theorem IndexRegion.inGrid_iff {M : BoundsTable k} {R : IndexRegion k} :
    R.InGrid M ↔ ∀ i, 0 ≤ R.pMin i ∧ R.pMax i ≤ (M.size i : ℤ) := Iff.rfl
/-- Computable decidability of `IndexRegion.InGrid M`. -/
instance instDecidablePredInGrid (M : BoundsTable k) :
    DecidablePred (IndexRegion.InGrid M) :=
  fun R ↦ inferInstanceAs (Decidable (∀ i, 0 ≤ R.pMin i ∧ R.pMax i ≤ (M.size i : ℤ)))

/-- Half-open Euclidean `StateBox` corresponding to `R` under `M`. -/
def IndexRegion.toStateBox (M : BoundsTable k) (R : IndexRegion k) : StateBox k where
  lo i := M.bound i (R.pMin i)
  hi i := M.bound i (R.pMax i)
theorem IndexRegion.toStateBox_def (M : BoundsTable k) (R : IndexRegion k) :
    R.toStateBox M = ⟨fun i ↦ M.bound i (R.pMin i), fun i ↦ M.bound i (R.pMax i)⟩ := by rfl
@[simp, grind =] theorem IndexRegion.toStateBox_lo (M : BoundsTable k) (R : IndexRegion k)
    (i : Fin k) : (R.toStateBox M).lo i = M.bound i (R.pMin i) := by rfl
@[simp, grind =] theorem IndexRegion.toStateBox_hi (M : BoundsTable k) (R : IndexRegion k)
    (i : Fin k) : (R.toStateBox M).hi i = M.bound i (R.pMax i) := by rfl

/-- Continuous subset of `EuclideanSpace ℝ (Fin k)` represented by `R` under `M`. -/
def IndexRegion.toStateSet (M : BoundsTable k) (R : IndexRegion k) :
    Set (EuclideanSpace ℝ (Fin k)) := (R.toStateBox M).toSet
theorem IndexRegion.toStateSet_def (M : BoundsTable k) (R : IndexRegion k) :
    R.toStateSet M = (R.toStateBox M).toSet := by rfl
@[simp, grind =] theorem IndexRegion.mem_toStateSet_iff {M : BoundsTable k} {R : IndexRegion k}
    {s : EuclideanSpace ℝ (Fin k)} :
    s ∈ R.toStateSet M ↔ ∀ i, M.bound i (R.pMin i) ≤ s i ∧ s i < M.bound i (R.pMax i) := Iff.rfl
@[grind =] theorem IndexRegion.stateAt_mem_toStateSet_iff (M : BoundsTable k)
    (R : IndexRegion k) (p : Fin k → ℤ) : M.stateAt p ∈ R.toStateSet M ↔ p ∈ R.cells :=
  forall_congr' fun i ↦ and_congr (M.strictMono_bound i).le_iff_le (M.strictMono_bound i).lt_iff_lt

/-- Single elementary cell `[p, p + 1)` as an `IndexRegion`. -/
def IndexRegion.unitCell (p : Fin k → ℤ) : IndexRegion k := ⟨p, fun i ↦ p i + 1⟩
/-- Every unit cell `[p, p + 1)` is valid. -/
theorem IndexRegion.unitCell_isValid (p : Fin k → ℤ) : (IndexRegion.unitCell p).IsValid :=
  fun i ↦ lt_add_one (p i)
@[grind =] theorem IndexRegion.mem_unitCell_cells_iff {p q : Fin k → ℤ} :
    q ∈ (IndexRegion.unitCell p).cells ↔ q = p := by
  simp only [unitCell, mem_cells_iff, funext_iff]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ by omega, fun h ↦ by rw [h]; omega⟩

/-- Coordinatewise intersection `R₁ ∩ R₂` of two `IndexRegion`s. -/
@[expose, nolint defsWithUnderscore]
def IndexRegion.inter (R₁ R₂ : IndexRegion k) : IndexRegion k where
  pMin i := max (R₁.pMin i) (R₂.pMin i)
  pMax i := min (R₁.pMax i) (R₂.pMax i)
@[simp, grind =] theorem IndexRegion.inter_cells (R₁ R₂ : IndexRegion k) :
    (R₁.inter R₂).cells = R₁.cells ∩ R₂.cells := by
  ext p; simp only [inter, mem_cells_iff, Set.mem_inter_iff, max_le_iff, lt_min_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ ⟨(h i).1.1, (h i).2.1⟩, fun i ↦ ⟨(h i).1.2, (h i).2.2⟩⟩,
    fun ⟨h1, h2⟩ i ↦ ⟨⟨(h1 i).1, (h2 i).1⟩, ⟨(h1 i).2, (h2 i).2⟩⟩⟩
@[simp, grind =] theorem IndexRegion.inter_toStateSet (M : BoundsTable k) (R₁ R₂ : IndexRegion k) :
    (R₁.inter R₂).toStateSet M = R₁.toStateSet M ∩ R₂.toStateSet M := by
  ext s
  have hmax := fun i ↦ (M.strictMono_bound i).monotone.map_max (a := R₁.pMin i) (b := R₂.pMin i)
  have hmin := fun i ↦ (M.strictMono_bound i).monotone.map_min (a := R₁.pMax i) (b := R₂.pMax i)
  simp only [inter, mem_toStateSet_iff, Set.mem_inter_iff, hmax, hmin, max_le_iff, lt_min_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ ⟨(h i).1.1, (h i).2.1⟩, fun i ↦ ⟨(h i).1.2, (h i).2.2⟩⟩,
    fun ⟨h1, h2⟩ i ↦ ⟨⟨(h1 i).1, (h2 i).1⟩, ⟨(h1 i).2, (h2 i).2⟩⟩⟩

/-- Continuous state-set nonemptiness `(R.toStateSet M).Nonempty` is equivalent to `R.IsValid`. -/
theorem IndexRegion.toStateSet_nonempty_iff_isValid (M : BoundsTable k) (R : IndexRegion k) :
    (R.toStateSet M).Nonempty ↔ R.IsValid := by
  rw [toStateSet, StateBox.toSet_nonempty_iff_isNonempty]
  exact (forall_congr' fun i ↦ (M.strictMono_bound i).lt_iff_lt :
    (∀ i, M.bound i (R.pMin i) < M.bound i (R.pMax i)) ↔ R.IsValid)

/-- Coordinate characterization of discrete cell inclusion for a valid region `R₁`. -/
theorem IndexRegion.cells_subset_iff_bounds {R₁ R₂ : IndexRegion k} (h₁ : R₁.IsValid) :
    R₁.cells ⊆ R₂.cells ↔ ∀ i, R₂.pMin i ≤ R₁.pMin i ∧ R₁.pMax i ≤ R₂.pMax i := by
  constructor
  · intro hsub i
    have hmin : R₂.pMin i ≤ R₁.pMin i ∧ R₁.pMin i < R₂.pMax i := hsub (R₁.pMin_mem_cells h₁) i
    have htop : (fun j ↦ R₁.pMax j - 1) ∈ R₁.cells := fun j ↦ by
      change R₁.pMin j ≤ R₁.pMax j - 1 ∧ R₁.pMax j - 1 < R₁.pMax j; have hj := h₁ j; omega
    have hmax : R₂.pMin i ≤ R₁.pMax i - 1 ∧ R₁.pMax i - 1 < R₂.pMax i := hsub htop i; omega
  · exact fun h _ hp i ↦ ⟨le_trans (h i).1 (hp i).1, lt_of_lt_of_le (hp i).2 (h i).2⟩
/-- Discrete cell inclusion `R₁.cells ⊆ R₂.cells` is equivalent to `R₁.toStateSet M ⊆
R₂.toStateSet M`. -/
theorem IndexRegion.cells_subset_iff_toStateSet_subset (M : BoundsTable k)
    (R₁ R₂ : IndexRegion k) : R₁.cells ⊆ R₂.cells ↔ R₁.toStateSet M ⊆ R₂.toStateSet M := by
  constructor
  · intro hsub; by_cases h₁ : R₁.IsValid
    · have hb := (R₁.cells_subset_iff_bounds h₁).mp hsub
      exact fun s hs i ↦ ⟨le_trans ((M.strictMono_bound i).monotone (hb i).1) (hs i).1,
        lt_of_lt_of_le (hs i).2 ((M.strictMono_bound i).monotone (hb i).2)⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp (mt (R₁.toStateSet_nonempty_iff_isValid M).mp h₁)]
      exact Set.empty_subset _
  · exact fun hsub p hp ↦ (R₂.stateAt_mem_toStateSet_iff M p).mp
      (hsub ((R₁.stateAt_mem_toStateSet_iff M p).mpr hp))
/-- Two valid index regions are equal if and only if they contain the same discrete cells. -/
theorem IndexRegion.eq_iff_cells_eq {R₁ R₂ : IndexRegion k}
    (h₁ : R₁.IsValid) (h₂ : R₂.IsValid) : R₁ = R₂ ↔ R₁.cells = R₂.cells := by
  refine ⟨fun h ↦ h ▸ rfl, fun heq ↦ ?_⟩; have hb₁ := (R₁.cells_subset_iff_bounds h₁).mp heq.subset
  have hb₂ := (R₂.cells_subset_iff_bounds h₂).mp heq.symm.subset
  ext i <;> [exact le_antisymm (hb₂ i).1 (hb₁ i).1; exact le_antisymm (hb₁ i).2 (hb₂ i).2]
/-- Valid index regions are equal iff they represent the same continuous state set. -/
theorem IndexRegion.eq_iff_toStateSet_eq (M : BoundsTable k) {R₁ R₂ : IndexRegion k}
    (h₁ : R₁.IsValid) (h₂ : R₂.IsValid) : R₁ = R₂ ↔ R₁.toStateSet M = R₂.toStateSet M := by
  rw [IndexRegion.eq_iff_cells_eq h₁ h₂]
  exact ⟨fun h ↦ Set.Subset.antisymm ((R₁.cells_subset_iff_toStateSet_subset M R₂).mp h.subset)
      ((R₂.cells_subset_iff_toStateSet_subset M R₁).mp h.symm.subset),
    fun h ↦ Set.Subset.antisymm ((R₁.cells_subset_iff_toStateSet_subset M R₂).mpr h.subset)
      ((R₂.cells_subset_iff_toStateSet_subset M R₁).mpr h.symm.subset)⟩
theorem IndexRegion.disjoint_cells_iff_not_inter_isValid (R₁ R₂ : IndexRegion k) :
    Disjoint R₁.cells R₂.cells ↔ ¬ (R₁.inter R₂).IsValid := by
  rw [Set.disjoint_iff_inter_eq_empty, ← IndexRegion.inter_cells,
    ← Set.not_nonempty_iff_eq_empty, IndexRegion.cells_nonempty_iff_isValid]
/-- Disjointness of `R₁.cells` and `R₂.cells` is equivalent to disjointness of `toStateSet M`. -/
theorem IndexRegion.disjoint_cells_iff_disjoint_toStateSet (M : BoundsTable k)
    (R₁ R₂ : IndexRegion k) :
    Disjoint R₁.cells R₂.cells ↔ Disjoint (R₁.toStateSet M) (R₂.toStateSet M) := by
  rw [IndexRegion.disjoint_cells_iff_not_inter_isValid, Set.disjoint_iff_inter_eq_empty,
    ← IndexRegion.inter_toStateSet M, ← Set.not_nonempty_iff_eq_empty,
    IndexRegion.toStateSet_nonempty_iff_isValid]

/-- Lookup the unique elementary cell index `p ∈ [0, M.size)` containing `s` in the grid domain. -/
noncomputable def BoundsTable.cellOfState (M : BoundsTable k)
    (s : EuclideanSpace ℝ (Fin k)) : Fin k → ℤ := fun i ↦ by
  classical
  let S := (Finset.Ico (0 : ℤ) (M.size i : ℤ)).filter fun z ↦ M.bound i z ≤ s i
  exact if h : S.Nonempty then S.max' h else 0
/-- Interval bracket specification for `M.cellOfState s` on `M.domainRegion.toStateSet M`. -/
theorem BoundsTable.cellOfState_spec (M : BoundsTable k)
    {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ M.domainRegion.toStateSet M) (i : Fin k) :
    0 ≤ M.cellOfState s i ∧ M.cellOfState s i < (M.size i : ℤ) ∧
      M.bound i (M.cellOfState s i) ≤ s i ∧ s i < M.bound i (M.cellOfState s i + 1) := by
  classical
  have hpos : (0 : ℤ) < (M.size i : ℤ) :=
    (M.strictMono_bound i).lt_iff_lt.mp (lt_of_le_of_lt (hs i).1 (hs i).2)
  let S := (Finset.Ico (0 : ℤ) (M.size i : ℤ)).filter fun z ↦ M.bound i z ≤ s i
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hpos⟩, (hs i).1⟩⟩
  set m := S.max' hne
  have hceq : M.cellOfState s i = m := by
    change (if h : S.Nonempty then S.max' h else 0) = m; simp only [hne, ↓reduceDIte]; rfl
  rw [hceq]; obtain ⟨hm_ico, hm_le⟩ := Finset.mem_filter.mp (Finset.max'_mem S hne)
  obtain ⟨hm0, hmsz⟩ := Finset.mem_Ico.mp hm_ico; refine ⟨hm0, hmsz, hm_le, ?_⟩; by_contra hnot
  have hle_succ : M.bound i (m + 1) ≤ s i := not_lt.mp hnot
  by_cases hsucc_eq : m + 1 = (M.size i : ℤ)
  · rw [hsucc_eq] at hle_succ; exact not_lt_of_ge hle_succ (hs i).2
  · have hle_max := Finset.le_max' S (m + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hle_succ⟩)
    omega
/-- For any `s ∈ M.domainRegion.toStateSet M`, `M.cellOfState s ∈ M.domainRegion.cells`. -/
theorem BoundsTable.cellOfState_mem_domainRegion (M : BoundsTable k)
    {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ M.domainRegion.toStateSet M) :
    M.cellOfState s ∈ M.domainRegion.cells :=
  fun i ↦ ⟨(M.cellOfState_spec hs i).1, (M.cellOfState_spec hs i).2.1⟩
/-- On the grid domain, `s ∈ R.toStateSet M` holds if and only if `M.cellOfState s ∈ R.cells`. -/
theorem BoundsTable.mem_toStateSet_iff_cellOfState_mem_cells (M : BoundsTable k)
    (R : IndexRegion k) {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ M.domainRegion.toStateSet M) :
    s ∈ R.toStateSet M ↔ M.cellOfState s ∈ R.cells := by
  simp only [IndexRegion.mem_toStateSet_iff, IndexRegion.mem_cells_iff]
  refine forall_congr' fun i ↦ ?_; obtain ⟨_, _, hlo, hhi⟩ := M.cellOfState_spec hs i
  refine ⟨fun ⟨hs1, hs2⟩ ↦ ⟨?_, ?_⟩, fun ⟨hc1, hc2⟩ ↦
    ⟨le_trans ((M.strictMono_bound i).monotone hc1) hlo, lt_of_lt_of_le hhi
      ((M.strictMono_bound i).monotone (show M.cellOfState s i + 1 ≤ R.pMax i by omega))⟩⟩
  · by_contra hlt
    linarith [(M.strictMono_bound i).monotone (show M.cellOfState s i + 1 ≤ R.pMin i by omega)]
  · by_contra hge
    linarith [(M.strictMono_bound i).monotone (show R.pMax i ≤ M.cellOfState s i by omega)]
@[simp, grind =] theorem BoundsTable.cellOfState_stateAt (M : BoundsTable k)
    {p : Fin k → ℤ} (hp : p ∈ M.domainRegion.cells) : M.cellOfState (M.stateAt p) = p := by
  have hs := (M.domainRegion.stateAt_mem_toStateSet_iff M p).mpr hp
  have hmem := ((IndexRegion.unitCell p).stateAt_mem_toStateSet_iff M p).mpr
    (IndexRegion.mem_unitCell_cells_iff.mpr rfl)
  exact IndexRegion.mem_unitCell_cells_iff.mp
    ((M.mem_toStateSet_iff_cellOfState_mem_cells (IndexRegion.unitCell p) hs).mp hmem)
end Regions

/-! ### 3. Expansion rules and rectangular difference characterization -/

section ExpansionRules
variable {k : ℕ} {A : Type*}

/-- `S ⊆ ℤ^k` is a nonempty rectangular cell set when `S = R.cells` for some valid `R`. -/
def IsRectangularCellSet (S : Set (Fin k → ℤ)) : Prop :=
  ∃ R : IndexRegion k, R.IsValid ∧ R.cells = S
theorem isRectangularCellSet_def (S : Set (Fin k → ℤ)) :
    IsRectangularCellSet S = ∃ R : IndexRegion k, R.IsValid ∧ R.cells = S := by rfl
@[simp, grind =] theorem isRectangularCellSet_iff {S : Set (Fin k → ℤ)} :
    IsRectangularCellSet S ↔ ∃ R : IndexRegion k, R.IsValid ∧ R.cells = S := Iff.rfl

/-- `U ⊆ ℝ^k` is a nonempty grid-aligned rectangular state set when `U = R.toStateSet M` for some
valid `R`. -/
def IsRectangularStateSet (M : BoundsTable k) (U : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  ∃ R : IndexRegion k, R.IsValid ∧ R.toStateSet M = U
theorem isRectangularStateSet_def (M : BoundsTable k) (U : Set (EuclideanSpace ℝ (Fin k))) :
    IsRectangularStateSet M U = ∃ R : IndexRegion k, R.IsValid ∧ R.toStateSet M = U := by rfl
@[simp, grind =] theorem isRectangularStateSet_iff {M : BoundsTable k}
    {U : Set (EuclideanSpace ℝ (Fin k))} :
    IsRectangularStateSet M U ↔ ∃ R : IndexRegion k, R.IsValid ∧ R.toStateSet M = U := Iff.rfl

private lemma box_trimUpper_sdiff {α : Type*} [LinearOrder α] {lo hi lo' hi' : Fin k → α}
    {d : Fin k} (hother : ∀ j, j ≠ d → lo' j ≤ lo j ∧ hi j ≤ hi' j)
    (hd1 : lo' d ≤ lo d) (hd2 : lo d < hi' d) (x : Fin k → α) :
    (∀ i, Function.update lo d (hi' d) i ≤ x i ∧ x i < hi i) ↔
      (∀ i, lo i ≤ x i ∧ x i < hi i) ∧ ¬ (∀ i, lo' i ≤ x i ∧ x i < hi' i) := by
  constructor
  · intro hx
    refine ⟨fun i ↦ ?_, fun hx' ↦ not_lt_of_ge (by simpa using (hx d).1) (hx' d).2⟩
    rcases eq_or_ne i d with rfl | hi
    · exact ⟨le_trans (le_of_lt hd2) (by simpa using (hx i).1), (hx i).2⟩
    · simpa [hi] using hx i
  · rintro ⟨hxR, hxR'⟩ i
    rcases eq_or_ne i d with rfl | hi
    · simp only [Function.update_self]; refine ⟨?_, (hxR i).2⟩
      by_contra hlt; apply hxR'; intro j
      rcases eq_or_ne j i with rfl | hj
      · exact ⟨le_trans hd1 (hxR j).1, not_le.mp hlt⟩
      · exact ⟨le_trans (hother j hj).1 (hxR j).1, lt_of_lt_of_le (hxR j).2 (hother j hj).2⟩
    · simpa [hi] using hxR i
private lemma box_trimLower_sdiff {α : Type*} [LinearOrder α] {lo hi lo' hi' : Fin k → α}
    {d : Fin k} (hother : ∀ j, j ≠ d → lo' j ≤ lo j ∧ hi j ≤ hi' j)
    (hd2 : lo' d < hi d) (hd3 : hi d ≤ hi' d) (x : Fin k → α) :
    (∀ i, lo i ≤ x i ∧ x i < Function.update hi d (lo' d) i) ↔
      (∀ i, lo i ≤ x i ∧ x i < hi i) ∧ ¬ (∀ i, lo' i ≤ x i ∧ x i < hi' i) := by
  constructor
  · intro hx
    refine ⟨fun i ↦ ?_, fun hx' ↦ not_lt_of_ge (hx' d).1 (by simpa using (hx d).2)⟩
    rcases eq_or_ne i d with rfl | hi
    · exact ⟨(hx i).1, lt_trans (by simpa using (hx i).2) hd2⟩
    · simpa [hi] using hx i
  · rintro ⟨hxR, hxR'⟩ i
    rcases eq_or_ne i d with rfl | hi
    · simp only [Function.update_self]; refine ⟨(hxR i).1, ?_⟩
      by_contra hge; apply hxR'; intro j
      rcases eq_or_ne j i with rfl | hj
      · exact ⟨not_lt.mp hge, lt_of_lt_of_le (hxR j).2 hd3⟩
      · exact ⟨le_trans (hother j hj).1 (hxR j).1, lt_of_lt_of_le (hxR j).2 (hother j hj).2⟩
    · simpa [hi] using hxR i
private lemma trimUpper_cells_eq_sdiff {R R' : IndexRegion k} {d : Fin k}
    (hother : ∀ j, j ≠ d → R'.pMin j ≤ R.pMin j ∧ R.pMax j ≤ R'.pMax j)
    (hd1 : R'.pMin d ≤ R.pMin d) (hd2 : R.pMin d < R'.pMax d) :
    (IndexRegion.mk (Function.update R.pMin d (R'.pMax d)) R.pMax).cells = R.cells \ R'.cells :=
  Set.ext fun x ↦ box_trimUpper_sdiff hother hd1 hd2 x
private lemma trimLower_cells_eq_sdiff {R R' : IndexRegion k} {d : Fin k}
    (hother : ∀ j, j ≠ d → R'.pMin j ≤ R.pMin j ∧ R.pMax j ≤ R'.pMax j)
    (hd2 : R'.pMin d < R.pMax d) (hd3 : R.pMax d ≤ R'.pMax d) :
    (IndexRegion.mk R.pMin (Function.update R.pMax d (R'.pMin d))).cells = R.cells \ R'.cells :=
  Set.ext fun x ↦ box_trimLower_sdiff hother hd2 hd3 x
private lemma trimUpper_toStateSet_eq_sdiff (M : BoundsTable k) {R R' : IndexRegion k} {d : Fin k}
    (hother : ∀ j, j ≠ d → R'.pMin j ≤ R.pMin j ∧ R.pMax j ≤ R'.pMax j)
    (hd1 : R'.pMin d ≤ R.pMin d) (hd2 : R.pMin d < R'.pMax d) :
    (IndexRegion.mk (Function.update R.pMin d (R'.pMax d)) R.pMax).toStateSet M =
      R.toStateSet M \ R'.toStateSet M := by
  ext s
  have hupd : ∀ i, M.bound i (Function.update R.pMin d (R'.pMax d) i) =
      Function.update (fun j ↦ M.bound j (R.pMin j)) d (M.bound d (R'.pMax d)) i := fun i ↦ by
    rcases eq_or_ne i d with rfl | hi <;> [simp; simp [hi]]
  simp only [IndexRegion.mem_toStateSet_iff, Set.mem_sdiff, hupd]
  exact box_trimUpper_sdiff
    (fun j hj ↦ ⟨(M.strictMono_bound j).monotone (hother j hj).1,
      (M.strictMono_bound j).monotone (hother j hj).2⟩)
    ((M.strictMono_bound d).monotone hd1) ((M.strictMono_bound d) hd2) s.ofLp
private lemma trimLower_toStateSet_eq_sdiff (M : BoundsTable k) {R R' : IndexRegion k} {d : Fin k}
    (hother : ∀ j, j ≠ d → R'.pMin j ≤ R.pMin j ∧ R.pMax j ≤ R'.pMax j)
    (hd2 : R'.pMin d < R.pMax d) (hd3 : R.pMax d ≤ R'.pMax d) :
    (IndexRegion.mk R.pMin (Function.update R.pMax d (R'.pMin d))).toStateSet M =
      R.toStateSet M \ R'.toStateSet M := by
  ext s
  have hupd : ∀ i, M.bound i (Function.update R.pMax d (R'.pMin d) i) =
      Function.update (fun j ↦ M.bound j (R.pMax j)) d (M.bound d (R'.pMin d)) i := fun i ↦ by
    rcases eq_or_ne i d with rfl | hi <;> [simp; simp [hi]]
  simp only [IndexRegion.mem_toStateSet_iff, Set.mem_sdiff, hupd]
  exact box_trimLower_sdiff
    (fun j hj ↦ ⟨(M.strictMono_bound j).monotone (hother j hj).1,
      (M.strictMono_bound j).monotone (hother j hj).2⟩)
    ((M.strictMono_bound d) hd2) ((M.strictMono_bound d).monotone hd3) s.ofLp

/-- Exact geometric characterization of Expansion Rule 3 on discrete cell sets: `R.cells \ R'.cells`
is empty or rectangular if and only if `R` and `R'` are disjoint, `R ⊆ R'`, or `R'` covers `R` in
all dimensions except one dimension `d` in which it trims strictly one end of `R`. -/
theorem cells_sdiff_empty_or_rectangular_iff (R R' : IndexRegion k) :
    (R.cells \ R'.cells = ∅ ∨ IsRectangularCellSet (R.cells \ R'.cells)) ↔
      (Disjoint R.cells R'.cells ∨ R.cells ⊆ R'.cells ∨
        ∃ d : Fin k, (∀ j, j ≠ d → R'.pMin j ≤ R.pMin j ∧ R.pMax j ≤ R'.pMax j) ∧
          ((R'.pMin d ≤ R.pMin d ∧ R.pMin d < R'.pMax d ∧ R'.pMax d < R.pMax d) ∨
           (R.pMin d < R'.pMin d ∧ R'.pMin d < R.pMax d ∧ R.pMax d ≤ R'.pMax d))) := by
  by_cases hR : R.IsValid
  · constructor
    · intro hL
      by_cases hdisj : Disjoint R.cells R'.cells
      · exact Or.inl hdisj
      · by_cases hsub : R.cells ⊆ R'.cells
        · exact Or.inr (Or.inl hsub)
        · right; right
          rcases hL with he | ⟨Q, _, hQeq⟩
          · exact False.elim (hsub (Set.sdiff_eq_empty.mp he))
          obtain ⟨x, hxR, hxR'⟩ := Set.not_disjoint_iff.mp hdisj
          have hex_bad : ∃ d : Fin k, ¬ (R'.pMin d ≤ R.pMin d ∧ R.pMax d ≤ R'.pMax d) := by
            by_contra hall; push Not at hall; exact hsub ((R.cells_subset_iff_bounds hR).mpr hall)
          rcases hex_bad with ⟨d, hbad_d⟩
          have mk_witness : ∀ i : Fin k, ¬ (R'.pMin i ≤ R.pMin i ∧ R.pMax i ≤ R'.pMax i) →
              ∃ z : ℤ, (R.pMin i ≤ z ∧ z < R.pMax i) ∧ ¬ (R'.pMin i ≤ z ∧ z < R'.pMax i) := by
            intro i hi
            by_cases h1 : R'.pMin i ≤ R.pMin i
            · have h2 : R'.pMax i < R.pMax i := not_le.mp fun h2 ↦ hi ⟨h1, h2⟩
              have hxi := (hxR i).1; have hxi' := (hxR' i).2
              exact ⟨R.pMax i - 1, ⟨by omega, by omega⟩, by omega⟩
            · exact ⟨R.pMin i, ⟨le_rfl, hR i⟩, fun h ↦ h1 h.1⟩
          have upd_mem_Q : ∀ (i : Fin k) (z : ℤ), (R.pMin i ≤ z ∧ z < R.pMax i) →
              ¬ (R'.pMin i ≤ z ∧ z < R'.pMax i) → Function.update x i z ∈ Q.cells := by
            intro i z hzR hzR'; rw [hQeq]
            refine ⟨fun j ↦ ?_, fun hmem' ↦ hzR' (by simpa using hmem' i)⟩
            rcases eq_or_ne j i with rfl | hj
            · simpa using hzR
            · simpa [hj] using hxR j
          obtain ⟨zd, hzdR, hzdR'⟩ := mk_witness d hbad_d
          have hupd_d := upd_mem_Q d zd hzdR hzdR'
          have hx_other : ∀ j, j ≠ d → Q.pMin j ≤ x j ∧ x j < Q.pMax j :=
            fun j hj ↦ by simpa [hj] using hupd_d j
          have hother : ∀ j, j ≠ d → R'.pMin j ≤ R.pMin j ∧ R.pMax j ≤ R'.pMax j := by
            intro j hj; by_contra hbad_j
            obtain ⟨zj, hzjR, hzjR'⟩ := mk_witness j hbad_j
            have hupd_j := upd_mem_Q j zj hzjR hzjR'
            have hx_in_Q : x ∈ Q.cells := fun i ↦ by
              rcases eq_or_ne i d with rfl | hi
              · simpa [Ne.symm hj] using hupd_j i
              · exact hx_other i hi
            rw [hQeq] at hx_in_Q; exact hx_in_Q.2 hxR'
          refine ⟨d, hother, ?_⟩
          have hxdR := hxR d; have hxdR' := hxR' d
          by_cases hd1 : R'.pMin d ≤ R.pMin d
          · exact Or.inl ⟨hd1, by omega, not_le.mp fun h2 ↦ hbad_d ⟨hd1, h2⟩⟩
          · refine Or.inr ⟨not_le.mp hd1, by omega, ?_⟩
            by_contra hnot
            have hlo_Q := upd_mem_Q d (R.pMin d) ⟨le_rfl, hR d⟩ (by omega)
            have hhi_Q := upd_mem_Q d (R.pMax d - 1) ⟨by omega, by omega⟩ (by omega)
            have hQmin : Q.pMin d ≤ R.pMin d := by simpa using (hlo_Q d).1
            have hQmax : R.pMax d - 1 < Q.pMax d := by simpa using (hhi_Q d).2
            have hx_in_Q : x ∈ Q.cells := fun i ↦ by
              rcases eq_or_ne i d with rfl | hi
              · omega
              · exact hx_other i hi
            rw [hQeq] at hx_in_Q; exact hx_in_Q.2 hxR'
    · rintro (hdisj | hsub | ⟨d, hother, htrim⟩)
      · exact Or.inr ⟨R, hR, hdisj.sdiff_eq_left.symm⟩
      · exact Or.inl (Set.sdiff_eq_empty.mpr hsub)
      · right
        rcases htrim with ⟨hd1, hd2, hd3⟩ | ⟨hd1, hd2, hd3⟩
        · refine ⟨⟨Function.update R.pMin d (R'.pMax d), R.pMax⟩, fun i ↦ ?_,
            trimUpper_cells_eq_sdiff hother hd1 hd2⟩
          rcases eq_or_ne i d with rfl | hi <;> [simpa using hd3; simpa [hi] using hR i]
        · refine ⟨⟨R.pMin, Function.update R.pMax d (R'.pMin d)⟩, fun i ↦ ?_,
            trimLower_cells_eq_sdiff hother hd2 hd3⟩
          rcases eq_or_ne i d with rfl | hi <;> [simpa using hd1; simpa [hi] using hR i]
  · simp [R.cells_eq_empty_of_not_isValid hR]

/-- Continuous counterpart of `cells_sdiff_empty_or_rectangular_iff` on `toStateSet M`. -/
theorem toStateSet_sdiff_empty_or_rectangular_iff (M : BoundsTable k) (R R' : IndexRegion k) :
    (R.toStateSet M \ R'.toStateSet M = ∅ ∨
        IsRectangularStateSet M (R.toStateSet M \ R'.toStateSet M)) ↔
      (Disjoint R.cells R'.cells ∨ R.cells ⊆ R'.cells ∨
        ∃ d : Fin k, (∀ j, j ≠ d → R'.pMin j ≤ R.pMin j ∧ R.pMax j ≤ R'.pMax j) ∧
          ((R'.pMin d ≤ R.pMin d ∧ R.pMin d < R'.pMax d ∧ R'.pMax d < R.pMax d) ∨
           (R.pMin d < R'.pMin d ∧ R'.pMin d < R.pMax d ∧ R.pMax d ≤ R'.pMax d))) := by
  rw [← cells_sdiff_empty_or_rectangular_iff]
  constructor
  · rintro (he | ⟨Q, hQ, hQeq⟩)
    · exact Or.inl (Set.sdiff_eq_empty.mpr
        ((R.cells_subset_iff_toStateSet_subset M R').mpr (Set.sdiff_eq_empty.mp he)))
    · refine Or.inr ⟨Q, hQ, Set.ext fun p ↦ ?_⟩
      rw [← Q.stateAt_mem_toStateSet_iff M p, hQeq, Set.mem_sdiff,
        R.stateAt_mem_toStateSet_iff M p, R'.stateAt_mem_toStateSet_iff M p, Set.mem_sdiff]
  · intro hcell
    have hrhs := (cells_sdiff_empty_or_rectangular_iff R R').mp hcell
    by_cases hR : R.IsValid
    · rcases hrhs with hdisj | hsub | ⟨d, hother, htrim⟩
      · exact Or.inr ⟨R, hR,
          ((R.disjoint_cells_iff_disjoint_toStateSet M R').mp hdisj).sdiff_eq_left.symm⟩
      · exact Or.inl (Set.sdiff_eq_empty.mpr
          ((R.cells_subset_iff_toStateSet_subset M R').mp hsub))
      · right
        rcases htrim with ⟨hd1, hd2, hd3⟩ | ⟨hd1, hd2, hd3⟩
        · refine ⟨⟨Function.update R.pMin d (R'.pMax d), R.pMax⟩, fun i ↦ ?_,
            trimUpper_toStateSet_eq_sdiff M hother hd1 hd2⟩
          rcases eq_or_ne i d with rfl | hi <;> [simpa using hd3; simpa [hi] using hR i]
        · refine ⟨⟨R.pMin, Function.update R.pMax d (R'.pMin d)⟩, fun i ↦ ?_,
            trimLower_toStateSet_eq_sdiff M hother hd2 hd3⟩
          rcases eq_or_ne i d with rfl | hi <;> [simpa using hd1; simpa [hi] using hR i]
    · left
      rw [Set.not_nonempty_iff_eq_empty.mp (mt (R.toStateSet_nonempty_iff_isValid M).mp hR),
        Set.empty_sdiff]

/-- Boolean coordinate test checking whether `R` fails to be covered by `R'` along dimension `d`. -/
@[expose] def IndexRegion.coordNotCovered (R R' : IndexRegion k) (d : Fin k) : Bool :=
  decide (¬ (R'.pMin d ≤ R.pMin d ∧ R.pMax d ≤ R'.pMax d))
private lemma coordNotCovered_eq_true_iff {R R' : IndexRegion k} {d : Fin k} :
    R.coordNotCovered R' d = true ↔ ¬ (R'.pMin d ≤ R.pMin d ∧ R.pMax d ≤ R'.pMax d) :=
  decide_eq_true_iff
/-- Computable residual region for `R \ R'`: `none` when `R ⊆ R'`, `some R` when valid and
disjoint, and the single-dimension trimmed sub-region otherwise. -/
@[expose] def IndexRegion.sdiffResidual (R R' : IndexRegion k) : Option (IndexRegion k) :=
  if ¬ R.IsValid ∨ ∀ i, R'.pMin i ≤ R.pMin i ∧ R.pMax i ≤ R'.pMax i then none
  else if ¬ (R.inter R').IsValid then some R
  else match (List.finRange k).find? (R.coordNotCovered R') with
    | none => none
    | some d =>
      if R'.pMin d ≤ R.pMin d then some ⟨Function.update R.pMin d (R'.pMax d), R.pMax⟩
      else some ⟨R.pMin, Function.update R.pMax d (R'.pMin d)⟩
private lemma not_isValid_or_bounds_iff_subset (R R' : IndexRegion k) :
    (¬ R.IsValid ∨ ∀ i, R'.pMin i ≤ R.pMin i ∧ R.pMax i ≤ R'.pMax i) ↔ R.cells ⊆ R'.cells := by
  by_cases hR : R.IsValid
  · exact ⟨fun h ↦ (R.cells_subset_iff_bounds hR).mpr (h.resolve_left (not_not.mpr hR)),
      fun h ↦ Or.inr ((R.cells_subset_iff_bounds hR).mp h)⟩
  · exact ⟨fun _ ↦ R.cells_eq_empty_of_not_isValid hR ▸ Set.empty_subset _, fun _ ↦ Or.inl hR⟩
private lemma ite_of_true {α : Sort*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]
private lemma ite_of_false {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by simp [h]
/-- `R.sdiffResidual R'` returns `none` if and only if `R.cells ⊆ R'.cells`. -/
theorem IndexRegion.sdiffResidual_eq_none_iff (R R' : IndexRegion k) :
    R.sdiffResidual R' = none ↔ R.cells ⊆ R'.cells := by
  rw [← not_isValid_or_bounds_iff_subset]; unfold IndexRegion.sdiffResidual
  by_cases h1 : ¬ R.IsValid ∨ ∀ i, R'.pMin i ≤ R.pMin i ∧ R.pMax i ≤ R'.pMax i
  · rw [ite_of_true h1]; exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · rw [ite_of_false h1]
    by_cases h2 : ¬ (R.inter R').IsValid
    · rw [ite_of_true h2]; exact ⟨fun h ↦ (by cases h), fun h ↦ False.elim (h1 h)⟩
    · rw [ite_of_false h2]
      have hex : ∃ i₀ : Fin k, ¬ (R'.pMin i₀ ≤ R.pMin i₀ ∧ R.pMax i₀ ≤ R'.pMax i₀) := by
        by_contra hall; push Not at hall; exact h1 (Or.inr hall)
      rcases hex with ⟨i₀, hi₀⟩
      cases hf : (List.finRange k).find? (R.coordNotCovered R') with
      | none =>
        exact False.elim (List.find?_eq_none.mp hf i₀ (List.mem_finRange i₀)
          (coordNotCovered_eq_true_iff.mpr hi₀))
      | some d =>
        dsimp only; by_cases hd1 : R'.pMin d ≤ R.pMin d
        · rw [ite_of_true hd1]; exact ⟨fun h ↦ (by cases h), fun h ↦ False.elim (h1 h)⟩
        · rw [ite_of_false hd1]; exact ⟨fun h ↦ (by cases h), fun h ↦ False.elim (h1 h)⟩
/-- When `R` is valid and disjoint from `R'`, `R.sdiffResidual R'` returns `some R`. -/
theorem IndexRegion.sdiffResidual_of_disjoint {R R' : IndexRegion k}
    (hR : R.IsValid) (hdisj : Disjoint R.cells R'.cells) :
    R.sdiffResidual R' = some R := by
  have hnotsub : ¬ (¬ R.IsValid ∨ ∀ i, R'.pMin i ≤ R.pMin i ∧ R.pMax i ≤ R'.pMax i) := fun h ↦
    Set.disjoint_left.mp hdisj (R.pMin_mem_cells hR)
      ((not_isValid_or_bounds_iff_subset R R').mp h (R.pMin_mem_cells hR))
  unfold IndexRegion.sdiffResidual
  rw [ite_of_false hnotsub, ite_of_true ((R.disjoint_cells_iff_not_inter_isValid R').mp hdisj)]
/-- Any residual region `some Q` returned by `R.sdiffResidual R'` is valid. -/
theorem IndexRegion.sdiffResidual_some_valid {R R' Q : IndexRegion k}
    (hQ : R.sdiffResidual R' = some Q) : Q.IsValid := by
  unfold IndexRegion.sdiffResidual at hQ
  by_cases h1 : ¬ R.IsValid ∨ ∀ i, R'.pMin i ≤ R.pMin i ∧ R.pMax i ≤ R'.pMax i
  · rw [ite_of_true h1] at hQ; nomatch hQ
  · rw [ite_of_false h1] at hQ
    have hR : R.IsValid := by by_contra hnR; exact h1 (Or.inl hnR)
    by_cases h2 : ¬ (R.inter R').IsValid
    · rw [ite_of_true h2] at hQ; cases Option.some.inj hQ; exact hR
    · rw [ite_of_false h2] at hQ
      cases hf : (List.finRange k).find? (R.coordNotCovered R') with
      | none => rw [hf] at hQ; nomatch hQ
      | some d =>
        rw [hf] at hQ; dsimp only at hQ
        have hbad := coordNotCovered_eq_true_iff.mp (List.find?_some hf)
        by_cases hd1 : R'.pMin d ≤ R.pMin d
        · rw [ite_of_true hd1] at hQ; cases Option.some.inj hQ; intro i
          rcases eq_or_ne i d with rfl | hi
          · simpa using not_le.mp fun h ↦ hbad ⟨hd1, h⟩
          · simpa [hi] using hR i
        · rw [ite_of_false hd1] at hQ; cases Option.some.inj hQ; intro i
          rcases eq_or_ne i d with rfl | hi
          · simpa using not_le.mp hd1
          · simpa [hi] using hR i
/-- Under Expansion Rule 3, any `some Q = R.sdiffResidual R'` satisfies `Q.cells = R.cells \
R'.cells`. -/
theorem IndexRegion.sdiffResidual_some_cells_eq_sdiff {R R' Q : IndexRegion k}
    (hQ : R.sdiffResidual R' = some Q)
    (hRule3 : R.cells \ R'.cells = ∅ ∨ IsRectangularCellSet (R.cells \ R'.cells)) :
    Q.cells = R.cells \ R'.cells := by
  have hgeom := (cells_sdiff_empty_or_rectangular_iff R R').mp hRule3
  have hnotsub : ¬ (R.cells ⊆ R'.cells) :=
    fun hsub ↦ by rw [(R.sdiffResidual_eq_none_iff R').mpr hsub] at hQ; nomatch hQ
  unfold IndexRegion.sdiffResidual at hQ
  by_cases h1 : ¬ R.IsValid ∨ ∀ i, R'.pMin i ≤ R.pMin i ∧ R.pMax i ≤ R'.pMax i
  · rw [ite_of_true h1] at hQ; nomatch hQ
  · rw [ite_of_false h1] at hQ
    by_cases h2 : ¬ (R.inter R').IsValid
    · rw [ite_of_true h2] at hQ; cases Option.some.inj hQ
      exact ((R.disjoint_cells_iff_not_inter_isValid R').mpr h2).sdiff_eq_left.symm
    · rw [ite_of_false h2] at hQ
      have hnotdisj : ¬ Disjoint R.cells R'.cells :=
        fun hd ↦ h2 ((R.disjoint_cells_iff_not_inter_isValid R').mp hd)
      rcases hgeom with hd | hs | ⟨d₀, hother, htrim⟩
      · exact False.elim (hnotdisj hd)
      · exact False.elim (hnotsub hs)
      cases hf : (List.finRange k).find? (R.coordNotCovered R') with
      | none => rw [hf] at hQ; nomatch hQ
      | some d =>
        rw [hf] at hQ; dsimp only at hQ
        have hbad := coordNotCovered_eq_true_iff.mp (List.find?_some hf)
        have hdd₀ : d = d₀ := by by_contra hne; exact hbad (hother d hne)
        subst hdd₀
        rcases htrim with ⟨hd1, hd2, _⟩ | ⟨hd1, hd2, hd3⟩
        · rw [ite_of_true hd1] at hQ; cases Option.some.inj hQ
          exact trimUpper_cells_eq_sdiff hother hd1 hd2
        · rw [ite_of_false (not_le.mpr hd1)] at hQ; cases Option.some.inj hQ
          exact trimLower_cells_eq_sdiff hother hd2 hd3

/-- Discrete cell action labeling induced by sampling `T` at the grid corners `M.stateAt p`. -/
noncomputable def BoundsTable.treeCellAction (M : BoundsTable k) (T : AxisDecisionTree k A)
    (p : Fin k → ℤ) : Set A := T.eval (M.stateAt p)
theorem BoundsTable.treeCellAction_def (M : BoundsTable k) (T : AxisDecisionTree k A)
    (p : Fin k → ℤ) : M.treeCellAction T p = T.eval (M.stateAt p) := by rfl
@[simp, grind =] theorem BoundsTable.treeCellAction_apply (M : BoundsTable k)
    (T : AxisDecisionTree k A) (p : Fin k → ℤ) : M.treeCellAction T p = T.eval (M.stateAt p) := by
  rfl

/-- Compatibility predicate expressing that `T.eval` is constant on every elementary cell of `M`. -/
def BoundsTable.TreeCellConstant (M : BoundsTable k) (T : AxisDecisionTree k A) : Prop :=
  ∀ p ∈ M.domainRegion.cells, ∀ s ∈ (IndexRegion.unitCell p).toStateSet M,
    T.eval s = T.eval (M.stateAt p)
theorem BoundsTable.treeCellConstant_iff {M : BoundsTable k} {T : AxisDecisionTree k A} :
    M.TreeCellConstant T ↔ ∀ p ∈ M.domainRegion.cells,
      ∀ s ∈ (IndexRegion.unitCell p).toStateSet M, T.eval s = T.eval (M.stateAt p) := Iff.rfl

/-- Expansion Rule 1: `R'` is a valid in-grid region whose cells share a common action set. -/
@[expose, nolint defsWithUnderscore] def SatisfiesRule1 (M : BoundsTable k)
    (cellAction : (Fin k → ℤ) → Set A) (R' : IndexRegion k) : Prop :=
  R'.IsValid ∧ R'.InGrid M ∧ ∃ acts : Set A, ∀ p ∈ R'.cells, cellAction p = acts
theorem satisfiesRule1_def (M : BoundsTable k) (cellAction : (Fin k → ℤ) → Set A)
    (R' : IndexRegion k) :
    SatisfiesRule1 M cellAction R' =
      (R'.IsValid ∧ R'.InGrid M ∧ ∃ acts : Set A, ∀ p ∈ R'.cells, cellAction p = acts) := by rfl
@[simp, grind =] theorem satisfiesRule1_iff {M : BoundsTable k} {cellAction : (Fin k → ℤ) → Set A}
    {R' : IndexRegion k} :
    SatisfiesRule1 M cellAction R' ↔
      R'.IsValid ∧ R'.InGrid M ∧ ∃ acts : Set A, ∀ p ∈ R'.cells, cellAction p = acts := Iff.rfl
/-- Finite-witness formulation of `SatisfiesRule1` comparing cells against `R'.pMin`. -/
theorem satisfiesRule1_iff_eq_at_pMin (M : BoundsTable k) (cellAction : (Fin k → ℤ) → Set A)
    (R' : IndexRegion k) :
    SatisfiesRule1 M cellAction R' ↔
      R'.IsValid ∧ R'.InGrid M ∧ ∀ p ∈ R'.cellsFinset, cellAction p = cellAction R'.pMin := by
  simp only [satisfiesRule1_iff, IndexRegion.mem_cellsFinset_iff]
  exact and_congr_right fun hvalid ↦ and_congr_right fun _ ↦
    ⟨fun ⟨_, hacts⟩ p hp ↦ (hacts p hp).trans (hacts R'.pMin (R'.pMin_mem_cells hvalid)).symm,
      fun h ↦ ⟨cellAction R'.pMin, h⟩⟩
/-- When `T.eval` is constant on each elementary cell of `M`, discrete `SatisfiesRule1` for
`M.treeCellAction T` is equivalent to `T.eval` being constant across `R'.toStateSet M`. -/
theorem satisfiesRule1_treeCellAction_iff {M : BoundsTable k} {T : AxisDecisionTree k A}
    (hconst : M.TreeCellConstant T) (R' : IndexRegion k) :
    SatisfiesRule1 M (M.treeCellAction T) R' ↔
      R'.IsValid ∧ R'.InGrid M ∧ ∃ acts : Set A, ∀ s ∈ R'.toStateSet M, T.eval s = acts := by
  simp only [satisfiesRule1_iff, BoundsTable.treeCellAction_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun hingrid ↦ ⟨?_, ?_⟩
  · rintro ⟨acts, hacts⟩; refine ⟨acts, fun s hs ↦ ?_⟩
    have hsub_dom : R'.cells ⊆ M.domainRegion.cells := fun p hp i ↦
      ⟨le_trans (hingrid i).1 (hp i).1, lt_of_lt_of_le (hp i).2 (hingrid i).2⟩
    have hs_dom := (R'.cells_subset_iff_toStateSet_subset M M.domainRegion).mp hsub_dom hs
    have hc_mem := (M.mem_toStateSet_iff_cellOfState_mem_cells R' hs_dom).mp hs
    have hs_unit : s ∈ (IndexRegion.unitCell (M.cellOfState s)).toStateSet M := by
      rw [M.mem_toStateSet_iff_cellOfState_mem_cells _ hs_dom, IndexRegion.mem_unitCell_cells_iff]
    exact (hconst _ (M.cellOfState_mem_domainRegion hs_dom) s hs_unit).trans (hacts _ hc_mem)
  · exact fun ⟨acts, hacts⟩ ↦
      ⟨acts, fun p hp ↦ hacts (M.stateAt p) ((R'.stateAt_mem_toStateSet_iff M p).mpr hp)⟩

/-- Expansion Rule 2: `R'` is disjoint from all previously fixed regions in `P_fixed`. -/
@[expose, nolint defsWithUnderscore]
def SatisfiesRule2 (P_fixed : Finset (IndexRegion k)) (R' : IndexRegion k) : Prop :=
  ∀ R ∈ P_fixed, Disjoint R'.cells R.cells
theorem satisfiesRule2_def (P_fixed : Finset (IndexRegion k)) (R' : IndexRegion k) :
    SatisfiesRule2 P_fixed R' = ∀ R ∈ P_fixed, Disjoint R'.cells R.cells := by rfl
@[simp, grind =] theorem satisfiesRule2_iff {P_fixed : Finset (IndexRegion k)}
    {R' : IndexRegion k} : SatisfiesRule2 P_fixed R' ↔ ∀ R ∈ P_fixed, Disjoint R'.cells R.cells :=
  Iff.rfl

/-- Expansion Rule 3: for every `R ∈ P_orig`, `R.cells \ R'.cells` is empty or rectangular. -/
@[expose, nolint defsWithUnderscore]
def SatisfiesRule3 (P_orig : Finset (IndexRegion k)) (R' : IndexRegion k) : Prop :=
  ∀ R ∈ P_orig, R.cells \ R'.cells = ∅ ∨ IsRectangularCellSet (R.cells \ R'.cells)
theorem satisfiesRule3_def (P_orig : Finset (IndexRegion k)) (R' : IndexRegion k) :
    SatisfiesRule3 P_orig R' =
      ∀ R ∈ P_orig, R.cells \ R'.cells = ∅ ∨ IsRectangularCellSet (R.cells \ R'.cells) := by rfl
@[simp, grind =] theorem satisfiesRule3_iff {P_orig : Finset (IndexRegion k)}
    {R' : IndexRegion k} :
    SatisfiesRule3 P_orig R' ↔
      ∀ R ∈ P_orig, R.cells \ R'.cells = ∅ ∨ IsRectangularCellSet (R.cells \ R'.cells) := Iff.rfl

/-- Full expansion legality combining Rules 1, 2, and 3. -/
@[expose, nolint defsWithUnderscore] def IsLegalExpansion (M : BoundsTable k)
    (cellAction : (Fin k → ℤ) → Set A) (P_orig P_fixed : Finset (IndexRegion k))
    (R' : IndexRegion k) : Prop :=
  SatisfiesRule1 M cellAction R' ∧ SatisfiesRule2 P_fixed R' ∧ SatisfiesRule3 P_orig R'
theorem isLegalExpansion_def (M : BoundsTable k) (cellAction : (Fin k → ℤ) → Set A)
    (P_orig P_fixed : Finset (IndexRegion k)) (R' : IndexRegion k) :
    IsLegalExpansion M cellAction P_orig P_fixed R' =
      (SatisfiesRule1 M cellAction R' ∧ SatisfiesRule2 P_fixed R' ∧ SatisfiesRule3 P_orig R')
  := by rfl
@[grind =] theorem isLegalExpansion_iff {M : BoundsTable k} {cellAction : (Fin k → ℤ) → Set A}
    {P_orig P_fixed : Finset (IndexRegion k)} {R' : IndexRegion k} :
    IsLegalExpansion M cellAction P_orig P_fixed R' ↔
      SatisfiesRule1 M cellAction R' ∧ SatisfiesRule2 P_fixed R' ∧ SatisfiesRule3 P_orig R' :=
  Iff.rfl
/-- Decidability of `SatisfiesRule1` when action-set equality is decidable. -/
instance instDecidableSatisfiesRule1 (M : BoundsTable k)
    (cellAction : (Fin k → ℤ) → Set A)
    [DecidableEq (Set A)] (R' : IndexRegion k) : Decidable (SatisfiesRule1 M cellAction R') :=
  decidable_of_iff
    (R'.IsValid ∧ R'.InGrid M ∧ ∀ p ∈ R'.cellsFinset, cellAction p = cellAction R'.pMin)
    (satisfiesRule1_iff_eq_at_pMin M cellAction R').symm
/-- Computable decidability of `SatisfiesRule1` for finite action sets `Finset A`. -/
@[expose, nolint defsWithUnderscore] def decideSatisfiesRule1Finset [DecidableEq A]
    (M : BoundsTable k) (actFinset : (Fin k → ℤ) → Finset A) (R' : IndexRegion k) :
    Decidable (SatisfiesRule1 M (fun p ↦ (actFinset p : Set A)) R') :=
  decidable_of_iff
    (R'.IsValid ∧ R'.InGrid M ∧ ∀ p ∈ R'.cellsFinset, actFinset p = actFinset R'.pMin)
    (by rw [satisfiesRule1_iff_eq_at_pMin]; exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
        forall₂_congr fun _ _ ↦ Finset.coe_inj.symm)
/-- Computable decidability of `SatisfiesRule2`. -/
instance instDecidableSatisfiesRule2
    (P_fixed : Finset (IndexRegion k)) (R' : IndexRegion k) :
    Decidable (SatisfiesRule2 P_fixed R') :=
  decidable_of_iff (∀ R ∈ P_fixed, ¬ (R'.inter R).IsValid)
    (by rw [satisfiesRule2_iff]
        exact forall₂_congr fun R _ ↦ (R'.disjoint_cells_iff_not_inter_isValid R).symm)
/-- Computable decidability of `SatisfiesRule3` via `cells_sdiff_empty_or_rectangular_iff`. -/
instance instDecidableSatisfiesRule3
    (P_orig : Finset (IndexRegion k)) (R' : IndexRegion k) :
    Decidable (SatisfiesRule3 P_orig R') :=
  decidable_of_iff
    (∀ R ∈ P_orig, ¬ (R.inter R').IsValid ∨
      (¬ R.IsValid ∨ ∀ i, R'.pMin i ≤ R.pMin i ∧ R.pMax i ≤ R'.pMax i) ∨
      ∃ d : Fin k, (∀ j, j ≠ d → R'.pMin j ≤ R.pMin j ∧ R.pMax j ≤ R'.pMax j) ∧
        ((R'.pMin d ≤ R.pMin d ∧ R.pMin d < R'.pMax d ∧ R'.pMax d < R.pMax d) ∨
         (R.pMin d < R'.pMin d ∧ R'.pMin d < R.pMax d ∧ R.pMax d ≤ R'.pMax d)))
    (by
      rw [satisfiesRule3_iff]
      exact forall₂_congr fun R _ ↦ by
        rw [cells_sdiff_empty_or_rectangular_iff, R.disjoint_cells_iff_not_inter_isValid,
          not_isValid_or_bounds_iff_subset])
/-- Decidability of `IsLegalExpansion` when action-set equality is decidable. -/
instance instDecidableIsLegalExpansion (M : BoundsTable k)
    (cellAction : (Fin k → ℤ) → Set A)
    [DecidableEq (Set A)] (P_orig P_fixed : Finset (IndexRegion k)) (R' : IndexRegion k) :
    Decidable (IsLegalExpansion M cellAction P_orig P_fixed R') :=
  inferInstanceAs (Decidable (SatisfiesRule1 M cellAction R' ∧ SatisfiesRule2 P_fixed R' ∧
    SatisfiesRule3 P_orig R'))
end ExpansionRules

/-- Original 7-region partitioning of `[0, 4)²` over `exampleMatrixBounds`. -/
@[expose, nolint defsWithUnderscore]
def expansionExampleOrigRegions : Finset (IndexRegion 2) :=
  {⟨![0, 0], ![1, 1]⟩, ⟨![1, 0], ![2, 1]⟩, ⟨![0, 1], ![1, 2]⟩, ⟨![1, 1], ![2, 2]⟩,
   ⟨![0, 2], ![1, 3]⟩, ⟨![1, 2], ![2, 3]⟩, ⟨![2, 0], ![3, 3]⟩}
/-- Fixed two-region subset `{[0, 2) × [0, 2), [0, 2) × [3, 4)}` over `exampleMatrixBounds`. -/
@[expose, nolint defsWithUnderscore]
def expansionExampleFixedRegions : Finset (IndexRegion 2) :=
  {⟨![0, 0], ![1, 1]⟩, ⟨![0, 2], ![1, 3]⟩}
/-- Finite-set cell action map on `exampleMatrixBounds` (`{true}` on `(0, 0)`, `{false}` else). -/
@[expose, nolint defsWithUnderscore]
def expansionExampleActFinset (p : Fin 2 → ℤ) : Finset Bool :=
  if p 0 = 0 ∧ p 1 = 0 then {true} else {false}
/-- Set-valued cell action assignment on `exampleMatrixBounds` for the expansion benchmarks. -/
@[expose, nolint defsWithUnderscore]
def expansionExampleCellAction (p : Fin 2 → ℤ) : Set Bool :=
  (expansionExampleActFinset p : Set Bool)
/-- Computable decidability of `SatisfiesRule1` for `expansionExampleCellAction`. -/
instance instDecidableExpansionExampleRule1 (R' : IndexRegion 2) :
    Decidable (SatisfiesRule1 exampleMatrixBounds expansionExampleCellAction R') :=
  decideSatisfiesRule1Finset exampleMatrixBounds expansionExampleActFinset R'
/-- Computable decidability of `IsLegalExpansion` for `expansionExampleCellAction`. -/
instance instDecidableExpansionExampleLegal
    (P₀ P₁ : Finset (IndexRegion 2)) (R' : IndexRegion 2) :
    Decidable (IsLegalExpansion exampleMatrixBounds expansionExampleCellAction P₀ P₁ R') :=
  inferInstanceAs (Decidable (SatisfiesRule1 _ _ R' ∧ SatisfiesRule2 _ R' ∧ SatisfiesRule3 _ R'))
/-- Legal candidate expansion `⟨![0, 1], ![2, 2]⟩` (`[0, 3) × [2, 3)`) on `exampleMatrixBounds`. -/
theorem expansionExample_legal : IsLegalExpansion exampleMatrixBounds expansionExampleCellAction
    expansionExampleOrigRegions expansionExampleFixedRegions ⟨![0, 1], ![2, 2]⟩ := by decide
/-- Rule 1 violation `⟨![0, 0], ![2, 2]⟩` (`[0, 3) × [0, 3)`) with fixed `⟨![0, 2], ![1, 3]⟩`. -/
theorem expansionExample_rule1_violation : ¬ SatisfiesRule1 exampleMatrixBounds
    expansionExampleCellAction ⟨![0, 0], ![2, 2]⟩ ∧ SatisfiesRule2 {⟨![0, 2], ![1, 3]⟩}
    ⟨![0, 0], ![2, 2]⟩ ∧ SatisfiesRule3 expansionExampleOrigRegions ⟨![0, 0], ![2, 2]⟩ ∧
    ¬ IsLegalExpansion exampleMatrixBounds expansionExampleCellAction
      expansionExampleOrigRegions {⟨![0, 2], ![1, 3]⟩} ⟨![0, 0], ![2, 2]⟩ := by decide
/-- Rule 2 violation `⟨![0, 1], ![2, 3]⟩` (`[0, 3) × [2, 4)`): overlaps `⟨![0, 2], ![1, 3]⟩`. -/
theorem expansionExample_rule2_violation : SatisfiesRule1 exampleMatrixBounds
    expansionExampleCellAction ⟨![0, 1], ![2, 3]⟩ ∧ ¬ SatisfiesRule2 expansionExampleFixedRegions
    ⟨![0, 1], ![2, 3]⟩ ∧ SatisfiesRule3 expansionExampleOrigRegions ⟨![0, 1], ![2, 3]⟩ ∧
    ¬ IsLegalExpansion exampleMatrixBounds expansionExampleCellAction
      expansionExampleOrigRegions expansionExampleFixedRegions ⟨![0, 1], ![2, 3]⟩ := by decide
/-- Discrete and continuous residual decomposition of `[3, 4) × [0, 4) \ [0, 4) × [2, 3)`. -/
theorem expansionExample_rule3_sdiff_decomposition :
    (⟨![2, 0], ![3, 3]⟩ : IndexRegion 2).cells \ (⟨![0, 1], ![3, 2]⟩ : IndexRegion 2).cells =
      (⟨![2, 0], ![3, 1]⟩ : IndexRegion 2).cells ∪ (⟨![2, 2], ![3, 3]⟩ : IndexRegion 2).cells ∧
    StateBox.toSet ⟨![3, 0], ![4, 4]⟩ \ StateBox.toSet ⟨![0, 2], ![4, 3]⟩ =
      StateBox.toSet ⟨![3, 0], ![4, 2]⟩ ∪ StateBox.toSet ⟨![3, 3], ![4, 4]⟩ ∧
    (⟨![2, 0], ![3, 3]⟩ : IndexRegion 2).toStateSet exampleMatrixBounds \
        (⟨![0, 1], ![3, 2]⟩ : IndexRegion 2).toStateSet exampleMatrixBounds =
      (⟨![2, 0], ![3, 1]⟩ : IndexRegion 2).toStateSet exampleMatrixBounds ∪
        (⟨![2, 2], ![3, 3]⟩ : IndexRegion 2).toStateSet exampleMatrixBounds := by
  have hb (i : Fin 2) : exampleMatrixBounds.bound i 0 = 0 ∧ exampleMatrixBounds.bound i 1 = 2 ∧
      exampleMatrixBounds.bound i 2 = 3 ∧ exampleMatrixBounds.bound i 3 = 4 :=
    have f := BoundsTable.ofFinBounds_bound_coe (fun _ : Fin 2 ↦ 3) (fun _ ↦ ![(0 : ℝ), 2, 3, 4])
      (by intro _; exact exampleRowStrictMono) i; ⟨f 0, f 1, f 2, f 3⟩
  refine ⟨by ext p; simp [IndexRegion.mem_cells_iff, Fin.forall_fin_two]; omega,
    (and_iff_left_of_imp fun h ↦ Set.ext fun s ↦ by simpa [IndexRegion.mem_toStateSet_iff,
      StateBox.mem_toSet_iff, Fin.forall_fin_two, hb] using Set.ext_iff.mp h s).mpr ?_⟩
  ext s; simp only [StateBox.mem_toSet_iff, Set.mem_sdiff, Set.mem_union, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]; refine ⟨fun ⟨⟨hx, hy⟩, hn⟩ ↦ ?_, ?_⟩
  · exact if h : s 1 < 2 then .inl ⟨hx, hy.1, h⟩ else .inr ⟨hx,
      not_lt.mp fun h3 ↦ hn ⟨⟨by linarith, hx.2⟩, not_lt.mp h, h3⟩, hy.2⟩
  · rintro (⟨x, y⟩ | ⟨x, y⟩) <;> exact ⟨⟨x, by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ by linarith⟩
/-- Rule 3 violation `⟨![0, 1], ![3, 2]⟩` (`[0, 4) × [2, 3)`): splits `⟨![2, 0], ![3, 3]⟩`. -/
theorem expansionExample_rule3_violation : SatisfiesRule1 exampleMatrixBounds
    expansionExampleCellAction ⟨![0, 1], ![3, 2]⟩ ∧ SatisfiesRule2 expansionExampleFixedRegions
    ⟨![0, 1], ![3, 2]⟩ ∧ ¬ SatisfiesRule3 expansionExampleOrigRegions ⟨![0, 1], ![3, 2]⟩ ∧
    ¬ IsLegalExpansion exampleMatrixBounds expansionExampleCellAction
      expansionExampleOrigRegions expansionExampleFixedRegions ⟨![0, 1], ![3, 2]⟩ := by decide

/-! ### 4. Reconstructing a decision tree from disjoint covering regions -/

section TreeReconstruction
variable {k : ℕ} {A : Type*}

/-- Left sub-region of `B` obtained by splitting dimension `d` at `splitIdx`. -/
def IndexRegion.splitLeft (B : IndexRegion k) (d : Fin k) (splitIdx : ℤ) : IndexRegion k :=
  ⟨B.pMin, Function.update B.pMax d splitIdx⟩
/-- Right sub-region of `B` obtained by splitting dimension `d` at `splitIdx`. -/
def IndexRegion.splitRight (B : IndexRegion k) (d : Fin k) (splitIdx : ℤ) : IndexRegion k :=
  ⟨Function.update B.pMin d splitIdx, B.pMax⟩
private lemma splitLeft_isValid {B : IndexRegion k} {d : Fin k} {splitIdx : ℤ}
    (hB : B.IsValid) (hlo : B.pMin d < splitIdx) : (B.splitLeft d splitIdx).IsValid := fun i ↦ by
  rcases eq_or_ne i d with rfl | hi
  · simpa [IndexRegion.splitLeft] using hlo
  · simpa [IndexRegion.splitLeft, hi] using hB i
private lemma splitRight_isValid {B : IndexRegion k} {d : Fin k} {splitIdx : ℤ}
    (hB : B.IsValid) (hhi : splitIdx < B.pMax d) : (B.splitRight d splitIdx).IsValid := fun i ↦ by
  rcases eq_or_ne i d with rfl | hi
  · simpa [IndexRegion.splitRight] using hhi
  · simpa [IndexRegion.splitRight, hi] using hB i
private lemma discreteVolume_lt_of_coord_lt {B B' : IndexRegion k} (d : Fin k) (hB : B.IsValid)
    (heq : ∀ i, i ≠ d → (B'.pMax i - B'.pMin i).toNat = (B.pMax i - B.pMin i).toNat)
    (hlt : (B'.pMax d - B'.pMin d).toNat < (B.pMax d - B.pMin d).toNat) :
    B'.discreteVolume < B.discreteVolume := by
  unfold IndexRegion.discreteVolume
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d),
    Finset.prod_congr rfl fun i hi ↦ heq i (Finset.ne_of_mem_erase hi)]
  exact Nat.mul_lt_mul_of_pos_right hlt (Finset.prod_pos fun i _ ↦ by have hi := hB i; omega)
private lemma splitLeft_discreteVolume_lt {B : IndexRegion k} {d : Fin k} {splitIdx : ℤ}
    (hB : B.IsValid) (hlo : B.pMin d < splitIdx) (hhi : splitIdx < B.pMax d) :
    (B.splitLeft d splitIdx).discreteVolume < B.discreteVolume :=
  discreteVolume_lt_of_coord_lt d hB
    (fun i hi ↦ by simp only [IndexRegion.splitLeft, Function.update_of_ne hi])
    (by simp only [IndexRegion.splitLeft]; rw [Function.update_self]; omega)
private lemma splitRight_discreteVolume_lt {B : IndexRegion k} {d : Fin k} {splitIdx : ℤ}
    (hB : B.IsValid) (hlo : B.pMin d < splitIdx) (hhi : splitIdx < B.pMax d) :
    (B.splitRight d splitIdx).discreteVolume < B.discreteVolume :=
  discreteVolume_lt_of_coord_lt d hB
    (fun i hi ↦ by simp only [IndexRegion.splitRight, Function.update_of_ne hi])
    (by simp only [IndexRegion.splitRight]; rw [Function.update_self]; omega)

/-- Candidate interior split pairs `(d, splitIdx)` with `B.pMin d < splitIdx < B.pMax d`. -/
def interiorSplitCandidates (B : IndexRegion k) : List (Fin k × ℤ) :=
  (List.finRange k).flatMap fun d ↦
    ((Finset.Ioo (B.pMin d) (B.pMax d)).sort (· ≤ ·)).map fun s ↦ (d, s)
@[simp, grind =] theorem mem_interiorSplitCandidates_iff {B : IndexRegion k} {cand : Fin k × ℤ} :
    cand ∈ interiorSplitCandidates B ↔ B.pMin cand.1 < cand.2 ∧ cand.2 < B.pMax cand.1 := by
  rcases cand with ⟨d, s⟩; simp [interiorSplitCandidates, List.mem_finRange]

/-- Lexicographic split cost `(numSplitRegions, |leftCount - rightCount|)`. -/
def splitCandidateCost (B : IndexRegion k) (active : List (IndexRegion k × Set A))
    (cand : Fin k × ℤ) : ℕ × ℕ :=
  let B_left := B.splitLeft cand.1 cand.2; let B_right := B.splitRight cand.1 cand.2
  (active.countP fun r ↦ decide ((r.1.inter B_left).IsValid ∧ (r.1.inter B_right).IsValid),
    ((active.countP fun r ↦ decide (r.1.inter B_left).IsValid : ℤ) -
      (active.countP fun r ↦ decide (r.1.inter B_right).IsValid : ℤ)).natAbs)

/-- Select a list element minimizing a two-component lexicographic `ℕ × ℕ` cost. -/
def chooseMinSplit {α : Type*} (cost : α → ℕ × ℕ) (best : α) : List α → α
  | [] => best
  | x :: xs =>
    let cb := cost best; let cx := cost x
    if cb.1 < cx.1 || (cb.1 == cx.1 && cb.2 ≤ cx.2) then chooseMinSplit cost best xs
    else chooseMinSplit cost x xs
private lemma chooseMinSplit_mem {α : Type*} (cost : α → ℕ × ℕ) (best : α) (xs : List α) :
    chooseMinSplit cost best xs ∈ best :: xs := by
  induction xs generalizing best with
  | nil => simp [chooseMinSplit]
  | cons x xs ih =>
    simp only [chooseMinSplit]; split_ifs
    · rcases List.mem_cons.mp (ih best) with h | hmem
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)
    · exact List.mem_cons_of_mem _ (ih x)

/-- Reconstruct an `AxisDecisionTree k A` from labeled index regions `regions` over `B`,
minimizing `(numSplitRegions, |leftCount - rightCount|)` at each interior split. -/
noncomputable def regionsToDecisionTree (M : BoundsTable k) (B : IndexRegion k)
    (regions : List (IndexRegion k × Set A)) : AxisDecisionTree k A :=
  if hB : B.IsValid then
    let active := regions.filter fun r ↦ decide (r.1.inter B).IsValid
    match active with
    | [] => .leaf ∅
    | [(_, acts₀)] => .leaf acts₀
    | (_, acts₀) :: _ :: _ =>
      match hcand : interiorSplitCandidates B with
      | [] => .leaf acts₀
      | c₀ :: cs =>
        let best := chooseMinSplit (splitCandidateCost B active) c₀ cs
        have hvolL : (B.splitLeft best.1 best.2).discreteVolume < B.discreteVolume := by
          obtain ⟨hlo, hhi⟩ :=
            mem_interiorSplitCandidates_iff.mp (hcand ▸ chooseMinSplit_mem _ c₀ cs : best ∈ _)
          exact splitLeft_discreteVolume_lt hB hlo hhi
        have hvolR : (B.splitRight best.1 best.2).discreteVolume < B.discreteVolume := by
          obtain ⟨hlo, hhi⟩ :=
            mem_interiorSplitCandidates_iff.mp (hcand ▸ chooseMinSplit_mem _ c₀ cs : best ∈ _)
          exact splitRight_discreteVolume_lt hB hlo hhi
        .node best.1 (M.bound best.1 best.2)
          (regionsToDecisionTree M (B.splitLeft best.1 best.2) regions)
          (regionsToDecisionTree M (B.splitRight best.1 best.2) regions)
  else .leaf ∅
termination_by B.discreteVolume

private lemma nonempty_candidates_of_cons_cons {B : IndexRegion k}
    {regions : List (IndexRegion k × Set A)} {r₀ r₁ : IndexRegion k × Set A}
    {tail : List (IndexRegion k × Set A)}
    (hdisj : regions.Pairwise (fun x y ↦ Disjoint x.1.cells y.1.cells))
    (hact : regions.filter (fun r ↦ decide (r.1.inter B).IsValid) = r₀ :: r₁ :: tail) :
    interiorSplitCandidates B ≠ [] := by
  have hpair_act : (r₀ :: r₁ :: tail).Pairwise (fun x y ↦ Disjoint x.1.cells y.1.cells) :=
    hact ▸ hdisj.filter _
  have hr₀_act : r₀ ∈ regions.filter (fun r ↦ decide (r.1.inter B).IsValid) := by
    rw [hact]; exact List.mem_cons_self
  have hr₁_act : r₁ ∈ regions.filter (fun r ↦ decide (r.1.inter B).IsValid) := by
    rw [hact]; exact List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨p₁, hp₁⟩ := (r₀.1.inter B).cells_nonempty_iff_isValid.mpr
    (of_decide_eq_true (List.mem_filter.mp hr₀_act).2)
  obtain ⟨p₂, hp₂⟩ := (r₁.1.inter B).cells_nonempty_iff_isValid.mpr
    (of_decide_eq_true (List.mem_filter.mp hr₁_act).2)
  rw [IndexRegion.inter_cells] at hp₁ hp₂
  have hdisj₀₁ := (List.pairwise_cons.mp hpair_act).1 r₁ List.mem_cons_self
  have hne : p₁ ≠ p₂ := fun heq ↦ Set.disjoint_left.mp hdisj₀₁ hp₁.1 (heq ▸ hp₂.1)
  have hex_d : ∃ d : Fin k, p₁ d ≠ p₂ d := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex_d with ⟨d, hd⟩; intro hemp
  have hmem : (d, max (p₁ d) (p₂ d)) ∈ interiorSplitCandidates B := by
    rw [mem_interiorSplitCandidates_iff]; dsimp only
    have h1 := hp₁.2 d; have h2 := hp₂.2 d
    rcases le_total (p₁ d) (p₂ d) with hle | hle
    · rw [max_eq_right hle]; omega
    · rw [max_eq_left hle]; omega
  rw [hemp] at hmem; simp at hmem
private lemma splitLeft_cells_subset {B : IndexRegion k} {d : Fin k} {splitIdx : ℤ}
    (hhi : splitIdx < B.pMax d) : (B.splitLeft d splitIdx).cells ⊆ B.cells := fun p hp i ↦ by
  rcases eq_or_ne i d with rfl | hi
  · exact ⟨(hp i).1, lt_trans (by simpa [IndexRegion.splitLeft] using (hp i).2) hhi⟩
  · simpa [IndexRegion.splitLeft, hi] using hp i
private lemma splitRight_cells_subset {B : IndexRegion k} {d : Fin k} {splitIdx : ℤ}
    (hlo : B.pMin d < splitIdx) : (B.splitRight d splitIdx).cells ⊆ B.cells := fun p hp i ↦ by
  rcases eq_or_ne i d with rfl | hi
  · exact ⟨le_trans (le_of_lt hlo) (by simpa [IndexRegion.splitRight] using (hp i).1), (hp i).2⟩
  · simpa [IndexRegion.splitRight, hi] using hp i

/-- Functionality preservation of `regionsToDecisionTree` on pairwise disjoint covering regions. -/
theorem regionsToDecisionTree_eval_eq (M : BoundsTable k) (B : IndexRegion k)
    (regions : List (IndexRegion k × Set A)) (hB : B.IsValid)
    (hdisj : regions.Pairwise (fun x y ↦ Disjoint x.1.cells y.1.cells))
    (hcov : B.cells ⊆ ⋃ x ∈ regions, x.1.cells)
    {R : IndexRegion k} {acts : Set A} (hmem : (R, acts) ∈ regions)
    {s : EuclideanSpace ℝ (Fin k)} (hsB : s ∈ B.toStateSet M) (hsR : s ∈ R.toStateSet M) :
    (regionsToDecisionTree M B regions).eval s = acts := by
  induction hvol : B.discreteVolume using Nat.strong_induction_on generalizing B with
  | _ _ ih =>
    subst hvol; unfold regionsToDecisionTree; simp only [hB, ↓reduceDIte]
    have hRB_valid : (R.inter B).IsValid := ((R.inter B).toStateSet_nonempty_iff_isValid M).mp
      ⟨s, (R.inter_toStateSet M B).symm ▸ ⟨hsR, hsB⟩⟩
    have hR_active : (R, acts) ∈ regions.filter (fun r ↦ decide (r.1.inter B).IsValid) :=
      List.mem_filter.mpr ⟨hmem, decide_eq_true hRB_valid⟩
    cases hact : regions.filter (fun r ↦ decide (r.1.inter B).IsValid) with
    | nil => rw [hact] at hR_active; simp at hR_active
    | cons r₀ rest =>
      cases rest with
      | nil => rw [hact, List.mem_singleton] at hR_active; subst hR_active; simp
      | cons r₁ tail =>
        cases hcand : interiorSplitCandidates B with
        | nil => exact False.elim (nonempty_candidates_of_cons_cons hdisj hact hcand)
        | cons c₀ cs =>
          simp only; set best := chooseMinSplit (splitCandidateCost B (r₀ :: r₁ :: tail)) c₀ cs
          obtain ⟨hlo, hhi⟩ :=
            mem_interiorSplitCandidates_iff.mp (hcand ▸ chooseMinSplit_mem _ c₀ cs : best ∈ _)
          by_cases hslt : s best.1 < M.bound best.1 best.2
          · rw [AxisDecisionTree.eval_node_of_lt _ _ _ _ hslt]
            have hsL : s ∈ (B.splitLeft best.1 best.2).toStateSet M := fun i ↦ by
              rcases eq_or_ne i best.1 with rfl | hi
              · exact ⟨(hsB best.1).1, by simpa [IndexRegion.splitLeft] using hslt⟩
              · simpa [IndexRegion.splitLeft, hi] using hsB i
            exact ih _ (splitLeft_discreteVolume_lt hB hlo hhi) _
              (splitLeft_isValid hB hlo) ((splitLeft_cells_subset hhi).trans hcov) hsL rfl
          · rw [AxisDecisionTree.eval_node_of_le _ _ _ _ (not_lt.mp hslt)]
            have hsR_box : s ∈ (B.splitRight best.1 best.2).toStateSet M := fun i ↦ by
              rcases eq_or_ne i best.1 with rfl | hi
              · exact ⟨by simpa [IndexRegion.splitRight] using not_lt.mp hslt, (hsB best.1).2⟩
              · simpa [IndexRegion.splitRight, hi] using hsB i
            exact ih _ (splitRight_discreteVolume_lt hB hlo hhi) _
              (splitRight_isValid hB hhi) ((splitRight_cells_subset hlo).trans hcov) hsR_box rfl
/-- Regional equivalence of `regionsToDecisionTree M B regions` with any original tree `T₀`
agreeing with each `(R, acts) ∈ regions`. -/
theorem regionsToDecisionTree_equivalentOn (M : BoundsTable k) (B : IndexRegion k)
    (regions : List (IndexRegion k × Set A)) (T₀ : AxisDecisionTree k A)
    (hB : B.IsValid) (hBin : B.InGrid M)
    (hdisj : regions.Pairwise (fun x y ↦ Disjoint x.1.cells y.1.cells))
    (hcov : B.cells ⊆ ⋃ x ∈ regions, x.1.cells)
    (hT₀ : ∀ x ∈ regions, ∀ s ∈ x.1.toStateSet M, T₀.eval s = x.2) :
    (regionsToDecisionTree M B regions).EquivalentOn T₀ (B.toStateSet M) := by
  intro s hsB
  have hsub_dom : B.cells ⊆ M.domainRegion.cells := fun p hp i ↦
    ⟨le_trans (hBin i).1 (hp i).1, lt_of_lt_of_le (hp i).2 (hBin i).2⟩
  have hs_dom := (B.cells_subset_iff_toStateSet_subset M M.domainRegion).mp hsub_dom hsB
  obtain ⟨⟨R, acts⟩, hx_mem, hc_x⟩ :=
    Set.mem_iUnion₂.mp (hcov ((M.mem_toStateSet_iff_cellOfState_mem_cells B hs_dom).mp hsB))
  have hsx := (M.mem_toStateSet_iff_cellOfState_mem_cells R hs_dom).mpr hc_x
  rw [regionsToDecisionTree_eval_eq M B regions hB hdisj hcov hx_mem hsB hsx,
    hT₀ (R, acts) hx_mem s hsx]
/-- Partition refinement: every leaf box `(L, acts)` of `regionsToDecisionTree M B regions` over
`B.toStateBox M` is contained in `p.1.toStateSet M` for some `p ∈ regions` with `p.2 = acts`. -/
theorem leafBoxes_regionsToDecisionTree_refines (M : BoundsTable k) (B : IndexRegion k)
    (regions : List (IndexRegion k × Set A)) (hB : B.IsValid)
    (hdisj : regions.Pairwise (fun x y ↦ Disjoint x.1.cells y.1.cells))
    (hcov : B.cells ⊆ ⋃ x ∈ regions, x.1.cells) {L : StateBox k} {acts : Set A}
    (hL : (L, acts) ∈ (regionsToDecisionTree M B regions).leafBoxes (B.toStateBox M)) :
    ∃ p ∈ regions, L.toSet ⊆ p.1.toStateSet M ∧ p.2 = acts := by
  induction hvol : B.discreteVolume using Nat.strong_induction_on generalizing B with
  | _ _ ih =>
    subst hvol; unfold regionsToDecisionTree at hL; simp only [hB, ↓reduceDIte] at hL
    cases hact : regions.filter (fun r ↦ decide (r.1.inter B).IsValid) with
    | nil =>
      obtain ⟨x, hx_mem, hxmin⟩ := Set.mem_iUnion₂.mp (hcov (B.pMin_mem_cells hB))
      have hx_val : (x.1.inter B).IsValid := (x.1.inter B).cells_nonempty_iff_isValid.mp
        ⟨B.pMin, (x.1.inter_cells B).symm ▸ ⟨hxmin, B.pMin_mem_cells hB⟩⟩
      have hx_act : x ∈ regions.filter (fun r ↦ decide (r.1.inter B).IsValid) :=
        List.mem_filter.mpr ⟨hx_mem, decide_eq_true hx_val⟩
      rw [hact] at hx_act; simp at hx_act
    | cons r₀ rest =>
      cases rest with
      | nil =>
        rw [hact] at hL
        simp only [AxisDecisionTree.leafBoxes_leaf, List.mem_singleton, Prod.mk.injEq] at hL
        rcases hL with ⟨rfl, rfl⟩
        have hr₀_act : r₀ ∈ regions.filter (fun r ↦ decide (r.1.inter B).IsValid) := by
          rw [hact]; exact List.mem_cons_self
        have hB_sub : B.cells ⊆ r₀.1.cells := fun p hp ↦ by
          obtain ⟨x, hx_mem, hpx⟩ := Set.mem_iUnion₂.mp (hcov hp)
          have hx_val : (x.1.inter B).IsValid := (x.1.inter B).cells_nonempty_iff_isValid.mp
            ⟨p, (x.1.inter_cells B).symm ▸ ⟨hpx, hp⟩⟩
          have hx_act : x ∈ regions.filter (fun r ↦ decide (r.1.inter B).IsValid) :=
            List.mem_filter.mpr ⟨hx_mem, decide_eq_true hx_val⟩
          rw [hact, List.mem_singleton] at hx_act; subst hx_act; exact hpx
        exact ⟨r₀, (List.mem_filter.mp hr₀_act).1,
          (B.cells_subset_iff_toStateSet_subset M r₀.1).mp hB_sub, rfl⟩
      | cons r₁ tail =>
        rw [hact] at hL
        cases hcand : interiorSplitCandidates B with
        | nil => exact False.elim (nonempty_candidates_of_cons_cons hdisj hact hcand)
        | cons c₀ cs =>
          rw [hcand] at hL; simp only at hL
          set best := chooseMinSplit (splitCandidateCost B (r₀ :: r₁ :: tail)) c₀ cs
          obtain ⟨hlo, hhi⟩ :=
            mem_interiorSplitCandidates_iff.mp (hcand ▸ chooseMinSplit_mem _ c₀ cs : best ∈ _)
          have hlo_b : (B.toStateBox M).lo best.1 < M.bound best.1 best.2 :=
            (M.strictMono_bound best.1) hlo
          have hhi_b : M.bound best.1 best.2 < (B.toStateBox M).hi best.1 :=
            (M.strictMono_bound best.1) hhi
          rw [AxisDecisionTree.leafBoxes_node_of_lt_of_lt _ _ _ _ hlo_b hhi_b,
            List.mem_append] at hL
          have hboxL : (⟨(B.toStateBox M).lo,
              Function.update (B.toStateBox M).hi best.1 (M.bound best.1 best.2)⟩ : StateBox k) =
              (B.splitLeft best.1 best.2).toStateBox M := by
            ext i; · rfl
            rcases eq_or_ne i best.1 with rfl | hi <;>
              [simp [IndexRegion.splitLeft]; simp [IndexRegion.splitLeft, hi]]
          have hboxR : (⟨Function.update (B.toStateBox M).lo best.1 (M.bound best.1 best.2),
              (B.toStateBox M).hi⟩ : StateBox k) =
              (B.splitRight best.1 best.2).toStateBox M := by
            ext i
            · rcases eq_or_ne i best.1 with rfl | hi <;>
                [simp [IndexRegion.splitRight]; simp [IndexRegion.splitRight, hi]]
            · rfl
          rcases hL with hLL | hLR
          · rw [hboxL] at hLL; exact ih _ (splitLeft_discreteVolume_lt hB hlo hhi) _
              (splitLeft_isValid hB hlo) ((splitLeft_cells_subset hhi).trans hcov) hLL rfl
          · rw [hboxR] at hLR; exact ih _ (splitRight_discreteVolume_lt hB hlo hhi) _
              (splitRight_isValid hB hhi) ((splitRight_cells_subset hlo).trans hcov) hLR rfl
end TreeReconstruction

attribute [nolint defsWithUnderscore]
  AxisDecisionTree.eval AxisDecisionTree.EquivalentOn CellsSimilar AxisDecisionTree.innerNodeCount
  AxisDecisionTree.leafCount StateBox.lo StateBox.hi StateBox.toSet StateBox.IsNonempty
  AxisDecisionTree.leafBoxes IndexRegion.pMin IndexRegion.pMax instDecidableEqIndexRegion
  BoundsTable.size BoundsTable.bound BoundsTable.stateAt BoundsTable.domainRegion
  IndexRegion.cells IndexRegion.discreteVolume instDecidablePredIsValid instDecidablePredInGrid
  IndexRegion.toStateBox IndexRegion.toStateSet IndexRegion.unitCell BoundsTable.cellOfState
  IsRectangularCellSet IsRectangularStateSet IndexRegion.coordNotCovered IndexRegion.sdiffResidual
  BoundsTable.treeCellAction BoundsTable.TreeCellConstant instDecidableSatisfiesRule1
  instDecidableSatisfiesRule2 instDecidableSatisfiesRule3 instDecidableIsLegalExpansion
  instDecidableExpansionExampleRule1 instDecidableExpansionExampleLegal IndexRegion.splitLeft
  IndexRegion.splitRight interiorSplitCandidates splitCandidateCost chooseMinSplit
  regionsToDecisionTree

end Papers.arxiv_2508_16345
