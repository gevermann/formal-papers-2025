module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christodoulos Karavasilis, "Interval
   Selection with Binary Predictions", arXiv:2502.10314, https://arxiv.org/abs/2502.10314.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval Selection with Binary Predictions — Core Definitions

Core mathematical definitions and interval-geometry lemmas for Christodoulos Karavasilis,
*Interval Selection with Binary Predictions* (`arXiv:2502.10314`, Section 2, `main.tex:145-195`).

## Main definitions

- `RealInterval`: half-open real interval `[start, finish)` with `start < finish`, its underlying
  set `RealInterval.toSet`, and its positive length `RealInterval.length`.
- `Conflicts`, `Subsumes`, `PartialConflict`, `LeftPartialConflict`, `RightPartialConflict`:
  conflict and containment relations between half-open intervals.
- `unitWeight`, `propWeight`, `totalWeight`, `IsIndependent`, `IsOptimal`: objective weights,
  independent sets, and optimal solutions.
- `OnlineAlg`, `OnlineAlg.run`, `OnlineAlg.IsIrrevocable`, `OnlineAlg.IsGreedy`,
  `OnlineAlg.IsAlphaIncreasing`: deterministic online interval selection algorithms with binary
  predictions.
- `stream`, `IsAccurate`, `intervalError`, `totalError`, `IsConsistent`, `IsRobust`,
  `distinctLengthCount`, `IsRobustBoundedLengths`: binary predictions, prediction error `η`,
  consistency, robustness, and distinct-length count.

## Main results

- `conflicts_iff`, `conflicts_trichotomy`, `exists_isOptimal`, `intervalError_nonneg`,
  `totalError_eq_zero_of_isAccurate`.
- Geometric charging bounds: `card_filter_contains_le_one`,
  `card_filter_crosses_right_le_one`, `card_filter_conflicts_not_subsumed_le_two`,
  `sum_length_le_of_subset`, `sum_length_le_sum_cover`.
-/

public section

namespace Papers.arxiv_2502_10314

/-! ### Half-Open Real Intervals and Conflict Geometry -/

/-- A half-open interval `[start, finish)` on the real line with strictly positive length. -/
@[ext]
public structure RealInterval where
  /-- Left endpoint of `[start, finish)`. -/
  start : ℝ
  /-- Right endpoint of `[start, finish)`. -/
  finish : ℝ
  /-- Strict positivity of interval length (`start < finish`). -/
  start_lt_finish : start < finish

namespace RealInterval

/-- The subset `[I.start, I.finish)` of `ℝ` occupied by `I`. -/
public def toSet (I : RealInterval) : Set ℝ :=
  Set.Ico I.start I.finish

/-- The length `I.finish - I.start` of `I`. -/
public def length (I : RealInterval) : ℝ :=
  I.finish - I.start

/-- The underlying set of `RealInterval.mk s f h` is `Set.Ico s f`. -/
@[simp]
public theorem toSet_mk (s f : ℝ) (h : s < f) :
    (RealInterval.mk s f h).toSet = Set.Ico s f := by
  rfl

/-- The length of `RealInterval.mk s f h` is `f - s`. -/
@[simp]
public theorem length_mk (s f : ℝ) (h : s < f) :
    (RealInterval.mk s f h).length = f - s := by
  rfl

/-- Endpoint formula for `I.length`. -/
public theorem length_eq (I : RealInterval) : I.length = I.finish - I.start := by
  rfl

/-- Every interval has strictly positive length. -/
public theorem length_pos (I : RealInterval) : 0 < I.length :=
  sub_pos.mpr I.start_lt_finish

/-- Every interval has nonnegative length. -/
public theorem length_nonneg (I : RealInterval) : 0 ≤ I.length :=
  le_of_lt I.length_pos

/-- The left endpoint of `I` belongs to `I.toSet`. -/
public theorem start_mem_toSet (I : RealInterval) : I.start ∈ I.toSet :=
  ⟨le_rfl, I.start_lt_finish⟩

/-- Every interval occupies a nonempty subset of `ℝ`. -/
public theorem toSet_nonempty (I : RealInterval) : I.toSet.Nonempty :=
  ⟨I.start, I.start_mem_toSet⟩

/-- Membership characterization for `I.toSet`. -/
public theorem mem_toSet_iff {I : RealInterval} {x : ℝ} :
    x ∈ I.toSet ↔ I.start ≤ x ∧ x < I.finish := by
  rfl

/-- Set inclusion between half-open intervals in terms of endpoints. -/
public theorem toSet_subset_iff {I J : RealInterval} :
    I.toSet ⊆ J.toSet ↔ J.start ≤ I.start ∧ I.finish ≤ J.finish := by
  simp only [toSet, Set.Ico_subset_Ico_iff I.start_lt_finish]

/-- Two intervals have equal sets if and only if they are equal. -/
public theorem toSet_inj {I J : RealInterval} (h : I.toSet = J.toSet) : I = J := by
  have h1 := toSet_subset_iff.mp h.subset
  have h2 := toSet_subset_iff.mp h.symm.subset
  ext <;> linarith

/-- Monotonicity of interval length under containment. -/
public theorem length_le_of_toSet_subset {I J : RealInterval} (h : I.toSet ⊆ J.toSet) :
    I.length ≤ J.length := by
  have ⟨hs, hf⟩ := toSet_subset_iff.mp h
  dsimp [length]
  linarith

/-- Strict monotonicity of interval length under proper containment. -/
public theorem length_lt_of_toSet_ssubset {I J : RealInterval} (h : I.toSet ⊂ J.toSet) :
    I.length < J.length := by
  have ⟨hs, hf⟩ := toSet_subset_iff.mp h.subset
  have hne : I ≠ J := fun heq ↦ h.ne (by rw [heq])
  dsimp [length]
  by_contra hle
  push Not at hle
  apply hne
  ext <;> linarith

end RealInterval

/-- Two intervals conflict when their half-open sets `[s, f)` intersect. -/
public def Conflicts (I J : RealInterval) : Prop :=
  (I.toSet ∩ J.toSet).Nonempty

/-- `I` properly subsumes `J` when `J.toSet ⊂ I.toSet` (proper inclusion conflict). -/
public def Subsumes (I J : RealInterval) : Prop :=
  J.toSet ⊂ I.toSet

/-- Two intervals have a partial conflict when they intersect and neither contains the other. -/
public def PartialConflict (I J : RealInterval) : Prop :=
  Conflicts I J ∧ ¬ (I.toSet ⊆ J.toSet) ∧ ¬ (J.toSet ⊆ I.toSet)

/-- `J` partially conflicts with `I` on the left (`J.start < I.start < J.finish < I.finish`). -/
public def LeftPartialConflict (I J : RealInterval) : Prop :=
  J.start < I.start ∧ I.start < J.finish ∧ J.finish < I.finish

/-- `J` partially conflicts with `I` on the right (`I.start < J.start < I.finish < J.finish`). -/
public def RightPartialConflict (I J : RealInterval) : Prop :=
  I.start < J.start ∧ J.start < I.finish ∧ I.finish < J.finish

/-- Endpoint characterization of interval conflict. -/
public theorem conflicts_iff {I J : RealInterval} :
    Conflicts I J ↔ I.start < J.finish ∧ J.start < I.finish := by
  constructor
  · rintro ⟨x, hxI, hxJ⟩
    exact ⟨lt_of_le_of_lt hxI.1 hxJ.2, lt_of_le_of_lt hxJ.1 hxI.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨max I.start J.start, ?_, ?_⟩
    · exact ⟨le_max_left _ _, max_lt I.start_lt_finish h2⟩
    · exact ⟨le_max_right _ _, max_lt h1 J.start_lt_finish⟩

/-- Every interval conflicts with itself. -/
public theorem conflicts_refl (I : RealInterval) : Conflicts I I :=
  conflicts_iff.mpr ⟨I.start_lt_finish, I.start_lt_finish⟩

/-- Conflict is symmetric. -/
public theorem conflicts_symm {I J : RealInterval} (h : Conflicts I J) : Conflicts J I := by
  rw [conflicts_iff] at h ⊢
  exact ⟨h.2, h.1⟩

/-- Symmetry equivalence for `Conflicts`. -/
public theorem conflicts_comm {I J : RealInterval} : Conflicts I J ↔ Conflicts J I :=
  ⟨conflicts_symm, conflicts_symm⟩

/-- Contained intervals inherit conflicts from larger intervals. -/
public theorem conflicts_of_subset_left {I I' J : RealInterval}
    (hsub : I.toSet ⊆ I'.toSet) (h : Conflicts I J) : Conflicts I' J := by
  rcases h with ⟨x, hxI, hxJ⟩
  exact ⟨x, hsub hxI, hxJ⟩

/-- Contained intervals inherit conflicts on the right. -/
public theorem conflicts_of_subset_right {I J J' : RealInterval}
    (hsub : J.toSet ⊆ J'.toSet) (h : Conflicts I J) : Conflicts I J' :=
  conflicts_symm (conflicts_of_subset_left hsub (conflicts_symm h))

/-- Disjointness of `toSet` is equivalent to non-conflict. -/
public theorem disjoint_toSet_iff_not_conflicts {I J : RealInterval} :
    Disjoint I.toSet J.toSet ↔ ¬ Conflicts I J := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  rfl

/-- Any shared point witnesses a conflict between two intervals. -/
public theorem conflicts_of_mem_toSet {I J : RealInterval} {x : ℝ}
    (hxI : x ∈ I.toSet) (hxJ : x ∈ J.toSet) : Conflicts I J :=
  ⟨x, hxI, hxJ⟩

/-- Proper inclusion implies set inclusion. -/
public theorem Subsumes.toSet_subset {I J : RealInterval} (h : Subsumes I J) :
    J.toSet ⊆ I.toSet :=
  h.subset

/-- Endpoint characterization of `LeftPartialConflict`. -/
public theorem leftPartialConflict_iff {I J : RealInterval} :
    LeftPartialConflict I J ↔ J.start < I.start ∧ I.start < J.finish ∧ J.finish < I.finish := by
  rfl

/-- Endpoint characterization of `RightPartialConflict`. -/
public theorem rightPartialConflict_iff {I J : RealInterval} :
    RightPartialConflict I J ↔ I.start < J.start ∧ J.start < I.finish ∧ I.finish < J.finish := by
  rfl

/-- Proper inclusion implies conflict. -/
public theorem subsumes_imp_conflicts {I J : RealInterval} (h : Subsumes I J) : Conflicts I J := by
  rcases J.toSet_nonempty with ⟨x, hx⟩
  exact ⟨x, h.subset hx, hx⟩

/-- Proper inclusion strictly decreases interval length. -/
public theorem length_lt_of_subsumes {I J : RealInterval} (h : Subsumes I J) :
    J.length < I.length :=
  RealInterval.length_lt_of_toSet_ssubset h

/-- Proper inclusion endpoint characterization. -/
public theorem subsumes_iff {I J : RealInterval} :
    Subsumes I J ↔ I.start ≤ J.start ∧ J.finish ≤ I.finish ∧ I ≠ J := by
  constructor
  · intro h
    have ⟨hs, hf⟩ := RealInterval.toSet_subset_iff.mp h.subset
    refine ⟨hs, hf, fun heq ↦ h.ne (by rw [heq])⟩
  · rintro ⟨hs, hf, hne⟩
    refine ⟨RealInterval.toSet_subset_iff.mpr ⟨hs, hf⟩, fun hback ↦ ?_⟩
    have ⟨hs', hf'⟩ := RealInterval.toSet_subset_iff.mp hback
    exact hne (RealInterval.ext (le_antisymm hs hs') (le_antisymm hf' hf))

/-- Characterization of `PartialConflict`. -/
public theorem partialConflict_iff {I J : RealInterval} :
    PartialConflict I J ↔ Conflicts I J ∧ ¬ (I.toSet ⊆ J.toSet) ∧ ¬ (J.toSet ⊆ I.toSet) := by
  rfl

/-- Partial conflict is symmetric. -/
public theorem partialConflict_symm {I J : RealInterval} (h : PartialConflict I J) :
    PartialConflict J I :=
  ⟨conflicts_symm h.1, h.2.2, h.2.1⟩

/-- Endpoint characterization of partial conflict as left or right overlap. -/
public theorem partialConflict_iff_left_or_right {I J : RealInterval} :
    PartialConflict I J ↔ LeftPartialConflict I J ∨ RightPartialConflict I J := by
  constructor
  · rintro ⟨hc, hIJ, hJI⟩
    rw [conflicts_iff] at hc
    rw [RealInterval.toSet_subset_iff] at hIJ hJI
    push Not at hIJ hJI
    by_cases hlt : J.start < I.start
    · left
      refine ⟨hlt, hc.1, ?_⟩
      exact hIJ (le_of_lt hlt)
    · push Not at hlt
      rcases eq_or_lt_of_le hlt with heq | hgt
      · exfalso
        by_cases hf : I.finish ≤ J.finish
        · exact not_lt_of_ge hf (hIJ (le_of_eq heq.symm))
        · push Not at hf
          exact not_lt_of_ge (le_of_lt hf) (hJI (le_of_eq heq))
      · right
        refine ⟨hgt, hc.2, ?_⟩
        exact hJI (le_of_lt hgt)
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨conflicts_iff.mpr ⟨h2, by linarith [I.start_lt_finish]⟩, ?_, ?_⟩
      · rw [RealInterval.toSet_subset_iff]; rintro ⟨_, hf⟩; linarith
      · rw [RealInterval.toSet_subset_iff]; rintro ⟨hs, _⟩; linarith
    · refine ⟨conflicts_iff.mpr ⟨by linarith [J.start_lt_finish], h2⟩, ?_, ?_⟩
      · rw [RealInterval.toSet_subset_iff]; rintro ⟨hs, _⟩; linarith
      · rw [RealInterval.toSet_subset_iff]; rintro ⟨_, hf⟩; linarith

/-- Distinct conflicting intervals have either a partial conflict or a proper inclusion. -/
public theorem conflicts_trichotomy {I J : RealInterval} (h : Conflicts I J) (hne : I ≠ J) :
    PartialConflict I J ∨ Subsumes I J ∨ Subsumes J I := by
  by_cases h1 : J.toSet ⊆ I.toSet
  · right; left
    exact ⟨h1, fun h2 ↦ hne (RealInterval.toSet_inj (Set.Subset.antisymm h2 h1))⟩
  · by_cases h2 : I.toSet ⊆ J.toSet
    · right; right
      exact ⟨h2, fun h1' ↦ hne (RealInterval.toSet_inj (Set.Subset.antisymm h2 h1'))⟩
    · left
      exact ⟨h, h2, h1⟩

/-! ### Weights, Independent Sets, and Optimal Solutions -/

/-- Unit weight function: every interval has weight `1`. -/
public def unitWeight : RealInterval → ℝ :=
  fun _ ↦ 1

/-- Proportional weight function: each interval's weight equals its length `f - s`. -/
public def propWeight : RealInterval → ℝ :=
  RealInterval.length

/-- Unit weight of any interval equals `1`. -/
@[simp]
public theorem unitWeight_eq (I : RealInterval) : unitWeight I = 1 := by
  rfl

/-- Proportional weight of any interval equals its length. -/
@[simp]
public theorem propWeight_eq (I : RealInterval) : propWeight I = I.length := by
  rfl

/-- Unit weight is strictly positive. -/
public theorem unitWeight_pos (I : RealInterval) : 0 < unitWeight I :=
  one_pos

/-- Unit weight is nonnegative. -/
public theorem unitWeight_nonneg (I : RealInterval) : 0 ≤ unitWeight I :=
  zero_le_one

/-- Proportional weight is strictly positive. -/
public theorem propWeight_pos (I : RealInterval) : 0 < propWeight I :=
  I.length_pos

/-- Proportional weight is nonnegative. -/
public theorem propWeight_nonneg (I : RealInterval) : 0 ≤ propWeight I :=
  I.length_nonneg

/-- Total weight of a finite set of intervals under weight function `w`. -/
public def totalWeight (w : RealInterval → ℝ) (S : Finset RealInterval) : ℝ :=
  ∑ I ∈ S, w I

/-- Sum expansion of `totalWeight`. -/
public theorem totalWeight_eq_sum (w : RealInterval → ℝ) (S : Finset RealInterval) :
    totalWeight w S = ∑ I ∈ S, w I := by
  rfl

/-- Total weight of the empty set is `0`. -/
@[simp]
public theorem totalWeight_empty (w : RealInterval → ℝ) : totalWeight w ∅ = 0 :=
  Finset.sum_empty

/-- Total weight of a singleton set `{I}` is `w I`. -/
@[simp]
public theorem totalWeight_singleton (w : RealInterval → ℝ) (I : RealInterval) :
    totalWeight w {I} = w I :=
  Finset.sum_singleton _ _

/-- Total unit weight equals the cardinality of the set. -/
public theorem totalWeight_unitWeight (S : Finset RealInterval) :
    totalWeight unitWeight S = (S.card : ℝ) := by
  simp [totalWeight]

/-- Total proportional weight equals the sum of interval lengths. -/
public theorem totalWeight_propWeight (S : Finset RealInterval) :
    totalWeight propWeight S = ∑ I ∈ S, I.length := by
  simp [totalWeight]

/-- Total weight is monotone for nonnegative weights. -/
@[gcongr]
public theorem totalWeight_mono {w : RealInterval → ℝ} (hw : ∀ I, 0 ≤ w I)
    {S T : Finset RealInterval} (hST : S ⊆ T) :
    totalWeight w S ≤ totalWeight w T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun I _ _ ↦ hw I

/-- Total weight is nonnegative for nonnegative weights. -/
public theorem totalWeight_nonneg {w : RealInterval → ℝ} (hw : ∀ I, 0 ≤ w I)
    (S : Finset RealInterval) : 0 ≤ totalWeight w S :=
  Finset.sum_nonneg fun I _ ↦ hw I

/-- Subadditivity of sums over a `Finset.biUnion` for nonnegative real-valued functions. -/
public theorem sum_biUnion_le_sum {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ ↦ hf b
      linarith
    linarith

/-- A finite set of intervals is independent if its distinct elements are pairwise disjoint. -/
public def IsIndependent (S : Finset RealInterval) : Prop :=
  (S : Set RealInterval).Pairwise fun I J ↦ ¬ Conflicts I J

/-- Elementwise characterization of `IsIndependent`. -/
public theorem isIndependent_iff {S : Finset RealInterval} :
    IsIndependent S ↔ ∀ I ∈ S, ∀ J ∈ S, I ≠ J → ¬ Conflicts I J := by
  rfl

/-- Distinct elements of an independent set do not conflict. -/
public theorem IsIndependent.not_conflicts {S : Finset RealInterval} (hS : IsIndependent S)
    {I J : RealInterval} (hI : I ∈ S) (hJ : J ∈ S) (hne : I ≠ J) : ¬ Conflicts I J :=
  hS hI hJ hne

/-- The empty set of intervals is independent. -/
public theorem isIndependent_empty : IsIndependent ∅ := by
  simp [IsIndependent]

/-- Any singleton set of intervals is independent. -/
public theorem isIndependent_singleton (I : RealInterval) : IsIndependent {I} := by
  simp [IsIndependent]

/-- Two non-conflicting intervals form an independent pair. -/
public theorem isIndependent_pair {I J : RealInterval} (h : ¬ Conflicts I J)
    [DecidableEq RealInterval] : IsIndependent {I, J} := by
  intro A hA B hB hAB
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hA hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · exact (hAB rfl).elim
  · exact h
  · exact fun hc ↦ h (conflicts_symm hc)
  · exact (hAB rfl).elim

/-- Subsets of independent sets are independent. -/
public theorem isIndependent_subset {S T : Finset RealInterval}
    (hT : IsIndependent T) (hST : S ⊆ T) : IsIndependent S :=
  hT.mono (Finset.coe_subset.mpr hST)

/-- Inserting `I` into an independent set after removing its conflicts preserves independence. -/
private theorem isIndependent_insert_filter [DecidableEq RealInterval]
    {S : Finset RealInterval} (hS : IsIndependent S) (I : RealInterval)
    [DecidablePred fun J ↦ ¬ Conflicts I J] :
    IsIndependent (insert I (S.filter fun J ↦ ¬ Conflicts I J)) := by
  intro A hA B hB hAB
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter] at hA hB
  rcases hA with rfl | ⟨hAS, hAI⟩
  · rcases hB with rfl | ⟨_, hBI⟩
    · exact (hAB rfl).elim
    · exact hBI
  · rcases hB with rfl | ⟨hBS, _⟩
    · exact fun hc ↦ hAI (conflicts_symm hc)
    · exact hS hAS hBS hAB

/-- `opt` is an optimal solution for instance `inst` under weight function `w`. -/
public structure IsOptimal (w : RealInterval → ℝ) (inst opt : Finset RealInterval) : Prop where
  /-- Every interval in `opt` belongs to `inst`. -/
  subset : opt ⊆ inst
  /-- The intervals in `opt` are pairwise non-conflicting. -/
  isIndependent : IsIndependent opt
  /-- No independent subset of `inst` has larger total weight than `opt`. -/
  le_of_isIndependent : ∀ S, S ⊆ inst → IsIndependent S → totalWeight w S ≤ totalWeight w opt

/-- Every finite instance admits an optimal independent subset. -/
public theorem exists_isOptimal (w : RealInterval → ℝ) (inst : Finset RealInterval) :
    ∃ opt, IsOptimal w inst opt := by
  classical
  let feas : Finset (Finset RealInterval) := inst.powerset.filter IsIndependent
  have hne : feas.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), isIndependent_empty⟩⟩
  obtain ⟨opt, hopt, hmax⟩ := Finset.exists_max_image feas (totalWeight w) hne
  have ⟨hsub, hind⟩ := Finset.mem_filter.mp hopt
  refine ⟨opt, ⟨Finset.mem_powerset.mp hsub, hind, fun S hS hSi ↦ hmax S ?_⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, hSi⟩

/-- In an optimal solution `opt`, any interval `I ∈ inst` has weight at most the total weight of
intervals in `opt` conflicting with `I`. -/
public theorem weight_le_sum_conflicts_of_isOptimal {w : RealInterval → ℝ}
    {inst opt : Finset RealInterval} (hopt : IsOptimal w inst opt) {I : RealInterval}
    (hI : I ∈ inst) [DecidablePred fun J ↦ Conflicts I J] :
    w I ≤ ∑ J ∈ opt.filter (fun J ↦ Conflicts I J), w J := by
  classical
  by_cases hIopt : I ∈ opt
  · have heq : opt.filter (fun J ↦ Conflicts I J) = {I} := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hJopt, hc⟩
        by_contra hne
        exact hopt.isIndependent hIopt hJopt (Ne.symm hne) hc
      · rintro rfl
        exact ⟨hIopt, conflicts_refl _⟩
    rw [heq, Finset.sum_singleton]
  · let S := insert I (opt.filter fun J ↦ ¬ Conflicts I J)
    have hSsub : S ⊆ inst := by
      intro J hJ
      simp only [S, Finset.mem_insert, Finset.mem_filter] at hJ
      rcases hJ with rfl | ⟨hJopt, _⟩
      · exact hI
      · exact hopt.subset hJopt
    have hSind : IsIndependent S := isIndependent_insert_filter hopt.isIndependent I
    have hle := hopt.le_of_isIndependent S hSsub hSind
    have hInot : I ∉ opt.filter (fun J ↦ ¬ Conflicts I J) := fun hm ↦
      hIopt (Finset.mem_filter.mp hm).1
    have hSsum : totalWeight w S = w I + ∑ J ∈ opt.filter (fun J ↦ ¬ Conflicts I J), w J := by
      dsimp [totalWeight, S]
      rw [Finset.sum_insert hInot]
    have hpart : totalWeight w opt =
        (∑ J ∈ opt.filter (fun J ↦ Conflicts I J), w J) +
        (∑ J ∈ opt.filter (fun J ↦ ¬ Conflicts I J), w J) := by
      dsimp [totalWeight]
      exact (Finset.sum_filter_add_sum_filter_not opt (fun J ↦ Conflicts I J) w).symm
    linarith

/-! ### Geometric Charging & Elementary Covering Lemmas -/

/-- In an independent set `S`, at most one interval contains a given point `x : ℝ`. -/
public theorem card_filter_contains_le_one {S : Finset RealInterval} (hS : IsIndependent S)
    (x : ℝ) [DecidablePred fun J : RealInterval ↦ x ∈ J.toSet] :
    (S.filter fun J ↦ x ∈ J.toSet).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro A hA B hB
  have ⟨hAS, hxA⟩ := Finset.mem_filter.mp hA
  have ⟨hBS, hxB⟩ := Finset.mem_filter.mp hB
  by_contra hne
  exact hS hAS hBS hne ⟨x, hxA, hxB⟩

/-- In an independent set `S`, at most one interval strictly crosses `x` from the left
(`J.start < x < J.finish`). -/
public theorem card_filter_crosses_right_le_one {S : Finset RealInterval} (hS : IsIndependent S)
    (x : ℝ) [DecidablePred fun J : RealInterval ↦ J.start < x ∧ x < J.finish] :
    (S.filter fun J ↦ J.start < x ∧ x < J.finish).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro A hA B hB
  have ⟨hAS, hAs, hAf⟩ := Finset.mem_filter.mp hA
  have ⟨hBS, hBs, hBf⟩ := Finset.mem_filter.mp hB
  by_contra hne
  exact hS hAS hBS hne ⟨x, ⟨le_of_lt hAs, hAf⟩, ⟨le_of_lt hBs, hBf⟩⟩

/-- In an independent set `S`, at most one interval has a right partial conflict with `I`. -/
public theorem card_filter_rightPartialConflict_le_one {S : Finset RealInterval}
    (hS : IsIndependent S) (I : RealInterval) [DecidablePred (RightPartialConflict I)] :
    (S.filter (RightPartialConflict I)).card ≤ 1 := by
  classical
  calc (S.filter (RightPartialConflict I)).card
      ≤ (S.filter fun J ↦ J.start < I.finish ∧ I.finish < J.finish).card := by
        apply Finset.card_le_card
        intro J hJ
        have ⟨hJS, _, h2, h3⟩ := Finset.mem_filter.mp hJ
        exact Finset.mem_filter.mpr ⟨hJS, h2, h3⟩
    _ ≤ 1 := card_filter_crosses_right_le_one hS I.finish

/-- In an independent set `S`, at most one interval has a left partial conflict with `I`. -/
public theorem card_filter_leftPartialConflict_le_one {S : Finset RealInterval}
    (hS : IsIndependent S) (I : RealInterval) [DecidablePred (LeftPartialConflict I)] :
    (S.filter (LeftPartialConflict I)).card ≤ 1 := by
  classical
  calc (S.filter (LeftPartialConflict I)).card
      ≤ (S.filter fun J ↦ I.start ∈ J.toSet).card := by
        apply Finset.card_le_card
        intro J hJ
        have ⟨hJS, h1, h2, _⟩ := Finset.mem_filter.mp hJ
        exact Finset.mem_filter.mpr ⟨hJS, le_of_lt h1, h2⟩
    _ ≤ 1 := card_filter_contains_le_one hS I.start

/-- In an independent set `S`, at most two intervals conflict with `I` without being properly
contained in `I`. -/
public theorem card_filter_conflicts_not_subsumed_le_two {S : Finset RealInterval}
    (hS : IsIndependent S) (I : RealInterval)
    [DecidablePred fun J ↦ Conflicts I J ∧ ¬ Subsumes I J] :
    (S.filter fun J ↦ Conflicts I J ∧ ¬ Subsumes I J).card ≤ 2 := by
  classical
  let A := S.filter fun J ↦ I.start ∈ J.toSet
  let B := S.filter fun J ↦ J.start < I.finish ∧ I.finish < J.finish
  have hsub : (S.filter fun J ↦ Conflicts I J ∧ ¬ Subsumes I J) ⊆ A ∪ B := by
    intro J hJ
    have ⟨hJS, hc, hns⟩ := Finset.mem_filter.mp hJ
    rw [Finset.mem_union]
    by_cases hstart : I.start ∈ J.toSet
    · left; exact Finset.mem_filter.mpr ⟨hJS, hstart⟩
    · right
      rw [conflicts_iff] at hc
      have hJs : I.start < J.start := by
        by_contra hle
        push Not at hle
        exact hstart ⟨hle, hc.1⟩
      have hJf : I.finish < J.finish := by
        by_contra hle
        push Not at hle
        apply hns
        refine ⟨RealInterval.toSet_subset_iff.mpr ⟨le_of_lt hJs, hle⟩, ?_⟩
        intro hback
        have h' := RealInterval.toSet_subset_iff.mp hback
        linarith
      exact Finset.mem_filter.mpr ⟨hJS, hc.2, hJf⟩
  calc (S.filter fun J ↦ Conflicts I J ∧ ¬ Subsumes I J).card
      ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ 1 + 1 := Nat.add_le_add (card_filter_contains_le_one hS I.start)
        (card_filter_crosses_right_le_one hS I.finish)
    _ = 2 := rfl

/-- In an independent set `S`, at most two intervals have a partial conflict with `I`. -/
public theorem card_filter_partialConflict_le_two {S : Finset RealInterval}
    (hS : IsIndependent S) (I : RealInterval) [DecidablePred (PartialConflict I)] :
    (S.filter (PartialConflict I)).card ≤ 2 := by
  classical
  calc (S.filter (PartialConflict I)).card
      ≤ (S.filter fun J ↦ Conflicts I J ∧ ¬ Subsumes I J).card := by
        apply Finset.card_le_card
        intro J hJ
        have ⟨hJS, hp⟩ := Finset.mem_filter.mp hJ
        exact Finset.mem_filter.mpr ⟨hJS, hp.1, fun hsub ↦ hp.2.2 hsub.subset⟩
    _ ≤ 2 := card_filter_conflicts_not_subsumed_le_two hS I

/-- Pairwise disjoint intervals all contained in `[a, b)` have total length at most `b - a`. -/
public theorem sum_length_le_of_subset_Ico {S : Finset RealInterval} (hS : IsIndependent S)
    {a b : ℝ} (hab : a ≤ b) (hsub : ∀ I ∈ S, I.toSet ⊆ Set.Ico a b) :
    ∑ I ∈ S, I.length ≤ b - a := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S a with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp; linarith
    · obtain ⟨I₀, hI₀, hmin⟩ := Finset.exists_min_image S RealInterval.start hne
      have hI₀sub := hsub I₀ hI₀
      have haI₀ : a ≤ I₀.start := (hI₀sub I₀.start_mem_toSet).1
      have hI₀b : I₀.finish ≤ b := by
        have := (Set.Ico_subset_Ico_iff I₀.start_lt_finish).mp hI₀sub
        exact this.2
      have hrest_sub : ∀ J ∈ S.erase I₀, J.toSet ⊆ Set.Ico I₀.finish b := by
        intro J hJ
        have ⟨hneJ, hJS⟩ := Finset.mem_erase.mp hJ
        have hJsub := (Set.Ico_subset_Ico_iff J.start_lt_finish).mp (hsub J hJS)
        have hnc : ¬ Conflicts I₀ J := hS hI₀ hJS (Ne.symm hneJ)
        rw [conflicts_iff] at hnc
        have hsle : I₀.start ≤ J.start := hmin J hJS
        have hfin : I₀.finish ≤ J.start := by
          by_contra hlt
          push Not at hlt
          exact hnc ⟨lt_of_le_of_lt hsle J.start_lt_finish, hlt⟩
        exact (Set.Ico_subset_Ico_iff J.start_lt_finish).mpr ⟨hfin, hJsub.2⟩
      have hih := ih (S.erase I₀).card
        (by rw [← hcard]; exact Finset.card_erase_lt_of_mem hI₀)
        (isIndependent_subset hS (Finset.erase_subset _ _)) hI₀b hrest_sub rfl
      rw [← Finset.add_sum_erase S RealInterval.length hI₀]
      rw [RealInterval.length_eq I₀]
      linarith

/-- Pairwise disjoint intervals all contained in `J` have total length at most `J.length`. -/
public theorem sum_length_le_of_subset {S : Finset RealInterval} (hS : IsIndependent S)
    (J : RealInterval) (hsub : ∀ I ∈ S, I.toSet ⊆ J.toSet) :
    ∑ I ∈ S, I.length ≤ J.length :=
  sum_length_le_of_subset_Ico hS (le_of_lt J.start_lt_finish) hsub

/-- Elementary interval-excision step: subtracting `[a, b)` from a finite independent family `S`
produces a finite independent family `S'` covered by `(⋃ I ∈ S, I.toSet) \ [a, b)` with
`∑ I ∈ S, I.length ≤ (b - a) + ∑ I ∈ S', I.length`. -/
private theorem exists_excised_independent {S : Finset RealInterval} (hS : IsIndependent S)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ S' : Finset RealInterval, IsIndependent S' ∧
      (∀ I' ∈ S', I'.toSet ⊆ (⋃ I ∈ S, I.toSet) \ Set.Ico a b) ∧
      ∑ I ∈ S, I.length ≤ (b - a) + ∑ I' ∈ S', I'.length := by
  classical
  let leftPiece (I : RealInterval) : Finset RealInterval :=
    if h : I.start < min I.finish a then {⟨I.start, min I.finish a, h⟩} else ∅
  let rightPiece (I : RealInterval) : Finset RealInterval :=
    if h : max I.start b < I.finish then {⟨max I.start b, I.finish, h⟩} else ∅
  let midPiece (I : RealInterval) : Finset RealInterval :=
    if h : max I.start a < min I.finish b then {⟨max I.start a, min I.finish b, h⟩} else ∅
  let S' := S.biUnion fun I ↦ leftPiece I ∪ rightPiece I
  let M := S.biUnion midPiece
  have hleft_sub : ∀ I, ∀ K ∈ leftPiece I, K.toSet ⊆ I.toSet \ Set.Ico a b := by
    intro I K hK x hx
    dsimp [leftPiece] at hK
    split_ifs at hK with h
    · rw [Finset.mem_singleton.mp hK] at hx
      simp only [RealInterval.toSet, Set.mem_sdiff, Set.mem_Ico] at hx ⊢
      exact ⟨⟨hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩,
        fun h2 ↦ not_lt_of_ge h2.1 (lt_of_lt_of_le hx.2 (min_le_right _ _))⟩
    · simp at hK
  have hright_sub : ∀ I, ∀ K ∈ rightPiece I, K.toSet ⊆ I.toSet \ Set.Ico a b := by
    intro I K hK x hx
    dsimp [rightPiece] at hK
    split_ifs at hK with h
    · rw [Finset.mem_singleton.mp hK] at hx
      simp only [RealInterval.toSet, Set.mem_sdiff, Set.mem_Ico] at hx ⊢
      exact ⟨⟨le_trans (le_max_left _ _) hx.1, hx.2⟩,
        fun h2 ↦ not_lt_of_ge (le_trans (le_max_right _ _) hx.1) h2.2⟩
    · simp at hK
  have hmid_sub : ∀ I, ∀ K ∈ midPiece I, K.toSet ⊆ I.toSet ∩ Set.Ico a b := by
    intro I K hK x hx
    dsimp [midPiece] at hK
    split_ifs at hK with h
    · rw [Finset.mem_singleton.mp hK] at hx
      simp only [RealInterval.toSet, Set.mem_inter_iff, Set.mem_Ico] at hx ⊢
      exact ⟨⟨le_trans (le_max_left _ _) hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩,
        ⟨le_trans (le_max_right _ _) hx.1, lt_of_lt_of_le hx.2 (min_le_right _ _)⟩⟩
    · simp at hK
  have hLR_disj : ∀ I, ∀ L ∈ leftPiece I, ∀ R ∈ rightPiece I, ¬ Conflicts L R := by
    intro I L hL R hR ⟨x, hxL, hxR⟩
    dsimp [leftPiece] at hL; dsimp [rightPiece] at hR
    split_ifs at hL with hl <;> split_ifs at hR with hr
    · rw [Finset.mem_singleton.mp hL] at hxL
      rw [Finset.mem_singleton.mp hR] at hxR
      have h1 : x < a := lt_of_lt_of_le hxL.2 (min_le_right _ _)
      have h2 : b ≤ x := le_trans (le_max_right _ _) hxR.1
      linarith
    · simp at hR
    · simp at hL
    · simp at hL
  have hS'_ind : IsIndependent S' := by
    intro A hA B hB hAB
    rcases Finset.mem_biUnion.mp hA with ⟨IA, hIAS, hAmem⟩
    rcases Finset.mem_biUnion.mp hB with ⟨IB, hIBS, hBmem⟩
    by_cases hIeq : IA = IB
    · subst hIeq
      rcases Finset.mem_union.mp hAmem with hAL | hAR <;>
        rcases Finset.mem_union.mp hBmem with hBL | hBR
      · dsimp [leftPiece] at hAL hBL; split_ifs at hAL hBL
        · exact (hAB ((Finset.mem_singleton.mp hAL).trans (Finset.mem_singleton.mp hBL).symm)).elim
        · simp at hAL
      · exact hLR_disj IA A hAL B hBR
      · exact fun hc ↦ hLR_disj IA B hBL A hAR (conflicts_symm hc)
      · dsimp [rightPiece] at hAR hBR; split_ifs at hAR hBR
        · exact (hAB ((Finset.mem_singleton.mp hAR).trans (Finset.mem_singleton.mp hBR).symm)).elim
        · simp at hAR
    · intro ⟨x, hxA, hxB⟩
      have hxIA : x ∈ IA.toSet := by
        rcases Finset.mem_union.mp hAmem with hAL | hAR
        · exact (hleft_sub IA A hAL hxA).1
        · exact (hright_sub IA A hAR hxA).1
      have hxIB : x ∈ IB.toSet := by
        rcases Finset.mem_union.mp hBmem with hBL | hBR
        · exact (hleft_sub IB B hBL hxB).1
        · exact (hright_sub IB B hBR hxB).1
      exact hS hIAS hIBS hIeq ⟨x, hxIA, hxIB⟩
  have hM_ind : IsIndependent M := by
    intro A hA B hB hAB ⟨x, hxA, hxB⟩
    rcases Finset.mem_biUnion.mp hA with ⟨IA, hIAS, hAmem⟩
    rcases Finset.mem_biUnion.mp hB with ⟨IB, hIBS, hBmem⟩
    by_cases hIeq : IA = IB
    · subst hIeq
      dsimp [midPiece] at hAmem hBmem; split_ifs at hAmem hBmem
      · exact hAB ((Finset.mem_singleton.mp hAmem).trans (Finset.mem_singleton.mp hBmem).symm)
      · simp at hAmem
    · exact hS hIAS hIBS hIeq ⟨x, (hmid_sub IA A hAmem hxA).1, (hmid_sub IB B hBmem hxB).1⟩
  have hM_le : ∑ K ∈ M, K.length ≤ b - a := by
    apply sum_length_le_of_subset_Ico hM_ind hab
    intro K hK
    rcases Finset.mem_biUnion.mp hK with ⟨I, _, hKmem⟩
    exact fun x hx ↦ (hmid_sub I K hKmem hx).2
  have hS'_pw : (S : Set RealInterval).PairwiseDisjoint (fun I ↦ leftPiece I ∪ rightPiece I) := by
    intro IA hIAS IB hIBS hne
    change Disjoint (leftPiece IA ∪ rightPiece IA) (leftPiece IB ∪ rightPiece IB)
    rw [Finset.disjoint_left]
    intro K hKA hKB
    rcases K.toSet_nonempty with ⟨x, hxK⟩
    have hxIA : x ∈ IA.toSet := by
      rcases Finset.mem_union.mp hKA with hL | hR
      · exact (hleft_sub IA K hL hxK).1
      · exact (hright_sub IA K hR hxK).1
    have hxIB : x ∈ IB.toSet := by
      rcases Finset.mem_union.mp hKB with hL | hR
      · exact (hleft_sub IB K hL hxK).1
      · exact (hright_sub IB K hR hxK).1
    exact hS hIAS hIBS hne ⟨x, hxIA, hxIB⟩
  have hM_pw : (S : Set RealInterval).PairwiseDisjoint midPiece := by
    intro IA hIAS IB hIBS hne
    change Disjoint (midPiece IA) (midPiece IB)
    rw [Finset.disjoint_left]
    intro K hKA hKB
    rcases K.toSet_nonempty with ⟨x, hxK⟩
    exact hS hIAS hIBS hne ⟨x, (hmid_sub IA K hKA hxK).1, (hmid_sub IB K hKB hxK).1⟩
  have hsum_piece : ∀ I : RealInterval,
      I.length = (∑ K ∈ midPiece I, K.length) +
        ∑ K ∈ leftPiece I ∪ rightPiece I, K.length := by
    intro I
    have hdisj : Disjoint (leftPiece I) (rightPiece I) := by
      rw [Finset.disjoint_left]
      intro K hKL hKR
      exact hLR_disj I K hKL K hKR (conflicts_refl K)
    rw [Finset.sum_union hdisj]
    dsimp [midPiece, leftPiece, rightPiece, RealInterval.length]
    split_ifs <;> simp only [Finset.sum_singleton, Finset.sum_empty] <;>
      (rcases le_total I.start a with hsa | has <;>
       rcases le_total I.start b with hsb | hbs <;>
       rcases le_total I.finish a with hfa | haf <;>
       rcases le_total I.finish b with hfb | hbf <;>
       simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, *] at * <;>
       linarith [I.start_lt_finish])
  refine ⟨S', hS'_ind, ?_, ?_⟩
  · intro K hK x hx
    rcases Finset.mem_biUnion.mp hK with ⟨I, hIS, hKmem⟩
    have hsub : K.toSet ⊆ I.toSet \ Set.Ico a b := by
      rcases Finset.mem_union.mp hKmem with hL | hR
      · exact hleft_sub I K hL
      · exact hright_sub I K hR
    have ⟨hxI, hxnot⟩ := hsub hx
    exact ⟨Set.mem_biUnion hIS hxI, hxnot⟩
  · have htotal : ∑ I ∈ S, I.length = (∑ K ∈ M, K.length) + ∑ K ∈ S', K.length := by
      rw [Finset.sum_biUnion hM_pw, Finset.sum_biUnion hS'_pw, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun I _ ↦ hsum_piece I
    linarith

/-- If an independent finite set `S` of intervals is covered by a finite union of half-open sets
`Ico (l j) (r j)` (`j ∈ T`), then the total length of `S` is at most `∑ j ∈ T, (r j - l j)`. -/
public theorem sum_length_le_sum_cover {ι : Type*} {S : Finset RealInterval}
    (hS : IsIndependent S) {T : Finset ι} {l r : ι → ℝ} (hlr : ∀ j ∈ T, l j ≤ r j)
    (hcov : (⋃ I ∈ S, I.toSet) ⊆ ⋃ j ∈ T, Set.Ico (l j) (r j)) :
    ∑ I ∈ S, I.length ≤ ∑ j ∈ T, (r j - l j) := by
  classical
  induction T using Finset.induction_on generalizing S with
  | empty =>
    have hempty : S = ∅ := by
      by_contra hne
      obtain ⟨I, hIS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hx := hcov (Set.mem_biUnion hIS I.start_mem_toSet)
      simp at hx
    simp [hempty]
  | @insert j T' hj ih =>
    have hlrj : l j ≤ r j := hlr j (Finset.mem_insert_self j T')
    obtain ⟨S', hS'_ind, hS'_sub, hS'_len⟩ := exists_excised_independent hS hlrj
    have hcov' : (⋃ I' ∈ S', I'.toSet) ⊆ ⋃ k ∈ T', Set.Ico (l k) (r k) := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨I', hI'S', hxI'⟩
      have ⟨hxS, hxnot⟩ := hS'_sub I' hI'S' hxI'
      have hxT := hcov hxS
      rcases Set.mem_iUnion₂.mp hxT with ⟨k, hk, hxk⟩
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact (hxnot hxk).elim
      · exact Set.mem_biUnion hk' hxk
    have hih := ih hS'_ind (fun k hk ↦ hlr k (Finset.mem_insert_of_mem hk)) hcov'
    rw [Finset.sum_insert hj]
    linarith

/-! ### Online Algorithms, Binary Predictions, Error, Consistency, and Robustness -/

/-- The finite set of intervals appearing in an arrival sequence `seq`. -/
public noncomputable def intervalFinset (seq : List RealInterval) : Finset RealInterval := by
  classical
  exact seq.toFinset

/-- Membership in `intervalFinset seq` is equivalent to list membership in `seq`. -/
@[simp]
public theorem mem_intervalFinset {seq : List RealInterval} {I : RealInterval} :
    I ∈ intervalFinset seq ↔ I ∈ seq := by
  classical
  simp [intervalFinset]

/-- The interval set of an empty arrival sequence is empty. -/
@[simp]
public theorem intervalFinset_nil : intervalFinset [] = ∅ := by
  classical
  simp [intervalFinset]

/-- Cardinality of `intervalFinset seq` equals `seq.length` when `seq.Nodup`. -/
public theorem card_intervalFinset_of_nodup {seq : List RealInterval} (h : seq.Nodup) :
    (intervalFinset seq).card = seq.length := by
  classical
  exact List.toFinset_card_of_nodup h

/-- A deterministic online algorithm for interval selection with binary predictions
(`main.tex:187`). Upon seeing arrival `(I, p)` after prefix `hist`, `decide hist I p = true`
accepts `I` and displaces all currently held intervals conflicting with `I`, while `false`
permanently rejects `I`. -/
public structure OnlineAlg where
  /-- Online causal decision rule given past arrivals `hist`, current interval `I`, and bit `p`. -/
  decide : List (RealInterval × Bool) → RealInterval → Bool → Bool

namespace OnlineAlg

/-- Auxiliary left-to-right execution of `A` tracking the arrival history prefix and current set. -/
private noncomputable def runAux (A : OnlineAlg) (hist : List (RealInterval × Bool))
    (S : Finset RealInterval) : List (RealInterval × Bool) → Finset RealInterval
  | [] => S
  | (I, p) :: rest => by
      classical
      let S' := if A.decide hist I p then insert I (S.filter fun J ↦ ¬ Conflicts I J) else S
      exact runAux A (hist ++ [(I, p)]) S' rest

/-- Execute online algorithm `A` on an arrival stream of `(interval, prediction)` pairs. -/
public noncomputable def run (A : OnlineAlg) (xs : List (RealInterval × Bool)) :
    Finset RealInterval :=
  runAux A [] ∅ xs

private theorem runAux_append (A : OnlineAlg) (hist : List (RealInterval × Bool))
    (S : Finset RealInterval) (xs ys : List (RealInterval × Bool)) :
    runAux A hist S (xs ++ ys) = runAux A (hist ++ xs) (runAux A hist S xs) ys := by
  classical
  induction xs generalizing hist S with
  | nil => simp [runAux]
  | cons x rest ih =>
    rcases x with ⟨I, p⟩
    simp only [List.cons_append, runAux]
    rw [ih, List.append_assoc, List.singleton_append]

/-- Running `A` on the empty stream yields the empty solution. -/
@[simp]
public theorem run_nil (A : OnlineAlg) : A.run [] = ∅ := by
  rfl

/-- Membership characterization for one step of `A.run`. -/
public theorem mem_run_append_singleton (A : OnlineAlg) (hist : List (RealInterval × Bool))
    (I : RealInterval) (p : Bool) (J : RealInterval) :
    J ∈ A.run (hist ++ [(I, p)]) ↔
      if A.decide hist I p then J = I ∨ (J ∈ A.run hist ∧ ¬ Conflicts I J)
      else J ∈ A.run hist := by
  classical
  unfold run
  rw [runAux_append]
  simp only [List.nil_append, runAux]
  split_ifs <;> simp

/-- Every interval output by `A.run xs` appeared in the stream `xs`. -/
public theorem run_subset (A : OnlineAlg) (xs : List (RealInterval × Bool)) :
    A.run xs ⊆ intervalFinset (xs.map Prod.fst) := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton hist x ih =>
    rcases x with ⟨I, p⟩
    intro J hJ
    rw [mem_run_append_singleton] at hJ
    rw [mem_intervalFinset]
    simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
    split_ifs at hJ with hd
    · rcases hJ with rfl | ⟨hJ', _⟩
      · right; rfl
      · left; exact mem_intervalFinset.mp (ih hJ')
    · left; exact mem_intervalFinset.mp (ih hJ)

/-- The solution maintained by any `OnlineAlg` is always pairwise disjoint. -/
public theorem run_isIndependent (A : OnlineAlg) (xs : List (RealInterval × Bool)) :
    IsIndependent (A.run xs) := by
  induction xs using List.reverseRecOn with
  | nil => exact isIndependent_empty
  | append_singleton hist x ih =>
    rcases x with ⟨I, p⟩
    intro A' hA' B' hB' hne
    rw [Finset.mem_coe, mem_run_append_singleton] at hA' hB'
    split_ifs at hA' hB' with hd
    · rcases hA' with rfl | ⟨hA'', hAI⟩
      · rcases hB' with rfl | ⟨_, hBI⟩
        · exact (hne rfl).elim
        · exact hBI
      · rcases hB' with rfl | ⟨hB'', _⟩
        · exact fun hc ↦ hAI (conflicts_symm hc)
        · exact ih hA'' hB'' hne
    · exact ih hA' hB' hne

/-- Rejections are final: a single arrival `(I, p)` can add at most `I` to the solution. -/
public theorem mem_run_append_singleton_imp (A : OnlineAlg) (hist : List (RealInterval × Bool))
    (I : RealInterval) (p : Bool) {J : RealInterval}
    (hJ : J ∈ A.run (hist ++ [(I, p)])) : J = I ∨ J ∈ A.run hist := by
  rw [mem_run_append_singleton] at hJ
  split_ifs at hJ
  · rcases hJ with rfl | ⟨hJ', _⟩
    · exact Or.inl rfl
    · exact Or.inr hJ'
  · exact Or.inr hJ

/-- An online algorithm is irrevocable if it never accepts an interval conflicting with its
current solution (`main.tex:187`). -/
public def IsIrrevocable (A : OnlineAlg) : Prop :=
  ∀ hist I p, A.decide hist I p = true → ∀ J ∈ A.run hist, ¬ Conflicts I J

/-- Characterization of `OnlineAlg.IsIrrevocable`. -/
public theorem isIrrevocable_iff {A : OnlineAlg} :
    A.IsIrrevocable ↔ ∀ hist I p, A.decide hist I p = true → ∀ J ∈ A.run hist, ¬ Conflicts I J := by
  rfl

/-- Irrevocable algorithms never remove previously accepted intervals. -/
public theorem IsIrrevocable.run_subset_append_singleton {A : OnlineAlg} (hA : A.IsIrrevocable)
    (hist : List (RealInterval × Bool)) (I : RealInterval) (p : Bool) :
    A.run hist ⊆ A.run (hist ++ [(I, p)]) := by
  intro J hJ
  rw [mem_run_append_singleton]
  split_ifs with hd
  · exact Or.inr ⟨hJ, hA hist I p hd J hJ⟩
  · exact hJ

/-- Monotonicity of `A.run` along prefixes for irrevocable algorithms. -/
public theorem IsIrrevocable.run_subset_append {A : OnlineAlg} (hA : A.IsIrrevocable)
    (hist rest : List (RealInterval × Bool)) :
    A.run hist ⊆ A.run (hist ++ rest) := by
  induction rest using List.reverseRecOn with
  | nil => simp
  | append_singleton ys x ih =>
    rcases x with ⟨I, p⟩
    rw [← List.append_assoc]
    exact ih.trans (hA.run_subset_append_singleton _ I p)

/-- An online algorithm is greedy if it always accepts a newly arriving interval that conflicts
with nothing in the current solution. -/
public def IsGreedy (A : OnlineAlg) : Prop :=
  ∀ hist I p, (∀ J ∈ A.run hist, ¬ Conflicts I J) → A.decide hist I p = true

/-- Characterization of `OnlineAlg.IsGreedy`. -/
public theorem isGreedy_iff {A : OnlineAlg} :
    A.IsGreedy ↔ ∀ hist I p, (∀ J ∈ A.run hist, ¬ Conflicts I J) → A.decide hist I p = true := by
  rfl

/-- An online algorithm is `α`-increasing (`main.tex:441-444`) if it never accepts a new
conflicting interval whose length is less than `α` times the longest conflicting interval. -/
public def IsAlphaIncreasing (A : OnlineAlg) (α : ℝ) : Prop :=
  ∀ hist I p, A.decide hist I p = true →
    ∀ J ∈ A.run hist, Conflicts I J → α * J.length ≤ I.length

/-- Characterization of `OnlineAlg.IsAlphaIncreasing`. -/
public theorem isAlphaIncreasing_iff {A : OnlineAlg} {α : ℝ} :
    A.IsAlphaIncreasing α ↔
      ∀ hist I p, A.decide hist I p = true →
        ∀ J ∈ A.run hist, Conflicts I J → α * J.length ≤ I.length := by
  rfl

/-- Every irrevocable algorithm is vacuously `α`-increasing for every `α : ℝ`. -/
public theorem IsIrrevocable.isAlphaIncreasing {A : OnlineAlg} (hA : A.IsIrrevocable) (α : ℝ) :
    A.IsAlphaIncreasing α :=
  fun hist I p hd J hJ hc ↦ (hA hist I p hd J hJ hc).elim

end OnlineAlg

/-- Attach a prediction function `prd : RealInterval → Bool` to an arrival sequence `seq`. -/
public def stream (seq : List RealInterval) (prd : RealInterval → Bool) :
    List (RealInterval × Bool) :=
  seq.map fun I ↦ (I, prd I)

/-- The stream of an empty sequence is empty. -/
@[simp]
public theorem stream_nil (prd : RealInterval → Bool) : stream [] prd = [] := by
  rfl

/-- Cons characterization of `stream`. -/
@[simp]
public theorem stream_cons (I : RealInterval) (rest : List RealInterval)
    (prd : RealInterval → Bool) :
    stream (I :: rest) prd = (I, prd I) :: stream rest prd := by
  rfl

/-- Append characterization of `stream`. -/
@[simp]
public theorem stream_append (xs ys : List RealInterval) (prd : RealInterval → Bool) :
    stream (xs ++ ys) prd = stream xs prd ++ stream ys prd :=
  List.map_append

/-- Projecting `Prod.fst` from `stream seq prd` recovers `seq`. -/
@[simp]
public theorem map_fst_stream (seq : List RealInterval) (prd : RealInterval → Bool) :
    (stream seq prd).map Prod.fst = seq := by
  induction seq with
  | nil => rfl
  | cons I rest ih => rw [stream_cons, List.map_cons, ih]

/-- Predictions `prd` are accurate with respect to optimal solution `opt` on `inst`
(`main.tex:189`, `p = p_+`). -/
public def IsAccurate (inst opt : Finset RealInterval) (prd : RealInterval → Bool) : Prop :=
  ∀ I ∈ inst, prd I = true ↔ I ∈ opt

/-- Characterization of `IsAccurate`. -/
public theorem isAccurate_iff {inst opt : Finset RealInterval} {prd : RealInterval → Bool} :
    IsAccurate inst opt prd ↔ ∀ I ∈ inst, prd I = true ↔ I ∈ opt := by
  rfl

/-- Per-interval prediction error `η(I)` measured against optimal solution `opt`
(`main.tex:190`). -/
public noncomputable def intervalError (w : RealInterval → ℝ) (opt : Finset RealInterval)
    (prd : RealInterval → Bool) (I : RealInterval) : ℝ := by
  classical
  exact if I ∈ opt then
    if prd I = false then w I else 0
  else
    if prd I = true then (∑ J ∈ opt.filter (fun J ↦ Conflicts I J), w J) - w I else 0

/-- Total prediction error `η = ∑_{I ∈ inst} η(I)` (`main.tex:190`). -/
public noncomputable def totalError (w : RealInterval → ℝ) (inst opt : Finset RealInterval)
    (prd : RealInterval → Bool) : ℝ :=
  ∑ I ∈ inst, intervalError w opt prd I

/-- Sum expansion of `totalError`. -/
public theorem totalError_eq_sum (w : RealInterval → ℝ) (inst opt : Finset RealInterval)
    (prd : RealInterval → Bool) :
    totalError w inst opt prd = ∑ I ∈ inst, intervalError w opt prd I := by
  rfl

/-- For an interval in `opt`, `intervalError` is `w I` if predicted `false` and `0` if `true`. -/
public theorem intervalError_of_mem {w : RealInterval → ℝ} {opt : Finset RealInterval}
    {prd : RealInterval → Bool} {I : RealInterval} (hI : I ∈ opt) :
    intervalError w opt prd I = if prd I = false then w I else 0 := by
  classical
  simp [intervalError, hI]

/-- For an interval not in `opt`, `intervalError` is `∑_{J ∈ C_opt(I)} w(J) - w(I)` if predicted
`true` and `0` if `false`. -/
public theorem intervalError_of_not_mem {w : RealInterval → ℝ} {opt : Finset RealInterval}
    {prd : RealInterval → Bool} {I : RealInterval} (hI : I ∉ opt)
    [DecidablePred fun J ↦ Conflicts I J] :
    intervalError w opt prd I =
      if prd I = true then (∑ J ∈ opt.filter (fun J ↦ Conflicts I J), w J) - w I else 0 := by
  classical
  unfold intervalError
  simp only [hI, ↓reduceIte]
  split_ifs with hp
  · congr 1
    apply Finset.sum_congr _ (fun _ _ ↦ rfl)
    ext J; simp
  · rfl

/-- Key identity for any interval predicted to be optimal (`prd I = true`):
`w I + η(I) = ∑_{J ∈ opt, Conflicts I J} w(J)`. -/
public theorem weight_add_intervalError_of_prd_true {w : RealInterval → ℝ}
    {opt : Finset RealInterval} (hind : IsIndependent opt) {prd : RealInterval → Bool}
    {I : RealInterval} (hp : prd I = true) [DecidablePred fun J ↦ Conflicts I J] :
    w I + intervalError w opt prd I = ∑ J ∈ opt.filter (fun J ↦ Conflicts I J), w J := by
  by_cases hI : I ∈ opt
  · rw [intervalError_of_mem hI, hp]
    simp only [Bool.true_eq_false, ↓reduceIte, add_zero]
    have heq : opt.filter (fun J ↦ Conflicts I J) = {I} := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hJ, hc⟩
        by_contra hne
        exact hind hI hJ (Ne.symm hne) hc
      · rintro rfl
        exact ⟨hI, conflicts_refl _⟩
    rw [heq, Finset.sum_singleton]
  · rw [intervalError_of_not_mem hI]
    simp only [hp, ↓reduceIte]
    ring

/-- Every per-interval error `η(I)` is nonnegative for any optimal solution `opt` and nonnegative
weights `w`. -/
public theorem intervalError_nonneg {w : RealInterval → ℝ} (hw : ∀ I, 0 ≤ w I)
    {inst opt : Finset RealInterval} (hopt : IsOptimal w inst opt)
    {prd : RealInterval → Bool} {I : RealInterval} (hI : I ∈ inst) :
    0 ≤ intervalError w opt prd I := by
  classical
  by_cases hImem : I ∈ opt
  · rw [intervalError_of_mem hImem]
    split_ifs
    · exact hw I
    · exact le_rfl
  · rw [intervalError_of_not_mem hImem]
    split_ifs
    · exact sub_nonneg.mpr (weight_le_sum_conflicts_of_isOptimal hopt hI)
    · exact le_rfl

/-- Total error is zero whenever predictions are accurate for `opt`. -/
public theorem totalError_eq_zero_of_isAccurate {w : RealInterval → ℝ}
    {inst opt : Finset RealInterval} {prd : RealInterval → Bool}
    (hacc : IsAccurate inst opt prd) :
    totalError w inst opt prd = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro I hI
  by_cases hImem : I ∈ opt
  · rw [intervalError_of_mem hImem]
    have hp : prd I = true := (hacc I hI).mpr hImem
    simp [hp]
  · rw [intervalError_of_not_mem hImem]
    have hp : prd I = false := by
      cases h : prd I with
      | false => rfl
      | true => exact (hImem ((hacc I hI).mp h)).elim
    simp [hp]

/-- An online algorithm `A` is `γ`-consistent for weight function `w` (`main.tex:191`) if on every
`Nodup` instance and every optimal solution `opt` with accurate predictions `prd`,
`OPT ≤ γ * ALG`. -/
public def IsConsistent (A : OnlineAlg) (w : RealInterval → ℝ) (γ : ℝ) : Prop :=
  ∀ (seq : List RealInterval), seq.Nodup → ∀ (opt : Finset RealInterval)
    (prd : RealInterval → Bool),
    IsOptimal w (intervalFinset seq) opt → IsAccurate (intervalFinset seq) opt prd →
    totalWeight w opt ≤ γ * totalWeight w (A.run (stream seq prd))

/-- Characterization of `IsConsistent`. -/
public theorem isConsistent_iff {A : OnlineAlg} {w : RealInterval → ℝ} {γ : ℝ} :
    IsConsistent A w γ ↔
      ∀ (seq : List RealInterval), seq.Nodup → ∀ (opt : Finset RealInterval)
        (prd : RealInterval → Bool),
        IsOptimal w (intervalFinset seq) opt → IsAccurate (intervalFinset seq) opt prd →
        totalWeight w opt ≤ γ * totalWeight w (A.run (stream seq prd)) := by
  rfl

/-- An online algorithm `A` is `ζ`-robust (equivalently, `ζ`-competitive across all predictions,
`main.tex:188,191`) for weight function `w` if on every `Nodup` instance, optimal solution `opt`,
and arbitrary prediction function `prd`, `OPT ≤ ζ * ALG`. -/
public def IsRobust (A : OnlineAlg) (w : RealInterval → ℝ) (ζ : ℝ) : Prop :=
  ∀ (seq : List RealInterval), seq.Nodup → ∀ (opt : Finset RealInterval)
    (prd : RealInterval → Bool),
    IsOptimal w (intervalFinset seq) opt →
    totalWeight w opt ≤ ζ * totalWeight w (A.run (stream seq prd))

/-- Characterization of `IsRobust`. -/
public theorem isRobust_iff {A : OnlineAlg} {w : RealInterval → ℝ} {ζ : ℝ} :
    IsRobust A w ζ ↔
      ∀ (seq : List RealInterval), seq.Nodup → ∀ (opt : Finset RealInterval)
        (prd : RealInterval → Bool),
        IsOptimal w (intervalFinset seq) opt →
        totalWeight w opt ≤ ζ * totalWeight w (A.run (stream seq prd)) := by
  rfl

/-- Number of distinct interval lengths present in a finite instance `inst`. -/
public noncomputable def distinctLengthCount (inst : Finset RealInterval) : ℕ := by
  classical
  exact (inst.image RealInterval.length).card

/-- Card formula for `distinctLengthCount`. -/
public theorem distinctLengthCount_eq_card [DecidableEq ℝ] (inst : Finset RealInterval) :
    distinctLengthCount inst = (inst.image RealInterval.length).card := by
  classical
  unfold distinctLengthCount
  congr!

/-- An online algorithm `A` is `ζ`-robust on unit-weight instances with at most `k` distinct
interval lengths (`main.tex:358-360`). -/
public def IsRobustBoundedLengths (A : OnlineAlg) (k : ℕ) (ζ : ℝ) : Prop :=
  ∀ (seq : List RealInterval), seq.Nodup → distinctLengthCount (intervalFinset seq) ≤ k →
    ∀ (opt : Finset RealInterval) (prd : RealInterval → Bool),
    IsOptimal unitWeight (intervalFinset seq) opt →
    totalWeight unitWeight opt ≤ ζ * totalWeight unitWeight (A.run (stream seq prd))

/-- Characterization of `IsRobustBoundedLengths`. -/
public theorem isRobustBoundedLengths_iff {A : OnlineAlg} {k : ℕ} {ζ : ℝ} :
    IsRobustBoundedLengths A k ζ ↔
      ∀ (seq : List RealInterval), seq.Nodup → distinctLengthCount (intervalFinset seq) ≤ k →
        ∀ (opt : Finset RealInterval) (prd : RealInterval → Bool),
        IsOptimal unitWeight (intervalFinset seq) opt →
        totalWeight unitWeight opt ≤ ζ * totalWeight unitWeight (A.run (stream seq prd)) := by
  rfl

end Papers.arxiv_2502_10314

end
