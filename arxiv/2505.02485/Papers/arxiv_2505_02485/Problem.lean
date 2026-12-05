module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kletzander, Tommaso Mannelli Mazzoli,
   Nysret Musliu, Pascal Van Hentenryck, "Integrating Column Generation and Large Neighborhood
   Search for Bus Driver Scheduling with Complex Break Constraints", arXiv:2505.02485v1,
   https://arxiv.org/abs/2505.02485v1, DOI: https://doi.org/10.1613/jair.1.19027. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Set.Disjoint
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Problem Definition for Bus Driver Scheduling with Complex Break Constraints

This module formalizes the mathematical problem specification, work and break regulations,
shift cost structure, set-partitioning solution space, and concrete benchmark witness for the
Bus Driver Scheduling Problem (BDSP) in `arXiv:2505.02485v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_02485.BusLeg`: Five-tuple vehicle trip `(tour, startPos, endPos, startTime,
  endTime)` with duration `BusLeg.duration` and lexicographic start-time/tour `Preorder`.
* `Papers.arxiv_2505_02485.BusLeg.linearOrderOfStartTourInj`: Linear order on any set of bus legs
  on which `l ↦ (l.startTime, l.tour)` is injective.
* `Papers.arxiv_2505_02485.BDSPInstance`: Problem input `(positions, dist, startWork, endWork,
  legs)` with positive leg durations and disjoint open time intervals along each vehicle tour,
  inducing `instLinearOrderLegs : LinearOrder I.legs`.
* `Papers.arxiv_2505_02485.shiftLegList`, `shiftConsecPairs`, `AreConsecutiveInShift`:
  Chronologically sorted leg sequence of a shift `s : Finset I.legs` and its well-defined
  consecutive leg pairs, characterized order-theoretically by `areConsecutiveInShift_iff`.
* `Papers.arxiv_2505_02485.CanChainLegs`: Pairwise temporal and transfer chaining compatibility
  between consecutive legs, implying pairwise disjoint open intervals across the entire shift.
* `Papers.arxiv_2505_02485.legGap`, `legPassiveRide`, `legTourChange`, `IsLegSplit`,
  `legSplitInd`, `legRemain`, `legRest`: Inter-leg transition quantities and rest eligibility.
* `Papers.arxiv_2505_02485.windowTrimmedRest` and `windowTrimmedRest_eq_min_sub_max`: Trimmed
  rest duration excluding boundary windows of a shift and its exact interval-intersection identity.
* `Papers.arxiv_2505_02485.shiftDriveTime`, `shiftSpan`, `shiftGrossWork`, `shiftUnpaidRest`,
  `shiftWorkTime`, `shiftPaidWorkTime`: Shift-level time measures with telescoping span identity
  `shiftSpan_eq_sum` and split-deduction identity `shiftGrossWork_eq_shiftSpan_sub_splits`.
* `Papers.arxiv_2505_02485.ValidDriveBlocks`, `ValidRestRegulations`, `IsFeasibleShift`:
  Driving-block reset regulations, working-time rest regulations, and complete shift feasibility.
* `Papers.arxiv_2505_02485.shiftCost`, `Solution`, `IsFeasibleSolution`, `objective`,
  `singletonSolution`, `benchmarkToyInstance`, `benchmarkToySolution`: Combined objective,
  partition-based solution space, cardinality bounds, singleton-shift upper-bound construction, and
  multi-shift benchmark non-vacuity witness.

## Source correspondence

* Section 3.1 & Lemma 1: `BusLeg`, `BDSPInstance`,
  `BDSPInstance.startTime_tour_injective`, `instLinearOrderLegs`.
* Section 3.2: `Solution`, `card_shifts_le_card_legs`, `singletonSolution`,
  `areConsecutiveInShift_iff`, `CanChainLegs`, `disjoint_open_intervals_of_chain`.
* Section 3.3, Figures 1–2, Equations (5)–(10) & (18)–(20): `legGap`–`legRest`,
  `windowTrimmedRest`, `windowTrimmedRest_eq_min_sub_max`, `shiftSpan_eq_sum`,
  `ValidDriveBlocks`, `ValidRestRegulations`, `IsFeasibleShift`.
* Section 3.4, Equation (1), and Section 4.4 lower bound: `shiftCost`,
  `objective`, `shiftCost_ge_two_mul_minPaidWork_add_minLegDuration`.
* Section 7 depot conventions: `benchmarkToyInstance`, `benchmarkToySolution`,
  `isFeasibleSolution_benchmarkToySolution`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_02485

/-! ### 1. Bus Legs, Preorder, and Total Order on Problem Instances -/

/-- A bus leg representing a scheduled trip of a vehicle `tour` departing `startPos` at `startTime`
and arriving at `endPos` at `endTime`. -/
@[ext]
structure BusLeg where
  /-- Identifier of the vehicle performing the trip. -/
  tour : ℕ
  /-- Departure position identifier. -/
  startPos : ℕ
  /-- Arrival position identifier. -/
  endPos : ℕ
  /-- Departure time in minutes. -/
  startTime : ℝ
  /-- Arrival time in minutes. -/
  endTime : ℝ

namespace BusLeg

/-- Driving duration `endTime - startTime` of a bus leg. -/
def duration (l : BusLeg) : ℝ := l.endTime - l.startTime

theorem duration_def (l : BusLeg) : l.duration = l.endTime - l.startTime := rfl

@[simp, grind =]
theorem duration_apply (tour startPos endPos : ℕ) (startTime endTime : ℝ) :
    duration ⟨tour, startPos, endPos, startTime, endTime⟩ = endTime - startTime := rfl

/-- Lexicographic order relation on bus legs ordering by `startTime` with `tour` as tie-breaker. -/
def le (l₁ l₂ : BusLeg) : Prop :=
  l₁.startTime < l₂.startTime ∨ (l₁.startTime = l₂.startTime ∧ l₁.tour ≤ l₂.tour)

/-- Strict lexicographic order relation on bus legs ordering by `startTime` with `tour` as
tie-breaker. -/
def lt (l₁ l₂ : BusLeg) : Prop :=
  l₁.startTime < l₂.startTime ∨ (l₁.startTime = l₂.startTime ∧ l₁.tour < l₂.tour)

theorem le_def (l₁ l₂ : BusLeg) :
    l₁.le l₂ ↔ l₁.startTime < l₂.startTime ∨ (l₁.startTime = l₂.startTime ∧ l₁.tour ≤ l₂.tour) :=
  Iff.rfl

theorem lt_def (l₁ l₂ : BusLeg) :
    l₁.lt l₂ ↔ l₁.startTime < l₂.startTime ∨ (l₁.startTime = l₂.startTime ∧ l₁.tour < l₂.tour) :=
  Iff.rfl

protected theorem le_refl (l : BusLeg) : l.le l := Or.inr ⟨rfl, Nat.le_refl _⟩

protected theorem le_trans {l₁ l₂ l₃ : BusLeg} (h₁₂ : l₁.le l₂) (h₂₃ : l₂.le l₃) : l₁.le l₃ := by
  rcases h₁₂ with h₁ | ⟨h₁, ht₁⟩ <;> rcases h₂₃ with h₂ | ⟨h₂, ht₂⟩
  · exact Or.inl (lt_trans h₁ h₂)
  · exact Or.inl (h₂ ▸ h₁)
  · exact Or.inl (h₁.symm ▸ h₂)
  · exact Or.inr ⟨h₁.trans h₂, le_trans ht₁ ht₂⟩

theorem le_total (l₁ l₂ : BusLeg) : l₁.le l₂ ∨ l₂.le l₁ := by
  rcases lt_trichotomy l₁.startTime l₂.startTime with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases Nat.le_total l₁.tour l₂.tour with ht | ht
    · exact Or.inl (Or.inr ⟨h, ht⟩)
    · exact Or.inr (Or.inr ⟨h.symm, ht⟩)
  · exact Or.inr (Or.inl h)

theorem lt_iff_le_not_le (l₁ l₂ : BusLeg) : l₁.lt l₂ ↔ l₁.le l₂ ∧ ¬ l₂.le l₁ := by
  simp only [le_def, lt_def]
  constructor
  · rintro (h | ⟨h, ht⟩)
    · exact ⟨Or.inl h, by rintro (h' | ⟨h', _⟩) <;> linarith⟩
    · refine ⟨Or.inr ⟨h, Nat.le_of_lt ht⟩, ?_⟩
      rintro (h' | ⟨_, ht'⟩)
      · linarith
      · omega
  · rintro ⟨h₁ | ⟨h₁, ht₁⟩, hn⟩
    · exact Or.inl h₁
    · refine Or.inr ⟨h₁, ?_⟩
      have hnot : ¬ l₂.tour ≤ l₁.tour := fun ht₂ => hn (Or.inr ⟨h₁.symm, ht₂⟩)
      omega

instance instPreorder : Preorder BusLeg where
  le := BusLeg.le
  lt := BusLeg.lt
  le_refl := by exact BusLeg.le_refl
  le_trans := by intro _ _ _; exact BusLeg.le_trans
  lt_iff_le_not_ge := by exact BusLeg.lt_iff_le_not_le

theorem le_iff (l₁ l₂ : BusLeg) : l₁ ≤ l₂ ↔ BusLeg.le l₁ l₂ := Iff.rfl
theorem lt_iff (l₁ l₂ : BusLeg) : l₁ < l₂ ↔ BusLeg.lt l₁ l₂ := Iff.rfl

/-- Antisymmetry of `BusLeg.le` between two legs whenever `(startTime, tour)` uniquely identifies
them. -/
theorem le_antisymm_of_start_tour_eq {l₁ l₂ : BusLeg}
    (hinj : l₁.startTime = l₂.startTime → l₁.tour = l₂.tour → l₁ = l₂)
    (h₁₂ : l₁ ≤ l₂) (h₂₁ : l₂ ≤ l₁) : l₁ = l₂ := by
  rcases h₁₂ with h₁ | ⟨h₁, ht₁⟩ <;> rcases h₂₁ with h₂ | ⟨h₂, ht₂⟩
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exact hinj h₁ (Nat.le_antisymm ht₁ ht₂)

/-- On any set `S` of bus legs on which `l ↦ (l.startTime, l.tour)` is injective, the relation
`BusLeg.le` is antisymmetric and induces a `LinearOrder`. -/
@[instance_reducible]
noncomputable def linearOrderOfStartTourInj (S : Set BusLeg)
    (hinj : S.InjOn (fun l => (l.startTime, l.tour))) : LinearOrder S where
  le a b := BusLeg.le a.1 b.1
  lt a b := BusLeg.lt a.1 b.1
  le_refl := by intro a; exact BusLeg.le_refl a.1
  le_trans := by intro _ _ _; exact BusLeg.le_trans
  lt_iff_le_not_ge := by intro a b; exact BusLeg.lt_iff_le_not_le a.1 b.1
  le_antisymm := by
    intro a b h₁ h₂
    exact Subtype.ext <|
      le_antisymm_of_start_tour_eq (fun hs ht => hinj a.2 b.2 (Prod.ext hs ht)) h₁ h₂
  le_total := by intro a b; exact BusLeg.le_total a.1 b.1
  toDecidableLE := Classical.decRel _

end BusLeg

/-- Input data for an instance of the Bus Driver Scheduling Problem: a finite set of positions,
a non-negative transfer time matrix `dist`, non-negative shift sign-on and sign-off work durations
`startWork` and `endWork`, and a finite set of positive-duration bus legs whose open time intervals
are pairwise disjoint along every vehicle tour. -/
@[ext]
structure BDSPInstance where
  /-- Finite set of stop/depot positions. -/
  positions : Finset ℕ
  /-- Transfer/deadhead time matrix between positions when not actively driving a bus. -/
  dist : ℕ → ℕ → ℝ
  /-- Sign-on working time required to start a shift at a given position. -/
  startWork : ℕ → ℝ
  /-- Sign-off working time required to end a shift at a given position. -/
  endWork : ℕ → ℝ
  /-- Finite set of bus legs to be partitioned into driver shifts. -/
  legs : Finset BusLeg
  /-- Every leg's departure position belongs to `positions`. -/
  startPos_mem : ∀ l ∈ legs, l.startPos ∈ positions
  /-- Every leg's arrival position belongs to `positions`. -/
  endPos_mem : ∀ l ∈ legs, l.endPos ∈ positions
  /-- Every leg has strictly positive duration (`startTime < endTime`). -/
  startTime_lt_endTime : ∀ l ∈ legs, l.startTime < l.endTime
  /-- Distinct legs assigned to the same vehicle tour have disjoint open time intervals. -/
  same_tour_disjoint :
    ∀ l₁ ∈ legs, ∀ l₂ ∈ legs, l₁ ≠ l₂ → l₁.tour = l₂.tour →
      Disjoint (Set.Ioo l₁.startTime l₁.endTime) (Set.Ioo l₂.startTime l₂.endTime)
  /-- Starting work duration at each valid position is non-negative. -/
  startWork_nonneg : ∀ p ∈ positions, 0 ≤ startWork p
  /-- Ending work duration at each valid position is non-negative. -/
  endWork_nonneg : ∀ p ∈ positions, 0 ≤ endWork p
  /-- Transfer times between valid positions are non-negative. -/
  dist_nonneg : ∀ p ∈ positions, ∀ q ∈ positions, 0 ≤ dist p q

namespace BDSPInstance

/-- In any `BDSPInstance`, no two distinct bus legs in `I.legs` can share both `startTime` and
`tour`, because their open intervals `(startTime, endTime)` intersect around their common
`startTime`. -/
theorem startTime_tour_injective (I : BDSPInstance) {l₁ l₂ : BusLeg}
    (hl₁ : l₁ ∈ I.legs) (hl₂ : l₂ ∈ I.legs)
    (hs : l₁.startTime = l₂.startTime) (ht : l₁.tour = l₂.tour) : l₁ = l₂ := by
  by_contra hne
  have hdisj := I.same_tour_disjoint l₁ hl₁ l₂ hl₂ hne ht
  have hd₁ := I.startTime_lt_endTime l₁ hl₁
  have hd₂ := I.startTime_lt_endTime l₂ hl₂
  let m := (l₁.startTime + min l₁.endTime l₂.endTime) / 2
  have hmin : l₁.startTime < min l₁.endTime l₂.endTime := lt_min hd₁ (hs ▸ hd₂)
  have hm₁ : m ∈ Set.Ioo l₁.startTime l₁.endTime :=
    ⟨by dsimp [m]; linarith, by have := min_le_left l₁.endTime l₂.endTime; dsimp [m]; linarith⟩
  have hm₂ : m ∈ Set.Ioo l₂.startTime l₂.endTime :=
    ⟨by dsimp [m]; linarith, by have := min_le_right l₁.endTime l₂.endTime; dsimp [m]; linarith⟩
  exact Set.disjoint_left.mp hdisj hm₁ hm₂

/-- Duration of every leg in a `BDSPInstance` is strictly positive. -/
theorem duration_pos (I : BDSPInstance) {l : BusLeg} (hl : l ∈ I.legs) : 0 < l.duration :=
  sub_pos.mpr (I.startTime_lt_endTime l hl)

end BDSPInstance

/-- Type alias for the subtype `{l : BusLeg // l ∈ I.legs}` of bus legs belonging to `I`. -/
abbrev LegOf (I : BDSPInstance) : Type := I.legs

/-- Canonical linear order on the bus legs `I.legs` of a `BDSPInstance`, ordered by `startTime`
with `tour` as tie-breaker. -/
noncomputable instance instLinearOrderLegs (I : BDSPInstance) : LinearOrder I.legs :=
  BusLeg.linearOrderOfStartTourInj (I.legs : Set BusLeg) fun _ hl₁ _ hl₂ h =>
    I.startTime_tour_injective hl₁ hl₂ (congrArg Prod.fst h) (congrArg Prod.snd h)

@[simp, grind =]
theorem legs_le_iff (I : BDSPInstance) (l₁ l₂ : I.legs) : l₁ ≤ l₂ ↔ BusLeg.le l₁.1 l₂.1 := Iff.rfl

@[simp, grind =]
theorem legs_lt_iff (I : BDSPInstance) (l₁ l₂ : I.legs) : l₁ < l₂ ↔ BusLeg.lt l₁.1 l₂.1 := Iff.rfl

theorem startTime_le_of_le {I : BDSPInstance} {l₁ l₂ : I.legs} (h : l₁ ≤ l₂) :
    l₁.1.startTime ≤ l₂.1.startTime := by
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-! ### 2. Chronologically Ordered Shifts, Consecutive Pairs, and Chaining -/

/-- Chronologically sorted list of bus legs assigned to a shift `s : Finset I.legs`. -/
noncomputable def shiftLegList (I : BDSPInstance) (s : Finset I.legs) : List I.legs :=
  s.sort (· ≤ ·)

theorem shiftLegList_def (I : BDSPInstance) (s : Finset I.legs) :
    shiftLegList I s = s.sort (· ≤ ·) := rfl

@[simp] theorem shiftLegList_empty (I : BDSPInstance) : shiftLegList I ∅ = [] := by
  simp [shiftLegList]

@[simp] theorem shiftLegList_singleton (I : BDSPInstance) (l : I.legs) :
    shiftLegList I {l} = [l] := by simp [shiftLegList]

@[simp] theorem shiftLegList_nodup (I : BDSPInstance) (s : Finset I.legs) :
    (shiftLegList I s).Nodup := s.sort_nodup (· ≤ ·)

@[simp, grind =] theorem mem_shiftLegList_iff (I : BDSPInstance) (s : Finset I.legs) (l : I.legs) :
    l ∈ shiftLegList I s ↔ l ∈ s := s.mem_sort (· ≤ ·)

theorem shiftLegList_pairwise_lt (I : BDSPInstance) (s : Finset I.legs) :
    (shiftLegList I s).Pairwise (· < ·) := s.sortedLT_sort.pairwise

@[simp] theorem length_shiftLegList (I : BDSPInstance) (s : Finset I.legs) :
    (shiftLegList I s).length = s.card := s.length_sort (· ≤ ·)

@[simp] theorem shiftLegList_eq_nil_iff (I : BDSPInstance) (s : Finset I.legs) :
    shiftLegList I s = [] ↔ s = ∅ := by
  rw [← List.length_eq_zero_iff, length_shiftLegList, Finset.card_eq_zero]

theorem shiftLegList_nonempty_iff (I : BDSPInstance) (s : Finset I.legs) :
    shiftLegList I s ≠ [] ↔ s.Nonempty := by
  rw [ne_eq, shiftLegList_eq_nil_iff, Finset.nonempty_iff_ne_empty]

/-- List of consecutive pairs `(l₁, l₂)` of bus legs in `shiftLegList I s`. -/
noncomputable def shiftConsecPairs (I : BDSPInstance) (s : Finset I.legs) :
    List (I.legs × I.legs) :=
  (shiftLegList I s).zip (shiftLegList I s).tail

theorem shiftConsecPairs_def (I : BDSPInstance) (s : Finset I.legs) :
    shiftConsecPairs I s = (shiftLegList I s).zip (shiftLegList I s).tail := rfl

@[simp] theorem shiftConsecPairs_empty (I : BDSPInstance) : shiftConsecPairs I ∅ = [] := by
  simp [shiftConsecPairs]

@[simp] theorem shiftConsecPairs_singleton (I : BDSPInstance) (l : I.legs) :
    shiftConsecPairs I {l} = [] := by simp [shiftConsecPairs]

/-- Two legs `l₁, l₂` are consecutive in a shift `s` if `(l₁, l₂)` occurs as an adjacent pair in
`shiftLegList I s`. -/
def AreConsecutiveInShift (I : BDSPInstance) (s : Finset I.legs) (l₁ l₂ : I.legs) : Prop :=
  (l₁, l₂) ∈ shiftConsecPairs I s

theorem areConsecutiveInShift_def (I : BDSPInstance) (s : Finset I.legs) (l₁ l₂ : I.legs) :
    AreConsecutiveInShift I s l₁ l₂ ↔ (l₁, l₂) ∈ shiftConsecPairs I s := Iff.rfl

private theorem mem_zip_tail_iff_of_pairwise_lt {α : Type*} [LinearOrder α]
    {xs : List α} (hpw : xs.Pairwise (· < ·)) (a b : α) :
    (a, b) ∈ xs.zip xs.tail ↔
      a ∈ xs ∧ b ∈ xs ∧ a < b ∧ ∀ c ∈ xs, ¬ (a < c ∧ c < b) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.tail_cons, List.zip_nil_right, List.not_mem_nil, List.mem_singleton,
        false_iff]
      rintro ⟨rfl, rfl, hlt, _⟩
      exact lt_irrefl _ hlt
    | cons y tail =>
      obtain ⟨hx_lt, hpw'⟩ := List.pairwise_cons.mp hpw
      have hxy : x < y := hx_lt y (by simp)
      have hy_lt : ∀ z ∈ tail, y < z := (List.pairwise_cons.mp hpw').1
      have ih' : (a, b) ∈ (y :: tail).zip tail ↔
          a ∈ y :: tail ∧ b ∈ y :: tail ∧ a < b ∧ ∀ c ∈ y :: tail, ¬ (a < c ∧ c < b) := ih hpw'
      rw [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, ih']
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨ha, hb, hab, hno⟩)
        · refine ⟨by simp, by simp, hxy, fun c hc ⟨h₁, h₂⟩ => ?_⟩
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact lt_irrefl _ h₁
          · rcases List.mem_cons.mp hc' with rfl | hc''
            · exact lt_irrefl _ h₂
            · exact lt_asymm h₂ (hy_lt c hc'')
        · refine ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, hab, fun c hc h => ?_⟩
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact lt_asymm h.1 (hx_lt a ha)
          · exact hno c hc' h
      · rintro ⟨ha, hb, hab, hno⟩
        rcases List.mem_cons.mp ha with rfl | ha'
        · rcases List.mem_cons.mp hb with rfl | hb'
          · exact absurd hab (lt_irrefl _)
          · rcases List.mem_cons.mp hb' with rfl | hb''
            · exact Or.inl ⟨rfl, rfl⟩
            · exact absurd ⟨hxy, hy_lt b hb''⟩ (hno y (by simp))
        · rcases List.mem_cons.mp hb with rfl | hb'
          · exact absurd (hx_lt a ha') (lt_asymm hab)
          · exact Or.inr ⟨ha', hb', hab, fun c hc => hno c (List.mem_cons_of_mem _ hc)⟩

/-- Order-theoretic characterization of consecutive bus legs in a shift: `(l₁, l₂)` are consecutive
in `s` if and only if both belong to `s`, `l₁ < l₂`, and no leg of `s` lies strictly between them
under the instance's total order. -/
theorem areConsecutiveInShift_iff (I : BDSPInstance) (s : Finset I.legs) (l₁ l₂ : I.legs) :
    AreConsecutiveInShift I s l₁ l₂ ↔
      l₁ ∈ s ∧ l₂ ∈ s ∧ l₁ < l₂ ∧ ∀ l ∈ s, ¬ (l₁ < l ∧ l < l₂) := by
  rw [AreConsecutiveInShift, shiftConsecPairs,
    mem_zip_tail_iff_of_pairwise_lt (shiftLegList_pairwise_lt I s)]
  simp only [mem_shiftLegList_iff]

/-- Pairwise chaining compatibility between two consecutive legs `l₁` and `l₂`: `l₂` starts no
earlier than `l₁` ends, and if a tour change or position transfer occurs then `l₂` starts at least
`I.dist l₁.endPos l₂.startPos` after `l₁` ends. -/
def CanChainLegs (I : BDSPInstance) (l₁ l₂ : BusLeg) : Prop :=
  l₁.endTime ≤ l₂.startTime ∧
    ((l₁.tour ≠ l₂.tour ∨ l₁.endPos ≠ l₂.startPos) →
      l₁.endTime + I.dist l₁.endPos l₂.startPos ≤ l₂.startTime)

theorem canChainLegs_def (I : BDSPInstance) (l₁ l₂ : BusLeg) :
    CanChainLegs I l₁ l₂ ↔
      l₁.endTime ≤ l₂.startTime ∧
        ((l₁.tour ≠ l₂.tour ∨ l₁.endPos ≠ l₂.startPos) →
          l₁.endTime + I.dist l₁.endPos l₂.startPos ≤ l₂.startTime) := Iff.rfl

private theorem list_endTime_le_startTime_of_zip_tail {I : BDSPInstance} :
    ∀ {xs : List I.legs},
      (∀ p ∈ xs.zip xs.tail, p.1.1.endTime ≤ p.2.1.startTime) →
      xs.Pairwise (fun a b => a.1.endTime ≤ b.1.startTime)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, h => by
    have hxy : x.1.endTime ≤ y.1.startTime := h (x, y) (by simp)
    have hrest : ∀ p ∈ (y :: rest).zip (y :: rest).tail, p.1.1.endTime ≤ p.2.1.startTime :=
      fun p hp => h p (List.mem_cons_of_mem _ hp)
    have ih := list_endTime_le_startTime_of_zip_tail hrest
    refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih⟩
    rcases List.mem_cons.mp hz with rfl | hzr
    · exact hxy
    · linarith [I.startTime_lt_endTime y.1 y.2, (List.pairwise_cons.mp ih).1 z hzr]

private theorem disjoint_Ioo_of_le {a₁ a₂ b₁ b₂ : ℝ} (h : a₂ ≤ b₁) :
    Disjoint (Set.Ioo a₁ a₂) (Set.Ioo b₁ b₂) :=
  Set.disjoint_left.mpr fun _ hx hy => by linarith [hx.2, hy.1]

/-- In a shift whose consecutive leg pairs satisfy `CanChainLegs`, any two legs `a < b` in `s`
satisfy `a.endTime ≤ b.startTime`. -/
theorem endTime_le_startTime_of_lt_of_chain {I : BDSPInstance} {s : Finset I.legs}
    (hchain : ∀ p ∈ shiftConsecPairs I s, CanChainLegs I p.1.1 p.2.1)
    {a b : I.legs} (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) :
    a.1.endTime ≤ b.1.startTime := by
  have hpw := list_endTime_le_startTime_of_zip_tail (xs := shiftLegList I s)
    fun p hp => (hchain p hp).1
  have hpw_lt := shiftLegList_pairwise_lt I s
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((mem_shiftLegList_iff I s a).mpr ha)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((mem_shiftLegList_iff I s b).mpr hb)
  have hij : i < j := by
    by_contra hnot
    rcases Nat.eq_or_lt_of_not_lt hnot with rfl | hji
    · exact lt_irrefl _ hab
    · exact lt_asymm hab (List.pairwise_iff_getElem.mp hpw_lt j i hj hi hji)
  exact List.pairwise_iff_getElem.mp hpw i j hi hj hij

/-- In a shift whose consecutive leg pairs satisfy `CanChainLegs`, all distinct legs in `s` have
pairwise disjoint open time intervals `(startTime, endTime)`. -/
theorem disjoint_open_intervals_of_chain {I : BDSPInstance} {s : Finset I.legs}
    (hchain : ∀ p ∈ shiftConsecPairs I s, CanChainLegs I p.1.1 p.2.1)
    {a b : I.legs} (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) :
    Disjoint (Set.Ioo a.1.startTime a.1.endTime) (Set.Ioo b.1.startTime b.1.endTime) := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact disjoint_Ioo_of_le (endTime_le_startTime_of_lt_of_chain hchain ha hb hab)
  · exact (disjoint_Ioo_of_le (endTime_le_startTime_of_lt_of_chain hchain hb ha hba)).symm

/-! ### 3. Inter-Leg Transition Quantities and Window-Trimmed Rest -/

/-- Elapsed time gap `l₂.startTime - l₁.endTime` between two consecutive legs. -/
def legGap (l₁ l₂ : BusLeg) : ℝ := l₂.startTime - l₁.endTime

theorem legGap_def (l₁ l₂ : BusLeg) : legGap l₁ l₂ = l₂.startTime - l₁.endTime := rfl

@[simp, grind =] theorem legGap_apply (l₁ l₂ : BusLeg) : legGap l₁ l₂ = l₂.startTime - l₁.endTime :=
  rfl

/-- Passive ride time `dist(l₁.endPos, l₂.startPos)` incurred when `l₁.endPos ≠ l₂.startPos`, and
`0` when remaining at the same position. -/
def legPassiveRide (I : BDSPInstance) (l₁ l₂ : BusLeg) : ℝ :=
  if l₁.endPos ≠ l₂.startPos then I.dist l₁.endPos l₂.startPos else 0

theorem legPassiveRide_def (I : BDSPInstance) (l₁ l₂ : BusLeg) :
    legPassiveRide I l₁ l₂ =
      if l₁.endPos ≠ l₂.startPos then I.dist l₁.endPos l₂.startPos else 0 := rfl

@[simp] theorem legPassiveRide_same_pos (I : BDSPInstance) {l₁ l₂ : BusLeg}
    (h : l₁.endPos = l₂.startPos) : legPassiveRide I l₁ l₂ = 0 := by simp [legPassiveRide, h]

theorem legPassiveRide_nonneg (I : BDSPInstance) {l₁ l₂ : BusLeg}
    (hl₁ : l₁ ∈ I.legs) (hl₂ : l₂ ∈ I.legs) :
    0 ≤ legPassiveRide I l₁ l₂ := by
  unfold legPassiveRide
  split_ifs with h
  · exact I.dist_nonneg _ (I.endPos_mem l₁ hl₁) _ (I.startPos_mem l₂ hl₂)
  · exact le_rfl

theorem legPassiveRide_le_legGap {I : BDSPInstance} {l₁ l₂ : BusLeg}
    (hchain : CanChainLegs I l₁ l₂) :
    legPassiveRide I l₁ l₂ ≤ legGap l₁ l₂ := by
  unfold legPassiveRide legGap
  split_ifs with hpos
  · linarith [hchain.2 (Or.inr hpos)]
  · linarith [hchain.1]

/-- Indicator (`1` or `0`) of whether a driver changes vehicle tour between `l₁` and `l₂`. -/
def legTourChange (l₁ l₂ : BusLeg) : ℝ := if l₁.tour ≠ l₂.tour then 1 else 0

theorem legTourChange_def (l₁ l₂ : BusLeg) :
    legTourChange l₁ l₂ = if l₁.tour ≠ l₂.tour then 1 else 0 := rfl

@[simp] theorem legTourChange_same_tour {l₁ l₂ : BusLeg} (h : l₁.tour = l₂.tour) :
    legTourChange l₁ l₂ = 0 := by simp [legTourChange, h]

theorem legTourChange_nonneg (l₁ l₂ : BusLeg) : 0 ≤ legTourChange l₁ l₂ := by
  unfold legTourChange; split_ifs <;> norm_num

/-- Predicate stating that the post-transfer idle time `legGap l₁ l₂ - legPassiveRide I l₁ l₂` is at
least `180` minutes (3 hours), constituting an unpaid shift split. -/
def IsLegSplit (I : BDSPInstance) (l₁ l₂ : BusLeg) : Prop :=
  180 ≤ legGap l₁ l₂ - legPassiveRide I l₁ l₂

theorem isLegSplit_def (I : BDSPInstance) (l₁ l₂ : BusLeg) :
    IsLegSplit I l₁ l₂ ↔ 180 ≤ legGap l₁ l₂ - legPassiveRide I l₁ l₂ := Iff.rfl

/-- Real-valued indicator (`1` or `0`) of a shift split between `l₁` and `l₂`. -/
noncomputable def legSplitInd (I : BDSPInstance) (l₁ l₂ : BusLeg) : ℝ :=
  by classical exact if IsLegSplit I l₁ l₂ then 1 else 0

theorem legSplitInd_def (I : BDSPInstance) (l₁ l₂ : BusLeg) :
    legSplitInd I l₁ l₂ = by classical exact if IsLegSplit I l₁ l₂ then 1 else 0 := rfl

theorem legSplitInd_nonneg (I : BDSPInstance) (l₁ l₂ : BusLeg) : 0 ≤ legSplitInd I l₁ l₂ := by
  classical
  unfold legSplitInd; split_ifs <;> norm_num

/-- Unpaid idle duration `legGap - legPassiveRide` on a shift-split transition (`0` otherwise). -/
noncomputable def legSplitDuration (I : BDSPInstance) (l₁ l₂ : BusLeg) : ℝ :=
  by classical exact if IsLegSplit I l₁ l₂ then legGap l₁ l₂ - legPassiveRide I l₁ l₂ else 0

/-- Remaining non-split idle time between `l₁` and `l₂`: `0` if a shift split occurs, and
`legGap l₁ l₂ - legPassiveRide I l₁ l₂` otherwise. -/
noncomputable def legRemain (I : BDSPInstance) (l₁ l₂ : BusLeg) : ℝ :=
  by classical exact if IsLegSplit I l₁ l₂ then 0 else legGap l₁ l₂ - legPassiveRide I l₁ l₂

theorem legRemain_def (I : BDSPInstance) (l₁ l₂ : BusLeg) :
    legRemain I l₁ l₂ =
      by classical exact if IsLegSplit I l₁ l₂ then 0 else legGap l₁ l₂ - legPassiveRide I l₁ l₂ :=
  rfl

theorem legRemain_nonneg {I : BDSPInstance} {l₁ l₂ : BusLeg} (hchain : CanChainLegs I l₁ l₂) :
    0 ≤ legRemain I l₁ l₂ := by
  classical
  unfold legRemain
  split_ifs
  · exact le_rfl
  · linarith [legPassiveRide_le_legGap hchain]

/-- Potential rest-break time between `l₁` and `l₂`: `legRemain I l₁ l₂` when at least `15`
minutes, and `0` otherwise. -/
noncomputable def legRest (I : BDSPInstance) (l₁ l₂ : BusLeg) : ℝ :=
  by classical exact if 15 ≤ legRemain I l₁ l₂ then legRemain I l₁ l₂ else 0

theorem legRest_def (I : BDSPInstance) (l₁ l₂ : BusLeg) :
    legRest I l₁ l₂ =
      by classical exact if 15 ≤ legRemain I l₁ l₂ then legRemain I l₁ l₂ else 0 := rfl

theorem legRest_nonneg (I : BDSPInstance) (l₁ l₂ : BusLeg) : 0 ≤ legRest I l₁ l₂ := by
  classical
  unfold legRest
  split_ifs with h
  · linarith
  · exact le_rfl

/-- Trimmed rest duration obtained by removing any portion of `[end_i, end_i + rest_ij]` that
intersects the initial `window` minutes of shift span (measured via `spanAtEnd_i`) or the final
`window` minutes before `shiftRefEnd`. Setting `window = 120` gives the unpaid-rest trimming
formula, and `window = 180` gives the centered-break trimming formula. -/
def windowTrimmedRest (window spanAtEnd_i end_i rest_ij shiftRefEnd : ℝ) : ℝ :=
  rest_ij - max (window - spanAtEnd_i) 0 - max (end_i + rest_ij - (shiftRefEnd - window)) 0

theorem windowTrimmedRest_def (window spanAtEnd_i end_i rest_ij shiftRefEnd : ℝ) :
    windowTrimmedRest window spanAtEnd_i end_i rest_ij shiftRefEnd =
      rest_ij - max (window - spanAtEnd_i) 0 -
        max (end_i + rest_ij - (shiftRefEnd - window)) 0 := rfl

/-- Exact interval-intersection identity for `windowTrimmedRest`: when `spanAtEnd_i =
end_i - shiftStart`, the trimmed rest equals the signed overlap length
`min (end_i + rest_ij) (shiftRefEnd - window) - max end_i (shiftStart + window)` between the rest
interval `[end_i, end_i + rest_ij]` and the interior window
`[shiftStart + window, shiftRefEnd - window]`. -/
theorem windowTrimmedRest_eq_min_sub_max (shiftStart window end_i rest_ij shiftRefEnd : ℝ) :
    windowTrimmedRest window (end_i - shiftStart) end_i rest_ij shiftRefEnd =
      min (end_i + rest_ij) (shiftRefEnd - window) - max end_i (shiftStart + window) := by
  unfold windowTrimmedRest
  rcases le_total (window - (end_i - shiftStart)) 0 with h₁ | h₁ <;>
    rcases le_total (end_i + rest_ij - (shiftRefEnd - window)) 0 with h₂ | h₂
  · rw [max_eq_right h₁, max_eq_right h₂, min_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_right h₁, max_eq_left h₂, min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left h₁, max_eq_right h₂, min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_left h₁, max_eq_left h₂, min_eq_right (by linarith), max_eq_right (by linarith)]
    ring

/-! ### 4. Regulatory Constants and Shift-Level Time Measures -/

/-- Maximum permitted total shift span: 14 hours (`840` minutes). -/
@[simp] def maxSpan : ℝ := 840
/-- Maximum permitted total driving time in a shift: 9 hours (`540` minutes). -/
@[simp] def maxDrive : ℝ := 540
/-- Maximum permitted continuous driving block without a qualifying driving break: 4 hours
(`240` minutes). -/
@[simp] def maxDriveBlock : ℝ := 240
/-- Maximum permitted working time in a shift: 10 hours (`600` minutes). -/
@[simp] def maxWork : ℝ := 600
/-- Minimum guaranteed paid working time per shift: 6.5 hours (`390` minutes). -/
@[simp] def minPaidWork : ℝ := 390
/-- First working-time threshold requiring a 30-minute rest break: 6 hours (`360` minutes). -/
@[simp] def restThreshold1 : ℝ := 360
/-- Second working-time threshold requiring 45 minutes of total rest: 9 hours (`540` minutes). -/
@[simp] def restThreshold2 : ℝ := 540

/-- Chronologically first bus leg of a nonempty shift `s`, i.e., `s.min' hs`. -/
noncomputable def shiftFirstLeg (I : BDSPInstance) (s : Finset I.legs) (hs : s.Nonempty) : I.legs :=
  s.min' hs

/-- Chronologically last bus leg of a nonempty shift `s`, i.e., `s.max' hs`. -/
noncomputable def shiftLastLeg (I : BDSPInstance) (s : Finset I.legs) (hs : s.Nonempty) : I.legs :=
  s.max' hs

/-- Sign-on start of work for a shift `s`: `first.startTime - I.startWork first.startPos` when `s`
is nonempty, and `0` on the empty set. -/
noncomputable def shiftStartTime (I : BDSPInstance) (s : Finset I.legs) : ℝ :=
  if hs : s.Nonempty then
    let first := (shiftFirstLeg I s hs).1
    first.startTime - I.startWork first.startPos
  else 0

/-- Arrival time `last.endTime` of the chronologically final bus leg of `s` (`0` if `s = ∅`),
serving as the shift-end reference timestamp in the extended pricing network. -/
noncomputable def shiftLastLegEnd (I : BDSPInstance) (s : Finset I.legs) : ℝ :=
  if hs : s.Nonempty then (shiftLastLeg I s hs).1.endTime else 0

/-- Sign-off end of work for a shift `s`: `last.endTime + I.endWork last.endPos` when `s` is
nonempty, and `0` on the empty set. -/
noncomputable def shiftEndTime (I : BDSPInstance) (s : Finset I.legs) : ℝ :=
  if hs : s.Nonempty then
    let last := (shiftLastLeg I s hs).1
    last.endTime + I.endWork last.endPos
  else 0

@[simp] theorem shiftStartTime_empty (I : BDSPInstance) : shiftStartTime I ∅ = 0 := by
  simp [shiftStartTime]

@[simp] theorem shiftLastLegEnd_empty (I : BDSPInstance) : shiftLastLegEnd I ∅ = 0 := by
  simp [shiftLastLegEnd]

@[simp] theorem shiftEndTime_empty (I : BDSPInstance) : shiftEndTime I ∅ = 0 := by
  simp [shiftEndTime]

/-- Total driving time `D_s = ∑ l ∈ s, l.duration` of a shift `s`. -/
def shiftDriveTime (I : BDSPInstance) (s : Finset I.legs) : ℝ :=
  ∑ l ∈ s, l.1.duration

theorem shiftDriveTime_def (I : BDSPInstance) (s : Finset I.legs) :
    shiftDriveTime I s = ∑ l ∈ s, l.1.duration := rfl

@[simp] theorem shiftDriveTime_empty (I : BDSPInstance) : shiftDriveTime I ∅ = 0 := by
  simp [shiftDriveTime]

@[simp] theorem shiftDriveTime_singleton (I : BDSPInstance) (l : I.legs) :
    shiftDriveTime I {l} = l.1.duration := by simp [shiftDriveTime]

/-- Total shift span `T_s` from sign-on start of work until sign-off end of work (`0` on `∅`). -/
noncomputable def shiftSpan (I : BDSPInstance) (s : Finset I.legs) : ℝ :=
  if hs : s.Nonempty then
    let first := (shiftFirstLeg I s hs).1
    let last := (shiftLastLeg I s hs).1
    I.startWork first.startPos + (last.endTime - first.startTime) + I.endWork last.endPos
  else 0

theorem shiftSpan_def (I : BDSPInstance) (s : Finset I.legs) :
    shiftSpan I s =
      if hs : s.Nonempty then
        let first := (shiftFirstLeg I s hs).1
        let last := (shiftLastLeg I s hs).1
        I.startWork first.startPos + (last.endTime - first.startTime) + I.endWork last.endPos
      else 0 := rfl

@[simp] theorem shiftSpan_empty (I : BDSPInstance) : shiftSpan I ∅ = 0 := by simp [shiftSpan]

theorem shiftSpan_eq_endTime_sub_startTime (I : BDSPInstance) {s : Finset I.legs}
    (hs : s.Nonempty) :
    shiftSpan I s = shiftEndTime I s - shiftStartTime I s := by
  rw [shiftSpan, shiftEndTime, shiftStartTime, dite_eq_left hs, dite_eq_left hs, dite_eq_left hs]
  ring

@[simp] theorem shiftSpan_singleton (I : BDSPInstance) (l : I.legs) :
    shiftSpan I {l} =
      I.startWork l.1.startPos + l.1.duration + I.endWork l.1.endPos := by
  have hs : ({l} : Finset I.legs).Nonempty := Finset.singleton_nonempty l
  rw [shiftSpan, dite_eq_left hs]
  simp [shiftFirstLeg, shiftLastLeg, BusLeg.duration]

private theorem list_telescope_legs {I : BDSPInstance} :
    ∀ (x : I.legs) (xs : List I.legs),
      ((x :: xs).getLast (List.cons_ne_nil x xs)).1.endTime - x.1.startTime =
        ((x :: xs).map (fun l : I.legs => l.1.duration)).sum +
          (((x :: xs).zip xs).map (fun p : I.legs × I.legs => legGap p.1.1 p.2.1)).sum
  | x, [] => by simp [BusLeg.duration]
  | x, y :: rest => by
    have ih := list_telescope_legs y rest
    have hlast : (x :: y :: rest).getLast (List.cons_ne_nil _ _) =
        (y :: rest).getLast (List.cons_ne_nil _ _) := rfl
    rw [hlast]
    simp only [List.map_cons, List.sum_cons, List.zip_cons_cons, BusLeg.duration, legGap] at ih ⊢
    linarith

private theorem head_shiftLegList_eq_first (I : BDSPInstance) {s : Finset I.legs}
    (hs : s.Nonempty) :
    (shiftLegList I s).head ((shiftLegList_nonempty_iff I s).mpr hs) = shiftFirstLeg I s hs := by
  rw [List.head_eq_getElem, shiftFirstLeg]
  exact Finset.min'_eq_sorted_zero.symm

private theorem getLast_shiftLegList_eq_last (I : BDSPInstance) {s : Finset I.legs}
    (hs : s.Nonempty) :
    (shiftLegList I s).getLast ((shiftLegList_nonempty_iff I s).mpr hs) =
      shiftLastLeg I s hs := by
  rw [List.getLast_eq_getElem, shiftLastLeg]
  exact Finset.max'_eq_sorted_last.symm

private theorem sum_map_shiftLegList (I : BDSPInstance) (s : Finset I.legs) (f : I.legs → ℝ) :
    ((shiftLegList I s).map f).sum = ∑ l ∈ s, f l := by
  have hnd := shiftLegList_nodup I s
  have hto : (shiftLegList I s).toFinset = s := s.sort_toFinset (· ≤ ·)
  conv_rhs => rw [← hto]
  exact (List.sum_toFinset f hnd).symm

/-- Telescoping decomposition of `shiftSpan I s` for any nonempty shift `s` into sign-on work,
total driving duration, inter-leg time gaps along `shiftConsecPairs I s`, and sign-off work. -/
theorem shiftSpan_eq_sum (I : BDSPInstance) {s : Finset I.legs} (hs : s.Nonempty) :
    shiftSpan I s =
      I.startWork (shiftFirstLeg I s hs).1.startPos +
        (∑ l ∈ s, l.1.duration) +
        ((shiftConsecPairs I s).map (fun p => legGap p.1.1 p.2.1)).sum +
        I.endWork (shiftLastLeg I s hs).1.endPos := by
  have hne := (shiftLegList_nonempty_iff I s).mpr hs
  have hfirst := head_shiftLegList_eq_first I hs
  have hlast := getLast_shiftLegList_eq_last I hs
  rw [shiftSpan, dite_eq_left hs, ← sum_map_shiftLegList I s (fun l => l.1.duration)]
  obtain ⟨x, xs, hlist⟩ := List.exists_cons_of_ne_nil hne
  have hx : x = shiftFirstLeg I s hs := by rw [← hfirst]; simp [hlist]
  have hxl : (x :: xs).getLast (List.cons_ne_nil x xs) = shiftLastLeg I s hs := by
    rw [← hlast]; simp [hlist]
  have htel := list_telescope_legs x xs
  rw [hxl, hx] at htel
  have hconsec : shiftConsecPairs I s = (x :: xs).zip xs := by simp [shiftConsecPairs, hlist]
  dsimp only
  rw [hconsec, hlist, hx]
  linarith [htel]

/-- Total passive ride time across all consecutive leg transitions in a shift `s`. -/
noncomputable def shiftPassiveRide (I : BDSPInstance) (s : Finset I.legs) : ℝ :=
  ((shiftConsecPairs I s).map (fun p => legPassiveRide I p.1.1 p.2.1)).sum

theorem shiftPassiveRide_def (I : BDSPInstance) (s : Finset I.legs) :
    shiftPassiveRide I s =
      ((shiftConsecPairs I s).map (fun p => legPassiveRide I p.1.1 p.2.1)).sum := rfl

/-- Total number of vehicle tour changes across consecutive leg transitions in a shift `s`. -/
noncomputable def shiftTourChanges (I : BDSPInstance) (s : Finset I.legs) : ℝ :=
  ((shiftConsecPairs I s).map (fun p => legTourChange p.1.1 p.2.1)).sum

theorem shiftTourChanges_def (I : BDSPInstance) (s : Finset I.legs) :
    shiftTourChanges I s =
      ((shiftConsecPairs I s).map (fun p => legTourChange p.1.1 p.2.1)).sum := rfl

/-- Total number of 3-hour shift splits across consecutive leg transitions in a shift `s`. -/
noncomputable def shiftSplits (I : BDSPInstance) (s : Finset I.legs) : ℝ :=
  ((shiftConsecPairs I s).map (fun p => legSplitInd I p.1.1 p.2.1)).sum

theorem shiftSplits_def (I : BDSPInstance) (s : Finset I.legs) :
    shiftSplits I s = ((shiftConsecPairs I s).map (fun p => legSplitInd I p.1.1 p.2.1)).sum := rfl

/-- Total eligible rest time `∑ legRest` across consecutive leg transitions in a shift `s`. -/
noncomputable def shiftTotalRest (I : BDSPInstance) (s : Finset I.legs) : ℝ :=
  ((shiftConsecPairs I s).map (fun p => legRest I p.1.1 p.2.1)).sum

theorem shiftTotalRest_def (I : BDSPInstance) (s : Finset I.legs) :
    shiftTotalRest I s = ((shiftConsecPairs I s).map (fun p => legRest I p.1.1 p.2.1)).sum := rfl

@[simp] theorem shiftPassiveRide_empty (I : BDSPInstance) : shiftPassiveRide I ∅ = 0 := by
  simp [shiftPassiveRide]
@[simp] theorem shiftTourChanges_empty (I : BDSPInstance) : shiftTourChanges I ∅ = 0 := by
  simp [shiftTourChanges]
@[simp] theorem shiftSplits_empty (I : BDSPInstance) : shiftSplits I ∅ = 0 := by
  simp [shiftSplits]
@[simp] theorem shiftPassiveRide_singleton (I : BDSPInstance) (l : I.legs) :
    shiftPassiveRide I {l} = 0 := by simp [shiftPassiveRide]
@[simp] theorem shiftTourChanges_singleton (I : BDSPInstance) (l : I.legs) :
    shiftTourChanges I {l} = 0 := by simp [shiftTourChanges]
@[simp] theorem shiftSplits_singleton (I : BDSPInstance) (l : I.legs) :
    shiftSplits I {l} = 0 := by simp [shiftSplits]

/-- Predicate that a shift `s` contains at least one consecutive transition with `30` or more
minutes of rest break (`b30`). -/
def hasRest30 (I : BDSPInstance) (s : Finset I.legs) : Prop :=
  ∃ p ∈ shiftConsecPairs I s, 30 ≤ legRest I p.1.1 p.2.1

theorem hasRest30_def (I : BDSPInstance) (s : Finset I.legs) :
    hasRest30 I s ↔ ∃ p ∈ shiftConsecPairs I s, 30 ≤ legRest I p.1.1 p.2.1 := Iff.rfl

/-- Trimmed unpaid-eligible rest `rest'_{ij}` on a consecutive transition `p` of shift `s`,
excluding the first 2 hours (`120` min) of shift span and the last 2 hours before
`shiftLastLegEnd I s`. -/
noncomputable def shiftPairTrimmedRest2h (I : BDSPInstance) (s : Finset I.legs)
    (p : I.legs × I.legs) : ℝ :=
  windowTrimmedRest 120 (p.1.1.endTime - shiftStartTime I s) p.1.1.endTime
    (legRest I p.1.1 p.2.1) (shiftLastLegEnd I s)

/-- Trimmed centered-break rest `rest''_{ij}` on a consecutive transition `p` of shift `s`,
excluding the first 3 hours (`180` min) of shift span and the last 3 hours before
`shiftLastLegEnd I s`. -/
noncomputable def shiftPairTrimmedRest3h (I : BDSPInstance) (s : Finset I.legs)
    (p : I.legs × I.legs) : ℝ :=
  windowTrimmedRest 180 (p.1.1.endTime - shiftStartTime I s) p.1.1.endTime
    (legRest I p.1.1 p.2.1) (shiftLastLegEnd I s)

/-- Predicate that a shift `s` contains a centered 30-minute rest break (`bc30`), i.e., at least
`30` consecutive minutes of rest outside the first 3 hours and last 3 hours of the shift. -/
def hasCenteredRest30 (I : BDSPInstance) (s : Finset I.legs) : Prop :=
  ∃ p ∈ shiftConsecPairs I s, 30 ≤ shiftPairTrimmedRest3h I s p

theorem hasCenteredRest30_def (I : BDSPInstance) (s : Finset I.legs) :
    hasCenteredRest30 I s ↔ ∃ p ∈ shiftConsecPairs I s, 30 ≤ shiftPairTrimmedRest3h I s p :=
  Iff.rfl

/-- Maximum unpaid rest cap (`0`, `60`, or `90` minutes) determined by the existence and position
of a 30-minute rest break in `s`. -/
noncomputable def unpaidCap (I : BDSPInstance) (s : Finset I.legs) : ℝ :=
  by classical exact if ¬ hasRest30 I s then 0 else if hasCenteredRest30 I s then 90 else 60

/-- Position-trimmed unpaid rest contribution (`r'` if `15 ≤ r'`, else `0`). -/
noncomputable def unpaidStep (r' : ℝ) : ℝ :=
  by classical exact if 15 ≤ r' then r' else 0

/-- Sum of 2-hour-trimmed rest segments of at least `15` minutes across consecutive pairs in `s`
before applying the unpaid cap. -/
noncomputable def rawUnpaidRest (I : BDSPInstance) (s : Finset I.legs) : ℝ :=
  ((shiftConsecPairs I s).map fun p => unpaidStep (shiftPairTrimmedRest2h I s p)).sum

/-- Total unpaid rest `unpaid_s` of a shift `s`, equal to `min (rawUnpaidRest I s) (unpaidCap I s)`.
-/
noncomputable def shiftUnpaidRest (I : BDSPInstance) (s : Finset I.legs) : ℝ :=
  min (rawUnpaidRest I s) (unpaidCap I s)

theorem shiftUnpaidRest_def (I : BDSPInstance) (s : Finset I.legs) :
    shiftUnpaidRest I s = min (rawUnpaidRest I s) (unpaidCap I s) := rfl

@[simp] theorem shiftUnpaidRest_empty (I : BDSPInstance) : shiftUnpaidRest I ∅ = 0 := by
  classical simp [shiftUnpaidRest, rawUnpaidRest, unpaidCap, hasRest30]
@[simp] theorem shiftUnpaidRest_singleton (I : BDSPInstance) (l : I.legs) :
    shiftUnpaidRest I {l} = 0 := by
  classical simp [shiftUnpaidRest, rawUnpaidRest, unpaidCap, hasRest30]

theorem shiftUnpaidRest_nonneg (I : BDSPInstance) (s : Finset I.legs) :
    0 ≤ shiftUnpaidRest I s := by
  classical
  refine le_min (List.sum_nonneg fun x hx => ?_) (by unfold unpaidCap; split_ifs <;> norm_num)
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  unfold unpaidStep; split_ifs with h
  · linarith
  · exact le_rfl

/-- Gross working time of shift `s` before deducting unpaid rest (`0` on `∅`). -/
noncomputable def shiftGrossWork (I : BDSPInstance) (s : Finset I.legs) : ℝ :=
  if hs : s.Nonempty then
    let first := (shiftFirstLeg I s hs).1
    let last := (shiftLastLeg I s hs).1
    I.startWork first.startPos + (∑ l ∈ s, l.1.duration) +
      ((shiftConsecPairs I s).map
        (fun p => legRemain I p.1.1 p.2.1 + legPassiveRide I p.1.1 p.2.1)).sum +
      I.endWork last.endPos
  else 0

@[simp] theorem shiftGrossWork_empty (I : BDSPInstance) : shiftGrossWork I ∅ = 0 := by
  simp [shiftGrossWork]
@[simp] theorem shiftGrossWork_singleton (I : BDSPInstance) (l : I.legs) :
    shiftGrossWork I {l} =
      I.startWork l.1.startPos + l.1.duration + I.endWork l.1.endPos := by
  have hs : ({l} : Finset I.legs).Nonempty := Finset.singleton_nonempty l
  rw [shiftGrossWork, dite_eq_left hs]; simp [shiftFirstLeg, shiftLastLeg]

/-- Gross working time equals total shift span minus the total split idle duration
`legSplitDuration` over all shift-split transitions. -/
theorem shiftGrossWork_eq_shiftSpan_sub_splits (I : BDSPInstance) (s : Finset I.legs) :
    shiftGrossWork I s =
      shiftSpan I s -
        ((shiftConsecPairs I s).map (fun p => legSplitDuration I p.1.1 p.2.1)).sum := by
  by_cases hs : s.Nonempty
  · rw [shiftGrossWork, dite_eq_left hs, shiftSpan_eq_sum I hs]
    have hpt (l₁ l₂ : BusLeg) :
        legGap l₁ l₂ - legSplitDuration I l₁ l₂ = legRemain I l₁ l₂ + legPassiveRide I l₁ l₂ := by
      classical
      unfold legSplitDuration legRemain
      split_ifs <;> ring
    have hmap : ∀ ps : List (I.legs × I.legs),
        (ps.map (fun p => legGap p.1.1 p.2.1)).sum -
            (ps.map (fun p => legSplitDuration I p.1.1 p.2.1)).sum =
          (ps.map (fun p => legRemain I p.1.1 p.2.1 + legPassiveRide I p.1.1 p.2.1)).sum := by
      intro ps
      induction ps with
      | nil => simp
      | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons]
        linarith [hpt p.1.1 p.2.1, ih]
    linarith [hmap (shiftConsecPairs I s)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- Actual working time `W_s = shiftGrossWork I s - shiftUnpaidRest I s` of a shift `s`. -/
noncomputable def shiftWorkTime (I : BDSPInstance) (s : Finset I.legs) : ℝ :=
  shiftGrossWork I s - shiftUnpaidRest I s

theorem shiftWorkTime_def (I : BDSPInstance) (s : Finset I.legs) :
    shiftWorkTime I s = shiftGrossWork I s - shiftUnpaidRest I s := rfl

@[simp] theorem shiftWorkTime_empty (I : BDSPInstance) : shiftWorkTime I ∅ = 0 := by
  simp [shiftWorkTime]

@[simp] theorem shiftWorkTime_singleton (I : BDSPInstance) (l : I.legs) :
    shiftWorkTime I {l} =
      I.startWork l.1.startPos + l.1.duration + I.endWork l.1.endPos := by simp [shiftWorkTime]

/-- Paid working time `W_s' = max (shiftWorkTime I s) minPaidWork` of a shift `s`. -/
noncomputable def shiftPaidWorkTime (I : BDSPInstance) (s : Finset I.legs) : ℝ :=
  max (shiftWorkTime I s) minPaidWork

theorem shiftPaidWorkTime_def (I : BDSPInstance) (s : Finset I.legs) :
    shiftPaidWorkTime I s = max (shiftWorkTime I s) minPaidWork := rfl

/-! ### 5. Driving-Block and Working-Time Rest Regulations -/

/-- Predicate that a driving break on transition `(l₁, l₂)` resets the current driving block given
`b15` accumulated 15-minute breaks and `b20` accumulated 20-minute breaks in the current block. -/
def resetsDriveBlock (g : ℝ) (b15 b20 : ℕ) : Prop :=
  30 ≤ g ∨ (20 ≤ g ∧ 1 ≤ b20) ∨ (15 ≤ g ∧ 2 ≤ b15)

/-- Updated count of 15-minute driving breaks along a non-resetting transition of gap `g`. -/
noncomputable def stepB15 (g : ℝ) (b15 : ℕ) : ℕ :=
  by classical exact if 15 ≤ g then b15 + 1 else b15

/-- Updated count of 20-minute driving breaks along a non-resetting transition of gap `g`. -/
noncomputable def stepB20 (g : ℝ) (b20 : ℕ) : ℕ :=
  by classical exact if 20 ≤ g then b20 + 1 else b20

/-- Recursive driving-block state validator tracking `(prev, dc, b15, b20)` across remaining legs.
-/
def validDriveBlocksAux : BusLeg → ℝ → ℕ → ℕ → List BusLeg → Prop
  | _, dc, _, _, [] => dc ≤ maxDriveBlock
  | prev, dc, b15, b20, next :: rest =>
      dc ≤ maxDriveBlock ∧
        let g := legGap prev next
        ((resetsDriveBlock g b15 b20 ∧ validDriveBlocksAux next next.duration 0 0 rest) ∨
          (¬ resetsDriveBlock g b15 b20 ∧
            validDriveBlocksAux next (dc + next.duration) (stepB15 g b15) (stepB20 g b20) rest))

/-- Driving-block feasibility along a chronological list of bus legs: each driving block has
cumulative driving time at most `240` minutes (`4` hours), resetting whenever a single gap of at
least `30` minutes, a second gap of at least `20` minutes, or a third gap of at least `15` minutes
occurs between consecutive legs. -/
def ValidDriveBlocks : List BusLeg → Prop
  | [] => True
  | l₀ :: rest => validDriveBlocksAux l₀ l₀.duration 0 0 rest

@[simp] theorem validDriveBlocks_nil : ValidDriveBlocks [] ↔ True := Iff.rfl

@[simp] theorem validDriveBlocks_singleton (l : BusLeg) :
    ValidDriveBlocks [l] ↔ l.duration ≤ maxDriveBlock := Iff.rfl

/-- Recursive validator along intermediate prefixes of `shiftLegList I s` enforcing that whenever
prefix working time `w` reaches `360` minutes (`6` hours), accumulated capped rest `r` is at least
`15` minutes. -/
def validPrefixRestAux (I : BDSPInstance) (s : Finset I.legs)
    (cap : ℝ) : I.legs → ℝ → ℝ → ℝ → List I.legs → Prop
  | _, w, _, r, [] => restThreshold1 ≤ w → 15 ≤ r
  | prev, w, u, r, next :: rest =>
      (restThreshold1 ≤ w → 15 ≤ r) ∧
        let r_ij := legRest I prev.1 next.1
        let r' := shiftPairTrimmedRest2h I s (prev, next)
        let u' := min (u + unpaidStep r') cap
        let w' :=
          w + u - u' + legRemain I prev.1 next.1 + legPassiveRide I prev.1 next.1 +
            next.1.duration
        validPrefixRestAux I s cap next w' u' (min (r + r_ij) 45) rest

/-- Working-time rest-break regulation predicate for a shift `s`:
1. Along every intermediate prefix of `shiftLegList I s`, once prefix working time reaches `360`
   minutes (`6` hours), at least `15` minutes of rest have already been taken;
2. At shift completion, if `shiftWorkTime I s ≥ 360` then `s` contains at least one `30`-minute
   rest break (`hasRest30 I s`) and at least `30` minutes of total rest;
3. If `shiftWorkTime I s > 540` (`9` hours), then total rest is at least `45` minutes. -/
def ValidRestRegulations (I : BDSPInstance) (s : Finset I.legs) : Prop :=
  (match shiftLegList I s with
    | [] => True
    | l₀ :: rest =>
        validPrefixRestAux I s (unpaidCap I s) l₀
          (I.startWork l₀.1.startPos + l₀.1.duration) 0 0 rest) ∧
    (restThreshold1 ≤ shiftWorkTime I s → hasRest30 I s ∧ 30 ≤ shiftTotalRest I s) ∧
    (restThreshold2 < shiftWorkTime I s → 45 ≤ shiftTotalRest I s)

theorem hasRest30_imp_thirty_le_shiftTotalRest {I : BDSPInstance} {s : Finset I.legs}
    (h : hasRest30 I s) : 30 ≤ shiftTotalRest I s := by
  obtain ⟨p, hp, hp30⟩ := h
  unfold shiftTotalRest
  have hmem : legRest I p.1.1 p.2.1 ∈
      (shiftConsecPairs I s).map (fun q => legRest I q.1.1 q.2.1) :=
    List.mem_map_of_mem hp
  have hle := List.single_le_sum (fun x hx => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact legRest_nonneg I q.1.1 q.2.1) _ hmem
  linarith

/-- Complete feasibility predicate for a driver shift `s : Finset I.legs`: `s` is nonempty,
consecutive legs satisfy `CanChainLegs`, total driving time is at most `9` hours, total span is at
most `14` hours, working time is at most `10` hours, driving blocks satisfy `ValidDriveBlocks`, and
rest breaks satisfy `ValidRestRegulations`. -/
def IsFeasibleShift (I : BDSPInstance) (s : Finset I.legs) : Prop :=
  s.Nonempty ∧
    (∀ p ∈ shiftConsecPairs I s, CanChainLegs I p.1.1 p.2.1) ∧
    shiftDriveTime I s ≤ maxDrive ∧
    shiftSpan I s ≤ maxSpan ∧
    shiftWorkTime I s ≤ maxWork ∧
    ValidDriveBlocks ((shiftLegList I s).map Subtype.val) ∧
    ValidRestRegulations I s

theorem isFeasibleShift_def (I : BDSPInstance) (s : Finset I.legs) :
    IsFeasibleShift I s ↔
      s.Nonempty ∧
        (∀ p ∈ shiftConsecPairs I s, CanChainLegs I p.1.1 p.2.1) ∧
        shiftDriveTime I s ≤ maxDrive ∧
        shiftSpan I s ≤ maxSpan ∧
        shiftWorkTime I s ≤ maxWork ∧
        ValidDriveBlocks ((shiftLegList I s).map Subtype.val) ∧
        ValidRestRegulations I s := Iff.rfl

/-- Every feasible shift assigns only non-overlapping bus legs (disjoint open time intervals). -/
theorem IsFeasibleShift.disjoint_open_intervals {I : BDSPInstance} {s : Finset I.legs}
    (hs : IsFeasibleShift I s) {a b : I.legs} (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) :
    Disjoint (Set.Ioo a.1.startTime a.1.endTime) (Set.Ioo b.1.startTime b.1.endTime) :=
  disjoint_open_intervals_of_chain hs.2.1 ha hb hne

/-! ### 6. Shift Cost, Partition Solutions, Bounds, and Objective Function -/

/-- Combined cost and employee-dissatisfaction score of a single shift `s`:
`2 * W_s' + T_s + ride_s + 30 * change_s + 180 * split_s`. -/
noncomputable def shiftCost (I : BDSPInstance) (s : Finset I.legs) : ℝ :=
  2 * shiftPaidWorkTime I s + shiftSpan I s + shiftPassiveRide I s +
    30 * shiftTourChanges I s + 180 * shiftSplits I s

theorem shiftCost_def (I : BDSPInstance) (s : Finset I.legs) :
    shiftCost I s =
      2 * shiftPaidWorkTime I s + shiftSpan I s + shiftPassiveRide I s +
        30 * shiftTourChanges I s + 180 * shiftSplits I s := rfl

private theorem list_sum_nonneg_of_forall {α : Type*} (xs : List α) (f : α → ℝ)
    (hf : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).sum :=
  List.sum_nonneg fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hf x hx

/-- For any nonempty chained shift `s`, `shiftSpan I s` is bounded below by the duration of the
first leg in `s`. -/
theorem duration_le_shiftSpan_of_chain {I : BDSPInstance} {s : Finset I.legs}
    (hs : s.Nonempty) (hchain : ∀ p ∈ shiftConsecPairs I s, CanChainLegs I p.1.1 p.2.1) :
    (shiftFirstLeg I s hs).1.duration ≤ shiftSpan I s := by
  rw [shiftSpan_eq_sum I hs]
  have hsw := I.startWork_nonneg _ (I.startPos_mem _ (shiftFirstLeg I s hs).2)
  have hew := I.endWork_nonneg _ (I.endPos_mem _ (shiftLastLeg I s hs).2)
  have hd_le : (shiftFirstLeg I s hs).1.duration ≤ ∑ l ∈ s, l.1.duration :=
    Finset.single_le_sum (fun l _ => le_of_lt (I.duration_pos l.2)) (Finset.min'_mem s hs)
  have hgap : 0 ≤ ((shiftConsecPairs I s).map (fun p => legGap p.1.1 p.2.1)).sum :=
    list_sum_nonneg_of_forall _ _ fun p hp => sub_nonneg.mpr (hchain p hp).1
  linarith

/-- Minimum leg duration across all legs in `I` (`0` when `I.legs = ∅`). -/
noncomputable def minLegDuration (I : BDSPInstance) : ℝ :=
  if h : I.legs.Nonempty then (I.legs.image BusLeg.duration).min' (h.image _) else 0

theorem minLegDuration_le_duration (I : BDSPInstance) (l : I.legs) :
    minLegDuration I ≤ l.1.duration := by
  have hne : I.legs.Nonempty := ⟨l.1, l.2⟩
  rw [minLegDuration, dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ l.2)

theorem minLegDuration_pos (I : BDSPInstance) (hne : I.legs.Nonempty) :
    0 < minLegDuration I := by
  rw [minLegDuration, dite_eq_left hne]
  obtain ⟨d, hd, hmin⟩ :=
    Finset.mem_image.mp (Finset.min'_mem (I.legs.image BusLeg.duration) (hne.image _))
  exact hmin ▸ I.duration_pos hd

/-- Lower bound `2 * minPaidWork + minLegDuration I ≤ shiftCost I s` valid for every nonempty
chained shift `s`, matching the `minCost` denominator used in the Lagrangian shift-count bound. -/
theorem shiftCost_ge_two_mul_minPaidWork_add_minLegDuration {I : BDSPInstance} {s : Finset I.legs}
    (hs : s.Nonempty) (hchain : ∀ p ∈ shiftConsecPairs I s, CanChainLegs I p.1.1 p.2.1) :
    2 * minPaidWork + minLegDuration I ≤ shiftCost I s := by
  unfold shiftCost
  have hpaid : minPaidWork ≤ shiftPaidWorkTime I s := le_max_right _ _
  have hspan : minLegDuration I ≤ shiftSpan I s :=
    (minLegDuration_le_duration I (shiftFirstLeg I s hs)).trans
      (duration_le_shiftSpan_of_chain hs hchain)
  have hride : 0 ≤ shiftPassiveRide I s :=
    list_sum_nonneg_of_forall _ _ fun p _ => legPassiveRide_nonneg I p.1.2 p.2.2
  have hchg : 0 ≤ shiftTourChanges I s :=
    list_sum_nonneg_of_forall _ _ fun p _ => legTourChange_nonneg p.1.1 p.2.1
  have hspl : 0 ≤ shiftSplits I s :=
    list_sum_nonneg_of_forall _ _ fun p _ => legSplitInd_nonneg I p.1.1 p.2.1
  linarith

/-- A solution to a `BDSPInstance` is a finite set partition (`Finpartition`) of the universal
finset of `I.legs` into nonempty pairwise-disjoint driver shifts. -/
abbrev Solution (I : BDSPInstance) : Type :=
  Finpartition (Finset.univ : Finset I.legs)

/-- A solution `S` is feasible if every shift `s ∈ S.parts` satisfies `IsFeasibleShift I s`. -/
def IsFeasibleSolution (I : BDSPInstance) (S : Solution I) : Prop :=
  ∀ s ∈ S.parts, IsFeasibleShift I s

theorem isFeasibleSolution_def (I : BDSPInstance) (S : Solution I) :
    IsFeasibleSolution I S ↔ ∀ s ∈ S.parts, IsFeasibleShift I s := Iff.rfl

/-- Upper bound `|S| ≤ |L|` on the number of shifts in any solution `S` to `I`. -/
theorem card_shifts_le_card_legs (I : BDSPInstance) (S : Solution I) :
    S.parts.card ≤ I.legs.card := by
  simpa using S.card_parts_le_card

/-- Trivial discrete solution assigning each bus leg `l ∈ I.legs` to its own singleton shift `{l}`
(used as the initial column pool in Branch-and-Price). -/
noncomputable def singletonSolution (I : BDSPInstance) : Solution I :=
  (⊥ : Finpartition (Finset.univ : Finset I.legs))

@[simp] theorem card_singletonSolution (I : BDSPInstance) :
    (singletonSolution I).parts.card = I.legs.card := by
  rw [singletonSolution, Finpartition.card_bot]; simp

/-- A singleton shift `{l}` is feasible whenever `l.duration ≤ 240` and its total single-leg span
`startWork + duration + endWork` is strictly below `360` minutes (`6` hours). -/
theorem isFeasibleShift_singleton {I : BDSPInstance} (l : I.legs)
    (hd : l.1.duration ≤ maxDriveBlock)
    (hw : I.startWork l.1.startPos + l.1.duration + I.endWork l.1.endPos < restThreshold1) :
    IsFeasibleShift I {l} := by
  have hew : 0 ≤ I.endWork l.1.endPos := I.endWork_nonneg _ (I.endPos_mem l.1 l.2)
  simp only [maxDriveBlock] at hd; simp only [restThreshold1] at hw
  refine ⟨Finset.singleton_nonempty l, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [shiftDriveTime_singleton, maxDrive]; linarith
  · simp only [shiftSpan_singleton, maxSpan]; linarith
  · simp only [shiftWorkTime_singleton, maxWork]; linarith
  · simpa [shiftLegList_singleton, List.map, validDriveBlocks_singleton, maxDriveBlock] using hd
  · refine ⟨?_, ?_, ?_⟩
    · rw [shiftLegList_singleton]; dsimp only [validPrefixRestAux, restThreshold1]; intro; linarith
    · simp only [shiftWorkTime_singleton, restThreshold1]; intro; exfalso; linarith
    · simp only [shiftWorkTime_singleton, restThreshold2]; intro; exfalso; linarith

/-- The discrete one-leg-per-shift solution `singletonSolution I` is feasible whenever every bus
leg has duration at most `240` minutes and single-leg span strictly below `360` minutes. -/
theorem isFeasibleSolution_singletonSolution {I : BDSPInstance}
    (hd : ∀ l : I.legs, l.1.duration ≤ maxDriveBlock)
    (hw : ∀ l : I.legs,
      I.startWork l.1.startPos + l.1.duration + I.endWork l.1.endPos < restThreshold1) :
    IsFeasibleSolution I (singletonSolution I) := by
  intro s hs; rw [singletonSolution, Finpartition.mem_bot_iff] at hs
  obtain ⟨l, _, rfl⟩ := hs; exact isFeasibleShift_singleton l (hd l) (hw l)

/-- Global BDSP objective function `z(S) = ∑ s ∈ S.parts, shiftCost I s`. -/
noncomputable def objective (I : BDSPInstance) (S : Solution I) : ℝ :=
  ∑ s ∈ S.parts, shiftCost I s

theorem objective_def (I : BDSPInstance) (S : Solution I) :
    objective I S = ∑ s ∈ S.parts, shiftCost I s := rfl

/-! ### 7. Concrete Multi-Shift Benchmark Non-Vacuity Witness -/

/-- Depot-style transfer distance matrix on `{0, 1, 2}`: `0` on identical positions, `10` minutes
between depot `0` and stops `1, 2`, and `15` minutes between stops `1` and `2`. -/
def benchmarkDist (p q : ℕ) : ℝ :=
  if p = q then 0
  else if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) then 10
  else if (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) then 10
  else 15

/-- Depot sign-on working time convention (`15` minutes at depot `0`, `0` elsewhere). -/
def benchmarkStartWork (p : ℕ) : ℝ := if p = 0 then 15 else 0
/-- Depot sign-off working time convention (`10` minutes at depot `0`, `0` elsewhere). -/
def benchmarkEndWork (p : ℕ) : ℝ := if p = 0 then 10 else 0
/-- First leg on tour 1: depot `0 → 1`, time `360` to `530` (`170` min). -/
def benchLeg1 : BusLeg := ⟨1, 0, 1, 360, 530⟩
/-- Second leg on tour 2: stop `2 → 1`, time `565` to `695` (`130` min). -/
def benchLeg2 : BusLeg := ⟨2, 2, 1, 565, 695⟩
/-- Third leg on tour 2: stop `1 → 0`, time `730` to `915` (`185` min). -/
def benchLeg3 : BusLeg := ⟨2, 1, 0, 730, 915⟩
/-- Fourth leg on tour 1: stop `1 → 0`, time `550` to `700` (`150` min). -/
def benchLeg4 : BusLeg := ⟨1, 1, 0, 550, 700⟩

private theorem benchLegs_pairwise_ne :
    benchLeg1 ≠ benchLeg2 ∧ benchLeg1 ≠ benchLeg3 ∧ benchLeg1 ≠ benchLeg4 ∧
      benchLeg2 ≠ benchLeg3 ∧ benchLeg2 ≠ benchLeg4 ∧ benchLeg3 ≠ benchLeg4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have hs := congrArg BusLeg.startTime h <;>
    norm_num [benchLeg1, benchLeg2, benchLeg3, benchLeg4] at hs

/-- Concrete non-degenerate `BDSPInstance` on positions `{0, 1, 2}` with depot sign-on/off times
`(15, 10)` at position `0` and four bus legs across two vehicle tours. -/
noncomputable def benchmarkToyInstance : BDSPInstance where
  positions := {0, 1, 2}
  dist := benchmarkDist
  startWork := benchmarkStartWork
  endWork := benchmarkEndWork
  legs := by classical exact {benchLeg1, benchLeg2, benchLeg3, benchLeg4}
  startPos_mem := by
    classical intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> simp [benchLeg1, benchLeg2, benchLeg3, benchLeg4]
  endPos_mem := by
    classical intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> simp [benchLeg1, benchLeg2, benchLeg3, benchLeg4]
  startTime_lt_endTime := by
    classical intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> norm_num [benchLeg1, benchLeg2, benchLeg3, benchLeg4]
  same_tour_disjoint := by
    classical intro l₁ hl₁ l₂ hl₂ hne htour
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl₁ hl₂
    rcases hl₁ with rfl | rfl | rfl | rfl <;> rcases hl₂ with rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hne
    all_goals try (exfalso; revert htour; decide)
    · exact disjoint_Ioo_of_le (by norm_num [benchLeg1, benchLeg4])
    · exact disjoint_Ioo_of_le (by norm_num [benchLeg2, benchLeg3])
    · exact (disjoint_Ioo_of_le (by norm_num [benchLeg2, benchLeg3])).symm
    · exact (disjoint_Ioo_of_le (by norm_num [benchLeg1, benchLeg4])).symm
  startWork_nonneg := by intro p _; unfold benchmarkStartWork; split_ifs <;> norm_num
  endWork_nonneg := by intro p _; unfold benchmarkEndWork; split_ifs <;> norm_num
  dist_nonneg := by intro p _ q _; unfold benchmarkDist; split_ifs <;> norm_num

/-- First leg `benchLeg1` packaged as a member of `benchmarkToyInstance.legs`. -/
noncomputable def benchItem1 : benchmarkToyInstance.legs :=
  ⟨benchLeg1, by classical simp [benchmarkToyInstance]⟩
/-- Second leg `benchLeg2` packaged as a member of `benchmarkToyInstance.legs`. -/
noncomputable def benchItem2 : benchmarkToyInstance.legs :=
  ⟨benchLeg2, by classical simp [benchmarkToyInstance]⟩
/-- Third leg `benchLeg3` packaged as a member of `benchmarkToyInstance.legs`. -/
noncomputable def benchItem3 : benchmarkToyInstance.legs :=
  ⟨benchLeg3, by classical simp [benchmarkToyInstance]⟩
/-- Fourth leg `benchLeg4` packaged as a member of `benchmarkToyInstance.legs`. -/
noncomputable def benchItem4 : benchmarkToyInstance.legs :=
  ⟨benchLeg4, by classical simp [benchmarkToyInstance]⟩
@[simp] private theorem coe_benchItem1 : (benchItem1 : BusLeg) = benchLeg1 := rfl
@[simp] private theorem coe_benchItem2 : (benchItem2 : BusLeg) = benchLeg2 := rfl
@[simp] private theorem coe_benchItem3 : (benchItem3 : BusLeg) = benchLeg3 := rfl
@[simp] private theorem coe_benchItem4 : (benchItem4 : BusLeg) = benchLeg4 := rfl

/-- Multi-leg shift `{benchItem1, benchItem2, benchItem3}` featuring a tour change (`1 → 2`), a
passive ride (`1 → 2`, `15` min), a `20`-minute rest break, and a centered `35`-minute unpaid rest
break. -/
noncomputable def benchmarkMultiLegShift : Finset benchmarkToyInstance.legs :=
  {benchItem1, benchItem2, benchItem3}

/-- Complementary single-leg shift `{benchItem4}` covering the remaining leg of tour 1. -/
noncomputable def benchmarkSingleLegShift : Finset benchmarkToyInstance.legs :=
  {benchItem4}

private theorem benchItem_lt_chain : benchItem1 < benchItem2 ∧ benchItem2 < benchItem3 := by
  constructor <;> {
    rw [legs_lt_iff, BusLeg.lt_def]; left
    norm_num [benchLeg1, benchLeg2, benchLeg3]
  }

private theorem shiftLegList_benchmarkMultiLegShift :
    shiftLegList benchmarkToyInstance benchmarkMultiLegShift =
      [benchItem1, benchItem2, benchItem3] := by
  obtain ⟨h12, h23⟩ := benchItem_lt_chain
  have h13 : benchItem1 < benchItem3 := lt_trans h12 h23
  have hnd : ([benchItem1, benchItem2, benchItem3] : List benchmarkToyInstance.legs).Nodup := by
    simp [ne_of_lt h12, ne_of_lt h23, ne_of_lt h13]
  have hto : ([benchItem1, benchItem2, benchItem3] : List benchmarkToyInstance.legs).toFinset =
      benchmarkMultiLegShift := by ext x; simp [benchmarkMultiLegShift]
  rw [shiftLegList, ← hto]
  refine (List.toFinset_sort (· ≤ ·) hnd).mpr ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true]
  exact ⟨⟨le_of_lt h12, le_of_lt h13⟩, le_of_lt h23, fun _ h => False.elim h⟩

private theorem shiftConsecPairs_benchmarkMultiLegShift :
    shiftConsecPairs benchmarkToyInstance benchmarkMultiLegShift =
      [(benchItem1, benchItem2), (benchItem2, benchItem3)] := by
  simp [shiftConsecPairs, shiftLegList_benchmarkMultiLegShift]

/-- Concrete 2-shift solution partitioning `benchmarkToyInstance.legs` into
`benchmarkMultiLegShift` and `benchmarkSingleLegShift`. -/
noncomputable def benchmarkToySolution : Solution benchmarkToyInstance :=
  Finpartition.ofExistsUnique
    {benchmarkMultiLegShift, benchmarkSingleLegShift}
    (fun _ _ => Finset.subset_univ _)
    (by
      intro x _
      rcases x with ⟨l, hl⟩
      have hl' : l = benchLeg1 ∨ l = benchLeg2 ∨ l = benchLeg3 ∨ l = benchLeg4 := by
        classical simpa [benchmarkToyInstance] using hl
      obtain ⟨_, _, h14, _, h24, h34⟩ := benchLegs_pairwise_ne
      have hnot4 : benchItem4 ∉ benchmarkMultiLegShift := by
        simp only [benchmarkMultiLegShift, Finset.mem_insert, Finset.mem_singleton,
          Subtype.ext_iff, coe_benchItem1, coe_benchItem2, coe_benchItem3, coe_benchItem4, not_or]
        exact ⟨h14.symm, h24.symm, h34.symm⟩
      have hM (y : benchmarkToyInstance.legs) (hy : y ∈ benchmarkMultiLegShift)
          (hne : y.1 ≠ benchLeg4) :
          ∃! t ∈ ({benchmarkMultiLegShift, benchmarkSingleLegShift} : Finset _), y ∈ t := by
        refine ⟨benchmarkMultiLegShift, ⟨by simp, hy⟩, fun t ⟨ht, hyt⟩ => ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | ht
        · rfl
        · rw [Finset.mem_singleton.mp ht] at hyt
          exact absurd (Subtype.ext_iff.mp (Finset.mem_singleton.mp hyt)) hne
      rcases hl' with rfl | rfl | rfl | rfl
      · exact hM benchItem1 (by simp [benchmarkMultiLegShift]) h14
      · exact hM benchItem2 (by simp [benchmarkMultiLegShift]) h24
      · exact hM benchItem3 (by simp [benchmarkMultiLegShift]) h34
      · refine ⟨benchmarkSingleLegShift,
          ⟨by simp, by simp [benchmarkSingleLegShift, benchItem4]⟩, fun t ⟨ht, hxt⟩ => ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact absurd hxt hnot4
        · exact Finset.mem_singleton.mp ht)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.Nonempty.ne_empty ⟨benchItem1, by simp [benchmarkMultiLegShift]⟩).symm,
        (Finset.Nonempty.ne_empty ⟨benchItem4, by simp [benchmarkSingleLegShift]⟩).symm⟩)

private theorem first_last_benchmarkMultiLegShift (hs : benchmarkMultiLegShift.Nonempty) :
    shiftFirstLeg benchmarkToyInstance benchmarkMultiLegShift hs = benchItem1 ∧
      shiftLastLeg benchmarkToyInstance benchmarkMultiLegShift hs = benchItem3 := by
  constructor
  · rw [← head_shiftLegList_eq_first benchmarkToyInstance hs]
    simp [shiftLegList_benchmarkMultiLegShift]
  · rw [← getLast_shiftLegList_eq_last benchmarkToyInstance hs]
    simp [shiftLegList_benchmarkMultiLegShift]

/-- `benchmarkMultiLegShift` has positive tour changes (`1`), positive passive ride time (`15`),
and positive unpaid rest (`55` minutes, via a centered `35`-minute break and a `20`-minute
post-transfer break), and satisfies all hard BDSP constraints (`IsFeasibleShift`). -/
theorem isFeasibleShift_benchmarkMultiLegShift :
    IsFeasibleShift benchmarkToyInstance benchmarkMultiLegShift := by
  have hs : benchmarkMultiLegShift.Nonempty := ⟨benchItem1, by simp [benchmarkMultiLegShift]⟩
  obtain ⟨hfirst, hlast⟩ := first_last_benchmarkMultiLegShift hs
  obtain ⟨h12, h23⟩ := benchItem_lt_chain
  have h13 : benchItem1 < benchItem3 := lt_trans h12 h23
  have hstart : shiftStartTime benchmarkToyInstance benchmarkMultiLegShift = 345 := by
    rw [shiftStartTime, dite_eq_left hs, hfirst, coe_benchItem1]
    norm_num [benchLeg1, benchmarkToyInstance, benchmarkStartWork]
  have hlastEnd : shiftLastLegEnd benchmarkToyInstance benchmarkMultiLegShift = 915 := by
    rw [shiftLastLegEnd, dite_eq_left hs, hlast, coe_benchItem3]
    norm_num [benchLeg3]
  have hp12_ride : legPassiveRide benchmarkToyInstance benchLeg1 benchLeg2 = 15 := by
    norm_num [legPassiveRide, benchLeg1, benchLeg2, benchmarkToyInstance, benchmarkDist]
  have hp23_ride : legPassiveRide benchmarkToyInstance benchLeg2 benchLeg3 = 0 := by
    norm_num [legPassiveRide, benchLeg2, benchLeg3]
  have hp12_rem : legRemain benchmarkToyInstance benchLeg1 benchLeg2 = 20 := by
    classical
    unfold legRemain IsLegSplit
    rw [hp12_ride]; norm_num [legGap, benchLeg1, benchLeg2]
  have hp23_rem : legRemain benchmarkToyInstance benchLeg2 benchLeg3 = 35 := by
    classical
    unfold legRemain IsLegSplit
    rw [hp23_ride]; norm_num [legGap, benchLeg2, benchLeg3]
  have hp12_rest : legRest benchmarkToyInstance benchLeg1 benchLeg2 = 20 := by
    classical unfold legRest; rw [hp12_rem]; norm_num
  have hp23_rest : legRest benchmarkToyInstance benchLeg2 benchLeg3 = 35 := by
    classical unfold legRest; rw [hp23_rem]; norm_num
  have hp12_t2 : shiftPairTrimmedRest2h benchmarkToyInstance benchmarkMultiLegShift
      (benchItem1, benchItem2) = 20 := by
    rw [shiftPairTrimmedRest2h, coe_benchItem1, coe_benchItem2, hp12_rest, hstart, hlastEnd]
    norm_num [windowTrimmedRest, benchLeg1]
  have hp23_t2 : shiftPairTrimmedRest2h benchmarkToyInstance benchmarkMultiLegShift
      (benchItem2, benchItem3) = 35 := by
    rw [shiftPairTrimmedRest2h, coe_benchItem2, coe_benchItem3, hp23_rest, hstart, hlastEnd]
    norm_num [windowTrimmedRest, benchLeg2]
  have hp23_t3 : shiftPairTrimmedRest3h benchmarkToyInstance benchmarkMultiLegShift
      (benchItem2, benchItem3) = 35 := by
    rw [shiftPairTrimmedRest3h, coe_benchItem2, coe_benchItem3, hp23_rest, hstart, hlastEnd]
    norm_num [windowTrimmedRest, benchLeg2]
  have hb30 : hasRest30 benchmarkToyInstance benchmarkMultiLegShift :=
    ⟨(benchItem2, benchItem3), by simp [shiftConsecPairs_benchmarkMultiLegShift],
      by rw [coe_benchItem2, coe_benchItem3, hp23_rest]; norm_num⟩
  have hbc30 : hasCenteredRest30 benchmarkToyInstance benchmarkMultiLegShift :=
    ⟨(benchItem2, benchItem3), by simp [shiftConsecPairs_benchmarkMultiLegShift],
      by rw [hp23_t3]; norm_num⟩
  have hcap : unpaidCap benchmarkToyInstance benchmarkMultiLegShift = 90 := by
    classical simp [unpaidCap, hb30, hbc30]
  have hunpaid : shiftUnpaidRest benchmarkToyInstance benchmarkMultiLegShift = 55 := by
    classical
    rw [shiftUnpaidRest, rawUnpaidRest, shiftConsecPairs_benchmarkMultiLegShift, hcap]
    simp only [List.map, List.sum_cons, List.sum_nil, hp12_t2, hp23_t2, unpaidStep]
    norm_num
  have hdrive : shiftDriveTime benchmarkToyInstance benchmarkMultiLegShift = 485 := by
    rw [shiftDriveTime, benchmarkMultiLegShift,
      Finset.sum_insert (by simp [ne_of_lt h12, ne_of_lt h13]),
      Finset.sum_insert (by simp [ne_of_lt h23]), Finset.sum_singleton]
    norm_num [BusLeg.duration, benchLeg1, benchLeg2, benchLeg3]
  have hgross : shiftGrossWork benchmarkToyInstance benchmarkMultiLegShift = 580 := by
    rw [shiftGrossWork, dite_eq_left hs, hfirst, hlast]
    change benchmarkToyInstance.startWork benchItem1.1.startPos +
      shiftDriveTime benchmarkToyInstance benchmarkMultiLegShift +
      ((shiftConsecPairs benchmarkToyInstance benchmarkMultiLegShift).map
        (fun p => legRemain benchmarkToyInstance p.1.1 p.2.1 +
          legPassiveRide benchmarkToyInstance p.1.1 p.2.1)).sum +
      benchmarkToyInstance.endWork benchItem3.1.endPos = 580
    rw [hdrive, shiftConsecPairs_benchmarkMultiLegShift]
    simp only [List.map, List.sum_cons, List.sum_nil, coe_benchItem1, coe_benchItem2,
      coe_benchItem3, hp12_rem, hp12_ride, hp23_rem, hp23_ride]
    norm_num [benchLeg1, benchLeg3, benchmarkToyInstance, benchmarkStartWork, benchmarkEndWork]
  have hwork : shiftWorkTime benchmarkToyInstance benchmarkMultiLegShift = 525 := by
    rw [shiftWorkTime, hgross, hunpaid]; norm_num
  have htotRest : shiftTotalRest benchmarkToyInstance benchmarkMultiLegShift = 55 := by
    rw [shiftTotalRest, shiftConsecPairs_benchmarkMultiLegShift]
    simp only [List.map, List.sum_cons, List.sum_nil, coe_benchItem1, coe_benchItem2,
      coe_benchItem3, hp12_rest, hp23_rest]
    norm_num
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [shiftConsecPairs_benchmarkMultiLegShift] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨by norm_num [benchLeg1, benchLeg2], fun _ => ?_⟩
      norm_num [benchLeg1, benchLeg2, benchmarkToyInstance, benchmarkDist]
    · rw [List.mem_singleton.mp hp]
      refine ⟨by norm_num [benchLeg2, benchLeg3], fun _ => ?_⟩
      norm_num [benchLeg2, benchLeg3, benchmarkToyInstance, benchmarkDist]
  · rw [hdrive]; norm_num
  · rw [shiftSpan, dite_eq_left hs, hfirst, hlast]
    norm_num [benchLeg1, benchLeg3, benchmarkToyInstance, benchmarkStartWork, benchmarkEndWork]
  · rw [hwork]; norm_num
  · rw [shiftLegList_benchmarkMultiLegShift]
    simp only [List.map, coe_benchItem1, coe_benchItem2, coe_benchItem3, ValidDriveBlocks,
      validDriveBlocksAux]
    refine ⟨by norm_num [BusLeg.duration, benchLeg1], Or.inl ⟨?_, ?_⟩⟩
    · left; norm_num [legGap, benchLeg1, benchLeg2]
    · refine ⟨by norm_num [BusLeg.duration, benchLeg2], Or.inl ⟨?_, ?_⟩⟩
      · left; norm_num [legGap, benchLeg2, benchLeg3]
      · norm_num [BusLeg.duration, benchLeg3]
  · refine ⟨?_, ?_, ?_⟩
    · classical
      rw [shiftLegList_benchmarkMultiLegShift, hcap]
      dsimp only [validPrefixRestAux]
      rw [coe_benchItem1, coe_benchItem2, coe_benchItem3, hp12_rest, hp23_rest, hp12_t2, hp23_t2,
        hp12_rem, hp23_rem, hp12_ride, hp23_ride]
      norm_num [unpaidStep, BusLeg.duration, benchLeg1, benchLeg2, benchLeg3,
        benchmarkToyInstance, benchmarkStartWork]
    · intro _; exact ⟨hb30, by rw [htotRest]; norm_num⟩
    · rw [hwork, restThreshold2]; intro hgt; linarith

/-- `benchmarkToySolution` is a feasible multi-shift solution of `benchmarkToyInstance`. -/
theorem isFeasibleSolution_benchmarkToySolution :
    IsFeasibleSolution benchmarkToyInstance benchmarkToySolution := by
  intro s hs
  simp only [benchmarkToySolution, Finpartition.ofExistsUnique_parts, Finset.mem_insert,
    Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact isFeasibleShift_benchmarkMultiLegShift
  · refine isFeasibleShift_singleton benchItem4 ?_ ?_
    · norm_num [BusLeg.duration, benchLeg4]
    · norm_num [BusLeg.duration, benchLeg4, benchmarkToyInstance,
        benchmarkStartWork, benchmarkEndWork]

/-- Non-vacuity witness: the feasible solution space of `benchmarkToyInstance` is inhabited by a
concrete multi-shift schedule featuring tour changes, passive rides, and unpaid rest breaks. -/
theorem nonempty_feasibleSolution_benchmarkToyInstance :
    Nonempty {S : Solution benchmarkToyInstance // IsFeasibleSolution benchmarkToyInstance S} :=
  ⟨⟨benchmarkToySolution, isFeasibleSolution_benchmarkToySolution⟩⟩

/-- Every shift in `benchmarkToySolution` incurs strictly positive cost, so the total objective of
`benchmarkToySolution` is strictly positive. -/
theorem objective_benchmarkToySolution_pos :
    0 < objective benchmarkToyInstance benchmarkToySolution := by
  have hmem : benchmarkMultiLegShift ∈ benchmarkToySolution.parts := by
    rw [benchmarkToySolution, Finpartition.ofExistsUnique_parts]
    exact Finset.mem_insert_self _ _
  have hfeas := isFeasibleShift_benchmarkMultiLegShift
  have hlb := shiftCost_ge_two_mul_minPaidWork_add_minLegDuration hfeas.1 hfeas.2.1
  have hmpos : 0 < minLegDuration benchmarkToyInstance :=
    minLegDuration_pos benchmarkToyInstance ⟨benchItem1.1, benchItem1.2⟩
  have hnonneg : ∀ s ∈ benchmarkToySolution.parts, 0 ≤ shiftCost benchmarkToyInstance s := by
    intro s hs
    have hs_feas := isFeasibleSolution_benchmarkToySolution s hs
    have hs_lb := shiftCost_ge_two_mul_minPaidWork_add_minLegDuration hs_feas.1 hs_feas.2.1
    simp only [minPaidWork] at hs_lb
    linarith
  have hle : shiftCost benchmarkToyInstance benchmarkMultiLegShift ≤
      objective benchmarkToyInstance benchmarkToySolution :=
    Finset.single_le_sum hnonneg hmem
  simp only [minPaidWork] at hlb
  linarith

end Papers.arxiv_2505_02485
