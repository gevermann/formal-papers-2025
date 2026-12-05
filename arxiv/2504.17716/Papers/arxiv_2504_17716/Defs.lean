module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bertram, "Online Metric TSP",
   arXiv:2504.17716, https://arxiv.org/abs/2504.17716. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Online Metric TSP

Core definitions, cost functionals, gap counts, optimal offline cost, deterministic and
randomized online algorithm models, and metric $r$-nets for the formalization of
Christian Bertram, *Online Metric TSP* (`arXiv:2504.17716`, Sections 1–3).

## Main definitions

- `IsUniformMetric` and `UniformMetric`: the uniform (discrete) metric space where distinct points
  lie at distance `1` (`main.tex:139-141`).
- `arrayCost`, `partialCost`, `gapCount`, `occupiedCount`: array cost $c(A)$ and gap count $G(A)$
  for full and partially filled size-$n$ arrays (`main.tex:75,240-242`).
- `optSeq`, `optSet`: optimal offline TSP walk cost $\mathrm{OPT}(X)$ for an input sequence or a
  finite subset (`main.tex:145-150`).
- `OnlineMetricTSPAlg`, `FixedOnlineTSPAlg`, `RandOnlineMetricTSPAlg`, `RandFixedOnlineTSPAlg`:
  deterministic and randomized online metric TSP algorithms in the distance-oracle model and in a
  fixed metric space (`main.tex:73-84,143-146`).
- `IsNet`, `increaseNet`: $r$-nets and the `Increase-Net` subroutine (`main.tex:199-208,224-229`).

## Main results

- `optSeq_eq_optSet_image`: $\mathrm{OPT}(X)$ depends only on the underlying set of input points
  (`main.tex:149-150`).
- `gapCount_eq_card_gapEnd`: the number of gaps equals the number of gap right endpoints.
- `increaseNet_isNet`: Lemma `increase-net` (`main.tex:234-237`), generalized to any point `x : M`.
-/

public section

namespace Papers.arxiv_2504_17716

open MeasureTheory

/-! ### Uniform (discrete) metric space -/

/-- A metric space has the *uniform metric* (also known as the discrete metric) if every pair of
distinct points has distance `1` (`main.tex:139-141`). -/
@[expose] def IsUniformMetric (M : Type*) [MetricSpace M] : Prop :=
  ∀ x y : M, x ≠ y → dist x y = 1

/-- Wrapper type endowing any type `α` with the uniform (discrete) metric (`main.tex:139-141`). -/
@[ext] structure UniformMetric (α : Type*) where
  /-- Underlying point in `α`. -/
  val : α

/-- Discrete topological space on `UniformMetric α` used to build its uniform metric. -/
local instance instTopologicalSpaceUniformMetric (α : Type*) :
    TopologicalSpace (UniformMetric α) := ⊥

/-- The uniform (discrete) metric space structure on `UniformMetric α`, where distinct points
have distance `1`. -/
noncomputable instance instMetricSpaceUniformMetric (α : Type*) :
    MetricSpace (UniformMetric α) := by
  classical
  refine MetricSpace.ofDistTopology
    (fun x y : UniformMetric α ↦ if x = y then (0 : ℝ) else 1) ?_ ?_ ?_ ?_ ?_
  · intro x; simp
  · intro x y; by_cases h : x = y <;> simp [h, eq_comm]
  · intro x y z
    by_cases hxz : x = z
    · simp only [hxz, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [hxz, ↓reduceIte]
      by_cases hxy : x = y
      · subst hxy; simp [hxz]
      · by_cases hyz : y = z <;> simp [hxy, hyz, hxz]
  · intro s
    have hopen : IsOpen s := trivial
    refine ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩, fun _ ↦ hopen⟩
    by_cases hxy : x = y
    · exact hxy ▸ hx
    · simp [hxy] at hy
      linarith
  · intro x y h
    by_contra hne
    simp [hne] at h

/-- Distance formula for `UniformMetric α`. -/
theorem dist_uniformMetric {α : Type*} [DecidableEq α] (x y : UniformMetric α) :
    dist x y = if x.val = y.val then 0 else 1 := by
  classical
  change (if x = y then (0 : ℝ) else 1) = _
  by_cases h : x.val = y.val
  · have hxy : x = y := UniformMetric.ext h
    simp [hxy]
  · have hxy : x ≠ y := fun heq ↦ h (congrArg UniformMetric.val heq)
    simp [h, hxy]

/-- `UniformMetric α` satisfies `IsUniformMetric`. -/
theorem isUniformMetric_uniformMetric (α : Type*) : IsUniformMetric (UniformMetric α) := by
  intro x y hne
  classical
  rw [dist_uniformMetric]
  have hval : x.val ≠ y.val := fun h ↦ hne (UniformMetric.ext h)
  simp [hval]

/-! ### Array cost, partially filled arrays, and gaps -/

/-- The TSP walk cost $\sum_{i=1}^{n-1} d(A[i], A[i+1])$ of a full size-$n$ array
(`main.tex:75`). -/
def arrayCost {M : Type*} [PseudoMetricSpace M] {n : ℕ} (A : Fin n → M) : ℝ :=
  ∑ i : Fin n, if h : i.1 + 1 < n then dist (A i) (A ⟨i.1 + 1, h⟩) else 0

/-- Sum expansion of `arrayCost`. -/
theorem arrayCost_eq_sum {M : Type*} [PseudoMetricSpace M] {n : ℕ} (A : Fin n → M) :
    arrayCost A =
      ∑ i : Fin n, if h : i.1 + 1 < n then dist (A i) (A ⟨i.1 + 1, h⟩) else 0 := by
  unfold arrayCost; rfl

/-- `arrayCost` is always nonnegative. -/
theorem arrayCost_nonneg {M : Type*} [PseudoMetricSpace M] {n : ℕ} (A : Fin n → M) :
    0 ≤ arrayCost A := by
  unfold arrayCost
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact dist_nonneg
  · exact le_rfl

/-- `arrayCost` of an empty array is `0`. -/
@[simp] theorem arrayCost_zero {M : Type*} [PseudoMetricSpace M] (A : Fin 0 → M) :
    arrayCost A = 0 := by
  simp [arrayCost]

/-- `arrayCost` of a length-1 array is `0`. -/
@[simp] theorem arrayCost_one {M : Type*} [PseudoMetricSpace M] (A : Fin 1 → M) :
    arrayCost A = 0 := by
  simp [arrayCost]

/-- `arrayCost` agrees with the sum over `Fin (n - 1)` of consecutive distances. -/
theorem arrayCost_eq_sum_pred {M : Type*} [PseudoMetricSpace M] {n : ℕ} (A : Fin n → M) :
    arrayCost A = ∑ i : Fin (n - 1),
      dist (A ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩)
           (A ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) := by
  cases n with
  | zero => simp [arrayCost]
  | succ m =>
    unfold arrayCost
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.1 + 1 < m + 1 := Nat.add_lt_add_right i.2 1
    simp only [Fin.val_castSucc, hi, ↓reduceDIte]
    rfl

/-- Cost $c(A) = \sum_{i \in I} d(A[i], A[i+1])$ of a partially filled size-$n$ array, summed over
adjacent pairs of occupied cells (`main.tex:240-241`). -/
def partialCost {M : Type*} [PseudoMetricSpace M] {n : ℕ} (A : Fin n → Option M) : ℝ :=
  ∑ i : Fin n,
    if h : i.1 + 1 < n then
      match A i, A ⟨i.1 + 1, h⟩ with
      | some x, some y => dist x y
      | _, _ => 0
    else 0

/-- Sum expansion of `partialCost`. -/
theorem partialCost_eq_sum {M : Type*} [PseudoMetricSpace M] {n : ℕ} (A : Fin n → Option M) :
    partialCost A = ∑ i : Fin n,
      if h : i.1 + 1 < n then
        match A i, A ⟨i.1 + 1, h⟩ with
        | some x, some y => dist x y
        | _, _ => 0
      else 0 := by
  unfold partialCost; rfl

/-- `partialCost` of an empty-length (`n = 0`) array is `0`. -/
@[simp] theorem partialCost_zero {M : Type*} [PseudoMetricSpace M] (A : Fin 0 → Option M) :
    partialCost A = 0 := by
  simp [partialCost]

/-- `partialCost` is always nonnegative. -/
theorem partialCost_nonneg {M : Type*} [PseudoMetricSpace M] {n : ℕ} (A : Fin n → Option M) :
    0 ≤ partialCost A := by
  unfold partialCost
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · cases A i <;> cases A ⟨i.1 + 1, _⟩ <;> simp [dist_nonneg]
  · exact le_rfl

/-- `partialCost` of a completely empty array is `0`. -/
@[simp] theorem partialCost_none {M : Type*} [PseudoMetricSpace M] {n : ℕ} :
    partialCost (fun _ : Fin n ↦ (none : Option M)) = 0 := by
  simp [partialCost]

/-- When a partially filled array is full, `partialCost` matches `arrayCost` (`main.tex:241`). -/
@[simp] theorem partialCost_some {M : Type*} [PseudoMetricSpace M] {n : ℕ} (A : Fin n → M) :
    partialCost (fun i ↦ some (A i)) = arrayCost A := by
  unfold partialCost arrayCost
  rfl

/-- Index `i` is the left endpoint of a maximal contiguous empty subarray (gap) of `A`. -/
@[expose] def IsGapStart {α : Type*} {n : ℕ} (A : Fin n → Option α) (i : Fin n) : Prop :=
  (A i).isNone ∧ (0 < i.1 →
    (A ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩).isSome)

/-- Constructor lemma for `IsGapStart`. -/
theorem isGapStart_of_prev_isSome {α : Type*} {n : ℕ} {A : Fin n → Option α} {i : Fin n}
    (hnone : (A i).isNone)
    (hprev : 0 < i.1 → (A ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩).isSome) :
    IsGapStart A i :=
  ⟨hnone, hprev⟩

/-- Index `i` is the right endpoint of a maximal contiguous empty subarray (gap) of `A`. -/
@[expose] def IsGapEnd {α : Type*} {n : ℕ} (A : Fin n → Option α) (i : Fin n) : Prop :=
  (A i).isNone ∧ ∀ h : i.1 + 1 < n, (A ⟨i.1 + 1, h⟩).isSome

instance instDecidablePredIsGapStart {α : Type*} {n : ℕ} (A : Fin n → Option α) :
    DecidablePred (IsGapStart A) := fun i ↦ by
  unfold IsGapStart
  infer_instance

instance instDecidablePredIsGapEnd {α : Type*} {n : ℕ} (A : Fin n → Option α) :
    DecidablePred (IsGapEnd A) := fun i ↦ by
  unfold IsGapEnd
  infer_instance

/-- The number of gaps $G(A)$ in a partially filled array $A$, i.e. the number of maximal
non-empty contiguous empty subarrays of $A$, counted by their unique left endpoints
(`main.tex:242`). -/
def gapCount {α : Type*} {n : ℕ} (A : Fin n → Option α) : ℕ :=
  (Finset.univ.filter (IsGapStart A)).card

/-- The number of occupied (non-empty) cells $|A|$ in a partially filled array $A$
(`main.tex:541`). -/
def occupiedCount {α : Type*} {n : ℕ} (A : Fin n → Option α) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ (A i).isSome)).card

/-- Number of gaps equals the cardinality of the set of gap starts. -/
theorem gapCount_eq_card_gapStart {α : Type*} {n : ℕ} (A : Fin n → Option α) :
    gapCount A = (Finset.univ.filter (IsGapStart A)).card := by
  unfold gapCount; rfl

/-- A zero-length array has `0` gaps. -/
@[simp] theorem gapCount_zero {α : Type*} (A : Fin 0 → Option α) :
    gapCount A = 0 := by
  simp [gapCount]

/-- Occupied count equals the cardinality of the set of occupied cells. -/
theorem occupiedCount_eq_card_isSome {α : Type*} {n : ℕ} (A : Fin n → Option α) :
    occupiedCount A = (Finset.univ.filter (fun i : Fin n ↦ (A i).isSome)).card := by
  unfold occupiedCount; rfl

/-- A zero-length array has `0` occupied cells. -/
@[simp] theorem occupiedCount_zero {α : Type*} (A : Fin 0 → Option α) :
    occupiedCount A = 0 := by
  simp [occupiedCount]

/-- Number of gap starts equals number of gap ends for every partially filled array. -/
theorem gapCount_eq_card_gapEnd {α : Type*} {n : ℕ} (A : Fin n → Option α) :
    gapCount A = (Finset.univ.filter (IsGapEnd A)).card := by
  unfold gapCount
  induction n with
  | zero => simp
  | succ m ih =>
    let A' : Fin m → Option α := fun i ↦ A i.castSucc
    have ih' := ih A'
    have hsplitStart :
        (Finset.univ.filter (IsGapStart A)).card =
          (Finset.univ.filter (IsGapStart A')).card +
          (if IsGapStart A (Fin.last m) then 1 else 0) := by
      have hcard :
          ∀ s : Finset (Fin (m + 1)), s.card =
            (Finset.univ.filter (fun i : Fin m ↦ i.castSucc ∈ s)).card +
            (if Fin.last m ∈ s then 1 else 0) := by
        intro s
        have h1 : s.card = ∑ i : Fin (m + 1), if i ∈ s then (1 : ℕ) else 0 := by
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have h2 :
            (Finset.univ.filter (fun i : Fin m ↦ i.castSucc ∈ s)).card =
              ∑ i : Fin m, if i.castSucc ∈ s then (1 : ℕ) else 0 :=
          Finset.card_filter _ _
        rw [h1, h2, Fin.sum_univ_castSucc]
      rw [hcard]
      congr 1
      · congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsGapStart, A',
          Fin.val_castSucc]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun hpos ↦ h2 hpos⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun hpos ↦ h2 hpos⟩
      · simp
    cases m with
    | zero =>
      apply congrArg Finset.card
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsGapStart, IsGapEnd]
      constructor
      · rintro ⟨h1, _⟩
        exact ⟨h1, fun hlt ↦ absurd hlt (by omega)⟩
      · rintro ⟨h1, _⟩
        exact ⟨h1, fun hlt ↦ absurd hlt (by omega)⟩
    | succ k =>
      have hsplitEnd :
          (Finset.univ.filter (IsGapEnd A)).card +
            (if (A (Fin.last k).castSucc).isNone ∧ (A (Fin.last (k + 1))).isNone then 1 else 0) =
          (Finset.univ.filter (IsGapEnd A')).card +
            (if (A (Fin.last (k + 1))).isNone then 1 else 0) := by
        have hsumA :
            (Finset.univ.filter (IsGapEnd A)).card =
              ∑ i : Fin (k + 2), if IsGapEnd A i then 1 else 0 :=
          Finset.card_filter _ _
        have hsumA' :
            (Finset.univ.filter (IsGapEnd A')).card =
              ∑ i : Fin (k + 1), if IsGapEnd A' i then 1 else 0 :=
          Finset.card_filter _ _
        rw [hsumA, hsumA', Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hprefix :
            ∑ i : Fin k, (if IsGapEnd A i.castSucc.castSucc then (1 : ℕ) else 0) =
            ∑ i : Fin k, (if IsGapEnd A' i.castSucc then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hiff : IsGapEnd A i.castSucc.castSucc ↔ IsGapEnd A' i.castSucc := by
            simp only [IsGapEnd, A', Fin.val_castSucc]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨h1, fun hlt ↦ h2 (Nat.lt_succ_of_lt hlt)⟩
            · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ ↦ h2 (Nat.add_lt_add_right i.2 1)⟩
          simp [hiff]
        rw [hprefix]
        have hlastA : IsGapEnd A (Fin.last (k + 1)) ↔ (A (Fin.last (k + 1))).isNone := by
          simp [IsGapEnd]
        have hlastA' : IsGapEnd A' (Fin.last k) ↔ (A (Fin.last k).castSucc).isNone := by
          simp [IsGapEnd, A']
        have hpenA :
            IsGapEnd A (Fin.last k).castSucc ↔
              (A (Fin.last k).castSucc).isNone ∧ (A (Fin.last (k + 1))).isSome := by
          simp only [IsGapEnd, Fin.val_castSucc, Fin.val_last]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, h2 (Nat.lt_succ_self (k + 1))⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ ↦ h2⟩
        simp only [hlastA, hlastA', hpenA]
        cases A (Fin.last k).castSucc <;> cases A (Fin.last (k + 1)) <;> simp
      have hstartLast :
          IsGapStart A (Fin.last (k + 1)) ↔
            (A (Fin.last (k + 1))).isNone ∧ (A (Fin.last k).castSucc).isSome := by
        simp only [IsGapStart, Fin.val_last]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2 (Nat.succ_pos k)⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ ↦ h2⟩
      rw [hsplitStart, ih']
      simp only [hstartLast]
      cases h1 : A (Fin.last k).castSucc <;> cases h2 : A (Fin.last (k + 1)) <;>
        simp [h1, h2] at hsplitEnd ⊢ <;> omega

/-- An empty array of positive length has exactly `1` gap. -/
theorem gapCount_empty {α : Type*} {n : ℕ} (hn : 0 < n) :
    gapCount (fun _ : Fin n ↦ (none : Option α)) = 1 := by
  unfold gapCount
  have hfilter :
      Finset.univ.filter (IsGapStart (fun _ : Fin n ↦ (none : Option α))) = {⟨0, hn⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, IsGapStart,
      Option.isNone_none, Option.isSome_none, Bool.false_eq_true]
    constructor
    · intro h
      ext
      by_contra hne
      exact h (Nat.pos_of_ne_zero hne)
    · rintro rfl hpos
      exact absurd hpos (Nat.lt_irrefl 0)
  rw [hfilter, Finset.card_singleton]

/-- A full array has `0` gaps. -/
@[simp] theorem gapCount_some {α : Type*} {n : ℕ} (A : Fin n → α) :
    gapCount (fun i ↦ some (A i)) = 0 := by
  simp [gapCount, IsGapStart]

/-- If an array has an empty cell, it has at least `1` gap. -/
theorem gapCount_pos_of_exists_none {α : Type*} {n : ℕ} {A : Fin n → Option α}
    (h : ∃ i : Fin n, A i = none) : 0 < gapCount A := by
  classical
  have hne : (Finset.univ.filter fun i : Fin n ↦ (A i).isNone).Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hi]⟩⟩
  let i₀ := (Finset.univ.filter fun i : Fin n ↦ (A i).isNone).min' hne
  have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin n ↦ (A i).isNone) :=
    Finset.min'_mem _ hne
  have hi₀_none : (A i₀).isNone = true := (Finset.mem_filter.mp hi₀_mem).2
  have hi₀_start : IsGapStart A i₀ := by
    refine ⟨hi₀_none, fun hpos ↦ ?_⟩
    let j : Fin n := ⟨i₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i₀.2⟩
    have hj_lt : j < i₀ := by
      change i₀.1 - 1 < i₀.1
      omega
    have hj_not_none : ¬(A j).isNone = true := by
      intro hj_none
      have hle : i₀ ≤ j :=
        Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_none⟩)
      exact not_lt_of_ge hle hj_lt
    cases hAj : A j with
    | none => simp [hAj] at hj_not_none
    | some _ => rfl
  exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_start⟩⟩

/-- Every array with at least `2` gaps contains at least one occupied cell. -/
theorem occupiedCount_pos_of_two_le_gapCount {α : Type*} {n : ℕ} {A : Fin n → Option α}
    (hG : 2 ≤ gapCount A) : 0 < occupiedCount A := by
  by_contra hzero
  have hallNone : ∀ i : Fin n, A i = none := by
    intro i
    cases hAi : A i with
    | none => rfl
    | some x =>
      have hpos : 0 < occupiedCount A :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hAi]⟩⟩
      exact absurd hpos hzero
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    simp [gapCount] at hG
  have hAeq : A = fun _ : Fin n ↦ none := funext hallNone
  rw [hAeq, gapCount_empty hn] at hG
  omega

/-- The sum of `occupiedCount` and the number of empty cells equals `n`. -/
theorem occupiedCount_add_empty_eq {α : Type*} {n : ℕ} (A : Fin n → Option α) :
    occupiedCount A + (Finset.univ.filter fun i : Fin n ↦ (A i).isNone).card = n := by
  unfold occupiedCount
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin n ↦ (A i).isSome)
      (Finset.univ.filter fun i : Fin n ↦ (A i).isNone) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    cases hAi : A i <;> simp [hAi] at h1 h2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion :
      (Finset.univ.filter fun i : Fin n ↦ (A i).isSome) ∪
      (Finset.univ.filter fun i : Fin n ↦ (A i).isNone) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases A i <;> simp
  rw [hunion, Finset.card_univ, Fintype.card_fin]

/-! ### List walk cost and optimal offline TSP cost `OPT` -/

/-- Length of a walk given as a list of points in a pseudometric space. -/
@[expose] def listWalkCost {M : Type*} [PseudoMetricSpace M] : List M → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: L => dist x y + listWalkCost (y :: L)

/-- `listWalkCost` of the empty walk is `0`. -/
theorem listWalkCost_nil {M : Type*} [PseudoMetricSpace M] :
    listWalkCost ([] : List M) = 0 := rfl

/-- `listWalkCost` of a singleton walk is `0`. -/
theorem listWalkCost_singleton {M : Type*} [PseudoMetricSpace M] (x : M) :
    listWalkCost [x] = 0 := rfl

/-- Step equation for `listWalkCost` on a walk of length at least `2`. -/
theorem listWalkCost_cons_cons {M : Type*} [PseudoMetricSpace M] (x y : M) (L : List M) :
    listWalkCost (x :: y :: L) = dist x y + listWalkCost (y :: L) := rfl

/-- `listWalkCost` is always nonnegative. -/
theorem listWalkCost_nonneg {M : Type*} [PseudoMetricSpace M] (L : List M) :
    0 ≤ listWalkCost L := by
  induction L with
  | nil => simp [listWalkCost]
  | cons x xs ih =>
    cases xs with
    | nil => simp [listWalkCost]
    | cons y ys =>
      simp only [listWalkCost]
      exact add_nonneg dist_nonneg ih

/-- Triangle inequality for deleting an interior element from a walk. -/
private theorem listWalkCost_drop_mid_le {M : Type*} [PseudoMetricSpace M]
    (x y : M) (L : List M) :
    listWalkCost (x :: L) ≤ dist x y + listWalkCost (y :: L) := by
  cases L with
  | nil =>
    simp only [listWalkCost, add_zero]
    exact dist_nonneg
  | cons z zs =>
    simp only [listWalkCost]
    linarith [dist_triangle x y z]

/-- Prepending a point preserves the sublist inequality for `listWalkCost`. -/
private theorem listWalkCost_cons_sublist_le {M : Type*} [PseudoMetricSpace M]
    {L₁ L₂ : List M} (h : L₁.Sublist L₂) (a : M) :
    listWalkCost (a :: L₁) ≤ listWalkCost (a :: L₂) := by
  induction h generalizing a with
  | slnil => exact le_rfl
  | @cons l₁ l₂ b _ ih =>
    exact le_trans (ih a) (listWalkCost_drop_mid_le a b l₂)
  | @cons_cons l₁ l₂ b _ ih =>
    simp only [listWalkCost]
    linarith [ih b]

/-- Passing to any sublist never increases `listWalkCost` (triangle inequality). -/
theorem listWalkCost_sublist_le {M : Type*} [PseudoMetricSpace M] {L₁ L₂ : List M}
    (h : L₁.Sublist L₂) : listWalkCost L₁ ≤ listWalkCost L₂ := by
  induction h with
  | slnil => exact le_rfl
  | @cons l₁ l₂ a _ ih =>
    cases l₂ with
    | nil => exact ih
    | cons b bs =>
      simp only [listWalkCost]
      linarith [dist_nonneg (x := a) (y := b)]
  | @cons_cons l₁ l₂ a hsub _ =>
    exact listWalkCost_cons_sublist_le hsub a

/-- `listWalkCost` of `List.ofFn A` equals `arrayCost A`. -/
theorem listWalkCost_ofFn {M : Type*} [PseudoMetricSpace M] {n : ℕ} (A : Fin n → M) :
    listWalkCost (List.ofFn A) = arrayCost A := by
  induction n with
  | zero => simp [listWalkCost, arrayCost]
  | succ m ih =>
    cases m with
    | zero => simp [listWalkCost, arrayCost]
    | succ k =>
      rw [List.ofFn_succ, List.ofFn_succ]
      simp only [listWalkCost]
      have ih' := ih (fun i : Fin (k + 1) ↦ A i.succ)
      rw [List.ofFn_succ] at ih'
      rw [ih']
      have hcost :
          arrayCost A =
            dist (A 0) (A (Fin.succ 0)) + arrayCost (fun i : Fin (k + 1) ↦ A i.succ) := by
        unfold arrayCost
        rw [Fin.sum_univ_succ]
        have h0 : (0 : Fin (k + 2)).1 + 1 < k + 2 := Nat.succ_lt_succ (Nat.succ_pos k)
        simp only [h0, ↓reduceDIte]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i.1 + 1 < k + 1
        · have hi' : i.succ.1 + 1 < k + 2 := Nat.add_lt_add_right hi 1
          simp only [hi, hi', ↓reduceDIte]
          rfl
        · have hi' : ¬(i.succ.1 + 1 < k + 2) := fun h ↦ hi (Nat.lt_of_add_lt_add_right h)
          simp only [hi, hi', ↓reduceDIte]
      rw [hcost]

/-- Optimal offline TSP cost $\mathrm{OPT}(X)$ of an input sequence `x : Fin n → M`, minimized
over all bijections from input indices to array cells (`main.tex:145-148`). -/
noncomputable def optSeq {M : Type*} [PseudoMetricSpace M] {n : ℕ} (x : Fin n → M) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin n) ↦ arrayCost (x ∘ σ))

/-- `optSeq` is at most the cost of any permutation of `x`. -/
theorem optSeq_le_arrayCost {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (x : Fin n → M) (σ : Equiv.Perm (Fin n)) :
    optSeq x ≤ arrayCost (x ∘ σ) :=
  Finset.inf'_le (f := fun τ : Equiv.Perm (Fin n) ↦ arrayCost (x ∘ τ)) (Finset.mem_univ σ)

/-- There exists a permutation achieving `optSeq x`. -/
theorem exists_perm_arrayCost_eq_optSeq {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (x : Fin n → M) :
    ∃ σ : Equiv.Perm (Fin n), arrayCost (x ∘ σ) = optSeq x := by
  obtain ⟨σ, _, hσ⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun τ : Equiv.Perm (Fin n) ↦ arrayCost (x ∘ τ))
  exact ⟨σ, hσ.symm⟩

/-- `optSeq` is nonnegative. -/
theorem optSeq_nonneg {M : Type*} [PseudoMetricSpace M] {n : ℕ} (x : Fin n → M) :
    0 ≤ optSeq x := by
  obtain ⟨σ, hσ⟩ := exists_perm_arrayCost_eq_optSeq x
  rw [← hσ]
  exact arrayCost_nonneg _

/-- `optSeq` is invariant under precomposition by a bijection `e : Fin n ≃ Fin n`. -/
theorem optSeq_comp_equiv {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (x : Fin n → M) (e : Equiv.Perm (Fin n)) :
    optSeq (x ∘ e) = optSeq x := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_perm_arrayCost_eq_optSeq x
    rw [← hσ]
    have h := optSeq_le_arrayCost (x ∘ e) (e.symm * σ)
    convert h using 2
    ext i
    simp [Function.comp]
  · obtain ⟨σ, hσ⟩ := exists_perm_arrayCost_eq_optSeq (x ∘ e)
    rw [← hσ]
    exact optSeq_le_arrayCost x (e * σ)

/-- `optSeq` agrees for two sequences with identical pairwise distances. -/
theorem optSeq_congr_dist {M₁ M₂ : Type*} [PseudoMetricSpace M₁] [PseudoMetricSpace M₂] {n : ℕ}
    {x₁ : Fin n → M₁} {x₂ : Fin n → M₂}
    (hdist : ∀ i j : Fin n, dist (x₁ i) (x₁ j) = dist (x₂ i) (x₂ j)) :
    optSeq x₁ = optSeq x₂ := by
  have hcost : ∀ σ : Equiv.Perm (Fin n), arrayCost (x₁ ∘ σ) = arrayCost (x₂ ∘ σ) := by
    intro σ
    unfold arrayCost
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · exact hdist (σ i) (σ ⟨i.1 + 1, _⟩)
    · rfl
  unfold optSeq
  congr 1
  ext σ
  exact hcost σ

/-- Optimal offline TSP cost $\mathrm{OPT}(S)$ of a finite subset $S \subseteq M$, defined as the
minimum walk cost over all orderings of $S$ (`main.tex:149-150`). -/
noncomputable def optSet {M : Type*} [PseudoMetricSpace M] (S : Finset M) : ℝ :=
  optSeq (fun i : Fin S.card ↦ (S.equivFin.symm i).1)

/-- `optSet` is nonnegative. -/
theorem optSet_nonneg {M : Type*} [PseudoMetricSpace M] (S : Finset M) : 0 ≤ optSet S :=
  optSeq_nonneg _

/-- `optSet` of the empty set is `0`. -/
@[simp] theorem optSet_empty {M : Type*} [PseudoMetricSpace M] :
    optSet (∅ : Finset M) = 0 := by
  unfold optSet
  obtain ⟨σ, hσ⟩ := exists_perm_arrayCost_eq_optSeq
    (fun i : Fin (∅ : Finset M).card ↦ ((∅ : Finset M).equivFin.symm i).1)
  rw [← hσ]
  simp [arrayCost]

/-- `optSet` equals `optSeq` for any enumeration `e : Fin S.card ≃ ↥S`. -/
theorem optSet_eq_optSeq_of_equiv {M : Type*} [PseudoMetricSpace M]
    (S : Finset M) (e : Fin S.card ≃ ↥S) :
    optSet S = optSeq (fun i : Fin S.card ↦ (e i).1) := by
  unfold optSet
  let τ : Equiv.Perm (Fin S.card) := e.trans S.equivFin
  have hcomp :
      (fun i : Fin S.card ↦ (S.equivFin.symm i).1) =
        (fun i : Fin S.card ↦ (e i).1) ∘ τ.symm := by
    ext i
    simp [τ, Function.comp]
  rw [hcomp, optSeq_comp_equiv]

/-- Any walk `L` visiting all elements of `S` has cost at least `optSet S` (`main.tex:149`). -/
theorem optSet_le_listWalkCost {M : Type*} [PseudoMetricSpace M] (S : Finset M) (L : List M)
    (hcov : ∀ x ∈ S, x ∈ L) : optSet S ≤ listWalkCost L := by
  classical
  let L₁ : List M := L.filter (fun x ↦ decide (x ∈ S))
  let L₂ : List M := L₁.dedup
  have hsub1 : L₁.Sublist L := List.filter_sublist
  have hsub2 : L₂.Sublist L₁ := List.dedup_sublist L₁
  have hnodup : L₂.Nodup := List.nodup_dedup L₁
  have hmem : ∀ x : M, x ∈ L₂ ↔ x ∈ S := by
    intro x
    simp only [L₂, L₁, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun hx ↦ ⟨hcov x hx, hx⟩⟩
  have htoFinset : L₂.toFinset = S := by
    ext x
    simp [List.mem_toFinset, hmem]
  have hlen : L₂.length = S.card := by
    rw [← htoFinset, List.toFinset_card_of_nodup hnodup]
  let f : Fin S.card → ↥S := fun i ↦
    ⟨L₂[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm), (hmem _).mp (List.getElem_mem _)⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hval :
        L₂[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm) =
        L₂[j.1]'(Nat.lt_of_lt_of_eq j.2 hlen.symm) :=
      congrArg Subtype.val hij
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hval
    exact Fin.ext hidx
  have hcard : Fintype.card (Fin S.card) = Fintype.card ↥S := by
    simp
  let e : Fin S.card ≃ ↥S := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, hcard⟩)
  rw [optSet_eq_optSeq_of_equiv S e]
  have hle_perm : optSeq (fun i : Fin S.card ↦ (e i).1) ≤
      arrayCost (fun i : Fin S.card ↦ (e i).1) := by
    simpa using optSeq_le_arrayCost (fun i : Fin S.card ↦ (e i).1) 1
  have hofFn : List.ofFn (fun i : Fin S.card ↦ (e i).1) = L₂ := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp [e, f]
  calc
    optSeq (fun i : Fin S.card ↦ (e i).1)
      ≤ arrayCost (fun i : Fin S.card ↦ (e i).1) := hle_perm
    _ = listWalkCost (List.ofFn (fun i : Fin S.card ↦ (e i).1)) := (listWalkCost_ofFn _).symm
    _ = listWalkCost L₂ := by rw [hofFn]
    _ ≤ listWalkCost L₁ := listWalkCost_sublist_le hsub2
    _ ≤ listWalkCost L := listWalkCost_sublist_le hsub1

/-- `listWalkCost` is unchanged when each element is repeated a positive number of times. -/
private theorem listWalkCost_flatMap_replicate {M : Type*} [PseudoMetricSpace M]
    (L : List M) (c : M → ℕ) (hc : ∀ x ∈ L, 0 < c x) :
    listWalkCost (L.flatMap fun x ↦ List.replicate (c x) x) = listWalkCost L := by
  have hrep : ∀ (k : ℕ) (x : M) (R : List M),
      listWalkCost (List.replicate (k + 1) x ++ R) = listWalkCost (x :: R) := by
    intro k
    induction k with
    | zero => intro x R; simp
    | succ m ihm =>
      intro x R
      change listWalkCost (x :: (List.replicate (m + 1) x ++ R)) = _
      have hne : List.replicate (m + 1) x ++ R = x :: (List.replicate m x ++ R) := rfl
      rw [hne]
      simp only [listWalkCost, dist_self, zero_add]
      exact ihm x R
  induction L with
  | nil => simp [listWalkCost]
  | cons a t ih =>
    have ha : 0 < c a := hc a List.mem_cons_self
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    rw [List.flatMap_cons, hk, hrep]
    cases t with
    | nil => simp [listWalkCost]
    | cons b bs =>
      have hb : 0 < c b := hc b (List.mem_cons_of_mem a List.mem_cons_self)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
      have iht := ih (fun y hy ↦ hc y (List.mem_cons_of_mem a hy))
      rw [List.flatMap_cons, hm] at iht ⊢
      have hhead : List.replicate (m + 1) b ++ (bs.flatMap fun x ↦ List.replicate (c x) x) =
          b :: (List.replicate m b ++ (bs.flatMap fun x ↦ List.replicate (c x) x)) := rfl
      rw [hhead]
      simp only [listWalkCost]
      rw [← hhead, hrep]
      rw [hrep] at iht
      rw [iht]

/-- $\mathrm{OPT}(X)$ of an input sequence equals $\mathrm{OPT}(\mathrm{image}(X))$
(`main.tex:149-150`). -/
theorem optSeq_eq_optSet_image {M : Type*} [PseudoMetricSpace M] [DecidableEq M] {n : ℕ}
    (x : Fin n → M) :
    optSeq x = optSet (Finset.univ.image x) := by
  let S := Finset.univ.image x
  apply le_antisymm
  · obtain ⟨τ, hτ⟩ := exists_perm_arrayCost_eq_optSeq
      (fun i : Fin S.card ↦ (S.equivFin.symm i).1)
    let e : Fin S.card ≃ ↥S := τ.trans S.equivFin.symm
    have hopt_eq : optSet S = arrayCost (fun i : Fin S.card ↦ (e i).1) := by
      unfold optSet
      rw [← hτ]
      rfl
    let L_idx : List (Fin n) :=
      (List.finRange S.card).flatMap fun b ↦
        (List.finRange n).filter fun k ↦ decide (x k = (e b).1)
    have hperm : L_idx.Perm (List.finRange n) := by
      rw [List.perm_iff_count]
      intro k
      have hkS : x k ∈ S := Finset.mem_image_of_mem x (Finset.mem_univ k)
      let b₀ : Fin S.card := e.symm ⟨x k, hkS⟩
      have hcount_flat :
          L_idx.count k =
            ((List.finRange S.card).map fun b ↦
              ((List.finRange n).filter fun j ↦ decide (x j = (e b).1)).count k).sum := by
        rw [List.count_flatMap]
        rfl
      rw [hcount_flat]
      have hterm : ∀ b : Fin S.card,
          ((List.finRange n).filter fun j ↦ decide (x j = (e b).1)).count k =
            if b = b₀ then 1 else 0 := by
        intro b
        by_cases hbb : b = b₀
        · rw [hbb]
          have hval : x k = (e b₀).1 := by simp [b₀]
          rw [List.count_filter]
          · simp [List.count_finRange]
          · simp [hval]
        · have hne : x k ≠ (e b).1 := by
            intro heq
            apply hbb
            apply e.injective
            ext
            simpa [b₀] using heq.symm
          rw [List.count_eq_zero.mpr (fun hm ↦ hne (by simpa using (List.mem_filter.mp hm).2))]
          simp [hbb]
      have hmap :
          ((List.finRange S.card).map fun b ↦
            ((List.finRange n).filter fun j ↦ decide (x j = (e b).1)).count k) =
          (List.finRange S.card).map fun b ↦ if b = b₀ then 1 else 0 :=
        List.map_congr_left fun b _ ↦ hterm b
      rw [hmap, List.count_finRange]
      have hsum :
          ((List.finRange S.card).map fun b ↦ if b = b₀ then (1 : ℕ) else 0).sum =
            ∑ b : Fin S.card, if b = b₀ then (1 : ℕ) else 0 := by
        rw [← Fin.sum_univ_def]
      rw [hsum, Finset.sum_ite_eq']
      simp
    have hlen : L_idx.length = n := by
      simpa using hperm.length_eq
    have hnodup : L_idx.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
    let f : Fin n → Fin n := fun i ↦ L_idx[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)
    have hf_inj : Function.Injective f := by
      intro i j hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
    let σ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
    have hofFn : List.ofFn (x ∘ σ) = L_idx.map x := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 h2
        simp [σ, f]
    let c : M → ℕ := fun y ↦ ((List.finRange n).filter fun k ↦ decide (x k = y)).length
    have hmap_eq :
        L_idx.map x = (List.ofFn (fun b : Fin S.card ↦ (e b).1)).flatMap
          (fun y ↦ List.replicate (c y) y) := by
      simp only [L_idx, List.map_flatMap, List.ofFn_eq_map, List.flatMap_map]
      congr 1
      funext b
      have hconst : ∀ k ∈ (List.finRange n).filter (fun k ↦ decide (x k = (e b).1)),
          x k = (e b).1 := by
        intro k hk
        simpa using (List.mem_filter.mp hk).2
      rw [List.eq_replicate_iff]
      refine ⟨by simp [c], ?_⟩
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
      exact hconst k hk
    have hc_pos : ∀ y ∈ List.ofFn (fun b : Fin S.card ↦ (e b).1), 0 < c y := by
      intro y hy
      obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hy
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e b).2
      exact List.length_pos_iff.mpr (List.ne_nil_of_mem
        (List.mem_filter.mpr ⟨List.mem_finRange k, by simp [hk]⟩))
    calc
      optSeq x ≤ arrayCost (x ∘ σ) := optSeq_le_arrayCost x σ
      _ = listWalkCost (List.ofFn (x ∘ σ)) := (listWalkCost_ofFn _).symm
      _ = listWalkCost (L_idx.map x) := by rw [hofFn]
      _ = listWalkCost (List.ofFn (fun b : Fin S.card ↦ (e b).1)) := by
            rw [hmap_eq, listWalkCost_flatMap_replicate _ _ hc_pos]
      _ = arrayCost (fun b : Fin S.card ↦ (e b).1) := listWalkCost_ofFn _
      _ = optSet S := hopt_eq.symm
  · obtain ⟨σ, hσ⟩ := exists_perm_arrayCost_eq_optSeq x
    rw [← hσ, ← listWalkCost_ofFn]
    refine optSet_le_listWalkCost S (List.ofFn (x ∘ σ)) fun y hy ↦ ?_
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    exact List.mem_ofFn.mpr ⟨σ.symm k, by simp⟩

/-- Monotonicity of `optSet` under subset inclusion (`main.tex:217,333`). -/
theorem optSet_mono {M : Type*} [PseudoMetricSpace M] {S₁ S₂ : Finset M} (h : S₁ ⊆ S₂) :
    optSet S₁ ≤ optSet S₂ := by
  obtain ⟨σ, hσ⟩ := exists_perm_arrayCost_eq_optSeq
    (fun i : Fin S₂.card ↦ (S₂.equivFin.symm i).1)
  have hopt : optSet S₂ = listWalkCost (List.ofFn ((fun i ↦ (S₂.equivFin.symm i).1) ∘ σ)) := by
    unfold optSet
    rw [← hσ, listWalkCost_ofFn]
  rw [hopt]
  refine optSet_le_listWalkCost S₁ _ fun y hy ↦ ?_
  have hy₂ : y ∈ S₂ := h hy
  exact List.mem_ofFn.mpr ⟨σ.symm (S₂.equivFin ⟨y, hy₂⟩), by simp⟩

/-- If `x` and `y` both belong to a list `L`, then either `[x, y]` or `[y, x]` is a sublist
of `L` (when `x ≠ y`). -/
private theorem pair_sublist_of_mem {α : Type*} {x y : α} {L : List α}
    (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) :
    [x, y].Sublist L ∨ [y, x].Sublist L := by
  induction L with
  | nil => cases hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | hxt
    · rcases List.mem_cons.mp hy with hyx | hyt
      · exact absurd hyx.symm hne
      · exact Or.inl (List.Sublist.cons_cons x (List.singleton_sublist.mpr hyt))
    · rcases List.mem_cons.mp hy with rfl | hyt
      · exact Or.inr (List.Sublist.cons_cons y (List.singleton_sublist.mpr hxt))
      · rcases ih hxt hyt with h1 | h2
        · exact Or.inl (List.Sublist.cons a h1)
        · exact Or.inr (List.Sublist.cons a h2)

/-- Distance between any two points of `S` is at most `optSet S`. -/
theorem dist_le_optSet {M : Type*} [PseudoMetricSpace M] {S : Finset M} {x y : M}
    (hx : x ∈ S) (hy : y ∈ S) : dist x y ≤ optSet S := by
  by_cases hxy : x = y
  · subst hxy; simpa using optSet_nonneg S
  · obtain ⟨σ, hσ⟩ := exists_perm_arrayCost_eq_optSeq
      (fun i : Fin S.card ↦ (S.equivFin.symm i).1)
    let L : List M := List.ofFn ((fun i : Fin S.card ↦ (S.equivFin.symm i).1) ∘ σ)
    have hopt : optSet S = listWalkCost L := by
      unfold optSet
      rw [← hσ, listWalkCost_ofFn]
    have hxL : x ∈ L := List.mem_ofFn.mpr ⟨σ.symm (S.equivFin ⟨x, hx⟩), by simp⟩
    have hyL : y ∈ L := List.mem_ofFn.mpr ⟨σ.symm (S.equivFin ⟨y, hy⟩), by simp⟩
    rw [hopt]
    rcases pair_sublist_of_mem hxL hyL hxy with hsub | hsub
    · simpa [listWalkCost] using listWalkCost_sublist_le hsub
    · simpa [listWalkCost, dist_comm] using listWalkCost_sublist_le hsub

/-- Distance between any two entries of a sequence `x` is at most `optSeq x`. -/
theorem dist_le_optSeq {M : Type*} [PseudoMetricSpace M] {n : ℕ} (x : Fin n → M) (i j : Fin n) :
    dist (x i) (x j) ≤ optSeq x := by
  classical
  rw [optSeq_eq_optSet_image]
  exact dist_le_optSet (Finset.mem_image_of_mem x (Finset.mem_univ i))
    (Finset.mem_image_of_mem x (Finset.mem_univ j))

/-! ### Online algorithm models (distance-oracle and fixed metric space) -/

/-- A distance matrix `D : Fin n → Fin n → ℝ` is a valid pseudometric matrix on `Fin n`. -/
@[expose] def IsPseudoMetricMatrix {n : ℕ} (D : Fin n → Fin n → ℝ) : Prop :=
  (∀ i, D i i = 0) ∧ (∀ i j, D i j = D j i) ∧ (∀ i j k, D i k ≤ D i j + D j k)

/-- Entries of a pseudometric matrix are nonnegative. -/
theorem IsPseudoMetricMatrix.nonneg {n : ℕ} {D : Fin n → Fin n → ℝ}
    (hD : IsPseudoMetricMatrix D) (i j : Fin n) : 0 ≤ D i j := by
  have h1 := hD.2.2 i j i
  rw [hD.1 i, hD.2.1 j i] at h1
  linarith

/-- Pairwise distance matrix induced by a sequence `x : Fin n → M`. -/
@[expose] def distMatrix {M : Type*} [PseudoMetricSpace M] {n : ℕ} (x : Fin n → M) :
    Fin n → Fin n → ℝ :=
  fun i j ↦ dist (x i) (x j)

/-- Entrywise formula for `distMatrix`. -/
theorem distMatrix_apply {M : Type*} [PseudoMetricSpace M] {n : ℕ} (x : Fin n → M)
    (i j : Fin n) : distMatrix x i j = dist (x i) (x j) := rfl

/-- `distMatrix x` is always a pseudometric matrix. -/
theorem isPseudoMetricMatrix_distMatrix {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (x : Fin n → M) : IsPseudoMetricMatrix (distMatrix x) :=
  ⟨fun i ↦ dist_self (x i), fun i j ↦ dist_comm (x i) (x j),
   fun i j k ↦ dist_triangle (x i) (x j) (x k)⟩

/-- Restriction of a distance matrix `D` to the prefix `0, ..., k`. -/
@[expose] def prefixDistMatrix {n : ℕ} (D : Fin n → Fin n → ℝ) (k : Fin n) :
    Fin (k.1 + 1) → Fin (k.1 + 1) → ℝ :=
  fun i j ↦ D ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩

/-- Entrywise formula for `prefixDistMatrix`. -/
theorem prefixDistMatrix_apply {n : ℕ} (D : Fin n → Fin n → ℝ) (k : Fin n)
    (i j : Fin (k.1 + 1)) :
    prefixDistMatrix D k i j =
      D ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩ := rfl

/-- Prefix restriction of a pseudometric matrix is a pseudometric matrix. -/
theorem isPseudoMetricMatrix_prefix {n : ℕ} {D : Fin n → Fin n → ℝ}
    (hD : IsPseudoMetricMatrix D) (k : Fin n) :
    IsPseudoMetricMatrix (prefixDistMatrix D k) :=
  ⟨fun _ ↦ hD.1 _, fun _ _ ↦ hD.2.1 _ _, fun _ _ _ ↦ hD.2.2 _ _ _⟩

/-- A deterministic online algorithm for general online metric TSP on `n` points in the
distance-oracle model: upon receiving the `k`-th point, the algorithm sees only the pairwise
distances among the first `k + 1` points and irrevocably assigns it to an unused cell in `Fin n`
(`main.tex:73-84`). -/
structure OnlineMetricTSPAlg (n : ℕ) where
  /-- Irrevocable array cell chosen for the `k`-th arriving point given prefix distances. -/
  place : (k : Fin n) → (Fin (k.1 + 1) → Fin (k.1 + 1) → ℝ) → Fin n
  /-- Every valid metric input produces an injective (hence bijective) assignment to cells. -/
  injective : ∀ (D : Fin n → Fin n → ℝ), IsPseudoMetricMatrix D →
    Function.Injective (fun k : Fin n ↦ place k (prefixDistMatrix D k))

/-- Placement permutation of `A : OnlineMetricTSPAlg n` on a valid pseudometric matrix `D`. -/
noncomputable def OnlineMetricTSPAlg.permOfMatrix {n : ℕ} (A : OnlineMetricTSPAlg n)
    (D : Fin n → Fin n → ℝ) (hD : IsPseudoMetricMatrix D) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun k : Fin n ↦ A.place k (prefixDistMatrix D k))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨A.injective D hD, rfl⟩)

/-- Cost of `A : OnlineMetricTSPAlg n` evaluated directly on a pseudometric matrix `D`. -/
noncomputable def OnlineMetricTSPAlg.costOfMatrix {n : ℕ} (A : OnlineMetricTSPAlg n)
    (D : Fin n → Fin n → ℝ) (hD : IsPseudoMetricMatrix D) : ℝ :=
  let σ := A.permOfMatrix D hD
  ∑ i : Fin n, if h : i.1 + 1 < n then D (σ.symm i) (σ.symm ⟨i.1 + 1, h⟩) else 0

/-- Placement permutation of `A : OnlineMetricTSPAlg n` on an input sequence `x : Fin n → M`. -/
noncomputable def OnlineMetricTSPAlg.placePerm {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (A : OnlineMetricTSPAlg n) (x : Fin n → M) : Equiv.Perm (Fin n) :=
  A.permOfMatrix (distMatrix x) (isPseudoMetricMatrix_distMatrix x)

/-- Final filled array produced by `A : OnlineMetricTSPAlg n` on `x : Fin n → M`. -/
noncomputable def OnlineMetricTSPAlg.finalArray {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (A : OnlineMetricTSPAlg n) (x : Fin n → M) : Fin n → M :=
  fun j ↦ x ((A.placePerm x).symm j)

/-- Cost of `A : OnlineMetricTSPAlg n` on `x : Fin n → M`. -/
noncomputable def OnlineMetricTSPAlg.algCost {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (A : OnlineMetricTSPAlg n) (x : Fin n → M) : ℝ :=
  arrayCost (A.finalArray x)

/-- Evaluation of `OnlineMetricTSPAlg.placePerm` at step `k`. -/
theorem OnlineMetricTSPAlg.placePerm_apply {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (A : OnlineMetricTSPAlg n) (x : Fin n → M) (k : Fin n) :
    A.placePerm x k = A.place k (prefixDistMatrix (distMatrix x) k) := by
  unfold OnlineMetricTSPAlg.placePerm OnlineMetricTSPAlg.permOfMatrix
  rfl

/-- Evaluation of `OnlineMetricTSPAlg.finalArray` at cell `j`. -/
theorem OnlineMetricTSPAlg.finalArray_apply {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (A : OnlineMetricTSPAlg n) (x : Fin n → M) (j : Fin n) :
    A.finalArray x j = x ((A.placePerm x).symm j) := by
  unfold OnlineMetricTSPAlg.finalArray; rfl

/-- `OnlineMetricTSPAlg.finalArray` places `x k` at cell
`A.place k (prefixDistMatrix (distMatrix x) k)`. -/
theorem OnlineMetricTSPAlg.finalArray_place {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (A : OnlineMetricTSPAlg n) (x : Fin n → M) (k : Fin n) :
    A.finalArray x (A.place k (prefixDistMatrix (distMatrix x) k)) = x k := by
  rw [A.finalArray_apply, ← A.placePerm_apply x k, Equiv.symm_apply_apply]

/-- `OnlineMetricTSPAlg.algCost` equals `arrayCost (A.finalArray x)`. -/
theorem OnlineMetricTSPAlg.algCost_eq_arrayCost {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (A : OnlineMetricTSPAlg n) (x : Fin n → M) :
    A.algCost x = arrayCost (A.finalArray x) := by
  unfold OnlineMetricTSPAlg.algCost; rfl

/-- `algCost` coincides with `costOfMatrix` on `distMatrix x`. -/
theorem OnlineMetricTSPAlg.algCost_eq_costOfMatrix {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (A : OnlineMetricTSPAlg n) (x : Fin n → M) :
    A.algCost x = A.costOfMatrix (distMatrix x) (isPseudoMetricMatrix_distMatrix x) := by
  unfold OnlineMetricTSPAlg.algCost OnlineMetricTSPAlg.costOfMatrix
    OnlineMetricTSPAlg.finalArray OnlineMetricTSPAlg.placePerm arrayCost distMatrix
  rfl

/-- `OnlineMetricTSPAlg.algCost` depends only on pairwise distances of the input stream. -/
theorem OnlineMetricTSPAlg.algCost_congr_dist {M₁ M₂ : Type*} [PseudoMetricSpace M₁]
    [PseudoMetricSpace M₂] {n : ℕ} (A : OnlineMetricTSPAlg n)
    {x₁ : Fin n → M₁} {x₂ : Fin n → M₂}
    (hdist : ∀ i j : Fin n, dist (x₁ i) (x₁ j) = dist (x₂ i) (x₂ j)) :
    A.algCost x₁ = A.algCost x₂ := by
  have hmat : distMatrix x₁ = distMatrix x₂ := funext fun i ↦ funext fun j ↦ hdist i j
  simp only [OnlineMetricTSPAlg.algCost_eq_costOfMatrix, hmat]

/-- `OnlineMetricTSPAlg.algCost` is nonnegative. -/
theorem OnlineMetricTSPAlg.algCost_nonneg {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (A : OnlineMetricTSPAlg n) (x : Fin n → M) : 0 ≤ A.algCost x :=
  arrayCost_nonneg _

/-- A deterministic online algorithm for online TSP in a *fixed* metric space `M` (`main.tex:81`):
at step `k`, the algorithm observes the prefix `x_0, ..., x_k` in `M` and irrevocably assigns
`x_k` to an unused array cell in `Fin n`. -/
structure FixedOnlineTSPAlg (M : Type*) (n : ℕ) where
  /-- Irrevocable array cell chosen for the `k`-th arriving point given the prefix in `M`. -/
  place : (k : Fin n) → (Fin (k.1 + 1) → M) → Fin n
  /-- Every input sequence in `M` produces an injective assignment to array cells. -/
  injective : ∀ x : Fin n → M,
    Function.Injective (fun k : Fin n ↦
      place k (fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩))

/-- Placement permutation of a fixed-metric online algorithm on `x : Fin n → M`. -/
noncomputable def FixedOnlineTSPAlg.placePerm {M : Type*} {n : ℕ}
    (A : FixedOnlineTSPAlg M n) (x : Fin n → M) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun k : Fin n ↦ A.place k (fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨A.injective x, rfl⟩)

/-- Final filled array produced by `A : FixedOnlineTSPAlg M n` on `x : Fin n → M`. -/
noncomputable def FixedOnlineTSPAlg.finalArray {M : Type*} {n : ℕ}
    (A : FixedOnlineTSPAlg M n) (x : Fin n → M) : Fin n → M :=
  fun j ↦ x ((A.placePerm x).symm j)

/-- Cost of `A : FixedOnlineTSPAlg M n` on `x : Fin n → M`. -/
noncomputable def FixedOnlineTSPAlg.algCost {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (A : FixedOnlineTSPAlg M n) (x : Fin n → M) : ℝ :=
  arrayCost (A.finalArray x)

/-- Evaluation of `FixedOnlineTSPAlg.placePerm` at step `k`. -/
theorem FixedOnlineTSPAlg.placePerm_apply {M : Type*} {n : ℕ}
    (A : FixedOnlineTSPAlg M n) (x : Fin n → M) (k : Fin n) :
    A.placePerm x k = A.place k (fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩) := by
  unfold FixedOnlineTSPAlg.placePerm; rfl

/-- Evaluation of `FixedOnlineTSPAlg.finalArray` at cell `j`. -/
theorem FixedOnlineTSPAlg.finalArray_apply {M : Type*} {n : ℕ}
    (A : FixedOnlineTSPAlg M n) (x : Fin n → M) (j : Fin n) :
    A.finalArray x j = x ((A.placePerm x).symm j) := by
  unfold FixedOnlineTSPAlg.finalArray; rfl

/-- `FixedOnlineTSPAlg.finalArray` places `x k` at cell `A.place k (prefix of x)`. -/
theorem FixedOnlineTSPAlg.finalArray_place {M : Type*} {n : ℕ}
    (A : FixedOnlineTSPAlg M n) (x : Fin n → M) (k : Fin n) :
    A.finalArray x (A.place k (fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩)) = x k := by
  rw [A.finalArray_apply, ← A.placePerm_apply x k, Equiv.symm_apply_apply]

/-- `FixedOnlineTSPAlg.algCost` equals `arrayCost (A.finalArray x)`. -/
theorem FixedOnlineTSPAlg.algCost_eq_arrayCost {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (A : FixedOnlineTSPAlg M n) (x : Fin n → M) :
    A.algCost x = arrayCost (A.finalArray x) := by
  unfold FixedOnlineTSPAlg.algCost; rfl

/-- `FixedOnlineTSPAlg.algCost` is nonnegative. -/
theorem FixedOnlineTSPAlg.algCost_nonneg {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (A : FixedOnlineTSPAlg M n) (x : Fin n → M) : 0 ≤ A.algCost x :=
  arrayCost_nonneg _

/-- Specializing a general distance-oracle algorithm to any fixed pseudometric space `M`. -/
def OnlineMetricTSPAlg.toFixed {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (A : OnlineMetricTSPAlg n) : FixedOnlineTSPAlg M n where
  place k pref := A.place k (distMatrix pref)
  injective x := A.injective (distMatrix x) (isPseudoMetricMatrix_distMatrix x)

/-- Specialization to a fixed metric space preserves `algCost`. -/
theorem OnlineMetricTSPAlg.algCost_toFixed {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (A : OnlineMetricTSPAlg n) (x : Fin n → M) :
    (A.toFixed (M := M)).algCost x = A.algCost x := by
  unfold FixedOnlineTSPAlg.algCost OnlineMetricTSPAlg.algCost FixedOnlineTSPAlg.finalArray
    OnlineMetricTSPAlg.finalArray FixedOnlineTSPAlg.placePerm OnlineMetricTSPAlg.placePerm
    OnlineMetricTSPAlg.permOfMatrix OnlineMetricTSPAlg.toFixed arrayCost distMatrix
    prefixDistMatrix
  rfl

/-- A randomized online algorithm for general online metric TSP on `n` points, represented as a
random variable over deterministic `OnlineMetricTSPAlg n` on an arbitrary probability space
`(Ω, μ)` (`main.tex:476-477`). -/
structure RandOnlineMetricTSPAlg (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) where
  /-- Deterministic algorithm chosen for each sample point `ω : Ω`. -/
  alg : Ω → OnlineMetricTSPAlg n
  /-- For every valid metric input matrix, the realized cost is measurable in `ω`. -/
  measurable_cost : ∀ (D : Fin n → Fin n → ℝ) (hD : IsPseudoMetricMatrix D),
    Measurable (fun ω ↦ (alg ω).costOfMatrix D hD)

/-- Expected cost $\mathbb{E}[\mathcal{A}(X)]$ of a randomized general online metric TSP
algorithm on an input sequence `x : Fin n → M`. -/
noncomputable def RandOnlineMetricTSPAlg.expectedCost {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (R : RandOnlineMetricTSPAlg Ω μ n) {M : Type*} [PseudoMetricSpace M]
    (x : Fin n → M) : ℝ :=
  ∫ ω, (R.alg ω).algCost x ∂μ

/-- Integral formula for `RandOnlineMetricTSPAlg.expectedCost`. -/
theorem RandOnlineMetricTSPAlg.expectedCost_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (R : RandOnlineMetricTSPAlg Ω μ n) {M : Type*} [PseudoMetricSpace M]
    (x : Fin n → M) :
    R.expectedCost x = ∫ ω, (R.alg ω).algCost x ∂μ := by
  unfold RandOnlineMetricTSPAlg.expectedCost; rfl

/-- `ω ↦ (R.alg ω).algCost x` is integrable on the probability space `(Ω, μ)` since it is
measurable and uniformly bounded. -/
theorem RandOnlineMetricTSPAlg.integrable_cost {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (R : RandOnlineMetricTSPAlg Ω μ n) {M : Type*} [PseudoMetricSpace M]
    (x : Fin n → M) :
    Integrable (fun ω ↦ (R.alg ω).algCost x) μ := by
  have hm : Measurable (fun ω ↦ (R.alg ω).algCost x) :=
    R.measurable_cost (distMatrix x) (isPseudoMetricMatrix_distMatrix x)
  let M₀ : ℝ := ∑ a : Fin n, ∑ b : Fin n, dist (x a) (x b)
  refine Integrable.of_bound hm.aestronglyMeasurable (n * M₀)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ((R.alg ω).algCost_nonneg x)]
  unfold OnlineMetricTSPAlg.algCost arrayCost OnlineMetricTSPAlg.finalArray
  calc
    ∑ i : Fin n,
        (if h : i.1 + 1 < n then
          dist (x (((R.alg ω).placePerm x).symm i))
               (x (((R.alg ω).placePerm x).symm ⟨i.1 + 1, h⟩))
         else 0)
      ≤ ∑ _i : Fin n, M₀ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with h
        · have h1 :
              dist (x (((R.alg ω).placePerm x).symm i))
                   (x (((R.alg ω).placePerm x).symm ⟨i.1 + 1, h⟩)) ≤
              ∑ b : Fin n, dist (x (((R.alg ω).placePerm x).symm i)) (x b) :=
            Finset.single_le_sum (f := fun b ↦ dist (x (((R.alg ω).placePerm x).symm i)) (x b))
              (fun _ _ ↦ dist_nonneg) (Finset.mem_univ _)
          have h2 :
              ∑ b : Fin n, dist (x (((R.alg ω).placePerm x).symm i)) (x b) ≤ M₀ :=
            Finset.single_le_sum (f := fun a ↦ ∑ b : Fin n, dist (x a) (x b))
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Finset.mem_univ _)
          exact le_trans h1 h2
        · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    _ = n * M₀ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- A randomized online algorithm for online TSP in a *fixed* metric space `M` on an arbitrary
probability space `(Ω, μ)`. -/
structure RandFixedOnlineTSPAlg (M : Type*) [PseudoMetricSpace M]
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) where
  /-- Deterministic fixed-space algorithm chosen for each sample point `ω : Ω`. -/
  alg : Ω → FixedOnlineTSPAlg M n
  /-- For every input sequence `x : Fin n → M`, the realized cost is measurable in `ω`. -/
  measurable_cost : ∀ x : Fin n → M, Measurable (fun ω ↦ (alg ω).algCost x)

/-- Expected cost of a randomized fixed-metric online TSP algorithm. -/
noncomputable def RandFixedOnlineTSPAlg.expectedCost {M : Type*} [PseudoMetricSpace M]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (R : RandFixedOnlineTSPAlg M Ω μ n) (x : Fin n → M) : ℝ :=
  ∫ ω, (R.alg ω).algCost x ∂μ

/-- Integral formula for `RandFixedOnlineTSPAlg.expectedCost`. -/
theorem RandFixedOnlineTSPAlg.expectedCost_eq {M : Type*} [PseudoMetricSpace M]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (R : RandFixedOnlineTSPAlg M Ω μ n) (x : Fin n → M) :
    R.expectedCost x = ∫ ω, (R.alg ω).algCost x ∂μ := by
  unfold RandFixedOnlineTSPAlg.expectedCost; rfl

/-- `ω ↦ (R.alg ω).algCost x` is integrable on the probability space `(Ω, μ)`. -/
theorem RandFixedOnlineTSPAlg.integrable_cost {M : Type*} [PseudoMetricSpace M]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (R : RandFixedOnlineTSPAlg M Ω μ n) (x : Fin n → M) :
    Integrable (fun ω ↦ (R.alg ω).algCost x) μ := by
  let M₀ : ℝ := ∑ a : Fin n, ∑ b : Fin n, dist (x a) (x b)
  refine Integrable.of_bound (R.measurable_cost x).aestronglyMeasurable (n * M₀)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ((R.alg ω).algCost_nonneg x)]
  unfold FixedOnlineTSPAlg.algCost arrayCost FixedOnlineTSPAlg.finalArray
  calc
    ∑ i : Fin n,
        (if h : i.1 + 1 < n then
          dist (x (((R.alg ω).placePerm x).symm i))
               (x (((R.alg ω).placePerm x).symm ⟨i.1 + 1, h⟩))
         else 0)
      ≤ ∑ _i : Fin n, M₀ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with h
        · have h1 :
              dist (x (((R.alg ω).placePerm x).symm i))
                   (x (((R.alg ω).placePerm x).symm ⟨i.1 + 1, h⟩)) ≤
              ∑ b : Fin n, dist (x (((R.alg ω).placePerm x).symm i)) (x b) :=
            Finset.single_le_sum (f := fun b ↦ dist (x (((R.alg ω).placePerm x).symm i)) (x b))
              (fun _ _ ↦ dist_nonneg) (Finset.mem_univ _)
          have h2 :
              ∑ b : Fin n, dist (x (((R.alg ω).placePerm x).symm i)) (x b) ≤ M₀ :=
            Finset.single_le_sum (f := fun a ↦ ∑ b : Fin n, dist (x a) (x b))
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Finset.mem_univ _)
          exact le_trans h1 h2
        · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    _ = n * M₀ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Viewing a deterministic fixed-space algorithm as a randomized algorithm on
`(Unit, dirac ())`. -/
noncomputable def FixedOnlineTSPAlg.toRand {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (A : FixedOnlineTSPAlg M n) :
    RandFixedOnlineTSPAlg M Unit (Measure.dirac ()) n where
  alg _ := A
  measurable_cost _ := measurable_const

/-- Expected cost of `A.toRand` equals `A.algCost`. -/
theorem FixedOnlineTSPAlg.expectedCost_toRand {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (A : FixedOnlineTSPAlg M n) (x : Fin n → M) :
    A.toRand.expectedCost x = A.algCost x := by
  simp [RandFixedOnlineTSPAlg.expectedCost, FixedOnlineTSPAlg.toRand]

/-- A deterministic general algorithm has competitive ratio `C : ℕ → ℝ` if its cost is at most
`C n * optSeq x` for all `n`, all metric spaces `(M, d)`, and all `x : Fin n → M`
(`main.tex:145-146`). -/
@[expose] def HasCompetitiveRatio (alg : ∀ n, OnlineMetricTSPAlg n) (C : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (M : Type*) [MetricSpace M] (x : Fin n → M),
    (alg n).algCost x ≤ C n * optSeq x

/-- A deterministic fixed-space algorithm has competitive ratio `C : ℕ → ℝ` in `(M, d)`. -/
@[expose] def HasFixedCompetitiveRatio (M : Type*) [MetricSpace M]
    (alg : ∀ n, FixedOnlineTSPAlg M n) (C : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → M), (alg n).algCost x ≤ C n * optSeq x

/-- A randomized fixed-space algorithm family has expected competitive ratio `C : ℕ → ℝ` in
`(M, d)`. -/
@[expose] def HasExpectedFixedCompetitiveRatio (M : Type*) [MetricSpace M]
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (R : ∀ n, RandFixedOnlineTSPAlg M (Ω n) (μ n) n) (C : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → M), (R n).expectedCost x ≤ C n * optSeq x

/-! ### Metric `r`-nets and `Increase-Net` -/

/-- A subset `C ⊆ X` is an *$r$-net* of `X` if `0 ≤ r`, every point in `X` lies within distance
`r` of some center in `C`, and distinct centers in `C` lie at distance strictly greater than `r`
(Definition at `main.tex:199-208`). -/
@[expose] def IsNet {M : Type*} [MetricSpace M] (r : ℝ) (X C : Finset M) : Prop :=
  0 ≤ r ∧ C ⊆ X ∧ (∀ x ∈ X, ∃ c ∈ C, dist c x ≤ r) ∧
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → r < dist c c')

/-- The empty set is an `r`-net of the empty set for any `r ≥ 0`. -/
theorem isNet_empty {M : Type*} [MetricSpace M] {r : ℝ} (hr : 0 ≤ r) :
    IsNet r (∅ : Finset M) ∅ :=
  ⟨hr, Finset.Subset.refl _, fun _ hx ↦ absurd hx (Finset.notMem_empty _),
   fun _ hc ↦ absurd hc (Finset.notMem_empty _)⟩

/-- A singleton `{x}` is an `r`-net of `{x}` for any `r ≥ 0`. -/
theorem isNet_singleton {M : Type*} [MetricSpace M] {r : ℝ} (hr : 0 ≤ r) (x : M) :
    IsNet r ({x} : Finset M) {x} := by
  refine ⟨hr, Finset.Subset.refl _, ?_, ?_⟩
  · intro y hy
    rw [Finset.mem_singleton] at hy
    rw [hy]
    exact ⟨x, Finset.mem_singleton_self x, by simpa using hr⟩
  · intro c hc c' hc' hne
    rw [Finset.mem_singleton] at hc hc'
    exact absurd (hc.trans hc'.symm) hne

/-- The `Increase-Net(C, r, x)` subroutine (`main.tex:224-229`): if no center `c ∈ C` satisfies
`dist x c ≤ r`, insert `x` into `C`; otherwise leave `C` unchanged. -/
noncomputable def increaseNet {M : Type*} [MetricSpace M] [DecidableEq M]
    (C : Finset M) (r : ℝ) (x : M) : Finset M := by
  classical
  exact if ∃ c ∈ C, dist x c ≤ r then C else insert x C

/-- `Increase-Net(C, r, x)` leaves `C` unchanged when some center lies within distance `r`. -/
theorem increaseNet_of_exists {M : Type*} [MetricSpace M] [DecidableEq M]
    {C : Finset M} {r : ℝ} {x : M} (h : ∃ c ∈ C, dist x c ≤ r) :
    increaseNet C r x = C := by
  classical
  unfold increaseNet
  simp only [h, ↓reduceIte]

/-- `Increase-Net(C, r, x)` inserts `x` into `C` when no center lies within distance `r`. -/
theorem increaseNet_of_not_exists {M : Type*} [MetricSpace M] [DecidableEq M]
    {C : Finset M} {r : ℝ} {x : M} (h : ¬∃ c ∈ C, dist x c ≤ r) :
    increaseNet C r x = insert x C := by
  classical
  unfold increaseNet
  simp only [h, ↓reduceIte]

/-- `Increase-Net(C, r, x)` modifies `C` only by insertion (`C ⊆ increaseNet C r x`). -/
theorem subset_increaseNet {M : Type*} [MetricSpace M] [DecidableEq M]
    (C : Finset M) (r : ℝ) (x : M) :
    C ⊆ increaseNet C r x := by
  classical
  unfold increaseNet
  split_ifs
  · exact Finset.Subset.refl C
  · exact Finset.subset_insert x C

/-- Lemma `increase-net` (`main.tex:234-237`), generalized to any point `x : M`: if `C` is an
`r`-net of `X`, then `increaseNet C r x` modifies `C` only by insertion and is an `r`-net of
`insert x X` (i.e. $X \cup \{x\}$). -/
theorem increaseNet_isNet {M : Type*} [MetricSpace M] [DecidableEq M]
    {r : ℝ} {X C : Finset M} (hnet : IsNet r X C) (x : M) :
    C ⊆ increaseNet C r x ∧ IsNet r (insert x X) (increaseNet C r x) := by
  classical
  rcases hnet with ⟨hr, hsub, hcov, hsep⟩
  refine ⟨subset_increaseNet C r x, ?_⟩
  unfold increaseNet
  split_ifs with hex
  · refine ⟨hr, hsub.trans (Finset.subset_insert x X), ?_, hsep⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with hyx | hyX
    · obtain ⟨c, hc, hdc⟩ := hex
      exact ⟨c, hc, by rw [hyx, dist_comm]; exact hdc⟩
    · exact hcov y hyX
  · push Not at hex
    refine ⟨hr, Finset.insert_subset_insert x hsub, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with hyx | hyX
      · exact ⟨x, Finset.mem_insert_self x C, by rw [hyx]; simpa using hr⟩
      · obtain ⟨c, hc, hdc⟩ := hcov y hyX
        exact ⟨c, Finset.mem_insert_of_mem hc, hdc⟩
    · intro c hc c' hc' hne
      rcases Finset.mem_insert.mp hc with hcx | hcC <;>
        rcases Finset.mem_insert.mp hc' with hc'x | hc'C
      · exact absurd (hcx.trans hc'x.symm) hne
      · rw [hcx]; exact hex c' hc'C
      · rw [hc'x, dist_comm]; exact hex c hcC
      · exact hsep c hcC c' hc'C hne

end Papers.arxiv_2504_17716
