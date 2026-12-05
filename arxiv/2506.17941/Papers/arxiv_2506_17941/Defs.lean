module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huitao Yang, "Greedy Selection under
   Independent Increments: A Toy Model Analysis", arXiv:2506.17941,
   https://arxiv.org/abs/2506.17941. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Iterative and Greedy Selection Algorithms

This module defines the discrete-time path spaces and deterministic selection-algorithm objects for
Huitao Yang's *Greedy Selection under Independent Increments: A Toy Model Analysis*
(`arXiv:2506.17941`):

- `Papers.arxiv_2506_17941.PathSpace`, `Papers.arxiv_2506_17941.CoordPathSpace`,
  `Papers.arxiv_2506_17941.prependZero`, `Papers.arxiv_2506_17941.extractPositive`:
  discrete-time path spaces `Fin N → Fin (T + 1) → ℝ` and `Fin N → Fin T → ℝ`, with zero
  initial value embedding and positive-time coordinate projection.
- `Papers.arxiv_2506_17941.SelectionSchedule`: stage schedules $0 < t_1 < \dots < t_k = T$
  and $N > n_1 > \dots > n_k = 1$ with $k \ge 1$.
- `Papers.arxiv_2506_17941.IterativeSelectionAlg`, `selected`, `history`, `evalIndex`, `eval`:
  iterative selection algorithms observing only surviving histories across stages.
- `Papers.arxiv_2506_17941.topByValue`, `greedyAlg`: greedy top-$n_j$ selection at each
  stage $t_j$ with deterministic index tie-breaking.

## Source correspondence

- Section 2 (`Problem Setting`), Definition of Iterative Selection Algorithm:
  `SelectionSchedule`, `IterativeSelectionAlg`, `selected`, `history`, `evalIndex`, `eval`.
- Section 3 (`Greedy Selection and Alignment`), Definition of Greedy Selection Algorithm:
  `topByValue`, `greedyAlg`.

## Formalization Notes

- The compiled source's Temporal Index System and Alignment Map definitions contain index
  collisions and a stage-index mismatch; see `Papers.arxiv_2506_17941.Errata` for
  counterexamples and `Papers.arxiv_2506_17941.Alignment` for the repaired construction.
-/

@[expose] public section

namespace Papers.arxiv_2506_17941

open MeasureTheory

/-! ### 1. Discrete-time path spaces -/

/-- Discrete-time paths of `N` processes over times `0, 1, ..., T`. -/
abbrev PathSpace (N T : ℕ) : Type := Fin N → Fin (T + 1) → ℝ

/-- Positive-time coordinates `Fin N → Fin T → ℝ` corresponding to paths starting at `0`. -/
abbrev CoordPathSpace (N T : ℕ) : Type := Fin N → Fin T → ℝ

/-- Embeds positive-time coordinates `z : Fin N → Fin T → ℝ` into `PathSpace N T` by setting
time `0` to `0`. -/
def prependZero {N T : ℕ} (z : CoordPathSpace N T) : PathSpace N T :=
  fun i t ↦ Fin.cases 0 (fun s ↦ z i s) t

/-- Definition lemma for `prependZero`. -/
lemma prependZero_def {N T : ℕ} (z : CoordPathSpace N T) :
    prependZero z = fun i t ↦ Fin.cases 0 (fun s ↦ z i s) t := rfl

@[simp, grind =]
lemma prependZero_zero {N T : ℕ} (z : CoordPathSpace N T) (i : Fin N) :
    prependZero z i 0 = 0 := rfl

@[simp, grind =]
lemma prependZero_succ {N T : ℕ} (z : CoordPathSpace N T) (i : Fin N) (s : Fin T) :
    prependZero z i s.succ = z i s := rfl

/-- Extracts the positive-time coordinates `1, ..., T` of a path `x : PathSpace N T`. -/
def extractPositive {N T : ℕ} (x : PathSpace N T) : CoordPathSpace N T :=
  fun i s ↦ x i s.succ

/-- Definition lemma for `extractPositive`. -/
lemma extractPositive_def {N T : ℕ} (x : PathSpace N T) :
    extractPositive x = fun i s ↦ x i s.succ := rfl

@[simp, grind =]
lemma extractPositive_apply {N T : ℕ} (x : PathSpace N T) (i : Fin N) (s : Fin T) :
    extractPositive x i s = x i s.succ := rfl

@[simp]
lemma extractPositive_prependZero {N T : ℕ} (z : CoordPathSpace N T) :
    extractPositive (prependZero z) = z := by
  ext i s
  simp

lemma prependZero_extractPositive {N T : ℕ} {x : PathSpace N T} (hx : ∀ i, x i 0 = 0) :
    prependZero (extractPositive x) = x := by
  ext i t
  refine Fin.cases (hx i).symm (fun _ ↦ rfl) t

lemma prependZero_injective {N T : ℕ} : Function.Injective (@prependZero N T) := by
  intro z₁ z₂ h
  have h1 := congrArg extractPositive h
  simpa using h1

@[fun_prop]
lemma measurable_prependZero {N T : ℕ} : Measurable (@prependZero N T) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦ ?_
  refine Fin.cases measurable_const (fun s ↦ ?_) t
  exact (measurable_pi_apply s).comp (measurable_pi_apply i)

@[fun_prop]
lemma continuous_prependZero {N T : ℕ} : Continuous (@prependZero N T) := by
  refine continuous_pi fun i ↦ continuous_pi fun t ↦ ?_
  refine Fin.cases continuous_const (fun s ↦ ?_) t
  exact (continuous_apply s).comp (continuous_apply i)

@[fun_prop]
lemma measurable_extractPositive {N T : ℕ} : Measurable (@extractPositive N T) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun s ↦
    (measurable_pi_apply s.succ).comp (measurable_pi_apply i)

/-! ### 2. Selection schedule -/

/-- A `k`-stage iterative selection schedule over `N` processes and horizon `T`:
observation times `0 < t_1 < ... < t_k = T` and retained subset sizes
`N > n_1 > ... > n_k = 1`. -/
@[ext]
structure SelectionSchedule (N T k : ℕ) where
  /-- Observation times `t_1, ..., t_k`. -/
  times : Fin k → ℕ
  /-- Retained subset sizes `n_1, ..., n_k`. -/
  sizes : Fin k → ℕ
  /-- At least one selection stage (`k ≥ 1`). -/
  k_pos : 0 < k
  /-- Observation times are strictly positive. -/
  times_pos : ∀ j, 0 < times j
  /-- Observation times are strictly increasing. -/
  times_strictMono : StrictMono times
  /-- The final observation time equals the horizon `T`. -/
  times_last : times ⟨k - 1, Nat.sub_lt k_pos Nat.one_pos⟩ = T
  /-- First-stage subset size is strictly less than `N`. -/
  sizes_zero_lt : sizes ⟨0, k_pos⟩ < N
  /-- Subset sizes are strictly decreasing. -/
  sizes_strictAnti : StrictAnti sizes
  /-- Final subset size is `1`. -/
  sizes_last : sizes ⟨k - 1, Nat.sub_lt k_pos Nat.one_pos⟩ = 1

namespace SelectionSchedule

variable {N T k : ℕ} (s : SelectionSchedule N T k)

/-- The index of the final selection stage (`k - 1`). -/
def lastStage : Fin k := ⟨k - 1, Nat.sub_lt s.k_pos Nat.one_pos⟩

lemma lastStage_def : s.lastStage = ⟨k - 1, Nat.sub_lt s.k_pos Nat.one_pos⟩ := rfl

lemma lastStage_val : (s.lastStage : ℕ) = k - 1 := rfl

lemma times_lastStage : s.times s.lastStage = T := s.times_last

lemma sizes_lastStage : s.sizes s.lastStage = 1 := s.sizes_last

lemma two_le_N (s : SelectionSchedule N T k) : 2 ≤ N := by
  have h1 : 1 ≤ s.sizes s.lastStage := by rw [s.sizes_lastStage]
  have h2 : s.sizes s.lastStage ≤ s.sizes ⟨0, s.k_pos⟩ :=
    s.sizes_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have h3 := s.sizes_zero_lt
  omega

lemma one_le_T (s : SelectionSchedule N T k) : 1 ≤ T := by
  have h1 : 0 < s.times ⟨0, s.k_pos⟩ := s.times_pos ⟨0, s.k_pos⟩
  have h2 : s.times ⟨0, s.k_pos⟩ ≤ s.times s.lastStage :=
    s.times_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  rw [s.times_lastStage] at h2
  omega

lemma times_le_T (j : Fin k) : s.times j ≤ T := by
  have hle : s.times j ≤ s.times s.lastStage :=
    s.times_strictMono.monotone (Fin.mk_le_mk.mpr (by have := j.isLt; omega))
  simpa only [s.times_lastStage] using hle

lemma sizes_lt_N (j : Fin k) : s.sizes j < N := by
  have h : s.sizes j ≤ s.sizes ⟨0, s.k_pos⟩ :=
    s.sizes_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  exact lt_of_le_of_lt h s.sizes_zero_lt

lemma one_le_sizes (j : Fin k) : 1 ≤ s.sizes j := by
  have hle : s.sizes s.lastStage ≤ s.sizes j :=
    s.sizes_strictAnti.antitone (Fin.mk_le_mk.mpr (by have := j.isLt; omega))
  simpa only [s.sizes_lastStage] using hle

/-- Observation time `t_j` cast into `Fin (T + 1)`. -/
def timeFin (j : Fin k) : Fin (T + 1) :=
  ⟨s.times j, Nat.lt_succ_of_le (s.times_le_T j)⟩

lemma timeFin_def (j : Fin k) :
    s.timeFin j = ⟨s.times j, Nat.lt_succ_of_le (s.times_le_T j)⟩ := rfl

@[simp, grind =]
lemma val_timeFin (j : Fin k) : (s.timeFin j : ℕ) = s.times j := rfl

lemma timeFin_lastStage : s.timeFin s.lastStage = Fin.last T := by
  ext
  simp [s.times_lastStage]

/-- Previous observation time `t_{j-1}` (with `t_{-1} = 0`). -/
def prevTime (j : Fin k) : ℕ :=
  if j.1 = 0 then 0 else s.times ⟨j.1 - 1, by omega⟩

lemma prevTime_def (j : Fin k) :
    s.prevTime j = if j.1 = 0 then 0 else s.times ⟨j.1 - 1, by omega⟩ := rfl

@[simp, grind =]
lemma prevTime_zero : s.prevTime ⟨0, s.k_pos⟩ = 0 := by
  simp [prevTime_def]

lemma prevTime_of_pos {j : Fin k} (hj : 0 < j.1) :
    s.prevTime j = s.times ⟨j.1 - 1, by omega⟩ := by
  simp [prevTime_def, Nat.ne_of_gt hj]

lemma prevTime_succ {m : ℕ} (hm : m + 1 < k) :
    s.prevTime ⟨m + 1, hm⟩ = s.times ⟨m, by omega⟩ := by
  simp [prevTime_def]

lemma prevTime_lt_times (j : Fin k) : s.prevTime j < s.times j := by
  by_cases hj : j.1 = 0
  · simp [prevTime_def, hj, s.times_pos j]
  · simp only [prevTime_def, hj, ↓reduceIte]
    exact s.times_strictMono (Fin.mk_lt_mk.mpr (by omega))

lemma prevTime_le_T (j : Fin k) : s.prevTime j ≤ T :=
  (s.prevTime_lt_times j).le.trans (s.times_le_T j)

/-- Previous observation time `t_{j-1}` cast into `Fin (T + 1)`. -/
def prevTimeFin (j : Fin k) : Fin (T + 1) :=
  ⟨s.prevTime j, Nat.lt_succ_of_le (s.prevTime_le_T j)⟩

lemma prevTimeFin_def (j : Fin k) :
    s.prevTimeFin j = ⟨s.prevTime j, Nat.lt_succ_of_le (s.prevTime_le_T j)⟩ := rfl

@[simp, grind =]
lemma val_prevTimeFin (j : Fin k) : (s.prevTimeFin j : ℕ) = s.prevTime j := rfl

@[simp, grind =]
lemma prevTimeFin_zero : s.prevTimeFin ⟨0, s.k_pos⟩ = 0 := by
  ext
  simp

lemma prevTimeFin_succ {m : ℕ} (hm : m + 1 < k) :
    s.prevTimeFin ⟨m + 1, hm⟩ = s.timeFin ⟨m, by omega⟩ := by
  ext
  simp [s.prevTime_succ hm]

lemma prevTimeFin_lt_timeFin (j : Fin k) : s.prevTimeFin j < s.timeFin j :=
  Fin.mk_lt_mk.mpr (s.prevTime_lt_times j)

/-- Previous surviving subset size `n_{j-1}` (with `n_{-1} = N`). -/
def prevSize (j : Fin k) : ℕ :=
  if j.1 = 0 then N else s.sizes ⟨j.1 - 1, by omega⟩

lemma prevSize_def (j : Fin k) :
    s.prevSize j = if j.1 = 0 then N else s.sizes ⟨j.1 - 1, by omega⟩ := rfl

@[simp, grind =]
lemma prevSize_zero : s.prevSize ⟨0, s.k_pos⟩ = N := by
  simp [prevSize_def]

lemma prevSize_succ {m : ℕ} (hm : m + 1 < k) :
    s.prevSize ⟨m + 1, hm⟩ = s.sizes ⟨m, by omega⟩ := by
  simp [prevSize_def]

lemma prevSize_of_pos {j : Fin k} (hj : 0 < j.1) :
    s.prevSize j = s.sizes ⟨j.1 - 1, by omega⟩ := by
  simp [prevSize_def, Nat.ne_of_gt hj]

lemma sizes_lt_prevSize (j : Fin k) : s.sizes j < s.prevSize j := by
  by_cases hj : j.1 = 0
  · simp only [prevSize_def, hj, ↓reduceIte]
    have hle : s.sizes j ≤ s.sizes ⟨0, s.k_pos⟩ :=
      s.sizes_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
    exact lt_of_le_of_lt hle s.sizes_zero_lt
  · simp only [prevSize_def, hj, ↓reduceIte]
    exact s.sizes_strictAnti (Fin.mk_lt_mk.mpr (by omega))

lemma prevSize_le_N (j : Fin k) : s.prevSize j ≤ N := by
  by_cases hj : j.1 = 0
  · simp [prevSize_def, hj]
  · simp only [prevSize_def, hj, ↓reduceIte]
    exact (s.sizes_lt_N _).le

lemma exists_le_times (t : Fin T) : ∃ j : Fin k, t.1 + 1 ≤ s.times j :=
  ⟨s.lastStage, by rw [s.times_lastStage]; omega⟩

/-- Stage index `s.stageOfTime t` of a positive time `t : Fin T`, namely the unique stage `j`
with `s.prevTime j < t.1 + 1 ≤ s.times j`. -/
def stageOfTime (t : Fin T) : Fin k :=
  Fin.find (fun j ↦ t.1 + 1 ≤ s.times j) (s.exists_le_times t)

lemma stageOfTime_spec (t : Fin T) :
    s.prevTime (s.stageOfTime t) < t.1 + 1 ∧ t.1 + 1 ≤ s.times (s.stageOfTime t) := by
  have hle : t.1 + 1 ≤ s.times (s.stageOfTime t) := Fin.find_spec (s.exists_le_times t)
  refine ⟨?_, hle⟩
  by_cases hj0 : (s.stageOfTime t).1 = 0
  · rw [prevTime_def]
    simp [hj0]
  · rw [prevTime_of_pos s (Nat.pos_of_ne_zero hj0)]
    by_contra hnot
    push Not at hnot
    have hlt : (⟨(s.stageOfTime t).1 - 1, by omega⟩ : Fin k) < s.stageOfTime t :=
      Fin.mk_lt_mk.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hj0) Nat.one_pos)
    exact Fin.find_min (s.exists_le_times t) hlt hnot

lemma prevTime_lt_succ_of_stageOfTime (t : Fin T) :
    s.prevTime (s.stageOfTime t) < t.1 + 1 :=
  (s.stageOfTime_spec t).1

lemma succ_le_times_of_stageOfTime (t : Fin T) :
    t.1 + 1 ≤ s.times (s.stageOfTime t) :=
  (s.stageOfTime_spec t).2

lemma stageOfTime_eq_iff (t : Fin T) (j : Fin k) :
    s.stageOfTime t = j ↔ s.prevTime j < t.1 + 1 ∧ t.1 + 1 ≤ s.times j := by
  constructor
  · rintro rfl
    exact s.stageOfTime_spec t
  · rintro ⟨h1, h2⟩
    have hsp := s.stageOfTime_spec t
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hlt | hgt
    · have hj0 : 0 < j.1 := Nat.zero_lt_of_lt hlt
      have hle_idx : s.stageOfTime t ≤ ⟨j.1 - 1, by omega⟩ :=
        Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hlt)
      have hle1 : s.times (s.stageOfTime t) ≤ s.prevTime j := by
        rw [prevTime_of_pos s hj0]
        exact s.times_strictMono.monotone hle_idx
      omega
    · have h0 : 0 < (s.stageOfTime t).1 := Nat.zero_lt_of_lt hgt
      have hle_idx : j ≤ ⟨(s.stageOfTime t).1 - 1, by omega⟩ :=
        Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hgt)
      have hle2 : s.times j ≤ s.prevTime (s.stageOfTime t) := by
        rw [prevTime_of_pos s h0]
        exact s.times_strictMono.monotone hle_idx
      omega

end SelectionSchedule

/-! ### 3. Iterative selection algorithms and observed histories -/

/-- Updates an observed path history from stage `j - 1` to stage `j` by revealing values of the
surviving processes `S` on `(t_{j-1}, t_j]`. -/
def updateHistory {N T k : ℕ} (s : SelectionSchedule N T k) (j : Fin k) (S : Finset (Fin N))
    (h x : PathSpace N T) : PathSpace N T :=
  fun i t ↦ if i ∈ S ∧ s.prevTime j < t.1 ∧ t.1 ≤ s.times j then x i t else h i t

lemma updateHistory_def {N T k : ℕ} (s : SelectionSchedule N T k) (j : Fin k) (S : Finset (Fin N))
    (h x : PathSpace N T) :
    updateHistory s j S h x =
      fun i t ↦ if i ∈ S ∧ s.prevTime j < t.1 ∧ t.1 ≤ s.times j then x i t else h i t := rfl

@[simp, grind =]
lemma updateHistory_apply {N T k : ℕ} (s : SelectionSchedule N T k) (j : Fin k) (S : Finset (Fin N))
    (h x : PathSpace N T) (i : Fin N) (t : Fin (T + 1)) :
    updateHistory s j S h x i t =
      if i ∈ S ∧ s.prevTime j < t.1 ∧ t.1 ≤ s.times j then x i t else h i t := rfl

@[fun_prop]
lemma measurable_updateHistory {N T k : ℕ} (s : SelectionSchedule N T k) (j : Fin k)
    (S : Finset (Fin N)) :
    Measurable (fun p : PathSpace N T × PathSpace N T ↦ updateHistory s j S p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦ ?_
  by_cases hcond : i ∈ S ∧ s.prevTime j < t.1 ∧ t.1 ≤ s.times j
  · simp only [updateHistory_apply, hcond, and_self, ↓reduceIte]
    exact (measurable_pi_apply t).comp ((measurable_pi_apply i).comp measurable_snd)
  · simp only [updateHistory_apply, hcond, ↓reduceIte]
    exact (measurable_pi_apply t).comp ((measurable_pi_apply i).comp measurable_fst)

/-- Initial masked path revealing only `t = 0` (`X_i(0)` for all `i`). -/
def initHistory {N T : ℕ} (x : PathSpace N T) : PathSpace N T :=
  fun i t ↦ if t.1 = 0 then x i t else 0

lemma initHistory_def {N T : ℕ} (x : PathSpace N T) :
    initHistory x = fun i t ↦ if t.1 = 0 then x i t else 0 := rfl

@[simp, grind =]
lemma initHistory_apply {N T : ℕ} (x : PathSpace N T) (i : Fin N) (t : Fin (T + 1)) :
    initHistory x i t = if t.1 = 0 then x i t else 0 := rfl

@[fun_prop]
lemma measurable_initHistory {N T : ℕ} : Measurable (@initHistory N T) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦ ?_
  by_cases ht : t.1 = 0
  · simp only [initHistory_apply, ht, ↓reduceIte]
    exact (measurable_pi_apply t).comp (measurable_pi_apply i)
  · simp only [initHistory_apply, ht, ↓reduceIte]
    exact measurable_const

/-- Helper for measurability of functions branching on a finite-valued measurable selector `g`. -/
private lemma measurable_apply_of_fintype {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [Finite β] [MeasurableSingletonClass β]
    {g : α → β} (hg : Measurable g) {f : β → α → γ} (hf : ∀ b, Measurable (f b)) :
    Measurable (fun a ↦ f (g a) a) := by
  classical
  have : Fintype β := Fintype.ofFinite β
  intro s hs
  have heq : (fun a ↦ f (g a) a) ⁻¹' s = ⋃ b : β, g ⁻¹' {b} ∩ f b ⁻¹' s := by
    ext a
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun b ↦
    (hg (measurableSet_singleton b)).inter (hf b hs)

/-- An **iterative selection algorithm** for schedule `s : SelectionSchedule N T k`.
At stage `j`, `step j S h` inspects the currently surviving index set `S` and the observed
history `h` up to time `t_j`, and returns a subset of `S` of cardinality `s.sizes j`. -/
@[ext]
structure IterativeSelectionAlg {N T k : ℕ} (s : SelectionSchedule N T k) where
  /-- Selection map at stage `j`, taking the surviving subset `S` and observed history `h`. -/
  step : (j : Fin k) → Finset (Fin N) → PathSpace N T → Finset (Fin N)
  /-- Measurability of `step j S` on observed histories for every stage `j` and subset `S`. -/
  measurable_step : ∀ j S, Measurable (step j S)
  /-- Selected indices at stage `j` lie inside the surviving set `S`. -/
  step_subset : ∀ j S h, S.card = s.prevSize j → step j S h ⊆ S
  /-- Selected subset at stage `j` has cardinality `s.sizes j`. -/
  step_card : ∀ j S h, S.card = s.prevSize j → (step j S h).card = s.sizes j

namespace IterativeSelectionAlg

variable {N T k : ℕ} {s : SelectionSchedule N T k} (alg : IterativeSelectionAlg s)

/-- Joint recursion computing `(Σ_j, H_{j+1})` after stage `r` (indexed by `r : ℕ`), where `r = 0`
yields `(Finset.univ, initHistory x)` and step `r + 1` updates the history up to `t_r` and applies
`alg.step`. -/
def runState (x : PathSpace N T) : ℕ → Finset (Fin N) × PathSpace N T
  | 0 => (Finset.univ, initHistory x)
  | r + 1 =>
    let st := runState x r
    if hr : r < k then
      let j : Fin k := ⟨r, hr⟩
      let h' := updateHistory s j st.1 st.2 x
      (alg.step j st.1 h', h')
    else st

lemma runState_zero (x : PathSpace N T) :
    alg.runState x 0 = (Finset.univ, initHistory x) := rfl

lemma runState_succ_of_lt (x : PathSpace N T) {r : ℕ} (hr : r < k) :
    alg.runState x (r + 1) =
      let st := alg.runState x r
      let h' := updateHistory s ⟨r, hr⟩ st.1 st.2 x
      (alg.step ⟨r, hr⟩ st.1 h', h') := by
  simp [runState, hr]

/-- The observed history $\mathcal{H}_{j+1}$ available at stage `j` (after revealing surviving
processes over `(t_{j-1}, t_j]`). -/
def history (x : PathSpace N T) (j : Fin k) : PathSpace N T :=
  updateHistory s j (alg.runState x j.1).1 (alg.runState x j.1).2 x

/-- The surviving index set $\Sigma_j$ selected at stage `j` on path `x`. -/
def selected (x : PathSpace N T) (j : Fin k) : Finset (Fin N) :=
  (alg.runState x (j.1 + 1)).1

lemma history_def (x : PathSpace N T) (j : Fin k) :
    alg.history x j = updateHistory s j (alg.runState x j.1).1 (alg.runState x j.1).2 x := rfl

lemma selected_eq_step (x : PathSpace N T) (j : Fin k) :
    alg.selected x j = alg.step j (alg.runState x j.1).1 (alg.history x j) := by
  simp [selected, history, runState_succ_of_lt alg x j.2]

lemma runState_snd_succ (x : PathSpace N T) (j : Fin k) :
    (alg.runState x (j.1 + 1)).2 = alg.history x j := by
  simp [history, runState_succ_of_lt alg x j.2]

lemma runState_card (x : PathSpace N T) : ∀ r : ℕ, (hr : r ≤ k) →
    (alg.runState x r).1.card = if h0 : r = 0 then N else s.sizes ⟨r - 1, by omega⟩
  | 0, _ => by simp [runState_zero]
  | r + 1, hr => by
    have hrk : r < k := by omega
    have hprev := runState_card x r (by omega)
    rw [runState_succ_of_lt alg x hrk]
    dsimp only
    have hcard_prev : (alg.runState x r).1.card = s.prevSize ⟨r, hrk⟩ := by
      rw [hprev, SelectionSchedule.prevSize_def]
      split_ifs <;> rfl
    simpa [Nat.succ_ne_zero] using alg.step_card ⟨r, hrk⟩ _ _ hcard_prev

lemma selected_card (x : PathSpace N T) (j : Fin k) :
    (alg.selected x j).card = s.sizes j := by
  have h := alg.runState_card x (j.1 + 1) (by omega)
  simpa [selected] using h

lemma runState_fst_eq_selected {m : ℕ} (x : PathSpace N T) (hm : m < k) :
    (alg.runState x (m + 1)).1 = alg.selected x ⟨m, hm⟩ := rfl

lemma selected_zero_subset (x : PathSpace N T) :
    alg.selected x ⟨0, s.k_pos⟩ ⊆ Finset.univ :=
  Finset.subset_univ _

lemma selected_succ_subset (x : PathSpace N T) {m : ℕ} (hm : m + 1 < k) :
    alg.selected x ⟨m + 1, hm⟩ ⊆ alg.selected x ⟨m, by omega⟩ := by
  rw [selected_eq_step]
  have hprev : (alg.runState x (m + 1)).1 = alg.selected x ⟨m, by omega⟩ := rfl
  rw [hprev]
  exact alg.step_subset ⟨m + 1, hm⟩ _ _
    (by rw [alg.selected_card, SelectionSchedule.prevSize_succ s hm])

lemma selected_antitone (x : PathSpace N T) {i j : Fin k} (hij : i ≤ j) :
    alg.selected x j ⊆ alg.selected x i := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  induction d generalizing j with
  | zero =>
    have hij' : i = j := Fin.ext (by omega)
    subst hij'
    exact Finset.Subset.rfl
  | succ d ih =>
    have hj_lt : i.1 + d < k := by omega
    have hsub1 : alg.selected x j ⊆ alg.selected x ⟨i.1 + d, hj_lt⟩ := by
      have hjeq : j = ⟨(i.1 + d) + 1, by omega⟩ := Fin.ext (by omega)
      rw [hjeq]
      exact alg.selected_succ_subset x (by omega)
    have hsub2 : alg.selected x ⟨i.1 + d, hj_lt⟩ ⊆ alg.selected x i :=
      ih (Fin.mk_le_mk.mpr (Nat.le_add_right i.1 d)) rfl
    exact hsub1.trans hsub2

lemma runState_fst_card_eq_prevSize (x : PathSpace N T) (j : Fin k) :
    (alg.runState x j.1).1.card = s.prevSize j := by
  have h := alg.runState_card x j.1 (by omega)
  rw [h, SelectionSchedule.prevSize_def]
  split_ifs <;> rfl

@[fun_prop]
lemma measurable_runState (r : ℕ) : Measurable (fun x : PathSpace N T ↦ alg.runState x r) := by
  induction r with
  | zero =>
    change Measurable (fun x : PathSpace N T ↦ (Finset.univ, initHistory x))
    exact measurable_const.prodMk measurable_initHistory
  | succ r ih =>
    by_cases hr : r < k
    · have heq : (fun x : PathSpace N T ↦ alg.runState x (r + 1)) =
          fun x ↦
            let st := alg.runState x r
            let h' := updateHistory s ⟨r, hr⟩ st.1 st.2 x
            (alg.step ⟨r, hr⟩ st.1 h', h') := by
        ext1 x
        exact alg.runState_succ_of_lt x hr
      rw [heq]
      have hS_meas : Measurable (fun x : PathSpace N T ↦ (alg.runState x r).1) :=
        measurable_fst.comp ih
      have h2_meas : Measurable (fun x : PathSpace N T ↦ (alg.runState x r).2) :=
        measurable_snd.comp ih
      have hH_meas : Measurable (fun x : PathSpace N T ↦
          updateHistory s ⟨r, hr⟩ (alg.runState x r).1 (alg.runState x r).2 x) :=
        measurable_apply_of_fintype hS_meas fun S ↦
          (measurable_updateHistory s ⟨r, hr⟩ S).comp (h2_meas.prodMk measurable_id)
      have hstep_meas : Measurable (fun x : PathSpace N T ↦
          alg.step ⟨r, hr⟩ (alg.runState x r).1
            (updateHistory s ⟨r, hr⟩ (alg.runState x r).1 (alg.runState x r).2 x)) :=
        measurable_apply_of_fintype hS_meas fun S ↦
          (alg.measurable_step ⟨r, hr⟩ S).comp
            ((measurable_updateHistory s ⟨r, hr⟩ S).comp (h2_meas.prodMk measurable_id))
      exact hstep_meas.prodMk hH_meas
    · have heq : (fun x : PathSpace N T ↦ alg.runState x (r + 1)) =
          fun x ↦ alg.runState x r := by
        ext1 x
        simp [runState, hr]
      rw [heq]
      exact ih

@[fun_prop]
lemma measurable_history (j : Fin k) : Measurable (fun x ↦ alg.history x j) := by
  have heq : (fun x : PathSpace N T ↦ alg.history x j) =
      fun x ↦ (alg.runState x (j.1 + 1)).2 := by
    ext1 x
    exact (alg.runState_snd_succ x j).symm
  rw [heq]
  exact measurable_snd.comp (alg.measurable_runState (j.1 + 1))

@[fun_prop]
lemma measurable_selected (j : Fin k) : Measurable (fun x ↦ alg.selected x j) :=
  measurable_fst.comp (alg.measurable_runState (j.1 + 1))

/-- The unique final process index $i_* \in \Sigma_k$ selected by `alg` on path `x`. -/
noncomputable def evalIndex (x : PathSpace N T) : Fin N := by
  classical
  have hne : (alg.selected x s.lastStage).Nonempty :=
    Finset.card_pos.mp (by rw [alg.selected_card, s.sizes_lastStage]; exact Nat.one_pos)
  exact hne.choose

lemma evalIndex_mem (x : PathSpace N T) :
    alg.evalIndex x ∈ alg.selected x s.lastStage := by
  classical
  have hne : (alg.selected x s.lastStage).Nonempty :=
    Finset.card_pos.mp (by rw [alg.selected_card, s.sizes_lastStage]; exact Nat.one_pos)
  exact hne.choose_spec

lemma selected_lastStage_eq_singleton (x : PathSpace N T) :
    alg.selected x s.lastStage = {alg.evalIndex x} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨alg.evalIndex_mem x, fun y hy ↦ ?_⟩
  have hcard : (alg.selected x s.lastStage).card = 1 := by
    rw [alg.selected_card, s.sizes_lastStage]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have h1 := Finset.mem_singleton.mp (ha ▸ hy)
  have h2 := Finset.mem_singleton.mp (ha ▸ alg.evalIndex_mem x)
  exact h1.trans h2.symm

lemma evalIndex_mem_selected (x : PathSpace N T) (j : Fin k) :
    alg.evalIndex x ∈ alg.selected x j :=
  alg.selected_antitone x (Fin.mk_le_mk.mpr (by have := j.isLt; omega)) (alg.evalIndex_mem x)

@[fun_prop]
lemma measurable_evalIndex : Measurable alg.evalIndex := by
  classical
  intro S _
  have heq : alg.evalIndex ⁻¹' S =
      (fun x ↦ alg.selected x s.lastStage) ⁻¹' {A : Finset (Fin N) | ∃ i ∈ S, A = {i}} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, selected_lastStage_eq_singleton]
    constructor
    · intro hx
      exact ⟨alg.evalIndex x, hx, rfl⟩
    · rintro ⟨i, hi, hsing⟩
      have heq' : alg.evalIndex x = i := Finset.singleton_injective hsing
      rwa [heq']
  rw [heq]
  exact (alg.measurable_selected s.lastStage) (MeasurableSet.of_discrete)

/-- Final terminal value $X_{i_*}(T)$ output by `alg` on path `x`. -/
noncomputable def eval (x : PathSpace N T) : ℝ :=
  x (alg.evalIndex x) (Fin.last T)

lemma eval_def (x : PathSpace N T) :
    alg.eval x = x (alg.evalIndex x) (Fin.last T) := rfl

@[simp, grind =]
lemma eval_apply (x : PathSpace N T) :
    alg.eval x = x (alg.evalIndex x) (Fin.last T) := rfl

@[fun_prop]
lemma measurable_eval : Measurable alg.eval :=
  measurable_apply_of_fintype alg.measurable_evalIndex fun i ↦
    (measurable_pi_apply (Fin.last T)).comp (measurable_pi_apply i)

lemma runState_congr (r : ℕ) (hr : r ≤ k) {x y : PathSpace N T}
    (hxy : ∀ i (t : Fin (T + 1)),
      t.1 ≤ (if _ : r = 0 then 0 else s.times ⟨r - 1, by omega⟩) → x i t = y i t) :
    alg.runState x r = alg.runState y r := by
  induction r with
  | zero =>
    simp only [runState_zero, Prod.mk.injEq, true_and]
    ext i t
    by_cases ht : t.1 = 0
    · simp [initHistory_apply, ht, hxy i t (by simp [ht])]
    · simp [initHistory_apply, ht]
  | succ r ih =>
    have hrk : r < k := by omega
    rw [runState_succ_of_lt alg x hrk, runState_succ_of_lt alg y hrk]
    dsimp only
    have hprev : alg.runState x r = alg.runState y r := by
      refine ih (by omega) fun i t ht ↦ hxy i t ?_
      simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      by_cases hr0 : r = 0
      · simp only [hr0, ↓reduceDIte] at ht
        exact ht.trans (Nat.zero_le _)
      · simp only [hr0, ↓reduceDIte] at ht
        have hle : s.times ⟨r - 1, by omega⟩ ≤ s.times ⟨r, hrk⟩ :=
          s.times_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
        exact ht.trans hle
    have hupd :
        updateHistory s ⟨r, hrk⟩ (alg.runState y r).1 (alg.runState y r).2 x =
          updateHistory s ⟨r, hrk⟩ (alg.runState y r).1 (alg.runState y r).2 y := by
      ext i t
      by_cases hcond : i ∈ (alg.runState y r).1 ∧
          s.prevTime ⟨r, hrk⟩ < t.1 ∧ t.1 ≤ s.times ⟨r, hrk⟩
      · simp only [updateHistory_apply, hcond, and_self, ↓reduceIte]
        exact hxy i t (by simpa [Nat.succ_ne_zero] using hcond.2.2)
      · simp only [updateHistory_apply, hcond, ↓reduceIte]
    rw [hprev, hupd]

lemma runState_congr_prev (j : Fin k) {x y : PathSpace N T}
    (hxy : ∀ i (t : Fin (T + 1)), t.1 ≤ s.prevTime j → x i t = y i t) :
    alg.runState x j.1 = alg.runState y j.1 := by
  refine alg.runState_congr j.1 j.2.le fun i t ht ↦ hxy i t ?_
  rw [SelectionSchedule.prevTime_def]
  split_ifs at ht ⊢ <;> exact ht

lemma selected_congr (j : Fin k) {x y : PathSpace N T}
    (hxy : ∀ i (t : Fin (T + 1)), t.1 ≤ s.times j → x i t = y i t) :
    alg.selected x j = alg.selected y j := by
  have hrun := alg.runState_congr (j.1 + 1) j.2 fun i t ht ↦ by
    apply hxy i t
    simpa [Nat.succ_ne_zero] using ht
  exact congrArg Prod.fst hrun

lemma history_congr (j : Fin k) {x y : PathSpace N T}
    (hxy : ∀ i (t : Fin (T + 1)), t.1 ≤ s.times j → x i t = y i t) :
    alg.history x j = alg.history y j := by
  have hrun := alg.runState_congr (j.1 + 1) j.2 fun i t ht ↦ by
    apply hxy i t
    simpa [Nat.succ_ne_zero] using ht
  simpa [alg.runState_snd_succ] using congrArg Prod.snd hrun

end IterativeSelectionAlg

/-! ### 4. Greedy selection algorithm and rank bijections -/

/-- Descending total order on `Fin N` with respect to `v : Fin N → ℝ`, breaking ties by index. -/
def descRel {N : ℕ} (v : Fin N → ℝ) (i j : Fin N) : Prop :=
  v j < v i ∨ (v i = v j ∧ i ≤ j)

/-- Definition lemma for `descRel`. -/
lemma descRel_def {N : ℕ} (v : Fin N → ℝ) (i j : Fin N) :
    descRel v i j ↔ v j < v i ∨ (v i = v j ∧ i ≤ j) := Iff.rfl

@[simp, grind =]
lemma descRel_apply {N : ℕ} (v : Fin N → ℝ) (i j : Fin N) :
    descRel v i j ↔ v j < v i ∨ (v i = v j ∧ i ≤ j) := Iff.rfl

private noncomputable instance {N : ℕ} (v : Fin N → ℝ) : DecidableRel (descRel v) :=
  fun _ _ ↦ Classical.dec _

lemma descRel_trans {N : ℕ} (v : Fin N → ℝ) : IsTrans (Fin N) (descRel v) where
  trans a b c hab hbc := by
    rcases hab with hab | ⟨hab_eq, hab_le⟩ <;> rcases hbc with hbc | ⟨hbc_eq, hbc_le⟩
    · exact Or.inl (lt_trans hbc hab)
    · exact Or.inl (hbc_eq ▸ hab)
    · exact Or.inl (hab_eq ▸ hbc)
    · exact Or.inr ⟨hab_eq.trans hbc_eq, le_trans hab_le hbc_le⟩

lemma descRel_antisymm {N : ℕ} (v : Fin N → ℝ) : Std.Antisymm (descRel v) where
  antisymm a b hab hba := by
    rcases hab with hab | ⟨hab_eq, hab_le⟩ <;> rcases hba with hba | ⟨_, hba_le⟩
    · exact False.elim (lt_asymm hab hba)
    · exact False.elim (hab.ne' (by linarith))
    · exact False.elim (hba.ne' (by linarith))
    · exact le_antisymm hab_le hba_le

lemma descRel_total {N : ℕ} (v : Fin N → ℝ) : Std.Total (descRel v) where
  total a b := by
    rcases lt_trichotomy (v a) (v b) with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨heq, hab⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
    · exact Or.inl (Or.inl hgt)

/-- Selects the top `m` elements of `S : Finset (Fin N)` in descending order of `v : Fin N → ℝ`
(breaking ties deterministically by index `Fin N`). -/
noncomputable def topByValue {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) (m : ℕ) :
    Finset (Fin N) :=
  ((@Finset.sort _ S (descRel v) (Classical.decRel _)
    (descRel_trans v) (descRel_antisymm v) (descRel_total v)).take m).toFinset

private lemma mem_topByValue_iff_mem_sort_take {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N))
    (m : ℕ) (a : Fin N) :
    a ∈ topByValue v S m ↔
      a ∈ ((@Finset.sort _ S (descRel v) (Classical.decRel _)
        (descRel_trans v) (descRel_antisymm v) (descRel_total v)).take m) := by
  classical
  change a ∈ ((@Finset.sort _ S (descRel v) (Classical.decRel _)
    (descRel_trans v) (descRel_antisymm v) (descRel_total v)).take m).toFinset ↔ _
  rw [List.mem_toFinset]

lemma topByValue_subset {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) (m : ℕ) :
    topByValue v S m ⊆ S := by
  classical
  have h1 : IsTrans (Fin N) (descRel v) := descRel_trans v
  have h2 : Std.Antisymm (descRel v) := descRel_antisymm v
  have h3 : Std.Total (descRel v) := descRel_total v
  intro i hi
  rw [mem_topByValue_iff_mem_sort_take] at hi
  exact (@Finset.mem_sort _ S (descRel v) (Classical.decRel _) h1 h2 h3 i).mp
    (List.mem_of_mem_take hi)

lemma topByValue_card {N : ℕ} (v : Fin N → ℝ) {S : Finset (Fin N)} {m : ℕ} (hm : m ≤ S.card) :
    (topByValue v S m).card = m := by
  classical
  have h1 : IsTrans (Fin N) (descRel v) := descRel_trans v
  have h2 : Std.Antisymm (descRel v) := descRel_antisymm v
  have h3 : Std.Total (descRel v) := descRel_total v
  have hnodup :
      ((@Finset.sort _ S (descRel v) (Classical.decRel _) h1 h2 h3).take m).Nodup :=
    (@Finset.sort_nodup _ S (descRel v) (Classical.decRel _) h1 h2 h3).take
  change (((@Finset.sort _ S (descRel v) (Classical.decRel _) h1 h2 h3).take m).toFinset).card = m
  rw [List.toFinset_card_of_nodup hnodup, List.length_take,
    @Finset.length_sort _ S (descRel v) (Classical.decRel _) h1 h2 h3]
  exact Nat.min_eq_left hm

lemma topByValue_ge_of_mem_notMem {N : ℕ} (v : Fin N → ℝ) {S : Finset (Fin N)} {m : ℕ}
    {a b : Fin N} (ha : a ∈ topByValue v S m) (hbS : b ∈ S) (hb : b ∉ topByValue v S m) :
    v b ≤ v a := by
  classical
  have h1 : IsTrans (Fin N) (descRel v) := descRel_trans v
  have h2 : Std.Antisymm (descRel v) := descRel_antisymm v
  have h3 : Std.Total (descRel v) := descRel_total v
  let L := @Finset.sort _ S (descRel v) (Classical.decRel _) h1 h2 h3
  have hpair : L.Pairwise (descRel v) :=
    @Finset.pairwise_sort _ S (descRel v) (Classical.decRel _) h1 h2 h3
  have ha_take : a ∈ L.take m := (mem_topByValue_iff_mem_sort_take v S m a).mp ha
  have hb_L : b ∈ L :=
    (@Finset.mem_sort _ S (descRel v) (Classical.decRel _) h1 h2 h3 b).mpr hbS
  have hb_not_take : b ∉ L.take m := fun h ↦
    hb ((mem_topByValue_iff_mem_sort_take v S m b).mpr h)
  obtain ⟨ia, hia, ha_eq⟩ := List.getElem_of_mem ha_take
  obtain ⟨ib, hib, hb_eq⟩ := List.getElem_of_mem hb_L
  have hia_lt_m : ia < m := by
    rw [List.length_take] at hia
    exact lt_of_lt_of_le hia (Nat.min_le_left _ _)
  have hia_L : ia < L.length := by
    rw [List.length_take] at hia
    exact lt_of_lt_of_le hia (Nat.min_le_right _ _)
  have ha_L_eq : L[ia] = a := by
    rw [← ha_eq, List.getElem_take]
  have hm_le_ib : m ≤ ib := by
    by_contra hlt
    push Not at hlt
    apply hb_not_take
    have hlt_take : ib < (L.take m).length := by
      rw [List.length_take]
      exact lt_min hlt hib
    refine List.mem_of_getElem (i := ib) (h := hlt_take) ?_
    rw [List.getElem_take]
    exact hb_eq
  have hrel : descRel v L[ia] L[ib] :=
    hpair.rel_get_of_lt (Fin.mk_lt_mk.mpr (lt_of_lt_of_le hia_lt_m hm_le_ib))
  rw [ha_L_eq, hb_eq] at hrel
  rcases hrel with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.symm.le

lemma mem_topByValue_iff_card_lt {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) (m : ℕ) (a : Fin N) :
    a ∈ topByValue v S m ↔
      a ∈ S ∧ (S.filter fun b ↦ (v a < v b ∨ (v b = v a ∧ b ≤ a)) ∧ b ≠ a).card < m := by
  classical
  have h1 : IsTrans (Fin N) (descRel v) := descRel_trans v
  have h2 : Std.Antisymm (descRel v) := descRel_antisymm v
  have h3 : Std.Total (descRel v) := descRel_total v
  let L := @Finset.sort _ S (descRel v) (Classical.decRel _) h1 h2 h3
  have hpair : L.Pairwise (descRel v) :=
    @Finset.pairwise_sort _ S (descRel v) (Classical.decRel _) h1 h2 h3
  have hnodup : L.Nodup :=
    @Finset.sort_nodup _ S (descRel v) (Classical.decRel _) h1 h2 h3
  have hdesc : ∀ b : Fin N, descRel v b a ↔ (v a < v b ∨ (v b = v a ∧ b ≤ a)) := fun _ ↦ Iff.rfl
  simp_rw [← hdesc]
  constructor
  · intro ha
    have ha_take : a ∈ L.take m := (mem_topByValue_iff_mem_sort_take v S m a).mp ha
    have haS : a ∈ S := topByValue_subset v S m ha
    obtain ⟨ia, hia, ha_eq⟩ := List.getElem_of_mem ha_take
    have hia_lt_m : ia < m := by
      rw [List.length_take] at hia
      exact lt_of_lt_of_le hia (Nat.min_le_left _ _)
    have hia_L : ia < L.length := by
      rw [List.length_take] at hia
      exact lt_of_lt_of_le hia (Nat.min_le_right _ _)
    have ha_L_eq : L[ia] = a := by
      rw [← ha_eq, List.getElem_take]
    refine ⟨haS, ?_⟩
    have hsub : (S.filter fun b ↦ descRel v b a ∧ b ≠ a) ⊆ (L.take ia).toFinset := by
      intro b hb
      rw [Finset.mem_filter] at hb
      obtain ⟨hbS, hrel, hne⟩ := hb
      have hbL : b ∈ L :=
        (@Finset.mem_sort _ S (descRel v) (Classical.decRel _) h1 h2 h3 b).mpr hbS
      obtain ⟨ib, hib, hb_eq⟩ := List.getElem_of_mem hbL
      have hib_lt : ib < ia := by
        by_contra hge
        push Not at hge
        have hle_ia : ia ≤ ib := hge
        rcases eq_or_lt_of_le hle_ia with heq_idx | hlt
        · subst heq_idx
          exact hne (hb_eq.symm.trans ha_L_eq)
        · have hrel2 : descRel v L[ia] L[ib] := hpair.rel_get_of_lt hlt
          rw [ha_L_eq, hb_eq] at hrel2
          exact hne (Std.Antisymm.antisymm _ _ hrel hrel2)
      rw [List.mem_toFinset]
      have hlt_take : ib < (L.take ia).length := by
        rw [List.length_take]
        exact lt_min hib_lt hib
      refine List.mem_of_getElem (i := ib) (h := hlt_take) ?_
      rw [List.getElem_take]
      exact hb_eq
    have hcard_le : (S.filter fun b ↦ descRel v b a ∧ b ≠ a).card ≤ (L.take ia).toFinset.card :=
      Finset.card_le_card hsub
    have hcard_take : (L.take ia).toFinset.card = ia := by
      rw [List.toFinset_card_of_nodup hnodup.take, List.length_take, Nat.min_eq_left hia_L.le]
    omega
  · rintro ⟨haS, hcard⟩
    have haL : a ∈ L :=
      (@Finset.mem_sort _ S (descRel v) (Classical.decRel _) h1 h2 h3 a).mpr haS
    obtain ⟨ia, hia, ha_eq⟩ := List.getElem_of_mem haL
    have hia_lt_m : ia < m := by
      by_contra hge
      push Not at hge
      have hm_le_ia : m ≤ ia := hge
      have hsub : (L.take m).toFinset ⊆ S.filter fun b ↦ descRel v b a ∧ b ≠ a := by
        intro b hb
        rw [List.mem_toFinset] at hb
        obtain ⟨ib, hib, hb_eq⟩ := List.getElem_of_mem hb
        have hib_lt_m : ib < m := by
          rw [List.length_take] at hib
          exact lt_of_lt_of_le hib (Nat.min_le_left _ _)
        have hib_L : ib < L.length := by
          rw [List.length_take] at hib
          exact lt_of_lt_of_le hib (Nat.min_le_right _ _)
        have hbL_eq : L[ib] = b := by
          rw [← hb_eq, List.getElem_take]
        have hib_lt_ia : ib < ia := lt_of_lt_of_le hib_lt_m hm_le_ia
        have hrel : descRel v b a := by
          rw [← hbL_eq, ← ha_eq]
          exact hpair.rel_get_of_lt hib_lt_ia
        have hne : b ≠ a := by
          rw [← hbL_eq, ← ha_eq]
          exact fun heq ↦ absurd (hnodup.getElem_inj_iff.mp heq) (Nat.ne_of_lt hib_lt_ia)
        exact Finset.mem_filter.mpr
          ⟨(@Finset.mem_sort _ S (descRel v) (Classical.decRel _) h1 h2 h3 b).mp
            (List.mem_of_mem_take hb), hrel, hne⟩
      have hm_le_L : m ≤ L.length := hm_le_ia.trans hia.le
      have hcard_take : (L.take m).toFinset.card = m := by
        rw [List.toFinset_card_of_nodup hnodup.take, List.length_take, Nat.min_eq_left hm_le_L]
      have hle := Finset.card_le_card hsub
      omega
    rw [mem_topByValue_iff_mem_sort_take]
    have hlt_take : ia < (L.take m).length := by
      rw [List.length_take]
      exact lt_min hia_lt_m hia
    refine List.mem_of_getElem (i := ia) (h := hlt_take) ?_
    rw [List.getElem_take]
    exact ha_eq

private lemma measurableSet_descRel {N : ℕ} (b a : Fin N) :
    MeasurableSet {v : Fin N → ℝ | v a < v b ∨ (v b = v a ∧ b ≤ a)} := by
  have heq : {v : Fin N → ℝ | v a < v b ∨ (v b = v a ∧ b ≤ a)} =
      {v : Fin N → ℝ | v a < v b} ∪
        ({v : Fin N → ℝ | v b = v a} ∩ {v : Fin N → ℝ | b ≤ a}) := by
    ext v
    simp
  rw [heq]
  exact (measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)).union
    ((measurableSet_eq_fun (measurable_pi_apply b) (measurable_pi_apply a)).inter
      (if h : b ≤ a then by simp [h] else by simp [h]))

@[fun_prop]
lemma measurable_topByValue {N : ℕ} (S : Finset (Fin N)) (m : ℕ) :
    Measurable (fun v : Fin N → ℝ ↦ topByValue v S m) := by
  classical
  rw [measurable_finset_iff]
  intro a
  simp only [mem_topByValue_iff_card_lt]
  by_cases haS : a ∈ S
  · simp only [haS, true_and]
    have hcard_meas :
        Measurable (fun v : Fin N → ℝ ↦
          (S.filter fun b ↦ (v a < v b ∨ (v b = v a ∧ b ≤ a)) ∧ b ≠ a).card) := by
      have heq :
          (fun v : Fin N → ℝ ↦
            (S.filter fun b ↦ (v a < v b ∨ (v b = v a ∧ b ≤ a)) ∧ b ≠ a).card) =
          fun v ↦ ∑ b ∈ S, if (v a < v b ∨ (v b = v a ∧ b ≤ a)) ∧ b ≠ a then 1 else 0 := by
        ext1 v
        rw [Finset.card_filter]
      rw [heq]
      refine Finset.measurable_sum S fun b _ ↦ ?_
      by_cases hba : b = a
      · subst hba
        simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]
        exact measurable_const
      · have hcond : ∀ v : Fin N → ℝ,
            ((v a < v b ∨ (v b = v a ∧ b ≤ a)) ∧ b ≠ a) ↔
              (v a < v b ∨ (v b = v a ∧ b ≤ a)) := fun _ ↦ and_iff_left hba
        simp_rw [hcond]
        exact Measurable.ite (measurableSet_descRel b a) measurable_const measurable_const
    exact (Measurable.of_discrete (f := fun c : ℕ ↦ c < m)).comp hcard_meas
  · simp [haS]

/-- The **greedy selection algorithm** (`Alg*`): at each stage `j`, selects the `s.sizes j`
currently surviving processes with the largest observed values at time `t_j = s.times j`. -/
noncomputable def greedyAlg {N T k : ℕ} (s : SelectionSchedule N T k) :
    IterativeSelectionAlg s where
  step j S h := topByValue (fun i ↦ h i (s.timeFin j)) S (s.sizes j)
  measurable_step j S := by
    have heval : Measurable (fun (h : PathSpace N T) (i : Fin N) ↦ h i (s.timeFin j)) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (s.timeFin j)).comp (measurable_pi_apply i)
    exact (measurable_topByValue S (s.sizes j)).comp heval
  step_subset j S h _ := topByValue_subset _ S (s.sizes j)
  step_card j S h hS :=
    topByValue_card _ (hS.symm ▸ (s.sizes_lt_prevSize j).le)

lemma greedyAlg_selected_zero {N T k : ℕ} (s : SelectionSchedule N T k) (x : PathSpace N T) :
    (greedyAlg s).selected x ⟨0, s.k_pos⟩ =
      topByValue (fun i ↦ x i (s.timeFin ⟨0, s.k_pos⟩)) Finset.univ (s.sizes ⟨0, s.k_pos⟩) := by
  rw [IterativeSelectionAlg.selected_eq_step]
  change topByValue (fun i ↦ (greedyAlg s).history x ⟨0, s.k_pos⟩ i (s.timeFin ⟨0, s.k_pos⟩))
    ((greedyAlg s).runState x 0).1 (s.sizes ⟨0, s.k_pos⟩) = _
  have hprev : (greedyAlg s).runState x 0 = (Finset.univ, initHistory x) := rfl
  congr 1
  funext i
  simp [IterativeSelectionAlg.history, hprev, updateHistory_apply, s.times_pos ⟨0, s.k_pos⟩]

lemma topByValue_congr {N : ℕ} {u v : Fin N → ℝ} {S : Finset (Fin N)} (m : ℕ)
    (huv : ∀ i ∈ S, u i = v i) :
    topByValue u S m = topByValue v S m := by
  ext a
  simp only [mem_topByValue_iff_card_lt]
  refine and_congr_right fun haS ↦ ?_
  have hfilt : (S.filter fun b ↦ (u a < u b ∨ (u b = u a ∧ b ≤ a)) ∧ b ≠ a) =
      (S.filter fun b ↦ (v a < v b ∨ (v b = v a ∧ b ≤ a)) ∧ b ≠ a) := by
    ext b
    simp only [Finset.mem_filter]
    refine and_congr_right fun hbS ↦ ?_
    rw [huv a haS, huv b hbS]
  rw [hfilt]

lemma greedyAlg_selected_eq {N T k : ℕ} (s : SelectionSchedule N T k) (x : PathSpace N T)
    (j : Fin k) :
    (greedyAlg s).selected x j =
      topByValue (fun i ↦ x i (s.timeFin j)) ((greedyAlg s).runState x j.1).1 (s.sizes j) := by
  rw [IterativeSelectionAlg.selected_eq_step]
  change topByValue (fun i ↦ (greedyAlg s).history x j i (s.timeFin j))
    ((greedyAlg s).runState x j.1).1 (s.sizes j) = _
  refine topByValue_congr (s.sizes j) fun i hi ↦ ?_
  simp [IterativeSelectionAlg.history, updateHistory_apply, hi, s.prevTime_lt_times j]

lemma greedyAlg_selected_succ {N T k : ℕ} (s : SelectionSchedule N T k) (x : PathSpace N T)
    {m : ℕ} (hm : m + 1 < k) :
    (greedyAlg s).selected x ⟨m + 1, hm⟩ =
      topByValue (fun i ↦ x i (s.timeFin ⟨m + 1, hm⟩))
        ((greedyAlg s).selected x ⟨m, by omega⟩) (s.sizes ⟨m + 1, hm⟩) :=
  greedyAlg_selected_eq s x ⟨m + 1, hm⟩

end Papers.arxiv_2506_17941

