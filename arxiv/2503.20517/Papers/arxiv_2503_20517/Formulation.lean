module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingshi Cui, Kunting Qi, Byran Smucker, and
   Durai Sundarmoorthi, "A Multi-Objective Capacity-Constrained Optimization of Corn Planting
   Scheduling", arXiv:2503.20517 (v1), https://arxiv.org/abs/2503.20517v1. Original paper copyright
   (c) 2025 Mingshi Cui, Kunting Qi, Byran Smucker, and Durai Sundarmoorthi, licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Corn Planting Windows, GDU Harvest Stopping Days, and Weekly Harvest Conservation

This module formalizes the planting-window decision space, cumulative Growing Degree Unit (GDU)
harvest stopping times, weekly harvest aggregation, seasonal harvest conservation laws, dataset
parameters, and a concrete two-week schedule benchmark for corn planting scheduling
(`arXiv:2503.20517v1`, Sections 2.1–2.2):

- **Planting window feasibility and finite schedule enumeration**:
  `Papers.arxiv_2503_20517.IsPlantingFeasible` characterizes planting schedules `p : Fin n → Fin D`
  satisfying `L i ≤ p i ∧ p i ≤ U i` for every seed population `i`, and
  `Papers.arxiv_2503_20517.feasibleSchedules` enumerates the finite Cartesian product
  `∏ᵢ [L i, U i]` of feasible schedules with exact cardinality `∏ᵢ ((U i).1 + 1 - (L i).1)`.
- **Cumulative GDUs and first-passage harvest stopping day**:
  `Papers.arxiv_2503_20517.cumGDU` sums daily predicted GDUs `gHat k` over `Finset.Icc p d`, and
  `Papers.arxiv_2503_20517.harvestDay` selects the earliest day `d ≥ p` whose cumulative GDU sum
  strictly exceeds the population threshold `gReq` (`none` if unreached within the `D`-day
  horizon). Under nonnegative daily GDUs (`∀ k, 0 ≤ gHat k`), cumulative GDUs are monotone in the
  ending day and antitone in the planting day, harvest readiness is characterized by strict
  threshold exceedance on the final horizon day `⊤ : Fin D`, earlier planting dates yield earlier
  or equal harvest stopping days (`harvestDay_mono_of_nonneg`), and harvest readiness at window
  upper bounds `U i` guarantees harvest readiness for every feasible schedule `p`
  (`harvestDay_isSome_of_isPlantingFeasible`).
- **Weekly harvest partition and seasonal harvest conservation**:
  `Papers.arxiv_2503_20517.calendarWeek` maps horizon days `Fin D` monotonically to 7-day calendar
  weeks `Fin W` (`D ≤ 7 * W`). `Papers.arxiv_2503_20517.harvestPopSet` collects the seed
  populations `i` harvested in week `j`, partitioning `Finset.univ` into pairwise disjoint weekly
  subsets whenever every population reaches harvest within the horizon, so the sum of
  `Papers.arxiv_2503_20517.weeklyHarvest` across all `W` weeks conserves the total seasonal harvest
  `∑ i, h i` (`sum_weeklyHarvest_eq_sum`, `sum_weeklyHarvest_eq_sum_of_feasible`) and admits at
  least one strictly positive harvest week whenever `0 < ∑ i, h i`
  (`exists_weeklyHarvest_pos_of_feasible`).
- **Dataset parameters and two-week concrete benchmark**:
  `site0PopCount`, `site1PopCount`, `totalPopCount`, `site0Scenario1Cap`, `site1Scenario1Cap`,
  `minReqGDU`, and `maxReqGDU` record the 2021 Syngenta Crop Challenge dataset constants, and an
  explicit `n = 2, D = 14, W = 2` instance demonstrates how shifting planting dates within feasible
  windows moves a population's harvest stopping day across a week boundary while preserving total
  seasonal harvest (`benchmark_harvest_shift_and_conservation`).

## Main declarations

- `Papers.arxiv_2503_20517.IsPlantingFeasible`,
  `Papers.arxiv_2503_20517.IsPlantingFeasible.window_le`,
  `Papers.arxiv_2503_20517.isPlantingFeasible_left`,
  `Papers.arxiv_2503_20517.isPlantingFeasible_right`,
  `Papers.arxiv_2503_20517.feasibleSchedules`,
  `Papers.arxiv_2503_20517.mem_feasibleSchedules_iff`,
  `Papers.arxiv_2503_20517.feasibleSchedules_nonempty_iff`,
  `Papers.arxiv_2503_20517.card_feasibleSchedules`.
- `Papers.arxiv_2503_20517.cumGDU`, `Papers.arxiv_2503_20517.cumGDU_mono_right`,
  `Papers.arxiv_2503_20517.cumGDU_anti_left`,
  `Papers.arxiv_2503_20517.harvestCandidates`,
  `Papers.arxiv_2503_20517.harvestDay`,
  `Papers.arxiv_2503_20517.harvestDay_eq_some_iff`,
  `Papers.arxiv_2503_20517.harvestDay_eq_none_iff`,
  `Papers.arxiv_2503_20517.harvestDay_isSome_iff`,
  `Papers.arxiv_2503_20517.harvestDay_isSome_iff_lt_last`,
  `Papers.arxiv_2503_20517.harvestDay_mono_of_nonneg`,
  `Papers.arxiv_2503_20517.harvestDay_isSome_of_isPlantingFeasible`.
- `Papers.arxiv_2503_20517.calendarWeek`, `Papers.arxiv_2503_20517.calendarWeek_mono`,
  `Papers.arxiv_2503_20517.harvestPopSet`,
  `Papers.arxiv_2503_20517.disjoint_harvestPopSet_of_ne`,
  `Papers.arxiv_2503_20517.biUnion_harvestPopSet_eq_univ`,
  `Papers.arxiv_2503_20517.weeklyHarvest`,
  `Papers.arxiv_2503_20517.weeklyHarvest_pos_iff`,
  `Papers.arxiv_2503_20517.sum_weeklyHarvest_eq_sum`,
  `Papers.arxiv_2503_20517.sum_weeklyHarvest_eq_sum_of_feasible`,
  `Papers.arxiv_2503_20517.exists_weeklyHarvest_pos_of_feasible`.
- `Papers.arxiv_2503_20517.site0PopCount`, `Papers.arxiv_2503_20517.site1PopCount`,
  `Papers.arxiv_2503_20517.totalPopCount`, `Papers.arxiv_2503_20517.site0Scenario1Cap`,
  `Papers.arxiv_2503_20517.site1Scenario1Cap`, `Papers.arxiv_2503_20517.minReqGDU`,
  `Papers.arxiv_2503_20517.maxReqGDU`,
  `Papers.arxiv_2503_20517.site0PopCount_add_site1PopCount`,
  `Papers.arxiv_2503_20517.minReqGDU_lt_maxReqGDU`,
  `Papers.arxiv_2503_20517.benchmark_harvest_shift_and_conservation`.

## Source correspondence

Anchored to `article.tex` (`arXiv:2503.20517v1`):

- Section 2.1 (`Description`, lines 158–199) and Table 1 (`\label{tab:data_description}`,
  lines 169–189): `site0PopCount`, `site1PopCount`, `totalPopCount`, `site0Scenario1Cap`,
  `site1Scenario1Cap`, `minReqGDU`, `maxReqGDU`, `site0PopCount_add_site1PopCount`,
  `minReqGDU_lt_maxReqGDU`, `site1Scenario1Cap_lt_site0Scenario1Cap`,
  `site0Scenario1Cap_pos`, `site1Scenario1Cap_pos`.
- Section 2.2 (`Mathematical Formulation`, `\label{sec:problem}`, lines 200–203):
  - Planting decision variables and window bounds `L(s_i) ≤ p_i ≤ U(s_i)`:
    `IsPlantingFeasible`, `isPlantingFeasible_def`, `isPlantingFeasible_iff`,
    `IsPlantingFeasible.window_le`, `isPlantingFeasible_left`, `isPlantingFeasible_right`,
    `feasibleSchedules`, `feasibleSchedules_def`, `mem_feasibleSchedules_iff`,
    `feasibleSchedules_nonempty_iff`, `card_feasibleSchedules`.
  - Cumulative daily predicted GDUs `∑_{d = p_i}^{d'} gHat_d` and harvest stopping day
    `d* = arg min_{d' ∈ [p_i, D]} { ∑_{d = p_i}^{d'} gHat_d > g(s_i) }`:
    `cumGDU`, `cumGDU_def`, `cumGDU_self`, `cumGDU_eq_zero_of_lt`, `cumGDU_const`,
    `cumGDU_nonneg`, `cumGDU_mono_right`, `cumGDU_anti_left`, `harvestCandidates`,
    `harvestCandidates_def`, `mem_harvestCandidates_iff`, `harvestDay`, `harvestDay_def`,
    `harvestDay_eq_some_iff`, `cumGDU_le_of_lt_harvestDay`, `harvestDay_eq_none_iff`,
    `harvestDay_isSome_iff`, `harvestDay_isSome_iff_lt_last`, `harvestDay_mono_of_nonneg`,
    `harvestDay_isSome_of_isPlantingFeasible`.
  - Weekly harvest population sets `H_j` and weekly harvest quantities
    `h_j(p) = ∑_{i ∈ H_j} h(s_i)`:
    `calendarWeek`, `calendarWeek_def`, `val_calendarWeek`, `calendarWeek_mono`,
    `harvestPopSet`, `harvestPopSet_def`, `mem_harvestPopSet_iff`,
    `disjoint_harvestPopSet_of_ne`, `biUnion_harvestPopSet_eq_univ`, `weeklyHarvest`,
    `weeklyHarvest_def`, `weeklyHarvest_nonneg`, `weeklyHarvest_pos_iff`,
    `sum_weeklyHarvest_eq_sum`, `sum_weeklyHarvest_eq_sum_of_feasible`,
    `exists_weeklyHarvest_pos_of_feasible`, `benchmark_harvest_shift_and_conservation`.
-/

@[expose] public section

namespace Papers.arxiv_2503_20517

/-! ### Planting Window Feasibility and Schedule Enumeration -/

section PlantingWindows

/-- Planting-window feasibility for a schedule `p : Fin n → Fin D` relative to earliest allowed
planting days `L` and latest allowed planting days `U`: every seed population `i` satisfies
`L i ≤ p i ∧ p i ≤ U i`. -/
def IsPlantingFeasible {n D : ℕ} (L U p : Fin n → Fin D) : Prop :=
  ∀ i, L i ≤ p i ∧ p i ≤ U i

/-- Definitional expansion of `IsPlantingFeasible`. -/
theorem isPlantingFeasible_def {n D : ℕ} (L U p : Fin n → Fin D) :
    IsPlantingFeasible L U p = (∀ i, L i ≤ p i ∧ p i ≤ U i) :=
  rfl

@[simp, grind =]
theorem isPlantingFeasible_iff {n D : ℕ} {L U p : Fin n → Fin D} :
    IsPlantingFeasible L U p ↔ ∀ i, L i ≤ p i ∧ p i ≤ U i :=
  Iff.rfl

/-- Any feasible planting schedule witnesses `L i ≤ U i` for every seed population `i`. -/
theorem IsPlantingFeasible.window_le {n D : ℕ} {L U p : Fin n → Fin D}
    (h : IsPlantingFeasible L U p) (i : Fin n) : L i ≤ U i :=
  (h i).1.trans (h i).2

/-- Planting every seed population on its earliest allowed day `L i` is feasible whenever all
planting windows satisfy `L i ≤ U i`. -/
theorem isPlantingFeasible_left {n D : ℕ} {L U : Fin n → Fin D} (hLU : ∀ i, L i ≤ U i) :
    IsPlantingFeasible L U L :=
  fun i ↦ ⟨le_rfl, hLU i⟩

/-- Planting every seed population on its latest allowed day `U i` is feasible whenever all
planting windows satisfy `L i ≤ U i`. -/
theorem isPlantingFeasible_right {n D : ℕ} {L U : Fin n → Fin D} (hLU : ∀ i, L i ≤ U i) :
    IsPlantingFeasible L U U :=
  fun i ↦ ⟨hLU i, le_rfl⟩

/-- Finite Cartesian-product set `∏ᵢ [L i, U i]` of all window-feasible planting schedules
`p : Fin n → Fin D`. -/
def feasibleSchedules {n D : ℕ} (L U : Fin n → Fin D) : Finset (Fin n → Fin D) :=
  Fintype.piFinset fun i ↦ Finset.Icc (L i) (U i)

/-- Definitional expansion of `feasibleSchedules` via `Fintype.piFinset`. -/
theorem feasibleSchedules_def {n D : ℕ} (L U : Fin n → Fin D) :
    feasibleSchedules L U = Fintype.piFinset fun i ↦ Finset.Icc (L i) (U i) :=
  rfl

@[simp, grind =]
theorem mem_feasibleSchedules_iff {n D : ℕ} {L U p : Fin n → Fin D} :
    p ∈ feasibleSchedules L U ↔ IsPlantingFeasible L U p := by
  simp only [feasibleSchedules_def, Fintype.mem_piFinset, Finset.mem_Icc, isPlantingFeasible_iff]

@[simp, grind =]
theorem feasibleSchedules_nonempty_iff {n D : ℕ} {L U : Fin n → Fin D} :
    (feasibleSchedules L U).Nonempty ↔ ∀ i, L i ≤ U i := by
  rw [Finset.Nonempty]
  simp only [mem_feasibleSchedules_iff]
  exact ⟨fun ⟨_, hp⟩ ↦ hp.window_le, fun hLU ↦ ⟨L, isPlantingFeasible_left hLU⟩⟩

/-- Exact cardinality `∏ᵢ ((U i).1 + 1 - (L i).1)` of `feasibleSchedules L U`. When any window is
inverted (`U i < L i`), truncated `ℕ` subtraction evaluates `(U i).1 + 1 - (L i).1` to `0` and the
product vanishes accordingly. -/
theorem card_feasibleSchedules {n D : ℕ} (L U : Fin n → Fin D) :
    (feasibleSchedules L U).card = ∏ i : Fin n, ((U i).1 + 1 - (L i).1) := by
  simp only [feasibleSchedules_def, Fintype.card_piFinset, Fin.card_Icc]

end PlantingWindows

/-! ### Cumulative GDUs and Harvest Stopping Day -/

section HarvestStoppingDay

/-- Cumulative predicted Growing Degree Units `∑_{k ∈ [p, d]} gHat k` accumulated from planting day
`p` through day `d` inclusive. When `d < p`, `Finset.Icc p d` is empty and the sum is `0`. -/
def cumGDU {D : ℕ} (gHat : Fin D → ℝ) (p d : Fin D) : ℝ :=
  ∑ k ∈ Finset.Icc p d, gHat k

/-- Definitional expansion of `cumGDU` over `Finset.Icc p d`. -/
theorem cumGDU_def {D : ℕ} (gHat : Fin D → ℝ) (p d : Fin D) :
    cumGDU gHat p d = ∑ k ∈ Finset.Icc p d, gHat k :=
  rfl

@[simp, grind =]
theorem cumGDU_self {D : ℕ} (gHat : Fin D → ℝ) (p : Fin D) :
    cumGDU gHat p p = gHat p := by
  rw [cumGDU_def, Finset.Icc_self, Finset.sum_singleton]

/-- Strictly before the planting day (`d < p`), `Finset.Icc p d` is empty and `cumGDU gHat p d = 0`.
-/
theorem cumGDU_eq_zero_of_lt {D : ℕ} (gHat : Fin D → ℝ) {p d : Fin D} (h : d < p) :
    cumGDU gHat p d = 0 := by
  rw [cumGDU_def, Finset.Icc_eq_empty_of_lt h, Finset.sum_empty]

/-- Closed-form evaluation of `cumGDU` for a constant daily GDU profile `fun _ ↦ c`:
`((d.1 + 1 - p.1 : ℕ) : ℝ) * c`. -/
theorem cumGDU_const {D : ℕ} (c : ℝ) (p d : Fin D) :
    cumGDU (fun _ ↦ c) p d = ((d.1 + 1 - p.1 : ℕ) : ℝ) * c := by
  rw [cumGDU_def, Finset.sum_const, Fin.card_Icc, nsmul_eq_mul]

/-- Nonnegativity of `cumGDU` whenever all daily GDU predictions are nonnegative
(`∀ k, 0 ≤ gHat k`). -/
theorem cumGDU_nonneg {D : ℕ} {gHat : Fin D → ℝ} (hg : ∀ k, 0 ≤ gHat k) (p d : Fin D) :
    0 ≤ cumGDU gHat p d :=
  Finset.sum_nonneg fun k _ ↦ hg k

/-- Monotonicity of `cumGDU gHat p d` in the ending day `d` under nonnegative daily GDUs
(`∀ k, 0 ≤ gHat k`). -/
theorem cumGDU_mono_right {D : ℕ} {gHat : Fin D → ℝ} (hg : ∀ k, 0 ≤ gHat k)
    {p d₁ d₂ : Fin D} (hd : d₁ ≤ d₂) :
    cumGDU gHat p d₁ ≤ cumGDU gHat p d₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hd) fun k _ _ ↦ hg k

/-- Antitonicity of `cumGDU gHat p d` in the planting day `p` under nonnegative daily GDUs
(`∀ k, 0 ≤ gHat k`): planting earlier (`p₁ ≤ p₂`) accumulates at least as many GDUs through any
fixed day `d`. -/
theorem cumGDU_anti_left {D : ℕ} {gHat : Fin D → ℝ} (hg : ∀ k, 0 ≤ gHat k)
    {p₁ p₂ d : Fin D} (hp : p₁ ≤ p₂) :
    cumGDU gHat p₂ d ≤ cumGDU gHat p₁ d :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hp) fun k _ _ ↦ hg k

/-- Candidate harvest days `{ d ≥ p | gReq < cumGDU gHat p d }` on which cumulative predicted GDUs
from planting day `p` strictly exceed the required threshold `gReq`. -/
noncomputable def harvestCandidates {D : ℕ} (gHat : Fin D → ℝ) (gReq : ℝ) (p : Fin D) :
    Finset (Fin D) :=
  (Finset.Ici p).filter fun d ↦ gReq < cumGDU gHat p d

/-- Definitional expansion of `harvestCandidates`. -/
theorem harvestCandidates_def {D : ℕ} (gHat : Fin D → ℝ) (gReq : ℝ) (p : Fin D) :
    harvestCandidates gHat gReq p = (Finset.Ici p).filter fun d ↦ gReq < cumGDU gHat p d :=
  rfl

@[simp, grind =]
theorem mem_harvestCandidates_iff {D : ℕ} {gHat : Fin D → ℝ} {gReq : ℝ} {p d : Fin D} :
    d ∈ harvestCandidates gHat gReq p ↔ p ≤ d ∧ gReq < cumGDU gHat p d := by
  rw [harvestCandidates_def, Finset.mem_filter, Finset.mem_Ici]

/-- First-passage harvest stopping day `d* = min { d ≥ p | gReq < cumGDU gHat p d }` for a seed
population planted on day `p` with required GDUs `gReq`, returning `none` if `cumGDU gHat p d`
never strictly exceeds `gReq` on `Finset.Ici p`. -/
noncomputable def harvestDay {D : ℕ} (gHat : Fin D → ℝ) (gReq : ℝ) (p : Fin D) :
    Option (Fin D) :=
  if h : (harvestCandidates gHat gReq p).Nonempty then
    some ((harvestCandidates gHat gReq p).min' h)
  else
    none

/-- Definitional expansion of `harvestDay` via `Finset.min'` on `harvestCandidates`. -/
theorem harvestDay_def {D : ℕ} (gHat : Fin D → ℝ) (gReq : ℝ) (p : Fin D) :
    harvestDay gHat gReq p =
      if h : (harvestCandidates gHat gReq p).Nonempty then
        some ((harvestCandidates gHat gReq p).min' h)
      else
        none :=
  rfl

/-- Exact characterization of `harvestDay gHat gReq p = some d`: `d` is at or after planting day
`p`, cumulative GDUs on `[p, d]` strictly exceed `gReq`, and `d ≤ d'` for every day `d' ≥ p` with
`gReq < cumGDU gHat p d'`. -/
theorem harvestDay_eq_some_iff {D : ℕ} {gHat : Fin D → ℝ} {gReq : ℝ} {p d : Fin D} :
    harvestDay gHat gReq p = some d ↔
      p ≤ d ∧ gReq < cumGDU gHat p d ∧ ∀ d', p ≤ d' → gReq < cumGDU gHat p d' → d ≤ d' := by
  rw [harvestDay_def]
  split_ifs with hne
  · simp only [Option.some.injEq]
    refine ⟨fun hd ↦ ?_, fun ⟨hpd, hgt, hmin⟩ ↦ ?_⟩
    · subst hd
      have hmem := mem_harvestCandidates_iff.mp (Finset.min'_mem _ hne)
      exact ⟨hmem.1, hmem.2,
        fun d' hp' hg' ↦ Finset.min'_le _ d' (mem_harvestCandidates_iff.mpr ⟨hp', hg'⟩)⟩
    · exact le_antisymm
        (Finset.min'_le _ d (mem_harvestCandidates_iff.mpr ⟨hpd, hgt⟩))
        (by
          have hm := mem_harvestCandidates_iff.mp (Finset.min'_mem _ hne)
          exact hmin _ hm.1 hm.2)
  · simp only [false_iff, not_and]
    intro hpd hgt _
    exact hne ⟨d, mem_harvestCandidates_iff.mpr ⟨hpd, hgt⟩⟩

/-- On every day `d'` in `[p, d)` strictly prior to `harvestDay gHat gReq p = some d`, cumulative
GDUs remain at most `gReq`. -/
theorem cumGDU_le_of_lt_harvestDay {D : ℕ} {gHat : Fin D → ℝ} {gReq : ℝ} {p d d' : Fin D}
    (hd : harvestDay gHat gReq p = some d) (hp : p ≤ d') (hlt : d' < d) :
    cumGDU gHat p d' ≤ gReq := by
  by_contra! hgt
  exact not_le_of_gt hlt ((harvestDay_eq_some_iff.mp hd).2.2 d' hp hgt)

/-- `harvestDay gHat gReq p = none` if and only if cumulative GDUs stay at most `gReq` on every
day `d ≥ p` within the `D`-day horizon. -/
theorem harvestDay_eq_none_iff {D : ℕ} {gHat : Fin D → ℝ} {gReq : ℝ} {p : Fin D} :
    harvestDay gHat gReq p = none ↔ ∀ d, p ≤ d → cumGDU gHat p d ≤ gReq := by
  rw [harvestDay_def]
  split_ifs with hne
  · simp only [false_iff, not_forall]
    obtain ⟨d, hd⟩ := hne
    obtain ⟨hpd, hgt⟩ := mem_harvestCandidates_iff.mp hd
    exact ⟨d, hpd, not_le_of_gt hgt⟩
  · simp only [true_iff]
    intro d hpd
    by_contra! hgt
    exact hne ⟨d, mem_harvestCandidates_iff.mpr ⟨hpd, hgt⟩⟩

/-- `harvestDay gHat gReq p` succeeds (`isSome`) if and only if some day `d ≥ p` within the
horizon satisfies `gReq < cumGDU gHat p d`. -/
theorem harvestDay_isSome_iff {D : ℕ} {gHat : Fin D → ℝ} {gReq : ℝ} {p : Fin D} :
    (harvestDay gHat gReq p).isSome ↔ ∃ d, p ≤ d ∧ gReq < cumGDU gHat p d := by
  rw [harvestDay_def]
  split_ifs with hne
  · simp only [Option.isSome_some, true_iff]
    obtain ⟨d, hd⟩ := hne
    exact ⟨d, mem_harvestCandidates_iff.mp hd⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro d hpd hgt
    exact hne ⟨d, mem_harvestCandidates_iff.mpr ⟨hpd, hgt⟩⟩

/-- Over a nonempty horizon `[NeZero D]` with nonnegative daily GDUs (`∀ k, 0 ≤ gHat k`),
`harvestDay gHat gReq p` succeeds if and only if cumulative GDUs through the final horizon day
`⊤ : Fin D` (`D - 1`) strictly exceed `gReq`. -/
theorem harvestDay_isSome_iff_lt_last {D : ℕ} [NeZero D] {gHat : Fin D → ℝ}
    (hg : ∀ k, 0 ≤ gHat k) {gReq : ℝ} {p : Fin D} :
    (harvestDay gHat gReq p).isSome ↔ gReq < cumGDU gHat p ⊤ := by
  rw [harvestDay_isSome_iff]
  exact ⟨fun ⟨d, _, hd⟩ ↦ hd.trans_le (cumGDU_mono_right hg le_top), fun h ↦ ⟨⊤, le_top, h⟩⟩

/-- Monotonicity of the harvest stopping day under nonnegative daily GDUs (`∀ k, 0 ≤ gHat k`): if
`p₁ ≤ p₂` and planting on the later day `p₂` reaches harvest on day `d₂`, then planting on the
earlier day `p₁` reaches harvest on some day `d₁ ≤ d₂`. -/
theorem harvestDay_mono_of_nonneg {D : ℕ} {gHat : Fin D → ℝ} (hg : ∀ k, 0 ≤ gHat k)
    {gReq : ℝ} {p₁ p₂ d₂ : Fin D} (hp : p₁ ≤ p₂)
    (h₂ : harvestDay gHat gReq p₂ = some d₂) :
    ∃ d₁, harvestDay gHat gReq p₁ = some d₁ ∧ d₁ ≤ d₂ := by
  obtain ⟨hp₂, hg₂, _⟩ := harvestDay_eq_some_iff.mp h₂
  have hd₂_mem : d₂ ∈ harvestCandidates gHat gReq p₁ :=
    mem_harvestCandidates_iff.mpr ⟨hp.trans hp₂, hg₂.trans_le (cumGDU_anti_left hg hp)⟩
  have hne : (harvestCandidates gHat gReq p₁).Nonempty := ⟨d₂, hd₂_mem⟩
  refine ⟨(harvestCandidates gHat gReq p₁).min' hne, ?_, Finset.min'_le _ d₂ hd₂_mem⟩
  simp only [harvestDay_def, hne, ↓reduceDIte]

/-- Horizon sufficiency from window upper bounds: under nonnegative daily GDUs (`∀ k, 0 ≤ gHat k`),
if every seed population `i` reaches harvest within the horizon when planted on its latest allowed
day `U i`, then every window-feasible schedule `p` (`IsPlantingFeasible L U p`) brings all seed
populations to harvest within the horizon. -/
theorem harvestDay_isSome_of_isPlantingFeasible {n D : ℕ} {gHat : Fin D → ℝ}
    (hg : ∀ k, 0 ≤ gHat k) {gReq : Fin n → ℝ} {L U p : Fin n → Fin D}
    (hp : IsPlantingFeasible L U p)
    (hU : ∀ i, (harvestDay gHat (gReq i) (U i)).isSome) (i : Fin n) :
    (harvestDay gHat (gReq i) (p i)).isSome := by
  obtain ⟨d₂, hd₂⟩ := Option.isSome_iff_exists.mp (hU i)
  obtain ⟨d₁, hd₁, _⟩ := harvestDay_mono_of_nonneg hg (hp i).2 hd₂
  exact Option.isSome_iff_exists.mpr ⟨d₁, hd₁⟩

end HarvestStoppingDay

/-! ### Weekly Harvest Sets and Seasonal Harvest Conservation -/

section WeeklyHarvest

/-- Standard 7-day calendar week index `⟨d.1 / 7, ...⟩ : Fin W` of horizon day `d : Fin D` when
`D ≤ 7 * W`. -/
def calendarWeek {D W : ℕ} (hDW : D ≤ 7 * W) (d : Fin D) : Fin W :=
  ⟨d.1 / 7, by omega⟩

/-- Definitional expansion of `calendarWeek`. -/
theorem calendarWeek_def {D W : ℕ} (hDW : D ≤ 7 * W) (d : Fin D) :
    calendarWeek hDW d = ⟨d.1 / 7, by omega⟩ :=
  rfl

@[simp, grind =]
theorem val_calendarWeek {D W : ℕ} (hDW : D ≤ 7 * W) (d : Fin D) :
    (calendarWeek hDW d).1 = d.1 / 7 :=
  rfl

/-- `calendarWeek hDW` is monotone from horizon days `Fin D` to calendar weeks `Fin W`. -/
theorem calendarWeek_mono {D W : ℕ} (hDW : D ≤ 7 * W) : Monotone (calendarWeek hDW) :=
  fun _ _ h ↦ Fin.le_iff_val_le_val.mpr (Nat.div_le_div_right h)

/-- Weekly harvest population index set `H_j`: the finite set of seed populations `i : Fin n`
whose harvest stopping day under planting schedule `p` exists and maps via `weekOfDay` to week `j`.
-/
noncomputable def harvestPopSet {n D W : ℕ} (gHat : Fin D → ℝ) (gReq : Fin n → ℝ)
    (weekOfDay : Fin D → Fin W) (p : Fin n → Fin D) (j : Fin W) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (harvestDay gHat (gReq i) (p i)).map weekOfDay = some j

/-- Definitional expansion of `harvestPopSet`. -/
theorem harvestPopSet_def {n D W : ℕ} (gHat : Fin D → ℝ) (gReq : Fin n → ℝ)
    (weekOfDay : Fin D → Fin W) (p : Fin n → Fin D) (j : Fin W) :
    harvestPopSet gHat gReq weekOfDay p j =
      Finset.univ.filter fun i ↦ (harvestDay gHat (gReq i) (p i)).map weekOfDay = some j :=
  rfl

@[simp, grind =]
theorem mem_harvestPopSet_iff {n D W : ℕ} {gHat : Fin D → ℝ} {gReq : Fin n → ℝ}
    {weekOfDay : Fin D → Fin W} {p : Fin n → Fin D} {j : Fin W} {i : Fin n} :
    i ∈ harvestPopSet gHat gReq weekOfDay p j ↔
      ∃ d, harvestDay gHat (gReq i) (p i) = some d ∧ weekOfDay d = j := by
  simp only [harvestPopSet_def, Finset.mem_filter, Finset.mem_univ, true_and,
    Option.map_eq_some_iff]

/-- Distinct weeks `j₁ ≠ j₂` have disjoint harvested population sets `H_{j₁}` and `H_{j₂}`, since
each seed population has at most one harvest stopping day. -/
theorem disjoint_harvestPopSet_of_ne {n D W : ℕ} (gHat : Fin D → ℝ) (gReq : Fin n → ℝ)
    (weekOfDay : Fin D → Fin W) (p : Fin n → Fin D) {j₁ j₂ : Fin W} (hne : j₁ ≠ j₂) :
    Disjoint (harvestPopSet gHat gReq weekOfDay p j₁)
      (harvestPopSet gHat gReq weekOfDay p j₂) := by
  rw [Finset.disjoint_left]
  intro i h₁ h₂
  obtain ⟨d₁, hd₁, hw₁⟩ := mem_harvestPopSet_iff.mp h₁
  obtain ⟨d₂, hd₂, hw₂⟩ := mem_harvestPopSet_iff.mp h₂
  have hdd : d₁ = d₂ := Option.some.inj (hd₁.symm.trans hd₂)
  exact hne (hw₁.symm.trans (hdd ▸ hw₂))

/-- When every seed population `i` reaches harvest within the `D`-day horizon under schedule `p`,
the union of weekly harvest sets `H_j` across all weeks `j : Fin W` covers `Finset.univ`. -/
theorem biUnion_harvestPopSet_eq_univ {n D W : ℕ} {gHat : Fin D → ℝ} {gReq : Fin n → ℝ}
    (weekOfDay : Fin D → Fin W) {p : Fin n → Fin D}
    (hHarv : ∀ i, (harvestDay gHat (gReq i) (p i)).isSome) :
    Finset.univ.biUnion (harvestPopSet gHat gReq weekOfDay p) = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, mem_harvestPopSet_iff]
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hHarv i)
  exact ⟨weekOfDay d, d, hd, rfl⟩

/-- Weekly harvest quantity `h_j(p) = ∑_{i ∈ H_j} h(s_i)` realized in week `j : Fin W` under
planting schedule `p`. -/
noncomputable def weeklyHarvest {n D W : ℕ} (h : Fin n → ℝ) (gHat : Fin D → ℝ)
    (gReq : Fin n → ℝ) (weekOfDay : Fin D → Fin W) (p : Fin n → Fin D) (j : Fin W) : ℝ :=
  ∑ i ∈ harvestPopSet gHat gReq weekOfDay p j, h i

/-- Definitional expansion of `weeklyHarvest` as the sum over `harvestPopSet`. -/
theorem weeklyHarvest_def {n D W : ℕ} (h : Fin n → ℝ) (gHat : Fin D → ℝ)
    (gReq : Fin n → ℝ) (weekOfDay : Fin D → Fin W) (p : Fin n → Fin D) (j : Fin W) :
    weeklyHarvest h gHat gReq weekOfDay p j =
      ∑ i ∈ harvestPopSet gHat gReq weekOfDay p j, h i :=
  rfl

/-- Nonnegativity of `weeklyHarvest` when all population harvest quantities `h i` are nonnegative.
-/
theorem weeklyHarvest_nonneg {n D W : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i)
    (gHat : Fin D → ℝ) (gReq : Fin n → ℝ) (weekOfDay : Fin D → Fin W)
    (p : Fin n → Fin D) (j : Fin W) :
    0 ≤ weeklyHarvest h gHat gReq weekOfDay p j :=
  Finset.sum_nonneg fun i _ ↦ hh i

/-- Under nonnegative population harvest quantities (`∀ i, 0 ≤ h i`), week `j` realizes a strictly
positive harvest (`0 < weeklyHarvest ... j`) if and only if `H_j` contains a population `i` with
`0 < h i`. -/
theorem weeklyHarvest_pos_iff {n D W : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i)
    {gHat : Fin D → ℝ} {gReq : Fin n → ℝ} {weekOfDay : Fin D → Fin W}
    {p : Fin n → Fin D} {j : Fin W} :
    0 < weeklyHarvest h gHat gReq weekOfDay p j ↔
      ∃ i ∈ harvestPopSet gHat gReq weekOfDay p j, 0 < h i := by
  rw [weeklyHarvest_def]
  exact Finset.sum_pos_iff_of_nonneg fun i _ ↦ hh i

/-- Seasonal harvest conservation: whenever every seed population reaches harvest within the
`D`-day horizon under schedule `p`, the sum of weekly harvests across all `W` weeks equals the
total seasonal harvest `∑ i, h i` independent of `p`. -/
theorem sum_weeklyHarvest_eq_sum {n D W : ℕ} (h : Fin n → ℝ) {gHat : Fin D → ℝ}
    {gReq : Fin n → ℝ} (weekOfDay : Fin D → Fin W) {p : Fin n → Fin D}
    (hHarv : ∀ i, (harvestDay gHat (gReq i) (p i)).isSome) :
    ∑ j : Fin W, weeklyHarvest h gHat gReq weekOfDay p j = ∑ i : Fin n, h i := by
  simp only [weeklyHarvest_def]
  have hdisj : ((Finset.univ : Finset (Fin W)) : Set (Fin W)).PairwiseDisjoint
      (harvestPopSet gHat gReq weekOfDay p) :=
    fun _ _ _ _ hne ↦ disjoint_harvestPopSet_of_ne gHat gReq weekOfDay p hne
  rw [← Finset.sum_biUnion hdisj, biUnion_harvestPopSet_eq_univ weekOfDay hHarv]

/-- Seasonal harvest conservation across all feasible schedules: under nonnegative daily GDUs
(`∀ k, 0 ≤ gHat k`), if every population reaches harvest when planted on its latest allowed day
`U i`, then every feasible schedule `p` (`IsPlantingFeasible L U p`) conserves total harvest
`∑ j, weeklyHarvest ... p j = ∑ i, h i`. -/
theorem sum_weeklyHarvest_eq_sum_of_feasible {n D W : ℕ} (h : Fin n → ℝ)
    {gHat : Fin D → ℝ} (hg : ∀ k, 0 ≤ gHat k) {gReq : Fin n → ℝ}
    (weekOfDay : Fin D → Fin W) {L U p : Fin n → Fin D}
    (hp : IsPlantingFeasible L U p)
    (hU : ∀ i, (harvestDay gHat (gReq i) (U i)).isSome) :
    ∑ j : Fin W, weeklyHarvest h gHat gReq weekOfDay p j = ∑ i : Fin n, h i :=
  sum_weeklyHarvest_eq_sum h weekOfDay (harvestDay_isSome_of_isPlantingFeasible hg hp hU)

/-- Nonemptiness of active harvest weeks: under nonnegative daily GDUs (`∀ k, 0 ≤ gHat k`), if
every population reaches harvest at its latest allowed planting day `U i` and total harvest
`∑ i, h i` is strictly positive, then every feasible schedule `p` realizes at least one week `j`
with `0 < weeklyHarvest h gHat gReq weekOfDay p j`. -/
theorem exists_weeklyHarvest_pos_of_feasible {n D W : ℕ} {h : Fin n → ℝ}
    {gHat : Fin D → ℝ} (hg : ∀ k, 0 ≤ gHat k) {gReq : Fin n → ℝ}
    (weekOfDay : Fin D → Fin W) {L U p : Fin n → Fin D}
    (hp : IsPlantingFeasible L U p)
    (hU : ∀ i, (harvestDay gHat (gReq i) (U i)).isSome)
    (hpos : 0 < ∑ i : Fin n, h i) :
    ∃ j : Fin W, 0 < weeklyHarvest h gHat gReq weekOfDay p j := by
  rw [← sum_weeklyHarvest_eq_sum_of_feasible h hg weekOfDay hp hU] at hpos
  by_contra! hle
  exact not_le_of_gt hpos (Finset.sum_nonpos fun j _ ↦ hle j)

end WeeklyHarvest

/-! ### Dataset Constants and Concrete Two-Week Schedule Benchmark (`n = 2, D = 14, W = 2`) -/

section DatasetAndBenchmark

/-- Number of seed populations `n₀ = 1,375` assigned to Site 0 in the 2021 Syngenta Crop
Challenge dataset. -/
def site0PopCount : ℕ := 1375

/-- Definitional value of `site0PopCount`. -/
theorem site0PopCount_def : site0PopCount = 1375 := rfl

/-- Number of seed populations `n₁ = 1,194` assigned to Site 1 in the 2021 Syngenta Crop
Challenge dataset. -/
def site1PopCount : ℕ := 1194

/-- Definitional value of `site1PopCount`. -/
theorem site1PopCount_def : site1PopCount = 1194 := rfl

/-- Total number of seed populations `2,569` across Sites 0 and 1. -/
def totalPopCount : ℕ := 2569

/-- Definitional value of `totalPopCount`. -/
theorem totalPopCount_def : totalPopCount = 2569 := rfl

/-- Weekly storage capacity `C₀ = 7,000` (in ears of corn) at Site 0 under Scenario 1. -/
def site0Scenario1Cap : ℝ := 7000

/-- Definitional value of `site0Scenario1Cap`. -/
theorem site0Scenario1Cap_def : site0Scenario1Cap = 7000 := rfl

/-- Weekly storage capacity `C₁ = 6,000` (in ears of corn) at Site 1 under Scenario 1. -/
def site1Scenario1Cap : ℝ := 6000

/-- Definitional value of `site1Scenario1Cap`. -/
theorem site1Scenario1Cap_def : site1Scenario1Cap = 6000 := rfl

/-- Minimum required Growing Degree Units (`649`) across all seed populations in the dataset. -/
def minReqGDU : ℝ := 649

/-- Definitional value of `minReqGDU`. -/
theorem minReqGDU_def : minReqGDU = 649 := rfl

/-- Maximum required Growing Degree Units (`1,414`) across all seed populations in the dataset. -/
def maxReqGDU : ℝ := 1414

/-- Definitional value of `maxReqGDU`. -/
theorem maxReqGDU_def : maxReqGDU = 1414 := rfl

/-- The Site 0 (`1,375`) and Site 1 (`1,194`) population counts sum to `totalPopCount` (`2,569`).
-/
theorem site0PopCount_add_site1PopCount : site0PopCount + site1PopCount = totalPopCount :=
  rfl

/-- Strict ordering `649 < 1,414` between minimum and maximum required GDUs. -/
theorem minReqGDU_lt_maxReqGDU : minReqGDU < maxReqGDU := by
  rw [minReqGDU_def, maxReqGDU_def]
  norm_num

/-- Site 1's Scenario 1 weekly storage capacity (`6,000`) is strictly smaller than Site 0's
(`7,000`). -/
theorem site1Scenario1Cap_lt_site0Scenario1Cap : site1Scenario1Cap < site0Scenario1Cap := by
  rw [site1Scenario1Cap_def, site0Scenario1Cap_def]
  norm_num

/-- Positivity of Site 0's Scenario 1 weekly capacity (`0 < 7,000`). -/
theorem site0Scenario1Cap_pos : 0 < site0Scenario1Cap := by
  rw [site0Scenario1Cap_def]
  norm_num

/-- Positivity of Site 1's Scenario 1 weekly capacity (`0 < 6,000`). -/
theorem site1Scenario1Cap_pos : 0 < site1Scenario1Cap := by
  rw [site1Scenario1Cap_def]
  norm_num

/-- Calendar-week assignment `d ↦ d / 7` for a two-week (`D = 14, W = 2`) benchmark horizon. -/
def benchmarkWeekOfDay : Fin 14 → Fin 2 :=
  calendarWeek (by decide : 14 ≤ 7 * 2)

/-- Definitional expansion of `benchmarkWeekOfDay`. -/
theorem benchmarkWeekOfDay_def : benchmarkWeekOfDay = calendarWeek (by decide : 14 ≤ 7 * 2) :=
  rfl

/-- Constant daily predicted GDU profile (`10` GDUs per day) over the 14-day benchmark horizon. -/
def benchmarkGHat : Fin 14 → ℝ := fun _ ↦ 10

/-- Definitional expansion of `benchmarkGHat`. -/
theorem benchmarkGHat_def : benchmarkGHat = fun _ ↦ 10 := rfl

@[simp, grind =]
theorem benchmarkGHat_apply (d : Fin 14) : benchmarkGHat d = 10 := rfl

/-- Nonnegativity of `benchmarkGHat`. -/
theorem benchmarkGHat_nonneg (d : Fin 14) : 0 ≤ benchmarkGHat d := by
  rw [benchmarkGHat_apply]
  norm_num

/-- Harvest quantities `![300, 250]` (ears) for the two seed populations in the two-week
benchmark. -/
def benchmarkHarvest : Fin 2 → ℝ := ![300, 250]

/-- Definitional expansion of `benchmarkHarvest`. -/
theorem benchmarkHarvest_def : benchmarkHarvest = ![300, 250] := rfl

@[simp, grind =]
theorem benchmarkHarvest_zero : benchmarkHarvest 0 = 300 := rfl

@[simp, grind =]
theorem benchmarkHarvest_one : benchmarkHarvest 1 = 250 := rfl

/-- Required GDU thresholds `![45, 55]` for the two seed populations in the two-week benchmark. -/
def benchmarkReqGDU : Fin 2 → ℝ := ![45, 55]

/-- Definitional expansion of `benchmarkReqGDU`. -/
theorem benchmarkReqGDU_def : benchmarkReqGDU = ![45, 55] := rfl

@[simp, grind =]
theorem benchmarkReqGDU_zero : benchmarkReqGDU 0 = 45 := rfl

@[simp, grind =]
theorem benchmarkReqGDU_one : benchmarkReqGDU 1 = 55 := rfl

/-- Earliest allowed planting days `![0, 4]` for the two-week benchmark. -/
def benchmarkLower : Fin 2 → Fin 14 := ![⟨0, by decide⟩, ⟨4, by decide⟩]

/-- Definitional expansion of `benchmarkLower`. -/
theorem benchmarkLower_def : benchmarkLower = ![⟨0, by decide⟩, ⟨4, by decide⟩] := rfl

@[simp, grind =]
theorem benchmarkLower_zero : benchmarkLower 0 = ⟨0, by decide⟩ := rfl

@[simp, grind =]
theorem benchmarkLower_one : benchmarkLower 1 = ⟨4, by decide⟩ := rfl

/-- Latest allowed planting days `![3, 6]` for the two-week benchmark. -/
def benchmarkUpper : Fin 2 → Fin 14 := ![⟨3, by decide⟩, ⟨6, by decide⟩]

/-- Definitional expansion of `benchmarkUpper`. -/
theorem benchmarkUpper_def : benchmarkUpper = ![⟨3, by decide⟩, ⟨6, by decide⟩] := rfl

@[simp, grind =]
theorem benchmarkUpper_zero : benchmarkUpper 0 = ⟨3, by decide⟩ := rfl

@[simp, grind =]
theorem benchmarkUpper_one : benchmarkUpper 1 = ⟨6, by decide⟩ := rfl

/-- Window ordering `benchmarkLower i ≤ benchmarkUpper i` for both populations `i : Fin 2`. -/
private lemma benchmarkLower_le_benchmarkUpper (i : Fin 2) :
    benchmarkLower i ≤ benchmarkUpper i := by
  fin_cases i <;> decide

/-- Feasibility of the earliest-planting schedule `benchmarkLower` (`![0, 4]`). -/
theorem isPlantingFeasible_benchmarkLower :
    IsPlantingFeasible benchmarkLower benchmarkUpper benchmarkLower :=
  isPlantingFeasible_left benchmarkLower_le_benchmarkUpper

/-- Feasibility of the latest-planting schedule `benchmarkUpper` (`![3, 6]`). -/
theorem isPlantingFeasible_benchmarkUpper :
    IsPlantingFeasible benchmarkLower benchmarkUpper benchmarkUpper :=
  isPlantingFeasible_right benchmarkLower_le_benchmarkUpper

/-- The two-week benchmark windows `[0, 3] × [4, 6]` admit `4 × 3 = 12` feasible schedules. -/
theorem card_feasibleSchedules_benchmark :
    (feasibleSchedules benchmarkLower benchmarkUpper).card = 12 := by
  rw [card_feasibleSchedules, Fin.prod_univ_two]
  simp

/-- Helper evaluating `harvestDay` on `benchmarkGHat` (`10` GDUs/day) whenever `(d - p) * 10 ≤ gReq`
and `gReq < (d + 1 - p) * 10`. -/
private lemma harvestDay_benchmarkGHat_eq_some {gReq : ℝ} {p d : Fin 14} (hpd : p ≤ d)
    (hlo : ((d.1 - p.1 : ℕ) : ℝ) * 10 ≤ gReq)
    (hhi : gReq < ((d.1 + 1 - p.1 : ℕ) : ℝ) * 10) :
    harvestDay benchmarkGHat gReq p = some d := by
  rw [harvestDay_eq_some_iff, benchmarkGHat_def]
  refine ⟨hpd, by rwa [cumGDU_const], fun d' hp' hg' ↦ ?_⟩
  rw [cumGDU_const] at hg'
  by_contra! hlt
  have hnat : d'.1 + 1 - p.1 ≤ d.1 - p.1 := by
    have : d'.1 < d.1 := hlt
    have : p.1 ≤ d'.1 := hp'
    omega
  have hcast : ((d'.1 + 1 - p.1 : ℕ) : ℝ) ≤ ((d.1 - p.1 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  linarith

/-- Under `benchmarkLower`, Population `0` (planted on day `0`, threshold `45`) reaches harvest on
day `4` (Week `0`). -/
theorem harvestDay_benchmarkLower_zero :
    harvestDay benchmarkGHat (benchmarkReqGDU 0) (benchmarkLower 0) = some ⟨4, by decide⟩ := by
  rw [benchmarkReqGDU_zero, benchmarkLower_zero]
  exact harvestDay_benchmarkGHat_eq_some (by decide) (by norm_num) (by norm_num)

/-- Under `benchmarkLower`, Population `1` (planted on day `4`, threshold `55`) reaches harvest on
day `9` (Week `1`). -/
theorem harvestDay_benchmarkLower_one :
    harvestDay benchmarkGHat (benchmarkReqGDU 1) (benchmarkLower 1) = some ⟨9, by decide⟩ := by
  rw [benchmarkReqGDU_one, benchmarkLower_one]
  exact harvestDay_benchmarkGHat_eq_some (by decide) (by norm_num) (by norm_num)

/-- Under `benchmarkUpper`, Population `0` (planted on day `3`, threshold `45`) reaches harvest on
day `7` (Week `1`), crossing the week boundary relative to `benchmarkLower`. -/
theorem harvestDay_benchmarkUpper_zero :
    harvestDay benchmarkGHat (benchmarkReqGDU 0) (benchmarkUpper 0) = some ⟨7, by decide⟩ := by
  rw [benchmarkReqGDU_zero, benchmarkUpper_zero]
  exact harvestDay_benchmarkGHat_eq_some (by decide) (by norm_num) (by norm_num)

/-- Under `benchmarkUpper`, Population `1` (planted on day `6`, threshold `55`) reaches harvest on
day `11` (Week `1`). -/
theorem harvestDay_benchmarkUpper_one :
    harvestDay benchmarkGHat (benchmarkReqGDU 1) (benchmarkUpper 1) = some ⟨11, by decide⟩ := by
  rw [benchmarkReqGDU_one, benchmarkUpper_one]
  exact harvestDay_benchmarkGHat_eq_some (by decide) (by norm_num) (by norm_num)

/-- Strict-inequality boundary witness: when planted on day `0` with threshold `40`, cumulative
GDUs on day `3` equal `40` exactly, so harvest triggers strictly on day `4` rather than day `3`. -/
theorem harvestDay_benchmark_strict_threshold :
    cumGDU benchmarkGHat ⟨0, by decide⟩ ⟨3, by decide⟩ = 40 ∧
      harvestDay benchmarkGHat 40 ⟨0, by decide⟩ = some ⟨4, by decide⟩ := by
  refine ⟨?_, harvestDay_benchmarkGHat_eq_some (by decide) (by norm_num) (by norm_num)⟩
  rw [benchmarkGHat_def, cumGDU_const]
  norm_num

/-- Horizon-overflow boundary witness: a threshold `gReq = 140` matched (not strictly exceeded) on
the final day `13` yields `harvestDay = none`. -/
theorem harvestDay_benchmark_unreached_eq_none :
    harvestDay benchmarkGHat 140 ⟨0, by decide⟩ = none := by
  rw [harvestDay_eq_none_iff]
  intro d _
  have hle : cumGDU benchmarkGHat ⟨0, by decide⟩ d ≤ cumGDU benchmarkGHat ⟨0, by decide⟩ ⊤ :=
    cumGDU_mono_right benchmarkGHat_nonneg le_top
  refine hle.trans ?_
  rw [benchmarkGHat_def, cumGDU_const]
  simp only [Fin.val_top]
  norm_num

/-- Under `benchmarkLower`, Week `0` harvests `{0}`. -/
theorem harvestPopSet_benchmarkLower_zero :
    harvestPopSet benchmarkGHat benchmarkReqGDU benchmarkWeekOfDay benchmarkLower 0 = {0} := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, mem_harvestPopSet_iff, harvestDay_benchmarkLower_zero,
      Option.some.injEq, benchmarkWeekOfDay_def, calendarWeek_def, Finset.mem_singleton]
    decide
  · simp only [Fin.mk_one, mem_harvestPopSet_iff, harvestDay_benchmarkLower_one,
      Option.some.injEq, benchmarkWeekOfDay_def, calendarWeek_def, Finset.mem_singleton]
    decide

/-- Under `benchmarkLower`, Week `1` harvests `{1}`. -/
theorem harvestPopSet_benchmarkLower_one :
    harvestPopSet benchmarkGHat benchmarkReqGDU benchmarkWeekOfDay benchmarkLower 1 = {1} := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, mem_harvestPopSet_iff, harvestDay_benchmarkLower_zero,
      Option.some.injEq, benchmarkWeekOfDay_def, calendarWeek_def, Finset.mem_singleton]
    decide
  · simp only [Fin.mk_one, mem_harvestPopSet_iff, harvestDay_benchmarkLower_one,
      Option.some.injEq, benchmarkWeekOfDay_def, calendarWeek_def, Finset.mem_singleton]
    decide

/-- Under `benchmarkUpper`, Week `0` harvests `∅`. -/
theorem harvestPopSet_benchmarkUpper_zero :
    harvestPopSet benchmarkGHat benchmarkReqGDU benchmarkWeekOfDay benchmarkUpper 0 = ∅ := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, mem_harvestPopSet_iff, harvestDay_benchmarkUpper_zero,
      Option.some.injEq, benchmarkWeekOfDay_def, calendarWeek_def, Finset.notMem_empty]
    decide
  · simp only [Fin.mk_one, mem_harvestPopSet_iff, harvestDay_benchmarkUpper_one,
      Option.some.injEq, benchmarkWeekOfDay_def, calendarWeek_def, Finset.notMem_empty]
    decide

/-- Under `benchmarkUpper`, Week `1` harvests `{0, 1}`. -/
theorem harvestPopSet_benchmarkUpper_one :
    harvestPopSet benchmarkGHat benchmarkReqGDU benchmarkWeekOfDay benchmarkUpper 1 = {0, 1} := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, mem_harvestPopSet_iff, harvestDay_benchmarkUpper_zero,
      Option.some.injEq, benchmarkWeekOfDay_def, calendarWeek_def, Finset.mem_insert,
      Finset.mem_singleton]
    decide
  · simp only [Fin.mk_one, mem_harvestPopSet_iff, harvestDay_benchmarkUpper_one,
      Option.some.injEq, benchmarkWeekOfDay_def, calendarWeek_def, Finset.mem_insert,
      Finset.mem_singleton]
    decide

/-- Under `benchmarkLower`, weekly harvests are `300` in Week `0` and `250` in Week `1`. -/
theorem weeklyHarvest_benchmarkLower :
    weeklyHarvest benchmarkHarvest benchmarkGHat benchmarkReqGDU benchmarkWeekOfDay
        benchmarkLower 0 = 300 ∧
      weeklyHarvest benchmarkHarvest benchmarkGHat benchmarkReqGDU benchmarkWeekOfDay
        benchmarkLower 1 = 250 := by
  refine ⟨?_, ?_⟩
  · rw [weeklyHarvest_def, harvestPopSet_benchmarkLower_zero, Finset.sum_singleton,
      benchmarkHarvest_zero]
  · rw [weeklyHarvest_def, harvestPopSet_benchmarkLower_one, Finset.sum_singleton,
      benchmarkHarvest_one]

/-- Under `benchmarkUpper`, weekly harvests shift to `0` in Week `0` and `550` in Week `1`. -/
theorem weeklyHarvest_benchmarkUpper :
    weeklyHarvest benchmarkHarvest benchmarkGHat benchmarkReqGDU benchmarkWeekOfDay
        benchmarkUpper 0 = 0 ∧
      weeklyHarvest benchmarkHarvest benchmarkGHat benchmarkReqGDU benchmarkWeekOfDay
        benchmarkUpper 1 = 550 := by
  refine ⟨?_, ?_⟩
  · rw [weeklyHarvest_def, harvestPopSet_benchmarkUpper_zero, Finset.sum_empty]
  · rw [weeklyHarvest_def, harvestPopSet_benchmarkUpper_one,
      Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), benchmarkHarvest_zero, benchmarkHarvest_one]
    norm_num

/-- Two-week concrete benchmark (`n = 2, D = 14, W = 2`): `benchmarkLower` and `benchmarkUpper`
both belong to `feasibleSchedules benchmarkLower benchmarkUpper`, shifting from `benchmarkLower`
to `benchmarkUpper` moves Population `0`'s harvest from Week `0` to Week `1` (changing the weekly
harvest profile from `(300, 250)` to `(0, 550)`), while strictly conserving the total seasonal
harvest `550`. -/
theorem benchmark_harvest_shift_and_conservation :
    benchmarkLower ∈ feasibleSchedules benchmarkLower benchmarkUpper ∧
      benchmarkUpper ∈ feasibleSchedules benchmarkLower benchmarkUpper ∧
      weeklyHarvest benchmarkHarvest benchmarkGHat benchmarkReqGDU benchmarkWeekOfDay
        benchmarkLower 0 = 300 ∧
      weeklyHarvest benchmarkHarvest benchmarkGHat benchmarkReqGDU benchmarkWeekOfDay
        benchmarkLower 1 = 250 ∧
      weeklyHarvest benchmarkHarvest benchmarkGHat benchmarkReqGDU benchmarkWeekOfDay
        benchmarkUpper 0 = 0 ∧
      weeklyHarvest benchmarkHarvest benchmarkGHat benchmarkReqGDU benchmarkWeekOfDay
        benchmarkUpper 1 = 550 ∧
      (∑ j : Fin 2, weeklyHarvest benchmarkHarvest benchmarkGHat benchmarkReqGDU
          benchmarkWeekOfDay benchmarkLower j) = 550 ∧
      (∑ j : Fin 2, weeklyHarvest benchmarkHarvest benchmarkGHat benchmarkReqGDU
          benchmarkWeekOfDay benchmarkUpper j) = 550 := by
  have hU : ∀ i : Fin 2,
      (harvestDay benchmarkGHat (benchmarkReqGDU i) (benchmarkUpper i)).isSome := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, harvestDay_benchmarkUpper_zero, Option.isSome_some]
    · simp only [Fin.mk_one, harvestDay_benchmarkUpper_one, Option.isSome_some]
  have htot : (∑ i : Fin 2, benchmarkHarvest i) = 550 := by
    rw [Fin.sum_univ_two, benchmarkHarvest_zero, benchmarkHarvest_one]
    norm_num
  exact ⟨mem_feasibleSchedules_iff.mpr isPlantingFeasible_benchmarkLower,
    mem_feasibleSchedules_iff.mpr isPlantingFeasible_benchmarkUpper,
    weeklyHarvest_benchmarkLower.1,
    weeklyHarvest_benchmarkLower.2,
    weeklyHarvest_benchmarkUpper.1,
    weeklyHarvest_benchmarkUpper.2,
    (sum_weeklyHarvest_eq_sum_of_feasible benchmarkHarvest benchmarkGHat_nonneg
      benchmarkWeekOfDay isPlantingFeasible_benchmarkLower hU).trans htot,
    (sum_weeklyHarvest_eq_sum_of_feasible benchmarkHarvest benchmarkGHat_nonneg
      benchmarkWeekOfDay isPlantingFeasible_benchmarkUpper hU).trans htot⟩

end DatasetAndBenchmark

end Papers.arxiv_2503_20517
