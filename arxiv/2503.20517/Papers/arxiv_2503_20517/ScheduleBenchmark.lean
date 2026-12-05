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

public import PaperLib.Optimization.Multiobjective.Hypervolume
public import PaperLib.Optimization.Multiobjective.Topsis
public import Papers.arxiv_2503_20517.Formulation
public import Papers.arxiv_2503_20517.Models

/-!
# End-to-End Multi-Population Corn Planting Schedule Benchmark

This module constructs a non-degenerate four-population, three-week (`n = 4, D = 21, W = 3`) corn
planting scheduling instance connecting planting-window feasibility, cumulative Growing Degree Unit
(GDU) harvest stopping days, seasonal harvest conservation, Base Model 1 and Penalty Models 2 and 3,
cross-model Pareto dominance separation, min–max criterion scaling, four-dimensional Zitzler–Thiele
Lebesgue hypervolume model selection, and Hwang–Yoon TOPSIS final schedule selection
(`arXiv:2503.20517v1`, Sections 2.2 and 3.2):

- **Non-degenerate four-population, three-week instance**: `cornBenchLower` and `cornBenchUpper`
  define strictly non-degenerate windows `L i < U i` over `Fin 21` mapped via `calendarWeek` to
  `Fin 3`, with positive daily GDUs `cornBenchGHat = 10`, thresholds `![45, 55, 65, 35]`, yields
  `![20, 30, 80, 110]`, and capacity `cornBenchCap = 100`. All `4,620` schedules in
  `feasibleSchedules` harvest every population within the horizon and conserve total harvest `240`.
- **Bidirectional cross-model Pareto dominance separation (`r = 2`)**: on window-feasible schedules,
  `cornBenchSchedMed` strictly dominates `cornBenchSchedDom` under Base Model 1 while neither
  dominates the other under Penalty Model 2 (with both `overCapWeeks` and `underCapWeeks` nonempty);
  conversely, `cornBenchSchedTwoWk` strongly dominates `cornBenchSchedDom` under both Penalty
  Models 2 and 3 while failing to dominate it under Base Model 1, and exhibits strict even-sample
  median power separation `(f₁₁)² = 400 < 500 = f₃₁`.
- **End-to-end six-step strategy**: feasible populations `cornBenchPop1`, `cornBenchPop2`, and
  `cornBenchPop3` filter under `Multiobjective.paretoFinset` to `cornBenchPF1`, `cornBenchPF2`, and
  `cornBenchPF3`; `Multiobjective.minMaxScale` over `cornBenchMetaObj` yields four-dimensional
  scaled Lebesgue hypervolumes `cornBenchHV3 = 11 / 2 < cornBenchHV1 = 7 < cornBenchHV2 = 15 / 2`
  at `[2, 2, 2, 2]`, and uniform-weight `Multiobjective.finsetTopsisScore` on `cornBenchPF2`
  uniquely selects `cornBenchSchedStar`.

## Main declarations

- `Papers.arxiv_2503_20517.cornBenchCap`, `Papers.arxiv_2503_20517.cornBenchWeekOfDay`,
  `Papers.arxiv_2503_20517.cornBenchGHat`, `Papers.arxiv_2503_20517.cornBenchHarvest`,
  `Papers.arxiv_2503_20517.cornBenchReqGDU`, `Papers.arxiv_2503_20517.cornBenchLower`,
  `Papers.arxiv_2503_20517.cornBenchUpper`,
  `Papers.arxiv_2503_20517.card_feasibleSchedules_cornBench`,
  `Papers.arxiv_2503_20517.harvestDay_isSome_cornBench_of_mem`,
  `Papers.arxiv_2503_20517.sum_cornBenchWeeklyHarvest_of_mem`.
- `Papers.arxiv_2503_20517.cornBenchWeeklyHarvest`, `Papers.arxiv_2503_20517.cornBenchObj1`,
  `Papers.arxiv_2503_20517.cornBenchObj2`, `Papers.arxiv_2503_20517.cornBenchObj3`,
  `Papers.arxiv_2503_20517.cornBenchSchedStar`, `Papers.arxiv_2503_20517.cornBenchSchedMed`,
  `Papers.arxiv_2503_20517.cornBenchSchedTwoWk`, `Papers.arxiv_2503_20517.cornBenchSchedDom`,
  `Papers.arxiv_2503_20517.cornBench_model1_lt_not_model2_le`,
  `Papers.arxiv_2503_20517.cornBench_model2_and_model3_stronglyDominates_not_model1_le`,
  `Papers.arxiv_2503_20517.cornBench_even_rpow_lt_model3_schedTwoWk`.
- `Papers.arxiv_2503_20517.cornBenchPop1`, `Papers.arxiv_2503_20517.cornBenchPop2`,
  `Papers.arxiv_2503_20517.cornBenchPop3`, `Papers.arxiv_2503_20517.cornBenchPF1`,
  `Papers.arxiv_2503_20517.cornBenchPF2`, `Papers.arxiv_2503_20517.cornBenchPF3`,
  `Papers.arxiv_2503_20517.cornBenchMetaPF`, `Papers.arxiv_2503_20517.cornBenchMetaObj`,
  `Papers.arxiv_2503_20517.cornBenchScaledObj`, `Papers.arxiv_2503_20517.cornBenchRef`,
  `Papers.arxiv_2503_20517.cornBenchHV1`, `Papers.arxiv_2503_20517.cornBenchHV2`,
  `Papers.arxiv_2503_20517.cornBenchHV3`, `Papers.arxiv_2503_20517.cornBenchHV1_eq`,
  `Papers.arxiv_2503_20517.cornBenchHV2_eq`, `Papers.arxiv_2503_20517.cornBenchHV3_eq`,
  `Papers.arxiv_2503_20517.cornBenchHV1_lt_cornBenchHV2`,
  `Papers.arxiv_2503_20517.cornBenchHV3_lt_cornBenchHV2`.
- `Papers.arxiv_2503_20517.finsetTopsisScore_cornBenchPF2_schedStar`,
  `Papers.arxiv_2503_20517.finsetTopsisScore_cornBenchPF2_schedMed`,
  `Papers.arxiv_2503_20517.finsetTopsisScore_cornBenchPF2_schedTwoWk`,
  `Papers.arxiv_2503_20517.finsetTopsisScore_cornBenchPF2_lt_schedStar`,
  `Papers.arxiv_2503_20517.isMaxOn_finsetTopsisScore_cornBenchPF2_schedStar`,
  `Papers.arxiv_2503_20517.cornBench_endToEnd_strategy`.

## Source correspondence

Anchored to `article.tex` (`arXiv:2503.20517v1`):

- Section 2.2 (`\label{sec:problem}`, lines 200–203): `cornBenchCap`, `cornBenchWeekOfDay`,
  `cornBenchGHat`, `cornBenchHarvest`, `cornBenchReqGDU`, `cornBenchLower`, `cornBenchUpper`,
  `cornBenchWeeklyHarvest`, `cornBenchLower_lt_cornBenchUpper`,
  `card_feasibleSchedules_cornBench`, `one_lt_card_feasibleSchedules_cornBench`,
  `harvestDay_isSome_cornBench_of_mem`, `sum_cornBenchWeeklyHarvest_of_mem`.
- Sections 2.2.1–2.2.3 (`\label{sec:model1}`, `\label{sec:model2}`, `\label{sec:model3}`,
  lines 204–239) and Section 3.2.1 Remark 1 (line 343): `cornBenchObj1`, `cornBenchObj2`,
  `cornBenchObj3`, `cornBenchSchedStar`, `cornBenchSchedMed`, `cornBenchSchedTwoWk`,
  `cornBenchSchedDom`, `cornBenchObj1_schedStar`, `cornBenchObj1_schedMed`,
  `cornBenchObj1_schedTwoWk`, `cornBenchObj1_schedDom`, `cornBenchObj2_schedStar`,
  `cornBenchObj2_schedMed`, `cornBenchObj2_schedTwoWk`, `cornBenchObj2_schedDom`,
  `cornBenchObj3_schedStar`, `cornBenchObj3_schedTwoWk`, `cornBenchObj3_schedDom`,
  `cornBench_model1_lt_not_model2_le`,
  `cornBench_model2_and_model3_stronglyDominates_not_model1_le`,
  `cornBench_even_rpow_lt_model3_schedTwoWk`.
- Section 3.2.1 (`\label{sec:strategy}`, Steps 1–6 and Remarks 1–2, lines 314–346) and
  Section 3.2.3 (`\label{sec:TOPSIS}`, lines 386–414): `cornBenchPop1`, `cornBenchPop2`,
  `cornBenchPop3`, `cornBenchPF1`, `cornBenchPF2`, `cornBenchPF3`, `cornBenchPF1_eq`,
  `cornBenchPF2_eq`, `cornBenchPF3_eq`, `cornBenchMetaPF`, `cornBenchMetaPF_eq`,
  `cornBenchMetaObj`, `minMaxMin_cornBenchMetaObj`, `minMaxMax_cornBenchMetaObj`,
  `minMaxMin_lt_minMaxMax_cornBenchMetaObj`, `cornBenchScaledObj`, `cornBenchRef`,
  `cornBenchHV1`, `cornBenchHV2`, `cornBenchHV3`, `cornBenchHV1_eq`, `cornBenchHV2_eq`,
  `cornBenchHV3_eq`, `cornBenchHV1_lt_cornBenchHV2`, `cornBenchHV3_lt_cornBenchHV2`,
  `finsetTopsisScore_cornBenchPF2_schedStar`, `finsetTopsisScore_cornBenchPF2_schedMed`,
  `finsetTopsisScore_cornBenchPF2_schedTwoWk`, `finsetTopsisScore_cornBenchPF2_lt_schedStar`,
  `isMaxOn_finsetTopsisScore_cornBenchPF2_schedStar`, `cornBench_endToEnd_strategy`.
-/

@[expose] public section

namespace Papers.arxiv_2503_20517

/-! ### Four-Population, Three-Week Corn Planting Instance (`n = 4, D = 21, W = 3`) -/

section InstanceParameters

/-- Weekly storage capacity `C₀ = 100` (ears) for the four-population benchmark. -/
def cornBenchCap : ℝ := 100
theorem cornBenchCap_def : cornBenchCap = 100 := rfl

/-- Strict positivity of `cornBenchCap` (`0 < 100`). -/
theorem cornBenchCap_pos : 0 < cornBenchCap := by rw [cornBenchCap_def]; norm_num

/-- Calendar-week assignment `d ↦ d / 7` mapping `Fin 21` onto `Fin 3`. -/
def cornBenchWeekOfDay : Fin 21 → Fin 3 := calendarWeek (by decide : 21 ≤ 7 * 3)
theorem cornBenchWeekOfDay_def : cornBenchWeekOfDay = calendarWeek (by decide : 21 ≤ 7 * 3) := rfl

/-- Constant daily predicted GDU profile (`10` GDUs per day) over `Fin 21`. -/
def cornBenchGHat : Fin 21 → ℝ := fun _ ↦ 10
theorem cornBenchGHat_def : cornBenchGHat = fun _ ↦ 10 := rfl
@[simp, grind =] theorem cornBenchGHat_apply (d : Fin 21) : cornBenchGHat d = 10 := rfl

/-- Strict positivity of daily predicted GDUs across the 21-day horizon. -/
theorem cornBenchGHat_pos (d : Fin 21) : 0 < cornBenchGHat d := by
  rw [cornBenchGHat_apply]; norm_num

/-- Nonnegativity of daily predicted GDUs across the 21-day horizon. -/
theorem cornBenchGHat_nonneg (d : Fin 21) : 0 ≤ cornBenchGHat d := (cornBenchGHat_pos d).le

/-- Expected ear harvest quantities `![20, 30, 80, 110]` for the four seed populations. -/
def cornBenchHarvest : Fin 4 → ℝ := ![20, 30, 80, 110]
theorem cornBenchHarvest_def : cornBenchHarvest = ![20, 30, 80, 110] := rfl

/-- Strict positivity of expected ear harvests for all four seed populations. -/
theorem cornBenchHarvest_pos (i : Fin 4) : 0 < cornBenchHarvest i := by
  rw [cornBenchHarvest_def]; fin_cases i <;> norm_num

/-- Total seasonal ear harvest across all four seed populations equals `240`. -/
theorem sum_cornBenchHarvest : ∑ i : Fin 4, cornBenchHarvest i = 240 := by
  rw [cornBenchHarvest_def, Fin.sum_univ_four]; norm_num

/-- Required GDU thresholds `![45, 55, 65, 35]` for the four seed populations. -/
def cornBenchReqGDU : Fin 4 → ℝ := ![45, 55, 65, 35]
theorem cornBenchReqGDU_def : cornBenchReqGDU = ![45, 55, 65, 35] := rfl

/-- Strict positivity of required GDU thresholds for all four seed populations. -/
theorem cornBenchReqGDU_pos (i : Fin 4) : 0 < cornBenchReqGDU i := by
  rw [cornBenchReqGDU_def]; fin_cases i <;> norm_num

/-- Earliest allowed planting days `![1, 4, 0, 1]` in `Fin 21`. -/
def cornBenchLower : Fin 4 → Fin 21 :=
  ![⟨1, by decide⟩, ⟨4, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]
theorem cornBenchLower_def :
    cornBenchLower = ![⟨1, by decide⟩, ⟨4, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩] := rfl

/-- Latest allowed planting days `![11, 10, 9, 6]` in `Fin 21`. -/
def cornBenchUpper : Fin 4 → Fin 21 :=
  ![⟨11, by decide⟩, ⟨10, by decide⟩, ⟨9, by decide⟩, ⟨6, by decide⟩]
theorem cornBenchUpper_def :
    cornBenchUpper = ![⟨11, by decide⟩, ⟨10, by decide⟩, ⟨9, by decide⟩, ⟨6, by decide⟩] := rfl

/-- Strict planting-window non-degeneracy `cornBenchLower i < cornBenchUpper i` for every `i`. -/
theorem cornBenchLower_lt_cornBenchUpper (i : Fin 4) : cornBenchLower i < cornBenchUpper i := by
  fin_cases i <;> decide

/-- Exact cardinality `11 × 7 × 10 × 6 = 4,620` of the window-feasible schedule set. -/
theorem card_feasibleSchedules_cornBench :
    (feasibleSchedules cornBenchLower cornBenchUpper).card = 4620 := by
  rw [card_feasibleSchedules, Fin.prod_univ_four, cornBenchLower_def, cornBenchUpper_def]; simp

/-- Non-degeneracy `1 < (feasibleSchedules cornBenchLower cornBenchUpper).card`. -/
theorem one_lt_card_feasibleSchedules_cornBench :
    1 < (feasibleSchedules cornBenchLower cornBenchUpper).card := by
  rw [card_feasibleSchedules_cornBench]; decide

/-- Weekly harvest profile `Fin 3 → ℝ` induced by planting schedule `p : Fin 4 → Fin 21`. -/
noncomputable def cornBenchWeeklyHarvest (p : Fin 4 → Fin 21) : Fin 3 → ℝ :=
  weeklyHarvest cornBenchHarvest cornBenchGHat cornBenchReqGDU cornBenchWeekOfDay p
theorem cornBenchWeeklyHarvest_def (p : Fin 4 → Fin 21) :
    cornBenchWeeklyHarvest p =
      weeklyHarvest cornBenchHarvest cornBenchGHat cornBenchReqGDU cornBenchWeekOfDay p := rfl
theorem cornBenchWeeklyHarvest_apply (p : Fin 4 → Fin 21) (j : Fin 3) :
    cornBenchWeeklyHarvest p j =
      weeklyHarvest cornBenchHarvest cornBenchGHat cornBenchReqGDU cornBenchWeekOfDay p j := rfl

/-- Base Model 1 four-criterion objective map `f₁(p) : Fin 4 → ℝ` on planting schedules `p`. -/
noncomputable def cornBenchObj1 (p : Fin 4 → Fin 21) : Fin 4 → ℝ :=
  model1Profile cornBenchCap (cornBenchWeeklyHarvest p)
theorem cornBenchObj1_def (p : Fin 4 → Fin 21) :
    cornBenchObj1 p = model1Profile cornBenchCap (cornBenchWeeklyHarvest p) := rfl
theorem cornBenchObj1_apply (p : Fin 4 → Fin 21) (i : Fin 4) :
    cornBenchObj1 p i = model1Profile cornBenchCap (cornBenchWeeklyHarvest p) i := rfl

/-- Penalty Model 2 four-criterion objective map `f₂(p) : Fin 4 → ℝ` with exponent `r`. -/
noncomputable def cornBenchObj2 (r : ℝ) (p : Fin 4 → Fin 21) : Fin 4 → ℝ :=
  model2Profile cornBenchCap r (cornBenchWeeklyHarvest p)
theorem cornBenchObj2_def (r : ℝ) (p : Fin 4 → Fin 21) :
    cornBenchObj2 r p = model2Profile cornBenchCap r (cornBenchWeeklyHarvest p) := rfl
theorem cornBenchObj2_apply (r : ℝ) (p : Fin 4 → Fin 21) (i : Fin 4) :
    cornBenchObj2 r p i = model2Profile cornBenchCap r (cornBenchWeeklyHarvest p) i := rfl

/-- Penalty Model 3 four-criterion objective map `f₃(p) : Fin 4 → ℝ` with exponent `r`. -/
noncomputable def cornBenchObj3 (r : ℝ) (p : Fin 4 → Fin 21) : Fin 4 → ℝ :=
  model3Profile cornBenchCap r (cornBenchWeeklyHarvest p)
theorem cornBenchObj3_def (r : ℝ) (p : Fin 4 → Fin 21) :
    cornBenchObj3 r p = model3Profile cornBenchCap r (cornBenchWeeklyHarvest p) := rfl
theorem cornBenchObj3_apply (r : ℝ) (p : Fin 4 → Fin 21) (i : Fin 4) :
    cornBenchObj3 r p i = model3Profile cornBenchCap r (cornBenchWeeklyHarvest p) i := rfl

private lemma harvestDay_cornBenchGHat_eq_some {gReq : ℝ} {p d : Fin 21} (hpd : p ≤ d)
    (hlo : ((d.1 - p.1 : ℕ) : ℝ) * 10 ≤ gReq)
    (hhi : gReq < ((d.1 + 1 - p.1 : ℕ) : ℝ) * 10) :
    harvestDay cornBenchGHat gReq p = some d := by
  rw [harvestDay_eq_some_iff, cornBenchGHat_def]
  refine ⟨hpd, by rwa [cumGDU_const], fun d' hp' hg' ↦ ?_⟩
  rw [cumGDU_const] at hg'
  by_contra! hlt
  have hnat : d'.1 + 1 - p.1 ≤ d.1 - p.1 := by
    have : d'.1 < d.1 := hlt; have : p.1 ≤ d'.1 := hp'; omega
  linarith [show ((d'.1 + 1 - p.1 : ℕ) : ℝ) ≤ ((d.1 - p.1 : ℕ) : ℝ) from Nat.cast_le.mpr hnat]

private lemma harvestDay_cornBenchUpper_isSome (i : Fin 4) :
    (harvestDay cornBenchGHat (cornBenchReqGDU i) (cornBenchUpper i)).isSome := by
  have hd : ∀ k : Fin 4, harvestDay cornBenchGHat (cornBenchReqGDU k) (cornBenchUpper k) =
      some (![⟨15, by decide⟩, ⟨15, by decide⟩, ⟨15, by decide⟩, ⟨9, by decide⟩] k) := fun k ↦ by
    fin_cases k <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cornBenchReqGDU_def,
        cornBenchUpper_def, Matrix.cons_val]
       exact harvestDay_cornBenchGHat_eq_some (by decide) (by norm_num) (by norm_num))
  rw [hd i]; rfl

/-- Every feasible schedule `p ∈ feasibleSchedules cornBenchLower cornBenchUpper` harvests all four
seed populations within the 21-day horizon. -/
theorem harvestDay_isSome_cornBench_of_mem {p : Fin 4 → Fin 21}
    (hp : p ∈ feasibleSchedules cornBenchLower cornBenchUpper) (i : Fin 4) :
    (harvestDay cornBenchGHat (cornBenchReqGDU i) (p i)).isSome :=
  harvestDay_isSome_of_isPlantingFeasible cornBenchGHat_nonneg (mem_feasibleSchedules_iff.mp hp)
    harvestDay_cornBenchUpper_isSome i

/-- Every feasible planting schedule conserves total seasonal harvest `∑ i, cornBenchHarvest i`. -/
theorem sum_cornBenchWeeklyHarvest_of_mem {p : Fin 4 → Fin 21}
    (hp : p ∈ feasibleSchedules cornBenchLower cornBenchUpper) :
    ∑ j : Fin 3, cornBenchWeeklyHarvest p j = ∑ i : Fin 4, cornBenchHarvest i :=
  sum_weeklyHarvest_eq_sum_of_feasible cornBenchHarvest cornBenchGHat_nonneg cornBenchWeekOfDay
    (mem_feasibleSchedules_iff.mp hp) harvestDay_cornBenchUpper_isSome

/-- Every feasible planting schedule sums to `240` ears across the three calendar weeks. -/
theorem sum_cornBenchWeeklyHarvest_eq_240_of_mem {p : Fin 4 → Fin 21}
    (hp : p ∈ feasibleSchedules cornBenchLower cornBenchUpper) :
    ∑ j : Fin 3, cornBenchWeeklyHarvest p j = 240 :=
  (sum_cornBenchWeeklyHarvest_of_mem hp).trans sum_cornBenchHarvest

end InstanceParameters

/-! ### Feasible Schedule Profiles and Bidirectional Cross-Model Dominance Separation -/

section CrossModelSeparation

/-- Balanced feasible schedule `![11, 10, 2, 1]` realizing weekly harvests `![110, 80, 50]`. -/
def cornBenchSchedStar : Fin 4 → Fin 21 :=
  ![⟨11, by decide⟩, ⟨10, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩]
theorem cornBenchSchedStar_def :
    cornBenchSchedStar = ![⟨11, by decide⟩, ⟨10, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩] := rfl

/-- Median-focused feasible schedule `![5, 10, 2, 1]` realizing weekly harvests `![110, 100, 30]`.
-/
def cornBenchSchedMed : Fin 4 → Fin 21 :=
  ![⟨5, by decide⟩, ⟨10, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩]
theorem cornBenchSchedMed_def :
    cornBenchSchedMed = ![⟨5, by decide⟩, ⟨10, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩] := rfl

/-- Two-active-week feasible schedule `![5, 4, 2, 1]` realizing weekly harvests `![110, 130, 0]`. -/
def cornBenchSchedTwoWk : Fin 4 → Fin 21 :=
  ![⟨5, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩]
theorem cornBenchSchedTwoWk_def :
    cornBenchSchedTwoWk = ![⟨5, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩] := rfl

/-- Model-1 dominated feasible schedule `![1, 10, 2, 1]` realizing weekly harvests `![130, 80, 30]`.
-/
def cornBenchSchedDom : Fin 4 → Fin 21 :=
  ![⟨1, by decide⟩, ⟨10, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩]
theorem cornBenchSchedDom_def :
    cornBenchSchedDom = ![⟨1, by decide⟩, ⟨10, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩] := rfl

/-- Window feasibility of `cornBenchSchedStar`. -/
theorem mem_feasibleSchedules_cornBenchSchedStar :
    cornBenchSchedStar ∈ feasibleSchedules cornBenchLower cornBenchUpper := by
  rw [mem_feasibleSchedules_iff, isPlantingFeasible_iff]; intro i; fin_cases i <;> decide

/-- Window feasibility of `cornBenchSchedMed`. -/
theorem mem_feasibleSchedules_cornBenchSchedMed :
    cornBenchSchedMed ∈ feasibleSchedules cornBenchLower cornBenchUpper := by
  rw [mem_feasibleSchedules_iff, isPlantingFeasible_iff]; intro i; fin_cases i <;> decide

/-- Window feasibility of `cornBenchSchedTwoWk`. -/
theorem mem_feasibleSchedules_cornBenchSchedTwoWk :
    cornBenchSchedTwoWk ∈ feasibleSchedules cornBenchLower cornBenchUpper := by
  rw [mem_feasibleSchedules_iff, isPlantingFeasible_iff]; intro i; fin_cases i <;> decide

/-- Window feasibility of `cornBenchSchedDom`. -/
theorem mem_feasibleSchedules_cornBenchSchedDom :
    cornBenchSchedDom ∈ feasibleSchedules cornBenchLower cornBenchUpper := by
  rw [mem_feasibleSchedules_iff, isPlantingFeasible_iff]; intro i; fin_cases i <;> decide

private lemma cornBenchWeeklyHarvest_eq_of_harvestDays {p d : Fin 4 → Fin 21}
    (hd : ∀ i, harvestDay cornBenchGHat (cornBenchReqGDU i) (p i) = some (d i)) (j : Fin 3) :
    cornBenchWeeklyHarvest p j =
      ∑ i : Fin 4, if cornBenchWeekOfDay (d i) = j then cornBenchHarvest i else 0 := by
  rw [cornBenchWeeklyHarvest_apply, weeklyHarvest_def, harvestPopSet_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hd i, Option.map_some, Option.some.injEq]

private lemma eval_cornBenchWeeklyHarvest_of_days {p d : Fin 4 → Fin 21} {hw : Fin 3 → ℝ}
    (hd : ∀ i, harvestDay cornBenchGHat (cornBenchReqGDU i) (p i) = some (d i))
    (hhw : ∀ j : Fin 3,
      (if (d 0).1 / 7 = j.1 then (20 : ℝ) else 0) +
        (if (d 1).1 / 7 = j.1 then 30 else 0) +
        (if (d 2).1 / 7 = j.1 then 80 else 0) +
        (if (d 3).1 / 7 = j.1 then 110 else 0) = hw j) :
    cornBenchWeeklyHarvest p = hw := by
  ext j
  rw [cornBenchWeeklyHarvest_eq_of_harvestDays hd, Fin.sum_univ_four, cornBenchHarvest_def]
  simpa only [cornBenchWeekOfDay_def, calendarWeek_def, Fin.ext_iff, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] using hhw j

/-- `cornBenchSchedStar` realizes weekly harvest profile `![110, 80, 50]`. -/
theorem cornBenchWeeklyHarvest_schedStar :
    cornBenchWeeklyHarvest cornBenchSchedStar = ![110, 80, 50] :=
  eval_cornBenchWeeklyHarvest_of_days
    (d := ![⟨15, by decide⟩, ⟨15, by decide⟩, ⟨8, by decide⟩, ⟨4, by decide⟩])
    (fun i ↦ by
      fin_cases i <;>
        exact harvestDay_cornBenchGHat_eq_some (by decide)
          (by norm_num [cornBenchSchedStar_def, cornBenchReqGDU_def])
          (by norm_num [cornBenchSchedStar_def, cornBenchReqGDU_def]))
    (fun j ↦ by fin_cases j <;> norm_num)

/-- `cornBenchSchedMed` realizes weekly harvest profile `![110, 100, 30]`. -/
theorem cornBenchWeeklyHarvest_schedMed :
    cornBenchWeeklyHarvest cornBenchSchedMed = ![110, 100, 30] :=
  eval_cornBenchWeeklyHarvest_of_days
    (d := ![⟨9, by decide⟩, ⟨15, by decide⟩, ⟨8, by decide⟩, ⟨4, by decide⟩])
    (fun i ↦ by
      fin_cases i <;>
        exact harvestDay_cornBenchGHat_eq_some (by decide)
          (by norm_num [cornBenchSchedMed_def, cornBenchReqGDU_def])
          (by norm_num [cornBenchSchedMed_def, cornBenchReqGDU_def]))
    (fun j ↦ by fin_cases j <;> norm_num)

/-- `cornBenchSchedTwoWk` realizes weekly harvest profile `![110, 130, 0]`. -/
theorem cornBenchWeeklyHarvest_schedTwoWk :
    cornBenchWeeklyHarvest cornBenchSchedTwoWk = ![110, 130, 0] :=
  eval_cornBenchWeeklyHarvest_of_days
    (d := ![⟨9, by decide⟩, ⟨9, by decide⟩, ⟨8, by decide⟩, ⟨4, by decide⟩])
    (fun i ↦ by
      fin_cases i <;>
        exact harvestDay_cornBenchGHat_eq_some (by decide)
          (by norm_num [cornBenchSchedTwoWk_def, cornBenchReqGDU_def])
          (by norm_num [cornBenchSchedTwoWk_def, cornBenchReqGDU_def]))
    (fun j ↦ by fin_cases j <;> norm_num)

/-- `cornBenchSchedDom` realizes weekly harvest profile `![130, 80, 30]`. -/
theorem cornBenchWeeklyHarvest_schedDom :
    cornBenchWeeklyHarvest cornBenchSchedDom = ![130, 80, 30] :=
  eval_cornBenchWeeklyHarvest_of_days
    (d := ![⟨5, by decide⟩, ⟨15, by decide⟩, ⟨8, by decide⟩, ⟨4, by decide⟩])
    (fun i ↦ by
      fin_cases i <;>
        exact harvestDay_cornBenchGHat_eq_some (by decide)
          (by norm_num [cornBenchSchedDom_def, cornBenchReqGDU_def])
          (by norm_num [cornBenchSchedDom_def, cornBenchReqGDU_def]))
    (fun j ↦ by fin_cases j <;> norm_num)

private lemma orderStatistic_eq_of_monotone_fin {K : ℕ} (k : Fin K) {x : Fin K → ℝ}
    (hx : Monotone x) : TauCeti.orderStatistic k x = x k := by
  refine le_antisymm ?_ (not_lt.mp fun h ↦ ?_)
  · rw [TauCeti.orderStatistic_le_iff]
    have hcard : k.1 + 1 ≤ (Finset.univ.filter fun i : Fin K ↦ x i ≤ x k).card := by
      simpa [Fin.card_Iic] using Finset.card_le_card (s := Finset.Iic k) fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx (Finset.mem_Iic.mp hi)⟩
    omega
  · rw [TauCeti.orderStatistic_lt_iff] at h
    have hcard : (Finset.univ.filter fun i : Fin K ↦ x i < x k).card ≤ k.1 := by
      simpa [Fin.card_Iio] using Finset.card_le_card (t := Finset.Iio k) fun i hi ↦
        Finset.mem_Iio.mpr (not_le.mp fun hki ↦ not_lt_of_ge (hx hki) (Finset.mem_filter.mp hi).2)
    omega

private lemma centralSampleMedian_fin_three_of_le {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ProbabilityTheory.centralSampleMedian ![a, b, c] = b := by
  have hmono : Monotone (![a, b, c] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  simpa using (ProbabilityTheory.centralSampleMedian_two_mul_add_one 1 ![a, b, c]).trans
    (orderStatistic_eq_of_monotone_fin ⟨1, by decide⟩ hmono)

private lemma eval_threeWeek_model1 {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    let hw : Fin 3 → ℝ := ![w₀, w₁, w₂]
    activeWeeks hw = Finset.univ ∧
      finsetMedian (activeWeeks hw) (fun j ↦ |100 - hw j|) =
        ProbabilityTheory.centralSampleMedian ![|100 - w₀|, |100 - w₁|, |100 - w₂|] ∧
      model1Profile 100 hw 1 = max (max |100 - w₀| |100 - w₁|) |100 - w₂| ∧
      model1Profile 100 hw 2 = 3 ∧
      model1Profile 100 hw 3 = max (w₀ - 100) 0 + max (w₁ - 100) 0 + max (w₂ - 100) 0 := by
  intro hw
  have hact : activeWeeks hw = Finset.univ := by
    ext j; rw [mem_activeWeeks]; simp only [Finset.mem_univ, iff_true]
    fin_cases j <;> simp [hw, hw₀, hw₁, hw₂]
  let e : (Finset.univ : Finset (Fin 3)) ≃ Fin 3 :=
    { toFun := Subtype.val, invFun := fun k ↦ ⟨k, Finset.mem_univ k⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine ⟨hact, ?_, ?_, ?_, ?_⟩
  · rw [hact, finsetMedian_eq_centralSampleMedian_equiv e]; congr 1; ext k; fin_cases k <;> rfl
  · rw [model1Profile_one, hact]; simp only [Finset.univ_nonempty, ↓reduceDIte]
    refine le_antisymm ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun j _ ↦ ?_)
      (max_le (max_le (Finset.le_sup' (fun j : Fin 3 ↦ |100 - hw j|) (Finset.mem_univ 0))
        (Finset.le_sup' (fun j : Fin 3 ↦ |100 - hw j|) (Finset.mem_univ 1)))
        (Finset.le_sup' (fun j : Fin 3 ↦ |100 - hw j|) (Finset.mem_univ 2)))
    fin_cases j
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact le_max_right _ _
  · rw [model1Profile_two, hact, Finset.card_fin]; norm_num
  · rw [model1Profile_three, Fin.sum_univ_three]; rfl

/-- Under Base Model 1, `cornBenchSchedStar` evaluates to `![20, 50, 3, 10]`. -/
theorem cornBenchObj1_schedStar : cornBenchObj1 cornBenchSchedStar = ![20, 50, 3, 10] := by
  rw [cornBenchObj1_def, cornBenchCap_def, cornBenchWeeklyHarvest_schedStar]
  obtain ⟨_, hmed, hmax, hcard, hwaste⟩ :=
    eval_threeWeek_model1 (w₀ := 110) (w₁ := 80) (w₂ := 50)
      (by norm_num) (by norm_num) (by norm_num)
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · rw [model1Profile_zero, hmed,
      show (![|(100 : ℝ) - 110|, |100 - 80|, |100 - 50|] : Fin 3 → ℝ) = ![10, 20, 50] by
        ext k; fin_cases k <;> norm_num,
      centralSampleMedian_fin_three_of_le (by norm_num) (by norm_num)]
  · rw [hmax]; norm_num
  · exact hcard
  · rw [hwaste]; norm_num

/-- Under Base Model 1, `cornBenchSchedMed` evaluates to `![10, 70, 3, 10]`. -/
theorem cornBenchObj1_schedMed : cornBenchObj1 cornBenchSchedMed = ![10, 70, 3, 10] := by
  rw [cornBenchObj1_def, cornBenchCap_def, cornBenchWeeklyHarvest_schedMed]
  obtain ⟨_, hmed, hmax, hcard, hwaste⟩ :=
    eval_threeWeek_model1 (w₀ := 110) (w₁ := 100) (w₂ := 30)
      (by norm_num) (by norm_num) (by norm_num)
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · rw [model1Profile_zero, hmed,
      show (![|(100 : ℝ) - 110|, |100 - 100|, |100 - 30|] : Fin 3 → ℝ) =
          (![0, 10, 70] : Fin 3 → ℝ) ∘ Equiv.swap 0 1 by
        ext k; fin_cases k <;> simp [Equiv.swap_apply_def] <;> norm_num,
      ProbabilityTheory.centralSampleMedian_comp_perm,
      centralSampleMedian_fin_three_of_le (by norm_num) (by norm_num)]
  · rw [hmax]; norm_num
  · exact hcard
  · rw [hwaste]; norm_num

/-- Under Base Model 1, `cornBenchSchedDom` evaluates to `![30, 70, 3, 30]`. -/
theorem cornBenchObj1_schedDom : cornBenchObj1 cornBenchSchedDom = ![30, 70, 3, 30] := by
  rw [cornBenchObj1_def, cornBenchCap_def, cornBenchWeeklyHarvest_schedDom]
  obtain ⟨_, hmed, hmax, hcard, hwaste⟩ :=
    eval_threeWeek_model1 (w₀ := 130) (w₁ := 80) (w₂ := 30)
      (by norm_num) (by norm_num) (by norm_num)
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · rw [model1Profile_zero, hmed,
      show (![|(100 : ℝ) - 130|, |100 - 80|, |100 - 30|] : Fin 3 → ℝ) =
          (![20, 30, 70] : Fin 3 → ℝ) ∘ Equiv.swap 0 1 by
        ext k; fin_cases k <;> simp [Equiv.swap_apply_def] <;> norm_num,
      ProbabilityTheory.centralSampleMedian_comp_perm,
      centralSampleMedian_fin_three_of_le (by norm_num) (by norm_num)]
  · rw [hmax]; norm_num
  · exact hcard
  · rw [hwaste]; norm_num

private lemma activeWeeks_schedTwoWk :
    activeWeeks (cornBenchWeeklyHarvest cornBenchSchedTwoWk) = {0, 1} := by
  rw [cornBenchWeeklyHarvest_schedTwoWk]; ext j; rw [mem_activeWeeks]; fin_cases j <;> simp

private noncomputable def activeWeeksTwoWkEquiv :
    activeWeeks (cornBenchWeeklyHarvest cornBenchSchedTwoWk) ≃ Fin 2 where
  toFun x := if x.1 = 0 then 0 else 1
  invFun k :=
    if k = 0 then ⟨0, by rw [activeWeeks_schedTwoWk]; simp⟩
    else ⟨1, by rw [activeWeeks_schedTwoWk]; simp⟩
  left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
    dsimp only
    have hx' : x ∈ ({0, 1} : Finset (Fin 3)) := activeWeeks_schedTwoWk ▸ hx
    rcases Finset.mem_insert.mp hx' with rfl | hx1
    · simp
    · rcases Finset.mem_singleton.mp hx1 with rfl; simp)
  right_inv k := by fin_cases k <;> simp

/-- Under Base Model 1, `cornBenchSchedTwoWk` evaluates to `![20, 30, 2, 40]`. -/
theorem cornBenchObj1_schedTwoWk : cornBenchObj1 cornBenchSchedTwoWk = ![20, 30, 2, 40] := by
  have hact := activeWeeks_schedTwoWk
  rw [cornBenchObj1_def, cornBenchCap_def]
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · rw [model1Profile_zero, finsetMedian_eq_centralSampleMedian_equiv activeWeeksTwoWkEquiv,
      show (fun k : Fin 2 ↦
          |100 - cornBenchWeeklyHarvest cornBenchSchedTwoWk (activeWeeksTwoWkEquiv.symm k)|) =
          ![10, 30] by
        ext k; fin_cases k <;>
          simp [activeWeeksTwoWkEquiv, cornBenchWeeklyHarvest_schedTwoWk] <;> norm_num,
      ProbabilityTheory.centralSampleMedian_fin_two]; norm_num
  · rw [model1Profile_one]
    have hne : (activeWeeks (cornBenchWeeklyHarvest cornBenchSchedTwoWk)).Nonempty :=
      ⟨0, by rw [hact]; simp⟩
    simp only [hne, ↓reduceDIte]
    refine le_antisymm ((Finset.sup'_le_iff hne _).mpr fun j hj ↦ ?_) ?_
    · rw [hact] at hj
      rcases Finset.mem_insert.mp hj with rfl | hj1
      · rw [cornBenchWeeklyHarvest_schedTwoWk]; norm_num
      · rw [Finset.mem_singleton.mp hj1, cornBenchWeeklyHarvest_schedTwoWk]; norm_num
    · have h1 : (1 : Fin 3) ∈ activeWeeks (cornBenchWeeklyHarvest cornBenchSchedTwoWk) := by
        rw [hact]; simp
      exact le_trans (by rw [cornBenchWeeklyHarvest_schedTwoWk]; norm_num)
        (Finset.le_sup' (fun j ↦ |100 - cornBenchWeeklyHarvest cornBenchSchedTwoWk j|) h1)
  · rw [model1Profile_two, hact, Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)]; norm_num
  · rw [model1Profile_three, cornBenchWeeklyHarvest_schedTwoWk, Fin.sum_univ_three]; norm_num

/-- Both `overCapWeeks` and `underCapWeeks` are nonempty on `cornBenchSchedMed` and
`cornBenchSchedDom`. -/
theorem overCapWeeks_and_underCapWeeks_nonempty_med_dom :
    (overCapWeeks cornBenchCap (cornBenchWeeklyHarvest cornBenchSchedMed)).Nonempty ∧
      (underCapWeeks cornBenchCap (cornBenchWeeklyHarvest cornBenchSchedMed)).Nonempty ∧
      (overCapWeeks cornBenchCap (cornBenchWeeklyHarvest cornBenchSchedDom)).Nonempty ∧
      (underCapWeeks cornBenchCap (cornBenchWeeklyHarvest cornBenchSchedDom)).Nonempty := by
  refine ⟨⟨0, ?_⟩, ⟨2, ?_⟩, ⟨0, ?_⟩, ⟨1, ?_⟩⟩ <;>
    (simp only [mem_overCapWeeks, mem_underCapWeeks, cornBenchCap_def,
      cornBenchWeeklyHarvest_schedMed, cornBenchWeeklyHarvest_schedDom]; norm_num)

/-- Under Penalty Model 2 (`r = 2`), `cornBenchSchedStar` evaluates to `![20, 100, 35, 3]`. -/
theorem cornBenchObj2_schedStar : cornBenchObj2 2 cornBenchSchedStar = ![20, 100, 35, 3] := by
  have hover : overCapWeeks cornBenchCap (cornBenchWeeklyHarvest cornBenchSchedStar) = {0} := by
    ext j; rw [mem_overCapWeeks, cornBenchCap_def, cornBenchWeeklyHarvest_schedStar]
    fin_cases j <;> simp <;> norm_num
  have hunder :
      underCapWeeks cornBenchCap (cornBenchWeeklyHarvest cornBenchSchedStar) = {1, 2} := by
    ext j; rw [mem_underCapWeeks, cornBenchCap_def, cornBenchWeeklyHarvest_schedStar]
    fin_cases j <;> simp <;> norm_num
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · rw [cornBenchObj2_apply, model2Profile_zero, ← model1Profile_zero, ← cornBenchObj1_apply,
      cornBenchObj1_schedStar]; rfl
  · rw [cornBenchObj2_apply, model2Profile_one, hover, ProbabilityTheory.finsetSampleMean_singleton,
      cornBenchCap_def, cornBenchWeeklyHarvest_schedStar]; norm_num
  · rw [cornBenchObj2_apply, model2Profile_two, hunder, ProbabilityTheory.finsetSampleMean_apply,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.card_pair (by decide : (1 : Fin 3) ≠ 2), cornBenchCap_def,
      cornBenchWeeklyHarvest_schedStar]; norm_num
  · rw [cornBenchObj2_apply, model2Profile_three, ← model1Profile_two, ← cornBenchObj1_apply,
      cornBenchObj1_schedStar]; rfl

/-- Under Penalty Model 2 (`r = 2`), `cornBenchSchedMed` evaluates to `![10, 100, 70, 3]`. -/
theorem cornBenchObj2_schedMed : cornBenchObj2 2 cornBenchSchedMed = ![10, 100, 70, 3] := by
  have hover : overCapWeeks cornBenchCap (cornBenchWeeklyHarvest cornBenchSchedMed) = {0} := by
    ext j; rw [mem_overCapWeeks, cornBenchCap_def, cornBenchWeeklyHarvest_schedMed]
    fin_cases j <;> simp <;> norm_num
  have hunder : underCapWeeks cornBenchCap (cornBenchWeeklyHarvest cornBenchSchedMed) = {2} := by
    ext j; rw [mem_underCapWeeks, cornBenchCap_def, cornBenchWeeklyHarvest_schedMed]
    fin_cases j <;> simp <;> norm_num
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · rw [cornBenchObj2_apply, model2Profile_zero, ← model1Profile_zero, ← cornBenchObj1_apply,
      cornBenchObj1_schedMed]; rfl
  · rw [cornBenchObj2_apply, model2Profile_one, hover, ProbabilityTheory.finsetSampleMean_singleton,
      cornBenchCap_def, cornBenchWeeklyHarvest_schedMed]; norm_num
  · rw [cornBenchObj2_apply, model2Profile_two, hunder,
      ProbabilityTheory.finsetSampleMean_singleton, cornBenchCap_def,
      cornBenchWeeklyHarvest_schedMed]; norm_num
  · rw [cornBenchObj2_apply, model2Profile_three, ← model1Profile_two, ← cornBenchObj1_apply,
      cornBenchObj1_schedMed]; rfl

/-- Under Penalty Model 2 (`r = 2`), `cornBenchSchedTwoWk` evaluates to `![20, 500, 0, 2]`. -/
theorem cornBenchObj2_schedTwoWk : cornBenchObj2 2 cornBenchSchedTwoWk = ![20, 500, 0, 2] := by
  have hover :
      overCapWeeks cornBenchCap (cornBenchWeeklyHarvest cornBenchSchedTwoWk) = {0, 1} := by
    ext j; rw [mem_overCapWeeks, cornBenchCap_def, cornBenchWeeklyHarvest_schedTwoWk]
    fin_cases j <;> simp <;> norm_num
  have hunder : underCapWeeks cornBenchCap (cornBenchWeeklyHarvest cornBenchSchedTwoWk) = ∅ := by
    ext j; rw [mem_underCapWeeks, cornBenchCap_def, cornBenchWeeklyHarvest_schedTwoWk]
    fin_cases j <;> simp <;> norm_num
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · rw [cornBenchObj2_apply, model2Profile_zero, ← model1Profile_zero, ← cornBenchObj1_apply,
      cornBenchObj1_schedTwoWk]; rfl
  · rw [cornBenchObj2_apply, model2Profile_one, hover, ProbabilityTheory.finsetSampleMean_apply,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.card_pair (by decide : (0 : Fin 3) ≠ 1), cornBenchCap_def,
      cornBenchWeeklyHarvest_schedTwoWk]; norm_num
  · rw [cornBenchObj2_apply, model2Profile_two, hunder,
      ProbabilityTheory.finsetSampleMean_empty]
  · rw [cornBenchObj2_apply, model2Profile_three, ← model1Profile_two, ← cornBenchObj1_apply,
      cornBenchObj1_schedTwoWk]; rfl

/-- Under Penalty Model 2 (`r = 2`), `cornBenchSchedDom` evaluates to `![30, 900, 45, 3]`. -/
theorem cornBenchObj2_schedDom : cornBenchObj2 2 cornBenchSchedDom = ![30, 900, 45, 3] := by
  have hover : overCapWeeks cornBenchCap (cornBenchWeeklyHarvest cornBenchSchedDom) = {0} := by
    ext j; rw [mem_overCapWeeks, cornBenchCap_def, cornBenchWeeklyHarvest_schedDom]
    fin_cases j <;> simp <;> norm_num
  have hunder : underCapWeeks cornBenchCap (cornBenchWeeklyHarvest cornBenchSchedDom) = {1, 2} := by
    ext j; rw [mem_underCapWeeks, cornBenchCap_def, cornBenchWeeklyHarvest_schedDom]
    fin_cases j <;> simp <;> norm_num
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · rw [cornBenchObj2_apply, model2Profile_zero, ← model1Profile_zero, ← cornBenchObj1_apply,
      cornBenchObj1_schedDom]; rfl
  · rw [cornBenchObj2_apply, model2Profile_one, hover, ProbabilityTheory.finsetSampleMean_singleton,
      cornBenchCap_def, cornBenchWeeklyHarvest_schedDom]; norm_num
  · rw [cornBenchObj2_apply, model2Profile_two, hunder, ProbabilityTheory.finsetSampleMean_apply,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.card_pair (by decide : (1 : Fin 3) ≠ 2), cornBenchCap_def,
      cornBenchWeeklyHarvest_schedDom]; norm_num
  · rw [cornBenchObj2_apply, model2Profile_three, ← model1Profile_two, ← cornBenchObj1_apply,
      cornBenchObj1_schedDom]; rfl

private lemma finsetSampleStdDev_univ_fin_three (hw : Fin 3 → ℝ) :
    finsetSampleStdDev (Finset.univ : Finset (Fin 3)) hw =
      √(((hw 0 - (hw 0 + hw 1 + hw 2) / 3) ^ 2 +
        (hw 1 - (hw 0 + hw 1 + hw 2) / 3) ^ 2 +
        (hw 2 - (hw 0 + hw 1 + hw 2) / 3) ^ 2) / 2) := by
  let e : Fin 3 ≃ (Finset.univ : Finset (Fin 3)) :=
    { toFun := fun k ↦ ⟨k, Finset.mem_univ k⟩, invFun := Subtype.val
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [finsetSampleStdDev_def,
    ← ProbabilityTheory.unbiasedSampleVariance_comp_equiv e (fun x : Finset.univ ↦ hw x.1)]
  change √(ProbabilityTheory.unbiasedSampleVariance hw) = _
  rw [ProbabilityTheory.unbiasedSampleVariance_def, ProbabilityTheory.sampleMean_apply,
    Fin.sum_univ_three, Fin.sum_univ_three, Fintype.card_fin]; norm_num

/-- Under Penalty Model 3 (`r = 2`), `cornBenchSchedStar` evaluates to `![400, 2500, 30, 3]`. -/
theorem cornBenchObj3_schedStar : cornBenchObj3 2 cornBenchSchedStar = ![400, 2500, 30, 3] := by
  have hact : activeWeeks (cornBenchWeeklyHarvest cornBenchSchedStar) = Finset.univ := by
    ext j; rw [mem_activeWeeks, cornBenchWeeklyHarvest_schedStar]; fin_cases j <;> simp
  have hodd : Odd (activeWeeks (cornBenchWeeklyHarvest cornBenchSchedStar)).card := by
    rw [hact, Finset.card_fin]; exact ⟨1, rfl⟩
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · rw [cornBenchObj3_apply, model3Profile_zero_eq_rpow_of_odd cornBenchCap hodd (by norm_num),
      ← cornBenchObj1_apply, cornBenchObj1_schedStar]; norm_num
  · rw [cornBenchObj3_apply, model3Profile_one_eq_rpow_of_pos cornBenchCap (by norm_num),
      ← cornBenchObj1_apply, cornBenchObj1_schedStar]; norm_num
  · rw [cornBenchObj3_apply, model3Profile_two_eq_finsetSampleStdDev, hact,
      cornBenchWeeklyHarvest_schedStar, finsetSampleStdDev_univ_fin_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show (((110 : ℝ) - (110 + 80 + 50) / 3) ^ 2 + (80 - (110 + 80 + 50) / 3) ^ 2 +
        (50 - (110 + 80 + 50) / 3) ^ 2) / 2 = (30 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [cornBenchObj3_apply, model3Profile_three, ← model1Profile_two, ← cornBenchObj1_apply,
      cornBenchObj1_schedStar]; rfl

/-- Under Penalty Model 3 (`r = 2`), `cornBenchSchedDom` evaluates to `![900, 4900, 50, 3]`. -/
theorem cornBenchObj3_schedDom : cornBenchObj3 2 cornBenchSchedDom = ![900, 4900, 50, 3] := by
  have hact : activeWeeks (cornBenchWeeklyHarvest cornBenchSchedDom) = Finset.univ := by
    ext j; rw [mem_activeWeeks, cornBenchWeeklyHarvest_schedDom]; fin_cases j <;> simp
  have hodd : Odd (activeWeeks (cornBenchWeeklyHarvest cornBenchSchedDom)).card := by
    rw [hact, Finset.card_fin]; exact ⟨1, rfl⟩
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · rw [cornBenchObj3_apply, model3Profile_zero_eq_rpow_of_odd cornBenchCap hodd (by norm_num),
      ← cornBenchObj1_apply, cornBenchObj1_schedDom]; norm_num
  · rw [cornBenchObj3_apply, model3Profile_one_eq_rpow_of_pos cornBenchCap (by norm_num),
      ← cornBenchObj1_apply, cornBenchObj1_schedDom]; norm_num
  · rw [cornBenchObj3_apply, model3Profile_two_eq_finsetSampleStdDev, hact,
      cornBenchWeeklyHarvest_schedDom, finsetSampleStdDev_univ_fin_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show (((130 : ℝ) - (130 + 80 + 30) / 3) ^ 2 + (80 - (130 + 80 + 30) / 3) ^ 2 +
        (30 - (130 + 80 + 30) / 3) ^ 2) / 2 = (50 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [cornBenchObj3_apply, model3Profile_three, ← model1Profile_two, ← cornBenchObj1_apply,
      cornBenchObj1_schedDom]; rfl

/-- Under Penalty Model 3 (`r = 2`), `cornBenchSchedTwoWk` evaluates to `![500, 900, 10 * √2, 2]`.
-/
theorem cornBenchObj3_schedTwoWk :
    cornBenchObj3 2 cornBenchSchedTwoWk = ![500, 900, 10 * √2, 2] := by
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · rw [cornBenchObj3_apply, model3Profile_zero,
      finsetMedian_eq_centralSampleMedian_equiv activeWeeksTwoWkEquiv,
      show (fun k : Fin 2 ↦ |cornBenchCap -
          cornBenchWeeklyHarvest cornBenchSchedTwoWk (activeWeeksTwoWkEquiv.symm k)| ^ (2 : ℝ)) =
          ![100, 900] by
        ext k; fin_cases k <;>
          simp [activeWeeksTwoWkEquiv, cornBenchCap_def, cornBenchWeeklyHarvest_schedTwoWk] <;>
          norm_num,
      ProbabilityTheory.centralSampleMedian_fin_two]; norm_num
  · rw [cornBenchObj3_apply, model3Profile_one_eq_rpow_of_pos cornBenchCap (by norm_num),
      ← cornBenchObj1_apply, cornBenchObj1_schedTwoWk]; norm_num
  · rw [cornBenchObj3_apply, model3Profile_two_eq_finsetSampleStdDev, finsetSampleStdDev_def,
      ← ProbabilityTheory.unbiasedSampleVariance_comp_equiv activeWeeksTwoWkEquiv.symm]
    have hcomp : ((fun x : activeWeeks (cornBenchWeeklyHarvest cornBenchSchedTwoWk) ↦
        cornBenchWeeklyHarvest cornBenchSchedTwoWk x.1) ∘ activeWeeksTwoWkEquiv.symm) =
        ![110, 130] := by
      ext k; fin_cases k <;> simp [activeWeeksTwoWkEquiv, cornBenchWeeklyHarvest_schedTwoWk]
    rw [hcomp, ProbabilityTheory.unbiasedSampleVariance_def, ProbabilityTheory.sampleMean_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, Fintype.card_fin]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    rw [show (((110 : ℝ) - (110 + 130) / 2) ^ 2 + (130 - (110 + 130) / 2) ^ 2) / (2 - 1) =
        (10 : ℝ) ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  · rw [cornBenchObj3_apply, model3Profile_three, ← model1Profile_two, ← cornBenchObj1_apply,
      cornBenchObj1_schedTwoWk]; rfl

/-- Model 1 vs Model 2 (`r = 2`) Pareto dominance separation on window-feasible schedules:
`cornBenchSchedMed` strictly dominates `cornBenchSchedDom` under Base Model 1, yet neither
dominates the other under Penalty Model 2. -/
theorem cornBench_model1_lt_not_model2_le :
    cornBenchSchedMed ∈ feasibleSchedules cornBenchLower cornBenchUpper ∧
      cornBenchSchedDom ∈ feasibleSchedules cornBenchLower cornBenchUpper ∧
      cornBenchObj1 cornBenchSchedMed < cornBenchObj1 cornBenchSchedDom ∧
      ¬ cornBenchObj2 2 cornBenchSchedMed ≤ cornBenchObj2 2 cornBenchSchedDom ∧
      ¬ cornBenchObj2 2 cornBenchSchedDom ≤ cornBenchObj2 2 cornBenchSchedMed := by
  refine ⟨mem_feasibleSchedules_cornBenchSchedMed, mem_feasibleSchedules_cornBenchSchedDom,
    ?_, fun hle ↦ ?_, fun hle ↦ ?_⟩
  · rw [cornBenchObj1_schedMed, cornBenchObj1_schedDom, Pi.lt_def]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num, 0, by norm_num⟩
  · have h2 := hle 2; rw [cornBenchObj2_schedMed, cornBenchObj2_schedDom] at h2; norm_num at h2
  · have h0 := hle 0; rw [cornBenchObj2_schedMed, cornBenchObj2_schedDom] at h0; norm_num at h0

/-- Converse cross-model separation (`r = 2`) on window-feasible schedules: `cornBenchSchedTwoWk`
strongly dominates `cornBenchSchedDom` under both Penalty Models 2 and 3, yet fails to dominate it
under Base Model 1 (`40 > 30` total corn waste). -/
theorem cornBench_model2_and_model3_stronglyDominates_not_model1_le :
    cornBenchSchedTwoWk ∈ feasibleSchedules cornBenchLower cornBenchUpper ∧
      cornBenchSchedDom ∈ feasibleSchedules cornBenchLower cornBenchUpper ∧
      Multiobjective.StronglyDominates (cornBenchObj2 2 cornBenchSchedTwoWk)
        (cornBenchObj2 2 cornBenchSchedDom) ∧
      Multiobjective.StronglyDominates (cornBenchObj3 2 cornBenchSchedTwoWk)
        (cornBenchObj3 2 cornBenchSchedDom) ∧
      ¬ cornBenchObj1 cornBenchSchedTwoWk ≤ cornBenchObj1 cornBenchSchedDom := by
  refine ⟨mem_feasibleSchedules_cornBenchSchedTwoWk, mem_feasibleSchedules_cornBenchSchedDom,
    ?_, ?_, fun hle ↦ ?_⟩
  · rw [cornBenchObj2_schedTwoWk, cornBenchObj2_schedDom, Multiobjective.stronglyDominates_iff]
    intro i; fin_cases i <;> norm_num
  · rw [cornBenchObj3_schedTwoWk, cornBenchObj3_schedDom, Multiobjective.stronglyDominates_iff]
    intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    · norm_num
    · norm_num
    · rw [show (10 : ℝ) * √2 = √200 by
        rw [show (200 : ℝ) = (10 : ℝ) ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)],
        show (50 : ℝ) = √2500 by
          rw [show (2500 : ℝ) = (50 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · norm_num
  · have h3 := hle 3; rw [cornBenchObj1_schedTwoWk, cornBenchObj1_schedDom] at h3; norm_num at h3

/-- Even active-week witness (`|J| = 2`) on a feasible planting schedule: under
`cornBenchSchedTwoWk`, `(f₁₁)² = 400 < 500 = f₃₁` at `r = 2`. -/
theorem cornBench_even_rpow_lt_model3_schedTwoWk :
    Even (activeWeeks (cornBenchWeeklyHarvest cornBenchSchedTwoWk)).card ∧
      cornBenchObj1 cornBenchSchedTwoWk 0 ^ (2 : ℝ) < cornBenchObj3 2 cornBenchSchedTwoWk 0 := by
  refine ⟨?_, ?_⟩
  · rw [activeWeeks_schedTwoWk, Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)]; exact even_two
  · rw [cornBenchObj1_schedTwoWk, cornBenchObj3_schedTwoWk]; norm_num

end CrossModelSeparation

/-! ### End-to-End Execution of the Six-Step Solution Strategy (`PF_k`, `HV`, and `TOPSIS`) -/

section SixStepStrategy

/-- Candidate feasible population `P₁`:
`{cornBenchSchedMed, cornBenchSchedTwoWk, cornBenchSchedDom}`. -/
def cornBenchPop1 : Finset (Fin 4 → Fin 21) :=
  {cornBenchSchedMed, cornBenchSchedTwoWk, cornBenchSchedDom}
theorem cornBenchPop1_def :
    cornBenchPop1 = {cornBenchSchedMed, cornBenchSchedTwoWk, cornBenchSchedDom} := rfl

/-- Candidate feasible population `P₂`:
`{cornBenchSchedMed, cornBenchSchedStar, cornBenchSchedTwoWk}`. -/
def cornBenchPop2 : Finset (Fin 4 → Fin 21) :=
  {cornBenchSchedMed, cornBenchSchedStar, cornBenchSchedTwoWk}
theorem cornBenchPop2_def :
    cornBenchPop2 = {cornBenchSchedMed, cornBenchSchedStar, cornBenchSchedTwoWk} := rfl

/-- Candidate feasible population `P₃`:
`{cornBenchSchedStar, cornBenchSchedTwoWk, cornBenchSchedDom}`. -/
def cornBenchPop3 : Finset (Fin 4 → Fin 21) :=
  {cornBenchSchedStar, cornBenchSchedTwoWk, cornBenchSchedDom}
theorem cornBenchPop3_def :
    cornBenchPop3 = {cornBenchSchedStar, cornBenchSchedTwoWk, cornBenchSchedDom} := rfl

/-- All three candidate populations are nonempty subsets of `feasibleSchedules`. -/
theorem cornBenchPops_subset_feasibleSchedules :
    cornBenchPop1.Nonempty ∧ cornBenchPop2.Nonempty ∧ cornBenchPop3.Nonempty ∧
      cornBenchPop1 ⊆ feasibleSchedules cornBenchLower cornBenchUpper ∧
      cornBenchPop2 ⊆ feasibleSchedules cornBenchLower cornBenchUpper ∧
      cornBenchPop3 ⊆ feasibleSchedules cornBenchLower cornBenchUpper := by
  refine ⟨⟨cornBenchSchedMed, by simp [cornBenchPop1_def]⟩,
    ⟨cornBenchSchedMed, by simp [cornBenchPop2_def]⟩,
    ⟨cornBenchSchedStar, by simp [cornBenchPop3_def]⟩, ?_, ?_, ?_⟩ <;>
  · intro p hp
    simp only [cornBenchPop1_def, cornBenchPop2_def, cornBenchPop3_def, Finset.mem_insert,
      Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    all_goals first
      | exact mem_feasibleSchedules_cornBenchSchedStar
      | exact mem_feasibleSchedules_cornBenchSchedMed
      | exact mem_feasibleSchedules_cornBenchSchedTwoWk
      | exact mem_feasibleSchedules_cornBenchSchedDom

/-- Step 3 Model-1 Pareto front `PF₁ = paretoFinset P₁ f₁`. -/
noncomputable def cornBenchPF1 : Finset (Fin 4 → Fin 21) :=
  Multiobjective.paretoFinset cornBenchPop1 cornBenchObj1
theorem cornBenchPF1_def :
    cornBenchPF1 = Multiobjective.paretoFinset cornBenchPop1 cornBenchObj1 := rfl

/-- Step 3 Model-1 Pareto front `PF₂ = paretoFinset P₂ f₁`. -/
noncomputable def cornBenchPF2 : Finset (Fin 4 → Fin 21) :=
  Multiobjective.paretoFinset cornBenchPop2 cornBenchObj1
theorem cornBenchPF2_def :
    cornBenchPF2 = Multiobjective.paretoFinset cornBenchPop2 cornBenchObj1 := rfl

/-- Step 3 Model-1 Pareto front `PF₃ = paretoFinset P₃ f₁`. -/
noncomputable def cornBenchPF3 : Finset (Fin 4 → Fin 21) :=
  Multiobjective.paretoFinset cornBenchPop3 cornBenchObj1
theorem cornBenchPF3_def :
    cornBenchPF3 = Multiobjective.paretoFinset cornBenchPop3 cornBenchObj1 := rfl

private lemma paretoFinset_triple_prune {U ι : Type*} [DecidableEq U] {a b c : U} {J : U → ι → ℝ}
    (hab : ¬ J a < J b) (hba : ¬ J b < J a) (hac : J a < J c) (hcb : ¬ J c < J b) :
    Multiobjective.paretoFinset ({a, b, c} : Finset U) J = {a, b} := by
  ext u
  simp only [Multiobjective.mem_paretoFinset_iff, Multiobjective.isEfficient_iff, Finset.mem_coe,
    Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl | rfl | rfl, hnd⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hnd a (Or.inl rfl) hac).elim
  · rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, ?_⟩
      rintro q (rfl | rfl | rfl)
      · exact lt_irrefl _
      · exact hba
      · exact lt_asymm hac
    · refine ⟨Or.inr (Or.inl rfl), ?_⟩
      rintro q (rfl | rfl | rfl)
      · exact hab
      · exact lt_irrefl _
      · exact hcb

private lemma pairwise_incomparable_pf2 :
    ¬ cornBenchObj1 cornBenchSchedMed < cornBenchObj1 cornBenchSchedStar ∧
      ¬ cornBenchObj1 cornBenchSchedStar < cornBenchObj1 cornBenchSchedMed ∧
      ¬ cornBenchObj1 cornBenchSchedMed < cornBenchObj1 cornBenchSchedTwoWk ∧
      ¬ cornBenchObj1 cornBenchSchedTwoWk < cornBenchObj1 cornBenchSchedMed ∧
      ¬ cornBenchObj1 cornBenchSchedStar < cornBenchObj1 cornBenchSchedTwoWk ∧
      ¬ cornBenchObj1 cornBenchSchedTwoWk < cornBenchObj1 cornBenchSchedStar ∧
      ¬ cornBenchObj1 cornBenchSchedDom < cornBenchObj1 cornBenchSchedTwoWk := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h.le 1; rw [cornBenchObj1_schedMed, cornBenchObj1_schedStar] at this; norm_num at this
  · have := h.le 0; rw [cornBenchObj1_schedStar, cornBenchObj1_schedMed] at this; norm_num at this
  · have := h.le 1; rw [cornBenchObj1_schedMed, cornBenchObj1_schedTwoWk] at this; norm_num at this
  · have := h.le 0; rw [cornBenchObj1_schedTwoWk, cornBenchObj1_schedMed] at this; norm_num at this
  · have := h.le 1; rw [cornBenchObj1_schedStar, cornBenchObj1_schedTwoWk] at this; norm_num at this
  · have := h.le 3; rw [cornBenchObj1_schedTwoWk, cornBenchObj1_schedStar] at this; norm_num at this
  · have := h.le 0; rw [cornBenchObj1_schedDom, cornBenchObj1_schedTwoWk] at this; norm_num at this

/-- `PF₁` prunes `cornBenchSchedDom` and retains `{cornBenchSchedMed, cornBenchSchedTwoWk}`. -/
theorem cornBenchPF1_eq : cornBenchPF1 = {cornBenchSchedMed, cornBenchSchedTwoWk} := by
  obtain ⟨_, _, hMT, hTM, _, _, hDT⟩ := pairwise_incomparable_pf2
  rw [cornBenchPF1_def, cornBenchPop1_def]
  exact paretoFinset_triple_prune hMT hTM cornBench_model1_lt_not_model2_le.2.2.1 hDT

/-- All three schedules in `P₂` are mutually Pareto-incomparable under Model 1. -/
theorem cornBenchPF2_eq :
    cornBenchPF2 = {cornBenchSchedMed, cornBenchSchedStar, cornBenchSchedTwoWk} := by
  obtain ⟨hMS, hSM, hMT, hTM, hST, hTS, _⟩ := pairwise_incomparable_pf2
  ext p
  simp only [cornBenchPF2_def, Multiobjective.mem_paretoFinset_iff, Multiobjective.isEfficient_iff,
    Finset.mem_coe, cornBenchPop2_def, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ h.1, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact ⟨Or.inl rfl, by rintro q (rfl | rfl | rfl); exacts [lt_irrefl _, hSM, hTM]⟩
  · exact ⟨Or.inr (Or.inl rfl), by rintro q (rfl | rfl | rfl); exacts [hMS, lt_irrefl _, hTS]⟩
  · exact ⟨Or.inr (Or.inr rfl), by rintro q (rfl | rfl | rfl); exacts [hMT, hST, lt_irrefl _]⟩

/-- `PF₃` prunes `cornBenchSchedDom` and retains `{cornBenchSchedStar, cornBenchSchedTwoWk}`. -/
theorem cornBenchPF3_eq : cornBenchPF3 = {cornBenchSchedStar, cornBenchSchedTwoWk} := by
  obtain ⟨_, _, _, _, hST, hTS, hDT⟩ := pairwise_incomparable_pf2
  have hSD : cornBenchObj1 cornBenchSchedStar < cornBenchObj1 cornBenchSchedDom := by
    rw [cornBenchObj1_schedStar, cornBenchObj1_schedDom, Pi.lt_def]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num, 0, by norm_num⟩
  rw [cornBenchPF3_def, cornBenchPop3_def]
  exact paretoFinset_triple_prune hST hTS hSD hDT

/-- Nonemptiness of `cornBenchPF2`. -/
theorem cornBenchPF2_nonempty : cornBenchPF2.Nonempty :=
  ⟨cornBenchSchedStar, by rw [cornBenchPF2_eq]; simp⟩

/-- Step 3 pooled meta-population `P_PF = PF₁ ∪ PF₂ ∪ PF₃`. -/
noncomputable def cornBenchMetaPF : Finset (Fin 4 → Fin 21) :=
  cornBenchPF1 ∪ cornBenchPF2 ∪ cornBenchPF3
theorem cornBenchMetaPF_def :
    cornBenchMetaPF = cornBenchPF1 ∪ cornBenchPF2 ∪ cornBenchPF3 := rfl

/-- The pooled meta-population `P_PF` equals `{cornBenchSchedMed, cornBenchSchedStar,
cornBenchSchedTwoWk}`. -/
theorem cornBenchMetaPF_eq :
    cornBenchMetaPF = {cornBenchSchedMed, cornBenchSchedStar, cornBenchSchedTwoWk} := by
  ext p
  simp only [cornBenchMetaPF_def, Finset.mem_union, cornBenchPF1_eq, cornBenchPF2_eq,
    cornBenchPF3_eq, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Objective image `f₁(P_PF) : Finset (Fin 4 → ℝ)` used for Step 4 min–max scaling. -/
noncomputable def cornBenchMetaObj : Finset (Fin 4 → ℝ) :=
  Multiobjective.objImageFinset cornBenchMetaPF cornBenchObj1
theorem cornBenchMetaObj_def :
    cornBenchMetaObj = Multiobjective.objImageFinset cornBenchMetaPF cornBenchObj1 := rfl

/-- Nonemptiness of `cornBenchMetaObj`. -/
theorem cornBenchMetaObj_nonempty : cornBenchMetaObj.Nonempty := by
  rw [cornBenchMetaObj_def, Multiobjective.objImageFinset_nonempty_iff, cornBenchMetaPF_eq]
  exact ⟨cornBenchSchedMed, by simp⟩

private lemma mem_cornBenchMetaObj_iff {y : Fin 4 → ℝ} :
    y ∈ cornBenchMetaObj ↔
      y = ![10, 70, 3, 10] ∨ y = ![20, 50, 3, 10] ∨ y = ![20, 30, 2, 40] := by
  rw [cornBenchMetaObj_def, Multiobjective.mem_objImageFinset_iff, cornBenchMetaPF_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, rfl | rfl | rfl, rfl⟩
    · exact Or.inl cornBenchObj1_schedMed
    · exact Or.inr (Or.inl cornBenchObj1_schedStar)
    · exact Or.inr (Or.inr cornBenchObj1_schedTwoWk)
  · rintro (rfl | rfl | rfl)
    · exact ⟨cornBenchSchedMed, Or.inl rfl, cornBenchObj1_schedMed⟩
    · exact ⟨cornBenchSchedStar, Or.inr (Or.inl rfl), cornBenchObj1_schedStar⟩
    · exact ⟨cornBenchSchedTwoWk, Or.inr (Or.inr rfl), cornBenchObj1_schedTwoWk⟩

/-- Step 4 coordinatewise minimum `F_1^min = ![10, 30, 2, 10]` across `cornBenchMetaObj`. -/
theorem minMaxMin_cornBenchMetaObj :
    Multiobjective.minMaxMin cornBenchMetaObj cornBenchMetaObj_nonempty = ![10, 30, 2, 10] := by
  ext i; rw [Multiobjective.minMaxMin_def]
  have hM := mem_cornBenchMetaObj_iff.mpr (Or.inl rfl)
  have hT := mem_cornBenchMetaObj_iff.mpr (Or.inr (Or.inr rfl))
  refine le_antisymm ?_ ((Finset.le_inf'_iff cornBenchMetaObj_nonempty _).mpr fun y hy ↦ ?_)
  · fin_cases i
    exacts [Finset.inf'_le (fun z : Fin 4 → ℝ ↦ z 0) hM,
      Finset.inf'_le (fun z : Fin 4 → ℝ ↦ z 1) hT,
      Finset.inf'_le (fun z : Fin 4 → ℝ ↦ z 2) hT,
      Finset.inf'_le (fun z : Fin 4 → ℝ ↦ z 3) hM]
  · rcases mem_cornBenchMetaObj_iff.mp hy with rfl | rfl | rfl <;> fin_cases i <;> norm_num

/-- Step 4 coordinatewise maximum `F_1^max = ![20, 70, 3, 40]` across `cornBenchMetaObj`. -/
theorem minMaxMax_cornBenchMetaObj :
    Multiobjective.minMaxMax cornBenchMetaObj cornBenchMetaObj_nonempty = ![20, 70, 3, 40] := by
  ext i; rw [Multiobjective.minMaxMax_def]
  have hM := mem_cornBenchMetaObj_iff.mpr (Or.inl rfl)
  have hT := mem_cornBenchMetaObj_iff.mpr (Or.inr (Or.inr rfl))
  refine le_antisymm ((Finset.sup'_le_iff cornBenchMetaObj_nonempty _).mpr fun y hy ↦ ?_) ?_
  · rcases mem_cornBenchMetaObj_iff.mp hy with rfl | rfl | rfl <;> fin_cases i <;> norm_num
  · fin_cases i
    exacts [Finset.le_sup' (fun z : Fin 4 → ℝ ↦ z 0) hT,
      Finset.le_sup' (fun z : Fin 4 → ℝ ↦ z 1) hM,
      Finset.le_sup' (fun z : Fin 4 → ℝ ↦ z 2) hM,
      Finset.le_sup' (fun z : Fin 4 → ℝ ↦ z 3) hT]

/-- Strict coordinatewise spread `F_1o^min < F_1o^max` across all four criteria `i : Fin 4`. -/
theorem minMaxMin_lt_minMaxMax_cornBenchMetaObj (i : Fin 4) :
    Multiobjective.minMaxMin cornBenchMetaObj cornBenchMetaObj_nonempty i <
      Multiobjective.minMaxMax cornBenchMetaObj cornBenchMetaObj_nonempty i := by
  rw [minMaxMin_cornBenchMetaObj, minMaxMax_cornBenchMetaObj]; fin_cases i <;> norm_num

/-- Step 4 min–max scaled Model-1 objective map `f₁^sca(p) : Fin 4 → ℝ`. -/
noncomputable def cornBenchScaledObj (p : Fin 4 → Fin 21) : Fin 4 → ℝ :=
  Multiobjective.minMaxScale cornBenchMetaObj cornBenchMetaObj_nonempty (cornBenchObj1 p)
theorem cornBenchScaledObj_def (p : Fin 4 → Fin 21) :
    cornBenchScaledObj p =
      Multiobjective.minMaxScale cornBenchMetaObj cornBenchMetaObj_nonempty (cornBenchObj1 p) :=
  rfl
theorem cornBenchScaledObj_apply (p : Fin 4 → Fin 21) (i : Fin 4) :
    cornBenchScaledObj p i =
      Multiobjective.minMaxScale cornBenchMetaObj cornBenchMetaObj_nonempty (cornBenchObj1 p) i :=
  rfl

/-- Exact Step 4 scaled Model-1 vector `![0, 1, 1, 0]` for `cornBenchSchedMed`. -/
theorem cornBenchScaledObj_schedMed : cornBenchScaledObj cornBenchSchedMed = ![0, 1, 1, 0] := by
  ext i; rw [cornBenchScaledObj_apply, Multiobjective.minMaxScale_apply, cornBenchObj1_schedMed,
    minMaxMin_cornBenchMetaObj, minMaxMax_cornBenchMetaObj]; fin_cases i <;> norm_num

/-- Exact Step 4 scaled Model-1 vector `![1, 1 / 2, 1, 0]` for `cornBenchSchedStar`. -/
theorem cornBenchScaledObj_schedStar :
    cornBenchScaledObj cornBenchSchedStar = ![1, 1 / 2, 1, 0] := by
  ext i; rw [cornBenchScaledObj_apply, Multiobjective.minMaxScale_apply, cornBenchObj1_schedStar,
    minMaxMin_cornBenchMetaObj, minMaxMax_cornBenchMetaObj]; fin_cases i <;> norm_num

/-- Exact Step 4 scaled Model-1 vector `![1, 0, 0, 1]` for `cornBenchSchedTwoWk`. -/
theorem cornBenchScaledObj_schedTwoWk :
    cornBenchScaledObj cornBenchSchedTwoWk = ![1, 0, 0, 1] := by
  ext i; rw [cornBenchScaledObj_apply, Multiobjective.minMaxScale_apply, cornBenchObj1_schedTwoWk,
    minMaxMin_cornBenchMetaObj, minMaxMax_cornBenchMetaObj]; fin_cases i <;> norm_num

/-- Reference point `[2, 2, 2, 2] : Fin 4 → ℝ` used for Step 5 hypervolume comparison. -/
def cornBenchRef : Fin 4 → ℝ := fun _ ↦ 2
theorem cornBenchRef_def : cornBenchRef = fun _ ↦ 2 := rfl
@[simp, grind =] theorem cornBenchRef_apply (i : Fin 4) : cornBenchRef i = 2 := rfl

/-- Step 5 four-dimensional Lebesgue hypervolume `v₁` of `PF₁` at `[2, 2, 2, 2]`. -/
noncomputable def cornBenchHV1 : ℝ :=
  Multiobjective.hypervolume (Multiobjective.objImageFinset cornBenchPF1 cornBenchScaledObj)
    cornBenchRef
theorem cornBenchHV1_def :
    cornBenchHV1 =
      Multiobjective.hypervolume (Multiobjective.objImageFinset cornBenchPF1 cornBenchScaledObj)
        cornBenchRef := rfl

/-- Step 5 four-dimensional Lebesgue hypervolume `v₂` of `PF₂` at `[2, 2, 2, 2]`. -/
noncomputable def cornBenchHV2 : ℝ :=
  Multiobjective.hypervolume (Multiobjective.objImageFinset cornBenchPF2 cornBenchScaledObj)
    cornBenchRef
theorem cornBenchHV2_def :
    cornBenchHV2 =
      Multiobjective.hypervolume (Multiobjective.objImageFinset cornBenchPF2 cornBenchScaledObj)
        cornBenchRef := rfl

/-- Step 5 four-dimensional Lebesgue hypervolume `v₃` of `PF₃` at `[2, 2, 2, 2]`. -/
noncomputable def cornBenchHV3 : ℝ :=
  Multiobjective.hypervolume (Multiobjective.objImageFinset cornBenchPF3 cornBenchScaledObj)
    cornBenchRef
theorem cornBenchHV3_def :
    cornBenchHV3 =
      Multiobjective.hypervolume (Multiobjective.objImageFinset cornBenchPF3 cornBenchScaledObj)
        cornBenchRef := rfl

private lemma hypervolume_box_cornBenchRef {y : Fin 4 → ℝ} (hy : ∀ i, y i ≤ 2) :
    Multiobjective.hypervolume ({y} : Finset (Fin 4 → ℝ)) cornBenchRef =
      (2 - y 0) * (2 - y 1) * (2 - y 2) * (2 - y 3) := by
  have hle : y ≤ cornBenchRef := fun i ↦ by rw [cornBenchRef_apply]; exact hy i
  rw [Multiobjective.hypervolume_singleton_of_le hle, Fin.prod_univ_four]
  simp only [cornBenchRef_apply]

private lemma hypervolume_triple {ι : Type*} [Fintype ι] [DecidableEq (ι → ℝ)]
    (y₁ y₂ y₃ ref : ι → ℝ) :
    Multiobjective.hypervolume (insert y₁ ({y₂, y₃} : Finset (ι → ℝ))) ref =
      Multiobjective.hypervolume {y₁} ref +
        Multiobjective.hypervolume ({y₂, y₃} : Finset (ι → ℝ)) ref -
        Multiobjective.hypervolume ({y₁ ⊔ y₂, y₁ ⊔ y₃} : Finset (ι → ℝ)) ref := by
  have hm := Multiobjective.measurableSet_dominatedRegion ({y₂, y₃} : Finset (ι → ℝ)) ref
  have hadd := MeasureTheory.measureReal_union_add_inter₀ hm.nullMeasurableSet
    (Multiobjective.volume_dominatedRegion_lt_top ({y₁} : Finset (ι → ℝ)) ref).ne
    (Multiobjective.volume_dominatedRegion_lt_top ({y₂, y₃} : Finset (ι → ℝ)) ref).ne
  have hunion : Multiobjective.dominatedRegion (insert y₁ ({y₂, y₃} : Finset (ι → ℝ))) ref =
      Multiobjective.dominatedRegion ({y₁} : Finset (ι → ℝ)) ref ∪
        Multiobjective.dominatedRegion ({y₂, y₃} : Finset (ι → ℝ)) ref := by
    rw [Multiobjective.dominatedRegion_insert, Multiobjective.dominatedRegion_singleton]
  have hinter : Multiobjective.dominatedRegion ({y₁} : Finset (ι → ℝ)) ref ∩
        Multiobjective.dominatedRegion ({y₂, y₃} : Finset (ι → ℝ)) ref =
      Multiobjective.dominatedRegion ({y₁ ⊔ y₂, y₁ ⊔ y₃} : Finset (ι → ℝ)) ref := by
    simp only [Multiobjective.dominatedRegion_insert, Multiobjective.dominatedRegion_singleton,
      Set.inter_union_distrib_left, Set.Icc_inter_Icc, inf_idem]
  simp only [Multiobjective.hypervolume_def]
  rw [← hunion, hinter] at hadd
  linarith

/-- Exact four-dimensional scaled Model-1 hypervolume `v₁ = 7` of `cornBenchPF1`. -/
theorem cornBenchHV1_eq : cornBenchHV1 = 7 := by
  rw [cornBenchHV1_def, cornBenchPF1_eq, Multiobjective.hypervolume_objImageFinset_pair,
    cornBenchScaledObj_schedMed, cornBenchScaledObj_schedTwoWk,
    show (![(0 : ℝ), 1, 1, 0] ⊔ ![1, 0, 0, 1]) = ![(1 : ℝ), 1, 1, 1] by ext i; fin_cases i <;> simp,
    hypervolume_box_cornBenchRef (by intro i; fin_cases i <;> norm_num),
    hypervolume_box_cornBenchRef (by intro i; fin_cases i <;> norm_num),
    hypervolume_box_cornBenchRef (by intro i; fin_cases i <;> norm_num)]; norm_num

/-- Exact four-dimensional scaled Model-1 hypervolume `v₃ = 11 / 2` of `cornBenchPF3`. -/
theorem cornBenchHV3_eq : cornBenchHV3 = 11 / 2 := by
  rw [cornBenchHV3_def, cornBenchPF3_eq, Multiobjective.hypervolume_objImageFinset_pair,
    cornBenchScaledObj_schedStar, cornBenchScaledObj_schedTwoWk,
    show (![(1 : ℝ), 1 / 2, 1, 0] ⊔ ![1, 0, 0, 1]) = ![(1 : ℝ), 1 / 2, 1, 1] by
      ext i; fin_cases i <;> simp,
    hypervolume_box_cornBenchRef (by intro i; fin_cases i <;> norm_num),
    hypervolume_box_cornBenchRef (by intro i; fin_cases i <;> norm_num),
    hypervolume_box_cornBenchRef (by intro i; fin_cases i <;> norm_num)]; norm_num

/-- Exact four-dimensional scaled Model-1 hypervolume `v₂ = 15 / 2` of `cornBenchPF2`. -/
theorem cornBenchHV2_eq : cornBenchHV2 = 15 / 2 := by
  classical
  have himg : Multiobjective.objImageFinset cornBenchPF2 cornBenchScaledObj =
      insert ![(0 : ℝ), 1, 1, 0] {![1, 1 / 2, 1, 0], ![1, 0, 0, 1]} := by
    rw [cornBenchPF2_eq, Multiobjective.objImageFinset_eq_image]
    simp [cornBenchScaledObj_schedMed, cornBenchScaledObj_schedStar, cornBenchScaledObj_schedTwoWk]
  have himg3 : Multiobjective.objImageFinset cornBenchPF3 cornBenchScaledObj =
      {![(1 : ℝ), 1 / 2, 1, 0], ![1, 0, 0, 1]} := by
    rw [cornBenchPF3_eq, Multiobjective.objImageFinset_eq_image]
    simp [cornBenchScaledObj_schedStar, cornBenchScaledObj_schedTwoWk]
  rw [cornBenchHV2_def, himg, hypervolume_triple, ← himg3, ← cornBenchHV3_def, cornBenchHV3_eq,
    show (![(0 : ℝ), 1, 1, 0] ⊔ ![1, 1 / 2, 1, 0]) = ![(1 : ℝ), 1, 1, 0] by
      ext i; simp only [Pi.sup_apply]; fin_cases i <;> norm_num,
    show (![(0 : ℝ), 1, 1, 0] ⊔ ![1, 0, 0, 1]) = ![(1 : ℝ), 1, 1, 1] by ext i; fin_cases i <;> simp,
    Multiobjective.hypervolume_pair,
    show (![(1 : ℝ), 1, 1, 0] ⊔ ![1, 1, 1, 1]) = ![(1 : ℝ), 1, 1, 1] by ext i; fin_cases i <;> simp,
    hypervolume_box_cornBenchRef (by intro i; fin_cases i <;> norm_num),
    hypervolume_box_cornBenchRef (by intro i; fin_cases i <;> norm_num)]; norm_num

/-- Step 5 hypervolume dominance over Model 1: `v₁ = 7 < 15 / 2 = v₂`. -/
theorem cornBenchHV1_lt_cornBenchHV2 : cornBenchHV1 < cornBenchHV2 := by
  rw [cornBenchHV1_eq, cornBenchHV2_eq]; norm_num

/-- Step 5 hypervolume dominance over Model 3: `v₃ = 11 / 2 < 15 / 2 = v₂`. -/
theorem cornBenchHV3_lt_cornBenchHV2 : cornBenchHV3 < cornBenchHV2 := by
  rw [cornBenchHV3_eq, cornBenchHV2_eq]; norm_num

/-! #### Step 6: Exact Uniform-Weight TOPSIS Selection on `PF₂` -/

private lemma topsisScore_comp_equiv {α β ι : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [Fintype ι] (e : α ≃ β) (M : β → ι → ℝ) (w : ι → ℝ) (a : α) :
    Multiobjective.topsisScore (M ∘ e) w a = Multiobjective.topsisScore M w (e a) := by
  have hcol : ∀ i, Multiobjective.topsisColNorm (M ∘ e) i = Multiobjective.topsisColNorm M i := by
    intro i; rw [Multiobjective.topsisColNorm_apply, Multiobjective.topsisColNorm_apply]
    congr 1; exact e.sum_comp fun b ↦ M b i ^ 2
  have hV : ∀ x i, Multiobjective.topsisWeighted (M ∘ e) w x i =
      Multiobjective.topsisWeighted M w (e x) i := fun x i ↦ by
    rw [Multiobjective.topsisWeighted_apply, Multiobjective.topsisWeighted_apply,
      Multiobjective.topsisNorm_apply, Multiobjective.topsisNorm_apply, Function.comp_apply, hcol]
  have hpos : ∀ i, Multiobjective.topsisIdealPos (M ∘ e) w i =
      Multiobjective.topsisIdealPos M w i := fun i ↦ by
    obtain ⟨b₀, hb₀⟩ := Multiobjective.exists_topsisWeighted_eq_topsisIdealPos M w i
    refine Multiobjective.topsisIdealPos_eq_iff.mpr ⟨fun x ↦ ?_, e.symm b₀, ?_⟩
    · rw [hV]; exact Multiobjective.topsisIdealPos_le_topsisWeighted M w (e x) i
    · rw [hV, e.apply_symm_apply, hb₀]
  have hneg : ∀ i, Multiobjective.topsisIdealNeg (M ∘ e) w i =
      Multiobjective.topsisIdealNeg M w i := fun i ↦ by
    obtain ⟨b₀, hb₀⟩ := Multiobjective.exists_topsisWeighted_eq_topsisIdealNeg M w i
    refine Multiobjective.topsisIdealNeg_eq_iff.mpr ⟨fun x ↦ ?_, e.symm b₀, ?_⟩
    · rw [hV]; exact Multiobjective.topsisWeighted_le_topsisIdealNeg M w (e x) i
    · rw [hV, e.apply_symm_apply, hb₀]
  simp only [Multiobjective.topsisScore_apply, Multiobjective.topsisDistPos_apply,
    Multiobjective.topsisDistNeg_apply, hV, hpos, hneg]

private def pf2Table : Fin 3 → Fin 4 → ℝ :=
  ![![10, 70, 3, 10], ![20, 50, 3, 10], ![20, 30, 2, 40]]

/-- Membership witness of `cornBenchSchedStar` in `cornBenchPF2`. -/
theorem mem_cornBenchPF2_schedStar : cornBenchSchedStar ∈ cornBenchPF2 := by
  rw [cornBenchPF2_eq]; simp

/-- Membership witness of `cornBenchSchedMed` in `cornBenchPF2`. -/
theorem mem_cornBenchPF2_schedMed : cornBenchSchedMed ∈ cornBenchPF2 := by
  rw [cornBenchPF2_eq]; simp

/-- Membership witness of `cornBenchSchedTwoWk` in `cornBenchPF2`. -/
theorem mem_cornBenchPF2_schedTwoWk : cornBenchSchedTwoWk ∈ cornBenchPF2 := by
  rw [cornBenchPF2_eq]; simp

private lemma pf2Scheds_ne :
    cornBenchSchedMed ≠ cornBenchSchedStar ∧
      cornBenchSchedMed ≠ cornBenchSchedTwoWk ∧
      cornBenchSchedStar ≠ cornBenchSchedTwoWk :=
  ⟨fun h ↦ by have := congr_fun h 0; simp [cornBenchSchedMed_def, cornBenchSchedStar_def] at this,
   fun h ↦ by have := congr_fun h 1; simp [cornBenchSchedMed_def, cornBenchSchedTwoWk_def] at this,
   fun h ↦ by have := congr_fun h 0; simp [cornBenchSchedStar_def, cornBenchSchedTwoWk_def] at this⟩

private noncomputable def pf2Equiv : Fin 3 ≃ cornBenchPF2 where
  toFun
    | 0 => ⟨cornBenchSchedMed, mem_cornBenchPF2_schedMed⟩
    | 1 => ⟨cornBenchSchedStar, mem_cornBenchPF2_schedStar⟩
    | 2 => ⟨cornBenchSchedTwoWk, mem_cornBenchPF2_schedTwoWk⟩
  invFun u :=
    if u.1 = cornBenchSchedMed then 0 else if u.1 = cornBenchSchedStar then 1 else 2
  left_inv k := by
    obtain ⟨hMS, hMT, hST⟩ := pf2Scheds_ne
    fin_cases k <;> simp [hMS.symm, hMT.symm, hST.symm]
  right_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (by
    dsimp only
    obtain ⟨hMS, hMT, hST⟩ := pf2Scheds_ne
    have hp' : p ∈ ({cornBenchSchedMed, cornBenchSchedStar, cornBenchSchedTwoWk} : Finset _) :=
      cornBenchPF2_eq ▸ hp
    rcases Finset.mem_insert.mp hp' with rfl | hp'
    · simp
    · rcases Finset.mem_insert.mp hp' with rfl | hp'
      · simp [hMS.symm]
      · rcases Finset.mem_singleton.mp hp' with rfl; simp [hMT.symm, hST.symm])

private lemma finsetTopsisScore_cornBenchPF2_eq_pf2Table (k : Fin 3) :
    Multiobjective.finsetTopsisScore cornBenchPF2 cornBenchPF2_nonempty cornBenchObj1
        (fun _ ↦ 1) (pf2Equiv k) =
      Multiobjective.topsisScore pf2Table (fun _ ↦ 1) k := by
  let _ : Nonempty cornBenchPF2 := cornBenchPF2_nonempty.coe_sort
  rw [Multiobjective.finsetTopsisScore_apply,
    ← topsisScore_comp_equiv pf2Equiv (fun x : cornBenchPF2 ↦ cornBenchObj1 x.1) (fun _ ↦ 1) k]
  congr 1; ext a i; fin_cases a
  · simp [pf2Equiv, cornBenchObj1_schedMed, pf2Table]
  · simp [pf2Equiv, cornBenchObj1_schedStar, pf2Table]
  · simp [pf2Equiv, cornBenchObj1_schedTwoWk, pf2Table]

private lemma sq_colNorm_pf2Table (i : Fin 4) :
    Multiobjective.topsisColNorm pf2Table i ^ 2 = (![900, 8300, 22, 1800] : Fin 4 → ℝ) i := by
  rw [Multiobjective.sq_topsisColNorm, Fin.sum_univ_three]; fin_cases i <;> norm_num [pf2Table]

private lemma colNorm_pf2Table_pos (i : Fin 4) :
    0 < Multiobjective.topsisColNorm pf2Table i :=
  Multiobjective.topsisColNorm_pos_iff.mpr ⟨0, by fin_cases i <;> norm_num [pf2Table]⟩

private lemma idealPos_pf2Table (i : Fin 4) :
    Multiobjective.topsisIdealPos pf2Table (fun _ ↦ 1) i =
      (![10, 30, 2, 10] : Fin 4 → ℝ) i / Multiobjective.topsisColNorm pf2Table i := by
  have hc := (colNorm_pf2Table_pos i).le
  let arg : Fin 4 → Fin 3 := ![0, 2, 2, 0]
  rw [Multiobjective.topsisIdealPos_eq_iff]
  refine ⟨fun a ↦ ?_, arg i, ?_⟩
  · rw [Multiobjective.topsisWeighted_apply, Multiobjective.topsisNorm_apply, mul_one]
    exact div_le_div_of_nonneg_right (by fin_cases i <;> fin_cases a <;> norm_num [pf2Table]) hc
  · rw [Multiobjective.topsisWeighted_apply, Multiobjective.topsisNorm_apply, mul_one]
    fin_cases i <;> rfl

private lemma idealNeg_pf2Table (i : Fin 4) :
    Multiobjective.topsisIdealNeg pf2Table (fun _ ↦ 1) i =
      (![20, 70, 3, 40] : Fin 4 → ℝ) i / Multiobjective.topsisColNorm pf2Table i := by
  have hc := (colNorm_pf2Table_pos i).le
  let arg : Fin 4 → Fin 3 := ![2, 0, 0, 2]
  rw [Multiobjective.topsisIdealNeg_eq_iff]
  refine ⟨fun a ↦ ?_, arg i, ?_⟩
  · rw [Multiobjective.topsisWeighted_apply, Multiobjective.topsisNorm_apply, mul_one]
    exact div_le_div_of_nonneg_right (by fin_cases i <;> fin_cases a <;> norm_num [pf2Table]) hc
  · rw [Multiobjective.topsisWeighted_apply, Multiobjective.topsisNorm_apply, mul_one]
    fin_cases i <;> rfl

private lemma distPos_pf2Table (a : Fin 3) :
    Multiobjective.topsisDistPos pf2Table (fun _ ↦ 1) a =
      √((pf2Table a 0 - 10) ^ 2 / 900 + (pf2Table a 1 - 30) ^ 2 / 8300 +
        (pf2Table a 2 - 2) ^ 2 / 22 + (pf2Table a 3 - 10) ^ 2 / 1800) := by
  rw [Multiobjective.topsisDistPos_apply, Fin.sum_univ_four]
  congr 1
  simp only [Multiobjective.topsisWeighted_apply, Multiobjective.topsisNorm_apply, mul_one,
    idealPos_pf2Table, ← sub_div, div_pow, sq_colNorm_pf2Table]; norm_num

private lemma distNeg_pf2Table (a : Fin 3) :
    Multiobjective.topsisDistNeg pf2Table (fun _ ↦ 1) a =
      √((pf2Table a 0 - 20) ^ 2 / 900 + (pf2Table a 1 - 70) ^ 2 / 8300 +
        (pf2Table a 2 - 3) ^ 2 / 22 + (pf2Table a 3 - 40) ^ 2 / 1800) := by
  rw [Multiobjective.topsisDistNeg_apply, Fin.sum_univ_four]
  congr 1
  simp only [Multiobjective.topsisWeighted_apply, Multiobjective.topsisNorm_apply, mul_one,
    idealNeg_pf2Table, ← sub_div, div_pow, sq_colNorm_pf2Table]; norm_num

/-- Exact uniform-weight TOPSIS score of `cornBenchSchedStar` on `cornBenchPF2`. -/
theorem finsetTopsisScore_cornBenchPF2_schedStar :
    Multiobjective.finsetTopsisScore cornBenchPF2 cornBenchPF2_nonempty cornBenchObj1 (fun _ ↦ 1)
        ⟨cornBenchSchedStar, mem_cornBenchPF2_schedStar⟩ =
      √(91 / 166) / (√(91 / 166) + √(3365 / 16434)) := by
  change Multiobjective.finsetTopsisScore _ _ _ _ (pf2Equiv 1) = _
  rw [finsetTopsisScore_cornBenchPF2_eq_pf2Table, Multiobjective.topsisScore_apply,
    distNeg_pf2Table, distPos_pf2Table]
  congr 2 <;> congr 1 <;> norm_num [pf2Table]

/-- Exact uniform-weight TOPSIS score of `cornBenchSchedMed` on `cornBenchPF2`. -/
theorem finsetTopsisScore_cornBenchPF2_schedMed :
    Multiobjective.finsetTopsisScore cornBenchPF2 cornBenchPF2_nonempty cornBenchObj1 (fun _ ↦ 1)
        ⟨cornBenchSchedMed, mem_cornBenchPF2_schedMed⟩ =
      √(11 / 18) / (√(11 / 18) + √(435 / 1826)) := by
  change Multiobjective.finsetTopsisScore _ _ _ _ (pf2Equiv 0) = _
  rw [finsetTopsisScore_cornBenchPF2_eq_pf2Table, Multiobjective.topsisScore_apply,
    distNeg_pf2Table, distPos_pf2Table]
  congr 2 <;> congr 1 <;> norm_num [pf2Table]

/-- Exact uniform-weight TOPSIS score of `cornBenchSchedTwoWk` on `cornBenchPF2`. -/
theorem finsetTopsisScore_cornBenchPF2_schedTwoWk :
    Multiobjective.finsetTopsisScore cornBenchPF2 cornBenchPF2_nonempty cornBenchObj1 (fun _ ↦ 1)
        ⟨cornBenchSchedTwoWk, mem_cornBenchPF2_schedTwoWk⟩ =
      √(435 / 1826) / (√(435 / 1826) + √(11 / 18)) := by
  change Multiobjective.finsetTopsisScore _ _ _ _ (pf2Equiv 2) = _
  rw [finsetTopsisScore_cornBenchPF2_eq_pf2Table, Multiobjective.topsisScore_apply,
    distNeg_pf2Table, distPos_pf2Table]
  congr 2 <;> congr 1 <;> norm_num [pf2Table]

private lemma sqrt_ratio_lt {an ap bn bp : ℝ} (han : 0 < an) (hap : 0 < ap) (hbn : 0 < bn)
    (hbp : 0 < bp) (hmul : an * bp < bn * ap) :
    √an / (√an + √ap) < √bn / (√bn + √bp) := by
  have h1 : 0 < √an + √ap := add_pos (Real.sqrt_pos.mpr han) (Real.sqrt_pos.mpr hap)
  have h2 : 0 < √bn + √bp := add_pos (Real.sqrt_pos.mpr hbn) (Real.sqrt_pos.mpr hbp)
  rw [div_lt_div_iff₀ h1 h2]
  have hsqrt : √an * √bp < √bn * √ap := by
    rw [← Real.sqrt_mul han.le, ← Real.sqrt_mul hbn.le]
    exact Real.sqrt_lt_sqrt (mul_nonneg han.le hbp.le) hmul
  linarith

/-- Strict TOPSIS ranking `score(cornBenchSchedTwoWk) < score(cornBenchSchedMed)` on `cornBenchPF2`.
-/
theorem finsetTopsisScore_cornBenchPF2_schedTwoWk_lt_schedMed :
    Multiobjective.finsetTopsisScore cornBenchPF2 cornBenchPF2_nonempty cornBenchObj1 (fun _ ↦ 1)
        ⟨cornBenchSchedTwoWk, mem_cornBenchPF2_schedTwoWk⟩ <
      Multiobjective.finsetTopsisScore cornBenchPF2 cornBenchPF2_nonempty cornBenchObj1 (fun _ ↦ 1)
        ⟨cornBenchSchedMed, mem_cornBenchPF2_schedMed⟩ := by
  rw [finsetTopsisScore_cornBenchPF2_schedTwoWk, finsetTopsisScore_cornBenchPF2_schedMed]
  exact sqrt_ratio_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Strict TOPSIS dominance `score(cornBenchSchedMed) < score(cornBenchSchedStar)` on
`cornBenchPF2`. -/
theorem finsetTopsisScore_cornBenchPF2_schedMed_lt_schedStar :
    Multiobjective.finsetTopsisScore cornBenchPF2 cornBenchPF2_nonempty cornBenchObj1 (fun _ ↦ 1)
        ⟨cornBenchSchedMed, mem_cornBenchPF2_schedMed⟩ <
      Multiobjective.finsetTopsisScore cornBenchPF2 cornBenchPF2_nonempty cornBenchObj1 (fun _ ↦ 1)
        ⟨cornBenchSchedStar, mem_cornBenchPF2_schedStar⟩ := by
  rw [finsetTopsisScore_cornBenchPF2_schedMed, finsetTopsisScore_cornBenchPF2_schedStar]
  exact sqrt_ratio_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Unique TOPSIS optimality on `cornBenchPF2`: every alternative distinct from
`cornBenchSchedStar` has strictly smaller uniform-weight TOPSIS score. -/
theorem finsetTopsisScore_cornBenchPF2_lt_schedStar {u : cornBenchPF2}
    (hu : u.1 ≠ cornBenchSchedStar) :
    Multiobjective.finsetTopsisScore cornBenchPF2 cornBenchPF2_nonempty cornBenchObj1 (fun _ ↦ 1)
        u <
      Multiobjective.finsetTopsisScore cornBenchPF2 cornBenchPF2_nonempty cornBenchObj1 (fun _ ↦ 1)
        ⟨cornBenchSchedStar, mem_cornBenchPF2_schedStar⟩ := by
  rcases u with ⟨p, hp⟩
  have hp' := hp; rw [cornBenchPF2_eq] at hp'
  rcases Finset.mem_insert.mp hp' with rfl | hp'
  · exact finsetTopsisScore_cornBenchPF2_schedMed_lt_schedStar
  · rcases Finset.mem_insert.mp hp' with rfl | hp'
    · exact (hu rfl).elim
    · have hpT := Finset.mem_singleton.mp hp'; subst hpT
      exact finsetTopsisScore_cornBenchPF2_schedTwoWk_lt_schedMed.trans
        finsetTopsisScore_cornBenchPF2_schedMed_lt_schedStar

/-- `cornBenchSchedStar` maximizes uniform-weight `finsetTopsisScore` over `cornBenchPF2`. -/
theorem isMaxOn_finsetTopsisScore_cornBenchPF2_schedStar :
    IsMaxOn (Multiobjective.finsetTopsisScore cornBenchPF2 cornBenchPF2_nonempty cornBenchObj1
      (fun _ ↦ 1)) Set.univ ⟨cornBenchSchedStar, mem_cornBenchPF2_schedStar⟩ := fun u _ ↦ by
  by_cases hu : u.1 = cornBenchSchedStar
  · rw [show u = ⟨cornBenchSchedStar, mem_cornBenchPF2_schedStar⟩ from Subtype.ext hu]
    exact le_rfl
  · exact (finsetTopsisScore_cornBenchPF2_lt_schedStar hu).le

/-- Complete end-to-end summary of the six-step multi-objective scheduling strategy on the
four-population, three-week corn planting benchmark: window feasibility and seasonal harvest
conservation (`240` ears across `4,620` feasible schedules), bidirectional Pareto separation
between Base Model 1 and Penalty Model 2 (`r = 2`), strict four-dimensional scaled hypervolume
optimality `v₃ = 11 / 2 < v₁ = 7 < v₂ = 15 / 2` at `[2, 2, 2, 2]`, and unique uniform-weight
TOPSIS optimality of `cornBenchSchedStar` on `PF₂`. -/
theorem cornBench_endToEnd_strategy :
    (∀ i, cornBenchLower i < cornBenchUpper i) ∧
      (feasibleSchedules cornBenchLower cornBenchUpper).card = 4620 ∧
      (∀ p ∈ feasibleSchedules cornBenchLower cornBenchUpper,
        ∑ j : Fin 3, cornBenchWeeklyHarvest p j = 240) ∧
      (cornBenchObj1 cornBenchSchedMed < cornBenchObj1 cornBenchSchedDom ∧
        ¬ cornBenchObj2 2 cornBenchSchedMed ≤ cornBenchObj2 2 cornBenchSchedDom) ∧
      (Multiobjective.StronglyDominates (cornBenchObj2 2 cornBenchSchedTwoWk)
          (cornBenchObj2 2 cornBenchSchedDom) ∧
        ¬ cornBenchObj1 cornBenchSchedTwoWk ≤ cornBenchObj1 cornBenchSchedDom) ∧
      cornBenchHV3 < cornBenchHV1 ∧
      cornBenchHV1 < cornBenchHV2 ∧
      Multiobjective.IsEfficient (cornBenchMetaPF : Set (Fin 4 → Fin 21)) cornBenchObj1
        cornBenchSchedStar ∧
      (∀ u : cornBenchPF2, u.1 ≠ cornBenchSchedStar →
        Multiobjective.finsetTopsisScore cornBenchPF2 cornBenchPF2_nonempty cornBenchObj1
            (fun _ ↦ 1) u <
          Multiobjective.finsetTopsisScore cornBenchPF2 cornBenchPF2_nonempty cornBenchObj1
            (fun _ ↦ 1) ⟨cornBenchSchedStar, mem_cornBenchPF2_schedStar⟩) := by
  refine ⟨cornBenchLower_lt_cornBenchUpper, card_feasibleSchedules_cornBench,
    fun _ hp ↦ sum_cornBenchWeeklyHarvest_eq_240_of_mem hp,
    ⟨cornBench_model1_lt_not_model2_le.2.2.1, cornBench_model1_lt_not_model2_le.2.2.2.1⟩,
    ⟨cornBench_model2_and_model3_stronglyDominates_not_model1_le.2.2.1,
      cornBench_model2_and_model3_stronglyDominates_not_model1_le.2.2.2.2⟩,
    by rw [cornBenchHV3_eq, cornBenchHV1_eq]; norm_num, cornBenchHV1_lt_cornBenchHV2, ?_,
    fun _ hu ↦ finsetTopsisScore_cornBenchPF2_lt_schedStar hu⟩
  rw [cornBenchMetaPF_eq, ← cornBenchPF2_eq]
  exact Multiobjective.isEfficient_of_isMaxOn_finsetTopsisScore cornBenchPF2_nonempty
    (fun _ ↦ zero_lt_one) isMaxOn_finsetTopsisScore_cornBenchPF2_schedStar

end SixStepStrategy

end Papers.arxiv_2503_20517
