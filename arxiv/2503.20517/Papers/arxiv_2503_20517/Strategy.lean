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
# Schedule-Level Criteria Maps, 6-Step Multi-Model Strategy, TOPSIS Selection, and Table 5

This module connects the corn planting schedule formulation (`Formulation.lean`) to the four- and
five-criterion optimization models (`Models.lean`), formalizes the 6-step multi-model Pareto-front
strategy using min–max scaling, `[2, 2, 2, 2]` hypervolume assessment, and uniform-weight TOPSIS
selection, and verifies the tuning-parameter grid sizes and cross-team Pareto comparisons
(`arXiv:2503.20517v1`, Sections 2.2, 3.2.1–3.2.3, 3.3, and 5):

- **Schedule-level multi-objective criteria maps and conservation laws**:
  `model1Obj`, `model2Obj`, `model3Obj`, and `scenario2Obj` evaluate `model1Profile`,
  `model2Profile`, `model3Profile`, and `scenario2Profile` directly on `weeklyHarvest` for any
  planting schedule `p : Fin n → Fin D` (or `(p, cHat)` in Scenario 2). Under feasible schedules
  where all populations reach harvest within the horizon, total seasonal harvest obeys
  `∑ i, h i ≤ C₀ * model1Obj ... C₀ p 2 + model1Obj ... C₀ p 3`, implying unavoidable corn
  waste below `(∑ i, h i) / C₀` harvest weeks (`model1Obj_waste_pos_of_weeks_lt_div`), nonempty
  Pareto sets across `feasibleSchedules L U` for Models 1–3
  (`exists_efficient_feasibleSchedule_model1`, `_model2`, `_model3`), and fixed-capacity Pareto
  slice equivalence for Scenario 2 (`isEfficient_scenario2Obj_slice_iff`).
- **6-step multi-model strategy, Remark 2 hypervolume bounds, and Remark 3 global pooling**:
  `poolTuningPops`, `strategyFront` (`PF_k`), `strategyMetaPop` (`P_{PF}`), `strategyMetaObjSet`,
  `strategyScaledObj`, `strategyRefPoint` (`![2, 2, 2, 2]`), and `strategyHypervolume` (`v_k`)
  formalize Steps 2–5 of Section 3.2.1 over candidate populations `pops : Fin 3 → Finset U` and
  `J : U → Fin 4 → ℝ` (including explicit specialization to `model1Obj`). Min–max scaling maps
  `strategyMetaPop` into `[0, 1]^4` while preserving componentwise order and Pareto efficiency on
  every `PF_k` (`isEfficient_strategyFront_scaled_iff`), yields sharp `[1, 16]` hypervolume bounds
  (`strategyHypervolume_mem_Icc`), preserves weak dominance across models
  (`strategyHypervolume_le_of_forall_exists_le`), and is bounded above by the global pooled Pareto
  front `globalPooledFront` (`strategyHypervolume_le_globalPooledFront`).
- **Step 6 TOPSIS selection**:
  `scenario1Weights` (`fun _ ↦ 1`) and `strategyTopsisScore` select a maximizer on `PF_{k*}` that
  is globally Pareto-efficient on `pops kStar` (`exists_isMaxOn_and_isEfficient_strategyTopsis`),
  invariant under uniform positive weights (`strategyTopsisScore_const_weight_pos`) and positive
  per-criterion unit rescaling (`strategyTopsisScore_scale_pos`).
- **Table 3 tuning grids and Table 5 cross-team Pareto comparisons**:
  `table3Model1GridCount` (`81`), `table3PenaltyGridCount` (`243`), `table3Site0PopSizes`
  (`![1376, 2752, 4128]`), `table3Site1PopSizes` (`![1196, 2392, 3588]`), `CompTeam`,
  `table5Scen1Site0`, `table5Scen1Site1`, `table5Scen2Site0Cui`, and `table5Scen2Site0Sajid`
  establish mutual Pareto non-dominance in Scenario 1 Site 0, strong dominance of `cuiEtAl` over
  `wang` and Pareto front `{.cuiEtAl, .sajidEtAl}` in Scenario 1 Site 1, Pareto incomparability in
  Scenario 2 Site 0, absence of uniform cross-site dominance, and `cuiEtAl`'s strict minimum on the
  harvest-week count `f₁₃` across every reported scenario and site.

## Main declarations

- `Papers.arxiv_2503_20517.model1Obj`, `Papers.arxiv_2503_20517.model2Obj`,
  `Papers.arxiv_2503_20517.model3Obj`, `Papers.arxiv_2503_20517.scenario2Obj`,
  `Papers.arxiv_2503_20517.sum_yield_le_cap_mul_weeks_add_waste_of_feasible`,
  `Papers.arxiv_2503_20517.model1Obj_waste_pos_of_weeks_lt_div`,
  `Papers.arxiv_2503_20517.div_le_model1Obj_weeks_of_waste_eq_zero`,
  `Papers.arxiv_2503_20517.exists_efficient_feasibleSchedule_model1`,
  `Papers.arxiv_2503_20517.exists_efficient_feasibleSchedule_model2`,
  `Papers.arxiv_2503_20517.exists_efficient_feasibleSchedule_model3`,
  `Papers.arxiv_2503_20517.isEfficient_scenario2Obj_slice_iff`.
- `Papers.arxiv_2503_20517.poolTuningPops`, `Papers.arxiv_2503_20517.strategyFront`,
  `Papers.arxiv_2503_20517.strategyMetaPop`, `Papers.arxiv_2503_20517.strategyMetaObjSet`,
  `Papers.arxiv_2503_20517.strategyScaledObj`, `Papers.arxiv_2503_20517.strategyRefPoint`,
  `Papers.arxiv_2503_20517.strategyHypervolume`, `Papers.arxiv_2503_20517.globalPooledFront`,
  `Papers.arxiv_2503_20517.strategyScaledObj_mem_unitBox`,
  `Papers.arxiv_2503_20517.strategyScaledObj_le_iff`,
  `Papers.arxiv_2503_20517.strategyScaledObj_lt_iff`,
  `Papers.arxiv_2503_20517.isEfficient_strategyFront_scaled_iff`,
  `Papers.arxiv_2503_20517.strategyHypervolume_mem_Icc`,
  `Papers.arxiv_2503_20517.strategyHypervolume_le_of_forall_exists_le`,
  `Papers.arxiv_2503_20517.globalPooledFront_eq_paretoFinset_metaPop`,
  `Papers.arxiv_2503_20517.strategyHypervolume_le_globalPooledFront`.
- `Papers.arxiv_2503_20517.scenario1Weights`, `Papers.arxiv_2503_20517.strategyTopsisScore`,
  `Papers.arxiv_2503_20517.strategyTopsisScore_const_weight_pos`,
  `Papers.arxiv_2503_20517.strategyTopsisScore_scale_pos`,
  `Papers.arxiv_2503_20517.exists_isMaxOn_and_isEfficient_strategyTopsis`.
- `Papers.arxiv_2503_20517.table3Model1GridCount`,
  `Papers.arxiv_2503_20517.table3PenaltyGridCount`, `Papers.arxiv_2503_20517.table3Site0PopSizes`,
  `Papers.arxiv_2503_20517.table3Site1PopSizes`, `Papers.arxiv_2503_20517.CompTeam`,
  `Papers.arxiv_2503_20517.table5Scen1Site0`, `Papers.arxiv_2503_20517.table5Scen1Site1`,
  `Papers.arxiv_2503_20517.table5Scen2Site0Cui`, `Papers.arxiv_2503_20517.table5Scen2Site0Sajid`,
  `Papers.arxiv_2503_20517.isEfficient_table5Scen1Site0`,
  `Papers.arxiv_2503_20517.stronglyDominates_table5Scen1Site1_cui_wang`,
  `Papers.arxiv_2503_20517.incomparable_table5Scen1Site1_cui_sajid`,
  `Papers.arxiv_2503_20517.paretoFinset_table5Scen1Site1`,
  `Papers.arxiv_2503_20517.incomparable_table5Scen2Site0_cui_sajid`,
  `Papers.arxiv_2503_20517.table5_no_uniform_dominance_and_cui_strict_f13`.

## Source correspondence

Anchored to `article.tex` (`arXiv:2503.20517v1`):

- Section 2.2 (`\label{sec:problem}`, `\label{sec:model1}`–`\label{sec:model3}`, lines 200–239) and
  Section 3.3 (`\label{sec:scenario2_description}`, lines 415–418):
  `model1Obj`, `model1Obj_def`, `model2Obj`, `model2Obj_def`, `model3Obj`, `model3Obj_def`,
  `scenario2Obj`, `scenario2Obj_def`, `model1Obj_nonneg`, `model2Obj_nonneg`, `model3Obj_nonneg`,
  `scenario2Obj_nonneg`, `scenario2Obj_castSucc`,
  `sum_yield_le_cap_mul_weeks_add_waste_of_feasible`, `model1Obj_waste_pos_of_weeks_lt_div`,
  `div_le_model1Obj_weeks_of_waste_eq_zero`, `exists_efficient_feasibleSchedule_model1`,
  `exists_efficient_feasibleSchedule_model2`, `exists_efficient_feasibleSchedule_model3`,
  `isEfficient_scenario2Obj_slice_iff`.
- Section 3.2.1 (`\label{sec:strategy}`, lines 314–347): `poolTuningPops`, `poolTuningPops_def`,
  `mem_poolTuningPops_iff`, `strategyFront`, `strategyFront_def`, `mem_strategyFront_iff`,
  `strategyFront_subset`, `strategyFront_nonempty_iff`, `strategyMetaPop`, `strategyMetaPop_def`,
  `mem_strategyMetaPop_iff`, `strategyFront_subset_strategyMetaPop`, `strategyMetaPop_nonempty_iff`,
  `strategyMetaObjSet`, `strategyMetaObjSet_def`, `mem_strategyMetaObjSet_iff`,
  `strategyScaledObj`, `strategyScaledObj_def`, `strategyScaledObj_mem_unitBox`,
  `strategyScaledObj_le_iff`, `strategyScaledObj_lt_iff`,
  `isEfficient_strategyFront_scaled_iff`, `strategyRefPoint`, `strategyRefPoint_def`,
  `strategyRefPoint_apply`, `strategyHypervolume`, `strategyHypervolume_def`,
  `strategyHypervolume_nonneg`, `strategyHypervolume_mem_Icc`,
  `strategyHypervolume_le_of_forall_exists_le`, `globalPooledFront`, `globalPooledFront_def`,
  `globalPooledFront_eq_paretoFinset_metaPop`, `globalPooledFront_subset_strategyMetaPop`,
  `strategyHypervolume_le_globalPooledFront`, `strategyHypervolume_model1Obj_mem_Icc`,
  `strategyHypervolume_model1Obj_le_globalPooledFront`.
- Section 3.2.1 Step 6 and Section 3.2.3 (`\label{sec:TOPSIS}`, lines 329, 385–406):
  `scenario1Weights`, `scenario1Weights_def`, `scenario1Weights_apply`, `scenario1Weights_pos`,
  `strategyTopsisScore`, `strategyTopsisScore_def`, `strategyTopsisScore_const_weight_pos`,
  `strategyTopsisScore_scale_pos`, `exists_isMaxOn_and_isEfficient_strategyTopsis`,
  `exists_isMaxOn_and_isEfficient_model1_topsis`.
- Section 3.2.2 and Table 3 (`\label{tab:tuning_pars}`, lines 350–379):
  `table3Model1GridCount`, `table3PenaltyGridCount`, `card_table3_model1_param_grid`,
  `card_table3_penalty_param_grid`, `table3Site0PopSizes`, `table3Site1PopSizes`,
  `table3Site0PopSizes_eq_mul`, `table3Site1PopSizes_eq_mul`, `table3Site0PopSizes_mod_four`,
  `table3Site1PopSizes_mod_four`.
- Section 5 and Table 5 (`\label{tab:res_comparison}`, lines 473–510):
  `CompTeam`, `instFintypeCompTeam`, `card_compTeam`, `table5Scen1Site0`, `table5Scen1Site1`,
  `table5Scen2Site0Cui`, `table5Scen2Site0Sajid`, `table5Scen2EstCap`,
  `isEfficient_table5Scen1Site0`, `stronglyDominates_table5Scen1Site1_cui_wang`,
  `incomparable_table5Scen1Site1_cui_sajid`, `paretoFinset_table5Scen1Site1`,
  `incomparable_table5Scen2Site0_cui_sajid`, `table5Scen2EstCap_strict_order`,
  `table5_no_uniform_dominance_and_cui_strict_f13`.
-/

@[expose] public section

namespace Papers.arxiv_2503_20517

/-! ### Schedule-Level Multi-Objective Criteria Maps and Conservation Laws -/

section ScheduleCriteria

variable {n D W : ℕ}

/-- Schedule-level Base Model 1 four-criterion objective vector evaluated on the weekly harvest
profile induced by planting schedule `p : Fin n → Fin D`. -/
noncomputable def model1Obj (h : Fin n → ℝ) (gHat : Fin D → ℝ) (gReq : Fin n → ℝ)
    (weekOfDay : Fin D → Fin W) (C₀ : ℝ) (p : Fin n → Fin D) : Fin 4 → ℝ :=
  model1Profile C₀ (weeklyHarvest h gHat gReq weekOfDay p)

/-- Definitional expansion of `model1Obj`. -/
theorem model1Obj_def (h : Fin n → ℝ) (gHat : Fin D → ℝ) (gReq : Fin n → ℝ)
    (weekOfDay : Fin D → Fin W) (C₀ : ℝ) (p : Fin n → Fin D) :
    model1Obj h gHat gReq weekOfDay C₀ p =
      model1Profile C₀ (weeklyHarvest h gHat gReq weekOfDay p) :=
  rfl

/-- Schedule-level First Penalty Model (Model 2) four-criterion objective vector evaluated on the
weekly harvest profile induced by planting schedule `p : Fin n → Fin D`. -/
noncomputable def model2Obj (h : Fin n → ℝ) (gHat : Fin D → ℝ) (gReq : Fin n → ℝ)
    (weekOfDay : Fin D → Fin W) (C₀ r : ℝ) (p : Fin n → Fin D) : Fin 4 → ℝ :=
  model2Profile C₀ r (weeklyHarvest h gHat gReq weekOfDay p)

/-- Definitional expansion of `model2Obj`. -/
theorem model2Obj_def (h : Fin n → ℝ) (gHat : Fin D → ℝ) (gReq : Fin n → ℝ)
    (weekOfDay : Fin D → Fin W) (C₀ r : ℝ) (p : Fin n → Fin D) :
    model2Obj h gHat gReq weekOfDay C₀ r p =
      model2Profile C₀ r (weeklyHarvest h gHat gReq weekOfDay p) :=
  rfl

/-- Schedule-level Second Penalty Model (Model 3) four-criterion objective vector evaluated on the
weekly harvest profile induced by planting schedule `p : Fin n → Fin D`. -/
noncomputable def model3Obj (h : Fin n → ℝ) (gHat : Fin D → ℝ) (gReq : Fin n → ℝ)
    (weekOfDay : Fin D → Fin W) (C₀ r : ℝ) (p : Fin n → Fin D) : Fin 4 → ℝ :=
  model3Profile C₀ r (weeklyHarvest h gHat gReq weekOfDay p)

/-- Definitional expansion of `model3Obj`. -/
theorem model3Obj_def (h : Fin n → ℝ) (gHat : Fin D → ℝ) (gReq : Fin n → ℝ)
    (weekOfDay : Fin D → Fin W) (C₀ r : ℝ) (p : Fin n → Fin D) :
    model3Obj h gHat gReq weekOfDay C₀ r p =
      model3Profile C₀ r (weeklyHarvest h gHat gReq weekOfDay p) :=
  rfl

/-- Schedule-level Scenario 2 five-criterion objective vector evaluated on a joint schedule and
capacity decision `q : (Fin n → Fin D) × ℝ`. -/
noncomputable def scenario2Obj (h : Fin n → ℝ) (gHat : Fin D → ℝ) (gReq : Fin n → ℝ)
    (weekOfDay : Fin D → Fin W) (q : (Fin n → Fin D) × ℝ) : Fin 5 → ℝ :=
  scenario2Profile (weeklyHarvest h gHat gReq weekOfDay q.1) q.2

/-- Definitional expansion of `scenario2Obj`. -/
theorem scenario2Obj_def (h : Fin n → ℝ) (gHat : Fin D → ℝ) (gReq : Fin n → ℝ)
    (weekOfDay : Fin D → Fin W) (q : (Fin n → Fin D) × ℝ) :
    scenario2Obj h gHat gReq weekOfDay q =
      scenario2Profile (weeklyHarvest h gHat gReq weekOfDay q.1) q.2 :=
  rfl

/-- All four coordinates of `model1Obj` are nonnegative. -/
theorem model1Obj_nonneg (h : Fin n → ℝ) (gHat : Fin D → ℝ) (gReq : Fin n → ℝ)
    (weekOfDay : Fin D → Fin W) (C₀ : ℝ) (p : Fin n → Fin D) (i : Fin 4) :
    0 ≤ model1Obj h gHat gReq weekOfDay C₀ p i :=
  model1Profile_nonneg C₀ _ i

/-- All four coordinates of `model2Obj` are nonnegative. -/
theorem model2Obj_nonneg (h : Fin n → ℝ) (gHat : Fin D → ℝ) (gReq : Fin n → ℝ)
    (weekOfDay : Fin D → Fin W) (C₀ r : ℝ) (p : Fin n → Fin D) (i : Fin 4) :
    0 ≤ model2Obj h gHat gReq weekOfDay C₀ r p i :=
  model2Profile_nonneg C₀ r _ i

/-- All four coordinates of `model3Obj` are nonnegative. -/
theorem model3Obj_nonneg (h : Fin n → ℝ) (gHat : Fin D → ℝ) (gReq : Fin n → ℝ)
    (weekOfDay : Fin D → Fin W) (C₀ r : ℝ) (p : Fin n → Fin D) (i : Fin 4) :
    0 ≤ model3Obj h gHat gReq weekOfDay C₀ r p i :=
  model3Profile_nonneg C₀ r _ i

/-- When `0 ≤ cHat`, all five coordinates of `scenario2Obj` at `(p, cHat)` are nonnegative. -/
theorem scenario2Obj_nonneg (h : Fin n → ℝ) (gHat : Fin D → ℝ) (gReq : Fin n → ℝ)
    (weekOfDay : Fin D → Fin W) (p : Fin n → Fin D) {cHat : ℝ} (hc : 0 ≤ cHat) (i : Fin 5) :
    0 ≤ scenario2Obj h gHat gReq weekOfDay (p, cHat) i :=
  scenario2Profile_nonneg hc _ i

/-- The first four coordinates of `scenario2Obj ... (p, C₀)` equal `model1Obj ... C₀ p`. -/
@[simp, grind =]
theorem scenario2Obj_castSucc (h : Fin n → ℝ) (gHat : Fin D → ℝ) (gReq : Fin n → ℝ)
    (weekOfDay : Fin D → Fin W) (p : Fin n → Fin D) (C₀ : ℝ) (i : Fin 4) :
    scenario2Obj h gHat gReq weekOfDay (p, C₀) i.castSucc =
      model1Obj h gHat gReq weekOfDay C₀ p i :=
  scenario2Profile_castSucc _ C₀ i

/-- Last coordinate of `scenario2Obj ... (p, C₀)` equals the capacity `C₀`. -/
@[simp, grind =]
theorem scenario2Obj_four (h : Fin n → ℝ) (gHat : Fin D → ℝ) (gReq : Fin n → ℝ)
    (weekOfDay : Fin D → Fin W) (p : Fin n → Fin D) (C₀ : ℝ) :
    scenario2Obj h gHat gReq weekOfDay (p, C₀) 4 = C₀ :=
  scenario2Profile_four _ C₀

/-- Schedule-level seasonal harvest capacity-weeks-waste inequality: for any feasible planting
schedule `p` under nonnegative yields `h`, nonnegative daily GDUs `gHat`, nonnegative capacity `C₀`,
and window-upper harvest readiness `hU`, total seasonal harvest satisfies
`∑ i, h i ≤ C₀ * f₁₃(p) + f₁₄(p)`. -/
theorem sum_yield_le_cap_mul_weeks_add_waste_of_feasible {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i)
    {gHat : Fin D → ℝ} (hg : ∀ k, 0 ≤ gHat k) {gReq : Fin n → ℝ} (weekOfDay : Fin D → Fin W)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {L U p : Fin n → Fin D} (hp : IsPlantingFeasible L U p)
    (hU : ∀ i, (harvestDay gHat (gReq i) (U i)).isSome) :
    (∑ i : Fin n, h i) ≤
      C₀ * model1Obj h gHat gReq weekOfDay C₀ p 2 +
        model1Obj h gHat gReq weekOfDay C₀ p 3 := by
  simp only [model1Obj_def]
  rw [← sum_weeklyHarvest_eq_sum_of_feasible h hg weekOfDay hp hU]
  exact sum_le_cap_mul_weeks_add_waste hC₀ fun j ↦ weeklyHarvest_nonneg hh gHat gReq weekOfDay p j

/-- Unavoidable schedule-level corn waste below `(∑ i, h i) / C₀` harvest weeks (`0 < C₀`):
any feasible schedule with `model1Obj ... C₀ p 2 < (∑ i, h i) / C₀` incurs strictly positive waste
`0 < model1Obj ... C₀ p 3`. -/
theorem model1Obj_waste_pos_of_weeks_lt_div {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i)
    {gHat : Fin D → ℝ} (hg : ∀ k, 0 ≤ gHat k) {gReq : Fin n → ℝ} (weekOfDay : Fin D → Fin W)
    {C₀ : ℝ} (hC₀ : 0 < C₀) {L U p : Fin n → Fin D} (hp : IsPlantingFeasible L U p)
    (hU : ∀ i, (harvestDay gHat (gReq i) (U i)).isSome)
    (hlt : model1Obj h gHat gReq weekOfDay C₀ p 2 < (∑ i : Fin n, h i) / C₀) :
    0 < model1Obj h gHat gReq weekOfDay C₀ p 3 := by
  rw [model1Obj_def, ← sum_weeklyHarvest_eq_sum_of_feasible h hg weekOfDay hp hU] at hlt
  exact waste_pos_of_weeks_lt_div hC₀ (fun j ↦ weeklyHarvest_nonneg hh gHat gReq weekOfDay p j) hlt

/-- Zero-waste schedule-level active-week lower bound (`0 < C₀`): any feasible schedule with zero
corn waste (`model1Obj ... C₀ p 3 = 0`) uses at least `(∑ i, h i) / C₀` active harvest weeks. -/
theorem div_le_model1Obj_weeks_of_waste_eq_zero {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i)
    {gHat : Fin D → ℝ} (hg : ∀ k, 0 ≤ gHat k) {gReq : Fin n → ℝ} (weekOfDay : Fin D → Fin W)
    {C₀ : ℝ} (hC₀ : 0 < C₀) {L U p : Fin n → Fin D} (hp : IsPlantingFeasible L U p)
    (hU : ∀ i, (harvestDay gHat (gReq i) (U i)).isSome)
    (hwaste : model1Obj h gHat gReq weekOfDay C₀ p 3 = 0) :
    (∑ i : Fin n, h i) / C₀ ≤ model1Obj h gHat gReq weekOfDay C₀ p 2 := by
  rw [model1Obj_def, ← sum_weeklyHarvest_eq_sum_of_feasible h hg weekOfDay hp hU]
  exact div_le_weeks_of_waste_eq_zero hC₀
    (fun j ↦ weeklyHarvest_nonneg hh gHat gReq weekOfDay p j) hwaste

/-- Existence of a Pareto-efficient feasible planting schedule for Model 1 whenever all planting
windows are nonempty (`∀ i, L i ≤ U i`). -/
theorem exists_efficient_feasibleSchedule_model1 (h : Fin n → ℝ) (gHat : Fin D → ℝ)
    (gReq : Fin n → ℝ) (weekOfDay : Fin D → Fin W) (C₀ : ℝ) {L U : Fin n → Fin D}
    (hLU : ∀ i, L i ≤ U i) :
    (Multiobjective.paretoFinset (feasibleSchedules L U)
      (model1Obj h gHat gReq weekOfDay C₀)).Nonempty :=
  Multiobjective.paretoFinset_nonempty_iff.mpr (feasibleSchedules_nonempty_iff.mpr hLU)

/-- Existence of a Pareto-efficient feasible planting schedule for Model 2 whenever all planting
windows are nonempty (`∀ i, L i ≤ U i`). -/
theorem exists_efficient_feasibleSchedule_model2 (h : Fin n → ℝ) (gHat : Fin D → ℝ)
    (gReq : Fin n → ℝ) (weekOfDay : Fin D → Fin W) (C₀ r : ℝ) {L U : Fin n → Fin D}
    (hLU : ∀ i, L i ≤ U i) :
    (Multiobjective.paretoFinset (feasibleSchedules L U)
      (model2Obj h gHat gReq weekOfDay C₀ r)).Nonempty :=
  Multiobjective.paretoFinset_nonempty_iff.mpr (feasibleSchedules_nonempty_iff.mpr hLU)

/-- Existence of a Pareto-efficient feasible planting schedule for Model 3 whenever all planting
windows are nonempty (`∀ i, L i ≤ U i`). -/
theorem exists_efficient_feasibleSchedule_model3 (h : Fin n → ℝ) (gHat : Fin D → ℝ)
    (gReq : Fin n → ℝ) (weekOfDay : Fin D → Fin W) (C₀ r : ℝ) {L U : Fin n → Fin D}
    (hLU : ∀ i, L i ≤ U i) :
    (Multiobjective.paretoFinset (feasibleSchedules L U)
      (model3Obj h gHat gReq weekOfDay C₀ r)).Nonempty :=
  Multiobjective.paretoFinset_nonempty_iff.mpr (feasibleSchedules_nonempty_iff.mpr hLU)

/-- Fixed-capacity slice characterization for Scenario 2: on any fixed capacity slice `cHat = C₀`,
`(pStar, C₀)` is Pareto efficient for `scenario2Obj` over `(fun p ↦ (p, C₀)) '' S` if and only if
`pStar` is Pareto efficient for `model1Obj ... C₀` over `S`. -/
theorem isEfficient_scenario2Obj_slice_iff (h : Fin n → ℝ) (gHat : Fin D → ℝ) (gReq : Fin n → ℝ)
    (weekOfDay : Fin D → Fin W) (S : Set (Fin n → Fin D)) (C₀ : ℝ) (pStar : Fin n → Fin D) :
    Multiobjective.IsEfficient ((fun p ↦ (p, C₀)) '' S)
        (scenario2Obj h gHat gReq weekOfDay) (pStar, C₀) ↔
      Multiobjective.IsEfficient S (model1Obj h gHat gReq weekOfDay C₀) pStar := by
  simp only [Multiobjective.isEfficient_iff, Set.mem_image, Prod.mk.injEq, and_true,
    exists_eq_right, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine and_congr_right fun _ ↦ forall₂_congr fun p _ ↦ ?_
  rw [scenario2Obj_def, scenario2Obj_def, scenario2Profile_lt_iff, model1Obj_def, model1Obj_def]
  simp only [lt_irrefl, and_false, or_false, le_rfl, and_true]

end ScheduleCriteria

/-! ### Section 3.2.1 6-Step Multi-Model Strategy and TOPSIS Selection -/

section SixStepStrategy

variable {U : Type*}

/-- Step 2 pooling across tuning runs `runs k : α k → Finset U` for optimization model `k : Fin 3`,
forming `P_k = ⋃_ℓ POP_{k,ℓ}`. -/
def poolTuningPops [DecidableEq U] {α : Fin 3 → Type*} [∀ k, Fintype (α k)]
    (runs : ∀ k, α k → Finset U) (k : Fin 3) : Finset U :=
  Finset.univ.biUnion (runs k)

/-- Definitional expansion of `poolTuningPops`. -/
theorem poolTuningPops_def [DecidableEq U] {α : Fin 3 → Type*} [∀ k, Fintype (α k)]
    (runs : ∀ k, α k → Finset U) (k : Fin 3) :
    poolTuningPops runs k = Finset.univ.biUnion (runs k) :=
  rfl

@[simp, grind =]
theorem mem_poolTuningPops_iff [DecidableEq U] {α : Fin 3 → Type*} [∀ k, Fintype (α k)]
    {runs : ∀ k, α k → Finset U} {k : Fin 3} {u : U} :
    u ∈ poolTuningPops runs k ↔ ∃ ℓ, u ∈ runs k ℓ := by
  simp [poolTuningPops_def]

/-- Step 3 per-model Pareto front `PF_k = paretoFinset (pops k) J` evaluated in the four-criterion
Model 1 objective space `J : U → Fin 4 → ℝ`. -/
noncomputable def strategyFront (J : U → Fin 4 → ℝ) (pops : Fin 3 → Finset U) (k : Fin 3) :
    Finset U :=
  Multiobjective.paretoFinset (pops k) J

/-- Definitional expansion of `strategyFront`. -/
theorem strategyFront_def (J : U → Fin 4 → ℝ) (pops : Fin 3 → Finset U) (k : Fin 3) :
    strategyFront J pops k = Multiobjective.paretoFinset (pops k) J :=
  rfl

@[simp, grind =]
theorem mem_strategyFront_iff {J : U → Fin 4 → ℝ} {pops : Fin 3 → Finset U} {k : Fin 3} {u : U} :
    u ∈ strategyFront J pops k ↔ Multiobjective.IsEfficient (pops k : Set U) J u :=
  Multiobjective.mem_paretoFinset_iff

/-- Every member of `strategyFront J pops k` belongs to `pops k`. -/
theorem strategyFront_subset (J : U → Fin 4 → ℝ) (pops : Fin 3 → Finset U) (k : Fin 3) :
    strategyFront J pops k ⊆ pops k :=
  Multiobjective.paretoFinset_subset (pops k) J

@[simp, grind =]
theorem strategyFront_nonempty_iff {J : U → Fin 4 → ℝ} {pops : Fin 3 → Finset U} {k : Fin 3} :
    (strategyFront J pops k).Nonempty ↔ (pops k).Nonempty :=
  Multiobjective.paretoFinset_nonempty_iff

/-- Step 3 meta-population `P_{PF} = ⋃_{k : Fin 3} PF_k` pooling the three per-model Pareto
fronts. -/
noncomputable def strategyMetaPop [DecidableEq U] (J : U → Fin 4 → ℝ) (pops : Fin 3 → Finset U) :
    Finset U :=
  Finset.univ.biUnion (strategyFront J pops)

/-- Definitional expansion of `strategyMetaPop`. -/
theorem strategyMetaPop_def [DecidableEq U] (J : U → Fin 4 → ℝ) (pops : Fin 3 → Finset U) :
    strategyMetaPop J pops = Finset.univ.biUnion (strategyFront J pops) :=
  rfl

@[simp, grind =]
theorem mem_strategyMetaPop_iff [DecidableEq U] {J : U → Fin 4 → ℝ} {pops : Fin 3 → Finset U}
    {u : U} :
    u ∈ strategyMetaPop J pops ↔ ∃ k : Fin 3, u ∈ strategyFront J pops k := by
  simp [strategyMetaPop_def]

/-- Each per-model Pareto front `strategyFront J pops k` is contained in `strategyMetaPop J pops`.
-/
theorem strategyFront_subset_strategyMetaPop [DecidableEq U] (J : U → Fin 4 → ℝ)
    (pops : Fin 3 → Finset U) (k : Fin 3) :
    strategyFront J pops k ⊆ strategyMetaPop J pops :=
  fun _ hu ↦ mem_strategyMetaPop_iff.mpr ⟨k, hu⟩

@[simp, grind =]
theorem strategyMetaPop_nonempty_iff [DecidableEq U] {J : U → Fin 4 → ℝ}
    {pops : Fin 3 → Finset U} :
    (strategyMetaPop J pops).Nonempty ↔ ∃ k : Fin 3, (pops k).Nonempty := by
  rw [strategyMetaPop_def, Finset.biUnion_nonempty]
  simp only [Finset.mem_univ, true_and, strategyFront_nonempty_iff]

/-- Objective-space image `J(P_{PF})` of the meta-population `strategyMetaPop J pops`, providing the
coordinatewise min–max normalization bounds `(F^{min}_{1o}, F^{max}_{1o})` for Step 4. -/
noncomputable def strategyMetaObjSet [DecidableEq U] (J : U → Fin 4 → ℝ)
    (pops : Fin 3 → Finset U) : Finset (Fin 4 → ℝ) :=
  Multiobjective.objImageFinset (strategyMetaPop J pops) J

/-- Definitional expansion of `strategyMetaObjSet`. -/
theorem strategyMetaObjSet_def [DecidableEq U] (J : U → Fin 4 → ℝ) (pops : Fin 3 → Finset U) :
    strategyMetaObjSet J pops = Multiobjective.objImageFinset (strategyMetaPop J pops) J :=
  rfl

@[simp, grind =]
theorem mem_strategyMetaObjSet_iff [DecidableEq U] {J : U → Fin 4 → ℝ} {pops : Fin 3 → Finset U}
    {y : Fin 4 → ℝ} :
    y ∈ strategyMetaObjSet J pops ↔ ∃ u ∈ strategyMetaPop J pops, J u = y :=
  Multiobjective.mem_objImageFinset_iff

/-- Step 4 min–max scaled objective map `f_1^{sca}(u) ∈ [0, 1]^4` normalized relative to
`strategyMetaObjSet J pops`. -/
noncomputable def strategyScaledObj [DecidableEq U] (J : U → Fin 4 → ℝ)
    (pops : Fin 3 → Finset U) (hMeta : (strategyMetaPop J pops).Nonempty) (u : U) :
    Fin 4 → ℝ :=
  Multiobjective.minMaxScale (strategyMetaObjSet J pops)
    (Multiobjective.objImageFinset_nonempty_iff.mpr hMeta) (J u)

/-- Definitional expansion of `strategyScaledObj`. -/
theorem strategyScaledObj_def [DecidableEq U] (J : U → Fin 4 → ℝ) (pops : Fin 3 → Finset U)
    (hMeta : (strategyMetaPop J pops).Nonempty) (u : U) :
    strategyScaledObj J pops hMeta u =
      Multiobjective.minMaxScale (strategyMetaObjSet J pops)
        (Multiobjective.objImageFinset_nonempty_iff.mpr hMeta) (J u) :=
  rfl

/-- Step 4 unit-box containment: every candidate `u ∈ strategyMetaPop J pops` has scaled objective
coordinates in `[0, 1]`. -/
theorem strategyScaledObj_mem_unitBox [DecidableEq U] {J : U → Fin 4 → ℝ}
    {pops : Fin 3 → Finset U} (hMeta : (strategyMetaPop J pops).Nonempty)
    {u : U} (hu : u ∈ strategyMetaPop J pops) (o : Fin 4) :
    strategyScaledObj J pops hMeta u o ∈ Set.Icc (0 : ℝ) 1 := by
  have hy : J u ∈ strategyMetaObjSet J pops := mem_strategyMetaObjSet_iff.mpr ⟨u, hu, rfl⟩
  rw [strategyScaledObj_def]
  exact ⟨Multiobjective.minMaxScale_nonneg _ hy o, Multiobjective.minMaxScale_le_one _ hy o⟩

/-- Step 4 min–max scaling unconditionally preserves componentwise `≤` order across `P_{PF}`. -/
theorem strategyScaledObj_le_iff [DecidableEq U] {J : U → Fin 4 → ℝ} {pops : Fin 3 → Finset U}
    (hMeta : (strategyMetaPop J pops).Nonempty) {u₁ u₂ : U}
    (hu₁ : u₁ ∈ strategyMetaPop J pops) (hu₂ : u₂ ∈ strategyMetaPop J pops) :
    strategyScaledObj J pops hMeta u₁ ≤ strategyScaledObj J pops hMeta u₂ ↔ J u₁ ≤ J u₂ := by
  rw [strategyScaledObj_def, strategyScaledObj_def]
  exact Multiobjective.minMaxScale_le_iff _
    (mem_strategyMetaObjSet_iff.mpr ⟨u₁, hu₁, rfl⟩)
    (mem_strategyMetaObjSet_iff.mpr ⟨u₂, hu₂, rfl⟩)

/-- Step 4 min–max scaling unconditionally preserves strict Pareto dominance `<` across `P_{PF}`. -/
theorem strategyScaledObj_lt_iff [DecidableEq U] {J : U → Fin 4 → ℝ} {pops : Fin 3 → Finset U}
    (hMeta : (strategyMetaPop J pops).Nonempty) {u₁ u₂ : U}
    (hu₁ : u₁ ∈ strategyMetaPop J pops) (hu₂ : u₂ ∈ strategyMetaPop J pops) :
    strategyScaledObj J pops hMeta u₁ < strategyScaledObj J pops hMeta u₂ ↔ J u₁ < J u₂ := by
  rw [strategyScaledObj_def, strategyScaledObj_def]
  exact Multiobjective.minMaxScale_lt_iff _
    (mem_strategyMetaObjSet_iff.mpr ⟨u₁, hu₁, rfl⟩)
    (mem_strategyMetaObjSet_iff.mpr ⟨u₂, hu₂, rfl⟩)

/-- Pareto-efficiency invariance after Step 4 scaling: every member of `PF_k` remains Pareto
efficient on `PF_k` under `strategyScaledObj`, and conversely. -/
theorem isEfficient_strategyFront_scaled_iff [DecidableEq U] {J : U → Fin 4 → ℝ}
    {pops : Fin 3 → Finset U} (hMeta : (strategyMetaPop J pops).Nonempty) (k : Fin 3) (u : U) :
    Multiobjective.IsEfficient (strategyFront J pops k : Set U)
        (strategyScaledObj J pops hMeta) u ↔ u ∈ strategyFront J pops k := by
  have hmem : ∀ v ∈ (strategyFront J pops k : Set U), J v ∈ strategyMetaObjSet J pops :=
    fun v hv ↦ mem_strategyMetaObjSet_iff.mpr
      ⟨v, strategyFront_subset_strategyMetaPop J pops k hv, rfl⟩
  have hscaled : Multiobjective.IsEfficient (strategyFront J pops k : Set U)
      (strategyScaledObj J pops hMeta) u ↔
      Multiobjective.IsEfficient (strategyFront J pops k : Set U) J u :=
    Multiobjective.isEfficient_minMaxScale_iff
      (Multiobjective.objImageFinset_nonempty_iff.mpr hMeta) hmem
  rw [hscaled, ← Multiobjective.mem_paretoFinset_iff]
  nth_rw 1 [strategyFront_def]
  rw [Multiobjective.paretoFinset_idem, ← strategyFront_def]

/-- Step 5 / Remark 2 4D hypervolume reference point `ref = [2, 2, 2, 2]`. -/
def strategyRefPoint : Fin 4 → ℝ := fun _ ↦ 2

/-- Definitional expansion of `strategyRefPoint`. -/
theorem strategyRefPoint_def : strategyRefPoint = fun _ : Fin 4 ↦ (2 : ℝ) :=
  rfl

@[simp, grind =]
theorem strategyRefPoint_apply (o : Fin 4) : strategyRefPoint o = 2 :=
  rfl

/-- Step 5 hypervolume indicator `v_k` of model `k`'s min–max scaled Pareto front `PF_k` with
respect to reference point `[2, 2, 2, 2]`. -/
noncomputable def strategyHypervolume [DecidableEq U] (J : U → Fin 4 → ℝ)
    (pops : Fin 3 → Finset U) (hMeta : (strategyMetaPop J pops).Nonempty) (k : Fin 3) : ℝ :=
  Multiobjective.hypervolume
    (Multiobjective.objImageFinset (strategyFront J pops k) (strategyScaledObj J pops hMeta))
    strategyRefPoint

/-- Definitional expansion of `strategyHypervolume`. -/
theorem strategyHypervolume_def [DecidableEq U] (J : U → Fin 4 → ℝ) (pops : Fin 3 → Finset U)
    (hMeta : (strategyMetaPop J pops).Nonempty) (k : Fin 3) :
    strategyHypervolume J pops hMeta k =
      Multiobjective.hypervolume
        (Multiobjective.objImageFinset (strategyFront J pops k) (strategyScaledObj J pops hMeta))
        strategyRefPoint :=
  rfl

/-- Nonnegativity of `strategyHypervolume`. -/
theorem strategyHypervolume_nonneg [DecidableEq U] (J : U → Fin 4 → ℝ) (pops : Fin 3 → Finset U)
    (hMeta : (strategyMetaPop J pops).Nonempty) (k : Fin 3) :
    0 ≤ strategyHypervolume J pops hMeta k :=
  Multiobjective.hypervolume_nonneg _ _

private lemma objImageFinset_strategyScaledObj_eq [DecidableEq U] (J : U → Fin 4 → ℝ)
    (pops : Fin 3 → Finset U) (hMeta : (strategyMetaPop J pops).Nonempty) (S : Finset U) :
    Multiobjective.objImageFinset S (strategyScaledObj J pops hMeta) =
      Multiobjective.objImageFinset (Multiobjective.objImageFinset S J)
        (Multiobjective.minMaxScale (strategyMetaObjSet J pops)
          (Multiobjective.objImageFinset_nonempty_iff.mpr hMeta)) := by
  ext w
  simp only [Multiobjective.mem_objImageFinset_iff, strategyScaledObj_def]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨J u, ⟨u, hu, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, rfl⟩

/-- Sharp `[1, 16]` 4D hypervolume enclosure for Step 5: whenever `pops k` is nonempty,
`strategyHypervolume J pops hMeta k ∈ Set.Icc 1 16` (`(2 - 1)^4 = 1`, `2^4 = 16`). -/
theorem strategyHypervolume_mem_Icc [DecidableEq U] {J : U → Fin 4 → ℝ}
    {pops : Fin 3 → Finset U} (hMeta : (strategyMetaPop J pops).Nonempty) {k : Fin 3}
    (hk : (pops k).Nonempty) :
    strategyHypervolume J pops hMeta k ∈ Set.Icc (1 : ℝ) 16 := by
  rw [strategyHypervolume_def, objImageFinset_strategyScaledObj_eq]
  have hsub : Multiobjective.objImageFinset (strategyFront J pops k) J ⊆
      strategyMetaObjSet J pops := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Multiobjective.mem_objImageFinset_iff.mp hy
    exact mem_strategyMetaObjSet_iff.mpr ⟨u, strategyFront_subset_strategyMetaPop J pops k hu, rfl⟩
  have hne : (Multiobjective.objImageFinset (strategyFront J pops k) J).Nonempty :=
    Multiobjective.objImageFinset_nonempty_iff.mpr (strategyFront_nonempty_iff.mpr hk)
  have href : ∀ o : Fin 4, (1 : ℝ) ≤ strategyRefPoint o := fun _ ↦ by norm_num
  have hbox := Multiobjective.hypervolume_minMaxScale_mem_Icc
    (Multiobjective.objImageFinset_nonempty_iff.mpr hMeta) hsub hne href
  have hlo : (∏ o : Fin 4, (strategyRefPoint o - 1)) = 1 := by
    simp only [strategyRefPoint_apply]
    norm_num
  have hhi : (∏ o : Fin 4, strategyRefPoint o) = 16 := by
    simp only [strategyRefPoint_apply, Finset.prod_const, Finset.card_fin]
    norm_num
  rwa [hlo, hhi] at hbox

/-- Weak-dominance monotonicity of `strategyHypervolume` across optimization models: if every
candidate `u ∈ pops k₁` is weakly dominated in `J` by some `v ∈ pops k₂`, then
`v_{k₁} ≤ v_{k₂}`. -/
theorem strategyHypervolume_le_of_forall_exists_le [DecidableEq U] {J : U → Fin 4 → ℝ}
    {pops : Fin 3 → Finset U} (hMeta : (strategyMetaPop J pops).Nonempty) {k₁ k₂ : Fin 3}
    (hdom : ∀ u ∈ pops k₁, ∃ v ∈ pops k₂, J v ≤ J u) :
    strategyHypervolume J pops hMeta k₁ ≤ strategyHypervolume J pops hMeta k₂ := by
  rw [strategyHypervolume_def, strategyHypervolume_def]
  refine Multiobjective.hypervolume_le_of_forall_exists_le (fun y₁ hy₁ ↦ ?_) strategyRefPoint
  obtain ⟨u, hu, rfl⟩ := Multiobjective.mem_objImageFinset_iff.mp hy₁
  obtain ⟨v, hvP, hvJ⟩ := hdom u (strategyFront_subset J pops k₁ hu)
  obtain ⟨vStar, hvStar, hvStarJ⟩ := Multiobjective.exists_mem_paretoFinset_le (J := J) hvP
  have huMeta : u ∈ strategyMetaPop J pops := strategyFront_subset_strategyMetaPop J pops k₁ hu
  have hvMeta : vStar ∈ strategyMetaPop J pops :=
    strategyFront_subset_strategyMetaPop J pops k₂ hvStar
  refine ⟨strategyScaledObj J pops hMeta vStar,
    Multiobjective.mem_objImageFinset_iff.mpr ⟨vStar, hvStar, rfl⟩, ?_⟩
  exact (strategyScaledObj_le_iff hMeta hvMeta huMeta).mpr (hvStarJ.trans hvJ)

/-- Remark 3 global pooled Pareto front `paretoFinset (⋃_k pops k) J` obtained by pooling all
candidates across all three models before Pareto filtering. -/
noncomputable def globalPooledFront [DecidableEq U] (J : U → Fin 4 → ℝ)
    (pops : Fin 3 → Finset U) : Finset U :=
  Multiobjective.paretoFinset (Finset.univ.biUnion pops) J

/-- Definitional expansion of `globalPooledFront`. -/
theorem globalPooledFront_def [DecidableEq U] (J : U → Fin 4 → ℝ) (pops : Fin 3 → Finset U) :
    globalPooledFront J pops = Multiobjective.paretoFinset (Finset.univ.biUnion pops) J :=
  rfl

/-- Remark 3 divide-and-conquer identity: filtering all pooled populations equals filtering the
meta-population `strategyMetaPop J pops = ⋃_k PF_k`. -/
theorem globalPooledFront_eq_paretoFinset_metaPop [DecidableEq U] (J : U → Fin 4 → ℝ)
    (pops : Fin 3 → Finset U) :
    globalPooledFront J pops = Multiobjective.paretoFinset (strategyMetaPop J pops) J := by
  rw [globalPooledFront_def, strategyMetaPop_def]
  exact (Multiobjective.paretoFinset_biUnion_paretoFinset Finset.univ pops J).symm

/-- Every member of the Remark 3 global pooled front belongs to `strategyMetaPop J pops`. -/
theorem globalPooledFront_subset_strategyMetaPop [DecidableEq U] (J : U → Fin 4 → ℝ)
    (pops : Fin 3 → Finset U) :
    globalPooledFront J pops ⊆ strategyMetaPop J pops := by
  rw [globalPooledFront_eq_paretoFinset_metaPop]
  exact Multiobjective.paretoFinset_subset _ J

/-- Remark 3 hypervolume domination: for every `k : Fin 3`, `strategyHypervolume J pops hMeta k` is
bounded above by the hypervolume of `globalPooledFront J pops` under `strategyScaledObj`. -/
theorem strategyHypervolume_le_globalPooledFront [DecidableEq U] (J : U → Fin 4 → ℝ)
    (pops : Fin 3 → Finset U) (hMeta : (strategyMetaPop J pops).Nonempty) (k : Fin 3) :
    strategyHypervolume J pops hMeta k ≤
      Multiobjective.hypervolume
        (Multiobjective.objImageFinset (globalPooledFront J pops)
          (strategyScaledObj J pops hMeta))
        strategyRefPoint := by
  rw [strategyHypervolume_def]
  refine Multiobjective.hypervolume_le_of_forall_exists_le (fun y hy ↦ ?_) strategyRefPoint
  obtain ⟨u, hu, rfl⟩ := Multiobjective.mem_objImageFinset_iff.mp hy
  have huMeta : u ∈ strategyMetaPop J pops := strategyFront_subset_strategyMetaPop J pops k hu
  obtain ⟨uStar, huStar, hle⟩ := Multiobjective.exists_mem_paretoFinset_le (J := J) huMeta
  rw [← globalPooledFront_eq_paretoFinset_metaPop] at huStar
  exact ⟨strategyScaledObj J pops hMeta uStar,
    Multiobjective.mem_objImageFinset_iff.mpr ⟨uStar, huStar, rfl⟩,
    (strategyScaledObj_le_iff hMeta (globalPooledFront_subset_strategyMetaPop J pops huStar)
      huMeta).mpr hle⟩

/-- Specialized Step 5 `[1, 16]` hypervolume enclosure for Base Model 1 (`model1Obj`). -/
theorem strategyHypervolume_model1Obj_mem_Icc {n D W : ℕ} (h : Fin n → ℝ) (gHat : Fin D → ℝ)
    (gReq : Fin n → ℝ) (weekOfDay : Fin D → Fin W) (C₀ : ℝ)
    (pops : Fin 3 → Finset (Fin n → Fin D))
    (hMeta : (strategyMetaPop (model1Obj h gHat gReq weekOfDay C₀) pops).Nonempty)
    {k : Fin 3} (hk : (pops k).Nonempty) :
    strategyHypervolume (model1Obj h gHat gReq weekOfDay C₀) pops hMeta k ∈ Set.Icc (1 : ℝ) 16 :=
  strategyHypervolume_mem_Icc hMeta hk

/-- Specialized Remark 3 global-pooling hypervolume upper bound for Base Model 1 (`model1Obj`). -/
theorem strategyHypervolume_model1Obj_le_globalPooledFront {n D W : ℕ} (h : Fin n → ℝ)
    (gHat : Fin D → ℝ) (gReq : Fin n → ℝ) (weekOfDay : Fin D → Fin W) (C₀ : ℝ)
    (pops : Fin 3 → Finset (Fin n → Fin D))
    (hMeta : (strategyMetaPop (model1Obj h gHat gReq weekOfDay C₀) pops).Nonempty) (k : Fin 3) :
    strategyHypervolume (model1Obj h gHat gReq weekOfDay C₀) pops hMeta k ≤
      Multiobjective.hypervolume
        (Multiobjective.objImageFinset
          (globalPooledFront (model1Obj h gHat gReq weekOfDay C₀) pops)
          (strategyScaledObj (model1Obj h gHat gReq weekOfDay C₀) pops hMeta))
        strategyRefPoint :=
  strategyHypervolume_le_globalPooledFront _ pops hMeta k

/-! ### Step 6 TOPSIS Selection on the Chosen Pareto Front -/

/-- Scenario 1 equal criterion weight vector `fun _ : Fin 4 ↦ (1 : ℝ)`. -/
def scenario1Weights : Fin 4 → ℝ := fun _ ↦ 1

/-- Definitional expansion of `scenario1Weights`. -/
theorem scenario1Weights_def : scenario1Weights = fun _ : Fin 4 ↦ (1 : ℝ) :=
  rfl

@[simp, grind =]
theorem scenario1Weights_apply (o : Fin 4) : scenario1Weights o = 1 :=
  rfl

/-- Every coordinate of `scenario1Weights` is strictly positive. -/
theorem scenario1Weights_pos (o : Fin 4) : 0 < scenario1Weights o := by
  rw [scenario1Weights_apply]
  exact zero_lt_one

/-- Step 6 TOPSIS relative closeness score of `p : strategyFront J pops kStar` under uniform
weights `scenario1Weights` and Model 1 objective evaluation `J`. -/
noncomputable def strategyTopsisScore (J : U → Fin 4 → ℝ) (pops : Fin 3 → Finset U) (kStar : Fin 3)
    (hkStar : (pops kStar).Nonempty) (p : strategyFront J pops kStar) : ℝ :=
  Multiobjective.finsetTopsisScore (strategyFront J pops kStar)
    (strategyFront_nonempty_iff.mpr hkStar) J scenario1Weights p

/-- Definitional expansion of `strategyTopsisScore`. -/
theorem strategyTopsisScore_def (J : U → Fin 4 → ℝ) (pops : Fin 3 → Finset U) (kStar : Fin 3)
    (hkStar : (pops kStar).Nonempty) (p : strategyFront J pops kStar) :
    strategyTopsisScore J pops kStar hkStar p =
      Multiobjective.finsetTopsisScore (strategyFront J pops kStar)
        (strategyFront_nonempty_iff.mpr hkStar) J scenario1Weights p :=
  rfl

/-- Constant positive weight invariance for Step 6 TOPSIS: any constant weight vector `fun _ ↦ c`
with `0 < c` yields the exact same TOPSIS scores on `PF_{k*}` as `scenario1Weights`. -/
theorem strategyTopsisScore_const_weight_pos (J : U → Fin 4 → ℝ) (pops : Fin 3 → Finset U)
    (kStar : Fin 3) (hkStar : (pops kStar).Nonempty) {c : ℝ} (hc : 0 < c)
    (p : strategyFront J pops kStar) :
    Multiobjective.finsetTopsisScore (strategyFront J pops kStar)
        (strategyFront_nonempty_iff.mpr hkStar) J (fun _ ↦ c) p =
      strategyTopsisScore J pops kStar hkStar p := by
  rw [strategyTopsisScore_def, scenario1Weights_def]
  exact Multiobjective.finsetTopsisScore_const_weight_pos _ _ _ hc p

/-- Positive per-criterion unit-scale invariance for Step 6 TOPSIS: multiplying criterion `o` by
`s o > 0` leaves every candidate's TOPSIS closeness score on `PF_{k*}` unchanged. -/
theorem strategyTopsisScore_scale_pos (J : U → Fin 4 → ℝ) (pops : Fin 3 → Finset U)
    (kStar : Fin 3) (hkStar : (pops kStar).Nonempty) {s : Fin 4 → ℝ} (hs : ∀ o, 0 < s o)
    (p : strategyFront J pops kStar) :
    Multiobjective.finsetTopsisScore (strategyFront J pops kStar)
        (strategyFront_nonempty_iff.mpr hkStar) (fun u o ↦ s o * J u o) scenario1Weights p =
      strategyTopsisScore J pops kStar hkStar p :=
  Multiobjective.finsetTopsisScore_scale_pos _ _ _ hs p

/-- Step 6 TOPSIS selection existence and global efficiency on `pops kStar`: whenever `pops kStar`
is nonempty, there exists `pStar : strategyFront J pops kStar` maximizing `strategyTopsisScore` on
`PF_{k*}`, and `pStar.1` is Pareto efficient on the entire pooled population `(pops kStar : Set U)`.
-/
theorem exists_isMaxOn_and_isEfficient_strategyTopsis (J : U → Fin 4 → ℝ)
    (pops : Fin 3 → Finset U) (kStar : Fin 3) (hkStar : (pops kStar).Nonempty) :
    ∃ pStar : strategyFront J pops kStar,
      IsMaxOn (strategyTopsisScore J pops kStar hkStar) Set.univ pStar ∧
        Multiobjective.IsEfficient (pops kStar : Set U) J pStar.1 := by
  obtain ⟨pStar, hmax, _⟩ := Multiobjective.exists_isMaxOn_and_isEfficient_finsetTopsisScore
    (strategyFront_nonempty_iff.mpr hkStar) J scenario1Weights_pos
  exact ⟨pStar, hmax, mem_strategyFront_iff.mp pStar.2⟩

/-- Specialized Step 6 TOPSIS selection existence and global Model 1 Pareto efficiency over
planting schedules `Fin n → Fin D`. -/
theorem exists_isMaxOn_and_isEfficient_model1_topsis {n D W : ℕ} (h : Fin n → ℝ)
    (gHat : Fin D → ℝ) (gReq : Fin n → ℝ) (weekOfDay : Fin D → Fin W) (C₀ : ℝ)
    (pops : Fin 3 → Finset (Fin n → Fin D)) (kStar : Fin 3) (hkStar : (pops kStar).Nonempty) :
    ∃ pStar : strategyFront (model1Obj h gHat gReq weekOfDay C₀) pops kStar,
      IsMaxOn (strategyTopsisScore (model1Obj h gHat gReq weekOfDay C₀) pops kStar hkStar)
        Set.univ pStar ∧
      Multiobjective.IsEfficient (pops kStar : Set (Fin n → Fin D))
        (model1Obj h gHat gReq weekOfDay C₀) pStar.1 :=
  exists_isMaxOn_and_isEfficient_strategyTopsis _ pops kStar hkStar

end SixStepStrategy

/-! ### Section 3.2.2 Tuning Parameter Grid (Table 3) and Section 5 Comparison (Table 5) -/

section Tables3And5

/-- Number of tuning-parameter combinations explored for Model 1 (`|P₁| = 3^4 = 81`). -/
def table3Model1GridCount : ℕ := 81

/-- Definitional value of `table3Model1GridCount`. -/
theorem table3Model1GridCount_def : table3Model1GridCount = 81 :=
  rfl

/-- Number of tuning-parameter combinations explored for Penalty Models 2 and 3
(`|P₂| = |P₃| = 3^5 = 243`). -/
def table3PenaltyGridCount : ℕ := 243

/-- Definitional value of `table3PenaltyGridCount`. -/
theorem table3PenaltyGridCount_def : table3PenaltyGridCount = 243 :=
  rfl

/-- Exact cardinality `3^4 = 81` of the 4-hyperparameter 3-level tuning grid `Fin 4 → Fin 3` for
Model 1 (`P₁`). -/
theorem card_table3_model1_param_grid :
    Fintype.card (Fin 4 → Fin 3) = table3Model1GridCount := by
  simp [table3Model1GridCount_def]

/-- Exact cardinality `3^5 = 243` of the 5-hyperparameter 3-level tuning grid `Fin 5 → Fin 3` for
Penalty Models 2 and 3 (`P₂`, `P₃`). -/
theorem card_table3_penalty_param_grid :
    Fintype.card (Fin 5 → Fin 3) = table3PenaltyGridCount := by
  simp [table3PenaltyGridCount_def]

/-- Site 0 GA population sizes `![1376, 2752, 4128]` (`N, 2N, 3N` for `N = 1,376`) in Table 3. -/
def table3Site0PopSizes : Fin 3 → ℕ := ![1376, 2752, 4128]

/-- Definitional expansion of `table3Site0PopSizes`. -/
theorem table3Site0PopSizes_def : table3Site0PopSizes = ![1376, 2752, 4128] :=
  rfl

/-- Site 1 GA population sizes `![1196, 2392, 3588]` (`N, 2N, 3N` for `N = 1,196`) in Table 3. -/
def table3Site1PopSizes : Fin 3 → ℕ := ![1196, 2392, 3588]

/-- Definitional expansion of `table3Site1PopSizes`. -/
theorem table3Site1PopSizes_def : table3Site1PopSizes = ![1196, 2392, 3588] :=
  rfl

/-- Each Site 0 GA population size equals `(m + 1) * 1376`. -/
theorem table3Site0PopSizes_eq_mul (m : Fin 3) :
    table3Site0PopSizes m = (m.1 + 1) * 1376 := by
  fin_cases m <;> decide

/-- Each Site 1 GA population size equals `(m + 1) * 1196`. -/
theorem table3Site1PopSizes_eq_mul (m : Fin 3) :
    table3Site1PopSizes m = (m.1 + 1) * 1196 := by
  fin_cases m <;> decide

/-- All three Site 0 GA population sizes are exact multiples of `4` (supporting NSGA-II tournament
selection). -/
theorem table3Site0PopSizes_mod_four (m : Fin 3) : table3Site0PopSizes m % 4 = 0 := by
  fin_cases m <;> decide

/-- All three Site 1 GA population sizes are exact multiples of `4` (supporting NSGA-II tournament
selection). -/
theorem table3Site1PopSizes_mod_four (m : Fin 3) : table3Site1PopSizes m % 4 = 0 := by
  fin_cases m <;> decide

/-- The three competing 2021 Syngenta Crop Challenge teams compared in Table 5: Cui et al. (this
article), Wang, and Sajid et al. -/
inductive CompTeam
  /-- Cui et al. (`f₁(p*)`). -/
  | cuiEtAl
  /-- Wang (`lizhiwang`). -/
  | wang
  /-- Sajid et al. (`sajid2022optimizing`). -/
  | sajidEtAl
  deriving DecidableEq, Repr

/-- Finite enumeration of the three competing teams in Table 5. -/
instance instFintypeCompTeam : Fintype CompTeam where
  elems := {.cuiEtAl, .wang, .sajidEtAl}
  complete := fun t ↦ by cases t <;> simp

@[simp, grind =]
theorem card_compTeam : Fintype.card CompTeam = 3 :=
  rfl

/-- Reported `(f₁₁, f₁₂, f₁₃)` Scenario 1, Site 0 criterion triples in Table 5. -/
def table5Scen1Site0 : CompTeam → Fin 3 → ℝ
  | .cuiEtAl => ![53, 2537, 50]
  | .wang => ![57, 2471, 51]
  | .sajidEtAl => ![16.5, 2883, 51]

@[simp, grind =]
theorem table5Scen1Site0_cuiEtAl : table5Scen1Site0 .cuiEtAl = ![53, 2537, 50] :=
  rfl

@[simp, grind =]
theorem table5Scen1Site0_wang : table5Scen1Site0 .wang = ![57, 2471, 51] :=
  rfl

@[simp, grind =]
theorem table5Scen1Site0_sajidEtAl : table5Scen1Site0 .sajidEtAl = ![16.5, 2883, 51] :=
  rfl

/-- Reported `(f₁₁, f₁₂, f₁₃)` Scenario 1, Site 1 criterion triples in Table 5. -/
def table5Scen1Site1 : CompTeam → Fin 3 → ℝ
  | .cuiEtAl => ![8, 827, 51]
  | .wang => ![25, 2633, 52]
  | .sajidEtAl => ![29.5, 394, 52]

@[simp, grind =]
theorem table5Scen1Site1_cuiEtAl : table5Scen1Site1 .cuiEtAl = ![8, 827, 51] :=
  rfl

@[simp, grind =]
theorem table5Scen1Site1_wang : table5Scen1Site1 .wang = ![25, 2633, 52] :=
  rfl

@[simp, grind =]
theorem table5Scen1Site1_sajidEtAl : table5Scen1Site1 .sajidEtAl = ![29.5, 394, 52] :=
  rfl

/-- Reported `(f₁₁, f₁₂, f₁₃, Ĉ)` Scenario 2, Site 0 vector for Cui et al. in Table 5. -/
def table5Scen2Site0Cui : Fin 4 → ℝ := ![409.6, 4286.6, 51, 10312.6]

/-- Definitional expansion of `table5Scen2Site0Cui`. -/
theorem table5Scen2Site0Cui_def : table5Scen2Site0Cui = ![409.6, 4286.6, 51, 10312.6] :=
  rfl

/-- Reported `(f₁₁, f₁₂, f₁₃, Ĉ)` Scenario 2, Site 0 vector for Sajid et al. in Table 5. -/
def table5Scen2Site0Sajid : Fin 4 → ℝ := ![49.5, 2057, 52, 9800]

/-- Definitional expansion of `table5Scen2Site0Sajid`. -/
theorem table5Scen2Site0Sajid_def : table5Scen2Site0Sajid = ![49.5, 2057, 52, 9800] :=
  rfl

/-- Reported Scenario 2, Site 0 estimated storage capacities `Ĉ` for the three teams in Table 5
(`10,312.6` for Cui et al., `10,795` for Wang, and `9,800` for Sajid et al.). -/
def table5Scen2EstCap : CompTeam → ℝ
  | .cuiEtAl => 10312.6
  | .wang => 10795
  | .sajidEtAl => 9800

@[simp, grind =]
theorem table5Scen2EstCap_cuiEtAl : table5Scen2EstCap .cuiEtAl = 10312.6 :=
  rfl

@[simp, grind =]
theorem table5Scen2EstCap_wang : table5Scen2EstCap .wang = 10795 :=
  rfl

@[simp, grind =]
theorem table5Scen2EstCap_sajidEtAl : table5Scen2EstCap .sajidEtAl = 9800 :=
  rfl

/-- Strict ordering of Scenario 2, Site 0 estimated capacities in Table 5:
`9,800 < 10,312.6 < 10,795`. -/
theorem table5Scen2EstCap_strict_order :
    table5Scen2EstCap .sajidEtAl < table5Scen2EstCap .cuiEtAl ∧
      table5Scen2EstCap .cuiEtAl < table5Scen2EstCap .wang := by
  simp only [table5Scen2EstCap_sajidEtAl, table5Scen2EstCap_cuiEtAl, table5Scen2EstCap_wang]
  norm_num

/-- In Scenario 1, Site 0 (Table 5), all three teams are mutually Pareto non-dominated. -/
theorem isEfficient_table5Scen1Site0 (t : CompTeam) :
    Multiobjective.IsEfficient Set.univ table5Scen1Site0 t := by
  rw [Multiobjective.isEfficient_univ_iff]
  intro u hlt
  have hle := hlt.le
  cases t <;> cases u
  · exact lt_irrefl _ hlt
  · have h0 := hle 0; simp at h0; norm_num at h0
  · have h2 := hle 2; simp at h2; norm_num at h2
  · have h1 := hle 1; simp at h1; norm_num at h1
  · exact lt_irrefl _ hlt
  · have h1 := hle 1; simp at h1; norm_num at h1
  · have h0 := hle 0; simp at h0; norm_num at h0
  · have h0 := hle 0; simp at h0; norm_num at h0
  · exact lt_irrefl _ hlt

/-- In Scenario 1, Site 1 (Table 5), `cuiEtAl` (`![8, 827, 51]`) strongly dominates `wang`
(`![25, 2633, 52]`). -/
theorem stronglyDominates_table5Scen1Site1_cui_wang :
    Multiobjective.StronglyDominates (table5Scen1Site1 .cuiEtAl) (table5Scen1Site1 .wang) := by
  rw [Multiobjective.stronglyDominates_iff]
  intro i
  fin_cases i <;> simp <;> norm_num

/-- In Scenario 1, Site 1 (Table 5), `cuiEtAl` and `sajidEtAl` are mutually Pareto incomparable. -/
theorem incomparable_table5Scen1Site1_cui_sajid :
    ¬ table5Scen1Site1 .cuiEtAl ≤ table5Scen1Site1 .sajidEtAl ∧
      ¬ table5Scen1Site1 .sajidEtAl ≤ table5Scen1Site1 .cuiEtAl := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h 1; simp at h1; norm_num at h1
  · have h0 := h 0; simp at h0; norm_num at h0

/-- Exact Pareto front in Scenario 1, Site 1 (Table 5): `{.cuiEtAl, .sajidEtAl}`. -/
theorem paretoFinset_table5Scen1Site1 :
    Multiobjective.paretoFinset Finset.univ table5Scen1Site1 = {.cuiEtAl, .sajidEtAl} := by
  ext t
  simp only [Multiobjective.mem_paretoFinset_iff, Finset.coe_univ,
    Multiobjective.isEfficient_univ_iff, Finset.mem_insert, Finset.mem_singleton]
  cases t
  · simp only [true_or, iff_true]
    intro u hlt
    have hle := hlt.le
    cases u
    · exact lt_irrefl _ hlt
    · have h0 := hle 0; simp at h0; norm_num at h0
    · have h0 := hle 0; simp at h0; norm_num at h0
  · simp only [reduceCtorEq, or_self, iff_false, not_forall, not_not]
    exact ⟨.cuiEtAl, stronglyDominates_table5Scen1Site1_cui_wang.lt⟩
  · simp only [or_true, iff_true]
    intro u hlt
    have hle := hlt.le
    cases u
    · have h1 := hle 1; simp at h1; norm_num at h1
    · have h1 := hle 1; simp at h1; norm_num at h1
    · exact lt_irrefl _ hlt

/-- In Scenario 2, Site 0 (Table 5), `cuiEtAl` and `sajidEtAl` are mutually Pareto incomparable
(`51 < 52` in harvest weeks `f₁₃`, whereas `49.5 < 409.6`, `2057 < 4286.6`, and `9800 < 10312.6`).
-/
theorem incomparable_table5Scen2Site0_cui_sajid :
    ¬ table5Scen2Site0Cui ≤ table5Scen2Site0Sajid ∧
      ¬ table5Scen2Site0Sajid ≤ table5Scen2Site0Cui := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := h 0
    simp only [table5Scen2Site0Cui_def, table5Scen2Site0Sajid_def, Matrix.cons_val_zero] at h0
    norm_num at h0
  · have h2 := h 2
    simp only [table5Scen2Site0Cui_def, table5Scen2Site0Sajid_def, Matrix.cons_val_two,
      Fin.isValue] at h2
    norm_num at h2

/-- Section 5 Table 5 synthesis: no distinct team dominates another simultaneously across both
Scenario 1 sites, whereas `cuiEtAl` strictly achieves the smallest harvest-week count `f₁₃` across
Scenario 1 Site 0 (`50 < 51`), Scenario 1 Site 1 (`51 < 52`), and Scenario 2 Site 0 (`51 < 52`).
-/
theorem table5_no_uniform_dominance_and_cui_strict_f13 :
    (∀ t₁ t₂ : CompTeam, t₁ ≠ t₂ →
      ¬ (table5Scen1Site0 t₁ ≤ table5Scen1Site0 t₂ ∧
        table5Scen1Site1 t₁ ≤ table5Scen1Site1 t₂)) ∧
      (∀ t : CompTeam, t ≠ .cuiEtAl →
        table5Scen1Site0 .cuiEtAl 2 < table5Scen1Site0 t 2 ∧
          table5Scen1Site1 .cuiEtAl 2 < table5Scen1Site1 t 2) ∧
      table5Scen2Site0Cui 2 < table5Scen2Site0Sajid 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro t₁ t₂ hne ⟨h0, h1⟩
    cases t₁ <;> cases t₂
    · exact hne rfl
    · have h01 := h0 1; simp at h01; norm_num at h01
    · have h00 := h0 0; simp at h00; norm_num at h00
    · have h02 := h0 2; simp at h02; norm_num at h02
    · exact hne rfl
    · have h11 := h1 1; simp at h11; norm_num at h11
    · have h02 := h0 2; simp at h02; norm_num at h02
    · have h01 := h0 1; simp at h01; norm_num at h01
    · exact hne rfl
  · intro t hne
    cases t
    · exact absurd rfl hne
    · simp; norm_num
    · simp; norm_num
  · rw [table5Scen2Site0Cui_def, table5Scen2Site0Sajid_def]
    norm_num

end Tables3And5

end Papers.arxiv_2503_20517
