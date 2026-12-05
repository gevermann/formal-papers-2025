module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanyu Cheng, Liangqi Cheng, Xiwen Bai,
   "Dynamic Carbon Intensity Indicator (CII) Management in Stochastic Tramp Shipping Market",
   arXiv:2511.14471, https://arxiv.org/abs/2511.14471v1, DOI:
   https://doi.org/10.1016/j.tra.2026.105059. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Sort
public import Papers.arxiv_2511_14471.CyclicRoutes

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Heuristic Route Search and Normalized Deviation in Tramp Shipping

Formalization in Lean with standard axioms of the route ballast ratio (Section 5, Equation
(38)), greedy-plus-batch heuristic route search algorithm (Section 5,
Algorithm 1, including Step-3 MILP solver complexity bound), and
scale-invariant normalized deviation metric (Section 6.2 under `\label{sec:case_study}`) from
Hanyu Cheng, Liangqi Cheng, and Xiwen Bai, *Dynamic Carbon Intensity Indicator (CII) Management in
Stochastic Tramp Shipping Market* (`arXiv:2511.14471v1`,
`Arxiv_Draft.tex`). Directed cyclic route carriers and combinatorial
route enumeration live in `Papers.arxiv_2511_14471.CyclicRoutes`.

## Main declarations

- **Route ballast ratio**:
  - `Papers.arxiv_2511_14471.routeBallastRatio`,
    `Papers.arxiv_2511_14471.routeBallastRatio_eq_sub_div`,
    `Papers.arxiv_2511_14471.routeBallastRatio_nonneg`,
    `Papers.arxiv_2511_14471.routeBallastRatio_le_one`,
    `Papers.arxiv_2511_14471.routeBallastRatio_mem_Icc`,
    `Papers.arxiv_2511_14471.routeBallastRatio_eq_zero_iff`.
- **Heuristic route search algorithm**:
  - Step 1: `Papers.arxiv_2511_14471.sortRoutesByBallast`,
    `Papers.arxiv_2511_14471.sortRoutesByBallast_perm`,
    `Papers.arxiv_2511_14471.pairwise_sortRoutesByBallast`.
  - Step 2: `Papers.arxiv_2511_14471.coveredLanes`,
    `Papers.arxiv_2511_14471.selectInitialRoutes`,
    `Papers.arxiv_2511_14471.selectInitialRoutes_sublist`,
    `Papers.arxiv_2511_14471.coveredLanes_selectInitialRoutes`,
    `Papers.arxiv_2511_14471.length_selectInitialRoutes_le_card`,
    `Papers.arxiv_2511_14471.selectInitialRoutes_three_lane_example`.
  - Step 3 and full pipeline: `Papers.arxiv_2511_14471.routeBatches`,
    `Papers.arxiv_2511_14471.BatchSearchResult`,
    `Papers.arxiv_2511_14471.heuristicBatchSearch`,
    `Papers.arxiv_2511_14471.heuristicBatchSolverCost`,
    `Papers.arxiv_2511_14471.heuristicRouteSearch`,
    `Papers.arxiv_2511_14471.heuristicRouteSearch_spec`,
    `Papers.arxiv_2511_14471.iterations_heuristicBatchSearch_le`,
    `Papers.arxiv_2511_14471.solverCalls_heuristicBatchSearch_le`,
    `Papers.arxiv_2511_14471.solverCost_heuristicBatchSearch_le`,
    `Papers.arxiv_2511_14471.solverCost_heuristicBatchSearch_le_maxIter`,
    `Papers.arxiv_2511_14471.subset_activeRoutes_heuristicBatchSearch`,
    `Papers.arxiv_2511_14471.activeRoutes_heuristicBatchSearch_subset`,
    `Papers.arxiv_2511_14471.card_activeRoutes_heuristicBatchSearch_le`,
    `Papers.arxiv_2511_14471.abs_objective_sub_lt_of_stoppedEarly`,
    `Papers.arxiv_2511_14471.abs_objective_sub_lt_of_lt_maxIter_and_batches`,
    `Papers.arxiv_2511_14471.objective_heuristicBatchSearch_bounds_of_antitone`,
    `Papers.arxiv_2511_14471.heuristicRouteSearch_three_lane_witness`.
- **Scale-invariant normalized deviation metric**:
  - `Papers.arxiv_2511_14471.normalizedDeviation`,
    `Papers.arxiv_2511_14471.normalizedDeviation_nonneg`,
    `Papers.arxiv_2511_14471.normalizedDeviation_eq_zero_iff`,
    `Papers.arxiv_2511_14471.normalizedDeviation_smul_pos`,
    `Papers.arxiv_2511_14471.abs_netCost_sub_le_normalizedDeviation`,
    `Papers.arxiv_2511_14471.section6_motivating_deviation_example`.

## Source correspondence

Anchored to `Arxiv_Draft.tex` (`arXiv:2511.14471v1`):

- Section 5, Equation (38) (`\label{form:ballst_ratio}`, `Arxiv_Draft.tex:544-546`, route
  ballast ratio formula): `Papers.arxiv_2511_14471.routeBallastRatio`,
  `Papers.arxiv_2511_14471.routeBallastRatio_eq_sub_div`,
  `Papers.arxiv_2511_14471.routeBallastRatio_mem_Icc`,
  `Papers.arxiv_2511_14471.routeBallastRatio_eq_zero_iff`.
- Section 5, Algorithm 1 (`\label{alg:algorithm}`,
  `Arxiv_Draft.tex:541,549-586`, Heuristic Route Search Algorithm and Step-3 complexity term):
  `Papers.arxiv_2511_14471.sortRoutesByBallast`, `Papers.arxiv_2511_14471.selectInitialRoutes`,
  `Papers.arxiv_2511_14471.selectInitialRoutes_three_lane_example`,
  `Papers.arxiv_2511_14471.heuristicBatchSearch`,
  `Papers.arxiv_2511_14471.heuristicBatchSolverCost`,
  `Papers.arxiv_2511_14471.heuristicRouteSearch`,
  `Papers.arxiv_2511_14471.heuristicRouteSearch_spec`,
  `Papers.arxiv_2511_14471.solverCalls_heuristicBatchSearch_le`,
  `Papers.arxiv_2511_14471.solverCost_heuristicBatchSearch_le`,
  `Papers.arxiv_2511_14471.solverCost_heuristicBatchSearch_le_maxIter`,
  `Papers.arxiv_2511_14471.card_activeRoutes_heuristicBatchSearch_le`,
  `Papers.arxiv_2511_14471.objective_heuristicBatchSearch_bounds_of_antitone`,
  `Papers.arxiv_2511_14471.heuristicRouteSearch_three_lane_witness`.
- Section 6.2 (under `\label{sec:case_study}`, `Arxiv_Draft.tex:736-737`, Normalized Deviation
  metric and motivating example): `Papers.arxiv_2511_14471.normalizedDeviation`,
  `Papers.arxiv_2511_14471.normalizedDeviation_smul_pos`,
  `Papers.arxiv_2511_14471.abs_netCost_sub_le_normalizedDeviation`,
  `Papers.arxiv_2511_14471.section6_motivating_deviation_example`.

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2511_14471

/-! ### 2. Route Ballast Ratio -/

section BallastRatio

/-- Ballast ratio of a shipping route (Section 5, Equation (38))
serving trade lanes `lanes` with individual laden distances `laneLen` and total round-trip
distance `routeDist` (including laden and ballast legs). -/
noncomputable def routeBallastRatio {N : Type*} (laneLen : N → ℝ) (lanes : Finset N)
    (routeDist : ℝ) : ℝ :=
  1 - (∑ i ∈ lanes, laneLen i) / routeDist

/-- Definitional unfolding of `routeBallastRatio`. -/
theorem routeBallastRatio_def {N : Type*} (laneLen : N → ℝ) (lanes : Finset N) (routeDist : ℝ) :
    routeBallastRatio laneLen lanes routeDist = 1 - (∑ i ∈ lanes, laneLen i) / routeDist := by
  rfl

@[simp, grind =]
theorem routeBallastRatio_apply {N : Type*} (laneLen : N → ℝ) (lanes : Finset N) (routeDist : ℝ) :
    routeBallastRatio laneLen lanes routeDist = 1 - (∑ i ∈ lanes, laneLen i) / routeDist := by
  rfl

/-- When total route distance is nonzero, `routeBallastRatio` equals total ballast distance divided
by total route distance. -/
theorem routeBallastRatio_eq_sub_div {N : Type*} (laneLen : N → ℝ) (lanes : Finset N)
    {routeDist : ℝ} (hDist : routeDist ≠ 0) :
    routeBallastRatio laneLen lanes routeDist =
      (routeDist - ∑ i ∈ lanes, laneLen i) / routeDist := by
  rw [routeBallastRatio_def, sub_div, div_self hDist]

/-- Nonnegativity of `routeBallastRatio` when total laden lane length does not exceed positive
total route distance. -/
theorem routeBallastRatio_nonneg {N : Type*} {laneLen : N → ℝ} {lanes : Finset N}
    {routeDist : ℝ} (hDist : 0 < routeDist) (hle : ∑ i ∈ lanes, laneLen i ≤ routeDist) :
    0 ≤ routeBallastRatio laneLen lanes routeDist := by
  rw [routeBallastRatio_eq_sub_div laneLen lanes hDist.ne']
  exact div_nonneg (sub_nonneg.mpr hle) hDist.le

/-- Upper bound `routeBallastRatio ≤ 1` when total route distance is positive and all served trade
lanes have nonnegative length. -/
theorem routeBallastRatio_le_one {N : Type*} {laneLen : N → ℝ} {lanes : Finset N}
    {routeDist : ℝ} (hDist : 0 < routeDist) (hLane : ∀ i ∈ lanes, 0 ≤ laneLen i) :
    routeBallastRatio laneLen lanes routeDist ≤ 1 := by
  rw [routeBallastRatio_def]
  have hsum : 0 ≤ ∑ i ∈ lanes, laneLen i := Finset.sum_nonneg hLane
  have hdiv : 0 ≤ (∑ i ∈ lanes, laneLen i) / routeDist := div_nonneg hsum hDist.le
  linarith

/-- Under positive total route distance, nonnegative laden lane lengths, and total laden distance
at most total route distance, the route ballast ratio lies in `[0, 1]`. -/
theorem routeBallastRatio_mem_Icc {N : Type*} {laneLen : N → ℝ} {lanes : Finset N}
    {routeDist : ℝ} (hDist : 0 < routeDist) (hLane : ∀ i ∈ lanes, 0 ≤ laneLen i)
    (hle : ∑ i ∈ lanes, laneLen i ≤ routeDist) :
    routeBallastRatio laneLen lanes routeDist ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨routeBallastRatio_nonneg hDist hle, routeBallastRatio_le_one hDist hLane⟩

/-- For positive total route distance, the ballast ratio vanishes if and only if the served trade
lanes account for the entire route length (zero ballast sailing). -/
theorem routeBallastRatio_eq_zero_iff {N : Type*} {laneLen : N → ℝ} {lanes : Finset N}
    {routeDist : ℝ} (hDist : 0 < routeDist) :
    routeBallastRatio laneLen lanes routeDist = 0 ↔ ∑ i ∈ lanes, laneLen i = routeDist := by
  rw [routeBallastRatio_eq_sub_div laneLen lanes hDist.ne', div_eq_zero_iff, sub_eq_zero,
    or_iff_left hDist.ne', eq_comm]

end BallastRatio

/-! ### 3. Heuristic Route Search Algorithm -/

section HeuristicSearch

/-! #### Step 1: Sorting candidate routes by ballast ratio -/

/-- Step 1 of the heuristic route search: sort candidate routes `routes` in ascending order of
their ballast ratio `ballast`. -/
noncomputable def sortRoutesByBallast {R : Type*} (ballast : R → ℝ) (routes : List R) :
    List R := by
  classical
  exact routes.mergeSort (fun r₁ r₂ ↦ decide (ballast r₁ ≤ ballast r₂))

/-- Definitional unfolding of `sortRoutesByBallast`. -/
theorem sortRoutesByBallast_def {R : Type*} (ballast : R → ℝ) (routes : List R) :
    sortRoutesByBallast ballast routes =
      (by classical exact routes.mergeSort (fun r₁ r₂ ↦ decide (ballast r₁ ≤ ballast r₂))) := by
  rfl

@[simp, grind =]
theorem sortRoutesByBallast_nil {R : Type*} (ballast : R → ℝ) :
    sortRoutesByBallast ballast ([] : List R) = [] := by
  classical
  simp [sortRoutesByBallast_def]

/-- Sorting candidate routes by ballast ratio yields a permutation of the original route list. -/
theorem sortRoutesByBallast_perm {R : Type*} (ballast : R → ℝ) (routes : List R) :
    (sortRoutesByBallast ballast routes).Perm routes := by
  classical
  simpa only [sortRoutesByBallast_def] using
    List.mergeSort_perm routes (fun r₁ r₂ ↦ decide (ballast r₁ ≤ ballast r₂))

@[simp, grind =]
theorem mem_sortRoutesByBallast {R : Type*} {ballast : R → ℝ} {routes : List R} {r : R} :
    r ∈ sortRoutesByBallast ballast routes ↔ r ∈ routes :=
  (sortRoutesByBallast_perm ballast routes).mem_iff

@[simp, grind =]
theorem length_sortRoutesByBallast {R : Type*} (ballast : R → ℝ) (routes : List R) :
    (sortRoutesByBallast ballast routes).length = routes.length :=
  (sortRoutesByBallast_perm ballast routes).length_eq

/-- Sorting preserves duplicate-freeness of a route list. -/
theorem nodup_sortRoutesByBallast {R : Type*} {ballast : R → ℝ} {routes : List R}
    (h : routes.Nodup) :
    (sortRoutesByBallast ballast routes).Nodup :=
  (sortRoutesByBallast_perm ballast routes).nodup_iff.mpr h

/-- The route list returned by `sortRoutesByBallast` is ordered in nondecreasing ballast ratio. -/
theorem pairwise_sortRoutesByBallast {R : Type*} (ballast : R → ℝ) (routes : List R) :
    (sortRoutesByBallast ballast routes).Pairwise (fun r₁ r₂ ↦ ballast r₁ ≤ ballast r₂) := by
  classical
  have hpw := List.pairwise_mergeSort
    (le := fun r₁ r₂ ↦ decide (ballast r₁ ≤ ballast r₂))
    (fun a b c hab hbc ↦ by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hab hbc)
    (fun a b ↦ by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (ballast a) (ballast b))
    routes
  rw [sortRoutesByBallast_def]
  exact hpw.imp fun h ↦ of_decide_eq_true h

/-! #### Step 2: Greedy initial route-set selection covering all trade lanes -/

/-- Set of all trade lanes served by at least one route in `routes`. -/
def coveredLanes {R N : Type*} [DecidableEq N] (lanesOf : R → Finset N) (routes : List R) :
    Finset N :=
  routes.foldr (fun r acc ↦ lanesOf r ∪ acc) ∅

/-- Definitional unfolding of `coveredLanes`. -/
theorem coveredLanes_def {R N : Type*} [DecidableEq N] (lanesOf : R → Finset N)
    (routes : List R) :
    coveredLanes lanesOf routes = routes.foldr (fun r acc ↦ lanesOf r ∪ acc) ∅ := by
  rfl

@[simp, grind =]
theorem coveredLanes_nil {R N : Type*} [DecidableEq N] (lanesOf : R → Finset N) :
    coveredLanes lanesOf ([] : List R) = ∅ := by
  rfl

@[simp, grind =]
theorem coveredLanes_cons {R N : Type*} [DecidableEq N] (lanesOf : R → Finset N)
    (r : R) (rs : List R) :
    coveredLanes lanesOf (r :: rs) = lanesOf r ∪ coveredLanes lanesOf rs := by
  rfl

@[simp, grind =]
theorem mem_coveredLanes {R N : Type*} [DecidableEq N] {lanesOf : R → Finset N}
    {routes : List R} {i : N} :
    i ∈ coveredLanes lanesOf routes ↔ ∃ r ∈ routes, i ∈ lanesOf r := by
  induction routes with
  | nil => simp
  | cons r rs ih => simp [ih]

/-- Recursive greedy scan for Step 2 maintaining the already-covered trade lanes `covered`. -/
def selectInitialRoutesAux {R N : Type*} [Fintype N] [DecidableEq N]
    (lanesOf : R → Finset N) (covered : Finset N) : List R → List R
  | [] => []
  | r :: rs =>
    if covered.card = Fintype.card N then
      []
    else if (lanesOf r \ covered).Nonempty then
      r :: selectInitialRoutesAux lanesOf (covered ∪ lanesOf r) rs
    else
      selectInitialRoutesAux lanesOf covered rs

/-- Step 2 of the heuristic route search: scan the sorted route list `r0`, greedily retaining each
route that introduces at least one new trade lane until all `Fintype.card N` lanes are covered. -/
def selectInitialRoutes {R N : Type*} [Fintype N] [DecidableEq N]
    (lanesOf : R → Finset N) (r0 : List R) : List R :=
  selectInitialRoutesAux lanesOf ∅ r0

/-- Definitional unfolding of `selectInitialRoutes`. -/
theorem selectInitialRoutes_def {R N : Type*} [Fintype N] [DecidableEq N]
    (lanesOf : R → Finset N) (r0 : List R) :
    selectInitialRoutes lanesOf r0 = selectInitialRoutesAux lanesOf ∅ r0 := by
  rfl

@[simp, grind =]
theorem selectInitialRoutes_nil {R N : Type*} [Fintype N] [DecidableEq N]
    (lanesOf : R → Finset N) :
    selectInitialRoutes lanesOf ([] : List R) = [] := by
  rfl

private lemma selectInitialRoutesAux_sublist {R N : Type*} [Fintype N] [DecidableEq N]
    (lanesOf : R → Finset N) (covered : Finset N) (rs : List R) :
    (selectInitialRoutesAux lanesOf covered rs).Sublist rs := by
  induction rs generalizing covered with
  | nil => exact List.Sublist.slnil
  | cons r rs ih =>
    unfold selectInitialRoutesAux
    split_ifs
    · exact List.nil_sublist _
    · exact (ih (covered ∪ lanesOf r)).cons_cons r
    · exact (ih covered).cons r

/-- The initial route list selected in Step 2 is an order-preserving sublist of `r0`. -/
theorem selectInitialRoutes_sublist {R N : Type*} [Fintype N] [DecidableEq N]
    (lanesOf : R → Finset N) (r0 : List R) :
    (selectInitialRoutes lanesOf r0).Sublist r0 :=
  selectInitialRoutesAux_sublist lanesOf ∅ r0

/-- Every route selected in Step 2 belongs to `r0`. -/
theorem selectInitialRoutes_subset {R N : Type*} [Fintype N] [DecidableEq N]
    (lanesOf : R → Finset N) (r0 : List R) :
    selectInitialRoutes lanesOf r0 ⊆ r0 :=
  (selectInitialRoutes_sublist lanesOf r0).subset

/-- Step 2 preserves duplicate-freeness of the candidate route list. -/
theorem nodup_selectInitialRoutes {R N : Type*} [Fintype N] [DecidableEq N]
    {lanesOf : R → Finset N} {r0 : List R} (h : r0.Nodup) :
    (selectInitialRoutes lanesOf r0).Nodup :=
  (selectInitialRoutes_sublist lanesOf r0).nodup h

private lemma union_coveredLanes_selectInitialRoutesAux {R N : Type*} [Fintype N] [DecidableEq N]
    (lanesOf : R → Finset N) (covered : Finset N) (rs : List R) :
    covered ∪ coveredLanes lanesOf (selectInitialRoutesAux lanesOf covered rs) =
      covered ∪ coveredLanes lanesOf rs := by
  induction rs generalizing covered with
  | nil => rfl
  | cons r rs ih =>
    unfold selectInitialRoutesAux
    split_ifs with hfull hnew
    · have huniv : covered = Finset.univ := Finset.eq_univ_of_card covered hfull
      simp [huniv]
    · calc
        covered ∪ coveredLanes lanesOf
            (r :: selectInitialRoutesAux lanesOf (covered ∪ lanesOf r) rs)
          = (covered ∪ lanesOf r) ∪
              coveredLanes lanesOf (selectInitialRoutesAux lanesOf (covered ∪ lanesOf r) rs) := by
              rw [coveredLanes_cons, Finset.union_assoc]
        _ = (covered ∪ lanesOf r) ∪ coveredLanes lanesOf rs := ih (covered ∪ lanesOf r)
        _ = covered ∪ coveredLanes lanesOf (r :: rs) := by
              rw [coveredLanes_cons, Finset.union_assoc]
    · have hsub : lanesOf r ⊆ covered :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hnew)
      calc
        covered ∪ coveredLanes lanesOf (selectInitialRoutesAux lanesOf covered rs)
          = covered ∪ coveredLanes lanesOf rs := ih covered
        _ = (covered ∪ lanesOf r) ∪ coveredLanes lanesOf rs := by
              rw [Finset.union_eq_left.mpr hsub]
        _ = covered ∪ coveredLanes lanesOf (r :: rs) := by
              rw [coveredLanes_cons, Finset.union_assoc]

/-- Greedy route selection in Step 2 preserves the exact set of covered trade lanes. -/
@[simp, grind =]
theorem coveredLanes_selectInitialRoutes {R N : Type*} [Fintype N] [DecidableEq N]
    (lanesOf : R → Finset N) (r0 : List R) :
    coveredLanes lanesOf (selectInitialRoutes lanesOf r0) = coveredLanes lanesOf r0 := by
  simpa only [selectInitialRoutes_def, Finset.empty_union] using
    union_coveredLanes_selectInitialRoutesAux lanesOf ∅ r0

/-- Whenever `r0` covers all trade lanes in `N`, `selectInitialRoutes lanesOf r0` also covers all
trade lanes in `N`. -/
theorem coveredLanes_selectInitialRoutes_eq_univ {R N : Type*} [Fintype N] [DecidableEq N]
    {lanesOf : R → Finset N} {r0 : List R} (hcov : coveredLanes lanesOf r0 = Finset.univ) :
    coveredLanes lanesOf (selectInitialRoutes lanesOf r0) = Finset.univ := by
  rw [coveredLanes_selectInitialRoutes, hcov]

private lemma length_selectInitialRoutesAux_le {R N : Type*} [Fintype N] [DecidableEq N]
    (lanesOf : R → Finset N) (covered : Finset N) (rs : List R) :
    (selectInitialRoutesAux lanesOf covered rs).length ≤ Fintype.card N - covered.card := by
  induction rs generalizing covered with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    unfold selectInitialRoutesAux
    split_ifs with hfull hnew
    · exact Nat.zero_le _
    · obtain ⟨x, hx⟩ := hnew
      obtain ⟨hxr, hxc⟩ := Finset.mem_sdiff.mp hx
      have hssub : covered ⊂ covered ∪ lanesOf r :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_union_left, fun heq ↦ hxc (heq ▸ Finset.mem_union_right covered hxr)⟩
      have hcard_lt : covered.card < (covered ∪ lanesOf r).card := Finset.card_lt_card hssub
      have hcard_le : (covered ∪ lanesOf r).card ≤ Fintype.card N := Finset.card_le_univ _
      have hih := ih (covered ∪ lanesOf r)
      simp only [List.length_cons]
      omega
    · exact ih covered

/-- Because each retained route strictly increases the covered trade-lane set, Step 2 selects at
most `Fintype.card N` routes. -/
theorem length_selectInitialRoutes_le_card {R N : Type*} [Fintype N] [DecidableEq N]
    (lanesOf : R → Finset N) (r0 : List R) :
    (selectInitialRoutes lanesOf r0).length ≤ Fintype.card N := by
  simpa only [selectInitialRoutes_def, Finset.card_empty, Nat.sub_zero] using
    length_selectInitialRoutesAux_le lanesOf ∅ r0

/-- Concrete verification of the three-trade-lane example (`0, 1, 2` representing lanes `1, 2, 3`):
from the sorted route list `[{1, 2}, {2}, {1}, {0, 1, 2}, {0, 1}, {0, 2}]`, Step 2 skips `{2}` and
`{1}`, adds `{0, 1, 2}`, and terminates early with `[{1, 2}, {0, 1, 2}]`. -/
theorem selectInitialRoutes_three_lane_example :
    selectInitialRoutes (N := Fin 3) id
      [({1, 2} : Finset (Fin 3)), {2}, {1}, {0, 1, 2}, {0, 1}, {0, 2}] =
      [({1, 2} : Finset (Fin 3)), {0, 1, 2}] := by
  decide

/-! #### Step 3: Batch-wise MILP route expansion and early-stopping search -/

/-- Partition candidate remaining routes `rem` into sequential batches of size at most `stepLength`
(returning `[]` when `stepLength = 0`). -/
def routeBatches {R : Type*} [DecidableEq R] (stepLength : ℕ) : List R → List (Finset R)
  | [] => []
  | r :: rs =>
    match stepLength with
    | 0 => []
    | m + 1 => ((r :: rs).take (m + 1)).toFinset :: routeBatches (m + 1) (rs.drop m)
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

@[simp, grind =]
theorem routeBatches_nil {R : Type*} [DecidableEq R] (stepLength : ℕ) :
    routeBatches stepLength ([] : List R) = [] := by
  rw [routeBatches]

@[simp, grind =]
theorem routeBatches_zero {R : Type*} [DecidableEq R] (rem : List R) :
    routeBatches 0 rem = [] := by
  cases rem <;> rw [routeBatches]

private lemma routeBatches_mem_props {R : Type*} [DecidableEq R]
    (stepLength : ℕ) :
    ∀ n : ℕ, ∀ rem : List R, rem.length ≤ n →
      ∀ B ∈ routeBatches stepLength rem, B ⊆ rem.toFinset ∧ B.card ≤ stepLength
  | 0, rem, hn, B, hB => by
    have hnil : rem = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hn)
    subst hnil
    simp at hB
  | n + 1, [], _, B, hB => by
    simp at hB
  | n + 1, r :: rs, hn, B, hB => by
    cases stepLength with
    | zero => simp at hB
    | succ m =>
      rw [routeBatches] at hB
      simp only [List.mem_cons] at hB
      rcases hB with rfl | hB
      · refine ⟨?_, (List.toFinset_card_le _).trans (List.length_take_le (m + 1) (r :: rs))⟩
        intro x hx
        exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
      · have hlen : (rs.drop m).length ≤ n := by
          simp only [List.length_cons, List.length_drop] at hn ⊢
          omega
        obtain ⟨hsub, hcard⟩ := routeBatches_mem_props (m + 1) n (rs.drop m) hlen B hB
        refine ⟨?_, hcard⟩
        intro x hx
        have hdrop_mem : x ∈ rs.drop m := List.mem_toFinset.mp (hsub hx)
        exact List.mem_toFinset.mpr (List.mem_cons_of_mem r (List.mem_of_mem_drop hdrop_mem))

/-- Every batch produced by `routeBatches` is a subset of `rem.toFinset`. -/
theorem subset_toFinset_of_mem_routeBatches {R : Type*} [DecidableEq R]
    {stepLength : ℕ} {rem : List R} {B : Finset R} (hB : B ∈ routeBatches stepLength rem) :
    B ⊆ rem.toFinset :=
  (routeBatches_mem_props stepLength rem.length rem le_rfl B hB).1

/-- Every batch produced by `routeBatches` has cardinality at most `stepLength`. -/
theorem card_le_of_mem_routeBatches {R : Type*} [DecidableEq R]
    {stepLength : ℕ} {rem : List R} {B : Finset R} (hB : B ∈ routeBatches stepLength rem) :
    B.card ≤ stepLength :=
  (routeBatches_mem_props stepLength rem.length rem le_rfl B hB).2

/-- Structured execution outcome of Step 3 of the heuristic route search algorithm. -/
@[ext]
structure BatchSearchResult (R Sol : Type*) where
  /-- Decision variable assignment returned by the heuristic search. -/
  solution : Sol
  /-- Objective value returned by the heuristic search. -/
  objective : ℝ
  /-- Objective value from the immediately preceding solver evaluation. -/
  prevObjective : ℝ
  /-- Active route set on which `(solution, objective)` was evaluated. -/
  activeRoutes : Finset R
  /-- Active route set from the immediately preceding solver evaluation. -/
  prevActiveRoutes : Finset R
  /-- Number of batch-expansion iterations executed in Step 3. -/
  iterations : ℕ
  /-- Total number of MILP solver invocations (`1 + iterations`). -/
  solverCalls : ℕ
  /-- Whether Step 3 terminated early via the relative stabilization criterion. -/
  stoppedEarly : Bool

/-- Iterative batch-expansion loop for Step 3 with remaining iteration budget `fuel`. -/
noncomputable def heuristicBatchLoop {R Sol : Type*} [DecidableEq R]
    (threshold : ℝ) (modelSolve : Finset R → Sol × ℝ)
    (curRoutes : Finset R) (curEval : Sol × ℝ) (iterDone : ℕ) :
    ℕ → List (Finset R) → BatchSearchResult R Sol
  | 0, _ =>
    { solution := curEval.1
      objective := curEval.2
      prevObjective := curEval.2
      activeRoutes := curRoutes
      prevActiveRoutes := curRoutes
      iterations := iterDone
      solverCalls := 1 + iterDone
      stoppedEarly := false }
  | _ + 1, [] =>
    { solution := curEval.1
      objective := curEval.2
      prevObjective := curEval.2
      activeRoutes := curRoutes
      prevActiveRoutes := curRoutes
      iterations := iterDone
      solverCalls := 1 + iterDone
      stoppedEarly := false }
  | k + 1, batch :: rest =>
    let nextRoutes := curRoutes ∪ batch
    let nextEval := modelSolve nextRoutes
    if |nextEval.2 - curEval.2| < threshold * |curEval.2| then
      { solution := nextEval.1
        objective := nextEval.2
        prevObjective := curEval.2
        activeRoutes := nextRoutes
        prevActiveRoutes := curRoutes
        iterations := iterDone + 1
        solverCalls := 1 + (iterDone + 1)
        stoppedEarly := true }
    else
      heuristicBatchLoop threshold modelSolve nextRoutes nextEval (iterDone + 1) k rest

/-- Step 3 of the heuristic route search: evaluate `modelSolve` on the initial route set `r1`, then
iteratively union batches of `rem` of size `stepLength` until the objective stabilizes within
relative tolerance `threshold` or `maxIter` batch iterations are reached. -/
noncomputable def heuristicBatchSearch {R Sol : Type*} [DecidableEq R]
    (stepLength : ℕ) (threshold : ℝ) (maxIter : ℕ)
    (r1 : Finset R) (rem : List R) (modelSolve : Finset R → Sol × ℝ) :
    BatchSearchResult R Sol :=
  heuristicBatchLoop threshold modelSolve r1 (modelSolve r1) 0 maxIter
    (routeBatches stepLength rem)

/-- Definitional unfolding of `heuristicBatchSearch`. -/
theorem heuristicBatchSearch_def {R Sol : Type*} [DecidableEq R]
    (stepLength : ℕ) (threshold : ℝ) (maxIter : ℕ)
    (r1 : Finset R) (rem : List R) (modelSolve : Finset R → Sol × ℝ) :
    heuristicBatchSearch stepLength threshold maxIter r1 rem modelSolve =
      heuristicBatchLoop threshold modelSolve r1 (modelSolve r1) 0 maxIter
        (routeBatches stepLength rem) := by
  rfl

private lemma solverCalls_heuristicBatchLoop {R Sol : Type*} [DecidableEq R]
    (threshold : ℝ) (modelSolve : Finset R → Sol × ℝ)
    (curRoutes : Finset R) (curEval : Sol × ℝ) (iterDone fuel : ℕ)
    (batches : List (Finset R)) :
    (heuristicBatchLoop threshold modelSolve curRoutes curEval iterDone fuel batches).solverCalls =
      1 + (heuristicBatchLoop threshold modelSolve curRoutes curEval iterDone fuel
        batches).iterations := by
  induction fuel generalizing curRoutes curEval iterDone batches with
  | zero => rfl
  | succ k ih =>
    cases batches with
    | nil => rfl
    | cons batch rest =>
      unfold heuristicBatchLoop
      dsimp only
      split_ifs
      · rfl
      · exact ih _ _ _ _

private lemma iterDone_le_heuristicBatchLoop_iterations {R Sol : Type*} [DecidableEq R]
    (threshold : ℝ) (modelSolve : Finset R → Sol × ℝ)
    (curRoutes : Finset R) (curEval : Sol × ℝ) (iterDone fuel : ℕ)
    (batches : List (Finset R)) :
    iterDone ≤
      (heuristicBatchLoop threshold modelSolve curRoutes curEval iterDone fuel
        batches).iterations := by
  induction fuel generalizing curRoutes curEval iterDone batches with
  | zero => simp [heuristicBatchLoop]
  | succ k ih =>
    cases batches with
    | nil => simp [heuristicBatchLoop]
    | cons batch rest =>
      unfold heuristicBatchLoop
      dsimp only
      split_ifs
      · simp only
        omega
      · exact Nat.le_trans (Nat.le_succ iterDone) (ih _ _ _ _)

private lemma iterations_heuristicBatchLoop_le {R Sol : Type*} [DecidableEq R]
    (threshold : ℝ) (modelSolve : Finset R → Sol × ℝ)
    (curRoutes : Finset R) (curEval : Sol × ℝ) (iterDone fuel : ℕ)
    (batches : List (Finset R)) :
    (heuristicBatchLoop threshold modelSolve curRoutes curEval iterDone fuel batches).iterations ≤
      iterDone + min fuel batches.length := by
  induction fuel generalizing curRoutes curEval iterDone batches with
  | zero => simp [heuristicBatchLoop]
  | succ k ih =>
    cases batches with
    | nil => simp [heuristicBatchLoop]
    | cons batch rest =>
      unfold heuristicBatchLoop
      dsimp only
      split_ifs
      · simp only [List.length_cons]
        omega
      · have hih := ih (curRoutes ∪ batch) (modelSolve (curRoutes ∪ batch)) (iterDone + 1) rest
        simp only [List.length_cons]
        omega

/-- Total batch-expansion iterations in Step 3 never exceed `maxIter`. -/
theorem iterations_heuristicBatchSearch_le {R Sol : Type*} [DecidableEq R]
    (stepLength : ℕ) (threshold : ℝ) (maxIter : ℕ)
    (r1 : Finset R) (rem : List R) (modelSolve : Finset R → Sol × ℝ) :
    (heuristicBatchSearch stepLength threshold maxIter r1 rem modelSolve).iterations ≤ maxIter := by
  have h := iterations_heuristicBatchLoop_le threshold modelSolve r1 (modelSolve r1) 0 maxIter
    (routeBatches stepLength rem)
  rw [heuristicBatchSearch_def]
  omega

/-- Total MILP solver calls equal `1 + iterations`. -/
@[simp, grind =]
theorem solverCalls_heuristicBatchSearch_eq {R Sol : Type*} [DecidableEq R]
    (stepLength : ℕ) (threshold : ℝ) (maxIter : ℕ)
    (r1 : Finset R) (rem : List R) (modelSolve : Finset R → Sol × ℝ) :
    (heuristicBatchSearch stepLength threshold maxIter r1 rem modelSolve).solverCalls =
      1 + (heuristicBatchSearch stepLength threshold maxIter r1 rem modelSolve).iterations :=
  solverCalls_heuristicBatchLoop threshold modelSolve r1 (modelSolve r1) 0 maxIter
    (routeBatches stepLength rem)

/-- Total MILP solver invocations in Step 3 are at most `1 + maxIter`. -/
theorem solverCalls_heuristicBatchSearch_le {R Sol : Type*} [DecidableEq R]
    (stepLength : ℕ) (threshold : ℝ) (maxIter : ℕ)
    (r1 : Finset R) (rem : List R) (modelSolve : Finset R → Sol × ℝ) :
    (heuristicBatchSearch stepLength threshold maxIter r1 rem modelSolve).solverCalls ≤
      1 + maxIter := by
  rw [solverCalls_heuristicBatchSearch_eq]
  exact Nat.add_le_add_left
    (iterations_heuristicBatchSearch_le stepLength threshold maxIter r1 rem modelSolve) 1

private lemma eval_heuristicBatchLoop_eq {R Sol : Type*} [DecidableEq R]
    (threshold : ℝ) (modelSolve : Finset R → Sol × ℝ)
    (curRoutes : Finset R) (curEval : Sol × ℝ) (hEval : curEval = modelSolve curRoutes)
    (iterDone fuel : ℕ) (batches : List (Finset R)) :
    let res := heuristicBatchLoop threshold modelSolve curRoutes curEval iterDone fuel batches
    (res.solution, res.objective) = modelSolve res.activeRoutes ∧
      res.prevObjective = (modelSolve res.prevActiveRoutes).2 := by
  induction fuel generalizing curRoutes curEval iterDone batches with
  | zero =>
    simp [heuristicBatchLoop, ← hEval]
  | succ k ih =>
    cases batches with
    | nil =>
      simp [heuristicBatchLoop, ← hEval]
    | cons batch rest =>
      unfold heuristicBatchLoop
      dsimp only
      split_ifs
      · exact ⟨Prod.eta (modelSolve (curRoutes ∪ batch)), congrArg Prod.snd hEval⟩
      · exact ih (curRoutes ∪ batch) (modelSolve (curRoutes ∪ batch)) rfl (iterDone + 1) rest

/-- The returned `(solution, objective)` pair of `heuristicBatchSearch` is the exact solver
evaluation on `activeRoutes`. -/
theorem eval_heuristicBatchSearch_eq {R Sol : Type*} [DecidableEq R]
    (stepLength : ℕ) (threshold : ℝ) (maxIter : ℕ)
    (r1 : Finset R) (rem : List R) (modelSolve : Finset R → Sol × ℝ) :
    let res := heuristicBatchSearch stepLength threshold maxIter r1 rem modelSolve
    (res.solution, res.objective) = modelSolve res.activeRoutes :=
  (eval_heuristicBatchLoop_eq threshold modelSolve r1 (modelSolve r1) rfl 0 maxIter
    (routeBatches stepLength rem)).1

private lemma activeRoutes_heuristicBatchLoop_bounds {R Sol : Type*} [DecidableEq R]
    (threshold : ℝ) (modelSolve : Finset R → Sol × ℝ)
    (curRoutes : Finset R) (curEval : Sol × ℝ) (iterDone fuel : ℕ)
    (batches : List (Finset R)) :
    let res := heuristicBatchLoop threshold modelSolve curRoutes curEval iterDone fuel batches
    curRoutes ⊆ res.prevActiveRoutes ∧
      res.prevActiveRoutes ⊆ res.activeRoutes ∧
      res.activeRoutes ⊆ curRoutes ∪ batches.foldr (· ∪ ·) ∅ := by
  induction fuel generalizing curRoutes curEval iterDone batches with
  | zero =>
    simp [heuristicBatchLoop]
  | succ k ih =>
    cases batches with
    | nil =>
      simp [heuristicBatchLoop]
    | cons batch rest =>
      unfold heuristicBatchLoop
      dsimp only
      split_ifs
      · refine ⟨Finset.Subset.refl _, Finset.subset_union_left, ?_⟩
        simp only [List.foldr_cons, ← Finset.union_assoc]
        exact Finset.subset_union_left
      · obtain ⟨h₁, h₂, h₃⟩ :=
          ih (curRoutes ∪ batch) (modelSolve (curRoutes ∪ batch)) (iterDone + 1) rest
        refine ⟨Finset.subset_union_left.trans h₁, h₂, ?_⟩
        simpa only [List.foldr_cons, ← Finset.union_assoc] using h₃

/-- The returned active route set always contains the initial route set `r1`. -/
theorem subset_activeRoutes_heuristicBatchSearch {R Sol : Type*} [DecidableEq R]
    (stepLength : ℕ) (threshold : ℝ) (maxIter : ℕ)
    (r1 : Finset R) (rem : List R) (modelSolve : Finset R → Sol × ℝ) :
    r1 ⊆ (heuristicBatchSearch stepLength threshold maxIter r1 rem modelSolve).activeRoutes := by
  obtain ⟨h₁, h₂, _⟩ := activeRoutes_heuristicBatchLoop_bounds threshold modelSolve r1
    (modelSolve r1) 0 maxIter (routeBatches stepLength rem)
  exact h₁.trans h₂

/-- The returned active route set is contained in `r1 ∪ rem.toFinset`. -/
theorem activeRoutes_heuristicBatchSearch_subset {R Sol : Type*} [DecidableEq R]
    (stepLength : ℕ) (threshold : ℝ) (maxIter : ℕ)
    (r1 : Finset R) (rem : List R) (modelSolve : Finset R → Sol × ℝ) :
    (heuristicBatchSearch stepLength threshold maxIter r1 rem modelSolve).activeRoutes ⊆
      r1 ∪ rem.toFinset := by
  obtain ⟨_, _, h₃⟩ := activeRoutes_heuristicBatchLoop_bounds threshold modelSolve r1
    (modelSolve r1) 0 maxIter (routeBatches stepLength rem)
  refine h₃.trans (Finset.union_subset_union_right ?_)
  have hfold : ∀ L : List (Finset R), (∀ B ∈ L, B ⊆ rem.toFinset) →
      L.foldr (· ∪ ·) ∅ ⊆ rem.toFinset := by
    intro L hL
    induction L with
    | nil => exact Finset.empty_subset _
    | cons B Bs ih =>
      simp only [List.foldr_cons]
      exact Finset.union_subset (hL B List.mem_cons_self)
        (ih fun B' hB' ↦ hL B' (List.mem_cons_of_mem B hB'))
  exact hfold _ fun _ hB ↦ subset_toFinset_of_mem_routeBatches hB

private lemma card_activeRoutes_heuristicBatchLoop_le {R Sol : Type*} [DecidableEq R]
    (stepLength : ℕ) (threshold : ℝ) (modelSolve : Finset R → Sol × ℝ)
    (curRoutes : Finset R) (curEval : Sol × ℝ) (iterDone fuel : ℕ)
    (batches : List (Finset R))
    (hBatches : ∀ B ∈ batches, B.card ≤ stepLength) :
    (heuristicBatchLoop threshold modelSolve curRoutes curEval iterDone fuel
        batches).activeRoutes.card + iterDone * stepLength ≤
      curRoutes.card +
        (heuristicBatchLoop threshold modelSolve curRoutes curEval iterDone fuel
          batches).iterations * stepLength := by
  induction fuel generalizing curRoutes curEval iterDone batches with
  | zero =>
    simp [heuristicBatchLoop]
  | succ k ih =>
    cases batches with
    | nil =>
      simp [heuristicBatchLoop]
    | cons batch rest =>
      have hBatch : batch.card ≤ stepLength := hBatches batch List.mem_cons_self
      have hRest : ∀ B ∈ rest, B.card ≤ stepLength :=
        fun B hB ↦ hBatches B (List.mem_cons_of_mem batch hB)
      have hUnion : (curRoutes ∪ batch).card ≤ curRoutes.card + stepLength :=
        (Finset.card_union_le curRoutes batch).trans (Nat.add_le_add_left hBatch _)
      unfold heuristicBatchLoop
      dsimp only
      split_ifs
      · simp only [Nat.add_mul, Nat.one_mul]
        omega
      · have hih := ih (curRoutes ∪ batch) (modelSolve (curRoutes ∪ batch)) (iterDone + 1) rest
          hRest
        simp only [Nat.add_mul, Nat.one_mul] at hih
        omega

/-- Each batch-expansion iteration adds at most `stepLength` candidate routes to the active route
set, so the final active route count is bounded by `r1.card + iterations * stepLength`. -/
theorem card_activeRoutes_heuristicBatchSearch_le {R Sol : Type*} [DecidableEq R]
    (stepLength : ℕ) (threshold : ℝ) (maxIter : ℕ)
    (r1 : Finset R) (rem : List R) (modelSolve : Finset R → Sol × ℝ) :
    (heuristicBatchSearch stepLength threshold maxIter r1 rem modelSolve).activeRoutes.card ≤
      r1.card +
        (heuristicBatchSearch stepLength threshold maxIter r1 rem modelSolve).iterations *
          stepLength := by
  have h := card_activeRoutes_heuristicBatchLoop_le stepLength threshold modelSolve r1
    (modelSolve r1) 0 maxIter (routeBatches stepLength rem)
    (fun _ hB ↦ card_le_of_mem_routeBatches hB)
  simpa only [heuristicBatchSearch_def, Nat.zero_mul, Nat.add_zero] using h

private lemma stoppedEarly_heuristicBatchLoop_spec {R Sol : Type*} [DecidableEq R]
    (threshold : ℝ) (modelSolve : Finset R → Sol × ℝ)
    (curRoutes : Finset R) (curEval : Sol × ℝ) (iterDone fuel : ℕ)
    (batches : List (Finset R)) :
    let res := heuristicBatchLoop threshold modelSolve curRoutes curEval iterDone fuel batches
    (res.stoppedEarly = true →
        |res.objective - res.prevObjective| < threshold * |res.prevObjective|) ∧
      (res.stoppedEarly = false → res.iterations = iterDone + min fuel batches.length) := by
  induction fuel generalizing curRoutes curEval iterDone batches with
  | zero =>
    simp [heuristicBatchLoop]
  | succ k ih =>
    cases batches with
    | nil =>
      simp [heuristicBatchLoop]
    | cons batch rest =>
      unfold heuristicBatchLoop
      dsimp only
      split_ifs with hstop
      · exact ⟨fun _ ↦ hstop, fun h ↦ by simp at h⟩
      · obtain ⟨h₁, h₂⟩ :=
          ih (curRoutes ∪ batch) (modelSolve (curRoutes ∪ batch)) (iterDone + 1) rest
        refine ⟨h₁, fun hfalse ↦ ?_⟩
        have heq := h₂ hfalse
        simp only [List.length_cons]
        omega

/-- Early-stopping accuracy certificate: whenever `stoppedEarly = true`, the returned objective
differs from the preceding iteration's objective by strictly less than
`threshold * |prevObjective|`. -/
theorem abs_objective_sub_lt_of_stoppedEarly {R Sol : Type*} [DecidableEq R]
    {stepLength : ℕ} {threshold : ℝ} {maxIter : ℕ}
    {r1 : Finset R} {rem : List R} {modelSolve : Finset R → Sol × ℝ}
    (hStop :
      (heuristicBatchSearch stepLength threshold maxIter r1 rem modelSolve).stoppedEarly = true) :
    let res := heuristicBatchSearch stepLength threshold maxIter r1 rem modelSolve
    |res.objective - res.prevObjective| < threshold * |res.prevObjective| :=
  (stoppedEarly_heuristicBatchLoop_spec threshold modelSolve r1 (modelSolve r1) 0 maxIter
    (routeBatches stepLength rem)).1 hStop

/-- Whenever Step 3 terminates strictly before exhausting both `maxIter` and the available route
batches, it must have triggered the relative stabilization certificate. -/
theorem abs_objective_sub_lt_of_lt_maxIter_and_batches {R Sol : Type*} [DecidableEq R]
    {stepLength : ℕ} {threshold : ℝ} {maxIter : ℕ}
    {r1 : Finset R} {rem : List R} {modelSolve : Finset R → Sol × ℝ}
    (hIter : (heuristicBatchSearch stepLength threshold maxIter r1 rem modelSolve).iterations <
      maxIter)
    (hBatches : (heuristicBatchSearch stepLength threshold maxIter r1 rem modelSolve).iterations <
      (routeBatches stepLength rem).length) :
    let res := heuristicBatchSearch stepLength threshold maxIter r1 rem modelSolve
    |res.objective - res.prevObjective| < threshold * |res.prevObjective| := by
  dsimp only
  rcases hbool :
      (heuristicBatchSearch stepLength threshold maxIter r1 rem modelSolve).stoppedEarly with
    _ | _
  · have heq := (stoppedEarly_heuristicBatchLoop_spec threshold modelSolve r1 (modelSolve r1) 0
      maxIter (routeBatches stepLength rem)).2 hbool
    have hlt : (heuristicBatchSearch stepLength threshold maxIter r1 rem modelSolve).iterations <
        min maxIter (routeBatches stepLength rem).length :=
      lt_min hIter hBatches
    rw [← heuristicBatchSearch_def] at heq
    omega
  · exact abs_objective_sub_lt_of_stoppedEarly hbool

/-- Under an exact minimization MILP solver (expanding the feasible route set never increases the
minimum net cost), the objective returned by Step 3 is sandwiched between the full-set optimum on
`r1 ∪ rem.toFinset` and the initial-set optimum on `r1`. -/
theorem objective_heuristicBatchSearch_bounds_of_antitone {R Sol : Type*} [DecidableEq R]
    (stepLength : ℕ) (threshold : ℝ) (maxIter : ℕ)
    (r1 : Finset R) (rem : List R) (modelSolve : Finset R → Sol × ℝ)
    (hMono : ∀ A B : Finset R, A ⊆ B → (modelSolve B).2 ≤ (modelSolve A).2) :
    (modelSolve (r1 ∪ rem.toFinset)).2 ≤
        (heuristicBatchSearch stepLength threshold maxIter r1 rem modelSolve).objective ∧
      (heuristicBatchSearch stepLength threshold maxIter r1 rem modelSolve).objective ≤
        (modelSolve r1).2 := by
  have heval := congrArg Prod.snd
    (eval_heuristicBatchSearch_eq stepLength threshold maxIter r1 rem modelSolve)
  dsimp only at heval
  rw [heval]
  exact ⟨hMono _ _ (activeRoutes_heuristicBatchSearch_subset stepLength threshold maxIter r1 rem
      modelSolve),
    hMono _ _ (subset_activeRoutes_heuristicBatchSearch stepLength threshold maxIter r1 rem
      modelSolve)⟩

/-- Total MILP solver cost accumulated along the Step-3 batch-expansion loop `heuristicBatchLoop`
for a route-set-cardinality cost function `T : ℕ → ℝ`, summing `T curRoutes.card` at each solver
invocation (`1 + iterations` calls in total). -/
noncomputable def heuristicBatchLoopSolverCost {R Sol : Type*} [DecidableEq R]
    (T : ℕ → ℝ) (threshold : ℝ) (modelSolve : Finset R → Sol × ℝ)
    (curRoutes : Finset R) (curEval : Sol × ℝ) :
    ℕ → List (Finset R) → ℝ
  | 0, _ => T curRoutes.card
  | _ + 1, [] => T curRoutes.card
  | k + 1, batch :: rest =>
    let nextRoutes := curRoutes ∪ batch
    let nextEval := modelSolve nextRoutes
    if |nextEval.2 - curEval.2| < threshold * |curEval.2| then
      T curRoutes.card + T nextRoutes.card
    else
      T curRoutes.card + heuristicBatchLoopSolverCost T threshold modelSolve nextRoutes nextEval k
        rest

/-- Total MILP solver cost accumulated across all `1 + iterations` solver invocations in Step 3 of
the heuristic route search (`heuristicBatchSearch`) when solving a MILP with `s` routes incurs time
cost `T s`. -/
noncomputable def heuristicBatchSolverCost {R Sol : Type*} [DecidableEq R]
    (T : ℕ → ℝ) (stepLength : ℕ) (threshold : ℝ) (maxIter : ℕ)
    (r1 : Finset R) (rem : List R) (modelSolve : Finset R → Sol × ℝ) : ℝ :=
  heuristicBatchLoopSolverCost T threshold modelSolve r1 (modelSolve r1) maxIter
    (routeBatches stepLength rem)

/-- Definitional unfolding of `heuristicBatchSolverCost`. -/
theorem heuristicBatchSolverCost_def {R Sol : Type*} [DecidableEq R]
    (T : ℕ → ℝ) (stepLength : ℕ) (threshold : ℝ) (maxIter : ℕ)
    (r1 : Finset R) (rem : List R) (modelSolve : Finset R → Sol × ℝ) :
    heuristicBatchSolverCost T stepLength threshold maxIter r1 rem modelSolve =
      heuristicBatchLoopSolverCost T threshold modelSolve r1 (modelSolve r1) maxIter
        (routeBatches stepLength rem) := by
  rfl

private lemma heuristicBatchLoopSolverCost_le {R Sol : Type*} [DecidableEq R]
    (T : ℕ → ℝ) (hT : Monotone T) (stepLength : ℕ) (threshold : ℝ)
    (modelSolve : Finset R → Sol × ℝ) :
    ∀ (fuel : ℕ) (curRoutes : Finset R) (curEval : Sol × ℝ) (iterDone : ℕ)
      (batches : List (Finset R)),
      (∀ B ∈ batches, B.card ≤ stepLength) →
      heuristicBatchLoopSolverCost T threshold modelSolve curRoutes curEval fuel batches ≤
        ∑ i ∈ Finset.range
            ((heuristicBatchLoop threshold modelSolve curRoutes curEval iterDone fuel
              batches).solverCalls - iterDone),
          T (curRoutes.card + i * stepLength)
  | 0, curRoutes, curEval, iterDone, batches, _ => by
    simp [heuristicBatchLoopSolverCost, heuristicBatchLoop]
  | k + 1, curRoutes, curEval, iterDone, [], _ => by
    simp [heuristicBatchLoopSolverCost, heuristicBatchLoop]
  | k + 1, curRoutes, curEval, iterDone, batch :: rest, hBatches => by
    have hBatch : batch.card ≤ stepLength := hBatches batch List.mem_cons_self
    have hRest : ∀ B ∈ rest, B.card ≤ stepLength :=
      fun B hB ↦ hBatches B (List.mem_cons_of_mem batch hB)
    have hCard : (curRoutes ∪ batch).card ≤ curRoutes.card + stepLength :=
      (Finset.card_union_le curRoutes batch).trans (Nat.add_le_add_left hBatch _)
    unfold heuristicBatchLoopSolverCost heuristicBatchLoop
    dsimp only
    split_ifs
    · have hDiff : 1 + (iterDone + 1) - iterDone = 2 := by omega
      rw [hDiff, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul]
      exact add_le_add le_rfl (hT hCard)
    · have hih := heuristicBatchLoopSolverCost_le T hT stepLength threshold modelSolve k
        (curRoutes ∪ batch) (modelSolve (curRoutes ∪ batch)) (iterDone + 1) rest hRest
      have hCalls :
          iterDone + 1 ≤
            (heuristicBatchLoop threshold modelSolve (curRoutes ∪ batch)
              (modelSolve (curRoutes ∪ batch)) (iterDone + 1) k rest).solverCalls := by
        rw [solverCalls_heuristicBatchLoop]
        have hIter := iterDone_le_heuristicBatchLoop_iterations threshold modelSolve
          (curRoutes ∪ batch) (modelSolve (curRoutes ∪ batch)) (iterDone + 1) k rest
        omega
      set n :=
        (heuristicBatchLoop threshold modelSolve (curRoutes ∪ batch)
          (modelSolve (curRoutes ∪ batch)) (iterDone + 1) k rest).solverCalls - (iterDone + 1)
      have hSplit :
          (heuristicBatchLoop threshold modelSolve (curRoutes ∪ batch)
            (modelSolve (curRoutes ∪ batch)) (iterDone + 1) k rest).solverCalls - iterDone =
            n + 1 := by
        omega
      rw [hSplit, Finset.sum_range_succ']
      simp only [Nat.zero_mul, Nat.add_zero]
      rw [add_comm (∑ x ∈ Finset.range n, T (curRoutes.card + (x + 1) * stepLength))]
      refine add_le_add le_rfl ?_
      refine hih.trans (Finset.sum_le_sum fun i _ ↦ hT ?_)
      have hMul : (curRoutes ∪ batch).card + i * stepLength ≤
          curRoutes.card + stepLength + i * stepLength := Nat.add_le_add_right hCard _
      calc
        (curRoutes ∪ batch).card + i * stepLength ≤ curRoutes.card + stepLength + i * stepLength :=
          hMul
        _ = curRoutes.card + (i + 1) * stepLength := by ring

/-- Step-3 MILP solver time-complexity bound (Section 5, `Arxiv_Draft.tex:549-550`): for any
monotone solver cost `T : ℕ → ℝ`, the cumulative solver cost across all Step-3 MILP calls is
bounded above by `∑ i ∈ Finset.range res.solverCalls, T (r1.card + i * stepLength)`. -/
theorem solverCost_heuristicBatchSearch_le {R Sol : Type*} [DecidableEq R]
    (T : ℕ → ℝ) (hT : Monotone T) (stepLength : ℕ) (threshold : ℝ) (maxIter : ℕ)
    (r1 : Finset R) (rem : List R) (modelSolve : Finset R → Sol × ℝ) :
    heuristicBatchSolverCost T stepLength threshold maxIter r1 rem modelSolve ≤
      ∑ i ∈ Finset.range
          (heuristicBatchSearch stepLength threshold maxIter r1 rem modelSolve).solverCalls,
        T (r1.card + i * stepLength) := by
  have h := heuristicBatchLoopSolverCost_le T hT stepLength threshold modelSolve maxIter r1
    (modelSolve r1) 0 (routeBatches stepLength rem) (fun _ hB ↦ card_le_of_mem_routeBatches hB)
  simpa only [heuristicBatchSolverCost_def, heuristicBatchSearch_def, Nat.sub_zero] using h

/-- For any nonnegative monotone solver cost `T : ℕ → ℝ`, the cumulative Step-3 MILP solver cost is
bounded by the `maxIter`-capped horizon
`∑ i ∈ Finset.range (1 + maxIter), T (r1.card + i * stepLength)`. -/
theorem solverCost_heuristicBatchSearch_le_maxIter {R Sol : Type*} [DecidableEq R]
    (T : ℕ → ℝ) (hT : Monotone T) (hNonneg : ∀ n, 0 ≤ T n)
    (stepLength : ℕ) (threshold : ℝ) (maxIter : ℕ)
    (r1 : Finset R) (rem : List R) (modelSolve : Finset R → Sol × ℝ) :
    heuristicBatchSolverCost T stepLength threshold maxIter r1 rem modelSolve ≤
      ∑ i ∈ Finset.range (1 + maxIter), T (r1.card + i * stepLength) := by
  refine (solverCost_heuristicBatchSearch_le T hT stepLength threshold maxIter r1 rem
    modelSolve).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono
      (solverCalls_heuristicBatchSearch_le stepLength threshold maxIter r1 rem modelSolve))
    (fun _ _ _ ↦ hNonneg _)

/-- Complete three-step Heuristic Route Search Algorithm (Section 5, Algorithm 1,
`Arxiv_Draft.tex:552-586`) specialized to cyclic routes `CyclicRoute N`
over a finite trade-lane set `N`: compute route ballast ratios, sort in ascending ballast ratio,
select the greedy lane-covering initial set `R₁`, and perform batch-wise MILP route expansion on
`R₀ \ R₁`. -/
noncomputable def heuristicRouteSearch {N Sol : Type*} [Fintype N] [DecidableEq N]
    (laneLen : N → ℝ) (routeDist : CyclicRoute N → ℝ)
    (stepLength : ℕ) (threshold : ℝ) (maxIter : ℕ)
    (routes : List (CyclicRoute N)) (modelSolve : Finset (CyclicRoute N) → Sol × ℝ) :
    BatchSearchResult (CyclicRoute N) Sol :=
  let r0 := sortRoutesByBallast (fun r ↦ routeBallastRatio laneLen r.lanes (routeDist r)) routes
  let r1List := selectInitialRoutes CyclicRoute.lanes r0
  let rem := r0.filter (fun r ↦ r ∉ r1List)
  heuristicBatchSearch stepLength threshold maxIter r1List.toFinset rem modelSolve

/-- The complete three-step `heuristicRouteSearch` over `CyclicRoute N` invokes the MILP solver at
most `1 + maxIter` times and, under an exact minimization solver, achieves an objective between the
full-route optimum and the greedy initial-route optimum. -/
theorem heuristicRouteSearch_spec {N Sol : Type*} [Fintype N] [DecidableEq N]
    (laneLen : N → ℝ) (routeDist : CyclicRoute N → ℝ)
    (stepLength : ℕ) (threshold : ℝ) (maxIter : ℕ)
    (routes : List (CyclicRoute N)) (modelSolve : Finset (CyclicRoute N) → Sol × ℝ)
    (hMono : ∀ A B : Finset (CyclicRoute N), A ⊆ B → (modelSolve B).2 ≤ (modelSolve A).2) :
    let res := heuristicRouteSearch laneLen routeDist stepLength threshold maxIter routes modelSolve
    res.solverCalls ≤ 1 + maxIter ∧
      res.activeRoutes ⊆ routes.toFinset ∧
      (modelSolve routes.toFinset).2 ≤ res.objective := by
  dsimp only [heuristicRouteSearch]
  set r0 := sortRoutesByBallast (fun r ↦ routeBallastRatio laneLen r.lanes (routeDist r)) routes
  set r1List := selectInitialRoutes CyclicRoute.lanes r0
  set rem := r0.filter (fun r ↦ r ∉ r1List)
  have hunion : r1List.toFinset ∪ rem.toFinset = routes.toFinset := by
    ext r
    simp only [Finset.mem_union, List.mem_toFinset, rem, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (hr1 | ⟨hr0, _⟩)
      · exact (mem_sortRoutesByBallast.mp (selectInitialRoutes_subset _ _ hr1))
      · exact mem_sortRoutesByBallast.mp hr0
    · intro hr
      by_cases hr1 : r ∈ r1List
      · exact Or.inl hr1
      · exact Or.inr ⟨mem_sortRoutesByBallast.mpr hr, hr1⟩
  have hsub := activeRoutes_heuristicBatchSearch_subset stepLength threshold maxIter
    r1List.toFinset rem modelSolve
  rw [hunion] at hsub
  have hbds := objective_heuristicBatchSearch_bounds_of_antitone stepLength threshold maxIter
    r1List.toFinset rem modelSolve hMono
  rw [hunion] at hbds
  exact ⟨solverCalls_heuristicBatchSearch_le stepLength threshold maxIter r1List.toFinset rem
      modelSolve,
    hsub, hbds.1⟩

/-- Concrete non-vacuity witness instantiating `heuristicRouteSearch` and
`heuristicRouteSearch_spec` on the Section 5 three-lane example (`Arxiv_Draft.tex:541`, where
`0, 1, 2` in `Fin 3` represent lanes `1, 2, 3`, giving routes `{1, 2}`, `{2}`, `{1}`, `{0, 1, 2}`,
`{0, 1}`, `{0, 2}`, with `stepLength = 1`, `threshold = 5 / 100`, `maxIter = 3`) and a concrete
monotone cost solver `modelSolve`. -/
theorem heuristicRouteSearch_three_lane_witness :
    let r12 : CyclicRoute (Fin 3) := CyclicRoute.mk [1, 2] (by decide) (by decide)
    let r2 : CyclicRoute (Fin 3) := CyclicRoute.mk [2] (by decide) (by decide)
    let r1 : CyclicRoute (Fin 3) := CyclicRoute.mk [1] (by decide) (by decide)
    let r012 : CyclicRoute (Fin 3) := CyclicRoute.mk [0, 1, 2] (by decide) (by decide)
    let r01 : CyclicRoute (Fin 3) := CyclicRoute.mk [0, 1] (by decide) (by decide)
    let r02 : CyclicRoute (Fin 3) := CyclicRoute.mk [0, 2] (by decide) (by decide)
    let routes : List (CyclicRoute (Fin 3)) := [r12, r2, r1, r012, r01, r02]
    let laneLen : Fin 3 → ℝ := fun _ ↦ 1
    let routeDist : CyclicRoute (Fin 3) → ℝ := fun r ↦
      if r.lanes = {1, 2} then 5 / 2
      else if r.lanes = {2} then 4 / 3
      else if r.lanes = {1} then 10 / 7
      else if r.lanes = {0, 1, 2} then 5
      else if r.lanes = {0, 1} then 4
      else 5
    let modelSolve : Finset (CyclicRoute (Fin 3)) → Finset (CyclicRoute (Fin 3)) × ℝ :=
      fun S ↦ (S, 100 - ∑ r ∈ S, (r.lanes.card : ℝ))
    let res := heuristicRouteSearch laneLen routeDist 1 (5 / 100) 3 routes modelSolve
    routes.map CyclicRoute.lanes =
        [({1, 2} : Finset (Fin 3)), {2}, {1}, {0, 1, 2}, {0, 1}, {0, 2}] ∧
      coveredLanes CyclicRoute.lanes routes = Finset.univ ∧
      routes.Pairwise
        (fun a b ↦ routeBallastRatio laneLen a.lanes (routeDist a) <
          routeBallastRatio laneLen b.lanes (routeDist b)) ∧
      res.solverCalls ≤ 4 ∧
      res.activeRoutes ⊆ routes.toFinset ∧
      (modelSolve routes.toFinset).2 ≤ res.objective := by
  intro r12 r2 r1 r012 r01 r02 routes laneLen routeDist modelSolve res
  have hl12 : r12.lanes = ({1, 2} : Finset (Fin 3)) := by
    simp only [r12, CyclicRoute.lanes_mk]
    decide
  have hl2 : r2.lanes = ({2} : Finset (Fin 3)) := by
    simp only [r2, CyclicRoute.lanes_mk]
    decide
  have hl1 : r1.lanes = ({1} : Finset (Fin 3)) := by
    simp only [r1, CyclicRoute.lanes_mk]
    decide
  have hl012 : r012.lanes = ({0, 1, 2} : Finset (Fin 3)) := by
    simp only [r012, CyclicRoute.lanes_mk]
    decide
  have hl01 : r01.lanes = ({0, 1} : Finset (Fin 3)) := by
    simp only [r01, CyclicRoute.lanes_mk]
    decide
  have hl02 : r02.lanes = ({0, 2} : Finset (Fin 3)) := by
    simp only [r02, CyclicRoute.lanes_mk]
    decide
  have hMap :
      routes.map CyclicRoute.lanes =
        [({1, 2} : Finset (Fin 3)), {2}, {1}, {0, 1, 2}, {0, 1}, {0, 2}] := by
    simp only [routes, List.map_cons, List.map_nil, hl12, hl2, hl1, hl012, hl01, hl02]
  have hCov : coveredLanes CyclicRoute.lanes routes = Finset.univ := by
    simp only [coveredLanes_cons, coveredLanes_nil, routes, hl12, hl2, hl1, hl012, hl01, hl02]
    decide
  have hBal :
      ∀ r : CyclicRoute (Fin 3),
        routeBallastRatio laneLen r.lanes (routeDist r) =
          1 - (r.lanes.card : ℝ) / routeDist r := by
    intro r
    rw [routeBallastRatio_def]
    simp only [laneLen, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hb12 : routeBallastRatio laneLen r12.lanes (routeDist r12) = 1 / 5 := by
    rw [hBal]
    dsimp only [routeDist]
    rw [hl12, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      show ({1, 2} : Finset (Fin 3)).card = 2 from by decide]
    norm_num
  have hb2 : routeBallastRatio laneLen r2.lanes (routeDist r2) = 1 / 4 := by
    rw [hBal]
    dsimp only [routeDist]
    rw [hl2, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      show ({2} : Finset (Fin 3)).card = 1 from by decide]
    norm_num
  have hb1 : routeBallastRatio laneLen r1.lanes (routeDist r1) = 3 / 10 := by
    rw [hBal]
    dsimp only [routeDist]
    rw [hl1, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      show ({1} : Finset (Fin 3)).card = 1 from by decide]
    norm_num
  have hb012 : routeBallastRatio laneLen r012.lanes (routeDist r012) = 2 / 5 := by
    rw [hBal]
    dsimp only [routeDist]
    rw [hl012, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      show ({0, 1, 2} : Finset (Fin 3)).card = 3 from by decide]
    norm_num
  have hb01 : routeBallastRatio laneLen r01.lanes (routeDist r01) = 1 / 2 := by
    rw [hBal]
    dsimp only [routeDist]
    rw [hl01, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      show ({0, 1} : Finset (Fin 3)).card = 2 from by decide]
    norm_num
  have hb02 : routeBallastRatio laneLen r02.lanes (routeDist r02) = 3 / 5 := by
    rw [hBal]
    dsimp only [routeDist]
    rw [hl02, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      show ({0, 2} : Finset (Fin 3)).card = 2 from by decide]
    norm_num
  have hPW :
      routes.Pairwise
        (fun a b ↦ routeBallastRatio laneLen a.lanes (routeDist a) <
          routeBallastRatio laneLen b.lanes (routeDist b)) := by
    dsimp only [routes]
    simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    rw [hb12, hb2, hb1, hb012, hb01, hb02]
    norm_num
  have hMono :
      ∀ A B : Finset (CyclicRoute (Fin 3)), A ⊆ B → (modelSolve B).2 ≤ (modelSolve A).2 := by
    intro A B hAB
    dsimp only [modelSolve]
    linarith [Finset.sum_le_sum_of_subset_of_nonneg hAB
      (fun r _ _ ↦ (Nat.cast_nonneg r.lanes.card : (0 : ℝ) ≤ (r.lanes.card : ℝ)))]
  have hSpec := heuristicRouteSearch_spec laneLen routeDist 1 (5 / 100) 3 routes modelSolve hMono
  exact ⟨hMap, hCov, hPW, hSpec.1, hSpec.2.1, hSpec.2.2⟩

end HeuristicSearch

/-! ### 4. Scale-Invariant Normalized Deviation Metric -/

section NormalizedDeviation

/-- Scale-invariant normalized deviation (Section 6.2 under `\label{sec:case_study}`,
`Arxiv_Draft.tex:737`) between heuristic and exact cost/revenue pairs:
`(|costHeur - costExact| + |revHeur - revExact|) / (costExact + revExact)`. -/
noncomputable def normalizedDeviation (costHeur revHeur costExact revExact : ℝ) : ℝ :=
  (|costHeur - costExact| + |revHeur - revExact|) / (costExact + revExact)

/-- Definitional unfolding of `normalizedDeviation`. -/
theorem normalizedDeviation_def (costHeur revHeur costExact revExact : ℝ) :
    normalizedDeviation costHeur revHeur costExact revExact =
      (|costHeur - costExact| + |revHeur - revExact|) / (costExact + revExact) := by
  rfl

@[simp, grind =]
theorem normalizedDeviation_apply (costHeur revHeur costExact revExact : ℝ) :
    normalizedDeviation costHeur revHeur costExact revExact =
      (|costHeur - costExact| + |revHeur - revExact|) / (costExact + revExact) := by
  rfl

/-- Nonnegativity of `normalizedDeviation` when `0 < costExact + revExact`. -/
theorem normalizedDeviation_nonneg {costHeur revHeur costExact revExact : ℝ}
    (hDenom : 0 < costExact + revExact) :
    0 ≤ normalizedDeviation costHeur revHeur costExact revExact := by
  rw [normalizedDeviation_def]
  exact div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hDenom.le

/-- For `0 < costExact + revExact`, `normalizedDeviation` vanishes if and only if both cost and
revenue match the exact solution. -/
theorem normalizedDeviation_eq_zero_iff {costHeur revHeur costExact revExact : ℝ}
    (hDenom : 0 < costExact + revExact) :
    normalizedDeviation costHeur revHeur costExact revExact = 0 ↔
      costHeur = costExact ∧ revHeur = revExact := by
  rw [normalizedDeviation_def, div_eq_zero_iff, or_iff_left hDenom.ne']
  constructor
  · intro hsum
    have h₁ : |costHeur - costExact| = 0 :=
      le_antisymm (by linarith [abs_nonneg (revHeur - revExact)]) (abs_nonneg _)
    have h₂ : |revHeur - revExact| = 0 :=
      le_antisymm (by linarith [abs_nonneg (costHeur - costExact)]) (abs_nonneg _)
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp h₁), sub_eq_zero.mp (abs_eq_zero.mp h₂)⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Positive-rescaling invariance of `normalizedDeviation`: multiplying all monetary terms by any
`α > 0` leaves the metric unchanged. -/
theorem normalizedDeviation_smul_pos {α : ℝ} (hα : 0 < α)
    (costHeur revHeur costExact revExact : ℝ) :
    normalizedDeviation (α * costHeur) (α * revHeur) (α * costExact) (α * revExact) =
      normalizedDeviation costHeur revHeur costExact revExact := by
  rw [normalizedDeviation_def, normalizedDeviation_def]
  have hc : |α * costHeur - α * costExact| = α * |costHeur - costExact| := by
    rw [← mul_sub, abs_mul, abs_of_pos hα]
  have hr : |α * revHeur - α * revExact| = α * |revHeur - revExact| := by
    rw [← mul_sub, abs_mul, abs_of_pos hα]
  rw [hc, hr, ← mul_add, ← mul_add, mul_div_mul_left _ _ hα.ne']

/-- The absolute error in net cost `(cost - revenue)` is bounded above by
`(costExact + revExact) * normalizedDeviation`. -/
theorem abs_netCost_sub_le_normalizedDeviation {costHeur revHeur costExact revExact : ℝ}
    (hDenom : 0 < costExact + revExact) :
    |(costHeur - revHeur) - (costExact - revExact)| ≤
      (costExact + revExact) * normalizedDeviation costHeur revHeur costExact revExact := by
  rw [normalizedDeviation_def, mul_div_cancel₀ _ hDenom.ne']
  have hsplit :
      (costHeur - revHeur) - (costExact - revExact) =
        (costHeur - costExact) - (revHeur - revExact) := by
    ring
  rw [hsplit]
  exact abs_sub (costHeur - costExact) (revHeur - revExact)

/-- Verification of Section 6.2's motivating numerical example (under `\label{sec:case_study}`,
`Arxiv_Draft.tex:736-737`): when exact cost is `1.01 * 10^8`, exact revenue is `1.00 * 10^8`,
heuristic cost is `1.00 * 10^8`, and heuristic revenue is `1.00 * 10^8`, the naive relative net-cost
error equals `1` (`100%`), whereas `normalizedDeviation` equals `1 / 201 < 5 / 1000` (`< 0.5%`). -/
theorem section6_motivating_deviation_example :
    let cE : ℝ := 1.01 * 10 ^ 8
    let rE : ℝ := 1.00 * 10 ^ 8
    let cH : ℝ := 1.00 * 10 ^ 8
    let rH : ℝ := 1.00 * 10 ^ 8
    |((cH - rH) - (cE - rE))| / |cE - rE| = 1 ∧
      normalizedDeviation cH rH cE rE = 1 / 201 ∧
      normalizedDeviation cH rH cE rE < 5 / 1000 := by
  dsimp only
  rw [normalizedDeviation_def]
  norm_num

end NormalizedDeviation

end Papers.arxiv_2511_14471
