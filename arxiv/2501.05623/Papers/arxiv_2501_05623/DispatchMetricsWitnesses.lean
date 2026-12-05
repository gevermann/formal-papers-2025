module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo E. Constante-Flores, Can Li, "A
   Quadratically-Constrained Convex Approximation for the AC Optimal Power Flow",
   arXiv:2501.05623, https://arxiv.org/abs/2501.05623. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05623.DispatchMetrics

/-!
# Two-Bus Witnesses for Taylor Linearization, SOC Relaxation, and Dispatch Metrics

This module provides concrete non-vacuity and sharpness witnesses on the two-bus resistive-inductive
transmission network `twoBusGrid` for the comparative formulations and dispatch metrics defined in
`Papers.«arxiv-2501.05623».DispatchMetrics`, proved under standard Lean axioms:

1. **Taylor linearization (`TS`) non-inner-approximation**: `twoBusTSWitness` satisfies the
   flat-start `(1, 0)` first-order Taylor constraints `tsFeasibleSet` while violating exact
   diagonal voltage lifting (`cDiag 1 = 27 / 25 ≠ 29 / 25`), proving that `tsFeasibleSet` is not
   contained in `acFeasibleSet`.
2. **Strict Jabr `SOC` outer relaxation and optimality attainment**: `twoBusSOCStrictWitness`
   belongs to `socFeasibleSet twoBusGrid` and lies in the topological interior of
   `ProperCone.rotatedSecondOrderCone`, proving strict containment
   `acFeasibleSet twoBusGrid ⊂ socFeasibleSet twoBusGrid`, together with unconditional SOC and
   joint SOC/AC optimality attainment on `twoBusGrid`.
3. **Branch-loss positivity, projection non-vacuity, and positive distance to feasibility**: every
   AC-feasible state on `twoBusGrid` requires active generation strictly above `6 / 25` and has
   strictly positive cost, yielding concrete zero-metric AC-optimal self-projection and strictly
   positive root-mean-square distance to feasibility for any Euclidean projection of
   `twoBusTSWitness.pGen`.

## Main declarations

- `Papers.«arxiv-2501.05623».twoBusTSWitness`,
  `Papers.«arxiv-2501.05623».twoBusTSWitness_mem_tsFeasibleSet`,
  `Papers.«arxiv-2501.05623».twoBusTSWitness_not_mem_acFeasibleSet`,
  `Papers.«arxiv-2501.05623».not_subset_tsFeasibleSet_acFeasibleSet_twoBusGrid`.
- `Papers.«arxiv-2501.05623».twoBusSOCStrictWitness`,
  `Papers.«arxiv-2501.05623».twoBusSOCStrictWitness_mem_socFeasibleSet`,
  `Papers.«arxiv-2501.05623».twoBusSOCStrictWitness_cBranch_sq_add_sBranch_sq_lt`,
  `Papers.«arxiv-2501.05623».twoBusSOCStrictWitness_mem_interior_rotatedSecondOrderCone`,
  `Papers.«arxiv-2501.05623».twoBusSOCStrictWitness_not_mem_acFeasibleSet`,
  `Papers.«arxiv-2501.05623».acFeasibleSet_ssubset_socFeasibleSet_twoBusGrid`,
  `Papers.«arxiv-2501.05623».exists_isSOCOptimal_twoBusGrid`,
  `Papers.«arxiv-2501.05623».exists_isSOCOptimal_and_isACOptimal_twoBusGrid`.
- `Papers.«arxiv-2501.05623».pGen_gt_demand_of_mem_acFeasibleSet_twoBusGrid`,
  `Papers.«arxiv-2501.05623».acObjective_pos_of_mem_acFeasibleSet_twoBusGrid`,
  `Papers.«arxiv-2501.05623».exists_isProjectedDispatch_twoBusGrid`,
  `Papers.«arxiv-2501.05623».exists_optimal_projectedDispatch_zero_metrics_twoBusGrid`,
  `Papers.«arxiv-2501.05623».distanceToFeasibility_pos_twoBusTSWitness`,
  `Papers.«arxiv-2501.05623».exists_projectedDispatch_distanceToFeasibility_pos_twoBusTSWitness`.

## Source correspondence

Instantiates the comparative baseline models and evaluation metrics from Section III.A–III.B
(lines 336–412, `\label{eq:proj}`) of `main.tex` on the concrete
two-bus resistive-inductive grid `twoBusGrid`.
-/

@[expose] public section

namespace Papers.arxiv_2501_05623

/-! ### Concrete witnesses and sharpness counterexamples on `twoBusGrid` -/

section TwoBusWitnesses

private lemma twoBusGrid_genBus (u : Unit) : twoBusGrid.genBus u = 0 := rfl
private lemma twoBusGrid_busFrom (u : Unit) : twoBusGrid.busFrom u = 0 := rfl
private lemma twoBusGrid_busTo (u : Unit) : twoBusGrid.busTo u = 1 := rfl
private lemma twoBusGrid_gSh (i : Fin 2) : twoBusGrid.gSh i = 0 := rfl
private lemma twoBusGrid_bSh (i : Fin 2) : twoBusGrid.bSh i = 0 := rfl
private lemma twoBusGrid_pDemand (i : Fin 2) :
    twoBusGrid.pDemand i = if i = 0 then 0 else 6 / 25 := rfl
private lemma twoBusGrid_qDemand (i : Fin 2) :
    twoBusGrid.qDemand i = if i = 0 then 0 else -(8 / 25) := rfl
private lemma twoBusGrid_vMin (i : Fin 2) : twoBusGrid.vMin i = 9 / 10 := rfl
private lemma twoBusGrid_vMax (i : Fin 2) : twoBusGrid.vMax i = 11 / 10 := rfl
private lemma twoBusGrid_gSeries (u : Unit) : twoBusGrid.gSeries u = 1 := rfl
private lemma twoBusGrid_bSeries (u : Unit) : twoBusGrid.bSeries u = -1 := rfl
private lemma twoBusGrid_bLineSh (u : Unit) : twoBusGrid.bLineSh u = 0 := rfl
private lemma twoBusGrid_tap (u : Unit) : twoBusGrid.tap u = 1 := rfl
private lemma twoBusGrid_sMax (u : Unit) : twoBusGrid.sMax u = 2 := rfl
private lemma twoBusGrid_pMin (u : Unit) : twoBusGrid.pMin u = 0 := rfl
private lemma twoBusGrid_pMax (u : Unit) : twoBusGrid.pMax u = 2 := rfl
private lemma twoBusGrid_qMin (u : Unit) : twoBusGrid.qMin u = -2 := rfl
private lemma twoBusGrid_qMax (u : Unit) : twoBusGrid.qMax u = 2 := rfl
private lemma twoBusGrid_genCost (u : Unit) (p : ℝ) :
    twoBusGrid.genCost u p = p ^ 2 + 10 * p := rfl

/-- Explicit state on `twoBusGrid` feasible for the flat-voltage `(1, 0)` Taylor series (`TS`)
linearization, exhibiting lossless active dispatch `pGen () = 6 / 25` and diagonal underestimation
`cDiag 1 = 27 / 25 < 29 / 25 = (26 / 25) ^ 2 + (-7 / 25) ^ 2`. -/
noncomputable def twoBusTSWitness : ACState (Fin 2) Unit Unit where
  pGen _ := 6 / 25
  qGen _ := -(8 / 25)
  pFr _ := 6 / 25
  qFr _ := -(8 / 25)
  pTo _ := -(6 / 25)
  qTo _ := 8 / 25
  cDiag i := if i = 0 then 1 else 27 / 25
  cBranch _ := 26 / 25
  sBranch _ := -(7 / 25)
  vRe i := if i = 0 then 1 else 26 / 25
  vIm i := if i = 0 then 0 else -(7 / 25)

/-- `twoBusTSWitness` belongs to the flat-start Taylor series feasible region
`tsFeasibleSet twoBusGrid (fun _ ↦ 1) (fun _ ↦ 0)`. -/
theorem twoBusTSWitness_mem_tsFeasibleSet :
    twoBusTSWitness ∈ tsFeasibleSet twoBusGrid (fun _ ↦ 1) (fun _ ↦ 0) := by
  refine ⟨⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro i; rw [nodalGenActive_eq_sum_filter, nodalBranchActiveOut_eq_sum_filter]
    fin_cases i <;> simp [twoBusTSWitness, twoBusGrid_genBus, twoBusGrid_busFrom,
      twoBusGrid_busTo, twoBusGrid_pDemand, twoBusGrid_gSh]
  · intro i; rw [nodalGenReactive_eq_sum_filter, nodalBranchReactiveOut_eq_sum_filter]
    fin_cases i <;> simp [twoBusTSWitness, twoBusGrid_genBus, twoBusGrid_busFrom,
      twoBusGrid_busTo, twoBusGrid_qDemand, twoBusGrid_bSh]
  · intro u; simp only [twoBusTSWitness, branchActiveFromVal_apply, twoBusGrid_gSeries,
      twoBusGrid_bSeries, twoBusGrid_tap, twoBusGrid_busFrom]; norm_num
  · intro u; simp only [twoBusTSWitness, branchActiveToVal_apply, twoBusGrid_gSeries,
      twoBusGrid_bSeries, twoBusGrid_tap, twoBusGrid_busTo]; norm_num
  · intro u; simp only [twoBusTSWitness, branchReactiveFromVal_apply, twoBusGrid_gSeries,
      twoBusGrid_bSeries, twoBusGrid_bLineSh, twoBusGrid_tap, twoBusGrid_busFrom]; norm_num
  · intro u; simp only [twoBusTSWitness, branchReactiveToVal_apply, twoBusGrid_gSeries,
      twoBusGrid_bSeries, twoBusGrid_bLineSh, twoBusGrid_tap, twoBusGrid_busTo]; norm_num
  · intro u; simp only [twoBusTSWitness, twoBusGrid_sMax]; norm_num
  · intro i; fin_cases i <;> simp [twoBusTSWitness, twoBusGrid_vMin, twoBusGrid_vMax] <;> norm_num
  · intro u; simp only [twoBusTSWitness, twoBusGrid_pMin, twoBusGrid_pMax]; norm_num
  · intro u; simp only [twoBusTSWitness, twoBusGrid_qMin, twoBusGrid_qMax]; norm_num
  · intro i; fin_cases i <;> simp [twoBusTSWitness, tsDiagVal_apply] <;> norm_num
  · intro u; simp only [twoBusTSWitness, tsCosVal_apply, twoBusGrid_busFrom, twoBusGrid_busTo]
    norm_num
  · intro u; simp only [twoBusTSWitness, tsSinVal_apply, twoBusGrid_busFrom, twoBusGrid_busTo]
    norm_num

/-- **TS Non-Inner-Approximation Witness**: `twoBusTSWitness` violates exact diagonal voltage
lifting at bus `1` (`27 / 25 ≠ 29 / 25`), so `twoBusTSWitness ∉ acFeasibleSet twoBusGrid`. -/
theorem twoBusTSWitness_not_mem_acFeasibleSet :
    twoBusTSWitness ∉ acFeasibleSet twoBusGrid := by
  intro hx
  have hdiag := hx.2.1 1
  simp only [twoBusTSWitness] at hdiag
  norm_num at hdiag

/-- The first-order Taylor series feasible set on `twoBusGrid` is not an inner approximation of
`acFeasibleSet twoBusGrid`. -/
theorem not_subset_tsFeasibleSet_acFeasibleSet_twoBusGrid :
    ¬ (tsFeasibleSet twoBusGrid (fun _ ↦ 1) (fun _ ↦ 0) ⊆ acFeasibleSet twoBusGrid) :=
  fun hsub ↦ twoBusTSWitness_not_mem_acFeasibleSet (hsub twoBusTSWitness_mem_tsFeasibleSet)

/-- Explicit state on `twoBusGrid` belonging to Jabr's `socFeasibleSet` in the strict interior of
the rotated second-order cone (`cBranch ^ 2 + sBranch ^ 2 = 1 < 11 / 10 = cDiag 0 * cDiag 1`). -/
noncomputable def twoBusSOCStrictWitness : ACState (Fin 2) Unit Unit where
  pGen _ := 21 / 50
  qGen _ := -(7 / 50)
  pFr _ := 21 / 50
  qFr _ := -(7 / 50)
  pTo _ := -(6 / 25)
  qTo _ := 8 / 25
  cDiag i := if i = 0 then 11 / 10 else 1
  cBranch _ := 24 / 25
  sBranch _ := -(7 / 25)
  vRe i := if i = 0 then 1 else 24 / 25
  vIm i := if i = 0 then 0 else -(7 / 25)

/-- `twoBusSOCStrictWitness` satisfies all constraints of Jabr's `socFeasibleSet` on
`twoBusGrid`. -/
theorem twoBusSOCStrictWitness_mem_socFeasibleSet :
    twoBusSOCStrictWitness ∈ socFeasibleSet twoBusGrid := by
  refine ⟨⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i; rw [nodalGenActive_eq_sum_filter, nodalBranchActiveOut_eq_sum_filter]
    fin_cases i <;> simp [twoBusSOCStrictWitness, twoBusGrid_genBus, twoBusGrid_busFrom,
      twoBusGrid_busTo, twoBusGrid_pDemand, twoBusGrid_gSh]
  · intro i; rw [nodalGenReactive_eq_sum_filter, nodalBranchReactiveOut_eq_sum_filter]
    fin_cases i <;> simp [twoBusSOCStrictWitness, twoBusGrid_genBus, twoBusGrid_busFrom,
      twoBusGrid_busTo, twoBusGrid_qDemand, twoBusGrid_bSh]
  · intro u; simp only [twoBusSOCStrictWitness, branchActiveFromVal_apply, twoBusGrid_gSeries,
      twoBusGrid_bSeries, twoBusGrid_tap, twoBusGrid_busFrom]; norm_num
  · intro u; simp only [twoBusSOCStrictWitness, branchActiveToVal_apply, twoBusGrid_gSeries,
      twoBusGrid_bSeries, twoBusGrid_tap, twoBusGrid_busTo]; norm_num
  · intro u; simp only [twoBusSOCStrictWitness, branchReactiveFromVal_apply, twoBusGrid_gSeries,
      twoBusGrid_bSeries, twoBusGrid_bLineSh, twoBusGrid_tap, twoBusGrid_busFrom]; norm_num
  · intro u; simp only [twoBusSOCStrictWitness, branchReactiveToVal_apply, twoBusGrid_gSeries,
      twoBusGrid_bSeries, twoBusGrid_bLineSh, twoBusGrid_tap, twoBusGrid_busTo]; norm_num
  · intro u; simp only [twoBusSOCStrictWitness, twoBusGrid_sMax]; norm_num
  · intro i
    fin_cases i <;> simp [twoBusSOCStrictWitness, twoBusGrid_vMin, twoBusGrid_vMax] <;> norm_num
  · intro u; simp only [twoBusSOCStrictWitness, twoBusGrid_pMin, twoBusGrid_pMax]; norm_num
  · intro u; simp only [twoBusSOCStrictWitness, twoBusGrid_qMin, twoBusGrid_qMax]; norm_num
  · intro i; fin_cases i <;> simp [twoBusSOCStrictWitness]; norm_num
  · intro u; simp only [twoBusSOCStrictWitness, twoBusGrid_busFrom, twoBusGrid_busTo]; norm_num

/-- **Strict Ohm's-Law Relaxation Inequality**: `twoBusSOCStrictWitness` satisfies the strict
hyperbolic inequality `cBranch () ^ 2 + sBranch () ^ 2 < cDiag 0 * cDiag 1` (and lies in the
topological interior of `ProperCone.rotatedSecondOrderCone`). -/
theorem twoBusSOCStrictWitness_cBranch_sq_add_sBranch_sq_lt :
    twoBusSOCStrictWitness.cBranch () ^ 2 + twoBusSOCStrictWitness.sBranch () ^ 2 <
      twoBusSOCStrictWitness.cDiag (twoBusGrid.busFrom ()) *
        twoBusSOCStrictWitness.cDiag (twoBusGrid.busTo ()) := by
  simp only [twoBusSOCStrictWitness, twoBusGrid_busFrom, twoBusGrid_busTo]
  norm_num

/-- Strict rotated-SOC interior membership for `twoBusSOCStrictWitness`. -/
theorem twoBusSOCStrictWitness_mem_interior_rotatedSecondOrderCone :
    ProperCone.polarLiftVec (twoBusSOCStrictWitness.cBranch ())
        (twoBusSOCStrictWitness.sBranch ())
        (twoBusSOCStrictWitness.cDiag (twoBusGrid.busFrom ()))
        (twoBusSOCStrictWitness.cDiag (twoBusGrid.busTo ())) ∈
      interior (ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ)) :
        Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ)))) := by
  rw [ProperCone.mem_interior_rotatedSecondOrderCone_polarLiftVec_iff]
  simp only [twoBusSOCStrictWitness, twoBusGrid_busFrom, twoBusGrid_busTo]
  norm_num

/-- **Strict Relaxation Witness**: `twoBusSOCStrictWitness ∉ acFeasibleSet twoBusGrid` because it
violates Lagrange's quadratic consistency identity `cBranch ^ 2 + sBranch ^ 2 = cDiag 0 * cDiag 1`.
-/
theorem twoBusSOCStrictWitness_not_mem_acFeasibleSet :
    twoBusSOCStrictWitness ∉ acFeasibleSet twoBusGrid := by
  intro hx
  have heq := cBranch_sq_add_sBranch_sq_of_isExactVoltageLift hx.2 ()
  have hlt := twoBusSOCStrictWitness_cBranch_sq_add_sBranch_sq_lt
  linarith

/-- Jabr's `socFeasibleSet` on `twoBusGrid` strictly contains `acFeasibleSet twoBusGrid`. -/
theorem acFeasibleSet_ssubset_socFeasibleSet_twoBusGrid :
    acFeasibleSet twoBusGrid ⊂ socFeasibleSet twoBusGrid :=
  ⟨acFeasibleSet_subset_socFeasibleSet twoBusGrid, fun hsub ↦
    twoBusSOCStrictWitness_not_mem_acFeasibleSet (hsub twoBusSOCStrictWitness_mem_socFeasibleSet)⟩

/-- Every AC-feasible state on `twoBusGrid` requires strictly more active generation than the
nominal load `6 / 25` due to strictly positive resistive `I²R` branch losses. -/
theorem pGen_gt_demand_of_mem_acFeasibleSet_twoBusGrid {x : ACState (Fin 2) Unit Unit}
    (hx : x ∈ acFeasibleSet twoBusGrid) :
    6 / 25 < x.pGen () := by
  have hsum := sum_pGen_sub_sum_pDemand_eq hx.1.1
  have htap : twoBusGrid.tap () ≠ 0 := by rw [twoBusGrid_tap]; norm_num
  have hloss := branchActiveLoss_eq_gSeries_mul_normSq hx.1.2.2.1 hx.2 htap
  simp only [Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two, twoBusGrid_pDemand,
    twoBusGrid_gSh, zero_mul, add_zero, zero_add] at hsum
  rw [twoBusGrid_gSeries, one_mul, twoBusGrid_tap, Complex.ofReal_one, div_one,
    twoBusGrid_busFrom, twoBusGrid_busTo] at hloss
  have hnn : 0 ≤ Complex.normSq (busComplexVoltage x 0 - busComplexVoltage x 1) :=
    Complex.normSq_nonneg _
  have hne : Complex.normSq (busComplexVoltage x 0 - busComplexVoltage x 1) ≠ 0 := by
    intro hzero
    have hvEq : busComplexVoltage x 0 = busComplexVoltage x 1 :=
      sub_eq_zero.mp (Complex.normSq_eq_zero.mp hzero)
    have hvRe : x.vRe 0 = x.vRe 1 := by
      simpa only [busComplexVoltage_re] using congrArg Complex.re hvEq
    have hvIm : x.vIm 0 = x.vIm 1 := by
      simpa only [busComplexVoltage_im] using congrArg Complex.im hvEq
    have hpTo := hx.1.2.2.1.2.1 ()
    rw [branchActiveToVal_apply, twoBusGrid_gSeries, twoBusGrid_bSeries, twoBusGrid_tap,
      twoBusGrid_busTo, hx.2.1 1, hx.2.2.1 (), hx.2.2.2 (), twoBusGrid_busFrom, twoBusGrid_busTo,
      hvRe, hvIm] at hpTo
    have hpToZero : x.pTo () = 0 := by linarith
    have hbal1 := hx.1.1 1
    rw [nodalGenActive_eq_sum_filter, nodalBranchActiveOut_eq_sum_filter] at hbal1
    simp [twoBusGrid_genBus, twoBusGrid_busFrom, twoBusGrid_busTo, twoBusGrid_pDemand,
      twoBusGrid_gSh, hpToZero] at hbal1
  have hpos : 0 < Complex.normSq (busComplexVoltage x 0 - busComplexVoltage x 1) :=
    lt_of_le_of_ne hnn hne.symm
  norm_num at hsum
  linarith

/-- Every AC-feasible operating point on `twoBusGrid` has strictly positive generation cost
`0 < acObjective twoBusGrid x`. -/
theorem acObjective_pos_of_mem_acFeasibleSet_twoBusGrid {x : ACState (Fin 2) Unit Unit}
    (hx : x ∈ acFeasibleSet twoBusGrid) :
    0 < acObjective twoBusGrid x := by
  have hp : 6 / 25 < x.pGen () := pGen_gt_demand_of_mem_acFeasibleSet_twoBusGrid hx
  rw [acObjective_apply]
  simp only [Finset.univ_unique, Finset.sum_singleton, twoBusGrid_genCost]
  nlinarith

/-- Unconditional existence of a Euclidean dispatch projection on `twoBusGrid` for every candidate
active power dispatch `pHat : Unit → ℝ`. -/
theorem exists_isProjectedDispatch_twoBusGrid (pHat : Unit → ℝ) :
    ∃ xProj : ACState (Fin 2) Unit Unit, IsProjectedDispatch twoBusGrid pHat xProj :=
  exists_isProjectedDispatch nonempty_acFeasibleSet_twoBusGrid pHat

/-- Concrete non-vacuity of zero distance to feasibility and zero optimality gap at an AC-optimal
dispatch on `twoBusGrid`. -/
theorem exists_optimal_projectedDispatch_zero_metrics_twoBusGrid :
    ∃ xStar : ACState (Fin 2) Unit Unit,
      IsACOptimal twoBusGrid xStar ∧
      0 < acObjective twoBusGrid xStar ∧
      IsProjectedDispatch twoBusGrid xStar.pGen xStar ∧
      distanceToFeasibility xStar.pGen xStar.pGen = 0 ∧
      optimalityGapPct twoBusGrid xStar.pGen xStar.pGen = 0 := by
  obtain ⟨xStar, hStar⟩ := exists_isACOptimal_twoBusGrid
  exact ⟨xStar, hStar, acObjective_pos_of_mem_acFeasibleSet_twoBusGrid hStar.1,
    isProjectedDispatch_self_of_mem_acFeasibleSet hStar.1,
    distanceToFeasibility_self xStar.pGen,
    optimalityGapPct_self twoBusGrid xStar.pGen⟩

/-- **Strictly Positive Distance to Feasibility for the Lossless TS Dispatch**: for every Euclidean
dispatch projection `xProj` of `twoBusTSWitness.pGen` onto `acFeasibleSet twoBusGrid`, the
root-mean-square distance to feasibility is strictly positive. -/
theorem distanceToFeasibility_pos_twoBusTSWitness {xProj : ACState (Fin 2) Unit Unit}
    (hProj : IsProjectedDispatch twoBusGrid twoBusTSWitness.pGen xProj) :
    0 < distanceToFeasibility xProj.pGen twoBusTSWitness.pGen := by
  rw [distanceToFeasibility_pos_iff_ne]
  intro heq
  have hgt : 6 / 25 < xProj.pGen () := pGen_gt_demand_of_mem_acFeasibleSet_twoBusGrid hProj.1
  have hval : xProj.pGen () = 6 / 25 := congrFun heq ()
  linarith

/-- Unconditional existence of an optimal solution to Jabr's `SOC` relaxation on `twoBusGrid`. -/
theorem exists_isSOCOptimal_twoBusGrid :
    ∃ xSOC : ACState (Fin 2) Unit Unit, IsSOCOptimal twoBusGrid xSOC :=
  exists_isSOCOptimal_of_nonempty_acFeasibleSet nonempty_acFeasibleSet_twoBusGrid fun _ ↦
    ((continuous_pow 2).add (continuous_const.mul continuous_id)).continuousOn

/-- Joint existence of optimal `SOC` and `AC` solutions on `twoBusGrid` satisfying the valid
lower-bound inequality `acObjective twoBusGrid xSOC ≤ acObjective twoBusGrid xStar`. -/
theorem exists_isSOCOptimal_and_isACOptimal_twoBusGrid :
    ∃ xSOC xStar : ACState (Fin 2) Unit Unit,
      IsSOCOptimal twoBusGrid xSOC ∧ IsACOptimal twoBusGrid xStar ∧
        acObjective twoBusGrid xSOC ≤ acObjective twoBusGrid xStar :=
  exists_isSOCOptimal_and_isACOptimal_le nonempty_acFeasibleSet_twoBusGrid fun _ ↦
    ((continuous_pow 2).add (continuous_const.mul continuous_id)).continuousOn

/-- Concrete witness discharging the projection hypothesis of
`distanceToFeasibility_pos_twoBusTSWitness`: there exists a Euclidean projection `xProj` of
`twoBusTSWitness.pGen` onto `acFeasibleSet twoBusGrid` with strictly positive distance to
feasibility. -/
theorem exists_projectedDispatch_distanceToFeasibility_pos_twoBusTSWitness :
    ∃ xProj : ACState (Fin 2) Unit Unit,
      IsProjectedDispatch twoBusGrid twoBusTSWitness.pGen xProj ∧
        0 < distanceToFeasibility xProj.pGen twoBusTSWitness.pGen := by
  obtain ⟨xProj, hProj⟩ := exists_isProjectedDispatch_twoBusGrid twoBusTSWitness.pGen
  exact ⟨xProj, hProj, distanceToFeasibility_pos_twoBusTSWitness hProj⟩

end TwoBusWitnesses

end Papers.arxiv_2501_05623
