module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zeenat Hameed and Chresten Træholt, "BESS Participation Planning for Provision of Grid Services in
Energy and Regulation Markets", arXiv:2506.08472 (v1), https://arxiv.org/abs/2506.08472v1. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2506_08472/README.md. -/

public import Papers.arxiv_2506_08472.DispatchAndSoc

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Multi-Step Benchmark Schedules and Formulation Counterexamples (`arXiv:2506.08472`)

Concrete, non-degenerate Nordic battery energy storage system (BESS) benchmark instance verifying
joint satisfiability of the standing parameter conditions (`IsWellPosed`, `HasSufficientBigM`),
single-market and multi-step stacked market participation (`IsPhysicalScheduleFeasible`,
`IsCoreCommonFeasible`, `IsFeasible`, `IsRestrictedFeasible` with strictly positive expected
profits), together with four compiling counterexamples demonstrating the exact discrepancies
between the literal printed MILP (`IsLiteralFeasible`, `literalObjective`) and the physically
repaired model (`IsFeasible`, `repairedObjective`) in `arXiv:2506.08472v1`.

## Main declarations

- **Non-degenerate Nordic BESS benchmark parameters**:
  `Papers.arxiv_2506_08472.benchmark_droop_isNondegenerate`,
  `Papers.arxiv_2506_08472.benchmarkParams`,
  `Papers.arxiv_2506_08472.benchmarkParams_isWellPosed`,
  `Papers.arxiv_2506_08472.benchmarkParams_hasSufficientBigM`.
- **Single-market and multi-step stacked market schedules**:
  `Papers.arxiv_2506_08472.activeFcrNSchedule`,
  `Papers.arxiv_2506_08472.isFeasible_withCanonicalPayments_activeFcrNSchedule`,
  `Papers.arxiv_2506_08472.isRestrictedFeasible_singleFcrN_activeFcrNSchedule`,
  `Papers.arxiv_2506_08472.repairedObjective_withCanonicalPayments_activeFcrNSchedule`,
  `Papers.arxiv_2506_08472.activeStackedSchedule`,
  `Papers.arxiv_2506_08472.isCoreCommonFeasible_withCanonicalPayments_activeStackedSchedule`,
  `Papers.arxiv_2506_08472.isFeasible_withCanonicalPayments_activeStackedSchedule`,
  `Papers.arxiv_2506_08472.isRestrictedFeasible_stackedNDS_activeStackedSchedule`,
  `Papers.arxiv_2506_08472.repairedObjective_withCanonicalPayments_activeStackedSchedule`,
  `Papers.arxiv_2506_08472.shares_activeStackedSchedule`.
- **Compiling formulation counterexamples on `benchmarkParams`**:
  `Papers.arxiv_2506_08472.counterexample1_literal_forbids_fcrN_overfreq_fulfillment`,
  `Papers.arxiv_2506_08472.counterexample2_literal_omits_spotCh_purchase_cost`,
  `Papers.arxiv_2506_08472.counterexample3_literal_charges_spot_penalty_without_spot_bid`,
  `Papers.arxiv_2506_08472.counterexample4_literal_objective_unbounded_above`.

## Source correspondence

Corresponds to `IEEE-conference-template-062824.tex`
(`arXiv:2506.08472v1`), Section III.C–III.F (Eqs. (5)–(20) and printed MILP constraints, lines
126–371) and Section IV (`\label{sec:results}`, lines 375–433).

## Formalization Notes

Provides compiling Lean counterexamples on `benchmarkParams` (which satisfies all standing
well-posedness and Big-`M` conditions of the paper) for all four statement discrepancies in
`arXiv:2506.08472v1`:
1. Printed over-frequency zero-dispatch constraint `z_{stm}^{ch} = 0` for `P_{m2} < f_{st}^m`
   (lines 304–306), which blocks downward FCR-N charging when `f_{st}^N > 50.0` Hz and prevents
   `w_{sh}^{ok} = 1`.
2. Omission of realized spot-charging purchase cost `w_{sh}^{paid,spot,ch}` from Eq. (20)
   (lines 261–273), allowing spot charging at `w_{sh}^{ok} = 1` without deducting the spot
   clearing payment.
3. Unguarded spot imbalance penalty linearizations (lines 234–253) omitting the acceptance
   indicator `x_{shm}^{bid,acc}`, charging spot non-delivery penalties when no spot bid was
   submitted or accepted.
4. Inclusion of `w_{sh}^{energy} ≥ 0` in Eq. (20) (line 268) without any upper-bounding constraint,
   making the literal objective unbounded above.
-/

@[expose] public section

namespace Papers.arxiv_2506_08472

open Optimization

private lemma forall_bessMarket_iff {P : BessMarket → Prop} :
    (∀ m : BessMarket, P m) ↔ P .fcrN ∧ P .fcrD ∧ P .spotDch ∧ P .spotCh := by
  constructor
  · intro h
    exact ⟨h .fcrN, h .fcrD, h .spotDch, h .spotCh⟩
  · rintro ⟨h1, h2, h3, h4⟩ m
    cases m
    · exact h1
    · exact h2
    · exact h3
    · exact h4

private lemma forall_fin3_iff {P : Fin (2 + 1) → Prop} :
    (∀ k : Fin (2 + 1), P k) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2

private lemma succ_zero_fin2 : (0 : Fin 2).succ = 1 := rfl
private lemma succ_one_fin2 : (1 : Fin 2).succ = 2 := rfl

/-! ### Non-degenerate Nordic BESS benchmark parameters -/

section BenchmarkInstance

/-- Both standard Nordic droop curves `fcrNDroop paperPMax` and `fcrDDroop paperPMax` are
nondegenerate (`p1 < p2 ≤ p3 < p4` and `0 < pMax`). -/
theorem benchmark_droop_isNondegenerate :
    (fcrNDroop paperPMax).IsNondegenerate ∧ (fcrDDroop paperPMax).IsNondegenerate :=
  ⟨isNondegenerate_fcrNDroop paperPMax_pos, isNondegenerate_fcrDDroop paperPMax_pos⟩

/-- Concrete two-scenario, two-hour, two-minute Nordic BESS benchmark instance using the paper's
capacities `P_max = 0.9` MW, `E_spot = 0.4` MWh, FCR-N breakpoints `(49.9, 50.0, 50.0, 50.1)` Hz,
and FCR-D breakpoints `(49.5, 49.9, 50.1, 50.5)` Hz, with over-frequency `50.05` Hz in scenario `0`,
minute `0` and under-frequency disturbance `49.7` Hz in scenario `1`, minute `0`. -/
noncomputable def benchmarkParams : BessParams (Fin 2) (Fin 2) 2 where
  prob _ := 1 / 2
  hourOf := id
  pMax := paperPMax
  eSpot := paperESpot
  droop m := match m with
    | .fcrN => fcrNDroop paperPMax
    | .fcrD => fcrDDroop paperPMax
    | _ => fcrNDroop paperPMax
  freq s t m := match s, t, m with
    | 0, 0, .fcrN => 5005 / 100
    | 1, 0, .fcrD => 497 / 10
    | _, _, _ => 50
  priceMax _ _ _ := 40
  penUp _ _ := 60
  penDown _ _ := 55
  degCost _ _ _ := 2
  bidMin := 5
  bidMax := 100
  socInit := 1
  eMin := 1 / 5
  eMax := 9 / 5
  bigM := 200

/-- `benchmarkParams` satisfies every standing physical and economic well-posedness condition. -/
theorem benchmarkParams_isWellPosed : benchmarkParams.IsWellPosed := by
  rw [BessParams.isWellPosed_iff]
  refine ⟨fun _ ↦ by norm_num [benchmarkParams], paperPMax_nonneg, paperESpot_nonneg,
    by norm_num [benchmarkParams], by norm_num [benchmarkParams],
    by norm_num [benchmarkParams], by norm_num [benchmarkParams],
    by norm_num [benchmarkParams],
    fun _ _ _ ↦ by norm_num [benchmarkParams],
    fun _ _ ↦ ⟨by norm_num [benchmarkParams], by norm_num [benchmarkParams]⟩,
    isOrdered_fcrNDroop paperPMax_nonneg, rfl,
    isOrdered_fcrDDroop paperPMax_nonneg, rfl⟩

/-- `benchmarkParams` satisfies `HasSufficientBigM` with `bigM = 200`. -/
theorem benchmarkParams_hasSufficientBigM : benchmarkParams.HasSufficientBigM := by
  rw [BessParams.hasSufficientBigM_iff]
  refine ⟨by norm_num [benchmarkParams], by norm_num [benchmarkParams],
    by norm_num [benchmarkParams, paperPMax_def],
    fun _ _ _ ↦ by norm_num [benchmarkParams],
    fun _ _ _ ↦ by norm_num [benchmarkParams, paperESpot_def],
    fun _ _ ↦ ⟨by norm_num [benchmarkParams, paperESpot_def],
      by norm_num [benchmarkParams, paperESpot_def]⟩,
    fun s h ↦ ?_⟩
  have hle : ∑ m : BessMarket, ∑ t ∈ benchmarkParams.hourMinutes h,
      (benchmarkParams.reqDch s t m + benchmarkParams.reqCh s t m) ≤
      ∑ m : BessMarket, ∑ _t ∈ benchmarkParams.hourMinutes h,
        (max benchmarkParams.pMax benchmarkParams.eSpot / 60) := by
    refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
    exact benchmarkParams.reqDch_add_reqCh_le_bound benchmarkParams_isWellPosed s t m
  have hconst : ∑ m : BessMarket, ∑ _t ∈ benchmarkParams.hourMinutes h,
      (max benchmarkParams.pMax benchmarkParams.eSpot / 60) ≤ 200 := by
    have hcard : ((benchmarkParams.hourMinutes h).card : ℝ) ≤ 2 :=
      Nat.cast_le.mpr ((Finset.card_le_univ _).trans (by simp))
    have hmax : max benchmarkParams.pMax benchmarkParams.eSpot / 60 = 3 / 200 := by
      norm_num [benchmarkParams, paperPMax_def, paperESpot_def]
    simp only [Finset.sum_const, Finset.card_univ, card_bessMarket, nsmul_eq_mul, hmax]
    nlinarith
  exact hle.trans hconst

private lemma benchmarkParams_reqDch_eq :
    ∀ (s t : Fin 2) (m : BessMarket),
      benchmarkParams.reqDch s t m =
        if m = .spotDch then 1 / 150
        else if s = 1 ∧ t = 0 ∧ m = .fcrD then 3 / 400
        else 0 := by
  simp only [Fin.forall_fin_two, forall_bessMarket_iff, BessParams.reqDch_fcrN,
    BessParams.reqDch_fcrD, BessParams.reqDch_spotDch, BessParams.reqDch_spotCh,
    DroopCurve.dchEnergy_def, fcrNDroop_def, fcrDDroop_def, spotEnergy_def,
    paperPMax_def, paperESpot_def, benchmarkParams, Fin.isValue]
  norm_num

private lemma benchmarkParams_reqCh_eq :
    ∀ (s t : Fin 2) (m : BessMarket),
      benchmarkParams.reqCh s t m =
        if m = .spotCh then 1 / 150
        else if s = 0 ∧ t = 0 ∧ m = .fcrN then 3 / 400
        else 0 := by
  simp only [Fin.forall_fin_two, forall_bessMarket_iff, BessParams.reqCh_fcrN,
    BessParams.reqCh_fcrD, BessParams.reqCh_spotDch, BessParams.reqCh_spotCh,
    DroopCurve.chEnergy_def, fcrNDroop_def, spotEnergy_def,
    paperPMax_def, paperESpot_def, benchmarkParams, Fin.isValue]
  norm_num

end BenchmarkInstance

/-! ### Active single-market and multi-step stacked market schedules -/

section ActiveNonVacuity

/-- Active single-market FCR-N physical schedule on `benchmarkParams`: bids `20` EUR/MW in hour `0`
for FCR-N, gets accepted in both scenarios (`20 < 40`), fulfills over-frequency downward charging
`zCh 0 0 .fcrN = 3 / 400` MWh in scenario `0` (raising SOC from `1` to `403 / 400` MWh) and
zero deadband dispatch in scenario `1`, and achieves `wOk s 0 = 1`. -/
noncomputable def activeFcrNSchedule : BessVars (Fin 2) (Fin 2) 2 where
  xBid h m := if h = 0 ∧ m = .fcrN then 1 else 0
  xPrice h := if h = 0 then 20 else 0
  xBidAcc _ h m := if h = 0 ∧ m = .fcrN then 1 else 0
  zDch := 0
  zCh s t m := if s = 0 ∧ t = 0 ∧ m = .fcrN then 3 / 400 else 0
  zNet s t m := if s = 0 ∧ t = 0 ∧ m = .fcrN then -(3 / 400) else 0
  sDch := 0
  sCh := 0
  zSoc s k := if s = 0 ∧ (1 ≤ (k : ℕ)) then 1 + 3 / 400 else 1
  wOk _ _ := 1
  wAvail := 0
  wSpotDch := 0
  wSpotCh := 0
  wWonAvail := 0
  wLostAvail := 0
  wWonSpotDch := 0
  wPaidSpotCh := 0
  wLostSpotDch := 0
  wLostSpotCh := 0
  wEnergy := 0
  sSocTargetPos := 0
  sSocTargetNeg := 0

/-- `activeFcrNSchedule` satisfies `benchmarkParams.IsPhysicalScheduleFeasible`. -/
theorem activeFcrNSchedule_isPhysicalScheduleFeasible :
    benchmarkParams.IsPhysicalScheduleFeasible activeFcrNSchedule := by
  rw [BessParams.isPhysicalScheduleFeasible_iff]
  simp only [benchmarkParams_reqDch_eq, benchmarkParams_reqCh_eq]
  simp only [activeFcrNSchedule, Fin.forall_fin_two, forall_fin3_iff, forall_bessMarket_iff,
    sum_bessMarket, mem_freqMarkets, isBinary_iff, fcrNDroop_def, fcrDDroop_def, benchmarkParams,
    Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one, succ_zero_fin2, succ_one_fin2,
    Fin.val_zero, Fin.val_one, Fin.val_two, id_eq]
  norm_num

/-- Lifting `activeFcrNSchedule` via `withCanonicalPayments` produces a full feasible solution of
the repaired MILP on `benchmarkParams`. -/
theorem isFeasible_withCanonicalPayments_activeFcrNSchedule :
    benchmarkParams.IsFeasible (benchmarkParams.withCanonicalPayments activeFcrNSchedule) :=
  activeFcrNSchedule_isPhysicalScheduleFeasible.isFeasible_withCanonicalPayments
    benchmarkParams_isWellPosed benchmarkParams_hasSufficientBigM

/-- `activeFcrNSchedule` is restricted-feasible for the single-market `singleFcrN` service. -/
theorem isRestrictedFeasible_singleFcrN_activeFcrNSchedule :
    benchmarkParams.IsRestrictedFeasible singleFcrN
      (benchmarkParams.withCanonicalPayments activeFcrNSchedule) := by
  refine activeFcrNSchedule_isPhysicalScheduleFeasible.isRestrictedFeasible_withCanonicalPayments
    benchmarkParams_isWellPosed benchmarkParams_hasSufficientBigM ?_
  simp only [Fin.forall_fin_two, forall_bessMarket_iff, mem_singleFcrN, activeFcrNSchedule,
    Fin.isValue]
  norm_num

/-- `activeFcrNSchedule` achieves strictly positive expected profit `16` (`> 0`) on
`benchmarkParams`. -/
theorem repairedObjective_withCanonicalPayments_activeFcrNSchedule :
    benchmarkParams.repairedObjective
      (benchmarkParams.withCanonicalPayments activeFcrNSchedule) = 16 := by
  rw [BessParams.repairedObjective_def, Fin.sum_univ_two]
  simp only [BessParams.hourlyNetRevenue_withCanonicalPayments,
    BessParams.exactHourlyNetRevenue_def, Fin.sum_univ_two, sum_freqMarkets, sum_bessMarket,
    BessParams.withCanonicalPayments_xBidAcc, benchmarkParams, activeFcrNSchedule, paperPMax_def,
    paperESpot_def, Fin.isValue, id_eq]
  norm_num

/-- Active multi-step stacked market schedule (`NDS`) on `benchmarkParams`: bids in FCR-N during
hour `0` (performing over-frequency downward charging `3 / 400` MWh in scenario `0`) and switches
to spot discharge `S-DCH` during hour `1` (delivering `1 / 150` MWh in both scenarios), with SOC
evolving across both periods while staying inside `[1 / 5, 9 / 5]` MWh. -/
noncomputable def activeStackedSchedule : BessVars (Fin 2) (Fin 2) 2 where
  xBid h m := if (h = 0 ∧ m = .fcrN) ∨ (h = 1 ∧ m = .spotDch) then 1 else 0
  xPrice _ := 20
  xBidAcc _ h m := if (h = 0 ∧ m = .fcrN) ∨ (h = 1 ∧ m = .spotDch) then 1 else 0
  zDch _ t m := if t = 1 ∧ m = .spotDch then 1 / 150 else 0
  zCh s t m := if s = 0 ∧ t = 0 ∧ m = .fcrN then 3 / 400 else 0
  zNet s t m :=
    if t = 1 ∧ m = .spotDch then 1 / 150
    else if s = 0 ∧ t = 0 ∧ m = .fcrN then -(3 / 400)
    else 0
  sDch := 0
  sCh := 0
  zSoc s k := match s, k with
    | 0, 0 => 1
    | 0, 1 => 403 / 400
    | 0, 2 => 1201 / 1200
    | 1, 0 => 1
    | 1, 1 => 1
    | 1, 2 => 149 / 150
  wOk _ _ := 1
  wAvail := 0
  wSpotDch := 0
  wSpotCh := 0
  wWonAvail := 0
  wLostAvail := 0
  wWonSpotDch := 0
  wPaidSpotCh := 0
  wLostSpotDch := 0
  wLostSpotCh := 0
  wEnergy := 0
  sSocTargetPos := 0
  sSocTargetNeg := 0

/-- `activeStackedSchedule` satisfies `benchmarkParams.IsPhysicalScheduleFeasible`. -/
theorem activeStackedSchedule_isPhysicalScheduleFeasible :
    benchmarkParams.IsPhysicalScheduleFeasible activeStackedSchedule := by
  rw [BessParams.isPhysicalScheduleFeasible_iff]
  simp only [benchmarkParams_reqDch_eq, benchmarkParams_reqCh_eq]
  simp only [activeStackedSchedule, Fin.forall_fin_two, forall_fin3_iff, forall_bessMarket_iff,
    sum_bessMarket, mem_freqMarkets, isBinary_iff, fcrNDroop_def, fcrDDroop_def, benchmarkParams,
    Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one, succ_zero_fin2, succ_one_fin2, id_eq]
  norm_num

/-- Lifting `activeStackedSchedule` via `withCanonicalPayments` satisfies `IsFeasible`. -/
theorem isFeasible_withCanonicalPayments_activeStackedSchedule :
    benchmarkParams.IsFeasible (benchmarkParams.withCanonicalPayments activeStackedSchedule) :=
  activeStackedSchedule_isPhysicalScheduleFeasible.isFeasible_withCanonicalPayments
    benchmarkParams_isWellPosed benchmarkParams_hasSufficientBigM

/-- Lifting `activeStackedSchedule` via `withCanonicalPayments` satisfies `IsCoreCommonFeasible`. -/
theorem isCoreCommonFeasible_withCanonicalPayments_activeStackedSchedule :
    benchmarkParams.IsCoreCommonFeasible
      (benchmarkParams.withCanonicalPayments activeStackedSchedule) :=
  isFeasible_withCanonicalPayments_activeStackedSchedule.core

/-- Lifting `activeStackedSchedule` via `withCanonicalPayments` satisfies
`IsRestrictedFeasible stackedNDS`. -/
theorem isRestrictedFeasible_stackedNDS_activeStackedSchedule :
    benchmarkParams.IsRestrictedFeasible stackedNDS
      (benchmarkParams.withCanonicalPayments activeStackedSchedule) :=
  (BessParams.isRestrictedFeasible_stackedNDS_iff _ _).mpr
    isFeasible_withCanonicalPayments_activeStackedSchedule

/-- Multi-market service switching in `activeStackedSchedule` achieves expected profit `30`,
strictly outperforming the single-market FCR-N schedule (`30 > 16`). -/
theorem repairedObjective_withCanonicalPayments_activeStackedSchedule :
    benchmarkParams.repairedObjective
      (benchmarkParams.withCanonicalPayments activeStackedSchedule) = 30 := by
  rw [BessParams.repairedObjective_def, Fin.sum_univ_two]
  simp only [BessParams.hourlyNetRevenue_withCanonicalPayments,
    BessParams.exactHourlyNetRevenue_def, Fin.sum_univ_two, sum_freqMarkets, sum_bessMarket,
    BessParams.withCanonicalPayments_xBidAcc, benchmarkParams, activeStackedSchedule,
    paperPMax_def, paperESpot_def, Fin.isValue, id_eq]
  norm_num

/-- Participation shares of `activeStackedSchedule`: `50%` FCR-N, `50%` S-DCH, `100%` total bid
submission, and `0%` idle hours. -/
theorem shares_activeStackedSchedule :
    activeStackedSchedule.marketBidShare .fcrN = 1 / 2 ∧
    activeStackedSchedule.marketBidShare .spotDch = 1 / 2 ∧
    activeStackedSchedule.bidSubmissionShare = 1 ∧
    activeStackedSchedule.idleHourShare = 0 := by
  simp only [BessVars.marketBidShare_def, BessVars.bidSubmissionShare_def,
    BessVars.idleHourShare_def, Fin.sum_univ_two, sum_bessMarket, Fintype.card_fin,
    activeStackedSchedule, Fin.isValue]
  norm_num

end ActiveNonVacuity

/-! ### Compiling formulation counterexamples on `benchmarkParams` -/

section FormulationCounterexamples

/-- **Counterexample 1 (Over-frequency zero-dispatch guard blocking FCR-N downward charging)**:
On `benchmarkParams` (where `benchmarkParams.freq 0 0 .fcrN = 50.05 > 50.0`), for EVERY solution `v`
satisfying the literal printed constraints `benchmarkParams.IsLiteralFeasible v`:
if `v.xBidAcc 0 0 .fcrN = 1`, then `v.zCh 0 0 .fcrN = 0`, `v.sCh 0 0 .fcrN = 3 / 400`, and
`v.wOk 0 0 = 0` (making fulfillment impossible), whereas `benchmarkParams.IsFeasible` admits
`zCh 0 0 .fcrN = 3 / 400` and `wOk 0 0 = 1` via `activeFcrNSchedule`. -/
theorem counterexample1_literal_forbids_fcrN_overfreq_fulfillment {v : BessVars (Fin 2) (Fin 2) 2}
    (hv : benchmarkParams.IsLiteralFeasible v) (hacc : v.xBidAcc 0 0 .fcrN = 1) :
    v.zCh 0 0 .fcrN = 0 ∧ v.sCh 0 0 .fcrN = 3 / 400 ∧ v.wOk 0 0 = 0 := by
  have hzch : v.zCh 0 0 .fcrN = 0 := by
    refine hv.freq_gt_p2_zCh_eq_zero 0 0 (by simp) ?_
    norm_num [benchmarkParams, fcrNDroop_def]
  have hreq : benchmarkParams.reqCh 0 0 .fcrN = 3 / 400 := by
    norm_num [benchmarkParams, BessParams.reqCh_fcrN, DroopCurve.chEnergy_def, fcrNDroop_def,
      paperPMax_def]
  have hsch : v.sCh 0 0 .fcrN = 3 / 400 := by
    have heq := hv.core.zCh_add_sCh_eq 0 0 .fcrN
    change v.zCh 0 0 .fcrN + v.sCh 0 0 .fcrN = benchmarkParams.reqCh 0 0 .fcrN * v.xBidAcc 0 0 .fcrN
      at heq
    rw [hzch, zero_add, hreq, hacc, mul_one] at heq
    exact heq
  have hwok : v.wOk 0 0 = 0 := by
    refine hv.core.wOk_eq_zero_of_slack_pos ?_
    have hmem : (0 : Fin 2) ∈ benchmarkParams.hourMinutes 0 :=
      (benchmarkParams.mem_hourMinutes_iff 0 0).mpr rfl
    have hterm_pos : 0 < ∑ t ∈ benchmarkParams.hourMinutes 0,
        (v.sDch 0 t .fcrN + v.sCh 0 t .fcrN) := by
      have hle : v.sDch 0 0 .fcrN + v.sCh 0 0 .fcrN ≤
          ∑ t ∈ benchmarkParams.hourMinutes 0, (v.sDch 0 t .fcrN + v.sCh 0 t .fcrN) :=
        Finset.single_le_sum (fun t _ ↦ add_nonneg (hv.core.sDch_nonneg 0 t .fcrN)
          (hv.core.sCh_nonneg 0 t .fcrN)) hmem
      linarith [hv.core.sDch_nonneg 0 0 .fcrN]
    have houter : ∑ t ∈ benchmarkParams.hourMinutes 0,
        (v.sDch 0 t .fcrN + v.sCh 0 t .fcrN) ≤
        ∑ m : BessMarket, ∑ t ∈ benchmarkParams.hourMinutes 0, (v.sDch 0 t m + v.sCh 0 t m) :=
      Finset.single_le_sum (fun m _ ↦ Finset.sum_nonneg fun t _ ↦
        add_nonneg (hv.core.sDch_nonneg 0 t m) (hv.core.sCh_nonneg 0 t m)) (Finset.mem_univ _)
    linarith
  exact ⟨hzch, hsch, hwok⟩

/-- Auxiliary spot-charging schedule on `benchmarkParams.noDc` used to exhibit Counterexample 2:
bids `20` EUR/MWh in hour `0` for `spotCh`, gets accepted (`20 < 40`), charges `1 / 150` MWh in
minute `0`, and fulfills the hour (`wOk s 0 = 1`). -/
noncomputable def activeSpotChSchedule : BessVars (Fin 2) (Fin 2) 2 where
  xBid h m := if h = 0 ∧ m = .spotCh then 1 else 0
  xPrice h := if h = 0 then 20 else 0
  xBidAcc _ h m := if h = 0 ∧ m = .spotCh then 1 else 0
  zDch := 0
  zCh _ t m := if t = 0 ∧ m = .spotCh then 1 / 150 else 0
  zNet _ t m := if t = 0 ∧ m = .spotCh then -(1 / 150) else 0
  sDch := 0
  sCh := 0
  zSoc _ k := if 1 ≤ (k : ℕ) then 1 + 1 / 150 else 1
  wOk _ _ := 1
  wAvail := 0
  wSpotDch := 0
  wSpotCh := 0
  wWonAvail := 0
  wLostAvail := 0
  wWonSpotDch := 0
  wPaidSpotCh := 0
  wLostSpotDch := 0
  wLostSpotCh := 0
  wEnergy := 0
  sSocTargetPos := 0
  sSocTargetNeg := 0

private theorem activeSpotChSchedule_isPhysicalScheduleFeasible :
    benchmarkParams.noDc.IsPhysicalScheduleFeasible activeSpotChSchedule := by
  rw [BessParams.isPhysicalScheduleFeasible_noDc_iff, BessParams.isPhysicalScheduleFeasible_iff]
  simp only [benchmarkParams_reqDch_eq, benchmarkParams_reqCh_eq]
  simp only [activeSpotChSchedule, Fin.forall_fin_two, forall_fin3_iff, forall_bessMarket_iff,
    sum_bessMarket, mem_freqMarkets, isBinary_iff, fcrNDroop_def, fcrDDroop_def, benchmarkParams,
    Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one, succ_zero_fin2, succ_one_fin2,
    Fin.val_zero, Fin.val_one, Fin.val_two, id_eq]
  norm_num

/-- **Counterexample 2 (Omission of spot charging purchase cost `w_{sh}^{paid,spot,ch}` in
Eq. (20))**: On `benchmarkParams.noDc` (with strictly positive spot clearing price `40` EUR/MWh and
spot bid energy `0.4` MWh), `v := benchmarkParams.noDc.withCanonicalPayments activeSpotChSchedule`
is feasible under BOTH `IsLiteralFeasible` and `IsFeasible` with `xBidAcc s 0 .spotCh = 1` and
`wOk s 0 = 1`, yet `literalObjective v = 0` (charging for free) whereas
`repairedObjective v = -16 < 0` (deducting the `0.4 × 40 = 16` EUR spot purchase cost). -/
theorem counterexample2_literal_omits_spotCh_purchase_cost :
    let v := benchmarkParams.noDc.withCanonicalPayments activeSpotChSchedule
    benchmarkParams.noDc.IsLiteralFeasible v ∧
    benchmarkParams.noDc.IsFeasible v ∧
    benchmarkParams.noDc.literalObjective v = 0 ∧
    benchmarkParams.noDc.repairedObjective v = -16 := by
  intro v
  have hfeas : benchmarkParams.noDc.IsFeasible v :=
    activeSpotChSchedule_isPhysicalScheduleFeasible.isFeasible_withCanonicalPayments
      ((BessParams.isWellPosed_noDc_iff _).mpr benchmarkParams_isWellPosed)
      ((BessParams.hasSufficientBigM_noDc_iff _).mpr benchmarkParams_hasSufficientBigM)
  have hlit : benchmarkParams.noDc.IsLiteralFeasible v := by
    rw [BessParams.isLiteralFeasible_iff]
    refine ⟨hfeas.core, ?_, ?_, ?_⟩
    · simp only [Fin.forall_fin_two, forall_bessMarket_iff, mem_freqMarkets, v,
        BessParams.withCanonicalPayments_zDch, BessParams.withCanonicalPayments_zCh,
        BessParams.withCanonicalPayments_zNet, activeSpotChSchedule, Fin.isValue]
      norm_num
    · simp only [Fin.forall_fin_two, v, BessParams.withCanonicalPayments_wLostSpotDch,
        BessParams.withCanonicalPayments_wOk, BessParams.noDc_penUp, BessParams.noDc_eSpot,
        BessParams.noDc_bigM, benchmarkParams, activeSpotChSchedule, paperESpot_def, Fin.isValue]
      norm_num
    · simp only [Fin.forall_fin_two, v, BessParams.withCanonicalPayments_wLostSpotCh,
        BessParams.withCanonicalPayments_wOk, BessParams.noDc_penDown, BessParams.noDc_eSpot,
        BessParams.noDc_bigM, benchmarkParams, activeSpotChSchedule, paperESpot_def, Fin.isValue]
      norm_num
  have hlit_obj : benchmarkParams.noDc.literalObjective v = 0 := by
    rw [BessParams.literalObjective_def, Fin.sum_univ_two]
    simp [v, benchmarkParams, activeSpotChSchedule]
  have hrep_obj : benchmarkParams.noDc.repairedObjective v = -16 := by
    rw [BessParams.repairedObjective_noDc, Fin.sum_univ_two]
    simp only [v, BessParams.hourlyNetRevenue_withCanonicalPayments,
      BessParams.exactHourlyNetRevenue_def, Fin.sum_univ_two, sum_freqMarkets,
      BessParams.noDc_pMax, BessParams.noDc_eSpot, BessParams.noDc_priceMax,
      BessParams.noDc_penUp, BessParams.noDc_penDown,
      benchmarkParams, activeSpotChSchedule, paperPMax_def, paperESpot_def, Fin.isValue]
    norm_num
  exact ⟨hlit, hfeas, hlit_obj, hrep_obj⟩

/-- Auxiliary variable assignment on `benchmarkParams` with zero bids in all markets (`xBid = 0`),
`wOk 0 0 = 0`, and unguarded spot imbalance penalties `wLostSpotDch 0 0 = 24`,
`wLostSpotCh 0 0 = 22`. -/
noncomputable def unacceptedSpotPenaltyWitness : BessVars (Fin 2) (Fin 2) 2 :=
  { benchmarkParams.withCanonicalPayments benchmarkParams.idleSchedule with
    wOk := fun s h ↦ if s = 0 ∧ h = 0 then 0 else 1
    wLostSpotDch := fun s h ↦ if s = 0 ∧ h = 0 then 24 else 0
    wLostSpotCh := fun s h ↦ if s = 0 ∧ h = 0 then 22 else 0 }

/-- **Counterexample 3 (Unguarded spot imbalance penalties when `x_{shm}^{bid,acc} = 0`)**:
On `benchmarkParams`, `unacceptedSpotPenaltyWitness` submits and accepts zero bids in every market
(`∀ h m, xBid h m = 0` and `∀ s h m, xBidAcc s h m = 0`), yet satisfies
`benchmarkParams.IsLiteralFeasible` with `wLostSpotDch 0 0 = 24 > 0` and
`wLostSpotCh 0 0 = 22 > 0`, whereas the repaired feasible lift
`benchmarkParams.withCanonicalPayments unacceptedSpotPenaltyWitness` satisfies
`benchmarkParams.IsFeasible` with `wLostSpotDch 0 0 = 0` and `wLostSpotCh 0 0 = 0`. -/
theorem counterexample3_literal_charges_spot_penalty_without_spot_bid :
    (∀ h m, unacceptedSpotPenaltyWitness.xBid h m = 0) ∧
    (∀ s h m, unacceptedSpotPenaltyWitness.xBidAcc s h m = 0) ∧
    benchmarkParams.IsLiteralFeasible unacceptedSpotPenaltyWitness ∧
    unacceptedSpotPenaltyWitness.wLostSpotDch 0 0 = 24 ∧
    unacceptedSpotPenaltyWitness.wLostSpotCh 0 0 = 22 ∧
    benchmarkParams.IsFeasible
      (benchmarkParams.withCanonicalPayments unacceptedSpotPenaltyWitness) ∧
    (benchmarkParams.withCanonicalPayments unacceptedSpotPenaltyWitness).wLostSpotDch 0 0 = 0 ∧
    (benchmarkParams.withCanonicalPayments unacceptedSpotPenaltyWitness).wLostSpotCh 0 0 = 0 := by
  have hidle_phys := BessParams.idleSchedule_isPhysicalScheduleFeasible
    benchmarkParams_isWellPosed benchmarkParams_hasSufficientBigM
  have hphys : benchmarkParams.IsPhysicalScheduleFeasible unacceptedSpotPenaltyWitness := by
    rw [BessParams.isPhysicalScheduleFeasible_iff] at hidle_phys ⊢
    refine ⟨hidle_phys.1, hidle_phys.2.1, hidle_phys.2.2.1, hidle_phys.2.2.2.1,
      hidle_phys.2.2.2.2.1, hidle_phys.2.2.2.2.2.1, ?_,
      hidle_phys.2.2.2.2.2.2.2.1, hidle_phys.2.2.2.2.2.2.2.2.1,
      hidle_phys.2.2.2.2.2.2.2.2.2.1, hidle_phys.2.2.2.2.2.2.2.2.2.2.1,
      hidle_phys.2.2.2.2.2.2.2.2.2.2.2.1, hidle_phys.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hidle_phys.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hidle_phys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hidle_phys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hidle_phys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hidle_phys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hidle_phys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_,
      hidle_phys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · simp only [Fin.forall_fin_two, isBinary_iff, unacceptedSpotPenaltyWitness, Fin.isValue]
      norm_num
    · simp only [Fin.forall_fin_two, sum_bessMarket, unacceptedSpotPenaltyWitness, benchmarkParams,
        BessParams.withCanonicalPayments_sDch, BessParams.withCanonicalPayments_sCh,
        BessParams.idleSchedule_sDch, BessParams.idleSchedule_sCh, Pi.zero_apply, Fin.isValue]
      norm_num
  have hrep : benchmarkParams.IsFeasible
      (benchmarkParams.withCanonicalPayments unacceptedSpotPenaltyWitness) :=
    hphys.isFeasible_withCanonicalPayments benchmarkParams_isWellPosed
      benchmarkParams_hasSufficientBigM
  have hlit : benchmarkParams.IsLiteralFeasible unacceptedSpotPenaltyWitness := by
    rw [BessParams.isLiteralFeasible_iff, BessParams.isCoreCommonFeasible_iff]
    refine ⟨⟨hphys.xBid_isBinary, hphys.xPrice_nonneg, hphys.xBidAcc_isBinary, hphys.zSoc_nonneg,
      fun s t m ↦ ⟨hphys.zDch_nonneg s t m, hphys.zCh_nonneg s t m⟩,
      fun s t m ↦ ⟨hphys.sDch_nonneg s t m, hphys.sCh_nonneg s t m⟩,
      ?_, hphys.wOk_isBinary, ?_, fun _ _ ↦ le_rfl,
      fun _ _ ↦ ⟨le_rfl, le_rfl⟩, hphys.sum_xBid_le_one, hphys.xBidAcc_le_xBid,
      hphys.price_sub_xPrice_le, hphys.xPrice_sub_priceMax_le, hphys.xPrice_le_bidMax,
      hphys.bidMin_mul_sum_xBid_le_xPrice, hphys.zDch_add_sDch_eq, hphys.zCh_add_sCh_eq,
      hphys.zNet_eq, hphys.zSoc_zero, hphys.zSoc_bounds, hphys.zSoc_succ, hphys.sum_slack_le,
      ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [Fin.forall_fin_two, sum_freqMarkets, unacceptedSpotPenaltyWitness, benchmarkParams,
        BessParams.withCanonicalPayments_wAvail, BessParams.withCanonicalPayments_wSpotDch,
        BessParams.withCanonicalPayments_wSpotCh, BessParams.idleSchedule_xPrice,
        BessParams.idleSchedule_xBidAcc, Pi.zero_apply, paperPMax_def, paperESpot_def, Fin.isValue]
      norm_num
    · simp only [Fin.forall_fin_two, sum_freqMarkets, unacceptedSpotPenaltyWitness, benchmarkParams,
        BessParams.withCanonicalPayments_wWonAvail, BessParams.withCanonicalPayments_wLostAvail,
        BessParams.withCanonicalPayments_wWonSpotDch, BessParams.idleSchedule_xPrice,
        BessParams.idleSchedule_xBidAcc, BessParams.idleSchedule_wOk, Pi.zero_apply, paperPMax_def,
        paperESpot_def, Fin.isValue]
      norm_num
    · simp only [Fin.forall_fin_two, sum_freqMarkets, unacceptedSpotPenaltyWitness, benchmarkParams,
        BessParams.withCanonicalPayments_wAvail, BessParams.idleSchedule_xPrice,
        BessParams.idleSchedule_xBidAcc, Pi.zero_apply, paperPMax_def, Fin.isValue]
      norm_num
    · simp only [Fin.forall_fin_two, unacceptedSpotPenaltyWitness, benchmarkParams,
        BessParams.withCanonicalPayments_wSpotDch, BessParams.idleSchedule_xBidAcc,
        Pi.zero_apply, paperESpot_def, Fin.isValue]
      norm_num
    · simp only [Fin.forall_fin_two, unacceptedSpotPenaltyWitness, benchmarkParams,
        BessParams.withCanonicalPayments_wSpotCh, BessParams.idleSchedule_xBidAcc,
        Pi.zero_apply, paperESpot_def, Fin.isValue]
      norm_num
    · simp only [Fin.forall_fin_two, sum_freqMarkets, unacceptedSpotPenaltyWitness, benchmarkParams,
        BessParams.withCanonicalPayments_wWonAvail, BessParams.withCanonicalPayments_wAvail,
        BessParams.idleSchedule_xPrice, BessParams.idleSchedule_xBidAcc,
        BessParams.idleSchedule_wOk, Pi.zero_apply, paperPMax_def, Fin.isValue]
      norm_num
    · simp only [Fin.forall_fin_two, sum_freqMarkets, unacceptedSpotPenaltyWitness, benchmarkParams,
        BessParams.withCanonicalPayments_wLostAvail, BessParams.withCanonicalPayments_wAvail,
        BessParams.idleSchedule_xPrice, BessParams.idleSchedule_xBidAcc,
        BessParams.idleSchedule_wOk, Pi.zero_apply, paperPMax_def, Fin.isValue]
      norm_num
    · simp only [Fin.forall_fin_two, unacceptedSpotPenaltyWitness, benchmarkParams,
        BessParams.withCanonicalPayments_wWonSpotDch, BessParams.withCanonicalPayments_wSpotDch,
        BessParams.idleSchedule_xBidAcc, BessParams.idleSchedule_wOk, Pi.zero_apply,
        paperESpot_def, Fin.isValue]
      norm_num
    · intro s t m hm hf
      exact ⟨(hphys.droop_guards s t hm).1 hf, by simp [unacceptedSpotPenaltyWitness],
        by simp [unacceptedSpotPenaltyWitness]⟩
    · simp only [Fin.forall_fin_two, unacceptedSpotPenaltyWitness, benchmarkParams, paperESpot_def,
        Fin.isValue]
      norm_num
    · simp only [Fin.forall_fin_two, unacceptedSpotPenaltyWitness, benchmarkParams, paperESpot_def,
        Fin.isValue]
      norm_num
  refine ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, hlit, ?_, ?_, hrep, ?_, ?_⟩
  · simp [unacceptedSpotPenaltyWitness]
  · simp [unacceptedSpotPenaltyWitness]
  · simp [unacceptedSpotPenaltyWitness]
  · simp [unacceptedSpotPenaltyWitness]

/-- **Counterexample 4 (Unconstrained auxiliary variable `w_{sh}^{energy} ≥ 0` in Eq. (20))**:
For every real bound `B : ℝ`, there exists `v` satisfying `benchmarkParams.IsLiteralFeasible v`
with `B < benchmarkParams.literalObjective v`, whereas every `v` satisfying
`benchmarkParams.IsFeasible v` enforces `v.wEnergy = 0` and
`benchmarkParams.repairedObjective v ≤ 212`. -/
theorem counterexample4_literal_objective_unbounded_above :
    (∀ B : ℝ, ∃ v : BessVars (Fin 2) (Fin 2) 2,
      benchmarkParams.IsLiteralFeasible v ∧ B < benchmarkParams.literalObjective v) ∧
    (∀ v : BessVars (Fin 2) (Fin 2) 2, benchmarkParams.IsFeasible v →
      v.wEnergy = 0 ∧ benchmarkParams.repairedObjective v ≤ 212) := by
  refine ⟨fun B ↦ ?_, fun v hv ↦ ?_⟩
  · let w0 := max 0 (2 * B + 1)
    let v : BessVars (Fin 2) (Fin 2) 2 :=
      { benchmarkParams.withCanonicalPayments benchmarkParams.idleSchedule with
        wEnergy := fun s h ↦ if s = 0 ∧ h = 0 then w0 else 0 }
    refine ⟨v, ?_, ?_⟩
    · have hidle_phys := BessParams.idleSchedule_isPhysicalScheduleFeasible
        benchmarkParams_isWellPosed benchmarkParams_hasSufficientBigM
      have hidle_full := hidle_phys.isFeasible_withCanonicalPayments
        benchmarkParams_isWellPosed benchmarkParams_hasSufficientBigM
      have hidle := hidle_full.core
      rw [BessParams.isCoreCommonFeasible_iff] at hidle
      rw [BessParams.isLiteralFeasible_iff, BessParams.isCoreCommonFeasible_iff]
      dsimp only [v]
      refine ⟨⟨hidle.1, hidle.2.1, hidle.2.2.1, hidle.2.2.2.1, hidle.2.2.2.2.1,
        hidle.2.2.2.2.2.1, hidle.2.2.2.2.2.2.1, hidle.2.2.2.2.2.2.2.1,
        hidle.2.2.2.2.2.2.2.2.1, ?_, hidle.2.2.2.2.2.2.2.2.2.2⟩,
        fun s t m hm hf ↦ ⟨(hidle_full.2.1 s t m hm).1 hf, by simp, by simp⟩,
        ?_, ?_⟩
      · intro s h
        dsimp [w0]
        split_ifs
        · exact le_max_left _ _
        · exact le_rfl
      · simp only [Fin.forall_fin_two, BessParams.withCanonicalPayments_wLostSpotDch,
          BessParams.withCanonicalPayments_wOk, BessParams.idleSchedule_xBidAcc,
          BessParams.idleSchedule_wOk, Pi.zero_apply, benchmarkParams, paperESpot_def]
        norm_num
      · simp only [Fin.forall_fin_two, BessParams.withCanonicalPayments_wLostSpotCh,
          BessParams.withCanonicalPayments_wOk, BessParams.idleSchedule_xBidAcc,
          BessParams.idleSchedule_wOk, Pi.zero_apply, benchmarkParams, paperESpot_def]
        norm_num
    · have hobj : benchmarkParams.literalObjective v = (1 / 2) * w0 := by
        rw [BessParams.literalObjective_def, Fin.sum_univ_two]
        simp [v, benchmarkParams]
      rw [hobj]
      have hw0 : 2 * B + 1 ≤ w0 := le_max_right _ _
      linarith
  · refine ⟨?_, ?_⟩
    · ext s h
      exact hv.wEnergy_eq_zero s h
    · have hb := BessParams.repairedObjective_le_bound benchmarkParams_isWellPosed
        (fun _ _ _ ↦ by norm_num [benchmarkParams]) hv
      have heval : ∑ s : Fin 2, benchmarkParams.prob s *
          ∑ h : Fin 2, (benchmarkParams.pMax * benchmarkParams.bidMax +
            benchmarkParams.eSpot * benchmarkParams.priceMax s h .spotDch) = 212 := by
        norm_num [Fin.sum_univ_two, benchmarkParams, paperPMax_def, paperESpot_def]
      linarith

end FormulationCounterexamples

end Papers.arxiv_2506_08472
