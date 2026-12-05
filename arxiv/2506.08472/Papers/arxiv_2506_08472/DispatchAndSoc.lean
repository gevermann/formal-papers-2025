module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zeenat Hameed and Chresten Træholt, "BESS Participation Planning for Provision of Grid Services in
Energy and Regulation Markets", arXiv:2506.08472 (v1), https://arxiv.org/abs/2506.08472v1. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2506_08472/README.md. -/

public import Papers.arxiv_2506_08472.DroopControl
public import Papers.arxiv_2506_08472.PaymentsAndBidding

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Dispatch, State-of-Charge Evolution, and Optimization Properties (`arXiv:2506.08472`)

Formalization of per-minute dispatch and undelivered-slack decomposition, hourly fulfillment
indicator exactness, telescoping state-of-charge (SOC) energy conservation, participation-share
identities, degradation-cost profit dominance, multi-market stacking monotonicity, and canonical
idle-schedule feasibility for the stochastic BESS participation MILP.

## Main declarations

- **Dispatch, slack, and hourly fulfillment exactness**
  (`Papers.arxiv_2506_08472.BessParams`):
  `IsCoreCommonFeasible.zDch_eq_zero_of_xBidAcc_eq_zero`,
  `IsCoreCommonFeasible.sDch_eq_zero_of_xBidAcc_eq_zero`,
  `IsCoreCommonFeasible.zCh_eq_zero_of_xBidAcc_eq_zero`,
  `IsCoreCommonFeasible.sCh_eq_zero_of_xBidAcc_eq_zero`,
  `IsCoreCommonFeasible.zNet_eq_zero_of_xBidAcc_eq_zero`,
  `IsCoreCommonFeasible.zDch_le_reqDch`, `IsCoreCommonFeasible.zCh_le_reqCh`,
  `IsCoreCommonFeasible.sDch_eq_zero_of_wOk_eq_one`,
  `IsCoreCommonFeasible.sCh_eq_zero_of_wOk_eq_one`,
  `IsCoreCommonFeasible.zDch_eq_reqDch_mul_xBidAcc_of_wOk_eq_one`,
  `IsCoreCommonFeasible.zCh_eq_reqCh_mul_xBidAcc_of_wOk_eq_one`,
  `IsCoreCommonFeasible.wOk_eq_zero_of_slack_pos`, `IsFeasible.zDch_mul_zCh_eq_zero`.
- **Telescoping state-of-charge evolution and bounds**
  (`Papers.arxiv_2506_08472.BessParams`):
  `IsCoreCommonFeasible.zSoc_eq_sub_sum`, `IsCoreCommonFeasible.zSoc_mem_Icc`,
  `IsCoreCommonFeasible.zSoc_eq_of_no_accept`.
- **Participation shares, degradation dominance, and stacking monotonicity**
  (`Papers.arxiv_2506_08472`):
  `BessVars.bidSubmissionShare_add_idleHourShare`,
  `BessVars.sum_marketBidShare`,
  `BessParams.IsCoreCommonFeasible.bidAcceptanceShare_le_marketBidShare`,
  `BessParams.repairedObjective_le_noDc`, `BessParams.optimalExpectedProfit_mono`,
  `BessParams.optimalExpectedProfit_le_noDc`.
- **Canonical idle schedule and boundedness of optimal expected profit**
  (`Papers.arxiv_2506_08472.BessParams`):
  `idleSchedule`, `idleSchedule_isPhysicalScheduleFeasible`,
  `isRestrictedFeasible_withCanonicalPayments_idleSchedule`,
  `repairedObjective_withCanonicalPayments_idleSchedule`,
  `repairedObjective_le_bound`, `bddAbove_repairedObjective`, `nonneg_optimalExpectedProfit`,
  `optimalExpectedProfit_single_le_stacked`.

## Source correspondence

Corresponds to `IEEE-conference-template-062824.tex`
(`arXiv:2506.08472v1`):

- Section III.B and Section III.F (dispatch, slack, SOC trajectory, and
  fulfillment indicator constraints, lines 301–369): dispatch/slack decomposition, zero-slack
  exactness when `w_{sh}^{ok} = 1`, penalty activation when slack is positive, and telescoping SOC
  energy conservation within `[E_{\min}, E_{\max}]`.
- Section IV.A–IV.B (`\label{sec:results}`, lines 379–433) and Section V (`Conclusions`,
  lines 435–438): participation share conservation, expected profit reduction under positive
  degradation costs (`DC` vs. `no-DC`), and profit ordering across single-market (`N`, `D`, `S`)
  and stacked (`ND`, `NDS`) service configurations.

## Formalization Notes

None in the dispatch, SOC-evolution, and share-conservation identities formalized here; see
`Papers/arxiv_2506_08472/Counterexamples.lean` for the four discrepancies between the printed
formulation (`IsLiteralFeasible`, `literalObjective`) and the physically repaired model
(`IsFeasible`, `repairedObjective`).
-/

@[expose] public section

namespace Papers.arxiv_2506_08472

open Optimization

namespace BessParams

/-! ### Dispatch, slack decomposition, and hourly fulfillment indicator -/

section DispatchAndFulfillment

variable {S H : Type*} {nT : ℕ} {P : BessParams S H nT} {v : BessVars S H nT}

/-- When a bid in market `m` is not accepted at hour `P.hourOf t`, dispatched discharge
`v.zDch s t m` vanishes. -/
theorem IsCoreCommonFeasible.zDch_eq_zero_of_xBidAcc_eq_zero (hv : P.IsCoreCommonFeasible v)
    (s : S) (t : Fin nT) (m : BessMarket) (hacc : v.xBidAcc s (P.hourOf t) m = 0) :
    v.zDch s t m = 0 := by
  have heq := hv.zDch_add_sDch_eq s t m
  rw [hacc, mul_zero] at heq
  linarith [hv.zDch_nonneg s t m, hv.sDch_nonneg s t m]

/-- When a bid in market `m` is not accepted at hour `P.hourOf t`, undelivered discharge slack
`v.sDch s t m` vanishes. -/
theorem IsCoreCommonFeasible.sDch_eq_zero_of_xBidAcc_eq_zero (hv : P.IsCoreCommonFeasible v)
    (s : S) (t : Fin nT) (m : BessMarket) (hacc : v.xBidAcc s (P.hourOf t) m = 0) :
    v.sDch s t m = 0 := by
  have heq := hv.zDch_add_sDch_eq s t m
  rw [hacc, mul_zero] at heq
  linarith [hv.zDch_nonneg s t m, hv.sDch_nonneg s t m]

/-- When a bid in market `m` is not accepted at hour `P.hourOf t`, dispatched charge
`v.zCh s t m` vanishes. -/
theorem IsCoreCommonFeasible.zCh_eq_zero_of_xBidAcc_eq_zero (hv : P.IsCoreCommonFeasible v)
    (s : S) (t : Fin nT) (m : BessMarket) (hacc : v.xBidAcc s (P.hourOf t) m = 0) :
    v.zCh s t m = 0 := by
  have heq := hv.zCh_add_sCh_eq s t m
  rw [hacc, mul_zero] at heq
  linarith [hv.zCh_nonneg s t m, hv.sCh_nonneg s t m]

/-- When a bid in market `m` is not accepted at hour `P.hourOf t`, undelivered charge slack
`v.sCh s t m` vanishes. -/
theorem IsCoreCommonFeasible.sCh_eq_zero_of_xBidAcc_eq_zero (hv : P.IsCoreCommonFeasible v)
    (s : S) (t : Fin nT) (m : BessMarket) (hacc : v.xBidAcc s (P.hourOf t) m = 0) :
    v.sCh s t m = 0 := by
  have heq := hv.zCh_add_sCh_eq s t m
  rw [hacc, mul_zero] at heq
  linarith [hv.zCh_nonneg s t m, hv.sCh_nonneg s t m]

/-- When a bid in market `m` is not accepted at hour `P.hourOf t`, net dispatch
`v.zNet s t m` vanishes. -/
theorem IsCoreCommonFeasible.zNet_eq_zero_of_xBidAcc_eq_zero (hv : P.IsCoreCommonFeasible v)
    (s : S) (t : Fin nT) (m : BessMarket) (hacc : v.xBidAcc s (P.hourOf t) m = 0) :
    v.zNet s t m = 0 := by
  rw [hv.zNet_eq, hv.zDch_eq_zero_of_xBidAcc_eq_zero s t m hacc,
    hv.zCh_eq_zero_of_xBidAcc_eq_zero s t m hacc, sub_zero]

/-- Under `P.IsWellPosed`, dispatched discharge `v.zDch s t m` never exceeds `P.reqDch s t m`. -/
theorem IsCoreCommonFeasible.zDch_le_reqDch (hP : P.IsWellPosed)
    (hv : P.IsCoreCommonFeasible v) (s : S) (t : Fin nT) (m : BessMarket) :
    v.zDch s t m ≤ P.reqDch s t m := by
  have heq := hv.zDch_add_sDch_eq s t m
  have hmul : P.reqDch s t m * v.xBidAcc s (P.hourOf t) m ≤ P.reqDch s t m :=
    mul_le_of_le_one_right (hP.reqDch_nonneg s t m) (hv.xBidAcc_isBinary s (P.hourOf t) m).le_one
  linarith [hv.sDch_nonneg s t m]

/-- Under `P.IsWellPosed`, dispatched charge `v.zCh s t m` never exceeds `P.reqCh s t m`. -/
theorem IsCoreCommonFeasible.zCh_le_reqCh (hP : P.IsWellPosed)
    (hv : P.IsCoreCommonFeasible v) (s : S) (t : Fin nT) (m : BessMarket) :
    v.zCh s t m ≤ P.reqCh s t m := by
  have heq := hv.zCh_add_sCh_eq s t m
  have hmul : P.reqCh s t m * v.xBidAcc s (P.hourOf t) m ≤ P.reqCh s t m :=
    mul_le_of_le_one_right (hP.reqCh_nonneg s t m) (hv.xBidAcc_isBinary s (P.hourOf t) m).le_one
  linarith [hv.sCh_nonneg s t m]

/-- When an hour `h` is marked fulfilled (`v.wOk s h = 1`), every undelivered discharge slack
`v.sDch s t m` for `t ∈ P.hourMinutes h` vanishes. -/
theorem IsCoreCommonFeasible.sDch_eq_zero_of_wOk_eq_one (hv : P.IsCoreCommonFeasible v)
    {s : S} {h : H} (hok : v.wOk s h = 1) {t : Fin nT} (ht : t ∈ P.hourMinutes h)
    (m : BessMarket) :
    v.sDch s t m = 0 := by
  have hsum_le := hv.sum_slack_le s h
  rw [hok, sub_self, mul_zero] at hsum_le
  have hnonneg_outer : ∀ m' ∈ (Finset.univ : Finset BessMarket),
      0 ≤ ∑ t' ∈ P.hourMinutes h, (v.sDch s t' m' + v.sCh s t' m') := fun m' _ ↦
    Finset.sum_nonneg fun t' _ ↦ add_nonneg (hv.sDch_nonneg s t' m') (hv.sCh_nonneg s t' m')
  have hinner_zero : ∑ t' ∈ P.hourMinutes h, (v.sDch s t' m + v.sCh s t' m) = 0 :=
    le_antisymm ((Finset.single_le_sum hnonneg_outer (Finset.mem_univ m)).trans hsum_le)
      (hnonneg_outer m (Finset.mem_univ m))
  have hpair_zero : v.sDch s t m + v.sCh s t m = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun t' _ ↦
      add_nonneg (hv.sDch_nonneg s t' m) (hv.sCh_nonneg s t' m)).mp hinner_zero t ht
  linarith [hv.sDch_nonneg s t m, hv.sCh_nonneg s t m]

/-- When an hour `h` is marked fulfilled (`v.wOk s h = 1`), every undelivered charge slack
`v.sCh s t m` for `t ∈ P.hourMinutes h` vanishes. -/
theorem IsCoreCommonFeasible.sCh_eq_zero_of_wOk_eq_one (hv : P.IsCoreCommonFeasible v)
    {s : S} {h : H} (hok : v.wOk s h = 1) {t : Fin nT} (ht : t ∈ P.hourMinutes h)
    (m : BessMarket) :
    v.sCh s t m = 0 := by
  have hsum_le := hv.sum_slack_le s h
  rw [hok, sub_self, mul_zero] at hsum_le
  have hnonneg_outer : ∀ m' ∈ (Finset.univ : Finset BessMarket),
      0 ≤ ∑ t' ∈ P.hourMinutes h, (v.sDch s t' m' + v.sCh s t' m') := fun m' _ ↦
    Finset.sum_nonneg fun t' _ ↦ add_nonneg (hv.sDch_nonneg s t' m') (hv.sCh_nonneg s t' m')
  have hinner_zero : ∑ t' ∈ P.hourMinutes h, (v.sDch s t' m + v.sCh s t' m) = 0 :=
    le_antisymm ((Finset.single_le_sum hnonneg_outer (Finset.mem_univ m)).trans hsum_le)
      (hnonneg_outer m (Finset.mem_univ m))
  have hpair_zero : v.sDch s t m + v.sCh s t m = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun t' _ ↦
      add_nonneg (hv.sDch_nonneg s t' m) (hv.sCh_nonneg s t' m)).mp hinner_zero t ht
  linarith [hv.sDch_nonneg s t m, hv.sCh_nonneg s t m]

/-- When `v.wOk s (P.hourOf t) = 1`, dispatched discharge `v.zDch s t m` matches the exact
accepted discharge requirement `P.reqDch s t m * v.xBidAcc s (P.hourOf t) m`. -/
theorem IsCoreCommonFeasible.zDch_eq_reqDch_mul_xBidAcc_of_wOk_eq_one
    (hv : P.IsCoreCommonFeasible v) (s : S) (t : Fin nT) (m : BessMarket)
    (hok : v.wOk s (P.hourOf t) = 1) :
    v.zDch s t m = P.reqDch s t m * v.xBidAcc s (P.hourOf t) m := by
  have ht : t ∈ P.hourMinutes (P.hourOf t) := (P.mem_hourMinutes_iff (P.hourOf t) t).mpr rfl
  have heq := hv.zDch_add_sDch_eq s t m
  rw [hv.sDch_eq_zero_of_wOk_eq_one hok ht m, add_zero] at heq
  exact heq

/-- When `v.wOk s (P.hourOf t) = 1`, dispatched charge `v.zCh s t m` matches the exact accepted
charge requirement `P.reqCh s t m * v.xBidAcc s (P.hourOf t) m`. -/
theorem IsCoreCommonFeasible.zCh_eq_reqCh_mul_xBidAcc_of_wOk_eq_one
    (hv : P.IsCoreCommonFeasible v) (s : S) (t : Fin nT) (m : BessMarket)
    (hok : v.wOk s (P.hourOf t) = 1) :
    v.zCh s t m = P.reqCh s t m * v.xBidAcc s (P.hourOf t) m := by
  have ht : t ∈ P.hourMinutes (P.hourOf t) := (P.mem_hourMinutes_iff (P.hourOf t) t).mpr rfl
  have heq := hv.zCh_add_sCh_eq s t m
  rw [hv.sCh_eq_zero_of_wOk_eq_one hok ht m, add_zero] at heq
  exact heq

/-- Non-delivery penalty trigger: if total undelivered slack in hour `h` is strictly positive, then
`v.wOk s h = 0`. -/
theorem IsCoreCommonFeasible.wOk_eq_zero_of_slack_pos (hv : P.IsCoreCommonFeasible v)
    {s : S} {h : H}
    (hsl : 0 < ∑ m : BessMarket, ∑ t ∈ P.hourMinutes h, (v.sDch s t m + v.sCh s t m)) :
    v.wOk s h = 0 := by
  rcases (isBinary_iff (v.wOk s h)).mp (hv.wOk_isBinary s h) with h0 | h1
  · exact h0
  · exfalso
    have hle := hv.sum_slack_le s h
    rw [h1, sub_self, mul_zero] at hle
    linarith

/-- Under `P.IsWellPosed` and `P.IsFeasible v`, simultaneous positive discharge and positive charge
in the same market and minute is impossible: `v.zDch s t m * v.zCh s t m = 0`. -/
theorem IsFeasible.zDch_mul_zCh_eq_zero (hP : P.IsWellPosed) (hv : P.IsFeasible v)
    (s : S) (t : Fin nT) (m : BessMarket) :
    v.zDch s t m * v.zCh s t m = 0 := by
  rcases mul_eq_zero.mp (P.reqDch_mul_reqCh_eq_zero hP s t m) with hdch | hch
  · have hle := hv.core.zDch_le_reqDch hP s t m
    rw [hdch] at hle
    have hz : v.zDch s t m = 0 := le_antisymm hle (hv.core.zDch_nonneg s t m)
    rw [hz, zero_mul]
  · have hle := hv.core.zCh_le_reqCh hP s t m
    rw [hch] at hle
    have hz : v.zCh s t m = 0 := le_antisymm hle (hv.core.zCh_nonneg s t m)
    rw [hz, mul_zero]

end DispatchAndFulfillment

/-! ### Telescoping state-of-charge evolution and bounds -/

section SocEvolution

variable {S H : Type*} {nT : ℕ} {P : BessParams S H nT} {v : BessVars S H nT}

private noncomputable def prefixMinutes (nT k : ℕ) : Finset (Fin nT) :=
  @Finset.filter (Fin nT) (fun t ↦ (t : ℕ) < k) (Classical.decPred _) Finset.univ

private lemma prefixMinutes_zero (nT : ℕ) : prefixMinutes nT 0 = ∅ := by
  ext t
  simp [prefixMinutes]

private lemma prefixMinutes_succ {nT : ℕ} (t : Fin nT) :
    prefixMinutes nT (t + 1) = insert t (prefixMinutes nT t) := by
  ext u
  simp only [prefixMinutes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hu
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
    · exact Or.inr hlt
    · exact Or.inl (Fin.ext heq)
  · rintro (rfl | hlt)
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt hlt

private lemma not_mem_prefixMinutes {nT : ℕ} (t : Fin nT) : t ∉ prefixMinutes nT t := by
  simp [prefixMinutes]

/-- Telescoping state-of-charge conservation: at every boundary `k : Fin (nT + 1)`,
`v.zSoc s k` equals the initial state of charge `P.socInit` minus the cumulative net energy
discharged across all earlier periods `t < k`. -/
theorem IsCoreCommonFeasible.zSoc_eq_sub_sum (hv : P.IsCoreCommonFeasible v)
    (s : S) (k : Fin (nT + 1)) :
    v.zSoc s k =
      P.socInit -
        ∑ t ∈ @Finset.filter (Fin nT) (fun t ↦ (t : ℕ) < (k : ℕ)) (Classical.decPred _)
          Finset.univ,
          ∑ m : BessMarket, v.zNet s t m := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    have h0 : (⟨0, hk⟩ : Fin (nT + 1)) = 0 := rfl
    rw [h0, hv.zSoc_zero s]
    simp
  | succ m ih =>
    have hm_lt : m < nT := Nat.lt_of_succ_lt_succ hk
    let t : Fin nT := ⟨m, hm_lt⟩
    have hcast : t.castSucc = ⟨m, Nat.lt_succ_of_lt hm_lt⟩ := rfl
    have hsucc : t.succ = ⟨m + 1, hk⟩ := rfl
    rw [← hsucc, hv.zSoc_succ s t, hcast, ih (Nat.lt_succ_of_lt hm_lt)]
    change P.socInit - ∑ u ∈ prefixMinutes nT t, ∑ m' : BessMarket, v.zNet s u m' -
      ∑ m' : BessMarket, v.zNet s t m' =
      P.socInit - ∑ u ∈ prefixMinutes nT (t + 1), ∑ m' : BessMarket, v.zNet s u m'
    rw [prefixMinutes_succ t, Finset.sum_insert (not_mem_prefixMinutes t)]
    ring

/-- Under `P.IsWellPosed`, the state of charge `v.zSoc s k` remains inside `[P.eMin, P.eMax]` at
every boundary `k : Fin (nT + 1)`. -/
theorem IsCoreCommonFeasible.zSoc_mem_Icc (hP : P.IsWellPosed)
    (hv : P.IsCoreCommonFeasible v) (s : S) (k : Fin (nT + 1)) :
    v.zSoc s k ∈ Set.Icc P.eMin P.eMax := by
  cases k using Fin.cases with
  | zero =>
    rw [hv.zSoc_zero s]
    exact ⟨hP.eMin_le_socInit, hP.socInit_le_eMax⟩
  | succ t =>
    rw [hv.zSoc_succ s t]
    exact ⟨hv.eMin_le_zSoc_sub_sum_zNet s t, hv.zSoc_sub_sum_zNet_le_eMax s t⟩

/-- Whenever no bid is accepted during `[k₁, k₂)`, the state of charge is invariant between
`k₁` and `k₂`. -/
theorem IsCoreCommonFeasible.zSoc_eq_of_no_accept (hv : P.IsCoreCommonFeasible v)
    (s : S) {k₁ k₂ : Fin (nT + 1)} (hk : (k₁ : ℕ) ≤ (k₂ : ℕ))
    (hno : ∀ t : Fin nT, (k₁ : ℕ) ≤ (t : ℕ) → (t : ℕ) < (k₂ : ℕ) →
      ∀ m : BessMarket, v.xBidAcc s (P.hourOf t) m = 0) :
    v.zSoc s k₂ = v.zSoc s k₁ := by
  rw [hv.zSoc_eq_sub_sum s k₂, hv.zSoc_eq_sub_sum s k₁]
  congr 1
  have hsub : prefixMinutes nT k₁ ⊆ prefixMinutes nT k₂ := by
    intro t ht
    simp only [prefixMinutes, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact lt_of_lt_of_le ht hk
  symm
  refine Finset.sum_subset hsub fun t ht2 ht1 ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ht1 ht2
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  exact hv.zNet_eq_zero_of_xBidAcc_eq_zero s t m (hno t ht1 ht2 m)

end SocEvolution

end BessParams

/-! ### Participation shares, degradation dominance, and stacking monotonicity -/

section ParticipationShares

variable {S H : Type*} {nT : ℕ}

/-- When `H` is finite and nonempty, hourly bid-submission share and idle-hour share sum to `1`. -/
theorem BessVars.bidSubmissionShare_add_idleHourShare [Fintype H] [Nonempty H]
    (v : BessVars S H nT) :
    v.bidSubmissionShare + v.idleHourShare = 1 := by
  rw [BessVars.bidSubmissionShare_def, BessVars.idleHourShare_def, ← add_div,
    ← Finset.sum_add_distrib]
  have hsum : ∑ h : H, ((∑ m : BessMarket, v.xBid h m) + (1 - ∑ m : BessMarket, v.xBid h m)) =
      (Fintype.card H : ℝ) := by
    simp
  rw [hsum]
  have hcard : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact div_self hcard

/-- The sum of market-by-market bid shares equals the overall hourly bid-submission share. -/
theorem BessVars.sum_marketBidShare [Fintype H] (v : BessVars S H nT) :
    ∑ m : BessMarket, v.marketBidShare m = v.bidSubmissionShare := by
  simp only [BessVars.marketBidShare_def, BessVars.bidSubmissionShare_def, div_eq_mul_inv,
    ← Finset.sum_mul]
  rw [Finset.sum_comm]

end ParticipationShares

namespace BessParams

section SharesAndMonotonicity

variable {S H : Type*} {nT : ℕ}

/-- In every scenario `s` and market `m`, the bid-acceptance share never exceeds the
bid-submission share. -/
theorem IsCoreCommonFeasible.bidAcceptanceShare_le_marketBidShare [Fintype H]
    {P : BessParams S H nT} {v : BessVars S H nT} (hv : P.IsCoreCommonFeasible v)
    (s : S) (m : BessMarket) :
    v.bidAcceptanceShare s m ≤ v.marketBidShare m := by
  rw [BessVars.bidAcceptanceShare_def, BessVars.marketBidShare_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun h _ ↦ hv.xBidAcc_le_xBid s h m) (Nat.cast_nonneg _)

/-- Every market bid share lies in `[0, 1]`. -/
theorem IsCoreCommonFeasible.marketBidShare_mem_Icc [Fintype H]
    {P : BessParams S H nT} {v : BessVars S H nT} (hv : P.IsCoreCommonFeasible v)
    (m : BessMarket) :
    v.marketBidShare m ∈ Set.Icc 0 1 := by
  rw [BessVars.marketBidShare_def]
  refine ⟨div_nonneg (Finset.sum_nonneg fun h _ ↦ (hv.xBid_isBinary h m).nonneg)
    (Nat.cast_nonneg _), ?_⟩
  have hle : ∑ h : H, v.xBid h m ≤ (Fintype.card H : ℝ) := by
    calc
      ∑ h : H, v.xBid h m ≤ ∑ _h : H, (1 : ℝ) :=
        Finset.sum_le_sum fun h _ ↦ (hv.xBid_isBinary h m).le_one
      _ = (Fintype.card H : ℝ) := by simp
  exact div_le_one_of_le₀ hle (Nat.cast_nonneg _)

/-- Degradation-cost profit dominance on any feasible schedule: when scenario probabilities and
degradation costs are nonnegative, including degradation costs never increases expected profit
relative to `P.noDc`. -/
theorem repairedObjective_le_noDc [Fintype S] [Fintype H]
    {P : BessParams S H nT} {v : BessVars S H nT}
    (hprob : ∀ s, 0 ≤ P.prob s) (hdeg : ∀ s t m, 0 ≤ P.degCost s t m)
    (hv : P.IsFeasible v) :
    P.repairedObjective v ≤ P.noDc.repairedObjective v := by
  rw [BessParams.repairedObjective_def, BessParams.repairedObjective_noDc]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hprob s)
  have hdeg_sum :
      0 ≤ ∑ t : Fin nT, ∑ m : BessMarket, P.degCost s t m * v.xBidAcc s (P.hourOf t) m :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (hdeg s t m) (hv.core.xBidAcc_isBinary s (P.hourOf t) m).nonneg
  linarith

/-- Monotonicity of optimal expected profit with respect to enlarging the allowed market subset
`allowed₁ ⊆ allowed₂` (when the smaller feasible set is nonempty and the larger objective image is
bounded above). -/
theorem optimalExpectedProfit_mono [Fintype S] [Fintype H]
    {P : BessParams S H nT} {allowed₁ allowed₂ : Finset BessMarket}
    (hsub : allowed₁ ⊆ allowed₂)
    (hne : {v | P.IsRestrictedFeasible allowed₁ v}.Nonempty)
    (hbdd : BddAbove (P.repairedObjective '' {v | P.IsRestrictedFeasible allowed₂ v})) :
    P.optimalExpectedProfit allowed₁ ≤ P.optimalExpectedProfit allowed₂ := by
  rw [BessParams.optimalExpectedProfit_def, BessParams.optimalExpectedProfit_def]
  refine csSup_le_csSup hbdd (hne.image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, hv.mono hsub, rfl⟩

/-- Optimal expected profit under positive degradation costs never exceeds optimal expected profit
in the degradation-cost-free (`noDc`) configuration. -/
theorem optimalExpectedProfit_le_noDc [Fintype S] [Fintype H]
    {P : BessParams S H nT} (allowed : Finset BessMarket)
    (hprob : ∀ s, 0 ≤ P.prob s) (hdeg : ∀ s t m, 0 ≤ P.degCost s t m)
    (hne : {v | P.IsRestrictedFeasible allowed v}.Nonempty)
    (hbdd : BddAbove (P.noDc.repairedObjective '' {v | P.noDc.IsRestrictedFeasible allowed v})) :
    P.optimalExpectedProfit allowed ≤ P.noDc.optimalExpectedProfit allowed := by
  rw [BessParams.optimalExpectedProfit_def, BessParams.optimalExpectedProfit_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  have hmem : P.noDc.repairedObjective v ∈
      P.noDc.repairedObjective '' {w | P.noDc.IsRestrictedFeasible allowed w} :=
    ⟨v, (isRestrictedFeasible_noDc_iff P allowed v).mpr hv, rfl⟩
  exact (repairedObjective_le_noDc hprob hdeg hv.isFeasible).trans (le_csSup hbdd hmem)

end SharesAndMonotonicity

/-! ### Canonical idle schedule and boundedness of optimal expected profit -/

section IdleScheduleAndBounds

variable {S H : Type*} {nT : ℕ}

/-- Canonical idle physical schedule: submits zero bids, sets bid prices to `0`, dispatches
zero energy, holds state of charge constant at `P.socInit`, and marks every hour fulfilled
(`wOk = 1`). -/
def idleSchedule (P : BessParams S H nT) : BessVars S H nT where
  xBid := 0
  xPrice := 0
  xBidAcc := 0
  zDch := 0
  zCh := 0
  zNet := 0
  sDch := 0
  sCh := 0
  zSoc _ _ := P.socInit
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

@[simp] lemma idleSchedule_xBid (P : BessParams S H nT) : P.idleSchedule.xBid = 0 := rfl
@[simp] lemma idleSchedule_xPrice (P : BessParams S H nT) : P.idleSchedule.xPrice = 0 := rfl
@[simp] lemma idleSchedule_xBidAcc (P : BessParams S H nT) : P.idleSchedule.xBidAcc = 0 := rfl
@[simp] lemma idleSchedule_zDch (P : BessParams S H nT) : P.idleSchedule.zDch = 0 := rfl
@[simp] lemma idleSchedule_zCh (P : BessParams S H nT) : P.idleSchedule.zCh = 0 := rfl
@[simp] lemma idleSchedule_zNet (P : BessParams S H nT) : P.idleSchedule.zNet = 0 := rfl
@[simp] lemma idleSchedule_sDch (P : BessParams S H nT) : P.idleSchedule.sDch = 0 := rfl
@[simp] lemma idleSchedule_sCh (P : BessParams S H nT) : P.idleSchedule.sCh = 0 := rfl
@[simp] lemma idleSchedule_zSoc (P : BessParams S H nT) (s : S) (k : Fin (nT + 1)) :
    P.idleSchedule.zSoc s k = P.socInit := rfl
@[simp] lemma idleSchedule_wOk (P : BessParams S H nT) (s : S) (h : H) :
    P.idleSchedule.wOk s h = 1 := rfl
@[simp] lemma idleSchedule_wAvail (P : BessParams S H nT) : P.idleSchedule.wAvail = 0 := rfl
@[simp] lemma idleSchedule_wSpotDch (P : BessParams S H nT) : P.idleSchedule.wSpotDch = 0 := rfl
@[simp] lemma idleSchedule_wSpotCh (P : BessParams S H nT) : P.idleSchedule.wSpotCh = 0 := rfl
@[simp] lemma idleSchedule_wWonAvail (P : BessParams S H nT) : P.idleSchedule.wWonAvail = 0 := rfl
@[simp] lemma idleSchedule_wLostAvail (P : BessParams S H nT) : P.idleSchedule.wLostAvail = 0 := rfl
@[simp] lemma idleSchedule_wWonSpotDch (P : BessParams S H nT) :
    P.idleSchedule.wWonSpotDch = 0 := rfl
@[simp] lemma idleSchedule_wPaidSpotCh (P : BessParams S H nT) :
    P.idleSchedule.wPaidSpotCh = 0 := rfl
@[simp] lemma idleSchedule_wLostSpotDch (P : BessParams S H nT) :
    P.idleSchedule.wLostSpotDch = 0 := rfl
@[simp] lemma idleSchedule_wLostSpotCh (P : BessParams S H nT) :
    P.idleSchedule.wLostSpotCh = 0 := rfl
@[simp] lemma idleSchedule_wEnergy (P : BessParams S H nT) : P.idleSchedule.wEnergy = 0 := rfl
@[simp] lemma idleSchedule_sSocTargetPos (P : BessParams S H nT) :
    P.idleSchedule.sSocTargetPos = 0 := rfl
@[simp] lemma idleSchedule_sSocTargetNeg (P : BessParams S H nT) :
    P.idleSchedule.sSocTargetNeg = 0 := rfl

/-- Under `P.IsWellPosed` and `P.HasSufficientBigM`, `P.idleSchedule` is physically feasible. -/
theorem idleSchedule_isPhysicalScheduleFeasible {P : BessParams S H nT}
    (hP : P.IsWellPosed) (hM : P.HasSufficientBigM) :
    P.IsPhysicalScheduleFeasible P.idleSchedule := by
  rw [isPhysicalScheduleFeasible_iff]
  refine ⟨fun _ _ ↦ isBinary_zero, fun _ ↦ le_rfl, fun _ _ _ ↦ isBinary_zero,
    fun _ _ ↦ hP.eMin_nonneg.trans hP.eMin_le_socInit,
    fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩, fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩,
    fun _ _ ↦ isBinary_one,
    fun _ ↦ by simp [idleSchedule],
    fun _ _ _ ↦ le_rfl,
    fun _ _ ↦ by simp [idleSchedule],
    fun s h m ↦ by
      simp only [idleSchedule, Pi.zero_apply, sub_zero, zero_sub, mul_one]
      exact (neg_nonpos.mpr (hP.priceMax_nonneg s h m)).trans hM.bigM_nonneg,
    fun _ ↦ hP.bidMin_nonneg.trans hP.bidMin_le_bidMax,
    fun _ ↦ by simp [idleSchedule],
    fun _ _ _ ↦ by simp [idleSchedule],
    fun _ _ _ ↦ by simp [idleSchedule],
    fun _ _ _ ↦ by simp [idleSchedule],
    fun _ ↦ rfl,
    fun _ _ ↦ by
      simp only [idleSchedule, Pi.zero_apply, Finset.sum_const_zero, sub_zero]
      exact ⟨hP.eMin_le_socInit, hP.socInit_le_eMax⟩,
    fun _ _ ↦ by simp [idleSchedule],
    fun _ _ ↦ by simp [idleSchedule],
    fun _ _ _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

/-- Under `P.IsWellPosed` and `P.HasSufficientBigM`, lifting `P.idleSchedule` via
`P.withCanonicalPayments` produces a feasible solution for every allowed market subset `allowed`. -/
theorem isRestrictedFeasible_withCanonicalPayments_idleSchedule {P : BessParams S H nT}
    (hP : P.IsWellPosed) (hM : P.HasSufficientBigM) (allowed : Finset BessMarket) :
    P.IsRestrictedFeasible allowed (P.withCanonicalPayments P.idleSchedule) :=
  (idleSchedule_isPhysicalScheduleFeasible hP hM).isRestrictedFeasible_withCanonicalPayments
    hP hM (fun _ _ _ ↦ rfl)

/-- The canonical idle schedule achieves zero repaired expected profit. -/
@[simp]
theorem repairedObjective_withCanonicalPayments_idleSchedule [Fintype S] [Fintype H]
    (P : BessParams S H nT) :
    P.repairedObjective (P.withCanonicalPayments P.idleSchedule) = 0 := by
  simp [BessParams.repairedObjective_def, exactHourlyNetRevenue_def, idleSchedule]

/-- Explicit finite upper bound on `P.repairedObjective v` for any feasible solution `v` when
scenario probabilities and degradation costs are nonnegative. -/
theorem repairedObjective_le_bound [Fintype S] [Fintype H]
    {P : BessParams S H nT} {v : BessVars S H nT}
    (hP : P.IsWellPosed) (hdeg : ∀ s t m, 0 ≤ P.degCost s t m) (hv : P.IsFeasible v) :
    P.repairedObjective v ≤
      ∑ s : S, P.prob s *
        ∑ h : H, (P.pMax * P.bidMax + P.eSpot * P.priceMax s h .spotDch) := by
  rw [BessParams.repairedObjective_def]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hP.prob_nonneg s)
  have hdeg_nonneg :
      0 ≤ ∑ t : Fin nT, ∑ m : BessMarket, P.degCost s t m * v.xBidAcc s (P.hourOf t) m :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (hdeg s t m) (hv.core.xBidAcc_isBinary s (P.hourOf t) m).nonneg
  have hrev_le : ∑ h : H, v.hourlyNetRevenue s h ≤
      ∑ h : H, (P.pMax * P.bidMax + P.eSpot * P.priceMax s h .spotDch) := by
    refine Finset.sum_le_sum fun h _ ↦ ?_
    rw [BessVars.hourlyNetRevenue_def]
    have hwon_avail : v.wWonAvail s h ≤ P.pMax * P.bidMax := by
      calc
        v.wWonAvail s h ≤ v.wAvail s h := hv.core.wWonAvail_le_wAvail s h
        _ ≤ P.pMax * v.xPrice h := hv.core.wAvail_le_pMax_mul_xPrice s h
        _ ≤ P.pMax * P.bidMax :=
          mul_le_mul_of_nonneg_left (hv.core.xPrice_le_bidMax h) hP.pMax_nonneg
    have hwon_spot : v.wWonSpotDch s h ≤ P.eSpot * P.priceMax s h .spotDch :=
      (hv.core.wWonSpotDch_le_wSpotDch s h).trans (hv.core.wSpotDch_le_eSpot_mul_priceMax s h)
    linarith [hv.core.wLostAvail_nonneg s h, hv.wPaidSpotCh_nonneg s h,
      hv.core.wLostSpotDch_nonneg s h, hv.core.wLostSpotCh_nonneg s h]
  linarith

/-- The image of `P.repairedObjective` over `P.IsRestrictedFeasible allowed` is bounded above. -/
theorem bddAbove_repairedObjective [Fintype S] [Fintype H]
    {P : BessParams S H nT} (hP : P.IsWellPosed) (hdeg : ∀ s t m, 0 ≤ P.degCost s t m)
    (allowed : Finset BessMarket) :
    BddAbove (P.repairedObjective '' {v | P.IsRestrictedFeasible allowed v}) := by
  refine ⟨∑ s : S, P.prob s *
    ∑ h : H, (P.pMax * P.bidMax + P.eSpot * P.priceMax s h .spotDch), ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact repairedObjective_le_bound hP hdeg hv.isFeasible

/-- Under `P.IsWellPosed`, `P.HasSufficientBigM`, and nonnegative degradation costs, optimal
expected profit is always nonnegative (`0 ≤ P.optimalExpectedProfit allowed`). -/
theorem nonneg_optimalExpectedProfit [Fintype S] [Fintype H]
    {P : BessParams S H nT} (hP : P.IsWellPosed) (hM : P.HasSufficientBigM)
    (hdeg : ∀ s t m, 0 ≤ P.degCost s t m) (allowed : Finset BessMarket) :
    0 ≤ P.optimalExpectedProfit allowed := by
  rw [BessParams.optimalExpectedProfit_def,
    ← repairedObjective_withCanonicalPayments_idleSchedule P]
  exact le_csSup (bddAbove_repairedObjective hP hdeg allowed)
    ⟨P.withCanonicalPayments P.idleSchedule,
      isRestrictedFeasible_withCanonicalPayments_idleSchedule hP hM allowed, rfl⟩

/-- Complete Nordic single-to-stacked market profit hierarchy (Section IV): under `P.IsWellPosed`,
`P.HasSufficientBigM`, and nonnegative degradation costs, optimal expected profit satisfies
`0 ≤ singleFcrN ≤ stackedND ≤ stackedNDS`, `0 ≤ singleFcrD ≤ stackedND`, and
`0 ≤ singleSpot ≤ stackedNDS`. -/
theorem optimalExpectedProfit_single_le_stacked [Fintype S] [Fintype H]
    {P : BessParams S H nT} (hP : P.IsWellPosed) (hM : P.HasSufficientBigM)
    (hdeg : ∀ s t m, 0 ≤ P.degCost s t m) :
    0 ≤ P.optimalExpectedProfit singleFcrN ∧
    0 ≤ P.optimalExpectedProfit singleFcrD ∧
    0 ≤ P.optimalExpectedProfit singleSpot ∧
    P.optimalExpectedProfit singleFcrN ≤ P.optimalExpectedProfit stackedND ∧
    P.optimalExpectedProfit singleFcrD ≤ P.optimalExpectedProfit stackedND ∧
    P.optimalExpectedProfit stackedND ≤ P.optimalExpectedProfit stackedNDS ∧
    P.optimalExpectedProfit singleSpot ≤ P.optimalExpectedProfit stackedNDS := by
  have hne : ∀ allowed : Finset BessMarket, {v | P.IsRestrictedFeasible allowed v}.Nonempty :=
    fun allowed ↦ ⟨P.withCanonicalPayments P.idleSchedule,
      isRestrictedFeasible_withCanonicalPayments_idleSchedule hP hM allowed⟩
  refine ⟨nonneg_optimalExpectedProfit hP hM hdeg singleFcrN,
    nonneg_optimalExpectedProfit hP hM hdeg singleFcrD,
    nonneg_optimalExpectedProfit hP hM hdeg singleSpot,
    optimalExpectedProfit_mono singleFcrN_subset_stackedND (hne _)
      (bddAbove_repairedObjective hP hdeg stackedND),
    optimalExpectedProfit_mono singleFcrD_subset_stackedND (hne _)
      (bddAbove_repairedObjective hP hdeg stackedND),
    optimalExpectedProfit_mono stackedND_subset_stackedNDS (hne _)
      (bddAbove_repairedObjective hP hdeg stackedNDS),
    optimalExpectedProfit_mono singleSpot_subset_stackedNDS (hne _)
      (bddAbove_repairedObjective hP hdeg stackedNDS)⟩

end IdleScheduleAndBounds

end BessParams

end Papers.arxiv_2506_08472
